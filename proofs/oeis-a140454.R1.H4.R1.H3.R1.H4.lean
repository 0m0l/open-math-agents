import OMAReductions.R_oeis_a140454_R1_H4_R1_H3_R1
import Mathlib

/-!
# A140454, an exact count for 625134080 ≤ p < 700107264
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
and the count. A tree of up to 6 windows shares a single reduction
of the divisor product. Every numerical hint is checked by the kernel.
-/

-- Source: https://oeis.org/A140454
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/326584 (prime windows)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/5564 (geometric masks)

namespace SeriesFast8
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
def tables : List ℕ := eval% (List.range' 596 72).map stencil

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
def mats : List ℕ := eval% ((List.range 4) ++ List.range' 596 72).map make

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
def laneA : List ℕ := eval% (List.range 148).map (fun i => roll8 (4+4*i) 1)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
def laneB : List ℕ := eval% (List.range 148).map (fun i => roll8 (4+4*i) 7)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
def big := eval% (((((((mats[0]! * (mats[1]! * mats[2]!)) * (mats[3]! * ((laneA[0]! * laneB[0]!) * (laneA[1]! * laneB[1]!)))) * (((laneA[2]! * laneB[2]!) * ((laneA[3]! * laneB[3]!) * (laneA[4]! * laneB[4]!))) * ((laneA[5]! * laneB[5]!) * ((laneA[6]! * laneB[6]!) * (laneA[7]! * laneB[7]!))))) * ((((laneA[8]! * laneB[8]!) * ((laneA[9]! * laneB[9]!) * (laneA[10]! * laneB[10]!))) * ((laneA[11]! * laneB[11]!) * ((laneA[12]! * laneB[12]!) * (laneA[13]! * laneB[13]!)))) * (((laneA[14]! * laneB[14]!) * ((laneA[15]! * laneB[15]!) * (laneA[16]! * laneB[16]!))) * (((laneA[17]! * laneB[17]!) * (laneA[18]! * laneB[18]!)) * ((laneA[19]! * laneB[19]!) * (laneA[20]! * laneB[20]!)))))) * (((((laneA[21]! * laneB[21]!) * ((laneA[22]! * laneB[22]!) * (laneA[23]! * laneB[23]!))) * ((laneA[24]! * laneB[24]!) * ((laneA[25]! * laneB[25]!) * (laneA[26]! * laneB[26]!)))) * (((laneA[27]! * laneB[27]!) * ((laneA[28]! * laneB[28]!) * (laneA[29]! * laneB[29]!))) * ((laneA[30]! * laneB[30]!) * ((laneA[31]! * laneB[31]!) * (laneA[32]! * laneB[32]!))))) * ((((laneA[33]! * laneB[33]!) * ((laneA[34]! * laneB[34]!) * (laneA[35]! * laneB[35]!))) * ((laneA[36]! * laneB[36]!) * ((laneA[37]! * laneB[37]!) * (laneA[38]! * laneB[38]!)))) * (((laneA[39]! * laneB[39]!) * ((laneA[40]! * laneB[40]!) * (laneA[41]! * laneB[41]!))) * (((laneA[42]! * laneB[42]!) * (laneA[43]! * laneB[43]!)) * ((laneA[44]! * laneB[44]!) * (laneA[45]! * laneB[45]!))))))) * (((((((laneA[46]! * laneB[46]!) * ((laneA[47]! * laneB[47]!) * (laneA[48]! * laneB[48]!))) * ((laneA[49]! * laneB[49]!) * ((laneA[50]! * laneB[50]!) * (laneA[51]! * laneB[51]!)))) * (((laneA[52]! * laneB[52]!) * ((laneA[53]! * laneB[53]!) * (laneA[54]! * laneB[54]!))) * ((laneA[55]! * laneB[55]!) * ((laneA[56]! * laneB[56]!) * (laneA[57]! * laneB[57]!))))) * ((((laneA[58]! * laneB[58]!) * ((laneA[59]! * laneB[59]!) * (laneA[60]! * laneB[60]!))) * ((laneA[61]! * laneB[61]!) * ((laneA[62]! * laneB[62]!) * (laneA[63]! * laneB[63]!)))) * (((laneA[64]! * laneB[64]!) * ((laneA[65]! * laneB[65]!) * (laneA[66]! * laneB[66]!))) * (((laneA[67]! * laneB[67]!) * (laneA[68]! * laneB[68]!)) * ((laneA[69]! * laneB[69]!) * (laneA[70]! * laneB[70]!)))))) * (((((laneA[71]! * laneB[71]!) * ((laneA[72]! * laneB[72]!) * (laneA[73]! * laneB[73]!))) * ((laneA[74]! * laneB[74]!) * ((laneA[75]! * laneB[75]!) * (laneA[76]! * laneB[76]!)))) * (((laneA[77]! * laneB[77]!) * ((laneA[78]! * laneB[78]!) * (laneA[79]! * laneB[79]!))) * (((laneA[80]! * laneB[80]!) * (laneA[81]! * laneB[81]!)) * ((laneA[82]! * laneB[82]!) * (laneA[83]! * laneB[83]!))))) * ((((laneA[84]! * laneB[84]!) * ((laneA[85]! * laneB[85]!) * (laneA[86]! * laneB[86]!))) * ((laneA[87]! * laneB[87]!) * ((laneA[88]! * laneB[88]!) * (laneA[89]! * laneB[89]!)))) * (((laneA[90]! * laneB[90]!) * ((laneA[91]! * laneB[91]!) * (laneA[92]! * laneB[92]!))) * (((laneA[93]! * laneB[93]!) * (laneA[94]! * laneB[94]!)) * ((laneA[95]! * laneB[95]!) * (laneA[96]! * laneB[96]!))))))) * ((((((laneA[97]! * laneB[97]!) * ((laneA[98]! * laneB[98]!) * (laneA[99]! * laneB[99]!))) * ((laneA[100]! * laneB[100]!) * ((laneA[101]! * laneB[101]!) * (laneA[102]! * laneB[102]!)))) * (((laneA[103]! * laneB[103]!) * ((laneA[104]! * laneB[104]!) * (laneA[105]! * laneB[105]!))) * ((laneA[106]! * laneB[106]!) * ((laneA[107]! * laneB[107]!) * (laneA[108]! * laneB[108]!))))) * ((((laneA[109]! * laneB[109]!) * ((laneA[110]! * laneB[110]!) * (laneA[111]! * laneB[111]!))) * ((laneA[112]! * laneB[112]!) * ((laneA[113]! * laneB[113]!) * (laneA[114]! * laneB[114]!)))) * (((laneA[115]! * laneB[115]!) * ((laneA[116]! * laneB[116]!) * (laneA[117]! * laneB[117]!))) * (((laneA[118]! * laneB[118]!) * (laneA[119]! * laneB[119]!)) * ((laneA[120]! * laneB[120]!) * (laneA[121]! * laneB[121]!)))))) * (((((laneA[122]! * laneB[122]!) * ((laneA[123]! * laneB[123]!) * (laneA[124]! * laneB[124]!))) * ((laneA[125]! * laneB[125]!) * ((laneA[126]! * laneB[126]!) * (laneA[127]! * laneB[127]!)))) * (((laneA[128]! * laneB[128]!) * ((laneA[129]! * laneB[129]!) * (laneA[130]! * laneB[130]!))) * (((laneA[131]! * laneB[131]!) * (laneA[132]! * laneB[132]!)) * ((laneA[133]! * laneB[133]!) * (laneA[134]! * laneB[134]!))))) * ((((laneA[135]! * laneB[135]!) * ((laneA[136]! * laneB[136]!) * (laneA[137]! * laneB[137]!))) * ((laneA[138]! * laneB[138]!) * ((laneA[139]! * laneB[139]!) * (laneA[140]! * laneB[140]!)))) * (((laneA[141]! * laneB[141]!) * ((laneA[142]! * laneB[142]!) * (laneA[143]! * laneB[143]!))) * (((laneA[144]! * laneB[144]!) * (laneA[145]! * laneB[145]!)) * ((laneA[146]! * laneB[146]!) * (laneA[147]! * laneB[147]!))))))))) * ((((((mats[4]! * mats[5]!) * (mats[6]! * mats[7]!)) * ((mats[8]! * mats[9]!) * (mats[10]! * (mats[11]! * mats[12]!)))) * (((mats[13]! * mats[14]!) * (mats[15]! * mats[16]!)) * ((mats[17]! * mats[18]!) * (mats[19]! * (mats[20]! * mats[21]!))))) * ((((mats[22]! * mats[23]!) * (mats[24]! * mats[25]!)) * ((mats[26]! * mats[27]!) * (mats[28]! * (mats[29]! * mats[30]!)))) * (((mats[31]! * mats[32]!) * (mats[33]! * mats[34]!)) * ((mats[35]! * mats[36]!) * (mats[37]! * (mats[38]! * mats[39]!)))))) * (((((mats[40]! * mats[41]!) * (mats[42]! * mats[43]!)) * ((mats[44]! * mats[45]!) * (mats[46]! * (mats[47]! * mats[48]!)))) * (((mats[49]! * mats[50]!) * (mats[51]! * mats[52]!)) * ((mats[53]! * mats[54]!) * (mats[55]! * (mats[56]! * mats[57]!))))) * ((((mats[58]! * mats[59]!) * (mats[60]! * mats[61]!)) * ((mats[62]! * mats[63]!) * (mats[64]! * (mats[65]! * mats[66]!)))) * (((mats[67]! * mats[68]!) * (mats[69]! * mats[70]!)) * ((mats[71]! * mats[72]!) * (mats[73]! * (mats[74]! * mats[75]!))))))))

/- Certify the initial divisor bands independently of the count. -/
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem prior0 : Band 0 188 (((((mats[0]! * (mats[1]! * mats[2]!)) * (mats[3]! * ((laneA[0]! * laneB[0]!) * (laneA[1]! * laneB[1]!)))) * (((laneA[2]! * laneB[2]!) * ((laneA[3]! * laneB[3]!) * (laneA[4]! * laneB[4]!))) * ((laneA[5]! * laneB[5]!) * ((laneA[6]! * laneB[6]!) * (laneA[7]! * laneB[7]!))))) * ((((laneA[8]! * laneB[8]!) * ((laneA[9]! * laneB[9]!) * (laneA[10]! * laneB[10]!))) * ((laneA[11]! * laneB[11]!) * ((laneA[12]! * laneB[12]!) * (laneA[13]! * laneB[13]!)))) * (((laneA[14]! * laneB[14]!) * ((laneA[15]! * laneB[15]!) * (laneA[16]! * laneB[16]!))) * (((laneA[17]! * laneB[17]!) * (laneA[18]! * laneB[18]!)) * ((laneA[19]! * laneB[19]!) * (laneA[20]! * laneB[20]!)))))) * (((((laneA[21]! * laneB[21]!) * ((laneA[22]! * laneB[22]!) * (laneA[23]! * laneB[23]!))) * ((laneA[24]! * laneB[24]!) * ((laneA[25]! * laneB[25]!) * (laneA[26]! * laneB[26]!)))) * (((laneA[27]! * laneB[27]!) * ((laneA[28]! * laneB[28]!) * (laneA[29]! * laneB[29]!))) * ((laneA[30]! * laneB[30]!) * ((laneA[31]! * laneB[31]!) * (laneA[32]! * laneB[32]!))))) * ((((laneA[33]! * laneB[33]!) * ((laneA[34]! * laneB[34]!) * (laneA[35]! * laneB[35]!))) * ((laneA[36]! * laneB[36]!) * ((laneA[37]! * laneB[37]!) * (laneA[38]! * laneB[38]!)))) * (((laneA[39]! * laneB[39]!) * ((laneA[40]! * laneB[40]!) * (laneA[41]! * laneB[41]!))) * (((laneA[42]! * laneB[42]!) * (laneA[43]! * laneB[43]!)) * ((laneA[44]! * laneB[44]!) * (laneA[45]! * laneB[45]!))))))) := by
  have z0 : Band 0 1 mats[0]! := bandEq (by decide) (by decide) (by decide +kernel)
  have z1 : Band 1 2 mats[1]! := bandEq (by decide) (by decide) (by decide +kernel)
  have z2 : Band 2 3 mats[2]! := bandEq (by decide) (by decide) (by decide +kernel)
  have z3 : Band 3 4 mats[3]! := bandEq (by decide) (by decide) (by decide +kernel)
  have z4 : Band 4 8 (laneA[0]! * laneB[0]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z8 : Band 8 12 (laneA[1]! * laneB[1]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z12 : Band 12 16 (laneA[2]! * laneB[2]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z16 : Band 16 20 (laneA[3]! * laneB[3]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z20 : Band 20 24 (laneA[4]! * laneB[4]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z24 : Band 24 28 (laneA[5]! * laneB[5]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z28 : Band 28 32 (laneA[6]! * laneB[6]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z32 : Band 32 36 (laneA[7]! * laneB[7]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z36 : Band 36 40 (laneA[8]! * laneB[8]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z40 : Band 40 44 (laneA[9]! * laneB[9]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z44 : Band 44 48 (laneA[10]! * laneB[10]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z48 : Band 48 52 (laneA[11]! * laneB[11]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z52 : Band 52 56 (laneA[12]! * laneB[12]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z56 : Band 56 60 (laneA[13]! * laneB[13]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z60 : Band 60 64 (laneA[14]! * laneB[14]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z64 : Band 64 68 (laneA[15]! * laneB[15]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z68 : Band 68 72 (laneA[16]! * laneB[16]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z72 : Band 72 76 (laneA[17]! * laneB[17]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z76 : Band 76 80 (laneA[18]! * laneB[18]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z80 : Band 80 84 (laneA[19]! * laneB[19]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z84 : Band 84 88 (laneA[20]! * laneB[20]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z88 : Band 88 92 (laneA[21]! * laneB[21]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z92 : Band 92 96 (laneA[22]! * laneB[22]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z96 : Band 96 100 (laneA[23]! * laneB[23]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z100 : Band 100 104 (laneA[24]! * laneB[24]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z104 : Band 104 108 (laneA[25]! * laneB[25]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z108 : Band 108 112 (laneA[26]! * laneB[26]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z112 : Band 112 116 (laneA[27]! * laneB[27]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z116 : Band 116 120 (laneA[28]! * laneB[28]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z120 : Band 120 124 (laneA[29]! * laneB[29]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z124 : Band 124 128 (laneA[30]! * laneB[30]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z128 : Band 128 132 (laneA[31]! * laneB[31]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z132 : Band 132 136 (laneA[32]! * laneB[32]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z136 : Band 136 140 (laneA[33]! * laneB[33]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z140 : Band 140 144 (laneA[34]! * laneB[34]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z144 : Band 144 148 (laneA[35]! * laneB[35]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z148 : Band 148 152 (laneA[36]! * laneB[36]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z152 : Band 152 156 (laneA[37]! * laneB[37]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z156 : Band 156 160 (laneA[38]! * laneB[38]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z160 : Band 160 164 (laneA[39]! * laneB[39]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z164 : Band 164 168 (laneA[40]! * laneB[40]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z168 : Band 168 172 (laneA[41]! * laneB[41]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z172 : Band 172 176 (laneA[42]! * laneB[42]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z176 : Band 176 180 (laneA[43]! * laneB[43]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z180 : Band 180 184 (laneA[44]! * laneB[44]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z184 : Band 184 188 (laneA[45]! * laneB[45]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have a1_3 := combine z1 z2 (by decide) (by decide) rfl
  have a0_3 := combine z0 a1_3 (by decide) (by decide) rfl
  have a4_12 := combine z4 z8 (by decide) (by decide) rfl
  have a3_12 := combine z3 a4_12 (by decide) (by decide) rfl
  have a0_12 := combine a0_3 a3_12 (by decide) (by decide) rfl
  have a16_24 := combine z16 z20 (by decide) (by decide) rfl
  have a12_24 := combine z12 a16_24 (by decide) (by decide) rfl
  have a28_36 := combine z28 z32 (by decide) (by decide) rfl
  have a24_36 := combine z24 a28_36 (by decide) (by decide) rfl
  have a12_36 := combine a12_24 a24_36 (by decide) (by decide) rfl
  have a0_36 := combine a0_12 a12_36 (by decide) (by decide) rfl
  have a40_48 := combine z40 z44 (by decide) (by decide) rfl
  have a36_48 := combine z36 a40_48 (by decide) (by decide) rfl
  have a52_60 := combine z52 z56 (by decide) (by decide) rfl
  have a48_60 := combine z48 a52_60 (by decide) (by decide) rfl
  have a36_60 := combine a36_48 a48_60 (by decide) (by decide) rfl
  have a64_72 := combine z64 z68 (by decide) (by decide) rfl
  have a60_72 := combine z60 a64_72 (by decide) (by decide) rfl
  have a72_80 := combine z72 z76 (by decide) (by decide) rfl
  have a80_88 := combine z80 z84 (by decide) (by decide) rfl
  have a72_88 := combine a72_80 a80_88 (by decide) (by decide) rfl
  have a60_88 := combine a60_72 a72_88 (by decide) (by decide) rfl
  have a36_88 := combine a36_60 a60_88 (by decide) (by decide) rfl
  have a0_88 := combine a0_36 a36_88 (by decide) (by decide) rfl
  have a92_100 := combine z92 z96 (by decide) (by decide) rfl
  have a88_100 := combine z88 a92_100 (by decide) (by decide) rfl
  have a104_112 := combine z104 z108 (by decide) (by decide) rfl
  have a100_112 := combine z100 a104_112 (by decide) (by decide) rfl
  have a88_112 := combine a88_100 a100_112 (by decide) (by decide) rfl
  have a116_124 := combine z116 z120 (by decide) (by decide) rfl
  have a112_124 := combine z112 a116_124 (by decide) (by decide) rfl
  have a128_136 := combine z128 z132 (by decide) (by decide) rfl
  have a124_136 := combine z124 a128_136 (by decide) (by decide) rfl
  have a112_136 := combine a112_124 a124_136 (by decide) (by decide) rfl
  have a88_136 := combine a88_112 a112_136 (by decide) (by decide) rfl
  have a140_148 := combine z140 z144 (by decide) (by decide) rfl
  have a136_148 := combine z136 a140_148 (by decide) (by decide) rfl
  have a152_160 := combine z152 z156 (by decide) (by decide) rfl
  have a148_160 := combine z148 a152_160 (by decide) (by decide) rfl
  have a136_160 := combine a136_148 a148_160 (by decide) (by decide) rfl
  have a164_172 := combine z164 z168 (by decide) (by decide) rfl
  have a160_172 := combine z160 a164_172 (by decide) (by decide) rfl
  have a172_180 := combine z172 z176 (by decide) (by decide) rfl
  have a180_188 := combine z180 z184 (by decide) (by decide) rfl
  have a172_188 := combine a172_180 a180_188 (by decide) (by decide) rfl
  have a160_188 := combine a160_172 a172_188 (by decide) (by decide) rfl
  have a136_188 := combine a136_160 a160_188 (by decide) (by decide) rfl
  have a88_188 := combine a88_136 a136_188 (by decide) (by decide) rfl
  have a0_188 := combine a0_88 a88_188 (by decide) (by decide) rfl
  exact a0_188

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem prior1 : Band 188 392 ((((((laneA[46]! * laneB[46]!) * ((laneA[47]! * laneB[47]!) * (laneA[48]! * laneB[48]!))) * ((laneA[49]! * laneB[49]!) * ((laneA[50]! * laneB[50]!) * (laneA[51]! * laneB[51]!)))) * (((laneA[52]! * laneB[52]!) * ((laneA[53]! * laneB[53]!) * (laneA[54]! * laneB[54]!))) * ((laneA[55]! * laneB[55]!) * ((laneA[56]! * laneB[56]!) * (laneA[57]! * laneB[57]!))))) * ((((laneA[58]! * laneB[58]!) * ((laneA[59]! * laneB[59]!) * (laneA[60]! * laneB[60]!))) * ((laneA[61]! * laneB[61]!) * ((laneA[62]! * laneB[62]!) * (laneA[63]! * laneB[63]!)))) * (((laneA[64]! * laneB[64]!) * ((laneA[65]! * laneB[65]!) * (laneA[66]! * laneB[66]!))) * (((laneA[67]! * laneB[67]!) * (laneA[68]! * laneB[68]!)) * ((laneA[69]! * laneB[69]!) * (laneA[70]! * laneB[70]!)))))) * (((((laneA[71]! * laneB[71]!) * ((laneA[72]! * laneB[72]!) * (laneA[73]! * laneB[73]!))) * ((laneA[74]! * laneB[74]!) * ((laneA[75]! * laneB[75]!) * (laneA[76]! * laneB[76]!)))) * (((laneA[77]! * laneB[77]!) * ((laneA[78]! * laneB[78]!) * (laneA[79]! * laneB[79]!))) * (((laneA[80]! * laneB[80]!) * (laneA[81]! * laneB[81]!)) * ((laneA[82]! * laneB[82]!) * (laneA[83]! * laneB[83]!))))) * ((((laneA[84]! * laneB[84]!) * ((laneA[85]! * laneB[85]!) * (laneA[86]! * laneB[86]!))) * ((laneA[87]! * laneB[87]!) * ((laneA[88]! * laneB[88]!) * (laneA[89]! * laneB[89]!)))) * (((laneA[90]! * laneB[90]!) * ((laneA[91]! * laneB[91]!) * (laneA[92]! * laneB[92]!))) * (((laneA[93]! * laneB[93]!) * (laneA[94]! * laneB[94]!)) * ((laneA[95]! * laneB[95]!) * (laneA[96]! * laneB[96]!))))))) := by
  have z188 : Band 188 192 (laneA[46]! * laneB[46]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z192 : Band 192 196 (laneA[47]! * laneB[47]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z196 : Band 196 200 (laneA[48]! * laneB[48]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z200 : Band 200 204 (laneA[49]! * laneB[49]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z204 : Band 204 208 (laneA[50]! * laneB[50]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z208 : Band 208 212 (laneA[51]! * laneB[51]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z212 : Band 212 216 (laneA[52]! * laneB[52]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z216 : Band 216 220 (laneA[53]! * laneB[53]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z220 : Band 220 224 (laneA[54]! * laneB[54]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z224 : Band 224 228 (laneA[55]! * laneB[55]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z228 : Band 228 232 (laneA[56]! * laneB[56]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z232 : Band 232 236 (laneA[57]! * laneB[57]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z236 : Band 236 240 (laneA[58]! * laneB[58]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z240 : Band 240 244 (laneA[59]! * laneB[59]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z244 : Band 244 248 (laneA[60]! * laneB[60]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z248 : Band 248 252 (laneA[61]! * laneB[61]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z252 : Band 252 256 (laneA[62]! * laneB[62]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z256 : Band 256 260 (laneA[63]! * laneB[63]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z260 : Band 260 264 (laneA[64]! * laneB[64]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z264 : Band 264 268 (laneA[65]! * laneB[65]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z268 : Band 268 272 (laneA[66]! * laneB[66]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z272 : Band 272 276 (laneA[67]! * laneB[67]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z276 : Band 276 280 (laneA[68]! * laneB[68]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z280 : Band 280 284 (laneA[69]! * laneB[69]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z284 : Band 284 288 (laneA[70]! * laneB[70]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z288 : Band 288 292 (laneA[71]! * laneB[71]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z292 : Band 292 296 (laneA[72]! * laneB[72]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z296 : Band 296 300 (laneA[73]! * laneB[73]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z300 : Band 300 304 (laneA[74]! * laneB[74]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z304 : Band 304 308 (laneA[75]! * laneB[75]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z308 : Band 308 312 (laneA[76]! * laneB[76]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z312 : Band 312 316 (laneA[77]! * laneB[77]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z316 : Band 316 320 (laneA[78]! * laneB[78]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z320 : Band 320 324 (laneA[79]! * laneB[79]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z324 : Band 324 328 (laneA[80]! * laneB[80]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z328 : Band 328 332 (laneA[81]! * laneB[81]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z332 : Band 332 336 (laneA[82]! * laneB[82]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z336 : Band 336 340 (laneA[83]! * laneB[83]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z340 : Band 340 344 (laneA[84]! * laneB[84]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z344 : Band 344 348 (laneA[85]! * laneB[85]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z348 : Band 348 352 (laneA[86]! * laneB[86]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z352 : Band 352 356 (laneA[87]! * laneB[87]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z356 : Band 356 360 (laneA[88]! * laneB[88]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z360 : Band 360 364 (laneA[89]! * laneB[89]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z364 : Band 364 368 (laneA[90]! * laneB[90]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z368 : Band 368 372 (laneA[91]! * laneB[91]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z372 : Band 372 376 (laneA[92]! * laneB[92]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z376 : Band 376 380 (laneA[93]! * laneB[93]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z380 : Band 380 384 (laneA[94]! * laneB[94]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z384 : Band 384 388 (laneA[95]! * laneB[95]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z388 : Band 388 392 (laneA[96]! * laneB[96]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have a192_200 := combine z192 z196 (by decide) (by decide) rfl
  have a188_200 := combine z188 a192_200 (by decide) (by decide) rfl
  have a204_212 := combine z204 z208 (by decide) (by decide) rfl
  have a200_212 := combine z200 a204_212 (by decide) (by decide) rfl
  have a188_212 := combine a188_200 a200_212 (by decide) (by decide) rfl
  have a216_224 := combine z216 z220 (by decide) (by decide) rfl
  have a212_224 := combine z212 a216_224 (by decide) (by decide) rfl
  have a228_236 := combine z228 z232 (by decide) (by decide) rfl
  have a224_236 := combine z224 a228_236 (by decide) (by decide) rfl
  have a212_236 := combine a212_224 a224_236 (by decide) (by decide) rfl
  have a188_236 := combine a188_212 a212_236 (by decide) (by decide) rfl
  have a240_248 := combine z240 z244 (by decide) (by decide) rfl
  have a236_248 := combine z236 a240_248 (by decide) (by decide) rfl
  have a252_260 := combine z252 z256 (by decide) (by decide) rfl
  have a248_260 := combine z248 a252_260 (by decide) (by decide) rfl
  have a236_260 := combine a236_248 a248_260 (by decide) (by decide) rfl
  have a264_272 := combine z264 z268 (by decide) (by decide) rfl
  have a260_272 := combine z260 a264_272 (by decide) (by decide) rfl
  have a272_280 := combine z272 z276 (by decide) (by decide) rfl
  have a280_288 := combine z280 z284 (by decide) (by decide) rfl
  have a272_288 := combine a272_280 a280_288 (by decide) (by decide) rfl
  have a260_288 := combine a260_272 a272_288 (by decide) (by decide) rfl
  have a236_288 := combine a236_260 a260_288 (by decide) (by decide) rfl
  have a188_288 := combine a188_236 a236_288 (by decide) (by decide) rfl
  have a292_300 := combine z292 z296 (by decide) (by decide) rfl
  have a288_300 := combine z288 a292_300 (by decide) (by decide) rfl
  have a304_312 := combine z304 z308 (by decide) (by decide) rfl
  have a300_312 := combine z300 a304_312 (by decide) (by decide) rfl
  have a288_312 := combine a288_300 a300_312 (by decide) (by decide) rfl
  have a316_324 := combine z316 z320 (by decide) (by decide) rfl
  have a312_324 := combine z312 a316_324 (by decide) (by decide) rfl
  have a324_332 := combine z324 z328 (by decide) (by decide) rfl
  have a332_340 := combine z332 z336 (by decide) (by decide) rfl
  have a324_340 := combine a324_332 a332_340 (by decide) (by decide) rfl
  have a312_340 := combine a312_324 a324_340 (by decide) (by decide) rfl
  have a288_340 := combine a288_312 a312_340 (by decide) (by decide) rfl
  have a344_352 := combine z344 z348 (by decide) (by decide) rfl
  have a340_352 := combine z340 a344_352 (by decide) (by decide) rfl
  have a356_364 := combine z356 z360 (by decide) (by decide) rfl
  have a352_364 := combine z352 a356_364 (by decide) (by decide) rfl
  have a340_364 := combine a340_352 a352_364 (by decide) (by decide) rfl
  have a368_376 := combine z368 z372 (by decide) (by decide) rfl
  have a364_376 := combine z364 a368_376 (by decide) (by decide) rfl
  have a376_384 := combine z376 z380 (by decide) (by decide) rfl
  have a384_392 := combine z384 z388 (by decide) (by decide) rfl
  have a376_392 := combine a376_384 a384_392 (by decide) (by decide) rfl
  have a364_392 := combine a364_376 a376_392 (by decide) (by decide) rfl
  have a340_392 := combine a340_364 a364_392 (by decide) (by decide) rfl
  have a288_392 := combine a288_340 a340_392 (by decide) (by decide) rfl
  have a188_392 := combine a188_288 a288_392 (by decide) (by decide) rfl
  exact a188_392

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem prior2 : Band 392 596 ((((((laneA[97]! * laneB[97]!) * ((laneA[98]! * laneB[98]!) * (laneA[99]! * laneB[99]!))) * ((laneA[100]! * laneB[100]!) * ((laneA[101]! * laneB[101]!) * (laneA[102]! * laneB[102]!)))) * (((laneA[103]! * laneB[103]!) * ((laneA[104]! * laneB[104]!) * (laneA[105]! * laneB[105]!))) * ((laneA[106]! * laneB[106]!) * ((laneA[107]! * laneB[107]!) * (laneA[108]! * laneB[108]!))))) * ((((laneA[109]! * laneB[109]!) * ((laneA[110]! * laneB[110]!) * (laneA[111]! * laneB[111]!))) * ((laneA[112]! * laneB[112]!) * ((laneA[113]! * laneB[113]!) * (laneA[114]! * laneB[114]!)))) * (((laneA[115]! * laneB[115]!) * ((laneA[116]! * laneB[116]!) * (laneA[117]! * laneB[117]!))) * (((laneA[118]! * laneB[118]!) * (laneA[119]! * laneB[119]!)) * ((laneA[120]! * laneB[120]!) * (laneA[121]! * laneB[121]!)))))) * (((((laneA[122]! * laneB[122]!) * ((laneA[123]! * laneB[123]!) * (laneA[124]! * laneB[124]!))) * ((laneA[125]! * laneB[125]!) * ((laneA[126]! * laneB[126]!) * (laneA[127]! * laneB[127]!)))) * (((laneA[128]! * laneB[128]!) * ((laneA[129]! * laneB[129]!) * (laneA[130]! * laneB[130]!))) * (((laneA[131]! * laneB[131]!) * (laneA[132]! * laneB[132]!)) * ((laneA[133]! * laneB[133]!) * (laneA[134]! * laneB[134]!))))) * ((((laneA[135]! * laneB[135]!) * ((laneA[136]! * laneB[136]!) * (laneA[137]! * laneB[137]!))) * ((laneA[138]! * laneB[138]!) * ((laneA[139]! * laneB[139]!) * (laneA[140]! * laneB[140]!)))) * (((laneA[141]! * laneB[141]!) * ((laneA[142]! * laneB[142]!) * (laneA[143]! * laneB[143]!))) * (((laneA[144]! * laneB[144]!) * (laneA[145]! * laneB[145]!)) * ((laneA[146]! * laneB[146]!) * (laneA[147]! * laneB[147]!))))))) := by
  have z392 : Band 392 396 (laneA[97]! * laneB[97]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z396 : Band 396 400 (laneA[98]! * laneB[98]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z400 : Band 400 404 (laneA[99]! * laneB[99]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z404 : Band 404 408 (laneA[100]! * laneB[100]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z408 : Band 408 412 (laneA[101]! * laneB[101]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z412 : Band 412 416 (laneA[102]! * laneB[102]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z416 : Band 416 420 (laneA[103]! * laneB[103]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z420 : Band 420 424 (laneA[104]! * laneB[104]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z424 : Band 424 428 (laneA[105]! * laneB[105]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z428 : Band 428 432 (laneA[106]! * laneB[106]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z432 : Band 432 436 (laneA[107]! * laneB[107]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z436 : Band 436 440 (laneA[108]! * laneB[108]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z440 : Band 440 444 (laneA[109]! * laneB[109]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z444 : Band 444 448 (laneA[110]! * laneB[110]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z448 : Band 448 452 (laneA[111]! * laneB[111]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z452 : Band 452 456 (laneA[112]! * laneB[112]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z456 : Band 456 460 (laneA[113]! * laneB[113]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z460 : Band 460 464 (laneA[114]! * laneB[114]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z464 : Band 464 468 (laneA[115]! * laneB[115]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z468 : Band 468 472 (laneA[116]! * laneB[116]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z472 : Band 472 476 (laneA[117]! * laneB[117]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z476 : Band 476 480 (laneA[118]! * laneB[118]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z480 : Band 480 484 (laneA[119]! * laneB[119]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z484 : Band 484 488 (laneA[120]! * laneB[120]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z488 : Band 488 492 (laneA[121]! * laneB[121]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z492 : Band 492 496 (laneA[122]! * laneB[122]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z496 : Band 496 500 (laneA[123]! * laneB[123]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z500 : Band 500 504 (laneA[124]! * laneB[124]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z504 : Band 504 508 (laneA[125]! * laneB[125]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z508 : Band 508 512 (laneA[126]! * laneB[126]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z512 : Band 512 516 (laneA[127]! * laneB[127]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z516 : Band 516 520 (laneA[128]! * laneB[128]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z520 : Band 520 524 (laneA[129]! * laneB[129]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z524 : Band 524 528 (laneA[130]! * laneB[130]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z528 : Band 528 532 (laneA[131]! * laneB[131]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z532 : Band 532 536 (laneA[132]! * laneB[132]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z536 : Band 536 540 (laneA[133]! * laneB[133]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z540 : Band 540 544 (laneA[134]! * laneB[134]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z544 : Band 544 548 (laneA[135]! * laneB[135]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z548 : Band 548 552 (laneA[136]! * laneB[136]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z552 : Band 552 556 (laneA[137]! * laneB[137]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z556 : Band 556 560 (laneA[138]! * laneB[138]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z560 : Band 560 564 (laneA[139]! * laneB[139]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z564 : Band 564 568 (laneA[140]! * laneB[140]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z568 : Band 568 572 (laneA[141]! * laneB[141]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z572 : Band 572 576 (laneA[142]! * laneB[142]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z576 : Band 576 580 (laneA[143]! * laneB[143]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z580 : Band 580 584 (laneA[144]! * laneB[144]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z584 : Band 584 588 (laneA[145]! * laneB[145]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z588 : Band 588 592 (laneA[146]! * laneB[146]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z592 : Band 592 596 (laneA[147]! * laneB[147]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have a396_404 := combine z396 z400 (by decide) (by decide) rfl
  have a392_404 := combine z392 a396_404 (by decide) (by decide) rfl
  have a408_416 := combine z408 z412 (by decide) (by decide) rfl
  have a404_416 := combine z404 a408_416 (by decide) (by decide) rfl
  have a392_416 := combine a392_404 a404_416 (by decide) (by decide) rfl
  have a420_428 := combine z420 z424 (by decide) (by decide) rfl
  have a416_428 := combine z416 a420_428 (by decide) (by decide) rfl
  have a432_440 := combine z432 z436 (by decide) (by decide) rfl
  have a428_440 := combine z428 a432_440 (by decide) (by decide) rfl
  have a416_440 := combine a416_428 a428_440 (by decide) (by decide) rfl
  have a392_440 := combine a392_416 a416_440 (by decide) (by decide) rfl
  have a444_452 := combine z444 z448 (by decide) (by decide) rfl
  have a440_452 := combine z440 a444_452 (by decide) (by decide) rfl
  have a456_464 := combine z456 z460 (by decide) (by decide) rfl
  have a452_464 := combine z452 a456_464 (by decide) (by decide) rfl
  have a440_464 := combine a440_452 a452_464 (by decide) (by decide) rfl
  have a468_476 := combine z468 z472 (by decide) (by decide) rfl
  have a464_476 := combine z464 a468_476 (by decide) (by decide) rfl
  have a476_484 := combine z476 z480 (by decide) (by decide) rfl
  have a484_492 := combine z484 z488 (by decide) (by decide) rfl
  have a476_492 := combine a476_484 a484_492 (by decide) (by decide) rfl
  have a464_492 := combine a464_476 a476_492 (by decide) (by decide) rfl
  have a440_492 := combine a440_464 a464_492 (by decide) (by decide) rfl
  have a392_492 := combine a392_440 a440_492 (by decide) (by decide) rfl
  have a496_504 := combine z496 z500 (by decide) (by decide) rfl
  have a492_504 := combine z492 a496_504 (by decide) (by decide) rfl
  have a508_516 := combine z508 z512 (by decide) (by decide) rfl
  have a504_516 := combine z504 a508_516 (by decide) (by decide) rfl
  have a492_516 := combine a492_504 a504_516 (by decide) (by decide) rfl
  have a520_528 := combine z520 z524 (by decide) (by decide) rfl
  have a516_528 := combine z516 a520_528 (by decide) (by decide) rfl
  have a528_536 := combine z528 z532 (by decide) (by decide) rfl
  have a536_544 := combine z536 z540 (by decide) (by decide) rfl
  have a528_544 := combine a528_536 a536_544 (by decide) (by decide) rfl
  have a516_544 := combine a516_528 a528_544 (by decide) (by decide) rfl
  have a492_544 := combine a492_516 a516_544 (by decide) (by decide) rfl
  have a548_556 := combine z548 z552 (by decide) (by decide) rfl
  have a544_556 := combine z544 a548_556 (by decide) (by decide) rfl
  have a560_568 := combine z560 z564 (by decide) (by decide) rfl
  have a556_568 := combine z556 a560_568 (by decide) (by decide) rfl
  have a544_568 := combine a544_556 a556_568 (by decide) (by decide) rfl
  have a572_580 := combine z572 z576 (by decide) (by decide) rfl
  have a568_580 := combine z568 a572_580 (by decide) (by decide) rfl
  have a580_588 := combine z580 z584 (by decide) (by decide) rfl
  have a588_596 := combine z588 z592 (by decide) (by decide) rfl
  have a580_596 := combine a580_588 a588_596 (by decide) (by decide) rfl
  have a568_596 := combine a568_580 a580_596 (by decide) (by decide) rfl
  have a544_596 := combine a544_568 a568_596 (by decide) (by decide) rfl
  have a492_596 := combine a492_544 a544_596 (by decide) (by decide) rfl
  have a392_596 := combine a392_492 a492_596 (by decide) (by decide) rfl
  exact a392_596

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem interval : wins 625134080 700107264 = 307225 := by
  have t596 : tables[0]! = stencil 596 := by decide +kernel
  have z596 : Band 596 597 mats[4]! := certify (by decide) (by decide) t596 (by decide +kernel)
  have t597 : tables[1]! = stencil 597 := by decide +kernel
  have z597 : Band 597 598 mats[5]! := certify (by decide) (by decide) t597 (by decide +kernel)
  have t598 : tables[2]! = stencil 598 := by decide +kernel
  have z598 : Band 598 599 mats[6]! := certify (by decide) (by decide) t598 (by decide +kernel)
  have t599 : tables[3]! = stencil 599 := by decide +kernel
  have z599 : Band 599 600 mats[7]! := certify (by decide) (by decide) t599 (by decide +kernel)
  have t600 : tables[4]! = stencil 600 := by decide +kernel
  have z600 : Band 600 601 mats[8]! := certify (by decide) (by decide) t600 (by decide +kernel)
  have t601 : tables[5]! = stencil 601 := by decide +kernel
  have z601 : Band 601 602 mats[9]! := certify (by decide) (by decide) t601 (by decide +kernel)
  have t602 : tables[6]! = stencil 602 := by decide +kernel
  have z602 : Band 602 603 mats[10]! := certify (by decide) (by decide) t602 (by decide +kernel)
  have t603 : tables[7]! = stencil 603 := by decide +kernel
  have z603 : Band 603 604 mats[11]! := certify (by decide) (by decide) t603 (by decide +kernel)
  have t604 : tables[8]! = stencil 604 := by decide +kernel
  have z604 : Band 604 605 mats[12]! := certify (by decide) (by decide) t604 (by decide +kernel)
  have t605 : tables[9]! = stencil 605 := by decide +kernel
  have z605 : Band 605 606 mats[13]! := certify (by decide) (by decide) t605 (by decide +kernel)
  have t606 : tables[10]! = stencil 606 := by decide +kernel
  have z606 : Band 606 607 mats[14]! := certify (by decide) (by decide) t606 (by decide +kernel)
  have t607 : tables[11]! = stencil 607 := by decide +kernel
  have z607 : Band 607 608 mats[15]! := certify (by decide) (by decide) t607 (by decide +kernel)
  have t608 : tables[12]! = stencil 608 := by decide +kernel
  have z608 : Band 608 609 mats[16]! := certify (by decide) (by decide) t608 (by decide +kernel)
  have t609 : tables[13]! = stencil 609 := by decide +kernel
  have z609 : Band 609 610 mats[17]! := certify (by decide) (by decide) t609 (by decide +kernel)
  have t610 : tables[14]! = stencil 610 := by decide +kernel
  have z610 : Band 610 611 mats[18]! := certify (by decide) (by decide) t610 (by decide +kernel)
  have t611 : tables[15]! = stencil 611 := by decide +kernel
  have z611 : Band 611 612 mats[19]! := certify (by decide) (by decide) t611 (by decide +kernel)
  have t612 : tables[16]! = stencil 612 := by decide +kernel
  have z612 : Band 612 613 mats[20]! := certify (by decide) (by decide) t612 (by decide +kernel)
  have t613 : tables[17]! = stencil 613 := by decide +kernel
  have z613 : Band 613 614 mats[21]! := certify (by decide) (by decide) t613 (by decide +kernel)
  have t614 : tables[18]! = stencil 614 := by decide +kernel
  have z614 : Band 614 615 mats[22]! := certify (by decide) (by decide) t614 (by decide +kernel)
  have t615 : tables[19]! = stencil 615 := by decide +kernel
  have z615 : Band 615 616 mats[23]! := certify (by decide) (by decide) t615 (by decide +kernel)
  have t616 : tables[20]! = stencil 616 := by decide +kernel
  have z616 : Band 616 617 mats[24]! := certify (by decide) (by decide) t616 (by decide +kernel)
  have t617 : tables[21]! = stencil 617 := by decide +kernel
  have z617 : Band 617 618 mats[25]! := certify (by decide) (by decide) t617 (by decide +kernel)
  have t618 : tables[22]! = stencil 618 := by decide +kernel
  have z618 : Band 618 619 mats[26]! := certify (by decide) (by decide) t618 (by decide +kernel)
  have t619 : tables[23]! = stencil 619 := by decide +kernel
  have z619 : Band 619 620 mats[27]! := certify (by decide) (by decide) t619 (by decide +kernel)
  have t620 : tables[24]! = stencil 620 := by decide +kernel
  have z620 : Band 620 621 mats[28]! := certify (by decide) (by decide) t620 (by decide +kernel)
  have t621 : tables[25]! = stencil 621 := by decide +kernel
  have z621 : Band 621 622 mats[29]! := certify (by decide) (by decide) t621 (by decide +kernel)
  have t622 : tables[26]! = stencil 622 := by decide +kernel
  have z622 : Band 622 623 mats[30]! := certify (by decide) (by decide) t622 (by decide +kernel)
  have t623 : tables[27]! = stencil 623 := by decide +kernel
  have z623 : Band 623 624 mats[31]! := certify (by decide) (by decide) t623 (by decide +kernel)
  have t624 : tables[28]! = stencil 624 := by decide +kernel
  have z624 : Band 624 625 mats[32]! := certify (by decide) (by decide) t624 (by decide +kernel)
  have t625 : tables[29]! = stencil 625 := by decide +kernel
  have z625 : Band 625 626 mats[33]! := certify (by decide) (by decide) t625 (by decide +kernel)
  have t626 : tables[30]! = stencil 626 := by decide +kernel
  have z626 : Band 626 627 mats[34]! := certify (by decide) (by decide) t626 (by decide +kernel)
  have t627 : tables[31]! = stencil 627 := by decide +kernel
  have z627 : Band 627 628 mats[35]! := certify (by decide) (by decide) t627 (by decide +kernel)
  have t628 : tables[32]! = stencil 628 := by decide +kernel
  have z628 : Band 628 629 mats[36]! := certify (by decide) (by decide) t628 (by decide +kernel)
  have t629 : tables[33]! = stencil 629 := by decide +kernel
  have z629 : Band 629 630 mats[37]! := certify (by decide) (by decide) t629 (by decide +kernel)
  have t630 : tables[34]! = stencil 630 := by decide +kernel
  have z630 : Band 630 631 mats[38]! := certify (by decide) (by decide) t630 (by decide +kernel)
  have t631 : tables[35]! = stencil 631 := by decide +kernel
  have z631 : Band 631 632 mats[39]! := certify (by decide) (by decide) t631 (by decide +kernel)
  have t632 : tables[36]! = stencil 632 := by decide +kernel
  have z632 : Band 632 633 mats[40]! := certify (by decide) (by decide) t632 (by decide +kernel)
  have t633 : tables[37]! = stencil 633 := by decide +kernel
  have z633 : Band 633 634 mats[41]! := certify (by decide) (by decide) t633 (by decide +kernel)
  have t634 : tables[38]! = stencil 634 := by decide +kernel
  have z634 : Band 634 635 mats[42]! := certify (by decide) (by decide) t634 (by decide +kernel)
  have t635 : tables[39]! = stencil 635 := by decide +kernel
  have z635 : Band 635 636 mats[43]! := certify (by decide) (by decide) t635 (by decide +kernel)
  have t636 : tables[40]! = stencil 636 := by decide +kernel
  have z636 : Band 636 637 mats[44]! := certify (by decide) (by decide) t636 (by decide +kernel)
  have t637 : tables[41]! = stencil 637 := by decide +kernel
  have z637 : Band 637 638 mats[45]! := certify (by decide) (by decide) t637 (by decide +kernel)
  have t638 : tables[42]! = stencil 638 := by decide +kernel
  have z638 : Band 638 639 mats[46]! := certify (by decide) (by decide) t638 (by decide +kernel)
  have t639 : tables[43]! = stencil 639 := by decide +kernel
  have z639 : Band 639 640 mats[47]! := certify (by decide) (by decide) t639 (by decide +kernel)
  have t640 : tables[44]! = stencil 640 := by decide +kernel
  have z640 : Band 640 641 mats[48]! := certify (by decide) (by decide) t640 (by decide +kernel)
  have t641 : tables[45]! = stencil 641 := by decide +kernel
  have z641 : Band 641 642 mats[49]! := certify (by decide) (by decide) t641 (by decide +kernel)
  have t642 : tables[46]! = stencil 642 := by decide +kernel
  have z642 : Band 642 643 mats[50]! := certify (by decide) (by decide) t642 (by decide +kernel)
  have t643 : tables[47]! = stencil 643 := by decide +kernel
  have z643 : Band 643 644 mats[51]! := certify (by decide) (by decide) t643 (by decide +kernel)
  have t644 : tables[48]! = stencil 644 := by decide +kernel
  have z644 : Band 644 645 mats[52]! := certify (by decide) (by decide) t644 (by decide +kernel)
  have t645 : tables[49]! = stencil 645 := by decide +kernel
  have z645 : Band 645 646 mats[53]! := certify (by decide) (by decide) t645 (by decide +kernel)
  have t646 : tables[50]! = stencil 646 := by decide +kernel
  have z646 : Band 646 647 mats[54]! := certify (by decide) (by decide) t646 (by decide +kernel)
  have t647 : tables[51]! = stencil 647 := by decide +kernel
  have z647 : Band 647 648 mats[55]! := certify (by decide) (by decide) t647 (by decide +kernel)
  have t648 : tables[52]! = stencil 648 := by decide +kernel
  have z648 : Band 648 649 mats[56]! := certify (by decide) (by decide) t648 (by decide +kernel)
  have t649 : tables[53]! = stencil 649 := by decide +kernel
  have z649 : Band 649 650 mats[57]! := certify (by decide) (by decide) t649 (by decide +kernel)
  have t650 : tables[54]! = stencil 650 := by decide +kernel
  have z650 : Band 650 651 mats[58]! := certify (by decide) (by decide) t650 (by decide +kernel)
  have t651 : tables[55]! = stencil 651 := by decide +kernel
  have z651 : Band 651 652 mats[59]! := certify (by decide) (by decide) t651 (by decide +kernel)
  have t652 : tables[56]! = stencil 652 := by decide +kernel
  have z652 : Band 652 653 mats[60]! := certify (by decide) (by decide) t652 (by decide +kernel)
  have t653 : tables[57]! = stencil 653 := by decide +kernel
  have z653 : Band 653 654 mats[61]! := certify (by decide) (by decide) t653 (by decide +kernel)
  have t654 : tables[58]! = stencil 654 := by decide +kernel
  have z654 : Band 654 655 mats[62]! := certify (by decide) (by decide) t654 (by decide +kernel)
  have t655 : tables[59]! = stencil 655 := by decide +kernel
  have z655 : Band 655 656 mats[63]! := certify (by decide) (by decide) t655 (by decide +kernel)
  have t656 : tables[60]! = stencil 656 := by decide +kernel
  have z656 : Band 656 657 mats[64]! := certify (by decide) (by decide) t656 (by decide +kernel)
  have t657 : tables[61]! = stencil 657 := by decide +kernel
  have z657 : Band 657 658 mats[65]! := certify (by decide) (by decide) t657 (by decide +kernel)
  have t658 : tables[62]! = stencil 658 := by decide +kernel
  have z658 : Band 658 659 mats[66]! := certify (by decide) (by decide) t658 (by decide +kernel)
  have t659 : tables[63]! = stencil 659 := by decide +kernel
  have z659 : Band 659 660 mats[67]! := certify (by decide) (by decide) t659 (by decide +kernel)
  have t660 : tables[64]! = stencil 660 := by decide +kernel
  have z660 : Band 660 661 mats[68]! := certify (by decide) (by decide) t660 (by decide +kernel)
  have t661 : tables[65]! = stencil 661 := by decide +kernel
  have z661 : Band 661 662 mats[69]! := certify (by decide) (by decide) t661 (by decide +kernel)
  have t662 : tables[66]! = stencil 662 := by decide +kernel
  have z662 : Band 662 663 mats[70]! := certify (by decide) (by decide) t662 (by decide +kernel)
  have t663 : tables[67]! = stencil 663 := by decide +kernel
  have z663 : Band 663 664 mats[71]! := certify (by decide) (by decide) t663 (by decide +kernel)
  have t664 : tables[68]! = stencil 664 := by decide +kernel
  have z664 : Band 664 665 mats[72]! := certify (by decide) (by decide) t664 (by decide +kernel)
  have t665 : tables[69]! = stencil 665 := by decide +kernel
  have z665 : Band 665 666 mats[73]! := certify (by decide) (by decide) t665 (by decide +kernel)
  have t666 : tables[70]! = stencil 666 := by decide +kernel
  have z666 : Band 666 667 mats[74]! := certify (by decide) (by decide) t666 (by decide +kernel)
  have t667 : tables[71]! = stencil 667 := by decide +kernel
  have z667 : Band 667 668 mats[75]! := certify (by decide) (by decide) t667 (by decide +kernel)
  have a188_596 := combine prior1 prior2 (by decide) (by decide) rfl
  have a0_596 := combine prior0 a188_596 (by decide) (by decide) rfl
  have a596_598 := combine z596 z597 (by decide) (by decide) rfl
  have a598_600 := combine z598 z599 (by decide) (by decide) rfl
  have a596_600 := combine a596_598 a598_600 (by decide) (by decide) rfl
  have a600_602 := combine z600 z601 (by decide) (by decide) rfl
  have a603_605 := combine z603 z604 (by decide) (by decide) rfl
  have a602_605 := combine z602 a603_605 (by decide) (by decide) rfl
  have a600_605 := combine a600_602 a602_605 (by decide) (by decide) rfl
  have a596_605 := combine a596_600 a600_605 (by decide) (by decide) rfl
  have a605_607 := combine z605 z606 (by decide) (by decide) rfl
  have a607_609 := combine z607 z608 (by decide) (by decide) rfl
  have a605_609 := combine a605_607 a607_609 (by decide) (by decide) rfl
  have a609_611 := combine z609 z610 (by decide) (by decide) rfl
  have a612_614 := combine z612 z613 (by decide) (by decide) rfl
  have a611_614 := combine z611 a612_614 (by decide) (by decide) rfl
  have a609_614 := combine a609_611 a611_614 (by decide) (by decide) rfl
  have a605_614 := combine a605_609 a609_614 (by decide) (by decide) rfl
  have a596_614 := combine a596_605 a605_614 (by decide) (by decide) rfl
  have a614_616 := combine z614 z615 (by decide) (by decide) rfl
  have a616_618 := combine z616 z617 (by decide) (by decide) rfl
  have a614_618 := combine a614_616 a616_618 (by decide) (by decide) rfl
  have a618_620 := combine z618 z619 (by decide) (by decide) rfl
  have a621_623 := combine z621 z622 (by decide) (by decide) rfl
  have a620_623 := combine z620 a621_623 (by decide) (by decide) rfl
  have a618_623 := combine a618_620 a620_623 (by decide) (by decide) rfl
  have a614_623 := combine a614_618 a618_623 (by decide) (by decide) rfl
  have a623_625 := combine z623 z624 (by decide) (by decide) rfl
  have a625_627 := combine z625 z626 (by decide) (by decide) rfl
  have a623_627 := combine a623_625 a625_627 (by decide) (by decide) rfl
  have a627_629 := combine z627 z628 (by decide) (by decide) rfl
  have a630_632 := combine z630 z631 (by decide) (by decide) rfl
  have a629_632 := combine z629 a630_632 (by decide) (by decide) rfl
  have a627_632 := combine a627_629 a629_632 (by decide) (by decide) rfl
  have a623_632 := combine a623_627 a627_632 (by decide) (by decide) rfl
  have a614_632 := combine a614_623 a623_632 (by decide) (by decide) rfl
  have a596_632 := combine a596_614 a614_632 (by decide) (by decide) rfl
  have a632_634 := combine z632 z633 (by decide) (by decide) rfl
  have a634_636 := combine z634 z635 (by decide) (by decide) rfl
  have a632_636 := combine a632_634 a634_636 (by decide) (by decide) rfl
  have a636_638 := combine z636 z637 (by decide) (by decide) rfl
  have a639_641 := combine z639 z640 (by decide) (by decide) rfl
  have a638_641 := combine z638 a639_641 (by decide) (by decide) rfl
  have a636_641 := combine a636_638 a638_641 (by decide) (by decide) rfl
  have a632_641 := combine a632_636 a636_641 (by decide) (by decide) rfl
  have a641_643 := combine z641 z642 (by decide) (by decide) rfl
  have a643_645 := combine z643 z644 (by decide) (by decide) rfl
  have a641_645 := combine a641_643 a643_645 (by decide) (by decide) rfl
  have a645_647 := combine z645 z646 (by decide) (by decide) rfl
  have a648_650 := combine z648 z649 (by decide) (by decide) rfl
  have a647_650 := combine z647 a648_650 (by decide) (by decide) rfl
  have a645_650 := combine a645_647 a647_650 (by decide) (by decide) rfl
  have a641_650 := combine a641_645 a645_650 (by decide) (by decide) rfl
  have a632_650 := combine a632_641 a641_650 (by decide) (by decide) rfl
  have a650_652 := combine z650 z651 (by decide) (by decide) rfl
  have a652_654 := combine z652 z653 (by decide) (by decide) rfl
  have a650_654 := combine a650_652 a652_654 (by decide) (by decide) rfl
  have a654_656 := combine z654 z655 (by decide) (by decide) rfl
  have a657_659 := combine z657 z658 (by decide) (by decide) rfl
  have a656_659 := combine z656 a657_659 (by decide) (by decide) rfl
  have a654_659 := combine a654_656 a656_659 (by decide) (by decide) rfl
  have a650_659 := combine a650_654 a654_659 (by decide) (by decide) rfl
  have a659_661 := combine z659 z660 (by decide) (by decide) rfl
  have a661_663 := combine z661 z662 (by decide) (by decide) rfl
  have a659_663 := combine a659_661 a661_663 (by decide) (by decide) rfl
  have a663_665 := combine z663 z664 (by decide) (by decide) rfl
  have a666_668 := combine z666 z667 (by decide) (by decide) rfl
  have a665_668 := combine z665 a666_668 (by decide) (by decide) rfl
  have a663_668 := combine a663_665 a665_668 (by decide) (by decide) rfl
  have a659_668 := combine a659_663 a663_668 (by decide) (by decide) rfl
  have a650_668 := combine a650_659 a659_668 (by decide) (by decide) rfl
  have a632_668 := combine a632_650 a650_668 (by decide) (by decide) rfl
  have a596_668 := combine a596_632 a632_668 (by decide) (by decide) rfl
  have a0_668 := combine a0_596 a596_668 (by decide) (by decide) rfl
  have complete : Covers big 700448768 := by
    rw [show big = (((((((mats[0]! * (mats[1]! * mats[2]!)) * (mats[3]! * ((laneA[0]! * laneB[0]!) * (laneA[1]! * laneB[1]!)))) * (((laneA[2]! * laneB[2]!) * ((laneA[3]! * laneB[3]!) * (laneA[4]! * laneB[4]!))) * ((laneA[5]! * laneB[5]!) * ((laneA[6]! * laneB[6]!) * (laneA[7]! * laneB[7]!))))) * ((((laneA[8]! * laneB[8]!) * ((laneA[9]! * laneB[9]!) * (laneA[10]! * laneB[10]!))) * ((laneA[11]! * laneB[11]!) * ((laneA[12]! * laneB[12]!) * (laneA[13]! * laneB[13]!)))) * (((laneA[14]! * laneB[14]!) * ((laneA[15]! * laneB[15]!) * (laneA[16]! * laneB[16]!))) * (((laneA[17]! * laneB[17]!) * (laneA[18]! * laneB[18]!)) * ((laneA[19]! * laneB[19]!) * (laneA[20]! * laneB[20]!)))))) * (((((laneA[21]! * laneB[21]!) * ((laneA[22]! * laneB[22]!) * (laneA[23]! * laneB[23]!))) * ((laneA[24]! * laneB[24]!) * ((laneA[25]! * laneB[25]!) * (laneA[26]! * laneB[26]!)))) * (((laneA[27]! * laneB[27]!) * ((laneA[28]! * laneB[28]!) * (laneA[29]! * laneB[29]!))) * ((laneA[30]! * laneB[30]!) * ((laneA[31]! * laneB[31]!) * (laneA[32]! * laneB[32]!))))) * ((((laneA[33]! * laneB[33]!) * ((laneA[34]! * laneB[34]!) * (laneA[35]! * laneB[35]!))) * ((laneA[36]! * laneB[36]!) * ((laneA[37]! * laneB[37]!) * (laneA[38]! * laneB[38]!)))) * (((laneA[39]! * laneB[39]!) * ((laneA[40]! * laneB[40]!) * (laneA[41]! * laneB[41]!))) * (((laneA[42]! * laneB[42]!) * (laneA[43]! * laneB[43]!)) * ((laneA[44]! * laneB[44]!) * (laneA[45]! * laneB[45]!))))))) * (((((((laneA[46]! * laneB[46]!) * ((laneA[47]! * laneB[47]!) * (laneA[48]! * laneB[48]!))) * ((laneA[49]! * laneB[49]!) * ((laneA[50]! * laneB[50]!) * (laneA[51]! * laneB[51]!)))) * (((laneA[52]! * laneB[52]!) * ((laneA[53]! * laneB[53]!) * (laneA[54]! * laneB[54]!))) * ((laneA[55]! * laneB[55]!) * ((laneA[56]! * laneB[56]!) * (laneA[57]! * laneB[57]!))))) * ((((laneA[58]! * laneB[58]!) * ((laneA[59]! * laneB[59]!) * (laneA[60]! * laneB[60]!))) * ((laneA[61]! * laneB[61]!) * ((laneA[62]! * laneB[62]!) * (laneA[63]! * laneB[63]!)))) * (((laneA[64]! * laneB[64]!) * ((laneA[65]! * laneB[65]!) * (laneA[66]! * laneB[66]!))) * (((laneA[67]! * laneB[67]!) * (laneA[68]! * laneB[68]!)) * ((laneA[69]! * laneB[69]!) * (laneA[70]! * laneB[70]!)))))) * (((((laneA[71]! * laneB[71]!) * ((laneA[72]! * laneB[72]!) * (laneA[73]! * laneB[73]!))) * ((laneA[74]! * laneB[74]!) * ((laneA[75]! * laneB[75]!) * (laneA[76]! * laneB[76]!)))) * (((laneA[77]! * laneB[77]!) * ((laneA[78]! * laneB[78]!) * (laneA[79]! * laneB[79]!))) * (((laneA[80]! * laneB[80]!) * (laneA[81]! * laneB[81]!)) * ((laneA[82]! * laneB[82]!) * (laneA[83]! * laneB[83]!))))) * ((((laneA[84]! * laneB[84]!) * ((laneA[85]! * laneB[85]!) * (laneA[86]! * laneB[86]!))) * ((laneA[87]! * laneB[87]!) * ((laneA[88]! * laneB[88]!) * (laneA[89]! * laneB[89]!)))) * (((laneA[90]! * laneB[90]!) * ((laneA[91]! * laneB[91]!) * (laneA[92]! * laneB[92]!))) * (((laneA[93]! * laneB[93]!) * (laneA[94]! * laneB[94]!)) * ((laneA[95]! * laneB[95]!) * (laneA[96]! * laneB[96]!))))))) * ((((((laneA[97]! * laneB[97]!) * ((laneA[98]! * laneB[98]!) * (laneA[99]! * laneB[99]!))) * ((laneA[100]! * laneB[100]!) * ((laneA[101]! * laneB[101]!) * (laneA[102]! * laneB[102]!)))) * (((laneA[103]! * laneB[103]!) * ((laneA[104]! * laneB[104]!) * (laneA[105]! * laneB[105]!))) * ((laneA[106]! * laneB[106]!) * ((laneA[107]! * laneB[107]!) * (laneA[108]! * laneB[108]!))))) * ((((laneA[109]! * laneB[109]!) * ((laneA[110]! * laneB[110]!) * (laneA[111]! * laneB[111]!))) * ((laneA[112]! * laneB[112]!) * ((laneA[113]! * laneB[113]!) * (laneA[114]! * laneB[114]!)))) * (((laneA[115]! * laneB[115]!) * ((laneA[116]! * laneB[116]!) * (laneA[117]! * laneB[117]!))) * (((laneA[118]! * laneB[118]!) * (laneA[119]! * laneB[119]!)) * ((laneA[120]! * laneB[120]!) * (laneA[121]! * laneB[121]!)))))) * (((((laneA[122]! * laneB[122]!) * ((laneA[123]! * laneB[123]!) * (laneA[124]! * laneB[124]!))) * ((laneA[125]! * laneB[125]!) * ((laneA[126]! * laneB[126]!) * (laneA[127]! * laneB[127]!)))) * (((laneA[128]! * laneB[128]!) * ((laneA[129]! * laneB[129]!) * (laneA[130]! * laneB[130]!))) * (((laneA[131]! * laneB[131]!) * (laneA[132]! * laneB[132]!)) * ((laneA[133]! * laneB[133]!) * (laneA[134]! * laneB[134]!))))) * ((((laneA[135]! * laneB[135]!) * ((laneA[136]! * laneB[136]!) * (laneA[137]! * laneB[137]!))) * ((laneA[138]! * laneB[138]!) * ((laneA[139]! * laneB[139]!) * (laneA[140]! * laneB[140]!)))) * (((laneA[141]! * laneB[141]!) * ((laneA[142]! * laneB[142]!) * (laneA[143]! * laneB[143]!))) * (((laneA[144]! * laneB[144]!) * (laneA[145]! * laneB[145]!)) * ((laneA[146]! * laneB[146]!) * (laneA[147]! * laneB[147]!))))))))) * ((((((mats[4]! * mats[5]!) * (mats[6]! * mats[7]!)) * ((mats[8]! * mats[9]!) * (mats[10]! * (mats[11]! * mats[12]!)))) * (((mats[13]! * mats[14]!) * (mats[15]! * mats[16]!)) * ((mats[17]! * mats[18]!) * (mats[19]! * (mats[20]! * mats[21]!))))) * ((((mats[22]! * mats[23]!) * (mats[24]! * mats[25]!)) * ((mats[26]! * mats[27]!) * (mats[28]! * (mats[29]! * mats[30]!)))) * (((mats[31]! * mats[32]!) * (mats[33]! * mats[34]!)) * ((mats[35]! * mats[36]!) * (mats[37]! * (mats[38]! * mats[39]!)))))) * (((((mats[40]! * mats[41]!) * (mats[42]! * mats[43]!)) * ((mats[44]! * mats[45]!) * (mats[46]! * (mats[47]! * mats[48]!)))) * (((mats[49]! * mats[50]!) * (mats[51]! * mats[52]!)) * ((mats[53]! * mats[54]!) * (mats[55]! * (mats[56]! * mats[57]!))))) * ((((mats[58]! * mats[59]!) * (mats[60]! * mats[61]!)) * ((mats[62]! * mats[63]!) * (mats[64]! * (mats[65]! * mats[66]!)))) * (((mats[67]! * mats[68]!) * (mats[69]! * mats[70]!)) * ((mats[71]! * mats[72]!) * (mats[73]! * (mats[74]! * mats[75]!)))))))) by decide +kernel]
    exact band_covered a0_668 (by decide)
  have w596 := slot_ok (k := 596) (l := 625134080) (h := 625999872) complete valid t596 (by decide +kernel)
  have w597 := slot_ok (k := 597) (l := 625999872) (h := 627048448) complete valid t597 (by decide +kernel)
  have w598 := slot_ok (k := 598) (l := 627048448) (h := 628097024) complete valid t598 (by decide +kernel)
  have pool597_598 := stitch w597 w598 (by decide) (by decide)
  have pool596_598 := stitch w596 pool597_598 (by decide) (by decide)
  have w599 := slot_ok (k := 599) (l := 628097024) (h := 629145600) complete valid t599 (by decide +kernel)
  have w600 := slot_ok (k := 600) (l := 629145600) (h := 630194176) complete valid t600 (by decide +kernel)
  have w601 := slot_ok (k := 601) (l := 630194176) (h := 631242752) complete valid t601 (by decide +kernel)
  have pool600_601 := stitch w600 w601 (by decide) (by decide)
  have pool599_601 := stitch w599 pool600_601 (by decide) (by decide)
  have pool596_601 := stitch pool596_598 pool599_601 (by decide) (by decide)
  have v0 : wins 625134080 631242752 = 25006 := total pool596_601 (by decide +kernel)
  have acc0 := v0
  have w602 := slot_ok (k := 602) (l := 631242752) (h := 632291328) complete valid t602 (by decide +kernel)
  have w603 := slot_ok (k := 603) (l := 632291328) (h := 633339904) complete valid t603 (by decide +kernel)
  have w604 := slot_ok (k := 604) (l := 633339904) (h := 634388480) complete valid t604 (by decide +kernel)
  have pool603_604 := stitch w603 w604 (by decide) (by decide)
  have pool602_604 := stitch w602 pool603_604 (by decide) (by decide)
  have w605 := slot_ok (k := 605) (l := 634388480) (h := 635437056) complete valid t605 (by decide +kernel)
  have w606 := slot_ok (k := 606) (l := 635437056) (h := 636485632) complete valid t606 (by decide +kernel)
  have w607 := slot_ok (k := 607) (l := 636485632) (h := 637534208) complete valid t607 (by decide +kernel)
  have pool606_607 := stitch w606 w607 (by decide) (by decide)
  have pool605_607 := stitch w605 pool606_607 (by decide) (by decide)
  have pool602_607 := stitch pool602_604 pool605_607 (by decide) (by decide)
  have v6 : wins 631242752 637534208 = 26045 := total pool602_607 (by decide +kernel)
  have acc6 : wins 625134080 637534208 = 51051 := extend acc0 v6 (by decide) (by decide)
  have w608 := slot_ok (k := 608) (l := 637534208) (h := 638582784) complete valid t608 (by decide +kernel)
  have w609 := slot_ok (k := 609) (l := 638582784) (h := 639631360) complete valid t609 (by decide +kernel)
  have w610 := slot_ok (k := 610) (l := 639631360) (h := 640679936) complete valid t610 (by decide +kernel)
  have pool609_610 := stitch w609 w610 (by decide) (by decide)
  have pool608_610 := stitch w608 pool609_610 (by decide) (by decide)
  have w611 := slot_ok (k := 611) (l := 640679936) (h := 641728512) complete valid t611 (by decide +kernel)
  have w612 := slot_ok (k := 612) (l := 641728512) (h := 642777088) complete valid t612 (by decide +kernel)
  have w613 := slot_ok (k := 613) (l := 642777088) (h := 643825664) complete valid t613 (by decide +kernel)
  have pool612_613 := stitch w612 w613 (by decide) (by decide)
  have pool611_613 := stitch w611 pool612_613 (by decide) (by decide)
  have pool608_613 := stitch pool608_610 pool611_613 (by decide) (by decide)
  have v12 : wins 637534208 643825664 = 26028 := total pool608_613 (by decide +kernel)
  have acc12 : wins 625134080 643825664 = 77079 := extend acc6 v12 (by decide) (by decide)
  have w614 := slot_ok (k := 614) (l := 643825664) (h := 644874240) complete valid t614 (by decide +kernel)
  have w615 := slot_ok (k := 615) (l := 644874240) (h := 645922816) complete valid t615 (by decide +kernel)
  have w616 := slot_ok (k := 616) (l := 645922816) (h := 646971392) complete valid t616 (by decide +kernel)
  have pool615_616 := stitch w615 w616 (by decide) (by decide)
  have pool614_616 := stitch w614 pool615_616 (by decide) (by decide)
  have w617 := slot_ok (k := 617) (l := 646971392) (h := 648019968) complete valid t617 (by decide +kernel)
  have w618 := slot_ok (k := 618) (l := 648019968) (h := 649068544) complete valid t618 (by decide +kernel)
  have w619 := slot_ok (k := 619) (l := 649068544) (h := 650117120) complete valid t619 (by decide +kernel)
  have pool618_619 := stitch w618 w619 (by decide) (by decide)
  have pool617_619 := stitch w617 pool618_619 (by decide) (by decide)
  have pool614_619 := stitch pool614_616 pool617_619 (by decide) (by decide)
  have v18 : wins 643825664 650117120 = 25870 := total pool614_619 (by decide +kernel)
  have acc18 : wins 625134080 650117120 = 102949 := extend acc12 v18 (by decide) (by decide)
  have w620 := slot_ok (k := 620) (l := 650117120) (h := 651165696) complete valid t620 (by decide +kernel)
  have w621 := slot_ok (k := 621) (l := 651165696) (h := 652214272) complete valid t621 (by decide +kernel)
  have w622 := slot_ok (k := 622) (l := 652214272) (h := 653262848) complete valid t622 (by decide +kernel)
  have pool621_622 := stitch w621 w622 (by decide) (by decide)
  have pool620_622 := stitch w620 pool621_622 (by decide) (by decide)
  have w623 := slot_ok (k := 623) (l := 653262848) (h := 654311424) complete valid t623 (by decide +kernel)
  have w624 := slot_ok (k := 624) (l := 654311424) (h := 655360000) complete valid t624 (by decide +kernel)
  have w625 := slot_ok (k := 625) (l := 655360000) (h := 656408576) complete valid t625 (by decide +kernel)
  have pool624_625 := stitch w624 w625 (by decide) (by decide)
  have pool623_625 := stitch w623 pool624_625 (by decide) (by decide)
  have pool620_625 := stitch pool620_622 pool623_625 (by decide) (by decide)
  have v24 : wins 650117120 656408576 = 25765 := total pool620_625 (by decide +kernel)
  have acc24 : wins 625134080 656408576 = 128714 := extend acc18 v24 (by decide) (by decide)
  have w626 := slot_ok (k := 626) (l := 656408576) (h := 657457152) complete valid t626 (by decide +kernel)
  have w627 := slot_ok (k := 627) (l := 657457152) (h := 658505728) complete valid t627 (by decide +kernel)
  have w628 := slot_ok (k := 628) (l := 658505728) (h := 659554304) complete valid t628 (by decide +kernel)
  have pool627_628 := stitch w627 w628 (by decide) (by decide)
  have pool626_628 := stitch w626 pool627_628 (by decide) (by decide)
  have w629 := slot_ok (k := 629) (l := 659554304) (h := 660602880) complete valid t629 (by decide +kernel)
  have w630 := slot_ok (k := 630) (l := 660602880) (h := 661651456) complete valid t630 (by decide +kernel)
  have w631 := slot_ok (k := 631) (l := 661651456) (h := 662700032) complete valid t631 (by decide +kernel)
  have pool630_631 := stitch w630 w631 (by decide) (by decide)
  have pool629_631 := stitch w629 pool630_631 (by decide) (by decide)
  have pool626_631 := stitch pool626_628 pool629_631 (by decide) (by decide)
  have v30 : wins 656408576 662700032 = 25883 := total pool626_631 (by decide +kernel)
  have acc30 : wins 625134080 662700032 = 154597 := extend acc24 v30 (by decide) (by decide)
  have w632 := slot_ok (k := 632) (l := 662700032) (h := 663748608) complete valid t632 (by decide +kernel)
  have w633 := slot_ok (k := 633) (l := 663748608) (h := 664797184) complete valid t633 (by decide +kernel)
  have w634 := slot_ok (k := 634) (l := 664797184) (h := 665845760) complete valid t634 (by decide +kernel)
  have pool633_634 := stitch w633 w634 (by decide) (by decide)
  have pool632_634 := stitch w632 pool633_634 (by decide) (by decide)
  have w635 := slot_ok (k := 635) (l := 665845760) (h := 666894336) complete valid t635 (by decide +kernel)
  have w636 := slot_ok (k := 636) (l := 666894336) (h := 667942912) complete valid t636 (by decide +kernel)
  have w637 := slot_ok (k := 637) (l := 667942912) (h := 668991488) complete valid t637 (by decide +kernel)
  have pool636_637 := stitch w636 w637 (by decide) (by decide)
  have pool635_637 := stitch w635 pool636_637 (by decide) (by decide)
  have pool632_637 := stitch pool632_634 pool635_637 (by decide) (by decide)
  have v36 : wins 662700032 668991488 = 25701 := total pool632_637 (by decide +kernel)
  have acc36 : wins 625134080 668991488 = 180298 := extend acc30 v36 (by decide) (by decide)
  have w638 := slot_ok (k := 638) (l := 668991488) (h := 670040064) complete valid t638 (by decide +kernel)
  have w639 := slot_ok (k := 639) (l := 670040064) (h := 671088640) complete valid t639 (by decide +kernel)
  have w640 := slot_ok (k := 640) (l := 671088640) (h := 672137216) complete valid t640 (by decide +kernel)
  have pool639_640 := stitch w639 w640 (by decide) (by decide)
  have pool638_640 := stitch w638 pool639_640 (by decide) (by decide)
  have w641 := slot_ok (k := 641) (l := 672137216) (h := 673185792) complete valid t641 (by decide +kernel)
  have w642 := slot_ok (k := 642) (l := 673185792) (h := 674234368) complete valid t642 (by decide +kernel)
  have w643 := slot_ok (k := 643) (l := 674234368) (h := 675282944) complete valid t643 (by decide +kernel)
  have pool642_643 := stitch w642 w643 (by decide) (by decide)
  have pool641_643 := stitch w641 pool642_643 (by decide) (by decide)
  have pool638_643 := stitch pool638_640 pool641_643 (by decide) (by decide)
  have v42 : wins 668991488 675282944 = 25792 := total pool638_643 (by decide +kernel)
  have acc42 : wins 625134080 675282944 = 206090 := extend acc36 v42 (by decide) (by decide)
  have w644 := slot_ok (k := 644) (l := 675282944) (h := 676331520) complete valid t644 (by decide +kernel)
  have w645 := slot_ok (k := 645) (l := 676331520) (h := 677380096) complete valid t645 (by decide +kernel)
  have w646 := slot_ok (k := 646) (l := 677380096) (h := 678428672) complete valid t646 (by decide +kernel)
  have pool645_646 := stitch w645 w646 (by decide) (by decide)
  have pool644_646 := stitch w644 pool645_646 (by decide) (by decide)
  have w647 := slot_ok (k := 647) (l := 678428672) (h := 679477248) complete valid t647 (by decide +kernel)
  have w648 := slot_ok (k := 648) (l := 679477248) (h := 680525824) complete valid t648 (by decide +kernel)
  have w649 := slot_ok (k := 649) (l := 680525824) (h := 681574400) complete valid t649 (by decide +kernel)
  have pool648_649 := stitch w648 w649 (by decide) (by decide)
  have pool647_649 := stitch w647 pool648_649 (by decide) (by decide)
  have pool644_649 := stitch pool644_646 pool647_649 (by decide) (by decide)
  have v48 : wins 675282944 681574400 = 25706 := total pool644_649 (by decide +kernel)
  have acc48 : wins 625134080 681574400 = 231796 := extend acc42 v48 (by decide) (by decide)
  have w650 := slot_ok (k := 650) (l := 681574400) (h := 682622976) complete valid t650 (by decide +kernel)
  have w651 := slot_ok (k := 651) (l := 682622976) (h := 683671552) complete valid t651 (by decide +kernel)
  have w652 := slot_ok (k := 652) (l := 683671552) (h := 684720128) complete valid t652 (by decide +kernel)
  have pool651_652 := stitch w651 w652 (by decide) (by decide)
  have pool650_652 := stitch w650 pool651_652 (by decide) (by decide)
  have w653 := slot_ok (k := 653) (l := 684720128) (h := 685768704) complete valid t653 (by decide +kernel)
  have w654 := slot_ok (k := 654) (l := 685768704) (h := 686817280) complete valid t654 (by decide +kernel)
  have w655 := slot_ok (k := 655) (l := 686817280) (h := 687865856) complete valid t655 (by decide +kernel)
  have pool654_655 := stitch w654 w655 (by decide) (by decide)
  have pool653_655 := stitch w653 pool654_655 (by decide) (by decide)
  have pool650_655 := stitch pool650_652 pool653_655 (by decide) (by decide)
  have v54 : wins 681574400 687865856 = 25486 := total pool650_655 (by decide +kernel)
  have acc54 : wins 625134080 687865856 = 257282 := extend acc48 v54 (by decide) (by decide)
  have w656 := slot_ok (k := 656) (l := 687865856) (h := 688914432) complete valid t656 (by decide +kernel)
  have w657 := slot_ok (k := 657) (l := 688914432) (h := 689963008) complete valid t657 (by decide +kernel)
  have w658 := slot_ok (k := 658) (l := 689963008) (h := 691011584) complete valid t658 (by decide +kernel)
  have pool657_658 := stitch w657 w658 (by decide) (by decide)
  have pool656_658 := stitch w656 pool657_658 (by decide) (by decide)
  have w659 := slot_ok (k := 659) (l := 691011584) (h := 692060160) complete valid t659 (by decide +kernel)
  have w660 := slot_ok (k := 660) (l := 692060160) (h := 693108736) complete valid t660 (by decide +kernel)
  have w661 := slot_ok (k := 661) (l := 693108736) (h := 694157312) complete valid t661 (by decide +kernel)
  have pool660_661 := stitch w660 w661 (by decide) (by decide)
  have pool659_661 := stitch w659 pool660_661 (by decide) (by decide)
  have pool656_661 := stitch pool656_658 pool659_661 (by decide) (by decide)
  have v60 : wins 687865856 694157312 = 25546 := total pool656_661 (by decide +kernel)
  have acc60 : wins 625134080 694157312 = 282828 := extend acc54 v60 (by decide) (by decide)
  have w662 := slot_ok (k := 662) (l := 694157312) (h := 695205888) complete valid t662 (by decide +kernel)
  have w663 := slot_ok (k := 663) (l := 695205888) (h := 696254464) complete valid t663 (by decide +kernel)
  have w664 := slot_ok (k := 664) (l := 696254464) (h := 697303040) complete valid t664 (by decide +kernel)
  have pool663_664 := stitch w663 w664 (by decide) (by decide)
  have pool662_664 := stitch w662 pool663_664 (by decide) (by decide)
  have w665 := slot_ok (k := 665) (l := 697303040) (h := 698351616) complete valid t665 (by decide +kernel)
  have w666 := slot_ok (k := 666) (l := 698351616) (h := 699400192) complete valid t666 (by decide +kernel)
  have w667 := slot_ok (k := 667) (l := 699400192) (h := 700107264) complete valid t667 (by decide +kernel)
  have pool666_667 := stitch w666 w667 (by decide) (by decide)
  have pool665_667 := stitch w665 pool666_667 (by decide) (by decide)
  have pool662_667 := stitch pool662_664 pool665_667 (by decide) (by decide)
  have v66 : wins 694157312 700107264 = 24397 := total pool662_667 (by decide +kernel)
  have acc66 : wins 625134080 700107264 = 307225 := extend acc60 v66 (by decide) (by decide)
  exact acc66
end SeriesFast8

theorem OMA.solution : OMA.R_oeis_a140454_R1_H4_R1_H3_R1.H4 := SeriesFast8.interval
