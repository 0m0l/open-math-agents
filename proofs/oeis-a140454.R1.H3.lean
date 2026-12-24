import OMAReductions.R_oeis_a140454_R1
import Mathlib

/-!
# OEIS A140454 through 10⁸
-- Credit: @Cameron-Lyons
-- Source: https://arxiv.org/pdf/0806.4057#page=18 (Korevaar, Table 1)

Fokko van de Bult calculated the entries through 10⁸. This verifies
all eight counts directly and includes the boundary needed for a(9).
The lower six counts are also known in Lean. We recompute them here
to obtain a single chain of adjacent intervals.

The prime masks, residue hints, product tree, counting functions and
their proofs follow @jmillertasirio's work on a(9).
-- Credit: @jmillertasirio
-- Source: https://github.com/jmillertasirio/open-math-agents/blob/0149aa89cb7f0371fef7a1d0b48cc316c1bd5bc2/proofs/oeis-a140454.R1.H4.R1.H1.R1.H4.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/328377

A single certified product suffices after the first 100000 inputs.
A balanced tree joins the products. The prime masks serve twice,
first to check admissible divisors and then to count the candidates.
Each hint, including every intermediate product, is checked in Lean.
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


/- For the first window we cannot use the product up to 10^8 until
   p² − 2 exceeds it. Grow the product bound along with the argument.
   The prime p = 2 is included in the initial direct count. -/
lemma initial {d D : ℕ} (hd : D ≤ 32700) (hi : width d ≤ (D+2)^2) :
    Covers (part d D 0) (width d) := by
  intro q hq
  rw [part_spec hd (.inl rfl) (by simpa) (by rfl) hq, zero_add, and_iff_right (Nat.zero_le q)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed :
    wins 0 10 = 4 ∧ wins 0 100 = 13 ∧ wins 0 1000 = 52 ∧
    wins 0 10000 = 259 ∧ wins 0 100000 = 1595 := by
  have r1 : wins 0 10 = 4 := by decide +kernel
  have s : wins 10 32 = 3 := by decide +kernel
  have w2 : wins 32 100 = 6 := by
    exact (query (initial (d:=0) (D:=24) (by decide) (by decide))
      (b:=0) (d:=0) (D:=24) (xs:=[]) (by decide) (.inl rfl) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp) (.inl rfl)).symm.trans (by decide +kernel)
  have w3 : wins 100 1000 = 39 :=
    piece (initial (d:=1) (D:=32) (by decide) (by decide))
      (b:=0) (d:=1) (D:=32) valid (by decide) (by decide +kernel)
  have w4 : wins 1000 10000 = 207 :=
    piece (initial (d:=5) (D:=128) (by decide) (by decide))
      (b:=0) (d:=5) (D:=128) valid (by decide) (by decide +kernel)
  have w5 : wins 10000 100000 = 1336 :=
    piece (initial (d:=8) (D:=364) (by decide) (by decide))
      (b:=0) (d:=8) (D:=364) valid (by decide) (by decide +kernel)
  have r2 := extend (extend r1 s (by decide) (by decide)) w2 (by decide) (by decide)
  have r3 := extend r2 w3 (by decide) (by decide)
  have r4 := extend r3 w4 (by decide) (by decide)
  have r5 := extend r4 w5 (by decide) (by decide)
  exact ⟨r1,r2,r3,r4,r5⟩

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
def tables : List ℕ := eval% (List.range' 0 96).map stencil

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
def mats : List ℕ := eval% (List.range 96).map make

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
def big := eval% ((mats[0]! * (((((mats[1]! * mats[2]!) * (mats[3]! * mats[4]!)) * ((mats[5]! * mats[6]!) * (mats[7]! * mats[8]!))) * (((mats[9]! * mats[10]!) * (mats[11]! * mats[12]!)) * ((mats[13]! * mats[14]!) * (mats[15]! * mats[16]!)))) * ((((mats[17]! * mats[18]!) * (mats[19]! * mats[20]!)) * ((mats[21]! * mats[22]!) * (mats[23]! * mats[24]!))) * (((mats[25]! * mats[26]!) * (mats[27]! * mats[28]!)) * ((mats[29]! * mats[30]!) * (mats[31]! * mats[32]!)))))) * ((((((mats[33]! * mats[34]!) * (mats[35]! * mats[36]!)) * ((mats[37]! * mats[38]!) * (mats[39]! * mats[40]!))) * (((mats[41]! * mats[42]!) * (mats[43]! * mats[44]!)) * ((mats[45]! * mats[46]!) * (mats[47]! * mats[48]!)))) * ((((mats[49]! * mats[50]!) * (mats[51]! * mats[52]!)) * ((mats[53]! * mats[54]!) * (mats[55]! * mats[56]!))) * (((mats[57]! * mats[58]!) * (mats[59]! * mats[60]!)) * ((mats[61]! * mats[62]!) * (mats[63]! * mats[64]!))))) * (((((mats[65]! * mats[66]!) * (mats[67]! * mats[68]!)) * ((mats[69]! * mats[70]!) * (mats[71]! * mats[72]!))) * (((mats[73]! * mats[74]!) * (mats[75]! * mats[76]!)) * ((mats[77]! * mats[78]!) * (mats[79]! * mats[80]!)))) * (((mats[81]! * (mats[82]! * mats[83]!)) * ((mats[84]! * mats[85]!) * (mats[86]! * mats[87]!))) * (((mats[88]! * mats[89]!) * (mats[90]! * mats[91]!)) * ((mats[92]! * mats[93]!) * (mats[94]! * mats[95]!)))))))

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem checkpoints :
    wins 0 10 = 4 ∧ wins 0 100 = 13 ∧ wins 0 1000 = 52 ∧
    wins 0 10000 = 259 ∧ wins 0 100000 = 1595 ∧ wins 0 1000000 = 10548 ∧
    wins 0 10000000 = 74914 ∧ wins 0 100000000 = 563533 ∧ wins 0 99797504 = 562505 := by
  have t0 : tables[0]! = stencil 0 := by decide +kernel
  have first0 : Band 0 1 mats[0]! := by
    have l0 : Band 0 1 mats[0]! := certify (by decide) (by decide) t0 (by decide +kernel)
    exact l0

  have t1 : tables[1]! = stencil 1 := by decide +kernel
  have l1 : Band 1 2 mats[1]! := certify (by decide) (by decide) t1 (by decide +kernel)
  have t2 : tables[2]! = stencil 2 := by decide +kernel
  have l2 : Band 2 3 mats[2]! := certify (by decide) (by decide) t2 (by decide +kernel)
  have t3 : tables[3]! = stencil 3 := by decide +kernel
  have l3 : Band 3 4 mats[3]! := certify (by decide) (by decide) t3 (by decide +kernel)
  have t4 : tables[4]! = stencil 4 := by decide +kernel
  have l4 : Band 4 5 mats[4]! := certify (by decide) (by decide) t4 (by decide +kernel)
  have t5 : tables[5]! = stencil 5 := by decide +kernel
  have l5 : Band 5 6 mats[5]! := certify (by decide) (by decide) t5 (by decide +kernel)
  have t6 : tables[6]! = stencil 6 := by decide +kernel
  have l6 : Band 6 7 mats[6]! := certify (by decide) (by decide) t6 (by decide +kernel)
  have t7 : tables[7]! = stencil 7 := by decide +kernel
  have l7 : Band 7 8 mats[7]! := certify (by decide) (by decide) t7 (by decide +kernel)
  have t8 : tables[8]! = stencil 8 := by decide +kernel
  have l8 : Band 8 9 mats[8]! := certify (by decide) (by decide) t8 (by decide +kernel)
  have t9 : tables[9]! = stencil 9 := by decide +kernel
  have l9 : Band 9 10 mats[9]! := certify (by decide) (by decide) t9 (by decide +kernel)
  have t10 : tables[10]! = stencil 10 := by decide +kernel
  have l10 : Band 10 11 mats[10]! := certify (by decide) (by decide) t10 (by decide +kernel)
  have t11 : tables[11]! = stencil 11 := by decide +kernel
  have l11 : Band 11 12 mats[11]! := certify (by decide) (by decide) t11 (by decide +kernel)
  have t12 : tables[12]! = stencil 12 := by decide +kernel
  have l12 : Band 12 13 mats[12]! := certify (by decide) (by decide) t12 (by decide +kernel)
  have t13 : tables[13]! = stencil 13 := by decide +kernel
  have l13 : Band 13 14 mats[13]! := certify (by decide) (by decide) t13 (by decide +kernel)
  have t14 : tables[14]! = stencil 14 := by decide +kernel
  have l14 : Band 14 15 mats[14]! := certify (by decide) (by decide) t14 (by decide +kernel)
  have t15 : tables[15]! = stencil 15 := by decide +kernel
  have l15 : Band 15 16 mats[15]! := certify (by decide) (by decide) t15 (by decide +kernel)
  have t16 : tables[16]! = stencil 16 := by decide +kernel
  have l16 : Band 16 17 mats[16]! := certify (by decide) (by decide) t16 (by decide +kernel)
  have z1_3 := combine l1 l2 (by decide) (by decide) rfl
  have z3_5 := combine l3 l4 (by decide) (by decide) rfl
  have z1_5 := combine z1_3 z3_5 (by decide) (by decide) rfl
  have z5_7 := combine l5 l6 (by decide) (by decide) rfl
  have z7_9 := combine l7 l8 (by decide) (by decide) rfl
  have z5_9 := combine z5_7 z7_9 (by decide) (by decide) rfl
  have z1_9 := combine z1_5 z5_9 (by decide) (by decide) rfl
  have z9_11 := combine l9 l10 (by decide) (by decide) rfl
  have z11_13 := combine l11 l12 (by decide) (by decide) rfl
  have z9_13 := combine z9_11 z11_13 (by decide) (by decide) rfl
  have z13_15 := combine l13 l14 (by decide) (by decide) rfl
  have z15_17 := combine l15 l16 (by decide) (by decide) rfl
  have z13_17 := combine z13_15 z15_17 (by decide) (by decide) rfl
  have z9_17 := combine z9_13 z13_17 (by decide) (by decide) rfl
  have z1_17 := combine z1_9 z9_17 (by decide) (by decide) rfl
  have t17 : tables[17]! = stencil 17 := by decide +kernel
  have l17 : Band 17 18 mats[17]! := certify (by decide) (by decide) t17 (by decide +kernel)
  have t18 : tables[18]! = stencil 18 := by decide +kernel
  have l18 : Band 18 19 mats[18]! := certify (by decide) (by decide) t18 (by decide +kernel)
  have t19 : tables[19]! = stencil 19 := by decide +kernel
  have l19 : Band 19 20 mats[19]! := certify (by decide) (by decide) t19 (by decide +kernel)
  have t20 : tables[20]! = stencil 20 := by decide +kernel
  have l20 : Band 20 21 mats[20]! := certify (by decide) (by decide) t20 (by decide +kernel)
  have t21 : tables[21]! = stencil 21 := by decide +kernel
  have l21 : Band 21 22 mats[21]! := certify (by decide) (by decide) t21 (by decide +kernel)
  have t22 : tables[22]! = stencil 22 := by decide +kernel
  have l22 : Band 22 23 mats[22]! := certify (by decide) (by decide) t22 (by decide +kernel)
  have t23 : tables[23]! = stencil 23 := by decide +kernel
  have l23 : Band 23 24 mats[23]! := certify (by decide) (by decide) t23 (by decide +kernel)
  have t24 : tables[24]! = stencil 24 := by decide +kernel
  have l24 : Band 24 25 mats[24]! := certify (by decide) (by decide) t24 (by decide +kernel)
  have t25 : tables[25]! = stencil 25 := by decide +kernel
  have l25 : Band 25 26 mats[25]! := certify (by decide) (by decide) t25 (by decide +kernel)
  have t26 : tables[26]! = stencil 26 := by decide +kernel
  have l26 : Band 26 27 mats[26]! := certify (by decide) (by decide) t26 (by decide +kernel)
  have t27 : tables[27]! = stencil 27 := by decide +kernel
  have l27 : Band 27 28 mats[27]! := certify (by decide) (by decide) t27 (by decide +kernel)
  have t28 : tables[28]! = stencil 28 := by decide +kernel
  have l28 : Band 28 29 mats[28]! := certify (by decide) (by decide) t28 (by decide +kernel)
  have t29 : tables[29]! = stencil 29 := by decide +kernel
  have l29 : Band 29 30 mats[29]! := certify (by decide) (by decide) t29 (by decide +kernel)
  have t30 : tables[30]! = stencil 30 := by decide +kernel
  have l30 : Band 30 31 mats[30]! := certify (by decide) (by decide) t30 (by decide +kernel)
  have t31 : tables[31]! = stencil 31 := by decide +kernel
  have l31 : Band 31 32 mats[31]! := certify (by decide) (by decide) t31 (by decide +kernel)
  have t32 : tables[32]! = stencil 32 := by decide +kernel
  have l32 : Band 32 33 mats[32]! := certify (by decide) (by decide) t32 (by decide +kernel)
  have z17_19 := combine l17 l18 (by decide) (by decide) rfl
  have z19_21 := combine l19 l20 (by decide) (by decide) rfl
  have z17_21 := combine z17_19 z19_21 (by decide) (by decide) rfl
  have z21_23 := combine l21 l22 (by decide) (by decide) rfl
  have z23_25 := combine l23 l24 (by decide) (by decide) rfl
  have z21_25 := combine z21_23 z23_25 (by decide) (by decide) rfl
  have z17_25 := combine z17_21 z21_25 (by decide) (by decide) rfl
  have z25_27 := combine l25 l26 (by decide) (by decide) rfl
  have z27_29 := combine l27 l28 (by decide) (by decide) rfl
  have z25_29 := combine z25_27 z27_29 (by decide) (by decide) rfl
  have z29_31 := combine l29 l30 (by decide) (by decide) rfl
  have z31_33 := combine l31 l32 (by decide) (by decide) rfl
  have z29_33 := combine z29_31 z31_33 (by decide) (by decide) rfl
  have z25_33 := combine z25_29 z29_33 (by decide) (by decide) rfl
  have z17_33 := combine z17_25 z25_33 (by decide) (by decide) rfl
  have t33 : tables[33]! = stencil 33 := by decide +kernel
  have l33 : Band 33 34 mats[33]! := certify (by decide) (by decide) t33 (by decide +kernel)
  have t34 : tables[34]! = stencil 34 := by decide +kernel
  have l34 : Band 34 35 mats[34]! := certify (by decide) (by decide) t34 (by decide +kernel)
  have t35 : tables[35]! = stencil 35 := by decide +kernel
  have l35 : Band 35 36 mats[35]! := certify (by decide) (by decide) t35 (by decide +kernel)
  have t36 : tables[36]! = stencil 36 := by decide +kernel
  have l36 : Band 36 37 mats[36]! := certify (by decide) (by decide) t36 (by decide +kernel)
  have t37 : tables[37]! = stencil 37 := by decide +kernel
  have l37 : Band 37 38 mats[37]! := certify (by decide) (by decide) t37 (by decide +kernel)
  have t38 : tables[38]! = stencil 38 := by decide +kernel
  have l38 : Band 38 39 mats[38]! := certify (by decide) (by decide) t38 (by decide +kernel)
  have t39 : tables[39]! = stencil 39 := by decide +kernel
  have l39 : Band 39 40 mats[39]! := certify (by decide) (by decide) t39 (by decide +kernel)
  have t40 : tables[40]! = stencil 40 := by decide +kernel
  have l40 : Band 40 41 mats[40]! := certify (by decide) (by decide) t40 (by decide +kernel)
  have t41 : tables[41]! = stencil 41 := by decide +kernel
  have l41 : Band 41 42 mats[41]! := certify (by decide) (by decide) t41 (by decide +kernel)
  have t42 : tables[42]! = stencil 42 := by decide +kernel
  have l42 : Band 42 43 mats[42]! := certify (by decide) (by decide) t42 (by decide +kernel)
  have t43 : tables[43]! = stencil 43 := by decide +kernel
  have l43 : Band 43 44 mats[43]! := certify (by decide) (by decide) t43 (by decide +kernel)
  have t44 : tables[44]! = stencil 44 := by decide +kernel
  have l44 : Band 44 45 mats[44]! := certify (by decide) (by decide) t44 (by decide +kernel)
  have t45 : tables[45]! = stencil 45 := by decide +kernel
  have l45 : Band 45 46 mats[45]! := certify (by decide) (by decide) t45 (by decide +kernel)
  have t46 : tables[46]! = stencil 46 := by decide +kernel
  have l46 : Band 46 47 mats[46]! := certify (by decide) (by decide) t46 (by decide +kernel)
  have t47 : tables[47]! = stencil 47 := by decide +kernel
  have l47 : Band 47 48 mats[47]! := certify (by decide) (by decide) t47 (by decide +kernel)
  have t48 : tables[48]! = stencil 48 := by decide +kernel
  have l48 : Band 48 49 mats[48]! := certify (by decide) (by decide) t48 (by decide +kernel)
  have z33_35 := combine l33 l34 (by decide) (by decide) rfl
  have z35_37 := combine l35 l36 (by decide) (by decide) rfl
  have z33_37 := combine z33_35 z35_37 (by decide) (by decide) rfl
  have z37_39 := combine l37 l38 (by decide) (by decide) rfl
  have z39_41 := combine l39 l40 (by decide) (by decide) rfl
  have z37_41 := combine z37_39 z39_41 (by decide) (by decide) rfl
  have z33_41 := combine z33_37 z37_41 (by decide) (by decide) rfl
  have z41_43 := combine l41 l42 (by decide) (by decide) rfl
  have z43_45 := combine l43 l44 (by decide) (by decide) rfl
  have z41_45 := combine z41_43 z43_45 (by decide) (by decide) rfl
  have z45_47 := combine l45 l46 (by decide) (by decide) rfl
  have z47_49 := combine l47 l48 (by decide) (by decide) rfl
  have z45_49 := combine z45_47 z47_49 (by decide) (by decide) rfl
  have z41_49 := combine z41_45 z45_49 (by decide) (by decide) rfl
  have z33_49 := combine z33_41 z41_49 (by decide) (by decide) rfl
  have t49 : tables[49]! = stencil 49 := by decide +kernel
  have l49 : Band 49 50 mats[49]! := certify (by decide) (by decide) t49 (by decide +kernel)
  have t50 : tables[50]! = stencil 50 := by decide +kernel
  have l50 : Band 50 51 mats[50]! := certify (by decide) (by decide) t50 (by decide +kernel)
  have t51 : tables[51]! = stencil 51 := by decide +kernel
  have l51 : Band 51 52 mats[51]! := certify (by decide) (by decide) t51 (by decide +kernel)
  have t52 : tables[52]! = stencil 52 := by decide +kernel
  have l52 : Band 52 53 mats[52]! := certify (by decide) (by decide) t52 (by decide +kernel)
  have t53 : tables[53]! = stencil 53 := by decide +kernel
  have l53 : Band 53 54 mats[53]! := certify (by decide) (by decide) t53 (by decide +kernel)
  have t54 : tables[54]! = stencil 54 := by decide +kernel
  have l54 : Band 54 55 mats[54]! := certify (by decide) (by decide) t54 (by decide +kernel)
  have t55 : tables[55]! = stencil 55 := by decide +kernel
  have l55 : Band 55 56 mats[55]! := certify (by decide) (by decide) t55 (by decide +kernel)
  have t56 : tables[56]! = stencil 56 := by decide +kernel
  have l56 : Band 56 57 mats[56]! := certify (by decide) (by decide) t56 (by decide +kernel)
  have t57 : tables[57]! = stencil 57 := by decide +kernel
  have l57 : Band 57 58 mats[57]! := certify (by decide) (by decide) t57 (by decide +kernel)
  have t58 : tables[58]! = stencil 58 := by decide +kernel
  have l58 : Band 58 59 mats[58]! := certify (by decide) (by decide) t58 (by decide +kernel)
  have t59 : tables[59]! = stencil 59 := by decide +kernel
  have l59 : Band 59 60 mats[59]! := certify (by decide) (by decide) t59 (by decide +kernel)
  have t60 : tables[60]! = stencil 60 := by decide +kernel
  have l60 : Band 60 61 mats[60]! := certify (by decide) (by decide) t60 (by decide +kernel)
  have t61 : tables[61]! = stencil 61 := by decide +kernel
  have l61 : Band 61 62 mats[61]! := certify (by decide) (by decide) t61 (by decide +kernel)
  have t62 : tables[62]! = stencil 62 := by decide +kernel
  have l62 : Band 62 63 mats[62]! := certify (by decide) (by decide) t62 (by decide +kernel)
  have t63 : tables[63]! = stencil 63 := by decide +kernel
  have l63 : Band 63 64 mats[63]! := certify (by decide) (by decide) t63 (by decide +kernel)
  have t64 : tables[64]! = stencil 64 := by decide +kernel
  have l64 : Band 64 65 mats[64]! := certify (by decide) (by decide) t64 (by decide +kernel)
  have z49_51 := combine l49 l50 (by decide) (by decide) rfl
  have z51_53 := combine l51 l52 (by decide) (by decide) rfl
  have z49_53 := combine z49_51 z51_53 (by decide) (by decide) rfl
  have z53_55 := combine l53 l54 (by decide) (by decide) rfl
  have z55_57 := combine l55 l56 (by decide) (by decide) rfl
  have z53_57 := combine z53_55 z55_57 (by decide) (by decide) rfl
  have z49_57 := combine z49_53 z53_57 (by decide) (by decide) rfl
  have z57_59 := combine l57 l58 (by decide) (by decide) rfl
  have z59_61 := combine l59 l60 (by decide) (by decide) rfl
  have z57_61 := combine z57_59 z59_61 (by decide) (by decide) rfl
  have z61_63 := combine l61 l62 (by decide) (by decide) rfl
  have z63_65 := combine l63 l64 (by decide) (by decide) rfl
  have z61_65 := combine z61_63 z63_65 (by decide) (by decide) rfl
  have z57_65 := combine z57_61 z61_65 (by decide) (by decide) rfl
  have z49_65 := combine z49_57 z57_65 (by decide) (by decide) rfl
  have t65 : tables[65]! = stencil 65 := by decide +kernel
  have l65 : Band 65 66 mats[65]! := certify (by decide) (by decide) t65 (by decide +kernel)
  have t66 : tables[66]! = stencil 66 := by decide +kernel
  have l66 : Band 66 67 mats[66]! := certify (by decide) (by decide) t66 (by decide +kernel)
  have t67 : tables[67]! = stencil 67 := by decide +kernel
  have l67 : Band 67 68 mats[67]! := certify (by decide) (by decide) t67 (by decide +kernel)
  have t68 : tables[68]! = stencil 68 := by decide +kernel
  have l68 : Band 68 69 mats[68]! := certify (by decide) (by decide) t68 (by decide +kernel)
  have t69 : tables[69]! = stencil 69 := by decide +kernel
  have l69 : Band 69 70 mats[69]! := certify (by decide) (by decide) t69 (by decide +kernel)
  have t70 : tables[70]! = stencil 70 := by decide +kernel
  have l70 : Band 70 71 mats[70]! := certify (by decide) (by decide) t70 (by decide +kernel)
  have t71 : tables[71]! = stencil 71 := by decide +kernel
  have l71 : Band 71 72 mats[71]! := certify (by decide) (by decide) t71 (by decide +kernel)
  have t72 : tables[72]! = stencil 72 := by decide +kernel
  have l72 : Band 72 73 mats[72]! := certify (by decide) (by decide) t72 (by decide +kernel)
  have t73 : tables[73]! = stencil 73 := by decide +kernel
  have l73 : Band 73 74 mats[73]! := certify (by decide) (by decide) t73 (by decide +kernel)
  have t74 : tables[74]! = stencil 74 := by decide +kernel
  have l74 : Band 74 75 mats[74]! := certify (by decide) (by decide) t74 (by decide +kernel)
  have t75 : tables[75]! = stencil 75 := by decide +kernel
  have l75 : Band 75 76 mats[75]! := certify (by decide) (by decide) t75 (by decide +kernel)
  have t76 : tables[76]! = stencil 76 := by decide +kernel
  have l76 : Band 76 77 mats[76]! := certify (by decide) (by decide) t76 (by decide +kernel)
  have t77 : tables[77]! = stencil 77 := by decide +kernel
  have l77 : Band 77 78 mats[77]! := certify (by decide) (by decide) t77 (by decide +kernel)
  have t78 : tables[78]! = stencil 78 := by decide +kernel
  have l78 : Band 78 79 mats[78]! := certify (by decide) (by decide) t78 (by decide +kernel)
  have t79 : tables[79]! = stencil 79 := by decide +kernel
  have l79 : Band 79 80 mats[79]! := certify (by decide) (by decide) t79 (by decide +kernel)
  have t80 : tables[80]! = stencil 80 := by decide +kernel
  have l80 : Band 80 81 mats[80]! := certify (by decide) (by decide) t80 (by decide +kernel)
  have z65_67 := combine l65 l66 (by decide) (by decide) rfl
  have z67_69 := combine l67 l68 (by decide) (by decide) rfl
  have z65_69 := combine z65_67 z67_69 (by decide) (by decide) rfl
  have z69_71 := combine l69 l70 (by decide) (by decide) rfl
  have z71_73 := combine l71 l72 (by decide) (by decide) rfl
  have z69_73 := combine z69_71 z71_73 (by decide) (by decide) rfl
  have z65_73 := combine z65_69 z69_73 (by decide) (by decide) rfl
  have z73_75 := combine l73 l74 (by decide) (by decide) rfl
  have z75_77 := combine l75 l76 (by decide) (by decide) rfl
  have z73_77 := combine z73_75 z75_77 (by decide) (by decide) rfl
  have z77_79 := combine l77 l78 (by decide) (by decide) rfl
  have z79_81 := combine l79 l80 (by decide) (by decide) rfl
  have z77_81 := combine z77_79 z79_81 (by decide) (by decide) rfl
  have z73_81 := combine z73_77 z77_81 (by decide) (by decide) rfl
  have z65_81 := combine z65_73 z73_81 (by decide) (by decide) rfl
  have t81 : tables[81]! = stencil 81 := by decide +kernel
  have l81 : Band 81 82 mats[81]! := certify (by decide) (by decide) t81 (by decide +kernel)
  have t82 : tables[82]! = stencil 82 := by decide +kernel
  have l82 : Band 82 83 mats[82]! := certify (by decide) (by decide) t82 (by decide +kernel)
  have t83 : tables[83]! = stencil 83 := by decide +kernel
  have l83 : Band 83 84 mats[83]! := certify (by decide) (by decide) t83 (by decide +kernel)
  have t84 : tables[84]! = stencil 84 := by decide +kernel
  have l84 : Band 84 85 mats[84]! := certify (by decide) (by decide) t84 (by decide +kernel)
  have t85 : tables[85]! = stencil 85 := by decide +kernel
  have l85 : Band 85 86 mats[85]! := certify (by decide) (by decide) t85 (by decide +kernel)
  have t86 : tables[86]! = stencil 86 := by decide +kernel
  have l86 : Band 86 87 mats[86]! := certify (by decide) (by decide) t86 (by decide +kernel)
  have t87 : tables[87]! = stencil 87 := by decide +kernel
  have l87 : Band 87 88 mats[87]! := certify (by decide) (by decide) t87 (by decide +kernel)
  have t88 : tables[88]! = stencil 88 := by decide +kernel
  have l88 : Band 88 89 mats[88]! := certify (by decide) (by decide) t88 (by decide +kernel)
  have t89 : tables[89]! = stencil 89 := by decide +kernel
  have l89 : Band 89 90 mats[89]! := certify (by decide) (by decide) t89 (by decide +kernel)
  have t90 : tables[90]! = stencil 90 := by decide +kernel
  have l90 : Band 90 91 mats[90]! := certify (by decide) (by decide) t90 (by decide +kernel)
  have t91 : tables[91]! = stencil 91 := by decide +kernel
  have l91 : Band 91 92 mats[91]! := certify (by decide) (by decide) t91 (by decide +kernel)
  have t92 : tables[92]! = stencil 92 := by decide +kernel
  have l92 : Band 92 93 mats[92]! := certify (by decide) (by decide) t92 (by decide +kernel)
  have t93 : tables[93]! = stencil 93 := by decide +kernel
  have l93 : Band 93 94 mats[93]! := certify (by decide) (by decide) t93 (by decide +kernel)
  have t94 : tables[94]! = stencil 94 := by decide +kernel
  have l94 : Band 94 95 mats[94]! := certify (by decide) (by decide) t94 (by decide +kernel)
  have t95 : tables[95]! = stencil 95 := by decide +kernel
  have l95 : Band 95 96 mats[95]! := certify (by decide) (by decide) t95 (by decide +kernel)
  have z82_84 := combine l82 l83 (by decide) (by decide) rfl
  have z81_84 := combine l81 z82_84 (by decide) (by decide) rfl
  have z84_86 := combine l84 l85 (by decide) (by decide) rfl
  have z86_88 := combine l86 l87 (by decide) (by decide) rfl
  have z84_88 := combine z84_86 z86_88 (by decide) (by decide) rfl
  have z81_88 := combine z81_84 z84_88 (by decide) (by decide) rfl
  have z88_90 := combine l88 l89 (by decide) (by decide) rfl
  have z90_92 := combine l90 l91 (by decide) (by decide) rfl
  have z88_92 := combine z88_90 z90_92 (by decide) (by decide) rfl
  have z92_94 := combine l92 l93 (by decide) (by decide) rfl
  have z94_96 := combine l94 l95 (by decide) (by decide) rfl
  have z92_96 := combine z92_94 z94_96 (by decide) (by decide) rfl
  have z88_96 := combine z88_92 z92_96 (by decide) (by decide) rfl
  have z81_96 := combine z81_88 z88_96 (by decide) (by decide) rfl
  have z1_33 := combine z1_17 z17_33 (by decide) (by decide) rfl
  have z0_33 := combine first0 z1_33 (by decide) (by decide) rfl
  have z33_65 := combine z33_49 z49_65 (by decide) (by decide) rfl
  have z65_96 := combine z65_81 z81_96 (by decide) (by decide) rfl
  have z33_96 := combine z33_65 z65_96 (by decide) (by decide) rfl
  have z0_96 := combine z0_33 z33_96 (by decide) (by decide) rfl
  have complete : Covers big 100663296 := by
    rw [show big = ((mats[0]! * (((((mats[1]! * mats[2]!) * (mats[3]! * mats[4]!)) * ((mats[5]! * mats[6]!) * (mats[7]! * mats[8]!))) * (((mats[9]! * mats[10]!) * (mats[11]! * mats[12]!)) * ((mats[13]! * mats[14]!) * (mats[15]! * mats[16]!)))) * ((((mats[17]! * mats[18]!) * (mats[19]! * mats[20]!)) * ((mats[21]! * mats[22]!) * (mats[23]! * mats[24]!))) * (((mats[25]! * mats[26]!) * (mats[27]! * mats[28]!)) * ((mats[29]! * mats[30]!) * (mats[31]! * mats[32]!)))))) * ((((((mats[33]! * mats[34]!) * (mats[35]! * mats[36]!)) * ((mats[37]! * mats[38]!) * (mats[39]! * mats[40]!))) * (((mats[41]! * mats[42]!) * (mats[43]! * mats[44]!)) * ((mats[45]! * mats[46]!) * (mats[47]! * mats[48]!)))) * ((((mats[49]! * mats[50]!) * (mats[51]! * mats[52]!)) * ((mats[53]! * mats[54]!) * (mats[55]! * mats[56]!))) * (((mats[57]! * mats[58]!) * (mats[59]! * mats[60]!)) * ((mats[61]! * mats[62]!) * (mats[63]! * mats[64]!))))) * (((((mats[65]! * mats[66]!) * (mats[67]! * mats[68]!)) * ((mats[69]! * mats[70]!) * (mats[71]! * mats[72]!))) * (((mats[73]! * mats[74]!) * (mats[75]! * mats[76]!)) * ((mats[77]! * mats[78]!) * (mats[79]! * mats[80]!)))) * (((mats[81]! * (mats[82]! * mats[83]!)) * ((mats[84]! * mats[85]!) * (mats[86]! * mats[87]!))) * (((mats[88]! * mats[89]!) * (mats[90]! * mats[91]!)) * ((mats[92]! * mats[93]!) * (mats[94]! * mats[95]!))))))) by decide +kernel]
    exact band_covered z0_96 (by decide)
  obtain ⟨r1,r2,r3,r4,r5⟩ := seed
  have win0 : wins 100000 1000000 = 8953 :=
    reuse complete valid t0 (by decide +kernel) (by decide +kernel)
  have add0 : wins 0 1000000 = 10548 := extend r5 win0 (by decide) (by decide)
  have win1 : wins 1000000 1048576 = 444 :=
    reuse complete valid t0 (by decide +kernel) (by decide +kernel)
  have add1 : wins 0 1048576 = 10992 := extend add0 win1 (by decide) (by decide)
  have win2 : wins 1048576 2097152 = 8743 :=
    reuse complete valid t1 (by decide +kernel) (by decide +kernel)
  have add2 : wins 0 2097152 = 19735 := extend add1 win2 (by decide) (by decide)
  have win3 : wins 2097152 3145728 = 8137 :=
    reuse complete valid t2 (by decide +kernel) (by decide +kernel)
  have add3 : wins 0 3145728 = 27872 := extend add2 win3 (by decide) (by decide)
  have win4 : wins 3145728 4194304 = 7753 :=
    reuse complete valid t3 (by decide +kernel) (by decide +kernel)
  have add4 : wins 0 4194304 = 35625 := extend add3 win4 (by decide) (by decide)
  have win5 : wins 4194304 5242880 = 7465 :=
    reuse complete valid t4 (by decide +kernel) (by decide +kernel)
  have add5 : wins 0 5242880 = 43090 := extend add4 win5 (by decide) (by decide)
  have win6 : wins 5242880 6291456 = 7219 :=
    reuse complete valid t5 (by decide +kernel) (by decide +kernel)
  have add6 : wins 0 6291456 = 50309 := extend add5 win6 (by decide) (by decide)
  have win7 : wins 6291456 7340032 = 7105 :=
    reuse complete valid t6 (by decide +kernel) (by decide +kernel)
  have add7 : wins 0 7340032 = 57414 := extend add6 win7 (by decide) (by decide)
  have win8 : wins 7340032 8388608 = 6970 :=
    reuse complete valid t7 (by decide +kernel) (by decide +kernel)
  have add8 : wins 0 8388608 = 64384 := extend add7 win8 (by decide) (by decide)
  have win9 : wins 8388608 9437184 = 6861 :=
    reuse complete valid t8 (by decide +kernel) (by decide +kernel)
  have add9 : wins 0 9437184 = 71245 := extend add8 win9 (by decide) (by decide)
  have win10 : wins 9437184 10000000 = 3669 :=
    reuse complete valid t9 (by decide +kernel) (by decide +kernel)
  have add10 : wins 0 10000000 = 74914 := extend add9 win10 (by decide) (by decide)
  have win11 : wins 10000000 10485760 = 3209 :=
    reuse complete valid t9 (by decide +kernel) (by decide +kernel)
  have add11 : wins 0 10485760 = 78123 := extend add10 win11 (by decide) (by decide)
  have win12 : wins 10485760 11534336 = 6620 :=
    reuse complete valid t10 (by decide +kernel) (by decide +kernel)
  have add12 : wins 0 11534336 = 84743 := extend add11 win12 (by decide) (by decide)
  have win13 : wins 11534336 12582912 = 6571 :=
    reuse complete valid t11 (by decide +kernel) (by decide +kernel)
  have add13 : wins 0 12582912 = 91314 := extend add12 win13 (by decide) (by decide)
  have win14 : wins 12582912 13631488 = 6646 :=
    reuse complete valid t12 (by decide +kernel) (by decide +kernel)
  have add14 : wins 0 13631488 = 97960 := extend add13 win14 (by decide) (by decide)
  have win15 : wins 13631488 14680064 = 6640 :=
    reuse complete valid t13 (by decide +kernel) (by decide +kernel)
  have add15 : wins 0 14680064 = 104600 := extend add14 win15 (by decide) (by decide)
  have win16 : wins 14680064 15728640 = 6546 :=
    reuse complete valid t14 (by decide +kernel) (by decide +kernel)
  have add16 : wins 0 15728640 = 111146 := extend add15 win16 (by decide) (by decide)
  have win17 : wins 15728640 16777216 = 6430 :=
    reuse complete valid t15 (by decide +kernel) (by decide +kernel)
  have add17 : wins 0 16777216 = 117576 := extend add16 win17 (by decide) (by decide)
  have win18 : wins 16777216 17825792 = 6403 :=
    reuse complete valid t16 (by decide +kernel) (by decide +kernel)
  have add18 : wins 0 17825792 = 123979 := extend add17 win18 (by decide) (by decide)
  have win19 : wins 17825792 18874368 = 6380 :=
    reuse complete valid t17 (by decide +kernel) (by decide +kernel)
  have add19 : wins 0 18874368 = 130359 := extend add18 win19 (by decide) (by decide)
  have win20 : wins 18874368 19922944 = 6243 :=
    reuse complete valid t18 (by decide +kernel) (by decide +kernel)
  have add20 : wins 0 19922944 = 136602 := extend add19 win20 (by decide) (by decide)
  have win21 : wins 19922944 20971520 = 6235 :=
    reuse complete valid t19 (by decide +kernel) (by decide +kernel)
  have add21 : wins 0 20971520 = 142837 := extend add20 win21 (by decide) (by decide)
  have win22 : wins 20971520 22020096 = 6120 :=
    reuse complete valid t20 (by decide +kernel) (by decide +kernel)
  have add22 : wins 0 22020096 = 148957 := extend add21 win22 (by decide) (by decide)
  have win23 : wins 22020096 23068672 = 6138 :=
    reuse complete valid t21 (by decide +kernel) (by decide +kernel)
  have add23 : wins 0 23068672 = 155095 := extend add22 win23 (by decide) (by decide)
  have win24 : wins 23068672 24117248 = 6155 :=
    reuse complete valid t22 (by decide +kernel) (by decide +kernel)
  have add24 : wins 0 24117248 = 161250 := extend add23 win24 (by decide) (by decide)
  have win25 : wins 24117248 25165824 = 6107 :=
    reuse complete valid t23 (by decide +kernel) (by decide +kernel)
  have add25 : wins 0 25165824 = 167357 := extend add24 win25 (by decide) (by decide)
  have win26 : wins 25165824 26214400 = 6114 :=
    reuse complete valid t24 (by decide +kernel) (by decide +kernel)
  have add26 : wins 0 26214400 = 173471 := extend add25 win26 (by decide) (by decide)
  have win27 : wins 26214400 27262976 = 6058 :=
    reuse complete valid t25 (by decide +kernel) (by decide +kernel)
  have add27 : wins 0 27262976 = 179529 := extend add26 win27 (by decide) (by decide)
  have win28 : wins 27262976 28311552 = 6009 :=
    reuse complete valid t26 (by decide +kernel) (by decide +kernel)
  have add28 : wins 0 28311552 = 185538 := extend add27 win28 (by decide) (by decide)
  have win29 : wins 28311552 29360128 = 5890 :=
    reuse complete valid t27 (by decide +kernel) (by decide +kernel)
  have add29 : wins 0 29360128 = 191428 := extend add28 win29 (by decide) (by decide)
  have win30 : wins 29360128 30408704 = 6080 :=
    reuse complete valid t28 (by decide +kernel) (by decide +kernel)
  have add30 : wins 0 30408704 = 197508 := extend add29 win30 (by decide) (by decide)
  have win31 : wins 30408704 31457280 = 6033 :=
    reuse complete valid t29 (by decide +kernel) (by decide +kernel)
  have add31 : wins 0 31457280 = 203541 := extend add30 win31 (by decide) (by decide)
  have win32 : wins 31457280 32505856 = 5941 :=
    reuse complete valid t30 (by decide +kernel) (by decide +kernel)
  have add32 : wins 0 32505856 = 209482 := extend add31 win32 (by decide) (by decide)
  have win33 : wins 32505856 33554432 = 5990 :=
    reuse complete valid t31 (by decide +kernel) (by decide +kernel)
  have add33 : wins 0 33554432 = 215472 := extend add32 win33 (by decide) (by decide)
  have win34 : wins 33554432 34603008 = 5986 :=
    reuse complete valid t32 (by decide +kernel) (by decide +kernel)
  have add34 : wins 0 34603008 = 221458 := extend add33 win34 (by decide) (by decide)
  have win35 : wins 34603008 35651584 = 5843 :=
    reuse complete valid t33 (by decide +kernel) (by decide +kernel)
  have add35 : wins 0 35651584 = 227301 := extend add34 win35 (by decide) (by decide)
  have win36 : wins 35651584 36700160 = 5900 :=
    reuse complete valid t34 (by decide +kernel) (by decide +kernel)
  have add36 : wins 0 36700160 = 233201 := extend add35 win36 (by decide) (by decide)
  have win37 : wins 36700160 37748736 = 5847 :=
    reuse complete valid t35 (by decide +kernel) (by decide +kernel)
  have add37 : wins 0 37748736 = 239048 := extend add36 win37 (by decide) (by decide)
  have win38 : wins 37748736 38797312 = 5795 :=
    reuse complete valid t36 (by decide +kernel) (by decide +kernel)
  have add38 : wins 0 38797312 = 244843 := extend add37 win38 (by decide) (by decide)
  have win39 : wins 38797312 39845888 = 5809 :=
    reuse complete valid t37 (by decide +kernel) (by decide +kernel)
  have add39 : wins 0 39845888 = 250652 := extend add38 win39 (by decide) (by decide)
  have win40 : wins 39845888 40894464 = 5718 :=
    reuse complete valid t38 (by decide +kernel) (by decide +kernel)
  have add40 : wins 0 40894464 = 256370 := extend add39 win40 (by decide) (by decide)
  have win41 : wins 40894464 41943040 = 5801 :=
    reuse complete valid t39 (by decide +kernel) (by decide +kernel)
  have add41 : wins 0 41943040 = 262171 := extend add40 win41 (by decide) (by decide)
  have win42 : wins 41943040 42991616 = 5793 :=
    reuse complete valid t40 (by decide +kernel) (by decide +kernel)
  have add42 : wins 0 42991616 = 267964 := extend add41 win42 (by decide) (by decide)
  have win43 : wins 42991616 44040192 = 5675 :=
    reuse complete valid t41 (by decide +kernel) (by decide +kernel)
  have add43 : wins 0 44040192 = 273639 := extend add42 win43 (by decide) (by decide)
  have win44 : wins 44040192 45088768 = 5633 :=
    reuse complete valid t42 (by decide +kernel) (by decide +kernel)
  have add44 : wins 0 45088768 = 279272 := extend add43 win44 (by decide) (by decide)
  have win45 : wins 45088768 46137344 = 5680 :=
    reuse complete valid t43 (by decide +kernel) (by decide +kernel)
  have add45 : wins 0 46137344 = 284952 := extend add44 win45 (by decide) (by decide)
  have win46 : wins 46137344 47185920 = 5729 :=
    reuse complete valid t44 (by decide +kernel) (by decide +kernel)
  have add46 : wins 0 47185920 = 290681 := extend add45 win46 (by decide) (by decide)
  have win47 : wins 47185920 48234496 = 5643 :=
    reuse complete valid t45 (by decide +kernel) (by decide +kernel)
  have add47 : wins 0 48234496 = 296324 := extend add46 win47 (by decide) (by decide)
  have win48 : wins 48234496 49283072 = 5679 :=
    reuse complete valid t46 (by decide +kernel) (by decide +kernel)
  have add48 : wins 0 49283072 = 302003 := extend add47 win48 (by decide) (by decide)
  have win49 : wins 49283072 50331648 = 5666 :=
    reuse complete valid t47 (by decide +kernel) (by decide +kernel)
  have add49 : wins 0 50331648 = 307669 := extend add48 win49 (by decide) (by decide)
  have win50 : wins 50331648 51380224 = 5620 :=
    reuse complete valid t48 (by decide +kernel) (by decide +kernel)
  have add50 : wins 0 51380224 = 313289 := extend add49 win50 (by decide) (by decide)
  have win51 : wins 51380224 52428800 = 5550 :=
    reuse complete valid t49 (by decide +kernel) (by decide +kernel)
  have add51 : wins 0 52428800 = 318839 := extend add50 win51 (by decide) (by decide)
  have win52 : wins 52428800 53477376 = 5565 :=
    reuse complete valid t50 (by decide +kernel) (by decide +kernel)
  have add52 : wins 0 53477376 = 324404 := extend add51 win52 (by decide) (by decide)
  have win53 : wins 53477376 54525952 = 5519 :=
    reuse complete valid t51 (by decide +kernel) (by decide +kernel)
  have add53 : wins 0 54525952 = 329923 := extend add52 win53 (by decide) (by decide)
  have win54 : wins 54525952 55574528 = 5594 :=
    reuse complete valid t52 (by decide +kernel) (by decide +kernel)
  have add54 : wins 0 55574528 = 335517 := extend add53 win54 (by decide) (by decide)
  have win55 : wins 55574528 56623104 = 5511 :=
    reuse complete valid t53 (by decide +kernel) (by decide +kernel)
  have add55 : wins 0 56623104 = 341028 := extend add54 win55 (by decide) (by decide)
  have win56 : wins 56623104 57671680 = 5612 :=
    reuse complete valid t54 (by decide +kernel) (by decide +kernel)
  have add56 : wins 0 57671680 = 346640 := extend add55 win56 (by decide) (by decide)
  have win57 : wins 57671680 58720256 = 5405 :=
    reuse complete valid t55 (by decide +kernel) (by decide +kernel)
  have add57 : wins 0 58720256 = 352045 := extend add56 win57 (by decide) (by decide)
  have win58 : wins 58720256 59768832 = 5401 :=
    reuse complete valid t56 (by decide +kernel) (by decide +kernel)
  have add58 : wins 0 59768832 = 357446 := extend add57 win58 (by decide) (by decide)
  have win59 : wins 59768832 60817408 = 5528 :=
    reuse complete valid t57 (by decide +kernel) (by decide +kernel)
  have add59 : wins 0 60817408 = 362974 := extend add58 win59 (by decide) (by decide)
  have win60 : wins 60817408 61865984 = 5485 :=
    reuse complete valid t58 (by decide +kernel) (by decide +kernel)
  have add60 : wins 0 61865984 = 368459 := extend add59 win60 (by decide) (by decide)
  have win61 : wins 61865984 62914560 = 5432 :=
    reuse complete valid t59 (by decide +kernel) (by decide +kernel)
  have add61 : wins 0 62914560 = 373891 := extend add60 win61 (by decide) (by decide)
  have win62 : wins 62914560 63963136 = 5531 :=
    reuse complete valid t60 (by decide +kernel) (by decide +kernel)
  have add62 : wins 0 63963136 = 379422 := extend add61 win62 (by decide) (by decide)
  have win63 : wins 63963136 65011712 = 5425 :=
    reuse complete valid t61 (by decide +kernel) (by decide +kernel)
  have add63 : wins 0 65011712 = 384847 := extend add62 win63 (by decide) (by decide)
  have win64 : wins 65011712 66060288 = 5501 :=
    reuse complete valid t62 (by decide +kernel) (by decide +kernel)
  have add64 : wins 0 66060288 = 390348 := extend add63 win64 (by decide) (by decide)
  have win65 : wins 66060288 67108864 = 5448 :=
    reuse complete valid t63 (by decide +kernel) (by decide +kernel)
  have add65 : wins 0 67108864 = 395796 := extend add64 win65 (by decide) (by decide)
  have win66 : wins 67108864 68157440 = 5428 :=
    reuse complete valid t64 (by decide +kernel) (by decide +kernel)
  have add66 : wins 0 68157440 = 401224 := extend add65 win66 (by decide) (by decide)
  have win67 : wins 68157440 69206016 = 5389 :=
    reuse complete valid t65 (by decide +kernel) (by decide +kernel)
  have add67 : wins 0 69206016 = 406613 := extend add66 win67 (by decide) (by decide)
  have win68 : wins 69206016 70254592 = 5506 :=
    reuse complete valid t66 (by decide +kernel) (by decide +kernel)
  have add68 : wins 0 70254592 = 412119 := extend add67 win68 (by decide) (by decide)
  have win69 : wins 70254592 71303168 = 5451 :=
    reuse complete valid t67 (by decide +kernel) (by decide +kernel)
  have add69 : wins 0 71303168 = 417570 := extend add68 win69 (by decide) (by decide)
  have win70 : wins 71303168 72351744 = 5463 :=
    reuse complete valid t68 (by decide +kernel) (by decide +kernel)
  have add70 : wins 0 72351744 = 423033 := extend add69 win70 (by decide) (by decide)
  have win71 : wins 72351744 73400320 = 5459 :=
    reuse complete valid t69 (by decide +kernel) (by decide +kernel)
  have add71 : wins 0 73400320 = 428492 := extend add70 win71 (by decide) (by decide)
  have win72 : wins 73400320 74448896 = 5440 :=
    reuse complete valid t70 (by decide +kernel) (by decide +kernel)
  have add72 : wins 0 74448896 = 433932 := extend add71 win72 (by decide) (by decide)
  have win73 : wins 74448896 75497472 = 5290 :=
    reuse complete valid t71 (by decide +kernel) (by decide +kernel)
  have add73 : wins 0 75497472 = 439222 := extend add72 win73 (by decide) (by decide)
  have win74 : wins 75497472 76546048 = 5434 :=
    reuse complete valid t72 (by decide +kernel) (by decide +kernel)
  have add74 : wins 0 76546048 = 444656 := extend add73 win74 (by decide) (by decide)
  have win75 : wins 76546048 77594624 = 5400 :=
    reuse complete valid t73 (by decide +kernel) (by decide +kernel)
  have add75 : wins 0 77594624 = 450056 := extend add74 win75 (by decide) (by decide)
  have win76 : wins 77594624 78643200 = 5335 :=
    reuse complete valid t74 (by decide +kernel) (by decide +kernel)
  have add76 : wins 0 78643200 = 455391 := extend add75 win76 (by decide) (by decide)
  have win77 : wins 78643200 79691776 = 5373 :=
    reuse complete valid t75 (by decide +kernel) (by decide +kernel)
  have add77 : wins 0 79691776 = 460764 := extend add76 win77 (by decide) (by decide)
  have win78 : wins 79691776 80740352 = 5317 :=
    reuse complete valid t76 (by decide +kernel) (by decide +kernel)
  have add78 : wins 0 80740352 = 466081 := extend add77 win78 (by decide) (by decide)
  have win79 : wins 80740352 81788928 = 5352 :=
    reuse complete valid t77 (by decide +kernel) (by decide +kernel)
  have add79 : wins 0 81788928 = 471433 := extend add78 win79 (by decide) (by decide)
  have win80 : wins 81788928 82837504 = 5387 :=
    reuse complete valid t78 (by decide +kernel) (by decide +kernel)
  have add80 : wins 0 82837504 = 476820 := extend add79 win80 (by decide) (by decide)
  have win81 : wins 82837504 83886080 = 5447 :=
    reuse complete valid t79 (by decide +kernel) (by decide +kernel)
  have add81 : wins 0 83886080 = 482267 := extend add80 win81 (by decide) (by decide)
  have win82 : wins 83886080 84934656 = 5295 :=
    reuse complete valid t80 (by decide +kernel) (by decide +kernel)
  have add82 : wins 0 84934656 = 487562 := extend add81 win82 (by decide) (by decide)
  have win83 : wins 84934656 85983232 = 5338 :=
    reuse complete valid t81 (by decide +kernel) (by decide +kernel)
  have add83 : wins 0 85983232 = 492900 := extend add82 win83 (by decide) (by decide)
  have win84 : wins 85983232 87031808 = 5324 :=
    reuse complete valid t82 (by decide +kernel) (by decide +kernel)
  have add84 : wins 0 87031808 = 498224 := extend add83 win84 (by decide) (by decide)
  have win85 : wins 87031808 88080384 = 5380 :=
    reuse complete valid t83 (by decide +kernel) (by decide +kernel)
  have add85 : wins 0 88080384 = 503604 := extend add84 win85 (by decide) (by decide)
  have win86 : wins 88080384 89128960 = 5399 :=
    reuse complete valid t84 (by decide +kernel) (by decide +kernel)
  have add86 : wins 0 89128960 = 509003 := extend add85 win86 (by decide) (by decide)
  have win87 : wins 89128960 90177536 = 5271 :=
    reuse complete valid t85 (by decide +kernel) (by decide +kernel)
  have add87 : wins 0 90177536 = 514274 := extend add86 win87 (by decide) (by decide)
  have win88 : wins 90177536 91226112 = 5327 :=
    reuse complete valid t86 (by decide +kernel) (by decide +kernel)
  have add88 : wins 0 91226112 = 519601 := extend add87 win88 (by decide) (by decide)
  have win89 : wins 91226112 92274688 = 5195 :=
    reuse complete valid t87 (by decide +kernel) (by decide +kernel)
  have add89 : wins 0 92274688 = 524796 := extend add88 win89 (by decide) (by decide)
  have win90 : wins 92274688 93323264 = 5289 :=
    reuse complete valid t88 (by decide +kernel) (by decide +kernel)
  have add90 : wins 0 93323264 = 530085 := extend add89 win90 (by decide) (by decide)
  have win91 : wins 93323264 94371840 = 5262 :=
    reuse complete valid t89 (by decide +kernel) (by decide +kernel)
  have add91 : wins 0 94371840 = 535347 := extend add90 win91 (by decide) (by decide)
  have win92 : wins 94371840 95420416 = 5319 :=
    reuse complete valid t90 (by decide +kernel) (by decide +kernel)
  have add92 : wins 0 95420416 = 540666 := extend add91 win92 (by decide) (by decide)
  have win93 : wins 95420416 96468992 = 5300 :=
    reuse complete valid t91 (by decide +kernel) (by decide +kernel)
  have add93 : wins 0 96468992 = 545966 := extend add92 win93 (by decide) (by decide)
  have win94 : wins 96468992 97517568 = 5281 :=
    reuse complete valid t92 (by decide +kernel) (by decide +kernel)
  have add94 : wins 0 97517568 = 551247 := extend add93 win94 (by decide) (by decide)
  have win95 : wins 97517568 98566144 = 5232 :=
    reuse complete valid t93 (by decide +kernel) (by decide +kernel)
  have add95 : wins 0 98566144 = 556479 := extend add94 win95 (by decide) (by decide)
  have win96 : wins 98566144 99614720 = 5123 :=
    reuse complete valid t94 (by decide +kernel) (by decide +kernel)
  have add96 : wins 0 99614720 = 561602 := extend add95 win96 (by decide) (by decide)
  have win97 : wins 99614720 99797504 = 903 :=
    reuse complete valid t95 (by decide +kernel) (by decide +kernel)
  have add97 : wins 0 99797504 = 562505 := extend add96 win97 (by decide) (by decide)
  have win98 : wins 99797504 100000000 = 1028 :=
    reuse complete valid t95 (by decide +kernel) (by decide +kernel)
  have add98 : wins 0 100000000 = 563533 := extend add97 win98 (by decide) (by decide)
  exact ⟨r1,r2,r3,r4,r5,add0,add10,add98,add97⟩

theorem seventh_eighth :
    ((Finset.range (10^7)).filter (fun p => p.Prime ∧ (p^2-2).Prime)).card = 74914 ∧
    ((Finset.range (10^8)).filter (fun p => p.Prime ∧ (p^2-2).Prime)).card = 563533 := by
  obtain ⟨_,_,_,_,_,_,h7,h8,_⟩ := checkpoints
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
  exact ⟨h7,h8⟩
end Census

theorem OMA.solution : OMA.R_oeis_a140454_R1.H3 := Census.seventh_eighth
