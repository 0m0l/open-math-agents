import OMAReductions.R_oeis_a057905_R1
import Mathlib

-- Step oeis-a057905.R1.H1: hypothesis H1 of reduction oeis-a057905.R1
-- Credit: @TataSatyaPratheek

/-!
# 7373170279850 is not a sum of four positive cubes

Target (`reductions/oeis-a057905.R1.lean`): `def H1 : Prop := 7373170279850 ∈ S`, where `S` is the set of positive
integers that are not `a³ + b³ + c³ + d³` with `a, b, c, d > 0` (OEIS A057905; the value is the last term
conjectured there by Charles R Greathouse IV).

Proof. Write `N = 7373170279850` and suppose `N = a³ + b³ + c³ + d³` with `a ≥ b ≥ c ≥ d > 0`.

* `N ≡ 5 (mod 9)` and cubes are `0, 1, 8 (mod 9)`, so all four cubes are `8 (mod 9)` and `a, b, c ≡ 2 (mod 3)`:
  `a = 3 ia + 2`, `b = 3 ib + 2`, `c = 3 ic + 2`. From `N / 4 ≤ a³ < N`, `4087 ≤ ia < 6488`.
* Fix `ia` and put `r = N - a³`. The pairs `(b, c)` lie in a rectangle `ib0 ≤ ib < ib0 + nb`, `ic < W`
  (`3 b³ ≥ r`, `b ≤ a`, `b³ < r`, `2 c³ < r`; the kernel checks these bounds, it does not trust the cube roots).
  The pair `(ib0 + j, ic)` is bit `j W + ic` of a natural number.
* For a prime `p ≡ 1 (mod 3)` the pairs for which `r - b³ - c³` is a cube modulo `p` form a mask that is
  periodic in both directions: one row is a pattern of `p` bits (read from a table, repeated by one
  multiplication), `p` rows form a block, and the block is continued by doubling. The masks of the twelve primes
  `7, …, 103` are intersected. The table of each prime is checked against its definition in the kernel.
* The few bits that survive are located by bisection and each is dismissed exactly: `b³ + c³ ≥ r`, or
  `r - b³ - c³` lies strictly between two consecutive cubes.

All of this is one Boolean function `chk` evaluated by `decide +kernel` (`Nat.rec`, `List.rec` and raw `Nat`
operations on literals), in chunks of consecutive `ia`; soundness is proved once (`core_sound`).

Credits. Statement: @rpabani; reduction `oeis-a057905.R1`: @Ciphore. The residues modulo 9 are also the first
step of `reductions/oeis-a057905.R1.H1.R1.lean` (@GodGMN), whose all-8 branch is proved on main in
`proofs/oeis-a057905.R1.H1.R1.H1.lean` (@vincentkoc: pair sums in buckets modulo 1004). That reduction and its
proofs are not used here: this file proves H1 directly, with a different certificate (no stored buckets; a
bit-parallel cubic-residue sieve over all `(b, c)` for each largest cube), computed and written independently.
-/

namespace OMA.FourCubeStep

/-! ## The checker (kernel-evaluated: `Nat.rec`, `List.rec` and raw `Nat` operations only) -/

/-- floor cube root by bisection on bits (an untrusted helper: every bound obtained from it is re-checked) -/
def icbrt (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ x => x)
    (fun _ ih bit x =>
      ih (Nat.div bit 2) (bif Nat.ble (Nat.pow (Nat.add x bit) 3) n then Nat.add x bit else x)) 16 32768 0

/-- one row of the mask of the prime `p`: bit `ic` is set when `r - b³ - (3 ic + 2)³` is a cube modulo `p`
(`T` is the table of `p`, `tp = 2^p`, `REP = 1 + 2^p + 2^(2p) + …`, `rpp = r % p + p`) -/
def row (p T tp REP rpp b : ℕ) : ℕ :=
  Nat.mul (Nat.mod (Nat.shiftRight T (Nat.mul (Nat.mod (Nat.sub rpp (Nat.mod (Nat.pow b 3) p)) p) p)) tp) REP

/-- `k` consecutive rows (`b`, `b + 3`, …), row `q` at bit offset `q W` -/
def blk (p T tp REP rpp W k b : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ ih b => Nat.lor (row p T tp REP rpp b) (Nat.shiftLeft (ih (Nat.add b 3)) W)) k b

/-- periodic continuation of `Y` (period `s` bits) to at least `L` bits -/
def rep (L fuel Y s : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun Y _ => Y)
    (fun _ ih Y s => bif Nat.ble L s then Y else ih (Nat.lor Y (Nat.shiftLeft Y s)) (Nat.mul 2 s)) fuel Y s

/-- the mask of one prime `pt = (p, T)` on the rectangle: rows `b = b0 + 3 j`, columns `c = 3 ic + 2`, bit `j W + ic` -/
def mask (r b0 W L : ℕ) (pt : ℕ × ℕ) : ℕ :=
  rep L 13
    (blk pt.1 pt.2 (Nat.pow 2 pt.1)
      (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul pt.1 (Nat.div (Nat.add W pt.1) pt.1))) 1) (Nat.sub (Nat.pow 2 pt.1) 1))
      (Nat.add (Nat.mod r pt.1) pt.1) W pt.1 b0)
    (Nat.mul pt.1 W)

/-- `m` lies strictly between two consecutive cubes -/
def deadM (m e : ℕ) : Bool := Nat.blt (Nat.pow e 3) m && Nat.blt m (Nat.pow (Nat.add e 1) 3)

/-- with `s = b³ + c³`: no positive cube `d³` has `s + d³ = r` -/
def deadS (r s : ℕ) : Bool := Nat.ble r s || deadM (Nat.sub r s) (icbrt (Nat.sub r s))

/-- the pair `(b, c)` at bit `x` of the rectangle cannot be completed -/
def dead (r b0 W x : ℕ) : Bool :=
  deadS r (Nat.add (Nat.pow (Nat.add b0 (Nat.mul 3 (Nat.div x W))) 3)
    (Nat.pow (Nat.add (Nat.mul 3 (Nat.mod x W)) 2) 3))

/-- the bits that survive the sieve are located by bisection (`acc` holds `2^depth` bits starting at `off`)
and examined one at a time -/
def fin (r b0 W depth acc off : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun acc off => Nat.beq acc 0 || (Nat.beq acc 1 && dead r b0 W off))
    (fun n ih acc off => bif Nat.beq acc 0 then true else
      bif ih (Nat.land acc (Nat.sub (Nat.pow 2 (Nat.pow 2 n)) 1)) off
      then ih (Nat.shiftRight acc (Nat.pow 2 n)) (Nat.add off (Nat.pow 2 n)) else false)
    depth acc off

def sieve (r b0 W L : ℕ) (l : List (ℕ × ℕ)) (acc : ℕ) : Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun acc => fin r b0 W 23 acc 0)
    (fun pt _ ih acc => bif Nat.beq acc 0 then true else ih (Nat.land acc (mask r b0 W L pt))) l acc

/-- the check for one largest cube `a = 3 ia + 2`, `r = N - a³`: rows `b = 3 (ib0 + j) + 2`, `j < nb`; columns
`c = 3 ic + 2`, `ic < W`. The first three conditions say that the rectangle contains every admissible `(b, c)`. -/
def core (l : List (ℕ × ℕ)) (r ia ib0 nb W : ℕ) : Bool :=
  (Nat.beq ib0 0 || Nat.blt (Nat.mul 3 (Nat.pow (Nat.sub (Nat.mul 3 ib0) 1) 3)) r) &&
  ((Nat.blt ia (Nat.add ib0 nb) || Nat.ble r (Nat.pow (Nat.add (Nat.mul 3 (Nat.add ib0 nb)) 2) 3)) &&
  (Nat.ble r (Nat.mul 2 (Nat.pow (Nat.add (Nat.mul 3 W) 2) 3)) &&
  (Nat.ble nb 8192 &&
  sieve r (Nat.add (Nat.mul 3 ib0) 2) W (Nat.mul nb W) l (Nat.sub (Nat.pow 2 (Nat.mul nb W)) 1))))

def core2 (l : List (ℕ × ℕ)) (r ia ib0 ibU W : ℕ) : Bool :=
  core l r ia ib0 (Nat.sub (bif Nat.ble ibU ia then ibU else Nat.add ia 1) ib0) W

def checkR (l : List (ℕ × ℕ)) (ia r : ℕ) : Bool :=
  core2 l r ia (Nat.div (Nat.add (icbrt (Nat.div (Nat.sub r 1) 3)) 1) 3)
    (Nat.div (Nat.add (icbrt (Nat.sub r 1)) 1) 3) (Nat.div (Nat.add (icbrt (Nat.div (Nat.sub r 1) 2)) 1) 3)

def checkA (l : List (ℕ × ℕ)) (ia : ℕ) : Bool :=
  checkR l ia (Nat.sub 7373170279850 (Nat.pow (Nat.add (Nat.mul 3 ia) 2) 3))

def chk (l : List (ℕ × ℕ)) (n lo : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ ih ia => bif checkA l ia then ih (Nat.add ia 1) else false) n lo

/-- table check: bit `t p + i` of `T` is set whenever `t ≡ (3 i + 2)³ + e³ (mod p)` -/
def tabRow (p T i n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun e ih => bif Nat.testBit T (Nat.add (Nat.mul (Nat.mod (Nat.add (Nat.pow (Nat.add (Nat.mul 3 i) 2) 3) (Nat.pow e 3)) p) p) i)
      then ih else false) n

def tabAll (p T n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i ih => bif tabRow p T i p then ih else false) n

def tabsOK (l : List (ℕ × ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun pt _ ih => bif Nat.blt 0 pt.1 && tabAll pt.1 pt.2 pt.1 then ih else false) l

/-! ## Unfolding equations (all by `rfl`) -/

private theorem row_eq (p T tp REP rpp b : ℕ) :
    row p T tp REP rpp b = (T >>> ((rpp - b ^ 3 % p) % p * p)) % tp * REP := rfl

private theorem blk_succ (p T tp REP rpp W k b : ℕ) :
    blk p T tp REP rpp W (k + 1) b =
      row p T tp REP rpp b ||| (blk p T tp REP rpp W k (b + 3) <<< W) := rfl

private theorem rep_zero (L Y s : ℕ) : rep L 0 Y s = Y := rfl

private theorem rep_succ (L f Y s : ℕ) :
    rep L (f + 1) Y s = bif Nat.ble L s then Y else rep L f (Y ||| (Y <<< s)) (2 * s) := rfl

private theorem mask_eq (r b0 W L : ℕ) (pt : ℕ × ℕ) :
    mask r b0 W L pt = rep L 13 (blk pt.1 pt.2 (2 ^ pt.1)
      ((2 ^ (pt.1 * ((W + pt.1) / pt.1)) - 1) / (2 ^ pt.1 - 1)) (r % pt.1 + pt.1) W pt.1 b0) (pt.1 * W) := rfl

private theorem fin_zero (r b0 W acc off : ℕ) :
    fin r b0 W 0 acc off = (Nat.beq acc 0 || (Nat.beq acc 1 && dead r b0 W off)) := rfl

private theorem fin_succ (r b0 W n acc off : ℕ) :
    fin r b0 W (n + 1) acc off = bif Nat.beq acc 0 then true else
      bif fin r b0 W n (acc &&& (2 ^ 2 ^ n - 1)) off then fin r b0 W n (acc >>> 2 ^ n) (off + 2 ^ n)
      else false := rfl

private theorem sieve_nil (r b0 W L acc : ℕ) : sieve r b0 W L [] acc = fin r b0 W 23 acc 0 := rfl

private theorem sieve_cons (r b0 W L : ℕ) (pt : ℕ × ℕ) (l : List (ℕ × ℕ)) (acc : ℕ) :
    sieve r b0 W L (pt :: l) acc =
      bif Nat.beq acc 0 then true else sieve r b0 W L l (acc &&& mask r b0 W L pt) := rfl

private theorem core_eq (l : List (ℕ × ℕ)) (r ia ib0 nb W : ℕ) :
    core l r ia ib0 nb W =
      ((Nat.beq ib0 0 || Nat.blt (3 * (3 * ib0 - 1) ^ 3) r) &&
      ((Nat.blt ia (ib0 + nb) || Nat.ble r ((3 * (ib0 + nb) + 2) ^ 3)) &&
      (Nat.ble r (2 * (3 * W + 2) ^ 3) &&
      (Nat.ble nb 8192 && sieve r (3 * ib0 + 2) W (nb * W) l (2 ^ (nb * W) - 1))))) := rfl

private theorem checkA_eq (l : List (ℕ × ℕ)) (ia : ℕ) :
    ∃ ib0 nb W, checkA l ia = core l (7373170279850 - (3 * ia + 2) ^ 3) ia ib0 nb W :=
  ⟨_, _, _, rfl⟩

private theorem chk_succ (l : List (ℕ × ℕ)) (n lo : ℕ) :
    chk l (n + 1) lo = bif checkA l lo then chk l n (lo + 1) else false := rfl

private theorem tabRow_succ (p T i e : ℕ) : tabRow p T i (e + 1) =
    bif T.testBit (((3 * i + 2) ^ 3 + e ^ 3) % p * p + i) then tabRow p T i e else false := rfl

private theorem tabAll_succ (p T i : ℕ) :
    tabAll p T (i + 1) = bif tabRow p T i p then tabAll p T i else false := rfl

private theorem tabsOK_cons (pt : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    tabsOK (pt :: l) = bif Nat.blt 0 pt.1 && tabAll pt.1 pt.2 pt.1 then tabsOK l else false := rfl

/-! ## The tables -/

/-- the table `T` of `p`: whenever `t ≡ (3 i + 2)³ + e³ (mod p)`, bit `t p + i` is set -/
private def Good (pt : ℕ × ℕ) : Prop :=
  0 < pt.1 ∧ ∀ i < pt.1, ∀ e < pt.1,
    pt.2.testBit (((3 * i + 2) ^ 3 + e ^ 3) % pt.1 * pt.1 + i) = true

private theorem tabRow_spec (p T i : ℕ) : ∀ n, tabRow p T i n = true →
    ∀ e < n, T.testBit (((3 * i + 2) ^ 3 + e ^ 3) % p * p + i) = true := by
  intro n
  induction n with
  | zero => intro _ e he; omega
  | succ n ih =>
    intro h e he
    rw [tabRow_succ] at h
    cases hb : T.testBit (((3 * i + 2) ^ 3 + n ^ 3) % p * p + i) with
    | false => rw [hb, cond_false] at h; exact absurd h Bool.false_ne_true
    | true =>
      rw [hb, cond_true] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp he with h1 | rfl
      · exact ih h e h1
      · exact hb

private theorem tabAll_spec (p T : ℕ) : ∀ n, tabAll p T n = true → ∀ i < n, tabRow p T i p = true := by
  intro n
  induction n with
  | zero => intro _ i hi; omega
  | succ n ih =>
    intro h i hi
    rw [tabAll_succ] at h
    cases hb : tabRow p T n p with
    | false => rw [hb, cond_false] at h; exact absurd h Bool.false_ne_true
    | true =>
      rw [hb, cond_true] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | rfl
      · exact ih h i h1
      · exact hb

private theorem tabsOK_spec : ∀ l : List (ℕ × ℕ), tabsOK l = true → ∀ pt ∈ l, Good pt := by
  intro l
  induction l with
  | nil => intro _ pt hpt; simp at hpt
  | cons q l ih =>
    intro h pt hpt
    rw [tabsOK_cons] at h
    cases hb : (Nat.blt 0 q.1 && tabAll q.1 q.2 q.1) with
    | false => rw [hb, cond_false] at h; exact absurd h Bool.false_ne_true
    | true =>
      rw [hb, cond_true] at h
      rw [Bool.and_eq_true, Nat.blt_eq] at hb
      rcases List.mem_cons.mp hpt with h0 | h1
      · rw [h0]
        exact ⟨hb.1, fun i hi e he => tabRow_spec _ _ _ _ (tabAll_spec _ _ _ hb.2 i hi) e he⟩
      · exact ih h pt h1

/-! ## One row: a pattern of `p` bits repeated with period `p` -/

private def G (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | K + 1 => G p K + 2 ^ (p * K)

private theorem G_mul (p K : ℕ) : (2 ^ p - 1) * G p K = 2 ^ (p * K) - 1 := by
  induction K with
  | zero => simp [G]
  | succ K ih =>
    have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (p * K) := Nat.one_le_two_pow
    have h3 : 2 ^ (p * (K + 1)) = 2 ^ p * 2 ^ (p * K) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    have h4 : (2 ^ p - 1) * 2 ^ (p * K) = 2 ^ p * 2 ^ (p * K) - 2 ^ (p * K) := by
      rw [Nat.sub_mul, Nat.one_mul]
    have h5 : 2 ^ (p * K) ≤ 2 ^ p * 2 ^ (p * K) := Nat.le_mul_of_pos_left _ (by omega)
    show (2 ^ p - 1) * (G p K + 2 ^ (p * K)) = _
    rw [Nat.mul_add, ih, h4, h3]
    omega

private theorem G_div {p : ℕ} (hp : 0 < p) (K : ℕ) : (2 ^ (p * K) - 1) / (2 ^ p - 1) = G p K := by
  have h : 1 < 2 ^ p := Nat.one_lt_two_pow (by omega)
  exact Nat.div_eq_of_eq_mul_right (by omega) (G_mul p K).symm

private theorem G_lt {p X : ℕ} (hX : X < 2 ^ p) (K : ℕ) : X * G p K < 2 ^ (p * K) := by
  have h1 : X * G p K ≤ (2 ^ p - 1) * G p K := Nat.mul_le_mul_right _ (by omega)
  have h2 : 1 ≤ 2 ^ (p * K) := Nat.one_le_two_pow
  rw [G_mul] at h1
  omega

private theorem G_bit {p X : ℕ} (hX : X < 2 ^ p) :
    ∀ K x, x < p * K → (X * G p K).testBit x = X.testBit (x % p) := by
  intro K
  induction K with
  | zero => intro x hx; simp at hx
  | succ K ih =>
    intro x hx
    have e : X * G p (K + 1) = 2 ^ (p * K) * X + X * G p K := by
      show X * (G p K + 2 ^ (p * K)) = _
      rw [Nat.mul_add, Nat.add_comm, Nat.mul_comm X (2 ^ (p * K))]
    rw [e, Nat.testBit_two_pow_mul_add X (G_lt hX K) x]
    by_cases h : x < p * K
    · rw [if_pos h]; exact ih x h
    · rw [if_neg h]
      have hx' : x < p * K + p := by rw [Nat.mul_add, Nat.mul_one] at hx; exact hx
      have h1 : x - p * K < p := by omega
      have h2 : p * K + (x - p * K) = x := by omega
      have h3 : x % p = x - p * K := by
        have := Nat.mul_add_mod p K (x - p * K)
        rw [h2] at this
        rw [this]; exact Nat.mod_eq_of_lt h1
      rw [h3]

private theorem row_bit {p : ℕ} (hp : 0 < p) (T rpp b K x : ℕ) (hx : x < p * K) :
    (row p T (2 ^ p) ((2 ^ (p * K) - 1) / (2 ^ p - 1)) rpp b).testBit x =
      T.testBit ((rpp - b ^ 3 % p) % p * p + x % p) := by
  rw [row_eq, G_div hp, G_bit (Nat.mod_lt _ (Nat.two_pow_pos p)) K x hx, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight]
  simp [Nat.mod_lt x hp]

/-! ## The block of `p` rows and its periodic continuation -/

private theorem blk_bit (p T tp REP rpp W : ℕ) :
    ∀ k b q ic, q < k → (row p T tp REP rpp (b + 3 * q)).testBit ic = true →
      (blk p T tp REP rpp W k b).testBit (q * W + ic) = true := by
  intro k
  induction k with
  | zero => intro b q ic hq; omega
  | succ k ih =>
    intro b q ic hq h
    rw [blk_succ, Nat.testBit_or]
    cases q with
    | zero =>
      rw [Nat.mul_zero, Nat.add_zero] at h
      rw [Nat.zero_mul, Nat.zero_add, h, Bool.true_or]
    | succ q =>
      have h1 : W ≤ (q + 1) * W + ic := by rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (q + 1) * W + ic - W = q * W + ic := by rw [Nat.add_mul, Nat.one_mul]; omega
      have h3 : b + 3 + 3 * q = b + 3 * (q + 1) := by omega
      rw [Nat.testBit_shiftLeft, h2, ih (b + 3) q ic (by omega) (by rw [h3]; exact h)]
      simp [h1]

private theorem rep_bit (B s0 L : ℕ) :
    ∀ f Y s, s0 ∣ s → (∀ x, x < s → B.testBit (x % s0) = true → Y.testBit x = true) →
      L ≤ s * 2 ^ f → ∀ x, x < L → B.testBit (x % s0) = true → (rep L f Y s).testBit x = true := by
  intro f
  induction f with
  | zero =>
    intro Y s _ hY hL x hx hB
    rw [Nat.pow_zero, Nat.mul_one] at hL
    rw [rep_zero]
    exact hY x (by omega) hB
  | succ f ih =>
    intro Y s hs hY hL x hx hB
    rw [rep_succ]
    by_cases h : L ≤ s
    · rw [Nat.ble_eq_true_of_le h, cond_true]; exact hY x (by omega) hB
    · have hb : Nat.ble L s = false := by
        rw [← Bool.not_eq_true, Nat.ble_eq]; exact h
      rw [hb, cond_false]
      have hL' : L ≤ 2 * s * 2 ^ f := by
        have : 2 * s * 2 ^ f = s * 2 ^ (f + 1) := by ring
        rw [this]; exact hL
      refine ih (Y ||| Y <<< s) (2 * s) (Dvd.dvd.mul_left hs 2) ?_ hL' x hx hB
      intro y hy hyB
      rw [Nat.testBit_or]
      by_cases hys : y < s
      · rw [hY y hys hyB, Bool.true_or]
      · obtain ⟨m, rfl⟩ := hs
        have hge : s0 * m ≤ y := by omega
        have e : (y - s0 * m) % s0 = y % s0 := by
          have := Nat.add_mul_mod_self_left (y - s0 * m) s0 m
          rw [Nat.sub_add_cancel hge] at this
          exact this.symm
        rw [Nat.testBit_shiftLeft, hY (y - s0 * m) (by omega) (by rw [e]; exact hyB)]
        simp [hge]

private theorem mask_bit {pt : ℕ × ℕ} (hg : Good pt) (r b0 W L j ic d : ℕ) (hic : ic < W)
    (hx : j * W + ic < L) (hL : L ≤ pt.1 * W * 2 ^ 13)
    (hs : (b0 + 3 * j) ^ 3 + (3 * ic + 2) ^ 3 + d ^ 3 = r) :
    (mask r b0 W L pt).testBit (j * W + ic) = true := by
  obtain ⟨p, T⟩ := pt
  obtain ⟨hp, hT⟩ := hg
  rw [mask_eq]
  dsimp only at hp hT hL ⊢
  refine rep_bit (blk p T (2 ^ p) ((2 ^ (p * ((W + p) / p)) - 1) / (2 ^ p - 1)) (r % p + p) W p b0)
    (p * W) L 13 _ (p * W) (dvd_refl _) ?_ hL _ hx ?_
  · intro x hx' h
    rwa [Nat.mod_eq_of_lt hx'] at h
  · have e1 : (j * W + ic) % (p * W) = j % p * W + ic := by
      have hlt : j % p * W + ic < p * W := by
        have h1 : j % p + 1 ≤ p := Nat.mod_lt j hp
        have h2 : (j % p + 1) * W ≤ p * W := Nat.mul_le_mul_right W h1
        rw [Nat.add_mul, Nat.one_mul] at h2
        omega
      have h0 := Nat.div_add_mod j p
      have h3 : j * W + ic = j % p * W + ic + p * W * (j / p) := by
        calc j * W + ic = (p * (j / p) + j % p) * W + ic := by rw [h0]
          _ = j % p * W + ic + p * W * (j / p) := by ring
      rw [h3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [e1]
    apply blk_bit _ _ _ _ _ _ p b0 (j % p) ic (Nat.mod_lt j hp)
    have hK : ic < p * ((W + p) / p) := by
      rw [Nat.add_div_right W hp]
      exact lt_trans hic (Nat.lt_mul_div_succ W hp)
    rw [row_bit hp T _ _ _ ic hK]
    have hb : (b0 + 3 * (j % p)) ^ 3 % p = (b0 + 3 * j) ^ 3 % p :=
      (((Nat.mod_modEq j p).mul_left 3).add_left b0).pow 3
    have hcd : ((3 * (ic % p) + 2) ^ 3 + (d % p) ^ 3) % p = ((3 * ic + 2) ^ 3 + d ^ 3) % p :=
      Nat.ModEq.add ((((Nat.mod_modEq ic p).mul_left 3).add_right 2).pow 3) ((Nat.mod_modEq d p).pow 3)
    have hu : (b0 + 3 * j) ^ 3 % p < p := Nat.mod_lt _ hp
    have key : (r % p + p - (b0 + 3 * (j % p)) ^ 3 % p) % p =
        ((3 * (ic % p) + 2) ^ 3 + (d % p) ^ 3) % p := by
      rw [hb, hcd]
      have h1 : (r % p + p - (b0 + 3 * j) ^ 3 % p) + (b0 + 3 * j) ^ 3 % p ≡
          ((3 * ic + 2) ^ 3 + d ^ 3) + (b0 + 3 * j) ^ 3 % p [MOD p] := by
        rw [Nat.sub_add_cancel (by omega)]
        have h2 : r % p + p ≡ r [MOD p] := by
          show (r % p + p) % p = r % p
          rw [Nat.add_mod_right, Nat.mod_mod]
        have h3 : r = (3 * ic + 2) ^ 3 + d ^ 3 + (b0 + 3 * j) ^ 3 := by omega
        have h4 : (3 * ic + 2) ^ 3 + d ^ 3 + (b0 + 3 * j) ^ 3 ≡
            (3 * ic + 2) ^ 3 + d ^ 3 + (b0 + 3 * j) ^ 3 % p [MOD p] :=
          Nat.ModEq.add_left _ (Nat.mod_modEq _ _).symm
        rw [← h3] at h4
        exact h2.trans h4
      exact Nat.ModEq.add_right_cancel' _ h1
    rw [key]
    exact hT (ic % p) (Nat.mod_lt _ hp) (d % p) (Nat.mod_lt _ hp)

/-! ## The bits that survive the sieve -/

private theorem beq0 {acc x : ℕ} (h : acc.testBit x = true) : Nat.beq acc 0 = false := by
  rw [← Bool.not_eq_true, Nat.beq_eq]
  rintro rfl
  simp at h

private theorem deadM_cube (d e : ℕ) : deadM (d ^ 3) e = false := by
  rw [← Bool.not_eq_true]
  intro h
  have h' : (Nat.blt (e ^ 3) (d ^ 3) && Nat.blt (d ^ 3) ((e + 1) ^ 3)) = true := h
  rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at h'
  have h1 : e < d := by
    by_contra hc
    exact absurd (Nat.pow_le_pow_left (Nat.le_of_not_lt hc) 3) (Nat.not_le.mpr h'.1)
  have h2 : d < e + 1 := by
    by_contra hc
    exact absurd (Nat.pow_le_pow_left (Nat.le_of_not_lt hc) 3) (Nat.not_le.mpr h'.2)
  omega

private theorem dead_false (r b0 W j ic d : ℕ) (hic : ic < W) (hd : 0 < d)
    (hs : (b0 + 3 * j) ^ 3 + (3 * ic + 2) ^ 3 + d ^ 3 = r) : dead r b0 W (j * W + ic) = false := by
  have hW : 0 < W := by omega
  have e1 : (j * W + ic) / W = j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hic, Nat.zero_add]
  have e2 : (j * W + ic) % W = ic := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hic]
  have hd3 : 0 < d ^ 3 := Nat.pow_pos hd
  show (Nat.ble r ((b0 + 3 * ((j * W + ic) / W)) ^ 3 + (3 * ((j * W + ic) % W) + 2) ^ 3) ||
      deadM (r - ((b0 + 3 * ((j * W + ic) / W)) ^ 3 + (3 * ((j * W + ic) % W) + 2) ^ 3))
        (icbrt (r - ((b0 + 3 * ((j * W + ic) / W)) ^ 3 + (3 * ((j * W + ic) % W) + 2) ^ 3)))) = false
  rw [e1, e2]
  have h1 : Nat.ble r ((b0 + 3 * j) ^ 3 + (3 * ic + 2) ^ 3) = false := by
    rw [← Bool.not_eq_true, Nat.ble_eq]; omega
  have h2 : r - ((b0 + 3 * j) ^ 3 + (3 * ic + 2) ^ 3) = d ^ 3 := by omega
  rw [h1, h2, deadM_cube, Bool.false_or]

private theorem fin_false (r b0 W : ℕ) : ∀ n acc off x, acc.testBit x = true →
    dead r b0 W (off + x) = false → fin r b0 W n acc off = false := by
  intro n
  induction n with
  | zero =>
    intro acc off x hx hd
    rw [fin_zero, beq0 hx, Bool.false_or]
    cases h1 : Nat.beq acc 1 with
    | false => rw [Bool.false_and]
    | true =>
      have h2 : acc = 1 := Nat.eq_of_beq_eq_true h1
      subst h2
      have hx0 : x = 0 := by
        rcases x with _ | x
        · rfl
        · rw [Nat.testBit_succ] at hx; simp at hx
      subst hx0
      rw [Nat.add_zero] at hd
      rw [hd, Bool.and_false]
  | succ n ih =>
    intro acc off x hx hd
    rw [fin_succ, beq0 hx, cond_false]
    by_cases h : x < 2 ^ n
    · have h1 : fin r b0 W n (acc &&& (2 ^ 2 ^ n - 1)) off = false :=
        ih _ off x (by rw [Nat.testBit_and, hx, Nat.testBit_two_pow_sub_one]; simp [h]) hd
      rw [h1, cond_false]
    · have hle : 2 ^ n ≤ x := Nat.le_of_not_lt h
      have h1 : fin r b0 W n (acc >>> 2 ^ n) (off + 2 ^ n) = false :=
        ih _ _ (x - 2 ^ n) (by rw [Nat.testBit_shiftRight, Nat.add_sub_of_le hle]; exact hx)
          (by rw [Nat.add_assoc, Nat.add_sub_of_le hle]; exact hd)
      rw [h1]
      cases fin r b0 W n (acc &&& (2 ^ 2 ^ n - 1)) off <;> rfl

/-! ## Soundness of the check for one largest cube -/

private theorem sieve_false (r b0 W L j ic d : ℕ) (hic : ic < W) (hx : j * W + ic < L) (hd : 0 < d)
    (hs : (b0 + 3 * j) ^ 3 + (3 * ic + 2) ^ 3 + d ^ 3 = r) :
    ∀ l : List (ℕ × ℕ), (∀ pt ∈ l, Good pt ∧ L ≤ pt.1 * W * 2 ^ 13) →
      ∀ acc, acc.testBit (j * W + ic) = true → sieve r b0 W L l acc = false := by
  intro l
  induction l with
  | nil =>
    intro _ acc h
    rw [sieve_nil]
    exact fin_false r b0 W 23 acc 0 _ h (by rw [Nat.zero_add]; exact dead_false r b0 W j ic d hic hd hs)
  | cons pt l ih =>
    intro hl acc h
    rw [sieve_cons, beq0 h, cond_false]
    have hpt := hl pt (List.mem_cons.mpr (Or.inl rfl))
    have hm := mask_bit hpt.1 r b0 W L j ic d hic hx hpt.2 hs
    refine ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) _ ?_
    rw [Nat.testBit_and, h, hm, Bool.and_self]

private theorem Lbound {nb W p : ℕ} (h4 : nb ≤ 8192) (hp : 0 < p) : nb * W ≤ p * W * 2 ^ 13 := by
  have h1 : nb * W ≤ 8192 * W := Nat.mul_le_mul_right W h4
  have h2 : 1 * (W * 8192) ≤ p * (W * 8192) := Nat.mul_le_mul_right _ hp
  have h3 : p * W * 2 ^ 13 = p * (W * 8192) := by ring
  rw [h3]
  omega

private theorem core_sound (l : List (ℕ × ℕ)) (hl : ∀ pt ∈ l, Good pt) (r ia ib0 nb W : ℕ)
    (h : core l r ia ib0 nb W = true) (ib ic d : ℕ) (hba : ib ≤ ia) (hcb : ic ≤ ib)
    (hdc : d ≤ 3 * ic + 2) (hd : 0 < d)
    (hs : (3 * ib + 2) ^ 3 + (3 * ic + 2) ^ 3 + d ^ 3 = r) : False := by
  rw [core_eq] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hd3 : 0 < d ^ 3 := Nat.pow_pos hd
  have hc3 : (3 * ic + 2) ^ 3 ≤ (3 * ib + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hdc3 : d ^ 3 ≤ (3 * ic + 2) ^ 3 := Nat.pow_le_pow_left hdc 3
  have hib : ib0 ≤ ib := by
    by_contra hc
    have : (3 * ib + 2) ^ 3 ≤ (3 * ib0 - 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    rcases h1 with h1 | h1 <;> omega
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hib
  have hj : j < nb := by
    by_contra hc
    have : (3 * (ib0 + nb) + 2) ^ 3 ≤ (3 * (ib0 + j) + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    rcases h2 with h2 | h2 <;> omega
  have hic : ic < W := by
    by_contra hc
    have : (3 * W + 2) ^ 3 ≤ (3 * ic + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hx : j * W + ic < nb * W := by
    have : (j + 1) * W ≤ nb * W := Nat.mul_le_mul_right W hj
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have e : 3 * (ib0 + j) + 2 = 3 * ib0 + 2 + 3 * j := by ring
  rw [e] at hs
  have hf := sieve_false r (3 * ib0 + 2) W (nb * W) j ic d hic hx hd hs l
    (fun pt hpt => ⟨hl pt hpt, Lbound h4 (hl pt hpt).1⟩) (2 ^ (nb * W) - 1)
    (by rw [Nat.testBit_two_pow_sub_one]; simp [hx])
  rw [hf] at h5
  exact Bool.false_ne_true h5

private theorem chk_sound (l : List (ℕ × ℕ)) :
    ∀ n lo, chk l n lo = true → ∀ ia, lo ≤ ia → ia < lo + n → checkA l ia = true := by
  intro n
  induction n with
  | zero => intro lo _ ia h1 h2; omega
  | succ n ih =>
    intro lo h ia h1 h2
    rw [chk_succ] at h
    cases hb : checkA l lo with
    | false => rw [hb, cond_false] at h; exact absurd h Bool.false_ne_true
    | true =>
      rw [hb, cond_true] at h
      rcases Nat.eq_or_lt_of_le h1 with h3 | h3
      · rw [← h3]; exact hb
      · exact ih (lo + 1) h ia h3 (by omega)

/-! ## The tables of the twelve primes and the kernel checks -/

def tabs : List (ℕ × ℕ) := [
  (7, 0x1cb1000034eff),
  (13, 0x11a08500131c26503a51a9702990ec201a841621fff),
  (19, 0x17629a8002020111c1223020103a421f6ae3c4d4209810ac8f1d9be12b70211030020e2201044005211bacfffff),
  (31, 0x1c15816ab9382ca47264450a7e71841109810401d902d24098526171666c54325000c01c800104048880141e558540020061500430e7b009724b793a40769c30806f1801005406a9e015044481400004e10400292018d99a21592864742d026e12420642010639f84188993a84d072712a06a0eab7fffffff),
  (37, 0x1a19824008b1124153c87e0c81105a8580cc2001c4293940b2800262c8102266b0282901c616020db92a20d815880586c0880225386e011c94085d5020a28406524f80d4112d90d70d14881cc742962511c1430a0e2292184b8ce04d28c3ac262510ac07ce91008514094ee840a48141d8729710440d868806a06c100236c101aa920250500c79102049ac80053428ca508e00538c0685608604c1f84112092236794906616201fffffffff),
  (43, 0x144b50070222204b0082675e1c401438f0812208713d930b3ec00982d45a0526f1a04104791008a6240442f2801c049541d060cd30dc0ba184a81209c84a4a722ca8602400e240b911043209e46020410601872d4406181092d460000b50124c442a90bd027516acc561888cc49426b0083590a48c08061a8cd5988802f425545729202b401118ad242060030ad38600301810189e3040822274082600901855238149484e5a27548617402412cc182e1d8480e005215480919443a118820816044e8168ad07b24df34326c8004112041e47a008e1ef8e040348117323802b48a2207ffffffffff),
  (61, 0x17b8470144023131c804400098a412c2136e61223100c37e80f90b910c20684000461602858a24580530021230410180ca02b46220001216a4142717455192015e20896c94ad84122a2c8714e308a2c65d830292333f1034008a4e32200704680834484612dd02eb6201261835000549080504490810450161a02092343ea0a93c262681840ed001020012a1260ec626da413f0a7000c06657302703880220012002c02100a8e344289d2c68155e100268a83c034c481a53284660162251f3436854306eac282b901360d245e50822840b38751030e959a041d528031756241c71e412a2c1a09e38e091b068a852ae08166b5d1802b873408512e181892c1b20270214f5d830a85b0a828691a019885339f148cb00f054594b024aa058d2e450010f5402100d000458e1004703903290008c003943f20d4cc08dc19215204b6c882dc086059008101415f0b1240c8792028820424880b0d24a8002b06414021b5d02ed218c9008405883801042458400b023f3398e4a06e98d144309281cd1512086d4e51c0411ea01262526d390a095a120545d18b5014c06000088a10032806890418901a18800088a342227427c05f2c086311219db21586014640008804c6904808a038877b19189fffffffffffffff),
  (67, 0x11cd805e890420402f006b0422d9614dda19b1098c200a885b095080008845803c34c10566000b8da26831232833017cb0c0d90028c63c016122012c00122a8c5c254356b12740261080503a7c3422d5f1000e073540581c244a200104405898d00105013451006a451b9d7ab0012108b1a13a09505c04e334219c145044a26c14d471278a08a6f20e0b485684906c11d916300c4e60fd28f050a11a70bac8513164094464001a4080c500056012c8c91ce02cc490211d2405247184358461332e46048394f0085051d04121c36e0205c152282014c3202069600008a5859b281a8948af969394a911212011c84148798202010881c667d1150d4d80601021104815616a2000154034641918a4c20a020e60d0003819c101410c8e000598b00aa000128c4c1048221020182b4354a22f998e0440d95846784a084e2040202254a725a7d442424453668694400148ac10130ca01051034b0101db0e12082541d0403ca7048189c5050886b0863892ba664210248cd01ce0125c601a80028c044989a0988a409a32012c00396214283c5509ae88c031a26e205f8339a84b41c13d9b04909238aca0d9168828f0e610b31c8091051572163442120d054827628958022806af5a002c6468089640504890e0680ab04002223ead10b0f970380021900b9235ae0500e8c5512000d161521a00f18c5002402242fa033053123d81868740019a820c0b22de884400042a561e004010c64236606d08ba6d108358032dd9408245e806ce3a01027ffffffffffffffff),
  (73, 0x1889cc90414bee42601b0824e120a79900b52806be5e461341046b422a80588046804180146c0260c1010c8480280af5027888a1a0a62a07913c5a90606434633f0e09250200760cae908acc92c10a3f0055588a356c48a6918638442c1330098b0280000906200804e49c0848048134a4042aec0ea05b0b200827339e0a29c1a61414000107211ca003082a459304734ab0a1a46d18b5492905780c60b646499c15812810101e0b5666b83c3004064d0956cda22006ace43011602b0d0e30f68054858a5516378429c008060801074904b50ea862f93468020a34509895e18804cf51980000110548c018d42861949a576407004467c2219411224400c2900478616220a20d84c07e34d522c09927620239443b26000ca399153481009e02001190b31100320140258420a14d0782b584484400d78d402229821420832a002404060507b824140c009077828180800060500410a10651104800a980884886b5078563d61086900a013001650a06200101e40201119a1714c00193708a59513392640d12acb138808ec114111a1878fc064200891220a61140128603809ba964a607cc44600c4a8220000c28560c80461ea464203315e058b27d1855c458a08b8200418040095a4121a2a94684a8072843dac3501a20309cde18e116cdaa42c9806ac0087599ab41e02040187820e64989b418d02903524ab462d896003d413883268950430a1aa593820000a0a1900a7109e733904013430728a0dd508094b205b40ae0e49c804011824024200346403320d0a00002a59448dab1444438c331420d24cd44355401f801029241c3f2ea60d8182568f227818c584e14447902bd40a8ca08c2020c1900d82802420588046805515003040b2189e9f58005ac416794121c9043695a011f4a0824ce44700c84fffffffffffffffffff),
  (79, 0x107014859810120d229033131a80854fc0220214a70868c264464858053403c89d86dda3001114324b8088260699a74fb801f02b237110898340839a530824152d64e180eb102718426c38006005609484ae720587899301244961318d110c10204500c823116198a8948f509a6842043a1101404034d5441051216d469430826440603180908ae0805c2d2053c9804016854100281a32001204c9d2fa9044081007cc29892881303209e889100701020a115909502ae350310571070035138838510d5403b80b0489404080132a6a4a00b4ba80404c106050c64399a8104a04a961b26039c0a0192d30307c218204e04900c796cc0d10db0e72051c10d36100d6110a0118484ee810050ca04cbb164b52430c40000b729100241f2d629470408611155186d49a504ac2e0565018f11282574020e8e04e29e9a207d0400250148a8432060447e5009d50068348a21f0518d4c46aa0073209c41000488c8f43029272d4a0f0080cb040a1f2c82b80480003821bb08c51208d0005acaac26a08f4e181590d54d680028c397884376107000048882451be140834c0403c0ea09a25030bc4c44800295a72338015588cac60411c824b05802ae4029507c229308544a029001f1103065e51c81c5c10105f02223c6029a81d0d17520a4d862aa22184089052c953e09002253b40714a35892b49a374c8140011865dc848620142218500412c20e28139c363580435a78c02481c811845819832d260140e700c21f064814820566709b26c34a0c8080574b4011850306004080a44834092b2a64228704722b000ee0155302b1d502a426f047504038022445e41344282064650cf802040806408a64c8120013160504afa55a008064f2812a004151d442406301808a1d008258ada1228208b3208610a022170810859596010a454661a23104ac8578820c222c6321a4805102247868139d484b12406480070d90863900835003c9ad2a090432946b80c2644223b13503ece08161665819044074800ef970316ed86e44f026144404988990c5843916500d00fca840563233942022120206684a038204a2587fffffffffffffffffff),
  (97, 0x1c03451ab1268b8505ab4e164b64428942c165040001828090a20aa00984016a3840244e1010811100ef8207300458c5c24600898ca128c022200502da2300806b002462392c03823b104e4090a21721046c20020b067139ccb520c78c1da8027118104928090021840e974c3c83444c0282c4642e024112b408cbc890101245649c12046405658cc84a2d8646780ed1e043904c95080e2540020611a2804606008424732cc900a0c0998000c810a41097878c5a504b022021c8066800cb19c50c04094062d982130020d040e8c527a5b9269810c42028b435e2b710d144ee0ae28404ca4ab07e06e0b65e4b4646d1b3b0000b1801d4e04010668b041d0ac07646c420b4e743cc00a44959c3808e21984086290455005588c80010c2c17004026c8c0ac420aa10e08acc32e1009028500851108456a0c8ad1011694814ea8c2668d06117aa81ae6a0601b65f664070c1f460c7193280158c103000614c3458407de6872ab687c25042a14a00683f06200b414600002524500809091407a3bf006004a92805203a4c51058de3f042d4be0e4228820ab65e3cd01bcf010c54265d222190104290400ae92a090c2400003081b8050f2c8036a0121080030c10aac68510d8a53811c0128041411a00811c507a212849c208230016c908280e488134d90b01408081f300604401240a385c1081257e22513b2e190d848a0481bc402653082218140055500b15b01c48009139330a080112029246241596115a2f262bed08c03b188ccb38802ab5597614418e344b62a908da1aa608a6e4500a27c004074d0b0342a082cb80800f914028920a8581a16c42551b48b1c60eca20cab55004734cc463700c50dd355bd16a21a6a0918924216fa8c9433272240048e0368091002000a0611043299008d1a0155406c261d3722911fabb0240a2714092008818033e09021074226cb20449c0504242020501a10e4852117828e206d001882005200e2072946c2200b10504c30004212015b00542c6aa100430000090c2415269e1403b0820261112e990a8aea00412acf1e9b541045109e101e7b03f1ec68228c9701280fa56841803f71780a2424040292a4000018a0b401183f05814494800290f85b553859ef800a50a8618003020c6a00532043458640c38099be9b6018131c60c5fa2182c5990c55ca02ceb02abd44c15a884222840252d10115d30cd441c2154109428120100803a0d0c20004c46a0626c825184086611c4070b54015440cf0b9cb4108d89bb35244a03459820081cae006206a170402d898b49e9b41d81a0001b9b80851d41dc8a2c23fc1aa4a650108c20659276979a8f585a2c100321066d180a49462e04034c0059804e1011004061473787a42094204c0001a414b4624cd338908401818b32060a01000a91c042a4c826028b10c0798986d1484cc69a840f16e0e49a892020244f4c404c409001d0988d0500c88b205a91048086100240524820627865d2e0c78c12b4ce7239811c802b788213a1142409c821a080086a7118900358040311b8838069100c5214c6440188b6814008338107dc0222042087463440715a00864015411410e4480400829a0d0a45089b520283000287459235628b00e4d0e5ab5ffffffffffffffffffffffff),
  (103, 0x120570a6e54b3f532010642028e04840cb420401404631864003b6623d2078c20033701c691954b84b4240d24de8080009f130c802848052289602856bbf45402c1210f844042808810684c208a9e06188027897614268024497801883cb826208e4afe320a4c5522030b745861ed303c04129aaab1971659a4484ac40421076e854548582070d0c29829099c0cc39404678c02466421a0a5a148c088d878572fa0940141370dc5201bf011ec9b462440a26849c8c293c017a0a480718841b189130168728d06000801548810481a02006df128192430a80760d2b810081440754649e8100208854010c02888d19052101c04352012800b1e2881600c2410202c88450c4e08908cf28329e10110ba1094bd04c93a61a313a24b0114c032e2cb941c4344854494a731aa358146b81e11910145a5a3a1d246051801c2000a2400229910a503082c40005240622260862a13a392258470082f0aeda511480070080104b804a0101a3ea600208609300082aa4b1881406450e48e820d3861033f8c2709165d88da0d921171442bc002c269802185568c3483cba654030450d1457e2c11a20d8e9040340111e8d00c15a24b813c06015a4bad460a4000a100080533e4092481144c41a102a67801b4da8a620dce9860cf330014a0013e865520ef4e03018203007f0c4b408c09881a1c320171a57aab23482ac54577181990822c5008912268811012003531189c1043544081f60028a19601859ad1d9484275c24ba08010035a120260180402840712008388108424f2004c4090914048a5101d54c62e42cf040b210590881aa0688410058815ba60d706080040da0d02255a2fb00c1c0108123110212401802b101210b660d0402441806801433322885a01a31810aa09a8d291a023a4846392b8001d311920752718849710162524c465c000631601684513330a58ac82a850082c19b42120235000b00c112231204200e0c037d00c0124206c08004183ac1976a2d52205825815604426821340808d004108aae02294480a2424079a13a31884204704012380851190027921216b00200417490e8100c0320d668601a6145001be721094dc60e46232b0012022040811561028d104266063ba8a8cb22448807a963a0130e1604642a09626abf80301060301cbdc118816918414a00333cc1865cec5530be406007995021608c8a202328ad962804002140009418a8924813e60f2074916a0c02c5eae92d40325c6c11620d1fa8a2c44016010174f04b0c5aa86100451060153508a3a2126c16c46ecb21a001ff3021872c105c49c234487218f495504003241841011301408c01480748200403800432be2c043d04038869127172114452dba9809280008d0430294a30832221140010e006281892e44ca2001022621e0758a06b1542e2d2d14848b08e0a74d1d300c67294915231619724c82f4a4294406922e53053cc42441c8c282e844043890c01a0451e340051089a020402128262c44500c2040256101c05e498ab808a040201508820054309260523ed80100ea583700aa00400182c5385a02c09040894638049417a00f250e448c6c1008918b64de203f60189c90b22a00a417d3a8786c44051d87641610998900c79880a718942d2820650c2c3810684a8a9981cc84a08d48489669a3a6350bb704213032de1868bb430112aaca4101fd49c4119074f046015192826390a1ba4790046181e0f491200a204405080887c2120a882190b1a8501a45128048501a01517ee80405ec92c090b487498647c803b30010c7812f119b154c4b1c1880a00810b4c08481e00130c60132bf34a9d943a8138a0213047fffffffffffffffffffffffff)]

private def tOK : PLift (tabsOK tabs = true) := ⟨by decide +kernel⟩

private theorem tabs_good : ∀ pt ∈ tabs, Good pt := tabsOK_spec tabs tOK.down

private def c0 : PLift (chk tabs 24 4087 = true) := ⟨by decide +kernel⟩
private def c1 : PLift (chk tabs 22 4111 = true) := ⟨by decide +kernel⟩
private def c2 : PLift (chk tabs 21 4133 = true) := ⟨by decide +kernel⟩
private def c3 : PLift (chk tabs 20 4154 = true) := ⟨by decide +kernel⟩
private def c4 : PLift (chk tabs 19 4174 = true) := ⟨by decide +kernel⟩
private def c5 : PLift (chk tabs 18 4193 = true) := ⟨by decide +kernel⟩
private def c6 : PLift (chk tabs 17 4211 = true) := ⟨by decide +kernel⟩
private def c7 : PLift (chk tabs 17 4228 = true) := ⟨by decide +kernel⟩
private def c8 : PLift (chk tabs 16 4245 = true) := ⟨by decide +kernel⟩
private def c9 : PLift (chk tabs 16 4261 = true) := ⟨by decide +kernel⟩
private def c10 : PLift (chk tabs 15 4277 = true) := ⟨by decide +kernel⟩
private def c11 : PLift (chk tabs 15 4292 = true) := ⟨by decide +kernel⟩
private def c12 : PLift (chk tabs 14 4307 = true) := ⟨by decide +kernel⟩
private def c13 : PLift (chk tabs 14 4321 = true) := ⟨by decide +kernel⟩
private def c14 : PLift (chk tabs 14 4335 = true) := ⟨by decide +kernel⟩
private def c15 : PLift (chk tabs 13 4349 = true) := ⟨by decide +kernel⟩
private def c16 : PLift (chk tabs 13 4362 = true) := ⟨by decide +kernel⟩
private def c17 : PLift (chk tabs 13 4375 = true) := ⟨by decide +kernel⟩
private def c18 : PLift (chk tabs 12 4388 = true) := ⟨by decide +kernel⟩
private def c19 : PLift (chk tabs 12 4400 = true) := ⟨by decide +kernel⟩
private def c20 : PLift (chk tabs 12 4412 = true) := ⟨by decide +kernel⟩
private def c21 : PLift (chk tabs 12 4424 = true) := ⟨by decide +kernel⟩
private def c22 : PLift (chk tabs 12 4436 = true) := ⟨by decide +kernel⟩
private def c23 : PLift (chk tabs 11 4448 = true) := ⟨by decide +kernel⟩
private def c24 : PLift (chk tabs 11 4459 = true) := ⟨by decide +kernel⟩
private def c25 : PLift (chk tabs 11 4470 = true) := ⟨by decide +kernel⟩
private def c26 : PLift (chk tabs 11 4481 = true) := ⟨by decide +kernel⟩
private def c27 : PLift (chk tabs 11 4492 = true) := ⟨by decide +kernel⟩
private def c28 : PLift (chk tabs 10 4503 = true) := ⟨by decide +kernel⟩
private def c29 : PLift (chk tabs 10 4513 = true) := ⟨by decide +kernel⟩
private def c30 : PLift (chk tabs 10 4523 = true) := ⟨by decide +kernel⟩
private def c31 : PLift (chk tabs 10 4533 = true) := ⟨by decide +kernel⟩
private def c32 : PLift (chk tabs 10 4543 = true) := ⟨by decide +kernel⟩
private def c33 : PLift (chk tabs 10 4553 = true) := ⟨by decide +kernel⟩
private def c34 : PLift (chk tabs 10 4563 = true) := ⟨by decide +kernel⟩
private def c35 : PLift (chk tabs 10 4573 = true) := ⟨by decide +kernel⟩
private def c36 : PLift (chk tabs 9 4583 = true) := ⟨by decide +kernel⟩
private def c37 : PLift (chk tabs 9 4592 = true) := ⟨by decide +kernel⟩
private def c38 : PLift (chk tabs 9 4601 = true) := ⟨by decide +kernel⟩
private def c39 : PLift (chk tabs 9 4610 = true) := ⟨by decide +kernel⟩
private def c40 : PLift (chk tabs 9 4619 = true) := ⟨by decide +kernel⟩
private def c41 : PLift (chk tabs 9 4628 = true) := ⟨by decide +kernel⟩
private def c42 : PLift (chk tabs 9 4637 = true) := ⟨by decide +kernel⟩
private def c43 : PLift (chk tabs 9 4646 = true) := ⟨by decide +kernel⟩
private def c44 : PLift (chk tabs 9 4655 = true) := ⟨by decide +kernel⟩
private def c45 : PLift (chk tabs 9 4664 = true) := ⟨by decide +kernel⟩
private def c46 : PLift (chk tabs 9 4673 = true) := ⟨by decide +kernel⟩
private def c47 : PLift (chk tabs 8 4682 = true) := ⟨by decide +kernel⟩
private def c48 : PLift (chk tabs 8 4690 = true) := ⟨by decide +kernel⟩
private def c49 : PLift (chk tabs 8 4698 = true) := ⟨by decide +kernel⟩
private def c50 : PLift (chk tabs 8 4706 = true) := ⟨by decide +kernel⟩
private def c51 : PLift (chk tabs 8 4714 = true) := ⟨by decide +kernel⟩
private def c52 : PLift (chk tabs 8 4722 = true) := ⟨by decide +kernel⟩
private def c53 : PLift (chk tabs 8 4730 = true) := ⟨by decide +kernel⟩
private def c54 : PLift (chk tabs 8 4738 = true) := ⟨by decide +kernel⟩
private def c55 : PLift (chk tabs 8 4746 = true) := ⟨by decide +kernel⟩
private def c56 : PLift (chk tabs 8 4754 = true) := ⟨by decide +kernel⟩
private def c57 : PLift (chk tabs 8 4762 = true) := ⟨by decide +kernel⟩
private def c58 : PLift (chk tabs 8 4770 = true) := ⟨by decide +kernel⟩
private def c59 : PLift (chk tabs 8 4778 = true) := ⟨by decide +kernel⟩
private def c60 : PLift (chk tabs 8 4786 = true) := ⟨by decide +kernel⟩
private def c61 : PLift (chk tabs 8 4794 = true) := ⟨by decide +kernel⟩
private def c62 : PLift (chk tabs 7 4802 = true) := ⟨by decide +kernel⟩
private def c63 : PLift (chk tabs 7 4809 = true) := ⟨by decide +kernel⟩
private def c64 : PLift (chk tabs 7 4816 = true) := ⟨by decide +kernel⟩
private def c65 : PLift (chk tabs 7 4823 = true) := ⟨by decide +kernel⟩
private def c66 : PLift (chk tabs 7 4830 = true) := ⟨by decide +kernel⟩
private def c67 : PLift (chk tabs 7 4837 = true) := ⟨by decide +kernel⟩
private def c68 : PLift (chk tabs 7 4844 = true) := ⟨by decide +kernel⟩
private def c69 : PLift (chk tabs 7 4851 = true) := ⟨by decide +kernel⟩
private def c70 : PLift (chk tabs 7 4858 = true) := ⟨by decide +kernel⟩
private def c71 : PLift (chk tabs 7 4865 = true) := ⟨by decide +kernel⟩
private def c72 : PLift (chk tabs 7 4872 = true) := ⟨by decide +kernel⟩
private def c73 : PLift (chk tabs 7 4879 = true) := ⟨by decide +kernel⟩
private def c74 : PLift (chk tabs 7 4886 = true) := ⟨by decide +kernel⟩
private def c75 : PLift (chk tabs 7 4893 = true) := ⟨by decide +kernel⟩
private def c76 : PLift (chk tabs 7 4900 = true) := ⟨by decide +kernel⟩
private def c77 : PLift (chk tabs 7 4907 = true) := ⟨by decide +kernel⟩
private def c78 : PLift (chk tabs 7 4914 = true) := ⟨by decide +kernel⟩
private def c79 : PLift (chk tabs 7 4921 = true) := ⟨by decide +kernel⟩
private def c80 : PLift (chk tabs 7 4928 = true) := ⟨by decide +kernel⟩
private def c81 : PLift (chk tabs 7 4935 = true) := ⟨by decide +kernel⟩
private def c82 : PLift (chk tabs 7 4942 = true) := ⟨by decide +kernel⟩
private def c83 : PLift (chk tabs 7 4949 = true) := ⟨by decide +kernel⟩
private def c84 : PLift (chk tabs 6 4956 = true) := ⟨by decide +kernel⟩
private def c85 : PLift (chk tabs 6 4962 = true) := ⟨by decide +kernel⟩
private def c86 : PLift (chk tabs 6 4968 = true) := ⟨by decide +kernel⟩
private def c87 : PLift (chk tabs 6 4974 = true) := ⟨by decide +kernel⟩
private def c88 : PLift (chk tabs 6 4980 = true) := ⟨by decide +kernel⟩
private def c89 : PLift (chk tabs 6 4986 = true) := ⟨by decide +kernel⟩
private def c90 : PLift (chk tabs 6 4992 = true) := ⟨by decide +kernel⟩
private def c91 : PLift (chk tabs 6 4998 = true) := ⟨by decide +kernel⟩
private def c92 : PLift (chk tabs 6 5004 = true) := ⟨by decide +kernel⟩
private def c93 : PLift (chk tabs 6 5010 = true) := ⟨by decide +kernel⟩
private def c94 : PLift (chk tabs 6 5016 = true) := ⟨by decide +kernel⟩
private def c95 : PLift (chk tabs 6 5022 = true) := ⟨by decide +kernel⟩
private def c96 : PLift (chk tabs 6 5028 = true) := ⟨by decide +kernel⟩
private def c97 : PLift (chk tabs 6 5034 = true) := ⟨by decide +kernel⟩
private def c98 : PLift (chk tabs 6 5040 = true) := ⟨by decide +kernel⟩
private def c99 : PLift (chk tabs 6 5046 = true) := ⟨by decide +kernel⟩
private def c100 : PLift (chk tabs 6 5052 = true) := ⟨by decide +kernel⟩
private def c101 : PLift (chk tabs 6 5058 = true) := ⟨by decide +kernel⟩
private def c102 : PLift (chk tabs 6 5064 = true) := ⟨by decide +kernel⟩
private def c103 : PLift (chk tabs 6 5070 = true) := ⟨by decide +kernel⟩
private def c104 : PLift (chk tabs 6 5076 = true) := ⟨by decide +kernel⟩
private def c105 : PLift (chk tabs 6 5082 = true) := ⟨by decide +kernel⟩
private def c106 : PLift (chk tabs 6 5088 = true) := ⟨by decide +kernel⟩
private def c107 : PLift (chk tabs 6 5094 = true) := ⟨by decide +kernel⟩
private def c108 : PLift (chk tabs 6 5100 = true) := ⟨by decide +kernel⟩
private def c109 : PLift (chk tabs 6 5106 = true) := ⟨by decide +kernel⟩
private def c110 : PLift (chk tabs 6 5112 = true) := ⟨by decide +kernel⟩
private def c111 : PLift (chk tabs 6 5118 = true) := ⟨by decide +kernel⟩
private def c112 : PLift (chk tabs 6 5124 = true) := ⟨by decide +kernel⟩
private def c113 : PLift (chk tabs 6 5130 = true) := ⟨by decide +kernel⟩
private def c114 : PLift (chk tabs 6 5136 = true) := ⟨by decide +kernel⟩
private def c115 : PLift (chk tabs 6 5142 = true) := ⟨by decide +kernel⟩
private def c116 : PLift (chk tabs 6 5148 = true) := ⟨by decide +kernel⟩
private def c117 : PLift (chk tabs 6 5154 = true) := ⟨by decide +kernel⟩
private def c118 : PLift (chk tabs 6 5160 = true) := ⟨by decide +kernel⟩
private def c119 : PLift (chk tabs 6 5166 = true) := ⟨by decide +kernel⟩
private def c120 : PLift (chk tabs 6 5172 = true) := ⟨by decide +kernel⟩
private def c121 : PLift (chk tabs 6 5178 = true) := ⟨by decide +kernel⟩
private def c122 : PLift (chk tabs 6 5184 = true) := ⟨by decide +kernel⟩
private def c123 : PLift (chk tabs 6 5190 = true) := ⟨by decide +kernel⟩
private def c124 : PLift (chk tabs 6 5196 = true) := ⟨by decide +kernel⟩
private def c125 : PLift (chk tabs 6 5202 = true) := ⟨by decide +kernel⟩
private def c126 : PLift (chk tabs 6 5208 = true) := ⟨by decide +kernel⟩
private def c127 : PLift (chk tabs 6 5214 = true) := ⟨by decide +kernel⟩
private def c128 : PLift (chk tabs 6 5220 = true) := ⟨by decide +kernel⟩
private def c129 : PLift (chk tabs 6 5226 = true) := ⟨by decide +kernel⟩
private def c130 : PLift (chk tabs 6 5232 = true) := ⟨by decide +kernel⟩
private def c131 : PLift (chk tabs 6 5238 = true) := ⟨by decide +kernel⟩
private def c132 : PLift (chk tabs 6 5244 = true) := ⟨by decide +kernel⟩
private def c133 : PLift (chk tabs 6 5250 = true) := ⟨by decide +kernel⟩
private def c134 : PLift (chk tabs 6 5256 = true) := ⟨by decide +kernel⟩
private def c135 : PLift (chk tabs 6 5262 = true) := ⟨by decide +kernel⟩
private def c136 : PLift (chk tabs 6 5268 = true) := ⟨by decide +kernel⟩
private def c137 : PLift (chk tabs 6 5274 = true) := ⟨by decide +kernel⟩
private def c138 : PLift (chk tabs 6 5280 = true) := ⟨by decide +kernel⟩
private def c139 : PLift (chk tabs 6 5286 = true) := ⟨by decide +kernel⟩
private def c140 : PLift (chk tabs 6 5292 = true) := ⟨by decide +kernel⟩
private def c141 : PLift (chk tabs 6 5298 = true) := ⟨by decide +kernel⟩
private def c142 : PLift (chk tabs 6 5304 = true) := ⟨by decide +kernel⟩
private def c143 : PLift (chk tabs 6 5310 = true) := ⟨by decide +kernel⟩
private def c144 : PLift (chk tabs 6 5316 = true) := ⟨by decide +kernel⟩
private def c145 : PLift (chk tabs 6 5322 = true) := ⟨by decide +kernel⟩
private def c146 : PLift (chk tabs 6 5328 = true) := ⟨by decide +kernel⟩
private def c147 : PLift (chk tabs 6 5334 = true) := ⟨by decide +kernel⟩
private def c148 : PLift (chk tabs 6 5340 = true) := ⟨by decide +kernel⟩
private def c149 : PLift (chk tabs 6 5346 = true) := ⟨by decide +kernel⟩
private def c150 : PLift (chk tabs 6 5352 = true) := ⟨by decide +kernel⟩
private def c151 : PLift (chk tabs 6 5358 = true) := ⟨by decide +kernel⟩
private def c152 : PLift (chk tabs 6 5364 = true) := ⟨by decide +kernel⟩
private def c153 : PLift (chk tabs 6 5370 = true) := ⟨by decide +kernel⟩
private def c154 : PLift (chk tabs 6 5376 = true) := ⟨by decide +kernel⟩
private def c155 : PLift (chk tabs 6 5382 = true) := ⟨by decide +kernel⟩
private def c156 : PLift (chk tabs 6 5388 = true) := ⟨by decide +kernel⟩
private def c157 : PLift (chk tabs 6 5394 = true) := ⟨by decide +kernel⟩
private def c158 : PLift (chk tabs 6 5400 = true) := ⟨by decide +kernel⟩
private def c159 : PLift (chk tabs 6 5406 = true) := ⟨by decide +kernel⟩
private def c160 : PLift (chk tabs 6 5412 = true) := ⟨by decide +kernel⟩
private def c161 : PLift (chk tabs 6 5418 = true) := ⟨by decide +kernel⟩
private def c162 : PLift (chk tabs 6 5424 = true) := ⟨by decide +kernel⟩
private def c163 : PLift (chk tabs 6 5430 = true) := ⟨by decide +kernel⟩
private def c164 : PLift (chk tabs 6 5436 = true) := ⟨by decide +kernel⟩
private def c165 : PLift (chk tabs 6 5442 = true) := ⟨by decide +kernel⟩
private def c166 : PLift (chk tabs 6 5448 = true) := ⟨by decide +kernel⟩
private def c167 : PLift (chk tabs 6 5454 = true) := ⟨by decide +kernel⟩
private def c168 : PLift (chk tabs 6 5460 = true) := ⟨by decide +kernel⟩
private def c169 : PLift (chk tabs 6 5466 = true) := ⟨by decide +kernel⟩
private def c170 : PLift (chk tabs 6 5472 = true) := ⟨by decide +kernel⟩
private def c171 : PLift (chk tabs 6 5478 = true) := ⟨by decide +kernel⟩
private def c172 : PLift (chk tabs 7 5484 = true) := ⟨by decide +kernel⟩
private def c173 : PLift (chk tabs 7 5491 = true) := ⟨by decide +kernel⟩
private def c174 : PLift (chk tabs 7 5498 = true) := ⟨by decide +kernel⟩
private def c175 : PLift (chk tabs 7 5505 = true) := ⟨by decide +kernel⟩
private def c176 : PLift (chk tabs 7 5512 = true) := ⟨by decide +kernel⟩
private def c177 : PLift (chk tabs 7 5519 = true) := ⟨by decide +kernel⟩
private def c178 : PLift (chk tabs 7 5526 = true) := ⟨by decide +kernel⟩
private def c179 : PLift (chk tabs 7 5533 = true) := ⟨by decide +kernel⟩
private def c180 : PLift (chk tabs 7 5540 = true) := ⟨by decide +kernel⟩
private def c181 : PLift (chk tabs 7 5547 = true) := ⟨by decide +kernel⟩
private def c182 : PLift (chk tabs 7 5554 = true) := ⟨by decide +kernel⟩
private def c183 : PLift (chk tabs 7 5561 = true) := ⟨by decide +kernel⟩
private def c184 : PLift (chk tabs 7 5568 = true) := ⟨by decide +kernel⟩
private def c185 : PLift (chk tabs 7 5575 = true) := ⟨by decide +kernel⟩
private def c186 : PLift (chk tabs 7 5582 = true) := ⟨by decide +kernel⟩
private def c187 : PLift (chk tabs 7 5589 = true) := ⟨by decide +kernel⟩
private def c188 : PLift (chk tabs 7 5596 = true) := ⟨by decide +kernel⟩
private def c189 : PLift (chk tabs 7 5603 = true) := ⟨by decide +kernel⟩
private def c190 : PLift (chk tabs 7 5610 = true) := ⟨by decide +kernel⟩
private def c191 : PLift (chk tabs 7 5617 = true) := ⟨by decide +kernel⟩
private def c192 : PLift (chk tabs 7 5624 = true) := ⟨by decide +kernel⟩
private def c193 : PLift (chk tabs 7 5631 = true) := ⟨by decide +kernel⟩
private def c194 : PLift (chk tabs 7 5638 = true) := ⟨by decide +kernel⟩
private def c195 : PLift (chk tabs 7 5645 = true) := ⟨by decide +kernel⟩
private def c196 : PLift (chk tabs 7 5652 = true) := ⟨by decide +kernel⟩
private def c197 : PLift (chk tabs 7 5659 = true) := ⟨by decide +kernel⟩
private def c198 : PLift (chk tabs 7 5666 = true) := ⟨by decide +kernel⟩
private def c199 : PLift (chk tabs 7 5673 = true) := ⟨by decide +kernel⟩
private def c200 : PLift (chk tabs 7 5680 = true) := ⟨by decide +kernel⟩
private def c201 : PLift (chk tabs 7 5687 = true) := ⟨by decide +kernel⟩
private def c202 : PLift (chk tabs 7 5694 = true) := ⟨by decide +kernel⟩
private def c203 : PLift (chk tabs 7 5701 = true) := ⟨by decide +kernel⟩
private def c204 : PLift (chk tabs 7 5708 = true) := ⟨by decide +kernel⟩
private def c205 : PLift (chk tabs 8 5715 = true) := ⟨by decide +kernel⟩
private def c206 : PLift (chk tabs 8 5723 = true) := ⟨by decide +kernel⟩
private def c207 : PLift (chk tabs 8 5731 = true) := ⟨by decide +kernel⟩
private def c208 : PLift (chk tabs 8 5739 = true) := ⟨by decide +kernel⟩
private def c209 : PLift (chk tabs 8 5747 = true) := ⟨by decide +kernel⟩
private def c210 : PLift (chk tabs 8 5755 = true) := ⟨by decide +kernel⟩
private def c211 : PLift (chk tabs 8 5763 = true) := ⟨by decide +kernel⟩
private def c212 : PLift (chk tabs 8 5771 = true) := ⟨by decide +kernel⟩
private def c213 : PLift (chk tabs 8 5779 = true) := ⟨by decide +kernel⟩
private def c214 : PLift (chk tabs 8 5787 = true) := ⟨by decide +kernel⟩
private def c215 : PLift (chk tabs 8 5795 = true) := ⟨by decide +kernel⟩
private def c216 : PLift (chk tabs 8 5803 = true) := ⟨by decide +kernel⟩
private def c217 : PLift (chk tabs 8 5811 = true) := ⟨by decide +kernel⟩
private def c218 : PLift (chk tabs 8 5819 = true) := ⟨by decide +kernel⟩
private def c219 : PLift (chk tabs 8 5827 = true) := ⟨by decide +kernel⟩
private def c220 : PLift (chk tabs 8 5835 = true) := ⟨by decide +kernel⟩
private def c221 : PLift (chk tabs 8 5843 = true) := ⟨by decide +kernel⟩
private def c222 : PLift (chk tabs 8 5851 = true) := ⟨by decide +kernel⟩
private def c223 : PLift (chk tabs 8 5859 = true) := ⟨by decide +kernel⟩
private def c224 : PLift (chk tabs 8 5867 = true) := ⟨by decide +kernel⟩
private def c225 : PLift (chk tabs 9 5875 = true) := ⟨by decide +kernel⟩
private def c226 : PLift (chk tabs 9 5884 = true) := ⟨by decide +kernel⟩
private def c227 : PLift (chk tabs 9 5893 = true) := ⟨by decide +kernel⟩
private def c228 : PLift (chk tabs 9 5902 = true) := ⟨by decide +kernel⟩
private def c229 : PLift (chk tabs 9 5911 = true) := ⟨by decide +kernel⟩
private def c230 : PLift (chk tabs 9 5920 = true) := ⟨by decide +kernel⟩
private def c231 : PLift (chk tabs 9 5929 = true) := ⟨by decide +kernel⟩
private def c232 : PLift (chk tabs 9 5938 = true) := ⟨by decide +kernel⟩
private def c233 : PLift (chk tabs 9 5947 = true) := ⟨by decide +kernel⟩
private def c234 : PLift (chk tabs 9 5956 = true) := ⟨by decide +kernel⟩
private def c235 : PLift (chk tabs 9 5965 = true) := ⟨by decide +kernel⟩
private def c236 : PLift (chk tabs 9 5974 = true) := ⟨by decide +kernel⟩
private def c237 : PLift (chk tabs 10 5983 = true) := ⟨by decide +kernel⟩
private def c238 : PLift (chk tabs 10 5993 = true) := ⟨by decide +kernel⟩
private def c239 : PLift (chk tabs 10 6003 = true) := ⟨by decide +kernel⟩
private def c240 : PLift (chk tabs 10 6013 = true) := ⟨by decide +kernel⟩
private def c241 : PLift (chk tabs 10 6023 = true) := ⟨by decide +kernel⟩
private def c242 : PLift (chk tabs 10 6033 = true) := ⟨by decide +kernel⟩
private def c243 : PLift (chk tabs 10 6043 = true) := ⟨by decide +kernel⟩
private def c244 : PLift (chk tabs 10 6053 = true) := ⟨by decide +kernel⟩
private def c245 : PLift (chk tabs 11 6063 = true) := ⟨by decide +kernel⟩
private def c246 : PLift (chk tabs 11 6074 = true) := ⟨by decide +kernel⟩
private def c247 : PLift (chk tabs 11 6085 = true) := ⟨by decide +kernel⟩
private def c248 : PLift (chk tabs 11 6096 = true) := ⟨by decide +kernel⟩
private def c249 : PLift (chk tabs 11 6107 = true) := ⟨by decide +kernel⟩
private def c250 : PLift (chk tabs 11 6118 = true) := ⟨by decide +kernel⟩
private def c251 : PLift (chk tabs 12 6129 = true) := ⟨by decide +kernel⟩
private def c252 : PLift (chk tabs 12 6141 = true) := ⟨by decide +kernel⟩
private def c253 : PLift (chk tabs 12 6153 = true) := ⟨by decide +kernel⟩
private def c254 : PLift (chk tabs 12 6165 = true) := ⟨by decide +kernel⟩
private def c255 : PLift (chk tabs 13 6177 = true) := ⟨by decide +kernel⟩
private def c256 : PLift (chk tabs 13 6190 = true) := ⟨by decide +kernel⟩
private def c257 : PLift (chk tabs 13 6203 = true) := ⟨by decide +kernel⟩
private def c258 : PLift (chk tabs 14 6216 = true) := ⟨by decide +kernel⟩
private def c259 : PLift (chk tabs 14 6230 = true) := ⟨by decide +kernel⟩
private def c260 : PLift (chk tabs 15 6244 = true) := ⟨by decide +kernel⟩
private def c261 : PLift (chk tabs 15 6259 = true) := ⟨by decide +kernel⟩
private def c262 : PLift (chk tabs 16 6274 = true) := ⟨by decide +kernel⟩
private def c263 : PLift (chk tabs 16 6290 = true) := ⟨by decide +kernel⟩
private def c264 : PLift (chk tabs 17 6306 = true) := ⟨by decide +kernel⟩
private def c265 : PLift (chk tabs 18 6323 = true) := ⟨by decide +kernel⟩
private def c266 : PLift (chk tabs 20 6341 = true) := ⟨by decide +kernel⟩
private def c267 : PLift (chk tabs 22 6361 = true) := ⟨by decide +kernel⟩
private def c268 : PLift (chk tabs 24 6383 = true) := ⟨by decide +kernel⟩
private def c269 : PLift (chk tabs 29 6407 = true) := ⟨by decide +kernel⟩
private def c270 : PLift (chk tabs 48 6436 = true) := ⟨by decide +kernel⟩
private def c271 : PLift (chk tabs 4 6484 = true) := ⟨by decide +kernel⟩

private theorem cover (ia : ℕ) (h1 : 4087 ≤ ia) (h2 : ia < 6488) : checkA tabs ia = true := by
  by_cases h : ia < 5268
  ·
    by_cases h : ia < 4844
    ·
      by_cases h : ia < 4563
      ·
        by_cases h : ia < 4375
        ·
          by_cases h : ia < 4245
          ·
            by_cases h : ia < 4174
            ·
              by_cases h : ia < 4133
              ·
                by_cases h : ia < 4111
                ·
                  exact chk_sound tabs 24 4087 c0.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 22 4111 c1.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 4154
                ·
                  exact chk_sound tabs 21 4133 c2.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 20 4154 c3.down ia (by omega) (by omega)
            ·
              by_cases h : ia < 4211
              ·
                by_cases h : ia < 4193
                ·
                  exact chk_sound tabs 19 4174 c4.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 18 4193 c5.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 4228
                ·
                  exact chk_sound tabs 17 4211 c6.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 17 4228 c7.down ia (by omega) (by omega)
          ·
            by_cases h : ia < 4307
            ·
              by_cases h : ia < 4277
              ·
                by_cases h : ia < 4261
                ·
                  exact chk_sound tabs 16 4245 c8.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 16 4261 c9.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 4292
                ·
                  exact chk_sound tabs 15 4277 c10.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 15 4292 c11.down ia (by omega) (by omega)
            ·
              by_cases h : ia < 4335
              ·
                by_cases h : ia < 4321
                ·
                  exact chk_sound tabs 14 4307 c12.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 14 4321 c13.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 4349
                ·
                  exact chk_sound tabs 14 4335 c14.down ia (by omega) (by omega)
                ·
                  by_cases h : ia < 4362
                  ·
                    exact chk_sound tabs 13 4349 c15.down ia (by omega) (by omega)
                  ·
                    exact chk_sound tabs 13 4362 c16.down ia (by omega) (by omega)
        ·
          by_cases h : ia < 4470
          ·
            by_cases h : ia < 4424
            ·
              by_cases h : ia < 4400
              ·
                by_cases h : ia < 4388
                ·
                  exact chk_sound tabs 13 4375 c17.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 12 4388 c18.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 4412
                ·
                  exact chk_sound tabs 12 4400 c19.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 12 4412 c20.down ia (by omega) (by omega)
            ·
              by_cases h : ia < 4448
              ·
                by_cases h : ia < 4436
                ·
                  exact chk_sound tabs 12 4424 c21.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 12 4436 c22.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 4459
                ·
                  exact chk_sound tabs 11 4448 c23.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 11 4459 c24.down ia (by omega) (by omega)
          ·
            by_cases h : ia < 4513
            ·
              by_cases h : ia < 4492
              ·
                by_cases h : ia < 4481
                ·
                  exact chk_sound tabs 11 4470 c25.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 11 4481 c26.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 4503
                ·
                  exact chk_sound tabs 11 4492 c27.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 10 4503 c28.down ia (by omega) (by omega)
            ·
              by_cases h : ia < 4533
              ·
                by_cases h : ia < 4523
                ·
                  exact chk_sound tabs 10 4513 c29.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 10 4523 c30.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 4543
                ·
                  exact chk_sound tabs 10 4533 c31.down ia (by omega) (by omega)
                ·
                  by_cases h : ia < 4553
                  ·
                    exact chk_sound tabs 10 4543 c32.down ia (by omega) (by omega)
                  ·
                    exact chk_sound tabs 10 4553 c33.down ia (by omega) (by omega)
      ·
        by_cases h : ia < 4714
        ·
          by_cases h : ia < 4637
          ·
            by_cases h : ia < 4601
            ·
              by_cases h : ia < 4583
              ·
                by_cases h : ia < 4573
                ·
                  exact chk_sound tabs 10 4563 c34.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 10 4573 c35.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 4592
                ·
                  exact chk_sound tabs 9 4583 c36.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 9 4592 c37.down ia (by omega) (by omega)
            ·
              by_cases h : ia < 4619
              ·
                by_cases h : ia < 4610
                ·
                  exact chk_sound tabs 9 4601 c38.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 9 4610 c39.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 4628
                ·
                  exact chk_sound tabs 9 4619 c40.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 9 4628 c41.down ia (by omega) (by omega)
          ·
            by_cases h : ia < 4673
            ·
              by_cases h : ia < 4655
              ·
                by_cases h : ia < 4646
                ·
                  exact chk_sound tabs 9 4637 c42.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 9 4646 c43.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 4664
                ·
                  exact chk_sound tabs 9 4655 c44.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 9 4664 c45.down ia (by omega) (by omega)
            ·
              by_cases h : ia < 4690
              ·
                by_cases h : ia < 4682
                ·
                  exact chk_sound tabs 9 4673 c46.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 8 4682 c47.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 4698
                ·
                  exact chk_sound tabs 8 4690 c48.down ia (by omega) (by omega)
                ·
                  by_cases h : ia < 4706
                  ·
                    exact chk_sound tabs 8 4698 c49.down ia (by omega) (by omega)
                  ·
                    exact chk_sound tabs 8 4706 c50.down ia (by omega) (by omega)
        ·
          by_cases h : ia < 4778
          ·
            by_cases h : ia < 4746
            ·
              by_cases h : ia < 4730
              ·
                by_cases h : ia < 4722
                ·
                  exact chk_sound tabs 8 4714 c51.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 8 4722 c52.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 4738
                ·
                  exact chk_sound tabs 8 4730 c53.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 8 4738 c54.down ia (by omega) (by omega)
            ·
              by_cases h : ia < 4762
              ·
                by_cases h : ia < 4754
                ·
                  exact chk_sound tabs 8 4746 c55.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 8 4754 c56.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 4770
                ·
                  exact chk_sound tabs 8 4762 c57.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 8 4770 c58.down ia (by omega) (by omega)
          ·
            by_cases h : ia < 4809
            ·
              by_cases h : ia < 4794
              ·
                by_cases h : ia < 4786
                ·
                  exact chk_sound tabs 8 4778 c59.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 8 4786 c60.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 4802
                ·
                  exact chk_sound tabs 8 4794 c61.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 7 4802 c62.down ia (by omega) (by omega)
            ·
              by_cases h : ia < 4823
              ·
                by_cases h : ia < 4816
                ·
                  exact chk_sound tabs 7 4809 c63.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 7 4816 c64.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 4830
                ·
                  exact chk_sound tabs 7 4823 c65.down ia (by omega) (by omega)
                ·
                  by_cases h : ia < 4837
                  ·
                    exact chk_sound tabs 7 4830 c66.down ia (by omega) (by omega)
                  ·
                    exact chk_sound tabs 7 4837 c67.down ia (by omega) (by omega)
    ·
      by_cases h : ia < 5064
      ·
        by_cases h : ia < 4962
        ·
          by_cases h : ia < 4900
          ·
            by_cases h : ia < 4872
            ·
              by_cases h : ia < 4858
              ·
                by_cases h : ia < 4851
                ·
                  exact chk_sound tabs 7 4844 c68.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 7 4851 c69.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 4865
                ·
                  exact chk_sound tabs 7 4858 c70.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 7 4865 c71.down ia (by omega) (by omega)
            ·
              by_cases h : ia < 4886
              ·
                by_cases h : ia < 4879
                ·
                  exact chk_sound tabs 7 4872 c72.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 7 4879 c73.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 4893
                ·
                  exact chk_sound tabs 7 4886 c74.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 7 4893 c75.down ia (by omega) (by omega)
          ·
            by_cases h : ia < 4928
            ·
              by_cases h : ia < 4914
              ·
                by_cases h : ia < 4907
                ·
                  exact chk_sound tabs 7 4900 c76.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 7 4907 c77.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 4921
                ·
                  exact chk_sound tabs 7 4914 c78.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 7 4921 c79.down ia (by omega) (by omega)
            ·
              by_cases h : ia < 4942
              ·
                by_cases h : ia < 4935
                ·
                  exact chk_sound tabs 7 4928 c80.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 7 4935 c81.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 4949
                ·
                  exact chk_sound tabs 7 4942 c82.down ia (by omega) (by omega)
                ·
                  by_cases h : ia < 4956
                  ·
                    exact chk_sound tabs 7 4949 c83.down ia (by omega) (by omega)
                  ·
                    exact chk_sound tabs 6 4956 c84.down ia (by omega) (by omega)
        ·
          by_cases h : ia < 5010
          ·
            by_cases h : ia < 4986
            ·
              by_cases h : ia < 4974
              ·
                by_cases h : ia < 4968
                ·
                  exact chk_sound tabs 6 4962 c85.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 6 4968 c86.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 4980
                ·
                  exact chk_sound tabs 6 4974 c87.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 6 4980 c88.down ia (by omega) (by omega)
            ·
              by_cases h : ia < 4998
              ·
                by_cases h : ia < 4992
                ·
                  exact chk_sound tabs 6 4986 c89.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 6 4992 c90.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 5004
                ·
                  exact chk_sound tabs 6 4998 c91.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 6 5004 c92.down ia (by omega) (by omega)
          ·
            by_cases h : ia < 5034
            ·
              by_cases h : ia < 5022
              ·
                by_cases h : ia < 5016
                ·
                  exact chk_sound tabs 6 5010 c93.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 6 5016 c94.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 5028
                ·
                  exact chk_sound tabs 6 5022 c95.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 6 5028 c96.down ia (by omega) (by omega)
            ·
              by_cases h : ia < 5046
              ·
                by_cases h : ia < 5040
                ·
                  exact chk_sound tabs 6 5034 c97.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 6 5040 c98.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 5052
                ·
                  exact chk_sound tabs 6 5046 c99.down ia (by omega) (by omega)
                ·
                  by_cases h : ia < 5058
                  ·
                    exact chk_sound tabs 6 5052 c100.down ia (by omega) (by omega)
                  ·
                    exact chk_sound tabs 6 5058 c101.down ia (by omega) (by omega)
      ·
        by_cases h : ia < 5166
        ·
          by_cases h : ia < 5112
          ·
            by_cases h : ia < 5088
            ·
              by_cases h : ia < 5076
              ·
                by_cases h : ia < 5070
                ·
                  exact chk_sound tabs 6 5064 c102.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 6 5070 c103.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 5082
                ·
                  exact chk_sound tabs 6 5076 c104.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 6 5082 c105.down ia (by omega) (by omega)
            ·
              by_cases h : ia < 5100
              ·
                by_cases h : ia < 5094
                ·
                  exact chk_sound tabs 6 5088 c106.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 6 5094 c107.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 5106
                ·
                  exact chk_sound tabs 6 5100 c108.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 6 5106 c109.down ia (by omega) (by omega)
          ·
            by_cases h : ia < 5136
            ·
              by_cases h : ia < 5124
              ·
                by_cases h : ia < 5118
                ·
                  exact chk_sound tabs 6 5112 c110.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 6 5118 c111.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 5130
                ·
                  exact chk_sound tabs 6 5124 c112.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 6 5130 c113.down ia (by omega) (by omega)
            ·
              by_cases h : ia < 5148
              ·
                by_cases h : ia < 5142
                ·
                  exact chk_sound tabs 6 5136 c114.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 6 5142 c115.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 5154
                ·
                  exact chk_sound tabs 6 5148 c116.down ia (by omega) (by omega)
                ·
                  by_cases h : ia < 5160
                  ·
                    exact chk_sound tabs 6 5154 c117.down ia (by omega) (by omega)
                  ·
                    exact chk_sound tabs 6 5160 c118.down ia (by omega) (by omega)
        ·
          by_cases h : ia < 5214
          ·
            by_cases h : ia < 5190
            ·
              by_cases h : ia < 5178
              ·
                by_cases h : ia < 5172
                ·
                  exact chk_sound tabs 6 5166 c119.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 6 5172 c120.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 5184
                ·
                  exact chk_sound tabs 6 5178 c121.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 6 5184 c122.down ia (by omega) (by omega)
            ·
              by_cases h : ia < 5202
              ·
                by_cases h : ia < 5196
                ·
                  exact chk_sound tabs 6 5190 c123.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 6 5196 c124.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 5208
                ·
                  exact chk_sound tabs 6 5202 c125.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 6 5208 c126.down ia (by omega) (by omega)
          ·
            by_cases h : ia < 5238
            ·
              by_cases h : ia < 5226
              ·
                by_cases h : ia < 5220
                ·
                  exact chk_sound tabs 6 5214 c127.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 6 5220 c128.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 5232
                ·
                  exact chk_sound tabs 6 5226 c129.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 6 5232 c130.down ia (by omega) (by omega)
            ·
              by_cases h : ia < 5250
              ·
                by_cases h : ia < 5244
                ·
                  exact chk_sound tabs 6 5238 c131.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 6 5244 c132.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 5256
                ·
                  exact chk_sound tabs 6 5250 c133.down ia (by omega) (by omega)
                ·
                  by_cases h : ia < 5262
                  ·
                    exact chk_sound tabs 6 5256 c134.down ia (by omega) (by omega)
                  ·
                    exact chk_sound tabs 6 5262 c135.down ia (by omega) (by omega)
  ·
    by_cases h : ia < 5708
    ·
      by_cases h : ia < 5472
      ·
        by_cases h : ia < 5370
        ·
          by_cases h : ia < 5316
          ·
            by_cases h : ia < 5292
            ·
              by_cases h : ia < 5280
              ·
                by_cases h : ia < 5274
                ·
                  exact chk_sound tabs 6 5268 c136.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 6 5274 c137.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 5286
                ·
                  exact chk_sound tabs 6 5280 c138.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 6 5286 c139.down ia (by omega) (by omega)
            ·
              by_cases h : ia < 5304
              ·
                by_cases h : ia < 5298
                ·
                  exact chk_sound tabs 6 5292 c140.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 6 5298 c141.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 5310
                ·
                  exact chk_sound tabs 6 5304 c142.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 6 5310 c143.down ia (by omega) (by omega)
          ·
            by_cases h : ia < 5340
            ·
              by_cases h : ia < 5328
              ·
                by_cases h : ia < 5322
                ·
                  exact chk_sound tabs 6 5316 c144.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 6 5322 c145.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 5334
                ·
                  exact chk_sound tabs 6 5328 c146.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 6 5334 c147.down ia (by omega) (by omega)
            ·
              by_cases h : ia < 5352
              ·
                by_cases h : ia < 5346
                ·
                  exact chk_sound tabs 6 5340 c148.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 6 5346 c149.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 5358
                ·
                  exact chk_sound tabs 6 5352 c150.down ia (by omega) (by omega)
                ·
                  by_cases h : ia < 5364
                  ·
                    exact chk_sound tabs 6 5358 c151.down ia (by omega) (by omega)
                  ·
                    exact chk_sound tabs 6 5364 c152.down ia (by omega) (by omega)
        ·
          by_cases h : ia < 5418
          ·
            by_cases h : ia < 5394
            ·
              by_cases h : ia < 5382
              ·
                by_cases h : ia < 5376
                ·
                  exact chk_sound tabs 6 5370 c153.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 6 5376 c154.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 5388
                ·
                  exact chk_sound tabs 6 5382 c155.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 6 5388 c156.down ia (by omega) (by omega)
            ·
              by_cases h : ia < 5406
              ·
                by_cases h : ia < 5400
                ·
                  exact chk_sound tabs 6 5394 c157.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 6 5400 c158.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 5412
                ·
                  exact chk_sound tabs 6 5406 c159.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 6 5412 c160.down ia (by omega) (by omega)
          ·
            by_cases h : ia < 5442
            ·
              by_cases h : ia < 5430
              ·
                by_cases h : ia < 5424
                ·
                  exact chk_sound tabs 6 5418 c161.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 6 5424 c162.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 5436
                ·
                  exact chk_sound tabs 6 5430 c163.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 6 5436 c164.down ia (by omega) (by omega)
            ·
              by_cases h : ia < 5454
              ·
                by_cases h : ia < 5448
                ·
                  exact chk_sound tabs 6 5442 c165.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 6 5448 c166.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 5460
                ·
                  exact chk_sound tabs 6 5454 c167.down ia (by omega) (by omega)
                ·
                  by_cases h : ia < 5466
                  ·
                    exact chk_sound tabs 6 5460 c168.down ia (by omega) (by omega)
                  ·
                    exact chk_sound tabs 6 5466 c169.down ia (by omega) (by omega)
      ·
        by_cases h : ia < 5589
        ·
          by_cases h : ia < 5526
          ·
            by_cases h : ia < 5498
            ·
              by_cases h : ia < 5484
              ·
                by_cases h : ia < 5478
                ·
                  exact chk_sound tabs 6 5472 c170.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 6 5478 c171.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 5491
                ·
                  exact chk_sound tabs 7 5484 c172.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 7 5491 c173.down ia (by omega) (by omega)
            ·
              by_cases h : ia < 5512
              ·
                by_cases h : ia < 5505
                ·
                  exact chk_sound tabs 7 5498 c174.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 7 5505 c175.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 5519
                ·
                  exact chk_sound tabs 7 5512 c176.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 7 5519 c177.down ia (by omega) (by omega)
          ·
            by_cases h : ia < 5554
            ·
              by_cases h : ia < 5540
              ·
                by_cases h : ia < 5533
                ·
                  exact chk_sound tabs 7 5526 c178.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 7 5533 c179.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 5547
                ·
                  exact chk_sound tabs 7 5540 c180.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 7 5547 c181.down ia (by omega) (by omega)
            ·
              by_cases h : ia < 5568
              ·
                by_cases h : ia < 5561
                ·
                  exact chk_sound tabs 7 5554 c182.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 7 5561 c183.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 5575
                ·
                  exact chk_sound tabs 7 5568 c184.down ia (by omega) (by omega)
                ·
                  by_cases h : ia < 5582
                  ·
                    exact chk_sound tabs 7 5575 c185.down ia (by omega) (by omega)
                  ·
                    exact chk_sound tabs 7 5582 c186.down ia (by omega) (by omega)
        ·
          by_cases h : ia < 5645
          ·
            by_cases h : ia < 5617
            ·
              by_cases h : ia < 5603
              ·
                by_cases h : ia < 5596
                ·
                  exact chk_sound tabs 7 5589 c187.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 7 5596 c188.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 5610
                ·
                  exact chk_sound tabs 7 5603 c189.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 7 5610 c190.down ia (by omega) (by omega)
            ·
              by_cases h : ia < 5631
              ·
                by_cases h : ia < 5624
                ·
                  exact chk_sound tabs 7 5617 c191.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 7 5624 c192.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 5638
                ·
                  exact chk_sound tabs 7 5631 c193.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 7 5638 c194.down ia (by omega) (by omega)
          ·
            by_cases h : ia < 5673
            ·
              by_cases h : ia < 5659
              ·
                by_cases h : ia < 5652
                ·
                  exact chk_sound tabs 7 5645 c195.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 7 5652 c196.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 5666
                ·
                  exact chk_sound tabs 7 5659 c197.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 7 5666 c198.down ia (by omega) (by omega)
            ·
              by_cases h : ia < 5687
              ·
                by_cases h : ia < 5680
                ·
                  exact chk_sound tabs 7 5673 c199.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 7 5680 c200.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 5694
                ·
                  exact chk_sound tabs 7 5687 c201.down ia (by omega) (by omega)
                ·
                  by_cases h : ia < 5701
                  ·
                    exact chk_sound tabs 7 5694 c202.down ia (by omega) (by omega)
                  ·
                    exact chk_sound tabs 7 5701 c203.down ia (by omega) (by omega)
    ·
      by_cases h : ia < 5993
      ·
        by_cases h : ia < 5843
        ·
          by_cases h : ia < 5771
          ·
            by_cases h : ia < 5739
            ·
              by_cases h : ia < 5723
              ·
                by_cases h : ia < 5715
                ·
                  exact chk_sound tabs 7 5708 c204.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 8 5715 c205.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 5731
                ·
                  exact chk_sound tabs 8 5723 c206.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 8 5731 c207.down ia (by omega) (by omega)
            ·
              by_cases h : ia < 5755
              ·
                by_cases h : ia < 5747
                ·
                  exact chk_sound tabs 8 5739 c208.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 8 5747 c209.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 5763
                ·
                  exact chk_sound tabs 8 5755 c210.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 8 5763 c211.down ia (by omega) (by omega)
          ·
            by_cases h : ia < 5803
            ·
              by_cases h : ia < 5787
              ·
                by_cases h : ia < 5779
                ·
                  exact chk_sound tabs 8 5771 c212.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 8 5779 c213.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 5795
                ·
                  exact chk_sound tabs 8 5787 c214.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 8 5795 c215.down ia (by omega) (by omega)
            ·
              by_cases h : ia < 5819
              ·
                by_cases h : ia < 5811
                ·
                  exact chk_sound tabs 8 5803 c216.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 8 5811 c217.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 5827
                ·
                  exact chk_sound tabs 8 5819 c218.down ia (by omega) (by omega)
                ·
                  by_cases h : ia < 5835
                  ·
                    exact chk_sound tabs 8 5827 c219.down ia (by omega) (by omega)
                  ·
                    exact chk_sound tabs 8 5835 c220.down ia (by omega) (by omega)
        ·
          by_cases h : ia < 5911
          ·
            by_cases h : ia < 5875
            ·
              by_cases h : ia < 5859
              ·
                by_cases h : ia < 5851
                ·
                  exact chk_sound tabs 8 5843 c221.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 8 5851 c222.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 5867
                ·
                  exact chk_sound tabs 8 5859 c223.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 8 5867 c224.down ia (by omega) (by omega)
            ·
              by_cases h : ia < 5893
              ·
                by_cases h : ia < 5884
                ·
                  exact chk_sound tabs 9 5875 c225.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 9 5884 c226.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 5902
                ·
                  exact chk_sound tabs 9 5893 c227.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 9 5902 c228.down ia (by omega) (by omega)
          ·
            by_cases h : ia < 5947
            ·
              by_cases h : ia < 5929
              ·
                by_cases h : ia < 5920
                ·
                  exact chk_sound tabs 9 5911 c229.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 9 5920 c230.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 5938
                ·
                  exact chk_sound tabs 9 5929 c231.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 9 5938 c232.down ia (by omega) (by omega)
            ·
              by_cases h : ia < 5965
              ·
                by_cases h : ia < 5956
                ·
                  exact chk_sound tabs 9 5947 c233.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 9 5956 c234.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 5974
                ·
                  exact chk_sound tabs 9 5965 c235.down ia (by omega) (by omega)
                ·
                  by_cases h : ia < 5983
                  ·
                    exact chk_sound tabs 9 5974 c236.down ia (by omega) (by omega)
                  ·
                    exact chk_sound tabs 10 5983 c237.down ia (by omega) (by omega)
      ·
        by_cases h : ia < 6177
        ·
          by_cases h : ia < 6074
          ·
            by_cases h : ia < 6033
            ·
              by_cases h : ia < 6013
              ·
                by_cases h : ia < 6003
                ·
                  exact chk_sound tabs 10 5993 c238.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 10 6003 c239.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 6023
                ·
                  exact chk_sound tabs 10 6013 c240.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 10 6023 c241.down ia (by omega) (by omega)
            ·
              by_cases h : ia < 6053
              ·
                by_cases h : ia < 6043
                ·
                  exact chk_sound tabs 10 6033 c242.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 10 6043 c243.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 6063
                ·
                  exact chk_sound tabs 10 6053 c244.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 11 6063 c245.down ia (by omega) (by omega)
          ·
            by_cases h : ia < 6118
            ·
              by_cases h : ia < 6096
              ·
                by_cases h : ia < 6085
                ·
                  exact chk_sound tabs 11 6074 c246.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 11 6085 c247.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 6107
                ·
                  exact chk_sound tabs 11 6096 c248.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 11 6107 c249.down ia (by omega) (by omega)
            ·
              by_cases h : ia < 6141
              ·
                by_cases h : ia < 6129
                ·
                  exact chk_sound tabs 11 6118 c250.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 12 6129 c251.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 6153
                ·
                  exact chk_sound tabs 12 6141 c252.down ia (by omega) (by omega)
                ·
                  by_cases h : ia < 6165
                  ·
                    exact chk_sound tabs 12 6153 c253.down ia (by omega) (by omega)
                  ·
                    exact chk_sound tabs 12 6165 c254.down ia (by omega) (by omega)
        ·
          by_cases h : ia < 6290
          ·
            by_cases h : ia < 6230
            ·
              by_cases h : ia < 6203
              ·
                by_cases h : ia < 6190
                ·
                  exact chk_sound tabs 13 6177 c255.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 13 6190 c256.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 6216
                ·
                  exact chk_sound tabs 13 6203 c257.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 14 6216 c258.down ia (by omega) (by omega)
            ·
              by_cases h : ia < 6259
              ·
                by_cases h : ia < 6244
                ·
                  exact chk_sound tabs 14 6230 c259.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 15 6244 c260.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 6274
                ·
                  exact chk_sound tabs 15 6259 c261.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 16 6274 c262.down ia (by omega) (by omega)
          ·
            by_cases h : ia < 6361
            ·
              by_cases h : ia < 6323
              ·
                by_cases h : ia < 6306
                ·
                  exact chk_sound tabs 16 6290 c263.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 17 6306 c264.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 6341
                ·
                  exact chk_sound tabs 18 6323 c265.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 20 6341 c266.down ia (by omega) (by omega)
            ·
              by_cases h : ia < 6407
              ·
                by_cases h : ia < 6383
                ·
                  exact chk_sound tabs 22 6361 c267.down ia (by omega) (by omega)
                ·
                  exact chk_sound tabs 24 6383 c268.down ia (by omega) (by omega)
              ·
                by_cases h : ia < 6436
                ·
                  exact chk_sound tabs 29 6407 c269.down ia (by omega) (by omega)
                ·
                  by_cases h : ia < 6484
                  ·
                    exact chk_sound tabs 48 6436 c270.down ia (by omega) (by omega)
                  ·
                    exact chk_sound tabs 4 6484 c271.down ia (by omega) (by omega)

/-! ## The residues modulo 9 and the final assembly -/

private theorem cube9 (x : ℕ) : x ^ 3 % 9 = 0 ∨ x ^ 3 % 9 = 1 ∨ (x ^ 3 % 9 = 8 ∧ x % 3 = 2) := by
  have key : ∀ y < 9, y ^ 3 % 9 = 0 ∨ y ^ 3 % 9 = 1 ∨ (y ^ 3 % 9 = 8 ∧ y % 3 = 2) := by decide
  have h := key (x % 9) (Nat.mod_lt _ (by norm_num))
  rw [← Nat.pow_mod, Nat.mod_mod_of_dvd x (by norm_num : 3 ∣ 9)] at h
  exact h

private theorem sorted_case (a b c d : ℕ) (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c) (hd : 0 < d)
    (h : a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 = 7373170279850) : False := by
  have ha9 := cube9 a
  have hb9 := cube9 b
  have hc9 := cube9 c
  have hd9 := cube9 d
  have hmod : a % 3 = 2 ∧ b % 3 = 2 ∧ c % 3 = 2 := by omega
  obtain ⟨ia, rfl⟩ : ∃ ia, a = 3 * ia + 2 := ⟨a / 3, by omega⟩
  obtain ⟨ib, rfl⟩ : ∃ ib, b = 3 * ib + 2 := ⟨b / 3, by omega⟩
  obtain ⟨ic, rfl⟩ : ∃ ic, c = 3 * ic + 2 := ⟨c / 3, by omega⟩
  have hb3 : (3 * ib + 2) ^ 3 ≤ (3 * ia + 2) ^ 3 := Nat.pow_le_pow_left hab 3
  have hc3 : (3 * ic + 2) ^ 3 ≤ (3 * ib + 2) ^ 3 := Nat.pow_le_pow_left hbc 3
  have hd3 : d ^ 3 ≤ (3 * ic + 2) ^ 3 := Nat.pow_le_pow_left hcd 3
  have e1 : (12260 : ℕ) ^ 3 = 1842771176000 := by norm_num
  have e2 : (19466 : ℕ) ^ 3 = 7376157086696 := by norm_num
  have hlo : 4087 ≤ ia := by
    by_contra hc
    have h1 : (3 * ia + 2) ^ 3 ≤ 12260 ^ 3 := Nat.pow_le_pow_left (by omega) 3
    rw [e1] at h1
    omega
  have hhi : ia < 6488 := by
    by_contra hc
    have h1 : 19466 ^ 3 ≤ (3 * ia + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    rw [e2] at h1
    omega
  obtain ⟨ib0, nb, W, e⟩ := checkA_eq tabs ia
  have hk := cover ia hlo hhi
  rw [e] at hk
  exact core_sound tabs tabs_good _ ia ib0 nb W hk ib ic d (by omega) (by omega) hcd hd (by omega)

private theorem mm (u v : ℕ) : (max u v) ^ 3 + (min u v) ^ 3 = u ^ 3 + v ^ 3 := by
  rcases le_total u v with h | h
  · rw [max_eq_right h, min_eq_left h, Nat.add_comm]
  · rw [max_eq_left h, min_eq_right h]

private theorem no_rep (a b c d : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 = 7373170279850) : False := by
  have e1 := mm a b
  have e2 := mm c d
  have e3 := mm (max a b) (max c d)
  have e4 := mm (min a b) (min c d)
  have e5 := mm (min (max a b) (max c d)) (max (min a b) (min c d))
  refine sorted_case (max (max a b) (max c d)) (max (min (max a b) (max c d)) (max (min a b) (min c d)))
    (min (min (max a b) (max c d)) (max (min a b) (min c d))) (min (min a b) (min c d)) ?_ ?_ ?_ ?_ ?_
  · omega
  · omega
  · omega
  · omega
  · omega

end OMA.FourCubeStep

theorem OMA.solution : OMA.R_oeis_a057905_R1.H1 := by
  change 0 < 7373170279850 ∧ ¬ ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
    a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 = 7373170279850
  refine ⟨by norm_num, ?_⟩
  rintro ⟨a, b, c, d, ha, hb, hc, hd, h⟩
  exact OMA.FourCubeStep.no_rep a b c d ha hb hc hd h
