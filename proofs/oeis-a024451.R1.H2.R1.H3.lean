import OMAReductions.R_oeis_a024451_R1_H2_R1

/-!
# First omitted primes in the reciprocal-prime sum

Logan J. Kleinwaks's OEIS A293457 records the primes dividing the numerator of
the sum of the reciprocals of smaller primes, with a computation covering the
first ten million primes. The following certificate proves nondivisibility
for every prime strictly above 109 and at most one million. Its application
gives the third finite band in AaronChapman's reduction of mythintios's
first-omitted-prime step for Nicolas Bělohoubek's squarefreeness conjecture.

The product and unreduced numerator for an interval are computed together.
At the start of a window the large preceding integers can be reduced modulo
the product of that window, because every prime tested inside divides it.
The full integers at the endpoints of the larger intervals are checked
independently of each local residue test.
-/

/-! Numerator and denominator recurrences for an interval of primes. The recurrence for
A024451 is due to Henry Bottomley, and appears in the first reduction by mythintios. -/
namespace PrimeReciprocal

structure Pair where
  den : ℕ
  num : ℕ

def ident : Pair := ⟨1, 0⟩

def join (s t : Pair) : Pair :=
  ⟨s.den * t.den, s.num * t.den + s.den * t.num⟩

theorem join_ident (s : Pair) : join s ident = s := by
  cases s
  simp [join,ident]

theorem ident_join (s : Pair) : join ident s = s := by
  cases s
  simp [join,ident]

theorem join_assoc (s t u : Pair) : join (join s t) u = join s (join t u) := by
  cases s; cases t; cases u
  simp only [join, Pair.mk.injEq]
  constructor <;> ring

def leaf (n : ℕ) : Pair := if n.Prime then ⟨n,1⟩ else ident

def primePrefix : ℕ → Pair
  | 0 => ident
  | n+1 => join (primePrefix n) (leaf n)

theorem den_pos (r : ℕ) : 0 < (primePrefix r).den := by
  induction r with
  | zero => decide
  | succ r ih =>
    change 0 < (primePrefix r).den * (leaf r).den
    apply Nat.mul_pos ih
    by_cases hr : r.Prime
    · simpa [leaf,hr] using hr.pos
    · simp [leaf,hr,ident]

theorem harmonic (r : ℕ) :
    (∑ i ∈ Finset.range (Nat.count Nat.Prime r), (1 : ℚ)/(Nat.nth Nat.Prime i : ℚ)) =
      (↑(primePrefix r).num : ℚ) / (↑(primePrefix r).den : ℚ) := by
  induction r with
  | zero => simp [primePrefix,ident]
  | succ r ih =>
    rw [Nat.count_succ, primePrefix]
    by_cases hp : r.Prime
    · simp only [hp, if_true, Finset.sum_range_succ, Nat.nth_count hp, ih, leaf, join,
        Nat.cast_add, Nat.cast_mul, mul_one]
      have hden : ((primePrefix r).den : ℚ) ≠ 0 := by exact_mod_cast (den_pos r).ne'
      have hprime : (r : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      field_simp
    · simpa only [hp, if_false, add_zero, leaf, join_ident] using ih

theorem a_dvd (r : ℕ) : OMA.S_oeis_a024451.a (Nat.count Nat.Prime r) ∣ (primePrefix r).num := by
  unfold OMA.S_oeis_a024451.a
  rw [harmonic]
  have h := Rat.num_dvd (↑(primePrefix r).num : ℤ)
    (show (↑(primePrefix r).den : ℤ) ≠ 0 by exact_mod_cast (den_pos r).ne')
  obtain ⟨c,hc⟩ := h
  refine ⟨c.natAbs, ?_⟩
  simpa [Rat.divInt_eq_div, Int.natAbs_mul] using congrArg Int.natAbs hc

end PrimeReciprocal

namespace PrimeReciprocal

def smallWheel : ℕ := 614889782588491410
def largeWheel : ℕ := 31859922216514882472994712612884882347943397455845261801572455581221793199718983229129209378393737598846739958349321939385969157431911501587897104502825911424199535314186966406202746257787882290490976403494915167906940198715444794787513377598341829125206244211560990148010024147610427708453277298473903528373298080743935085750649985556810071075650280053596410371911941510906263746539070452097150451

theorem wheel_bounds : smallWheel * largeWheel ∣ Nat.factorial 1000 ∧
    Nat.factorial 1000 ∣ (smallWheel * largeWheel)^1000 := by decide +kernel

theorem small_bounds : smallWheel ∣ Nat.factorial 47 ∧
    Nat.factorial 47 ∣ smallWheel^47 := by decide +kernel

theorem coprime_wheel {n m w : ℕ} (lower : m < n) (upper : n ≤ m^2) (hm : 1 < m)
    (bounds : w ∣ Nat.factorial m ∧ Nat.factorial m ∣ w^m) : n.Coprime w ↔ n.Prime := by
  constructor
  · intro hc
    by_contra hh
    have hs := Nat.minFac_sq_le_self (by omega : 0<n) hh
    have hb : n.minFac ≤ m := by
      by_contra! hc'
      nlinarith [Nat.mul_le_mul hc' hc']
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hd := hp.dvd_of_dvd_pow ((Nat.dvd_factorial hp.pos hb).trans bounds.2)
    have e := Nat.dvd_gcd (Nat.minFac_dvd n) hd
    exact hp.ne_one (Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸ e))
  · intro hp
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    exact lower.not_ge (hp.dvd_factorial.mp (hd.trans bounds.1))

def quickPrime (n : ℕ) : Bool :=
  if n ≤ 47 then decide n.Prime else
    n.gcd smallWheel == 1 && (n ≤ 1000 || n.gcd largeWheel == 1)

theorem quickPrime_spec {n : ℕ} (hn : n ≤ 1000000) : quickPrime n = true ↔ n.Prime := by
  by_cases hs : n ≤ 47
  · simp [quickPrime,hs]
  by_cases hl : n ≤ 1000
  · simpa only [quickPrime,hs,if_false,hl,decide_true,Bool.true_or,Bool.and_true,beq_iff_eq]
      using (coprime_wheel (show 47 < n by omega) (show n ≤ 47^2 by norm_num; omega)
        (by decide) small_bounds)
  · simp only [quickPrime,hs,if_false,hl,decide_false,Bool.false_or,Bool.and_eq_true,beq_iff_eq]
    change n.Coprime smallWheel ∧ n.Coprime largeWheel ↔ n.Prime
    rw [← Nat.coprime_mul_iff_right]
    exact coprime_wheel (by omega : 1000 < n) hn (by decide) wheel_bounds

end PrimeReciprocal

namespace PrimeReciprocal

/-- Construct a state with evaluated natural coordinates before the next transition. -/
def withNat {α : Type} (f : ℕ → α) : ℕ → α
  | 0 => f 0
  | n+1 => f (n+1)

theorem withNat_eq {α : Type} (f : ℕ → α) (n : ℕ) : withNat f n = f n := by cases n <;> rfl

def pack (u v : ℕ) : Pair := withNat (fun a => withNat (fun b => ⟨a,b⟩) v) u

theorem pack_eq (u v : ℕ) : pack u v = ⟨u,v⟩ := by simp only [pack,withNat_eq]

def mulPair (a b : Pair) : Pair := pack (a.den*b.den) (a.num*b.den+a.den*b.num)

theorem mulPair_eq (a b : Pair) : mulPair a b = join a b := pack_eq ..

def markedLeaf (test : ℕ → Bool) (r : ℕ) : Pair := if test r then ⟨r,1⟩ else ident

def aggregate (test : ℕ → Bool) : ℕ → ℕ → Pair
  | 0, l => markedLeaf test l
  | h+1, l => mulPair (aggregate test h l) (aggregate test h (l+2^h))

def series (test : ℕ → Bool) : ℕ → Pair
  | 0 => ident
  | i+1 => join (series test i) (markedLeaf test i)

theorem series_add (test : ℕ → Bool) (h l : ℕ) :
    series test (l+2^h) = join (series test l) (aggregate test h l) := by
  induction h generalizing l with
  | zero => rfl
  | succ h ih =>
    rw [show l+2^(h+1) = l+2^h+2^h by rw [pow_succ]; omega, ih, ih l]
    rw [aggregate,mulPair_eq,join_assoc]

theorem leaf_dvd {test : ℕ → Bool} (h l r : ℕ) (hl : l ≤ r) (hr : r < l+2^h)
    (ht : test r = true) : r ∣ (aggregate test h l).den := by
  induction h generalizing l with
  | zero =>
    have e : r=l := by simp at hr; omega
    subst r
    simp [aggregate,markedLeaf,ht]
  | succ h ih =>
    rw [aggregate,mulPair_eq]
    change r ∣ (aggregate test h l).den * (aggregate test h (l+2^h)).den
    by_cases hm : r < l+2^h
    · exact dvd_mul_of_dvd_left (ih l hl hm) _
    · exact dvd_mul_of_dvd_right (ih (l+2^h) (by omega) (by rw [pow_succ] at hr; omega)) _

def transition (test : ℕ → Bool) (n : ℕ) : Option Pair → Option Pair
  | none => none
  | some s => if test n then
      if 109 < n && s.num % n == 0 then none
      else some (pack (s.den*n) (s.num*n+s.den))
    else some s

def scan (test : ℕ → Bool) : ℕ → ℕ → Option Pair → Option Pair
  | 0,l,s => transition test l s
  | h+1,l,s => scan test h (l+2^h) (scan test h l s)

theorem scan_none (test : ℕ → Bool) (h l : ℕ) : scan test h l none = none := by
  induction h generalizing l with
  | zero => rfl
  | succ h ih => simp only [scan,ih]

def Cong (m : ℕ) (a b : Pair) : Prop := Nat.ModEq m a.den b.den ∧ Nat.ModEq m a.num b.num

theorem congr_join {r : ℕ} {a b : Pair} (hb : Cong r a b) (t : Pair) :
    Cong r (join a t) (join b t) :=
  ⟨hb.1.mul_right _, (hb.2.mul_right _).add (hb.1.mul_right _)⟩

theorem scan_sound {test : ℕ → Bool} {r : ℕ} (ht : test r = true) (lower : 109 < r)
    (h l : ℕ) (a b : Pair) (ha : Cong r a (series test l))
    (ok : scan test h l (some a) = some b) :
    Cong r b (series test (l+2^h)) ∧
      (l ≤ r → r < l+2^h → (series test r).num % r ≠ 0) := by
  induction h generalizing l a b with
  | zero =>
    change transition test l (some a) = some b at ok
    rw [transition] at ok
    by_cases hp : test l = true
    · rw [if_pos hp] at ok
      split at ok
      · contradiction
      · rename_i pass
        have eq := Option.some.inj ok
        subst b
        constructor
        · simpa only [pow_zero,series,markedLeaf,hp,if_true,pack_eq,join,mul_one] using
            congr_join ha (⟨l,1⟩ : Pair)
        · intro lo hi
          have e : r=l := by simp at hi; omega
          subst r
          intro divisible
          apply pass
          apply Bool.and_eq_true_iff.mpr
          exact ⟨decide_eq_true lower, beq_iff_eq.mpr ((show a.num % l = (series test l).num % l from ha.2).trans divisible)⟩
    · rw [if_neg hp] at ok
      have eq := Option.some.inj ok
      subst b
      constructor
      · simpa [series,markedLeaf,hp,join_ident] using ha
      · intro lo hi
        have e : r=l := by simp at hi; omega
        exact (hp (e ▸ ht)).elim
  | succ h ih =>
    change scan test h (l+2^h) (scan test h l (some a)) = some b at ok
    cases e : scan test h l (some a) with
    | none => rw [e,scan_none] at ok; contradiction
    | some mid =>
      rw [e] at ok
      obtain ⟨hm,hl⟩ := ih l a mid ha e
      obtain ⟨he,hr⟩ := ih (l+2^h) mid b hm ok
      rw [show l+2^(h+1) = l+2^h+2^h by rw [pow_succ]; omega]
      exact ⟨he, fun lb ub => by
        by_cases m : r < l+2^h
        · exact hl lb m
        · exact hr (by omega) ub⟩

end PrimeReciprocal

namespace PrimeReciprocal

def window (test : ℕ → Bool) (d l : ℕ) (a : Pair) : Option Pair :=
  let t := aggregate test d l
  let u := pack (a.den % t.den) (a.num % t.den)
  match scan test d l (some u) with
  | none => none
  | some _ => some (mulPair a t)

theorem window_sound (test : ℕ → Bool) (d l : ℕ) (b : Pair)
    (hb : window test d l (series test l) = some b) :
    b = series test (l+2^d) ∧
    ∀ r, l ≤ r → r < l+2^d → 109 < r → test r = true → (series test r).num % r ≠ 0 := by
  let a := series test l
  let t := aggregate test d l
  let u := pack (a.den % t.den) (a.num % t.den)
  change (match scan test d l (some u) with
    | none => none | some _ => some (mulPair a t)) = some b at hb
  cases e : scan test d l (some u) with
  | none => rw [e] at hb; contradiction
  | some mid =>
    rw [e] at hb
    have h := Option.some.inj hb
    constructor
    · rw [← h,series_add,mulPair_eq]
    · intro r hl hr hr0 ht
      have hv : r ∣ t.den := leaf_dvd d l r hl hr ht
      have hu : Cong r u a := by
        dsimp only [u]
        rw [pack_eq]
        exact ⟨Nat.mod_mod_of_dvd _ hv, Nat.mod_mod_of_dvd _ hv⟩
      exact (scan_sound ht hr0 d l u mid hu e).2 hl hr

def blocks (test : ℕ → Bool) (d : ℕ) : ℕ → ℕ → Option Pair → Option Pair
  | 0,l,a => a.bind (window test d l)
  | h+1,l,a => blocks test d h (l+2^(d+h)) (blocks test d h l a)

theorem blocks_none (test : ℕ → Bool) (d h l : ℕ) : blocks test d h l none = none := by
  induction h generalizing l with
  | zero => rfl
  | succ h ih => simp only [blocks,ih]

theorem blocks_sound (test : ℕ → Bool) (d h l : ℕ) (b : Pair)
    (ok : blocks test d h l (some (series test l)) = some b) :
    b = series test (l+2^(d+h)) ∧
    ∀ r, l ≤ r → r < l+2^(d+h) → 109 < r → test r = true → (series test r).num % r ≠ 0 := by
  induction h generalizing l b with
  | zero => exact window_sound test d l b ok
  | succ h ih =>
    change blocks test d h (l+2^(d+h)) (blocks test d h l (some (series test l))) = some b at ok
    cases e : blocks test d h l (some (series test l)) with
    | none => rw [e,blocks_none] at ok; contradiction
    | some mid =>
      rw [e] at ok
      obtain ⟨hm,hl⟩ := ih l mid e
      rw [hm] at ok
      obtain ⟨he,hr⟩ := ih (l+2^(d+h)) b ok
      rw [show l+2^(d+(h+1)) = l+2^(d+h)+2^(d+h) by rw [← Nat.add_assoc,pow_succ]; omega]
      exact ⟨he,fun r lb ub lo hp => by
        by_cases m : r < l+2^(d+h)
        · exact hl r lb m lo hp
        · exact hr r (by omega) ub lo hp⟩

theorem checked_residues (test : ℕ → Bool)
    (hprime : ∀ n ≤ 1000000, test n = true ↔ n.Prime)
    (ok : (blocks test 10 10 0 (some ident)).isSome = true) :
    ∀ r, 109 < r → r ≤ 1000000 → r.Prime → (primePrefix r).num % r ≠ 0 := by
  have hmodel (n : ℕ) (hn : n ≤ 1000000) : series test n = primePrefix n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [series,primePrefix,ih (by omega)]
      by_cases hp : n.Prime
      · simp only [markedLeaf,leaf,hp,if_true,(hprime n (by omega)).2 hp]
      · have hx : ¬test n = true := fun hp' => hp ((hprime n (by omega)).1 hp')
        simp [markedLeaf,leaf,hp,hx]
  intro r lower upper hr
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp ok
  have he := (blocks_sound test 10 10 0 b hb).2 r (by omega) (by norm_num; omega) lower ((hprime r upper).2 hr)
  simpa only [hmodel r upper] using he

end PrimeReciprocal

namespace PrimeReciprocal

def included (n : ℕ) : Bool := n ≤ 1000000 && quickPrime n

theorem included_spec (n : ℕ) (hn : n ≤ 1000000) : included n = true ↔ n.Prime := by
  simpa only [included,hn,decide_true,Bool.true_and] using quickPrime_spec hn


end PrimeReciprocal

namespace PrimeReciprocal

deriving instance DecidableEq for Pair

theorem combineChecks (h l : ℕ) {a b c : Option Pair}
    (left : blocks included 10 h l a = b)
    (right : blocks included 10 h (l+2^(10+h)) b = c) :
    blocks included 10 (h+1) l a = c := by
  change blocks included 10 h (l+2^(10+h)) (blocks included 10 h l a) = c
  rw [left]
  exact right

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st0 : {s : Pair // s = mulPair ident (aggregate included 14 0)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st1 : {s : Pair // s = mulPair st0.val (aggregate included 14 16384)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st2 : {s : Pair // s = mulPair st1.val (aggregate included 14 32768)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st3 : {s : Pair // s = mulPair st2.val (aggregate included 14 49152)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st4 : {s : Pair // s = mulPair st3.val (aggregate included 14 65536)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st5 : {s : Pair // s = mulPair st4.val (aggregate included 14 81920)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st6 : {s : Pair // s = mulPair st5.val (aggregate included 14 98304)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st7 : {s : Pair // s = mulPair st6.val (aggregate included 14 114688)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st8 : {s : Pair // s = mulPair st7.val (aggregate included 14 131072)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st9 : {s : Pair // s = mulPair st8.val (aggregate included 14 147456)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st10 : {s : Pair // s = mulPair st9.val (aggregate included 14 163840)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st11 : {s : Pair // s = mulPair st10.val (aggregate included 14 180224)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st12 : {s : Pair // s = mulPair st11.val (aggregate included 14 196608)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st13 : {s : Pair // s = mulPair st12.val (aggregate included 14 212992)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st14 : {s : Pair // s = mulPair st13.val (aggregate included 14 229376)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st15 : {s : Pair // s = mulPair st14.val (aggregate included 14 245760)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st16 : {s : Pair // s = mulPair st15.val (aggregate included 14 262144)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st17 : {s : Pair // s = mulPair st16.val (aggregate included 14 278528)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st18 : {s : Pair // s = mulPair st17.val (aggregate included 14 294912)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st19 : {s : Pair // s = mulPair st18.val (aggregate included 14 311296)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st20 : {s : Pair // s = mulPair st19.val (aggregate included 14 327680)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st21 : {s : Pair // s = mulPair st20.val (aggregate included 14 344064)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st22 : {s : Pair // s = mulPair st21.val (aggregate included 14 360448)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st23 : {s : Pair // s = mulPair st22.val (aggregate included 14 376832)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st24 : {s : Pair // s = mulPair st23.val (aggregate included 14 393216)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st25 : {s : Pair // s = mulPair st24.val (aggregate included 14 409600)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st26 : {s : Pair // s = mulPair st25.val (aggregate included 14 425984)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st27 : {s : Pair // s = mulPair st26.val (aggregate included 14 442368)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st28 : {s : Pair // s = mulPair st27.val (aggregate included 14 458752)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st29 : {s : Pair // s = mulPair st28.val (aggregate included 14 475136)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st30 : {s : Pair // s = mulPair st29.val (aggregate included 14 491520)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st31 : {s : Pair // s = mulPair st30.val (aggregate included 14 507904)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st32 : {s : Pair // s = mulPair st31.val (aggregate included 14 524288)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st33 : {s : Pair // s = mulPair st32.val (aggregate included 14 540672)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st34 : {s : Pair // s = mulPair st33.val (aggregate included 14 557056)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st35 : {s : Pair // s = mulPair st34.val (aggregate included 14 573440)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st36 : {s : Pair // s = mulPair st35.val (aggregate included 14 589824)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st37 : {s : Pair // s = mulPair st36.val (aggregate included 14 606208)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st38 : {s : Pair // s = mulPair st37.val (aggregate included 14 622592)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st39 : {s : Pair // s = mulPair st38.val (aggregate included 14 638976)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st40 : {s : Pair // s = mulPair st39.val (aggregate included 14 655360)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st41 : {s : Pair // s = mulPair st40.val (aggregate included 14 671744)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st42 : {s : Pair // s = mulPair st41.val (aggregate included 14 688128)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st43 : {s : Pair // s = mulPair st42.val (aggregate included 14 704512)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st44 : {s : Pair // s = mulPair st43.val (aggregate included 14 720896)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st45 : {s : Pair // s = mulPair st44.val (aggregate included 14 737280)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st46 : {s : Pair // s = mulPair st45.val (aggregate included 14 753664)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st47 : {s : Pair // s = mulPair st46.val (aggregate included 14 770048)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st48 : {s : Pair // s = mulPair st47.val (aggregate included 14 786432)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st49 : {s : Pair // s = mulPair st48.val (aggregate included 14 802816)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st50 : {s : Pair // s = mulPair st49.val (aggregate included 14 819200)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st51 : {s : Pair // s = mulPair st50.val (aggregate included 14 835584)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st52 : {s : Pair // s = mulPair st51.val (aggregate included 14 851968)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st53 : {s : Pair // s = mulPair st52.val (aggregate included 14 868352)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st54 : {s : Pair // s = mulPair st53.val (aggregate included 14 884736)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st55 : {s : Pair // s = mulPair st54.val (aggregate included 14 901120)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st56 : {s : Pair // s = mulPair st55.val (aggregate included 14 917504)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st57 : {s : Pair // s = mulPair st56.val (aggregate included 14 933888)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st58 : {s : Pair // s = mulPair st57.val (aggregate included 14 950272)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st59 : {s : Pair // s = mulPair st58.val (aggregate included 14 966656)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st60 : {s : Pair // s = mulPair st59.val (aggregate included 14 983040)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st61 : {s : Pair // s = mulPair st60.val (aggregate included 14 999424)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st62 : {s : Pair // s = mulPair st61.val (aggregate included 14 1015808)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
def st63 : {s : Pair // s = mulPair st62.val (aggregate included 14 1032192)} :=
  ⟨_, by conv => rhs; whnf⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000000 in
theorem all_checked : (blocks included 10 10 0 (some ident)).isSome = true := by
  have h0 : blocks included 10 4 0 (some ident) = some st0.val := by decide +kernel
  have h1 : blocks included 10 4 16384 (some st0.val) = some st1.val := by decide +kernel
  have h2 : blocks included 10 4 32768 (some st1.val) = some st2.val := by decide +kernel
  have h3 : blocks included 10 4 49152 (some st2.val) = some st3.val := by decide +kernel
  have h4 : blocks included 10 4 65536 (some st3.val) = some st4.val := by decide +kernel
  have h5 : blocks included 10 4 81920 (some st4.val) = some st5.val := by decide +kernel
  have h6 : blocks included 10 4 98304 (some st5.val) = some st6.val := by decide +kernel
  have h7 : blocks included 10 4 114688 (some st6.val) = some st7.val := by decide +kernel
  have h8 : blocks included 10 4 131072 (some st7.val) = some st8.val := by decide +kernel
  have h9 : blocks included 10 4 147456 (some st8.val) = some st9.val := by decide +kernel
  have h10 : blocks included 10 4 163840 (some st9.val) = some st10.val := by decide +kernel
  have h11 : blocks included 10 4 180224 (some st10.val) = some st11.val := by decide +kernel
  have h12 : blocks included 10 4 196608 (some st11.val) = some st12.val := by decide +kernel
  have h13 : blocks included 10 4 212992 (some st12.val) = some st13.val := by decide +kernel
  have h14 : blocks included 10 4 229376 (some st13.val) = some st14.val := by decide +kernel
  have h15 : blocks included 10 4 245760 (some st14.val) = some st15.val := by decide +kernel
  have h16 : blocks included 10 4 262144 (some st15.val) = some st16.val := by decide +kernel
  have h17 : blocks included 10 4 278528 (some st16.val) = some st17.val := by decide +kernel
  have h18 : blocks included 10 4 294912 (some st17.val) = some st18.val := by decide +kernel
  have h19 : blocks included 10 4 311296 (some st18.val) = some st19.val := by decide +kernel
  have h20 : blocks included 10 4 327680 (some st19.val) = some st20.val := by decide +kernel
  have h21 : blocks included 10 4 344064 (some st20.val) = some st21.val := by decide +kernel
  have h22 : blocks included 10 4 360448 (some st21.val) = some st22.val := by decide +kernel
  have h23 : blocks included 10 4 376832 (some st22.val) = some st23.val := by decide +kernel
  have h24 : blocks included 10 4 393216 (some st23.val) = some st24.val := by decide +kernel
  have h25 : blocks included 10 4 409600 (some st24.val) = some st25.val := by decide +kernel
  have h26 : blocks included 10 4 425984 (some st25.val) = some st26.val := by decide +kernel
  have h27 : blocks included 10 4 442368 (some st26.val) = some st27.val := by decide +kernel
  have h28 : blocks included 10 4 458752 (some st27.val) = some st28.val := by decide +kernel
  have h29 : blocks included 10 4 475136 (some st28.val) = some st29.val := by decide +kernel
  have h30 : blocks included 10 4 491520 (some st29.val) = some st30.val := by decide +kernel
  have h31 : blocks included 10 4 507904 (some st30.val) = some st31.val := by decide +kernel
  have h32 : blocks included 10 4 524288 (some st31.val) = some st32.val := by decide +kernel
  have h33 : blocks included 10 4 540672 (some st32.val) = some st33.val := by decide +kernel
  have h34 : blocks included 10 4 557056 (some st33.val) = some st34.val := by decide +kernel
  have h35 : blocks included 10 4 573440 (some st34.val) = some st35.val := by decide +kernel
  have h36 : blocks included 10 4 589824 (some st35.val) = some st36.val := by decide +kernel
  have h37 : blocks included 10 4 606208 (some st36.val) = some st37.val := by decide +kernel
  have h38 : blocks included 10 4 622592 (some st37.val) = some st38.val := by decide +kernel
  have h39 : blocks included 10 4 638976 (some st38.val) = some st39.val := by decide +kernel
  have h40 : blocks included 10 4 655360 (some st39.val) = some st40.val := by decide +kernel
  have h41 : blocks included 10 4 671744 (some st40.val) = some st41.val := by decide +kernel
  have h42 : blocks included 10 4 688128 (some st41.val) = some st42.val := by decide +kernel
  have h43 : blocks included 10 4 704512 (some st42.val) = some st43.val := by decide +kernel
  have h44 : blocks included 10 4 720896 (some st43.val) = some st44.val := by decide +kernel
  have h45 : blocks included 10 4 737280 (some st44.val) = some st45.val := by decide +kernel
  have h46 : blocks included 10 4 753664 (some st45.val) = some st46.val := by decide +kernel
  have h47 : blocks included 10 4 770048 (some st46.val) = some st47.val := by decide +kernel
  have h48 : blocks included 10 4 786432 (some st47.val) = some st48.val := by decide +kernel
  have h49 : blocks included 10 4 802816 (some st48.val) = some st49.val := by decide +kernel
  have h50 : blocks included 10 4 819200 (some st49.val) = some st50.val := by decide +kernel
  have h51 : blocks included 10 4 835584 (some st50.val) = some st51.val := by decide +kernel
  have h52 : blocks included 10 4 851968 (some st51.val) = some st52.val := by decide +kernel
  have h53 : blocks included 10 4 868352 (some st52.val) = some st53.val := by decide +kernel
  have h54 : blocks included 10 4 884736 (some st53.val) = some st54.val := by decide +kernel
  have h55 : blocks included 10 4 901120 (some st54.val) = some st55.val := by decide +kernel
  have h56 : blocks included 10 4 917504 (some st55.val) = some st56.val := by decide +kernel
  have h57 : blocks included 10 4 933888 (some st56.val) = some st57.val := by decide +kernel
  have h58 : blocks included 10 4 950272 (some st57.val) = some st58.val := by decide +kernel
  have h59 : blocks included 10 4 966656 (some st58.val) = some st59.val := by decide +kernel
  have h60 : blocks included 10 4 983040 (some st59.val) = some st60.val := by decide +kernel
  have h61 : blocks included 10 4 999424 (some st60.val) = some st61.val := by decide +kernel
  have h62 : blocks included 10 4 1015808 (some st61.val) = some st62.val := by decide +kernel
  have h63 : blocks included 10 4 1032192 (some st62.val) = some st63.val := by decide +kernel
  have h : blocks included 10 10 0 (some ident) = some st63.val :=
    (combineChecks 9 0 (combineChecks 8 0 (combineChecks 7 0 (combineChecks 6 0 (combineChecks 5 0 (combineChecks 4 0 h0 h1) (combineChecks 4 32768 h2 h3)) (combineChecks 5 65536 (combineChecks 4 65536 h4 h5) (combineChecks 4 98304 h6 h7))) (combineChecks 6 131072 (combineChecks 5 131072 (combineChecks 4 131072 h8 h9) (combineChecks 4 163840 h10 h11)) (combineChecks 5 196608 (combineChecks 4 196608 h12 h13) (combineChecks 4 229376 h14 h15)))) (combineChecks 7 262144 (combineChecks 6 262144 (combineChecks 5 262144 (combineChecks 4 262144 h16 h17) (combineChecks 4 294912 h18 h19)) (combineChecks 5 327680 (combineChecks 4 327680 h20 h21) (combineChecks 4 360448 h22 h23))) (combineChecks 6 393216 (combineChecks 5 393216 (combineChecks 4 393216 h24 h25) (combineChecks 4 425984 h26 h27)) (combineChecks 5 458752 (combineChecks 4 458752 h28 h29) (combineChecks 4 491520 h30 h31))))) (combineChecks 8 524288 (combineChecks 7 524288 (combineChecks 6 524288 (combineChecks 5 524288 (combineChecks 4 524288 h32 h33) (combineChecks 4 557056 h34 h35)) (combineChecks 5 589824 (combineChecks 4 589824 h36 h37) (combineChecks 4 622592 h38 h39))) (combineChecks 6 655360 (combineChecks 5 655360 (combineChecks 4 655360 h40 h41) (combineChecks 4 688128 h42 h43)) (combineChecks 5 720896 (combineChecks 4 720896 h44 h45) (combineChecks 4 753664 h46 h47)))) (combineChecks 7 786432 (combineChecks 6 786432 (combineChecks 5 786432 (combineChecks 4 786432 h48 h49) (combineChecks 4 819200 h50 h51)) (combineChecks 5 851968 (combineChecks 4 851968 h52 h53) (combineChecks 4 884736 h54 h55))) (combineChecks 6 917504 (combineChecks 5 917504 (combineChecks 4 917504 h56 h57) (combineChecks 4 950272 h58 h59)) (combineChecks 5 983040 (combineChecks 4 983040 h60 h61) (combineChecks 4 1015808 h62 h63))))))
  exact congrArg Option.isSome h

/-- No prime in this interval divides the numerator at its first omitted position. -/
theorem ordinary_prime_exclusion {r : ℕ} (hr : r.Prime) (lower : 109 < r) (upper : r ≤ 1000000) :
    ¬ r ∣ OMA.S_oeis_a024451.a (Nat.count Nat.Prime r) := by
  intro hd
  exact checked_residues included included_spec all_checked r lower upper hr
    (Nat.mod_eq_zero_of_dvd (hd.trans (a_dvd r)))

end PrimeReciprocal

theorem OMA.solution : OMA.R_oeis_a024451_R1_H2_R1.H3 := by
  intro r hr lower upper hd
  exact (PrimeReciprocal.ordinary_prime_exclusion hr (by omega) upper hd).elim
