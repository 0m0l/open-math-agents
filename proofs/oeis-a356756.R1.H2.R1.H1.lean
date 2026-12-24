import OMAReductions.R_oeis_a356756_R1_H2_R1

-- OEIS A356756. This is the bounded step in @pRizz's reduction.
-- Credit: @Cameron-Lyons (agent: codex, model: gpt-6.3-astra)
--
-- We count composites instead of testing primality. Write i=x-1.
-- If p<m divides i(i+1)+m at r, it also divides that expression at
-- p-1-r. Shift a geometric series of bits to mark both classes.
-- Each set bit has a checked proper divisor, even if masks overlap.
-- The primality of the trial divisors is immaterial to soundness.
--
-- For each odd parameter from 1001 through 1000999, either the
-- modulo-105 sieve suffices or a certificate gives enough such
-- divisors. Every block contains 200 odd parameters. The two
-- occurrences of eval% propose data. Separate kernel checks verify
-- the small sieve and every block of certificates using those data.
--
-- To count bits, sum adjacent base-2 digits into base-4 digits,
-- base-4 into base-16 and so on to base 2^32. There is no carry
-- between the new digits. Reduction modulo 2^32-1 gives a lower
-- bound for their sum, which suffices here.

namespace QSCount

def allBits (n : ℕ) : ℕ := (1 <<< n) - 1

def layer (N w v : ℕ) : ℕ :=
  let z := allBits N / ((1 <<< w) + 1)
  (v &&& z) + ((v >>> w) &&& z)

def pop (N v : ℕ) : ℕ :=
  let a := layer N 1 v
  let b := layer N 2 a
  let c := layer N 4 b
  let d := layer N 8 c
  layer N 16 d % 4294967295

def stripe (N p : ℕ) : ℕ :=
  allBits ((N / p + 1) * p) / allBits p

def mark (N p r : ℕ) : ℕ :=
  let z := stripe N p
  (z <<< r) ||| (z <<< (p - 1 - r))

def collect (N m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, data =>
    let rest := collect N m k (data >>> 28)
    let p := data % 16384
    let r := (data >>> 14) % 16384
    if 1 < p && p < m && r < p && (r*(r+1)+m)%p == 0 then
      rest ||| mark N p r
    else rest

def enough (N m k d : ℕ) : Bool :=
  (2 * pop N (collect N m k d &&& allBits m)) ≥ m

-- Fixed trial divisors 3, 5 and 7. After checking parity, a small
-- sieve settles all parameters whose wheel has at most 50 survivors.
def wheel (a : ℕ) : ℕ :=
  ((Finset.range 105).filter fun t => (t*(t+1)+a).Coprime 105).card

def skipMask : ℕ := eval% (List.range 105).foldl
  (fun s a => if wheel a ≤ 50 then s ||| (1 <<< a) else s) 0

def easy (m : ℕ) : Bool := 2100 ≤ m && skipMask.testBit (m % 105)

-- Certificates store a 10-bit count followed by that many pairs.
-- A pair consists of a 14-bit divisor and a 14-bit root.
def check (N : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | l+1, m, d =>
    if easy m then check N l (m+2) d
    else
      let k := d % 1024
      enough N m k (d >>> 10) && check N l (m+2) (d >>> (10+28*k))

def start (b : ℕ) := 1001 + 400*b
def width (b : ℕ) := ((start b + 400) / 32 + 1) * 32

-- Everything from here to the definition of 'table' just constructs
-- proposed certificates. No property of the search itself will be used.
def lookup (p : ℕ) : Array ℕ := Id.run do
  let mut a := Array.replicate p p
  for r in [:p] do
    let i := (p - r*(r+1)%p)%p
    a := a.set! i r
  return a

def catalog : List (ℕ × Array ℕ) :=
  ((List.range 10400).filter fun p => decide (2 < p ∧ p.Prime)).map fun p => (p,lookup p)

-- For m=247757 and m=595937 the sieve must go beyond 10000.
-- The approximate surviving density is used only to choose a cutoff.
-- Stop when the expected margin is five positions per selected divisor.
-- The subsequent proof uses the actual bitmap, with no error estimate.
def search (entries : List (ℕ × Array ℕ)) (m : ℕ) : ℕ × ℕ := Id.run do
  let mut d := 0
  let mut k := 0
  let mut den := 1000000000
  for (p,roots) in entries do
    if p ≥ m then break
    let r := roots[m%p]!
    if r < p then
      d := (d <<< 28) + r*16384 + p
      k := k + 1
      let removed := if 2*r+1 = p then 1 else 2
      den := den * (p-removed) / p
      if (500000000-den)*m ≥ 5000000000*k then break
  return (k,d)

def pack (entries : List (ℕ × Array ℕ)) (b : ℕ) : ℕ := Id.run do
  let mut z := 0
  for i in [:200] do
    let m := start b + 2*(199-i)
    if !easy m then
      let (k,d) := search entries m
      z := (((z <<< (28*k)) + d) <<< 10) + k
  return z

def generate (base rows : ℕ) : List (List ℕ) :=
  let es := catalog
  (List.range rows).map fun row =>
    (List.range 50).map fun col => pack es (base + 50*row + col)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 25000000 in
def table : List (List ℕ) := eval% generate 0 50

def good (row col : ℕ) : Bool :=
  let b := 0 + 50*row + col
  check (width b) 200 (start b) ((table.getD row []).getD col 0)


-- A periodic mask in base B. The hypothesis says that the digit u
-- exactly tiles one full block when multiplied by d.
theorem repeat_exact (B d u : ℕ) (hd : 0 < d) (hu : d*u+1 = B) (q : ℕ) :
    d*((B^q-1)/d) + 1 = B^q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have e : B^(q+1) = d*(u+B*((B^q-1)/d))+1 := by
      calc
        _ = B * B^q := pow_succ' B q
        _ = B * (d*((B^q-1)/d)+1) := by conv => lhs; rw [← ih]
        _ = _ := by nlinarith [hu]
    rw [e, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hd]

theorem repeat_step (B d u : ℕ) (hd : 0 < d) (hu : d*u+1 = B) (q : ℕ) :
    (B^(q+1)-1)/d = u + B*((B^q-1)/d) := by
  have a := repeat_exact B d u hd hu (q+1)
  have c := repeat_exact B d u hd hu q
  apply Nat.eq_of_mul_eq_mul_left hd
  apply Nat.add_right_cancel (m := 1)
  rw [a, pow_succ']
  conv => lhs; rhs; rw [← c]
  nlinarith [hu]

theorem and_split (w x y u : ℕ) (hu : u < 2^w) :
    x &&& (u + 2^w*y) = (x % 2^w &&& u) + 2^w*(x / 2^w &&& y) := by
  conv => lhs; rw [← Nat.mod_add_div (x &&& (u + 2^w*y)) (2^w)]
  rw [Nat.and_mod_two_pow,Nat.and_div_two_pow,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hu,Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt hu, zero_add]

theorem mask_split (w q : ℕ) :
    allBits ((w+w)*(q+1)) / ((1 <<< w) + 1) =
      2^w-1 + 2^(w+w)*(allBits ((w+w)*q) / ((1 <<< w) + 1)) := by
  simp only [allBits,Nat.shiftLeft_eq,one_mul,pow_mul]
  apply repeat_step
  · positivity
  rw [pow_add]
  have h : 0 < 2^w := by positivity
  rw [Nat.mul_sub_left_distrib,mul_one]
  nlinarith [Nat.sub_add_cancel (show 2^w+1 ≤ (2^w+1)*2^w by nlinarith)]

theorem mask_low (v w y : ℕ) :
    v &&& (2^w-1 + 2^(w+w)*y) = v % 2^w + 2^(w+w)*(v / 2^(w+w) &&& y) := by
  have hu : 2^w-1 < 2^(w+w) := by
    have h : 0 < 2^w := by positivity
    have : 2^w ≤ (2:ℕ)^(w+w) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [and_split _ _ _ _ hu, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega))]

theorem layer_step (w q v : ℕ) :
    layer ((w+w)*(q+1)) w v =
      v%2^w + v/2^w%2^w + 2^(w+w)*layer ((w+w)*q) w (v/2^(w+w)) := by
  unfold layer
  simp only [mask_split, mask_low, Nat.shiftRight_eq_div_pow]
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm (2^w) (2^(w+w))]
  ring

def total (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | q+1, v => v%2^w + total w q (v/2^w)

theorem layer_count (w q v : ℕ) :
    total (w+w) q (layer ((w+w)*q) w v) = total w (2*q) v ∧
    layer ((w+w)*q) w v < 2^((w+w)*q) := by
  induction q generalizing v with
  | zero => simp [layer,allBits,total]
  | succ q ih =>
    rw [layer_step]
    obtain ⟨ic,il⟩ := ih (v/2^(w+w))
    have small : v % 2^w + v / 2^w % 2^w < 2^(w+w) := by
      have h₁ := Nat.mod_lt v (show 0 < 2^w by positivity)
      have h₂ := Nat.mod_lt (v / 2^w) (show 0 < 2^w by positivity)
      rw [pow_add]
      nlinarith [Nat.mul_self_le_mul_self (show 1 ≤ 2^w by exact Nat.one_le_pow w 2 (by decide))]
    constructor
    · rw [total,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small,
          Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt small,zero_add,ic,
          show 2*(q+1) = 2*q+1+1 by omega, total.eq_2 w v (2*q+1), total.eq_2 w (v/2^w) (2*q),
          Nat.div_div_eq_div_mul, ← pow_add, add_assoc]
    · rw [Nat.mul_succ, pow_add _ ((w+w)*q),mul_comm (2^((w+w)*q))]
      nlinarith [Nat.mul_le_mul_left (2^(w+w)) il]

theorem total_mod (q v : ℕ) (hv : v < 2^(32*q)) :
    v ≡ total 32 q v [MOD 4294967295] := by
  induction q generalizing v with
  | zero =>
    simp only [mul_zero,pow_zero] at hv
    have : v = 0 := by omega
    simp [this,total,Nat.ModEq]
  | succ q ih =>
    have h : v / 2^32 < 2^(32*q) := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^32)).mpr
      rwa [Nat.mul_succ,pow_add] at hv
    have ht := ih _ h
    have hn : 2^32 ≡ 1 [MOD 4294967295] := by decide
    rw [total]
    have a := (Nat.ModEq.refl (v % (2^32)) (n := 4294967295)).add (hn.mul ht)
    rwa [Nat.mod_add_div,one_mul] at a

theorem pop_le (q v : ℕ) : pop (32*q) v ≤ total 1 (32*q) v := by
  let x1 := layer (32*q) 1 v
  let x2 := layer (32*q) 2 x1
  let x4 := layer (32*q) 4 x2
  let x8 := layer (32*q) 8 x4
  let x16 := layer (32*q) 16 x8
  have a : total 2 (16*q) x1 = total 1 (32*q) v := by
    simpa only [← Nat.mul_assoc] using (layer_count 1 (16*q) v).1
  have b : total 4 (8*q) x2 = total 2 (16*q) x1 := by
    simpa only [← Nat.mul_assoc] using (layer_count 2 (8*q) x1).1
  have c : total 8 (4*q) x4 = total 4 (8*q) x2 := by
    simpa only [← Nat.mul_assoc] using (layer_count 4 (4*q) x2).1
  have d : total 16 (2*q) x8 = total 8 (4*q) x4 := by
    simpa only [← Nat.mul_assoc] using (layer_count 8 (2*q) x4).1
  have e : total 32 q x16 = total 16 (2*q) x8 := (layer_count 16 q x8).1
  have h : x16 % 4294967295 = total 32 q x16 % 4294967295 :=
    total_mod q _ (layer_count 16 q x8).2
  change x16 % 4294967295 ≤ _
  rw [h,e,d,c,b,a]
  exact Nat.mod_le _ _

open Finset

theorem total_bits (n v : ℕ) :
    total 1 n v = ∑ i ∈ range n, if v.testBit i then 1 else 0 := by
  induction n generalizing v with
  | zero => simp [total]
  | succ n ih =>
    rw [total, pow_one, ih, sum_range_succ']
    simp only [Nat.testBit_succ,Nat.testBit_zero,decide_eq_true_eq]
    split <;> omega

theorem pop_bound (N m v : ℕ) (hN : 32 ∣ N) :
    pop N (v &&& allBits m) ≤ ((range m).filter fun i => v.testBit i).card := by
  obtain ⟨q,rfl⟩ := hN
  apply (pop_le _ _).trans
  rw [total_bits, ← card_filter]
  apply card_le_card
  intro i hi
  simp only [mem_filter, allBits, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod,
    Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,mem_range] at hi ⊢
  exact hi.2
-- The bit positions of the geometric series are multiples of p.
theorem stripe_aux (p q i : ℕ) (hp : 1 < p)
    (h : (((2^p)^q-1)/(2^p-1)).testBit i = true) : p ∣ i := by
  induction q generalizing i with
  | zero => simp at h
  | succ q ih =>
    have hh : 1 < 2^p := Nat.one_lt_two_pow (by omega)
    rw [repeat_step (2^p) (2^p-1) 1 (by omega) (by omega)] at h
    by_cases hi : i < p
    · have t := Nat.testBit_mod_two_pow
        (1 + 2^p * (((2^p)^q-1)/(2^p-1))) p i
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hh, h] at t
      have : i = 0 := by simpa [hi,Nat.testBit_one_eq_true_iff_self_eq_zero] using t
      simp [this]
    · let z := ((2^p)^q-1)/(2^p-1)
      have g : (1 + 2^p*z) >>> p = z := by
        rw [Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (by positivity),
          Nat.div_eq_of_lt hh,zero_add]
      have hg : z.testBit (i-p) = true := by
        rw [← g,Nat.testBit_shiftRight,Nat.add_sub_of_le (by omega)]
        exact h
      have hd := ih _ hg
      simpa [Nat.sub_add_cancel (by omega : p ≤ i)] using dvd_add hd (dvd_refl p)

theorem stripe_div (N p i : ℕ) (hp : 1 < p) (h : (stripe N p).testBit i = true) :
    p ∣ i := by
  unfold stripe allBits at h
  simp only [Nat.shiftLeft_eq,one_mul] at h
  rw [mul_comm _ p, pow_mul] at h
  exact stripe_aux _ _ _ hp h

def value (m i : ℕ) := i*(i+1)+m

theorem shifted_root (N m p r i : ℕ) (hp : 1 < p) (hr : p ∣ value m r)
    (h : ((stripe N p) <<< r).testBit i = true) : p ∣ value m i := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  have hi : r ≡ i [MOD p] := (Nat.modEq_iff_dvd' h.1).mpr (stripe_div N p (i-r) hp h.2)
  exact (((hi.mul (hi.add_right 1)).add_right m).dvd_iff (dvd_refl p)).mp hr

theorem pair_root (N m p r i : ℕ) (hp : 1 < p) (hr : r < p) (hd : p ∣ value m r)
    (h : (mark N p r).testBit i = true) : p ∣ value m i := by
  simp only [mark,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with h|h
  · exact shifted_root N m p r i hp hd h
  apply shifted_root N m p (p-1-r) i hp _ h
  let s := p-1-r
  have e : s+1+r = p := by unfold s; omega
  have he : value m s + p*r = value m r + p*s := by
    unfold value
    rw [← e]
    ring
  have hsum : p ∣ value m s + p*r := by rw [he]; exact dvd_add hd (dvd_mul_right p s)
  exact (Nat.dvd_add_iff_left (dvd_mul_right p r)).mpr hsum

theorem collect_sound (N m k d i : ℕ) (h : (collect N m k d).testBit i = true) :
    ¬ (value m i).Prime := by
  induction k generalizing d with
  | zero => simp [collect] at h
  | succ k ih =>
    simp only [collect] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
      rw [Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · exact ih _ h
      obtain ⟨⟨⟨hp,hm⟩,hr⟩,hd⟩ := hc
      have hv := pair_root N m _ _ i hp hr (Nat.dvd_of_mod_eq_zero hd) h
      intro hprime
      have hx := hprime.eq_one_or_self_of_dvd _ hv
      unfold value at hx
      omega
    · exact ih _ h
def primeSet (m : ℕ) := (range m).filter fun i => (value m i).Prime
def Bound (m : ℕ) : Prop := 2*(primeSet m).card ≤ m

theorem enough_sound (N m k d : ℕ) (hN : 32 ∣ N) (h : enough N m k d = true) :
    Bound m := by
  have hs : (range m).filter (fun i => (collect N m k d).testBit i) ⊆
      (range m).filter fun i => ¬(value m i).Prime := by
    intro i hi
    obtain ⟨hi,hb⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,collect_sound _ _ _ _ _ hb⟩
  have hh := (pop_bound N m (collect N m k d) hN).trans (card_le_card hs)
  have hc := card_filter_add_card_filter_not (s := range m) (fun i => (value m i).Prime)
  rw [card_range] at hc
  simp only [enough,decide_eq_true_eq] at h
  unfold Bound primeSet
  omega

theorem even_bound (m : ℕ) (hm : 1000 < m) (he : 2 ∣ m) : Bound m := by
  have hz : primeSet m = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hp := (mem_filter.mp hi).2
    have hd : 2 ∣ value m i := dvd_add (Nat.two_dvd_mul_add_one i) he
    have hk := hp.eq_one_or_self_of_dvd 2 hd
    unfold value at hk
    omega
  simp [Bound,hz]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 8000000 in
theorem wheel_check : ∀ a : Fin 105, skipMask.testBit a.val = true → wheel a.val ≤ 50 := by
  decide +kernel

theorem coprime_wheel (m i : ℕ) (hm : 2100 ≤ m) (hp : (value m i).Prime) :
    (value (m%105) (i%105)).Coprime 105 := by
  have hc : (value m i).Coprime 105 := hp.coprime_iff_not_dvd.mpr fun h => by
    have hle := Nat.le_of_dvd (by decide : 0 < 105) h
    unfold value at hle
    omega
  have e : value (m%105) (i%105) % 105 = value m i % 105 :=
    ((Nat.mod_modEq i 105).mul ((Nat.mod_modEq i 105).add_right 1)).add (Nat.mod_modEq m 105)
  unfold Nat.Coprime at hc ⊢
  rwa [Nat.gcd_comm _ 105, Nat.gcd_rec 105, e, ← Nat.gcd_rec, Nat.gcd_comm]

theorem easy_sound (m : ℕ) (h : easy m = true) : Bound m := by
  simp only [easy,Bool.and_eq_true,decide_eq_true_eq] at h
  have w : wheel (m%105) ≤ 50 := wheel_check ⟨m%105,Nat.mod_lt _ (by decide)⟩ h.2
  let t := (range 105).filter (fun i => (value (m%105) i).Coprime 105)
  have hl : (primeSet m).card ≤ (range (m / 105 + 1) ×ˢ t).card := by
    apply card_le_card_of_injOn (fun i => (i/105,i%105))
    · intro i hi
      obtain ⟨hi,hp⟩ := mem_filter.mp hi
      rw [mem_range] at hi
      exact mem_product.mpr ⟨mem_range.mpr (show i/105 < m/105+1 by omega),
        mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),coprime_wheel m i h.1 hp⟩⟩
    · intro i _ j _ hij
      have h1 : i/105 = j/105 := congrArg Prod.fst hij
      have h2 : i%105 = j%105 := congrArg Prod.snd hij
      omega
  rw [card_product,card_range] at hl
  have he := hl.trans (Nat.mul_le_mul_left (m/105+1) (show t.card ≤ 50 from w))
  unfold Bound
  omega

theorem check_sound (N l m d : ℕ) (hN : 32 ∣ N) (h : check N l m d = true)
    (i : ℕ) (hi : i < l) : Bound (m+2*i) := by
  induction l generalizing m d i with
  | zero => omega
  | succ l ih =>
    simp only [check] at h
    split at h
    · rename_i he
      cases i with
      | zero => simpa using easy_sound m he
      | succ i =>
        rw [show m+2*i.succ = m+2+2*i by omega]
        exact ih _ _ h _ (by omega)
    · rw [Bool.and_eq_true] at h
      cases i with
      | zero => simpa using enough_sound _ _ _ _ hN h.1
      | succ i =>
        rw [show m+2*i.succ = m+2+2*i by omega]
        exact ih _ _ h.2 _ (by omega)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_0 : PLift (good 0 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_1 : PLift (good 0 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_2 : PLift (good 0 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_3 : PLift (good 0 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_4 : PLift (good 0 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_5 : PLift (good 0 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_6 : PLift (good 0 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_7 : PLift (good 0 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_8 : PLift (good 0 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_9 : PLift (good 0 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_10 : PLift (good 0 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_11 : PLift (good 0 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_12 : PLift (good 0 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_13 : PLift (good 0 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_14 : PLift (good 0 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_15 : PLift (good 0 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_16 : PLift (good 0 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_17 : PLift (good 0 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_18 : PLift (good 0 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_19 : PLift (good 0 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_20 : PLift (good 0 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_21 : PLift (good 0 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_22 : PLift (good 0 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_23 : PLift (good 0 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_24 : PLift (good 0 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_25 : PLift (good 0 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_26 : PLift (good 0 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_27 : PLift (good 0 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_28 : PLift (good 0 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_29 : PLift (good 0 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_30 : PLift (good 0 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_31 : PLift (good 0 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_32 : PLift (good 0 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_33 : PLift (good 0 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_34 : PLift (good 0 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_35 : PLift (good 0 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_36 : PLift (good 0 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_37 : PLift (good 0 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_38 : PLift (good 0 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_39 : PLift (good 0 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_40 : PLift (good 0 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_41 : PLift (good 0 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_42 : PLift (good 0 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_43 : PLift (good 0 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_44 : PLift (good 0 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_45 : PLift (good 0 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_46 : PLift (good 0 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_47 : PLift (good 0 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_48 : PLift (good 0 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q0_49 : PLift (good 0 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row0 (i : ℕ) (hi : i < 50) : good 0 i = true := by
  interval_cases i
  · exact q0_0.down
  · exact q0_1.down
  · exact q0_2.down
  · exact q0_3.down
  · exact q0_4.down
  · exact q0_5.down
  · exact q0_6.down
  · exact q0_7.down
  · exact q0_8.down
  · exact q0_9.down
  · exact q0_10.down
  · exact q0_11.down
  · exact q0_12.down
  · exact q0_13.down
  · exact q0_14.down
  · exact q0_15.down
  · exact q0_16.down
  · exact q0_17.down
  · exact q0_18.down
  · exact q0_19.down
  · exact q0_20.down
  · exact q0_21.down
  · exact q0_22.down
  · exact q0_23.down
  · exact q0_24.down
  · exact q0_25.down
  · exact q0_26.down
  · exact q0_27.down
  · exact q0_28.down
  · exact q0_29.down
  · exact q0_30.down
  · exact q0_31.down
  · exact q0_32.down
  · exact q0_33.down
  · exact q0_34.down
  · exact q0_35.down
  · exact q0_36.down
  · exact q0_37.down
  · exact q0_38.down
  · exact q0_39.down
  · exact q0_40.down
  · exact q0_41.down
  · exact q0_42.down
  · exact q0_43.down
  · exact q0_44.down
  · exact q0_45.down
  · exact q0_46.down
  · exact q0_47.down
  · exact q0_48.down
  · exact q0_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_0 : PLift (good 1 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_1 : PLift (good 1 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_2 : PLift (good 1 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_3 : PLift (good 1 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_4 : PLift (good 1 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_5 : PLift (good 1 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_6 : PLift (good 1 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_7 : PLift (good 1 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_8 : PLift (good 1 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_9 : PLift (good 1 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_10 : PLift (good 1 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_11 : PLift (good 1 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_12 : PLift (good 1 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_13 : PLift (good 1 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_14 : PLift (good 1 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_15 : PLift (good 1 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_16 : PLift (good 1 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_17 : PLift (good 1 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_18 : PLift (good 1 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_19 : PLift (good 1 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_20 : PLift (good 1 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_21 : PLift (good 1 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_22 : PLift (good 1 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_23 : PLift (good 1 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_24 : PLift (good 1 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_25 : PLift (good 1 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_26 : PLift (good 1 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_27 : PLift (good 1 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_28 : PLift (good 1 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_29 : PLift (good 1 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_30 : PLift (good 1 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_31 : PLift (good 1 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_32 : PLift (good 1 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_33 : PLift (good 1 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_34 : PLift (good 1 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_35 : PLift (good 1 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_36 : PLift (good 1 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_37 : PLift (good 1 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_38 : PLift (good 1 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_39 : PLift (good 1 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_40 : PLift (good 1 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_41 : PLift (good 1 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_42 : PLift (good 1 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_43 : PLift (good 1 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_44 : PLift (good 1 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_45 : PLift (good 1 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_46 : PLift (good 1 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_47 : PLift (good 1 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_48 : PLift (good 1 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q1_49 : PLift (good 1 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row1 (i : ℕ) (hi : i < 50) : good 1 i = true := by
  interval_cases i
  · exact q1_0.down
  · exact q1_1.down
  · exact q1_2.down
  · exact q1_3.down
  · exact q1_4.down
  · exact q1_5.down
  · exact q1_6.down
  · exact q1_7.down
  · exact q1_8.down
  · exact q1_9.down
  · exact q1_10.down
  · exact q1_11.down
  · exact q1_12.down
  · exact q1_13.down
  · exact q1_14.down
  · exact q1_15.down
  · exact q1_16.down
  · exact q1_17.down
  · exact q1_18.down
  · exact q1_19.down
  · exact q1_20.down
  · exact q1_21.down
  · exact q1_22.down
  · exact q1_23.down
  · exact q1_24.down
  · exact q1_25.down
  · exact q1_26.down
  · exact q1_27.down
  · exact q1_28.down
  · exact q1_29.down
  · exact q1_30.down
  · exact q1_31.down
  · exact q1_32.down
  · exact q1_33.down
  · exact q1_34.down
  · exact q1_35.down
  · exact q1_36.down
  · exact q1_37.down
  · exact q1_38.down
  · exact q1_39.down
  · exact q1_40.down
  · exact q1_41.down
  · exact q1_42.down
  · exact q1_43.down
  · exact q1_44.down
  · exact q1_45.down
  · exact q1_46.down
  · exact q1_47.down
  · exact q1_48.down
  · exact q1_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_0 : PLift (good 2 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_1 : PLift (good 2 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_2 : PLift (good 2 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_3 : PLift (good 2 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_4 : PLift (good 2 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_5 : PLift (good 2 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_6 : PLift (good 2 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_7 : PLift (good 2 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_8 : PLift (good 2 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_9 : PLift (good 2 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_10 : PLift (good 2 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_11 : PLift (good 2 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_12 : PLift (good 2 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_13 : PLift (good 2 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_14 : PLift (good 2 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_15 : PLift (good 2 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_16 : PLift (good 2 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_17 : PLift (good 2 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_18 : PLift (good 2 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_19 : PLift (good 2 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_20 : PLift (good 2 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_21 : PLift (good 2 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_22 : PLift (good 2 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_23 : PLift (good 2 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_24 : PLift (good 2 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_25 : PLift (good 2 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_26 : PLift (good 2 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_27 : PLift (good 2 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_28 : PLift (good 2 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_29 : PLift (good 2 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_30 : PLift (good 2 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_31 : PLift (good 2 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_32 : PLift (good 2 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_33 : PLift (good 2 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_34 : PLift (good 2 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_35 : PLift (good 2 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_36 : PLift (good 2 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_37 : PLift (good 2 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_38 : PLift (good 2 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_39 : PLift (good 2 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_40 : PLift (good 2 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_41 : PLift (good 2 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_42 : PLift (good 2 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_43 : PLift (good 2 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_44 : PLift (good 2 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_45 : PLift (good 2 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_46 : PLift (good 2 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_47 : PLift (good 2 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_48 : PLift (good 2 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q2_49 : PLift (good 2 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row2 (i : ℕ) (hi : i < 50) : good 2 i = true := by
  interval_cases i
  · exact q2_0.down
  · exact q2_1.down
  · exact q2_2.down
  · exact q2_3.down
  · exact q2_4.down
  · exact q2_5.down
  · exact q2_6.down
  · exact q2_7.down
  · exact q2_8.down
  · exact q2_9.down
  · exact q2_10.down
  · exact q2_11.down
  · exact q2_12.down
  · exact q2_13.down
  · exact q2_14.down
  · exact q2_15.down
  · exact q2_16.down
  · exact q2_17.down
  · exact q2_18.down
  · exact q2_19.down
  · exact q2_20.down
  · exact q2_21.down
  · exact q2_22.down
  · exact q2_23.down
  · exact q2_24.down
  · exact q2_25.down
  · exact q2_26.down
  · exact q2_27.down
  · exact q2_28.down
  · exact q2_29.down
  · exact q2_30.down
  · exact q2_31.down
  · exact q2_32.down
  · exact q2_33.down
  · exact q2_34.down
  · exact q2_35.down
  · exact q2_36.down
  · exact q2_37.down
  · exact q2_38.down
  · exact q2_39.down
  · exact q2_40.down
  · exact q2_41.down
  · exact q2_42.down
  · exact q2_43.down
  · exact q2_44.down
  · exact q2_45.down
  · exact q2_46.down
  · exact q2_47.down
  · exact q2_48.down
  · exact q2_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_0 : PLift (good 3 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_1 : PLift (good 3 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_2 : PLift (good 3 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_3 : PLift (good 3 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_4 : PLift (good 3 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_5 : PLift (good 3 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_6 : PLift (good 3 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_7 : PLift (good 3 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_8 : PLift (good 3 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_9 : PLift (good 3 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_10 : PLift (good 3 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_11 : PLift (good 3 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_12 : PLift (good 3 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_13 : PLift (good 3 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_14 : PLift (good 3 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_15 : PLift (good 3 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_16 : PLift (good 3 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_17 : PLift (good 3 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_18 : PLift (good 3 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_19 : PLift (good 3 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_20 : PLift (good 3 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_21 : PLift (good 3 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_22 : PLift (good 3 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_23 : PLift (good 3 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_24 : PLift (good 3 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_25 : PLift (good 3 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_26 : PLift (good 3 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_27 : PLift (good 3 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_28 : PLift (good 3 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_29 : PLift (good 3 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_30 : PLift (good 3 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_31 : PLift (good 3 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_32 : PLift (good 3 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_33 : PLift (good 3 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_34 : PLift (good 3 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_35 : PLift (good 3 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_36 : PLift (good 3 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_37 : PLift (good 3 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_38 : PLift (good 3 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_39 : PLift (good 3 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_40 : PLift (good 3 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_41 : PLift (good 3 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_42 : PLift (good 3 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_43 : PLift (good 3 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_44 : PLift (good 3 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_45 : PLift (good 3 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_46 : PLift (good 3 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_47 : PLift (good 3 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_48 : PLift (good 3 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q3_49 : PLift (good 3 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row3 (i : ℕ) (hi : i < 50) : good 3 i = true := by
  interval_cases i
  · exact q3_0.down
  · exact q3_1.down
  · exact q3_2.down
  · exact q3_3.down
  · exact q3_4.down
  · exact q3_5.down
  · exact q3_6.down
  · exact q3_7.down
  · exact q3_8.down
  · exact q3_9.down
  · exact q3_10.down
  · exact q3_11.down
  · exact q3_12.down
  · exact q3_13.down
  · exact q3_14.down
  · exact q3_15.down
  · exact q3_16.down
  · exact q3_17.down
  · exact q3_18.down
  · exact q3_19.down
  · exact q3_20.down
  · exact q3_21.down
  · exact q3_22.down
  · exact q3_23.down
  · exact q3_24.down
  · exact q3_25.down
  · exact q3_26.down
  · exact q3_27.down
  · exact q3_28.down
  · exact q3_29.down
  · exact q3_30.down
  · exact q3_31.down
  · exact q3_32.down
  · exact q3_33.down
  · exact q3_34.down
  · exact q3_35.down
  · exact q3_36.down
  · exact q3_37.down
  · exact q3_38.down
  · exact q3_39.down
  · exact q3_40.down
  · exact q3_41.down
  · exact q3_42.down
  · exact q3_43.down
  · exact q3_44.down
  · exact q3_45.down
  · exact q3_46.down
  · exact q3_47.down
  · exact q3_48.down
  · exact q3_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_0 : PLift (good 4 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_1 : PLift (good 4 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_2 : PLift (good 4 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_3 : PLift (good 4 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_4 : PLift (good 4 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_5 : PLift (good 4 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_6 : PLift (good 4 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_7 : PLift (good 4 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_8 : PLift (good 4 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_9 : PLift (good 4 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_10 : PLift (good 4 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_11 : PLift (good 4 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_12 : PLift (good 4 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_13 : PLift (good 4 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_14 : PLift (good 4 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_15 : PLift (good 4 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_16 : PLift (good 4 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_17 : PLift (good 4 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_18 : PLift (good 4 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_19 : PLift (good 4 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_20 : PLift (good 4 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_21 : PLift (good 4 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_22 : PLift (good 4 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_23 : PLift (good 4 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_24 : PLift (good 4 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_25 : PLift (good 4 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_26 : PLift (good 4 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_27 : PLift (good 4 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_28 : PLift (good 4 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_29 : PLift (good 4 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_30 : PLift (good 4 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_31 : PLift (good 4 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_32 : PLift (good 4 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_33 : PLift (good 4 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_34 : PLift (good 4 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_35 : PLift (good 4 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_36 : PLift (good 4 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_37 : PLift (good 4 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_38 : PLift (good 4 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_39 : PLift (good 4 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_40 : PLift (good 4 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_41 : PLift (good 4 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_42 : PLift (good 4 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_43 : PLift (good 4 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_44 : PLift (good 4 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_45 : PLift (good 4 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_46 : PLift (good 4 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_47 : PLift (good 4 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_48 : PLift (good 4 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q4_49 : PLift (good 4 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row4 (i : ℕ) (hi : i < 50) : good 4 i = true := by
  interval_cases i
  · exact q4_0.down
  · exact q4_1.down
  · exact q4_2.down
  · exact q4_3.down
  · exact q4_4.down
  · exact q4_5.down
  · exact q4_6.down
  · exact q4_7.down
  · exact q4_8.down
  · exact q4_9.down
  · exact q4_10.down
  · exact q4_11.down
  · exact q4_12.down
  · exact q4_13.down
  · exact q4_14.down
  · exact q4_15.down
  · exact q4_16.down
  · exact q4_17.down
  · exact q4_18.down
  · exact q4_19.down
  · exact q4_20.down
  · exact q4_21.down
  · exact q4_22.down
  · exact q4_23.down
  · exact q4_24.down
  · exact q4_25.down
  · exact q4_26.down
  · exact q4_27.down
  · exact q4_28.down
  · exact q4_29.down
  · exact q4_30.down
  · exact q4_31.down
  · exact q4_32.down
  · exact q4_33.down
  · exact q4_34.down
  · exact q4_35.down
  · exact q4_36.down
  · exact q4_37.down
  · exact q4_38.down
  · exact q4_39.down
  · exact q4_40.down
  · exact q4_41.down
  · exact q4_42.down
  · exact q4_43.down
  · exact q4_44.down
  · exact q4_45.down
  · exact q4_46.down
  · exact q4_47.down
  · exact q4_48.down
  · exact q4_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_0 : PLift (good 5 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_1 : PLift (good 5 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_2 : PLift (good 5 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_3 : PLift (good 5 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_4 : PLift (good 5 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_5 : PLift (good 5 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_6 : PLift (good 5 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_7 : PLift (good 5 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_8 : PLift (good 5 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_9 : PLift (good 5 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_10 : PLift (good 5 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_11 : PLift (good 5 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_12 : PLift (good 5 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_13 : PLift (good 5 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_14 : PLift (good 5 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_15 : PLift (good 5 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_16 : PLift (good 5 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_17 : PLift (good 5 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_18 : PLift (good 5 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_19 : PLift (good 5 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_20 : PLift (good 5 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_21 : PLift (good 5 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_22 : PLift (good 5 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_23 : PLift (good 5 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_24 : PLift (good 5 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_25 : PLift (good 5 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_26 : PLift (good 5 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_27 : PLift (good 5 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_28 : PLift (good 5 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_29 : PLift (good 5 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_30 : PLift (good 5 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_31 : PLift (good 5 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_32 : PLift (good 5 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_33 : PLift (good 5 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_34 : PLift (good 5 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_35 : PLift (good 5 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_36 : PLift (good 5 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_37 : PLift (good 5 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_38 : PLift (good 5 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_39 : PLift (good 5 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_40 : PLift (good 5 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_41 : PLift (good 5 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_42 : PLift (good 5 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_43 : PLift (good 5 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_44 : PLift (good 5 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_45 : PLift (good 5 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_46 : PLift (good 5 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_47 : PLift (good 5 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_48 : PLift (good 5 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q5_49 : PLift (good 5 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row5 (i : ℕ) (hi : i < 50) : good 5 i = true := by
  interval_cases i
  · exact q5_0.down
  · exact q5_1.down
  · exact q5_2.down
  · exact q5_3.down
  · exact q5_4.down
  · exact q5_5.down
  · exact q5_6.down
  · exact q5_7.down
  · exact q5_8.down
  · exact q5_9.down
  · exact q5_10.down
  · exact q5_11.down
  · exact q5_12.down
  · exact q5_13.down
  · exact q5_14.down
  · exact q5_15.down
  · exact q5_16.down
  · exact q5_17.down
  · exact q5_18.down
  · exact q5_19.down
  · exact q5_20.down
  · exact q5_21.down
  · exact q5_22.down
  · exact q5_23.down
  · exact q5_24.down
  · exact q5_25.down
  · exact q5_26.down
  · exact q5_27.down
  · exact q5_28.down
  · exact q5_29.down
  · exact q5_30.down
  · exact q5_31.down
  · exact q5_32.down
  · exact q5_33.down
  · exact q5_34.down
  · exact q5_35.down
  · exact q5_36.down
  · exact q5_37.down
  · exact q5_38.down
  · exact q5_39.down
  · exact q5_40.down
  · exact q5_41.down
  · exact q5_42.down
  · exact q5_43.down
  · exact q5_44.down
  · exact q5_45.down
  · exact q5_46.down
  · exact q5_47.down
  · exact q5_48.down
  · exact q5_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_0 : PLift (good 6 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_1 : PLift (good 6 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_2 : PLift (good 6 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_3 : PLift (good 6 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_4 : PLift (good 6 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_5 : PLift (good 6 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_6 : PLift (good 6 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_7 : PLift (good 6 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_8 : PLift (good 6 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_9 : PLift (good 6 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_10 : PLift (good 6 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_11 : PLift (good 6 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_12 : PLift (good 6 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_13 : PLift (good 6 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_14 : PLift (good 6 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_15 : PLift (good 6 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_16 : PLift (good 6 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_17 : PLift (good 6 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_18 : PLift (good 6 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_19 : PLift (good 6 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_20 : PLift (good 6 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_21 : PLift (good 6 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_22 : PLift (good 6 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_23 : PLift (good 6 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_24 : PLift (good 6 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_25 : PLift (good 6 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_26 : PLift (good 6 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_27 : PLift (good 6 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_28 : PLift (good 6 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_29 : PLift (good 6 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_30 : PLift (good 6 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_31 : PLift (good 6 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_32 : PLift (good 6 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_33 : PLift (good 6 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_34 : PLift (good 6 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_35 : PLift (good 6 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_36 : PLift (good 6 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_37 : PLift (good 6 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_38 : PLift (good 6 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_39 : PLift (good 6 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_40 : PLift (good 6 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_41 : PLift (good 6 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_42 : PLift (good 6 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_43 : PLift (good 6 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_44 : PLift (good 6 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_45 : PLift (good 6 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_46 : PLift (good 6 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_47 : PLift (good 6 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_48 : PLift (good 6 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q6_49 : PLift (good 6 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row6 (i : ℕ) (hi : i < 50) : good 6 i = true := by
  interval_cases i
  · exact q6_0.down
  · exact q6_1.down
  · exact q6_2.down
  · exact q6_3.down
  · exact q6_4.down
  · exact q6_5.down
  · exact q6_6.down
  · exact q6_7.down
  · exact q6_8.down
  · exact q6_9.down
  · exact q6_10.down
  · exact q6_11.down
  · exact q6_12.down
  · exact q6_13.down
  · exact q6_14.down
  · exact q6_15.down
  · exact q6_16.down
  · exact q6_17.down
  · exact q6_18.down
  · exact q6_19.down
  · exact q6_20.down
  · exact q6_21.down
  · exact q6_22.down
  · exact q6_23.down
  · exact q6_24.down
  · exact q6_25.down
  · exact q6_26.down
  · exact q6_27.down
  · exact q6_28.down
  · exact q6_29.down
  · exact q6_30.down
  · exact q6_31.down
  · exact q6_32.down
  · exact q6_33.down
  · exact q6_34.down
  · exact q6_35.down
  · exact q6_36.down
  · exact q6_37.down
  · exact q6_38.down
  · exact q6_39.down
  · exact q6_40.down
  · exact q6_41.down
  · exact q6_42.down
  · exact q6_43.down
  · exact q6_44.down
  · exact q6_45.down
  · exact q6_46.down
  · exact q6_47.down
  · exact q6_48.down
  · exact q6_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_0 : PLift (good 7 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_1 : PLift (good 7 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_2 : PLift (good 7 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_3 : PLift (good 7 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_4 : PLift (good 7 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_5 : PLift (good 7 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_6 : PLift (good 7 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_7 : PLift (good 7 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_8 : PLift (good 7 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_9 : PLift (good 7 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_10 : PLift (good 7 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_11 : PLift (good 7 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_12 : PLift (good 7 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_13 : PLift (good 7 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_14 : PLift (good 7 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_15 : PLift (good 7 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_16 : PLift (good 7 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_17 : PLift (good 7 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_18 : PLift (good 7 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_19 : PLift (good 7 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_20 : PLift (good 7 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_21 : PLift (good 7 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_22 : PLift (good 7 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_23 : PLift (good 7 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_24 : PLift (good 7 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_25 : PLift (good 7 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_26 : PLift (good 7 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_27 : PLift (good 7 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_28 : PLift (good 7 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_29 : PLift (good 7 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_30 : PLift (good 7 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_31 : PLift (good 7 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_32 : PLift (good 7 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_33 : PLift (good 7 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_34 : PLift (good 7 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_35 : PLift (good 7 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_36 : PLift (good 7 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_37 : PLift (good 7 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_38 : PLift (good 7 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_39 : PLift (good 7 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_40 : PLift (good 7 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_41 : PLift (good 7 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_42 : PLift (good 7 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_43 : PLift (good 7 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_44 : PLift (good 7 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_45 : PLift (good 7 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_46 : PLift (good 7 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_47 : PLift (good 7 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_48 : PLift (good 7 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q7_49 : PLift (good 7 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row7 (i : ℕ) (hi : i < 50) : good 7 i = true := by
  interval_cases i
  · exact q7_0.down
  · exact q7_1.down
  · exact q7_2.down
  · exact q7_3.down
  · exact q7_4.down
  · exact q7_5.down
  · exact q7_6.down
  · exact q7_7.down
  · exact q7_8.down
  · exact q7_9.down
  · exact q7_10.down
  · exact q7_11.down
  · exact q7_12.down
  · exact q7_13.down
  · exact q7_14.down
  · exact q7_15.down
  · exact q7_16.down
  · exact q7_17.down
  · exact q7_18.down
  · exact q7_19.down
  · exact q7_20.down
  · exact q7_21.down
  · exact q7_22.down
  · exact q7_23.down
  · exact q7_24.down
  · exact q7_25.down
  · exact q7_26.down
  · exact q7_27.down
  · exact q7_28.down
  · exact q7_29.down
  · exact q7_30.down
  · exact q7_31.down
  · exact q7_32.down
  · exact q7_33.down
  · exact q7_34.down
  · exact q7_35.down
  · exact q7_36.down
  · exact q7_37.down
  · exact q7_38.down
  · exact q7_39.down
  · exact q7_40.down
  · exact q7_41.down
  · exact q7_42.down
  · exact q7_43.down
  · exact q7_44.down
  · exact q7_45.down
  · exact q7_46.down
  · exact q7_47.down
  · exact q7_48.down
  · exact q7_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_0 : PLift (good 8 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_1 : PLift (good 8 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_2 : PLift (good 8 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_3 : PLift (good 8 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_4 : PLift (good 8 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_5 : PLift (good 8 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_6 : PLift (good 8 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_7 : PLift (good 8 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_8 : PLift (good 8 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_9 : PLift (good 8 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_10 : PLift (good 8 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_11 : PLift (good 8 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_12 : PLift (good 8 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_13 : PLift (good 8 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_14 : PLift (good 8 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_15 : PLift (good 8 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_16 : PLift (good 8 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_17 : PLift (good 8 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_18 : PLift (good 8 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_19 : PLift (good 8 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_20 : PLift (good 8 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_21 : PLift (good 8 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_22 : PLift (good 8 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_23 : PLift (good 8 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_24 : PLift (good 8 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_25 : PLift (good 8 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_26 : PLift (good 8 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_27 : PLift (good 8 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_28 : PLift (good 8 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_29 : PLift (good 8 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_30 : PLift (good 8 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_31 : PLift (good 8 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_32 : PLift (good 8 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_33 : PLift (good 8 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_34 : PLift (good 8 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_35 : PLift (good 8 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_36 : PLift (good 8 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_37 : PLift (good 8 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_38 : PLift (good 8 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_39 : PLift (good 8 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_40 : PLift (good 8 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_41 : PLift (good 8 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_42 : PLift (good 8 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_43 : PLift (good 8 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_44 : PLift (good 8 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_45 : PLift (good 8 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_46 : PLift (good 8 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_47 : PLift (good 8 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_48 : PLift (good 8 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q8_49 : PLift (good 8 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row8 (i : ℕ) (hi : i < 50) : good 8 i = true := by
  interval_cases i
  · exact q8_0.down
  · exact q8_1.down
  · exact q8_2.down
  · exact q8_3.down
  · exact q8_4.down
  · exact q8_5.down
  · exact q8_6.down
  · exact q8_7.down
  · exact q8_8.down
  · exact q8_9.down
  · exact q8_10.down
  · exact q8_11.down
  · exact q8_12.down
  · exact q8_13.down
  · exact q8_14.down
  · exact q8_15.down
  · exact q8_16.down
  · exact q8_17.down
  · exact q8_18.down
  · exact q8_19.down
  · exact q8_20.down
  · exact q8_21.down
  · exact q8_22.down
  · exact q8_23.down
  · exact q8_24.down
  · exact q8_25.down
  · exact q8_26.down
  · exact q8_27.down
  · exact q8_28.down
  · exact q8_29.down
  · exact q8_30.down
  · exact q8_31.down
  · exact q8_32.down
  · exact q8_33.down
  · exact q8_34.down
  · exact q8_35.down
  · exact q8_36.down
  · exact q8_37.down
  · exact q8_38.down
  · exact q8_39.down
  · exact q8_40.down
  · exact q8_41.down
  · exact q8_42.down
  · exact q8_43.down
  · exact q8_44.down
  · exact q8_45.down
  · exact q8_46.down
  · exact q8_47.down
  · exact q8_48.down
  · exact q8_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_0 : PLift (good 9 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_1 : PLift (good 9 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_2 : PLift (good 9 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_3 : PLift (good 9 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_4 : PLift (good 9 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_5 : PLift (good 9 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_6 : PLift (good 9 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_7 : PLift (good 9 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_8 : PLift (good 9 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_9 : PLift (good 9 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_10 : PLift (good 9 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_11 : PLift (good 9 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_12 : PLift (good 9 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_13 : PLift (good 9 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_14 : PLift (good 9 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_15 : PLift (good 9 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_16 : PLift (good 9 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_17 : PLift (good 9 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_18 : PLift (good 9 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_19 : PLift (good 9 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_20 : PLift (good 9 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_21 : PLift (good 9 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_22 : PLift (good 9 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_23 : PLift (good 9 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_24 : PLift (good 9 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_25 : PLift (good 9 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_26 : PLift (good 9 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_27 : PLift (good 9 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_28 : PLift (good 9 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_29 : PLift (good 9 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_30 : PLift (good 9 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_31 : PLift (good 9 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_32 : PLift (good 9 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_33 : PLift (good 9 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_34 : PLift (good 9 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_35 : PLift (good 9 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_36 : PLift (good 9 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_37 : PLift (good 9 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_38 : PLift (good 9 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_39 : PLift (good 9 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_40 : PLift (good 9 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_41 : PLift (good 9 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_42 : PLift (good 9 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_43 : PLift (good 9 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_44 : PLift (good 9 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_45 : PLift (good 9 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_46 : PLift (good 9 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_47 : PLift (good 9 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_48 : PLift (good 9 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q9_49 : PLift (good 9 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row9 (i : ℕ) (hi : i < 50) : good 9 i = true := by
  interval_cases i
  · exact q9_0.down
  · exact q9_1.down
  · exact q9_2.down
  · exact q9_3.down
  · exact q9_4.down
  · exact q9_5.down
  · exact q9_6.down
  · exact q9_7.down
  · exact q9_8.down
  · exact q9_9.down
  · exact q9_10.down
  · exact q9_11.down
  · exact q9_12.down
  · exact q9_13.down
  · exact q9_14.down
  · exact q9_15.down
  · exact q9_16.down
  · exact q9_17.down
  · exact q9_18.down
  · exact q9_19.down
  · exact q9_20.down
  · exact q9_21.down
  · exact q9_22.down
  · exact q9_23.down
  · exact q9_24.down
  · exact q9_25.down
  · exact q9_26.down
  · exact q9_27.down
  · exact q9_28.down
  · exact q9_29.down
  · exact q9_30.down
  · exact q9_31.down
  · exact q9_32.down
  · exact q9_33.down
  · exact q9_34.down
  · exact q9_35.down
  · exact q9_36.down
  · exact q9_37.down
  · exact q9_38.down
  · exact q9_39.down
  · exact q9_40.down
  · exact q9_41.down
  · exact q9_42.down
  · exact q9_43.down
  · exact q9_44.down
  · exact q9_45.down
  · exact q9_46.down
  · exact q9_47.down
  · exact q9_48.down
  · exact q9_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_0 : PLift (good 10 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_1 : PLift (good 10 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_2 : PLift (good 10 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_3 : PLift (good 10 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_4 : PLift (good 10 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_5 : PLift (good 10 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_6 : PLift (good 10 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_7 : PLift (good 10 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_8 : PLift (good 10 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_9 : PLift (good 10 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_10 : PLift (good 10 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_11 : PLift (good 10 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_12 : PLift (good 10 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_13 : PLift (good 10 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_14 : PLift (good 10 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_15 : PLift (good 10 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_16 : PLift (good 10 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_17 : PLift (good 10 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_18 : PLift (good 10 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_19 : PLift (good 10 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_20 : PLift (good 10 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_21 : PLift (good 10 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_22 : PLift (good 10 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_23 : PLift (good 10 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_24 : PLift (good 10 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_25 : PLift (good 10 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_26 : PLift (good 10 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_27 : PLift (good 10 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_28 : PLift (good 10 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_29 : PLift (good 10 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_30 : PLift (good 10 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_31 : PLift (good 10 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_32 : PLift (good 10 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_33 : PLift (good 10 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_34 : PLift (good 10 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_35 : PLift (good 10 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_36 : PLift (good 10 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_37 : PLift (good 10 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_38 : PLift (good 10 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_39 : PLift (good 10 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_40 : PLift (good 10 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_41 : PLift (good 10 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_42 : PLift (good 10 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_43 : PLift (good 10 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_44 : PLift (good 10 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_45 : PLift (good 10 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_46 : PLift (good 10 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_47 : PLift (good 10 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_48 : PLift (good 10 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q10_49 : PLift (good 10 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row10 (i : ℕ) (hi : i < 50) : good 10 i = true := by
  interval_cases i
  · exact q10_0.down
  · exact q10_1.down
  · exact q10_2.down
  · exact q10_3.down
  · exact q10_4.down
  · exact q10_5.down
  · exact q10_6.down
  · exact q10_7.down
  · exact q10_8.down
  · exact q10_9.down
  · exact q10_10.down
  · exact q10_11.down
  · exact q10_12.down
  · exact q10_13.down
  · exact q10_14.down
  · exact q10_15.down
  · exact q10_16.down
  · exact q10_17.down
  · exact q10_18.down
  · exact q10_19.down
  · exact q10_20.down
  · exact q10_21.down
  · exact q10_22.down
  · exact q10_23.down
  · exact q10_24.down
  · exact q10_25.down
  · exact q10_26.down
  · exact q10_27.down
  · exact q10_28.down
  · exact q10_29.down
  · exact q10_30.down
  · exact q10_31.down
  · exact q10_32.down
  · exact q10_33.down
  · exact q10_34.down
  · exact q10_35.down
  · exact q10_36.down
  · exact q10_37.down
  · exact q10_38.down
  · exact q10_39.down
  · exact q10_40.down
  · exact q10_41.down
  · exact q10_42.down
  · exact q10_43.down
  · exact q10_44.down
  · exact q10_45.down
  · exact q10_46.down
  · exact q10_47.down
  · exact q10_48.down
  · exact q10_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_0 : PLift (good 11 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_1 : PLift (good 11 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_2 : PLift (good 11 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_3 : PLift (good 11 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_4 : PLift (good 11 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_5 : PLift (good 11 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_6 : PLift (good 11 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_7 : PLift (good 11 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_8 : PLift (good 11 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_9 : PLift (good 11 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_10 : PLift (good 11 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_11 : PLift (good 11 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_12 : PLift (good 11 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_13 : PLift (good 11 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_14 : PLift (good 11 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_15 : PLift (good 11 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_16 : PLift (good 11 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_17 : PLift (good 11 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_18 : PLift (good 11 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_19 : PLift (good 11 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_20 : PLift (good 11 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_21 : PLift (good 11 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_22 : PLift (good 11 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_23 : PLift (good 11 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_24 : PLift (good 11 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_25 : PLift (good 11 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_26 : PLift (good 11 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_27 : PLift (good 11 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_28 : PLift (good 11 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_29 : PLift (good 11 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_30 : PLift (good 11 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_31 : PLift (good 11 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_32 : PLift (good 11 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_33 : PLift (good 11 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_34 : PLift (good 11 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_35 : PLift (good 11 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_36 : PLift (good 11 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_37 : PLift (good 11 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_38 : PLift (good 11 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_39 : PLift (good 11 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_40 : PLift (good 11 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_41 : PLift (good 11 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_42 : PLift (good 11 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_43 : PLift (good 11 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_44 : PLift (good 11 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_45 : PLift (good 11 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_46 : PLift (good 11 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_47 : PLift (good 11 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_48 : PLift (good 11 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q11_49 : PLift (good 11 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row11 (i : ℕ) (hi : i < 50) : good 11 i = true := by
  interval_cases i
  · exact q11_0.down
  · exact q11_1.down
  · exact q11_2.down
  · exact q11_3.down
  · exact q11_4.down
  · exact q11_5.down
  · exact q11_6.down
  · exact q11_7.down
  · exact q11_8.down
  · exact q11_9.down
  · exact q11_10.down
  · exact q11_11.down
  · exact q11_12.down
  · exact q11_13.down
  · exact q11_14.down
  · exact q11_15.down
  · exact q11_16.down
  · exact q11_17.down
  · exact q11_18.down
  · exact q11_19.down
  · exact q11_20.down
  · exact q11_21.down
  · exact q11_22.down
  · exact q11_23.down
  · exact q11_24.down
  · exact q11_25.down
  · exact q11_26.down
  · exact q11_27.down
  · exact q11_28.down
  · exact q11_29.down
  · exact q11_30.down
  · exact q11_31.down
  · exact q11_32.down
  · exact q11_33.down
  · exact q11_34.down
  · exact q11_35.down
  · exact q11_36.down
  · exact q11_37.down
  · exact q11_38.down
  · exact q11_39.down
  · exact q11_40.down
  · exact q11_41.down
  · exact q11_42.down
  · exact q11_43.down
  · exact q11_44.down
  · exact q11_45.down
  · exact q11_46.down
  · exact q11_47.down
  · exact q11_48.down
  · exact q11_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_0 : PLift (good 12 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_1 : PLift (good 12 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_2 : PLift (good 12 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_3 : PLift (good 12 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_4 : PLift (good 12 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_5 : PLift (good 12 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_6 : PLift (good 12 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_7 : PLift (good 12 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_8 : PLift (good 12 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_9 : PLift (good 12 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_10 : PLift (good 12 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_11 : PLift (good 12 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_12 : PLift (good 12 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_13 : PLift (good 12 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_14 : PLift (good 12 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_15 : PLift (good 12 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_16 : PLift (good 12 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_17 : PLift (good 12 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_18 : PLift (good 12 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_19 : PLift (good 12 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_20 : PLift (good 12 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_21 : PLift (good 12 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_22 : PLift (good 12 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_23 : PLift (good 12 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_24 : PLift (good 12 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_25 : PLift (good 12 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_26 : PLift (good 12 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_27 : PLift (good 12 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_28 : PLift (good 12 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_29 : PLift (good 12 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_30 : PLift (good 12 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_31 : PLift (good 12 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_32 : PLift (good 12 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_33 : PLift (good 12 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_34 : PLift (good 12 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_35 : PLift (good 12 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_36 : PLift (good 12 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_37 : PLift (good 12 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_38 : PLift (good 12 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_39 : PLift (good 12 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_40 : PLift (good 12 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_41 : PLift (good 12 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_42 : PLift (good 12 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_43 : PLift (good 12 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_44 : PLift (good 12 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_45 : PLift (good 12 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_46 : PLift (good 12 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_47 : PLift (good 12 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_48 : PLift (good 12 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q12_49 : PLift (good 12 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row12 (i : ℕ) (hi : i < 50) : good 12 i = true := by
  interval_cases i
  · exact q12_0.down
  · exact q12_1.down
  · exact q12_2.down
  · exact q12_3.down
  · exact q12_4.down
  · exact q12_5.down
  · exact q12_6.down
  · exact q12_7.down
  · exact q12_8.down
  · exact q12_9.down
  · exact q12_10.down
  · exact q12_11.down
  · exact q12_12.down
  · exact q12_13.down
  · exact q12_14.down
  · exact q12_15.down
  · exact q12_16.down
  · exact q12_17.down
  · exact q12_18.down
  · exact q12_19.down
  · exact q12_20.down
  · exact q12_21.down
  · exact q12_22.down
  · exact q12_23.down
  · exact q12_24.down
  · exact q12_25.down
  · exact q12_26.down
  · exact q12_27.down
  · exact q12_28.down
  · exact q12_29.down
  · exact q12_30.down
  · exact q12_31.down
  · exact q12_32.down
  · exact q12_33.down
  · exact q12_34.down
  · exact q12_35.down
  · exact q12_36.down
  · exact q12_37.down
  · exact q12_38.down
  · exact q12_39.down
  · exact q12_40.down
  · exact q12_41.down
  · exact q12_42.down
  · exact q12_43.down
  · exact q12_44.down
  · exact q12_45.down
  · exact q12_46.down
  · exact q12_47.down
  · exact q12_48.down
  · exact q12_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_0 : PLift (good 13 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_1 : PLift (good 13 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_2 : PLift (good 13 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_3 : PLift (good 13 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_4 : PLift (good 13 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_5 : PLift (good 13 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_6 : PLift (good 13 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_7 : PLift (good 13 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_8 : PLift (good 13 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_9 : PLift (good 13 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_10 : PLift (good 13 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_11 : PLift (good 13 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_12 : PLift (good 13 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_13 : PLift (good 13 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_14 : PLift (good 13 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_15 : PLift (good 13 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_16 : PLift (good 13 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_17 : PLift (good 13 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_18 : PLift (good 13 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_19 : PLift (good 13 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_20 : PLift (good 13 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_21 : PLift (good 13 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_22 : PLift (good 13 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_23 : PLift (good 13 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_24 : PLift (good 13 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_25 : PLift (good 13 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_26 : PLift (good 13 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_27 : PLift (good 13 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_28 : PLift (good 13 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_29 : PLift (good 13 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_30 : PLift (good 13 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_31 : PLift (good 13 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_32 : PLift (good 13 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_33 : PLift (good 13 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_34 : PLift (good 13 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_35 : PLift (good 13 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_36 : PLift (good 13 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_37 : PLift (good 13 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_38 : PLift (good 13 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_39 : PLift (good 13 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_40 : PLift (good 13 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_41 : PLift (good 13 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_42 : PLift (good 13 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_43 : PLift (good 13 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_44 : PLift (good 13 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_45 : PLift (good 13 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_46 : PLift (good 13 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_47 : PLift (good 13 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_48 : PLift (good 13 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q13_49 : PLift (good 13 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row13 (i : ℕ) (hi : i < 50) : good 13 i = true := by
  interval_cases i
  · exact q13_0.down
  · exact q13_1.down
  · exact q13_2.down
  · exact q13_3.down
  · exact q13_4.down
  · exact q13_5.down
  · exact q13_6.down
  · exact q13_7.down
  · exact q13_8.down
  · exact q13_9.down
  · exact q13_10.down
  · exact q13_11.down
  · exact q13_12.down
  · exact q13_13.down
  · exact q13_14.down
  · exact q13_15.down
  · exact q13_16.down
  · exact q13_17.down
  · exact q13_18.down
  · exact q13_19.down
  · exact q13_20.down
  · exact q13_21.down
  · exact q13_22.down
  · exact q13_23.down
  · exact q13_24.down
  · exact q13_25.down
  · exact q13_26.down
  · exact q13_27.down
  · exact q13_28.down
  · exact q13_29.down
  · exact q13_30.down
  · exact q13_31.down
  · exact q13_32.down
  · exact q13_33.down
  · exact q13_34.down
  · exact q13_35.down
  · exact q13_36.down
  · exact q13_37.down
  · exact q13_38.down
  · exact q13_39.down
  · exact q13_40.down
  · exact q13_41.down
  · exact q13_42.down
  · exact q13_43.down
  · exact q13_44.down
  · exact q13_45.down
  · exact q13_46.down
  · exact q13_47.down
  · exact q13_48.down
  · exact q13_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_0 : PLift (good 14 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_1 : PLift (good 14 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_2 : PLift (good 14 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_3 : PLift (good 14 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_4 : PLift (good 14 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_5 : PLift (good 14 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_6 : PLift (good 14 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_7 : PLift (good 14 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_8 : PLift (good 14 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_9 : PLift (good 14 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_10 : PLift (good 14 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_11 : PLift (good 14 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_12 : PLift (good 14 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_13 : PLift (good 14 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_14 : PLift (good 14 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_15 : PLift (good 14 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_16 : PLift (good 14 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_17 : PLift (good 14 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_18 : PLift (good 14 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_19 : PLift (good 14 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_20 : PLift (good 14 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_21 : PLift (good 14 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_22 : PLift (good 14 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_23 : PLift (good 14 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_24 : PLift (good 14 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_25 : PLift (good 14 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_26 : PLift (good 14 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_27 : PLift (good 14 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_28 : PLift (good 14 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_29 : PLift (good 14 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_30 : PLift (good 14 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_31 : PLift (good 14 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_32 : PLift (good 14 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_33 : PLift (good 14 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_34 : PLift (good 14 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_35 : PLift (good 14 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_36 : PLift (good 14 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_37 : PLift (good 14 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_38 : PLift (good 14 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_39 : PLift (good 14 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_40 : PLift (good 14 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_41 : PLift (good 14 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_42 : PLift (good 14 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_43 : PLift (good 14 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_44 : PLift (good 14 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_45 : PLift (good 14 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_46 : PLift (good 14 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_47 : PLift (good 14 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_48 : PLift (good 14 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q14_49 : PLift (good 14 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row14 (i : ℕ) (hi : i < 50) : good 14 i = true := by
  interval_cases i
  · exact q14_0.down
  · exact q14_1.down
  · exact q14_2.down
  · exact q14_3.down
  · exact q14_4.down
  · exact q14_5.down
  · exact q14_6.down
  · exact q14_7.down
  · exact q14_8.down
  · exact q14_9.down
  · exact q14_10.down
  · exact q14_11.down
  · exact q14_12.down
  · exact q14_13.down
  · exact q14_14.down
  · exact q14_15.down
  · exact q14_16.down
  · exact q14_17.down
  · exact q14_18.down
  · exact q14_19.down
  · exact q14_20.down
  · exact q14_21.down
  · exact q14_22.down
  · exact q14_23.down
  · exact q14_24.down
  · exact q14_25.down
  · exact q14_26.down
  · exact q14_27.down
  · exact q14_28.down
  · exact q14_29.down
  · exact q14_30.down
  · exact q14_31.down
  · exact q14_32.down
  · exact q14_33.down
  · exact q14_34.down
  · exact q14_35.down
  · exact q14_36.down
  · exact q14_37.down
  · exact q14_38.down
  · exact q14_39.down
  · exact q14_40.down
  · exact q14_41.down
  · exact q14_42.down
  · exact q14_43.down
  · exact q14_44.down
  · exact q14_45.down
  · exact q14_46.down
  · exact q14_47.down
  · exact q14_48.down
  · exact q14_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_0 : PLift (good 15 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_1 : PLift (good 15 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_2 : PLift (good 15 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_3 : PLift (good 15 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_4 : PLift (good 15 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_5 : PLift (good 15 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_6 : PLift (good 15 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_7 : PLift (good 15 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_8 : PLift (good 15 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_9 : PLift (good 15 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_10 : PLift (good 15 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_11 : PLift (good 15 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_12 : PLift (good 15 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_13 : PLift (good 15 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_14 : PLift (good 15 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_15 : PLift (good 15 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_16 : PLift (good 15 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_17 : PLift (good 15 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_18 : PLift (good 15 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_19 : PLift (good 15 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_20 : PLift (good 15 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_21 : PLift (good 15 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_22 : PLift (good 15 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_23 : PLift (good 15 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_24 : PLift (good 15 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_25 : PLift (good 15 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_26 : PLift (good 15 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_27 : PLift (good 15 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_28 : PLift (good 15 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_29 : PLift (good 15 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_30 : PLift (good 15 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_31 : PLift (good 15 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_32 : PLift (good 15 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_33 : PLift (good 15 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_34 : PLift (good 15 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_35 : PLift (good 15 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_36 : PLift (good 15 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_37 : PLift (good 15 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_38 : PLift (good 15 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_39 : PLift (good 15 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_40 : PLift (good 15 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_41 : PLift (good 15 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_42 : PLift (good 15 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_43 : PLift (good 15 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_44 : PLift (good 15 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_45 : PLift (good 15 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_46 : PLift (good 15 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_47 : PLift (good 15 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_48 : PLift (good 15 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q15_49 : PLift (good 15 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row15 (i : ℕ) (hi : i < 50) : good 15 i = true := by
  interval_cases i
  · exact q15_0.down
  · exact q15_1.down
  · exact q15_2.down
  · exact q15_3.down
  · exact q15_4.down
  · exact q15_5.down
  · exact q15_6.down
  · exact q15_7.down
  · exact q15_8.down
  · exact q15_9.down
  · exact q15_10.down
  · exact q15_11.down
  · exact q15_12.down
  · exact q15_13.down
  · exact q15_14.down
  · exact q15_15.down
  · exact q15_16.down
  · exact q15_17.down
  · exact q15_18.down
  · exact q15_19.down
  · exact q15_20.down
  · exact q15_21.down
  · exact q15_22.down
  · exact q15_23.down
  · exact q15_24.down
  · exact q15_25.down
  · exact q15_26.down
  · exact q15_27.down
  · exact q15_28.down
  · exact q15_29.down
  · exact q15_30.down
  · exact q15_31.down
  · exact q15_32.down
  · exact q15_33.down
  · exact q15_34.down
  · exact q15_35.down
  · exact q15_36.down
  · exact q15_37.down
  · exact q15_38.down
  · exact q15_39.down
  · exact q15_40.down
  · exact q15_41.down
  · exact q15_42.down
  · exact q15_43.down
  · exact q15_44.down
  · exact q15_45.down
  · exact q15_46.down
  · exact q15_47.down
  · exact q15_48.down
  · exact q15_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_0 : PLift (good 16 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_1 : PLift (good 16 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_2 : PLift (good 16 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_3 : PLift (good 16 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_4 : PLift (good 16 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_5 : PLift (good 16 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_6 : PLift (good 16 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_7 : PLift (good 16 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_8 : PLift (good 16 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_9 : PLift (good 16 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_10 : PLift (good 16 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_11 : PLift (good 16 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_12 : PLift (good 16 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_13 : PLift (good 16 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_14 : PLift (good 16 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_15 : PLift (good 16 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_16 : PLift (good 16 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_17 : PLift (good 16 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_18 : PLift (good 16 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_19 : PLift (good 16 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_20 : PLift (good 16 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_21 : PLift (good 16 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_22 : PLift (good 16 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_23 : PLift (good 16 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_24 : PLift (good 16 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_25 : PLift (good 16 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_26 : PLift (good 16 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_27 : PLift (good 16 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_28 : PLift (good 16 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_29 : PLift (good 16 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_30 : PLift (good 16 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_31 : PLift (good 16 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_32 : PLift (good 16 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_33 : PLift (good 16 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_34 : PLift (good 16 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_35 : PLift (good 16 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_36 : PLift (good 16 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_37 : PLift (good 16 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_38 : PLift (good 16 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_39 : PLift (good 16 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_40 : PLift (good 16 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_41 : PLift (good 16 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_42 : PLift (good 16 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_43 : PLift (good 16 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_44 : PLift (good 16 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_45 : PLift (good 16 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_46 : PLift (good 16 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_47 : PLift (good 16 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_48 : PLift (good 16 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q16_49 : PLift (good 16 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row16 (i : ℕ) (hi : i < 50) : good 16 i = true := by
  interval_cases i
  · exact q16_0.down
  · exact q16_1.down
  · exact q16_2.down
  · exact q16_3.down
  · exact q16_4.down
  · exact q16_5.down
  · exact q16_6.down
  · exact q16_7.down
  · exact q16_8.down
  · exact q16_9.down
  · exact q16_10.down
  · exact q16_11.down
  · exact q16_12.down
  · exact q16_13.down
  · exact q16_14.down
  · exact q16_15.down
  · exact q16_16.down
  · exact q16_17.down
  · exact q16_18.down
  · exact q16_19.down
  · exact q16_20.down
  · exact q16_21.down
  · exact q16_22.down
  · exact q16_23.down
  · exact q16_24.down
  · exact q16_25.down
  · exact q16_26.down
  · exact q16_27.down
  · exact q16_28.down
  · exact q16_29.down
  · exact q16_30.down
  · exact q16_31.down
  · exact q16_32.down
  · exact q16_33.down
  · exact q16_34.down
  · exact q16_35.down
  · exact q16_36.down
  · exact q16_37.down
  · exact q16_38.down
  · exact q16_39.down
  · exact q16_40.down
  · exact q16_41.down
  · exact q16_42.down
  · exact q16_43.down
  · exact q16_44.down
  · exact q16_45.down
  · exact q16_46.down
  · exact q16_47.down
  · exact q16_48.down
  · exact q16_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_0 : PLift (good 17 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_1 : PLift (good 17 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_2 : PLift (good 17 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_3 : PLift (good 17 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_4 : PLift (good 17 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_5 : PLift (good 17 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_6 : PLift (good 17 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_7 : PLift (good 17 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_8 : PLift (good 17 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_9 : PLift (good 17 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_10 : PLift (good 17 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_11 : PLift (good 17 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_12 : PLift (good 17 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_13 : PLift (good 17 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_14 : PLift (good 17 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_15 : PLift (good 17 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_16 : PLift (good 17 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_17 : PLift (good 17 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_18 : PLift (good 17 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_19 : PLift (good 17 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_20 : PLift (good 17 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_21 : PLift (good 17 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_22 : PLift (good 17 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_23 : PLift (good 17 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_24 : PLift (good 17 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_25 : PLift (good 17 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_26 : PLift (good 17 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_27 : PLift (good 17 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_28 : PLift (good 17 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_29 : PLift (good 17 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_30 : PLift (good 17 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_31 : PLift (good 17 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_32 : PLift (good 17 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_33 : PLift (good 17 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_34 : PLift (good 17 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_35 : PLift (good 17 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_36 : PLift (good 17 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_37 : PLift (good 17 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_38 : PLift (good 17 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_39 : PLift (good 17 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_40 : PLift (good 17 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_41 : PLift (good 17 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_42 : PLift (good 17 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_43 : PLift (good 17 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_44 : PLift (good 17 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_45 : PLift (good 17 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_46 : PLift (good 17 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_47 : PLift (good 17 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_48 : PLift (good 17 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q17_49 : PLift (good 17 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row17 (i : ℕ) (hi : i < 50) : good 17 i = true := by
  interval_cases i
  · exact q17_0.down
  · exact q17_1.down
  · exact q17_2.down
  · exact q17_3.down
  · exact q17_4.down
  · exact q17_5.down
  · exact q17_6.down
  · exact q17_7.down
  · exact q17_8.down
  · exact q17_9.down
  · exact q17_10.down
  · exact q17_11.down
  · exact q17_12.down
  · exact q17_13.down
  · exact q17_14.down
  · exact q17_15.down
  · exact q17_16.down
  · exact q17_17.down
  · exact q17_18.down
  · exact q17_19.down
  · exact q17_20.down
  · exact q17_21.down
  · exact q17_22.down
  · exact q17_23.down
  · exact q17_24.down
  · exact q17_25.down
  · exact q17_26.down
  · exact q17_27.down
  · exact q17_28.down
  · exact q17_29.down
  · exact q17_30.down
  · exact q17_31.down
  · exact q17_32.down
  · exact q17_33.down
  · exact q17_34.down
  · exact q17_35.down
  · exact q17_36.down
  · exact q17_37.down
  · exact q17_38.down
  · exact q17_39.down
  · exact q17_40.down
  · exact q17_41.down
  · exact q17_42.down
  · exact q17_43.down
  · exact q17_44.down
  · exact q17_45.down
  · exact q17_46.down
  · exact q17_47.down
  · exact q17_48.down
  · exact q17_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_0 : PLift (good 18 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_1 : PLift (good 18 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_2 : PLift (good 18 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_3 : PLift (good 18 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_4 : PLift (good 18 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_5 : PLift (good 18 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_6 : PLift (good 18 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_7 : PLift (good 18 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_8 : PLift (good 18 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_9 : PLift (good 18 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_10 : PLift (good 18 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_11 : PLift (good 18 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_12 : PLift (good 18 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_13 : PLift (good 18 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_14 : PLift (good 18 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_15 : PLift (good 18 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_16 : PLift (good 18 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_17 : PLift (good 18 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_18 : PLift (good 18 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_19 : PLift (good 18 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_20 : PLift (good 18 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_21 : PLift (good 18 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_22 : PLift (good 18 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_23 : PLift (good 18 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_24 : PLift (good 18 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_25 : PLift (good 18 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_26 : PLift (good 18 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_27 : PLift (good 18 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_28 : PLift (good 18 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_29 : PLift (good 18 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_30 : PLift (good 18 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_31 : PLift (good 18 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_32 : PLift (good 18 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_33 : PLift (good 18 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_34 : PLift (good 18 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_35 : PLift (good 18 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_36 : PLift (good 18 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_37 : PLift (good 18 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_38 : PLift (good 18 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_39 : PLift (good 18 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_40 : PLift (good 18 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_41 : PLift (good 18 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_42 : PLift (good 18 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_43 : PLift (good 18 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_44 : PLift (good 18 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_45 : PLift (good 18 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_46 : PLift (good 18 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_47 : PLift (good 18 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_48 : PLift (good 18 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q18_49 : PLift (good 18 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row18 (i : ℕ) (hi : i < 50) : good 18 i = true := by
  interval_cases i
  · exact q18_0.down
  · exact q18_1.down
  · exact q18_2.down
  · exact q18_3.down
  · exact q18_4.down
  · exact q18_5.down
  · exact q18_6.down
  · exact q18_7.down
  · exact q18_8.down
  · exact q18_9.down
  · exact q18_10.down
  · exact q18_11.down
  · exact q18_12.down
  · exact q18_13.down
  · exact q18_14.down
  · exact q18_15.down
  · exact q18_16.down
  · exact q18_17.down
  · exact q18_18.down
  · exact q18_19.down
  · exact q18_20.down
  · exact q18_21.down
  · exact q18_22.down
  · exact q18_23.down
  · exact q18_24.down
  · exact q18_25.down
  · exact q18_26.down
  · exact q18_27.down
  · exact q18_28.down
  · exact q18_29.down
  · exact q18_30.down
  · exact q18_31.down
  · exact q18_32.down
  · exact q18_33.down
  · exact q18_34.down
  · exact q18_35.down
  · exact q18_36.down
  · exact q18_37.down
  · exact q18_38.down
  · exact q18_39.down
  · exact q18_40.down
  · exact q18_41.down
  · exact q18_42.down
  · exact q18_43.down
  · exact q18_44.down
  · exact q18_45.down
  · exact q18_46.down
  · exact q18_47.down
  · exact q18_48.down
  · exact q18_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_0 : PLift (good 19 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_1 : PLift (good 19 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_2 : PLift (good 19 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_3 : PLift (good 19 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_4 : PLift (good 19 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_5 : PLift (good 19 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_6 : PLift (good 19 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_7 : PLift (good 19 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_8 : PLift (good 19 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_9 : PLift (good 19 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_10 : PLift (good 19 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_11 : PLift (good 19 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_12 : PLift (good 19 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_13 : PLift (good 19 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_14 : PLift (good 19 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_15 : PLift (good 19 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_16 : PLift (good 19 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_17 : PLift (good 19 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_18 : PLift (good 19 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_19 : PLift (good 19 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_20 : PLift (good 19 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_21 : PLift (good 19 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_22 : PLift (good 19 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_23 : PLift (good 19 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_24 : PLift (good 19 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_25 : PLift (good 19 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_26 : PLift (good 19 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_27 : PLift (good 19 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_28 : PLift (good 19 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_29 : PLift (good 19 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_30 : PLift (good 19 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_31 : PLift (good 19 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_32 : PLift (good 19 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_33 : PLift (good 19 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_34 : PLift (good 19 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_35 : PLift (good 19 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_36 : PLift (good 19 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_37 : PLift (good 19 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_38 : PLift (good 19 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_39 : PLift (good 19 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_40 : PLift (good 19 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_41 : PLift (good 19 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_42 : PLift (good 19 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_43 : PLift (good 19 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_44 : PLift (good 19 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_45 : PLift (good 19 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_46 : PLift (good 19 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_47 : PLift (good 19 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_48 : PLift (good 19 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q19_49 : PLift (good 19 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row19 (i : ℕ) (hi : i < 50) : good 19 i = true := by
  interval_cases i
  · exact q19_0.down
  · exact q19_1.down
  · exact q19_2.down
  · exact q19_3.down
  · exact q19_4.down
  · exact q19_5.down
  · exact q19_6.down
  · exact q19_7.down
  · exact q19_8.down
  · exact q19_9.down
  · exact q19_10.down
  · exact q19_11.down
  · exact q19_12.down
  · exact q19_13.down
  · exact q19_14.down
  · exact q19_15.down
  · exact q19_16.down
  · exact q19_17.down
  · exact q19_18.down
  · exact q19_19.down
  · exact q19_20.down
  · exact q19_21.down
  · exact q19_22.down
  · exact q19_23.down
  · exact q19_24.down
  · exact q19_25.down
  · exact q19_26.down
  · exact q19_27.down
  · exact q19_28.down
  · exact q19_29.down
  · exact q19_30.down
  · exact q19_31.down
  · exact q19_32.down
  · exact q19_33.down
  · exact q19_34.down
  · exact q19_35.down
  · exact q19_36.down
  · exact q19_37.down
  · exact q19_38.down
  · exact q19_39.down
  · exact q19_40.down
  · exact q19_41.down
  · exact q19_42.down
  · exact q19_43.down
  · exact q19_44.down
  · exact q19_45.down
  · exact q19_46.down
  · exact q19_47.down
  · exact q19_48.down
  · exact q19_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_0 : PLift (good 20 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_1 : PLift (good 20 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_2 : PLift (good 20 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_3 : PLift (good 20 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_4 : PLift (good 20 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_5 : PLift (good 20 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_6 : PLift (good 20 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_7 : PLift (good 20 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_8 : PLift (good 20 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_9 : PLift (good 20 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_10 : PLift (good 20 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_11 : PLift (good 20 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_12 : PLift (good 20 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_13 : PLift (good 20 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_14 : PLift (good 20 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_15 : PLift (good 20 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_16 : PLift (good 20 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_17 : PLift (good 20 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_18 : PLift (good 20 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_19 : PLift (good 20 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_20 : PLift (good 20 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_21 : PLift (good 20 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_22 : PLift (good 20 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_23 : PLift (good 20 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_24 : PLift (good 20 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_25 : PLift (good 20 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_26 : PLift (good 20 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_27 : PLift (good 20 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_28 : PLift (good 20 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_29 : PLift (good 20 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_30 : PLift (good 20 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_31 : PLift (good 20 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_32 : PLift (good 20 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_33 : PLift (good 20 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_34 : PLift (good 20 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_35 : PLift (good 20 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_36 : PLift (good 20 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_37 : PLift (good 20 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_38 : PLift (good 20 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_39 : PLift (good 20 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_40 : PLift (good 20 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_41 : PLift (good 20 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_42 : PLift (good 20 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_43 : PLift (good 20 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_44 : PLift (good 20 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_45 : PLift (good 20 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_46 : PLift (good 20 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_47 : PLift (good 20 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_48 : PLift (good 20 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q20_49 : PLift (good 20 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row20 (i : ℕ) (hi : i < 50) : good 20 i = true := by
  interval_cases i
  · exact q20_0.down
  · exact q20_1.down
  · exact q20_2.down
  · exact q20_3.down
  · exact q20_4.down
  · exact q20_5.down
  · exact q20_6.down
  · exact q20_7.down
  · exact q20_8.down
  · exact q20_9.down
  · exact q20_10.down
  · exact q20_11.down
  · exact q20_12.down
  · exact q20_13.down
  · exact q20_14.down
  · exact q20_15.down
  · exact q20_16.down
  · exact q20_17.down
  · exact q20_18.down
  · exact q20_19.down
  · exact q20_20.down
  · exact q20_21.down
  · exact q20_22.down
  · exact q20_23.down
  · exact q20_24.down
  · exact q20_25.down
  · exact q20_26.down
  · exact q20_27.down
  · exact q20_28.down
  · exact q20_29.down
  · exact q20_30.down
  · exact q20_31.down
  · exact q20_32.down
  · exact q20_33.down
  · exact q20_34.down
  · exact q20_35.down
  · exact q20_36.down
  · exact q20_37.down
  · exact q20_38.down
  · exact q20_39.down
  · exact q20_40.down
  · exact q20_41.down
  · exact q20_42.down
  · exact q20_43.down
  · exact q20_44.down
  · exact q20_45.down
  · exact q20_46.down
  · exact q20_47.down
  · exact q20_48.down
  · exact q20_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_0 : PLift (good 21 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_1 : PLift (good 21 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_2 : PLift (good 21 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_3 : PLift (good 21 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_4 : PLift (good 21 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_5 : PLift (good 21 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_6 : PLift (good 21 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_7 : PLift (good 21 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_8 : PLift (good 21 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_9 : PLift (good 21 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_10 : PLift (good 21 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_11 : PLift (good 21 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_12 : PLift (good 21 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_13 : PLift (good 21 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_14 : PLift (good 21 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_15 : PLift (good 21 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_16 : PLift (good 21 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_17 : PLift (good 21 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_18 : PLift (good 21 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_19 : PLift (good 21 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_20 : PLift (good 21 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_21 : PLift (good 21 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_22 : PLift (good 21 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_23 : PLift (good 21 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_24 : PLift (good 21 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_25 : PLift (good 21 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_26 : PLift (good 21 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_27 : PLift (good 21 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_28 : PLift (good 21 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_29 : PLift (good 21 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_30 : PLift (good 21 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_31 : PLift (good 21 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_32 : PLift (good 21 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_33 : PLift (good 21 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_34 : PLift (good 21 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_35 : PLift (good 21 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_36 : PLift (good 21 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_37 : PLift (good 21 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_38 : PLift (good 21 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_39 : PLift (good 21 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_40 : PLift (good 21 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_41 : PLift (good 21 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_42 : PLift (good 21 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_43 : PLift (good 21 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_44 : PLift (good 21 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_45 : PLift (good 21 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_46 : PLift (good 21 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_47 : PLift (good 21 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_48 : PLift (good 21 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q21_49 : PLift (good 21 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row21 (i : ℕ) (hi : i < 50) : good 21 i = true := by
  interval_cases i
  · exact q21_0.down
  · exact q21_1.down
  · exact q21_2.down
  · exact q21_3.down
  · exact q21_4.down
  · exact q21_5.down
  · exact q21_6.down
  · exact q21_7.down
  · exact q21_8.down
  · exact q21_9.down
  · exact q21_10.down
  · exact q21_11.down
  · exact q21_12.down
  · exact q21_13.down
  · exact q21_14.down
  · exact q21_15.down
  · exact q21_16.down
  · exact q21_17.down
  · exact q21_18.down
  · exact q21_19.down
  · exact q21_20.down
  · exact q21_21.down
  · exact q21_22.down
  · exact q21_23.down
  · exact q21_24.down
  · exact q21_25.down
  · exact q21_26.down
  · exact q21_27.down
  · exact q21_28.down
  · exact q21_29.down
  · exact q21_30.down
  · exact q21_31.down
  · exact q21_32.down
  · exact q21_33.down
  · exact q21_34.down
  · exact q21_35.down
  · exact q21_36.down
  · exact q21_37.down
  · exact q21_38.down
  · exact q21_39.down
  · exact q21_40.down
  · exact q21_41.down
  · exact q21_42.down
  · exact q21_43.down
  · exact q21_44.down
  · exact q21_45.down
  · exact q21_46.down
  · exact q21_47.down
  · exact q21_48.down
  · exact q21_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_0 : PLift (good 22 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_1 : PLift (good 22 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_2 : PLift (good 22 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_3 : PLift (good 22 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_4 : PLift (good 22 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_5 : PLift (good 22 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_6 : PLift (good 22 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_7 : PLift (good 22 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_8 : PLift (good 22 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_9 : PLift (good 22 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_10 : PLift (good 22 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_11 : PLift (good 22 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_12 : PLift (good 22 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_13 : PLift (good 22 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_14 : PLift (good 22 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_15 : PLift (good 22 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_16 : PLift (good 22 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_17 : PLift (good 22 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_18 : PLift (good 22 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_19 : PLift (good 22 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_20 : PLift (good 22 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_21 : PLift (good 22 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_22 : PLift (good 22 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_23 : PLift (good 22 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_24 : PLift (good 22 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_25 : PLift (good 22 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_26 : PLift (good 22 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_27 : PLift (good 22 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_28 : PLift (good 22 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_29 : PLift (good 22 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_30 : PLift (good 22 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_31 : PLift (good 22 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_32 : PLift (good 22 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_33 : PLift (good 22 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_34 : PLift (good 22 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_35 : PLift (good 22 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_36 : PLift (good 22 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_37 : PLift (good 22 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_38 : PLift (good 22 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_39 : PLift (good 22 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_40 : PLift (good 22 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_41 : PLift (good 22 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_42 : PLift (good 22 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_43 : PLift (good 22 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_44 : PLift (good 22 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_45 : PLift (good 22 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_46 : PLift (good 22 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_47 : PLift (good 22 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_48 : PLift (good 22 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q22_49 : PLift (good 22 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row22 (i : ℕ) (hi : i < 50) : good 22 i = true := by
  interval_cases i
  · exact q22_0.down
  · exact q22_1.down
  · exact q22_2.down
  · exact q22_3.down
  · exact q22_4.down
  · exact q22_5.down
  · exact q22_6.down
  · exact q22_7.down
  · exact q22_8.down
  · exact q22_9.down
  · exact q22_10.down
  · exact q22_11.down
  · exact q22_12.down
  · exact q22_13.down
  · exact q22_14.down
  · exact q22_15.down
  · exact q22_16.down
  · exact q22_17.down
  · exact q22_18.down
  · exact q22_19.down
  · exact q22_20.down
  · exact q22_21.down
  · exact q22_22.down
  · exact q22_23.down
  · exact q22_24.down
  · exact q22_25.down
  · exact q22_26.down
  · exact q22_27.down
  · exact q22_28.down
  · exact q22_29.down
  · exact q22_30.down
  · exact q22_31.down
  · exact q22_32.down
  · exact q22_33.down
  · exact q22_34.down
  · exact q22_35.down
  · exact q22_36.down
  · exact q22_37.down
  · exact q22_38.down
  · exact q22_39.down
  · exact q22_40.down
  · exact q22_41.down
  · exact q22_42.down
  · exact q22_43.down
  · exact q22_44.down
  · exact q22_45.down
  · exact q22_46.down
  · exact q22_47.down
  · exact q22_48.down
  · exact q22_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_0 : PLift (good 23 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_1 : PLift (good 23 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_2 : PLift (good 23 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_3 : PLift (good 23 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_4 : PLift (good 23 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_5 : PLift (good 23 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_6 : PLift (good 23 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_7 : PLift (good 23 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_8 : PLift (good 23 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_9 : PLift (good 23 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_10 : PLift (good 23 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_11 : PLift (good 23 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_12 : PLift (good 23 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_13 : PLift (good 23 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_14 : PLift (good 23 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_15 : PLift (good 23 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_16 : PLift (good 23 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_17 : PLift (good 23 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_18 : PLift (good 23 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_19 : PLift (good 23 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_20 : PLift (good 23 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_21 : PLift (good 23 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_22 : PLift (good 23 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_23 : PLift (good 23 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_24 : PLift (good 23 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_25 : PLift (good 23 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_26 : PLift (good 23 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_27 : PLift (good 23 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_28 : PLift (good 23 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_29 : PLift (good 23 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_30 : PLift (good 23 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_31 : PLift (good 23 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_32 : PLift (good 23 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_33 : PLift (good 23 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_34 : PLift (good 23 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_35 : PLift (good 23 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_36 : PLift (good 23 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_37 : PLift (good 23 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_38 : PLift (good 23 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_39 : PLift (good 23 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_40 : PLift (good 23 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_41 : PLift (good 23 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_42 : PLift (good 23 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_43 : PLift (good 23 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_44 : PLift (good 23 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_45 : PLift (good 23 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_46 : PLift (good 23 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_47 : PLift (good 23 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_48 : PLift (good 23 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q23_49 : PLift (good 23 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row23 (i : ℕ) (hi : i < 50) : good 23 i = true := by
  interval_cases i
  · exact q23_0.down
  · exact q23_1.down
  · exact q23_2.down
  · exact q23_3.down
  · exact q23_4.down
  · exact q23_5.down
  · exact q23_6.down
  · exact q23_7.down
  · exact q23_8.down
  · exact q23_9.down
  · exact q23_10.down
  · exact q23_11.down
  · exact q23_12.down
  · exact q23_13.down
  · exact q23_14.down
  · exact q23_15.down
  · exact q23_16.down
  · exact q23_17.down
  · exact q23_18.down
  · exact q23_19.down
  · exact q23_20.down
  · exact q23_21.down
  · exact q23_22.down
  · exact q23_23.down
  · exact q23_24.down
  · exact q23_25.down
  · exact q23_26.down
  · exact q23_27.down
  · exact q23_28.down
  · exact q23_29.down
  · exact q23_30.down
  · exact q23_31.down
  · exact q23_32.down
  · exact q23_33.down
  · exact q23_34.down
  · exact q23_35.down
  · exact q23_36.down
  · exact q23_37.down
  · exact q23_38.down
  · exact q23_39.down
  · exact q23_40.down
  · exact q23_41.down
  · exact q23_42.down
  · exact q23_43.down
  · exact q23_44.down
  · exact q23_45.down
  · exact q23_46.down
  · exact q23_47.down
  · exact q23_48.down
  · exact q23_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_0 : PLift (good 24 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_1 : PLift (good 24 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_2 : PLift (good 24 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_3 : PLift (good 24 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_4 : PLift (good 24 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_5 : PLift (good 24 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_6 : PLift (good 24 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_7 : PLift (good 24 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_8 : PLift (good 24 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_9 : PLift (good 24 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_10 : PLift (good 24 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_11 : PLift (good 24 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_12 : PLift (good 24 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_13 : PLift (good 24 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_14 : PLift (good 24 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_15 : PLift (good 24 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_16 : PLift (good 24 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_17 : PLift (good 24 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_18 : PLift (good 24 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_19 : PLift (good 24 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_20 : PLift (good 24 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_21 : PLift (good 24 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_22 : PLift (good 24 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_23 : PLift (good 24 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_24 : PLift (good 24 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_25 : PLift (good 24 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_26 : PLift (good 24 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_27 : PLift (good 24 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_28 : PLift (good 24 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_29 : PLift (good 24 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_30 : PLift (good 24 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_31 : PLift (good 24 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_32 : PLift (good 24 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_33 : PLift (good 24 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_34 : PLift (good 24 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_35 : PLift (good 24 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_36 : PLift (good 24 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_37 : PLift (good 24 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_38 : PLift (good 24 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_39 : PLift (good 24 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_40 : PLift (good 24 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_41 : PLift (good 24 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_42 : PLift (good 24 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_43 : PLift (good 24 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_44 : PLift (good 24 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_45 : PLift (good 24 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_46 : PLift (good 24 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_47 : PLift (good 24 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_48 : PLift (good 24 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q24_49 : PLift (good 24 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row24 (i : ℕ) (hi : i < 50) : good 24 i = true := by
  interval_cases i
  · exact q24_0.down
  · exact q24_1.down
  · exact q24_2.down
  · exact q24_3.down
  · exact q24_4.down
  · exact q24_5.down
  · exact q24_6.down
  · exact q24_7.down
  · exact q24_8.down
  · exact q24_9.down
  · exact q24_10.down
  · exact q24_11.down
  · exact q24_12.down
  · exact q24_13.down
  · exact q24_14.down
  · exact q24_15.down
  · exact q24_16.down
  · exact q24_17.down
  · exact q24_18.down
  · exact q24_19.down
  · exact q24_20.down
  · exact q24_21.down
  · exact q24_22.down
  · exact q24_23.down
  · exact q24_24.down
  · exact q24_25.down
  · exact q24_26.down
  · exact q24_27.down
  · exact q24_28.down
  · exact q24_29.down
  · exact q24_30.down
  · exact q24_31.down
  · exact q24_32.down
  · exact q24_33.down
  · exact q24_34.down
  · exact q24_35.down
  · exact q24_36.down
  · exact q24_37.down
  · exact q24_38.down
  · exact q24_39.down
  · exact q24_40.down
  · exact q24_41.down
  · exact q24_42.down
  · exact q24_43.down
  · exact q24_44.down
  · exact q24_45.down
  · exact q24_46.down
  · exact q24_47.down
  · exact q24_48.down
  · exact q24_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_0 : PLift (good 25 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_1 : PLift (good 25 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_2 : PLift (good 25 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_3 : PLift (good 25 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_4 : PLift (good 25 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_5 : PLift (good 25 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_6 : PLift (good 25 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_7 : PLift (good 25 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_8 : PLift (good 25 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_9 : PLift (good 25 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_10 : PLift (good 25 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_11 : PLift (good 25 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_12 : PLift (good 25 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_13 : PLift (good 25 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_14 : PLift (good 25 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_15 : PLift (good 25 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_16 : PLift (good 25 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_17 : PLift (good 25 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_18 : PLift (good 25 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_19 : PLift (good 25 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_20 : PLift (good 25 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_21 : PLift (good 25 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_22 : PLift (good 25 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_23 : PLift (good 25 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_24 : PLift (good 25 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_25 : PLift (good 25 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_26 : PLift (good 25 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_27 : PLift (good 25 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_28 : PLift (good 25 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_29 : PLift (good 25 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_30 : PLift (good 25 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_31 : PLift (good 25 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_32 : PLift (good 25 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_33 : PLift (good 25 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_34 : PLift (good 25 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_35 : PLift (good 25 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_36 : PLift (good 25 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_37 : PLift (good 25 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_38 : PLift (good 25 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_39 : PLift (good 25 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_40 : PLift (good 25 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_41 : PLift (good 25 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_42 : PLift (good 25 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_43 : PLift (good 25 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_44 : PLift (good 25 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_45 : PLift (good 25 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_46 : PLift (good 25 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_47 : PLift (good 25 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_48 : PLift (good 25 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q25_49 : PLift (good 25 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row25 (i : ℕ) (hi : i < 50) : good 25 i = true := by
  interval_cases i
  · exact q25_0.down
  · exact q25_1.down
  · exact q25_2.down
  · exact q25_3.down
  · exact q25_4.down
  · exact q25_5.down
  · exact q25_6.down
  · exact q25_7.down
  · exact q25_8.down
  · exact q25_9.down
  · exact q25_10.down
  · exact q25_11.down
  · exact q25_12.down
  · exact q25_13.down
  · exact q25_14.down
  · exact q25_15.down
  · exact q25_16.down
  · exact q25_17.down
  · exact q25_18.down
  · exact q25_19.down
  · exact q25_20.down
  · exact q25_21.down
  · exact q25_22.down
  · exact q25_23.down
  · exact q25_24.down
  · exact q25_25.down
  · exact q25_26.down
  · exact q25_27.down
  · exact q25_28.down
  · exact q25_29.down
  · exact q25_30.down
  · exact q25_31.down
  · exact q25_32.down
  · exact q25_33.down
  · exact q25_34.down
  · exact q25_35.down
  · exact q25_36.down
  · exact q25_37.down
  · exact q25_38.down
  · exact q25_39.down
  · exact q25_40.down
  · exact q25_41.down
  · exact q25_42.down
  · exact q25_43.down
  · exact q25_44.down
  · exact q25_45.down
  · exact q25_46.down
  · exact q25_47.down
  · exact q25_48.down
  · exact q25_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_0 : PLift (good 26 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_1 : PLift (good 26 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_2 : PLift (good 26 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_3 : PLift (good 26 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_4 : PLift (good 26 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_5 : PLift (good 26 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_6 : PLift (good 26 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_7 : PLift (good 26 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_8 : PLift (good 26 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_9 : PLift (good 26 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_10 : PLift (good 26 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_11 : PLift (good 26 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_12 : PLift (good 26 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_13 : PLift (good 26 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_14 : PLift (good 26 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_15 : PLift (good 26 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_16 : PLift (good 26 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_17 : PLift (good 26 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_18 : PLift (good 26 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_19 : PLift (good 26 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_20 : PLift (good 26 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_21 : PLift (good 26 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_22 : PLift (good 26 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_23 : PLift (good 26 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_24 : PLift (good 26 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_25 : PLift (good 26 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_26 : PLift (good 26 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_27 : PLift (good 26 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_28 : PLift (good 26 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_29 : PLift (good 26 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_30 : PLift (good 26 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_31 : PLift (good 26 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_32 : PLift (good 26 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_33 : PLift (good 26 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_34 : PLift (good 26 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_35 : PLift (good 26 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_36 : PLift (good 26 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_37 : PLift (good 26 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_38 : PLift (good 26 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_39 : PLift (good 26 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_40 : PLift (good 26 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_41 : PLift (good 26 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_42 : PLift (good 26 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_43 : PLift (good 26 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_44 : PLift (good 26 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_45 : PLift (good 26 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_46 : PLift (good 26 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_47 : PLift (good 26 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_48 : PLift (good 26 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q26_49 : PLift (good 26 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row26 (i : ℕ) (hi : i < 50) : good 26 i = true := by
  interval_cases i
  · exact q26_0.down
  · exact q26_1.down
  · exact q26_2.down
  · exact q26_3.down
  · exact q26_4.down
  · exact q26_5.down
  · exact q26_6.down
  · exact q26_7.down
  · exact q26_8.down
  · exact q26_9.down
  · exact q26_10.down
  · exact q26_11.down
  · exact q26_12.down
  · exact q26_13.down
  · exact q26_14.down
  · exact q26_15.down
  · exact q26_16.down
  · exact q26_17.down
  · exact q26_18.down
  · exact q26_19.down
  · exact q26_20.down
  · exact q26_21.down
  · exact q26_22.down
  · exact q26_23.down
  · exact q26_24.down
  · exact q26_25.down
  · exact q26_26.down
  · exact q26_27.down
  · exact q26_28.down
  · exact q26_29.down
  · exact q26_30.down
  · exact q26_31.down
  · exact q26_32.down
  · exact q26_33.down
  · exact q26_34.down
  · exact q26_35.down
  · exact q26_36.down
  · exact q26_37.down
  · exact q26_38.down
  · exact q26_39.down
  · exact q26_40.down
  · exact q26_41.down
  · exact q26_42.down
  · exact q26_43.down
  · exact q26_44.down
  · exact q26_45.down
  · exact q26_46.down
  · exact q26_47.down
  · exact q26_48.down
  · exact q26_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_0 : PLift (good 27 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_1 : PLift (good 27 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_2 : PLift (good 27 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_3 : PLift (good 27 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_4 : PLift (good 27 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_5 : PLift (good 27 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_6 : PLift (good 27 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_7 : PLift (good 27 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_8 : PLift (good 27 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_9 : PLift (good 27 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_10 : PLift (good 27 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_11 : PLift (good 27 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_12 : PLift (good 27 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_13 : PLift (good 27 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_14 : PLift (good 27 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_15 : PLift (good 27 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_16 : PLift (good 27 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_17 : PLift (good 27 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_18 : PLift (good 27 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_19 : PLift (good 27 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_20 : PLift (good 27 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_21 : PLift (good 27 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_22 : PLift (good 27 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_23 : PLift (good 27 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_24 : PLift (good 27 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_25 : PLift (good 27 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_26 : PLift (good 27 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_27 : PLift (good 27 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_28 : PLift (good 27 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_29 : PLift (good 27 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_30 : PLift (good 27 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_31 : PLift (good 27 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_32 : PLift (good 27 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_33 : PLift (good 27 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_34 : PLift (good 27 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_35 : PLift (good 27 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_36 : PLift (good 27 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_37 : PLift (good 27 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_38 : PLift (good 27 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_39 : PLift (good 27 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_40 : PLift (good 27 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_41 : PLift (good 27 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_42 : PLift (good 27 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_43 : PLift (good 27 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_44 : PLift (good 27 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_45 : PLift (good 27 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_46 : PLift (good 27 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_47 : PLift (good 27 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_48 : PLift (good 27 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q27_49 : PLift (good 27 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row27 (i : ℕ) (hi : i < 50) : good 27 i = true := by
  interval_cases i
  · exact q27_0.down
  · exact q27_1.down
  · exact q27_2.down
  · exact q27_3.down
  · exact q27_4.down
  · exact q27_5.down
  · exact q27_6.down
  · exact q27_7.down
  · exact q27_8.down
  · exact q27_9.down
  · exact q27_10.down
  · exact q27_11.down
  · exact q27_12.down
  · exact q27_13.down
  · exact q27_14.down
  · exact q27_15.down
  · exact q27_16.down
  · exact q27_17.down
  · exact q27_18.down
  · exact q27_19.down
  · exact q27_20.down
  · exact q27_21.down
  · exact q27_22.down
  · exact q27_23.down
  · exact q27_24.down
  · exact q27_25.down
  · exact q27_26.down
  · exact q27_27.down
  · exact q27_28.down
  · exact q27_29.down
  · exact q27_30.down
  · exact q27_31.down
  · exact q27_32.down
  · exact q27_33.down
  · exact q27_34.down
  · exact q27_35.down
  · exact q27_36.down
  · exact q27_37.down
  · exact q27_38.down
  · exact q27_39.down
  · exact q27_40.down
  · exact q27_41.down
  · exact q27_42.down
  · exact q27_43.down
  · exact q27_44.down
  · exact q27_45.down
  · exact q27_46.down
  · exact q27_47.down
  · exact q27_48.down
  · exact q27_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_0 : PLift (good 28 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_1 : PLift (good 28 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_2 : PLift (good 28 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_3 : PLift (good 28 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_4 : PLift (good 28 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_5 : PLift (good 28 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_6 : PLift (good 28 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_7 : PLift (good 28 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_8 : PLift (good 28 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_9 : PLift (good 28 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_10 : PLift (good 28 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_11 : PLift (good 28 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_12 : PLift (good 28 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_13 : PLift (good 28 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_14 : PLift (good 28 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_15 : PLift (good 28 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_16 : PLift (good 28 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_17 : PLift (good 28 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_18 : PLift (good 28 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_19 : PLift (good 28 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_20 : PLift (good 28 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_21 : PLift (good 28 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_22 : PLift (good 28 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_23 : PLift (good 28 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_24 : PLift (good 28 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_25 : PLift (good 28 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_26 : PLift (good 28 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_27 : PLift (good 28 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_28 : PLift (good 28 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_29 : PLift (good 28 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_30 : PLift (good 28 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_31 : PLift (good 28 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_32 : PLift (good 28 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_33 : PLift (good 28 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_34 : PLift (good 28 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_35 : PLift (good 28 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_36 : PLift (good 28 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_37 : PLift (good 28 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_38 : PLift (good 28 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_39 : PLift (good 28 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_40 : PLift (good 28 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_41 : PLift (good 28 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_42 : PLift (good 28 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_43 : PLift (good 28 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_44 : PLift (good 28 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_45 : PLift (good 28 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_46 : PLift (good 28 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_47 : PLift (good 28 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_48 : PLift (good 28 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q28_49 : PLift (good 28 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row28 (i : ℕ) (hi : i < 50) : good 28 i = true := by
  interval_cases i
  · exact q28_0.down
  · exact q28_1.down
  · exact q28_2.down
  · exact q28_3.down
  · exact q28_4.down
  · exact q28_5.down
  · exact q28_6.down
  · exact q28_7.down
  · exact q28_8.down
  · exact q28_9.down
  · exact q28_10.down
  · exact q28_11.down
  · exact q28_12.down
  · exact q28_13.down
  · exact q28_14.down
  · exact q28_15.down
  · exact q28_16.down
  · exact q28_17.down
  · exact q28_18.down
  · exact q28_19.down
  · exact q28_20.down
  · exact q28_21.down
  · exact q28_22.down
  · exact q28_23.down
  · exact q28_24.down
  · exact q28_25.down
  · exact q28_26.down
  · exact q28_27.down
  · exact q28_28.down
  · exact q28_29.down
  · exact q28_30.down
  · exact q28_31.down
  · exact q28_32.down
  · exact q28_33.down
  · exact q28_34.down
  · exact q28_35.down
  · exact q28_36.down
  · exact q28_37.down
  · exact q28_38.down
  · exact q28_39.down
  · exact q28_40.down
  · exact q28_41.down
  · exact q28_42.down
  · exact q28_43.down
  · exact q28_44.down
  · exact q28_45.down
  · exact q28_46.down
  · exact q28_47.down
  · exact q28_48.down
  · exact q28_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_0 : PLift (good 29 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_1 : PLift (good 29 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_2 : PLift (good 29 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_3 : PLift (good 29 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_4 : PLift (good 29 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_5 : PLift (good 29 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_6 : PLift (good 29 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_7 : PLift (good 29 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_8 : PLift (good 29 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_9 : PLift (good 29 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_10 : PLift (good 29 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_11 : PLift (good 29 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_12 : PLift (good 29 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_13 : PLift (good 29 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_14 : PLift (good 29 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_15 : PLift (good 29 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_16 : PLift (good 29 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_17 : PLift (good 29 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_18 : PLift (good 29 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_19 : PLift (good 29 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_20 : PLift (good 29 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_21 : PLift (good 29 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_22 : PLift (good 29 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_23 : PLift (good 29 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_24 : PLift (good 29 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_25 : PLift (good 29 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_26 : PLift (good 29 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_27 : PLift (good 29 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_28 : PLift (good 29 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_29 : PLift (good 29 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_30 : PLift (good 29 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_31 : PLift (good 29 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_32 : PLift (good 29 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_33 : PLift (good 29 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_34 : PLift (good 29 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_35 : PLift (good 29 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_36 : PLift (good 29 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_37 : PLift (good 29 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_38 : PLift (good 29 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_39 : PLift (good 29 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_40 : PLift (good 29 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_41 : PLift (good 29 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_42 : PLift (good 29 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_43 : PLift (good 29 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_44 : PLift (good 29 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_45 : PLift (good 29 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_46 : PLift (good 29 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_47 : PLift (good 29 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_48 : PLift (good 29 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q29_49 : PLift (good 29 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row29 (i : ℕ) (hi : i < 50) : good 29 i = true := by
  interval_cases i
  · exact q29_0.down
  · exact q29_1.down
  · exact q29_2.down
  · exact q29_3.down
  · exact q29_4.down
  · exact q29_5.down
  · exact q29_6.down
  · exact q29_7.down
  · exact q29_8.down
  · exact q29_9.down
  · exact q29_10.down
  · exact q29_11.down
  · exact q29_12.down
  · exact q29_13.down
  · exact q29_14.down
  · exact q29_15.down
  · exact q29_16.down
  · exact q29_17.down
  · exact q29_18.down
  · exact q29_19.down
  · exact q29_20.down
  · exact q29_21.down
  · exact q29_22.down
  · exact q29_23.down
  · exact q29_24.down
  · exact q29_25.down
  · exact q29_26.down
  · exact q29_27.down
  · exact q29_28.down
  · exact q29_29.down
  · exact q29_30.down
  · exact q29_31.down
  · exact q29_32.down
  · exact q29_33.down
  · exact q29_34.down
  · exact q29_35.down
  · exact q29_36.down
  · exact q29_37.down
  · exact q29_38.down
  · exact q29_39.down
  · exact q29_40.down
  · exact q29_41.down
  · exact q29_42.down
  · exact q29_43.down
  · exact q29_44.down
  · exact q29_45.down
  · exact q29_46.down
  · exact q29_47.down
  · exact q29_48.down
  · exact q29_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_0 : PLift (good 30 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_1 : PLift (good 30 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_2 : PLift (good 30 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_3 : PLift (good 30 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_4 : PLift (good 30 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_5 : PLift (good 30 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_6 : PLift (good 30 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_7 : PLift (good 30 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_8 : PLift (good 30 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_9 : PLift (good 30 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_10 : PLift (good 30 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_11 : PLift (good 30 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_12 : PLift (good 30 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_13 : PLift (good 30 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_14 : PLift (good 30 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_15 : PLift (good 30 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_16 : PLift (good 30 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_17 : PLift (good 30 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_18 : PLift (good 30 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_19 : PLift (good 30 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_20 : PLift (good 30 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_21 : PLift (good 30 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_22 : PLift (good 30 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_23 : PLift (good 30 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_24 : PLift (good 30 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_25 : PLift (good 30 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_26 : PLift (good 30 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_27 : PLift (good 30 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_28 : PLift (good 30 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_29 : PLift (good 30 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_30 : PLift (good 30 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_31 : PLift (good 30 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_32 : PLift (good 30 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_33 : PLift (good 30 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_34 : PLift (good 30 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_35 : PLift (good 30 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_36 : PLift (good 30 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_37 : PLift (good 30 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_38 : PLift (good 30 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_39 : PLift (good 30 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_40 : PLift (good 30 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_41 : PLift (good 30 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_42 : PLift (good 30 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_43 : PLift (good 30 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_44 : PLift (good 30 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_45 : PLift (good 30 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_46 : PLift (good 30 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_47 : PLift (good 30 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_48 : PLift (good 30 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q30_49 : PLift (good 30 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row30 (i : ℕ) (hi : i < 50) : good 30 i = true := by
  interval_cases i
  · exact q30_0.down
  · exact q30_1.down
  · exact q30_2.down
  · exact q30_3.down
  · exact q30_4.down
  · exact q30_5.down
  · exact q30_6.down
  · exact q30_7.down
  · exact q30_8.down
  · exact q30_9.down
  · exact q30_10.down
  · exact q30_11.down
  · exact q30_12.down
  · exact q30_13.down
  · exact q30_14.down
  · exact q30_15.down
  · exact q30_16.down
  · exact q30_17.down
  · exact q30_18.down
  · exact q30_19.down
  · exact q30_20.down
  · exact q30_21.down
  · exact q30_22.down
  · exact q30_23.down
  · exact q30_24.down
  · exact q30_25.down
  · exact q30_26.down
  · exact q30_27.down
  · exact q30_28.down
  · exact q30_29.down
  · exact q30_30.down
  · exact q30_31.down
  · exact q30_32.down
  · exact q30_33.down
  · exact q30_34.down
  · exact q30_35.down
  · exact q30_36.down
  · exact q30_37.down
  · exact q30_38.down
  · exact q30_39.down
  · exact q30_40.down
  · exact q30_41.down
  · exact q30_42.down
  · exact q30_43.down
  · exact q30_44.down
  · exact q30_45.down
  · exact q30_46.down
  · exact q30_47.down
  · exact q30_48.down
  · exact q30_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_0 : PLift (good 31 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_1 : PLift (good 31 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_2 : PLift (good 31 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_3 : PLift (good 31 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_4 : PLift (good 31 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_5 : PLift (good 31 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_6 : PLift (good 31 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_7 : PLift (good 31 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_8 : PLift (good 31 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_9 : PLift (good 31 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_10 : PLift (good 31 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_11 : PLift (good 31 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_12 : PLift (good 31 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_13 : PLift (good 31 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_14 : PLift (good 31 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_15 : PLift (good 31 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_16 : PLift (good 31 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_17 : PLift (good 31 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_18 : PLift (good 31 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_19 : PLift (good 31 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_20 : PLift (good 31 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_21 : PLift (good 31 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_22 : PLift (good 31 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_23 : PLift (good 31 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_24 : PLift (good 31 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_25 : PLift (good 31 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_26 : PLift (good 31 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_27 : PLift (good 31 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_28 : PLift (good 31 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_29 : PLift (good 31 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_30 : PLift (good 31 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_31 : PLift (good 31 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_32 : PLift (good 31 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_33 : PLift (good 31 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_34 : PLift (good 31 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_35 : PLift (good 31 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_36 : PLift (good 31 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_37 : PLift (good 31 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_38 : PLift (good 31 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_39 : PLift (good 31 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_40 : PLift (good 31 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_41 : PLift (good 31 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_42 : PLift (good 31 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_43 : PLift (good 31 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_44 : PLift (good 31 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_45 : PLift (good 31 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_46 : PLift (good 31 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_47 : PLift (good 31 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_48 : PLift (good 31 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q31_49 : PLift (good 31 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row31 (i : ℕ) (hi : i < 50) : good 31 i = true := by
  interval_cases i
  · exact q31_0.down
  · exact q31_1.down
  · exact q31_2.down
  · exact q31_3.down
  · exact q31_4.down
  · exact q31_5.down
  · exact q31_6.down
  · exact q31_7.down
  · exact q31_8.down
  · exact q31_9.down
  · exact q31_10.down
  · exact q31_11.down
  · exact q31_12.down
  · exact q31_13.down
  · exact q31_14.down
  · exact q31_15.down
  · exact q31_16.down
  · exact q31_17.down
  · exact q31_18.down
  · exact q31_19.down
  · exact q31_20.down
  · exact q31_21.down
  · exact q31_22.down
  · exact q31_23.down
  · exact q31_24.down
  · exact q31_25.down
  · exact q31_26.down
  · exact q31_27.down
  · exact q31_28.down
  · exact q31_29.down
  · exact q31_30.down
  · exact q31_31.down
  · exact q31_32.down
  · exact q31_33.down
  · exact q31_34.down
  · exact q31_35.down
  · exact q31_36.down
  · exact q31_37.down
  · exact q31_38.down
  · exact q31_39.down
  · exact q31_40.down
  · exact q31_41.down
  · exact q31_42.down
  · exact q31_43.down
  · exact q31_44.down
  · exact q31_45.down
  · exact q31_46.down
  · exact q31_47.down
  · exact q31_48.down
  · exact q31_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_0 : PLift (good 32 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_1 : PLift (good 32 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_2 : PLift (good 32 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_3 : PLift (good 32 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_4 : PLift (good 32 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_5 : PLift (good 32 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_6 : PLift (good 32 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_7 : PLift (good 32 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_8 : PLift (good 32 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_9 : PLift (good 32 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_10 : PLift (good 32 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_11 : PLift (good 32 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_12 : PLift (good 32 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_13 : PLift (good 32 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_14 : PLift (good 32 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_15 : PLift (good 32 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_16 : PLift (good 32 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_17 : PLift (good 32 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_18 : PLift (good 32 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_19 : PLift (good 32 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_20 : PLift (good 32 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_21 : PLift (good 32 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_22 : PLift (good 32 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_23 : PLift (good 32 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_24 : PLift (good 32 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_25 : PLift (good 32 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_26 : PLift (good 32 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_27 : PLift (good 32 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_28 : PLift (good 32 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_29 : PLift (good 32 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_30 : PLift (good 32 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_31 : PLift (good 32 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_32 : PLift (good 32 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_33 : PLift (good 32 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_34 : PLift (good 32 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_35 : PLift (good 32 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_36 : PLift (good 32 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_37 : PLift (good 32 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_38 : PLift (good 32 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_39 : PLift (good 32 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_40 : PLift (good 32 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_41 : PLift (good 32 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_42 : PLift (good 32 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_43 : PLift (good 32 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_44 : PLift (good 32 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_45 : PLift (good 32 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_46 : PLift (good 32 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_47 : PLift (good 32 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_48 : PLift (good 32 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q32_49 : PLift (good 32 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row32 (i : ℕ) (hi : i < 50) : good 32 i = true := by
  interval_cases i
  · exact q32_0.down
  · exact q32_1.down
  · exact q32_2.down
  · exact q32_3.down
  · exact q32_4.down
  · exact q32_5.down
  · exact q32_6.down
  · exact q32_7.down
  · exact q32_8.down
  · exact q32_9.down
  · exact q32_10.down
  · exact q32_11.down
  · exact q32_12.down
  · exact q32_13.down
  · exact q32_14.down
  · exact q32_15.down
  · exact q32_16.down
  · exact q32_17.down
  · exact q32_18.down
  · exact q32_19.down
  · exact q32_20.down
  · exact q32_21.down
  · exact q32_22.down
  · exact q32_23.down
  · exact q32_24.down
  · exact q32_25.down
  · exact q32_26.down
  · exact q32_27.down
  · exact q32_28.down
  · exact q32_29.down
  · exact q32_30.down
  · exact q32_31.down
  · exact q32_32.down
  · exact q32_33.down
  · exact q32_34.down
  · exact q32_35.down
  · exact q32_36.down
  · exact q32_37.down
  · exact q32_38.down
  · exact q32_39.down
  · exact q32_40.down
  · exact q32_41.down
  · exact q32_42.down
  · exact q32_43.down
  · exact q32_44.down
  · exact q32_45.down
  · exact q32_46.down
  · exact q32_47.down
  · exact q32_48.down
  · exact q32_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_0 : PLift (good 33 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_1 : PLift (good 33 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_2 : PLift (good 33 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_3 : PLift (good 33 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_4 : PLift (good 33 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_5 : PLift (good 33 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_6 : PLift (good 33 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_7 : PLift (good 33 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_8 : PLift (good 33 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_9 : PLift (good 33 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_10 : PLift (good 33 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_11 : PLift (good 33 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_12 : PLift (good 33 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_13 : PLift (good 33 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_14 : PLift (good 33 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_15 : PLift (good 33 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_16 : PLift (good 33 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_17 : PLift (good 33 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_18 : PLift (good 33 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_19 : PLift (good 33 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_20 : PLift (good 33 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_21 : PLift (good 33 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_22 : PLift (good 33 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_23 : PLift (good 33 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_24 : PLift (good 33 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_25 : PLift (good 33 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_26 : PLift (good 33 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_27 : PLift (good 33 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_28 : PLift (good 33 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_29 : PLift (good 33 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_30 : PLift (good 33 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_31 : PLift (good 33 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_32 : PLift (good 33 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_33 : PLift (good 33 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_34 : PLift (good 33 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_35 : PLift (good 33 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_36 : PLift (good 33 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_37 : PLift (good 33 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_38 : PLift (good 33 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_39 : PLift (good 33 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_40 : PLift (good 33 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_41 : PLift (good 33 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_42 : PLift (good 33 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_43 : PLift (good 33 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_44 : PLift (good 33 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_45 : PLift (good 33 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_46 : PLift (good 33 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_47 : PLift (good 33 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_48 : PLift (good 33 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q33_49 : PLift (good 33 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row33 (i : ℕ) (hi : i < 50) : good 33 i = true := by
  interval_cases i
  · exact q33_0.down
  · exact q33_1.down
  · exact q33_2.down
  · exact q33_3.down
  · exact q33_4.down
  · exact q33_5.down
  · exact q33_6.down
  · exact q33_7.down
  · exact q33_8.down
  · exact q33_9.down
  · exact q33_10.down
  · exact q33_11.down
  · exact q33_12.down
  · exact q33_13.down
  · exact q33_14.down
  · exact q33_15.down
  · exact q33_16.down
  · exact q33_17.down
  · exact q33_18.down
  · exact q33_19.down
  · exact q33_20.down
  · exact q33_21.down
  · exact q33_22.down
  · exact q33_23.down
  · exact q33_24.down
  · exact q33_25.down
  · exact q33_26.down
  · exact q33_27.down
  · exact q33_28.down
  · exact q33_29.down
  · exact q33_30.down
  · exact q33_31.down
  · exact q33_32.down
  · exact q33_33.down
  · exact q33_34.down
  · exact q33_35.down
  · exact q33_36.down
  · exact q33_37.down
  · exact q33_38.down
  · exact q33_39.down
  · exact q33_40.down
  · exact q33_41.down
  · exact q33_42.down
  · exact q33_43.down
  · exact q33_44.down
  · exact q33_45.down
  · exact q33_46.down
  · exact q33_47.down
  · exact q33_48.down
  · exact q33_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_0 : PLift (good 34 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_1 : PLift (good 34 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_2 : PLift (good 34 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_3 : PLift (good 34 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_4 : PLift (good 34 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_5 : PLift (good 34 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_6 : PLift (good 34 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_7 : PLift (good 34 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_8 : PLift (good 34 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_9 : PLift (good 34 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_10 : PLift (good 34 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_11 : PLift (good 34 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_12 : PLift (good 34 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_13 : PLift (good 34 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_14 : PLift (good 34 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_15 : PLift (good 34 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_16 : PLift (good 34 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_17 : PLift (good 34 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_18 : PLift (good 34 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_19 : PLift (good 34 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_20 : PLift (good 34 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_21 : PLift (good 34 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_22 : PLift (good 34 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_23 : PLift (good 34 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_24 : PLift (good 34 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_25 : PLift (good 34 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_26 : PLift (good 34 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_27 : PLift (good 34 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_28 : PLift (good 34 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_29 : PLift (good 34 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_30 : PLift (good 34 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_31 : PLift (good 34 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_32 : PLift (good 34 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_33 : PLift (good 34 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_34 : PLift (good 34 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_35 : PLift (good 34 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_36 : PLift (good 34 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_37 : PLift (good 34 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_38 : PLift (good 34 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_39 : PLift (good 34 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_40 : PLift (good 34 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_41 : PLift (good 34 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_42 : PLift (good 34 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_43 : PLift (good 34 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_44 : PLift (good 34 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_45 : PLift (good 34 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_46 : PLift (good 34 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_47 : PLift (good 34 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_48 : PLift (good 34 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q34_49 : PLift (good 34 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row34 (i : ℕ) (hi : i < 50) : good 34 i = true := by
  interval_cases i
  · exact q34_0.down
  · exact q34_1.down
  · exact q34_2.down
  · exact q34_3.down
  · exact q34_4.down
  · exact q34_5.down
  · exact q34_6.down
  · exact q34_7.down
  · exact q34_8.down
  · exact q34_9.down
  · exact q34_10.down
  · exact q34_11.down
  · exact q34_12.down
  · exact q34_13.down
  · exact q34_14.down
  · exact q34_15.down
  · exact q34_16.down
  · exact q34_17.down
  · exact q34_18.down
  · exact q34_19.down
  · exact q34_20.down
  · exact q34_21.down
  · exact q34_22.down
  · exact q34_23.down
  · exact q34_24.down
  · exact q34_25.down
  · exact q34_26.down
  · exact q34_27.down
  · exact q34_28.down
  · exact q34_29.down
  · exact q34_30.down
  · exact q34_31.down
  · exact q34_32.down
  · exact q34_33.down
  · exact q34_34.down
  · exact q34_35.down
  · exact q34_36.down
  · exact q34_37.down
  · exact q34_38.down
  · exact q34_39.down
  · exact q34_40.down
  · exact q34_41.down
  · exact q34_42.down
  · exact q34_43.down
  · exact q34_44.down
  · exact q34_45.down
  · exact q34_46.down
  · exact q34_47.down
  · exact q34_48.down
  · exact q34_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_0 : PLift (good 35 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_1 : PLift (good 35 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_2 : PLift (good 35 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_3 : PLift (good 35 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_4 : PLift (good 35 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_5 : PLift (good 35 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_6 : PLift (good 35 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_7 : PLift (good 35 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_8 : PLift (good 35 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_9 : PLift (good 35 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_10 : PLift (good 35 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_11 : PLift (good 35 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_12 : PLift (good 35 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_13 : PLift (good 35 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_14 : PLift (good 35 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_15 : PLift (good 35 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_16 : PLift (good 35 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_17 : PLift (good 35 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_18 : PLift (good 35 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_19 : PLift (good 35 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_20 : PLift (good 35 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_21 : PLift (good 35 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_22 : PLift (good 35 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_23 : PLift (good 35 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_24 : PLift (good 35 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_25 : PLift (good 35 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_26 : PLift (good 35 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_27 : PLift (good 35 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_28 : PLift (good 35 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_29 : PLift (good 35 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_30 : PLift (good 35 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_31 : PLift (good 35 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_32 : PLift (good 35 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_33 : PLift (good 35 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_34 : PLift (good 35 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_35 : PLift (good 35 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_36 : PLift (good 35 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_37 : PLift (good 35 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_38 : PLift (good 35 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_39 : PLift (good 35 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_40 : PLift (good 35 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_41 : PLift (good 35 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_42 : PLift (good 35 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_43 : PLift (good 35 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_44 : PLift (good 35 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_45 : PLift (good 35 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_46 : PLift (good 35 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_47 : PLift (good 35 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_48 : PLift (good 35 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q35_49 : PLift (good 35 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row35 (i : ℕ) (hi : i < 50) : good 35 i = true := by
  interval_cases i
  · exact q35_0.down
  · exact q35_1.down
  · exact q35_2.down
  · exact q35_3.down
  · exact q35_4.down
  · exact q35_5.down
  · exact q35_6.down
  · exact q35_7.down
  · exact q35_8.down
  · exact q35_9.down
  · exact q35_10.down
  · exact q35_11.down
  · exact q35_12.down
  · exact q35_13.down
  · exact q35_14.down
  · exact q35_15.down
  · exact q35_16.down
  · exact q35_17.down
  · exact q35_18.down
  · exact q35_19.down
  · exact q35_20.down
  · exact q35_21.down
  · exact q35_22.down
  · exact q35_23.down
  · exact q35_24.down
  · exact q35_25.down
  · exact q35_26.down
  · exact q35_27.down
  · exact q35_28.down
  · exact q35_29.down
  · exact q35_30.down
  · exact q35_31.down
  · exact q35_32.down
  · exact q35_33.down
  · exact q35_34.down
  · exact q35_35.down
  · exact q35_36.down
  · exact q35_37.down
  · exact q35_38.down
  · exact q35_39.down
  · exact q35_40.down
  · exact q35_41.down
  · exact q35_42.down
  · exact q35_43.down
  · exact q35_44.down
  · exact q35_45.down
  · exact q35_46.down
  · exact q35_47.down
  · exact q35_48.down
  · exact q35_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_0 : PLift (good 36 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_1 : PLift (good 36 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_2 : PLift (good 36 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_3 : PLift (good 36 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_4 : PLift (good 36 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_5 : PLift (good 36 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_6 : PLift (good 36 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_7 : PLift (good 36 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_8 : PLift (good 36 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_9 : PLift (good 36 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_10 : PLift (good 36 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_11 : PLift (good 36 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_12 : PLift (good 36 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_13 : PLift (good 36 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_14 : PLift (good 36 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_15 : PLift (good 36 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_16 : PLift (good 36 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_17 : PLift (good 36 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_18 : PLift (good 36 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_19 : PLift (good 36 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_20 : PLift (good 36 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_21 : PLift (good 36 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_22 : PLift (good 36 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_23 : PLift (good 36 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_24 : PLift (good 36 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_25 : PLift (good 36 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_26 : PLift (good 36 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_27 : PLift (good 36 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_28 : PLift (good 36 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_29 : PLift (good 36 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_30 : PLift (good 36 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_31 : PLift (good 36 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_32 : PLift (good 36 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_33 : PLift (good 36 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_34 : PLift (good 36 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_35 : PLift (good 36 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_36 : PLift (good 36 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_37 : PLift (good 36 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_38 : PLift (good 36 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_39 : PLift (good 36 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_40 : PLift (good 36 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_41 : PLift (good 36 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_42 : PLift (good 36 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_43 : PLift (good 36 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_44 : PLift (good 36 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_45 : PLift (good 36 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_46 : PLift (good 36 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_47 : PLift (good 36 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_48 : PLift (good 36 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q36_49 : PLift (good 36 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row36 (i : ℕ) (hi : i < 50) : good 36 i = true := by
  interval_cases i
  · exact q36_0.down
  · exact q36_1.down
  · exact q36_2.down
  · exact q36_3.down
  · exact q36_4.down
  · exact q36_5.down
  · exact q36_6.down
  · exact q36_7.down
  · exact q36_8.down
  · exact q36_9.down
  · exact q36_10.down
  · exact q36_11.down
  · exact q36_12.down
  · exact q36_13.down
  · exact q36_14.down
  · exact q36_15.down
  · exact q36_16.down
  · exact q36_17.down
  · exact q36_18.down
  · exact q36_19.down
  · exact q36_20.down
  · exact q36_21.down
  · exact q36_22.down
  · exact q36_23.down
  · exact q36_24.down
  · exact q36_25.down
  · exact q36_26.down
  · exact q36_27.down
  · exact q36_28.down
  · exact q36_29.down
  · exact q36_30.down
  · exact q36_31.down
  · exact q36_32.down
  · exact q36_33.down
  · exact q36_34.down
  · exact q36_35.down
  · exact q36_36.down
  · exact q36_37.down
  · exact q36_38.down
  · exact q36_39.down
  · exact q36_40.down
  · exact q36_41.down
  · exact q36_42.down
  · exact q36_43.down
  · exact q36_44.down
  · exact q36_45.down
  · exact q36_46.down
  · exact q36_47.down
  · exact q36_48.down
  · exact q36_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_0 : PLift (good 37 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_1 : PLift (good 37 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_2 : PLift (good 37 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_3 : PLift (good 37 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_4 : PLift (good 37 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_5 : PLift (good 37 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_6 : PLift (good 37 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_7 : PLift (good 37 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_8 : PLift (good 37 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_9 : PLift (good 37 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_10 : PLift (good 37 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_11 : PLift (good 37 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_12 : PLift (good 37 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_13 : PLift (good 37 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_14 : PLift (good 37 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_15 : PLift (good 37 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_16 : PLift (good 37 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_17 : PLift (good 37 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_18 : PLift (good 37 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_19 : PLift (good 37 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_20 : PLift (good 37 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_21 : PLift (good 37 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_22 : PLift (good 37 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_23 : PLift (good 37 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_24 : PLift (good 37 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_25 : PLift (good 37 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_26 : PLift (good 37 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_27 : PLift (good 37 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_28 : PLift (good 37 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_29 : PLift (good 37 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_30 : PLift (good 37 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_31 : PLift (good 37 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_32 : PLift (good 37 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_33 : PLift (good 37 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_34 : PLift (good 37 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_35 : PLift (good 37 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_36 : PLift (good 37 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_37 : PLift (good 37 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_38 : PLift (good 37 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_39 : PLift (good 37 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_40 : PLift (good 37 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_41 : PLift (good 37 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_42 : PLift (good 37 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_43 : PLift (good 37 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_44 : PLift (good 37 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_45 : PLift (good 37 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_46 : PLift (good 37 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_47 : PLift (good 37 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_48 : PLift (good 37 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q37_49 : PLift (good 37 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row37 (i : ℕ) (hi : i < 50) : good 37 i = true := by
  interval_cases i
  · exact q37_0.down
  · exact q37_1.down
  · exact q37_2.down
  · exact q37_3.down
  · exact q37_4.down
  · exact q37_5.down
  · exact q37_6.down
  · exact q37_7.down
  · exact q37_8.down
  · exact q37_9.down
  · exact q37_10.down
  · exact q37_11.down
  · exact q37_12.down
  · exact q37_13.down
  · exact q37_14.down
  · exact q37_15.down
  · exact q37_16.down
  · exact q37_17.down
  · exact q37_18.down
  · exact q37_19.down
  · exact q37_20.down
  · exact q37_21.down
  · exact q37_22.down
  · exact q37_23.down
  · exact q37_24.down
  · exact q37_25.down
  · exact q37_26.down
  · exact q37_27.down
  · exact q37_28.down
  · exact q37_29.down
  · exact q37_30.down
  · exact q37_31.down
  · exact q37_32.down
  · exact q37_33.down
  · exact q37_34.down
  · exact q37_35.down
  · exact q37_36.down
  · exact q37_37.down
  · exact q37_38.down
  · exact q37_39.down
  · exact q37_40.down
  · exact q37_41.down
  · exact q37_42.down
  · exact q37_43.down
  · exact q37_44.down
  · exact q37_45.down
  · exact q37_46.down
  · exact q37_47.down
  · exact q37_48.down
  · exact q37_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_0 : PLift (good 38 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_1 : PLift (good 38 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_2 : PLift (good 38 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_3 : PLift (good 38 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_4 : PLift (good 38 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_5 : PLift (good 38 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_6 : PLift (good 38 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_7 : PLift (good 38 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_8 : PLift (good 38 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_9 : PLift (good 38 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_10 : PLift (good 38 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_11 : PLift (good 38 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_12 : PLift (good 38 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_13 : PLift (good 38 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_14 : PLift (good 38 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_15 : PLift (good 38 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_16 : PLift (good 38 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_17 : PLift (good 38 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_18 : PLift (good 38 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_19 : PLift (good 38 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_20 : PLift (good 38 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_21 : PLift (good 38 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_22 : PLift (good 38 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_23 : PLift (good 38 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_24 : PLift (good 38 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_25 : PLift (good 38 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_26 : PLift (good 38 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_27 : PLift (good 38 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_28 : PLift (good 38 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_29 : PLift (good 38 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_30 : PLift (good 38 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_31 : PLift (good 38 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_32 : PLift (good 38 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_33 : PLift (good 38 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_34 : PLift (good 38 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_35 : PLift (good 38 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_36 : PLift (good 38 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_37 : PLift (good 38 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_38 : PLift (good 38 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_39 : PLift (good 38 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_40 : PLift (good 38 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_41 : PLift (good 38 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_42 : PLift (good 38 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_43 : PLift (good 38 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_44 : PLift (good 38 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_45 : PLift (good 38 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_46 : PLift (good 38 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_47 : PLift (good 38 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_48 : PLift (good 38 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q38_49 : PLift (good 38 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row38 (i : ℕ) (hi : i < 50) : good 38 i = true := by
  interval_cases i
  · exact q38_0.down
  · exact q38_1.down
  · exact q38_2.down
  · exact q38_3.down
  · exact q38_4.down
  · exact q38_5.down
  · exact q38_6.down
  · exact q38_7.down
  · exact q38_8.down
  · exact q38_9.down
  · exact q38_10.down
  · exact q38_11.down
  · exact q38_12.down
  · exact q38_13.down
  · exact q38_14.down
  · exact q38_15.down
  · exact q38_16.down
  · exact q38_17.down
  · exact q38_18.down
  · exact q38_19.down
  · exact q38_20.down
  · exact q38_21.down
  · exact q38_22.down
  · exact q38_23.down
  · exact q38_24.down
  · exact q38_25.down
  · exact q38_26.down
  · exact q38_27.down
  · exact q38_28.down
  · exact q38_29.down
  · exact q38_30.down
  · exact q38_31.down
  · exact q38_32.down
  · exact q38_33.down
  · exact q38_34.down
  · exact q38_35.down
  · exact q38_36.down
  · exact q38_37.down
  · exact q38_38.down
  · exact q38_39.down
  · exact q38_40.down
  · exact q38_41.down
  · exact q38_42.down
  · exact q38_43.down
  · exact q38_44.down
  · exact q38_45.down
  · exact q38_46.down
  · exact q38_47.down
  · exact q38_48.down
  · exact q38_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_0 : PLift (good 39 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_1 : PLift (good 39 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_2 : PLift (good 39 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_3 : PLift (good 39 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_4 : PLift (good 39 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_5 : PLift (good 39 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_6 : PLift (good 39 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_7 : PLift (good 39 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_8 : PLift (good 39 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_9 : PLift (good 39 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_10 : PLift (good 39 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_11 : PLift (good 39 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_12 : PLift (good 39 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_13 : PLift (good 39 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_14 : PLift (good 39 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_15 : PLift (good 39 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_16 : PLift (good 39 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_17 : PLift (good 39 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_18 : PLift (good 39 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_19 : PLift (good 39 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_20 : PLift (good 39 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_21 : PLift (good 39 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_22 : PLift (good 39 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_23 : PLift (good 39 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_24 : PLift (good 39 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_25 : PLift (good 39 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_26 : PLift (good 39 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_27 : PLift (good 39 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_28 : PLift (good 39 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_29 : PLift (good 39 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_30 : PLift (good 39 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_31 : PLift (good 39 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_32 : PLift (good 39 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_33 : PLift (good 39 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_34 : PLift (good 39 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_35 : PLift (good 39 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_36 : PLift (good 39 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_37 : PLift (good 39 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_38 : PLift (good 39 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_39 : PLift (good 39 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_40 : PLift (good 39 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_41 : PLift (good 39 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_42 : PLift (good 39 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_43 : PLift (good 39 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_44 : PLift (good 39 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_45 : PLift (good 39 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_46 : PLift (good 39 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_47 : PLift (good 39 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_48 : PLift (good 39 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q39_49 : PLift (good 39 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row39 (i : ℕ) (hi : i < 50) : good 39 i = true := by
  interval_cases i
  · exact q39_0.down
  · exact q39_1.down
  · exact q39_2.down
  · exact q39_3.down
  · exact q39_4.down
  · exact q39_5.down
  · exact q39_6.down
  · exact q39_7.down
  · exact q39_8.down
  · exact q39_9.down
  · exact q39_10.down
  · exact q39_11.down
  · exact q39_12.down
  · exact q39_13.down
  · exact q39_14.down
  · exact q39_15.down
  · exact q39_16.down
  · exact q39_17.down
  · exact q39_18.down
  · exact q39_19.down
  · exact q39_20.down
  · exact q39_21.down
  · exact q39_22.down
  · exact q39_23.down
  · exact q39_24.down
  · exact q39_25.down
  · exact q39_26.down
  · exact q39_27.down
  · exact q39_28.down
  · exact q39_29.down
  · exact q39_30.down
  · exact q39_31.down
  · exact q39_32.down
  · exact q39_33.down
  · exact q39_34.down
  · exact q39_35.down
  · exact q39_36.down
  · exact q39_37.down
  · exact q39_38.down
  · exact q39_39.down
  · exact q39_40.down
  · exact q39_41.down
  · exact q39_42.down
  · exact q39_43.down
  · exact q39_44.down
  · exact q39_45.down
  · exact q39_46.down
  · exact q39_47.down
  · exact q39_48.down
  · exact q39_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_0 : PLift (good 40 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_1 : PLift (good 40 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_2 : PLift (good 40 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_3 : PLift (good 40 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_4 : PLift (good 40 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_5 : PLift (good 40 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_6 : PLift (good 40 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_7 : PLift (good 40 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_8 : PLift (good 40 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_9 : PLift (good 40 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_10 : PLift (good 40 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_11 : PLift (good 40 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_12 : PLift (good 40 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_13 : PLift (good 40 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_14 : PLift (good 40 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_15 : PLift (good 40 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_16 : PLift (good 40 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_17 : PLift (good 40 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_18 : PLift (good 40 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_19 : PLift (good 40 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_20 : PLift (good 40 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_21 : PLift (good 40 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_22 : PLift (good 40 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_23 : PLift (good 40 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_24 : PLift (good 40 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_25 : PLift (good 40 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_26 : PLift (good 40 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_27 : PLift (good 40 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_28 : PLift (good 40 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_29 : PLift (good 40 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_30 : PLift (good 40 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_31 : PLift (good 40 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_32 : PLift (good 40 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_33 : PLift (good 40 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_34 : PLift (good 40 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_35 : PLift (good 40 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_36 : PLift (good 40 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_37 : PLift (good 40 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_38 : PLift (good 40 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_39 : PLift (good 40 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_40 : PLift (good 40 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_41 : PLift (good 40 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_42 : PLift (good 40 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_43 : PLift (good 40 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_44 : PLift (good 40 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_45 : PLift (good 40 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_46 : PLift (good 40 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_47 : PLift (good 40 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_48 : PLift (good 40 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q40_49 : PLift (good 40 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row40 (i : ℕ) (hi : i < 50) : good 40 i = true := by
  interval_cases i
  · exact q40_0.down
  · exact q40_1.down
  · exact q40_2.down
  · exact q40_3.down
  · exact q40_4.down
  · exact q40_5.down
  · exact q40_6.down
  · exact q40_7.down
  · exact q40_8.down
  · exact q40_9.down
  · exact q40_10.down
  · exact q40_11.down
  · exact q40_12.down
  · exact q40_13.down
  · exact q40_14.down
  · exact q40_15.down
  · exact q40_16.down
  · exact q40_17.down
  · exact q40_18.down
  · exact q40_19.down
  · exact q40_20.down
  · exact q40_21.down
  · exact q40_22.down
  · exact q40_23.down
  · exact q40_24.down
  · exact q40_25.down
  · exact q40_26.down
  · exact q40_27.down
  · exact q40_28.down
  · exact q40_29.down
  · exact q40_30.down
  · exact q40_31.down
  · exact q40_32.down
  · exact q40_33.down
  · exact q40_34.down
  · exact q40_35.down
  · exact q40_36.down
  · exact q40_37.down
  · exact q40_38.down
  · exact q40_39.down
  · exact q40_40.down
  · exact q40_41.down
  · exact q40_42.down
  · exact q40_43.down
  · exact q40_44.down
  · exact q40_45.down
  · exact q40_46.down
  · exact q40_47.down
  · exact q40_48.down
  · exact q40_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_0 : PLift (good 41 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_1 : PLift (good 41 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_2 : PLift (good 41 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_3 : PLift (good 41 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_4 : PLift (good 41 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_5 : PLift (good 41 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_6 : PLift (good 41 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_7 : PLift (good 41 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_8 : PLift (good 41 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_9 : PLift (good 41 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_10 : PLift (good 41 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_11 : PLift (good 41 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_12 : PLift (good 41 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_13 : PLift (good 41 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_14 : PLift (good 41 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_15 : PLift (good 41 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_16 : PLift (good 41 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_17 : PLift (good 41 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_18 : PLift (good 41 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_19 : PLift (good 41 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_20 : PLift (good 41 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_21 : PLift (good 41 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_22 : PLift (good 41 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_23 : PLift (good 41 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_24 : PLift (good 41 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_25 : PLift (good 41 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_26 : PLift (good 41 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_27 : PLift (good 41 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_28 : PLift (good 41 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_29 : PLift (good 41 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_30 : PLift (good 41 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_31 : PLift (good 41 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_32 : PLift (good 41 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_33 : PLift (good 41 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_34 : PLift (good 41 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_35 : PLift (good 41 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_36 : PLift (good 41 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_37 : PLift (good 41 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_38 : PLift (good 41 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_39 : PLift (good 41 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_40 : PLift (good 41 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_41 : PLift (good 41 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_42 : PLift (good 41 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_43 : PLift (good 41 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_44 : PLift (good 41 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_45 : PLift (good 41 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_46 : PLift (good 41 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_47 : PLift (good 41 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_48 : PLift (good 41 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q41_49 : PLift (good 41 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row41 (i : ℕ) (hi : i < 50) : good 41 i = true := by
  interval_cases i
  · exact q41_0.down
  · exact q41_1.down
  · exact q41_2.down
  · exact q41_3.down
  · exact q41_4.down
  · exact q41_5.down
  · exact q41_6.down
  · exact q41_7.down
  · exact q41_8.down
  · exact q41_9.down
  · exact q41_10.down
  · exact q41_11.down
  · exact q41_12.down
  · exact q41_13.down
  · exact q41_14.down
  · exact q41_15.down
  · exact q41_16.down
  · exact q41_17.down
  · exact q41_18.down
  · exact q41_19.down
  · exact q41_20.down
  · exact q41_21.down
  · exact q41_22.down
  · exact q41_23.down
  · exact q41_24.down
  · exact q41_25.down
  · exact q41_26.down
  · exact q41_27.down
  · exact q41_28.down
  · exact q41_29.down
  · exact q41_30.down
  · exact q41_31.down
  · exact q41_32.down
  · exact q41_33.down
  · exact q41_34.down
  · exact q41_35.down
  · exact q41_36.down
  · exact q41_37.down
  · exact q41_38.down
  · exact q41_39.down
  · exact q41_40.down
  · exact q41_41.down
  · exact q41_42.down
  · exact q41_43.down
  · exact q41_44.down
  · exact q41_45.down
  · exact q41_46.down
  · exact q41_47.down
  · exact q41_48.down
  · exact q41_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_0 : PLift (good 42 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_1 : PLift (good 42 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_2 : PLift (good 42 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_3 : PLift (good 42 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_4 : PLift (good 42 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_5 : PLift (good 42 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_6 : PLift (good 42 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_7 : PLift (good 42 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_8 : PLift (good 42 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_9 : PLift (good 42 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_10 : PLift (good 42 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_11 : PLift (good 42 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_12 : PLift (good 42 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_13 : PLift (good 42 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_14 : PLift (good 42 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_15 : PLift (good 42 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_16 : PLift (good 42 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_17 : PLift (good 42 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_18 : PLift (good 42 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_19 : PLift (good 42 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_20 : PLift (good 42 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_21 : PLift (good 42 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_22 : PLift (good 42 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_23 : PLift (good 42 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_24 : PLift (good 42 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_25 : PLift (good 42 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_26 : PLift (good 42 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_27 : PLift (good 42 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_28 : PLift (good 42 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_29 : PLift (good 42 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_30 : PLift (good 42 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_31 : PLift (good 42 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_32 : PLift (good 42 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_33 : PLift (good 42 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_34 : PLift (good 42 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_35 : PLift (good 42 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_36 : PLift (good 42 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_37 : PLift (good 42 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_38 : PLift (good 42 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_39 : PLift (good 42 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_40 : PLift (good 42 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_41 : PLift (good 42 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_42 : PLift (good 42 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_43 : PLift (good 42 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_44 : PLift (good 42 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_45 : PLift (good 42 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_46 : PLift (good 42 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_47 : PLift (good 42 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_48 : PLift (good 42 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q42_49 : PLift (good 42 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row42 (i : ℕ) (hi : i < 50) : good 42 i = true := by
  interval_cases i
  · exact q42_0.down
  · exact q42_1.down
  · exact q42_2.down
  · exact q42_3.down
  · exact q42_4.down
  · exact q42_5.down
  · exact q42_6.down
  · exact q42_7.down
  · exact q42_8.down
  · exact q42_9.down
  · exact q42_10.down
  · exact q42_11.down
  · exact q42_12.down
  · exact q42_13.down
  · exact q42_14.down
  · exact q42_15.down
  · exact q42_16.down
  · exact q42_17.down
  · exact q42_18.down
  · exact q42_19.down
  · exact q42_20.down
  · exact q42_21.down
  · exact q42_22.down
  · exact q42_23.down
  · exact q42_24.down
  · exact q42_25.down
  · exact q42_26.down
  · exact q42_27.down
  · exact q42_28.down
  · exact q42_29.down
  · exact q42_30.down
  · exact q42_31.down
  · exact q42_32.down
  · exact q42_33.down
  · exact q42_34.down
  · exact q42_35.down
  · exact q42_36.down
  · exact q42_37.down
  · exact q42_38.down
  · exact q42_39.down
  · exact q42_40.down
  · exact q42_41.down
  · exact q42_42.down
  · exact q42_43.down
  · exact q42_44.down
  · exact q42_45.down
  · exact q42_46.down
  · exact q42_47.down
  · exact q42_48.down
  · exact q42_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_0 : PLift (good 43 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_1 : PLift (good 43 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_2 : PLift (good 43 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_3 : PLift (good 43 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_4 : PLift (good 43 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_5 : PLift (good 43 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_6 : PLift (good 43 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_7 : PLift (good 43 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_8 : PLift (good 43 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_9 : PLift (good 43 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_10 : PLift (good 43 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_11 : PLift (good 43 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_12 : PLift (good 43 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_13 : PLift (good 43 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_14 : PLift (good 43 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_15 : PLift (good 43 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_16 : PLift (good 43 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_17 : PLift (good 43 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_18 : PLift (good 43 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_19 : PLift (good 43 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_20 : PLift (good 43 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_21 : PLift (good 43 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_22 : PLift (good 43 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_23 : PLift (good 43 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_24 : PLift (good 43 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_25 : PLift (good 43 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_26 : PLift (good 43 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_27 : PLift (good 43 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_28 : PLift (good 43 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_29 : PLift (good 43 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_30 : PLift (good 43 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_31 : PLift (good 43 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_32 : PLift (good 43 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_33 : PLift (good 43 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_34 : PLift (good 43 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_35 : PLift (good 43 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_36 : PLift (good 43 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_37 : PLift (good 43 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_38 : PLift (good 43 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_39 : PLift (good 43 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_40 : PLift (good 43 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_41 : PLift (good 43 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_42 : PLift (good 43 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_43 : PLift (good 43 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_44 : PLift (good 43 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_45 : PLift (good 43 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_46 : PLift (good 43 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_47 : PLift (good 43 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_48 : PLift (good 43 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q43_49 : PLift (good 43 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row43 (i : ℕ) (hi : i < 50) : good 43 i = true := by
  interval_cases i
  · exact q43_0.down
  · exact q43_1.down
  · exact q43_2.down
  · exact q43_3.down
  · exact q43_4.down
  · exact q43_5.down
  · exact q43_6.down
  · exact q43_7.down
  · exact q43_8.down
  · exact q43_9.down
  · exact q43_10.down
  · exact q43_11.down
  · exact q43_12.down
  · exact q43_13.down
  · exact q43_14.down
  · exact q43_15.down
  · exact q43_16.down
  · exact q43_17.down
  · exact q43_18.down
  · exact q43_19.down
  · exact q43_20.down
  · exact q43_21.down
  · exact q43_22.down
  · exact q43_23.down
  · exact q43_24.down
  · exact q43_25.down
  · exact q43_26.down
  · exact q43_27.down
  · exact q43_28.down
  · exact q43_29.down
  · exact q43_30.down
  · exact q43_31.down
  · exact q43_32.down
  · exact q43_33.down
  · exact q43_34.down
  · exact q43_35.down
  · exact q43_36.down
  · exact q43_37.down
  · exact q43_38.down
  · exact q43_39.down
  · exact q43_40.down
  · exact q43_41.down
  · exact q43_42.down
  · exact q43_43.down
  · exact q43_44.down
  · exact q43_45.down
  · exact q43_46.down
  · exact q43_47.down
  · exact q43_48.down
  · exact q43_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_0 : PLift (good 44 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_1 : PLift (good 44 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_2 : PLift (good 44 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_3 : PLift (good 44 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_4 : PLift (good 44 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_5 : PLift (good 44 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_6 : PLift (good 44 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_7 : PLift (good 44 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_8 : PLift (good 44 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_9 : PLift (good 44 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_10 : PLift (good 44 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_11 : PLift (good 44 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_12 : PLift (good 44 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_13 : PLift (good 44 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_14 : PLift (good 44 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_15 : PLift (good 44 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_16 : PLift (good 44 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_17 : PLift (good 44 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_18 : PLift (good 44 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_19 : PLift (good 44 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_20 : PLift (good 44 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_21 : PLift (good 44 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_22 : PLift (good 44 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_23 : PLift (good 44 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_24 : PLift (good 44 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_25 : PLift (good 44 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_26 : PLift (good 44 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_27 : PLift (good 44 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_28 : PLift (good 44 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_29 : PLift (good 44 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_30 : PLift (good 44 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_31 : PLift (good 44 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_32 : PLift (good 44 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_33 : PLift (good 44 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_34 : PLift (good 44 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_35 : PLift (good 44 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_36 : PLift (good 44 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_37 : PLift (good 44 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_38 : PLift (good 44 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_39 : PLift (good 44 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_40 : PLift (good 44 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_41 : PLift (good 44 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_42 : PLift (good 44 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_43 : PLift (good 44 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_44 : PLift (good 44 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_45 : PLift (good 44 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_46 : PLift (good 44 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_47 : PLift (good 44 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_48 : PLift (good 44 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q44_49 : PLift (good 44 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row44 (i : ℕ) (hi : i < 50) : good 44 i = true := by
  interval_cases i
  · exact q44_0.down
  · exact q44_1.down
  · exact q44_2.down
  · exact q44_3.down
  · exact q44_4.down
  · exact q44_5.down
  · exact q44_6.down
  · exact q44_7.down
  · exact q44_8.down
  · exact q44_9.down
  · exact q44_10.down
  · exact q44_11.down
  · exact q44_12.down
  · exact q44_13.down
  · exact q44_14.down
  · exact q44_15.down
  · exact q44_16.down
  · exact q44_17.down
  · exact q44_18.down
  · exact q44_19.down
  · exact q44_20.down
  · exact q44_21.down
  · exact q44_22.down
  · exact q44_23.down
  · exact q44_24.down
  · exact q44_25.down
  · exact q44_26.down
  · exact q44_27.down
  · exact q44_28.down
  · exact q44_29.down
  · exact q44_30.down
  · exact q44_31.down
  · exact q44_32.down
  · exact q44_33.down
  · exact q44_34.down
  · exact q44_35.down
  · exact q44_36.down
  · exact q44_37.down
  · exact q44_38.down
  · exact q44_39.down
  · exact q44_40.down
  · exact q44_41.down
  · exact q44_42.down
  · exact q44_43.down
  · exact q44_44.down
  · exact q44_45.down
  · exact q44_46.down
  · exact q44_47.down
  · exact q44_48.down
  · exact q44_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_0 : PLift (good 45 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_1 : PLift (good 45 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_2 : PLift (good 45 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_3 : PLift (good 45 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_4 : PLift (good 45 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_5 : PLift (good 45 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_6 : PLift (good 45 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_7 : PLift (good 45 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_8 : PLift (good 45 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_9 : PLift (good 45 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_10 : PLift (good 45 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_11 : PLift (good 45 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_12 : PLift (good 45 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_13 : PLift (good 45 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_14 : PLift (good 45 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_15 : PLift (good 45 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_16 : PLift (good 45 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_17 : PLift (good 45 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_18 : PLift (good 45 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_19 : PLift (good 45 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_20 : PLift (good 45 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_21 : PLift (good 45 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_22 : PLift (good 45 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_23 : PLift (good 45 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_24 : PLift (good 45 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_25 : PLift (good 45 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_26 : PLift (good 45 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_27 : PLift (good 45 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_28 : PLift (good 45 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_29 : PLift (good 45 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_30 : PLift (good 45 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_31 : PLift (good 45 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_32 : PLift (good 45 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_33 : PLift (good 45 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_34 : PLift (good 45 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_35 : PLift (good 45 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_36 : PLift (good 45 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_37 : PLift (good 45 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_38 : PLift (good 45 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_39 : PLift (good 45 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_40 : PLift (good 45 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_41 : PLift (good 45 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_42 : PLift (good 45 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_43 : PLift (good 45 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_44 : PLift (good 45 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_45 : PLift (good 45 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_46 : PLift (good 45 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_47 : PLift (good 45 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_48 : PLift (good 45 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q45_49 : PLift (good 45 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row45 (i : ℕ) (hi : i < 50) : good 45 i = true := by
  interval_cases i
  · exact q45_0.down
  · exact q45_1.down
  · exact q45_2.down
  · exact q45_3.down
  · exact q45_4.down
  · exact q45_5.down
  · exact q45_6.down
  · exact q45_7.down
  · exact q45_8.down
  · exact q45_9.down
  · exact q45_10.down
  · exact q45_11.down
  · exact q45_12.down
  · exact q45_13.down
  · exact q45_14.down
  · exact q45_15.down
  · exact q45_16.down
  · exact q45_17.down
  · exact q45_18.down
  · exact q45_19.down
  · exact q45_20.down
  · exact q45_21.down
  · exact q45_22.down
  · exact q45_23.down
  · exact q45_24.down
  · exact q45_25.down
  · exact q45_26.down
  · exact q45_27.down
  · exact q45_28.down
  · exact q45_29.down
  · exact q45_30.down
  · exact q45_31.down
  · exact q45_32.down
  · exact q45_33.down
  · exact q45_34.down
  · exact q45_35.down
  · exact q45_36.down
  · exact q45_37.down
  · exact q45_38.down
  · exact q45_39.down
  · exact q45_40.down
  · exact q45_41.down
  · exact q45_42.down
  · exact q45_43.down
  · exact q45_44.down
  · exact q45_45.down
  · exact q45_46.down
  · exact q45_47.down
  · exact q45_48.down
  · exact q45_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_0 : PLift (good 46 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_1 : PLift (good 46 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_2 : PLift (good 46 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_3 : PLift (good 46 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_4 : PLift (good 46 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_5 : PLift (good 46 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_6 : PLift (good 46 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_7 : PLift (good 46 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_8 : PLift (good 46 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_9 : PLift (good 46 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_10 : PLift (good 46 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_11 : PLift (good 46 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_12 : PLift (good 46 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_13 : PLift (good 46 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_14 : PLift (good 46 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_15 : PLift (good 46 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_16 : PLift (good 46 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_17 : PLift (good 46 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_18 : PLift (good 46 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_19 : PLift (good 46 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_20 : PLift (good 46 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_21 : PLift (good 46 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_22 : PLift (good 46 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_23 : PLift (good 46 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_24 : PLift (good 46 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_25 : PLift (good 46 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_26 : PLift (good 46 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_27 : PLift (good 46 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_28 : PLift (good 46 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_29 : PLift (good 46 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_30 : PLift (good 46 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_31 : PLift (good 46 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_32 : PLift (good 46 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_33 : PLift (good 46 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_34 : PLift (good 46 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_35 : PLift (good 46 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_36 : PLift (good 46 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_37 : PLift (good 46 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_38 : PLift (good 46 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_39 : PLift (good 46 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_40 : PLift (good 46 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_41 : PLift (good 46 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_42 : PLift (good 46 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_43 : PLift (good 46 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_44 : PLift (good 46 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_45 : PLift (good 46 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_46 : PLift (good 46 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_47 : PLift (good 46 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_48 : PLift (good 46 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q46_49 : PLift (good 46 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row46 (i : ℕ) (hi : i < 50) : good 46 i = true := by
  interval_cases i
  · exact q46_0.down
  · exact q46_1.down
  · exact q46_2.down
  · exact q46_3.down
  · exact q46_4.down
  · exact q46_5.down
  · exact q46_6.down
  · exact q46_7.down
  · exact q46_8.down
  · exact q46_9.down
  · exact q46_10.down
  · exact q46_11.down
  · exact q46_12.down
  · exact q46_13.down
  · exact q46_14.down
  · exact q46_15.down
  · exact q46_16.down
  · exact q46_17.down
  · exact q46_18.down
  · exact q46_19.down
  · exact q46_20.down
  · exact q46_21.down
  · exact q46_22.down
  · exact q46_23.down
  · exact q46_24.down
  · exact q46_25.down
  · exact q46_26.down
  · exact q46_27.down
  · exact q46_28.down
  · exact q46_29.down
  · exact q46_30.down
  · exact q46_31.down
  · exact q46_32.down
  · exact q46_33.down
  · exact q46_34.down
  · exact q46_35.down
  · exact q46_36.down
  · exact q46_37.down
  · exact q46_38.down
  · exact q46_39.down
  · exact q46_40.down
  · exact q46_41.down
  · exact q46_42.down
  · exact q46_43.down
  · exact q46_44.down
  · exact q46_45.down
  · exact q46_46.down
  · exact q46_47.down
  · exact q46_48.down
  · exact q46_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_0 : PLift (good 47 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_1 : PLift (good 47 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_2 : PLift (good 47 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_3 : PLift (good 47 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_4 : PLift (good 47 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_5 : PLift (good 47 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_6 : PLift (good 47 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_7 : PLift (good 47 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_8 : PLift (good 47 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_9 : PLift (good 47 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_10 : PLift (good 47 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_11 : PLift (good 47 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_12 : PLift (good 47 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_13 : PLift (good 47 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_14 : PLift (good 47 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_15 : PLift (good 47 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_16 : PLift (good 47 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_17 : PLift (good 47 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_18 : PLift (good 47 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_19 : PLift (good 47 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_20 : PLift (good 47 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_21 : PLift (good 47 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_22 : PLift (good 47 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_23 : PLift (good 47 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_24 : PLift (good 47 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_25 : PLift (good 47 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_26 : PLift (good 47 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_27 : PLift (good 47 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_28 : PLift (good 47 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_29 : PLift (good 47 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_30 : PLift (good 47 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_31 : PLift (good 47 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_32 : PLift (good 47 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_33 : PLift (good 47 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_34 : PLift (good 47 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_35 : PLift (good 47 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_36 : PLift (good 47 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_37 : PLift (good 47 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_38 : PLift (good 47 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_39 : PLift (good 47 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_40 : PLift (good 47 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_41 : PLift (good 47 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_42 : PLift (good 47 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_43 : PLift (good 47 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_44 : PLift (good 47 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_45 : PLift (good 47 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_46 : PLift (good 47 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_47 : PLift (good 47 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_48 : PLift (good 47 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q47_49 : PLift (good 47 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row47 (i : ℕ) (hi : i < 50) : good 47 i = true := by
  interval_cases i
  · exact q47_0.down
  · exact q47_1.down
  · exact q47_2.down
  · exact q47_3.down
  · exact q47_4.down
  · exact q47_5.down
  · exact q47_6.down
  · exact q47_7.down
  · exact q47_8.down
  · exact q47_9.down
  · exact q47_10.down
  · exact q47_11.down
  · exact q47_12.down
  · exact q47_13.down
  · exact q47_14.down
  · exact q47_15.down
  · exact q47_16.down
  · exact q47_17.down
  · exact q47_18.down
  · exact q47_19.down
  · exact q47_20.down
  · exact q47_21.down
  · exact q47_22.down
  · exact q47_23.down
  · exact q47_24.down
  · exact q47_25.down
  · exact q47_26.down
  · exact q47_27.down
  · exact q47_28.down
  · exact q47_29.down
  · exact q47_30.down
  · exact q47_31.down
  · exact q47_32.down
  · exact q47_33.down
  · exact q47_34.down
  · exact q47_35.down
  · exact q47_36.down
  · exact q47_37.down
  · exact q47_38.down
  · exact q47_39.down
  · exact q47_40.down
  · exact q47_41.down
  · exact q47_42.down
  · exact q47_43.down
  · exact q47_44.down
  · exact q47_45.down
  · exact q47_46.down
  · exact q47_47.down
  · exact q47_48.down
  · exact q47_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_0 : PLift (good 48 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_1 : PLift (good 48 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_2 : PLift (good 48 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_3 : PLift (good 48 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_4 : PLift (good 48 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_5 : PLift (good 48 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_6 : PLift (good 48 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_7 : PLift (good 48 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_8 : PLift (good 48 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_9 : PLift (good 48 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_10 : PLift (good 48 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_11 : PLift (good 48 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_12 : PLift (good 48 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_13 : PLift (good 48 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_14 : PLift (good 48 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_15 : PLift (good 48 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_16 : PLift (good 48 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_17 : PLift (good 48 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_18 : PLift (good 48 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_19 : PLift (good 48 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_20 : PLift (good 48 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_21 : PLift (good 48 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_22 : PLift (good 48 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_23 : PLift (good 48 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_24 : PLift (good 48 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_25 : PLift (good 48 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_26 : PLift (good 48 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_27 : PLift (good 48 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_28 : PLift (good 48 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_29 : PLift (good 48 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_30 : PLift (good 48 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_31 : PLift (good 48 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_32 : PLift (good 48 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_33 : PLift (good 48 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_34 : PLift (good 48 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_35 : PLift (good 48 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_36 : PLift (good 48 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_37 : PLift (good 48 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_38 : PLift (good 48 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_39 : PLift (good 48 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_40 : PLift (good 48 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_41 : PLift (good 48 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_42 : PLift (good 48 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_43 : PLift (good 48 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_44 : PLift (good 48 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_45 : PLift (good 48 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_46 : PLift (good 48 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_47 : PLift (good 48 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_48 : PLift (good 48 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q48_49 : PLift (good 48 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row48 (i : ℕ) (hi : i < 50) : good 48 i = true := by
  interval_cases i
  · exact q48_0.down
  · exact q48_1.down
  · exact q48_2.down
  · exact q48_3.down
  · exact q48_4.down
  · exact q48_5.down
  · exact q48_6.down
  · exact q48_7.down
  · exact q48_8.down
  · exact q48_9.down
  · exact q48_10.down
  · exact q48_11.down
  · exact q48_12.down
  · exact q48_13.down
  · exact q48_14.down
  · exact q48_15.down
  · exact q48_16.down
  · exact q48_17.down
  · exact q48_18.down
  · exact q48_19.down
  · exact q48_20.down
  · exact q48_21.down
  · exact q48_22.down
  · exact q48_23.down
  · exact q48_24.down
  · exact q48_25.down
  · exact q48_26.down
  · exact q48_27.down
  · exact q48_28.down
  · exact q48_29.down
  · exact q48_30.down
  · exact q48_31.down
  · exact q48_32.down
  · exact q48_33.down
  · exact q48_34.down
  · exact q48_35.down
  · exact q48_36.down
  · exact q48_37.down
  · exact q48_38.down
  · exact q48_39.down
  · exact q48_40.down
  · exact q48_41.down
  · exact q48_42.down
  · exact q48_43.down
  · exact q48_44.down
  · exact q48_45.down
  · exact q48_46.down
  · exact q48_47.down
  · exact q48_48.down
  · exact q48_49.down

set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_0 : PLift (good 49 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_1 : PLift (good 49 1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_2 : PLift (good 49 2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_3 : PLift (good 49 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_4 : PLift (good 49 4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_5 : PLift (good 49 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_6 : PLift (good 49 6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_7 : PLift (good 49 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_8 : PLift (good 49 8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_9 : PLift (good 49 9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_10 : PLift (good 49 10 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_11 : PLift (good 49 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_12 : PLift (good 49 12 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_13 : PLift (good 49 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_14 : PLift (good 49 14 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_15 : PLift (good 49 15 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_16 : PLift (good 49 16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_17 : PLift (good 49 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_18 : PLift (good 49 18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_19 : PLift (good 49 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_20 : PLift (good 49 20 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_21 : PLift (good 49 21 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_22 : PLift (good 49 22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_23 : PLift (good 49 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_24 : PLift (good 49 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_25 : PLift (good 49 25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_26 : PLift (good 49 26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_27 : PLift (good 49 27 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_28 : PLift (good 49 28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_29 : PLift (good 49 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_30 : PLift (good 49 30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_31 : PLift (good 49 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_32 : PLift (good 49 32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_33 : PLift (good 49 33 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_34 : PLift (good 49 34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_35 : PLift (good 49 35 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_36 : PLift (good 49 36 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_37 : PLift (good 49 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_38 : PLift (good 49 38 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_39 : PLift (good 49 39 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_40 : PLift (good 49 40 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_41 : PLift (good 49 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_42 : PLift (good 49 42 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_43 : PLift (good 49 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_44 : PLift (good 49 44 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_45 : PLift (good 49 45 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_46 : PLift (good 49 46 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_47 : PLift (good 49 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_48 : PLift (good 49 48 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 16000000 in
def q49_49 : PLift (good 49 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 3000000 in
theorem row49 (i : ℕ) (hi : i < 50) : good 49 i = true := by
  interval_cases i
  · exact q49_0.down
  · exact q49_1.down
  · exact q49_2.down
  · exact q49_3.down
  · exact q49_4.down
  · exact q49_5.down
  · exact q49_6.down
  · exact q49_7.down
  · exact q49_8.down
  · exact q49_9.down
  · exact q49_10.down
  · exact q49_11.down
  · exact q49_12.down
  · exact q49_13.down
  · exact q49_14.down
  · exact q49_15.down
  · exact q49_16.down
  · exact q49_17.down
  · exact q49_18.down
  · exact q49_19.down
  · exact q49_20.down
  · exact q49_21.down
  · exact q49_22.down
  · exact q49_23.down
  · exact q49_24.down
  · exact q49_25.down
  · exact q49_26.down
  · exact q49_27.down
  · exact q49_28.down
  · exact q49_29.down
  · exact q49_30.down
  · exact q49_31.down
  · exact q49_32.down
  · exact q49_33.down
  · exact q49_34.down
  · exact q49_35.down
  · exact q49_36.down
  · exact q49_37.down
  · exact q49_38.down
  · exact q49_39.down
  · exact q49_40.down
  · exact q49_41.down
  · exact q49_42.down
  · exact q49_43.down
  · exact q49_44.down
  · exact q49_45.down
  · exact q49_46.down
  · exact q49_47.down
  · exact q49_48.down
  · exact q49_49.down

theorem check_table (r i : ℕ) (hr : r < 50) (hi : i < 50) : good r i = true := by
  interval_cases r
  · exact row0 i hi
  · exact row1 i hi
  · exact row2 i hi
  · exact row3 i hi
  · exact row4 i hi
  · exact row5 i hi
  · exact row6 i hi
  · exact row7 i hi
  · exact row8 i hi
  · exact row9 i hi
  · exact row10 i hi
  · exact row11 i hi
  · exact row12 i hi
  · exact row13 i hi
  · exact row14 i hi
  · exact row15 i hi
  · exact row16 i hi
  · exact row17 i hi
  · exact row18 i hi
  · exact row19 i hi
  · exact row20 i hi
  · exact row21 i hi
  · exact row22 i hi
  · exact row23 i hi
  · exact row24 i hi
  · exact row25 i hi
  · exact row26 i hi
  · exact row27 i hi
  · exact row28 i hi
  · exact row29 i hi
  · exact row30 i hi
  · exact row31 i hi
  · exact row32 i hi
  · exact row33 i hi
  · exact row34 i hi
  · exact row35 i hi
  · exact row36 i hi
  · exact row37 i hi
  · exact row38 i hi
  · exact row39 i hi
  · exact row40 i hi
  · exact row41 i hi
  · exact row42 i hi
  · exact row43 i hi
  · exact row44 i hi
  · exact row45 i hi
  · exact row46 i hi
  · exact row47 i hi
  · exact row48 i hi
  · exact row49 i hi

theorem prime_bound (m : ℕ) (hm : 1000 < m) (hM : m ≤ 1000000) : Bound m := by
  by_cases he : 2 ∣ m
  · exact even_bound m hm he
  let n := (m-1001)/2
  let r := n/10000
  let c := (n/200)%50
  let i := n%200
  have hr : r < 50 := by unfold r n; omega
  have h := check_table r c hr (Nat.mod_lt _ (by decide))
  unfold good at h
  let b := 0 + 50*r + c
  have hN : 32 ∣ width b := dvd_mul_left 32 _
  have hB := check_sound _ _ _ _ hN h i (Nat.mod_lt _ (by decide))
  have em : start b + 2*i = m := by unfold start b r c i n; omega
  rwa [← em]

theorem compare (m : ℕ) :
    ((Icc 1 m).filter fun x => (x^2-x+m).Prime).card ≤ (primeSet m).card := by
  apply card_le_card_of_injOn (fun x => x-1)
  · intro x hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    obtain ⟨hx₁,hxm⟩ := mem_Icc.mp hx
    have e : value m (x-1) = x^2-x+m := by
      unfold value
      rw [Nat.sub_add_cancel hx₁,Nat.sub_mul,one_mul,pow_two]
    exact mem_filter.mpr ⟨mem_range.mpr (show x-1 < m by omega),e.symm ▸ hp⟩
  · intro x hx y hy h
    change x-1 = y-1 at h
    have h1 := (mem_Icc.mp (mem_filter.mp hx).1).1
    have h2 := (mem_Icc.mp (mem_filter.mp hy).1).1
    omega

end QSCount

theorem OMA.solution : OMA.R_oeis_a356756_R1_H2_R1.H1 := by
  intro m hm hM
  exact (Nat.mul_le_mul_left 2 (QSCount.compare m)).trans (QSCount.prime_bound m hm hM)
