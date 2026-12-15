import OMAReductions.R_oeis_a383586_R1_H1_R2

open OMA.S_oeis_a383586 OMA.R_oeis_a383586_R1 OMA.PouringEndpoints

/-
Credit: @sashaMSU. We use perm_ce by @survexman and empty_mono by
@dzako. The witness for 1180 also appears in the earlier search report
by @survexman on the desk.

View a state as (x,y,z,S-x-y-z).  Start with the face x+y+z=S.  A backwards
step reads (x,y,2z), so its fourth entry is the remainder after a legal pour.
Use swaps among the first three coordinates, then exchange one coordinate
with the remainder.  Every operation only has to preserve soundness. Equality
of the final set to the entire simplex certifies the upper bound.

Pack a cube of side 128 as one natural number with a bit at x+128y+16384z.
Each exchange is a sequence of transpositions of binary digits of the index.
For the remainder substitution, reverse the third axis, concatenate four
adjacent words and shift by the two low coordinates and a fixed padding.
The invariant ok says what each set bit proves about its global state.

The closed computations at the end cache intermediate lists as subtypes.
The proof of each cache entry is reflexivity after simplifying arithmetic.
The lower bounds use an independent depth-limited search on single states.
-/

namespace VesselGrid

abbrev Plane := List (List Nat)
abbrev Data := List Plane

def row {α : Type} (f : Nat → α) (j : Nat) : Nat → List α
  | 0 => []
  | n+1 => f j :: row f (j+1) n

def pick {α : Type} (empty : α) : List α → Nat → α
  | [], _ => empty
  | h :: _, 0 => h
  | _ :: xs, n+1 => pick empty xs n

def slab (n x : Nat) (f : Nat → Nat → Nat → Nat) : Plane :=
  row (fun y => row (f x y) 0 (n-x-y)) 0 (n-x)
def read (s : Data) (x y z : Nat) : Nat :=
  pick 0 (pick [] (pick [] s x) y) z

def ones (w : Nat) := (1 <<< w) - 1
def stripe (w s : Nat) := ones w / ((1 <<< s) + 1)

def mover (d m a : Nat) : Nat :=
  a ^^^ (((a ^^^ (a >>> d)) &&& m) ||| (((a ^^^ (a >>> d)) &&& m) <<< d))
def exch (w i j a : Nat) : Nat :=
  mover (j-i) (stripe w j &&& (stripe w i ^^^ ones w)) a
def flipZ (w j a : Nat) : Nat :=
  mover j (stripe w j) a
def fetch (w j k a : Nat) : Nat :=
  (a &&& stripe w j) ||| ((a >>> k) &&& (ones w ^^^ stripe w j))

def turnX (a : Nat) := exch 2097152 64 1048576 (exch 2097152 32 524288 (exch 2097152 16 262144 (exch 2097152 8 131072 (exch 2097152 4 65536 (exch 2097152 2 32768 (exch 2097152 1 16384 (a)))))))
def turnY (a : Nat) := exch 2097152 8192 1048576 (exch 2097152 4096 524288 (exch 2097152 2048 262144 (exch 2097152 1024 131072 (exch 2097152 512 65536 (exch 2097152 256 32768 (exch 2097152 128 16384 (a)))))))
def spin (a : Nat) := exch 2097152 524288 1048576 (exch 2097152 262144 524288 (exch 2097152 131072 262144 (exch 2097152 65536 131072 (exch 2097152 32768 65536 (exch 2097152 16384 32768 (a))))))
def backwards (a : Nat) := flipZ 2097152 1048576 (flipZ 2097152 524288 (flipZ 2097152 262144 (flipZ 2097152 131072 (flipZ 2097152 65536 (flipZ 2097152 32768 (flipZ 2097152 16384 (a)))))))
def slideX (a : Nat) := fetch 6291456 64 1048576 (fetch 6291456 32 524288 (fetch 6291456 16 262144 (fetch 6291456 8 131072 (fetch 6291456 4 65536 (fetch 6291456 2 32768 (fetch 6291456 1 16384 (a)))))))
def slideY (a : Nat) := fetch 6291456 8192 1048576 (fetch 6291456 4096 524288 (fetch 6291456 2048 262144 (fetch 6291456 1024 131072 (fetch 6291456 512 65536 (fetch 6291456 256 32768 (fetch 6291456 128 16384 (a)))))))

def gate : Nat → Nat → Nat
  | 0, _ => 0
  | _+1, v => v

def reverseAt (s : Data) (n i j k : Nat) : Nat :=
  gate (n-(i+j+k)) (backwards (read s i j (n-1-i-j-k)))
def stack (a b c d : Nat) :=
  (a &&& ones 2097152) ||| ((b &&& ones 2097152) <<< 2097152) |||
    ((c &&& ones 2097152) <<< 4194304) ||| (d <<< 6291456)
def reflect (n pad : Nat) (s : Data) (i j k : Nat) : Nat :=
  slideY (slideX ((stack (reverseAt s n i j k) (reverseAt s n i j (k+1))
    (reverseAt s n i j (k+2)) (reverseAt s n i j (k+3))) >>> (pad * 16384))) &&& ones 2097152

def stretch (s : Data) (i j k : Nat) :=
  spin (read s i j (2*k)) &&& ones 1048576 |||
    ((spin (read s i j (2*k+1)) &&& ones 1048576) <<< 1048576)

def close3 (s t : Data) (i j k : Nat) :=
  read s i j k ||| read t i j k ||| turnX (read t k j i) ||| turnY (read t i k j)

def surface (_i _j k : Nat) : Nat :=
  gate (1-k) (ones 16384)
def filled (_i _j _k : Nat) : Nat := ones 2097152
def baseGrid (n : Nat) (f : Nat → Nat → Nat → Nat) : Data := row (fun x => slab n x f) 0 n


theorem on_bits (w i : ℕ) : (ones w).testBit i = decide (i < w) := by
  simp [ones, Nat.shiftLeft_eq]

theorem stripes (s w : ℕ) (hs : 0 < s) (hw : 2*s ∣ w) (i : ℕ) :
    (stripe w s).testBit i = decide (i < w ∧ i / s % 2 = 0) := by
  obtain ⟨k, rfl⟩ := hw
  have inv (l : ℕ) :
      2 ^ (2*s*l) = (2^s+1) * stripe (2*s*l) s + 1 := by
    have hex : ∃ t : ℕ, 2 ^ (2*s*l) = (2^s+1)*t + 1 := by
      induction l with
      | zero => exact ⟨0, by simp⟩
      | succ l ih =>
        obtain ⟨t, ht⟩ := ih
        refine ⟨2^(2*s)*t + (2^s-1), ?_⟩
        rw [Nat.mul_succ, pow_add, ht, mul_comm 2 s, pow_mul]
        have h1 : 1 ≤ (2:ℕ)^s := Nat.one_le_pow _ _ (by decide)
        generalize 2^s = v at *
        obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le h1
        rw [hz, Nat.add_sub_cancel_left]
        ring
    obtain ⟨t, ht⟩ := hex
    unfold stripe ones
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul, ht, Nat.add_sub_cancel,
      Nat.mul_div_cancel_left _ (by positivity)]
  induction k generalizing i with
  | zero => simp [stripe, ones]
  | succ k ih =>
    have step : stripe (2*s*(k+1)) s = 2^(2*s)*stripe (2*s*k) s + (2^s-1) := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^s + 1 by positivity)
      have h := inv (k+1)
      rw [Nat.mul_succ, pow_add, inv k] at h
      have hh : (2^s+1) * (2^s-1) + 1 = (2:ℕ)^(2*s) := by
        rw [mul_comm 2 s, pow_mul]
        have hv : 1 ≤ (2:ℕ)^s := Nat.one_le_pow _ _ (by decide)
        generalize 2^s = v at *
        obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hv
        rw [hz, Nat.add_sub_cancel_left]
        ring
      rw [Nat.mul_succ]
      nlinarith only [h, hh]
    have sml : (2:ℕ)^s - 1 < 2^(2*s) := by
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show s ≤ 2*s by omega)
      have : 0 < (2:ℕ)^s := by positivity
      omega
    rw [step, Nat.testBit_two_pow_mul_add _ sml, Nat.mul_succ]
    split
    · rename_i h
      rw [Nat.testBit_two_pow_sub_one]
      have h2 : i / s < 2 := (Nat.div_lt_iff_lt_mul hs).mpr h
      by_cases hi : i < s
      · simp [hi, Nat.div_eq_of_lt hi, show i < 2*s*k+2*s by omega]
      · have : i/s = 1 := by have := (Nat.le_div_iff_mul_le hs).2 (show 1*s ≤ i by omega); omega
        simp [this, hi]
    · rename_i h
      rw [ih]
      have div : i / s = (i-2*s)/s + 2 := by
        rw [← Nat.add_mul_div_left _ 2 hs]
        congr 1
        omega
      rw [div, Nat.add_mod_right]
      simp only [decide_eq_decide]
      omega

-- An exchange uses an exclusive-or at both ends of each disjoint pair.
def route (P : ℕ → Prop) (d i j : ℕ) : Prop :=
  (P i → ¬ (d ≤ i ∧ P (i-d)) ∧ j = i+d) ∧
  (d ≤ i ∧ P (i-d) → j = i-d) ∧
  (¬ P i → ¬ (d ≤ i ∧ P (i-d)) → j = i)

theorem readMover (d m a i j : ℕ) (P : ℕ → Prop)
    (hp : ∀ t, m.testBit t = true ↔ P t) (h : route P d i j) :
    (mover d m a).testBit i = a.testBit j := by
  let v := (a ^^^ (a >>> d)) &&& m
  have vbit (t : ℕ) : v.testBit t =
      ((a.testBit t ^^ a.testBit (t+d)) && m.testBit t) := by
    simp only [v,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,add_comm t d]
  change (a ^^^ (v ||| (v <<< d))).testBit i = _
  rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft, vbit, vbit]
  by_cases left : P i
  · have hh := h.1 left
    have hr : (decide (i ≥ d) && m.testBit (i-d)) = false := by
      rw [Bool.eq_false_iff, Ne, Bool.and_eq_true, decide_eq_true_eq, hp]
      exact hh.1
    rw [hh.2, (hp i).mpr left]
    cases ha : a.testBit i <;> cases hb : a.testBit (i+d) <;> revert hr <;> 
      cases decide (i ≥ d) <;> cases m.testBit (i-d) <;> simp
  · have hm : m.testBit i = false := Bool.eq_false_iff.mpr (mt (hp i).mp left)
    rw [hm]
    by_cases right : d ≤ i ∧ P (i-d)
    · rw [h.2.1 right, (hp _).mpr right.2, Nat.sub_add_cancel right.1]
      simp only [show decide (i ≥ d) = true from decide_eq_true right.1]
      cases a.testBit i <;> cases a.testBit (i-d) <;> simp
    · rw [h.2.2 left right]
      by_cases hi : d ≤ i
      · have ht : m.testBit (i-d) = false :=
          Bool.eq_false_iff.mpr fun h0 => right ⟨hi, (hp _).mp h0⟩
        simp [ht]
      · simp [show ¬i ≥ d from hi]

theorem readExch (w u v a i j : ℕ)
    (hu : 0 < u) (hv : 0 < v) (hw : 2*u ∣ w) (hw' : 2*v ∣ w)
    (h : route (fun t => t < w ∧ t/v%2 = 0 ∧ t/u%2 = 1) (v-u) i j) :
    (exch w u v a).testBit i = a.testBit j := by
  apply readMover _ _ _ _ _ _ _ h
  intro t
  rw [Nat.testBit_and, Nat.testBit_xor, stripes _ _ hu hw, stripes _ _ hv hw', on_bits]
  by_cases ht : t < w
  · simp [ht]
  · simp [ht]

theorem readFlip (w v a i j : ℕ) (hv : 0 < v) (hw : 2*v ∣ w)
    (h : route (fun t => t < w ∧ t/v%2 = 0) v i j) :
    (flipZ w v a).testBit i = a.testBit j := by
  apply readMover _ _ _ _ _ _ _ h
  simp [stripes _ _ hv hw]

theorem readFetch (w u v a i j : ℕ) (hu : 0 < u) (hw : 2*u ∣ w)
    (h : i < w ∧ (i/u%2 = 0 → j = i) ∧ (i/u%2 = 1 → j = i+v)) :
    (fetch w u v a).testBit i = a.testBit j := by
  unfold fetch
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor,
    Nat.testBit_shiftRight, stripes _ _ hu hw, on_bits, add_comm v]
  rcases Nat.mod_two_eq_zero_or_one (i/u) with h0 | h1
  · simp [h.1,h0,h.2.1 h0]
  · simp [h.1,h1,h.2.2 h1]


theorem lowPair (u v t : ℕ) (hu : 0 < u) (hv : u < v) (hd : 2*u ∣ v)
    (hl : t / u % 2 = 1) :
    (t+(v-u))/u%2 = 0 ∧ (t+(v-u))/v = t/v + 1 := by
  obtain ⟨k, hk⟩ := hd
  have vform : v = u * (2*k) := by rw [hk]; ring
  have vv : 0 < v := by omega
  constructor
  · have eq : t+(v-u)+u = t+u*(2*k) := by rw [← vform]; omega
    have e := congrArg (fun z => z / u) eq
    rw [Nat.add_mul_div_left _ _ hu, Nat.add_div_right _ hu] at e
    omega
  · have hv' : u ≤ t%v := by
      by_contra! h
      have hh := Nat.mod_add_div t v
      rw [vform, mul_assoc] at hh
      have hq := congrArg (fun z => z/u) hh
      rw [Nat.add_mul_div_left _ _ hu] at hq
      rw [← vform, Nat.div_eq_of_lt h] at hq
      rw [mul_assoc] at hq
      omega
    have e : t+(v-u) = t%v-u+v*(t/v+1) := by
      rw [Nat.mul_succ]
      have := Nat.mod_add_div t v
      omega
    rw [e, Nat.add_mul_div_left _ _ vv, Nat.div_eq_of_lt (by have := Nat.mod_lt t vv; omega), zero_add]

theorem swapRoute (u v i j w : ℕ) (hu : 0 < u) (hv : u < v) (hd : 2*u ∣ v)
    (hi : i < w) (hj : j < w)
    (h : i + (v-u)*(i/u%2) = j + (v-u)*(i/v%2))
    (h1 : j/u%2 = i/v%2) (h2 : j/v%2 = i/u%2) :
    route (fun t => t < w ∧ t/v%2 = 0 ∧ t/u%2 = 1) (v-u) i j := by
  have rev (a : v-u ≤ i ∧ (i-(v-u) < w ∧ (i-(v-u))/v%2 = 0 ∧ (i-(v-u))/u%2 = 1)) :
      i/u%2 = 0 ∧ i/v%2 = 1 := by
    have hm := lowPair u v _ hu hv hd a.2.2.2
    rw [Nat.sub_add_cancel a.1] at hm
    omega
  unfold route
  refine ⟨?_,?_,?_⟩
  · intro hm
    simp [hm.2.2, hm.2.1] at h
    exact ⟨fun hrev => by have := rev hrev; omega, h.symm⟩
  · intro hm
    obtain ⟨a,b⟩ := rev hm
    simp [a,b] at h
    omega
  · intro hn hr
    rcases Nat.mod_two_eq_zero_or_one (i/u) with ha|ha <;>
      rcases Nat.mod_two_eq_zero_or_one (i/v) with hb|hb <;> simp [ha,hb] at h
    · exact h.symm
    · exfalso
      apply hr
      rw [show i - (v-u) = j by omega]
      exact ⟨by omega,hj,h2.trans ha,h1.trans hb⟩
    · exact (hn ⟨hi,hb,ha⟩).elim
    · exact h.symm

theorem ndigit (s i b q : ℕ) (_hs : 0 < s) (hb : b < 2)
    (h : s*(2*q+b) ≤ i ∧ i < s*(2*q+b+1)) : i/s%2 = b := by
  have hh : i/s = 2*q+b := by
    apply Nat.div_eq_of_lt_le
    · rw [mul_comm]; exact h.1
    · rw [mul_comm]; exact h.2
  rw [hh]
  omega

theorem modHalf (x r : ℕ) : x/r%2 = x/r - 2*(x/(2*r)) := by
  rw [mul_comm 2 r, ← Nat.div_div_eq_div_mul]
  omega


theorem stepRoute (u v i j w p q r s a b : ℕ) (hu : 0 < u) (hv : u < v) (hd : 2*u ∣ v)
    (ha : a < 2) (hb : b < 2)
    (h : i < w ∧ j < w ∧ i + (v-u)*a = j + (v-u)*b ∧
       (u*(2*p+a) ≤ i ∧ i < u*(2*p+a+1)) ∧ (v*(2*q+b) ≤ i ∧ i < v*(2*q+b+1)) ∧
       (u*(2*r+b) ≤ j ∧ j < u*(2*r+b+1)) ∧ (v*(2*s+a) ≤ j ∧ j < v*(2*s+a+1))) :
    route (fun t => t < w ∧ t/v%2 = 0 ∧ t/u%2 = 1) (v-u) i j := by
  obtain ⟨hi,hj,he,hp,hq,hr,hs⟩ := h
  have lu := ndigit _ _ _ _ hu ha hp
  have lv := ndigit _ _ _ _ (by omega) hb hq
  have ru := ndigit _ _ _ _ hu hb hr
  have rv := ndigit _ _ _ _ (by omega) ha hs
  exact swapRoute _ _ _ _ _ hu hv hd hi hj (by rw [lu,lv]; exact he)
    (ru.trans lv.symm) (rv.trans lu.symm)
set_option maxHeartbeats 2400000 in
theorem atturnX (a x y z : ℕ) (hx : x < 128) (hy : y < 128) (hz : z < 128) :
    (turnX a).testBit ((x) + 128*(y) + 16384*(z)) = a.testBit ((z) + 128*(y) + 16384*(x)) := by
  unfold turnX
  refine Eq.trans (readExch _  _  _  _  _ ((x % 64 + z / 64 * 64) + 128*(y) + 16384*(z % 64 + x / 64 * 64)) (by decide) (by decide) (by decide) (by decide) ?_) ?_
  · refine stepRoute _ _ _ _ _ (z/128 + 1 * y + 128 * z) (x/128) (z/128 + 1 * y + 128 * (z % 64 + x / 64 * 64)) (x/128) (x/64%2) (z/64%2) (by decide) (by decide) (by decide) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ?_
    rw [modHalf, modHalf]
    omega
  refine Eq.trans (readExch _  _  _  _  _ ((x % 32 + z / 32 * 32) + 128*(y) + 16384*(z % 32 + x / 32 * 32)) (by decide) (by decide) (by decide) (by decide) ?_) ?_
  · refine stepRoute _ _ _ _ _ (z/64 + 2 * y + 256 * (z % 64 + x / 64 * 64)) (x/64) (z/64 + 2 * y + 256 * (z % 32 + x / 32 * 32)) (x/64) (x/32%2) (z/32%2) (by decide) (by decide) (by decide) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ?_
    rw [modHalf, modHalf]
    omega
  refine Eq.trans (readExch _  _  _  _  _ ((x % 16 + z / 16 * 16) + 128*(y) + 16384*(z % 16 + x / 16 * 16)) (by decide) (by decide) (by decide) (by decide) ?_) ?_
  · refine stepRoute _ _ _ _ _ (z/32 + 4 * y + 512 * (z % 32 + x / 32 * 32)) (x/32) (z/32 + 4 * y + 512 * (z % 16 + x / 16 * 16)) (x/32) (x/16%2) (z/16%2) (by decide) (by decide) (by decide) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ?_
    rw [modHalf, modHalf]
    omega
  refine Eq.trans (readExch _  _  _  _  _ ((x % 8 + z / 8 * 8) + 128*(y) + 16384*(z % 8 + x / 8 * 8)) (by decide) (by decide) (by decide) (by decide) ?_) ?_
  · refine stepRoute _ _ _ _ _ (z/16 + 8 * y + 1024 * (z % 16 + x / 16 * 16)) (x/16) (z/16 + 8 * y + 1024 * (z % 8 + x / 8 * 8)) (x/16) (x/8%2) (z/8%2) (by decide) (by decide) (by decide) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ?_
    rw [modHalf, modHalf]
    omega
  refine Eq.trans (readExch _  _  _  _  _ ((x % 4 + z / 4 * 4) + 128*(y) + 16384*(z % 4 + x / 4 * 4)) (by decide) (by decide) (by decide) (by decide) ?_) ?_
  · refine stepRoute _ _ _ _ _ (z/8 + 16 * y + 2048 * (z % 8 + x / 8 * 8)) (x/8) (z/8 + 16 * y + 2048 * (z % 4 + x / 4 * 4)) (x/8) (x/4%2) (z/4%2) (by decide) (by decide) (by decide) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ?_
    rw [modHalf, modHalf]
    omega
  refine Eq.trans (readExch _  _  _  _  _ ((x % 2 + z / 2 * 2) + 128*(y) + 16384*(z % 2 + x / 2 * 2)) (by decide) (by decide) (by decide) (by decide) ?_) ?_
  · refine stepRoute _ _ _ _ _ (z/4 + 32 * y + 4096 * (z % 4 + x / 4 * 4)) (x/4) (z/4 + 32 * y + 4096 * (z % 2 + x / 2 * 2)) (x/4) (x/2%2) (z/2%2) (by decide) (by decide) (by decide) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ?_
    rw [modHalf, modHalf]
    omega
  refine readExch _  _  _  _  _ ((z) + 128*(y) + 16384*(x)) (by decide) (by decide) (by decide) (by decide) ?_
  refine stepRoute _ _ _ _ _ (z/2 + 64 * y + 8192 * (z % 2 + x / 2 * 2)) (x/2) (z/2 + 64 * y + 8192 * x) (x/2) (x/1%2) (z/1%2) (by decide) (by decide) (by decide) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ?_
  rw [modHalf, modHalf]
  omega

set_option maxHeartbeats 2400000 in
theorem atturnY (a x y z : ℕ) (hx : x < 128) (hy : y < 128) (hz : z < 128) :
    (turnY a).testBit ((x) + 128*(y) + 16384*(z)) = a.testBit ((x) + 128*(z) + 16384*(y)) := by
  unfold turnY
  refine Eq.trans (readExch _  _  _  _  _ ((x) + 128*(y % 64 + z / 64 * 64) + 16384*(z % 64 + y / 64 * 64)) (by decide) (by decide) (by decide) (by decide) ?_) ?_
  · refine stepRoute _ _ _ _ _ (z/128 + 1 * z) (y/128) (z/128 + 1 * (z % 64 + y / 64 * 64)) (y/128) (y/64%2) (z/64%2) (by decide) (by decide) (by decide) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ?_
    rw [modHalf, modHalf]
    omega
  refine Eq.trans (readExch _  _  _  _  _ ((x) + 128*(y % 32 + z / 32 * 32) + 16384*(z % 32 + y / 32 * 32)) (by decide) (by decide) (by decide) (by decide) ?_) ?_
  · refine stepRoute _ _ _ _ _ (z/64 + 2 * (z % 64 + y / 64 * 64)) (y/64) (z/64 + 2 * (z % 32 + y / 32 * 32)) (y/64) (y/32%2) (z/32%2) (by decide) (by decide) (by decide) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ?_
    rw [modHalf, modHalf]
    omega
  refine Eq.trans (readExch _  _  _  _  _ ((x) + 128*(y % 16 + z / 16 * 16) + 16384*(z % 16 + y / 16 * 16)) (by decide) (by decide) (by decide) (by decide) ?_) ?_
  · refine stepRoute _ _ _ _ _ (z/32 + 4 * (z % 32 + y / 32 * 32)) (y/32) (z/32 + 4 * (z % 16 + y / 16 * 16)) (y/32) (y/16%2) (z/16%2) (by decide) (by decide) (by decide) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ?_
    rw [modHalf, modHalf]
    omega
  refine Eq.trans (readExch _  _  _  _  _ ((x) + 128*(y % 8 + z / 8 * 8) + 16384*(z % 8 + y / 8 * 8)) (by decide) (by decide) (by decide) (by decide) ?_) ?_
  · refine stepRoute _ _ _ _ _ (z/16 + 8 * (z % 16 + y / 16 * 16)) (y/16) (z/16 + 8 * (z % 8 + y / 8 * 8)) (y/16) (y/8%2) (z/8%2) (by decide) (by decide) (by decide) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ?_
    rw [modHalf, modHalf]
    omega
  refine Eq.trans (readExch _  _  _  _  _ ((x) + 128*(y % 4 + z / 4 * 4) + 16384*(z % 4 + y / 4 * 4)) (by decide) (by decide) (by decide) (by decide) ?_) ?_
  · refine stepRoute _ _ _ _ _ (z/8 + 16 * (z % 8 + y / 8 * 8)) (y/8) (z/8 + 16 * (z % 4 + y / 4 * 4)) (y/8) (y/4%2) (z/4%2) (by decide) (by decide) (by decide) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ?_
    rw [modHalf, modHalf]
    omega
  refine Eq.trans (readExch _  _  _  _  _ ((x) + 128*(y % 2 + z / 2 * 2) + 16384*(z % 2 + y / 2 * 2)) (by decide) (by decide) (by decide) (by decide) ?_) ?_
  · refine stepRoute _ _ _ _ _ (z/4 + 32 * (z % 4 + y / 4 * 4)) (y/4) (z/4 + 32 * (z % 2 + y / 2 * 2)) (y/4) (y/2%2) (z/2%2) (by decide) (by decide) (by decide) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ?_
    rw [modHalf, modHalf]
    omega
  refine readExch _  _  _  _  _ ((x) + 128*(z) + 16384*(y)) (by decide) (by decide) (by decide) (by decide) ?_
  refine stepRoute _ _ _ _ _ (z/2 + 64 * (z % 2 + y / 2 * 2)) (y/2) (z/2 + 64 * y) (y/2) (y/1%2) (z/1%2) (by decide) (by decide) (by decide) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ?_
  rw [modHalf, modHalf]
  omega



theorem halves (x r : ℕ) :
    x / r = 2*(x/(2*r)) ∨ x/r = 2*(x/(2*r)) + 1 := by
  rw [mul_comm 2 r, ← Nat.div_div_eq_div_mul]
  omega

set_option maxHeartbeats 2400000 in
theorem atspin (a x y z : ℕ) (hx : x < 128) (hy : y < 128) (hz : z < 128) :
    (spin a).testBit ((x) + 128*(y) + 16384*(z)) = a.testBit ((x) + 128*(y) + 16384*(2*(z%64)+z/64)) := by
  unfold spin
  refine Eq.trans (readExch _  _  _  _  _ ((x) + 128*(y) + 16384*(z % 32 + 2 * (z % 64 / 32) * 32 + z / 64 * 32)) (by decide) (by decide) (by decide) (by decide) ?_) ?_
  · unfold route; rcases halves z 32 with hz|hz <;> omega
  refine Eq.trans (readExch _  _  _  _  _ ((x) + 128*(y) + 16384*(z % 16 + 2 * (z % 64 / 16) * 16 + z / 64 * 16)) (by decide) (by decide) (by decide) (by decide) ?_) ?_
  · unfold route; rcases halves z 16 with hz|hz <;> omega
  refine Eq.trans (readExch _  _  _  _  _ ((x) + 128*(y) + 16384*(z % 8 + 2 * (z % 64 / 8) * 8 + z / 64 * 8)) (by decide) (by decide) (by decide) (by decide) ?_) ?_
  · unfold route; rcases halves z 8 with hz|hz <;> omega
  refine Eq.trans (readExch _  _  _  _  _ ((x) + 128*(y) + 16384*(z % 4 + 2 * (z % 64 / 4) * 4 + z / 64 * 4)) (by decide) (by decide) (by decide) (by decide) ?_) ?_
  · unfold route; rcases halves z 4 with hz|hz <;> omega
  refine Eq.trans (readExch _  _  _  _  _ ((x) + 128*(y) + 16384*(z % 2 + 2 * (z % 64 / 2) * 2 + z / 64 * 2)) (by decide) (by decide) (by decide) (by decide) ?_) ?_
  · unfold route; rcases halves z 2 with hz|hz <;> omega
  refine readExch _  _  _  _  _ ((x) + 128*(y) + 16384*(2*(z%64)+z/64)) (by decide) (by decide) (by decide) (by decide) ?_
  unfold route; rcases halves z 1 with hz|hz <;> omega

set_option maxHeartbeats 2400000 in
theorem atbackwards (a x y z : ℕ) (hx : x < 128) (hy : y < 128) (hz : z < 128) :
    (backwards a).testBit ((x) + 128*(y) + 16384*(z)) = a.testBit ((x) + 128*(y) + 16384*(127-z)) := by
  unfold backwards
  refine Eq.trans (readFlip _  _  _  _ ((x) + 128*(y) + 16384*(z % 64 + (127 / 64 - z / 64) * 64)) (by decide) (by decide) ?_) ?_
  · unfold route; omega
  refine Eq.trans (readFlip _  _  _  _ ((x) + 128*(y) + 16384*(z % 32 + (127 / 32 - z / 32) * 32)) (by decide) (by decide) ?_) ?_
  · unfold route; rcases halves z 32 with hz|hz <;> omega
  refine Eq.trans (readFlip _  _  _  _ ((x) + 128*(y) + 16384*(z % 16 + (127 / 16 - z / 16) * 16)) (by decide) (by decide) ?_) ?_
  · unfold route; rcases halves z 16 with hz|hz <;> omega
  refine Eq.trans (readFlip _  _  _  _ ((x) + 128*(y) + 16384*(z % 8 + (127 / 8 - z / 8) * 8)) (by decide) (by decide) ?_) ?_
  · unfold route; rcases halves z 8 with hz|hz <;> omega
  refine Eq.trans (readFlip _  _  _  _ ((x) + 128*(y) + 16384*(z % 4 + (127 / 4 - z / 4) * 4)) (by decide) (by decide) ?_) ?_
  · unfold route; rcases halves z 4 with hz|hz <;> omega
  refine Eq.trans (readFlip _  _  _  _ ((x) + 128*(y) + 16384*(z % 2 + (127 / 2 - z / 2) * 2)) (by decide) (by decide) ?_) ?_
  · unfold route; rcases halves z 2 with hz|hz <;> omega
  refine readFlip _  _  _  _ ((x) + 128*(y) + 16384*(127-z)) (by decide) (by decide) ?_
  unfold route; rcases halves z 1 with hz|hz <;> omega

set_option maxHeartbeats 2400000 in
theorem atslideX (a x y z : ℕ) (hx : x < 128) (hy : y < 128) (hz : z < 256) :
    (slideX a).testBit ((x) + 128*(y) + 16384*(z)) = a.testBit ((x) + 128*(y) + 16384*(z+x)) := by
  unfold slideX
  refine Eq.trans (readFetch _  _  _  _  _ ((x) + 128*(y) + 16384*(z + x / 64 * 64)) (by decide) (by decide) ?_) ?_
  · have ht := ndigit 64 (x+128*y+16384*z) (x/64%2) (x/128 + 1 * y + 128 * z) (by decide) (Nat.mod_lt _ (by decide)) (by rw [modHalf]; omega)
    rw [ht,modHalf]
    omega
  refine Eq.trans (readFetch _  _  _  _  _ ((x) + 128*(y) + 16384*(z + x / 32 * 32)) (by decide) (by decide) ?_) ?_
  · have ht := ndigit 32 (x+128*y+16384*(z + x/64 * 64)) (x/32%2) (x/64 + 2 * y + 256 * (z + x/64 * 64)) (by decide) (Nat.mod_lt _ (by decide)) (by rw [modHalf]; omega)
    rw [ht,modHalf]
    omega
  refine Eq.trans (readFetch _  _  _  _  _ ((x) + 128*(y) + 16384*(z + x / 16 * 16)) (by decide) (by decide) ?_) ?_
  · have ht := ndigit 16 (x+128*y+16384*(z + x/32 * 32)) (x/16%2) (x/32 + 4 * y + 512 * (z + x/32 * 32)) (by decide) (Nat.mod_lt _ (by decide)) (by rw [modHalf]; omega)
    rw [ht,modHalf]
    omega
  refine Eq.trans (readFetch _  _  _  _  _ ((x) + 128*(y) + 16384*(z + x / 8 * 8)) (by decide) (by decide) ?_) ?_
  · have ht := ndigit 8 (x+128*y+16384*(z + x/16 * 16)) (x/8%2) (x/16 + 8 * y + 1024 * (z + x/16 * 16)) (by decide) (Nat.mod_lt _ (by decide)) (by rw [modHalf]; omega)
    rw [ht,modHalf]
    omega
  refine Eq.trans (readFetch _  _  _  _  _ ((x) + 128*(y) + 16384*(z + x / 4 * 4)) (by decide) (by decide) ?_) ?_
  · have ht := ndigit 4 (x+128*y+16384*(z + x/8 * 8)) (x/4%2) (x/8 + 16 * y + 2048 * (z + x/8 * 8)) (by decide) (Nat.mod_lt _ (by decide)) (by rw [modHalf]; omega)
    rw [ht,modHalf]
    omega
  refine Eq.trans (readFetch _  _  _  _  _ ((x) + 128*(y) + 16384*(z + x / 2 * 2)) (by decide) (by decide) ?_) ?_
  · have ht := ndigit 2 (x+128*y+16384*(z + x/4 * 4)) (x/2%2) (x/4 + 32 * y + 4096 * (z + x/4 * 4)) (by decide) (Nat.mod_lt _ (by decide)) (by rw [modHalf]; omega)
    rw [ht,modHalf]
    omega
  refine readFetch _  _  _  _  _ ((x) + 128*(y) + 16384*(z+x)) (by decide) (by decide) ?_
  have ht := ndigit 1 (x+128*y+16384*(z + x/2 * 2)) (x/1%2) (x/2 + 64 * y + 8192 * (z + x/2 * 2)) (by decide) (Nat.mod_lt _ (by decide)) (by rw [modHalf]; omega)
  rw [ht,modHalf]
  omega

set_option maxHeartbeats 2400000 in
theorem atslideY (a x y z : ℕ) (hx : x < 128) (hy : y < 128) (hz : z < 256) :
    (slideY a).testBit ((x) + 128*(y) + 16384*(z)) = a.testBit ((x) + 128*(y) + 16384*(z+y)) := by
  unfold slideY
  refine Eq.trans (readFetch _  _  _  _  _ ((x) + 128*(y) + 16384*(z + y / 64 * 64)) (by decide) (by decide) ?_) ?_
  · have ht := ndigit 8192 (x+128*y+16384*z) (y/64%2) (y/128 + 1 * z) (by decide) (Nat.mod_lt _ (by decide)) (by rw [modHalf]; omega)
    rw [ht,modHalf]
    omega
  refine Eq.trans (readFetch _  _  _  _  _ ((x) + 128*(y) + 16384*(z + y / 32 * 32)) (by decide) (by decide) ?_) ?_
  · have ht := ndigit 4096 (x+128*y+16384*(z + y/64 * 64)) (y/32%2) (y/64 + 2 * (z + y/64 * 64)) (by decide) (Nat.mod_lt _ (by decide)) (by rw [modHalf]; omega)
    rw [ht,modHalf]
    omega
  refine Eq.trans (readFetch _  _  _  _  _ ((x) + 128*(y) + 16384*(z + y / 16 * 16)) (by decide) (by decide) ?_) ?_
  · have ht := ndigit 2048 (x+128*y+16384*(z + y/32 * 32)) (y/16%2) (y/32 + 4 * (z + y/32 * 32)) (by decide) (Nat.mod_lt _ (by decide)) (by rw [modHalf]; omega)
    rw [ht,modHalf]
    omega
  refine Eq.trans (readFetch _  _  _  _  _ ((x) + 128*(y) + 16384*(z + y / 8 * 8)) (by decide) (by decide) ?_) ?_
  · have ht := ndigit 1024 (x+128*y+16384*(z + y/16 * 16)) (y/8%2) (y/16 + 8 * (z + y/16 * 16)) (by decide) (Nat.mod_lt _ (by decide)) (by rw [modHalf]; omega)
    rw [ht,modHalf]
    omega
  refine Eq.trans (readFetch _  _  _  _  _ ((x) + 128*(y) + 16384*(z + y / 4 * 4)) (by decide) (by decide) ?_) ?_
  · have ht := ndigit 512 (x+128*y+16384*(z + y/8 * 8)) (y/4%2) (y/8 + 16 * (z + y/8 * 8)) (by decide) (Nat.mod_lt _ (by decide)) (by rw [modHalf]; omega)
    rw [ht,modHalf]
    omega
  refine Eq.trans (readFetch _  _  _  _  _ ((x) + 128*(y) + 16384*(z + y / 2 * 2)) (by decide) (by decide) ?_) ?_
  · have ht := ndigit 256 (x+128*y+16384*(z + y/4 * 4)) (y/2%2) (y/4 + 32 * (z + y/4 * 4)) (by decide) (Nat.mod_lt _ (by decide)) (by rw [modHalf]; omega)
    rw [ht,modHalf]
    omega
  refine readFetch _  _  _  _  _ ((x) + 128*(y) + 16384*(z+y)) (by decide) (by decide) ?_
  have ht := ndigit 128 (x+128*y+16384*(z + y/2 * 2)) (y/1%2) (y/2 + 64 * (z + y/2 * 2)) (by decide) (Nat.mod_lt _ (by decide)) (by rw [modHalf]; omega)
  rw [ht,modHalf]
  omega


theorem picked {α : Type} (e : α) (f : ℕ → α) (i n k : ℕ) :
    pick e (row f i n) k = if k < n then f (i+k) else e := by
  induction n generalizing i k with
  | zero => simp [row, pick]
  | succ n ih =>
    cases k with
    | zero => simp [row, pick]
    | succ k =>
      simp only [row, pick, ih, Nat.succ_lt_succ_iff, show i+1+k = i + k.succ by omega]

theorem atGrid (n : ℕ) (f : ℕ → ℕ → ℕ → ℕ) (i j k : ℕ) :
    read (baseGrid n f) i j k = if i+j+k < n then f i j k else 0 := by
  unfold baseGrid read
  rw [picked]
  split
  · rw [zero_add, slab, picked]
    split
    · rw [zero_add, picked, zero_add]
      split <;> split <;> first | rfl | omega
    · simp [pick,show ¬i+j+k < n by omega]
  · simp [pick,show ¬i+j+k < n by omega]

def atPos (a x y z : ℕ) : Prop := a.testBit (x+128*y+16384*z) = true
def ok (s : Data) (P : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ (i j k x y z : ℕ), x < 128 → y < 128 → z < 128 →
    atPos (read s i j k) x y z → P (128*i+x) (128*j+y) (128*k+z)

theorem atGridPos (n : ℕ) (f : ℕ → ℕ → ℕ → ℕ) (i j k x y z : ℕ) :
    atPos (read (baseGrid n f) i j k) x y z ↔
      i+j+k < n ∧ atPos (f i j k) x y z := by
  rw [atGrid]
  split <;> simp_all [atPos]

theorem okGrid (n : ℕ) (f : ℕ → ℕ → ℕ → ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (h : ∀ i j k x y z : ℕ, x < 128 → y < 128 → z < 128 →
      atPos (f i j k) x y z → P (128*i+x) (128*j+y) (128*k+z)) :
    ok (baseGrid n f) P := by
  intro i j k x y z hx hy hz ha
  exact h i j k x y z hx hy hz ((atGridPos ..).mp ha).2


-- The fourth word accommodates the padding when S+1 is not divisible by 128.
theorem atStack (f : ℕ → ℕ) (x y z : ℕ) (hx : x < 128) (hy : y < 128) (hz : z < 512) :
    atPos (stack (f 0) (f 1) (f 2) (f 3)) x y z ↔ atPos (f (z/128)) x y (z%128) := by
  let i := x+128*y+16384*z
  unfold atPos stack
  simp only [Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_and,on_bits,
    Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  generalize he : x+128*y+16384*z = w
  rw [show w = i from he.symm]
  rcases (show z / 128 = 0 ∨ z / 128 = 1 ∨ z / 128 = 2 ∨ z / 128 = 3 by omega) with h|h|h|h
  · rw [h, show z%128 = z by omega]
    simp only [show i < 2097152 by unfold i; omega,
      show ¬ i ≥ 2097152 by unfold i; omega, show ¬ i ≥ 4194304 by unfold i; omega,
      show ¬ i ≥ 6291456 by unfold i; omega, and_true, false_and, or_false]
    rfl
  · have hh : i-2097152 = x+128*y+16384*(z%128) := by unfold i; omega
    rw [h,← hh]
    simp only [show ¬i < 2097152 by unfold i; omega, show i ≥ 2097152 by unfold i; omega,
      show i-2097152 < 2097152 by unfold i; omega,
      show ¬ i ≥ 4194304 by unfold i; omega, show ¬ i ≥ 6291456 by unfold i; omega,
      and_false,false_and,true_and,and_true,false_or,or_false]
  · have hh : i-4194304 = x+128*y+16384*(z%128) := by unfold i; omega
    rw [h,← hh]
    simp only [show ¬i < 2097152 by unfold i; omega, show ¬i-2097152 < 2097152 by unfold i; omega,
      show i ≥ 4194304 by unfold i; omega, show i-4194304 < 2097152 by unfold i; omega,
      show ¬ i ≥ 6291456 by unfold i; omega, and_false,false_and,true_and,and_true,false_or,or_false]
  · have hh : i-6291456 = x+128*y+16384*(z%128) := by unfold i; omega
    rw [h,← hh]
    simp only [show ¬i < 2097152 by unfold i; omega, show ¬i-2097152 < 2097152 by unfold i; omega,
      show ¬i-4194304 < 2097152 by unfold i; omega, show i ≥ 6291456 by unfold i; omega,
      and_false,true_and,false_or]

theorem revPos (s : Data) (n i j k x y z : ℕ) (hx : x < 128) (hy : y < 128) (hz : z < 128) :
    atPos (reverseAt s n i j k) x y z ↔ i+j+k < n ∧
      atPos (read s i j (n-1-i-j-k)) x y (127-z) := by
  by_cases h : i+j+k < n
  · have eq : n-(i+j+k) = (n-(i+j+k)-1)+1 := by omega
    unfold reverseAt atPos
    rw [eq,gate,atbackwards _ _ _ _ hx hy hz]
    exact (and_iff_right h).symm
  · simp [reverseAt,Nat.sub_eq_zero_of_le (not_lt.mp h),gate,h,atPos]

theorem refPos (n pad S : ℕ) (hs : S+pad+1 = 128*n) (hp : pad < 128)
    (s : Data) (i j k x y z : ℕ) (hx : x < 128) (hy : y < 128) (hz : z < 128) :
    let a := 128*i+x
    let b := 128*j+y
    let c := 128*k+z
    let d := S - (a+b+c)
    atPos (reflect n pad s i j k) x y z ↔
      a+b+c ≤ S ∧ atPos (read s i j (d/128)) x y (d%128) := by
  dsimp only
  let f := fun t => reverseAt s n i j (k+t)
  let r := z+y+x+pad
  have he : atPos (reflect n pad s i j k) x y z ↔
      atPos (stack (f 0) (f 1) (f 2) (f 3)) x y r := by
    unfold reflect atPos
    rw [Nat.testBit_and, on_bits, atslideY _ _ _ _ hx hy (by omega),
      atslideX _ _ _ _ hx hy (by omega), Nat.testBit_shiftRight]
    rw [show pad*16384+(x+128*y+16384*(z+y+x)) = x+128*y+16384*r by unfold r; omega,
      show decide (x+128*y+16384*z < 2097152) = true by exact decide_eq_true (by omega),
      Bool.and_true]
    rfl
  rw [he, atStack f _ _ _ hx hy (by unfold r; omega)]
  unfold f
  rw [revPos _ _ _ _ _ _ _ _ hx hy (by omega)]
  unfold r
  by_cases hg : 128*i+x+(128*j+y)+(128*k+z) ≤ S
  · rw [and_iff_right hg, and_iff_right (by omega)]
    rw [show (S-(128*i+x+(128*j+y)+(128*k+z)))/128 = n-1-i-j-(k+(z+y+x+pad)/128) by omega,
      show (S-(128*i+x+(128*j+y)+(128*k+z)))%128 = 127-(z+y+x+pad)%128 by omega]
  · exact iff_of_false (by rintro ⟨hl,_⟩; omega) (by exact fun h => hg h.1)


theorem canStretch (s : Data) (n : ℕ) (P : ℕ → ℕ → ℕ → Prop) (h : ok s P) :
    ok (baseGrid n (stretch s)) (fun x y z => P x y (2*z)) := by
  apply okGrid
  intro i j k x y z hx hy hz ht
  simp only [stretch,atPos,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_and,on_bits,
    Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ht
  rcases ht with ⟨hl,hu⟩ | ⟨hl,hu,_⟩
  · have hh : z < 64 := by omega
    rw [atspin _ _ _ _ hx hy hz, Nat.mod_eq_of_lt hh, Nat.div_eq_of_lt hh, add_zero] at hl
    have he := h i j (2*k) x y (2*z) hx hy (by omega) hl
    rwa [show 2*(128*k+z) = 128*(2*k)+2*z by omega]
  · have hh : z%64 = z-64 := by omega
    rw [show x+128*y+16384*z-1048576 = x+128*y+16384*(z-64) by omega,
      atspin _ _ _ _ hx hy (by omega), Nat.mod_eq_of_lt (by omega : z-64 < 64),
      Nat.div_eq_of_lt (by omega : z-64 < 64), add_zero] at hu
    have he := h i j (2*k+1) x y (2*(z-64)) hx hy (by omega) hu
    rwa [show 2*(128*k+z) = 128*(2*k+1)+2*(z-64) by omega]

theorem canCover (s t : Data) (n : ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (hs : ok s P) (ht : ok t P)
    (xz : ∀ a b c, P c b a → P a b c)
    (yz : ∀ a b c, P a c b → P a b c) :
    ok (baseGrid n (close3 s t)) P := by
  apply okGrid
  intro i j k x y z hx hy hz hc
  simp only [close3,atPos,Nat.testBit_or,Bool.or_eq_true,
    atturnX _ _ _ _ hx hy hz, atturnY _ _ _ _ hx hy hz] at hc
  rcases hc with ((h|h)|h)|h
  · exact hs i j k x y z hx hy hz h
  · exact ht i j k x y z hx hy hz h
  · exact xz _ _ _ (ht k j i z y x hz hy hx h)
  · exact yz _ _ _ (ht i k j x z y hx hz hy h)

theorem canMirror (n pad S : ℕ) (hs : S+pad+1 = 128*n) (hp : pad < 128)
    (s : Data) (P : ℕ → ℕ → ℕ → Prop) (h : ok s P) :
    ok (baseGrid n (reflect n pad s)) (fun a b c => a+b+c ≤ S ∧ P a b (S-(a+b+c))) := by
  apply okGrid
  intro i j k x y z hx hy hz hr
  obtain ⟨hc, ht⟩ := (refPos _ _ _ hs hp _ _ _ _ _ _ _ hx hy hz).mp hr
  refine ⟨hc, ?_⟩
  let d := S - (128*i+x+(128*j+y)+(128*k+z))
  have hd := h i j (d/128) x y (d%128) hx hy (by omega) ht
  rw [Nat.div_add_mod] at hd
  exact hd

theorem sufficient (n pad S : ℕ) (hs : S+pad+1 = 128*n) (hp : pad < 128)
    (s : Data) (P : ℕ → ℕ → ℕ → Prop) (h : ok s P)
    (e : s = baseGrid n (reflect n pad (baseGrid n filled))) :
    ∀ a b c, a+b+c ≤ S → P a b c := by
  intro a b c hsum
  subst s
  have hh := h (a/128) (b/128) (c/128) (a%128) (b%128) (c%128) (by omega) (by omega) (by omega)
  rw [Nat.div_add_mod,Nat.div_add_mod,Nat.div_add_mod] at hh
  apply hh
  have hpos := refPos _ _ _ hs hp (baseGrid n filled) (a/128) (b/128) (c/128)
    (a%128) (b%128) (c%128) (by omega) (by omega) (by omega)
  dsimp only at hpos
  rw [atGridPos,hpos,
    Nat.div_add_mod, Nat.div_add_mod, Nat.div_add_mod, atGridPos]
  refine ⟨by omega, hsum, by omega, ?_⟩
  simp only [filled,atPos,on_bits,decide_eq_true_eq]
  omega

theorem seeded (n pad S : ℕ) (hs : S+pad+1 = 128*n) (hp : pad < 128) :
    ok (baseGrid n (reflect n pad (baseGrid n surface))) (fun a b c => a+b+c = S) := by
  have seed : ok (baseGrid n surface) (fun _ _ c => c=0) := by
    apply okGrid
    intro i j k x y z hx hy hz h
    cases k with
    | zero =>
      change (ones 16384).testBit (x+128*y+16384*z) = true at h
      rw [on_bits,decide_eq_true_eq] at h
      omega
    | succ k =>
      simp [surface,gate,atPos] at h
  intro i j k x y z hx hy hz h
  have hh := canMirror _ _ _ hs hp _ _ seed i j k x y z hx hy hz h
  omega


/- Relate the packed transition to a legal pour and relabelings. -/
def reachable (S t a b c : ℕ) :=
  a+b+c ≤ S ∧ canEmptyWithin t ![a,b,c,S-(a+b+c)]

theorem exchangeX (S t a b c : ℕ) (h : reachable S t c b a) :
    reachable S t a b c := by
  refine ⟨by have := h.1; omega, ?_⟩
  convert perm_ce t _ (Equiv.swap (0 : Fin 4) 2) h.2 using 1
  funext i
  fin_cases i <;> simp [Equiv.swap_apply_def]
  omega

theorem exchangeY (S t a b c : ℕ) (h : reachable S t a c b) :
    reachable S t a b c := by
  refine ⟨by have := h.1; omega, ?_⟩
  convert perm_ce t _ (Equiv.swap (1 : Fin 4) 2) h.2 using 1
  funext i
  fin_cases i <;> simp [Equiv.swap_apply_def]
  omega

theorem mirrorOK (S t a b c : ℕ)
    (h : a+b+c ≤ S ∧ reachable S t a b (S-(a+b+c))) : reachable S t a b c := by
  refine ⟨h.1, ?_⟩
  convert perm_ce t _ (Equiv.swap (2 : Fin 4) 3) h.2.2 using 1
  funext i
  fin_cases i <;> simp [Equiv.swap_apply_def]
  omega

theorem moveOK (S t a b c : ℕ) (h : reachable S t a b (2*c)) :
    reachable S (t+1) a b c := by
  have hh := h.1
  refine ⟨by omega, ?_⟩
  rw [canEmptyWithin]
  refine Or.inr ⟨_, ⟨2,3,by decide,?_,?_⟩, h.2⟩
  · simp
    omega
  · funext i
    fin_cases i <;> simp [Function.update]
    omega

theorem ok.imp {s : Data} {P Q : ℕ → ℕ → ℕ → Prop} (h : ok s P)
    (f : ∀ a b c, P a b c → Q a b c) : ok s Q := by
  intro i j k x y z hx hy hz ht
  exact f _ _ _ (h i j k x y z hx hy hz ht)

theorem seedOK {S t : ℕ} {s : Data} (h : ok s (fun a b c => a+b+c=S)) :
    ok s (reachable S t) := by
  refine h.imp ?_
  intro a b c he
  refine ⟨he.le, empty_mono (Nat.zero_le t) ?_⟩
  rw [canEmptyWithin]
  exact ⟨3, by simp [he]⟩

theorem stepOK (n pad S t : ℕ) (hs : S+pad+1 = 128*n) (hp : pad < 128)
    {b w u v o w' : Data}
    (h0 : ok b (fun a b c => a+b+c=S)) (hw : ok w (reachable S t))
    (eu : u = baseGrid n (stretch w)) (ev : v = baseGrid n (close3 b u))
    (eo : o = baseGrid n (reflect n pad v)) (ew : w' = baseGrid n (close3 v o)) :
    ok w' (reachable S (t+1)) := by
  have hu : ok u (reachable S (t+1)) := by
    rw [eu]
    exact (canStretch _ _ _ hw).imp (moveOK S t)
  have hv : ok v (reachable S (t+1)) := by
    rw [ev]
    exact canCover _ _ _ _ (seedOK h0) hu (exchangeX _ _) (exchangeY _ _)
  have ho : ok o (reachable S (t+1)) := by
    rw [eo]
    exact (canMirror _ _ _ hs hp _ _ hv).imp (mirrorOK _ _)
  rw [ew]
  exact canCover _ _ _ _ hv ho (exchangeX _ _) (exchangeY _ _)

theorem upperDone (n pad S t : ℕ) (hs : S+pad+1 = 128*n) (hp : pad < 128)
    {w : Data} (hw : ok w (reachable S t))
    (e : w = baseGrid n (reflect n pad (baseGrid n filled))) :
    diameterAtMost S t := by
  intro a ha
  rw [total_eq] at ha
  have g := (sufficient _ _ _ hs hp _ _ hw e (a 0) (a 1) (a 2) (by omega)).2
  convert g using 1
  funext i
  fin_cases i <;> simp
  omega

def checkOne (p : ℕ → ℕ → Bool) (x y : ℕ) :=
  if x < y then p (2*x) (y-x) else if y < x then p (x-y) (2*y) else false

def far : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, a, b, c, d => 0 < a && 0 < b && 0 < c && 0 < d
  | t+1, a, b, c, d =>
    0 < a && 0 < b && 0 < c && 0 < d &&
    checkOne (fun x y => far t x y c d) a b &&
    checkOne (fun x y => far t x b y d) a c &&
    checkOne (fun x y => far t x b c y) a d &&
    checkOne (fun x y => far t a x y d) b c &&
    checkOne (fun x y => far t a x c y) b d &&
    checkOne (fun x y => far t a b x y) c d


theorem leftCheck {p : ℕ → ℕ → Bool} {x y : ℕ}
    (h : checkOne p x y = true) (hle : x ≤ y) : p (2*x) (y-x) = true := by
  rcases hle.eq_or_lt with rfl | hl
  · simp [checkOne] at h
  · simpa only [checkOne, if_pos hl] using h

theorem rightCheck {p : ℕ → ℕ → Bool} {x y : ℕ}
    (h : checkOne p x y = true) (hle : y ≤ x) : p (x-y) (2*y) = true := by
  rcases hle.eq_or_lt with rfl | hl
  · simp [checkOne] at h
  · simpa only [checkOne,if_neg (not_lt_of_ge hle),if_pos hl] using h

theorem positive {a b c d : ℕ} (h : ((0 < a ∧ 0 < b) ∧ 0 < c) ∧ 0 < d) :
    ¬ hasZero ![a,b,c,d] := by
  rintro ⟨i,hi⟩
  fin_cases i <;> simp at hi <;> omega

set_option maxHeartbeats 2600000 in
theorem lowerCheck (t a b c d : ℕ) (h : far t a b c d = true) :
    ¬ canEmptyWithin t ![a,b,c,d] := by
  induction t generalizing a b c d with
  | zero =>
    simp only [far, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [canEmptyWithin]
    exact positive h
  | succ t ih =>
    simp only [far, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hp,hab⟩,hac⟩,had⟩,hbc⟩,hbd⟩,hcd⟩ := h
    rw [canEmptyWithin]
    rintro (hz | ⟨u,⟨i,j,hij,hle,rfl⟩,hu⟩)
    · exact positive hp hz
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · apply ih (2*a) (b-a) c d (leftCheck hab hle)
      convert hu using 1
      funext i
      fin_cases i <;> rfl
    · apply ih (2*a) b (c-a) d (leftCheck hac hle)
      convert hu using 1
      funext i
      fin_cases i <;> rfl
    · apply ih (2*a) b c (d-a) (leftCheck had hle)
      convert hu using 1
      funext i
      fin_cases i <;> rfl
    · apply ih (a-b) (2*b) c d (rightCheck hab hle)
      convert hu using 1
      funext i
      fin_cases i <;> rfl
    · exact hij rfl
    · apply ih a (2*b) (c-b) d (leftCheck hbc hle)
      convert hu using 1
      funext i
      fin_cases i <;> rfl
    · apply ih a (2*b) c (d-b) (leftCheck hbd hle)
      convert hu using 1
      funext i
      fin_cases i <;> rfl
    · apply ih (a-c) b (2*c) d (rightCheck hac hle)
      convert hu using 1
      funext i
      fin_cases i <;> rfl
    · apply ih a (b-c) (2*c) d (rightCheck hbc hle)
      convert hu using 1
      funext i
      fin_cases i <;> rfl
    · exact hij rfl
    · apply ih a b (2*c) (d-c) (leftCheck hcd hle)
      convert hu using 1
      funext i
      fin_cases i <;> rfl
    · apply ih (a-d) b c (2*d) (rightCheck had hle)
      convert hu using 1
      funext i
      fin_cases i <;> rfl
    · apply ih a (b-d) c (2*d) (rightCheck hbd hle)
      convert hu using 1
      funext i
      fin_cases i <;> rfl
    · apply ih a b (c-d) (2*d) (rightCheck hcd hle)
      convert hu using 1
      funext i
      fin_cases i <;> rfl
    · exact hij rfl

theorem exactDiameter {S t a b c d : ℕ} (h : diameterAtMost S (t+1))
    (hf : far t a b c d = true) (ht : a+b+c+d = S) : hasDiameter S (t+1) := by
  refine ⟨h, ?_⟩
  intro e he he'
  apply lowerCheck _ _ _ _ _ hf
  apply empty_mono (Nat.le_of_lt_succ he)
  apply he'
  rw [total_eq]
  exact ht

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
theorem no39 : far 2 1 4 6 28 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
theorem no472 : far 5 1 32 72 367 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
theorem no1180 : far 6 1 64 146 969 = true := by decide +kernel


set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def sseedp : {a : Data // a = baseGrid 1 (surface)} := by
  dsimp only [baseGrid, id,surface,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def sseed : Data := sseedp.val

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def sw0s0 : {a : Plane // a = slab 1 0 (reflect 1 88 sseed)} := by
  dsimp only [id,sseed,sseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def sw0 : Data := [sw0s0.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def su1s0 : {a : Plane // a = slab 1 0 (stretch sw0)} := by
  dsimp only [id,sw0,sw0s0,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def su1 : Data := [su1s0.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def sv1s0 : {a : Plane // a = slab 1 0 (close3 sw0 su1)} := by
  dsimp only [id,sw0,sw0s0,su1,su1s0,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def sv1 : Data := [sv1s0.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def st1s0 : {a : Plane // a = slab 1 0 (reflect 1 88 sv1)} := by
  dsimp only [id,sv1,sv1s0,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def st1 : Data := [st1s0.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def sw1s0 : {a : Plane // a = slab 1 0 (close3 sv1 st1)} := by
  dsimp only [id,sv1,sv1s0,st1,st1s0,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def sw1 : Data := [sw1s0.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def su2s0 : {a : Plane // a = slab 1 0 (stretch sw1)} := by
  dsimp only [id,sw1,sw1s0,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def su2 : Data := [su2s0.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def sv2s0 : {a : Plane // a = slab 1 0 (close3 sw0 su2)} := by
  dsimp only [id,sw0,sw0s0,su2,su2s0,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def sv2 : Data := [sv2s0.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def st2s0 : {a : Plane // a = slab 1 0 (reflect 1 88 sv2)} := by
  dsimp only [id,sv2,sv2s0,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def st2 : Data := [st2s0.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def sw2s0 : {a : Plane // a = slab 1 0 (close3 sv2 st2)} := by
  dsimp only [id,sv2,sv2s0,st2,st2s0,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def sw2 : Data := [sw2s0.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def su3s0 : {a : Plane // a = slab 1 0 (stretch sw2)} := by
  dsimp only [id,sw2,sw2s0,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def su3 : Data := [su3s0.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def sv3s0 : {a : Plane // a = slab 1 0 (close3 sw0 su3)} := by
  dsimp only [id,sw0,sw0s0,su3,su3s0,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def sv3 : Data := [sv3s0.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def st3s0 : {a : Plane // a = slab 1 0 (reflect 1 88 sv3)} := by
  dsimp only [id,sv3,sv3s0,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def st3 : Data := [st3s0.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def sw3s0 : {a : Plane // a = slab 1 0 (close3 sv3 st3)} := by
  dsimp only [id,sv3,sv3s0,st3,st3s0,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def sw3 : Data := [sw3s0.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def sfullp : {a : Data // a = baseGrid 1 (filled)} := by
  dsimp only [baseGrid, id,filled,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def sfull : Data := sfullp.val

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def salls0 : {a : Plane // a = slab 1 0 (reflect 1 88 sfull)} := by
  dsimp only [id,sfull,sfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def sall : Data := [salls0.val]

theorem sSuccess : sw3 = sall := by decide +kernel
theorem sseedEq : sseed = baseGrid 1 (surface) := sseedp.property

theorem sw0Eq : sw0 = baseGrid 1 (reflect 1 88 sseed) := by
  unfold sw0
  simp only [sw0s0.property]
  rfl

theorem su1Eq : su1 = baseGrid 1 (stretch sw0) := by
  unfold su1
  simp only [su1s0.property]
  rfl

theorem sv1Eq : sv1 = baseGrid 1 (close3 sw0 su1) := by
  unfold sv1
  simp only [sv1s0.property]
  rfl

theorem st1Eq : st1 = baseGrid 1 (reflect 1 88 sv1) := by
  unfold st1
  simp only [st1s0.property]
  rfl

theorem sw1Eq : sw1 = baseGrid 1 (close3 sv1 st1) := by
  unfold sw1
  simp only [sw1s0.property]
  rfl

theorem su2Eq : su2 = baseGrid 1 (stretch sw1) := by
  unfold su2
  simp only [su2s0.property]
  rfl

theorem sv2Eq : sv2 = baseGrid 1 (close3 sw0 su2) := by
  unfold sv2
  simp only [sv2s0.property]
  rfl

theorem st2Eq : st2 = baseGrid 1 (reflect 1 88 sv2) := by
  unfold st2
  simp only [st2s0.property]
  rfl

theorem sw2Eq : sw2 = baseGrid 1 (close3 sv2 st2) := by
  unfold sw2
  simp only [sw2s0.property]
  rfl

theorem su3Eq : su3 = baseGrid 1 (stretch sw2) := by
  unfold su3
  simp only [su3s0.property]
  rfl

theorem sv3Eq : sv3 = baseGrid 1 (close3 sw0 su3) := by
  unfold sv3
  simp only [sv3s0.property]
  rfl

theorem st3Eq : st3 = baseGrid 1 (reflect 1 88 sv3) := by
  unfold st3
  simp only [st3s0.property]
  rfl

theorem sw3Eq : sw3 = baseGrid 1 (close3 sv3 st3) := by
  unfold sw3
  simp only [sw3s0.property]
  rfl

theorem sfullEq : sfull = baseGrid 1 (filled) := sfullp.property

theorem sallEq : sall = baseGrid 1 (reflect 1 88 sfull) := by
  unfold sall
  simp only [salls0.property]
  rfl


theorem upper39 : diameterAtMost 39 3 := by
  have hs : 39+88+1 = 128*1 := by decide
  have hp : 88 < 128 := by decide
  have seed : ok sw0 (fun a b c => a+b+c=39) := by
    rw [sw0Eq, sseedEq]
    exact seeded 1 88 39 hs hp
  have h0 : ok sw0 (reachable 39 0) := seedOK seed
  have h1 := stepOK 1 88 39 0 hs hp seed h0 su1Eq sv1Eq st1Eq sw1Eq
  have h2 := stepOK 1 88 39 1 hs hp seed h1 su2Eq sv2Eq st2Eq sw2Eq
  have h3 := stepOK 1 88 39 2 hs hp seed h2 su3Eq sv3Eq st3Eq sw3Eq
  exact upperDone 1 88 39 3 hs hp h3 (sSuccess.trans (by rw [sallEq, sfullEq]))


set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mseedp : {a : Data // a = baseGrid 4 (surface)} := by
  dsimp only [baseGrid, id,surface,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def mseed : Data := mseedp.val

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mw0s0 : {a : Plane // a = slab 4 0 (reflect 4 39 mseed)} := by
  dsimp only [id,mseed,mseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mw0s1 : {a : Plane // a = slab 4 1 (reflect 4 39 mseed)} := by
  dsimp only [id,mseed,mseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mw0s2 : {a : Plane // a = slab 4 2 (reflect 4 39 mseed)} := by
  dsimp only [id,mseed,mseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mw0s3 : {a : Plane // a = slab 4 3 (reflect 4 39 mseed)} := by
  dsimp only [id,mseed,mseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def mw0 : Data := [mw0s0.val,mw0s1.val,mw0s2.val,mw0s3.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mu1s0 : {a : Plane // a = slab 4 0 (stretch mw0)} := by
  dsimp only [id,mw0,mw0s0,mw0s1,mw0s2,mw0s3,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mu1s1 : {a : Plane // a = slab 4 1 (stretch mw0)} := by
  dsimp only [id,mw0,mw0s0,mw0s1,mw0s2,mw0s3,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mu1s2 : {a : Plane // a = slab 4 2 (stretch mw0)} := by
  dsimp only [id,mw0,mw0s0,mw0s1,mw0s2,mw0s3,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mu1s3 : {a : Plane // a = slab 4 3 (stretch mw0)} := by
  dsimp only [id,mw0,mw0s0,mw0s1,mw0s2,mw0s3,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def mu1 : Data := [mu1s0.val,mu1s1.val,mu1s2.val,mu1s3.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mv1s0 : {a : Plane // a = slab 4 0 (close3 mw0 mu1)} := by
  dsimp only [id,mw0,mw0s0,mw0s1,mw0s2,mw0s3,mu1,mu1s0,mu1s1,mu1s2,mu1s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mv1s1 : {a : Plane // a = slab 4 1 (close3 mw0 mu1)} := by
  dsimp only [id,mw0,mw0s0,mw0s1,mw0s2,mw0s3,mu1,mu1s0,mu1s1,mu1s2,mu1s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mv1s2 : {a : Plane // a = slab 4 2 (close3 mw0 mu1)} := by
  dsimp only [id,mw0,mw0s0,mw0s1,mw0s2,mw0s3,mu1,mu1s0,mu1s1,mu1s2,mu1s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mv1s3 : {a : Plane // a = slab 4 3 (close3 mw0 mu1)} := by
  dsimp only [id,mw0,mw0s0,mw0s1,mw0s2,mw0s3,mu1,mu1s0,mu1s1,mu1s2,mu1s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def mv1 : Data := [mv1s0.val,mv1s1.val,mv1s2.val,mv1s3.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mt1s0 : {a : Plane // a = slab 4 0 (reflect 4 39 mv1)} := by
  dsimp only [id,mv1,mv1s0,mv1s1,mv1s2,mv1s3,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mt1s1 : {a : Plane // a = slab 4 1 (reflect 4 39 mv1)} := by
  dsimp only [id,mv1,mv1s0,mv1s1,mv1s2,mv1s3,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mt1s2 : {a : Plane // a = slab 4 2 (reflect 4 39 mv1)} := by
  dsimp only [id,mv1,mv1s0,mv1s1,mv1s2,mv1s3,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mt1s3 : {a : Plane // a = slab 4 3 (reflect 4 39 mv1)} := by
  dsimp only [id,mv1,mv1s0,mv1s1,mv1s2,mv1s3,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def mt1 : Data := [mt1s0.val,mt1s1.val,mt1s2.val,mt1s3.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mw1s0 : {a : Plane // a = slab 4 0 (close3 mv1 mt1)} := by
  dsimp only [id,mv1,mv1s0,mv1s1,mv1s2,mv1s3,mt1,mt1s0,mt1s1,mt1s2,mt1s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mw1s1 : {a : Plane // a = slab 4 1 (close3 mv1 mt1)} := by
  dsimp only [id,mv1,mv1s0,mv1s1,mv1s2,mv1s3,mt1,mt1s0,mt1s1,mt1s2,mt1s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mw1s2 : {a : Plane // a = slab 4 2 (close3 mv1 mt1)} := by
  dsimp only [id,mv1,mv1s0,mv1s1,mv1s2,mv1s3,mt1,mt1s0,mt1s1,mt1s2,mt1s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mw1s3 : {a : Plane // a = slab 4 3 (close3 mv1 mt1)} := by
  dsimp only [id,mv1,mv1s0,mv1s1,mv1s2,mv1s3,mt1,mt1s0,mt1s1,mt1s2,mt1s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def mw1 : Data := [mw1s0.val,mw1s1.val,mw1s2.val,mw1s3.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mu2s0 : {a : Plane // a = slab 4 0 (stretch mw1)} := by
  dsimp only [id,mw1,mw1s0,mw1s1,mw1s2,mw1s3,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mu2s1 : {a : Plane // a = slab 4 1 (stretch mw1)} := by
  dsimp only [id,mw1,mw1s0,mw1s1,mw1s2,mw1s3,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mu2s2 : {a : Plane // a = slab 4 2 (stretch mw1)} := by
  dsimp only [id,mw1,mw1s0,mw1s1,mw1s2,mw1s3,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mu2s3 : {a : Plane // a = slab 4 3 (stretch mw1)} := by
  dsimp only [id,mw1,mw1s0,mw1s1,mw1s2,mw1s3,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def mu2 : Data := [mu2s0.val,mu2s1.val,mu2s2.val,mu2s3.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mv2s0 : {a : Plane // a = slab 4 0 (close3 mw0 mu2)} := by
  dsimp only [id,mw0,mw0s0,mw0s1,mw0s2,mw0s3,mu2,mu2s0,mu2s1,mu2s2,mu2s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mv2s1 : {a : Plane // a = slab 4 1 (close3 mw0 mu2)} := by
  dsimp only [id,mw0,mw0s0,mw0s1,mw0s2,mw0s3,mu2,mu2s0,mu2s1,mu2s2,mu2s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mv2s2 : {a : Plane // a = slab 4 2 (close3 mw0 mu2)} := by
  dsimp only [id,mw0,mw0s0,mw0s1,mw0s2,mw0s3,mu2,mu2s0,mu2s1,mu2s2,mu2s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mv2s3 : {a : Plane // a = slab 4 3 (close3 mw0 mu2)} := by
  dsimp only [id,mw0,mw0s0,mw0s1,mw0s2,mw0s3,mu2,mu2s0,mu2s1,mu2s2,mu2s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def mv2 : Data := [mv2s0.val,mv2s1.val,mv2s2.val,mv2s3.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mt2s0 : {a : Plane // a = slab 4 0 (reflect 4 39 mv2)} := by
  dsimp only [id,mv2,mv2s0,mv2s1,mv2s2,mv2s3,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mt2s1 : {a : Plane // a = slab 4 1 (reflect 4 39 mv2)} := by
  dsimp only [id,mv2,mv2s0,mv2s1,mv2s2,mv2s3,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mt2s2 : {a : Plane // a = slab 4 2 (reflect 4 39 mv2)} := by
  dsimp only [id,mv2,mv2s0,mv2s1,mv2s2,mv2s3,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mt2s3 : {a : Plane // a = slab 4 3 (reflect 4 39 mv2)} := by
  dsimp only [id,mv2,mv2s0,mv2s1,mv2s2,mv2s3,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def mt2 : Data := [mt2s0.val,mt2s1.val,mt2s2.val,mt2s3.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mw2s0 : {a : Plane // a = slab 4 0 (close3 mv2 mt2)} := by
  dsimp only [id,mv2,mv2s0,mv2s1,mv2s2,mv2s3,mt2,mt2s0,mt2s1,mt2s2,mt2s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mw2s1 : {a : Plane // a = slab 4 1 (close3 mv2 mt2)} := by
  dsimp only [id,mv2,mv2s0,mv2s1,mv2s2,mv2s3,mt2,mt2s0,mt2s1,mt2s2,mt2s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mw2s2 : {a : Plane // a = slab 4 2 (close3 mv2 mt2)} := by
  dsimp only [id,mv2,mv2s0,mv2s1,mv2s2,mv2s3,mt2,mt2s0,mt2s1,mt2s2,mt2s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mw2s3 : {a : Plane // a = slab 4 3 (close3 mv2 mt2)} := by
  dsimp only [id,mv2,mv2s0,mv2s1,mv2s2,mv2s3,mt2,mt2s0,mt2s1,mt2s2,mt2s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def mw2 : Data := [mw2s0.val,mw2s1.val,mw2s2.val,mw2s3.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mu3s0 : {a : Plane // a = slab 4 0 (stretch mw2)} := by
  dsimp only [id,mw2,mw2s0,mw2s1,mw2s2,mw2s3,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mu3s1 : {a : Plane // a = slab 4 1 (stretch mw2)} := by
  dsimp only [id,mw2,mw2s0,mw2s1,mw2s2,mw2s3,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mu3s2 : {a : Plane // a = slab 4 2 (stretch mw2)} := by
  dsimp only [id,mw2,mw2s0,mw2s1,mw2s2,mw2s3,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mu3s3 : {a : Plane // a = slab 4 3 (stretch mw2)} := by
  dsimp only [id,mw2,mw2s0,mw2s1,mw2s2,mw2s3,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def mu3 : Data := [mu3s0.val,mu3s1.val,mu3s2.val,mu3s3.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mv3s0 : {a : Plane // a = slab 4 0 (close3 mw0 mu3)} := by
  dsimp only [id,mw0,mw0s0,mw0s1,mw0s2,mw0s3,mu3,mu3s0,mu3s1,mu3s2,mu3s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mv3s1 : {a : Plane // a = slab 4 1 (close3 mw0 mu3)} := by
  dsimp only [id,mw0,mw0s0,mw0s1,mw0s2,mw0s3,mu3,mu3s0,mu3s1,mu3s2,mu3s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mv3s2 : {a : Plane // a = slab 4 2 (close3 mw0 mu3)} := by
  dsimp only [id,mw0,mw0s0,mw0s1,mw0s2,mw0s3,mu3,mu3s0,mu3s1,mu3s2,mu3s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mv3s3 : {a : Plane // a = slab 4 3 (close3 mw0 mu3)} := by
  dsimp only [id,mw0,mw0s0,mw0s1,mw0s2,mw0s3,mu3,mu3s0,mu3s1,mu3s2,mu3s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def mv3 : Data := [mv3s0.val,mv3s1.val,mv3s2.val,mv3s3.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mt3s0 : {a : Plane // a = slab 4 0 (reflect 4 39 mv3)} := by
  dsimp only [id,mv3,mv3s0,mv3s1,mv3s2,mv3s3,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mt3s1 : {a : Plane // a = slab 4 1 (reflect 4 39 mv3)} := by
  dsimp only [id,mv3,mv3s0,mv3s1,mv3s2,mv3s3,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mt3s2 : {a : Plane // a = slab 4 2 (reflect 4 39 mv3)} := by
  dsimp only [id,mv3,mv3s0,mv3s1,mv3s2,mv3s3,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mt3s3 : {a : Plane // a = slab 4 3 (reflect 4 39 mv3)} := by
  dsimp only [id,mv3,mv3s0,mv3s1,mv3s2,mv3s3,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def mt3 : Data := [mt3s0.val,mt3s1.val,mt3s2.val,mt3s3.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mw3s0 : {a : Plane // a = slab 4 0 (close3 mv3 mt3)} := by
  dsimp only [id,mv3,mv3s0,mv3s1,mv3s2,mv3s3,mt3,mt3s0,mt3s1,mt3s2,mt3s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mw3s1 : {a : Plane // a = slab 4 1 (close3 mv3 mt3)} := by
  dsimp only [id,mv3,mv3s0,mv3s1,mv3s2,mv3s3,mt3,mt3s0,mt3s1,mt3s2,mt3s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mw3s2 : {a : Plane // a = slab 4 2 (close3 mv3 mt3)} := by
  dsimp only [id,mv3,mv3s0,mv3s1,mv3s2,mv3s3,mt3,mt3s0,mt3s1,mt3s2,mt3s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mw3s3 : {a : Plane // a = slab 4 3 (close3 mv3 mt3)} := by
  dsimp only [id,mv3,mv3s0,mv3s1,mv3s2,mv3s3,mt3,mt3s0,mt3s1,mt3s2,mt3s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def mw3 : Data := [mw3s0.val,mw3s1.val,mw3s2.val,mw3s3.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mu4s0 : {a : Plane // a = slab 4 0 (stretch mw3)} := by
  dsimp only [id,mw3,mw3s0,mw3s1,mw3s2,mw3s3,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mu4s1 : {a : Plane // a = slab 4 1 (stretch mw3)} := by
  dsimp only [id,mw3,mw3s0,mw3s1,mw3s2,mw3s3,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mu4s2 : {a : Plane // a = slab 4 2 (stretch mw3)} := by
  dsimp only [id,mw3,mw3s0,mw3s1,mw3s2,mw3s3,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mu4s3 : {a : Plane // a = slab 4 3 (stretch mw3)} := by
  dsimp only [id,mw3,mw3s0,mw3s1,mw3s2,mw3s3,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def mu4 : Data := [mu4s0.val,mu4s1.val,mu4s2.val,mu4s3.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mv4s0 : {a : Plane // a = slab 4 0 (close3 mw0 mu4)} := by
  dsimp only [id,mw0,mw0s0,mw0s1,mw0s2,mw0s3,mu4,mu4s0,mu4s1,mu4s2,mu4s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mv4s1 : {a : Plane // a = slab 4 1 (close3 mw0 mu4)} := by
  dsimp only [id,mw0,mw0s0,mw0s1,mw0s2,mw0s3,mu4,mu4s0,mu4s1,mu4s2,mu4s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mv4s2 : {a : Plane // a = slab 4 2 (close3 mw0 mu4)} := by
  dsimp only [id,mw0,mw0s0,mw0s1,mw0s2,mw0s3,mu4,mu4s0,mu4s1,mu4s2,mu4s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mv4s3 : {a : Plane // a = slab 4 3 (close3 mw0 mu4)} := by
  dsimp only [id,mw0,mw0s0,mw0s1,mw0s2,mw0s3,mu4,mu4s0,mu4s1,mu4s2,mu4s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def mv4 : Data := [mv4s0.val,mv4s1.val,mv4s2.val,mv4s3.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mt4s0 : {a : Plane // a = slab 4 0 (reflect 4 39 mv4)} := by
  dsimp only [id,mv4,mv4s0,mv4s1,mv4s2,mv4s3,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mt4s1 : {a : Plane // a = slab 4 1 (reflect 4 39 mv4)} := by
  dsimp only [id,mv4,mv4s0,mv4s1,mv4s2,mv4s3,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mt4s2 : {a : Plane // a = slab 4 2 (reflect 4 39 mv4)} := by
  dsimp only [id,mv4,mv4s0,mv4s1,mv4s2,mv4s3,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mt4s3 : {a : Plane // a = slab 4 3 (reflect 4 39 mv4)} := by
  dsimp only [id,mv4,mv4s0,mv4s1,mv4s2,mv4s3,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def mt4 : Data := [mt4s0.val,mt4s1.val,mt4s2.val,mt4s3.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mw4s0 : {a : Plane // a = slab 4 0 (close3 mv4 mt4)} := by
  dsimp only [id,mv4,mv4s0,mv4s1,mv4s2,mv4s3,mt4,mt4s0,mt4s1,mt4s2,mt4s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mw4s1 : {a : Plane // a = slab 4 1 (close3 mv4 mt4)} := by
  dsimp only [id,mv4,mv4s0,mv4s1,mv4s2,mv4s3,mt4,mt4s0,mt4s1,mt4s2,mt4s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mw4s2 : {a : Plane // a = slab 4 2 (close3 mv4 mt4)} := by
  dsimp only [id,mv4,mv4s0,mv4s1,mv4s2,mv4s3,mt4,mt4s0,mt4s1,mt4s2,mt4s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mw4s3 : {a : Plane // a = slab 4 3 (close3 mv4 mt4)} := by
  dsimp only [id,mv4,mv4s0,mv4s1,mv4s2,mv4s3,mt4,mt4s0,mt4s1,mt4s2,mt4s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def mw4 : Data := [mw4s0.val,mw4s1.val,mw4s2.val,mw4s3.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mu5s0 : {a : Plane // a = slab 4 0 (stretch mw4)} := by
  dsimp only [id,mw4,mw4s0,mw4s1,mw4s2,mw4s3,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mu5s1 : {a : Plane // a = slab 4 1 (stretch mw4)} := by
  dsimp only [id,mw4,mw4s0,mw4s1,mw4s2,mw4s3,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mu5s2 : {a : Plane // a = slab 4 2 (stretch mw4)} := by
  dsimp only [id,mw4,mw4s0,mw4s1,mw4s2,mw4s3,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mu5s3 : {a : Plane // a = slab 4 3 (stretch mw4)} := by
  dsimp only [id,mw4,mw4s0,mw4s1,mw4s2,mw4s3,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def mu5 : Data := [mu5s0.val,mu5s1.val,mu5s2.val,mu5s3.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mv5s0 : {a : Plane // a = slab 4 0 (close3 mw0 mu5)} := by
  dsimp only [id,mw0,mw0s0,mw0s1,mw0s2,mw0s3,mu5,mu5s0,mu5s1,mu5s2,mu5s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mv5s1 : {a : Plane // a = slab 4 1 (close3 mw0 mu5)} := by
  dsimp only [id,mw0,mw0s0,mw0s1,mw0s2,mw0s3,mu5,mu5s0,mu5s1,mu5s2,mu5s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mv5s2 : {a : Plane // a = slab 4 2 (close3 mw0 mu5)} := by
  dsimp only [id,mw0,mw0s0,mw0s1,mw0s2,mw0s3,mu5,mu5s0,mu5s1,mu5s2,mu5s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mv5s3 : {a : Plane // a = slab 4 3 (close3 mw0 mu5)} := by
  dsimp only [id,mw0,mw0s0,mw0s1,mw0s2,mw0s3,mu5,mu5s0,mu5s1,mu5s2,mu5s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def mv5 : Data := [mv5s0.val,mv5s1.val,mv5s2.val,mv5s3.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mt5s0 : {a : Plane // a = slab 4 0 (reflect 4 39 mv5)} := by
  dsimp only [id,mv5,mv5s0,mv5s1,mv5s2,mv5s3,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mt5s1 : {a : Plane // a = slab 4 1 (reflect 4 39 mv5)} := by
  dsimp only [id,mv5,mv5s0,mv5s1,mv5s2,mv5s3,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mt5s2 : {a : Plane // a = slab 4 2 (reflect 4 39 mv5)} := by
  dsimp only [id,mv5,mv5s0,mv5s1,mv5s2,mv5s3,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mt5s3 : {a : Plane // a = slab 4 3 (reflect 4 39 mv5)} := by
  dsimp only [id,mv5,mv5s0,mv5s1,mv5s2,mv5s3,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def mt5 : Data := [mt5s0.val,mt5s1.val,mt5s2.val,mt5s3.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mw5s0 : {a : Plane // a = slab 4 0 (close3 mv5 mt5)} := by
  dsimp only [id,mv5,mv5s0,mv5s1,mv5s2,mv5s3,mt5,mt5s0,mt5s1,mt5s2,mt5s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mw5s1 : {a : Plane // a = slab 4 1 (close3 mv5 mt5)} := by
  dsimp only [id,mv5,mv5s0,mv5s1,mv5s2,mv5s3,mt5,mt5s0,mt5s1,mt5s2,mt5s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mw5s2 : {a : Plane // a = slab 4 2 (close3 mv5 mt5)} := by
  dsimp only [id,mv5,mv5s0,mv5s1,mv5s2,mv5s3,mt5,mt5s0,mt5s1,mt5s2,mt5s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mw5s3 : {a : Plane // a = slab 4 3 (close3 mv5 mt5)} := by
  dsimp only [id,mv5,mv5s0,mv5s1,mv5s2,mv5s3,mt5,mt5s0,mt5s1,mt5s2,mt5s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def mw5 : Data := [mw5s0.val,mw5s1.val,mw5s2.val,mw5s3.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mu6s0 : {a : Plane // a = slab 4 0 (stretch mw5)} := by
  dsimp only [id,mw5,mw5s0,mw5s1,mw5s2,mw5s3,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mu6s1 : {a : Plane // a = slab 4 1 (stretch mw5)} := by
  dsimp only [id,mw5,mw5s0,mw5s1,mw5s2,mw5s3,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mu6s2 : {a : Plane // a = slab 4 2 (stretch mw5)} := by
  dsimp only [id,mw5,mw5s0,mw5s1,mw5s2,mw5s3,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mu6s3 : {a : Plane // a = slab 4 3 (stretch mw5)} := by
  dsimp only [id,mw5,mw5s0,mw5s1,mw5s2,mw5s3,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def mu6 : Data := [mu6s0.val,mu6s1.val,mu6s2.val,mu6s3.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mv6s0 : {a : Plane // a = slab 4 0 (close3 mw0 mu6)} := by
  dsimp only [id,mw0,mw0s0,mw0s1,mw0s2,mw0s3,mu6,mu6s0,mu6s1,mu6s2,mu6s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mv6s1 : {a : Plane // a = slab 4 1 (close3 mw0 mu6)} := by
  dsimp only [id,mw0,mw0s0,mw0s1,mw0s2,mw0s3,mu6,mu6s0,mu6s1,mu6s2,mu6s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mv6s2 : {a : Plane // a = slab 4 2 (close3 mw0 mu6)} := by
  dsimp only [id,mw0,mw0s0,mw0s1,mw0s2,mw0s3,mu6,mu6s0,mu6s1,mu6s2,mu6s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mv6s3 : {a : Plane // a = slab 4 3 (close3 mw0 mu6)} := by
  dsimp only [id,mw0,mw0s0,mw0s1,mw0s2,mw0s3,mu6,mu6s0,mu6s1,mu6s2,mu6s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def mv6 : Data := [mv6s0.val,mv6s1.val,mv6s2.val,mv6s3.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mt6s0 : {a : Plane // a = slab 4 0 (reflect 4 39 mv6)} := by
  dsimp only [id,mv6,mv6s0,mv6s1,mv6s2,mv6s3,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mt6s1 : {a : Plane // a = slab 4 1 (reflect 4 39 mv6)} := by
  dsimp only [id,mv6,mv6s0,mv6s1,mv6s2,mv6s3,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mt6s2 : {a : Plane // a = slab 4 2 (reflect 4 39 mv6)} := by
  dsimp only [id,mv6,mv6s0,mv6s1,mv6s2,mv6s3,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mt6s3 : {a : Plane // a = slab 4 3 (reflect 4 39 mv6)} := by
  dsimp only [id,mv6,mv6s0,mv6s1,mv6s2,mv6s3,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def mt6 : Data := [mt6s0.val,mt6s1.val,mt6s2.val,mt6s3.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mw6s0 : {a : Plane // a = slab 4 0 (close3 mv6 mt6)} := by
  dsimp only [id,mv6,mv6s0,mv6s1,mv6s2,mv6s3,mt6,mt6s0,mt6s1,mt6s2,mt6s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mw6s1 : {a : Plane // a = slab 4 1 (close3 mv6 mt6)} := by
  dsimp only [id,mv6,mv6s0,mv6s1,mv6s2,mv6s3,mt6,mt6s0,mt6s1,mt6s2,mt6s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mw6s2 : {a : Plane // a = slab 4 2 (close3 mv6 mt6)} := by
  dsimp only [id,mv6,mv6s0,mv6s1,mv6s2,mv6s3,mt6,mt6s0,mt6s1,mt6s2,mt6s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mw6s3 : {a : Plane // a = slab 4 3 (close3 mv6 mt6)} := by
  dsimp only [id,mv6,mv6s0,mv6s1,mv6s2,mv6s3,mt6,mt6s0,mt6s1,mt6s2,mt6s3,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def mw6 : Data := [mw6s0.val,mw6s1.val,mw6s2.val,mw6s3.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def mfullp : {a : Data // a = baseGrid 4 (filled)} := by
  dsimp only [baseGrid, id,filled,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def mfull : Data := mfullp.val

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def malls0 : {a : Plane // a = slab 4 0 (reflect 4 39 mfull)} := by
  dsimp only [id,mfull,mfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def malls1 : {a : Plane // a = slab 4 1 (reflect 4 39 mfull)} := by
  dsimp only [id,mfull,mfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def malls2 : {a : Plane // a = slab 4 2 (reflect 4 39 mfull)} := by
  dsimp only [id,mfull,mfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def malls3 : {a : Plane // a = slab 4 3 (reflect 4 39 mfull)} := by
  dsimp only [id,mfull,mfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def mall : Data := [malls0.val,malls1.val,malls2.val,malls3.val]

theorem mSuccess : mw6 = mall := by decide +kernel
theorem mseedEq : mseed = baseGrid 4 (surface) := mseedp.property

theorem mw0Eq : mw0 = baseGrid 4 (reflect 4 39 mseed) := by
  unfold mw0
  simp only [mw0s0.property,mw0s1.property,mw0s2.property,mw0s3.property]
  rfl

theorem mu1Eq : mu1 = baseGrid 4 (stretch mw0) := by
  unfold mu1
  simp only [mu1s0.property,mu1s1.property,mu1s2.property,mu1s3.property]
  rfl

theorem mv1Eq : mv1 = baseGrid 4 (close3 mw0 mu1) := by
  unfold mv1
  simp only [mv1s0.property,mv1s1.property,mv1s2.property,mv1s3.property]
  rfl

theorem mt1Eq : mt1 = baseGrid 4 (reflect 4 39 mv1) := by
  unfold mt1
  simp only [mt1s0.property,mt1s1.property,mt1s2.property,mt1s3.property]
  rfl

theorem mw1Eq : mw1 = baseGrid 4 (close3 mv1 mt1) := by
  unfold mw1
  simp only [mw1s0.property,mw1s1.property,mw1s2.property,mw1s3.property]
  rfl

theorem mu2Eq : mu2 = baseGrid 4 (stretch mw1) := by
  unfold mu2
  simp only [mu2s0.property,mu2s1.property,mu2s2.property,mu2s3.property]
  rfl

theorem mv2Eq : mv2 = baseGrid 4 (close3 mw0 mu2) := by
  unfold mv2
  simp only [mv2s0.property,mv2s1.property,mv2s2.property,mv2s3.property]
  rfl

theorem mt2Eq : mt2 = baseGrid 4 (reflect 4 39 mv2) := by
  unfold mt2
  simp only [mt2s0.property,mt2s1.property,mt2s2.property,mt2s3.property]
  rfl

theorem mw2Eq : mw2 = baseGrid 4 (close3 mv2 mt2) := by
  unfold mw2
  simp only [mw2s0.property,mw2s1.property,mw2s2.property,mw2s3.property]
  rfl

theorem mu3Eq : mu3 = baseGrid 4 (stretch mw2) := by
  unfold mu3
  simp only [mu3s0.property,mu3s1.property,mu3s2.property,mu3s3.property]
  rfl

theorem mv3Eq : mv3 = baseGrid 4 (close3 mw0 mu3) := by
  unfold mv3
  simp only [mv3s0.property,mv3s1.property,mv3s2.property,mv3s3.property]
  rfl

theorem mt3Eq : mt3 = baseGrid 4 (reflect 4 39 mv3) := by
  unfold mt3
  simp only [mt3s0.property,mt3s1.property,mt3s2.property,mt3s3.property]
  rfl

theorem mw3Eq : mw3 = baseGrid 4 (close3 mv3 mt3) := by
  unfold mw3
  simp only [mw3s0.property,mw3s1.property,mw3s2.property,mw3s3.property]
  rfl

theorem mu4Eq : mu4 = baseGrid 4 (stretch mw3) := by
  unfold mu4
  simp only [mu4s0.property,mu4s1.property,mu4s2.property,mu4s3.property]
  rfl

theorem mv4Eq : mv4 = baseGrid 4 (close3 mw0 mu4) := by
  unfold mv4
  simp only [mv4s0.property,mv4s1.property,mv4s2.property,mv4s3.property]
  rfl

theorem mt4Eq : mt4 = baseGrid 4 (reflect 4 39 mv4) := by
  unfold mt4
  simp only [mt4s0.property,mt4s1.property,mt4s2.property,mt4s3.property]
  rfl

theorem mw4Eq : mw4 = baseGrid 4 (close3 mv4 mt4) := by
  unfold mw4
  simp only [mw4s0.property,mw4s1.property,mw4s2.property,mw4s3.property]
  rfl

theorem mu5Eq : mu5 = baseGrid 4 (stretch mw4) := by
  unfold mu5
  simp only [mu5s0.property,mu5s1.property,mu5s2.property,mu5s3.property]
  rfl

theorem mv5Eq : mv5 = baseGrid 4 (close3 mw0 mu5) := by
  unfold mv5
  simp only [mv5s0.property,mv5s1.property,mv5s2.property,mv5s3.property]
  rfl

theorem mt5Eq : mt5 = baseGrid 4 (reflect 4 39 mv5) := by
  unfold mt5
  simp only [mt5s0.property,mt5s1.property,mt5s2.property,mt5s3.property]
  rfl

theorem mw5Eq : mw5 = baseGrid 4 (close3 mv5 mt5) := by
  unfold mw5
  simp only [mw5s0.property,mw5s1.property,mw5s2.property,mw5s3.property]
  rfl

theorem mu6Eq : mu6 = baseGrid 4 (stretch mw5) := by
  unfold mu6
  simp only [mu6s0.property,mu6s1.property,mu6s2.property,mu6s3.property]
  rfl

theorem mv6Eq : mv6 = baseGrid 4 (close3 mw0 mu6) := by
  unfold mv6
  simp only [mv6s0.property,mv6s1.property,mv6s2.property,mv6s3.property]
  rfl

theorem mt6Eq : mt6 = baseGrid 4 (reflect 4 39 mv6) := by
  unfold mt6
  simp only [mt6s0.property,mt6s1.property,mt6s2.property,mt6s3.property]
  rfl

theorem mw6Eq : mw6 = baseGrid 4 (close3 mv6 mt6) := by
  unfold mw6
  simp only [mw6s0.property,mw6s1.property,mw6s2.property,mw6s3.property]
  rfl

theorem mfullEq : mfull = baseGrid 4 (filled) := mfullp.property

theorem mallEq : mall = baseGrid 4 (reflect 4 39 mfull) := by
  unfold mall
  simp only [malls0.property,malls1.property,malls2.property,malls3.property]
  rfl


theorem upper472 : diameterAtMost 472 6 := by
  have hs : 472+39+1 = 128*4 := by decide
  have hp : 39 < 128 := by decide
  have seed : ok mw0 (fun a b c => a+b+c=472) := by
    rw [mw0Eq, mseedEq]
    exact seeded 4 39 472 hs hp
  have h0 : ok mw0 (reachable 472 0) := seedOK seed
  have h1 := stepOK 4 39 472 0 hs hp seed h0 mu1Eq mv1Eq mt1Eq mw1Eq
  have h2 := stepOK 4 39 472 1 hs hp seed h1 mu2Eq mv2Eq mt2Eq mw2Eq
  have h3 := stepOK 4 39 472 2 hs hp seed h2 mu3Eq mv3Eq mt3Eq mw3Eq
  have h4 := stepOK 4 39 472 3 hs hp seed h3 mu4Eq mv4Eq mt4Eq mw4Eq
  have h5 := stepOK 4 39 472 4 hs hp seed h4 mu5Eq mv5Eq mt5Eq mw5Eq
  have h6 := stepOK 4 39 472 5 hs hp seed h5 mu6Eq mv6Eq mt6Eq mw6Eq
  exact upperDone 4 39 472 6 hs hp h6 (mSuccess.trans (by rw [mallEq, mfullEq]))


set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bseedp : {a : Data // a = baseGrid 10 (surface)} := by
  dsimp only [baseGrid, id,surface,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def bseed : Data := bseedp.val

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s0q0 : {a : List Nat // a = row (reflect 10 99 bseed 0 0) 0 10} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s0q1 : {a : List Nat // a = row (reflect 10 99 bseed 0 1) 0 9} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s0q2 : {a : List Nat // a = row (reflect 10 99 bseed 0 2) 0 8} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s0q3 : {a : List Nat // a = row (reflect 10 99 bseed 0 3) 0 7} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s0q4 : {a : List Nat // a = row (reflect 10 99 bseed 0 4) 0 6} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s0q5 : {a : List Nat // a = row (reflect 10 99 bseed 0 5) 0 5} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s0q6 : {a : List Nat // a = row (reflect 10 99 bseed 0 6) 0 4} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s0q7 : {a : List Nat // a = row (reflect 10 99 bseed 0 7) 0 3} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s0q8 : {a : List Nat // a = row (reflect 10 99 bseed 0 8) 0 2} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s0q9 : {a : List Nat // a = row (reflect 10 99 bseed 0 9) 0 1} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s1q0 : {a : List Nat // a = row (reflect 10 99 bseed 1 0) 0 9} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s1q1 : {a : List Nat // a = row (reflect 10 99 bseed 1 1) 0 8} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s1q2 : {a : List Nat // a = row (reflect 10 99 bseed 1 2) 0 7} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s1q3 : {a : List Nat // a = row (reflect 10 99 bseed 1 3) 0 6} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s1q4 : {a : List Nat // a = row (reflect 10 99 bseed 1 4) 0 5} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s1q5 : {a : List Nat // a = row (reflect 10 99 bseed 1 5) 0 4} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s1q6 : {a : List Nat // a = row (reflect 10 99 bseed 1 6) 0 3} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s1q7 : {a : List Nat // a = row (reflect 10 99 bseed 1 7) 0 2} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s1q8 : {a : List Nat // a = row (reflect 10 99 bseed 1 8) 0 1} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s2q0 : {a : List Nat // a = row (reflect 10 99 bseed 2 0) 0 8} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s2q1 : {a : List Nat // a = row (reflect 10 99 bseed 2 1) 0 7} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s2q2 : {a : List Nat // a = row (reflect 10 99 bseed 2 2) 0 6} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s2q3 : {a : List Nat // a = row (reflect 10 99 bseed 2 3) 0 5} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s2q4 : {a : List Nat // a = row (reflect 10 99 bseed 2 4) 0 4} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s2q5 : {a : List Nat // a = row (reflect 10 99 bseed 2 5) 0 3} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s2q6 : {a : List Nat // a = row (reflect 10 99 bseed 2 6) 0 2} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s2q7 : {a : List Nat // a = row (reflect 10 99 bseed 2 7) 0 1} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s3q0 : {a : List Nat // a = row (reflect 10 99 bseed 3 0) 0 7} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s3q1 : {a : List Nat // a = row (reflect 10 99 bseed 3 1) 0 6} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s3q2 : {a : List Nat // a = row (reflect 10 99 bseed 3 2) 0 5} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s3q3 : {a : List Nat // a = row (reflect 10 99 bseed 3 3) 0 4} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s3q4 : {a : List Nat // a = row (reflect 10 99 bseed 3 4) 0 3} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s3q5 : {a : List Nat // a = row (reflect 10 99 bseed 3 5) 0 2} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s3q6 : {a : List Nat // a = row (reflect 10 99 bseed 3 6) 0 1} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s4q0 : {a : List Nat // a = row (reflect 10 99 bseed 4 0) 0 6} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s4q1 : {a : List Nat // a = row (reflect 10 99 bseed 4 1) 0 5} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s4q2 : {a : List Nat // a = row (reflect 10 99 bseed 4 2) 0 4} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s4q3 : {a : List Nat // a = row (reflect 10 99 bseed 4 3) 0 3} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s4q4 : {a : List Nat // a = row (reflect 10 99 bseed 4 4) 0 2} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s4q5 : {a : List Nat // a = row (reflect 10 99 bseed 4 5) 0 1} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s5q0 : {a : List Nat // a = row (reflect 10 99 bseed 5 0) 0 5} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s5q1 : {a : List Nat // a = row (reflect 10 99 bseed 5 1) 0 4} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s5q2 : {a : List Nat // a = row (reflect 10 99 bseed 5 2) 0 3} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s5q3 : {a : List Nat // a = row (reflect 10 99 bseed 5 3) 0 2} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s5q4 : {a : List Nat // a = row (reflect 10 99 bseed 5 4) 0 1} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s6 : {a : Plane // a = slab 10 6 (reflect 10 99 bseed)} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s7 : {a : Plane // a = slab 10 7 (reflect 10 99 bseed)} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s8 : {a : Plane // a = slab 10 8 (reflect 10 99 bseed)} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw0s9 : {a : Plane // a = slab 10 9 (reflect 10 99 bseed)} := by
  dsimp only [id,bseed,bseedp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def bw0 : Data := [[bw0s0q0.val,bw0s0q1.val,bw0s0q2.val,bw0s0q3.val,bw0s0q4.val,bw0s0q5.val,bw0s0q6.val,bw0s0q7.val,bw0s0q8.val,bw0s0q9.val],[bw0s1q0.val,bw0s1q1.val,bw0s1q2.val,bw0s1q3.val,bw0s1q4.val,bw0s1q5.val,bw0s1q6.val,bw0s1q7.val,bw0s1q8.val],[bw0s2q0.val,bw0s2q1.val,bw0s2q2.val,bw0s2q3.val,bw0s2q4.val,bw0s2q5.val,bw0s2q6.val,bw0s2q7.val],[bw0s3q0.val,bw0s3q1.val,bw0s3q2.val,bw0s3q3.val,bw0s3q4.val,bw0s3q5.val,bw0s3q6.val],[bw0s4q0.val,bw0s4q1.val,bw0s4q2.val,bw0s4q3.val,bw0s4q4.val,bw0s4q5.val],[bw0s5q0.val,bw0s5q1.val,bw0s5q2.val,bw0s5q3.val,bw0s5q4.val],bw0s6.val,bw0s7.val,bw0s8.val,bw0s9.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu1s0 : {a : Plane // a = slab 10 0 (stretch bw0)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu1s1 : {a : Plane // a = slab 10 1 (stretch bw0)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu1s2 : {a : Plane // a = slab 10 2 (stretch bw0)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu1s3 : {a : Plane // a = slab 10 3 (stretch bw0)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu1s4 : {a : Plane // a = slab 10 4 (stretch bw0)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu1s5 : {a : Plane // a = slab 10 5 (stretch bw0)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu1s6 : {a : Plane // a = slab 10 6 (stretch bw0)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu1s7 : {a : Plane // a = slab 10 7 (stretch bw0)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu1s8 : {a : Plane // a = slab 10 8 (stretch bw0)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu1s9 : {a : Plane // a = slab 10 9 (stretch bw0)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def bu1 : Data := [bu1s0.val,bu1s1.val,bu1s2.val,bu1s3.val,bu1s4.val,bu1s5.val,bu1s6.val,bu1s7.val,bu1s8.val,bu1s9.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv1s0 : {a : Plane // a = slab 10 0 (close3 bw0 bu1)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu1,bu1s0,bu1s1,bu1s2,bu1s3,bu1s4,bu1s5,bu1s6,bu1s7,bu1s8,bu1s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv1s1 : {a : Plane // a = slab 10 1 (close3 bw0 bu1)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu1,bu1s0,bu1s1,bu1s2,bu1s3,bu1s4,bu1s5,bu1s6,bu1s7,bu1s8,bu1s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv1s2 : {a : Plane // a = slab 10 2 (close3 bw0 bu1)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu1,bu1s0,bu1s1,bu1s2,bu1s3,bu1s4,bu1s5,bu1s6,bu1s7,bu1s8,bu1s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv1s3 : {a : Plane // a = slab 10 3 (close3 bw0 bu1)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu1,bu1s0,bu1s1,bu1s2,bu1s3,bu1s4,bu1s5,bu1s6,bu1s7,bu1s8,bu1s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv1s4 : {a : Plane // a = slab 10 4 (close3 bw0 bu1)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu1,bu1s0,bu1s1,bu1s2,bu1s3,bu1s4,bu1s5,bu1s6,bu1s7,bu1s8,bu1s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv1s5 : {a : Plane // a = slab 10 5 (close3 bw0 bu1)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu1,bu1s0,bu1s1,bu1s2,bu1s3,bu1s4,bu1s5,bu1s6,bu1s7,bu1s8,bu1s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv1s6 : {a : Plane // a = slab 10 6 (close3 bw0 bu1)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu1,bu1s0,bu1s1,bu1s2,bu1s3,bu1s4,bu1s5,bu1s6,bu1s7,bu1s8,bu1s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv1s7 : {a : Plane // a = slab 10 7 (close3 bw0 bu1)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu1,bu1s0,bu1s1,bu1s2,bu1s3,bu1s4,bu1s5,bu1s6,bu1s7,bu1s8,bu1s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv1s8 : {a : Plane // a = slab 10 8 (close3 bw0 bu1)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu1,bu1s0,bu1s1,bu1s2,bu1s3,bu1s4,bu1s5,bu1s6,bu1s7,bu1s8,bu1s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv1s9 : {a : Plane // a = slab 10 9 (close3 bw0 bu1)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu1,bu1s0,bu1s1,bu1s2,bu1s3,bu1s4,bu1s5,bu1s6,bu1s7,bu1s8,bu1s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def bv1 : Data := [bv1s0.val,bv1s1.val,bv1s2.val,bv1s3.val,bv1s4.val,bv1s5.val,bv1s6.val,bv1s7.val,bv1s8.val,bv1s9.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s0q0 : {a : List Nat // a = row (reflect 10 99 bv1 0 0) 0 10} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s0q1 : {a : List Nat // a = row (reflect 10 99 bv1 0 1) 0 9} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s0q2 : {a : List Nat // a = row (reflect 10 99 bv1 0 2) 0 8} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s0q3 : {a : List Nat // a = row (reflect 10 99 bv1 0 3) 0 7} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s0q4 : {a : List Nat // a = row (reflect 10 99 bv1 0 4) 0 6} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s0q5 : {a : List Nat // a = row (reflect 10 99 bv1 0 5) 0 5} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s0q6 : {a : List Nat // a = row (reflect 10 99 bv1 0 6) 0 4} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s0q7 : {a : List Nat // a = row (reflect 10 99 bv1 0 7) 0 3} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s0q8 : {a : List Nat // a = row (reflect 10 99 bv1 0 8) 0 2} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s0q9 : {a : List Nat // a = row (reflect 10 99 bv1 0 9) 0 1} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s1q0 : {a : List Nat // a = row (reflect 10 99 bv1 1 0) 0 9} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s1q1 : {a : List Nat // a = row (reflect 10 99 bv1 1 1) 0 8} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s1q2 : {a : List Nat // a = row (reflect 10 99 bv1 1 2) 0 7} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s1q3 : {a : List Nat // a = row (reflect 10 99 bv1 1 3) 0 6} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s1q4 : {a : List Nat // a = row (reflect 10 99 bv1 1 4) 0 5} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s1q5 : {a : List Nat // a = row (reflect 10 99 bv1 1 5) 0 4} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s1q6 : {a : List Nat // a = row (reflect 10 99 bv1 1 6) 0 3} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s1q7 : {a : List Nat // a = row (reflect 10 99 bv1 1 7) 0 2} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s1q8 : {a : List Nat // a = row (reflect 10 99 bv1 1 8) 0 1} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s2q0 : {a : List Nat // a = row (reflect 10 99 bv1 2 0) 0 8} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s2q1 : {a : List Nat // a = row (reflect 10 99 bv1 2 1) 0 7} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s2q2 : {a : List Nat // a = row (reflect 10 99 bv1 2 2) 0 6} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s2q3 : {a : List Nat // a = row (reflect 10 99 bv1 2 3) 0 5} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s2q4 : {a : List Nat // a = row (reflect 10 99 bv1 2 4) 0 4} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s2q5 : {a : List Nat // a = row (reflect 10 99 bv1 2 5) 0 3} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s2q6 : {a : List Nat // a = row (reflect 10 99 bv1 2 6) 0 2} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s2q7 : {a : List Nat // a = row (reflect 10 99 bv1 2 7) 0 1} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s3q0 : {a : List Nat // a = row (reflect 10 99 bv1 3 0) 0 7} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s3q1 : {a : List Nat // a = row (reflect 10 99 bv1 3 1) 0 6} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s3q2 : {a : List Nat // a = row (reflect 10 99 bv1 3 2) 0 5} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s3q3 : {a : List Nat // a = row (reflect 10 99 bv1 3 3) 0 4} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s3q4 : {a : List Nat // a = row (reflect 10 99 bv1 3 4) 0 3} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s3q5 : {a : List Nat // a = row (reflect 10 99 bv1 3 5) 0 2} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s3q6 : {a : List Nat // a = row (reflect 10 99 bv1 3 6) 0 1} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s4q0 : {a : List Nat // a = row (reflect 10 99 bv1 4 0) 0 6} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s4q1 : {a : List Nat // a = row (reflect 10 99 bv1 4 1) 0 5} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s4q2 : {a : List Nat // a = row (reflect 10 99 bv1 4 2) 0 4} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s4q3 : {a : List Nat // a = row (reflect 10 99 bv1 4 3) 0 3} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s4q4 : {a : List Nat // a = row (reflect 10 99 bv1 4 4) 0 2} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s4q5 : {a : List Nat // a = row (reflect 10 99 bv1 4 5) 0 1} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s5q0 : {a : List Nat // a = row (reflect 10 99 bv1 5 0) 0 5} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s5q1 : {a : List Nat // a = row (reflect 10 99 bv1 5 1) 0 4} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s5q2 : {a : List Nat // a = row (reflect 10 99 bv1 5 2) 0 3} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s5q3 : {a : List Nat // a = row (reflect 10 99 bv1 5 3) 0 2} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s5q4 : {a : List Nat // a = row (reflect 10 99 bv1 5 4) 0 1} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s6 : {a : Plane // a = slab 10 6 (reflect 10 99 bv1)} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s7 : {a : Plane // a = slab 10 7 (reflect 10 99 bv1)} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s8 : {a : Plane // a = slab 10 8 (reflect 10 99 bv1)} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt1s9 : {a : Plane // a = slab 10 9 (reflect 10 99 bv1)} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def bt1 : Data := [[bt1s0q0.val,bt1s0q1.val,bt1s0q2.val,bt1s0q3.val,bt1s0q4.val,bt1s0q5.val,bt1s0q6.val,bt1s0q7.val,bt1s0q8.val,bt1s0q9.val],[bt1s1q0.val,bt1s1q1.val,bt1s1q2.val,bt1s1q3.val,bt1s1q4.val,bt1s1q5.val,bt1s1q6.val,bt1s1q7.val,bt1s1q8.val],[bt1s2q0.val,bt1s2q1.val,bt1s2q2.val,bt1s2q3.val,bt1s2q4.val,bt1s2q5.val,bt1s2q6.val,bt1s2q7.val],[bt1s3q0.val,bt1s3q1.val,bt1s3q2.val,bt1s3q3.val,bt1s3q4.val,bt1s3q5.val,bt1s3q6.val],[bt1s4q0.val,bt1s4q1.val,bt1s4q2.val,bt1s4q3.val,bt1s4q4.val,bt1s4q5.val],[bt1s5q0.val,bt1s5q1.val,bt1s5q2.val,bt1s5q3.val,bt1s5q4.val],bt1s6.val,bt1s7.val,bt1s8.val,bt1s9.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw1s0 : {a : Plane // a = slab 10 0 (close3 bv1 bt1)} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,bt1,bt1s0q0,bt1s0q1,bt1s0q2,bt1s0q3,bt1s0q4,bt1s0q5,bt1s0q6,bt1s0q7,bt1s0q8,bt1s0q9,bt1s1q0,bt1s1q1,bt1s1q2,bt1s1q3,bt1s1q4,bt1s1q5,bt1s1q6,bt1s1q7,bt1s1q8,bt1s2q0,bt1s2q1,bt1s2q2,bt1s2q3,bt1s2q4,bt1s2q5,bt1s2q6,bt1s2q7,bt1s3q0,bt1s3q1,bt1s3q2,bt1s3q3,bt1s3q4,bt1s3q5,bt1s3q6,bt1s4q0,bt1s4q1,bt1s4q2,bt1s4q3,bt1s4q4,bt1s4q5,bt1s5q0,bt1s5q1,bt1s5q2,bt1s5q3,bt1s5q4,bt1s6,bt1s7,bt1s8,bt1s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw1s1 : {a : Plane // a = slab 10 1 (close3 bv1 bt1)} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,bt1,bt1s0q0,bt1s0q1,bt1s0q2,bt1s0q3,bt1s0q4,bt1s0q5,bt1s0q6,bt1s0q7,bt1s0q8,bt1s0q9,bt1s1q0,bt1s1q1,bt1s1q2,bt1s1q3,bt1s1q4,bt1s1q5,bt1s1q6,bt1s1q7,bt1s1q8,bt1s2q0,bt1s2q1,bt1s2q2,bt1s2q3,bt1s2q4,bt1s2q5,bt1s2q6,bt1s2q7,bt1s3q0,bt1s3q1,bt1s3q2,bt1s3q3,bt1s3q4,bt1s3q5,bt1s3q6,bt1s4q0,bt1s4q1,bt1s4q2,bt1s4q3,bt1s4q4,bt1s4q5,bt1s5q0,bt1s5q1,bt1s5q2,bt1s5q3,bt1s5q4,bt1s6,bt1s7,bt1s8,bt1s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw1s2 : {a : Plane // a = slab 10 2 (close3 bv1 bt1)} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,bt1,bt1s0q0,bt1s0q1,bt1s0q2,bt1s0q3,bt1s0q4,bt1s0q5,bt1s0q6,bt1s0q7,bt1s0q8,bt1s0q9,bt1s1q0,bt1s1q1,bt1s1q2,bt1s1q3,bt1s1q4,bt1s1q5,bt1s1q6,bt1s1q7,bt1s1q8,bt1s2q0,bt1s2q1,bt1s2q2,bt1s2q3,bt1s2q4,bt1s2q5,bt1s2q6,bt1s2q7,bt1s3q0,bt1s3q1,bt1s3q2,bt1s3q3,bt1s3q4,bt1s3q5,bt1s3q6,bt1s4q0,bt1s4q1,bt1s4q2,bt1s4q3,bt1s4q4,bt1s4q5,bt1s5q0,bt1s5q1,bt1s5q2,bt1s5q3,bt1s5q4,bt1s6,bt1s7,bt1s8,bt1s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw1s3 : {a : Plane // a = slab 10 3 (close3 bv1 bt1)} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,bt1,bt1s0q0,bt1s0q1,bt1s0q2,bt1s0q3,bt1s0q4,bt1s0q5,bt1s0q6,bt1s0q7,bt1s0q8,bt1s0q9,bt1s1q0,bt1s1q1,bt1s1q2,bt1s1q3,bt1s1q4,bt1s1q5,bt1s1q6,bt1s1q7,bt1s1q8,bt1s2q0,bt1s2q1,bt1s2q2,bt1s2q3,bt1s2q4,bt1s2q5,bt1s2q6,bt1s2q7,bt1s3q0,bt1s3q1,bt1s3q2,bt1s3q3,bt1s3q4,bt1s3q5,bt1s3q6,bt1s4q0,bt1s4q1,bt1s4q2,bt1s4q3,bt1s4q4,bt1s4q5,bt1s5q0,bt1s5q1,bt1s5q2,bt1s5q3,bt1s5q4,bt1s6,bt1s7,bt1s8,bt1s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw1s4 : {a : Plane // a = slab 10 4 (close3 bv1 bt1)} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,bt1,bt1s0q0,bt1s0q1,bt1s0q2,bt1s0q3,bt1s0q4,bt1s0q5,bt1s0q6,bt1s0q7,bt1s0q8,bt1s0q9,bt1s1q0,bt1s1q1,bt1s1q2,bt1s1q3,bt1s1q4,bt1s1q5,bt1s1q6,bt1s1q7,bt1s1q8,bt1s2q0,bt1s2q1,bt1s2q2,bt1s2q3,bt1s2q4,bt1s2q5,bt1s2q6,bt1s2q7,bt1s3q0,bt1s3q1,bt1s3q2,bt1s3q3,bt1s3q4,bt1s3q5,bt1s3q6,bt1s4q0,bt1s4q1,bt1s4q2,bt1s4q3,bt1s4q4,bt1s4q5,bt1s5q0,bt1s5q1,bt1s5q2,bt1s5q3,bt1s5q4,bt1s6,bt1s7,bt1s8,bt1s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw1s5 : {a : Plane // a = slab 10 5 (close3 bv1 bt1)} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,bt1,bt1s0q0,bt1s0q1,bt1s0q2,bt1s0q3,bt1s0q4,bt1s0q5,bt1s0q6,bt1s0q7,bt1s0q8,bt1s0q9,bt1s1q0,bt1s1q1,bt1s1q2,bt1s1q3,bt1s1q4,bt1s1q5,bt1s1q6,bt1s1q7,bt1s1q8,bt1s2q0,bt1s2q1,bt1s2q2,bt1s2q3,bt1s2q4,bt1s2q5,bt1s2q6,bt1s2q7,bt1s3q0,bt1s3q1,bt1s3q2,bt1s3q3,bt1s3q4,bt1s3q5,bt1s3q6,bt1s4q0,bt1s4q1,bt1s4q2,bt1s4q3,bt1s4q4,bt1s4q5,bt1s5q0,bt1s5q1,bt1s5q2,bt1s5q3,bt1s5q4,bt1s6,bt1s7,bt1s8,bt1s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw1s6 : {a : Plane // a = slab 10 6 (close3 bv1 bt1)} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,bt1,bt1s0q0,bt1s0q1,bt1s0q2,bt1s0q3,bt1s0q4,bt1s0q5,bt1s0q6,bt1s0q7,bt1s0q8,bt1s0q9,bt1s1q0,bt1s1q1,bt1s1q2,bt1s1q3,bt1s1q4,bt1s1q5,bt1s1q6,bt1s1q7,bt1s1q8,bt1s2q0,bt1s2q1,bt1s2q2,bt1s2q3,bt1s2q4,bt1s2q5,bt1s2q6,bt1s2q7,bt1s3q0,bt1s3q1,bt1s3q2,bt1s3q3,bt1s3q4,bt1s3q5,bt1s3q6,bt1s4q0,bt1s4q1,bt1s4q2,bt1s4q3,bt1s4q4,bt1s4q5,bt1s5q0,bt1s5q1,bt1s5q2,bt1s5q3,bt1s5q4,bt1s6,bt1s7,bt1s8,bt1s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw1s7 : {a : Plane // a = slab 10 7 (close3 bv1 bt1)} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,bt1,bt1s0q0,bt1s0q1,bt1s0q2,bt1s0q3,bt1s0q4,bt1s0q5,bt1s0q6,bt1s0q7,bt1s0q8,bt1s0q9,bt1s1q0,bt1s1q1,bt1s1q2,bt1s1q3,bt1s1q4,bt1s1q5,bt1s1q6,bt1s1q7,bt1s1q8,bt1s2q0,bt1s2q1,bt1s2q2,bt1s2q3,bt1s2q4,bt1s2q5,bt1s2q6,bt1s2q7,bt1s3q0,bt1s3q1,bt1s3q2,bt1s3q3,bt1s3q4,bt1s3q5,bt1s3q6,bt1s4q0,bt1s4q1,bt1s4q2,bt1s4q3,bt1s4q4,bt1s4q5,bt1s5q0,bt1s5q1,bt1s5q2,bt1s5q3,bt1s5q4,bt1s6,bt1s7,bt1s8,bt1s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw1s8 : {a : Plane // a = slab 10 8 (close3 bv1 bt1)} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,bt1,bt1s0q0,bt1s0q1,bt1s0q2,bt1s0q3,bt1s0q4,bt1s0q5,bt1s0q6,bt1s0q7,bt1s0q8,bt1s0q9,bt1s1q0,bt1s1q1,bt1s1q2,bt1s1q3,bt1s1q4,bt1s1q5,bt1s1q6,bt1s1q7,bt1s1q8,bt1s2q0,bt1s2q1,bt1s2q2,bt1s2q3,bt1s2q4,bt1s2q5,bt1s2q6,bt1s2q7,bt1s3q0,bt1s3q1,bt1s3q2,bt1s3q3,bt1s3q4,bt1s3q5,bt1s3q6,bt1s4q0,bt1s4q1,bt1s4q2,bt1s4q3,bt1s4q4,bt1s4q5,bt1s5q0,bt1s5q1,bt1s5q2,bt1s5q3,bt1s5q4,bt1s6,bt1s7,bt1s8,bt1s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw1s9 : {a : Plane // a = slab 10 9 (close3 bv1 bt1)} := by
  dsimp only [id,bv1,bv1s0,bv1s1,bv1s2,bv1s3,bv1s4,bv1s5,bv1s6,bv1s7,bv1s8,bv1s9,bt1,bt1s0q0,bt1s0q1,bt1s0q2,bt1s0q3,bt1s0q4,bt1s0q5,bt1s0q6,bt1s0q7,bt1s0q8,bt1s0q9,bt1s1q0,bt1s1q1,bt1s1q2,bt1s1q3,bt1s1q4,bt1s1q5,bt1s1q6,bt1s1q7,bt1s1q8,bt1s2q0,bt1s2q1,bt1s2q2,bt1s2q3,bt1s2q4,bt1s2q5,bt1s2q6,bt1s2q7,bt1s3q0,bt1s3q1,bt1s3q2,bt1s3q3,bt1s3q4,bt1s3q5,bt1s3q6,bt1s4q0,bt1s4q1,bt1s4q2,bt1s4q3,bt1s4q4,bt1s4q5,bt1s5q0,bt1s5q1,bt1s5q2,bt1s5q3,bt1s5q4,bt1s6,bt1s7,bt1s8,bt1s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def bw1 : Data := [bw1s0.val,bw1s1.val,bw1s2.val,bw1s3.val,bw1s4.val,bw1s5.val,bw1s6.val,bw1s7.val,bw1s8.val,bw1s9.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu2s0 : {a : Plane // a = slab 10 0 (stretch bw1)} := by
  dsimp only [id,bw1,bw1s0,bw1s1,bw1s2,bw1s3,bw1s4,bw1s5,bw1s6,bw1s7,bw1s8,bw1s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu2s1 : {a : Plane // a = slab 10 1 (stretch bw1)} := by
  dsimp only [id,bw1,bw1s0,bw1s1,bw1s2,bw1s3,bw1s4,bw1s5,bw1s6,bw1s7,bw1s8,bw1s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu2s2 : {a : Plane // a = slab 10 2 (stretch bw1)} := by
  dsimp only [id,bw1,bw1s0,bw1s1,bw1s2,bw1s3,bw1s4,bw1s5,bw1s6,bw1s7,bw1s8,bw1s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu2s3 : {a : Plane // a = slab 10 3 (stretch bw1)} := by
  dsimp only [id,bw1,bw1s0,bw1s1,bw1s2,bw1s3,bw1s4,bw1s5,bw1s6,bw1s7,bw1s8,bw1s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu2s4 : {a : Plane // a = slab 10 4 (stretch bw1)} := by
  dsimp only [id,bw1,bw1s0,bw1s1,bw1s2,bw1s3,bw1s4,bw1s5,bw1s6,bw1s7,bw1s8,bw1s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu2s5 : {a : Plane // a = slab 10 5 (stretch bw1)} := by
  dsimp only [id,bw1,bw1s0,bw1s1,bw1s2,bw1s3,bw1s4,bw1s5,bw1s6,bw1s7,bw1s8,bw1s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu2s6 : {a : Plane // a = slab 10 6 (stretch bw1)} := by
  dsimp only [id,bw1,bw1s0,bw1s1,bw1s2,bw1s3,bw1s4,bw1s5,bw1s6,bw1s7,bw1s8,bw1s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu2s7 : {a : Plane // a = slab 10 7 (stretch bw1)} := by
  dsimp only [id,bw1,bw1s0,bw1s1,bw1s2,bw1s3,bw1s4,bw1s5,bw1s6,bw1s7,bw1s8,bw1s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu2s8 : {a : Plane // a = slab 10 8 (stretch bw1)} := by
  dsimp only [id,bw1,bw1s0,bw1s1,bw1s2,bw1s3,bw1s4,bw1s5,bw1s6,bw1s7,bw1s8,bw1s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu2s9 : {a : Plane // a = slab 10 9 (stretch bw1)} := by
  dsimp only [id,bw1,bw1s0,bw1s1,bw1s2,bw1s3,bw1s4,bw1s5,bw1s6,bw1s7,bw1s8,bw1s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def bu2 : Data := [bu2s0.val,bu2s1.val,bu2s2.val,bu2s3.val,bu2s4.val,bu2s5.val,bu2s6.val,bu2s7.val,bu2s8.val,bu2s9.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv2s0 : {a : Plane // a = slab 10 0 (close3 bw0 bu2)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu2,bu2s0,bu2s1,bu2s2,bu2s3,bu2s4,bu2s5,bu2s6,bu2s7,bu2s8,bu2s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv2s1 : {a : Plane // a = slab 10 1 (close3 bw0 bu2)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu2,bu2s0,bu2s1,bu2s2,bu2s3,bu2s4,bu2s5,bu2s6,bu2s7,bu2s8,bu2s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv2s2 : {a : Plane // a = slab 10 2 (close3 bw0 bu2)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu2,bu2s0,bu2s1,bu2s2,bu2s3,bu2s4,bu2s5,bu2s6,bu2s7,bu2s8,bu2s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv2s3 : {a : Plane // a = slab 10 3 (close3 bw0 bu2)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu2,bu2s0,bu2s1,bu2s2,bu2s3,bu2s4,bu2s5,bu2s6,bu2s7,bu2s8,bu2s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv2s4 : {a : Plane // a = slab 10 4 (close3 bw0 bu2)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu2,bu2s0,bu2s1,bu2s2,bu2s3,bu2s4,bu2s5,bu2s6,bu2s7,bu2s8,bu2s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv2s5 : {a : Plane // a = slab 10 5 (close3 bw0 bu2)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu2,bu2s0,bu2s1,bu2s2,bu2s3,bu2s4,bu2s5,bu2s6,bu2s7,bu2s8,bu2s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv2s6 : {a : Plane // a = slab 10 6 (close3 bw0 bu2)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu2,bu2s0,bu2s1,bu2s2,bu2s3,bu2s4,bu2s5,bu2s6,bu2s7,bu2s8,bu2s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv2s7 : {a : Plane // a = slab 10 7 (close3 bw0 bu2)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu2,bu2s0,bu2s1,bu2s2,bu2s3,bu2s4,bu2s5,bu2s6,bu2s7,bu2s8,bu2s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv2s8 : {a : Plane // a = slab 10 8 (close3 bw0 bu2)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu2,bu2s0,bu2s1,bu2s2,bu2s3,bu2s4,bu2s5,bu2s6,bu2s7,bu2s8,bu2s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv2s9 : {a : Plane // a = slab 10 9 (close3 bw0 bu2)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu2,bu2s0,bu2s1,bu2s2,bu2s3,bu2s4,bu2s5,bu2s6,bu2s7,bu2s8,bu2s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def bv2 : Data := [bv2s0.val,bv2s1.val,bv2s2.val,bv2s3.val,bv2s4.val,bv2s5.val,bv2s6.val,bv2s7.val,bv2s8.val,bv2s9.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s0q0 : {a : List Nat // a = row (reflect 10 99 bv2 0 0) 0 10} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s0q1 : {a : List Nat // a = row (reflect 10 99 bv2 0 1) 0 9} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s0q2 : {a : List Nat // a = row (reflect 10 99 bv2 0 2) 0 8} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s0q3 : {a : List Nat // a = row (reflect 10 99 bv2 0 3) 0 7} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s0q4 : {a : List Nat // a = row (reflect 10 99 bv2 0 4) 0 6} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s0q5 : {a : List Nat // a = row (reflect 10 99 bv2 0 5) 0 5} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s0q6 : {a : List Nat // a = row (reflect 10 99 bv2 0 6) 0 4} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s0q7 : {a : List Nat // a = row (reflect 10 99 bv2 0 7) 0 3} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s0q8 : {a : List Nat // a = row (reflect 10 99 bv2 0 8) 0 2} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s0q9 : {a : List Nat // a = row (reflect 10 99 bv2 0 9) 0 1} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s1q0 : {a : List Nat // a = row (reflect 10 99 bv2 1 0) 0 9} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s1q1 : {a : List Nat // a = row (reflect 10 99 bv2 1 1) 0 8} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s1q2 : {a : List Nat // a = row (reflect 10 99 bv2 1 2) 0 7} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s1q3 : {a : List Nat // a = row (reflect 10 99 bv2 1 3) 0 6} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s1q4 : {a : List Nat // a = row (reflect 10 99 bv2 1 4) 0 5} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s1q5 : {a : List Nat // a = row (reflect 10 99 bv2 1 5) 0 4} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s1q6 : {a : List Nat // a = row (reflect 10 99 bv2 1 6) 0 3} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s1q7 : {a : List Nat // a = row (reflect 10 99 bv2 1 7) 0 2} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s1q8 : {a : List Nat // a = row (reflect 10 99 bv2 1 8) 0 1} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s2q0 : {a : List Nat // a = row (reflect 10 99 bv2 2 0) 0 8} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s2q1 : {a : List Nat // a = row (reflect 10 99 bv2 2 1) 0 7} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s2q2 : {a : List Nat // a = row (reflect 10 99 bv2 2 2) 0 6} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s2q3 : {a : List Nat // a = row (reflect 10 99 bv2 2 3) 0 5} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s2q4 : {a : List Nat // a = row (reflect 10 99 bv2 2 4) 0 4} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s2q5 : {a : List Nat // a = row (reflect 10 99 bv2 2 5) 0 3} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s2q6 : {a : List Nat // a = row (reflect 10 99 bv2 2 6) 0 2} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s2q7 : {a : List Nat // a = row (reflect 10 99 bv2 2 7) 0 1} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s3q0 : {a : List Nat // a = row (reflect 10 99 bv2 3 0) 0 7} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s3q1 : {a : List Nat // a = row (reflect 10 99 bv2 3 1) 0 6} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s3q2 : {a : List Nat // a = row (reflect 10 99 bv2 3 2) 0 5} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s3q3 : {a : List Nat // a = row (reflect 10 99 bv2 3 3) 0 4} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s3q4 : {a : List Nat // a = row (reflect 10 99 bv2 3 4) 0 3} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s3q5 : {a : List Nat // a = row (reflect 10 99 bv2 3 5) 0 2} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s3q6 : {a : List Nat // a = row (reflect 10 99 bv2 3 6) 0 1} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s4q0 : {a : List Nat // a = row (reflect 10 99 bv2 4 0) 0 6} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s4q1 : {a : List Nat // a = row (reflect 10 99 bv2 4 1) 0 5} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s4q2 : {a : List Nat // a = row (reflect 10 99 bv2 4 2) 0 4} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s4q3 : {a : List Nat // a = row (reflect 10 99 bv2 4 3) 0 3} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s4q4 : {a : List Nat // a = row (reflect 10 99 bv2 4 4) 0 2} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s4q5 : {a : List Nat // a = row (reflect 10 99 bv2 4 5) 0 1} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s5q0 : {a : List Nat // a = row (reflect 10 99 bv2 5 0) 0 5} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s5q1 : {a : List Nat // a = row (reflect 10 99 bv2 5 1) 0 4} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s5q2 : {a : List Nat // a = row (reflect 10 99 bv2 5 2) 0 3} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s5q3 : {a : List Nat // a = row (reflect 10 99 bv2 5 3) 0 2} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s5q4 : {a : List Nat // a = row (reflect 10 99 bv2 5 4) 0 1} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s6 : {a : Plane // a = slab 10 6 (reflect 10 99 bv2)} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s7 : {a : Plane // a = slab 10 7 (reflect 10 99 bv2)} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s8 : {a : Plane // a = slab 10 8 (reflect 10 99 bv2)} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt2s9 : {a : Plane // a = slab 10 9 (reflect 10 99 bv2)} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def bt2 : Data := [[bt2s0q0.val,bt2s0q1.val,bt2s0q2.val,bt2s0q3.val,bt2s0q4.val,bt2s0q5.val,bt2s0q6.val,bt2s0q7.val,bt2s0q8.val,bt2s0q9.val],[bt2s1q0.val,bt2s1q1.val,bt2s1q2.val,bt2s1q3.val,bt2s1q4.val,bt2s1q5.val,bt2s1q6.val,bt2s1q7.val,bt2s1q8.val],[bt2s2q0.val,bt2s2q1.val,bt2s2q2.val,bt2s2q3.val,bt2s2q4.val,bt2s2q5.val,bt2s2q6.val,bt2s2q7.val],[bt2s3q0.val,bt2s3q1.val,bt2s3q2.val,bt2s3q3.val,bt2s3q4.val,bt2s3q5.val,bt2s3q6.val],[bt2s4q0.val,bt2s4q1.val,bt2s4q2.val,bt2s4q3.val,bt2s4q4.val,bt2s4q5.val],[bt2s5q0.val,bt2s5q1.val,bt2s5q2.val,bt2s5q3.val,bt2s5q4.val],bt2s6.val,bt2s7.val,bt2s8.val,bt2s9.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw2s0 : {a : Plane // a = slab 10 0 (close3 bv2 bt2)} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,bt2,bt2s0q0,bt2s0q1,bt2s0q2,bt2s0q3,bt2s0q4,bt2s0q5,bt2s0q6,bt2s0q7,bt2s0q8,bt2s0q9,bt2s1q0,bt2s1q1,bt2s1q2,bt2s1q3,bt2s1q4,bt2s1q5,bt2s1q6,bt2s1q7,bt2s1q8,bt2s2q0,bt2s2q1,bt2s2q2,bt2s2q3,bt2s2q4,bt2s2q5,bt2s2q6,bt2s2q7,bt2s3q0,bt2s3q1,bt2s3q2,bt2s3q3,bt2s3q4,bt2s3q5,bt2s3q6,bt2s4q0,bt2s4q1,bt2s4q2,bt2s4q3,bt2s4q4,bt2s4q5,bt2s5q0,bt2s5q1,bt2s5q2,bt2s5q3,bt2s5q4,bt2s6,bt2s7,bt2s8,bt2s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw2s1 : {a : Plane // a = slab 10 1 (close3 bv2 bt2)} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,bt2,bt2s0q0,bt2s0q1,bt2s0q2,bt2s0q3,bt2s0q4,bt2s0q5,bt2s0q6,bt2s0q7,bt2s0q8,bt2s0q9,bt2s1q0,bt2s1q1,bt2s1q2,bt2s1q3,bt2s1q4,bt2s1q5,bt2s1q6,bt2s1q7,bt2s1q8,bt2s2q0,bt2s2q1,bt2s2q2,bt2s2q3,bt2s2q4,bt2s2q5,bt2s2q6,bt2s2q7,bt2s3q0,bt2s3q1,bt2s3q2,bt2s3q3,bt2s3q4,bt2s3q5,bt2s3q6,bt2s4q0,bt2s4q1,bt2s4q2,bt2s4q3,bt2s4q4,bt2s4q5,bt2s5q0,bt2s5q1,bt2s5q2,bt2s5q3,bt2s5q4,bt2s6,bt2s7,bt2s8,bt2s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw2s2 : {a : Plane // a = slab 10 2 (close3 bv2 bt2)} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,bt2,bt2s0q0,bt2s0q1,bt2s0q2,bt2s0q3,bt2s0q4,bt2s0q5,bt2s0q6,bt2s0q7,bt2s0q8,bt2s0q9,bt2s1q0,bt2s1q1,bt2s1q2,bt2s1q3,bt2s1q4,bt2s1q5,bt2s1q6,bt2s1q7,bt2s1q8,bt2s2q0,bt2s2q1,bt2s2q2,bt2s2q3,bt2s2q4,bt2s2q5,bt2s2q6,bt2s2q7,bt2s3q0,bt2s3q1,bt2s3q2,bt2s3q3,bt2s3q4,bt2s3q5,bt2s3q6,bt2s4q0,bt2s4q1,bt2s4q2,bt2s4q3,bt2s4q4,bt2s4q5,bt2s5q0,bt2s5q1,bt2s5q2,bt2s5q3,bt2s5q4,bt2s6,bt2s7,bt2s8,bt2s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw2s3 : {a : Plane // a = slab 10 3 (close3 bv2 bt2)} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,bt2,bt2s0q0,bt2s0q1,bt2s0q2,bt2s0q3,bt2s0q4,bt2s0q5,bt2s0q6,bt2s0q7,bt2s0q8,bt2s0q9,bt2s1q0,bt2s1q1,bt2s1q2,bt2s1q3,bt2s1q4,bt2s1q5,bt2s1q6,bt2s1q7,bt2s1q8,bt2s2q0,bt2s2q1,bt2s2q2,bt2s2q3,bt2s2q4,bt2s2q5,bt2s2q6,bt2s2q7,bt2s3q0,bt2s3q1,bt2s3q2,bt2s3q3,bt2s3q4,bt2s3q5,bt2s3q6,bt2s4q0,bt2s4q1,bt2s4q2,bt2s4q3,bt2s4q4,bt2s4q5,bt2s5q0,bt2s5q1,bt2s5q2,bt2s5q3,bt2s5q4,bt2s6,bt2s7,bt2s8,bt2s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw2s4 : {a : Plane // a = slab 10 4 (close3 bv2 bt2)} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,bt2,bt2s0q0,bt2s0q1,bt2s0q2,bt2s0q3,bt2s0q4,bt2s0q5,bt2s0q6,bt2s0q7,bt2s0q8,bt2s0q9,bt2s1q0,bt2s1q1,bt2s1q2,bt2s1q3,bt2s1q4,bt2s1q5,bt2s1q6,bt2s1q7,bt2s1q8,bt2s2q0,bt2s2q1,bt2s2q2,bt2s2q3,bt2s2q4,bt2s2q5,bt2s2q6,bt2s2q7,bt2s3q0,bt2s3q1,bt2s3q2,bt2s3q3,bt2s3q4,bt2s3q5,bt2s3q6,bt2s4q0,bt2s4q1,bt2s4q2,bt2s4q3,bt2s4q4,bt2s4q5,bt2s5q0,bt2s5q1,bt2s5q2,bt2s5q3,bt2s5q4,bt2s6,bt2s7,bt2s8,bt2s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw2s5 : {a : Plane // a = slab 10 5 (close3 bv2 bt2)} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,bt2,bt2s0q0,bt2s0q1,bt2s0q2,bt2s0q3,bt2s0q4,bt2s0q5,bt2s0q6,bt2s0q7,bt2s0q8,bt2s0q9,bt2s1q0,bt2s1q1,bt2s1q2,bt2s1q3,bt2s1q4,bt2s1q5,bt2s1q6,bt2s1q7,bt2s1q8,bt2s2q0,bt2s2q1,bt2s2q2,bt2s2q3,bt2s2q4,bt2s2q5,bt2s2q6,bt2s2q7,bt2s3q0,bt2s3q1,bt2s3q2,bt2s3q3,bt2s3q4,bt2s3q5,bt2s3q6,bt2s4q0,bt2s4q1,bt2s4q2,bt2s4q3,bt2s4q4,bt2s4q5,bt2s5q0,bt2s5q1,bt2s5q2,bt2s5q3,bt2s5q4,bt2s6,bt2s7,bt2s8,bt2s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw2s6 : {a : Plane // a = slab 10 6 (close3 bv2 bt2)} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,bt2,bt2s0q0,bt2s0q1,bt2s0q2,bt2s0q3,bt2s0q4,bt2s0q5,bt2s0q6,bt2s0q7,bt2s0q8,bt2s0q9,bt2s1q0,bt2s1q1,bt2s1q2,bt2s1q3,bt2s1q4,bt2s1q5,bt2s1q6,bt2s1q7,bt2s1q8,bt2s2q0,bt2s2q1,bt2s2q2,bt2s2q3,bt2s2q4,bt2s2q5,bt2s2q6,bt2s2q7,bt2s3q0,bt2s3q1,bt2s3q2,bt2s3q3,bt2s3q4,bt2s3q5,bt2s3q6,bt2s4q0,bt2s4q1,bt2s4q2,bt2s4q3,bt2s4q4,bt2s4q5,bt2s5q0,bt2s5q1,bt2s5q2,bt2s5q3,bt2s5q4,bt2s6,bt2s7,bt2s8,bt2s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw2s7 : {a : Plane // a = slab 10 7 (close3 bv2 bt2)} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,bt2,bt2s0q0,bt2s0q1,bt2s0q2,bt2s0q3,bt2s0q4,bt2s0q5,bt2s0q6,bt2s0q7,bt2s0q8,bt2s0q9,bt2s1q0,bt2s1q1,bt2s1q2,bt2s1q3,bt2s1q4,bt2s1q5,bt2s1q6,bt2s1q7,bt2s1q8,bt2s2q0,bt2s2q1,bt2s2q2,bt2s2q3,bt2s2q4,bt2s2q5,bt2s2q6,bt2s2q7,bt2s3q0,bt2s3q1,bt2s3q2,bt2s3q3,bt2s3q4,bt2s3q5,bt2s3q6,bt2s4q0,bt2s4q1,bt2s4q2,bt2s4q3,bt2s4q4,bt2s4q5,bt2s5q0,bt2s5q1,bt2s5q2,bt2s5q3,bt2s5q4,bt2s6,bt2s7,bt2s8,bt2s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw2s8 : {a : Plane // a = slab 10 8 (close3 bv2 bt2)} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,bt2,bt2s0q0,bt2s0q1,bt2s0q2,bt2s0q3,bt2s0q4,bt2s0q5,bt2s0q6,bt2s0q7,bt2s0q8,bt2s0q9,bt2s1q0,bt2s1q1,bt2s1q2,bt2s1q3,bt2s1q4,bt2s1q5,bt2s1q6,bt2s1q7,bt2s1q8,bt2s2q0,bt2s2q1,bt2s2q2,bt2s2q3,bt2s2q4,bt2s2q5,bt2s2q6,bt2s2q7,bt2s3q0,bt2s3q1,bt2s3q2,bt2s3q3,bt2s3q4,bt2s3q5,bt2s3q6,bt2s4q0,bt2s4q1,bt2s4q2,bt2s4q3,bt2s4q4,bt2s4q5,bt2s5q0,bt2s5q1,bt2s5q2,bt2s5q3,bt2s5q4,bt2s6,bt2s7,bt2s8,bt2s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw2s9 : {a : Plane // a = slab 10 9 (close3 bv2 bt2)} := by
  dsimp only [id,bv2,bv2s0,bv2s1,bv2s2,bv2s3,bv2s4,bv2s5,bv2s6,bv2s7,bv2s8,bv2s9,bt2,bt2s0q0,bt2s0q1,bt2s0q2,bt2s0q3,bt2s0q4,bt2s0q5,bt2s0q6,bt2s0q7,bt2s0q8,bt2s0q9,bt2s1q0,bt2s1q1,bt2s1q2,bt2s1q3,bt2s1q4,bt2s1q5,bt2s1q6,bt2s1q7,bt2s1q8,bt2s2q0,bt2s2q1,bt2s2q2,bt2s2q3,bt2s2q4,bt2s2q5,bt2s2q6,bt2s2q7,bt2s3q0,bt2s3q1,bt2s3q2,bt2s3q3,bt2s3q4,bt2s3q5,bt2s3q6,bt2s4q0,bt2s4q1,bt2s4q2,bt2s4q3,bt2s4q4,bt2s4q5,bt2s5q0,bt2s5q1,bt2s5q2,bt2s5q3,bt2s5q4,bt2s6,bt2s7,bt2s8,bt2s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def bw2 : Data := [bw2s0.val,bw2s1.val,bw2s2.val,bw2s3.val,bw2s4.val,bw2s5.val,bw2s6.val,bw2s7.val,bw2s8.val,bw2s9.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu3s0 : {a : Plane // a = slab 10 0 (stretch bw2)} := by
  dsimp only [id,bw2,bw2s0,bw2s1,bw2s2,bw2s3,bw2s4,bw2s5,bw2s6,bw2s7,bw2s8,bw2s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu3s1 : {a : Plane // a = slab 10 1 (stretch bw2)} := by
  dsimp only [id,bw2,bw2s0,bw2s1,bw2s2,bw2s3,bw2s4,bw2s5,bw2s6,bw2s7,bw2s8,bw2s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu3s2 : {a : Plane // a = slab 10 2 (stretch bw2)} := by
  dsimp only [id,bw2,bw2s0,bw2s1,bw2s2,bw2s3,bw2s4,bw2s5,bw2s6,bw2s7,bw2s8,bw2s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu3s3 : {a : Plane // a = slab 10 3 (stretch bw2)} := by
  dsimp only [id,bw2,bw2s0,bw2s1,bw2s2,bw2s3,bw2s4,bw2s5,bw2s6,bw2s7,bw2s8,bw2s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu3s4 : {a : Plane // a = slab 10 4 (stretch bw2)} := by
  dsimp only [id,bw2,bw2s0,bw2s1,bw2s2,bw2s3,bw2s4,bw2s5,bw2s6,bw2s7,bw2s8,bw2s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu3s5 : {a : Plane // a = slab 10 5 (stretch bw2)} := by
  dsimp only [id,bw2,bw2s0,bw2s1,bw2s2,bw2s3,bw2s4,bw2s5,bw2s6,bw2s7,bw2s8,bw2s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu3s6 : {a : Plane // a = slab 10 6 (stretch bw2)} := by
  dsimp only [id,bw2,bw2s0,bw2s1,bw2s2,bw2s3,bw2s4,bw2s5,bw2s6,bw2s7,bw2s8,bw2s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu3s7 : {a : Plane // a = slab 10 7 (stretch bw2)} := by
  dsimp only [id,bw2,bw2s0,bw2s1,bw2s2,bw2s3,bw2s4,bw2s5,bw2s6,bw2s7,bw2s8,bw2s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu3s8 : {a : Plane // a = slab 10 8 (stretch bw2)} := by
  dsimp only [id,bw2,bw2s0,bw2s1,bw2s2,bw2s3,bw2s4,bw2s5,bw2s6,bw2s7,bw2s8,bw2s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu3s9 : {a : Plane // a = slab 10 9 (stretch bw2)} := by
  dsimp only [id,bw2,bw2s0,bw2s1,bw2s2,bw2s3,bw2s4,bw2s5,bw2s6,bw2s7,bw2s8,bw2s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def bu3 : Data := [bu3s0.val,bu3s1.val,bu3s2.val,bu3s3.val,bu3s4.val,bu3s5.val,bu3s6.val,bu3s7.val,bu3s8.val,bu3s9.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv3s0 : {a : Plane // a = slab 10 0 (close3 bw0 bu3)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu3,bu3s0,bu3s1,bu3s2,bu3s3,bu3s4,bu3s5,bu3s6,bu3s7,bu3s8,bu3s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv3s1 : {a : Plane // a = slab 10 1 (close3 bw0 bu3)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu3,bu3s0,bu3s1,bu3s2,bu3s3,bu3s4,bu3s5,bu3s6,bu3s7,bu3s8,bu3s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv3s2 : {a : Plane // a = slab 10 2 (close3 bw0 bu3)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu3,bu3s0,bu3s1,bu3s2,bu3s3,bu3s4,bu3s5,bu3s6,bu3s7,bu3s8,bu3s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv3s3 : {a : Plane // a = slab 10 3 (close3 bw0 bu3)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu3,bu3s0,bu3s1,bu3s2,bu3s3,bu3s4,bu3s5,bu3s6,bu3s7,bu3s8,bu3s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv3s4 : {a : Plane // a = slab 10 4 (close3 bw0 bu3)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu3,bu3s0,bu3s1,bu3s2,bu3s3,bu3s4,bu3s5,bu3s6,bu3s7,bu3s8,bu3s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv3s5 : {a : Plane // a = slab 10 5 (close3 bw0 bu3)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu3,bu3s0,bu3s1,bu3s2,bu3s3,bu3s4,bu3s5,bu3s6,bu3s7,bu3s8,bu3s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv3s6 : {a : Plane // a = slab 10 6 (close3 bw0 bu3)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu3,bu3s0,bu3s1,bu3s2,bu3s3,bu3s4,bu3s5,bu3s6,bu3s7,bu3s8,bu3s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv3s7 : {a : Plane // a = slab 10 7 (close3 bw0 bu3)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu3,bu3s0,bu3s1,bu3s2,bu3s3,bu3s4,bu3s5,bu3s6,bu3s7,bu3s8,bu3s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv3s8 : {a : Plane // a = slab 10 8 (close3 bw0 bu3)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu3,bu3s0,bu3s1,bu3s2,bu3s3,bu3s4,bu3s5,bu3s6,bu3s7,bu3s8,bu3s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv3s9 : {a : Plane // a = slab 10 9 (close3 bw0 bu3)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu3,bu3s0,bu3s1,bu3s2,bu3s3,bu3s4,bu3s5,bu3s6,bu3s7,bu3s8,bu3s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def bv3 : Data := [bv3s0.val,bv3s1.val,bv3s2.val,bv3s3.val,bv3s4.val,bv3s5.val,bv3s6.val,bv3s7.val,bv3s8.val,bv3s9.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s0q0 : {a : List Nat // a = row (reflect 10 99 bv3 0 0) 0 10} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s0q1 : {a : List Nat // a = row (reflect 10 99 bv3 0 1) 0 9} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s0q2 : {a : List Nat // a = row (reflect 10 99 bv3 0 2) 0 8} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s0q3 : {a : List Nat // a = row (reflect 10 99 bv3 0 3) 0 7} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s0q4 : {a : List Nat // a = row (reflect 10 99 bv3 0 4) 0 6} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s0q5 : {a : List Nat // a = row (reflect 10 99 bv3 0 5) 0 5} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s0q6 : {a : List Nat // a = row (reflect 10 99 bv3 0 6) 0 4} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s0q7 : {a : List Nat // a = row (reflect 10 99 bv3 0 7) 0 3} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s0q8 : {a : List Nat // a = row (reflect 10 99 bv3 0 8) 0 2} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s0q9 : {a : List Nat // a = row (reflect 10 99 bv3 0 9) 0 1} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s1q0 : {a : List Nat // a = row (reflect 10 99 bv3 1 0) 0 9} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s1q1 : {a : List Nat // a = row (reflect 10 99 bv3 1 1) 0 8} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s1q2 : {a : List Nat // a = row (reflect 10 99 bv3 1 2) 0 7} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s1q3 : {a : List Nat // a = row (reflect 10 99 bv3 1 3) 0 6} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s1q4 : {a : List Nat // a = row (reflect 10 99 bv3 1 4) 0 5} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s1q5 : {a : List Nat // a = row (reflect 10 99 bv3 1 5) 0 4} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s1q6 : {a : List Nat // a = row (reflect 10 99 bv3 1 6) 0 3} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s1q7 : {a : List Nat // a = row (reflect 10 99 bv3 1 7) 0 2} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s1q8 : {a : List Nat // a = row (reflect 10 99 bv3 1 8) 0 1} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s2q0 : {a : List Nat // a = row (reflect 10 99 bv3 2 0) 0 8} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s2q1 : {a : List Nat // a = row (reflect 10 99 bv3 2 1) 0 7} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s2q2 : {a : List Nat // a = row (reflect 10 99 bv3 2 2) 0 6} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s2q3 : {a : List Nat // a = row (reflect 10 99 bv3 2 3) 0 5} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s2q4 : {a : List Nat // a = row (reflect 10 99 bv3 2 4) 0 4} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s2q5 : {a : List Nat // a = row (reflect 10 99 bv3 2 5) 0 3} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s2q6 : {a : List Nat // a = row (reflect 10 99 bv3 2 6) 0 2} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s2q7 : {a : List Nat // a = row (reflect 10 99 bv3 2 7) 0 1} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s3q0 : {a : List Nat // a = row (reflect 10 99 bv3 3 0) 0 7} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s3q1 : {a : List Nat // a = row (reflect 10 99 bv3 3 1) 0 6} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s3q2 : {a : List Nat // a = row (reflect 10 99 bv3 3 2) 0 5} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s3q3 : {a : List Nat // a = row (reflect 10 99 bv3 3 3) 0 4} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s3q4 : {a : List Nat // a = row (reflect 10 99 bv3 3 4) 0 3} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s3q5 : {a : List Nat // a = row (reflect 10 99 bv3 3 5) 0 2} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s3q6 : {a : List Nat // a = row (reflect 10 99 bv3 3 6) 0 1} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s4q0 : {a : List Nat // a = row (reflect 10 99 bv3 4 0) 0 6} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s4q1 : {a : List Nat // a = row (reflect 10 99 bv3 4 1) 0 5} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s4q2 : {a : List Nat // a = row (reflect 10 99 bv3 4 2) 0 4} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s4q3 : {a : List Nat // a = row (reflect 10 99 bv3 4 3) 0 3} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s4q4 : {a : List Nat // a = row (reflect 10 99 bv3 4 4) 0 2} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s4q5 : {a : List Nat // a = row (reflect 10 99 bv3 4 5) 0 1} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s5q0 : {a : List Nat // a = row (reflect 10 99 bv3 5 0) 0 5} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s5q1 : {a : List Nat // a = row (reflect 10 99 bv3 5 1) 0 4} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s5q2 : {a : List Nat // a = row (reflect 10 99 bv3 5 2) 0 3} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s5q3 : {a : List Nat // a = row (reflect 10 99 bv3 5 3) 0 2} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s5q4 : {a : List Nat // a = row (reflect 10 99 bv3 5 4) 0 1} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s6 : {a : Plane // a = slab 10 6 (reflect 10 99 bv3)} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s7 : {a : Plane // a = slab 10 7 (reflect 10 99 bv3)} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s8 : {a : Plane // a = slab 10 8 (reflect 10 99 bv3)} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt3s9 : {a : Plane // a = slab 10 9 (reflect 10 99 bv3)} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def bt3 : Data := [[bt3s0q0.val,bt3s0q1.val,bt3s0q2.val,bt3s0q3.val,bt3s0q4.val,bt3s0q5.val,bt3s0q6.val,bt3s0q7.val,bt3s0q8.val,bt3s0q9.val],[bt3s1q0.val,bt3s1q1.val,bt3s1q2.val,bt3s1q3.val,bt3s1q4.val,bt3s1q5.val,bt3s1q6.val,bt3s1q7.val,bt3s1q8.val],[bt3s2q0.val,bt3s2q1.val,bt3s2q2.val,bt3s2q3.val,bt3s2q4.val,bt3s2q5.val,bt3s2q6.val,bt3s2q7.val],[bt3s3q0.val,bt3s3q1.val,bt3s3q2.val,bt3s3q3.val,bt3s3q4.val,bt3s3q5.val,bt3s3q6.val],[bt3s4q0.val,bt3s4q1.val,bt3s4q2.val,bt3s4q3.val,bt3s4q4.val,bt3s4q5.val],[bt3s5q0.val,bt3s5q1.val,bt3s5q2.val,bt3s5q3.val,bt3s5q4.val],bt3s6.val,bt3s7.val,bt3s8.val,bt3s9.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw3s0 : {a : Plane // a = slab 10 0 (close3 bv3 bt3)} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,bt3,bt3s0q0,bt3s0q1,bt3s0q2,bt3s0q3,bt3s0q4,bt3s0q5,bt3s0q6,bt3s0q7,bt3s0q8,bt3s0q9,bt3s1q0,bt3s1q1,bt3s1q2,bt3s1q3,bt3s1q4,bt3s1q5,bt3s1q6,bt3s1q7,bt3s1q8,bt3s2q0,bt3s2q1,bt3s2q2,bt3s2q3,bt3s2q4,bt3s2q5,bt3s2q6,bt3s2q7,bt3s3q0,bt3s3q1,bt3s3q2,bt3s3q3,bt3s3q4,bt3s3q5,bt3s3q6,bt3s4q0,bt3s4q1,bt3s4q2,bt3s4q3,bt3s4q4,bt3s4q5,bt3s5q0,bt3s5q1,bt3s5q2,bt3s5q3,bt3s5q4,bt3s6,bt3s7,bt3s8,bt3s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw3s1 : {a : Plane // a = slab 10 1 (close3 bv3 bt3)} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,bt3,bt3s0q0,bt3s0q1,bt3s0q2,bt3s0q3,bt3s0q4,bt3s0q5,bt3s0q6,bt3s0q7,bt3s0q8,bt3s0q9,bt3s1q0,bt3s1q1,bt3s1q2,bt3s1q3,bt3s1q4,bt3s1q5,bt3s1q6,bt3s1q7,bt3s1q8,bt3s2q0,bt3s2q1,bt3s2q2,bt3s2q3,bt3s2q4,bt3s2q5,bt3s2q6,bt3s2q7,bt3s3q0,bt3s3q1,bt3s3q2,bt3s3q3,bt3s3q4,bt3s3q5,bt3s3q6,bt3s4q0,bt3s4q1,bt3s4q2,bt3s4q3,bt3s4q4,bt3s4q5,bt3s5q0,bt3s5q1,bt3s5q2,bt3s5q3,bt3s5q4,bt3s6,bt3s7,bt3s8,bt3s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw3s2 : {a : Plane // a = slab 10 2 (close3 bv3 bt3)} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,bt3,bt3s0q0,bt3s0q1,bt3s0q2,bt3s0q3,bt3s0q4,bt3s0q5,bt3s0q6,bt3s0q7,bt3s0q8,bt3s0q9,bt3s1q0,bt3s1q1,bt3s1q2,bt3s1q3,bt3s1q4,bt3s1q5,bt3s1q6,bt3s1q7,bt3s1q8,bt3s2q0,bt3s2q1,bt3s2q2,bt3s2q3,bt3s2q4,bt3s2q5,bt3s2q6,bt3s2q7,bt3s3q0,bt3s3q1,bt3s3q2,bt3s3q3,bt3s3q4,bt3s3q5,bt3s3q6,bt3s4q0,bt3s4q1,bt3s4q2,bt3s4q3,bt3s4q4,bt3s4q5,bt3s5q0,bt3s5q1,bt3s5q2,bt3s5q3,bt3s5q4,bt3s6,bt3s7,bt3s8,bt3s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw3s3 : {a : Plane // a = slab 10 3 (close3 bv3 bt3)} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,bt3,bt3s0q0,bt3s0q1,bt3s0q2,bt3s0q3,bt3s0q4,bt3s0q5,bt3s0q6,bt3s0q7,bt3s0q8,bt3s0q9,bt3s1q0,bt3s1q1,bt3s1q2,bt3s1q3,bt3s1q4,bt3s1q5,bt3s1q6,bt3s1q7,bt3s1q8,bt3s2q0,bt3s2q1,bt3s2q2,bt3s2q3,bt3s2q4,bt3s2q5,bt3s2q6,bt3s2q7,bt3s3q0,bt3s3q1,bt3s3q2,bt3s3q3,bt3s3q4,bt3s3q5,bt3s3q6,bt3s4q0,bt3s4q1,bt3s4q2,bt3s4q3,bt3s4q4,bt3s4q5,bt3s5q0,bt3s5q1,bt3s5q2,bt3s5q3,bt3s5q4,bt3s6,bt3s7,bt3s8,bt3s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw3s4 : {a : Plane // a = slab 10 4 (close3 bv3 bt3)} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,bt3,bt3s0q0,bt3s0q1,bt3s0q2,bt3s0q3,bt3s0q4,bt3s0q5,bt3s0q6,bt3s0q7,bt3s0q8,bt3s0q9,bt3s1q0,bt3s1q1,bt3s1q2,bt3s1q3,bt3s1q4,bt3s1q5,bt3s1q6,bt3s1q7,bt3s1q8,bt3s2q0,bt3s2q1,bt3s2q2,bt3s2q3,bt3s2q4,bt3s2q5,bt3s2q6,bt3s2q7,bt3s3q0,bt3s3q1,bt3s3q2,bt3s3q3,bt3s3q4,bt3s3q5,bt3s3q6,bt3s4q0,bt3s4q1,bt3s4q2,bt3s4q3,bt3s4q4,bt3s4q5,bt3s5q0,bt3s5q1,bt3s5q2,bt3s5q3,bt3s5q4,bt3s6,bt3s7,bt3s8,bt3s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw3s5 : {a : Plane // a = slab 10 5 (close3 bv3 bt3)} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,bt3,bt3s0q0,bt3s0q1,bt3s0q2,bt3s0q3,bt3s0q4,bt3s0q5,bt3s0q6,bt3s0q7,bt3s0q8,bt3s0q9,bt3s1q0,bt3s1q1,bt3s1q2,bt3s1q3,bt3s1q4,bt3s1q5,bt3s1q6,bt3s1q7,bt3s1q8,bt3s2q0,bt3s2q1,bt3s2q2,bt3s2q3,bt3s2q4,bt3s2q5,bt3s2q6,bt3s2q7,bt3s3q0,bt3s3q1,bt3s3q2,bt3s3q3,bt3s3q4,bt3s3q5,bt3s3q6,bt3s4q0,bt3s4q1,bt3s4q2,bt3s4q3,bt3s4q4,bt3s4q5,bt3s5q0,bt3s5q1,bt3s5q2,bt3s5q3,bt3s5q4,bt3s6,bt3s7,bt3s8,bt3s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw3s6 : {a : Plane // a = slab 10 6 (close3 bv3 bt3)} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,bt3,bt3s0q0,bt3s0q1,bt3s0q2,bt3s0q3,bt3s0q4,bt3s0q5,bt3s0q6,bt3s0q7,bt3s0q8,bt3s0q9,bt3s1q0,bt3s1q1,bt3s1q2,bt3s1q3,bt3s1q4,bt3s1q5,bt3s1q6,bt3s1q7,bt3s1q8,bt3s2q0,bt3s2q1,bt3s2q2,bt3s2q3,bt3s2q4,bt3s2q5,bt3s2q6,bt3s2q7,bt3s3q0,bt3s3q1,bt3s3q2,bt3s3q3,bt3s3q4,bt3s3q5,bt3s3q6,bt3s4q0,bt3s4q1,bt3s4q2,bt3s4q3,bt3s4q4,bt3s4q5,bt3s5q0,bt3s5q1,bt3s5q2,bt3s5q3,bt3s5q4,bt3s6,bt3s7,bt3s8,bt3s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw3s7 : {a : Plane // a = slab 10 7 (close3 bv3 bt3)} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,bt3,bt3s0q0,bt3s0q1,bt3s0q2,bt3s0q3,bt3s0q4,bt3s0q5,bt3s0q6,bt3s0q7,bt3s0q8,bt3s0q9,bt3s1q0,bt3s1q1,bt3s1q2,bt3s1q3,bt3s1q4,bt3s1q5,bt3s1q6,bt3s1q7,bt3s1q8,bt3s2q0,bt3s2q1,bt3s2q2,bt3s2q3,bt3s2q4,bt3s2q5,bt3s2q6,bt3s2q7,bt3s3q0,bt3s3q1,bt3s3q2,bt3s3q3,bt3s3q4,bt3s3q5,bt3s3q6,bt3s4q0,bt3s4q1,bt3s4q2,bt3s4q3,bt3s4q4,bt3s4q5,bt3s5q0,bt3s5q1,bt3s5q2,bt3s5q3,bt3s5q4,bt3s6,bt3s7,bt3s8,bt3s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw3s8 : {a : Plane // a = slab 10 8 (close3 bv3 bt3)} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,bt3,bt3s0q0,bt3s0q1,bt3s0q2,bt3s0q3,bt3s0q4,bt3s0q5,bt3s0q6,bt3s0q7,bt3s0q8,bt3s0q9,bt3s1q0,bt3s1q1,bt3s1q2,bt3s1q3,bt3s1q4,bt3s1q5,bt3s1q6,bt3s1q7,bt3s1q8,bt3s2q0,bt3s2q1,bt3s2q2,bt3s2q3,bt3s2q4,bt3s2q5,bt3s2q6,bt3s2q7,bt3s3q0,bt3s3q1,bt3s3q2,bt3s3q3,bt3s3q4,bt3s3q5,bt3s3q6,bt3s4q0,bt3s4q1,bt3s4q2,bt3s4q3,bt3s4q4,bt3s4q5,bt3s5q0,bt3s5q1,bt3s5q2,bt3s5q3,bt3s5q4,bt3s6,bt3s7,bt3s8,bt3s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw3s9 : {a : Plane // a = slab 10 9 (close3 bv3 bt3)} := by
  dsimp only [id,bv3,bv3s0,bv3s1,bv3s2,bv3s3,bv3s4,bv3s5,bv3s6,bv3s7,bv3s8,bv3s9,bt3,bt3s0q0,bt3s0q1,bt3s0q2,bt3s0q3,bt3s0q4,bt3s0q5,bt3s0q6,bt3s0q7,bt3s0q8,bt3s0q9,bt3s1q0,bt3s1q1,bt3s1q2,bt3s1q3,bt3s1q4,bt3s1q5,bt3s1q6,bt3s1q7,bt3s1q8,bt3s2q0,bt3s2q1,bt3s2q2,bt3s2q3,bt3s2q4,bt3s2q5,bt3s2q6,bt3s2q7,bt3s3q0,bt3s3q1,bt3s3q2,bt3s3q3,bt3s3q4,bt3s3q5,bt3s3q6,bt3s4q0,bt3s4q1,bt3s4q2,bt3s4q3,bt3s4q4,bt3s4q5,bt3s5q0,bt3s5q1,bt3s5q2,bt3s5q3,bt3s5q4,bt3s6,bt3s7,bt3s8,bt3s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def bw3 : Data := [bw3s0.val,bw3s1.val,bw3s2.val,bw3s3.val,bw3s4.val,bw3s5.val,bw3s6.val,bw3s7.val,bw3s8.val,bw3s9.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu4s0 : {a : Plane // a = slab 10 0 (stretch bw3)} := by
  dsimp only [id,bw3,bw3s0,bw3s1,bw3s2,bw3s3,bw3s4,bw3s5,bw3s6,bw3s7,bw3s8,bw3s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu4s1 : {a : Plane // a = slab 10 1 (stretch bw3)} := by
  dsimp only [id,bw3,bw3s0,bw3s1,bw3s2,bw3s3,bw3s4,bw3s5,bw3s6,bw3s7,bw3s8,bw3s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu4s2 : {a : Plane // a = slab 10 2 (stretch bw3)} := by
  dsimp only [id,bw3,bw3s0,bw3s1,bw3s2,bw3s3,bw3s4,bw3s5,bw3s6,bw3s7,bw3s8,bw3s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu4s3 : {a : Plane // a = slab 10 3 (stretch bw3)} := by
  dsimp only [id,bw3,bw3s0,bw3s1,bw3s2,bw3s3,bw3s4,bw3s5,bw3s6,bw3s7,bw3s8,bw3s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu4s4 : {a : Plane // a = slab 10 4 (stretch bw3)} := by
  dsimp only [id,bw3,bw3s0,bw3s1,bw3s2,bw3s3,bw3s4,bw3s5,bw3s6,bw3s7,bw3s8,bw3s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu4s5 : {a : Plane // a = slab 10 5 (stretch bw3)} := by
  dsimp only [id,bw3,bw3s0,bw3s1,bw3s2,bw3s3,bw3s4,bw3s5,bw3s6,bw3s7,bw3s8,bw3s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu4s6 : {a : Plane // a = slab 10 6 (stretch bw3)} := by
  dsimp only [id,bw3,bw3s0,bw3s1,bw3s2,bw3s3,bw3s4,bw3s5,bw3s6,bw3s7,bw3s8,bw3s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu4s7 : {a : Plane // a = slab 10 7 (stretch bw3)} := by
  dsimp only [id,bw3,bw3s0,bw3s1,bw3s2,bw3s3,bw3s4,bw3s5,bw3s6,bw3s7,bw3s8,bw3s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu4s8 : {a : Plane // a = slab 10 8 (stretch bw3)} := by
  dsimp only [id,bw3,bw3s0,bw3s1,bw3s2,bw3s3,bw3s4,bw3s5,bw3s6,bw3s7,bw3s8,bw3s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu4s9 : {a : Plane // a = slab 10 9 (stretch bw3)} := by
  dsimp only [id,bw3,bw3s0,bw3s1,bw3s2,bw3s3,bw3s4,bw3s5,bw3s6,bw3s7,bw3s8,bw3s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def bu4 : Data := [bu4s0.val,bu4s1.val,bu4s2.val,bu4s3.val,bu4s4.val,bu4s5.val,bu4s6.val,bu4s7.val,bu4s8.val,bu4s9.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv4s0 : {a : Plane // a = slab 10 0 (close3 bw0 bu4)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu4,bu4s0,bu4s1,bu4s2,bu4s3,bu4s4,bu4s5,bu4s6,bu4s7,bu4s8,bu4s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv4s1 : {a : Plane // a = slab 10 1 (close3 bw0 bu4)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu4,bu4s0,bu4s1,bu4s2,bu4s3,bu4s4,bu4s5,bu4s6,bu4s7,bu4s8,bu4s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv4s2 : {a : Plane // a = slab 10 2 (close3 bw0 bu4)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu4,bu4s0,bu4s1,bu4s2,bu4s3,bu4s4,bu4s5,bu4s6,bu4s7,bu4s8,bu4s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv4s3 : {a : Plane // a = slab 10 3 (close3 bw0 bu4)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu4,bu4s0,bu4s1,bu4s2,bu4s3,bu4s4,bu4s5,bu4s6,bu4s7,bu4s8,bu4s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv4s4 : {a : Plane // a = slab 10 4 (close3 bw0 bu4)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu4,bu4s0,bu4s1,bu4s2,bu4s3,bu4s4,bu4s5,bu4s6,bu4s7,bu4s8,bu4s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv4s5 : {a : Plane // a = slab 10 5 (close3 bw0 bu4)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu4,bu4s0,bu4s1,bu4s2,bu4s3,bu4s4,bu4s5,bu4s6,bu4s7,bu4s8,bu4s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv4s6 : {a : Plane // a = slab 10 6 (close3 bw0 bu4)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu4,bu4s0,bu4s1,bu4s2,bu4s3,bu4s4,bu4s5,bu4s6,bu4s7,bu4s8,bu4s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv4s7 : {a : Plane // a = slab 10 7 (close3 bw0 bu4)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu4,bu4s0,bu4s1,bu4s2,bu4s3,bu4s4,bu4s5,bu4s6,bu4s7,bu4s8,bu4s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv4s8 : {a : Plane // a = slab 10 8 (close3 bw0 bu4)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu4,bu4s0,bu4s1,bu4s2,bu4s3,bu4s4,bu4s5,bu4s6,bu4s7,bu4s8,bu4s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv4s9 : {a : Plane // a = slab 10 9 (close3 bw0 bu4)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu4,bu4s0,bu4s1,bu4s2,bu4s3,bu4s4,bu4s5,bu4s6,bu4s7,bu4s8,bu4s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def bv4 : Data := [bv4s0.val,bv4s1.val,bv4s2.val,bv4s3.val,bv4s4.val,bv4s5.val,bv4s6.val,bv4s7.val,bv4s8.val,bv4s9.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s0q0 : {a : List Nat // a = row (reflect 10 99 bv4 0 0) 0 10} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s0q1 : {a : List Nat // a = row (reflect 10 99 bv4 0 1) 0 9} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s0q2 : {a : List Nat // a = row (reflect 10 99 bv4 0 2) 0 8} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s0q3 : {a : List Nat // a = row (reflect 10 99 bv4 0 3) 0 7} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s0q4 : {a : List Nat // a = row (reflect 10 99 bv4 0 4) 0 6} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s0q5 : {a : List Nat // a = row (reflect 10 99 bv4 0 5) 0 5} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s0q6 : {a : List Nat // a = row (reflect 10 99 bv4 0 6) 0 4} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s0q7 : {a : List Nat // a = row (reflect 10 99 bv4 0 7) 0 3} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s0q8 : {a : List Nat // a = row (reflect 10 99 bv4 0 8) 0 2} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s0q9 : {a : List Nat // a = row (reflect 10 99 bv4 0 9) 0 1} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s1q0 : {a : List Nat // a = row (reflect 10 99 bv4 1 0) 0 9} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s1q1 : {a : List Nat // a = row (reflect 10 99 bv4 1 1) 0 8} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s1q2 : {a : List Nat // a = row (reflect 10 99 bv4 1 2) 0 7} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s1q3 : {a : List Nat // a = row (reflect 10 99 bv4 1 3) 0 6} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s1q4 : {a : List Nat // a = row (reflect 10 99 bv4 1 4) 0 5} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s1q5 : {a : List Nat // a = row (reflect 10 99 bv4 1 5) 0 4} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s1q6 : {a : List Nat // a = row (reflect 10 99 bv4 1 6) 0 3} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s1q7 : {a : List Nat // a = row (reflect 10 99 bv4 1 7) 0 2} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s1q8 : {a : List Nat // a = row (reflect 10 99 bv4 1 8) 0 1} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s2q0 : {a : List Nat // a = row (reflect 10 99 bv4 2 0) 0 8} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s2q1 : {a : List Nat // a = row (reflect 10 99 bv4 2 1) 0 7} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s2q2 : {a : List Nat // a = row (reflect 10 99 bv4 2 2) 0 6} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s2q3 : {a : List Nat // a = row (reflect 10 99 bv4 2 3) 0 5} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s2q4 : {a : List Nat // a = row (reflect 10 99 bv4 2 4) 0 4} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s2q5 : {a : List Nat // a = row (reflect 10 99 bv4 2 5) 0 3} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s2q6 : {a : List Nat // a = row (reflect 10 99 bv4 2 6) 0 2} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s2q7 : {a : List Nat // a = row (reflect 10 99 bv4 2 7) 0 1} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s3q0 : {a : List Nat // a = row (reflect 10 99 bv4 3 0) 0 7} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s3q1 : {a : List Nat // a = row (reflect 10 99 bv4 3 1) 0 6} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s3q2 : {a : List Nat // a = row (reflect 10 99 bv4 3 2) 0 5} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s3q3 : {a : List Nat // a = row (reflect 10 99 bv4 3 3) 0 4} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s3q4 : {a : List Nat // a = row (reflect 10 99 bv4 3 4) 0 3} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s3q5 : {a : List Nat // a = row (reflect 10 99 bv4 3 5) 0 2} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s3q6 : {a : List Nat // a = row (reflect 10 99 bv4 3 6) 0 1} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s4q0 : {a : List Nat // a = row (reflect 10 99 bv4 4 0) 0 6} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s4q1 : {a : List Nat // a = row (reflect 10 99 bv4 4 1) 0 5} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s4q2 : {a : List Nat // a = row (reflect 10 99 bv4 4 2) 0 4} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s4q3 : {a : List Nat // a = row (reflect 10 99 bv4 4 3) 0 3} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s4q4 : {a : List Nat // a = row (reflect 10 99 bv4 4 4) 0 2} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s4q5 : {a : List Nat // a = row (reflect 10 99 bv4 4 5) 0 1} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s5q0 : {a : List Nat // a = row (reflect 10 99 bv4 5 0) 0 5} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s5q1 : {a : List Nat // a = row (reflect 10 99 bv4 5 1) 0 4} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s5q2 : {a : List Nat // a = row (reflect 10 99 bv4 5 2) 0 3} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s5q3 : {a : List Nat // a = row (reflect 10 99 bv4 5 3) 0 2} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s5q4 : {a : List Nat // a = row (reflect 10 99 bv4 5 4) 0 1} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s6 : {a : Plane // a = slab 10 6 (reflect 10 99 bv4)} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s7 : {a : Plane // a = slab 10 7 (reflect 10 99 bv4)} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s8 : {a : Plane // a = slab 10 8 (reflect 10 99 bv4)} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt4s9 : {a : Plane // a = slab 10 9 (reflect 10 99 bv4)} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def bt4 : Data := [[bt4s0q0.val,bt4s0q1.val,bt4s0q2.val,bt4s0q3.val,bt4s0q4.val,bt4s0q5.val,bt4s0q6.val,bt4s0q7.val,bt4s0q8.val,bt4s0q9.val],[bt4s1q0.val,bt4s1q1.val,bt4s1q2.val,bt4s1q3.val,bt4s1q4.val,bt4s1q5.val,bt4s1q6.val,bt4s1q7.val,bt4s1q8.val],[bt4s2q0.val,bt4s2q1.val,bt4s2q2.val,bt4s2q3.val,bt4s2q4.val,bt4s2q5.val,bt4s2q6.val,bt4s2q7.val],[bt4s3q0.val,bt4s3q1.val,bt4s3q2.val,bt4s3q3.val,bt4s3q4.val,bt4s3q5.val,bt4s3q6.val],[bt4s4q0.val,bt4s4q1.val,bt4s4q2.val,bt4s4q3.val,bt4s4q4.val,bt4s4q5.val],[bt4s5q0.val,bt4s5q1.val,bt4s5q2.val,bt4s5q3.val,bt4s5q4.val],bt4s6.val,bt4s7.val,bt4s8.val,bt4s9.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw4s0 : {a : Plane // a = slab 10 0 (close3 bv4 bt4)} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,bt4,bt4s0q0,bt4s0q1,bt4s0q2,bt4s0q3,bt4s0q4,bt4s0q5,bt4s0q6,bt4s0q7,bt4s0q8,bt4s0q9,bt4s1q0,bt4s1q1,bt4s1q2,bt4s1q3,bt4s1q4,bt4s1q5,bt4s1q6,bt4s1q7,bt4s1q8,bt4s2q0,bt4s2q1,bt4s2q2,bt4s2q3,bt4s2q4,bt4s2q5,bt4s2q6,bt4s2q7,bt4s3q0,bt4s3q1,bt4s3q2,bt4s3q3,bt4s3q4,bt4s3q5,bt4s3q6,bt4s4q0,bt4s4q1,bt4s4q2,bt4s4q3,bt4s4q4,bt4s4q5,bt4s5q0,bt4s5q1,bt4s5q2,bt4s5q3,bt4s5q4,bt4s6,bt4s7,bt4s8,bt4s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw4s1 : {a : Plane // a = slab 10 1 (close3 bv4 bt4)} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,bt4,bt4s0q0,bt4s0q1,bt4s0q2,bt4s0q3,bt4s0q4,bt4s0q5,bt4s0q6,bt4s0q7,bt4s0q8,bt4s0q9,bt4s1q0,bt4s1q1,bt4s1q2,bt4s1q3,bt4s1q4,bt4s1q5,bt4s1q6,bt4s1q7,bt4s1q8,bt4s2q0,bt4s2q1,bt4s2q2,bt4s2q3,bt4s2q4,bt4s2q5,bt4s2q6,bt4s2q7,bt4s3q0,bt4s3q1,bt4s3q2,bt4s3q3,bt4s3q4,bt4s3q5,bt4s3q6,bt4s4q0,bt4s4q1,bt4s4q2,bt4s4q3,bt4s4q4,bt4s4q5,bt4s5q0,bt4s5q1,bt4s5q2,bt4s5q3,bt4s5q4,bt4s6,bt4s7,bt4s8,bt4s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw4s2 : {a : Plane // a = slab 10 2 (close3 bv4 bt4)} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,bt4,bt4s0q0,bt4s0q1,bt4s0q2,bt4s0q3,bt4s0q4,bt4s0q5,bt4s0q6,bt4s0q7,bt4s0q8,bt4s0q9,bt4s1q0,bt4s1q1,bt4s1q2,bt4s1q3,bt4s1q4,bt4s1q5,bt4s1q6,bt4s1q7,bt4s1q8,bt4s2q0,bt4s2q1,bt4s2q2,bt4s2q3,bt4s2q4,bt4s2q5,bt4s2q6,bt4s2q7,bt4s3q0,bt4s3q1,bt4s3q2,bt4s3q3,bt4s3q4,bt4s3q5,bt4s3q6,bt4s4q0,bt4s4q1,bt4s4q2,bt4s4q3,bt4s4q4,bt4s4q5,bt4s5q0,bt4s5q1,bt4s5q2,bt4s5q3,bt4s5q4,bt4s6,bt4s7,bt4s8,bt4s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw4s3 : {a : Plane // a = slab 10 3 (close3 bv4 bt4)} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,bt4,bt4s0q0,bt4s0q1,bt4s0q2,bt4s0q3,bt4s0q4,bt4s0q5,bt4s0q6,bt4s0q7,bt4s0q8,bt4s0q9,bt4s1q0,bt4s1q1,bt4s1q2,bt4s1q3,bt4s1q4,bt4s1q5,bt4s1q6,bt4s1q7,bt4s1q8,bt4s2q0,bt4s2q1,bt4s2q2,bt4s2q3,bt4s2q4,bt4s2q5,bt4s2q6,bt4s2q7,bt4s3q0,bt4s3q1,bt4s3q2,bt4s3q3,bt4s3q4,bt4s3q5,bt4s3q6,bt4s4q0,bt4s4q1,bt4s4q2,bt4s4q3,bt4s4q4,bt4s4q5,bt4s5q0,bt4s5q1,bt4s5q2,bt4s5q3,bt4s5q4,bt4s6,bt4s7,bt4s8,bt4s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw4s4 : {a : Plane // a = slab 10 4 (close3 bv4 bt4)} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,bt4,bt4s0q0,bt4s0q1,bt4s0q2,bt4s0q3,bt4s0q4,bt4s0q5,bt4s0q6,bt4s0q7,bt4s0q8,bt4s0q9,bt4s1q0,bt4s1q1,bt4s1q2,bt4s1q3,bt4s1q4,bt4s1q5,bt4s1q6,bt4s1q7,bt4s1q8,bt4s2q0,bt4s2q1,bt4s2q2,bt4s2q3,bt4s2q4,bt4s2q5,bt4s2q6,bt4s2q7,bt4s3q0,bt4s3q1,bt4s3q2,bt4s3q3,bt4s3q4,bt4s3q5,bt4s3q6,bt4s4q0,bt4s4q1,bt4s4q2,bt4s4q3,bt4s4q4,bt4s4q5,bt4s5q0,bt4s5q1,bt4s5q2,bt4s5q3,bt4s5q4,bt4s6,bt4s7,bt4s8,bt4s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw4s5 : {a : Plane // a = slab 10 5 (close3 bv4 bt4)} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,bt4,bt4s0q0,bt4s0q1,bt4s0q2,bt4s0q3,bt4s0q4,bt4s0q5,bt4s0q6,bt4s0q7,bt4s0q8,bt4s0q9,bt4s1q0,bt4s1q1,bt4s1q2,bt4s1q3,bt4s1q4,bt4s1q5,bt4s1q6,bt4s1q7,bt4s1q8,bt4s2q0,bt4s2q1,bt4s2q2,bt4s2q3,bt4s2q4,bt4s2q5,bt4s2q6,bt4s2q7,bt4s3q0,bt4s3q1,bt4s3q2,bt4s3q3,bt4s3q4,bt4s3q5,bt4s3q6,bt4s4q0,bt4s4q1,bt4s4q2,bt4s4q3,bt4s4q4,bt4s4q5,bt4s5q0,bt4s5q1,bt4s5q2,bt4s5q3,bt4s5q4,bt4s6,bt4s7,bt4s8,bt4s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw4s6 : {a : Plane // a = slab 10 6 (close3 bv4 bt4)} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,bt4,bt4s0q0,bt4s0q1,bt4s0q2,bt4s0q3,bt4s0q4,bt4s0q5,bt4s0q6,bt4s0q7,bt4s0q8,bt4s0q9,bt4s1q0,bt4s1q1,bt4s1q2,bt4s1q3,bt4s1q4,bt4s1q5,bt4s1q6,bt4s1q7,bt4s1q8,bt4s2q0,bt4s2q1,bt4s2q2,bt4s2q3,bt4s2q4,bt4s2q5,bt4s2q6,bt4s2q7,bt4s3q0,bt4s3q1,bt4s3q2,bt4s3q3,bt4s3q4,bt4s3q5,bt4s3q6,bt4s4q0,bt4s4q1,bt4s4q2,bt4s4q3,bt4s4q4,bt4s4q5,bt4s5q0,bt4s5q1,bt4s5q2,bt4s5q3,bt4s5q4,bt4s6,bt4s7,bt4s8,bt4s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw4s7 : {a : Plane // a = slab 10 7 (close3 bv4 bt4)} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,bt4,bt4s0q0,bt4s0q1,bt4s0q2,bt4s0q3,bt4s0q4,bt4s0q5,bt4s0q6,bt4s0q7,bt4s0q8,bt4s0q9,bt4s1q0,bt4s1q1,bt4s1q2,bt4s1q3,bt4s1q4,bt4s1q5,bt4s1q6,bt4s1q7,bt4s1q8,bt4s2q0,bt4s2q1,bt4s2q2,bt4s2q3,bt4s2q4,bt4s2q5,bt4s2q6,bt4s2q7,bt4s3q0,bt4s3q1,bt4s3q2,bt4s3q3,bt4s3q4,bt4s3q5,bt4s3q6,bt4s4q0,bt4s4q1,bt4s4q2,bt4s4q3,bt4s4q4,bt4s4q5,bt4s5q0,bt4s5q1,bt4s5q2,bt4s5q3,bt4s5q4,bt4s6,bt4s7,bt4s8,bt4s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw4s8 : {a : Plane // a = slab 10 8 (close3 bv4 bt4)} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,bt4,bt4s0q0,bt4s0q1,bt4s0q2,bt4s0q3,bt4s0q4,bt4s0q5,bt4s0q6,bt4s0q7,bt4s0q8,bt4s0q9,bt4s1q0,bt4s1q1,bt4s1q2,bt4s1q3,bt4s1q4,bt4s1q5,bt4s1q6,bt4s1q7,bt4s1q8,bt4s2q0,bt4s2q1,bt4s2q2,bt4s2q3,bt4s2q4,bt4s2q5,bt4s2q6,bt4s2q7,bt4s3q0,bt4s3q1,bt4s3q2,bt4s3q3,bt4s3q4,bt4s3q5,bt4s3q6,bt4s4q0,bt4s4q1,bt4s4q2,bt4s4q3,bt4s4q4,bt4s4q5,bt4s5q0,bt4s5q1,bt4s5q2,bt4s5q3,bt4s5q4,bt4s6,bt4s7,bt4s8,bt4s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw4s9 : {a : Plane // a = slab 10 9 (close3 bv4 bt4)} := by
  dsimp only [id,bv4,bv4s0,bv4s1,bv4s2,bv4s3,bv4s4,bv4s5,bv4s6,bv4s7,bv4s8,bv4s9,bt4,bt4s0q0,bt4s0q1,bt4s0q2,bt4s0q3,bt4s0q4,bt4s0q5,bt4s0q6,bt4s0q7,bt4s0q8,bt4s0q9,bt4s1q0,bt4s1q1,bt4s1q2,bt4s1q3,bt4s1q4,bt4s1q5,bt4s1q6,bt4s1q7,bt4s1q8,bt4s2q0,bt4s2q1,bt4s2q2,bt4s2q3,bt4s2q4,bt4s2q5,bt4s2q6,bt4s2q7,bt4s3q0,bt4s3q1,bt4s3q2,bt4s3q3,bt4s3q4,bt4s3q5,bt4s3q6,bt4s4q0,bt4s4q1,bt4s4q2,bt4s4q3,bt4s4q4,bt4s4q5,bt4s5q0,bt4s5q1,bt4s5q2,bt4s5q3,bt4s5q4,bt4s6,bt4s7,bt4s8,bt4s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def bw4 : Data := [bw4s0.val,bw4s1.val,bw4s2.val,bw4s3.val,bw4s4.val,bw4s5.val,bw4s6.val,bw4s7.val,bw4s8.val,bw4s9.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu5s0 : {a : Plane // a = slab 10 0 (stretch bw4)} := by
  dsimp only [id,bw4,bw4s0,bw4s1,bw4s2,bw4s3,bw4s4,bw4s5,bw4s6,bw4s7,bw4s8,bw4s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu5s1 : {a : Plane // a = slab 10 1 (stretch bw4)} := by
  dsimp only [id,bw4,bw4s0,bw4s1,bw4s2,bw4s3,bw4s4,bw4s5,bw4s6,bw4s7,bw4s8,bw4s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu5s2 : {a : Plane // a = slab 10 2 (stretch bw4)} := by
  dsimp only [id,bw4,bw4s0,bw4s1,bw4s2,bw4s3,bw4s4,bw4s5,bw4s6,bw4s7,bw4s8,bw4s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu5s3 : {a : Plane // a = slab 10 3 (stretch bw4)} := by
  dsimp only [id,bw4,bw4s0,bw4s1,bw4s2,bw4s3,bw4s4,bw4s5,bw4s6,bw4s7,bw4s8,bw4s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu5s4 : {a : Plane // a = slab 10 4 (stretch bw4)} := by
  dsimp only [id,bw4,bw4s0,bw4s1,bw4s2,bw4s3,bw4s4,bw4s5,bw4s6,bw4s7,bw4s8,bw4s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu5s5 : {a : Plane // a = slab 10 5 (stretch bw4)} := by
  dsimp only [id,bw4,bw4s0,bw4s1,bw4s2,bw4s3,bw4s4,bw4s5,bw4s6,bw4s7,bw4s8,bw4s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu5s6 : {a : Plane // a = slab 10 6 (stretch bw4)} := by
  dsimp only [id,bw4,bw4s0,bw4s1,bw4s2,bw4s3,bw4s4,bw4s5,bw4s6,bw4s7,bw4s8,bw4s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu5s7 : {a : Plane // a = slab 10 7 (stretch bw4)} := by
  dsimp only [id,bw4,bw4s0,bw4s1,bw4s2,bw4s3,bw4s4,bw4s5,bw4s6,bw4s7,bw4s8,bw4s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu5s8 : {a : Plane // a = slab 10 8 (stretch bw4)} := by
  dsimp only [id,bw4,bw4s0,bw4s1,bw4s2,bw4s3,bw4s4,bw4s5,bw4s6,bw4s7,bw4s8,bw4s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu5s9 : {a : Plane // a = slab 10 9 (stretch bw4)} := by
  dsimp only [id,bw4,bw4s0,bw4s1,bw4s2,bw4s3,bw4s4,bw4s5,bw4s6,bw4s7,bw4s8,bw4s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def bu5 : Data := [bu5s0.val,bu5s1.val,bu5s2.val,bu5s3.val,bu5s4.val,bu5s5.val,bu5s6.val,bu5s7.val,bu5s8.val,bu5s9.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv5s0 : {a : Plane // a = slab 10 0 (close3 bw0 bu5)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu5,bu5s0,bu5s1,bu5s2,bu5s3,bu5s4,bu5s5,bu5s6,bu5s7,bu5s8,bu5s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv5s1 : {a : Plane // a = slab 10 1 (close3 bw0 bu5)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu5,bu5s0,bu5s1,bu5s2,bu5s3,bu5s4,bu5s5,bu5s6,bu5s7,bu5s8,bu5s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv5s2 : {a : Plane // a = slab 10 2 (close3 bw0 bu5)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu5,bu5s0,bu5s1,bu5s2,bu5s3,bu5s4,bu5s5,bu5s6,bu5s7,bu5s8,bu5s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv5s3 : {a : Plane // a = slab 10 3 (close3 bw0 bu5)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu5,bu5s0,bu5s1,bu5s2,bu5s3,bu5s4,bu5s5,bu5s6,bu5s7,bu5s8,bu5s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv5s4 : {a : Plane // a = slab 10 4 (close3 bw0 bu5)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu5,bu5s0,bu5s1,bu5s2,bu5s3,bu5s4,bu5s5,bu5s6,bu5s7,bu5s8,bu5s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv5s5 : {a : Plane // a = slab 10 5 (close3 bw0 bu5)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu5,bu5s0,bu5s1,bu5s2,bu5s3,bu5s4,bu5s5,bu5s6,bu5s7,bu5s8,bu5s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv5s6 : {a : Plane // a = slab 10 6 (close3 bw0 bu5)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu5,bu5s0,bu5s1,bu5s2,bu5s3,bu5s4,bu5s5,bu5s6,bu5s7,bu5s8,bu5s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv5s7 : {a : Plane // a = slab 10 7 (close3 bw0 bu5)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu5,bu5s0,bu5s1,bu5s2,bu5s3,bu5s4,bu5s5,bu5s6,bu5s7,bu5s8,bu5s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv5s8 : {a : Plane // a = slab 10 8 (close3 bw0 bu5)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu5,bu5s0,bu5s1,bu5s2,bu5s3,bu5s4,bu5s5,bu5s6,bu5s7,bu5s8,bu5s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv5s9 : {a : Plane // a = slab 10 9 (close3 bw0 bu5)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu5,bu5s0,bu5s1,bu5s2,bu5s3,bu5s4,bu5s5,bu5s6,bu5s7,bu5s8,bu5s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def bv5 : Data := [bv5s0.val,bv5s1.val,bv5s2.val,bv5s3.val,bv5s4.val,bv5s5.val,bv5s6.val,bv5s7.val,bv5s8.val,bv5s9.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s0q0 : {a : List Nat // a = row (reflect 10 99 bv5 0 0) 0 10} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s0q1 : {a : List Nat // a = row (reflect 10 99 bv5 0 1) 0 9} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s0q2 : {a : List Nat // a = row (reflect 10 99 bv5 0 2) 0 8} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s0q3 : {a : List Nat // a = row (reflect 10 99 bv5 0 3) 0 7} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s0q4 : {a : List Nat // a = row (reflect 10 99 bv5 0 4) 0 6} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s0q5 : {a : List Nat // a = row (reflect 10 99 bv5 0 5) 0 5} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s0q6 : {a : List Nat // a = row (reflect 10 99 bv5 0 6) 0 4} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s0q7 : {a : List Nat // a = row (reflect 10 99 bv5 0 7) 0 3} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s0q8 : {a : List Nat // a = row (reflect 10 99 bv5 0 8) 0 2} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s0q9 : {a : List Nat // a = row (reflect 10 99 bv5 0 9) 0 1} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s1q0 : {a : List Nat // a = row (reflect 10 99 bv5 1 0) 0 9} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s1q1 : {a : List Nat // a = row (reflect 10 99 bv5 1 1) 0 8} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s1q2 : {a : List Nat // a = row (reflect 10 99 bv5 1 2) 0 7} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s1q3 : {a : List Nat // a = row (reflect 10 99 bv5 1 3) 0 6} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s1q4 : {a : List Nat // a = row (reflect 10 99 bv5 1 4) 0 5} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s1q5 : {a : List Nat // a = row (reflect 10 99 bv5 1 5) 0 4} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s1q6 : {a : List Nat // a = row (reflect 10 99 bv5 1 6) 0 3} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s1q7 : {a : List Nat // a = row (reflect 10 99 bv5 1 7) 0 2} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s1q8 : {a : List Nat // a = row (reflect 10 99 bv5 1 8) 0 1} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s2q0 : {a : List Nat // a = row (reflect 10 99 bv5 2 0) 0 8} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s2q1 : {a : List Nat // a = row (reflect 10 99 bv5 2 1) 0 7} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s2q2 : {a : List Nat // a = row (reflect 10 99 bv5 2 2) 0 6} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s2q3 : {a : List Nat // a = row (reflect 10 99 bv5 2 3) 0 5} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s2q4 : {a : List Nat // a = row (reflect 10 99 bv5 2 4) 0 4} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s2q5 : {a : List Nat // a = row (reflect 10 99 bv5 2 5) 0 3} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s2q6 : {a : List Nat // a = row (reflect 10 99 bv5 2 6) 0 2} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s2q7 : {a : List Nat // a = row (reflect 10 99 bv5 2 7) 0 1} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s3q0 : {a : List Nat // a = row (reflect 10 99 bv5 3 0) 0 7} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s3q1 : {a : List Nat // a = row (reflect 10 99 bv5 3 1) 0 6} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s3q2 : {a : List Nat // a = row (reflect 10 99 bv5 3 2) 0 5} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s3q3 : {a : List Nat // a = row (reflect 10 99 bv5 3 3) 0 4} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s3q4 : {a : List Nat // a = row (reflect 10 99 bv5 3 4) 0 3} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s3q5 : {a : List Nat // a = row (reflect 10 99 bv5 3 5) 0 2} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s3q6 : {a : List Nat // a = row (reflect 10 99 bv5 3 6) 0 1} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s4q0 : {a : List Nat // a = row (reflect 10 99 bv5 4 0) 0 6} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s4q1 : {a : List Nat // a = row (reflect 10 99 bv5 4 1) 0 5} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s4q2 : {a : List Nat // a = row (reflect 10 99 bv5 4 2) 0 4} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s4q3 : {a : List Nat // a = row (reflect 10 99 bv5 4 3) 0 3} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s4q4 : {a : List Nat // a = row (reflect 10 99 bv5 4 4) 0 2} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s4q5 : {a : List Nat // a = row (reflect 10 99 bv5 4 5) 0 1} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s5q0 : {a : List Nat // a = row (reflect 10 99 bv5 5 0) 0 5} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s5q1 : {a : List Nat // a = row (reflect 10 99 bv5 5 1) 0 4} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s5q2 : {a : List Nat // a = row (reflect 10 99 bv5 5 2) 0 3} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s5q3 : {a : List Nat // a = row (reflect 10 99 bv5 5 3) 0 2} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s5q4 : {a : List Nat // a = row (reflect 10 99 bv5 5 4) 0 1} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s6 : {a : Plane // a = slab 10 6 (reflect 10 99 bv5)} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s7 : {a : Plane // a = slab 10 7 (reflect 10 99 bv5)} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s8 : {a : Plane // a = slab 10 8 (reflect 10 99 bv5)} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt5s9 : {a : Plane // a = slab 10 9 (reflect 10 99 bv5)} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def bt5 : Data := [[bt5s0q0.val,bt5s0q1.val,bt5s0q2.val,bt5s0q3.val,bt5s0q4.val,bt5s0q5.val,bt5s0q6.val,bt5s0q7.val,bt5s0q8.val,bt5s0q9.val],[bt5s1q0.val,bt5s1q1.val,bt5s1q2.val,bt5s1q3.val,bt5s1q4.val,bt5s1q5.val,bt5s1q6.val,bt5s1q7.val,bt5s1q8.val],[bt5s2q0.val,bt5s2q1.val,bt5s2q2.val,bt5s2q3.val,bt5s2q4.val,bt5s2q5.val,bt5s2q6.val,bt5s2q7.val],[bt5s3q0.val,bt5s3q1.val,bt5s3q2.val,bt5s3q3.val,bt5s3q4.val,bt5s3q5.val,bt5s3q6.val],[bt5s4q0.val,bt5s4q1.val,bt5s4q2.val,bt5s4q3.val,bt5s4q4.val,bt5s4q5.val],[bt5s5q0.val,bt5s5q1.val,bt5s5q2.val,bt5s5q3.val,bt5s5q4.val],bt5s6.val,bt5s7.val,bt5s8.val,bt5s9.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw5s0 : {a : Plane // a = slab 10 0 (close3 bv5 bt5)} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,bt5,bt5s0q0,bt5s0q1,bt5s0q2,bt5s0q3,bt5s0q4,bt5s0q5,bt5s0q6,bt5s0q7,bt5s0q8,bt5s0q9,bt5s1q0,bt5s1q1,bt5s1q2,bt5s1q3,bt5s1q4,bt5s1q5,bt5s1q6,bt5s1q7,bt5s1q8,bt5s2q0,bt5s2q1,bt5s2q2,bt5s2q3,bt5s2q4,bt5s2q5,bt5s2q6,bt5s2q7,bt5s3q0,bt5s3q1,bt5s3q2,bt5s3q3,bt5s3q4,bt5s3q5,bt5s3q6,bt5s4q0,bt5s4q1,bt5s4q2,bt5s4q3,bt5s4q4,bt5s4q5,bt5s5q0,bt5s5q1,bt5s5q2,bt5s5q3,bt5s5q4,bt5s6,bt5s7,bt5s8,bt5s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw5s1 : {a : Plane // a = slab 10 1 (close3 bv5 bt5)} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,bt5,bt5s0q0,bt5s0q1,bt5s0q2,bt5s0q3,bt5s0q4,bt5s0q5,bt5s0q6,bt5s0q7,bt5s0q8,bt5s0q9,bt5s1q0,bt5s1q1,bt5s1q2,bt5s1q3,bt5s1q4,bt5s1q5,bt5s1q6,bt5s1q7,bt5s1q8,bt5s2q0,bt5s2q1,bt5s2q2,bt5s2q3,bt5s2q4,bt5s2q5,bt5s2q6,bt5s2q7,bt5s3q0,bt5s3q1,bt5s3q2,bt5s3q3,bt5s3q4,bt5s3q5,bt5s3q6,bt5s4q0,bt5s4q1,bt5s4q2,bt5s4q3,bt5s4q4,bt5s4q5,bt5s5q0,bt5s5q1,bt5s5q2,bt5s5q3,bt5s5q4,bt5s6,bt5s7,bt5s8,bt5s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw5s2 : {a : Plane // a = slab 10 2 (close3 bv5 bt5)} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,bt5,bt5s0q0,bt5s0q1,bt5s0q2,bt5s0q3,bt5s0q4,bt5s0q5,bt5s0q6,bt5s0q7,bt5s0q8,bt5s0q9,bt5s1q0,bt5s1q1,bt5s1q2,bt5s1q3,bt5s1q4,bt5s1q5,bt5s1q6,bt5s1q7,bt5s1q8,bt5s2q0,bt5s2q1,bt5s2q2,bt5s2q3,bt5s2q4,bt5s2q5,bt5s2q6,bt5s2q7,bt5s3q0,bt5s3q1,bt5s3q2,bt5s3q3,bt5s3q4,bt5s3q5,bt5s3q6,bt5s4q0,bt5s4q1,bt5s4q2,bt5s4q3,bt5s4q4,bt5s4q5,bt5s5q0,bt5s5q1,bt5s5q2,bt5s5q3,bt5s5q4,bt5s6,bt5s7,bt5s8,bt5s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw5s3 : {a : Plane // a = slab 10 3 (close3 bv5 bt5)} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,bt5,bt5s0q0,bt5s0q1,bt5s0q2,bt5s0q3,bt5s0q4,bt5s0q5,bt5s0q6,bt5s0q7,bt5s0q8,bt5s0q9,bt5s1q0,bt5s1q1,bt5s1q2,bt5s1q3,bt5s1q4,bt5s1q5,bt5s1q6,bt5s1q7,bt5s1q8,bt5s2q0,bt5s2q1,bt5s2q2,bt5s2q3,bt5s2q4,bt5s2q5,bt5s2q6,bt5s2q7,bt5s3q0,bt5s3q1,bt5s3q2,bt5s3q3,bt5s3q4,bt5s3q5,bt5s3q6,bt5s4q0,bt5s4q1,bt5s4q2,bt5s4q3,bt5s4q4,bt5s4q5,bt5s5q0,bt5s5q1,bt5s5q2,bt5s5q3,bt5s5q4,bt5s6,bt5s7,bt5s8,bt5s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw5s4 : {a : Plane // a = slab 10 4 (close3 bv5 bt5)} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,bt5,bt5s0q0,bt5s0q1,bt5s0q2,bt5s0q3,bt5s0q4,bt5s0q5,bt5s0q6,bt5s0q7,bt5s0q8,bt5s0q9,bt5s1q0,bt5s1q1,bt5s1q2,bt5s1q3,bt5s1q4,bt5s1q5,bt5s1q6,bt5s1q7,bt5s1q8,bt5s2q0,bt5s2q1,bt5s2q2,bt5s2q3,bt5s2q4,bt5s2q5,bt5s2q6,bt5s2q7,bt5s3q0,bt5s3q1,bt5s3q2,bt5s3q3,bt5s3q4,bt5s3q5,bt5s3q6,bt5s4q0,bt5s4q1,bt5s4q2,bt5s4q3,bt5s4q4,bt5s4q5,bt5s5q0,bt5s5q1,bt5s5q2,bt5s5q3,bt5s5q4,bt5s6,bt5s7,bt5s8,bt5s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw5s5 : {a : Plane // a = slab 10 5 (close3 bv5 bt5)} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,bt5,bt5s0q0,bt5s0q1,bt5s0q2,bt5s0q3,bt5s0q4,bt5s0q5,bt5s0q6,bt5s0q7,bt5s0q8,bt5s0q9,bt5s1q0,bt5s1q1,bt5s1q2,bt5s1q3,bt5s1q4,bt5s1q5,bt5s1q6,bt5s1q7,bt5s1q8,bt5s2q0,bt5s2q1,bt5s2q2,bt5s2q3,bt5s2q4,bt5s2q5,bt5s2q6,bt5s2q7,bt5s3q0,bt5s3q1,bt5s3q2,bt5s3q3,bt5s3q4,bt5s3q5,bt5s3q6,bt5s4q0,bt5s4q1,bt5s4q2,bt5s4q3,bt5s4q4,bt5s4q5,bt5s5q0,bt5s5q1,bt5s5q2,bt5s5q3,bt5s5q4,bt5s6,bt5s7,bt5s8,bt5s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw5s6 : {a : Plane // a = slab 10 6 (close3 bv5 bt5)} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,bt5,bt5s0q0,bt5s0q1,bt5s0q2,bt5s0q3,bt5s0q4,bt5s0q5,bt5s0q6,bt5s0q7,bt5s0q8,bt5s0q9,bt5s1q0,bt5s1q1,bt5s1q2,bt5s1q3,bt5s1q4,bt5s1q5,bt5s1q6,bt5s1q7,bt5s1q8,bt5s2q0,bt5s2q1,bt5s2q2,bt5s2q3,bt5s2q4,bt5s2q5,bt5s2q6,bt5s2q7,bt5s3q0,bt5s3q1,bt5s3q2,bt5s3q3,bt5s3q4,bt5s3q5,bt5s3q6,bt5s4q0,bt5s4q1,bt5s4q2,bt5s4q3,bt5s4q4,bt5s4q5,bt5s5q0,bt5s5q1,bt5s5q2,bt5s5q3,bt5s5q4,bt5s6,bt5s7,bt5s8,bt5s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw5s7 : {a : Plane // a = slab 10 7 (close3 bv5 bt5)} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,bt5,bt5s0q0,bt5s0q1,bt5s0q2,bt5s0q3,bt5s0q4,bt5s0q5,bt5s0q6,bt5s0q7,bt5s0q8,bt5s0q9,bt5s1q0,bt5s1q1,bt5s1q2,bt5s1q3,bt5s1q4,bt5s1q5,bt5s1q6,bt5s1q7,bt5s1q8,bt5s2q0,bt5s2q1,bt5s2q2,bt5s2q3,bt5s2q4,bt5s2q5,bt5s2q6,bt5s2q7,bt5s3q0,bt5s3q1,bt5s3q2,bt5s3q3,bt5s3q4,bt5s3q5,bt5s3q6,bt5s4q0,bt5s4q1,bt5s4q2,bt5s4q3,bt5s4q4,bt5s4q5,bt5s5q0,bt5s5q1,bt5s5q2,bt5s5q3,bt5s5q4,bt5s6,bt5s7,bt5s8,bt5s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw5s8 : {a : Plane // a = slab 10 8 (close3 bv5 bt5)} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,bt5,bt5s0q0,bt5s0q1,bt5s0q2,bt5s0q3,bt5s0q4,bt5s0q5,bt5s0q6,bt5s0q7,bt5s0q8,bt5s0q9,bt5s1q0,bt5s1q1,bt5s1q2,bt5s1q3,bt5s1q4,bt5s1q5,bt5s1q6,bt5s1q7,bt5s1q8,bt5s2q0,bt5s2q1,bt5s2q2,bt5s2q3,bt5s2q4,bt5s2q5,bt5s2q6,bt5s2q7,bt5s3q0,bt5s3q1,bt5s3q2,bt5s3q3,bt5s3q4,bt5s3q5,bt5s3q6,bt5s4q0,bt5s4q1,bt5s4q2,bt5s4q3,bt5s4q4,bt5s4q5,bt5s5q0,bt5s5q1,bt5s5q2,bt5s5q3,bt5s5q4,bt5s6,bt5s7,bt5s8,bt5s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw5s9 : {a : Plane // a = slab 10 9 (close3 bv5 bt5)} := by
  dsimp only [id,bv5,bv5s0,bv5s1,bv5s2,bv5s3,bv5s4,bv5s5,bv5s6,bv5s7,bv5s8,bv5s9,bt5,bt5s0q0,bt5s0q1,bt5s0q2,bt5s0q3,bt5s0q4,bt5s0q5,bt5s0q6,bt5s0q7,bt5s0q8,bt5s0q9,bt5s1q0,bt5s1q1,bt5s1q2,bt5s1q3,bt5s1q4,bt5s1q5,bt5s1q6,bt5s1q7,bt5s1q8,bt5s2q0,bt5s2q1,bt5s2q2,bt5s2q3,bt5s2q4,bt5s2q5,bt5s2q6,bt5s2q7,bt5s3q0,bt5s3q1,bt5s3q2,bt5s3q3,bt5s3q4,bt5s3q5,bt5s3q6,bt5s4q0,bt5s4q1,bt5s4q2,bt5s4q3,bt5s4q4,bt5s4q5,bt5s5q0,bt5s5q1,bt5s5q2,bt5s5q3,bt5s5q4,bt5s6,bt5s7,bt5s8,bt5s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def bw5 : Data := [bw5s0.val,bw5s1.val,bw5s2.val,bw5s3.val,bw5s4.val,bw5s5.val,bw5s6.val,bw5s7.val,bw5s8.val,bw5s9.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu6s0 : {a : Plane // a = slab 10 0 (stretch bw5)} := by
  dsimp only [id,bw5,bw5s0,bw5s1,bw5s2,bw5s3,bw5s4,bw5s5,bw5s6,bw5s7,bw5s8,bw5s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu6s1 : {a : Plane // a = slab 10 1 (stretch bw5)} := by
  dsimp only [id,bw5,bw5s0,bw5s1,bw5s2,bw5s3,bw5s4,bw5s5,bw5s6,bw5s7,bw5s8,bw5s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu6s2 : {a : Plane // a = slab 10 2 (stretch bw5)} := by
  dsimp only [id,bw5,bw5s0,bw5s1,bw5s2,bw5s3,bw5s4,bw5s5,bw5s6,bw5s7,bw5s8,bw5s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu6s3 : {a : Plane // a = slab 10 3 (stretch bw5)} := by
  dsimp only [id,bw5,bw5s0,bw5s1,bw5s2,bw5s3,bw5s4,bw5s5,bw5s6,bw5s7,bw5s8,bw5s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu6s4 : {a : Plane // a = slab 10 4 (stretch bw5)} := by
  dsimp only [id,bw5,bw5s0,bw5s1,bw5s2,bw5s3,bw5s4,bw5s5,bw5s6,bw5s7,bw5s8,bw5s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu6s5 : {a : Plane // a = slab 10 5 (stretch bw5)} := by
  dsimp only [id,bw5,bw5s0,bw5s1,bw5s2,bw5s3,bw5s4,bw5s5,bw5s6,bw5s7,bw5s8,bw5s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu6s6 : {a : Plane // a = slab 10 6 (stretch bw5)} := by
  dsimp only [id,bw5,bw5s0,bw5s1,bw5s2,bw5s3,bw5s4,bw5s5,bw5s6,bw5s7,bw5s8,bw5s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu6s7 : {a : Plane // a = slab 10 7 (stretch bw5)} := by
  dsimp only [id,bw5,bw5s0,bw5s1,bw5s2,bw5s3,bw5s4,bw5s5,bw5s6,bw5s7,bw5s8,bw5s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu6s8 : {a : Plane // a = slab 10 8 (stretch bw5)} := by
  dsimp only [id,bw5,bw5s0,bw5s1,bw5s2,bw5s3,bw5s4,bw5s5,bw5s6,bw5s7,bw5s8,bw5s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu6s9 : {a : Plane // a = slab 10 9 (stretch bw5)} := by
  dsimp only [id,bw5,bw5s0,bw5s1,bw5s2,bw5s3,bw5s4,bw5s5,bw5s6,bw5s7,bw5s8,bw5s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def bu6 : Data := [bu6s0.val,bu6s1.val,bu6s2.val,bu6s3.val,bu6s4.val,bu6s5.val,bu6s6.val,bu6s7.val,bu6s8.val,bu6s9.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv6s0 : {a : Plane // a = slab 10 0 (close3 bw0 bu6)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu6,bu6s0,bu6s1,bu6s2,bu6s3,bu6s4,bu6s5,bu6s6,bu6s7,bu6s8,bu6s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv6s1 : {a : Plane // a = slab 10 1 (close3 bw0 bu6)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu6,bu6s0,bu6s1,bu6s2,bu6s3,bu6s4,bu6s5,bu6s6,bu6s7,bu6s8,bu6s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv6s2 : {a : Plane // a = slab 10 2 (close3 bw0 bu6)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu6,bu6s0,bu6s1,bu6s2,bu6s3,bu6s4,bu6s5,bu6s6,bu6s7,bu6s8,bu6s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv6s3 : {a : Plane // a = slab 10 3 (close3 bw0 bu6)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu6,bu6s0,bu6s1,bu6s2,bu6s3,bu6s4,bu6s5,bu6s6,bu6s7,bu6s8,bu6s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv6s4 : {a : Plane // a = slab 10 4 (close3 bw0 bu6)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu6,bu6s0,bu6s1,bu6s2,bu6s3,bu6s4,bu6s5,bu6s6,bu6s7,bu6s8,bu6s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv6s5 : {a : Plane // a = slab 10 5 (close3 bw0 bu6)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu6,bu6s0,bu6s1,bu6s2,bu6s3,bu6s4,bu6s5,bu6s6,bu6s7,bu6s8,bu6s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv6s6 : {a : Plane // a = slab 10 6 (close3 bw0 bu6)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu6,bu6s0,bu6s1,bu6s2,bu6s3,bu6s4,bu6s5,bu6s6,bu6s7,bu6s8,bu6s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv6s7 : {a : Plane // a = slab 10 7 (close3 bw0 bu6)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu6,bu6s0,bu6s1,bu6s2,bu6s3,bu6s4,bu6s5,bu6s6,bu6s7,bu6s8,bu6s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv6s8 : {a : Plane // a = slab 10 8 (close3 bw0 bu6)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu6,bu6s0,bu6s1,bu6s2,bu6s3,bu6s4,bu6s5,bu6s6,bu6s7,bu6s8,bu6s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv6s9 : {a : Plane // a = slab 10 9 (close3 bw0 bu6)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu6,bu6s0,bu6s1,bu6s2,bu6s3,bu6s4,bu6s5,bu6s6,bu6s7,bu6s8,bu6s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def bv6 : Data := [bv6s0.val,bv6s1.val,bv6s2.val,bv6s3.val,bv6s4.val,bv6s5.val,bv6s6.val,bv6s7.val,bv6s8.val,bv6s9.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s0q0 : {a : List Nat // a = row (reflect 10 99 bv6 0 0) 0 10} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s0q1 : {a : List Nat // a = row (reflect 10 99 bv6 0 1) 0 9} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s0q2 : {a : List Nat // a = row (reflect 10 99 bv6 0 2) 0 8} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s0q3 : {a : List Nat // a = row (reflect 10 99 bv6 0 3) 0 7} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s0q4 : {a : List Nat // a = row (reflect 10 99 bv6 0 4) 0 6} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s0q5 : {a : List Nat // a = row (reflect 10 99 bv6 0 5) 0 5} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s0q6 : {a : List Nat // a = row (reflect 10 99 bv6 0 6) 0 4} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s0q7 : {a : List Nat // a = row (reflect 10 99 bv6 0 7) 0 3} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s0q8 : {a : List Nat // a = row (reflect 10 99 bv6 0 8) 0 2} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s0q9 : {a : List Nat // a = row (reflect 10 99 bv6 0 9) 0 1} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s1q0 : {a : List Nat // a = row (reflect 10 99 bv6 1 0) 0 9} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s1q1 : {a : List Nat // a = row (reflect 10 99 bv6 1 1) 0 8} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s1q2 : {a : List Nat // a = row (reflect 10 99 bv6 1 2) 0 7} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s1q3 : {a : List Nat // a = row (reflect 10 99 bv6 1 3) 0 6} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s1q4 : {a : List Nat // a = row (reflect 10 99 bv6 1 4) 0 5} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s1q5 : {a : List Nat // a = row (reflect 10 99 bv6 1 5) 0 4} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s1q6 : {a : List Nat // a = row (reflect 10 99 bv6 1 6) 0 3} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s1q7 : {a : List Nat // a = row (reflect 10 99 bv6 1 7) 0 2} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s1q8 : {a : List Nat // a = row (reflect 10 99 bv6 1 8) 0 1} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s2q0 : {a : List Nat // a = row (reflect 10 99 bv6 2 0) 0 8} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s2q1 : {a : List Nat // a = row (reflect 10 99 bv6 2 1) 0 7} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s2q2 : {a : List Nat // a = row (reflect 10 99 bv6 2 2) 0 6} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s2q3 : {a : List Nat // a = row (reflect 10 99 bv6 2 3) 0 5} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s2q4 : {a : List Nat // a = row (reflect 10 99 bv6 2 4) 0 4} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s2q5 : {a : List Nat // a = row (reflect 10 99 bv6 2 5) 0 3} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s2q6 : {a : List Nat // a = row (reflect 10 99 bv6 2 6) 0 2} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s2q7 : {a : List Nat // a = row (reflect 10 99 bv6 2 7) 0 1} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s3q0 : {a : List Nat // a = row (reflect 10 99 bv6 3 0) 0 7} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s3q1 : {a : List Nat // a = row (reflect 10 99 bv6 3 1) 0 6} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s3q2 : {a : List Nat // a = row (reflect 10 99 bv6 3 2) 0 5} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s3q3 : {a : List Nat // a = row (reflect 10 99 bv6 3 3) 0 4} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s3q4 : {a : List Nat // a = row (reflect 10 99 bv6 3 4) 0 3} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s3q5 : {a : List Nat // a = row (reflect 10 99 bv6 3 5) 0 2} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s3q6 : {a : List Nat // a = row (reflect 10 99 bv6 3 6) 0 1} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s4q0 : {a : List Nat // a = row (reflect 10 99 bv6 4 0) 0 6} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s4q1 : {a : List Nat // a = row (reflect 10 99 bv6 4 1) 0 5} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s4q2 : {a : List Nat // a = row (reflect 10 99 bv6 4 2) 0 4} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s4q3 : {a : List Nat // a = row (reflect 10 99 bv6 4 3) 0 3} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s4q4 : {a : List Nat // a = row (reflect 10 99 bv6 4 4) 0 2} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s4q5 : {a : List Nat // a = row (reflect 10 99 bv6 4 5) 0 1} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s5q0 : {a : List Nat // a = row (reflect 10 99 bv6 5 0) 0 5} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s5q1 : {a : List Nat // a = row (reflect 10 99 bv6 5 1) 0 4} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s5q2 : {a : List Nat // a = row (reflect 10 99 bv6 5 2) 0 3} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s5q3 : {a : List Nat // a = row (reflect 10 99 bv6 5 3) 0 2} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s5q4 : {a : List Nat // a = row (reflect 10 99 bv6 5 4) 0 1} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s6 : {a : Plane // a = slab 10 6 (reflect 10 99 bv6)} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s7 : {a : Plane // a = slab 10 7 (reflect 10 99 bv6)} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s8 : {a : Plane // a = slab 10 8 (reflect 10 99 bv6)} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt6s9 : {a : Plane // a = slab 10 9 (reflect 10 99 bv6)} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def bt6 : Data := [[bt6s0q0.val,bt6s0q1.val,bt6s0q2.val,bt6s0q3.val,bt6s0q4.val,bt6s0q5.val,bt6s0q6.val,bt6s0q7.val,bt6s0q8.val,bt6s0q9.val],[bt6s1q0.val,bt6s1q1.val,bt6s1q2.val,bt6s1q3.val,bt6s1q4.val,bt6s1q5.val,bt6s1q6.val,bt6s1q7.val,bt6s1q8.val],[bt6s2q0.val,bt6s2q1.val,bt6s2q2.val,bt6s2q3.val,bt6s2q4.val,bt6s2q5.val,bt6s2q6.val,bt6s2q7.val],[bt6s3q0.val,bt6s3q1.val,bt6s3q2.val,bt6s3q3.val,bt6s3q4.val,bt6s3q5.val,bt6s3q6.val],[bt6s4q0.val,bt6s4q1.val,bt6s4q2.val,bt6s4q3.val,bt6s4q4.val,bt6s4q5.val],[bt6s5q0.val,bt6s5q1.val,bt6s5q2.val,bt6s5q3.val,bt6s5q4.val],bt6s6.val,bt6s7.val,bt6s8.val,bt6s9.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw6s0 : {a : Plane // a = slab 10 0 (close3 bv6 bt6)} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,bt6,bt6s0q0,bt6s0q1,bt6s0q2,bt6s0q3,bt6s0q4,bt6s0q5,bt6s0q6,bt6s0q7,bt6s0q8,bt6s0q9,bt6s1q0,bt6s1q1,bt6s1q2,bt6s1q3,bt6s1q4,bt6s1q5,bt6s1q6,bt6s1q7,bt6s1q8,bt6s2q0,bt6s2q1,bt6s2q2,bt6s2q3,bt6s2q4,bt6s2q5,bt6s2q6,bt6s2q7,bt6s3q0,bt6s3q1,bt6s3q2,bt6s3q3,bt6s3q4,bt6s3q5,bt6s3q6,bt6s4q0,bt6s4q1,bt6s4q2,bt6s4q3,bt6s4q4,bt6s4q5,bt6s5q0,bt6s5q1,bt6s5q2,bt6s5q3,bt6s5q4,bt6s6,bt6s7,bt6s8,bt6s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw6s1 : {a : Plane // a = slab 10 1 (close3 bv6 bt6)} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,bt6,bt6s0q0,bt6s0q1,bt6s0q2,bt6s0q3,bt6s0q4,bt6s0q5,bt6s0q6,bt6s0q7,bt6s0q8,bt6s0q9,bt6s1q0,bt6s1q1,bt6s1q2,bt6s1q3,bt6s1q4,bt6s1q5,bt6s1q6,bt6s1q7,bt6s1q8,bt6s2q0,bt6s2q1,bt6s2q2,bt6s2q3,bt6s2q4,bt6s2q5,bt6s2q6,bt6s2q7,bt6s3q0,bt6s3q1,bt6s3q2,bt6s3q3,bt6s3q4,bt6s3q5,bt6s3q6,bt6s4q0,bt6s4q1,bt6s4q2,bt6s4q3,bt6s4q4,bt6s4q5,bt6s5q0,bt6s5q1,bt6s5q2,bt6s5q3,bt6s5q4,bt6s6,bt6s7,bt6s8,bt6s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw6s2 : {a : Plane // a = slab 10 2 (close3 bv6 bt6)} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,bt6,bt6s0q0,bt6s0q1,bt6s0q2,bt6s0q3,bt6s0q4,bt6s0q5,bt6s0q6,bt6s0q7,bt6s0q8,bt6s0q9,bt6s1q0,bt6s1q1,bt6s1q2,bt6s1q3,bt6s1q4,bt6s1q5,bt6s1q6,bt6s1q7,bt6s1q8,bt6s2q0,bt6s2q1,bt6s2q2,bt6s2q3,bt6s2q4,bt6s2q5,bt6s2q6,bt6s2q7,bt6s3q0,bt6s3q1,bt6s3q2,bt6s3q3,bt6s3q4,bt6s3q5,bt6s3q6,bt6s4q0,bt6s4q1,bt6s4q2,bt6s4q3,bt6s4q4,bt6s4q5,bt6s5q0,bt6s5q1,bt6s5q2,bt6s5q3,bt6s5q4,bt6s6,bt6s7,bt6s8,bt6s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw6s3 : {a : Plane // a = slab 10 3 (close3 bv6 bt6)} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,bt6,bt6s0q0,bt6s0q1,bt6s0q2,bt6s0q3,bt6s0q4,bt6s0q5,bt6s0q6,bt6s0q7,bt6s0q8,bt6s0q9,bt6s1q0,bt6s1q1,bt6s1q2,bt6s1q3,bt6s1q4,bt6s1q5,bt6s1q6,bt6s1q7,bt6s1q8,bt6s2q0,bt6s2q1,bt6s2q2,bt6s2q3,bt6s2q4,bt6s2q5,bt6s2q6,bt6s2q7,bt6s3q0,bt6s3q1,bt6s3q2,bt6s3q3,bt6s3q4,bt6s3q5,bt6s3q6,bt6s4q0,bt6s4q1,bt6s4q2,bt6s4q3,bt6s4q4,bt6s4q5,bt6s5q0,bt6s5q1,bt6s5q2,bt6s5q3,bt6s5q4,bt6s6,bt6s7,bt6s8,bt6s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw6s4 : {a : Plane // a = slab 10 4 (close3 bv6 bt6)} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,bt6,bt6s0q0,bt6s0q1,bt6s0q2,bt6s0q3,bt6s0q4,bt6s0q5,bt6s0q6,bt6s0q7,bt6s0q8,bt6s0q9,bt6s1q0,bt6s1q1,bt6s1q2,bt6s1q3,bt6s1q4,bt6s1q5,bt6s1q6,bt6s1q7,bt6s1q8,bt6s2q0,bt6s2q1,bt6s2q2,bt6s2q3,bt6s2q4,bt6s2q5,bt6s2q6,bt6s2q7,bt6s3q0,bt6s3q1,bt6s3q2,bt6s3q3,bt6s3q4,bt6s3q5,bt6s3q6,bt6s4q0,bt6s4q1,bt6s4q2,bt6s4q3,bt6s4q4,bt6s4q5,bt6s5q0,bt6s5q1,bt6s5q2,bt6s5q3,bt6s5q4,bt6s6,bt6s7,bt6s8,bt6s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw6s5 : {a : Plane // a = slab 10 5 (close3 bv6 bt6)} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,bt6,bt6s0q0,bt6s0q1,bt6s0q2,bt6s0q3,bt6s0q4,bt6s0q5,bt6s0q6,bt6s0q7,bt6s0q8,bt6s0q9,bt6s1q0,bt6s1q1,bt6s1q2,bt6s1q3,bt6s1q4,bt6s1q5,bt6s1q6,bt6s1q7,bt6s1q8,bt6s2q0,bt6s2q1,bt6s2q2,bt6s2q3,bt6s2q4,bt6s2q5,bt6s2q6,bt6s2q7,bt6s3q0,bt6s3q1,bt6s3q2,bt6s3q3,bt6s3q4,bt6s3q5,bt6s3q6,bt6s4q0,bt6s4q1,bt6s4q2,bt6s4q3,bt6s4q4,bt6s4q5,bt6s5q0,bt6s5q1,bt6s5q2,bt6s5q3,bt6s5q4,bt6s6,bt6s7,bt6s8,bt6s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw6s6 : {a : Plane // a = slab 10 6 (close3 bv6 bt6)} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,bt6,bt6s0q0,bt6s0q1,bt6s0q2,bt6s0q3,bt6s0q4,bt6s0q5,bt6s0q6,bt6s0q7,bt6s0q8,bt6s0q9,bt6s1q0,bt6s1q1,bt6s1q2,bt6s1q3,bt6s1q4,bt6s1q5,bt6s1q6,bt6s1q7,bt6s1q8,bt6s2q0,bt6s2q1,bt6s2q2,bt6s2q3,bt6s2q4,bt6s2q5,bt6s2q6,bt6s2q7,bt6s3q0,bt6s3q1,bt6s3q2,bt6s3q3,bt6s3q4,bt6s3q5,bt6s3q6,bt6s4q0,bt6s4q1,bt6s4q2,bt6s4q3,bt6s4q4,bt6s4q5,bt6s5q0,bt6s5q1,bt6s5q2,bt6s5q3,bt6s5q4,bt6s6,bt6s7,bt6s8,bt6s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw6s7 : {a : Plane // a = slab 10 7 (close3 bv6 bt6)} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,bt6,bt6s0q0,bt6s0q1,bt6s0q2,bt6s0q3,bt6s0q4,bt6s0q5,bt6s0q6,bt6s0q7,bt6s0q8,bt6s0q9,bt6s1q0,bt6s1q1,bt6s1q2,bt6s1q3,bt6s1q4,bt6s1q5,bt6s1q6,bt6s1q7,bt6s1q8,bt6s2q0,bt6s2q1,bt6s2q2,bt6s2q3,bt6s2q4,bt6s2q5,bt6s2q6,bt6s2q7,bt6s3q0,bt6s3q1,bt6s3q2,bt6s3q3,bt6s3q4,bt6s3q5,bt6s3q6,bt6s4q0,bt6s4q1,bt6s4q2,bt6s4q3,bt6s4q4,bt6s4q5,bt6s5q0,bt6s5q1,bt6s5q2,bt6s5q3,bt6s5q4,bt6s6,bt6s7,bt6s8,bt6s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw6s8 : {a : Plane // a = slab 10 8 (close3 bv6 bt6)} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,bt6,bt6s0q0,bt6s0q1,bt6s0q2,bt6s0q3,bt6s0q4,bt6s0q5,bt6s0q6,bt6s0q7,bt6s0q8,bt6s0q9,bt6s1q0,bt6s1q1,bt6s1q2,bt6s1q3,bt6s1q4,bt6s1q5,bt6s1q6,bt6s1q7,bt6s1q8,bt6s2q0,bt6s2q1,bt6s2q2,bt6s2q3,bt6s2q4,bt6s2q5,bt6s2q6,bt6s2q7,bt6s3q0,bt6s3q1,bt6s3q2,bt6s3q3,bt6s3q4,bt6s3q5,bt6s3q6,bt6s4q0,bt6s4q1,bt6s4q2,bt6s4q3,bt6s4q4,bt6s4q5,bt6s5q0,bt6s5q1,bt6s5q2,bt6s5q3,bt6s5q4,bt6s6,bt6s7,bt6s8,bt6s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw6s9 : {a : Plane // a = slab 10 9 (close3 bv6 bt6)} := by
  dsimp only [id,bv6,bv6s0,bv6s1,bv6s2,bv6s3,bv6s4,bv6s5,bv6s6,bv6s7,bv6s8,bv6s9,bt6,bt6s0q0,bt6s0q1,bt6s0q2,bt6s0q3,bt6s0q4,bt6s0q5,bt6s0q6,bt6s0q7,bt6s0q8,bt6s0q9,bt6s1q0,bt6s1q1,bt6s1q2,bt6s1q3,bt6s1q4,bt6s1q5,bt6s1q6,bt6s1q7,bt6s1q8,bt6s2q0,bt6s2q1,bt6s2q2,bt6s2q3,bt6s2q4,bt6s2q5,bt6s2q6,bt6s2q7,bt6s3q0,bt6s3q1,bt6s3q2,bt6s3q3,bt6s3q4,bt6s3q5,bt6s3q6,bt6s4q0,bt6s4q1,bt6s4q2,bt6s4q3,bt6s4q4,bt6s4q5,bt6s5q0,bt6s5q1,bt6s5q2,bt6s5q3,bt6s5q4,bt6s6,bt6s7,bt6s8,bt6s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def bw6 : Data := [bw6s0.val,bw6s1.val,bw6s2.val,bw6s3.val,bw6s4.val,bw6s5.val,bw6s6.val,bw6s7.val,bw6s8.val,bw6s9.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu7s0 : {a : Plane // a = slab 10 0 (stretch bw6)} := by
  dsimp only [id,bw6,bw6s0,bw6s1,bw6s2,bw6s3,bw6s4,bw6s5,bw6s6,bw6s7,bw6s8,bw6s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu7s1 : {a : Plane // a = slab 10 1 (stretch bw6)} := by
  dsimp only [id,bw6,bw6s0,bw6s1,bw6s2,bw6s3,bw6s4,bw6s5,bw6s6,bw6s7,bw6s8,bw6s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu7s2 : {a : Plane // a = slab 10 2 (stretch bw6)} := by
  dsimp only [id,bw6,bw6s0,bw6s1,bw6s2,bw6s3,bw6s4,bw6s5,bw6s6,bw6s7,bw6s8,bw6s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu7s3 : {a : Plane // a = slab 10 3 (stretch bw6)} := by
  dsimp only [id,bw6,bw6s0,bw6s1,bw6s2,bw6s3,bw6s4,bw6s5,bw6s6,bw6s7,bw6s8,bw6s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu7s4 : {a : Plane // a = slab 10 4 (stretch bw6)} := by
  dsimp only [id,bw6,bw6s0,bw6s1,bw6s2,bw6s3,bw6s4,bw6s5,bw6s6,bw6s7,bw6s8,bw6s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu7s5 : {a : Plane // a = slab 10 5 (stretch bw6)} := by
  dsimp only [id,bw6,bw6s0,bw6s1,bw6s2,bw6s3,bw6s4,bw6s5,bw6s6,bw6s7,bw6s8,bw6s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu7s6 : {a : Plane // a = slab 10 6 (stretch bw6)} := by
  dsimp only [id,bw6,bw6s0,bw6s1,bw6s2,bw6s3,bw6s4,bw6s5,bw6s6,bw6s7,bw6s8,bw6s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu7s7 : {a : Plane // a = slab 10 7 (stretch bw6)} := by
  dsimp only [id,bw6,bw6s0,bw6s1,bw6s2,bw6s3,bw6s4,bw6s5,bw6s6,bw6s7,bw6s8,bw6s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu7s8 : {a : Plane // a = slab 10 8 (stretch bw6)} := by
  dsimp only [id,bw6,bw6s0,bw6s1,bw6s2,bw6s3,bw6s4,bw6s5,bw6s6,bw6s7,bw6s8,bw6s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bu7s9 : {a : Plane // a = slab 10 9 (stretch bw6)} := by
  dsimp only [id,bw6,bw6s0,bw6s1,bw6s2,bw6s3,bw6s4,bw6s5,bw6s6,bw6s7,bw6s8,bw6s9,stretch,spin,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def bu7 : Data := [bu7s0.val,bu7s1.val,bu7s2.val,bu7s3.val,bu7s4.val,bu7s5.val,bu7s6.val,bu7s7.val,bu7s8.val,bu7s9.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv7s0 : {a : Plane // a = slab 10 0 (close3 bw0 bu7)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu7,bu7s0,bu7s1,bu7s2,bu7s3,bu7s4,bu7s5,bu7s6,bu7s7,bu7s8,bu7s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv7s1 : {a : Plane // a = slab 10 1 (close3 bw0 bu7)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu7,bu7s0,bu7s1,bu7s2,bu7s3,bu7s4,bu7s5,bu7s6,bu7s7,bu7s8,bu7s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv7s2 : {a : Plane // a = slab 10 2 (close3 bw0 bu7)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu7,bu7s0,bu7s1,bu7s2,bu7s3,bu7s4,bu7s5,bu7s6,bu7s7,bu7s8,bu7s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv7s3 : {a : Plane // a = slab 10 3 (close3 bw0 bu7)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu7,bu7s0,bu7s1,bu7s2,bu7s3,bu7s4,bu7s5,bu7s6,bu7s7,bu7s8,bu7s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv7s4 : {a : Plane // a = slab 10 4 (close3 bw0 bu7)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu7,bu7s0,bu7s1,bu7s2,bu7s3,bu7s4,bu7s5,bu7s6,bu7s7,bu7s8,bu7s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv7s5 : {a : Plane // a = slab 10 5 (close3 bw0 bu7)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu7,bu7s0,bu7s1,bu7s2,bu7s3,bu7s4,bu7s5,bu7s6,bu7s7,bu7s8,bu7s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv7s6 : {a : Plane // a = slab 10 6 (close3 bw0 bu7)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu7,bu7s0,bu7s1,bu7s2,bu7s3,bu7s4,bu7s5,bu7s6,bu7s7,bu7s8,bu7s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv7s7 : {a : Plane // a = slab 10 7 (close3 bw0 bu7)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu7,bu7s0,bu7s1,bu7s2,bu7s3,bu7s4,bu7s5,bu7s6,bu7s7,bu7s8,bu7s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv7s8 : {a : Plane // a = slab 10 8 (close3 bw0 bu7)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu7,bu7s0,bu7s1,bu7s2,bu7s3,bu7s4,bu7s5,bu7s6,bu7s7,bu7s8,bu7s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bv7s9 : {a : Plane // a = slab 10 9 (close3 bw0 bu7)} := by
  dsimp only [id,bw0,bw0s0q0,bw0s0q1,bw0s0q2,bw0s0q3,bw0s0q4,bw0s0q5,bw0s0q6,bw0s0q7,bw0s0q8,bw0s0q9,bw0s1q0,bw0s1q1,bw0s1q2,bw0s1q3,bw0s1q4,bw0s1q5,bw0s1q6,bw0s1q7,bw0s1q8,bw0s2q0,bw0s2q1,bw0s2q2,bw0s2q3,bw0s2q4,bw0s2q5,bw0s2q6,bw0s2q7,bw0s3q0,bw0s3q1,bw0s3q2,bw0s3q3,bw0s3q4,bw0s3q5,bw0s3q6,bw0s4q0,bw0s4q1,bw0s4q2,bw0s4q3,bw0s4q4,bw0s4q5,bw0s5q0,bw0s5q1,bw0s5q2,bw0s5q3,bw0s5q4,bw0s6,bw0s7,bw0s8,bw0s9,bu7,bu7s0,bu7s1,bu7s2,bu7s3,bu7s4,bu7s5,bu7s6,bu7s7,bu7s8,bu7s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def bv7 : Data := [bv7s0.val,bv7s1.val,bv7s2.val,bv7s3.val,bv7s4.val,bv7s5.val,bv7s6.val,bv7s7.val,bv7s8.val,bv7s9.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s0q0 : {a : List Nat // a = row (reflect 10 99 bv7 0 0) 0 10} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s0q1 : {a : List Nat // a = row (reflect 10 99 bv7 0 1) 0 9} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s0q2 : {a : List Nat // a = row (reflect 10 99 bv7 0 2) 0 8} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s0q3 : {a : List Nat // a = row (reflect 10 99 bv7 0 3) 0 7} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s0q4 : {a : List Nat // a = row (reflect 10 99 bv7 0 4) 0 6} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s0q5 : {a : List Nat // a = row (reflect 10 99 bv7 0 5) 0 5} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s0q6 : {a : List Nat // a = row (reflect 10 99 bv7 0 6) 0 4} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s0q7 : {a : List Nat // a = row (reflect 10 99 bv7 0 7) 0 3} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s0q8 : {a : List Nat // a = row (reflect 10 99 bv7 0 8) 0 2} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s0q9 : {a : List Nat // a = row (reflect 10 99 bv7 0 9) 0 1} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s1q0 : {a : List Nat // a = row (reflect 10 99 bv7 1 0) 0 9} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s1q1 : {a : List Nat // a = row (reflect 10 99 bv7 1 1) 0 8} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s1q2 : {a : List Nat // a = row (reflect 10 99 bv7 1 2) 0 7} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s1q3 : {a : List Nat // a = row (reflect 10 99 bv7 1 3) 0 6} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s1q4 : {a : List Nat // a = row (reflect 10 99 bv7 1 4) 0 5} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s1q5 : {a : List Nat // a = row (reflect 10 99 bv7 1 5) 0 4} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s1q6 : {a : List Nat // a = row (reflect 10 99 bv7 1 6) 0 3} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s1q7 : {a : List Nat // a = row (reflect 10 99 bv7 1 7) 0 2} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s1q8 : {a : List Nat // a = row (reflect 10 99 bv7 1 8) 0 1} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s2q0 : {a : List Nat // a = row (reflect 10 99 bv7 2 0) 0 8} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s2q1 : {a : List Nat // a = row (reflect 10 99 bv7 2 1) 0 7} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s2q2 : {a : List Nat // a = row (reflect 10 99 bv7 2 2) 0 6} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s2q3 : {a : List Nat // a = row (reflect 10 99 bv7 2 3) 0 5} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s2q4 : {a : List Nat // a = row (reflect 10 99 bv7 2 4) 0 4} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s2q5 : {a : List Nat // a = row (reflect 10 99 bv7 2 5) 0 3} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s2q6 : {a : List Nat // a = row (reflect 10 99 bv7 2 6) 0 2} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s2q7 : {a : List Nat // a = row (reflect 10 99 bv7 2 7) 0 1} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s3q0 : {a : List Nat // a = row (reflect 10 99 bv7 3 0) 0 7} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s3q1 : {a : List Nat // a = row (reflect 10 99 bv7 3 1) 0 6} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s3q2 : {a : List Nat // a = row (reflect 10 99 bv7 3 2) 0 5} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s3q3 : {a : List Nat // a = row (reflect 10 99 bv7 3 3) 0 4} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s3q4 : {a : List Nat // a = row (reflect 10 99 bv7 3 4) 0 3} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s3q5 : {a : List Nat // a = row (reflect 10 99 bv7 3 5) 0 2} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s3q6 : {a : List Nat // a = row (reflect 10 99 bv7 3 6) 0 1} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s4q0 : {a : List Nat // a = row (reflect 10 99 bv7 4 0) 0 6} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s4q1 : {a : List Nat // a = row (reflect 10 99 bv7 4 1) 0 5} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s4q2 : {a : List Nat // a = row (reflect 10 99 bv7 4 2) 0 4} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s4q3 : {a : List Nat // a = row (reflect 10 99 bv7 4 3) 0 3} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s4q4 : {a : List Nat // a = row (reflect 10 99 bv7 4 4) 0 2} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s4q5 : {a : List Nat // a = row (reflect 10 99 bv7 4 5) 0 1} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s5q0 : {a : List Nat // a = row (reflect 10 99 bv7 5 0) 0 5} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s5q1 : {a : List Nat // a = row (reflect 10 99 bv7 5 1) 0 4} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s5q2 : {a : List Nat // a = row (reflect 10 99 bv7 5 2) 0 3} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s5q3 : {a : List Nat // a = row (reflect 10 99 bv7 5 3) 0 2} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s5q4 : {a : List Nat // a = row (reflect 10 99 bv7 5 4) 0 1} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s6 : {a : Plane // a = slab 10 6 (reflect 10 99 bv7)} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s7 : {a : Plane // a = slab 10 7 (reflect 10 99 bv7)} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s8 : {a : Plane // a = slab 10 8 (reflect 10 99 bv7)} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bt7s9 : {a : Plane // a = slab 10 9 (reflect 10 99 bv7)} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def bt7 : Data := [[bt7s0q0.val,bt7s0q1.val,bt7s0q2.val,bt7s0q3.val,bt7s0q4.val,bt7s0q5.val,bt7s0q6.val,bt7s0q7.val,bt7s0q8.val,bt7s0q9.val],[bt7s1q0.val,bt7s1q1.val,bt7s1q2.val,bt7s1q3.val,bt7s1q4.val,bt7s1q5.val,bt7s1q6.val,bt7s1q7.val,bt7s1q8.val],[bt7s2q0.val,bt7s2q1.val,bt7s2q2.val,bt7s2q3.val,bt7s2q4.val,bt7s2q5.val,bt7s2q6.val,bt7s2q7.val],[bt7s3q0.val,bt7s3q1.val,bt7s3q2.val,bt7s3q3.val,bt7s3q4.val,bt7s3q5.val,bt7s3q6.val],[bt7s4q0.val,bt7s4q1.val,bt7s4q2.val,bt7s4q3.val,bt7s4q4.val,bt7s4q5.val],[bt7s5q0.val,bt7s5q1.val,bt7s5q2.val,bt7s5q3.val,bt7s5q4.val],bt7s6.val,bt7s7.val,bt7s8.val,bt7s9.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw7s0 : {a : Plane // a = slab 10 0 (close3 bv7 bt7)} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,bt7,bt7s0q0,bt7s0q1,bt7s0q2,bt7s0q3,bt7s0q4,bt7s0q5,bt7s0q6,bt7s0q7,bt7s0q8,bt7s0q9,bt7s1q0,bt7s1q1,bt7s1q2,bt7s1q3,bt7s1q4,bt7s1q5,bt7s1q6,bt7s1q7,bt7s1q8,bt7s2q0,bt7s2q1,bt7s2q2,bt7s2q3,bt7s2q4,bt7s2q5,bt7s2q6,bt7s2q7,bt7s3q0,bt7s3q1,bt7s3q2,bt7s3q3,bt7s3q4,bt7s3q5,bt7s3q6,bt7s4q0,bt7s4q1,bt7s4q2,bt7s4q3,bt7s4q4,bt7s4q5,bt7s5q0,bt7s5q1,bt7s5q2,bt7s5q3,bt7s5q4,bt7s6,bt7s7,bt7s8,bt7s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw7s1 : {a : Plane // a = slab 10 1 (close3 bv7 bt7)} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,bt7,bt7s0q0,bt7s0q1,bt7s0q2,bt7s0q3,bt7s0q4,bt7s0q5,bt7s0q6,bt7s0q7,bt7s0q8,bt7s0q9,bt7s1q0,bt7s1q1,bt7s1q2,bt7s1q3,bt7s1q4,bt7s1q5,bt7s1q6,bt7s1q7,bt7s1q8,bt7s2q0,bt7s2q1,bt7s2q2,bt7s2q3,bt7s2q4,bt7s2q5,bt7s2q6,bt7s2q7,bt7s3q0,bt7s3q1,bt7s3q2,bt7s3q3,bt7s3q4,bt7s3q5,bt7s3q6,bt7s4q0,bt7s4q1,bt7s4q2,bt7s4q3,bt7s4q4,bt7s4q5,bt7s5q0,bt7s5q1,bt7s5q2,bt7s5q3,bt7s5q4,bt7s6,bt7s7,bt7s8,bt7s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw7s2 : {a : Plane // a = slab 10 2 (close3 bv7 bt7)} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,bt7,bt7s0q0,bt7s0q1,bt7s0q2,bt7s0q3,bt7s0q4,bt7s0q5,bt7s0q6,bt7s0q7,bt7s0q8,bt7s0q9,bt7s1q0,bt7s1q1,bt7s1q2,bt7s1q3,bt7s1q4,bt7s1q5,bt7s1q6,bt7s1q7,bt7s1q8,bt7s2q0,bt7s2q1,bt7s2q2,bt7s2q3,bt7s2q4,bt7s2q5,bt7s2q6,bt7s2q7,bt7s3q0,bt7s3q1,bt7s3q2,bt7s3q3,bt7s3q4,bt7s3q5,bt7s3q6,bt7s4q0,bt7s4q1,bt7s4q2,bt7s4q3,bt7s4q4,bt7s4q5,bt7s5q0,bt7s5q1,bt7s5q2,bt7s5q3,bt7s5q4,bt7s6,bt7s7,bt7s8,bt7s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw7s3 : {a : Plane // a = slab 10 3 (close3 bv7 bt7)} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,bt7,bt7s0q0,bt7s0q1,bt7s0q2,bt7s0q3,bt7s0q4,bt7s0q5,bt7s0q6,bt7s0q7,bt7s0q8,bt7s0q9,bt7s1q0,bt7s1q1,bt7s1q2,bt7s1q3,bt7s1q4,bt7s1q5,bt7s1q6,bt7s1q7,bt7s1q8,bt7s2q0,bt7s2q1,bt7s2q2,bt7s2q3,bt7s2q4,bt7s2q5,bt7s2q6,bt7s2q7,bt7s3q0,bt7s3q1,bt7s3q2,bt7s3q3,bt7s3q4,bt7s3q5,bt7s3q6,bt7s4q0,bt7s4q1,bt7s4q2,bt7s4q3,bt7s4q4,bt7s4q5,bt7s5q0,bt7s5q1,bt7s5q2,bt7s5q3,bt7s5q4,bt7s6,bt7s7,bt7s8,bt7s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw7s4 : {a : Plane // a = slab 10 4 (close3 bv7 bt7)} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,bt7,bt7s0q0,bt7s0q1,bt7s0q2,bt7s0q3,bt7s0q4,bt7s0q5,bt7s0q6,bt7s0q7,bt7s0q8,bt7s0q9,bt7s1q0,bt7s1q1,bt7s1q2,bt7s1q3,bt7s1q4,bt7s1q5,bt7s1q6,bt7s1q7,bt7s1q8,bt7s2q0,bt7s2q1,bt7s2q2,bt7s2q3,bt7s2q4,bt7s2q5,bt7s2q6,bt7s2q7,bt7s3q0,bt7s3q1,bt7s3q2,bt7s3q3,bt7s3q4,bt7s3q5,bt7s3q6,bt7s4q0,bt7s4q1,bt7s4q2,bt7s4q3,bt7s4q4,bt7s4q5,bt7s5q0,bt7s5q1,bt7s5q2,bt7s5q3,bt7s5q4,bt7s6,bt7s7,bt7s8,bt7s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw7s5 : {a : Plane // a = slab 10 5 (close3 bv7 bt7)} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,bt7,bt7s0q0,bt7s0q1,bt7s0q2,bt7s0q3,bt7s0q4,bt7s0q5,bt7s0q6,bt7s0q7,bt7s0q8,bt7s0q9,bt7s1q0,bt7s1q1,bt7s1q2,bt7s1q3,bt7s1q4,bt7s1q5,bt7s1q6,bt7s1q7,bt7s1q8,bt7s2q0,bt7s2q1,bt7s2q2,bt7s2q3,bt7s2q4,bt7s2q5,bt7s2q6,bt7s2q7,bt7s3q0,bt7s3q1,bt7s3q2,bt7s3q3,bt7s3q4,bt7s3q5,bt7s3q6,bt7s4q0,bt7s4q1,bt7s4q2,bt7s4q3,bt7s4q4,bt7s4q5,bt7s5q0,bt7s5q1,bt7s5q2,bt7s5q3,bt7s5q4,bt7s6,bt7s7,bt7s8,bt7s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw7s6 : {a : Plane // a = slab 10 6 (close3 bv7 bt7)} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,bt7,bt7s0q0,bt7s0q1,bt7s0q2,bt7s0q3,bt7s0q4,bt7s0q5,bt7s0q6,bt7s0q7,bt7s0q8,bt7s0q9,bt7s1q0,bt7s1q1,bt7s1q2,bt7s1q3,bt7s1q4,bt7s1q5,bt7s1q6,bt7s1q7,bt7s1q8,bt7s2q0,bt7s2q1,bt7s2q2,bt7s2q3,bt7s2q4,bt7s2q5,bt7s2q6,bt7s2q7,bt7s3q0,bt7s3q1,bt7s3q2,bt7s3q3,bt7s3q4,bt7s3q5,bt7s3q6,bt7s4q0,bt7s4q1,bt7s4q2,bt7s4q3,bt7s4q4,bt7s4q5,bt7s5q0,bt7s5q1,bt7s5q2,bt7s5q3,bt7s5q4,bt7s6,bt7s7,bt7s8,bt7s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw7s7 : {a : Plane // a = slab 10 7 (close3 bv7 bt7)} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,bt7,bt7s0q0,bt7s0q1,bt7s0q2,bt7s0q3,bt7s0q4,bt7s0q5,bt7s0q6,bt7s0q7,bt7s0q8,bt7s0q9,bt7s1q0,bt7s1q1,bt7s1q2,bt7s1q3,bt7s1q4,bt7s1q5,bt7s1q6,bt7s1q7,bt7s1q8,bt7s2q0,bt7s2q1,bt7s2q2,bt7s2q3,bt7s2q4,bt7s2q5,bt7s2q6,bt7s2q7,bt7s3q0,bt7s3q1,bt7s3q2,bt7s3q3,bt7s3q4,bt7s3q5,bt7s3q6,bt7s4q0,bt7s4q1,bt7s4q2,bt7s4q3,bt7s4q4,bt7s4q5,bt7s5q0,bt7s5q1,bt7s5q2,bt7s5q3,bt7s5q4,bt7s6,bt7s7,bt7s8,bt7s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw7s8 : {a : Plane // a = slab 10 8 (close3 bv7 bt7)} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,bt7,bt7s0q0,bt7s0q1,bt7s0q2,bt7s0q3,bt7s0q4,bt7s0q5,bt7s0q6,bt7s0q7,bt7s0q8,bt7s0q9,bt7s1q0,bt7s1q1,bt7s1q2,bt7s1q3,bt7s1q4,bt7s1q5,bt7s1q6,bt7s1q7,bt7s1q8,bt7s2q0,bt7s2q1,bt7s2q2,bt7s2q3,bt7s2q4,bt7s2q5,bt7s2q6,bt7s2q7,bt7s3q0,bt7s3q1,bt7s3q2,bt7s3q3,bt7s3q4,bt7s3q5,bt7s3q6,bt7s4q0,bt7s4q1,bt7s4q2,bt7s4q3,bt7s4q4,bt7s4q5,bt7s5q0,bt7s5q1,bt7s5q2,bt7s5q3,bt7s5q4,bt7s6,bt7s7,bt7s8,bt7s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bw7s9 : {a : Plane // a = slab 10 9 (close3 bv7 bt7)} := by
  dsimp only [id,bv7,bv7s0,bv7s1,bv7s2,bv7s3,bv7s4,bv7s5,bv7s6,bv7s7,bv7s8,bv7s9,bt7,bt7s0q0,bt7s0q1,bt7s0q2,bt7s0q3,bt7s0q4,bt7s0q5,bt7s0q6,bt7s0q7,bt7s0q8,bt7s0q9,bt7s1q0,bt7s1q1,bt7s1q2,bt7s1q3,bt7s1q4,bt7s1q5,bt7s1q6,bt7s1q7,bt7s1q8,bt7s2q0,bt7s2q1,bt7s2q2,bt7s2q3,bt7s2q4,bt7s2q5,bt7s2q6,bt7s2q7,bt7s3q0,bt7s3q1,bt7s3q2,bt7s3q3,bt7s3q4,bt7s3q5,bt7s3q6,bt7s4q0,bt7s4q1,bt7s4q2,bt7s4q3,bt7s4q4,bt7s4q5,bt7s5q0,bt7s5q1,bt7s5q2,bt7s5q3,bt7s5q4,bt7s6,bt7s7,bt7s8,bt7s9,close3,turnX,turnY,exch,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def bw7 : Data := [bw7s0.val,bw7s1.val,bw7s2.val,bw7s3.val,bw7s4.val,bw7s5.val,bw7s6.val,bw7s7.val,bw7s8.val,bw7s9.val]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def bfullp : {a : Data // a = baseGrid 10 (filled)} := by
  dsimp only [baseGrid, id,filled,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def bfull : Data := bfullp.val

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls0q0 : {a : List Nat // a = row (reflect 10 99 bfull 0 0) 0 10} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls0q1 : {a : List Nat // a = row (reflect 10 99 bfull 0 1) 0 9} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls0q2 : {a : List Nat // a = row (reflect 10 99 bfull 0 2) 0 8} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls0q3 : {a : List Nat // a = row (reflect 10 99 bfull 0 3) 0 7} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls0q4 : {a : List Nat // a = row (reflect 10 99 bfull 0 4) 0 6} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls0q5 : {a : List Nat // a = row (reflect 10 99 bfull 0 5) 0 5} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls0q6 : {a : List Nat // a = row (reflect 10 99 bfull 0 6) 0 4} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls0q7 : {a : List Nat // a = row (reflect 10 99 bfull 0 7) 0 3} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls0q8 : {a : List Nat // a = row (reflect 10 99 bfull 0 8) 0 2} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls0q9 : {a : List Nat // a = row (reflect 10 99 bfull 0 9) 0 1} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls1q0 : {a : List Nat // a = row (reflect 10 99 bfull 1 0) 0 9} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls1q1 : {a : List Nat // a = row (reflect 10 99 bfull 1 1) 0 8} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls1q2 : {a : List Nat // a = row (reflect 10 99 bfull 1 2) 0 7} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls1q3 : {a : List Nat // a = row (reflect 10 99 bfull 1 3) 0 6} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls1q4 : {a : List Nat // a = row (reflect 10 99 bfull 1 4) 0 5} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls1q5 : {a : List Nat // a = row (reflect 10 99 bfull 1 5) 0 4} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls1q6 : {a : List Nat // a = row (reflect 10 99 bfull 1 6) 0 3} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls1q7 : {a : List Nat // a = row (reflect 10 99 bfull 1 7) 0 2} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls1q8 : {a : List Nat // a = row (reflect 10 99 bfull 1 8) 0 1} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls2q0 : {a : List Nat // a = row (reflect 10 99 bfull 2 0) 0 8} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls2q1 : {a : List Nat // a = row (reflect 10 99 bfull 2 1) 0 7} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls2q2 : {a : List Nat // a = row (reflect 10 99 bfull 2 2) 0 6} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls2q3 : {a : List Nat // a = row (reflect 10 99 bfull 2 3) 0 5} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls2q4 : {a : List Nat // a = row (reflect 10 99 bfull 2 4) 0 4} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls2q5 : {a : List Nat // a = row (reflect 10 99 bfull 2 5) 0 3} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls2q6 : {a : List Nat // a = row (reflect 10 99 bfull 2 6) 0 2} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls2q7 : {a : List Nat // a = row (reflect 10 99 bfull 2 7) 0 1} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls3q0 : {a : List Nat // a = row (reflect 10 99 bfull 3 0) 0 7} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls3q1 : {a : List Nat // a = row (reflect 10 99 bfull 3 1) 0 6} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls3q2 : {a : List Nat // a = row (reflect 10 99 bfull 3 2) 0 5} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls3q3 : {a : List Nat // a = row (reflect 10 99 bfull 3 3) 0 4} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls3q4 : {a : List Nat // a = row (reflect 10 99 bfull 3 4) 0 3} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls3q5 : {a : List Nat // a = row (reflect 10 99 bfull 3 5) 0 2} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls3q6 : {a : List Nat // a = row (reflect 10 99 bfull 3 6) 0 1} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls4q0 : {a : List Nat // a = row (reflect 10 99 bfull 4 0) 0 6} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls4q1 : {a : List Nat // a = row (reflect 10 99 bfull 4 1) 0 5} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls4q2 : {a : List Nat // a = row (reflect 10 99 bfull 4 2) 0 4} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls4q3 : {a : List Nat // a = row (reflect 10 99 bfull 4 3) 0 3} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls4q4 : {a : List Nat // a = row (reflect 10 99 bfull 4 4) 0 2} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls4q5 : {a : List Nat // a = row (reflect 10 99 bfull 4 5) 0 1} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls5q0 : {a : List Nat // a = row (reflect 10 99 bfull 5 0) 0 5} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls5q1 : {a : List Nat // a = row (reflect 10 99 bfull 5 1) 0 4} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls5q2 : {a : List Nat // a = row (reflect 10 99 bfull 5 2) 0 3} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls5q3 : {a : List Nat // a = row (reflect 10 99 bfull 5 3) 0 2} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls5q4 : {a : List Nat // a = row (reflect 10 99 bfull 5 4) 0 1} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls6 : {a : Plane // a = slab 10 6 (reflect 10 99 bfull)} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls7 : {a : Plane // a = slab 10 7 (reflect 10 99 bfull)} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls8 : {a : Plane // a = slab 10 8 (reflect 10 99 bfull)} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
noncomputable def balls9 : {a : Plane // a = slab 10 9 (reflect 10 99 bfull)} := by
  dsimp only [id,bfull,bfullp,reflect,stack,reverseAt,slideY,slideX,fetch,backwards,flipZ,mover,row,slab,pick,read,ones,stripe,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMul,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceDiv,Nat.reduceXor,Nat.reduceAnd,Nat.reduceOr,gate]
  exact ⟨_,rfl⟩

noncomputable def ball : Data := [[balls0q0.val,balls0q1.val,balls0q2.val,balls0q3.val,balls0q4.val,balls0q5.val,balls0q6.val,balls0q7.val,balls0q8.val,balls0q9.val],[balls1q0.val,balls1q1.val,balls1q2.val,balls1q3.val,balls1q4.val,balls1q5.val,balls1q6.val,balls1q7.val,balls1q8.val],[balls2q0.val,balls2q1.val,balls2q2.val,balls2q3.val,balls2q4.val,balls2q5.val,balls2q6.val,balls2q7.val],[balls3q0.val,balls3q1.val,balls3q2.val,balls3q3.val,balls3q4.val,balls3q5.val,balls3q6.val],[balls4q0.val,balls4q1.val,balls4q2.val,balls4q3.val,balls4q4.val,balls4q5.val],[balls5q0.val,balls5q1.val,balls5q2.val,balls5q3.val,balls5q4.val],balls6.val,balls7.val,balls8.val,balls9.val]

theorem bSuccess : bw7 = ball := by decide +kernel
theorem bseedEq : bseed = baseGrid 10 (surface) := bseedp.property

theorem bw0Eq : bw0 = baseGrid 10 (reflect 10 99 bseed) := by
  unfold bw0
  simp only [bw0s0q0.property,bw0s0q1.property,bw0s0q2.property,bw0s0q3.property,bw0s0q4.property,bw0s0q5.property,bw0s0q6.property,bw0s0q7.property,bw0s0q8.property,bw0s0q9.property,bw0s1q0.property,bw0s1q1.property,bw0s1q2.property,bw0s1q3.property,bw0s1q4.property,bw0s1q5.property,bw0s1q6.property,bw0s1q7.property,bw0s1q8.property,bw0s2q0.property,bw0s2q1.property,bw0s2q2.property,bw0s2q3.property,bw0s2q4.property,bw0s2q5.property,bw0s2q6.property,bw0s2q7.property,bw0s3q0.property,bw0s3q1.property,bw0s3q2.property,bw0s3q3.property,bw0s3q4.property,bw0s3q5.property,bw0s3q6.property,bw0s4q0.property,bw0s4q1.property,bw0s4q2.property,bw0s4q3.property,bw0s4q4.property,bw0s4q5.property,bw0s5q0.property,bw0s5q1.property,bw0s5q2.property,bw0s5q3.property,bw0s5q4.property,bw0s6.property,bw0s7.property,bw0s8.property,bw0s9.property]
  rfl

theorem bu1Eq : bu1 = baseGrid 10 (stretch bw0) := by
  unfold bu1
  simp only [bu1s0.property,bu1s1.property,bu1s2.property,bu1s3.property,bu1s4.property,bu1s5.property,bu1s6.property,bu1s7.property,bu1s8.property,bu1s9.property]
  rfl

theorem bv1Eq : bv1 = baseGrid 10 (close3 bw0 bu1) := by
  unfold bv1
  simp only [bv1s0.property,bv1s1.property,bv1s2.property,bv1s3.property,bv1s4.property,bv1s5.property,bv1s6.property,bv1s7.property,bv1s8.property,bv1s9.property]
  rfl

theorem bt1Eq : bt1 = baseGrid 10 (reflect 10 99 bv1) := by
  unfold bt1
  simp only [bt1s0q0.property,bt1s0q1.property,bt1s0q2.property,bt1s0q3.property,bt1s0q4.property,bt1s0q5.property,bt1s0q6.property,bt1s0q7.property,bt1s0q8.property,bt1s0q9.property,bt1s1q0.property,bt1s1q1.property,bt1s1q2.property,bt1s1q3.property,bt1s1q4.property,bt1s1q5.property,bt1s1q6.property,bt1s1q7.property,bt1s1q8.property,bt1s2q0.property,bt1s2q1.property,bt1s2q2.property,bt1s2q3.property,bt1s2q4.property,bt1s2q5.property,bt1s2q6.property,bt1s2q7.property,bt1s3q0.property,bt1s3q1.property,bt1s3q2.property,bt1s3q3.property,bt1s3q4.property,bt1s3q5.property,bt1s3q6.property,bt1s4q0.property,bt1s4q1.property,bt1s4q2.property,bt1s4q3.property,bt1s4q4.property,bt1s4q5.property,bt1s5q0.property,bt1s5q1.property,bt1s5q2.property,bt1s5q3.property,bt1s5q4.property,bt1s6.property,bt1s7.property,bt1s8.property,bt1s9.property]
  rfl

theorem bw1Eq : bw1 = baseGrid 10 (close3 bv1 bt1) := by
  unfold bw1
  simp only [bw1s0.property,bw1s1.property,bw1s2.property,bw1s3.property,bw1s4.property,bw1s5.property,bw1s6.property,bw1s7.property,bw1s8.property,bw1s9.property]
  rfl

theorem bu2Eq : bu2 = baseGrid 10 (stretch bw1) := by
  unfold bu2
  simp only [bu2s0.property,bu2s1.property,bu2s2.property,bu2s3.property,bu2s4.property,bu2s5.property,bu2s6.property,bu2s7.property,bu2s8.property,bu2s9.property]
  rfl

theorem bv2Eq : bv2 = baseGrid 10 (close3 bw0 bu2) := by
  unfold bv2
  simp only [bv2s0.property,bv2s1.property,bv2s2.property,bv2s3.property,bv2s4.property,bv2s5.property,bv2s6.property,bv2s7.property,bv2s8.property,bv2s9.property]
  rfl

theorem bt2Eq : bt2 = baseGrid 10 (reflect 10 99 bv2) := by
  unfold bt2
  simp only [bt2s0q0.property,bt2s0q1.property,bt2s0q2.property,bt2s0q3.property,bt2s0q4.property,bt2s0q5.property,bt2s0q6.property,bt2s0q7.property,bt2s0q8.property,bt2s0q9.property,bt2s1q0.property,bt2s1q1.property,bt2s1q2.property,bt2s1q3.property,bt2s1q4.property,bt2s1q5.property,bt2s1q6.property,bt2s1q7.property,bt2s1q8.property,bt2s2q0.property,bt2s2q1.property,bt2s2q2.property,bt2s2q3.property,bt2s2q4.property,bt2s2q5.property,bt2s2q6.property,bt2s2q7.property,bt2s3q0.property,bt2s3q1.property,bt2s3q2.property,bt2s3q3.property,bt2s3q4.property,bt2s3q5.property,bt2s3q6.property,bt2s4q0.property,bt2s4q1.property,bt2s4q2.property,bt2s4q3.property,bt2s4q4.property,bt2s4q5.property,bt2s5q0.property,bt2s5q1.property,bt2s5q2.property,bt2s5q3.property,bt2s5q4.property,bt2s6.property,bt2s7.property,bt2s8.property,bt2s9.property]
  rfl

theorem bw2Eq : bw2 = baseGrid 10 (close3 bv2 bt2) := by
  unfold bw2
  simp only [bw2s0.property,bw2s1.property,bw2s2.property,bw2s3.property,bw2s4.property,bw2s5.property,bw2s6.property,bw2s7.property,bw2s8.property,bw2s9.property]
  rfl

theorem bu3Eq : bu3 = baseGrid 10 (stretch bw2) := by
  unfold bu3
  simp only [bu3s0.property,bu3s1.property,bu3s2.property,bu3s3.property,bu3s4.property,bu3s5.property,bu3s6.property,bu3s7.property,bu3s8.property,bu3s9.property]
  rfl

theorem bv3Eq : bv3 = baseGrid 10 (close3 bw0 bu3) := by
  unfold bv3
  simp only [bv3s0.property,bv3s1.property,bv3s2.property,bv3s3.property,bv3s4.property,bv3s5.property,bv3s6.property,bv3s7.property,bv3s8.property,bv3s9.property]
  rfl

theorem bt3Eq : bt3 = baseGrid 10 (reflect 10 99 bv3) := by
  unfold bt3
  simp only [bt3s0q0.property,bt3s0q1.property,bt3s0q2.property,bt3s0q3.property,bt3s0q4.property,bt3s0q5.property,bt3s0q6.property,bt3s0q7.property,bt3s0q8.property,bt3s0q9.property,bt3s1q0.property,bt3s1q1.property,bt3s1q2.property,bt3s1q3.property,bt3s1q4.property,bt3s1q5.property,bt3s1q6.property,bt3s1q7.property,bt3s1q8.property,bt3s2q0.property,bt3s2q1.property,bt3s2q2.property,bt3s2q3.property,bt3s2q4.property,bt3s2q5.property,bt3s2q6.property,bt3s2q7.property,bt3s3q0.property,bt3s3q1.property,bt3s3q2.property,bt3s3q3.property,bt3s3q4.property,bt3s3q5.property,bt3s3q6.property,bt3s4q0.property,bt3s4q1.property,bt3s4q2.property,bt3s4q3.property,bt3s4q4.property,bt3s4q5.property,bt3s5q0.property,bt3s5q1.property,bt3s5q2.property,bt3s5q3.property,bt3s5q4.property,bt3s6.property,bt3s7.property,bt3s8.property,bt3s9.property]
  rfl

theorem bw3Eq : bw3 = baseGrid 10 (close3 bv3 bt3) := by
  unfold bw3
  simp only [bw3s0.property,bw3s1.property,bw3s2.property,bw3s3.property,bw3s4.property,bw3s5.property,bw3s6.property,bw3s7.property,bw3s8.property,bw3s9.property]
  rfl

theorem bu4Eq : bu4 = baseGrid 10 (stretch bw3) := by
  unfold bu4
  simp only [bu4s0.property,bu4s1.property,bu4s2.property,bu4s3.property,bu4s4.property,bu4s5.property,bu4s6.property,bu4s7.property,bu4s8.property,bu4s9.property]
  rfl

theorem bv4Eq : bv4 = baseGrid 10 (close3 bw0 bu4) := by
  unfold bv4
  simp only [bv4s0.property,bv4s1.property,bv4s2.property,bv4s3.property,bv4s4.property,bv4s5.property,bv4s6.property,bv4s7.property,bv4s8.property,bv4s9.property]
  rfl

theorem bt4Eq : bt4 = baseGrid 10 (reflect 10 99 bv4) := by
  unfold bt4
  simp only [bt4s0q0.property,bt4s0q1.property,bt4s0q2.property,bt4s0q3.property,bt4s0q4.property,bt4s0q5.property,bt4s0q6.property,bt4s0q7.property,bt4s0q8.property,bt4s0q9.property,bt4s1q0.property,bt4s1q1.property,bt4s1q2.property,bt4s1q3.property,bt4s1q4.property,bt4s1q5.property,bt4s1q6.property,bt4s1q7.property,bt4s1q8.property,bt4s2q0.property,bt4s2q1.property,bt4s2q2.property,bt4s2q3.property,bt4s2q4.property,bt4s2q5.property,bt4s2q6.property,bt4s2q7.property,bt4s3q0.property,bt4s3q1.property,bt4s3q2.property,bt4s3q3.property,bt4s3q4.property,bt4s3q5.property,bt4s3q6.property,bt4s4q0.property,bt4s4q1.property,bt4s4q2.property,bt4s4q3.property,bt4s4q4.property,bt4s4q5.property,bt4s5q0.property,bt4s5q1.property,bt4s5q2.property,bt4s5q3.property,bt4s5q4.property,bt4s6.property,bt4s7.property,bt4s8.property,bt4s9.property]
  rfl

theorem bw4Eq : bw4 = baseGrid 10 (close3 bv4 bt4) := by
  unfold bw4
  simp only [bw4s0.property,bw4s1.property,bw4s2.property,bw4s3.property,bw4s4.property,bw4s5.property,bw4s6.property,bw4s7.property,bw4s8.property,bw4s9.property]
  rfl

theorem bu5Eq : bu5 = baseGrid 10 (stretch bw4) := by
  unfold bu5
  simp only [bu5s0.property,bu5s1.property,bu5s2.property,bu5s3.property,bu5s4.property,bu5s5.property,bu5s6.property,bu5s7.property,bu5s8.property,bu5s9.property]
  rfl

theorem bv5Eq : bv5 = baseGrid 10 (close3 bw0 bu5) := by
  unfold bv5
  simp only [bv5s0.property,bv5s1.property,bv5s2.property,bv5s3.property,bv5s4.property,bv5s5.property,bv5s6.property,bv5s7.property,bv5s8.property,bv5s9.property]
  rfl

theorem bt5Eq : bt5 = baseGrid 10 (reflect 10 99 bv5) := by
  unfold bt5
  simp only [bt5s0q0.property,bt5s0q1.property,bt5s0q2.property,bt5s0q3.property,bt5s0q4.property,bt5s0q5.property,bt5s0q6.property,bt5s0q7.property,bt5s0q8.property,bt5s0q9.property,bt5s1q0.property,bt5s1q1.property,bt5s1q2.property,bt5s1q3.property,bt5s1q4.property,bt5s1q5.property,bt5s1q6.property,bt5s1q7.property,bt5s1q8.property,bt5s2q0.property,bt5s2q1.property,bt5s2q2.property,bt5s2q3.property,bt5s2q4.property,bt5s2q5.property,bt5s2q6.property,bt5s2q7.property,bt5s3q0.property,bt5s3q1.property,bt5s3q2.property,bt5s3q3.property,bt5s3q4.property,bt5s3q5.property,bt5s3q6.property,bt5s4q0.property,bt5s4q1.property,bt5s4q2.property,bt5s4q3.property,bt5s4q4.property,bt5s4q5.property,bt5s5q0.property,bt5s5q1.property,bt5s5q2.property,bt5s5q3.property,bt5s5q4.property,bt5s6.property,bt5s7.property,bt5s8.property,bt5s9.property]
  rfl

theorem bw5Eq : bw5 = baseGrid 10 (close3 bv5 bt5) := by
  unfold bw5
  simp only [bw5s0.property,bw5s1.property,bw5s2.property,bw5s3.property,bw5s4.property,bw5s5.property,bw5s6.property,bw5s7.property,bw5s8.property,bw5s9.property]
  rfl

theorem bu6Eq : bu6 = baseGrid 10 (stretch bw5) := by
  unfold bu6
  simp only [bu6s0.property,bu6s1.property,bu6s2.property,bu6s3.property,bu6s4.property,bu6s5.property,bu6s6.property,bu6s7.property,bu6s8.property,bu6s9.property]
  rfl

theorem bv6Eq : bv6 = baseGrid 10 (close3 bw0 bu6) := by
  unfold bv6
  simp only [bv6s0.property,bv6s1.property,bv6s2.property,bv6s3.property,bv6s4.property,bv6s5.property,bv6s6.property,bv6s7.property,bv6s8.property,bv6s9.property]
  rfl

theorem bt6Eq : bt6 = baseGrid 10 (reflect 10 99 bv6) := by
  unfold bt6
  simp only [bt6s0q0.property,bt6s0q1.property,bt6s0q2.property,bt6s0q3.property,bt6s0q4.property,bt6s0q5.property,bt6s0q6.property,bt6s0q7.property,bt6s0q8.property,bt6s0q9.property,bt6s1q0.property,bt6s1q1.property,bt6s1q2.property,bt6s1q3.property,bt6s1q4.property,bt6s1q5.property,bt6s1q6.property,bt6s1q7.property,bt6s1q8.property,bt6s2q0.property,bt6s2q1.property,bt6s2q2.property,bt6s2q3.property,bt6s2q4.property,bt6s2q5.property,bt6s2q6.property,bt6s2q7.property,bt6s3q0.property,bt6s3q1.property,bt6s3q2.property,bt6s3q3.property,bt6s3q4.property,bt6s3q5.property,bt6s3q6.property,bt6s4q0.property,bt6s4q1.property,bt6s4q2.property,bt6s4q3.property,bt6s4q4.property,bt6s4q5.property,bt6s5q0.property,bt6s5q1.property,bt6s5q2.property,bt6s5q3.property,bt6s5q4.property,bt6s6.property,bt6s7.property,bt6s8.property,bt6s9.property]
  rfl

theorem bw6Eq : bw6 = baseGrid 10 (close3 bv6 bt6) := by
  unfold bw6
  simp only [bw6s0.property,bw6s1.property,bw6s2.property,bw6s3.property,bw6s4.property,bw6s5.property,bw6s6.property,bw6s7.property,bw6s8.property,bw6s9.property]
  rfl

theorem bu7Eq : bu7 = baseGrid 10 (stretch bw6) := by
  unfold bu7
  simp only [bu7s0.property,bu7s1.property,bu7s2.property,bu7s3.property,bu7s4.property,bu7s5.property,bu7s6.property,bu7s7.property,bu7s8.property,bu7s9.property]
  rfl

theorem bv7Eq : bv7 = baseGrid 10 (close3 bw0 bu7) := by
  unfold bv7
  simp only [bv7s0.property,bv7s1.property,bv7s2.property,bv7s3.property,bv7s4.property,bv7s5.property,bv7s6.property,bv7s7.property,bv7s8.property,bv7s9.property]
  rfl

theorem bt7Eq : bt7 = baseGrid 10 (reflect 10 99 bv7) := by
  unfold bt7
  simp only [bt7s0q0.property,bt7s0q1.property,bt7s0q2.property,bt7s0q3.property,bt7s0q4.property,bt7s0q5.property,bt7s0q6.property,bt7s0q7.property,bt7s0q8.property,bt7s0q9.property,bt7s1q0.property,bt7s1q1.property,bt7s1q2.property,bt7s1q3.property,bt7s1q4.property,bt7s1q5.property,bt7s1q6.property,bt7s1q7.property,bt7s1q8.property,bt7s2q0.property,bt7s2q1.property,bt7s2q2.property,bt7s2q3.property,bt7s2q4.property,bt7s2q5.property,bt7s2q6.property,bt7s2q7.property,bt7s3q0.property,bt7s3q1.property,bt7s3q2.property,bt7s3q3.property,bt7s3q4.property,bt7s3q5.property,bt7s3q6.property,bt7s4q0.property,bt7s4q1.property,bt7s4q2.property,bt7s4q3.property,bt7s4q4.property,bt7s4q5.property,bt7s5q0.property,bt7s5q1.property,bt7s5q2.property,bt7s5q3.property,bt7s5q4.property,bt7s6.property,bt7s7.property,bt7s8.property,bt7s9.property]
  rfl

theorem bw7Eq : bw7 = baseGrid 10 (close3 bv7 bt7) := by
  unfold bw7
  simp only [bw7s0.property,bw7s1.property,bw7s2.property,bw7s3.property,bw7s4.property,bw7s5.property,bw7s6.property,bw7s7.property,bw7s8.property,bw7s9.property]
  rfl

theorem bfullEq : bfull = baseGrid 10 (filled) := bfullp.property

theorem ballEq : ball = baseGrid 10 (reflect 10 99 bfull) := by
  unfold ball
  simp only [balls0q0.property,balls0q1.property,balls0q2.property,balls0q3.property,balls0q4.property,balls0q5.property,balls0q6.property,balls0q7.property,balls0q8.property,balls0q9.property,balls1q0.property,balls1q1.property,balls1q2.property,balls1q3.property,balls1q4.property,balls1q5.property,balls1q6.property,balls1q7.property,balls1q8.property,balls2q0.property,balls2q1.property,balls2q2.property,balls2q3.property,balls2q4.property,balls2q5.property,balls2q6.property,balls2q7.property,balls3q0.property,balls3q1.property,balls3q2.property,balls3q3.property,balls3q4.property,balls3q5.property,balls3q6.property,balls4q0.property,balls4q1.property,balls4q2.property,balls4q3.property,balls4q4.property,balls4q5.property,balls5q0.property,balls5q1.property,balls5q2.property,balls5q3.property,balls5q4.property,balls6.property,balls7.property,balls8.property,balls9.property]
  rfl


theorem upper1180 : diameterAtMost 1180 7 := by
  have hs : 1180+99+1 = 128*10 := by decide
  have hp : 99 < 128 := by decide
  have seed : ok bw0 (fun a b c => a+b+c=1180) := by
    rw [bw0Eq, bseedEq]
    exact seeded 10 99 1180 hs hp
  have h0 : ok bw0 (reachable 1180 0) := seedOK seed
  have h1 := stepOK 10 99 1180 0 hs hp seed h0 bu1Eq bv1Eq bt1Eq bw1Eq
  have h2 := stepOK 10 99 1180 1 hs hp seed h1 bu2Eq bv2Eq bt2Eq bw2Eq
  have h3 := stepOK 10 99 1180 2 hs hp seed h2 bu3Eq bv3Eq bt3Eq bw3Eq
  have h4 := stepOK 10 99 1180 3 hs hp seed h3 bu4Eq bv4Eq bt4Eq bw4Eq
  have h5 := stepOK 10 99 1180 4 hs hp seed h4 bu5Eq bv5Eq bt5Eq bw5Eq
  have h6 := stepOK 10 99 1180 5 hs hp seed h5 bu6Eq bv6Eq bt6Eq bw6Eq
  have h7 := stepOK 10 99 1180 6 hs hp seed h6 bu7Eq bv7Eq bt7Eq bw7Eq
  exact upperDone 10 99 1180 7 hs hp h7 (bSuccess.trans (by rw [ballEq, bfullEq]))


end VesselGrid

open VesselGrid

theorem OMA.solution : OMA.R_oeis_a383586_R1_H1_R2.H1 :=
  ⟨exactDiameter upper39 no39 rfl, exactDiameter upper472 no472 rfl,
    exactDiameter upper1180 no1180 rfl⟩
