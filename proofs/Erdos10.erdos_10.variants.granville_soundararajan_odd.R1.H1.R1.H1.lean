import OMAReductions.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R1_H1_R1

/-!
# A finite case of the Granville–Soundararajan conjecture

Every odd natural number from 3 through 16,777,217 is a prime plus at most two
powers of two. This is the finite hypothesis of the reduction proposed in
lefttosolve2/open-math-agents PR 134690. Adding one power gives the three-power
conclusion on each translate of this range by a power of two.

Each block covers 65,536 odd targets. In a mask with origin `base`, bit `j`
stands for the integer `base + j`. The sieve removes composite candidates.
Two rounds of bit shifts encode adding up to two powers. Explicit prime
witnesses cover the 24 inputs that require a larger shift in this search.
The block calculations use Lean's kernel.
-/

namespace OMA.OddTwoPowerBound

/-- The multiset representation used in the pinned Erdős 10 statement. -/
abbrev primeWithPowers (k : ℕ) : Set ℕ :=
  { p + (pows.map (2 ^ ·)).sum | (p : ℕ) (pows : Multiset ℕ) (_ : p.Prime)
    (_ : pows.card ≤ k)}

def block : Nat := 131072
def width : Nat := 2 * block + 2
def origin (k : Nat) := (k-1)*block

/-- Bits at `d * t` for `0 ≤ t < 2 ^ k`. -/
def progression (d : Nat) : Nat → Nat
  | 0 => 1
  | k+1 =>
    let m := progression d k
    m ||| (m <<< (d <<< k))

/-- Divisibility mask aligned to the current block. -/
def multiples (base d : Nat) :=
  progression d (((width/d)+2).log2+1) >>> (base % d)

/-- Delete multiples of `d` while retaining `d` itself. -/
def strike (base d bits : Nat) :=
  let removed := bits &&& multiples base d
  let keep := if base ≤ d then 1 <<< (d-base) else 0
  (bits ^^^ removed) ||| (bits &&& keep)

/-- Possible least prime divisors through the square root of the bound. -/
def filteredDivisors := (List.range 4097).filter fun d => 2 ≤ d &&
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61].all (fun q => d == q || d%q != 0)

def primeMask (base : Nat) := filteredDivisors.foldl (fun m d => strike base d m) (((1 <<< width)-1) <<< 2)

/-- Keep each input and all of its translates by one of the tested powers of two. -/
def spread (m : Nat) := (List.range 17).foldl (fun r a => r ||| (m <<< (1 <<< a))) m
def need (k : Nat) := progression 2 16 <<< (k*block+3-origin k)

/-- Inputs whose witnesses are supplied individually. -/
def escapees : List Nat := [
  5434305, 6893415, 6980115, 7667355, 8080185, 8106195, 8393835, 8472825, 8654955, 10086015,
  10495935, 10610775, 10683285, 10970565, 11111385, 11888865, 12701805, 12977115, 13517295,
  14046105, 14049735, 14870325, 15561375, 16450815]
def patches (base : Nat) :=
  escapees.foldl (fun m n =>
    if base ≤ n ∧ n < base + width then m ||| (1 <<< (n-base)) else m) 0
def cover (k : Nat) := spread (spread (primeMask (origin k))) ||| patches (origin k)
def check (k : Nat) := need k &&& cover k == need k

theorem progression_hits (d k t : Nat) (ht : t < 2 ^ k) :
    (progression d k).testBit (d*t) = true := by
  induction k generalizing t with
  | zero =>
    have : t = 0 := by simpa using ht
    simp [this, progression]
  | succ k ih =>
    simp only [progression, Nat.testBit_or, Bool.or_eq_true]
    by_cases small : t < 2 ^ k
    · exact Or.inl (ih t small)
    · apply Or.inr
      have low : 2^k ≤ t := by omega
      have rest : t - 2^k < 2^k := by
        rw [Nat.pow_succ] at ht
        omega
      have step : d <<< k = d * 2^k := Nat.shiftLeft_eq d k
      have le := Nat.mul_le_mul_left d low
      rw [Nat.testBit_shiftLeft, step, decide_eq_true le, Bool.true_and,
        ← Nat.mul_sub, ih _ rest]

theorem multiples_hits {base d j : Nat} (hd : 0 < d) (hj : j < width)
    (divides : d ∣ base+j) : (multiples base d).testBit j = true := by
  let z := base%d+j
  have dz : d ∣ z := Nat.dvd_of_mod_eq_zero (by
    dsimp [z]
    rw [Nat.mod_add_mod, Nat.mod_eq_zero_of_dvd divides])
  have le : z ≤ width+d := by
    have := Nat.mod_lt base hd
    dsimp [z]
    omega
  have bound := Nat.div_le_div_right (c := d) le
  rw [Nat.add_div_right _ hd] at bound
  have large := Nat.lt_log2_self (n := width/d+2)
  have hits := progression_hits d ((width/d+2).log2+1) (z/d) (by omega)
  rw [Nat.mul_div_cancel_left' dz] at hits
  simpa only [multiples, Nat.testBit_shiftRight] using hits

theorem strike_sound {base d j bits : Nat} (hd : 0 < d) (hj : j < width)
    (h : (strike base d bits).testBit j = true) :
    bits.testBit j = true ∧ (d ∣ base+j → base+j = d) := by
  simp only [strike, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and] at h
  cases hb : bits.testBit j with
  | false => simp [hb] at h
  | true =>
    refine ⟨rfl, ?_⟩
    intro divides
    have hm := multiples_hits hd hj divides
    simp only [hb, hm, Bool.true_and, Bool.xor_self, Bool.false_or] at h
    split at h
    · have hbit : (2^(d-base)).testBit j = true := by
        simpa [Nat.shiftLeft_eq] using h
      rw [Nat.testBit_two_pow, decide_eq_true_eq] at hbit
      omega
    · simp at h

theorem survivors {base j : Nat} (hj : j < width) (ds : List Nat)
    (pos : ∀ d ∈ ds, 0 < d) (bits : Nat)
    (h : (ds.foldl (fun m d => strike base d m) bits).testBit j = true) :
    bits.testBit j = true ∧ ∀ d ∈ ds, d ∣ base+j → base+j = d := by
  induction ds generalizing bits with
  | nil => simpa using h
  | cons d ds ih =>
    obtain ⟨first, rest⟩ := ih (fun q hq => pos q (by simp [hq])) _ h
    obtain ⟨original, atD⟩ := strike_sound (pos d (by simp)) hj first
    refine ⟨original, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | later
    · exact atD
    · exact rest q later

theorem prime_in_divisors {p : ℕ} (hp : p.Prime) (hb : p ≤ 4096) : p ∈ filteredDivisors := by
  rw [filteredDivisors, List.mem_filter]
  refine ⟨List.mem_range.mpr (by omega), Bool.and_eq_true_iff.mpr ⟨decide_eq_true hp.two_le, ?_⟩⟩
  apply List.all_eq_true.mpr
  intro q hq
  have lowerBound : ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61] : List ℕ).all
      (fun r => decide (2 ≤ r)) = true := by decide
  have hq2 := of_decide_eq_true (List.all_eq_true.mp lowerBound q hq)
  by_cases eq : p = q
  · simp [eq]
  · have nz : p % q ≠ 0 := fun h =>
      eq ((Nat.dvd_prime_two_le hp hq2).mp (Nat.dvd_of_mod_eq_zero h)).symm
    simp [nz]

set_option maxRecDepth 8192 in
theorem prime_of_bit {base j : ℕ} (hj : j < width) (hb : base+j ≤ 16777217)
    (h : (primeMask base).testBit j = true) : (base+j).Prime := by
  have pos : ∀ d ∈ filteredDivisors, 0 < d := by
    intro d hd
    rw [filteredDivisors, List.mem_filter] at hd
    have := of_decide_eq_true (Bool.and_eq_true_iff.mp hd.2).1
    omega
  obtain ⟨original, factors⟩ := survivors hj filteredDivisors pos _ h
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at original
  have lower : 2 ≤ base+j := by omega
  by_contra hn
  let d := (base+j).minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have square := Nat.minFac_sq_le_self (by omega : 0 < base+j) hn
  have small : d ≤ 4096 := by
    by_contra large
    have high := Nat.pow_le_pow_left (by omega : 4097 ≤ d) 2
    change d ^ 2 ≤ base+j at square
    omega
  have eq := factors d (prime_in_divisors hd small) (Nat.minFac_dvd _)
  exact hn (eq.symm ▸ hd)

def sound (base mask k : ℕ) : Prop :=
  ∀ j, j < width → base+j ≤ 16777217 → mask.testBit j = true →
    base+j ∈ primeWithPowers k

theorem primeMask_sound (base : ℕ) : sound base (primeMask base) 0 := by
  intro j hj hb h
  exact ⟨base+j, 0, prime_of_bit hj hb h, by simp, by simp⟩

theorem weaken {n k : ℕ} (h : n ∈ primeWithPowers k) :
    n ∈ primeWithPowers (k+1) := by
  obtain ⟨p, s, hp, hs, rfl⟩ := h
  exact ⟨p, s, hp, by omega, rfl⟩

theorem spread_sound {base mask k : ℕ} (h : sound base mask k) :
    sound base (spread mask) (k+1) := by
  have go (xs : List ℕ) (acc : ℕ) (ha : sound base acc (k+1)) :
      sound base (xs.foldl (fun r a => r ||| (mask <<< (1 <<< a))) acc) (k+1) := by
    induction xs generalizing acc with
    | nil => exact ha
    | cons a xs ih =>
      apply ih
      intro j hj hb bit
      rw [Nat.testBit_or, Bool.or_eq_true] at bit
      rcases bit with old | shifted
      · exact ha j hj hb old
      · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
          Nat.shiftLeft_eq, Nat.one_mul] at shifted
        obtain ⟨le, remaining⟩ := shifted
        have less := Nat.sub_le j (2^a)
        obtain ⟨p,s,hp,hs,eq⟩ := h (j-2^a) (Nat.lt_of_le_of_lt less hj)
          (Nat.le_trans (Nat.add_le_add_left less base) hb) remaining
        refine ⟨p, a ::ₘ s, hp, ?_, ?_⟩
        · simpa using Nat.add_le_add_right hs 1
        · simp only [Multiset.map_cons, Multiset.sum_cons]
          omega
  exact go _ _ (fun j hj hb bit => weaken (h j hj hb bit))

theorem escapees_sound {n : ℕ} (h : n ∈ escapees) : n ∈ primeWithPowers 2 := by
  simp only [escapees, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨3337121, {5, 21}, by norm_num, by decide, by decide⟩
  · exact ⟨6631271, {18}, by norm_num, by decide, by decide⟩
  · exact ⟨4882963, {21}, by norm_num, by decide, by decide⟩
  · exact ⟨7143067, {19}, by norm_num, by decide, by decide⟩
  · exact ⟨7555897, {19}, by norm_num, by decide, by decide⟩
  · exact ⟨7844047, {2, 18}, by norm_num, by decide, by decide⟩
  · exact ⟨8131691, {18}, by norm_num, by decide, by decide⟩
  · exact ⟨8210681, {18}, by norm_num, by decide, by decide⟩
  · exact ⟨8523881, {1, 17}, by norm_num, by decide, by decide⟩
  · exact ⟨1697407, {23}, by norm_num, by decide, by decide⟩
  · exact ⟨2107327, {23}, by norm_num, by decide, by decide⟩
  · exact ⟨10086487, {19}, by norm_num, by decide, by decide⟩
  · exact ⟨10421141, {18}, by norm_num, by decide, by decide⟩
  · exact ⟨10446277, {19}, by norm_num, by decide, by decide⟩
  · exact ⟨10587097, {19}, by norm_num, by decide, by decide⟩
  · exact ⟨11626721, {18}, by norm_num, by decide, by decide⟩
  · exact ⟨10604653, {21}, by norm_num, by decide, by decide⟩
  · exact ⟨12714967, {2, 18}, by norm_num, by decide, by decide⟩
  · exact ⟨12993007, {19}, by norm_num, by decide, by decide⟩
  · exact ⟨11948953, {21}, by norm_num, by decide, by decide⟩
  · exact ⟨13001159, {20}, by norm_num, by decide, by decide⟩
  · exact ⟨14346029, {3, 19}, by norm_num, by decide, by decide⟩
  · exact ⟨11367071, {22}, by norm_num, by decide, by decide⟩
  · exact ⟨14353663, {21}, by norm_num, by decide, by decide⟩

theorem patches_sound (base : ℕ) : sound base (patches base) 2 := by
  have go (xs : List ℕ) (known : ∀ n ∈ xs, n ∈ primeWithPowers 2)
      (acc : ℕ) (ha : sound base acc 2) :
      sound base (xs.foldl (fun m n => if base ≤ n ∧ n < base+width then
        m ||| (1 <<< (n-base)) else m) acc) 2 := by
    induction xs generalizing acc with
    | nil => exact ha
    | cons n xs ih =>
      apply ih (fun q hq => known q (by simp [hq]))
      dsimp only
      split
      · intro j hj hb bit
        rw [Nat.testBit_or, Bool.or_eq_true] at bit
        rcases bit with old | singleton
        · exact ha j hj hb old
        · have eq : (2^(n-base)).testBit j = true := by
            simpa [Nat.shiftLeft_eq] using singleton
          rw [Nat.testBit_two_pow, decide_eq_true_eq] at eq
          have : base+j=n := by omega
          exact this ▸ known n (by simp)
      · exact ha
  exact go escapees (fun _ hn => escapees_sound hn) 0 (by
    intro j _ _ h
    simp at h)

theorem covered_sound {k j : ℕ} (hj : j < width) (hb : origin k+j ≤ 16777217)
    (h : (cover k).testBit j = true) : origin k+j ∈ primeWithPowers 2 := by
  rcases Bool.or_eq_true_iff.mp ((Nat.testBit_or ..) ▸ h) with hs | he
  · exact spread_sound (spread_sound (primeMask_sound _)) j hj hb hs
  · exact patches_sound _ j hj hb he

theorem finite_two_of_blocks (checks : ∀ k < 128, check k = true) :
    ∀ n : ℕ, Odd n → 1 < n → n ≤ 16777217 → n ∈ primeWithPowers 2 := by
  intro n ⟨v,hv⟩ low high
  let k := (n-3) / 131072
  let t := (n-3) % 131072 / 2
  have hk : k < 128 := by dsimp [k]; omega
  have ht : t < 2 ^ 16 := by dsimp [t]; omega
  have pos : origin k ≤ n := by
    dsimp [origin, block, k]
    omega
  have jbound : n-origin k < width := by
    dsimp [origin, block, k, width]
    omega
  have decomp : n-origin k = k*block+3-origin k + 2*t := by
    dsimp [block, k, t, origin]
    omega
  have hit : (need k).testBit (n-origin k) = true := by
    rw [need, Nat.testBit_shiftLeft, decomp]
    simp [progression_hits 2 16 t ht]
  have equal := congrArg (fun m : ℕ => m.testBit (n-origin k)) (beq_iff_eq.mp (checks k hk))
  simp only [Nat.testBit_and, hit, Bool.true_and] at equal
  have rep := covered_sound (k := k) jbound (by omega) equal
  simpa only [Nat.add_sub_of_le pos] using rep

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000000 in
theorem all_blocks (k : Nat) (hk : k < 128) : check k = true := by
  iterate 128
    cases k
    · decide +kernel
    rename_i k
  omega

theorem finite_two : ∀ n : ℕ, Odd n → 1 < n → n ≤ 16777217 → n ∈ primeWithPowers 2 :=
  finite_two_of_blocks all_blocks

theorem shifted_three {n : ℕ} (a : ℕ) (ho : Odd n) (hl : 1 < n) (hu : n ≤ 16777217) :
    n + 2 ^ a ∈ primeWithPowers 3 := by
  obtain ⟨p, s, hp, hs, rfl⟩ := finite_two n ho hl hu
  refine ⟨p, a ::ₘ s, hp, ?_, ?_⟩
  · simpa using Nat.add_le_add_right hs 1
  · simp only [Multiset.map_cons, Multiset.sum_cons]
    omega

end OMA.OddTwoPowerBound

theorem OMA.solution : OMA.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R1_H1_R1.H1 :=
  OMA.OddTwoPowerBound.finite_two
