import OMAReductions.R_oeis_a316189_R1
import Mathlib

/-!
# oeis-a316189.R1.H2: the finite sum up to `m < 3 * 10 ^ 8` is at most `0.35774514733`

The pair `m = 2` contributes `1/5 + 1/17 = 22/85`. Every other true pair has `m = 10 j + 4`
(`A316189Support.necessary` of the reduction), so the sum is at most `22/85 + ∑ F (10 j + 4)`.
Only an upper bound is needed, so it suffices to discard indices that certainly fail:
* `j < 16`: every index is kept unless a base-2 Fermat test shows `m^2+1` or `(m+2)^2+1` composite;
* `j ∈ [16 + 2^18 s, 16 + 2^18 (s+1))`, `s < 115`: a sieve with the 940 primes `p ≡ 1 (mod 4)` in
  `[13, 2^14]` removes `j` with `p ∣ m^2+1` or `p ∣ (m+2)^2+1`; for `j < 4.6 * 10^6` the survivors
  are also Fermat-tested; every kept index is weighted by `⌊D/a⌋+1 + ⌊D/b⌋+1 ≥ D (1/a + 1/b)`,
  `D = 10^18`.
The sieve and the weights are computed by the kernel (`decide +kernel`), one slice per definition,
and the bound follows by exact rational arithmetic.
-/

namespace OMA.A316189H2

/-! ## Kernel-evaluated definitions

Everything below is written with raw `Nat` primitives and explicit recursors, so that
`decide +kernel` evaluates it with the kernel's GMP-accelerated natural number operations. -/

/-- `2 ^ n` as a shift. -/
def pw (n : ℕ) : ℕ := Nat.shiftLeft 1 n
/-- A 17-bit mask. -/
def M17 : ℕ := 131071

/-- Bits at `0, l, 2 l, ..., (2 ^ d - 1) l`. -/
def repD (l d : ℕ) : ℕ :=
  @Nat.rec (fun _ => ℕ) 1 (fun k ih => Nat.lor ih (Nat.shiftLeft ih (Nat.shiftLeft l k))) d
/-- The first index `i ≥ 0` with `lo + i ≡ c (mod p)`. -/
def off (lo p c : ℕ) : ℕ := Nat.mod (Nat.sub (Nat.add c p) (Nat.mod lo p)) p
/-- Clear from `S` the bits of the four residue classes `c1, c2, c3, c4` modulo `p`. -/
def sv1 (lo S p d c1 c2 c3 c4 : ℕ) : ℕ :=
  (fun R => Nat.xor S (Nat.land S (Nat.lor (Nat.lor (Nat.shiftLeft R (off lo p c1)) (Nat.shiftLeft R (off lo p c2)))
      (Nat.lor (Nat.shiftLeft R (off lo p c3)) (Nat.shiftLeft R (off lo p c4)))))) (repD p d)

/-- Unpack one sieve entry `(p + 2^17 d + 2^22 c1, c2 + 2^17 c3 + 2^34 c4)`. -/
def ent {α : Type} (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → α) (e : ℕ × ℕ) : α :=
  f (Nat.land e.1 M17) (Nat.land (Nat.shiftRight e.1 17) 31) (Nat.shiftRight e.1 22)
    (Nat.land e.2 M17) (Nat.land (Nat.shiftRight e.2 17) M17) (Nat.shiftRight e.2 34)

/-- Run the sieve over a list of entries. -/
def sieve (sv : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (lo : ℕ) (L : List (ℕ × ℕ)) (S : ℕ) : ℕ :=
  @List.rec (ℕ × ℕ) (fun _ => ℕ → ℕ) (fun S => S)
    (fun e _ ih S => (fun S' => @Bool.rec (fun _ => ℕ) (ih S') (ih S') (Nat.beq S' 0))
      (ent (sv lo S) e)) L S

/-- `2 ^ e mod n`, reading eight exponent bits per step. -/
def fpw (n fuel : ℕ) : ℕ → ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1)
    (fun _ ih e => Nat.mod (Nat.shiftLeft (Nat.pow (ih (Nat.shiftRight e 8)) 256) (Nat.land e 255)) n) fuel
/-- The base-2 Fermat test. -/
def fer (n : ℕ) : Bool := Nat.beq (fpw n 8 (Nat.sub n 1)) 1
/-- `⌊D / a⌋ + 1 ≥ D / a`. -/
def wt (D a : ℕ) : ℕ := Nat.add (Nat.div D a) 1
def val2 (D a b : ℕ) : ℕ := Nat.add (wt D a) (wt D b)
def val1 (D J0 j m : ℕ) : ℕ :=
  (fun a => (fun b =>
    @Bool.rec (fun _ => ℕ) (val2 D a b)
      (@Bool.rec (fun _ => ℕ) 0 (@Bool.rec (fun _ => ℕ) 0 (val2 D a b) (fer b)) (fer a))
      (Nat.blt j J0)) (Nat.add a (Nat.add (Nat.mul 4 m) 4))) (Nat.add (Nat.mul m m) 1)
/-- The scaled weight of the index `j`, that is of `m = 10 j + 4`. -/
def val (D J0 j : ℕ) : ℕ := val1 D J0 j (Nat.add (Nat.mul 10 j) 4)
/-- Sum `val` over the set bits of a 2048-bit window, lowest bit first. -/
def il (P T D J0 b : ℕ) (fuel : ℕ) : ℕ → ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ ih x => @Bool.rec (fun _ => ℕ)
        ((fun y => Nat.add (val D J0 (Nat.add b (Nat.land (Nat.shiftRight T (Nat.mul 11 (Nat.mod (Nat.xor x y) P))) 2047)))
            (ih y)) (Nat.land x (Nat.sub x 1)))
        0 (Nat.beq x 0)) fuel
/-- Sum `il` over consecutive 2048-bit windows. -/
def ol (P T D J0 lo X : ℕ) (fuel : ℕ) : ℕ → ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ ih s => Nat.add (il P T D J0 (Nat.add lo (Nat.mul 2048 s)) 2049
        (Nat.land (Nat.shiftRight X (Nat.mul 2048 s)) (Nat.sub (pw 2048) 1))) (ih (Nat.add s 1))) fuel

/-- Entry check: `2 ≤ p ≤ 26896`, `p ∣ (10 c + 4) ^ 2 + 1` for the first two classes and
`p ∣ (10 c + 6) ^ 2 + 1` for the last two. -/
def okE (p _d c1 c2 c3 c4 : ℕ) : Bool :=
  Nat.ble 2 p && Nat.ble p 26896 &&
    Nat.beq (((10 * c1 + 4) * (10 * c1 + 4) + 1) % p) 0 && Nat.beq (((10 * c2 + 4) * (10 * c2 + 4) + 1) % p) 0 &&
    Nat.beq (((10 * c3 + 6) * (10 * c3 + 6) + 1) % p) 0 && Nat.beq (((10 * c4 + 6) * (10 * c4 + 6) + 1) % p) 0

/-! ## Soundness of the kernel definitions -/

open Finset

theorem pw_eq (n : ℕ) : pw n = 2 ^ n := by
  show 1 <<< n = 2 ^ n
  rw [Nat.shiftLeft_eq, one_mul]

/-! ### The lowest-set-bit walk -/

theorem lowbit (x j : ℕ) (hj : x.testBit j = true) (hlow : ∀ i < j, x.testBit i = false) :
    (∀ i, (Nat.land x (Nat.sub x 1)).testBit i = (x.testBit i && decide (i ≠ j))) ∧
      Nat.xor x (Nat.land x (Nat.sub x 1)) = 2 ^ j := by
  have h1 : x % 2 ^ (j + 1) = 2 ^ j := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
    by_cases hi : i < j
    · rw [hlow i hi]; simp [show j ≠ i by omega]
    · by_cases hij : i = j
      · subst hij; simp [hj]
      · have : ¬ i < j + 1 := by omega
        simp [this, Ne.symm hij]
  set h := x / 2 ^ (j + 1) with hh
  have hx : x = 2 ^ (j + 1) * h + 2 ^ j := by
    have := Nat.div_add_mod x (2 ^ (j + 1))
    rw [h1] at this
    exact this.symm
  have hp : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hlt1 : 2 ^ j < 2 ^ (j + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hx1 : x - 1 = 2 ^ (j + 1) * h + (2 ^ j - 1) := by omega
  have hlt2 : 2 ^ j - 1 < 2 ^ (j + 1) := by omega
  have tx : ∀ i, x.testBit i = if i < j + 1 then (2 ^ j).testBit i else h.testBit (i - (j + 1)) := by
    intro i; rw [hx, Nat.testBit_two_pow_mul_add _ hlt1]
  have tx1 : ∀ i, (x - 1).testBit i = if i < j + 1 then (2 ^ j - 1).testBit i else h.testBit (i - (j + 1)) := by
    intro i; rw [hx1, Nat.testBit_two_pow_mul_add _ hlt2]
  have ty : ∀ i, (Nat.land x (Nat.sub x 1)).testBit i = (x.testBit i && decide (i ≠ j)) := by
    intro i
    show (x &&& (x - 1)).testBit i = _
    rw [Nat.testBit_land, tx1 i]
    by_cases hi : i < j + 1
    · rw [if_pos hi, Nat.testBit_two_pow_sub_one]
      by_cases hij : i = j
      · subst hij; simp
      · have : i < j := by omega
        simp [this, hlow i this]
    · rw [if_neg hi, tx i, if_neg hi]
      simp [show i ≠ j by omega]
  refine ⟨ty, ?_⟩
  apply Nat.eq_of_testBit_eq; intro i
  show (x ^^^ Nat.land x (Nat.sub x 1)).testBit i = _
  rw [Nat.testBit_xor, ty i, Nat.testBit_two_pow]
  by_cases hij : i = j
  · subst hij; simp [hj]
  · simp [hij, Ne.symm hij]

theorem il_zero (P T D J0 b x : ℕ) : il P T D J0 b 0 x = 0 := rfl

theorem il_succ (P T D J0 b fuel x : ℕ) : il P T D J0 b (fuel + 1) x =
    @Bool.rec (fun _ => ℕ)
      (Nat.add (val D J0 (Nat.add b (Nat.land (Nat.shiftRight T
          (Nat.mul 11 (Nat.mod (Nat.xor x (Nat.land x (Nat.sub x 1))) P))) 2047)))
        (il P T D J0 b fuel (Nat.land x (Nat.sub x 1)))) 0 (Nat.beq x 0) := rfl

/-- The walk over one window sums `val` over its set bits. -/
theorem il_sum (P T D J0 b : ℕ)
    (hT : ∀ j < 2048, Nat.land (Nat.shiftRight T (Nat.mul 11 (Nat.mod (2 ^ j) P))) 2047 = j) :
    ∀ fuel x t, x < 2 ^ 2048 → x % 2 ^ t = 0 → 2049 ≤ fuel + t →
      il P T D J0 b fuel x = ∑ i ∈ range 2048, if x.testBit i then val D J0 (b + i) else 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro x t hx ht hf
    have : x = 0 := by
      have h2 : 2 ^ 2048 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.mod_eq_of_lt (by omega)] at ht; exact ht
    subst this
    simp [il_zero]
  | succ fuel ih =>
    intro x t hx ht hf
    rw [il_succ]
    rcases Nat.eq_zero_or_pos x with h0 | hpos
    · subst h0; simp
    · have hb : Nat.beq x 0 = false := by
        cases h : Nat.beq x 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) (by omega)
      rw [hb]
      dsimp only
      classical
      have hex : ∃ i, x.testBit i = true := Nat.exists_testBit_of_ne_zero (by omega)
      set j := Nat.find hex with hjdef
      have hj : x.testBit j = true := Nat.find_spec hex
      have hlow : ∀ i < j, x.testBit i = false := fun i hi => by
        have := Nat.find_min hex hi
        simpa using this
      have hj2 : j < 2048 := by
        have := Nat.ge_two_pow_of_testBit hj
        exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 (lt_of_le_of_lt this hx)
      obtain ⟨ty, hxor⟩ := lowbit x j hj hlow
      have hp : Nat.add b (Nat.land (Nat.shiftRight T
          (Nat.mul 11 (Nat.mod (Nat.xor x (Nat.land x (Nat.sub x 1))) P))) 2047) = b + j := by
        rw [hxor, hT j hj2]; rfl
      have hy : Nat.land x (Nat.sub x 1) < 2 ^ 2048 := lt_of_le_of_lt (Nat.and_le_left) hx
      have hym : Nat.land x (Nat.sub x 1) % 2 ^ (j + 1) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_mod_two_pow, ty i, Nat.zero_testBit]
        by_cases hi : i < j + 1
        · by_cases hij : i = j
          · subst hij; simp
          · rw [hlow i (by omega)]; simp
        · simp [hi]
      have hf' : 2049 ≤ fuel + (j + 1) := by
        have htj : t ≤ j := by
          by_contra hc
          have : (x % 2 ^ t).testBit j = true := by
            rw [Nat.testBit_mod_two_pow]; simp [hj]; omega
          rw [ht] at this; simp at this
        omega
      rw [hp, ih _ (j + 1) hy hym hf']
      have hsplit : ∀ i, (if x.testBit i then val D J0 (b + i) else 0) =
          (if (Nat.land x (Nat.sub x 1)).testBit i then val D J0 (b + i) else 0) +
            (if i = j then val D J0 (b + i) else 0) := by
        intro i
        rw [ty i]
        by_cases hij : i = j
        · subst hij; simp [hj]
        · simp [hij]
      rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_add_distrib, Finset.sum_ite_eq']
      rw [if_pos (Finset.mem_range.2 hj2)]
      show val D J0 (b + j) + _ = _
      ring

theorem testBit_xs (X s i : ℕ) :
    (Nat.land (Nat.shiftRight X (Nat.mul 2048 s)) (Nat.sub (pw 2048) 1)).testBit i =
      (decide (i < 2048) && X.testBit (2048 * s + i)) := by
  show ((X >>> (2048 * s)) &&& (pw 2048 - 1)).testBit i = _
  rw [Nat.testBit_land, Nat.testBit_shiftRight, pw_eq, Nat.testBit_two_pow_sub_one, Bool.and_comm]

theorem ol_succ (P T D J0 lo X fuel s : ℕ) : ol P T D J0 lo X (fuel + 1) s =
    il P T D J0 (lo + 2048 * s) 2049
      (Nat.land (Nat.shiftRight X (Nat.mul 2048 s)) (Nat.sub (pw 2048) 1)) + ol P T D J0 lo X fuel (s + 1) := rfl

/-- The outer walk sums `val` over the set bits of `X` below `2048 * fuel`. -/
theorem ol_sum (P T D J0 lo X : ℕ)
    (hT : ∀ j < 2048, Nat.land (Nat.shiftRight T (Nat.mul 11 (Nat.mod (2 ^ j) P))) 2047 = j) :
    ∀ fuel s, ol P T D J0 lo X fuel s =
      ∑ i ∈ range (2048 * fuel), if X.testBit (2048 * s + i) then val D J0 (lo + (2048 * s + i)) else 0 := by
  intro fuel
  induction fuel with
  | zero => intro s; rfl
  | succ fuel ih =>
    intro s
    have hxlt : Nat.land (Nat.shiftRight X (Nat.mul 2048 s)) (Nat.sub (pw 2048) 1) < 2 ^ 2048 := by
      show (X >>> (2048 * s)) &&& (pw 2048 - 1) < 2 ^ 2048
      rw [pw_eq]; exact Nat.and_lt_two_pow _ (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)
    rw [ol_succ, il_sum P T D J0 _ hT 2049 _ 0 hxlt (Nat.mod_one _) (by omega), ih]
    rw [show 2048 * (fuel + 1) = 2048 + 2048 * fuel by ring, Finset.sum_range_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · apply Finset.sum_congr rfl
      intro i hi
      rw [testBit_xs]
      have hi' : i < 2048 := Finset.mem_range.1 hi
      simp only [hi', decide_true, Bool.true_and]
      rw [Nat.add_assoc]
    · apply Finset.sum_congr rfl
      intro i _
      have e : 2048 * (s + 1) + i = 2048 * s + (2048 + i) := by ring
      rw [e]

theorem ol_sum0 (P T D J0 lo X fuel : ℕ)
    (hT : ∀ j < 2048, Nat.land (Nat.shiftRight T (Nat.mul 11 (Nat.mod (2 ^ j) P))) 2047 = j) :
    ol P T D J0 lo X fuel 0 =
      ∑ i ∈ range (2048 * fuel), if X.testBit i then val D J0 (lo + i) else 0 := by
  rw [ol_sum P T D J0 lo X hT fuel 0]
  simp only [Nat.mul_zero, Nat.zero_add]

/-! ### The sieve -/

theorem repD_dvd (p : ℕ) : ∀ d t, (repD p d).testBit t = true → p ∣ t := by
  intro d
  induction d with
  | zero =>
    intro t h
    have e : repD p 0 = 2 ^ 0 := rfl
    rw [e, Nat.testBit_two_pow] at h
    have : t = 0 := by simpa [eq_comm] using h
    subst this
    exact dvd_zero p
  | succ k ih =>
    intro t h
    have e : repD p (k + 1) = repD p k ||| (repD p k <<< (p <<< k)) := rfl
    rw [e, Nat.testBit_or, Nat.testBit_shiftLeft] at h
    rcases Bool.or_eq_true_iff.1 h with h1 | h2
    · exact ih t h1
    · rw [Bool.and_eq_true, decide_eq_true_eq] at h2
      have h3 := ih _ h2.2
      have h4 : p ∣ p <<< k := by rw [Nat.shiftLeft_eq]; exact dvd_mul_right p _
      have h5 := Nat.dvd_add h3 h4
      rwa [Nat.sub_add_cancel h2.1] at h5

theorem off_mod {lo p c i : ℕ} (hp : 0 < p) (h1 : off lo p c ≤ i) (h2 : p ∣ i - off lo p c) :
    (lo + i) % p = c % p := by
  obtain ⟨k, hk⟩ := h2
  have hi : lo + i = (lo + off lo p c) + p * k := by omega
  rw [hi, Nat.add_mul_mod_self_left]
  have ho : off lo p c = (c + p - lo % p) % p := rfl
  have hr : lo % p < p := Nat.mod_lt _ hp
  have m1 : lo + off lo p c ≡ lo % p + (c + p - lo % p) [MOD p] := by
    rw [ho]
    exact Nat.ModEq.add (Nat.mod_modEq lo p).symm (Nat.mod_modEq _ p)
  have e : lo % p + (c + p - lo % p) = c + p := by omega
  rw [e] at m1
  exact m1.trans Nat.add_modEq_right

theorem dvd_of_mod {p x c : ℕ} (k : ℕ) (h : x % p = c % p) (hc : p ∣ (10 * c + k) ^ 2 + 1) :
    p ∣ (10 * x + k) ^ 2 + 1 := by
  have h' : x ≡ c [MOD p] := h
  have : (10 * x + k) ^ 2 + 1 ≡ (10 * c + k) ^ 2 + 1 [MOD p] :=
    (((h'.mul_left 10).add_right k).pow 2).add_right 1
  exact (Nat.modEq_zero_iff_dvd.1 (this.trans (Nat.modEq_zero_iff_dvd.2 hc)))

theorem okE_sound {p d c1 c2 c3 c4 : ℕ} (h : okE p d c1 c2 c3 c4 = true) :
    2 ≤ p ∧ p ≤ 26896 ∧ p ∣ (10 * c1 + 4) ^ 2 + 1 ∧ p ∣ (10 * c2 + 4) ^ 2 + 1 ∧
      p ∣ (10 * c3 + 6) ^ 2 + 1 ∧ p ∣ (10 * c4 + 6) ^ 2 + 1 := by
  simp only [okE, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩ <;> apply Nat.dvd_of_mod_eq_zero <;> rw [sq] <;> assumption

theorem shift_false {lo p d c i : ℕ} (hp : 0 < p) (hc : (lo + i) % p = c % p → False) :
    ((repD p d) <<< (off lo p c)).testBit i = false := by
  rw [Nat.testBit_shiftLeft]
  by_cases ho : off lo p c ≤ i
  · cases hb : (repD p d).testBit (i - off lo p c)
    · simp
    · exact absurd (off_mod hp ho (repD_dvd p d _ hb)) hc
  · simp [ho]

theorem sv1_bit {lo S p d c1 c2 c3 c4 i : ℕ} (hok : okE p d c1 c2 c3 c4 = true) (h16 : 16 ≤ lo)
    (hP : ((10 * (lo + i) + 4) ^ 2 + 1).Prime ∧ ((10 * (lo + i) + 4 + 2) ^ 2 + 1).Prime)
    (hS : S.testBit i = true) : (sv1 lo S p d c1 c2 c3 c4).testBit i = true := by
  obtain ⟨hp2, hp26, d1, d2, d3, d4⟩ := okE_sound hok
  have hpos : 0 < p := by omega
  have hm : 164 ≤ 10 * (lo + i) + 4 := by omega
  have hsq : 26896 ≤ (10 * (lo + i) + 4) ^ 2 := by
    rw [sq]; exact le_trans (by norm_num) (Nat.mul_le_mul hm hm)
  have hsq2 : (10 * (lo + i) + 4) ^ 2 ≤ (10 * (lo + i) + 6) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have ha : p < (10 * (lo + i) + 4) ^ 2 + 1 := by omega
  have hb : p < (10 * (lo + i) + 6) ^ 2 + 1 := by omega
  have hP2 : ((10 * (lo + i) + 6) ^ 2 + 1).Prime := by
    have e : 10 * (lo + i) + 4 + 2 = 10 * (lo + i) + 6 := by ring
    rw [← e]; exact hP.2
  have f4 : ∀ c, p ∣ (10 * c + 4) ^ 2 + 1 → (lo + i) % p = c % p → False := fun c hc h =>
    Nat.not_prime_of_dvd_of_lt (dvd_of_mod 4 h hc) hp2 ha hP.1
  have f6 : ∀ c, p ∣ (10 * c + 6) ^ 2 + 1 → (lo + i) % p = c % p → False := fun c hc h =>
    Nat.not_prime_of_dvd_of_lt (dvd_of_mod 6 h hc) hp2 hb hP2
  have e1 := shift_false (d := d) hpos (f4 c1 d1)
  have e2 := shift_false (d := d) hpos (f4 c2 d2)
  have e3 := shift_false (d := d) hpos (f6 c3 d3)
  have e4 := shift_false (d := d) hpos (f6 c4 d4)
  show (S ^^^ (S &&& (((repD p d) <<< (off lo p c1) ||| (repD p d) <<< (off lo p c2)) |||
    ((repD p d) <<< (off lo p c3) ||| (repD p d) <<< (off lo p c4))))).testBit i = true
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, e1, e2, e3, e4, hS]
  rfl

theorem sieve_cons (sv : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (lo : ℕ) (e : ℕ × ℕ) (L : List (ℕ × ℕ)) (S : ℕ) :
    sieve sv lo (e :: L) S = sieve sv lo L (ent (sv lo S) e) := by
  show @Bool.rec (fun _ => ℕ) (sieve sv lo L (ent (sv lo S) e)) (sieve sv lo L (ent (sv lo S) e))
    (Nat.beq (ent (sv lo S) e) 0) = _
  cases Nat.beq (ent (sv lo S) e) 0 <;> rfl

theorem sieve_sound (lo i : ℕ) (h16 : 16 ≤ lo)
    (hP : ((10 * (lo + i) + 4) ^ 2 + 1).Prime ∧ ((10 * (lo + i) + 4 + 2) ^ 2 + 1).Prime) :
    ∀ (L : List (ℕ × ℕ)) (S : ℕ), (∀ e ∈ L, ent okE e = true) → S.testBit i = true →
      (sieve sv1 lo L S).testBit i = true := by
  intro L
  induction L with
  | nil => intro S _ hS; exact hS
  | cons e L ih =>
    intro S hL hS
    rw [sieve_cons]
    apply ih _ (fun e' he' => hL e' (List.mem_cons_of_mem _ he'))
    have hok := hL e (by simp)
    exact sv1_bit hok h16 hP hS

/-! ### The Fermat test and the weights -/

theorem fpw_spec (n : ℕ) (hn : 1 < n) : ∀ fuel e, e < 256 ^ fuel → fpw n fuel e = 2 ^ e % n := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have : e = 0 := by simpa using he
    subst this
    show 1 = 2 ^ 0 % n
    rw [pow_zero, Nat.mod_eq_of_lt hn]
  | succ k ih =>
    intro e he
    show Nat.mod (Nat.shiftLeft (Nat.pow (fpw n k (Nat.shiftRight e 8)) 256) (Nat.land e 255)) n = _
    have h1 : Nat.shiftRight e 8 = e / 256 := by
      show e >>> 8 = e / 256
      rw [Nat.shiftRight_eq_div_pow]
    have h2 : Nat.land e 255 = e % 256 := by
      show e &&& (2 ^ 8 - 1) = e % 2 ^ 8
      exact Nat.and_two_pow_sub_one_eq_mod e 8
    have hlt : e / 256 < 256 ^ k := by
      rw [pow_succ] at he
      exact (Nat.div_lt_iff_lt_mul (by norm_num)).2 he
    rw [h1, h2, ih _ hlt]
    show (2 ^ (e / 256) % n) ^ 256 <<< (e % 256) % n = 2 ^ e % n
    rw [Nat.shiftLeft_eq]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem fer_of_prime {n : ℕ} (hp : n.Prime) (hodd : n % 2 = 1) (hlt : n < 2 ^ 64) : fer n = true := by
  have h1 : fpw n 8 (n - 1) = 2 ^ (n - 1) % n := fpw_spec n hp.one_lt 8 (n - 1) (by norm_num; omega)
  have h2 : 2 ^ (n - 1) % n = 1 := by
    have hcop : Nat.Coprime 2 n := (Nat.coprime_primes Nat.prime_two hp).2 (by omega)
    have := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at this
    rw [this]; exact Nat.mod_eq_of_lt hp.one_lt
  show Nat.beq (fpw n 8 (n - 1)) 1 = true
  rw [h1, h2]; rfl

theorem val_eq (D J0 j : ℕ) (hJ : J0 ≤ 4600000)
    (hP : ((10 * j + 4) ^ 2 + 1).Prime ∧ ((10 * j + 4 + 2) ^ 2 + 1).Prime) :
    val D J0 j = wt D ((10 * j + 4) ^ 2 + 1) + wt D ((10 * j + 4 + 2) ^ 2 + 1) := by
  have ea : Nat.add (Nat.mul (Nat.add (Nat.mul 10 j) 4) (Nat.add (Nat.mul 10 j) 4)) 1 = (10 * j + 4) ^ 2 + 1 := by
    show (10 * j + 4) * (10 * j + 4) + 1 = _
    ring
  have eb : Nat.add ((10 * j + 4) ^ 2 + 1) (Nat.add (Nat.mul 4 (Nat.add (Nat.mul 10 j) 4)) 4) =
      (10 * j + 4 + 2) ^ 2 + 1 := by
    show (10 * j + 4) ^ 2 + 1 + (4 * (10 * j + 4) + 4) = _
    ring
  show @Bool.rec (fun _ => ℕ) (val2 D (Nat.add (Nat.mul (Nat.add (Nat.mul 10 j) 4) (Nat.add (Nat.mul 10 j) 4)) 1)
      (Nat.add (Nat.add (Nat.mul (Nat.add (Nat.mul 10 j) 4) (Nat.add (Nat.mul 10 j) 4)) 1)
        (Nat.add (Nat.mul 4 (Nat.add (Nat.mul 10 j) 4)) 4)))
    (@Bool.rec (fun _ => ℕ) 0 (@Bool.rec (fun _ => ℕ) 0
      (val2 D (Nat.add (Nat.mul (Nat.add (Nat.mul 10 j) 4) (Nat.add (Nat.mul 10 j) 4)) 1)
        (Nat.add (Nat.add (Nat.mul (Nat.add (Nat.mul 10 j) 4) (Nat.add (Nat.mul 10 j) 4)) 1)
          (Nat.add (Nat.mul 4 (Nat.add (Nat.mul 10 j) 4)) 4)))
      (fer (Nat.add (Nat.add (Nat.mul (Nat.add (Nat.mul 10 j) 4) (Nat.add (Nat.mul 10 j) 4)) 1)
        (Nat.add (Nat.mul 4 (Nat.add (Nat.mul 10 j) 4)) 4))))
      (fer (Nat.add (Nat.mul (Nat.add (Nat.mul 10 j) 4) (Nat.add (Nat.mul 10 j) 4)) 1)))
    (Nat.blt j J0) = _
  rw [ea, eb]
  cases hj : Nat.blt j J0
  · rfl
  · have hj' : j < 4600000 := by
      have : j < J0 := by simpa [Nat.blt_eq] using hj
      omega
    have hb6 : 10 * j + 4 + 2 ≤ 46000006 := by omega
    have hblt : (10 * j + 4 + 2) ^ 2 + 1 < 2 ^ 64 := by
      have := Nat.pow_le_pow_left hb6 2
      norm_num at this ⊢; omega
    have halt : (10 * j + 4) ^ 2 + 1 < 2 ^ 64 := by
      have := Nat.pow_le_pow_left (show 10 * j + 4 ≤ 10 * j + 4 + 2 by omega) 2
      omega
    have oa : ((10 * j + 4) ^ 2 + 1) % 2 = 1 := by
      have : (10 * j + 4) ^ 2 + 1 = 2 * (50 * j ^ 2 + 40 * j + 8) + 1 := by ring
      omega
    have ob : ((10 * j + 4 + 2) ^ 2 + 1) % 2 = 1 := by
      have : (10 * j + 4 + 2) ^ 2 + 1 = 2 * (50 * j ^ 2 + 60 * j + 18) + 1 := by ring
      omega
    rw [fer_of_prime hP.1 oa halt, fer_of_prime hP.2 ob hblt]
    rfl

theorem wt_bound (D a : ℕ) (hD : 0 < D) (ha : 0 < a) : (1 : ℚ) / a ≤ (wt D a : ℚ) / D := by
  have e : wt D a = D / a + 1 := rfl
  have h : D < (D / a + 1) * a := by
    have := Nat.lt_div_mul_add (a := D) ha
    nlinarith
  rw [e, div_le_div_iff₀ (by exact_mod_cast ha) (by exact_mod_cast hD)]
  push_cast
  have : (D : ℚ) < ((D / a : ℕ) + 1) * a := by exact_mod_cast h
  linarith

/-! ### The summand -/

noncomputable def F (m : ℕ) : ℚ :=
  if (m ^ 2 + 1).Prime ∧ ((m + 2) ^ 2 + 1).Prime then 1 / ((m : ℚ) ^ 2 + 1) + 1 / (((m : ℚ) + 2) ^ 2 + 1) else 0

theorem F_nonneg (m : ℕ) : 0 ≤ F m := by
  unfold F; split_ifs <;> positivity

theorem F_le (D J0 j : ℕ) (hD : 0 < D) (hJ : J0 ≤ 4600000) : F (10 * j + 4) ≤ (val D J0 j : ℚ) / D := by
  unfold F
  split_ifs with hP
  · rw [val_eq D J0 j hJ hP]
    have e1 := wt_bound D ((10 * j + 4) ^ 2 + 1) hD (by positivity)
    have e2 := wt_bound D ((10 * j + 4 + 2) ^ 2 + 1) hD (by positivity)
    push_cast at e1 e2 ⊢
    rw [add_div]
    exact add_le_add e1 e2
  · positivity

/-- One slice: the true terms with `j ∈ [lo, lo + n)` are bounded by the walk over `X`. -/
theorem slice (P T D J0 lo n nw X : ℕ) (hD : 0 < D) (hJ : J0 ≤ 4600000)
    (hT : ∀ j < 2048, Nat.land (Nat.shiftRight T (Nat.mul 11 (Nat.mod (2 ^ j) P))) 2047 = j)
    (hn : n ≤ 2048 * nw)
    (hX : ∀ i < n, ((10 * (lo + i) + 4) ^ 2 + 1).Prime ∧ ((10 * (lo + i) + 4 + 2) ^ 2 + 1).Prime →
      X.testBit i = true) :
    ∑ i ∈ range n, F (10 * (lo + i) + 4) ≤ (ol P T D J0 lo X nw 0 : ℚ) / D := by
  rw [ol_sum0 P T D J0 lo X nw hT]
  push_cast
  rw [Finset.sum_div]
  calc ∑ i ∈ range n, F (10 * (lo + i) + 4)
      ≤ ∑ i ∈ range n, (if X.testBit i then (val D J0 (lo + i) : ℚ) else 0) / D := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases hP : ((10 * (lo + i) + 4) ^ 2 + 1).Prime ∧ ((10 * (lo + i) + 4 + 2) ^ 2 + 1).Prime
        · rw [hX i (Finset.mem_range.1 hi) hP, if_pos rfl]
          exact F_le D J0 (lo + i) hD hJ
        · have : F (10 * (lo + i) + 4) = 0 := by
            unfold F
            rw [if_neg]
            exact hP
          rw [this]
          positivity
    _ ≤ ∑ i ∈ range (2048 * nw), (if X.testBit i then (val D J0 (lo + i) : ℚ) else 0) / D :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) (fun _ _ _ => by positivity)

/-! ## Data and kernel checks -/

/-- `11`-bit fields: the field at `2 ^ j mod 2053` holds `j`, for `j < 2048`. -/
def T : ℕ := 0x4028072720200b93a9f202d360185de4f1be4fa29603116a6f8d006b162f0f624fc1837f7413f55214c1aa03a1122fa269c7b7c6a9600708362e364bc93f7b2cba500f68326c0e0427ba36113feceaa685c53e010d6ec2045cb4240cc8c472d14d369cab8f712cb1b7f54b391407e6a1085898c5231b57b0bd0c52800e1ed10465e8f6508f01eeaae0d2043639c4e0f23850776e9305b0a135400fdd9ff96aa2f2431e50546f0c0447436021763c5204973b9835509cae0687648cf608e7d9345bc869dcde9d15b572643dcb96967e1b1ba4afed1dd2d2e0c8d30408252cd715842e1e2c71718cf7ea49da06db3cbdaa48bdab118c684a0ef8073a6dedbc020ba3d9844a47dcae511111e39947c156558e920d8cd40af30d9490ce5430e13a9e48b0214be73bd39ae9ee860cd4ac36d609da9d40d4c1fcb6b682d1fcc22eaa8455e7ced0cedff2bf1c54c20de3c1301d0323cfc0369fc0454f9d914de2b6f6054992e98c6e6e861ac6b50a03095e57c1aaa83b5f888d0d2ec26363a453eca67b46662792af5a7ad7e71c069de2e2b86295d187323893dd34572e6525a757f0ea7b1c20a49789ffbf0b8f07c92ddf95c3ef723ae9984b1c08a774a6d23361d48aee7c431a8c3ee68b20e78bb1018d3d1efe65e92de3ed3dd06e07b67b2def77ec526e30be530565d686382a3445a4a1062df3e281d6c5d38bedee1b7782a8483325d202ed98b0e8978ed1ffaee591a251bfe224834795c7ccc3b07c96f2ae9395690d74b5220e49519d8a90327379b4b0d9bfa923feb39891a1b5bce1ffe755c3b92db758318a1512c7d11eceffd19cf6a2ea677dd27d583e0a6a7d16c3a2adae97827cd2d510c141095a9b7f07f81c5b7117689485a4b93f3fa9119336ab51108df017a6b1e78de90d652dc192bcb55bf90d7055573842bb3794fde0ac7f024f0a093148fa667e3ae0371c73fab2811cf6a7f20dd9e1129c0538b516b7c4ca058009349e8ba8a3c64f5ae7068d0e9586bb2c35d6090abae062d2e586432c17a81b23b5539bced84bfc7e488df121a675fb173531de123acbf8a916bb329033fa6746f29cc6e89e550a57d391a86a55b02279cfc5e04fba9e5bbc5e6acaefe03166715deff311888c929cc4a7c3ddac568ce75cc43e32bdca5ab8aeb059fc42f953e2e71cc664163a926546c514abfc56de191823cda63e7d0d2e42ebf510d714cbf7cde32435a5d4c7661eb6591204091304f0f512a5806937a336f903abe0a2c69774138843bec35266b101ee737dc0b28b71d14a22f741882dd98dc7f7a579bc04e0331dba93374bc9db3b5369eeadac6e9e30f9ddd9f125970db6f7d9bfda37d4a37f71a794befd5a621f959f1eeb7de464040056d00d185d2d449ca1ceb0c72eb7d568f16dbc1df9ed8d7c74ea1f5f9675eedac371fbde148a54438483fa364ca5b48857178e05995d861ee3e2626cc7879d2074cf5e5ff96e578d3f5e5267b7ff4cc89c1541c20079ecbb90ad7338c21dbc807d6ed2e1d74ac24749fded573bd21c329d36e5a9210a0e9f992c0b467e5fc56d0903df64e8695e7078a5a17cda30b7f65b2493f7ff64a73a2271245168764fae13b4e260effe195d5a38e1f2f3936a2b71bf1613878c75aa15b5725be35f48b48f8dc4f0598fa40f67479bb53e82eaf49cf1b23753ba3ed7cd84224c17a7daa595e8c886c458b456bfb6c6be4bf67c2858e9a6f7f54d608636b941a2e12c6eaa713bbfbfc48030103af116e33888d233696db292a9169f535ca38ff46c1f5442446fcd99de96aba62a24ca023a8cf82a617ada2d65a4f9eb656f61650d853ca62fb70874c96e0fcbd91ab8cd3e4b616bb76855cd6ae8c461151e5dae4779be29fd13b835de6409bb02eac9e38fa82c3998c7a4905634ce909f90afd73d3837c34391ec4ff618596604125b19efcbea04da909965da286c251aca79cd02bf678ba31a2f29adfd782679f6060990010064d80a4f74d4bb1bd14845719b157af05ee7d510d2843447b64ae2086c13e65a3d4d7c26b07b350b60075f72819471698ade58ff4c899a4b0d22bd63101b9034783bd55203ce1c88ee3040983f3f22f1f27bbc8e020e265c86a4ad3b1d7fb1bc7e6c568c7b95f0a9263b2df9809462ae1d8b7df7b3b3b522ac0d06f7d34eff47449e5444332155746331e5c8fa16ea15fbe69cbb9da8ed5d4d52d6cad01141139d6def8d07f81d027de7ee9e94cb79263186853580bcaf2a7fc2344c645233b9855e2d6e018b4c4986c46d10c9f5653a8271370a3e37e3de2e858c9d9a39d373c69dcc8e687ef40cb5e2ee61ea5b7eb7174bfac8292d0187c4ec45f46d950324174c371d7ad8ceff5065c61d65b92690ca8f25314a72a56fe7fc890addff786db68c24ae3d7d0b4f9d8fa609e888a52ecd185e252fd81b88851d71fa8999443dfeb06f394724d5a6b75c975cfc63d3be62265d6e71964cf590584009d152620013c8a27aa19d2ab2bb02eb5a5642bd28eb3704af23c44eb734f072fa2ca8fd31ca1d0d099c7a90447c47db6e8d57df337bfb10a9b3deb11ce43dee2e24b32f817119474d45a535b22fda5e850b6214ca6eed658e6b59004bde9d7fbcfe3fc0e969c2faccc9edede2da93f406eb1faf2cdfedadcfb5b686d478bbb1246d96686f37e3c9f503ef1def00fd9f85c24d3aa5cd676dde76f821eb396aff74891c1e894a85670175dc726b3cdd2cbf656fad9ea994140ffb295a0c1e3fbb3ae246ef4ef064ee40827e01665e6837d4d20770bcc28b5bf6250898a264e9d983432237977a877db86ad2d5bc60b36e165c1e79af3fd2363bb9be488f4f5944416297eebdb3d635ef55fb5a8b4dc93afe0c01e1b37917b6951f521c5b00847ccf4898593a8b52f687493640b01485e87370564199b60bb33558851d720f8626ddd4dbaaf1ec383d1589208aee9b0cfd86173016c3974d9cb0a16351ccfb08c252d77cf826200009a686f08a31482d54107fb51024f47a425d997fee4c7056dfcf3452118640877202e42c0c7daf0ddc07cb8cacebcf18acb94490b792861cef8ce957ef677d12087954197239d3be5dcdb52a52cf087b760f5013f452e4be8405ca9868451cc0b5716185687d5504709beeb9d3a9d234c395e7de10f3faa970280c1b0cdab23619eb1fe5c52da42e49a717f023ffe5b5255f3f3ae084513404981a28de9e87eafca1566b8cfb9dc990e2cf4c1f450000a10ccca9d66414721278873397aa3b93d08d47f0edcfdedfaa6961c3c710bde32544ad7692164c96b1ad09757ef1da55f51ec16bcfe3ecde6e4d9cf0923b32df7e9f1c07c16e74d66f38876d5488f42156eb26ae959573cc13d9230375a45777b8cfbe5dbe81d984bf544b93706236d40e15aa8b2b2de67a3bb844564ec4ebcb19579161395fecdb6cf51d7ff2d3028ab40d8c28872b1ed7e6a51c7c177355437ac22b619616b5f361421cb45f5d84b808376c4ea7fb4279092ff46ffe548080a01604bbc0f4ab78ae4d6ee1b673bd62395391af9369acedb9400a568354b1416a184ea9c21731d11c9783f4827d84c8bd5dc42149c0475b4f9d81e67819f4dabaac4fa4c73ce898a06539002473251b41fe17dd5330ed7b543b4732359d7dd287af9f4dd6cc489be71b0b55950e4870a89a72a41217e9137165c0eafd3262357082c7cc3b7b25aeeae93866bd43e52896c41c5af51bbb70d8566159ae72aba807625ece11c6ea3e801774aa72586b7a1527c6b367fe8289e60f839d0bbe09990dc34df6cf03018d5b3e67909fc7fcc6837dc87550a63d7c3d537090f1aac92193441148796df9a34160edb5d137e9ea203851a86b850e4806f651b4ffca9c325456668130473c12dc2b6405e7c09ee61f6ea0d7b9b7c6642c10cb48cdda93650f467098058d92a0a868039d7040b09dfb55eb8c40f4644d68c00494f9fee009caf30389a003cfc26e0680213400400000

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem T_ok : ∀ j < 2048, Nat.land (Nat.shiftRight T (Nat.mul 11 (Nat.mod (2 ^ j) 2053))) 2047 = j := by decide +kernel

set_option maxRecDepth 100000 in
/-- The sieve entries: prime `p`, doubling count `d` and four residue classes, packed in two numbers. -/
noncomputable def Ls : List (ℕ × ℕ) := [(14549005,154619871236),(27000849,171800788992),(102498333,68721836042),(152698917,2752527),(89784361,326421315595),(190447669,120260788263),(81395773,704378699805),(286785609,68722622512),(14155865,1460298579982),(253231201,618478043211),(173539429,1013620277287),(425197677,120269439005),(135790705,1374399627299),(156631177,1700822646801),(106299541,2113142784004),(383123613,1116695167104),(613810349,446682103938),(219545781,2199034789980),(370540737,1786728022043),(324403397,2044429991937),(819331301,566955212879),(60162281,3745225506941),(781582577,927743606790),(1070858497,17199792232),(416547085,2903403790559),(257163541,3693701627953),(802423065,1529040732193),(303300901,3779595993191),(382992697,3796779401312),(483655997,3453193682955),(1192493393,893372727483),(1406402909,223373033555),(278135137,4913469718673),(43254133,6219133485269),(211026309,5806843101211),(525599117,4655792128033),(680788369,4088840585374),(454295961,5153964163454),(894697893,3556271849595),(982778289,3401667444761),(592708033,5274226524557),(1679032777,962101117167),(1179910605,3075245473879),(1620312573,2095981265120),(2064777737,481046167997),(475136541,7335833108799),(1917977133,1700837720386),(2349990457,137497411706),(957481537,5978669711362),(2270298705,876197577111),(2215772761,1236956742185),(756154981,7421759193275),(80872041,10256432890083),(2085749377,2456803213327),(1431437965,5343018221618),(2727477909,171814552091),(588382881,9139744014599),(1146225317,6923487543970),(2589065917,1425936482948),(634520261,9569188315835),(2618426077,1855449989668),(353501941,11544942608602),(940704505,9208459166080),(1263665921,8023018177133),(3050439429,773128585725),(2429682461,3728065692184),(2580677417,3315774128483),(3222405941,893367747269),(3373400893,412400484542),(2643592021,3813946426078),(445776729,12884983152876),(3373400941,1237009957287),(2748449649,3865579487281),(642909089,13314516058144),(3847357353,326488555914),(353502125,14706003673756),(613548985,13847043637673),(2563900369,6270681088756),(3830580197,1425996513762),(2312242161,7851245961875),(1293026293,12094721360171),(156369917,16887842997003),(1150288905,13022430888281),(4220519449,721658839292),(3071280165,5635120824436),(3033531437,5927121584687),(3889169477,2834713936693),(4283434057,1288566473218),(147850325,18434120483002),(89130077,18812047327657),(1963983977,11338745381750),(3926918273,3710883726220),(596640925,17832753759010),(3079668905,7868382446742),(1490027697,14517067448925),(1733297341,13726833180986),(4115662017,4037334008530),(4388291789,3126841049516),(4958717141,927802982949),(768607457,18296715608130),(1653605629,15152796663924),(3582985481,7456141345460),(2190476561,13297219142925),(2706375957,11252932936075),(3985638697,6356710719594),(4308600145,5721066700861),(1431307613,17712561783266),(4786750821,4105993454912),(2173699457,15290114507924),(3335521685,10874923910039),(974128537,20615948534387),(5692720557,1632151143367),(5394925001,3332907861347),(529532369,23399154450603),(2685404629,14637410681087),(2635073037,15805521331406),(508560913,24584490058538),(1594885693,20890896302338),(2668627521,16561519198852),(1804600905,20237900056028),(4681893453,8521234515384),(5508171349,5274221938244),(2878342757,16320879789637),(2412775033,18571644239959),(4107273861,11837014410239),(2878342813,17283127050569),(173016737,28432822305405),(4136634029,12403949962280),(919602873,25787057439877),(5642389189,6648649352595),(3675260621,14843567407620),(6317672153,4226307327250),(4891608817,10479779841321),(303040253,29480852521245),(344983305,29515073193294),(2366637893,22265233146780),(5189404497,10909231744735),(844105557,28776454816293),(3822061409,16784802055499),(1502611309,26491455014026),(3507488633,18485749088567),(1871710093,25529445384905),(4333766557,15719664583961),(4245686197,16492910477483),(349177801,32796485616728),(6527387597,7559241663703),(4325378017,16922200508160),(7223642093,5257212461768),(101713925,34840885462199),(68028437,35253310587277),(5193467937,14465666646442),(5801642025,12111934260323),(2630748225,25512298676864),(7299008593,6665961472814),(8838318169,498380309364),(4664985693,17661107372632),(3708684393,21784302846359),(843974769,33655446701559),(7898794149,5652249708153),(3394111661,24240959652807),(8871872701,2078924080120),(3394111709,25065475671929),(7747799265,7301507712765),(3528329449,24722001757143),(7441615093,8899224405862),(6896355577,11201369736739),(7458392325,9105503159264),(3868068125,24223858688477),(6808275237,12318240276729),(3230533941,27247558787244),(3511552329,26440115290225),(2966292813,28742076204205),(881723733,37418033086731),(1410206041,35321980519499),(7861045617,9311607981541),(5965220229,17420445943749),(5860362633,17918850630187),(7022184873,13709560514794),(7655524781,11184204154474),(3201173977,30185196225765),(3356363253,30030449346770),(5105388029,23003870267706),(3964537377,28295504331362),(7496141361,14104838407487),(1376651833,39307789468366),(2395867709,35201695483381),(512625225,43121625662897),(1045301857,41352186692397),(2014186101,37727266144846),(4031646337,29669689526489),(768477829,43104456934808),(10612509337,3126854420242),(9618459305,7473472078805),(9471658677,8280705469043),(7185763005,17781317043761),(6594366145,20272595992655),(2408450777,37830365544984),(3578661605,33243085539773),(919472877,44272771531651),(7575833329,17077100085682),(11262626577,2525569877815),(4933421845,28518588222187),(11606559529,1529221219536),(2903378733,37246122067516),(1959660369,41730191262387),(9391967069,11493549671651),(4870507365,30151051968517),(11870800777,2096082716518),(7953320845,18210754791619),(2085489561,42451833192544),(1825442745,44066500118445),(11581393885,4724666664402),(323881953,50904042178867),(1078856681,47949368263008),(4061006837,35940493428168),(3721268241,37812927335171),(11430399013,6580165542893),(6577589297,26663444284320),(5285743681,32229435247675),(1884163169,46712455430328),(7886212205,22334159717016),(202247305,54288729375313),(12890016913,2456955389334),(10708978837,11459391782935),(9127726237,18073422923426),(3398306997,41953517241461),(12416060601,5085458466367),(3276672229,43276279351107),(9555545329,17764022750158),(7705857281,25615338440813),(6015552801,33088704087270),(4706929965,38655029543813),(2278427965,48877154336902),(6539840853,31834680852968),(6506286441,32315717190140),(12042767737,9913070388467),(8402111873,24962431191828),(9551351173,20324174397931),(3943566733,43430741544086),(14500629949,1013880980922),(11501702601,13503644042708),(3192786381,47605702460750),(8553106901,25787343700761),(1095634405,56607982879881),(151916029,60885554957068),(11031940617,16527096286254),(4509797917,43585658422340),(516820513,60009583609131),(1955466805,54460532392924),(8825736793,26938503200867),(8259505757,29326101974122),(14429326961,4398303545031),(4119727733,46695110150074),(8452443773,29085685385603),(1921912469,56247147431669),(252579505,63565622414212),(2186153657,55783498711272),(11472342737,18159181892869),(12428644053,14311020300592),(12978097901,12472589881031),(1758334713,58635149379416),(5394796301,44083914867713),(9966587685,25769911913451),(11476537129,19654230671728),(189665073,66022650938076),(11149381453,21612418435849),(3389919065,53601194741570),(11912744853,19722757474202),(4656598945,49650072291370),(13980536749,11665252420623),(11501703093,21956337598938),(370020305,68032718045905),(2479755225,59528643216391),(8771211241,34033808441696),(9027063805,33329442849071),(2106462241,62294704390467),(15293354021,8349569256342),(12881629241,18571514482165),(16430010429,4106284173166),(5063315537,51007518278095),(483135593,70179890793645),(8041271417,39496549404562),(15062536325,10943936464331),(436998289,71056063728856),(2018250909,64785572694038),(5663101093,49993707948042),(14840238257,12610151648482),(14169149633,15634011260648),(11639984329,26130719444136),(7647006961,43173022797976),(14336921853,15977612314376),(7336628485,44787919753470),(797708565,71846467078529),(13120573741,21784253565907),(7256936761,46007800827368),(4107014469,59116174051837),(15800734041,11562080014466),(2949386601,64476491678775),(15150616961,14912129995109),(16031420813,11510659943718),(5717627297,54099823297856),(617353637,75059222939259),(11975528901,29085773466155),(16291467729,11613622374629),(10532688373,35820115332948),(11564487181,32006578766763),(6921392669,51299670294732),(4673245737,60713681817968),(14823461425,19276032248745),(16803172929,11441950428558),(14571803249,21406696079662),(2555122297,70764456837456),(18241819261,6580087688343),(9421198005,43671396289964),(16702509753,13915839008358),(13506450113,27144741192300),(7290491597,52811397989501),(18724164305,6047646484711),(14064292605,25890629747223),(18107601677,9603856992718),(12608869145,32332779621164),(5499523885,61796032582115),(499913541,82686984588056),(18279568201,9930276735481),(10545271645,41953310150985),(20389303145,1838752859213),(14693438317,25237295862117),(4253815681,68341914273725),(14479528849,26732197579262),(14169150365,28209919558270),(12415931349,36352724963379),(5273031641,65678937819895),(10654323693,43980931728900),(5583410169,64957527885512),(15033177121,26938099372596),(20737430597,4192400049410),(18791273549,12301101042411),(16597652569,21492398426357),(16308245617,23089842229636),(11136668789,44341315768900),(1858868365,82755625815733),(395056281,88957651389437),(2915832993,78769929719241),(7634425009,59717880381738),(755766461,88098949432177),(18996794581,13795609153443),(12013278469,43225067292064),(7063999761,63703458383375),(2089555237,84422226217661),(13477090601,37847388918034),(4295759165,75798144615550),(5591799105,70558040067019),(2550928713,83151217885665),(30152037,93957136189575),(21232358781,7524869346023),(21161055633,8160520180508),(19684660661,14826550856718),(21429491137,7886083589669),(15515522501,32177941517409),(1737233869,88751404748754),(6497768969,70283195714451),(19097458197,18880828412299),(5444998681,74870484894660),(5193340453,76106834122172),(3880523321,81828434673876),(17214215741,27281722446732),(21358188101,10445430068273),(22964606549,4140766333408),(10096481897,57191799199224),(3817608813,82979037908578),(23774107253,1374981719246),(21416908457,11922890167511),(14961874613,38568816678501),(5403055805,77859488533800),(13456119513,45355121774306),(4362868449,82738846893334),(19349116645,21424055124043),(20129257197,18365755295939),(15259670265,38517897692202),(7647008521,69974309863959),(18485090113,26543007339517),(18111797085,28553665315282),(18455730061,27969245678354),(16304052117,36919731818964),(3888912293,88047268399760),(1057757113,99987190058303),(2362185673,94919489487502),(18015328213,31010386739785),(2106333153,96379452394589),(16887060457,35975334200166),(7353407477,75231198447494),(24327755805,6391186067436),(3440121909,92359571539578),(16639596617,38637719786112),(12575316045,55354094520250),(12453681237,55989419512217),(663492721,104763355040040),(24302590077,8143853061824),(8330680453,73702392726028),(915151005,104488158106326),(8771082413,72585718137267),(14202706105,50543453016176),(15872039105,43843189871583),(4744550609,89696578308728),(8737528025,73478740249533),(1884035301,101756758134062),(9840630005,69441171231944),(16643791101,41712907064187),(24583608597,9603641775680),(776739121,107598221149264),(9387645253,72670970385812),(6187391305,85848338991464),(13896522065,54409249818447),(990648697,107958499808116),(12722116993,60043869164225),(26148084121,5463500132506),(12294298025,62483396170583),(10352335281,70575743303842),(20464802229,29223769473409),(23455341037,17936168390259),(11476408829,67277075121383),(17038055941,44634007143666),(18568976913,38568861767785),(18480896545,39204863610404),(9152764461,77619110612074),(15981091381,49787584385168),(26345216589,7748414738827),(1821121105,108268122278100),(24776546921,14654493694070),(25179200125,13348834121786),(14542445193,57123875586656),(6397106861,91104867129869),(26341022385,9483573531180),(26504600249,8950822737770),(16689928905,49426645652980),(22629063381,25306474351391),(2790005509,107391993382965),(11266693925,73220772337172),(143399729,118987960882590),(9643498305,80351098175979),(28593363797,3075723234210),(5369502553,98269203009760),(24571026277,19825785312498),(11803564945,72877928873992),(23639890845,24602126060318),(126622661,121599863424367),(5646326737,99196927742206),(9081461721,85263787628789),(20246699017,40355769095268),(20712266777,38723506674090),(2186026029,114950951145182),(25753820221,18692312926694),(19261037637,45423796557219),(14282398805,66091783291826),(10671103105,81639645643126),(10335558797,83219417667746),(9261816985,87823972568640),(16597654693,57982961582522),(22440320181,34325887192460),(9526058185,87565897701803),(4090240225,110243735932292),(4258012409,109969058957215),(27645451529,14448549303477),(22427737377,36232653968356),(19508501813,48533348030136),(19416227129,48980609860939),(15037373761,67053302977817),(26945002845,18760865026051),(4182515049,112202645766652),(16245333361,62929973287446),(23342095733,33931168711123),(23392427389,33862055234969),(4396424585,111875643675528),(27016306069,19430680696363),(5709241753,106773661222533),(20468997541,46523526418562),(20032789957,48860373714216),(8632671713,96035537951696),(11904228853,82978939082972),(22410960377,40012012198677),(21131697665,45390076052562),(1997282853,124382922148402),(8397790781,98578554687582),(8683003465,97616694479381),(25686711885,28037942481535),(24717827693,32556420304253),(927735409,130069227114854),(12038446729,84972623888640),(28698222229,16940042553848),(19814686369,53533297083916),(2555125421,124434284023814),(27922276033,20873794426675),(6472605381,108800933234247),(31734898397,5738239498751),(25380527869,32315503155697),(20796153601,51161884137481),(16954171149,67104890426744),(27704172345,23828715673639),(9958072137,96791484177476),(2601262929,127063024208410),(26865311605,28295450728783),(12390768517,87858026650184),(15209340817,76519824427798),(9215680409,101206685261141),(25871261597,33054240283260),(13628088229,83340183604383),(2676760501,128471783705136),(20452220897,56419543418484),(23287570449,45630245048522),(29461585949,20547182141021),(34171789353,1460709233569),(10243285037,99541129888596),(31483240525,13091827353968),(14785716305,81553734763934),(3700170853,127303381028861),(4358676585,124675099330791),(31969779837,11923392171957),(32045277321,11820533025074),(8133550241,110175193140224),(7298883761,113868181610606),(7164666041,114556250359402),(23182713029,49152110236091),(22129942765,54151418221286),(34737889549,3058215033635),(12575187253,94524256030426),(31629910337,16681971881919),(29683753289,24790585319492),(24394735961,46729558890487),(9865666941,106859544054503),(17939702149,73925762615835),(20661805461,63050314816453),(22431801761,56006848811894),(34301682101,7731786811520),(4287242689,130876603897602),(34733695453,6649467504713),(12579381733,97531192803799),(16563970537,81278706256819),(27213308401,37796334800738),(12885565941,96551723206751),(2278171145,140342879326796),(12868788769,97376587743658),(13271441957,95795594399476),(19432874545,70764947309162),(22243058233,59391732483753),(26022126197,44943582167892),(14785585797,91243442208777),(1254761105,146871668704702),(17830650525,79182806518549),(4924777149,132594850467905),(1435116257,147507337889187),(7172924133,124073707703873),(13707649773,97444880715564),(22356304649,62500827567416),(26944873257,44256420954888),(8255054645,121015728999791),(32208724805,23176413318227),(29377569617,34979368665316),(30933656409,28742650563995),(37371913109,3402543138788),(6094988205,131924884721594),(37782954929,2199724887751),(12445164485,106327319380663),(33269883849,21096958402925),(22029149141,67346256494843),(3976864733,141425048033532),(7869178873,125962805322710),(14085137413,100709074997170),(20145906713,76227951331869),(11186873385,113199235597323),(22972867645,65266554510678),(38680536129,996667956539),(7592354893,128540505673397),(1426728057,154550882012482),(6728328317,132903923095276),(28974916741,41919541154006),(22402442401,69320980569706),(24424096949,61383943134372),(9848890565,121359397162211),(12818457805,109333334987136),(23312606425,66556036251749),(7567189213,131117740197810),(16505251061,94919541001777),(16383616257,95624160478961),(15670584601,98957283033150),(16870155569,94455697509898),(27158783293,52518959063625),(32045147521,33673796649000),(26865182093,55095923974927),(14546511261,105828196294550),(4400489905,147730844353392),(20317873597,82739138136900),(23790757325,68788432281283),(33437656537,29481446411846),(4719257057,147249568811713),(34465261049,25821401064512),(2945066501,155134821012497),(40739939861,602312935361),(6191457833,142456693064157),(37422245429,14740471554539),(36017153625,21114670027812),(545924709,166611419006763),(222963305,168002463209174),(32980477569,34239993091888),(17029539501,100331227713300),(34196825801,30495076126385),(12566800085,119297664881500),(38621816541,12714049276586),(15557338869,107598529693922),(39167076121,11511473900144),(19676145461,91826489402512),(10368984909,130361435100616),(23396493141,77138079783272),(15930632045,108131123595473),(9236522901,136237182488357),(29222381469,54512903914617),(22305974201,83322795989732),(18451408833,99248147277432),(17709017029,102358480850770),(2290755537,165717624100289),(42484770829,2113645189251),(4555679777,157814959248341),(41125816369,8298892233197),(17709017149,104420068298674),(5029636169,156560845706108),(20322068561,94060689362259),(9949554781,136752611331827),(5486815329,155100843346698),(6237595765,152369269181023),(19189606529,99523310001851),(15737694397,114693025047098),(30765885633,53206195774605),(7521052885,148761270292862),(12331919577,129125104485594),(21127375085,93441419388318),(34695948549,38278108020864),(13166586129,126668138089568),(30338066721,56608340972825),(25497839965,77464549333475),(336210277,180664348184638),(39796222313,19104146531705),(11149126005,136649584283261),(23396493729,87239548085373),(41775933909,12851566873418),(25334262249,80539737135794),(9219746285,146613854408849),(24432486913,84646542705266),(17092454941,115191839592901),(42774178341,10137176640188),(7659465301,154791712917964),(32942729829,51505423721766),(3439995501,172486278782652),(38990916233,27351284715194),(28316412573,71417315072195),(26684828345,78580982096629),(12151564997,138315219478529),(35278957261,43723295038224),(2487888605,178310515267430),(40605723377,22523212865251),(31055293233,62741272993675),(30476479293,65318524819328),(9936972629,149860890972350),(15859329897,125946699189062),(38982527853,31302356965501),(24034028429,93080989998560),(43826949017,12215086228904),(29566315429,70832645876299),(28622597033,74767099110007),(39221603261,31697497233588),(14739450829,132251681426573),(23379717113,97616157091785),(22679268349,100554778218001),(40857381897,26302769930343),(26374450229,86380613084499),(9718869049,154670962711123),(37912980545,39325608317387),(39833971801,31869009273307),(29897665641,72843281570162),(32938536065,60799690352775),(41385864365,26955908388864),(4555680993,178706346280123),(667561193,194769101918551),(8238279965,164653334659417),(14177414473,141082136546807),(6652833101,171971610414060),(41364893025,30134174095617),(16945655141,130224242562184),(13263056241,145514516319977),(11799244169,151922868619065),(24256327069,101241114863940),(47081729441,7817086903880),(1951018409,192810958456656),(39448096181,39427805556104),(18661125573,124847613935853),(31868988929,71777871864505),(11795049997,154206565313606),(7546220057,171816416845273),(1263152677,197758132951682),(16580750893,135154858857855),(25963408953,96930253636493),(13732818553,148126196827596),(23274860165,109247203254821),(21609721501,116480813959127),(17713213093,132577917015249),(35975212721,57982242662707),(33827729089,67053772740761),(14567485133,146149916415967),(13711847173,150617288214025),(4903808777,186762826752271),(34268131089,66624287676560),(5977550633,182914886932154),(16006131521,142250768335870),(20254961477,124915778982643),(47417274189,13796599270553),(31948681041,77223557737971),(23300026229,113267287139135),(50693025661,1203537580869),(33609625473,71246286554803),(42904203173,33793503926974),(30430343121,85642919676393),(21513252829,122373522852014),(50663665645,3248256846419),(6942240757,182468573007031),(17767739385,138195744855508),(26391228417,103010998165766),(31059488781,84096752683395),(43113918505,35202576028067),(37686489173,58188421540411),(3649712217,197672662208496),(49464094833,10428425972000),(16408785017,145960356031202),(33202778237,77240753204904),(25531396229,108801234964233),(35425759377,68479087815862),(14252912789,155273081128488),(18501742761,138213605376571),(51825488057,1993503415728),(35027300561,71210997130168),(41620746469,44548045151664),(41075486973,47194712965359),(49124356361,14431638003892),(33748037913,77688093547388),(4941558049,195817292435212),(8036954413,183345135092313),(50156155193,11029722048995),(20485648709,132767330470523),(2328506717,207551066149267),(15838359905,152283186731200),(45626306925,30477518644374),(9660150161,178414573846762),(11371426201,171542347647295),(7378448809,188172004234988),(23744623025,121273772020131),(6308901333,193309088419342),(23409078765,123678944793123),(17029542409,150289691978798),(43864699413,40578877370699),(40257597981,55491899168420),(8854843945,184323429769185),(29318853173,100709983191761),(12663272025,169548186792095),(14655566429,161457544499345),(30921077365,95245483780567),(47912202893,26062001811038),(11514032793,175355963642786),(35924882093,75711785873311),(4232721097,206004284433583),(47924785873,27179709632600),(1770664681,216638889008357),(801780461,220676469953439),(11354649337,177657039958679),(19827143461,143710911728696),(3628741429,210334626350812),(2664051521,214491093935749),(5373571961,204355748106133),(11992183713,177933319276923),(47186588589,33982908994064),(29167858617,107993916247606),(22616355777,134965411719434),(43487212529,50303318761527),(23115478013,133951813462235),(11274957825,182519980496051),(49845777433,24946028452483),(24575095877,129210914837229),(378156117,228596404720788),(47887037545,34343351491782),(52668544109,14826465668432),(26366063745,122905960386930),(22624744593,138504106816645),(50688832669,23760989982701),(30757500069,105536190950670),(56414057673,1065852084202),(16396203233,165392177563105),(45676639473,45733173275178),(46586803465,42417840987868),(50416203037,27076336425831),(17058903341,163983098122244),(4849284417,214336914201455),(6145324369,209303969465584),(19684537701,154189582708157),(47438247281,40716337820675),(14332605821,176524321624766),(49057248641,34360553250103),(54098802061,13917025209824),(49434736025,33225973052015),(46175761825,46713147364697),(47174006205,43105044668236),(14659761621,176695773896041),(7512667613,206108571206598),(11421758981,190784254246954),(39687173649,75215070299722),(33672541745,100400935076135),(20494038581,154448755688088),(42384111181,65199292417015),(41004185177,71056126128324),(53863921249,18520122470327),(15599285869,175459221901856),(50412009133,33965442866584),(19516765881,160717918842749),(23077729997,146475918044228),(58251163345,2474617872756),(23971116777,143297300936332),(26932295425,131581828797163),(3167369029,230091570546714),(3993646921,226775140015475),(12701022045,191453602125155),(22285006689,152266991862117),(58544764789,4089894016797),(12608747405,192655819808946),(34922444713,101739903066692),(30019303369,122373520625835),(27561441237,132647380584404),(23350360049,150376500041473),(2739550213,235141331036739),(2559195169,236362226862295),(26324121653,139363544214254),(24109529153,148641359074956),(20401764453,164447480710030),(53683566705,28330903081403),(23937562749,150376522061541),(11971213465,199872491421739),(28589045957,132561525933935),(19990722761,167849089827864),(32217118933,117974787040817),(50416203997,43568960512167),(306854113,248885156130103),(53129918721,33071760812473),(18468190493,175527683824765),(54560176421,27832709550530),(33127282985,115691041457009),(38697318717,93218027091850),(23065147713,157317935530347),(55533254989,24534204027146),(54958635385,27642969860293),(55029938557,27420019268923),(55369677201,26372056816902),(12977846677,200077548462586),(45026523553,69011781333573),(49535400397,51299861537481),(26244430301,146975377590854),(25984383461,148177572206109),(61057153557,5344457526485),(46473558577,65559052035631),(21236431441,169479681749555),(16865966701,187863572809641),(23044176505,162762408341684),(7630109349,226655039659028),(16756914857,189341042870235),(33999698637,119333223007133),(62957173461,859381575491),(40169519841,94403451041995),(33299249893,122612976464752),(7147764477,230142146783368),(54602119953,36112205756279),(37162203937,107821226668075),(14160640813,202241465399762),(36273011513,111876839050648),(23211948869,165581100027377),(27871820633,146838009416102),(57177422705,27213901733367),(35232824193,117374765892323),(7936293769,229317541374012),(61094902693,12061777071788),(38185614253,106034544914427),(14907227065,201588650031560),(19340606417,183843187331552),(29767646177,141408031616033),(27330755573,151733056319102),(40320515073,98734370851443),(7625915405,232856991177965),(25745308689,158709645312012),(59438152745,21114301723886),(41595583541,94403468867991),(21349678181,178156315876462),(62026038385,11751751952112),(22909959301,172315616087801),(23639768201,169395467584050),(51930348725,54273236926515),(3322559697,253851483375889),(10633231581,224112134203081),(37518720241,114333610806735),(55692639501,40374023230820),(34427518233,127682273611984),(18627575073,192534965794817),(20808613165,183808481172879),(6145326453,245106210512678),(13892205945,213444366437286),(51313786245,60371250977288),(6443122065,244367073749824),(53540961693,51660299317431),(54757309877,47090904343396),(42518330817,97427952378497),(29692149193,150100615641816),(66539109893,207405324507),(62026038793,18760690185701),(6971604497,244402702910955),(61346561565,21887403046571),(65549254185,4879879775848),(4639571521,254778858280084),(2030714469,266082714788747),(60130213505,28587503532161),(4018814625,258970314219989),(32221314745,143864389581261),(35186687677,131788297081195),(54346268357,53447850072245),(59979218633,30443338476696),(43118116577,99918622633951),(3884597005,261375074250450),(34356215613,137388063075299),(53478047553,59133507416934),(17826463577,205576147044540),(66031599461,8333874564755),(58326663033,40236650337752),(42744823677,104127244680645),(31277596561,151442377410818),(28660350893,162643144480831),(64945274829,14569274091928),(25762086877,175338121344164),(36637917161,130998076313857),(15674785777,216998988365345),(34276524029,141013866779460)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem Ls_ok : Ls.all (ent okE) = true := by decide +kernel

theorem init_bit (W i : ℕ) (hi : i < W) : (Nat.sub (pw W) 1).testBit i = true := by
  rw [pw_eq]
  show (2 ^ W - 1).testBit i = true
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hi

/-- One sieve slice of `2 ^ 18` indices. -/
noncomputable def run (lo : ℕ) : ℕ :=
  ol 2053 T 1000000000000000000 4600000 lo (sieve sv1 lo Ls (Nat.sub (pw 262144) 1)) 128 0

theorem run_bound (lo : ℕ) (h16 : 16 ≤ lo) :
    ∑ i ∈ range 262144, F (10 * (lo + i) + 4) ≤ (run lo : ℚ) / ((1000000000000000000 : ℕ) : ℚ) := by
  have hL : ∀ e ∈ Ls, ent okE e = true := List.all_eq_true.1 Ls_ok
  apply slice 2053 T 1000000000000000000 4600000 lo 262144 128 _ (by norm_num) le_rfl T_ok (by norm_num)
  intro i hi hP
  exact sieve_sound lo i h16 hP Ls _ hL (init_bit 262144 i hi)

theorem step {n A lo r A' n' : ℕ} (h : ∑ j ∈ range n, F (10 * j + 4) ≤ (A : ℚ) / ((1000000000000000000 : ℕ) : ℚ))
    (hlo : n = lo) (h16 : 16 ≤ lo) (hr : run lo = r) (hA : A + r = A') (hn : n + 262144 = n') :
    ∑ j ∈ range n', F (10 * j + 4) ≤ (A' : ℚ) / ((1000000000000000000 : ℕ) : ℚ) := by
  subst hlo hn hA hr
  rw [Finset.sum_range_add, Nat.cast_add, add_div]
  exact add_le_add h (run_bound n h16)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The indices `j < 16`, Fermat tests only. -/
def k0 : PLift (ol 2053 T 1000000000000000000 4600000 0 65535 1 0 = 98817566528013830) := ⟨by decide +kernel⟩

theorem c0 : ∑ j ∈ range 16, F (10 * j + 4) ≤ (((98817566528013830 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) := by
  have h := slice 2053 T 1000000000000000000 4600000 0 16 1 65535 (by norm_num) le_rfl T_ok (by norm_num)
    (fun i hi _ => by
      have e : (65535 : ℕ) = 2 ^ 16 - 1 := by norm_num
      rw [e, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hi)
  rw [k0.down] at h
  simp only [Nat.zero_add] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k1 : PLift (run 16 = 104049690447063) := ⟨by decide +kernel⟩

theorem c1 : ∑ j ∈ range 262160, F (10 * j + 4) ≤ (((98921616218460893 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c0 rfl (by norm_num) k1.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k2 : PLift (run 262160 = 820532132) := ⟨by decide +kernel⟩

theorem c2 : ∑ j ∈ range 524304, F (10 * j + 4) ≤ (((98921617038993025 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c1 rfl (by norm_num) k2.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k3 : PLift (run 524304 = 248134782) := ⟨by decide +kernel⟩

theorem c3 : ∑ j ∈ range 786448, F (10 * j + 4) ≤ (((98921617287127807 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c2 rfl (by norm_num) k3.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k4 : PLift (run 786448 = 124021394) := ⟨by decide +kernel⟩

theorem c4 : ∑ j ∈ range 1048592, F (10 * j + 4) ≤ (((98921617411149201 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c3 rfl (by norm_num) k4.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k5 : PLift (run 1048592 = 69227403) := ⟨by decide +kernel⟩

theorem c5 : ∑ j ∈ range 1310736, F (10 * j + 4) ≤ (((98921617480376604 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c4 rfl (by norm_num) k5.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k6 : PLift (run 1310736 = 46076516) := ⟨by decide +kernel⟩

theorem c6 : ∑ j ∈ range 1572880, F (10 * j + 4) ≤ (((98921617526453120 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c5 rfl (by norm_num) k6.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k7 : PLift (run 1572880 = 31938622) := ⟨by decide +kernel⟩

theorem c7 : ∑ j ∈ range 1835024, F (10 * j + 4) ≤ (((98921617558391742 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c6 rfl (by norm_num) k7.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k8 : PLift (run 1835024 = 23598967) := ⟨by decide +kernel⟩

theorem c8 : ∑ j ∈ range 2097168, F (10 * j + 4) ≤ (((98921617581990709 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c7 rfl (by norm_num) k8.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k9 : PLift (run 2097168 = 18466963) := ⟨by decide +kernel⟩

theorem c9 : ∑ j ∈ range 2359312, F (10 * j + 4) ≤ (((98921617600457672 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c8 rfl (by norm_num) k9.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k10 : PLift (run 2359312 = 14561383) := ⟨by decide +kernel⟩

theorem c10 : ∑ j ∈ range 2621456, F (10 * j + 4) ≤ (((98921617615019055 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c9 rfl (by norm_num) k10.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k11 : PLift (run 2621456 = 11384173) := ⟨by decide +kernel⟩

theorem c11 : ∑ j ∈ range 2883600, F (10 * j + 4) ≤ (((98921617626403228 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c10 rfl (by norm_num) k11.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k12 : PLift (run 2883600 = 9525075) := ⟨by decide +kernel⟩

theorem c12 : ∑ j ∈ range 3145744, F (10 * j + 4) ≤ (((98921617635928303 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c11 rfl (by norm_num) k12.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k13 : PLift (run 3145744 = 8104303) := ⟨by decide +kernel⟩

theorem c13 : ∑ j ∈ range 3407888, F (10 * j + 4) ≤ (((98921617644032606 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c12 rfl (by norm_num) k13.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k14 : PLift (run 3407888 = 6742340) := ⟨by decide +kernel⟩

theorem c14 : ∑ j ∈ range 3670032, F (10 * j + 4) ≤ (((98921617650774946 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c13 rfl (by norm_num) k14.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k15 : PLift (run 3670032 = 5877762) := ⟨by decide +kernel⟩

theorem c15 : ∑ j ∈ range 3932176, F (10 * j + 4) ≤ (((98921617656652708 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c14 rfl (by norm_num) k15.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k16 : PLift (run 3932176 = 4944388) := ⟨by decide +kernel⟩

theorem c16 : ∑ j ∈ range 4194320, F (10 * j + 4) ≤ (((98921617661597096 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c15 rfl (by norm_num) k16.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k17 : PLift (run 4194320 = 4515372) := ⟨by decide +kernel⟩

theorem c17 : ∑ j ∈ range 4456464, F (10 * j + 4) ≤ (((98921617666112468 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c16 rfl (by norm_num) k17.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k18 : PLift (run 4456464 = 9305684) := ⟨by decide +kernel⟩

theorem c18 : ∑ j ∈ range 4718608, F (10 * j + 4) ≤ (((98921617675418152 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c17 rfl (by norm_num) k18.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k19 : PLift (run 4718608 = 14550660) := ⟨by decide +kernel⟩

theorem c19 : ∑ j ∈ range 4980752, F (10 * j + 4) ≤ (((98921617689968812 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c18 rfl (by norm_num) k19.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k20 : PLift (run 4980752 = 13100674) := ⟨by decide +kernel⟩

theorem c20 : ∑ j ∈ range 5242896, F (10 * j + 4) ≤ (((98921617703069486 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c19 rfl (by norm_num) k20.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k21 : PLift (run 5242896 = 11911761) := ⟨by decide +kernel⟩

theorem c21 : ∑ j ∈ range 5505040, F (10 * j + 4) ≤ (((98921617714981247 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c20 rfl (by norm_num) k21.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k22 : PLift (run 5505040 = 10774380) := ⟨by decide +kernel⟩

theorem c22 : ∑ j ∈ range 5767184, F (10 * j + 4) ≤ (((98921617725755627 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c21 rfl (by norm_num) k22.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k23 : PLift (run 5767184 = 9799141) := ⟨by decide +kernel⟩

theorem c23 : ∑ j ∈ range 6029328, F (10 * j + 4) ≤ (((98921617735554768 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c22 rfl (by norm_num) k23.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k24 : PLift (run 6029328 = 9075728) := ⟨by decide +kernel⟩

theorem c24 : ∑ j ∈ range 6291472, F (10 * j + 4) ≤ (((98921617744630496 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c23 rfl (by norm_num) k24.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k25 : PLift (run 6291472 = 8216784) := ⟨by decide +kernel⟩

theorem c25 : ∑ j ∈ range 6553616, F (10 * j + 4) ≤ (((98921617752847280 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c24 rfl (by norm_num) k25.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k26 : PLift (run 6553616 = 7611458) := ⟨by decide +kernel⟩

theorem c26 : ∑ j ∈ range 6815760, F (10 * j + 4) ≤ (((98921617760458738 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c25 rfl (by norm_num) k26.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k27 : PLift (run 6815760 = 7110708) := ⟨by decide +kernel⟩

theorem c27 : ∑ j ∈ range 7077904, F (10 * j + 4) ≤ (((98921617767569446 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c26 rfl (by norm_num) k27.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k28 : PLift (run 7077904 = 6558392) := ⟨by decide +kernel⟩

theorem c28 : ∑ j ∈ range 7340048, F (10 * j + 4) ≤ (((98921617774127838 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c27 rfl (by norm_num) k28.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k29 : PLift (run 7340048 = 6098006) := ⟨by decide +kernel⟩

theorem c29 : ∑ j ∈ range 7602192, F (10 * j + 4) ≤ (((98921617780225844 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c28 rfl (by norm_num) k29.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k30 : PLift (run 7602192 = 5704746) := ⟨by decide +kernel⟩

theorem c30 : ∑ j ∈ range 7864336, F (10 * j + 4) ≤ (((98921617785930590 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c29 rfl (by norm_num) k30.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k31 : PLift (run 7864336 = 5357070) := ⟨by decide +kernel⟩

theorem c31 : ∑ j ∈ range 8126480, F (10 * j + 4) ≤ (((98921617791287660 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c30 rfl (by norm_num) k31.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k32 : PLift (run 8126480 = 5015973) := ⟨by decide +kernel⟩

theorem c32 : ∑ j ∈ range 8388624, F (10 * j + 4) ≤ (((98921617796303633 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c31 rfl (by norm_num) k32.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k33 : PLift (run 8388624 = 4714450) := ⟨by decide +kernel⟩

theorem c33 : ∑ j ∈ range 8650768, F (10 * j + 4) ≤ (((98921617801018083 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c32 rfl (by norm_num) k33.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k34 : PLift (run 8650768 = 4416938) := ⟨by decide +kernel⟩

theorem c34 : ∑ j ∈ range 8912912, F (10 * j + 4) ≤ (((98921617805435021 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c33 rfl (by norm_num) k34.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k35 : PLift (run 8912912 = 4198636) := ⟨by decide +kernel⟩

theorem c35 : ∑ j ∈ range 9175056, F (10 * j + 4) ≤ (((98921617809633657 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c34 rfl (by norm_num) k35.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k36 : PLift (run 9175056 = 3980602) := ⟨by decide +kernel⟩

theorem c36 : ∑ j ∈ range 9437200, F (10 * j + 4) ≤ (((98921617813614259 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c35 rfl (by norm_num) k36.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k37 : PLift (run 9437200 = 3768630) := ⟨by decide +kernel⟩

theorem c37 : ∑ j ∈ range 9699344, F (10 * j + 4) ≤ (((98921617817382889 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c36 rfl (by norm_num) k37.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k38 : PLift (run 9699344 = 3552098) := ⟨by decide +kernel⟩

theorem c38 : ∑ j ∈ range 9961488, F (10 * j + 4) ≤ (((98921617820934987 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c37 rfl (by norm_num) k38.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k39 : PLift (run 9961488 = 3363018) := ⟨by decide +kernel⟩

theorem c39 : ∑ j ∈ range 10223632, F (10 * j + 4) ≤ (((98921617824298005 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c38 rfl (by norm_num) k39.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k40 : PLift (run 10223632 = 3187018) := ⟨by decide +kernel⟩

theorem c40 : ∑ j ∈ range 10485776, F (10 * j + 4) ≤ (((98921617827485023 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c39 rfl (by norm_num) k40.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k41 : PLift (run 10485776 = 3045816) := ⟨by decide +kernel⟩

theorem c41 : ∑ j ∈ range 10747920, F (10 * j + 4) ≤ (((98921617830530839 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c40 rfl (by norm_num) k41.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k42 : PLift (run 10747920 = 2892208) := ⟨by decide +kernel⟩

theorem c42 : ∑ j ∈ range 11010064, F (10 * j + 4) ≤ (((98921617833423047 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c41 rfl (by norm_num) k42.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k43 : PLift (run 11010064 = 2772538) := ⟨by decide +kernel⟩

theorem c43 : ∑ j ∈ range 11272208, F (10 * j + 4) ≤ (((98921617836195585 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c42 rfl (by norm_num) k43.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k44 : PLift (run 11272208 = 2628558) := ⟨by decide +kernel⟩

theorem c44 : ∑ j ∈ range 11534352, F (10 * j + 4) ≤ (((98921617838824143 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c43 rfl (by norm_num) k44.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k45 : PLift (run 11534352 = 2531722) := ⟨by decide +kernel⟩

theorem c45 : ∑ j ∈ range 11796496, F (10 * j + 4) ≤ (((98921617841355865 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c44 rfl (by norm_num) k45.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k46 : PLift (run 11796496 = 2390850) := ⟨by decide +kernel⟩

theorem c46 : ∑ j ∈ range 12058640, F (10 * j + 4) ≤ (((98921617843746715 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c45 rfl (by norm_num) k46.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k47 : PLift (run 12058640 = 2318548) := ⟨by decide +kernel⟩

theorem c47 : ∑ j ∈ range 12320784, F (10 * j + 4) ≤ (((98921617846065263 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c46 rfl (by norm_num) k47.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k48 : PLift (run 12320784 = 2224824) := ⟨by decide +kernel⟩

theorem c48 : ∑ j ∈ range 12582928, F (10 * j + 4) ≤ (((98921617848290087 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c47 rfl (by norm_num) k48.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k49 : PLift (run 12582928 = 2124406) := ⟨by decide +kernel⟩

theorem c49 : ∑ j ∈ range 12845072, F (10 * j + 4) ≤ (((98921617850414493 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c48 rfl (by norm_num) k49.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k50 : PLift (run 12845072 = 2035136) := ⟨by decide +kernel⟩

theorem c50 : ∑ j ∈ range 13107216, F (10 * j + 4) ≤ (((98921617852449629 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c49 rfl (by norm_num) k50.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k51 : PLift (run 13107216 = 1965714) := ⟨by decide +kernel⟩

theorem c51 : ∑ j ∈ range 13369360, F (10 * j + 4) ≤ (((98921617854415343 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c50 rfl (by norm_num) k51.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k52 : PLift (run 13369360 = 1886492) := ⟨by decide +kernel⟩

theorem c52 : ∑ j ∈ range 13631504, F (10 * j + 4) ≤ (((98921617856301835 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c51 rfl (by norm_num) k52.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k53 : PLift (run 13631504 = 1814648) := ⟨by decide +kernel⟩

theorem c53 : ∑ j ∈ range 13893648, F (10 * j + 4) ≤ (((98921617858116483 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c52 rfl (by norm_num) k53.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k54 : PLift (run 13893648 = 1756674) := ⟨by decide +kernel⟩

theorem c54 : ∑ j ∈ range 14155792, F (10 * j + 4) ≤ (((98921617859873157 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c53 rfl (by norm_num) k54.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k55 : PLift (run 14155792 = 1694788) := ⟨by decide +kernel⟩

theorem c55 : ∑ j ∈ range 14417936, F (10 * j + 4) ≤ (((98921617861567945 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c54 rfl (by norm_num) k55.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k56 : PLift (run 14417936 = 1613296) := ⟨by decide +kernel⟩

theorem c56 : ∑ j ∈ range 14680080, F (10 * j + 4) ≤ (((98921617863181241 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c55 rfl (by norm_num) k56.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k57 : PLift (run 14680080 = 1572866) := ⟨by decide +kernel⟩

theorem c57 : ∑ j ∈ range 14942224, F (10 * j + 4) ≤ (((98921617864754107 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c56 rfl (by norm_num) k57.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k58 : PLift (run 14942224 = 1520772) := ⟨by decide +kernel⟩

theorem c58 : ∑ j ∈ range 15204368, F (10 * j + 4) ≤ (((98921617866274879 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c57 rfl (by norm_num) k58.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k59 : PLift (run 15204368 = 1471550) := ⟨by decide +kernel⟩

theorem c59 : ∑ j ∈ range 15466512, F (10 * j + 4) ≤ (((98921617867746429 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c58 rfl (by norm_num) k59.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k60 : PLift (run 15466512 = 1404568) := ⟨by decide +kernel⟩

theorem c60 : ∑ j ∈ range 15728656, F (10 * j + 4) ≤ (((98921617869150997 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c59 rfl (by norm_num) k60.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k61 : PLift (run 15728656 = 1374572) := ⟨by decide +kernel⟩

theorem c61 : ∑ j ∈ range 15990800, F (10 * j + 4) ≤ (((98921617870525569 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c60 rfl (by norm_num) k61.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k62 : PLift (run 15990800 = 1329656) := ⟨by decide +kernel⟩

theorem c62 : ∑ j ∈ range 16252944, F (10 * j + 4) ≤ (((98921617871855225 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c61 rfl (by norm_num) k62.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k63 : PLift (run 16252944 = 1291388) := ⟨by decide +kernel⟩

theorem c63 : ∑ j ∈ range 16515088, F (10 * j + 4) ≤ (((98921617873146613 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c62 rfl (by norm_num) k63.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k64 : PLift (run 16515088 = 1247710) := ⟨by decide +kernel⟩

theorem c64 : ∑ j ∈ range 16777232, F (10 * j + 4) ≤ (((98921617874394323 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c63 rfl (by norm_num) k64.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k65 : PLift (run 16777232 = 1202586) := ⟨by decide +kernel⟩

theorem c65 : ∑ j ∈ range 17039376, F (10 * j + 4) ≤ (((98921617875596909 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c64 rfl (by norm_num) k65.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k66 : PLift (run 17039376 = 1163532) := ⟨by decide +kernel⟩

theorem c66 : ∑ j ∈ range 17301520, F (10 * j + 4) ≤ (((98921617876760441 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c65 rfl (by norm_num) k66.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k67 : PLift (run 17301520 = 1135114) := ⟨by decide +kernel⟩

theorem c67 : ∑ j ∈ range 17563664, F (10 * j + 4) ≤ (((98921617877895555 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c66 rfl (by norm_num) k67.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k68 : PLift (run 17563664 = 1105232) := ⟨by decide +kernel⟩

theorem c68 : ∑ j ∈ range 17825808, F (10 * j + 4) ≤ (((98921617879000787 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c67 rfl (by norm_num) k68.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k69 : PLift (run 17825808 = 1079860) := ⟨by decide +kernel⟩

theorem c69 : ∑ j ∈ range 18087952, F (10 * j + 4) ≤ (((98921617880080647 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c68 rfl (by norm_num) k69.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k70 : PLift (run 18087952 = 1041802) := ⟨by decide +kernel⟩

theorem c70 : ∑ j ∈ range 18350096, F (10 * j + 4) ≤ (((98921617881122449 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c69 rfl (by norm_num) k70.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k71 : PLift (run 18350096 = 1015726) := ⟨by decide +kernel⟩

theorem c71 : ∑ j ∈ range 18612240, F (10 * j + 4) ≤ (((98921617882138175 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c70 rfl (by norm_num) k71.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k72 : PLift (run 18612240 = 981650) := ⟨by decide +kernel⟩

theorem c72 : ∑ j ∈ range 18874384, F (10 * j + 4) ≤ (((98921617883119825 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c71 rfl (by norm_num) k72.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k73 : PLift (run 18874384 = 959404) := ⟨by decide +kernel⟩

theorem c73 : ∑ j ∈ range 19136528, F (10 * j + 4) ≤ (((98921617884079229 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c72 rfl (by norm_num) k73.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k74 : PLift (run 19136528 = 933234) := ⟨by decide +kernel⟩

theorem c74 : ∑ j ∈ range 19398672, F (10 * j + 4) ≤ (((98921617885012463 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c73 rfl (by norm_num) k74.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k75 : PLift (run 19398672 = 916644) := ⟨by decide +kernel⟩

theorem c75 : ∑ j ∈ range 19660816, F (10 * j + 4) ≤ (((98921617885929107 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c74 rfl (by norm_num) k75.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k76 : PLift (run 19660816 = 890344) := ⟨by decide +kernel⟩

theorem c76 : ∑ j ∈ range 19922960, F (10 * j + 4) ≤ (((98921617886819451 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c75 rfl (by norm_num) k76.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k77 : PLift (run 19922960 = 857074) := ⟨by decide +kernel⟩

theorem c77 : ∑ j ∈ range 20185104, F (10 * j + 4) ≤ (((98921617887676525 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c76 rfl (by norm_num) k77.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k78 : PLift (run 20185104 = 847820) := ⟨by decide +kernel⟩

theorem c78 : ∑ j ∈ range 20447248, F (10 * j + 4) ≤ (((98921617888524345 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c77 rfl (by norm_num) k78.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k79 : PLift (run 20447248 = 820368) := ⟨by decide +kernel⟩

theorem c79 : ∑ j ∈ range 20709392, F (10 * j + 4) ≤ (((98921617889344713 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c78 rfl (by norm_num) k79.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k80 : PLift (run 20709392 = 811634) := ⟨by decide +kernel⟩

theorem c80 : ∑ j ∈ range 20971536, F (10 * j + 4) ≤ (((98921617890156347 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c79 rfl (by norm_num) k80.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k81 : PLift (run 20971536 = 783288) := ⟨by decide +kernel⟩

theorem c81 : ∑ j ∈ range 21233680, F (10 * j + 4) ≤ (((98921617890939635 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c80 rfl (by norm_num) k81.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k82 : PLift (run 21233680 = 759068) := ⟨by decide +kernel⟩

theorem c82 : ∑ j ∈ range 21495824, F (10 * j + 4) ≤ (((98921617891698703 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c81 rfl (by norm_num) k82.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k83 : PLift (run 21495824 = 751608) := ⟨by decide +kernel⟩

theorem c83 : ∑ j ∈ range 21757968, F (10 * j + 4) ≤ (((98921617892450311 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c82 rfl (by norm_num) k83.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k84 : PLift (run 21757968 = 730258) := ⟨by decide +kernel⟩

theorem c84 : ∑ j ∈ range 22020112, F (10 * j + 4) ≤ (((98921617893180569 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c83 rfl (by norm_num) k84.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k85 : PLift (run 22020112 = 705684) := ⟨by decide +kernel⟩

theorem c85 : ∑ j ∈ range 22282256, F (10 * j + 4) ≤ (((98921617893886253 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c84 rfl (by norm_num) k85.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k86 : PLift (run 22282256 = 689644) := ⟨by decide +kernel⟩

theorem c86 : ∑ j ∈ range 22544400, F (10 * j + 4) ≤ (((98921617894575897 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c85 rfl (by norm_num) k86.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k87 : PLift (run 22544400 = 677600) := ⟨by decide +kernel⟩

theorem c87 : ∑ j ∈ range 22806544, F (10 * j + 4) ≤ (((98921617895253497 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c86 rfl (by norm_num) k87.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k88 : PLift (run 22806544 = 665434) := ⟨by decide +kernel⟩

theorem c88 : ∑ j ∈ range 23068688, F (10 * j + 4) ≤ (((98921617895918931 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c87 rfl (by norm_num) k88.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k89 : PLift (run 23068688 = 654588) := ⟨by decide +kernel⟩

theorem c89 : ∑ j ∈ range 23330832, F (10 * j + 4) ≤ (((98921617896573519 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c88 rfl (by norm_num) k89.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k90 : PLift (run 23330832 = 652146) := ⟨by decide +kernel⟩

theorem c90 : ∑ j ∈ range 23592976, F (10 * j + 4) ≤ (((98921617897225665 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c89 rfl (by norm_num) k90.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k91 : PLift (run 23592976 = 615312) := ⟨by decide +kernel⟩

theorem c91 : ∑ j ∈ range 23855120, F (10 * j + 4) ≤ (((98921617897840977 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c90 rfl (by norm_num) k91.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k92 : PLift (run 23855120 = 614772) := ⟨by decide +kernel⟩

theorem c92 : ∑ j ∈ range 24117264, F (10 * j + 4) ≤ (((98921617898455749 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c91 rfl (by norm_num) k92.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k93 : PLift (run 24117264 = 591986) := ⟨by decide +kernel⟩

theorem c93 : ∑ j ∈ range 24379408, F (10 * j + 4) ≤ (((98921617899047735 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c92 rfl (by norm_num) k93.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k94 : PLift (run 24379408 = 582012) := ⟨by decide +kernel⟩

theorem c94 : ∑ j ∈ range 24641552, F (10 * j + 4) ≤ (((98921617899629747 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c93 rfl (by norm_num) k94.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k95 : PLift (run 24641552 = 584800) := ⟨by decide +kernel⟩

theorem c95 : ∑ j ∈ range 24903696, F (10 * j + 4) ≤ (((98921617900214547 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c94 rfl (by norm_num) k95.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k96 : PLift (run 24903696 = 554512) := ⟨by decide +kernel⟩

theorem c96 : ∑ j ∈ range 25165840, F (10 * j + 4) ≤ (((98921617900769059 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c95 rfl (by norm_num) k96.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k97 : PLift (run 25165840 = 545920) := ⟨by decide +kernel⟩

theorem c97 : ∑ j ∈ range 25427984, F (10 * j + 4) ≤ (((98921617901314979 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c96 rfl (by norm_num) k97.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k98 : PLift (run 25427984 = 550240) := ⟨by decide +kernel⟩

theorem c98 : ∑ j ∈ range 25690128, F (10 * j + 4) ≤ (((98921617901865219 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c97 rfl (by norm_num) k98.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k99 : PLift (run 25690128 = 529704) := ⟨by decide +kernel⟩

theorem c99 : ∑ j ∈ range 25952272, F (10 * j + 4) ≤ (((98921617902394923 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c98 rfl (by norm_num) k99.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k100 : PLift (run 25952272 = 510420) := ⟨by decide +kernel⟩

theorem c100 : ∑ j ∈ range 26214416, F (10 * j + 4) ≤ (((98921617902905343 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c99 rfl (by norm_num) k100.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k101 : PLift (run 26214416 = 510540) := ⟨by decide +kernel⟩

theorem c101 : ∑ j ∈ range 26476560, F (10 * j + 4) ≤ (((98921617903415883 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c100 rfl (by norm_num) k101.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k102 : PLift (run 26476560 = 504860) := ⟨by decide +kernel⟩

theorem c102 : ∑ j ∈ range 26738704, F (10 * j + 4) ≤ (((98921617903920743 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c101 rfl (by norm_num) k102.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k103 : PLift (run 26738704 = 481096) := ⟨by decide +kernel⟩

theorem c103 : ∑ j ∈ range 27000848, F (10 * j + 4) ≤ (((98921617904401839 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c102 rfl (by norm_num) k103.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k104 : PLift (run 27000848 = 476476) := ⟨by decide +kernel⟩

theorem c104 : ∑ j ∈ range 27262992, F (10 * j + 4) ≤ (((98921617904878315 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c103 rfl (by norm_num) k104.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k105 : PLift (run 27262992 = 479976) := ⟨by decide +kernel⟩

theorem c105 : ∑ j ∈ range 27525136, F (10 * j + 4) ≤ (((98921617905358291 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c104 rfl (by norm_num) k105.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k106 : PLift (run 27525136 = 470918) := ⟨by decide +kernel⟩

theorem c106 : ∑ j ∈ range 27787280, F (10 * j + 4) ≤ (((98921617905829209 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c105 rfl (by norm_num) k106.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k107 : PLift (run 27787280 = 444444) := ⟨by decide +kernel⟩

theorem c107 : ∑ j ∈ range 28049424, F (10 * j + 4) ≤ (((98921617906273653 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c106 rfl (by norm_num) k107.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k108 : PLift (run 28049424 = 439400) := ⟨by decide +kernel⟩

theorem c108 : ∑ j ∈ range 28311568, F (10 * j + 4) ≤ (((98921617906713053 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c107 rfl (by norm_num) k108.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k109 : PLift (run 28311568 = 443248) := ⟨by decide +kernel⟩

theorem c109 : ∑ j ∈ range 28573712, F (10 * j + 4) ≤ (((98921617907156301 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c108 rfl (by norm_num) k109.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k110 : PLift (run 28573712 = 444236) := ⟨by decide +kernel⟩

theorem c110 : ∑ j ∈ range 28835856, F (10 * j + 4) ≤ (((98921617907600537 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c109 rfl (by norm_num) k110.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k111 : PLift (run 28835856 = 416044) := ⟨by decide +kernel⟩

theorem c111 : ∑ j ∈ range 29098000, F (10 * j + 4) ≤ (((98921617908016581 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c110 rfl (by norm_num) k111.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k112 : PLift (run 29098000 = 408408) := ⟨by decide +kernel⟩

theorem c112 : ∑ j ∈ range 29360144, F (10 * j + 4) ≤ (((98921617908424989 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c111 rfl (by norm_num) k112.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k113 : PLift (run 29360144 = 409056) := ⟨by decide +kernel⟩

theorem c113 : ∑ j ∈ range 29622288, F (10 * j + 4) ≤ (((98921617908834045 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c112 rfl (by norm_num) k113.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k114 : PLift (run 29622288 = 406824) := ⟨by decide +kernel⟩

theorem c114 : ∑ j ∈ range 29884432, F (10 * j + 4) ≤ (((98921617909240869 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c113 rfl (by norm_num) k114.down rfl rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def k115 : PLift (run 29884432 = 408792) := ⟨by decide +kernel⟩

theorem c115 : ∑ j ∈ range 30146576, F (10 * j + 4) ≤ (((98921617909649661 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) :=
  step c114 rfl (by norm_num) k115.down rfl rfl

/-! ## The reduction to `m = 10 j + 4` and the final bound -/

theorem red (K : ℕ) (hK : 1 ≤ K) :
    ∑ m ∈ range (10 * K), F m ≤ F 2 + ∑ j ∈ range K, F (10 * j + 4) := by
  have hpt : ∀ m, F m ≤ (if m = 2 then F 2 else 0) + (if m % 10 = 4 then F m else 0) := by
    intro m
    by_cases hP : (m ^ 2 + 1).Prime ∧ ((m + 2) ^ 2 + 1).Prime
    · by_cases h2 : m = 2
      · subst h2; simp
      · have hm : 2 < m := by
          rcases Nat.lt_or_ge m 3 with h | h
          · interval_cases m
            · norm_num at hP
            · norm_num at hP
            · exact absurd rfl h2
          · omega
        have h4 := OMA.R_oeis_a316189_R1.A316189Support.necessary hm hP.1 hP.2
        simp [h2, h4]
    · have h0 : F m = 0 := by unfold F; rw [if_neg hP]
      rw [h0]
      have := F_nonneg 2
      split_ifs <;> linarith
  calc ∑ m ∈ range (10 * K), F m
      ≤ ∑ m ∈ range (10 * K), ((if m = 2 then F 2 else 0) + (if m % 10 = 4 then F m else 0)) :=
        Finset.sum_le_sum (fun m _ => hpt m)
    _ = F 2 + ∑ m ∈ (range (10 * K)).filter (fun m => m % 10 = 4), F m := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by omega)),
          Finset.sum_filter]
    _ = F 2 + ∑ j ∈ range K, F (10 * j + 4) := by
        congr 1
        have hset : (range (10 * K)).filter (fun m => m % 10 = 4) =
            (range K).map ⟨fun j => 10 * j + 4, fun a b h => by simp only at h; omega⟩ := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨m / 10, by omega, by show 10 * (m / 10) + 4 = m; omega⟩
          · rintro ⟨j, hj, rfl⟩
            show 10 * j + 4 < 10 * K ∧ (10 * j + 4) % 10 = 4
            omega
        rw [hset, Finset.sum_map]
        rfl

theorem F_two : F 2 = 22 / 85 := by
  unfold F
  rw [if_pos (by norm_num)]
  norm_num

theorem final : OMA.R_oeis_a316189_R1.H2 := by
  unfold OMA.R_oeis_a316189_R1.H2
  rw [Finset.sum_filter]
  show ∑ m ∈ range 300000000, F m ≤ _
  have h1 := red 30000000 (by norm_num)
  rw [show 10 * 30000000 = 300000000 by norm_num, F_two] at h1
  have h2 : ∑ j ∈ range 30000000, F (10 * j + 4) ≤ ∑ j ∈ range 30146576, F (10 * j + 4) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by norm_num)) (fun _ _ _ => F_nonneg _)
  have h3 := c115
  have h4 : (22 : ℚ) / 85 + (((98921617909649661 : ℕ) : ℚ)) / ((1000000000000000000 : ℕ) : ℚ) ≤ 35774514733 / 100000000000 := by norm_num
  linarith

end OMA.A316189H2

theorem OMA.solution : OMA.R_oeis_a316189_R1.H2 := OMA.A316189H2.final
