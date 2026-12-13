import OMAReductions.R_oeis_a074766_R1

-- Step oeis-a074766.R1.H1: hypothesis H1 of reduction oeis-a074766.R1
-- Credit: @mkahugu
-- H1 := ∀ n : ℕ, 1 ≤ n → n < 19509 → (prime (2 * n) : ℤ) - 2 * prime n < 2 * n

/-! The segmented prime sieve `ColtonSieve` (masks, `primeMask_bit`) is taken from
proofs/OeisA111291.colton_conjecture.R1.H1.lean by @Genbox (also reused in
proofs/OeisA40.conjecture.R1.H1.lean), with the divisor table cut to `p < 702`.
PLift blocks elaborate sequentially, so the kernel checks stay within the memory budget.

Proof: a joint walk over the integers carries exact prime counts `c x` and `c y`. At each prime
`x = p_n` the second pointer moves until `c y ≥ 2n`, and `y ≤ 2x + 2n` is checked, so
`p_(2n) < 2 p_n + 2n`. -/

/-! A kernel-reducible segmented bitset sieve for exact prime counting. -/

namespace ColtonSieve

open Finset

/-- The first entries of a periodic mask have no gaps in units of its stride. -/
def pulses (step len : Nat) : Nat :=
  ((2 ^ step) ^ len - 1) / (2 ^ step - 1)

lemma pulses_succ {step : Nat} (hs : 0 < step) (len : Nat) :
    pulses step (len+1) = (pulses step len <<< step) ||| 1 := by
  have hbase : 2 ≤ (2 : Nat)^step := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 1 ≤ step by omega)
  unfold pulses
  rw [← Nat.geomSum_eq hbase, ← Nat.geomSum_eq hbase, geom_sum_succ]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (show 1 < (2 : Nat)^step by omega)]
  rw [Nat.shiftLeft_eq, Nat.mul_comm]

theorem pulses_bit {step : Nat} (hs : 0 < step) (len i : Nat) :
    (pulses step len).testBit i = true ↔ ∃ j < len, i = step * j := by
  induction len generalizing i with
  | zero => simp [pulses]
  | succ len ih =>
    rw [pulses_succ hs, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih, Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro (⟨hi, j, hj, h⟩ | rfl)
      · refine ⟨j+1, by omega, ?_⟩
        rw [Nat.mul_succ]
        omega
      · exact ⟨0, by omega, by simp⟩
    · rintro ⟨j, hj, h⟩
      cases j with
      | zero => exact Or.inr (by simpa using h)
      | succ j =>
        rw [Nat.mul_succ] at h
        exact Or.inl ⟨by omega, j, by omega, by omega⟩

/-- Offset from the segment start to the first multiple of p. -/
def phase (lo p : Nat) : Nat := p * ((lo+p-1)/p) - lo

lemma phase_bounds {p : Nat} (hp : 0 < p) (lo : Nat) :
    phase lo p < p ∧ p ∣ lo + phase lo p := by
  have hmod := Nat.mod_lt (lo+p-1) hp
  have hdiv := Nat.mod_add_div (lo+p-1) p
  unfold phase
  constructor
  · omega
  · refine ⟨(lo+p-1)/p, ?_⟩
    omega

lemma divides_phase {p : Nat} (hp : 0 < p) (lo i : Nat) :
    p ∣ lo+i ↔ ∃ j, i = phase lo p + p*j := by
  have ⟨hbound, q, hq⟩ := phase_bounds hp lo
  constructor
  · rintro ⟨r, hr⟩
    have hqr : q ≤ r := by
      by_contra! h
      have hm := Nat.mul_le_mul_left p (show r+1 ≤ q by omega)
      rw [Nat.mul_succ] at hm
      omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hqr
    rw [Nat.mul_add] at hr
    exact ⟨j, by omega⟩
  · rintro ⟨j, rfl⟩
    refine ⟨q+j, ?_⟩
    rw [Nat.mul_add]
    omega

/-- Bit zero describes lo. Wider bit positions reserve unused bits for digit sums. -/
def progressionMask (width lo len p : Nat) : Nat :=
  pulses (width*p) (len/p+1) <<< (width * phase lo p)

lemma progression_bit {width p : Nat} (hw : 0 < width) (hp : 0 < p)
    (lo len i : Nat) (hi : i < len) :
    (progressionMask width lo len p).testBit (width*i) = true ↔ p ∣ lo+i := by
  rw [progressionMask, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    pulses_bit (Nat.mul_pos hw hp), divides_phase hp]
  constructor
  · rintro ⟨hle, j, _, he⟩
    have hle' : phase lo p ≤ i := Nat.le_of_mul_le_mul_left hle hw
    have he' : width * (i-phase lo p) = width * (p*j) := by
      simpa only [Nat.mul_sub, Nat.mul_assoc] using he
    exact ⟨j, by have := Nat.eq_of_mul_eq_mul_left hw he'; omega⟩
  · rintro ⟨j, rfl⟩
    have hj : j < len/p+1 := by
      have h : p*j ≤ len := by omega
      exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hp).mpr (by simpa [Nat.mul_comm] using h))
    refine ⟨Nat.mul_le_mul_left _ (Nat.le_add_right _ _), j, hj, ?_⟩
    simp [Nat.mul_add, Nat.mul_assoc]

private lemma pulses_lt (step len : Nat) : pulses step len < 2^(step*len) := by
  unfold pulses
  rw [Nat.pow_mul]
  have hp : 0 < (2^step : Nat)^len := by positivity
  exact (Nat.div_le_self _ _).trans_lt (by omega)

private def encoded (width len : Nat) (f : Nat → Bool) : Nat :=
  ∑ i ∈ range len, if f i then 2^(width*i) else 0

private lemma encoded_bound {width len : Nat} (hw : 0 < width) (f : Nat → Bool) :
    encoded width len f < 2^(width*len) := by
  have h2 : 2 ≤ (2 : Nat)^width := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 1 ≤ width by omega)
  refine lt_of_le_of_lt ?_ (pulses_lt width len)
  unfold pulses encoded
  rw [← Nat.geomSum_eq h2]
  refine sum_le_sum fun i hi => ?_
  rw [← Nat.pow_mul]
  split <;> simp

private lemma encoded_bit {width : Nat} (hw : 0 < width) (len i : Nat) (f : Nat → Bool) :
    (encoded width len f).testBit i = true ↔ ∃ j < len, i = width*j ∧ f j = true := by
  induction len generalizing i with
  | zero => simp [encoded]
  | succ len ih =>
    have hsplit : encoded width (len+1) f =
        (((f len).toNat <<< (width*len)) ||| encoded width len f) := by
      rw [← Nat.shiftLeft_add_eq_or_of_lt (encoded_bound hw f)]
      unfold encoded
      rw [sum_range_succ, Nat.add_comm]
      cases h : f len <;> simp [Nat.shiftLeft_eq]
    rw [hsplit, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (⟨hi,hbit⟩ | ⟨j,hj,he,hf⟩)
      · have h : f len = true := by
          cases h : f len <;> simp [h] at hbit ⊢
        have he : i = width*len := by
          rw [h] at hbit
          change (1 : Nat).testBit (i-width*len) = true at hbit
          have hz := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hbit
          omega
        exact ⟨len, by omega, he, h⟩
      · exact ⟨j, by omega, he, hf⟩
    · rintro ⟨j,hj,he,hf⟩
      by_cases h : j = len
      · subst j
        rw [he, hf]
        simp
      · exact Or.inr ⟨j, by omega, he, hf⟩

private lemma encoded_mod {width len : Nat} (hw : 2 ≤ width)
    (hlen : len < 2^width-1) (f : Nat → Bool) :
    encoded width len f % (2^width-1) = ∑ i ∈ range len, (f i).toNat := by
  let b : Nat := 2^width
  have hb : 4 ≤ b := by
    simpa [b] using Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hw
  have hm : b ≡ 1 [MOD b-1] := by
    have he : b-1+1 = b := by omega
    calc
      b = b-1+1 := he.symm
      _ ≡ 0+1 [MOD b-1] := (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (b-1))).add_right 1
  have hrel : encoded width len f ≡ (∑ i ∈ range len, (f i).toNat) [MOD b-1] := by
    induction len with
    | zero => simp [encoded, Nat.ModEq]
    | succ len ih =>
      have hi : encoded width len f ≡ (∑ i ∈ range len, (f i).toNat) [MOD b-1] :=
        ih (by omega)
      unfold encoded at *
      rw [sum_range_succ, sum_range_succ]
      apply hi.add
      cases hf : f len
      · simp [Nat.ModEq]
      · simp only [if_true, Bool.toNat_true]
        rw [Nat.pow_mul]
        have hp := hm.pow len
        simpa [b] using hp
  have hs : (∑ i ∈ range len, (f i).toNat) ≤ len := by
    calc
      _ ≤ ∑ i ∈ range len, (1:Nat) := sum_le_sum <| fun i hi => by cases f i <;> decide
      _ = len := by simp
  unfold Nat.ModEq at hrel
  exact hrel.trans (Nat.mod_eq_of_lt (hs.trans_lt hlen))

private def eligibleDivisors : List Nat :=
  (List.range 702).filter (fun p => decide (2 ≤ p ∧ (p ≤ 64 ∨ Nat.Coprime p (Nat.factorial 64))))

private def smallDivisors : List Nat := [
  2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
  20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37,
  38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55,
  56, 57, 58, 59, 60, 61, 62, 63, 64, 67, 71, 73, 79, 83, 89, 97, 101, 103,
  107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
  199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
  311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419,
  421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523,
  541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643,
  647, 653, 659, 661, 673, 677, 683, 691, 701]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem smallDivisors_eq : smallDivisors = eligibleDivisors := by decide +kernel

private lemma mem_smallDivisors {p : Nat} :
    p ∈ smallDivisors ↔ p < 702 ∧ 2 ≤ p ∧ (p ≤ 64 ∨ Nat.Coprime p (Nat.factorial 64)) := by
  rw [smallDivisors_eq, eligibleDivisors, List.mem_filter, List.mem_range, decide_eq_true_eq]

private lemma prime_mem_smallDivisors {p : Nat} (hp : p.Prime) (hb : p < 702) :
    p ∈ smallDivisors := by
  refine mem_smallDivisors.mpr ⟨hb,hp.two_le,?_⟩
  by_cases h : p ≤ 64
  · exact Or.inl h
  · exact Or.inr (hp.coprime_factorial_of_lt (by omega))

private def properMask (width lo len p : Nat) : Nat :=
  progressionMask width lo len p ^^^
    (if lo ≤ p ∧ p < lo+len then (1 : Nat) <<< (width*(p-lo)) else 0)

private lemma properMask_bit {width lo len p i : Nat} (hw : 0 < width) (hp : 0 < p)
    (hi : i < len) :
    (properMask width lo len p).testBit (width*i) = true ↔ p ∣ lo+i ∧ p ≠ lo+i := by
  have singleton :
      (if lo ≤ p ∧ p < lo+len then (1 : Nat) <<< (width*(p-lo)) else 0).testBit
        (width*i) = true ↔ p = lo+i := by
    split
    · next h =>
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · rintro ⟨hle,hzero⟩
        have he : width*i = width*(p-lo) := by omega
        have hi := Nat.eq_of_mul_eq_mul_left hw he
        omega
      · intro he
        have hi : p-lo = i := by omega
        simp [hi]
    · next h =>
      simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff]
      omega
  unfold properMask
  rw [Nat.testBit_xor]
  by_cases h : p = lo+i
  · have hm := (progression_bit hw hp lo len i hi).mpr (h ▸ (dvd_rfl : p ∣ p))
    rw [hm, singleton.mpr h]
    simp [h]
  · have hs : (if lo ≤ p ∧ p < lo+len then (1 : Nat) <<< (width*(p-lo)) else 0).testBit
          (width*i) = false := Bool.eq_false_iff.mpr (h ∘ singleton.mp)
    rw [hs, Bool.xor_false, progression_bit hw hp lo len i hi]
    simp [h]

private def rejectMask (width lo len : Nat) : List Nat → Nat
  | [] => 0
  | p :: ps => (properMask width lo len p) ||| rejectMask width lo len ps

private lemma rejectMask_bit {width lo len i : Nat} (hw : 0 < width) (hi : i < len)
    (ps : List Nat) (hps : ∀ p ∈ ps, 0 < p) :
    (rejectMask width lo len ps).testBit (width*i) = true ↔ ∃ p ∈ ps, p ∣ lo+i ∧ p ≠ lo+i := by
  induction ps with
  | nil => simp [rejectMask]
  | cons p ps ih =>
    rw [rejectMask, Nat.testBit_or, Bool.or_eq_true, properMask_bit hw (hps p (by simp)) hi,
      ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))]
    simp only [List.mem_cons]
    constructor
    · rintro (hp | ⟨q,hq,hd⟩)
      · exact ⟨p, Or.inl rfl, hp⟩
      · exact ⟨q, Or.inr hq, hd⟩
    · rintro ⟨q,rfl | hq, hd⟩
      · exact Or.inl hd
      · exact Or.inr ⟨q,hq,hd⟩

private def intervalDivisors (limit : Nat) : List Nat :=
  smallDivisors.filter (fun p => decide (p^2 < limit))

private lemma mem_intervalDivisors {limit p : Nat} :
    p ∈ intervalDivisors limit ↔ p ∈ smallDivisors ∧ p^2 < limit := by
  rw [intervalDivisors, List.mem_filter, decide_eq_true_eq]

private lemma no_small_factor {n limit : Nat} (hlo : 2 ≤ n) (hn : n < limit) (hhi : limit ≤ 492804) :
    (¬ ∃ p ∈ intervalDivisors limit, p ∣ n ∧ p ≠ n) ↔ n.Prime := by
  constructor
  · intro h
    by_contra hnot
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnot
    have hmin : n.minFac < 702 := by
      by_contra! h
      have := Nat.pow_le_pow_left h 2
      norm_num at this
      omega
    exact h ⟨n.minFac, mem_intervalDivisors.mpr ⟨prime_mem_smallDivisors hp hmin, hs.trans_lt hn⟩, n.minFac_dvd,
      ne_of_lt ((Nat.not_prime_iff_minFac_lt hlo).mp hnot)⟩
  · intro h hn
    obtain ⟨p, hp, hd, hne⟩ := hn
    obtain ⟨hbound,hp,_⟩ := mem_smallDivisors.mp (mem_intervalDivisors.mp hp).1
    exact hne ((Nat.dvd_prime_two_le h hp).mp hd)

private def liveMask (width lo len : Nat) : Nat :=
  let box := pulses width len
  box ^^^ (box &&& rejectMask width lo len (intervalDivisors (lo+len)))

private lemma liveMask_eq {width lo len : Nat} (hw : 0 < width)
    (hlo : 2 ≤ lo) (hhi : lo+len ≤ 492804) :
    liveMask width lo len = encoded width len (fun i => decide ((lo+i).Prime)) := by
  apply Nat.eq_of_testBit_eq
  intro j
  have he :
      (liveMask width lo len).testBit j = true ↔
        ∃ i < len, j = width*i ∧ (lo+i).Prime := by
    unfold liveMask
    rw [Nat.testBit_xor, Nat.testBit_and]
    cases h : (pulses width len).testBit j
    · simp only [Bool.false_and, Bool.false_xor, Bool.false_eq_true, false_iff]
      rintro ⟨i, hi, hj, _⟩
      have htrue := (pulses_bit hw len j).mpr ⟨i,hi,hj⟩
      rw [h] at htrue
      cases htrue
    · simp only [Bool.true_and, Bool.true_xor]
      obtain ⟨i,hi,rfl⟩ := (pulses_bit hw len j).mp h
      have hit := rejectMask_bit (lo := lo) hw hi (intervalDivisors (lo+len))
          (fun p hp => Nat.lt_of_lt_of_le (by decide : 0 < 2) (mem_smallDivisors.mp (mem_intervalDivisors.mp hp).1).2.1)
      have hbool :
          (!(rejectMask width lo len (intervalDivisors (lo+len))).testBit (width*i)) = true ↔
          (rejectMask width lo len (intervalDivisors (lo+len))).testBit (width*i) = false := by
        cases (rejectMask width lo len (intervalDivisors (lo+len))).testBit (width*i) <;> decide
      have hnn : (rejectMask width lo len (intervalDivisors (lo+len))).testBit (width*i) = false
          ↔ ¬ ∃ p ∈ intervalDivisors (lo+len), p ∣ lo+i ∧ p ≠ lo+i := by
        rw [← Bool.not_eq_true, hit]
      rw [hbool, hnn, no_small_factor (by omega) (by omega) hhi]
      constructor
      · intro hp
        exact ⟨i,hi,rfl,hp⟩
      · rintro ⟨k,hk,hik,hp⟩
        have heq := Nat.eq_of_mul_eq_mul_left hw hik
        simpa only [heq] using hp
  apply Bool.eq_iff_iff.mpr
  rw [he, encoded_bit hw]
  simp only [decide_eq_true_eq]

/-- Unwidened packed prime flags for a segment starting at two or later. -/
def primeMask (lo len : Nat) : Nat := liveMask 1 lo len

theorem primeMask_bit {lo len i : Nat} (hlo : 2 ≤ lo) (hhi : lo+len ≤ 492804)
    (hi : i < len) : (primeMask lo len).testBit i = true ↔ (lo+i).Prime := by
  unfold primeMask
  rw [liveMask_eq (by decide) hlo hhi, encoded_bit (by decide : 0 < 1)]
  simp only [one_mul, decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,rfl,hp⟩
    exact hp
  · intro h
    exact ⟨i,hi,rfl,h⟩

end ColtonSieve

namespace OMA.A074766H1

/-- The inequality for the prime `p`, of index `Nat.count Nat.Prime p`, in count form. -/
def Good (p : ℕ) : Prop := 2 * Nat.count Nat.Prime p + 2 ≤ Nat.count Nat.Prime (2 * p + 2 * Nat.count Nat.Prime p + 2)

/-- Walk invariant: exact counts at both pointers, and every prime below `x` is good. -/
def Inv (x cx y cy : ℕ) : Prop := cx = Nat.count Nat.Prime x ∧ cy = Nat.count Nat.Prime y ∧ ∀ p < x, p.Prime → Good p

/-- Joint walk. The `x` pointer visits every integer; at each prime `x` the `y` pointer is
advanced until `c y ≥ 2 c x + 2`, where `c = Nat.count Nat.Prime`, and `y ≤ 2x + 2 c x + 2` is checked. -/
def go (mx my x0 y0 ylim x1 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ × ℕ)
  | 0, _, _, _, _ => none
  | fuel + 1, x, cx, y, cy =>
    if x = x1 then some (x, cx, y, cy)
    else if mx.testBit (x - x0) then
      if cy < 2 * cx + 2 then
        if y < ylim then go mx my x0 y0 ylim x1 fuel x cx (y + 1) (cy + (my.testBit (y - y0)).toNat)
        else none
      else if y ≤ 2 * x + 2 * cx + 2 then go mx my x0 y0 ylim x1 fuel (x + 1) (cx + 1) y cy
      else none
    else go mx my x0 y0 ylim x1 fuel (x + 1) cx y cy

theorem go_sound {mx my x0 y0 ylim x1 : ℕ}
    (hbx : ∀ x, x0 ≤ x → x < x1 → (mx.testBit (x - x0) = true ↔ x.Prime))
    (hby : ∀ y, y0 ≤ y → y < ylim → (my.testBit (y - y0) = true ↔ y.Prime)) :
    ∀ fuel x cx y cy, x0 ≤ x → x ≤ x1 → y0 ≤ y → Inv x cx y cy → ∀ r,
      go mx my x0 y0 ylim x1 fuel x cx y cy = some r → Inv r.1 r.2.1 r.2.2.1 r.2.2.2 := by
  intro fuel
  induction fuel with
  | zero => intro x cx y cy _ _ _ _ r h; simp [go] at h
  | succ fuel ih =>
    intro x cx y cy hx hxl hy hI r h
    obtain ⟨hcx, hcy, hall⟩ := hI
    simp only [go] at h
    by_cases hx1 : x = x1
    · rw [if_pos hx1] at h
      cases h
      exact ⟨hcx, hcy, hall⟩
    rw [if_neg hx1] at h
    have hlt1 : x < x1 := by omega
    by_cases hb : mx.testBit (x - x0) = true
    · rw [if_pos hb] at h
      have hpx : x.Prime := (hbx x hx hlt1).mp hb
      by_cases hlt : cy < 2 * cx + 2
      · rw [if_pos hlt] at h
        by_cases hyl : y < ylim
        · rw [if_pos hyl] at h
          refine ih x cx (y + 1) _ hx hxl (by omega) ⟨hcx, ?_, hall⟩ r h
          rw [Nat.count_succ, ← hcy]
          by_cases hpy : y.Prime
          · rw [if_pos hpy, (hby y hy hyl).mpr hpy]; rfl
          · rw [if_neg hpy]
            have : my.testBit (y - y0) = false := by
              cases h2 : my.testBit (y - y0)
              · rfl
              · exact absurd ((hby y hy hyl).mp h2) hpy
            rw [this]; rfl
        · rw [if_neg hyl] at h; cases h
      · rw [if_neg hlt] at h
        by_cases hyt : y ≤ 2 * x + 2 * cx + 2
        · rw [if_pos hyt] at h
          refine ih (x + 1) (cx + 1) y cy (by omega) (by omega) hy ⟨?_, hcy, ?_⟩ r h
          · rw [Nat.count_succ, if_pos hpx, ← hcx]
          · intro p hp hpp
            rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hp | rfl
            · exact hall p hp hpp
            · unfold Good
              rw [← hcx]
              have := Nat.count_monotone Nat.Prime hyt
              omega
        · rw [if_neg hyt] at h; cases h
    · rw [if_neg hb] at h
      have hpx : ¬ x.Prime := fun hp => hb ((hbx x hx hlt1).mpr hp)
      refine ih (x + 1) cx y cy (by omega) (by omega) hy ⟨?_, hcy, ?_⟩ r h
      · rw [Nat.count_succ, if_neg hpx, ← hcx]; rfl
      · intro p hp hpp
        rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hp | rfl
        · exact hall p hp hpp
        · exact absurd hpp hpx

/-- One certified block of the walk, with its side conditions. -/
def chunkOK (x0 cx0 y0 cy0 x1 cx1 y1 cy1 : ℕ) : Bool :=
  decide (2 ≤ x0 ∧ 2 ≤ y0 ∧ x0 ≤ x1 ∧ y0 ≤ y1 ∧ x1 ≤ 492804 ∧ y1 ≤ 492804) &&
  decide (go (ColtonSieve.primeMask x0 (x1 - x0)) (ColtonSieve.primeMask y0 (y1 - y0)) x0 y0 y1 x1
    (x1 - x0 + (y1 - y0) + 1) x0 cx0 y0 cy0 = some (x1, cx1, y1, cy1))

theorem chunk_sound {x0 cx0 y0 cy0 x1 cx1 y1 cy1 : ℕ} (h : chunkOK x0 cx0 y0 cy0 x1 cx1 y1 cy1 = true)
    (hI : Inv x0 cx0 y0 cy0) : Inv x1 cx1 y1 cy1 := by
  simp only [chunkOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, hg⟩ := h
  have := go_sound (mx := ColtonSieve.primeMask x0 (x1 - x0)) (my := ColtonSieve.primeMask y0 (y1 - y0))
    (x0 := x0) (y0 := y0) (ylim := y1) (x1 := x1)
    (fun x hx hx' => by
      have := ColtonSieve.primeMask_bit (lo := x0) (len := x1 - x0) (i := x - x0) h1 (by omega) (by omega)
      rwa [show x0 + (x - x0) = x by omega] at this)
    (fun y hy hy' => by
      have := ColtonSieve.primeMask_bit (lo := y0) (len := y1 - y0) (i := y - y0) h2 (by omega) (by omega)
      rwa [show y0 + (y - y0) = y by omega] at this)
    _ x0 cx0 y0 cy0 le_rfl h3 le_rfl hI _ hg
  exact this

theorem inv_base : Inv 2 0 2 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Nat.count_succ, Nat.not_prime_zero, Nat.not_prime_one]
  · simp [Nat.count_succ, Nat.not_prime_zero, Nat.not_prime_one]
  · intro p hp hpp
    have := hpp.two_le
    omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ck0 : PLift (chunkOK 2 0 2 0 7823 988 17160 1976 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ck1 : PLift (chunkOK 7823 988 17160 1976 15709 1831 34274 3662 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ck2 : PLift (chunkOK 15709 1831 34274 3662 23623 2627 51350 5254 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ck3 : PLift (chunkOK 23623 2627 51350 5254 31601 3399 68330 6798 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ck4 : PLift (chunkOK 31601 3399 68330 6798 39509 4156 85382 8312 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ck5 : PLift (chunkOK 39509 4156 85382 8312 47543 4901 102338 9802 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ck6 : PLift (chunkOK 47543 4901 102338 9802 55399 5625 119430 11250 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ck7 : PLift (chunkOK 55399 5625 119430 11250 63397 6353 136422 12706 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ck8 : PLift (chunkOK 63397 6353 136422 12706 71399 7070 153408 14140 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ck9 : PLift (chunkOK 71399 7070 153408 14140 79309 7771 170498 15542 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ck10 : PLift (chunkOK 79309 7771 170498 15542 87337 8480 187442 16960 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ck11 : PLift (chunkOK 87337 8480 187442 16960 95191 9175 204584 18350 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ck12 : PLift (chunkOK 95191 9175 204584 18350 103225 9870 221550 19740 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ck13 : PLift (chunkOK 103225 9870 221550 19740 111227 10553 238532 21106 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ck14 : PLift (chunkOK 111227 10553 238532 21106 119291 11238 255444 22476 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ck15 : PLift (chunkOK 119291 11238 255444 22476 127289 11923 272424 23846 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ck16 : PLift (chunkOK 127289 11923 272424 23846 135209 12593 289478 25186 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ck17 : PLift (chunkOK 135209 12593 289478 25186 143107 13269 306578 26538 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ck18 : PLift (chunkOK 143107 13269 306578 26538 151153 13943 323510 27886 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ck19 : PLift (chunkOK 151153 13943 323510 27886 159179 14611 340482 29222 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ck20 : PLift (chunkOK 159179 14611 340482 29222 167221 15278 357438 30556 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ck21 : PLift (chunkOK 167221 15278 357438 30556 175229 15928 374400 31856 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ck22 : PLift (chunkOK 175229 15928 374400 31856 183175 16594 391454 33188 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ck23 : PLift (chunkOK 183175 16594 391454 33188 191047 17249 408554 34498 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ck24 : PLift (chunkOK 191047 17249 408554 34498 199049 17911 425534 35822 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ck25 : PLift (chunkOK 199049 17911 425534 35822 207199 18563 442368 37126 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ck26 : PLift (chunkOK 207199 18563 442368 37126 215063 19214 459470 38428 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def ck27 : PLift (chunkOK 215063 19214 459470 38428 218784 19508 467472 39016 = true) :=
  ⟨by decide +kernel⟩

theorem inv_final : Inv 218784 19508 467472 39016 := by
  have h0 := inv_base
  have h1 := chunk_sound ck0.down h0
  have h2 := chunk_sound ck1.down h1
  have h3 := chunk_sound ck2.down h2
  have h4 := chunk_sound ck3.down h3
  have h5 := chunk_sound ck4.down h4
  have h6 := chunk_sound ck5.down h5
  have h7 := chunk_sound ck6.down h6
  have h8 := chunk_sound ck7.down h7
  have h9 := chunk_sound ck8.down h8
  have h10 := chunk_sound ck9.down h9
  have h11 := chunk_sound ck10.down h10
  have h12 := chunk_sound ck11.down h11
  have h13 := chunk_sound ck12.down h12
  have h14 := chunk_sound ck13.down h13
  have h15 := chunk_sound ck14.down h14
  have h16 := chunk_sound ck15.down h15
  have h17 := chunk_sound ck16.down h16
  have h18 := chunk_sound ck17.down h17
  have h19 := chunk_sound ck18.down h18
  have h20 := chunk_sound ck19.down h19
  have h21 := chunk_sound ck20.down h20
  have h22 := chunk_sound ck21.down h21
  have h23 := chunk_sound ck22.down h22
  have h24 := chunk_sound ck23.down h23
  have h25 := chunk_sound ck24.down h24
  have h26 := chunk_sound ck25.down h25
  have h27 := chunk_sound ck26.down h26
  have h28 := chunk_sound ck27.down h27
  exact h28

end OMA.A074766H1

theorem OMA.solution : OMA.R_oeis_a074766_R1.H1 := by
  intro n hn1 hn2
  obtain ⟨hcX, -, hgood⟩ := OMA.A074766H1.inv_final
  have hinf : (setOf Nat.Prime).Infinite := Nat.infinite_setOf_prime
  have hp : (Nat.nth Nat.Prime (n - 1)).Prime := Nat.prime_nth_prime _
  have hcp : Nat.count Nat.Prime (Nat.nth Nat.Prime (n - 1)) = n - 1 :=
    Nat.count_nth_of_infinite hinf _
  have hpX : Nat.nth Nat.Prime (n - 1) < 218784 :=
    Nat.nth_lt_of_lt_count (by rw [← hcX]; omega)
  have hg := hgood _ hpX hp
  unfold OMA.A074766H1.Good at hg
  rw [hcp] at hg
  have hq : Nat.nth Nat.Prime (2 * n - 1) < 2 * Nat.nth Nat.Prime (n - 1) + 2 * (n - 1) + 2 :=
    Nat.nth_lt_of_lt_count (by omega)
  show ((Nat.nth Nat.Prime (2 * n - 1) : ℕ) : ℤ) - 2 * ((Nat.nth Nat.Prime (n - 1) : ℕ) : ℤ) < 2 * (n : ℤ)
  omega
