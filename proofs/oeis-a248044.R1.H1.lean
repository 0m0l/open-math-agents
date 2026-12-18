import OMAReductions.R_oeis_a248044_R1
import Mathlib

/-!
The certificate gives one positive witness for each n from 1 through 500.
Prime counts are checked by a segmented sieve. The sieve proof is adapted
from Genbox's merged `proofs/OeisA111291.colton_conjecture.R2.H1.lean`.
Every transition and divisibility check is evaluated by the Lean kernel.
-/

namespace A248044Sieve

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
  (List.range 648).filter (fun p => decide (2 ≤ p ∧ (p ≤ 64 ∨ Nat.Coprime p (Nat.factorial 64))))

private def smallDivisors : List Nat := [
  2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
  18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33,
  34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49,
  50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 67,
  71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149,
  151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233,
  239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331,
  337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431,
  433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523,
  541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631,
  641, 643, 647]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem smallDivisors_eq : smallDivisors = eligibleDivisors := by decide +kernel

private lemma mem_smallDivisors {p : Nat} :
    p ∈ smallDivisors ↔ p < 648 ∧ 2 ≤ p ∧ (p ≤ 64 ∨ Nat.Coprime p (Nat.factorial 64)) := by
  rw [smallDivisors_eq, eligibleDivisors, List.mem_filter, List.mem_range, decide_eq_true_eq]

private lemma prime_mem_smallDivisors {p : Nat} (hp : p.Prime) (hb : p < 648) :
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

private lemma no_small_factor {n limit : Nat} (hlo : 2 ≤ n) (hn : n < limit) (hhi : limit ≤ 419501) :
    (¬ ∃ p ∈ intervalDivisors limit, p ∣ n ∧ p ≠ n) ↔ n.Prime := by
  constructor
  · intro h
    by_contra hnot
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnot
    have hmin : n.minFac < 648 := by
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
    (hlo : 2 ≤ lo) (hhi : lo+len ≤ 419501) :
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

/-- A rank difference for a segment shorter than 16383 integers. -/
def blockCount (lo len : Nat) : Nat := liveMask 14 lo len % (2^14-1)

private theorem count_add_range (lo len : Nat) :
    Nat.primeCounting' (lo+len) = Nat.primeCounting' lo +
      ∑ i ∈ range len, (decide ((lo+i).Prime)).toNat := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [← Nat.add_assoc, Nat.primeCounting', Nat.count_succ, ← Nat.primeCounting', ih,
      sum_range_succ, Nat.add_assoc]
    congr 1
    by_cases hp : (lo+len).Prime <;> simp [hp]

theorem blockCount_correct {lo len : Nat} (hlen : len < 16383)
    (hlo : 2 ≤ lo) (hhi : lo+len ≤ 419501) :
    Nat.primeCounting' (lo+len) = Nat.primeCounting' lo + blockCount lo len := by
  rw [blockCount, liveMask_eq (by decide) hlo hhi,
    encoded_mod (by decide) hlen, count_add_range]

end A248044Sieve

namespace A248044Certificate

open A248044Sieve

-- Each entry gives x and the number of primes strictly below x.
private def ranks : Array (ℕ × ℕ) := #[
  (2, 0), (3, 1), (4, 2), (5, 2), (6, 3), (7, 3), (8, 4), (9, 4),
  (10, 4), (11, 4), (12, 5), (13, 5), (14, 6), (15, 6), (16, 6), (17, 6),
  (18, 7), (19, 7), (20, 8), (21, 8), (22, 8), (23, 8), (24, 9), (25, 9),
  (26, 9), (27, 9), (28, 9), (29, 9), (30, 10), (31, 10), (32, 11), (33, 11),
  (34, 11), (35, 11), (36, 11), (37, 11), (38, 12), (39, 12), (40, 12), (41, 12),
  (42, 13), (43, 13), (44, 14), (45, 14), (46, 14), (47, 14), (48, 15), (49, 15),
  (50, 15), (51, 15), (52, 15), (53, 15), (54, 16), (55, 16), (56, 16), (57, 16),
  (58, 16), (59, 16), (60, 17), (61, 17), (62, 18), (63, 18), (64, 18), (65, 18),
  (66, 18), (67, 18), (68, 19), (69, 19), (70, 19), (71, 19), (72, 20), (73, 20),
  (74, 21), (75, 21), (76, 21), (77, 21), (78, 21), (79, 21), (80, 22), (81, 22),
  (82, 22), (83, 22), (84, 23), (85, 23), (86, 23), (87, 23), (88, 23), (89, 23),
  (90, 24), (91, 24), (92, 24), (93, 24), (94, 24), (95, 24), (96, 24), (97, 24),
  (98, 25), (99, 25), (100, 25), (101, 25), (102, 26), (103, 26), (104, 27), (105, 27),
  (106, 27), (107, 27), (108, 28), (109, 28), (110, 29), (111, 29), (112, 29), (113, 29),
  (114, 30), (115, 30), (116, 30), (117, 30), (118, 30), (119, 30), (120, 30), (121, 30),
  (122, 30), (123, 30), (124, 30), (125, 30), (126, 30), (127, 30), (128, 31), (129, 31),
  (130, 31), (131, 31), (132, 32), (133, 32), (134, 32), (135, 32), (136, 32), (137, 32),
  (138, 33), (139, 33), (140, 34), (141, 34), (142, 34), (143, 34), (144, 34), (145, 34),
  (146, 34), (147, 34), (148, 34), (149, 34), (150, 35), (151, 35), (152, 36), (153, 36),
  (154, 36), (155, 36), (156, 36), (157, 36), (158, 37), (159, 37), (160, 37), (161, 37),
  (162, 37), (163, 37), (164, 38), (165, 38), (166, 38), (167, 38), (168, 39), (169, 39),
  (170, 39), (171, 39), (172, 39), (173, 39), (174, 40), (175, 40), (176, 40), (177, 40),
  (178, 40), (179, 40), (180, 41), (181, 41), (182, 42), (183, 42), (184, 42), (185, 42),
  (186, 42), (187, 42), (188, 42), (189, 42), (190, 42), (191, 42), (192, 43), (193, 43),
  (194, 44), (195, 44), (196, 44), (197, 44), (198, 45), (199, 45), (200, 46), (201, 46),
  (202, 46), (203, 46), (204, 46), (205, 46), (206, 46), (207, 46), (208, 46), (209, 46),
  (210, 46), (211, 46), (212, 47), (213, 47), (214, 47), (215, 47), (216, 47), (217, 47),
  (218, 47), (219, 47), (220, 47), (221, 47), (222, 47), (223, 47), (224, 48), (225, 48),
  (226, 48), (227, 48), (228, 49), (229, 49), (230, 50), (231, 50), (232, 50), (233, 50),
  (234, 51), (235, 51), (236, 51), (237, 51), (238, 51), (239, 51), (240, 52), (241, 52),
  (242, 53), (243, 53), (244, 53), (245, 53), (246, 53), (247, 53), (248, 53), (249, 53),
  (250, 53), (251, 53), (252, 54), (253, 54), (254, 54), (255, 54), (256, 54), (257, 54),
  (258, 55), (259, 55), (260, 55), (261, 55), (262, 55), (263, 55), (264, 56), (265, 56),
  (266, 56), (267, 56), (268, 56), (269, 56), (270, 57), (271, 57), (272, 58), (273, 58),
  (274, 58), (275, 58), (276, 58), (277, 58), (278, 59), (279, 59), (280, 59), (281, 59),
  (282, 60), (283, 60), (284, 61), (285, 61), (286, 61), (287, 61), (288, 61), (289, 61),
  (290, 61), (291, 61), (292, 61), (293, 61), (294, 62), (295, 62), (296, 62), (297, 62),
  (298, 62), (299, 62), (300, 62), (301, 62), (302, 62), (303, 62), (304, 62), (305, 62),
  (306, 62), (307, 62), (308, 63), (309, 63), (310, 63), (311, 63), (312, 64), (313, 64),
  (314, 65), (315, 65), (316, 65), (317, 65), (318, 66), (319, 66), (320, 66), (321, 66),
  (322, 66), (323, 66), (324, 66), (325, 66), (326, 66), (327, 66), (328, 66), (329, 66),
  (330, 66), (331, 66), (332, 67), (333, 67), (334, 67), (335, 67), (336, 67), (337, 67),
  (338, 68), (339, 68), (340, 68), (341, 68), (342, 68), (343, 68), (344, 68), (345, 68),
  (346, 68), (347, 68), (348, 69), (349, 69), (350, 70), (351, 70), (352, 70), (353, 70),
  (354, 71), (355, 71), (356, 71), (357, 71), (358, 71), (359, 71), (360, 72), (361, 72),
  (362, 72), (363, 72), (364, 72), (365, 72), (366, 72), (367, 72), (368, 73), (369, 73),
  (370, 73), (371, 73), (372, 73), (373, 73), (374, 74), (375, 74), (376, 74), (377, 74),
  (378, 74), (379, 74), (380, 75), (381, 75), (382, 75), (383, 75), (384, 76), (385, 76),
  (386, 76), (387, 76), (388, 76), (389, 76), (390, 77), (391, 77), (392, 77), (393, 77),
  (394, 77), (395, 77), (396, 77), (397, 77), (398, 78), (399, 78), (400, 78), (401, 78),
  (402, 79), (403, 79), (404, 79), (405, 79), (406, 79), (407, 79), (408, 79), (409, 79),
  (410, 80), (411, 80), (412, 80), (413, 80), (414, 80), (415, 80), (416, 80), (417, 80),
  (418, 80), (419, 80), (420, 81), (421, 81), (422, 82), (423, 82), (424, 82), (425, 82),
  (426, 82), (427, 82), (428, 82), (429, 82), (430, 82), (431, 82), (432, 83), (433, 83),
  (434, 84), (435, 84), (436, 84), (437, 84), (438, 84), (439, 84), (440, 85), (441, 85),
  (442, 85), (443, 85), (444, 86), (445, 86), (446, 86), (447, 86), (448, 86), (449, 86),
  (450, 87), (451, 87), (452, 87), (453, 87), (454, 87), (455, 87), (456, 87), (457, 87),
  (458, 88), (459, 88), (460, 88), (461, 88), (462, 89), (463, 89), (464, 90), (465, 90),
  (466, 90), (467, 90), (468, 91), (469, 91), (470, 91), (471, 91), (472, 91), (473, 91),
  (474, 91), (475, 91), (476, 91), (477, 91), (478, 91), (479, 91), (480, 92), (481, 92),
  (482, 92), (483, 92), (484, 92), (485, 92), (486, 92), (487, 92), (488, 93), (489, 93),
  (490, 93), (491, 93), (492, 94), (493, 94), (494, 94), (495, 94), (496, 94), (497, 94),
  (498, 94), (499, 94), (500, 95), (501, 95), (503, 95), (504, 96), (505, 96), (506, 96),
  (507, 96), (508, 96), (509, 96), (520, 97), (521, 97), (524, 99), (525, 99), (526, 99),
  (527, 99), (536, 99), (537, 99), (538, 99), (539, 99), (540, 99), (541, 99), (542, 100),
  (543, 100), (544, 100), (545, 100), (546, 100), (547, 100), (563, 102), (564, 103), (565, 103),
  (573, 105), (574, 105), (575, 105), (576, 105), (577, 105), (580, 106), (584, 106), (585, 106),
  (590, 107), (591, 107), (592, 107), (593, 107), (608, 111), (609, 111), (648, 118), (661, 120),
  (684, 124), (685, 124), (690, 124), (702, 126), (703, 126), (704, 126), (705, 126), (706, 126),
  (707, 126), (708, 126), (721, 128), (722, 128), (964, 162), (965, 162), (994, 167), (995, 167),
  (996, 167), (997, 167), (1000, 168), (1001, 168), (1016, 170), (1017, 170), (1018, 170), (1019, 170),
  (1026, 172), (1027, 172), (1028, 172), (1029, 172), (1030, 172), (1031, 172), (1050, 176), (1078, 180),
  (1079, 180), (1080, 180), (1081, 180), (1082, 180), (1083, 180), (1084, 180), (1085, 180), (1211, 197),
  (1212, 197), (1340, 217), (1341, 217), (1342, 217), (1343, 217), (1344, 217), (1345, 217), (1346, 217),
  (1347, 217), (1348, 217), (1349, 217), (1434, 227), (1435, 227), (1471, 232), (1546, 243), (1547, 243),
  (1548, 243), (1549, 243), (1634, 258), (1635, 258), (1679, 263), (1680, 263), (1681, 263), (1682, 263),
  (1683, 263), (1684, 263), (1685, 263), (1686, 263), (1687, 263), (1688, 263), (1695, 264), (1696, 264),
  (1697, 264), (1974, 298), (1975, 298), (1976, 298), (1977, 298), (1978, 298), (2015, 305), (2016, 305),
  (2017, 305), (2541, 371), (2542, 371), (2608, 378), (2609, 378), (2971, 428), (3042, 436), (3043, 436),
  (3203, 452), (3224, 456), (3225, 456), (3226, 456), (3228, 456), (3229, 456), (3852, 534), (4012, 553),
  (4013, 553), (4224, 578), (4225, 578), (4920, 657), (5942, 780), (5943, 780), (5944, 780), (5945, 780),
  (6127, 798), (6128, 798), (6129, 798), (6130, 798), (6162, 802), (7076, 908), (7077, 908), (7218, 922),
  (7219, 922), (8194, 1028), (8216, 1029), (8353, 1045), (9784, 1206), (9785, 1206), (10070, 1236), (10832, 1316),
  (10833, 1316), (10834, 1316), (10835, 1316), (10947, 1329), (12164, 1457), (12165, 1457), (12226, 1460), (12227, 1460),
  (12524, 1495), (12525, 1495), (12526, 1495), (12527, 1495), (12567, 1500), (12568, 1500), (12569, 1500), (16386, 1900),
  (19056, 2164), (19057, 2164), (22090, 2475), (22091, 2475), (22112, 2479), (22113, 2479), (22114, 2479), (22115, 2479),
  (24578, 2725), (25153, 2775), (26668, 2922), (26669, 2922), (27740, 3025), (30075, 3251), (30076, 3251), (32770, 3512),
  (32921, 3528), (39609, 4165), (39612, 4165), (39613, 4165), (39614, 4165), (39615, 4165), (39616, 4165), (40962, 4289),
  (41196, 4311), (41197, 4311), (49154, 5051), (50875, 5211), (50876, 5211), (50877, 5211), (50878, 5211), (55131, 5603),
  (55132, 5603), (55133, 5603), (55134, 5603), (55135, 5603), (57346, 5814), (65538, 6543), (73730, 7281), (81922, 8009),
  (90114, 8727), (90680, 8777), (90681, 8777), (90682, 8777), (90683, 8777), (90686, 8777), (98306, 9439), (106498, 10151),
  (114690, 10847), (122882, 11554), (131074, 12251), (139266, 12941), (147458, 13632), (155650, 14327), (163842, 15000), (172034, 15670),
  (180226, 16357), (188418, 17033), (196610, 17704), (204802, 18367), (212994, 19045), (221186, 19709), (229378, 20379), (237570, 21022),
  (245762, 21695), (253954, 22358), (262146, 23000), (270338, 23673), (278530, 24318), (286722, 24974), (294914, 25607), (303106, 26248),
  (311298, 26899), (319490, 27567), (327682, 28223), (335874, 28865), (344066, 29504), (352258, 30152), (360450, 30789), (363185, 30995),
  (363186, 30995), (368642, 31431), (376834, 32055), (385026, 32683), (393218, 33335), (401410, 33961), (409602, 34579), (417794, 35214),
  (419501, 35352)]
-- For n = i + 1, entry i gives the two rank indices for n and its witness.
private def witnesses : Array (ℕ × ℕ) := #[
  (0, 0), (1, 2), (2, 0), (3, 3), (4, 11), (5, 10), (6, 0), (7, 7),
  (8, 6), (9, 15), (10, 1), (11, 4), (12, 25), (13, 24), (14, 23), (15, 3),
  (16, 227), (17, 226), (18, 45), (19, 44), (20, 43), (21, 42), (22, 15), (23, 5),
  (24, 4), (25, 0), (26, 26), (27, 25), (28, 44), (29, 43), (30, 675), (31, 674),
  (32, 673), (33, 672), (34, 629), (35, 500), (36, 350), (37, 349), (38, 45), (39, 44),
  (40, 235), (41, 234), (42, 9), (43, 8), (44, 7), (45, 3), (46, 576), (47, 575),
  (48, 532), (49, 531), (50, 530), (51, 197), (52, 62), (53, 61), (54, 60), (55, 175),
  (56, 15), (57, 9), (58, 361), (59, 69), (60, 6), (61, 53), (62, 1), (63, 196),
  (64, 324), (65, 225), (66, 249), (67, 5), (68, 3), (69, 2), (70, 28), (71, 177),
  (72, 73), (73, 72), (74, 249), (75, 197), (76, 39), (77, 38), (78, 512), (79, 511),
  (80, 510), (81, 509), (82, 631), (83, 630), (84, 647), (85, 646), (86, 645), (87, 644),
  (88, 12), (89, 320), (90, 197), (91, 196), (92, 317), (93, 177), (94, 0), (95, 95),
  (96, 696), (97, 689), (98, 671), (99, 670), (100, 163), (101, 162), (102, 596), (103, 595),
  (104, 705), (105, 704), (106, 152), (107, 151), (108, 561), (109, 560), (110, 559), (111, 558),
  (112, 143), (113, 142), (114, 141), (115, 140), (116, 139), (117, 138), (118, 318), (119, 317),
  (120, 316), (121, 638), (122, 651), (123, 650), (124, 649), (125, 648), (126, 249), (127, 248),
  (128, 247), (129, 246), (130, 546), (131, 506), (132, 505), (133, 155), (134, 154), (135, 153),
  (136, 541), (137, 540), (138, 117), (139, 116), (140, 3), (141, 2), (142, 113), (143, 112),
  (144, 143), (145, 142), (146, 141), (147, 140), (148, 535), (149, 534), (150, 18), (151, 107),
  (152, 106), (153, 9), (154, 8), (155, 7), (156, 380), (157, 379), (158, 237), (159, 236),
  (160, 235), (161, 234), (162, 29), (163, 28), (164, 547), (165, 768), (166, 170), (167, 0),
  (168, 168), (169, 167), (170, 166), (171, 667), (172, 501), (173, 57), (174, 56), (175, 55),
  (176, 54), (177, 39), (178, 643), (179, 381), (180, 23), (181, 22), (182, 112), (183, 15),
  (184, 14), (185, 13), (186, 12), (187, 151), (188, 150), (189, 319), (190, 584), (191, 583),
  (192, 257), (193, 256), (194, 555), (195, 554), (196, 63), (197, 51), (198, 18), (199, 187),
  (200, 186), (201, 185), (202, 184), (203, 183), (204, 182), (205, 181), (206, 180), (207, 3),
  (208, 2), (209, 373), (210, 666), (211, 665), (212, 664), (213, 663), (214, 694), (215, 693),
  (216, 637), (217, 636), (218, 1), (219, 635), (220, 634), (221, 633), (222, 8), (223, 7),
  (224, 6), (225, 65), (226, 17), (227, 16), (228, 533), (229, 29), (230, 28), (231, 177),
  (232, 563), (233, 562), (234, 41), (235, 40), (236, 159), (237, 158), (238, 56), (239, 55),
  (240, 351), (241, 350), (242, 349), (243, 348), (244, 654), (245, 653), (246, 69), (247, 68),
  (248, 67), (249, 66), (250, 557), (251, 556), (252, 539), (253, 538), (254, 537), (255, 536),
  (256, 193), (257, 192), (258, 567), (259, 566), (260, 565), (261, 564), (262, 574), (263, 506),
  (264, 505), (265, 504), (266, 503), (267, 502), (268, 661), (269, 660), (270, 621), (271, 620),
  (272, 619), (273, 618), (274, 617), (275, 662), (276, 691), (277, 690), (278, 683), (279, 682),
  (280, 310), (281, 329), (282, 613), (283, 612), (284, 611), (285, 610), (286, 609), (287, 608),
  (288, 607), (289, 606), (290, 605), (291, 604), (292, 2), (293, 306), (294, 594), (295, 593),
  (296, 592), (297, 591), (298, 590), (299, 589), (300, 588), (301, 587), (302, 586), (303, 585),
  (304, 335), (305, 334), (306, 293), (307, 292), (308, 529), (309, 528), (310, 280), (311, 652),
  (312, 601), (313, 600), (314, 599), (315, 598), (316, 93), (317, 21), (318, 20), (319, 19),
  (320, 18), (321, 88), (322, 114), (323, 65), (324, 11), (325, 10), (326, 62), (327, 61),
  (328, 60), (329, 224), (330, 687), (331, 686), (332, 685), (333, 684), (334, 305), (335, 304),
  (336, 480), (337, 479), (338, 478), (339, 582), (340, 581), (341, 580), (342, 579), (343, 578),
  (344, 577), (345, 576), (346, 656), (347, 655), (348, 0), (349, 37), (350, 36), (351, 240),
  (352, 669), (353, 668), (354, 573), (355, 572), (356, 571), (357, 570), (358, 603), (359, 602),
  (360, 59), (361, 58), (362, 419), (363, 418), (364, 527), (365, 526), (366, 509), (367, 710),
  (368, 709), (369, 708), (370, 707), (371, 237), (372, 554), (373, 209), (374, 208), (375, 207),
  (376, 206), (377, 205), (378, 158), (379, 157), (380, 95), (381, 94), (382, 523), (383, 522),
  (384, 459), (385, 458), (386, 457), (387, 155), (388, 626), (389, 625), (390, 524), (391, 523),
  (392, 522), (393, 521), (394, 520), (395, 519), (396, 501), (397, 678), (398, 677), (399, 676),
  (400, 681), (401, 680), (402, 573), (403, 572), (404, 571), (405, 570), (406, 569), (407, 568),
  (408, 624), (409, 623), (410, 622), (411, 597), (412, 518), (413, 517), (414, 516), (415, 515),
  (416, 514), (417, 513), (418, 363), (419, 362), (420, 545), (421, 544), (422, 553), (423, 552),
  (424, 551), (425, 550), (426, 549), (427, 548), (428, 508), (429, 507), (430, 493), (431, 492),
  (432, 8), (433, 7), (434, 6), (435, 616), (436, 615), (437, 614), (438, 692), (439, 760),
  (440, 759), (441, 659), (442, 715), (443, 714), (444, 713), (445, 712), (446, 711), (447, 632),
  (448, 93), (449, 92), (450, 91), (451, 90), (452, 89), (453, 88), (454, 658), (455, 77),
  (456, 387), (457, 386), (458, 385), (459, 384), (460, 642), (461, 641), (462, 566), (463, 565),
  (464, 543), (465, 525), (466, 702), (467, 701), (468, 700), (469, 699), (470, 698), (471, 17),
  (472, 16), (473, 697), (474, 640), (475, 639), (476, 628), (477, 627), (478, 338), (479, 337),
  (480, 336), (481, 71), (482, 70), (483, 15), (484, 14), (485, 13), (486, 516), (487, 515),
  (488, 514), (489, 513), (490, 542), (491, 725), (492, 431), (493, 430), (494, 724), (495, 723),
  (496, 722), (497, 721), (498, 567), (499, 566)]
private def bound (i : ℕ) : ℕ := (ranks[i]!).1
private def count (i : ℕ) : ℕ := (ranks[i]!).2

private def validStep (i : ℕ) : Prop :=
  bound i ≤ bound (i + 1) ∧ bound (i + 1) ≤ 419501 ∧
  bound (i + 1) - bound i < 16383 ∧
  count (i + 1) = count i + blockCount (bound i) (bound (i + 1) - bound i)

private instance (i : ℕ) : Decidable (validStep i) := by
  unfold validStep
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps0 : ∀ i : Fin 16, validStep (0 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps1 : ∀ i : Fin 16, validStep (16 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps2 : ∀ i : Fin 16, validStep (32 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps3 : ∀ i : Fin 16, validStep (48 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps4 : ∀ i : Fin 16, validStep (64 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps5 : ∀ i : Fin 16, validStep (80 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps6 : ∀ i : Fin 16, validStep (96 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps7 : ∀ i : Fin 16, validStep (112 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps8 : ∀ i : Fin 16, validStep (128 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps9 : ∀ i : Fin 16, validStep (144 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps10 : ∀ i : Fin 16, validStep (160 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps11 : ∀ i : Fin 16, validStep (176 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps12 : ∀ i : Fin 16, validStep (192 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps13 : ∀ i : Fin 16, validStep (208 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps14 : ∀ i : Fin 16, validStep (224 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps15 : ∀ i : Fin 16, validStep (240 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps16 : ∀ i : Fin 16, validStep (256 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps17 : ∀ i : Fin 16, validStep (272 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps18 : ∀ i : Fin 16, validStep (288 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps19 : ∀ i : Fin 16, validStep (304 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps20 : ∀ i : Fin 16, validStep (320 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps21 : ∀ i : Fin 16, validStep (336 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps22 : ∀ i : Fin 16, validStep (352 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps23 : ∀ i : Fin 16, validStep (368 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps24 : ∀ i : Fin 16, validStep (384 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps25 : ∀ i : Fin 16, validStep (400 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps26 : ∀ i : Fin 16, validStep (416 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps27 : ∀ i : Fin 16, validStep (432 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps28 : ∀ i : Fin 16, validStep (448 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps29 : ∀ i : Fin 16, validStep (464 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps30 : ∀ i : Fin 16, validStep (480 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps31 : ∀ i : Fin 16, validStep (496 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps32 : ∀ i : Fin 16, validStep (512 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps33 : ∀ i : Fin 16, validStep (528 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps34 : ∀ i : Fin 16, validStep (544 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps35 : ∀ i : Fin 16, validStep (560 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps36 : ∀ i : Fin 16, validStep (576 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps37 : ∀ i : Fin 16, validStep (592 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps38 : ∀ i : Fin 16, validStep (608 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps39 : ∀ i : Fin 16, validStep (624 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps40 : ∀ i : Fin 16, validStep (640 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps41 : ∀ i : Fin 16, validStep (656 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps42 : ∀ i : Fin 16, validStep (672 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps43 : ∀ i : Fin 16, validStep (688 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps44 : ∀ i : Fin 16, validStep (704 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps45 : ∀ i : Fin 16, validStep (720 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps46 : ∀ i : Fin 16, validStep (736 + i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem steps47 : ∀ i : Fin 16, validStep (752 + i.val) := by
  decide +kernel

private theorem applyBlock {offset size i : ℕ}
    (steps : ∀ j : Fin size, validStep (offset + j.val))
    (lower : offset ≤ i) (upper : i < offset + size) : validStep i := by
  have step := steps ⟨i - offset, by omega⟩
  change validStep (offset + (i - offset)) at step
  have eq : offset + (i - offset) = i := by omega
  rwa [eq] at step

private theorem allSteps (i : Fin 768) : validStep i.val := by
  have hi := i.isLt
  have hg : i.val / 16 ≤ 47 := by omega
  interval_cases h : i.val / 16

  · exact applyBlock steps0 (by omega) (by omega)
  · exact applyBlock steps1 (by omega) (by omega)
  · exact applyBlock steps2 (by omega) (by omega)
  · exact applyBlock steps3 (by omega) (by omega)
  · exact applyBlock steps4 (by omega) (by omega)
  · exact applyBlock steps5 (by omega) (by omega)
  · exact applyBlock steps6 (by omega) (by omega)
  · exact applyBlock steps7 (by omega) (by omega)
  · exact applyBlock steps8 (by omega) (by omega)
  · exact applyBlock steps9 (by omega) (by omega)
  · exact applyBlock steps10 (by omega) (by omega)
  · exact applyBlock steps11 (by omega) (by omega)
  · exact applyBlock steps12 (by omega) (by omega)
  · exact applyBlock steps13 (by omega) (by omega)
  · exact applyBlock steps14 (by omega) (by omega)
  · exact applyBlock steps15 (by omega) (by omega)
  · exact applyBlock steps16 (by omega) (by omega)
  · exact applyBlock steps17 (by omega) (by omega)
  · exact applyBlock steps18 (by omega) (by omega)
  · exact applyBlock steps19 (by omega) (by omega)
  · exact applyBlock steps20 (by omega) (by omega)
  · exact applyBlock steps21 (by omega) (by omega)
  · exact applyBlock steps22 (by omega) (by omega)
  · exact applyBlock steps23 (by omega) (by omega)
  · exact applyBlock steps24 (by omega) (by omega)
  · exact applyBlock steps25 (by omega) (by omega)
  · exact applyBlock steps26 (by omega) (by omega)
  · exact applyBlock steps27 (by omega) (by omega)
  · exact applyBlock steps28 (by omega) (by omega)
  · exact applyBlock steps29 (by omega) (by omega)
  · exact applyBlock steps30 (by omega) (by omega)
  · exact applyBlock steps31 (by omega) (by omega)
  · exact applyBlock steps32 (by omega) (by omega)
  · exact applyBlock steps33 (by omega) (by omega)
  · exact applyBlock steps34 (by omega) (by omega)
  · exact applyBlock steps35 (by omega) (by omega)
  · exact applyBlock steps36 (by omega) (by omega)
  · exact applyBlock steps37 (by omega) (by omega)
  · exact applyBlock steps38 (by omega) (by omega)
  · exact applyBlock steps39 (by omega) (by omega)
  · exact applyBlock steps40 (by omega) (by omega)
  · exact applyBlock steps41 (by omega) (by omega)
  · exact applyBlock steps42 (by omega) (by omega)
  · exact applyBlock steps43 (by omega) (by omega)
  · exact applyBlock steps44 (by omega) (by omega)
  · exact applyBlock steps45 (by omega) (by omega)
  · exact applyBlock steps46 (by omega) (by omega)
  · exact applyBlock steps47 (by omega) (by omega)
private theorem count_correct (i : ℕ) (hi : i ≤ 768) :
    2 ≤ bound i ∧ Nat.primeCounting' (bound i) = count i := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    obtain ⟨hl, hprev⟩ := ih (by omega)
    have valid : validStep i := allSteps ⟨i, by omega⟩
    obtain ⟨hle, hhi, hlen, step⟩ := valid
    have hb := blockCount_correct hlen hl (by omega : bound i + (bound (i + 1) - bound i) ≤ 419501)
    have hadd : bound i + (bound (i + 1) - bound i) = bound (i + 1) := by omega
    rw [hadd, hprev, ← step] at hb
    exact ⟨hl.trans hle, hb⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem witness_valid : ∀ i : Fin 500,
    let pair := witnesses[i.val]!
    pair.1 ≤ 768 ∧ pair.2 ≤ 768 ∧
    bound pair.1 = i.val + 2 ∧
    2 ≤ bound pair.2 ∧
    (bound pair.2 - 1 + (i.val + 1)) ∣ count pair.2 ^ 2 + count pair.1 ^ 2 := by
  decide +kernel

end A248044Certificate

open A248044Certificate in
theorem OMA.solution : OMA.R_oeis_a248044_R1.H1 := by
  intro n hn hmax
  let i : Fin 500 := ⟨n - 1, by omega⟩
  let pair := witnesses[i.val]!
  have cert : pair.1 ≤ 768 ∧ pair.2 ≤ 768 ∧ bound pair.1 = i.val + 2 ∧
      2 ≤ bound pair.2 ∧
      (bound pair.2 - 1 + (i.val + 1)) ∣ count pair.2 ^ 2 + count pair.1 ^ 2 :=
    witness_valid i
  obtain ⟨hleft, hright, hindex, hpos, hdvd⟩ := cert
  have hnval : i.val + 1 = n := by
    change n - 1 + 1 = n
    omega
  let m := bound pair.2 - 1
  have hmpos : 0 < m := by
    change 0 < bound pair.2 - 1
    omega
  refine ⟨m, hmpos, ?_⟩
  have heq_m : m + 1 = bound pair.2 := by
    change bound pair.2 - 1 + 1 = bound pair.2
    omega
  have heq_n : n + 1 = bound pair.1 := by omega
  have hm := (count_correct pair.2 hright).2
  have hp := (count_correct pair.1 hleft).2
  change m + n ∣ (Nat.primeCounting' (m + 1)) ^ 2 + (Nat.primeCounting' (n + 1)) ^ 2
  rw [heq_m, heq_n, hm, hp, ← hnval]
  exact hdvd
