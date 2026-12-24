import OMAReductions.R_oeis_a373613_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
-- A practical summand with an explicit power of two, for A373613.
-- Previous practical-product certificates: A373421 and A373615.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/301428
-- Source: https://github.com/jmillertasirio/open-math-agents/tree/80464545930f97bf7ff8663287b024af397f46c4/research/eleven
-- Related child reduction: reductions/oeis-a373613.R1.H2.R1.H2.R1.lean
namespace DecagonalCover

def polygonal (k : ℕ) := k * (4*k-3)

def Gap (m : ℕ) : Prop := ∀ d ∈ m.divisors,
  d ≤ 1 + ∑ e ∈ m.divisors.filter (fun e => e < d), e

-- Use an equivalent threshold condition so we can pass from m to mq
-- without factoring q, even if m and q have a common divisor.
private def Good (m : ℕ) : Prop := 0 < m ∧ ∀ t ≤ m,
  t ≤ ∑ e ∈ m.divisors.filter (fun e => e ≤ t), e

private theorem Good.gap {m : ℕ} (h : Good m) : Gap m := by
  intro d hd
  have hpos := Nat.pos_of_mem_divisors hd
  have he : m.divisors.filter (fun e => e < d) = m.divisors.filter (fun e => e ≤ d-1) := by
    ext e
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ => by omega
  have hle := Nat.divisor_le hd
  have hsum := h.2 (d-1) (by omega)
  rw [he]
  omega

private theorem Good.mul {m q : ℕ} (h : Good m) (hq : 0 < q)
    (hw : q ≤ (∑ d ∈ m.divisors, d)+1) : Good (m*q) := by
  have pos := Nat.mul_pos h.1 hq
  refine ⟨pos, ?_⟩
  intro t ht
  -- The two disjoint families supply the remainder and the quotient.
  let A := m.divisors.filter (fun e => e ≤ t%q)
  let B := m.divisors.filter (fun e => e ≤ t/q)
  let C := B.image (· * q)
  have rem := Nat.mod_lt t hq
  have hA : t%q ≤ ∑ e ∈ A, e := by
    by_cases small : t%q ≤ m
    · exact h.2 _ small
    have he : A = m.divisors := Finset.filter_true_of_mem (fun _ he =>
      (Nat.divisor_le he).trans (by omega))
    rw [he]; omega
  have hB : t/q ≤ ∑ e ∈ B, e := h.2 _ (Nat.div_le_of_le_mul (by rwa [Nat.mul_comm q m]))
  have hC : (∑ e ∈ C, e) = (∑ e ∈ B, e) * q := by
    dsimp [C]
    rw [Finset.sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_right hq he), Finset.sum_mul]
  have dis : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro x ha hc
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hc
    have := (Finset.mem_filter.mp ha).2
    have le := Nat.le_mul_of_pos_left q (Nat.pos_of_mem_divisors (Finset.mem_filter.mp he).1)
    omega
  have sub : A ∪ C ⊆ (m*q).divisors.filter (fun e => e ≤ t) := by
    intro x hx
    rw [Finset.mem_filter, Nat.mem_divisors]
    rcases Finset.mem_union.mp hx with ha | hc
    · obtain ⟨hd, hl⟩ := Finset.mem_filter.mp ha
      exact ⟨⟨(Nat.dvd_of_mem_divisors hd).trans (dvd_mul_right _ _), pos.ne'⟩,
        hl.trans (Nat.mod_le _ _)⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨hd, hl⟩ := Finset.mem_filter.mp he
      exact ⟨⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors hd) (dvd_refl q), pos.ne'⟩,
        (Nat.le_div_iff_mul_le hq).mp hl⟩
  apply le_trans _ (Finset.sum_le_sum_of_subset (f := fun e => e) sub)
  rw [Finset.sum_union dis, hC]
  exact (Nat.mod_add_div' t q).symm.le.trans (Nat.add_le_add hA (Nat.mul_le_mul_right q hB))

private theorem Good.self {m : ℕ} (h : Good m) : m ≤ ∑ d ∈ m.divisors,d :=
  Finset.single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_refl _,h.1.ne'⟩)

private theorem smooth (a b : ℕ) (ha : 1 ≤ a) : Good (2^a*3^b) := by
  have two (i : ℕ) : Good (2^i) := by
    induction i with
    | zero =>
      rw [pow_zero]
      refine ⟨by decide, ?_⟩
      intro t ht
      interval_cases t <;> simp [Finset.filter_singleton]
    | succ i ih =>
      rw [pow_succ]
      exact ih.mul (by decide) (by have := ih.self; have := ih.1; omega)
  induction b with
  | zero => simpa using two a
  | succ b ih =>
    have hs := ih.self
    have h2 : 2^1 ≤ 2^a := Nat.pow_le_pow_right (by decide) ha
    have h3 := Nat.le_mul_of_pos_right (2^a) (show 0 < 3^b by positivity)
    rw [pow_succ, ← mul_assoc]
    exact ih.mul (by decide) (by omega)

-- From @William7743, with earlier practical-number work by @timzbinden08-afk.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4d614dff6d0d852ea1a7c84b9658fae20d8c6363/reductions/oeis-a373421.R1.H2.R2.lean
theorem sigma_mul_lower (k m : ℕ) (hk : 0 < k) (hm : 0 < m) :
    k * (∑ d ∈ m.divisors, d) ≤ ∑ d ∈ (k*m).divisors, d := by
  let S := m.divisors.image (k * ·)
  have sub : S ⊆ (k*m).divisors := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left k (Nat.dvd_of_mem_divisors hd),
      (Nat.mul_pos hk hm).ne'⟩
  have H := Finset.sum_le_sum_of_subset (f:=fun x : ℕ => x) sub
  dsimp [S] at H
  rwa [Finset.sum_image (fun x _ y _ eq => Nat.eq_of_mul_eq_mul_left hk eq),
    ← Finset.mul_sum] at H

def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => geom p i + p^(i+1)

/-- The set bits in this integer mark positive multiples of m through m * q.
A short recursion depth may omit terms, which is harmless for the lower bound. -/
def column (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 <<< m
  | b + 1, q =>
    let v := column m b ((q+1)/2)
    v ||| (v <<< (m*(q/2)))

theorem geom_eq (p a : ℕ) : geom p a = ∑ i ∈ Finset.range (a+1), p^i := by
  induction a with
  | zero => simp [geom]
  | succ a ih => rw [geom, ih, Finset.sum_range_succ (n := a+1)]

theorem weight_eq (a b : ℕ) :
    geom 2 a * geom 3 b = ∑ d ∈ (2^a*3^b : ℕ).divisors, d := by
  have hc : (2^a).Coprime (3^b) := Nat.Coprime.pow a b (by decide)
  rw [Nat.Coprime.sum_divisors_mul hc, Nat.sum_divisors_prime_pow Nat.prime_two,
    Nat.sum_divisors_prime_pow Nat.prime_three, geom_eq, geom_eq]

theorem column_sound (m b q n : ℕ) (hq : 0 < q)
    (ht : (column m b q).testBit n = true) : ∃ i, 0 < i ∧ i ≤ q ∧ m*i = n := by
  induction b generalizing q n with
  | zero =>
    rw [column, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at ht
    exact ⟨1, Nat.zero_lt_one, hq, by simpa using ht⟩
  | succ b ih =>
    simp only [column, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at ht
    rcases ht with ht | ⟨hle, ht⟩
    · obtain ⟨i, hi, hu, he⟩ := ih _ n (by omega) ht
      exact ⟨i, hi, by omega, he⟩
    · obtain ⟨i, hi, hu, he⟩ := ih _ _ (by omega) ht
      exact ⟨i+q/2, by omega, by omega, by rw [Nat.mul_add, he, Nat.sub_add_cancel hle]⟩

theorem product (a b c : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hw : c ≤ geom 2 a * geom 3 b + 1) :
    Good (2^a*3^b*c) ∧ c*(geom 2 a * geom 3 b) ≤ ∑ d ∈ (2^a*3^b*c : ℕ).divisors,d := by
  have hv := smooth a b ha
  rw [weight_eq] at hw ⊢
  have hs := sigma_mul_lower c (2^a*3^b) hc hv.1
  rw [Nat.mul_comm c (2^a*3^b)] at hs
  exact ⟨hv.mul hc hw,hs⟩

theorem column_product {a b c m f n bound depth : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hw : c ≤ geom 2 a * geom 3 b + 1) (he : f*m = 2^a*3^b*c)
    (ht : (column m depth (min (c*(geom 2 a * geom 3 b)+1) (bound+1))).testBit n = true) :
    Good (f*n) := by
  obtain ⟨i,hi,hu,he'⟩ := column_sound _ _ _ _ (lt_min (Nat.succ_pos _) (Nat.succ_pos _)) ht
  obtain ⟨hp,hs⟩ := product a b c ha hc hw
  rw [← he',← Nat.mul_assoc,he]
  exact hp.mul hi (by omega)


def stripe (e H a b c : ℕ) : ℕ :=
  let m := 2^a * 3^b * c
  let w := geom 2 (a+e) * geom 3 b
  if Nat.ble 1 (a+e) && Nat.ble 1 c && Nat.ble c (w+1) then
    column m 20 (min (c*w+1) (H/m+1))
  else 0

def practicalBits (e H : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (a,b,c) :: ss => stripe e H a b c ||| practicalBits e H ss

theorem stripe_sound {e H a b c n : ℕ} (ht : (stripe e H a b c).testBit n = true) :
    Good (2^e*n) := by
  unfold stripe at ht
  dsimp only at ht
  split at ht
  next h =>
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    exact column_product h.1.1 h.1.2 h.2 (by rw [pow_add]; ring) ht
  next => simp at ht

theorem practical_sound {e H n : ℕ} {ss : List (ℕ × ℕ × ℕ)}
    (ht : (practicalBits e H ss).testBit n = true) : Good (2^e*n) := by
  induction ss with
  | nil => simp [practicalBits] at ht
  | cons s ss ih =>
    obtain ⟨a,b,c⟩ := s
    rw [practicalBits,Nat.testBit_or,Bool.or_eq_true] at ht
    exact ht.elim stripe_sound ih

def seeds : List (ℕ × ℕ × ℕ) := [
  (0,0,1), (1,0,1), (0,1,1), (2,0,1), (0,0,5), (1,1,1), (0,0,7), (3,0,1), (0,2,1),
  (1,0,5), (0,0,11), (2,1,1), (0,0,13), (1,0,7), (0,1,5), (4,0,1), (0,0,17), (1,2,1),
  (0,0,19), (2,0,5), (0,1,7), (1,0,11), (0,0,23), (3,1,1), (0,0,25), (1,0,13), (0,3,1),
  (2,0,7), (0,0,29), (1,1,5), (0,0,31), (5,0,1), (0,1,11), (1,0,17), (0,0,35), (2,2,1),
  (0,0,37), (1,0,19), (0,1,13), (3,0,5), (0,0,41), (1,1,7), (0,0,43), (2,0,11), (0,2,5),
  (1,0,23), (0,0,47), (4,1,1), (0,0,49), (1,0,25), (0,1,17), (2,0,13), (0,0,53), (1,3,1),
  (0,0,55), (3,0,7), (0,1,19), (1,0,29), (0,0,59), (2,1,5), (0,0,61), (1,0,31), (0,2,7),
  (6,0,1), (0,0,65), (1,1,11), (0,0,67), (2,0,17), (0,1,23), (1,0,35), (0,0,71), (3,2,1),
  (0,0,73), (1,0,37), (0,1,25), (2,0,19), (0,0,77), (1,1,13), (0,0,79), (4,0,5), (0,4,1),
  (1,0,41), (0,0,83), (2,1,7), (0,0,85), (1,0,43), (0,1,29), (3,0,11), (0,0,89), (1,2,5),
  (0,0,91), (2,0,23), (0,1,31), (1,0,47), (0,0,95), (5,1,1), (0,0,97), (1,0,49), (0,2,11),
  (2,0,25), (0,0,101), (1,1,17), (0,0,103), (3,0,13), (0,1,35), (1,0,53), (0,0,107), (2,3,1),
  (0,0,109), (1,0,55), (0,1,37), (4,0,7), (0,0,113), (1,1,19), (0,0,115), (2,0,29), (0,2,13),
  (1,0,59), (0,0,119), (3,1,5), (0,0,121), (1,0,61), (0,1,41), (2,0,31), (0,0,125), (1,2,7),
  (0,0,127), (7,0,1), (0,1,43), (1,0,65), (2,1,11), (1,0,67), (0,3,5), (3,0,17), (1,1,23),
  (2,0,35), (0,1,47), (1,0,71), (4,2,1), (1,0,73), (0,1,49), (2,0,37), (1,1,25), (3,0,19),
  (0,2,17), (1,0,77), (2,1,13), (1,0,79), (0,1,53), (5,0,5), (1,4,1), (2,0,41), (0,1,55),
  (1,0,83), (3,1,7), (1,0,85), (0,2,19), (2,0,43), (1,1,29), (4,0,11), (0,1,59), (1,0,89),
  (2,2,5), (1,0,91), (0,1,61), (3,0,23), (1,1,31), (2,0,47), (0,3,7), (1,0,95), (6,1,1),
  (1,0,97), (0,1,65), (2,0,49), (1,2,11), (3,0,25), (0,1,67), (1,0,101), (2,1,17), (1,0,103),
  (0,2,23), (4,0,13), (1,1,35), (2,0,53), (0,1,71), (1,0,107), (3,3,1), (1,0,109), (0,1,73),
  (2,0,55), (1,1,37), (5,0,7), (0,2,25), (1,0,113), (2,1,19), (1,0,115), (0,1,77), (3,0,29),
  (1,2,13), (2,0,59), (0,1,79), (1,0,119), (4,1,5), (1,0,121), (0,5,1), (2,0,61), (1,1,41),
  (3,0,31), (0,1,83), (1,0,125), (2,2,7), (1,0,127), (0,1,85), (8,0,1), (1,1,43), (2,0,65),
  (0,2,29), (1,0,131), (3,1,11), (1,0,133), (0,1,89), (2,0,67), (1,3,5), (4,0,17), (0,1,91),
  (1,0,137), (2,1,23), (1,0,139), (0,2,31), (3,0,35), (1,1,47), (2,0,71), (0,1,95), (1,0,143),
  (5,2,1), (1,0,145), (0,1,97), (2,0,73), (1,1,49), (3,0,37), (0,3,11), (1,0,149), (2,1,25),
  (1,0,151), (0,1,101), (4,0,19), (1,2,17), (2,0,77), (0,1,103), (1,0,155), (3,1,13), (1,0,157),
  (0,2,35), (2,0,79), (1,1,53), (6,0,5), (0,1,107), (1,0,161), (2,4,1), (1,0,163), (0,1,109),
  (3,0,41), (1,1,55), (2,0,83), (0,2,37), (1,0,167), (4,1,7), (1,0,169), (0,1,113), (2,0,85),
  (1,2,19), (3,0,43), (0,1,115), (1,0,173), (2,1,29), (1,0,175), (0,3,13), (5,0,11), (1,1,59),
  (2,0,89), (0,1,119), (1,0,179), (3,2,5), (1,0,181), (0,1,121), (2,0,91), (1,1,61), (4,0,23),
  (0,2,41), (1,0,185), (2,1,31), (1,0,187), (0,1,125), (3,0,47), (1,3,7), (2,0,95), (0,1,127),
  (1,0,191), (7,1,1)]

-- Bit j certifies Good (64*j). The quotient has 22 bits.
def table : ℕ := eval% practicalBits 6 4194303 seeds

set_option maxRecDepth 8000 in
private theorem table_ok : table = practicalBits 6 4194303 seeds := by decide +kernel

-- The decagonal polynomial permutes the classes mod 64. For each
-- class we need just the indices i, i+64, ..., i+127*64.
private def row (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => row i t ||| (table <<< (polygonal (i+64*t) / 64))

private def start (i : ℕ) := (13613214 + 63 - polygonal i % 64) / 64
private def check (i : ℕ) : Bool :=
  Nat.beq ((row i 128 ||| ((1 <<< start i)-1)) % (1 <<< 4194304)) ((1 <<< 4194304)-1)

-- Check four classes at a time to bound kernel memory use.
private def block (b : ℕ) : Prop := ∀ i : Fin 64, b ≤ i.val → i.val < b+4 → check i.val = true

private theorem block0 : block 0 := by unfold block; decide +kernel
private theorem block4 : block 4 := by unfold block; decide +kernel
private theorem block8 : block 8 := by unfold block; decide +kernel
private theorem block12 : block 12 := by unfold block; decide +kernel
private theorem block16 : block 16 := by unfold block; decide +kernel
private theorem block20 : block 20 := by unfold block; decide +kernel
private theorem block24 : block 24 := by unfold block; decide +kernel
private theorem block28 : block 28 := by unfold block; decide +kernel
private theorem block32 : block 32 := by unfold block; decide +kernel
private theorem block36 : block 36 := by unfold block; decide +kernel
private theorem block40 : block 40 := by unfold block; decide +kernel
private theorem block44 : block 44 := by unfold block; decide +kernel
private theorem block48 : block 48 := by unfold block; decide +kernel
private theorem block52 : block 52 := by unfold block; decide +kernel
private theorem block56 : block 56 := by unfold block; decide +kernel
private theorem block60 : block 60 := by unfold block; decide +kernel

private theorem checked (i : Fin 64) : check i.val = true := by
  by_cases h0 : i.val < 4
  · exact block0 i (by omega) h0
  by_cases h4 : i.val < 8
  · exact block4 i (by omega) h4
  by_cases h8 : i.val < 12
  · exact block8 i (by omega) h8
  by_cases h12 : i.val < 16
  · exact block12 i (by omega) h12
  by_cases h16 : i.val < 20
  · exact block16 i (by omega) h16
  by_cases h20 : i.val < 24
  · exact block20 i (by omega) h20
  by_cases h24 : i.val < 28
  · exact block24 i (by omega) h24
  by_cases h28 : i.val < 32
  · exact block28 i (by omega) h28
  by_cases h32 : i.val < 36
  · exact block32 i (by omega) h32
  by_cases h36 : i.val < 40
  · exact block36 i (by omega) h36
  by_cases h40 : i.val < 44
  · exact block40 i (by omega) h40
  by_cases h44 : i.val < 48
  · exact block44 i (by omega) h44
  by_cases h48 : i.val < 52
  · exact block48 i (by omega) h48
  by_cases h52 : i.val < 56
  · exact block52 i (by omega) h52
  by_cases h56 : i.val < 60
  · exact block56 i (by omega) h56
  exact block60 i (by omega) i.isLt

private theorem indices : ∀ r : Fin 64, ∃ i : Fin 64, polygonal i.val % 64 = r.val := by
  decide +kernel

private lemma row_sound {i j t : ℕ} (h : (row i t).testBit j = true) :
    ∃ m k, Good (64*m) ∧ m + polygonal k / 64 = j ∧ polygonal k % 64 = polygonal i % 64 := by
  induction t with
  | zero => simp [row] at h
  | succ t ih =>
    rw [row, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih h
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, table_ok] at h
    refine ⟨_, i+64*t, practical_sound h.2, Nat.sub_add_cancel h.1, ?_⟩
    have formula (k : ℕ) : polygonal k + 3*k = 4*k*k := by
      unfold polygonal
      rw [Nat.mul_sub_left_distrib, show k*(4*k) = 4*k*k by ring, Nat.mul_comm k 3]
      exact Nat.sub_add_cancel (by cases k <;> nlinarith)
    have eq : 4*(i+64*t)*(i+64*t) = 4*i*i + 64*(8*i*t+256*t*t) := by ring
    have h₁ := formula (i+64*t)
    rw [eq, ← formula i] at h₁
    omega

private lemma mask_hit {x L H i : ℕ} (hl : L ≤ i) (hh : i < H)
    (h : (x ||| ((1 <<< L)-1)) % (1 <<< H) = (1 <<< H)-1) : x.testBit i = true := by
  have ht := congrArg (fun z : ℕ => z.testBit i) h
  simpa only [Nat.one_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_or,
    Nat.testBit_two_pow_sub_one, decide_eq_true hh, decide_eq_false (not_lt.mpr hl),
    Bool.or_false, Bool.true_and] using ht

theorem bounded (n : ℕ) (lo : 13613214 ≤ n) (hi : n < 268435456) :
    ∃ k, polygonal k < n ∧ 64 ∣ n - polygonal k ∧ Gap (n - polygonal k) := by
  obtain ⟨i, he⟩ := indices ⟨n%64, by omega⟩
  change polygonal i.val % 64 = n%64 at he
  have hl : start i.val ≤ n/64 := by unfold start; omega
  have hh : n/64 < 4194304 := by omega
  obtain ⟨m,k,hm,hq,hr⟩ := row_sound (i := i.val) (t := 128)
    (mask_hit hl hh (Nat.beq_eq.mp (checked i)))
  have hp := hm.1
  have h : n - polygonal k = 64*m := by omega
  exact ⟨k, by omega, by rw [h]; exact dvd_mul_right _ _, by rw [h]; exact hm.gap⟩

-- The stronger requirement 128 ∣ m is impossible in general. Whenever
-- 2^a*q is a candidate here, the prime q itself witnesses a divisor gap.
private theorem obstruct (a q : ℕ) (hp : q.Prime) (hq : geom 2 a + 1 < q) :
    ¬ Gap (2^a*q) := by
  intro hg
  have h := hg q (Nat.mem_divisors.mpr ⟨dvd_mul_left q _,
    (Nat.mul_pos (by positivity) hp.pos).ne'⟩)
  have sub : (2^a*q).divisors.filter (fun e => e < q) ⊆ (2^a : ℕ).divisors := by
    intro e he
    obtain ⟨hd, lt⟩ := Finset.mem_filter.mp he
    have cop := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
      (Nat.pos_of_mem_divisors hd) lt)
    exact Nat.mem_divisors.mpr ⟨cop.symm.dvd_of_dvd_mul_right (Nat.dvd_of_mem_divisors hd),
      by positivity⟩
  have bound := Finset.sum_le_sum_of_subset (f := fun e => e) sub
  rw [Nat.sum_divisors_prime_pow Nat.prime_two, ← geom_eq] at bound
  omega

private theorem residue : ∀ i : Fin 128, polygonal i.val % 128 = 18 → i.val = 42 := by
  decide +kernel

theorem necessary (k : ℕ) (hl : polygonal k < 16655378)
    (hm : 128 ∣ 16655378 - polygonal k) : ¬ Gap (16655378 - polygonal k) := by
  have high : k < 2041 := by
    by_contra! h
    have := Nat.mul_le_mul h (show 4*2041-3 ≤ 4*k-3 by omega)
    unfold polygonal at hl
    omega
  have formula (i : ℕ) : polygonal i + 3*i = 4*i*i := by
    unfold polygonal
    rw [Nat.mul_sub_left_distrib, show i*(4*i) = 4*i*i by ring, Nat.mul_comm i 3]
    exact Nat.sub_add_cancel (by cases i <;> nlinarith)
  have he : polygonal (k%128) % 128 = 18 := by
    have eq : (4*k*k)%128 = (4*(k%128)*(k%128))%128 := by
      simp only [Nat.mul_mod, Nat.mod_mod]
    rw [← formula k, ← formula (k%128)] at eq
    omega
  have r : k%128 = 42 := residue ⟨_, Nat.mod_lt k (by decide)⟩ he
  have cases : ∀ t : Fin 16, ¬ Gap (16655378 - polygonal (128*t.val+42)) := by
    intro t
    fin_cases t
    · exact obstruct 8 65033 (by norm_num) (by decide)
    · exact obstruct 7 129221 (by norm_num) (by decide)
    · exact obstruct 10 15919 (by norm_num) (by decide)
    · exact obstruct 7 124459 (by norm_num) (by decide)
    · exact obstruct 8 60271 (by norm_num) (by decide)
    · exact obstruct 7 115601 (by norm_num) (by decide)
    · exact obstruct 9 27409 (by norm_num) (by decide)
    · exact obstruct 7 102647 (by norm_num) (by decide)
    · exact obstruct 8 47317 (by norm_num) (by decide)
    · exact obstruct 7 85597 (by norm_num) (by decide)
    · exact obstruct 11 4721 (by norm_num) (by decide)
    · exact obstruct 7 64451 (by norm_num) (by decide)
    · exact obstruct 8 26171 (by norm_num) (by decide)
    · exact obstruct 7 39209 (by norm_num) (by decide)
    · exact obstruct 9 6263 (by norm_num) (by decide)
    · exact obstruct 7 9871 (by norm_num) (by decide)
  have heq : k = 128*(k/128)+42 := by omega
  rw [heq]
  exact cases ⟨k/128, by omega⟩

end DecagonalCover

theorem OMA.solution : OMA.R_oeis_a373613_R1_H2_R1.H2 := by
  intro n hn
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hn
  obtain ⟨k,hk,_,hg⟩ := DecagonalCover.bounded n lo (by omega)
  unfold DecagonalCover.polygonal at hk
  have hsq : k*k ≤ n := (Nat.mul_le_mul_left k (by omega : k ≤ 4*k-3)).trans hk.le
  exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt.mpr hsq)), hk, hg⟩
