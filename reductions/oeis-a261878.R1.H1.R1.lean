import OMAReductions.R_oeis_a261878_R1

-- Reduction oeis-a261878.R1.H1.R1 of step oeis-a261878.R1.H1
-- Credit: @zepedroc

/-!
# Equal fractional parts of harmonic blocks: the small cases and the disjoint core

Cancel the overlap of the two intervals. What remains is a signed comparison of two
disjoint harmonic blocks `H a b` and `H c d` with `b < c`: either their difference or
their sum is an integer. Following the prime-isolation argument of P. Erdős and I. Niven,
*Some properties of partial sums of the harmonic series*, Bull. Amer. Math. Soc. 52 (1946),
248–251, Theorem 2 (with Bertrand's postulate), and a 2-adic maximum argument (as in
reductions/oeis-a261878.R1.lean), such a coincidence forces `d < 2c - 2` and a length bound.
When the earlier block ends at `b ≤ 7` the remaining cases are finite and are checked
exactly in the kernel; they give exactly the four listed collisions.

The two hypotheses are the disjoint cases with `b > 7`:
* `H1`, the difference `H c d - H a b` is never an integer;
* `H2`, the sum `H a b + H c d` of two blocks separated by a gap is never an integer.
`H2` is a case of Erdős Problem 288 (https://www.erdosproblems.com/288), which is open.
-/

namespace OMA.R_oeis_a261878_R1_H1_R1

open scoped BigOperators
open OMA.S_oeis_a261878 (H)

private lemma val_recip (p i : ℕ) [Fact p.Prime] :
    padicValRat p ((1 : ℚ) / i) = -(padicValNat p i : ℤ) := by
  rw [one_div, padicValRat.inv, padicValRat.of_nat]

private lemma val_sum_lower {p : ℕ} [Fact p.Prime] {m : ℤ} (hm : m ≤ 0)
    (S : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ i ∈ S, m ≤ padicValRat p (f i)) :
    m ≤ padicValRat p (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hm
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    by_cases hz : f i + ∑ x ∈ S, f x = 0
    · simpa [hz] using hm
    exact (le_min (hf i (Finset.mem_insert_self _ _))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))).trans
      (padicValRat.min_le_padicValRat_add hz)

private lemma H_pos {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : 0 < H a b := by
  refine Finset.sum_pos (fun i hi => ?_) (Finset.nonempty_Icc.mpr hab)
  have : 0 < i := ha.trans_le (Finset.mem_Icc.mp hi).1
  positivity

private lemma val_H_unique {p a b j : ℕ} [Fact p.Prime] (ha : 0 < a)
    (hj : j ∈ Finset.Icc a b)
    (hmax : ∀ i ∈ (Finset.Icc a b).erase j, padicValNat p i < padicValNat p j) :
    padicValRat p (H a b) = -(padicValNat p j : ℤ) := by
  unfold H
  rw [← Finset.add_sum_erase _ _ hj, ← val_recip]
  set R := (Finset.Icc a b).erase j
  by_cases hR : R.Nonempty
  · have hjpos : 0 < j := ha.trans_le (Finset.mem_Icc.mp hj).1
    have hpos : 0 < (1 : ℚ) / j := by positivity
    have hRpos : 0 < ∑ i ∈ R, (1 : ℚ) / i := by
      refine Finset.sum_pos (fun i hi => ?_) hR
      have : 0 < i := ha.trans_le (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hi)).1
      positivity
    refine padicValRat.add_eq_of_lt (by positivity) hpos.ne' hRpos.ne' ?_
    have hval : 0 < padicValNat p j := by
      obtain ⟨i, hi⟩ := hR
      exact Nat.zero_le _ |>.trans_lt (hmax i hi)
    rw [val_recip]
    have h := val_sum_lower (p := p) (m := -(padicValNat p j : ℤ) + 1)
      (by omega) R (fun i => (1 : ℚ) / i) (fun i hi => by rw [val_recip]; have := hmax i hi; omega)
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hR]

private lemma val_eq_of_int_shift {p : ℕ} [Fact p.Prime] {x y : ℚ} {z : ℤ}
    (hx : padicValRat p x < 0) (hy : y ≠ 0) (heq : x = y + z) :
    padicValRat p x = padicValRat p y := by
  have hz : 0 ≤ padicValRat p (z : ℚ) := by rw [padicValRat.of_int]; positivity
  rcases eq_or_ne z 0 with rfl | hz0
  · simp_all
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx
  have hzq : (z : ℚ) ≠ 0 := by exact_mod_cast hz0
  have hyval : padicValRat p y < 0 := by
    by_contra! h
    have := (le_min h hz).trans (padicValRat.min_le_padicValRat_add (p := p) (heq ▸ hx0))
    rw [← heq] at this
    omega
  rw [heq, padicValRat.add_eq_of_lt (by rwa [← heq]) hy hzq (hyval.trans_le hz)]

private lemma int_shift_of_fract_eq {x y : ℚ} (h : Int.fract x = Int.fract y) :
    ∃ z : ℤ, x = y + z := by
  use ⌊x⌋ - ⌊y⌋
  simp only [Int.fract] at h
  push_cast
  linarith

private lemma multiple_in_Icc {a q : ℕ} (hq : 0 < q) :
    ∃ i ∈ Finset.Icc a (a + q - 1), q ∣ i := by
  refine ⟨q * ((a + q - 1) / q), Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right _ _⟩
  · have := Nat.mod_add_div (a + q - 1) q
    have := Nat.mod_lt (a + q - 1) hq
    omega
  · exact Nat.mul_div_le _ _

private lemma dyadic_gap {x y e : ℕ} (hxy : x < y) (hx : x ≠ 0) (hy : y ≠ 0)
    (hex : padicValNat 2 x = e) (hey : padicValNat 2 y = e) :
    ∃ w, x < w ∧ w < y ∧ e < padicValNat 2 w := by
  let q := 2 ^ e
  have hdiv {u : ℕ} (hu : u ≠ 0) (he : padicValNat 2 u = e) :
      ∃ r, u = q * r ∧ r % 2 = 1 := by
    obtain ⟨r, hr⟩ := (padicValNat_dvd_iff_le (p := 2) hu).2 (show e ≤ padicValNat 2 u by omega)
    refine ⟨r, hr, ?_⟩
    by_contra! h
    obtain ⟨s, hs⟩ : 2 ∣ r := by omega
    have hd : 2 ^ (e + 1) ∣ u := ⟨s, by rw [hr, hs]; simp only [pow_succ, mul_assoc]⟩
    have := (padicValNat_dvd_iff_le (p := 2) hu).1 hd
    omega
  obtain ⟨r, hr, hro⟩ := hdiv hx hex
  obtain ⟨s, hs, hso⟩ := hdiv hy hey
  have hq : 0 < q := by positivity
  have hrs : r < s := by
    rw [hr, hs] at hxy
    exact lt_of_mul_lt_mul_left hxy (Nat.zero_le _)
  refine ⟨q * (r + 1), ?_, ?_, ?_⟩
  · rw [hr]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hq
  · rw [hs]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hq
  · apply (padicValNat_dvd_iff_le (p := 2) (n := e + 1)
      (show q * (r + 1) ≠ 0 by positivity)).1
    obtain ⟨w, hw⟩ : 2 ∣ r + 1 := by omega
    exact ⟨w, by rw [hw]; simp only [q, pow_succ, mul_assoc]⟩

private lemma exists_dyadic_max {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ j ∈ Finset.Icc a b,
      ∀ i ∈ (Finset.Icc a b).erase j, padicValNat 2 i < padicValNat 2 j := by
  obtain ⟨j, hj, hjmax⟩ :=
    Finset.exists_max_image (Finset.Icc a b) (padicValNat 2) (Finset.nonempty_Icc.mpr hab)
  refine ⟨j, hj, fun i hi => ?_⟩
  obtain ⟨hij, hi⟩ := Finset.mem_erase.mp hi
  have hi0 : i ≠ 0 := by have := Finset.mem_Icc.mp hi; omega
  have hj0 : j ≠ 0 := by have := Finset.mem_Icc.mp hj; omega
  by_contra! h
  have he : padicValNat 2 i = padicValNat 2 j := le_antisymm (hjmax i hi) h
  obtain ⟨w, hwmem, hw⟩ : ∃ w ∈ Finset.Icc a b, padicValNat 2 j < padicValNat 2 w := by
    rw [Finset.mem_Icc] at hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · obtain ⟨w, hw₁, hw₂, hw⟩ := dyadic_gap h hi0 hj0 he rfl
      exact ⟨w, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hw⟩
    · obtain ⟨w, hw₁, hw₂, hw⟩ := dyadic_gap h hj0 hi0 rfl he
      exact ⟨w, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hw⟩
  exact (not_lt_of_ge (hjmax w hwmem)) hw

private def signedH (plus : Bool) (a b : ℕ) : ℚ := if plus then -H a b else H a b

private lemma signedH_ne_zero (plus : Bool) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    signedH plus a b ≠ 0 := by
  cases plus <;> simpa [signedH] using (H_pos ha hab).ne'

private lemma val_signedH (p : ℕ) (plus : Bool) (a b : ℕ) :
    padicValRat p (signedH plus a b) = padicValRat p (H a b) := by
  cases plus <;> simp [signedH, padicValRat.neg]

private lemma length_lt_pow_of_shift {plus : Bool} {a b c d e : ℕ} {z : ℤ}
    (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d) (hb : b < 2 ^ e)
    (heq : signedH plus a b = H c d + z) : d + 1 - c < 2 ^ e := by
  by_contra! hlen
  obtain ⟨w, hw, hwd⟩ := multiple_in_Icc (a := c) (q := 2 ^ e) (by positivity)
  have hwmem : w ∈ Finset.Icc c d := by
    rw [Finset.mem_Icc] at hw ⊢
    omega
  obtain ⟨j, hj, hjmax⟩ := exists_dyadic_max hc hcd
  have hwj : padicValNat 2 w ≤ padicValNat 2 j := by
    by_cases h : w = j
    · simp [h]
    exact (hjmax w (Finset.mem_erase.mpr ⟨h, hwmem⟩)).le
  have hw0 : w ≠ 0 := by have := (Finset.mem_Icc.mp hw).1; omega
  have hej := ((padicValNat_dvd_iff_le (p := 2) hw0).1 hwd).trans hwj
  have he : 0 < e := by
    by_contra! h
    have : e = 0 := by omega
    simp [this] at hb
    omega
  have hleft : -(e : ℤ) + 1 ≤ padicValRat 2 (signedH plus a b) := by
    rw [val_signedH]
    refine val_sum_lower (by omega) _ _ (fun i hi => ?_)
    have hi0 : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
    have hn : ¬2 ^ e ∣ i := fun h => (Nat.not_le_of_lt ((Finset.mem_Icc.mp hi).2.trans_lt hb))
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) h)
    have hlt : padicValNat 2 i < e := lt_of_not_ge (fun h => hn ((padicValNat_dvd_iff_le hi0).2 h))
    rw [val_recip]
    omega
  have hright := val_H_unique hc hj hjmax
  have hrneg : padicValRat 2 (H c d) < 0 := by omega
  have hshift : H c d = signedH plus a b + (-z : ℤ) := by
    push_cast
    linarith
  have hval := val_eq_of_int_shift hrneg (signedH_ne_zero plus ha hab) hshift
  omega

-- The prime-isolation argument is from Erdős and Niven, Theorem 2.
private lemma end_lt_twice_start_of_shift {plus : Bool} {a b c d : ℕ} {z : ℤ}
    (ha : 0 < a) (hab : a ≤ b) (hbc : b < c)
    (heq : signedH plus a b = H c d + z) : d < 2 * c - 2 := by
  by_contra! hd
  have hhalf : d / 2 ≠ 0 := by omega
  obtain ⟨p, hp, hp₁, hp₂⟩ := Nat.exists_prime_lt_and_le_two_mul (d / 2) hhalf
  have hp_c : c ≤ p := by omega
  have hp_d : p ≤ d := by omega
  have hp_big : d < 2 * p := by omega
  let : Fact p.Prime := ⟨hp⟩
  have hleft : 0 ≤ padicValRat p (signedH plus a b) := by
    rw [val_signedH]
    refine val_sum_lower (by rfl) _ _ (fun i hi => ?_)
    have hi' := Finset.mem_Icc.mp hi
    have hn : ¬p ∣ i := fun h => by have := Nat.le_of_dvd (ha.trans_le hi'.1) h; omega
    rw [val_recip, padicValNat.eq_zero_of_not_dvd hn]
    norm_num
  have hright : padicValRat p (H c d) = -1 := by
    have huniq : ∀ i ∈ (Finset.Icc c d).erase p, padicValNat p i < padicValNat p p := by
      intro i hi
      obtain ⟨hne, hi⟩ := Finset.mem_erase.mp hi
      have hi' := Finset.mem_Icc.mp hi
      have hn : ¬ p ∣ i := by
        rintro ⟨k, rfl⟩
        rcases k with _ | k
        · simp at hi'
          omega
        rcases k with _ | k
        · simp at hne
        · have : 2 * p ≤ p * (k + 1 + 1) := by
            rw [mul_comm 2]
            exact Nat.mul_le_mul_left _ (by omega)
          omega
      rw [padicValNat.eq_zero_of_not_dvd hn, padicValNat_self]
      norm_num
    simpa [padicValNat_self] using val_H_unique (by omega) (Finset.mem_Icc.mpr ⟨hp_c, hp_d⟩) huniq
  have hshift : H c d = signedH plus a b + (-z : ℤ) := by
    push_cast
    linarith
  have hval := val_eq_of_int_shift (by omega : padicValRat p (H c d) < 0)
    (signedH_ne_zero plus ha hab) hshift
  omega

private lemma H_le_length_div_start {a b : ℕ} (ha : 0 < a) :
    H a b ≤ ((b + 1 - a : ℕ) : ℚ) / a := by
  calc
    H a b ≤ ∑ _i ∈ Finset.Icc a b, (1 : ℚ) / a := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      exact one_div_le_one_div_of_le (by exact_mod_cast ha)
        (by exact_mod_cast (Finset.mem_Icc.mp hi).1)
    _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul, div_eq_mul_inv]

private lemma H_ge_length_div_end {a b : ℕ} (ha : 0 < a) :
    ((b + 1 - a : ℕ) : ℚ) / b ≤ H a b := by
  calc
    _ = ∑ _i ∈ Finset.Icc a b, (1 : ℚ) / b := by
      simp [Nat.card_Icc, nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ H a b := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hi' := Finset.mem_Icc.mp hi
      have : 0 < i := ha.trans_le hi'.1
      exact one_div_le_one_div_of_le (by exact_mod_cast this) (by exact_mod_cast hi'.2)

private lemma fract_signedH_eq_of_shift {plus : Bool} {a b c d : ℕ} {z : ℤ}
    (ha : 0 < a) (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d)
    (heq : signedH plus a b = H c d + z) : Int.fract (signedH plus a b) = H c d := by
  rw [heq, Int.fract_add_intCast]
  apply Int.fract_eq_self.mpr
  refine ⟨(H_pos (by omega) hcd).le, (H_le_length_div_start (by omega)).trans_lt ?_⟩
  have := end_lt_twice_start_of_shift ha hab hbc heq
  apply (div_lt_one (by exact_mod_cast (show 0 < c by omega))).2
  exact_mod_cast (by omega : d + 1 - c < c)

private def segmentSum (a : ℕ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => segmentSum a n + (1 : ℚ) / (a + n : ℕ)

private lemma segment_eq_sum (a n : ℕ) :
    segmentSum a n = ∑ i ∈ Finset.Ico a (a + n), (1 : ℚ) / i := by
  induction n with
  | zero => simp [segmentSum]
  | succ n ih =>
    rw [segmentSum, ih, Nat.add_succ, Finset.sum_Ico_succ_top (by omega)]

private lemma segment_eq_H {a b : ℕ} (hab : a ≤ b) :
    segmentSum a (b + 1 - a) = H a b := by
  rw [segment_eq_sum, show a + (b + 1 - a) = b + 1 by omega]
  rfl

private def exceptions (plus : Bool) (a b c d : ℕ) : Prop :=
  match plus with
  | true => (a = 2 ∧ b = 3 ∧ c = 6 ∧ d = 6) ∨ (a = 3 ∧ b = 6 ∧ c = 20 ∧ d = 20)
  | false => a = 2 ∧ b = 4 ∧ c = 12 ∧ d = 12

private instance (plus : Bool) (a b c d : ℕ) : Decidable (exceptions plus a b c d) := by
  cases plus <;> unfold exceptions <;> infer_instance

private def checkEnd (b : ℕ) : Bool :=
  (List.range (b + 1)).all fun a =>
    if 2 ≤ a then
      [false, true].all fun plus =>
        let x := segmentSum a (b + 1 - a)
        let r := Int.fract (if plus then -x else x)
        (List.range 7).all fun k =>
          let n := k + 1
          let m := ⌊(n : ℚ) / r⌋₊
          (List.range n).all fun offset =>
            let c := m - offset
            if b < c ∧ segmentSum c n = r then decide (exceptions plus a b c (c + k)) else true
    else true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private lemma all_checked : (List.range 8).all checkEnd = true := by
  decide +kernel

private lemma small_first_of_shift {plus : Bool} {a b c d : ℕ} {z : ℤ}
    (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 7) (hbc : b < c) (hcd : c ≤ d)
    (heq : signedH plus a b = H c d + z) : exceptions plus a b c d := by
  let r := Int.fract (signedH plus a b)
  let n := d + 1 - c
  let m := ⌊(n : ℚ) / r⌋₊
  have heqr : r = H c d := fract_signedH_eq_of_shift (by omega) hab hbc hcd heq
  have hr : 0 < r := heqr ▸ H_pos (by omega) hcd
  have hn : n < 8 := length_lt_pow_of_shift (e := 3) (by omega) hab (by omega) hcd (by omega) heq
  have hcm : c ≤ m := by
    apply Nat.le_floor
    rw [le_div_iff₀ hr, mul_comm, ← le_div_iff₀ (show (0 : ℚ) < c by exact_mod_cast (show 0 < c by omega)), heqr]
    exact H_le_length_div_start (by omega)
  have hmd : m ≤ d := by
    apply Nat.floor_le_of_le
    rw [div_le_iff₀ hr, mul_comm, ← div_le_iff₀ (show (0 : ℚ) < d by exact_mod_cast (show 0 < d by omega)), heqr]
    exact H_ge_length_div_end (by omega)
  have h := List.all_eq_true.mp all_checked b (List.mem_range.mpr (by omega))
  unfold checkEnd at h
  have h := List.all_eq_true.mp h a (List.mem_range.mpr (by omega))
  simp only [ha, if_true, segment_eq_H hab] at h
  have h := List.all_eq_true.mp h plus (by cases plus <;> simp)
  change ((List.range 7).all _) = true at h
  have h := List.all_eq_true.mp h (d - c) (List.mem_range.mpr (by dsimp [n] at hn; omega))
  have hn' : d - c + 1 = n := by dsimp [n]; omega
  rw [hn'] at h
  change ((List.range n).all _) = true at h
  have h := List.all_eq_true.mp h (m - c) (List.mem_range.mpr (by dsimp [n]; omega))
  have hc' : m - (m - c) = c := by omega
  have hd' : c + (d - c) = d := by omega
  change (if b < m - (m - c) ∧ segmentSum (m - (m - c)) n = r then
    decide (exceptions plus a b (m - (m - c)) (m - (m - c) + (d - c))) else true) = true at h
  rw [hc', hd', show segmentSum c n = r by rw [heqr]; exact segment_eq_H hcd,
    if_pos ⟨hbc, rfl⟩] at h
  exact of_decide_eq_true h

-- Adapted from H_split in reductions/oeis-a261878.R1.lean.
private lemma H_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    H a c = H a b + H (b + 1) c := by
  have hdisj : Disjoint (Finset.Icc a b) (Finset.Icc (b + 1) c) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    simp only [Finset.mem_Icc] at hi hj
    omega
  have hunion : Finset.Icc a c = Finset.Icc a b ∪ Finset.Icc (b + 1) c := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  simp only [OMA.S_oeis_a261878.H, hunion, Finset.sum_union hdisj]

private lemma cancel_nested {j k s t : ℕ} (hjs : j < s) (hst : s ≤ t) (htk : t ≤ k) :
    H j k - H s t = H j (s - 1) + H (t + 1) k := by
  have h₁ := H_split (a := j) (b := s - 1) (c := k) (by omega) (by omega)
  rw [show s - 1 + 1 = s by omega, H_split hst htk] at h₁
  linarith

private lemma cancel_overlap {j k s t : ℕ} (hjs : j < s) (hsk : s ≤ k) (hkt : k ≤ t) :
    H j k - H s t = H j (s - 1) - H (k + 1) t := by
  have h₁ := H_split (a := j) (b := s - 1) (c := k) (by omega) (by omega)
  rw [show s - 1 + 1 = s by omega] at h₁
  have h₂ := H_split hsk hkt
  linarith

private lemma fract_eq_of_int_shift {x y : ℚ} {z : ℤ} (h : x = y + z) :
    Int.fract x = Int.fract y := by rw [h, Int.fract_add_intCast]

/-- The four index pairs listed in H1. -/
private def Collisions (j k s t : ℕ) : Prop :=
  ((j, k) = (2, 6) ∧ (s, t) = (4, 5)) ∨ ((j, k) = (2, 4) ∧ (s, t) = (12, 12)) ∨
    ((j, k) = (2, 11) ∧ (s, t) = (5, 12)) ∨ ((j, k) = (3, 20) ∧ (s, t) = (7, 19))

-- Comparisons reduce to signed sums of disjoint intervals after canceling their intersection.
private lemma classify_of_disjoint {P : ℕ → Prop}
    (hclassify : ∀ (plus : Bool) (a b c d : ℕ) (z : ℤ),
      2 ≤ a → a ≤ b → b < c → c ≤ d → (plus = true → b + 1 < c) → P b →
        signedH plus a b = H c d + z → exceptions plus a b c d)
    {j k s t : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k) (hst : s ≤ t) (hjs : j < s) (hkt : k ≠ t)
    (hP : P (min k (s - 1)))
    (hfr : Int.fract (H j k) = Int.fract (H s t)) : Collisions j k s t := by
  obtain ⟨z, hz⟩ := int_shift_of_fract_eq hfr
  rcases lt_or_gt_of_ne hkt with h | h
  · by_cases hks : k < s
    · have hresult := hclassify false j k s t z hj hjk hks hst (by simp)
        (by simpa [Nat.min_eq_left (show k ≤ s - 1 by omega)] using hP) hz
      change j = 2 ∧ k = 4 ∧ s = 12 ∧ t = 12 at hresult
      rcases hresult with ⟨rfl, rfl, rfl, rfl⟩
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · have hdiff := cancel_overlap hjs (by omega) h.le
      have heq : signedH false j (s - 1) = H (k + 1) t + z := by
        change H j (s - 1) = _
        linarith
      have hresult := hclassify false j (s - 1) (k + 1) t z hj (by omega) (by omega)
        (by omega) (by simp) (by simpa [Nat.min_eq_right (show s - 1 ≤ k by omega)] using hP) heq
      change j = 2 ∧ s - 1 = 4 ∧ k + 1 = 12 ∧ t = 12 at hresult
      unfold Collisions
      exact Or.inr (Or.inr (Or.inl (by simp only [Prod.mk.injEq]; omega)))
  · have hdiff := cancel_nested hjs hst h.le
    have heq : signedH true j (s - 1) = H (t + 1) k + (-z : ℤ) := by
      change -H j (s - 1) = _
      push_cast
      linarith
    have hresult := hclassify true j (s - 1) (t + 1) k (-z) hj (by omega) (by omega)
      (by omega) (by omega) (by simpa [Nat.min_eq_right (show s - 1 ≤ k by omega)] using hP) heq
    change (j = 2 ∧ s - 1 = 3 ∧ t + 1 = 6 ∧ k = 6) ∨
      (j = 3 ∧ s - 1 = 6 ∧ t + 1 = 20 ∧ k = 20) at hresult
    unfold Collisions
    simp only [Prod.mk.injEq]
    omega

/-- Disjoint blocks with the earlier block ending after 7 never differ by an integer. -/
def H1 : Prop :=
  ∀ a b c d : ℕ, 2 ≤ a → a ≤ b → 7 < b → b < c → c ≤ d →
    Int.fract (OMA.S_oeis_a261878.H a b) ≠ Int.fract (OMA.S_oeis_a261878.H c d)

/-- Separated blocks with the earlier block ending after 7 never sum to an integer
(a case of Erdős Problem 288). -/
def H2 : Prop :=
  ∀ a b c d : ℕ, 2 ≤ a → a ≤ b → 7 < b → b + 1 < c → c ≤ d →
    Int.fract (-OMA.S_oeis_a261878.H a b) ≠ Int.fract (OMA.S_oeis_a261878.H c d)

/-- Classification when the first interval left after cancellation ends at or before 7. -/
theorem bounded_first {j k s t : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k) (hst : s ≤ t)
    (hjs : j < s) (hkt : k ≠ t) (hb : min k (s - 1) ≤ 7)
    (hfr : Int.fract (H j k) = Int.fract (H s t)) : Collisions j k s t := by
  refine classify_of_disjoint (P := fun b => b ≤ 7) ?_ hj hjk hst hjs hkt hb hfr
  intro plus a b c d z ha hab hbc hcd _ hb' hshift
  exact small_first_of_shift ha hab hb' hbc hcd hshift

/-- Both signs of the disjoint problem have a bound on the later endpoint and length. -/
theorem disjoint_bounds {a b c d e : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d)
    (hb : b < 2 ^ e) (h : Int.fract (H a b) = Int.fract (H c d) ∨
      Int.fract (-H a b) = Int.fract (H c d)) :
    d < 2 * c - 2 ∧ d + 1 - c < 2 ^ e := by
  have bounds (plus : Bool) {z : ℤ} (hz : signedH plus a b = H c d + z) :
      d < 2 * c - 2 ∧ d + 1 - c < 2 ^ e :=
    ⟨end_lt_twice_start_of_shift (by omega) hab hbc hz,
      length_lt_pow_of_shift (by omega) hab (by omega) hcd hb hz⟩
  rcases h with h | h <;> obtain ⟨z, hz⟩ := int_shift_of_fract_eq h
  · exact bounds false hz
  · exact bounds true hz

theorem main : H1 → H2 → OMA.R_oeis_a261878_R1.H1 := by
  intro hdiff hsum j k s t hj hjk _ hst hjs hkt hfr
  refine classify_of_disjoint (P := fun _ => True) ?_ hj hjk hst hjs hkt trivial hfr
  intro plus a b c d z ha hab hbc hcd hgap _ hshift
  by_cases hsmall : b ≤ 7
  · exact small_first_of_shift ha hab hsmall hbc hcd hshift
  have hfr' := fract_eq_of_int_shift hshift
  cases plus
  · exact (hdiff a b c d ha hab (by omega) hbc hcd hfr').elim
  · exact (hsum a b c d ha hab (by omega) (hgap rfl) hcd hfr').elim

end OMA.R_oeis_a261878_R1_H1_R1
