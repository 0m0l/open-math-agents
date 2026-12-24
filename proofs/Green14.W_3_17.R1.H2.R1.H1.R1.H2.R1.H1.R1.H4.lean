import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Source: proofs/Green14.W_3_17.R2.H3.R1.H1.R1.H2.R1.H1.R1.H4.lean by @bigdegenenergy
-- (commit fa20e909a38563d9a991f6b1a3fbeb0690342ee0)

/-!
Branching certificate for `Green14.W_3_17.R2.H3.R1.H1.R1.H2.R1.H1.R1.H4`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 16) * d < N ∧
    ∀ t : Fin 17, t.val ≤ (if b then 2 else 16) → c (a + t.val * d) = b
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (560 * 2 ^ (n + 1)) = 2 ^ (560 * 2 ^ n) * 2 ^ (560 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 560 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 560 n = 560 * 2 ^ n := by
  change 560 <<< n = 560 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 560) : tiles n m < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (560 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 560 * (2 ^ n * 2) = 560 * 2 ^ n + 560 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 560) (hj : j < 2 ^ n) (hx : x < 560) :
    Bit (tiles n m) (560 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 560 * j + x < 560 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 560 * 2 ^ n ≤ 560 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (560 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 560 * j + x - 560 * 2 ^ n = 560 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (560 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 560 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 279) : low N < 2 ^ 560 := by
  change (1 <<< N) - 1 < 2 ^ 560
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 279 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 279 < 2 ^ 560 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 279) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 279) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (560 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 560 * j + x - k = 560 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (560 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 279) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17) :
    Need N c j d 17 (shR1 (tiles g (low N)) (16 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)
lemma need_right {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 279) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 281) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
lemma need_one {N c j d s} (hs : Need N c j d 1 s) : Fact N c true j s := by
  intro x hx h
  obtain ⟨_, t, ht, hct⟩ := hs x hx h
  have ht0 : t = 0 := by omega
  simpa [ht0] using hct
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let b16 := Nat.land b8 (shR1 M d8 b8)
  let st17 := shR1 M d16 M
  let f1 := shL1 M d16 (Nat.land st17 b16)
  let st16 := Nat.land st17 (shR1 M d16 b)
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor f1 (Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b)))
lemma force15_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let b16 := Nat.land b8 (shR1 M (8 * d) b8)
  let st17 := shR1 M (16 * d) M
  let st16 := Nat.land st17 (shR1 M (16 * d) b)
  let st8 := Nat.lor (Nat.land st16 (shR1 M (8 * d) b8)) (shL1 M (8 * d) (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M (4 * d) b4)) (shL1 M (4 * d) (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M (2 * d) b2)) (shL1 M (2 * d) (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have hr16 : Run N c j d 16 b16 :=
    run_join hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 hr8 hr8
  have h17 : Need N c j d 17 st17 := st15_need hN hj hn hd hd'
  have hm17 : Masked N g st17 := masked_shR1 hN
  have h1 : Need N c j d 1 (shL1 M (16 * d) (Nat.land st17 b16)) :=
    need_right hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hm17 h17 hr16
  have h16 : Need N c j d 16 st16 :=
    need_left hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hmb h17 hr1
  have hm16 : Masked N g st16 := masked_and_left hm17
  have h8 : Need N c j d 8 st8 := need_or
    (need_left hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h16 hr8)
    (need_right hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hm16 h16 hr8)
  have hm8 : Masked N g st8 := masked_or (masked_and_left hm16) (masked_shL1 hN)
  have h4 : Need N c j d 4 st4 := need_or
    (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
    (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4)
  have hm4 : Masked N g st4 := masked_or (masked_and_left hm8) (masked_shL1 hN)
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or (need_one h1) (force2_ok hN hj (by omega) hm2 hmb h2 fb)
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let u16 := Nat.lor (Nat.land u8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 u8))
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let r := Nat.lor (Nat.land t16 (shR1 M d16 b)) (Nat.land u16 (shR1 M d16 u))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u (Nat.lor m8 (shL1 M d16 r))
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 139 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 17 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (560 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 279) < 2 ^ (560 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (560 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (560 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 279)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 279)) (560 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 279) + tiles n (Nat.shiftLeft 1 279) * 2 ^ (560 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 279)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (560 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (560 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (560 * 2 ^ n)) * 2 ^ (560 * 2 ^ n) := by
  set S := 560 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 279) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 560) (hx : x < 2 ^ (560 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 279) := by
      have : 1 ≤ Nat.shiftLeft 1 279 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 279)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 560 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hle : S ≤ 560 * j + y := by omega
      have hle2 : S ≤ 560 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + y - S = 560 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + z - S = 560 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 279 < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 560 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 279, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega
lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 279 →
    (Bit (Nat.sub (Nat.shiftLeft h 279) h) (560 * j + x) ↔ Bit h (560 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 279) 1 = low 279 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 560 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (560 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (560 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 560 * 2 ^ n - 560 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 279 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 279 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 279 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 279 ≤ tiles n 1 * 2 ^ 279 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 279) h =
        Nat.sub (Nat.shiftLeft h1 279) h1 + Nat.sub (Nat.shiftLeft h2 279) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 279 = Nat.shiftLeft h1 279 + Nat.shiftLeft h2 279 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
            ← shl_eq h1 279, ← shl_eq h2 279]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 279) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 560 * j + x < S := by omega
      have h0ltS : 560 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (560 * j) ↔ Bit h1 (560 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hleS : S ≤ 560 * j + x := by omega
      have h0leS : S ≤ 560 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 279) h2) (560 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 560 * j + x - S = 560 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (560 * j) ↔ Bit h2 (560 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (560 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 560 * j - S = 560 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)
lemma pickMask_props {N g : Nat} (hN : N ≤ 279) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (560 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (560 * j)
  · have hf_y : Bit full2 (560 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (560 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (560 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + y) = true from hmy, show full2.testBit (560 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (560 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + z) = true from hmz, show full2.testBit (560 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 512, ¬ Bit m2 (560 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 9 m2 (560 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 560 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 279) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (560 * 2 ^ g)) (h2lt : s.2 < 2 ^ (560 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 560 * 2 ^ g
  have hoff : Nat.shiftLeft 560 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 560 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 560 * k := Nat.mul_le_mul_left 560 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 560 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 560 * k + x - off = 560 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)
structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := Nat.land (Nat.shiftRight code 1) 511
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 560 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := Nat.land (Nat.shiftRight code 1) 511
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 560 z.size))
    let off0 := Nat.shiftLeft 560 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 560 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 560 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 279) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 N g r0 r1 r2 r3 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject3 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (560 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 560 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 560 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 560 (g + 2)))
  have ha0 : Bit active0 (560 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (560 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (560 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (560 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (560 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (560 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 560 := lt_of_lt_of_le (by simpa using hx512 : x < 512) (by decide)
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_512 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))


lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 279 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 279 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 279 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 279 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 279 s :=
  branch p h1 h2

/-- Closed for colourings with the prescribed cells `l` whose first `m` reflected pairs disagree. -/
def ClosedP (m : Nat) (l : List (Nat × Bool)) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal 279 c → (∀ q ∈ l, c q.1 = q.2) →
    (∀ j : Nat, j < m → c (128 + j) ≠ c (150 - j)) →
    Fact 279 c true 0 s.1 → Fact 279 c false 0 s.2 → False
lemma up {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (h : ClosedState 279 s) : ClosedP m l s :=
  fun c hn _ _ fr fb => h c hn fr fb
lemma vacT {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (hq : (p, true) ∈ l := by decide) (hp : p < 279 := by decide)
    (hb : s.2.testBit p = true := by decide +kernel) : ClosedP m l s := by
  intro c _ hl _ _ fb
  have h1 : c p = true := hl _ hq
  have h2 : c p = false := fb p hp (by simpa [AtBit, Bit] using hb)
  simp [h1] at h2
lemma vacF {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (hq : (p, false) ∈ l := by decide) (hp : p < 279 := by decide)
    (hb : s.1.testBit p = true := by decide +kernel) : ClosedP m l s := by
  intro c _ hl _ fr _
  have h1 : c p = false := hl _ hq
  have h2 : c p = true := fr p hp (by simpa [AtBit, Bit] using hb)
  simp [h1] at h2
lemma one_bit {p x : Nat} (h : Bit (Nat.shiftLeft 1 p) x) : x = p := by
  obtain ⟨hle, hb1⟩ := bit_up.mp h
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  omega
lemma fact_bit {c : Nat → Bool} {v : Bool} {a p : Nat} (ha : Fact 279 c v 0 a) (hp : c p = v) :
    Fact 279 c v 0 (Nat.lor a (Nat.shiftLeft 1 p)) := by
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact ha x hx h
  · have hxp : x = p := one_bit (by simpa using h)
    rw [hxp]; exact hp
lemma pb {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (j : Nat)
    (h1 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 (128 + j)), Nat.lor s.2 (Nat.shiftLeft 1 (150 - j))))
    (h2 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 (150 - j)), Nat.lor s.2 (Nat.shiftLeft 1 (128 + j))))
    (hj : j < m := by decide) : ClosedP m l s := by
  intro c hn hq hne fr fb
  have hd := hne j hj
  cases hl : c (128 + j) with
  | true =>
    have hr : c (150 - j) = false := by cases hr : c (150 - j) <;> simp_all
    exact h1 c hn hq hne (fact_bit fr hl) (fact_bit fb hr)
  | false =>
    have hr : c (150 - j) = true := by cases hr : c (150 - j) <;> simp_all
    exact h2 c hn hq hne (fact_bit fr hr) (fact_bit fb hl)
lemma brp {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedP m l (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) : ClosedP m l s := by
  intro c hn hq hne fr fb
  cases hl : c p with
  | true => exact h1 c hn hq hne (fact_bit fr hl) fb
  | false => exact h2 c hn hq hne fr (fact_bit fb hl)
lemma fact_zero {c : Nat → Bool} {v : Bool} : Fact 279 c v 0 0 := by
  intro x _ h
  simp [AtBit, Bit] at h
lemma not_goal {c : Nat → Bool}
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal 279 c := by
  rintro ⟨b, a, d, hd, hbd, hap⟩
  refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
  cases b <;> simp at ht <;> omega

/-- Root state for a red first agreement at pair `k` with `c 128` red. -/
def rootT (k : Nat) : Nat × Nat :=
  (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 (128 + k))) (Nat.shiftLeft 1 (150 - k)),
    Nat.lor 0 (Nat.shiftLeft 1 150))
/-- Root state for a blue first agreement at pair `k` with `c 128` red. -/
def rootF (k : Nat) : Nat × Nat :=
  (Nat.lor 0 (Nat.shiftLeft 1 128),
    Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 150)) (Nat.shiftLeft 1 (128 + k))) (Nat.shiftLeft 1 (150 - k)))
lemma right_blue {c : Nat → Bool} {k : Nat} (hk : 0 < k) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) : c 150 = false := by
  have h := hne 0 hk
  simp only [Nat.add_zero, Nat.sub_zero, h0] at h
  cases hr : c 150 <;> simp_all
lemma useT {k : Nat} {l : List (Nat × Bool)} (hk : 0 < k) (hcl : ClosedP k l (rootT k)) {c : Nat → Bool}
    (hq : ∀ q ∈ l, c q.1 = q.2)
    (hl : c (128 + k) = true) (hs : c (128 + k) = c (150 - k)) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) (hn : ¬ Goal 279 c) : False := by
  have f1 : Fact 279 c true 0 (rootT k).1 := by
    dsimp only [rootT]
    exact fact_bit (fact_bit (fact_bit fact_zero h0) hl) (hs ▸ hl)
  have f2 : Fact 279 c false 0 (rootT k).2 := by
    dsimp only [rootT]
    exact fact_bit fact_zero (right_blue hk h0 hne)
  exact hcl c hn hq hne f1 f2
lemma useF {k : Nat} {l : List (Nat × Bool)} (hk : 0 < k) (hcl : ClosedP k l (rootF k)) {c : Nat → Bool}
    (hq : ∀ q ∈ l, c q.1 = q.2)
    (hl : c (128 + k) = false) (hs : c (128 + k) = c (150 - k)) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) (hn : ¬ Goal 279 c) : False := by
  have f1 : Fact 279 c true 0 (rootF k).1 := by
    dsimp only [rootF]
    exact fact_bit fact_zero h0
  have f2 : Fact 279 c false 0 (rootF k).2 := by
    dsimp only [rootF]
    exact fact_bit (fact_bit (fact_bit fact_zero (right_blue hk h0 hne)) hl) (hs ▸ hl)
  exact hcl c hn hq hne f1 f2

set_option maxHeartbeats 0 in
theorem closedS : ClosedP 5 [(129, false), (130, false)] (rootF 5) :=
(pb 1
(vacF 129)
(pb 2
(vacF 130)
(pb 3
(pb 4
(up (br 110
(br 161
(br 158
(k 9 19 0x2a663cb186d5575dc32aa997731eb78618d8989654d29b55ad8104bd633d4c0837ebb98636d570f52f56d036cbbaae3065dcc4b02da85ad8169458c6f85eb4a34d8f0c31811814fc9315716e428abb1e12a19211261a4222eab869b1e57b2ab082ed450c328a4a8558b718623440840858cc3255ad6941c43a85085b982325a5604ab8234fd2845ad6f12a116254af30c51c1c46495e8b83488d0c3324324bb27c0cb9bea39872de6195609530c214c92dc37e66cd693e5bcdb037c8d34a619c5624f518916b2ec7a885040b1227622464989254204850b511660b4a5e87f8b70ff18640830dad1990852dc61b8a5082848133436c6185d10a4a84a85ddad3f41b65586d8812ec25c950d99d61d6e296e429921b630c36c37cc31b4c104ec715b31914bcd88c13ac6990a5e8c08285b3665895956916d1a5604302639fe099139564c09ea102a298616a11a5145a8c130d693c42ee0c31567e8b517a32ad8adeb282d4b19ea2deb28bd5b458d8d16161c16a35a714a11927a87a97a1935dcb7acab4a820b798908b5b4c797ad286943f4304eb66469462d992841613ada52f4c48c7b62b78d296d31e2de1764bb226253f19702dc85142ccb220c33f58b0b563d630cd18b5bcd88324eb18b17a61b4a2dec88ccb1237d695940b5624eb17758cc3a761910db0a130d99362b2aae31a4fcab8d29570ccb16b79b159415627c27c558e2618c183888d30cbb0c715612a6b4b2976648b518b2c64fcc69872de5b8bd5a42ca6946fad2c485a9b905eb8ab48e08bd6342f417ae08a94e42f464ad2d286d899192cc8b49576841a64c8a96256d3d55f)
(br 142
(k 8 15 0x63c4b8c11467f8ca9971fd631450d294664c66aca9f8caade55c14628a28cff58c2da654a29612bc45ade15e3344baae618b781464a95eb094534c31ab08b3a8a564bb1952da0b55b46544fcc7946b28655632deb0b22276cf836c5b84bb1e2ecc9a8a1feb198156428ab78619592bd210b08ccacab78d28db4fd833ac25e30c5b98f58c51855d9536c30d671ab1570932ee624c198ace8ce8908be335c50d563427c37c908d224263cbd051a4257b6a09f1b6ab84f98f24c3345acc792a2d663c5ba4257b2ab085cc37d3b58cab8c88df59c0a347c9dac6242abb9a0b72ce1466fbaadaa8ac38c09570c085ea42664c51aab68b79810abac26ab1a1be55c32266ac62a660c645b1356b784bd6f19a37d990cd3561beb3b02b2858c2f56d1655bceb0c73342f52169458c58c8d5655f057ade5c417aeaada16f14a354db63541)
(br 162
(k 9 17 0xff17b3442a6c882bcc359d6d0a33222ec66cff055b222ecd505293b644c35c464431ed2993176979b639a644bb0a71766dac61b6b69aa0db4bc1b63565198eb39fe2ee35e979672665ecc31b55ac66d575c46dc6fcd5b225c55313f1aa2ec355670c716f385911fe32261864d67063863b262ecd294ac88caade6d8d796f0d5ac65bcc30ab0bd986d294618e30cbb0bb34a146655631955bcdb4bd6503dda56dc5dd63177186cf97b0db66425c5db2a051b4a6d858d952ecbd86db260bb18e25d6330d2f0c99b6c78355c10c3234116274c7b3a7086ab2a578305a50c3644b28e2b320c791a758c318ece8d2993654ff56573037d6763c59c6fad664425e2f81ea97ac655cdb16f1be4bcc30eb1b61aa36d911be3dd3b05da763d43d5530f55bcb71990d30df30d9116d3b4644b716f36c4ec578c30af186c68c9b2ae08768db0f130c30cdf6d5675c587025c7585b9762bcb79860b75cc5cd9331d2f13b2d65dca99ee17758c8f89f15e469952f667c6f9862e232eb98b999d5dcff063b26708ce8b88c34ec6f4d2aee6aab20971e2774ca8409be5bcc30d32de708518c33fc3d4564bbb3a18637d3b3556708f93b62c4ec8f8d099537e5db0e1874ec8fb2632a32a5d8979aab98b89952d6b79b60c764cd2875b161d6cb9591731932f697b3a1565cd6f051916c884fcbb1be5bcf7058d8b774db59569)
(br 178
(br 185
(k 8 13 0x3acc931e3fc30c60cb70eb3fdab1cb25e0ff4bdad0b531a6886986d9d6c783352f6659518f32a31ed8aa6b78618b7b0636c2ee3565bd83674b6b323323326d96f3dc33acc99356539183066b2a34a979561b33dcbb05bb2a7586c43fcc731a3ad9536c36ca3064d952ac5186497614675831ed29466543fd9336d6d4fc13b2dc3f45a9267b85b9d631e16eac9a60c76acc88d599a618cc9b618d1ee6d8d31916945a836d2f5bc36c619b13342de6d8f72b21fa97976ca8978c90c719a7f89798631e4bcdb28d631b5045b22cc865c8b0c9764851aa081324fd19a305b56b465d8d1912b2504bb87ba5ece8645955bc6cc0f736c63a5e1923fd7764c6242d42dc61902102648e23542d4c16946942b28faee34a979761a54bc6fd8b5bc22ccd73569)
(k 9 16 0x4687588d197312644b6b4a6c5630eb1bec68cc8b6b1e191332d9b06624d8836d8931eb198d4fcc081913359975d570cb99160436c36d8155d530db18118f6656d0cc9b1324c78c69fe46ade17634c4e4c3030ceb18131d831a60619d6c19764a855cb798634c30cbb3341d6b786256331d2f6ac1165bc36d1b0c9ade37c3fc8b25c366abb8a176bbbc21b68dbba4285c4c90a136c3245091b2ac5a9fa192284c3097b266dcd2845ade16a4b8c31be6a8db8d6897992c9881081334204df15725c2f4124951aa618b78970cd30cac9163228db3a3265c41aad28dbb1a1ee45b3ac48634d28cd5dc334c98625636dc6f9a562c0ba4a8b51aac885084b9891aa30c95189205970c69a504a986cb98218662c7b8df0b52ecd512f1eec4bee326174ce84fda532637cd506d9aab78ae19758c3549d91755caf96f22c23630c68b1a69446c37cb79861a2254c10d9b5a3026cc950ff2d5b165c4bc28c97b2e2de65cf719760d8911b15930c3dd8913f60da31c5cd0ff27e0a33241b66092a2d435e5d8972f4f70bd9b75dc2f5931be3029fb063025dc64d836b4664de993302695590bd09b1dd33a5e90a3aa3245dda52541e4b56442f61b630c0b65b9760bb5ec9f04996e63b5e2f655b4a2c64b83acb71262ec62c3258325c578c58c58e251863956db82ec638db6bc5dcab64d2f0c308509f2341b48909f10a64895171205dd0e11fe30c4091666b6ab48d886c57165436ec18c1b265bd690c1ade8d860c4bc7baee5bd69322cc834c9518e36c5e864d9d5a45a45097637d8d0b7b5a1be1ab60d9d66428d8d4e40eb62d2f12f5b4316979462ee7b86db1a3aa3545c428d993f416eb7b626359158d41))
(k 9 17 0x6484f95634c5d86695736c76830ced0ed6043b5570c71da2dc5d8d30fd182242499868f87690a13232a7095e08128c61861ace5e96a05da5e638b095e16331d1f1591eeab84e8851562dc55cc11732ecdb1a22f4d50c91632be5a51f3325c4908c3890abe5a58104998e334908146b1853a4232ab7b4e4e4db15e19a45ae62a61b6b991f15e5485c4c324237a384db55c2dea98d2826c7b214a32f4c505589d35416f275211464bcc30a936c1b6428a31526482d43dd895cc428b1b0e18927d5f0db16f2ae648c3674156af8db4e42344e8469566a8518af13e2f45581d4c30ab3549d16ab48d60bd31c2345e8408b51c428cac93219f57c498b74e4c30a90c72f4558619467685189d1952a46184f85d2ec5582ad392f42f49936c13a5d85d98e18e5b81b4972f4d52245dc9789796e12f58cdb0b75ac30e619e255ca38abaee8f8578ac986cf93f2de58c0db2dc25cc358d2f1811ee146abaa6b982dd631b6a080ea6193a334274db08d324234b70891aa5e8b55a413e638c31761b65489796a1561562d44f9866685a49705d2d45596eaf90602d2af8e62de4cd772ac1125b9766385d8ed37c5ecab93317609f1e56706391230e4f86f90290859cdf16a2bc5d90e18e978ab8b9ab21beb392f28c2044389f3342ae4f8ac99f2c68f8cd9be2acb7916618408a39162bc49848440986334ab0812dc3dc564c32f4d32b416e1b69786f986b185651718131260d47192b482ad6f54c2b2b49e20d525eb18c1ab2d28cf8186a3ad26f92f31e1b6c3b360b7a5eb1a820d317637cc58b75640bd36c649d62d58305bade97815a409863246d8a93342b4c48bd4855f26cf5)))))
(br 179
(br 162
(br 182
(k 9 17 0x17d0f736c7f851858d7d2a4e11393b418ac287095a12f5f4a90be8c31da56902dc8c285d89716a34d8f354384b7afa5b8c99fe2826789c99336c4cc8993e1dd64c69b362dea987689990f2debe986372326b49713220dc8e2c2a826ab561fe15a19f5f4a95043fca093e4bc18a708cf5dc5f4608a31be314c304c90e274c78d13559d054cd566c0ad54ca31b309366cd333c1522fd9b1826d8a98628c6ae237cbd99166cc30304c5aa61a654c664d563c61a1e37e0e12b461aa6c8b720bf12627d6b31ec3833cd30272678d2384d366c1a615a56c4f99737d6b2de24237cb599e15a15a6f89d16a8b986beaae0b718f15a708c79aa36cd30d333636dc30d9b0a05a90ee19b317619d70ca0947275e717d0ad51cdf242618cd94116e36c7f92f2ee3363366998763d93097b1e3924bc4bde35f5630a31b610ecd819e518db64d410d0b26b485bb221be504b499130d5347c05b93a16e1be4095a1326986996abe89c86f8a317634cad234c30b71322fa5a8186102699be5bd7d2b4cf05d0618992757d36c1c95f4ad0c361ced06893a2dc568d3354f50c305683b83b835b8228cfd0456742d4b7264629863fd7d069afa2dc5489c82b4d35f4628d2678372bea7213ace9c209316e4bcbb8c88cc95d6754712f2ee608c530c33a3d46e4ce9e2618d35ac27c44c5193234c548c533c30c628cf1a6708d99933fc8d0970cb64c4cc4997628e24c1bcbb89321c5b8dcad630a2d6ae9711e4c30a38931475748d1872dd130359325ac2646d11a31cd3354af1711d56a42143545f4cf1864c830d6b0df6e42d6c98c361cc1070a725ab323aa0c32659964428cbe82359961cc88b534565)
(br 126
(k 9 15 0xb7224d510e2041024cca9a2e6582bc608892dc19647cb296e1aa57a2e698a30b296e4c86a93e03c9966a94a13a06f2bc51c9d16e6a81b57d1c133a6855d12a594a106f86f8da27ca12e206b17628ca1574284952345a4b991aae8ce95d2540af5acd5614255712ca176be98214130eae97317151c25c0ee578f228e4382724ea3e27c5797e28e3147a946be84e8b992a5b9321462744a821cae8bb6545bc438a31ea2ed7d17d37cad19d2ba21e2bac384aae65a5950791461ac6f8b78df27428cbb5f4b2942408b18b191f1426383c95e30a2eca312e17627c1e4af14632a614be92e388519be30a4e94a61813e5485bac621c152be93a28ccb0ad0ad31e2bc254a12dcd316325e27cc70ae9851c4b182bd5d1466149509515e10e5195a16f6146157d274c338433652852b52644322ab93b654725b5193176b98c785d8a33d418f295710f57d458cc7b2ab9828c4bcbb61d3b18714a5cc2958f0c7b0e5cccd86192f64595285851411955cc6559b5743661ea63d8b664b99911935c5650cb09f0952ba448c79826a84294619963ca10c89423146449d6556918b33e63c63c3d431cb994297ac617e10f2a46ac975cc25eb1976d98264b71466984c8a30b78971bc25d2f13e5084b90f0bb27c5f93a1461964e897294c35f4db)
(br 189
(k 9 18 0x2ae0bb30d9d0c334d6b0a30df0af17637da132a61a7615718e11a6f986186354cb08d0c315e6a9a613b30d8704e4bf9869d9571ea19ece946cd83fc8987fb66ccaca1a26146a8cab0e675910c28c2abaac99d19d07699d2945bb2a6cccd9594bc1592ca654a333a6786e56534e33aca96e32a69c3d56532c2ec564af30d3b18d0cb64c146ca8b2b5218ec28c369c274b2b3a7f9475cc28c2bc51851cd39be9d97330c0a337c37caf30cd316e19937c6a428c9d574c504bd633fc28ccf2a437d650eabb20a96858517355cd99736fcbb8b9a5e186186699132e6cd88f86fa7634c4eccd92f284b98d3bab008f57042a42a5856e41fe658679462d65d8f511f0cf55cdf6642e637e33d57276ecb22568658265733fc2e6ac93d0b29be28cd324261897861a76594b730430c38661933336578a922628c2a4d30cf0cf1867a9761ea788cd8484cc91a08d66d130cf6ccc305188130cb29a63fcdf6741be664c298611f66428ca93b415e618a318e34ce10a308d30cff097ac611631c234df30c8981bcc312f58ca30450af574549a667a72be864c5fc235932b4cf15d3b219e32c66ca364ce10709961763046fa763d4c308d23a5dc305a12fa326ca96e0f5684ae8ac93b614d50ff1b31eabb84e8df0c35dd4704ea5e16f2baa39863c64753b1931862fd7768435444cdf0aea8e5bcc31a619e7ab3616e34c7f8e10df30d7d67569)
(br 203
(k 9 19 0xb99961965189f1732bc6f9fe19d504a989f0ba12e21c54c9f3046885c5732822e6be9966d866c66d0f2fa076b99462bc54c8b16336c2ee878899be0c6579966787b8b78a932c44d5d1b62de4ccc308328c2a6c299132a63cb297125c0cb64d1d1ea33a32cd531e2de575955a42268d9332debe83d4c316f36c4bc7f946c38304db19e31c3dc8b07f98e4986396f15e6184b8c11eebe8ed17d174575952ca5193307a96336c73063946898998caade6187f8f724c5f0c118e3fc5bccf0d39b67b8639864189f89f9161fe63863ade242204ae93a27e5bcf70d11ee4ccb48b591633cca95e2fa54996b996e11316f30c7f96e37c20443c899522bc6199e4684398f32658c548878878a14e40f29c88714633a4e41c4a32544bd6f2bc5f49c88fb0a5a9860a133c5bcc32dc27250854cd52724985bcd50a312a9c9866382744296e2a4639b60872bc15e5bcc7ad243cad0af294294c719d2d2102c28caaba4e8a99632ba644a90a3266be8344ad17d2a4274c70a12bd7332ce1024ca313e7f828c7893e15d2de389392bc1c49730c30c5cca32dc3fc2bcc337c5cc87913038a1e6199e10a26427cc112e27412a519526d827c638971526d854cc996536ca305196343c43cdb33c3544c84c8af5bc21c5a8a34e44b855c713c4c30619160a133ca308b2bcdf11c36ab89652d22e2be80e24583893e4289d14a2641c43c8be9322c88e899afa3b4a16141daa09952ee352b28d5574908474be99e19e528db2a4cb31416b2bc8f8df30c498bb8af31e5bcb70c315ea3821cdf1aa8b85a8c304aade5b85b95228c16ec790e0c328e1aa498e263c3446a8a921caf3840ca942b796e304214a3153282549b608b4e440871083264102428992dc55c61817c812dc2ba4092628cad0b78df1b4af099142628b893918f5bcb505b88b1262f8378932bca933cd3)
(br 112
(k 9 15 0x31e3225950f0db31ec385659d3226357316f36a64c30cc79930c30db64c9d6756902e6618c3b2a4eb3a272276d099d6d55d0b19b62a61524e58f34c5189796932634ca99960d347cd59860d563c6559367434c63c63ca333c32d2f18f12628cac9b62726184e98f2eed389caa6b9b0a1635a44e8b50b9946c28af0c39b12142fa21c2fcc78c75cc5d266ce834cbf0c78a110a5199e08a274b1996569522e62bc638569a64f8b71a632c69a1e678b198e1965cca304199619e518d32bd8531a18a2d45b85b9a61aa63866ccb1261aa6995eb4b2614232cc680ee5698658d7d0a967428e6197d2662fab998f2bc10a549b618615a5b8b515e2a65f4a934d6f19d1b55cc5641262eb0e0c761ca505d504372674a55cd854e461c55c8d08d31ab999d159326ca8578930469590f25798634cd52faaeb8210f19658c214ce9a636e2c632cad5f4a908708716e19e24ca395e698c70439526db260a934c6382dc5a9a62bc34cc76140f2294a932c2fac29862e61865cd9d1855f5590b99b5665654e5b3)
(k 8 15 0x24c7698e043b0a5c4ed22e65857878926678ff0df0ee14a11a4e4a11324583b9652ec4a98607331c284bb36c2b45bc6f8578f50abab62ecdf5ac47d7730c1be47cc315ea386f8c58bf47c2d4d50d52bd1708f8f510a1ea4995a2825dc24c6395a21cb9b3a55cb593930ca117d2d466430c8d0c726421c619025185f4b58ee31caf33c264bb8af2ca204bb18e5089c96a1be2ee5d86395e5682fcf10469e218e4c95e25c1dc458459320ee32210e40aae5084c84c95a234af37c23415e6f8d15f5390df594c309905d8f12bc95196458bb12e11a578cf08b24c1e47899318537d9d2b45a9aad9819e5d8c12844b8a336cd302f91628c4984695e2ae2bc871b617d11308b10e698d26787f93219e528ed0da84e96310ec28b9afad99b66295212e4fc578c70c361c9c84fd711425d864c8118e5745487f17e1ee5dc5ddb313958c25d9347c354af0af1aa30d6f34cb7))))))
(br 158
(br 122
(k 8 12 0xc086d8cf186b6856cc319e2fa76af62fa61cd89692dc2fa0b56b45ead2d8abe16d28216abe95f0bd15ec393269830d6d0c33025b5871651655eccf8cc99f5b430d8d57d390519322845ac95102c38b2abe1ad2856930c30cb68b1a820c716ea9b021476b56913f57cdb0a9b02302b28b2963504af8d6ad2649fa2aec096530c519862f45bcb754c30d7d0abafad78d998d16f2d42a661b0e69834d7d66c54c2644a9a62854118757c79430dad5a589)
(br 194
(k 9 20 0x30ca99b32d215361cd335e43c13930c6997a3065055d18154dab0b527215e698a9b1216f6242a5b11874e4e12bec788789caf616e609890c3895385b10d9b0e66cfd2beb28be95d15f5ec3dcb18df0fd2be5dad29d8215591591a6c7887b0205bab2b4a7621eb28b19fe24c5d86794631ec493b1b65497b0ad193624624a32727089c98627666c66cc7ad27e8c79772d669ab61931a6a08b4b060c361d810ccb0eb28c3a76ae86cd870bd0c317a46d8760430c65ade0931862fe5bb0e6bd6354c1769d98f15d5955f11c34c2d6654c7b0e5a5810eca82132d08b196963c6cce08e0b1e9c86bd39604c486995f2a658db12f43269f8c3ade30ec08ccaba362664bea72625651871b12fab185b8d69fa625694ec5905baba54c618c99a6276af8b48a08c30c35acd3153282548c393f57ded15f19315b34d8f27654c2555d15f5958906f8d9aca63d870b28a533c6da1e5f5390c09b62a66189d8c09b62765acc331ec38c7ad231eaf8af9993021b65acd998f61d653f4a1)
(k 9 15 0x55c62469b02031d53186625575849d828cfd0db54c36c7f8b76240830ee529fa618638db0b592a619c216e2d6619a6c0b0e1892a465c708a995216ac4b0e0db186a98c48a530c4f8549b628d5361cfd2b216ab6b720cb1461e2618b098954c33c619a6ab93b66c5844ed5d30e0d332c2a49dac2b1a823321c20a958dd92d4605615f4186664c4af63129f85d86d9a61fa6186d93f2ba5ed5f43c13962d0f1975bcc9827eaf9facc8afb12dc8126648cf0c33666da1e1b65b46198928c57c579a6cd8265990c1334604ab8648c3665d51572de16ecc96abe812ad4aba6c5410c18ae9fe518c98c79466d8c997618f38464cdb34c16ec58d354c27e55cdb6cc7540a33f4716640da4c9be2de3669c9816b45e8c0aba181157664fd2c264986c3aca10a0a9aae4284ab028782550f6e42141fa4aabaa097d15d1572c242842b1e2c23f4c483248554d8161c1892f64e56d66c6cc76b022ae31ec48c196b31ec0830d8154d8701c4c30c334d575f45f4b6a821026049d97d0e1276a38a397a336625575a4b5157121272be85f557634ac831e37d53186c39af60463c605532fac48ab86d8a3186c3b360b09b654ca943ca094a19e54c6ccdb1860c09b63246998f1bea98bd1d50db664604bd55d870ccb0eae8c0afa33261d41595b5)))
(br 178
(k 9 17 0x1bd1bd1bd6b4fd05197732a7e81aa5acce98ecb95f0b79a65ccc99fad4aba065b065782dc930cb0c716e57c9360cff15f063b260e64b9b6d9857c930ff6543fc76c7f95d32cb71761fe6d8dbb66b98978624b9aba7f9469f82bce156436d572a618f2dc314614fd0c195f14a614df5f434c93018ec3aa67a96e1b330abe973564c3061ca32dc25e518c39b354cc70c71832e6578bf94224c57d5315328ccb08d16a10e63c2dcaf25454ca31170872dc4984389363ca134c1461262ba6295e468ac92a2dc10ed997d2b250857cc396e5f4b530ce10adb366ccaf98963c28c898c72a657ca543c5655d15f30c2ba5b98f50431437db316a1ab575131a6be89795d33a6cd7333c284284d31822ec2fc698b71822ed8b18b1fa316b69461a631c2a6c096d61c1852847143c30ea9aae618284c498e3126996d1768983f44c8c72dc3f421cc7a1e64c63d870cf55ca10de98e18f43ccd2ae3f4a56ccdb1871b664c5184698616aa0863830c5b98ec1abe7fa720a32f66f8192b995e2f657cdf5745f419ebd9b115d635733dc6d4c285ed89146aeb0e0cb2ba2f65dae619d61c6dd7328d3f0cb1be0df3147e867af66186faa6186314709462a6cd99155d3b)
(br 142
(k 8 15 0x674713146aad2578579be618c08f724c1936745ecc51beb494630619560d690db5cc32cc2abe2beb8a7e0c31beb496f58430a57c51a7eac86daae1be5bd530be8c4b2ab1810a70b0a30a6f83dd851764a8b5051b0a33427cdf1766285bb2ab4857d695c53b05d96a1b630c1ee6596d2d419e5a976b18b198e2c23aab68ca8548cc98a255d5624a30a3028cc50c5265d51aa2d56d19f3aac48519bd6153f0708d56741c2ca92a2da5a8674851422d4c51930c75bc5d8314c937d855a541)
(br 174
(br 106
(k 7 11 0x5b8c1ad62d6b995f19f16915ece85ad9f2c65e85cd6915e4a91f2be4a8990d30b73859d17a6385acaf1967ea821935a4d09a908995e1be5ecc304c95e69b3a1868fa8e1b6ab8cd95f30e5a42aecb8b4abe1767e86fb0619615e618c191337c5b86f99ebdb3a1a92d2bd8324af3f5950c31be5ac16927c95132274db62457c34eb98df0df19eafaf62f6c482bce15a413e4c86d8bb254fd6153b)
(k 9 18 0x57867caf50433aa0a3e55c16336cc71763127f8b996e9f836cb71892fc5d82bcfd30d3b0b71693fc5cd9b16d16d3fc196b69b60ff28cb719d1b632ce105d9922e66d9faa0828d872e61b633d9706797b28cb70c3973324fd4ec33c708db34c36c498eb946146cd8d351c85061ae619b564b997a5f42dcc199307092a64d9d0df0ea33e47c9534c65c65c214d379465c951a15b5ab07092ab9a821fa15e33c2bcc35ec5042556930e1fab99ee1526f8b098958d3b18904ec5b946c1a82306306ce8c4a76382b9b362e6afa7ec28ce8b499b62460d5f1a12c230e392c199f2eece8b68c9b5223ecf963625412ae04991a33da116e0a136cd097a1635b4619a115f2eed49da9c8624e0a82be8c497d1891635f5a713931228c7eb4211357c69d7317b66c36c4ab0ed48624be986ab87e97b33e2fac58beb126a460ac219e3847f8b70bb36c1464a8990df2a4ed04a95e2a45d97a1571be619130df2ec8d6753b0df25c6f97b11f19d37ca114128c5e8bd99d2bcc30c336c66c6fb26070ad28d99324c898618bd95e36c5e9a60fd30c899611a6bea8e11a5f41c431ce106d90a2c64a9921ad214990b99da54a8217e47c2a4df0c334c28c898c31a657a8e10a264505612f40db66d7d55c504a396b0af60c2dd6319d30232eb99fe9f812a37c4c98616e27c64976bd833d6330e67419eb9987187674cdaf651857861aae58d970c33f53b6d42b25e97d028ccb19e13a61af6186625630c30991924f8ff19e186769be9d8c48b492666c27ca34fc12a768709465f458434c851325ea82c28cd8d58c4b0219351d9d5a42c2c0afa05195ec1b0e33a64c30ec4ba669c70864cb0b56226ce8d332d410ce9c2282cb8324658db504fd2f6b98b9aae34e33abd836ca36240db285895a45f4c3aae16325427cc917313e61cdb3f53b654c5))
(k 9 17 0x2be9fb1230a55c851330cb4fcab9aa0a30b71648513217628cbd049a72126af93308550428d4718954c1b69c95355ca93142c6a0865a7e16e624bd30255c6d5392d42d436c5a5972f6ad95706698134cb7830cd35ed470ea89d0b796e5aac661c51d691630d35a55b2ae2c65ecaba76c48c093b382af8705ed15f675590d31694fcc38c0abe3264cc64dab16967c30d870c317625e33cad09d0ad31cb70810fe33c6996ab186d86d96e3aaafa7e0265c9312fa995704d6adea08698674d35bc2de6996a4fc2de37cc31b615e2d4569a6b4869a660d534d7b51c28234cc316e15967d5f19131e31ea095f33c26431d5f36c1766d8768db30c5bb0e9cada2f65a4af84e55913f57c34d535b58d16f2d22d2ac826619e36d395049fab6564af8b493354d6d614f503dd53058ccb17637d3b56d6919530a36c33a6188d9831be34db519d655470c31c11a6ca9b63d436ca1050a5e5b89d98603f9b66658f2e6cab82b789d9be1421b665952b18548cb1765bd3319d36a65462ad2a08315574e57d0549961b52a53917116a3153b061b02a3832d3f13f4ed855845a44fc5c430d854ed616341aa9f85a85498a3542dc408518d31b62c65b93213e26428cad324f50c32bd410db55c2d213ec9861adea0aa60d52bc5a48f9861692de25cc313e354648db3d5475b4fd))))))
(br 143
(br 162
(br 200
(k 8 14 0xb69fe4c8d11aa1732bccf0d1159354bb05f8a31fe4c84f9aa61831c1632fc51953264ed0be93a6dada3f8518b689f36c5dc5cc7f8a310f36c2e66db26b6ab61730995b52f58c32c2656d1b6a99521aa564f74e5631aa5bd7318eb98a31869d9172ee63d6365c146c996f04b9aa215a55942ec5cd390d558d7b0b5097932b189d152b685084291ab483dc8516d12eb7863b261c55b4a954cb704982b65497e2bc4e8c75cc61b3a16ab18a51b62a44997e2dc36ccf0bf2ac46ccb21431c498428c72de558274af15931cc3354e10c31c21560ba9c94219e0b7214e11865a833d392342ae234a39772c654ccf16e54836cbf0f52721466f9862d445caf0c31b65582c96e11a4a86d9524c86d8a996f1322247892a25c45c5b8991e417c5f8bb1322b25784a95636c8515917e4848d16a6a9a616e3842ca6aa5e16e31d530bf1a68b8274790a32844bc498a316e4c825c5f8a35c454d85163284a530cfd)
(br 172
(k 8 13 0x5bcbb830cb7b16186bf9c22c6c28bb97f2dc34cbd9e209c9a558d851470c355cb7b2e32e698bb95b0569c2b79571a618a2b56370470ccf869ade6959d16318b34cc2af6be82c65b99d65c16eb79a61472c666d7f5ec5bcbf85dcd3674e15a46547657d0c714621e31da50bb1aa0d569442b4a2758b3666d9ee1860a318e9cb4a2ed630344cf28c6ccc711d2ed7b2dc2bc30ca3097ac6638bb13b0953fc5bc6953936ceb19d2e2654be8cf1b6ab869da53323b2ca97d12f6157b3142ded39390c7932272518bb36c558d290f05f21ece9aa2de674b71632ae4e4cf34c34417731ee69654e4dab32272c289cafa0d363c1a2578c72759d07059d21425ee099d7143446746392a6a8214d112a9c86a99d615a538573)
(k 9 15 0xbb8c328e5bc2d25f4d3a8eb687f83fd732ee498a31a619b614bb986ad85b57d2e6ab8d983558f33c7f83fd7d5dc5ed3b58c5fcc395715d5bc3855b15b2feb285b8e15a443d530beb0e2b6b79712ba5a4ab8b4aa6698b98264a909934d7d17319d5f58517318634c6aaba1712e6cdaaee482e65056d2a456c5195d2d230cc515718e708ad9a6cf9b60c2ac6bb97316309d86896e5dae616e699aa2c62c65b8ab3843841266a9a6171504ae8b695d5cc5bd692dd530b2ae65b42ba5ccb754c54ce1053aae316a99a66d9ee17f0c361c3525f4c35bc28d7b594b6861c61cbb0af0731466385b8d52ed7b1693626a56f5957309d9d618a5b4c30a131c30cbb0a92da0a92fc659da18a3f4a505197f31c5d96e0a928c6399e12e31cc35f412e2ec5196e33c614c30b71c2c596d5a414a5f82dcd52ec12eb28e4b2a1feb897d30c2ec28ca933c2de5b9650ff5c43fc67afa1764983f5652fa384c331d7358c58cc98615695bc5bd7354d2f18719e2ee33c5cd5320456d8f28e0ad2045a986698a90ad0b699d2b4c32357d0ad18a5f4468cf24c5b46793e19e528be8c515334c679562e65b8b697315357466cb9ae25f4db0d285ccb7305710bbac65758535521)))
(br 160
(k 8 14 0x18d05e9ea6356f2d2af86d8d4ade146c998719333e754549851912d5391835a55b18d2d2a98ca8cb989614b681c26d8a36141526db126542fc64cdb5b53f0bf57c2da4286f8709831a6ad95f6141c25f8a1146254c516d2d56947412f5b4b4ab6be86d84bcc1b2628c64cb54e416a9cb0e30ec68afad21a65a56f5941922dca3062946618629be3127583144ab12316316c1abe32a35a628639aab686a97318634c5b4c506298634d8967cbf1891835b418e4aabe3ad3b2fa272508c90a92fa1d6508e20a33ac993143145bb2a594594d30b7354db0638bd65c2144a8559af614c48d52dc6146d8cf9aa31a67d6b5b436cd33dd5d)
(br 156
(k 8 17 0xaf87baca1ea0cf66cafaca6d861aeeab8af97330e18f6458f1da30c2ec619b60c34bc6d97a7a83b599314665655b46646d85cd654bc5dd9f0bd8e15947e8f560c2f454b22ce82e664d654bc3fc6185e9c15b5830619655ccbf8cfb0e6d8714b517ac8b4a09975428c6d9ea2f636cc38eab06665650b1a5e12ac1b4ac48b282d55f64428d836055b0af86684c96ecc9ad3d45e86287a97ad28c197b2e617b5cda53022f612a87b32b28ce8132cc9eab6b1aac81524bcbb8cf1fe30e564c35b55b0c310f56c36cac98f5cd650b28c35ccc3ac6c285b45b5b72f6694b98b9b3258d6514a61430c6d88b8db5941862f5655dd571a52ca2d55f5f461c61d8313b13b61c60d890c30ed3157769436c6184ec61b42c3b0a1860629dacfaee36a0eb314c31a55dd591771a530d835cc1b62e6335770db62430cbbab262afa1832fa30aac8b730c17ad29b62fa7f86299eb286b4668cf59436cc517b18aac98357d5d)
(k 9 15 0x62c32d63574575690b1946b282bc2c6ae96e658316ae9632dcbb1830cfb0e5a55b16d2ca3dd73070ad224d592ad6b054ada1aa17328c5cc51ad28e8628c98eb3856556c28c6cd6d56418a2cab4828d0f2dc3158760c2dcb2ae6ae9b60d355c1a62be314c355d7d0b517f0c10d33ada533a08569460b322f41c2ea92a3359d1be62a3a2b21bebf9ea0bd8d325425469989644644b5475955a454cbd8578ce9a618618a2d5730b560ceb0c537c1b6618d319d334f55a45a42fc618619be34d590d336c1b62a4f516ac885a8c528c36ccd55c24c51818a6d9d62fd734fd6d0c30b68bbb3a25569654b6ab6499971895f4698e299d1822fac4b4a1863ac69b4e238ab93e18655c75abe1832fc33cbe9a6bd98a0909864b9aaaea8e2fe34a6542e2385a556ca9875abe0f556d7d0c53125ec2bce104b9eaafb0a2b617d30c18756cc324c4f8ab16e2b664b0a7ead22c62c6d28b1b020853acb18b98dbad2604c398a187614b19faad95b30a5fce132e1c2c49730a33f45a4b74fc1eeb4aa62c6af8614b9ab2bdaca16e28c5f8ad9b662862b0ab4856cc530abe830d6930a5f46a9fa3169fb0ac998543d8310f30d6b0352d1a1ec2aee312b185a467d8319f306518c1865b3e36d0f314192c184a9867eab6d2830cb596314687b2e2ca2cac284a9aa13e30c4a8cd1b61b6c298a06198a5f8db2cac499761c3265f43fd8728c5a58318958d7b06da1e2b275abe30e64c3f4d49125943262a5970b59922acfd3dc18636c355a50d29d6b298a21e32e354f72dc2ca648d53f45655f67435ace8d55ec2ec6947e9462be3f4cb9d63261767e86ab4a7b85f4539d62ed7b69d735753b))))
(br 98
(br 162
(br 144
(k 5 8 0x674b75cd1d05ed595cc8d08d33c1592848d30c528d5)
(br 109
(k 9 16 0x1c20e1272b1b0a56c6156b1392a65a56f0d328e25e4e5635f412ebeab22de46c5ad3f0bf98f1bd630a32ba25eb1a1e658c786991d11327c58c5749d30d7d17f04fafac9ae21532a4ae99509f186be832d7f0c127d7143d5710f2c65fc5fd7104e58558c5756b1635c5870c28ba65458c3c9aa33a70ad20acafe7590f09d23aab84e44c99f4bc7057f09747461ac6bea761a55fcb78ceb0e0f2304d48a11322faacaba0c1142c397d66464c58d8b5c4182215990f2b6aca3925bc97864d8f2ba336b796b32e1712fa6cd634bc3665c5632facfba62fa5f4d521571704655a933233e2debeab617d171355635b45bd5309933e3b46aabad383f58504287e8d525d712fa3c828c592646084c8609da3555d0a0ab655cc788e92f58ca99526585bda717d66c5b4beb1e54d3909d0c79632a6c296d0954e44e57d2ba5185f53931ce10d2ae244d650a119635413275b3a1713b46a839afa254c116f0eb674c9aca3826953909d10a28c28cab8c7674e156573)
(k 9 16 0xd309530c12e66d6d1992fac38c397d574b8aae0349266783c56b30c24cff5cc2f6384a304faba5c44a986146b1a762fe2fe382574b8b2ebe8182e0afa5945f5a562c25ccc8952bace8c78beb3a13e9db0a316354c283553b2cabf814230c4fb82368bfaba2b65ad850c325470b3ab48382bbafa1c25084ead62ba2bab596e132678ccaa61775744e44e5cd664765950759fe15e28c639c230c235a5674950d55c431e384950e12f6bfb0a07f0992fced1863542646653933c3558514731ece86a8146cc95d33cc28c32a69c8578c79d62759d3848b5cd590be84cae22a6b693e17f594c706a8c10711b4931422644eae62da5bcb58a9ad25cc0ed1aa4b84c87b5cc14243ccb24cc758d850d48d2b622e6ceaca2b2ca8c58d515633a5cce107130d6915331617618e7f8c35cd711531595cc1d6708b99fe17b34a9d986b1b0a4a832c3fd7319eb181feb9ac6b88a98cf5b4a94bc4ec2ae6093e15d1bc2e69dab224ca38792bc4ecbb0af1390da24887234a108b274234508e211a3c82589f2644a986097ae66382844c916254c31525283789f2e62ec63c5f5572a64ecdf06aaae5f82847130ced0c71960af22cc32ac07f32d7f31e43c5789f18e254ae96e14215e4f8508ae9714ec5ed7314a548c733d13)))
(br 142
(k 9 18 0x18917d5841b657d6155c58c12a32425cdb0a12f55b0bf57ceb1be17a36c66aaeb48759612ae2ae183242242d6b02b0849b4aaf8b78b6aaebe8bd9732fa2f6d2ab208b2d4214a305cd9d1465b48516f0db1c24284297ad284a96a7584a846c9306f3ac7fae6518ab08b0c65f90a5bc5bc4a9865785bc214ceb7a2d45e9d627c970b095e6685e9a61aa27cdf5a54706f96f51c17a2fceb028c61af65785bcc30af64c2f690ae6758519be34d475a4152b098554c5a45a5535c448431e4859d584be8cd1212fa334caae2ab8674eb19f0eb6756904fb4ac9865d9d039b3ad2ade17ab184f861b7aabab29b836c90ae6126ab8498771a52355f05bae616ac4ac62b60429b6ad9475ccb194614660c36c60db15cc5cccd0b53026946c4d2a5e2e666abeb2828c908cd68c30238a6255b6946159515f5b428cb6a8e1a556d6560c3fc302519d619608712e6d9461fe558c18cb2bc4ecbf56c4ecbb19a594abae61b65ac7f8c49a532a9d8b71c1189654d28c4b5a508cd58d69060d5f24c24d690bb64c34ac2ac62da694a35653f0b6baa33e16f36ceb1464285f4551951425196d16d16d6b48558c1467089f0a314214627d930bd5bc5d9b60857542844ab0ac1ad212a1322a4bf2d541)
(br 174
(br 157
(k 9 16 0x768a08eb3245b8648c296e30d0f0c32bc21e61832c32c7143cc39c24f8e21cc4f89d12e34a14ecb9d614e9f8879761d612651c5b9c25792a0952bc5b8cb3fc32428ebe93e3b4df0c397728c1775857b0af21e28d8b30c2ee8793f30e2ed731a72e6b185ec7588e648f62e658cff19e11a1ec3fc953844f8d197324c28c1248b0af2543ac9908b1e42724597b13e4e986cf82c6d39393125186fad209530d0f19d30a624eb0388952c6518850255a5214eb3845a4c2af6c197e1930934fd690c2abe2be65d733ac1bec29972e6bd830d9706b08b2fc4ab16ab862d3717b18b55d7d33a6146757328d5904589730c5d827c1264f946618bb17e11628c4e96e8782ae5ec5093e21e4598657862cad91a0de57cad9162b26a8a908b15f152bd9da6f84f8af09b0af9366f8a32a4cf44c12a618159234a130c5493e18655833ca3959674565392c270822c4a9c25b84a8a91967f99a1630305693f45f98760c5a5730ab2d261c21c32ea094eb9946051a82c19692c65cc974fc13e4b8c3946ab81651c4e11925189908506788728c5709f1cca10648a165c28d5b25c2be61d532a44ea1e30a18527d8727e5d8cb85185190e29cb18b2ae69f825d893fc2c6c497e30a54d5f3acdb)
(br 159
(k 7 11 0x51c930cb5ac7f866cb58594a3504c39b6565930b71fe32a584429c24e59b0ff594af9b619f32cb2ad6b9869cdb0498db6255f2d6b184986dac628251824d9d1465785a4a0946126c585088d1872825195967457d632f41895b58709f66c6ad5f056d8971464ad2c08ca95b15b58c3acaf959614734c29feb28654eb30267c32d6b0a30933ac399b61b62823acb762c594ff5cd83)
(br 155
(k 8 14 0x12a484c305ecc351ccd07596f70c69ab212613e66ca364c2deac94744c1fe5186158944c699530c30af3ac908ad94728c14628445986ac828d5964cbfa8e61cb895f2d61c2b797b44c142ac9a6ce97a3247f8d319ebb817abb94624d9b31214232ace8bd132584c498615f5649f064b8a6147151335a2be498c489913e5e8678df5655304598633430d210af0c32f4a35ec58c56454c10aceab25e9d633433aac98e2b2579c2c08908bf0c70c76745f830c254b738a7582acd531d5919a70864863aa62b2484c30c30a131ce10bf1867f8e62b266c614694cfab2bb8acaa609367d5f0dab2e694afafa9c97b5cc32e5ecc318e08b30cbd97e186498d317b0a30af146acb3667889825cbd12a11328466b3a618618619164fabe2260df44c24ca330c6681464fb2e32e32e61afeac8cf54d57)
(k 9 15 0x1322be4285092e2fa5482fceb2f62c2b48c9b3a518d303c98627cbb8d332619a2fd7b674116334acb3a70ad25f4af0cf8624a337c69cc49d63f57d06919237d690df1d634d5f17d0909426193e18328c624ac8953ace116d0750ce942618bd1a6b48c18bf1a6be869861b3aafaf6c086d97d1a624c2fa5098614613a28c459860c35645f8db0c344d7d27c13e5185199e2fc2fceb15917e578275892c2be9c22fabd8508e112644c69861af6afaae10a0e15cd630a910a10a70b3e30e070b3eb9ac6498af15f2c6b282ac61ae62ec5cc2dcaf28c58ccb19d59415e37c5949f28c8705196e5fb061960a11c42d6389961c242ae6196c48284cb0bf14728c639c21da54b3a142215651651d64ca2623658c4b8a30850b1952658b78cb264714c299516318e659422c6146284eb0a131ce15cc284bd07e8eb3243527e8e21fa21499146b29b6a08342a097a57c60ced05e96f142a09b634ac397d02de6db361b661d830cf1863b57756c60cacabece83126957f2de6d8c18c1b0e5b83acdb306af97d1635656519b19b59430c768b75dcbe8768c32dec18e29831d567d5f0bb8f27246699e3166a4cc889b0aa98a995f34a5ec0c33365ddc16959f046b4a678ceaca2a6da8bf953615595cc2eed0867cc30cd57d7d0a33b4334cf15f0e298633d731b55f5590daab215330ee2abe2beb28afafa624db55d39))))
(br 126
(k 8 14 0x4bc6245d9b6276196af84ed5b0caab65096336d3f5a425e10f64cdb5a553056cc29b69d832c97ade284b9b321b65485f92f755630a12c6b4a8205098609f146509b6b48a951c36cb48b9ac64ecabae217336c5cccc98558d395f41b69f843cdb1ad306b4a766043242c69dae261414728cdb2a57d147157141324a919f306c292109db0ad6b6a0b1a7ec79812fa0d6a7e6da76d2867cd68f2157324a913f6144fcd56742a62769f9920a093b36ca95f5955844fc28c4fc9f60c1736155b1632ae9d8c2aa633a5ccb88b49736153f05bd734fdad13f10a2ec9c84b89f64c5856f504db17114a3044fca133419330a146b19b69f8ce9ad50413961cb496f615534bd650c315f0855044bca92ae193505530a951cc90c915f0ee116ab9864c84bc2fc792741e4850bf264d51630a0b265cc504b9ac69f86589f55c0a32153f2aeb2856cc29572643022e8b19575f4a94e4a98af8beaae5cd4736d6d)
(k 9 16 0x66427d1314630c2a4db0c390a30c5aae218915f55d3f2822b22b655ca94e49309c8cf2ae54c1524389cac65a81529cab6565a524c19e548a99d61823acab8a32722a4db0614b73ac3acbf22c855cc2e62be97a7e564ab953051a7e4e45c5632dea09960564eb3848504590f214c483ea721730bf22c7550f10e58cc290a2e86d89b10f214458d25482b29f94121427ed2ac26482f6758a351c7545644fb4a9f8ea8a32c6694aca724c97a19e30a978bfaa60bd56d830cf5dcb7830c6faa62a66d8bd61cbe8c38c18c39b630a978cf56d7309518366436c66aa6af858c66ae62e6d2ab22d230e24c615690731766db061fe64cc196928c28c28dad2d60e632c6da5e0ab6945198e978519ab35a6d9833fd730bfb6aac8c298912f43cb9ac61732342ec469811d6c183ac8d58c24c5b5832c6d58615835a55f4fc3266d95908988998656599061d8b664db1d510a5ea72ab8c2857cdf5a45fcaf8df15b6ac5a4acb26758bf8af9d62b687b021be1be1beadad2c38b4baa3049c9a51a5624eb1be1826683fc952d5631692e62fe75af618960c6d456c97312b48c299d61c58d5f0eb1b6b9a7e1b617a8995955c27e87836d3f5ccc38c28bd2b2b48b4abe5da761ad58cb78d699d2de1466fad21992c66d8d697a75819925471384b4830d69284b51931ad5ccc193906d0afb0a42ad21ad1b12145dae65b44e4b558dd550565)))))
(br 80
(br 162
(br 126
(k 8 13 0x13d59454c66461cbbb4211ab48ae99914ab29910bb97f2d69db0a9e8a982ec52b0a5f56306d102b2a5e6187b96527a15766c66c645535cc2956531c2ca978d299530a6453d30c0814eca9946659c20a9b1e6556f05bc970feadafa0b9aa6c2ad617654c654c316f1c14bd7d58c102174c8b8a0ba25e2a86d5f418f43c97b8ac997d1745db3212aca8a986199f5f45ccce98b09530d956156905cd95276182c584fafa2d8be97f21c5fccaac6ae84086446196361c674c8ae625e5cc58d0f62d99594db)
(br 112
(k 8 12 0xcb2fa409a65692f186ac8408d32b4731c5322694ca90ae08978ad16932242b320b191636d7331e678698569466590a0f72b56f614638aad29021b42b22ab0a2744a8b992f664204a332c698205691595ccb296e193564b9b0a428678cb30a31c654be98530c4aadece836ccb0db55c58c32d532144bc2fa679465695219e2146384299631616f7057327a618b284585199e173214cb17734c63ab21652dcf76742bc658f70408c316333d5928c9e95aae858d7d1532ba2fab1b0a0a56145759d15d63436d7d5cc6145dd8b2fe18e095734e2b326946755d04bd6313a63b0ab98ccafaac83dc9785dd995659d59539)
(br 105
(k 8 12 0x2de8e88e95e2baac93d15a408b730a254228955648b8b796e2de255470f15acaf1470ac845a8e14640afaab821d575ac2b236881594df1732ee5ad0f30c316a9843b3630c2b25a4ae9532cab78be0ce9395bcb71762de608fe6d87a96f2ca2de51cbbae62e62e6b7921173664bd8b9aba1a55ccbdaca2ae23a2c6a086facac78bda8e0ceb8289ade242bbafb018ae86456f614bd965061ab2664a98ccaca2a45dd5d5cc38a6758f061ae6a39530f75dd6973c272c283c4c71b56930a6f885564b28614df6648108117b18eab9655742725a89e9021e25bc6f9865748b1b61be0ac9be5699d5f4bba422ba5f4a966ccf)
(k 9 18 0x408102be93230a608c79771869c96958c62c316be87049910a1963dcccb3ab990210f5ac6bd632e617321481614614b992a11d10a3057348559051cc3714ce8991da2355d01ab19e97b3ab98b1a7a645990d4b3a102c5abab282debe8b5b3204bb9a31c970973dc5f49d09728c32c857048119d2557306559d5cd215642d6ac96f2c6c283044692a32a2b4810c28c30855cd590bb8ba2359909f2559d5a430c5a46197719d5041ee2a93e25595040986be88d1daae85a86daba3166646195d254664d784295d674815943b458c58ca32e6678b711313d3b45baba10a05d6646657d304db2a59704f9961e22ec66cc72de4bc5ac5a54713b2d6c38908a366cdf30c18e6f8cb176528274c318e558559521867f828d632260c71764185957d25e1592bd9b44c48478855d9b31c5d9861021bc419464d8c8ae66787f8ab1732ec7045ac1163799b575130c12729e8cca5e15e1beae94615a408cc95d2d24a82aeceafa9088984aa5e56490ae6618578b18c32e6cc85f53928c6745f4ad20444c9e8b9ab2ae8cea421465cc899526791a0bba362b458c8116330ca38c2ad65bd7d17d5745642c6d794731e5bd7d2bab9838ad297d204c884a8e2902cc87bb3a61430d5d5a430c20573173575652dd7b))))
(br 178
(br 197
(k 8 13 0x4bd532be1ee2d2c395f574564af8648cf0fd30c3f4db312aea1e2be6f8b787e84bd6f57d9918533ab486d8fd12a28d5d5042f437c648bd19e30d5d55c2dc215692a62d2af8578b79863345eaae2d221ed495f3320e24282550f2d261da55745bc5bd0f1ab2de37d691a517637d7b2ae2ae34ab490f1beaeb120d33842acd39921760fe14a5d912334575a736c574c3097ac630ea99467e80ea618da2be4a8ccb121995a4af9895742b2d295f3125e9829e80c365d6f10f695590bbaba2b2bd9871be9d85ed5958c2fe2e6c7a1e1b634c6fb0e21ec4aa61a61b6be8be99e2fa6183859961d570db2c6a084b97a2fe5d8c31563043046a4d354c2eccf36c2a675a5e15d18634e4ab520ff1b644b322bac485a9a52ba624bd4f41be528ff0ab36ccd57d39)
(br 215
(k 8 14 0x2e658cc28ae860d5f19330658d5d6140fd57c97312c88b58b70ab1962ec6d8755836ac1766ad2f6655f5cd3f0c6ae66246ccb99632b261d8554c62433d5d27e30c6259155c1c425c234c116a2e66253915f2ecbd1531fa5ecb995f6b4182255a92f657cacaba31a43c0c32dd595ec2d4564af38464caeb122d2574fd18157d854ec1e13056921e30e5dc714604fd5ad5d1e16955915d304575391fab784983855d1fa1d649b069f8878b5b0ec48d295d58c61c332b19fa4e461d5d087b325758954c1892f49b18627217a6098934c714c49c2186352ae9faab86b4fd0ab9632de7eb321fa37dd509dad2c485bd912d234ecc8c1312d282facc92e695391851a9624ccabaafa7a0cf1864e4b531a10aae87586a53909caba3898e2d4e117309eb32408b99831994f55d0df2ba619fa27227ecc96918327eae86f95d272b196f57d41)
(k 9 15 0xaf97d32a69430260dc52f6d4861cafb022ee57cbd9832bad4a7213f664ae9fa25e6a49db1231a312634bd0635a9504a9baa6645a49c89fb4a664aeb063523662c697a822d29d9536b44e5595cc5759b2e69f89fad22dea989ca8257cc4861d3f1832bea0b762de4fca0b5a2e64ec5a4cda7eac89f8b9a722e65bcb498754caf8afa8297b0a30a34ac38d2abe15f31ed29870d36646ccbd8d9b0e214afb0ae28664c29a95ecd298230e2d45295f04bcc3664664c0ad257c16ab495f3a2336c0b0aad8cd95f282d49fa2ba57c664b4985187574afb7630ad4b1257d5d1416f4c38428e15a434d9913f2be61da51a530e604ab8abb321be61d5d6246249f86255f30e978c39fe43c2947f9be9c8bd8b70c957cc12decd9991b68789f60466d891576e443da528230a5745758957c126cc9b930a6044f8d9b12c39fad189c828d992aec38609391fa879693125045a4c087ea1e6a461d8928237c67aba3aa5a4c49a557d974f45a40952156350457c384854fc55cd293f1a52be1695cce113d34c8571430c648176b1a5e25ea98ad9412a619258d3f66456c6055327ec28b20db324578b79560f51be9e93b25e618da7e84eda5625910c6a7217b0db694956e4c4897b0a19a30c61cff1b633d994e43f56956c3246d89557432e63d7356430ac38d2889aee61cafaba2bac6861c7eab62b2bf9772beb4864af69d85e8db0bd1135753b55c0cd2baaf8c88c73f4c903244395631c608c294a7e95f36c26c28c8d3fc1b63124aaba3d434ac18db57cb74fd9d)))
(br 122
(k 9 16 0x5ad8909f16b30d8755c58c66d6b3222fec38c4adea9834d892f61be7eab619931a6946958923464c06d51c5a9862be6d8a399ec49636b42ac5d83f58928ec487eabe56c7505502a93e5ec751c4c316f16f1d4429472dc1b65d8ba0ba624cf07eaae332ad992e281b42dcc70924b97ab48af8c69a60c31a66456f2f60c334d570850855ed6908534a038986b796918b55d9931aafb8a19b5bc33d770c899ebd8b796e3226b45eda505298636d9957d395642acce85fccf186908698b52f426e678db18b33a618bd55c2f53b090b3a1b65eab638266451c6655f15a668638b4999302af93a276c68b79332d213264c2de5e933242cea6e4eda51a51be6446453b5ed590bd0f28b9b325a44bdd5322c486d9fab1836c9799d19d624c8b320cf36cd356d41199049694c6825c812d42dc9d0db2b6548c68bd93a0c3abe90857cacbda6344eade04eabe90af613a63469aaee28638bb16f2dc698cf2d4204768c92a4710810a318d25cbd16316f57cb52653d5f4030cfd4ed6956ca982f6b4a764cd5916f50585)
(br 194
(k 9 17 0x60434c15e70a760d364d535a410a708c1abe312b186055f0eb1822ec5bb4a0ad6057b17b28d594fc2f434c2b4e12be2be34c714e15cc34d9d564146ca9591da075abeac8f71d4624c3827ceb57cdb4ec3260eac193e2c63dc51b129f81c934ac1ae614636d3b1d4be81a63a83f8852fe70ae6aca72137139384bd875abeac84f8e10bd6253f13754c36c32e878d7af627c9f96e10a18630657a727098906d9d6afa764aaba2de2de306b4ab610a36c27260cc49c24a82dccb8bd1a64a89d99d624f75740db67d5d2d2afa820d316acb830c6d16a7095f02aabe384a51692be2a616aaf98f15b34d6f075575890a91a657c850d32c6574bd858cb51a6af93217d2f6ad96b1891a62de708cf93b57d6918d54c4ed5916f1694ed5d7144fc1a6adad25bc61d5d12f58ca986f869b1e6255f3045645f5630e156c61d5d4e45bcb19692d63043fd3918116b58c9caa631eaf8384aead20df4ecadaf6a993a7096e30cad15334c54c4c92f58ded0bbab21c2ad82f53730eb195d4e423a2a6619a631eac8d29691a6ae98218263d5f1d42f6332af96a13b57d692a615e32d5d6243844c89dabe7141c2a98bbab216ab1a7237a2d5892945745ac2dd830eb54c2dd6365c2d6c08575c54ed7b04099e36cd30a9a7663d5f215c10352e2a7626ec4af658c624b1aee302b78b1ad638a6256913b16b2764fcb189daf65b8c09c227269869b1eac89d98f54c2764fcb7bda276e289db12afb5e2b24e45755316f2f65acb4b122ba1a6c7abec5a7a06da764fd952fa0c32febb82a6428324854ed9557430e6498f18736cad82d55312a6195d5bc1531a6c38a9986575815ac0df2de43cc7aa6c0ac657d3d0978c356c63d5f0c11c22145aa7e0ae92a304db19209556cc34ec4dc2552f12f215535a4fd)
(k 9 18 0x6455f2ae0e0ab6a38fd2722d2a0afa16b3423525b8d593e352af8afad22bec487095eae85acc48c499d60c27cdb57423a644cead231657589302afa7e38a734ae857c5ed692ee6655d674c883053f28c57c97674699a92f433ab4a76ae8485cd2d589189605470c31b66853915f27611a5ccbb9696742f490a3aac83027ead2574acafa0e156c704a39fa15f4842f42ab122be4c963272be8ad8242c48fd272adb021826249cabe0c590256c90b1238457cbd0979867ead25a8e29395642c65ad812be564852ba16b3069d8388c10e163c2dc4693b3f56916931e272c8ab227634664569352c48bb8d4abe58c6243846186097ab4a765642f6acb1ed781ec5bcc313ead89cab235a564b5b5e2d66bcd6ac6c085ed3b15f1892f56918f5645658162c954f5a50bd87085b8a09c2b989daf6e28064b529d91abd8a91a63859d051d9d3846a4176b9a826d8a09867e85d8db19d2826389b986c485cc324fd06d99ac3a7630e5cd3f19716e1c22ddc51732ae698649210c9334fd4dc146226bd8d34dc605871370e134246ae628e19e3f53b5dd9d03dd731b67e83dc3f45b9466485199e3845ccdb675410db07ea82bb96b0b754c55c69a8e16e12a5ccc92262e63f4db4eda92155d014ae0ac6058d73704fd32eb7a825757d17b33654ca08385572f64a836cc3830d3b254bfaba5bc302aead61774ec644cb86f96f5acbfb02a98b7837c6d8cb21461abaad8604c90b1b0e6d8ae8aeb0e61aae7e8619573162de1a354d6b02282e952e0ab626eaeb02c4890afa27619b5ec7089555d594f4070b3a5eccb86d8b721426eceb1262c95042b3a908ad8cea8ec8a3a10a08d2157b0c3624242648c314112a6d9fa0aca6e429413855d5a595)))))
(br 197
(br 53
(br 94
(k 9 15 0x851572c630cb514104496a27e4e55f0db55c6049fa2634c6d867916aba8e3264cd535b42da4e5a55642daac95363431aac953614f50acaf66241d634d5f0d35a45849cab218663c63d2f58da5042ad25bcb189caa6c28a38624eb57c625572a62726196a03693216e44ab216d55c4e5592d2e284b82dd6d4e55f1632bed8857ca9624f54f40991477156d16d28ed296a16a4a85b8e13544f4a096117b5645a55361427aaf85aaae564a989e867ab29b8c28c2ad258d4134d1d0d33125ec6256313d15f356a08c1a7e27e9d9532c6dd834d391ee0af25454c8508528ce10d31d6af8af9772fabda6e0ac895674b09c22c2b697b3244dc504a39a61ee3858d1591ee5043dd3b5a41a69baf60af34d570d3484505633541ec4f8c493960c1a64a8bf5dc51cc31aa1d63365dcc48d5193565372723069fb3a15f2d69b9395cc4fc182b49131467b8898c30ff28d7b4eda55745a457d4106aa82b18d289eabe2bec4aba564584428c1312ab9530dd8ac95363ceb15316d6ecafb1a2bebd8c795f55c2a6c69573d45eda516d0d6b72af97b3122ae25e2d4519c2624bd8ff6a4182af8b52f6d2ac69c8ae957139153146c38bd8e15dcab9ee2be574bb4ed65)
(br 122
(k 8 14 0xa9855c51cd31475ed590fd5057d15f12f324688db0cf57c5bab258d39067ac628c58cdb2d2a082b2618db4e55715f54c4fc22c36c61afa33c724c099aab866ade186bda8eb68ab95916d5bcbd8acafa2aeb481a661aaed884b96931a0852745282ec8532454b8a1a66c49957c6046b4ccabe0b771464ad27e8bd8d32da1a62ec618cd2da2a55f1536053915709957c54b129e95a2d45d84d9aa2ac6d86f85691a2ae5bc8b30c2041aab19a254cb7033d732de5a42d66a8c358cb769454828cc31b62ecfd06a8c30a34bd730a318655af61aa14737cb78a396e6182b42b57d204282408b72fa4c88b33cd3514186ab82ae5a55f3f4c4a7a1870b757cc30d319a2be5d9b69c84e4b79fa2d5410b50b705bb32678cc8df2e25bcc32642d41be6a91a34cd151565)
(br 157
(k 8 13 0x1aa4597e574d297eb28af13f17e8e81a2428952dcc928c28c4bc514bf1524fcb72ac3245643255d31e2ba9f96e5d8ff0a28b289f2bca30b2ad22f630ad2a8a32654c73d732f64dd5d3dc27c5641c242aba15d5dcbfaca518514a354d0f2ae67828a2a4b29560bb19e46a26bd828cab3f433d5f37c2fc5d88e8a08932e6ae8b9a8a9f89f861d2f31ea985487e982499ee0af9824f8bf0972ec0b6a991307116b2fe57c9d2a627ec18e65ba1e6d8bd88b0b09592ca2baa29c21475ec459fa578528f11452d427cc10fd28a4e87e9a528c5142544eaba192294fd0fd5ec574b72bd0f04a89d574a28af2ec354b286a8acaca3f48b07520415a408ac9363f54537cc3)
(br 87
(k 8 11 0x16f4e434aa39fa1faab85cca0aca2ca3555717351d6d063d8512aac84aaca51c30c21461b2a59430ca50a9325574f4c092aceab22e69c8c92d661d3d5945bcb5a82117594594cf55c3fd3f11304a9a69b8b5aae6a855c898d3354be812a215376759551d5d09f2648b12a618a51567e8b68a933c12a4c85499e12a6a9a60899733dd6b0b99aaac8b78898c31a6b5aca5b8ae84eae663c5749c98f10a14a354224ad0d11aa4e82290aceab22d65bc5bc34d6b2556538545)
(k 9 16 0x4099e6982a6a293e608624db0cf34cb28d52665f84a89d09d18237c9b0bf22c2daa2822d453f41cc952ca4f9862b219e57ca396a28e12aacb4a2b231ea993f2bec2822cc30c35b49f8514c136c17d26d6d0c33f4bf0a933c3c4678b50bf354d30d519e1b633cd357d570b51a6694694e12be2a45f49795f3f40f74fc9796a3547f8a38b527e4e4bf0ab96a67ada1aa3247f8af9861d63dcaf96e1165f8cf57433c152678b763c19e7ba5e0cf1866987b8d516a5b8b195d384182274db3f4bf5157316905cd2f694c982dc9731e64d635145155d05bb0e63d530972baa082ba75a7aaf8af8cf17eab86186d8ff304698468650d1294bf0e11865a8518b533d395949315d2be15f4fca3a3a0b533cc2aa62be2f643c332c189c9a6af8af8c10a51927eac61d6a987586d8c93f4bd95f182ae8a34f41c25a8a997f21e7bac65bc43c43d8f34cb716b05ad874bd632ec22e698528d336c498a32fc6f87b8bb1be2c65199ea2858c649d61d65d8df0eb12a698698458812dc6796a1fe33ca35056509303b4a2aa6518932be08128a568b534cb299e0a296a699aa1822fcdb55c3f418f4e5656745bc355572b20bf4bd3f2a62d2324b1a82272b2ada11a2c60732ca5f992a08a0ad655c2d6698ac96e3fc7ba6e1ee5044dca32ae6782ae67a6ea98b2a72ae85bd472be28eab95315f4fc6c4b18c2ad2a09654741a2254458a39533acb70595a52de58cb7095354d312f2ec16e2ec2dc953dcab0b51592b42eca50c7946688698a322c2eed29522dab199e0bf5b4708a90bb34c608a39530eb16534d8f0d28e62d85b52f58cb736d455cc85)))))
(br 44
(br 95
(k 9 16 0x6d9523364e8274c31b64a8b189f5941164e9aa13a2a4a509f15f3ac678459a628c6d8b794508b28ab18899634f457c8b8d519e36cd315f34a332615634e458c978ff28d6513d28ec081a5384b48d2acaa2b3a1465dcb5867abeafabe3d96b156282c196e1568b8a09feae869851da528c514a91653845955f47434eb189fabe564a39571651aa5dca392f514332b28ed4e438466956b6ae64285057309cacaaf93f28e28ea285a96528aab836c7f0a32345945a95f085574e10c317336cfd0af92a698b994706aaae5955f22dd50a28fd2144a86a93f28aae8af94114158c5ad450854e5650f727405f5b57315f25c398b2a725a86149516a595812dc51428a3693216e4e82e93907f2646984c9fa2727096a2be594c4957139384a55f49302649516a08ab298608b3f42d4e124c384a50ae9c2558ae96532412a24c24cd3024a8e46aba1475755714728aac868ada28ab286186f16b24c8b3541732155d2ca7f95e1a52daac834d392c62d53d0b1a72505650c305ba821869e9d646c2dc4b89334c24d3f57c2da5f4355596954716d1aa5f42c69cacaab84f86949525c1564295e11a6a8759520b72546a9a62823129e825cb734d6517727e28ed296528d5d2f40e6624f711315d28a192b294630d7b04a8bd90a6255d2a4604322c0aca34a1866954556430a33abd9a5214614d2a7262451cd5574e11570a39866f96557d3b)
(br 83
(k 8 14 0x7e8a0abe51ca99590d51fe33d5d13f51416a498d31b60cd1a436cd504eafaa2986ab833cd31851a636cb70d52be5d8cf5b416a6785a9a63351d0d30cd33c5dabab990a0b761452857ca9192294930932d4abb0221e5ecb795705190f1265b85a99e2de1b6af98f12633cd306992661ac608b1ee36cb71d621e33cd30b99b65d95716c64aca15733c2d255cc936c3dcab1be27e1be398a32ec3345d8a330d3b0498c29461465a89747428c4284e5590eb57da50e12d53d0c3061b3a7585eca310a3dd851aaae8c484287f12e2ec624a34e42ed3b282b28b693d1632ba0baa9b0a5497a2ca09530c9d89ea2e2ca67aae2721734e461aca514234699aaac849830c9570c254d513d50424c8b574af)
(br 62
(k 7 11 0x1a53d559282be8fd31a0db2dc564bb51409d2dc3dcab3545eaba2bec4957282b285a4b5474595a504c98959413a5b9aaae85da8a28a7eb9a11d564504abaca17a1be33c15622cf72dcd50eb14133c64acaae85d82ec5591d3dcb71691523f4db5159d05e96e33c33c6f8a097636cd5067ab258ca995759416e6a8db5156d)
(k 9 18 0xcf4e5592ae54c6a8d2a8e2ae54d895b4384b68d50529ee5ba8a2b28e842861a8a28a355570d510a9daba1452d4b68c4a72b285188511a1330af24cab0932264589e89e9920631265eaba2a6325653ac594ac85eaba4742f6ae93d2ca6489b9593fca32dc59415f5ecc917b3127baba5d83dcab13d1523f4bb0a32f40f21d45f21e21e3d86f13e05b2f4334c29ea3f82043b08108e3182ca408765185e8be4b96e6d851c575372bc24c579730af43cfd0fd1d655c87abe12622c2bccd16a15e519c203895e708de1ea0f5204fd25c2362d4931811ea5d8a304f1ea4585bc8125c2746915f21e22c5197b4ec5145754109313a4dd5915d51caf2dcc30af06d1bc4b8708d51b628e618518972f46105bd1d2dc2f4db15e3f86183f9b65d864caf0a3b1e5b85b85f57c9334c950b684a8a330c2bc25c309ea5b8b78cf2d42bc25ceb16a5e85184a96e2d425cbd0ae97a579a64c85a545176af8afa8e55ca99410bb5156d07099a282b68bd5742be574c796e33c548d317a9e86682dd5d56451569145475d90a31d62ec678a09a6b282f53d2e2655b12143843dc5d96e1ee2dd5d15d34cb285b85593a1765e8b55b4d51692ae2be1eaa3861aaeb686aa3a594a084b8df02549930caf0f713a2ca564f52dc08d564d32ed450c328a095564214cd242ca82dcf73544ed65282aeb3a0cc98d564664ab8cc8ccae6ac8b1a82b69ea3022da2dc5a8cf665652fa06196e2b2afa7a5f457cb28b55b5a5069ab23aabe8664c35954505b8ed514b2aba9c857cbb1aa2bc07f58caf95328e25cdb1d624c36cd505f21e1ea3f8af34cb73f489))))
(k 9 15 0x13914aac9451453d4a312608d28cab16319a5d85cc879651455eca30688a9514bb4bc4ec49939282b285ba8a5b4ae9462ac514a91472bd1333c2da574a294608d28caf0932a6204ae83f93e558519362a423ab4819eb9a72b297d14709d9aa594ab13619e51c9f92612a51aba0a33444aa8a5b85b5590b98678b49363f4bda766aaba2e625eb4987272b2816e6899e2c62e6254b4858d6b574b71633f4b69aaa29767b82bc3f53b2cac181aaae854a8a5da2616528a484ab14e26d5305295e15d4ecbb1fe519be15d15d51da505e8bb47425e8e96e5a8a98b711350417aa0a5eb28649ea12f2dd453ac1360608bb25d5d13e7e8b995d15d4ecb735427621e1fa17a5ba7e6aaba2ba5f5476941fab18a30bb0a34ed5d0eb0fd2ec9dabe1c25755916954c30557594176b285da827a85482ac4992e276548d48fe608355632a60d290a448ac9532fa63cf70991527a8a9b4eb984091316f0812ecab594b7514db)))
(br 206
(br 62
(k 9 17 0x2b227625e3dcc19594fc9c8c6b322e6192b89fab294a026d6d0ccada5b8cc9fa9f8a08bd5a43f45653f5742dc2ba649fa3853b0564bd3847f8b99572f667a72b290a2c219a3125ec5cd5f4fc2be9faba56436d5716918d234c483ac8d5743ac5b9c29d85b8bb15d31d415949513f060ceb51c60d3f2b25e8234bd2bc3dc2dceb4ec4ec4f9b623a5285cd2f1733664a84d89516e1b61d64aabec18b09ee13e1fe4a99a12a1835cd5d30e5ec2e2978c3b762b6c1a7e9d82555b4e45a49fab2b2b4a17b15737d6516b2e63dcc195f0af4bc31c6f8b99eeb2a7e15ea385a5655043841934fd652d25bab228e6249b95730e51c505773dc9304599324d59025c5da76282b68b764cdb036dc34fc4ed5b0c92caa0857a8ec180b4a1e5ba7633c4fcbb8b70af19e9d9567b92113b5641fa67d3f0649faa09b6b9836c5d8df4ec21e9d96e15e31c6daae132a094744d5d1410b75842dd5919318d2dd690b9ab216eb4b4a3851d35457c0d2b06afa7eb28aba7213f595410a3af60be97689abe3f428eac941159594b75a40db4fd5f634f50608c70a532c5d9aa05298e7e87e9763365ccbe91d1991fab29826d812628caf264cf04bc9da2628eb99aa2d25cccf04c99e19e689215f57b0a08879735b456c5b573146be9b65486896916544c28d592010694d13327b86951336c2942049908d3452f59421ecc8204f70529ee234d1694999931c15bd5915208d695215cc09959446ae62d60f7226b595934e5dc67ae65ecd5574182344d50d15956d2dd45)
(br 162
(k 9 18 0x16b594b782652f0ab226688bb9af37e345bf70cf7266c796f5644bd8d04ab7e1a2b2b221bf3dd850b2ab27257d5cc1763048d13a0f7354950852056917308d22630d6b1935955d15702fa61aae16e57b82b78b786d866cd9aae5bccf5f419ebeaeead8c78d9aee5bd6506f8af5f47056f19e19ebb8d2b1eb58b587aaee19e5dcb5b1e0b72bd6f6143545dcc314733c6d8ab9771776946954766c2fc2a4cf1c12bd6b09caae67c30adf99f2fabbb662d22b6678558d996e10267ab21a2b284c8ac92a2a4b496536d8f5ccd30eb1862767042a4870d98eb2fc3ad6916934c17e4e4a30d534cb7ab2c78354950a30a32fc6394a2ba54b4a18e30c9d5cc2ba4a86a8452ba568255690d5574851911ee4e84a85fc950c31e4d509510a3549d56408516428c795645656b294af0b58528a356d991592fe1a5565730adb4a5bd913456538425eb98c297d18630acf89d9776455b06d986ab834ab98bf986b58b9b2a1aa36d9b17317ebbaba04cae62eec8b3232252aca7e85dc7a830d7712116f24261b36ab96b5f444c0af6a56b61c9d97357405bb322ec176cc9a2b9867b26978b98b996e898665735f5650a319130c8984e869b1eb98608429a2b28428e107892a2dc3c9aa12a35430ce116e5686a8979c22dc9d2bc2266a8c33d5695ec5ac36c5b93a1c20d12345499e2b66db1e13a63c6d9aa31e66c9787baee0a96454724c5dd7d2421a20cf96f30d130ad19e908d51b6ad9ea0ff1861ee4bce10a9182ee8c89322283687093a16b5747910a304574369326a80cf26513242adafa57869869834d7330eb59aa2e628d7717d36c1215f4b99916fc5f5471735dcc319102bd2134ccf12130c304549b6cdaae10a6442bc5ccbf1862e6264265912359905ccf7664c15956d)
(br 174
(k 9 15 0x13913756430d7f0d3624bd98351c16ea3aee16f64d591832b29f97a0b9ab27585b9733dc2b64f9b615f3ac879869d83845e93e1322f4c32bc2b244caf0af1be61822d69326698214bf2fe57c1c2568850f7264af0e10d36ecaf97aa085b827cdb3f47087b8fd10f30e5bae61733dc30cbf306bd95f4ec2ec64c9319f28e2d6ac8ac8b75dcd317b2422f634c7095f67c6955930c30e5fcb59362b251cd32be276bd8878c72dd134dcd515b10a354c997b0950e139e255730c322612ac99592bc2b225434c992bcd504a986aba6e10a2dab9a7e28e226ad9770e160c17e7e867dc93847b8955cd410a916e08532413e4a9867e85cc6184a8d544d375ed3b6542fec180eb385731a6336c9a6e57d5905dc8512a7084a9836242f444cc192aafa823063f4c48c1abe9f81eeb9b6e6acbd83845ba26d78bd9bf64c5cd9f27e2e60f73f56b1d15ed8711306799f5ccf719f5ec43cbdb06bb8758cfa1e4fcc38cfaf6afa76c28d48b99834fc1fead8c4a7e4a959060cfd0c957dcf50432660cfd0bbae6d29892ae312c385cd872aebd95f4ed65)
(k 9 17 0x9f8ab9aa0e1186528ff19abd97b19a60d5f31e43d990db1fec3a7236e57d691732be17b0cd57cc9156468192afb0636c4999326c10e3fc34a4a9921ab3ad5f5cc10a75b065ba7e34a1995cc64cc1977695392de2da9fab227244c33cd31862f626d3b55c57c9f98d0bd14a9ca82b282ee33eaf9a54dc99ab21a60c317a325375a5570c0baa2f66689d1696954728218f5ec4ed872d256457d570db15f0eb5ccb74fca0aca1465a463c5cd6f2ee25e63c3358756c5cd6518f5053906d93e2e6978b74fc186cf9ab0bd3acc38cfa825bc2ec758db4fc5056957c15914667837eafab2618549b69c93355c16e33c6fad227e5a4b78548b496e649d6226ab855af62f62d275826cdf55cc32660ad1a2b49812660df30d572de0892f4af34d475b4f50f5276614354c2ac20810a53343ac991820db146429929faca09fadaca8192334db5b4619ea0e14ec9c92a294be810a648cd5a40852acdb4fc614614db4e56513b3555b0a52da19964d6555c75430c3d55f0e10f53dcbdae6b689fa820851ad3d56d5a5473f41aab784aad22f634cafaae2b2ad82d24283fd7b5955b2b20d2b06b2abe2ca1d65cd5f2953f04a9c255caf8afa7e9d86a8b79575843555919309510a698699be24220462433461af64ab2a0f2d2ad22c252a8e0ad1731a6428950db64d695051d))))
(k 9 15 0x99ab2e28b4b120ab3543553b302ae83989347457cb28b2b1217d11d2dc16e6daca081594bb58c27eb2aba1892beb2aa607b897976b196ea28e61413543d4afafa2f61ad17a574e14e4635415941aa5b8bd9da1a25ec5499ea2a264cd7f09fb3e4ec5a51d1c55f433e17a33d3b574ac93913351c28eb4a3ad28bd85499e1a55647155d0a9ae2c68305592babe96e34a7ea8a282b4ae2d896f57d8d0c6a7270861d396256534a3f42b2d289faca8e84ecac98171460c5c4d3a762ca9cb4aae84848992f2b25b816a498a92dc31cab0b722ccf0b8897ad21ea66559063a5e3dcacaca1aa9096ed28fd515cd11d28a05599e46af6624634332ac97151464c668475456949c89daf6625650b4b4a4fc9c867a8a1974ed7b574b714127e4e48e97d0951aaae9c205ba7e1522ec57a76ae95728e1d6a998d28a7eb6a13b34aae832c6acdb176362c195d1936b53f0384d5132c687b92f3f5412a6b28678be8254689eeb29212dc574fd515a95cc1b518136a9da3ac69a50a393b2f4b98276558bb3f409d9367b926c48e10c997b31a9d8b1b06484b73555d1571ad17d5659307e92f1a56b53f5cc6345cdad5046343853960c4e55359561))))))))
(br 155
(br 154
(br 171
(br 172
(k 9 14 0x1750a34ecf7336b897f2ea5adbd1530d35acceb226482b55338434cd50930d534d5f037d3b3245accb8649ee5993e17f27ca98608ad18ab98df95363c0a99465e9e232654ce10c73b4b319d056b3a2f4b319d5d428d8d2c42bc5ac579e21e237d9135460415a31a46ad6ce85c5b363c54c54cad16218d5acd564421d730d52bc674c68b998d2eaa98578852c58b34ccf0608c93b433acd87089f574c50c70bf1a2cd95a1991deb999131a19ec0860afe5d5530c597e17e4b88b18e067b3a569a66a9e61aa1da3c8608d523415a46815a45b2227cd537c3045e8c89aa274529e209d37adf9d31bf5bc4f99219d5cc3255d05f9e2b58ce8c115ac083b49f5d419e45adec5866d970c8b0233a644c0b1aaf98b0c8b7e66d6f0d10df17e45857b1619d322569a6b58c59535d48f0644d53c42f4eb1c233633c5ad6f32e6f9660e15cc3857f09f1c2c082359d6f40f245aea628788634bd15a0dfabeb98dfade1ea2f56b674d317f0bf96f3d59d19d314df09d0d307a568bd12a7085fcad3b43bc788ed0ad37cc104f99e37d75284c3)
(k 9 13 0x5bc8d18b30c3cc4f8759866482c464ad61823255f37c19d3aac88d32b41865ab62708b58f306fd6f34c5acdf30c0c93f477ad62a63ccad16f30ce16041666f85ecdf30c37d892de0f56c45ac61b3a2d66086f8d999d3846095a17a30589604cf06a89f674314ce98617a3b467ced33cbd67437cad6756b34c7989d9666ab1a7697d31a186cf9e2ce8518cf64c2ccf37540ad186df8d999eceb320ed2cc2ccd516f326ceb7ac885e84ecc96741b363cd31a3312354bd16a6986cd9d2b48f33c17a679660ad2de6a856966799eeb885f4a12760e13cc4f827ce128c1467089f30d9b0c31c13855f0678c58d13cc5f43259b384ad0cf0c919e9d97a067b3a2fcf33166a82cd8b0cf5fd533dc0c3604df8f327c17ac0986cead60f318628cc9674e166c0853b4c915aca876867abe2fe604c9336cc85ec569860ad30cc099ed085e8509dac4a7aae8316699a363c1e217a6989f05e9a6588d49aa6786397a4f4f104495a3c4d31aa10f33ced0a114a2fc2b4b137cc35ac3c4678788568b534c6a863897142768608ed1aa6f8c098a618619d6af83acc91a627c15a4f99e0d166c33c9f3141a422c6994261822c2fda966cc79aa79834c34da91d614261b5e3523ad9b30e6bc6f8cf31ec88d7afe598c50b318f1e669834d0f0d324cc30d527c3c417a7887996a2b47f13d3042a4ed33d8b54d75))
(br 174
(k 9 17 0xdf0619be28e66c4f9fa274c91e2070d59284ad3843c4564df0a3992758ac9c262827c70ab22d6326a39ee6a866d7527a0951eed493d62430c31c519c234c564ef0eb0e134c21e759461ec2ec5993e64833c564c33bc564e169444c778448f734c2cc6986498a30ceb2340cf34c61ad657c64c64ccf5dc30d7f0bb96f1936a4cf1a61931af5ecaf97533da14f4f16741c2698ba9793ac7baa65e82b2758679e26282b4c91e269821e569927082ee709921926f8789590bbab25d4c9314af0f317933a61828cdf21e5eccf0679e60cf304df2b40a395a6195337c27a5ecad1ee69992069dad5e4ad07ba8e15a57d59674e128437c384d30c70a337c1be7baa63161debb9a62be54ceb32434d7d3f410f56431c3057b4f4f117b2d65f4f70f10a11e25e5770a11e2618bc98b54c10ea99ee6985d45d50f0932a6bb95f0f6648c32fa7582cceb15e31c192bb9460a1674d31861faa997d384bd6043c42bc30ced0bb97a518d10f13540bf30d9d32670af61e21772b228d9d0bb2f60c32fd77674a93b42fcc517b2f2568789aa678ce8674a3152679c21c277a1e0bc959314d10bdb3a193166bb864da9302ce8c0af69e959324eb09e96633e3025ed3d30c33a568ad98a518c995356418abc8d51a5046af66055f30e1936fc67ad6cea266f81467095a0bf2f6708cf62c1c2bd8cf2262f6c997a0c4a26bd9aa61c15a678d554c38443cbd9aa326558879763cd6b3dd3b0cf1760a338513076a26bd8eb0d11aa1d6146579c2cf833c698878bc9a969ceb5d55306197a02e9e25e8508ad3b4cf19f0d35bcc50284ad1e6314d3324192568d398a68834e5e9a212a1462de3998a12a28c5f97a649d61e63c41e669b4e6a8508bd0429d6628ce8bc9a6324ad0c7354e156573)
(k 8 15 0x5d986778df2b4768c98c083c4cf1a6cead666cbf97a186c186742ec6a9da678c35cc3c43ac37c64ccf2b437cfd6043b4758cf5cc166316b999e30c30cd51a63b434cef0d36041790872cc931ee648c33acbd54c2eead8af97a1772bc56cf5075ab65eafa6041a6628ed1c20c52742ea778699e656857cc18c32ec758c73b57303cc629a6192314df1c250b02039986628284c338430cd50ad0ad634cf0e11d65b95e1ee31a355910f31aa0cf3558d6745dc798b73ac3542858d0a12b42c434c6795a1622dc325ed13a112d29aace98e7a863d8d3025fc6449eb2631af68c893d714e68c0b7a0cf2e6e6aea19e1de5d8679ee3242ac8998e569771aa15e5886a9562dc3bd1734c3c443c5dcc715e1e24599e31a244322af97731c879a6618649d62fe284382509a6324e1674bd5640bd6757106c4d319d37d9f5f4302ceaf217a5cd7551d6f)))
(br 142
(br 171
(k 9 18 0x17d1c1384b08625812f61be6486499e548c117a1793bccd0cd345610cd0cf3445e8c95642f44f4b5b02624624c08ea8cd87bb1e59ac2be9792d42d43027797b1a6beae25742f6b098918f16154cb5959604b895d255b50cd17d2e24859d0619216744ec79b3eb4833cef1d63cc33c1de67869abece864d9d19331ec0b7aea83bd9d1be4fab20f367c5f425c6f9936f45f4cd565b50c31532be6989f17137c1a6618ea9be648778cd2b267854d593ac7683353b0ef15932466aa65adb5069ab22b24f9e615f2facf9c2ae98a12a1eeb09790b52d2b88699695642b2909710cd0b78cd3ccd306999a7b8699be0d33cc975a430c69992ce8af84996b1c1565691a12f2648ac8c96d55d3545f4484c90f31c25a8668951792d4384b33dc28c618678c30d53cd210b506992a6a9ee0cd1de2e2629e630d9f0f299f254cc9bb385690c31a60c337c334f31aa9083ccc5382cf8a98284e13cc6a8cf0a99a62cc4ec95324f75743345a97d0ad12a709890648599c2d799d5853d654624bd96b013ecbad67798916b5ecc30d3346c784b8a10bd99a34cef0c337c75abe1463dc2d4649da37c30caf9d617909562cef34c0bd3bcd30c93ac6f9faa98c48c4867b1e698678d309f19e31c69942344ef3cd75)
(br 94
(k 8 14 0x1762ba4d858426c49a8e6796b2a669858d5d0c509518a5598e2ba5986385bd4718e5757b15d28cb198613d2d433ab4856aba6a810ab4a825758534ce105a8a984ab2e2ba6455f0ae9fa5985993b5ed853245e450b221365a8126a396ecb854c9b17e548284653f451caeaf664aea0c957409d2dc092ac90a2ba519922386495d5ecc50694855a43156109dad22dc2fc6289532450b0a09514710a584c52fd5d38430a4f45a97e2541fca10708b557cc79262d2d59812ba64cba89617e5b857926a38afaa61732fcb784babe619a6758ba9850bab3a615611612ea9e8d28678c95d5590126758c3176ce8bd9a66285d824ca99d62bcc90cd31c3dccf0a39533dc57ca3b2215628e61af669aea10a153175284eb324214e108f2822f6ad8baab231e6055334c27c6997b1c262b0ab486155f1465653f0ac83acc5aa64ec679eec28c28284651ab2e64a99269462d415d430c51ca32b234cc5574ef)
(br 157
(k 8 14 0x6155f0a93157d0fd6543b585324668649a234a6142955f0584a3504c537c37cb09aa0fd324f718528230a9e854b4a708b18648668b135a186b898a2be58c60d5361451c5f8c9354df0d51852a6708254d551cf706444a8c56142547b8c2b22ca9922d42545f8d296a0af4bc5f8b3314e13ad690c51de183314df0599be6a86a9ee18a33a649d6176af8c2ac65857b0df156284b0868d771be61c3543858958cbf0668a337c75b761761aa314c31e630a254186d38d389f28cc51aa1a21d658ce11aac497ecf85d8bf1e60bf354e10d533c1fac28bd92a3545ccbd8d52ac3f42157b28cc93dd5d)
(br 185
(k 9 15 0x1593261aad2ac615f3b434cef19116a7583bd593dd750649a658d810ef0ef3143dcd50c918a758c09933856905d8bf56d3f0951791eeba8798f73543dcb3073034cef19ec9ab26287b99f3855d02b252af2778b30c32f62f66898a18669833a314d2a8eb495d04a99d5a4aeac270851c314c95a4254ba8c5584ae9593acaf16f0eb5a4ba93f0e127ea083dc759a6ac8384d30ed1c2668cd3cc22cd5054b3a758e130a5f8b49de30a5c8324d31da30a574ca9c256af21852eaae94715d16f2bac2877aeaa083ccd51da3ad5962c19e768614a98cbaea648b50c92ea609d6354b309099d1c2b48b48709632de1d690b2ab08a3b4a141384a9b0a2d669c908d299aae85bcf30aeb8a614d29d6ac98a4285d430ca30baab25d99a062d5d15967495324654cd15933e1d36b4cfad22b29097b314126214438ad324678c31533357534c1592ba669a605aad269869959574c53cc19e5d9da2ba0c35a4ae98a30a0c554c3155f57432aa39752a6b49922be3166985bd9d2ba629a504a992baab275815b214a9b0a754d68a3b3a695690e0b4e6b46685ad853dd5d384a1)
(k 9 16 0x2cd532144a85994a2d42d2a395b2a6326ae98a57ceb15f58c9f82cceb3dcc90f30f32643bc5687598a64833cc52a42d2628f712a5885a49530457cb534c21430a11e69ad24a8afac63145753f13d0955a4b53841751e6ac8564334f32c43bccf0bb10a25c439922dd6934c768ac8b70acaea33a2f6628a99916142a64aaeab4992758a0854c7990a334334f70b530a32a6749534d6915b4fce10a518633c19a62ab217664824262a8e2ba614ba99218a798a9a7a17767cb786149515a3261923996f314ef0ad3dd5934c185574615751752a49513a2c6564518b301fd852dd532141533bd5929454cac98a12a12a5b830d592ba2c4c50ac92a2b26284a9535d4c913d2d4d33ac18aae8d2a7a27ac29c2c09421a233c3acc314715633cd31aa30a4fce1028d8f12a314e118f3ac12a698ef1ee166192698c13ac1af255956043ac254e11be628d551c28c758d31c22cc778589be64cc505190a668e10ef1d64a839a426286299a2c4568628e12543257534d470708c30e134d471ee6ab3ab483346f8314529be18634ceb0c53858119d09535acab260cd654624d6b3a32ac7ade19a3f4674c78b534d7551c38460cc504a9aace862adea0ac213f0e60cf37d6f16927cc50629d61d6b79a63dc6046293f062ad218a64b2634ab78b48d1192ba9deac82145ecc53ac18aa38eb34c5ac2ad4737c254e1574af)))))
(br 158
(br 89
(k 8 12 0x1532762763a8498c730a708254e134c6f838464850986192ba8bd99eab8b089530a0bb33c33cbdb0a37c37ce15753b3b42c2768f10574a13b5a5027caf58411aab8c0959285953841da5ed9510f2dc2c4a997734c8507515721457aea6680d32c6679e20d32f6649d6c28518d30d308d335610a12b29c85699d27634d890d32b55d0eb1a69cb0a70867833cf12a66982ee5ecc93ac6796eba97a0a3af62ae5499a19e0a933d571762ae6f8c73b479825e54cfd324eb0ab99d5646549cac22c236a55cfd604302b0b4a34a5e860553614e12942f6be9632c20c31527589d875aae7e9921e227618665cc48f155ca933c1b32d6c0aa65bc312a398117ab48c093f0b5a7e498335a52f4146b1a76b082a5810a9854ad6c08bd6d415230c5688117adaafaab9c20b0a8e55ce10ab99ea98ab34cb5)
(br 80
(k 9 14 0x10a14730cf51522d45bcb186198eaf8226b78b7842aba8785697558cab99e2de1528795716f21e182ab9160da19b55ca9182669867682a57519d19d61457d753b45285ecba96e2de5d55f09795f2a630cbdaea5f4a93d43022babbb2a5a416ea395f5d42ba9db0a15f5d4c897f30a2fec0aa67e9d6175324095272ca8b50b1102ba99a79817ebb9862bea997a32a10a5888d1531532ee51cc330a5e9e22b62dc33a5d56951c2eabbabe54c1815acacade2de5d457a8e54c2fa4c98927233a2f464aeaaf9861592b655d9f199064ab211aabb826256f3ccbe97572c5dcba902102a083357d2345d4b7a8e19a2d4c302e96a6058915328e27255d5904c9395658d0cd5f4125691412a6ba89cb125e99e7a9a605eb1217e31cae9fa19d574aca723122b69c96ad282fc5d0eb3b45681749515b0d2ac6ac834dab575391391a65497a2de5a4b19392d58502deac95d3346143ac2fca31a6c09fa4a815aad86155b4e431254aaec096aca8614b51850a9b0a694bd31c564c08ad334a5384484674139335992944846841526489f6047690a7eb2a2a62c4306cc8a92a66684f8c33b575011a909621624d8d330c11a6199a0b11aca38a3066936234c305c916698368a5624cf0c33b4312769527a8708c084fa76648ed614df)
(br 71
(br 206
(k 8 13 0x758df1a60c355c384953b42762dcaf9d67e9922fc608518ed1a66f8ab99e428609950e15a4ab855d7d2c212a705810af2aecc94a0f1654588ae91a294850a50c355caeaea668384528d36943dc34c788f733c768699c2c2855c850cf04aaee698c33bc76aea5e83cd6f3024fc5bd690618c95bcb705a4bd042ad264aee6985e861ade4fc34cc75ac5a4564548214234955a4c934d4703259f5a444c61af6356ba8678699753241cc5d8eb2f661ade4fd5f0c9175226668cf18919230ca31890bd30cd355cf5)
(k 9 14 0x648a5056c77a76ae95732470b2a7e8ae8a50c097b2153b0a50a533c61aae668194cd192384bd0d29a62a61e25e82f4c91826990a17a2b62f4e12942f44ec8531e76b0a1c22d20e155cbf384d318633c788c49d6adb02498be834cc4ab6c09692ae5e834c30ceb56cab95e5a8bd96b2de16b55ca3b0216e2bebe857d7d33d630cd06d324588bd312b48668264c91b411a9c97aac8618d32f61a6132afac6069ad6ab9636043c45f4a39be1573acc9042992234d31573345ead2322664c09691395dcbeab2d18366beaae2deaf8ab8ab9922f46255f5a45a467ac627255cb589caee272c0969565973d456454c574af0e13f5810ba96333c61812a69b1230a9c8b496a708ed2f466ca995f13e2a61c2b595f30d570df0ed0851fa6f8c29c2ae82d4e11beaba762d25d430ccd17b1e228ccf0b508d0812d4cf0be96a264c316f1e62dc679722a42ae6185ab12177565391472a6ba97a2ea186ab8fd324d305c99e19a618b11526f9eac58698b50618df31e668e108d1866995e1872f65d424ca9b566984991318628e12a709a619e34cf1604bd1750d357c4f8b585a8b597a6983bcbd0b53b55f0b5384c305e88534c30cb533d5702543f585324eb0a999230cdf077855cef30c9516a37c58ca51e66682d5632ae67a762be5645ac8d04babe2beab9861865b8ac9e62ee58d5316f57cb4957085564a9992175324c33ac55ca99590be96a644bd8d357cc70639e615f5d47988d2a669869869aae54cc333431c2be5d8c09a6b7831d5f17734c61ac62b258cf707f0c32ed7b05c8b534d5733c22e54cb11561212643bc639626185d4a93b4df3d5af))
(k 9 17 0x669360bf2d4a90cf0548af92eab9862ba58c619767684d97514e08567455d753b47e99218612a17a2d27a97526cb709793630caf0fd2fceb01527a9864d89d8294c3334bf0264c33d47e8ba9853b4b902a4bf15726c850fd2bcc937c3f45a8618a98c33c43c4bf2f457ca0989054c81312678f30cf30c9b0af16e1fc953d4d304e4bd694668d2989302528b50fd2762bc15e6997a14a3125e8b52fd853842342955705f8d32145bce13f45f55b2be5483ccef55c55d990bb89b15d23478b2a4285294e668ae8a51a6384ad0851a63b5850788a09a61692babd8d332470b0a5e83266797a37c698ad19a177334a55d434c504504e10e12347897a304768698e13241c2638f70e130c20c60ca30a308d55c60d0f30cef1e60af30c469a66692a19a33c6185f57b34c60c61aea1a60953242545e99ab4a8e0cf19a34c57cbd192b4ad61622f4604be99a0469a65e8679622ea5a4c91812ea5ecbe99a4d8638d309930c9556c33428cc90a333c33cc49e610211a0995acc32f4648f334d5704d88d2f430cd30d30ef5dc30d5f0812c434cb73342ec758ef1a62be11a6992a64ab27a8678b496b0c91773355d2bc13e6f8788ed33c334498c334c10a699e6ab81dabd99e3cc214df1c29d8bd8254a314a2725a9c21866687899e1861e23dc0fe569c2c28bf1892d4d307699e34c75aea5e8648cd0cf37c16a40864952698272668a330c2ac7899e09c97a54ccf34c564c09691813f4ba9924d82be758af9a66492a7ab163587a8ef0f50b72ba28c3d4ac8baab6c19de5d8639e605eca33c4bd04697d3340ba1de519e25e83bcbb324f50f50f52eced0bb0ef2f451877952528b533c24c9d89d9ea1ea0b557ca99263ccc707a8ba97a4d85e96a3022beba95d254b717b09b2d4af3ac58c769a5028c9f55d750cf0cd3b4f537c19252831da52f46045e95713b694b53847d))))
(br 126
(k 9 17 0xd28ad96a70870ac604bccb9bf0dfa5ec99d60599d6c09ee6484ecc937c37cd554c302214c78df54ce1057c645533acc91a62766a8638d317e70ab6b48778e10b51ee1a6778eb18a37d472c625e4cc2b6648d31c2b489d8bd1426489798a758da9c218a6f84bcb799237cf558d410d30c93d55f0eb1c234d570e14e57d0b318f14a28eda97a5cc2bc5e98a0eb1c2a3b0218a2cd3b2ae27e16963c9d85e4c96046bd9154d850708cd2ae548ea8c52f4d692130a3559d0ed635610bb9693ac768649be1be6a8585770df2c415e23cf51be6a9a617a3263d4c09923162a44bd9330275834cef334768698f73543d4df54c3dc1a65bc354bb3d4bd16f18a778a995f1aa648ed0a395316116f58ca997a5cc142c8abe674c93ac3d4df5040509d637c4f9923555306049334d5f55d750d30d30a154d7516e37c11713e508af066d7b28d3b1812a64ecab37c10e1d46fb2a28254c6faea0b9b0a316baaa67b8a99211be629a610e2ea5fcf71752dc2a6c08c08c0ab6628c98c5675471532422e65fabe32a9d9d66484f85785ea8e54cf70b355c5ad7307b8c597324cbb1669d9aa18a2fc6f8639aa0c72cc5d99a768204d316e27c15a649ee1732a4bf17332a08d2f4509a634a33a5098e0b314434c8d0b75a46a4a13349515312a12a5fb0a14e0a3b3a69956057a8e6997e2ccd53855d)
(br 122
(br 190
(k 8 14 0x1830b595f6fc3bc699e619e3445eb122fe226c584eb3a2becf8908778bd13ece99a5d4c355c19334c75b2e2842f4624d10df5fc64d713146c45fd897045d55b0619121be58866942274334ad0bdae26286999219a1426997acea8e1921a24e830c4e9be1765e8c92645bc57cbb2de55cb1abe2aec59be0971427799a5681425698e3acb196e06f932d286893a334c50519932de56864c55cc9b7e5dccf23412e234ab9322ae67cb78ababe56986698628ef0c50cf39ac09c91ad765970c51d637d5f0c5aee69aea2ea55cc0a66266b499f2665a45dca3335930cf0c357ce0ade09f2be33cc319b28d573bc754b485eaea758b495715757c3156f37c33c558569862ee204a106195a648ba8cd314302bb9692ea5e8b496f1572de5a4cd234d31932de0449865e9a637c4cc235692ea186b799ad2b3aac8b78674d32b62b66782c54737d690589be186c48314df33c5acd358d41)
(k 9 13 0x15a61866aa62dc29454da12f464c31c7b8df54c5dd7b2de678629533b416e2eccd1be19a69abe0c5986a9ac6142142668bf8b9b5a2ee6698a1be33434c314cd19337dad6741a6d78c503357734c75b3a5e8c4aae33aaf82f58956c15a0a1624bd3c431ac5b260d318a5698b37c16ec599a322afaa6b48d69630eb2c634cbd0509be1a63c47797aa985eb3a0c758c758df3b43ac645630eb31437cd69421d6ceabea08768d69923c4b497307891e35ab4b2e32e5a45a4cd0c93b4c50ed694324568558cf1922f4272bb9a65082f4ef18d34d8b09993e628ed6141e22b4769a50ad34c3b4ef22c32e5bcc92dc0c79aa5dc8f34c55c0f25889515ac59de1a6af9a518a66b9a1a53547587887919332433c768df2841467899a694c50cd07bad2314d516f326bb85dc4497ad29a619e3b452b0634c69ade678bd04cddd284cd6e4294334bd16f19b55ccf3c455cc906b44fb26bbad206397a5089996933452b4a7786f867834cb999e63ade1be33469aae3ad5f67559))
(br 118
(k 9 12 0x15f0c71d6708799e6549c237d9f21430cb18df5ec33d0f17933e75a7633e3857331434a67d3b354384c495f55c33e428bd08512ab88b898ace8cf99d5e418a8798d2f6b08598953553b06a98616130cc5166ab99a1c26297b30a30c354214cf3345acd297d33d7b0c357cdf06f8d55ec5eccf2ed3b05d99e05099e8788b12e2ecc52f433465427cbd84fb12788c4afa62837cf13555744c3545d8c998e0c31765ba1e192192629d615f67c30c4a8b358c694778e143c314709d69d8d282a6649393acc52f46743bc6fca98cab36cb8cbafa628ceabe13e57cd555d5909999a33c30c548b70bb3bc14158d5f2f63bcc91ab31c63454cada1e2d4bd86198e2be624a9ac66797a28e176284ef4cc87ab254c57c5099715f282af953314eb2f66483ac6197a638618af8c5a822beac9765ec16a6198e678d68c710f5742dda53125ec3155f355730cf0c306a99ecb8cbaf6b5818a4b98631c12e33cc88b530df557c2b21a15749f31433c284679e67784fab2644c30c36a430c9357c33c19ed4986bdb360c36a4778cf54c6a58955d75)
(k 9 15 0x51c5bd5970c565931592cc564b58ac99a69844cc51c22b2699be18608d37cb30e164c9f0c50b32423348d06199a708d35ec0952266293e5ec699e20bd96b44c9b1c27b82dcc71530e1316a39a61a633ca99ee17756456427c91314bd89f97b57c5ec30cf115934c8d057cc31c205faee51caf9c269ab2b48ba85dcc716b34d1350423424d6b0ab34c44c5a4d351cf7674bd0c98bf21e1862cc30cbf2bce10878cf15eac9c2bb870ad654cd31530d333cf72f605b893384bd8c534c24c971761c263abe18e38410a5f96f34cf35cc31c27c2bcc331430d5f08934c2d6618cf5ec5ec27c1162cd9731433d7b1a6b5830d9754c44c1dc4f986af9be19e1a61a6bdad67b868465465db55ac34d5f5a4e10c596b34c24c34d6b624709e6ab805da2662926126af97b3c451ce10af13e2ccdf0788e128e499ee10f2f60b333cdf44c326b4855c9b624bd9eeb584f8abb2e17367462c6fd855a42ad7938437c5d8c2ac6afab22be1eebd9922dd3b)))))))
(br 120
(br 154
(br 106
(br 174
(k 8 11 0x3ddab0acb3a33ab399621e2ce678cb0bb8cf24cbf17ab98336b38b591a1a166d59674a385648d5ccaf09b1962f429c5eaea2ea34c9515f19d5fc67419ec998ab9879887986c5ab23cc69b3633c9319b2f5a90c31a6af834d9f2eab98b58cf43cbf1a912a13e33c5cdbf17743d590bba1e5f96617330e5d4da82bd736356b0f331a1a630da9069a2ed0b3615e32c64c93187336618d319b1a9254b36256755c33e2ae60d8b2f62f6b98ab99e5f8c585f8ab61cf707b8cf65d590afb5217b30ee18bdae660d9d1871872558959d3b)
(k 9 18 0x64cccaa628e08b50c6447baa60d315ec8843aa661d672b6b6ade08559c2142cc61ace1862bc6459f19b6c47b91ace859c1362c46d0f71a64686790aeab3a5e8166c897e3227b89d8cb1a633e234c359d8d09f16a6a458815e6186d17a2d4c37046797e26c19e5e8638bd2c4d31960c98da2144e9626a487966c88688cb0852cc698b50f32a633c66c69b1eea82f637cb3196cdb1a19f2dec897b0f363c66d8d2fe33cbf06796632266cc343c34c6184f8b598610a2bcf31265fb0eb38a98cd8af30e13a5f9e617a699eeb6aae0c331e43c0c33d58d644b9ade5ec171754d09da2ee7b59919919f3265cc326c897333c2cc61aee17730c5ccb3235d5067ae6f697f0e4ad657cb396f2ee5fc9d67430c33a65ae6332cd865abe05999e17e61baac8ada0c30c32942bcf375c30c30d5305798646b3632219137c5797f4ec30c66ca9b22b3b5e08d66c6455325c33c6444f97b30c65a1e1662c44a99b11a698674c306797ec88cb57d8d55d5919f2b26a4ce87a855c9db9a17f116c89ea2de19e30d772d6ce833cb31763225bcc35cd5923437ab38735915642fc32c59887ab21325fcbf5cd853b41a633ed490f0d366d571962b62cd73063d572cc65834d8f2fc30cc88cb43c2d45ecb30b515e5f857996cd85f82bd9d5acc7b0eb3832d670f31a6ab823557644c39ee1911912cd570f532226cb98cb17415e166c3b523e962b6a8a15613132cb51732c41964f865962ab854dcd2e63fa0cf43dcd55c5cc3cd57196ce8309872e657c59ca995f32c54d0f15f1673cc372b396619e32d0f55d6d1f418e43c59aa651c18aa995f2b6564a19222ee21c698d493630c1f46996619d3526992aab97a16629c5f8678488b530c6f825cb32fc59cc755c2ae5988b07931ccb0879662ec953b575))
(br 94
(br 103
(k 9 14 0x1860675a519d6359156432269abe1625dc34cc351d6f0a32e60c121cc30f716d4f443cc8ab21a62cd755bd530b6a8e56c714ba8c32e6acaf60d4b4abb97b4ed9d05f986af97d0bbafa08730d5f5d428c43d3b624a98a99675cd5d0baaba322b696f0c7ab65f5670b157c2ce356c88d78d363caf82cd0f1a628d735d553067cc9b22b38df8c8b1eb78b78d32f6af85bc5888d67430c615a517b28c2dece962dfae61a51866cd0f1a6322b797b19164d7716f2ea322c28ba96f5cd535653907b96615328c2bc21ca330c6f05dd712a6519750a131c8317118624c3f8519665f84d8b12a635b1618126d3118f59c2444d8a923c2ead89662a62ce43aea4f5b32b60c35d59d0bbb3ac094269870caf326326518438831466185197e1b321cc7832263db321cb108f1422cc62aee2f6132c887bb123164f4285915dc59d390b32c48d0f530cd35f45f57707b21c5893b2cc4d89317516aa985b4b8b124ec68d772a651821cb10b6aa6b3848aea1669e84897e2ee51986878698284d35dc21cb113d2eaa982d48730c30c5898eaf8578b10b12cc34c34c9310f19134cc31964380c31625dd7d21c499a61a65997e2fa2721665c591062b7e6d5590ceb22beaee08d3d4c315931659d5306a58b186a9aea2ea30cbb98b51ca35cd57)
(k 9 17 0x14604faa64b87f15357c28cbf55cb785195917e99860cbb96f2e6ae86296f5643155b03155f30c6453b55c5d4b697303f966c8858abea984f85194760c2bac095b2fa51d3d05993eba827d5756424c6584a93eaf89e82cd91564ba887946a983d8998a327cbf324eb0a334a0c957c7f83e93e30ceb31c1475bd712ae28e56cabada17e9db063dc32d672ae0955dd7357427d750b30bb2547b8cb6ac57432d575fc2fe2feab93e2febbab215913b2cceb1592ec7b91a28651c33a4297516d2fa8baae574a316d13b15d56d8303593a2cc336ab8ababe5bc55d7f1572fe5dc409469cab2176304998ab83788f274a359c102ae84784e8c22ba5b4814e45643081ab125b4912fc67459851cab9665faea27228651830466ca355c5756f59c04e8c22042ab3a122c888d4e5590a317f5bc245575d48730c684c498d1ee09d305673222ba182c6ab21ee2ac22cb30ef28c146599d6baaa66882fa468bbace5d487060adea98a99472ea2a62ee51ab20a323c50a7a2c404c96b23d5715751ca98b7aeac885dccdade9c90e0aba8e4e4872fcc30186acade574c7ad616f5657728e0852ea10e61adea995615319655c872ea2542645f97510e16f2f6ac9751629c986af8b789c9752deb98acabe1675bd4714757404297ec8ada0b3624ae8cf96d2decd98f59c18f4e59d19d16f30d9156419b14630cbf15eb38ea98d6457d04db565dc6197b19b2ee30ca35d55745cd3))
(br 118
(k 9 14 0x2ec5bc4f4645591912b24faae27613eab973574b3014642b2227d572fc0c7966a99260933228784f97e30d575d40855cc628b30a90b5644408b32842a44d8c32fca315916f5cc30d5f2ec54cba959514af95d189302a994215315330d672ba142acae609e9523155d4ec6242cd7718926c4f4624b9946a989f13d17728c930930b51892a4a10a13045dca330d5743ccf0cf0b519261857cab99e0913157324cc70b32a628c27a314284b39526184e97e15930c28654a7a1425f89eaa64d8cd830d874f451cbf13d644b30638bf16717e6195211761ca98a98c366cc528d570cd94610a4f851aa6136314c306795230413a34986598a393d13d55c31461ab203a986ab862861aae51aea50b020c31462cc5faba2a62cc5749c986b3859c2cd9d30457cc52f6ac83159b16630d714ecdf021c85146598328a990a4f84f93a18654c9e828d6d0b6aceba866d811675d53d0a12fd570bf0abaea50ab62aeaf96a2622841f45d4a15cc54c618c759c17321c6918654cb317718655ca9abe042a7a5d4afaae2be508abace4f98206791616f5cc8756421c4b99b59c5cc30c33d7359c27d5b19b1d64cd530c713eab94618e21d5f314cb)
(br 122
(k 8 14 0x26c598bb05b45b55716d4e4df16719d564be9a24e83c855c675451245157b2c459d7d2e2a2828567322ab8b6aa6518388514a34e4d10644d12da9c85bc529a20d14e4c5675590a30d1564d32349e98611a11a7b8558bb5641862ac8d0ba1572357328c5cc5cd4516d159634166ab8a35f4b98166beb622ce112c8b3a05d912ceae6a291a16d64422cb98b35bc28cb98b355c8515757cb11590afab2c697d29434c5b44e423427246aaeceab259d73058a8abe98a67806d34a30d3d564b8ade27abe8e2836ade6756d06d15f336e28678c89861d64f84285cc215917555901e59175433c855b48d67433aac98116d57cc386188533a605914f47557d55cc9)
(br 90
(k 8 12 0xbf30c5bc21c618baabe65aa618aad82dac885889f2a6ba9920ccada13e57c79aea1993057d32426257ccb30d3d55c2ae7989d07d2a6c68146499e614655ada09310a7991a1535d4c93445cc2e6baaa62ea21d7528c7d17559cb8ae6645572be1864991a4698a578cb07d2854516f56c624bb8b105891a628625671620b9b9ac4aea3e86288d30d570c357d7d054ccb5145bd472b61535d4a3ae657c54c5cc93153126438b995ea997d189644b98bf2cc1664197317e798644b9aee59ccb0b317e61aaeb68ad843d8154c32cb7abe09f28c498604a154c5f4f305f8a143c638a3182618ba854d7543c30d7d2cd574f4cf)
(k 9 16 0x5d42349c89cae61a65cca10c34ec65a8a0b398634c59c1466d5674e4cf1b45cc798798b1735750b31861866f8578b334c59cb12344eaae2aeaf8468589826246a575306adafa2be2aeb996f0c34e4058a72b395f0b113930c5ec59d3933d575f43366fab23681beba98356c2c5570cf04e4b133d4559cac8fa186514b88798c30abae2186a29be0b1514d30358439865cd452e2678b8b12b3864d9b067a725142722cccf55d732de0cf5cd995648d67433c5d43cc33c34c66cdf6748d59d4517551cac8192758d35bca28acaf60af3cc56ccf4e5730d3abe19e21eb9aa6c08618b119b0459d631d752e6a9833c5d514cb045c67a72588ceab25d427d0f09c8cb1892724698611a798659922f632ccf59d575b42a4c495232c598f2ce848b1234861d7508b6745d4d32841a40d20d29c9be508da2b24e460d9d27430c3e82a432c7d6057533a648518284578a34e45145ccafb3aac84eca3624c32342ae6180d2518ada7661843942146579be1926593e09f1422fa5189b166ab82fcc32bc27255cc334cb9a2e30e2ce61d3b0ba9891a44e88d30c499fe1921feb98c31a632cab19d05185193e2fd5704faae9d9a232c66cdd85791a2ae15eb997d21c649a679859ca917d28c4d86f8c71a62fa519422ea54cc901e4af6bcaf95913905d0a315e9cab2093564c15cc8d33d5d))))))
(br 158
(br 102
(k 8 13 0xb48205395b41da2f4428c16949504098621428c6457b1395b4b4866d6d2f60b32156923430d5f2fa679ea0cf55c5641663d48910ab68429de2b5990ef254aeb2a10a57c10a2fd571ea57ccf0214810cd90a57c4a9dacc95d26ca18638518b32a650c7f12f13e2c4a983d4810ea619365e85e85eaae1860ea5eabe18618664aba0bd30d432a677aea2a62721926542ccca9024299e095654f304091a10215eac96933c8d2144a87aaa65584e45649c91a679532f4204b1051ab26180cf162bb87a9862be28d532042044a992cc830c8119e2be2bcc95742045189c8f7196a98408ca30ca115628c4a8750cf215771472c4bd5d4d3)
(br 94
(k 9 14 0x2d459d750852f65d45a9360af86d3d41ed853249c84c4a9b0a38a2da598c295f674c92142ba166b498107561427c850a99365a992608b184f9410952fd471432b69787f9960a92c613132c93324a1abe19650d535d40b1a62674a95d4599867584d82be54daf262ba9431420fe1824d92a7598e12a0870f75057551c5dcaf89c81423688b2648f3d42fabb82455f2de9c8205775ec34abda8e2f6b5aea61810ab78c331ec286187f0428951fc875d5530ae95a4e4429530a13d41863a8a090a54d7512a559a611e11e698bdad62d2b396f09b58c5bc43d812c6a986997b57c28e57c28d5363c2a651ccd9a528c87b021a654c7f146508c885f2a4af851a1e152b3aae14651cb38b3ab658c3bd531572a62a6589a62a6a082a4d314e26d5f2157515309357c5985d8174cb142498ba8a096d58ca99461422ea5b4bf30ca90b3234b50ac80ba5088d34d572bece8b78b795f6346945f58d15b2b2b1af62c6b68be96f60466c418ef18d18131ac897d34c2ccb3ada57d572640ba0ba6995f2f6cead216631634c7f07d193244ef0c7aae54cad93613634d5f09b0bd85d5dca99a650aea2de5d45d4d31595ec175284d31632ed5f0cdaae2eaaf95363462caf9675b5393d4cf)
(k 9 15 0x6093b0abafaba9660972a4cb3241420754c4599526594311a618648af97d55cc717d1635ec65d57055c996c58106bccdaaebdaea14658ca98ba2762f6ab91a1671752ce5499613132c262658c32a4654b30c15f5570d996614e5791ab6830ccb2a6276b1849b1e186ababe67823457c54cafaae4f8469532acc11762f6ab8712cc6097517528426c6146d1910bf66ca9966ba9851531662eaabb025490a2f6604ab810e59aaeb685dabe5a99e1435d45f53b17b2ea2f6644142afaea54aae2ea6783053b142142c096a61819e54cbd9525b4a18baabeab98e1525b45b412abd8b565410aa98c30ea2da5ecafb322beae8a992abaaae16a2ba4aa766484c408b58c63a625ec9f967614b51852ceba8c28a28c12ce167214b35b4262af85b55359cb51fc0ea57c50b0a10a2fa57cb695a4089896a4d9967685f45d8a397d1fc30c5196d1662da4095f234cf0d2b2210a16734c9966417434c2cc85152e2ada0abaa669b0208d16a55c995f4654ab8665572deac8d2aface8578d69562ccc89a533a09f0ce8b25990a0924a91a166255c55a405a8ba4abaa2b6286a98a98be5a4be83e99d12a50d5f2ceccaea648d89592ea19e2ea0a355ccf18e408c36644a81f44299232ca92c4f5)))
(br 122
(br 182
(k 9 19 0x176778f73225cc50d692dea995f2b6286ac8698cb22e27d5716732661cb7856ac6a08b5a7e1a62b5470428ab34ccd07baee54c2d2698eb51c64cb3a82ba9920a098a514a39be08d3acc92c41621beb3ac65bc2f5751532ce9982ce6299d5055b16f564644cdaae0b1674ba8990990df2342c42c57d2ea1beb390256a8a2ce0711b45eb8a1a21a215269ace55c58b1211323cb38b796928a6f95a1672045e8d15d547044855d712b5473340ac97a11e5dca395acf9a61465d4d11871625d56f04796f5d45699a2ae564334204bd5d4ef17b15913218359c812b4548ac96b28e28e5648d2c4df1670ad3345a97557d430334ad8cdacebb8b38cd57db30af8d32b4468116468da688369852f4344348469022745e99aaca72618cd89f18f0d366d6716723461d7f2e6b597704696630c588369712b416669b225cd53514af8568d10ad1624cd5356cac85c4c78cd9712e6b5a8aab84e8dcaea1660ad59cc316734c30a8998e18e7b8da1223dc5897a089162a28c75c5410af8629962cc9f4fc57c5586690e0af992669862a6c184385ecc92d66186195f24c30caf59c31c11263b322f4b10c7af619b5ecb4986ac8f750c2c45589f1a222c19aab84595911b1beb38cd5a42f5751bd13e9986443c91aa285599103c9be2bd9b2e6bd9863dc11e5984595a16f1b4ab2e22bc2cc244ad0cd2bcbd34d473540a334d630c4ac67b8b196767c1ee59d6364c2d45f4b11eeb4858cce922ba86f8b39ee1ee18a698af16930c5a85f56916a59ade36608d2bcc31755cc69af61ee1fc668c30b319a5785d46696669aaea3828e21cb31862ac6d0674f7146469a211a5a8438a33141464081464490246962a2828c8d2b22b231e565570cdab2ad97a11a10e5eabe0a363c0da46ab262858ca32d42f457cac9022e6564ab95f63ccd4e4cf)
(k 9 16 0x18a15f14655cb39020a32846b56734c204a530c5a4565ad1692624a9472825c4d504a87913128212aa39a6d69921a22b41222285a4c7634d51f41863549c869a8256b3a0d32f6142ab86287f2ac9112a439a615e7785dca11562ccf75a434c649d6a38559a66f44bd7b1ee6a8a99922d21a6bd8b530c30ca99d61160ef64c578c35a4b39a2a1862ca3864d4734d690b495334d671430cf314146679a6b18b3abea0868828d772de698c994634c66d9354cbd8a9ade50456c64d732de5ed590ad9a6b38b994115326d6333c21c34c5d99eafa725e85ecc315628c5ed47064abe30c3dc2f46a9a63225ecc351cad8ce8a3b9aacad20b513634d5f0b8b2217acd8c8869b36eea8eab8a1869861a86b495f54c2f45dc34d530bcbbaaf85520418eaf85eab63363365e973564cf4e4cd061875859d7534cbd0bd19e558d88b3aea624d106995ab8828ccf1711a6a3aae0c3abe62467a76adad234a57c33c56aae36ab48ea9812de0698cf755915ecd28daad2a3866d5734ace865dcd5d432461a66ac851c6f8cf0ad17a69ad20d359c18a97ab6b78ba85eb1217a314cf1750bd33cd358d415f431428e565ad2e22a45c4d30408ea0e2204205476b4204518154b1146778c55f4102589132b228c8d13b2d6204a3843afa548b88be91e56454d852ea3c9021025ad131771592bca30af22628ca934cad0ac9914e4d116b0898a31d4ad1322a45646b4564752b42b4a937c2b2ce9a2369860778d15f42c4c51f433abe9710ac8da6287b8bb1465ecbe9a24699e1762e24d8d68f71970c350c27c559a234d593222b2bc8acb1a1664a8a19c12f2644b9ae2468ac83c8b783ca8e4581c44cab2558951266984a91a069ace1e424c11e3c92f5acacb0a2446d31439a16b7058d5c45cd790448916b56950cad35545))
(br 118
(br 162
(k 9 14 0x25e0935c5570974ecc315613e5d822cc52f65f89f8bf17155c55c29d2f50c4d855a3e63859cb995728cba92f0a113617d5d44ecbb2a42ccc70c71672a5575ec17e6086445faae2aeba9520c8952ba847ca92fd735b43625d56331e2729d82fc2a4aeb3651aae1462ba488b384998e146ba9522ac59cab8c72b25985eca31fc12f28d632f65bc8b5cc5e447cb989f61459d71043ace2ce51861a5e548b98abae2ba95d43cc533c1465b466d7b57459c54c61a2628e30cbf0cdafa19ea98509865195206090a4d8899663365f8a30a333c61ae20c12cc21ca10629422ae5985093e54d130cf28c3145497ec78a38b197e22e518b1851966678c8aa68f8ac8a92f22faae860ae2146146599130548f6354bf0a917f564322c3a261525f986bd8ac8355915c5434ecdf15317d2b42b55716a182b38b691f262388d50b5214608ad142c2858d1f2f2b888f979142ae88992f2049b0baada5642feb39795740ad1c4348795757d0438b3574574c75cc1635cd2f2cc4f92f08725ccd97359c21c42ab210a27c8515a2ac4b8e21a466cb99228985d43128c6c46a9751e5850458871e43e84f87921571314cb)
(br 174
(k 9 15 0x2f6075a76bd82fceb57cc90cd31c950a1179142658c117531c5d4c9064859d5f32d411524fd851753347509317b55c2aca98a9b5630c5049fae6234504658c727e4984f893196ababe18e23e55d5326c2fc57cad0cf2cc4aa766a8898cd0c49be186146cd94257cdf60430c8f8c93ac5ea8e19a6584f86198905d4a130da906196d27c30d7b66c336cb9a91a95ecc4afaa3889996ab8af8eb16717e1562ccc715337c5d4eb47c33cbd053aea2b454c244ad44c1a4a305195a31c7932d410c71be142668eb15f1fe32a5fd5909f334cb4fc55c54c8f8cd0cd0a323e67428d57564cf2345e8ab8bb9892be10e28d7519b2f65b4d28d0abeac99e48856866c6855f15f166b39222ceab90e3341e42fecd953244a332c3cc954e45cc30c46b3a0df60d3910f2723ad7707591a608489aa66cc3ace7146085f5674e45c4d5056b0ece8b399e33611a355875e41165f87f19eb9af617a19e1aabc9735645eccd0ce916898899520df196568a959c4aabe1862ae658cf055d7b33c878cb28c12a32ca33ad974ecc5)
(k 9 15 0x18e6f4bd85bcc518917319e4897a254c556c5dd6715b58c0c532d992e618a5e8618ccae6acabe1735646f95f50d3917b55c09515aaf94319931433c628c70a332cbd4e5530658c5b4a65c58d6f2d66286291f10f62cb1b123126cc54ace50c19ece833cb7b0ab9808b67d9d314cb57d4115f08f8bd314b984faae2ae5f4b9af657d5951c1537142e2e299a2b465864952157335390cb2824d963504cb2f4608879d528e50cc90a397a50ccd0648cf0eb305471473359904599e37ca1867a8254aea3025bc99859cdcaeaa093f6148505199e2c610e67828ccf226ab96619e5d83f8a92825f85e98631c2f25f8c32b659ca08bc9412ceaf8afa7e1322c65bd133065d457d6754ccb09c81e65f90232c851fc4d88d1391025d489334b508d2a62a65d4a90b9aea54c46d4714755c244aba726782fc8502cc5045d53928c6921409f5d5412a409f5d4b190a5ec9c9226797a2a62cc51813e42ae25d454aae6f851859d5f2e6a98244694bd4e55913955c9f89f8c28bd08b54d752de2eab1a826584e48d0cb21432c790c1067982ab89f996b899a628618a099e31c0b351d1b0b337c2c65997e0c52ac54c9b31d1f1631632e69f9331670c55d54132c27c668afa7e19699861a8eab8629430214b333431c678469862864dbaa286c684d9432d5570599be31d1f0c532d713556d)))
(br 162
(br 98
(k 9 15 0x6796f1b4cd8898dcace13e5ecacb5ab48b983555934c950b318628c8996b25e13b5a41cc599395cd5934459cacaf20589be06925e6097533ca90e08d2b882ac2acbd99e27c693441bece84ec58d732ae27ccf5c44e41fe33c930cf1563cd3b304d1234234ba8a9179055cc1734d4ae21d559c116675672a5c107d2ead699e1645d07048d09f08b33c5a467af619e699621a6167704cf0cf2a45d67424c71079aae2ae0a355c6933c3ac28ccf1e69d8518ff284c10b18b9ace678ac9a29c8dabe83c869822e519621e6698d69863a8b894a1675c4276b48acb3ad697909313e5ed853543fc698ab85ed3b37cc35f46d0ab1ad3cc1343a8af30c5d4bc84ec5791625c4d3545a4ac8c31752d20e6ac9aace83cc75186be8186ac97924437aac8e2529a204ec379161be4389330c752a4ad1750da2b433a37c6d2e22ce6891a0da2e659c6891a5d4cf0ab99e0da46833d570fa2ae469822ce9c834cb12b57d06f9fe1a67983057d2ea3526e4b49732fa3699e1625cc678cb6b42a458879982b88ba1a22e2344468ad63c3cc69a8e08b9a612659ace0b359d530df1a6a3a3e18f2d6c3868b36336b8aae043aea44c5fb4e28e69d715cc0fa2c8b3ae22c4cb3556d0c30a11952fa6b46933c5ac2e8498712b4d511a568f322e27c30c931ad04995e468bb8ba678ce8d105991a679fe04995ece95735464c69a8e0cf2340f2468952bc65b3a4ec705733546a5955ac08d5cd9719730c3cc2b4c313933d7b5f5670ab94735451c932fa037c6991a578bda765ccd50d532d6b13b12655c14256afa51c15e458df1a6b5986898bd95713b5a40ecad65dc9d9aacbb3a18b4ec5dd9d69430a8f9575f455cb78d6af635411a33d9d2fa654675ad65c4e4ce8d5695735655d)
(k 8 13 0x4ecb8985071254ad0abad64ecacaba0f25641a15e55d04d344ad31a0c3564c789d95af2855d7916716b6855d674053966579e62ec9523415e6182ba57a265acb3049aba2ec5995a0599e630c49aae688a988fae255c4b8af11679867ac6196a9b1e19e63ca992615a2ba658705a919f66d575ac9b5b424449849b5a091126c2ada23e3042246f432244adaea8792b5710598935b56716622e568932b2166a3a3e0bcb2206f644b319159c31ec8b82b6aae3688f8c2849a3e3884cb3a4a85b4899592cc564a70598b2578ac8b3b1a4a88f8952b48d0ad23e5cc59cb5aae23e4a8b38ad2bc2fc4a9262aea38675a5067b3a12ad2ae6acaba698345cd1c10975c4689731f47345648d2542ce1663442bcc312aac91ace861971022d2f186b99262ee564a986b5d55c51f0b318615908724cd112a5da762b25c4b48b5959344af2b45c454c931a12cebb854cb10b315e2ed6763c63d6b5b543))
(k 8 17 0x18e57c5cd6902555f19e34e5f9263062a67b8d0aea59c12663abe8f8d08c92ce17ead9960af44c64834ccb18d33e61c87926af8578d31960af314930af1264a857d850d367cc959d9d06985d0950c56742eaea4897a19f57c26c628f2ce97509f2547b95e2ea1767b89509b31c59a3e08b18e67d9d13615a6999619d312174910d3254625752f56b504ac861c4ab42655570438bf32c31257c930cb60c5993e0c98cd26d6d0d2ab2628c1abe55817e564675692bc67cacaae62855caf1964d9733cd3f19f0bf17b59cc519f57c2ec67c43d130cb55c55c9530659cc511a4982bc7b92612abd93619d60c6955f0878af9be8996712a628655672be5a57b5ac55c7545a4b8b6abd869d1f0912d262b4a0df19ec597315708d19eceaf25ed5f5653b0af19b37c37c66d7b314af82366198a34c0bf30caf1ee34d7b2f41a6cf97b47c2f27985648d15f314c3062986cd8b4857b362f4d316d1a65ecb355d47))))))
(br 135
(br 118
(br 157
(br 162
(k 8 14 0x58c5995d1912ba5192f226cb95214655cae82ccbb5653505a9662264bca9272574c533c7784e46aaba27aab8cb85f9aab186aab261858ceb1462ae58c2a55d0ad564c31790a317e5a86182fc2b5915e4a32a42a428cc290a5099e13922c9798a708618ab84d8bb56c9aa26186b183222845e4ad5fd3506197e70ab24f4614b897d0e1186bc8c528cdf179185694ac8c2ad60a1574182b9ab21fa65d6330c56458cc364461c3057918504b942bcb9a186284598b964553163073314b58bf9632ae65cc35f43145f5632b630aaea820abb229a89a9663f4614a09790bb1e4c5354db)
(k 9 17 0x1b62ae1b69c8c89612b6a0afa1415f571060da730c65cafa825f42541465f8c328250861afa7083854133c65c4a8c18ef2f65f8a9ab2648324cd0cd2e6778f0af61861926685499e12a6db2e5f5950648ca1833ac1467097e1c21fac5864ac261817330d992e2ce8850b997709a5ecc3584cd0a30ca5842f4548b9504504a136c950619fa1b62159d0519135dd61615a5046986095384a30c31666782b6d29d61525f84a8b704a9c2141674c2939694eb28c6fb06146329222a45c8b597130aa087e99d32a504a104b9412a57d0d2ae65f5ad18754cdb0459462cc1be508996645d82394134a548a08e1255130b90f2186548ca9990c369421579284cd3142ac564669662f65f8cf0bb92a33a5e4c2abe2ccbb1970c51721725bb4a57cdb3555d1950db1dec087795f5f46557706691e2fa604b0b4a1fa65c50b2a19a33cb50db061b0250b0a066b2a37cfd1616945a9852cd631771775f4af8614c15642d4d2ac2bd8cb9872be15f15f32e759920619faca877ac266aee0b72545081fa61b4a668df0b333d7b5753d0b30c89b6b89792d62e655c2e69c85cd39182c09860569be598c35ec30cd55641b6c89592aea984485f8ce986708c59732f26d869d7937c5dc306d3af22f22f65089eaee2d65dd836741b6bcb2e18615228ccf0bb354674db5cde1065d7356419d3843ada75cd830ceaee33ac0a7a17b1a728d832b2bc9922e65e4cd825446b3a17a9c98617e272674cf5dc23432895355a557535))
(br 171
(k 9 14 0x18936cb695f0b5865d131666293e2fc6a8ae8569672a4142b59be61870840ada2dab895d05a8ad5b4d99970a31865b5672a4cf0628dc8dcaf2548f21c25b45b49f0fd18261afa13e18a65c30cfd5e4709420c32a42a4b3172c89b6a2833616a5999e0f26d8af9865dd6d0b52b2645950db15d05b4db66dbb0b31b336c61ace5dcc50a32ce3342f4c32d57d1593222fa5b4c89b618b66c2da5999ec78c895954c64577515390c30ba8a117a6199a0fd2da6255337c66c6186e4beace334549660bd54ca30a917a61b16126152664b31862f4b55b42ee11ad984db3659850986bd854854999050b32ca96a574bab1267832861877860adabeb362daa98c78a92842858936c33a322674c35d55f4f40c932263d8b18b26ccf0549425cc5faee18f18b0d9ace4396a09b4f55309b28ccf2cc09754c2cc9f324eb08d19123c708a91aa2cc6285d4518c8ab22a69e9be19121c6053d2b21be5199e5085bd5319eb38438b50ac98121ca11665e8ba93d0e164428d671aa16754c5999e499860a90a3152604b897531424cbf1e459cb983149b316a98c599327c10c5bcb58e624c1cd97356618a998905708724cc328ca104e93613e5c8b398b28c2e4a91aa33c66cbf09d0872a4284284a937c24ca330d9101cd5316f30c6789f284b336d35)
(br 143
(k 8 14 0x34a628d52ce2fc36c18e6dabe59c37c28ccf0629be6daa6ba97d0ad96b18e2fcac8312629b658d831592c65bada9f8b38b71855b4c32ce629770c9ace6785585b8c50b398a254a930d6b16757c9f85d4a354c31427cc494231612a10a5eb0a5d46a85add30c715262d5f16727c5fc2158b12a67d833154136d5d0d986dadaaf8baace19e1413125ccdb2ee628bb95f312ba82eaccadacaab618606296d505832fa0c560d8936c6782e66299ebb86297518b60d5f5740f22bebeaeaaca720e12ce61830c5f986549b332624d671675ccac831461ace18a2cca30b358c59cc1065ca359c59c5fac654aee67828c326b68628a92cd6733c28cb72b20a933c33ca32fd8f19103c851a826456730c30c51aea565530d995217321cc50bf384182548e130c3555d2b20b694626d8f56c3045ccc50c118a4d8b69523855336d45)
(br 94
(k 9 18 0x19e5a9752b22ea2ea618e6a72a9832aba32204f84094626d75324618c71132b2146ba85196a302c899e1592ea6492a0c0af2b79751790972ba12ebab025085bcae9421424e8b35ccdb54d350c916a2bec28c28ceb4a2d612a314db2855d1855653f1750b6aa6574b3052abe3257d1862c6316758b19462ec6196719418169433a9aaba6d869d5d13554c58d5f0af92e7586d97626a61aea5084d98e021cbb2144d89a94626a549922ea2a657d5d284284a50bb194cf0c095b33caf96a2b619d5d55f077ab659cb1b022ea54d6d060b4aac8d2aba66a7a07e98ab684e56d694c68146c79b63ac678b518e5b8fd18ab1864433d8f58c62ade31e36c31e36cb319162d535b4b587e87eb1eb38c884b8bb314b3abeba8b787e87eaea152628ba96ab183f5751753145d56763d7d16f067abeba862ab6c295d0c184a844d7f3155f57434aae9855acb681b6ae89c99e5c4be98a2be3858559c5745acc198a5f4b6836cb59775758556c19e5b47eace3224e44485099231c2eccf57d7567541)
(br 185
(k 9 15 0x7596e18a0ae9792fc4bcc5166d2a7e6d86dab216d314ac8d2aba6784d4ba8bb9666785d4c93ac6daa61d60b528c5388b0b50b55b4b30469666288982d4bc88d2b5672ba58cd2897ada5f8c528c2d4b32a4cf0b335414a274385670b6b225497e12f694c50c5182599b6a2816a1826d8c08c099e518c95d5350c50ca85fb366da7e14667aba1674bc2259b0c554cac8ba8b198a2a6cc831599574ac83f8e09355bcae862b4a2ed7969c0fd614a964426a518608569462ba628714d2af254b4e22422c598bb16e1675e4a92d465c2eab3a6ac899e16e3ac195214bf36c28c458c88349532b44595267815a54aa659c59d5d2b2619c2a29420cf19954c5d45499d5b5391535744e4baab218369c19ec8a7215a1723c8678c0982508618b318e5a8c906498a75aea0ad1829c993302574baab29a865cb382b5670b52fcac9c216a5985d8e1314c30c51462fc4bd6731c2e40a95f52f2d61aaad8c7aa662856d9b1634bc61cc7aa650858d2f31e54cb301766adb32a6d39393142a469ca10b9152c8a6a17e70ace6d85d46398a2a69a8629522c654cb3314c55f4b896d2d62eea995d0b3565c10b318e2ec4bca9952d782a6979753141465dd534d4322bb95938458d975e42b467c9c8d5b4e6442ed7517764d3517d17d2a4c513916a272458c715270ace67a8a2be176978384bf097946628b30b6ab65844e55f2e4614a10a1574db4fc93)
(k 8 13 0xca854d995d45d5854f49f816e2c66f99231414658cc536c2dc58cc52be67aea30ac6a820df16f3225645199ea9a6a13654c2ce09f2b5594d4c285b9853222a64daea11628cc51790bc95ab39526785e4c50519deba8c296e2a630ab19fa18554cb18c8ace549b630a0cf2a46f95a314e15140cf644bc861d7516d64461d793253519917733d9154c2a56d2c209526aa9abe9c8bcaba1354e55915d1c22da694db4fc4fcbb89f9b633aad8cf0644c92cc3258754c624b693559d3d0cf1b61952a47e9895bcb196702546d8df0955d4fd0db6153d54c9f836ccd89f3141b67e8854f44f5851975d55d0c11835743f41465c85d585304db049824d8728cb79b6628c905a85ab22ba99e1752e45d4c109f314678519ab30cdf54d3528581))))))
(br 154
(br 112
(k 9 16 0x15f2e65e8429cd30a3aa19e368bfb1a2159d09118e33a614bf96728cbd0b9b0a6749d285391aa1b65cc1866e4bf97305e98617ab9942ceab219b186ce8cdafab381992845ccbbbaa56864861b7a754bd67428c6ecb78df13a64d9d0c33558d64436c4f85eaee17a59cc30c3146628698c335459c59cc32d56d55c31e31eb78852f424c6d8284bd16a518588cf34c6445a8bd16b59cc355c37d5f5941a67b8cd8c32be5dcc90db5f436c6746a56b30d670b9b9a324d283d86f93e116618ab19256ab21861775e47e8a302eaf2508bc9925e8678678c95e419e30ebcaee5185e4a35f4ad1830ee33c32ebb98328cc51c11b65dccb17a3145b8db0a117934ace9860f630cc928c15a61ca312a2ee6297e19d2b4cf5cd3b09534a6aaba1fa1b6ae81465faba5b4c8aee16518a6d8b2aee63d6f15d17336d6b05fcbb96f6442de698a30df146619425681e4c31960a32845fcc89865693aac823d7d0478ad30d911911730cdb32654d0aba634c895a508c88c32d4574b6973315570af0b518a18a5185cca32b4cf0ad19d19d05795ad58c55f5770bc9913f45dcad2842e6bb96a32e0b54e45695d24cb7b366185ccbf17d3145e4ae8c88c8aca191595793f4a11932e6529b617305095a2d4a30d534ccf63d6751417f2ae605a905e92a16a354d89837358d1fa1572845e96f31a6c46ab22b284ec2b4284fd5cd450b79672e67e8b395a3626e4bd4e430c284c897ac0b0a0a12ce5cc55c30ca1302c88b7992568c88b7850a72c69812f55903eac6859d8d2d53910a5e8c68bd2742f4d516f0c0a66156b7b5a1522ac22c5e8549266987b96a1672d4a3634ad0b717304997a2acad34c638db05bc3f2e66aca11266186d96f26cfd5e44ccc086a86a97ab786aaaeb683157312a18e5e42f26843ea72254bd0c318319e5e4a316e2f462cb99a6568518d4aca5ccc198a5086b4a10bf96d6042e6518c3156bc95a648d557553)
(br 117
(k 8 12 0x2de09cafaae96f30caf830caeaea18b2ca6d9735f44685ccdb2c55705d4d3b726d95d54cc51872e617b23460d770c1b0e16eb9b0ebaaa6ae8aeade14631e314c38baabaa9aca27a0b2a7a5aaea2a6aeabe564186ba8be82153d594b88b795f18b54d752d42642ccc133a2a63148502d5533157511ab68b2851861ae6baaba275573242ee36d3b0ce898aea5749c9b6af84385f426d9121c66cbe93a6d98f0db2cd5709d16636cbcab20c55e4438b305caf26d8b554c085316b29b65dc55c5bade27aaf8cd8d4959594bb8595572e62497b2ee9d84986d90aafb3a0bf4ecac932ae82656d0acaf208512ae2b02ae8c11813225e56f54c1914c55f02159b36cbbaae13607d2144bb5e13e2dd8b0a30971364298a32625cb796609710ad48598c528d5d54d75324bd)
(br 119
(k 8 13 0xa12ae2ae574c506291a5886295a30430e18a5e4bbadea985e5752b24f55f2ae5e82b53b03295a5782fc9113a272578a99462ecbd34465854cab98a18a172ab93a1532ae5c94a27632cad0a1304df02ed774ec604b78bd186156baaa6065aba569810bd5bcbaab203d9be6189b2a61964f89355c2eaaf8afaba136156478589423143223dd812e65684a89b0bbaea57423d6f21cbd54c5bc538254ad05095aae8bd18a302136a990a49aae6999218227aaf85d5810fa558b790a2de609922dd5309f0c1325570c919355c32461aa6528ab8c095f09b11eab8abade649622fe069b3660d595bcb5810cc10c32ec4f4589a6af84b869926362bf82f24994212664b0e1910d3604a1186142bcadea984eca115332451aae5e8ab89e89cab22da11ebe8c90b9ab250aae5e82f24997a284b9aa64e8af85153b2beb28618d32e628d571572e66e45e851862d87574a10bd0df574c90c927553314db)
(k 9 16 0x28465ace2cab985dad61425956f1732f430259465d6b2842944eafa13a1865984997f21c274224b35f4bd55c55c55c10eab9865eabe0bc9365e8ba859d854e4b78b35d45bd851b35e44a92e316ae832649aea13630d6f3046cc2ce186b7b026098e0c697abc9812ba54942a981425984789d3055728a17530a1665e5912f5532c42ce0b359465ade5ac5bcb2aa6a295f1b91712cc25c0871e4972cc4eb22ab81e4b3574d5183069c975ccc3a7612e19561d5d0ae9421795749b2fe59d8101cc9b186c0adea989e8ae9531535d4a157c30ccb66cb285989b54c66d7d09b5c42855f1532e24f8a98c0aba2e6b88b9b22548b298118126cc10b316213624ca134c4eaae6483666595f08d08d345592ba13e2ac5e4afa76a9851aae678528c1a761424682b89d32c59c5641591aca11a42f69e8b10cf59cbaaae116659825698604e8c8ad661aae1a655c55c65986af86455704b95d186c09b328553061aae28d3b04faae2ac564ae8cb30c34c2ae3f9462ae618c7956a98ac8bc9835753b2b4c9036c61ace4ec1b6bf8b5ace5bc59cdc8c996f5f4cf595452be1792bac08574c1af25fd3b17f1925b56554c16221ccf0a98f2274ae82cd7f5f42cd9736c146438cf59c13a5d479032d6d36d7d04e996b388d0baaba59ca130d573145ac2cd5309d16627c14e439a613e6e41664eb226daae0b5953235450539a62cd5716b2a655d5d2145e422646957594322bf9570792cd591595ec57d5d4ecd537c2d65bd651920c164c698b355c284b398b1815e455c285750b3574c954c166b3866d67574b5810e324b35656f0871a613651834c9b13b28ca104394259aae0ca2de3666049d98b62461d5d28418b5d497187574c90872cd532f432636d5705ed791a50bb44d8b4ec4ecc1992ae8b596f0af5745ac65ace2265bc6997719159d6516b2b25753b2aea282f5752ae14eb78c3aba0d324c4ecab2b553354f7))))
(br 126
(br 112
(k 9 14 0x930db0c35959b2ee05596531c69aee34a2ba508d2aca6dab60509b6b28d31862d55f032d855a4b08142669b628c28cdf18632255ccb594324568bd0c912a50836c30a5a4a130c956946745e8c90cd30650aca1966aaba9d8639331361ee2fc9316509daba594b728c1333065799f2c6b58335651469d8b1abe65817ab4ab609331c0e6639422e658ccd0bd2ce51aca3265cd610cb17a2fd6d15703d942b985f8bd18732565574db4fc2dace9950ea94a69417a6aada2dacaac657c4ec65ac22d26bc3326db1659c674a11390da5bcc30b1b16272509672f56505a4bd0db4ec951a90d490a10a50983675650578cb5ac3dcb73555d504664c899514a2545a98d15a5b41beb495d1cd0bd6e41266196a9c8285392558515d0c30df272d6aca2d230cae9396142de1466daca97936a984a86d8ae92a594a11532d610a254db0952dcb11aa19d2842c4b3a3e1531532ca6d849ad650ae66384a84e8a906b2b53b0bb90e2c51f1672ba28caf0b112a499624bc6d985614b99571b9255951c530ac884a96f5a42765ccdb5746456528458c9794e618bb9790bf9522eebcb221522c4a10810c30c32c56b59c5742c458c9d614b28c79655e430a58861952b385094a6d9960a35dc2d6498a32ac1264a8a90935acc30a34bc1b45cca50c79952824295218534c4a8ca8855cc5cca5284db2fd45)
(br 109
(br 94
(k 8 15 0xa10a12b6695650d28cab68c78d99935957d16d2caaf862ca157462c2f250aca575534e4302325652b630e18aad86058f06449528425c5d98aadb0a30aafad20c5897644628c8b3a2cd6555c5f4152be98a18654c6a5651532cac294234ab48b31853255d4ec314284d58c1864ca1184932e62ccbf89d94631a694c98a358d6515b0c95b464d6519358d850c505fd893142c6d4aca50861d653255d0adb065742caae95b5cc695635a53f0a3326695392de3556d09c98aaf95316d0c5ada624b8b4a18a5b4a958c314bead20a31525bd632bec68d2862b2e3543558b0c1ace5c4af9b50b492a225a50891666ab3aae8c5821c9118eb18d582c4d357c31d535bc5182a6c8abe2beb6861afe2beb78a9ace4b8c89762beaeaea18a6746a5671932ba12e4e4aeb3aad89f9756442cc57cd3146c589f96f5b4186214d318e2da51861cb32da315931a95756359541)
(br 106
(k 8 13 0x15d1910e60f24982149d5a54519d17924cb68b38b1926a08b1a7eb285ad4516363c4faae28a2d233af6ae2306aea8255c24cb1a7eb28b2aa60498e69f85ac73073126d38b4acaa2ae61735a4a992e57c5a53f2c2c29572c61695fcb88b89695cc2a64bb0aa285ccbb16eaea7662824d452ba54c57418f25c795155716306d3322c6498d29915c4aea8a55c12e49a7eb28615530b897f54cb9a8a2caab86149d19a37d630cd19725c65c93176aea765982e2b18e613a1265bc7951427ccd09d0b4a8ac290a2c6322a29220528e663891504584a09712ae5149715b1225944b85cc9d12ea29714ec27c67c9d8892ac224b3574cb)
(br 98
(k 9 18 0x2a60e654db3336126b5858d7117f5ac5e55369c4bd7d1a709b2c4b39465ccb184d88769ca115b2e649824c972e6a989f63c664508bc859cb7942dc97d1ad5a46d050ace5a55d2e2b2827cae94209f5e5b91bf186126cdafa1992856555c284594b18931a45289f09115724c2a45087925cc30be9525a45096265a8a04f992ca86145cd5d654a10cb0735cd7f18f0c18e6b994609719a509ab0d69852857f163163284a3594196d2865ae6146695650b8aca668b9abab4a7e2a602eb0abcab657cbe8514a15cc142b9aba1955742a57d55c2ba6144d942b28a9837d53594af8beaaedc8ae8b2ab6d28173294a1614b6850aba30ab28ab95d5f465054d855142e6a9aba372b28b2ada15d55d7d1e5391ad09f5d40795f426d6d1645b45b5952c228a58d7d2a424451aea07925c5496f09b58c514855c40d2228c1b2aae996171306e3843b6635a4d83697130c56c186b3b66cc850971332c5862dad2da2dab8ac616717434899575655042caad95701cda55fcb2ac660455c56d635c414158cabafa2aeb89ad5845cc5fdad1575f45f55b5a45cc595870c395f6fd8b0c4b3e61d5b16b2e65d8c58c389756d8304b9416542e66194662460d6513ecbaba18f504c398b2ca30e62d690beac65957f1532fe2fee09a932eb88a98c7ad25c4142d6acab9a8a2ca0a32e62e697ad2312b19391632d2b2ab6073196b1a8a0df2845cd451ab32661d690b2b6a604c4ac6a98af8c32d2624a98b4aca5f55d6153b)
(k 9 16 0x29450b0a1962ea50a7a27e142adaca0a54f44a97555c6046156554c0c58bab48b094ac283a835ec0ac652aca9d830c4aad25f4d2824c659655a412eb48ca2ae56d7d64c5c45c4cb17155d6f15309f1674bc25d532cac9814ae08da6b44aade508ad93b2ca5d81945d0cb5f4a951409a35ab6a7e2c65746753b50458c27e58ca958454d6f13b2ae342c0aba2aeb6a7a136136588cb0b1136b19570a34fca989eaba5984389f8a326c21cbb23c2ccb99632fc850a985592e428c70df2c42ccc115d2ec7d0ae8aa30e54c604bcaba0398da9ebaa428bc9911d4a159415d59432d5f09f1692c42c651aca9f857d3d4bc2ca15d26cb309b142cab02a985a458ab657cb0861cafad2b282ccb158c2cc69d535753b2158501d53d2857513b08f16732cbaa820ca61c518ce9ed5c456d8515754d6502a6d393f6656505096761430ad3aca04d942d3ade56c58d57604674c0ac21963666146155f69d754f4a532400a32c44d664428652842c57d5944a8142ccaca52a7216363c57ccb014a4ab025d4a165463c32458ca1654304528c3162baaae2ba22458c52b3232c169102429925981462d2408aa0b2204448408aa52b3250aca9e85282ccb990a32c12aae942ca8215c736632c64c599360b726c518478a52cd630ca9b32c6cc8b1902574a15953f03242a59534ac0ac65a455d7d0a10a125460c1424092ad2aba31623c20c2c5631862a6c595b26c2c4214c96740811553d2ba332ce9422cc6d42c6c3a7a0596659d295654eccd))))
(k 8 13 0x1732822664ecab28a55c5049793b20c4ec8b0bb0bb13b176b5aba55c930aead62ba2d6a296e1165753b32c2555305cafa2762ca66902276335852c4a114547d530cb02b881334a157ca5050a8a32260d3b5ac28553294baa3e295451830c199652a820a52cac1a762be09760d3b5f455c8b15721d45045996a0866a7627d6b3142ca61857c9f60c4f902618a3594c35d4812c627ccb504ab82853d0ba942594c313d2ea594ab54c13d28c61ac618313ec28c55a42844faca0c394627d8318130a13e42a7aaea7664861861a762a64ecb3354df11f0812845d4b29922d61265ad451be1bea99aa69812a498bcaae5c84995714509354d7531410e595412f42ca9c8aba7a2d255caea766684097932c51466866ad619619a5094a2be28ab59531834ecab98a6f84f44d8e654c5049d95627a659331262822ca9d847a7a6189e85ad6508f4f44f55f2ac5acaf986186ab8c78b2a7aa98b69414ccd3324ef)))
(br 158
(k 9 17 0x2c42c4cb13e0c960d3b16e2ea2949daa627614a2ea57aae32cc30a996e0ea608909622625183294a19d484439862c20da608d32a6214c959457c19250aa61b62c41923bd9554c850b30cb57c2a4db17b4ec57d532941a6588b30a111a215591992be5286649b1a628cc90891693042c444b32182484a50c102a93957d992843255d36d6515f13904dabe529422f69d85bc9b152658284a52baba9866f832cab8b6aa6196575750d32ea508408599922841a5214d316eaeaca6d9ee0c130c30d75010aceab6478c30b790e16524c21cc323d5f0d790ea99a610654c276498a3192ce8b286ccd327628d5b0bb0850c32ec4e8a924d5f18154c2ec699932a6b791e2fe15d60c498274c30c360d6f0c32ed5f0c7aca5d4274c355d3136c0594a32dc304505752845d56d58c2eac4aae054ac647854942498b6ace0ba9425958918b5b55316316326c25cac95d2a65b9666d859416662d5363c142b298b05731e2caba936ab86cd5331eb38a084aaea30a2845757554d6336cbb9a67b8a996f0a096e1026246993617528c971572fc17212e5749b5d44a857da52c6a083058919454d8b26d651f455c25c32abe0c115f5d4ae9362fd65169255310b7842aea2c65bd65504b336c24c2ec302ae9570b290ea983fabe1890aa695650492beba92e4d858ccb989574ac889abe0a52cac4aa65b8c095d2720c15956f15f5d4d31812a4db284284cb0850ba90a62c7d15f2ca10a10aafaea9884b8bb2842ba24840941024d7758cb796e55c9793b0c2adaa990a598428af9592ba4a857d692b612a57d5d6142f6694afad21b42155d59457caeaeace819442aca254284a509f5d4c1324eb2f458c698c104daca05eabe54c9b5d4604c11570baadaa99660b6952598618b35ec55c57b1657d61324b5)
(br 162
(br 98
(k 9 18 0x4f8294baa3e284b28ce8398cb99611a2849f55c32eaeacab59862d617e6a8b14ec2fe2c6b3a3e336ab93b04c95a354b28b68ba15a33a2e8b3ada46b1e11a55c9d869aca2ba594b19962ba5b45686d15261ad60b3acace97529459c34c59845986234b122619658c5d55727651afa678b3825d8f2de5ac69ace30cb496f47cb18d984fb2e30d5715b4ec2c4d683e9a2b2afa12e12e3e8a91322ae28230d6727416227c6d13ab4b3a1aa504594992d2051acacd96b65c2ca2ae47d972657d57466c1322ea8230c28210ecdace2fa61863aa656d1f04c98627232aae2fab2ada0995740c36744cabacb9426d8568b68c316d24cd697e18e2dab1846aca9785fafa1be2da5f45699e32c24c22d6b0a31771a29cafa342b7986b3827261b3a4a84996b02bd6b30c2b57d59d5d05896d06f94630cb993a1461755d6745b4504b2aba146bea721412cab68df0b992a4e90a6d9c225e12124c4bd7d17d5d4c30be986528a995d2dc5a45ccceb0a126136cd95b15b4ec2c4abae65a45cc9dac6be8675a50c365d5d060b2e0a51f4d10a093238466cd2942aeaca1861868f89caae10a2656509d3856d36ceb0b9ad616d2eaab8ab8ad2ea5cd6b05d9755acbeaca6185fa761c25b89d861aae5b42ded696d5944e89d8beae65ac284b5acaae9b60b9969574db1755b45d4c354cef)
(k 8 13 0x5bc468b193a2c62fe898b4ae6ae8ae8b59332345742ba458bb235730972bab18ac95d275a502d4d132c2d6ae91624cad0ab13212a574ad0b921459cae9762ce12a6755d1975bc8d08d08d5ada534c2b655cb5b3a19e47cad37c116678b295331e1a2574cb06598e5596e18f2d6b98b396b24cbb0bb13229c558ad34c55c5ad6537c09d58ccb1a61722ccdf36d6d0bf06899e23e638ae97e2b454cdf2ac1c44696f04a99d675735a4ad0bf12a4695e2b224c9d5745a8df30c2da574a70a725415d0f4952b4d302c4af15613e3c93a13aae8ad32ce1))
(k 7 17 0x22c498cf049a824ecbb02bccb5acb18274c1ac69f98568cc485db1634ac98d2b0616b17a5588b65cc38c3997106bd84988b0cb65d732c69d8a0aa65b8b195319d5acd30b70b39962fc65c950cb0d32fcbd5ac18eb59831ee59d6516b4fc2dd732a655c5a432c2f6b49590932fcc32bc12a6186796e2ac2b62fd695accd4ece104ecb193a254b70951a65c9b617e2cc8f8c19652be6d822c314db44cb182346930c59a762762768f95754cdf))))))
(br 160
(br 122
(br 105
(br 94
(k 8 15 0x47d470b3ab6c78cfabe1b654ca388f92e15a67b260439b65ad5b16708916a5958757cbb5a418f18f36c8f2ec31eb69711695945d57d049aee5ac112b4834922c7976678255750994f55f0b70b6abe2beb28b4afa3120a30955a48f112c7aea0c48995b58f15f5d59f36c6192eb18b69653221742642eafa6244f459ca9aea6145d5650c49b159cad9755f48702859139aba9851754f4951971672d65dd6328e32259cb693d30aa98a99567b858d75132b69913125c457ca9aeae78bab0a5f418f57c63d7573cb5aca2da5d4b2b361652844a85084392267c63aea2656716d0beac65d49e87eace27ab296963c5b4b297557c23c59d7d51c9736d6f18f16e2de59cb195f5d408958ccf2beb68b786441fa44adab188f96756d8f0245ad2eab68c397517558d9157c58cb695f62463cc39672e65bcbaaca6d8c98284ef19ea996f61539)
(k 9 17 0x2ea10e5f5671692ea9e815e408a35b42fab79754f4b50479322724f48106d1465f42653d2e41329e84e459d6f204b528427a27a4696a4a98610a20421459c9e932368b38bb0205674e458cb79751b56d0850855a4ba8be8c7857a8ed685f4816656f4f4b533c5f4adb1e679472be3264c966272408b6902d697d1e4c28df2de4086d30d6708119e5186792615f44cab09c9025b81ad5bc815d42343aa8a4a8409752fa28c2a6ba92a7995a2d21deba83822c847967614b88ba0ba2dec48b3aea28a4c86245d145264b28b49915d5931b56d2fa6d82b451c8d33c1462642cab68b7afa4699e24d671132ac1132348b1672de3697530c2ca4e56d0a10a11323993906d132b28b28b2932489fa6d98a15f2ee56dab33e2540da255471131424f44aab633e33e42acedb836d1f33e2bc594cf64c31e42861c8557c5a88d12a5d82da10a2d44b96e0a34f42ecfd2fa6db1e30c8f0baa7a5b55f06653d2e2ba8569752e2b685dafa67ac62fa58cb48b396b5b42145daea9983226daca1560991fac99b6b6833d630fd36d7d0b1b8234e6556d30a1fab2ace3ea326d69c52ca654c89690bb8a195661c4aacacc8e2afa9e864d6d1c959c1b45683684096a9eb3206f4f49530a5c42b57d5d56f324332a28428b38baa3e4882451f2cea283dcb39720b3966d39321452e48919f0b79632cc5783c972a2b22193193645452ea31e1b6ba8c95bc56ca996f1eeb4b0a3686454523436c1b44484491a19137cd28b5b264ca8a31d715b40c921436c895b4122322449b659d6506d5d42a61b6b182ed4559c9911a5a439a594db5bcbaae27e833d6d1451931b5131671132bec29715d4ad14514561ccf9330af2be2e2a28ba9955bc225693f4514ad254d5))
(br 100
(k 9 16 0xbb0af8bd2ec2ca5d9fa176519b6afb32b296d33e6145f4cfae227a5e89e85eada2b6b29856dc61cc79770c384fb3e2d53d2ca6155f2eceb0bf94325cf70b4836db705eb3a36da556c5d860da52d2afada08d17a5d8ad97f0ce97a6b412ec89fac18c8adad2aca9f8b683f45187e98ead9b618ec287586b4fd4f419d50ceb5946a86155b5b467ad2c983ac3ad930bb3556d15b5f5330972662bc2fea995f31c3262da5c54707d2f5692ca356af9d60d58685db0eb2f58757cb9ad21b6b3976ba833c30e14eb9b260ba32623cfd16d4f48536ca305b4db2ea0c3ada478b68fe5d4b31752da5b90a7587e8ed0478d524c08123cfd1366d8498db5b43acb719ec998e16a35a2be9e8afaca14617abaada5f4db16d35469460c5fc990bd3157d02f52f6957517550c3569eabe1c1316978bab1e57d6d3ac970fd0b731ebe97513d57c57d6d02555f5d4ed0c52da3f49f8ba9712da5955f11717557c7f36c2e2af96d33cbb58c2c657c970ed0c73f45c56518518531d6d354156638b19766782cd6d0b29fa0cc9fa508bd16359d751635f43266556550c2f56d31c42850c970fd58cf7060d6331e5acfd18a5b4595430fd27a5b55f2ecdb0b717f3f42f55b1c534a17abe9ad5a43f5910be9faca81b4a9b922c65f4ca8d29c92d2d6836c811325e9fa2be705c55b456d7115b2bec282f5432be5b418e25d2f1ad61c35aa18c8b16b89fab28509852e618628450c972e6b18a1aca34e6455f04f4812d43e8a10a112e5e8852dc3925b9915b5753ad6f)
(br 75
(k 9 19 0x2be2f42f4c530c27663c62460d6d1753152f58c2dab1a7e0c18c358d2f5bc314b696756c17ab18b6ade4f4c2abe76812a12ab3a66618799472ca598b70fd2be2f4cb0b395f21c1da3c9865d816eb3a8a186ba9690bd16eb289f8ba96d5bd5f31c2c4254ed17112f2f56d58c1431fab29765b4659ee6a8638a396607e8812c4a39660ba518cb14a16255a2e13235421c1b479314408c2913294518a28b794a306be82ce40ade5d42054551cb130c56c59d472be5d44ed633b4df03993a2541865149516914a15f58c954f4b68b4945274bb17d050cafaea4aa7a5b413a2555b16f57cfd31c0a358c2fe7696757d7501b43c89d5145d5a4b880996754559c3b55b6140bab38229221462741753926458ada1625b43327e85528a4c8b68ba14a36aca2de1fa5887d0fd2846147905d13258c9d5f4c518f0a196e2cad4abe59c30cb3ab615f31c2ca5bd5f2ec63c56d7f0fd2caaf86245d2cab79d618757d751ee2b651d935a40c530e59d6d2dead861c2dd6f5b55f30a0eb33e33e63abe5bd754e40c556cb38b9abeb68d9983326b2a7e322143695b11a94e42242dcafb22050a5e142c7a863144bc2ec204eb146c79832dc5cccb898b22af863c3dd891af5c52f64dcd0f74bccf96732e5bd430fe2de4bcbf96e2feaf8c56b57507f18a13a2442ce4cb225a465b12132204d28890afbaa59c6d13a9c8a198b1c3322b395f5d56d05b8c8abe60c16eb48b6946c7aea1a52dcb69329e8cf97f17f2de2fe27ad798b694b709796528427499314312274995b57d58cbd0b71fa2c6af812a48ac65e858cb792217a5c46a56f3f5651a515f5d47e82f575675690cead2c284c8b18da5bcb4856d696145fc6954317f4fcc997504e88931d6315b5a4bd5b40da628b693a0b12ea30d672da30eb29713f40fd254892dd45354db)
(br 85
(k 8 15 0x5aca995b31c30e162c9ae25d45ad650baaa6b68588b6b0aad9be19e0fd5c4ad9751535b4df2142347e8628ef56cb69760f72bc6d88501dead8bd61c76cc58b6b3eaf9b615b2be6d98e33cbb0fd0b127a1b67e90a0ba368a10589864689d022962568589651995d4b68afb0a6a9beb48678ad9530b68b6abe594c715b28d8736c2f4f715b17557cdf4e42ec7683985899e638398b12244d891073254c710a18e4e8b69160fd54cb69ee2ca162af9766a8b285b8bd2da275531450893f4b685f4b296d27250c9b2f404a9427e96d1ccb10509366298e067abeb99430b167cbb36c28e598afb060b693d26cb954c2cc5ca862b44f4c3022cc33bc54cdb0c331c5954308d28e5987e8a98cb5b4b297d204b137d6f03dd6d1535d467cbb35533)
(k 9 16 0x2fa2f4c31163dc57ade0baac65e9760638fd45c31d5f2c4628314590c2ad62946d0515750c3ac630ea281a9995d45bd653f4b1204c31451630c559d753b4df0955a4bb0ccac6638851462de0fe52aeab99761fc9507f146b28853f438aa293a614624a29652ea5c81463e9623f456c515631724eafa0c8ac6ba94518928ced163073176664fd13e1fa0ba3b5750638bb3f49f5141672ec51b321be1cc9d5f421476828d675d413a5bd5b5f5851854e43326a4fd594c50eb08f3122ea3acfd5bc33e58d7537a2c6b297d14316e27e5d4b78b7afa7e8c26381eec4ade4e8b193f28c0ef5a47eab65bcba86956519f5d459467d755bd5f05bc4c96e30e7e87f5f40c33f5a55940fd16ec8abe20cb9aeab19762be638afade2be5cd636e418b58c3f5936a565342644d28ad8b2abece857dcd2c659d8907bb6631cb2b0a9c97a6d82ec2ccb3adab181e4bb10eb785b8c528c2a658c7f059d2f31c59d3f2dcaf838831cb797561479314cb1af0ed5cc988b31022f43145b9861862f55f3acb50bb1450b5986b280fd58c3f430eb3b82a29624096919ebe9be2c65a8bd0b29be1bebe98a3548d)))))
(br 118
(br 101
(k 9 15 0x32618a5c40ff31593025d83315a55b53f0bd4e45f447cb3b0a1852853d5bc16a9c8628d6b4a64d3f31a18f0bd3068fadab78c78c791f5dc16e64d6f6b41fad6aceba85dd7527e31eb7ae202cdab19347d6d5bc6753327e59d8558466428c3847797ec286385bcba9712b4fd1850b95c4c506fb0a7084b8bb1be0c312ee199b17eb784bb26b6acea281bec79b644cb388f9ab0d999363cbba36ba8c9a6618a5153902844b93612e619b631e30ab69754f56f54c31417e314eb16a1920cf284bb16a1926f860cdf172508c5173186d592e18a5d88f8c517a5a90e16e0c537ca136d1b5d4694628bd30a634173284c2b5e18e8f8b996d17a614c55d40b560cc7b0a2ea50a7ab785cc31475b06b686f96f16d695850a16353f57c5f436abe93d17113934a40ada5a82d56d1026342b5990ad1672da5aae2a28d28638b55b45c58d35425c2b47e8a50972dd6705b485324b307e8b759c16eb3ae25a8cc8d2b2250aea09110a4b859d6d2d436abab320db1e45a8c95c412e5cd891735d4a131412e6285185d98a16e18f695af0913143155f25c16e4b8fd59c25c629422ce5faea2da6d49e8448b3adaba87e9425a97ab1851859d9f2b458cbd16d2be7584b8c92da28cb382b49747c7503aa7a5085dc9f8508c91226f8ba89eb120b3624973ac638ea1be05ba7a2fcc93ac1a525cbd24423e324b3ada2844d9461be284759c242b0a1670db2dc2fc9b31c59cfd3541675b4d51392e41467e8e12da1773bc7e8cf9675b4bf22656a8a1d61e444c1226197519f60cb191337c759422ac10e214791830df0cfae69f86face27eb19b60c2ace9d95322c244bd2840b393e3890a1943a879324a313b163075142214a30c71e5830d0abe28cb38afb3e58d7502884d244284174a31e42443c90a1222147136c122af82e55f67c58d6744c973155d)
(br 143
(k 8 14 0x1b6b89670b097e59c584db5bc36d532de638bf15f25c1b6a99be0cf46cb515328c75aea2ea2eaaf82546aaea6145aac2c685a9392debe82d55b152585a50c71d6c28638979d65a8d29aab78b785196ac983556f63430c9ca5e638bf12f3ac6d8df146c38a98568c56b46b4b50b7abe16a5bd5361436c6397aba867cc197e1aa314db2ce9fada0a32ac614385731a75b4bf0c98518bf2a56d64417e63822cbf16f31c5b49730c1b6cb946b3837ca318e236284284df36d5351418a35467aea13667cc70438629862ac51d7537c6794613b1452da142629866f8e199e19263ace04a94254828cab2ea5c8d50eb16728c2a428c624eb284730a34e42a4c713e629b61832be63857c8518a758c186ab126f83acb699231c183314c337ca32fd5d)
(br 157
(k 8 14 0x2e65c4eb2ce0c559c18a64cb398756d7d1935c4df05f4c295f37cbbb5617e1b66286155f22660cdf0bf17d37ca367cc986d828cfd18517e314e10c357cdf0be9733145cd9d27a2be4f5853ad875742d4a28bb857d872ec60c60d6737d5d4e40c32d4fd1b6649be7e8b5272628d2ac234a2fa1c2d296a9e9710b563436a34aad9972ce34ab098aae8bb837c5f8e1704734db352be98d2e21c234a65ccf1b6c8a8a18d5c436d450bb12eae9aab186d81b6d298a6157128a0d51711766d8df514ceace30aaf8c9ac61aac68628e11be1be2cc5dace0a330a7086296337cbf0bd0ce952c284b98a19d1c209760d39314314bd28c5c9b61be1be598af9766aaba1b63146a9855853f)
(br 185
(k 9 14 0x1c25c54515d2ce9f9c24cc2ccb3adec285b4eb5d4bf0a90e62fc2da4b8ab4e425d6316d16357428c5ab0a16d28cae9567098a0ba9662ba2a4c53ac2dc5f82fca93ac59b0a64825cdb1766a82d454ada0ae946559751130c528cb546c17e2cd632ec2d457c16a59ada5dade67858cb505f855b3a1c2da89c92e19e3acc95742ba7086a4851229cada62836c674e112aaeb0a1662fc17e758b694328c2ccb5176648c30bf10e33cc518e0a53ac428ce98b2ce58c59816e48a726288925c2a45d8a318e559b6ba97a18a2cc1161664b9866a82541ccbf1752da979aa63827eaeb062ba898c2ace28a27e58c850254c731442aba5f9c22622fca183156d30a30e2be6a9855745b462a8ad481fad785fb1eb1afa18f25c97b2632e624af8bf59cdb0c918e11346cb506295b2ba8d9462ea574bb0ba8c528c5d8b69390fe2a4194569765a85a96d18a63ac66792615d31417eaf8af98aba8b198d07110a33a3ac2d6e299d1cc67d852c662aba15d0b958c67c5d8af92e8d8b79d62ba58ca374c05d3123f56325442b22ba82c6ba98a6343155d30a2fa5d4c29526454536c61417ee2834e51b8a62875b3aae859c6dafa634c88ecb0aa29c20b5176ba854975574574ba9461852a4a28ba96ab78ae8cc9cd5d56333ca1)
(k 9 14 0xa99673aa71406dac67eafad28b18b195a5bc2a4cc8fd59cc2a8a67461416333c6f95a615456446158d13f2de34ab1b122be15210a51ac62be5bc25d6306158d57cbb36c75825d631760bb58ccf2fc46c12e758bb14658cdb3141468d8b185fabe758bb3245fcc898b19e57cb78a9ad618aa18a30c510e33c314ff58c36c5d8679463156737d7509b0c5adac28b685faba214c515d0956144f4a513f0a53acbf0b6a72628c29426d8438b325c51a362be5d8c88508a918a4b83152f28d631662846292e2de2ed2f2fe5bcb73245bc10a97ac610a6497e57ceb5d425e4d8bf0c517e6d98e2ce34a9e85a85a97eb69850c4b0a1d631cc5142ae9c21b60b3a72afaea2ea244508e13142ac2842ac5097628c10e62862b0a9f9b62be1b61c26297e284eb0498e114630c9531d5d05d4629d6ae862a7e64b3a14258c2ea508508d296d2fd6328c58c509765bc638af9850b35b4b533c11b5d4b78519421422dcb533c13934a1024e45aadab19464cc4b97e2da05498ab6812e5bac654caf89f5d454d85057d75214bf324eb04395228c204489761472beba859ade0e6a726457558c1464d8c9967314a91124b80b95d5633acbf04a9fa2a4758c894631458cbab4a63454d85284db63cbd)))))
(br 126
(br 112
(k 9 15 0x6945e939584ad96f0a934ab1afa0af19654b2a0c9196b69692140b2b985b5732a42e64f4592b657861a760ca1522b62c8518428912fd8b166b6832b6a5e96a33a16217e11e136698cb214bd5b4ca830b1a664d50b4b1a19d5a4b7b2a1a55a46556f4f49509b0d3254306a3859ad62dcbf0bf16eb382cc3558b2f450850a760bd1832fc17abb9a64ec5a4a12559d0951d44ec2fd9d306284856942140db59cbf16615a648e0942b98658c912a284b98d5675955742a659dad1520c98509be588c992ace9a50c5b3e2b58f1635fcdf09569459d936641a62fc5089563dad5a46d4ceb2a0af1b454b221a651c5b85ac5bae67b8658cc99533a4a9b62d610a59ccb19d16e24c254db5ccbf5742840df6645494211e0a96acc98bfb320a96658f2859156c15a698284ad2fc1425f952b182b45ccf29861be30d9d2846381b4569426982fca91a665ace39aaeafaa2830c3aac8ada5a85a91a1f45bcce9421be1863a82fca12142fc2c62848536c6383a986588da11b2e658cbf0428a567435ace9e52845a8294bf6d53918b187675a5031c7b95632463cd367434c64b6a4fd9308d10a154b1674528598b397eda8a1085324284c337c6a56f6644f410accb3a03a8da508856a46aaba10a14a4fc5b59330e9c82dac590a2da9cac61b5215690dab526755d0de9a95b56f2f565)
(br 106
(k 9 15 0x2ccb109f15629459cc35c4ae863d61061adaad860cb58dab2845a8e2ca27d5d2bc2cc2ccab4ec34cc982f8892ba27e3999325c0be5f97633a3825c5450a7166ae8b8b221665c56d214316d4834cc396f12c2c569664aeb669f92e1834fcdf0d35bc34d63176b8830d872362d66cc6349b64c71d6f0c71762e269ac633a59d5d1dc64c6985cd712ec4fc9718b57493594166274612ba09b574184bf2440be0b15a4bf09123cd32140c24498e1565d8595910c5136488258c99365889f8ceaba2d24fcae9362ceba84d9220b79a64fd8f1432a6438be4492e5e8324bb0c95744fc16633ac1a7eb2860d3f5a41672cc538b74fc4f95f574970bb2bab184b8b89692c6b29450c95741712ba42966559be9d8498b10732241142255d0892f41922455d0b690ab885997a9f92e28a12e5e93a659b628a16336d7309b1af16f50cb3ae2b284eca75742acaf097143147162b4869ac633aae9365e85757309b2f45bcd30972bc951471832e62f4b29561262f4b70d317ab397e2c61f45c49d8bd1b6b395d32cf7)
(br 100
(br 117
(k 9 13 0x658b32e6b689da7a5a85ccd2ac65bc25e5996abe95d0ae859ada09f51caf05bd3d2dccb16919d5745dc8f4ec850bf85ddd96755d2d250858d6d2d25744ed3d13d284750b315332c9e96aca8c88a517731e07f2cc63daf54caf99616163caf17f0fe6cc285471c957c285870a15757304096639a5086942ed91284650db25e12ec79730652fd8b08128662d6d2f4ceaea27617abe89daba2d25cc5dc9daba398b993b33a519710a35f4b6b062e60850fe5b97a5f8b1a5ed38d38e98935cc152d38a12f575054a765a8af8d085eac216ebf99d2e6ba8ba9462be17a2feb899d5d45745759d28c5755b60ccb314142c1abab9a7e58cdb060d3f36cb1b0e2e216e5c5835bc58c50cbb2e2b19b667458d871632d2adb1e17f27ab1aee2d257437d630b8b065dd6f30c3065cd3f32613f56cb9aba27eb186753d322c38d29692c6bfa7630661cc98c9862b0e0bb72c4f4810419760de2f4b36d461b5e09b2f45097eb18b1859afe61d3f0c512eb7a5e14212e5e8b10b11761756746a42159d1692ed99284284cb2041b627c852fc2845b8bd314528b557d65)
(k 9 17 0x156b78b48b6ade428b2aba0bd1d42f4a15d41624398a0da2ba4fc8514a5d42fab18698a35d428cba8c89a657b1e15d2a630d950a510e30c4faea0a330c30d670ba8ee438a993e62854d750c1b2aae97d2c6509960c396f30d6b1872c65bc30c9f60c2bab595618327c1dcc31421865d48108158d5f5940b398abeac630658d6505198760c61d3d17d30e2ca3158359d5d1830b13143145688128c30eaeb2ab4a766f828c59ca92f41525e8b1946c782f4bb146b9807b1842ec652f417625ca1326b98658b18bb2f5675d412f6d46d5a558c5e99d30e17336a63d635d57d294574065ace5ccb4aba584b8b2ace9b516f2fe2ba32abf9872deb09694f42d258ccb5b4850ad9635f427d750b5aba5c42fe3995d5f414258d7d13f30eaead29d858d7d2ea5e85d4b495d25cca84fc9709310a5f8e6b9818628cb89beb482a56d2fab7859d6d4fc284654a917f2ce13b60d3f28d5d0574a31bcb98baabeb19966281ccd5b0628cb98322eda8660c55971136428c597a6997317130d6f021dc718662d6f46c5fc62d6f0972deb889d94631618e5b451a7e5e89d98b5cc5bd1b64c6cc332cea762bec591b61c57cb78b7b16ba850864c5089b6cc30e6fa7662c851872e26284088536a5ead205989b352428429421f5ad03e97628c4bd6f27e63c35240abe18aad8c89b5146c3b322e61f461cc7b6a5b5710c503148528c63862976da96d2f5630da85598b18b61d3d21421410661c8518b5a42146d2859d0b3b6a3282ec851f40dace862d875a44fcb797f2be5ada93155d594db))
(br 94
(k 9 17 0xaeb3e62831450ade2beea8bb0ceb425ad5d15d5f57518f2de5ad650850b30a114ad28674a1594cb0970bfabe54cce942122b78ae8ae98615331e51c7525cd30a131d751750b12ea5092f0cb25c51c4297e629d6069b3a23c224b18d5b164ecb309cafe508be94ad286ecb19672c2be847b2661c9f8c199d2e633e59cc9856d9315b58cb3b1e2cec1ada6945ccb696f2c259d7d4e40fe2aca907f05d0d2ae9421524289132cc50c5a8e06195216e4bb56af97315f5fcb584497d17659c63c97b2612e3ac7b95f2856905984c4a157c62d676ad6f05fc63d912842cc6296e59cc992e2dab78644a12de54aa62be51cb58a3862dd35bcaf8e9ace1422ccb39ee18a65b56166b9aba31e3146acbb14631c7b92a1a6308bb18e0c25192ac884a8f7322b9825eb99760f74bca90a31fc6506f314314cb28416f2859120c574106d59525fac6ba852826c4190a2cceb156139674a105b966322508f72442fc10ac78d5ade5984296f26c644a10b3077077214b10428ee4c83f88f18f1dca131433a42ad269858d2f0a157cc78b6ade2ac2cc0ee32942308618b32c6bf8da8c5156b497618a33a18415539176194a116720c214779a65189d987316322ce8d4b0662c5d4c52daaf8c8ab60a157d43694694d9867462a7626d934fc4bc26d3f2cc62c529d118613612c758c32cd6f0c1a3665cc993f059a7e57d7f19356c4fd6717f2dab790e326352b798717f5d4356d9a7e2dec596963c97594db)
(k 9 17 0xdf5d4d30a304d9be69aca1a6658b71d60b12be658a90d333e2cac38b9a661652fc43ade7785084b97106d2fca515d5ac294b58b589cb062baa395ece8508be96b2c6c182a4a159c1e443ade6585956730e2c42c4a517d2b64ba766f9861651cc27e4989b31c4e828d3f214326b99521525d85c4b4ab658430651854b2aae8b9aca1525da7628a574c9897afa1954e485025e758c31dc9902c932428b78932942deb88758930ee5f41dd671b4b159428c1cca90a92ce2ca9f8a2ade528528e21751525bca5244cb0afaca2b62e6b286facea284288e97d2ca3cad22ca5a4595730b359caf9614fc1952a410e549be2e89116719f61c28d3f2655d4ec971631362c65985ccb196e0bb5cd671cc2c431cb4afa4997e0b89623322657d0518972c44384c89123d9359465461c37d932ba316b7acab39a60c9ae6d689f0b1ace56d5b2de58cb38b1a72c78ad8e0ac6b9afa2fad289c8b989f5a59d1b9332152be89f93e4e59509f15b18f2e6b189f2debe9396245ac6256713f62c59d871675f461c326e28cf97d4e4712c6272caae6ae81c4b196f09714614654b1e2de57cb1b560de2fd5d0b196962c31eb1877aa657caeae6e6ba66757505cdad32a1a569021d932deadafa2de32630d670a333abf82e8695cd5d0a311b5ccb7aea186624ae81fc6f2bad78c7ae62eaafac665846ca50ccb1e0b16649f96937c1834fc2c658a72cc96f1932c6eab5236859cb7afa2ceb989b2d65fc3489957565284db)))))
(br 142
(br 112
(k 9 16 0x33d935b4be9b50b690aca8c4b4a2da6746659d60cc50f75cc3145aaceea8b995b10a2d5c517ac983ac638d356c61d532ce19f0bd3acc9ab659db76142140612f55b6145b4b50851ee6ab4ab484282ce42b0a0ab51c2cd3b35410a2fd853156937c37c1b45e9935b46f42fcafb4a0ab32669428cc90f31463acbf56c851bec2a7e032c5f9a556d852c6428951612d4a90ad04ab7633a0e0b3a568da2559f1736b569034acf99363cbe834c8536d5b2d637d8517d30a14637c8518564c37d9d59c2b433aad967614a9514312d28598c315631669b0a35a5f45e8429c561463d89284166c78c7a8631e51461ace578b599538a2d664c30d6761434d8f0f72ce5b8adafa2c221460c4a953614215450df18931cc536d1f031eb092a66454b2a32ac68d886a9b154caf967614167615ad515735bc2cc314584bd3241465e8951aa2ce314850c52bcbf1892845f4615832ce12a18ad685681d66d98a428cd9a72d657c9567dc50c38b19463acc558412a578cf9a66aae61c50c92542ad896142fc625852b42546d86f9632fc30e6d9d638a2ee61cb3b12312b094662817eb58b72bcd54ed5d)
(br 106
(k 7 10 0xb79a631c24cb58ada7e5bcaf0baa3e1162ba8f97e18a17eafa766f86186f8912c66f8975146398a2dea18b759c34c12262943244bf26c39936558a996f34c50c8947c50c514c515d28a8f8ee13e50c50c574d347c8537cdb08faba58cce8c98b6aa62de2cecbae62ce6345cd4518eae8639671675b44aac65b81b4b9147244b184d95d2c65f8b788faba51cab05e96e5ab1218f2a65742ea574b092abba3e2c2ce96334cf7)
(k 9 14 0xb18c28b9aeacb92a5b41a6428142b99ee2c2574bb1691695cc2855d0b4942ba9a64a9de15332c2ba3f858cc2ada51832d6d33a0d32b4a9b0ab48b3aea429be0548fe31cdb0c72ea6f8a32945a8584b495d2145ccb78ad95d04fad25bcc3abe5849d614284afaea0a932c58cb32d4eb032e6990e2ba51c9b05096e34d635d43125d561189575850ae96f6142ad751750519665b89b25c67cae96334c850a310a584a50b690a2dd7514a2c62ccbf25ca995d16eba98528458ca995f25c50b0a2a6142afaea658af8b72d42dcc7042842abe585851692d42ba428c599d5b45082159d57c08526cb7191285435d4c90b310e36c9b16e1025990a27a508a99962ee54c21465abec28b785b90a5a9a675862d850eb14306496eb798b54c57c5d8c295f5bca114318f5bd615d430a6da7e14734a2be5daea1765bc13e4790ac2ad212a142ba86d8eb4ecb9aba7797a14231c518b49a613b2e66d8c75742bd6f15316b30cbf1b6ae9690a28c969d670a328a2ce6d8e60a51872fca29862c4366b08c4aba2c2b19b614613eb49929d84f84f946578528c3025cdb162b499208557454c5758314559c9728c699966f8c18db0ad95f34d9f15d1832ba9d9be0bf34c5cc2e6ae9426db0e16b0c79a6adb3e0d31be429b6a281cc67439ae66d85cc4ed8336ccb4fc33e69816269b3e60c514399b6508af0cf9a65eade7782d2c28c7ae2ad8b7abe58c5e85b8f31732b6514b0830d1f2e64ed5d05b97a4ed6369c47c5093b1cc30cb52fc2844ecbf17a3cc13b58c61d5d69c2849d8e632cc90b496f614284cb2c42a4b560c1694ed7f2e62e6a985157351c5cd6f14730e5bc574c4ae615b5a5852ba508c2a7650c50c58d895cc2d22e29fab6ce8ba2e658c32ab9ade2f56174cdb3acc5)))
(br 158
(k 9 15 0x58c1fed6861ac2095142594d30952cd8f5bc5bca93842a40a94ecb7ac2152ba82045990a25e34c5baeab29927584ec952ba1365b4b2ade366ba863c5292e1af2864baca25e6bc6496732e2da2a58f5d431ed28a1aca5085bc9534d631851a55bc0910c25843502eb52c292aae9650c4aba6c42c2d29632d458ca52a4e10e108934c1b6558c904ab3a69b0a2d6b28ce8750a9a3631cb72faba830e698c757c67469ab61ee12a6994369425c5d8af9a6ba850d1b15d61d655a45d4a99431ab1534c58518f2ea2625f58534c30c69869a86b2ade778136648a95841432d264ac25d85bade1475bd89057c9db4ab090a10a54c2855b03255f6755d614584c285f88558ca5054ac25b45b55d51c3bd531472ba5bc4bd632a65b8c8abe2bace9922d25bc6255d2a625eb199d0989425bd5f36c58ca995f33a65aea2c26c462cbf8d2abe5bd691a52d2c38bb96f0bb2deafaea30e5fcd88d8ade0a1a5e2deaf9b6085694c90a18b7645b31a6baac60c921457da9575653acbd)
(br 162
(k 9 16 0x2de17147cb29be1bec295d02ad1f37cdb16b2ca58cf70af0b35cc2c65f91337c2e22fc8b17615eae9ee468c3865b3e33c59c59d5d28e57865ade23e0244db47c5d16715317e64cb91223224c9b68f8dab68674b5aca468c79472b431e3796b2bcdf0b38b3b4e5ad6d16d6742d65caba7b9a62ce176b8846b3a25454cb182ed1f5cd8d18512a4e84a99d0bf09b254791731a658cb9574b70ad2ca32624c428af2d2634cc82b4d316d37d9d1b42fc698ce8d359c2dcb596731eb682bc30c732d49d6143264698d15a4a822c3686f95a234bf0af2ce4a82dc952ce7baba7085b5751862de698be8c397f4ecb28b795d34c4e45c5655b42a49d88513b274bf0ba9391995946d165574a136c28c5fd131135f47f859c6f11361cc30ad06d186be9622ba264615391652ba1bcc38ae946ce9b615a674674146d68b5b32beb2eba82bd6d06f14a51cc30b696630cd516315e4ecb29fe0be8da284aeaca05d5744e9962fe56d3b36c970db15b30c5a4b58d38c359db30ccafab288b8c31b6b685b56517f4ed632fc33e59447ca930c2da58cb12fa2deb28a396530d1711f08b146a396b19d1395f4b6b1e2d65bc5f4c9aceb299e13265c4e56d0850dab28ae8a91651b57d05d1651b4a136cd337c5cc1653acbf1a50cb274c71466d8cf16517e5741562bd5d31cd50aeb3e0e64e4af2de2ce65836d5d2dab29a67982eab293b30c65851cc30c367c15a5b4b15d45d4ab0b2aea5f4cf9e6698b78a90baade2b6cf9a667821d5b04b996b682c4ccafa2de50aca1952fa9c865d650875cc5ccb296b6745d574db3bc32a2d25593a32637c8d2ca2fe1beb389d30a2ce56b5a0b215a09d97e569be1bece8b19674e46d5f46140d5615c135a1d64e46f9936746d5b46740be8dacca726d8ce95a13931cab0f33462ceb18b3aca1c159cbe8d399d6b5732fd5d384c5)
(k 8 15 0x2d6634b695a3146489912218a4f8b5acace84881b4c315634d9f1668f85f8c90bf57d3b060c499472fcaf1470955ac32c33eb597a1225ba2615a15acf85bad2b39a67080bf2f4498cb04997ecfad62d62fd83384ba85acd3192b398e17e17e628cf8cf2ea19f59cbf34c18e659655bc594b38c716718e5fa7e798c48c59851566755f09b09b244244cf9a68f834c9115f4ec850d496957d651653cc23e6f98e6d84e8ab0af17a7084e8b92dc2dc971a12342f4d302ac9b17a23e5cad634c2e4db09b1a61363846997e1a651c214db2e417269992cf8da0bd5b412a5c8c913b1962ee44c49b3a4e84496d2f4b705792a2f4e119d2ce69ad213609d26cab09513223e559a613a5b8c931cf7)))))))
(br 105
(br 180
(br 158
(br 122
(k 8 14 0x2e9763124b857cc7aca2be2cac48c4ab66794215f31eb29772242ca2ca6d8b71744683688d33c5d4bd2e405daea5e85e8da5085d8df2de2848d12a6180db59575165284224c32f415917751c5b8850f2ce85bb62678c3234cd0b7885234b298902f55f334c08bb0bd5bcc316e1772caba85db120bb6245d10a6796a3365ad6f19e63caf8368cd5dca10c7aca6941b4712ea4a8388bbaea5a81144ab5a428284518711b45a8950955d4c302c82cb3a4286b4851b430c599fa0da33495234174368368cd234285752f4c9)
(k 9 16 0x57c6194732430249855cb28da428a10cb0af2b6c79572ca649e61e67b8468a39850af2558118128415a64caf55c1ccc48d6adeb29c22ec2deb28c4b1e1896946244a8c2189185653845a8850b28b797e55ca39b60b52fcc30c5aca1ab25da518518b5956f16a2ca2dc8557c186d28af8c3594baaee758468c30c790ac28cd82c547312c98c32faba8df9930953245acbb85ddb363c26c4babe30c8f042992988bb96b2be5bcc0a86b29de5e8384951753243245690a0c29925684a982095384b523c594648b58c98b555caf926c5851c6796a15e4a9661d62dc5d36c6182e9e64a8798da1752547511a1e64285b96a6084a96504aabec28b5384a1064547064b3a778f7176ba810ac099d55cb18c4860ab2b78ceab62de2ec5b8e157d650c78479b60ef6756b142ad811e77ade3ad5f61428e4296a5ea3a31e51c60428460aca618b70b316f30c254b136c32c588d296a0c092ad286586fb1ea29421422b45ab0a31e20457d852bab29c20b50eaba86195f6140ef30d7716e0de302aead60ce8dedfabe2363bd8f594c93f41dc384b095e2f411a4a811ab09e63845a8b0879ab60f36757723ac795e32c584708b51825eb4a16a0956957721417d3cc63c2c55766d990439625e81ee5ea8e57cab86f95766436ca11968e85e85eaae61aea07511a324f31c20b15643bcc915f1596d47799e095304c303296208a1562c90a0aa4489536d990952be5b867857c77b321dec79b63dc709022ae2b660863c618cf1e6abb3a57d211973321fac08ab95f1a55ad8b016e429e6bb85f8f362cc395f6755d042987182d784ab3a2eea18508a1aea3045b9ee384bd594cd))
(br 162
(br 142
(k 7 14 0xc88b72c45cc5091f30c8f96f16f1d45bcc30db2c40a13ad6f2dc7992a1596748d0f72b4c1051cb167c5bc2845949563c31eb795b47c67458d9333eb99b618564c36c5bcef67419ec999d37c674f318f5ad593145bc214b79d65a8b78674598da588b78c98b32c4ae92a34a2bab596f04a96208f3f4db64c2146156f34ace9422a651c6156f12a1625bc850b112ac9865aba569c21c2382ce9591be038485694bf0e119136d6f15eb98b58bf32cd5)
(k 9 16 0x3265dc4a9651741d4ad16a06788a254ad23433a469a208d5bc2b2349de15a2b2469be33a5d41d4ad0a3b3ace9592bab586f95a469861be214ae8ba10a37c174ef17530c870ae8cf986778eb24c0cd9472a68f8c7aca6f8b2ade368468b688f9655f56f15a619620ef2343687a99e55833ab2aba2c454cb785bd652d6ae86f91f0b7b1eb2afa369b617d0bac98cf9672345685f46d0bf2ce30c5895a12a594254af2356f0428ea1965945d1652342bcb995aae9e6628ce8b883989704bb825c463c5ed476b4f51b41eace92ab78254f52ec0f24a825c950f512a3859304a9ea5d8578b994714759c3d4b72b2d69c15bd9d2341ee7a87a8d6aca469be05d1b6c79770bb1735bc54cdf16f5dc590c7aea0cb1c2c78b71b6c984b8df66d850122b7b5acea8e1473d43d449b2628e578b782ce6d9722b459b1e2bc2ea7aa8e6f8dab68bc96b1971591b6b795b0791c257b3a2cad58b396524c5bc2443c95a658598db34ab9aba6a8c782cec790251c2856b37c6087786f86f9622e4bf1db2caba9910c50b93d56730c3d4b709516218f2a65086f96216f2c5730c394233ac7aca629b62ca2ce7a8c796217551c2258f2542dc4982dd73254f70f50951662fc7918218f214675652c4db3541b44a85cc953263983a89504a91aceaba33a1d41d46d37c0ab3dd6f08f9866f8b792a574ad05f8b710216e6d942254850af3542dc214af18f0285671b54719f5ac142429b66f8214af2545b45689516b2a6c28618b99b62ddad5bcb1384fd))
(br 163
(br 142
(k 8 14 0xbd34a2da0bf2f4c8b4a708d29ee254161254aeb3e14231e42b2212a5c864c5b84294247c9516a64833242af21de3dc2bacf9c2b082549096b7d4254a364410a778e119d3dd7333595036c953042e4ad09509564c6f85b90a6486d97b08faf665cdf17b2540af3244ab32c88f73345a87b9930b732625c2d4bf179284eb0610cd28423cbc90a7797aba833c8b14267d8f0a12fcb78ab9be5ccdb16a5ec25447c5e4cb973284db16f2342d4930951b66484a84a9b6589d62e636c558ab9812e61932deb9b5a2deacba60cd55cd596f1ad2b2c0b7a186bd8ce9210b111a2444a986579de10a2b65e4429972f67597a628708708568e099d67cac97537c15a2559d11e7baae166095644599c257870823cf718a488950f72c43dcdb2f4d5)
(k 9 15 0x7989519f5ec33e6f97955c26cf71570af2cc2bc953843dc930675a5384b39792f411e348449861226a86a9771777344bb2606f9aa64d211935c412e1566f9aa10a64cc96b43264b97a5682ee3f992284354792ac14230cc51a4448d292ad68354895c415654cdb186688448691aa34ad69531cd19d695772f4cd15f0bd0bd2b4c4b2e0afb5a112bd9713346885097b1125eb3a3622eabd8618bd0bd2b43348d17b66d9d19b62567046986242568df97a34acd98956d7d0850b71662bcd50d533a64817b324850af2259d2ea668b517b1922ce5c8b50cf1913546495a62433a5d4c906faea5c85ed75091624ce98a11a354cb8bd9975d4cd06f8af35422cc319e324ad0c92d5ad1b4674668ce90a624ba8648cd2d4d108d19a1742342e91212eba98919719a6a83dd6f2b4bd5b4f50a11d62f467c5e8d69620bd67cdb2ce62859d716543346485dccd0c49426d97a2422d4ad9710cd2f4c33d430c57cc91b63542e23559317a30830ceb0d564c6dcc99b60eb15b67db731ede85f9ee4b8618f70ab17b30cf50a119f6b4db2e21860c323cdb17b2a67784d9ee1422fc77aee5e99a0c536c5c8ab0c515e2ae6a96232459cce839b2e37aab851b3e5ecc337d75021557312ca85cc8b1b66a831e7b9aa59ccc8da2ce408ca8d55d42141b64284299216e448b22f62bc7785c8c93d46d8499ee3684596a16a32a428db205ad06a97e09b11e3a8b736c354f70d51eab3836c856943d47099a34a3dc63ccb99a5ed752f56d1770950c915736ccd181167674e165424215ebd96730c5e8605d336cc50c52f20e12f59d2ce2bcd5574fd))
(k 8 13 0x6f8d516e18a24c314a10c2b225e9b60c09fa2f4db0d53dd5d0df1eeb2a620a136c3356531a1675bcc085699a625330c35d4f505bc459aa668bd0a995321ccd36c594a99862dc336669e605599a15e6aab20c32a62accd3242bcb75dd751890c90852ad77059cdb16e3f84d8ad5bc5dc5a956a98c397733e0db54cbbade79ada17717733e66aeab582d4635591b6b69670b533432417ad68d699a39ac685e9ad675d305b8c315666acabaabe1921fcc919ab79561926189354c59d170c307a986355a11930ab37d530931be325175d41ea314508df9de12e26d6f54cdb1751563857514e284558335752f4c90a124c0bd2257536c5d449b1aaf8c98438c897530c23e5bc66aee558588cd57cc91971ad19aaf8afb7e5bcdb5940f75dd652be5bd6b3f543))))
(br 185
(br 162
(br 142
(k 7 11 0x12a0f22dec89aa0fe1425f98a0db57431e51cd52a6b78cf3dc2de2ded2a8e09530455cc791f1595bcc536c1424a8b796a5b9d62f22ba6d9472d6908d38c367c2a4244439b6678ce9a519d5bd593140ad30cc5344ef0678629dec98beaba187315a50adb4a25c33d9363c54ccf9753225f433d595bcf304697e34a34ac290a0a9b0a3459133eb785f4ad2a415a67d79574e1)
(k 9 16 0xbf284ad02c51f5b45085648d0af5745d56f30c5645f8acade23e55c2844cade6dafa0a111a5696d08b17eae8ae96d21c21c588c7aca10ebbafa15d2b4092468ad6744e56d16f35a67d7d17d0752b57530c4e42845e4b15f45ac28553574db3bcc50c795a2145b430cad0bf234c10930cf9532cac7ada15e2a430d7d0b5214ad15b0bea725bc57ace2de695ad2342ca6d9592ce2ca33ebcafa6955d314f30bc854d6f1cc1865f9525685f4ac86197e56a721664a82b250af22cd5d02f25dd916742fd6d2b4ae90a7082ce79877ad61de2ceb78314993cd7d1ad0d8ace4e4b918a678bb96b1523cc2cc2146d33d9d23410a174cf18634416a174992725d4b90f31b662862833d914e43159d0c53cc8d5b4272bb8548af1de33c2faa39595bc9c98616f16a4e4c354c152578ef0be9022ec3dcac9666785dcb399e54cac861ade5b91a1592de6789caa65585496f2b219e1862dc4badeb39e6569ea2de16e5acf70971672ecb79ea14e1660af254b7aca06d3224c8b7912ac9ea14e12a579e6ce82cc9538412e3dc790f71e63d454c4a84a9ee19e9a8368953cc1e69ab0a3cade1ee3ccb50798955bc8d02ccf55dc3dd6b2ecad036c7b92e3696f2c46d19e5398f28e36d6f2fc4c45bcdb2e45d825cdb2cd9134a08b3dc79863d6f1b45996a16f3dc3dc792b41473dcbf22646ada0264f75645b9a52d623e6d8f238433c3dd6b1672d67991aae9aa0ab2542acf70bb0a3adeba9912ce28e5f4b584a9725f8d51670952e4519ea6185c8f50f71910953dd1f15e2ee5acbf354b71770574b72fcb79ee2fa1532cca11861622b4614a15e461450b1eb386196b67c64cb7b227080b354cc7850afa35ab298a07f2846449538454c1ccb3097314594a73541651fca13056f0b11420f22f25097d1792c45d565314ef0b190a2fa628c109310a6a81a4398c3314214e1284bf36cfd))
(br 154
(k 9 15 0xbda8e302ce9620bd2c56d0fd35acc99116ab6a8e33abe8ce99559c1d6b683d45eada3f4db0c359d5314306758d50d91143665652b6b7845c63d770eb5bd9919d604c997b56465451cf307e986a982d47e84397aa982f55351c2f55f3ac594a38ac9652f4285533bd750c91955bc1755e45acc93bd875742caba8d5b2231e5dc5d56d15a2ea322b68d98d99425dcbd03d4cf2dac891ace86d9faad8678db0c78eb2de5eaeaa98898285535d55d0ce977594c095359c31463c708f52b45b430cd29cd284674d2b225e87a8bd067b26ce91a18a2b55d5653905699e11a35428446aba7982351719e5e8e10a11fa6d85a8142ae8b53142d48d05a91abe9e606d98abe97a2da674e116d1c2574d521c5bc15ab695d15d564e10fd10e2f4eb2cc2c457d590ad2ce186ac9e62ba2fa5a8ad17aba8579aa3f410a51842ab2254e10fd1c26d8ac82847e962c883f59136cef3245c4322ac8564f30c8939564c32b4193754ccab246b3a3f46458d06a8c3234648598db0a70c917a2146a96667b22b683cca319136d7d3d557)
(br 122
(k 9 17 0x2ca19e17a654c33120c319eac9676b4a983c8c93226a869456864dd5099694bd0c315a234cd0cf186baab2be8235575c41a731429c688c56742d4b35bcbd8678bd91372433cf71136043dc1aa59b226d85484597aba86d87791f30c538870a733ccd55d6d51c6c4bd96f51cb298f16533aaf9535d457c5bcb1acacc8b796b1750d8adeceacaca85ed9d62430d81057d9d5d5792e22c62f217ae686a965674594618c934a66aeaac8156d68b7aceb297163422c638bb95f2d651c51d6f0b55d4c30c333e63caf8ab24c2ac67c908bdab2468b52f447caf96f2dc16aab8baade7985c8628b91e42be6ab4a2c6b29b62c667c12eb79b62de54cf717b56430d753256d50c58cab8cd98957c191316614c796f2f436633c6ccc32f4ca98b6357554c1425e8cd56444c2b6ba8284d4aeaa998522634aac85d4b3aa66158d2f4186688bd67450c5d4b52f6332c699a0db59cfd59419163c172c49b6ad867aee59466cc8abe1b6ab8b7846844b22614bd05b88d186448bd334614c50cf2b5595b539)
(k 9 17 0x3dc1d64e47baba63c18698ade5d46945b59156c27261831459d7d4e4ba9b6ab8aba6616a0b7840ac2759862625e8c905eb122c4a98d39866d82fcf7355752e21923323245eaea1753256f062adec781b661aded2adaa38594714953ac6442ca61aea2ca649de33a5bce10ab9de1d3095644b2aeaaf833ab2b2ab79b62be54c63cb58db5958d0b28bd63c2d62acb12a6594c90ef0c51de908cd30c6a8324408c329ce10ba97a19210a668af9aa538498cd272594c507f2ccdb5b5433f467462d910b68c8b3ab786296f6acc9ac25ec1aa7baae18f16d5bcf716d3bc36a5a8c892a3242dec5ada75aea08519aab96f0951ee3165e4ef1935ed7516f17e6a86a96f2f6d2ab202acb30ab29ce11e60ab3bc3bd951e62d5210c50548852deca992594db584654798e119216ec78d88fd33a6dacab797b16531eb18648648b32d5816440c96b4324db242b0af22de16530c644b29b604aadeb2aa675851c5e95f31ec883256f594ef0c7aca79aea16a6b4594b1b22604d2ae21863cc7786498f2d6cf8c097b0bd5d438563644354694c516f594db15f15e2f45aa42b683ad9d17b6946a96509506492a34a668bd3bd751573cd5950d1d))))
(br 190
(br 158
(k 9 17 0xe106f8f3142468509751750f73bc79aae648ab8142369be618b1385350ab9c22854509316e0af91e5c8a130c15e3993908e8c328410247992b79e61927b8498d88b3abe9c96f0afa72624a11392de0f35bd5b2bc56d8108102b4cf2be498b32a41529c9421869aaae7096a1771475bc5bcc313157ceb055c8f194ef04b98617e5bc9cabe55cad8bf284db0a15dc63c55ccf2de7b8c48508508aa9c9c21572be479313bd650d8ac657c9c8b29a55bd8505bc548a115c5889711a30d571771b15bc63d8d34a5d55f4d457ca38614d2b1231659d61117050acaaf8ab4e4e11765a97a18633232c81040b321965496215e3a8192bb8c33bcbd02cc2c91a2046441b4468f3154a16640c926d7b08f192ab8a306daae284f70bd95758411e328a14e4e12f4162ce822458ad657c304a137c62cb38a13cd21594204664a10648db55ca9654284205750813843842f55f4e40afaca5e9c21027bac25a99a0811925a8679321925585a9e60a95d4cd18d312152ba97a05496f5d4b50a910266867aae192ce803d33c812d58908913231ab58684a103291e32ca915b69444aea2be2be50b125e8ae1326c42de678cd9025a85a95732414214267ab612eab8abade17612e285a557c132af96a5e82be408895d419e44b3266aca1725bc0bdaca2aebbb32147225213344c98933c5bc102d8840b12678c496e5a8155630a155c17b6959d132b797a2c62b62deceb4a33acc99246859ca115f2de12e4797a0b94846346faae09e2ecb50bd5bc5bd4505a93657ca926423428481152324710a306117b204184892f45c840952324336b78a90a115723c28e47ade5e95f2d57530cf5)
(br 162
(k 9 18 0xc30af3cc2ae678f30f31be8e95a0c88cf1662ee7b8a355c588284a3162ad8674c7aee30c55cb159cad2ca0f72b45bcb11528e9c218b1ee186b3aae5942b4d107995a1ee70a3a468ac97516f16f1328f94711f2deab8b195716f5949cb1e6d855cab86d0d22ae46942458a91752b22ae2cab5ace3b84695e04b13228c8b1622a51f30c2b6ac861ace58c1622848b10e2b659c8d63c5ac28d6706d5bd6515e17b2caba85196315e33643843986b3866ca11652c55955ccf028e8f8da5888f8872a45b41751f1355949908f15730c19e1d46d0bab283b9320ee1fcb1284db37c2ae5942b455d9d56455cb2aea6184755704b9621875acb7942b29b62ca142b789c95d152ab85090e679de16d2f2ab84396559c2f2ab99f16559cc792615211a388ad2725783c8990a92c4cb3ccc506d9422ac468469861865c828cc32b40df15a1b4b91573bcc31b65882fc16751d1f0b5ace5d5570b1594df0b29622eaab9de6184b93905904bb1e3695d284332508df8992deae825d992c56536c16f594db2acc51790da2f2684195c1061a6ac89425b430c51c1b5172fc5891a17e59c22cc311a28c28e5ac8b2c4ad384fd16f0c533c0992a426a5d99ebb95a2ce2e413c28cdf2d62ecad056976204b516f3cc59c6792615e1592bccf51c14633c89ab612133d6b2b25585695246833d650a92b42a4b791a5b84c8b29fa6d836c991462e4051c7959c812b2b78459be0b71be2bd672a45195a18a0f22e49908b16b2ecb795a17635a5c56f2d4688569672a48d30cf5)
(k 9 17 0xdb19231e608b9062461b16ae9770c32eeb097a2c40bd5d4c3162181574ef056dab1425bcc31626f82f56f181574db3142f6604e12de5a861830d332de5ec15b264bd694186c096f26666ab217b30c674c0a661c9564674c4aceb7ada0334bdb16618bdaeeac9895d4f516f16f564bd8b0aea17b37c7586b4cf98a58462db532ac0aba2de5aa3a2da1a75b5ab0cf9671d65e8fd6740c33cd814cc1fa33a578bd59cadaea18a2b4c58b38648b362cbc97aae81fa66d672dab795b63c1fab784cc7eadeb397b3d53551c2da668b68152c48b95b4db1e617a11aac98933c19ace84497a344674cd6442e4669136f45a97b5b4c30b59ab2f661ae27a86d85a9863d5750df0b136c7a9132ea2f6ac98a0bd98b30d751c236d5d1d51b52c2ba8ae98a0a92d56d17533a18a608bd91a15d3147b95aaca3a3322f41c23326199a19aae86d99d2da3dc36d672f56506d9675746acb397a62a720f533c708c307a8871865e9b611223447830c58aea568f502349b2f4588ad3f59d0c909718f4e436c619fa0db5bc9c9ee384bd1391c2324618f31be5687096a1fa7a942033ca12f4db08d16f12e5e9ea2d433c589772b4b31b68b8c30db57c594cf1c10f717536cbd3243842a4c92d43846495a0c93bccf8ae8b29926d98a19e5983ac971e64e58f1813d58b07b8648b1674ad1661ee0cf3dc5895a46837ab7b821917547246d674bd1c12d415ac08186c88cf2f5390bd6241914e4bd2343dc9c96a189724c09eac582d4b10548790df2c5bd36cc55b43f45687e8f50b6baa5eb3a33250808b5accd9be18a779862f43bccf1e6ba823cb78a12f42f437c6d2ba5bc59575314db56c2b6314df17e18a2ca7082b46b0af17e37ce130d170618af3147099e16531267821c549860cf30cdf5acf50a11ea10e5bc33e4397e33cbd0b5836b6667cdf314db16d0af08730cc5057986568569ea31e21c5784b8cf3d48d3cd674d557)))
(br 158
(k 9 14 0x28458aca18934ab28b5aae608509920ab5b4ba83a986ab95a0c3564ad2ea9a94219130c64aca1621422143aaae112cc94221464aca32ccd37c5a8bd0d298217b2424099a2ba6485c8b10b112a6486d866442962ba99a18612633c8f0c9334ad55c6356f4d42355d2f661411255cbd99aba861c63d6f23463d7b59455c55d651912ae5956f05d92a5957b324bd1967783f45aaea0932e46086d8b91622dc649421262dc6496ab28cb1fc5f8971862624389304daca4684b96e0ae99136c5749326c2e4b73241652dcbaade0895d416eb7aca4b8c28d4acaae8ba8c4aca9c94205490e4d8a117e5a97a758574bd0ae96f0a16355915d5b4ad033aae9424a8cb694142aeb0a1395b4ab9852d42ae669a509530e2846685884d91a17e5a8d49425ea721fa2725e87ea6a6156f0bd6246a41a5285892f466abab29c20fd62c5dc2dc2d42d4bd23cc34e44e45a98b62419a264c31872f45585596a325430c3a72625670175d516e5c8648c32d4102cc99a1532e430ca90a933264b8a186186d48409773345b82dccf1471020da2d48f30ca10a112ac485085b8c930eb78a90ab335531b959cbd5d42344e42dc4c91a5e8284308992f4c31a50adb225ed6f0ce99aab992ac82648d16e0c5a72d98b70b796e6196a30eb381869c9021a56241b6b7aea2ea30ed2a725e9420bdb4a5bda91676c455d913125d4b919d2ea14312e286b7bb6cc9922420b508930c55902cc8c91391575d46c57b2f4cd594f5)
(br 154
(k 9 15 0x324bc8baaa619f2f6618baaa6c086b45e8568bd674c885e9815b5bf16e2f232216eb69b617abaaa65646b4ba99d07eb02a998d2ba564a108714218b2e27a9b660416d664c6962b2850aeaa1ade1a30df6a5750a12fc2d6ae8c5b025d4316c0aca6d8c08ce850ade2bacc8aeb02c584687ab16c6ab20bd5642dec687eb02b280c925da92f45a8d51beba85c4df0ef5d4ad04c5712c46645c58d5bc2b419ec6adeac9c90c91c12f5811d5142bab3ac88ba8709aa12eba99d604b78d50459726fb2217a648c88d5234162354644c319e6f8e12b4644ac9ea17532c4598a0873242b4e12d56d55c2ae618b719e061aea56862d57574c515d3ac162509c219131eab8c8957634644bab0e31c36c30cb6b222dceb0bc98d284b685eca156456da5384bd02c436cbd6745caca644c086444697a08536c1915bcdb2f4a10e12b5793f42da31ab797b5640c72f55964455c8717b2ce4a8316ab97b564cf07eaf230eb285eb02634186c8ada6d9ea0b6b0eb39752d539)
(k 9 16 0x5a8d51b63027a85eaca0a119a614fd57459c5e861864aae186c88b5334d685a8c48cd99a6457534a2ea6756f02aec88da3ac5bcb530d815b430d7b05cb2e31eb08d699916f0c33122c5ab5d4334e497555d6d2f61866ac694648e116ab6b027e8ba9570bd5bc55c5bcd3aea5ed5918106297a6956f0b55d56d4742ae2f4c0b9a2de356c0979284bd8708df35459c6a992336284bd8b3992ba85d46ab3a1d68fb4aaea8e1a95bcb198106484a942675a916eb285d8a92d4bd5d46c42d42dc2f4db1862ad650b7225753343245e84499aac85945aaeac68ab8d504495a618694c0b4e18e55cc6aca6d8568d51922ac30c6a9b62d59f0b50ad7144c85ab1236d212b2242b38d28618649565a8cc9aabaada0f530c6a8db17a1722c42e45097ac886d9121ea5a8ce85898f0d490e64aea10215630cc9334b385e4c8ac617928453aae0bb58d751535bcdb5943542f4c31650c9314b105dac62c41aa594a755c2257575c5d47a95a2ea23ec0855adea9829ce108f1927a96a16218a5a86195a24249b561712c43245aa42162354cd121162334bd0f559cb95b4fd0d4aea28430d5717a2ea63c648cd59454c5085084aab2618186baaca10e5a97a0b29424a96e758ba858aca2acdf038ada2da6a8c88ab0cd255653851d50c2f4e28142cc8ab20463c5bace19a35259cbd36c675ad59436c36d65694c68d68c882f26d8c6b22255530db2b261942352645670439865a97a10236c5dcbd8b52f416e5a986668628a9066aae6788705e99e2b55912619e558b70bd16f0bd55d592ea1fab38ab99a2ce5a986b685a8db02f27e981284b398d34a6d97a1ad39a635a95d40813f4ab9422ae26c5399e0a136cab16e2ae1fa55cbd9022dcc3335653d4153314db57539))))))
(br 100
(br 185
(br 154
(k 9 15 0x1671760469652fd3b0acb4e675771ab0bf67d5f3ac5d4c398e0bd12e2dc619d60953d4508bd16d21cae96616625cdb09d32c2cd750ed0c55745d4bd2dceb04b8b30c52dceb2d4604604db3f5530caaa61b61d6a9ada1956443ad5f5d45d5671992dab2a86b78ba8579591d63bd432b699830ce117e33cb898104b8731c2b685face2ce33a3f4e11aaae9b61b60e11966d9777257d16d0be977574e167c674cf859cfd1da2b46ab9266419b18654dc508519ece94636c2f4214214bd6745697e0c72fcd55b591031ded146da87085e99632632232c1d6e0ba6c08dfb924e8df96230cbb8778eb74d8112e1e6c9828c8533dd56747246756f7342bc5dccf0eb0ceb7e5190a3924e89717b3046fd6f5b40cf28c609963bc2bc32cb33ac18128cad32a3eace9c232abdabaac8ce8798b795f0a32d4eb0fd1d66d97b0eb2de65b360bf2be574eb1fa12a77825cfd36c5accd9472be769861d61d67787e9b61e63b4778eb32c62ccf54c2da574f30b318e126618cb3b4d55d557)
(br 118
(k 8 12 0x2f4644caaae1d63355d16d61418a2cc5f86794616628c5f8cf5d55716f05e97e2cc2fd6f5b42a65984a84a94261825c851425f8a35d4eb0eb050aea6185f82f4b708d2cceb0f530d6d4cd47064ca30c369c60c0e167da52fcaf9d61593ad7b18709518aaf8d52ed5d4ec6940c1966ca9d6b08ac8cd14614675ada19a12a758c71521d65e875946ba82f5613025e4b886a96b25e30d75097aea31cb6ab25da860afa3a147584afb5a33a57d831aa16a31c798b30c518332ca315b6152f5b4095385a517e2a4778b32147087092aca86151d32c0b71cc3ace1196c196731432cd55753f)
(br 122
(k 8 15 0x2547785b8ef335ad1fa1b65e825cbd3ad470b798e25c146ac83bdad5a4cd0ef0ef6b4fd0ef16a5eca992f2f54304ec2849d9b654cfd5a4acb0a2c62be14612e31cdb3f43ac57c7e8c736cbd0ef0419b6af99a9f9592a61d66c428c7596f0a35ecb4b3a163344758ceadeba87585098e3bc2ec5d4b492e33ab79b67e82d24a92e0875bc1fd6311f5a4db0a112a7799aa1aca0c99b655c2ed6b0db57c5b83ac6b0db55c315656748f8b59660bb1d6afb169f833c5799a618db1eeab8d38628b355c322abb3a7587b8abb222d53f0b34cc6746aaf617a6b57504b8b370433c7585e99ace91f5a547054897146758d516f2ca08528c4c9726d84281b499234ac9651651b59d3ac1ee594db31e7e875aea10e6685943999a2ec594af18e6a9660799de66869cd531cad0a91aa0f71b435236b8a4b8ab96f2d22a59d08528c68575345435b41c955d470a3baa1d61d6a3b4a0ceaaea399a5d43ad335657d)
(br 142
(k 9 17 0x5bd6516f19128c2dd210c533aac83fc618b73156d18316f19960c95061ac6acaca15e31e12a5b96618f594a15d4eb1aa14a1c2628b19572deca95934a3a6ba82ed6f2aeb685d8eb3260bb14225ceb1993f56f594db1a516f09516f485952f6b08acaae10a5bcabada0950eb60c66adeb285657b1ab2de5b59109519d32ab7acaba9de1b630218ad286744aaea6d460595326b09d62da32a354af02dc674af585952b2758778db09714a2844a9d6baade1ee5d57b03dcdb5842845f8f70eb3bc6daea1de1d67b8db1aaacaae02dc518c3254e11b619d284598674b72545a9d6ca86d810a2859d0bf65473085142d28b51595eceb0eb384c50f735436c2d42dc953ad755a54701c4ef19d195314eb0c88f751da50b1ab62a675b0ab48ad8708f70e1286c8ac6b281ee3559d34ab49655ec15e708cf82fd9f18347ca312a758cf9b61c2b387089508512a758558953bc2dcd53dd5d4ec27660cab8b70c132a1ad3159d51ceb09d8e61762142745d98a334ef0428cd714ca9fa28e121196ad98ad29b604e89336cfd18a6a8ca89535a1b62fc2fceb15ec29c205fb2a32ceb1de2ae51cdb0af9d62be658519b6384c50eb196344b50f73556d07e8778fd6542ec7e98a6d84a95f2ae5fceb060c5198ae28628956542fec196b614e10599fa6aaba2865bcd295d2be36257d210ceabe50d910952dc18a9d92e2cc25e6fc7f28c539b62bc5b836ceb2fcfd19a1a5674d119d1a54bc25c32c5d9d6c18a19212bc1d65d86c4bb1faa19796442541425db3a669de1d67b8254eb1912bc64c50c852ba5184a8a3334e15953f)
(k 8 19 0x16e7baf657d3b0c5ad23ccb695f4fc654ba85daca1610cab22b6a863660e6b0862ac628c538fe518c758c4fd932dea1aca2ca61462aba12e31c2ca628a11cc33e508c528c5956356c6455716d2de5955306946459319a0de518a75953f13f574595634eca39b612f09da7e3222dac993f2deb184fd3b5756513b54ca39b67b84289d14328c31c694b6a7e1434bd9330e5ec50d6f2a61914fd3b59451d7d13f2dac2861885097a7ec286755b0a115e17a53a86b2ad206db0a5953f574e10628b797e3665b45d4bf5a5470db58c36cc79775945946d8b6a8eaf8b4ab65741eea38db55c28eb68c34cc1262c45fabe162a381fca31652cc073285652fcdb4fc2843156d0ba8c55b4508b7acaa1aa631e1690734fd91306b297d13f15f36c36d9f1653dd5d4eceb051cbf19a21414e14a65a7e54c4fcc28afaba9d9472ae4b8ad96d2740bea19766d80db2d2b286d9715b4a750cc7354fd)))))
(br 175
(br 117
(br 154
(k 7 12 0x24cce9833526656d2e23526655d0c8b2ebeaaebe9572f262d5d2fa9e8b6b2215d2fa9e8a98c336d87306d585dd571262763d4c367c172ab9433062ba644c1aa6306d5b0227a06297d24cc3286ab86a4c09875e46bd5754d750c3306bd85e86f10e10a478df18e2fc5d8c72f4a984d8c73d42fd576fc23cc313d06090e1fc4baa66586186753d60d7d0cb19135e31553062aea254bd19d0c55d4c30ba97a3d5432dd6f)
(br 158
(k 8 14 0xce9da33a7e84299d060d9d2155d2f45a89d9c529450c5a4c118b5845a4a18d599758d3b0bd1fa508989961961611915a460d5d254bd16f2959d6941a12f6152c88cd92f4c4bd0b51912ec4fa86d58528bd0bd5759d06fb322f433654d912f62c6be8cb2a42a65e9995bcaeaaeba825c5c8478972ec11e4096e17e4f90adc9a533a18b485913520b71762fc8566458d852843169085d89718e509fa30428575664a50850855bc950b18ce98b5a42dd6f214ba8316d48a1ad227ece90a352674a1aea2262dea1ac21de584c1694bd0499fa16e27c12a9892616f2dc24cbb2f49b1965a812a675a92f46759957565042ab2085564ceade34204096e4299d565a506756f18725c5db32b28ceafa0bfb5a4299d1fa12ab784f99d042b8a6749569427cb517ab48dc8d38675a75bc2fab78a116e2caa1bb6cc8c886bda71af5f59916e548b78249762a4bd5d4f5)
(k 9 21 0x2545484fdc52d42d44fd5d276d28c096f13b575850b55f430c54d435d426450cbb05ea8e0b50c719731e4b8bb594bd50d750ba85a54327ed28c19432762f4bb594c0b3a13f1765d4bd276c28618b4a765d4abafa3320b17146959d4fc172a1b0258c13ea1ad22deab82144cb02a986045a5a5675470b496a51c50cb72a6baada7a8ba8b69ea2f25845bd6d60c2f42e45086f93e25e13e30c589426385bd532d26d85082f46d942b79632ed650971761ea54cb491e13e30cb917ab6a8619d284c1aba2c21814bc33aab963645650adad2c295d4ec50cb785889f5b46a45956d0df2dabc8d296f1655b59d60c5a4b296361436c5a52f1630c560c638db5945492616560d5d4fcfd0bd12609363cc0b0a674a185a85a85a4b73153f5b40bb4bc618b7142b78694a158c2ec6cc27c4a8a11cdab6a42ec931af2f2c0b06142b18638bb50c2ecb19432dd3f59460d5d0674c519d2c60cb674936153f5645955705b893694574ab8d29262ba50986a3855c142c8adeb2aa6042b22186cfb0a5f4d285f93f2c61a5095605634bd650c297eb095d4ec2fe55cc30a1050acaa985b9532f5435d51d)))
(br 111
(k 8 14 0x2de9a8b38484aeb4e668a99630b930cfd4f410a3356f2c6a185584841fa6db663fc8560cb1a7e2ca3225b5350fd27a27a66a860fd595630baa7a898b28322bd82b57d6ac6b4d4594c897d2f6b7986ab851c9eaea15955c9eaba1750c35754727e6142ac48454986574c2a7a7e8cc95d33a186609b330cc5861ac62c65d93f08150c18e9e8c3aa6559fa14336c5d98ab2830d7b19f06daa61b6a19fa5ed810a99fa2ca2fa644ce86095a3b57507692e9e85fcc0b3a5d55930d574d4a1013e2a4fd28498861ace1fa2eab394a9e8b78b79532da64430d3d0a118a2da645535d42855955c564abaf69a8628ed1fa2e23b5634fccb18527a0b8b567eaca2a68e85c535187226645651874f44749a9655f55718523a4d43567eacac089e8b296913d2d2a386297661af64fc3f45e467cceace9a86d8ceace2f6ac98a30e5ecd50c38768fd2ecc30bb355855745744f48eb0a1b630e9eaca1b6574d558d3b)
(br 112
(k 6 11 0x286594286b484d5432f4a189e986b283f56554d6f31c26a63aba16d50c61d3d58c0db19d4f565038a7a2866da6a63aae1632a64d4c71fc694b68659830a91b6b18c761469431d855741fa3984d8508e658cc75953f)
(k 9 18 0x24c4fd435945955712f2ca5e825d574ec3022ec2c47f50d6301d5754f427aba88557458ca533a55c9d92e12eb7825d834fcb18b18b1a8615d6a53d31c58c204d3a7a5d89e93f6156515316f2fa352ae8a9b02ab850d6f2ed352841632156528e17a2bab2a7e2c630d572fc6145749f95209f55c594c30e618655d531654ec5a53f25c2ba9d8a1aca5d98a060ac69f8314d192e17aa996355c8d9961633342ca66a360fd50cbb0bb32c09b12a66856adaa18334bb4fc9a98e1522d213d2da14e669865f430d6509f50d570be99a5b45a53d58c970a196f1527e850d651435b41fc3549758ccd4fc09f67d4313b143595690b6ad29f838842b5a30d3d04f9651695b54326a2ea5953d3f4bb0509fa5b4c18664b7983302b28b909f0b1aeab2ad22d22e56d50c59465cb7a865f5570fd2daa98c08b2ade2aea9a6a30e136b795716f12e4c575066aae1a71af594715bcc3028498b22322b2aea2cac3ac69e98e6d9ea0b294a27a4a99a2865085946047350c9e97b3d43d4ab0b2817ab2a7a1829aaa613ea19b61266392e1820d5b06594db1964b8b298333463a7e165062c9736cfd23aa1836d65066acac19850c75753f46c4fc2de5eccf8ba98e5e831c4299a04299ab296d4742f631cb496d334cfa7a18eaea7e17b4f55960c334c30b499a5b419ab79fa13f5951d13f05a5653356f4f413e7a88d99a322b79655d5430c74d419f30ca1ad29d9767785d44989e87aaa60f55bd431265598e2265f87a82fc4a93e6a95905bd753d45bc5b54347c4f57b1266382ae6a92e286baac6147574ba8ce97d2eaab8baa868d98602f5a54f49515d4ec4ecb513d1865d4f513b354bb11b13b08e95d4ed632eccf017554cb525d631631312ba25eb7a7a5d84b8a9a6a2744f4ba96aab82ec7e8b524c4bc4f4bd58d3f32ced))))
(br 158
(k 9 19 0x2155716e11a08523d652bc3d44098e0bd2545d54318317750c25e9f860ab2d7aca2867a9760c15944a8f530c2ec428c71e61764999e2ea1473dcba8ba8bd595431360854fcb789f96f1c4ba8ba8bd5b4f504ecbb2543042864a92e2765d97a0bd5d425c2144ab5e61d653342ecba8ba99a214f53bc336ae83a85d90a156ad98f1572de418ce8c99832c66cdaf15d146c5b0eb28508c78eaba830c71463d6535a369420fa589ea7e9b605d0adaca0f495674162799831832dc27ccda7611a27c2dc9551c3bc4a89f5dc851995d451c28e4d9615b41825d5650f50bb1ea46aee0c1595830954ed4306092a28eba9612dcb51852740ceaf6b292a2d455d7547419b6949514319750cc58ae2f6c385997e56d6508d05b92a2ca2cb4a2caa1b3a2b258c9d99d2b6c290a2865a81254307214726c51ccd842aee4ab4ab0813eaeb0a142ad8b530456cc19571b751c51cc98bb96e4bcc196521460cad976ba97a16e56c2deab95d5dc56cc08ad9ea6d8ab95b16536d9b0df83294217ead876d936b4c2aca978142ce9ea2d5471872ae51c6755b30a70433ab2aba9d9fa7584d81d4c10bf242428bdaba6684d95a30636656cc38619852bab5827d872fe9d98f594fd15709b334b283a9faba9be13b3342ae569812c212ad28da97a5a82ce5a95a3f4aeb0a05ab5a7e99d594e1)
(br 142
(k 9 15 0x16b182254b316558cdb059ad6558594ab1de0cd594629bebc9a52ba5b4ca855aba428428bd56c5747792ac28518574851653f4a10fd59cc536d831b11be674b68b38c18a13acc50c53bcff18f2dc1ee758664853221913847792a5b4214778e111f1de4a96d5842143ac5784299a25d930850855ec5ed9328d9d65425424c61b1e4fcab9466d8cf0db0a130c25d9328cbd17d16e59860cbdb2a4a9d61d630c1867595e7788f8234c3366579be628ce8ef2ae36c3f47797a2fa10a254b70bd2842f42f49564ceb5d5470659b616d36d471470c32ae579be6a834ac0b0663c0853acb35643acc1aca1c2614d28d50b7176604eb58c0e21b3126c985eb064d9d60509de2f65e895166758e1075b266d98a1b615e2f4c99d6ba8d551d2f0759570a13dc47cdf65455d6d0df3543ac778df5d5530eb19d10a2ce54d851852bab282acd53dc674ca86ab4a15d215850bd30ab29b610a2743e8b51852ca2d4ae9660428db17aad95d614a13acfd0db06f8bb36c30e6d8a3574214bd15d30a6a9fa0976142dc5d92a30a598c389557410ac299d34a34aae97a7598a19f64c61561167322a38ae9ee2ba6aaf60eb15e6946f86d86fb062c2b39a5574c50c0856b26a9858c6294614636c6193a18a2fceb12aad8c3967575850bd2d42f2cc842b0a10aae84292a675653840eb254d285f8c598336d5d31413f3345d8ad9613ac951572a6cc862abaca8d89910bd5e455d9d59460c1d63dd8f54cbd99f06289356d3f0c35fd853bd3b)
(br 126
(k 9 16 0x54c5dc54ccd2ce7a99d0db1de6dd57061aae6f820cbb0b36bd2f13e5dc644df8a130ceb0f73543ac284c712f30c559c20a330c558b7ad66f86457119366c62ccb96b1af58d2f1915bcdb0285af18325cbb9d63343acb196f2ae6d97ab283ad770e11b63bc758559bea9831475a3e3d583025d533ac6d9772f56d0589b630c3bc604db0eb3d5a52ee1b63d42bcdf6d47d45c4c56542f47a8f72d404f98ace9be1d637d5715724c54cbc83ad7963c37d9d2843344b9ea12f36c284eb2f5750bd9d636c0ce8eb2158109f47d610db59d950f715e6aaba1c23bc3dcdb0bf16e2d42dc5fb321724095d3ac2fc6d8e128c18a5d4eb1ee36cbd0caa3e1462ac6195e5d4214d537d6d51c3d4c186958351c4bc37d830db5ad850c29ea30a659aa16363cc196b18351d950a1ad614336db319158c322b1a5e2dd65059ad623ec19655753f0df0c325e704c3ab612f56d9d3161b637d672c22ce6d4cc8bd0f57055709f0c18429be588cf9b61d661cc305097a384778619b697ab61be30c599aa1861b6978ad9aab1825d930979d6c38c79ee18a61c6a86d8cb186b39bea9b0a3163161d6bd875aee36a0bd6459d2fe62d577741bea186f8a9946c58e21de3265c464d876755b0ef25e61c61953615651651c23ac1d4f70df15b594cd18b32a10ac29b659c1be5184f8c32a66d98a09f1834fc6f9b63dcd55753b)
(k 8 16 0x6289b17b17b314f32bd470db18318a79a7e18a30c79a7628e2d69d89daf67b84fc2acb8a8636c7799a18a27eac83bd3b2f6ad84fc5b99aa1b3a0c70326b2976778b29b65ea861aa25c25cbd51c1ad17a77a8e171564b299b32ace93e2ca778ac8ef6b46b59f05d9de5ea8666aea2a633a9fb0a15b3ac7782ea758d12bc5a82f4cb9d64ba8e1de0ad2eacba8eabafa1870b76758f30615a54cba8669aa998778d11b6354366cfaea2b2ce987066af661cb7956a180da6a8d12bc50c2cc4db3a1b4ba8bd3345a8688bd3ad475b4f5))))))
(br 175
(br 90
(k 9 16 0x25c4697a4ec49a3a17a50c2156f4d45bc3f42c49a8bf2f422cc530c2a4f51570b12ca5a53f0b74bc595534741622dc304bd4c53d32ceb1651472ca8d8c704998e5584fca397e614538953ac5945bc5b54746c9f84fcab18624cab95331c5bc3565fdc52fac08c184aade2de97aca2deb485a53f15b51da53ad1d09d9d655c694c713f19a58cab82fceb050b6617a59d7d30d3905b97d3ac558c35bd654f42dc5bd5327a1d65f8cf021d652da1529eaae6182f4ab1432a69c9570c29624f44a98663a6a7082da4d4be93d55cb19862c213629cc2ada4d455d3d135314eb0d298d4e42f53f26a4f4ab98e0ab92e5bcc31766a82dc2dea983d4c0aa69c93f2ac9e98e0f51e45097616d1752c24e51b47c13563047a3e1753147755c2eaab8b089e8675d49b2f4664dc8c55d4c898d2f29c97d0a913922440ada7a85e8a91fa5098666830d532ae4f405fada26aba93d55c55d631574e4c322c17551ccd2728d83d449a724ec3d5632eccf0c50a12fc5e4b38c506298631c40ada1365e93506199aaba722ae9d8302e2897b0ab786656d55c2da668b6b0ab193926a3322f4b38c526abaaa630a19a0934c4b18c0b062c6bca5e59d6d4fc5d45f4bd1632eac29891a517a1a5204bfb3213f6956d32227e2ecbd8dc8c35bd8516f6253113f59d3d32ced)
(k 9 16 0x15630cdf16936c58cbb0c72d237c6da7e2ae16911a619bea38142294df2ca6183142ba629422acdf1d6a3809730cbd0bd24cb9a8e0498b6ae65fc6ad633153955cdb1571be6a8254574d551cc296538417315632c498e67086152f1732c6b28c196335416e6a8c48c56a5731735b4314b1b061a9695b35940d55cda52c62ca18a49942aeb562c630a50ad26da7e7e817a66a7e17a15730c5bc314972f4d13ac4fc18aa39d62a458cc713f55ce113f37c3349f85d9de15730cb18b9985574eb0528c530c58cd537d3b4742c29f97d046a7eac8758758d58b911a6a8c54fd6d0b9a7e6143ac6ad3f13f7142f48fafa694c513f13132cd55746acb78619beba86183ac27c9717537cc3314234baa264fc5b4ae9aaab833a262be8b99131861571d661afae29853144a82347598a25412a5d8c311aceb4a34a116bd9aaaea7612a2fe1575f46e47911ab69a50cf17b2ae3ac8d06917a2357d574c50c71d62fac18c31be58d754e4ed08d1be33a34eb69752f41732ed7b030d7b4ecb29be19d4eceb5743b41c2c398e1c2bd8769c11721795cc1944888b30cbe97a234234c53ac5642f6658ad8ad98a9d9866fa721161da10e1ccdb1c2b98c88be9b675833cba8973b410e5086a9167e87693a0bf91628ec88bfafa348cb147322508be991142b79be1da10e5e8c511a75986aba6a0659570a1594db3045e8988a1142ba9521fc4e8ca1392849518b214bd0bd2fa17ab293b0bd0bd58ca12941865e99675832cc31826f82a41a452aea6f99a0a13ac6389a95d1832de14a214eb2849f8bdace6593b0cb0cb142619be63c332684d4aba5b4152334c3065986624df5d5571770db0a132d850ca0c3334950d2b0a0c1694ab9395f41425eaea52ac67685e8cd0b29d62ca58cc725414244da516524c595632940619424a84a97a294eb0a531c6fb0a18e2ba6f82c4df55d353853d))
(br 158
(k 7 14 0x3f4db0fd2545a9821420b6ac62cceb36cbd19e2bcd6965061aca4a96a3f45684a8b59b131e5ab0a0950956045096a12a7eb4a0c79025a985051d672bc950619fa31e594ab96a5082bd451852d4ad5bc2b4614d292a5955d0612f4e10b586d3840c7a8a469c27e88537c28c2045b8cf1862f53101e45845e966d28a1254b29c237ccd)
(br 162
(k 9 15 0xcc8ca1e628cb186196661ac69d82bd7f51c2cd6b37c5ad5d0a32d42bcc7ade568214ce9422deb395d254e103ac5192a5742d4ad384b70b985bd7d594f313b046abab281c56f30cef01cd732143044744f9769d84bc5d05d0e68e89f28412a8e95d59412e758c72de5b4b136c3bccf11f056850ad6468468ad1a48f98617d0692b4c30ba9d8b58349b6b285096d033a5791f276be8beaea2b46d30cb137c6141464a88d1be09b0db284df1332de37c851b41b46f86392a2e8368850f32e60c32bc4eca39be166b98924685d5759d0b7863c8512ac2a3a10a12a5791a1b651cdf6c410e30cdf0b5a7619d2e64695eae95a7098a11a02cd6f6748d3cc09d9862cd9d234569be33a4ec1472cc7b8df6745691aae837c2cc6f8469eea395e36c1eeb992632d6d0af0a3af663cb9ace31cb286196537c27e37cb18976945ed5d17617f58cdb4ecc511d02546f18f59c12a56ab233a3444aa8e578c75bc0de24caf2da4285649d85659d51c498704bdb3ab595e2765ccf757451c244ac9650ceab2b58aca76619be708275a5059d3b1967baba5bc4b96e6a810a2de5898a12a2c616b1cd7318615d1a565314214b1284db06d19f47c5956b0c345c558509b66f811655817c3990a6dae616736ccb0af37cd516707590a0af234429be58828e458c796b1b4df10a5685ad851a51855bc950c78da36c6194737ca10cb0ad5cc2d64a8852855d384fd)
(k 9 17 0x578f715933e1666f96d1e61e64d8618f31c21e6cfaf62f646cbd1eece851c51cf35ec2dc694b39795ec2b44a8af384f70db16b61c2bc67d793061675ecb351cdf4ec5dcc49591b6336654654e12f209b48459b12a3aae2f6988798b33162b24ec5e4b38b351c27624cb35ace10598b58af3cd3b0e159cc51831733cd6d02f465b06276b99ee5ba7e1aa0956843144a95627c7316658c574935acc79c208533416761495050b0a574ad0a12ce5a9c216b3346cd67354614714c4aba366b38b995d3543bccd314f30214ae9c23bc9511f2ae5cc187182c196b1cc10e4298918e34a609e650850ac66287597a354db0db1d63846a96e0429b65e87799a2545a80d28e6b984e87330ceb36c2ae6199a0af30c23e619221a4608b137cc506189b37cd50d28d297a254be96a0952d42548516d16a255992baca828c4a90a5bc6f8cd0bd10ad28c48c496760430c4aaaeae98a1be0dacc95d15d2545e9aa70a8e0db0438b136c619be1471865ccb295d36c5e9d66282c630e619be2ec6798a27e34a7b8bb0c537cd50244574a136c5b98a2f4eb62430a5942f4614c56945a8cd56c694254eb51c0b33554730a6f8bc8a39aa19a6286a9be312b2aae161254569a52ca1aa25585051b122c2758e099f2ce5855718737cc5574e103ac852f4302614e12542dc5d8ad9573cc6199a17318675866aae17130cdf0732ecc53bd3b4743846f84a8df2842ac2cce13345942bab9ad658cb38d2850aba2c6b2b0618a2558f36c1a55ccdb0e13ac668d54bc0853ad831652e66d84b96b584b7012e5eb063040eb314735ccdb012e3aca136cc516a61832a5092a1d630c5198a5d4ef0b10142369161165c4792c41ad2848b1a4284db314df0254a169414259c95167142aeb2a7081b6b98e61be1c25798624cd551cfd))))))))))))
(up (br 135
(br 117
(br 115
(k 9 14 0xd1b36176bb8408c3061b56654876cc654438cab66b98ca9ab176d998a34c2e66292aa28688ed08d13a6084a97aac82d4c11351a6618bd19768c30c598cb5dc2d42d4c30598b513a6490218634c950c32f5b34f43046985985b4bd26c2f460a6a4e84e4791392ec4e4850bb3045f49a93a534b298a6daae32c5b8f1324608b51c21a22725e8c120c36ca69455cc66c5a85097a09d36d8f34c1391763049309314526cd336c2ee498d35d4c50a69392342dc931c213924ca098ac1ab62da5ec29cb2b6616e0b71762e460b46b68e10c0a5e2aed998a498b68ca98166cd18d998f1396255b31627abd8adaba6986285858f5d45d4950db18b63dc90931b6cf836cbd6457316904996e38418724cbb3143158156c624314314db5b4315811c2aeb069f8538b90b314e284c1059982648564a71692e41b65a4b93242e4b702156d5143c5353049d0c913a30495014e68a6a16d1269a9922dc274b69a6ba85dcc90ba99255d6d18734d3d25e5a8c386995d2d4ab85b49d5a45d4c11594e4bd01e4c9ada5cc5b57f2f2a28a696d5a461cc1aba060ada5cd8f0f162c62d871ab5dc284102498408f2b689d51412eb68db17aa08bfa72ba85fcbc96d5152f31553)
(br 151
(k 8 14 0x66961064d995656f1a316d4fc78860ce118227e668db6055b2a60bd4fc076b4ac0a7e564a99822f6634a696d11117a565a506955925c9f86da9ac086055929a6199a1965ec5345e4c9314f158c312508c49832c231e30663ccd302b19654fc3242dc5b4c517ab19655046955916d54d750b1827ec0952274db31436cd102a56332c2a4c532660d5b1834fc6cd4d06598ab19535b463cb92b264815b60d6d2ee30c69467c4b9935b563274062ada64ab62daa6860456d6d0c55356336c58cc32a416e62d63186ac8c58c5b125b5532f415b58d590c78bd58cc1a7e0c958d4d0b1a9a61953335690628508cb18a1c26db1e0e16acc358c0c51ace154d45)
(br 109
(k 9 17 0x6cc34a32acc981564aeae60b4acaac813e6247bac2b98b9aca9f8b98bc9a505ea82628b2973285391390624d32a46097a2824e8b299ab484f9735155b1390778c54dcb68aca7214613621cd3335651652da5159355d8f14502cd4d14266aca0bd14d2cc9e8b7182b293f059acaae850a8a27a19aa694530da70508c52a431a5085eaea4ea820972f4574a094d2a58958c6cc4e465d750a32ba24cb496513e2baa6a7e2baa2ae613a0792e44e952324274bd18205763c5158718728a312c08aea6e272c7b465183694d2ba4442d2c09792f45046055d2845756534c1cf33e62937142518314cf8ae4989f5cd5b0126608b697247b261821691822f46928c5c8930c926c8f14210c9f68c066b2e2b91e2841425489713a499860bf0a3126778508bf2a49ab3ab981ee47a6a598618bf13619a19a6191e11e5982b97a698668a289ab021b35f4c36f4356bea72594c51a30f710e698518f75cd8b55d9b15b16357462416654986186628c3aca2ca2bac0ab6a6816e2c65b4a92f56950467d390c4ac65b4c085e95d5a4b28c082f58712a315692baa684f96518f67c0bd24ca911127462b12ada7e16d4fc4fd6916d5749a82f2ada7e565395cd830c11395d4cc864aba514b181353057519ac5850850b6624d452ba58d8718b30e304b98608509734e45cd696ac654ba98756c5d4bd1392b2498d5ac69b8614bc86655b126b996d51465453462ca92f46f424cad93ab69451820d656cc196d334654669832ca5b4c55a45b49b8cd0a1515750b284d8c5284c199a24c564c99692f53963c2f2c99351691451e56d0c51792da548b69825d43255d24c126b68c59395a41de6696d05fadaa2b2219a322a29355d5ab55d53)
(br 169
(k 9 15 0xb4824d752d269858cba99a1a6ae866ad25b8d11571571652aeb6b322fc69b2235660d6d2b2b486996d2c6ae84f56d1a6ba82e64eaba322ab84449d0952d41f4c109d1825eaea9a8c39772ba2bab6863c5eaea2eac3a6a1824d55727c306564ae8b6ac65bc9d16d0bd304aeaea18a2eab696a2ea2ba58cbaa6e5b418363cbbad261cb1a9a6696e2822ee32a5dc874d426aba9460952cd830b52da2daae8a91e29e860ab249992066a2228ab98bd5b4192b98bd4d4345890b69e2499da1421da5745e85f85097aaca7217ec6858d832a46b460d5d2da644b50c894a2e45b824d912d462a8a15211e2844459916f306b197e26e1e4a70a12da5e4b79a614e14229cd328c2de61cccae64e4ae8ae999272b283e97a5b86657330e574332c7a7255c9f334e10a712627224c58d5d2eabf96f1591591423326345299a9c8bba8a574ba96f5cc5d45dc668b55742eabb95919d5b56f2d28881debaafe5dcb185d5352721774e4cd5bc60cb7ad25e8b683bc699b35d4384ba89c97a34c634b0888b7266b162ea3857f29cd589aade192384931771de5bcbf8d31c15b434d8b4f4382668648294a7334ef0c914d14d274ef2a429c49ada0599e22f5754d4126285453859155cc3)
(k 9 14 0xac91a2a429a4fc9d0a917aa09655a4c9272163324b513f30433aad8b996518b2daaea7e5649c8ae8cb96d5a54d053a9a27a5356558ccd1a532e5fc2c64a96518161c574574b2b022f266ab69f8b2ab21635743358153456d413844e43dcc195d14558cbf0e132c608ad8b99462b61469e94d60c4dcb3062a9a2ba306a69664dc3854558ccd15d2c6199334ad8b1965054b06ceaba9e860d6950413ab1860c9d57465cce8d4b0e5a4cd534c95dc17ac5865935564334ae8788bd12a0de634a91652cc62a9ab18b1a825cc19233288ade17a708cb244d14e42ba9b93a2ea604c117308898178c65ade66ab2504152574af534604324f1060ccb9423154d3343356f0cd0a94f46954d5743c54158c19a2fc3357358d4516f0ef18a5d8274ef0669dea28688519929a8a29c2c8862cbda725143349c94d3bc24ce10768bd4e4aea6aac82ec8d1992f62a4ae8aea6a6487895d09d3345e8e9982778b79969e8078ba6649269a8324ef18a5d85da8a0649822d465a6a5b56f5d5575dcc3)))))
(br 112
(br 162
(br 80
(k 9 15 0x31a2ee54c36cb3b1e38ac688d2a4ce82e45ccbf16730ca9046ccf15730ca928c1b62ce6acc32a43c854946cc9da09cb8a36826cdb16e2ae6446557330c5ccc71671b6659527e85cc54cdb0b3ae632c5dd575ad991dd20454c1a6ca9b6196372ab9735ac5ac76aee5482a5c119d059774c6b323ba40b1e6686d8698dd9b61b62c41da675c127d9f5ac33e66aee19e39c6d9736b43b41b5ad34cdb1ad63473864d951869786b4c6b1e18676aee0a56347ead6b3839c618c79b67e87eaee63430c645773b55760419abb836ca99773357f01e481334d2ae62ee19f5dd5b0d35ad811910bbb222ae322d5afe2c6605a570460458cc097770595181674a916b0c8afeb186b59159cb9b1a3823a270419aab9ab644a90a96057953410aa684e4812b476830d732de15630c67aee19d6e4d2991028ccf1c14ccada3634d811b4654813340ca89242857b02244ad08533a468951813b4326644d2aee1861866e4c8ace5fd8112f0b136ca98694d330d732de31e322b9ac666b5a022922568bb8c797f3023e2b9b5a17754c694528c75cc5cd637345cc698bb94618f5cd531772ce5ccc3674cd177302157334c30c35cc519daccab2139152ce852857b02a6837c4505298f1b5ad31ab3836ab654d3901c86f04536c40892428724c8b2a0bac68e08d998f2a658d91302a69525686b4812d65a858cbcb1e2c630d772de5ac28c698c79b63565bcc30b7b1ec8ace2e617e6e437d9163d533f40679465f92f0a359c6041ccbf19e6d95217e146679be3022c65498676b0a3262dc5ccc31a50a35cc58cc35645646845bc2b466aaeac99ecd834c57ab2738bc8b9b021672e6cdab26d8564d0aae2b26657354c067986ccb16332c68705e11996959d19d30a658e698531a67419aac99f695730e08c3715815ad5d)
(br 98
(k 7 13 0xbc9265b431e5f4574c359ce72d422c2d6126be9865a8db55c6585f5570b72ae63cb528c5f42fa5184a8932ba6196ac083c8b508129a0f2ae9962f25f42d4beaba2d65dd8124cc70b50f211a574294469026586586598636d5733456c16d30d772fc1395f4c31b35f45f56d4e45e593302bb828c19e369569cb1eb385b4855ac59c30c5f5675dd5d16b19e2ac2c4bb9866682f2b1ada2ce5ad814bcaf)
(br 71
(k 6 8 0x618d365d672b6061ad65796f67418673b5616b24c18e49b2634c2d6499860d359ce760409524cd3146cd8b1191126a99b6b78a71262d429caf30c34c186b396a738644c35dd57)
(br 53
(k 7 14 0xc70c764c698bb98606d2fc6acc359c18ec99630b38d319318b3356363ccf05b8ab3345f936998c98569aa499630b719e69ad6181181386bfad658cc30c32c69795e1775642d42bc2a6458bb95e6195ab39ce15d2fc17d67473b320a9952ceb22b684bd950a35dc30d9b0ed54c674b185f8c35e559067846952334a363c69c59c73b1e54c19ac7ab26985685f893214db73c25e548b519a15e6442bd591ce688618bb92607b28c498db214bf69573)
(k 9 15 0x1461aa4986cc2daa9ac6428c355c55cd10a90c71524988517d604b914129a152be828cdb2ee30cfd0bb9fa468489aa1622d6548a50d11524699a658ae89c9811815b45ccc0aba498772d42d41724a8b534ce706d89f2fc24ca5036d572fc499520cf18e25485126518499860872a44989f10e6d8cd8b7aa661aae1dc37c146678bf36c33c499a64295a0c31a2589ce1a234c344c30a30891391526798610a10e549265695e2c663c4f9be2bc51837c8517728c8108d0816449112f16336cb598f2ee5495a1462d62c69791a66863c589226a86d86ab1e266b5867aee19e9794a658698578d32fc61824ccf1be19e698e70439266195a5a82ae618cd2a45786d84883c93e204cd12f0a32a48d1aa6582ae54996588cf8c31ee4bcb50498769522ba0be4996ab984d89313e126618db55c2a446826cb718627ccd1aa658af2fc655e10cd6e5c13aa08520466b6217d1b440a7224432236c6d16ac08c08812fa755990c319a2c655c55d536442bc65ace2ae32c32cc328c644a088d14630d2f0c31464984994136ca915916a2e6beaba56af22384bcfd05395d244d50fd2c44bc3b4db11a54830d5709b102578dc96b25e32a2342a56b69463d9132ccd1730d31864d8cd2ba25e5c96a15d302498498be9b6b982d49330c578574d339c27c578a31621be4bc4cc9f15e5286389115d2bcd502949f12f234204ab6e458cbbb2215e6199a65829466996214578668ed6442bcb50af5f4739a2b382dcd30b936c1a6a989f0c336d570b7156112254334a730c30d2f2bc172698b518626ce762c59)))))
(br 156
(k 9 16 0x17357d61306306b286b4af96a39c6d9830b56e46b435a6daca33a366d6abe1b96f45e5ad33ac19421b6d2ab61796ec2fa16273b66b3aae1532ae618b38d99835cc5e4d6ab635ab28b98cb574abb322e6376ad8afb3e196c1865ace8d85f82cad695663b0e06b4c70ab32d332e606132d8356cab95e2ba7baee1871a61b69f832ca918a3358357c35669ace16e2fc4782bccd3141a6af862b1e6d86589f9b62bd830cd95f33428d8319f36d79065aee15e32ce719e28c372439a636d6756c6755d01865f4e759c7bb6613e6d870430d9959c7bb3637634d5f0c35dd575b42e61a630ca10c32f55f0519b6ae8392509675cc33c36cd30699b663c34c664cf59ca105bb32c1aca165133574d31165eaa618659c59cd315331e5f434ccd33c34cf71ab00decd8a12f4f728c34ccf1866daae0c355caf62c2bc658a99622e4574b7863d6d15e10a2bd957842acf70bd1ad59c479a60bb8cb594cd15e2b4e6b322fe5dcb98b9b3e1625dd6f332ce91a09a9166646d37c22ca30c32bc22cd32b44a867b3a1772e6cc8c79815ccc08e7b06fa8b9b3211b2ac518c35dd9d19d18f5dcbd836d931a628c61b02d68ce862cdf66437ac198114634d371ad1dd664ceb1eb2830c9515e2e6cc97b654cd1851776f47b86b4c70f76746d0c78a36045bd9d10e3dc2c44d9a66697a5085e85e8569be08b604b299d31ca106191a578468569a64282fd6d1963b44a8a11e446c5e8cb3323062ac326a9983664ab1460b2618ce2ee64c2b6c0b5a33acc96546ca105ec8d19d2545908d214d30cf0d699d5dc2ad83284af05b8bd9625dc7709b5fc5fcc309f186468674a1193594abaa63c99adc85288d8df1163dc65ca30e72ee2ce6795e36afa19d08f2bc7b97a1ee50828cbd2441a65e90a0c315f1ce6997a4689569559)
(br 126
(k 8 11 0xb2b1e15d34d6b0b39ce2ce618d3284618f7316302549b65dd3516f1575857317e60c5ccdb5746443355d5943329a9616540df60d652bab18b38bf1ceb6aa60db584bc857cb70b39a6738ae9b6c586d95f16e306aeaca0c7abe55c645655e41a6af95759c17a55cdb62c32ce75b53f0699531461da6197a32cb2857b4a1844d98654af262c61ada152c48bb98f5f4bd060dab5e430d6732c2f4b78cc9beb2ac609115f2a5790d359cc58285a51a532c31c698cb64d634fd41)
(br 174
(k 8 12 0x5f96f0e75dc5dcc59596742ce548f70d334aac854aee18a2e6ccab262ca1050ab2698c954c5dc306bbaa65aa6a16a5ac618c0866b366d85e4b999a61d5333e30eb18234d517a0c59a6665531a55aca10ccb16156bc8b98f717f66457b3a2d666d8133559051ae615e15630cce8af335595dd371632ce3025fd593125099f30260c285597d415e6286291a16eb9ab2302c28c0983684c4942e685796305097aacb4a2e60cf186b382acaf2c65f8f75dc1832fc58cdb12a50856afac09520d2ab24685cda558cc08cf2d628cbfb026845cc6986956b2bcbbab21b6564d2ac6508bd997306146b9860d772bc26cd30ab61cb199266a9a2d60f72ce67d6b6042e6c08c09892a4db1a30db5cd5f05a86d942c0b060cb60c594c195f36c5956b58c3dc222b58b734c1925486490a2f42a45185eb12509b60b560ce762d3f)
(k 9 16 0x6982b56514626e366b3986ab859d7d054a7eb6ac216d16d34d3f2fa0bd4fc56acaad82be1b6d296331eb09794fc284d28548a158c46cab8a930e0db28459c509116b46bc950b3a22284a958d91534196af965153152999575b4165186698619772bc25430c30d2f1b6d686d8329860c36b4a12f56356458c2ac47b5e1e91a64ab3a12a6285645295e57cc326656cb98b99468d86784d9b630cd30d7afe32ab9ac60c31b6bf9592be2feb58565d53e2b986b4cf2d6236236bb9564bc6dab6d294215730cbb9ad1632ee2be3a6b1b5a2be5dca91ab0a31b634dd32f4a11ad2d655d9d17715e2f42a4c315f6b5790a515f1772362f56b0c355d7917711b5ac136618db58cb286d8cf55c31eb18a557ca105b8c358cb586daae2c65291ee0b22a684f8b5ada25e19634cb2ad61731e4d28b19426dab60db58c1b6b29a6af858cdb2e64bcaf857cd30a531e2e64f8e0abe508b58db5e5910b70a31b64f8b9a5e2ada553432c6d99b31e1a65acb7054ad666cab0548db5cc558b994697869abeb0a7ec08c58c5aae37233a58d731635fc595830c35bc186b1aeeac8322508594c3704c58639776755960455d790db16e16eb1a7e25e2aeb586d9735956d664cd)))))
(br 162
(br 115
(k 9 18 0xd50b73445b4b30bb8c797d59c27240962998d097509998b59d8f049aced99662ce9798a08106359c9782056703c89559d7725e4998a33cbb0b31592ce4a82548563c27258959344d30cb1a61992e20b10df205b32daa98c595332e4a8d99532eeadaea1792ea5c42b5692da574d315d1bea98970691532045355d274db0b30b564d2f3149b1672e61767681b5671da5989d0d10be85995d24c1764084095e3cace1022ed2f3141263044e98a6dada1b62ae56cc56944cc2bc2c44aa6636cc50c51b6b9b2e07686fafad9ace2a618f2ac2adb919607970c25d8f2cd671534f56d2342ae5745755b3143155326c5cca989d2dc5e4c596d0c516636d7327e18a67cae8ad13a3a64aab62b212a6daae0b313a2b42b4956cc254af59c2742fa4e9622d44a9a26981ccb38b3b4e6989f15306f1beb396604aab65c437d535d4978398be98f2ac5f4b4966b398a31e4f459d770c7ace5dcad962659fa5c804e9a6cb9775ccbfab217d1a2568b916a2542b430468ada056b72cc89cb5676837c69afa5a91a15e1b35a4be8ceb366ccf113a2d49c97d302d59731bc1752d4579022fa2bc6d18b040b66beb323024ab720af12acb823cf127237db30812b4a68db2c41024389517d1ab266438952bc2bc5a9221332bcba8ae96a3c8ae93a366254bb5dcc50bb32e17d32a2e5331975cc1a13c4be91634c5f49d0c51964bb561625db4e058b2ea086d88b0ad102999ab12abe82c4811b65d8c09ab17673d716cccd85d85796615e4a8c1139275773f5670fd2e60db17d56539059d7d3f4cb07895a345910c517d34cb566c24c5d8372b3afa36c790d12e2332dc98d17126c871910ad5f44e8b51672e2628d12c42ec344d356433c5daee0e63145a92ad9aae15a16765411625dab62cbf98a1393bcc1059cbf9164e4ae8bf92e628c13f419eb397f37c0c515a345674e4ae9a61ad0f15b44ab6634cb554cc3)
(br 118
(k 9 14 0x36c26c6784f8cf3155b0c30a917d314cf59c186b382a467861b22b3aee5645dd5b0fd1de2e2628b38db2a433259cc33356b0669562c604d95251b2e6785496e1632a426cb18ad99a7e84d8a317954cb3963314db0c88c899aa98c9953564bb96f3bd8f28454c0792dccd0a54bcc707eace1de668b318a6d8b68409713145299e1462ec2c609f54c29d633f45dcef3342c66698a152679863160a32a466858ca930d970a93025c425cc33145aca99de2c656ca98bc8d5aa656cb199a7e9b6508789a515216728d972da1525e4b3863851986628bc86cc79314b69726d82ceb898a3bc2ec4e8c10c53c4c3354935cc18a3bc0c55ddd52f265427d536646644485d93ebb862ae21533f591284cd30c54cdf0c305984699a19a40b321672fc788b391a548b3ae2b68598509862e2ba98a6782c6669862da438bb8ef28c59c30cc52fc5dcb30851912a46299e6884d96b0fd0b362c2e2599363159b1aa1fa0fd19acc9712842ea1e5cd315531ab0a165c272609261725d98613630c66430d9119b60426cc8ae25097d0c30c5316cd9530c319a2ed911e4a936d57)
(br 109
(k 9 17 0xc115b3143442a63c98a3222f27796934a1ad2b4fd16d0b10f27e9661626983c9691626299a06aace4997218a65c77986b9834d670668c35acfd16b3143353f0d31465ad5b0d505b1532cc4bd6308734c14a7e8b132e3f87eb4a2a67786395266827ccd3141ac17f314fd24c59cbb15d2c63bd9730c334b95cc28c4d8ab37c2cc871ab0ab56cfd0fd69412e7e89f15b26d970a99be548a99de6682744535a294264529fa3546b4528699aa669822e60931a6438a356c3343357504399ab4aa62ea664b88cd58c1267e8c11be5298a0cb95b1ee669a62dc1dcc52e58f28416e0c31cc26c7eb26b58c565c26d8f0cfae69f869cb716b34eb6859b1e2f25ac3358f3f42e6cb98f3156316318f65c334284b13f41becb82c6509bec798aad85482e2589fa31eb18a933458c3998a1fa2c66294a04f89710cfd30d6732c68cb58b9b7e14a3226687e8df12e28c6982557d304548ba98a4d98b04d99a2f2b1ad6588334d33540ad644cf2da3163564d9de0a51426286659130e272645ab334fd54c3565ac1916fd532846b0a9172cb85c9762d62a67e99724cc303c99a3042746a84399a69843952087284c51972da14206937cc118a6993619312e4d8ba8cb3163164f84e49b13e4398a03c966438b10d5aa64d84d9a6669fa04988734c4e449b567e84e8218d32ea304df65cc366d57)
(k 9 15 0x5b41963143142ed770c55acaf344f11a6179334334335750cd644bb0bf99a0bfb3a6695e09f3355713332d6b0cb1a5322abade0bb0654a1316ac9792eab599a3442d6cf9ad315730a72de19a5ccbf96f0a12dec88b7866942d5aae24d533bc294b18af0a916614a618af15726c2bc3dcb314a46816658d712944085793666ada14226c2ce6598633e6ccb314630c162619735ad670a329a196b9a5e5784985297d2a65cc5f48d28cc1097996196b58d98d9aeeb98b89ad146146b68b3996c7ac60a5334b88d9afaba98a0cd58c15730d670b363c5d4c794616755d5331422c54d7519158c644c306194658ccb5b4df0186b3aae628ab8b184daaec78a9334d333c186ab86795e19a65855cc319619e25e58cb996b30c2c4cb2bcc513304ccaeaee5accb2dc1965bac615e62c1f4498a10af22c2bcbb2dd733dc5cc2849519a6985b469aa6336284c30334cf2cc508ab63cdf13d2b2644b79932e663c27c27ccb04995e558ae8aeab261865c9f0af2ae664c315734ccd5ac31e698ab0a71265bc2ae5bd591ab334a130d533bcd5))))
(br 172
(br 102
(k 9 16 0x2f26596e2f62dcab1a50b4a9ab996b1572e6b69b618f58cbf96d26c042a6e4f4a108723c284ab03b9624d9b62dcd30591621462ae59cdb30616f60cc317509b5a46655754d6d0cf19730255c9e98660c574c0a9a181644c597958d5f088abe0b921c1cc9c8c7aca2a64d95619758c2856918155c9c9752e2589b62ca146348518891365882b49b16915d1a5632cc594ab91a678cb98610e36cd134cdf060963604ba82ac27a50858c9e89d284bd30c6453926d7b00f2ccaae2f49b03caae9cada09b2f6ab8a11994e48d1390c11225bc58c7909b8f2baa222de5d4b19a52f419158c30c79254644bd604b73b45349b96b2a62a64d8a301aa509a62f5531464382ed832a628d7705dad62eea993e15d272b9abe2ea17536e65d375acbf860c5da6e5d465d392f6bb84f9532be09e8a529a57976bbaae2d2c095d2ea5dc5bd834dc5745a5372eab986057755c37231d810bab06b9a6654c674604c5aee644bf85dc875cd392842bcba8d311a2d234a608c18bd982468ce93a13669832aea478234c11695d47d2f22d230433a4ea722be10e4d95334c5fc51aea5097a2ee60c4f56f266659861650bd604d305e9a6af98f2fe058b664d869b1630d570c7aaec98af93760c4dcc5979051a6e5085d8a329a588508b14e57318f0fe60d5336cef)
(k 9 14 0x3446a8af8e62ec1b65d97a17a34ce71571ce6f857c9a94255c26c674cb3245686644d4d32a64d4d327424c22ca131cd504e97607a12a488a30a11b4d32f45cc674a1196649de0698bb08f1764a9922b49d0d32f4e757433cbf96f15325c19eab9be4cc0a5444ef09317319e508d2a227682ecef2f5370a30769426f86f8d34f42be5dd571834f4999de0bb0892f6768ad55c999cec086f85d8df4dc37d3d023cb12ec6f9b606d1772553d13d2f4e75a4c1060926056942699de34426a6883045d4a33442e65082448f10e28d8b34cef2f42745d85d8793b409b24ced306609b615f07526a274528b291a5084e8bda6a66557304df09d0439a622c65c5d93a5e89a8bb13a769351a41449d09d284274650653b44d44d4b31f43bc3b5351b42845684e9a230a5991a08d17334c870b11942ecdb2f4c139d39054c254bd34ce70a989b2222aeb49be3b45a44d8bb0cbabe59c534ad9535a4ab9a626aba9ce4e8c08508db0de93d36d813b426ac09a52fa0c34f4ba89d284469be26a14218654ced5d43b53339c4dc354b88954f56930426c18636cc10c332c509be2f44d4678304db186ab8bd3b411a0fe26d7537c1fc468beace284598b7304e70bd2e60db274df15f2ae2846cd671661732f49d39cd34e4b90c915717715630cd53bc658c59a218f29a739a619216b274d106393a32e3a649aee6a85dcd560c0c92746a4d55dce757435430d750bb9865ec56d830bd5d4e730260818634c5997a738359970d30d610a1b4b10bd2cc569ce33cd14e40b712616b5a4ab25e4e8559826a8d13dcaf))
(br 102
(br 177
(k 8 17 0x1652cc192af98608734c5945955d57c162ca8a52a4db4f40a12cd7f0a560469cb683f9975fcc795b18f61cdb05898ac1859465b061963065fca10a56055f30d4d0b4a9a0c799e5bcd318327aaf96d59434c6d86d8b8966152664dab1e204cf0cf30d570b69b62de2deb69863326286dabe88aa61532ae6198f1570a52e26e46e599322508e095f5a4142cc95d3256515331eab861850aca65a7a1ad57c34eedaca4bcc198f1655ad3f36c2be6498f2d606b36d5316e699fa1792dc69831eb2aae1962d2196d28bd2dc2c4d312f38259d6d534644d284daae3225a4bd0355a51f4b385b96d2cccb4fc63c63c9b165574a136cf70d51920b357c2845b55726c2045296b314cf196788af856d2f1aa6d95716d54c5c42dc5d4b6b3230d110a16042eaaf97755c64430d812f53d04a8445910c3284a91112dd8d17a14614259857cbb895284136509520f28882849b2f4c30bd09b1a5314a14bd81534ed)
(k 9 15 0xf12ae679830528ed30d5f04faae17a618c8ae60f62ae4f97363c336b4b061571e56536c1da32209f59c30d9137c3726fafe88813eb497537c5eb1ea9a662be2de8896518d54c30c37d531532be6daae4e55f2f65a4b09651655bcae809b6cccf3c433cdf04fb1e54ced16919230cdb55cb3060d5d444b29530d98d363caf8769861a633c30ced54c1a6af856aa619726c56b1e6daae1a63b4bd62c59432467867ab6c798325e30c5d44458d57c6655359d3d05acf716e6a8c19de17a55caf9da2d65946444f8c5ae62ca6445ccc96b4694b48c91732ccc9a5e428bc897965324595912d25e864593051b3ab984fb06659b69f854834d5737c186529de2e61527797a032240aaee0888861aae22260d532a4df0c30c357ca99de1aa2a62a6c79b65ead232230ced0ab8da1577046790278a9a2ae1966a89e9530665b318b4f56d55c2bc5a56d5342955f33c55c33caf324306a6827d732a664855c5ec6485dad6176d99832bd4d0bd1bb55d390c195d2bcb286583595eab84097a9e9867786193702ccc355ca9a22cc9711990c30c3665572e20bb13657cc328454c619912f5752c20a12f63bd576053d03044e9862cc304cf55c1863297a9c857c77b1a2aebd8186ab83297a19e314779428db02a69da1aa16b15d17a5b9aa3bd4d3dd77))
(k 9 16 0x24cd1ad25dabe654b28d58c166cdb1912fc0b539c6db72366332dcafab3876aee1b32d466cc11ab3c46ccdf0cf1755dcbf076aee5184993914634c1e423cc12ec3049c93a0f21766f9526d8e1865cba9ce2ea789816cc3c56b59d350698e7574574df11117ab78a90a91be5bc37cb7b326082fd571ab24c39c59c931bd16a62aea78877859c62ad2645111261992ea13a3c5690fd6456739d3325ea9839cd9abe0b7b5670d5f60c3c5771bb366366bf97b2be19ebbaae2ea2ae7895d2dea98b78d5ad2574bd97715f1b3346cd97755c17ab78cdabaa98b4857ccb5bcbd8afaee2ee366cdaae2ae5bd532cdc105d4f11691a66ac60abe738c91722d42ccc10f13b42049d39c1b6608f115d1532a4df0c13546955c3667895e0c09825a4e72a6574bd62c39c304698d0b56634ae86e4e717abaabe1da1952ec3322f4e719ecbb66ab8738f10cf356ab96f54d674f4102738bd0af8df0df54d692745485a4bd0a99025a4e706d96957ccb3f40ad16a739850e734465aea78832d5f2eac683566d8ed1a31c35d40816cc76ace1672ec4b9b6d584e8d6aea1b65eb067383c996afa721de2c265ade2deb2a82062996444df1b611137c36c444649be548e70bb2f49d133181322ab8354931021962bca95a4f153428426c871622ba33cc90b51826a864c504a91aa14232cdf5a437cc10df574db1fa13f27a08d24c891425ecc11fa7685742a45a5ab2dea9a226042a45a4a698a658b485bd1154cc10cf02a5694f55f55c55cc09da0cb2ae6f8324cb1daa080409be629962f5412ba604ab9b67e8b38c509d2c45192f16d2ce1fa5e43157d2dad5a8219219ebe8dcace9e8628534cf01f4cf18aa69da508cb60431433d6d13d57c2a65f53d15f534a92e229ab584f4cf5dc68aae0d518ad98c90a13b4abae67898612614d2da628504c53546895d27a55cf12bd63))))))
(br 120
(br 162
(br 105
(k 9 15 0x5d4579815ac1265cd6b0d13d457ace1a23143f4569260af59c2b53d10e1de668bd8a92fd6b55c574a69426285899a1523a8b12841beb3b22568508ba96f3bd730a917b2deb98b12bc1122b44799a7a8688568cd64415a9e8bf2a42a4b155d47055c5d02859f2c4b38da0baae98a1673148d04d98a2c49516d16d64444aa608b704b117328e5e48d63c3dcb4ad618d1a428ea990a0b351c578a3b1e468b19472ae2d25cc2848b5acb15c41815aca115eae811a3488515ea392a6699e0d2234254468b33220c7ae25ac8d1911a4a115e668a38322b18b893624c43942c7851d710932ea126c8936ab8a38b1926314b58cd2bcb10a3b0219529a51c468cd64557062ace1262fcad5f4c345c26c26ccb0c521413256830d4d15a548b12bc3148d0629411625792a1622b42b4cb15e669e616611a3442346892a578c1024caf1224a95a30c1364a824c952b468aea0b398656809b63ca3932569660af2cc6092a0b32b4a14f42542aeb69692f62e25a4951574fc27a33c37916adb1e2ae61856c9b2ce2557d0ad0df31477a8e2ce51c6295e589ce0aba2e14267ae20e72c459cab0b15c46d0b49364a815ab39ea1b359ce70d597b59cad96f2bc5b42bd5d12aab83dd5b2ae32cb126c58c45c9721c29c589221ee3d4ad0b327a578738f51912bc9563c6f0cf0e726c7985f9572cea984a84aaa658c7ab1e16754cc30ef167254af24c335711561567b93d17159c19e7bb0a7a8b88c29de65867c61ae2ab8c29675cc27a5c4c71665785a4af0cf22e30c57aae33e2bd735743d4316c68b38934f5710f515ac28ababa2e667cb48b3af65792ab582b43d4ab99ac58d59571cc55c508f521c59c5c4a117155cc30b3191164334b1191254af17115e2e26b45c591334614c8a9a5b57351cd5)
(br 98
(br 179
(k 9 14 0xbc8798ba8bbabacdb4214d15d12a738d56843cc344ff1cecaad260418655cd11472762c461cff37c16679881204b31a25797530c999ce1feb1afa0d1654be9ad5cc25c284df0a11be4589308b9863fca30ff31c30c2546388b5cc28cab33c1164cc4b986738be95d12a3446f8b98b98a331c739560df19ebe870d2f17739c5c4ff5a45bd732c66195e2ea1da3346ad7d5c439c6786f9fe3342c66795e408d69a12faae86795265b2e1da2ec5584f99614627651ccd832d7515e28c971573025f9be2c6669863022bc28e4cc8b1715d451c204b4af65798615e558204c32ece73f41da0a52acd531c1874ecb137d4751caf1564cc2bc7309f9ab2cc8b0af24ce70df2ee3540b25797739c3fcc72ec15eab837d8f58ccf1470a6ad22bc6b5713029f824d7315e639333cc3fc2c46a95e10273863b3617158d731332ac33ca932c23c5a4be8b99a25781a2be95eab81025f95e17eba87399d30255cbd845afa589be17e998ab97358cc36cc23463c19655b66a68408739a2d08c79a1354196608a319ee18f31a25784b8cf6ac15e6f57b2ae15e186abb564cce71ad58d7d0578a31e62de61b861965bcab059a7e102579ce19614632c67b1eb1a821fe3cc4ecdf0c71e66a8b89cec384ec619be146658c71b9342abb36045986738c38619be58d3b1632a628c61aae0be9027385488114d5a4c314a354af2fd6d)
(k 9 18 0xa513e2c45f8f3056cff3ac798cb66c2bcc313f2ac1b44085d7844094715a5343cc518cf5b41cec096d5cc15e37d7d2f65bcc0986ad8b6aa62fa61cb68c08ff2fa6757f1770e761d73574356d0867b020eb5cd7116d53433c0cf5c4a6ae67f865a8eae99a0ff18630e5fae21732fd6d18f5f5631870df56c30ec097353430eb6867ae6b1962d6830e2bcff2ec678cb05b3cc6185acc313e14a2c6618a33fc7985186391658c58cc333d73051857986ab81be408a932c0da6794614737cc356c39c5b5ad1521e6c39735341864b82bc5f4cb2da28ccf5cd632c439c33c4f9461ce28c930bb95e08137d5b26615eb78beaae6182ec689fe15e738cf0af30d730ad19a1265289b13f31c998a317b12a3545495e79830d3b22e1a27f8b88619a2528b10459866a84999eb197ecf81da3fc2c5472a66f821ced1632ae5297d33ca9173162174294cd19e5f4951570cd302c58c597b32e768abafab8864ce730e2da37d8f18f58c39c608b1bb2b987387108137c37cd99972f6be86fb0e2c6b9ab6d68438c31ce15328c27c28d7b55c214439ce76842957334d15d42e25a42e64986195e688bc9962d26a86599eb1815e58d695fc2c668ae6604bca9a1960a95e5692e21965cd6f0e761c6396354d2f))
(br 126
(k 8 13 0x1be2ec1425298e27a1ad5d4509756446ac59ae6528bb95e2ea66d4708158cb599a2ce21c2bd3d17e276b18548815d45f42bcbaace55d7d08b2aecda8e0a12bcab854d575d4a5157276b19626f98612621c618a993e0815bc9f8bf13e5680c130d811b45b4810bb27608d304cb0cb2143225ccc30c354cb184f8b9a7e204b199650ae26685cc4499a6384d8a90b1a7655c5d4b195261855cbf146529be768116408408bf2445e49b17509f93359ca99162ec28e63d672ae4896265822cdf08b0a117b2fa19b2facfa8e458be9475d4df2c4c30eb13f31e59c87304e7)
(br 119
(k 8 15 0xb49532c4ab9ce65855ce72ec63846829ab99ee54cb133c1715d451cb595e589862ea2ea688c71965481eeab8bb33c5d4c329419eab867ae660817b4fc2053339ccb18e1162a6182a385f95e14755d7537cc31a25684f861d3314a5d8cb15d28c588d5815eaba8e5ac5c4a55cc55d750ab8d609b204a12fcc305ccc128c458f7060aae5d99e6687a8b595e54c4ec51caf2e6322ab9862a630cab94a2a62ae619361ee2bc55cc312e18754c2ac57ad6639260732fc5689f1732663dc9106f1264b89789f956638574a10aeaf22ba5095a2c48b0a3ae630caf32cd5)
(br 182
(br 77
(k 8 15 0x3cc4ecdf16f2ae6188b98e2b658cb787baae678678f531e18633d3b15e668619ce0c16b41be30d9119e58b0e63c638c115a30c2a6b79be33d3d0f532255c5799a3dc30c334ab99e1865a86195a15a73858d71355e52cc06f8da1f4b1182102528588a5335c102ea67902668369aad6814a619be33ca906b4cf9265acd55759d0c31fe32c574d50bf33c64cab93f39c32c679460ad08d15a1b4b17046a8ab8b119e354a9ae2c8867c7a9020c355ccd9875c4ae99a2760cf55d711a1574f71d51dabaaf20ed3344ec1be4baae24cc305795230455ccd2c6678e70499622c6b88b18cd6b42c59f1871716453d05acaf3ccf73558b)
(k 9 18 0x45c7fac66f98639c58ccf0c335404095e51857967146b185795d3dc22c489620b9ac62bd91294cf0eb61cb18bb4ec678679471fe7a87f8cf5cc5ccaf3344f47687f99a6083cc67867ac6668c88e71e431eb196933661d3d354b30ed0f7354334c316239c6f804f2ccb519a578b19466794e07f9821ce5d87a93b15e39cc337cad0ae99a1c11c1644810af28c2044f8af2ba668f75e40e70f32b458a7e458519fe1ce3fc22cc337c2c42c44c8a322ccf0d518633c19e589025783fc21d3f2b4578579aa3226693eb384f4b507913f21cad0559734fcb18af33433c5694608759c518b899a608ab96f0ff4fc5186144095a6f8cd2c42ba679ee59996116316b183fcbb0c12c66199a18f58c9f83fc79a7e4f87991e1da11667946598b485d9336ac64479a7e58c5c41da63d63644be8b8b1a14ace94610e4fc21cbe982d083d4c315613e4fccb17666ace28e2e6488659e60b99666794a0932ecd53dcd1047975057a8211ab4ace15a1863fc8d0853b45f827c619462c628cbf15e52b226889e8a30468b53fcb114a19b2945f8f50b532c56986182166618294852fced37c1165282cd755cc608b98b3996b18b18b18c1294bf0b32bccf2a43d43346083d45799a2c4609760a5344c71671c33265bc335732cccb0b10b11752accb37cff09f91a2942cc5bccb0cd67416652ae6689e61733ac2767597e2ec3acc117331c4ecdf0cd27e3045c57913f182b399676859c5f8b884fc8d59cb10b11f427cc132c2f26595a0ab59c5f9a27387f8f50a91daba85d4ab9662fca51753342e6598529a257855cbf2e632cc10a31572cc3ccd18798a370d472ba0b362c674a55ccf733c7f))
(k 9 16 0x34499859cd158c59caf30c1865a89788f344eb0d131c1967f85a8b12ac2343e8b515a618a5055cc3284ed37c163294a316f2ae2aeb19862de558344a3196304459755cc5799e04ecc32c42c4ff37c15b22cba96312f5e4cb050996609da0b198666c27d873b4558b13345345e42c4df1662ecad0b32d4e706357129a2763b4c7ac6c88b5aba15d3cc644b312f58d8704a99a5344f47babab49aa0bf1fe3ccb515d1632fa1da6186195a18610a76a9a13b5f42154d15e52b220c31d456ad26883fcb117127615ea38c89635f4ba98617e2c4304b397530d9b37ca907f92f14e7583b4eb2cc304b18f515e15e29d7330c2ba9d9733cc30c2ec4fcb509ea7e2ce3fc619162ccad0c3304e713d0814bc518b39827684b8f31913b4cd32c16330d3d026d7d1ce9e8be986608619463363044ecc30c32faa38578c145c304e72c4df16308f1dab98ed2c6598ab0b33cc3d4b198666895053ac69789d8b198655c2ecf51be0b33fc25cf318665ace1967b8979ce6885995d1693ccb18b49860af2cc5acbb07915e6581bc970792bcc359c3225e4af2d21732d257a9a1862bd634bc12e2ce579662ec95025c8f13e61851cf32bc29c51caf16325cae9966682ba51caf3cc5acbb3dcd52357b))))))
(br 157
(br 159
(k 8 15 0x1572be0b357dad0b31fa09d05f9e6366b998ace9a50674cb156649faad83155b3346755f5a4674314ed0589967e86f8d50ed35a62af22e62cd5f1950d9b2a62849abe19d32a649fab487e8ed0569dad6ac6a08c18c90ad96960c60cb337c1696446d3543cc3ac7991e3ad831ce3b46a89315b3cd790c91aa60cb30c3b065a4c52fc0b33ac9f0ab3b411a5589f6b45e4598ef3543bc5d9620bf5a4f333455cf70569be2fc17eb197628260cb49960bb1691ab55ce71572fc39d476ccb196632261cb49e6b3ada064b465d8335a30de658b305a56b1922ccd526c17e3dc9b0d5334ab0558b693e669671367f82ccbf1835cc60cb9ace7385ad891ee169314b6ace0c527c6a89b0b3234cd3cd5d)
(br 156
(k 8 12 0x18d67cc337c12a5884d97e1da2fa6798a16d3b45a8cc98a65ac62be0c558c7b8c3aceb69a219a1d6ce95f34a18f58c1466fb0e64c63c669d6b68758df1862da678b39a2c481bec3b3a69461d955a55b067abe61c33c61ad217e75867ac6a985d8bf0d116d16d5f56706916d56cbf19514a669860b34d40c8b565b4df4d4c32c420463c6685d8b3186c8ada0d164430d675f4ed0c6ad21a9304b186295ebe8579671622fc7bada2da31eb495f334cf55c2c6628df59cb985dabe13a1a4bf30c1be618f72ac0ba4d4c50b49862ccb9ace7382ce61b7a18a67afa30e59c7b9e633457c234cd05ed8337c2ec6fb0e58d673fd5d)
(k 9 17 0x59ce70bb9d66686746096d3ac5196719a6485cc6689b33c3bc5a4af0ef5cc4d9aa7b8c18f70c357c2da62cbe845b02d58d599b2fac18b359cdf0628599927385ac9b0bf3cc689ee1aa66b0e1361da16615b4bc27aa0966578579960979d6478af2ecc916716930e5c457c28d875b430d6732430e6498f56c2e256cc32940de518af98611628c5998759ced37cfd19eb185f8cf0ef0eb27cc305f93730c6595e0d519e20d6905f9964989a94619e28c66aba1da1ab57c5f97d5743bc324af90266893274324c11c32bc5f5635a426a5f94619d5c45a57d2c4c367c06a8c92759d0ef15f30c6799a192186334b13f5692fa31a1e4294c695e15e668635e52f2675990fd19eb1ae21920ad1a26f8bc8ed32ca305794619b37dab2c6618599aa15e186b199e061976af82ecc33bc3bcaf16333ccd03498635635633cc36742ee63d990a91ded5af21ab2742a67687f664b30b361c578548cf58cbf5b5910c909535433c5dcef1aa6686f8cb19e39c0c94d49d1ab2d4ca8675a9664b19860b31ce3326196316a648cb19e7aafa18228c30d5f061b421860af684c90cdb3a6ab52bd8d098b5a415e6a8cf5ac39d8757419e5184e8c115e618ae9a1352644b318b1ce19b62cc30c8b162d4cf0c39666ab321862c426c9d1ea478ad0eb2cc6599217b3226499a1872cc61d7b3226a857854ac6304cf7056d17d0b51be26a6798604d4df5f4c32c46686f8cf0a930ced06796673b029e84986786f8c896933d5328c18a6a8cf1ce5d858ccf05d92233c5f44d4bb17e33caf39cb317b0a9604bc9712ba1be5fc664bdb36b6833cdfadac8862c645ab336b6ad261ace0af2ecb189b05c5352ec244ef15e4985d8a50578778c89374d4bb64c830b508d2da5294658ccf3dd57)))
(br 122
(br 171
(k 9 14 0xa698e1661a60951666997554c26a598d132c8722e1463acba854ceb3349f3241669a82ccd321c32cb88d351c56cb88b995e37c63857d732ec26c5c5352cc9f3541469e96d16d16d1469e93566418e51820d352c41463229aaee1deb997608128c9b18b07f5dc2c535136599ee0a14d44d4a30c89674d5731c3068afa355350b3a6ab99665786a8c8aa61662ecb885992aafac609e9aa2ce1993253d2345096627a5f49505d0b32a664947334d333c16d4e48129a3025a4cc9715ac5c54714d28e334275352c419266946ca99b29a5f4bb8b68a6a6a13a3496222e32aa99770a916d4d4b16744d4589475c432a5dd390c9534204ccad6192b8947335910cd96d1a62d654a9a4e4336c682bd4d1a6c88cdada5c4c0a6ab38a3aea069b4a35415ece9629a8668cf2040d56bd7732a192be83adb366d99058d5f2a66f8c91a654866c355ab4d4548d22d21356759b19d5f45ad6756d3d30c2bc67d3f18715e0f25989d4d44083165997d34c2a6e798d5b430c21cb31769a85c4b6966204b159c0b15a59d169634be92a095162ca96d5d404a88f34ca70a730c4f8ba8bb861b667789f2bcc902156d09b2eebe840aea648b693527450966187102598952a65a80c961d350cf254b308130cb14f4e7)
(k 9 15 0x6993d24d5f0af0af10e698eb51c58d2f2bc5d8569de31c4bc9b0ad0639265dabe28e69824d5f28e599aa0b59365a42ec59abe6a96213e0ce966af859ada588a699a1bd534ba866ad2196b68af966689fe2ce4f42f6adaea27ab88c2869a7a27abaabe0d359c598d289eaeaaf82f265ab6302af962b680b357d67674192af9621a61a612a64abe9e86cd67162b6ad20da2ce2f66498107f2c5851673454d39c09331d2f1a645c15f2c4b39961ce2e234c31c931712da65abe12634d5b12f58cc94fc0833253d2a6059b0629441a8214aaf9be34cc33f457c17530cdf1aa344668d351c35458ad20c35d5530d31a2046af61fec698130c156bd98127ccd0d1075af634ca3081334c915f0cb5ec698f70a38da6687bad26a8409171763346484d9aa58a9a13e1be618648b78b31622d4c332c2de618ef3342eaa98c334c30eb682dae25a4d54f51b067430c6ab1a056b1669862cd36756754cbe8a98c3334b1ad251c5ac166b78738d518f1ce588c95a462cc6969334674bc977055986b398f16739d9154c1a65f42dec89861cec0ace3dc59ccd34aa3ada18e26a3225ccb499631c5fcc32c430c5fcd128c67c644b4962648a385fcc39de31c146779867f85b4c32043fcab1622d66a83bc81324cd535330cf96d176b38d109f8bb57ca996a2a62da2d55b0b6a7ab181666995b63c58d5f334cf028d6333c568468af95a58ccb0952ce68846867abe669fe11a3344f43065195a2ce688bb8ff2be66ab617521c1a2ad946a08146bc856aea408930679265a8d114a4d55330d39))
(br 117
(br 115
(k 8 14 0x1572ea9a85087d1327e8574b323428e9f843aba13d2cd572740fa264469762bc57442855c8515eaeafe575752d22ba9f8fa9e9662da0fd2cc852fc1f455c579360822da136bc9025f93a6482ccc925414e2ea2662ae9a97e4e8d61824a834d752b6504b48aba9a5748f0bf2ccd11530cb4f45749515726a2ae26aae8abafa5a53d135254978fa0bbaae9a88d24451cab95b60427aae95b2a627a3365f44d49e90e59aae1022fa5997eb696a15d15d5c53f2a62ba181574b68c0ab69f8ca8c7a6e51c2bccaa6a54d575d45d44894d1775a42b69f9472a60c35ed57654102bb87f8ada8e4d49157428eae861aaec084d94709d5344fca3aba1392045cd7555ca9ada5f86055b4bcc5)
(k 9 17 0x9f95b13d19a2da3d8b996d2f24f8698b313ec58518cd27a5d45e5735dd5717716d32d5d17517e163266b689a93d1f4cb04f4b30b35d426cdf13d1666590e16d21c6597e1663bc930a6b2a4f45d449b1633a27a60ada4faaea98ae8ceab60bf56c2725f82e6518bf4d59155c3242ae5f98a2ae52a9a3362d42bc2d4b30b78fa659929e81769eaae17ead8c91572942fc77a9a66aee0a54e45b45193d26a5dc668bc97e658bf9262743e98b4d44dcc518b26e2fcb509d19b2d53d1372945d4cd0c9059a6a5a85f94a1a22cc5fada0a13bc7e8d33359155d530b7ada5ec9995d05a8c513a4d4bbaba142335336041a69e82754d2da1793bccd316069274509a6c8862d7d6bc16a9e94d0ccada60473cd797f5d5b313d069a7ac089eada334c10c556d9b55c2fa64462d6d19aabae6a39861730cb5044cd4d08f13e4e45f854a9a16f66c314bf2e69aaaebb8548cd062996519730655352daab97e2ea5084f57f2ea4986597317913d5b46bc9eaea65d5727d5304f8b327e658c58c58334b35b429c1be9a966bab362eab9827cb36bcbc8cd8a312e5ccc516d2f2314bf55c1574f4c30a9304628cb14d2ea5c46299a50a8e768658c909f9921926598158c61a5e18f5b45cc4bccb314324688bf2e62846684e93d19b3345f97332c17ea098aad8c088d9870c35ed5b0b9a66b48604b6b065cc35a13e65ada66a7e05fae6548cd1733142a46299619ac0ac6a686585f51b56c56d7351c306604af14d5cc10eba859a7a2fc4684f99a27eb98c532d5d3fc3125cc344648b699ac1a7e18932a08d315690af5b45b4cd4fc2d53d05fa7e2fac08af5742fc2fccb0bf3142ee629422bd3956c2e6ada8e19633434417e9f98a0814fccd5a41923453f14a0af4fcc504f88132ccd5b419ac0abaa68334a10a10c532d3954cf3))
(br 127
(k 9 15 0x2de604bd8af0bf16728c11ac899ab39692ee67d730d119ac6866b0e1ad3146f81226698a678a36054d0cd2ce19317760cd1996a3aba2d22bc6796d1923342accd8b3ada658ef4f4196af85f8ada7a5cd6915f0932dab9aeaa081a257ab6013527456ab6589866f85ec15a6fb3e2bcc359ce70589660df2d4c33063342ce30a5685b4df16d4d49d2c49e89a97e2be66ab665830c56ccb2b46882fce72d41375dcaf3355d4e428c32cc097e3343125f8518cd33d730cfb1e0b698acfae60cf196c78768d15cd7550431e658c08cf2a53d02c5412ba65865abe9cac606297e7383442da5a4e731434439c4e98a18a42ae6284bf0ef0ef5cccd5341a25f8cd56d330b10ab16630a1812dab98fe14d244c503f99a5b57b16d2be639960c4abe6582c94215f32cc72eced01266296731c24c24cc50c759cbb0f3085334b35ccc785ecaf96d59c0fe5984693e66996688c088727a0732bcb10c190e08d2cd3d08d192b18af8c18b1abe3986288d2ccb132cdf08d09509529c2beb48af96a29abd96630616a59936648b695f32617627448b06306b38af96d5cc2dab9af6162598b698316708d116af9262ccb532c11ab392f12a68824d5b0409562ed670852cc21c598ab32a5a57512f26c306ae9752542daaf8b6ab60ab56d692c4c539d3f)
(br 102
(k 9 14 0x7791b2e64f45cd5b28e266a6840aba11b1da6b54d11b51c33d5d604266a68bc9534e4b486a94757427276abe658b5846d7b5349b95b15b4e4a395e19e63c618674c68ed4e5792e25d4146a38d5192ae9330fd1862a628c336479867786185d9923b55f4f40a3574619de26caf86798a31e31a528af8f733c64b822d2644d1535570d30d33244cc9f9da0b34fcc59e633c27c2cc8d10227e5aca68b54fc9989f966a384cd9d574d50c7971354409621462ee5aca3a6661827d471534cc5cd3911b57c33ab9a7e2664fd4d3b4cb06a8c195b3cd3f18f14a9c8b993f3025a54d0f32e606a9a6b3a36575472bc0b351c2cc332b58bca8e6593e6a82346a9a6534534b12728b84f83148705acc55ccaf9531364f9967682fca31cb2ba46cb30c50afa36598f751c214c5a8e26cb31626988d8811eea68176d98a35dcc78d34e45340fe598c9936418d32bccf0a51da32c644b59774cc2a61daaf8ee9e85dcd15346441668d8a30ed25c591712c54702349b324589a62368d88121c21cc13228d89718259862aea34c4e8c0a9a348b982fd774f42054d0b898b645472bcc355d6d18f19632457c2fc5355f32c57d730408768a5344b8abe2e257c18a349a25faae0c55dcaf30c08119261a9a2ae9ca2e196978644b4a7229ac08bb86295d535730a9861ad69b96d0bf1a657d3d0f70b6b66c88815355733d63)
(k 9 16 0xcfa6615f34d1b013a588ad16a3055f09aabeb7a7216954c2fcc88644bf59d470b49792fd77060d536756f4cc67cb78b7aa6162302bca8e0b121c354bf57c2be28e54d7521c5198a2be2be4b99f15f27c5f8df59d1b32c33e6753331626665ae61470ed2fa4d4ae86e45893559d5b2f69c9be2f628e2ce9eaba6982d25faa617ea68c08ca9532fc2c59f0df1912fd6751d3339c1775345a55b28218a1a6c0a8e8d856d674e4af0152a696265826d1b1964f85f99b2fa28c9a96a0df4d457c28d772f20ed6657d15e5fa720a567433c6f8af62c70d791a613a1361521b46962c698e711e32c9d674302e0af25c4b1039c37d35274568a56ac8d8cf2cc2941a4a68fd0a53b43684e9aace85786913a3b4b30df1da15eb88d35e4bf6443662f6cd8ed0b15ccc50b109d1dac897762cbc86659519931614aceb3619d66d8119d0c10a33159b6841be3b59b6e46843b465b3a09732cc516aaf8449a10d11dac58b30df2945ab229aaea16a27431626ad5aa66fc6fc5d5356cc6fc67ad6c88dc9994e454cca8a9b66b48cc85f8d58d32fe5d5c30d0aead9a6a1a15d55366c13ad98d3535671c30af19e2f66fb6618e1824bb3605986d0af205b319133639caf86a8d2d1b82478598af0a38b137c2bc8139c3665a99e1660696855d19b664d509b15a69b160be9ab2cce717d5ac6855317d5a5674f5570769a22be7e92f067aee4bd5b29a12e2de5a4be8fd60c54859adac1adea09be272678bb96709eace5497e4bc1be7e81be40b66344344ed4e55f1395cc28d4d32c5cc23459cfd18a2eeb996b5041925f5832d65dd3d29a578a68a69da4cc9bb0232216d332c88d9aeaa997d0cf5dc2c49e8bf5ac30217eb6b221029eabe04e8a52c45f8c897d59d4d0c0a9ab69370c8aa616d2d4cf16d57cbba7a548bb83154d2da5f8a997d59cba9a226e5b57155d63)))))))
(br 126
(br 115
(br 162
(k 9 17 0x10228e1865c48106149d30cba9875f4df0812bc51c9716e04e9866f9b62fa09f32c6dace55cbb9712ec13a4f8b3a7e0b34f410e59ace2c425c478b38931cc5cda705893abd92a698bb0d32a631ec38ba869acebe9be1965f85f57513a34cc32e41734fcab9961865d86586d9862ae4cc8717e6f827e2e64eace65972768ab8d30be9b6ae830c6989559c2557306195a2e56d0d35a4a9b725dc588b48ae9531795ccbf17b2ee9e8db09f31e2fcb48c7afab38be962659820b159c2fe37c51cb122c4884a8ab89cae608d12ab3afa508beaba1912825f44aace5695e618b90a985cd392ba37c5cc852845f4ad22c59810a58851cbe8da5095d22c2b4b32bc2ba214a11662bab392a5f82f2254b155c2f2604be962ad8578ad0c283695a4596215e21c589660b128e172beb024aace574d33841b6c997917761cb985cca1604ba8578b98b9b025c4a10971a62bc619792ea5c59f30e64c599be2e26e4bb976a0ace33e59cba836cb3ae6b8aae1935045057109f61cbc8759870eb5045889b14137c136a0b26baaa61872842e2b9b4aae8bf9731711ab37213a33e698c992e4d8619625ccdb2eaab8275331332ec4cc6f8bb9765984a9a609c9022ac21cd36e412a205335dc34cb12bc2bc699ab2662541b4408951721e5b90af266bb8ab8459be09737caf0df34cb130d670950d30699366f9b612abb86f8af1a6b381166f98612a5796232637d7556d7d0b1069869b1e30d5b0c35cca99b612a5c52f0c9aa6ba89f89717237c36cd98bb5cc2cc70cd58b9976408ab2bca980f22c46ec955f4ca95e15e22c4e8b89626f9860ba33ebe98f34d675a4c5)
(br 153
(k 8 15 0x1730bf2eaab95b0be99155d7706fa8eb386faa61ab55d816556d30e32a55d732ba28e5757705f4c522cbbab65f8c397554c31ea993f0b69925fb220bf54c5754760c2f42fcc185f983574ca953314953ac28412aa386049555ca9aea28e54d830b15b4b39720c8a72b381bea997d30eb3832d472b631ea98bd2c56d3d418b254599532b62c22c2c089cafa17ab6aae588b68bc96d55c5b5530b326a255610c1857b3ebbaba5f8b09392fa2fac08a9b2228e54d6d0bf15334d8702bd775f55d59ce1)
(br 156
(k 8 15 0x2055b37c56c1beadb56b386d8b915f2f4769952ee1a62bcccafaab8adaf603c9be618ad0f2274be9be2441562d2618b3204af31430cbd0c513f32c598bb2e432c598ab93f2f4629621661ab30c25c6197aab86184b8a105fc7960c50936628b137c274bb36d3b0b30c286f96d27e659022ec5e8604bd34d670ab850ab64b8c39762ae1672256d34cdb09f8df176b38c305eace699727a859857499053afe5cc56d83204654c095d284db0bf04d8a136d3f15e5e82985eab65a89e972758ab8c19be4fc69855caf05f479162618b51722bc5581acc32ccdf0c29812c4578b690e69ace1870b357cc295d34c34cc34f40c337c8b2f661c9f82eeab986578458458af2f4eb0bbb0e2acb32fce1)
(br 159
(k 9 15 0x19619325cdb4ec36d8b0c52bc38436c474ab57cb496509d98a2da758b51691965c8c91c2ae85f8b10428b095e2e4c52ac7084f9830c5254eb06951d2743acc905b9d64ecc11ea6dae611d3146d8c1996c98e619227621c3983e8a126c970f52762be3989daba658af0c937c1b632c6fab633e5b55d3ac0c91ccdb058a76658af0db17e75ae604b9921929d8f52b432cb100c2214db25d1d0a14ecbd15e23a60855972c990611d3041ccb495b60cb99d62bcc917315f47457d83040ad22bc60ceb214c50850cb2d4f509e902254b91833840c5475a30db62c2bc5b46d9d6c1aba1b6316c186d9ea2bc314b925c1823d4db055a3a658e164c930c9aca24c64d3b17b1be24c4babe1be3165cceb15e24c70ac22e61929e96712664d5d062d3b5a4b886f9935940e6595b331e5c56d0730f525c2fcdf276af86db16654eb12218210a37ceb5b44ecaf1263856119b2be4ed5d6ac2142e2215b355c162ab9be0df62c36d3b57c4b8588db25eb98b0b262eaae94e2d23168e84b8c59beb683858b17330e7585aa76ae85a58b064b16ae8af59c5756560cb30315952140c9214db5b462cb9aba14e12a2ccb516e2ca2dca116515b5a4bd0b29b662cad0c917a28ec5ace7a856c5e9ea51caf059a7a2e212656d693d459c58ada5c8ad95f31e1423244e85089710a5e8b295a2ca609b61755a4b895d254c8a3a05929c568a118b4f41cc61d3d2ce5984297a2ce4a8c58c594759d5d384d3)
(k 9 18 0x1d637d8b2ee0c90db34cbda3a18634cb90bf1a67085f8d3306578c986a4db17e5dc62d815f4eb51c15e6496915361c508698af17b1d6609861660d34dc54d873acb90c39be33e31612acf8c5b0eaf9a630e60ca39772bce14f43246d82bc59a7a0c92ed675ec304c38325874f427cdb3ac1b62ccc18c1ace3c88b0b3062ace6195e1b6c39be9d86657d0c096d2fc584d305eac2b9aea2fa1a630d6d2c458409d37cc35b46f48eb1626c2f4f51733acdb1952a636c608b90db1724a8644b9b0223cbf0cfae22ca5e8b8850b02589ea3022fc62d6116167ce14d463c37c6045991e18a539b61665f85d8df29c63cc113e2ecdb0d99b6598b98b32fd1d0be8629d66d99118f5d49b11d2bc2fc153314953acb90bd1622a6ba9ea17e70a6e1976045c463cb8afa644f559c2ec5a4c88b88b8b226f8274c92ecc304a8810af06657120422d5b37c172438952ed7d03b4df22c5d895644c359c0af6ac6face29c0c92bdb32ecb309d32261c608758568b115b2be4e9be12e60870d5f2ecc30d592e61c60aa617f0df64dbf35613e5d9666da760b916a3045f8bb996a98bb05c9be3842fceb15325c12e24cae9925787a8b919257cbb0eb15e609662ca2d2648ae9c22ca3d4b90f565410e1be30ec79627084a8c39c25cb0216a2ba70ada2ea2bceb34c172097584b6b4a2ca5d4df1a11a12e45aaba3c8695612da2eeae9822cacc8594c12ee1776642d55d324204b2972b48b282ee499c2c88ed604c34f557)))))
(br 160
(br 112
(br 156
(k 8 11 0x1791735e5632ca518ab0df1526f8af59c1be509622e62a45e854956519962d42c44a857ace2dd6f16f3ac2c66d9be1675ccaf16357ca10af2acc30a12c657c36c36d5f67c5dcf7036d9f284b1861aee2ee55ace638594bc9890bd5b4beace12a12a5682855f18b4fcbd36cd30b38a532c4a96505e5bf2a5731891995f44a9421892f2508598b1942498528a13322fabbaca2e645c5f4c32bc6d0584bcb5a0d6af2c4b4a17961d6558c5f4142c48b9af2b1b3e60cc78c191e6755b1661a6af9670c39ab5e4598d5ace31e5e5a558d6d2f4bf)
(k 9 18 0x31e5dcc59420a95e4508b3332658548952b630caf059ada5f45858b2f42f56505a8a131c658579a616a34cbd1791c135ab282fc6d3160bf244c997ab69952145942845f8da2f41b4624bd63d6f17d0db32c30d650a14ec35abe8c5ada35ac4b1e6f85085f9951611937057d16f196c88cfb124bdab0508b0b3ebe9894ec3dcb399132a0872fc50b12c795205cd6774cc5b5a16232c7a85aa766fb5a1624a8bd1c11ea32c5e9675bc3165e86db1e2ce9d8cb2a57d0d30a95cc6597d0ea95264b2a3226bc61c5bc6d0c8ade5e8df705656c418631cb514217e32c6f4a12a462cc992ac681a62fd6516565436c698cb64c8506daf222e4ed872fe634c798937c30e4bd650c8acac69895bc16e30d6f07057f32250865af26f8b792a59d7d01864d9675f46398d28408d5f4a132ca96640c94ec7a8b697a4785a854992152b089517a5986d9832fe508c785b9a61d634cbd15f30d8b0428d696a24430c368db284f505f8da936d58cb1ad244bd0508c8b7ad5952bcb4ab187059133235ab998b0950c70a137cdb56c30c34c369be254cc8c759c065b8250ac618637c63850ac6b395206d0cb2941b4529be19d3ba5090a10a56b321861530a356cb7b1e58cbf16f0bf3ac2fcdb0b314a63ae60751912b4a1156294cb2a5790ce9732fc2fc5bc5f996548368ad12269adaa28097ac65ac36cd30b71a6ad9ea63c2b4c58a15cd991730b334c588b598e3683097a15b2c6d58ccae663ca90bd152afaf21732fc648245793162de146e4ace5e817e65849b1ebc864b1615a2fd6713b2be599732a41b418451ca32f45acdcace69ada0cb2bed693b0d2a762ce6595210a64c5e434d8b69436c698b35b4bd58436ccc81b4bf031d9936d9321461c1421426999936c6d37c179215932f418e9782f5632dd6f5953f))
(br 109
(br 100
(k 8 13 0x32a28eb682a4bd32a2e650ab632a37d650caae25b464c6f8a35941525299558465464d6d2c22da518b6ad218764d6526d3b0850c1abe2e660d5b25c6dcd294612e08331c31c7f0c728c61c9756d933d464cb987256918319f5e5a532a39217a2a5a55b55b4741869789d8fe31e1661fd3b0fe598c72943587f23c31e758cc94a5f90a29db711d09794616675a7615228c3ac69a3ac789d98610a7ab4a07a98e9789f92f0fe1794bcc720c63cd30548eb63c3d475a5ec3829c294a34bcc7ae6c98c3a7661caf9651ea478af8fe0fe30e57cf52e6bf828457cc32dab28a516d14a5f53b2e6978b297e5d8658518c35945c43f9372be18f28c53b0e9d9beb1854d730c38439b331ebaaa68e8b49652bec58c7824d8f3ad6315f30d1b)
(k 9 14 0x64c474618bb5cc2ed3b16d4e4b183c94211d0c34ed630b69d647461ae61361632cebe9714ec179214bf16330d73514a901cc9f8b4ac625d9331c2c65a4a11566f85ad6917158cbb2c45fcb09732d65a4c58a98c31473ad6d09782ead7a3a549422142849787aafe1692855f2ec1a53aca92fd630cead21673d4af9ea26c9767c1ea4bb162b625c4d8c7184225693d56d04d92e474a5026ca92847a87a9a6b18c19931692ac5945496928411e5849715651a762da2642b62eab1942069284832a45a4d33ad3f13f2c61ee58c5b4b2a7e528c78971832da5f8a995b2840a158cbf294eb0b19a661833ece9535a44fd6d1692da34c5d8c70bcb5ac3abe1421a6af8c595b306187285796942256d58c5a44ec6b58b61c6b563594f54e4bd0cfa7218f46c204df09b4fc14634c4b9364e463c9f96732ca10b884b8c76649c86595252ae6a280a31a64d93963ca12e613a28c5f8bb13915f594d330d631730e62e64f8b989f050ace39a7e23612e5a53f32c5cc3989f996b1a3a05155b63c2b6c7a7250827ecaab6b285f811e4e55b2fec794214a332408990f234d6558c56c54c9ca8a5b44fd610cc9716549c8bd5a44e56318f595733ac1465ccafa7e0df26d871c10b9ad2ca84db320e6d285d94ab18b98b9ac6136c3a8a33233e528cc9d60df56cb3a8a04d9be9cb0e0931465945cc7356caf8cf9a558456c4dad29f92e0ad8e629460c9b4fcab4ecc5))
(k 9 18 0xc192e2fc21d3f09f902518b78b7ac661856cb3a7e2ed3b043840946b38b38a32845fa8a18a0b35bc67c102baade629862d22a6ba854a7e0c32fc9fac62c6b797a12e28428563175314ed15318f19332a5fd530c3aa6bb9652e6ba8c18ca8cb17a5dd5328e1526185bacab782fe5953d322b79735dcb70d7840ade5bb061af21d8f057b3e332bf87057f33e51a762a65f860d6f1650cb2a4b9aee2ecc309b18a2842cc214c70aa30c2cc4d86197eb68921023d45eb6a36a5287a82e8b55c461c429930bcb3262cc38c32ed650c59662dd8f1f52f58c4bc1062ccb785b58f2a45fa5eb185f8b712f0a91025bab625e5bd6560c5cc2dac1946a3a7e649d60ba96f28e16f54ceb2c65e8518ef0a32f4c91ee8e9450255455bc28aa39d6618618b48c32545580f72dd6f176b18ba9675a49c97a2be2a6b18214b34f458c63ace649ea6982ce6995b5143d5630a3ade17f4ecb3832d9f5b42cea395b514ba8b69655bcc517d1ea294b50792be15b204295712d44ec2d5832be34c5f98ab19861712c4ab1832be08130d63054b062e214a548618a359cb695f58d3b1830af902b1aca0c1ac69db0e2c62be61ade1672c68e8b896530d7505b4a34ec5c4276c195f4748b88e9860c1afae0adab1ad26488e855828d834fd3b0cb30c0cb54d8f276a2809b2a4c94ec2ce9d9960a3204598548b394257d3b30d633b4df)))
(br 105
(br 175
(k 8 13 0x588b29922f42ae1562d62d6488cd2f53f17551cef4745744f56d0df4e4c30c958c15d24c9e8bd5b458d390b11ad284ab82d2348a119214e58ac6b28478952da5e84e55728ec099a6d8ab8bc8cd574645650d5aba05c942aeace2f2334284db322ab825450ab69cb022ba6744785a9ad5e432d6730a2f22bab38b3a722ccbd5b4604284668509b6ae96f16508b31ed5a72126588db2845385088f2546446d966ab82e5612ba9f85744aaae1a1574a14f58b0635654fc1b65ea725744e5531650a162d3d58ce10ba90e2ea2de9f9392f459cc312a0c32ac30cb73342d25c8b49922ac58cb69c29e86682cc5389958c6e4a113d62c2d2abb02b298909c8a7142ab8aba8e4f43256930c3345e46ad8b4e55336cf5)
(br 180
(k 8 13 0x498c9156a989c83d53d5acc313d0ef515170c309b97e5bd532dc2c4cd8c7ace0f566c4d9de21c2f4334f763c9cb22c087799ac7aca9b88e96230d5706f95d4747a86f99531e32ec599a58c2f42f4f52c69caa60b2b1e668669ea9e8668628b299aca863c32e56d8f594cd58cb68ad86682b58f58d653d45cc214ae8ab8e658c55c9b162b58ab97315d5955b19509719ade96534a2c662c2b4f755d8f4753f19b2d654c59c4e5733145cccd171167604b1093153097474588b8829cb11b44a99a50b1e0a1174f5514db)
(k 9 16 0x28a54c5b4b08b6992a38a391d45c28e7a8285530953d56f08b17a5f84e55328a34e5ed473bcc309f8b3aba0c0956b3a8a67d6b0b3a8a167514bf2de6189c85bcb731ea2aa61812f2b38b3ac25b5473843d49c8b38ef5142ba5f877aae28a30e77a72a98668ada72c785f877aaea38b69630cd23a2b65859b3121d6b2875a8e518588eb0c91622844a9c22ca7a8428b89422244a99acaa7e6d86d86d97a0db3223acdb172b286f962c098b1ea9a89c89c85f96f385170f55acc303bc70aae8b85888e85888e92ec78b8b36ab97336c3846dad606fa2e468284db2c41be5adb90629be6d8708df2c463986b3a8a30222e6044e4db3848e8b38b196745c59c7b8db5ad4557418159d6b016232a5faaedf8474971be1be58b1ea29b6ad8cf87aace17a33e4746197e2f4ccada5c417a61ac26d87089a97137cb155cbd8758f50c0ace70a662ce0cfaae2c4bd5b56f1570c55848e8f55d433267ce12b603859967d5730c12eab99f0c50b8aae509be6d86f8db0c096f30ce10db0cb38457962b3a8a302316356b39c20c95d42f4f70619c21428e9b6ababaa3afa1922fc58819a474bd1627790e01426ac93474bd575470324a3aba8e9560c0abaa39532dc2a65e96345c15763c870c5a7e54cc79560af0c5926cfabaa389e8b1aa651cb70c5aca584b18b1aa68b9c22e637c284b2a3a67c33e3845aca151d8118f05688518125c66b1eb28df8cb9de12ec78df54c37c70962ab8588c397954c54d7318156d3916116b59461cba9792d6ad8ad96b5cd3f05953f69cbe8ab95d5ac11e6f89354d6336d37)))
(br 155
(k 9 14 0x23a28c15b4eca358c5745d42fd5d1574f45d45f8df58d530409571572cc2ee598b95753d4ec4cc5757551c332b2859849b26a9a5e7599205e854a76b09927685b8a394615d2dc4ec5eac65b98f54c2dc2ca5d56354ca528e758df13b15658c2fc2fd470874ec54d2f099aa651c51d5d2765b9d62ba1535747326617641855d533062ba99936779921630df4ed6109f55c2c69da7a17aba9da6686f8af05756537ca31662ae5841ec5844095d2ac2bac0864aca4f8b09810a9902b295d2ccdf334147574f727e157604bb966057a8e5dd5d2a6519632fc10e668b193f2dc0f261c2dd6354c15eaea8e2a69797e28e15e28d3b1872c62c65faa62ca97992758b982eec3956a98a993f2ae6045dcc0aba498a992f58c22eae95327e22e2ca97ac65189f8aeaa60bfaa66456558c57d572ccc73845a4b28498eb1460a3136cb859b066faa61794bc4ecdf12f16537c37cc0a7a50ab63020df595532fc23aa996303566faa6c58508609872be64ac6b28c5ae608e8e1285a32e658d810c13560beae67bb3e33ec38cfac618768ca9864ac66fa76ae86045946047ab066f8759832fcc7ab61eaaf82858b1ab3ac2fc2fd8358d534e42d62ecc90bf57c2ec31e758b595f2ecb199249858d5f5cc2fccb86ac6b31c31c9354c23c3567597e19257cbb2cc38462d530a99ea13e8e98e2a6608a98a99be1625955f58c4ec598c719a5cc37d633dc594cd86faa63bc54cbf1532ca2fc59b1e7584f95f16558cbb2842fe19524ceb1973346accba3aa982949368c474475535cc9755c32450818e508c9594df1732a4c58a30a10c13665cd651732ae56d8f3ac1ccc7983173574575630a31be0c158d5d5951d02baab966508b496b2beb98adb06142b18c185e4a1306634c8ac60a15cc2856315b5a5955945cc4747596628c20d632f4cd018eb5ae660d692c657c1be508b18a319266897594f54fcdb)
(br 175
(k 9 14 0x2721165d4c327e668284cb58c5b427e66a3a7782e41965497155c4f56330c14a51cc333451d1d37c28e28eba87693aab9630bd46cdb0284df5745dcc38284df30d570a117d5e42853d58c6042da5495d30d1b05092630a2ba50849af2b1a7e09c97958c9e95d1395dcc0942599c20c70b09022fc55c9e93f12f27ab198e599c232c254bc89e98e574b78b6a7a4d53d59d4732c508b8a7656dab157274df15746c3061be294cd6cc1beb2a7a4ed6330c09c98e4f4b31567082ea274df55c37d630529be9c98616258ccb3d4b50baa3a33432d630cd2365d4b198613d2c619158d3f31c4fc30c63aba8d9c205d4c318eab99a46c32d3f3bc3569f85a53f19f55cf513d18e31619f1cd830f52cad98c5ae69f8bb5b431c594bb0a938418e32e3fa7e14a5d8a733423c3045498e274c315d54d63059862c9730c6ac52aa6ab861d6558c1fc4ba7e9d9b6036d6558c65a7a2daa3818658c5db56ae861ad22c6c3a763164ec28eb698b0b493a9d9862d23229eac6ab8b18cb1652ad3f37cc9)
(k 9 17 0xb71d627e5e82dccd0a2afa6f9860d210e2c660c734743ac284cb07324d4515712a3ac9b04fd952c65083ad651572ccb1860c73162b9a3a04b926c78cf8eb5cd453141362e62cceb4fc31c2a49c9533ad632f45acb984e8934e458d5717a619b627e4ecb1832c2143f91b2fca914727e51851ccb1722ba4fc30d4728c978bf2bc55c9f98e70897855d4715d4ecc333428e669533bc1864d5572ba15d0e68e862ada2ba1c2b0b169f86945856d19959413e474a35753f4ec0fe5753b58cdb13f15754c6753b09f0caaea33ab697e60d4704faba54c1465ba7e1ad584baa8e66863c9dac22ca4ecabab6574a98598bf4d42fd4736ceb0db05ad1d11d60d3f2da19abbaba58c3ac12625e16eb2b0675a7e16d0a30eb0fe25d7347428c31d733d53f13d25e146c7ac66dab607785bd9b17ebb98637d3d08e9734fc3669f8b5ae67a837d8f58c5acc336d572a617627e2e25fcc1b06b6aba2745d8378a956d6730c0cd9652058356c306d5862cb6b069f99f11d19ac3aba519530ad9962a4c38bb186b19be3d423a335870bb2e661ca98a99beb183bc8306f37c4f86f89f61c62c27d932a64b84b95363d570aeae615b5cd1d04b87307356d1d60c63d630d0ab6654c789f28c2b6c19915945cd2f04f8b98fe28ca909b25c6f8ce971334b14fcdb02846299b60cc3ab62cc585730cdab65cc5cd7713d1b6335875743064bcbf98f0cfb82c3ab65dc6197358c35eb198754c18625d7f0d1b0e674bfa7a63c36c61ab62b62eccd0cd645573ad3b5a4c9))))))
(br 141
(br 160
(k 9 14 0x1d65bcbb8d36cc628bd11d2da69b1e2ee65875ae616d3fc3b4698c71be8e97757c3fc8ead617a3b46188e98e05099d14a77a3a1a618a5e8bf5b4eb0eb5dd531730ff1b6768df1d60b71736cc36d890bf5b4eb0af0cf244659bec7ac619231432410e629be16e5e9962a66785e9a22da17a8e9a62be3fcb69f22c67b96a19234415e6f98a19d284324ad5cc398ff17732cc515e7786d862d1d34cbd01f45c97ab19ee0c31a65e8474a6ae62c63069f97a6d818f36cc52ee12631583474ca9927586297d314b69be2de324bd1a21923acd30b1b1e6a85c96d3e42dcf72d43fcdb31e1667f856ccb58c2a4629862dace9be1be698689ee1ee6a834cc916f2ee6189e8c7b06314b700e662952b98499a26d8bb8c317554c62cb696336cbd3ac9d5a417ead86f9be34ccbaea5c436c7bad633ead85d4c532e1be70ac61632fc56cd31753145343ad692c66d9520589be3ac5f8f758c56cd317564caf63c32e0eb5b4366ba9bec797754cb8836d535a40a928462b1e5e56305e4bf1a6cfab66582d4e11a619d2f2a982d4549c23ad636441425e4549c25b4628645533bcbf0ed5d45acf719b18736e724cbad61c934c7b89763c24c2a4d30ef0e16dd8732e5fd530bb0f763d6336d735143142fc32cd10c316236c2fab28b6b1eb198a6f854d4534c5e8f71de30630c6d86595618e5e9da0c517ac19771fe2dc294a982f462b1eb19b614631e6d9da758428b197a0b2ada5f56318f2f4b515f033cc55b4bc97d58c618b1833d732d424c61abe58b3e1be28c578cb16d2fc2fc2f4b73ad8316d2ca14237c2fa5098eb1858cc71422a469abe6d8b18285632f4f738539)
(br 105
(br 180
(k 8 13 0x17eb996d31e2ae61819f2e54d5ac275530c50732ca5ca7e8e8648a29672ac1366786daa65088e86a8cb2e5591591b661861862a3ab2856517186579be22e0a135457a8a366324558db2b236c54aae24c438ab2755f604548c89362bc21d9f5ad4d19154c23d3d062b1e31eb5a8a8e9de18f56466cb2855d1d0ae8bd23ab9b365953f0a698a29a4e8bd54cdb1531915bcc33ac4fc1655d53f24cac94d09f9452be534275592dd6b16f29a56459d5f31e5582a5571392b2af9862be16d3223258f28c644a292a1b95b4514c332ab38a29395655309f9670df54cb91aa0c70d557c55d8f4fc3554518554c9d18f0f94fc30d67039a3a3e461aae5142ce6454d54c644a9abe548565672a657c568af9532f53936cf5)
(k 9 18 0x1d6175186ab9520bf3ac37d590b09d65b459ce11ea5486183ad5736c30cdf30547051cf5064a7a8eaea23aae96a1863854d0b6b3e5acb398f06298632c579be2ae33cef0c30cdb1e51cdb3ac2cec78eb2d45742a55b18f34a574ad830d5759cb5037837aae2bc55c5098626ca92b4e10618a90b5061a7a549c2a382356716767c15261a7ab583c89d36cf551419eac82f45a9c2b383854563d390b396e0604559c266ad6a689f82f5811971761d653a7e6681d6cd9651c29faba6d8708c796736d39070aae1c2ae8ada72678c6863d591d69c96f54c0b35642bd8f38433c332b399f3847c87c85c9aa7aad60678bf6cc63c873843546784b90e77863ce13ad530c88e155c1b35e55318b55cef32e1c267819ef3aa664c6954d63c5ac67849b1ecf8cc97117157466ccfa9a0b924d8f4fc31e70ace6da8ab98668675590b39c2c5aba061942142669be2b22b217ab695d334e160418619d6cd6d5d4f509123a2e6675590e10e10ef33c142cf96536c618679de5088f1b6142142479c25e870aba08f19133c2aca13846d8f5254cd60456436c7cb024e8c0867c2c59112ac09c23d4a907786d8ab16e3166044a9427086d9ea66b1aa69531651aa19237d1d0c08c090e2dccd1673161812accd1b6ae9c21b6594c0866b1a7aa7e16d0c096e668db0c359ce10b6ace3345b4db3d4644cd89109130c3d4c756436c5c82dd7b564618b69593d58b4e55f))
(k 9 18 0xb115316e2ec27430cb537cf906f93f28a54d1d15e28a7f8a98db30c21ccf31428a22e579be6a8474b19455ac679ee09d1792445ea3a1aa18e8e94210e6288b95e2d65bcff3bc1867f81669c8c7a9a7f97a16f30d5316e0d11424e8509732ae628315530c32845997a6d9d63061ea11d2a4c18c356c5bd593ac6a8db05791e1f4ef1ea9e836d3f1deab9330bd54c4742ecff18f18f5cc255830735dc54cab84fb0e4b9d60cb59c2ad8f1a26f81b67fb2a18a1f460d532ee758c18c79be0db31e5dc61b3e33a9e8c3b0633a4a9d68e854cc19d61fe4fc60cef18727c65d8f36cbd9ea54a9ab48b39830619be3acc1b160aba7a759675dc3064cc5fcc293a7797b5643063bc3ad590eb2a460ce11870c3af231656438577675cf18369475877b2e1c23ad7b3354d18b0ef2ce3166d9fe5ac3bd834fd730a69d63bc70afaae85ac3bc6daca9f81833aca91be3bd3d11d16123a759654fd695d4c90ce8cfb02186ab99a0b9ac61de356598259862e41426199ec099a2c62f21deb99633355d0db2ed4d070aba2ea136ae9962c630c0b498a50986c085295d0528a930d813354d37c19a19a599c29f86685b4cd17b5643359f15233e639c20e160cff16d0df564c30df19a385634e41aa0cb5b4668594ab10e102b2ada7f9b33169f83fd3f3d58305499610e334f530cb18c78a554c1835b4ae9963d54737c142598b686197a17ad285eb126345cd611b32b6b297d4e45cd5d2ae35a575530bd51ce12d43fc8e860d1d3160b355c778bb016666ae67096331d4d0c19592c6a69beae832cdf1521b337d3f06d9527aad219a18337d5d1822d5473255f)))
(br 123
(br 155
(k 9 18 0xc08f33340a68a693e66b0270ad60d30d3634bd9a55ac2d61c26db02b0a7e0bd604baab21ea17209b36c34ca92f42f4cd1d60db2a4f52c29f86aab2b482a54127633cacac60c399a708d11aa0b118216a26cf50f51622b44d8b962c11e7aac619a709a619a59823c4983590e0bd1623664198b3345493669815a5ab0259b1e173181334e166ccf0870cd33c1a3335af23c26cef19d31a584b897d34a5d51d1625485685e8b12a4304850f92758105949b2f43468e90e11e29cd50a72c4cd63c6049a8ef0679a61367799a10e1367793a0b33359b04747098d4fc77ad65484e8b49523340c121c33eb497a2c4cd09d0c5a3a60b0202f48f19e3bd69474a934d8f284db0bb0a30a164c6f9822d231a6d9522d437c1469a8ef36c70b022c636ccd4ed570db17d077aca6d85f4b31ea36c3d43858b0bd3acd363d572c614619319a77b1e059b36ab96f0cd0b1675733842ca5f4d302f460942334ef18f34d731735fcb19b6ac85c8584ac946334e160c2e6ac833a142b99c2ac99a79a721d61de38475850b3e68c1c23ada319a2cd5766c594c499f16563563032670aae1cf62c62d1d5cc1c2335575659b33c1732bcd5062d733543169f9a32e66da3a11d0b29b62ae6ab1617a33d8134ccd1572b20d197e5097d6042ac2a55762c13e62cb31812acb538431c67ac6b58b797f0e11b6c586db3e33436c5f83f96675834aac99a3ad9d05097e0bf1527097a1c23ac3acb936c28c384b533c156bd99ac082f5930ce9c2678d52bd470b5824ca396ac09c21c26685fcb5b023021c25956b334a1075b020e15e4ceb3e19ec5870ab2b99e60ab0df15733ca33842d6499aa0ef27c5e85f86db9e70836cef3546dce799eb9835428ce10cbae26daae0bd152778624db0b5384a362c6bcabad60b52fc5e8d55ec1b617a5d9de1aa5f8ce99eb9b4614633c688bd1aa33e6dac616b2e65f8cf0cf17e6885ace1334f34ed5d)
(br 160
(k 8 13 0x2e6142c7ac605e8d336d632e40db58cbd3ac1734746993b2f416e2e625cdb2f5631a234a5ea3a6545c89dada3ac3129d8c198936cb582e4db1aa37d8f58c36c5b9ea4ead21892dab081725d89b354698e158cb50b6869b0e0d35ad7917f5a46dd7712e6a96d1a2176698e15cd4d2de1e60f31464296f3841b6d985b485384b705c92e32eb99aa0f567c37ccf97269ace18f354b58cf1b61aa0791624b9b6344b7037cb9162354db1795acd313b1732d669869af2122214a13856306782ed8d2da6a85996b34c276c696d2e670ac606f9735f4e1017e67b1eb18709e6b68d996334d672d5450b096d2944e81d65faee5e8698b685c9a668819d2948d19f5b5453845eace0a13840d14eca50a533c6dada0a136c9d0e116d0fe6bc63d7318f09b25d8718912e61c6f36c2fa2dc2dd8f28c7597e33c23cb38cf34cbd58d39)
(br 105
(br 180
(k 8 14 0xaea72cdade58d59058ca963c66c63c8d3342ca6685e9ea9caae017a4db1e2c5572e658ccd53419a7a84e5630cd5cd8f0cd942b7a8a08eae6ae95929a19a4fd4530e32a62cc08758df19aa683ac7aa7e5482f4cd2ba23a54a7a2b233475a72ab83d4669611675149cae617a3541624ba8a17a9c8a299a28a595591451652b53d18b28aa6ac6054972568c088e8df3043e42b49310e5ea3a2c4a94fc0d521d3f1626685e85e99a136588498bd2a54d0ad0cd5947c8b14e55763cdb0778b18354cd3d4cf1f2ab8548c799a382678316c3a3aaea9a16e998354669653126d817ac5a9a1422c45482c4ae9426684389b19a5e857458b16614b99826d8b995d2dd1d087152152e08c093a1aad285496e7aa7e1730cf1aa19e588c59562dd8f3342dcc39761f2c085ccdb1aaae8354cb1eab7a8ab58334a6aba19a9c82d51d0a116b594cd18f5b53f13f31e5ac59ccb514f3)
(k 9 15 0xe11d605a8bd604e12b216a32d1d575472de58c05eb023853d2d46084d42b44aa3a609b63165ad5d0e10bc9c2ae8b1033d8b574574b0a3a23a3d5752a43820ad704b6a3a3acdb1f22c4c151d57036ce155c2b44eab22ae75a7204747c9424e8304a12b58f16319628eae96a1671424e8a39673041c2b396ac081a24e87c86fa3a2c4c136c11d11a2c49b3042d4b933c1e42c4a38cd9265a9c2ab851c8d1572ce679eaa2859c67aba23a3d41565b4cd2ba708654cd0cd2e41726697a34aa68d2aba0e166ca136c2c2bc867d79574b387094279a7e19a31e5e8c787a8cd33d59159575390a6a7e19a3d45754d33c5b419eaea9ab5aae2b25f412656ad6191214d2858a723358f055c8766cb5966ce9672de62c1a466ad62ae2ba5bd5921cc789cac6508d28ef19e16f19ac5b1e558c596b15d4fcb785c8316b7b1e67ace5b82d65f85f46699ed9ace2cec786685bace5e53f0cf62c5656f3cc0852b47a8284691622accd33c77859c598a12e42ccb38a166c25c66b1e15a1724e8c08a1162664cd6553f36d45067aae11d16aab862ccf334644335610cd5b45b4b54fd8104984758b33c1828e8cd36c588f955d75075b020b14fc6789762c33c5a89d23a355a51b31a33669f8ef0a6a7e2fda51cc2341dc5b86a90e2c455c645a52353f0bf63c778508ab90e6799a1a521c6b4565a52dac58eb5bd4551d73))
(k 7 11 0x17a17a508812f65b4f308d177163474b74ec5e99a75859c658b50b6a76668b6926798bd3443bc4d8cd33c6f8b193b0f32bc2eea2879a76276acada2c62c6ac8acada6682ad330c792e574f32c61e60f315724d5d23c58c6b5b45758926c0d655855959126509de05ccbfa8ad28e65bc28a4756b1455dc30e4da76ae8458b3996669632dcd5))))
(br 153
(br 105
(br 115
(k 8 14 0x68adaa696915b2e467ca28df30c322a28b538456ca996d0ada8a57866cb995b67c9f8ab8f528a2a6b6b1e438c08f518157454d45255750a988705aaa663d690c7ada9c9ea1393d4a395e17d5745f4c3ada0b55b53938467ccc8c78b8a7e07f2acdf6cc5f46f9861622e45f4c517d3445995e1b337c5f44b86fb3ec7867c933665790e2fa16a058b3ebe93a16a5a4be95ac08bb17d57495515670b304497b2e4708d110ec58c30c319b18b322a3b3e56c5f57b23c62cd98c3047a8acface02f53959c4e5576cc6cd9f0bdafa34ab988d2baa395e18651c5755319f15d272618574c362c57aae5ecef0b990a30a4b864485674ad664ba99f2f611a5792e2745f4215736954516902bc4e98aa28e15f425cbd6043acc10850c50c52bc8d13730a4e8358ef0b48d60d6b995e5e8b38af2b53963d59)
(k 9 16 0x2de27e66967384564564e163c162334e13122b26a95e13f59cf90b51592ae05d9eaa2ace2d26695e2ea1c2ac9455bc55c668beace5bcbf0a699a5b419a13ac086fccd5a431cd3aba9bab2514ef30d6b0c699a2b2ae8acb1e0bd62cc78eb06f986324f55d4444564ab0cd35458cac9921592f40873558f514ef11104e55919a645573bcc302fc66aae65cc3064ab2b7819a438ef3258f3ac1525e85b4bd5bc624568a96246f86f95ac78668ac936b79562de2b43bc873244e4779260c5a72ac9751af0cd5bc70dbf6442a4df0df59cc33d56916713662c58c9309b3bc758e161d5306485e97e4dc2f56f54c2ba162354cd1735156b0bf54ce12dc2b22b23ad813043162c22bce11bec08f52d43ac16a70b0215730c1366193aacaba05ecc53bc314df6042bcc78ad3842ea619671527a82bc7aace1626f96f3e5451450214af2b45b4b53845640af2f4b16047799a28a28a5485156717e2c2b799a2ea2de37266ab2779862ea0e1185355590f91aa30d67514f50334e1192cd85a8305615d45bd5919a619d6b985858105cc3058b30d81065ccd30c54cbd0ef2c5755642de605595753751c54c644b6a7e17907aadac8aa6b78b582d4f50b699d32ac899aa98b6ab6c7862cb6aa62da9faea04695e316a993f3d5670d50cb2dc4982b5670d52bc54d7517116e66b1e06a95e66ad6a285f8ca8438b11aa54d9d2d6b785799b04a99a25cd509d1953342756d54d8f564057ac25b4b551c3855d2b230e15951cf50f563c658658619eab38588f91592ce7aade0b791a628ad13a0c52544696a1c2314a9016ac093a2a40f2c096f315673e42a451cb512e274b12bd4504e95d2bcaca72be85d4cd0e11395645a42e2b4975564ae99a5082b4e10a39426684e8cf8ef0c35bcc799aacb021531695acb7981334ba85ac334ad3bc15666b1e28e3556f564f54dcf3))
(br 117
(br 115
(k 9 16 0xc1275571571a25a8bd2a69a8ad8d999555c5a4b99834fca998a18a32a3156905a851c9f96aae9532d232a5f5453145742d4c50c096a2bc3049f55cad8c7aa69aaea2ba7092a17a30467c9d3445c8af1822d48f0d11da1825a8bd1925982e613abb9a2ce8ceb0e2f47f0c107f182574c90df2d57909d0af2ba5e8ab9732a6608575470be91eab9532d454d874d42da648bd2dc5dc9c86057928a2f25144aaba12a2baa29665a9c22b64e45cd452ae0d2aeeab8bea8a468c488d0d6b565d57708d33ebe8bbb06ae9952a61455dc535810649a25745e88116ab6ad26297e2ae2e65a5990a15d4314af02dda54dc2557d0c9366bb99331e62c6f55318f56c695731966286ccadb1eb6ad24e85e8e116e23c384b308f2e4508579750af5cc5cc2e6cc91a3c8ba8bd0bd2bcaead22e60f2bbafa62a7205782bd77695732b662c1935dc792d215eb989d63c1023c97312a2ee272b995ecb98aa285a4ae93a1665e8b717d32e272b68b88d15a42355d073254c517731e3253530559)
(k 9 14 0xcd67459ada2de564b198316d0813145b4bd16d2b266aee618668b687799a5e8548cd30c629fe04699ab68c53cc03caee888bb97a19661859aa6668c52dc0cd183534ff18656460cac8c15dd5d0274c38c50c593a4ab06a6830d732c632209d5b45097e61d7707fb3631631666d4d2c6c1a7e6684e863c9d18abbab21be195335912b230656413a66b2a77825c17abc97ec8855c9d564316ac982b6aa6b48c785e8b09da1de6695918b5b547066cc7adaa99770b68ef54cbd5a460cb4b0e054b365dd575f57532451c3cd9b15714721cc32ee28ec4877aa61630bd5dcca981314648b18af0a115e9c84e5792fa12a2855d2d4e12fc51c7f85a4c50c5186469a214d1772f5691972aeae992173304b719d2e6028599675770c35cd3915d15d17a50b0270ab211a2dc538a115914246ae629a564bd3fc564ae9811470a75cc2f55d2b67fb3628e28e28eb99de059284c51c22dcc30b72d22d2ad866d7551d8f0a69592ba508c09862dcf317931a2b2ae8cb9590c963d692e2192baaa60bd3fc3fc1923f97a5b88f1ea16e2f4bf0ac95d3846185287f9c22ea31cf316f30cc52857733537))
(br 99
(k 7 10 0x1693242ea5896913728ca130c1ea9b9563fc4fcac9672ea1e618a4f8d50b689b37cc90799922e6619deb484f9771772b215e604af15957577384ab1630a69c2bb8578b70a13bd5930c2c6315971c23bc5baa62b214d2b2779ea0c314270977604f34dccd)
(br 102
(k 9 14 0x2da1866293a354578535bf0bca8ab5855d6d66c6a855c62adaa98ab87995731e508c5564ef0205112ac2ce16d204acaaea99866f84fcb59763845e5770c78ab98632a0a94456d54cdf0c5ae630cac95704faaea99de0af3bcf35a430c6f83d45cd5730cef5d4c917b0b095214223cc530c2f45bcc32dc17a5b97b2ec5641955dcaf30c147284af28c5794658cc313f27cbf18718655b0215e28c2b251cc096b2bcc3574e10b59c26a826c549867a86049f0c1ac258cae8444a95c435a66d7b163234142c095d384b33fc2b6549470a395e709561c2a985d43d942142b18b19362bc6045d40f2a395eac8c195358cc50c1a9a51d7b1c2619be05d4c35a4c51c204698ab0869468aeaac9692dc7a86285ac9c95d2b25f9c2509e62ba3020c32bd5d51c1ea057b8261b02b58b58c3146b98b996b302ae828c4f9fe2e65acc18af30d695342ea61aae0f530d5307f96254c4f82c2b58ba9627f9832ec28cb7136181284f30c5aba37aab9a50c91ea1ea55cb99b92845eaea32233a55c5797562c5ad73306b480f32846914a2f5bd1825d58130d593bd37)
(k 8 14 0x5583155730c09d152b38abaea13aac986648f554c534ff02ac598af18b55d595b419628a5598318618617230d8b54c0b12ac5f8af345b35b5670b398619d2ae61ab21fe186565672ae5d857859d5930c7f966629ce0ab15716213a688235572a65a9ea2a618f59c9d27e6891aa28ac88d2bc2c45a82b45aace9a9860af0bf5b42bc2bcbf59d45384e70a68af054ada534ac986b4992c8829ac19862ea182664baab22b2ae818261b020c51c29cab22b2ae8629750c108d2d4af16d2742d42bc9d2ea304b1515670d9b1e0c163cab0b130d5b0b3a723042bc6649d16d305591ea0af4e4e155ce75f41eac18c19fe15b2ae9c8c69822fa3fd692c454c16128d472b67faea1971ad2c5530b13fd63073947604bf0811923542cce713e15330cef0e706930c2bce11aa2ae39c2d22346a986ce8ab2755d19d0e118aa98ff0cbaae56cc19ce9c815ece98130cc156537)))))
(br 156
(br 117
(br 155
(k 9 14 0x1590792fce107ab3eac975182159605635bc304334a13bc2de285632fc2b667c2de368bd564e12bcc35dc18130d592ba0c158d6505e4a1624c2ab61de2b25fae618156c302adaca2cab98b9ab234634d5763c2e6ac8778aeb12ba8aea7e3665cd570ef3059b36c1a233e66aee0cd5dd5d1810d98c592a70acab197b19d16a3345e82f4bf5e4152668668bf384a156cff09317757434a284bf0a132e34d6f1970e15bd7756418a6d8c30ed2fc314d31a22ba5a8b98c78ba986508294cbb0218ac7975594595791ab0bf284b7aee66ab6798598c289e8db604bc82858918abaab62b6bd85e8baab6b98ba83cc6197eadaee27a302be869b1eab89e8bf17a3146daba1c22fe2b6cc86759f5dc2fa5f97f33ab98cb8bd5d45cc234b330418f24d930beb1e2f57306d11ad995e6285e9a6ac9ce05bac67086685dc8f314334d32eac78bfb120acb32709891cf5dc55cd5ac65f85fc5fcae98aac9910b72fe66b2e0db62455d971653842b2629971822d4e737c18a04bb566997a6d8499860f25b8c13bd53)
(k 9 14 0x7f85dc810b31867f8b688d3cccd0564952342e82bc509864098a16515225454c8b2c64fccd1825b8b69b6186186358618bb8cd58c6394231430cb32a62a618654ca936cbd16f08d63c334624b1a7e2a625c6253f2f417a62d9b18f54d5736c31eb28db3122dea98c797a5b85e5530b72a666d6f30c19a63c3353f36c5b854cb72da57454c8d3cc54c2b66d89363c54cb72f40bd3bd532de61ae615d2ca30d570f35bd7d34c0c55857f15317a0b554d616449f95b17f0f2628629822f5591a617a1a65aa7a17a17a69830c5f91a34cd16440d9b56628d35f45e9b6ab85f8d10b69a27a855c9f9a61a69e8598c32fc1a62cc8512e284db2f42b24682d45d3442442448713f36c2b2489532fcbd17d1b65dc305832b2ae98ab4834c1e4c54fc38433e70af20c32f4a1166166768c18cf93f29c5f49919f1162f4a10bd2faba98a5f82bc6997a2cc17e599da0a994eab8a11d15fc1765f96617ec78af315590ed0d32f42f43b4b33045082fa3688519d1e57f27e629b6b99ce1da2f462861ac616f2f5531a6061952628ed1c21c216a25cc32f42fe30c7992e166314bd3442f4d328c13b2940a54ec579c239c6d059457b825e55b2d56d0c315b18a33a529c210a10aad852b3a6891a0c356c27e63d5b4ec56d7715b5bca98c797d16eb197a1891b439c5e98a06d5e4d28408469a2b690a17a54cb18b1870ac218358d6d4eca93b4bf1630cfab658cc5873b061ce768a55b4166042a765497e768214a917d2da7398a05d2fa628514c52da7692e1da2c62765f9735b4a5142bf85b583025d8369469460cbf4fd631a605fb06b1aea1733069f96367cbd0d9ac61a22b65c81e4408da126548853156d051ac627e58c54c62d6334c8515b27e34c1a5752a4bd1752c218a34a5f8314976256305f84b98ab1ada3125e42fcc516d25d5b3b58f36d41))
(br 105
(br 122
(k 9 16 0xc39b65ec56d731b359c595570bd19d17ab98b6b261bf59d7b34eac9ce16533a9f86755b5ccb78a096928ab38b396f564f301b6c39bead8498db2f29f89aade2d22da9aaae0e719eab855ccf5ccbd8b48b49e6b7ab2cd85a49d04a97a2d4cf0cd0625694f4a10b75e450421c5b4d995eb496359c17a334b399d5a4bc9b6ad89e8db0b99e624c438b7126c388719e2bc6fb662de3cd8b59c33ca09ad58d4503cd6f5cc5cd450d119a2de5ead21c15a5630f35ed590b299e2ca09b2f4cf1f2b482d4274bd4f45785e89b564564870bd36ce755d8f0cd159614b99750b1a825a4b98b1b16b385d5593bc33a644cf31a169564b39650674bd5a4ef62c1b667af2ab836cbd19ac38186abad20ad36d870cf58cdf0bab3a19abc8c9ace33a5e49b1790dcace5a5b361c1895a59321c61c5e49b55c19a17acead2c58b38668bd5a417a59d6933d6363c1955a4870bd2d24d85b93530c10e197674c35cd592c6b7aa635a644ba84fcbd10eb38cd02ad8f18d6cd3d05ab0e31c43ace17a668625a315a6345a43e5a5322ab8c736d6d0b5066ada5e5571675ecc30bd0cead22d2c68334b761cbdace16d09d2f466ad219a2b58d1912ca33d5736c5b434ab49f20d59b6ab96f2f66184a8f935ac68c78956245ecb4aca9eb161912f45b4ba8c584ab1e678c392616e61a7a17a2dccd0cd2ea2ca9e8ab9652f2b681864e97a63863b5a6dac61860bd5a430d9d62cb98c7ada0bd66c254669866b56f2ea35ab182f4c8a7a3357b5655f)
(br 112
(k 9 14 0x17d59d570db2a6518619892ba9e826d8b059a7a342acb4a30259cc586855d4f4302af973564a10b185b98f186deace69541244282ce8234a0ac626cac8d6342ae90a09336c508af8911575f53d0a2a821456f5b91b95f49a8514c0afac68a08a29624d49159c5745e88d5640e228a31ec5a8216d5056359c282c59452ae6d85f91a11a37247ab20b1114549424295a2c62c6bc857d8156ca28599795b417ad694531a2ae619630ad6cc2345695e15adc8a15157d0afb5a6358116511a15e24cad17d2a65e8be88d16f2f58f62c57cad8688bd15f2cc6b0bd30cae8c79572b56d59c61c30eb29536cc6042da5e9cec782858b16d6cc5b4b2b1e58d5f0b186198f17b5958b57cb08afade0d9b0e5bd8f17a18f366d69b1604b1ace167316618a955d7d4f4b505bd652ae2b6c7b020abadeacb165e463d7b18f2a61e654c618bd97e3322fd8f17b1e6162c795e0591cf574a133d5908527e1fcdb5cc36ca9859d7363d8716116359462d7905b96a634ab8db5b4574ab96d16f675590acb8214230c684bd1522547715733d8157ccd)
(k 9 17 0x5cc21d5717a19e36c0db62d573bc79b1e18f5ccb70629ce2b6bd8b99650c11792b45a85e89d3346046698aaf86f4ad1bd1525e89d0e72d57d55c0df16aabafab79860c35bc36d5b0c897d2f46f8678bd3346446d9ceab9362be18616230d5737c31e669e65c82fad9ace62cb997b16756cb78cd31e5783bc5a4e70993145749a8752849d1620c555c950a13325749113a2ba5ecdf17b39c664aeafa6291a09d24cd1073aba0df5748d0c31e62ae6d826d5739c9d2e41162ce182ab96f1dc55c2ba3498a13555cbd942778af862869182ab8af8df59ce730cad0c309d39c13a234c308d2d20f2bd9ce3cc5898a5785ccad8c795eb482b46cd73326578c093619b57cb998613abeaae09d30cc78c89691bf59c5895ebd81268baae5bc674c88b48ae9a562c6759155c244638b7ad22a6519820c5ad2316b98cdafa5bd5727418b2ed5709d5bd7b30cef2f415eb79570d12c415e688b49732ae30255d5f30c30c8716f2ae2f655c16962cc35bd171931735bd532f4ef16e16954c37c57465cbd5a56f05e845942c58c098611a31e509362c46f97355ccf0588bd55c6055f36c6045bc1c15956f15ec5ad256c0b15bca32d2c78c7ace0cbade518cbad2b98b2973162bd9e666ab22be0c515a5c8b10b7ab20a92d2c799e668f915f1592de57d6515f55cc30b919a1573044e8cd1dc55c6285749d2e457cb499a509b66fac617d5645f58f0669875a4b7aa62a6b985e4db2faab85656917d060afaac9860a963c2ae548b55f4cf0cdaae2c655c66b1e6d9be0618de24c5b93a15e33c61afa31e54cb19672e655cdb3e431ead866ae615e2b22bd732fab7863cbe8b519a578cb17b5cd673cc2b62bd930564af64d670c518f2e44d8c789b1dea9b0e2b259d7306cc565bf2bc2b26f986b3af619163c644ad0aeae6ac82bcf92ba1b64d8b915d304274d15f415e4f57d13d63c3e4b12d55739d45)))
(br 115
(k 9 16 0xbe8db1fe18ab6aba0c11a27f8c506d9365cabe1567084e86091a1827683055f2f659cc55645640a126cf52e4274d1182384830b0a7e0e14fc9daf60e3b56b684f5ab3fc2d23d4db27ad989eaf61822ed5957c18a3845789d96ad981452353b1ead98af2ec67ace09b0c69875b4e113d1627fabe4ec61c61d7b2daae8644ccaceacb0619e1821e42b4b103c94e33d5909b36db355cb31670625695fd5b09a8811351da48ada0b5182b6b1a16ac082bab69822fa204c50b53d5690b49b66443869aace2043057d0913b53b57c1425c9364d4588c116a3846649b86d9595a4c556c5f45b4cd97d314314aeb122fa9a8366578795f4488b53856704b8a108b2b46d16209a89b2e46d1624e8708569da488ac9350da6dada2059d26a5f5ab1ab5744d57531417211e5f45095a9a84591a608be9350baab64096aafb3e0be9c26a4b6aba062ad21dac8ace65c306ba8c1982afab20468c51ad67514234bcb3e604609750ad5a55f03055f2b5b9159314204b515f17ed287fa6eadaf615a4d4708605690aead2bf8cd8d9a6abe98a13b57c57cd9995336b6876b2208b15d4ec5b49d31419e458b53857d6ac16ac881e4ed08d0cbab24098a0f270afacc85f4b50a115a7081e45f8b15f4b498a578bd86dabe2ce12e6d8b35b432e4eab260aae6185a49d0c8abe15d312afad255c2ac2ce5c9b6c3832267aaebf83b46db0ec1a7630ea28c899756553)
(br 155
(k 8 12 0x159026d5b3fc315593660c30db38583030661ade70833d6f2c662ab20f91c2c18609862fab1abe50b022fa3025ec62ca328460caf0c10c7384a12be6d89e860cc316936ccd6ccbeac62c61c2ad8598c18c0942d586b4a158d5f1830ab0a73065999a28d7b3fc58c0c558ca131c30662ad2acaca166199182ac9862b22fa604bf98619759430d7d58d5f06d9420e15fd590db06657f33ce12be1862859758d5355c19a54cac95615a15e2e4294a90792d53d0a917b2045d47788d564cd30c54cb48a9aae142ad8baabe2b65a46aca9b1ac1826c708ad19a50ac66d854c3855930c2cacd8548b19c2c19b6312678ff28cf5)
(k 9 15 0xb936ca983053b3e42e4ad16a30c1de9d9592da2a4cd0af15766cc78c48ad82dad58de2b6c1ace2b660d7f30d3b0b3986a986196262833a61ada28416619a6acc32858105097613d2ba2b44e9426d876986b18b3859cc35b430d590db58c2f2b19426583b46dac6153384768768ad058936274c51652a6529b63986d83d8db1fc5d96606686689d1da34b56358458ce9a533e4eab658cc34ec4ec7a820cff27a2c42c5630b127a6799613f2f63e4cb2ac162b183853b2ad530bf0a10cd2ce9d8284aba2ec386693e708709560b28a138461c8d156668575651969e9fe18f58c31e62d634f4cf2cc14a56d6d2ea2da55cc10c8aaeb18adb0217d58c35ab1aca604ad8c12844eb662acba865cc1b66b18b3ab626a60856ccd3fcc09962c627459cc12b69d85595b0cd2041c14f479294f530cb557c2da6cc2845b4e105b56936cf50509b69dabe5981066799759cd58d989d93a6b5792d25d4c68ed0d98f55b4c696ad5abe2ce33a61469d6d05aaf23124eabe17ebfb3ead86595f0a33d56f30c030d5f6acba89d32d6d16d2bc1724d8c30d590e33e6dabe7a86ccb68ed6ac146b68c51c2146768cf9896641b6708ed2dac38c356d3b60c13aa28b49830e159c0ad384bf1a2315870bf187634ed4ec6587689d0c72b4204b53d5530c310e31e196be946196146678c320c32c4d962166146595171fec38594385891792a4ad18a16a0b53849b15230e59cc55f4a10b50cb35a58abe2fa1fe1465f4c32944ec28c43996768618cb1a21365143b4c3314db16d0af344b125c5b4588a285694a27633ec1afa708b68ad0b9274284c536c314a295b30c15f5e431ea2ada5853b3b4bf58d41)))))
(br 159
(br 111
(br 115
(k 8 14 0x1b6b68c58ff11a31457c6241fe39abe07336c409364e8b694d315690d987f9822dab487fb02af96a2da314316392de98a6046ac3249b0609b662adab486045a9feaf85a9c2aeb061fec8987584b4af6316af86094759c3acbf23451c5f8b107591d5a462d4536c336a3aea6286d8b164c162a289e96a708384bf0aba8a575471764d855c2c49e88e97e36d5f5a41025aaea0bf234474628758ff2346b0b129ca398231e176b39750b10c559d711910b397eb6a8e176b4a8ad98345691750c7a3a16a7fad2af83fd1d28e1fe16aa3ada6082fd691360bf5a4245a516a1b64d98a08d3fc4dabe16a70abac196623a60421cbaada16a36c4f4b38db3d56915728e6089e91d57427a5d4b4850ab6c78b382bd570b162cb3b22a384289d12e10a4d84e8c121cdb514d3)
(k 9 15 0x16613658cdb0474b336d8f05d9aa1d64745c8758b3a3a628658855b4db60c15d4ec6696d60c599562ba0c12e256d8f58c4745344b863d4d2b45ed653fc62cb6aba0ad36d6360c314b68a30d2aba4746682b4731a10a36955d2c6b6b069d992062d572b41825156325c1aa33545172ad98963c09d354b295a7a9a61691ccd985b5693241cc56c56ccb16d2ca55855b027f9b32d4c584ecd506a8f25585593d3840ab234ff07b156302b2855aba7089d9aa3065c49f3340b5604b4a7616d2ac9d99a1568e97e598334ff0ff2c405299a7f966d987f9821c20ed2ec5a4db0ed1b659a765f8c88cb2ea2d26d863aba64ac61b35d438581029ac595d384b299a111335810c9474ab2c60b2ac6668669c21527a858c4399a385570b28b299ab18568cd3d56936cd357c60c2d2d98cbaea66ad2604aeabe0a70eb69ccd5942858958c518af82aecbabeb19a616357c3566687a98958d69146c19b609b57c1a6af983384ab0c0ac2366b48bdaca64cad82d56505dab62cd6916916919ab29750b31b6c0abec182a4608b52c43025996533428425d8d36d630a92f658460d652c65181b6b1acaae9fe9b858c518b19d62c65ab1e0ff58caf8b1b06658f52ca1b60a136cc513b0ad5b48e9920b19966d82eac7ac67f8648b3ac62cc624598b18c5312c19b6306624a34ec57c25cdb1a67a93a18f58caf8ab0c52ce9d96ab48b386cc2ed3b59cb319309d9c2b394634e0b692e6d99117ec787086595212e629feb1859c6d8b151c55821cdb0db2c436cab63cd351541))
(br 160
(k 8 13 0x1956cd730c934a6cc69b1e2e616d324284648c52f42fccb0c534d8f58c2e4d28bb1522fc1b661d6d2f2ad96f0d109d9732fce11a60d317e2a58f0628a92dac7ae66dac6a283845b8bd58cb09650b9b16306b187f95b5156d0e718f3858d2d460c36c2dc5fb06ad86498b11a34c9d34434cb514d19d664534d10b55b4c516d37a2d4c197a1022da6485e9722fe62d9f3064e9a231e1025b8d32d44ec58cad9961025a98ad290a0b73241656cce706db3e9d98a2f45d4b50b52c69782d4e708e98a19f2e64eada3bcc90c536d832ec3ccc1ade1e636c47461463da532a6756d32460c14d5ccdb14d3cc6753b74c5a8649966285b431eb1b7a6d97505199215b6f4db60c33e6756d4bcbd2a569)
(br 155
(k 8 12 0x3025c41822d58156c2d56116117f5746ccad8adaca050982cbacaae8c0b12b19b6d38639791812ba2ca574db17519a57436ce15ccb30a728c2cc574284a936c9366c2c2ba9811651521a6d995b0c55cc5e9520a9314274bd6042ca8e982b485ccabad216ead9610d32e6b299a6db1e1612cc2c26d95d0c7ac2ba8df862ac2574664c6975594cd5cc24d5b05745757531ad3aca5cc16ad3b02b19fe14d3126045c856cc49b65484e9a2325691a933e0db28470b02ae8b48c4a7a302b08b9981574b50cbaca5846055d19b0e12ca6454d2c2b996f08ead231e14ac08d2ae6b88ae8574b7604c79735955b334f3)
(br 115
(k 8 14 0xa28694b290a2ca5d96d5d434cc48315752fd8105f982cf8b2b0617e0b53143156d0b53858357417a6986098b5b458434a39a8a594c50d2ac2624a68304cc9616943cada4e8d2aba6d8b09651710b5584b28176b6b06adaea1a63144f557069aca2ca62982c082b65f9e627aab8a695b34cb9a8a09db06d28d09890e160cb68c196e1c2684c51925f8709834f431a26d8336d5d61c0e12d469aae1c2b085842f4ab9a6594b55d5911572e660c3454d0b314e2b62ccc50b698a2da5bae60ad9b6c79a62ae5c45ccb8ab62ae56cd367c56d7363c55c2755b65433e6886d9915cd4d6945b424cc504ab4aa6b064285ccc91822e65e8ab96105eac2b998a13b2fc49b460ad93a64832d5b1b65e8c114d315832ec2e65e85e8624bd2dcdb0b73042f46083055b36cd30c492a2e2cf98317a62b021bf33618a62cdeb0634da505e46297ec18c189d36d6d0db05b97a09d09356dbd2ca2d4c560d8957569)
(k 9 14 0x6689f0c8b16b6862aca2da594c109f1915b4a918b2ea16d584db16d2ca798cda762f23cc5c56d60d5d04eaba306594b50aeaca608c185b8a11deb297133415d675ad2ca39ec5adacc823aba926384648ca8a712628cc882a4c8a8a172585812ba3498905399ab29b62b65945e4a696151cb71611655d4a28b2aba0a90d65b8bf17921c234c5142669e66981ad8f0478a156ca90a92e22761422daadb1e408cb0b9965214659a2468c78cd2f42f466a221631662c6979830b9a3a7999a5b8284bd1733064bccd85c859942c493a0d226c4e8b19421525ccb6a3a4284e8d22e6508ba14230e9d81bd1d60cb98e60852ccbd2ca629b618a18a2ae5cca906295250850b223051d15b23a5e85741e4cd2ae2e8b99122e619a4759f2ba6255b322cd85e8c518f2e666aca08d08d0cb474b733415b2ba4699a5085b83348f234b50bf11e594d119f12611d63cb996536cc53ccd30b99613cc9d94d63d73322ca8a69953fc2cc51a766693d0d2ada2daae8c38cd0cd2554d60c28c5b4a695d60c5b4db0aeb065cd3b27c56c335950cd584322b98db061cf32a59f0a362d4d0ff276ae8535952f64fb362e61b35cc5cd83534cd8518b763c30ea68644cfb1eb1827cc8a9ab987797360c60cb9aba6d8b197333e336ae9910d28b52ba62861d5d5b477b069da3a18a30432eb98c193b1e6bd8c19de6696f13b575650b30c78bda9a595b3204cf85345e4628b563d6d0b319f284cd3cc62cb68a6b3ec18628c1ada2ec60ca6b4a67c66ac63bd2f32569)))))
(br 111
(br 160
(k 9 15 0xb78c389d1866d8569ad28e61cb79a616d18f36c1626d9ce31e679a60cab3abc96f2fe618bc8cf0b48f534cdb1864eca367d5b19717e17e3d56f05fb22c383d56f2c42fc5883d56f3bc31ec981d6c7996b78c99ceb6aea3262a42dac9aea0a92b45e4ba96d63cd30ba96d64c5b57f32e4e8b883bca75d58736d5307f825d6d2fa588509b634cf50518598d32c5170b13fc0ad1065187a8b134d910c5adaba99e0c51c25085485090a699b62a636cbf63c5fc2858716d25c2b66d85d95b5fc56cc396d69c2cd8f2fd3b58c2dec785f8b3142146cb99d1b32bc32658ca117d2d44e85a952658274c30c313a2edb30b52ccc99ce628a385489d162ce82bc5c99e39c6a84e8ad0cf534b163c2c439c7a90a2a4db0c7962be9a618f61c1561422fcdb61c64c70ca330e28e598c322c28ec995e0911525686da9a69b0a1da36c39db30db3660fe59b0e5bc33a5499964c34e9d9950b5152dcac6152674a69a6bc81a6688a92c463afa708558244ab0d1274469621462cc6194725c36cd30ff36633ea395e0db34c58cb116628ed68ff19eb188bb661a655869b262ccaf63c34c5d4ff15e30c73cc7b6608734c5184e986cf836c67b1eb1834db30d364d9d32c10e4284884b8c7922699622ea73c36cd315ec9834cb161ce70b1b0e9d82cd8719758c6985886119b5a466d872d432cb19872a5b95b567)
(br 115
(k 9 16 0x6889d13d5a57b564304469febd96d316046af64e85f4c391a608708812bdb316d02fdb315e46af65d862b2633d670359aa05d97ec88dface2ba9e91a1365886cc9e8c116246ada36626c3055917d36c5898a16a70aae05f56d62cd9aae2ce17e4d85a8d10d516a5f85f9c2c883544693a304b15ec314708db17d2c59351c1821476cd3d0c11225f82ccc15b48d1933841726d9364180b16cd670c151c4db3e1622e42c4c155c0ad97e4d93a17e5a82757d2d2234b10b12fa0b15f46b3057b05aa8e162ac82044395e2c57d3840bf162bd8bdb66b395b05f9022ba2342d226d5917b59c812ea4e8ab962be98a6185f8c79c21366d85082b56704db1eb6b323324e97530ec88b38c986daceb699730eb4aa61621221a24e86788d64d592a63322d4588d12ea16ab8aae09e85895909b36d9f15964d5b63d6906586cdbf336bd99756466c275b336c565930af326c78508b10913542b4588cf93a68b2210e51cb559c2c4468bd84da8e2b207f2e457ace5885ec9b56c0de4385d18d136136509b6142588688c116246aae4e83a81b5572b646830c8d136588d9826db31a2ab99321cb55f45f42ac6e5b359c2ad5b2a609b2d4b3857845b6626cb3b1e31e2bd5b1b354cb10428429425c8628ad26c2e43989b09b54c69d5b274db61cd3)
(k 8 14 0x63d3b0b33542c5531531874ecab0af3020d0af6b3a7661863d6302fabfac69d98a13a659b609704d9de2b466956c782c6508658b7b1e2e8b795e1bcb101656715ec79aa8b81eacd9635643e48e8b158c5495a56c38a518a915e19d2dacd8d6b78644b6b665bc56458ab616215a7a8af59d9f63c152c7aa667866cb3b023367a9860c359c67c61d533d426c25ccf9912c66687c8b39aa7a8224ad1972855309d1ea1aa2c4cd0de94256ab6c79b614233c284c31670a136c5d43498662816330c7536cf51620e151c678f523436c678cb026cdb2b4a10618cf55cb10c3234c11592b659d472de28e09633ea38d2ab8af1ea618619621f20892e469051c6090e7c8a38c8aae58cc3162508348b39572c67c9ea6d93a15722e4685085499e438ab0a92c455c55d1730c56c196588cfb72b382bccf10e1f22a4c319166d5751cb55f4d3)))
(k 9 17 0xaf2744f85a8798acae6428cb234d116e3461536acb195b2dc13a6297b16e7980793cc9da3a54cbb96e27d73040aee35658d7f30c4bcb7996054aee61881284cd03453b1424e89d8a9b0e63c61d73314db05b8284c7850ade5b893065d595bcc35cd530b52e624c316d7973054b1628c5399a2742a6ba95219a62ae67782a4af2fc2bc5e45e57318a37ade6185cc615535bc254af2dd470bda8e16916930cf5030d7d314af5bc2eaad95361c18a5782dca399a1864755918a5d56f0688d610a6297eb99e6142316778224709915cd571570ca8c52fd7361c2ae8e82851d25c326a995b5a434ac39935cc66b1e6d9a61694bc6443045f835966ac92f344344b513609d2e45742748536c274c12dc36c978469a20ce91a5f98b0812cc344b9274344ed17d1da1732fc8d3042cc6896ab68ab84e9a22dc214c116a12a2d4564d12bcd30a10b997e27abe9790aea7ac0830cb99532fd9125e5a9c20c0b16ac9772fe1fe12ec78c99b61b6bfab61bd2f657aae0b35fca9b0e1825c45f56d4bc5b4bf82edb355cc38c38c356ca997e2e2326604ab86197f56d7d09d54d7518715963c2da64d2f0cb96d2058f2baa985755b5fcbbad22b62baa98708bb8bb93a7f82347095ec787097b5fc2cc4998f17b5fc5798209d5f46945a5811763c97eac8bf8c3ba632661ce797f69cdb0bf1593fcbf87689763c6e57d5d573314e70ef0b53446985a82a6d68f21862d4d131434ca95b416a688b698a16a70838461ade1c2c79a65185a8a913a3b418754c5cd632a45e46456317328eb690a1425cd6f3840daad9732e20792156d2de62862839d6d0e7315531735bd752fc15216a5bcd1065ada628508a92de2d4e158d2f03cada34c2762e56d3b45b42a49d054b1e699a20d15b4a50850b195250821573085284a53842fea98a3ab658cc38429c21731ce34c850e115b2a466454ac62e64e94217373c9763cc536d41))))))))))))
(up (k 0 0 0x0)))))

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro c hl hr h0 e129 e130 hne hav
  exact useF (by decide) closedS (by simp [e129, e130]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
