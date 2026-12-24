import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1

-- The bitmask propagation checker adapts the Green14.W_3_15 certificate by Michael Siebert.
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


lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 279 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 279 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 279 s :=
  branch p h1 h2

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
lemma fact_zero {c : Nat → Bool} {v : Bool} : Fact 279 c v 0 0 := by
  intro x _ h
  simp [AtBit, Bit] at h
lemma not_goal {c : Nat → Bool}
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal 279 c := by
  rintro ⟨b, a, d, hd, hbd, hap⟩
  refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
  cases b <;> simp at ht <;> omega


def prescribed (c : Nat → Bool) (l : List (Nat × Bool)) : Prop :=
  ∀ p ∈ l, c p.1 = p.2

def mask (b : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | (p, v) :: rest => if v = b then Nat.lor (mask b rest) (Nat.shiftLeft 1 p) else mask b rest

theorem mask_fact {c : Nat → Bool} {l : List (Nat × Bool)} (hl : prescribed c l) (b : Bool) :
    Fact 279 c b 0 (mask b l) := by
  induction l with
  | nil => exact fact_zero
  | cons head tail ih =>
    obtain ⟨p, v⟩ := head
    have hTail : prescribed c tail := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    by_cases he : v = b
    · have hp : c p = b := (hl (p, v) (List.mem_cons_self ..)).trans he
      simpa only [mask, if_pos he] using fact_bit (ih hTail) hp
    · simpa only [mask, if_neg he] using ih hTail

theorem close_prescribed {c : Nat → Bool} {l : List (Nat × Bool)} (hl : prescribed c l)
    (hn : ¬ Goal 279 c) (hc : ClosedState 279 (mask true l, mask false l)) : False :=
  hc c hn (mask_fact hl true) (mask_fact hl false)

theorem opposite {x y : Bool} (h : x ≠ y) : y = !x := by
  cases x <;> cases y <;> simp_all


-- Each table entry is a cell number or two child indices.
private structure Lanes where
  count : Nat
  red : Nat
  blue : Nat

private def compact : Nat → Nat → (Nat × Nat) → Lanes
  | 0, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false => ⟨1, s.1, s.2⟩
  | g + 1, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false =>
      let off := Nat.shiftLeft 560 g
      let keep := low off
      let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
      let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
      ⟨Nat.add l.count r.count, joinBits (Nat.mul 560 l.count) l.red r.red,
        joinBits (Nat.mul 560 l.count) l.blue r.blue⟩

private lemma nonzero_mask {a i : Nat} (h : Bit a i) : Nat.beq a 0 = false := by
  cases e : Nat.beq a 0 with
  | false => rfl
  | true =>
    have hz := Nat.beq_eq.mp e
    simp [hz, Bit] at h

private lemma compact_cover {c : Nat → Bool} :
    ∀ (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → Bit a (560 * j) →
      Fact 279 c true j s.1 → Fact 279 c false j s.2 →
      ∃ k < (compact g a s).count, Fact 279 c true k (compact g a s).red ∧
        Fact 279 c false k (compact g a s).blue := by
  intro g
  induction g with
  | zero =>
    intro a s j hj ha hr hb
    rw [compact, nonzero_mask ha]
    exact ⟨j, by simpa using hj, hr, hb⟩
  | succ g ih =>
    intro a s j hj ha hr hb
    let off := Nat.shiftLeft 560 g
    let keep := low off
    let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
    let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
    have hoff : off = 560 * 2 ^ g := tiles_shift_eq g
    rw [compact, nonzero_mask ha]
    change ∃ k < l.count + r.count, Fact 279 c true k (joinBits (560*l.count) l.red r.red) ∧
      Fact 279 c false k (joinBits (560*l.count) l.blue r.blue)
    by_cases hleft : j < 2 ^ g
    · have ha' : Bit (Nat.land a keep) (560*j) := bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      obtain ⟨k,hk,hfr,hfb⟩ :=
        ih _ (Nat.land s.1 keep, Nat.land s.2 keep) j hleft ha' (fact_and_left hr) (fact_and_left hb)
      change k < l.count at hk
      refine ⟨k, by omega, ?_, ?_⟩
      · intro x hx h
        exact hfr x hx ((join_lo (by omega : 560*k+x < 560*l.count)).mp h)
      · intro x hx h
        exact hfb x hx ((join_lo (by omega : 560*k+x < 560*l.count)).mp h)
    · let j' := j - 2 ^ g
      have hj' : j' < 2 ^ g := by
        rw [Nat.pow_succ] at hj
        dsimp [j']
        omega
      have hshift (x : Nat) : 560*j' + x + off = 560*j + x := by
        dsimp [j']
        omega
      have ha' : Bit (Nat.shiftRight a off) (560*j') :=
        bit_down.mpr (by simpa only [Nat.add_zero] using (hshift 0).symm ▸ ha)
      have shiftFact {v : Bool} {m : Nat} (hf : Fact 279 c v j m) :
          Fact 279 c v j' (Nat.shiftRight m off) := by
        intro x hx h
        have hx' := bit_down.mp h
        change Bit m (560*j'+x+off) at hx'
        rw [hshift] at hx'
        exact hf x hx hx'
      obtain ⟨k,hk,hfr,hfb⟩ := ih _ (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off) j' hj' ha'
        (shiftFact hr) (shiftFact hb)
      change k < r.count at hk
      refine ⟨l.count+k, by omega, ?_, ?_⟩
      · intro x hx h
        have hc := (join_hi (by omega : 560*l.count ≤ 560*(l.count+k)+x)).mp h
        exact hfr x hx (by
          change Bit r.red (560*(l.count+k)+x-560*l.count) at hc
          rwa [show 560*(l.count+k)+x-560*l.count = 560*k+x by omega] at hc)
      · intro x hx h
        have hc := (join_hi (by omega : 560*l.count ≤ 560*(l.count+k)+x)).mp h
        exact hfb x hx (by
          change Bit r.blue (560*(l.count+k)+x-560*l.count) at hc
          rwa [show 560*(l.count+k)+x-560*l.count = 560*k+x by omega] at hc)

private def width (n : Nat) : Nat :=
  match Nat.ble n 1 with
  | true => 0
  | false => Nat.succ (Nat.log2 (Nat.sub n 1))

private lemma width_ge (n : Nat) : n ≤ 2 ^ width n := by
  by_cases hn : n ≤ 1
  · simpa [width, Nat.ble_eq.mpr hn] using hn
  · have hn' : Nat.ble n 1 = false := by
      cases h : Nat.ble n 1
      · rfl
      · exact False.elim (hn (Nat.ble_eq.mp h))
    have hlt := (Nat.log2_lt (n := n-1) (by omega)).mp (Nat.lt_succ_self (n-1).log2)
    simpa [width, hn'] using (show n ≤ 2 ^ ((n-1).log2+1) by omega)

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 560 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (560*j) := by
  refine bit_and.mpr ⟨?_, bit_low.mpr (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 560))⟩
  exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr
    (by simp [Bit] : Bit 1 0)

private def unresolved (a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (diffuse 9 (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 279 g j c s)
    (ha : Bit a (560 * j)) : Bit (unresolved a s) (560 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  unfold Bit
  rw [testBit_xor', show a.testBit (560 * j) = true from ha]
  cases eq : (diffuse 9 (Nat.land s.1 s.2)).testBit (560 * j) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x, hx, hb⟩ := (diffuse_bit 9 (Nat.land s.1 s.2) (560 * j)).mp eq
    obtain ⟨hr, hb⟩ := bit_and.mp hb
    have hlt : x < 279 := by
      by_contra! h
      exact hs.2.2.1 j x hj h (by omega) hr
    exact Bool.noConfusion ((hs.1 x hlt hr).symm.trans (hs.2.1 x hlt hb))

private def clipped (g : Nat) (r b : Nat) : Nat × Nat :=
  let M := tiles g (low 279)
  (Nat.land r M, Nat.land b M)

private lemma clip_sound {c : Nat → Bool} {g j r b : Nat}
    (hr : Fact 279 c true j r) (hb : Fact 279 c false j b) :
    StateOk 279 g j c (clipped g r b) := by
  have hM := tiles_bound g (low_lt_512 (by decide : 279 ≤ 279))
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

private def trail : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | fuel :: tail, g, a, s =>
    let t := advance (tiles g (low 279)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let u := active g' z.count
      trail tail (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 560 g')))
        (splitLanes g' (tiles g' (low 279)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal 279 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 279 g j c s → Bit a (560 * j) →
      trail rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    simp [trail] at h
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance (tiles g (low 279)) fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    let u := active g' z.count
    have ht : StateOk 279 g j c t := advance_sound (by decide) hj hn fuel s hs
    have ha' : Bit a' (560 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk (width_ge z.count)
    have hclip : StateOk 279 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
    obtain ⟨k', hk'', hbound, hst⟩ :=
      splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
        hclip.2.2.2.2.1 hclip.2.2.2.2.2
    have hact := active_step hk'' (active_bit hk' hk)
    rw [← tiles_shift_eq] at hact
    change (match Nat.beq a' 0 with | true => true | false => _) = true at h
    rw [nonzero_mask ha'] at h
    exact ih _ _ _ _ hbound hst hact h

private def rejectFast (g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail [3, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast g h code s = true) : ClosedState 279 s := by
  intro c hn fr fb
  obtain ⟨hz, htrail⟩ := Bool.and_eq_true_iff.mp hchk
  let z := collect (h + 1) code s
  have hsize : z.size ≤ 2 ^ g := by
    have hshift : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hz
    simpa [Nat.shiftLeft_eq] using hshift
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover (by decide : 279 ≤ 279) (h+1) code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ g := lt_of_lt_of_le hj hsize
  exact trail_sound hn [3, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

private def readCell (table : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, _, bits => (0, bits)
  | fuel + 1, node, bits =>
    let entry := (table >>> (21 * node)) &&& 2097151
    if entry.testBit 20 then
      (entry &&& 511, bits)
    else
      let child := (entry >>> (if bits.testBit 0 then 10 else 0)) &&& 1023
      readCell table fuel child (bits >>> 1)

-- Reconstruct the branch code used by the kernel-checked propagation test.
private def unpack (table : Nat) : Nat → Nat → Nat × Nat × Nat
  | 0, bits => (0, 0, bits)
  | height + 1, bits =>
    if bits.testBit 0 then
      let (cell, next) := readCell table 24 0 (bits >>> 1)
      let (left, leftLen, afterLeft) := unpack table height next
      let (right, rightLen, rest) := unpack table height afterLeft
      (1 ||| (cell <<< 1) ||| (left <<< 10) ||| (right <<< (10 + leftLen)),
        10 + leftLen + rightLen, rest)
    else
      (0, 1, bits >>> 1)

private def cellTable : Nat := 0x1000e580010400050f9be47d1f1800271f07be001dd0001f800099ec7ae000207a9e98000e1e879cf6bcd000e13caf21ee78e000c0789e1800174001a0efbbd000c23baee1e076e0011700046800631d875cecbac769d58004bc00188e9ba50002d80013c0002a0000c739cd800829cc72ce7b94741c9800749c871e0006e719c58005c1c470e0016a709c13a2e01d46fe00157000a937ade400286001d90007a372dc40036cdbb6d0004936ada1ba6ccddb65000af8003d9b06be000e10004c8000f400066001f3000fd352d41aa69cd5b4d00031800799a468cd2b4500044342d01ac67cd6b3c6b99d362ce1be66e0013f0007f332cc40019a001b3000cd32aca19664ccbb25000fc8007f19063e0004d0001a31ac618e62e00160629898003b400248c3b0c621858002c98460e001e5000da302c040011cbfafd0009c2fabe400304bdaf460979322bc4002b6001625d9758005240010e000845c9712e6b81745be000a7000752dab640035a001f5001002d2b44000b0b3acd000dc2cab216a58e000a8589612d6b016e57cbbabc6695d8001cc000e0adab5000a22b2ac4002dcabaad0004f8002e15454e0018a549512aaa84000be000010000f8000414c52ca6a9500111292a4400442002025194528ea2400094a1a85000fb8008340001200005001138008613c4ec9ea75001162729c13e4dc9fa6c501352829a14e4ce0019e4c9318001f1304be000f24b92d8005392c4aca7a550005a8005c92849e00189000248007192448e000684892124a904001908fa3c4991d8006c4003308da35000572328c400282001a3000228007891444e001be4491122a8811643c8ba1c4710d252864002fa001c1000e88008740007483a0d0000e20a824003fe0002e409018000b1003fc819fc420fd800180fc3ec849f4428f98002fc001607b9ec3e0f580063c001c4799e5000bd8004c0f03bc789dc3d0ed8006ec000d4759d5000eb8006a8e839c749cd000771ca724000ae001da388e18001e8e037e00110378dd800328dc36c719b50006180033c003006b9ac360d51b26a0ec34c859a4570d180036c0028e000370010819a6640035c659950003a800140c831c6498c338c5800478c430c6798500055800290c02fe00175000d4800200bc2ec5e9742f8b91825c40039e002290010416a5a4003d4599642d8b18007a0b02be001cc2b8ad800390ac2ae000ba2a8a98002f4001345394c2a0a580019c0008451945000ea142504001144f93d000b613a4e4000da00082268998002589825c4d92c2909516e4a400226000f1000f88001189023c4891d000f08007b08c22c469150003c1124409221e00176218858005740015841905000bc8003e0801fc408fc2107d80059c00122000761e879800670781dc3d8ed0006380064400144398e41d0710ea3807c1bc498dd0006f8004f4001b8358d41b06980001c0001e0000a198658008a86418c338c5000150c2304004482f8bd000f70ba2e4000620020f001030b22c05a15c2d8ad000d00aa2a400388298a5000d30a2284003482789d000c98003a04c12c268941a0498005340032e001190002a80006400004218850000d80008c00426000160f83d8008583c0ec1f874100390821c40042a002040d83506e1a0440ce000fc0c83108a180460bc2385d000b48002d82c0ac16854120298003ec000fe001bc0982504e124001aa0010e0882104610400296000d20781d03e0e4002b200133000e48001901805e00053000ef8000901404c0a824058110320801a03e00195000bf01a0600e02e001870004a8002800801c0480c028050360202800c3680434001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x400000030200100000000000000000000000000000000, 0x49401e00000000000000000000000000000000) ∧
    ClosedState 279 (0x30200104000000000000000000000000000000, 0x400000049401e00000000000000000000000000000000) ∧
    ClosedState 279 (0x30200140200000000000000000000000000000, 0x400000049401e04000000000000000000000000000000) ∧
    ClosedState 279 (0x130200140000000000000000000000000000000, 0x400000049401e04200000000000000000000000000000) :=
⟨(br 126
(br 162
(br 139
(br 110
(br 135
(pk 8 18 0x5ba5c7844cc9e2e8b5bc5d78ccb6623c89d99c365d933a1e4b33e22ae2785c764b120947c51e6a84770cb143095f764a545638b4765b2a90f92c42366a5167110071f97c4ca435ff317c5a3b04f889ece33d3807c9c4bd9f08c3f7f127ca1f0b8d3b75984b386d5383532ba762dd9fbcb3234d8ce577f69643c02d399660fa342f0b33e4290fca44a76a94a070be3c826fb3aa46d0a17108db95a61fd)
(pk 9 29 0x132764cb3a65e65f42cecd86c48fda513fe33a69e7deca368f8cfba5eb818242f03acfa679a590b698dc9251429baf3cd1e869366598b8ca963a3366ab13ec78b4668617f6ae4de2656ff5e66adfc2dd358b7689a63e44fed3cccff42edf2eb3e0758ea14f19fe93e64209f477e9b276850efccf3b32cd34f18cf1485259355c36d4be699285c1f6484b32349b9e2c16908d5de1759a488527be6f1b0da596ea2be10b6c36242fa5a642e67dbe21ca1e7ce225f73fa6108fad96610e6d0083a66aa4be760696c24cd862eb7e4e432124e59b6c781acbc172d166b6cf9be2d7f83e2d05ff6dc38910aac7cb32d6fa642e67d3350b44316081c55c5bc1672def9a88e8977e886e3fecc674b0959f1ae5105a166ca22e369be42235b8766d664b8520e91be256559c16f0b23b79b396d05aa361737c93cc9f0bb49aa8526b110a4d7821b98e30dd268593524b6171b8b4f17496fb67fa288bfb36476034999618b544d4dff35799ccf9bfa4e1bf7c499f2e275037d18dfc4a7a29b0079b3fd8eb143096c4514d96533e3e0f8d9749e4b11478bc868f4521f1))
(br 135
(pk 9 35 0x428c3e346ccc8da961d7a1c8a1d34a6101e17c877f9622717d160e10e8b5528f989f8525532217994bcbfe8aeaeaedaa12f9a7336664998af326115c158e19918ce242f5bb3fc78cc70b0b9bcd33f59a1857fa5882a7eef37b76f34309236e14eff19ac57327d160efd039c41bfa672aa084a9d1f07542d5039be4833dbb9786efff1c44267d47eb29f6488c994b329137a1ee84c868145f011744e5fb40546b9799f0ec029844df30275732e17eacc1244f338b745390ef3118e267c25fe42aba9b53f45d893297a519d24d24fd8a7833636a01e7fa1ea26a8aa72b83a1781caaf3f108446ce6b9087c4239969926550acad297cfba47622ed03eed08e1bc4ce4f451c544da592badcb4b13783ed4b74b08ddaca672bf3817253532cc8d87ce7d7349d2a68c7650899175dfa11aba3b3fe11d8803148ace1d96885828ce2f6625f8932de358600918f)
(pk 9 28 0x1a96cfaff3b43e2db1acc2aad99d725712a288c429d4985dc295c4a8f5ca74885cd4670b885729d1f1b53ccbc8669224a86abccbcceed1da4b32f549768623355798d63ba0f88b7d0c2e93354ec12149d0bd9b784443ab2492229f9f6ccbb3b45add966b72f905bb37916337d5cb38a00ace198e8a0d65e21915b1672725e0a291bdb3f656efed6ed945a862ea0b199f74110685e572de9b1d528a983dbe995899c2e86d4362de9b768f59ba1cae6cadd3c00e1d8d17c1c07734fa9e6febb23aff34c8c5a6a8a7db116c89f754ed1bf8e769979ab7446dd80b36aa61e9a26980cb3a2f32f8a362c6120e9da21e72489f10f87b9b39bf0c46d5d203cb75719d2c8766551976206a65da3b5a44a7101612acc6e486da647e9245c95696319c84675ba78a2456ed46311495b05ccec65cac969be6af5fe93c3eb9d929f614b35b2685c4233b58f2564c366a4b43c8d33a64f38f2b83a6d4345119a62fcf16453cbae4131e6392a74fd0f0ec1caa497f99f18d1e5b6a0e93a57220dc78bc1f4b1d98653a153a4bc9e820d2b895badf10a298fcc635f162c7a4b1114318da875d202c428aed18c5dd2368a8633bb6e3f1)))
(br 121
(br 143
(pk 8 25 0x3bcd4ac1adf4e93d1cdb65090addf0ca56e82f2ebcc07b3f119b6ec7043c3216ff0da0db90bf8d274942c16985e120d43c27b3218b90fa10977ae13aa0695c2f60f1756e6b4a525426d95fe6843a79664b3fdaae8a50c27c732a1b1c27f13916e0e5bb2c24cbaa4394a9d2494e1c2e9d5f1e727761ac63b54ac355c2b7f8d8afe22ed4a25c315d744a40b0fd36956e4fb11ab752978b1d8c09948ea3923fcd32594dc56855b91)
(br 151
(pk 8 20 0x18e7265da51e6729665e2ec32ec1792ec453dd896cb1e63b349e1b51259ac524bc5baf3633cccd01a2a651c3935db8d514b25f512a857b14a97ccd60b03db9154da5433cd8c8e8f8b20acd1645a5a55248b79a4a3bfb22bbd956e99513625eefd0b07c522d8c4e6f0ae278785a2f229b0e7bcd5949e0e6f9f6535a4caedd21c8a36cbc15df48765e92858b5178e59f898f0c36caef4b2b3e81cae6a0d6ea899a6b0ad3c5363d3)
(pk 9 30 0x10a1701c136edd91a4b2fa741c892b12b719b76fed0dc05b7456575cc0a5562125fd29ac62c0df13c7290472177f687d0c2dd80b7db3510955b2bc5ac13adde2d522048b87d72852ebc4a54e99792caae4821d60f2b2085c3f27334a60fa4fdb0af628f29b514fc487b5488b78b47b64f1cb14ca4597c37b37888e8780f2a9fe6aa24a597b28aa5f73ae962db3eb2e8b2ec072ec78444adcb8b1ce7c213541a15385e56017e26578a9c53cc7c12723b3622c6c4824e4aadbb2941a8f78ac49622072d14a41b3109976ec371b04c9d3215944a571db4c42b94e83e73de58accc779912fadca2d61a9b518b1084516536a85f2b252a6dbe70d92b44b33b920ac3ed4b7f372f4a4ba7f8e2055cacccf99a6f4ca494cb7a24a0fb2cb8a24517c44b493fd6e2267dba8b358844a65fe84a6a2ddb650e0701f165d9e32f9971b115986d9f2c4bb6ef89e2ba0bf6f17f459923553f76303e66a585e52be8358727cd9415991cde450e4ae97de208f873cb42a549f16909976ec25eac93bc7344f2e6b160ae5223d983ec9c917e68b43e1c997942b6a6c4a4d873e66b51a74f)))
(br 109
(br 159
(pk 9 21 0x45209f6ecd166e1b9ca4a3c9382f8eef3651cc78c216613f6c5737df0a1c70969b5a5827fb1ac65f27066052b9b2d33943ccba381bbefec6ab591c250ad36952cafddb6c924795105645d243e6b6577942d92292caf540e755de96db3577f11c44ed2aac5bb8e65fec1a0f8acc709e0a5e63b7f65ed2b3e0d92272af699b37c3e82c65b884961f6ab76b8cdf25a5e259b37d5598c1f9389714a9109acae3704ff609515273cd6385f3739f2fa08b8442e054a9376a886098e25665704e98db7d1c121cc55994c952b0c83e4495d2842af1f16258d6db1058dbdd509970c8e2226ec7cdcca534c9b2dd2779a6aa0aab2f8afa51c626e3e36052b9ac7306d4293b6d75a6dd9b95c1aa92581445fdadd80b69a5497915558ded84bfb2a4dc5905142482cbb2a546cbf0f31)
(br 135
(pk 9 33 0x1d94332ca6f0c9b6f8850aa96550b544f1ac2eba78d95de724c919970bc76a9cc0313b6c329b5ddd8882b37d7a04b3e9805b7e5e8614a36fffce52c4b36814665f0920dccb107d2cec5f7f855ea846c2e190b65c8a3225911ae7566ddc3c13a1ecf8da6ab2852cba993921c15172c36a70701c4e710bb3243ef6506e86a2716730e5bcd61c45ca167ce58db766b0915a5b7da61a28a64e499b708c3d5c43d7595e65f4288719a8a856e0d2bee89e8a1252b7fd66072e927349dd7ac168c2d36e87ae718f1ff2a1099caea123572854a81b0c8f39f2fa550a82dff363385c48bad6152558fa59fda4f6fd137fdbc873a0061d989fa636d55c928894af8ce1e6de946708664ae5293d0c932ad525e45a233a6a143b0f9b1774a1b450d5bc588f3305f0e0bc592ba69d10f2c13ed31b0f16f8d734d601ae84bca42b380d2486dea21f64435f21cd629a6e8f5ebae30fb26742cba73e4b360e03adc9d358dafae61d2e6825293c7cb76530e6c72e398f0f92f541cc45a6a59ab047ae05514931a0659b7995753a355b2df6b5710f5f76e9)
(br 151
(br 160
(pk 8 21 0x9789f61ced25e37b69bcc85f3b50b4caae48d65d4b35b99725ee8c5992f1d9756e991276c790497a7a29043b1f212ce191cb8f1d33052a3fe67cd6d2a14998f32e415cd1f249d42e9041ea14f6c250b017151cc74b20e99fda488e713a3b3173392dc04d6929ece01d348ea111e14324f15894718ec42920d54ac8b9aa4ed2f6c038e1c9564bda6d2bfb20c331d8cd3bb2ce14954f21c521c913e3e89e68a07456b75eb88742d0c5f39761f4871a3864c62fa4d998e1dc29c802a704b3510e61bfb5b91d718ac9b868150b0e54cc69790b1c98ea663ccd48029e59a59b)
(pk 9 27 0x2fa084834db1c43c75f28bb4870b24ff7662ffff8667121f990f4a515736c3265e1b990bfa5157aef301e5d539bc9f076dc32f0142ced60b0fb96a136dacb3879452ab747ee96686ff25887ca88532254d6938e63c3c330487bfcb3caa709c63c31f7793c1f4b4780e65a9cd958ba2e86dc1678a7f95c638fb68bbf6c79b1d75f6cbe245cf1f749213a7800ae8ab79895cbc43c14752f03a1382f23664a731ff2b8ae3624c74f31f74c7ebdb731c76ce64fa3a8a196989526888a5f2b9fee593c260c3c63c9b30da4ff643d2c36a18502582765e6183d94576ce384969ae9dadc7c718e8e6e135b7fd896cbc9932fe5a89fd942dacb74900997a8b4d0b2160937489679a09d4aa143d9f14e66341d36c0a71548a2024d5987c85c3c42f32b954678ea1650e265e2465a168780552e5a5e0be1b06dc92963b74c3218063ce48a866727876865f5088725ae51d53885cb0390f6f0048276538c9b20c2933246da1db9c84f4c9c84e032c9ff47))
(pk 9 34 0x2888ae5c2b470139a9901623894741bc94300d1d091da6e921a1de9a4ed29fe0dd74f8fcbca44594a648e0122d78ee149496edf71805a49749af2e7f904875c6d34284f98e0f8add9b5a4ff4284bbc76d32a910276f0c1e20f42b1dffe6d1594ce7c05e509edc142884856ff8c1a12093640580d0a13e5391e6474e53232f6f0889f8c1a4185255aae580c45734751e768ef4b4d71deb87191d9906f040372e414fa15734a9fff2476d3a24ca18c99424cfa587cd9adba158365665e1215999da8f926abfcae2f5cdae66b12be685cded3390d6968f6a8ad6e3e4a44bce395a503e392132fba0acd8e5aa63365bb35b77483e1c91cdb4d2a09f2b75bb359972a8ccd2ae1241b136c3cca471c86ebc2e672c86c7d1e65d56947fdbb6e9ad9f32871af33a6e6f0ba3cd66c99f217252ad52bb4add6ecc74482a2389fea1694dec72b9976ecc64b6a91cd94a87fbd3c2285e93864a6c782ef0f9b19fd310a3c7279e5510b95cd6d2a1d980fb188e165563b4a3947b74961b8ffa8a6492992e8e5e5d71a75462848d2921ca7864da983edd6711cec83660de195c92d6178b))))
(br 112
(br 125
(pk 8 23 0x1449ed70ace86d4f57132e65b3494109eda6c071b9a5da6ec7cd292d5431c95c0362258d829664b211109e6d1c13324301e6d0074866e9b32cd7476d885d09516d651586eb1351d81496531b619c988369e471ed38a7ee0752710a88af945d4f599678d6ecbb0979cbffc5d5ee032ed0b4c80ed41d5493c7ccd61c13bfb05d3c65b68aef34de690e86f120e5601ce4ba2ba71bd1c57496ecdecaa26d27fa54e35478624d984bb450e396354e01b1df)
(pk 9 37 0x2cc598e77c476f694d9246e172160b39733623a792d8715bcb85d2532250c8369e4b0b924674725d9ca9164c12767685e1bb9e2c8b1cee84b25e199cefb9d32850dc2e0e8aced379084f098b16839ab85c2f0dc424164b07c5613bad46a4137aa455994c1282c376efb83e8a3b487cc8addca20a7f78f30ad1cd9e80facc72a7be452b0ccf48bf3656ec311ca6d549c968a1bd382bdf22d9ad29be7ad559a1d1249a4d497c5b543bcab324909be7a6f53b9d32f76b22c8bf7075de6f1ac3223dd1cde46a1b28f48c093748d2f4c99c4d53114610ca46cf8323e179253ccb83e5a55354e56626a981f126d2c1f119558b4a6368d1b43994cec2326e2dd2346391f1dc308d3915a4322d1b45d8b16555b8731584b0e7683aa74ca18e77c257486402dd66a4b4d4e03d32e76f31))
(br 106
(br 119
(pk 8 22 0x25ef14cb549e2b17e2fdd8e159aea8ec313619fd50d3b4593fe521bd359bc4482b21ebc13bb778963fcb235b74aa7997897f974c8891a36dda6adc97d3a3e6349d1fd85ea1ce6997a5e0be1c1fd527cbe0fa3437a6255e22d91723e3d1ba70633a36edc5aef33ede61cdea76ad10340ab3452f96f166352f694ff0cf49e3872153324634aadac9787cdfba09d4cf14ad13c4997fa8d38b992eddf)
(pk 9 31 0x65167bb12cdf8bb7119fe850dd45291a52d8eb773c3068823ed56a1b662f7769be254cbe433908bb31ca1a89be96854a45298a9834df6a6f89364375728aec5bb1d4ced2234efa49da6c86e651f4a445ee5297c726c769e8a609869386e4c965aa223e5cc3cdf3604a9aec256f9e8ff012187ca51b776122213b54c4be04ef9c8ed66f886b2aca7f8ed0a0bd5cc44f8084e36ace48db2912c882712c3a9ced06a8a997cdf390d918f74cf71c9685d16bb50d663d25b4dbb15c8f7433bdc5d1ff14dc5a36c3a153aa2b377b7c2f2588c66ddade2915be138846dee635a87dde0d6992c2566560cd39548f532cbe29543c31d51087a5a1f174db4acdce22d377b4a5daddbb6f252cbc6f8131567aa6929eec7c1a6f2ed44cbc3145dbb4a214728373512c805a51c5f5c1f25958a6fb4df734829d498ec5a2136437475a67f9a5e22bc6e1c65ed539ad31c44a4d4751621c3e39172e36fae802fff37c3f241f6f3a369492cbd6ecb07224de9f13adb7686d531741f9d02b54978371d0f22968d6963905b6f42d280a6778b1c8bbe3109698f541fba16bb40d65e788ad76176ed236aa74f))
(br 85
(pk 8 30 0x229697e2d50cad8e15869ee371ae99bc379118d2d8e0d310af7d3f18d7d8d3dd749e19f312e93d5cf7b3694921a293d8e87b1a5f7f9be6fa594a0e994ba4f353d29fdcbed316acc662272450731dda25b761b85da6a72941d45038aeed230c643d8e1a57432b5d872f11235d2856128ae74c81cbb2f88d2a22cbc31ab94a9769d0fa7b5039fed265e66acd32e75cdee23b7)
(br 97
(br 135
(pk 7 25 0x3cd79bb4729fa9c96466687c922f6914c3e021cb4d08d39c3c0d49d8e0bdda661989087b56976838b8dadb8d43a06a16575f1a95872416ca215099c5612926500a1679a2b6a1b8d8ed1f05ea6a70e52c7683f8882ca10bd4d4f143951652eacc568a927f81dbca134e7bb1ab4954245638b4addacd25874e9bd727f91)
(pk 9 38 0xe449b3c6a4cb85c762b0e59d27be287c4646f9c9a97617cac70723714840288ececbe278b290bdf4765093fcda6ca6e6701a4e6d5e1b9be66669c8025d4069b33db807f18a35e71a96871496f174956a06abcd51cdee732e32068ad97b4a7a37cac2b3ddd8d43757b7cf111cad6e6d952c453635ca1722a341a1bb4a9357b9d4c04db872a61919cacf1769370d3a3df0ddcf164914a216009d71ca64bcbbf10f4024bcd52a07d22b20bdf0c8a6a90de2adda573997d10f504a25121e5f3a347828569df5c4cbb76c5267c963fe1b884dfde274f3af45050ffe664b3643777b2a8b7612366f9482e008d8f4ceb749b1c2f1259c2e03695320f79a688b40319df650ddcf6625e1b81abe215099c8d5986ea5de4606aedf10b3e272418a3503df3c45dbb0c8ddefa59e27fcf13ebe512cac936641ef0dccbd2969738f88e238d464f49d333552d6edd84ae5443dca1f5991))
(pk 9 32 0x2f17e08ba392f53805bf93abe87b1d323591fb9aa627f6cbc8a725090e4aa4c7c8d1ac62ae3b1eed67a5ba783fde2b91ccbd9c02b5363cc7f28913c6436312fabd3aa2ca5d975662a8c885ee3d63f88416339ac393e936af7492fb9da41a5727597a6e3d2ecf747220bc6e07304c5f3e41668d5265cff0c49f140ad30e6cdbb06976120b6289fe2b34935814ae8e13e6c8c8247ef0c728394f7391cffe45279e8db23db9de47220e43e9ecbc188caf9660d264db1a4697cbb32f1191c38a7a4888327aef636f02f0cb195d0f038baa71caa46ea5532e7ff88c6248219051485eef2d3c4144f0e7c64c63169b525440e7d718bc41dc7348d5a4ff49d8cbb33e668de6cfae878c6ba923102c50729e961ad8ccfa1edd9f5c178920abb2f0198bb778d98c6a75f0ce19e0ca8ec824316a917fc482de45a564bcc2bf8a2e646f1bfc5d182413829b04ff633a0a789e9221451b0311d8b4adb8c657451b25b5264854ab7bcc2e2135498684fc1ef47df))))))))
(br 167
(br 151
(br 165
(pk 8 34 0x25b9cae67ffd13e280f494f0d38d71a2a7e335b94a519da3d26560fb15ccb0787f675f7cd0e7ad74b16696e5a58aec8a327d8f01a728a4de4c31751fbb34a0ec030dbb3fd983b39055a65719cd17ae8e326597177768c2a94dd668f73e234ff838d524f5cce7fe8b4cd8589bc3278ad6673eddf8873e7f0dd628b4bb5b872ed47b76d3369f5fe923d1ff59828158ecb282d399fa5d8ff9b52a76a7b6b9bc43273e9bacd8c13db6643286d48a9241b31c8145dd29159797686ef31ea439b722b524976b741354c93f4d6c2fc522b18f4cd16834ed5499c32394336f38ba85479768673e9521bfc8bd6009fc7ff2c8a710fff24c77d720897ae9b28adfecc698e31fd0cd9b9aa4d79c325896c5d8a9e1d87f88d4f496985edfc93667682cfae8a72f153)
(br 171
(pk 7 25 0x1c46d92d280e23bcd1ea54a58f50c9549a9f6090ca7373ec5104ed3c538592a56195911c729bab47fd62fec27948a6c61cbd988f293a32ea2a43bd36ac7ed27d0b73a29aa54567d825f590fd6cb319cb6fbe66a5331a5e698ed948182167ab2f3694ff5681d245d4d9451c6035fae2c7368ffb9c9337861a197051db7)
(br 180
(pk 8 26 0x1b63caac71d9d19f5ca6416a114e296c8b0723fe8fae53638b4965dac482cfa4b5696c3ed32ea13664ca3899b1949321a4caf9f4da7d5f2b11c3ebae97feb0e2d29496416f127ac542711f6647fc760767bc45ab3452dac4a6a1630a63fcc98c8e65d150afa3d5ccbecf26652ed052f8b6a29fe2b7d0691ee8d7197c537892c82ce2723eb97d3778c31b695004b37d72cce4b66ae64ed8f15a524aaf9f476e5e950fe840ae3eb5cb9730571e72e393a9f6b56b7527cbe3439c57564bf0fdb045187c43e278a591f5259ad8475f2b19c76a9c71667199c4314fa3795b185615afcc9bb41286cd4c536a15a783f2903)
(pk 9 35 0xda15bc5bc76d3057e31e788bc9647cc966f1518edbf639e219632ce28143e591bced3891e9e3b7ccd3f50b0bbf454892ab3642f25acc218a1fb664dfc21ce369bcd0b6ed67042b3d209da3fe9e797e87470f8a3f19488595b50aedc8a4f25efa21548e285411fe82dbfa843ef33542d32a61be52866d355f94f9c459f6080cedd27f9978643895bad3209d325f17c519cb9db96850cc13ea599f1643293afc968a73482c425f0fdcb1ff3c7a720e21dcc8f4e4ff20b694cbd3f33e3f69f73c023fe0375f9876214e47b055a4167de5d734aa792b04be183c059b5fdfd7599a05569fe1f83d4f2fdc68620f34603dcbd2769562432fe90192c7ed678b4bb1ff949f415ca45b0472192f826cca34339f0e50c6cc593c0627a35a64b158bc5193d4c821ca94f45f3eb905885a5258ef3d1c952f8a70f9d9c69b37d5b))))
(br 165
(br 139
(pk 8 28 0x699c815e2b15697695356d37886f250c396fe6ff2546698c1e3eabe498c47719f1b565b7b2fb4a3696da8fa861a440375c5697da500fd5980d1fd67f52af8e19f40a32743a78bedfe29760e7eb2f22bead90b57b18190d1d0f0ce52a44cf2fb504435f4cb93f4ee2177240e72e65e8a179f5d6e1cb1f9c4065d177c43b00b2f2d8b73f428e8e49c95e92a30644686d4eba7cb10fd9ad2305b261b1c5db30ba9f14876e3f648855ad9e7f40d7d2dac4e7dd6b363a29c802233695a44bb431cacfe31e7cb3ae394c9fc054b0cbe6357815d14af5cb15b6ed3f33e4376926cc2f699b6eb16a297658f88fb0c8843998c6a30b4e51aff0cbc469963451c9326267e7)
(br 143
(pk 5 18 0x21f89747fd8e0d694ff9e9232c323168e2f773a656e65e4f)
(br 121
(pk 7 32 0x162fa32f00c9b145963663ffccb1468025607759d644aa107bad7cfacb8ba0a2ee5376fb665d676e6a3fd4c05253f5b6414ca8c53f12ddd704ec69d75494a5f03b76b728d7714fba51db4cb9a4815291cf9ec05d9b1c762eb3e65e32f5b8148b76f328c65e055bfd176db0b23754803a6ef354945a985d8be2c61edcf671e2e8ba99498a9e24fbb1ce452c3)
(pk 9 32 0x255bb1e641e7f3b0fef606e79974afd21e53387fc72e6ca9577946461d464561747f656caa66403158e293a6648b4ca9977c7933ee627ecbe34114c991fe2340a7f93e55bbc7f2160b64294bffff9e1cf87ed954a15730ca547f6724e53858ceaf67b3e1b2af29aeb3dde46eec14e091a518dc0af775c36467822f3ae38d25de57e7a1677b7370ba034a94732009fc5df73fff3c73fcb3ae67dcd33ca71e42c85a961fd8a105a55ba99066432f777a6eaffac63282fb2f8aca7f1cb65f24f66d05eff19a2d67f56e02b1ce455996ecf78f1697653225781b24d1bffc83de233db2a3d329e0dd326cb29762d02888519c9978b4995d2ed2b150c54e7883d7193c5a5da3ca6ef20b9227e9431b322fb813e48e367b7637029ece6fd7b8b4bb45633f65f18160bf9c734ce6a62d2ec49e181ced2e97c665d8b54665e193771ec7318c75e0515af3e22f8d05ee9927b50750c8ac1d4755ab8c416715881c2f299ed1f0c87bb082cc55e1a051159976634cbdc9fe242c4ac10ccc8729f02f4f9489eff01a82d33243fcdc7fc6d32eceaf0fe0aeb0fe9244a324c7acdeee7788b4bb35d3))))
(br 159
(pk 8 26 0x2dcb9a2c1ce1e084a4a57e91645c11c9b239f476edd7f186cc10523cba65cbf663e35b9fff525665f02ae32386fa64dcf431cae71ff42c012347116893dbbe9f449aa284566764018b1f165d3ecf6ccbcbb3fc20cdc378b01673e097b28d32d335c3824b38a50c922b6cc3a14bb63779d72b19642ded25aa993ffcbfd25b7602d0b6982f1ba65de6a127b28c565d3fde5d715f1875f39209e80f956c42c309fe65fa9b8f47c59af03991ccaba2382fd698e4d55e32214bb14795625d47ad91c320df1)
(br 161
(pk 8 30 0x4f0fb299fa6cbffd0a3651e524f94cb27ecb768f1ff03789f58c058ffef06fa47a9b8e8c992a4059d1c9dbc0a7b1bee3108ed8e0169637b1c9605451142b19f58e3d61d71eee49a8f17d031be494d6e7b8627c596e0cb191d1e29618063f2a4397c6d2534f6c0cda3b25ff5719fff942f819ee78348187e929bb0e5de794de6050ca2dd62b5099e4285a662b2731fb405bbd71bc49ece1b2ef63d30424dfa9974389e3925e235b987998b353a1c8bcc2207569da0d7f927acb8fc42efd630073239190e37dca2ddf4e7bcfa76ab40aca4f31865de8b79a65a547ac56e6ad385bf)
(br 160
(pk 8 28 0x5d3da797c5aeb2988d1d372496d2c3da7b4d272ed989e5d1227e93ec29f7763d98906dcce6c9247c1f8624c1cf13e6432789c8ce3e9c99cfb42f0c1ed30e4852a5b0e5344db8c2acf69f0c205599330a3da4888f3e19ce6dc6d495b8ba9650a9f2574df8728f238b69e2dc11185e9b94d3227f8a54becf0ca1afda89567b387d050a41d24ca39875b3ae23af9f5741a6b1467e7)
(br 166
(br 123
(pk 7 16 0x392c51e2d1194cc41f698eecc4b1d96e1843bfa0ed6cbb33997699bd6693041698862de491f7796e5467238b7aa249dfd4aca4991ddfc11594a0332e6319ecc72768145d8a1ca582f4704a6ed4a7e26ae5)
(pk 9 30 0x11f27921f8ec92967ec8444926cc92aac1ba5e02cd92530da64d20818e4ce6abf071c75ab1c887699649a1122fd2cacd0cce8f239da066a1fb64e7926e67cd2d9ebc4b71340382951ff3d0b20f392b529926ece5998c60f33da8d43a599aa8c6378e99e2b65b9cf9ef15899799efccf189647667ccf950ac43b9f0fca9b983a41d519d066ff441faa93396532859aa84b3b9c9248beb139a38caca70e2d9070e7d1c61fbcb929a91c9cfb78373b30e7a5981654dfbc51ed925074c316a1f050c7aa6718b5620b6abf378fe1fb8cf1229be098ccf25e624b0c4f133569a8f55d476aca0b1d0fe2746073536dcc1f3b2b12d92f1f89794e6e3c6fc564729814b2364f4eccf415f8e4c69bfd0727a3b0fcc3f89da3f966643994966105c785d8fd6dc452838ac5defe392e2cbc0359beb82eacbe5216c10c5296fe2b0e8663ba10e41d76c90063b67c1b712f29b4cde864ae796d29e7851ce6efe96f37854a400a7d90fe148592d58ecbf0b01d6dffe39e152f1674c5b4ac10c6fc31390f4beed39ad5ef11d1892bcb146d41beaf54533897f3206f2b04eb88742e5))
(pk 8 22 0x7c63d3e8ff9e78a787c7c67299bf1f5d19b26f4167bc4a67696e3203c5d53262264843e95698fe3fef1435892f36997be30fca647f2e1f4e29f2900a39c39c9be7b6d280f2efd3b4c43eb31070e7f2ffc46f3d2fd6c7d3941598acdff18593127ccbd8cfb291e2de8e1d9bd044b94bc4f8d1d3deccf23a1efc65b4aac4ed7894fffc72ce51d9917fffe0a1c96d3c983df5c9930e59fffce6190c57e9915a55e6c39a36780f3a1d05c78fff47dfc99d28e5f973fea9e639e7)))))))
(br 122
(br 165
(br 143
(pk 3 4 0x451cb1d3c6303)
(br 105
(pk 6 32 0xf3825d814aab73b55a5183ad4ad7dcf2096c733747fd32545a3fbebfbfff1a9c476cc8dd95e77db00d9f1ae67c97bb19b241ef256166f650bd0dd653)
(pk 9 31 0x4efd5881c748294a519dadd5cc3b391287f338ecae33a96183b3902febaf7d24d4da1c9630d6df1e39d7a615cae3d9446019bf6ead32e5f33e92d24f93d623aadd9d0caac63809ac0567df007fb219ca4e1dab83fbdfdb209ec9edf4746f6caac1a28cecae397db7f687712b4be1ec04aabdb0040b5494a32fba556d28020ab17f6fb69393d1bf4d328cda65cbed41ffeb4751da1bedb4a6d27bb4b18f2dcedeb1edf48c5c5bada5566e8688d0cbe06a95a51c61dbb56e33c1cfbf0a55b698d22f9c4e8cc7861c737df77b2fd7589eed11ca88663db8150b01e4a59721cfcb68f58975cee58b1c7039cbaf7d954c216ce14c0c2e4f35e975a6472e723d0d5c4cc10b9b2859ad371cb9dcf8977d52ef37e4efb62d1196c2d9059b68614f6dce6bdf33e557e23016d463fd2e95c1aeb355f658a0cbe999ec70d4cb2fd335a50edb4de86ef2ecd4f65b73bac56b729a29ae2fc06dfa55a49efed716956e36cc815de77f514fd914da83b92529fb26a2b694a66ba7e231f4ecb16b2933e6e2d2fdbc8ab715beafc038fe0294c0d295bfd2c98e71350b9dbed98f274dc5a29b377c49957d118d36a6d7f77e2d3377472ec79d8c63f7)))
(br 139
(pk 7 27 0x19e67d42031eee50ffab8825f77cd52667f79a6486666a7e06c3ec4d202eb3496f4e035b085e95392fea4dbb0cb995e28e7f9ca7359359ede7d2320b48fee742e5128211fb7e80b5ba188da66aca9333daebc6eb380d1d351dbad0f499ed05de8f6f84a1b9cb7e67263)
(br 140
(pk 6 23 0xce3eaea38d383f3a8a4ee380f42ca33c98b64feb0e2d4a76f166180e7a9530f24950ff3ccf4aa9f9c4f1169b2beb3ebcaf4932c5d4461f56ac4ed1131964f7de4a818d7)
(br 110
(pk 8 33 0x827ba5251446eb298840860a4bad3dbc57a7112d9f4fbdf8e4f358b40a930b85e4747b74979bd621f9b6993d824ce6f509a9daca3d19bac3f29c3cb6e58cfa609dea70fc7f7c6b26e3eca225b4b7387afb9e2396dce31d6e9ed89497b969982e71235ca8e9cfd67d2dd3904f43707d2cd2b92d99a171ec93db3fdc19ddfa4b2cf3d88453a736c149863df98473daf)
(pk 9 31 0x37cd4f68f110fa0620916aa7632be7b7c96a721ef7226bcf028cd6e8e3df3da4068f654d31d9c1163e711822575399c8f9f140319a3c24ce6b3d2998e1ecef7d6c3b66842fb81f4d09a46bbe7b4f1cb33e97d53c2c632c93d4e12df351f0579e6f8f79d5a4d778ecce4feb19d4e18f491dd1f5bf0f0fbac9ede23f3df42b4ea28876327a175e23c7a635888b0e172b67942b2e70293c4f3b579bc694f1db9cdefada7b03e5b112b31b1a76b0e17109ed9e4f9cb8fee7030f59e48f6ca6aef1296dce1f0af7fcc08e563356b5a3ca7ee67fd1c42dfbb3e4bcdba679d80cce6f35c05ebcf3222175a099ece8ec7094987cdf11ef24f9cdedd47a9d9562231f5fe94e18a7492b79742dcb508d732e7b12b9cde35af1bc842bca2844ad60134a6bcba3a65d95deaff743b9)))))
(br 117
(br 151
(br 160
(pk 9 28 0xf6050e613d991af463fe33676fe0e85e5995a3a158cefed6f37cf26e765bfcd1aeed32105d999e32ece0159eccac934d166cf0c932b59d0f4ea641d2585fa50ad7ced0712fbda653a17a6f4e17c2f53ab47fd329b8e382a510c1d4c0bb9f2985e252fa57dc490c96b8d321c79e67b50d12f0cba550d2f672f8842f234d5e2556dd836846720867c399b7056e86ce247182776f9a922104e7bdc9617b4fd08771d992c8d4f6c6b9e0955692214cf38529ed9d9edfdce3395b64b30ae0ad84179b3a6a153a254a8e34933da926429933d7ccf26fb82354d25f59d32d28e9aa94cfe712f1c6e70b904428ea752471b9c4aaac565f4c9ff0850e842941c2f1aab94d0d9f2dc572bb305eb65091a4d16a74be1fa650566fa5b0d8a13572854a84ab4d2aab15d724d2e6429299face47b515f48941a5b78a782e937394d0b63)
(pk 9 29 0xbcfc30e43e8ad0e09c9040b474cd592081f78d7c47f1088797d421947819961fbebbd144a21758e4f19d33935bc6f0acd496532f8ec429343f14bc590ac1e5204f8cc8de4bc94ba30ba3c7f7ba29351d2ca8432fa379761a93109a8df0f4c99dd72a4369b72080cce3d20b2351d2f9a8ec9687965297b3ac870a955cf38f715bbc9f32c332a2ea6f0fd24ce592cdee4adeb9cb8ec330a94883a4e4952ff5894548d90d0ba4d1d2b450fced298ec03e877d7ba523932d25d67f1083f789bc42519969a209a95a7b6e5e72e948e5d6b32ab474763fe2126ba3397ce096062989499b2390ae2e921db965deb8c1dc16728df5d6059ef3c170f37c5ffe0a5b2b8e34c85dcbe0ae36ac9f0a582173a369596f678ce90e3aaea1c91fe26690e0902c827fc1dbdc99066e8a49e7a5421dbdcb73d388285beab56e534d3a32789b29451580b0fd2a9df3))
(br 143
(pk 8 32 0x9ba181f2c0595ece06f593cd33a4d1da65261a95f790e52439215add7442b5519ac119d5b8149e73e9935c1129cfd521d98cf59abe18b7955d21a8c9aeb199ede66b170730d267b493590c94324f8f041b8c2edc62b671cced499163ca3cf111073d3487292520a9d27d3859c372d0a9d779ae7abc9a6ecacd6935a137032e85cd49a7b56860f3ed2ce3ca331edc32eb35bbf3c6e2bc340a1f9b203234327b1ff5b843c10ddaaa71aa699d15670b376410dd3105e6726b494a9a7556c0d6a96d373395e2eb70bc374c9eda66ba10fe67c1269aa2e674ca9cc633a5803cf8a69d31099ed916dac6bdeeb79a4f386ac13954a747b93ee348153a2e19429a45efecd22703885e6990682ef693699ac9ef7f1)
(br 97
(pk 0 0 0x0)
(br 123
(pk 7 22 0x34cefaf05e2789da843bd53eb79e37233b64b91b80c15b3b53c5d7497b1cbe9d16d333a6ed6af0bc1ae4de2febc55a5781bcd2476b33eb38774e33e9a4cd4843b2767da8ebcd37699269a35ca10dcecbce2cd47b75c06955b16cde8e934ce6c9a92d66ad69bcc2529ef21ec7350bbea2cd6af78e9)
(br 177
(pk 0 0 0x0)
(br 161
(pk 5 13 0x19ff5ee7b353fd424a9aa84ac6cc5a2bc58d528f)
(br 192
(pk 5 19 0x208be45dfa50b37a8f4c942d323f9aab5cfaa678fd4237f88d71c6b893ef34a4427b)
(pk 9 32 0x788f7167d839e76990ed2f24d49f484d55199e9ae709532e5f1c9db4225c794d1d492573c4b1d5a190dc75c39b056e23160bd08d710845cb36552f609d535649bb2bfa52fb8f722355ee473ce7c3253ef274b710e6b16f16878773dde4e96825ed0b63814a63f96e32e3fd2c0bf581d1c9776e67f3ccfc70ae1e12ce97c48c6ebad78fb91632996a7d45804170e4a104f1766eb15c11aea452ce8928516966ab56ecb322ef3bc6e1104fd4795584a013d95caad2e4ad9527b1ec125b8b114abffc59cf61fdc056594699294ad0d1086e9b05cb1c41c44884cf639bbc454fba5817f97d502f9e323d9321796cd63b4ddab04964bd278e3558c3772d0b2dc74d59d73d38352bea9fe76974bb47a499ac72db586e3dc58e5d60100534420e7dc4b66191ee3af11ddc805c49597d72f16a2c1ff566225f2ec9d116a0bae9f444cc82f346b8c285856ae53568729a7d8f22db25b8d9fbbb1649dd52163cff22d37b7286e450dbaf857f443d6566b92e9767fa6ad817928b76a851ff234ae1275e5566fadfcbe530ce7bc7dc45e78688bcf4bd3314a16f))))))))
(br 112
(br 177
(br 101
(pk 6 20 0x22f48d597171c8d7510073d87539894a3525e2125974567b6999aa7194349ddeb937abd2a57)
(br 123
(pk 8 23 0x6b514aacde2351f10934a3322ddacdfa27b1092c9aba3537d2a922126c5acc97ba16e2b4510c5b5b91da2b804cfa1401bf92554f6c9a7b5cfd1bf5a50eb95983a325fa4b787b6eb7d268a55f405884967f11a993d03e6d5984ee8252f0f5bcf14b15f7c57fa83a4bf5c6fa1f3b084d4b97b510fe6295d534f783d3785c3f69517a5f5457e07dd0eae7fa70ed7eb8a6524d4dd190cb5749df173a76f0245eddb32fccc065c5156631a2412ce89e87a8e8c5e6a958a29a9ad247f5cacd9f20f78768bd25c83a6a33f16531aa5b4a8affc4e4bfaf)
(pk 8 28 0x1f50cc54c49d9f66453b99bf262cdf21003a40199a91ae50a649a85bf00316d6006295bacf6003be7d49ccfacf52884f629a58db5fe355229c38b1883a72678c4fe691ff540118acca63f87c2e8add69a72fc02fd456ed38c87ff1a67f1da9c56f34deccf63d9e698aa5ba19a20c62d45a914243ea76f24afde65192c8332214fdba1f549b26a0ff58ac8a62d50ff4e6f951e8171ee92b8844b2992f7c6d5667b4105e9c3224ace184320bc1bf349b5bc18acd05967055253a3e24588d8a30ed3d29901884d9fa0e8ac93d66a3f802d66f28c3372364979af39be3b24dcbadce5c92f01a4c6ba2b9f32d2a191ebccd7bc197fb7eef75bcc565d2bb49ed37af)))
(br 187
(pk 9 31 0x1beca2536989964904b295c958beed25bba328de79e67818a60312cc9ecf72e3456512a2de79faa22f3f9cca18fba480d0de67b49c8cdf15f3fbc1f6fa79a5cf7581cba2d5c5ce62ddb2bbdee062ba51e7bdda6a6298295d326b7c6dd1ad3d0446889eefb91bf156cf7af2bc22f3cf2dae51618e993c3ee741bf3ddbecf579e845a43d94fc425a242fbcd6438a35a948b22626fb4c3084d31ca78dc91642109ed6c2d83ab4ed7586544f652b3dbe53254ae1f3d9178fb904f61cb4c2a16952681425728a178aeeb8f63e6b6510a79d67a27d7a5e162ae1729d135b29ed42930f9d707f4815710acd625aa21459161f313cc630cbf1de274b547b5b32c428b390f3688e4aed275c2f5f9af3ca2455e696f9e9d9be2cc34c89e3e936a892d510ed2a153ee48b233487f2995370313facd2b63748f9c78e51c91194c5d7355ec8b35c8b73df86223de5bb3dde0350785d0c46533dbac569bb76bc43d2ef0fb9c44f4294b79bdcc6bca2dee9959707f7c6b995d72b82f9e69888cabde22dbc4f43123f74b)
(br 182
(pk 9 27 0x1e3e6a5f1391967f062b2399e245bf69af69da51ae8501b49be3e2cbae17f4e7101a6484f3109be62b9508d75f80e4d9478dfd784cdf8d71125e8aa91e9bd96a10fb561742ae4ebb4b58edec2e995fac43d9c9fd5ad2aba96f37434501e5311690fe99455756b21fd6501c12bcdf3f895df37883a5d195d2f582de63d031af9e2e6f6d28fef2eaf2c94f9e031f8db6953084e628a4f39a3eb96608e23aa848672bf2e95dffe35c3f7599669b92dbcfbc334c79c316f8ece6a9c421f9ec53165eceb8874283a28623e2cc7c725567b4f2febd9f1618a0827eabc31ef6533435f3c6faabf14a9f46b9942e5759e79bbe27b6f8cbe2b623938effaca7b08ad92b9e0ff8a582483e25a1e5c3f9b93767c171f5b698a68bbe2be7ab462679124e460255ebaa2804595cc1cb9a5aa5a5fa2583ecf7472af18bf7)
(br 159
(pk 0 0 0x0)
(br 164
(pk 7 21 0x3e93cdfb30fef61ba2de6171ec7c961fc4abc42d3354f79e7d7df5494c44cb33442fa8b436ab3c3fbffd3265882ded5ecf10df92c24e4a908df92dbb08b584b3cd582621c9e8d2cc827efa0b0c7544f7d71e8e634a1cf7ce25134af6b367885a6953ad736ad2ad30fef9a58269872f61fa092c24a37987c42af38df8f61fbae7ff0f6b69bb3e4c1fe9)
(br 192
(pk 8 25 0x139bf7ca659911e39e7a2333e287f5b1cffd0c64cf15d174e5ce6990b047cfa411f4f14c6d8cd07312d83e9ead4759e63488e5ce827977344ff8fbc920fe629e0be7ea80eed3a1cb337c177887bea629a0b10b93f4efa91124eb64dde24165b168e53c51c513f74653167aa514aee7412dead113ebc6a81ce5ffeaf430b7c0ff4faf348611787f5d49a85aa5741921fd46656fcc893adf397134bbe39788888d0c2ffeca3e6121f07344622e9fc307946f32d95c243ee72d1bea31c92f096f25df87679ccf3fa1496213d95d74ca3e6237bc3e126b8394f7897e242ac9e297ebc446010ff94f635d0ecc825669cc97e96016ca4b8a0fee9aa5fd16e8d778f43872a33bc3f376f897a459df8653710aa4249788c7fdba2b4111e7b9)
(pk 9 33 0xb908e9a55f1a6edf16c44534f189cbf78ed51c9364bfa96524ab4735b83b6fc93be6cb2b0e493f94673689c4939e572fcb3758acf65b39a76f7924885cd6ca413fbc486bf169acb617f7bad2adf78b3cd934d9e7f3d9ab96cc0a1c910fa9f716fab85bb8d4868efd66caef27adc459737e6e59b4cf6fa316aa1b3cd965dd87f8345e69a61b85c7f2ccf602da6395bab39aba86e21cd9416c3a6e2547442ca853560fff83f6adaba514505a492a2bdf10cc9a61fefd9e9977bae111ca18d715a6ed310b2a3adf42bc4eba58ba3928703b295c56f1413ae24429ace6846b933ffc7d04a2f79b7e177c69b8ac25e693924bcd924e0884a2d6a12fe65a53ae1f8b0c43e7b1cb2c4f69b3ccbd78230dbe7a778e30f4df4f41685a092685a5299252c9224eb8264c938b24a8fd0cdb3d53c48e9)))))))
(br 102
(br 177
(br 173
(pk 3 3 0xe48c8bbeef)
(br 143
(pk 5 23 0x539c958ec9a7f81d66ef42b7c2bc72ea789f44a356a55e6cf0ca199aaf)
(br 123
(pk 7 30 0x24ed734fd42175c9bc561cea87cc5ba35c394b2fd75665fefbac39330c5e6cb8bf14b04e5ef9ad6699398b12da85d4a72137b54d99522eb46ab570f8e41d45804067f916a7ad1688d66320c68a2d4cdd36cd6c483de3fc76530d716c710e2315ce4d972dde78cff6afd0fa09058f66b1d2af)
(pk 9 30 0x571cf9a439c74cdfae5441c98c51331672ecf5cc0742c0a6d6974ae41d01e6f18ef8729631ce499a2b967b4b4a762f6d15a64bc059ecaa99379731d98a348a6d863322122c27391d97d0c4692f7cfb6df56a2a9c969b9b6d527c21e0ae471118d70e2438e020c5a573271aed551799adbecf7f8bf31694dd072f62711c5bffc1cbdea9bfa45398af98e1d94686739e6fb799e968a240120b25ed33d9fecf15f7496a92b37dbaa32bf4fa18e9452f93e214abade7de516a26a9c2e1f6fab50a1a85c1d7d310f99ad3d218a352af30d654af44955cc57d216332e7d732592a71df1cc5896f9a216992f79bbcef3167a4ced4c993774d78013dae55ed317b1cd19baba690129c59327b578eb0b37d1a29c5fa5ff99a5e34dcbf17368f6ff3797edf1de78ddfaa34fc7b2b7798f0dd6232ecd59707dbe65cbe95109ecd64fa9d45e6d3453fc566f6e84afecc5319))))
(br 182
(br 110
(pk 8 33 0x7d7ff863270dc2e4b75acc8244fa9e7fbd8cb41ef12da847759465f387cefa127c86eb9df0a4c8f662fff0ba294c9e3bf3198f47b5fae4073d3fccd352587cebb2a850aef5b3bc0c6baf29f3c0730f9e1f356577ae6a13aedf474d60ea9f487bbf2d8e2de432dbf5e2c93778df415988cb275c3767bd85c628a5327d38fc4df1cb6108bb4c622bb1d2c31531681d03c5916d413d6413d0b6166991acc6b22cff7)
(pk 9 35 0x6929c3e099b9278a4bc1f3daab3dffb06e176975c76bf8b01b2abcde0f7939892e2dffeca8a5357884de65a54063b5fe797fde22cd9f7679aff435dfe6a30e8b1fe9f42d7332c8a2d42cff32e9d42aff715a63de69bf33527623dcf4587d270dc42d31c5872e99e2e7b168ec8b096a69932c7760308a2efc35e6405fdc0f161f108e23b69a5526dd99a995fd39a5bc226b5e6957bdee44dfdd0b0f94f7c6687dfec602d591784b77eebf3bc89271f996033795cf635dbb660b2b36332e4d9e0319888d7779bdbbce49abfcc69fa22933da8c7d6fa2cc4ef035f8079eca3a9966f0fde6af53bffc423d3db75ce49d988c32659e6a33657383a073aef3452b7bd5fd6007824a60e6ffebb4beef3509a5c388addbccc66686e2f0973423321fffa258f9f43e426947ebf2fcd5ee2d0ab9651e9bcff32c06ef5b3e9965f1dabccd39a1f86e6cacc7a1737b3cd48b679aefafcbf9315d6c659aeeb16f9dacbf7780d661eb297e07a4b6af4f))
(pk 9 32 0x93cdecbeca35ccb94ab627c56f907bc8be716e88572b32edd6d006b4a3433cca528cda21c42c76ec3e8aad32f7e2d97e96d22b5899756910d2d686ef79abac4da7beec6bc76fab4f47db2b1e94a8af72fa1874519190c25a62d414a87cbe5fe344f8a2b0897dcb42c426b0fb2a54563d3afd675fb81d5ae76edba10efa746ba2cc40f98b7d5148ab2955a232b4a29f7ef71e97c646928c568a8b3103b7d5ab1cf1a646bcdf67a88318693ae9721d1cf0d45bb65d2510862eb44bf8c43314ab4a8ccff72c74c8b28d0ab91f19ed5861f7c6e77790e8bde29043eb6af376798c77d3c454c09417aa036ed26820bd2f4e95864765f3ae0110ead5fb3c6b0b8155a5f6d3d937a25f8c48dde18a9856f7c703a6b1587dee4df3c6244010fef8022fdff985b32e128749d2d42cd601ed27656052988c1798839910ac040ad2ee69846b5d07c5b2a01a24957ae4c25d4ad8807d68560bc3a658b63e5d588b4f7e5c0d09c733ccb0f90e5e7d04641f679ae5f019a3a6c72f92c2f6785cb6e7bf8b063aa2584ab65d6f88b7716ef34efc0612c10ae74bfa219b922c6dbfaf63)))
(br 159
(pk 0 0 0x0)
(br 119
(pk 0 0 0x0)
(br 182
(pk 8 34 0x678033103e62952ed625f25e1bafc2e3381a5403bf5098802710f8ea1701e53f4df6a01918639749d71726222a95fb78b2d32637df40aca74685598fe72fff658b36749f8b9de610749b2a975bc59cbe23069d77388c585d01efad8de421cf8194dd6233fc627d6f5892bde20f1fc425d967e2b8dcef33532f3c7eb99c96f33fcb26a72ef3aecf7b0063f9c9e8723f33c6222df2e59e3f89423a5569fe1fb75d67ffef9e6b66f8c5043767ac5e6eb2fab40a7eccfe216fffc5c06b3cfef1b302e7f3d45bd8da0dd20719d4e9c3befce516933d9fed35f0d324f)
(br 101
(pk 6 24 0x93b47a85884536add0f6cc0a7f94a18e3862be9514c7285acc9794afb45cf0cfb4eaf49da66f278bb1945)
(br 161
(pk 5 16 0x1f73c32eb6e9a90fc4f18a9914d469b9b2ef159eda64f)
(br 87
(pk 5 19 0x3129e90c62d664bcdae71aa2ef9e2326ff781c31a73d9760e7c774be78958727a4f)
(br 72
(pk 6 20 0x588533119bacbb2f863de7d76886887e21458ec0e5f2edbaeb570fe5f5131cec0367a2ca55132eef25ea621df146fcbb6ebacde12b395255a966330d324f0c79c7a2d)
(br 113
(pk 7 28 0x28805d64107f82a5b99cf8db8b24e7669a10cef883a66e6f8fa542e216b98c433bed43bef1aa2f9c33a939c82d59e3ff944e4ff018edde9780b072a57f6424a887561b7f4991639008c4ff24e2862a30cbc42eb151b9699f43f4e4f)
(pk 9 39 0xfa1e85d3a02b1ca98bf41f3b1b28a121f42dbada3b6c40fa4d5e6638a93176ac42f0ff143d6f59904728ae590580b4a9fe3159efa49ab768883be9553924843176acd273e8936552097b22b550c597633cd4db1465cf0c599547f14aff2b81feb747201fe8171c7d7fdc63fec5d62e3f629f472323db52ec727f3c6056fe9fa1e854abfb19b7516a736c07a64d4aed2b10e575d62d21bb4cfacdb43ee79ed0b016dd7c74442929d3ec5b4aa4d466190c628b4ba996fc9dce6f07f539c99ab37581cde7685e5da2bcc5a9973892c74c3f7e0c7e9da9519bcd0a6b58a8974da34c53d2a4b43fd161e38d3f5973ec90e77cfa42d34c9ab9d9ea3083d53de3fced6aa6544287e989c9bf7192f1dbde7da909ccd0387c58f8a8b743eb8bbe2872d476b2eeb007fa17804bb87661904b686f392d2290b4ee476badba2c6fc6ba54427bb35ca52570ca7823571c73fd5257fa513d09d5a45a722b2e379687ad431ef29c6445a29eb32b)))))))))))))))
(br 114
(br 140
(br 162
(br 103
(pk 8 24 0xd54422a559b84a64afaa4cd6698fa741f251ac1ff54f0948cde7a82f954c94d0b3589e4a234e89ede3b2107ed55e69e9d29bad8e8625af13c2aa7faf90955e6a22534379119c8a51687745143e6a395f04ab8dec70dcaeeb3ad4c95861f2152bce22152f93af31b4a88a3885d139ef0d9361fa704a3eef7d3d5bc9e0304a9e57d52640677eaa854e7790ef28bc2095ceab0a73918066abf6455d306f2a69d989ebf69cd6384adefb44e71d9bc52b510e1cd30f8f1a15a9622a5138a3dd6471f84bd44954e031a9da15e4e4c42e9e64eaa1fa14954287e5a937985b5e368606a38abce0dfbc25f3a033a36a49ce4efd53d)
(br 109
(pk 8 29 0xdeaf254516c8e6280b22c9c99123fd7c8a0edcda6074ec55b3589b3584f3897612d32b99759e585a641bc9dfd8cbe18e2052ec0e3655c997f8eda65c624746d6651d9ada6364439d506ecb8ba393fc41ee5ede1c59f0e29eb31bc0e974d885a724361bb4cd6b3355fe9d473d037c9e652a2106f5ecafec12766b22ecc6b473d338b87c7f95c23950c3daf33b747fac50f0fcd8856667c9e68cca1be400d953c7e65eb309efff3118a86c39865192034ab4c3e8b0e332338da39e7870ab0d449447219c87d948624aedd1574a52a65bfea8bb6221e72551f87255221b432306cf7c80bc5551769c21c1cd19148d62f3ea2e97c8e8a22238f31)
(pk 8 31 0xd61b2a8acc86ca539f83a1f2141c25abacbeb3699bcc4cbcbb1ab5628a7ea35dfcaf51f21e67a23171b699bcd5de31e7176644459bfd8c926ab18f2c71a4302f6a24c31b513d0f6cc033687dab1e47cc8de1a18a3f77c5ce0f9ce7be4b1a732f0c50c8c0fc3f51af7914deef1e8ecb31265d8c7946a9dfeaa1b0f33d5163a2f887dde236994ccbd3218c780d12c6036a3f1cfe69f87e6b12abc37379aa3d7aa2897bc879b6fec6a65a663473c545f1976531297c5dcaf54ebbcdab332f11119bc54205942585028e22e230854dde226a353618fa83122052b9b47e1b4c4729ae99774e48f11827ca2b553a474f)))
(br 161
(pk 8 28 0xe8373c24766b3785cd2e988437062501b25335a1e554cf253aadb8fe824148bc24ca5e1b7b1460db23eb6d1c2a8abee523e7e265952545d6f223145a055685476d34185d267b3e99d162d0166b1d85da67b41893928a980ad4454e87e3937a3b3fbc6acbe20863de67b04bcc75235d600e0eb5871457454838f361b1fa2c4a36dde8e4a8f8fccd94d8e8b43d5b3f2899f23b29ec766a2e89369fead7f68b2b9b272289b2d176ce7d1778837f21b1cbcb2f4f0062e9d3da4bac5a931ff1d9adde11a6bfa241a1c9102a49fa6d0a9ba19ac2e254ea3aef16b791ef3062b80695174fd1cf237a610fcd3f0d7588cff1b1c97643468895562ad0dc2f47b53ccaaad79670924769bccdfd10785c760d75bbcf6670fcd53a8bcf3d)
(br 165
(br 137
(pk 7 20 0x7f6a77aa6b28cbae7364f706d341b50dc6a8abe6d6ac1a27a6774e7d2a3136397b53d8feb12b894a64693f1c951b45858d34a894bee749d0d8f076627e5355bc3122b7b9fbc9b9ab2a0daf95d3a5d698947695832ecf66d59e7967041b294d9834a8feb131f3ca318b9c5186a0a2b2f9)
(br 122
(pk 7 27 0x1e4aedd346df25e6ca1e0d414fd9665be7b3585d9e228e99c5a25118ece4f27f2e9bcfb1e01514e47f4fe183f530f79cd4c635267eb3e543eaec462207077c8e4540b9c94d9e950ab1cf654ee8db285ed32e889bcd55bd637f78391fab47f0b8ffbadde926f354f)
(pk 9 29 0x3e85462713578b3c49df1b3c25f657788a293c06d5106641fb3d9c0e5f56b1cba1d9ad0a0359be6c9177847fce13f817e9a98d76678540aeb42ca6f141356fb0e63174fcfa1eb9f18b2b3dd6dd35391765a3566c35366e6f16715ce337e16189d9526adf63d687fb319d2f3c5e5378235ef3ebc53a85bbdc26b1438cab2867cf0bafd113d20b3cd9653298a740621dde531fce16a371ab526c8e40682365a9d73b2df61ca62f0c1eb3a29ed0595dedd1c8893cc639f70fd6f0e2548dc97390dab2872a61896a6444c6a3003335a67b36952baeb545af2cf3194cd4d6226f830766217419dfbe4a4c92b24152bab978ecc90dccaa863623ae836e88e999f946702cfcae1da8c578a3f19fffcca82be2798de2956a05f02d5c749bbe9b60fc5eef09ced0b658873da1dcaa9ceb99dab74e68eaffe71077627f2c4d5e5ba1dcca3a389287f45354af08622a88c6fe9fb2a60c274905fc2d5952a307fde5f4145351fc0c41f5bc98d646770947ce1a1dc2aaba34cc4db42df4c64f1d78b75d68ad70954ecc96528caeeb34aef3688bcbaccd53a3a3fb5706154c4d5e26d6509caebee7d58f)))
(pk 9 29 0x3e924faaa3f6e8cbe7e2eeb5de23a8c5d8f1771d6232f233180385a1bd60c42cedabcb9c03990f3e74ca09d74f6c0dd692fed09c490d5511da88eff77af8ba49a1673474a12feac3f3ae93bc996f532f392ff911b3ccf85e0d21c190fac0387a6ec76987c9224395d352ed62994793c93f55a67b79e85dcc80d1e75c868fe2ca0b82e7a6324f7cd5e1385bfce2ed89ab060b8a9150632fe79d355f5326f0dda6253d8c4714998c39df37e74d5f30ab858d470db1cfd6a8b53f0fb755a9e758df0df2dd435093ade0fdac50c11f17cd81b3f3e87d9c7bcf1073c6f54df6a907e454c18f9acce6ae79a5b35cc5f3618a3e38be6f128d95e2812988f9bcce368a82174ff50b41fcfc798333a4dce3438f4e215552087e13dcde28a6aafac4f35d0cbd56ff84e75da5096ad1d453da472f9750232fcc2ab12047edb3ac65b6d644abff83f6ad6c7d39060fd9d1d1d9a9647967205063facd3f2ac7b9ec4e69bf9c42ab38ed8768703a1e1659c0e2a9c55afac38fe83860e31e073da864f58976ba3923d0d87d5055cbc725d79a38fffcf7647b3ad1d15377eb97472866af303bae285d70aa550af39d8b))))
(br 125
(br 127
(br 143
(pk 9 32 0x6f875016e21d605ed12891640f17c87015fe028746d449ddf5989225442e2f65d251eb4282be61573f28a9cc666496fb6ca27f8bb4ff4a9eb4a20e798ff26678d875a71332b3ccf674b88eaf8b56615d7c2f4759e366ab34293a2624710e3e609150fc0e5d4fe2cdf3698c2e852a4bf95440efb29cf61d9b01c6e4163dc2c59d5208dcdc75c841f8a3db500af64745172ccbea71b671a6a52e25e75c1a21ff8d4509902d50a1207f3b71228cbac339209b3cf2a5bea2a7108e2fb348ffe586096f9ec0781c2a557585e7d924d80bf19a70e5d1af28122eca370c678a24d6b1cae7d85e870a0b84f3c071da5c03093337c933ed7e2c45c33ed4e5d25d2632430681c2f56d1390af660719a14b3ad5e7df35d6a2475c429d5d0b09939b6993556b69665a178f)
(br 59
(br 99
(pk 8 23 0x65af68d272f6c3e4699d7b5069acff11b94caba470ccfb4930e8280b2728988b8c75df73d18b078148de0f5ca9c1a2e3375d6805f773e0bcdc01e939b1f74cf6704dc45f329c693ab82eca39f5d8c200f3ce7c16c0e38cdc2b933e88143e0d083cc7171c649cc2f5726789327385834cf79ad6199e9b9b3d1824751570c19ad3fcc7346ba938be666519abdded9bbee6b083d0d955ead3fdba3517358288da8a433092eab5ba3f17c5aae38c994dd0cce1fb88be43f465d568152761cd9bab885d8c864721abbdcd1835326b0287d5a630bb7630897198b39e570f97b667c34eb1ac39964d2723446b186eb42db88d1a4ebe25d0d277dbcda9)
(br 119
(pk 5 16 0x5cff49af23accf38b6aa7e2877da9d44128fd210783533ee79a4e8cee2be85)
(br 97
(pk 9 27 0x19cf6af1b3fc5a6ef9824e4153f238f77101e72f0700f92e11d7b322f3981f8a84cea0ce0b3fcb881d3a178b424fda4e65ff1546ce12ff92f2a0ccd797ab87c752ce65ffdf01748be57bd8156afd8fe6925cae9b968d6fd711a95ef752519f8d86f85665c41a7fefe34475529d59ae38d6384e783f05d4494134e69df1ab6524ad85096fc4bf59be67b8a54bf3d95e4b521d77b35361ec64a9b8b1f74eb5c73c1b3ae8b9ad5a4b7df192e0737c491e6e3d95ea38d6f9bf4e36d582f9eb8987388f7c2ff590fde34d5aaa23f8d705947481d2ad5a17284686afc7fd3eca74bf2e21a92a2175f288daa294bccbe8cca2f17c669f95d4edd3ff561f17f7ccb9e1b9bc61026037083381af7b759f609f9a2be76e22bea6fd8d1fc4ebdf98d505a8833af8e81b3713af6a3ab1ed47280fbe09a7b9)
(pk 8 31 0xffdfa7796554b8448ff0750bba79afec2f493cdc5ab2b436a7df470496897d78caffcf04a3431939bfe8caaeb4e8e104eff0bcfb75827051640caa50e0e9c2e0f458dea98a728b2fd8ff57be6b7f6540954ab0164e4fc5be43a956744826b5440ebe49c575499fcae2cf6fe9fabdbaad330afc72f83544cbac1e46a4fe71a0db75bcaf8cd163ab7c4a163c1f288d7a72b3cae3667216677b4dc35e53de397ff0db33285f1843341a57ad16badc1e8c25512a04fb5c55e3c6598b85ebffbdd712345aa9358fb9))))
(br 66
(br 110
(pk 7 25 0x2480c6d9d4482574aa67c030d164730da9d16a203c326d9c4f343f11d5d710d1b7c48ab4fc1a79a8c238954cefedba2d0ca8bfc12d2368b49d72a246a4abfc86c5396d7b3c8c3714097c0e8ea468911b8e216e2af14368137c4c062d6e83a03c0e855cab432a22f82954ba2f23ba42f4f61fae665a4528b72f12f203c2f3aed5b7f23a7e1901a14265512f5da1)
(pk 9 32 0x9261c558eb5e2d03abe468ab67c531976c16397e0f049c42f55174e5c730ccbe2f9d740a9ccb0fe751d8b2481ffc0cebaf8febbdfc019c67e098e20308a5a4be178734ff1a4ea4b4b854ecf08a582d4492970fc945f2e97603c2f40b6c2fceb7cf66592e03c32e136c661fa381c518ae1228ca759754d34758d2ab74c6c536c92c670b687eff3542fdeba7edf126d2ecd30272e7b92edb01e2f8ca887e5d6340e15591a40ccb475c2a29d2edbf9d740965ab36e1436daae1513683a938bb8a03c8a67253f039fe1fa9c39d68ae2ac8ec5ab42731b53b854514bb18d742766155165f1b09a9c5fe1507abd711af7c4966273049ba825b6356d5492493050aa710e8b938b393e34d5ad24f3f027665dbf17f2c782413aa1536c7f8cd97742ad641fae30a6e8745f6fe922b2865748b27034be53ab81e7e1697caeda8f155ba93ff7e4dff2bc660ec910e1cdaa57c5966b219b695c453a9b4c64533129b92756a7408ec7ff0bd0bc0eadb9))
(br 73
(pk 9 25 0x2876579b55c269cf09ccf348bb333d1c5aad3ae335383599df0c9e691d66cadd3616436bc27fa72a9cfb5c97e6c05b317c349ba4f7cb94edc4107a6e7fb5164e30e636cf00e040d4b86571397e51fb0712f735f0c1cd2706a64d6b9025ad0c1b79f36abbad24d43f02be303972151c75e67e1b4d6657b9f2cdad940593820f0b97e18d9b5040e9fb4ce7cd693ac9279927e07655d21abc3f3346273eca93e78d41aeb3fd3293d6d12f3e4999710a882608f36feccd19abe68d2a394148e369903996e2af8f1546d9532e1579ffef945595ce7d5a2d4ddfd964ebcf0380c1a678d6251c4dc49b7ba888394d6f7519900a068cc32ab1a07510481c079572adaf33cbfba5797de30358ebf2bb3e091b65519381ac749c0edd5d391ac1238ebd32fed1e07334dafb61301ef7639746b471687ecf63)
(br 94
(pk 9 32 0x2d2bfac2ddfcdf3adff8e57aa9ab3cd6214154965278a996a89d8bab23c93ac54e0f3c6a76fbde4cf35f1d65f334bbc1ffd9d616b3ef9f20b234be43451f383c6e43470502715a54e6d34facf1ee94433af2f8733fcf199a996a8bedacf3ff8c75f4981b5ecf49e83c01a4b484d2f5aac1d8a5d25ebfdf3e454750799710e1cdfdb1847c77cd0ca65a666b2bd19e349cc66adb67e1ffd3f570be15068299aeb45b304c1a5d7b91ccb9feb9758380d8a553561aec01b8403ce6f8cceb9c532e0286564e5a4a64cfab0b45463472be83d3f31c1cae45b3850145568d3190ce8a58c350a15435bb661c6ff1aabcae677992f67ccd21e51ffd6bf7b3ac8abb0ab5426b32ba9cff5c81d3f1210cafb97b99fa93c645052d2f82f442dc73d82e19e3aa290dcbdb436fa390cdf7fd079bb3f1ed26672e7540a030a890143286ae0c814ae93ff65c91d4edf7b8d8b407b3cbea20299839c9d63696624155265c3986c1c17bf8f)
(pk 8 23 0x2d170399f01e3755122ae82e1a65cf35e465d5cd18057f82eaff25d3499e6b1ac14cf675142d5e3ecc52ac5f034da5d4102bfdec072ebfbb303326d2af0967a297c9399b619e5713d8558b8756d03464cb8bf661c8a9a30497e1fa3055ae4ea4307792057fe68c6d59fb32e5936d02cf17c1d665d939e6395c8755d0ab7d2703acf1c056fb8407886708e225fe5d2acc6a2f9af463fdb42ae4e2fd9887046466c79f80e5f8f))))))
(br 139
(br 59
(pk 8 28 0xf35c6fff1ff1c61ba1605578e299359279412ec9b2179aa8445c270bd87c5d1a4347fcb8b390a25beb386e12bda87c374ca4e4f3667a9844c4515d632c74c67c6d5efec442d339ab1f311b77d710699734d3c85a4e0c8bcfb57b4dfd9b58c58b6ae8cecf53167841558b6c536f8d73cc67b1b70bfc5d2c448c69ee1dd0b36223660942cce33b9a1bb8cfb5c971af351ef84b35386263ecf6b91aae159898f9ad955e6ae79aac69edbe6c12233218b51326d416cf03c41612fecd46c8d5d22cfb5f8f)
(br 66
(pk 8 27 0x1fccf92856fa89ab16428a9c2d4392aa1485d265acc5d29b3a2c39df0e455449534c264d89ece1d53656b54aa57c99b4eb9ac7a74069b0aaf85dab4d3027b0f9b177aa82255ca7e39177c246153a8b4a965aac39b4ac472018a80f4fc8116d752f5cea0955024e57ff49b4c8d36ae29d0708b54df055d82226bc073693da61798caadb2c4cf5dee86c72d50aa0abc4a9d498bbd2a6679273633f271493977c25cacca61787e315c466e10b62bfc36d2a167b7c2e395c9bd16dd0aac48b9d05e548bc2ba0fc1fd52a8955e158f13)
(pk 9 26 0xeb03afa5a60712440abb63422aab94fccd525d678c5fd9e363a4c425363407954ff39798c6d99a379abc9e65cff1fe242e212e969027f8e45b0f08977c21d712313499af83f1fe5f392e9ab6c6f45a4a745f0c5e6e7a08a941767292684df173aee1498067dd784bcdabc843744cf108d9cff993f2bcd8cb968c40dc770a54af3881d74e157b58631a5f332ca7efecdb16bccfb6320486aa2103b4d7100f67ea9a32798cba3ec21e1458899e266a9b37d99a73f04cd3937209cc8cbb5204aabf1e17ceb89dd0a30fcc3ed370888490ccfd79447db16bb19cfe6f28bce142e927363bffac861b92bc9504a23f70d26b9df0ffe5175d99bc63af054882a6cdf8b4c9e6bf1e2eac4d512225f43d223d5e9337a2d660eb4c39f90dba82df39124d9ec8f5d579ba2f0193ae1d53e333cfce0f1549963a6379d7aa03b913b0ba40b64badfe36c788a28937da462368a193918c2f456fa3cba07118b13ad)))
(br 124
(pk 8 28 0x9d0da944375892ebcc135c54e82720fb5490399f16931244a2dd60749aec92ff29d7c1facd0e3c7fa1814be33ce884d675d267b0bde6b3c391e45d9a5c598070e14d872b3f27a539d6de6a3254b3de6883e6f1ecde50659774cf00c4e2e395c5fd8b4ffd269b300c5e3647b3c89279d2cd7432ca03b285d525d3fd67443d1b0d2b71c8b5708f9137035c6193d8e29d0b894db1c8358e096775b793b4e0344b4d1eb12e9a664b2eb03b7423e40333d99ec1f3536a70c899881c890bc6cdea262861538d6e602c9d2100f0f2abd26fb0be172ed0cff028636643d674bacba21799ecb35c62c31a725cfb578626c31194701532311e834a62247f7)
(br 112
(br 123
(pk 8 31 0x4dc5ea285b29ecd692d333b86ccdf0259497580cf63b6a9b6072a814cb9b45a5d126e80a25760bc6e528f4766e1ad013896a3b5c40e6d63798313db28925c0eeb3ed455e52997356de93884b36d1ed44da3b37b18b83b6742cf34d6e13ed328c2fed242f378f8d2b9510b964276637b19a5f66ea34ebb85261b41659969bb326a3bc68bb599540e3b32fe407a71bcf6ca468ec26992ecdafb6939aab8a509d3f5cbad5a29605f6d4e68ccb95f7c411747)
(pk 9 28 0x1973c59ff7be0bdbccad917ea4ce3b16bc9bf41e471947c3d496f5398c5ddd0740eafbcc171eb28bcf76f97cdaebad029e44ddbeccc4853c9eae5940adfa92cd1cf7e1939046f31795cbcdc23d2202f22df2ba83e0bcb84c6cb8599de51b4dc5a134932ef46f26723b3e0b7c8eccb8148e006de7dbcc2e17aab0294aaf4c9fb395a31940301e1b1351313cd33f27346f332ab86c9ea94cf4770aa6180be182889bae15f5c8bf026ea199827cf2ec750381789f5973ca5d239b47a576a05188ea36cadf0eaa50995d4eb90b6b42df3625532e249a32bd755b620532e1795d9a1b63c7a4aa272b85e7daecfb7d6075c434662df2ab2b3c6cde3dabbcd99e5b43460a66baf4f1a6eeb5c4aa3c6b8c9cda1799c6c5a315f116e13ecd4142f2cf54cb972ae0de2ebe572e8a5df5ce936d5e6f9b471718103bacbb16bccb8aabedb295c52dc9b618fdbc9668e57220abbebe2d348ea13497cd1684f662ff9428b2853dbcd881cda5c7ed902db04e0733571368cd743eecfcc85222bd69a729e89))
(br 97
(br 143
(pk 8 26 0xa92eb68942dabd2211b798f63ececa45656c9a4881c9d513886e510de96f03626a4768586e7b109b282fb65d3b2f3650303e6d4649a47f0fa5c7b8b248de06cbbe19c0ba5bed43b5165048b9376701dbcff491d922fb209edd7348f63667f301c5e06ae88a2a3852acf3c427b5c61f538b30ba941a24a7a126e371ed4279ad4330f9b0c904d46a82d0b539133c0609a769df08beca126e25bc12d51fb4de02c82c620d0713)
(pk 9 31 0x821644b56cf2281987d50db371ff20b4fc76070bcbf4444da161b3edbc13c700e4c532e8dc517d8b88a06d5073be22d2fbca4502c3909a8ab46c2e3fa4f718dfb4a512f679f6ec86fcccf9b80b10799f718dead29c142cd949806d5fdef81daac74704dec29465459c7d824d9bd955e221b85f8438d26f30ca6e65ae53a1b093b24c5ed5515786e6f50872fb33927c34e82923b25e75d0a8b5eb84c6f7ca907351f639099ae38db0c2036a926f64decc7ba74ab486d6437ab04c0b0390e6a5f6d581c7f1b5a8d9bd4e0959df016097b6ab4ab4ab168899c7c5f3d86ce30baa417e399c8ac725d2667cf3512f94e12d57908241f45a0a6e5f109a45c13593ae07509bede4ed3acc1f54becb30f9b1bc35722a5f794d52cf09946e88bc12ce2fb75ed147b01b4826d4058a0d035666cdeb96501e895c6c80abecf33e280b52ce11e1ad31))
(pk 9 25 0x3184852b195d5e2e8c44bc9fb3de9ca7938c6327987bec67d3177e7c5d6f0c63aa4d16f70ddf67a1ea2c52b59b4f66f53a88fb2ac63e127e2fdf1ab7d641feac496da2c4e2249cf568ae16f91e84bdf6994999a7fb4d667b3386d647f1a9bc4ead13e486f85ab0dd79d7ad255f2241cc0a4b99a7b214f46c9227793fc2f58c3a87a6a24886cfd70bd5b24d73d761fe353d8d954db4e8956bde48667ecdac6957ac2f413164503cf6253c7aad758c45dc2d5048bcaa3fc9e556dbe361d0b3f0d4b7fb11248ab3a3fd758715614dbcf13f70954b42d335c93dbc7fef93f1cce5b7464f7278142455af634fb15b25bc3dc9df791eb48df05efb67c58e63ec5e82feb0b5febb0c623cb2e964631cd9e179d7c1e6ec59aa66df3ac48aad2bb385a65d2797657599b5ab113544bcb7ccf01eaa59932713))))))
(br 135
(br 112
(br 119
(pk 7 21 0x11716d4b185dd1974dccc9bb345ffecd66f038b4ddf23b239c246215bedc6f0f91a330399a47538ecd67b32eb74f0cddd374dd9bbce1346234e168d4edb59974b167c67dac1f6688b46e78f7738bb3d1cde16f91235378d81d6e2342cd63b7799af2b3a22ab5104cd9972f88d6a11b3ef23bbf)
(br 95
(br 139
(pk 8 22 0x542633f788dfd87c6c1c707cefa38dccfda899728cebb9c97894718bd94252aae9167f0b2d57087c48b8b989a2c881fc5ebe861f1b05d2f2dd0e1625ffdb2907f4ca4422fec9e833b0ab07e855575e342ac5ed8288a1b84d19767e77be8fbe783fda34f9dac09e2cfb42d0c443e69d135944ec3bef1e554ec80f1a09a8d690b259207e9345942a1379b55de128217d58ceb8c6dbc1793)
(pk 9 23 0x7afabefaddc6b3b1eb2bfb34911df4c2e75b4b78260c073b82f817f60a759d6ee6f1ea38760bc5c1f8313c8f043760b05fbaa28a0e6ef161bd166c1345bbbdc77eb1d817f5c1b281554eb3ad1f7c4a6acaabe0b918244bcd69ee7378a546825a46dbe6f4713f2825fec8f5de236280b06178caad0bc55bb91c7aef13dbc52c1e34463bab4660732c464713e0c1541d16f9bf174e02a0dbaef7ab2a2a887d7d9a1ee2c8b41d26cbbc7579a8827d522e5515944bf46c9ec06e1513ec9ccade02c7d378462e2a243b5137a4ff6c1eb647568c83be091b118a36f6353f7cd19ab51d061f62a4290a0683a47ec8775b566992932c9ec9506f37a204fd231e6be6bad2405bed91cbe126fbe188d417f62268c85ca1edb96f0dd6637cc335f3ade74e692eef8ca7adf51692eb754e9bb85fda9355119f5fd88a94d255098b4a50b4dd4f188974be248241dd118ec7a5f34669863c6f463d70fcd9ff9))
(br 101
(pk 8 23 0x3a922a6695a0a5be95c1e02b4a2f5f6c8e32e0788b12f35fbed80f12bbd95c1e0e6fd890fc9ba4681cc4effefa5b9b1286f85e595748b539f6df7bdb89174cd7789beb852485ca235decabe03cdfbf0b68ae205550aa25a549798f5d5a50e8ab88f5c2a76532e44f32e954b717b83dbe556a9365a68afaef70a9fd4ef3e6c31e97ccd2ea2d7e12df830cbbbcef75c125ff37630838265e9060a0eb4a075a534a257c5f79c5376c46584b6eba006db795faeb48fcea3bc1d7ea2f2c3b85622d146835f254269b9461770818554ef3d2ff2807d69f3597754f3f)
(br 98
(pk 7 29 0x1b645c345a309652ae5b5675ca1c87a4fd90371074546dc537705fd7387b5ec244cfbaa2d1973339efccd0b475f27aa1f58d20a0ebac25eeb89ec2a554317a439f82f02b753f0de0bea09355519a9dd651bbcc3b75d6a52309e69ec1813a5ab09c5aad230dbb54fa8d4fddef547)
(pk 9 28 0xe16909c65cfdd6bc974db2b62a0477ab61a2bacd1977d478e885e098955aee4328d877a85e52b853f634baa76ea2866df0614b06226a72e3f87e6dbad5a8a7a387c9744825c28e19b540e528f55a13bad3c1f539142494ec8dbf708df9bcdd7d8a356849ffc7df2c1f53bae7928d5a81864299f83db4093d4fa41393d4eb98f5cbd7aef265c7657fdaaceb876f6996e5c5db88dfa493ff86716cadd8678c938f2fefec30e6a9e0f353edf87cdfa5d46891b6a522c0f5a07314bba03cf3466f2bf3c7f527e7c34bf62d2a7340e034913866cd19f2d5c43c7f594d57e3b098dd4cd16bb88667ccd4a9f6dfd182717b9cf1ae20a1e8bd21cfc6542e9799f6f5294f1a9d1614b176e3cfa367a2ca5fb632e81b895bee294cc09c28904df910a5679bd7ef5092215eb3cd89aa0e66c26bf53b3cf99aeb05f629fa789784cd288fd02817a5ef467bfd78c35239e3ed7e4a77c30262cec78d16f285a199dde1d9baa4e9edd124e519fbbca50bc222af1add67846ddc25a7db10b79e427ea549aa1f996a221d3de50d174e7d3d8355)))))
(br 119
(pk 8 25 0x44d23f644db96f323f826d44edb85c7c1bb75904e493f7f8ff095d798d46cb9133ff842d2fb85a5515cbcdfd9b66f2aaccff2eee827c85a36460cc4e76878d4d5363b11018a7de9f93bc211253796f44855b8d8e25527ae5453a5d2ca3a5bc5e922d7eb40736a3622f24adf80fb707e490bc25b9d8dbdd43c7d8c8441712991276a73e3fef23649e64e123ba66812d40a4649d74e169fdb00786466d45e0cc49d91bcf6ae7a64b26da7e66acd6e68c46d37096624ba7fbccdc8b678db1d4c4dc6c49a56acf34b5a7641781ee1fec3ec7cec4cb71e8650adf620480a2eb305f486efc329d348bd2e8db1f8b34e03c2898db555137bcd4637b4bccba2347)
(br 175
(br 152
(br 166
(pk 8 30 0x252a4bf857381885032a9f5c4aa71fe0982cccf682ff402f566f8dddf7d2ba1457f2822debd5bf2cbf63a0a4e6aa76ac4a3f8ff9a1d3079ac89f504930be3dc6499be06e68b27949b9c0588b4c0fd45fc295304d7bc61c89ed739a1cd6983dea9339a170ea2708d759505cfb0a5553b9d2a3fc5b282c8ea33e06e0fe5a3a95a97380f569ad6e1385e9cb37fe2e15ab659d08b0e3fe9bac4d0ed5a60f655755c642ac9b3d466c39d5c1e6b03ab405ac502b712ae6590b97ed41775e8f4a319cfea55d4259309c24e6a6cb83c06f6a748ca85e8066cc3c15393a55038cd9cd2682b9c58f54586e826cbda7f65d5)
(pk 8 36 0xb8cd91d8ca292f090dcd587d5411eab36e139aaf675999eb2a1bfa114fc0c6721c0317a3976e03850470f244bf561de526e823388818fae37357254e7b7a9c90a92c3bacae7b38c9bbd4943f9664cfa3b6ffef9aca76ff385d3aef0e44a1569974d45a6d9dc2e12ca96f068a6b11845541388d68baa62cc97d30e4e8ddd69b91db8c7f12abe2e0be51187fb10e7e8fdc929eafb84117ea954f685d8708649cd23bbe72c6999f963db718e32df39bc9cbb1b5217a7b9d1ed071aa7f2ea61e54b8cb8cf6df1c6471e9d97f69d19cd19bda7d70bd4161def0a4e8569fee7aa0cc750a27274191cd625f065fb428ab039755d5258d598b))
(br 102
(pk 8 29 0x5f739ad16658f5aa1e9b4294c3d3b27eb1ca4fc2f2a91ca6852e8c82a4142ae66b655f9eb2a4a92e93c8df397ed46aafb6c38cc74734b3b4c41ee75fb7867bfdf1a4eb3a695ff78ee35eafb8776a6953a8e366959e2c4e12824766b1645baef6357ffc1c13a8a55aa0732dcb45b7e9c5cd9d06142e38e2d7e3dc74e5d263390895aa1e9b77865445d28c24edeadf032cef549b49de9d949de7218d9274e75c518eb96a7f328b2ca2f669349d62c37ced2a757cdf2e716d21d928334e1be79f9ffe7b4990ba4cb9cc5399d712a15a8f68ef3738386b17ef7186c0603cae65894f6931d8550a2ab9d1378b477973bbcd67df537b2b4ca3799eb4e69bf7b91)
(br 212
(pk 8 29 0x42a3f2d7e7d36f3a5ce6d9f53a851b19bba54762532c3945ea866d52d34ae8b2d5191df282f263b86cc39fc070cce9d1467fb505e928ce574aa1748efcf4486f243777b1a51d0a44671b4a887655fbacf633eabcb78b1695187be1e6e329d17ff894ae7f8764d8bd41b56e5a55aa6a99cfe3bf390af63d5c424448fe6ef06c370cb2e7a21b33c512b96d21247a70fe6a94d06f3a454c3363bab7287fa729d1dce1b150871ca17e95b6200fca9f7c599503afa44035132cf6a71b2ab016d523b79a7bfd413baad63961d71a142eee23113ec59fe4dc0ca65d51f7)
(pk 8 26 0x763fd0a5fc93ae33e96abb80b23a084bcb02f7987be4ebda5419b9a8a74cb3975d6a9ecbe73e3d3ae952b4ecd2e1e2cbfe711fbc8253397aa29c5fb83b772eb9f560fe3647e2169739b54d2f2d2a51d5a1467474936458d7a4762722c8886379cdbc49b29d72c87ea2d58899cd58bf526da79ccce7de69951d9ed07d4339f4ef0dce3da13aea5689ab0fe6c7e29b7da906deef2382a5ed7773a150fb7509c21f2ceb80bb7509fd43af3db471b3aa218fe8e836a9e9730dd5223452ea19b1ea7540b83caa38d3f951d7d5e926ed5228bfb90a3fa7e550c87e3961c19823d39f1dafd94def23644391b276e70b9dcd53a51850dbaee5a091c45dfe67abd8181eda293fd73dab46c72bad2bcdcb1b3aa3def9aa9325e128a83a5cef7a7))))
(br 105
(br 137
(pk 7 28 0x15221c51f599971d9e31c6939040b2983ef67d59e9a4cd649f9c4ad4b55e50d3ecaccaacf706e120e0d4aeb1d8ccd3a558a18f87d95c602d266c91a7348e57a937608db84aad971c2560ccf83f0f4b520b4d3745355adc9f41b872775accf6b909cd92bb1da7de23)
(br 117
(pk 7 22 0x280a66ebef35ae2574159a9d1677846d506b91215c4904d612fb7f5a63359bae4e7d0935863ac5eb320c4f38067db490e54fa51b856ecbb7832b3379b3bd0dd6a94a8dd1845f7da64d57b5394af328c260d16b892b05263b1bc7)
(br 169
(pk 5 21 0x1b58946d59b9df3a1541ca9559e35c65f61cefb92e7fb4b7191f67a5fb596fa67b65)
(br 152
(pk 9 29 0x475a816e9383d526e1427ef457b93baa9910e6f04858c233f266b3db9c51b57ac37c2a71ec6beeb3169d949b9d878b796389d8521b509709ac9deb458ede54e097b7d8324eb775a2c6409a93de2883caad1850483eb7963a19edcfba10fea4eb78556b5643393ec0b758e9fbad26e1739ad072a545b166b4110e0701a4a7efed24f7316f3b9cc49d55193a126cacfc9aa7263c2906854c8e5e505fd99759adce8d734fc25f373a32340ab9acdde9fd8e91545a45c2d684ee973a0dee9577cdcc72d3a3065a8a8f327fa53eacfa124a8a917a549169b3e87727ca53a15246f8473e6a156825acb2606e21c7ff29e6af3e12ebfefa6a9565193b0a41650301669b890b060bee3491f66cf605f069c853d9fb0ef562c51f970c31f1272ceaa08cb890bd6e3dc372ceffacae716a2de6e401becc3b7571a643e6c85ce86f569277a2b51a8656482ca3b169aa66e43b65930d9678412862d0f946825cf0bd89d7b8b1edab6bbf)
(pk 8 27 0x2ccd87b2a2534e51d9ed4e9d418f7162a9aa4a80679eae532e2f20c986d37cfb740c81a9562992b8a914a5596afcd92b8eddea8a47ae7ecc1979f695f562c74eb29e9c34e1ab0d62528f9aafffb07fc88df60bd4eb97090a7a2526235c2ca1282a93da4caeb969a0e6e03499edaa82fd73973da5712ae43794bec397fc26b0dfb973ced43af16ca9573ce9a47b5ffa3507e2cecd3e459c1ab50da42a8b1c9ac32b94169d399cc2a654e9523fa42df20fcddee573bd7f063b3cd069cca7a49f4c82858b385ac13ce6517fbc7a36e74ea2c32576a5f91beedcfb7ab)))))
(br 98
(br 243
(br 217
(pk 9 31 0xce875249a14580b2760acce7df638f5de798fe3e0f9d9bc6cc7379dc83a28af5d299a172388d184db20c3a393cc653baa4961ee221cd28aadb0d1e6a70df5547ac24fa85d87d56592aff15c2e3ecb43f6670c464188fd4394712baa65a5e0e73a54cb53865643b5111e55a66f73bcc773665a75ef6e7112f6a9d18e4f7feca7f305e2c8bc388b0ddf016232c90c55d11afa8e78bb739c94a2766aa9c7c4745821da29bdba6c5e90607e0daa17411e7ca36b22c1a21d0c7a37535acc4338a9c6cd6ddf314a73f4e708e18d9bfc81f4177350977b4cb36719f7ca94721835de59fa1d8aba243f26b2e205bdcc76f29c87befa92f57937b0e69855d4d12a54a549ada90ecdef0654a9c7f0ca2dee36a233a3b4c36de4eb59e9e56e77e70ee8e8af22328df47dc317858d6e753b48877a877de77ca84769c1b34df2319dbc774ad11a8ee8e3b4a87c2e66ab4471636d27e9f5aa09bb8eccd3630e730f3546f9d49f21c4779fa8516130b9aad1c71b7c6b1939a21ee627)
(br 210
(pk 8 23 0xb7ef7289b334aec77920d1c9ffa906390923bd4aed3f46dd68cd6385c6a46477d7a8a8ff23f58839fab754b750e86355458a5efaace0f7fc3c158b37c2e56b4b7dee6ab17e5ba2977a885e8eb9c43a6f87283f76aa884ad1389ac8e17f30dfaab5d60e45a9ce5c4a75d2ace68e8e23b23a2f50f7abce741da85cf4e6b1b7d350b8e5e68eadd8777b2cd53ba8bd50c4a51bbc6c137fb4c9)
(pk 9 25 0xf77733bd5ce153575b7cf30666a1e33c31ad134c8c77433575a1e81168e2f50cbec77357dc9fc1a1a39e45bbee191cf3f55a6b7398fbe3562c154e657b7a82b443263bcade746ac5a88f7427d7d99a81924591fdc3bbefac674519d55afc67231b35238467ede7cc35865a0dfd1f3cfa90d15e4255adf3d53a21a70df386d1deed2ef30797fc867ba349d2ad941936a2f243df228e57ff43bb5660f4c81de48bfa263ba287af06fbea8222c588ccef239a2ae0cd2f98ce2d4c81deaf2a273cbd1a57294a332d041d0a9fed28b446073eb2e7df29fa19e71c1b6e419e93adf0dd1e3099cd2a1fc2faa9239352de8894ff65354d94ecb29d1c77f5048d6a306fb3b0d82f8b696fb9dee5567eca9c65df63b2ddaa09f7c9065af5276b465a9dce7ac9035e50686a77d805b70b7cab62907eeee41a290fc9e89d859f68e04e489f1a1e6fb86957bb4cdf57238d98fea67ef)))
(br 213
(pk 9 22 0x9539cfea878f66dde7992d235df893778b37c24d4ef368b861721e50bf7f92aa707458db92eb59694e6b2d11b355c6878ed654ef5656942525875094f26cb11d67350bbda74a65b963a84d173a091b0d2b37e6ae7a2937bb2819ea836f0e43dc345b9c2eb22c9b3521c1bcc59437721a2e548b697b9ae4cf3eb473ecf2bf43c8e265058905f062bb9f2de88f28ddf698f3a67fc57183cf734f9c6c36e7d4594d4fae7983dde3b3ec610bc14eb6b1acee3708c7d91fbc068b61c25946d44d6181a5935bac77362e30d1dbec8e3dc1a08eb778ae737fbc7df9a886dab4fd6a457379de3b5488619dd8730e6c359569a3adf0190ddd719be890f139266ff20dc4186f2ad366f699719bfeb7c43df6d26f51eff537c39a2f56d12ba4c3cfc59bea20323a0fdc7dbadac11b53ecd62f37)
(br 183
(pk 8 24 0x13087675f9a8dc58fef56ac4a6b0ce8e930872c899f7d45951855f99ea6e9d940612b78b7bf357ea6b44824109858d942d9caebf1fd94676a991551626933adaad61719c51d16f95d16f2136ac3770c99da63f9ac3732c6c83eab712d3a0d8e9d095bd7eca6a5fd104c98f68dc59fb4f537f781bc580d3bfabffc3d3b3adad324ea8e9c13677cd3ce99f47c8b33b4efc8b6a7a8d9ad110c34edd7438cd04ff1293a76243794fecee5769bd482c466b45a8524066bbeefa9)
(br 33
(br 203
(pk 8 21 0x14516f308da8b40d6704eb42a339f77e3611fa8df8376446b9fc91c8334f79abd46d94f5f2376586053b2473528c8d35b9deef9a52afde45c41df97e051194646ce8355a47650bbd5bfa610617de7f1cd46a3265c2e3d778d91aca3e7a9ea5a0d2bafc0ac3bddce1711b28dc50468681aaedb43c578643330cd0ff2bf23fd2dc339685a55a65be57831b36df50c7ae5ba355bba8b6779a55a63eda80c8b9d0e6cde9c85b4384237274ec3669d17264302be8f987696b19da45dbe2b92b339456e35bbce691b53b9dbe8e04773f8e2eeb23447b8c55971c5af3efa36df65f777)
(pk 9 26 0x1accea149459f61f3791f7df43645fdd0622dee427d9bd45ded98dd31b26cbf2198e6db2f278c6cc19bdee1723b9f3dd45168639f366f239f697849e99bdbe4bcfb11df8df38d96aa4c6cec2341a1b543ef76a49b7c06a2673efbdefbaef6939cdb54cd2ba2de48345fd2877a8ee8d569f61e33c339ce7d1c1b73e45d687486dd238b86a8e39eb03a46bc91ca1d0d0f1b0dfaadf1c1bab9f0b8ee5593f17aa29639eee6855d68336643ca2720e9eb87afd67d36469e79dfb59085ce6b1d85c3e2cb543338da89f66f3d18e69bcd16eab571a4dcd10b3d7f77a9a6ce39a95ef10873ee69b1cf85c7cd47b9abbf38ef29442d34a99aef6cd920e2b75be36183c2ee77f68b11867e4ab0d6e7dde211b0c1ee76f3dcae363660fe83737b4c9d6a3b1ad9ca327e878ca2cef1fd71c31f7449dad7f6361728918ef55fa7a0bcde35a9dce867fbbbbc6f1959bd413efbea3cdc21bbe95105f9de4e6bdce7511b469bc7a7de5))
(pk 8 24 0x691d8ce270675cd2d622e0f9c33d4d3a0b1cdd125fd9966a91f2cc774de748bd3067fb4b3b981c3ebf7d87757f2493efbc05231dd7e9d0bcd935467d352548f8f5dff44761dbc22daad9ceb83675de42df64ef96291477311452b393314b781e18ae54c3ca248bd7984c4a9f8ee73ab154faeed22bb2c330e3b033c9f63b77b38eeb21d87e2c7741f38efee6f1ab9d5282f9a8e5991ceef2c793ef802feb2afc52afcd5953709770f9bdab362ab0377ffb2d491a65df0d0fb4df34cb2710f491da90df7bcef6ff5)))))
(br 189
(br 70
(pk 8 26 0x4346a54423f92f04dec3e7392f04f29ad2a9b8263e33968134f2ff9c51e539a82f49ce3f819ce1fd9f7c21956735aa97c19a7c93ecbae09e5414a9cd4dc716fbcb5406e7492c9ac3fb3e9777a9eb0f1555a76e13844f1f63907be1bbfb569c25c69edf3d87ddc83339194c0fd4acca63fe6c86ece69b955b4a54423b33c307c3763855c369a6ee76ffa9ea3b6fc121a369c833d3490fe728ceef570a394e0fc18468d29a1fee5fb2bd5c21287bcc764728c1383ef)
(pk 9 25 0x359a5426590e20f963b99e9ce4771720ee4b9879aad33b2e40c77f71eb06736e502ef7ba09561f59afc7a173d4548d3fc39ad6e91ca308e1b3cfac94eeff3107ce53b391c55771e9d943ceba5475cedef165ca2dce7b7b9de491667411c8f43e95359a64cb7c7f0bc3ee78b2760c4ceb9fd87f4ec5b5675d252ba46a08f9e2e844bd2ad5032e7bc2e7bf7c75dee18b723f743c1537d2f35a4bcd5a36e2c6b7208c5f068e4af08576736497a1e174328cf63d70f9027a5c202d0ddc827b2cf7caadd62ba574c8d11a3e37fcff61562bbbb1e181fc3390ceeedf3da16992353cdf231dcf7df471ee63b5bb8f43e1dd3d9d0c0b5cd38473b9463d358ffb2d37b07fd3a0b6fb3bfb41779fdcdd7e76248586a3523134a8847a82358fe21434aa0dfb383c7a6ceb8fc8ed321ac4dec8321dff783b234727fa0b5473b8ee9963fb86acf0f04d6e0343cee3e794eaff8441f3a184427b778943e1341237d47bbb8b2098fb3a19ecd64dfd47abb8e4d6991e8ec27cc3af0826464dd1dd6b9a72d))
(br 91
(br 210
(pk 8 24 0xdb6abcd6e257de04e5c835bd68e1ada7691dd6f726f9c8a75cc3c8675d02eb0a946a17932c3ab7018d9d8943b3594ecf05254e75d0b1c74b5475c6b799edf59ee43b69171dd4e3e19dcf87e6e33f78578b6a45ae5a618764a6a9dcd7dc857393dde7b1d9977b85c0cfa6c0395070eb874ce4f1d8d8bbf54e7a42907be5dbff8390772bf0ba468d3bd3c47fa03beee8bb158708e750c36ce42f50cdd4ea1c5db8ec5d1c973d67ff2e517e5c272c0d07239ddd62183eac2f4bae13f66c3925e036ad2a3b35b0e9d3dbadee2a414375b569535a743f1b7099dab4e26b108e3697a2a64cb8b46fb5d38e1a7672545e5fff74b7b911e1e0db6fe82d368a8d2555c09d3b48f619d6c3a4bdc54a77089425e70fa54d26c7a17f2ff)
(br 172
(pk 0 0 0x0)
(br 196
(pk 7 24 0xbf4e88df3ce75ce7a77a343df4979aa2e73b2e7bca9b259a4e98eefaf2951f3c85dec0182a83d0f235aa7b32e235095fbc1f239ee189bd0a9d72de0f5cdf39490ff49ec06d50bb39dea73d0d74e2bf79d8a777338e21f1ea5472d51df987467b4325e03bebbca3a6f43deece69585799b)
(br 152
(pk 8 27 0x5c8cf7ee77b9e8dabbc76933ad503bc9d19a92f1c8f82f9b8f47b77a960c058a03b67416a777b54d6c77ffa6f06ae2bef8d963fd85b0c3defa3997154b9835681c724bd8e20c147c767b53bcb7cf2ff7f63dc332e36ee5fa64ee79df39e04ae178ff8ccd6054688e7a36711cec7a8b22a345c8b4524a0e742ff9b04e253b19ee47def8362fb10d9ebbd3c5c61b74a70d3c81c46abaeab4dd3ff97b6493615cf5ee2bd3c58baa53ca4ae4a51b42ab5ba56a2c5bdcd3999f2f6f4a1751a5735a48a31ec324d8ff66956e0a0fa163dfaf45d7e3ffb2e6aa3fd)
(pk 9 34 0x4c87c7fda69d7d8e2c3ab4ff1b0fdf5a41a231cb4cb76aa2dab390a7f4107c05b2e1b5d31c46d56b34dec061b353ecedce215f6d32e8db9c9e3bef3490afb1da1ec74aa18fe82e73ef7ab8ba43d3a46b5f70e41f1dae621c7f1ea1b3bddce374e117a6ce6b721adbb54066b1afbb9d7233ae4ec5cf25735df1a617bbd32bf0f85daa36ce41a9e5514060bcaecb8f4c72dd5fcbddbee7c0f85cef3fe990edac17698ff8f6e37bbec273d92805f7638e4ae69f39eddedf1ac315ee4393dfd1f67636a74715c8b6393c4f669d50a61dbf3f4a2913ccd3752385c5786430d34e6eb3aeb43b56bac66851b691ae9cb4a75bae42e7229cedee36978052df4637d5dfe2b9d7fd9c9ecb8868b56ab8aefdbac57556ebd18b7fb274df6b168e4064bc2ee73dc95e8cff1b178e5f3aa795094df575283b4e87e2d198e329f9d37429cfbeae1719e1f90776e1c655badf129ac5aad0f8db9dee05469ee1ff42ee673ef464f0b9ad2a4a8f8dc577)))))
(br 106
(pk 0 0 0x0)
(br 196
(pk 9 24 0x13c3e3b20d0c427f8e4774e5689906ba43820302fbfb900fdc6cf52ce0d32c723483330f866b98656ee99cde7a54a90d5c19c35ff92a7dc208c9ca4b4a951295e28260cfba8f590c27a46b432ba5426734b8fddfeee433d08483f51b6f13d050f779b2d2f70e74d1c46918b91b8632c375b9e8a85ee1bf546fb923a1e6ad6bf5cb90350bdc7b067a9e66cee87bf5d4203f2383ced6423218efad4ef23d1fc6c4c8311a19bc97a9daaa12511a77d26ebddbfa846643eb4c9ed44a17992d29735af357539a87b39c28d30cba33799bb679e7cad1d9e7726f53b4b39bfcb30191eaefee76519a091bea7f9a61bbc4f6f0fe8ef7219b0ee4aa319c06ef128df98477e2cc184a1c8e03ad067a44a273f3d47abcce2d232d74b965030da3b39a84f5d5e0f2995fe849f7d24599bfa26a2b92b6fc831b2d2cdbca71983f0617bacc75779771bcf345a5942afa1f1bf51dcdfc9389fd7f9f41de3baeb50f473907)
(pk 9 26 0x25863d0d21e394a79771c8cc77bf0468f5a79a988d4f11dbe7663d394ef751495190d95f35443e3fbcd05257ff41329c84519d8cebf690fcd0a471ec18e5efe68fca888cfb32c94573fa2c2a764b73bbd554fd93fad047e8d5a5719c920ceea30479e7c665d234db4356b83d6ff47728d16b23b29ff98aae594623eb396ca3d1db9797455b73937f12a9cfb27f444956a9c4392f2f2c8924a7756b284df56e5953e93b2eb04d24e5e7d39857e584d6e25b9027066f87fd48eca63c31fb42e6a3928ca73fd0ddc3bbf146437727a34295dddebf6f8f59544a65177b643f3e8c4f1cfd68a4e210e39209fc21c950d1692f319d9633919aad542279b0d8e5730a69b5b280ca321bd6890c6fbcef3d7b1dc06dd08f1c3904e480c8e01c29ab2aa23d831559720dbe82dd2342efacaa237e4777b8db2a8a9c6d9d50f4abfc4e28d4e3fab4ba1532e82f692f2c8985ca77f91a097adcb2260b7e1691cce172356efeddc839515a0bf45356f5b7441d69dc8ef2177aa898f4efb0c7cdfa5d4311ad506df23bd48cf54337d1d5a5d5c99c6e1e350b97487f4f442bd49e590b91cff2344c97b7d7e8787bf446730b))))))))))
(br 110
(br 127
(br 161
(br 160
(pk 6 17 0xb71381de6b94280ee5e5f6733439cb9b6a16590ccb7ec6675c1319538483b6eeb2a971a4c7305ecb3f640b7532ebfec0ef2b94942cf7cb17438f9a5cb75125d9ccbaa128c9453d)
(pk 9 24 0x8a45191ed3d99c0619d1464f618070a0980f3c6b1af1c0b0cca1171219e1642d0a2db8d96790e16131da8405b1d9a3506e6b170f70c25324b99a4733459232f11b0ceb84e6bb901786bcd161a64059ad062fa1b3ee27a30769fd0c77b8744c712e4bd8d6780f96b9ca3fceb1266b2addf545069e4929c84ebcf7b93d8e852489d459543e441a79f64a28d4d90313d1a42c4ccb3ae693ae134935cf0fb332780de6b74585214276eb3c0a5a45006f69e9ab74be2d7b9ec647bcb0dab3ec275bb3987e8501814ff42ceb4f17d0b8a3ef9782d8bba01bae32d2f1b2f62fb1f2d13cc7ba3e41fa48d525645ff2e34f6501624d851179271a6682f121699842be2ef598d1bab60c97b3c2ff98ea861128fda0e8499a25ec6bc69917edc2d67fdb8a2e3638bc5a85097d932179a313c485d45f6c1a36c769b2a7e072e8cd1a0cadcdd335a6cab717bfc1fbcd15267d84c63b39c47ef294546357474885d1921577205f4572cacbc7dbc6a2dbc31ba9906beddc42e3f7149e7fa83caa6ec195b8e2b6e20e01db8cebe20c5e86a14501b1cba5f28b46fbfa41add0de619e7f9bf))
(br 175
(br 66
(pk 7 23 0x57c76ac23eab29aa2e0633f71215b66598e9773a89acb78b36ee2a759adcfda4d162d40be342a881d45a9d44e6af85cb31d03b8d00cfbab248b0b9fb039ac32ba33a2c5da24ba4df825baca075c52749510bf924c27ea0bcbab719feb745a73e1909b29b)
(pk 9 24 0xce129245a8b96eb8ea14a77bbaee275ae9e59791fe37b85e2a5de5aafecd5eb0bbd6f2dda23f68d079f0bbdd1cf7691f9170a25d0b7117a5c4bec7fa0bd53a4a14a7171303bd545dba974cbc42e9670fccb53adcf7176b038b482d2d532f36c7edcb8b638a5f2335381d5c0d7977149d22d199740eb759b1a5566ca08d93f1f8a22f7afd44517ca5bb1a8a8e91688aa973da5bc58cbd96070651c16c55d064d8ba516592fd617e2de7dc69b745d5197c93ddaa1b9219c744c19026dc178c98ed68e5bc1bc8ae6b0cc511d196717de71a59bf61fb25c67ac0ffdc76366b94130a3f68a1fd1197c915c138bf4eb2fb4faf5e89323a2edc93f26680f27e6699954ba2fd165d3364c8d1ea142f127b97d17d6692ab1dcea7512ea1a2c9732e296ecbc6d99575d6fd907ea1d44c5edc600cebe900f9cd394e5fa87673e6c8525db67d7ab28950a3375a4afc4ca23225e3b32cfe34b3a0a8d38321741f732bd481d293aa6bd581fc7425e2e55619a74c1e3b0ff4453f2d9c3fa2d9633b51afa80c7fc93fb2b99dee977b))
(br 189
(pk 9 32 0x1a84ce69d939719e842e97917875cc3d8eb5609f3328fc7132c3704d1d430bd7332c42fb01a60f4611ad65ce1e942978ebc59a4d62632e346e6340cd2b272f567e2c92ebf6aa1813c5996d59fe4f2cb3bcc066a764584c971adf77130e75dedee19cec2e72e136abdcfb921f78d0f9686b599f5d044ad5a48fe13e730e978b5ea0339e64b222f9f542e208bf29947ceb8d6e765413ae3f80f495d5aa3fb9c7139ad2d591d0679c3ef50b86e82cbcb1cefb6596eb2036c8fb650f9b68b6aadd149f89c66074191ca31e828669923814374758e8b265f6b71b6eb80fdcd57b56af85a73af93f2fa093e2cca6a3f9d709a5ef51f6cf8df4bd32e701e91d9efd1831d659ce7cd0e6b1fda6c9ce088ebdd677c2e2d22c2fcef31ade6f65084c71458f88657c9cda6b8c42a125e7b1d93ccfe442ee66871c6416c894fb4ecaba8fea945833cb19e60f3ec17ce63d798ecf68eea82e37a7)
(br 98
(br 111
(pk 5 18 0x4bd33634755b9b61a06c18af3f07457c74503a8d156ca2dd4625270b44e07)
(pk 9 24 0x2291c816da898775cd5a71e6e93a864fd94e31d1e0bfd0c7b0320df872e6fcc6eb6d5a107df9e69ed0c0744ad075929cf6a1238fe6a1f5fb9d9628bdcff59798e2e753ae60ea0b0c55b9a28b0e1928dbeb3d60db821701ac8fe3da26251661ae637fd669ca7676a91df3266dc79a83a4837fcb0e299397ab156035b9f506265b891069d1c36d42bab41d33acc52891c52c51fc711ba80c6fdc86a25bb58e309e95fff68db2cae60b89a19f40d4649f68b042361f7d99d320332ef9ec260bfb94e1b8ff99d5c923624ca43925ea6724ea94e32b23dc37d50f8fbca53bdb0e0bf583fbe38dea36cd85a3386b56519ed8f0e08cb05ce1f24ea9ea6f49eaf30cc18faeeb3cd6ad9cda6b715df6670f9d7eac73ee9539ee2edf3db582efa377e264323f9fb3df2c17839876584ed58ba90fbeb639d7099cfeed24133c58ecfec7c7d95c5a63a39ef24578af34df0ab2be1d32e70187dd62d7f7713fb2b9c62e3ba6c107b6c06b715663bec8a5a3331d5cb76b1144e198b1fe19eb7f61e883c422ac6eccb34538c57168cd66c7123581bce0dde6a381ad575dc45e758dba3ea069b23679cb2d216c112f36dd0dceba25103495c40dad8737))
(br 91
(pk 9 26 0x798e5f43044bcb90751a672bc51990c8704ec865c4eaa537c2eb8c5a3f9967d75cb2733d9b6f369d38eb8ad27b5fb5906b46fa3add941a5743497f8ff295f6c1c33beba8482cd5719ec825ba343eca6c09c1a716f426fe97a9dad3c1e9b693425bc52b81c9709dbfa9e2c5bb28ab0b0c27569ac0e2a1d9059f63fef3738b46df187d0a52a9de8c6eb062dc9eae491ffdf2e3b90b88dca79a948a87161691bf3fe436e9c270b9ac26850a974aa81038140ec57589f5a45b900ed7062ac5a4ee9e8c6c9700c5c46b388f321ea5e3fe5685749d73d9e633d513e0cd2d641fba286dfe06b7b1382f3a70ec9791a7b33a3ace665f0a1d802eb51af23359a188dc9cc9799675c36f6157aa1dd5967be2adcf2493727b6a87b5a09db66957408dbb70d7420e237c81ddd128ae6bf73ae03ab52e49153fcdf3595dabe63590aae131ebd18d80c974bcdf1b338546b7b1ed385c685ce8ba55a7ed72073ae39ff715c15d66aa9c4c75c3a2ba5c39f13367b928ff3dc947f89ee9cea77b8ac159)
(pk 8 24 0x831eac71b831e9b67f94a3d86c920d9614836b0dbe353d09f5ea2d6e99b044befc06abf91fedfcba7db9cd18346d1c539a343db5db80a3ffe9cfa081a8ef26dade161dab7ac39a25a225cec828e2eab83ba25586d90576892e368d28897dd42d2065b68101ece632d75434e7b80d32bf108ecf601614db48980b675afa2d6a8ab11adb355a35f8766db2f5b74f4683528a5573e8bcad41d39055a272b426e77b8dbad32571b627472cc052b9eafcfa2f3ae5284e474fccb5aff328da9e8452a9fc839ce2127a9c86660745338f5946c05facbf566fa4b96eb3ec92263d8b))))))
(br 139
(br 122
(pk 8 30 0x57a3505ef3ee25551634fb77a4f0c25591b433b8b1bab04b34b88bcf252db95f3f05eb89b5b64306f593f432df3f745bd7a89ad2736b3c8c46d690f57bc604ee2b7c71a44d5e0936c72b494afef08eddd60e6a36b7cf61743d5ac71ede31ed5fde36b34c71799eafeb2bdf60ac6131edcec361278cfb7163c504c33853cdca7e8110972f8ebcf199edb3c8b916dc40e7a168e8fe85738df99e41f13df1055e06379459492534d048be5f6a609a28fbdf2cabca992d33556bbd8e213d9ac03cf9315aa656fd1559180eda1d9b2b564efa209369aa852625358d59faf174df0ec508d13e53c1d8265cf3c336924cc129fe43357b3e43b8876137b04bc6c733ca38aad2d)
(br 152
(pk 9 22 0xadcf54b56b8964061d4af92ba2a8c81fc3419b4cc86be493585cf6af19bfcafb9171938388a26dcaf691ee17bc8236519ac5a8b0bcd40300f96419201e50dcd66ab734c9e786c7c7d8b3bee4de250f9462d2caddec3b2c8ab1fb92fa86038322018950ab725e5f417da2edcd266921921ef925d91ffbaca3a36f1bc7df3e995c8ba46679689594f638b54375b87ede7c6ba3b49a654629524d3261f3d86e2111c2c0d4975b542a5541ae4528945911b446223b7d99e935fe469c9638da287ed2758ba6c370b9a85564375259ea86783e4db37e2c17bec49375e2cc19deca5187cdb05e4c99276e35018b3252675ec5b54af17a1390bde4fedc59ebcf048cc3e51a0c8a985336357a41541acbeb559c59b70dc426a41933edcb29ec8332498b91467e5b558d7588524f6d60bc557ab41bfb56ef46c6b786ccf16779a8d88516b7af4f)
(pk 9 34 0x152eb9b035cdfd8f3af01a794d72ba8e888ce9222b9d35087c7f0bb7d66930a3f6bc2ea94982f2bd4417bec46895d3fd26b34f0fe270fd8bc8946767b04a6cb7471d145235ce983cdb42c66670b8843e33b7574a32cb5126bd716ea29cfae573379ec4a6a17598dc3b10646be147b3ed669336e515e766a225349c5812d4aec9c0a91897c82f7d11826b24a2e782f1b5f13c65ab04be8db5f1681a320198da2a93cc3fcf2e38e8b3eb6cd8ce1bef5d1e68545a551e6ae94a7b00c8b76488b670dc9a1177acb30cf9147263ae9282a279add498b5e44a2314f2af45a159cd42b90c88791764ba258302f36ca825cae953e602cdb0b94a2132f90daf803367f85c6721fa097ddf7d994beebd79231f6055916ff99b6b0c3b516fbbd0cf320c3fd30f9aca549c4649a78b579f10b5652f9525ffa821128cd6e73b2d35c677fdcf07ef629d998d0c97fc85a5f8a408ddaf1f96473eff29b4b3c1314326c22076fa5fdfcd34bd7a4fe67fb4b7d669324dbf04df5319c461283e4f31136d2716fbb7)))
(br 109
(br 143
(pk 9 26 0x19e409131c15be07779fe0963b39a6e5d33ea1af32bcee2006471e0952af4f04b3ce5c4648198171c88d75e4f4511a862407939a61e36a1a08dae846e2fb2bc0e7cf890fedfb899fa4aeb0a82d311d587f63524a217653fd52fb127c735b560a1d62a0c0ebe04db86ea282072e39e0333e5ffecfec06697d8fecd95d8e68d7cda7f84e1b93a2d986ab58aab702c5d49640367c6c831b8b38e0e766092cae966930c1ff2a5bc3735c924f0aa769d58f63db5421ef498607219b35bfb00d756f9e5b994cc0e05458ab7f66b2226cf77a143f57565d236c920ccbccd67b0f8e2658f7be590ed2e41f722844dd10ff88a09a3090731c82d3c866d5b8cc25f637a483e246dbf425c415864f7cd35d7b2f114bf660280a1d1fd0f459f63dc4f371b3f34696cd79f3476131bcf08bbc872bc2f02b478ed36f843abd3c410543a947)
(br 123
(pk 7 17 0xec6c36db418846ddcd9436261b22754494123aeab4ffd580e2e9b3c65765417ecdf1fe8f0f0d8f83e04e8571c7209b0dc9284859781b9baf1aac1e881bd795e27162bcda0b2b4d1678c42fb)
(br 151
(pk 8 23 0x6daf6f1c76caa909afa14cfa1e65efb6d5ae2fed24fd975662ba1e1f778aac4d94c7099f60d3ae85197c3ced1433c13ecd98ebe3c605476b09c1a3b107a2bbd7325d7238bdda504cf9f65f9204d74f66d81e2c4887a0d7d67ea378dbcda54e8b3ece0f034482766a73d96716be3ec76971b4aa97a6d9f70a09c5861076ebe65eb30fd1433445c59dee130da0c9868b798487e2553b4b2aa471bdc974903f2c83de2e3668a8e19d1c4e6b026248b8e36a0f01ef77981edcb71644e0c7bf5cf)
(pk 9 30 0x3ed53ed0f516904c8a7dbbdab228f8dedb1cd90b82e6cb4c7f1209746a23fe08ae054ca881c9c63c9d978cbe1fee8649034c9fe2686f300ebc13ef229090afb24916bd7492f6498b12f6ace7cf77182641fc73db16e27ee37c11cd43cb72ea0c5a2018f8fe2e8461abdeeef118c873f14e5d3221699ed058e850f8fe0765e6c536395cb7228617f680b33e87837a1458fe6373c363e779f64b9098ef66b3b2a59e9edff616514cf5d3e3af7f609b2f33d1a2357d6eef36a13d9063e866b41066be6b3dbeda1ed583a123f87ccfa4e82b8a1997e385d9c83f515e54ab9e32abf74617a85e03c8d19e1745fb9f6efc722c9ca517c851c3664ecf15e02c24a39e6f0f9b2dd7c67fbe2bd4f6d3108ef2824166846fdd1cc71b79a8f78659436ba671d9255a5335a2c2f0687e555c4bb0623becbe86f5b3))))
(br 136
(pk 9 38 0x6df247112f8eb3ffc876539cbc14747f04e1573549ec3f3ae256573a4c379e5705fee4bef88f87799acd5fedaa8ea64f693679558ede74ee7019a92e75da55e6d33594ce3d79172f83ec88e6cff0db9f69b28f405dfb73c8f4889067a38dfb9a892d19ef36619b6adcf3142f65111e86e6b5157bbdbc471ecd918df4533449268be44619ae9fb01ecbc22ababd1cf244463d2f865461e1b26d6554b7fa926223e14c76193da6e6c06d569651092e1f37bd47a6953867a925ccd4fd0aa743dbc6c079b2538df986da5643fe4363720c987b5e2fd107cb452904f48c33d544f5759273b1bea626c714c49b1ebbd6e49c8a4c7b33a8d396e97153e446190f50a16bc72c6d14f69353b542f3557e792eef2d0dfb9ae0c33867cb4add44570cb284e7e49c319d2e01e6c7934d5c273d0c3e4b9ed2617129699e23ee1b5f2095cbecb66afdd)
(br 124
(pk 8 32 0xa932c064b9274ea25d3ec126d240ab8b2964b7ef75bdc136d13f5641adc894e04dbb28bbab4f6f04bcddeca356b5120c6e8788b75a6a77bd79941ac3a895c5acbc493efc99cd45cef37a0c5a36f711b31beb465e351fbbd5259c99662e8782fb88155a833d16eb88979bcd88d133ce9c5583794f32f112315a3632ff741891120e2d2417af0dd454c3b09289b45bdd8d3524e5d298cdd626ad0b42d2356a0ecc32f12368119bcd5a7983352232f923d77e786f41a48130e8662403ca296df3cf3a7048f819eb653d32b3ccbc7a92bbe4d55a17bbd8f0cbe1074524d8074f1f59a4ca6eff5)
(br 97
(br 111
(pk 8 25 0xda2ae80c37bed29238a85262e9b70601af893d27b10ae4231636ca267aab81db71173767c668b5d6254a20b2a95f6af0aa0ce7a4dce6d832ba67bd884cf90b2e899443352a557b384567090ffbec9fe5528ed2406af1704b7c1219ae9fe7b0b80f19a32a524f95bb7ae096f29c5a06d78cf83ab7099773c0eaf919be2fa4c262265366c99f529bef66fa9ccb8b14a37429be5f92dd168f9be15d748b5e09874dbcf110f98d355cfd713ec1f23945caea49977c3e36e5bd9964e3ecae32c167aa91a2d2ddb619899655eb9114912cbc1b0fa4916f6af1243d7cde54a48dcafa221e2628fbca7fecc1113d)
(pk 8 25 0x4c5925c09896741add44fbdf33c355e0975d26348dae5aaa27d99f83453cc6e821716fa914888a06e7a9e5144cfdf6542d4c1b9b49888b4f65fef1edbc7a0357cf6665deb4fecd527982a4e5715d4a7fa1e67c2f45df22c2ae4a91e8b879b9e8a3702f2eb49e9f67b778da1572d40d2e2bab93fc0a5733ef9b5e1fe1d40a7fdb877d629ae8754b8ae592fc3cb72facc9733df5789049117c46210dc459e1957b7a38b8887654577a7e7da8adf7c1af9a4fcbeb33d815de73e6f7cd3fd72128e9341888b71c3fb19d2fbe835304e39978f4835f1f))
(pk 9 24 0x45cf1345b5673ef321843cfd136a75cc13b91a9173f7cb7bcf92e7397475f3c4945424a549be6df679c986cfb72cdb10a4d42455cc4aa74999f346b8ab4ae12135c9575e1ad1f715ece03516ac7f0dd25e61f508ec7dc9caf05b16dc5f53beca66c937b5c86d299b1f6afbe33cd919e65710b4d2668ccfb0e1f093699c32df49cf40722a4f3dd6429987503bcb190cc0c14ea4271d99a8b0b244bee44fc9ac6719ad30dc42fb24fca2cb719759fb24ee20537a88d6bc0dc7df9a6f5e676e9bcd8ef03d581bfd185ef6aec91d6bab8b7cf1a4d736ab37815666b6e8a5570705a76190dc3bb7938cf8db6af24a3ec0bcd9d9bdd645d38d3356e86e2149c925ea7428b56fe8c4d3c6794a07755d6056e95d5a17d4a16511f6be6cf3498a1e6be6da685a492eb91149894265d33eeb6a2fd09e6d536526f2227b42ae5a4de3e2657daccf3b1e8c1c927669931b4ff5)))))))
(br 105
(br 139
(br 152
(pk 8 26 0xde596ad4a08df271c62d214ed6e1be78646b8321c995ed902ae9cf3b25e02cde933650b0dc3263ef0edec4289459ec0a67db864373669378de51ecde02d9571a2805d999f7f680fe45a63b9209d1a7437326b41b4a3196a161ba4cf6f267d0f7436490ff953254b9e6c8e8756c5bd852addbad5e78f3e69255c90a05ca692bcabeffa378eddefed57a0cc637b3e4bc9ec6f869d519246df6579addeeb3da1a4b5124953aaf2cf09aa7f6fb25e6a6c9ed0aef4fd9cd2a6f24e6da42a2d4756e19651f)
(br 112
(pk 7 27 0x2d056cd050dde3ecd92f4aa0552993503e761b01b840e1f90c373b19bae8ae478df635ef831c38d1b5283b0becd1a0b454d5d72706e0fe9a79e0cc17c0fdb5ca7e8c26d7a319814cf9e321546c16aaf23daa50efec1b3d5a46d78b77d8312598557659967472966ca46678dc5)
(br 194
(pk 5 14 0x10c362da695366f25c5de51166daae42ad22541)
(br 162
(pk 8 28 0x5982a38b57ccef698d855d69d016ccd30a94c71f98bc7fd0b31d6e41e73eb934ffb4a6983d15d6fb0641613526f0f82f931ab4aec0ff9b1bc96e17fcf9e7321b6e8491906535c57aef9f3b2d28614ca2b1ccfbcbe87d52373485f040bcaacd42a2549dcc3e534e8ff86e85a64de287a91f4dd7a080b20d8de649525cc9995350dcd80b08c76830fce7f4c36a1d714ebc98d0527165b90b5492e17dadbc1976fec6a07a4eb37d090d8a92a35a2b3d25157c9288f36a5a157d097f693acc9441b58621d7c994608bfe4363ea510c05bcf9b484e5)
(pk 8 31 0x3f03267cd5ad592ed54ea844a7b4575a4dffeb90f9bdde2dcd8b4ec0d0f30d86b1569b3cd8d14cf92ae10fdb82c55a169972c3f1b01b54f6ad459a2925fcc12f7b4e89e6a3b73f6f9f8334c4a812982dd38372dd603d8e8a67e1843ed412ee10da2bb02adab6e5ba5d94cfbad144ad5ac252ef3c699e30d3ce0d66e15c8d4953b245177b280cde4b9cb9ad26f2b8c4acfb7079f2b4df995aec87c54863860cfda05a54fd269d5c98da6f29935d79274b90e184838b2b454924b712166b8269925a61e7cecd43eef6aae37c64087d3a7dab9bd18ec835f638d946fa129359db9a705e485493559e7b2e9)))))
(br 119
(pk 8 27 0x4dd8e42916263ea21bd331edc762de2d4e4b80f9b9aa6caa2f515782f1904dd904dbf3c131b8c24fd462ed6eef09f0d883a077991c5b8db573d32e70743e6b35573246ec5d68264380c6fe11bdf6c166aa38a73f799991d3cd1c57f99e63e0ff088e6c7d8fc0eac88e9d92ddc71678e261b77b7877a60981d0ce7e0bd1de67b28f1c32d3cf16f8ed570955a61f1ccef0f71cc77d947444a92e3feb91da48d8d5f63e5bbdbed8f7a51efcc2af4cd30d07e28f48e5ba4e370de7c5c18d5cf42cd6d287ed267cfcf369955085e93b1682550fb743762b951878a304e51eef932f)
(br 143
(br 179
(pk 5 14 0x28bc9d4d60de852a765a6513617ad54fdd6f335)
(br 91
(pk 7 25 0x33da6efcf20db27b3b5c4ef7d906aacd3f287fd0da057667fff9979a5fec30785e67c373886f3253ab356add3f75b9c83cf6f7b95c7db431d87ea725c6f3c6aa750a7dfdb8b4c8d7ee9377b9cc7791b0bd0f8356a7eeb1dff7ce6e4917a0d35)
(pk 9 26 0x33e6e6a550e94fe6051ae988e329905f6e73adcd8334763954aeb31690ad94536bbdf623c7c18198689f8bf1d6667c03c151c197b53efcd4a0bde7141b9ac580eaddce05473ce167b39f8223c98620d1de63fa29973688caeeb43c0a1921db99797caa23c7b4d4634e0e89a76263dbdbb2e25430fde8ccfae2879a54081c9587867cc87a95255a0532f4723a1b3be0a8440db8ebd3b97a67fdb4cabcb2d5508d9d41bc91f7178fa43ed5ea756a2cafcf4757002c6e1ba38eb756b55fd9afdc35a2e746c32f8cb777c298e05a655a92261f667a1607a4cf3602cc6f986f540a2afbab4cf8b09c50d8d924e9c743016f77cd57f917c43e2aecaa4365d6e09d6906e322fa30299f0395ea463a39f663adc4a2ad3be6639f70a67dee707d149549e6cf09f786fc88f168f831a4de9fd0cf0dc6fe97b78e8799f5c67b073a956a3dde6392628f665eb31bcf73a0e19f5de7db9d32f9a6b56a3d527ff3bdd910fea8dfd8b42f5a69f9521aeb6f)))
(br 111
(pk 9 25 0x1f653fd0924e72db2d3035f554a65f2adf19f3f8e92069684e0cf3e13eb852f478d34afd3d84c4827e7360929618d92896fe66d1e9fbad26e725ecbc34c92744e15ead579a9c761970895723e2a9b2942a9d73c9798b44a195175a4d6207ed3f52a574eae44a67c5a9373a8bec1b9d9ba2649f543820a95e32fa2d55cb49e6fb1fffea7e43eb3edeb82bf3e0a8958a4c27ca7ba48fe3b0992ea75c53f75a4dce12f30fa0d4623197eb4cf6e125e6ca9ca36f1a47e7d8f72dba6e9695e3b6ea9e18d2d5fa8f075e6a26dd61dc98362a931979fc9772d3a41e016511579abca61232f574ec924fdc0e84f395f626917ceca36ef7519527a30d6e94c69fb8e5ba5ca9572ab5981f81a5e6ef391eb78b23fdc36e76f28b6465e2433371a6ddd61292e747c180b675ed9b8edab1fcf62a8ff2621c7b40cb3764130a1d5464eacd6419aac903ab719087ca65eb354aa5399fd133545c7961fe949a494fe6277ee528c132e9937e7f5cf)
(br 179
(pk 5 15 0x7d10f271bf731d466f35430bd4fdc2ef798eda6f5)
(br 159
(pk 8 29 0xfaa9132f864b31ba852a05499b27d9ac5a7e7d92459f44cfb3541d88bbd328c9de10dc78079e7b0dc378ff4fa3e6ace9377ecb74018974658b53ed68261a098aa3d89c9834fc327db90a592fb70b3e5bc6143c1215eb152aac13370fa852ad343d05ac07e6feadd3f75b2f1168f36dd3e899b27dcf06946366c48f832b5aa1eeb25dc21b65f145a1b3f50f0bc35fd8a35c9c2f412a34fc122dc489a2d266ae72f8a38a8f0ce796eb370e99666c28f3fac92fa4ab4c3fcf45bad5a5f0c86ec68a89b893ec6d14d463db9aacd7d5ad317e1e51967d633ec74fd6ead6feeb168bf0f28ccc1b8245ed51b45b9c14a7b97087550acdc29b84b4cf61345b546d5e6cfd2e4660d1c47d9a2b85a6fedbaeb32f169ad1)
(pk 9 28 0x8ea77484d0d1d0f2a87daaeb5c95e23e7f99ab713edce4a80de641bec473b20c46bcf3fe30cffa063fe9bc2841f7182a47ef739ea3e57bd987003f8ea55b150b1da64f6eb6eb9c3e0f99777b3fd64826cf1dbad0c5d8bc8e1f31df6e7b30757db4c1264256be0d1da925aa833e84f1d6e6a8c8ffa16e74c9f6eb41107e865f1add0cfb73a16ebb30f9ed3f5c6de3d60cf33651f84d81a7a91c7dbd40fcc97a7497499bcb27d1f50bac379e7b5bae74c8f33c957d833da091f3278dce26654550cc56a1513f83568550d7c83af1daccd9be890f2a87cd5ceb1758efc731cd9016639bc6f3d7237bdb4d5a8e6798f6eaa33d5572b7379ac786c7cc75733e1f0679c304e0892284b4a55a6e71fcd9350cbe34dca90fc967a0907462c8f9f2497a750b4c894256a9373badc2a76aae497799a744951bb71ad0a2ca77784df61b458fc199797682a66b)))))))
(br 160
(br 95
(br 119
(pk 7 19 0x1f3db3d4224bbb5ab5623bc18b42e693b9ac055f0bcfb3b1df9c453fa163241fba6e27fb4756e3d75c9fb27b209f6594abdd1a051d97c3bbf17419dc4c771d9ed72192f8ccf35716391a833ec3bdf470143bc76991a67c3293b058737967afc26953624c4dcef72aadc42ad41a5544f2bf515b955026cc74753)
(br 112
(pk 9 26 0x254259f4bcc3e7b0bffaceba04f9206fc4cbf2fceeb42e84f7e84bf1504a6e2e31213f27a33f38a5098136749dcfbe3d5704c2c5f89209ebec7da3a2f0497e2a19d4a128d3cd0bcd867fabf0be28cebf2305ce7df338dbcc9734c316a38128e08e27fb4a8b4d936adcf34bef22e2bc542c4637eef73efeadd44da2d208bd1442dd1ec2736addba82262ffee78baceb902624fb511e9b5177cbf232f99aeb499b2d66f8765bb34482efadd3f7d0fbe3428d6fb5c81cc4aa9a44e6fa346cfee8a49ec17a8b7de8d3079cf8d9ec7acf914146b0bfac7f6ab7e4175c97041ee75f8bb1c65473fa5145ea700a76270cdd6be02a382af6ce4539d972f837bf014ee16ee2f3e10b9d721b8da177eee1f3d8f5bef77cd49c8e87060b8f6136b0f8d93f5bab47ae93672097f5ae5c77b94f)
(br 175
(pk 8 24 0x1da3a47538652a155bb3a0c7f7396e1af4aa74e9d74ae96e8b21f8553a199334a3bac4766e7f19e4b9dddee19da5de288c87e4bf2fa047f7385e2e2488ec3b8ccb69a154ece8ace6b73ae9519d76e7418fef75339692a21390ba4d97385474371ff4bad26530473a3ff91d8aadaf73ed685c70eaae8c9d475a63bb750bd1564973452b63a9dd505ebaf43feacfcb16356441afdb97e35bb89c095566cb4cba777b13)
(pk 9 30 0x6ff5b5b9c6c0e8585c3ead6ebe94525aa1f097cd3385dce2103a82d91c6b891cfb5b0cda6387a26dc7778c27335ee2ab53a0c472fb487e921b8109b9ddc93ba09638a98e2e09ad15c7a9e230dd897ae86a623fb8b75d30d457dce2f8abac131f8e25db4c2ef32eab43bb929ac43e72ef727c106747219b0b8f44b1c2733b84d8d49fab204e43121fa1572ee7b7b99d5a4f5888c13065a4086cede675cbe4ba75aaeb5c88546fcb90d90c4de6beb721bec5fd310826f6c77b93dba33df855621f94fc8ae3beec51370fc05b4d077c35e941238542638c7f02f823648497017ce5564119d9ba663c19be7aee0ef7dec5f8ab119d37f21b9e4671781dbead2e335bcab57efc674aafc5aad3ae823d9d1be26831e8f886859d763a2ef9f6bf172c7dc8a463ec67869b84d14372387c7f5317e2619418ecf63651ee434c85e69ba9cae770faf5c7142d730ca4b391c7a7b4f93))))
(br 75
(br 127
(br 143
(pk 7 20 0x61d26d325cfbb709a0e049bd08ae5c70da88e2f11de324ccc6db89378a0abccdacf9f73a355fb2faddf3e3233e299ed7270d1c09f6360a358da292fdf06e2b7e88d28946142c6c0ea26d19a789b9277c7673d4618be8e6b27a29bf264dd533219b1c113c71027330aa1db98d062baa9f637)
(br 59
(pk 8 25 0xfd81619e77285174977cfbcc65aa0cf59a4199bc990d5cb8aa9e6554cb559e6679cfc33ec1e78ee3e4868d7390d3fb72dd1cfb29f7c7b42cf1a7e5d975f3eeb19b74cb9f647499541caf4f0bb5d695aa4b8b48d10314cccb954f6d34fc0ec620b6ea30b4aeb63aa4f356e590dc692d0cc31545ad2d079264ccfe70391cfb2bd1d5bb18261917c189bc3455c4f6d36e9d0f06df3efe93a75c0ee921cfdbf84e01ef3f060bd54570bcdb1691e288df26f976c63f6774bf6fe7da6eddfa1d4dd1531a5e83a33191e78d17fcbb0c8333f7584e4e9d70c8f5d4250e057b84f0e590ea2a97a5be95240e7edcd5f)
(br 164
(pk 7 23 0x751ec2a8224c4de7de7457facf4fc9d5f41abc373aaf5df5bfe5f4fca1cfd85ed0e7b8765584d1d73998aa399a5318ab67abe89a52dd7d020cc52e84abafcf87f6596ed26691ce684947e838b75f3da1f91dd21b129f9bac649f9df15f6e191681d3c122b8bd9e636d274799d464eb8559ebb48db0786474074567b9)
(pk 9 23 0xbf3be6d2fadd0fc66bce7e5d0bed1db96ebb19c14cffb638ae45d839e315cbe863fb2e7c6f6d3f21c991cfb67dbb70fcdd45d9b6e8bef193a9e6d126784aa80e095f833cc25aa1fa8bad0ab903adcd18257623bc64f1e3fa1e35f192ddd6ab371876fb5a5432389e36301faeda4b75c6e61840add3757cf1826e7caa7dc702442d3157e645b7695c9566e5c53c1c6f1b1e0ebc1209471a31b8a933f65127e39b4aa3ee0caffb3236a6424bb2b8bf6a7e21edc5fb464b9af8be267d2fb972e6af5cb4ae7658fe4ca88eb84e75aa6ac753f3689d15cf22fdb22cbd34b9ab911dd54fedc33c745f82471fd725d6591483a912199736e8ac6d62dccccd05e2a02892dd3cfb447f2dd7ae6d9ec7f2781541f184d1867020cf3b7c337db91696ec609f2095d4688aae5f1699a0e914ea1c6bd4407628bcd56317fe93c454b8c841e3afa389dd2469b64ec55d17c25b4125d4fc763fa4875edf4a134e83a3f02657b3ce96e76fa6db937511d1d6dd3f34a26a12c9770a27))))
(br 117
(pk 7 25 0x19e11c14eb59ba64ce6b19ded0a119b36514a61e828b4378eaf17dbecf364ae9f8b464234533ab4a6c7358b55e2ed337c327bfa09354f1be468a6b698cd8e4f9308ee4c639da99c5f193d8f5ffe4f5c4df63358326bcf1682f33e98a0f637d99ea6af34feb1c3783)
(br 152
(pk 8 24 0x1aa9fa161fae20cefebd14824eaef92bee4bf6a698b846b753ae7748a5be7d4816f9454332e231bbf3ce7860f350b8920c6a27dc7a2b96f0c322341b1f7c1770c55a4b54ae12939b54f9e6a79231e85c2f9b8d57b0d2bd895fa4c23211677d9c12ec8df12dd9b83f6936418477e766bd3c9b8261afab4b9107cb2f8ec277f646b76161720e74329ba4536e7b6e84e9f85e8cd02b96a99f26f24b2f234baafd864bad36223a2e3982720d4d37177621cdd933c12d459921f9ec6ebd8cb119eaab895f4ab9266b56e6941d5f2e31ee758eb8814fb330fc235ba9f681154dfa71196502558fda87074be5c66624672fd3a3349d36f964e21744b1c1d5c4669e0bdfda2307152ce7b3ec7bdf452fc5cd69bc2c156b218736ce9b9ede6bc9ef1fd)
(pk 9 24 0x41a19ec714cb9cb20ab6e87e44faf20a9a56fc86b7118bc172999745538e2997385ead9b96e3b43df21a4883dcbc714cb9d5a17886a412be2b6fd5e4ff30b7af2fa3a17d25d109ed373c893c6579c4bf99549a54f33e4fd04a579d0246a088c83b997ea64ad8847be3b6799f376e92a6312578a89eae016fc66dd0cbed41257f70c6246dc1b2730dd059ec165f2b9550cf49557a155aa2192f9a7e893f7cc03a7bea8b6c17c19e6133f33d54bf6fbdcf6c6155764f2d196413aedf37ee6f2354f1f95e9917516855e5147f0e2cb95fe63db2a12a15509373dfd241a19e8657472c543f28a544282e5cc8ce0e7b22af83212d48305107458c532ff3b480fef6e6c3b03306bf0ba6edf26e76c620d4d9712b7e6adf18cec495c0ca97c9be837927823632ea0c5a746c9cdaa08d9bf45321b95cf429c1a4dbe093d08fc9769b95c2e0e2b85c76195140afca5151bb06be37fc95219429cb885ce7abf8663a293cf1a83c716290dd714320c1c2ebffafb))))
(br 85
(br 127
(br 97
(pk 6 23 0x42f7d9dec49ccbaadcb8a5c59956a885372df9c6b44371ff39f39cf6aac2c8fcbe7b8305a3f571ed2f2e38e67c2d8aa541)
(br 59
(pk 7 18 0xc6191563a9cfbea83d3f3dd710162bad7cfb1e31892e25f69815e31aabef605ebef77cd266e22d335d612bb3eae25fbf03914cbb1d6e1903a79725ccc92ea2b739f4a81ccb976bfe76a8c216dfa83c66abbac3997f6e35071ab3e4fd41f8e4612bbec51552e2beeb32e071783e2bb5e7355a5e6579ff4cadd2e452c83fc68ffa1663f713b6e5bdc8923c5a5bdb934f83)
(pk 9 23 0x4de75cecf3dadc6d42859151a4f07ef9f690cb9d159c9da2099ed42d601e76bcb77981df3e6d1bdf19c598f31dc826852e8aa13b95ccbfa24c97c0e2d237e69263cbb18f7c1574b5e052f9776e17d54cf91a332ecda325c84adc8d36b1fc8b75540ae524be192ed5c14e6bbaf5b95c7f475f3497bdc32cf03a3c2bf46d7d1b57cc704054936bcc9c0709bea78575f5cc6eac72a8bfbf83aaf1558c5719102be6615f4b7113a26a265a4e8136cb2855093d1d6fe97a5a2fc78aab71a88506e5266d8fefadf31a3c0abb144e1e35f32e5bab841e65d3f5c99a55638548b6e07138cba7873ec7570281c497d8ea24b873695524f2ea162a7e550cae28f17a45eb11ff572b75125c4f9232e0a553557a4dd6bb12ed2c60c97c713c673e82a2556f9a5b896fbe369a64cb954bbe72049dbf02765caeb9b717c14053ee1467738d87e7da9d9e32fa31aaf147c76eb97d2a827d2e39a6276bdaa4d4e711f3554becf3ec0e8a352da21ae4d8d4798c42a72fbc61b714cbb4d2af8caa3711ecea29f062a88d5f679eff51849941df93d14c6da2f)))
(br 97
(pk 2 1 0xbf23)
(br 123
(pk 7 21 0x57c68bc0a46b1c46d57e35df7f69eda85e499361e4ae958f3ec65cdbcee6bf6fb38971aac47179b4dcc1fdb80b02b9591a8db4ab3c982e4ad16305c4bb3bd926bf418c8f674665daa8a23792b85571168933d81c47a6cefed04a15528a1753ac56413f41fb49b1f54a83352bc787fd4ec632e373713)
(pk 9 31 0x19c213664e6058a5fb77e2fc52ffffc178dc2fd9c4826bea2d21bac87ca25cb3ef92a214e9ed44371fd15bf9e4522a54d65fe7a745889ae4859cf75e09cdfa910a555e693af163c2a69ab8b9bedefa3d9ffd813557ee17349bf247f0dca85432f7820dcc93a551336ac5f52a190389ccb827939767dc73ebbccf6826e59c6fa2b3b3e0995fddf3e19d54f61369a3a7b5e6b9af1159c8caf34cb7fa07677cfa3af3bf15df632eaf17f204e1544ee736ac47ff2932ecfa25073c13a66b0b8d617f73ebec3f3733dbe556fed27038ceae1b6ff90dc09ec2bfedba4d1d3ed5a07bf27e325f8a5833dbfb5f2fde4f66d47bad265f3ed76289b1517caf371fc57e70dfba5e3d9a6df49885ce5f118551ecef70dc8b372fcfb73a4caac3709bde0c9b87ff2953d86e6cbfd519c5e84d46a2be0cd9459e830f92f42937f73db0e2f9b6fae63c1785d3765c6b2ef1c5f276c6090634e3ebd558b16a5567b1b419686b5e5fad02f36e7caf2fdf8ba322b4859fdcdf56c47bbf3697c35af83791310ad4fb7bb1d7e368ad5a163))))
(pk 9 27 0x49d5a5d14c83863c89891f87aa26a19d50ccb493e6452eac446bb0abbf26434563a0d1c33b6de6c387e79b54ea850cbcac8e5c49c3552ec2a2d20d1df628cdc8f5e21c58104c8e73f90c9777214acecf05a8186266a0bcd98d3321aec0a7940ae4cfa89a9f636daf9f3cb3ec4b8d6b1c0917c53cc1902adafbf033f219511b6fa0c2f39c8fe70c2abe2aae40abf19906bea25d0bcd55a2e91d5abf8a818f1ef06d66f8255e571f9bebf131ef54578123eb48e04d5e0c2d49bed3cd426935cae35784c32fc6e743e7814cf9adee938ab148a8e35572163d8e4f218659e46ae8577d91dcecf2057e0cd54109451e73ad64163a341bff6a22a92f1e47b68754e83adf512a81cbb5f35544d519cf178d5572399767a88cc0e0520f1c5a123cf96be194ffe7caf28f9a4c0ecf1b6a271155bfea987bd704a74cc7dcfc2baaef8978f1753c8f853d1b5251d206bcb23faa5264ebdb5455fec87e43a99e2a5d69a4ef9f19bc8c8aa8b1e3f77))))
(br 165
(br 95
(pk 9 31 0x17c5f41675fb2a295fca0c4f1bf5167856e4125e2ac38df907acda7b708549bc5650ff9aacba5045f7599a1a151ed0574cabb17dfe2fbacceca17b1756408fc2c9ffb713c25bf92ee1df0d257fe9befaa62490fcb3b28c6c305e2a09fe0b8bc2a6adcfd61f850f7f25dc3d653fdd68ab17d3ad55761b2ce4619db30624fd7597d945a8e977fd8bb6f2b8e75d697bb54e7418692a60ff042ad257492ab2ffa8f5d2f70397edc8279491fbdbbf3c951dcf46ccd7973a29f7bcf1a4bec5f73bdcf651b7c8bba668cd628349c46ef33cb53720bbdf65bb796fe46aaf6c831b9b1066d4d8c3d178dbd4eb4ac51e3556934eabfb579f1a62fcd34679a197e7fec7db9512975fdacf1d9a31eb3e7db451b42cf352f029eddcde233e9bdebe40af5bce534b9f7c0ac9df618dff2ae79927d43ef0dc19063ad2a6fd4d185a7a6cb48271777895fdb299754ae656f794f1ce83735cf4dbfe1b964d93f6b16acec924a8582f41050ecd9ce2720a8dbe4a8ec37129a3cf05c950563778ef140bc54fb4509dded55f118927ff70797fe80bd9f4dbe85bbcd98317fcb29bc0af9877e791b02badbee1f78f)
(br 90
(br 127
(pk 9 26 0x64e207428b2cfd56ac069c486cbcfb208a92e1c757e6431f98f5e924163bfd1e67a0dbe4939a5d477ccfb7cf8930d0651fc62aa94dd435920e3c831f8773a414b90dfed48372679b20749d1ec7ad1aa32831657d7319974528bf07ba3569dcbe7c1773b2f39eb467824746df607eb26b2ec5aff1972186997be7cbe761975f197468bb2f877ab28c0f0caacfb33eda20d7e3c159390657b4a332edfd91aad16b3f74fb3ff1efc2bc540f0dce7b56815aa73e3fec70f70f565d3fcd3dd35a3d32f7ca7dc781d41e8c2dd3f60d6a99aca9d2ca091ad5864bb16b1df3e52ab53cc7083e19742a7d87ead16b29063c0a7fabd249e7a2bcb5063332f4308d6d8ea7db4a3236e042dd52bee425cb63c27969463fc5e674365dd0b7d4e14791f066d9c28f57997947ba16b69abeabe57a3d762bf750d56288aaf7a93cb45d196382aaa9390ca30cee82df35f0fe2f8679caa076eabc9ec77ba667e17d97c785bf3e13d8e93a943f6aa0be7cbeff41f9)
(pk 9 32 0x31beaaa92852fdabd745119b169765d36d3f0fda67b17c379e4bcf6d3f8c8d25d04decabf20c2a6f20cd945f53eccf39fcc0d03abc8caa6f1d9f62aa0a28ef7c52debc33cc36a5ca33b5476b10baa51d61df95edfe13863c5f6eafce7868220e1ef9fe67aea8fc83eeffcc0add2ed3770b4c6ccf95c0ab9fcca36fe9d4099774972ef3cde3c9b699bd94cee13d9c3ba462fef91e519ba6dc2df6fe232f8ce29a8478e3ce1a29e7ced328d32153563b77d597865e23698fe596adebe4cf9ec1d33a6e6a53b906e1f791fee114d9f62bcf5f30fcd9ebc185deedf235724ba0b29bd7e2f0cbf3c0ed363bd4bae116a3d7f5a08efc4781c5ef9f3657e8eb567b77a9ca56955a6eae95eae47bee0c87aecb1468bf5d7f9e59791f0423792d2a5ab698b83b8fdf23dbd3c41c797c339fee7939ecd90cb29bcbb0c6c2ecff2ec332ec773a0c0a8bbe2fa0c8c83af56b3c2f3d))
(br 180
(pk 8 27 0x251e63d0c6c4a5f4e9f61b1bd49dc7799067f39f2a54fa9ac6b265e72a4689dee0754976cf4788d277cd2e8161a1d5eaa7f9b1aad8ec42d97a7a8a95e368a8f7a354ac61a75a83fa56a5bc31f3cda99f27735a0fe86c37859e5ee36fa55625d33c8ee6dec42dead56398c2f7335379ad3a573546e553c990b9a97d0f7c7b1689ed49452ee6b338cf9e67c327784993626597932ce00b836aa900fc9ad16bc6742cbb4e8ff9ecde33d7a64d7abbf)
(br 162
(pk 8 28 0x1941c5dd32570fb2b9a4fa61725fe6e722b512f377f697f04b98fa2df30a97635b72f88c0f5eb13621f92b855061b6ab139c963dea0aa780fbe3555f0616df8be9d3f6482ce7c3515272ab25ef8fcdfd80b6ab9c8d3585dbe6d412bd97bbac58c3b8398c778f6501f7da5d214b0cc68bde4da87ac5be5711a3c9ea71375f2bb2f3953ea2fe0de483232f9978bf1ec73f283c18dbf4ac1a14d617016556ca4bebc8d1a97e2be9b5051eee41d495283eaa73e919f77c9e75)
(br 99
(pk 8 26 0xf310792e7f98fffb20617758851f9b484e0e8b407c78ff65d52caf8cd27692b99c43b4a51ac50a31c79978bd02f36950bd1cc65a3edcaf2343ccf86679be3370bddf6c6d0c5b1e63378ff2aa15dd97c8b2231f8d58be2f5dc465737b2fa9e62d7db11a15537e05ec788d634f31ccf4791aee4f11fe5eaae3b8c9bd94d6df5f904ff6525ccb01b85eed51999a87b7d529baf91e467517cff19788cba2fb594afb67542fd)
(pk 9 26 0x5680fe66d1e41dba7eca86793cf3d0cbb2c97d1e0cef9a5637b81fc158d8e864f3667e53fe1b0daeda85fd79ff7941352797cea19f066cd7d40ffe9d30b9ed271fcff0a99a8f7b8d65565dab5bef718c15f4754dd9e2547e945bdfbd42e6b6ad51ec2e8241d5a9c8d1baa6e2d67b1e19a7e443afca4f772e6f21a75bf11ad59e10fa437ee4bcd685af1526f2df9f0b4dd4da418db19278f2fcd477cf5492865c3341e1bbf165f3e65e5d8fe6b23505aa6d6a2f457afc4a65d1eb9967c9185aae5f9aac60a06e0e3d53ea3ba19bd05ea6ad50288f286c8f995cdffe65da59e197cfb2814ff43c2a6b1fdaa1b83f420c2731b54665ddcccd8f653cedd62a0f5688cae1d4b4ff0ca79e679a3c17aff2bae6cadb56bdc4ad3ab1544a637098d65e31bc8d4954e4bebcafb99b412c3db65caf197f98f09fa5f53d446e97291e65eb143357aab9e506c70bcd5fdbd49e462fddc9e2bf915ebcc625ed631c143fe7c7747bd4167e3f))))))
(br 175
(br 90
(pk 8 32 0xba92835a6ccb49a74f66f1cb4bbba55e412ec3976d29969fbb8ca3ccbac4bec711a0c25952a4794e047579af1dd1e834afb9057fde411ba71a84fd4157a9bd94d47bdf11f254e6c436acaee49bf2ffbc6bee3f0f69cb23a14cbc2e3b418ccda36f31daf4787e36552f61bd5a4c9d9295411fc8e997f7bd54ee7f3017553f645e82ee470ca488e6aa34aa9fdcf645ad6ac775d9952e7bd988c47835894c76674304dbca73d19efc0cc644d052a53379961f9aa0d25ab3635ef29ddfeaf3d5)
(br 166
(br 137
(pk 4 7 0x1cb77957973895b292d5)
(pk 9 28 0x8705140bc31bab15909169dcc70471867873a02dcbfa774198ca63f9cbb985ce7cb9e395c761381c28a6ef05e9d9545a5d5b98c4aca5f3bdf97eff02f5f596297fcbdcbf29c4e4c9dd282ec388f1e85c0d82c4b0a3f2e65910606413b5cde4ae3d70daac291ebe3da4b2409d1e4a197eee534192f7b9b29d0ef0a43be8fe5f030d3e5819756500f39826d7a4eeade56e8eca83b5fc90ddcb25e6c8948e8ae75ba3a6b654b86c9387339245cd6a7098fe8eadd3acbaa0bd09c5343124ad8bc860f04f7ed3027038530e47ce600faf4ff6aa497e7344e072ebb82c8ee1bbbdcff01623794a98da653588b877c1ed906be850fedc77295df1e09d0aa304ed5ca3b85c06df09bbf563197eb7775888ea6f24b8ef1ef7217bcd509be365361b799371cfcf279674986e3b4520b7a9c86460ff4cf2a33e8b9acfa869547ab9ce6d3cb658e23fec4bddf17887be8e15d1c24d6d51db4d7188e37056e8f21b399ab13d2172812df86d5ef05fdc1335bc9f48e8bd9efc6b1ae4d3a8a9b9b233a3c06134ec130e1fea90b94d5128b30c76ca8e8b8b8ef5d5d2a0b604aab77d47aec178bb866ddc3b9b37a4bbcc387eb88da49bddef8f548e870675))
(pk 9 30 0x1cb0bb04a39b4fc36ba41c7bc89f818c85cd601b786cf465fd417e72befa3a21a3db87726ca954e8d9d51768e6d14efd3f3bbc8cc936ebfda298c1e468e7c5e2d30efa7a23db8ab140324b389c1ba4a280e8f85412b58c92039f8a732fdb81beaa3abf795b89dbc9203d583fa57569c378cf87e5a098d7e17a927721c676aa1a7ebf5bab563d75c52564d5934e89853065ddf44c83ea2c9d9bad5f247379077c7f5f8538b9559b2216ad1d1d9aee37b4956587f1fadd5250a9d2523af501a74ceb7f30abce2181bb9743adb883de6fff6a8ed2e0fe9ff2c72cf24a6b131dbd5051e416732ce691e3f04a3d3bccd385356492e25e06f66730fd1d20d8e572ceaadd1e3694df48d49c2fe4e8cd56b6532a0d270c97c39a3cae2d557ee19d0deb0a9369884b21fbcceb8ed7e53ef)))
(br 139
(pk 7 18 0xb26769413eca6860ede3931f6c6128865467d5b5435bc603e7255bc5cacf78b2953a30fdaae11fcaa8f37da4aae76e8fed502b85e337b0e6c7d871957db7e3c5aad0fc6c4ad50dac9cfab384a687725cf78b2d2a04372ede4fb4112a5749bd971ac066aae44a20f70b19f66718dbd3a386e7c8a5551abcf2649ae484b92e5a6a68a170fcd6675913)
(br 123
(pk 7 26 0x3b92e9bf791d62134999f1b05ece6b3da164bbfb1dcf5ea533b20df61d8b8763b8d8f99cd60f43f3b0eeb572215907dec19b73aa970b86ccefb0fb8f1f697c681766b1bda1b385ec46d5dd2c4b1ddc720d8d6f19c24f61e92ede8d04c7b3a1bc4f9)
(pk 9 31 0xeed27b0fd5a050bc468329b566b23893bb558e6f3ed82d37430c685894ddaa7b0dcda4d3a1b213efbaab4a89715c2f7d87ed2251f637e1a94f4437b44c469bf8d7d8af50da39a46f54797d80cef72796f0dbd87b59f6fbcfb84a85a7d93974dd15f19adfaea142884f6f209fb8db7c1342b386dbcd525f4eaca19d0df52bec7b263ec6d4c366b4ddaa1b87d3af53eca676355e35092a9711a267b05fc86cec4bceb1c139c12134e9e74c761bd286aacdff7593546b6f8eed582797d6a9ebec09f2832abf7569ec773df08f304df09b0ef8d0b7b6f1ddeef5d27d6a87cde47efa29b46759334f62abe11bd8d0621c16ada4ff3a37f651f923dab2cb4b87d5ee6d7cdf2154295799cbc7b84e8d7231a544c23dc98c07df4eeac360ce0638be3169766c3ef68f6c2dc2f33971286e13738841347dca556485fb853077b835c2a116a043f026e5653f634aa5feb3d876e1018e310bcdce821f976a1452f8f5f19066d2af7d50da3c8e1b5ff518c4ad256bda16d56fef)))))))))))
(br 162
(br 122
(br 140
(br 106
(pk 4 12 0xb669371443f524d5a6ef0aa9ca61f)
(br 60
(pk 7 28 0x860e55c706b76d34a914ccee1cd3f155b6496973a7edad56653ebb80d4ef523a3a5b393e8e52c8acd0e7bc2d9dc7ffe88b4ddeec9f48cfd8fff36596ecae6a669b53c867724a1406f307472659b8f157ac553ee932cd5a64122957792d4f3a112fbae1e1ca197d0f548db9cd5de5b75888f8da2a53)
(pk 9 35 0x4243ce4bb4cb77c814d48e2acfcf19ce3b2722ea50fbf9e56d02456ec24b29936a1e44a60e30cf5953a6680b4cb9cdb11914e442f38535299fb1281259155964b0eb76869d36a5ebb8b9b6d7c399f84420cbd855149887cae6773f65929895e6395b0f61e1c8f8d7a2ad8d32d027650a2526a749612c163d29a5ea7f2a2df7838f3f58c4ffca0573118d895fa230fe9357794c23636fe393ebbb0e55575330e40c3149b614cb3f622eb0743d3a1dfe8e5c2aa2df788cc6dfd3f0cb074570b7f4ea393a06aea20e91c472636fee14755d4078d29b0e5675b9e9c394f0b63c7e49eab1e6940b0ea7474fd87e9d6fe8f2faba80de6129c8a81bd2b9838559132dbf8853f0f87be66a232980e8a867222bc9569d4fdd61c99943b4bbb0e798f34bac549fbeb193e4849faef069aa2aa9b6c73f69d06de4dbc6a74462a874270e6316cae6a92bb0f9438aafb45d956040eb9ca1d024b35693310a0ea55b6c695406631132c2de35769f838ef4e693b80c3f335aadcbde6213f6ef1b128a9154c00f55f3d62d8031503fd2f88d4e6aef29c3c65833c3e9019a9a63d4e9fa5)))
(br 165
(br 105
(pk 6 30 0x1b4de5b3646c56ef01657796b82d90fb27ec80b33e9fb85e68f158770f32e992bbfb1692cfb2a79dd758db4c1a7ae734a4efac62dc906d8da96e7dd2795b3785e6aef15)
(br 161
(pk 8 28 0xa9b93b95ca57ff8662fa65d97cb886a3d3770f908d11b33e4973c8afd452fceeb987e951b6dcd86e8e7c9defe48ee3697879fa36d31a7f776a4f48649365f43cae23369586d39692b8f5b2549dd0d14970b9e677ca3d7085e4bcd915f59e4c6ee8d8e6c43b2df4d8c43394e976b105c05a74765dac6fd0f2baa4dad4b7ef0ee72b12a44b39fad29fa1e43cad3c36d33553)
(pk 9 35 0x12b37365de2bd202d9496fed6986edbafd4fd43c6c21fd8b247ed64bf152e79c5cc2a0eb74301fcdbfee12de6e36879fb639544dd32e74970e3401dfa0fa52f5ce4bdcd258a4db5ca74cb0fd878615a96fe7ec9247e9552e692be36878cc04495f77001fa5fa947ff68b72f8392eb3e48a6dadc1e83b4ac6b7f5c63321bb9b602e10bd0f4925b4c7747836fc771563bbcda2b2d00efed2a8df93777ceeef3691972d4dd057cae23a9b50f43453921925dd8eca6a1791e72051ddb48a56069180f3795cb71577b7fac479a5c30fca65023b83953250f0bc0a75ab91fba5f918f3a524f4770d77b1cd4722f95cfc4dddfd4592fcf30c6ddedd0fc4adf01ed31e15ae6288fddfa1505edbb1c1a395b0f4d2f9b13ad1ef2a60e628aa5649b15392e5dbc9e74a7879fa0e8a6ee39156d870fc6c8ba5298bfe66d9a4cc8b625fdc8bf3f3c9181d19db9376e9637ed4e72f8d80f2b63)))
(br 110
(br 195
(pk 8 28 0x3b8b47d25e0eb1e2b1fe965a666afe1572454b9022f298ecfada11097ebd4ee2a5ccfc4b9b63c8e5b00aee121bf57d1d99a5b5c91cac0a96c7a461e0e21fe6189a664f01d03be4ef0c25e3e293c7edb412bfdfcf22a7933eb3e91535269f81a8eeb0ad3c4f879f5a6442b5b00275b2d2ee5a05a40f1e153a90f2a8da8a0e226dd389e1d489b51ef2124fa9ec4050abba52a6eeb098cc49f681c766f9ddce07f505e88f92d80e5b1983b85759d95f64a1c9f126ab13cf899f8ea27c0d346fe223b77afc424a2a796fe153c9108fd27a5c7a3df2d92e1515968b8d342a8172f489e2d895fb4c447af7108769f3bc98f19cb136ff4e07fe9dd7e86dff59b7)
(pk 9 29 0x115c965e4746037c62b1d88867e4b2e5efd8d917e82d85250dfa98d2ca7853792daddf456c70fa3f965f81c24f1a2cfdde210e63d6fdaa90dcf2155fbeeab2bfee58975f6e7923a29eb89e5636a2bf63da2f4945befe5b397e7ac6ffe488fd9b0d85edd1988c2b57fd2fdb49ee5a3cb61e910241c47c88f0ef5aa9e43e931b1110d3f99be0ab8aee575788b2a3c12560923069b47a75ad91c15b28fa3c1afa9e2791d9ad61583e0e0e9351d0fcd7a857925eb707de457482a3da6ec427f587d8d2d91cae17a78c5607fcc8c3c1e5fb0aa9fcfacf30eb0fbf3cc024a03bd6ee43dcbdf03aa719b7df502aa36e34878180e8927eef338e32c84796935f82457559e4b432caebf792c9af57aeebd5617a9e7cd575e57d380edcbfd21bb1865cc0e6f2da1bd42a87996fadf07d3d6e97))
(pk 8 33 0x82d2a076d9bd8c955b229b404f19bf9d8c67addb7652babc26925f7ab5845c7a96feb1778f55e35b1fd2dd3c46115a83a99263c553cd4facaf878b6257d37bbdbe8e4523c300c5507239b30e6b1f690d53153f073ed793d6e23a4c99eea64081c830a23c91b6300d0a82531be910fe72572a3c2a85a4e1f0926e5b8b98df2a7ee7758985e87a1a294544b933595c3d65d30da388e13af0fd9b632dceb5b43d8e154784b2b53289fe502c7c719e6e7cc67c1a2af598fdc2a83a631c4b22b369e8da3caefa1f17c55a7de3afddde2abacdac629bc2d9b0f9a81436094eaaa4ebd70731fd53f70825f72da3d637216cd9d4f57d864136f58aa635cf998e5b2758eaaf2e122c78abd654cfcf64911ce7afaca97))))
(br 106
(br 54
(br 73
(br 123
(pk 7 26 0x1dbc6ccb3eb49da71e7ecff6295078b44be4c564947a2cdb5b07da91e0fb768b5b4b0b38f6f6ec5a816d16c212d8a1d84cdb19be2a28b4916da9e23e388acd9ba4ac53d09a5a395115a4ef83716a4176f8ecb72b379e30985525e2c61c9e31e2d36c7ed4746d8a8dba90ddb954f163518320c5a3d23ce6bc2b0db1fd)
(pk 9 28 0x106b75e7f4d0c3e77c9c660dd0f28554cda41d9862ae43825f168456629c1bd1a4e2bf71a953067887cd9c894a9accaa570d0c5ee5f78888b71c53055a5862e18994cd40addde578f3fc5aaf54b7859c7f8ee86d8aa524bfa4336fa96e6d49df45ad2bd49693df0d7c4f18316a4ea93f63343da577b1c1a789c92c56053fcf45f8a2697c8b8a22fb9112ffb35729bed2a5e1cc1a652fa5c2344df11b70b485b3ef115e259ab9743ee169a64bfee4bbbd44d63c2b78bbe523fc20f97af9aca6ac108a43f1d5a520d2e8e9a6c731e6ed2ccbe9d6398340d116eedc94f79ead8ba4588e942b0a9bba5114b11754cb4287e4d2aa7e8c234899b7db8240ca469754b48ab2063162e3c5d22e951ecf8b38a1889d9a5999bfd8e18a9708a28b6df419bddebd72e8ab4aa3ecc1cd54d2b6c118b3131da59f9de35931e889bcad5f6ef163))
(br 143
(pk 8 27 0x2e8ade2b6d28b49741b556e8b5497cecabc2b226d12941e9f937e886ddddc611311bd042681189a927d578bbc2b4f639736949e815d089aedc23bb37414f29683631bd2901eb3234aeb72f8b49679df6ec4628ba4f5118937831758c6df12bab0e8553b9665bb31e318c459f11160fc87e78a0fdc5b35ea871a3c279479c3e226aeabe19e422a36e4b59a197426572f8c485ca7f8f3a6522f9969a5b9d4a3de8a794a6bc15b1955f349a3aa7fd3e93d1e837939)
(br 59
(br 109
(pk 6 22 0x31d8c8acc5d8b932be8a09ad924e3249ad0ab7129b7c1e31ef9b4d57f9734d07e315993454a6ef65089d4bf31d7844e4994904feaa9639761b63034e514ab2922c55314f)
(br 181
(pk 8 34 0x1d44b93c671e8a6b189ff735ffc39bfb09d1d4ca684f33394096c2e47b2c9bc82e5b166e6be176ba5fdfc26dcdaf4df16d3de4b4d564599a058c130bae33ce522c9b48a6373caa9ad025b279b62db70b46d023127fe7d4653119672f140a0cb28b492e6575fa998c888f659731d7d4c729132aa18db87fc249037ca6231c120a48b9ee31f105e2c65a4a3a63e70989febaa47bc98c6c5f9692d1eb3397093c37117aadd29a716f1679759ed5baa93c71699d2cc6d317889e6ddbb28e5294341897f520d6edfc887b74ce841e226d5f15)
(pk 9 25 0xff2ed02552d8e413cfd291eb960f75abb4a474b44f0d2872524eb1b6c6f4bb2a8abcf2592d9108b294de5b4bf1c94cc68f5993c4ff583088664f8b598731567ecff0b648ea5b1ab5837938ab290a8bb3ca6f59e4c43c65a4f0a9c85adf4193d2bea06b7645aed2753dfc8786c6e47988cc5a0e61a7f91e26f127f948b31b6c8b7ecd3a2789aebc8b5f0c5544d9491663794a94d4504b694e91546d6596f4a2574d3f4c1e17514c8874e87165bacd7a1527e496e94d3bc50fdf7c65b0eb66dfcdb79248dc953327c3ace8174deb7aadc6312adc65afd118ca6f28a4f3464fc59bf0cdfa729c63171b7aca45b069b62b3706e6f13f76b35b8557e57b19d68b1327f944f6b04e48c640df98916f18645d13ca2d7c63948056963dd1babe36f8bac26af6553a531f71ae9d6f278fb87ea2d5155b553f5c66d8356657639886242d30c5e52f0c5d7de18ca4879431494fe1)))
(br 87
(pk 9 28 0x20d4c9ecadd945164f5d0db4f110dadee966c67b96f962d8b91e1998d74bed2af11bf0ba9e2ea99b6f52fef85a2bc597f66c7137acdb111779529f2189a77e21c312bc190631949e7745b2233fd640b1cfcd2795b2b23c56937923cc64d2d9766dc5a145d75b1cbb7ab74ae6dd116abc46dc535788a3d44b65f86d5354c68ea9d0ab9a4de442d320d9d5ee743657b863be94f0a3d4cbb639fb4995cdb1696cc61bdb816a8b38f36cd6f20bb1dc631bac4bc58a853311b89bea6ab4bd648c6562211087532dbca4f29965231a4a0c65914a5371c4bb15640e925e7483318ade52694f08cbe552f5778c57e635f1adef4e3e458d927c9ac625fa1b744d256f95dea2235e54fc7c3aafabc83948ad44658ad73454087f0a72790fff24d949ac72530db185cce31fb995535e33e0fd8efdbe7b97ec7de8a0faf5d3caf4bfd)
(br 66
(pk 9 30 0xf26eb1959177ae67da53f60bc93ccfc6d0cc7cddb78f18d253f3ff8924adb0956f5e796942b6dfd4a4dd59a04cfbe8cb94fa9a55d8152532d049d27b7ced735396e6d46a7e94accb41fa5cfd976560fc95cc2a2db9a6a97527cb7dff53af5d5e5bfd10e1f9a1d294290b3f9148b757a054e5ba04ac7ff3fd870aae6334a4977f24529f82d23ab0f16ea4a5db0eb9a15269487e879296df08948fb85a45615898ff59debbe9275da3c4392ed2beb822c6df5fb760d18a29b56617a24fd6af94a53f15925a5131abe4b45edc78f1f777b7d2945e15f1a71e47eab84daaf5b8adf41a879f71c45c0aec8f7ecae5b8ae7e4287e7eda57d734ca45d857d4730a1d96b99a6f5cdb2ed0f35e9cd0a93e7d74a574851aca7ac8b2ed3f2f9bfbfd0f0623fd66ff942bc5b3ef51132c7ac599845f5d7ff11eaf16dccbb69614f1a732bd65218e1c65a7cb9fd4d0570a81578fdafbe9940f5ffcdd8f06b1c572d25dd62f8b77f102dfdf64eff39)
(pk 7 28 0x73bfe9974f34ed50e621dcb4755e0d394798c5d538be73445d57557a3edca710fa52ac5f8e68bda510fb76834aabcbbd62b0ac134f6b144abe1072e11a7debfa2164c4872ac9d6b159109e55855df8752e93c2601fd6636d9cb0d1fe3737e18d8ad1fe20ea73f4b9c2a2cef07cdca52497))))))
(br 124
(br 166
(pk 9 25 0x23c8f5788d3c025f3fb18afd7322077029efa652fa3cc52e4781e27a52caaf01e4d5ccbe8b7ba3ccfbeb680e68798888d8b63af141513c652575f27bc90c4be9343d5e830c53de294bd5b6650c7d49ef2f1b9896177aa749f168f11d8136abd0f16a3de29d5f6444be26270371d8b0e6b98634581eca62af269af51e4ba8db9250f475731fb252fa3d6ec532a098bf1ce2d76637d31517896ed6115f0688f31051acc6d439ef7b872da78f07a493cbb23a6de447adcea97044e49e8f36bc9b6a25de56294af2cb71170786e82934197609e582487255358a46d809bfe6dc91b5fb16ef316257b96826cca9a2383e04b32526c78d75fa50c49e0bf890fb33682fa21293f9651d294618d76e4a524449a1231433a86247728da4bdc9ff48e9b65f7d26adde21fa5c6bd071c75f6f5d6e030dcc7172c9f2aff)
(br 96
(pk 7 17 0x6594bdd0dba5b917592cb7835752c90ccbf40a2d3535bac757ba0db6bf7793fc7cb6d2ab713ceaf2e57026df0e2bbf6eb4a594fb0cb7225f311aadd049f10ee5bc42f1648abc7ae952fd149)
(br 180
(pk 5 19 0x13ded40be3593a34c8897f45eafa51312fb7fc717909c3aca47466cb3f7)
(br 110
(pk 8 24 0x591386e0916d6ef514a4414f45a8c78276d897df648b4a41a86f1514165056380e716258e82023c76612e8bd425f59488b20cbd5f5b40f08975e3ee498ae139126be97439a530f0d9e3eebf5f04acbd5635a3a4d433da59c178a5c4b9298eb1ca113dea36f11211ca4ea1ed0122570876723b448ebe88a52b223af6afb2e5e21cd5049aa109996be2e81e25875230f09427d5621914f9881304f1eaf25a783698c9da795ee57c197ffd833661653dbfbdccb4a45c59f537f1d4333227d43832ae23f2b97a3a677c67b413ea590ca0d5e2d45a5c6586e3b47ac7974f5ffd4465baf7f59a192fe4478f15f6d01e2fafcebf135a8911b4f5ca29e753aef5cebdfc09316db7fc0cb295df1bd57efadff230f064e2f3cb)
(pk 9 25 0x4188d0f2eda533824c773011b4aa6a7bdd1e993e3229d8b61d2908ee9537c845b49486783cbe8104d8bdfd2909c944f31a0dcb32d0f1d4fdb28fd9a51d5b667657a965345df2570eb293ec33697c451e624a46b8ed10c42497a3a93407a0446578f36ca25a9313ebca3e4c70d060e7badd9b5d6c72b81a4f63acc48b45b2201e25231cbdd2074af69ba86eb1695db64a895344d36d76176325727d7375934cb2efeb817eff99de462252687cecf739626199d0ba5b1cde4cb63a5e9b65731acc1a4b8b4449a96094650c25408c60c44d3bf7b99cae758b18c7b8c44e50e13125710bbd95c1e18a8a7abfe83e36c1f9ed2ee04757a8c7f199636c8e2c1fef23e8abc31fa3daba2452dff815788bc8ffe5d138cd6b25e9b7d6318f703c321f8b36cba59c7afc9ef577abc9566dc3ce53187d0283028644adbf1)))))
(br 164
(pk 9 28 0x5c8f87e31ae43f6b0b29909bfccb792ea3dd6722644935bf7c390498fc5e5ebcb3ad326b3a92c2b7895d526ff98a3694e0a3d27453911972c6dd893d983493ad82d1ff23fd8c1f8be22f8e7962d94cea29893c4d8b9634b17fefbb4a04e09acf725adaa50d5e6f224163a64f7f2fa7fbffdea3589b4a174337abc6e16cde868f1cbcb87c552416345097d694f4824540b761ceab12955aa5b7d1332d1e2b599aa963abd5a54f13e1f8840a1cb39278b555c1136cd0c13b789fa6208932caea91d53a99670e46e69917d5792da5bf0424c8d8857e4bc37ffe6fdf1e8d96ffb8361ac71b8ff87e2d2c18b647dfb764b1eb0e836942d25a6eddaa50c65dfb96d2bd507aa631be73e8b631b7b4c3706644aadf38b24cb9ea4cf932c77e1b27da999af3ac3f2c8e77c9f448f0e56d0c3e1ef5accc6264f5355d499830727bcf2918c31fbbeb588bffc8fbf432ffac6c9e8ff28aca843ef772d0c752dbaca6aea078c66b09e710905321f9b2fcc68326d994505bfe1f158857354abd264d598dc264fb7)
(br 174
(br 44
(pk 8 26 0x45c2b601378c65636c65aac634b9c275089c8dedaf50756a9fac1ef11c9894c3aa789e2b37b4bbb089eeb64f3692dd90acbb369bdc239914630cb9188e7ac12ad9a9378a37988cdd293f6326f72dd8624fe11145f0e3c2d708c66293b75f97e92e10463cc4e154bda36e291e323565862d173ca2170a7bd4e19334e94f51309e4b720bb4ab96318c764b84cf6bd45a01fc25775a4d736e3e24c0b655cbc47d3caea26c723dbac7eb2f9768603ca500f7a91872f1225723f76279ebdc7bc923efde28b530754f458f426577b8c423eb2f889753bde23d2d2a4d7a523da515bc46945df1c5b18b24fc7af76b47db89)
(br 74
(pk 9 27 0x16824725283249a14b49a55f4569e47f789e7a47fb87b47d2a50890cae5bb2bb8456fa6212d3e3a18827bc6fd44b5d91e0783936532bf583d3f3795ca6fa86251434317a96df57c311ca4927e28b2c96d4493c22b289e8a70f16d7dea1596464317bb4fd221c93d7c458e0d4541cdd95521c897098cbb51279f2cc9627327e4fd6f7f0b5b631acc04512d2b04576a61ea8c30ac5daf8494c0f96bfb1594a9e391e6c3f17f8db0ebe2bf376a6d5629892853c4f1cdb46318c6296caef1e817638b24c99252b1e49e118da40492315309725fe496ffd11febe1936e9439158d9b4970c5946d0f2216f884d162dc9329e8b77249952e53e15a98bfc23c54c4872ef9309626fc222c8c97fe88e9ac26336fedd2ed2a0f80a2c8ee912fa1ba88ad3c7f9169e3fcac620b8f888644bfa16d112cbbb9632544f65c789c4f08b18447d728ea54694493c76ca6d2ba188a0dea0fa988b1f195c802f6988450f84d2234425ec6a2014323432532d897a762ff916e9587fd1188c7165711a25ba13278ebf48b93b7)
(br 24
(pk 9 25 0x1e58c9776bf0dd24afe8c575f2da4cd65bbfd447ff88e4322d967e4db0499bd56e635cb84325a4998de2396ec12be0a5bbd184a2f8f00f3a96e36d7e014bc5a394f01f252f8be56f34cf8f5c6c718e57e121fb2b84883ff85e58cceca391fecd1b0ffdda7875571ad44d52f566136e319596cddbbd41eb7109258d165717812ae4f18b4a66b76b745a8df9e4624f5b888adcbd4427973caef1f5125097849f2095e48cb1707efc193917f265f8c456af722718cb67a767b9ee4f921ec591610b6f760be88725715989bb0fde58ea9092edc1e38c72441892a2cb71900b1c316d857458c5c988e5177e1b6629f8afe57d2c2dcbbf28b6290fc88f5dc1e5f3da4b8107d4892a48e9439844beff2c9b65982f24563b11778d97cd29345c212dcb188b632dcc54c75005253cf7098c89e5f39fa07e3c9f72f4746edb65fa5b0e24ae3d55c8add3f03fe8c1f3bb917277c2412beb)
(br 4
(pk 8 24 0x1b4ddad88d25c3222c5f6ec62d85e182b636f34a9fa5e6ec018b1e2598de26f295eb062d98dbb16e4c4b8337b348f2ecc64b7ab2a1b7f3516865e5bb5f063f7419d71e31ad87ed4763fd64636b1ea193c359531f7a4c6ace2546f9492dfc2bfdd93cb65f419a916327fb84442ac7f5bd48b720c7af29251d7a888be627216d8dbb4196e623936b2841ebedb23da55b96c44ab14e18be0091279eefff1005141be53769fe48e9642326fc3954a49d63247f8a1914b43122930c7cb32cbed4f710f0bd40dcc50728c6eb49a7a94ca82bf396b3de3e156dfd2f4f2ff2a43e5b84efc93fb9b210b7bbc6cb0795b18a1135f34c328be68c5668622b23fc55b77cd1cc929717cea390cfd)
(pk 9 30 0xd5670953ea792d3392628cb4f07fe80f6de6bc4628a1306b49651d2598d7c04da5cc121695a4c956eae14749fc38793b2d03c25e8a57ff156196bf0f0ac645f09aec03d3f4b8d56630cb6c56fae2ec221978ae62df751657793c129f70a84aeb1d249892e87dc8e15f8f0cb2baae5e691091078c714f2be0186ba84a592a19094161d4265c7844e320c8a65acc83cd4b3f8cb35b18c884bf2a661f48f69c24b1e3ed959232c8f668923ec6ce638d151d4a865445e924beda1085cf3ea8aa26d47c583e8b93d28138ac4a1e7b4aa1912cbb0f1a5acc32832ed17a515b1855d2c79b4733d44f7b432b3512b88a3cdda4ef55115a6ebf1189ea504b34325702f929550c7aa82bf179335957e2177844c5268ea8dc91d1d965a4c31a12cf0f589e2b097f39cec3bdd061927c9fbda3b6b197052ad2b858c0092c78fb16f3ba00b7f5f83eaa0fa2b18c7f417c1914acae0fb27a00a2c244e1bd8c274573e378c98865a3a56d2dc9bb47f58e1311b856e12e45f446ef4ae584e7453bf9108d31c5a54449f70ae44b2647801f2296d8f62df4f68cb22954bdb865dca1ea11fb0e63da27ac2add92495affe5f7d39)))))
(br 74
(br 102
(pk 8 26 0x116114aa947cbb04e563ed4167f9b614a078e6c66ffacf4a43195f966134f196d2ae917ba6eacca609a798d0d7ecb1e11e11ba9ee159b2bbca563aa4fb47abf168022ed9b18c657444cbdcff63284adba134f8c663b4808ac2bf7299b61589b749e863afd18df57e4f377850c4f2baf13c07aa4632b0e631d99b4a1051ff8ebf2babd1e2245fd2950c48d64f18fe84afdc2a17b84f0e0f83f8e4f22c735f89e2400c7ee88f8b0f99632fa6d807865327fbe8041f36fecd6ebd3cd37893a971ca12b04bee946da99bb461226987df4037ec66ea0df4270cc4668262fd40bd8c24126d9595d1edd18c2629a706359969ef5298ba889523e86bf7087eb961c3793)
(br 66
(pk 9 40 0x1f4b299f5d044762e6e25d4a54c635c905e2b31d116c0a7d74a93dd184cc75f6fa9a6bc4a997372993db416e9139839474c61ccbe139a54327fb4a5ffdfcdff6bd05a730a34b1a496c73291b47285131b6bb07ef1335331e0fb4e47e971a543ffe5a7293885f1a164bcd0e79a7f896a510eb756ffa2d264980f47b6af49112534b1a524757c43ce51d130e52e18a3dbf50b49653278649712a9cc6d89cc85475f5c4b8d6484e7cbc8eb2cd2bb0963d2ab20d8393f6224bc7783ca65b4998c95949fe5dbcba3c1cd0c90e44f49d942996dfdcd059e5fa443b7f2ea08eca749768f5c66875baa3db175256481eda452f2edff3b25757d710e850987dbf87312deb859492f8acd616617c4f17d70b30a1cc02d2f2f7972144f49a61e15a4da6211b8e92e65b7fc39e3c20fd3e0b664720125e25e4e1ba48c42ba250aec23ea5fa59e2da4747c3924b6dfbb9)
(br 60
(pk 9 27 0xff596d5142b83c6dccaf5d662b4a49498a29165a155aad8897cf12d89e24beb32cc88c45394a167e1b4bfe3ee11094454f9c9f94c0f2a444be7f93cb3f45532c6418ae9cd8f0aa31452bd453c65fb847e90fc49f9564a7349f00c923a92954b852b6865063d7aa28599910b2a7e6a3f1648726fe5cfae16c28beff1b53c529acbe9628616bc85658b24349549fe5b5f258b49e78d7bd4455fa278915f9283d4749eb2734979ae4c9922d18f04a18f51f2908509a11685b44ec9fee58ba2d52bdaf549a7c10ef85fdf7da22ca4f7971ea4d1e7d74b9c98747b76bf25bd425a63109794a1a9e474e4f122fa1ed1586a4cbe992dbd42b0922fecff1ed6d8bff48594a2d1d10e25590493cf1af6d04a550c78cac7beafccab6932fa5c3e13dbfe26f517abe96cdf5f73896124f36119513e4d940bfc6bca3de3e7d6c5b8a6d94929317dba427f8a0d145dbf2fdee5d95dba2baf14ada2211499b53212961c88a8c308f7844c4931fb9)
(pk 8 22 0x8893b194cc566478dbdff8b778e69e8ab6fe1eef6c936c4a698ea2c32634a809259645a3c7e128f51af47229779f5c0692a593d667355e2ad720e7c1ec3b7554512ac903455a26d96e2c51551f967fdbf614c4be91f726d93d6661f4e14be16b84010367e9294f892c3e2b0ac9fc90dca5c2b64fc8933940fb1fd27e6dba305e0125dc92959bc496720698d668200cfcef9484b4a2206a585ea64741797ea7e22ed8c96ca3d4aa5cf114cba296e47abcf88b4a6f633107252a0c3463311687c394bb4a7462cd9a1e06d78ad3c27c4524598eaec965f4a8cb2508e94af7d86432b1052ba652692fd8cb6225dbeb4a7d727f8721c6d92ccd2d1cd17f822a6335fdacdf55e4b390e68a8305e3d156f9a1f16a7a52196d))))
(br 44
(br 102
(pk 7 22 0x3103da86e9357a8a6448a47f0ac3a3c5d52a591ce316b59a546b7e35850dc95a27d864a5cb9a2ba7c189ac951fa40c54cb6aef692661cecf6862253afb04d21ab2c0f2ba681929937ac6cc618efa75f431c72d98ecd0eba7dc5cb1a4d5e9d1750fc1cd6465a6bac65936e614eba9d425e16fda16596d7a9525ce6b49ed5d134c6192dbe87339a66a1a3d732e87d2aeb13)
(pk 9 28 0xdbcb218ba2d2593d43725beb0eadb39639a92be8a543a8fc052893957976f6ba737d2d8647aedfb45a2ea7509a5564e59c4b9139264cc64d3dd44174c46a9e70a658df6dee03c4409d4d5c94b73f1b7d636929997abe93d341293ce5e5627f5cfd0f7d1c432b207f3f4a8e2e5ef145a652e26a884e6d8657c4545abd0a4b35a4a7bd50e28ad1e03c46f514aa6fa948f42baf13cccbeda268944bde33123cb6539904f4435e543c31f11da4cbeaf1e99ae5e971b42b4f21f7faac47988cd537d2db9f11f7e8a44af09c71190ce4b4343e29259a2319aa669a5cb65f910e33209f5514a7aceb14ecc6236fd78b1c2514f122f557392641889f124d4c321ca790fe9ef5e0ca595e4d4bd445d5f92e2b63b965b48b609698629e0e6b33f3b267dc2fec4d4bdf52923fc45649269d417b44158eb0a09d6c4dd29e282bf4f34b9cca2594a49a5f5755c6439e2bd71b497966944f49a4dea2e74b8a6b325c442314d3bf18be91468f4ac63c44d3c632bd1b90fa75851eb92e5fb5a54a47f87))
(pk 9 24 0x6d8c5c1ef17a362935e8b3d63193c73197e44d38897cb490220286bda753c628ab72ce58c80c3e4078cce4dff2b07e477c839bff93565fe0ea33f48ebcb962b4fd0af52ec3f1d4f3241f975dfc4dceca68eae5a48af0e062f6b6c44cb3ebb2b979bf8ffaf65390e7eb0e2ba23db3a3ecc8d726af279eebf24e0bc49a31f204f258c475fef69a7cb28bc5149e75265be634317dc87522d960e665aeb9642f2f15ef68b245fe3fc4c6595a76dc388bf4d65a48acbb0c8193942f593fdd9d6db1754e8a97895a87ac0275a695e329d17afd70f3ac4ba239b2d732fda32dd70a518edc83993456f68f72b11298574462f126eb6094d16c9aec8670e1961cee71491692c6578c409f2f74982f631356d5ea2398b4b9236e7eb8aff222f14dccd2bd4d5249ad8647232d37ac4d632eaa95e015eb93c13db9558a49a2287867e97ea936ccd2c97617adf96a73)))))))
(br 110
(br 66
(br 109
(br 139
(pk 7 26 0x999395c375488cee831b59cb99232fbc1a77c52d8552b8360a7952ff19d06dc6cb7a25134dfe6d50a3c9f5e5b934b61f8873ed8505d249b16878db458c45581d0f36ae6be4793c0e18dba29fe33a58cbef57a896cbfffe4792d711ffc1add3fc025f63acdbf95d06879104d770712c4806be5b5788e9)
(br 160
(pk 7 18 0xf510fa97cda399d53be42c186d6c242e1362fb802774b00688ef6e092d91088a9eeda190850a4d691c4e5cf3482d4232c95aa1537cec1cc64bf1e1eb7dee2f9b108453e6d920099c1d04ab8f46d295137f2b4f)
(br 167
(pk 7 18 0x69ea109a063b31265423b419e82bcbd4e4f92939fa22153ad9eb9f4c9a606656f1b5b632ced7ae2150ccca72bffc0222126c88732fa839db9bf97c121ebe3cb8193f5e20c3d44d58f579b63239a8e91d15d219704835d4063b03a8442af36d45070a410f40c0e9d8873fc3e5f00c9)
(pk 9 30 0x1a42e85339bc1fe532c9f7780d2743e65949e2dd994c0227ee982d5cdf3125caa1bd1c498e0a6f959716d1cfbfc85221505edd0088db88e33045f1142acd2926fa8ba229620fbb7d0b921893cae7f8ac65ca566831af4cb03c3dee4121cd6418db0734ca566ee20bfd6ca91520dee31b70c98e1e682bbaf8df41b2c318786e4ba52b310fea22b6c2bdf9215c5432447d1e3b8558b9bc571905e9c1f3b090c63c36afa52032b2cfe30b282629e2a609acf48f27debde3b89f0fb923cd61ba3ab98451e4b95625c3f2867c628e8f4193d947a03bb97c213bb28f652b70e8a9073fc0654c3c41e67159eedd8f0cbfff9496532d25ca0cee214b844628b2487b6c2b8ee0b064195541a4e570741a474c84a3a096e8661e33eda4f8b7ea7bbfd6e011cc3d1962bb99cae4f0911368bf6e4b41e3ea85d1dc1f9797c439552497927480ddeb7af083c76feee5d27c442a92af47d1))))
(br 127
(br 164
(pk 8 25 0x252e67fdb9d91b475292dcc48ef8894fc7e47fbca7c1f0872cbfc6f7c826b27e8b97f2f3b21f338c51eaf35a52106ba9d5cbdbfe04d345c9f74e6b26f9d9fd70a902f2e9e7d751738a2ecb979c47309f1d1c75435eaba8e7725b8943747a52a23d578e2b937c4d541f9e35ea25f478c8dd5f8551db735e9b67651e1076f6f05808732a87519d561c4755797d29083c9572f1a11b66873b221cd65cd2f59a52a209d50703fe2a969b7c6c0e7f190b0bfb90b36f104dc839b5e87e08b9f3a161f9ce39d11e239a69eeaf6fb59bfa0cd68a1d4f5c328178afdb65fb56dd4e5e6b0fb7dcf42cb)
(br 219
(pk 9 27 0x5c71d35eb0594386e21d16850b236ca24971ae14368510cdd1646bed2699443982c38ea44d8b75c2ae49772f0701f1a0399c3217814251631215ac6a892ea340741fb994d6830cadd140217fa312645dbcff1a3c5178d41a3aa15f88d15d65d42907d184efe029a4f47eed657339fb0edcc6b2df28aa8883c4380c3f0e6b99e6f8bcafdd63d0bd8e7fb1a63afd43724f2badc2a230568d786d8ad94faeaea8b2aa65cbdd6250fce6c28e69763a7f8ff031fedfc078d0aca41d43e012cb7c43b1e3a1ba084389806151775902176fbfc03f8cd3a20863bcbc030745af9beca9933a2c4a36af0b996522cb5a889a0e8d9f5c3f858f1960ae60e396e50b12a15a62e609732294d20ae68996bd16830ce7ad3416b134e31be2e8520f2be84df095643ef2e2b20b1e946bc52a5c107c50707dfe57efe428943e99948d67188e573ff97c94b542bf14288d47283eca78d78da14648342d482ca4742a52064cae5e2037c6368323b7d42d342bc9e4bea18242c59e6bfdc6b090f8b9a6b51078e28b1a9b0b90b5e35a28e9d66bd40a2caf47948fc6b20f5a2d44bea178953062acb)
(br 87
(br 98
(pk 5 14 0x33111fc51516c77582a320179375fe070af8a30a8a29ab1de57e920710e032ac072b)
(br 263
(pk 7 19 0x16d53fcd43ef9ac77580793c188d188f5d652bc449ea2a47c0824d76eb307cd61580f54cd57a8a79aa78bed514a425e8d95d68f6fc5107e30a57a8a7cb72b8e29238ce5c9f07c4ccb359bf32f17b8971923e88f44d858b1279d5eca57d1bf)
(pk 9 27 0x54e0b21c1d7219029ac1f572b07c0e4f01328bd3554389f6678bfc6873fc97c68cd658f63972576a03d1289a95c7fad85efc4256a147443a1516b981dbe6ac75f95402c6a892e17c521493aa5ce34ab2bc317fa7c59810e2d5eb1177322e3c627fa8abda51d6a93f6e7aa899c2ef15fb28d76e5703a522a2ddcb87e590563a492524989ce2633e380c67f2bf0d755be1963bad7f720062c2e9a7593506556bf3ffc437284cd27adc7ad37901649bf3c5aebc3d9498e0ac7d11960df5494f925cf1bf25344122a4f8fb42bd527daf2feb85b3594ad4e5c06934a4375af2687c19f709ad6e4f11afb8556e053c4944bd4179af7c8b1d1ad3c57aab1273bf7939b0a354c529492bae5a68b7c68511b7e0bfbbc83fbe5f8bc42c18afc55e7c6050fbdc4adf57d0831b982757d6a445a7b9d449aaf3d04eccaf18a14a90087eaf6b016a20f84bab2921547c8b6b32b85eeb4515e34125d8e944572a0b)))
(pk 9 28 0x572b0ad5502b31341c816d81deb0e69ad467f6e3cdcbd5161f80d449e8eacdd6b7d51a1e527a8a915660115854b341c096e0607497891e3c4706457e4d54f1fb2cc1d1fd606ae5438a523bac9e02166ce04b318bce3465accae12949357eb991e6e8901e0d00f585aaa15838c17ba559d62f8a3349a576536d4236f2af0684ae46247433ab6e038c4258d2d9a3068b9f256472bb1daff93e6daccae1b9a303b1caa67d7ec16bd77cd26c539792e926380574aa03fac8a2f0bb82c568b01bc5e4ae3236c32558a10715cfc6ffb975c8044ab9abd8ef257049567da4f916564d4fedff5c4f249b1284716bf0f8358e0cf94a5e22a8d2cc6bcaf15154a83c574f5fabcb72b409e7adfe492fc0e997e544f394951e2b598cb6fedf7f8d0e8f592284a49d402050a3164a3d949a7f989145a071568b5f815428fe5e50b7f47248a84af145a8b28557e31696ab196ff8134bd40c416945a8df9b65fbfc8b8104f922f1d1e0500db8dfd6e2ac756a935162544a30645b302f1774817ec0a638a804067fc74037915cea7f8c8816fe010bbe357b2cdff72e6ebfc710aa521310e3aa49340fd6be1a85ff8b8a2adf80fe4573134a791fd62cd989b6e2871985))))
(br 121
(br 181
(pk 7 20 0x3ce5097cdfdc4235c74938840cb33cb9fe9e175397e527bac89eb3f53c917889f729a22c7279fb27462d4c1e6a217972cae496a7bf3de484fca4d038884cbef101a4addea6c8b190b3ee9311832fc06194746c97ae5064159ef)
(br 199
(pk 7 22 0x15dba5f2784f5955a44a27a0b2adc0eff20c28ac87912987bce6f098202d262d27dee221527ae7c9e688252c82213651831bfe6de42a66c9164f8d954608b42e1192b9498d886fc923b75964d32935a1e41a7a123c9636b35119)
(pk 9 28 0x470d9e52c07292b63a2dbef121cf55288f1edae6f9a40915eb897d6098accd831aa68ff253aac96ae45df854159febf1b79268f46f8315626dcf702e249ef55cbed0386d35be225a27a0d6eba068c8246de31e0161e8ea2c9b77891060e37176521913e3c13ffe1ebfc21c07830cbffd290d96959e42b4b6396f02b3168b8ff15bc45af2b741b7896ef417f6b95b91d1e44f2369499f03a0c542b23cd93a31b5ca48941ae20d1688882e4ddfee20c9a2c834d40ef80e126f1b512ccb50af1113fd177e09498358ea2ca458dafffb541e408dd732686deecd2bbbc0e1737e82c89e2071b224ae7a4081d7fbe73a2d2545df065165288ba48d856522f764f22b5ba3dde211b3cd5c4cab71564b47d9865ea4d41a8b7d7cb30492f2f864836c857dc3b4f0b9668327ae9ea17070acae53df04e384bfdc2e2106f39046fbc8fa23ed8dfb8858e2618320e886fc40e23a0d665326ef9be8241ef57179f35ba6cbbd05bfb1d66f20d33e9fae657475aad062062de224835296eba7b37)))
(br 103
(br 137
(pk 6 18 0x1526735862de1b93d2659452f8849b5227b586e996fbc80d26658f8151f8b07c1adf459acde932f856489a193669d1)
(br 123
(pk 7 25 0x23a4f996191aaffc45393ece6212cffa6eae5bbc44cfb49f591892ed525e65b97b4d72458b3be4b935a855ac658dc0627c3e4d0dfcb8373626f79ffed212ef6346dbc1b8de0a8b3c49715a6ed32ab4b383ed2df2682bd66f335ae3c35b2c6c4380d4ec692de5c9f77d7806364fa9c8b6b42cde57476887935aea1d159cd6347da96076a49a658569f85)
(pk 9 31 0x2e36870dc3e131ae151d0c93e0325ee4b91f4dfc502b07abc24559b2fb6442a8f028edce673785ff13d2fc84a6d377acc699d9b937bc8551e0bc64db029cbc9f075660553ae9aa5647bc8912e3e25d7cc419ee43ef3cbcb9765a44a4b8142a8f378f4bf242fde6ba80c564fc2864be4b9976e0f83e5359add64d8d57f160b7c4de0b496e7539ae9df9735316e77e415ef30581d7403abfe561b050ecd54e150ef4cd3360eae36c876d33d1d95c64774c7e1e8d8eca98c4569f039819162a36a7456ec786aa93169b5d11b5e8c31070aada0d54dffcde0ba620ea678a85ba963692f1a2ec99e2bf6ea162b1741d26051b50a2ccf1e75a7c36afc27c54236a34e25bae1e408c4a7a40ffac9f32d4293638f4db4595edcbf518a1ba24de3e6743c9f1b01dee5325e951f279338143e8f0bd7c3119df)))
(br 124
(pk 8 24 0x6edb8050f0c48cd624626f53b2b1c6f3645c3cb9908d72657795c45d1192c3e0340a1f2904886bd3de200a245d957c3151225482f225912845a884a36e25c7a4cd382651211abd1e2e512ec90ec98848842fe25108cc57c0332d0f25c24be09e91c54e923e1b4c4316f790dd16a28795c46af4fbf2bcbe4b45bc57111834d4aff23218885ba9482e462237ea206fc454cf2193504e5f7)
(br 112
(pk 9 33 0xc5aad2cbe21b85cde1f0c80ccb6aa2d09e22f12fbd160169a056e08cc4df8a8e2954c33eaf126f98bc7dc071880e8e7a09462f112563c68488176fa4efec8d470f85e53b3174e5ed21f01865ab42c168b3c502122bdf4f003a97adcc4ceaf59b696e2f938ec8d346334accf9ee0ab880446474594c0e22f3437cc604dad35111a28620566add66be04a399a178f4061b9abbc45943e45a794dab2640917aa21c1d1b4907a9e4b3b2451f5bb4c67ecccd65839a52e74cb05b54d61ba8a2d384af15bb4ae6454bb2a652567be5f7b88c443d07dd37d66f737e2b5544174f350f8daf11913c252c53891d972f4f4586e8526a8db86f4f79a6faf8b7124d458df4f855392cfda481d54df4b96644336baa0447408e6f107e7545112f94e324bb54c4df1d9098a1788adccd5310205ecb4618a9e1aa7c2a64cd6ab7ba492e5f0388eef58da0bc1c6d32a949f910fa341246b7354cb4299d5e17a8a2d2c6d1beda25271093fc4815987514b9a168426b2c061ccb7eb07f0a49fc417c50771a33eb349a849713e2d444697966d56eb5bb4c374511118cba34e1d5aaeb5fbf)
(pk 9 29 0xce78c2e2fa35be26b68ff3680df1a17c47ec5e1ffcaef37cd9e6282e82ef3486f97aa4ff25c9a42c56711b0b4f2a46dbc375e18918de09d510974ff03894e7d16931d864ae19716549bdf259ee468ceb9df109bc126c93b9f3dc34121f3b368640777c257fc836be936a7a92f29e6bc3500bf73cd39fdd3695c8e317942832de188b86c5ea212c47937913be369be25459496dd5ff10bfe41a3135095b91c96af3d0486f7fbc127965369fe6b1895f7c326f2310417f243f2bbc6c962353896e9765203ab725a2c1f07775be55335e449fb7a95ede5d2e44c59388b7826b930d6af41656985d60f4983a6f5142a2df69cdd20db2d0f36ce680de5aa6ac092cbb2924c66bd48e8527c49e6bd0f69019ff3f0ca7958f37f04db14ada5ff8abd527a9b35778340a4f0dbcc540bdc488c12ff0ae14f1470dc62a294adc96a61e2272743d16d32591)))))))
(br 90
(br 156
(br 143
(pk 6 13 0x7ff9ad3506e765945ed0fdcbc5f8e83233ef8b7950d0f41a8a4dcc72cb2f6c08665fd50875d)
(br 139
(pk 8 21 0x85dcd16cae59cb92c3f4744d0c4231ef1ca59459734596358132a6754cb262114d9cde353cc8751af2bcd4be93799bc8c1d502078794d6e7969abc0e66795b31a65a0d028b1e10a1617a57655d22c8fffc6ffae41de5c02c6a04f6b551d11f2f3e32fe55c6f8d341ff2cde2372f1096726656a812088edc23451667579645ba69aa65456638dcbc3f41965cbf30ef45ed15173258f8b27647d1599cb9bd5e1719f5d288a80f19c9)
(pk 8 23 0x218ce8ec77ac3122ac68a52d638a5b896eaae6fa3a3c12cb6619bfc010bdba25ae2ba12818a11b141ddc6581048395d4c32c044214a8b71e52582b24ddf9f2dd55fc8af46b9cf3215982a966b454595cbe879e7948c6a4778c6f221df2bc4d63b33eb88358e3bbfd0cb75b32fbc81cf1a16155b3ccf1658843f05efffb4dce151dda88c18eea26b2ca05064d16c7441475ceee8b789ad2754ca8615e1f9b7da65d3cc481cee0fae69a79c7a082af10b89b0d0432230222b0cfdb4cba07ca20d377c2bd4a080f95dc6569dcdaae71aa6a885e3d964340b4cd61711aa506df294ee1d89328d6e34cb9786b731d8cd02027b5e5c2f1e668deae35a23f39c3e5f5eb8041f17a21d0f6c131eb9903be35ae9ce32235931)))
(br 116
(pk 8 23 0x16c315ca0f413f70c4f66acd2708f74a52be056ed502d86859d5027ec1af2d55f08c96b729566baee27b79e4bfbe06b545f813349e155b2197e28570bc2a668148eb34f2cc5acd7c63d70be289e2a826aaf9308f46ac55cd1c665519602ee6d15cbe1f698f50b6fb7897e26ac3374ae1f5990a1d596b31c4662f53a199f2aad8f357788d8f4ee3109a2c3a8aaec78fecc4755c5ee5b0fa18f56647c52b910cd5b794510266eeff)
(br 56
(pk 9 33 0xa10e65283a2d7ab740ea7a881d6d12e0c356051df17aae6222ffaf9f693edfd5ef20d17c8c72e3c243ffabfe8a3aa0c5ff6fea25311835e554f103c6377f072197c46513abbcf8d2da65cbc873125cfa8f307bf8dfd4bba2bc9b069e09073c70f04452893692fb92cabd0f6c768f2f8bd1963d5e4f36cf180f066610d1eaf0e8b796574080e2d6e906abbf90b3314a2a8345be8d03cbc55295fec8ae83c680a3ccccd515badf85a0d1e12f5655f0ea8119a5a080e0e92d348a2326bd4ae7fb2fede41a128603faf42f5dc1232e1ae8868ff333e03aeac797dbfbcf2d048ffec7c9f21e50e2ff8141a17af2240798d294ccba788eaef36dea2d0701ddef5c6509d520415de7dab999a4f91f440783a5f7906abcfb60e6ddf64598cc4b8a231ef2234185a23dfcdd0d2079795e079070f21e2f4234787412bbf3e1dccc52af8edcbc5ff2585ebfc40911c42f4bab6164a95f22d1475aa176537febd269abcbd06ee78c2f50f0353c86ff13d2cca4462f272f096feb633f1e5d3d0462d658ecbec161f88a1bd496d513e1e78dcbc268b1bf8909a1df9651d0bd2ea3c668101)
(br 216
(br 210
(pk 7 26 0x1724f06a0be30b94de41516df88c44afa22fd4a79aa17db8534d53ea5fff678ee972a2af7abcbbdbe1f863c6e3083c8a146a89178f1dc4b8cb5a673e40d787d2c22ae4184835bfed5795f088ea8f0f08e5787a0deaf2df27ae4db60b5b1eadcee8f)
(br 112
(pk 6 12 0x2e312ee835ba8e2221d0e2b72b9e30709cc5ed565ba0c440ea798d34c3ada42cc9ab020e782d4a6ab4b)
(pk 9 25 0x1ea7907fd48955fdadf457894c9ebf1e96c5b01ddfc88445417df80f236dc294890f450ab77c9bece57862dbfc2fcdc251c430a912d93db125a21c3c1769b7d7c24ab4e12783f56f8bf157a911e93c8e8655231eea514ad683508e30a8dfde6a65f18f484153da6daaee21f370e60d5b92f334cef231f2a9efcae4c8f99f169dd2c7741eab0f91e167a85a0c83a725893d93c1bc5f6c8e4ba0f2dc978f7af40393f06db106262a09ca492160e46570f6e245119691d65dff74685a892f0ba65e51eda0a490545328ea0cb8fcbb97b2d4ebe5186097abe316e878913e0c5b71a1b05a8bc97cafaa475e24fb2baf42f25a9d712bdc8ee11e1ed3539aa4afa15721f999bfe23a99dff858cb4bcdff9250e03c7579725a9dd0e76415a11e77ffaf4f6a1a16dd41d1afefea717e0a3a8b156894f72d525a180f3890c5fe73cc749f60b517f94506f2856a81c5a2fe991deab73d48e2d6e88395ea2bbf906ae239e88eff235201fcd32a2330a3bfbbafc8da65737944bfba2f8f4df068627bfc450f21a98cf88a38ee8343650a9bc27c8d52f10dbfe78e4fe21ed3972caf76b0f19dd0666128a554baf)))
(br 124
(pk 7 29 0x2648c4504b41a798659205f5cba4bc97bfe3ab2cbf694797bcb84c3f3da0da0bb23157902249e4cc59f5ca23f06bcbbcfeb8eceab0734d1af6525f1642ed10bb2d428b073f5ccb0fc8ef2f7da21a8b9785a9e35eae80e1a4bcbe4d65a84263b29f2c863ea27c5dcc089997ce5d965d6fda68709bd47545d751d9a7)
(br 96
(pk 7 21 0x815fb2ad97ecf99cb2df0e6865f87ffb16d7fe678ee97d94091de2316f93dba25a62fab8257e2de394a232b8b664330d09ea52bf90b40bcb56f7f10fbf21a991dbedd27ace28330bce21ccae8125eebd15d4a5906bca188c02124b1fec8bd72f77)
(br 127
(pk 7 21 0x44a83cc6804a0ff47d7abd722baf43a8d49bc804aec6a942ffdc45a7f60e2e61d25ed5039309fec95c8c010e62d11accb612343803e40e1d27daa4c27110d4e782c831278360b305c30e96c52eeb1b0b04916854bd24716340f12f7ebadd4659c5713da015cadc49c03522527cbcf462f4b7514cae266bc45add0087a0ec1a49660e59ad9e8c4c796e814b)
(pk 9 26 0x4b2644bc95c1d7db2f8b97ab2abadcd4e4f95dfae813cf54234465a9c304cdf4b78cf2cf8bd76fb295d96ba40ee857f107127f32797cf2938270cdf5d18a2cbe26fc4dc8839c0accbe2ffa8461a1623deb9756cf54c93d0c26b91f04424b63d8651833c64e4319f915eccaea260715f4529095d2fd0daaef599690c86b6af09bc45c6abf207026a46e0d17ea3cc1fb87a1b86f28e04dfaf718cc1385a28eaa29eec8f179804c5670ab98f298358e4b1125302f247eea288c75354b90142f4cb7615aaa7491e82f604af788f5be07028e605e021cd7b71e3a89a97061b5278f7cfbedacc467cf91298dbe4757f63356c4824b423598899cb683dfc070bc1d17fdcbc44aea0e672ecb79a83c4f118320c1cd19074232c5bba0e6b6538f35581d4f7f60d335274501d6de4464b1203c5b419d6dc5b4a4939888dde3622ca794b7f6dd16fa8f2aea1d16a3c0a47b6bf5d249f4091ef117995e47c43dfd8754e532d99a8f123b20e8884a85e5e7aa11792d80fb73541d3ac355))))))))
(br 102
(br 98
(br 116
(pk 6 20 0xaa2c7781478772ad2cb68588b5585e8348b2d287285967b51d79b551617b969387483811688c31adb603441e5907bb855a58899a36f7dd0d561d86669e311b308b6814ff)
(br 93
(pk 3 3 0x222a47fd43)
(br 243
(pk 9 28 0x250094aa1109a8dabda504f323513c9e5dc2ef57d72f11964374740ea147f5eb7f16b749659350b8840e1b8cc47cb05f4a0cc723aa730ed9686508385c67160bbcd1b8c832a43f7e810bdbafa1522046ee8f43093dad5539bcc4a6d989bed632cd2afb8c47dcf30aba24bb463b8eff5fe2fc9615337af5e506ef090b8376eaf22d3788471bd5be1782b6397e672e3b690ba3a36799ab1d0b87cd4429339726b6425ce6a10c5adde3fd4e5392935a497509ac03be11804a50ab554263d18b05fdce5e5cd2e7eb92965f54272f4854871e7dd5ea137b2c1dfccf6935aa63fd6950b385c37579bd0c44cd08d77f27911d139d042e669bd6cd3eff1906773cd795980b128e33347717f58581d6a9f18f8c6db4e7e64711189045cd9250c4e337bd506cb216373da12b56884aaffa8417d220d6dac35b2c870562c0e898bd)
(pk 8 22 0xb67fb4c6c460d2e9f18965479bc6dfd779a4c566b3b99a734cae377abcde36313a3079fca1891be8b6fc7c685e98608efd2e06913bd7e317d25ca30b110d8983218ee8771ef851d50ab6d9566310855ecb0c6cdf8efa62e3fcb63d4523888bb66831dc5783235665d2df9004777f989ce0a1fe3ed60a9bfbbbca0cbb8e3cadf2f0ccb6477aa2b97b34f3ee0bd3fcb65f8b7eedf1b528b6cd1dcff2d9e8ee83268870ff91ade48c8f1d4ff3100e91f68c49aca3b49c32a5a46d85495aa81474cb4fc2f40d79419a31d8758d01c049ae5e8f8b23df5e4f2b6518316e6423154b8ff639324a5fa5cf3217c600fa91ddf3cc9fbfc423fcc5645f96fc9de08ee0d0531dbed641f72196df40a8f19807481a46a04ff6e846ee5b479e86d8e6d8ed1e879755bcd))))
(br 50
(br 209
(pk 8 26 0xf3af03bbff304cd9261b138211bbd384455f3830abe70a6a06c4d1e93f9f378ab208c99d44d77dee098650a862acc45557f7862196b0ab41d28b2ab740a36c7e593dbef7791091e478e632c6affe0aa9d8e0e838193b9340678c7317a47eab04797bf98e873f3c9560399866fa813c6a217a2aceeff19a6ff7ec750e396d20ec68b526db52893478cabd2e79a08b9bb2aa417949d0dfe317d31df488ab06111ac49bcf3062b08adf2c8379af3ca0d10ee06b9a2c1765a88074be14078316ced4e0ecfc3bb350c628353c79cb40bffcff25d3c22432ac7ae66d6ff814db01e9345b54ff193d)
(br 235
(pk 8 25 0x79550ea69438736ab0aa049625935057e1f95748f1998ad3f1304c14831dbe8260a4b4756478dfe19d4e9e8b03bbce5c2aa127dee764cb3bc980e3574a5a9c85179d7bcb6d88c1186ddcb28215f9d28603bfcaa0d6ee27af4f41d8387a252e35acde5fdafd73c92f82a21598a4c766d01d4c6d84fdca4193c9632087cd26ca469e64679f793e6a3d7b84fb9703964262126a14da84d75e790eefd4e4b0ee0c12aa513d3512f0cff239e4643dfaf7359104ca53347ff5086581cf355542ebfed569315e504c77a446dd15506134617cd6ab4fc07b74470cbfaf39665a8baffa30b7476a12bfe232c943abdaacd91686bf1d8a83994eee311143198f)
(pk 8 22 0x6d82a2b1332c4110a9a629fa2c2f1310b75e304c627711bfdcb25c25a5ca1c0ea4de30680e62d2e586e14479417338ac626d1fe2f4f345bc88d0dd7afa25066f3d3c8f19ffaf2a5e40f447d1683511894e6ebd1b4372daad4212ef1e50f7482f543946bcd22a10d388e3c530f476a725957c8ab0c8e8f04bcdbf85eb67bb2bfc8f2da8835a683fa0b63c528358ed54159a5ca6153fca94194fc9643bd22dfdbf2245856b66d94a27b342af520ddc3b8982a112627aa3b96d27943b471d1d78888dacf217873479dc5640c59fe5d334235e6d9061b4f1965678d163179598ba96d5632c96078ab3fc156d8bd19)))
(br 34
(br 105
(pk 6 13 0xff1fe311b0c54efcd62d87e2cdd8f7b9460c3159874f4a5189fef7652b8d3a61f24e0efc5eda580eb6538a91be4f23d18acc2f19)
(br 209
(pk 8 32 0x231541cc681c565a018982741e7b9abbc637335a0b7ed77bf5da65b45a6a040e81df685566216a9ce314b9ed2500426ff20d0c1d2d8acba7b564298080c8d25c66152efd005065d1996daa15779567b9eeb984cde368ea6905eef19731b9cbdac7fa7d469c03b2c3980c4f7f9b62325c5f808ad064d9f943d498e498ff25d6c1c56a916d54da5183433d0acefcb1f47d013ed0fbb8d1c19deb67d1507f55420e2d01c0727a4a7192e64143ef27c856719e2d4e36a2761dcd8f1df9b4324728483369e28dfd38d3f32d1dda9f57242ef7bd7802334399f6fcb3189ac6e9d5406396a5d2296190463de6950e279dd2e2308c52c1acc6232af196528abf53f2e83a071190e9cf46d1df74babffbe81d7ec6c58f)
(br 235
(pk 8 24 0x1069f907a541e0bd4b97fbf94395e751acab13e663bbfc2d2ff95e4196959e8c8d25c512caa2a958393f4303a14dedd2308cba330c85b022a03a0e0691854563a91a52a1fd19a72f72cf697f73553589516072e623d20048d7e0088df506aa5912ea8541918a2c322d063341430fb75025512a5cbfa78f10d5e3215f903b3f218b5fe3c80a697e266febd55f4195fa29dc8edd4329baff88cbecb34253a839abfe9fc783a2ad54db5994dea1506943b758e2a9595ff1d446ebfef2dfcfaffe588fb9917aa15d20ea818f6358e6db7f19b3f067cc154d7927eff4752fd7a27b1d666681ca6dd137670b8afc91a770ee02f7af20fbc8f3d19ceea57a98e8e03abc5e4181c54f21f7f97ede01efcbf52b1cb2affa6e9eb065337afcba6d47cfde3)
(pk 8 29 0x37466ae3d7cd69408048ec7299b4830d150664e7e544a35e25c02ba0bd547f956168c88d5791c9a3a8643a790c8a9e58e5632cee13d97162b0662b54010ea1afc2b1e0663c5677419b6c779314fc7be5aa8b27f8e6d451c64b32b5a8442b916e83c772b0a9bdf45a83374f9f66c78eedd6925df817dfa4e6db1d029f8b4c48b793cad866148f49a7e8d3ccef5e0563da6893f1eeee0e1ccde2fd349342a883c184a2a0bdde6587daac2ab6347f41c61fdcc9767347543a479b483ac926751acadcb204553bdfb48554ed53cb9691a0e99a2b4de3c411ead90207777f91e0b7fb5ef163228e9b29b4cd19bca3dde5fa791d37378adf47a5f89bdcd6a1af7f65e3))))
(br 40
(pk 8 31 0x3ed29cdbf69af6043285065cd28763419224745459af284754f88b12aba9cd818f0ffe1cc25c2adc5aa854e6c784baadfae51dff5ba832e5c02220663f554225865b608e4baaca73118eae604551585f8d154335e4f3ecb116358d6622b655100c7604110ec2abd1fa45292c028b1562a8e68f28757dcc2854e70285799aa7b5735f855aae3de4d2f35e93030db937f857a4f4ae4270242f2f634aff8b64407365c0afd16a16a8894c9466196ef0679b55cd5ccbf4fa3de67e00cfb444cb175ba939a32344a22d56aa4f854d2022b3da19acb4345888cc08978d27eff7906101d5501a688b65efe1965b41cfd1ed87ebf6987de6764e6ae422f6a3a5d0ea2ac68d5658563cb939747462f282063db5edff26ae697)
(br 74
(br 105
(pk 5 13 0x2bd7b7e017ba308b67a0740ec325c14868d53b1a04e71e0eaa90c6486ff)
(pk 9 30 0x411dc6506153693cd2856ab5ae46f02d104aa8972adf89e835f9683250893104814aa66bbc122a191b4323fa8cb0945b1c97fa0490787aeedd169554e4fd4a01029e69269e1936eab08e25fe530263d5787b1652a0d0af312195981932ce68562dba279bcd518506f3259b2cefc135e45871e3e6d4b767e47abcb450d7a3c1475e892be1afcd3f564ff19cb36577168149f57a0def26419169e36fa0500867d40554e77e6f7aa2b292e1912f0d8e9f9b67700814ff311ad26771e8040a8f218cabd1caf53b8c1cd662d6ebaff8548e85692cb55a3094c1c6abf5173a083999a4290b7fd7eee45fb8d58bd233988bf355afc5563e4a6689108656431ca03e3865c5b54f4ff22d064f13f1c211f34fabbc2b4720df94e4c25bba897e2b5ef18260a99cc4a1b49aaf1d7ea551778cb851092ac97ed2abcb9cf99cef3b11cb6d310fcf8ac690a8999ce9c76032bff1e478554e4fa90ab50e32cd5d2021dc052e14e4c25fe004678a862b18c7be7c64d3798dbbebcefb30f7dd2dc79ac067348a86f3442a1197160536daad3f693fc0509073ed20d520eea917262189c7033e75e7b0b))
(pk 8 23 0x37992d42bf34bc969fae258e8b24d5e399173f146e6130700d3407485c5dcebaafcdedfb462990fd52597eba8d3927426fe2aaf4d3a315a65e5d7a468655ea2594345aa571b2cb9aba965faece6d2e5c942096c98ffe32d4e0712d78cb9f8c41569279f474b2f31563668743009d90740e9a279f128bb75064cb45c787db5ed207e5e15e2a7ff15603c58f40297288b53e478b4659e315f4f0b39727c73268adbf8f1a9cc3233009fae558d62d1de08c4375e507d13a8ef16fbdb13e3b93ef225168f57dba9040c9755))))))
(br 60
(br 105
(pk 8 24 0x4159fd2d9b853692e25ea87ca65f2283be263ff620e14de1f2d20c5441faef37fc67bbc5e6d34123dc8f12d8bdf689f4fa968253799bda79425805a525de82cab3093647f503ffe26dea77fd0f9022526fed4131ecd96180ac31f6a81d32532bbcc87f50619f9395c6493a38de5a25a4e0fc1fa81f87b1c8e2487b50978337dc9974cc43e83bfb25d420d3547207295ecb0c868a593fcda5533e320181c2f27d3f25c1a6bbf9061d37bc47d5b49a29b26f3f65759b7f0744a8b4cf443caf7691e8d826154413f4324c31e0c402d2cd53ff34cb4cb36983b4525426f21bcc49525a69c282772af396d25b36474ca27c40a9896c7c17bcc1d37bbc9a930999f0fae42467060918a981f7988c240e4a59a5d3f189027ed30a146e3c4b47fdbf)
(br 209
(br 143
(pk 7 19 0x3eaceccb67c6be02ef86c8c974737c34de3fc488e6208e8dfa49c14df15e2074be49d9a5b017e9298a12311bfc54618be8a23d7b55ac1e45125b188253d265600ce74b8045d448b7305cc4814f6fa3aa727d743bd183175e2da21841e8ebe7f8ff0127caa1fa4daa3211e04ba1b078f)
(br 59
(pk 8 23 0x79efaccd6123bfd05cefee948bf4407b91444a46b902b7d6641a9be988f7530103462938ff77f12ce3cfa47989efe2b32fa8a52f56d06b06b36d498c91e2efadf13619a7d19fb33487ce8f517743c67d06a6519491f0487d98be326fc9bbc8f2f9b0eeba53f78a1cf9b218defbdcfa623b838d61325f42599dc6413e21b8f1aa5d1c3f6f15c41a9faeb1c0cb683503065b11a1e5554a5226bfc8e09bbc3f26b34f)
(pk 9 28 0xff4d0957c97b54b65554a4d451eaf4a4df2fd748ff41c5f5b3df550d067d7719bfd882dbe1a3c77f6997cc4f1b92fde344bf3ba0df4ffe1febf2ad06057d51d561ddfed541973164c253e7c4dcb5157aa863425fb69cb57934ee934f0ab15a73f600d4eba7715a3d7ae7f95eaa0545191056f492e0c5717b8db6982d8e258a1689e924b062e83a128b1e0947177488f5d195eb927070290f7f90f097c16863666b2c660524efe199761ed8ba9f5f640da76a97d912070ab6c45a727d5448a406f692e69b9aa732cff6aaf8152fb6b0599f49abd1e10b1ccd2345d67d4e2ae29a321a383a36eab3c48f0f0492e9e1b193fe041b495a4069a5957a4c5df13ec50cddd1e29a5c3ba3e2a348aaf236197367327c2a874e3b249a792f0f2284a39ea322991d0cfdbfcf578af9eb8080a2bd14f5c0e09894c5297700c344f933970f229680ebe278a82d15457bb68bf1e01d7d30927278ef7eff0264e4c2a61ae29b48f31695499a051b5d174da3220cc4efea3ba83d151edf25d27471dc24cd8643b323)))
(br 53
(br 235
(pk 8 24 0x11a05578ffc7048bd3f7705db4f1bf0f9bdde093ba0f7c8b29356cc66175dc3e12f7fa51151757efaa63c5fb455985ed2191eb55f4ef1e656fbbfd453879f50620c1d4cff0c995dc492527fcb29a64668380bf342576429ff6ae6971b46466ca63c6695989de4159490b4bb2657ff6f502615bf4d10f830344a582a83948f16ac194315a8025d049752e0a8cb4c79f5fe9e349fff45a05334962519ddd1413e2788c92e8f47)
(br 261
(pk 8 19 0x178b8e1913db497478548793e0c87bea344f0d3295597ddefbea2bd3c0b115dccf89e62837a87ffbc7a93d5215254c4dc9e1705f42ee6f1fff477f523c64d5533ea9417af8bf0f823fcda5d15a3cbf4409b39bc10b6c96913ebdcf7e2fb28f5ee5350afcba2b47906f712b6295ea63afa38eef8c9a93428ba9e45f7412e47ca27acabf2989e6d499fe3fddd7e2b23ef9248ede14a2526bf0fb2abc9ba4122a5bf1)
(br 50
(pk 0 0 0x0)
(br 248
(pk 8 24 0x4093c0236af91fbe4fc25be4d7d19bfc5fc705da62b1dfe96d5e2616dfe5a78a38dbea409fe2b008c9e2193681d7412a5806fc03b1a9a1578a04faee5a4872f0754924a6f5134ebc5be74ba1445071ffc2f41d2d8ccba7f8ac337252afc7efafa5c26bf5c9cbaf9b2ce6b99a90909cd3ed3ebae6d578818241843de717e525d5384b5e4f8ba2b6a9cd5393e0e9fe3272fa1c4ba6a15ed39cdf17fc4642e0cdc8f6c905ebc1f948cdb3239be6225dfb1d0b423c57ee8773a5c5619bfc81c694e178641dbd77644091fe2be837d1b6fc7fa78ff00b6ccf87a5640830eab31de250bb95ccd20d6ca1bf14d3456011cba850af6b96aa355ac8f3c64cdaf8c6279b0241ca4d5e70ae88546fbed5cdde03099f755f1af8bf7e1ed782a9af542e9)
(pk 8 25 0x11c255d664711fc4aa01025fe0c20e85702f4646bb98f423fcc4c76afd2985506bf11e3c77284ac2d5b008fffa152fc5b0615c7a781f2bf50a51f07e1e12552befd26b321faa10fa95f423331a5678a3a588136c1dea157aa36da4d5f6de219238b4342f58d074818f518a0929be85eb1a9f95eaa050c934d1a3ccf8f5cff198acaf3d7ab6944b37fbe855bc62a3dea25c568e51038c61e41b348a49e9bf3c51e2b6d5f)))))
(br 235
(br 27
(pk 8 21 0x12df78a0dbe24df145a45191322df115bfc4cbb865e6935e21a5d9914777f91825c4c5f52cffb2bc8abff4f504dfa981afeccbab291ac760129a08145636f157d1106f5359bc6f6c17cff540279a107969aad49a5d7f6af04bebfc92974f21be9be31259fdf8cc8eecd05e3d3bb9ca6c718abd32355c3f14a45a1a72d2e8e0fd8088d322d49c242f15a58972054aa12fc52040f2614fc25d96ba47132ba39a15fdc789ebf0cb96a14a5041a36c76578a1a4d5e5f7f6b315)
(br 14
(pk 9 24 0x12e3d12deb062d20d546a4fc1d4b4c6ccd2871eb2f2d8e0fc9c130ca978b382603c7d99e2562e7e6be788da1ef5194a439665c795eb28ea17c56647fd3eefe2ebe997557cbf6facc56a62ea4e2d37a0cec91855aa907ea3c4aa127b574264fa3a0e88cec9adeac6bea145d4c29a94b69e2368969acdee03acddca30609189df7cbf36fd3c47aeaa18fa9061fa401092a88c76497af2be1ee591e7ab317f046d2552d549a3c4c2ac1f882a4bb505a1d43c1a322ab34670bbd4ee3d206bd2926a3ca1c0d15d26a8243a8f7d2b4f174af87b1c1ef8c313cb44ff52184df8a6c7fa57b7f770bafdc78ba469485d4baf8be01579b4642ac5d127ec772d1de195f272be521eba68ac32aa16bc566230397e67d82d8eee2b37ffa3bbc55eba3363deba629fd9f46c77120e8f7893232866917c65cb01e2d00b7f21e0ec70640e469921f8868d4629747)
(pk 8 21 0x12ee838a408e64a7f8f5cec92f86fec87a5c2061bfc1d63cfc774d21f82c5f2692ef52ab6877f1af21ca431333c44b2f988a8ff17cc6cc409892e338f17e242a66abdfda893f6d2cdfe03a24ac198f4f2fc9e057b8ad32132590ffb0aa8a3d4c5ccb31d60b259cd51673073a725ca1c4b91605bfb1c6d7e555087312e1e4f2fc9743f059063243450e8334ecb07e7b49a9f228c4da32ee673465a697d451ec16a7aeaba19b046678cca3caf365f47)))
(br 84
(pk 0 0 0x0)
(br 50
(pk 0 0 0x0)
(br 40
(pk 9 27 0x4eac53e7cff1ff0f028269f0278a5864829f9ac96f1189357327a5c026293c1d87b4cb677578960783c94a196c9744bffec9489694aab684f4b153d526fec5a061258bcfc0fcf95877a7234cc332fc4f5b437f8ef5ea23bca541e15055b43316b3e0e9025782c813f71e21867c4f1121719bd4d5095b0750f4191e838abe0ce3aaf4a4be77516730631dd54782ea2062783b0a01a3ab7a4030a6f14b965728790f4f39dd92a95e326686d2581207e7c2bf709b140c6d0eb2c313593c65f8864565f8e803810c84c9a5757b5cd1b4069f1b4334e20c5788c4f46da25478ad82d4e3991483294793f44b6ba215ead206694b89fa100cdb1a158754e8e29c7fbb9eb8b4f35bfb1a4b279f7a86d864312be518127a18147afaae0f7f649a5d02be4b9e6bd50d4eb3707bed6fe4f3eb653c184b5f8f0cc542ac866613635ea8f1680f25bb20e8ff3692e8714931ff02d225513cd16887429b49aaf5503a552b354590188742e95c9974269348192e8e2949615538ab06117c8f812aabc644b9961925efd70dacb57517edb57a5c8e4a799960679b9a279fa7072e97335065f65bd56603692a85c1d4d27c65dcae8d52cb7f5cd8d0a93e72e42a591cff0310ea725dedb75)
(pk 8 20 0x1e2599aae1a38d87d7e409743314fec0a9e6f91c438d0f730abcb89ff188ef1990552d0ba40d204b90da701b1aff0df5d6d91ef68f5c0aae9ffc868e7fb1a9720688f6a49cd79895e5c061ba225c647db424fd9615538fb17e35e7c0dfec9fbfd7c3cd8a1a8a8132c6c810539abe2fc5702f69ea9e1fb5fc680f2a88e5faf23c185727fa9c2bcb13d1e6b18a882d4f948ab724ffd4f50d3fcf527804b67fbe864018f2e21a2ad10aeab29064184abd5))))))))
(br 84
(br 209
(br 143
(pk 7 22 0x59ef88dde3f69a9fe02d3222c736a2802de1b5c6f9ad35485c426f57bbfe8b6cd3e989e5be2469fa2525d26df23c785df26ec7c19bfe222aeb75befa22c777d10d637be6ae73348afa23851738b495c62312af3fc2ef13ea2d12f5f54218377)
(br 59
(pk 8 24 0x2ec68269de8c8d771694c1ce3cda87afc21151b4cca725e46a25f913dca24a0179722c796c6cef06408c40ec1b1de4db1b08d15dcd32d2610b61f0a3c99a8347afcba153d7b3204c692fa88d798f378d9b65b6f85446978465b7737d75f18d2da2e36829cb235fe4fc251c6d6ee342341fa8f468f1b02bf5d30910665a472a834832d896e88cb95d7a8142b0f16c317a9123906db0279964db4e1de04de83299439fb1deffe6da9c87fab1a7fc5133ca28a3e60d66473341f41ad8462a6d5f)
(pk 9 27 0xf8c251747fba7d94c1ef2ef8df43e6ff9a52770abe733855b96d641799b0cce7dfeccdf1b6ee6d796a9e62e66af85f159ffbe67f1a7055bcc2f4ef135a493e3603a2196175127e9cd4ec12c12da2fa83b3cdfbdd1e77a7b93d48e8f7d27e147978956211b428157215af0c6faae60c76fabf1e37f812eff062636d6469a93ed79277fb05954ac66bd64cbf227d6d229a33fcda512b5c92e469688b2511369fe4bbeaf8a920c57bed5f2669e44a21498edded536fab1cdf12053d48952af36888840be260bb931fe874fa77fec8a46be85355c163ee0b311dca6ff33412a0b6925cf1a9cff4591a5a27ca702789106fd5b4255f3cbdf54ab049ea45e454fa074ac4413148be4f3ea2d19ac7c169fae4974719f2a98d1149d0603c1d4fc626d2a829a38f010cdee3108d79af25ea76f9ba1202ee8784a8792f3584bbcd4dadf37c191506012e8288802a60b688a95e250a9fff44b9563cdd128a613f7d44bde433d537efc3d7057aa49be23161baa34056f9b23d14ba0d63fd133c8150f171f26defe6697e2a227a9991cdabeb323)))
(br 53
(br 105
(pk 7 24 0x24e12f23333eb343cfa79cab919a59bc8fe72d9277d156138301869c83a231be5a6f3483f509679b2701a85ebde49d7ea2b319854b6f5779688b7e2f16de493c1a884e388bf51c8f7d3ea39e83e8f26140a6edd3fc5ff0963bebd5b46d4196de217bfb1891c96be0c493d316947bd5e6f7d2ddfbd4e3)
(br 222
(pk 8 31 0x39c7199c496cee471dcb7bfbcc1134cbf1082974d6870bb1eec82f550ab7f904c544425128aed7b54f684cf8d469c1ebc7a885e499684251ebb55264c6d108c47a3b3b232d4eb99ebf987eeffe668f5d43cbc24a9cf5d9495e6e5e1ccf6887509af4cf9a1d16c7948e5d3e07368750ac9bfa3c26a7e595e949e6487c6232d3426ce6826f92e77f33569c4d21c72eb27ab7d5ea2f153a0f2c5157f972efc53928cc8ee5e7b684f2dabe47934b27fa0c4df1164c546e4177d4597c3b937a8ffcadfcb9f2d726f908769f478762adfd793757a5c4f8db3fcaacb419737b4eca68b9a5ccb3da4f88759397d0a61)
(br 235
(pk 8 24 0x41efa0fca89ac2df57f60506296f5657f6a66f24c17a5df829897cd3cd53c55fae8f58309699bce31e64e15968f6bcf59483ebffa578494cccf283b31beaac623d0294ac725ce7cde8e790b9bc2f6eacc26f523beaf8f28e2d2958ef10ad2cbeff31dac5e77926896f92d066b1989bea02bd5be6b93056251cf2f34af6abcbfd45291e315eed54a5eae7ca156419c6be4502abc1f65fe833d0c5955ff46fa39ff66ee3becc54128acadf1e8ab7e6ebcd8f0f50609314dcf3badf639cf7e1eb791e561563c2bf467949abea25969e2be795fa7e2b651e94ac7097f68101006bc53ef6d)
(br 261
(pk 9 29 0x2d86aff2ab37f3b7c62ef29afc4225e3c2a45fa12c18b65379d31eb0676454724c2159086528f0871256451ac1a2e17ddae2bc8cc56a71736b01dc9ed45a4884030e5252e487043ca7d4d3a23569c19ef37018594ec659377c79831e62e2c2865f35fcb0c50546fc4524525262e7a12f8b6470c1e5564bdce3b908efa63babcacfbee3be547bbc2a533d4f76cc1906152ea3ca6fa5b78dfbcd00618a1725be88777792d98e8a8e455d7cd37e0d5e458f3d013936973bdd72a2af8a305a0ebd29f22ea0e04f3ea7a989bc2b4731d07e8bafa87bc5e53445c58f20c7ae77c6f225698ec8e8f1b65615dcbd40762e514eeeff11fe892bfbc830b907e5451f7e05e21dde85938147fa38b5be81517a974a2b2f9a8347afd6c4b16d1dfd9dcdb0acf53f0bdf41d2ebe6a3d7e4ba610a8e66529443abda6f71097c5a23ab94df3467de314f183097c58b3c5952cd5ef3ebc6fce33c4cd5fa9d8d33ef2f523476fb62d638ac025f006bc01fa795fbd5f5162163a594f292bfbc8f3d6d)
(br 179
(pk 0 0 0x0)
(br 112
(pk 5 10 0x40c52ab54a26260b6d1b515b2189aad4a8a4b2ddf8aa816693093f5d)
(br 248
(pk 8 28 0x4a5e54572f5074b6fad579639043d79a6a2eff7cd075450af516813258325b6c4bb7f3ed26a15662b8a40a9cfb4337f92dbfeab09a93511592dd39a492c5893c68f5dfb06dc5df12f1753be8cccd22cad72b35d07ae9a25f88154e011ebc9feda4a4ff01ae64ba149af6926dfe849317542fd9fe857912f73cbc8147b617a9d7ff0750a4b5ebf2c7f98fde3d3f64bd785b7d7f9aa8b250979797152974fabf792da5c47ef0bc7fa5896fd8ef21f53967f92e10fc677b617ffec9e2dabe268179ebbb9bf26313cca41796bd4da4b55)
(pk 8 19 0x2c99b7ddca657428249377831dcf4afef37c56fa46843e383a8e0496dfe1542b5517a8ee9397225448bfac70288fdef50be29264729e525cc18ff3f6e78a0fb1dd1926f14b9e285af12e858b253442b0231a3d477cd0a9543e832537ae091ebb89b147793b320dba576fa8be94c9a3bdccefb3258ccb6f37e15897e282d35f903f4a7f2948b5b4354b83517d8a25e39bb048e1ff069c837d313e958268b666fa0f79be26bfc2e4715855445e41797c6a22b3d115dc7a2d9bd1ddf291fe8a25e5683779aca615931a1c9a2ac98b297b9005de557eb82c777d00425f335ef9e68915a9bf0645f520df4c4d5ef12d9a78b68546f1bee693bf5f))))))))
(br 105
(pk 8 27 0x6ccf85ef12cc677e2ff97e81125f8fa2994c4d665f71cf96dba5f9984a8a2826a2a70092e7edbf85f065f84d98bf6ee56935bdceca6e1ba0c873cb79eef135a523f2720c3a0ec6cd496b3a241cc907374541499adce6f7b8c43e5b779682aa20b5293510dd426b739bdaa17835158e6a817b896312a7dfc4a70e85b0453ca25f7bfbb9004ae3fb4b7783a27f4365c94a363d7bf19b75277b8c4b30512c8c67c4a288367cca63a63c9f996e6835c66c897e2a2d316fe83a6f6fe053d1b2b34549ca50692c467d122d3507b0ab6f1471a693358947667caf0600897df5)
(br 112
(pk 6 19 0xf12854617cd63460b57c2aab7d1df5ba7778a0caa3d76a9cbe85e5ce25b028718a3322c089772df4850ae05447a40f89a35398a66c6605312fc7aef2e5525)
(br 222
(br 86
(pk 7 19 0x1ea93a0c79bf5fd9ed24e50bb8ec9b724bb4522afed7f2c0afed8e669f68ec2ae84fa24a14bc77f12856c9877f1dda1c832d19a964188dea3b5ffca65b49d66f1369ea51df59a5863fd8622b1304a5ca7316dff3f)
(br 202
(pk 6 12 0xf18b5e829481792c94582f29cc17c16577d4833f9a957b5ea4c493f6fa6d414a4db33d572f25e59)
(br 82
(pk 7 22 0x1be2b0a9dc625b7a88d20c65dbab39dffd2e0290eb37d095059cdf48e94ae66612e3d6defe0e67ae1d92e7edcf16d14916f68398bff8e6fabf6871b1ebf2f28d3ae417c7cceaf0bc46b37d65f981754b9788d061f4b8852953a4c9af37649f)
(pk 9 34 0x19be842a71b739f6b54db028cd04253b12b4c6deeef378566e2b412d655f3c83082517dfe3ffca294c25fad14d494e19a5fa1c210145dcbae59cd163971d8549537ebe6f6e96d17d7c6b31b7be5cf2ae40c29fb2c3eb4527f88c1d41b4cd4a70290f52a235af08649736572ff3459eb8ff25c48ee25495c92f45c982fbfc439ed79b97930bbbbc6d172929cdb0bb39a2c4a3eacde2834b98d7f97d4e175c9eb87aeec8db0bae4ec887314d396ca4d18a7c57a610b6dd0911bb8552e5f1ddfebff8cc776dbf6579cb834a483156d1fb37cfdbbc623f6db39734393ee585e67cbed1484bcbc5f3ca2d34b6154b8dfa8e590e251a295f16fe3118cbb97aa29665f36cfffa08cccb49f0bed14874795f4a516936a8d9cb8ede6333fc0c24c2fab927cac4b83a4fb9f471308774c2fa3b57add59cd2e21c5af5418ac3d7764e9cd7c1d3a732559066dfc2e687798d0e9f2bdd93ce9d32d148d14e731fb8b3cd7d94a957ae59796263f62adc1e83109344a7646abfd2705e4aa2f5bffa2ca1c39804776d8252ac56e8710e4fa2c3999f3b30f6c7f8308fddc866aff9e40f7d2ffef3134cc4a65a5c5c80f5ffda291feaff807e79f0cdfb0ce0c332adf44a061c68d1497fc2e6f1f3397459964fbe6bd5a2915b966d5fa0e7e1a2931154b))))
(pk 8 24 0x4b6d791c6a924e6dfd60f59b9de8c7ac77a890da26f17bbc9fb294cd4fcfa2f22aea997c5a2314d7278fbb9c6dde78ef8552d012bcf4df2e79617899be2d19fc614df6b0c41a126d6e85e8b1bf559917ec19f7fb20cdaf20117d02963cf289907ea43c464b01eaf00b1fe831816ffa4548a8c28e22a3506188046d2f04f7c134731d4388dc69cba71148c2add2eb1c8ff417bfb23be99ac711a59e58e5498917e87d94a55e13941366092a9e88d53f882e235f7704c2f6d30a394c13f50b79790247c6a7e23a9c8d770084787a58398c47afa530bd2963446a5aa89857c23235747703a8e7edaa40dffc5a5d2fe92b))))))
(br 82
(pk 0 0 0x0)
(br 64
(pk 0 0 0x0)
(br 200
(pk 0 0 0x0)
(br 112
(pk 6 13 0x4b33030be95d0c9e663d75c8c47a9f867f058f4d0e02da20d3e043f70314b64720dbe8a68cb66d5f)
(br 96
(br 74
(pk 9 31 0x239dcfec9f86a8b54da47a73f6fa1b94825f5caf4a45acaf34fa334fcb66d335e2be0907ff3f7e2525378a0b033f9fa74543df57faff802446fe93b1cb279a5f7700d3d44dab332ca5fd94cd563b2a7e36bf517f65359ad92909878c6bb8988e4478d6ea23f42d29e4cbe3e3b8c92623a7958bc4f59a28b64f6f94c44482f1b8566223fd4a41aa3de49b1d3f068ee25446c446294baffc315d8e583c4a6090eee8784389843263bd79271249a1fe20978c323ebc3113d27e49ad8efe2af72c6d0d7e02f93f157a522d27a1ec16b33c65336865f7af52ccdfda88c42f068158eb33693d14a647009b6ca4b60b27e2f5d148b63633278c5461e0943d7c4bcb6c727bfb43c660d5129accdbbf843f5e88e443d6551949945b6fc9966be5f8bde2169118a29b4a66f9dd1dcf9bf84a892e6d2c92daa862278d0ffa092d973ee313bbfb59a29b5f486a63bca4774f21911f066be32a5)
(br 34
(pk 8 29 0x63f95778c8e0d13f1f4f11bb87ff13598ee9627dc5443216c79f512d34dbc8e98e1f78d4533be27e3cfbc9d8f19be172d8793f03ed0fbe17514a56438d7349d4878d9b5e638a794bc63c75e9fb7d52560f1c6eebc616ea87d7143cdf148783fabf415de39fbe8acca1f10e3b53beca496af1685a32dfebd2524fcb34106b1ccc5619169ef5ee5944da83c94fd771dda8168cbbf887cdedfb8c1919b5ecac6b7cdf57517d862cddcaf330f8665adfd717dbf2bccb0b506887dee6aef2793487f18cb931f6befdbe5799adf4f877dfd8d21e5b141705fcb93f547ed4e330b03393dfa1a291)
(pk 9 23 0x4b9f97e5a4fabcdd77797156634adf4b9ca5bf8488cbf095997ea5638aca2cd264b5727d1f26973274e1bcbec899fbebc4558bfe7ec2f4ebd43efcbfb931a9fb6f545fad84910483411a7bf7d6390e113759a322893d293c63d0cd3beaa9f4faeec7499fb0927ce7d3f49c8e2d0c889981f779fe34768798d228a012e3f4db578ad7ae651be9b72173b8e7e4c56af517d860bc0fb2fa4f06beda1a499b7f0fbbca405f55cfbea3894abf7f7d6f934442686438771f1211c9a93120921d32176a97ae1f9482ee7cdf12b97a65cb36a533f2c9e5e221af1e5c7c268a6d2ca793fb911c8894b9fa34e57a4ebf2db4c73e8e59269d9507ae2777d094f84fb4d277993c766d0295c66557d1baf17fcfdb5464f5c2ac66afc62208c6fddccc6d8b4efba8a1565f99fd31a9841a354cd79337ec19b2b6ca72ac5ff10e245b16efc4628bb998340a5fd9888ee623b9b037c4a7123645c5b79668251e7e7d012fdbefaa30f37466326d5f)))
(pk 8 22 0xc16687f24fd2c2f0ab8a4702ae260b6d27faafa5f0f5c54b66d930affe305f94dc96fa053cb68c4bf154fd162deaacc83499305be40a3117a32d3ccc935ccd0edfdf5719e5718f5e0c4db36ac3c5291478e0c9e19b69685e3d0285a96452ac93aa009b683d6632cf5df5547d5f6fa0afd955277452780f2aa1f0217efcf28a817736a6e79fd3ce98846b73086482e5f3cc3151e8d4428e6baf)))))))))))
(br 102
(br 135
(br 119
(pk 8 33 0x1bc6f1bda3a1251e84c078ec1a7f8903b6c4bfecac8d07d4a0becc6a159b4707f0594fa6d297407330939691ade13e4696f7b8ec978e231a8294c6f22098b1e4256d84c7a253a01298ec46468149a3360b4616393ea26f171aaf81a473171316c393c1a0fd9a6444d6c1623955a9de63b1125e3bbc4236f2a26f1517185d65a621cd66f364361f010daa6142626109844c9fdc1ff32a6889e8b1b2b348df781f8c244f236cdbbc26f70dfa5484899126c44e16a4fc247de64d1a8b9322f9b6f0ede8c1f226f692597de77314c0117b842e1b6f24ebaf24bc788fe70087dc20d074bae59fed222b21d87c52cc8842e8bfa598b445de1bc393d166f150b2d31737d1bf)
(br 112
(br 139
(pk 8 26 0x16161719d4cde23076ce69a9cc8a7f6cc163b20fe7d2b522944a416078be5509cd7ae870fc0616b3a691413dce4e7f617a84de831d966befa2d431120f05bcfe4a509d5496f2e50e72e79a397d535494f3a714a13e1c11894163f6b7fc039294eaa9a79a79f3cabfe72dcd134ffe2aaf89809aae99be3e2a81e2fbb801179dde686172f92855df65514c9b217952f3fc2d4f2e3ab280c3a92bccbe2a6532ef24f7cf805c2ce6954137b7d452e0080f709452e5f02897b994e2627a4e2a6f7909acb675d10a6581d44264a812eb966759)
(br 111
(pk 7 19 0x2efd7a36fa8a1636dd09599ce44a9038a8b4e7216084a6ede00c30b42e34aefd437db266091cf4a97d43219e898aad526f833fb3ba1919f48d3cd2f88dd669dd12e2d11f3906326f898a94bb2ceb2ed39a61c5)
(br 97
(pk 7 21 0x2d251181da56e97f558acd183a810aa54ce8e5f6940ec687c0792c3994d3f169f5be6a12462b3464082e937609a87ea4e5309109bcd1aa8a6052a8bd00f20b1baa05428b49c2566e12385488d442b8cec9644a1792e7cda933b843f0629c5)
(br 90
(pk 8 25 0x694f71a8f60d5495b308838cb4f3e37c51555ff3ddc2322a8cb8923427770ea191147116f2cddc8d07476a70f8493cf95ff2f92d52831502f4071cd54750a8d0fa54d29c17aa97319378dfcb2349b9681f5580a23f3a8915bc158249c8933952e009ed1cb8cae9ba2a9112f068597465a39738b22c647eb97f1a7b542150cca8cb636146d41a7973065ed4aa0c27962ed389e2657570a2d45e5d02134a89b0aef4ca9c4e5983e9819dda9c2703927325d876aa9906419a3379dc0aaa168a907ce5d14e68e598c8ee838a53671547b59604be3787c65ee130669c55d5623954eca9d34695541c2a892791cf407012ee7339dee130c9b4ee4705f144753073a703b7fc225a563a73e5e0e67b41550e5f008cbcc0e4d59)
(pk 8 19 0x13719d95dd4e4b1d8470b0b51c37032ee0a32e96f1bc7cd205e37365544c3bfe1f409bfe87f0fce97a2c385f48ad0a6961f4a695b5cb1022742c2e399a42e24a2c3acd7304919ed2e69a5079d92e2a3e8b9cd34e1d7c1f30fcecb1bf04836a6d2988c5632c55973076345639aa9871085c1fe5945a8493c97d5154398ba9711854ffe5ccdd077d09cfa9ec380ec16398398a9734d04e24151541ccb79725c2ec394d30eab0efcb25ce71f510b8ed2a8504b83814bd2a8e6461df198b)))))
(br 123
(pk 5 18 0x1f55efcfb1617351eacc6cd653e3bd4d2de24572b461275cb2cf587c3253)
(br 105
(pk 7 22 0xf429402ca811fa90bcd6f731fbc6c29e51b25bbcdf7e14b7ed4532332e0fb577853dfe6e15830c1edd799b28297a2ff9ac1d1b658c2234dd2e3651b53b55047e309dedef2e1193c9d68b19651bf1caca941c3153e4de3d3c9b77afcd6f7fa12e083fbf1c3306820fdade00b586572089699ce6a83092b1ac58326c6ee1fd47)
(br 182
(pk 9 29 0x3d60c43ddafdcf3f1aaab0ea709f97c0594037eb9dde6e91dde78732c6ec2d042fce2e885a613230b448370b3d209bbe74ba9c3ff25fb9c3eef650bc2e6f356e9dde327c5cc1b9d0dfe005730752f7490483c248741e4b9fe3ff9dc752612b9e692f426be1f943fd12f629754e7f9b4f358e1f93eca36eb507c1b3e937bfb346468ab10bfaff2e80f20d5dd6bf2980e467713e3f01e7e01cde9f97425d1a5e9160792f907fba454b9ae64eb3fc37f7dc15cb5142e53507a18f42641fd214487e23f24c94cdf4ef73528727faf48317a1a51bf8081d9f8e70634e61fbb9733b8181dfbe4577d7f9e53e0903c7525ca1c4e25da43f3b2d56833fcd45a2a638f4df6a6f3dfe8ff1f85d4490deee737b4df41d50e2e6ee85362e9fe2a6feec94e832ba30be9d936cdde3a144e0ab7f549bcba0af977a08d9fe5a09eb264d69747)
(br 203
(pk 9 30 0x2ac349683653cd4107c491639baf48b570985883c66a269170a839b2ec70cf7e5a0f59c8479d1b751065a551395c5f85c732950c5e933be04968a546b7452e39971f19c13bb87c461741f398f94f54cb2a8b9d7e175f20c3e7f8468695feafcd24bc379a41a198e249f0b8846faf44b88c2a03b4d443e830a975f35fdc2ccb80ea341e11cfdd7a1395c1f1e83f7e5a11ace1f17a1ed13ceca79a0c3e4bf0fbd4a1c2d3fdb6df0285e65d027735bbcaec71f91671997dcd4c733ae306b4de409c704e9deb06847e4126ddc671ea761824ac021a83c18eb1d95d2a9d6a5a69f7827e9d661e0c05038057309d8750a9c424eb577069d7ffb2107bbdb2742fcef31b69500bcccfaa41fa9aae18cff4e738c1bf78ced26c79be57c8683350befa397e4a84c03f4a5418ed950cd1bc90c170de161a351c64a57638469617a99140d834bd32e4b29412f0641ece61078ab8ad36f8a5056d8ae6df5e82bd638cf35d1b68e41f919)
(pk 8 31 0x5747057e9e42a2496b36e8260cd66d79771febe4bc371db7cf22e73c183b8b151fe42013c839f630825ad44836ecff0ab5590ce6f5f8a7397daaddb740e8a6f11968be8312f3515598f8f35e4ba8b36916f23d1e62c3ef779a3644e0336974a1d645385eee8b8238c64515fef60b348ef69475105fc9bca2718157cff2a9b45a83458603242eea26a050e69fb48bfe45f7d470541cde85169b07307ac18de2f2b81c46df3cd430ca3b766e1f084a52f6d3f7f692c0add6ec0286835cda503bb9540d3b84f92193b06550ff79b57c9bc5eb14e3b4712b7c7a8ee2e011ac2e41e2d1ea38db75bb6fa8af87c217b945643eddb7e0c6fef36a2e38277943639dc9625451e95b2809bfd0d4446feda467e7f37e53)))))))
(br 165
(br 124
(pk 8 28 0x8f0e61703a096cc6336cc37deca6f479decd161394a36868b4bb1199727a0cce6f0bce5cae3ab2df85f8b41b6c8f2c95d3ad27fbbd945a078623e0cc7526eb2bbd064ffa130ad9dc0abf23d7d3adfc27378b4bb419b672e5288fac572fd8c198f7d23f29dfc8eb190b8b4bb2b9075212fe6fcda2ed3df5a5de63af2fcdd0b60c463aa2f4ccbacc5bdd86537479e57e6c8c279b1f781d6f2fe185fbf758bc7b42f72e79fa5f8bfb332e814373ad865f7291)
(br 166
(pk 8 31 0x17614c66f2a4f50d15ce2fae97fde6725e38c07532cf297eb659128aa3f08b535dccca8263356f93fbf287299a6be5fbead9670e5f97604af178026b4c91a17411181dfa8af28118d5eba17a196ddc35966e6fa5b4ea3a17096095c7a5cc050c250bf939a79953ea9c58d52a418456df58e5cfc839e70e034eeb34a97ff47aef637ac08fac6a62de532d784618bea1df69e5529d25e59413ed2e6e685c0a6b40b7c9baf9aee87da7a416af18f0e22866c8df94a1cd5de11534090d6dea20b57b2bd4718150dddba560c6578741b74b6775fa793f159de81852f8ef94b98fc735acb21cc4a6a39b0420b69495e4e684b5285414ac5c797337bbcd6e70b5a92b7e357700d3f12b0e1f96517040115e5d5)
(br 173
(pk 8 32 0x2df9355c35925eb8cbb0bdba8a3335258e3029b594375653385c0a6d2ba192fcadbba653f338aaaefec0a6d432ccea2dae7d77e3686eb951a69a5e5f96da846bb918ef146aca325f9dde571964d94c8e30097d3f3665794b8776b378f32fa97e36734b70621a16670bbd48d068adbbe59432b8c2f4dcd6a420bbf694839f81caea90292f4dc6dbfbe683446dd7a94a8741e47f78838f5334c2e8349d142f4dd3a4b1591a6a19779681d70bbc2f4322069eebffee6570bc7c125ea0f258adfda2d4dc320e714a5029760d77a0c44f45b698b62d85dddaaa5de699b16855a98d784825620ada6ff1883bf2db39be31763dc20a1abba5cf322f23d63)
(pk 9 34 0x376230ffc9ba073fc71977d0ee135856078473f08c5e7d226d06cf19dccd2c865b2d33685eaf27cd64be0c77f517c7d3d22af35ab807a95317d95156cdf152df0617b84da232d088ff2f95679ee9520e01f95be4bd046ca96cbac22dd75b7cbeae791f953f192e6fbf05a1f8b83f129bc77be95165e6012edf85c95f9694a52f92f0fcfb7fd0e115b21456ee25e82d641c51a6952cf9ba1c43a15aa2b45e16306d653736497b2894660e95cda2375a751405cb7c62b234bf5e22df14e2d52bf0d97d6c5a035dd52d549d8e029ffe45272eb54d60094b169b8f39be3c182f142ebba580a326fa4ea9232fcb46d5fc13ffd4c46122b6071ad9129aa7e31dc0a398eec74683988a8d416832b63114dabe4b6f88d94ff2b8ad5223bad40d141ec706232bb74b6774f07bd6f217c9599bf431bfadd0e2bf919a3306432fbc8ba897eb2612f6e7e75a342a5ac1bcee9063d413cd6527959a52340f20c830e95d0d4ef46e123456fa9399735b29bd04cbe47a5b2212ee136594de02dd0187e6bd3dab912b7eb99643f3da05073dd5cb51a8c81dd6bb1eb3))))
(br 160
(br 159
(br 84
(pk 8 30 0xd2a91753d3e3593b9cfbcb84c375cdd6e7097dcce310c2973df1645d1eda04be09bdadff04caa8222178e35ffc43859914dcdd39932931148aa2ee8a52f4771c62207b1a5ffd742eabe81250f8ee6b3fae5ccaaf2e41895d21734386ea93651ed9ed4c221854097daf42156749542443a5ea04d7aeb7f643b91df4b6d24aeb1510b73a1126439aa6efd74097e7442b43a551e9b84a22948a4fb4bafd7096e612f972e3e9ccb26bd275f18aa85d0e25494f30af2e9d7645d1d99d42c7b6cb20887546a359d4126b39a4d736ff965429f)
(br 72
(pk 7 17 0xf8e6e2dfd18f7c3e1284b873da8ea4c3f4d3513a25a4b45777008439f7b72ad2b8d1d6f8b6c62a444ed26d9742275035dc025ff1f6a4c665a348ea6c8a45b5316d2612b19e754a73f0456c1d6984802ee4d692e9b57c42e98f30e0b4bfe4ad27b5aa4d55)
(pk 9 26 0x596ff9a1d3f6a8d43569b5cdc637918d6e14faa64dc7c6a446b9339d27f19284aaa12fe731aa985b98fb0a171596ca64280889e5d1553262f99a8573950a731cc550732b6318feba290ae7e6aa394c4466152fafb3fae3b8ad038d2b2df2f175c39aaf7f173c3bb261c39e9057049a6afc6246b1524c0f3ada87c6b41268456c3ff465b438a936514aab31b2c62b79c39a87ee313442fa6a1f4a9cff9730e5b35533c8b4ac969f824558d5215b504e8e12af8ab0fca64d1986b6581e35ea82a5d45c06eabcbd775d442b2d730931a650b39f3591c3af2e17199349f3da5b1584f0e3da2cdcf540744e2a61d7daf4bec8c64a91eba874bb198ad0273402354f856a63584a97a3db3fb29f65fae2d2594d3754b0e1f9d9658d7f4bfbe24d525d8851506545d4267b4aacec8bf870fd370853e0736b21d0b3a32c02fd72cc242a5d3ba4c43805ce25e1cc174232f7cb285b990b14d32a0e6f69aad34bf1e6a98c5632090aa0d0adf59a752623450bfa45d1524dd960b36c25c6a749f165ed4708ea45f1b42cb685548be25dc5b3addc645b0fa28cbdf095496845f554fa853ba6906a6508cbf2e134aa149b1e75)))
(br 167
(pk 9 28 0x9a0a6e676e8ad0dd615f35080f32c3f5b0f8c6d4635321609aaef8fb66479b1dba8431d17e0c4dd57d4213cd54c665a084457e826639518db983a4f8874ca681d055f94bd2200b18baf2f00f3bb0e1f7cd346836fa65f4babf0bb73c16128109c785b5f470b6f51cc45a54740feffb2ca96750a64d495551d91f8cb0fcc63d50b4d04d4aa4d91492a5d4f2e95269d4631549f1f8997c4e23d6c13b3bd4a66a634f196472e8be0eafc3e21343f39aa3db1d45d49f0fd2295909b0b73be33ed1c65fb50299102e6ca9f18dd42b751d92a2ad317f962aae3598ff80a9afa9b86ec392a2b730efcb932958e93c9969fa885a3c9e1554a651d4d671aa047e4a8fe925442f32e6cb2791c5d4fb46ac603c10c6fafb56433899a91d3259408fc1369c3882b9b9ccef2e0ed2be34c8e30fc9995759bf6e1d34551d6ab7326a547a3a84c2ebb983c79cd27cc3935731d44f0a2f854446a96074bf7311e3a5d1fb23e0a9754a896810a87301e2b30f1fe67ebdffc0d3b047964b42a54ba3b00b185f6e8aa2a0c1a2fa395456012e67a1d5f69e6e6975ed047969f19)
(br 105
(pk 5 17 0x3225b26b4ca0c1a3670e853d04e987d7ea963bd476fa9d)
(br 173
(pk 8 22 0x69a176661f75dcbf0d2e848acc60518da9e5874997c97ad863427c381ddd1c5b2fea4d7e32151a30f1ed2be73e950abb9a697987fff433504bc8145ab36318c307a296de5aac8d473ca94bf7985821f1b2bf2ff74636a152f8ee8e1f2d92f062e3bf10bcaa45b35822b0f91a4b5318c562154bcb4d0c3e46b74a62e11add37f3bada4c1a7c6d50b04966d05d8c8f319588cb8e0c5b0358c485b83e4090bf0e55430b98c0b14f4820df52cc1d0fa28b61f6ec1aa4d53557cc6074c3c09b6556980fe58c7261c6e69748f4bbb8d4544b2d7919)
(br 177
(pk 8 39 0x57dd08da977740591a9fb4a2b4de5c7fd870abba740eb8cd91dc05660d639660d47066188d599680390bbc984b4f123bfa93213f23b1dd342fbd42a9527b0e428cbb84c769f6608428f1f3745c99418ee17a8311841e8d20c424f0972e7eb34727c832d409e41c4ab2d02d2e581e3cd2d62384b4d04d4ee4f2a88e162ca3c971913577be6fa4cb2d249b50c926196d9590c56f2d26f8f9a835529341a993f2b8bdb5343035ba261784e3ccc84f1e03a3e83c858a91e9e4ea54cbae64b1d892e33145306dd23c84d352fff0bdf3e825a41af926d6fc572fc05732677c54dfa9a54df1323cacd62ed421f0baa4059dc5601414a97f069e2109aee8e1a5dd068e1769aa401f2bf359b57c5f41478afd)
(pk 8 28 0x279262eae592e5b278ac2e7358c719cb13ee71e9d25ed56b20c56232d8e37c6fa9d39ac3802fa9e5929b549f1317372c97b5b559af566eb0e6596a88d0ca6f2631902ef2e6b2ec9a9e63431dbd5f40e5f234253a2a092ba87eee630cb2691a3a364e7bed6858b9efbb8c60e31829bea640ad8f8c6e6865b19df549f064a5152e3869d0bbe36a471be5bdf4ab74d49f3ed6a8cb4c979b5ad8e230a91ca632fc86e07ea54304d341590ba6e2137d36650abf))))))
(br 82
(pk 5 14 0x63ef81c0a55109abd60cee5b6e89e3d4ffac6327b1c7cd3f47bb2c4ad2078f)
(br 166
(pk 6 24 0x7d05fdcde6adf7a93cdf66b28d5056c630ea57dcd4979b2233dd1ca569526f5279bdbeca5f7d12d318cd541a4c02db7719adfb36e8c65b8f11c54ca6af71f)
(br 95
(pk 7 26 0x6fa4d06072d9a6553602d6d37638e7ca3ee12fe74d3ef2c864ae1b69c184e65698da09b4267a5f8649f32d0b31a75ded37f69658e57418531d97dcde44bf4b85b22150bcce217788d061737b7c7af70c873335ba4f7fbd4ee72f63873334ce8af24f0b884eedf7ba394c04cd8f504b617b4dc2443d4d3b9bdee37)
(br 116
(pk 7 21 0xdfd65b11fdc8a3e0d54a0cdb3fdea075ba1b1580b2587d275cc3057295dee6f2273888542e670fbde4c5b41a74ae7fb4c3fde3dfac5bbe0275571eee1ac1bbcff2b854daf75f013aab7fcb2950f91a771c62137a088b580866b5eed265d926774b0195a14be157963)
(br 124
(pk 6 20 0x13a765b1ad795dba12eb61efd1efa861f0dbea743fe457df8e335a0a5cc72de503eca9605f984e3183f3beef5)
(br 85
(pk 5 12 0xef1fe72ad9e44b1c363e6f35107e6fc5bf736917a8eb134f)
(br 75
(pk 7 22 0x26ebfd365410df39a67a13910b99cde63efbbc5b7732fff95dd61104eee12637d37b1d0de5be36ef25d1ca6133e64722d3652da08842ebf37a29ddd63711cc6129e3bc9daf2236d34145093b9b63bf599d95be4f142565729adb5082cc7a13355e932b2577c372fa3095da6ebf7)
(pk 9 32 0x2a9942a9ea74465287ca61aa997d95271687cb77e32afd3f5bf2792b0d4de381f4180f55867939cf57e2fe3da92857dfc1a5fcdee3adeef2af55074cbafdeac72ec49a699651e84e6f7bab836ca86c7f23d7bbfc8b7d142e6ac74e9fe708fb7f2a53a859549888ecbe7b80b4dbb34ebdac1ff798e1fdf07fb6d8e56b99e332e5f0963b452b3d42805bb57bbd1e8d20fffc6a5b0bb4cf19970092bbeb98847a5f77a3e08dbc9bcef41792588c07df850eab539a9369b7673e1aea9e88b59bc7fcf19972b2615cc6a028f42a08d97ddebfe76311a5702ac1ef9f0098e0154bd594ae3eee639e6f2a96537bbdffe1b8244a687f4f50d8d56d1ef23e33752821b1f0d92f28837e4a0fce8cbe483095b319e9addef709c8899426f450936a4d4e66965eadfd41e9f9760136d8e7f98d3c6ffaa8f49abcbb112bb765641f595586e6beee593cce21089e9ef8e4533fd0493d6cde41f79070c1e98dee172343737ea97ca5778d78eff3adddbe3fcd9ce977947)))))))))))
(br 198
(pk 0 0 0x0)
(br 98
(br 63
(br 166
(br 109
(pk 9 26 0x198eaf2d565d3c8274720c35ba8adb00c09d1db68af223bc91c5236c528af2c418ba834752db6c93e57eff1b543b7f6dafcb2b34543c753ba1975aac0a6d47943fcd0a73d5231fe2b1d4871aac4e6b51099768b0ab96dd0344566948af1c3a4581db98552e49c23cc958ea46acdaac2a3117728344618f7afd0cbb0bc1c94a2c3aa392e45896ec577f9e68a3c7d75d2ec27475312ed1c147fee9e628d68b7f693a191bd7194c4439ad441d457924d98ffe59e380f02bf1b6b203ace2c7fe1c29653aad8a48b639122c0f0f2f5d43a3c4e61668e50f0f1ea28154413b19dd185fd81c87b7e51e5d011161ee3e1daad2a86f261c4e1b7f648b6bd30f7e1de643733a3abfd530e1bd51ae54bf772e808938fee218061b8703afcc4d51f3c8b37e8bd31acc73b61cce1f7bb4d27b9803de6aae6e58871d4d79449db6c7117785ea218c315c683124e1be4da50e811101bdd663a804fb5251fa5)
(pk 8 28 0x2b5b0766e04ec68bd3226d431b5e31e1b7c77cb331bed18d1f14637f88a755d1b46a8a7536cff548358ebf434ebb8ee227f91857944331d297e0e6f9be62bf37d0ddcfb48bdfcb9ae97e44311de52d895499771be265948ca6f072b32a0ea98e6f655f9f69fe5bb31d1b96f139716933a038acee03eab2e6273439ffd0e511df1b8a7c878877c8ea18a5815025b0a890631391695663a8acfb4ff06795271b5ff91f0b6929f974666ff2236f9a73549521b8885edd59a892e0c0a6b408eaef430afaf89bccd2698c9646a4cce45e35732d953063116fdc82125b3edb363a28a1e3c4407419e2073a37caad520fe407598d3980ed96295cd146fa9499a827f17bef8749b93b068b3a37c65eb919b68f2c8a8d9d50c5be97187b37f9520d116386e5b1bf547))
(br 174
(pk 9 26 0x7d0ce3bf58264b75a29d45913a18caccfb7e35b79fe799dcce05094337affc70e7d9487ca91de6494f3afce5c7856d643456a47fb9efe394862d25a0d1e7715bc906526f0f96625debf5b3e84dce37989272b0addcc53e5dde070f9ab186c8cd47464d2b1833278779338c4e7f31d9f6fcd43f1630e053647fb8ed26e70f9ac92483163849b3f4de67799e604f0ffa6f0e07431e7f4f47fbb9f796458ac62323fda92e8e657b964658f948eece35f32d98cde4a7bcf3bf1ac9e106486626306e1a4cfd0659cf3f12652abff25f864ff79be819bcfa7a5f9ac11d72a0cb65058efabf1b31e311ebb952771defe9c3bcce50636b329baa441eb37895c45f48f312ecdeca3d6b15cb622fab379188f4df25e7e51d4a814770cc78950b358d68fdd008ac6235ef1e973ca924c818d99497647856eec635231ad48d48f3d132a4d04132bfd599ce6c1ba8c1862ca4211c30ee27126f3ea386caeb6eff5)
(br 86
(pk 9 35 0x75c78afc99af7346c76e9dcba41ab82f4b450eb7f20dfe634cc4b053c890afe6cc79eb8604e570efa90657230680cf22b3fc7a4b41ad9e4b66360cbac627eb33342f0ea1b7f069750f6e9b446032d8ac96a731e60cb62b31dfe03069b4887f9edf28f431592f4568fc3b9a418388c597e48f8b18c8d14ff1562287a5c6ab49f2133592dee6d3465d7da3a9e63cd97a5193a2916dfe12bf36a19ac5d4ee94a3c6bd2dd596a14a93dbce7a5087139051f5d5cb043f9bac56262e84ec641a3c66799fb84020525b74f366fec1ac711a2bd44b6336846245743029b53706abd26dd4531bb906eb5b3ac837f84e8a3275958cb50ca4e2694d2d172d8d0ca522b2516cee753d5be9a0cfbd38c69b492f709c56dd84afc13c1f5c7907e4418754e60d2e96d0f3c96dfe799d16c88ea19f11fe3b945bc46a0f234ae1f1dd6c0d159df7c36dda68b77e3bfc649f4a54fa857956641c3cddc3f26b02bdc7507)
(br 182
(pk 7 25 0x78b7c350566123d35bbd14d5f1906b62261c55fe6feab30e2737e2c7d2ea66047cdff944583fa8ff1a1f1a1755b45943cfc6f8cdeabf43074028bf2fda3c23ba30c5cfe43a914c8daf238d326b163fdbeb24a3d47c8e65bf11f7cb63d3e36332f891ed697)
(br 72
(pk 6 22 0x1e58c2745bacdabf08bfca777143aae3dcb019c2971b6d67987cfc63fa70b9a4bd070c9e65750e32f149d702f7)
(pk 9 36 0x5cc4b9d51dbb2d87522fecf16d3858de401167e43a70c7866974a89cdfe9c15fcbbb84199ffdf3e123ab2ae91dfe79f515fe4ae0511a2c26f54315b96879b5e42a2d41b7cb212679fc3988257fe2638b48dea8603c3c1f3a906b6798a79dd9e5c215948069238a3ae581446d56c38c67431789f4571482b1611a9cac776d2898c5702db01d2e4b2dd44b897dfc079d37e1e7fbd5b641796f8d863f4073d25c02b37ab861661c540dc528e28adbc9107aa725d0ff24b008ea68c2a797ff582aa1c069d43a36cfa634b883478657fdbf84b8e361651f961b5b2592a5b31b7714830fb2bfc41b1df9fb075596512efc62fecda9383a574a98c899a1fe62b34a47f83a183a3d0c4023d651564a6d857fc1d9442a71573a3ff8b3cb01e2c2d23e4f28a6d2bb841d59a1815bac75fa0854157f96c4597c447034eaef65009b5e4ac5296cee0725c2a0125f5e344b9fb0ee3d6d418cd8a36f17907afd857addf45e5c7ef284bc2a78ff307c0dfa5b758f48e8606c592dfd9b4eb8a40a5c069d544ebdf20d2c059b4971e98c818b6ea3ffc5e5bb3559597353a8719))))))
(br 243
(br 166
(br 117
(pk 8 25 0x35424e628b0699bcba0413a84ac4590e02dfc8b252c83929417f8592b45f2c971058e2345171ea2cb66f6b037f7d488ff25fc4458a8e2f118add55d59cdcb476746af2c1a2b5cd169486243e1ca14a4c6834cf1672c6e827a9125c7d311eb588be59f5e74310b9de64560a92fe2189be8274642cc435ee7f937f1c383b731d9acd5324b85c2a9d2874086ec72ba9b662175950dbeb8ac6a43843c103a950af889cdf22fe9bf06f57da72d87129351d01ee66fa5c99f13fd2922c626b7ba0d75dfc0959c58c532fec970dc2e814a444d65cfd67e75)
(pk 8 28 0x836aef3596c31c8b1d14324f1e36ca176f88c36f16f88d1714a2ca8f3a9be2428b191d302483a2df1b61c8bcb8f11206181c1a7da6211b0fa50b71eba0c72a75de3e16c8df83a924dbe2d2c78ffe6dabc1ac70396d7e86ee1a7065d6359b2bfdea0897b6075de344668c2732ae39b611ef0f65231bfc24364a5de2834072b1ff0f599168a261bf524a2c7f9b61e82d5453125ee948b28adae81a230c436d2ac7863a28bbffa24ef9534595e5dcbd9cc9a177b9455ee70bb28ac9471127be3173935424bd96e65cf0e5cc4cc3ac9331d07c1707e5987087144024bdf5d420e9369cd6eaaea65f76731b2c6f2d1d629d28bf1ed1417387c25952e13eca6e7fcf69be55047a3678fba4c37275403e951d7bb3995325cb25de231743b14cef9))
(br 174
(br 111
(pk 7 26 0x39cefce620131a4de79462a22509e521bae34dce712fa208c79c711f1e90d06636526c3baff9c77991e8855c4b2ec24ae4a7ea0c32ff2185c6366739ced92b0c41f211e93ec9dc59062bd1f11873b9b0ba392aa2de109423e3d07f28d9bcff1307ff28f471e107c42f3016c3be35996c61ee6d39a88f4370bc92a4198b05c8316b6f165f7)
(pk 9 26 0x4194aaaf77c6173ac4c2725b84ea5b6daf5fac5b66976becb559152c5b59c78f31eb9715de6f831cb4798e95965fb4f6a2ccd49b55a0c75098b77f0f618c84a771e22fcb70e34b3758c5e37e1dfad5217359bd0cb63141920ca5ca21934a6273a5d8cdd3ef6c94eab4936d8e0bf8a05dcc6eecbf0ce94de09d8c9743c2b8612da3bbddce1318a65fda6d00a520dca109963b4a9acda932c96ccd70a1b2bbfd40ba892dd6caeebf7a9acde12630660c8c59289e263412bbbbbfcc755754bd4fd2402384f5ac250f5fa52ff1768f5f96c3d1ade61750804b2b38a955fb1a5b131ddba0d7fb1d24bf3fd8e8b15b188b194a566eff543fa18caec74909fd07456f11699a864b759b41c22fdde26a09cc51e2317419ef8730e7a3611a1fd63b8c50686fa6b190da0dfe798ecd7c273a5c196f0dfa8ffef47))
(br 86
(br 164
(pk 7 30 0xf306574338a08f46cc3cc99cdee7144dad906ee41fed276bc2e93216173ed1b0f8179fc194973187b9f91eb399cbb965d43151289b953c909477cf21db9d33458e377e1c462c632ca32b1e4135ea64e8c2eb2937c1e843a3a21f00b7d26af12f2b0c664a16cb849994929871bc3e628f4d12ff725505ce8f6b)
(pk 9 38 0x948889233138ab00b55ae64bd156ff377cb3afcc294ab09c8d1e804db4a5c3a5f2492ce2dcb694b9b4bbe2e6cbe119bec79877346fe02e17d19b4a8f95385874bd2ebd4c3fd3e9dd324ae0f5ffd3a793374522b25e79d2bda3fd87255d6facb4d1d4fa332588bccf6b96eb253a50d22a642d7a9bc2e4b1087cb63d4eb29bb7f9357e2564efaccae1e84e97a7f9ea1bf492df28655cb7aa744c7715fb8933b0c6ffe70ff22d9ddeef8c2eca169592d666a3aafc2f43f107137f3f57e4d37abc5a1f2612ad0d7332cfdb842f3c80bacf22f5bf8ea7fa28cb5d358348ff14fd0f6e90c88488db4f20c493bf06bf17fcd1a5ea185e0e65a6407570ce3cf17f84b2b9cd52e47be97566dd068cc2463fd7723cac46831bb07148f4b88b186465bac5114a62f38320e6465dffd94c698db98560fce0dc1793ee3de0df685e866ba3cee6830bd09c022b7a8875080e014588726efe2624bdd973be4bffc78f17da22d298d3a8f6cf68e7b9f9f0864f33a81287e417b320fd58edfdba41999e5ea565118b7424448cd514634afe5a541b756679a24b346ee7a8ad668f43d0c268a68fe862323b88a0cea24b87ad161759b7f11346191d7c47708e3d8f0e1d))
(br 182
(pk 7 19 0x47437f87a3ef996c39bcba95d5ebf4345f93cb19e3f18ccf361c883cfef9097fe50ea36d1fd4b99fed60cd4eff9f8ff7ecf218a3be88e7d6d22f723ad63e30fb9cd60a4d8725f1632e64fa3aa2d649423b387ccb57863e5ce6a6fe447af13ce54b8cb2e6317f69909df5a53c5967553bcb8cd878f)
(br 190
(br 105
(pk 7 24 0xb1b510686e6c8c56657409aa281aa2869f9e994ea0f44fe907de20fca7f7e79f12fe1e098b5fd83454364e9e8c50f471df3afa939aa8b848ec62d9c3270a9b5f41b074777b29c2c7bf9952e19)
(pk 9 31 0x3c9fedfd162b205fb511fb2872305e7ff888eb66958c4a5061784dfd9b4eeffa7094a3bfb5118fd368b496668777ec96838f3e91e1946fc85f88a2ca658acf6a3a7bd6330bd7f69facd274347a94ba7584dfb074e5ef95f870cd2c3357fdf455a9c03e44779632e60e85432f964a687e5ee1095e40e5b36e943cf8f2c623ffb7fce5bca3b856f6c93d68b3c84b175228f5c747462624b84cbf2fd95263d288eb645c99bf4e6ab94ce87718acc7ff6fbade2a70097507e477630bdba23bfb4a7e8a56d3e8abff1a054fae78d7a048f593c90eca0a92e35c27da4ab28c59632c8c478ea5c797f8ea4b94384da5878643111d9d2742fcb2056423253fb194720c33142b32d0625c526fe3421295b5a501d8cff5f80eef5b22c9276522e877198b444751418a832f1dd815234c53a2b6e9e6bfb75e8f3434948f62863bb05edad28ff1feba3345b7633f47f98d3fcc434392a4e9c65ce95f24df51437592ee618c3c5b24f0647f13af84e59962532b84438d4fd872b0674e0d2374a158c467c88ec1871f219328aafd2edb))
(pk 7 16 0x455f8713ae686e5a3a04474bb4a6fb0eb640bfc234e2e696e1655fa9da58f08d115dce1d57eeed28ad2446f540834250dee7fb697ee14a43fee6e5a4d10f54e2421f51074fbe0fa8988433254d787ff8888c54728d94bf9))))))
(br 93
(br 111
(pk 8 26 0x770761c2f455e924f99fe639feba2d0bbfb27006fdd60b4047b0c9b9180e03e39bce69586399f4a4ff456ca15f89cd7089c9526925b6cb2e665b7f03bddd6a50f7fb8d234babf2bbae29a539a65bacc3f9c7861fcc56e1c698d3bb84325da1fbfbdf83c09dcb25dc2b38f75b7f2eb1cc6c343cca567fcfc37f384c8b5703b7c138657bed21b9a49f73186343bf4cb7091eaee79b98d49455fbcb8640edfcaef7b99673f03ab9ae80eff15e1eaa2089c62eb120084329113fc7f98accc3899669a6f7b933e34e47afc135ffd3e8857ede2b3efb97e3e41861211e1173a282f70fb857f946f3dd5)
(pk 8 34 0xd1aa870b489da1da94ae1075970e3bc572f1a03a49ddd57ac63bf0efd6ae346bf2ba5c8b191d601074bb3371a751569e3c72e3cc6eb01b4a260d08a637ece155707a9da4331eba2a91b1d023188de25d0afcd15b6878ee03154ebbf81d788c54e2411cdda64b37b2bbfd422f48946ddecae5a571aeb2fcc7e6c743c2454f1269108bfc178391ee106bbc25eabf3bc31543268cd30c2463618a8baf76d8db63229b62721839166b6f9b6552ea9ca50d897b9559b2caef114a5147a5715e38aa5d2b8552951432ec55d2c3c24edb314a5fe34c59a6888a195effe861c8b77e77975ffe3c8fd5613491d5ee45ab8755149c8c775d18f74e11d52eeb069b6c70750bd7598d13afc57e153c780abac706f8a1e86f5409fe133f))
(br 33
(br 166
(pk 9 34 0xbf1d7e0d75e8ea3d3fc3e03a48d8f4fb6642eca777f631b6cae18c8a0c0314cb6600b2ae83715072909d04f1665c2f0fbbd948baf48d06b76bb36d2925c75598aa1e669f48c22d6c888dfdb4cee66a1e6d80cba26862d7a84b84e8a776afd3107c63e24c89937f5a663609147cc6b199a8ebc56669988ce9717794fbbe51bf06c9b067a988f5874eb7d05ceb30b9685d9f68efe97a17a9fa1e3318bc566df7f9f43716dff714af11ead8e5c5b544c31474078b78bb9275f85d8d475fda7e3106b0e7da9b9de181af100aef907cbffa35d9e94f12d925aa413df54fae0eca31f23a815de562cf4a4bb7d940a139a7e18dccf379f7f65515a8bc4955cc4e6aef430ac78f78b3de0b9c8a6c2ba90dca466a2dac20c6e67fa6c9bd0cb78e41b52e3f130e93b1cba6a8661cacf2ff3112739cd66af263050df34b6830fdb158ef57da7d218dcdedf2db4c571d3dcaf209bfa49f4c636a948b7fdbc4feecc97153e8ade2b3452ebfb4331fc8759d05c1ddc13a3c56fad56fbe3ef47)
(br 174
(pk 9 27 0x771158f848351b3651185c31c1bdc26920fc5fd1066f1b7b85ef8c0a070bacd8fc4ca3cddc3e0103be30bb1bf641845f44f399c3d609ab99ce5e252abacac5b41b9c4677863122dddd65b8addbe8276645052ec76ef0f8f9727411d92e6580cd6950c4b7a5223bc99d627513fc41d4f892ac622b6dbb6ab334c6f13c44eb318bad642324e44ac798f48c31915306b377a096d7e3bc51198df192e0fdf2fac564be515785f4311de2c76ef4188df4c6f1431580c663e2de2934ab842ea2231d9640ab343c6666bac198f11064addec71de1afc0e5a0c5f6288bbd8e01635240eb3f5252771b0dde2a2992b825b98d9774de0994caeebf4c8642e075bc777fd48ae13c722d53f41c5326c061b1890afe0c0bb289cacfa130b9bcff3d253c21b10b9cc66f34e61f4c8f42f2401155fd0cb8595e28326e6fdcbf654bf920c56045fe6fe8ee5b418df59bc627d43fdc15c3cee271dc93f51417073fdcb37f2f1dc6c9ef08f7fa17708c4943ffcfbc3631f525c7bf0888ac62d440b2c45f4c683599b64b827beca2cd5aac067f83af9a45c51947)
(br 116
(pk 7 18 0x1dcde4eff21f58ff810e38a4064b903a53ca8d983a1d45b45a722793fc4e31957c45d7925d0dbb43c1d15bad64dd06bacb686dd98de22a4540c59d6a1c77bad150286f1f3238ad668b1e94388965e5ed)
(br 86
(pk 8 21 0x30f1e8ac77a805e22da1910692e2314a15be856fa139d04d6cff2b81095cec19169a4ea0e1affe4a61e0e418078375abdeefec8d01fec9cba232d9df7f005aaccc65a4f0827169ddd675c7a18272b04e0615f2f0fe4830f57587334560103a3c458cf12d63b558899a118286ca6379cb993587131f54aae2ba5c78dea41c9fac01253f62977cbbc0763694750e84416c186fd566fae70889a1857be09ddcdfe1f27941a85cb0f804560745113358c636b1a5831ef7a7)
(br 182
(pk 7 19 0xe08f9efed2f97d3c51c66ef1e9dc6580b4e623439e244037d90c455fe038562c0e857d42ea771feb6868b2879f85d4b6fd9e431637ccb278b6cfa99790ab0e13c588e7889d16873f6949422d61f7cbfdf1b7c1d19a281cbb359dc998311c89bfc5b4ac62d9bfe48e45f39acc69702e0ac5bc4ee0e9d5fda9de5c8b13bc8cd878f)
(pk 9 26 0x1e306c395df1bd42e6f6fb762b650f86241bfd3297a011df2f937c2eb3650c79efdba25eb2bfc449715ada18b623a5cea6ab25de63da50450d6cee8af12bd146d16df473ecc8448e3fe0c838ac63f68798d63fecfa8345a1f293e98d9444ac22fed3fef3e98d6388b1d118d4729dfeef5f9f690744478b7f62b31d2731bd5e22d2266a1e63447af7f0ea7f9fb4a99cd6eb18d2e2b53a6544c41a2353f7f65b4a40eff61d1d3851de5ef693fa7437d159d61d0e79373253ed156759de9d967e077f67ec8ef527ebafa5b431583b2a3fcffe4ec5877330ab9d7d077960095e0eca9713ae5b0ee1c6ae6a72bfacb60d159e8ff87f908fd606bfd95a52302be2dda18141a189c3e481f10341e9d3a18fc544f47f8a34ff77431ef3e8bc2398918fecb6188afd510bd3a8c6a3c5846239e9abbc6217a7ec39597e5b0bc7a793c9e88e77acfba511cd663656e88d2edb28bc9152e1512e8ea78ff3))))))
(br 103
(pk 8 29 0x139b6ce6576940a07698dbdddefae0f1d40235778048817f896deedf3795df42571b4d67242329159aa31d17aa74f5df69844d92c978b3bc54579bde2ff3e91bf064aa6f09d8d038abe262788da2f486322126d8147543dea3125cfc456adfbc63c2d91863863c5fa195c96f9aef8fa27fa1e336f8541a076fe6dbd53a6feb3c46d169a35524d917eeeb35357853a694e98966194eb1863de72ce1434af3abc0663f30841c693693f51aa5c868b1b75bc497df085ee34c59b4d47)
(pk 9 25 0x5122fdc560d11d8da6af32f984b4a19bcfa656f7bbccc4d3be3afdda4273f06254528f8a5d1588c2436c653a8e09c540eeefff778d50c957afdc773618b788adf1846edb6c679c3c8a442b0cc3e71dc3ae886e932e84c2a992c80c9a2525de31eb6d20d3181cff11bf23d78744ea247f596c4763778343263629be972bb4a071d64eab954ad3f02b28ab2942a636d86219dd8eeff37e309aade29c1e1e18911fe0d0273187b4a2d83a309a77c8b630c5ef662395914de44226df7fd16c6209910abc6fde302715510cafcc64b05487ad914a46d832626377788630c22562d9dc469257038dbdc19d5eb091aa5577789d6324ba52ef3acd84a9a8c26f4315915e2866218b188df477d31e47a8be345bddc2172e89623660d37a3088deadf36c250e7e18917dcd496e73542ed2ee096f3dd6c31253afcce78626a77bc317d43221b7d63788b9c598c2e214989495ef25cff78bdcb6ebdf10f7c2ef50296d0252827633fc467e8e2f))))))
(pk 9 27 0x93c6751c2389f78ec9d78ef846fd8bb0f0c446f700f12c7f21aa0d1c373785e875e7957e537c45522bbcfbd384f88c1d4081de33a9fb1a576563bb81378a3a78274fde514aea222ca1f63a1e962749d5e6f092ba0d8e6acaf30dd0d4e2351358c4f245de794f218bd54f10911517904b356cf714e9a621bbbc93bf6e8db3316881e5ea7417f6ef06958f72b92206fecc4616a185913a392e447ba0f95fa0d3e7bea90618a3a78f7f126bbc448eb61590624b6d657a49ab554e9ba09bd66312d8b68bfc4f41b28ffef6f946fc83b32681d7625cf1776f8d7a8592caef6ab0abe225c288555928a512272e29564f3ef107e22f3ccec35854d12d4389a27ebd7926f287397bf654b8e592fe343730c690e97343a1582e043b3539e0a2a190752ca21127c77c8e59fb947c8636fd0b475586db339d2e8327bc9768aa517e96571fb0bf1a0e91c8e1ca103bc959e20bfb93c4277450bc5d47888f2c97b31de8bbc57aa79d3c780addcdea1c6b4fb96d377d7a08cd735388ca6d52d9961acc3b93de4da2bf1707c78d688ddfb8cdba6f69a3de6a2ef22353119)))))))
(br 156
(br 146
(br 135
(br 127
(pk 7 26 0x70a566594ff0959a7421d669549a74ff171aa3b4c935715cfff3a0c9e118fe3b414191fc847f3cc95c32e10fbda791b88e0a7b32c323fe88e1dc7ea926f2fa9baa5ab0ff99c2fa9bc908b71a0bc9af393e2c26c7b4d5d4f69d712aa514b70ca3c9bb6f396ed506f345a1b55e23b49cf)
(pk 9 34 0x269ad945a192bbadce93110dcd93df0a544f05eb16359a29460c6a7120fdcde54f399e4422a6353ae0c1c49f3c441f6375bdd325a13ec50624a30c4cf0fdb719e97e2107ce9a269fc33e419632d51d4dab30088c44250df6dcc6be083cd5ce82ba734f687ef33da040ece619775ad11a8662c65fd39dd743085bd8705fc89a38e5e112a7e030fd52827b5894dce58b51fbeb699ed111181f6a3b3af16126f39fca19fc102d39b94dad4be9a606556b32942527797509357194533c235738f9ce4235a65eca3162f87dd722f91edbe0c22d49d92785cde35bf01beb2d195005ce358b26b0e6f1a9fcfb9ccf6bcd3f75d69370b9449a9309e7657935b4d0de6419dbe889bf3c4ddad9cd2afac385d52ca82cf798376fd503fce4dc2e5d69e7b54ca6b4de88a395aa26c5fa0bd2ea0c486bcf510bf59cf43ef1e69883d061b9ecae2d2ebca84464835833dbce4e47b9f4c7fc6f928b1a8dc6bbb1bf05827dc9d45bce546f5c61bbccd9357dcf621548b8f7e46fc72b86bc26f3af0c13f48f4f47))
(br 125
(pk 8 30 0x589fe83bf3383f41f5854ceb32f81c71461279b4ba1dc13cc3f27b557371509160a2e81b849a2692df84f67e5a4e3cbf25c51bcbb16a6ea10c8ed628a5f109fe6707f07e4034197d8c1f9ee48ce47f919ebc3247c180cff319bdaa8b9e69a3995721ba84b9f2470fa3a0d63a296c4ad5f73ddc20ca39b4af26e7a3c8fb90cd062a75d99e609c324558b066191eb66377)
(br 160
(pk 9 25 0x1f1b0e7b508ec7135996994e8d6bd44f73dda848bf0e85e12f21afac76e923f9e4543aed56c7b0907ef333d35026d865f4553730e75d0b02a4cbe8ea57dc3d9d9fd148eaa54664835fb4c53a2dd6a355bd0c78d34dcb658f2de64d096a3fe3575cafa13741525669e27825b8da96d0c4fa11dacde5d67b471a8f824822e58e789b06ad0fa88650c426bce3d88f992a4ff97c325302acefc2e5fab4541da9f58f6b8c33cc99e725370f91dce0091fbafed698f6bda7e92f323a4cbeeb432ab530e4dcf670aaf1abcae33f8c023a982f0eeb098f40a29b6dfc8ff2e73cfc46865b318ba30f5e3f1fc653a0d514958119af0fb3dd665bcbdceb96c24dd084f8dad795ef675c7fd05ee1f1ae78da4645198f1f196da9d7635986a4a8e49a28350449c7e791ccf1232cd41f9c474643f066e3129964d092d98c254711febdc67c3bedb777)
(pk 9 33 0x4de3d5ee74d3ad370fcf6934eb978ae324e88ebc06ee6b04a99ce75a6c305783e56617b74f6d2a299788d5b6220bb865fe3cb9fac06538323be6bf0659c17fa3b49319e5bdab9e29f091c3df0b545bca75c7141790abddce73b2f1366e6f0edf5069baddcb474f6d545498653af3cf2fcaab93deddc2065f856193a4efbafe49525cadfdcdeeb43472229864fda4e4759d2a92f319efc8f65e07f1e95830a8ed0562d573b539cc61d7a71e815697633e45ba25155feb74c8719223bf3c99c46228a0d3782b9ead190771e8a933734c76cbc15178f33b5b88835ce9283434dd6c3f8ff997ac50cb693a6e257383514bf93c25bafc3f79a280a6ec71692ccfc1b9c2f1195caf4533efed1d53f0385e6d79aa434ff2e91fd6e5a497615436799ccbda81ff95334dc2b7434567997fd2cdf5e62312ab4be6985489766ab74c9fe8ae7ca00c1d9038af36e5f112ac78542e87e06c706a3a20f1ff0a88d97a491f5aeb5891f06531aa3d8fde8807162d5941731fc1adda96c2ecae87dd575798d59c67b316c2f8b1e2dc063faf2dd8c63017c220e3cc6760fc3420c053f4cc78951d0fc7f65709ff26e31f0c932f34fed10926815aa474f))))
(br 158
(br 135
(pk 8 30 0x596735495ceeca8a07d57d11c9b0d049e2b94efeb5421114f86c41660cf66b79b8566d27fb1cdf5adf2ea84b4bf249eb7d926d8f93ac8fe22bac504426b7b9a8775d4110a65cb39feb3ae3bd16a9e5aa766afd24d2c7bbf788f70c3b34a6b54eba4f28fbab6ab2a1b79c896bf2fc88c88ec67969216541355f91ea50c377092d3a3b3d9ac394f569e754bf933dd4d62fa19037531aa3bc911b69331dacf665d62fa4f1239aeb9bc9fb1933e631d1b7)
(br 125
(pk 8 33 0x7588286124f54af77128e37ef2f737b491e3c47df01849877e453aebda5dd622fe05148844e269b691c47df3788f77d52bc24de5b258bb06df36ac7c9c84d2ae29ed62729b8ec714741d0084e6c526da1e3ba0dbb6341d2a92cdeba6d69b7cb693508cd66530c8889c86ff03fc9799dc3701965322237e4daa1ba4e3dc9838f21bfccaa63891c3bf5fb84758f5afe2924b3e7848a589d84eb33fd424d70a7883d6472c9ad26928ace63)
(br 165
(pk 8 28 0x17e5b1e729f4b6055bb76d29a76628faceb279b5aa288c28f4a40bcd221d90c2af817d1ffd670675b9704450375c83e43b25bf6ec789e865916a169911029aa4bad978d58cf25b5992fdcf3371d9d71fd0b0b8948dbf36be99795fe46a9e430c52bfdd6657bd97ffd82f79ca69758287f32c51cad839af353cfbe3a6e1e63d962c12bcb76b0c19637713c20f028950f5495d666f63c1432988ac7d40d7addc7f35abd1d8f25e9d2b8ec9687b1c46b1299bdf506a972c4f7b67)
(pk 9 35 0x355ecde4d69b48f75b7ee74dd05f50f639fef52381baab63a0aa45cea4d6d5ed52932e884d514714f6de5d73793843cfdc4a68682036edf97fbe47bb83e9e2ec8e4f0903a1bfc596737d7fa649b6112523c4a6b6e4933f984cf9a3ac39bcbb3fc7163a1e6580d3aad2cb967b7d23c1bc8a6389fee580d8e86f2477d3dc9af1ede6178e28ea84769b9fee73787caa5da094c1d437d0191de46479b55887c37378e282d54cb9da5cb457be51acd4373ae2ab50f3db74de86cbcd2a942c9ee7137c8ec92426743043ce1f0ff846f3b65370162127c10b8d582f76a109056e7b6e60220f5e987683a5dc924938bd8ebb993dce3b3db583b821f0e27b7b9a87e4ef96e30ed5adc41e472e6d7aa21dcb474071e931126a18dc389ac8f82c38872e80c9a65a19ab7b72d1dbf0dd7747ade09870339ae59aa4bc76712586e1fdaa3b94223b69ab4ba47797b9aaee034746401fbbae1a84170c37e02d1e9b94c448e813fe48ee9e75d263b85fc9ecd969907eeca4d32d6f5e17406b71db54cbe8ee966d0c8894c8147338d66e72ff27f8d53c03e58ef97cc33ef96c45957e834755e476f3915e447df350b961f23b56dccbcb119479dcdb63))))
(br 122
(br 165
(pk 8 33 0xca3d6ad0be588dc25d074bb008ecf63fa7e072fac45ffa8f86d3228726beb67efa1e1c9154bd4b6f73193cf731895ea232791eee18ec71dd0e3dbf4f71e9108c3c77eb2cca8fbab19a397d775496c4a29db883c8f6a73e796e44d3ca1e9dfdcb11173b198e774f348e61e4dcd63f19e7a6977d1e518c6ee4f6fe034a97cb676759d673eb0457872d23f4ae358a4078730e596234fdce651500f4a2e907b9663554870f348febb1761d2fac46ee34031fdb8be2ae9488c6ac43fbda334e55e591f9d87623aef276fef75ba7fd600a2b963a9647220f758941c6ee79558953758a1be9dd3ac3bac7a738fe3d6e80b8b245f679077cee3b0ffb64d2a788b9f259cca37f5994e4449fea0ff143fa7f0f9)
(pk 8 41 0x5a9b8b60889ed019ed5e5905c7e9a9df26da1e2e97d171d5a09531d9aa491f02105344442596af9c4aad47b9693490187e3b3540c30a3f28f56be321e1f4996c42bdee6aad40f5dba390444f4ad63cf7a96ccf314a691cf36ead13618fe991047e02c0a9d239d9eef6597afd0d48bd5acb729b39cf0b3dc7ce739e577c0fd248b793c02c311d5681ddc06b753d9e31de4e3381622471d9649a537dcf39df4b23d02b4bda54b34e5c3ccfc72dfdc3e3e8f88b590d95bce7f51ad3c73f2f7cca6512996e5a487cd406634fe6aded02a1e3b96fdcb77ba9f39971cde2699f7c8f4f31cdf6ffa129340e7b55a3fb83d25ab6543f499425b73b82723789d6b37e9759650e84759e9d7ee86f2ad65e1))
(br 110
(br 137
(pk 9 33 0x634832525bcb99a75c32b32cbc9edab269e5172bd18ed2633801715e55af6aa6289d5a03268856706e62ecfb21091be5f9c47934d91c7cef2e21c5c7168d42cb282ceb966e7c23628c8ae377988aaad66f3444546e50848b8245b39da4c46a8a7926a216d4a591ef6ee5cd4595aae787846bb8ec9aca858836b1f5992f483210dcc4acade33fd1128a0a2af8923e5d4749ab743c059b2859ce2f91d5d6ca48eecefa59e99261ae4edea4e58fe3e0fe73e254dc1a82d66935c64b1db2c5b1fc59eca9796f1add717332e2c4a7b5376acbea92dc11bd1728f23eb233f9ef9ce0c97c061b9b2df43e2955a4cae0d129ed44171197c3e6f4358952126f364f6865d01f26b1be1675c9e0cbe70172f7971fce75f3db7df6c4257129d749b521e504506d5e42e210d552b323bae3c5e0d39e4e41865ab094847f47526b3771dcff93d6e867b0dde6cbaa549e5dab295d345562f87eb31fc7c590fa6e033349a3f95ce7f3520985a89bd95be1fe1e91bc1abda6f12f3976e675ce7c01f2378cb297ca687b7d0e083e196d5a926b4c0669c9e765510b21beaa8aab3ae0d27a588f6d43da49a10ea9d7fa793b31)
(br 127
(br 161
(pk 8 19 0x3aeeb6790ee36eeb03a3f74b78612e8ecfb249e759ad107e1edcf9b93792a2b8b2946187c99e359b85d95345d3cfcab59e7b5cb251e65e88c96cf16b295c9e12fa072b40e985fe138f38580dee8f810bad59e197d1f648bad4847ff58d442b779679d973e871a96fbb025c6eb973ca2e771491ae53af44a2e58b3248ab738be83fca4a108b39e9a0cb28859ccce4d7eb90592f19ade4efc0aa29718ddabe3084ff8d775a66ebd8861674df0e359324e78b76a7b3ae358b4425510dd0c2b8a6e3312ffaf2122d10e927615eddba8a1cc021dd186376dd03d63ae331605e29e61be575a7e17b1a5fc34951177ca3cca242a5183f1)
(br 159
(pk 7 17 0xdd4b0de3a476887d259475fc4dff8247b9ded195d74bc935ccb64684b6e170faa595a9448b6ba447b53fde5245ae703b57aafa20819cb9ed1ff759d7458f3cb45c75e39e47b3c3f0380ccb0b80a17a4c2756c131a827b0fccb56ef9cfe5cdf5920988eb8f817bf5e2ab53f1bdb1c60533c82c978e302e34b64b11e51659fe245a0fd4d)
(br 160
(pk 8 25 0x1cecb33dbef28ad559929be3f1cb9d759998fefd704f870ebc99438731fde4cef9f19176e27ec6dade3a0fed2e7df6780e662475fe84777c0ebf3541936787cb41f9d7a2039c4a9eb6a997140e251a9fcaa128ff0b15fcbbe30ff440a03bae4512331d8df73a48fe75c7bd7665fad9460c211daffe84ad50ab1287dd6013b7999673b39aa0090b7d45e61f3d87e75c0a3b09199677e158edbc783af1d7999633b77972a4fe3d12a78761cbc7dcc3754882c95326363a21350ceae7b199aa0a64254cc5df143e730cdd0eeb87f03c3f8f87f738941c3f2cf3c01f6e2a17357674f4d)
(pk 9 30 0xce310ede73c12a4de5ab650ac12fcc450fe26a9a4333cede50b1f89ae5b059b6032fe3a43b980b30f0b01fcdb99e8231bd733e0c826760b42d0de5cb3da734fe7919f0564e68e2138249b0d375bb4cfaef2ef39fd6177ad6f41e471fcdf7b46702ceb4dd06179884689859733da8231234279f8d47b60b3c1c24ccb6af979e97ce39f3ccf196fb1c9ebf788ecb4b733c65beeb857cf41a08b4d41941e71ff54859973c81758560905340af12780cebafe3c82e72b8ed7e7b4d44275dbe41ca3e738cc9e5fa09dbeb7c4ad53567c93d86ef32181d0b40bcb75ab3fc4a179a6714dc38b65a423990ed3c03828a2fe3f29e23fc1d6c0be79160a3f9c8f78828cf6acf683d60572c8f8ace1d96d1506e7416a20c5652dbe9a88d3f2780c8f4b41917c50de4ff3fd1))))
(br 117
(pk 8 25 0x8b9e34b9caec399f862badb7f1efcc86d910edd46d30079f14b8c3769f93d598b60740ab5150d24f70379bc47624af22c5a492ca57bb4c320d72fe8259e17c5d9fce7b1d989e679cf671ed3c865f12abdcea9455c61ffcb54d6de2e38604f14660755656d9ae323daa2be7c4adc5d46834eb17876cffa45c68678ad919d3e2ccf593adce6209f27bf89cea32d89be66fdf)
(br 112
(br 177
(pk 7 24 0x1251686124d9b961213ecdac9a41d49535e57c524e79146eab35922db88429c527865e2a5107456edfeb2e6f16f3e9af5478a48662c46863fbad9e0210167c3317f55e6fdd00fbfa48a5bd102af89e7a42f9cf193)
(br 187
(pk 7 26 0x1a6ca69d1227bbf2d84ba1c2ed2e76ea1682d567a2917719947d0c5b9b867e6eb8da506cae7512fa4dba6b5fb4f7c8b3d1ad94df593ddd7679bf04d5d2091704c2da6a241dfbcc1f86620f8f59476af2b4ffe36d10f62b7e5f98a161ec122dd71d70fc507c32251db2eaa7987218b9ec45943ea2df57944b77ea3)
(pk 9 24 0x7d1692d52123f86ed3678b9d15787e0fcdf029221204de7f49d1a2eba4b7bfb4eb9fc32070949a2886e37e32fd3d6e863376973bdc4b1aefd26359881398adf497f0b2d8fe78abdd75990463ce9a10c2a9434c81884f69335df895ba9b84badeee76fc18310ba69ec31df0c8889be2fa49dbc5fbf79a48f971788c4eb8d3f16f7cf95f6e8a5902827d27d1f6353cb98fe75cb9e1c9661ded9ccbe0ffcb8278e95a6660b2245b731a2a453d8383f1d773664828b262b805067b2f8ebad8f7ae2c12b72da168275d5e09fa222118893d675cbe3fef30b9521515da70686120d74fb7f4579390c2da824918b7ceb5b2ea0ca3b33aede899f2620ea526cf0b9b52729d782e49d78910df827496249699059d76f8c56654dc46fc907bf1ea0b48840a9ecf0dc62519a31ffa275c37d4c9f55c2e533ad6cd34f2f9f5d70284a4dbf94368fd0619634427b117581462df1f3b0faf165fd5)))
(pk 9 25 0x37efd872588516936959b54a679e7087c43bcf289e99f5e0511822fc8bf596de27fabd14e7ca5fc99163fab4ff78ef82ba40a9a3fde4df1f2e8c876af22d34f3cf10854de1b99f0f8cfe2b33cb68f40a738cb1cb7061cd75e556910e7dfcf49016739088d067b510c96c0a03651eb5164c4070a9460ac987c073d4fc8abee73d8bfbe6b02837fbf3307e1a28c3e7c19467398f9089060ea62e675c0b043f5b37d7ed65f8e3e69a20d7e22c1d054c53af4d16cf515cb0ca05aa2f2280d5e9e046883e627bbf10b9d1686cf16d5e8b33f99a60a41b3d0b4145fb93749a0ca3e685a087d9e2998ef89fcdda6837985b4193483c374167835e66d5f579e80d179197ef3c728abd3c2ac5fdfe2822968a3d18a8c3b75a087ea2f3679a57d16af5d6a02e3b15312da2abd7e79f3408eb3ae935b18b595e9e6f13c758aa0cda9a22c3c58ddeb672050dfe7ba19ed72d1d378ffa0d16bf18b3de63bd53cef89b733c15228f57f6e7fa68896c3af5e9e1fcbfcb03e859adee13a67493cc415925feafd)))))
(br 190
(pk 0 0 0x0)
(br 166
(br 98
(pk 9 36 0x3385c7a5cf3dee8319a68ec59035133d154463662cc922e52cc31b9b184d3fd8926274ea048bd55688b862a26a589bba5bbead8c6153fc2ecad52cb3d253a6718b519fc467255e4c427599e62c3e454328d6c31812a7e324ff5e20a89a6224555bc1114ba9cb8951d508ec25026a38beb98dad0074a3da3db04d68e9b24d5484875c52a10ba2c766a7f0c477aa1d9ab572c78f76536a3a8172daa0367b4a5b514edb912a5a616f523f88e0d273345cea52a3ff96395ccb98acc790bc46573163d892ca32dab41ffa28a74d5d0e639444e715f51648c2f77d673595692f42d424a1e7dd0f167f8e28172d523f92ab3d518d9fce21ca11b8d4239ed3452cffec8cfc7034c89ed8baa4e35c4cf45ce8159d6a9ab9dacfa6b921b3a6de4eb3fc43d549d8f39ece2e31da6e014ebec5b4c6256a1bca74496702a933c623b01a65532a4ac91b2937bf885d4ffbe32edf4a8ffa49bd525b7d2a5ad661bb1cd91145f547)
(br 102
(br 160
(pk 8 22 0x1be635fac45d7cd8f298d6b66f89449ba129e47bb87da8235a989b2df3593fd48ee1df41df9dab4cdf1be4bf9c98425259884a82d637339f5fc9bdc3f39e3a83426798d8723cc6a2765a65b4c92f23dadf77c93f23ce7bbafd043ea13b4e91d0ec632673fa87ca1f735001edc7aa6063a93990ed3a71274a13b550ee0862fa8eb0e0554a4c943bc6ca8b9d0a586b5d4957e82b1932e73ec9cf8f4710417ee83263ba3654df43095496cd5f1bdc719dc9e97905ad1d14cdf472796d421115499ee0f326ffd2e6760870be1f3c930a8fa68a11d9a64729abef87c2e0135b978d6fd3247a64771d2fea46edcd3cc3c14087fc43e78d665f969d67)
(pk 9 25 0x11d33dab3c719b23b47654ec9cba4cbf6b23b3a67e1c7db435d440c7546269e5e3ae8761cec954710fda1cd5b750c69bc0975073990201c0656884a499e5cb8634225005aa771ffbf0a1c02152dc9afcea5086e6bee55130d128b3d750fee64a8e21f2ba8d311cf5161caeb06544d1f01107cf387e85811cfaea76a9508184a0523bd4e5cce4aa61e5893bf1f3e76a235ca746991ab599e443f7da32b3cde6b1c6fb4d4cea2e5e9d0fe084c244ce0300a89dc6205802c390bb999c55031148443f01a747c1500850f3fc3a045e8031d84a9ac6f92796c8e751553a6a86f7275ae84f25fb5f2c871b2254533a3a41a2126790e41b8c954d28fb8a77e1dc9a6f69e7e500ea4a2f56b0f5e5266f3587d7ef7508dc9ecd254ecb0e139874d3ca4d5a8e8540a5b31b0ef8d3a0c73cfa3a6ca453ce474c25cdaa40e1ceae592ae5c95a1396a16b1873128cfd42f24d251463de5324d0a93d26b107d3f0a9d49fb596d3a82139476db))
(pk 8 27 0x22fc8d567f93cc934a9e3d22e2b3824c444d4c65ba23d19b555a8131b1aa10fdee6eacd3700ab77c0a69b51a8abe2da17813be4f311becebdb062d47c6a4431091e88ace28cf4dd422e82df092e619c589d2a9a09dab9445a78c4da821f6526bcae60eb730e678b6d05447f351b6638d5d8f2b48b67fa2554c2a5b7d339bcd66d5995c5c662fa1f8a0f9aa78ec359126e51671e017965a2512df51669fb38cd02ad0ab2814129e1fa2be31896df444d4c6ff)))
(pk 8 25 0xbf6aae7d70d785ad870053ce13d0f45cf7f16ad2670bd8212b8f57e7b548f9fefed6ad267647b87399c3f1835f0d75ca47bde08c6f8d3aca12498fcf23c225b6abf86493dbdc8f3b54a0b3fc831479d8859eb210826fd9c51ca8f66767b78310c448ffa866e7da764a33787d66f779654349e722c5311f0625af803e4a63e43829527905bc6f5708fd3133862f618e5f5)))))))
(br 102
(br 174
(br 146
(pk 9 31 0x7b8d7328587e7b4ff27a4c170ac5e548ee789f7b43ff749825f4794a629fc632c7c9e9d6a0dc0c8f2133dec03389e59e6cf71bb3328d9100cec15b56923b2ab9b969327cf68841ab3018ff93c6d1c3167006d221129ed791593e952bacd3a62931d9f4d476934e8943f7593e3677cf33c118c105864e5cadabe9d95bdb4eb39b586244ce35c9acc7172d1d47dc8c66be120996f711598852605da88796b99ed27c85819ef1d00cdb2afca6f3ce5c8ac934dda8ece5e91bef378f69fed267f787e16cff6917cc6d404172b34e7d45208a3ea29eb14c3a3da2b1d597e8d4c6360e82ff7dc5fd4526bce01a6e2883d9e171d8b6d417e942beb778ecdfae30fe083bd26373807ee7d67351af0a341aa0b1d958b6b32f8894dee2f5c61f856cb08818d8570441c7f08e5fc6cf2bbdcd646a0bdb3f15633b7d1)
(br 158
(br 135
(pk 8 32 0xc72363c2de5c3ac540a2c3700953d609ad0bdbb11e4dba1985efccbfdaa228da88e11926ae24e4265dcb9a39162e0312d2b84a98e86e096add138877ee14dcecb96175684ea67906e933d1b5470ce1ba39d8b257bf258ee73060484aee275f80dcb29a78f2ee6aef41018733693c46868abf2fe0e74094f60f522327b96534753a13a2c73f435930901ddcf316092570aa8d4247fd44d61bbd53a65a3afae15fd888323a8dc2dd0bdf59cd1677a195b9cd644f20cb0499702a092b6da50e603471992cda2328d15c2dd72f75a195445a968b258917062b7080c724483f22ad14ce1ade7cb48d23837ad0b9dc6486e16f0cb474ad42e5b4a49ec43715a8ff5e4de15819a5589af846a65d54e11963)
(pk 9 28 0x10b13e659558e836e8904a3baca303bbbdc0213650c9c94e3927968dd2bce609df8d6a72208a7dd398dc28dae3c5911e103eee068e9733847f9cb588bc9ff0e4ce2137627cb69427f2c7be14e89515e49f474ce030f9ab9e4c6b0911fdc324f49a19cf7e5311fcac4f72235e5b30c76a384655d58e07a14995b18c627c997323b718886ea16731091cd7ad42e31889ace8c6674f9ba4ff913e76065df9c6ed49a8ecfa437e31813637fa51cbd560e792853bcb08b19d90faa8477b3527cc61f6b17363159f6b97b39a3a4f02b6af8d9cd8d1e537d4eac48f5d4e7e5bc8ec94318e6e6191129bc8ea3ba79d91dbeac44befc42217faea703bdb4a9d820ee67122d19d3ea44435ff7712a39ce25632fcffb2e2cf7ef13754bdcff035cc02eb45a9ce5cb26b32d3a4f8b9c7c147403630148fdd294a6776948f5fa6e44c6d48f2d379e42377f523c41ee5b3d1))
(br 166
(br 160
(pk 8 34 0x3d5dc8e4b11335628672ce5664bca63d31be361cec8d56d32f259b679c5cfd526176b106636b1f86efa3b1dd1d695cb11517c60ba4c3f23b877d3b7a94c171079884a17367ce7817474ce1f8e4b66ba91abb98c76ce64bdf4d91f05c09e3cce1361d66636b50a780fb18c5626b3394de6a41f40964375980f6c6f6dbb37278e39d30e376e726faa26a9dbf41095043f02a64b98f4ed06859079ca16b20be36e9640581471a6437432d8e285b9d06a1548ee4c25312787c49e7fa85f0dcc6a10b9af973a3641fe7c769c26ed454e1dddacb21f7c69d41f7)
(br 135
(pk 9 28 0x4c3fe585cd5423979d4dc7ff67304d4ef2e1f87305dba1b946a29bb979fa08ea030e32a355487c773fe82a1539290403e8736ca0b9aa894d3709a28f5dedb5faca6472c4a3d596b1b65414e86379e5a611d40695e70041d8e91e0128ceeca72e552f8cd3f1d52a2f425d29cb04cd655f48ad66f1e849cb631aa78c68f590266b9e7aca93d328e11e7eee67d3937275dfdc996717d3fa1002c2ed4668a9d4aa8f2cc6229b8f47fd4ef2994779c9b98799361dc5d71a758700c10011bca8b43ec395587ea1417381d752748f09bbc13caa126e6c6e49d38531ba792a93779bd94944a896a5422e54964b44ad453446a3677e72749e3e23a4cee8aa73693d8e574ab7f02954defab11ab188b581d01805952d82561ce8eb584dabe8d66e22ef639ea6de46b7e6f1ac7c6b1b1b887539413030079ae3b9e4dc73af92f430dc4ad42739c0d0c235d98373ff73218461c4be84c451ed6b31b018cc7e397e8ce5f39aacdeeca2e0945a73fcb098ac3e0e88cbd1ead6cb262a6859e01038f46c4ab8d274e73ae312c139)
(br 181
(pk 5 19 0xd57e5f2c84deb71a08b4ce4763d0ca9bf1dfdc1fc18886e36fd4e4a6f20331bbd269d)
(br 165
(pk 7 25 0x8f1fc75524f588eece0159b1df444c6bf1d9bdac059d2a79c063d00f3c7439d88be97c72c74eb96bf1ef7a08ef00fde3c447a1a95b1b1d7e02bb94a5f797aca856bf2e6ee3b77a0e5396519dd52fba5)
(br 175
(pk 9 27 0x9d2ac04e5a5546fa97a63cfcc7ad146cd074db005f6fc28e7efa6632eb3868a29cd6a9652fda957bb4a2f14cda299deb620045e7b8763c017d074b2e5afc9bc323d1d624fccd17c83b93113583f4769594caf5954ebbcf31d1cbfd01a2a3c48b2bf2ed26d2ba1ca326f2a334514663475660247a1a98c7622f4671b3501a2b963cc7cff748f65238da3abf4ebd50d15dc7a83fe5a5407e4ce83353cb9b7b85f01d28f451c50bdde773a9fe8a5a36c711435886e531ff0603c6117395f23a73f2e0612aa88a5a23025cc3b959305cd53747526b279fa23a132cc0ce9ee36637df8c93ca25e2d31b9f1140c4a0ec10833cdb9f9dd17ed24fe3ef2b0470341351e7d520b80c4e72e3382e7683718d87af7f8d944754c746b03a8ff4032046b963a41a71f9733bfa8761dc1f7851a39139)
(pk 7 27 0x339a973f7334cee59cb3da90385c76f50ee24ff1dbdd3f2fe539588d5eec607b52ca72268261d3a1327b2be8ee547793228ff8eca193bf1964ecc63010397cd4fd26eedb1dc8e23f7099072a6f11bce633de09ee027bd9b4b1e05c8ec399bce01599cb93d3af7590b28ebf074768f7a8ac8b583bd0b5b4a1fa4c76673183f8eb96953de75f18d69e221bbd46e9ca903))))))
(br 169
(pk 6 19 0x39791113ccfa911c3be30f9f1819e7d4ce62e634c832725ff2f57793d1e63575673129ae08d9129ad324f0bcab85443651a93893262e7)
(br 110
(br 165
(pk 8 30 0xb8cdacd7e311ea0e7ba5f12c787ed057d656ab3ed07b1ddc1952bc8028f8679330efbaf555096074ae751aee99af2012ac3992dde86a73357332c64069380f375ea0113bebac0b1e33374d5549f83197964183a3100459810195d4f1e3297a337d79f33eafc17c7b1dea79f922029ddfe15605d65b19b74be77bfc7fbb93e3fd641c59bfb553baef793fcac4177aa44af500cda9e3ca57927d46015dcf405015dc5fef2fc253b81466be3d3127c8f20da8d8f50244197f8ac0f3f1a968bf6a2f9b0c9dc2e6719cca6fd4ff10fffc57e5dea7cf)
(br 159
(pk 8 25 0x8eb6ddc12b2cec8bf4e8e89c0611c4e3701f2b13ad81f822ffd4fcd4aeff12568e0d635dec71183a1f6ebad14625a4088eff07298be03bbf90272f929b21f7973884ecbf5c0e130fe2c16d1e0bbd15f4d7e316c6b83221dea422eb131b550356dd4baca9136737c62dac89019f1b346c3705fca8c19b9ce9c065f0c63a4762c23431e3b8d51efaa1658b6063fe1329bc904de523c472fa9ddcb622f8cdd573fc9f019059af28b193c91cf61fa3cca6a2e0bbb93db474be20f2a94607159feeb1123965f42e136b1044d534eefcf)
(br 171
(pk 1 0 0x41)
(br 160
(pk 8 26 0x9f775f87e15d9d9e24efe3ca6aa2049f50b9c4267c3c74db04e0e8987b44fa88e94f731c633d0894f2fc042ba79688e65a85eae5910771ce4e7e1d77d9772da3d7c3dc783acf33c0bfb53772f3daa70bbe31593c059f87cf6b304d30b3c7bcb1d61f827cf00feb926984443ef3b99370fb3cb43bc53e7c3abe5cd3e3220eab1e8934f7a813fabb8f87aaff9eaaa351911eee19cf1688865bba4d7c22f3bb8ecd6fc1e8993e4f0fdea3bf8c942b04c480f1044b3de30081392cfc127a1919623df657c47c8ee72c568367bd4b9b2d425f92be8040a099eaa91c9e5f07)
(pk 8 26 0x7b529a804665b4c8ec812130e5a86127c243b2bff9e3ff8ac4ff903832be0fdfe35e70899ff181831190533c63944f0fc06f20727f74f20fd6e084113188950864188985ea52628419931af963de76340a1f91c0e7f93c761bb97bb9533715526470ca64cb4dc77e61dfcc7ca132c311d4ff593c8f8a3ce68330ed630e63cb4747747298bff5f18b4475ad053c2cbfc1d9c1f2272df1ae31c6a1419dc42d96370fc4279c74d9144a6c8ffa6e3d03b0c1931359e54c5f171cb13bf027f1b960ba38e301e6ca6e366b1217cc7e84a72c5ddf3c0f83f7e177976581c7bf8c39ff5ee65187e420ee0928cb1b8779ef317ea32a8643f6e9af43e5f5ba84ef313164d97e0dd4a32da1de6278fa4dba777397c6eba99f1d8fa7)))))
(pk 9 35 0x61d16458f8b4245b9550a18b69504cf45c1909b9c7f96c73d87e4f8b82e428e8a917cf32c196b695071645d08d631c399e934187cf6cd16e558c61c4d0d1d5087c42a6bf79196128c9d9e476eb0c94c2f1271617a2e786bcfcb22d3e548ed6c2b0fcf6bf79211d1ca9cf42659467ffc626e694a6179cb634540e78987ce5ad9cbe704e642b1932c3f3df0ea135d387b108c62d14d7f4a77d4f01f1a8b413634dea443cb4ca08269f8b0c65418a4a6eb01e7b4097ede5b978cea4e8d9cd05871339735a573c4ff38ea8ea84cb1dce841f247a793a3e0fa9c5b9ca315917f4ff1164fa042e178644ca69b94665bee78f59c12f231ca39c83677916a9d0cb71618e788f1f2128df412ae45f59ec316b4ab2fa8d41395ef056311094612993d99f024123b9ef8da99f7e2618a7cddfa65826ff2fce2e714fddea5b367d0379541fb8850b064ed3aa10fc59ef1567eb928ea659fea749f08d66a2247855bc9b63a28b7526b3cfa8c60c822e3d2cd3c1fed4058c6a5a2c8b4637e1dc5822d4ac298898daa28ffa18d6e34ddea765e73c5f8c63c76dfd663d3fc9ee115b386fed1))))))
(br 186
(br 146
(pk 8 28 0x62ef0c48bc98c9f0ac6a7731738ee3267a98be06dd3afcbe8eeb63bb2f17c6247dde456d2b96073afbd2a017ff9978eeced35fe7be98d4245471119e64763880ebc771afdecca16f7082ac56ef8613d8d58d045a256e987f2b31a8d4b6c73730e6abe57ab8b686bf37b74834f59bcb29edf59621cdcc453e718d0b9e038b6c6f2fbee26f06e72344af5f87e0eb54c8eaeb2eb748eee2393dec6b377d2d8473d93c8d51aff23512b311dac5a0e3a66cbffdbfe6b0b8ac322990d457ec9cc243f364cba96a35470ac84bf3f6a4d669bb386992f3b886bcb6d4d6b3634119cd48e82254294cc662298f9d71afb8eb9118c2d578c81cba21c24be75da66b4a8ba88bebcb0e25cf8b)
(br 158
(pk 9 28 0x3513c3e5093cde776ff5afdcb6b793c8e6898954e776327ca91c5ffe27c4da433efac9be7fc67dd0b843370dd04676abf24dacb6530c98c4a75c355f9dda471b8cb8e1847fcf8d371c63fe3b1d4eb498e226673d943cb4f86aee3b792ab25e8e72c4a3fe59338eeb44f1cdbf3f697ed63d9a81d6323b2dbb5e698adf4f65fc99d71da1acc2552f25b4ddea82a7226f8fc580381d4a3a31b5328cb6ad354bdccbc6b625334d9c8b63af0cbda81ca6f7410520c6356df911a97ee6f7bd6888e6fbbbd4569ba0dbb2cf97bbbcef09a9cd6f7365a7d625ba1b8b22e096a6f02e251275caa8aa26a0bd5cdead41c322d04057e5488fe8254763804769e18e37836ebeb9cded35f916514e44237e173b9bc64fa379140d88ef83653523516f2e741530d5527b5149bcdfa9cdea12ca2c13476331)
(br 166
(br 160
(pk 8 27 0xf2eaf130f85d053233c2d5d461c4dacc399d45ee679ea1609d7bd454223f5ba83d130f99c67bf417bc293761ddcfd77a8c505eee5d086715591cd07478750a9cd8a5e5caacce59e5f22933cd3af471870f8992b5eaea09b59dce5f42be25ee1dbfb96b10f977398ae9521cbf09a087edf16614ecaf515757a98d9e676736d8c6098fafc629316965ee6ff95894c442e471ba2c98d4b38d75e793c8ffad3842abd479621dd0e1fb7fcb867abe14854fe5887008ae0476fd736caa38abaadd59cca6d411dbe073135381daf485b9ac6670a94c8edfc52261f5512bacdbbcb48a7cbaba9ac76d294e630e263bfd7ad)
(pk 9 30 0xc731a17dcacee8c2b195956554a3a85077c8d9fa2140cd58c03038085383c1639759105bcba319c73006568ebdc3fc3b773ccf65e32e7d686b9561d5d5d0e38d321b997a4c766a5956a16bc07a118d7c2b8635a3aef3dccbddf2a039ad52591d808f38e5604f3dde764b61f8edead343853556912099b0b2842ffcab6c3e1abe94f3ccf7e23a15d7c506e43856c6ad3970a4aaf8882b65e6bde56ac9f44454dff2617eb8c530a75008fc2d847ec298c4385eaccad2b2f97eb20b44c5209f5d526a96bd3cb81b975aa16ff98f2a772551cbf0e8c6aa1186f200cac7531b4aaeb870c53c1e4dd8a446fa09b1b2b1d309bfe9572f0a0c70276582e15bfe2f439626ca5785551cb13339ad71b285c3f4f6da68272e557a9aafcef9e931505787169f454c7fae0561b9cd61f63bcb0e5f8e66d805645f8a80cdb6940200caaf988ce5310e477a96ccbce58eaee4f17f7c3137e0959ce73c127968560e3b8887d8c3131b7831a9411b865ed6073b805e7dcf7afa7))
(pk 7 27 0x567d3dd8dac4a531c43f057ee2e5b128edac1afadf1e98d1dba5f0a87a7bd39100fcbcc03ef3533afd0cf73e9108a6e774308ab58f96ea842b27b599b5e4a87c26bf019abdf84de3ac5a790727d5ad2815de2be7352bec4f24483f482c6759ab9da30f6f9f73dd374cbe8ed5e73b1c2c45636785dc7407ee65e5b7445df2a0cfd63bf22263778ad1))))
(br 192
(br 135
(br 146
(pk 9 34 0x61c21cd34dc03e8cabef8fd359afcee4ddba3f7330ed473efb467dccaeddad8512b0a1f239756f6ce68dccf7f9e5d8749a79a64f9f9a61adcd1a734c65da24abae28d755fd23b1524f23a4c3e7b77ab43726884ff0138987821934a543e75cff352f864763891cf6822e26e0089eadb9a184aeb3853fd050215744e6e92e864423be8711af68a31e4fd4c2e7b48d20fbc9a22121f23865079c8fca791e5dd34f675c3727bbc577da3b69be95b0a79a21da98b50223913186527724780e63269d90fa15bfa3d8721c71743b2c9ba14447621239ed95ce93e119d050af23be788fce3bb528ae90a3ee11d86594d93e549ce2e224a91e152626e792ac6a2ca30e438171790644040a5756d843b45241e0b691cf9b6ca85a651d2172b0a345249cd4c4dda8ee4387c77caef9fc7801ca6351eb4473ba0d5c772ba0d450ad319f7)
(br 172
(pk 4 5 0x47cf2a14420cb19d7)
(br 158
(pk 7 30 0x1059c6a726694d23541e4b3540902073924eb48fce6c8841b8ac42572fd3553de1cbc8939d7e5a77911dd7f940177a085d3221655694fe93c25bebfc5608df9ae932caac63fdec10e9a4f3cb1b790b299d8c6f232739bdde3b75c5494f497e03a9f79de44f62d319d7651de382fee37a7c7d279dca675d94760e1937d1)
(br 166
(br 124
(pk 8 25 0xe0f409e5c24a511a6116ca9e3173fa6c83131309e90ecc67f9573bc7c4413df9678e7d2bc08371e9e408b58ec6b4c8d417d4731a8273ef2e46a052a0b44e7b18752dd4db86dd1ffda6e75fa5c28637974c21f2ab5fb750445238c3ae1d1d10e1ea5ea3a21f83c49cb4131eb1ab7149b44c32a36e9614477d4f130fa95d3431c6d631e8918c7c7fb22f852ba04441688791485cff4718d3c47f5513b8bd2047a077909c77c701c7c139333c0f478266c7775c134d4bd390da8573575743afc9aa90ebea5fd130e8e9531af8699ac2afc3e252f43d179dc6743fa33aff9c03c4ead7a872ae5f134985fe7aa787a7a373c1475a6a9197f24f3518c4c5c3d75c853bd159)
(br 94
(pk 6 18 0x63b988d3f31fcd3747c9e9f9befc131cc632790e33d4f1c4165a2fd3407912fe0c078677122942c6cde8298485e58732ec78266f098121ab8fa13367d3ea0b865747)
(br 84
(pk 8 26 0x2784c26c2d326cb4d5d4379533e0964208995acdc1e6294d60b20cbd28de5dbb0a1f6ab86e82eb842d35e615ce75c16bed2990aeb98d5466e7c822abf286539a3caa7a28614e4f2eba1142dba393ae5184c029f975ea735bf026faf90de4d973afc7a4fa21c8ee3e0e7e4bae73ae0f9e98e9e5f17f24d4ab753750bd4eea91ce71c2c86114930c797ec6428f8634b1ac325ea942ceeef6c8e7a9308187e90a725faf8a9f2533ca616ec8ecf50ef94574df42f1c27fbffe456539bea4cc531edd31de57e774c263a398fea429c8e60f9bbbf3d655529e105c2c8efaf53643706f0c2389fe5f360b3f37149ce3e391cf87d3097c5c31c73798549df4861865f6eafcff2373)
(pk 8 21 0x25b3df4ae8a36c4ec70ad8c6f1ba6de73cd40dd315689dc0dfa1ddf60b7507bb6e95cdb158b71d14f31e36dae1c77159b7be351f5bf1edd11b99dcae9fc3164562d97b8d0452df5d1a9b2172c8874fb2fa7fb75264bceef23e3e9c66a3e90f872ca849fb6c06f9571f7c974a37970bb96a18a1f11f1c017da6323db57c829e14ceefa5f4aae6f2e1387279736354df81336bf20f9ce4854990cc3c790d46d33ba172a4aaf9de53fa42caacce853d071e7964a66c369e476fc4dc440ad31594f0fce6fbd5449eb7573afea469e7b9c4c5fbe9b630f824bed317dbd44eb88f9e7d635f803f3ddccf3d24cc69e61d9e67966147a51974dbed81))))
(pk 7 24 0xb217efc0e0b9b428ed9ca65591a3d16d101448eeaa75c515969f7b2a086c27dc1331cdbf72b144d945661819bf0ee04bf9cc152985cee363e3ae37425172d055c9bb78a98333efd8e2d3b87cde8293268884f9)))))
(br 165
(br 171
(pk 7 21 0x35efc6b88e9b1d0c23e65fbb229a8ccbcd22961b1de6659fff423bf81ffd8f2a82cac6339d97a3cd81922be114f9d70a9065281dbf91a6f67a089f2951e7ffc09fed2e741bf0de389ecbc367a4196a295e8f75c4b5f3917eb686066fc886d4dbe6f2352a6319b37639ced335c22f69a57d9f660b99c5ed35f845b1bf5)
(br 99
(pk 8 21 0xa60063ee4aa009ba84e4f3cb2f204cbc9e6adb6390404f35e81d2f509ca33aeb92e4db65352588ca3569971f8a4fd76785ef37b92cd5c2f532f2d374d8ee36f320cad8c073481c06fc47b3f74eb9a94cc6557b48f196bf38d7c37f90bdbb29ab53db42dbe775f93cd91b65b30e2321cdfa418ba00fd0ceeb4a75c32f373a91b1e16e6f660bc348503a3f14904b48f367843680af8b6c66b8ba795f0be0fbfb0e65954270c9065a518ee28cee549ac1afc139c66c0ed26f5cae71e73abd3e16c339)
(pk 9 29 0x6c636e66b885c6df8389b65a97439879bb7c0d549abcb86476df6523efce5bbbd4eb91e9f023bbed32dfa3deedf10ef2fa4d502533ae397a9dc32379e2be7e223365e264e499c69aa7d5a2fe3ccbc54af2d2fd95eafadf116f0d9e4f2cbf1a7a003538d32f0aacdc27779afd8cbf2fcbf853523e0e92ce546deee13759e9bb966a428bd020eeff84d7187853ae7b4324f32f5698d1e3f2b7ccb31109c7fcff36ccd0c98c548365e946c8d71b3d86be78886b8cbefc7adf3d8d8ff390cbf1a8ebcb8646bb53ae3f34a238e32f1ce54173c30d76eab477ca7b357bdc8aca95ca08d70d63c46fc2a47e916fdcbf41fa3babd1a418da99a4d46de659bbae58c3644bf8df4ae153891ae7693fe234776365e34b1b7882cd63afc7ff7cdd18c6b956ca75cf6be99791ab313eb9a16a9169c9bc7e20bb98dceca31913d05)))
(br 175
(br 166
(pk 9 29 0x63421c6ef1483aa84ebec9439ea450dd532a177346da051c5365e34c1ce4071cb7dea1ca39b0fc83038cbc335bff0b151d1daa4272edde79932b0fdf686cd4816c84d8b0477dd31f058cbee6f9f23d071a930fde5a5c3905065332f0d90eef31d69140e09e06fcf2ef151873b9c8b5baf21514c25e51e8f6f76ad419fd98635c419ef2aa66f25e2ea385c471b47ab5cedf0b9588e632fb1e0b74825712415180ed8eb48716df8a309f21fda389791505d141ac73195d2abf41bb8247a8f8606bbc7712f3ea3ed0da2e1ce6cdd1b4a38c05a60f29a6ef2e7354a8373fe820befc3bb7b61f640fee65d45a0fd875f92f4173e0fdcd3e82aad1f8ff81cff739cd1c9af970ee4c5ff7a0cd29ff4787fa60373638d670a35d1e537923ceabf18da8247fcbf6c118e7e1bd32179c1fac8e527cb20cd53763a3cda356320cc6bffa3d2fe18e31bf8c47537831e834c7418f7e9ab7f7386e088cc712b37bb4d1c65e86ef2b01d4624fcfa91)
(pk 8 30 0xe7c9461926b7b294c5d4ff408f5f5cb0bbd5f3e950aab5a5113188fbe14c79f07b4e7ca39cf85e9511697dc65e3f3cc99ea299cf79ffe3bbe9953e437ff92871566a658c3b29c907e5f414525297ceba3c7a7ff95677318650a6d5a2394cee6698ca57bc0857f3e15778572ad2d79ee0e49f03f94347beb771445f3e154abd5bead69527ba374eef26b1419ef0a826de822ea7fb9d5af9f69526dfbf104c617096e86526f265fbee65e8abf43339dcd46cd7))
(pk 8 25 0x17f7282f2e72f8d9cb1ffba659fe15363b857c93c5b5e219975e3d4987eb993f1351a6e14627ce43ef1463d450b88eee75c2a8f7d8273d086c3afe56d329b85c471b01651f38becbdfee3b2519dde4eb8549e65b9636931f0a3ef2bc972615413b2408fc2727efce4429b5fb788a112b8818b7e4faf22fb9d70fbc83f150df79de57dfdc826de724f98d5a320ffdc8edcecaef1b3afc2df10df41f5b09051687644be42c5c1e82f2c26530ed3cf8efde45f8a17d43a7b6135fbce1c8aeb9423d3dd6c76e7379abbc85771bdd727ae45bf28fa465ae693599260e5cf39e5d70fbbc6322e16f86f7bb4d488672d31edf13dee65a3deab9285eacbca1476fbc8931c101339239b6932c59f76f98dc26fc39940e9f56958d7))))
(br 204
(br 146
(pk 9 40 0xa92bda9ecbe3b2db1c2b630ae4c3f27847b91db744f8154a3dffee876ff94df53712f85774997c7602d42f2ef8da61706ae49f24ec4a6face2eac3bc8766c44673d9c44ae713e1f42ae62549a54d42e6bf78b2146c2e0b8dd093c76675c9ff13e1ff930ba3ccbc3f3cbb57438874287c6cf6b93fefce71b34e6e4f31d98f62e4f716d46e0da385eb129bea55baf2190f92aa95986574ae2bafafcc67f9a7ce005ced32b87c2e6b4aa162cd7dc47e1c2e38864a6f2f73193c3e232665e258257a6943946bc26f7786eb51dc17391a537b972056ecf627f098cd3363d9a95836e69111ae165e26f048df8c9969888ff9dad904a9f7fa5fc31af78eb7345b8106acc566743111b299affb9c4a7fb75e46b7e39a6a2b7b7d8337d10e742ba1d3dbef698accea949a3da9266a57113192f8b0875f19d3e1905e54173b99e09ee85fd2147c47fbe520a2cecf727c772b65338ecd90af7129de9a3f11e3716f6354997d1e1f74393eca7b1b3cd41450bc6e239ddac7d5fb3bfb5deca7b43318d8dd41ae95c8358e9afc56636a2da21aa6f443ecaef3bcff4d498df0846f0935ce365f6f31)
(br 158
(pk 9 32 0x4fb75376b42cff11caca663016223fe24cf6478425864cf90890e016136fd0b3597f954326f719d2fe7285e647b31ac454202ccf4e2bdee14094339695153ec94deab115bf5df5374989beec71d894776b279aafcc650e5821cb7814e0a3476a165df6ed0685739f7dc82c962ea7b3192fef1ddbe5099d1d7b318f77eefe5838bb8e6b3bffcebf7739fb22d02bbd05522d94dee77235a8d58dea6fa239c248e17759ddf565e6254286e9934dade4bfca70843cca85ec6a28c37ef8650cdc389aba37b11096e9b6553b27fac44a1927bd5f4ee171dea77ef34c9ade61642ea477e59d63b7ab1cee6b653a34c92f3dbcc1132d37b72f7f69b279fa9d1a7e1b88afdcb4dd424d1edae9c7ffbdb79de19354f6ce7cef4b3da9c02858ef04f3f4fff3b37b38336a474c934fbe58ca104a39ddc250d3be98fdc632350e898838efa140e57bba3a1ddf93cb16a51252d904af675319c29b398a89acdf5b411c9ddf7d47759111a9264ac647054a7ee31fb4d655af49a0b9dbe2eaf50e4d5048e23ac85c77fa3fe19b438b526b16fb39b658808d4ec6b1dbb23ad1a3ff446f9ae4c946a446b7e278b)
(br 110
(br 165
(br 169
(pk 4 10 0x20865370ba1532252a729ac9f11)
(br 143
(pk 6 15 0x20835145f36570d9891506ce054fcfb5e47a2c6d3c17ce2ef8e7d65e028ce36aa253fc1cdff27d4191)
(pk 9 32 0x1947363c020ab741ac7826fe078336c7ed3b23731c647fba6ecf7ff839b6437bf9a882f7c3bf9f0771e6a6cc1907963f23d5c0e7049407791ed3d7ecaf71cd3625af3cc2e478e689fac4a7fcbf034cdeb19107ad7e5b7d41a94ff1a62a822b2ba1665e3ffabc4a7fb7f25e537d6fb3c82debde1d9dc6c83f551844af3d4a535831128fac51fcf9733b87f0441224a096ec955aac55ea576ec79fe1147b7d063341e5f98d868f0bc9ec715bbcb48b7a95dbecf12b1d7e86fa533d50588cd18e3294aadfc8f4585ebde4f25b1417b96626529d96084e054a519946ddeb1c608bcd6b3760dcd457b8e5cd9a9fe35ef146da1b7b0c4957c42dcc82e5b9af8d16e742ce5ceeca253f64ef793b03f13946197cf9b18871afcfceb000f5bb956e64b77c791f3f2fbdd0cf53119d523b2ff90d95f47a7e3b365c63b2242d146cb9f92f6c767f93cbe235e6782a7667b51ecd6e6778399ef186d64370b1121d79c67bbc9ea778601d5f2cb64d952d399ac863b63bcb7ca6ef12c2c771f8975e22a34691e3753386ebc76a0f7f6bbdbe33d48efea7aa9a18b444628305)))
(br 171
(pk 6 18 0x52a6a1afd9e26c13dd97882d9d1d20848886e31429cbabcd81ba6af9bf267b0da791d18e51d90685ea6f)
(br 169
(pk 5 16 0x29d371c5730abe37a93e72e25657386e85215355e6b)
(br 159
(pk 7 27 0x1564c948d7710e597c6519fe35c117350bffd71b7d37829a1dcd901659c3be3831d9310df7793c724c7e50a7c823e7c6371afe83f49a2dd6f6147422e12e507e1482930fd0adf653fccbca30b80bcf39c643bc593595a802937e31cfa8cee4ddd91d9b8d0b050642d32d33542c58d5f1937cb93e1f3746594d851b972ca9cd0e765f1864ff1c55225429350b1baf)
(br 161
(pk 7 24 0x1fe4f90c21251b4dad9cf28d1a8fc0a471c573cf7d02a4d7e38be325e17097c29d1a6e172587ed6993b31639702c85679d8f472f27e142e02cec8ec321aeec3279467f8e2f63d8ff3b0dcd74e3d928f3674dc7fc9f1286e170fc444f931dbcc2cc3b3d0a9a1e9a9ed0ba1287280af587f0a3dee9468a38c0a226c97ce5d95421b9b)
(pk 9 32 0x1327c6368e0a8e90b1fb4c71a4d7e1f128db37e19886c888e82312b87e640fc0f591de5bd85d37738ef4249b58f6cbc6bcf1ffe02dec18bdef9061641992e305208dc314f3585c6c311f509dd3bd451942ee2d758c609f1a38ff8f52683699f18f53c43a64b31f0bd3bcb8ee18dfbd482ca71f27c2ed3499d8b9fc79e0bb0e5f1c49f8e871f30a89a930bf38e7dace5d9cd50a1da85f1815a61f3da4526ffc74c9cdac1c69df49e1774e6914c12f8d9d6930dbb8ff91d15ea9bb9dbfb97870ee1422554ca15cbc6fcc2fd49718eee6f2e9148278ea1453a149f077fd37215a927be362fb6cf2ec3b4df51eda7b6bf6f8ecc3afbe3cf04e1ddf506277c6735877971dbc83a9f93e4704e3b936ff2f2ea04bedfc0e023da15bf97fcd9c33c28b46622a11c526858546ad65d01e339d8d9b6014fc7e137cf6caa57ec3be31142de638b9793d7187c997b0ee140a79c10fdd91cf939a0aa50b5c6f8ce742f7c6a76e5ea70f8e20e3cf7e4f258b03b2db742ef62fd37451690c7c8ed38241fff4ca0c2ece7c61754f38ce93cf33c3e4a42c6e23b9dace7dff2a7cc3b1b234e67c75ea72e85351965))))))
(pk 8 27 0x3c9aebccf7d0ae84ee1f41f708cc8f749a9f3ec42b3ad1f7cf741e71c45511152bf846a5791dd0f5e5bee158b39c2f7ef33c824614de0f1f5bcf3d0add1c43f4c9aac4f6f73600ae3cf2d846be7b2b81b7e54535e03ef99725b1fac9e3ba1c502bbc5b6a2b056c4153d3bfe8d4b62b1eb19e4b66a4418e0b57595d0b7c6223f12a8d0b1013da352aca33f23f5c040f041fa614fc016a1b3d159e4abd7ee0ab7d1))))
(br 146
(br 160
(pk 8 24 0x23a7ba7c4f7d05d6bceb8ecec8e35179710b5e99ebaa1474afaea7b86487089d7d27531bcb128fa51830ea8e41530c8aa0163208c66ed7b5e58740e7fae8eb96855167bd877d2dd7d112da3c0382c27b5419baf63dfeb9a64c41fc617b7b6691e7c67470da7c5ebf2c944751820dfebfbe3405f491deed7a8320feb81d7bacc42a95f8d98c03f18029e7ba9cc77192bae0b27c4abb7339a21ceb8db5e8bab7fc0a092ff9348e3ffd327567a7c477b10b05a0c815d8f6d2a23601fd713c3ab9a93aea130ae864bb0bd3779601b986d5d7dcdd38bed18d6967b399f266ebd8f675ce23d9b2bd1c38c1063368fb9b3ceba1433ee7ffa7f0e39a2ac811e6bf7446fff0bca633cdcc6f723e1d045741528044ba5)
(pk 8 26 0xd6d23d8d49ad7a9923c2997a85cb0d5976732c98ec3d934d4ba3b33b7ed3aff5d95cb156253fda73d275e656933d984d7c64710e3b654bc354998e93df78f6de08f3a8fbe3d21bb4a73e7f8648eb9ac388476e5abcf66c57269bc7636eb8b9abab0e36fd7f7509acf6253fc766f4999dcb8218eea7b52ba0bcafc31735de7b650eabaf78f579974c6ac6221da0fd01d6a389cd7b974a1dcb657d33bc9ecd8cf9b894027b74a72dfe349d9a9878e93721cf68941cd42c1b510ad443e91aaddccff1a60fd076755dc68366a8d4dc5a226f7da075f49e6365e4c8dbaf447b9fed30163feb998c4ac386e833dbf5f3d2665ea11d99dcb378d9eed69f))
(br 122
(pk 8 28 0x1baa30a8e5c75332667577b37daf69c7a01650493e6bee04aaa69ee4a41690a37b12ca25aea3db78a3593481d130a1e57ae1d40891313ee5f789a0744d9e6cf24f3dd786e1462af2ebc6c43a15dfe67253079f461cd8d0bc0a47298ea1d0537951dcc4a6669378955f0c4721cb6429e5074b1a21cd7a078a69f392ec1f0133fce7e6ee94c633fdccff23cfbe933f96af3c9ecdb84cfef1df9ec624d55dfe644d2a72d93e859bddee10fb96af1b1ed884f89faf679b7a8b4af34b19dd63e5cb0cefc2a79588ef5ef55696cf3f42bba26e77356fa3a36726f1e88dded2057d2dac42b0c3d1f925a1fd56b74a30bccf72dba7ae17a9bcd48855f2f75694c9e7922332df5d1)
(br 110
(br 96
(pk 7 22 0x57334498eae225b169b40792d3f1249a88bc03c14bf061a743db05acd2b88e342bdf9a8d8366782cd57bcd44f6a1ed92c10ecd15ea3bfc68dbaac0bba16afcdd22cf57b1c43e0b0b4a652b1cda03e19bfe5280f09330ab17fc7cfd39defd8d43fa2191e4cb653a94d42945e6cebc09de811f)
(br 216
(br 88
(pk 6 18 0x8d4a4d3081d53fd6a315646b1c0a1792ca1fa669dee66ab1bca3eb53b05eff9e774beccfebcc6c78544a57)
(br 90
(pk 8 32 0x908d3ab295eee09865725b1a418cd556350e83ee6590144d3b1a2ffa85ea6a66afd94ee8327ddea25728d7a8c8305e470596cdfc46bbee87a35afcf22cde6727dde5951151730e81e17fe040d50e015dfcf194af2e0f12228129cc078747750e5b054ea5960bd5606ebdbe78cdb37feb941eaea723b7f75c0e82a8322470999c3e1c5dcb67ebb3cf6b4cff6426f466bd25edf2cb2a08933d45466f03aa3dec164bdff1bf89968dfd022a326ab23a0c179468a813b866880edcebca2dd5781502399439457ea14b2bc2b9e09b55814754755e529b12caa8b1661f7c5137e1dd78f)
(br 34
(pk 5 15 0xb5541d36b463d1d468d5c47875545b222aa5c082b8e40a870aa1d23157cb7f0eaa3)
(pk 9 30 0x2099a3d3b8340a20c35187496c729db602ee8ab7ff50799ea750e09ef9a4ab7e02fd14eaaaff8962a8e6a23d6fb1cdbc69be0798775c9f9acb2312874f86d6fa081e2ff94abff94384d66dd2a922928dba5b2d11dfc6e9660a835079b58efbdb9f92c127a3758d9f93c8efbdb74523d57fd79f2949f2bdd73caa96df4828b8f00fdfc7cf80f068758d4794aa1f3cf85524fba399b66d6f80f6fe4fafb23204fcfbbc8e192ac9feab05a1d19c8c226cf01e59a723afb250ec69d4bec9f181e3abbc32ca8fe8719c368527c4bffc43128e2d911284b1d13fea6a20ebc192257fd0978e8d9cfd77b8b1b18889bddefa4f218fafc48745b06fd5675cef3a3d21d28712429d75922c64d5636d29ba84334e03b067733526573d93d9c132ab83c59d2f31ae7926cec69d419a22fc8a1848f6b6832d151a55c8e0cc30f9bc6d94d1abd450b77906f627b1af9fdd2bc25f3e0a498656c4720c623244a723a6e6a6703c0fb5779ec94869f9f9041342d9cf1a4cf6745344e8a42a50e3aab8277e7b4826a8b25164978da4d167b4f63e383ceac39b6051dc62ef1cd26cf19289ed275e33df645f659a868e9b603cc39d5d78f81))))
(br 60
(br 240
(pk 8 21 0x1d84d37379ee6ccec381326d3bdd370a9aa843f731d71ba25cca311743afcd75e6f8afee3af45e5ccea78115f023af4e4a2a895a6178cde43edfca3ce653ae6a14dcb29fa3c269ac15f9290e6512ba1dffe6aa95cc2667479bc62a31d04b267463661e3cfb5e5c85f750847fb98c74ca82eb9e6e65fd78468e941a72787c7aca698e8d676f53529c4ca71537ea4a767135bcf9f1b9a54e6f31209b1efcc258f515d)
(br 264
(pk 8 21 0x2bfb8f4de8eabc323b1dc8527c44984dd1134abffe7ba8c36f3ea5387c6d0d7ef2f3378995e7b8953ae63ae2a0101e237919b7f28db632fb9d7a13cb3d0d9cceca3a7bbaeef5f8d75f2613e42c9f6b19fbbcd7eca1f378d863de4789f3744f550935bf84a9caa0c899e8d466f19c10b4eb95d1fbe6995dee12011e84df3e076bd4f03d67ffabc6b26abcde6dbcc4c2f4b2366883332086e6a3671ace8d0c371773c78d277e35c2c6c6b1f174ebc123bde30f030a11a2214ce1350bf5d1d20e7336a9e04a1c02335cdb7a4538ba3a1336c4b39a614a3759f6889d923a85ef34bae42a7ca13b8d8979891da767fb9ee3ae1d3dcda690a75c177a4c75e3a4d0c6e675b5b3d7f1e3dca7e58e837d5f87dde8f338def94e827daeb3ae853588b78d6931b79146cf5e27)
(pk 8 28 0xeb8eb8b8c4c4ba1d32811ed1312bf27b0ef2e7469f3439eeee50c7443d387b313da51bdd0b6735cceb9dcd64a098cbd4cfca6a10e133620fb8c7bc75c76134743bfbf95f9d1a18d827dfa4370c4370686f27789d7e5f8988ea3fd0eb9b77b2ad911d727cfff0997ed6d29ba85ee374e40e736367e285d733cdc783705429b8c59e75dffe99696f3dc9abf4dcd51e134342c6ddf5e1aa7c6bea0abdcd4d97e371d17f7361ceba0c782b5227d1f3f08d3d1)))
(br 82
(pk 8 25 0x53fb8e2f314fef167646d9cdcbcb99ad16813ed7ab29d97b04dbc128175c09358c5534e1569de6313b378045a364d672e74482f2a375dd6af35408f9fb99ed8b10e53c7bd594de692cfb8bf2a9ddef4ed35d5de34dcd4f4404c4ea1a712b7caacaf53577f2f1730953e9268963ace667b29bd1d16427ee2ad16733aed7a75a7e0275a3aa30b77e0eb1d0c778b7b84de40c279252bd95d7135308eeaac169fa053ffae094a3a71b40b4a859cd4393fdfc47d38d94fcbddea2cf156813ae0b44e0793e4d15)
(br 184
(pk 6 16 0x15d94b61103aa7122728d7aecf6579014ecae5fc08742347ac8113168048782c16f900cfcaf796ea8a18c5eaca137d2d888a39fa613c928ae0174522d55)
(br 88
(pk 3 6 0x986e68f12a7ed215)
(br 48
(br 124
(pk 7 21 0xbd7ba4c7a253e89bca89ed52397898d262a78e9d934bae6f29cebc582f6889c59d5616d96889c86452640f790c37efaf2c704e244b1d34c16ab3d5ee36eb821e058d36d426685e776904baec701e1d71326a34ffae338f647d133bbd9edffada6e64d0631ef72bb7f3aebf0c8443a175111bc968315f9dccd11be89cb668de58ed56dfcebe0b)
(pk 9 35 0xb998e5791d47419d8747b02764aaca257ded93477b9bc96c4827c6896c7517ab295caaf244691e91d5e252ac097fc2631aee2f40c220d0e04dab9a61046a7f2a25a79c16010054fbf8a701095183b8d7fae6d111b41874d7a85b296c7775c021fd24d77b1a7b40eafde61f35e8876abe5edfc1392973473f5f0584ca751cfc23aa3cbc2ffe95cd3f57e1c5520bccd903162adfa4c37434e3ff8abaacec8f6636e64a1f0ab4e079471e3b83e55653d44ca3146ae6eb6cecc7abc8a0eabcdb09a3b1657efe20d75474d7aef6575c0203fac815cf3985aa7474eb80f6e85ebeca043ded9738b35e8d5638875d7475dc77fa0943bbfb05843ad9d6024fd46ce6e5efb45ce88043eeb09b1a8279f73389bc0b4a0bcafdd6afc3c297e75c78ee2a5fda9b9a885e62334666a7f878f57b5594a7b49a13364b008958e86378f83e0782751a854380799e75e7e3bd78efcbc75f399031d0c57e17b74b6447707502539b03080f6738f29faca319))
(pk 7 27 0xf57318775facfd79f8272d37aa49a75a04b29fd79029f81ee5e810eafc8e9b35e946550999c813179ba2972f75b7fa723b1e75b9a34b5e8eeeb8d84c5475c2a8e88d120417bd60c216a7efa4b6395705b399d682fa07604970a04e4596aa9a34fd7e5194a4b673474b6fa866d9d61ac701e735038d0a3a73c8a78f8227146f687df502af6730121407804afeb50a87205bfa61))))))))
(br 135
(pk 8 33 0xf503c2e9335acc26f0ac3f2d30bf5ceba9d27e5d66138732ac8fdd0bd10bb9cfc314c2a61e8700f57122957df073822ba8e6a732e91e12b13bbe94d26634fd16f5509ad5285bf5d1d14e9e045f65b6a73323d2642f43e50b482d26ef36d05faea72e83e8584aa67e3cb383e6e2c7d85631989807b63ae368213914b2bfc50ea74750a43863aea9fb2aa51e85a2c0467a3a4c49b6fc9d722c9b8f83fee86f2a29365359d78f11e2e1ffa4784d4f0440c7ef99eff3cb91f020139ace6797f2a14fd4fd0e04d4b3c873a875c7cdff85517923b1609c1217dd4e4a1647d05a6a17eb9fe35930de507cd54ed367a0fdc6b7e40a162cf5f24447bed48db3c44d611ca254119e9c6bde4cfeb9d70873aea742a5e0afb8d689628f4f3a295314dfe516355)
(pk 8 27 0x1bef557aa5951d08b59abdc2ad9bcb9a896150b31e8493862a96df7743b361f36c7973b3587627f73217cb6bd35a3a992cb386fdcdf2dbdc3e6b47927ba46a096967024993cb3df3399d735c133fdcf2e8e67fa867476a375dc7d5c9b81bbe471b410f8981f367a3549d792290e6f2e2be4d2f428bab1904d476af2384deabf221065a7524d5e8f09e34f56fd398d5a0249876d4d935b9613411f6a5e7f642a49ee804e8dbf692c58ce5912abd0b6536d0c3e366af709bfc86cf10e4bcd9548af7bbb99e2c3b99e144b05944a8eb97be3338b74d059e9b85e27c7a1b1c2a57651d974a65196c02d431dfbdc43a14eca16b31ea1bcbeb1d373ae35d29105ad59feb441ad185ef)))))))))
(br 96
(br 174
(br 146
(pk 7 22 0xfa2b19a3aad599a94cb3470c967d60ce534f387667476e425b1f08cba6187be1b13dc885694b3c97de32e7be30cbac9e949b0db7bcc0c8eba9694069b8b58e8a825df936ef5f93d290326f840173bdd8e6b654177acdd6dd798ccd57de267b1d1)
(br 158
(pk 8 29 0x793d885372389be97fc32401adbca67dc49c9ad38729243e9e09bbc1f2d4b0b65a3b1cb749649df85c22376537a187c42589ef6fa571d9c91dad59b2bbdba23f0b4a569153966bb7912f16a3fe6cacc2ef21f2c8e26f3d8ab36cd697a811d896ad7929a4f7eca5dbbc1c385ede22c552f6f69fb258dfa6e350bfb977251d01864b21ff473dc85ce6f7788ef77d47b6b3112edad8ce1384dfe2478670bc45a1f2ed9c79127c9107fdc4c559b6d2be87794134f3dda8f6ce5fc305696f8a5eb4a9bbdac6a1e8159996389464bdf58cb227daca79322aee091d16fdcf7ab0b69e2d7d432cc13223927ccbbf3381c65f78bbf71fb635551)
(br 110
(br 152
(pk 8 35 0xa633ccf73eb349fa67968a6cee72fdbc2df2792dbdcdead6ea19135c3bac3e72c96eb359f73cbf75d39272202b78efe4226f02c31dc8f5a56a1bec5105958c9f4c3fb9aae337a2b3c7af107eeead79758933c73ef8c3e054ca17f505e26ba45307102b22566a956ac456c735f76eb49b4ce8af10c87c8b9e23431eeb21ba0b7420fcf3cd0c87c595f49770f7e87af7991c46e897b1e3f312d4c13df8f65b6f1703217b986e7b29cef9e1e999ab39afc064fa3a93260ca0f78ee2b9dc2e5a9b826c4072b0b56c5bef7d37bac329e4509c6c713d85c429f8fda54f983f4cfb81c679b031affb43705ceef49e5)
(pk 9 28 0x9ef33597c27c5770bb299d523893ee74c9ac775f8e8660e5c45a072fc5396446751d12cd94be331bd2693b33de2f310b9636e7416ac7f0c93e174715c3ac533e22b37d0910fb90cb603f77b71d39a12ee7ba393e51b528945a5dc8ea649f3da163b278845a6d621fa0e732cd1d2d86ecacf3535c990d739217d521bf8ded73842c3a4fb85ae5c7f27bc48395e66502735b7d1e9b21f94d0b3625e7a0d113c77a2d4c3dcc177d6517c7f1b28e8bcc17cf2ac9399f7d7c6178ac64fa5b221c5242e6aa93975cde4a24594367f10b9c8f0ce58053bd23f9479d52413642ef39b8859c4f9317d0c7f1fb21fbb9aa0ca40cd232bb81a9c715c63eeb2fc8e99c5617e781cbe1243fa930da985aa7473cf39ac38908717b11fdcf35fa89ac2eb6064251d445fd136d47b2f5df4b63b3cd36210cbca783899f0e17d047fce23da21c53e1f9ac1fe7328838a294bad7e1fa6553e7e5c516b72dab73e9090ec5c5f1c432d4477b3ea3b9e4746b196784fb8d64c3d92ee7596c7fc72c7e996acd5d11085de68272ecf3577005bb8c97ae4a3b9c4d2eb86433970349e5129caa71f6d89ef3516788e867b10b3cd54a190f944b527de3cd11b6f))
(pk 9 30 0x7c66ffa368f9ec749ca41a631569fb75cef7018b4ce3377bc43f6be3016669e57ff12ef11b35f92cd43fecf0b9ac466a23947dcf2cfc98c0a172d898c6f27d67493511a23b8f9c2fa2f99e1bb48ccb6ca6c5fe149f93519dc2a6112b19cd462b70a0b19c29e228bbf7e13527967734a9b65ccac70aeced9ed32416cc622fa352d15a18f6884a0bad94d89ece7119dac63387dc6eacf5f94a1270e54528ad8253c57e21c5c2ef249b6f1ac59b1917c4ac24be7892ba4be0235cfcf29570e941f709c26a45fa446da5844ecfb9e679ab845c4b61c4966bf244f32f9eb12a3645042e4f63441ece6b993e69796e1788f3c231a79eff59e17923858df4a670f965278f42d6d9599fd7bf817e7c985b924f37f78982efa7d632cc8964fa6d02052d93c0b964b5871b7bb3dfdbe30dfc41ecb46c37f1e121d1a7b17986322f1384b5f49f5a19))))
(br 180
(br 146
(pk 8 29 0xb920c9e6c426b499ec5d8847f40f0bac0bbd9ab7437708ac2b635f9c3620ddc26c1b8ff87e6b0b88710fd2fee493235e18d3c6c7c0be935799ec4b9ee72cc4529299ec6b5e3d9588fd7de6f0f6632ec63bf36173558bacf2ce38c4a951185e6b35bf2ec374ddf18c7de173d8ad635ef108d36a621be9b14daca4632a9aac5a42e178b4277592d7c44129c5063b75a7e7b16ac5e4ef588969ebf78e34633fa044b5f112ef840fde75238ddebf35177a44b9e18afddedf448305fe8ac3e256782e2b6a3577f7)
(br 172
(pk 5 12 0x2b5378a1be95a8e5b63423e4bf23b2c213f839a277ef14187fb1239965dbcb189e2103)
(br 72
(pk 5 15 0x28a54d3874fd5b6231639758de56626eb1fccb129d68e5528af9dc3f)
(br 158
(pk 8 28 0x1c9e60cd5bbd5e41a78968e2615911c8809f9c1d0442673dbdd2f5d61ff225b1898ad0755175963f8720dd1e041cbbc4514a68312c0827e4f66a55156f131b14996388fe5d5b2fc44bff24703b14bc4473186115d8637b4c97f5ef11c4b6658fe57f9b112d6621295de728a6b3397456ad1889894761ca7889ec5bf735789e2c65fbc4442f5e83c68c6f7fd218c6622b598895472d32dbeafde58d0f97638e951)
(br 159
(pk 7 23 0x1ce2178a54961f5c6efb32284cd5c177ae30f9b39f7ca978bcbabcd6858db1c3e956d9beba01b7cbb3f37d7641172a68872591b6a2f8de290278d62904e04cb358fe82152ecba3f03e26b30b9faf44cf1f84e61517562936cba5daa8a9f3d607c4c941f1b1100fc5d6832998c2a5dad)
(br 169
(pk 7 20 0x1bf52bbb17d5f9b3387c5fd5a187e6b37cb9f38075203b5a16671fda4e472e85b9c7f75a1a6427719e494df550e8ce6b40333c4c5c1f93e0342c4ab30b8dbd86c735e31a72eb4a40e2eaad0191cbb4f51)
(br 110
(pk 9 28 0x1641c413bf12568354a8bbe94bca167b1115aee353b1b04cad3bbfaf0a696af09c4f053970e22e1644fbc4a2b44d295785dde0512f9740838bf4f1e8f70ee627afc76578b50b4a4d87c27032bd960b66d4529bc4559960fbe13c4c6ebcaf861b9488e347f09e09579c6a42e13d2c841385894d63f88e1cf15780e66b1334df8128c56338296826bd7337facbf93430b86eb43e22260925358fe8d0244c130711b31e35edf5f025ab04fe32fa52658ffbfce1c4771db56532d9b42caf258eefcc6d83ce7c46f581bbbaa4b66a7b15c322bad62be7991a21d93e5cf9d0442b330e139b099cd1d1ef8b33a3c3b9dbfe65ae6438ec9fc4a1f947bcadebcf0ab07e3dd78850b09de5c71363f9cfa196da63bd83d291105c26379e0dd7f7827be166266c7f4736cbe821ffa0dfc6c3bc4fd714b025f72d73590f87e13e9)
(pk 7 28 0x6677d2592f6c71ae0f08a51ed80f199734a80f397198c3d89cba0c3e6ce206130e3f383fcb945f5622253c520d8ab9a61cb6397b113844f8dbeee0e5159a0c5592cdfd8c662382cdd8c3aeec456230388969f43f0c255e21c77fb98b2fb57c9e534339af2eba0b35f378d9f8b15d8bb6f97413f971769e6c3f81104e24a796fb1d66811105fc4d68e1b2bc0cce6a22a2aa43ad))))))))
(br 172
(pk 7 28 0x4c88e370a7297d36867ba2b3789de8e11eb67e32cc4ad4a438d1635a98d11b935cf3779a864448e7b53f39abe1ae37ce1ae2e4d74a5cd5162973c09ce47593c77cde39723fb9f18877438ac7a127348e936f9bdee7f0fc0c4a4d539add6b1)
(br 192
(br 146
(pk 8 21 0xa659bbe94320bdd1c17e733c88ee3214c5c33e22efbc0bf8d783f94929253f48e9e264ef5f945d8642ec5445bb7b84e6dfd03f1d4db4a4dae80ce99291760283f4d81fae8bc948b8037e7107f3f37432d487373c9549fa4e9cd7e88f1772fe88ee9eb3188888fdeca4b837903b1afa2e87e2a94a19dca6470e2446b9e67d98c4d9d73bd95343111e7f320cd3f444e6b4c3e79f884ebf51b9)
(br 110
(br 152
(pk 8 28 0xd5871af26e5279aacc9e38cf672e8eaa443024fae6b21c5cd01c4e31a59aff1147f497a13b2a293e81f2e167c43729b293c5c3e2a60b2b790442fa170cab502f10dda6930facc965fac9a8de1f7b33dc877ad3cc93061815986c1cf145c687c38b78eebe2c9e80c3720a1b11279352656a06bd722bc9fe25a21f83cc6b965c83a055a6a5b0291cee3d30e6f9c820dc10bad87d263bd7befb81782414f7977c61b8bf2db95eb87c4f21df748f777356438898df27b357c1e138ee2ef13ea051c7b59bc9682e6623ab2f31932c9e7893dcbdc6c5a4b23a60f7977def06cf1770dde49faf0f9e22e211e9bc81d2b33c53c9af7778fc65cf3566736858b5e43e650ca4d52b981c2f7e0bbcba782e370c4fef1644be777a1be8649fb931)
(pk 9 26 0x2f15fe23f94c56eb815ee515b109461f027c4a65196f4995e3ba15808f4ad298256e5e944cea532af8ce15d78cbc8423bca75e9487e6c21656a1f1ecfee706ebce21564493b9172629a513d28ad8323d450fc24db2b9ce9a09af69f30cfab94a5e6158879efc44b3c87f56662693b2e464cfaf778fba4d95eef7b9abc8cd8ef1679e9de09599b5f3c43d0c9b16b1d3c3360b48ec2e93109edde6f1c43f4a56d1ccf32d023f9a4e7d59ec6c713da3f8045b5f6538d0f3cb5fd85eca9903d1796e8cca2b657f113de28e05e049e24817da90d87c3ff8829ab2c8e203e916d7c17a920449028e27349995265f678f175d45ce368581465f42fee430fc62059499438cdbc534e70c8b2cf0fcf685a4c24229199561f02e5585ec769f7029343ffd27944d941679d9a6a4a21f4367e501399db9c7fa231a27114855b9a56e93c8308558fcca3e15606109d0596ff07b77310896fa7b1d84e107b7e66a1c58d519261f84ec69adcc5138dd71d7355910d46b981652211fbcf2395275f4995f40bee4ca169a28c57db1b09cc2f198438b71c59122126843e5f1af77))
(pk 8 32 0x4704e26622b2cb9c33cce996eef8160d0c82a61f28cee230b3062bbbf9088a8eeb659317f6220d49dbf8e2c6afcda5d2ccc391cc427cab4df0c70e4388ebb258bf317717f743ee0f43fa08f7ae4b1198a7e0d33560f63946dd2ec3e77433516bc4b653171ed1d443aa85a472b1653f49062b20effcc239bc4f8343f12ecee951b7910e7dcfaf0f2155a7fe57eeebe235981462810a98cd49e2b1129bbf4d10fd29)))
(br 146
(pk 7 23 0x1f554a71d0cbdcc6fac16db39a6599ce7e879e63bb2c715d06e89fc72c87009ed416784a52bb055363bf2634984889dc540ad13575f78761d7e95de25375cc6bca695e4f18a39448ede3c53f18aeae6c388855cb4a748db3d894f9598c5e257f5b3bddcb0d86336254a68cfcf6936c4cf7c69f)
(br 82
(pk 4 7 0x33f3de2a2f2c68fece25)
(br 72
(pk 2 1 0x3c9b)
(br 159
(pk 6 24 0x1dfae163bd986adbc9b4a62622ad696733af043711c339e4752c73ff4171f1dda832faaf26b29b1bead350d16cdabcda22cf63a29151fc46d8b66e8ac4e58a4bb)
(br 92
(pk 4 7 0x23a598110ed5b96f2eef67)
(br 110
(br 152
(pk 8 28 0x1e25933448260acd710cbcbba4cbf518af0c31faf627cde9cd4a71a69e6b1aecc7b71bcbbe356a6e6a17fe2b22141176f863f59c99ca1f07cdf12fa6c21d274e5724dacfda646bd5b96f649e0b414dcce09c386d329b97ed682f2ec3d487b930ba6e74636233694d15f4cf5a3b109a87d97ccd2372fc6be64f0fffd3e37b0486ebf3694d15f45cf3cb5e57877a739af26adf7b7d650fa69f427dec655e44823cd4abc444934b61bbea65bc127077df1ac9355e4bd5a6fef)
(pk 9 24 0xa233cdf2c771393ec6877a767844d8e62611b0e75e3b8d8b4470586e1e1f2b48e87de6f0b74813891b1685a320cc34fc0227c4221ebd0f6717f9e432293130d7b533c45e526afb1144de73017dfd39baf2d30bd79d729f7c9ecaef2894618ff90d9c62511ba089f29239a7e4b2356ac6af62d993610fffd9f3c3e517d27864d6ca253aeef3f6ce69957b7dbcd5a8b29ad044a75de5c6f48f2ce40e99312941209b0b51dd5d107a719b91d592524a6e6ce47705a7e81038d7fc682d4afa91ed1caf1215a6eae7c5ba478d799e4c0949e9cf03b4a6bde673e512d679f04f04978773f37c49c5025960ba7776d9be746411893e0b6fc4cd5ffc46b37d434c86e3abb8374b58bcbbd9a8f6de35cf65209629eaf361ecee1b8859e66a4e6759abe9c9eca37e43eef4d))
(pk 4 12 0x3fb28c43ece6a5b78a8c335a0a4c5a25)))))))))))
(br 90
(br 182
(pk 0 0 0x0)
(br 174
(br 146
(pk 8 32 0x1dc8f6599f2a1f1692c24318232cfed950c9e39e1f0fd5ab15f88d064f6b4993ed48fd59ac7f4188ddcf6c725be311ed6d57eb129bc93d26120ce7ace3a696491de13dd3f6ed260723ae587dab795cc794c764758a4acdc24f5faec8f70911af38d6ce24dcf7904da52f303cd9bb4a315f9f1bb27ec8d8d1a5b863ce12218afc19e62a53d5a4b0cb54a5662367235043b5ff906f6205dc5298bc966d25c2952b8ec9e0d1770670f95b19c5cf32d3dc46e136817c7c188bc9c37fba1a99d66371eb149cf33dee234dbbc625744310373656e79a8199eb87af02b377b760dce178f23d6c29c1835e784ad920b9cd2ba218a387c24ef0c67d16f)
(br 158
(br 112
(pk 8 32 0x831f86147526e874588377474b672c8a1a2c3e77e87430a2c02570dd27238260cbf1f0fea3810e465622b7b1dc84b8d98de770fa783e218a085dc3e6f6724f90329e8af8c2426f2d588bc42e6fdd1253e308ee6f9b84546bb8aca35392f6e88b57ce15c26d794771592f10a9ca14732f89e3c2d5a3bee1bb1dcb44159eca28b77108cbdc59e1095f95506aea07491677ed4088ebbf39639cc6b51b5356473d88526f7099cbb85428ef78d45505fab11d46ee211edf7249d8a3a76577c1)
(pk 8 24 0x41837ef33bc4d6925d9069f266f13d6cef189bd14a3b179657bafc67458f8325123771881cde1ba7e6b130a1133795a3a9cf324f2774f7a93b5a15aeccb07e3ad296c93ab51a926e775691c6649969467214ce73789a7c7f5750350ffeb89c4d0f8ebdd4eef0db8ea9d659453d4a4dac3b8b22ead11b294d3a3f8728e26ef2dac79654b2c4704fce290e5cb569e6c4a6ef356297a96c8f24ce7ab19c6247d28906e26ef7779a1c762729ac865a54747f32f84390918b9dbb6941fdd239e30c51e5339f78ac23c18acfb54c41dfb7925ba47e134a4737b858e82ca51a857f8a4475d97e824fb9d0692ad15dc2178ad4ec44927efdc28ea16f14dc56e718b29bd47c9e2475b7a91))
(br 169
(pk 7 22 0x9b3c13a911a1e3c5044c24cb391336721bf53b25da843ee19227c199e560244fc5c2232791eb409478da1e67958e6c5714091cfe679e4e48b9c5564dc9e23b8c8ff570962448ee76b04d7e3f83b569d4a4195f3bcc4ef5b)
(br 110
(br 152
(pk 8 24 0x19de61928cdd508b9dd3706e27fc6a936798ea72ea1589a1e082e3e793b8c46f9ce5a851d1bce61b7c6b34dc7535b9c3e225f19c917dfae878ec3f3392de492422207f501e7c83ea6e30dde6f57928dbf69af4e5d4e323303a0a485f3ccfca549ad6251b9c371167865253e32c50ef145c66ce6f17932fc61f3688d66065dd7c4562cf27d07ee04a7bdc360bcea3251a486ddc51a4d9ebf4f82e2e2330f2781cfdbdd2f51e1b771df9f960cd894e9306f55920c31bfef)
(br 171
(pk 6 16 0x1f1bd5047a0767bdced7ef342dce799b3da4c421b1da4a16214a5a9cb86e0c791c3ea109)
(br 62
(pk 8 24 0xfb561916a4d3dcb7396d9e1745a489ed47af27885e191e38b39bb8cea36517c5fb528dce6b0b96e3d95059e1b8a2d6391e23e0d9efd9039886d07c8f45f09cca13ee9e706f25288cce67acf770eed59ea758a48ee76234da5d102ece4f4a40ed5bc9cf7e310f8da4b2d08d477468ec5f4b490f9ec4241e788d363ba8de492d5ca46a8b8272e848f03b9709f52b515e47a28f3c6dea8e11afab5370bc2747a0a2bb82ff46cf05ed40ea8de26d4194c5f1b4b1dd1e518656d162d9a95ec419a70a31747f7)
(pk 8 32 0x5128c1831a39e37cf416925f430945accf9ec4279a95c1ee76ab0ba0860f339e771a4d637e0bd08674f0b8900e19bf3dc586cb6835f84b506d62cb278847533efd846c510689a9ed5266914d81542836594a4723ad7aad57503a4bc4ae12ee209d86232a11d525ce6a777a8f8a7bf4581202629259bbb9d62a11b7891632aa1dc7f78a664e4f264d883c320bcab9ccbf573558e514e8100b55dfa28ea777ab29aa48491d467399dea210bbe3350653cf6278fa5e81cf55fa2a0cd4ae25af9eace4505ebeee1b7a95c0577ad3d46d0b54a8c6a5b67a4815f6cda8622832feed10923f2c570bbe320fc4a6192d8ae5b09108d81c45428e650f8659e17b3f7))))
(pk 8 21 0x1c2f1358f45159187cb5605ea6446aae7b8f862320dd3c15e2c7ad90645e7c98b4f2f712461679e9946dc26a098c88c7a09bc98a2d262bab524899e377e478923fd447898da8a789e8ad5888356f7436174ea8864cb6ac13670dfa8a6f16a679ab7448ce74ed599692ef5135bf24d3cb67b84cf765a2c671782625ab77a48266c9f1f04f53d5a8d826fd4e515b0a716191f114dfbf38bb28c138628e7864dbbc13f705eb69f)))))
(br 186
(br 158
(pk 8 28 0x8e1301c5ab2266b471249fb95804310ac4ea445a38c55c131f1aa8d44f52b51c889e2989d8b294edf54f8b74de56df95a6f4995c5a6d51655fc311dea671ecc5449e1584f4c3eca5737affc88e9214fbc89bc5a6b78a8a85e47ad6a8d3997ab0b5ead588ad82225e49edf5fb2f012d5d4a087d7e6c884b66ab3e7653aef132d17709f4965e932ca04d6bb3dcee738999c64091ac9f17776386a57064bc817ffb75ec4f8dcf14f042832b8b3681ff472b41a291a187b77f278e98d688f713531aca795de239113dbc45899977e495d9e5248e22cbc073f2262177996f7b1af)
(pk 8 24 0x713cf082b7e8279cf67318838f936e2c155d23a0759b56153aecf70a8afeb59445a8d6a78ee3f0c3e781c9ece3d70fa0b297d1d357091d7633f3945290fb3c62bf0ffbc31226787ede3bad820dad788d687fee205377bd79463d3b93dbe5bf34cb0ef727cbedfc432ff9552d9a98d22077e55454153b9ed119ef3532b0a725be4f3bd69ee7be7a38cfaf15b25e64f2b1319d425b73a0b78ddbf5787cde15090dc264715885bef7a711deed645042eecf7a96c3edf539aaa8adde4f37ca597838ab5dda562973b84bb79113783fa232b1))
(br 146
(pk 8 27 0x2196cbb0fde61fa164f88cdc507f62851087cd566ef086ce5d8e24f88c27cac46d665b70df9e45de2512da794426b4e173bbd14af65e4428afd9fcbbcaf678cd669973a527bb1112f96c6e0c2791a6c2b5b49acc42548b9ec379e5f8b3849eee8245a15de5f79709c3e6e7472899dbc0567b2ed1ddccbebdcee159a896d7eef499e362d588dc823d7bbd9ed45fa20adab2ff7)
(br 158
(br 65
(pk 8 26 0x3a323c8589c1d59a7be5be73d4ec55732dfcd3f2738f2fcfaba9155c9926efaf3bc77e5bd95a3dab5dcb6270ef13792eefc882fe21cfcb2c8997647411dc58d33bbbd18571bceac9f278bab9dba2345299558f7cba22b356af598894ddfee0e6bda91e82a90adab38b6dd79e12ccb34f57a2b7c45ee2323cefe4e5ee12788cac2e78d1dc7aa5eae593eb63c95b6c51878a487a504d5ebb13de54d542250e3f95e9f04fba199d4413f2f5b1)
(pk 9 25 0x9f067891c9b893b3bd6c6b141dbdf937ff71752c45cf1289dbb9e8dce3e3b89d1639c4da64f58a8885dfcb2a5e258aa49e5b1c9648e76efdf396e720b0bcbb70859cf3ee1137e8f3dbddde6ae1455988bd476fd96c7a891d847bf563b9ab84cef7f10444a98ac5694389b113c24cfe437fc44e8e3b99e8a581d091cd0934dbf029bbdc737c824e2513383a1672e70bcabf0eef28efda40a897519f971e3ca595ac5547990c3a7ab3be169baa4d4427353202c276fbc52647339abaf70a2de4aa7ae72dab0fe2bbbbf6515bfab17504c8bc4b6f220b389dfea42ff5cad138acf5c6e88ead45ed2a5dece6a79e123c179eb8ad7e1cbb966b620b8305ea6038085293e3da1c5a79225daa9ce43a2ef796ad2c2957e5f9ebaa84ce5c5882f9c79223d719a7e2d56f08f6761dbdcce6a2ab4392ebc22bb3da56efee6e34d599c2cf57ce4fb9799c71394dc13b17a8ecd4568b09de27b2ac1))
(br 110
(br 152
(pk 9 31 0x336f9ec1cde38e153e5f50966b2f8caacd433a974627f7ed1d1c084f9b0f8fc746416adf193f370dc7a72e5f336e61eceef6afe162131abf23b58a61b471e88d77050ed52212fae67115259d5955629b8e6c7884476b5ccb9f925a4d3c6f0ee0ef282e8d4254aca4c426b02f380a7bf31cfcb5087e36cf3dc58a66695d147186e858ecee734d583a04426a5979fa81fc093e6b2fbd5633233f7fd42f37da3db7cd6a9739a1c42814cb97a4c76014793e1f8cc993d8df7e533c5fb265df564b1327ec7e27214de93108edce4b678eedf7467ed04d4a7f18a67ff216c4df678cd0623457388b6a2eb41b50aa603a787d0cd84f9b9b89f8d5cc422cd486fe323d2cbe22cf7a8dedf7bef1ed678e2e779964ce2e1191de42466039671ea60291105d6a166fb5a04771f9022e7bf7137333b9f5cf65925b96138ea550fc41ac85e27efcb8e65628c26f2c5ed3c9b8b9e57e228a5d092cee97e27effc087b4f2c9c4176ff8e2a337537f3af)
(br 112
(pk 8 25 0x99df2d94cdabf2b86c36b3ee389978519b6a7be7ae62da0d0d7e8b67bfb42c5f9935889ecec53459ddceef1eae6ce0da662c995f3d967d42a9b4f356833c63f88a1638ae23b5081504d67b20ddc9e67f119c5c41ca4f71721eea29b5370cdd19337f5e0fef11d1c17aaccbe6cf6de78c18896d9e7db4b24e6dd2fb7cce41fc653a8a4cbc3b77a52e742cf7668a45fa8d7ee7db25a2acddcb345362792d9e5197dba5453beef7b95d14cbcf5671ba90549e77456e97c5f5694ca3df4686c774f3d0f51566f577b7d1)
(pk 9 28 0x145dce2df7bb1aef408b43b99d68ea51330ba8b9cae7bae75a3f6765f0ab55bbbbd03ab6783333bcead442a9630e1d518adaf21746524328d1c3db5e4f9470a084761ad116f6ce2f694d789f519bf0a1be705e65dddecfdfc0077f42bb85502c387147139e50c3d7a36273bb2436f04f214dc49a8daaa41dabe8e7b7ddd621237cdfd29ad3b0cd2ca3678f277444f3d049fc3db31d4d86f9c3d9b51ef253042bcedfaeb34dc9682e7772bd461396d1c79f2e775893caeaf002ebc7f7c66dbe463a89ffae2c68c328d990d44ce2e16cd8b7bfde1b59a0b7f471ddadce8d08ddf57b799ea3ee3c9b4a5deaf06f569ef8ce8cb23da75a15d08ea59eee231de1d1d5b969b8177727b5108891c3e823513efc7ae123f91d04e7cd8a3cb413d15e9481e8aa90d6c6a7b368fe22f236a32896fbc2a8fe8477e71aa87dca23b21a8c3f03955ceef27a8614518896d42f7571ecb8a78db9ce8ca31de8828d3a2decbc011b3c9d95ddea1f53c8d0eb1397af7a9d967a6587508e5f7fc3b2e83871933979fc44be558b)))
(pk 7 23 0xaa569588bcdab3dddc22b609b78a77e0fdc3e447d79fb6ad3cf7279c5ebe5ab72c5ff99f976c72f9e62bdcd5eaef23d3c5f5b159149ea61ed51e34447a21b3fc85e6aef7b97c9e8a223d2bcbe8aee5fa8d54bf22bb94eb44f5f8462ab47bbf855f26b2f88b7d1)))))))
(br 198
(pk 6 23 0x17e1f1eb2bbcdf62671b2c4055a5319946bf4ff3c7a92e87d253b5962bb0c962cf45a8407ee39fe10b66304ab7c2f55f97fe43ffd19cf596c43f8c9f74ba1d1745e6774a42647)
(br 84
(br 180
(br 146
(pk 9 30 0x33c770aa6cee213d9c504f79d45598ef72bff233115dd8c6719c7612cff2fe61d929a835afb90b9ede52978a84b9fa4ef9accaf59b38766cb37358a4068e3ba8ea8472b5cc085b771bcf4337b4def44424b0ac5dba6d3d95262f10a98c210ba387d7a12a94a8a257980e08fa8f6667a8f78eef39d275aafa14837d4f0d9e576251df728ec694a4b19b554c50a08974bccdb6aa15733f08d3a36cbb77bdd9e311e68c4044a46acc562eb6fd13da855968eebe31a5862a6298a907e21439b6a6f1865cb497c2eb3a3460509f1430afe8bf666f2cc626cd2bb1d1c5a3d695a7d56af5cc62d6957b6530bccf87c245f517787d7e12af47b605dfd66568ab47128070a439f95aaa2ad0a75722b2213ab9f7746774298c06174c856cf018566cba93abb13b16520309ecde6a9d29d10dd8a6d052a251d9edde9f96dee33d8cdedda7572f7432d9135c68996dbf3755a94884d43e122ea10bb9ec8e9e0aba67b1ba25c915eb9a5b6772ea7ecf12bcfcb2f)
(br 122
(br 186
(pk 7 23 0x33f235b188cba5177054457c632b7b857c88cf68baa88ad0cd7a134cb1ca6aa15642db7e67b87c2a4a79bdd9608e3885a6e588d32f279a37218de5552936c669f3e8c78e6f3388d46b4691f51794f1dc7acd1d18ade6228e7dbf)
(br 222
(pk 9 28 0x1e5f52a866abfaf1753b25f00806937d2b2bc726a6f2513fcce0f9f8af034dda6a13556b1cce1f5fa08b8ce7daf552c929c69f19dc421fc46592fab43e2ea47793617137397ec74339f1687fbcc705ce5e7dc17738729e6f3273e5842827b0fb9cd5ee4ad2d0e030837f7579fb157c9117ff43f8b4aa01d32f94c551fce4859115b1deeef17d6c3d3db786cd27b0c552fc4f363d15830b9deeee1b5f88bc92a3373e8621c553f9eb87222d45f69473aaabc777d2d9a94cdb48af83cb23fb1b149513c01bf3b250cde4d4b622253795b0caad2fdd131c82ef10aa4f659738f9d911afc25f21deadcb238c644d56e5888acba85bdcec8efe4e4dd115ddc803d2f28f2f88954cb27c7f0cc5c550610ffe659635464535349b410afbcd2a30d97df5261294aa9a644d2de15f5)
(pk 9 31 0x17506c82e14e5d718d958571a6709fa368b8cc2ebea635dc24de32ea9e3ed416ecc89b8d975949cbd5a8afd4239d2634118518d4c02671d837e802866dee85532775fe34204acdfa8cc7a9754f2164c9d19df1a231c72917c5f48444cd20d95e35fb39686d295a213e3d295794cb6dd7a9b622bf3950873e8aaf367b01a6e216795c265dbd445044521cc285d5ea3b279df49743e5f34c3c6eaded3e82299486e893c2e5f2ef93dc9eaf5f8d48a72134288bd505ce6f4dcd23e214453e5de63fb97f1aa1251f4933ee3b74cf93e65958887b75672861f4463d0c453e422bbc684dc86c56175ff989490af5747a51c1cefd9c89e24b6339ebb3ca611bef9bf095cec777bd456dfdcb7714af0ab2edf8997244bb2f88fa2b93cf570cb92b4aa847b47edcf84c9ead4aae6e9cc7510e765ea853612fb9ee5c95b9cbb2fa84ce363e05deafd97504b4652b2218d9750ac6cdbc6bcc8ecf5fbcbd4bf1b11a25f19a52a3)))
(br 110
(br 66
(pk 9 31 0x48e5c2e8569475799de27d830ec9c62c77d13b2ad6933ae9cbcac1703747378c5161733bbfebe687de545b6217e8acba4a284fe7d473495894cfbe258b68ed425b6bc8a9e37e2e8c43e670758ebf6ea1496ad419e3442a5a7db92143fe73bc8fe129edbc4760617511e97cab028b2fb44a7d45a13491c55d79177c0511a2915a7e85a8edb3ca84a3162c128a6fd6a0d44379e41fab328df952d5807a6e575dc6b6a9079c42671a5de2ce73891744de7b3ca2f3dde6937ea1e8db6a8f56dfd0f4ef4863442236e89aba4a57a9b1ac774254f8abc0ad11184a2a85f5677e06d157eef37887c16b9eff89479b45a77c11488ba42296f9a4d88522937abdcbcaa735e2bf851fdaf4f8dbe7b512a889a67f5ce2e3c12871f3be73532211d86e859c4e8d6681029b51e2212cdcbe3b0dd0b35eab4f6734cf1672e07e2f55cbc37eaa2dab1705c0cd56fac8cfb1de5f5c3b20b85038fbba3110191d82cb2d5ef016bc57e0b1a83baa2cc1a6e677971c4d53b1cd4f89f72e57f7907565f81a2ee4d59b13)
(br 174
(pk 8 21 0xa13b97ef23d7be9349b3d5bc3cafbbd1006f34437ea569a8daf8a3ab76467bc9b778fff189be9474b145ddee4a3d749a4dc78773578c023d3da16f1108feb9ab4714f349fb8b0fd81dc8f1c7b3ec713fc4b6bf7ba288c1d568ade4cf3dbba2c77388f42613d3d9b00aa8bfff2cfa4f8126e813a8b2d63b73893aab78abe61f1cf031616796d0e15796775693cf5ccf7646627928de81f53d57cad409ecaa4f9d9b913)
(br 210
(pk 9 25 0xecaacf104cd87d421baf79dffdc1e455f5f943cb3ccea474795ff3b222f97a87d8e50b583bf28e365ce3d2939711d2697a80cf6677c6df098859ee7512e96cbea1d5a167b4130334c780f7b9ec454401f536174db4df9e2476e856bca194c083e0ae915c283e687388fae7ecfb41d418ad3f15d7e1f6ac4749ebcb7d638e2ad636e43c7a444623f7de1dfab3dce3bfb8ee8ea211ebdbedd2dafc2612f51d94be4d59c47ef1a5fc78d31e7a17fabaf51f137c3edd30af10dafd899a4c485223f6fae694f175ecfbe674e67117efdd13578d7a9b4c20cd3c71ef15795f425f4c2030b6c78c7b9717fd58d09cc4c22639715bf66ac3d69855c9a1c26b751cb8e689a3f9674e7148f73a528e766ffe5c91cb6fa938da851ebd7074f5cd2d587b1e1399ab1334d0a4e8a061c160f123bebeac2732ac2af96d27da50cfc5bbf2847c5af532c2b025084ce3aacf713cf9f1bc899477dceef0fbf61d503a48e51f53caf827aac72e7125)
(br 54
(pk 8 27 0x39a1edf3507c080ccb5cc0c2b9397551ebc78ef8ee9cc8f2a9c477f21399fb205b6f5063b9ab984e681d58f5c5606be15604ab0056d598ac687ad2fdfb1fb72e984d5954eead3ebfb86e409eb8fdae6399e5ea175f17339a986e44c09bbcbfab793505554a23f62290349c4c3ea6ac4e608a7a731566de0b0737cbc5eabe114efe47c59ba261130ad022614b8f04c7b82c7ae23e0545ab4f2fa28beeef50b42a0ea7e93f911e36f157a2d72e6bd4eef206160b56ba731c4ab006eef2224fdfcd5b6f961563d52ef23d3d7ef2c167725)
(pk 9 23 0xd595e8e2bd3093ddc77b92bcac775509855a6df1acc9e2616f3eb9cbb9198ddad499f5f9797c4c4c2dffc86f13f510a659b0f6e9d5827c455af3c6e47ae011d63d16692bc0d167c7bfe1be179615f92bc8cd5b48edf5170b0adee84d209a1572a2d25fd7a2f2cf669825cf89abf22f9eba2c7f1d1d09561dc7bdb216d0e4faba9ac079a6e7ab32d291fd6eadff2ff978f5cfb5167b09ae81695636c4b330abf61567ae5d00af95ff1f7975a78c7b63b9759e7df6c5a15626f51eb8043ed1399eb1ed9defe3346da5b9789417fa8b48e5d7974a4aff826020ea3ded1de2c361d19b26e2653df3dc5c6ac5ebc138b1884bd5a3e8827ea4f4c26fe4b3ba1edaa95e6af57d778fe5489a2c7665b9c0372790fff1b4ccb25a8a3dea3b84777af20aba9b1aef86d9c37ea934a51eba0e625e5e57fcb984c2296fe3f8e5ded7dd560fbcdc8fd97226153519846b315ab47a5fb47f7973daee09efe6d807fd1eb807ea16f55be38fe586fe27cb23ee467fc4f2e8d1daa8308737961b9aa4d2972f42d5e0df986e8b1d1e79f3a313278cd72229328c7b7f04fe9535e5f3ca39abd7966da6123caacb33cfae8777ecaa8f0991dbf92b4382ad1e984e5efe9336d291e8f7f7892bb271)))))
(pk 9 33 0x1163129b542712bc49d3566acc4ed144625789e35e8e45b18678b096ebe87d8ed52b31a862ceac8e2ea73516f1450ef54d52516574514580e298f1a9e2dd6981afc886f89e2c22f757bc516996fa98a693d56e9526abf11f7f7f1e35eee7c6ef36afd270adec7baf2be2c7b7d769b9c2d6ac270304e4b9fb1a3c4cc680cd398ac36621f4e95d266fa97ba8418a5282930fd4aab016175159876ce3a3992947a9b0d98c5f24cd78db150ec14d6ad37ceec6189b663ef1de2dae694bca841add37f48845a9e5be8b2cb54dff8d04862e1dd4af342b668b2cf2b61966cd3bbe8bbe403508e2efdfd5f271f533e55b14458a99b8e3eb81466d53439e6bd5f5734e99a3be0cee52a2b1c1a469fb42a6f814278b0d98b6c1531e52f266a0be8ac0584e1c404f54a98827b3b8a3af80615fe59eee31095fbbcd4c673749f5ea6ccef1098cea600c787d68e3d8a514462d4ea0da54f2cd765c911b62a8155))))
(br 174
(br 110
(br 50
(pk 8 24 0x18863a5ee2f9e51c71539549f45bb81d964c54e6b42d046df2ddca62344f8cf2e58ee89b18e8e0d4994a6d3533bc88e2e7a511da9d16a14f0b344fd944d85fc4830ecab43c767d4466d56b7456fb723cbb88bdc967b80744c52977a4ccb5ce53dc6c72f053737bc4b8daca9b9368d64472e9f34388b491c7fc3eef378cc42b9be342e85e272e3b1b2ff2f05d95eb9e35d38f3cb23ab4da7659f160b9269ecbe6029f42b7d7c6e7ca65b6e9a93c12da2585edd3bd3d666d1d537159e37c70635e799e445b5fbecc8d6f56785c6e5cbdfc4473cbb875e7cb27c275913)
(br 98
(pk 7 27 0x132eecf00bcc470318b9cce794da22f13c774cd11d6ccbe4d37e8311c665a697bd98a1ca6dde6f458eef2ca82ef37804cdf51f45dea5b3788d15babf419fb14ef717770c4f794da3bf90aceeca0e9a1dcbd4e5913898d46c762d01bcb965297999cdef5099c419883c7191af26dbb9bc0a223bfa96d0f77d1)
(br 74
(pk 8 23 0x8d1a687d4967ec6de2a39cd94a53e69e8db330bc0a5509ddcf55311742ef5b2ffe4f65b30b6e7de23d37814ae5293deab9598fe8e7a9107f77007491c8a114779a1fe840be8faa4c878e3949e2016539a659cb99ee41395818562ac77937a8ee96bf378ee242bcf057157fe29f8cce5d4b979f5c76d68b3973b27d351b7b972ee4fac8948bf1bcc0609f3ddf065b126eefa33378e7f4b3cb64f295ea8e6782ecab91b6399f06ee5b01d99eacab9548f8b6f122265f973de3d7be89de26659dd16a720cf6365289f66577782be7c12279fd1c5509cdb00b2bc4efee7b90622fa4b28742c2eb31b36f49bcf6010fe2732d4ea2621290b13650fecb34b5bccf5a227c59940d7200d39ab0280c25ee367b57200d3abfe04f437f163c366ebd44d7e1f6d)
(pk 8 29 0x1dcddfa59128e68da777ff0944e9cb99893e1ac4d4e36f118b57ee22b2f29abef378774794b1444763177845e6d1055bb84c8fe4d5973172cc98a2d0e87a0df57328f97f5144e873f99d0b27c8eef10a1e360dc4fcb99ee5cb8affeaa3b33707e452797e7037130fb7a4cf2f292b60819d3984fa1cfe2b0942dab0f819f69a1c6cb9cdd055d5ce0c2ca7a929fb2e74e949acb2e5e72fa4d59074d09731bcefcf517b8fe363bf381413295ea3fa3d3f8236e5260b65855b97033439648a4a1b0199d45ea9f0c4772669a109e7713a73a8db09e517a9c494f39e1c5553e675757eb8fe658cb8f39aa143da62c35019c55a2b43ce5e261648fab5cc263b650195457422209bb27ad1358d0e3fc58eecbb9))))
(br 74
(pk 7 30 0x7b7e85ebe949dc228e94a8b757d4287acd162501a8afa2c6245d39650f25fd33e2f8fb56e58446c8ec645999f4ee83459d5c1fa4f7f128c249853f08f986bb6850a160109cf68ebec704c89964f82703458da8b39b29b5e28f09452b23d4c9eb9)
(pk 9 28 0x13a1e3b39e2c06263c6961dd8fea9c9bf2cbb4369431a6f17f1bd487b3b566ad64534f013cff251774a4d63d7b827940a6a3b85df529515b329b0d9a9279fea51ef5681a8337b761f3357e17b74568615e53c8b814ae4b5688988235988a29fb41b5d84c7101808df7ff1acc86fd449e75dcf502ca90b9ddf54ed580cc51cf29488bbc0a23008630c56ad6d5f04c359529e8476a2ca9d1d44afd3653a659c951329f399f5440c15a3a28bc03397163e15bea8888db1b56bef12794d3f3b998473de8eae3c948acce8693778c433bdd5a835fb30ea4605351b9486ea26b56b3dbb4fc1a17946213d9ab2bbfd4016d093c9ddcb1109b83c0a862ac9f7792febc467532ec8b8f2e58c9eaaf3062377b9ad440328a6e7b59e061599ac7f41343aa82f27806d2658fbccfc6781a5448f2eabf48e4dc55b9678f08beaf8cba4fa9b8ccd5cba24c24f9b0d8f2237d00acc5c6a59eb9df8893d04ddf7aac790d7c861a1157f30623bad788d907eedd2ed153afa5f77077697d035f3a9a50647352998c9f3bca43b2568ae455798f27cacd7)))
(br 122
(pk 8 25 0x53896500ab7ddde6a0cd8ca379a573c69223e2f8a9bdea08b5ad86d63b3c2e6a8a6f63a27bb3418f3cac63a2a667803477cd2a30c799e74427f42a5b0f9e8daf50068bb8ddc3112308835e295ee8ce0e95efca2ef09abd265d99a35cd57e474f17665b97a883c76f7110a894be552e91d27e43287aca7fcfecc2974d7a72fa5de5ebc3cdb1ae1e8ecd4f6cf10b9c3def2e95402f6a4c856f32c5dd797c03199c4552534ca9453f29)
(pk 9 35 0x473c7cebc243741598c6ebb9c66ca6f5fbbd9e9480d4439c8806e54e388ed0cce15459723b258cc42c7f33d93e592ed2657c584c2f8359937674322f7d05f43b6b739bc5da71bdee4435fbc7acf4708973f5b6b4635511656cf3780da572d15446601f21d98f4bd4ad04c636adcbcf3501a89acdf94926798a8b4a42aa77704fbcf2cfa463f11dfcc864592aa9cf7b9377719e21e6e751cb8bb88cf3f69595238c0c77e700fc8ef4e9933f7cdf3bca74bc403f300dee75dec6301b7a39e5f5cd0549445f9b2d7c3384ff899d370debc7b5ab33585d2abf41650f8edbe45e937bbd4edd51146b457f542f51984de5294f021dab0a98cd57fa4538f8562c0675dde6f7bbc544e69967b5f1454ebef709bc516711293d6c5799eb48e4f0aa08b9adf773b2bbc4fa2cf7aa52a603a9103e45cbc06d589b74cf099649666c1a9c8a475bd23ebb6c1b5dfed129c95473572f2eceb80e52e0f0a7d28e560af89cd32d7c2ec2633c5b7ce69d70af9ccb22e9cde15fb8c74529707af955e3bfe2f9294c9eb981))))
(br 106
(pk 9 26 0x38470fcd9f8c60bc0502863a8c4e15323efc882656c7c5063159c9bb69eebf679bccf13f24ff48444744d1e3b1b317a802a6e1127084c7c83115f98cdeb959b978347a6fffb84cbb6b17cc7f49b88ad3377ad17d2fc7de56c8311f66ef3c9b29e91c5326ae77b97ef2a76ad1d1dbbc28e0d7e223f96cd9e59c630d3dd0fed1004951fd321972c24a6444cf51f03fc53463f68961b4425dfc24a82f419b9bc241af73dcd8f4d24438888c91dfa416e8946b9ea27c90676b93753f411313723c21b7d27f4504def23b5c93f1363317b441c53bd6c1a5da19bd9eb916c4c5bd21f5fbe848eca2a6298ec63b9692cfd4f5361be11afe41bc4caadab49bbd05a7e34194d8dee5316a0ccb508957194699499ed0f0e8f289d827ea7ab55f824d5cef5b92fc7cf8cef3b499af8488018f0928c8f3622f2b30b94df420f354cbbdeaf2265112a0bbc442e767da11ee41fc21f378c65325dc98c906a2f3cfae78cf7d17509a8933cb4fb0cfb40a2dedfd7b3ca99ad444113673cc1847fa893eb04d4c4a64759c65ce91ef6b91f0c4243eda5c66704fedf83eb60b8098920f7d3ef973b4f2d9cccb51f70c7cb693ef93d8b)
(br 116
(pk 5 24 0x5f2f5c63e6f7319b57d3f70bebd4ef458a4272612ecbf6a4d9e1353b75d0e01)
(pk 9 34 0x6a530fb74da8f921123c5b291f44a2ee4188f9cd1649a9989168f31c52a59c8f2bc516a5e8cc926f67faa4c3eef9491475074aa93997311a3121b63fddbb2614fc8f012ec96b33350f431eafcfa267b9190c318f83068f5511bd296ac2f9f524bc31823d2526c771c794949768b739bc442e862d59a8b2826719373b0c4f49525394d87181b6437ee31b1edda7ebf09bd50cfa443662da4ac9f23d5f685de483152ef2952503063799e2f0d66627ab5453ca0cf46a71807ef373dd6c453645010cc0a7b4ae01310c5e6ab4b6679e99fee35c924f7fd3eb9cfa9dcf351b22fdc2f51e0682ab53f31ecddd1d7de625a6e79f098c3e124dfdd720090d1cd6cf146cf4bcc01632fdf1b4c911dabf70eca6d26c317be5ad1e77ef76909f21a63cc5dce72398e1e1ffc9f98c9f9106906975a8a697bb398bd2611d4cc1da491c6f83d9447015c91feecf3e333b85e8eb023868944578f06d6ca4575b0891d762cc778a3b1b7c635e58f0697659c3350c48c23011163d1d7e834e82fa247a05059e0bd9f98ee796536215f9edeeb679c905e446d418f9e784a3de08fb87c76367770b19bd7cd7)))))))))))),
(br 140
(br 162
(br 127
(br 111
(pk 9 28 0x694adb83a152aa9dd6853d4fe739196e9a61f8409279e357478e65b9c9ba23091fcb6f5071e36d2ddbb1fcae0d3696fbd864c9ec846dfe7f6e5f3f6eb0e603adfd4abce432fd793f392bd87f734e740a97c1dbf8e47c9399455874142a749efa8a6d43cbe8fd20540d3aeb42934da8a5f1989c32ab8040f6e8f1cbea29b71a61e880593f151b43670bea56961c3a5bf08cabe1387ee1338550c4a4d0e626f58e4fe1367ef327fef4e5d427fa4da411cc3725a8b4f28a5010d8684693dea9cbe65e113597dc6565d79c27b504b7d33b718059947d5e1fff332aab32907914dae307d2f34c99b212f4615cb6b8d8769ca157be39b47980da6af4371fd3d4e07cc3e51b90f74dbc20f8bf977a0187de6cf8376f51a430d055bda207ffcf291a435b3daf74ca169b8d8350adea8c107fd34dd0b3644172a0d53aa46cb7d2a21f1940b4f42997a1dc2cf730cdf41a68d8d0909d3326894f65f4ab8747996c6c506605838d3981d3a1380eaabe143e1f4823331522b1a720cdc3ffe1b80b0b997e87c6dd6de8731cc39219adc3986c7479bbd665c865a43cfed323d6ff486da491c9190c4667150347fe0206aaadd3f5f21)
(br 98
(pk 6 23 0x152341a010719dba3c1d31f4a19efe1985417b6e8f3a96e0765fe8b769338543e65cdbf71a36c4e12639180b0f1f74ad80e569f9ff92c55eb)
(pk 9 40 0x4321b9a6592c2a056347f09d270390c73431b7cf839e90281fe57cfb2e4690cf52a65575787345a500b74d2d61564b6e95cd69531c7e64170d15d9415212a80b32e0169b387241d2469acaa13835454e674eb6c1cc71fb80ad2850fc42954e87cce8607409bfab9ae434bde1b7fa1b690e81bc506a083ac69ac7f038826b516358e0ea647fca6f41c3e0f8dc1a2107ce405671aee3fa2af39580ec10a89135a40a6b0de50fb543c1f3515c6a73941ae1538b8edf0e6736a780af9a4d45a66699d0b3509d0c3fb7091b0e62873a46ba152a0a8e52a3635ccd3509071fc4f7fe7bf0a1e3ff0edcc87241b81302572195855ba07b79f872d2a4afb2052870aa057161dc1edff2611712794adeb1c1d53a885473f4f78adb155348b7ae454b1b41dbf8ad2710dfec8d71cb85ce6a5727a4e8a1c8054a05336dcfd8b44f125bcbd4fcffccc55708d59cd6956950f23099b9c566d23208b76b1fff719ae32bd33edd054561a3f88c42a75119bce199b49632d98d0026b895346ba5fda8a095c2439a9c96453ff9508c67f1bf46d554fc7201958663f1e51492d814aefecda4b25e330fd82c6ffb5390aa1a1e235ba753feb)))
(br 143
(br 121
(pk 8 20 0x1618756f47b76442e11eb49cae330890cde24861a1d67e09331030e08452c6f4975b344b57390b2465422be410ac861a220bf5b4d24cb9770add97d1c8102bad2b3a630ea9949c994b0b9cbcc25931d885da3dffa546657334979b62b0e6c684e11ebe12c4de2b1fc2e2170a74d6dea54ae4b43fe8bb0cfc307218cc0effcbe334673f0cce449dcf0faceb4ff4a79c98248f9)
(br 109
(pk 9 28 0x144ff8840676c7667ce7cd185c9d2641c66b6ceed1e4f0746e6fd2d30be51cd4d32ccab13f8849bbb4772a3285e19559db358841bd11da6eaf8226b4bda01d3a6d3ed9ff866f6347f69b7f9207e3faba081600a29b560f2c4891a69dd80b34667da693ee21e75019ec9637319895e63ff08d66f0438e4f68e164dc2abb49d1fd0b268873d9075734903e9864dfdc93cca1ed332b4cdeaedd24b593bc20796263573b732c5baec1c65d3719a439bccfe0030c1cbf24332be9421aa8fec792ed28908922eb7aff216f96180c864219fa37b92c275134685abcde7a3926b69897627224b8405fb8850d1cca01b791c3f7078ec714cb979730e302b30a1bcd3748f46cf84a64377906f8e861b74db634fcf83cd3bd219cc90274db1194dfa53265a49db2a0ac0d62878143f1da55a4d3e4cf9b48ed368c26e9fb9b)
(pk 8 37 0xdea1e0964d11d8492f578d9ec8761751ca67f23a95c9d6a651c8abbdb76ecb72b13be69fb3980b61c6cec8ffa1f0228b7a3b1bf2cad91bd655ba1e42ccc1c723a8fe810522b6ecd74c933ec39961f8fe68d60f2948e0ede5077ca17e661ccb332ba6e9515b76c71d5029d579a937ef0bc6e2dc170e976d3e78433ea56382c3378d53ceb3b5141397c48e45622cab7b764b358f04e982b42dbdb427615d6d514d90bc6c06b56eedc6b52351b9db4ca4cd692a2cad36e84a3cde446eef4b9a4c3f4e99d5ccbb1374deb76311ce79d005a8e545940a0b9ab2af8d55cf272f0eb995ccb1c9a97605409982eef19e3b764eadceda8b285e44172b36b4c9eb131c1)))
(br 123
(pk 8 25 0x510d7b7d202c55768766d5734d1a0d154845da388e02b896e962ed8c496d31d7647249088cd36e0d19d5ccb1c54e66259c9a43732db8048d20b38663e1cee9646d92490324b46a236869b2bc0db92d8a4399c94c2513a1e0fd391c1d3ece94ee694f8d11ca78707d8c4712c823b0a4e4c62529bccfe2bf08438149fc3e0eca86f6ecfe532398cdb04f98502c38d83f6fa46aef650d9c94caf8e13ad6dc0787c711fdbdeb2b06cbb1af1544dad5613945f5bb7f6635b74827697d379ca7e1876d36d2aa1cb4a55e65761cac35d663c11ba7e99c2e92a724bb45d8f86db42321090696ed195e8bb3f9ffbad3f1cf9)
(br 119
(pk 8 30 0x4a28f9bf499f2c976fec060706ba6dc8aa6563787c541fdd368da634acbb69b7488d434c73fa49dec71da4d24a68a8e428b9da2ddbc8c6e83a6b8a6ef2b0a8ed0ba21adbf38de951bf75bb4ca497682768548e6d11908b7b106854ed2388d159a1ab78730bccfa0b7692e70b8487e3d61797d0a995043bb773d203c6fe7330a38ddbb725141aef2543eb8c7fd3720b7893e9d824bb5b1db2692f364066da2a3c561f96d26e7c3905a81149815bcab0e35b99da0e8ac95ef85375156e0515d136083a41bf4ed0188d14af52a661922e70b510a9c445693330848af44bcec5c93bb6926ae1498f8d43e6c70a545f9c53ef3ea2bc8ad3f8ff7)
(br 111
(br 159
(pk 8 21 0x5385caf9388cf1994891a4dc468cb8b4542e531f61c660d255977b6e6f6141f6f467240fe537a2f1e49c3a04b7b624b4fd941a78c8d110a88d9f05c6603e8d73b2db9b455a30ca2bbd42a748ea70b8dc6cc6a3caa735bfe7b526a73c6030fd875b962922e76f087c7fdbb1fb504be2354a34034e97b6a96ec89a5bd12a55341a7f6b7ab1922353767c83146607f84a9376120ab86ebce16f4ddff682423b4bb0dd4ab589b23334665ac21cc1bc149108459f5785f2fd)
(br 163
(pk 9 27 0x4911a64079bbf41a21d451d3358954eb1f1357603e3472515704ad20e87954e68dbcc44f651eb12ede5c730a1295c9526cfc1a031cac5443642736dc15510e806eab27e855da6961d7c1549109150d6e0ec6889f5c79f97429370e2faec9f8db9f056c4338f16f0ddbce085ce5f4285d052af392694d4987cfe268cbae3075333f7597c063f888854d5d99f069da21513b34c57330ecc919ac58709fe90a0d7b2511569082da6b10a83ba4c6fc621c072a61cfe589c8ec93277316d625db766684d15fa7d08f5d84722f99bccdd8ab72c46ee4e454c2ab1dccdc619ac64cfab10c1e552f8e56e8a33335ba213463701add93a4927fb172dc8f4b7f6ae06905be925277d1ca5897718eda9ac1e230c4b2b80df6ca6cf8b12527e41686dd19894aa35f0e535b8e4371cb3fb4ba4d36feeb435bcad1ca6ec6617ff62c388c68e18bab7fcf681df32ec2506976c3a4d8e573c6ed1ff84b6222b65899886abf5d62ed636e5cd1e5343de617092da18ccbb15f30b0e0ee9e1)
(br 165
(pk 6 24 0x2487693b686e66855ee92cf1834a6b13ff75b9c7dd2456fa634e75b229cfc7394ca424acdd0dc217)
(pk 9 28 0x10648beb60ccedf38ab734b64210d092c2ce0ab68e4d21b87e0ae6124fbf904cc330d67361cfb0a4abd6dca947160f93611ce99179cfa2dac71dd68f24c33c612638ab9c7257a6d198f8dd392dc0f0e5db0c4fd96ae68d8d15f74e70719f0eb1c7d870e4341cac47c6e992c3241fbcd874ca4f08ddadc7d8d61da5d232dba2ef97a6348fc7962dd69039da3978c2ba18bbddb707ce4d9377a6878041aeb07427299b4cf8a81ae169a2be7d62662b85476991fda5270751e768e4be66efe69a083b8687bed9e3639d63b6d334be2e438f02e2a4bdd03f1f1ff507b841ab894cd199dbaae036187db20bfcf9aad0c1f3c62a8f3b5248890011f2ecda2a331c5245714a370a9b66ed6149edf4cddafa283f0cb70aa1e926eb6ec43750b9abb2c8b64d3588edb7638682a921ff0d68c2ac91b36fc2490fd6e2e09c1bb4b8d479fc36a597d150c668258ee8272f6d8e861f375002a5b71763982241e375b890da3208b8d185c34346bb36b74450c661398dd51e4b67c33e0d68db3a7e865d76c73c649fac660d0b8492d3f3cc2ed30c78cec86a62a977623c6ae11433908bad0cddfa126c575884e06c505fac5dfd638e7d4c6bac2ac8afade5))))
(pk 9 27 0x27054cc5697ad569f976232f9251d870ac72d42b352ec7307c44293ef09f414a7e6d97dc3bd1b66d2870a9a888344635ec4053f4bfa53ff3eb0eed1b2d36f496e123476231aeca0d42c5a9f9abbdce2bb72559a1871570a38e5bff5924223e6ae70bcd86c59231e490cd2c42518624d2ec425a983ae21594f762edcf6e32997d2868243b09bfe9bb14cad6e5f75927e8b434b1571db257e87457096feed0dff48c22ca72239f6c10ff280b095b26a4f49f4b66f4110ef41fe612c79d870fae696f0753996560792dd6533934ffd79f2bd61dce23e63eaece72b0337a7fe79adac82bfa03a3ac619f465faef33a4f486803e52259068567b29b89da84983a5b4676ed627d4d2bd35778d79ccd37647f56eb7b6e00dbdde2149a49341fd88d90dc3f49a656e4725b9f3f67c7bd3346f57ae7539a9c83733b7fcb786ed3e8dfa48d44d8e79904e9a16f494c66255897ceddebacd2d180790b765901bcc01ee72f9b6344affc75ef7bc6f6d31aae398f1f77a1257a6b0d722c73eac22ee133439eb168e717354947209a9b37a49f2a9c6c47e1335d6ef351bfbc5))))))
(br 166
(br 126
(br 167
(pk 8 29 0x27c11ff6788c3e926a0d6f52add9463d003f9fd921f92f53b5695069ac52ec6ffd2b498beb6ef1462b6acbacc21b835bb090e29a661ef379ce82b672d3c27effd3eae6124f7cd2ec5d649148d1c120143cbb2e8ad732f8cc0a38b76862363587568347ab7b1356929e4bd0f53b78ffb9c9a49cf1da541ab16ecbb2fb1d6e6c92c3e3d7788db5dd47d92932257a6e4d0f9ab4fdc7d3895a0d094511352ec9f25ce3b16fbd9e2363)
(pk 9 29 0x1be2dc494d247d8d95deb89976ed984bb1e8481d9ab631d10f5b466af8979b4b10fb1b3eeea1d9bd1c49b14d37a462998d462d9cab43bfa223eb197d055a1a8ec9a332ed1d5a1fb4aef122bc992aa66ed177537ce4da7b9bdde446d239e87bbd879de6a93239deae81169de7243d76778343f2ed9f11e294c3ba2ad11935253c5318e5425ba36959deb6eea1e9c88c5b224aa389a956f571a8b9685fd254faec3c93eaf9df7337adf1a83bbdfd8e4442e0eab4aad271e849b728cc213be49ccb185cbfe9466f6493a7a47369eec62ba11274aa4b197c633d1af2cfd8f856ca9f8e0fab735efc125ea90a1fa6c80bdfca17c76992cd5ba6f3687c72cdf395395ab4de9d20a9a4a7963de6688d9c49a98af4354406c994ddd41c73b9ede856de455bb286eab712ce15e0a165f4a835267dcb8e1d1e781b94dfbb04ff60388f6e5ba34be67c56396ac97ac41bdedd3ea28368ef944723b0097c564bccb9bdce42c522a3bfb6ec3e9212b62dc5fef4557b3c67b99768e3f83a429c9fdc956a89e8d456396f52687a9d5aeeab7226d11c3))
(br 120
(pk 9 32 0x1e1a647f6971cd6c6bdc1a3297cda93e343ac36edee234e8cd3adf37b45ba93bec343d8d1fd8e7d6d4c806e258b2b7a2d49ced97d711b6f85fe7c55d28023309d0a9301e556fef31b3343edeb4a233ed921c4cf9d2b87df58a5a57cf88c276eb1a0fe4b8ae904df5a6783b36b892d0f0b9ac0b5adf49bdc332363035a8addf499ab74cd1b656f5ee5736db8a20eb7be4e4df156480e66439303abe2fb64576737ce4badd3c91a8add5a6adefa855653920b1a9388c930d4dda52587eb455872d184e37feab6dc3c7f50b07035940e43c533f157766a6ad6e829363127eb680e818487cb707aabe7cd1b56dda4be80427637c80eb73e8767449e0f6ec729d09d26ba6ec1d635c2a293afbb8929349c968794c6ef54e0ebdcc6075c4726f02b4a5f353dedd5a44f721ab4c7be92dea4c45e54c29e192f7fbc17c343f25a4e4d1c95c5a2370b4fca49a9bc45bb5bbbdeec731a39941bcdc9ad2b77add9dc1fc3cfaad37b395aba2b72a998d264106c7eca6d39bf5e4e436270466ccd0b895429549bc9bf7c1fb53e9bb33b70cd6f3aef4f)
(br 196
(pk 0 0 0x0)
(br 102
(br 186
(br 124
(pk 8 22 0xde4d6519e3926508476be94be556342ff82823b5d766958e398dacd771bd6bb2d0b3d0c9a3bfa7dbcf87de5a352a398eedfcd45a3376c1a669e9bb7d43470152e152aa293b7c9a33e7825dc93bb64711bce9339f7633d78ce17fd5f28ae6f9ea540eaf0beea1f908d03c03c3424b5e05ba2ed54cd36a1bd4466a95b121f79a5790669a0dfaca429d4d43bfd168cc96ed99ab14988c46a3a9ddfee03f424d169dbf76ea4e6f3577a19139676c397a347c1a4d3b10ecc257a2342f529cb5d9dede7787d02b5e3a229563)
(pk 9 32 0x178ce19f5cb519e77424cd37ddc86566fe61397410ac8edae16e3887156c1637fd43aae54b13cbdae5ae5edca9d4b5d4207813dae8e888f74a1d5bebb11deea32d74a88feade15a7d0a5514d94dde67b22ad0b0bb9c2493bb857cbcc6239e9a6370af3cf3ef1e542ed9de090cd19dcc5231482915764538c24ab1d77c539d0b4a2b01f6b8ee6772e1f5f2a8c66ad73b63d3380f6f314a19dd42054d077341b8f47cbdeda30bdc9eef09413b98e14014df8e1bff82f9637ca9b43f1c56eae1476d72d72ff92a2f4b5d9ae6b7f23aa3256c439a14db0fe34431f3b9cbb51bc43b3dce4d08a4c726c2d6ea55198ddd29bf9a300fd37554d2b6d0c770baa8cea6fe256272d0256343998ee548ee6110eba9af5fae1ccbb27f08d2b9cde6a66add4566327c752b424ab96dd005462d39762050fc245686cc2f6477639c3e797e1c50bb94605258ccda231590d1ca6226b08b87dc4163e6ff78b8ced8c1f4f338bedeafa7))
(pk 9 34 0x432160d4dd5e1bcf770b8a358ad743f530f427aa3ab4f52335374dff59ed87fc894c1763699be254ba9cf8ed0b9e575cad3352542296bd0fab4aebcbc379878417ab53dba12df295f3e0539ad31b1eb3092c54f6472f528c2f3740a120aef85ce6fd2d78a1c8ee2b0c50f9330f4b5f7eb4df4540ab4247a17661579e72d8926cf6a0a9182a3d455487ad51c8aa64f670d93d5e12605bbb389fbf4e37d94d47a3b672388c96dd8e8f3d0b1ae635399a95110f92f27b59c2b5caa330a98e248e3ab4a5aeda5749cdf1ac7cf4ce3194d738a0a91a9c05362994f9f0c632245f528c9fde7d298a7955af2d284a16179a51f6983e0fb5b3ddc1b9c48e87e6e17498d6aeb4234e54d9a56a7d081c7d28f85c8eefb4cd6641228cbaf79a51db854dc37351b69946ef19905804963b8d63f5a734c7c38677307c8749943e612b46b0f9870f9df2bbceaf6449a56ba9af424bb19875c3b309a92afb453f21fe11279e12faa1a7f723a2151d5cc46336373c2ad395079f653180fe5b7cd64dd0a6c8ed9eb9b3853df279dd0da8df6a1b8ccc60a40beb0edf112d76a35f4a3ee354625b293df445a63d31d69f59e2e3508c9f2bc26ff7d1))
(br 123
(pk 6 25 0x31f76fa6f6f9cd2a8873d9496e82bfb2a3d3eb19f5b54f3a230f2e56af1ea2cea39becd0e26c36bb3b8f19c8416f2efd2ec466329a7e0d1d80b35635bb33546b4fa6b93a236ab49f9)
(br 186
(pk 9 34 0x90e337bd6d77b9bf8e565d8f41bb7e28edfbdae2b0695c24af4cef51da1e63fa5af421eaa94296453336c6f6681ebbe298c2e73e138efaea76e8e8cdea11da1e0525952cbf47aa2f52ac314d45719ace7d425d95cdecafa631d99ad3091ead8666f6d03662e38f50ffaa736b766aef4992d7c6f1f07f4d6ea4e22eea4e87bb6ddbd4d486fae23afb4c96a115bdc3e5ae2463a72208d6d3d7a99d426a0f5b4fa5d91f72b8cc55865f6f99a2a512fbd59e57a5757b7444d4a3457d43233ea1e6d99a122b6f8db0c76a72596cc6937719576af0077eaef7c3e773f96bb9a93368888c1beb671e573b3cd90b88ca6af3688eed244750bed98d44764b112b88c3fafa8cfa5d9e847ba5ae245d91c57fc0f2f855b6c1d4288e7f861a31fca35f36a1c3c518e6a0e507424cf886ce7a0debc3d4d068871da54ccfab5caa6d112f87d24a31d86fee2bc5d92f282757091db38c13a3871caa4837e8ea9315618cc462a7bd3f9)
(pk 8 35 0xa38a3915a0b8e714b3d71c5238542734bd6ecc520bfb834cc0be2960b6ef7a1aebb0d706aeb4cf7120963fa0ab8a86395b16914aa86394a91823630716df7061329f62bb81770d7ae78c2b3f19f6d8032f473c1eddf9146c52dd2edbb3ed60b4bd09cc2a6d22d6af8d4362a5f0f61946139a5ea558e12f244771f1abc9e4ab29a7e6d16c442ef50294cc6fd75755cda6179cd128a8c75a429ae31bcd14a95aa33cbba071a1f5e84cc7ad32b8491c4a4b7cd20b49cc63b3684e6ddfd05df9fa2d5eb9c1f8e2a2ed4c5d8f90a458d4fcf2fa724bd7b25d3cb6c636698eee055b6be6397d14aa5d14d6e5436caa6a778a1535c45a1369a1d6f6caa6bd3d9113ed3354627)))))))
(br 182
(br 159
(br 112
(pk 4 11 0x15562df5751d4276946b94df4cb11)
(pk 9 30 0x13a3cb3dde6a053ffdda298cc727cb20062b183ff3be27d4e26c4535bf59e4cc2598d9e0158c4d8b1a5533fc8028e7ec1d5afe4cf83a938f40ac72e9548e633a8d46bdb7eb15e9c4736cb2ddb4b5cb5dd6cb318290746c7f53918a1c008afbfb05a7f6e55074bacb2ec8a7f1bd282e6a1ae60b9d653b2376e0e30e9f197be06036c4e46abb1678a6067b2b92dc1e6d1181c72ebad08295cf7783eeb6b07c5e11a24f499376eca5300eb4722a3ff05275827ce78d91e48a68a235b8f468d5cb74503de8934e8b7c88c2fdd4196eebbb0a87e032dfacbbf217b0e6a09050526f6496ba3ab4c63d2206906c276d8e49d76239b1773a3b60e3d6f8499e0e64a2ee7445323d8a0979f6129b308544482d3217ca038d89c0731c79f871fc82d9cc2a32c1c2e09c0d0fd28cf8a474f961a12b5dd784423b6df19ac541ed9ed8a292b8fda20f39acc2e15c63fe595088ef49d0507bbd2c73c6c251648475846ede9c175852a1f50b3090593e35e99277a679d95ccbbe1dd3853f4234ddf48b0b17741e8c2030bdfd87ffba8e4935a633581423b5c6d3c98c7268dbedd9cf6bb8629e59727473d673b3c7c73abc99f4ec85ef43ba72d705254d85701e7e5b777))
(br 163
(pk 8 29 0x86ae519154c39faad53817576f1a2a28ed71ffa3c588fe1be56ac46012b9cb88c4a1b8ffea1cccb3e4a6c1665151ffd6b148e1f38d1fb79fa450ccbb6341e08b0838fef29e2ad0c91ffe4a23e2c914eb4074f50a1e35d6be9432f91b4150b058cd1e5311be9545b256ae4b4ac68ec9ea727c4e2d78a4fef0b656fd92e17a8fb24e470d8ae2d2a3d5a6cb5687ad750a4c6b87dde8aae3b0a910341fe2f94f6c7a5513c1cb3d639c0e7b7fe7b2597d0ffbc8abbdea2bd88157feb6494f29889aad7155631e2af59741d27e54b081f033a33da859ecb8c149584e4928602234a961531ae41198672455fbe45722793d0cdf47a4fadd4ead11d8bbfba87f0d77c948b94df953d86ba798e361b86952d81b627b92097e918a37d2db3cecb13d77516cadfa4429)
(pk 9 30 0x12a0529f2a0323976ad63b30974473649e0a5cf8cace478233bc65bb2e7fe0523f3900ad747ac5e53756b750c13f4fea3d6e3958bca2cc814e792bce5bb0847df79804069b8886e6fadbba87e4c5b37bd9b05b1cef87ddd4d93fbc47779dcbb42b565d27d620e96d5a4f2dc0d1efa7a16c29775eb024f52ad44f9d33d94fe32c067756a1e631191ca1cf19972d9ff9fb00b562a2cf08ecdf7787d0b2a9bef190f63585427d4f1b53aee28674062b4e1ed08ecf05324f3782a99338fac34e277c9053d14f6532df5ae35c0c1f27852219c9bef65a622cf77509ef4a9ab9c7acaae0ffa7b767b23889a86ecf250d93c2b53d1404d7f43578773eb8c6b9d9416614996cd6675fb53db4e85c0de11bdec8ad4ddb4cfb9e0db7ba1de60e456a3d9672b784a617ca67f38da4a2d1962dc5ef13cfe571dc9)))
(br 164
(br 190
(pk 9 37 0x33dfa1e777aa4c6171d9db1169a0885877786efb3a10e3daaa2a0abd900c428eb308870dd8e6b27bea38e6dc9d69705876d0e17c1ced8ecba15e5e0e3bec386e3bafbbd462742d63b733e5b1179478e755856fd9f69cbc5d6dc3ccc203e103a93c773ae10adb835de223f91d3f2e8e57357b7a8f1cc771e438bdb3ad310ac2de93dde22633edb756a3c72ffcef1f8d7b9e2a9b0a3e74fc2a8f7d11997029db0de986d1d613cbd86e086c84473b11579ce79e17aef4df5331dac363f37fbc55006abbe51bbdbd0f9a1c0f9e23b183e87a7bb40e5177f3ef91973686811ffbf62ece98c0daaf560f889dc5743f2397d63a7e437d769e73c49db9eceda298ddea32dd267359ea10193cb21f9b2dce733074371fcba4777a7ebe267d542388d80c39976e627848f7b65f764e749a09ce6c9d031daba9f8fe391469d76c1c23b9db6fd8d2b6f5667d7b2c13a1bcf267b36adc557391ab4a622fa9393c3e2fe95612c3323bae9c38e73bf6631fc867fe5d6fe7ed1ddfdd41b1f197ef10a186e285bef9d0ef3d8e6eca64f1107fea4d5cefb086dec779d93f7a239f6af8fe01f3abc29)
(pk 8 36 0x39ddd526f2e6b2eb4d876ac6676a842f40796e775c69b93e7100f2377515cbe7fe8791a8ef2e2b2dec4b653e708f6edec711e0962e71539dac03c7cbbbe1051d26e5aa77c3ecb8a35894df41f35bb9bffe5c57acba89143eb0baced797e1284e3ee430fac276671be6f639cfe1ce7772ebd87b4df6e1f638e2c643af0091f20efa1db96f7ffbc7b2c3f5ab3b2ef0f9dcaa9e7d2fadc462285a2b1d0ca6572160363a3bdc9e0871276279bec27daf338520767bdf3793c01e862d77549ef94c72631f77ceccd548847c2e41a28a3899fbd07df7dc3b85bac864f359ed0b76c76f9cce6f6c214bc9dcfe3cbe85cf66fc135a1932f7a2679d7438270eaf2753cb7774fd5a33d08ede7ae6363f))
(br 180
(br 146
(pk 8 31 0x4507e33b0b7f4507f3db06fcccc7fcff21973fce746738a15a645699ffd1047e6d5806bd0b4c9ec93ea1585a7e4941b8520df92206fe60d3b8ceb4cf7b28b3d8c9d515307e76c71052c7339ed5a8263170f9a91dce0543779cf5095e6cd4f2ee1f239a645cfee3cbccdad87f04bb4f67775f0827bc27cf646fc85e59352be2974673f8fffdc3e12e770946b542efb10d58ced7d509f6bdde12de0dc462e8e7f4c1a2ea6cee4f8ed5db4a7feeeae13ef92394cda5117094fdbb7587cf66aef4f)
(br 190
(br 173
(pk 5 14 0x797ca8bbd2d85422f2abea07284f40a1dbbd7751fcb3c25190c2914fbcc69d)
(br 177
(pk 6 21 0x13fec53691ca6f28269d84ed39f16995db2bd46f5157853aef0523b6f8de5ca69539a931da7425a66a771eb1deaefcf1fc2e1f)
(br 161
(pk 8 28 0x1dc969b8731d527028edbb3550a084a2824e5a53ff0526d2791c4f7756782cc30e2376ae2b76230e67b77506e3b5753c07126eddfe8ed5f1db6d13da83dcf473624e02c3f2c91d79f1c42e1cc426d70bba9ecdd81fdb08651bc14f6dffe02dc29949a74767b35221e9da2a2789e36c576a1c799e4f45ef0293b5a51cbbc96cf36888480b0abbaa3d4c2bc5110308fdb28736ab86735a50fc6deea592f9da1daaa1f9dc2e43cf6aceea665f6efe9147ee19b4be9b9643f3b59a09f257fe590fdf4aa7d76f08ed86e5749a84760741656acfa2b3a15f2812abf63c33e46dea7f9)
(pk 8 30 0x3eb28a9cf8a798f3ea5b0e47413ff5ebb84f56a00fa6e7d3c6d153cad8451c83aa9fb11917d5c2792a88d8a4cc334f1f41a5d1cc50fbfb093540b84fa9f5a2fab74a1993d87354a97c461cc3793ff2c8ffdd4255688a98032cc32f849a9dd146dc2453901e237aab49e5d8f054773baa78494d16b4be3d71ed337aeac1a3f2ffcf29e355b7a8e439c52629fa2dab48854e5d43bf98e63c31195dba12e1699edfd8343d1562a1678da56390c7a4446d597c5f68c212d219cf9056048a394f3513d0fd48aa6ed41679ec44fd85c7fc72a112b2884bef9a3f9558e369fd2d99f093343e3d0a77a11369ff9da157096d1446c64dc7af8c7198fbc769d))))
(pk 8 31 0x3dd4555ead582e5be128e1c2ad31c595ee76fca08eddc775d3babeb2d087cf76a0a674ce7b3ac87f4f7533b4c782105c5170fef40a4a7de106bf3c0642f843e3ff672772ba1ce1a1353dbbc7e15e287d0ce49d386887cd59ede96c72ef479dcf53f21d6942353df1d42e13ba96cedf33ac601f3ec25118e75bc7d70a85ab58674ce12dd9bcd53f3ff75a3c3e3977ab5bd4f1b)))
(br 169
(pk 4 12 0xeddf3da85955e6ae7091b6f47aad)
(br 90
(pk 7 30 0x43095752b9ee7f6ab1597628870097d8eb7539a8ea54c3bcd7527c3b876b8778b9841d7dd2f117cad99e2d78a751593e8e086bab511116187d425d6ed5d424d4ee7a4f08f15e4b5c496e3d7704a79140f2e93f5e57f78ffd0dda7bb77dd445b5ec33a9fab46dbd)
(br 66
(pk 6 20 0x16bbbfdc4295359f5cb5ebcf64dffe758472f4fd897427b7feb7f43ddeed2d76b3a166dcd86a9f6ffef4256fb7687804beaea5db7fcb202c56330e9f696bdcceea7f)
(pk 9 29 0x8a16495a83db74708e6c3f3bbc8cd461ac3d7476947ce7ec22f3a160601b51af7978ecaebbd5405c85ccd14322a39a6f64f76e12c715d6d76a350e87394e28c6aec078069f1a809873a8d484c3ca802bf6b846e1c471cc709668a37d7b7077dc27fdd62864f2d9f5d47bc633efbb3de66aed0ddfb9b39e993da166b1db9dba5b3527d84e71f9d0debb9bdb09ecb6055104bbd6a7ed1e551af98b7c3a3cb6ad095c40ab0bcf9cb5fbd0f319ce6c0c2ca64ec9af502fd76ff9ed61df5622b00f9c55db80239807985e655d56023873b2fa72e25031dd5edc1d799d457f93193e7477433d93f66ce1c4a5b7d028f66bc6c8ad55a879540ddef3278a3e4ef3a630e61a5ae232edbfe7b4ec95466a2223b7c98cb6b179bff161368e5d35c578faedde8148e7b5613d927c0d6baba96137b6b91c427b1b7d1562b1cfbd238df9ac4676e677b8fd73bad75018cc370b87d8e3a83bee4f117dca376bce7472f27ddd675d0e6d9eca7e03651f87d76ef5ee3d72cbba8076b9efcbcaf1f9ec8ed361b7b894fdb7f2db7cbe5d43ddd4660e9ac9e8f98684a203634fd946dfdbb4fdbe79c9ac40a7b5ee1f99ceeb3a475ae7f)))))))))
(br 120
(br 127
(br 111
(br 104
(pk 8 28 0x13c92ce8787dea6bfe1f99f4611692a4d83a4f6e7679bd00bd3c273bd69deeae0fccfb7626f0b6873a6abbdfac2d75ef80e5736bad245acf13fd58e4615da41a9e176788c975e5fb2b3d0457deaa46dab27f5e03da511975d607dd05c1f974933a32b3eeead5f445d0b749ae3ce7e39d347646bd43f05371ba475e4b34626c290fdf3779cd46e45d1355c68f4b743f09a6af4ababdba4ba9dc236a28797b77121e46269717ffbb5cbdc23dffa31cb47fe69f5575f)
(br 101
(pk 8 29 0x4bd49b7ca3bdf467fee49a9325e6caa4af58a4a2cf2bde733169abdd8af03fed9e8d1a6961e65f76e9f4dd419fa95f1c92af93926cf491b41f486681dddb8ae4330721c3cdec9971c7169716d80e0c2721f3619c8afe8d272e2dd81e2d3764d8ef77fe1ffaba4faf45715e6795a515f1c5751b916867ba43f49bddf0cd3393b7646fcf8271c83a57fba83c8d7aa4e576fb1fac7f6ab82f4cd7c556ed72fa4bde8dbe468b5272f898a35edd01f7a79b38d713f3ae10e52e03dca9c6eab9fc9d0e887cfcaba42ac4cd3be26fd4f)
(pk 9 28 0x3a97abd7268699d5f25dbeba368b77f09cd2079c1f3f6ab79efe03c1a2d53a8bddaad8e071db3f3327e2beef4a693f8dd95daad2f41abed28b5be1be3403b6b1affcdd924cc04574b1361e66b746b82ff3ccf8355c9ac734a1d01e6616eec838d27ca3be35ccd43dbaaa16f587e39289bd92df49894724d70bd45528abdaad0fb8a7e662d0fc2764c3f1bb8893f5d2798999e975799cb8f09719219fd0d33cbeaf3d91fc72e125c262524e9268345a6c92f0ffe68dedc525bea97a8cc722d0fddb37a6b8336e94b2504ce3fb9deadf0e41d0399dab1fdeb45c26f4cf03a1e82a3716ef486ea1badc64c57dc5457ccf49be89e524dce6acdea6bcc6bc937bcb24c7e6753926263f9f5bb2e327a43917f48e346fc4d348da8fa9ea72a75f93e65e103fcab8aa49f413f9a77a51fa2abe93e9f8340e6bb7f1a268e475129db3d936426d21dbd2de8ccf7c22ffa92e07fa433bfa73eb49fc926bd849d14a0d136c2170fb87d465f7a49af19735dbe13eb8615c0e33097afe587ea265ca2025c45eb76ebd28abfae1b55be7da5b9)))
(br 109
(br 119
(pk 7 22 0x3465d49f75687ef3028db721f57974b92b330ddf8aa03c973f97279d68997fa4639b5380f49c979b2824b9a34cb4eace136b481776377a5872b6bd72e1538d1fbaffa46dcb3b69d0f885e6b90fcf76d25815c2ddafc9f3ddb9a43fbe0dc91fc9750a549f1ae9d2eae54e4b01ed2f4668dbb6fa9436822e8d1aff7e3315addbeb9a223)
(br 161
(pk 8 26 0x24d6ac25d43089496cc28127d3a1b76a6756dd43c920284d24dbdce157129da6ad4ee1bf1e695e74d1956016b4a50e676a3095d2f4bab0b750fd2b94a84bf4625b461570f47446ae8d56aead2e9db476e24c8ae03c6fcc1ccf2b435bdb079bd06cbd0bb243743f281bba3ff3755a5592c8d7f04b92c3ae5babf9ae70b0ede9586b8db0eaa0ffa74edc94c81aaa13a1ea70bd7db34603dee43e544f9ae5d15ae4cc19b84f6a733b75a6c21f89f87258146ea76edc0d650dd8a4af49f1c8dd48d2bb3c1577e3d92d843ff94b79f34bb607037ca17a5b7a5494a507f0781cf68c265172fec20d9564b03ef47b4fc90d8ed9fbcf034aef60dec29d15ed125c0a258cc0a7b52805ae4f60523b8c3)
(pk 9 26 0x639e6ffc02129c95527295ba36d68fb4974b118d1fcf8d1e946b3d09cf719801357bd6519a68439ae6f6744df7921b7bcc84db0b7a2ec33851a4b37aae8101ef7119fc414d585cbdcb0292e6536255087e726b0d89ae44d1cd38f37edba5732e2370a5e815a66af29bd85a65ee13b4a6b00e904e392ba04bf6f575421761bb50b698148666993580572f768c1cc66566f4a52bda3716f8baa71b77f7bb4b1bbb0e33b45fda57fd5c969466570cc15be69b08db23219fd4e21e9131b52554a90db7a3d09eac4a2ed11bd51c78606d38cca95511d69bb3d1d6e34ad5f87d6140b74aa4b2b974665695679afecf43ca9df391731ca14f6a577a67d3b76df33a1e13ac8d58e74d099fee4333f49a7566b952499d4f9bd2c35a390288d4e6ac728784e3b346dd3688f490f7656aa90cbfa6406132f56dde3433f74d07d240a672a5bfa546e4494e99d9f52878cc271ae257bb1a743e921aca8926e5bb2b07)))
(br 114
(br 123
(pk 7 36 0x57e94ab398d7018fe9d5850a593d9acffdd6deb0e1b8da884c97709556ea75ca4e7ec6d879275a32e6d2d17f19e381af6e65d5f75be0e59748357eeb6f4b21b80d3a1f428d71fd2a4bb1df34d67b3f613511b53a1e336eeacaf05)
(br 97
(pk 9 28 0x493466d871b9099cef63f74e1f339a5ab0529cd5e9c71fb029b21eaa42cdf53eac2659198d75bcfc73a486b74cede907293f335b9e60a4fe1e4e87cb4d2b735e4c650983a9c6e27ef56fb2a764d2e4eb1a5fc9a224c05df0bd43f4818579f1d56e336f54e135ca75443ecb9243f3971fcec92e8ea54269de1216deb280b45712dec21f154d1ac21f338ea6ea659d34d3bacca6c92f617165d22ffa74daa7f3516379c6f64b28d8dcd29d49e137a9d39e9d64e770965244d7c670ccebd05068bcd7fd185710dd775612fc5c67392e564957b24926e477bd3ccdea75371d9ac91b86b452e51135383de56f649b1a927cc6b3a131b0ea0551d3c25858d029eedebc79f0806e587e07d25d1cb28eced925a1c39a6e97a1f879f4a87f4a08d927c212dc66aba73dfa9a44c0daf0dd13cfac49f35783e7297ae15850f73b29994f1d32a5c3335c5f06997b7cf)
(pk 8 35 0x274bf8157cf34078cbe7a4ec74e9a3069b62757c751fc07cca04ffc3aaa80b1d7db6d17fa92c8bfc98bf89fafeda3aa4e1cc0785e813f6d2815bd43fcc6a29c5fafe9dd637db25c07bddbd651fe845f04c0af77db5858d0203ccf8fe5563a7e87839023f31ee45ffac6d668ccae5698c4ff4afbe7da554a4edcd2f465912a853a570687e336e8feb9549a32d0bfc2034933e8133544f61743c3f5cd796eb935cba39)))
(br 194
(pk 6 18 0x37a3725a40a00a7cfc0e218ed37acad43673565a017ce78c2342c6c2e6b34727046139af4ef8dec341068d8b40e3d009e3cf24fee43a24f8af4e81)
(br 110
(pk 8 41 0x336f40aaf346139ff81c56dc4cff991a75b6d0a0e8e3365fc2e17a1e593599d52932958edf32a5c07b90dfb84daf11bbaa217ef45ae72bc66af4374e1698e0e87e932ae4ddd34201d7f3ae1eae6e929e6ad0bd0f738943f6913230cf5a43f48684b895a41a17b9e7f6e2bdee7b0fc3d949f6f5ce1ba8b7d4e9233346b76ea59cbc9f26e798eb8ae80e954c6e51d77a87996e583e3aa5c3b171871d81a03ea6f45ce5cdb7ec4fd35644d1f9bab8d795e4a26abc1405336884db8a7c82a25a26d090405d5add5940615ffc0a26e6173485e1c2f4c39d748e0fd2267995e664da703f25c3e7b09b7aa27fec68bfd3cff7cd56c719bac9f2a8ae976e269277a4fa8b9651ca49e753dcc3)
(br 81
(pk 4 10 0x6a7b0bd5e938356163a8b1aad)
(br 94
(pk 8 35 0x1188fce4c65e9c6c9727d724c278cb94b15cb4cf971dd8af8e9e709e306a9c6da4960ea6b759e5f7cd513f6e77b89fbf64f639a6e4cac7577b9cfbb3561a236d097c2c6811253cb2f9a1cc9f5392ef543c9a815d18f7c937aa1f0cb08ae36e9437bbe683fc6b4a639f93e32f5ee7b710c53b2eb8a1eb967a0ab8cbae97c6d632e7dd7f0390dfb1ab435fc7e7487adc66ab86e0e6ba6791b7cac2655)
(br 104
(br 119
(pk 6 15 0xbcfdcabd457e5d18d6d25bc62885db77f0ad0f7bd844978d7ce15c8bcdd89c78d03f345fdf05f6e23)
(br 82
(pk 6 28 0x634b0830836a2ffd4ed268dc1ec68db1cc3f4fee243db9543c826ea468d711b5ef9f92ca7b1976709cc7a6f53e4b84e2d431a378ccfb74d6cf46143dcea77bab9cfbe81)
(pk 9 27 0xd535954267363c6b74b95d024f84cababd346d453d4e4fc4a4d5c45a67bcc3e673fb4d01e02c27c3cce4d6a070e6da499c42f1b776b72f93f5b89a5f3f60765d0f33f4ae12e31feeb7f499e4f09c878386e4c2df6edba5f40bac4f4d21f7ae2bbff5bb1e74dd96e9bee0574d87a7926b767e96ea04d71a83753ab8ac16c3ebdbd513afddcf721aebc0e4d2fa9dc2cf51707ae24c21386eeb5ba05bae74bd7b9a4bdbd5b7d2c169b43595f3426a9c353ad206c9ae4edfa87e67cb965c075ff81ccf87e6367f7ff0e35c7767a81f1c9617c0f8da279b4abc6b934975c99c3f34d840d6f87cce7fe4f92ea770abdbd32eb9515f92ef3ed1972b89ead1ab87ec1840f03475eee92d9763b767fee77cdb78626abd3f34bed8b88391a2d6eda3798bf8e436f53affcdea59a72fa82df50613ed8ade33774a347bf8d7dcdfcf181e27e1abfeb0f1e7b2a081cb2d5a4d5ea925b7acb899f5259975737ae13d9acce93579fb1b5116a784f24f461babd18ae6ea7fedd80f92eb37be8d4fea1f92f7115d2d60f2bef3e11bbd65c259373807efa88fb60e03a1eaeb0799f15fac2f36a78d4b4d580f27abc4f4df9a374d2b909d5effe87a5ebac078b71cdefb93f34bbbb723)))
(pk 4 11 0xd77fdd8acedb1c9f05ea594a93be684e3523)))))))))
(br 139
(br 123
(br 106
(pk 7 24 0x108dfd02adc56952a93ad6bdbe6f5844dc1bf5044682b7dbb6e80fd269269fdbd18d3e02abccb346812ca8d38af6d9ffd1b6ec2e213525a74fd8ecf6013799d949f51539b71c65409bd042e6a2127ebc66fb6726e92c4c67c961f6e9686d7ecaf2d2c8fe1f6f8db4e7b0983f0a29cb55e834372be895f5216fcfb75bd584c7e4dd7993)
(br 100
(pk 7 18 0x15e052e8a7d6551b4dfbb1be8405dda3537d2676f54c1caf36a58aa4b6355a78cde13b4ab86d9b3dbbcde6b5136e38536333a8b1a3dab9bc53afa924b7dbb596e8aaaf61cd352dffa3565779acf659493ece9dfbb63502c39bc4c36f7badbafa57b7349fcaf31b74bf8a66d60f60b585be0feedbd93)
(br 189
(pk 3 5 0xa6ad2b6bdbaf205)
(br 203
(pk 7 22 0x4b5fc427b538d8669a0e9745a59d4596bcf6569b1a3331a3551fc364b63fa1cee95f6e15ed7b534ef96e5fe7e6eabdda6f95c05af53adcaf48d530149bd631a9fc86eabd6814cfb7d8e76bc9695ade13)
(pk 9 36 0x2f1371ad7b7f5fcde33e6c6ab2468af5fc2e6f75a6ed31685f44fd955b4dda985e95ff6c4b3681e5795e967b09cb2723f84c5fccb9bd41e536ed5c27e4b28b1abced97b64fcc6cf89a927ec857f3d9bff61378cbef46f36df0abdd8c62dc7134ff5a57a984e1327f5619792668d749c7f4aa7ea7475bd6501a84264f9bdbb29ead5c53afed20d33e46b84de6b00a681d556392dbe76c6cc7711bb513d99f1b6f92caa65cb27eeb4c66d5d1b44b2d5079fb0da59ad708d74a80ccb6399b3f0b776cc2df40ae23f9549f09baca70f2b4af09dbbb42bd6ee82bd53a89558d2c975b55edd7db6fac2b893ea109d0f2b97f390715faafc800fd267ab27c1a7fe0112ce4fdb84394d6344d552c8cb8e70e57ae84baf06de4975e03cbdd589b9ccd5a5eac95e9f055d7a8a5ee1c21b095e4d1bde89668d034ee15fc330bfb461b3392691b866bab0b18fe15ebc6d4e0295d8dd269879ec0d6319d54879c855b4b1cf65931a9dfb13574ca7f04ed7b4de6372bd9201d1198feb084ab095d5fa421c386d9c461d23e79d3b4631bcc9a78c059ef86b431f787cf6952c93ea7df356263e7d2da67b24f884f636591ba80b30e2669df156396edbfd)))))
(br 119
(br 169
(pk 5 22 0xd1c96951019ec2f39bba2b169a4da05a3a17a2feba97a35ccfb72bc0f198bffdb0cdda1379)
(br 166
(pk 8 35 0x9f99e65d610d6b6c1e0a67b46a65cc0f2757f2b5bb1b837f9f2be895b8f6e0bc2949275fb14c6effbb7512b1d433b88754695a634141a36956fee8fe016dd9a00f234db009989cef6fa4ac21f8ea2999814daaf5100aa8bfa761e708cdbe055d0a6ef1995abd615094a3a815441ca12fec75102954026691a73b6bbd2c6d25961055f01a936102968db2fe03cfda51496ea1ccd43d2757814ddee91a8581cba5563805ab6b144ad3717f4b5b8041f5f569e342ccf926bd61b10da17bccd65fb716b1dab039ba38a177d250f2e96f44bfa75daf21b28abca61794a3479edd7a30f873ad14fbc6bb8c33a10292b12ec468d6203c2f06bed9aff8d8ba6dbedbfbb892dba0a3bc944b9b835e6c6a8db8d181403ec55e17afe5c56304951b67ef867e4e0d5c4adfed05f6cda33b0fd)
(pk 8 31 0x14d3a098cd87779ec3eda7d4d156c433b0b1dbb061e4836bc2617359b27bfa8530fc29d15d69da5f17fc8f3af4fedc99df168361bd7a74af5042e6b0bcaf3b66bcf16b504f9c7f264ad0026dfdfd68caa9b85c76f0e17a03fccd635d3f10b4a8efcc6b99a9f8fd620ff6256e13b5e64857f6c04b27cd7f58b51da6634c5d939b8674f3e70daf95b8d5bd1035ce4b2aa88b542138ab4fc13d5ac49d1f8cf3b36cb15d32eb98525881457ba73999627d0d4d136bc5d26afbc93ae75b9357fa7)))
(br 113
(br 161
(pk 8 21 0x21198d74ea4cacd18566c330cc34db6e346f641b9a31300d9f95ae8ae4905eb065edc4e072eb4a932bd384d9b5f35a80afaa50cd02f349c03ab0d182e66da930bc0eeb43df6ce405369a31cb569fdc4fa67cd4ba2b34d5eb4edbc86649d58d70359a49e13bd4e606f99db4ea4c2ad9ee0fb09e66a0eeb143dc41cf9ebd1967e9395c026ace57156baced954e2066cbbca699ccba54e1335175db82268cc3f1ae9d3a8cbdbc3)
(pk 9 24 0x72159b108d756ae2b08964d04ceef0fc0a6d0d87f4d0db6e9ba4eed80b7123486af493e15499fd270ac8271ba7037573f6f9a46fe89aeb4999c76ec26f7840d573cd3e26f7b4ab736ae270898943f3be9cad0a5768ab8e65e1a4caedfd3f034cc9fdc678dbb32ef8f1db95ba515c4e0689386f0addf5ce336f95e900e998ad8d1fd24badd8cbfdd2817585cd7076c30adb5f7484e335bbae773cfed10e936ac859293ea72bbac85b766ec4d94dde3526e72e9bb2bad24dab1a3f39f9f5546955139a4566b8b8fd0bcdaa77db43d3f4cb9cba572ab76139a680a03597484c5727498ea35c9ab0bac9f0ba05a92679a55799a8350b584aeeb2c93e49ef54e63d48fba4d76ac9acb80ac701ef9a52bac03db5bb4373834cc6fb2954e0fb8d69c83885904b0839991a9d75e9fb1d58d1bbcfdf86585a5a721f5f9))
(br 109
(br 126
(pk 9 26 0x711974ea84ed8713eda32496a711b62512b37a7210e3872d927614359846d996ada64b39f67a843eca9543089f53a692604a3372160a53b39b289ad4fde6acb1a703c7a3654143a232e8633cf29ec4a7ef5092d5c1f0ff9eef36f7c57216a7429ad3a65d329b6e00f53a6d84636b427589a6da938274b199bf3279b4632c34c869be8d3cd955e8daca7206b2a1ca86dcab880fe68c268d62ae652b9bece2bf9a18d1e7866078e56276ec1e31f29184cc8696e5e72f3919703c5df3697ed92a050f9acdb493ccec7ed4c8e43fe991c99f28cba34adb101f2f4d29be0784e6386a0b74c3ab4ae6b63998ae736e5b9aac3750d63a4e1ddc4cf5717feb427230b0e0d43d2f4ed87c1d1fd04276fa8703574287c39c832f5adf7b52a0e036b6c407490c5d3460d12d690c3a431983821dff0e0ccd958d18ddb8e7c969f0dc080d3672496903c4bb119701e658dd5024fce8078dd50c1aae00cdb64d24ba7af)
(br 161
(br 233
(pk 7 16 0x87e7492c4b03c92180fe5442f3466ea6fe928eb859702d8bc8cfab3cafe76c370292df6d5ae1437ecb14092c7e6c833920dc0c3feceada676c6ae4e7994ce3f27c87c279899e744d995f6d6139)
(br 46
(pk 7 28 0x3ca0b1d7acbbcaba1e7ff8a528a4bdb7db04e6cc5327009da36d078e7562b597198dc68df69f6f0e36b64ad32f7ae06db8439589a92cf1b0284ec4c380b798ab098e5ab19d5cd92f6d5a069dd83c1c69c9ad2055843a6ac9aad034dbf61c5db)
(pk 9 28 0x491986ac476d5b4f7a0524b690fcc6d672a689240b0fb24fbbcdbe6a75e4571976d7db108bfeb8961778cbdc41f8e6f5c0e05866ff9596327162438cc21ee2fb4d917f15a89964bbd024f9b3e6db81e4906e4ef49f79585c26cac5872c961252fb2422ff893526b807a69bd9d0bc3605d83c0ef499c2e9909adc56079526c4f8161d155db01a36f979a5e83ab15b8adf6c0f1b4d85e4951791ca751d866976f14843cb8e93613b2e0779365320140b74135680756c3ac465cacad938279d219a3551b4e5fb1a5198199c6f4058cd45e63b709db3638aa4a0f65d7d93af61be69ab1790fed8ff95e49bd36f78713499ce80582a58cb8dbe46dba76c5ff3ed0ea65c2f06c32dc4e1b93b0e0871b0d53a553ab079db27dbb6210b646d0dbc9b4d91585e0706c349d5a3961ee23ff09805bab11581c03d5472c3ab5fba8a4368f9acb8340ad581dfda01175561927b11598d21c9dc3ab64adc03e9c72548711b866d1b6c56135e9709611b0bac59e6b4d0e2433621016b17cd33e139db68c36d9375)))
(pk 9 30 0x1d8ff9e6ce15b2e3b86b169b28767fc67a487de2121d39ded299dac5d9528a7c73e78ccfc269dfcd28b868df6ab9a6746ec94dcf1c4d2d902ffd8fb6e2dfc8d2b9b2991c77a5c56477e7c29c2d2c72b4d30cf619f933db426d6c9c577133ddb3563f53a84cf610768196ead580fb8adf4a744c0fd715170bf6171879f2482cf646bbd0b4c814d8d22b42d3a879742eb0afec68140235c55838b57a618bfa1ab9da248146d4f455436b26ae6449858987fe13d595db40aedba5b609cac1abd74099892d26b338cf1dba035de69b68e3d276cddb086f7a32e6510834f66bc7b893a65e4fab230a185d610ef7a7bcf33c6e9c34cf7275732494b33d5436b25dad068fcd24fdb7cab5a495fd4272494f8cb9730ccd2d18e4f375625ef406b2f950c32e029d1da9f1c4a5dad2a805576ad7f4d07)))
(pk 9 30 0x24835ba6651b1499a50f28664dcba33f63a487273ccf21e97b2198f93be617c583e6f0f49464bcc2fce652199ed285c72d337aeac1ef9f6e99a6465d899f3d979d785bae986b0b4dbb0fa48ba866667ef3e2b8550d271b2eed03a7266a2dd9255c920e42cfe2ae3433b0c328a77cc2e46ef424ccd7f7f0ce67a74d61379971085cf6951fdbb28c31ae4358476b4ccf289bdc674d2f641d6897fc19e91f28afbcdb41fe89ce9a9f17c4c6f34e88d24d0fdbb3ed5c66704b226e787c7f79d38cf0e41d4d4e835cb0fc6bfe2f8740ecee97f70d62dd80e96799bc3f4ed28bf612e87253d132ef333e2e99b68be92399913b6227271db01fe788594f692deaa9a50a665937abc5505e99a16dd9fbfec3a8cc044d57a341d73d7c017e6d92168c3e1072fcd0618b8c9e793b94b899a89713b69876cbc3a49f1be9c70b49bc030c261f76c966359d32177cfb4bbe003c2dea88ccf339738d717fcbdb2ec33c657eb37ceda84baaf268bbbf97d7f)))))
(br 109
(br 143
(pk 8 28 0x1efe4b2393586ea92bab5350f06ebd3dde1b4b0bb7cad58ef4db5b95a6f5b9b5eeb10285c3f6fe39bd1f37abf866b71fc8e93b19255344de9bc2fe47dc95a249af568971f1b31aadb89ef97843fb84f6ef36dbe031b319bd44d61bafcf16ef3444c563f66f608abe4037179345426b115bafe2bb3e01ddf258edb3861e3b63e5111366f4d59b2aa16035b9b504d6953da749f238149a570abf270e1c6687d792a4c9b1319e591d9a3deadda52e8cc0ed59340a6336eece1dff3)
(br 123
(br 119
(pk 7 29 0xd837a669ae9fb1ff4eaa437de6b3845c178257e1dbb378def61f9208cd89b5b611c2ef68df6d06e43ffec202556e9b4d15bfb01b764b3dae4922ac82d876ec067bf3129974e93e6c85cba3b5786a9cefdf0cc8d1cd6b1aec2993be0857bb3bcd96d6e9de03a9ef9a7442e26a4815277db6f126088ebf4904ddc61707a4e178346b2ffbf6e1593be6b75843f13)
(br 194
(pk 6 22 0x2b4ddb08ff95cd685a850476693cf7d94dec6a30b7a35726c243d646ede9accb0f8cb8199d42829d3d92cadd2a71da6856ae0e7a36d137c8466bb76b1)
(pk 9 33 0x1cff60157346938d9db084ca6d72dea9da493ab9974a413bad1a34b087dd8375a119c999bd2fff34ad1c8b08de9f20791a544aa15393e4d40a74ffccc3e197f46ba2c266ae1b390f6cfe38da571cc3f5624af5cccd7072babf8725844724bf894ab06cf5c1d43d5adff2e8d729ce27b29527d42058add223df2750f7f699f09c4ac69b46b8e564d2ef5385e953395e954ae6d2342e4f9df44adde9a77da33bee45ff7619fad349cbed8c7d30423570dd51a4f9ac834ea2b91352f57f6f073a44c565385ffd2b906b1a552e8464c909558ecf6ae694b34a16d18d1c9c364d5384633d24fa746fb925d68ef4ee9df0346af4c1aae3465636159bf4b7c1795d2d7f1bdbe26119af520e0bb5a0a5c61afb667c7255790ccafbd3565fd2c262686c3f726e235cd6370e783cce994a84d4e4b9bd9d1295bc21b4f9548c5fc4613170cedd726519a4ea900b5a552bade0a89accfa406a5b6842d5b64572b105026b0ba749f1b8840596141de8bfbd9b47b6c88df36219749ec9ada5fc8372039184771099ac2f2bb79c217f0d0bc8d0165742c666d8ffae53a35c77243f12f0533ea94dc3613497cd33fde17f21a20162e798d712a6ed265c2f2bd6f56eed9b4de6c99da3af)))
(br 119
(br 171
(pk 8 24 0x3cdb1fec96333d866a66936db0ec0d5306c6e0a7b50e639112dfd88bc635b6817a967b27b235d7a2285bfb585970ec58e97b9b25bfb01e5d3680866f33dd34ab01b613d94da61f49199db14d2cda6922af4b0bdcda05069a4d33bb89a6e334fcb9d7aaf5020dd3e69951a37b269b141634d2b612992c443b6b20d106eb544d9112ff371dbb127d4e35e787f56694a8373b128aad5e895d2ed94ed620e9cf29d2c6cdc8f6363fbb1bbfec3bc71bdf0d9b24b699eedb5e1d9b55a56a5bfb579fdd846c4c496d00a3ab11b6dcbfab55e690509a5446330fb1dbc63d850f00974ffccb81c0a6f2fe19a5b562221e36055786837505c70ab2253b7866975adf47)
(br 195
(pk 8 41 0xe5f98406c21b954db364f6dd2349735ff1ba8897f158ed5eb7539253eb1155fc66c05b0eb94e85cd6128a59fd3ee1b64b1dbb7f616101f8cd88e718334d4afba3a214348e779e3fb0cd1c779ff34ad3309b6f2b46ddb0f81a170dc5563ef9aebfedd1b37a51481b9b6ef4cedf5e95a69b133c6c34052adb81ab7138d26c9a6b0fcc962ba491128709df6ccba55ba03dbbc162eeacad472491d4e65d8eddac5726f01e5595a2bf79386c6fd344cf3787f7c0cdb73c42956569992e4fa9cafd2c726654d8af77d271bdbe8e0354ed35a44cfdd81b6219d08ed935026580f2c5cfae6af2bd4ca9dbea1474429d5c93e7bb70ede9a2a5)
(pk 8 26 0x4d1341367d399e7b58f08270a67b5b649935ef9ffe554b87c0a44d35e3fb9ee7be39ae6f5109733fddb2a2af9d0476ca8e3dc9711375c4d9e73dbf8e6ff5e1719e52937171b33c4c9bcae3b740a6e40a7b9db7d2f3dd5e9eed6a2d3d293a6214a92ccb95ea84766611312b74d961d3aa7330b3f4925a45c53e7b58d26dee4d2e603dee2974a773c012517f23ca84d36d904d37a7348a79ecbe38cfc7268da7c4d697a363814cb9ed45a7f347b330b49b1f0ac099b67d68d76f29da6e4b104c4b5a178342b2250ec383f58ee9629606a982712aa98edd40954449a4f943ca8375af32b534add237ee80b09c9f61d4468d2c041fc9a6c63d6d393e26b7a846bae4ab154b8e956918d1b2e36c26f26b67a1ea11ae56b3f4a749f04e9c44cb84e95d5c9c1bc7dfa9)))
(br 111
(br 105
(pk 7 22 0x3af5eeffcc6afe97a878cba58bfbb61331cbfe96ab15fe7c78cda36deb4ac725a9d2f41d7a35516394ae5fdbd6f31ca52bd84b149695c1e2acffdba97a93b1c044b076350f7a3d24b3d9ff9438ab5393e0ea75270684c0eb0c31ff96155f315dee143d8c943b91bfab8deffee22a95dee93b1c86daed)
(pk 9 26 0xffc2323bd73c478297a5121e533329ffa94330d49c7fe0ee399e27310f3ca549c27c1e3f8deab8353297b7ae19c3c330fdda15f3c26df6ec7f01e36a38d1a4cd454e36131fd8eda0105d55346dff6fe012fe0dc9b161cb0868dbee26919b6a728f991cb089e7971debf63790f2dc971383c8f29b69baa57bdbd2a76ab27c19fcd2346eac7f324b2dc8237fe9a1d609a4664d2eb680492aa6908cdedcbcc9a6682553465dd290f1a4359093e6d2552300ae58d584346da5eb1a6f5bcffc6f5d6f8afee63b6a9cf5b95fc5fc86ae8e33d558eb893e2ac1add25b764d5cc9c1c86436eef47febad292c5d0d1972ac5d08ccc55ab9bd11b792404b0bd915c0dcf1bb1004cac52a727d54caae076d0a582512191a0b74236f36b4c234b33e506fcd160f332b904dcc8cb626507edf0c4c58abbd18966d04de6d5fc5fdbd47196c7dc2a89b490c1c976f4badd23bdc960d11ae327af))
(pk 8 25 0x17f05206a1e7a647f3d8846ca71f338339b0ffc3d25fdee1cdbd3ff1087f29529d4f815c24b8bfb7a1f53bcccee12945fc36e4ef1cbd371396a54a9bca77fef73df4ab714e266704ee5eecea73a996ec7115ae5042737e93c6c68279ed28cbafe7ba74b2cf95072b09afb201f4eedf6cb9998263ead0283e7121dc9972582625ef7e97bc28db03ca21f361e6d6adc563fb7472956719cbdb295e30a4ef20e7942267b42dab34ca9723e4a1b2835a3756ec6cadb76eb4af9f258cd714a9723e02014feb94ea7f4eacedea5fcf64269932c0587c6c67df3e360d508e43e1486d74f6778189d053a654f5de8a7ee4f9bdbacfca175e12e69d4ab9697c7)))))
(br 106
(br 123
(pk 7 20 0xcd1b632327d8d25ab5721b82b0a04df5fc4bdd94ead4d2b49633748f8466b80e7748d0693e5935a0894763d4d03776a33f6d09ada1ba88ccceb0a4dbfe48797f1e89f36f268ebc1795a17d7b1a68cba0140b77bd)
(br 93
(pk 6 25 0x375659398de132d84b079bfd57233dd91a6ed9f7a334abfa895e37affba17dbd9e575852f376d18392fe5678b56187e40a0a456179abbc1a23)
(pk 9 33 0xdebd59f95077678df35615703eaea2f9aa94690d9a31bbdaf37a13804cd25ae8757ec52d078471c6389bff7bd43573342e9d3f66f6e496a0fdd0b957516ef7ad18e15c9bacd25be6aba09bd7f21efb4a639699409f2fa98ddf377bd37f7a8b4a56eda35f0cf8239fc26f648b53ab9572f6cde8bb4a43df21af8756f46bb7d73bf8aaba1a2a90c5abe63919398ef534a5a67e56e2b0bd02ad118552b74846773d02b95108af807808a5fb667e996f520bccccd0285c95014d26e4e356935c565fc1300748cc2f8e09e9482cddd33f9c22c749fdcfb6962a59a15e3ae84602afeb094f8e67cbd31c0532668b08bedc336e9ae10f72352d0d1044ba4ba057388426a73dac2f75ca88d88fe6863db9a4accf67c4663afabccfa71b1ae44a9333340a5d5c85db212fba95098fe67e953a4ea2dd99a67b766ba84af362fe7a3563b763d738fac2f7365a317fc9a4d2232717f4e91847610be471dc267a4ae44ccf25db24e9e807888fe2b7b3af5a313b079cb08f4465f709a3f9a2faebcb794ec7348699a4fae4dde124fdc0b7757f2943e6cf39c26de77c31ba4c713568cc1a4f88dbfbb3465def63)))
(br 143
(pk 4 13 0x12dc2555b895ee6d0f8158ea249f749e6f)
(br 169
(pk 9 31 0x26b494a9d2764e13349c873725f4975e551319a3699a82611cf3d87c02fb62101e392b88d971c2b4718e52e902bad4e2327d72dd69b287c14ef84765d2a727c148d74902b4cd463b7409b06beeefe173e61f086d47405b28d70295adcaa92eb3b4ae390fc9a93f78bfa798e6393d616ab88bf90b9cae3fb7dd615a3be694aca1f934ed1c8bc5149d24d6eda669cf219b0bcd5dedd27faa5eb565f0eb8d5848eaf3ff03b845c73cbee14927d346b829758aeed234570ddedfcf1a04d4bf815ba9393d746fabcf257cf05265072f927769e4d9e48dba79e12342f15c35b9ab76ef27998bfa1e2fe9e469da23678db7c7257657cd295ea1f9342bc7ad08e5d00e7eef0ce493a336ea9c37070ccd70cee4a9826542a49c8acaf7697f15776b77ac32793abe57a79a2220a55bbd)
(br 113
(br 159
(pk 2 1 0x19e2f63)
(br 163
(pk 7 23 0xcb272e96504cf11c343ad844b67ccc479d27e7ec8d3b50fb920e349344e7eb28eff9638061494a1dbab75f7c3029179beb928749b56ad3512c2909c1a33dd8df0767ae52639578341485ead2bd235b876e4c8d50788d45be67d274f11)
(pk 9 37 0x1aeed8eb88e340b19de0a3fac2a279a7dd62133b9dc292ca0d01d611087cce65a493e5953b2a8ae2eb4ee7a84ae3b4347b20e93b1d71ac2ebd77e7b1a012e238a16aa67b565d19b532b34557925d95d7a92575c52c6f8dfaf5826562e8265d583ee35a357a46e1d53adf1f0a549c56ad06b1f3f763cf7d4eb30c4ee7b9dde4f87ca324d707ee414a53803a4343edd92e55cf86c7259aab64cd267c976357203aaa169a348cfc996e4cfa75163a1606eec4b909e7af40d4735158d58c5c0fb18fe177588d449f70a499d94ae0549a78ef2f3e3e35c8eb0b9c1aa2c64bb718e0507d2d42b9df4988c674f268bc0083307c7d29534eedce1f31c0e50e67ca523b9e9c07661a24f8cfdc99aeb0a435676bae192d026c9a33577add5b9f5e335bb007bb466012a87dd7add841f274095cd1b1f3c8d5b835de4f4dc939b1a73d714dc14b564d5849757a8a4ed40fb1ae5ab0524d57b9d717cd2948d51652ba4f5a2325b68074cdea5dcf355b1aeb7aae304cbbe7a31f639abbc149bf72179c9c2b71b73ae46ba056157a89270d222783e4ee96791c69cfb0a9ccd33cd70dc983e4776eb5137c14aeaf65d3)))
(br 159
(pk 5 16 0x23113d8dbbc1fc5f8ec668d726d49508d70fb295dbb)
(br 123
(pk 5 15 0xe1df410f99f5157aa45e68c57dd8cd271fcdadd)
(br 94
(pk 6 28 0x52b6ed2763a388dba1f368fe137a902452481b08cc63a26ed792e37dba22eb11abcadeb7231c9656224bb75ea23b717fdeb295c3f269da39)
(br 171
(pk 6 23 0xe70b9f5430286ea26bdf0f95a0524ae6d1ae91f1b6e41f5fd940a86eb2fb5679b7f3cbaf50cc8c6b8c66cafbb6f43f269da39)
(br 179
(pk 8 31 0x1079c57cf33fd6e2010166d3b61b867ef8fc7267d4a1ceab3380e2e0fc5593e133e49aaccf49bf722e4cfac08ee21dacfc93b7a417b97db939d61ff1b798884da7e68f8cfe704dba6ec232e2300e9a35d3a663d8ed80d42a90e726e22aafaf3e10e330e6392b87c76e7d29327472b09d4e5ef9a7849322109cb9373bd0cd65cbe39039272334de7ca506eae34f99d5ffe221f95ea084ceb5c6d59fb474269388971d39f5e49758e23cddb474067653a823695d59e7873cd3ec697cd90992eb93edbd55267c88460ed79271b99e8f963adcbfb4cd42f)
(br 163
(pk 7 31 0x11855df1db854e210f93e7b4fcfff1a4d4e9c293b7ca1ee29300db88759346a488d7c93571c8ae76dc93a8e2fd8403c1a39eb13faf67b8424ee2e17693b4e010743fa4af49b934d08d733f9caf1727100975bae0f42b0fa53ae167b9d2534933da8bd188e4603c47b93b6d5636b0bac0dd5ebcd2764c293838ae9f92c4607239a4352700af99f9158765f5fc2352c363a05eab7)
(br 187
(pk 6 26 0x2ff7293e94a98f440ddf2e79c17b6c6b91d8cae054331d55d669337a9a59ccf4bac270d7822824f99dce8656cf5849757a888deaddb72ddbe1327c6b92e1f9b269da39)
(br 203
(pk 8 35 0x99a57c4ac693e00b49352f405a9c6b876e92ba4e6973a941d2693e41a72bee307268e4f440e91f314f453a5ff275cb339beba49b093e4d1aef64df03b274be7924971ff2c73cdc8ada61163124ceb095dce4d0fdba2125c7276b5652abd473c5e01df2f5cf75ff7a33649f0192e35c34ce926fbb5ba73b34cb99e9637f3cbfe7923512892f273d46e22491f35ff2fe67c570d02055bb4cc66c3cf98fef51db9cd6e59ecac24b9346be78879e3e670dc6da6637b)
(pk 9 35 0x67fcb76b70b095e799c971b5133e49178c7ba2adab7db34615a5f8ef51559c8f7f35a6218b92f7cd27c6dc2f54c9accef46178156fbee72b833b64f65c4d934570d718855e6b490dcaac2f2bb4c6f8d9f53d85ccbf95e7c37273487ee58290b8e69cdf4bc56812feb718c5e43dd57e79b4346fc32bf3c44aed34700b9ec9ff30524d08fbef5cf6ed610dd6e055cc331a888b4d5ed9230dff2077d4372a8d26725c9f0d269c99adda487c570dbf9e357a89b40a812ba4e415fd740ba4727c5ac692e0a77d71a15eaeb0d3ca34e11b9e45c0122bcfb76af5149db21b3d526eb0524d584973d94973abcdf379edd86d1c2f820ebf36cc9dc8156ea50a51680ff2011b7599f02ac20a4aab90dcf2728536c8d15c30f85e57579ad45b2926d2185d329d3595d25ce6d0fabc9a1aba751338056157a77cc9a3b748d7cf0be0b4dbb18edc46664b))))))))))))))))
(br 165
(br 110
(br 162
(br 126
(pk 8 32 0x32a7d370ee495e8990dd3692b9e64fb2a483b369e57a2369aa59c27a7fbdce6b19c6da84667698b4ae6b73b1d94af4d484bfdd39685c757503aa4fad61b8dafd27352e71485dddf335a6252bd13e42036573c10b86719a7d52ef4fd1e57a2101b9d25941a6ad33354c93b78df86b627867df35b2b7f35c71b4fcdf5b698f1998ce0a5334db447711715b015624761fd1994e1e1bf7f7a4322413d)
(pk 8 35 0xcad32d965240a68c1543dd16f1c7986fd8450c7ae73460525dc46c2f779bb7e33589b4ce173588cd514560deca8679a169bac7d18abbd691bea4f402dacb2939113e939b0ba4834ced35ffd1e45b86231b0bcae6b779a91199b4573f0893e5fa1f999c566b352d37a4211f53ca196d4c9e770cecaee2b03b4c2ede9d9694fc5fcfdb4aa0512fe8545fdd6661eb78d5f6d71dc2646b14313d4cb61e918f09e926dd6f2d27912f280c5617a4e862377a483471856f34f3cc5364fa54f99bbf12c5cfa7d927a6b3cc56d48a446a4f5309e9f019d7e6d22b5b9da34c927d94979e7f62814fb61a11a58ca719a91b0cca6a059146cf4b89aadf4cb8f92fc059680593ccd16814566af19145cb5df5ad4eef5e05d9cd5e51d129d97993e03e9df))
(br 158
(pk 9 32 0x19c958b7f3969f43c6b65d2d3299963527aec57725e8cefc4f81228096cbfb112de728fff1a336b64a9c93a5ce6fd5877bd1da399cb5f8047685885a67b2b8ccb6238f04519577cbb94c4f45fbab158efa64a0ad737a1e0e01dda0a23cffdf50f4f29a1a0ad73796fbc3eb4c2e7b433b45b7e6a85a2c9357e5b47ecf2b16342faf47ab456052d94dbfb49b67e3bb7a879a9bcb62b206c4a36390f4ad7539d4795fc561d52571dac5f4da532d8eeed2c45b3f43cfa0e95f1c9e82b5c4e03bcfb9a66ac6586063b475373533b9ddc77f724abc5d0a49d2a92d89ede97126fc08d03bb6022ed7b2a3c35a35a8022735697219dc943c13039cf0d1d42bb479c927d9ddcbfa924fa927dc2315efdba82deb979b5e4ce8784e9eef21a99bd4e5beb17f94271ab3bac0a214dcb25b77b7a03a7bdd8ef22d739bd0a76a9c97b70af56da605169f71d0b369a6b74536a799a21339db2dfac46530a4ca928f5686e179abea196dee6b7791)
(br 166
(pk 9 29 0x1ab39ffa8adfbf3644636e781504edb9a0e01feb0e8e99a02c0a829fbd49e2743d6ba187e0d479aeed31e9db73427798cc2a0543d056b8390b1fd796ea65b124272dad707248a8d39e6172cd9475058779b1487ee7f20e8098fda61741af73a3a5d435db911fcf2770adbf0743765af8a570fd807d7b9d962bd5be537911a7f0c57b733ccc7779f9f10cb71d0f2bc14a9ef2290b569e9101524ee0e08a8cee05435fdda2287379c1f5685431d92d3f1699eed358bfc92d8fea90f50c8807e0f43c96c522265369da080fc87a1d73d24ba8ee113d1dfca7ead1fcdedf1f846dc92829e9712e5aeeec5236a593c7501bcc7f175438f7d82b88e3279da07295521749c1a31f96234cf7e78c26af36c2f9e63e611dfbed4dee72164b298eb619fe8edcf0b24ef406fd2156ced9dba6668bfcf09c0676dbd42ccd02c3cbf23117b8f429)
(br 156
(pk 0 0 0x0)
(br 105
(pk 6 23 0xaa1bd4a6c70dcf3bd00f5b03bbd1e0a55be6178f4437ecb6d3052defd589ac93cd3927dcf36e6f)
(br 190
(pk 9 32 0x3fa0ed8f5bf4ba052bead3f3ff0bb7a27b5356bf8d5afe663bf91dc0a570bfacf22a2b0d86efcf60543114bfbff1d9ec23eb770a9b43f6ee3deef900b27b53e8bd78d325159dc33568ac7a12c53bbf6451788bab3d73ea7c6af640f3847373cbc6570b9e7d73ccf2bdcb7ec56fec8a6c6dc52a97593c3f3a83356a05bbd66d15aa48bf54656afc02f52fe3b3695d8e19a7aa40bbf9e4a3198851476f7aef35568acf2d59161657a784b7e10f38fe3b770462a4f28c96130b9ad4bd4b419a3ff5fc2e3abb8037e347bfc51a35711571fa156d1dc1481518efea871e1fc0eeb0aa3c375a7dc7159e4cf28d528bd70d543b8b46e1ab4f466daf2797e1baffa7911965fd94a17be90c340aeb03a04f2daad7eccc2211b42dba3fb9d94aed5c50cceb77435fc45cc2252fef27aed116190de73c07fa78d0b218a8aca35302bbff03df85dde4165d0dc4695884b8c30dbd9abddfa330db523d9aeb3ea1a99f5977a3d0a6499edf278aedcf20a5bd24959dd6c5b9b50c46b9b7436a6149e315decdb73817cff21dbb4963b6bc76bb9de9e6ba7)
(pk 6 25 0x4332a8727c561767a7da6cf3d85cd38586eb890cac05f19bccd926adebac86b6823ec336a0ab9e306e49abad0b2333c4a57411d99c2ed34fcd4b6fb6b15324fb8a7be3d)))))))
(br 105
(br 113
(pk 5 12 0x2bbd5aefff4179946e701657aef31c525b51b)
(br 137
(pk 4 11 0x2580fdec3365f6c6ce149cf3db4cae15)
(br 119
(pk 9 27 0x292bc767b9cc717fcf518b5a64b2c4cf5192ee13b61efb634afe2aad14afb603c4a1fabd72cf02bfb3edbb657bd84ed742c4bf2019ae01e9263899625b95854259d3edc2de4bd0b1f76b8466bce4b03fcf3d86815cf35e4e3502b0a5aab42ab5dfd8bfaabdd42c6b8ede683ca95ae827af73cc2ab5d04979da6c15f9aef1f6d333c7ad30297b6dd639ec7f6f1b7db2583fd684cda1a02c1af24cb2a5f62f80b378523d25ec5321dbd2ef35bcc9f4cb566f018dc104c7f3485282366b03ae532f34bc5c5f643d7653bd9a52f1ed2e6d1502a82469971566dcf53ae49f20b4c9ac6c9de1f73bc9bbdea4d63d3bdbc2a4bfa3fa1aa5505faedff6f25e1b97c97b5dab54a4952a3068de926902d1d009db3b4560a73ccf09a64d683270bf6ba4fce25eb4963ecd86cabdd374d777bde29ce136e9e6492e35d7277a7c9fe386ec42ee4eacb5e74d6739a725ec156afd19240b7082715ee4100f6bb1ccbb766ed3017a4ef6f038af92f6b8be0e922fafe3ecdde15d87313fc74b085c72a9971c65fc4b03c6b077d959de361496bdb89787b55b)
(br 158
(pk 6 23 0x7d65cbfc973a4977e5d617a02c39e4351d4c85ff9df6b12bd3cab8ef7a179e4f3956c3bf734b7802ca315bcf28986eef35)
(br 126
(pk 5 23 0xcbf505de02dced5a647db52b41be66cfba53add378f6286cd73db4cfab1f77595d0f)
(br 111
(br 163
(pk 8 24 0x2ed0c0c5b7fe5f58c934b6e72e1da1563562e74cc92be5379737b2c924fe0feed589bcf6b7e14cadca99273b1ba617ba5ee1c728ed3f834ae6f3d8ede13ff2cca8ae5fee2438e9c3d65ae9f356933a54ae2d2b29ffbdcb24fbacf6761658edd79a74ae6f769ed95a535c9f92774964f80f0c4986ed2fe54b9c2588e4f94bfadd6b8a892bb5baa43b865963a0fd3850ec4156f16bac4b53f3f645896aab25ab8cb8cbe56e894be6cb1d3a823b58b84de86b6fb)
(pk 8 29 0x31c5fcbb925f2b85779bf562b5d05d6983ea476d39d62654a1beb9cb265db8a751bea60fc7348d87efa9720bcf34df60aa7c49e4a0ad85dfd1cf80f3db215203cf63b9d0b0161bf996cd925dec015b90fac6b9b21fce9243f24b4e78dbafdc367dc73ef84105e3a6e6d32ef9add33e994369aa4d337f4f476d25d64f9ecfb53b842635dbc3ccdeea3a8797d41efb667c1bb9cde65bac9f018d8d743ddb259b279c32e36b8d34e81a5cb9bec93d88ec362b8a83496b112c0b33db239f67c4eab9b2d33b14b0c016f1257cfb7db31edc96f7068f62a3cda94334ebd7193fd0d8719bd0f5aee7d327d71a74aac6bfe7651a7eeb990ec02c373b67d84def27376ddfda6e869a6963c6cfb9d521f67b939b0edb26aec47b864eb7ade5))
(pk 8 30 0x33d6bd8a295ea6505f6dfd9eae2939971f70f1b2d72ac3724d26b97f3492cfedcb8e76d59db00f85a3ccfa60fd202cb27a362598fde8a9389aa49d8231c4ded9e33d2a367fe7a7db844bb733d2e939db06e9f499b9ffe00f1b1b8ecf6cb26be190c65f484d6c5f1b09f3a7e12ab5d3ade94a7fe8797f016b893ee104c951fe180f496f4bfa16fb1f6aacf46bfd417f62d49cf6de652fe49364bcde826b7797dc2957380626b5c974eb51153ac71d84c06fed27d5f94b5f84f685b9d3f1b1aecff70d9c74143dd7ab17f6ae151626cb6cf6f5fd87d9b09b49dae7862d1d9a8553f5b9ec961ad3)))))))
(br 100
(br 126
(pk 9 36 0x11e79c52afd06e7f365f9217678b6d4468cc34de2dbea2b3c9f571ac116b746f6d89ecd1f6fde67b379a8b618df0f19c68c6cbff5df4e5fce8ae3ed9ff5de6bbe33bbd2a3686df3567f58926c7d86e49fcae7b67e388d0fe57f30bb4d3f354e9ecde6b8d30b93c92d45ac7379dbbfb90ba87f4c768ccd16bacfa9fbd37a03a1a280f27bd1ba1efd0f3518e6f278df9e67fa9f977be2d1f77d6c4f668c7df051a77edba413cdbecd5144a9d2e81ba40d573e909ec3fa773cfa4f50e068ea5ba716ae6c432e06b1d9e2d49f7cb1d33ead99ba4f64f9a8da9edc3658eff39f46fdc0cc1a3fb1ce6b493effe9b5ee8f23125df62d37f67b67afc468793cda0706c7dafd1b25be87a9c5d734cf824cdc99eb9a48cf49a5bfee691bb7fa5fb78da7d88dbab735d8c922be93d)
(br 162
(pk 8 27 0x7ba4a64f4fcea0702965727ecbf7713d7f31ab95b1b229ae16fcfac75839b6d709e96a95ae862501b4b740a077d3baa88c5b432aa9825e1d3c276e81c4a777d1194da56bff6c78a78e0290b55b71bb14356212c59dd2eca6555b692df1c5973b688c4ffd3e9b6fc7db9923edb84e9e693bdb45fe284e2fe6de73fbdd1193e6ea784cfee48dcdcfabf3b8da640e5b27dcffda36bfb2d91aa711b784b6abf7d14edea58c5f8eac66cac4fab14f3ebb8c76e5b9b043f46377133eab86db14797f6e9dcfa36dd3b89c8c92d27a22bbdae7d11c31dfac4136a635efaf2bd25dda9e3698848ade5ae7a825be3b9cf3541efec0a671ddb44617807abd628b7e5ff7b7a57437a969f4c62d76dbf0695deade9548f5b6f8da46b15f)
(pk 9 27 0x27fd2a62b7cb67d5fc69fadf45632282827d62db7ccf6b9dedef50718cb4070ef6bc51aebf12a3a65b0e4fbd73cdf27f0ac674334ef5b631b1ee18c79e16d8ed734a757e66ad731d797e5b3b8281b5b5ce2beb3d4e132ca83c8714cc73f051dc80f5384e5ae41633357e77afceee7d5ead18f0e7ab6749ea0a4ff7f0329ce273ac8dbb618c973a21cedd880e5550796faccf2dbe9ae4524ede6d2db710bf7ea546d7eb94f36965bd7a9dc82c2bd19fdaf1bda9f48c4f5f8d9d4faa6c38a92983bd446772ff0ceb695b1ddbd37afdf5eb9e5f94c07698adfc7f2a8db0e271b5d64b9f8b56324637d5f09e353ad3dbd22a988cc675ad92a02fbe6039d582c8b0c86de1e84abfe3422b54fde8d27119b4ecbac1ee43b3d6518aa4a03cdf7e05ebfa16279235dc2a78f)))
(br 85
(br 119
(br 126
(pk 6 19 0xd4f1c953806b4adb12aa097ebe4f8937f9e11f386f03dfad80db12e83a0333ebb17e1e6d452c59a3b4d7)
(br 114
(pk 8 28 0x17e39ca30d634ed8dd51ed2afef469393d8e668bf7391f91fcd5245d529d1fd32212bd413593d0b6f84eaf3346ff314455fddc01df9dc1ca9279973563a08cceef2aa034347240b5fdce7b42c0e551fcba66bfb279fddfb1de5b4c722f9132bc95bf5d893dfbcc7f3ecd470efe43ffb7725c5fcd63d7c695bd5e6d3468f08c1516b4b991a5d0fd37146bf0175e1336228ccaad33dc7835e4d35fc6cd7)
(pk 9 39 0xa905fd2c6c062d8abfaa91d4272a9f5769d11c935b9c7fbf5ae8f08e4e4bcbf6a03af8bfe395e3d42b846dcea9348ba64d71e1dfcd462feb6017a3118cccd1ab5fc7e859bc75638cd3fa74366f691ef90e17fe66afec166f19804d63ab1c463fb4af8256b725519fad23c4f25046b6b80e6bc538435dabfb0296c6dcefa76da67b5fae6c458a2c937a3dc282799b2c7c84e9e429a65f92f22fe49b0179dc2fec7fef22a2f6ceee1410a9bda6df49d7e3f66dfda7e4b5b00b7f1d40e89c1b15e1300b510bf6b5da40e70b780e6ba08cd5f2489cd27adf8ad38f2a8dabb125b4dff46a5fc6abed2ae53f54a49bc7adf25b4d7efa09d7762357a3378df52e71b0abeb4dbebf231b5f58ef2bf1b4f7d86f1ac9e77d25f17e48f443145fc77920e1ae6c6a031ae939e450d5787a0a28d5e0127aa914fe4ea3da4bfd69767b31c1a47c96d249bfe80ad2462dae5a5253afff5c63fbf5dfdad5aa4427645a4b28c7fd3769a83d0f3d8da169920bbbfb6fb3f9ca96f99e7b16b7f91a9f66f738fe017a34792f5888c96a949cbe2a97)))
(br 127
(br 112
(pk 8 30 0x36ca35fcfd8ea7fe5d01e01695b4272a814063f96c2feaff9be4b96acd42e2ad32db634ed8f5940b7a855dc6bf8050b1984e65c94083c6d1a355ef509c0a17bb47f0d1bff3625f7c6a07145b7d0cfcef44de28da97937825b32e4b03b7a552ed9a3cfd4f04da6b4054c6dcafef502c932cb29387e4f09916163682811472a5d8fe5515787ac70a4e758a85d0b09b05b9cd6ad12c92e8ea5b1fdbd634274153af9025f259a502457fe65d7f00a4e66bc8bfef8bf99803f7b72108da5e25cfcaa1bfa358235151f34d62569335b515e729d6f29efb34bc82d8a455fdf76b80e2acffc274fd6bb7c8adf7d814f2961523)
(br 161
(pk 6 19 0xbfbeccda62addd6b5c236a75cfc33b91780b25a19f476effc85dadfcbc65c5e68bcfa2a4e64f97f32e4b3cd49de4f1beb4c5c15353ac4cf68d5e4d61767bb46c97a16f63d)
(pk 9 28 0x16b82734a74e8dda5ce486eb446738986e9e6e7b6570904ffd14b4965cc8a0097c971fee7248af2e8cf2cf9e40f197ad21f2c7b451f8be273ce949e4b13c8c13b5f5603f1b27565d99f36a4e65c964f7cfb4ab5d144546bd5726a17a1916d75fc4f233ecd6ad2d7b70708c5fc1c02a719b497cfb7ec0a17c97d58cb97c6d6f3725ad8499d53ead7ae2561c9266152a92eb724e50fc9f5c9edc265d21657f7c0bf4fad29555a86b935028b4ad79b4b1a2f829b4869dc75cbeb4a5ff93ea7bb43f5aeb73ea1815c2de82a4665d79f6525bee83c1c56c06f92756c495fefd8e695ab7a79230b6bfbff17c4e4b22a789383f5ab7561f8f20f6b9ce926a6b709f6fec2f2593cb6e2118ed4b9ac2dbee9118ff256ea71b2cb84f64fff6982ced1db1446ca4fa9cbf15057e84c9f9fc959219a58d8464b9cf84d371b5fb2f93487b4bb281c07bb4663b7cdfd8d92c132322db8ff0cbf1b25d6ba549f25465ee7247a0b89b2adfaceb0dc93b607697cfb4a746e5ae24fa9c968223f5cf)))
(br 137
(pk 4 11 0x798fe9d3ed940e4b5b97f6927c5)
(br 123
(pk 8 28 0x52df396576feac5c6fc4214a29ab230ab5d85cf6b12bd4ab3817d69763d4b378db0f2fe4ff463a2a6ff44c2358b5065de66d9ec8d2ed2a13d5a9c9ffa333612ec4b4925d9f46c9f5384e7697666b925cb27d87e5558f901cb3d6e111a361bb7c65d28eae402bb6f46d35ccd0d71b8a3b4af5a5c8db50524524b509c2636a76f99736954bbeb8f17e65c26ca35dd67b0a45adeb8496366a76db823768f4ae4b791b709631f3f)
(br 121
(pk 8 33 0x6c57f25d9553f25bacfb3558bed9ceb992135387e951aed26a4b9f71493f5a600c13ad54d5b79d6bb359bd7b1d68752fed0392fca1b5f1e55ec47dae3bf1e093156b9b2a97cd66f0bb4cbb3dbfb5bd0defc7bc658a94f212e3e1b2e199767d9a9970d1db1a924d92e218a35571db9f9973561a7b22e55fcf235dbd5c9f69b93ee10fedcfadf0a4d20d0ffe4f900e9c9f708bff58feb90fcfb248523eec4fa9679b5efc0a5be36eb79c7)
(br 187
(pk 0 0 0x0)
(br 126
(pk 6 21 0x19e2b7c6679ab13b6c68bdbc74a93ea77db2bb388d2715c0aaf359756394f649c36fc03fecde13)
(br 111
(br 161
(pk 7 23 0x2b977f40d79b94ed2ca7eeb2a6493e8a9b9e326e73e19c5f324e46fab5cbb2fe49cd62b724a5d4e5c72d49e304ced02f3c6d2b9bfaed24fb623ed54039f89fbb5756b8ae7dbff2182abff99a6dc2ec9eb06d6715494f8cf4e6791df801e05baefc6c43c20d773e92fafff42ced95c05b2bd9a524f48247b3e48b192b5da645f4752993d8b8cb6286f468a9b85cf667b9)
(br 112
(pk 8 23 0x4b85cbdb259f64e3ee5677396bc3d21375b84427fea708f3f3e282e8d926d412fee17d39f507a169905c42ce1bb4fcc70a2f9ad725c373624f5278c96f46e77085c8d437d9f5950c963ede62165439399f1b0da676f0bbcdd65ff4c93aab4125dce5c7c27a7085dec95739ed52e1df07b66f2a176ac230349dd6b5c42f3259ce2574b9e4a08edcf4746bbae19ed9482e7c4ac98584946bec4bf347442033b595379911bf47d84b25bf7a42d0c922e0bbd905be9bd8243210fd1d09995bcfa86cea7b9)
(br 175
(pk 9 32 0x87873ac133ff0c4a0163b29eda69bc922aa595a682135769482c3b62a8c675fc43922fe600abd137e7bf58ad71d7c2b9db9956ba5c4975c32493e366d671506cce109685d0abf4fd622525e48fc3ddbd393f12e54a087ecec7576f5954ee7cf300776c30fe48ab3f27d8e6d414521d3be80c26b5c025dac4fe27504af5252a8532e2386ca1339f36b1c2ab5712fa6f33b62ab6d2a619713f80b672498f0a236f4974695254e948592636e24b9b59683c3b69728c87247f12ee142bb496456725683c77b7a53687e2fa44525facbf93ace3fad758a7efd86576d0f48069bb4c475257a57349ff0b9ecce03c513a0e7f32c42eb34e490a92212bd107b288c7f5f9fb2eb33ca93ea76f2280ef3927fe6ab237cf8673349d6be94fd8ffee25911a6c1fb79252e499d16e3f8e83725da7c20d9e70e4b9facd7)
(pk 8 30 0x87cd6b9cfa16a0f25d4e954137b943ff92dedf3d8fb253a7b652f6cbf91a556858b497a61fd25953ab93d82a02f4c1ace695b9f5bc87bd739cfbe35c5c2324a1ae493dc50f656f4ae03d23311adb5c8041bf403f1a1764b6a549f41539a53e7cce741c3f1db8a3eae46b8b576971f44a1fc90ba9c0ce660e1593a407df6f572bf85d80c1ed73cca38e897b10cf24972bd65ebd59be79a6ed37d759a48cda595c839556bac56e267d4336e1))))
(pk 7 22 0xd22f836dcffcb2d592a26b88d80f0cfbf03e97a31562309d79be970f4fe1eae97756b101afcad46bed807998f4071ee92486e829d27da59664af130b96bb78fbdf0d71bb73ed8346d2f14b8b3f7a678f55c6cba5f5480b0dabd638679efedbe7b034fe76d27bf4517f7a6f2b84dda24c55af1e15)))))))))
(br 80
(br 111
(br 162
(pk 9 30 0xde739cf6ebe1324f94deab80f24b5ee5c2c5236f5866d5c437af8df949636170d90efd9c6fb88df18424e6c7ca92ae4df87e927068bfce69c39e37a8deaedfccf84c5f92d3279693a2cb3ef81eb283c36fbf639cce364bc37a9eaae1fdbd32933f229174995f74d4b84d941096fcdeab99c6dbf0ccaaf4d33201f2899273ff25c6da6cbce1295caf53203e96501e13739e316a59144ed28d1f58fb8d346bf5f0062bdcd371b335a309a081da50d15b63cd30f1cf6e5b87427331c2de80f0fd2a6f234aa7f2f826a1ec47fe32a49bf7abfa9299b678d0f6fed292e49fac6cfd9b5beb883fb14fc549f0b4fa8d3eb694c6dcec64913c8a5f5946bad0f199a73739edc873acaf527c2aee7d32e93ce4adc3775a4ee1068da5da7f711b5e325c1b85514260d73e21319a66c927a7729835e4924f45c6d4faf)
(pk 9 29 0x5ae3f5faf3e93c32db1cbad58ccde8deabe7abd270a8ccb6c72ad898d5d867f3e637e82ef1c97f562c6635b4b17ed7130e50eb9afd82d8a41d32dc2d26caf89f1f57d8e03c6bae57e773391ab157db9f6dfb7a9b4ae2fdc45a5b80f6ac06365d8cd8a618d26327c3b8d2ec53ccd567edab589470e3c5cbff47ac582c2ab5cba65b4e941284f1e51a7ef76ffa543471e9f9947adf418697acf73e9249ae10abb79c95b095ab593ccfe0e93e31a018e36f14d180f5c49e933a152ddf6d710edc1d4bd5c42a3fa3d25962e63caa2fe494667d061b68558d99d435aebe0e2e8cca601f05867c54139d6fb558db51bd466d59ff8ffe60a9ae03a3ee4570b4558d24a8ceee17a8d7075beb757a0e1c1d6e57618b98f5b07989cea4a3e18cd7c3aae61e0383b6bf58c3aedab57834ae51e340e0bdb74bd7d708bfe375629579fb86dfc45d31e47ae7dcb72ca3da59f9f5550f32a553abe2ed1eba7a8d92aed95d1ee16acba5cc7e9f9ff8fb3bee590e973627087b6752bcecb0cfbeca32afceac50a922f9c4ffc9dc398cb21f9fc9d2759e5f57a3e1f59d6b1152c51eb933fddcee1128c76e478a9ae2dd769e97))
(br 109
(br 118
(pk 5 16 0xdf6f631b3da743f32cb28670fb93ecf09abc37b467b6adf6d7e8795cbaf7436d18cfeb9)
(br 126
(pk 9 30 0xd36d586f3c927f24b380ba64bcd90b9bccc3950f359be8518c0e09ec1c6073a65de98f3202ab8d66aeb6b5a306974aabcf9fcad6363cd607692a6bc67246b8ebbc25691ff29622347f15ec139b5a1779a3caab72c9ec4b0a01b4ab97119b1cae8acf3cf5619b39ae9d3bd9e3302ac36b51840dc7016ef3b61381b715e7cffc9d3358c90439c76e5724bcd736ad46777e318b880f4df884f647ef8718ea1e318fc6c6f992c894ce49455bf98d7216740f2a2fe286eb5de634f8c3b2bccd695d26f77b7a2101e699b0cdcd27c0e632a925a4fe1b6994398cbf625fab9163df61fc863ec7fbf656f4c60ff3cdfa49f1ae361d229258fdc1fc0ec727c3b0687f7a32e9b63d69e8e2a54feec4aedec943cde0eadd3ccf6f9ecdb0755a4f9bf14d96980ee3f79bd94651fdb2b8d374c8ed52950ddab3564567df32c9779ecc74f0fcda0fe9fa6075b649cf36634c636a797c1d8786fdc4c3ddf8f69e131eee2f7b9)
(pk 9 34 0x824ba49f65543c1a1f78e92fed7c6fef2949633478ee6c6b863c9d594a4b61caa3f8cc7fe4b1ff8f2f95c1a5dbf2744bd327cf6cf0b9b2ef2e84c2a7ff5e1bf7c76785e8ab09d2f57132cb21f93ee15cabdbfbcda523df6366d8d73ff2bc0a7fe8f679f6fb613ae25fad9772403d7839e3a4e1794a7fedfc342afdc8f5d23d323f954db09c9f7984c35e4b4afb60d1b5fbf62fd0ccb36d8e35d728f9203d5a5d7bb49982f4debf762690dd41c674ba4bdc26938dafc518d56ae295920d412b974fd95b729d126b4d7638f34e93eb936eb496068dc263fe57778384edf3780db07998275da1e10f629e0d9fb2ec9479bdde6d84e13199f6553bd7e3cc1ac6ab5fddfb1c334e9ae952edf6cad03da4df2426f71bc54d304bada06d897e5d5f0561ec60990c0e4f33f1cbe9701c14c6ef32cdb5fa1e4b1b01cbb6397ccb5c954db43cd180f27cc6152bbec3a1e83a9db86070cf1da55880edeef12e15bd00f7c6b8de77f0b3d8c8556b7da55751f90cbe97d24f8d39e5f3db855fee0edeff2a262bcbe26cf708d7319bb7)))
(pk 9 40 0x31f79f635c0af727dba5b1c5a5f3ff6952497038f5bf99f6f5ab28cde1797414a3d9ead05fbe6f8f319b4a7fe5d03b1ab98f23cd75b4e8bab74e9fb27c2f3ec1b5b0a6c4369e1b51abc5b5f37e16490bcba0d692fdf8ba63ad18dbe5a1758ccf92ccefb6c6ab49e0eae25703e3b3e2870d693e6f1fd24cf9758ca36d0a9727d9b6138fbb72eda53a12d153b7e36be23f48541acf16b1d3f56a75729727bba1e1bdbd3cdddc2336f9f6f732e5f8a35c96552e414afcaa82df5b02f59a46cde9d3ec1acf43d8eb72b93fd4631dc2fb775ae5276f47adf2dac6d7037263c9727cbae175ae41a9d2fadd6b9ecee015f328cf635ca52eb1e4a74bed20d3badd6efc1565c8bea4ddf69f8b4daaf678f6190cc64b81d5ab8813f309da6d2b84973ecda7e1982ac50b2b86645275476e5d84e05694d2b64af39158c6c0a5f65b85f621be1384a34b8975ddf219f6de81da6b10295d710d0c72a1c61a599f5e2586d6fdc2a1bdbcfc319976555695d62051f7bed2b84d2977b90d2d731e87849cc6a14954df135c5c3151e7d976f75b8b7720523d2c875e15eb2c53cb731dae356d53)))
(br 111
(br 162
(pk 8 30 0x5ae16dfb2ab98fbd3694c973f27ecf93fb92fd962bd4464f3cedce73b41d93878c3a76c3c8b82d9cc9f8396b96dbc9392754f399cdea71b228a56f0c275c3bd4921dfaf868ce8f4312fc3be4903c79ef898b9ef594dad34c84cdedf7a94cc75b386fcffc3f330ce09f9a54dec916435957c07bb8f18cd527709d0f2ded76fe2a4f88f4315492987e951093c7ae10f45c212797d6eee3613af)
(br 112
(pk 6 27 0x9b96b3dc2172e67e8af46330b4a37aaa79c46ad9ab5d49c95de85a2da8e190dab7645fd761ffdcd7c3a9ce5d7ecfe1382aaa6f924335c7770a5d04f3a76fad7)
(pk 9 32 0x43054df3ff5fb7bab17f4b0dd3f9a1ec69bc9704c330afcf0c8627ab3cf0e673790e9c33dfee409eaed714fe6aa6f47bf333db835c1d6bca8ee4ec33b25961d3ee112618fff56b5cfe2fe10e488ee4afab2abdcf33f8558725a1eb5c9f4aa9d6ee19f8debf1f93a3a8cdbd39f339e36fe174dd27926cb7dc26d6383b2bc3bf4124b7a23298b42e952b8fe82df6fe78d7f1403c363b7b3f0edbd4ab56df5fa0b2bb4e719c557ff302b3a970b4974fedc4935cbf70ce85ddc4ead5bd4f18ffe1ee87055553f6fadd05ee3f1da87974661fb4ac75f84e9c7743caef75189de109daf9e10c9ff30366e5de79643f53ae42e6d2fee10ce2893e8d3c9b9aed302ab986385333a660aefe550756f7e26e2edf93e5549c6dc325eea79f8d599bb4774dc1a79a4b5bbd18f52716b7f3c65fc8d299b5a61727c6104e0877135cbde1e4edae2e2b992154bd7887e6b75b248340b40e8681f9e1b7f3ff1970f369256fcce1c695e954862181db27fe4b65638b4da8b3adfd32af3b4de263381a266f65495714e53cffccfef7276d73ddbe975f)))
(br 143
(pk 6 21 0x67c572cdacff34ab7ae1258e78f22b6a197f2584df6ad33f1cf31f9e76b8be0aee57549bd6e4f829)
(br 127
(pk 8 35 0x3b09b7d274099c4ec3af3d87e0bf847f4fc8afb01f282f053ccfb49c0adeca865dceadf33613f0d86052ab1af709a4ebe5fa284d946d2a43c5543c557c3f6d04e09142daf5fc7d85f8be4b8595eb1497569762ff99b6072c99a65d5a9f855cebf2ec91aa5c468fcfb11a66df408edbd5fc272a9e60b1e2fdae09b2bdce1af6f4cd01e5d569c297456ad72099691b1c8e84ec917f9ddad5f990c548b8ee5b2ae2824b88c654bdae4789e79ab0a84cb29532d9e9f0fb8f0d5c98f7eb87dc7b2afe5d25ead039553a238a9e1f71e075aec72aae4769f997068156c8a5fccfbf4b0cb2bdf65b029640f6ba143f27ca32a95e9705407c356ae4664bb7)
(pk 8 34 0x8f0577da4f1e3ecd18ce48ae6b926e495e725c0e03d6d0f2ea756b853435b0510efcbabb0698e0706afead169b4254295b490372ec9738cd94dad95dbe13b846b9b6135af1e1ffaf93ec16e12eb7f1ae075fc24bed6d2e15e97d6e742bbedbcaa01d6c575fb717f5b95cba4b87e0a496a3569b45a4937a35ca70ffe6d6fe6498f0a5cf0395eaa594bb10a4cea991fc2b5c8f4b96bbec35ebc937e2d86197498f29dcc50b892cf38b24272a86c2937b2715ccbb794cf6df8f5b80f0684d0f4eb1d3c533cc5d0a43607835bf95527479a38a2fe5a0cbc7c53db3c1aad5743c2a05639465f7686c6795ea9a4ea9539970695d7e7d97cbf9dbbe46452d770a4b528c66b95787f5f17d7f43d5a2d0292c8f35ccf234fc2a769b7dcdea3d3f16b4d6bb1ced9ec5b36cff5)))))))))
(br 110
(br 190
(br 162
(br 151
(pk 9 25 0x8c33dc68f0f4521e0a38ce5dccd64f10d7f0f0a97feb1243cb485759751d4234d2a77f07dda039372adcec9156e0911d4bc96e6603dae5af3f16a180211e53c6137ec121fe5e03959715b550fd91c48d4f653532f276a164a4c9732bbbd6bb309f56bc515a08393ccc2671ddb89acc23a92c9e0a734b7aea1f8e3358d6ed34da84dcbd2430aa9c87bff27cd61f6febec97f45158ea7ec29c4f5b2d3216a06dc4f1fb5925fde9f9e4aeb043e4a40adc7f0a97f0935ebc96e27a48643cc2b721805bb91d0b699aeba8ee4733348aa65da69539adde1f2a878fcab92cd20eb748e36dfb8aeb0d9185467bf1ddda33db9a4941e4c85b747fcce21657fa7d67b713dac858b9f4b27fe6733083b3e1b0ad9d1cfabf991a34ca9994ae4b1b4c934d617a85ad96e5b43ccc471d8842e6a930e3945f8692f03534af4cfa16b672f496ece1f2dd4dbb0c29)
(br 124
(pk 8 29 0x1be4cc2e592bc859984964d48d1e43c1dcbc33d278c87afe00fd287a4cb3dab09ecb9793ea73599ddc42e59a6bc2f1b3cefe092db7078f288c9ffc76e5be6101ddb15dffbac024387a3efc86a66519b690d6e6d8137add699ed5ae5fc024fbad0f497c644932e64fccb4df2c749127e41c4267c7575a6e1d5aae2269b0ed887cbad0fdfd1e59096056cf2e5a4e5343c5d5cbd7ff6fe230e63ab481d022236bc96cbfdfbf65ba1bfb06fa8ed092c81c14b88660e8f25a1ff44b43ef)
(br 205
(pk 8 27 0x1d621a993438a78528668dd7a5fcd64dfa15a59a6f19eb0b0d3d50ab8819955f263edc774368abf4bc00d3efc9a5fcffdbb3f034cc4b0d81c79719919f8ab8c2f369fb4cfa56879e32fe173b4961b475cb740aeb198396c23346bf12814aafb60743450ade32ddb82bd562fd3ea9bd4b687b4ed70d618ab042b0b8976eb65fcd615c98b70b12e3cfa369e0193ebc2afd43cb6ebb5cf47d57ae3199b00d3c37bfa1e497680f6eb5cd60ac1d525b499fb258950f5c51e87954eee1e917e8b6fa1a4419a189eed7717ff521c9cf187c9fad8bf83b7f32c5096dc0bc2d94b7b8d5fa4ca12f2dbdf87a435b22452be1dae0fd3f9)
(br 187
(pk 8 26 0x9758ad04d6c701a3cb20cf14468794d5607b49587ecc22adbf80edd0f01fad320d16d184cc4502d0d053706adf96e5e597724fbcb70355eb88b5040e8a87bba4a3cedbf0d906fd4cca033a35c5984b2074cabcce6b7787ccfb4d6111afc3d36148069eb7a4b758b5cb4c99c26151c12da13402dd04e9bb8712304c52c829369a65b8525fc065636c7a78758381db75c4e586965056d274c9b4a6444fb9)
(pk 9 35 0x3c93c00bc6ee13e6e1679939944f9b0d12dced6052714790b233689e6bef3e93d73019d1a3dea2d2988cee1f2bbcac3bd1dcde8b8b5715cbea3d5e4f971c90dc98d967034ec36ed96eb0a5889cedef784728ee3ddd374ee3e34db92d7211552dc05d67ec230f32fa90b3316abfc8379427ebddcb71ea695e424b21e677d1fd1c5fabe1fd68f1dc7ab21e9ce2e2db7b94466729be9db0a409b71f0acffc2db71ff80c295aeeb47c515eed1132a7d6e1b1f1083e03b99cf371dd9c87ac8a539a211eae5a4069a1ba7f3d0e5fabcd92bd169651e3ef43852257a85c9622093d6d863ff4fd7e1cd026fe3342d276e11a6e805de7e4b16bd50f1d74817480d323a91a6cb979d91b77afc9f5c525bf9ac7ac73ff5b2c9bd259646dde1cd02055fbf655049cfd3edd5e5943cfd99f5c45a562d9e4cd1c5b13cad4caf091c4abf41b092b2788dbf6e9ac3e1bfa2aca614ad7758094fbf2ffcbd47a0ffd6d0663d6d3ad7f8f39cf3946d020a45bc749779da6d478eaf5228a19d046c96bf77b7a24c7dd33e2d1bb6eb68f12ced02806cfa2b74290b2eeebf507a6d1c36da25a9995f489bd57a4ceebf2cbd45a4166f48884574bf30c0b)))))
(br 126
(br 166
(pk 8 26 0xef5fa040a934fc059a88e243f4901b562fc0426ca231566680b0f9ac50db6b746a0dc78da80cac5580fab19f7ca0f7d814f1962e79becf0fa1e9922b46a6455180767805f628ac46b0a7f1e478accc414f1b6ad0b4787cf4cf06a29bd1b25af3e8599f5c4469dbfb2bfd39f7d94018083a878cd4c470cb087a0676c3e92ca4980f98524ac33997d5b0499877cbf36535859e5186c24cc3bff436df0bd5b2042f52d4e21a396c7aef7d1580407d7b6e21fd28d1edd4fdfd9b4b663db91)
(pk 9 32 0x10c01c32480a4d322bbf00edd0bde84fc475efecda0fe18ce495f2649cf264fe853633c8192233516ef5ecfa0a6b1f405ab42ccf8f88bbd639462b78c50f43b74f6d3353e816ce2bc45926cf7f4d59e122d3c666a1eeb35b1dab2bc1a9fb566aeb43ccd16b1c26087d0bde33fe93d26ef3d90b92d6ed3334479da0e81c3e4fadcd9273c6ebbd2493f712192995f543802a343c6d333c6a600beadc4a78c49dec343c01c728d1c27b39ec7b2cbdfbe2986c67a68afedf9d850e523a1e9916b746678c47bd15aff9cfa863329b759eae15933bd22db9550f37b9e0702b1cae1f36b74251e7a1942e0e9e81d02fa435bdfef4aeb67d1bdfa4b01369551e7b69814d43e534fdcedd75a1eb74296c88490dc39a1ff52622519b28682e713e3ecf0cb67df361b7b13e7add2d899713393c82c376788815ce331bb08426af7c5786213693fbc376ac5677abd3588905b4cecef02c27f7b7c429f4c8d63f12dbe23bd13e4d0b0894cd84b3b1188e789f6113cb61f7b37c5b8626435fc509f81e7e1ccf1717fde41602dba4711499ed0b586bcdfe7a7))
(br 114
(br 158
(pk 7 15 0x5363fd3bb7c3f415b9d80eae864337efcf2061cff3bb9ce6b6a2473bba9ddef677b3821ef1eddc42df4767bd5ef43eef64d4886ee6cb4c9ed58cf497ed63eb3bbf2d78bf218933f97aab5be47933c91)
(br 166
(pk 9 25 0x797215e305ee783e5d4e775eb9a0700e16b8dab5390a76cd97e861e8ede79acf187c0cb889f27c8eeae7439db0de085bae7bd49e1ba1606d7a767913c6cd5cd7f642d0bd5c61989039e4ee2a8586eec8ce6b538d8ee877a67410bb7fcec887698fa6ce8f3c79cf02b4c94f3cbc259300daadc5d54e6baf09e366a5785cec5b256153a3a8549ba1c57ef35d752dd4fecae300f567edbfe93a6ee5e8eae6a71255e805d4d79ac3f9845181ffaf5861522508eebfe56f8fe6535eaf4dbee737e15147a86771984da9973dfbca0a4893b21f044f4d86f97a841bd591449fc772d005add185dd14065332b7fcafcedb4c734d802d2f4c9da167923263ceae3a3cc9b9d25dedff7438d4f4941cfabb3bbc678537de4ecee035b87a4477b0a48afea76c2e793c8ee4f2e79984d6a112bcadc9e5bb52df3cec9245c67ca3292c9d7f2c77ef9db69b30876ef57a66135699b4ed99f2a486733dad5cedb4d266e5fbf6499b17f3d28571d4a09bffd0e57501b2c74338972f978fff852d0f61665af3e8555add09450f95d5e442ffe5ccb0f1b72dd0fab0079f4e3f)
(pk 9 38 0x5fc961c2a0e8ccf195d0ffa9fa4c0eca2d29424922e9385c6bcccedf90eedd8e6613d32b3cae2d49d8e93699ec66b7ef42bd4368e6a1bfc9330cca0bc8370361d26253d9b26a87d7b4c2edd4f1dd8e3d4501bb62340b29f53d327b2120d922ea6573486811fc4f336567a14dbd4af0de84776a01805e59335665cf03c9c76095ed9eb23dc3c124fef7438ed8da84aa3f9f5fb08ea52716a15ea176ffae6017947b473d5abad2612ac8ed0fcc23975cc7f72f1c66a85a6526ef0ba1595d0ea11753b2591dbd4e2b7de87637be249b656789f7e27f794667c513d944acf5bc9a1f613bdac57a5523bbe518d8ec14e4d9f4f5253d84fbde7f7ab72cef490eec2e5adc1cfd8424a3d651f17e12ef105c51191c7af23b66aefd3c4f6a19a8c77051df2d799ad3671f77a120e81d0f56854fa6d03badbab0a1e02c0a6c8ed269f854d67b699a94de56f5e44a702f4e36af48b6ed5bbc0a531161c25f55857e10e51eb9685e7)))
(br 76
(pk 0 0 0x0)
(br 204
(pk 9 28 0x57ac33baebefc7ba73501b1c2cf58149249672ca05735e338fdf5dceb1cf0edcca03cf0dc776b14773d3ac55a7352cae4eca793f3b20136c7ae5ef823d39dd7e4f8477f3f79e75b3ae50b50ad71ec7c4347453f63d6add677e701b96260fa3a6b5094f26269ab3b28abce5b934454e07b91fc55764bf0307e0c27d53ac995fb3a96e4a05faec21664b3cf65bd3bd4b61641ee5be1f9fb16eb63340814da92c7519be8e679e89e9f2dc897f61ef797199466d94397f077adbfe9f9fb24d0b7cd901ee87001519ecd0f6e5d3f6d5a6b967971fb2a92671132be84079b2b0b7c9a0e2681902a172d6bb7cea28c0f0a33c4bd5a6ecc2ef73f58ea38b7fd26a96fa1406ec84db7590fd8f5c2ab0c91fb551d53f6fb96851f8fe49ae28f110393c9a7643f77b574e6c7daf238884fe5539a8cceecc23fbd50a6c0a9476fe4eb5b94eb73685117a91ca7f2b8a3a3d5af9e1e5e9edf9c19855cb1d44c7a6700b29d903ef95e28d4eeb4fd6b873556ab584fd965ab4d2dc94347f50ce8720bb70a9a8cc3d476396cfb617aa15bfde216e7b754be91cb78a548fcdaf259268881cfd80dab53dce29)
(br 164
(pk 7 26 0x37d9e33e4d9850c371b5ba87d52743a68f66bdbe35dc7a47102a060e9af47542c0eaa57f2f00dec51d7507e46dd46075cd5d40a215c61bba1cd6c385cffc713d806aa776f93c9f343b97a84b226765ab)
(br 180
(br 90
(pk 7 21 0x72c25f901dfded40b29e4cf7a3b479b7566ad73ce73b3839bab361713e3c4cd5805426709b963f8f5946cba84f37cbc8a3d3b205198ba9e338debb6665c4669e4fb2bb9ab2988b763c2f5e346c164faa9bd7937b9454346aa7915b082e775189f37a3b65febd0fca0417e775e82ef647112cbbc77f5cf)
(pk 9 29 0x7dbf3bb7a32c5259ec0a409f4ab22a99db73eac7d2ad616973815dcde8ba7e456a7d1531ccf148251b8ed42e580b03099c26cf36b9cd59cb934ec9b4fcd42ab25b055eac7b118ccfa69bf3ba087c7fd585fcb0bbafdcd9f93e2fe6f4d8fe7b099c71486f57f8a74dab74b29e1dc187c9a44f3ec53ab39db482d48ef233b91438fbab2fe9f8cc4a462ad6137b151ee5a785c5ffd75581445c3c34093e129fc43fa03ead1e9f9f4ea1772d026f4cc0afd9956cde90e285c468e678cde4751681502c388c9e6ada093567b10937e8cdea472d8bf9fbde93f7272cee4f792cae5423fb38fdb56e5f387373c4a6af9cfb5424f8984f119d9790fc3e2eaf68f5d6f6c39a84fb4bf89b94d561347f2c9f1fccb617a9b10286b09b6787cd53f779439ed19827e4b6f517f770b895cea308bf41caf812da1aa99ede8dbe8abff16111b0d8e6f57f219d582fea7ed35cb9ca6f21e81d6c3d0537bea7ab50ea2a4ff491))
(pk 9 31 0x49e0b23815e5c94a3096c228c9f368150819e49f6fdc972d0e575e5e0a9109f134941503c561bc5281035845aec9be4fb9f96579541c5b6e849e40adde7f260a998f41d0dde30547664c5eafe4dbd4088c0aef35452393cb8f7cb45b2ff82bbf690a0372cf64fb6ba99eca3d5757395402816f488442211939f8ac660e7f641f5cc93e71d99d05ffe3db75066f18886e6a08e7a081d786a36068e9ecae62d72d05a6deabc7a5fcd6df85807030b0f91d9a9ac3abb8f40a06b751508874fec9ecae342cbfd48df1b738ce4ca1d948115891f6d7844661b8daa41f3083611ef154d10b10e5c8678583e0b15d5e374250dba8078ea7ff1ac761b9730b7793f967abe379095c93faf47daed90ccf1522062689a7a268f4d77a26d793cd65baf7b7d946ce5899e73d718330317aa1c9fbd92fee6e901d01a8dbd1b0993eb36e2681ce27edab))))))))
(br 175
(br 166
(br 156
(pk 7 22 0x12449cb1401e0743b75aed5a4f91185c54f288c7521e44061fadc272bc9cb5c6d29a6e670187cd61700c5fa21db83f09d6e078a7690ced255a1bfa23117edc4175bc9ddcf28afb61077ca93834ff90e1f429059cfb76184e0700ceeae07f145d6e6a6b339e8fb6ba1ac236f28e339a85dcb22c1657d22b584a1d7cc9847810a8fc15b7df)
(br 126
(pk 7 26 0x30fabd6ea3a4d35a147f410fe3f52819350f3584f8700e9c979cdbf074bf768ea45378380687ac40fcb03743bfb710c677e81039da92136f5071c8a0fe17bc8797e85c26fddf15e6c961d8947229d1fb8fb1489be5bc33d)
(pk 9 26 0x561f8b0e290937c536b741d7161c5c7151dee07e245563f43b68572d943ec7fbd7a04857eafd3f2fe2f41247865fef93f450258e064b24c5076f85ea9add56b82a1edb917a97e1539ec2867f642749c55228a01947ba4d08838068e928797562b5fc89f926240f6ec523aa042f357a8030c5a2301feae2ee0d89d14fb7ef3ab01b6ce3771a9d41e3b65e58055e031f80300c48da1bc97f1e7dcd3c910ea2f4fa5ff05534fec9cb8920601a387a6ae2bdd9cc36dff415f2f505e237711743b7d6b83f078fe045b47b438e14af537f2177a9de4b7c5d442f97b24bd4e8e9fae3984c77fd0f9dcf431cce4928756515c89439fc1cc933d9fd7b7037f448fdabca7143e852b97f8e356edf90cd1c443470d0f0a8cc1a02c3e7a43d307ab42526ee79578b805fa819f476c6d07d5add5ee5fd266afc88cd5a99e45c77b08bfc53ef5e80e8e3b617031b446867521ef71e910edab369f6c0fd46712f93350ba0bdc4a1f94f7c122c3e6e3216fc7a476fa29ec9cd3bc0edf96ed)))
(br 152
(pk 0 0 0x0)
(br 114
(pk 2 1 0x4957df)
(br 164
(pk 6 29 0xabf57e9ae5bcba04af4ce9325e036f5ee2b03bacf7170feda43233b661edd14868e7bd78527d3609225bf900d0ddcdf0fcccdb)
(pk 9 34 0x36bf0fa195cca7667429bc7a0febf65369aac4290b99cf66587e334286f48c29b08860644de471e9dde5ee7d01df42a61fcab4bf9948875eb3d9ad78eefa234358b0e3edcc257e3fa6e82157975bff2fead3def4765ff79e77f1e77b0a79e72c2fade4558fb9bd4714c7fe01579c1e6cf180f20fb80e5d43f357d672fe4bffa47331077a331f6df916191ccb0a4579b239ec9196fff27cd40e897bb1dd668761cdd19968aa3f37a44037b4ef5fc211f00d64f33f21a3806f76f6c232d462c2a332dbc28d966c01e7b20103198479dee0e964bfbb25f9968af70a46a3bcfc1edc6af7bea3dc290dcd6174fcf623651dae6213799c7af523ef86f7629154a20b3a8e3113dae2a94f6d731292cf1a4e8eb1cd5e50a79e7093e8b96e2a3b1dd6fee7ba984451927e9dcda38cd92c77e730e1d4b5c7e2adfcf1917dcae5ffc82a455fc2711b70bbe6c3945b889ac2e1799629ac9d5a8f2de194ccab5c76c706f28bccbee75eb1b5d60bc521f3889e9f51c5cc2af2b5d62b753339ad0c52fd32f391c367a56a8c7da4a2394cec43be974d)))))
(br 195
(br 162
(br 166
(pk 9 25 0x44ce6b2db4dce2d7d354ba4c8e929db5ba86f8e321c7b6dd4d59ccbfa5d344b8973a87f226d2feb77b25bd75075933d9132163f93723cb0441caa5fd0cda4f199363c16a68b9cb129ecd780d1ab6f2c276fda010ac1c2609cdaf64ed83ffebba33b42eaea335b852738665fabc54eda2a69a876cf7bcf2de09d3c4f3f8189e12bb62ea734271100ef64ee76b4f280d26b754dc2e0a4af4793de4ed1d8486c291afc622f69f56213b285cd0e9a27f2f9279039a87bce3502c8a9fe52a4e3096c4668635e9ecb39946626b533db835b7436f805f97da3fc98e7071983b9354a6ebf91e7194e686b17d72290d624f4d5fa3c0777549d46b65796f328d80ecef7779bc0619a68522fe0325d26f27b25f8b4ee8afa0e2eaa926c9029498ed0b01cfe3d219108899263f129abb46f72f2bd0b80b396d476ef07f949b82937bb2251d96fbcc99348f26afe1d85)
(br 118
(pk 7 26 0x39a9f3687e4f95ee6b3391cd4ffd0cb663b288fd1e53eefde92e018429f36007cb28b8446f8a475c8288a0e22752c50cd4b6f293a7eaf3d32a1fa8ca277c358b1e37e2a3ddcdf0f5ea450d724bf58b23f8eb266f83e229712e5586013688ebf86da9e47a5b4325c0a15457d2ff6225c3a8a93e6f838d7a7f2380dff845e423630f4d)
(br 106
(pk 8 27 0x3691e9eaf7d498afb91dc90aa1e5561ff2fa1f93239a3a79a71b21ef93223cb396b272d2f31ae5888da04f657ff4b89efa2fe978513f4f9e81cc23cb8147a15bd493f84466b6ffc8f0f4894cb6750cb0da794a4d3344a7e5fdbd04dfb74f7923a8f4ae2bf919a2bf97d584041fd021795cf654e927da24bf8ae297f0f3c97f43c561792ef72d1ff85e5349c02dd15affe3abf632934dafd24bfc796c7d8af2444e108cd6eace636fded83fbf6bdc2615ccb00ac8cd3e1fdec8db0a25f7d957523e9c32cffaac5d4bf3a86f96338b4cd36bedb7a37327b911e8dfc75fad89f2429)
(br 70
(pk 9 31 0x43128ee70fb2815ea5b63b740d6399c273d0b6de95df94ced25c4f6d3dc9f5e21b6c921e4bb148736341d1fc272df917e149be8e4bb741c493f87f429c64c654bcda5925214663f21910482488a8a58f1da937701c4b8e27b2df5cb39ba1cd0e2ea3325e5953a1e27f96fec87ebf8443301d7f3ff2e4376fe97f209cda9e094727d3401e5699a89bce366f77bddcb27afdbd1593ee5e432d9b4a622c7175128f42910caede99d35372ca4d613d972f72ddc3dbcb3d91d5aacee21c5d4cb01d383e4f8fedc2b00afcffcee5fd0c2500f2db81ec3b73693c4f34c7fca4a2b6584befe6877ec0922862b8796f0227afc290943e21cbff9fcdfbe0f82f534de878e26602903135dee44b84eb77799d5d5023f029029dfa713d4e0feff2f29c72f94d46dbe6732f960870a77a039ee4f63db8b7cbd32532fdb406dd396bf8546d862272cd0edffc8cab67a9fdff)
(br 226
(pk 8 27 0x3c9b14efdbd7d2d9e454ee8f7390f2bc2a868af21291479dc0c4fb9ca2789f8e774579df0dc986e05d2e07615be3974f87c6c228a0643d0a274d1148866148def52b0ce4c9a1511535dc4f8f9211dfa935b96e9e532d80b4789f8614a1e31caa9f03a1e666feab155dc0a6dd40a45d6496e33f200b924a0f9bd2e1e9112e6f4c92f7943d1d1b72cb265addde86370cced1d50f16605aaccb21c792e070dc86440c4e77ecae735bd43e171694cb6d33afdcb88420526d724bc974744ade170f8b53c7af237c2865db94c398fae03be3dc290e8f7fe8857112a147aaf5f92f1692ef3526fa495627ddc7929d78a89f455c9a795ce6b0fb7a0a47a448a492b3b855d6b754bbc6e1993f2600f1536b7c9f1983a9a056486e038fdfc6352e152bd3e3f)
(pk 8 22 0x7018d89ab94b83f5277cdcf64de26d787ad619b3b961969ad4eb0ae1e9f1ce4b26136dc7e11175a729d6fcbc8aeb8f1d180d1e1e9285217ff138393de57e0143cb600f03be56150ade5b50cfe6342700f37feafc7a27c06dc0180b7e285aee6519ad82afd80613c782a0a4270e84c80ded0a4719a1d82c711755c894ac33815384befb7ad327cd7a226f156650dc9a2eaf5097c606153f96e0a5da008cd02bf1d93e0e8762bd60a8fe7727bcc3f7fdff))))))
(br 158
(br 180
(pk 8 27 0xd5f937ad3b17a84cfb53769f927ded3587e6711bde479e484564fe34de8b9e47c3734b51a771fa357b18ea6b1797df706ef640992eaf473a1abd7ba3dbd33815ed7d0453730fcf65dc7d727dab0dc2676f285fc537dbf63bcbdc7b866a677788a5a4c3e53ed25cee170dc438bfd8a69373b87d5e4f9d8ed8439db1ed077aef4ed1ed0522615ef38161080bef3bebc017b226abfe92eca699df489a7b237219dbb23b807bd25c776a861b8855ac397e7776bacd2ce7bf7ac4676f42909b97)
(pk 9 27 0xaf523b6b699ec2e658fdab3519cde7b0fb0e6ad581803d5a85bf80f7b87e61d9f28921a14bf2bbb64c93c69bd2c9d46b65339eebc35b7228f14632f7b9d962d579d94d348bf769dc563b2fdb4ae068a4d0715a8633239dd873b23899622ed2ca850f130859fa688a045a0709cf206021cf8195e91d2680f28254c76226ac7e69937d35ac461c4befb86e3bb50edf96f07c84777b0fb1534768f499ec3e65ef83501035921d7a5cd58ed6519ebd0243ef12ede01e714785a66a712e0e475b822ed7349a06437644b8fc19a8cecd09cf62ffca757b0ef7199cd3970dcd5de851c5cbca36f4dee5a84518ffaca72bd46035c4440e7ed0f58b56f76f53e0aded6e6d098ec1ad2ca34c5a6a87711bded16fdd6e73eb390d1c4fc74992634fd02bad148e9aca173799c9f4c97ea77b0ef7bbe6f91c66b1368cfc376c0ef7c578e6a8aaf75b9fdcdf37d0d1e6699f75a693e0d0184b9d2609f743da6b136a991413624429))
(br 166
(br 126
(pk 8 29 0x1f59849bbe00eaf63fd358ab73606e2fd179bf321bde8ce4d099a818fb94266a73e3b43c661327498f4173bedcef0fcde67df7b917e8fb16bd1dba24934d66a0501f284d32f78a6685c5add2b8cd611e87e3c1f15e980d996610fa1e3315b750ccd1ed88078a3b4612948786814f18b5ba72d5c3bc721e267dca5c59a1bb09ba7a43c7d3c39ffb24d55e3f92f1bc9ecc23984c6f03538ed8e6cd913d35ce1bef33457b0cd6b0b742e3d0fb696e6f249bc0602deb4cae1f33eb0b74da87912dd52cc293430a49b4059db452bd37f2abc077e00d6f026387424120a50ea77d09d3207584cd2dd4e223ebf5b)
(br 156
(pk 8 24 0x751dd37014edfaefa3bd84f64076e02bda113f8735c5249bc98da3a859ac8d3d95845b6e8a76cd4de17497d1f8fa9ada5b88a287ea63b9353c0feba9301934b60711433ac79ee1b8a3d6f89f620fd48544f5fc45120316a7e38d242a077717fb73e9bc2a6a44816f86e157b8ed62232625e773d9019db585badf63ae2925d588fe071ead89c04ee5d7f00ab42a25408d0f1d269ed17562979d58576572f49e1ab47b8953453565a6d0d911e87bf4fa9eed)
(pk 9 32 0xf95e2a2aced86edd11dbcd5bd0b8ccca4d16df4db008ad955e93f706b976e2d9de4d3d9650fb76dcda8a0e6b6ffbfb47536d6b97f0fa6ea9114357a1e1387e7ed63f4ce8f3d16cdec9a183f17589b40303c9ced90e2ae3e4bcf9262bcb299f2da19f47ea60cc7b203b7f37e49b2ef8b725e13539750f6611d42f2aa040b26939a8ad0c065ba6ab4fdae28f6adf4fa3a8d50d6115be85e3d46149c036f145aee093b80da6ef1e935f45a490c53ab6572d4e4385d7ae76dcd0f3e87bc84e0e6295bb7927beb14f1fcb88aeeeaf238f5bede8766deeb089403ef11229273d37be4fb7e3b22828da3d4f356ee4295eed9cd3724031d9abbc4a17585bd7b9bc47a1cbf79436f9bc6ceeec80a793354f39ab12a855e6ae3a13ca49111f215615784c979cd538bfe3b77c98addf01b9c2395022ac52e81c7a6d2a7e9fc770f9cbccbe40da967128f4a9f742c6cf3185f407313527633eacda796512d7889a846c26f1d90eebe489245ab939eedf4993fbc7eed)))
(br 152
(pk 0 0 0x0)
(br 169
(pk 2 2 0x6536bf)
(br 114
(pk 2 1 0x7adf)
(br 164
(pk 7 31 0x430291db7fc1a4f81f7cedf7abde4d6154c8feb096e22474fc2ad379f73da69dcf643a1edd340caf4b75780b779ec93da6ce34c29c381489fdf699ec4515e4ee33499ecb0eafde8ef0a75637aa66c2b946cba17385cdb)
(pk 9 29 0x163ee4f3b66d0195c7667738f773e0346f7cb621014ef9e87a372796f5ebfef10e0531d029ca115f95f6ef23d3ba3ba6579dc376fb2a5e2bcd819ecd3795f9ddea4f650de4924fa6f56352d8f9243ef73bafec2171ed43d62775842e0a5de3d456eafd0dab35e70f6c74af1870a4f44a5b8381ae607d590f0e43f50297b0fe8e43b0bacd53f0a8eb50e660384d695e29ac2afad1fd3cbf867e6481493de58d4556ac28e8f6c427bebdc294bc03591ed0a9a8fe9f10c7bf487be4f2297feb3dc8803ea0f40edfbc110a5be363d879e4446feefeab72792f27cb287b7d5cdf2796e063fbd027dedccb5c442b1ef04b7c2933e17a196c9e7b5857e777967361c4393e921babcec16fbe4cd0b2d0a6d6107effcdfeb1fc0e8780c2a09b1086fcebd595f24df771d87c2ee7672183f8a457fe5ff56154fcca2453eb2b67b6b72291363bad8ee3e1739d0c2dc68b63f490b6293c53df05c3e8d2ffe40bfeb92f252b47af1915e5a6225302ab845f5e716815f5bf620f74c3eb085cb0c56d0547a11cbee37df4f5657303b7f5b3ab0dda75e1b2dac2d476974d))))))))
(br 180
(br 162
(br 166
(pk 8 21 0x2fe4d0c2ef212a917f6b589bc1ddfb28dbdc7a86b16614d2fdac2915dc2a7344387b46ea50a0fef43d454d03ef69befc3644856a066f405a6ef2f57d5f9dc4387c856a8623e14cc0a40a774fc2700b793ba19bcfb728eaf50f887287b99cd0ab9706e1bd34bf3bd335358766bee792388be9ea197e75451aa1829f5dc3b77efb371db1f7a92881479d49779092fe4d052334f24c2e7d3d09791569f9da777a875864f58bd9)
(pk 9 25 0x12c943f81c9fcadfc551397e13a190e3da2e269d4f64253697f3d72f02bd4e5dc8bf6d797a97504e235c814d456ee08adbdc290677e2b35835bd0dcd49f2fe2feee9e0fa196dbd1e9dde444bf8b9bf1e88bc9dcbf86f97b7a857f64de97f7b2f50a9bd25590190cd479cab68f279bc2a9701c76aaa28de56269d4b63b61a3c9f72dd642c9e8a6f1ea18522a9b49f3b5e4bfbad7201539866061da1aeb36bcf5e86f8af25b138072ad2e7d792279198677e2a3b8de9e279befde412bf856cf9946edebac2b8a06e4b1e738d87dbd860dcde9723c56a730f2559964a0a4889cc7d362169bddbd7a8b526368ba80d3c55224bbcbacbf5b0cddc231115155d69a15888ce3f7f7640dfa1480f358142e25afeb087c652fe961fc76af029ab74d83ff6c4b176d739bcbf5843ec72bef50c57afacacc2218a029094f634752fe57437d11854171bb9cde13ff6369f4dba307cd4218bee27fa81ab61d1df96c2eb97a8b77335cc86df77a910ffea4f64129edfc332784e1bef5277a972cb05fe7efff2807a29fc7fe2a2ff8d3d48957c8243e6f09c157b26a97b1))
(br 158
(pk 9 23 0x5cf286ee4d3da7901d1f1414ac48571a6e2de9a3ddc7fe240e4d10fcbb2b121ad8561494efc772dfbf38ee6554a6bd537109b48e22f70fafe1b90b6a2fe85a7be8ed8e5786b7e113b7283a308d66e811dd2c4bc7022972e1bac46681699ed2bdcd00f079959c6a03f71da016274b85d47c3577651dbee8f1f8ee114bc30465bbf00f7e9ef7c5213d5e3b3a301a599ced42d0dee14e904d04e71772ca6fce61efc575b2fc43e777409ec262e08f9dbf849a36992e4711ad1db4f8b23ef70dc9e3b35eb1342112fe89fa77e2fe05120ffa94cfa1a5c5dac735653199a376cbf0fb4cd5ea66bd814c323888cb5b0bf89f72fc094f5d09c44bf5beb0a77fcfde37f01d3d5c24212313feb9c9a3b8b97f0b6396ca6471100c44bf8a4d0a4010527b1123c307dda4358886173eb9ab889da21f2795890c293a33b97f3cc51100dda6b945681c0797f0f89be7568f2e8ba9e7295b8d356277af58f64f3627b1db1704e039b9da4fbac3b6f2467695c1a47175631424440183d6a3c33fa5e7ced199ed6203cbfc3d598730e421b84206735262ff62594d30e2ec2da86ad341c066ba4bf258535fbd)
(br 90
(pk 7 29 0x23bdd7e4f17f5681c47bd779accc250c28a6737a158d7a95e5c4ee6d0d3d99cd6ef37a795cde89cf2deb30e502e65deb4dea5b27a147afab339e32bee8ec9e77a7a3ce3496dd5506647af428badd47a7bd4ae8d11eaa77b08ca963d004d9ac0bce7a8dd771a9ee50ba5c508afba68bf4d3b)
(br 173
(pk 6 19 0x2fcde9e3f2220a4ee0bfbe5451ea69bdf532a5dde1f117d47a6c36b27b8297e37026f5da13)
(br 166
(br 126
(pk 7 17 0x4f1e8fa0e33e58dc69e5b4dcdb747dab12de39345b6f6e62b4f63ac515ab42c2ecade94cb6cd01cb61ff7175da1b41c78cac464576823d59e345159af4fb4b8cd9daebd58a7df9710060476c0d1ed8135fd4288efc558968150a789fba198acf436ed0afdcf670e5f888a1e16172997e6f0f85dbdfab9c3)
(br 246
(pk 7 30 0x88cfa7ae61772d0bd59a6da5362904b341205bdc8a5fddc138f91c8b614fd8ef245bf2d83467abf278dcac15a3d3f734fa272fe472db78fdb149958a730b753fad0e6f07bdc7a661ebc8a87af7585eadd79220ec390a3f)
(br 114
(pk 8 21 0x1adfb3b287cbf853ee611177b7a2a617dc42ababec22fe22869b9f6a1542f646c42c443f73579e875199730cfcafe3ffb309370ab4c3e6f0b8eafb5423f2fccbe5bd7bac21dd0943abf83c02ba349abcb9e617d2e6cc23f25f9795eb0847e8d5fb1b0cf2e1c12499d8f5ab813c8d9dd5fba2a876279b5c60e790ffc3279980f0a5c55dd7a66157bc654abdac2336a29d407223ba04a311435fc153f7575eef34c6cedee3a95f0b3e919b90a37baf6869c2d84af4de2bb5927ab7790bee358e8c973bca0ee0fabfa4321fd27a291cf48af77902bd488bf4f450ddba8102a19bc7adeac2faf765af25)
(pk 8 28 0x546f3b89c1b5f4ee2b09dcd13c4b1f83dcb0d80b479dcda81c526d8d4ee1b9bdbade96c8ee5a14e8ddebfa1622096c2dd34693bbd5a3c69e12cae688b56ad0a40afe10edf141c579b76c0969e7b23a80783c06ef0bb7ac3b96356f46d9714a1622e6e98818a399bd1b35aa47617368f81d89d0a6d5a3eafe030b934ca4f007f4ee8a27b9f2396c4481c52bd736177343986db6279b59a0e08a47cf477478ed8e6d0d9dd94cd2feef6389c4455a7e6f1984aaf26a789fa615a10db23896b6235844e09fe9f77a3a8a6b18a02bb8cfdc5fc3d1f42ae62feb62d23b56b09dc9ead1f84d3d629862b44fd597f1588d021b94cde15e0f19427309bd3f40857149d180d0b22898757f4caeda144f332ddf8938ea6dca33048a827dd3569e1cd6286c3f9))))
(br 114
(pk 2 2 0x454309)
(br 177
(pk 5 21 0xfa773d92594efebcd63fe3bf91eb4f561bb080b2185bc2e1f354093e13)
(pk 9 30 0x8c37037af1bcf5613b9946f3569f5e29b56996c1c7ab771ff9e8156b984698dd8ea97910c2375c6ee26e43b51ff330ada5cd9bd58dc24762563532178ea6b2ba186d4cf6f279585bcb6850344efad3bf0d4d8521b5791ccd58515e4b15b65f706e3fe6b174d08a6ffa19f90df614f109a96c6a4f77195f49ea1379b199e89e2e0a537745b81098a64f9bc8d6ea6ea111a1ae62505e866fbf2fde321ad8ed8bbdc7a01e4e3fffa12e1cf6330a9e57f2988dde1fb33b115df564c175a01fee2901d5a5fd27794dcf639914b2428397f3ed69ea961e7d373de342fec39ec1a5c6475e2ff8a47f568120e5378c687596feca586c457c680e5765637c87ec1de404070dde466b161d8d554f0e0f4550e3db8d218a81ca37fe750d599f798a0e0101dab1a9f9157f2d9bcf362271943736d33db750caf29dccaf2313c5cafa13c6039990d6dee3d0a5343fff23f84ead1be2821fa14bd4245fd3caf51c018de7ffa1f4cb4cf67d093611f95697f3bfd488cb14eda6e67c8a9e037b914885c8a7b03bd036f75f84a18fb5abff4d17faf029170d8ab058872bd94374b87c39a335ffdff9cb829d58bfd08f6bf65826041ba7cfb871a1eb4263f))))))))
(br 162
(pk 8 30 0x6f97f2399f43d6bfd37ec5713b4589e9116b896f3cd2bd4996fba6fb7f58ad7111511e4e6f868bfc79a8dedf2b75a7e4d49ae4768799f5c58e47126f6547ad713e859bdbae712a4e57a1f0981f139489db109d7be4b15807852b15b1a5deb89db36572a7338857f37b69cb230deef15b746e128f0f6c50b1699dbe7edce6a66bac965fe2ac23504da47fdf07f286edd17f878cc4b6ec78008fd8fd136e26fc2cb70dc4dfb6107e7a47b783d6deb4f13c13fbc7d2fd442b517f27c7f49e543c5fd3c72d0ba9579ed32caadfd276e0b93e6a4f4d11728f95ff457b387ec26503397a1e1f93ee59db5c68588c2e6d84e9c3f80c9af71ef383e4d5b77)
(br 166
(pk 8 30 0x12ce3f86ed5ab56267df53ede7e0e68c2a3f834d59840a76d0b2fc0df493b0bb98e7a6d0af76beb2b385c3758a3c7ac703c517ff73dc891c5fd6c5bdfa3cb622d597fe717eee9a116f16c4f2a7e9e9356124effbc5b0fca336a28adea01fd3bb9654bb47c35cc20fadcf476c069e8789fba5893f962de9b9cce93584036f1184089038b65676c58fdbfa2872372c57af1a594316fc7d69a5ac4da3d0b9bd1e8796f5685889ee8e148ed15c2900e3d9b76ac020d0a4b72be61118cf26a9739bc9b7e2595c56b66396e16f51daee13ddd7f01fd0e3fbefad70dd8f2a4f53cb64d638b7ab6f87b0b3efba1e2d8bf829bc9a8af5222696dce6737aa5ab11b7ed7499ee8e76ac297)
(pk 8 38 0x134d58424f4d0a4bf0a402c73b64fa86e4d95485d6b81b9785532b0abc0537ec73691a052fe4fac2d465e98bfc99ab7b0a3bf17f5eb96ac2935670dfa7ef0297b5b01f129a1735369b65cafe2342d6b9ed5fee352bd3bd6c2af7eb37fd45b470247c8813d389fabedcd5329ad5bb95e5b585be6a4a16c73e6aaea76ac0ef5429b44772224736c4ab0f38b7031307ca703768060fc979b4069a57bd91c267688b780a7bd628ac386ed5b4dba1737b7cce473b9e8d59ab0ef75ae0677bb4b5d9f2867bf0b87d15bef7109a9dc023d65739fc09e75cb7d616387e97)))))))
(br 105
(br 175
(br 143
(pk 8 34 0xd25aead09bbb40f0a3a0a5de64315dbe972d0571294cb47a1e8ad29ff9340c23db9967b41f8d263e3dd80cf1f788e0e43768c61493e05e876b829039da9343dd64f9bb70ac52e453851cb5ede06741352fc2cf8d36ede75897b7499b3ac56e1276d7de893e1dd1da7f06f84f60325dbb24e12750cb2e132cf6936edb9bd25d62612ca2dd8fbb0bf26190aad4ead75b839ac4d4b95e471c63b5b9b21bb49d3f93b3721b784cc711d14014bc35c401ef43cbf9375b91da66b853bc4e11edf0e6eaddbc03ce84c3f1deac4dd2e6c2f9d92c03fdb9b9bb36efd296fe62b194e7c1de64d0fd0aad4ab0ed2b853a5fe493711d0f32e8b0ddba44ee9204ae970993e3fd8fd)
(br 119
(br 114
(pk 1 0 0x35)
(br 102
(pk 8 33 0x573a2081e131b6987d4e353bed749c6aa57cd258346c465844e35b1578b9dae3f01d7c2b0a4b0a5f4eedee638a56fef9ac3836d70f883a7765509cc7b127d5e4ad3843ac996d29614d01d2e1976a2bad2d7087b1361adafe6578041ad282927c9aa732e58fb8bbc7798fc5e09d6258d84d256f30dd6829e716beefc8d417e3afe461471a56157a9c6c65d3fad63eede5624b2ec549d0fed725ea0f06a5eb7f4e92ea94dde527074154bd36aede62b31dde96ad038561faa82566e746de4bb398ec1aad0ac125ef3465cbfcbd22ed43b4a0bd2f54e4fa04a1c1d1581d5a36f306b761fa384b63e90a45589a3c6c700e9b10cbc9cbe639776250e471560d77829f72a44fe9a437b6dae01d6b849f0525915a74d7)
(pk 8 25 0x16b835d2e6affdde032384d4e40e91fccb1588eaf2d757d849f492fe5543dbf88b6bc0bbca37bac41524d8abcaad261fbdcafe16ec934157b515ea55276f23a5c6f352a88c9f77bdd152635cac15e979695dee158abc4e7476c2603159376a1fa29b46bb74290be0d4b97655568d7635e6155db586744a7b5aef7269b49dad2c9962ac8727c0a9b1b4340793b5a0afb8d71da5d4f04dfc0eb5cdef2e4f87e2b4e691e0ceb854ef309a8707e4eab64bcb92dc2a709bff24be6f78079049709bcda4bef2e21e492d4a0fc2ae11fcedbbc8e13798ab4bc3ddff8d7799bcc6e992a7a917cc7368350a4b13ab45f5504e569d2b59f2b54396292c7691f8be0595be6497b9ae14fd)))
(br 111
(br 102
(pk 9 40 0x35bd2de739d46183c4bd893e0352f3a1aeaf4cade01e6d5ea709add968ab1c4eb9dc2d7b271270d1e6c1259e36393f3750c71895cea98558ef7482a4d53f9869035aedfdba5528dd67b58964cb25c6b93e5be5c3847cb43725a6fee2bfd00ec25f2eda6b9b2b0ef9f6392f497f2c22a50e6f554b2253b4f64af599621f3b4a5c16e9f32758e6583784155734b1c97932190f766b837518a1ec41558b79d6636d71d8d7143c98cbb14dfdc4126e07a5ee5725ccbfa0de932e57a5cc541550eca4dd5ccb057af74376a1d274d6eac5e6932ab96d3a50b69c870f34dd2bac482d1532cdd9d7ba9dc2376bdb709db8e6f1bd464ed8953f594244ca91f71ab5dce064eb744bdd964543a874bfbac9f1649a03d3f65074bff09a52c3f4d734976ed2744806aa26826c596a71381399bc49c2cdd6b9275d41f8ebd44a0aa594f49a56b805eec3b29a63081904775eeb02a3e7b257ad73a95471ac20e86e6f4d04ac27b2ca35dbb7580c1526c13615db20e962278482b5fcc7ba6a7cc3d38de0cb8a94657b376eced0756b95c25c2cba54eafdd1ff98d01759354e4f954a757c109863f)
(br 137
(pk 6 22 0x861aca5fca332c79374d09d8ed295c25bb04daef34127c9d5ae02d8741e7708ed799b589617feeb)
(br 77
(pk 6 13 0x2a4d99d20e92bbdd4e0d1da7fe4da9386d7339a8e74496993c296baab5887549cc938e4bde8eb8257ae7492b9bd5297)
(br 109
(pk 8 26 0x195dadd848340213ae2d285281ac49b37639cb04e9bcec9f48edf72b8270fd0cec9ba582735932cc6f08cb3670bff07e57d8a5eb7a0ffbb638ce5d52592c77a9b827e3154a36acfd90e3ff1392f7850a3ff9d4d2c74a1b7684d73e3f8da15526f12bcb887c381fbff155dbe60a1d353709dffbcb955e621f7f10aed698db564b436ed63a64962f34ead7379353e0ad387fc016948769143f2caa1ff32c95c59f30e9d268da2a6597f1f8ffcaa8f5aee5b4894b93ab10097d8efed13)
(pk 8 32 0x1ae4a4fc871292d5e2a3f9bcbb2fa1eb13d93ff0182b8d2189476368251997247fe1a1de945712e2bba759bd929d1d95c1c4bf7638ffc4e9a61fcb821cab27cc864be92bc97697ba1e531b09dbd768d33a266342ee75da176ed26860f92ddad70ddad71528cdf3a124eb3ef31b1d84c9f539da9fbcbf58ebca4b11834ed693ad9f4b9d6be2ffb20cff5807292d9743ccabe73a341ab8c3276c409e4ad761c6d4e1326bff938ddfb88f922d733e7b26f094b8a8344d5d8f1b1ec45de9376aa49cfef32d70ab0e78c25e6d33a492abddda5fcfec96ae75a4ea64fe5538fc556ec76f38756374927f709876ae21aec343aa3f7f24f8e5fc1bb484c1a4b49de3376c6dae3c6241b25d268f2ee4b4a9ccbb1e1)))))
(pk 9 33 0xb5c4ea615b84cffd7194aa727d249a1f8045ba4fd40aed1e5c6b9dae4ef58a6cb5a2ae1171a3a74264af0b294649416a5292f76197b5cf1ab524cfa1e5729fa311d6b81614bbb3f9f42912e156927d4e0e955250276ab4a372d0f0f8fe2b0533f1bd490992ddff414d884d155fc86820790ddb2388c5597f0fa6e853ef0847bf62b650ff9a14dc97a30dd886f9cae6a3e83899bd4e1da3fe42ce84e43d5b4a6b4dc7edbc268eac7e86d612ffc3a43726659f5629342b7fc7e30e57a854165d2970ac6d6ba9dc256a5d1ea65ae4711d2fd626825dacedae02c071b902cba4b5e4e2f89676c6ff4fa23dae8f7fe7dbb13b7dcf3087f58ee7352b3ed697cbb4787c0cf33aa153a930da9badee148470fad7635db7b9f749960a49794dd67d19786b089a4fb8776133558ce87e6fef8a07ed293f56e4b15bd196f62eb4fc7682949bdc7fd62857587efeb7fd2e8ebd19f77a15ceb9caf143ff25d26e736ebe1169aef5))))
(br 180
(br 143
(pk 9 27 0x1c4973d95bbd0530df6c872f52a366f615bf9e36eb4d322b65146de2fe7db4d8700fe6798e33f6ac2fe0fa4f7948169a5cb26378542eb25ea3dff85ff2955ab77a8487a4c6afeec851f9c2f32cb56a932ef41a1fa14fe2edd6149d6dda69c2c638576dd0525f2a98c962ffbb75bce74eb40bcdbd6e84da40603cf35fcbb478ac1bbfad8dd6f16e1b1caadd7fd05e8ceb01d76572f97f6ffbd6afc8d28bfa05d6fb437988105068524d17f9d11f025dbff21a748d32e0e47b853aa55b23c4d5a571215b5613377a4d6f73dabd150dde01e3f6039ff869d097b95c0363f78afa66ed339476b77bfef48b5a5ff7a82f7708db4ac709d5e52a290c0c2baff324bd5f2ec7ec6ec1dee03d54d65b6997f2c9598eed6fe7b0ab0cbfa5ce16f6b4f47e46f51cf336d31d9acde95c973d97c0e3efdcbfab72952265582eba49f09cf6a11287e03a6a74ed6efbc6e695c60da1e90e65fcd67b0186fc80b27c4b9407ad509023f7cd154fe01d377a56bff23d0a6b4a8e22601f3a3ffef134c77daab2bb7fd)
(br 119
(pk 8 29 0x36351d84c960e36bc20d5b568ffbd1854c79d002b0d897f17ffb635c05fb86b0ac7369765f7a37bcfcc71a9bdd86fcc2c71daa8c20aecdb0a5f794e97f7a328c1ba63845dadc2bd8b66ee7e0a4edef38562af3d8d93ade562fef27dabc15b557b2e25fbbbc277220ff782ef36dd84e76d3a991d93e6b3bc7cdde934fa3158be1b154e87d2e3bc977ff620a8fffcdee1f4ee9400f4b859014cbbc7fd587cdbd1b7657a6b1dbcd5592702cd28203f7b78adf337bd9de1cd62148568520d159b133bee40bc1d326b37bc9b4f64bbe6bffc7602c7febc012c44d15056e60d61e084dee4fbcc058ec7fd3aaf3587df658f0fd)
(br 111
(br 163
(pk 8 21 0x18e072ba693a4e83aecbe2695c277603a75bbf335663675bae58cb277fe03c8f5728fac2d23cbb6fe268ac9ccb624e9c43ae1cae1372bc64fc28ffcbb29a14be51a7eed23c2a013765b432f95f287d63a417616d49651e9b8a98eed70c9c7ffbb23c8cb15f12e1962aefb15ced27c0eaa0dd7f0bf8900f6ad762ec0e4b860d2f8aa7feae17e1657634b65d8d39e96c4b105576125743d20aaec9f634fdbff12803c4936e63ab76570074955fd8769b69cda52fe5fdfc1f3efdfe80e76df416bff5fc468627e0e9d2fedfd76430979a745a072fefb17f138bfe949b8b45dbeced97fc38f78feb01de8caeed197435bb9)
(pk 9 26 0x3562d89abb152593e0d25eafeb13dd7c12da0d73b6132feffc7e54935bcd3549071c97a4d32d8ffde7bf9a7a41a411bee876895534cbe0d2a84eefe8f3fb0d3db1ff739b7080a839da7fef30a84e9b766d4fb24eb9f585f61f9fb27c7f6a6f09c2b0928fff0e49cbb79a0eb8d4d32de66ed547da4eb8ac25db3fa6691fa19fbb9883a7561317fdd5e2b86e86d5bdd8e1f817f4863ec975293acb97f7597c7dd8446c71bbfa6c61df625d30cfc36ed716397f49a53aa309a7197da53a6ef4dd18c793a1890995dbc26c321c9f9cc72b8416da12f9f2ec46576f004ffd2c76f9c76ffb42687ba3ac65d76fb01d1e5da5cbe0d04a744c7d80f47f9bdcc706b7602c27694961278caa5f58b8402df7a420f4fdbfafeb7947d8fb2ed871c60741693b50b49bad3fd332f3a6eaf43b9349eafb12a75723ede685016b09b5e8c7fc4ae74eae483cb98267cf6e11f))
(br 99
(pk 9 28 0xe552d80b280b11efaf54b3eeed622b0af1c0f3e80f0a59847a81f3276807873b882b2c91e0e0784a652a2734a3ff25b0581e7682917a01c0f5fc15adf58965fcbe953780b58baf9c00abd4c9bb953c6c72fa390434ae432b6940ead2f86bd889ab23b7de6f49f02c999b9da4bfd12e35c56d2eb58f090c48ff9de3e9eda14d47ecd31e470f9a4ac2b7d87fec7d43f898cc2768733e9ae4fa05d62a85201828fb32267d4b8ffbf626f0a7b67da15bc1f4a81c0a78d625f25c14ab42602cdfce01e6515997495e93e746dedd982cde0265cc25937f4b9a47f27c0e052ac4bb9f1f72a02afe1bd768eeb01d7c8f798986b9bd654d69e112eca650723c33284c1385225f4bbec4f301e13e75b363f6de9bb0bf2ae202b2e3af7a9615f09d7721b9452584ab07f9cddce835de697a9d7a3654083a6ec160d0522acedef0deacb0a8c975318e2feecdd9b1aff5ce4eb5164d31e75a3d3414ae4aa75af89703afe1b6efe9e8cacb0b760635d6c070d97fdd91c486dd75a2d8ac12bf8d868566a40e94bd569bdc39e34dc55a989380835043e25ca955a5a516caa9757ae594fabe57568d709b1f7)
(pk 7 20 0x1569a16933daa5ceeb31da97f34854aa9f8293ff3db9dd6b625e1d5ea99bb0eaf42d26eb0bcf6c77387c059aa4e6cc380be127e1501b76577f663a3ef44b8d8d7b124d5282746c757bffdce3b24f7b940e6c775b556b9c7f01535bd00e2ad33ab924cd70dae6c4590a579f53)))))
(br 190
(br 143
(pk 9 29 0x2dc2579e14e8fe76b9cb616ba5e0eca83f41acc2a142cdb3a95274b6636a10d6d8e8295ef36455ae6b6b5d5a179db4163b7552d5bb31a176e3760626eb66b50cea2b2f3bc92acbc212d6cd91da3d0552d598cdad284bcb75940b4c8cafae16e8ab1ff1fab50b4cb9ced3601d793440ada7424cfa3d5a769b28798c0a149c24d65d3d2eb27cb73bc14718fee738564fd829376579658e374cb0e7079b25fd2dfac39ce32ab1c9f86564312f27d330bcb4a8797f2fa05146e5702bac560a526e706e51731c6373ff052eb1d5cf1e0dfd654ddfd9b41ae7178efc7794c85ee74506bb4bcfa167e7d31d4bba6923e998c8101d6ed0f63c317534afe2ded760b34afeeb073bd273afae103c81cc2396b5cc66b4612141d8e87b515a4dc2858d2d57f69a54343b35330a58769afa5bf0b1cd206eb1b93e35c3814ac8b27f00d6e937597c964af0965f51c86caddbe8dd2f9ec9b30d8e87ad7b993e591313fe79913fe70dc7f7d69f2b6fb348ca97b0ea19d49a1649f0a54d35e653f9736ad0527e4d26d3261dc2dda19dbce095f6474eac93f6612ddd70cd4b2ad23b56e14d2e63f9d65b470a423c08fffeb9c149353fbd)
(br 119
(pk 8 32 0xd50f2fec7ddb5602c6efbe75e47c7fecf83f614caa5a68a3cd0d2dcb0fd367d7db454e9ad619386c5e7d3f91cef4f84ebe8feec4dce17c1cd3357dee85bbed3527499ac56810fc9f4e84d16bcef7b01ffdef7383f362d0a9f6554fc56c3a2d386bde590fcffce709eeabd4efb722f93f6e81d0f3ff27cd9f6c761ca77b6acd40d5540ad72dd7f274acf47147ddcad9de6b7380b4e9ecb76a8a15eeab784ed)
(pk 9 22 0xc01e14eec1a572d7430a48e7fe5f29a15ea063fee77085fe1a3cbeed0295b0ab991f48ee11d40c7fdcef5dd80d77fd0fbd42b1ccb67fe0a6c3ecffdab37a50149da5fddb9d1f67fe5f2fead2bb4aef4b029eb0d22a899fb01e6ced92d3a38df67d471ff95a9772d59bb09f58eb03c7d9b16bedbbc8ecb96b8348ed5b2cae0e0aa7e8f5cc9f32d0c9a1fb8526b0bac152d9b43f11efa3e0f8aa1843f386f6d615b07e3702c1bb4bb67d1db155874c3b62ae74d7d8fa2687d4afb3e8e614afb54ad83fa1161b7861bb47e943caa7ec7cb73f01c26a14f8370ffa8a7c204dba0f38fb7ab84b75beb6ac091f057ebb47dac26c82ba6d5a7e93739da1a6c150dcfb0b328995dd62d49d79cb01b5602c7f2b94eed69a7572f6356159d19674ec9d1564d951e0665b09eca736694d15cf65be112641e7b41ae134dcc9db91fcb07ad75712d3f78c576877d80e10f6e3fbcb9ff9da76c5b4b1f70b056e3f43c6eb4af3855ab0fff53a016e73d9fb2ae76d64eb5cadced53def9)))
(br 137
(pk 0 0 0x0)
(br 143
(pk 8 30 0x6e8fb77dae659347f31ae287a1657a1fbbc07f6bae267fed98caf5de85bb6a16f1bf564abb4f66ad2e099561dd79de8e638abf7fa9f8284ef4ab5f6caed92bd3dabc1492e8af72dcbe2591dde51a7ebfa168a8f568776b8dcc7123ee0b745bbb06971f387db7a645a76cc682e77be98dd06b18c6ed84deecad5d617fd235ef4783f25d7699635ba5531abe473d8974e9579c9d6f00255b5cbe9a63bff1bcfe4b2761e2b1af59a4750a49f02728550d7580f1ed6ef1a31a345fe047672e1e9917f2fe56afa092fe4f8bbe16ea540dfb6eb9b9db2dc0de14709fef4b32995ab3093e01f08fe997d412c837350dc77d841ca957dbe8fbb76ad426f052e1135b)
(pk 9 34 0x1b5bb150bd8727d0ae13e6a3b7514473f88f274c858e3dbbbc63a39fdb6fd39f0bfde73eb7a45f00868ef1f410c1e17b0e9b87db55b2c785ab2d76f1fc9f2699f39f43f9c1f8bf6f4e2d87dab708b4d4da38d7101667c2f49cec2c7ef793e6f1ae3f8142f33e9923b9dba148deed3ed8541a9716efa0733ea16afbc14a6505874980ced4e91c371ab7a1e17b75152725d4385b8fe9069da47b08e16ad2b0d7895e73787e76cdaafd3071b7dc8da93897f692734f6dfd92cd2c678d7195e8c62f3b6183cfb610dc635563e9fb0e02cd439f9383f14d493816556b62dd493a1a6614f8b68eaf3eb480598ed449b48a63fd1f3b48a1f9d07cb6c7de54e983762504eda747d14aad52b61af620f8d756ad71506b4cd341c3f3fb825e392e8f0a9b5defec2f1f2dae312de32babc996a23ca26bbd6157834763b785d60a496b92b84c6adc2b64be7657b))))))
(br 100
(br 175
(br 126
(pk 8 29 0x6fa397e4398ccf90e29be2705efb7e0623b390a1d18c7f48c6fb6110f63af1f4de79d3a6e1149cb99f48770a49d84b26c5c7f77a1b658031e2ba7dee0ae06f74704b3a193ec75f9ec10fdb4ab7a4fa29bc03f42cca8b9f614fe0374adec403df91b297ef2edd10955bbcaee74dc7667379bb3797dbd63a19b4288c6f63589edee5900cfe1324fa4a0edca87d97484afcd2466d375be43dbdce4bc4ac67def2c9248f5e7db1171fdde95ece7ba7cf73a18ccfbe9d7bb1dba0befcae1b6d12964464fbad6165479eda8d297adffa47433480f4bda57069cd175095eb90c8718ec272ef76fa870f89fc2875d6c167da4f9f5a4c7e6b1474455fd7ac59601929ecccaf276fcd730e87b7aef0755a92b739a12eb63b74f66d32cb2256527d621f3d)
(br 164
(pk 5 17 0x5fbb78e211b3bbeaf5c3e7b4f60649a8cb2b1b739727c7f)
(br 204
(pk 5 14 0x249467b2cd7a1edf24ce80c275ae251fc0ffd7c3ee6f)
(br 194
(pk 6 30 0x51e9f73799dba771eafd2a86df499a52f14f9c0339a95dff6f51eb14fd6b8db0e253d8d72c93ef337af5657d378de479d09c06b1921d4de8d79255e1)
(br 102
(pk 8 31 0x6eefc8eebd0bd61dbe6f2ecdaa0f09d5edd37e180ebfb5cdfc492c7a03b9f177ea0e63d2d01cde13b7fe96bbb8bb17522c09a9612993f13df9bb6d8938c225b997e346edef96123a2c11b41f12534084f6b87d779afab5ddebf096f63d272e591469f18c42935898ea36eb9c07df0c3eff9b685099aafd5ab5d8c09b1fd430f9f5c1d1bc1c29ef9c61b60ea3d209871dae246aee197ad074ad811d7840dd63a5875f9dc42adde97184c420fd6ac9bd7bb7d8ea9654281cde8231dfa7e746fc525849bd0d73416e917e865f484f610bf6321df435eab5ce16a61de6ee34f998ca33b68e7b4e5c9f2c9b2bcd7)
(pk 8 34 0x152ed8e6a99ab9e2ae33613b4c766aef3b6de897e37f629868a77e1e8bbdc24960bb19dcbfa14464379882cba9732556a4edfcbedd3a32fefa39acade776d02739b147aad090685dce25471db7b61cde9bbfab2f59207fea7dc2b15ae06e6f456535d27b7583a4f8eb78c3e65fa7b2edbbad2c3e6864914c0c469527c4a8ebd59cf7a6ec6ec1e293ef309431d59cc4663259ecdf7e397c397e17e11eeca29df84e9357084160fbfe4fb0e273ac8ef527d0ed71a54c8e13a556b8732ec4223b7894b27b61c9f0fb877c8aad77127ccdef75f849dcf652a673edfd1dfd5951d27d872c8955a7b70afeb19d03b1b4283905834244add49902fa1ba1b84276e8dafd6496dfc4631afe553d9de4b0e4bd62b5cd7))))))
(br 180
(br 126
(br 117
(pk 7 19 0x1a7ee1c66027d9b4e95c5b1442b364e7b9fd5a0ce2f586df58c633efb85cce4b739ae690539dec06c332e3676ceb8ad33195dde3fab486eb939e8950310b766b06bbd5e1b0b8977a039964f8fe6b991b73a4dfacf69e1aef5ced263b9)
(br 143
(pk 4 10 0x1d2d6c273dabcda0da7e96ed5a1f)
(br 109
(pk 8 27 0x3dd1a5b4de29bbaf35bfb37a1a02cded31d8debb6fed60f06f7b295e6b9eccea903de90580b1df9a6ebcf87dfd84e673ec7db785483d787cd72d80e86a1428ed8d11406e6f31180f3cd9f19fad083d6f49a4ce5bc7699bd0dd2c19adfb9ecd86b86ea156c50fb7a8561ccb109645d4dfccad3f9bb1987c8a0e9bb2e39f66dfd9bd1b4b5c6d31d9eccf3210749f63fbcd71a85a665cbec749c966ddeda34e381cc345d03c7d95bbd8a06aaac44633e96c7363ee7433e3dca79ee27bed9a32559f22868cbeedee6c8a967b3cd2fb74140158846ba6585c9f016579ae2355c539bd93d9a7bde611a67723f648d01f49ecf36195e3ebbec0f3a1c05ae4fae1b81d87c68e8c6cf6403d29d62901e7b79ef43def4fe32e212bd691fc3e67cc6de8db627b82adbf)
(pk 8 25 0x6a7f8dd29e1396406318d9656c8ad2ce6343ecb7313cdb82cdd8388f37dfbad8e35d3a4790ab833f624bbf1be716cccf6589439ecce1f1aeeb39f1b722e6fcce6f65508b4c6331aef32874e8df780d7d95d3e379e73279975019641a7b2873193e35dbb5e17e334bb10bb8f4fde80798dce31e90feb6246d19ba47fad3309ed711b028cc240f0c138cd8edd8340fee19f318ba6d3cd4dedd697bb1dbb1ae86eb0295c0ead23))))
(br 162
(br 86
(pk 7 22 0x53eb77f5dc1cdf5e38b0eb89326ec1ceeddbf7a96d6229b758cf5eb8a039efd6f43e3337b1dba2ff8735c47f6349f58a2a780a4f9f8b475b7a7a93cdb4c03f7531202919bfec95e8b526634b2f857993a38f)
(br 158
(pk 7 24 0x4bdda62c8f96d8724cb5bfa7ec69a6def5847122feebf701b1bc203e388cce49e525ac5f4f76d1bb25dfb74068491ac692cbfdff0d78bf9cf7ec67d276a4b6ee61e3c6392ac446477d318493e5fd3a594f)
(pk 9 32 0x73b606b1be9a31191c253d01cc6533eb9cd6e834075793b26632fefecaf2fedb022fe96128f141cda9b9ecb852717fd8a4a1c03d7bed7a8bfaf18dbfe88e53118f41f63a96de9126319f447a96da4f49641ce22fe17f0c68edb1b638c518df6839fb0fb41fcdfae57e290877374b059964f8fe59e87348db09635f08e29848faedb57b757e6f2fe5f25bee9071d4472f4073d4faeca23259b5f4fa7a2d69e906f3d7bbee9632759670ac93eec88e6defe3f67d37849f4bfb6b1d95bd5f8536dc572f42e92ce1c43e0f2580ec71e7d0c6278b62478c64783b4cde8636ca3be0f01d7f5f92c7ab11697d6c429e995eabf029bc6dfd01d962d092dc558b0e630a7a5877ab696582c9f478fe398175fb19c2173d258146cd26d06b1fdc416ed8a71eb104adb2bd67e57b0e4c221cfda5e815bf8b52623092f9a96d1e3f8cc599f86eee0f6df9aea91b7aa759446dfcbfb7a4b0d75b2f8f51fd60c6fa36cb1532266bc2e2535aa471499cf8046d854fcbe36bdb872bcd4ce6b02a3d52ca4b734537d069a358b0e34753bd1aabd877d2fa7eb1f70c714f4638397f77d23fbace159c680cd4c2eb1e4afacc240beb1c47a46db1759d42559094e9964f97f4f)))
(br 106
(pk 0 0 0x0)
(br 112
(pk 8 29 0x1e651ab4a637a365d5c5bae7655cf9894e5c2297b9bc6a2509cdee682704ed1914366d68c13b56d96c36d3d9a0faa8db3f3ea285d53c465b6f00b35f73767a89ec217f1bd9a715d13c4f9fb9ba4f356ac2671b6f4a3591bd4f451c4b2f542ab4de5beb070dd974d18baa64de6327e91b6ffe7b4bd34cfc696de610770b7f2a86b072a84ee69668404e09ce6e295c65728d2f628e6a782554ba0efec6dbd96572ad6ee04d29fa04db0c68c75a7896bc07b2d82c4f3da1b85bd3f85709cdb7af73b8f595276eccd4fc964688d0cda6d9972be9072cb559fb5cb7f3acfe75348f5521b8eed4b653436f4584d405a659468ee4bf87ade2dc3d2c167ed2f5bfc55f86965cbb42e64fda788a4f5cb2873d238b85bf9fbad376aa03ac9967b1ff1a1b5795cdea17b8ff87)
(br 54
(pk 8 26 0xddbacc631b78e8ee668cbfaa434b1b789482d526f5d636f53bb5991b4e21bfe81868cd5bba4de45633b89582dbf89cf67babd64059a4b2033d92dba7793104f71fe7bf7aeed0b0749cd199ac73699f39d8d4d524b6e9dc1bfdb91f6bcf65fe19f4c679aa9278bf882fe86e2573b8665bd214da066ee19ecb2433b93ee733b8429a1bac1dab7b7214d6406e16995c967b3bb764dbf97eab710c77eeb1d4de4b3bcfc635f0cba5ee435fc1cdefa7b2c97c96b95b37a6f3f93b87)
(br 66
(pk 8 29 0x9fa99ee8e8100185fff8a6f4d8f4377eca2317f4b7a905e960b0a6d4dea3dc8af536d18dddba69fa239a48e66fa68d3f2f88e7a636e88cee37182c7a93a39b446f53197ceefbbb14dbd77f5839721d6a65d2b83b7a6b586297c96f517f5b17f75ac27b1b1eb05a39dc417f47dd2572feeb37a8e592d88e7a6597cc69d3b93e371bd3b96c1e7e35c4e62284c36e912dd8b446f56f4963d22fd3b9a412d51c93765ba1998cde91ee4473d60b50afcee5f657d6e8161bb53657dd2ef11bee257a9263e455fc7a6695cbe636e9dc463713fd60edb1df7f15e388957edd7a952ee03ad9762b0592c5a63069ecbe3311a7eaa34fd6e9ecd2476e974ec88cdadd9b2bbac7a6e98c467b778f6bdbfa7e69125f1ace9a6fc26deb789647c393a7f)
(br 60
(pk 8 25 0x4ebebc639b71a18d7314c2894551bb9bfb0daf97196e4c4e9cd471e7c5ddd89e47a44ef079b6daeb0760b1fcf659026fd9f46b834d193c6efe98c7b135537bce0e2d2f88a0e3f9467646b98c9e8e7dd237a0be90cfea4c1cbe658a6cee7098fee12cb9a0ed92efebc5a216997c8e7711d8e7403a79dc8fcc519570edfc076f476d0591cd1b4c9e7643e7b37beec739d8daadbfb4aa496dd3b96d87b9)
(br 84
(br 117
(pk 8 25 0x35cdb7a9311af5cb67b469fafedbb11e29379a9a446e68c624fb0a3eeec24d30a2c9b78c4a8d72ea9fc9c7f029a7dcd26298a69634a8ed9297f34a15d18865fc77a45cf63bd8d14d72c84c7f3886cde8b5a3cf7afa6f67e6999353bdbcd2bf8fe7b2ca786fd435ca3eb15bbd17f31e96999dce351231b79a4e241213770c2656928d4c7ef3a37ab29d090b9ed0b7b99cecbe98c76cd7b9)
(pk 9 29 0x16c710bc9917584cebf738db7a35caeca057a87b2931d89ec6133889e66b9a59016746bee2a9ae27e25b54c5d36d69bd3f9a4a63ea92ba64d631d7b51092c2e35f72299b7594cee76f5eb723486cccd195c9e178949d632cab463b98a9f95e0add7b8f496371a6361f6f46d85e36c4a742ec75c459bf8a2aada99b4963d6ea0b066a6b9862674a046d95ea056f5616292faa4ae35dbc2c81a4276da5a677b187c6f62c99f6fddce2c9b36a98b48b0cd2de49fa92dba5fdd95eb9773d8de8cd3dbb2bdbb36670ba839d4b76c72bc1f8adb2ffa4ef2fee6836372a9ae1b3f8a91c4aed3656ecbf9cdd235c267b1fdbcf3068fe369d6e84d327b631a31c466631ae059a5de798dbbd7f5e052bb695e09edbaf1c4c657098dcf699d6469a937a85835b642ce27b8642d7e213dbdc058c6af43ef6f55b7277affd0340d3eda9cd4cdef50cfeb74f649ef4eef7436ecae461bb3b636caa65d099edcfe6ad2fccee7b9207dc09af7bb75ce0a93836b0bbd4cf7af3693ccc38a164686f5378f4ee5feb))
(pk 7 23 0x15c9ea69f9bcbf2fc47dedf93d94d88e4233258f49fefe5fdcf986825727113d72f6451e96972bf835e04a665d8e4b2fe6f6e8b5ee3d3777f5a2cae7d42744a3919dcde9c253b92aad97eef69824d91a1f7bbd5b429906befc5a93b1cdd91de8caa2435fdcde4bfec475f)))))))))
(br 126
(pk 9 30 0x7b80cda124f07cecfaae5b61c1a094614aa3c4611bfd6ecef822840ce68cd610285c7f6a7d6bfec383ecc3623b6d35f9a84e513dbb318f7749d3ef78f4da1202da69f9adc4cc2cab980cbb27a7e8f028fee59aefe91280a85a6212f8f4b2252ba1e051fd1e47b536bcdd6b08b6edbdf9cd2e719a3c8ceb2da39a6bc477b1f49edfd2878067f118c77e5b35276c44f472759623bdbac4ade7b807de6f61d3e1e32ed0b00a297caf44fca13bbc9780d613509119b748f55e4fbad2ae723b388ab60171feb74ef6d229b5bad325b6c427d6f2388e24df657bb34d247639e98e63e9630decde7007b9ccd63267e9bc3fe934a65ef0f1f3dcf7df8f11cde467db0bec1f653688d87069b2f30bb4c4299339bc636ae7479ae73a9c659ece70fa9d8ec47bc7652799c53dbb0fa437fbf49bece53ccb29edee6332d5e4f9a5bcf77dfd18cd70c17637e33a7c8c6f4713fd62db4bbc6da7339ec5a7dbac46f78fb9)
(br 162
(pk 9 28 0xd2053cea4701fe9f56be523cc6ca0d77fb8b95902abd9426f51bb63471217c0ff48e7a47ef91e3180b6ba74de2d75fee4db4986edd8de8e0e1bd7fdf01febd4fa9e47eff14932e58ec4635c8d74f4e80dc21b93fdeca697d3d6fedd1bd9a0f6bc261e1ae5fd97dc13be27ec6036fae47d617a8c636dc93ddcf77d3baf93f31a29d927ccedd3b9b6fac3ac8df4f93035e14639511be9b5bfee1215170ecc22fe637080c947fd2138f18dce3fb747549c6fb10188d949d6e97c47c2057a91ed713845af2ffd2c58d1eb5d546303ec62727dc2770995c2fed4965d95caa258e2d07c1cf7934fcded30bff0ef8ec8fca1541db8b1dcfde5f1ead8578f2283994345b1388c9fff61ea3bd4474f2d76519abcde3d7a88db7ac8a4fd642f23a046bde33108058eddabdbaa0f378de7a2defbd4aa094f1a53d4e9973bdec4af4b04b687a507d7fd16cd442ddac21f36b758e4b7aac526df2d0da078242f3ba579c4ffba9c4efb93ee16683e6b9cede37d78d51c77b081bf40d2384e03c02332aa30a29f5d3afa4b2ec1d57b1a1cd6bb0eb0e901c2db5cf436bcd6fe93068f52aa7c763b7)
(br 112
(pk 0 0 0x0)
(br 186
(pk 8 31 0x58505ba6f5fbbcdff476670f9ec3078f7fa66596fa16c77a9ddce0e3fb0e2d3dc66245b83ad9b4694712954c7b9035026f1e603e9f9d8e1dbaf4da858cdbb0bff870755a5dabd53a4735870134839bb5912835eb55f736ec6005429ed9cf8ec4af327885ef6ea743da6b08158edd2babcceca7793040cae91cd2ddc9bd6118ebdbaf523db9a5b47f61ed717fa48cd2be5f93c666f3bf587732a7e97387b1ba3995b44f33ec709739ec8b50b456359c5beb34dae75e732d731b7b0ee156afe13c1d72ad415f87cee7d71fc462d61dbb22afebcbeeb49898253f5f4abc023b63339fae9e57709f44ca76909e29b1)
(pk 8 33 0x18da66aa4bb00e3e7adf37d171cee16aa98dfa00f1f5b0b6fcb9d87493e330b1ba6e40cf65963029a5f6bdd66947385f4d72c2a96eced9ec9e051093ec733b28f5ba5732d5e779303e639c1e3fa5bfb9c0dbb49abcf6caeb27fdcfab097f5e931303d6f84e3b2b815ba33bbe96ec33e99339fdc16bfb63ef4fc0c8b61349d9af1bc1a82ca7b16bdc25ba2161d429f95f720532db413a7dbfb979726b8e172f122d3cc1c63af3b21f584ce9527d65ea3481b851c3d13b5cb93553bdec6dc050dcfbdcea76f9bf3f105d85ea31df83eee7d4f2d70561c8e73b7e4ca96757e9650358db9edee59e597c7f)))))))
(br 127
(pk 9 36 0x1358749c45c381f9cc3efe12f71dabed59153f333dc36a4f952e4643b757bfb5346ba091a139da592e87ec7169b4bb49dbf98e4611fb9acceb097c5427554ea1f9ed4fda95e57f0a7c2a8570f0232a6897b74ab9cb226f093e6a813619d68655fd7ae68295743b9783476b0b864e8a6a8502bee21a2a6b512eaf50a2ea766ddcb6ac9d12e465f70995a9d96adcbe702b6e93b85ce6c07812753f6bbd424fe56ef51e9e62b85ee134ea6681569db3ad595eb4ae5819c311a7e593dae1f2f5923b27f7a3ff13e769b63b61d6e469b417e725cafe5eaad40afe0d52e573d81afc315761225d940eda154fd34e15f3b4aab5dea8156c78dea7eb0a3e4e6a26c34093eb5cfe385ec195db0e4a299683c92a50cd5e91a37b24b423dfc92be495fc4d57428fe432b97199f0bd7c8f7026f52f1ab8a5fcd55a232c9da810724b680e491543ca3699a31fcaa574fadd6bf984e8cc77e49f7092f2cd7a0a142e813b5ee3fad713)
(br 137
(pk 5 24 0x73b2cda5fc2f6eab4a30ab764b77d387e125ba3b85613572dbdf3495ae9d)
(br 117
(pk 8 33 0x1ce436f15a619717848b5201ed7124b63854e13b2fead4ba0a6a4b97b56e584d0221f943ccc739b5186c9a921496babcbfb960a46c2a82c749a492c9f099e86ddaef05514baad1099dcb779db4e5ba4b784ff970915dab728f7a3b4052eddf3f86fa285ced8a1f850a970529a02d614127c26a756b965fced49408cfdc38c0852edec30dc7ff2179e4496b81d76d5bd19a30eb026777bdc12a335107c9990d7c8b5a5fc6f534219573bcb95eb1cbb090fde6ad409abbcbe2a15cce5fc66adb7432f946827a7689ade794fb960661560b3b278cae5febcbfe4a36fead228392e799ec9187b5c718fe2112e21e119854ed339cede2eb6c4d7fe5fdde0a5e64fab5cb41df2dc14a18718a904484e3d139d)
(br 143
(pk 0 0 0x0)
(br 126
(pk 5 18 0x7ba6bcc66ca1357a49b63c33de99e28356eb09be926c46c7)
(br 111
(br 164
(pk 4 6 0x32d26ed5fabf843ff3)
(br 194
(pk 7 25 0x76c1505454b5364ef2e435f1fb532bcea4ced387cc5778f7a495856ba55ab09d0a6f3679f2cdebd8decb1d99d04929f147ee24ce9469f8551e824f848fc6545093def46c3f798df25bfa093ef73c6bf72d1e6bb7cf313)
(br 146
(pk 7 20 0x19bcc4d0ae56ea6e4fb9c03999b86828592d33743aa4f0d8e8a461ce7587bd27fc25fdbf81bc93b65961d1d1d9bcaf4ed42b86fc43926f0fd055c49156f4aef18e14bb7b1e25edc23f7)
(pk 9 43 0x3b68b274987c2e829b974ce7b441869b93ee10a99866769501caa2649efc7eceb256e23e485797925d937615209a376adf7f43c416a35ae49e711e1509ebc9f2eb56e75ae673d80a804be0d2ec14dc832a213d88e1b1ce746867f9d154dbf8ecb75732d799c3f21a4f2415122d16bdbbc60aaf9f28b9875afc2972bdbcc391fc26ec545d4752afb90c86754147ef4cb0f0bfc90079f9bdc326187e3d72e8549f7ba1e669a25d6b95e93e8787ee5b561328c2ab239ca6975fb74668f1c67b4328dab39f84ed81a6c9f33a4dcbdcb2bd3784f7c7fe1998720f411554b56dd7ffef4f1b7f2bedc15469d96994c3e68c86ba6d3ffd7f0b96eaeb0a2a69b21f85792de5b8b5c54f69a376c3e953c6972f8231541549bd6bd2999632dae215483515874b8876bcdc5bac368c13c3cb5f7f12edeee82af1996fc87243c7bd36cccb89b67fe938cd779c2ac32feb76e9bca624e70af2f2d757a5ba4b38ce9f24a8c7b59cce74de1054a311fb9ee16daee58edbde54bee5ebf28caf49f33b877c7ba1bda5189865412e39bb744c3f2fe7696ecf5ee161c5bb843faf2128d6bb7d0ae7f39d))))
(pk 8 26 0x3c724e0f27c4f89ad79d33f5eb886624b72bc1d27efc3e4b8975d0d8903b876fe1b65b5c13578a45e7134fe4906b0c05b0ed5ae35e231fdcf7eb5c664bfcc378e433856bab6fc9a335bef4ad1987e4f8a93a76c36e71b8ab7b5c2e38dcb6a768ed04af466670aafc9f1fde61377ef9274e6fbcd3a78c66af5b8354eef6f52c3b64ea6e38dcbdcb25eaf1fdc2d6d7136dcc7fec9f4fced258cc26a71d8d749f702734646a4a5c7ed6b87cdb943a82fdfc97a181d9703e9773e6712f6131aae2d7e1af1751ae73eadde9a131fdbd36d023f7e63353c58f))))))))))))),
(br 143
(br 121
(br 110
(pk 8 27 0x2353f2e94a2171c890f7d903aaa76341a52eab0fda49a5d27c2eb566cbed542c1ac74290f19f346ef49c1daa3314b8e227fe0d81f30eda14d9ffd83d1d016dc415eba856ed5f3ebb30d1b1fcdaa87baceeaff204cc5f02ca541e1dbb352887bb644333bece14d52b4b3ce4bed806054e9909daa7b24d0b884d42f758adbe0d5ba78d29e858356ed52fb3419835aa443a2590a6ceb0d2954e1f924def386e1f8eecdbe01db80d173cecd295c49693aa79b1c9a92734cb27dd64b348184dbd0710d0fda60a9dabdf0c2ce15f6a7335f197c7f21c3d87775491f7beeb57085b37d814ff0b88adcbe2fbb6c3badac36ef69bd8ae75d9967aab7f7)
(pk 8 30 0x4985005ceef4b08def3ae99508047f199b3dbdcdfa715ee22486a9c37548dbdd9715297aa235db1f62baed3c4936a7eea5677b542e7b09bddd6eead6816ecef1f7bd2784ec6a8575bd21c101d3d82c7550a55fd84f1e7f6662c93c7657eb3bd2f29dec5d73481758097af0f21869ac1719ea86ea926b5f21baca58e97643fbad9a740e74e4d199765f099d73eda5526ade93c06beccd7c64d3ae133dbdca549d4edda74cb93dbe86af6e2493df61f9344f3f967bd00bbabad0cbb295025f6edfe6ed0f0061ad733e59c790bd62b37666a93cda5a9dd5bbb885fb365cbb103aabcf8cddd4f6965bad733e1a44d25d8ed9b1fceb9e7bd02a152a7feb5c33eb539fe7bc7))
(br 151
(pk 9 32 0xb34685f240a26c373884d53742c39670e4cc67b724ca83ff881827948ed1b3392f354dd0b4ca1e936ed2ab7f304b4316acd74ce13bad1ed30293cdb2ecd4d9583901c91659d3e1c9960307314966aa9498edbb568a394a6a1e950dd37ef21bc494f32686e935b9aa65a649671f8d392266f7ba9ec0d1c61bbd193e51a55279e5707b30b4dce5c7180ced0dd268f159efbc38cf39b9461b2b25a60f20bcf0df2dbd252efe71472af1017bad3841874e933a67a536b924566a9b99ae74c85c3915b38be0639787929138567f2ceb42b77a4a147f33e7896865742d063c3fca90c926739a100c7257f11040a52b9dbd214e5e20786ed1cd2859c076b9de94b9d2a4d258cdbd43d267748f3390e8799788ff9d19da5f36033592b7507bfb02a169b95c2e268e31d93e490e5e620f4c1e4166cbfb01a7cd5bd36214eadd3701d3527ccf91a33827ff799e184ca4c5f17c90b8b4420553959059d3a33bb4325742d6eef66843779cf9a09da1b95c2e954e99d32dd8cc070f5aefb)
(br 163
(br 97
(pk 9 23 0x3ae36ad4a807deaf1cfc91db39088fff3bac421c8b93aa9352c8e4424b277ad37d5276295bbb05c8c03113ec7240c618f19a2cd9b24edb768a565383a9c8bb76d986ea933a8a1ba95be308eec926cf353bb68f8213be6af0b934d4eb8ad37779fec91a8ad570475f1c476e043ce7245083dd61ab3d53569dab3760659fc6ce621d2a01bae778dd3a3210eb702b3bd53b406321ff119d355718d9fc3facd3421c76a4e82329d26b9d5eb733105a7649bb7588d6ec5211b55347f7f6a287f395ae2b17cf0ed819346dd66aaf04bb3478bad7075f18d82fd79e15db838f32c9da548230ea101eaf9bb49b90937a913aed1b806fee48eba7cd4ad4d30f9e24b3fae28a50e31900ddb67be3039a9b18eed17064eb0bb1f54e47d958fdc783221018ba566ac5c9acf49035651efec0fbbf1)
(pk 8 26 0xdb54018afeccd0f1112cd5cf578c82b190ad9e2e4deb357ba85615e7bbadb84456176ad68d53762e4bcb26aeea075079db2bf14eb1ceb1a6dc775b7c701e8fdd93f233b4ff0397cbb169278a112b09b3acf82fe276ed73547da7502a17752eab50f75eed8ef16ac46cc3b72444b5fc45db31cb1c141199e962f5af3722a2bc4bb0081da4d524ac7d999e20a5f4c99a2e8c223683cb5eb5fd82f5e67cdd02c74e9dad187267c49f54462e0bf884674d5a744b3b01636f8f3c67a0a1e39788b816cc054cacd1e5d40be3dd82e835ea3))
(br 159
(pk 0 0 0x0)
(br 199
(pk 4 7 0x9dd2177399e0abc0da9)
(br 97
(br 175
(pk 8 23 0x57dbbbc3226cea5240c9788e4563f8cfea9cb0ebb7b8c46568422f190febdb1d1af9ecea8bbe26ecb20ca1fd65f1b820c807e6ed137f31b3a8be9b4e1db024a6df1c1b0da6d7803af922b6a85e662535e2ca69d93d9490bc563fc281d8df999cb7d549c9ac38be56f1a7b305c0337ce1a2377a6e3a966beebd3549dbb3fc93c7843dba296ed59c82e1d2cd7679add665d966cf9108adc2e2f089ab6f6b844b34ebb51e0e8ebe22f95875c39f30b976ed39705d7cba10f276ac56075b99e9)
(pk 8 25 0x468fb0d06a6eb6e08e74346aed27c41af75cefd51ff2bd1aa702e8276caf5a8cd6ea745e7949ec3ee14d864c705d24930a7b2b99cedb515ee2069f6a5016297bc5757a639ff3bd5ebecae276c7fcce1353a3e6e0ba580eb557869da67fcccd2947f6ac8d0fcf6a73cf54ce321c5cf14e49d5394a57bae3fb55ce131beb104060ccdc7dcebe31f67181b0b269d7e8c0d69e73b67bf32dd0a7f97676bacedca49d9217c34028f75946663b5bb3f619ce8e23fb540e9b4df1c89d68f63ab5bb3bdb7f695595e9eecc3bedc0e9d6a8643fabd0bb5453be4e352b75885718ff91a7b09acc23ced90d58e068a192cdf67b75b55fdb766c8d837c417edfbced8647b032533a214a8fed593e3dc975bc5156675d4e37))
(pk 7 21 0x8d028f13b3a76474bbadae8f23e9cd33f451bbb5c0cdd8997edc20a147213a8ced78e9330664446cf8ed47b465bbfb3460322c7d98cd758c8ebddb54227f176ccbe56696ad6bb392a83ce19e3d6babd66519b)))))))
(br 151
(br 136
(pk 8 29 0x1ff7381dd988f39994392a742c39ce5a7e69567a664cda4e0e5173fdca77b15b4fde79add6b929ceb79d0db50e59c1fe4a556b9edde5dadd3b4267bdc7e018e7cda64ed3d9a8ed6eefde820e7a74ba7f2ccd9ffa54ff0fe4bbc9f3a33392f4c8e56e94b7883e324de251db3c027b4c99dde5709a9cdb8f43007e2ff06914de85a640d36333fcf6f1393c67487f495b75ae1fc4afa5dadde2b5d2aa14eca5e69a0ba9900bad1d499b1da16570b99fee5dbccfe1b01a550b67a3db7eb976b7475269f3d87f6712bbcd52f46adece958f14d27c37429b666ad773a74b303b9)
(br 164
(pk 9 27 0x721bc5b1fce609279e5333ddb0f1d6562126ca8deebeea15d684c4d14c83279ebcf81dfd8f7bb108f72a8583f416f3b614d027697c05f7ca4ddb96b98155a5f0fd0b1c40c82093b9d171e793566961def416e0f79ec2b6f3b6a920ca7bac33bc3fa5495ef3d83f6fcf8f1a63c56eb3fcbe76806f6f327c2bcf098e4438f6900dbdbd707814275699e76a9a6401bd958de9f1be7449db37bee3d8e43412c64ff119e1794f48350cb62b7584d32658949eb910bcdbd27d3a769ee2c858938a768647f4a819162d728fe71586a584bfb038a9876eeff30fd876988485a690bad4aa3df437117cc2f3c6b8aa5bd27934eb8b5b09feea3f8b6eebce17a3c0c397754115cc9def31fd4c82de21a7fc41fdbc9a20f14ea5d6b8d073c79b3e4c76f1414a5de1bb4d32faed36106196d329f0cc26ce4effa5b3c5353276f9882b74fb780d2a9d0ba3deefb)
(br 171
(pk 9 27 0xa7a50a4d3ecb60684a29f62f5992cf36181cf66f2cfba9c9dd4a75a498f3ba87276564302c20c92ecf69d32e46bbac3a934f389237fd865733a296c03c91284e672b4793e7dca9a42bdeb348a37255dd449c33b269ec0593f9e1596d6fee7b9bd509c9bd4e8b2a1f73fcbf250276ab5dd49f24f98ac0599fac2cf480c56b8c05b1a5d872029d6eddd4f64b8601eac86cd0dc831efa6f2ddc8ceeea77586ad3da3c7d9599b0b10c1cb68e95eb561f93a76253977997c857daeb5cd24de02c06659da4fca42fbccec9761fc9397349c9961327cb37d8e7ffb26825292db4b765d9a86f6e24ada1d09ce1a0be9a7294f59a4730b10d02fa1f8e3b32cd9d53dd473e7dbb4590afbad68129eb38f10d66ba8109c8a66769f6d36fead50785e1c8953365b94cb70d008da7e7f92bd64a5bd5a8f7d2fa84ed6f572133eddd6d7)
(br 192
(br 140
(pk 1 0 0x1)
(br 118
(pk 5 15 0x1b56bc4a7a4265fcf275da9f9eccee72341ab77d775)
(pk 9 35 0x73b7a0fa6cfe7dd9aa436961bf373a640b56d0cd8e6052c96c4b668ed2f44a5f2b8df0c2ed20237a97ce234ae1701782c7df98df5a5677525a990c76ed04b072b29b6e49dd5a8d61e1bda6493d9c861d1e9339962fabab4ad6e15f753b4d212a60ad0f4573b964a9bd2b70fce5ced0c895bc59e9fb9e7b06f3393d02debba92cd87e533536cae25929f0a706161b067bad080dfd5d4bd2b9308b4c60e624fa1227408ad3195af84fbedb61f9da53928789b8ecfe15ce9cba3a257985c3f27cce195b9da53cf508bccf45299eced31b9c24fb0bd524f5084e4b131bd693fa3a1b92f0b99e7669c9ced9b27751b39e991b33cec66590bc10d85d2c6f5289912d486ed42c7d82bcfd252b4ced852a50a4aa106e1ab4f6427699bcd925e3f1f64267b7be61b0bc9930797c7b2de333b693024ff9ef9a4bcd90f64077b2a0d04b3d8c1b3d724ae9bd029f0df253c3781cac9f3a1f6a6266f5efc45d0fdce9542cf6a9379f68a5d8366f739eecc39b1a7b59e330b3e28246a64cd5d3ff24cbd4336d6f1e7f896b65f069bdfa17a68013d8de80c923d4c669d31f8864b6faeea4b72ced50add14cee7b9)))
(pk 9 30 0xac76950fc7f098ed496927c42e912b9e7415e93b1feb4f7a124dc91ead4cbccf6179161bead74a41a9a7d8f1be9eceda188f4a80a563db6cbe6a4a96798cad743dd626f8a0bba8eda77a4933c8f22f3eb5dd5327b24bdf9c05a169522ed72524a6111eba3f07e9285d213926049d12898267f21835f61df5926e404eea6ed3253d26c9a9279eb709a164f884d826254dc2eb5d6e214e8acdea6b799c15c91d92f2695cd932e6adda166f74925ce5712698287be8deada161253362582b4699f6ecaf40a1729a85064934ed7d5b8bcb37b22cd2479353db1d8fe36250b5bbbab9cd9509f766ce2edbd16864ed299347f9cbeadcf6829e09b7892a6691750785e5737837c40d15dae0949cce33a79370bca9bcadf61ca696dce7b4a487a2d667b5d03986aec36393ed2a0d3360439333ed68723259f751b695692ddb94c14a0efb0fd5a3fa0433e0f666f36cf71e1b59937c44a95a1615b3a525d94ddd5e33a02acc93b34d95baf89a1239eb1f694bad02532fdae0224bba80a754276adccd78a2c9f2985d266ae763d3)))))
(br 123
(br 121
(pk 8 26 0xb322cd6966aef068cfbbda5acd1b7a96b88d80f0dd9827879df05610f7aa8e91a57a93799d7585a46dbd8b2b3ad16cb8970259a04ab0025d9eca6e6cb7621359bc271aeb0b7b66a50bb0090848d99f06b4ccbac2dda045e778dd38eb509a9db3af1617b4bccbb3aecd616f46c06ef1ae5d40b4edc7b6f4d692ef6983a5d069a969d687adcbaff0defb59935246bd22504f4e8b3bd5c4ed3bd917d600c08b652c725e8ded3357bd5c68fe83a1d83896b32bae86f3fd3b1cdebbde65d5858e4a049dc090f528db3304e57eb3acfb2b9a8cd2f5fe4bd509fe55825711b696eb2b8bc7fbac046b49da652884025715ecedcf341354d336939b6217d25f783a17804b3b733459f7e39e7611f74e8b1339)
(br 109
(pk 8 30 0x3fb5492fb0fb6b2e97af7112aba4a555e38cf65600e399f15f5a984cb856674b2bd1a33f1e12de8d7056ad01509ed8e6e2c36de842d6063795b1652adc24cbb1c752346dbd4795c273ee9c37c5917bd25c53b4497dbfcd5694dd1496691bb7a65c6da7de8111a358ac46c51b8d182916bac731db23edb0e02d5697a990ddde7fe5d0fb7fa8427779ed4ade0ab52e98961a1b6ff330ebfeded37db2bfeaf3658e87bbdab0accc7f2122ded5c7fb7a57125098e0d36ef69db9c85636033ae379c8d74e22caded24ce258283fbecbaff1feb08919f3d83466379cc0b1c5bc5ab8deed1ad4e4b2362b486f213dd78037db4d14cf91a1257a3b2babdb329)
(br 100
(pk 9 22 0x3c4a15c8438ff4ef6ef19df6668d86d42ef2bacd4e8b33d8495254b95d45b54979ab61161d52149a100ab478908497413c169a49fcb97b20d38d3a6215c8f611b58b130a534e00b4669b38b081d983f6ca517761145e73f374969585db3c516a1af9d1e22f53804468b3da487fd5579b08406635c55cce4fa4add14b763939a6058aeb76aeecd50534643de5de224ef3588733a4d98d52f53942120136fb6f04e5d80572a734df6234e86cf741eef3352c32e82de5d8d8fe1184ca47646bc412d62bd3bcc97d612df6dd9326c23b0a1eb9abc2712da6568491a9e2c4501b31248c9f39a2ea2f4c4aef53ca8bab33b172f31b8b34c72fb19255760081d2379b48baeba2a1eb0a0ab4bb10ea7778ec073a34cf63ecd8f73a25fda5e95aba468f60a099ba4e37c5176bd43e24a9b6af4177a9c7678de3d7bd)
(pk 8 27 0xb312016f29fc4069ba83c2f2cce5248d33ef349c8b3d9358a1168225ecb339490191a530bd61453ec42d2af1735ffb340926769957815a5426ab89f69201378f6b08dac1e6f352bd7f63ed429935498b124580e295a2f04b66c683a4686e52a482f8a721cd078218b2702fe28b58542497d8d9a85eaf49c72cfef4539c8722733802069fbc5a67b59a588b6f10a4cfb539d7584cfa4bcceca6eaf6933ae24b22e2b5924d467d5fbdef1e2deb75384a811ae25423b49cd5ed2406b0b4abcfb549db2985e8a57a2e4b0dc8d77b460ad66f884e6b296cdde572591aeb5079a85ebb))))
(br 119
(br 109
(br 171
(pk 8 22 0xaf9d694ae795ab27f93a566792b0f5f1ececfb13e5850f6ee5ed084b6b19b6c221cedc5f67e38d80bc35bcd70903763a087fa55ecf33e35cd1a9c4238cfbf305e679bec25857d42366da167d8d7d30d8d7926785f330087342d2ad51af1d24cbb764b509fe4424bbab0ba662ebfcdb2c22704e5643d2cd335c4ba90cc5e296dc1bacc816a84d4eb9224b57b3cffc0e591af8e356ba9d37d6f75)
(pk 9 29 0x94876d582a91477276cb08189651d08de92be509fe12b0905bd27762a69d668bfec39f8b4bc8b851bd8e5925805dd5e63af4f5e6ab64268692f41474ed9d75984ae31c65192c7637ac226dc7a4dd80fa7492b4665fc71bb5d64e6852fc58de9d10e63d784a9c6cafa2c4f3cfb34ccfad1aea12eb7934fb3ae57c91be9cf61a2e21a5f05234b3f31d72ce9daa072f9f692558cc01999259f5a0736c0aa74091a68c558bc0d59b3c5602cd19ba853bfd756e75c27678cc56070cc5fbb04434a1331d7f33ed2f12aff0169936c271d81d9e4bcd91985f290333df98fe0667abeb42b7ba81b3e0dee34a405a4b778e2bf1d2ceeab0b1d29f462f8fb69948158e9224d30e39212193b62110780b1db3d5e4b25f1615a52a33605cc703f546675c75f56d28531d539e016b56e332f89354a9cffecd2711b2cdb263a8c8b2bf7))
(pk 9 30 0x254226f1353e7974cfdd9aa464e84b516427dcb3a1578a66c2745e65d8e5d80bcff15c9272099eb07b580b364d522f3c417ced48b56d987f3ec0c0bf3f4c49e6a308068d348ffbb04a2c767d9db7399f06c22dc4d392a1986b896bef13f3c63b24e675da4063354b4d04a3175861609365bcc8975e05e3256a4f3aebd5b911ac5d35cf1fc6bac1e194611b4ca1622b357c50474203548be5d3b6ad1a9ae77481a8a02cd4fe34c1b334a1e85ef37623af33e9c23578fe22d5599ae3da232f8d6747f22daa1749c0714445d8c927f15854eb37d87f0fedb0d989579a9b6a15b9746b82f1936de05e1939c46d5a467c5dbb335ac6b8b5392d664688917270dc8b76cefeea45d78d7dc6b26e4ac0d6cf1919ae5ee9256f36ad16f14c8bcb0d980b073c55480b3c6de11cc8b5fd92cad41ef742d5ed5a601ad4ad6eb37b8bbe694a1bec257b55c9f6f7939dac7298148409364d51af16b90194692f71ba125e3b3affd926a49dcf4122da94e0978dcac2b7a0f0d716bcd4612346faf0d72267a5959273765668c96ef3c448cd6e35c9d8bad40856b097c73c5bbd0529775789e35079a35b8032b5ca86cc3f26b781574b3529dac77b))
(br 159
(br 95
(br 121
(pk 7 16 0xddad275439eb114a9cea735e99ded91df27eea0e61ea52874905a4e7d336775829a75cfb6aa74f6518492c2f6100324b0fdde9041b809ae0d79201098dadd0f8a0fb2b0044b59ecebb7a15bae9c6cd98b)
(pk 9 37 0x3be0960f11826078f1c9f69d22d35ce35d0f0cc72cd4bc025d9fe5f01edccf73c090652699fa48b916bdb1f3fa62349530d71fbb14644099345c4bfffd3f54529236225ed97eb45184c4667a997c4a36fff6c8cf3646d4e51ae63da31378fef146ae24118ba6f8e11a3c6e2c1e825f539b2ad69bbc49e69db0dc8d1b2b9594a09c524e12490fed55cc79374d39cd743d8e61c49122cac1d95a2c9a45c78e4d5173c73ec228cb09da34f11da841469bbcec9aa6479bb4d3c546ef4dc4aad0c80a02cf84200e98e4be9b888ede282d2e712bbdf63baa85a4eda4d24ac0a7da2865decf269da5368f7a2e2ae7b49ccfc7456f4d235bd9deeebbd37b1643f4c51e795a6b9133dde7cf90795c433715a51927bd3733e44e7df6c420733d4ef66f65e8d726e71bcd1345cc777a5eb46355aceb91a22cf49d7160b0dc17deff6699b1344d0e6d52ff7a528b539559aa3733f1d422abd25092b9fbd08542ad28ceda9c7f61c373dc117c8273685d734cd705df6093bd2a4bda5a67b1b9bb0fd))
(br 120
(pk 0 0 0x0)
(br 125
(pk 2 1 0x6f77aa3)
(br 91
(br 140
(pk 8 28 0x4ea049f10ed5245dde389cf8fda1462e1dc133ec38fda4b9bb9c35cf73937d58e8d6163505276e332733554b1ca52b8dd9de1c468ea6ed635d31aa5f1745a55a635baee7364974235b3c5a52b1c96d34945119b275dce7fc6edada6fb3ac025da68d81d8bd713d94fce35c7f2b491d4b78105fa685ad73aeef1b364aeaf454b59fe1d9f74e365ba5e6c96ea334d2d17e86b8519d895d7695ce9215bec6c9a76c294c146d47635abdb8e45628e14bb3e9563545cdc9d7d337391)
(pk 9 25 0xde85d3a3b20b351aba577cf5225d50e81cbe1991ab5145c177b539d7779aa2369a9ceb8feef4f9ab1d161a94568c5b34828255c5cbd5a91fdab59528267c46ef65c6f542af7762d9b31c565d0fc461597cbb9d3b51e5326e7be8271ac6cebb76a6ca4dce7b354271d85d7eadc9ddd8c7b7eb0ab3fc762b2ed1e7f1769b9e6ecfb256c133ec5bb79f93f7dde8b6351d95dadf466de8d7b92227dde75dbd294d56a0acd46b5b367547f10e8569a9ddede9fdfda919f2d94f052675d9a0b93fd5375146359105e1446a7c70ebb544b051e3feac051d8acbe22de96d0ad30cfec91ab6efa2b2f93f13cf24a1649170cc9f491fd4eef3aed5b5a14ffda67dcf57a36cb9330097d6e5beb2dda642b5367209df6c566ad6deb3cb76e11c72997c559971b16d4a4ec9ced05e0a1c6925d3b53f7594a536384cbe8b5a37a669617ede9c2b3ecd4a51b11b1d9e721aad76e3a888d9972b48d273b54f1e1d6b66a21e184cb88894d9699daad3edade3caf40a36cf63c296b96c6bb9c9d7da3c9d85538db3c04396394e02d332e009acaf59e7dab57c26a12584628dfd8b))
(pk 8 25 0x9d00475dde4d07678372203af99ed91b0d7affa0562e7d89ca7bd0e53ad445be8ab6ecbe0eb62db7a7d39b90aca6667d1902c80c58d75ae0bfacebef3ae6c9dfbd4d1c9461b875fed0916fb15894bad8e3915a74d197693e78d64dd4c5657bdeda16af583da9f6f9c5745b4976b67d376e638afbd2ae74e9cf9108d38840ae9c5e6cc5826235a7d8c23fe11b5c22a314e2e09a8c565568eb9cfb77a34128b8e30ca308bf376a3ace3491ca98fb28c536b2911a0be85a4be1c89a54fad244f64d182f5095ab4fb6bbac212ab549a3508e5d6b94d350cc8cfa6aa36b42c6a57a2b1cab89aef40976a13502f2b0aedc73e0287a05f5ac4a2ba8c257dadd9b2b62d9bd5)))))
(br 185
(pk 0 0 0x0)
(br 163
(br 95
(br 136
(pk 8 20 0x1db3b4082ea12c93654562c2ad33e25090baeb54af450eedcf1da45d622531ccfd4212490bc36ecde255db1b942cff8c829a58505f18496cde86a1269eb99faa7f104edab9843f93f92228aeb1992a3b78cbb6ed5a2bc39d64d0d935985f1a0b4b54fe866f19b0e220226a4addd6863b2c256a19d26d6a9c2b92261222e8d7fcff1e4156aec559272edc42adff9067e26a753e13675432f44c29f88827a1d533cd59dd2137ad13e1c0bb563c67020915bfc24e7f8f4945ebf10f7aa6f1d72b12a7526d2ef1127dce78a68660221b9)
(br 121
(pk 7 28 0xed26074b7c6d337848d77cfa750f0bafa7e7fbacbb5b84e8f12619bd3f12d439591f164e8e42ad036ec3ae4f3234e23c1cf5c070ed9cadd7d4a4794ebf144585c6c6b8ede60e5288bc60ade74e3345a48769635fe8448667e3d3a33451dd48af9dd74a5d846dc371601959dd4fa668b2ed1e2b3b01)
(br 112
(pk 8 25 0x5854e1ee194e2e391e38b3ec678bf99d8eda9486669e302a58cf3fa84faf1a2cfb73b5489a74c469bb530cc570c256e0500c89bc7af2a0073749bb6d53ecde678b9199e95ef05c1778e49048b0ee9de3b93ac4b923ad673cfed74eb1210e40beca500ddb15c307603cf3f8fb2cdc814de634d716478fac667db7f09c25a514892f7e8092f54250f5ab4ba679fcb0818fb35d72391920b596732ab1c5274dd1d498079e10e20b75ca549ac2ed94f2a3ae6b9bc75c07723aecf8b6933e4822b0814f667ddb69d30cd1705dd779a0a4da7e32195a59e0f1db1ae4ab900ae23fa68eb9bda613a2c9a926c1df5b4c0625383d746bae232a1376fbf1)
(br 109
(pk 8 22 0x4b0137545a9c19397cd43c4b333641be7833bb8613971f9f039a5437abe6cf033aab9ae44166c0440d698f4fdd4036f06eb6493b1656a58f74201bec8853bdbbac367a84fb09c96b07b46798de3dc3ad2b484134ecf09ffb15a97ac76ab228d088fe1ed361e7da84969d346cfd3208dd918638bfb4963be367f788a3708709c57044b8b35c4d126b5bb0ece26c9361a1e138d75092cfb6991a1bae38b88271868d3421e54f3d53cdd74e8dc0e6ff3afbb7f606473cf174a51589a7ae3ff396ee18023fcebeecddc31e3391ff4e909bb17274cc9576905bceea39a12749f50c581cc05f761)
(br 87
(pk 6 20 0x1e8c2f8ce0450f5a8b4a8ae1857270ac8cd18d9594e6d584eb94dcff2ed5a03c465ed8383752b67c955317c468101015e30d71945)
(br 97
(pk 9 26 0x1d9e2a75a230ea0256c580e56497d85594cad333bd4a8b22c9acfa72ab0cce3014ed12867c6eb4ba0219bd9f62eee246802ffc67f0595e94a0d23143804ec23dd811b34f6cf95f9700c55af887bac035a5d866ed096ed72052954e442ebb40a228b77515834656e00ced53410ece33ad4a4d07bf1ad221988af8ea5d92719066dccfef24ed3244611a75e28b6abcc6b8ee5402c9a100cadd73b4be7b9510ae5dd4de3f8dbc401221901edd71129defb458029a2f8bb6e49bb4ef26ce99fa70ab08d3bae11334ed3317c2206d2adcbb26ae60146e9d24f34d1ae5f011fb57a26c585d033b516a74099ef635cde4df10ede2269125171938cd68cf2c217379ecab9535ff475d635d422de862c4d50f75097cc6c01bb6e27d918bb005f611aebc54eeeab72b21c5f00e9c6c322308dfb1ff998471692eea2b39)
(pk 7 20 0x12f7489cbede324692fb19b1d376ba6ed7624c0e5148fb68c03b73488ddb376937c6195bb4cd9613b0dd71a06e1afbb30f3fb0895ce3ae12de37c92c3175a5ccde3796446060a585abde49255fd91af5cbb5b9a305c16841385c0a00c5eb4bec69058ff99a8d13e6ec0e378ba4c0a6ef4f8b542ed84dadc72788de272fb34fef3c9d6ac5d3849036f508dc5)))))))
(pk 9 23 0xb6e450a5ab447165f3b62e3f50d4276c24d440a5bea0a9c5d161194772b7391f4e4cf92d34479c95b16b728d4e952ff5800f552da504de2377bec56c5ae886d31e6cb7f815b97c2315ce9165f3ed34878278b4cadddb09a76e1f58fb119ae023b645ea9244e1cc57a4bfa01ce98ea92947283721186a18488ddbe7c4daf0654cbe42c75c82e34e646c30dd3721d0837f467d84449bb6f346af4a524c561969a7f1254464c94abb62d29987393ce9c5f6d83336e48e7309f4735e57ac818ea2f89672138c80e6138ac8e1c0ecc267dbb49866b438fac27c654e68c256b9035be20c8cfe33ec585f030cbe34aab6dc1219232dd466c51952af403d6b87ffeb768f499117cea478c8ba560094fed82e4239747b5478819fcbe23390cfac5d80cbec7b71abd64d2e9da00e908cfe5f7d3627485aa4fb569532d051d499db0cbed95e9daa78bcf))
(pk 8 20 0xdf6b9373daaa31cbc44451b3e4a6199e3ee5267cf1a4bc4440c1cdb8a35d8b4ac3b4479e519f7f187a394a2d9e5fb7008917c4696678ed5b8ac7f1af0ab896eed97c26b45333ce37c6933ed0b638aeccb334a040cfb75a52b603f6fb728c8b5ba70590386099c6852be09d67221ccf75cce7d82f6f4588c6415b499ced2f9d727d4ed5ca40d923934bb6d53cc67bc379c89ad92b73cd36601a58849967d39a400b49b20672cf49821c98ea9cf671a4e439135cd2a76a8cd22bdcf2b19c9a138850b4cbd19d749418503982a9033656609a3703f32599df62a5bc724baf3cc38e0f79de7989946a7695b0997df993e4d3aecf33b4a54033af5f2919e71c5fd)))))))),
(br 123
(br 121
(pk 9 29 0x361672a37de49d67aab8e8815ba6ab588ad63716515bab9440c35c7f98f447c925e993ff3549c5a3336ccd58a1e6b2b81406b7d30056e1d1a74561169bdba1a32d1492eb4c7687bbd4276ca27f9b374af1e1b555858ff4f31b6fbbda67b2dd83a577d5b9b645b4c05184cd6943d4edd5852c8b779753f06be9fe246b3bd6524b7128d6ac372dd2c7fa99e63f69779b429a67dc129d0f57355349f9ae51adc9f56ede79b4bbc1b812b8f60b2b14ae4dee5c364b5d24f8e5380cba92054289594deb926cbd37c6c4e1ba225ac3621a60754d52eb4b29f633589b01f1c9ab91adbd444fdb86af9ac4df02efb095ecc6b8b10213d986c1de63bdab666f69a3d32f336dad166683afb4272147bc27b301a3cffc0a66866b38a00b5b748aae3d34d2cef0e90224b10d5bac2bb)
(br 112
(pk 9 27 0x39162d5ac5a62dd9bb9571369eccb89512b94c8b656ee28b08969b56f32522cd6d3661b8e3166ce375b4e42f6ed9545d67aaf1e3a66ceb1b587bc76996dfdab1fd37699cb87e76515529335a55873ed6179b4d39d63912a84d64d12a8d354dd8d2ccd8964966feccd4cbed82f2125e36469aa4e5981d4e244d35885ba815c4f6720ef89e2393c534d57201255f68af644d49ef08567aa3bd9b6e78d84a72e3a653bd8da84e5e2dbc8a364b22c04cbb1494c8b4099839b6a5e97481c160c5f6aa22edd5cef0e6e5c5722d75b6005b67d893b47f0dbbdab03a5ea04d90dcf63698b3ff435addd6953b59d4238c4a3d779a74e6f349b22cc4ef668fe4587fd353bbc7dc53db561fadc3fe9a21cb4ae43a7b2268da7d976de1ec94992c6fc4921cc8b67d427b3b52f47f2e9b66f77fddf)
(br 116
(pk 0 0 0x0)
(br 109
(pk 9 32 0x376e8c64b25e57aa90163d99d155e5d10ea36e0de482eed155ba329ddb6913e6e2ca24a33a8cdc3b6a72c544b202931638ca24a36a1df2546c0c3ee2c718dd9ee2d2ad6675380d0f5846dbede6c82edb9ad713ff8b0052c9d070cc494c6f571fd42b086dda33b74ffc0aa706a8b4a49bd4276ef8f66f510dc612ea54d6b13b5b4b13d9b5e6b0b3e87e998eaa0d8fe8785dbb01379acf642c42388876ecf72a67c37a57f90b075abde1fe6f2801b161c669949c7350a6466b76395dab651b925b6df0db4d2c03671ff0f31c7e6c85cd600c6df76112806de0dfbcb0b28ce6f48f37dd386dec5db92c29a0dba642b386c8d0f7dac4f640e76a65ab1aee5870fd615785d427b24b78871ad344b1bd22592a9e2c8b2f5d2d6e76837510953bd1b49bd5391b2588cdaa0367294d5012c7562b8ddbb19d3e3b19e54156c27f88d2afb2c7961c4e4ed2eb561be53574e08ec342927b1a54e8100a4e4b108374cda8a38c4ad50de2c33ece9b9ecb49b514aa393fd876edab1c67d8ecd943c06a135b2dc85752835184bdb7db6a86e67cf6ddaa4aa93918562026d452ddb2031c8ecd6ca879ff446da1fde0ab032aa847f588a69902919b19c018b51df31)
(pk 9 37 0x69897b569d72d66995b8e5d67a1eea99a92636ed0439ca7b19d613ed6eb9414900a2da62d3d85a6b3da0a2f55fdbad9c48cf8d3d96ec39ca584da8805dd2329944a6c66511c56a451ed5240e998ccd411221298a66cd91ad8423a2ddc9c39204d51b50accf4468a24d36c9171a4d0db1a894a66b762f1c618e8826c24aaf07ff880f7b2599a85a54018b549f6b7585a569a719d6175f78f17b4dc7f42a0a55a6317648b318dc3d9230c6b717c53d97403dda31c09aabb7db334dddd84617b689ad5120288dacd33632c6b7d935aa7f6bbb3254d4269fded32008bc7ba71f7046c7bb96949c53e9a1e3375ae49a21294f64ba8b59b394f612cccda235ea9278be26ab750a1ba09accfb4cf66d59927333906c8ccafb50b766b6a8462f12a6e6a237be4b794478b79ecceef4937662da29f760249050f427dd3c54eef8122ca69651631762945e23d289347f27c2ed2d34fdcb258c59c71a846c4a531369c45a2365bc1ef127c40ade63178924d3693e45bd98a5319b7f3922cde1b923b0f5a92dba9d1a702ce53bd9a4c5de1b29e04ff199c89df)))))
(br 135
(br 136
(br 109
(pk 9 33 0x73f0b72e195a3e65987a74aceb059be7510e39354e59445cf695867fb7d6485c5243e5e92ba600b6ca3ab218fdcb0fa558739f32c719a46e02c1f17108ecf656d3b2947570dbed3679aadb76876c30f928ad9d36d3e6f90c5d2ad392166297c54ea9ec347b6aa5729947c2fc3f1493b2f4d227cc0dc7cf69579a14d6ca67d9e92d54d03ed267867f9ad9e927f21b4b622c5a50b673db2bbdab2753ec523f9fe97adf698730fb91dac3996076ade676c2e6b2e72a65bed31d8847f2a9ec963b7551e4fac52a934243c4b0b8ed3b4dc450fd5f730ed2671987b86ed0dc99d513e24b229e7b560f93e3900966c43fa2af88186d5ae29ba894c5f67493294c6ecff3779b04f9b1ec35b257a38c7b1bb5627de74e993b6338cdabd303484d5b119f3a76c6fdc126c8cf4ed634e7b56d34bcd5b76cf4d19c9f34e78b87c4f9abee9dcb61)
(br 119
(pk 6 24 0x1a4b13377504d9d512c147602c370fcff69176ac4e9124f544292e71d8b5e6662c4db3b4bae736a1f9ed5a656a98cd233d99e6c23de1ae942b558711b4d9fbb3774e3fbdda209b9)
(pk 9 29 0x5d0cdaaef21526747fe23860fd990e2bb45db940902d56787ed5bcced86e92227b0fbdcd5a1f13743f409db4293ee704dc8edef59886462e6779f58ed655ca05fe218cddabe5d8250cf676c37452cc890f2b569265cf77c791eb9494eb297c3eef3b74cd558503bb2ce9cad3569c6beeb94540a743f6e5c89d76add6617d507f9d0da66719fc6c44cb51e3a5261594ed599b1da23e04f1eb799eda55897d3a0deabb5decb0c866647db8179cab92769b96ec6cd999775a744a2cfdf2546b0d0f6ec768fdab27de64321db944ccbac52695d905db9d1bbb797a434d2750ec26a9b0ed867f1cb89ca31e0b8bcfbb50f6ab28187f073a32ec97a64da42db93ae5c86b33b7610fe76a744ad59964fa4ae9bb1387f8f1f20f38439d1f59bbdf1b0ea34e4a9e35a4eeeceda16296084eb0a3c6cb09fdcea77641a8d9da5d9febb0d641f59e987f2693ed373a758a4eda10d4439db63bbc6cce2ad0b739fe9942b4d2b46c4a71f0dd740e551c97676a3d0a02dcb0193be29217339e2d466b14a84ecf73b2a847fdf2c421d8a7444aa7f81daf793ba417e5bc4b1a1219993e6ad16294bd7384ed3b953)))
(br 109
(br 171
(pk 8 24 0x2566e54c2d949a7b1093e67cfd933dd199ed7aa330db1b9d927d59dd77da66ecda7465f1eb81c66010935adccf952a50bced491f0d95335b76ba4dcdb8f0446e298f90add9b61e6ed757296348fa9d9c42c0cbe768876730f9423f33ac5ab34ca8ec427b4913e19108ef54d89bd13554d0a4ae942c6953a9eac6c885241d6538c9521c6553b9275729510b2d081374d08dd2477e8c85bd9376d29d42519502c0768a7c8169360baadd629f26a750b7cd368871da55f629a559c9512c774201568cb8bc3ee872849b4a17b216ce27c0b67ef81f8cd185f345e661009a55e8daeeb42a61daa75a29ae26d9f64248502cf6a925a48fc3)
(br 179
(pk 8 26 0x3cb83e4ad859f60b11589e70f4786e4280ce5152c1db21f4c2e287556390f86e6dc9df63ecaadcb79a85d18d67642c3218fc5852d9ceeb9e1c6b4f6924ea547139750a4e556d58870fc7f26fb86b170f99caad275c6cf39a6c879f6eea9ab6ab3ce7c661b9edbb7cf93e6da64a569a54d74452b565c67187cd802cf1ffa545c8c37127cf466da67b34de62ab171ff4a8fbb10fd3a57ad5b3ccf611f617f71bb7db594a3d85f546b8a461aa46d30dbe4f94ad3b9)
(br 99
(pk 8 23 0xf8c4267175ca9cd65280c4bc7c1710fb8436657a9ed99e1f22c1f8fa73490e36c8d6b29e18ce71429984e32140ea45d018e32b4cf1686ddc3d9e38c5d375387e3f82e4205112b4a70c43cf0319e64cf6b5c9f63b7eeaac6736a6e78c25bb2bd859534253b54879eb35097c4687b772a0f99cd7be02fcf67a72f8e222f320b5cc0af4612935285a64fb0fd420fa5e38cd867275da21d38f8955eae40a4d10b3c67818daa5f6c670f80b534e53bc6f344d0f86c0357ace254c90e2e66c0a210db6c8c6700e9c44a6255cb7deea23fa169d26a1a0b095aa2e1b38c57a3638de621953550f6b1752702af8468742d9)
(pk 9 24 0xfe03cf02a161d971e7ea99f2a43df7b9730fef6214fa843b3d9283721c2138cb0bec7b995c8f62e5874cd34ea8a67499ef74d1f66fe9516b33c67c5d680ca2427ba5e992c4a035cc0a214c87f611c443a3250b265ed42019b34dc9246df601a7c01a543cfae3fec079ec6f545915c813fc306f9ccad769877d97d2a9d07e2179b399ff9752a4f8d8e31645ef86f5667a6b4c6ae7e9a71ab0f5849296d7521a7f66980b76df002398cecf93c58ab27c557249d254aa84ad49f5449f54d9f7275b634d3ad536e2cecc3b7c0c3fb75fd8949f50a5497bdc8cd569b91a48e19733b444e7c0a3b087ad36a2d24a554ae30fa6e6c6988d9daadd847ee6d436f8dbec22f4c72076ab3a19a6d59ad985bb1dbcdec05966d333e3e02987b8cf63f9da52b30a2cd8d7ee3590ee28bcf1fd8f937cfdf1b2b99dab77cfa2ca56fbc667b6d38db2a8556a57bb7d527265ca9862959f11a589))))
(br 112
(pk 9 26 0xb787de05129acf656b56c2e775a499e6ed37ddba2cd3914a7d57b8c9aaca36d242f783fbb539adf63b2128fc586daa256799f4e1c717e66945954cb9f60fdb8925e8fb1f66efe6c36936c6d16d4ec8f6629371fc33b7cf3777f0b0b5dda2ab467e626bcd610755a1f9d958a84fb1fd4eba651aeed4e3f85c979b3a66efbc6d8d55ac3c5bdccfa55dea71b00e661ce147f431251452182bb48c1cceb1267496510bdf0c0e5d335163674dba8b66df3bc37794d30aebef29514ce3e0bc9552a2e78fe3ec8c8611e7b3edfca128f587425f3288db3c1d137ac2738c7788f3de611cddce253ed744d4aa1a888d5b8f92aec9f66eecd370659e38c6ec38169c568fe92ef3ede65872a883f4e8b11eef4cef6681dd63ef7f54a14cfb563e1735459dfce596789acea245ac748594d32cfb5d07372c4b5a0f976489a658fc454d3bd42d2ec87453b35ee4ae999c8bd67fdf5319c7a931c699d207177592c725336926d522498e3867b05e48d43e2238c376ed617d90a33acf4b554a45bb6568c9a77ccff70f65e63975b4cdad6887aa2b33ecd859ef82618f8d8899daaf8caad870673c93b7cf6d951a7f1)
(br 116
(pk 0 0 0x0)
(br 97
(br 113
(pk 9 25 0xe33ab4b5794f33665b70bc3cda81b38d5f1b566c955a4e9db8c21c6e2c9381dca363567cb8c5e4bcd963aa5ab4449a24a1fca2ed459270149927b10fe96ca332b575d6367a32e919e623bcf843895167515c6ea231fc3b9e5bb1c9d0e86b45ecbad42b8c6d97bc5d2e31feb36ed5b309dac3d38ad07417975da3fac5d6230873a8a21def2492e79162caf4cafb3ce9d42ec875974aacb8c5ea105ff6fbc9ed91846efa2d514ef4b19d9f63821c5f2995d9b932d9834a2f34b5ba44ab8c9fcf0fdf3417c905fe64d33e2ccf1c69642ee4fb759469ca7355c934ce1d1f79542039659e4eb505e06923b6149f1753417f5ff01d85d680ec2c049bf592d6202d2a0bd0a9d4abec3ba3dfbe6982a91d566392e86ed57975c66cb3e9cdffed947d93e034e8d655245deea65d53643f3cba7552a7d3de65b08951f643d39a5f350a4b3d612bd2516f3a0393759276f8cca7b78b2dd4ece696541548b918516eea071fdd655851da8532819b1f)
(pk 9 32 0x1f66a3340a84f64d3ecf636cf0e8cc25714bd12ac56657231adc9aada693ed66b94b205aa7d8180559d899650ec680c1d334aa071b4dfba84681657f976339a45f5a05ce41c67345bb095f33c2ed1758bc501d3919a147cb38b02bdcb53959f780fe9ca778e32ca6e1217acdf6b9129133f7ca21f397568fe9d45a72cc2052f42f74c2a49fe5d24bec0c2e073d9523d25f44a2172747dd67b27545aa4c6f549b8f62e1a6a80fbc7b3949211288b9f6054a82ecea10fb29e85f14510bbaf3ca3270fc0a0e81d6733c875c5660d3d93792b084944dbbd955582f69df0d347c5240eb08d9f6caef38c3673d0ae5a0a852a85b567b39f1c526b084bbc3e4a78c5845be5928e7a281c1a36ef0488eabe30fda69c5db9274fb5380cca33beda54ef642f05d0b1ecceca2ffa165d7b20b8be88d7bc6a8d86eb7533a17466e5cb2dc492cb665cbbdaacf1246ed07a570da8b3e14033ec8d87499457c4fe505f66451f70a444a72df097e222d2055987c37a745a755be630597caea0f05d74e54e084e73d6665d8e49c8a758d0f81d8125b7c0e8aadb7))
(br 151
(pk 7 26 0x3ed976f3f7d8fae7bd87339da67cd33fab4d3e712f3c87a57481fcf33ace2dbbef43d24cd0295dce676556acd274dccffcd014cf9daada2a63e68bd95335225bc4e4678fb1f3bd3e3fa98142e5bb3b4a2c53a2779c99f3da671c1a6b6e99e24cf0ff7545)
(pk 9 28 0x34c21cd56a467fb2bba8cd026d00a2adc964c92df6934ef3b1cadd504ff63b68d2a46ed6eafb82f72357b9180ae69ec4bb09aaaac43b18c6440d9f7d51201755ce3eeb7752b8fbd3499a59c44373db29e83d6a7d9611e955b2e9dd9e23ec7cda3523655bbed92dac951db9d490072a9821c49b1fdb1b5688e30d5f7ddb493afb40a4ef8d72a23fe9b9acce7695ddd447de459da29b2c4483bb14cba96e9f493a31987bf55026aa5445616999f45a1e5f3fc2564f60f754b201f13bdb41091ab503dd41ee93614e74fe69e5053fedde362f1e8a7a6eea11cdc7fcce68e89ee6ec69139d6d54c425db733e1266bc534769bb23dd4506ba674d285335ce2edfcba1209d33dd4cd5230488b1d3f775b08edeecd332c7f21c718a6122988ccccfb1cf1b4a0438e28adb7259113f172c975a623693dee89a43c587ba0ce99a04d1b763fe3bef08cd86bba53a2c79e02e25abe2cab91135a2acc8a46094b39)))))))
(br 119
(br 136
(pk 9 33 0x63a999e3dd89f563a550b9c93d6bed98ffd96cde923ce775487a5924b4886ffa6c37911ad8e1c92b11997deefad29bf7c6f08a9aec199106cf61f93446ceb4b387bcd030a24974d919b63fd259a7db5cb334a9d0384b541a1bdf57e79b40a0fc755d3345a6dbb41ff8eb12287b4c24de9902abd4e11f3119b666ad76f9aa997399a6d9754eaf10b4dbeeddd1aa9dcf6945738836276b343f029fdef88de65b7d3eb3e2d37a84d9171aa2259c9b133c8da4b6dd2cc14db43c6616c087eb5de73f5c9bbcfd5414dc46af4c8142e4f89d93b5775f6ced87e6ae94531dab4c5356c3cc75d99a79937939da1fef9ced5859bc4eafad885b111b6c35b12d2c4b1535d1adc8b193ab50a0ea1e6d36da52ecba5f00bccf6b9b5cb35ae76ac4dd115b3a0cf54f63dbb6937b99ea79d0ff0a3df3d64d567c094e0a67b7746c49d1fbcc7f887b908d793a5bd21bc4a2dae6d2752c6f362ed634207f1)
(br 121
(pk 8 25 0x3ce4afad70f9abea14884e6d7238dbe25589abde0d378848222d8bef780b72c67f54414f9b006e7128846603e613e6edca72dfbc88ba3fb5274d43a0fe5f013bd766f02b9caac438942745b5e88456b9740e125d88566b10fa9f7466a89ecadd6b84befb83673a4bbd4cbe4efd6ed15843e12178b497a65b9e81fa71d95d83ab5cf73d16774b35d2c629471cb3d30da581c27c40e9525bce8fbe92dba5b891b282d02a139a38d1467aa7d9afbb7d447df725aab10e92d26f07cdad78b)
(br 118
(pk 8 30 0x466dcf3ed68bfbaa90d82801cf82b9169bb375785d322d379baa50eadb3759fa523089275f0108ec4b168ca669ab7e9f5a6b17a309cd1ab6dcad119da535b9a37d6d34d2fa2088368fcd041dd9a33ecd4f6210b80a7e06b9169371c0c819a487638943f169f6f75c933f45e569da3a97cbab13466d8e35bc51e6063e37b9f7c247d1c75ab15c9147b7b8d8e327d61799b2dd8341572fa4600ea9baad251dafada2e6c54c2fb3f74641f7d40bcc4a2fd891064a3633f1a57db3cd949cbefa126a8d960b5f5691aa514012504d8dbb1e2c5be79ba54b7d17bb7c3e127a0901545ee7a032c5da6ec642f5cb7fc46adb8b7225f5794e89342f216b45a9f87caddf5ca284f787f3d87ed53ed6e67a98dfdead0a5dd233553572bb)
(br 109
(pk 9 28 0x12a5853572192fa74fb50b540da9f7e387e1779a4e19ed333f1cd9bc7f8161e5699d4b766d11924b73669757be89243f12289e6a1650e764b27d8cea40eb3368b101123a952be38c2ab19895886e5f3cd511c62113a5f698082fe6fb6532b6dc9650e67bdc48d3ad332b616a5be1a1911c595ab333c7fcdccb964fb3ff7a33a3639db497db0de174942dbf62bcfa5e9ff80c481cda6d8cc044651ef67cc733ed9153166aeecfd979a499f0161c62e3c776c334b1d96e398069799f49cf007ed8efd2ff656a9daaa15cb4abcb1365f42c9bab68bd19520585581a64a91f6ed67273bd25443ea10362d4e67dbcef7d9a493837cd6e67d39f6f73fbef6c91127810fead43c59e7d854432ba8b24e445dc71ff6ecfad2bd43d325942a4b54db1ee8a55bb036ccd5ef2b6dd165be93bd520542d6e815d5cd88ba0e77b6963427797402e39b20d93bed81b6e77b69b73a0abb1232bca1c1bf7ac42ef767b7687a5f751aa8b6d87e1780133f175a031761e8509199529649f1c46dfdd)
(br 151
(pk 6 18 0x3e4d638db484e3e29e79f6d2299b6e817e793e1ae7a742c7d9cf4527a628e98dc9176649d05f9ee749eea0bd47bceeade513d1bd246da59e7f965fd95bdd4eeb660551f1)
(br 91
(pk 7 22 0x6f4d3c53b9ee77c716c7ad2ca85323fc9d1cf49f61ac5ea8767bceb3e9ca77b9f62d029bcd70e34c3f666c6f2c9e8531b3ed8e1781405a5aa6603524f62e5316a1616ceb7515323d85dbcd48c50e5388e2cff199a94edb1edb8536eac2db1b56adca1d2c4591dc8a69def)
(pk 9 28 0xd569979f49e75f6c1514af4374c9764b5ca15cea0f5b9bb22b094c7c1f69cdc8b3dc7a3ef12ed6eb91c6236929ac2d3578bcd5a2274a68a7d8fb9d720ff88cd4574a2e792362997c5ff33e069186a96f1727ad3fc96c71b691ea9c8846d276a7eba118449727eea3f810e3e67c88f4bad34dc2f02198f7c44b68caf113b6593d9fe5d0cc8c81d31ea9f748222a90f574afd3a224edd6a88a1ed2fb6a78b1768b1c226c7af125c5cf103dd405f6175ea6e0be1e44d2b3e23cf206e5a666a2974d1a8f78f611ef14d4e952c29a7b02fef19f2ed35bf9ec88bb4f84a53fb87c460d699ecfe3649f53e1c45e61333bc718850675ab9e29ff69728520b2d03ea6ddb9c059ec8d1ff16c929c3eb0f88a74493c56e826b562c7f6975ee799f4e2151639edbb1682f4b58476fecd91702d994e34cad7b2d48c97baab096ff35663edaa569b820cf7403e23b6f13d127dd5c8f847de0359f77911bacc23c745743e858a2a45ced8da088b667f50b48edb5538f4d3de8504716fb037c43d7759921f722f6f)))))))
(br 143
(br 101
(pk 0 0 0x0)
(br 120
(pk 7 30 0x152853dbadbc3e0eb4df192f2941a366f03b0e57019db0fc9639f1a7355b4ce6af386f9b5b26f99e79476d954fde0f96c424bd52dff3b2c3b4dab2f86e6d5bb9de66777ce844bf243bd4e59eab292c3739e16c40e552d75f355ab394917c88dadfb83e7b2d59355257354292dee6f356743f4979976b4c712fdfa219)
(br 118
(pk 8 33 0x678bb4cd4d6673d87cde00b767dc2954b1eb00a0306b7637c5335267b3ec5c49ab5a069d78e1ba4ccf8a7b09352223a1fd542b56cf1920419438bba76c18e079fa77c693eec534231e115bb7cb21fa4dee1f73a05de3630f6e36552ed277c7aa66ad8cf11289f6675490b04d40a4517861fc7c8102ee82eb602897bf890a9aca9f1bd44f61f2e9547dbb4cee76aab5d68f28c577bdcbedd655babe5639552a38d0b4dc376e99a76cffc9a9935a4e575693ed30bb3dbe1f339ecba195145758f61ae7f3)
(br 116
(pk 6 20 0x79c5811fb4e6a3a6abb542eb2ec369b7cd5f34df0d21a2b794675ee37937673ff3fc2f3590f76d57d81f6ed8e9cd2f6ccf80b27cdedd88c3b3)
(br 125
(pk 9 35 0x2893d89bda5aa675e7c3e032690f3751b8a496a9f65d2592f67e3c3204fb639eca52d9d45186dd3edfe2073c89c99a33de6dfe8abb4c6f6d28562660e61442e97ba59f66f6a37a1526827d886def3a2f71a9b1ffa61a65c068d30c9375d3a4e5b24ec45ce47f1bdf6339ecd8b6270ccdeda2406d8b1c2e1fb30396212bb2cc458e125d85f762892427c34d49ac77d8baf37b863eec4ff2d8ae96073928e91f6bbdf06d6d15db568d20845f450a0e98ebb9e09d35086e1f87cfb549a817d991a862e33446b443171f70a6b5133444140550bac6cde7b6a9c90cde6ab58681ba20386a16a946b5266b59c500c25aa1b9ac87444a03dd6ad6fe0e975ab499eda6f750999db18e06127b10ab526d31b06a84d61f87f7c120d3b2ad19ac1ec71fb504d52f5aaa325da1f6429f76699548de1f4cef99e679333c44f7247b6d1261cfb821fc9796c0de487ecccef3364f66c676a1bc4998240e6250d326d6719e91f6ed85b37ee59a1d18f145ee6a6d33a2d89f67b3af7c01678fb7475490ea3674a140da255588d9588928c513e7137d47aca7ad4919df6dd8061946f39d)
(pk 9 33 0x1acb720f39ffa49db33ec727c9a6b06f984e3f887a7e1b834330ea3fcca32ddec87333e4fbbf28fb2dfcddec78512afb2ee7433fabee3bd7c79b24371e03c1b421fcbe4d4ebbc5fa7d5910d9f60e3eec4cd2b8246a2f80bd5cab75397485ae360f4c99abd710e0eb566a2ce38b2ed85d77c4b1159c9f3361f0dfb895626aa69ee1a53f7a14a16b15cd58e49041fe679c9e5429b6983447e55ba64cd2b9a8360894130b209086a4dfe327c0659f3092bc3355e62e41a70267ece60d19820fca826b0cdb58f382e41ca4b3b6d34d0da150ff737fbc25e3b55adf6077950526c383adff30b87d320d7bbbc9a139e76e853595cff1f9c8437d88c90dc7b55bc5f63849a6ca65073f8ffb33e6538c1ce65be76c9a651f1439471a64dd437bf8fb850fce76aadcef6a4d0fb74db823cf2b34e4850fb590d5c7101e49d0c96125d1fc7101eff3558e4d199ac0aa161cde67f766ace83673626aaec134e7ccd66dc7e9))))))
(br 183
(pk 8 31 0x37c319f66d935a8a4b9cb937a2d9f7cb9ef3eb694e4e84e7b4cdeddb54ce7798ed38b9942cd6d30bd3abc12de45b9744868bdd8cfdd45976cefa1585abf4bb04a8b56d70c835558a77d73bdd7269c59b2a3bed5799db8f2cd72dd80b1fd32176999e6b4ebddde25255e59d133b5409df4bcecdf2d2193e4d4e83e9d698343f799be9d6b9bf4432af6a99e0a4e096a09aad79d9c31d99d8e6ffbe518e653bfa5db745a6a4410c4b1e9cd7be92221f99d725f508a3d56577b9d5e9665233e9b)
(br 151
(br 125
(pk 9 33 0x68581bcd2a55429460127c76b51292354b75c36994f5a3ed34bb33c6b3a8b5087eb9493edbf80f1f6769b4c90e8bac27249fdc35d7ba99374ca16170195cbb1fd2af74eb49343451b79d60fbb4a272b97b9bccc12d6219cab7743aeec03bb483449f269bcb2b8dfd9b427068b4966bb30d98f256c032b575bb50a04270fbac678e60d3835a6dd359bfba8de353b47689138b44cab9cb769d4309f26d39bd9ed34eab5b5fd92492a69da2249c86856e7bb4e333ca7c737f6f2747fba9246d9e56d11c7521b5ca8a8c366f2badd8837d98e52b050a65cb2d350b56ad0fc96cf2b566cf50966490471b4c42a13a34cb56951c87e4bcd8fb6a8b5c9326dd235f7518f00642a9a4edd883d4497a643f068d8e3699f7a4de8fb5c431db5128c71b4a9be6aa4536a3b6d7260fdd858a9e38e3799fee7f3cfb0299e6c76b79acb30d33ce4cf35c784fb79356db224e0d86d35c9feb5cd6393519)
(br 121
(pk 8 35 0x638071471d5ce453eebde1cf98878e07254fb28871fc4af326a75253266b4a072a8ccaeebfe1385e4b0e9dd6dc06f3c5831d2c1a764e684eda6e6ac9cd6ea26ca167fa0a5417c2b5962367f97fe8965f3ff761af3b2bbce329c6b167d9bd0544a7392bee85fa765cef5d84be735bcdf4ba827def3fc79d1366f653be497714eea3fcfed2a167da6e7b29f95c66dd917e8b50d426b0febb0ddb818b8f75d30da55171e1dd4dfd1ff45052714e284e49c73458b4c777a494f0f3784ff7d139d166ce71b137bf4ec4b140a2aec775ef02835030c77b2a98a70edcef27d24d669a59054aca77e394e8b37b9d6217a8bd92c1e1341fbc1a4b5d0ddb8baa30cc745bfbfa72458feca871f6626bbab9d96d7)
(br 109
(pk 9 30 0x5f033a34e86f3ec2fb8c929c1f12ef657be9486674bc956b33ddeb21b6d0cc1fad43cb2d3539ade6ba63a199f7ba847e0687188649ae28b8c3fafb4a6c36ff0bd1bcef451c66f867fc2c86679b109ad24de6714e2d9d1254958aed90d6219799acda697286e8aa7edab4361a54860267ccaa32c92f0bc866fef21b9f24b690e84396770ccf46cd3285aa5184d687ff63b4da495124becda64d71e638ca71c343cd68a963fdb651dd34b3ed722871868f7f6d29629656a297d0ca90d1253ac8d8ad0d58e98a72583d991eda5686d671b0fdee210bd474d2f2b46d4e4fbcc76d37b8d7719c7162173a67d15c9f6d333f49140c36d921a2c9f4a87cd95ae4b69b3886aac064b069b3bb005bc21d17bc4b12cb6e12df6253794609a72df1d72d2491f8259c518da5e3fb7dbde33b3db21b77c5162960d3891636d09646e14a72595c2f31daca528cc76db310bdea728e1915ded36ad52e59bd9ed26735d1004018b4359964a353a5ec79c9253a6b32fcd34f79df42b92747d162ea7502213587d248772f753a2d2c43d242fbc673677ca884360a1f276844b77c9277dc37162dd0fbee45ca5ab43ef34ca9d16213bcdb6e3f75)
(pk 9 29 0x117dc86f713567bcd47f34a8bc733ce33bf9ca23f6513e6cceb93ad4e4b1fd5a97a2e9779fd642c96f7b8c6c4a38da40a20a94ced238e2ec4ad12b929df61dea533a6b0e38c3f693ed5a5dae44aa31e0241032dd1e8787c271fd62052584bd91278bd31d62ec5261568cc75a2ff3bc7f3b245bbc967d8084a3e0369c900a8bb125b4d5a7fae424ed9f8b1f9aa3508979634e29d7212d2a76c5421983f79fe77c7806cf924da1e1db1d2cef0bf4ccf0da9e0a8c9228c96b125f0c3ee736add1ef769ca00cfe5d4ebdeb4f7568fc2cc953bdc9ab969339f714950da1c133e8a1da8d25ce6769d101381c3e9bee4f92c6667d6b9d9471a74da8641a26731cd8cf148772411f9ef43d6479ee67e9cb1ad1998f44719da6d4525c5d983e00a18df7962a75bb48d9df8e1b8638ced004bb1609145e478dc7da58b8fbda73ca736c58fb7b9286bdf44b958a8ce4b74599da69901a49fea10c8feeb0a53cd59a163b41338ba06a9694a349e1925f6dfe8f98b7c7589f63b7aca369dae00e496443bac718e5d3ba43e12e1c5bdc5c79e85d3b9c879403b900e844b276b4cb4aa4ae60fe9fbc77ad76febaeb7f84e3969f75))))
(br 159
(br 99
(pk 8 33 0xb31cab52a138d6ddd51996552fff016b11c68573bbd04d95106baca96aabc4145a6b563fa74ed533a335e794e24458e350b1d325335fd01aa7f6caf3714ff4d883ded4759c6a26b49ed71ba9b8b9623e0094eccd601fea58489a7238a4cfa17094587db26a4a234faa6996a83417a2b149c938bc5312366aeb2307c9f707a4e8b43dab569a827acdda2c7588fa3e6a6b9906ad72ec895a67d8f89aab5c3f093b56e8f758e46cbab9352ed4643cbb6a86bab1e26f44d9247c513adae58f89254c33e45e29613faa6b6e39d35253a07298d71e1f8a653c7bea0897556b9a9ab446e2d6c1f2d)
(br 91
(pk 8 31 0x13729d3b9e67c9009a75a47ab99eff32ba32b73c0e5d7f696542549d9f716d58a1fbc26c590e6adfe47eec9906d895aef7460099fd33c66a31954cfa452c8b65360740e59569fed312b533ddebb2f9176e58beacc8c5a22c0e59a9dd0fb1754e0e594c88b8fd5fab70a6968b2307cd8b53f2c5a9aaa3391f73c2e1af562d72e7118da166a8213dae1ae2d3f068cd0f06f5594d697a1395dab12fa1428fb8b075f4e4bab722ec23fa747faf87235bec5199b2bbd0a956ac3f50ae53a35fd2eb76016d833b34aa3d4c67d766aae45db5a3d1645d99fefa26eac6b3f827331ae74b0eec81b722458723e85654932e36dd976cd3ea2ed75b)
(pk 9 30 0x1aa1f269454c3724ae28e3b5885efb086e2feb74ef364ae533ed842e38c6b0bbecfa6cd551b9d472a081aef1f434d58eccd2ec17f5a156fde9a77fcd10a21fbe4e170eda9df55b638e2c54ca507df50a4d775492ef1cfe779647f6b135f52c3f85ddea3124935bf49f26e50678e8b335229499b287a881caaeb0c893a4f97199aaa34594a9375864edad22cef2594ad367d45d619d29debb24ebeb7419d28eee78b426eb0c9cf19757128f3cb0eec71be68ff814cf530fc5a6b0110fb669c662117955a48b5611db04a356814978e191b06f8811ef656b49cbeb7299b23770f49eea65a24dd0f1707cd9bb0d28934d6fa37a6299993f19b2b0e4d07daa0bc1b1069c883bb4e905be86f61161ef511b1cfdd6757293ab1270f94c6e0c5806d88e7c88bd612992fc56fbdfdb96952ca9c4276ae53a1f8cd0a7d91a92a2651b49a9a85aa6ab6482cd51b99aeb6e814fa2e228b23)))
(pk 8 29 0x1ab2cc0d8758adc1bf4439edd99633c35087e1fcb3453267884e337726599470432d2af3fa5f1fc0658d9a850754d238cb3d56f152de07c718843b7f547661286a93f9f43e51a7b63f883d1e236550f987f8324a23fa85a837a19fc6f5f6ed42332cec43abb7e9768f1692d26826a2323c4e440300fcc22de1392d939acda4923e57a82516afb1f48e2c38d0fac33b54d5bb4439e99499f5464cf982f820a5a239cf109f6d2f302905adc328595ea0a4e19e625ce798f823a5bccfeb45d38718442ee7819da1f5ae56c2814530114ce3860099871d8872a2a33ccfb76cde20a8eccad13e27d49ef1d92e8d66e1f19f5127fe9ab53c78067da266b1c962f998a35334625c3f300e14033ecde3379a9dabe23ecbf6eb5c1787c96a11fec4fa85d2518b5b))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1.result
