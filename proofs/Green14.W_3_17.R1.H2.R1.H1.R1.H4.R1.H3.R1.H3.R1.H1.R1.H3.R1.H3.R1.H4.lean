import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4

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

private def cellTable : Nat := 0x40038a001b4799e58002a9e478e0013e789e18005ec002a4efbbc781dd80072c0038cedbb50010e800024004160002e759d53aeea1d874e001d6749d13b2e840035ce7b9d0006639ae6400164e5b95000478000f1c871e001fd000ff80010c00030e1b84711c180011c0007cdfb7c701bd38ade1c66ee000f66e9b98004dc001e4dbb6c6e1b5392da1dc6ce0019d000d8800751b06be001c06b9ad362d640018e001766a9a9356d44002ea000ca699a5800164003d0d1b450004e342d0400318cfb3d000b88002499c66cceb346919934ecc1b265e000bf0003b8001d40005a0002b0010d8007ec00446001f26398d31ec619062cc8b15000ef312c419261e0001c61985326c219460e000786098132ac040012a001c9001008001540039cbdaf45f1792fabc400314bbaec5f9752feba4002d2001165c97180053c0014a001a85b96d2deb61705acb9ad5000708002896859e00131000998007d16458e001a6589618003896057cb2abc5995d80057c001360019a569592b6ac400116001db0001b80086400424a9aa5000132a2a815453caaa9d0001229aa6400098a5a94559498003414851e001a1000cc28aa214650caba84571412d2a01964fe00165000d927a9e40016a001ac4e9392769c4000fa001aa4d935800281344ce0016c4c93126e9840010a0009f000318001792c4ae00029000fb8001492849c94a4c4a9258006e12448c96a444b9218003ac001808fa3c4811d25e8e4002ce000c9000542328c11a45e0011f000b522a8a40017600209001028000811043c88a1d001068000340000885a15001012128440045883a0c4310521a824000fc81a0444901800449003fc899fc458fd2367e400236000ae3e8f980051c0033e000a63d8f51ee7a0f83ce000f1000971e278400294779dc3c8ed80023400310759d5000a18003e8e839c749cd000e18000cc00074719c5000251c2704000cc6f9bc390dd800770dc36e0015c368d9800568d835e0005d0005c1aa6a4001fc699a4358d11ca680ec33c7d99c4f8cd800314002c465995000be8001ec003a06398d000f8800158c430e00090308c118a600c82fc6497d000ca8003b8bc2ee0010b000b01725c0ba2dc5e96d000ab8000e40000e001450000f16258400036000162b8ad15e5640041c559542c8a9800088a829e00214298a51665240037c51945000db142504000d6000822789d13e4e4002444d9342d09980037c002de001810004312a4a09624c4b9242609116a4840030e000d42388d800394003a4459150001a112444000d84390d000408001908420c429042308180065c001783f8fd0006d0fa3e0801ee000d3000f68000540009c3b8ed000fc0ea3a4003c600011001038007b8701bc388dd001140da360721ac398d41e0698006386819e0017e198650f2324002b200183000dd8001bc004202f8bc1805d800184000602d8b5000f20b22c05c15c308ac188550c62a07a14c478a5000678005005013e000ad000c209a2640016c25894138498001cc003442388d000de08a2240012c218850003480016c003ce001eb00110800004001da0022a0e839800858380dc1d86c0f03507a1a03e0cc1f86500028062180400be001920b82d0821640021e00099000588001c02809c1484c0a8250561204808e00173000c88003702007c1083d000f0800104004480d835000240320c01c05e000450004402a0a01604e001a40481103a0840027600179000e68007600c02c06814038098004e4001840380c0200501e0202200c2880433001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x30001100000000000000000000000000000000, 0x444d404e44000000000000000000000000000000) :=
(br 162
(br 118
(br 143
(br 135
(pk 9 30 0x620d8eff4cb6974cde55b2bc0af64cc0729abed4f6bc61c6faa53ad1580d23825d56b33dff9d9cb8e143395ee67a184b14435d0aabd6257ae99ed2678cd14ef88e7e6a9749a5e69fa2ecdc27e8fbca5e35454239a5d4f2661e9abda876c30ce56f5b27922e52f2f45eba2f8d274a0e768bb64e186c5efd09b8548e77c5f266193629fed16425d915a07a1536dd14ac48f65457117bdc32267945219666d08edfff39aa3a9524e6a935edce4db11791019b3894b54d49a906d5653aafb3dd665f751cd7b4fd9b46a5d34d64dce0acc172894fb79f0da6eb02798a6d32014dc28cae542857aa35ee97af2e875a10be473cbf5c9d5d101215276ee9b5e8f676dd3f73dc4318a4b992144476c3131fb7bb4ba542f5099bf16a866285f7a5a855f619e74d4bb8608f276ca7e7d6d7b555b54833a8ced26b6c426e7db9d142f656abd4044a7d927220357499d78a42f11619fa4197c36db417a8a49386661cd8d5678501b343f23936fe17cb83f49db4ba4c0103cff58af2feb43c05957a22d5117d6eaddc4c2bda8a56d7471619906ee4bd43e5c3b0c989ca2e195d73bc9f95f3)
(br 120
(br 127
(pk 6 16 0xb1a32bd654735e790c9b299333cfabe21f475667fb9a46b9a90d15177bc13dd86163eefa3b21986d6cf2f959078ca3f6a1f60f9)
(pk 9 31 0x670dabca881a111583614d1d168d055dd7b5e0f465ada2ea31581abeafa34d4b2255094ae5b0ddb606a8e822b19946bb2abf7e882316dca2f59b3d15b2a77c45c46c67fa4fe9a8acbb3fd8517037dc3abedaa3d9fe82bd45dfa591bc0d12837464c67e1d7b1d437566517e8fda8fd1424c6d332c4cb6ea6d2836bd158c4e5ee5d9e19fe3ad7aac1ebcfe53ff90b256a67b99d9e7f9762b450db48be288c54ef77d2266d131b51ec946f6a674f0fc1bca15589d85b3bebd06c9ed52399ebd2bc8eae6c8efdccfbf2fe28be25329f84ae5ee4c293bef745132fcde69cf46767834251ceb4b8ecc3455e93c264732fb84cfff4fd130fb367df299f3f6f0ec5fbf6ca1e9a8ad56e947f8df1854478a95b65f48557cea7d0aa2ab997dc238eaaf7e1533e7a2f9b76251fd57acf3b19c1bb48521911fe67c27babcbe260f6beae3a4879e7f87b8a069e9428ec5f2b0467679ab0a3f5091e3e8a6fcf6afb1511650f1a2a992ed48eafa5314e28a6ef854fc2bc27fa39a598ce19c96ccbf343b2a30dc9355fc12086f08379482852f10f23bd566b15eb3ddd96476528bd56257c342d6cc230ff53d4608afdf45eda14ea8fb1aa3539b))
(br 160
(pk 9 30 0x9989a0ef511ca56173af57e1f89a42dbd7b66d67d91e36dd4ecd61f8ce525ff28b9dfcf09c6cd164bae717b89f6854317e3b3ef58fdc51a2f5ef28eef70d59a7ebbb3bcf7b531eaf1f6fa51b94688beeac1a9cfe431b6ea22d5b57b0c6254219b6c37bcd9b4b86218bbb7ea437a429da5c2b3677c159730ca5c4f530d369abda96a90a35c5fadbc1741c4abf431860706fd4a3c6197b3cba152193823d75b89fcf2433fb8b5521c242d99851e2f19d652e3f094b2c1986e2f7652627949ee650f3a8b31f9759cbe2f1f64f3c77d91370429d6432093710325c019abff293b67b0511cfb27b9c031a6b2b35f488b8751c3494cd9360f0aabde57c9b844a792f8ed3607b3efc5f33bdc0536060135ed92c9d5e93c9799e7df12e89a986cd99360d5e3f66e3d866321bb5401c98a8880d66e94bd24e32033782e83b0d330ad891e58a14093b5f9625e13825310454837ea69db648f2d5ed407084b2e944c7f2e578c3b320db215855f8bcfe338acb8b7c861e07fc3cc898a4ab2ba9fa26ca754cc470dd0a02aa943d828a5172fa5529b713ed341995035eaaf29b557eb3cff3)
(br 165
(br 119
(pk 7 22 0x11facc5de7afc59e24333ef4a755a2e5ed9ed3cdf74204b873ad0b63db881a22bf218877aab41f24d1fa94b36d87853d535614533f14c7eaee2a379836cfda2bc11dfb30950e287e4d43e77b503f1b8da9d7afd1106eacff151567f34a57122c136f99ed6c48b46015921e5)
(br 127
(pk 5 10 0x2fefd5dad2bd1bf5ea7aa9b59e7cc8ad279a8d3570e049bb3)
(br 117
(pk 7 16 0x26a09154cfae2b207bf459d5410cd5b5f357daa149a5367a0967ee5429dfb3dc504fa7b093ac4515598f9a1b0cc09b40d0cd3c8d17e362bb49f94855eacdb5834571e70082987a4e53a3)
(br 111
(pk 8 28 0x6debd43ca6827d2b6b11d428d3fd048329b3d150a75359f59e8ac18da2faa396dad0f5ea15c62b4acf20445357786da2f6afb2ac66159fe339f8098805fabeab482f6bee1e9253ed9e8214a66a623a5efc61b695c86d6cf3ed0f14efcff2fa790afd355654e4330cfd2287906f526ee5b3548b0d4ea7f950947d022b4a63f14f69576229b6e0cd9908abf4dbee6cc538e0f387b1779ebf11c4a2a85468a52e2ef6d19210d5b201b30fd5ceab100a3d2f796c1f9534141bab20fc61fb650f115897dea52bbe176569c1fe7ac857f7339894e3305769868a6cde964d9cf7e858e0cff7733c36292b4ab71f0e3ed7ce3672c4beea5ebe8db5681f238d5ccf3f017fe5)
(pk 8 31 0x3383577b4a63c31b219e57d0f5eac5171dcf2623f488cccaa12cac40d116a8bbcf57285062edb2878c5627d2be41d1947c3946518d94a7d46bf78c6d1b2cb3cbdf37e0d8faa1bd32c5678f6850351720e081fd6c6d7a856055fa2e4199de4a69e4122d1b8ccbe4d6b3d59bcdfe338cf5f64f03c8333b8b8729edf7037959ecf433024b9fbf463bf049e59bd98379ab1b29097bcf2cbcc47281aab21e671129af6a3fb80887e5a332a7ba856c7905e5567f9bb8d9b4a6df71ecb2ad99c6f691a467ba964c35e88ee1cbe02cf44af3f25327a8d0a06fb508bb2597be5e7)))))
(br 119
(pk 6 22 0x5b412cb050fc90de93f3c8a36297a87e592aabca4122250a68c57aaf2d8aad3ca981a9aa745d0a7f)
(br 110
(br 185
(pk 7 29 0x2b53036abe96ea35c6e7111780894767f3aa1e3ab0d66159f9af290c538a3ed1b870673643d668d30d7ad9193384775718bc7e53655fed0ecc3738cf94bd2b29419f18bcff1929bce085314b65aa1374512be90d0f30db47dc1651f9d5ada482f36d718bc04fabf3fb875ecd2d93af9)
(pk 9 32 0x1ae1e54472c9ad21a14a53eafd851a6919e690b045e42ab9ac0c83ee6eb0a9854042b04aedab314e145e79818a7ee4d4b2297e85c2cab80cd103df03808db2bf5ef3614a07589645ebb35929d9362bce5f8565f8843b7d429df79cd82e95ff99bcd51a575320bfc14e6af8a5e64719c33cd53468eeafd51ad4c1e41ad8fd9a9e3e9795fce7d265bca14df63b652185b2a65298ee8204158bd1727bde09131a4bffe6d238de87ab641e373b2b0996cce950c04c39b20837d88a483aca144a16c767d24304ac9b352186fffc5961ea4619646f6c90701e682e2f34429a9c528d108eda90ac4bd37cdcc30ddb447726c3defb205f688687ffe9b41048fd4dbde2585b2e76d588a51a4310ca8b7c133edf7a7b9e62517de82ca6a03bedea98c31bcb28780ecdd073b368ba9ffa0a7907c9050d947eba94ca807218951a8791c028db129d4b7ad2ed8284362447e2980e59411143e2876c29a53a3))
(pk 8 34 0xf39b093c1024efb05468a55d34b5176be24237a855d36280de9b5adb2af432ca9db65ee6c829ec18646c7d6d3fdb7a6947b01710d86f8a999b4a93504a4da9abfcf670ec9ea667d88e528bd34b38a4da1b5f98559e8d7133e6a08bd85621bf514a7e17ec5d41b4d47b21bcd5b3a93c8e500cce4a00e283400b3f2cd80e8c9b85298352d6ae2bf3be956d8483951eef4b50eca241b10bfd49a64bfcf279350c2a04b2a7ca1b07fec608f6cf40d35aaf15368da1566cf7aa6cd9d40653f7)))))))
(br 157
(br 135
(pk 8 24 0xab8a8ecf5c6238bd330c9d496fa49c370ea4b7d17b288f4225e6e878db0dcaa145ec3043f56ee963aea86649c2cbd3d936c4285dda58c3d551de7cbb32292f8f675a238671432ba0afe9f80d229d59ba37286e0599356c57a65029b1d50f30ca914c3093d0beccaed4b57d228ac752cf4a13f4d4d515589590f239745fb44dd0986dbc860848b63b44b21ac9b3aa2fe738887425f2e9f7cd68662f190c34317c28c31b80566ed51abc6287e152eb0c86858d12c95b437a2974673f18d8841b9cde7b186d5589f68b7b047eaf676aa17d11a42befaf39eae18fd7d4da4e3e89b97ad21b8fbe4b173b64b57b52f0bd2cd687eb64ffd0a6a7d23d629082efbda3cade19a3567c47484173fe6ecd5ed75419d53ef9f51aa124eda19f6a5ac553)
(br 160
(pk 7 24 0x7beb218a81a1386629348bc8f43c458b3d4d6860f4ff2ec2710b656452851f6a607d1ebf3486687bf8b1537d2c44a468a6fea6eb13e8a6dbcc36a91676e69ed7a517b7f0759a426e22367f50c61a3cb187819ac61dfba80dca25ea8c3187044a25955d0bf30c0715ba55890df0e694a1371666617eb2b19a939bb0cdb7a1e0fb575858fb3f)
(pk 9 32 0x358fb6a8478ad7b4967d1b576664d29359ecca3fb0c7fbf1fe34fa65a322cda0f114c96822551bdab6a6fa8ab5ff1128fc7b32c52aca44732d8a6d356459c57f8feea177689c59f10b17566da55fb7a8249cbdbf4543cc32186e26dfeb62d350a77a16059f8d6be04ea6b01a78ce2bf24dea8b17d2a62c5303e22c92f9c35cdf54d89c9a979eb66caa335b288e1b847bd2194dcea32f456cde769344dda472cb59d68cbc93d518fcebc3935fcc4419b3692d95c38fc7b457186c5282535ecb36d1eca7fa6d5df96c994c5ed4e1dd4f29e0b38c7aac47b11c52a1bf0b4d46f62c786b33f5359b3f935531bbfef0e06812d8a1e61accfb7e3f1e181a560de1f0d97cfbca7fcd269538c938e32511cc37ff7e2931667534127819b4bf0b6de294171259271ec7e85453ea35c3b1637803bf532ffc8ad1cd653018aa345e7f589d49bda0fb497e5f87c854b4151ca69a82d9454885f17df9b66c363c30349e65ddcbf22693fa08abda89c530af6bda9feca2ab36c9d42705a8e4bd52c5472792d150a239340c569fecac584e6b49388b8937aa2fa3d3)))
(br 171
(br 135
(br 182
(pk 8 25 0x1e3cb1a8b41c92de3d096561e284a8d8eace298fc96e2b15ed12fd0b6c85be87ff2f562e3c2d8079a86dff0b60ba0eb15ed12757979f21f5178f6ca08bca7b614d6f0b69abf5da8075d86e179054dc5b0bb17d8b1e809ff9fade1b059fc1adf3b1017ea4b6e92d28539b9ff23c1f9d6bc80a42ab5ea246dbb8bcdde0906c59b81c03cbb2b072b61b7e82e1e5606fea838bc1b91d860472af213bd5957af3a6ef1e9a82923c121eea20e0f0d81009ff3a5b67e3ab8d0cfe61eb05288f342397b02b881f3c148bc749f7c0428b19f23a41241890bd0c838f417ade896b2990f64165a529ba3c29cdcacfe7567a0fa9)
(br 217
(pk 8 27 0x1d427e6fa59e8ef8981a2f9b452595cddc64be5416ffd5595a6c2b2a25993fe0ba291ecf38f01c07857afdaa989b53b10167e36fca988e7b5716a89486298ffccd8576229c514cc32197cab3da38be754d26858afb9e69b190d82c081fe0fc80961cbedd21a6c774d403e79862387e1717ac515761594252a992de3cb53a8b7bda9ed506f685ed5aa7f1897c27c58f40290c2178f12b776f6b05b37fd3f58669e79ed628c39aea402271a9238ddcaaac36619fbf47fc0f151f86fac8af72095026b30c55d42a162fbdc86977e978ea039f94d90345e264d87fac862b42152688629aded54c41cd6a6d34862a5ad091e317e986238bdd2aef9c7bab8fc54fe0d815d)
(pk 8 25 0x16f619743f264beb2f9a46536ca8226e0b450d9d455a74230c73936b66e0b2989bfe95b1517c846cb5d09745e0b29b37453a88e71fb6218cb6379e05bdbdba8395be94e7ffd2123d9b9a5a682893ab3d96c46185c021bbd142451ff2aeb6b6cf2c48e2faf542d60b619c6ddc5497ed4ba3cb3bcf896bb50ac41b2a044b012de529bb0dc52a7a257967b8ded4c8f203f3fdab772ece7285c652de8f4ee8074b328b11dad1a0dfda9589081c836e9ff05d9ef6b355319c07fb5337fd3bbd4986db75d5047ad9afc93d2b6ea3a812b8fc5d1550993552e571feee2f35542d6f3e2f2fe51d4eb45277cae3f3a45f630f)))
(br 165
(br 112
(pk 6 19 0x2eded4f72b55a2e5f26cbeb7d0b689aded5e60fbec9e2f67ad6f6ae957a6d15d45e845dd551ec962b51ee352a30607fd1b3ed628e8ecb0cbd31)
(br 119
(pk 8 26 0x3824c7a685ea527a77d463f6ee5615aec5213a6af42b0effad29a9fac331e30d068b861feed8c34f7b57feb10c32f45ca617657e436a3d90072b17f77420dbf69c45cdb387fdf2a70dd0bfe5e87fc6d34a531fd10b6b1367daa2e0dc8629620dd62fdf6ded57aa8cfb21c85dd9ff3cac486d53b81baeef4f28ba847fed73c509787ffaa7879352ec5dc500fb49590609eb726e7d3472cfd89368297e29e20da79b2c78bb55aa701176db6cbcfee5ab)
(br 161
(pk 5 11 0x14787cd17833abc3c66f325c1e2b9526e7a6c87817b5)
(br 189
(pk 8 23 0x9a53ec0453e39afa49b29be93ec05b256e1c458662f3a81ee21421b8dac57aa38c55dac86025fca5989cb32514fda81bac62b657661acc9e0786e534da12861e41022ec4e00f379e0059bbd285b28a22d7ab103fbb06fc3b8b597fc84da5cad95eea5178d95edd23fee1bf40f7187a29eee3bd0bdc43761994a167571d6b8eb0f8758782161bdad38ae2921af4bea74d84e0793474f181e4f015ed7a1f0b)
(pk 9 32 0xa82c47679ff9af30add0b6f7aea95d1a23a6ca55ebdaa1ecf43ad570681e016a9517b34071580b8a28a9bb27af61f26cb84dc829b24e4f30d145d9f8472a9734857aa5efda95d5b3af906c1f558c425b016c9d5f4a5cbe4f2f26c50bed9f34bb33af41613756c56cc56c1ff3e7fa7979934fec42f268b7ea9a43379ab65717655ee7527b8e851a71e0384d9275ec0758bedc4362f2bcf3fe8aa602e689c9b03ef71f9d690fd6a397cbb05b877b579de88e17a95829f7cef897724b7fbe9a527a7a534eb4bdd622ce3ca1039ff26a8f0f06e2f2f927144624f5ecbb7d2f54ccfd5c9be2fb0b183b8b54860fb6f7da6a2bd0a6c365e81d0f46e79427b52f2861e13a34474db883f140bd5dc5aa4f4f3ffd0b37107f26744b883f14470fc5e0726d3b0c1fbe55c23eb3f7ccd4aec9ee1cf2367bfb5116034c4befb4d1f84e0b0bc373607e9d1a330fbcf43d42fa5473de6c1f2a10c3ef317a345416047d8084e75a4dfb8c486a711c11f557607f88bb2f5ea36cc3c9ed4330dd0b6dacc3577da9cb32f85836f22abd87cfd0793d1aea79ade5)))))
(br 120
(br 203
(pk 6 16 0xf28be61f364da9be1bd5b25f09cc325bda97a15cd936abb165258893f7a9d5b70f1ea96270ad0f238532b15f205b0e697a117428a8793586f6b6629bf9e49e754cca67f46f1)
(pk 9 32 0x879e47f349ae31ae1e50a0fe5365f0dc7ecf17a9cec87ad4e3c019b7e1f0cf2bca9b3b95b0155a4311671eca03e563b2f8ab5b2f93ca1f336710f6b650f9c789b8560acee6fc781f2fe6c501a023b00dd6f213735bec0683da95770bb90fe24f0f856770afc7b051ff4dc5fd1bbd08bd3626676bf87cb8fd56e2817bd09c9a96c147e2a6b178fd82b88a9db0c0f85676e300df81f3f17e1f972ed828bd9f350bf0fb6cd249d36a8b189df27a4b878967fd861d9f8580d0362a8aa79a1f03dc45f4621e1f10ced9402b8c5277d4e1b87c623fb12d582a290f1b32ba88e58cd2c6b64dea5350372b9999ebb3f7ca97ac30ac2eccd65f2784ea31d8ea55fc2688efb1f79e31fd3fe0b943c4bdb1365c791e8a4f155328e2b12effda90708616078fbca13b5ab6af29b3fd450ade65f6a6199ef4bd2a8a11c61adeb3e7603dc79ee7d9efb20f81ebd9bba6d5857e3cbf5a94cbb413ad89e7ca53f7da9c7a2d19d285767c588b6bdbf54e75413fe839d962b578f34a29c7ed8cf5f17c76f3ea309c1fb11511d9e8bfee2fd6d7e8baf617f6ff55e3ec6c1dedf903c3b5891e8bc645cd2f3e8d2588e0784ecf55b578fde5df2fc777a12ac48f45034a765f0f57))
(br 110
(pk 8 30 0x7f0a858761deb0ec6c533ad0a91cacd5eec531b9aa3b5d8366892104807dbc531780b57f43b29c1176890b96258adecddd138665dbd076a8082f537a3e82c4dc1deb0581eb316216a643c08bceb7e588b101df6dbd06f48f4b88d5343e6856169a84dc2f08452db4101bf1ef7a478a5828fd0729fe6c4dbd2b8bd861d8a5d6b755b5f90d7a02ec30ee1f955d620dca86604e47696a8ae7e7bd781e1d699671865e12f980a6c05ced5ebf6a8a5622b6697266fe0ecad4c4d0b298a9ee238fc0f5794c555c8f30c29bd14a4794c7ebf5ec17981fd43b364c301bd7e93c61f994c542bc5b7f38f53fab60258cdc3d1a478be8c16c8782f8c5)
(pk 9 30 0x1ebd25a1e8be42967116323f0ecbc8619cafdcf2c314d74e75fd7a34c797b690ee9c3e2e8d8c37eba8ba040f8a6369e79aecf3d50946795f94543ccfec39fdd287735354a51a61cd8a6167100730f8a1f151a2900a0ba9c86972f4e23eca62a4216d1ad541a126782906fcffcec3ecbc526a8bc078c7687bff237a508bed5512f1f6eb5aa2ff182db29cfec42f7ee5634ccc698d2858629756b6106f4ce6956c761ba9c0f32da35a9f257218a7581f22f97b5339a4270dc523ad432eb549f3430c6dfa9adb36e097a1f2b9501f999c46e77d4e5f598bff34113b052c57e8d5738b0c07ec4839db55b7ac5e987e49e5da4210c50efeb1765405aa43459a470e2b177ccb674a0e565f1f65e5d1f8a2797117a6da5b63b2186c0fb5335ed73c1b26a5ac4a5159a454e3662b8ccbd43cc93db6970b0c3f23b75ca1582a4708fac9e809d4163f34a9d362f59b3db7958305f959e8ba9d057429b135bf94fd42fa3)))))
(br 101
(br 185
(pk 8 30 0x1517ae83ecf455ec3f46abc554cfa79a1987fa47ae4e6b4ed59e5087dce2ee6a29bbea751d7ea35ec9397c551a4c2ca98cc3fd303ebf3ec4f5853af5381a623c791a22b35edb12b16a14d4523b1c9a7af3c78f5198c534e1e34cfbd61f1fd2c4b28e52c3147aca7e667a2bfc7ee7a8de66198f73a1514964d476a629eeea38cd590c6192fdcab5d0bcc5eb21a8efd1ad1b2626a4c0818f33fa2e49c524b72719015d46a24eabf51af6d36b6794fda83f6951bf437947f67a72ddc863101348bbf779650664dc3bda8fe6c3b34cab870b)
(br 213
(pk 8 26 0x1fa26c1af3036500febca2acf1daf6cf48653570c5e7ce33d185eba2990fa330d7b4d47e2a697951daa7e87cbef6a19c27129780a14f70f80d2e822ed4ded546ba3165d9781b94166bcf50a1493a675b3ec450f798a42b7e7ad1b2e650b1a4a8ebe4867e8194c1fe787ea1f321a5d04a6ba7b56ba306279e55eb9cbdaaf74cd86ae4c07c0dfc43c07fea6d4756cce697b81f3bd36532ba9a686f303ecac300e5c7e2a13b9ccf572ed79ce6b82531f4cf2bc3e07eb7ad05ed7f453a381f431ff54cf138fc9b9725cc3f300c992ed6d233d9ca9e629131f98616214568af9b93afd1aaf3ce783ef729ae8d95d7be57201f72cfd69b26d4cbef6a97152f7cc2a1629c52b9747ea15199)
(br 174
(pk 0 0 0x0)
(br 220
(pk 8 29 0x35bcd059efd2f197b533dadfecad60f8de290cdee9b2f1503e576bf24ce6b54d6cf23808b2ea2e84d2ebf3579700e37c10bdf455bcae8665f22f3b7720d4ebda5dfaa62cc69ae8c571dda8c0f538668dd962cbe0241a6cfad65e41f73aaf653f6a4c528764b09a19375aca08a65d3ef3c3b7d1651ee47ee7a6cff21bcd333e8fd2e9cf355910e8e50d19323c5d964ece78a1dd8b740cd61d86d626b5cefd1517ba50854c966b8d3cd5dffb6c590d819350c471c94a29d4bd82a331086b2753ea6a17ae91efe00f3c3b67cd4eadbd360fab2971bd1a4b6b79bf5312dfa525fa6ae3c8ab7aa2822a139477e9a43e6bf6a6b57e514ded52e5bc2715113ea2ac68ca37fd3)
(pk 9 31 0x4d43d15044dfd18bfd033565c574c3b11c0e298bc4b916479a9a7ee7908e0669a992c8603df8a623ab8a664c59aa3b9ad934bcd3625d37e3c96a667a1e07017ad3669a894700f58bc2f699a8644e7995721c82ff5ee2f09d350cc1f1fa0d0308f7e1fa2bdcc8d676fd5f9d65caf5626cc526ea14d5b25dbdf9c4d03a33938d22f675d19eba530cdeed60b51a8514afed42f1490d142f5d6782cfa67bddc87e62d34d8ce51f8a5552bf4cc862187d0aa751cfbee4e6b4438d51ae997dc5469138f0c2f15971a52728e6ccf468cc16798bdf48b0f2b60feb066d6fd69a24a182cf3edbb9b78f67484dc45bf52142ac53311469f5159e49e8ccfbf39dad792368e5d033da8a4b2ca6a91d2e67f91af28a40e5ecd4f7e4e850be5f0f0b27ba39ad62ea6b8d21ab931cbda90cd22af37f)))))
(br 185
(br 73
(pk 9 38 0xfdd77ee751a8515a6a38ecc37fe0f819fffb567d786bbf1dfeb6c45c6d92ecfa61a8ee76a8c7c90669ba90d567901931f827e5fe5fb3c47bb2f21b02214e59f5e0f80a1e3b4530c7e7570e29fb53279f27062531dd423b30d0a3db65c65d81aada6f6a7eba8a7e4ff21bf84cfea51a9fd73e2c7d14cc47efa40547738a6e4a52a2981ffd3f8ec86618d3ed5cfee1cf38a8c5e493b93b3d152cd36b196abd404542c4b01ac4522acf29a8d742a5d13823f8a59f3635504d5d7e50f58b3d19451d73d0a33a58668e3f06c2c291f899d7da9e716413a8110aa4f27f18b5bd4b2fad5fd3c990bc99add4fd852958b1f87f47259e62a988afa3f9b0af6abec5323b58a40d23d186443b906ea020359ff4a8526190c03b3c6c5e3ca1c1186ea879d8f2f7011da2c119ebc9662c0c5464fd3d977ce0bcfd56f7013ce2aec90ce2a568acf62c459bb80a8e0d1442bee7ef8ccf3b20cd762bfcd8b55bd5b6f7011459e2aba79cd8bb320f86e26a751e5)
(pk 9 28 0x73d9dfacf8aa8e2b2fdfcc325b55f49a47632679871a70efae4ec587e8a4330e6c3b3eb5a2b8743c5e5f30c333f98a0a8cdd1f8bc4d0f452186759fe7d2c30ccdf99421de797c62b3e0b25e526c5e820fd4c10978a715943de787e7643286085ec33f5a7c8cf15af8ea53fd4573a09290614325367a28c36ab6f4ccfe43e1d2c15ede752fb6436cf4179eb0888b26c1e86ff4c7a2e2995857ce0346728a6297eeb1d46199d52b241319f23b5b14286cbdc54d4966c9894cbf79132192d37ee4d97e9c30fcea845eb0ed168cf38b1866b2be7030fd05ee2514b3c96432c8a8ec7b393dc1f20e5187e633c28c8ab3c7b19cfff443099ff761fa9a8d74069e6361f8bca53f178ef9edff85b3f42e658a76a1ffa8661fae89647f301921881b6712727e4040c431f9ca285f942f3226037b5f933284be8c02f301eb35c68f376af2998947b518637b5fbf84717fb892498d3f455eafcba4b17b55ea05eb35b9317a67917a3546bf7a97cfa4ccf0ac6dffa24927667b95184d75a65406a66d8a97c767d60cc31f9e764ff358180d2601d18080d16ace3b8a80aebdc15a15a065d450ddc3ec8aa9f39c9c673fa982ecd76af))
(br 204
(pk 8 20 0x2c648b1d7e6973cc99634217642e8accfc90e79f8dee37388afd2e9e8bbff9e63f4335a58860f7c77a4bf503b14866ad9364a4742876544cfb4dcc47ff423b7a91e7d1f866d6eb4491b67b54624b58c52423b2f0542b269b8fd128aa11348562e700d2514365fd92ff3c3f5d530efd88de972188f59e1bbf5072e98f5fbd764b12f23c7ea705d836d92dc86bcf2b1fb6d12a17fe2250c9156a6760ae4a5a299)
(br 186
(pk 7 27 0x2c4b78c895fa8d3935b5b969ad16a8b2de7a452859a909c37fe05b59cdc294b0d816e0efdf149bb35abd927699c37d3cecdeaa13b0fc9893a29f4062f29ac54dc769a9c89ab2b117b775bec726cc53eacc97aabf036af466bbd0a5076a95d662f0d9df27a8a16ae4fd4f6421316c41ce90244e6b162919386e8b27a77c5ef35ec367deb05bf55ea8ccab30ddac2d8ef4d7e7b)
(pk 9 30 0x3a43bffc6d4ec4144c28b59f45c6d6f521144e9d91073b05cc4ffc12e4e2aaeedd20c16c8f50967c5a510c5b20f68b23db5ffc4d21386dd1c91f7acdc5090c3715ffce1ad16cddba27830c41258ba4acde59142a6d67d364ae65d64794cfa2be640bd284a5917bd459f2b167594dc9af5a674a4b42bda9cca171b2f47ff62d649a15382e767f5fb4cbde944ce957affce4768635477832c3bff05c457ebd0ad4c6c74aa672fa2f5bc048544a4b98aacefc78862546b4d4e749c8fc1723c622c8c54df062f3eac59b8eeb5035b2e7f14fc7a9c373bffcd94d7a5157e86cfd131fac56a2f3d88d113edb22923fa50ffff2fe6a1da8ee35891e5bcfad6fd0b8c86e2405b92749fc668477664476ab59c33a5f0dd2b063a48f7ef9c324ebfd366e77e0e2495916e8bcfffd54e0b877590d62d86de3cec441759f74add31165eb129618bff197eaac363f15e844e8c26ba6f50706c79ace529b9fa51978f3a5a369c5))))))))
(br 114
(br 110
(br 133
(br 151
(br 76
(pk 8 20 0x71fd8fdb085a5fdb3769f1ef38714467ecafe2da976985cc2fdfa869fdb911bfb57a5da9908f50a78b54ff8fb214d0a68cf597fd8e3de8d327a8b3cf183dffd9fb8d59f1dce28f3eaf699b37dd1f419e29e8394a0333bd709ebb447dbc8a45e20bf4bb7bb5e94465f41daa70ce2f5d6a3178fb2ed95fbbc471f5fc90c93d76ade05e9ed2e2e34cdb2af1bc469bda917af61773eafcb247bf716c402ffb66fc4cbf52de9a7edc9172cd881)
(pk 8 33 0x18b4cca23383c657b4d4efe33fcd32ab7c18e1b1e0a3fb6d11dc9e97c8f05d9b964cdcde45f8c038ee0b8a2972fbf620ad4b8cb37a6bdec2d9fb72fd6b0dc174b91e03b5db66a78ffd996c46a6e9afad6a4b0e6dda2b713c61da90207b75fa2880c77544be6e91ebde3dbc12337485dedb7a34fec775b80c65bca2e03693fcb1eec33a7bd4ff0dc16f325b34f8a8ce24619ab477a782dc5464792dffccf0601983f0660fcedffa560be6d23dd6e22fb14b89ea5259f49a37118137a6bcb1666a65bbc474922e20aa6e2f4bb1a51a227b69dcd4cd477c5dc6cbd3bd00c1e55a96529ff070f59aeb493fc066bd311e106f9a85b15b9d9067da45da55fb2c586a4efb2c1bbb4f2f5c303c4f52af6d30d72420b7a07a8cbdd311ec9a56ee349bcd470d8f7e851fdc5))
(pk 9 31 0x36b0dfb1860705cfdb958a42591af6a1445c075a780cff1a5aca9adfb5ea6a656e27a4f119c55648bae23625c57a2bb11b56335ae17de3f6387db1596671182dea72b12df12d75e81609ffcf50d6bfe3b8422f46b8a58ef484137a278589faecdcbd5900a44d8adcffdbc7904849e29e9a2f33afc8be988dea72457aa42e96c44f592df1227c28f59a1622758f7d25b7efa6a19c14d7e50acdd6e99b5c1659dbc067f949fa7aac768969ee20aa78ce9a854e36715a07a6a9aa3ede038121583417579637b147682ca38c9a75e0b7186717067da5409ffc9b0b7a0de19e3b4469aaddfabdc53bf1677eb89eb2033ff0658afdc5a68d70e44e58a6915ebca54cdaa57b26e145cfe670d314c35f81ad53e92d33711590fcb2f69941e163b57c169e594b934c36eb93bd519f578064b8cfe9755a49778adc5ad19e6a34165f22e55ecf23b94a9e45c08070295ecbd3bd3bd835bcd40f3a5890ef6b40f10541ef4a50dc560701a8a2b321dc37ede29698081230e8977a3dea456186f6de16d62ffed17ad3714f59d66b851180cffd9162d327a69866a7febb641462ed9718a38c5c0654718ab18916396c28fa3))
(br 127
(pk 9 26 0x2b0efde5f3fc892a324b6b610c8af2a975ed37124b35cd0cfecfdb529ad6054ce671e98d796b713ef698a4fe9b4d389360d5efd3fd1265be84d4a6ccba9875b96c300ffe6b29a58a58a0871304b0601cafbc2bfd45fd8be535ec522b45c4b6703c9aff7fe3baddc5ee9bc279bc9eefa35bfb3fc4613a35c9d367ae117e69e5cc89af3a2737aa6a352effcffb655e43b10954a65916618a5eac51433fb43843fec0c1bf0e6fd8472558b88ee41277e137219f7153f6068e1e7c6c1b8feb6504873cc7dcb12a351403fb3cd5da92c92ce61870350e3929cd4cb5a6ae25960ad70344a4b3939991168d4cd16bc82a509cfdbf66803995ec8f2ca6d3560d12e2f31dcceb12b1ccbf9a999fe1de2bf5e6e3e4534d99c9bfdc25ba0b0a69cd1c45226f52efdb6f25fe95d5012fd36f77e5b652ed62b698049a6996873bec46bc5c5456b16cb984721d62fd15d484e0853d74cdb22a961cce1f7c51c38919d1232a53f51abd9ff0b67d15413f7b7e11cfa530bf68fa3)
(br 109
(pk 9 31 0x61f7abc60d3cac7ed96b61c45bbb38bd265568c3da60c1ec26974a2634959fbef2f5fb528666cab483857c777de5bdba3314cfa3f2192d977497ecbe045ee5de2c486456aad30c56c227b4a4ddeec597cff1870d479804cc4b1e6ef24b53bc57dd8c79520d389124495aadfd9e6c31c313da44c56bb08a9b709ae0cfd27a951a15db9a90698f2f9cd5ea893503ded33d2da8d534cd3542acca53e8a67e43258d16a888ba9de8fee4e2bdaf0b7fd884bd5923cbfe60a7f6b1294f5c222e9b9e61b837f3ff827b9d4b0cf35ef4a5e9fb5324e7eaf42e19af1520398623ea3de0cea4170cf7877fdac48604bd1311c86e94da23bf62a7be2c4ea86959856affa9b39a9cbe19b70fd8f544898bb4d3524b3b3d11d1cdbca27132e6ce6af31e7d6d09da6d6232c65c7e4b32c8ef522ab9fbaf4636834ff2fa8e2b45103ce623877fd01544548d11f665b68ff52b5f9a8e732f4b2c223a8e8d03ccbfd399fe7ed5e09833fce6fdd51cc08fded497d1cd7cce398d5512d4e347121957b549f5e468bdd8b9ae5)
(br 161
(pk 6 16 0x14f5ccb09b9a24fdf1616d2ad739a322399dc5862bcc77308ccd9151e0402269e32ebe0c0227)
(br 97
(br 189
(pk 8 27 0xbea675a4f42f773beb17b84e72238981e005413feef5379a2521a9d6223ed3ccbe3b81e13b64ceda722678629fa8bc331df31e11d162486078bc331c377c167a44fe8948bfb08b7ed4cda2720f98fba7572253d5e06efdcd36728662397c96c34715c829bfb451796562d73999d849e64da26c36629f10c7812078a2af533990e19bcd12cb3638cfd9cd366566a661a297c4a298ccfaf323)
(pk 9 35 0x3be25c61362dc7e6fa57b1f668fb14e3d708eb2e238e2c101e962f98f4d32f643b8aef3078ca68b2a62514c6e4955a9b0a03ca24b23d667ec526db56653e27ec2e24e34dd321c7d09f9a6cd5f629dc44a3293b407fee8e6d1fbfb225fbb5f6e19b507087df19c66502828e5877fd31e70cb2e25358809fdaa28a2a57b30e4d0ca355ef2f702f6535da44944d9ffcd2b712997ccff077fdfd883b2b142b1669cb045c4add4c1df2d8f36a1ccab721dc3d4858ed38734da5bd34bd4c371179640f0248bfb7d219c48fb6cb8bd5fb829b36dba9c4692fd2dccaf643894be63ca6e68b8320fcbed74cc458991f9e5a286607fe796269b00533e1544fdc9530bc32a7c4195365ed32c0bbbdaee277dea2f46b6b09953996c1a0ce5d9b6419456d49132faa2a6e64b35a3506bc7df25709c44997ed15244c4598f399fe5f45c510cb6966985342c0b02e6d1cf2f5353240f2240f589655d362336f9acdc5840ffcf5b6a6e5e5d5112d519e4bf64b39927cfea4dd7b0ef172268e13a6b4db2438a2a8a6aa74f))
(br 85
(pk 5 11 0xcb9bf5e60ad5c2cd4cd599e54dc584fe23)
(br 98
(pk 7 20 0x569a0b45197340f79afc5ff1f7651e4b3935cceed3c82dbd941615eb387f702ceed734c775f45d48652b4dd4866f72ca2ab861cd059a22a4643b82dc406b387ed48cffb26034cebf5330f187703467debd4b9cba54166e37afd350759b07dd93473a96180bbd01e4ce5c59bb74da9657c03d4cc864cf1624410b44b28a96bafcae73bdf9)
(pk 9 26 0xf5fd9b5fb25de9f5c9c5ffec4e4fd625eb9af372fe14fdc522e7d531d68fe48675b0e56596ca986e29ed17f0867eee2abc5323c90cb981a2c858da27bf13c16960597e0827ab4925305afd86697e3bb69ed5389c2b0b570890b734d54e43b69f5c44bdf13afcbef733958175689a239d87d7376a65281a6959b6fc22997c0785b0a782733ac29882e6c5933e8472b4673f9a26b388e3f15a2f4f1dc93e61915a0d19cc599dc78d9b97e4a5fccc9a9e13f31dc0dd91f55dee07e58d93773488e3f0ccd907d5a6779abcf35fda730342b0b0ee399ad27647f568665f3381a39a0859c817e71260db34e0e65727889784736c8aeb3da6c9dc647e2f7bb89ef253326f984f5f2f289e09c1bc48ad2fa3d39965ae8a4532d9329f81a1f8585edbde181395e7a722495a9defc861bcdae5912a2a4913dd90e06a2ee22fea97e5ef765f0b02e9c0b67612fcbf0b4f7b9ee67ca6c4747))))))))
(br 174
(br 156
(pk 8 32 0x484af71b591ea4794ee0c167327907076d452f99b98d2c1d7e04bdc53b23de531e0382eeeef483952718bf07c7a02d331ee424f30e3591bff14f7883de88ca2242a1f2f511fece35ed2d9ce4ef19773d00d2ef715ff6ff0f3977a3dbbdea5d2f38c03eaeece1b645127abba6a030a31277c03439d40b908a9df09389dfe42e11dffbd6840bacaf74c17b659ebf4067fb888f523530b58debf03d9661033be6505f100dfe3ed74077ed0c0b45118abbb0d50a039b06e1f48cafacf75d3c97d7e4f4ef9e97fe2566e3da42436e994d3ee8480e2e979adff05f2c5f3bbf23db0643fd9336b0acef10acd841f2d6402b88bc9eb374dc2b9)
(br 141
(pk 9 27 0xd9739fe2bc4fff521ce4ff626fb07fe8c9aa967e9bc4b240363c6bf149d62124c9a96ba20e45d7fd11bf8d704a1c60a0f45191292cf5d623afd5c3a7f6560bf5f642380bd705d17f637f45acfbc10b273ff1a9b28572043b37a39043fb74b12118e72fc90ae54486ffb01fac6f1284ce7ca8e6ec3f17b9dae5c4b155701f7eb3750987ff4395c512af2f90fe40407a2af537fa5e9900e0a485d413ea897ac4902165edf994ba027fcc9c655e7f2fa6f9ca75e95da22a0e5e1ddbb0bcc8ea32e46bf790cfabf4d026a9cb9ca8ae973f2fcd7ef7efec15df6f20f059fcce9ab5824fd711a9b37a7fe2f63d7edde75058fc5768ff392f994ac833aa427a6253c3ec927e4c658b7ec0f5793d568ee219d6156e671df211a2bd393a9535978566c261facdead7137eea9c3359bc561eef5ff918170a9d5e72fb9ee2fea9ab0affc540ce36b93c174d67a72f37e5dcb)
(br 171
(pk 8 28 0xae4c7e49c47327179d1752bbf6253fe7ec2e4dac434b3cce84cde0be31fb929e3a95192484c8f187a18a50a420bf10897197c514d83d23c878a99a4271c1d516ed298f02432171515221205bd0417648a773ab1ebbc9307ffc8935805269ffec97498667313b9526290fe4a1849c67ad5372f4122a0b8c38d4ca6b920b2b8abffa7306e36c802935d4e293e4ae2f1d499c6758a8496e8495ef3bd3a2de0fc7516bd09e755b84f2ce7d1a2f2ba4974efc1bdcf3fb075e81284ea44d022aa8b30fa61d4b3efe377664ed93bcc382fef9093c357fe07)
(pk 9 28 0x1ea612685f87bf5c1724eb214922fd6e47a86e8520dd69cf56eac817239adae539c8bc35448eeb29e7fe757e8acff72ffc876c82c8309c569b2eafc5d73fb86a9e6c91c9bea05c9f121b88c946b3fb3d23f5243545bf65964e0580d662f6a80e0b9a9927efeef44d851539c565d7ea7a257ad966e038de239089914c22388c375f91ef50bc37d75e9c82e77987539652d8f74c577909cfe6c8aed52ea2866236115f58047b454ebf62ae73fc0c3dd9f7cd1d5939fb024c8eae46cf3a7594cb6a73ef9065f34b4e486492f73a9df05b595cfbe96fd9b2e53cd91a80b2b8a29632c29731e69491c959066c9ca78063589174e703262cd0a239645fdf210ffd2c816682ea17edeb98aedd8fe35dd4ab6282ec58eb94e59baf4be96260b1948393ad7e9b0197788429901d427c3bf10bab7b34fd77dc424eeabf230ac46924cbfd74d9a6ba03cb))))
(br 86
(br 206
(br 120
(pk 8 27 0x22860d0cbfb4b2cf6daf4d0cdac46e4e52c5cdb4657bf8fe2719e8be5b583d243ab9a59af1620b985f96daa73a43bdc7314bb49a8632e6c293a966d07886ba6dbd36d3a484e8aae28dd5fa4cd6850be8c965f5fa8ecf416a77b8990d959e9e22ecf515cc0f11a125dd704276cea18bdae1381e4f1189ea6925d7be11c6ca43449d5cdff92c1628e6c5c2735649057404ad4a1267c539d017af08cb628575aa890593b36f59ebff3a8e6471752c27613cfa991e93b4436b49ba8ed77eb3d35e8d945de2db148a9d069b4c3357ca3144ea9e6e92c874e043581a36aa8e8a5f117a3e29d34b1643034a57ea12015d086060b06cb3592d35472ea2d78bbee062987f4f5d7a8ba0f65258988c16298193b24aeff)
(br 70
(pk 8 28 0xcb2eaf40f2f414b2ef5072ebd467690c4c051a8ad5426f464ead65e65afa8f297a1614709ad2cfea73ccf24b2b80e509c0f5889417ae79818a66b44f499fc52255099609fbb5173c85a9d4675e20a2bd3382cae7481ecbdb3a6d36b2f2894a67f0099d4e2b25a2a0818af460589cca8bae8cf3a321969733094d466526574ebfc236f72d6222f153aa109d9465cc53695191669345384ba26e5d9915fc29b9af52d4e4622c5cea4b545a3c7532c67cc8386e265efe97a96c14d5138bc07ae82d9905ed0277bb6420cf14d21b5eb865b708f3b535f4a12ddd1acb7e8c8d2ca2b197d2fd29614847b4cd0b3a175e597699c1632fa5cc24f7a0a3b6281ef7133cf3a9d4c294547c9)
(br 60
(pk 8 26 0x2cb2dae6d119f75cafa4566d53448fb29c8648f2ffe48f647127cd8803b5157ed57fe7fb7757328dd7db4bcba29088ea382c56dad7aacf4a72e8158a25ffb2c94f1d4528253349fe57f505d8aa72fb2c86d6b1931708604dbd62bf2ba0a0e08fb5f60697fc82cff29947011967a0b5fa6a9e2ec5c25a7b2d7eca5d79ebde8f24f3d8fb652f0d353fcbb7a4248e79baa145db31d54c16284a1cb7aa72f9fb2408ff498b931b55e8c4b20ed133520426ea497f9af462718504967deb2ea24ff5889a8c298a466b8984e437fef2bd32c04968beeb14903)
(br 30
(br 106
(pk 5 13 0x3d94c7c94ea6f39ae8713dfec2cb39c8c129be24438139e59)
(br 105
(pk 7 24 0x8acf36828c25e7e45239b9d0cba41d510584a25938d5b14f307bd35b3fd4c1db8cf259440f79f398c9d283a847b36c54849f3a59858af967302416e2c26de95d8733f372c8092903cff26f9b9ef4ffadd46b5119e4bd71b150b2cb2a3279fe5ec2436b7a6d9ae204a84b27fa8d6a4cdd028ed26e581e5dd4996df4a24289644d5cd4b993cffbd11a8da4dda7)
(pk 9 28 0x18596f312d3f5cb2fad5b88c328a852940f38f716a9ce4dd14854ce7937411148c9f464f4d4ce934867f9a49314d7f31446f533fa9c866905bca25c5d2b3773158ff949af2108de7969d128fb45a341dd0ade69a28f775d3a827ba5d08b26b9973a0a8c26dfb93a4ebbf4566914a1521218a7e6a712a0917a308ecc6bd72f35dffba4f53b51626eb934e7232dc9d5a69269832724d77f996bf5927b1e915e92cf08fdd6c1a8cf488fa27393cae5d44a127f7905a75b79fe8a1cec66847d135c985b8d37642827b02de49eaf22eea245295aa2d7ea3da37409c612f29aa25173fc8bfd6b6a74579e0a28af3d71b52602db537a2464a165b1efcf17790c9753c8488dfe5fc9b9ce135de211ea90902fdda4bfda6b9d0da2efa9469b4a5bba14dbaa529129e0127a9b9382cdbc4db568f2137ddb0ed52e8a509078fb67b376a82c4dcc8ada0bc221ac51af4c9bd)))
(pk 8 20 0x2488cff424c26b92828bce79944022992fcb28a6cb25cd3f9cf66c2659849b6627ceaf231879cf7cb031ad960780c96f3fceae010bd70bcd7432989ea18a2301e06c265b3415d0479665cd05b0846eaa126f9937292d06fcc245cad6cba31957ac5a4812794cf6cdc8bc514c990c19e7acbce5eed103cd251dd504267534a368cb30b797335c75730af95ad3c258d24a1924467513fde697e161301ef3974f4a4c553425059f62130532634169a69da1a6127a4468241679d)))))
(br 222
(br 220
(br 143
(pk 8 33 0x1ac99cb69427ad0853311dea14c680d0717acd8f4590858f4467dfd60152115bf57b9e1fea84f9cfed70d53dacb3c33aea66d7a8bc472957a7203b5cfbe7a40659431c94db50701daad75a52f429cf1ed173fa145e83b4c46239c80ed729caa414b9653fb09749380ea10dd1a50a1af6fc2cebd381bd0925afaa43018b3fa5d6782686fb1fdaae4432f1f77a2cdf9af6f99a74635b4ef44664e7541dba73c5dc6f751c1)
(pk 9 30 0x15c7f0139dfa32ba73b94f3a8cfc60782cd6bd71a9cbe431f81e7f8cbcd09013cf9d665dca65bd9ee5d1749b2acc4e14c4bf279436797c8cfba9fe8d51cd7145fca8b9743b9953a78fe485efea2b54d57558c92f68d7bac40a2e4de7049a1192784ef3fe57b588a2fb5704dd0c57bf2fc2ccafd5d6b17d7afbe71e7f53ed1ca6818ff654da3124ba9fa650b5f93d21b97d7ed32181e5d5ecb37a4b3a88e033f8e6a68b91467425334292d357a458da13d21b8a6e7b17d26d5e94cdd94a8571eb13c040f79f2fbf55681a9a0371a128be9c910ca6d64b69fa8b1da4f824558bfc285a76a6a3426e3d82d3324ed6853d21bbd486d54125964fc1a5bab3ac02bff55af3e84b8c377239d1ce88cd625919424b8a32ce94ef4594312d69475d36b9b44dc09ba9a86422ca6b2c11c92efc6bd0d1e1))
(br 234
(pk 9 35 0xf273b528b9d53d04d73b9278c57d342464d302376cf58ce89ea15d33d040c3aa4a7f2715ccaeaf3e627bca765c1a94dfcd30eb171952d18a7666ba4bdd478452a49cfae7e454cd82a4b6dd0dc6f3fe7a57b953a9ad56e80864c5327484a5091ef8f5a1382dbcdd145962ce38e4ba937054ce84e72fbf50696c5d0bd7b9537dcb12397a512c44d427527a8b9ea30572413cb7a291915d9fee99eb36f285637a13751f6ffe297b9f071a4be016bbdf52497dac939f17163bb4e197c97498c9c7b74470bfd45fec39ff60553df942ffb41369a6a49fd3c06e30dd2ef55989e83bca9daa1bb8d2e61d7537f883652746bcaa1bd60562d7e6d26732f0cb28a0ae48983fc8fc13bd0267bccf75d8b8cf92ea49d71af2e136c11d74cf3137f80d0c73a980b559566a1148bd46466984ee9e7ba9e6f22f69966f42c932ea76093a7e67a9a8cb30668728eb216788ebf298bf685e6582a73fedd5377fe5306fbddbcd7a63da8fa20d59e5ef19df3f89a9c0728642465f802dd9affd7fe6e3278bc7b1939d4c9ad68eec59a4caba73ab8d6819e61a918afa6a3d7cb)
(br 52
(br 143
(pk 8 20 0x1b4990cb2851286f7b95d4df58ee17a12f7146084b1a1bc0ccaba6b7fe1096674a6bfbd0fbbdcf22e7e509adcfa42463cf288cff943ba5ebbe8511c8f09c95382137a9ba8ca63df18aa912ede8b94b74dc64d53b84bc6037fec5841d4c4dfffbdf93c27942349cf175a4f75751eb8bd32c1d6736b9af3cc9dffb8d0733e422cb3dff14f749b4ef32fcbae779d999e2cce9f837f98bd7ed64eccd0ccf47b9)
(pk 9 30 0x51792192c0d490a29a8a4b1dce59ea2e7f29bc9e4a6799afa51a4b4ba2a2f24d21ab164990fc1a9eaf09ea512bd4863f3f89a4873f256069fea35989c93c61349399cbcfa8d95750904e4810cf347703c64096aa122f2f865bd6ad894d072f73cd55392c7fff9ce5260e2a2e50f196226f248a4dcabac0a3ee087ec997bea5b485c6b34533cfbeae3efae8bf045d3b9317aae23a12a32992755a400f3c94567812a3afc2795d7689e0cfadf48bf3c64b57273d2d50dd5cdae6977391b09bd2fbd4b24583940d03cd6a6429ac67a17a88e3f3fa297cbd4336f2fda6dfc65939b3c4f720107be9921ddd150ba97a509b7dec92fa159e7fcb2966d2f4a592e303cfe9736baa2e83a0964e49e8536a99427f211cbfd473a490311934fd12cd64a3fe745c8c8df2c0a2b165c865a58b09d7e22f3574751fa787e730411cd27a4e535ce9ac0292bf73bff761d0685ea534cf69145247d1e1))
(pk 9 26 0x35b74b35f493cdec9aa6fd5189abbc9fca68cfa6974c1ce8d6a6256792c6649e5ef3514ba62fb0636a7be8ad3109264202f581162e7926951cbabf8b85fd7a3307fa9e519c9afadfb84c19d5969c3aeba74876a8091e2951b2a49186f485a664e12b3e128b9d43573c6f2d29c793d179df5f94dc898a5d701c061bd077521105c89a18218bac99e8fcb196bd94a61039d75d626bee88d4e47f1837bdcfb51b76c5954e90ed22ebd873af9ea341745215383fcb14bcc6f4145d66a373ba8b39b87537c1ccfa133c6df960f435274ef42a71ed3564e1ce5a0e1ab5a3ca3654e98f4119285078b8ac52cd45135f9c35731174f0eeeb6260d6271e83ed35d8358835db1464e6d1d5172d15fa8d7b376cd8704316854e37936b9627b1272f4c461edc943b791fc61a534c5d1189a6bf47552b2eb9cfb79ad93915afe606fd6b2e472521ec9e64e83a43049094b46396b22b5a753c86bf51b773c1fee9d5969c3754b14b2cfb102cba10a9d211ebbb276e3d))))
(br 214
(br 143
(pk 8 27 0x5a9b7c857a67c1c72075fa3404decc198773b748f144c1a09f66a663ba422f3eb88fbc58a49d3ac6a09afd76f5f8e40ce39b8064c73071ea2d9c76f1cb2774b7ab23cf5a0e32782e8b1eaf616ca6298b3122520dcee47252a0ee9a947907b3519bc6b257f02be5cf491bdee47b92794dc406233aba22f484fb4e3ab3ca68391e252ea8d355980d12bd7ee98d6bdcf1fade0ae52e5429e920bea7564b7a9c595323d247e7f5180f2e30a9a5d835793d9e320c91dec239a577926c240324eab48e4477e738238f7d66079069710bca9b6f67fb8aef34bb8a34d267bddad8b5ec5173f9ca00cae10afd3706a8b9d7a535bda601d1eb8e77b8840473884ae9d14b4cbaf2233d2a649c3735c94fe289af0753a8d05d29d48fe3)
(pk 9 33 0x1ef8b34c4c0bc9ced5927a5c397eea490b1667492032920d947a57446899a58b3ad181a1382dee57792ea4859fd773ebdb8ccfe953ad31164babff059eea55334e68e74494a5a9a40d3a9ae47541802bde79ce50a575b3274bb2ee638c79975ff8420f519ff3d25fd7e2a74d1dc835bc0a4b25d74aa6ffdb7f14bb3d076b89536f434b9dc7ac065d4e80715a7047334a8e9a81a7fbbb32d9f6cf4513fa9d7e3f0f757139924f138813f54cffcf3faba234648f7bc9455e9779cf20132be738d3fb3467acb28de7f3388e47ac57a8a751d5ce8d3f9ceb4d4bbbb9d2f4d6e4babdb4cb7c1268c9e7426af460848d0ca379d4dd28217a4f7dbc5241b29960904ebdd8bf59cf0dee70ccd47efd39659d34c4dae33466bd38b69e148945243a9b4c3ffac8c2734bc82db7bff0cba93c6b64b2974f4eb8bc7fd50dc35292a6d30695516e94debdb6fbd0a5271c75cfcdd82c7a0b6070054d2410feb5cba6a9fafc01eb62d04d7d293d7ae229726bcab201a2a434629965151e047d77fd6f59e1))
(br 248
(pk 0 0 0x0)
(br 190
(br 52
(br 217
(pk 8 25 0x24e6b65a99c48cbe431f76f14f5c4ba9b914fff32d24943df6ecab4a4b16be789ed672234b2ad27c13cdc49682ab4e5fe6b89a48a486d63d39673528a63e92a2b593a4683846121b055b0e2f45cbe297fe0b2754c4d0967c9da9be596c5bb0ecdc0f2c859f30479db072490f89fe10983e49784f7349904f69dc8259258b314573a22ed6590499e79cff2915d07cf36f993afa5044d1223493f55dce733fccb322bfbb592cbc69727933f2de626924333d2ce67fafb5cd6f744b9d3c133685b9f42496fa5eec593c6d73e824b05a1334beffd9ed728e5)
(pk 9 37 0x77c86afda692fb2c5ea6e839e929a2e59329155c05ade607a24650760ae70a612430a2baf715c993abf9517229c73a3b8c99575fa0cedefd4521c245be0e272769c5c9e96b8033406478bcaefd1941d9ba742f6bbcede7392e584aca9d46ac5169b9352cff117da722e932fb2c9dd617e525a793af30b368e5ffa79cd96f7136ba99bc58ed458205fcf968a4b2754c8c2cc96b09d660b6580c965d6b895049d23c23d23584e5db12182cdbc4a5ca0311bccd796c2654f042e88decddffb920fae41a6e21305fe1fabfee2898409753a4ef93f53db54cc2da977e5fb69fe92d72fcb1dacbcafdcf09d3bfb5072bacf28f7d4b646a98bc1a83c5372745bb2c8efa95ae3946d370cb69289ef49b5aeffd1a85129e9cb0865f0581a3df299cb8b5c420841e6d13a132bd252f18f334dd72e60dea6f3717f892a615e5c2716d2184160ed77fe964d714babd95ce01f3231875984cb576d4e9acbf2b8846967f8b31609ac86cb3d2fad456ba0efdcfd5))
(br 234
(pk 9 26 0x9e9a514a19418b9957cca109274e8dfe4838759976604325ce570188c37afc4796fa14b05071be5c37eb92e5334f2ca427c56bb09f465294ec135947052c7ff0fb976f1ac8b2566265d6aa9a42a113aa6237d6dfc4576a9245e07f3a29e7291574cb7e4965e21781ea78eeff38c296be5a96c8fcc954877b1cf10913cbfcacceb4ae6502d32433a7320d850c45f2d559b2ca5aa4bf4affd0760acf6b05e53695814b182cf492697e90eaf278093b057c2eb2cbf4c5d794900d9a183bd08dedddc59e94c34c1eba2b19d49105ca7ecd38f849e574f35e06926249f8320bcb4fdc1bf4cb13f7590d424197be53f241ab8ae139a604bed51750665f917d3def170de8a82bf6b425ee02645705e02ae430597c0fca4f3cc4e3ee4975173ef8ae832617e6ac53371178ad81435035ee0bd5c9f3ed)
(pk 8 25 0x8382cb2cb34a2e7f8c8ae290346437f975ac2d5db34270429a5922304f77f30083c58c1031a77f9e8053301a1504b275a6d8aba1270f979becbf01d732d3c6ef8427cd285905cc820f1d693e6696798aefd73a84cabbb46403a6d76b598e2219273613cf2cbdd372669665818267446527680c42d6d301dae27a5a42849bcdbc8cbc263097e9b89644f92792b0d3ae64e3231278dae7e9193cb2bea60ddad17195fe79e507056f94d41c833d6bdc5330083cf2ab7282cbe39b7720c0f57a9ed194bde60865e53759ad250a3794f2c82cb592852c799aa2e7fa0a2bf40d059a5a69e2fd625773bff3d64ed2c6f658b981e41d7493c40601f2cff4542a1904e353230ac46fdcf9d)))
(pk 8 29 0xb509ecebd4fb05324857da694c5b4bafc9085b148954b6e2bd9bcc5f3acb68b2077534e2e27b1492ffa9c5917dad95c53c5ed529a07c911b4dee177519cc5b44b9c56cfb11b6c46f53b4ca5ffc8a01d3a89ff8d4d3dd248ffe9a0e014ebc61d593a2e231276ac4cbe65724ae84ef501996cf230adcc77725834f16324e7149335846791d19946a45c5e8a4b012ca9c57a62dd08bada2759e973ba9bb7490d3a96dff8050845a56ba1267d113d8a6ae6e1dcde36a850955a7a40f39ceb2b3ec4092c4aca15d4d73c91164f189b94fe839743baca5d628abff7d482579b8b9f2d4e37b54eab13fb77614257ef729962fa7338a5b9))))))
(br 78
(br 171
(pk 7 21 0x1c62fb4a8e9d178139bff0a256777173f7062fc249d418094385e159b337a77ae8260441cfdbd4903de3200feee856548ff7077c9bdc18de43abcbd02894cdc76277bdce70d1f7bd8abd84fe738f54b147a664b51d7ea35babc54af6ea21c1)
(br 206
(pk 8 24 0xf3c5898f64c08c853e79a01a8a2fae34e0ccbaf2f5355e54344e7627ec49c674cb750be140993cd1212afaeb303cea3289159fdfe28d0ae2cdc7701d7842fef4a34dd717acc8c7779f32dd443a78bb14531a20e46b1822ebcc0f05833d6848cb2c874e8c3a6f8cc21a2e6965997c5e2afd2bbcd0c4125bf4a60b1917708121c8246af4d909f3ecb26c532637a2a35848606712a013efcc2eaba794711bafb8ba73738d27a51a9a739af173ff54ba4b39d0d3c4f6b719d13cc853bd25c48013ff5d3cd28497dee2a6b994d750bc399329a12e25d6eeb8ca75126ba6bac84034d84fdc8746975378cd679eb8bd3a339612727c5275d70c9)
(br 76
(pk 6 19 0x1aba972b20380505ce1b8d6211996712dfac5bdf42991dfde9bb1092c33ff85f022893e084e29251e754ea8d7b)
(pk 9 39 0x56156a4be8d32fddc7fa4342407ae9fa4a4b2770937ce3905fcb232e8a2e7598232d3a41d4b95285e17c145c68a0e294dacc8673ebbbb731c585afa921bcdfe41259e69bfa4eeaafc169b739753ef51423c9d73e592c8361c1873b588e756a97b3bb7e0c47cb9a9432f52ddd9b5306688e37a21454f398e76a5aa9d193aedeeec076ea9c175b8534edeac97a963d6853bd659cb5c420992bd8e18545f3ba866fd3a5d4d258ad6472e61fa947385d1146eb2108f8c4ba6e3afba29870d4b9c137a74bcd463f41453a9b55ed517ffb1e80f39d0912e464f60530eb75ecc861e757ee3125fa61c0ee4da35c80c47fa7eeb87eba84ac534ea14cc399647ce5ef0ede6170d6430f4dc75b7c18ea23391d5966b44673215bc2a9d1648c0ab8a999c7ef36bb9019d46fdbd8b42564ff39ef61bf0adc1ae41b94dfd6a88f6fa71660ee8b7441708ec7061be9b80eda9248d756052de6889e5edd4e1a3c79dec73feeb936124790e29a79d4127388d69730461659a75c65e0ff507dcfd26daeb7a0de8217bc51a9d7ffc079ffe1a33d8ae417ffce58aeb8c0f799346f738a958eab78a7fa41a30eab3963de0d093))))
(br 70
(br 206
(br 178
(br 190
(pk 7 22 0x7ea35362927da53fdb79d1288a93f46afe9764a2b16f7d73f624ae5372b0a7ef7eb13f674019a7eb2c2133825e7cf3127fa34ae2b1958a77289b7ef45ee329d3be108a45704029a465376ba2ac451e71fad7ed2a1d17)
(pk 9 28 0xa4d69ee14fddd105d9657fd6b1ee062f432f8af942714fc8098b93469adb4caa52f92c5235fcfc9fcff6101cd3dc4ca645e6ac596e77514d941b933fb0b5b55b497ea3aa68a64d0e27ab151958baf74dbcc75cb70ec20b8a69392c4ad5469fdac17c48d01b59af85aaa3659feda731595cc84ca3578907fc854a07b590e734dbdfca1416178a55c9a816f7c2d85df733818ff4d4ad127bc5c1dff56e8bc526e8b196df04652f14c524c5ff57b804875d28c8e73d888919798160c3b9a21a3cf364294c5f7e35a45ec42dcd1d4533ac5e9c537f231ea29535180c272b9757e9a7f17ff486daf2d79d3c806349909b3b695c968d79f4dfe9e7ce32deaf78490e68a21973a34befa4ff010f4270ca354e4b745ae296d4ddb9cf173c80ce82987a3339b5a1416264b79f7b9ce464e9442775229cdadfa79fd2323de50c2a6d60b132ba8e03d57380eca4b0cf45150e6ab2958cb35ce73015d11e9346ef3e078ad39898a92d54e2fa68bc9a05f48a403c4fe9bfd26ba9fb3a2287b814d7455d18755ad14eacb53c69a2389901d414e6ca0b6b424b52352c51134515c4c9))
(br 172
(pk 8 26 0x298bb94237293713a8e3fbee65e72c5ce0317da322e8eaf2e7dacb24fd25a775c5d197f89beef27d3ae19accaeb778f424d173bdc68b7174585bfd3cba934a24d8b80f5ceeacb2465cc07bf41e8c84292a6ed33bb8bb5ef40139bbbd35ebf4ff893dc02e6ca32727755991962755eb9dae87195d5ae5d5ea2e11a4846a69be735c939951847049a750a68cbba651bf624bd43e1)
(br 125
(pk 5 12 0x9797e742c22fc1c75739a289410c949473bad36a7)
(br 76
(pk 5 13 0x924d8249ca2b58a08a3b4162fb9bbbf20153019fe65d3)
(pk 9 28 0x6d05bcb754fa679c945c9b073d63447192fdb44276b2e4897c51734e09368c93ee49f319d622e295d487159742d8a5a3d37bd889b054657739fe5d25a6de632f765c2acc753c874abed53709c4a9b46a0ea715d0c65bad99fea52483c670326cba036b6a979fa2d9666df25745cff0188e5df33cdb7884b0a34f5d1930a203ccbbb99401fcf2d85e7cce0939c25e3c2ee15cd8561e9a4ff213a64d024ff530bef74eb55a65ea146bccb19a69ad465170736f1349ff046886755a3382d3b976bc79e61e943c4067f9b52d0912f3d614685e9d01eb39cb0e733ce9bdcb53ce0cd21a309419a739b7cd299a5366d3b51daa1afd6a0b9a7ba82091cf8326cc1a67b5c4d27fade01e1216c68b024a9fd02113fd1faf25e9bac862a45158a0ed4a1c087594d09327bbcc92098bbbbbd00eb53fd45dccfeb32fd37dd471cf9c272ce6cae3f403d6a724f7598bcae674d80dab967959ae8e668b19edc0226d562c522ff332e7433b98074d3ae709c1e7959e517e165779b2ba935a639d9a58e7031241ef7f31772b082d369d25f104c04eab704a6cd2025f65f8595daa13974cbca7f9864ac50e6b24e5990e6061efeba3d7)))))
(pk 9 34 0xd5fdbaa8c5679c18f351c28ad093f7ef6e05d2db43ac90b28db666024a175d6162c182f6e465d01bca6d4e177533f675539c80d073dd0e68b1d43f725815a958a9cc38420341ce58b909a21a4ca8edaf30cd8b5f83d2b9fff69ad4bc9ccc9d07518a2ea2b05f76024064d4bd314d24171495cd27f4d793ac49625b91c5226f450ba80a21e0b5c6ec9d36a99fb3f6a63a769439473e726a5824c59ad1186e5d4d6bf33cf88660e6988513b7b549b14f6f4d0b9090991abbe53342b59e42c79733a6aabbdd34462f8bcba6d41c968505dc6749dd49ffa62b8088484a1c978901783842645ec988defcf0514a6e02906fc1b7adecbb5cfbb84626d362de67f96ba916ad30841e39cb41dae730b66ffd2424160de4a6413ce0c0641e76b8946f1f535468adaea6d54ec8443a0ea430ededb0907a2890e10b52b1658ae69b479fd5bc06cb39a12bf8905cd4a08a2c73016f4fd8aa3776b71a8388a4f4acd074689536976ba687da9fed13b78a5a6ebf6a86fc216ff6f58f489014fdcb589fa173f7467efa51873f6ea82a73d9ff))
(br 62
(br 190
(pk 9 25 0xd53566cac5e25508deef79a8e57f20b09d34d50ac1050bfeac7f6015a945508de45fbd9ec93f75c58b3c2b25fef5536bd82ee95c874abbc9dbc92197aa927257e74c035e6533f5cf9494d20d74322b3cdecf2e609a669ae86bcdf24b6b60a7d17b390cbe9b717ede672197989c177e77a2e41918f32b20bce581ed320ac5b7decd62d867fedfb54ba28a9942967eb99fb1386432e73477fee10572446d3399533ccf8b91732920f4e37b4541438199e34ce412cddae83c8542b13fcc180960dca0e0bec5b536fa12b0afcf62d8526e5fd31d299d332b4f1a2e233de0adcc112192b1243b7a084f04a0e9a846fbd8cf38637b8bf7d2a08f651117af23090bbd8bcf49b81e5fd3391bc46d757a080a07f99c56b895b93e9a7abdbb8cb5ce60797c815244634453fd87a1a5d2cf6bbbcbe49bc1cb5152078c83dfd19e6bb921b6a2f21508de839d)
(pk 9 33 0x352275e6424b699ff3f62545d3cfdf99d402b941c15721735f78de3aafc4b23d085e11ca68c7d0e4fe569b04defdac7ea6a379a6b6abddea11a23d9d46fb13c94775438838bf4cb1fdfa865bb8eb5e2354d62250b1753207a8ebf0b6d3d541d37962b39819753b9cc56cf2a2990e7efcd840c7f9a7ed748c1d5fbfdee8a66b73ffa603589757b8a14c2edbcfd8ac02a667fddf3a03ba209f9e7716c45f8ac5de03294e3dffc859ba66e8b6f3bc4a6a12f3b17724ea58d3e639db8e4fd8719dfd8fdb52ed6521700a7efbc2738693758866737519faada0ba38ef3bc51832ba1144752c73d061aca73d1454ac535a5b0eb5e0ccc9142f298a5627f93577d9e8775f3fce82d4e9e22c510094f2b13e8f7b4d0d479714bac456679d508a2d4894961388b51d349ea7d31d50e4eabd74b137c9))
(br 76
(pk 5 15 0x1fe0268eda86be4d24d5f17a6cb3940682af84af651d0653)
(br 50
(pk 7 18 0x73c11489484a5909da40a2ea98ba8720f9f2f2ebdc6f79f2995d3a233fc55cf350848307a4873c5933d9c84c11c952da0f4cf0b884ed4e83da11e93790506c2f3e10beb7f410f3c4aab5ac81612e733c422883d26acac483a8b)
(br 141
(pk 8 26 0x3f403ff4ee5d156a45d006d69ee02af2e83c5ff237afd07f4542629e701f961236b351cb060487a6543921778a3342ee41593c7c5c7ef9cb34e5c381e39cf5e7cce3ec0394217ff2484df88ccaba652eafc52873cbf79c1bdc88c0ccf425624387a0985ef621c5dcef827e9ae437a930cffa10ff498bf3d666df2e24bedf41ec84e78b97b4101317590666567412c9f68b95cb3f4090ba13b53e454ae4279c2101e875ed072673c5dffb02b6f5fed)
(pk 9 40 0x36cef7a6ce5aa41e9fb5e7d79f2f88deece3fd063f72c270b6fdb0974062b5ce097fa03d379f09c4cbef7274a2068be39ffdf25d0fda3c24ba04a3bf79fbce4462fbfced2b9909aee49b87a7ba0e69fa210cf0915a23699cdb456217743a2ebd8da8f2fa8d4292ce70957a85e7e75140f0595c57f53632d66fc84bfc73c5f5ae760517b3fcae2bfa4de3c9d2888cbdcd484fb9fa870bb9fa7f8a8fab2832c5adfb4da0e8af3e2373f78b241c5c1772129bfd5d823f7683f68e199fad3b612d712d7cff28fce7eea9153de7aac9b43d0bbbc79cc2121c5941e5025cbd71dd052120d9f52db68bc790efad386dbd1720fff1a90a924a99cc249d4185e68b1a24b398e60883109ae837bfd1dffa0b8957bda77855060f4da97c874d4513fce6866af11062ee8bac73c2eb38c2db3aa3acdce8b9950ed34d5ef34597eabaf62c9c9cffaef146089b094d41997d4771419d2e83d17b73e714ce62e4ebf74c4b01bfa59cbe419e121397dcdc584336990e42608eea3807bb83d3771058b85dc34eeeda91742433e049d01b02afdb44c2721c5688da65751dce5f657907a73c5c1e09))))))))))
(br 110
(br 171
(br 120
(br 109
(pk 8 27 0x27983ef3386673bd1d9d68fd34a0b5995cad945ec4a76bdee020ae754c6880ba25073275a9f4053a6de0bbc1e53073a2537a423b306176d1bd05bdef9c785fd4983cb878170aef54dc047efad2fa248f0d50f53d1cbd1970f53e0d4b6c20b6eeb301014c1d18a91b2c6286a54765ffe246884bdec31ff9bd075894c7e8aa3b2c10ac87b876e2fbdc0407d1ccddcf93c7be5db0be6f0130e57d190f70ccb510175b4ea48d867cae68ab775112be27af536570dd4e6195bdd9470c6f75dd229eeeabd65410cccef29a93ca602dd439150f51c5717)
(br 106
(pk 8 28 0x71a7429674961723d9b87762f53fbe19df87a2e16fe97749da8b3f7ecfeb02380abbcab64b59c3d840f024cfee4d65a99fa1b7361eadeb4b94cb78d159bdc0f0b61370b32a436e578f723f5c3ddd9cde5175ed4715e8d3e27c0b4bef20e90899f1acfb2d6762379c33be255f91ee3cf2ca43e7789c64d5ee1e4dfd45dee04c90e36705cd36e2e04b74040f4387dc84996204816b74956c371293f2121dfb1427cd9019d21e1ebdbf4ef8a9e2b817c1f2e0a26024f65967344fb08fd5b4d27859ae49079d052770f2431427d2d3a0b45e2c3)
(pk 9 35 0xd3babd34e7e6a5d9cc0f6054558ab62896f2c38a8889365b5bd65dc08ee6f1ff97bb20586530df056a2ff7618712351960a6b26e0ecdee19137b02d75c4e56599ddda7597749baf70f09f3b29ed8ca5be243515228b6ca6bdb6f6ca085b6a4bd8a092285aac3c48d82ece6aea77955ad54da4811dc333e93e67295b6655fa6c1658a29d2c3cbf05ac4e6690335e3d7c2d40a9a6a20eef61a1e5303c335890f646185d816c94b5b58836d929594de07a6ada23b99c332fb6e778cfa4618da1ed939a6c9f7babc9e2a5ff9366a67449e46a45dba380125dc161cd3271ddddb6f29b6dee9b65dc54af670d0f0d93d5ffa3291334ae45d961b372deb13ff6cc3d7b7e90f4eedee80536ca59cd6ca1c0143a1e9d8b887b6f5e97b8939b284e13571dc5e99e24a6dd7e9bbb69fe5ee9b05b6436567793a7ecd6ee3f6f48f3ecbdbdacc7ea62983c87930ad81e25258fc5ebf4f2b138d69ee2a39d95c32d9e6d793e04e564fc5fcb283b93ee33c1450db670626a6a068c89b7)))
(br 135
(br 112
(pk 9 28 0x753b306d98ae21be0b094af86c7af50b626b3e8bb06b70df6211ec30144f77fff0a57ab891eabffc091053a4e1a2e77d67d6edd0dec3e957641fd91437108e6e3545b66ce545c877b91e7fe658322b8f0473beb3e1096f744a57a8bc2daef742ee09d877e64565751e6bbb105629c345d3c2081d7601d87fbef36c83fb20f7bfe77deb6f3bcca0125837571d80e4715bd1832bf31b2cf3a58ed9e602a63f2aa4a53ed569d27a6bfb1051af321cedc4c7a2e26ea1074137aad7a9d4b53708e765d8053fefdb0ce2ab1dfbac300ab3e023ec0e7f7b8fb748e94f84aefbf630e0e0a496c42552af670c9d47af413cdf96362eb0bd5b0108e54267e15b70aff63c97c10ee6a7ec3f8af37abfe0348b949fd913e772c15711fbdde5ba755beb469fb9b3f64cd62120de96fb794d7bfd)
(br 123
(pk 7 20 0xeefb877ec47178fcbec351cae33f95ec79619e40e01dd4fdfbd9b2b5224ae51d43bec37d9c35eedc8a5abf671e5bd7ac0aec3a1e3606db2a3b2cbe2baabd89f950e01d0f6caf64f7953e0c53f93547ecdde45e253335186718c9dd591b1713)
(br 117
(pk 8 29 0x6ef558ade9daa5bdb79f47e16cbb176ab40e6a8dd6f561dfe9aaef8768f6e8eb4e9755b78fe1ea605f03cd276d53761ba980d5a348f7ec863791c4ae22c4ecbc2fca61883962829ec4acef039dadca71dc3c4ae2299f7fadd450b10daa4c30f55fb84ca3cc1a738934804d4928fdba47a676afe912a6cf47771a64d579d5807e59a9474d595eae27ec8e024d4c85b7e9d8f7fda0b3d710d9faf723b053e9fb56c203d1a690add556d4c7f832a610cea808bca601b10af6cb1828b17)
(br 97
(pk 7 29 0xbb4eb59be28fcf49f6b105837fd2759c67d57b95b2ed4cd6dbcffa9c173d2ef7ebf6b1352c343d5cadac7d4239df7a9f6a729ac50f7b9c3de81cd52506e1bd0f9dc24ea7cd04ebe5ec2ed9cef0b2980ef716bb2572c6ac5871b9a3e95327bf4e607aad7ce1c0f27af6733382dd4d4cd4b18d3b083aedee255eb2c9f35fafdf2f55cbe07a2e3304d5264e9521dc45eb7)
(br 185
(pk 0 0 0x0)
(br 113
(pk 8 28 0x1b9f452694ef97d209ed92b791f88babd615b98d66b23b5497ad958fcbe5504f334567d2edaa5f13dad78f2d4512a829ad9d4865b89bd8550e399ad410cdaa9a34ea46cad8c3199cda9c149d1a96ee769a3997f67593b9b8e9c15e3c9b0f30c2b4d66e2f30c35ab0ad0e0d3647367ca4106e6b407413eb05467d566703c3617e6e619da69ccfd92c65b66eca6197d5683e48b5efdc159d65b714a3f0daf6164eadc0d9cc1a3b896c35bbeb4be43aac4bac1b2a0b752b615956bd06b54eabd8eb94fd9d5cc670ad940d5ee77e92dcf72bd4eb178249d1d4ede660d7addcbf342b0b398160f1795c5fca438e6366bb72ade7df8c87887c4a424f77ac4075be55ecbb0d837692f437ab2f6ae0d9521c4b146bfd97b3a9a06a2add05b27505bde2e5e93)
(pk 8 26 0x224adaf4cea859da90cea6ef5b0667ecb6714ec4d519cff87045a99f4ea19e7b56258fdadc39aa56d95eb52871d46c53f710df600e87a990f32cf57c3b3e9f69e08b53572b7947ed565292c1beb3e9d55108e873b0bf62dbe1e77d7a299f53c5f7d8672f901a0a6f754997a4b1f82c9ef711e9955b0c671d6e51f6be23bdcae4f128fe280bfdc26b1c3eb19e6afa6187f14d92990daadb2b4fb0fc1a19d4ff49a97ace06fd251eb633a7bbc7d245a3cd5de6bddcae339593cbd7abf5f4670690c15b3a1f62521f8d864ce4f0de510f23f87759d)))))))
(br 165
(pk 9 37 0x358ff2b54c367a8d7be5acdea7e928beb3bf3c90eab70eeaa38160d56c3ad4d40d0dd56b37db3d56d8345cf4a2a349ec0afd875afd9ff3d2ef0dcef814559a1f7e7194868af86b02019ab876d156f2bf4be43aacda527a2fe465f2fd958fb3f3f595d55c6b60fca5c3321bf665b31299daaa50ad4728efd8aa746a1e971c796bea61ae1e05fba309e68bc5445bf26a04868d1bcd52ae24d4503cfd02e2fdb0cbf29c3c15cbca599795ba3056c33f9b05ec1b775ed1755b8721cea257ec0457cf98e3896c8952e4741599e903ceae3e41621f95c7fb01ec1504bd6efa4adc5c8731e13a6c335ece64f0d81bb581f95f4b871786be977ec3331ebd86d1739ab966737b81e19ab67a5172795d36bd86c5f9e80f09ce62579ab3c9f81a719c7e54c1b828b2fbdf2b87417d20693d6e8b9cc3331ebd82c270d9162257d5b2a128545f0fa34f8ca04de997154627fec7363cd9bdacc1284ac321fca5d46d6bd89c5782751b2e66cded0715e0b876db89e91f80de2b8ec8669a5294875baf62f978fd040dcaa3157ed3e599d5adeae2022f1fb3a6c293be529c3179d49efd96f3a5b7a0ebf53e7)
(br 195
(br 111
(br 46
(pk 7 18 0xab68e41efc2caf45c6b0b36e0e13d5ce8666bad8169d752ac6e059d5afdd9605686f8154e6c89a30170f0b50b15b3a22ff45d80b9d9a8d7bb958661b598fc474cd472d5faade5364649ae05611bd56ceafd7a37a8c0d1d9b736533f5b1165659fb9354794606acf2d94eace21e6436f71fbca47a8e6a9f)
(pk 9 23 0x432167faa2c50f218586cbb30e74affd13f462af689b467566b1bf00bab10e9d7543d7fb452c77a58eac3071ff065ffda30f016ccd3743ff6195f1d40ac4fda0efd12d869a80ee8b0f1765eb0fc1725809c32954620fae7487959fb8ba6a8f016ea02cb4dac7dc43f5bf73a757eabcc797ce6a38947505df66dea3c3f6897e8651e8c7513fb46b64ed5a2e0227dee9d6de7d21b59fb47bbc2dba5b1570169621bf7dfb00e9625d6d5c471bb9fbef03a088f3794dc2e16d622be596205d4ab9a95eb17e86c0487ac39573512cde239ad4b3a7602dab814ea2e2b2759c4aa3de8b102c21383a6c61e3b25ce95eda3faca4ed6c576533996b6c29f00de8b0f1751cccd52b657b5ce93bb657163474bdfa6b0f3d2ef0dc15a1ed5a6e16d357ea2e023f5eb7563fb163fb7d8af1f763565f21e65bdf19cac8717c8e7ee6a55bbc2d80e37a590f0201b3113c632db7ebf736bd3b53))
(pk 9 27 0xa8d95619fd9fb00eff9daf54dc66c273f866d951b58ab588f7ab34c3dc42b29d4ced4658f386736d905f5ed6b16d89c3b0b936537e88ee705dadffb0e39873b6fdc7e2f5b82cd3d8735d186d7e277ea8eae05e526c0ecadfadd73a994a66bd6cbdf2c0aeb60a2b43723d337f2fc6c16577eb294e745773ba8093e7b86feeaf3ec4ba75f97dd57a0dd33ab13e1bbbe13f664a2b88413953560e17cbbccfecb0575476e317afd866c0bfd0ae27021ba754f8a5e6bd03f380b09c77eb6963abf675aae021def58758adba87541d569651a55fd9b54a3b2e120e553e9b1ff89c0877bd7e9fa7e171fc1743d077e80b2b2c364bcce758639d46ae739ac8efd8ff299d96c22f2998373acf98f5bb55c6d90e7d7bbba8c7fb90e838bc7577c7dde82c5282d9db9d7a2a65469f1ce9f51bf46f3495e2e1909cce0b34810ad8c1))
(br 75
(pk 9 37 0x598082ece271482b9b6229ffe3b98f1a28acae20b0bb15cd30dc51731e4f7e995ec79d653467dbb93c76bda2fb270e531b9d2f90e0784d138ec6675b7b520797c8704e970597d3d950436bdd6d12294d493b564f12a2431f3a3317792942711cbf343303c7195e171d50b5d63282e6a2384ed914cac2bfd4114c6e697c0f4490e4d4f5edf6650ce090de74fa139bbfeaf64d1b14d7cb123a090e199b4a3b81387731fb1df4315a9997cfb34276ac03e5179a6ef593b4735fe803d597da94d48715af6fd0d8090282763ee544a35c44a97af25ca8f247f33ca6fb9c68b82c4d269486e162b71bc8d9299efa5d177d0cc33fa0797c9addc3303c0d15e522f7b0370b1b9d02fdc5305a5526189517f66b11c4def0d1a167d7b86ef219532f8945dfe9b4a3b813cb770ccbe257b80a0a255e555c573cceecc777e566f756cbe58ab97855b516a6c21d8119cabdc537d710a6767d717ef858d553823554d84affd7db6f17f2cd89d06e050f5790e4f2fa9bf7d66238f7748bb9f40100a9b54e93b03e6c9d19f562805ee673eeb13a5f9a4daf7b95d66238bdc57b21d17ab41cd5e6b688ac0f60de5b2d54eaad1dcbf94c1a0d6f2ef54675)
(br 190
(br 111
(br 133
(pk 8 24 0x151403d88ad8db872c38155a15afdddf2856b694117941a09f5485d95ac79fa330672b38ad5e01cef86661a1e2b0da2d5eb2ac1671e571e0ddfe92b547ab144937ca2b03706234ad3e94ad5218a55e32eb38f77e5522ad14e3c61ea5353f4361b8a5946fc19a2878ac0df862b602ce9e06d862b3393fbb0c8661b06cefbe19de9e077e9ae1e192b14abd4c22aed62048ae36053b560c9ea395ecfb23381b5b29b549fbff0c2ed9ca4ad8cc1395997f48e3380ed9605012571708b89cface0270e56983ca45c121bc0745dc3ac50f8a36fd603fa33a9f9)
(pk 8 29 0x599639acca515bf57ccf42cf3fbea392fe18d7e5fa99bf7c99a5bbef70be642fbed33537938f56c96fdf571f60b2fa79acd67dabbf5aacb21acf28ab4ce448cebb06f14095f55f9034675309fd4a1cc78ac335786dfa4f45d96297b91ce32cc23abd5bc9cc9e273f4c313e0295c521383795ee0b6de8ab145ff665bbb4bb54ef8a5fab1356ce6cf29b05b2e11335732aad0398649ccedd5549d2fd05d4dc36ef21df87be9699eb32f9358dccb663ddfafbcb1280901cd66b03c4aac03cd50f0d9d9f0c169e791ef955cda515d0f3b3f6fc366723825bcdf81bac4e3be31ff0c861b8d13388eb16e8942759bc9b4baa3b511cfb7ecd81))
(pk 8 32 0xc823b8d798f70e55a3becce9cdee0b4486c3df64acc3149ad19412b59912c370e7ba788b21d568b9941a8a70f7b32c842b6b404f71b77658d78042c970dca44e6b8d7e89e7789ca89ee6ae0bb5789cc79b4a22cd685741456af6fd01197d21b9d65b38542387655debf219df19718479983679cad5c64766b4e6d5d64cf289c52978082fcca63e8a41b856546c8730d7b3ddc7f594712afd8bea7e611e09eea52c4fd2b1708e2ace298a9a20f7df65e33a08cc531f6d557c102e732cc34f14f08c30bebcd55327999b0ae2af2f86b171294fa1b9bcfb7ec1af298f716a9bd860b94a8b8a91ce7c0a1901d1738f73c11dfeec9e533862246ffdf1786e839c7e978f7191a6483f3a1e7603761f97c309cc79b3ce7d65bf0c987569f))
(pk 8 29 0x412b3601c0f5f1f93c3663c3f6a9900e55860de660dfe185b0be8d7e9f3bc3adef4cca66f3745b21a9e34e700e829f3b13e3b0bb6f0fd6621956ed893618696dd11db7ac42d97c5f1d97807534f9ad4787e238bd4713f957efd4cc061e114ccd93c77b0c2f3b0b6dbd6287afca69f2368eac2f7d148eadb65ce87bd9cd958438be08ef9b6b44fbbe2097d9f26edcfdfdd7ea1e90afc5257ce91e74a560bc5c39a7d173e8ac557eca029d26ecc2c9bf3)))))))
(br 141
(br 143
(br 127
(pk 9 30 0x971c42bfb535e9d69917b77593c45e4d26b2f59e5c15cbb90c90ef3c603aa9989407bea665ba22dea44d5b14cc05ac294cf1be8a62f2950af202439f51e214444a77dff81a87bd4541735fef54e5864bfb81bfdbbc29f17d82edb3882e22b242b0cd70700f7d88cb97a15a988918548e4bb9fd045ea9fb2ec0a3394df4d6c3d738cc36b017b9f7665eb88bc93bff77b5c527312ac4ab4bd74b89fbdb128bdba2915f0a239193dafac6debd99ae71be8a6cf2e0bd6403fecfa97fd1afddfb61df8938a5d67efbe832a6970d9489e693fd5ef73d2f25f7191c3a5eb04086b03c1fd8cdd4dfb11c9453544b244fdaf7bc14ca65cf4a14bc25b338ce1eb8cdc5283b5e5fff1c6999166e1794b5f89acfac33b093eb21cb2c1ac5d874cd059b9c9f4b5bca6607976f52b148eb5aedc852f11686156b71b5d7a4cbd8ac44d73eb066be3b647bff413bcec53970bc0dbd1075d7852e44c2a971dabecc26864dbf56e5eecbcf18e47fdacbd91b75e40e15ede77d89ea4c1581e6a39976bd9a2d7fdf389bfda5c762f09a6675a322fd7a3)
(br 161
(pk 5 21 0x1fb0a479df3fc9e838950f655fbd44dc69994a3f3a9f4d22f4d)
(br 125
(pk 9 27 0x41f54b259e50b6bd195f8ed6edd7ec5e15864af069f89a66ad9404b1b722e70d5661feccb6659debd4e71f9301e02b17aa1eb771137009d55697bf9e8ea027303d5e2b67ace5eaceff58752644597d8faff1075476db1481a750deb7f4e7e2e1c1b3f0cbfc3335582962f54ccf4acdd5569361dc6bc4cd539abc33ab008cbec672bd636626179daf6e77139911ce5e737fe827a533bf2cc7e2f5ec36a0a7d8f0dbb866bf349cdfa3b132b2cdce739b01b36147eeb4d0ef9556b89fd2e1ff39fef247d503c3331e67399077fa6bf5415661b0aead173a87683ac8753b6a9d6a5e1e0b97fac296b4d50f396c0f339cf89e9428b236fd26baaccfd3f326b148bed7c5667a45fe5b6ee277a1580dab17bd52e1b3a856bdcd5ce1dd9b5afcceb517bad0e149babd45cce99bd4332fe2dfa733a44d3437ae1d52e0b7ac7e65ae15f38f7ce626b3b74d9fb1fb5c44e92f8a9179ae08153)
(pk 9 27 0xcf46eca65c85619a4fd928c34bd99620453e32ccbc7e817d3dc0f013e9df5fce295fbc66c4da9a786bc2bf436af022b45cf7ab1494ae2860ed3529819a166a62f0cdc66efc11c5f364bf3c900afdfae327bfc06f34a7ee3b8bd6ee2671526cb9900f0ccd589199730cff718090cd2bf7117a6e5125957fce851290c70f6605c4fa19adcce2f998db2a199a45e8798667011d9f92e017d21e7e1ff1657ba4986435f8bccfe42fcd14f8c87a1dc594775b8aba9fb00f7a8ba242b5614ee854b793aa216f4c9abc4926f0ee1e4d26ead9b28befd94cce7d34a950af74d52f7db4512db14b297d1760d5694b34a63badcce07b8f187645e4b89f8bcca922aeabfd6294a6851fbc8887e73f9d500f19af77127199ad3f7d46acdb3037b36ee3f6b03dc72956c3c43ba93))))
(br 101
(br 127
(pk 8 27 0x260ccaa084d4c6487219864dcefd1920538f2de37b747ef062ee6b3b90ce2fdb0c320d958784dc95ed6fa2c986ce60cd76c397855c3810a2b61d5ea629a1cf7c2647a6c8af58acd4f1e0ccac4c0d195f9c44d4c0547387a333c486b2a6b260bb05fd9de60c9978dddfb2f43cfa5f67191affb1319353de196551068fe262f7233a2e73b21789b5512325943cfad697355cd884fa50c81ac188ed7667d9b9c9c7b74e190e596cbb0ee941d95eb35a82970664d4f6c4317ed77185d67383d2e26027df72149a30e146fd608faca49a04fd91009297b7e6b4310dc8fd91260bc9bec492915a32bf7b94e5c87b5d0acdd7edd23c76b1a37482f727eddea649973cccced4efa1e71851b78ecac0743e9c2a472175c85618a64c32041493a321bdde9)
(pk 8 26 0xf7fdb9c0f0ac8b51bf4aa6a45ca313baaac925789cc9aee76b7f35dfaab1927a433e8274bfed512fa6a0d1d4734b90ff7e4f27ef9d9c618544e5f3ec8649caee47399e49fcbc1581a2be50aab2155dbba8e69519d4337ba1e4c977f80d2489c09255e6bf72199f28e4fc7f9b023eb11727559f44e4288e5f3eff6a39cbf493afc4cff1f81a02161fe6c85d64dbe92e0f0cc7de2c57f242de80d0b1f8ae4d4c058fafdb5c8f43d4ca5f2852181a021357579fc532b8ff590a57296fc57a3217dd9668fda98a7ac9388e15673bdfe2606bdcd2198155d9911cbfe42ed4dad46069fe5e7eba83b2a7be3f05b2f1))
(br 178
(br 59
(br 174
(pk 6 12 0x15c6405e4542a1615ca2be0a3a92afc01c0d2e95489426e4f7582f854ba42d7ce06c0dce757f)
(pk 9 27 0x158cfbabc88d694a681807ac8780656b1d50cb984e269de2cb789655bb591a2426e25294fe4b4bbdd94ae45e6ba8658b2ba6b28ede3cfffd5441d61e76b508af41745c525d88dad12af6ab2cd43540d62971199448a633fa01c100953c58a73427651fbec42ade87b2b5ac4094735810b2492c3d211af95abc1602713f3e8954c27652bbdc07e401bbcceb10db169bb7acfb297c1742a2e02d76b7a9d53543c272611856e2bd38eb0309d942b9a65750ec7a54dc61e0b0eb0f7ea0b294af70195fcdf8fda7299dab2bbc9626f2d61957019536cb7af4443bb1243b78ab5c68bf4ebce0963df531f9d9e91e577832485cae7f17a144ca6e751ff5ec13f904e93a8a8a45b59f06c2e27ac7fc767d60a226d19af201bf9e913230a9d5c62345d351595c32ffbcb9d120b970bdead7652c3af76f0afff25d7a21046767f35ab3e26d610f13d446037fec1976d7620b672e2b12fe6a3c3ffacf49764b81afdc40486b111b7268af22290ceb7b8a9acec0c3bf2c145d859c4980626860980a8b9aedc081b57298aa8ef27f750a615d7dbbdd828ec0290c47abbcf38fe35beed62763de07))
(br 73
(pk 9 27 0x498951c54325644d79cc5e19cd8fe092bcec93057b056bcd7257b025c6a38663236195762c09f540857dc7fbf26c7efd7be5518544103c92ffff013b79066cd6fe2b80a77d8f39fe01152fb050594c2afeea04e565f62c527f8a8d2169aafdfa53f249533ea5b15fdcd2f50cc167f94d83260b7c5b6cce3f2fa1e822b320af882eb1116d5f25eb98bed2a6e1cb12c4c199d59213ca1c92c173386dfac5a99cdea9770e02762dd7e3b349d54ce62f70e270a428997f9d46795ecd20147be977a88e4b3fce61b7ea8dc3adc2773b16fe19c147362c04276530dce9715b87519ff59195e57dbbf40de0c072319d5e5b8d97ddd95066236b99cd2236c3856a2bd85781f0672a3aa2bd9470bb5d766d101ca97b8376d52bb5d0a3665efc617fc70454cefd5ecd287817933d6d9c94c17084e65f6b8880bdd0f418b8671b45dc602727791b5d0f05de57b2a2bb2882b05c764796a2d96f795ed837eb5d7a87b6f3b8ef3b2eec42b0afc809338c4d86396caec140e2b1319caac5e79cf2b61d6e618980bddb73503)
(br 52
(pk 7 32 0x2c4d696ae33a8eaa7890d695b9ceb8f4297201415d8b59507ff130f221b7359f37bee95bbf517386d7032370f15ac5ff036c310963ba58a3cb1e88ea9ea090f44a9c8fdbcb1bd2ec60c4c86a35fd9f6b5ea2e4f5b78c303ef02ba7731936ad76e8128b91e75085de6bb0d8330e1ff61b6dad2c87cd40bc8bbc4158f4e4acdbb16de027523c5b)
(br 174
(pk 7 21 0x11c105abdb2adcbc899b7124f485034d11a49af8b5c0e39c0d249bcf7a1e3ad391ebd2f6427e859aaaa93e82c9e91e87b050acbb58fd716ea682f55e7bcc8557ad705866493dca4db5c5fc4fa4312a427ed3b7534d75743e152e153f40d564f50f5e9304fbcee3fe038225a6c2c894f7e4d650cdee7132bf2b9fe7f55b05117908e0625d1c5eeb2617)
(br 204
(br 112
(pk 6 15 0x1ffa14be265dac5acb71503e243518064cbfd6af3172517ef2f7b78a67f9ac0de47f935ed2609deea1dfb76ebd1da0b872fabcae973abcfe821dd)
(pk 9 28 0x3b5442afd1962de4f494c60d4dacddb888cec2905dff78082b194d409116defbbb0a2fbd47ab1355f28b52a41b14ea20494dc335a876cb8f5fbc6035510db8d8b2f9e7f4030bb5808c8a98241bda2e05706771277a2ef1e23223f86e7f80c1ba98462a7fd65bcd6d5015947f47a252f6e1abc706150dc165323c02dba5d13ff8471ad6b09dae9b7bbf7d7e0ccd2bff796e2ac18dcd613bdc458b3ed36f201cd7487e2af27249daeae7e8a7ae23bdc067f5f80a2bb5a1b28ffede5c53193dc0dc388e29ab9aca9ea16014ef6c70c6b2f2155c857f0dc2fd7ef11d2e47854ee8cd6b7d6a315275a72e300ad71345cebde01ed12bbdc371abae685fe45eff402c926a3c5de0a2ec2ca383664169aa66bbd28c47bfe5c4226a15ead6ca6b5755826fbe4d19b2b5aece302711dad1b2889526b6c668fde2ee24dbd5225d5b7d895605f91df56bf5317c0806a25e78d569601db8272a36e1e0378d6efd3215d7806f2ab4482efd8b92403b73fc56091710dac760556bdbcb28be4c2758978274955ba91229f1a2ed77957a4b2bf5ba2a5875773))
(pk 9 33 0x1ee0cdccd356c590f3b05b01ac4d210b5cab7351d8b5196bc658e53cab90ff1ebd9dd816ab24e570d9cfb5812dbe1ef1ecbb81dc367484256731a2c0aa3812f1eab6bedf18a9325ec083b5ec49b52051a204b6f410d96a41457037ffe1f837e80403fa26b3eab42705806b10b6139570f54594afb615e0edc2b5bd78779d9bae6560ac0e8c9b326bfeb29500309c136e0c95d35c7bddfa03055151b5de5aaf1e4d87af67494df6d838b8b75717e680817e4a0ab52dca24dab25abc3255de2591bf5d46d9d45517879873bce562bb3053776f9c33b7a1e022a26bf7a9e1aad1708436267c43c0caedba390ff22276fff59f6b3a47fdc912ab545969567d05ffba210ad49e91722f123b0b8786bb06d0f1de0c854b8bdead6b3e74b6f16dba1d97674de8299590c047fff9d56e0355af4bd3ab5deaa8bff60ecf9b62d957b7d89c628abdac65fab12ec1745ceadb30e2ddb6a787976bf21fac6deffebbd40b9d81730e16d7add70d6f1b65605e1e3443b43f0620a30e02e76df35))))))
(br 185
(pk 8 28 0xfde477eb39b5d4daa7fe13727ce690ccd77a4973faadc5e7ed515129ad66e8523d7afb0ff2f226b87a8d7e299d8e7f2322ac304653153ac914dcebc1febca2981addcbe851289bd464eae3393fd7a3b3bef3ee1194a3df43ce58b3fdac55f4d6fe1f89a185e338a9fb06d745cfabd21866af9b0fc2c5feb1786c55a577a6bdb719a521111176bcdc52d73fee94ed5aa1b1ffe33d2d49e4a77a75a29927db7d2f44c9eafdba6b444d247f788f1373964e7bd09b9f6bf719a445cc49cec294b0bd0c42af40edd3775c954eb05c5476bf6a586ffc0aa9dea1eb77b965aeef6d9cc9679261561b903)
(br 199
(br 80
(pk 8 30 0xa89ae2b2cc8e76ef17a142aa60720c4b6437f4b830760758705fae6b81e0e3bc0e4de3c1789a0e9a5311fbe6a4f4587227a85c1b2d6cf807125c3c1a6a8f0166f16f03a091ee4725314cfc0601e5c252647ffe3291cee7ee6e152690eccd79706e4c03929de5ed67d00f67ec49ab32b8039db5b172e2b89cd62b353fc139335f39ae034b8af935ddee4149d86e37a5dd28a693854276b17ab904764a73cd5f465f20b7eba50da6d0ad6570981a1de9ce9abf48f518ef173d473c94b9fe734d01bc97c8b9309b069ba8c10ed942e41d61c0ba7a05c05209dc831231705de3b90ef453d715ca6a8aac65945e3f1b00c0bdea2ef37b00686823b25b91f51233622bb9c64068ba6bb2b245cbf3bf9cafaec592728640c8fb7)
(pk 8 22 0x1ee3b2982f13bdd0c039a4d7b9fecf4a72eab32886272f75aa2b7193fc3b6b03428a84c879e9057a8f29f384709d0f01a58ae3b29a6ba9fc1465c0b09d0d0a47964964d327f5b8bca65701b91ce86b7159b7b94c551710574a74aaecd2433ad8b2b80c5e15260189b6436ce3adec520de4c44598b98f166ad41463c27c59ac6e01fe84ca62f45d0e6ddb9ff9c136736c16d74165c3284f569ffbd9ea6c9b531ce4c6e7fa6917f203353dd86dc651d7))
(pk 9 33 0x2f6fc96e9582b54271d8ee0682c0b437d21b8ac545e5f9ae1392c5e2a1581a666f2f40e7f51eb5ba14d6158bca77eb20df7ec33a52cd864385b62c3745cb2dd17ba4239863b0b65951a1485439b05e61be929af75ccbad9c53056b2719db74eae95e8cb28ff36b19204efebd1295c99df80cbdb11794dc80206dd30c276572751a6630e14ff79230ff7e6b454469980d0a9259578ac376a92586fa546ed4ab4c34299c190203b73a54601a072807b6f230d94a8bb6a4a92881de2eb730dfbac6f153fde4e40286a38204e6190e2be534ae7fa14572894d567551946064c15f8da958a8ea28b9ca3c9243129febf2980c854b157b887622b94d06bc433b727518c91e12c0d925f31eab7eabc06230a54d050ab1329308ef4bd578aa0c5cea00d444fac505251bd9b9ad158e45ec3266ca13bc8df7e6bee83791dbb621b87561c2887bdb3e7))))))
(br 151
(br 157
(br 172
(pk 8 24 0x7f17c162f90e07ada6069348d253621ccee29f1aabed26a9517fe3c968d20558aa24fa8e4400cdeabd92cbff4db8cd46b4fdd56bac524870cedce29f5e9f4beb73763f14894259b590ce594fa6dfb3fea808fa0627c469b1f9f4b11fc6b161bbf61e7935a3f129f7d1ae3cf2b723c165fbf2fcd58d7143847ac9a965fa6b9143c19d6c87c99a644d135879ae87e29f376528948f148e1df9ae6b56a0211235b84b366a98b45c553fa63eeba311baa3fa37580789af164d7d137594a293d21ba8daab1496b419e2bf6b3e9ad62edc296bd39d04ff7a66d53be29e28d518fc99929bb23487b13f8a34fbe91a8f0a5ad2c7f6bf20eef012f93d46db12867924fbf5837ecc7995f9bb88ca428d89b3512d47dfb7d71d4e3de4691eb3775f97d6ef7017ec879be7)
(br 178
(br 112
(pk 5 10 0x38bd76f395ecb3f621120a9a8d109f90bbdd48f)
(br 189
(pk 4 9 0x1c37fd3f6fafdee8af45641020b4e96f)
(br 98
(pk 6 32 0x6dd42ef50b6d76a4093ea751a015babd9760dc49cd56f701069475109b69def097164f7916b34878196ee4567fc0242eef62cfa4f794d82bd)
(pk 9 32 0x1d45122ab0d8e3e420b088184b3670d7bb74d3fbc9c512ab390b6563f321bb228d62c527d3f8fd368ed60ac32f312753febd5a2ec4e5d16bd9f1ae485c79920a58f18ab44a2e08a7cfb3e9fce69aeb216eb59c30aef56f1a56a26edc091a77df4c84fe7d1582cc96952a963d386f727b161373b5659219b0eaab386458b4f84604320286ed65edff4d3a61e1127dbaef2ddafb79f42b365a91e6bd88366b99d34b56925af65f279cd8b3eba935af25b121b15efa233b5c08465b8878d62c5eab4f97c04b5e277a422d9fbe1b2ba305615b480deee3c9ee8b8b6d7b78f1052d4085ee4f226acdd80dd15ebffb10b6d76daf767c04ea1b2de3fbff908236914be93fcfe036e15be8050f7fd8b9d27447a6d1983d735a4846e01493b6dba7dba2bd085de448958300a6df461b8b7bdbbd1744c857ae3c3450e26ceeb00939f7fedb1580587ea93aef721ad4845556e3daa2dcd41fdc78e3c064f7909b8f7cf4b163be43a7cfa3f3ff1324b3549493b59d2a883745324fa9a4f86ec59ab3b21659cacf996b8790a439694e5c7de149c793e16cb78fcfae1883c48f5892ce18fc4ad6fb5e96a17))))
(br 169
(pk 7 20 0x23793eb74368781bce82239a5128523d0f9b27b2c16dd8db1d7793e9c323564c5c13d20b86eec3a7ce71376b0d347a60d70fab3fedd2fd194a478082e7d792ccd0b336234d55b8dffb75625628c9f294fb376425bec5adfad689f49014d38693832e78d2f80a8efd1589416296b0093d56826b5a677c479bd5)
(pk 9 25 0x6e9248951fab6f27788bceb0f386194d57f7a4e8adad275270c9d2896179df7501c3e8ce19f6bd776ddde4bb4f88780db7624876f3ed2456bd2fd7cff9c3439fa9d5f85c220ad3ef4eaf24a58f38efbf48bb48ad3fdeeb12f64b74eaf22fcd117bd7e95a8ebf0cce9da82bbd554adc069bcb710093674e1afcbf1b1573b6f00e09d4c1defa97eb1492f1ce5ee5884ef9d505b7a7d647ed199c00d7c561b4d4cf6aefd466928c8c03478470f9a15e717e378a15d2bb0e7503cdd8c9c309bb4cfb349fd37dc127f7282cd0303d0f519a4eafa7eb7414bb9f57e9aa30235c0dd29f4e1ac5aa439c68ca3878568f698e2e69ae8de80664ea02694f00f93c8df8b023fd2021666afa4f3b519bacc5c597d89ac3e8e6b89d4ef3edb7af62b67a32abf2397af389ebe4d3ebdd35710319cfe4611dbce89a865df7a90e23cd15ab715b89a50f03c7acd8d1a7c9bb6a8a85eb))))
(br 143
(br 133
(pk 9 40 0x19c7d812947be32348ddef347d83c5690b1a23afc9fad15f0cdda667ede95197c45ebceaa0a5e83d564794a36fbd2b2f614af025eac5ac0e1bc1760d1709bb8d1335004428b9d426e77c0742b754dd623716534a41b0a5d49e58e980c3c590a362445eac80e87c53f4c88bd8fed6e6d95e3602b758eb9ea58ebd19ea76fa17d1a2901349df3fcf48eebc9a558b5c65b6578f7f6f2bf58d6abfdc0b8138e6a291dbe804ce855e88b4cd299b6d63de42d1b540c6719d3cbc6eeb149d685bd311d7e8d67a2b4ff484e436b22b23d0a52a1e01de97cafab1d95ffb35992bc08af036edc66bd700c05ea3b0cd270ddaa2fe23fc7d2b517457fe49daaef0ded67d96a49dffa0ed52f4bd7e8a71e5bf4cd38796244ef9ad375c7d023b3911cafe2fdab65ff21488ebd46a29fb456b98f2f996de5aadbe202998c950c8a5358569955a2e2a6f5f4e4470cf0f195f9ebae1415d39ff58bcfec27cd7e9179fbe766ec6703519b780f5cae07ab6b715970068c91e2f6ba6950f5e9d25ff1d645da4fa5adc5a29adbb3d6b67eddabe19e906f0a7f9ac088a026b50f24e2f4dc597e348d9998bf20ae165c548c45f28d32dbd55b22f5e2a6b4f36d7697e7)
(br 127
(pk 9 28 0x15a5dc6f6fdfb43c17450cc9f14b5c54042f5f48887c6fec597dac57e3ff6ce25615c12f65c5ffedc9c7dc8d231f4a4c95e5d9cc171480b5d1a2f27fd4745eb7f3605629bf9bb30ce3273711ade36d88b0ad3dae0ad9f4efc526c918ad1501d61c7553eada5d17355fe6ece6198a47fd78440bdd337aa6d66d2af2b691177ae33fdee22db3dcfff511c29bf178cef743d3555cb956467a8d853c47d13fc626e0a69bba5d717c05c49f5ea4e57f78bd8d88a34e2a74d4ac4a87fec578c82e4f88b971efa344a838ded739ffe00cd97f5ed7667671965076ba1edd25c21d545cd67d8908c506ce3fbbf35b555e8d22dfb4c46f49b2c8575e4f35cb31a8945ef05687e0d7aef7eceff4f7017188b4d487399fe2a4f1bc0d6b9fa9a8a5ea878a9f62b12d993e4c6eeb67a2f71157ec73db3762093e99b9c2acd2e7a464fa2375cc0bc5ea2b5e2ec9996c2a522313dee5f57cdf390f33713e213856a9ad13efc87e9b744dfeca4025e138d0de14c3c440150eb134fbc9bdb0664c298d04a4cfa29428bd25b2f6e1ac5ba9981c1b3640ebbd71fbe22947852d73ba3)
(br 125
(pk 9 25 0xea06e27e5ccbd4bf17cc97e0f387561593fd9b7812e2d911d0fbd09affc85e71bf46c50bd7e6f0acea33661d4cac8e47d8e70ae27129bf37615fa9a51afa7588dab5edc4679a4f9a51772dab65fd7134acfc63d8b02158be645f01673d2971fa6916398995bf7ed7b778971fe7f34acd60f3988b72dbe92fd333d2ce4d5f0a5d473adb898b6b56ccee5b6b81fea1fb49adfb05dae9373ac69569f21e27c7ed6459523445a669a5023d77727c0d77af6692fb5e6c77c29e97103daeddcbe22ffc36bdab669153a80d99d96e5f010d9028ad125b99598fde4b5150ce0455e42bb343d7ef5269b126e672b3acdfd00a99f1e188b3d2f572db88fc871323452e23f4b93e26bf56f1601cf43f2af22adc476b715a82b998f62c54bf6be56cc79150e265aaddd45f3a9e906652a0a22d7b7eb3d150100b9fd29be7)
(br 103
(pk 7 26 0x12e2fc77e0b6f45c8254deb6df4d7a615ae493acc7d2f0d26e290359ef52a924e1371bc7be33913bef48524c7a44c337faa20b5be9275f17ebe4713314de899e934acc376abec7d4f21e7e1593c64e65711dbbafcbffa3e819ae2e7)
(br 123
(pk 9 24 0x8a5796e8d75389f6fcbf9a8bc9ebd32ada6c895f0bd1a7da6a6c0f2fb5f543b5fcb9c44d488ed62756db548d3a55eb6c88ef89cce4c8ce3b5fb6deb2e18bbf16d351da5d172b736734d04b7f33e3ab05e7d324f4688ef56b87be679710fc7cb67112fead73b12a2a34a9351a3ffd7129d9f856a6a4cf86469d789c4874d489afa67177c2a471df496e1e0546e77d7eb142eb9d5125d88e2f570ad6c65b2ec98efd7048ec2bea33866731502f7d7ed6f779de1bf64dea8d65b2ecfd9d90e46b1607afc77c9a9135baedb4d3999aba3065c4e3b23b398aebb3d589df137a8ee8cdb6c9f854b2b7906b78b0cab77b2052d56e3ff5e5789b9356c9cd7b5f11c6cb6c15e2ffdaebf72dc536f77394b9353f1f5c37ecd95bc7671d6f165a97cd10acd9b22897d6ee331eaf7aa6d0e1921cb55b8ad75e7)
(br 106
(pk 6 23 0x14b0f60d66261ba5c7e5955865563fc59ea890ccc7acd2e3f13b13fcce19af10ff54384e8c04b8f4e69362addc5ce4f)
(pk 9 33 0x2286e8ead6e595ec8757b96d3503dff8ab0675a2de45bdcf50bb751715f1203fa3c31353bcf4a8807abbd25ca34bfabe941452f49a2e0352709ea9cc54786ce1dd998b1f4ed12438763630e59467c8f4e6e5b6ea2ebd8f0d660496e2bfbb6316af3768b9a65c9a9a7f67d51958f7d7399f459468dbff2cd5e56a3bf0ad26e3fc051a3ef59f47e7626a07546c95b7e0dd7edd14d19afb63fd8b1f9307f56f7fd38dfaa3198b83e9deb8fa7b916b1f810cd19df28d564c3f2b266e402be6b8ed0abd579a59ea24ef948527f905f6fd5c17effd762cca6d0e3fc4d0a470fa76bf3bc06adb78fc44efa317d57b6194388b99825193b12c43df1ff463ecd80d597c3b37b77d422e569b39996dfbecf65c0d5356de57ac6f21efd910a445f4aba345012518ccd75c59013f1ff6b4b82e3287359fb976eb5c37451f8de7d115fa8c68a0d88ff7ab657a87b163f2c9f4e6f72fecdbb93046ad66a34bb96dc63f45136b8cfe97d9e68263f64e8d0f1d8ff54adc52672e1349c07809797afa2f9f7ad7e338cd5e322a9ee211bc5362b5cc331cdfe3f06632975f864a44d5b0cd19b79e8122f035ef8b0cab97c734f3e866bcef02d9e70e746afd3)))))))
(br 101
(br 184
(pk 8 22 0x94fd8e1be82c67588b169b7fe3777e4db5d3855d4bd194f898c95a01ade891558b65d29fe02573a88e9d23da7461df1bc8dbd51afdaedb2f48a2e06c59a44cf3a675fd249d81b037fa3b7a4267be2cde818cb7b2750eda4b61f16492dfa627ccb677c5e9aa776cbd0b99b89afdfa151b3ab6cfd95a769c519efeb3585f10090b56b153cd1fc874bb169a8d451272646eb3f5adb29a8bafd4efa3d27d3f4bcbdd505dc4ef8c9c7590f561f40d7e6ecd2c5a355b4dd18d9032b7faa3349339a9bd31ab56167528dac1605c91934951df35ce907a709f13595058ed7ed936f4d47350aa7c0b57528dbff66ef111ce3628a27c9836e9648e946eb0e181b163f134dbca2824fdcd38a29f6f51704dd2dbd935c2bc525b2264b5ea2ffe755f)
(br 104
(pk 7 20 0xea289b717323f1588b33877cca0e736bc905808a82b32713eeb0103064ad7cbf9b047ff1b6d756d9ef13758096f367529b4b9f5c57bbd0ae8e1b413a9d8c5a0afdc4d703d69b144ef8af9c5f02eef93e94137b6df11da66069aab627eacce2a7ecac0473e72fd5d34e2ff35c8e52a6c4e8c2bd3)
(br 84
(pk 8 31 0x67a071ad5116f867d9d2db3f7dfaa77356d46294ce7646af546528cce20f236aca32a2f97a5ea092d0a7216c0ebc33214eca5066cb60cd5feefaf273e2c5fa74e6f28dd7347d26d5b9de45546733f4ed339705e5924efad6d26b35cea5d7aa76daade4e6c58aa8cc87ddd4ebff45cd2f2fe1fce6a71799cb7b167d36ffde2f20ce6a6a60dc4a94ed691abf110b60156273738849a36fdf34a2507f633885d68b83d35ffbe2718d22efa53b8c49351989d85ad81963a66b3eb49a66b6917f908de26d5627d6c8ef5f394e7d73b0612d81e592fa2505b26933247d0fb92bf69eb713fd5e2a32167ed25b56c0b601f6f0dfec7d59ab1ddd5c5d46e79b1f87a4dbe35637a03bbdaae7389a537f6f23f2628ff60b5e9bb4cc7e9757)
(br 64
(pk 8 25 0x5df7b6cd5ffcfa4b42afdac7799136b749deb2e94e42d82e33759838b2c9cd95fa9d46ffddee3ba5397fde2b7a243ae5ea758318fdb5955ede2f5f44d7e8a60e8e9d890e4b209478efbd3b0210afef4fc51fa9dad8b322babf9d345d80d121ab067d9d3bdaea8b00aa6ec1a348f74b4674ac9ce7393d29d196ab74964857abf12c505c8fffc7ff34ec17726f14a224314b247af5363b277a535eddecbd7fe26e7dbc72bd1db16671f5166b6c03d700e8ca3571f809464c62cad01f3ec9bc5d88b8f417db00a3d3835ec77fb06b9d379ad777a8addd3)
(pk 9 23 0x6bce8ad39449cdc5044c29669cf25044c0c9d6913bae265f5784e4ab95b0b1a5aca85f15a34f89276a3397a41479d4639e4ddb6bb449a4c78ed349a5fa5eb8ab5d97d3e4edefc795e2ecaa089806fc9273e70c7aef96c274edde8e27d173be68ecea892c7f61b2754713921d92ee6fd8fd4667205e72430ab78c7877357e1700759479771133e93e7ed472fe5c4d15e92669297713e8ace97ce9bd05f4f9cb5d7abf3ea5aad5b2b82d3a02a73480cc82db9d7b72d93ed55fb7732d9515f5382ebd199b0af9d1f79c04e706b4d364bb493ebb1f88de7415ec5dcd0dba527a4ddbc47e9eb14a82c7a7624ddc53a51ebcd3174d1a2d30d160eac356a43620aecbefd699831b1dedb6f3077b145028befd7507f173497b5f006bf3601a6ebc9bc185f92af34951abfb7a2ef4cef0355f3436e6b4ff4542c25f3ab815b17e719752fc7e5f4f85dc4ab6bd6de579debf9a5ee9eb2bdd44dd6ae01af9365e74e255b8de9df8f59)))))
(br 178
(br 59
(br 184
(pk 7 24 0x15d511eaf38674b769cd21489bb33e7fd6205c4676f73f4085e469189476bf3ea5d3747119fef7348f0c06733b57eaf6367aed83236556244dbc2cae36f32db9d0cf91b6768d4f84632d8a497237ea748a35622ad657c598b15a4f96a8979294e6f734808aabdd4d67d06f68b6f4ba6a8baad8329bbc8ac04fb3a8d25fff1df3f3d26a80a3ff3b4d6fc1bd711775b19a1d7893)
(br 98
(pk 7 29 0x4716137469f4170e3ede74a52fafd7a17fbf103339948c8829d2bd3480a3758375e4ecb9dfe49d5395236084714ae15a5e6c7101b74dea8222b5ff1397aa5daa16ce938adebdb3e012454e2559f6dbbf5c6953cd02eaf2b9fe75791546a7515aebd5a904ec256bf1ee7)
(pk 9 29 0xd69f55e0b0112f34faaf2f9363446b5a44cd57eb0afcce8c5af62b321b01136b3f9a78846e65707bc9229757992bdefad3447aab3e9a48df70ae6e0c04e6821b032dc949a82d95cd86de56e5b233fdc60b3fe6916f9b2b82b5be757b3a80ea871e9db72a26ce80ff21b7b8a9d404ff82eb527c1b7f122b7bbc4a8ab1e706ea257b168d3995c4d049d22e727c5404ea8ad7f1e01206ef0cdad4dd352c7ced95c415ce712df04ac512ecb15a82d8d5120bbc7af61b1501545d13a9d9de7955af4abd603fd536973e8faff2b94dc6cd6047e4d753b0097dde7a43b0bb59df26b68a4ea8ab9aad28460b494dbec55be3dcd156e01b132558563bf2479d5ee027d0eebc292b417c4417ef9d88ca89662df60b35a4c28ffcb8fedd87601eb3abcaf4a40429e20195306fb3a4b8fd7a3eff13a53e6d9dfb78acf4b55fbeffd2e47888ec8bb6cb56debd8ec57c492bda6cbb11bcb56083b9b020091bcbaf39de4c0e05cb5134afed6b700a1dba49ae45201f113eef8981c0b8edaa1db88a5294da681c0289b985e293a4213beb78779d910a609df137fc73d70a476d69ae4a02ed7b72dd6fa735c5bf)))
(br 112
(pk 9 32 0xb7a99fdb01895acc9c5220a5bdffba277ba5211dafcff439765b8240245101bf5565d8adcc420253d3bcea2d9c8eb14ab3443ab163bec76dad0efd2f8096deb7abce4bb16f16d142b2a9d23f88e604d61185b27f8809d44a3b45dfa20b048b4b6005dbdae5a51a2ffc4142123d210b63b9a8ffb5a6a922b4119c08e93b2ad2926a066b0ecefa36b39ab404562ec9df8affbe6d8f2333980c2f7ead6a80bdd2e65b7f936c58ad5e9abbe3fef22ecffa7d5ef72bc0cbfd66dce8332a77c8fe2518fdf17b17c546f2d66b4bead8ac5271037af7946e92ba4a6c70ef66dcd4734786b561cec4f95011df30e65ba0705b1d9b7621dfb76283568a67cef59b6ff81dedd8b5d6a418a47851f79fe74ed9d76f1a262c122df6c773536cf5ef0259e9df3a8662f3bc464f8a8ef88e613703487149ff7b80cbeff1d6bdba07017e867c2b36c874ef13fe4f956cd85467162897d5e344093a976a5b0c812cfcd5fba9)
(br 73
(pk 9 28 0xe244db34eaa4866c5ac4372acab1a66a6da1cbfc5b757b60ccabd474fb589f6d934abf9b5ec938b1f9d89ba745c376b6a86657b4a24ac45c56068956ff44f930ee081162f88ee87a9dcb665d4af4136ac599dac018dfe8ce9219b6cac87eb9d4a838e2cce653e761c4476b78acd77f8dd9488f4a8be4c324fb9f09d8b59faab8b94b463e8ec5dcb8590ac58ed7e268ba8d5c33e0cbfada2e60533bfcbe33ed8566b4caf73a0d9ad1dd3521ce6b16b41f73f536018d95c169d1dc5562c59d4af89027789b1636ccbbe972ed4e6941f256d56a25472b604330ce0977e23be2d0f49ab6a4e69b44b06bda09934bcb96cf2be24e2cc5a1e39ff53d788a41ba74932195f28f12015a8196943f975065cc331ddb69b2ecff5ed170331601325a97d04024d36f269fd0df8bb0e892ecce0cfab68bbe93f81a6b40755a695ed513fcbe62c080dcb65ace836030151c330a5cd044ca80d7d219bd57ead90e7fb6d7b3998bab01b3a1b2f8d24ef1320d81a6cacab158568a439569f2d41221d9c8b3603152df061dc0af73523)
(br 52
(pk 8 25 0x5728e8baf8fdaaa34fa1d122fd39e6b60dfeaa262fc78e6ff36c7df2562ff11130fb7056b8c6b5d50e3b518a23bbf54e890d9fe8791abc575d82fc3c3b438d8669091e8ad719478babc23b71cfdc5f3fff40c15ea9ba327d62caeafa352d8467643cd52e6ff06f060b21ffa5d951371e80571484e57a47b755e8977ba21093d453ab6f0b6b19d2828ea65e4fb28ca8363aa7dff8fcfd233941744ec9e962dbd67d5116d172ec5a56d86e5dba24f47616c7feddc306c87d713b0f7487758ee962dbc77745176ba0deade36dc321d7e10a42d560d4e5d91ebd2cff7a0a24db2b0aa1e61c159516e6c7971bf5cc73b70235ecfa6a7402abc04b4ac19c85b23d7a20aa7484211da1f35)
(br 204
(br 87
(pk 7 20 0x1186b35e57b08f89da142932753555cc5813765ed4cfc9578653e9b12dac2c6926dd00b88a535ac8b04ea0b558fe0295d377e010190ae200bae77c513ab3ff6d91e9b172b9c5d4d7dda3)
(br 66
(pk 8 25 0x1308918994b46292fb58667d37e21e68e37fe4b53d45214df8ddee09b4cd8642c5f4d0cdeebf0300c44a819e2dee892b73677bc71325f3fd5101a8c9bfad62c5567d6e2d55168a3c7f7f1ac43347153be76ace358b8952bd96226bdcbe9b6bef01a1d3a89418bbfe7962cacd74ba14a33e9c8dc172ac16f3c44d3f99b11ff3fcefef8365fb58f3c6d2872acaab655ada3e3c19f60cb516b3abd94656e902b5f5b8464fb96cae0305be9153245dfe5186ed6a38ac16f29d4dc58fa547e3c1937dc098deae6fbc396b1588de406a8b15ef44beb5ff80b3500c3ff8a7d3a0b097c603792ed7b158a944aac7f95231fbe4ff7aa2cb79d227e0af61bc189d9a792321cae0b9a83736589f8053b)
(pk 8 23 0x20e0c440456b171913414f37e08c6e741b5283606322a5568a9aa2eb77fe4d013fcf35e77cd20525b0dc9f7efb899cfbef4837198d6dae2c316dacd419d795262d5e9db71aeced53d20b014e952ad7c9d518fdf9a792b5b97cab0371a893408ceaf587150cead269469daf8b8464fac4b0e892faad0100bbb27edc4f95317e3d36056dad5819175b8a505c6bc55bc5ada4a3713bef4991156e2b58bc94b34a587190dd171562eb7de35888dd0a2909f5fdb86f896a26bd2765cf3044bd468e60cec47d885c837b)))
(br 64
(pk 7 28 0x21d468a9a7fb55e53ad65a502e09196cceabe345fbc567216c61d7b3067620a05cffb070f2d46b4da2726443a6ca9de176a882af7b7976344dbdc49f5bb7bee8aa2d2568b32700a26dd05c8f4857a72bdabc41567d16240421)
(br 84
(pk 7 22 0x5e8c5866ad7179db5eaffbc36ffce30490c3c8731e882ba2d4dcb4a71e22dd39d9f29c05072e3d7a73018b67643c1b66546e3c4deaaf0cdaa5af78054857bb7d58e6895ea9b956e0c422addbce9417785b4f490c5cbd95de406e3c9e96f4848ad1620a47af5acbb05bd50c884795bdba4f4fb59f4857ab4591e10a27067939ede57847b657a34ed89360240c73ab307e4ae9d69)
(br 234
(pk 8 31 0xffdc4b505c9f119cedbcd5a9bbf4042966abde44712749da2eb7484ffb74b710913047ea8dadc5516eac5cca3894eede416db06d77feabb3e6db6f30e415d864ea3aed138edc04062a556486255121cbb00ac193d41076b6ea3a7788fc769721dac029d2171130f30e3621c0dde48ed9ff3a43b0bb063bb7475b706d762c5e5833b59f376d72ed6fffa0957b790f06e6ceea908c067516c878d2d60cfdb86e0ddd5e51721f83088b66dfae025bd398330e5d8175fffedd1da0b86bd)
(pk 9 33 0xbe438e2b738ca332f1e8ba2f1add4751a2a2fb78b3fd3e5a836be3febc52d6eafd144fdf736c4d39997e96a21d7c777babdd56f2487b8c8703087750b0510ea690b8ebdeb71527343ed8877f9177fc73ad95b0cfbf4775450f2d48c22fc6bda1d5ebd22e1816ade362c5fe2bd9cc5482cae7fedabcc8872896a0cfbf7c837831a49f798928c0efaa7f7d0f4f94aa3864b72c62e9f0d82fb65a9135113f8306cec16037e95076064691ce8228945d5eb7754e8abc8ee7d92c46bd21e074e117be9b80556d8322d8af6f71dc3613e83174d730a25512a8846bf5782defe3dfa779cc0c755a8bd8db6e9d3a61c6da25fabd1d9522f7e6dad443f19c74f363aaa2ffde3d833ff4e9f63adfa42f1ed5748450fb72dd6a1ffbca24ee7fc36c1c3c029da2851d1fff57a2e9d5bb6fb1084a380176db7afd0e49daa4f866d61093d05d14b557f783b53ff8f76cb57449e9c7b59dfe4e41758a4210d9f087db454b5e85bab0c5a2efd71e6487818660b2b8a97c87cda696af243aacea04bb)))))))))
(br 185
(br 137
(pk 4 12 0xd72eceb5ecf675b23f5999db6d549)
(br 127
(pk 9 25 0x672a6eaf49673a7758258d5b80f146ed9c375e455198f5ba7c5926a59fa5de5bcb7c0ac7ab3225e865f4ac8baf5fa1b51c9f71af62bd3056bc81451588eeb77fe1446d7b34d9d6603810f7dce8787bf14dd22114b35ad10f7c6ce75b97eb31a5fd98598b8a75c292de378c2cc68af1e946e71925a2ec0a2bffc76e601cef5923cb7acc8a522b164ec96f488ad5322a2eff5173edc62b5999b996d173fe52a15aa47a1e8da37b8fa893276abdddee33b691cf14e67d7b9338cb2bddbc55fa55b24befa4f9b7b3a8ed5519b4ac0a3257aad2b7feef34c9d7b8088cf514b3b54fe15993df226493ab47585203b2176a37d0d993a2effddf8f4048c956c495e56927194bff77b64afa33652719d3ed56910e5e955f930ddde8662a4fbd25eba52f88cbb6cbbca56b399ae49271f68d66d50ca7c6d2df97e4e297a760f375ae069cfacfa6943c7d9d2f99390e55d19b7b5a2fe915cf7b719c636493e9928c657e1b4f90a7d3bdb)
(br 125
(pk 8 24 0x13f1aab0aacaf4ff23d1285faa8927c1e1811555c573598e6d2349f914592fa1e8ace4faf67f86d663f6c8ccd714a2b557e2235b9966342b7a72da7cbe39a35ff92c7ed721ead0f59990c9aa7ef498b316667423d326c9cd7c45dffa6721699fbf473891cca90e87f93a98b4843ef5c9599469f115f83993eb46ad1eff785ed51524c5feb194ede87ef4820a654655df89f2a62d7c4fbd3141e51a7496e71135cbfdd11cff9dab3701c2fb16a98b8d24e850de97deffc2af2c5bf48d733164c075fc50d3e6ccd3133f064558b74b142b6215a35b98f2f914996f05d7e458d4f9a655a1d3aa8b1054496abf7e86f8f6c3acbdf5f8a97c451a7a473cebd478598d23c4a999a5aab32599cfe733b)
(br 95
(pk 5 17 0x1279ce607eb3f9f48f43d7e3273fe8fb4e73935e8ed665f)
(pk 9 34 0x1aa192a4386e2ecbcefc523f9c7622954291e1501e2a0a91db51b0651beabe2845bac1eb91e3beb26452db8fa5bb6cca8ed4b4e1e451df128427d58c543adda9414848f57a9cc82e596bba899eaaadcc8a598d2f54ea33b0070bd2a65f55644f87aae339bfcbd6b8ed1b7e79155ecea77d0f62c3b079cdded54d7770881bf7c55e9df6eeaf3ec7df3b69d9877a1c336ee7fb65515ecef856cd54639837db5fe2cb510f1b156e3bc073ea35ae5951a43155e3c360ce4a8ef129ffdb3beafb31d91fce9f0cdd64737c36cabcc7be9054944bbe2cd529ef8a878adfa47af4767f7aa58672ab73481e199b656af23dd2a1ebdd66d9ea54c5ec86c1fab2fa4b1a9758a1b43d9ebff36ba6d931f5e0dde8ec66744501c8759b7743cf3b6826eac91ebd2083c8b7e559d807d5917ff690a86ce976c778b36d052d3e756b5f3c8172ed46dbc07317150f2375c5dc14f8b28f2af543b2b29cd27d964336a83dfa27f4cfc2a3b0fde1ba9d6685179c797cc9ce5057b6de8d11b1765121b3675cea0ba7da62b43d7abf7e8fc9924e69aaf5b2671f8981a3b59afc234a0ba08ad2de22c8743ce6e75facc7e3b53af6bdfa5f5b8c81)))))
(br 199
(pk 9 27 0x92767d888bd4762d36bf1f7666cc50a9922bfc9a8a166b4dd190af705cb8d73546ae4d0ecbfadd45f1522b3a7c13296de198bc5682f523cb27f4b8ec968d4cdb2d6927db1657518be9f3af38362f904a81bc7936646b95b76e907bc24d5b37ce19b4c2fd6e680395455ba7d170efff05f451fa7ccefd191b7f8642c595717f64731d2ac80e3863736a3718fa4c03ffe6df39470b2b8bd32e71371a7cbfd906e343f71cdab0072a8b8fa28ac5655b3fdb2325f5bb9dffce9c69b7fee9512d99ab557eadac50aa67c7e07b8eacef9b5185675b273058557cff2b9834177b64cb4dce1dffedd2b007377b0be9f518bcab13fce3f4ba8c6e1b15dcc23deec2c3bd62cfe9ba27cedce264dfea4bbc25b03cbe1dd18642c7dd655a6251607b96cbea358a9d2e692de1b5b8adce599d164676716bb)
(pk 9 28 0xad8ceb753a2445f86056663df48fb21cae4fa4f8f17eb28bbaab26ba992ce8e0176a1497608d6eaf293659d62f87ac034142c94a352c33eb01114cc6b23154cd5e960327d3646d991a4b144fbaf38073592e496245ea7237a3c19293a8a95c9f493b50798b26b5eb95b8a574d9fcf86a3a282f1a92be1ceb59adda68d0b065cc280601d3e22b75886e5723cff35e6a6dba5bdfa151af5a30d751413399bc68a6fda6228b7a7955a4b6f70100494b793321efc25038af462edf62c4065202a322fb25e93aef5469ceb249752a37a85264d88bac8195ceaf23ad58b28525cccd7e31d56a34de9afd138dbaff89605f7f5b7388debad46451339cdfae3aaf810de034db3fd0bbe3386fa5eeaf156c90e3ec0fadce2fbb503d47a89512916aaba8b192ad9ca885877fd2f72ee10f51ffc4fba84758d197b0a766e8ec65ea85111dcb0eb77eaa2c8f65dc698bafd1ab171bff1e75dea66a70bfac1766a32b)))))))
(br 156
(br 143
(br 174
(pk 8 29 0x79154531e016f4c9c8f0b307fad2d288f95499bd44cdefc63dd27fdde4f42bff99536070bcac890309f2a030b97a927bcd38a7c83b9320affe99bc894b28afd7113707866533794d32bf7125485e3efec88cb51378e4ec26bb5fd795fb288cb79997bac9264bd032b8cfea194f94dc068d2180df2e78c012f05c45e2710b8a533c21572f2bf4d065c8aab85e7663d35c1ce5eae38575)
(br 172
(pk 7 20 0xfdbf7c43911df0390e03abd33e2fdc29c309ba4258390ce25e47a49abac199221f896e4c90ba96a712f4df38dd89b593d3464fa47b095de729cec2d7c512039d247babf535361164e12123757d359785fa60be4b867126b20dfaafd38f13ceafdadc4142da0e27b8fe78d3dc71e8f2cdf8dd80ebf7fee8b744599080532d44fdb3e3ad71ea6e43bf622efbd)
(br 178
(pk 8 28 0x1cd6571df7a8c2a4fb9cebc43481c828d60704fc93e1b7117caa8dcfdebd896ad007bdf00a6715439b7c844fba2724393d6deb75f84213bd5bce739c5bc1420a725a563d1f64d67c8738f744f5033d44249d8402a8c03bf1dc7903910ad3d353b7895ff0442254334612ab90e9bde71f39ceed4414b7af6193b3ac290a4f9903cbf032ba422b4e6bde30d4b51d9c7122897663d04af68b8078300c8b1500acafd1dc2e7e8ca344af2a33ebdc4d7b01a425bc171da681)
(pk 9 25 0x39c07d6109c333b0acfab67f80c044a73979ad0e3e993585cd77e21e423ebf7db32e71e21e3444f25714809eb84e3c067d9271d51b0a7223afc750981a4a18677d2bbcb29c34d32131f6677a39d5e037d4f8a54df125c4fe72a195ed5e217540864ea81475238648b151cdb804325436b749294f757fd1d4bc2ab745f4d7e22ffa5df90bb9a2ab5352652a5627d84fa57377c1833e2967a23429e6f57e8b8940911602653acda88fb14a14eb4a517bf7c04fa4f99381852bab2afd5e9203267071abb2e27d88e7d60a25bd3c810c89b97ac9c4f8c8acffb8666e3ba78eb4e2fb1bcaf3eb59518521bde6c4657e4b81847021481c9739cdc4a7a98b0224f24648d49ca655bd7e494318372cdd62524d29270181cf3375b89240562998fb034697a8c56c5f94be5a80d33469e97151a7cd67bbad7d1c792e720160ec5c486255971816f5ac48734b17d7443217853b))))
(br 139
(pk 9 29 0x5e9da2917e77e854652905f945daafd22982def3a94297d1cee746135b8100d2718bd9349280b1cf28ad8356c27d67d035fa8aaf7ba1546451d8121e689f00dcc046c01b93bd1476e6a332727a9264322514afc55a615be8ff0351cb994523212da68bdc9cf5a3135fba9ea65924907bff113fe8a7d27a9646b0c7e7a9ff329e9148057ec91e754f57ef8a5ffd600ed7eaca94583b7fdbb12c949e98b27dc9344a1bbdc777e55bb7803fabddb7be8ea5e27c1643b6f8d00d3409aabd8a129f8bfab4991715adcbb00fdebd7e9814a86586252f6289f387609b8bcefbbd0a8a071369009d454ff914f7e8ff6bf1ef8947669024c9ce4f4de90e591662e0239ef63496a38fce78a5fb0c97ffcef1daf547fd8063f15f766aaf4c365ddfb27cc8bde739ca4493eea0999df9cbd3bd6ca3239c8e54e7438653e73ba9fbeec896182bd64c2b013a89afa6c922ef2922abd86d9457fa605a34f)
(br 135
(br 112
(pk 9 27 0x338c9fb10fc404333a98f154b89918968a6ed2e3783423bf6c5b9389bc784782f780d31e5ee0afdb6a1961151faf4fb6a8ec3f19a94bc9664ef54691ed48090c7e61b8c7361751d802e675c14dbc182fefddc431db861786677c1ebd7eead01a6701364af5932714aadba9860277deb9863f376ee763fffb3f67e2a03f07ac5bb0c863f791cf5846ea297f618f6726af316db60a57f42959ce18abff194b8b27e19c6587844ce1dc6adabd6e61c53bc77fb5d88501d8615b3b3760c02921109c36a8c37fdb29e90a2a4b01195e9de77b8d072f29b90faaa88eaef88d7ae8c50bc9483a3c267fdb6324f4a6f15b796f12fec754519f8dfa2a64e4f55122fec4383af58697221d4e3177eeb2f4ee1dea245f6cfd199faef854987732316af8bb3d01386d4b02bc7b6c6419b5ba8aac86ff710edb6a4644d51d91addf2b4f)
(pk 9 26 0x7ec055e5f376e4e3558637f112a35623f4b84b0ba0e9b6a40bde80576c1a2e0ef85ad6437fa08c092dc9c8d751f8be28041923d2c471e9854d8ff885fde0726a6c59d554437ad4bb52877f54a1c4f986e246e310e1758a0eea5aadc755f6caf6165d48758bbd4745f165dbdda69b09f6cfd80d75295c9d2e19fd2f805763a8db96c4585df930f4c61cdb64fda380624277322e327efec89756ee3ae1578ea875453ccdc23fd3f67e4f2944d2ed6b121a2a34a9aae244a68de73fd5888f54a7ec2963859eb8c529f8bd365609f61a58fcbb007555e0690f14d52cd890cbefd3f7ac5983896e6616ed7a971fb757e9765f2f05f89a89b6a8ec91264d9af7cce2ed029c4acd59be42ce11862ff271732c48bd5c9c87de4d02ffb5b90e734da9425986fb27ca561389f89f44ba8b2232265de3437cd90d2e549f94b135bbcad1a26c2433558619c2dab6e8b08bd1a01521d505cd24fbdd1556a8ec18a8990ff671964de02062680c9f7bb37588a806eb54a295ac938945e7fdc32a29e6a5938a5851cef4690e8d5a7ffc93e0b7a89e432a0746a17f6544e6ea5e9d58359235c65aa25de047501a1dc4e28532700acdd1a0bb0c4fb8b93ac45225ac991bb973b))
(br 127
(pk 8 29 0x17ed54d518bc8fd68a2c937399c65ee0ac77d7172fdff3cb063bad59ba15627d3938f3b450be8cd9e73065f51b647709b39588673ffc6732588779b9eb8339591cc5de3c2ff96cdece4feea51176ceb0172751d782b1551899a4dd86c05c6e6dbb73bd0e2dfd5ad866b5e8aa8cfa158d4d3be284b2127c0225725ea94292610ebdd1a4b647b6f113d225396a96f738acc32f1ff15484effa80b937912b6f48454d28a86047ac0e15295ed0a0b90ce4eff63beef4bbdc0ef7ee63ff5e32386529bac8d8a45d0e5eb5b0cbdaf7f6190cb94f9ee2f75b679c9f7ec0499ad4721f4c2f01a34f1eb7ef73ea35c6439a4fb5b8fffec55472f6284dc2b3d4e5c34692d4721dffb8cde7ec473275e96426e37bff618b244e74322d1e1)
(br 117
(pk 6 17 0x186fd951300f463f1799c7d976a9463f01daa77c4703cce2fca45d0e9f26978c05349bee4f)
(br 112
(pk 7 22 0xfa5288ce25289bbbc47f55b95faa7d9939c336fbdd622b2438e2a53b01e33eb468a8c9c45eea252ed7ac30c3675e9ff2ca2e45d7a2c81cc371adcffeb1d4fdc9b24cc27788af4c37fe6df1f111f1a1111ba9c4997a17b8f889aee2917359df039d4b78eff60ddae5d3e4f)
(pk 9 31 0xbd12c4d23a1496c2e330d176990f7aaf2fff63f1915a2ebd1960c76852580e16e69f5c9c526ec61fec32a508bd373ac1ccbdc3ae699c938a54b2ad13b938a4fa6edfb6d9fe4fca79220fb857eef6d81e6ef5918ef01b3330c6b7700a78a503946273595cd30cdd97bfb3fc947ecb2db2ed628394a07af4ddbbf5fa8ee14a32a94938fdfb1290fafc81ea35fbd40514ff0cd0a4dc56e2f3f6179bb736162cbb505452259c39d45649e3179706656cd79029c3993f63b438f279ca19ada6eab162225d185e7670fa94b8e2658b09dad4637a0e8ab12c92914c316feaada5d1562e1db2a30bdc3b54b2d65298f33f13fcc887f2e639b5b2a8d123f145b2f35e6535c541d0a5299cff7762297129cf770eff761dd1a7ba822b2ffc59714782e8380e45749e7f623ea21cd66dc8ae1887bd357be2e9f07365d6263f4551c213a452ad5fb45c533ecdd0f46359da66fdf039331294b07236dc393b618764f974f8463b7ed85c59488ac16fd2a06732ea6d584be449d5f4bd436ade517dfe7345d3e4f4b84eb7578adfabf1501f7)))))))
(br 161
(br 172
(br 224
(pk 8 23 0x611788a7c1d44ae66789fe10fc6697fe27b085bad9de5e17b86220671b893e4c1b8e64a899b1f98b08e62dd4955e542639928121e2f9d0bc00d3d353baeddef571c32b93dc5b2e7651f88e9d62cea32d69add5282f03030100a239fe4aadabd95c38ff66e547dc2c5b747e01a9417a7c6e0981ab9ae74dfa741b90ee2a8b06af277ff6a94abf0991c43d8b74b53af3875a4a26896e8fd7e752966e59ae4e8d681b9d62cdcbd0f376bf14b74a57f)
(br 104
(pk 8 22 0x1cf6cb1611d47fc4549aef59f3861b35d5eb87f213166b4bcfd9113c5efe9f1fe6ca5033c22c6ad7e2a9f22e5e1b054ca66bf57bae59625f1cf544aeb8444a565579fcff70e2909c5e3f91a6f4c9b02263a4d73f64a7f1784a75a296592719616b70c1b4d1969a94e362d9ef5fa1e77c1c234786b46d62d327af69b210d6d8888a77412ac5ba87eb9276a91ebf712ff2c05a7ff819c613ff63f0174a75acb398efba532d61bd7294cbd357)
(pk 9 28 0x338901739a465b201d79d426aeca14ce8062706784d7d615d3d0b97ae49cef8a4487ff386061b269eb4909f94a9d217f665ba90afe7d0eb4952cfddf8e333bf6cdc9e8066727a9e750a5c9cc806fe52829c7a32af12b2e6ce365ce80632af3f95cff1389647bdd11f82dc1cbdac25a66e235c26e181809d53a149efb295cbce1e17bc0a5055276a6b47be5e2d8fc26e2dd8aead80559f62d94dd8fd3a755284ff1d67edfc25716ba2eca756caa2d67c7e1b5f1e9ab1e1b4f3bc938e197888fca5429f57e5de5d37134cb27cbd0a25ef28e4477d1cf5b621ae2e01b2c984f877c33f69ef78d68b632790b65ba77ffe6bba9637e4da95d23a4bb2381ccb47808fec4d0758bfe30e16cdda66853a402b1e976d91281c2500601a66e181ab12f1291e2ae275038ffadf0d1709668653e1ce68aa0ed327d2fbce2414e22b6065eb3e4f9e91f9f5357ee42c2462b9ae115fb74548f7ffaa49d6275cb32c47031ffeb89c2a2b9c3034d26192f148ebac7515c9a949d01b5c4fcdc26b23094060193ee1d3a2b96194f1f70893ed807ad7e29e30f)))
(br 180
(br 123
(pk 8 25 0x2fc4a65b6f17a2edd03c65b8a5c4a097fce65d8669c1b4f0fd1bb2b11dd5843e6a03b76ad63fb0d695da48e095ebf0c87ea4e7d1a63d357fe47add45ca8e3d86dd831ad1b45d67cbb3996a1103ac5ac9f563ade9469d92de3795fbc3f6365498363fd331612eb6c20250e65993089caf56ca72da797e688becaf6ef4d468867062a75a5a8b51b235344eb677a6a4d768a1c21d7cce33c619c876b45dec86ce64b614ccfdc6917545c736ac0c2f30c6a5dd2bff013fb3a5469f92ece2623f3984dd58eb3ec0741daa998af339f7fb2f11c2f51d330dc477f0acb90ba617be90f41c874b9f899952523585d29dfaeb60ddcba7ab92e4c6bc334ab46f4b75)
(pk 8 24 0x15e3bc52bf46fee145e0216dfb21f626b4386f8d4f4cc15fdbe8e977b481b16157eddeae182fec4f6e13f5e519cef03d30655ffb3a9f47e461b70a77d886ff6f51fcd8d606c5a4217bea75ea8d0d9370a999d594963b1ff10bc7ec36c19795db283a1e58cb9bb0872f3866ef58190baa75263f6ce3f7395c269e9d7a962647615998bcfd9d25701739fb9d5b9fb323b8526c6703ef266ca09217672cdbdb602756c9f4859989963de139746bd487ab9dfac97345580d3a4d48e6971429eacfacdd866fc4452c5b2bf619cb4d89a6f21e356e4297864ae1))
(br 178
(pk 9 21 0x6701c66439df0da35ad7e09ead03449d4e35711a073449c03e34f8d2576ec17819b7e5811fe2a3760762134796f1fe1f0a5222e31fe5845d42767c719110b747f2bc0c872acab4fc4b6ec5ac77c048964d66eac4c9b2ae3c9b11b3e7f833ede9b2b7ea79d7bcaa91c7ede46d9f1c7ed9de09113a8b61ac4fb381a14938d68ad4b00dbbef1df65ba8ceff6e8fc0e17b5962ef9b0213e6ed7e4f46f791b5e5bcfe4798b75e70eb2101ce6ef338bdac979414eb9de29b2de90a6948f149d5ffa7706228d2c5fe3f21cddbf44abf3b00cb78068513f365bc76e3c8f2161e4b094fc2aff2140956ea15eb650133b4e01a35c41b27c651227e5dcc154f80daf527545e34fa7da5d4cfa1e23b58fd56af10e076225dad1589fbf079c642e70db6cf491bdeab3fe5bc2da7c3bd3e74c6a1e2bd6238a708012f038a50a3ff2e8d3d2d5589d4987fd629091f0a3b5f92d84b18d134d54e9d9a27d6236f2a695ec368b9fe7543a1ee70135a3445e6d5e67853eafc540c9435a55c56257c4a7445ce750aa7dfcb11ad3a2a8525855fdc4033275a020712a34ab9bde908574ebb23)
(pk 8 28 0x8711c5e4b13f59c789b5281c17d8808cab6af11c7d5709c9e61d64d42abcabd6333a58818eac2542bcb84e9a9b51c06dd55808eb85cc35a262e06c1a424bba8cb972a2bbfdc68d1d5f4049854277a89fc39a7ac04f57d3b09a3433ea6efff3d475c2970f1c335ac7d5ffaec4c9eb27c36e33ad7fe3b3ac3c26ff152ece976c47c2b089ff54cc035289f4b35ce8959462c5e238aa7f2d1bc46edc4a50a5b111d3556c4f11caaac05cf969b2c5c45b3be327fdb780edd184553fea65ab9f8d352a0fde03cfa3be253f8fe069a27c76470c380fa90f7136f23ac533d4eb0bc882b7316c4f8fd7658a0e9bb6971323))))
(br 181
(br 101
(br 135
(pk 9 25 0x47596eb644a8521e8f7c301dce11e29b7c75abcdb3d2c338e3d1d4c93e6b7130dfad72f0073a1952d3843528e3f59939d84a0bde8ce044d406fd2b54727c22fd15996a43287653ffe71dfec70c8f0590d2e36c36b2bd04307d623dff2f7a50a6e07bd3b165d41b5efe874acaf45e7ff5ddd8bbffcbd013e8891ee3b79b44763ba9bba5776ffc2e4d57b4e01ff62d85dac894ce7e844bd474e894efba326e6b45e212ccca89d9148e00ead88faef4f1e6403fecfdb6f22f15ff007fd91e2f389d9d53a320ba2f7611c5d914f914eafd93ef73fed911dddeb855fb0ec2c65ae51d3ef70cbaa35950e10fa62f0211dfb10e769c2b1535fdc770593e3553e6475ca3a9d855eebff8a43bdc076c8ac23c1c63dd79cdd02f5ff463ceacbb95751654491e1761f789f3a8a4ce7d2c809fbe71790d950f7ee1)
(pk 8 26 0x11a16cb242b5abe68190fade4c3bf35e2c4a7d7274695e46f79565bd15eca7f9862a02d311def7a16c28780d528c92ed36532b0c9ea1e3f3a935fda7c3a92bf6f86d6e4ea715bf5ce9d14f113e3b73ab69a13a75eed6bf7f05603d62398bf74d4281a226b4528d1526bfb27c2b7ee5d0f30d5c727d62f111d4b2ca4fe995e2859291f80a14ff84ebf3eb93b2b4d3416a733bdc2c8b72ee24e88ee299bf9ceca972f389fb250cbab4d95ee2ed948e974feb85945dfb5ea66e4e8543f595efdbbca9fec23ff135a94bf2515f354773894fe7361295c455c9cfbee11dee7d2f0ac6b292e03320a4ab77c04799b7ed3d632ca2a7f9f5c5c9dee16750de0abf8efdfb0d350f469645dcb8c31deb654fb9))
(br 111
(br 157
(pk 7 28 0x13a7c873aa1e5915eb3fcbe0697a037e97cc88c27dce56b8a4a53ea34bd227a56627c446e11928282b92fbbe752ffd7594a291146b4daef70b0757f32ca256b8a7eab6cb24b3654308bd4caf509dee43468581)
(br 178
(pk 8 26 0x176037ac057ba1586249946c508e92f544895ff1140ee3c0dcffc52218664199d01bcb16673de6bb7b4434436db5e902fe8c31eac3229f15664ab7e9fabb55b5b22ab8a28ba24bee66b89314eb3a9ab6f23c9f5e82eb51adff30d1abd7aa5f284f85c3bee4fb14bdc8f6e9b440e8a1b11dea11bffacefd7bf38cd69aa3735a6739b6f7ef88c17791449ac5d57b67efba91e39b5b0c0286723035ee7dc93239e55ea1c01e9bb7beb3e2330c9eb74370b61fdea0ddc3115f90c0e6aede79fdfef03ff4df581d176a4dbf770b6215e9766ef5ef958ab57e6b324ecb934b5167efeabf4560745c191abd1d5124786c56ef61d38434d4e911c52227fc0e20a0d2a14044fb5803f7fef9c7d13590542d377fe72a73b)
(pk 8 28 0x7d82d0afd45148071a12a942d90cfe9715870cecc38393d15a9baa2ce1a66dbc2d8de038c33aafcb515acf8dee470d647abaa3dba8bf78167de6e2acec170f45d6f71fe033b50ddea37b7517159f6296abf6cc1d7d42d0a7fb3745571e4ae162346a5d14873ff28a882c65fac30ec0e598c357ed28d66f03450689338a587158b476403c9b8daf4a0bf1b3725fff7a8ff0de6cf1cd4fd49bf0e01d6cf52bc1a94c9c9a9ce2e39ee83791dea2227dcabcfbedd30d17478a75289d52bf4c35f91e6f15d9f228ecef11f64c34e993acaec573a2b36ca67aef400a3df7c3655e88ef7d64359a281)))
(br 96
(br 157
(pk 6 22 0x24a15d121df48bcc3327f97d335f81ad6b37b9ee6b7bdf9f43324b206e1c16c588d5f99d8b1865922e5b6b7ba0e891bcc887032b6b56ee7f9832a9f0cb656d1a54bb034ff4fe501)
(br 185
(pk 7 29 0xf7c953ef7215866b46f0b6f7defaad833b4cc4717b4c863f15bf56609fe38513f8367ab31781861a7cffacb3291ad3f141fadd3f8b2cdaf93819734f88b0b1afdf28542336f55ae478eff62f13e7e15e504665faeb248a04e4e2f74c569ac0c064b8762c7beca0b9d)
(pk 9 27 0xec32d756dc9d1a5f1d4ec3ff6e3f0cafeb6a38afed3e39de95673f77e8ac045592808d6a353e0c325730b7a91bdd299c7eca918478a3f6022bdfae1cc07d6dc7fec32ca2af6240cad8ae52b616197bcebbcff86ea7fd8050be282e4370e3be47148ac13ce826fae00b7a0b13f3301079ee033f654d60b85b650d71bb5fed7d7a9374cdb2594fa75faae5fadc4f88f05edcfefd10e747601c0c07f62c39bcb2bb09f755e80a2e9885328d3ab16ca0b17b584a379ff05dac8f089da7cfdab9515943c37bf6c593e593ff154a698ed4f2e0953e2a0b7e8de7f1db5d980b8a40b8fb1db2a744464ab4f81dff02e874680fed076ba9c3b378d6e3c9f4cc8f539cdaa3b5594a9d386d50dff6bd7b9814ab054cc9f13e444a071c7c1dae3f67313a19acdfde012942cb23f47fca48721717fb110ac5220a43a0e76719bc73593f6a7545d4598d0143b878046403ce8945daca34171648e8afd0a291d96bde6ee2b038574e3f62a9d2b91eaf35a075d9fb8a4ee99fbea7bd2ca1f83)))
(br 167
(pk 3 3 0xfdb64b2a7)
(br 157
(pk 7 24 0x15b457edae11bfb89ea59b721d3e0b9af54527d06e238d0139cfe89698a51a2b4042765f2650b2f994a895fa1dd84ddb2f2370ef91ab53e020a49f65d544af62f230374fb160299a146ff53162f19ddcca4f90c0f55a2544aadee732a32918344291feb4e48fecb473293ed7663370b6fd90edd3e94a7f46b653e8a878889566d7bf)
(br 163
(pk 5 15 0x35c762b9939187acefb7437ebbe1a14377274f9fdc44629ef)
(br 185
(pk 8 26 0xf535a65c3a1e2309628ff6d12af05dbba7dc9cbe338ad2fb93eb69b54d794046dbf9514bf53a738c32bf2eb21c65ae6b3f21a14f3fb34ca86de2cb569a24ce0d6caf6f2af23023b7de2a029d3bc8c223719c55adaa02f2f744a75b2c369c592738ab79dea12abde3cfa5df322a9f15699d67951f54e7026bca5f53bf4fee6095cd414764351dc9c7ed699867c8081ef7538aa75fa290b)
(pk 9 31 0x117a84afd428bdea0142db6f02ee191e0143c91db5d15ce1909d82a297d077e8aa75945225dcef9d688d4ee4e436b20fce03b6f23c2d9c3d63991129b5196b9ce77c0bfdd5a55aca8673aadddce4fdda9c33f3cebf47309db2a72d59b85b21cec1ddafce223b71847372addb08b1eeed954efd449bcd66b6b54e47249222bf6a837ca6da1c2179c4eaf5f82cd62b9df4ccff0b42b93a7dfae67ee9cfdb582e3b9d81381f0639c4e87ea36ce6c36ca667a57e3790aca9f015390e342f2ba4a34040089de58b2add96db298f93ce73d1d12fd2faad67bcfda74fbedbd9b8de5943d149f0b69374cdb2fe0ab76c4e6b4fb02c92fbf5aabf215ac768a4e85ff66b7efd526ea71cdfc4fc6a942dc73ab3f712c36ba96cfda94619bd0f2ad592b6467f49ba7cc58b611c68a451722cbc8a5ca43a1ed70b62a024349d3))))))))
(br 106
(br 112
(pk 7 27 0x1cd978b2d5ee7f8e76e3febd3314996faa3b939b6ce717f4b88739996f2e1c46e4efde2146be489fd48476662d7caf0271ddc8a492cf9c227d66bf3fa5c7e433e8ed7b70e27fc788cbe272c57b45cff5f8eff6451cc65473d2f27d4fb88fcbefd3891b52c3186ae30cc78a2f1e33fea8ead81a5f4f)
(pk 9 29 0x1d9f44d1ad53fa5c45e6ab98683aad668a231f4af967ecbccb3f38d96262366eb15ba2acc09648bc55e1df661649cf4a15f49f5aac1a2e3fc77c5cb62362d56713f1797eae1de584e9f073aa22fa2f6b1f9189fbd8beef8faa5088df2c67731f7c5e3f3ef11c386fb683abce7e46b628cee3ee6a9cc2c61a2b2eccda2ae11b89cefc04b11a4fee623391386a9228743d15561f47fb44fed6f2570340437cb32dcd7e397ad98371a5cc7e21f2d4a22e8770ead95c5153acca5f1f3435a7dcf939ea65c92beee64731c53e13e7f966eca56b9c7067d6b215fca3d9a5c6591b5a4fecae0b32ddc732c89d332a1cc9fcb087e3157b9d8bc9a7e020b2ba4e98541df55b5b545e57390ccff1531fdd9ddf8f323f6c8d396a75fa7c4d12d32fa79247d35a890dcb57d26d2b776732d98f4cd7b70ef2adaccfe4f62ce6f76b05b4c3382cfb7e06cdc24daf1f99d0ae1c6585aee4ec59f43ef2c77fb017930cd12726461f584fe9a468388ed7797b911794a18642f13a55ef2d77d22646f73879a30daff7249b7e1fc4ccbe22fcd23295c9ecc239724b99e584ddadd5e2ab371227f6167919f2f773f6ae794ffd))
(br 127
(pk 7 19 0xacbf7ec28d21b9af5aa7d42829d67d5287eaad62afd6cee40443d9c87c2ac5b7fecc2238ee6629585fb22295fb7d8fd8ded53ea6bc67ed0e19d76a54ba7c42accf4a7ca52ff0809f643a38a0ace4f9f42b7fb09df4909c053cb30109c9f3e93)
(pk 9 24 0xbb220b7d7dfd9c956fb43cb2adbbe1461cb9ccef7f6b32167f7088e32cb3567ed8647816b1ef3987d5752a694471189df8bb32ccbe95473eeac2386ccd645574f309647dcb30a7ab627ab9868e6ad8925f6d63085a29f44efc577efec089aaad3e2ed9d337b97f84e67baf93c4d5b11c05fe55956e61f7662cc29fe545b0f2c023630fff7b8ae1677a7a5c3203fb3b076d6292fbe9144d647cb3befdbd5470ec2d14e96c49272ae3ff729e5993613f0fd57aabf1151dfabdfd8b2b0e3f6afde7ee2e19adb374cc7eeaec4fd91c7e95c16fdd5aec574f1fbbfc2133677a88eab5365fcb6109eccb31126558fc2751cbe237f9ccac66ed224e2bc8e7677ce68d0eff7ac3f2665bf6069113e8e0fe49908f33047f6339fb65df6205e10ec8c57ad55b4d4877fed951d1a93148a328d218ecc343d5efdb54cf7e7ee5c11e299dfc3e1b9676b114ba8e3b3ec05846ab39fd851aa38ec1a13d98ef8fa3e8bbbdfd8569e16cb4902e667f80acc7eae45c77eba95fb3f6467a49e166be6191c46fd9c9d8bfcb65fbe8e4fc2edf4163f11994ff9)))))))))
(br 98
(br 174
(br 156
(br 135
(pk 8 28 0x11b850a254b8d27e42eb718550711dd4e3ef259df6d81e29284176a81e329088af4ef9a7f67326ed0af135873357dc6ef4cdfb399df25b9c8c4b41f4cd35e9fe02325f4f2f50e27b9cbc4d30ee3ca36817fd8a75b2d847e5ec84efb8934e7c33322489848c03ee745babd1166e7d906893ab68fc56ca0f1abacdaeadd0be12c23fd31c99f23c8aaecefa0eda590fb9b847643b2b6c0f398a5c42cfd9b61242b91f604c197943c60b1fb90b28bda67e424bb15a8476d57eda62f71f9777361f9ca0e4b57738debf602575d)
(pk 8 32 0xe34d8babb212da54fa6ecb277dea293051b7d95c2b0756c65987bf17536d21f61fe317b549a04cde74598b7a17b05225e9875ec8aec21608e6e864d5f3a80feb2ba127fca0a8a973a585d596851126ac8ecf28bde71d091446a2c23ab6c155dd0a0b4ebd55e2ee595c1e02fd402a2b8605a68bc0ba0e1f2129d25efd0b7447cb52795d21d0a9b45bdd3190f37a49efcfb62c640f156e9d4762557bf69d799f47e6edc4c2438d1d4856730a0e049a863eca9fe7a43cdfa366a77281e77dc72c572903e5e7ec99f95d17b1b364cdea7fc45aa6bfd8a45ee296e48495dc69d149fbf25d12cbd37ce1d62a34cacb2a0277c1f30a37c9a6c2cee71fb07e68ea0fbf68d2ce137671f797bce65d7b88a40758039736199723))
(br 141
(br 206
(pk 9 26 0x4dd9a6b92b9c6144dac2abb39935834f19bc2aeab6127f76b3be5771bf15725b2f2cce44cfe3fbb52ad2756c3e6f7c25d78a4256ee6d6b37a8f65ff127adc5fae1d3aff5a2b013562a1d13d9ca293eac0907ac78d772ad92d7e032b9afe41f03c1745c18de2e896854541c046897d9566d654efba0bdcafdd1695490eca11cd8c7baefb00e76b44ab214b72792e0c1f39c84447b9d68c976739b25bdd0b666b5ea4380daa4324e7bb99af20b08d57accb26194dc190a4b1339ae8039b920bd759794d6650fd6c0fabf19c434496d5179cb882f73235f60d5e572ecba9201a692deeaff26e9542883c2b5a1914ba92e3366b4fe7174e38a5d90727b485134d791505c4a07f5d8282c7f8a25b5c6e2e846948daa5712a146525967f2f3890c559582b54161bb9e6c93b473f4759b5c417819f64c65149e82dae840b6bbffdbddced57a88d09131fe15fb9a259cc6c23af793fcade53f6ae671781ee2599af34e44c5e39abbc9560f0f8472492166bb2d25c40f2ada4f75)
(br 112
(pk 6 18 0xba6c87c0c0f5a48997427e5b403a7a2ce6e5eb1ea11d62f1154d38d780f4bfb2d62a63d3c74b5ff69b)
(br 106
(pk 6 15 0x2292c5566d625d59097f1d914de45d79a11bdcaeab655f8de3b6b5987c9ad7733c95dbb3cb87da4f)
(pk 9 28 0x5d8ee72848fdc72cdd92cae03558edc6fa55b07ca7da0e40c66154336ca5926f3d136b1793eac5d3f26c17e43f9a2ed6cff3dd6e9a8a0b56dad944e249657157ba1f6023f59b580dc5972cddbe9893a2d6a4b2a08c0cfe1f0ffc520e1f132eed108e4cacb1db566d0956c1f152e31dccb5db6e0c3f3ed7e3b6b62cce4d851780c27c58292c7f6b0f8f2ba9a025fca59b8a5c96e655a122ec56bda33b582cbe2ee54fd900307db4647e4b0bb68bc79060f445ba2b05534f60fa140f2599c028ad6f120348307a1b8880e4b5372ec6402adf5da9214677bbfe0b5bb2b5af521e312130e9e85a952bbcd097a22e3147f6b5eb5c5601934282d428aaf7d6e0936f1621776c1fec3ec155d174fd76b30ad1fe59336a1c2f6de259cd84cb2436a9155cfdf94d856bc7e714b2f55b6c83e4b059deb612e3da6beb03f6659e5852cb218fc965759cd62c9f945d80bfed424cef88b6dea0bfceb9ee4a43a0e42769ccf29e4515e28903d66d27132716bb2c0c13fda5cf206cb398ba875984d5dfe3cbd534992d0a256b3facd5e675b9fb5d8f7f3361fa1ce64dcb231b))))
(br 121
(br 171
(pk 8 29 0x1fbee326d9ab22ee805484421b57d6f281718bc176111c0f02ffb2f8eb6552b30df7e56d5cd73a794f398c854d783684aede8689341b71916139474fec791b1598f5d17788ba1732df9cef464d9ab09805db366bfddce3b883bc932f93d25a1e8d12a9cf4b89ff7edd16e943acdb0b942bd2a41f9c5eeb9de94766b4500ea1e283be957f795b1c3e5f22a571bd3a3b0d81ee73fabdd4bd0b0177a7956dee999273be250ddad5dceaab08447262bb934ccbe9d1f82cda8d1152d48090e58726f1aac1e8ee4d51c1e80866735793cbe43ec80b3c934bade4b77b5bac1c26ef8a05ee883bee9caeeff9ead62dfc61f932861e6bdd1875e85cbd6b085d296f77b8d5ddba7fdb3c441cd13feef3bd3)
(br 206
(pk 9 35 0x148ef0daf6cf2e62bab4d2690e9be1cae39750ad791471d9eb60dde1b870bf88aa6caf943a3ced703468777f0efc389bac5ffbe3fd795eaffb2ade4065d35bf83c9b41ce655b9323f7ad0a2ae6b5c0ce3ea67af25e6b5f579aec19ae03fdaa2c85dd484d7c388ea45d654de303cea399ea33ebfda663983dfd664684a6a7493a24b3e711f5bd45683a28e97ed3351c26e3b15bfab6438a8e7951a1f6fe469b79710786dbe7469cfba21776cb068931e2b0dbca6c540c72ba007fdb9571cd34ae9b7960c54ba5f9cc0d156f38f45888fdbf99d66d66bc6991cd36b30fb722f79266baf35c69c72bad0e77314695ccae99966fd1a8a137119b45fcbfe3acc785dc55e456ca5d113b807999080288d093aa6898ee71b9b64c78aeafdc7503badcd5781e2b5b90eca5aeb1cc5ddeec189fc41b26f1b890ec1a288a6c0c9a75572bc07de1e99ae10fd49a8aca9dd726afddf06647d61bd3426e061dfd74cd14dd92714a42fb1332f5d10d42fd9123788bf0dc36b7d67d88b88a45fa67a8f736219d542297aacd364388844a974598a3dbfe1)
(pk 9 28 0x19d6fab286da622d743c3706e23b3716eaf708ff4e35ccfc9ce5e6103cc80f70ebd190bf0ab6b35d197d45e225d0dd1416e2e644d790a0875c449eba53aaf4168a0bfecd632af5ebf69e5ebf60b6ba9cf48ed0ab3bf02c5e854eafd5eb38d35ab9357a3bacd5ed6e70eee72e9fb7572d9698d6bdd32ba797ee72626cc866b32bb5bd44f7eff7c9b73131dce2ea7efcd5eb9da7561cefcd6fe2f134b97bb2b323252de13d153306caa772b59fc1b8d15c069b724ba2a6cfe0319c33e2329a03dfe015cfb63fd96d165871c4435520d9fd8f0039b4d31e4f05abd7a2173157fb7915f298f59ba8e67f73a6ce2ba2e8dabd66dd85673797389f9537640301e533f2e3f4cc4a8d6d8d836e657ec9d4fe0173afedceb230ebc51556adc1626670cdea43b284e6d3566574be991a286f6cdea2f05e129)))
(br 171
(br 120
(pk 7 20 0x2f55cbab72f8da749eb052f5423b5ba1e1702e164d824a18ae94a7025ed598484fa89f79aaff8d9ab7942774bd55a0e035dc2fdf652433f8e3de962f6eb5a9c271460e695c4707ad95b893cebdcd724cb8b070be5ca74f75)
(pk 9 35 0x3f61533d6c9e4546c2aae02ca94894ce5f16a2a5f0221fba6e689df333178699a4f11c076b8a32886aef49b659d2c97ec922127a2f1f924373a0299fa9e514ffb6dd284dd336aadcbd0b5fa12791b77c1f623f466f78361504e8d842fde5f2431293a1679671f7ee5f4dde8ee6bbe423f660d4e7ee1cbecf66809369e01bf21c57ca5fd6c0f4245e06ef44abb6aba2e5b9a73178099d0974a4f06c9e0d1839bab7764d90e097b97fc957de4d3d50ffd8fddf961d6abaad09d93bdb2160ae2105c4a43aad437a3f43c5f24993a2a2f40be0cbf35b274b095b82e489337dc2587a2a67ba3b825d580947574cc8a9257bfb249eff22fcd9fc4ee51b9ab70ab9a4d940f0580a1f8c1793e21c6f4ce21254ae7fd07caf527a349f98f1b69775781e2f46d3764d9e94771fb10d597aab4d02136ef7a74ef4e92d7a7f0192ba3882e6cbad95786cc8ab6cb062917ba2c9e2addef4cc7719715ea2abf9c6b922a51f2c65c673fb8f0cab998bcfe74477f26b9d450593c36af7175))
(br 101
(pk 7 31 0x17c9ad2699299a350924e267369d7e7d727f1a73d3be26b9f23f6e48e7eddfae153f17863fbc7687a157a060ce6c64ef8a4d7ef9c770d892039ba67fb89bb3f64d73819fe6b699d64924c9cef29a67495d0ad38bf9461f2ef1b127f6ae960968b3759a47ec21b65376e27fa5d3675190b07f359e82d36c7abd3fd5b4b88e9a573b89bb3ef996199535ad6031793)
(br 213
(pk 3 5 0x59bf86da6f273)
(br 181
(pk 8 27 0x46ca2972430dfef5b5c23c53e8e666458d277dc466934475e21429d734a8f5019fb239ae71d4c9f5fc23bd17889f2ae1281beb9a83a350f42937d4b2792f3f66475a75e8078935819fc472435e4baf1135ae7f6539058bd5e925760fbf64237979f44b64e632bd2ed560b652b83c579095fab809ba0630e71d459c646e63fd7760c03dd41643c9386bdd326d9832067d65034591942bf837b36b9a686019d789332f06f540a7d5fb6e88af5c41701a18c9fda62f926bbf10c33ea2a293fdee228d59b8b55ae1784430a5862a141bb3808ffc59b85f331fc365717abdc5949a86e77300b8eca9c0f5d)
(pk 8 27 0x2a34d9f2cd3b373b1602972b9cc162b87572108ffeb950192493a87bc5d8d80407ac6bbbd7ae7110d9560d36a11f80f90f49f634afd98ce3ec08f495219df282d988e14fa42a49f967e4b3d3052e55c67bfcb3bd9670fac8523790d9d4bee62cdae432bb59f6bd10dcaff2c061b3ecccb33f64735e14d3bd3be3a813e95c7f14d711d7a234b9f4bed36b286499c5db32bfb9414cef546ab6bf43d2ef71bcfbe3f69af4ae8a165f8dbc8adbb9a512ef38f3aafc3f236980bba54e595e84dd0f112ed59665d1f8cc2abef5cb26f9ccbd61ec8e7d0587f255b4b80c9cd))))))))
(br 182
(br 54
(br 143
(pk 8 25 0x6b0d8eba7047b5ea0eb3011d76423f3425aeab0eba7b457ceaf41743cd22b6ca0a995e06a336a7728862ada65a36c87ea6ab73a15745d79a8db4eb9e0d2e65c467d2199f9483b4f7d333e8c53ab9b197ccb2068fc5287a8c67253ca994a6b087dfee12d5a74b2caa3d7057dfa611b5e14267af097385646855599baca1efdf4a17db2ca9dd72c8acae1a976d343f6c12eb8d8be529b6cdd42342609ee52a74461ae797e55a15667d8ad017d2fdb9cd9f3acfe97218e7753f3c907e623766f453e79e60eab5ee51660b93cbdc7e799d03dcf0d9d6487482de0f3c93a1551611eba4e798f1da949ae4a4949d467b307ee20e16f3fa57edde84aad0f3a9fb1fbe931e0f44a7edd4bb21b935e5c43393ac120f38bb20958d1641bbbbd0d4acd)
(br 171
(pk 8 25 0x2e1fd6f32b86f213c60787d4e7f2de3fd677abe997aba6cb4d0e5ea0f56779339a07307b60073783f7af73a54e838585603f14db9c213343605ebbd07dceaee54f304107d6a717acc772382dc74d9babbb9c55d4a620e0dc679f3b88b0e042bba995010af99b39d0e5eae9836b2990e3f17a9dd2b6c6f05d07cdc536b41eac5357773ec89b531f858abe3753c90e2f4de9c926983e2f53ae780fde86f3fe0ba4e99acfdf0ba84167480eeacdcd3e23aa9817362b0f)
(br 185
(pk 7 19 0xa8b01d7acdc5225678aeeba0314a35257ac9cfe87b5e34feef66e49da6bd2ed25f4b9cd2293d9aea624cdbe8962f43e8c5fb3c939ecb216c075782e07b371481f43493e8e6b3e77505e86722b042908cb4aab1055e96f17a9ce42d9ec0f81c1a574a8277859272853cffb)
(pk 9 33 0x3d87356f70f91a4657655e8068739f41348ac3d8eb4bfb30a60e6bfd21b42846ffad468d2590c7243ba97a852595dda9d22588d7aa32ba356684f3a0cd2f486ba5ece87b419205cd8039a7d7276c99e165f0cf9a7b39afd2ee374a0bab99ed94ebcaace6e4eba73bfcadbc80cba039fe4d73f33c83ca8b4b2f5517050f3cd0e15792b00ef6718f6ef21a1f363cf99f51a5d35ab87f36974e92f28ae33f90cd05c3936acff39d47035ec56732083c2af23f9b2662f1faeaf649ae3fe0e9a8c35950566d9a7406598cce39b36ca95d8e35db520f0572d774246c390b6559a740f1dcff49751c3eb9671aadaf66b5464d9767870f5ca41766e8792cbd4315a087d4a058d7975bd51aa31f8bd7b3fa741f3d9750a534120dce03d0ed4d3712dd403af6560d2ba52f4039ece93fee8b14a08afbc052374dc1673376078485f8f49b3b80763d05d462915ba5ab248f684a1420ba5fbe0760a3f429bb17d3746a8ca6e94495efc8eec14d6869b429598f6ac3dba8b60dd390535c80524e61ffb))))
(br 104
(pk 8 24 0xb1b273bd71925775d175fe6c83c1f06d7b36577bd9b20d7b66b1607abdaee1d27bb755e9cfe98db3aa9bb3741e20b9c341d0f5e92d2e5e86f596697079f48c231d75d7bee2f6e23674ae910c894dcf639cf7ae03875d70d94db7bcbd6d16dc1c791b821f91f18ea3d77bf43d108d434dc814e3cdeff10588280e01cf626ed10f52136f6af41b87f19fe1eef67300e87805ab427f63587c5d4dab014de5)
(br 78
(pk 6 22 0x9b3deb9d27204a0a0fde6ba6e697cab6d0fb524941e24565e8daf6659181f39592f61e32777ec82a43e9aeae7)
(br 44
(br 62
(pk 6 22 0x598e48d375f3c5e7fc1b2ee04bf641f8c1e80d05a699cff5ec46075772b7a92689fae59e99c43e72ea01c3dc1c9f121c4f6eada8937a84896795ba50a908c2a54abdd4bb0f41)
(pk 9 29 0x2f9181c9a5d0073d9a0ff18afb93c6f11eb9de5f430a977c91378dcabc77cd3eb373927e98cf4eae27feb9c8a9490188c9eaf66ed30481e90282c344ef0f5ce7b2ed5e5d152267c9ecdcb0e93715cbb85d8bbc7aedafdbd49e7fb8b9d5e92d373e6bac835a545dcd698bd5faf9ebd8beef8920ecf2b0417062315c1651c8fdfb1929abba0a74ae2f1df0750906a6e1582fad07a736d3bd9ee3432f89ea0ab3025ee32fad5797c8307a30e5939983cbd733dc75b156d71bce3d4dc867f2d154581383aef342b7f87b0277a0c48bdc19183a7bd978371030abd73dbbd074da452eb8fd2138f11e0c1f745a622a8b711dce442eb9dea63f0abd769d99f444e630e038395e1f4b9ec3d81159075590db409019d25bcb203e6e719bc3f3e83ee27fc0296f1a2909c7ba2038acb222f5011be25ce2cc13270e203807d721e7e0ce3c6f2d139b69938aebbbf6a19b38892bee98780de4f73aca259e9b152cddcba290b8f06f53273a47fa17ec166249e02a157be736d9a0fb4cbae73a6f4ff97c9b223aebbbfa5))
(pk 9 36 0x15619d4a3f25a757abb1911b527f5901c3735c48394ff2087db54ddddb4c1a9529bb2708fedde60db5965d90ae566eec6903672f7cd8b519de1660fdcfecf41f32c8c7e60d4ea1fd9fb49825f019a60dfb07cf3de44a0e03fb8fc06024983362ca9e1214ef5dfc4537177c9fbeeef59395e0b6392ec4603e966bf682ad8ee5d22612027fd771839a6936806eb0f95de6727311f292e2799b367052e97f2852aea2535049e929b0588847dd9fe79654d82d5dd76360d942ef41ddda1e33ec8ee0f405b1ba6e72cdcae03a94ddea8f4c133e7312039246d82ab62503bcba2dc492ad8877a2d80775a838af927ecdc56ef4de5367a10541c35233f87ec6ef446e3d2925c76c82b241c7a7108ef7bcbd8495dcee8789eef89225fb41386e4fdd58cb6d37b3750b8a0e03d3e0ca8399a2d81ac15365f5992dea435594ad3509f4ffb37779cdb567dc4c9c0702dcdd9cf2b03e03f6b2dc78c09bb4524ae2f0107dc78dc3b375a53bb3babc543ba0c1b84a9d8306c0e5987b5c1eba956a742404e65f719fd7aa6e41ddd80af4a565d3598a50321f2e0390f0f81f0dcdb5c5ec34bfb0655734faa76bbd59b88c1f71152e7c55de7b387e7)))))
(br 190
(br 54
(br 217
(br 111
(pk 9 25 0xcbac378981f4367993a088652d057320e0c938e31b97f377a094c03e784d2e7b177a93590d415cc97a71294cfa1ff642b2a7403d33f2432773570df9b8fd938a67c3c293cdcd244a87b374cdea961300c199bba4e45fed94caaee5b77692d6fa6b018062b6aa5ce14f91c8597c1f21ebce3047299bcae0dceaec2ea7612e679ab0df9b995e764d6a18a827780f9e1e72aefa520c933db2651b49878bc3790107d050f45d30d9f21f3c9497c07f4d4715ab4f2048b363a4749bd0c7df2750c561597509091b49087095d00ab9e5a4bf977734c941b2ed0905c849bc0505fb39a0c92cf6543ed329943e791976f7e5dcf3e55477b88d365d35b6a9809031b42e49fb55ad95faf806d20583f04436b8532afd42596bb371560a9b24e29019750514daa6927d30a29cceaa410bf7cd2e94962a11c17d1277a49d10fb2852f92fd70884e572da2a14ba15aa64ed78fb85eee710ff482b84a740d43c085302f2d37d6af9b499e52e9644a537d2218100c100af92fe635e790d5e5f1a34e54c1857c9a54ee320c862557cb)
(pk 9 30 0x3eaedbbb2cb23774e77c5619b6cf9f26c8ed61980f70e85710cdee02ba7357a9847ca69c24f3e167f856caae699cccbcaaf9d306cdd3342b3d14b269beb93abce416e24b6b39a5d093fcae9d2ec13c8aa6dc9d096baadee73e5de70fb3606299cfe48c29cda5c2aba2a57b719fe2f0ccaed3398569277684e98e336472584dfe13119524e9774b90674976dd6730bbb5368a1593697749ca69ab82fc854e4e96067b80c96af655edc62f0cda69d39fd2367ab543317a2b6803e7c9059cfe7d2e7f87864c96794dc13bd4c82ae2bd79c5b4a9246cdb947487a413c4538525b29955cda541527e7ccae3d8700c6c978221f275d0e75721c994c041684abc84e5d9f30a887f2af0848d111daa5834e8a57b51f6817fdf9ca3dd4fe97272be6dce167e921256e4eba7925c8e089b6525ca75fb74c29ff60f14b939644ad36b033870d165615cd997e90594d04830db999425e529ed7ae11cda6caae1f))
(br 203
(br 111
(pk 8 25 0xca0b6b67a6c063bccfac52345a1e01c6895043efaee2a74ca2543730e73c6f4b1e9659714cbf3a4b7bcc83d6d7359ec4a9709c68d28753fec038e89eff62ecde52a6cbe25e56a48743f8c718aaec968a82257d20694c52852fb96ddd80d091b16f0981dad2f2425d3329d21b8a72a082cd31b45c3797719f7ee7402bae732d58942b266ee4e9482c972b0192219786ab3b573906f367c2959b3734aac05d282ecf878ba799d73a086c56e6496eebe4914c2e6cd32fb2a1f69fb0e70bac73261ee5d66463f6f22a4caebf43c67e5da41c52536d67b2a420ba1f66391d20bbc81d606fac696cebd38f4bcdb594171597cb)
(pk 8 27 0x322807e9ccc7705a6d9b8f7e76a4a6d662525a5c05adfb539ccae5f01a99973df4936ca54cbae24a9a6eace45d6101716cb2c0d4539a6dc9c8c6dd33fcda54daba63d1a34e6fcf9c9cdc9d5e69e5693c8ce20f9eef53cd836d72974d4cff6c8e2a6387533394a52ee2f7ef9cd0a02e4eba4de5058baae4c10fa6038ad96f3fe41794c07cb0542cd98f2f9e48c237f94a11d6d5e79d90595cd39d3982175364d0a72d611fcf9fee4e031cc6b5d5613231ec579c024b3671d3b66cf24cda36d90a8e7265e13570a40ce2a67ed2cfd8a9a40f2ee5cfdc17276d5df3))
(br 189
(pk 9 30 0x1ad6764fac14ae266585d673410ae9043e9b739bb30a0b9d374dcd31b0fa7315a697cb9d368d14f5f1650266fe2523caccb90c5d32f9fcc0b9df3cd0cc14bcaea51d2d64313fd8fd80ce6cde6a75ce8795cfad72e9e94b88d2c0391703e07c98da2b89b3a60b617396e6c1b87816a5378368721eae11c0847e70a69d7ecae36848dd0769ade6296d125b4eac9a5286dfba704c439aa700fb4dd85ce515ae83b373865bd0f1e7e5b2294121d3b9652e79b221286856795c161f4cda63d88c3981acd97acdb1a6d6b2cdcb2f88e6b2025fb4da98596b69b087d9597ae00e57e66d59a58e7d70402cde392b35d648683eb6d35a52eeaa94e86db53629776849daacc6e2e956974a6850cd5e9b14a34373984fec5f3be59c1c4cf4a14ed51a9b14bf67b3b0efd956268665b94cc373d39f34839df158bde65d1494a9b26a18fda95af69b594369b1ec46cf717ec6e65b9c93b0abd94173fc0483cdb8d1a535d9be992c4341da6ae8287ef)
(br 133
(pk 9 27 0x124724b91b3d1608972b79f34e507d83e5ae432582f4cda82ef6792dea72921b61295fb0188dace6e89754d4e02d3332ebda56d4dae1f7f587cf4807fd9833ef88465ebcf1f7d9e536bc84c2dafa6b01eaa46581e9cda6886bf3b54e7d3d276b0f1832b2edfb778dcb3e8780f2e1f54d9ba1e4b591a74214afab3048786d0496da7363c03905662cd1854cd30d976bdbcfa33ec1407dad936c9059cd14066cf380fe106cadeee03483ca1a74c2f6802072b1a73d00ea4537335fb9eeadc5366bd4f3414a99c9e2ae81abc8efb4a8bae7078e4596b0dd5b52dba20cfb051ef4c0f3fc04be2afdf34e9dc406232ea2b9f2cde1e72ed4153bf6ddc05ae72ab6795ef77a95cce1f6c81e2339b2c8de77d2652a77f2732b480cd334b080a34be1b67a09cbf6a76c852baf50188ce6a6431543f28a487e4e30bda0336c5d0a6d25f2d4c04cb563dbdccbd739b9c53723987c735916609ac8c2995be973a086d9b8f6d7c2118e9d6438a25b5d3874ebcf9b2a9)
(br 120
(pk 6 22 0x987f6e53fd828f6af37808e3b48abb5305a484cba6fda52b0521cb29982d0a3d9b54d166805c494ae0326d5840a5280d85f4aad9cae0f83c2aa7caea5d56d9cb5ec43c1)
(br 224
(pk 8 23 0xafcc296b6659566e068e6167d46a48c1f93bcaed368d8f3b70cd26d7730a6c8cff1e58612adb64439a1b5ece48d56f8d5e07a9cd6272e00f04c25ccdb5dc3e07dad7b3dc0c8d3991a5c9a521297847e40f5784f8b2c67922f83e07d276769ac1f08ecce49254dd81e2f6d00cf203cb4d3e966871ddc3b68ab064cf2ab78abfcc296b9c48d2f9ca6218bd4207abdc9d1ac2e273c530d99664cc7bd55e3df38ac877915651195bc21f08d4c4d2d981f2f7764d2f4ac158514fa54f69ce2a77dc9dea07e35665324e1388d134ed159d2a720c4229a34efda93820f2ed9730b6b52fa4ff36945615f930f76e4e2ec0c0fb98d9cb68487756c3e34bbd6fc9a946cb877aee2b72701ed207f063cc994c0c6d22e46927fbc93e700c03b41f617766929fd3b26d4b5d)
(pk 8 22 0x3bc4a8233d09325e6615a852cfd817436bacc4a66e96a79a195ce9a438481f7ec6f5b8326e94214124e4bf30a5941f539e6864b26734d10ce86cdc9604ac97b6be95983e036b94a250dce65db092cb25bc6ca1018ef436159777829f49240e74bb0e252594a1b9ca0b5f3cfdb6a984a149daf796542eec378a7ec7329be58b7e104a0e0b8fd937395df4acc96eecd10d80f8297438eb443b9f27)))))))
(br 62
(br 152
(pk 6 21 0xa11cb3c4f69e0f52aee7f80c2a9b13b7a84e619b0fa9d343c6c960faacac30e0f7ec7b05db216c07)
(br 212
(pk 6 20 0x7ff604a1ea6ee95c6327dbc46c2d345ce362c4c0f698d874f9828741c6f448f29bfd8d160dd2a5cfa8979a0e7b2785b)
(br 206
(pk 7 28 0x13706790f9fe34597d12733a5c1aad59c1d24e6e22284b370262e41e6c3d68d8e960fb483b5d5bf60b767d0542cf0093907e2e237edad34e7db2072b0a9524d3d809d736f35d4255b14ff127d31b42454e7c54a0ecb34f65568234484b3701f3d0e1c8fa707a667711874911bf6039590ecb03dae848a9937)
(pk 9 37 0x2134274e9af66f41d15aee88b3ef2699bd66922283ab657b79c88c7b6593443f98373ab3712b9c8ee495d309184cf8fbdbd8b56c9e14b6acf93cfb3d2033ea99092643d5c163be9ea556508231ab5d4b636839fecb559c9503238c994c162a7c8a83e838da28ee71f0f559a236f1bfd865dcc24692e88db377ef52cb27aac1f1770d4a6cbacdd831ecbf97706f8c54a2f241b2334af672ab07fa2c1374d242eeda21a5613fdd162342dbdd138f1dd9ba0e3df4a26c8792ab0397b00f260935a90acaf8f17b21cd4ba55ec4e6cfa4b6dd35f83ebd9e90dd669725949fec2419bcd4c53be43133e23152d7745ba271e039cb3741c7b78f5580a0ae0e158dc48212fdf3d6a2ecf5b78ad6a4aea6fa62f4ebf6691b41c02ab669bfc54e3cd646bdaac074116cc226213e59bc92f8f6695ec1f5f80e72d355ecb3c59f029a0520ad4ba52b37b3c553a7fbf636e89c7812cdd7b118f61be2aaccfd73913a36d311a0f0f78f0a66f0d8ba3c8a62f7da14872bd356dc62386f14e1e2a99b5cbf3a721bdfe4b91ea4da1f21e7b558cfd4f8f08750b8bed834efec2dede493926db7524dc3caeab07dfb890ba8703dc53a4f047359e56f36d3483ebd9cb4c83d5ec8e3cd543c13540f21))))
(br 86
(pk 9 30 0x6905964bf946bc2da268b9e6ac3474cb24f57749bb2cc79b753345d132526a59a65d30ecf2acee71a72755e9223417bbc86d12653980a9d9e97caeaee9d0f8ce062cb593a73e41f399ab5dc0307d3b4e0343d0ad1b7b80912bf349d56c370a3c956ce53819a37abc061b2e83e2317b3d2257d4c67b68b06ddc07e40d0da5efbe972742b888c26e5f2e2da5f262b5eecf409f965cddf5a234902078efa92b7389bcee7c207be96dd4924080f344e75731e2b62cdb5e79cf4360b08c23d4b3d960629b521b5d32d216129eb8c3245f4dd481e568cee37e14c8da41b7f8074c3d8bca6db7b1374c5f261f55996f36d3caac062bd6e69b7e9175f4f13cdaee28bf38239b84d322f1c100fdae4e9a1f196460b6d425a77eb78464d7324e13ced03ce73201e7a2e816980f7387c4dd6e2da43bf3cb4811d2db4c04c381211ea584cdcdee30dc5c8bc2404bfcdbd855b7397dc68ba4dc68d5f785e1bca87)
(br 186
(pk 0 0 0x0)
(br 70
(pk 9 32 0xe7d940e825bd5b1a58f6a4832f83d1ce820717b6883eca0b299a23b89a493777298db164d7339f5ed5616dfb6583d2edceef26c136f108ee2ee1a2dbd7b0326b28bc2d81ecb7ec1e976ab00a10b9dde8246848f248708d83e3b80a12ab00ba626f0e69396111c0595565f9b0079ae7698243c87d35aed49bb93359e990aba387da5d5ecffca6b233e9079ad97890b3636cb87815dbbed399b674ff598a60f191b87bf6cb07a5dd6c0faf8dab30145cd2e2799b11836535d1839b85970f07a5db4c12793ca6c1216c45fbab73842f3307de4860a051fb4def48464a67d69a5cbac19def3149f4f4805659daa42d54beba28c3acfa572ea2a5c0724eab65c3c69ca7b26da66de34cdbe962dfb3f607f68d8366f15d2c1bf315f28cfce32450dea63dae9b420b16083c5d7eda67fb16690148b346b378a6ea7140f975e5aa674dafd946c9b39f4d3458070bca743070839f30f04351525bc02bbe1217404cd01b6a6d9556d351e2ba56d1424415d143d075ec0280790e5a1cad8366f1c4de1f06d5d5600c05c45ebdaad7c87e3dfb2ee2403c3edf487d35a65d110c392968b53ef32b4e09a79684a1ce6ddcfd8429ddbc6f1dc68b06890b65d85c5da7)
(pk 8 26 0x2cb595a15e594acf41a928be2b452af2da5a9086fbf71a48c92967aa4e133d45dce6804dbcaf689eda2a4c2da57a7c48121f03e17e266c3c97137065314c3e3ec7d534f119132e08754ae6c01e94a578bb6b2fdc073556a73fd0fbf0f72b07a306daad82c68b11a9bb371486e02736953809436a76f9b3a10d2e736d011ec5fb78ab2b9b456ba2e6de4317b53e3c54ae934ab2697e27c79754e2a41e812689569b5d8d64b3eabc8c9e1a72c831583e732792c02a2cd6d0839a3ba257b4eaf8573d0aaecba2f8206a495d11b080e8977a28f6d707a5430952b9a24257171905dc3ebd8a91b1de0317002408980d0715158a955f7c5f371a2015b447b438e633b881a4645e4b2d7b152abe7))))))
(br 86
(br 222
(br 171
(pk 6 18 0x21e8b976ac36872d464e563dd74ee21fa221ef630742038b62ad0fce39e2ebb268acbe07bcb065d84dc6f3ab9c7745d7b92ab6780ef36a5de5ee2b8749265dba216d5e2b3fa75ba47)
(br 80
(pk 7 24 0x13417174ee0cddb088c5d675ece96acff26fbabc0394d7a322eab01e79965df26786fd77450701cf64d0180a8f4c5371ed170b2726a4b9c4d46d357f78cfa8b2b00a78179771a5e416a367bbae3)
(pk 9 27 0xd328c0de64b05a4bdc4601b9964f3ab4122ec2f76b5995d7b05a480cc78acbeab799654e053a3f837955e1f34c69d79f4934924b2c8d9ea132f280eb515e468775329ccd7cbf21741f26d7011942517493aa787521f5ca10ded319da687d7286ac30e7fce7c21410385b01e91ac8b51ae135d57c635e12be50b3ea5635a43924b99d3c529ebaeb31911a48fc879e1d4060fbc9a47b1d72b52f7495280a12c1b8c7e4cd321d564536cde5935f52caa12868c5384d32b28cfcd79700aad3cab424a8bdb1593879566bb748d4e4316ab255b9f0f6879649b6f0eb0f424be30e43e99ae0708723f310f59290b2a68ba28b621e0b29a74679cf212f2351ac95e660f3c6648c9caf2c07c17aed49ae465f79658de55ee8ea0956d3a6d46f2cb0646267dbbbbb425f5a73e61f715eb5d486e2e096b5abca6111f18058648ac39bab8cb56ee50b5f095c4387d3a02c18de849674c9fdf34ab359ed092ac7b45df5a0f54315ea0de0384eae28d16fad1a239baa85ead4a126be0cd67b31eb532f8cff19d9663c6bb9b2caeb5921ec16e286fd742564438b5db4963d2cb06f70b77b08f164fe7)))
(br 84
(pk 5 13 0x791cd5b480acc96dacf1adcf99a6b7f1579e8767a5d)
(br 214
(pk 8 26 0x485b668abbd59646f16fa712b09c6368a69e783661cd33b936241cf2ae9b45a960d963875dbe98483d2bbf386e699604399abe12996a6f72faf7a62adcd95347777b4c3e739355b03706a371493e9a6ce2f0cca3735ecadfb8097cc1a8c072e132cd355cd8781f2bd783e0b3497d467fb2eba74466b9166e992771492babc45d3cb2ada70f6a4af05b732ba49dcab34b8e79572e4de77508caec2755581e879cc77715ecf35d07db673e56a558167123f235c8d8b2bdec31e46bdaf9fe6b4d926de999ec3c0357b165f2968c9b9e4256a38e6b4b28afcb35d5735d4d33c9194c1e316a6a339a5cf36bb4a696acf5d269e5746cf3033db26caaf0f82324f3404d68a1f0cf380e4861e7f97416bd84b250965c287)
(pk 9 26 0x28cab8d30673875c462caec73cf1cd86ccd511c5115cc9a4b6c8bb5f2c93b6689b0926df92757ae8072ec6c16ccf73042ecea8abf9a39936d71235343ea35a263d177aeda5a2d692e8b6debf41d05d15bc73793b9acaecb6d07f28cb8b837072ef4c6bcd1194701da6eee2f4245d3490f182649c02a288e43426de7afc718bba7d226bf41db5b7bd525adb6dd1d40204c5c36eef3c14c5c3a671afd66e227d166b0e7f494a668d71e6e9d5a7d13746171fac8db31300a8a5fe59856643135d30935c7ba9a65d1c783d8bb52e6618aa4dd71dbccf368e100a733ac1cad9259416e3d9607d71178e0a1c9e3a9762ee2beb45aa1db4468b2ee4d177148741c02b68ebb5239fe36d9aec7915ae849ffba22ecf8362f9c6ba6b9dc88d1ad4a96dd507268d8bf57b2ebe990e344753b93d6d877732439b95e6bcd1dd76b526976ca72e72d15458d1663db6d4a24771770365d65abc069d0bb17296e691823730f8465db9f09ad10eeff4121d6a4f545b2c50e3e2e5dc6dc5e3177b5ba6f))))
(br 186
(pk 0 0 0x0)
(br 78
(br 206
(br 112
(pk 7 21 0x1fecb4d39b1632db2aab7a8cb0809c8d19b16fda4b16af37127b6a189bdb1770f6cbba1c2190faec5b6db5bbc633d3875b974f6d50cdea324bd759918073ccb3372435edcb24d363b8dbd7ab183439223423982497504c774121d6a177114527b6aae2e6b08c06265292d17578cb8f5d049e436d15455f)
(pk 9 28 0xfe39bfd6ea52a84964f9a2a4e68d66edefac888f1e392d44eadeeaf65accab8d183592b9a6ec6937c5d6e7bacc6496c2770db7f75e238d5a4ed1657613298bcbb715d04e6f19c6395922f8329ade6c3496b34f6559c4dbcbf35aab07dc75bcc1717b9412be3496b2e374774da26ae16e9fe71ae9c345cda02a1c29b0bd4730a291c91ce8a58776941f58bc36e33a287012e671b33a31ae8b48444ba9b2317ccef3727391360c52233fc6134a75461b3d92c6f70e239a923ecaabcdd59f122e5aabc090db75d25faec2d66e5956b79b03ee1d5b4eb5534540725abd243751b2dda81f658d75b3a5bb35c4ed4534dbf06736f325ac9368ba78b352966533d957ba1ecbc96999655e4f4eae9aa0059ae66de4db3f74957853c4ddcb275745da781f4d9b430bf3da6df496a65f194eacab0f8de3dcf609388d97e5991ba83dd9b5c1c3a9ed36e68ba1f5c3b5ab13dae55aa730bf2cc18195d3a279d28bb8c93aeab6af4123445dd24f57a346f6a4360497671e1bebcd3583d9535682871cde69d150d9e6d2dae2af65ba95626ff1da8068b9d50e4f426b2b72ec8c5))
(pk 8 27 0x36c466b36c4356bf307ce5a946e74682e03d375ed5e049b6870b511eb97566a6ebdb8b76acabf3495780cd983e721c6f05c070272c60dee972caea6ca55ed1236166ceaf43d961b23750f7533f80cba33f38caf68dd739cfd5e1f1b7f390e1c5fc3e6ec16fa58b05c04be691965a4baa1ee614e7f5980f5fcc360b80e83b74095d875d709525c6574e80a25560bb748978f5905565d5479617cfb114e80aff2c1f7983d739120939cfcfae4f1ebb9a2984a1fc869b8ee925d92751a24bf83b74440705d7b393ee126c4cbe3b8a5ac3643d97aee335cde55aed7b61296281f2ac4dd5b4af60ff8f3fcbb1ffa902b216a7c7b75742714ea60cbbaf7c36e74f))
(br 172
(pk 9 24 0x45cbe70e6bf9cd9fc03cd4684c01e8f565d254e9ae964dc4934c947a6da7153093cd752ba08bbce4c5d232984704d21b1a7289505b5fb652588d0a079a8d50825268d83837d163b524fa605b9a134d795d2580982233c8d9b68e79ca484a54d46a08dc26164d7276d659d39dd4de4169a7a010d9c60bcca646cd69a866c5f24e1bb882fe70f7948baecff1a48d049e9bd5646e9b6bf64710cbaaeb50f6e2d771e4d13227b899ef3663d820b19e7473032c38ce68a34d2c590566296b469fe9d2597f2a24d73255e986ccb752bdb9e436d336bf6527184809fe71f76515667e1c369a75a1775d2cc863788a372ce2a10cdb5fb2430497843ef4f59967ef89932d4637b281e791b9fb022f12dfbe3ae7ed5c6991bcc9b85d4db59b2d076162c75d730bfdb4aed7ce87)
(br 178
(pk 9 27 0x1c1f17b69767fb1645c0a6c460780c64291303fee84a4a758b3566b687b231c3c916d5bab0fb9a9bf26dea30dc64176b8ff7b9fdb5ea92327362c966acd1181c0281eba5183e5d4e92d5b4171e28e6b6f69777b805194481e3b9c783eae07e6bacb136b9fe7292f76a47702512da9d2583e82730d95edc03f34ba297c9fe5f03f36024c2f2303c969394750073c8134bdd5680646c1a35e7cb45e6fdf9a4d751ddc56a01dc7adf58d7342c5d659349af53aede724dd61b9d10b956bae20ff3692725d44edfe3c549ec961de2e55f950a98be55adcdaa82924bcea0782dabad5e3c6deb59b006ab2b92fc79d2d6928b88de5ae9a012f3ef33ab98d160259c54b6c68ba245fc790adda6cf29b45d3498bb22c1e96f5613d75a80325d16db5ce4ff03cb703177462d43f09038ba03c5f3846c5996362ebfb6837243dea836d6925fca2d4a0a1f792b9b6065d08dfd049386c93e7c3de506cbe8b8a5216b939a5599de5041987db517019b02c0f2badca6441b646d2ab6a66b8add8b7514176cdb292af692d051708c1e0cf0883d1d7ce87)
(pk 9 28 0x39f962cc22d4528e70bdd253379a8f5eb8b52fa8f2e692768e774e757147cb35a8d046436f7c249da07809fe8704cd6a39fbba514b88e3b6870db0607987e956f5eb9fe570f8d76d4307c7703c5ee257ca00a0438f7370809c797cbfe22fe59cf581fca4bd742e9994e2ca320301c3e5db9c530cf5d96936e3aa6b93eb1114a12f2ad8c826805f714e1117270fa1cff3dd2c7317d34f6b71129487532ecd207d56ec38099cd223e67ba6e5358259be797ae852bb68e42ecce7716b86e3d87b2551a08cea6d3267b5743d80ee2078cbc80b0954f5ce6c2dd01d4756ca5aa48b782f692614dba73600fb44c36e9262f9ce65baec8d0142d918b73a82d2446296696fa603795bce70862fe8b68427d81da643b862216c492ce6b93966ce3cd9f064dab5a803368282ce7033c8d9e41ec5b29d41996eada6eb0f8cf365be986b9b7e19e683e0703e6f17bcc0fe5f1e656b4381f01d1eb814bacaed551d05178dee6ec3a090edacb8d14a5f87c2fa335d0de624974e6b35b80f5c3dc6a6f9c0329a37e9416de249c83c293)))))))))
(br 174
(br 133
(pk 8 23 0x4b8545d33fb59c4d4c3c96159a2bf18bcfe32f2d63cf18bb44d828aab11718cb5b9cffee457f9a785b6fd90725b65348bb44b2257af844c8eed7ca95f57249afd95c730b42b8eb857e997db5216ee15e22324ff65794b8cb2c3bab9e7d8f55a7f7b69cf9a5dd926ac238cc52d520284965b224bf8ab98e69e909fe1de086cddb089c1962de7f69a822f70eaf376d334f2d84f7e74b9182f927157ae9fde9ae1db5fc19bd49e0cf6ab994bef7f2fd84541fbc3314eb17919b3c52e1f)
(br 105
(br 86
(pk 7 19 0x6b7273792fb4c0fcd2483f84466b83f667927de6edc4e36b92734aad3e1cb5c1f3eaace696432deb3348a5e41e9707d3e9ac21392c6426ae9241f58e726be77acc76168ae22fabc1f39ff25581f68cedaab49b8be9e492f9ddc447e66d09b5aba4b088ce72ce369a0e27c8c13c97a9c9cfc1)
(br 46
(pk 8 26 0xef2586eb3e972dc6e2b5095996ad696d555e11875dc8b2867792d2741c97908f79aadabcaed239edcb241b764b8e4d2b3048228b5cab0f8a487c49b4e152b7355eb32cb9fcc2cab81f4b4f0aa439638cad99c6c514253e6a89cef9a37b9c77da6d1de51f7712b78b3fcb3cb03d4f2de0a13a638c81525216bf795b0ced7ec5dcfa36b67c7730acb2db62cc2483f215d3d049611f6957c4ab926d139964f942cb574195fe482ab43c076b41c2720cefa11b32c8c57d73b)
(pk 9 26 0x9621a7c8f4b30f934ddf1a4efac4d662cdac46f24197d43875c4baf34ca4c3214b896ae5b8ffef55c90a3f7cccfabf6abd43346a4f139c4cae4b455fb5b89cacfcc7d95d1a15972facdbb13e760cc2ef6e21c24ef8984d7d5ddacf38483859a987817174c833cf16da484ee734c76f21393ee73bed057595dfb0584e7795edcfdd5827929726ed717309f59a9edc768a2df6b0fb8c84fcc4bd7119b5568a5f11b16c249c5253a7d339217ed8d677346b4b036478404d20f9fb7f8663221b5eb84b28c924af9666d1bab89625abacfcc7615d7dcc5727e9fbc4b6110759f7ed06f6cda4fc8451190ec1e69b98f60f907e40df7b68ec524335f939bcd4e5f11b4f8f1826aeed7a665b611a6ae328bc66192222fb92c88f2cd302a46edcf2769f73a6a2c10ae4fbdd8b190fb0fb4b9fbc837990c25b92cc4cf3c52447de7edc4276903edd83338d79496fb60cf0833d365886487ca9f68f34cc96dba7425c67334d58db0723c6f792c9ca0d6a34917c914173e4f)))
(br 112
(pk 8 28 0x4858479c8628cacdac1a5c299a2ba51dcfbed493d63d23dffb3711dd16dd745c69620e14f41c76339fb7a507484051ab34290cbe29229662cd0d9eebf70f8d7d7e61adcc9f42a593d09b89625ebbed354239c535e0e6b39f984b21921cf5c6509495708f4d656bc7a0f25e65f4fef3dcfef257148cacc8385bb096461bb5acf9f492f3e64f3cd0a08467f72794312c3e11aff11140d921997dea0fb59deae4f81fb3262f8e7e7691496574d5983d06403af6eaf2190ec79ee5711af8e7e49e8391)
(br 91
(pk 8 28 0x19639cb6b5092dead70f43684823b6cb9211b3e1cd1d8f358a9d916fc72b23f8fb97ee39d99a6ec4b3591e117cee611caba5cfe27268ab9846d70da498f6cb7739964aeb7366bcbe6ed86ac9707851116bf115d3c579fb2ae5ae4f36c9eda27732eadc39df3bc5463c885faeb37ed1e88f78c22371dfd49c5cc11a1fc836d712b5984c7bf8e53d0735dcc77687f29632ce6d227c923d790dcf296113bd2eac72db491b9f167de6aa5ec8d6d74b12ff617f1f51cc23cb59bc8b384aee1e6870e2f7d2c9e3b56fdc691d87fe422367327892445477c42f10663da5b240a8486d6608abd727b2d4e2b5c437bf4f9ea179ff8ed)
(pk 9 30 0x2e9655d98e68605fd453de27ff62625e171118465769e589704259708fd334fbce921a9f68d4b64d75bcaed37123dbb83365420b88d37047a93dba27b219273ec5ea727a231bce542fda9bb8b69372de50a3ddcdb60e6583c17d58e766a141daa55ed4f80f0b08a581750a0e26d3037a7b4aecb7111e0fbcd905cb517db4aec596ac20b144d9794fb888d97de771aee247b77662f180f0b29f393fd2de625ed2f8089f1394739b34513e73567edb452d32f964988ce3e250cb89fcbb7054d48d4a5f77b40fa789e1bc1b6556079072ce27fa663d663887c1fd2fbd969f55b648d3fcd79886167983c4f83f66e402723f59b65de23bc96f70ef72300bda70fc53e05cd13e738526e599623889a7b60e4282c7e0f895834b95d564fa666ec4e11fb5a609c1f1cf4c7b12c95e611f690ea1ef3d40face2414f9184b9a570593e0fb6d9f19c42f0968ed311a495c2fab3de12398bd4723b062a70e9fde71291fb05d73b)))))
(br 182
(br 104
(pk 8 25 0x27bf8abd6adbd566519fa7c51d3ef757cb854e2f70fa989f157302e6937cc6ba7c5e293de6b8c1f571aee30114b66ac5497c36f33fde454c87f4ffecbda8c4e4de736cfe1a54f88a869e39aaf05e69fd8aaad3e3fb1e6de9b65ae1d6eb9ae66cd072313e9f67acc1e93d5fe4fe3feb2bfd4f20509153982ca627cad8d866ab59b6668cef22a4f0250929b485e01e351d5c83fbbcc271973ed0365ec4fa0fc6659de6f3e39f6cfda699c589ffad36c169a41a0e63deebc308e41f6d7c329bae7edb6ac04ff17db4e627579defd9f452f73390d07145acbe63d3c9a466dd31ccac9)
(br 54
(br 143
(pk 8 27 0x24f475f025adc7350f14b06f292cf366bc159ad794655973abb91dd7b55a8c0f4eab635cd65578bc36a7095fcd2973ea091995ce9de25394e67cdcae7519fd3e05768ccda367f857e18a5e2d90b62321ebe43dc4a541c9f11b642de6e17f780bed23d2e7d7794a9df50a9ec2b0a14a5e0cca83f5f43db3073f9f68cca9d6cbbc462f5994bac6b4342c10fcbee4d6838d987e50247b07aeff717c833b24a3a742b2e878127d558fc0f59d3)
(br 194
(pk 5 15 0x7c07e507f5bcfa9dcd24cad69f01e46296ac271278ce9274c976b4d6988d2d07)
(br 171
(pk 8 27 0x4f9364962ddca575a1f148fdf0f950bfe5367452978555cc1a585f7b8666f4eed996cc1bd3e0f10f27cf33a43b1358b6575bc59d891e56d3eaf4e95fd4b126652693d50c04ae17083c4b066f5ec1ea12fdf2c56f0d9b2521605c9f7b80acc165382f9443f25721f3b67cb305f88e35f93a6276f627109bdf3b3c779fcafeec65b28e9bcd25c6e1c84b483d3bc098f2cc9fd918f8241af61513b9cee39dc7241f59a6a35cc5f4e84e4d25d3b88e36283d1bf756137de4a0b9ce663db28485792f7bda8e09d7d5e2a3f94c3e55ed93e07)
(pk 9 29 0xa6e16d620746b2a682e878fee7f6559507da9fecfe92491395d4255cd388e75a8546a566e7ec0ee72913e6f09a1eead475ecddfedd16bb1129d2a10b637b3c0766e35a7e8da736c5fae3fe9823c5b6505ce966e29327038de967ed1aa14d01e460a716c8d27f625679d2e953350d59fb4b05d9b87b29699cb5cb78dfde0b6e28272d76783ed34341cef3392d9e0393ecdd0f05d5e12e9d99ee348d61f3f82c279a2b47128abc9c9adcea62f7273fa975c722f11d56f5430bf667239026b89d5ef2851517f9807cf00f3a34b7621ded4614baf947f01ca4f373c913e939b89217dc8ee41a8defacc9d815c66f4b1ac1b57b8737882993bf7c527f1790ddd82e1f2bb3d4647a7567e3473040f6be5bc2db3c07d7258a5f49c3a7c55dda086ea379a75952788ab0f80e4b51d344b13a09cfec38f592dcac5477187826fb80f4239295292d05251aa39773))))
(br 44
(pk 9 21 0x1471911d1cabbd052e2f21e5b5c2a9d7303c5f1ccbf476b010f8a74fa789f11a694a73658a25fa31cdedb47ba7d357b219ce48235f012b6b325fb8c95d0f394910ffda7c8dcb073ab0f9481f46e52ad9e9477f7b8a29d01652197f1673c135dde920388c52ab144237f14a864b56e6934bfb78c2c883b97ae2c4750a7c520a48c32e594a853b95958c684fb92884f7f77b8f381f8207ee5655f3471f1154d0389e41a8ead8de722aab07d0cc583fc5a79338d6d8fa469bae5393fb70629c5477cb779fc09224a26583c4d5f1557a491fb5ae71f12afdcada7852a7ac5de730f48659d330293e5994e9f0074fe598b8791a0a845f838820743e494e239a6a5375c55a7d3c07d066f1637b258bdfb1dd0f289350cdb19722c72dc4e61fe250755c3c814090c3f183d38e3d59bbf4fbb)
(br 120
(pk 8 25 0x12e4df58d1675a9230efad16c4fbd8d133f028a44a7344aacab07dda955f5ed8b17926f5e712324a79c52de42f99acfbb6c8a3d95bc2a2fd188c9e9202c592d7b70eadbc9b29f1777b8516d8b2cb64b0dbc8ee0680909d49029cf28be177492b8772f79e329b90771112cb664dc961e16fca291291e378f630e090be2903c967d3f8e323ac76b8713ec1f13bbf20259878815e53db2d721d1c32d4565a90da123bd7beef)
(br 184
(pk 8 27 0x6e0a441eee84882b521b90fec73b614b7671e590920ca8274d4241feedc9c499b072f629776cb2fa79c69d5312bc9f546e3cb32f6c2b9461d7b19646f2ca4192d831eb964a9f13edd93483926d89cdb3a5ddc61c44fdd3741c65b98928cab3777663d4a11ea4bd996d64b51a7d3c15231b0fe2f2cb90d98f56ca50f841a7c16d51fb2bdc364cd64fd95316fa2f59f117b03fb7fb4d59b3735af6ab18771e593d7c5dc4fec89f08c917c9fe2af1524a58e65c938b59b376ca6b9996e2711fb5ac5569f5199646935119669378c775edb2052a6bf3ad1282d3327eacaba70fed)
(pk 8 23 0x41b2ecd1a7de477394f13e744f9213e7e4640a31fa909f652f91e5996b3e7055650955a776c6798f7241a4cda88d2bd9c89c7383ef725d44466c83c4fed89f13a0e07ca8c7cd35ecc64c38a74f84e84b9c6f20d5686cf71b9b2e739c720fe51a64a84658d4fb8a8d3ea27393fde07d26b60816bde5561ce7e55959e58735f3456f2c8c51daeb20f9ee831dca8a7c239d518661393c64ae0c4f94727c8d27bb10729b24fb6eaf6807b916764a3d7655ec51c8175d95c525ce139b296db048c8a996cc8309718f4ba8b8a9d96b2078aacd4632ca61c93b5ddb9bf6e3))))))
(br 86
(br 206
(br 104
(pk 8 32 0x39f11f39fc1f46a6a8e29ae11f3bd4fe2fc255df89ae79e04ef2e64c45d725b16af1495cfef25f6a41e8ca7946537ab16af05a68095c5e65b4914b0e98a313fa61b94a2f59b549784c2d37f1fd3ed299abcc79f6e4e2962cce3c325ab6f305996cae5f5f8de8ba78329f09dccd5f24d2661e738c4faad73f2759073fbc93ed3cb05e9f2b826533416138ca48def2e7da09cd39e495c161383e69a7bfc8ac27303d966943)
(pk 9 28 0x9a4fb9d7e07a8ea741c2be5739309f57d5984e79526ec5834d583d5fbb0e289ffaf35ee7d6d89c3f3985955724c245f9c4e071cf2674c214cd233593d5ecf03ccf9255b9b89fcafb323dc865d69e65c2b341c4fa3b3717c4ff0e8d34abd4741cc7b02b5315d11ffebd8962e66b11d18e7e253a479bc2339678e7cf962f9cfac4673c503d46a7004d1eb964bea7ab4eba2dd141ccf6c5967b09fab13ee6f749157348655a7f28473a139849beeb379a481fce6573ab9eeab3fc9f792ca759446e7c10f0cd66eb123d9ee44f9cebe4ea8e3788bf14a6f492590f0e98e656f9c735f5facce7576eed351d26e39a688da6e1c9fca4c0fb2d78a3ac9174d465fa7c84f3e5ad465269253ab53289c9f3f9d35645e739fdc8f038eed338fda32e313f97165fe33dc9f533dd9796cca045ffad57946ae59d1f5cb4a69a181fda478e6078d6f713d31a7289f31e57ab32a1ade17f8f523dd6f2180b178684c251efd65144f9ee1f0b13ec3aaf309fc2da27053d31cd5c074514eb7ad31e1382674d71cc4c4f24ca55b49901e9225a7cc2feb3579188527c122911aad84459d5359bccb4a2be7768c9168df5a267203962cfdd2464aecb27ce38de7b7))
(br 222
(pk 8 23 0xd73969bbb51d3a33f4d2163dcb60516f51e1068d8ed399c3a69a53a99a9cb28b98fab2fd42a31bd3a7209302ea4467cee4797d6237a680f72aadcce4270a20483dae2dac98f4141c8f509ae6f15a4192e65bc514279c46d309bee92138ad91a7f9c7755830f1a29ca0b7b429694132e98e1f4c534784619a13bc88cdd8fcd643797f656792d2e572680fb6740357db423c207ea4e733f2a0e3d96f43c46a169a8c7715d3e9d55b5396b5023a4a1eb3cb11b2ac4e4e6d707d6b5e37628f2cc2d68b8fdc69ac5a7c040c3b765295d368c3e0bd37909cc24618762d7ef552d81ad75ece62b4cb7fa34964f63de708f5227a8452b9f79f65b8e480fd1b9d17da73a4a6a8d9652a5ce68493db4161397d7e6426436ba8ed331f5687)
(br 112
(pk 7 20 0x2d53e73a5b3fc873ff23d71e7ae7f92455941cb73271a3c97726ba788fcb6d08c2d98f3fd941e96509a10e634070f623c5b1787f4a82acd6a63d5ddc602434a2ce2c0f411bbac87b7b1ad4a591ccbf158316a0f83d6ee322e58a24c048b58a32da2e4e3450901c875b96f41c7ee3278a38f4492bb29644383dba479ed8359f5b92d67a9)
(br 198
(pk 7 23 0xd289dbdb4d1507615888bd8a0ed3659bccf7271bf28e9e39b7595192169a2d093b26e51c5ebd95c397cfea3a6a29938a283b3cdef84e4f9b7e993ad313fc5cf9c6fcd383873f26ee36232b06b54d699bd6420946f637add09038cf71cae46deb2e223589ec5b13e39f925f02427d486a959187399dc273209f8c39329cb17c434a9ad3879461c3994ff16a5075f9fed316261cde87)
(pk 9 24 0x67b5cab65ac8b22957e29dce8c5b1172ade7932b9884e33a6522d1e1059cf12ede0b715e446a301f2c122c94667e504a7804a2936ad6f87830ebd8bca501d9e8250e67912b2c0a41a9dae4393c55ad75c7316d178946a527b2d67c3545b55e55936f07e74d743861c2d90e07048b59351655af639f16c77539900a0b66b3f8d3e33a0384f54bff3128b26427460953a4e3d0e232c23bc875c21652cea5621cd94ae9201428d3b1e80a74270a30fb721c469a28ca643e6d883e27d345fa65284b66938429473c36243e6a4b2a9d07d484f89505c5bb210872f8ca73cb2a7c642d74e74079184c4e51e116ac2e2135fa7c614fb4e8d666b9aeb34e972f6d3cb35e69a6b7ad289f1294ddda8e5f51a78c7b6e029a68735f527161745a488d35a6dd63de31af6f63f5a32b2d6a14c5bd36ea1e43e0e6bd99a6ca9f16acb2794a23a30ee23d4887e9b2fb9a941f8c64187526596839193ca543946234eaf64f13995a64ead5344ae3925ec2d9d17ff15bad3c7a6f)))))
(br 198
(br 62
(pk 9 28 0x354372949e736d1470fd489443f7b590fcf544b523514bcfd949fd07a3053973a11d6ad5259639ef1e9373c89d19b15328e692db61ffbe07cd37ec89ec23836ef276c6293d0f3fb55e48780a3dcccb10381587a0f214cc4ad63d80e7ed46db6211e7fa9467797a0e7f7ab692d33e88a7e60fffb06e648c232acfe26584ed31972162ca601407794ebccbeaf14a1eddff67f08c3f7b0158791fd85b41259fbcf1fb913e973cdc48da77e4e8bdb535e3c876a82d2e574cd7e0d29c9bc82f300a257edaa4f5d100fb79c8229f4d3909da762a896e7b2d46f3c97cfe32194b906999d2d39a13c3c7ee4216ce44fd8e7c9027320fafde45179a6b3cb56aa8da6354712dc880e369d231483ffb39295df1cba5071bc2e21c43ea4473fd7b7145cb551c58e99a70907ae35ec9f3a7f5b9628789d7e49ef07c07a1)
(pk 9 31 0x2878a0902af650b1e838420b8f601514270fe69872856e0de879879088dce109c78f60b8e3cd4c3d42e721d8f2438338dceb52437b2059203b3c27cbc3bedbd14e930ed54f919fcb590b9c2f3d865b509f237bb596a528056a85c52bf08e744b025882e51c3c2725e524213e61d0fe4b1038fb10fee1f1968710f6337f6653293e73494d084c3e981169ad1b7089e309d8515b4516c1852f202a0e73152df4c3326c4fdad46f67d458485c7ac4527fb72dc177909c52228146f22f3a6b4c9652a0ea11ec5b07723192de1e5bc508db5b3e21cd34d10e8b967fbd5eef307c2353294dbd2ce617b2f295cd3da11dd17488a87a132f8f354453ae71c785b8ad3925bb295c65e534fdfcb7129087237f27416e6a34e6e8b4c52b5e308d9f41d9e37f7828f8f4eb9c32cc39dd7b25888fb973cdf48cf70cf52529cc9eb201139b8f6aa7ff6f243d6a25dfa0fc65b85dceb3e34ac8e763cfc38687b1eef0b66f67b9))
(br 186
(pk 0 0 0x0)
(br 206
(br 78
(pk 8 29 0xab0f9474f97c462988f08469671d6337e5f0103dd8735a6962cb226af2fc8c254b2bfb8d65f5b9a58b5789b9b9d47e607d3c2617ae613881f01f5a8e4f11215c49df8bc236593c730ff384fdb992c6cfa346b88c0e961359a11ae6423e771b09a44fea93c39ebcd1649fdd58b90b2e44c5eaf7382c9669716165a1896c2327fbdd663b8de22433dc3247ae54268392c5edd5b9c30247748454d2e751ed1645054392f5d96c207809ce333591add35b556e378f7b97c5648ae6beb7173b2c5392db3a24cd27866714f84fd59e7c9fe77182cc3375c7faaf544393db4de5924ce826ff5f2ae8e1ae9fab2f90cb27f8de26540fdb9c5afdc92773dc9335561b34b9ccc5)
(br 172
(pk 7 25 0x16671508a51a0b2593d22250143937cdb5a4469a1b41ce6cb3f8a405c9de67f94adb4629a6f2d9c5efbb8d6a325bcdc9c040f6d62dc556875f3cd964c28e513e19936adeef3e438a1cabeb51368c6143a7f4c2d43350cd09e74da26e2f3059b72acd4721c65976e3de681e65da13b73fc23b33df2c379350e2283a853e7b83d7332d84e6ddd5b70e1192cb8be7)
(br 224
(pk 5 15 0x166f1f7e32e73fd34f603f29cc070b656f06838b54b0f724e477)
(br 178
(pk 8 24 0x194571b62cd20109d95cc645194d3e5f8a43e02daca34ab81c13aac2cca72279613f227c4f81e4827298e3d8b3fa9c4a9f230fe1f15664ff78f03fee29e8f2a7c52f901f52ab86649ec6d531165a8ec59a524aed503f4632f2be469fc92271951b6b2b2d8b03eaf3a2b8097c4644b6a1b25a2f3429c951d6ed6b105829589909d24fe1b5bbdc8c0f6d1335efdc4ce1b7d2e1c1e82cca8e9abf0dc23c596af226198b5d72ffddb4db929f0988c3e1181438dd07aca73f73fc079cd7ca0b343dfef88725e2c43949e643a1846924fb16da574d8b8bf26e3981e7)
(pk 9 28 0x3ee6bf5585b41fdde49b54e7927f4e88da6531927c11138ae17d95ccae4cd21f62c2fb9e9807296aa7465e40fa749f7f39e49ad569d0109e99a58b6aa48cbca9eb9b6e727da68739c87962b84cbf3da15ce68cb0386d487e3ae1384d0a2f3903fc525a613f8f10e443d803b3f3db82732dd2502fd7734d2b6fe438a69f65d18e180fb9d975a8cd6ade51928f6559911359ad038071ec86d527a7f88ecd245384db3745594a55d9b9daae65ff965194d02f0a4a74f7ae4365c689aa50d707148bd6f39b286cd2d5484bf039d87a371492671dd2dcbe9253014d79d324e16f6844d727d5164f5b50a076e8eed34b1fdb6531fe6b036133bdbb875592efc3e03f674708f9877ca7f7300a1ceefc80787c059496f2b329858e73a9239991c7597d940f21f9c49b7651951a74fef2270f67f56d95469d2b97e6b8f)))))
(pk 8 30 0x331a9f0ccbebf62d5e46d52944ce6db279af84facb4bafd4edb7767359f63d2792e1f229982e35c8c1704c3ca76b8fb84051b7c3d85bae18de0e6cb3e89dfd1d0457dc823f9207d478a0474751c3dba6deb864bf8525ee5be68674913b7e71852e1f11a48a9219a43ecfa0ceb8c8b7b1afdcaeaf2fd3ed53dd3c647ba0abd3ebf2313c1f11f38d2f713cb1ad2e7d5351a828ca0ce984641753a0edd776db59f133df2e684673e54c385f9194cf711f13239ce98f6f604853d6236a47e970f997e638914e9cc9ef3921dd7b118245265ed4717c512341c9e7fe759)))))))))))
(br 118
(br 174
(br 114
(br 120
(pk 9 31 0x2aa9c7777b3d13cb3a97c0907a02c59fe896aaccfe8fbdd7e63ec9b2af06ad93feaee0f566265953aa85159abb8ee2916a9c7e3c303dbe2acf5e7cff62d0d09d5ccb63c75e30f7577577a3e8693c2c0425553ab83d258a92c90cff2fe527fe8272b38db22b920980d1fa02964ffbbc3523d24451219f9366bd9dee1595cb1d69c430fffee5abccb5f53b65bb80b0ed09c41c9689c27ea1af40d114350a696a95c7b11c4a8a3f4b9659e63130b14f871c6b02fd656a88af52ecf4114b52722acf4c6433f57c5ff2894f30bfcd0aa8af34737d35c62b38ff50d23dc40c550ef0367aaaf3e7df5f97f17c9144dbb42b598f24b7d6ed93a8ab94163f89d8b152cd251af3e6363895acd2a109a1a5c7e0b9fafe79a75fed278ddcd1ca3c929ab37a8bd8e6f98f3aafc4591edab76b42b645f2a4f65cbf3)
(br 160
(pk 9 28 0x67cdb09931b0525a6638c17f2ca158e791ef05fc86c2ba30aeec936db3f574171fe7f550160ae3f317c6fe7e579f1fd8496f1ec701790cdee7fbcfa79374e678bbe64cc3ac7f2fc0cb43282f3ed62649c526312b3de6270b5d422f3b30653db6ddc0f0cd1ad6ca99bdd8432b303e6ca8550ae725a3ebd179743dec80e7d8dec77a90daa99c90a86fc97ba157a478ea0894c6cf79974c292255791ed4b597da4fef3e23e9e68823f59b558e252af20456b3daa3f190aca9e78cf86feaf10d06a70ad7cc220e14543d0acff9d26f9076663e6afecc86fdf20d5e7d9fd0ac2824df767a07966c21d1967a045ea763ec8040cca82349fe4ae8f3fa15e59b0064abdaa2f4153afcbe03639752c7bc14d97d2554ca492a85306831c7b07fa63c4de7b48c79ec67d93e967db81dfa48f67b7ccf3b99e678267bca6cdf49cd97ef19aa199331d677fe66533e6c4c6fd792731e63fba68d3aa7eeb154f056226982431797c8f5f86e0331ee2d925a9d24b25a7b86fd901cc6c736c664193cbe0d2b8c8f75cb)
(br 210
(pk 8 29 0xae7579932bf1c5179f3cdfcbe47a6d1a4d9680c73f1718353f76c17457f31c91ee0b89789553682ca66e3a7df3213a7033f79a0bac74f2617c979f4d19bd1544c5b2e154eaaf822aaf47477014d8f835b3328ebab1663c1d2b2a9062c92f9c9312fd018062a14692a4d3b99c4b14f102c4e5d0065d09d143dcd44952ca8571995e9fb8e7bcd85e9b82414f3c93704b54f8424e54d1be657a856abd4cb05364fc2411ef1c4a1d475fcc7264900c293d7e9705c7763a0f9827ab8adea4c04062f258ca0b1c5a75337418f6c617a0499438e1d05dba4b1ecc62f18f2e7a9c9a7b933beaf3a8b4067f798bcba9b3cf1c4a4bb3cb)
(br 145
(pk 7 29 0x5a0c1c7da24285f7b60b1dd2bff1ec09bd2089ba9c6d83ba9b52c027f3c7b61acdce312fbc0e0da0556f461ceadb7785c4d882b1a553a1a5527f44966f0ef017649ea245e4d076da1a4f66ec147b154286e37f44bd820bbff6e92cfe1ab197a824f3ffa1e8b2c88393cf)
(pk 9 28 0xca2ebcc98f326751397cf216031e4997d9734fd7ab05058f68537c5fcb1909fbd998e8f3fa6dba05e4c3a03f1c4a4b869ce27c4338ee105fe58e9b656e92d2e32c3b40b36f925cd0be4c476384f892c5144984def3e63e28e74d9ff26131d3f922fb1e08f3e68d128741098d9e611d20e1d31e10a8416aa4b248ff97498105f68c2d20cef7d4931ecfbe25f32e6510d17e166975c6693dd5c6303c7b7997524bfb203279644990e7f7652665fd4f32b3c6e9984e037397486d6b3e3db3701daa7df1298c6f43499790d0c7428a4b67943b45ebf57bdcbe6f89a6f86e50e99554ff15c5e66cc92da136d2f36afafc926788da02cb2878c2701cc62f05c3be4bf040de5564e2fd95a2c1718c057ff8e7967a2a244a6597713f4ffc131e4180cdb24f24e6c1279249557bafdb45364c64eb45e2aa59fee28a3bacde82a82c2701d425dda2ac11b50b98669646fbd63d18777b6ceb1f)))))
(br 106
(br 143
(br 135
(pk 8 28 0x9a6132670691a64ff6792772d90cdee022d178df07be489690883d4de305ff2dfbf0312a72658f3f49ae5e4be3e96afc73f135e1d8c844ac52247334c7b8caff209134c7683b9a2a7e1157a69a4df178fdf0d7ee3970a8bf349827c66fbdc555fa66b153cd7e396e673fc33196d0c65c58ea13e9bb86784b75f05e512f9fedd6a5be61e8904c4af15970a3147ff695b2f9f863139479e5ab)
(br 141
(pk 6 25 0x3ef1c7e82593f9be5f2bf89059c4d5b0d47fb298f72419943d32e995f34a81eb49f0e8ef20513132d49bead93db52ef56987f95474579478e6fc27c6ab)
(pk 9 30 0x36bd41341d353ab966f2cf665f51f4c5132d86cdf34e1e2f09cba9cdb055d84e729ea2b81b663f7907504b5bbd78da371db598c357b965d14b99d4e2f36c10ebbeb66b14a0f11fecae8a1515ee63db4e7da96eeb7321909edc73684cff199aaf4531e620786ef5ee409a61105a13717bef73fe893b1fed36a9dc68b5d783f2d7aa66a101067a656fddc447afa9cc23677c483737288276596aba201b05668798f6a9065f295bc539ded1fe5f25a6b6bddfc0de57b8fbda4c1ff95c95e65bd3083a3af9fc418d8d1632dce394c659111292c7663c0d311fc52f72f98f20dd1579cfb686c2debcb7f15b0e5f0cd5b1e18edaa48d63db5fa6365313209b8775eda3f4bb0b96cdb4e591320f1ca818b39507a2d2b9bea39344c0f16b8b02fb9a482154dda6a59c0b87a3595724dc265b15dbe15326d7bf1ca33a69cf9055b72e3ed831823f149bed33920c4c1984d5c5ef769b3b09f4677f5f9a5e4be9e391b68e5f17a5dee4f2ca144a4b57abd5966168d483dca6f996fc776a93178949682139719e154eae33b91c9926a0eeb1c0f01e3)))
(br 157
(pk 8 25 0x70eca6b675fcd1a61fda7d62d0a320c63e2d3fccb61123ecaa67efd7d0a4335b381ec58665ff917995c3d985967aa47ca19b8e167b42c835583d31ed334b1647f1c5282d53edb81f972785f69cd7103cfac5b54a9569afe7e845fc5a8d21a5cf5ddcc5e3feb54c7b4caa2bc78666f995b2198bc64df31e6969aac83f705e3b42ab43398a0a5deaf3ea11490e69140be337da66390e6ed36a681a652a32157d32d8ed5051fd503c2ab202be3524389699ca2812419b787f324652d1933a683e27)
(br 171
(pk 9 28 0x2acfdf26d5b524cf763267ba744edc49b4e55cbb540f4126bf89b571f38991830ff9041f93f98f05b2f464abcab2fcb4ab3fc919545b263138db2659b3a09fc7f1d927545a6bbfab579dc3f15b3f26bf191da5cffff8a9517996fc04ce32d505c769712e0bcc677f7100c7caf2d03ce3138ffba2bd384b20effc918fccafac2b794555c05aa670cd1f999aa822f4b8a9fc4ccf143df2b5366d68d4d3284e999bb0dd1a250ec7cc7a9c8d3f03cd72ee20133c9150b3105a0dd4e16179331366847f492a418558f57926acf78a0cd34276fe3905c5ba0f82d14df1f9fc4d3c57654d0db555e32f34903f3c4b2b6d922afafc335b87c622fef4cc4a677111c265e1ba5c2f7fcd2dd258fd5c2a0f85c26a141c70bd8e762b64cb456f1c059fabbbe9c56c9f98a1574d3dc3e1bd9935fc0d8b63e7ed9ab66f8aa9cb3573fb1ebcaf33bcfb1de6198a83c9e7e9a45136940fd7b06f71dcfe2f867347ead59c13cbe64f63f901e6faadb238e6af8ac9d3)
(pk 8 30 0x3d92ab5476b0cc814163398951f93ce1f8c925a1b55ed96abf23d5b4b8ff5e021fce5c5b66f90663d5669135f866a3a7a3ee30f854f74f638951a47a4a3ef3e32c5abd4e62e5c929756de7d8b07a47abcfda6ae07bf8f89ca027f8cb648307a1b62c28b7d8e0be2adabce5a697f2104fe5f428fc863397ca9fa4e493f8a9d56726ec16a3ffaf75fb287d474b82c1e2fd5c4eb34d))))
(br 98
(br 171
(br 120
(br 218
(pk 7 29 0x134375fa84eb4215eb087acb59aade71436926f95b4b88ea75700ccc825787edc6aa3fc6cb4da694049e92459a0f498df3b7fe41f72dcee0dbdd85ad6e562595d4e9b4927acc05eec2b70b2fc971b61491d97914037a11ecc1b97b2c9e3bcf1e73c1eaa80d0588e4b598eec22fe503d56652d2a80a4b3dd9)
(pk 9 32 0xd926bd5b9be7d812674d31a1ed9269a22926af6af793d3f8ef613f87f581f0b88bde9bba2be6d438283f9bc75093d0105daa3f6118e3ee24dc727a2af4c3076eade2dc93f79557a70df634ec8179746ccc0f95d1f5ea844cd6c15b23f27aa1108c5140515e26ad87d365a134d37f2c452bf927b5b2fccd90d9029b1782ec149eb74feb78b4dfef619218d8fdea159b745a77e115e5caa07995be9b1dea19b249e160c63f7da35aa2d63b59f7d338392d7aa6ec7a015ba238bd0f27ab33cc1f794d11caa17cf0c699b5452108fdc58e2f6eade8a6f9c35e8c7427bdb836029546398fbc179b49375429382c13585a23f782d15ba20ae29715283ba2761f85a77daae94215eb7452a1b3779fdd127a75a2f7198d2ec28fa081c5bd85d1132f8ec0280e6c884aab737d4dca10bd39b256c27344d630b18c3e3f161c0857a915d542b3b9de559b11fcb6ebb15c6c98d2e8fcd0b05c4765d77005bd0042f08a12b61169fcbeab7b81e0baddb2f39225d767601ff29b1da6adcbe346cd250720e4f3c0f9bbbe923d05bbd1f33bcfe53fadde3da9012fa0abc9e92aee3bb7fff))
(br 110
(pk 9 26 0xf5166eb51f0b51a567aad874ed11d8093cfcf52a58731856dc49c3f77c0b8f93d7f82817c463cdc60a92548e5f9ba54b461410dbfe5bb1eb6382dbf434077efb549823b377fcaa0b74a5db1c213180de87e3ef7426e02824986b9cd6c6bf13cb54e43c98ed8e02833ee8798c3a825e0d82c1b9350c98ab54b311efca6f8ee2bd17a5608e356c37072495de6af14b88b417dee700add05f581677e163c7c269ac731a0a9b9f98282d567fc5e0b88e9749710ae6e3f6b413b06c2156d7e652f1d812d6034eb7a093dd6b89a4fb0dd2e23acd845a67aae31d782b95c467cc7e60b3309982cce6c1b0b558171f18d2582a0ab6c29993c7fe479671dd1f611919eb67f9a1d86de3c63320496ae755a6aa24963b0b872b269dfdc2eca82cfa6681ffc5f8bf1b7102f55e49b0bfeb76b4b9fcbd65c1099dcbb2f79c0b26cfe3e3b63c5)
(br 190
(pk 9 30 0x6fffe6e4d847dcb99fd16e88f5aada1e83afd148e43774fff9ccb2a901c26c6d504d7417b30088ee2bb18c47b3e7fe0d29273ed076b2ab744d85149e213ff13034afb05b8a2b5b55d69bb045db53422663bc650978689b2e91dc093be1b37d0582816916f22f7e6616907718eb6b61f4aa5aaaa9025b2c14efcba28c6ba31882979af0acdffade6d10cf7da3e476e86f0737608e5315d1625caa42102c1fd508e792d5585bc3d15cd8121d0201d13d4a3efb6a9a55692fdf23e6e0111de697195508e75a1b8785b420b9ab6602c0e116fe726c9b23bcd66322f87dd1641a6e92453caff441ba1106049b5b5591fe702483882ec874ca508eaba1e0bf1879ca77c9687b881ec27bc7c8e33aa82ea134aad25743ad270d12e0dd0b89bb12b372aa1a4cbdff05eb7b0b89f6ab4340747c4a05cc734acf2080505c074359ba2badc7)
(pk 9 40 0x167d8d0771194914dc06f784bd3777aed24d27da258ec6945ec7affd0d635bc01ffe9c3a4c5bd3d413f9c784c2964d59ee863c761cdc0b4d33a8e5a86c96be07d8edd6125ab71f3bc77aec4a2f2670c9eb752e1aa080ec23b05c3a4702f11cce74acd76ef26f527ac276a4b1d8741747c4f496178298496b77fc023fe524f4e925a3568b11dc52ee7448ed667f4100acdc4ad501d0d1ddba8fc508f49a3e32f579b3c3fc70cfd22f4b8b55b09ab81f13733fcf99e761da5d5b09bfb883937fedd25a5cfe8fadc659476f7921da9327add3379f45793fae99e1367419344d2465e6e95ffb679cd6c71ff4362ab6922ee788be40fcd932850cc25a4d9de9394bc6bc28a254345e9e9ac74083a183f917a6c5a7fd6e7e15cbc267e4b7abe1b392457ca9b4d67a5d2a4760b8e1bbd8e3b218741703e5a4f6cc8fa2cb8b7b5bf90716a66cf59ee92e6a9371c9d3ef7c7484dde4da84f37fdee28f9351c054ee1c834d284dd6b550d1efb8d6f3a4652e7f25b0c1d4dce1ba53cffe13038ec1766e1d6e93de8d59beaf))))
(br 143
(br 141
(pk 8 28 0xa86f3d4f725e1accbe2efe96a47dff29756c1be551cfa69670a9f8e4bc670218d2e6242b9af19f8c3127abc0c5d57b3d718fcfafa45e278180b1de51547657f82b672edc603c6d7ac73e8eedf1cb8a3486c14365da154e21c151cfa976bbf2fde4bb560a8360d2f87a1522c7b1171b3d1a4c8c4cf6fc963f55cd1e40d7e3f37d94775be985ea159ecc199c950abfb885634698233979f467b3a1b8cbd2f60c517f676e390319d16ac734e18cbcd9c4af6f90a4b2a8d654d80b1c676934d7c7f2f988be439aab3eb587f2b2e638a930f293935b975945486af4b9fc9)
(br 156
(pk 9 34 0x4648569a7a9a50c6584631b3106f8982e500a6abcee15bd638c7a61171b3d970c7256ee2c715d66f9379e35adc965fe31957c52664520e0b80edd71e4f5e8d3966cdf2f758c97846b1b557e255b8bc2a458eca028a6215bd71b4eb638c5638aab995c6c734ae9deffd9f24b4ee4333dbe025f5fa34d23ecf7cf668bc695d124a97404cf6fa68c9a2cb7267cafa5b135ffda20b89afb110ddffb3caa5d6d14187fcace3ffb3c4cf8e80f072bb8fe2967b645a22772f8bde5b655c694f21ddb6a397cfb5b958c8ed028fdf1dd6f2e88874175eb64760144f5ff14584596be3c1ff0695808247fdc57ec717beb437ae93d66ef1eb72f8050ebff1d80ed4b3c828d68bde7dcb620ae39b1ae0e9e577279be255eb3c4271a6f4cef24c28fb7fc5e57968b7cd8d23a16db8ff82e1ab8da6b71dc3a44ba3b0f435b396804b3951db545f2f7146b649e019a694d8d38f94ca9ad498b9)
(br 111
(pk 9 29 0x67acf0a021d0c77a1df734f3cdf279e4a88f40f0ef53481addcfbe22c1e964119f02346ccd3c3b4dfbecf48f6667d9e404ac01ac733572fd7c2b467d7ee31ee6c692ba79f432b390e33e0f4830d97c49c86928a4bf36014f33cee54b355e0c99eaca2a2b989a51a7d6eabc6496bd77c252cafc767d46b593d25b4e2a9d246755808c54efa464df155792c3a7e1918b4deb844b12701b351c83233f9e866af19cc864a4e3c67011b93654d2d96500af8373ecfe42b492c6242a1fd2348cebe313f03d2cc5759bedb0b8d24b21964373ecfe3a24f4e00d990cb2d50cd947ed920cbaaf539a4ed2959990a20d7efcca19c29b3a392d273ef90614db0e020106a6c54bfe45d7967aa38fcbeaf0cda64ceacd2cabf4da78f549cf55f0cc523f652e9a49f85c83def49b8d8cb3d327a313eaad84647e1fc997)
(pk 7 27 0x20e344cb4fabf4d85e2d69106ff2bd2c267e8a157f26f0a78724ad9467e48c6adc48dfe37b93626bb0ad38260642cd96a3baddee8a3f3f97526ac7f39310d490cd2ca8a2f2ae787a5da9c7e7f56d874c4f16abdea92e39715887afdea7fcb28537dac9ba2dc45e7f615795e628ac76998eefcf1f8d9360d95656ab64e4775f976ab18b1d7a5db3))))
(br 157
(pk 9 25 0x7180d362b6b0580e7ba3e4b37c6fc911fcf42ce1c3a5259aecd3297a29556e2a33cd889ee067bcd3920c1eaad8b1d60a2917e3a2f8524b7c1d2ac71be9aba8a4d0b32355745a034da79661771f499a677a8bdadb26b45f24f24e50566e3b54f2ba2d02bfd3f511d121bd6221988b178b57a4d1d6a8a42d7ab8e5c644bacc1ea2bbf290c52ba21f119c0c2fb7cba339586cf3a62970e4f07a9a7c33395457f06cbaab5b90c33738092c06328a5f798f82ff75eb293de4647b4d21bd52ed533d290fe8fd5b2db8acd87c0b075c9f89bee6707c9e9765150a9a53332cdb5a65d519188630a7fbd5a67b96994f779199be2a5e8751a2ae42afb1c906f2e33273ea8fc6fa14bc72392b6e4dd30bc7ee31960ab76a8ce1d00a2b0a6324719c90d1a1f179ff5c1)
(br 185
(br 156
(pk 7 26 0x8388bddc8cbfe18f190a2b24e75d1cee5befe1fefe2d4f12c735ed524e33ff847740cc312f7f3ec9ebf50b57c85efa0249169330f9750c2efff1aca50926171c6fa14fcb76579d31df6988e785d188b666c7258c8fe3e47cfb5f9f542c779b280b3f5875a79e39169c50b7aff2ab85e57bd)
(pk 9 34 0x55c515bcc7d7e5d3ce50e9b6df1be8665d9189a58b2a8af6fa7a243df999c1da3f9efa26e3e5a13c698b407559ff0dc5ee46f0fbcc0c26ed5348c5bacbac33e79f8870a73858a95e1d169275f90c6c0fab816f672f0fa1445bdc76a032b93c1eaffbc49fe19331330f8c4be5bd5c162a0338fe1bad2c81d6adebacfe6ffc3d8bc947e4cc03718dc7c0197c3f361fe789e8f8133c5e1dd6798d21792aeb9263cc0caf8fa58722a57f95d01afc62f76b01178b41657454de38ae130fd38265ed6dd43d0ac716bdd5e03651511c049724790f4ab27b39f67ba665e03c2a6fa7d79ee43c88e8b5e33ccb78dcfa3c89e0c3a31151179cd8039b1dab7d5e8fbdcf32a297c3fa41d1abe6ffc55dac93e97193daf1cf30bc3ef867d9f44f9b49252149254ddd69633837ee3179149a433156b6387524b4dd4cc4c1e9c8ce259c91c659e89a1433ffc4fd9e77f))
(br 192
(br 163
(pk 8 33 0x194567fe1f4bab6bf7d26fe9b645416892eaec1b4b33cfe2f71b54fa80dffebb6304d9e5f94aed562f2de5fbd32ee9ff74aef1debb27a3d975ba379ff74bd164dd4806eb5ef0fb8dba4b3feab74bd119ebd34c2e631dbbd7607f641b5727a5f5580f771166988ab0f9d11892e6ba53fedd6cb3f6c4b3233e6e384de9f93f8ce0669cd22df97fbb807b621a85aceb4c62556c065f263be7fc76ef99e63aaf)
(pk 9 32 0xa90a4b150a98ab612b1b1e49cfada6fe0b7c326cfd7fe637c3e07fdc4dbf8fc1f12a66f7ab07fa633bfcd24bdc74d34b9fd3c976bca3a5f3bd26d8f159e509b602684a1efe8ba2d4774ad355b297a2f31b5f92f92e62ce2efdd6f03eeff8625d7657999def37fcef7ff7e1fff37bb6c620631928165f652eaf4fae9455ce5d906aa7fec5893b18955522afc310f2afc54a6665ef89157de7fcfe035097caa20a2562da6e7d903e639e7cfff21912c67f9a2a9fdac5e2e8fd8e03f864d99d385ec766e838672f1ff99c334e2b06d944ac867025a915f92ab2b3d5eaacc79e25c3e252c9a45ee31f80b1cffb3cdde49f7c0607cd89983cba2a9a1bd4f7a14cd9c7b65eb1965d164d310fcb24a69e78d899a5c620f6db3c7ed6252c9fd3524ba3a00cf35d05b3aaa4546233cd1fb1c2de673becf9a44f9b197a3a56dfc07956ae18859fc5e2a5d5eccc5d3fb4c3e01cda793))
(br 202
(pk 4 12 0x9a03d318aad9e0b2b975954e8a3f)
(br 101
(pk 8 26 0x798089a7f31eb69a29558e890335b4cbc034557e0c853fae936cf432698eba35a062f3cf59ac749822d76df01a638a57547016b2a5781b94e1cbacf152fa09ca149643018caadac5f9b34ebd943e2ff1c99933392c2c035fcd6cee1c2f265d9bec7154134b282c865a16a2c699d7e69b92feaccf43d6a8d3739e8a06679dcdf152bda4bb06cff8eca15338a43acf55b0101ae94e6713699f8362f0f4c831fb7755b287c2acf2d0a8588a0736578c58b322b7343f17aec10670306a6935a47717cab87176ba03e079f4d20b14b580c98fdbb8d8d2dde6c72657e2df2dd85e0bc52855bcc7ac5d8c59e23ccc999697e862525a352e5e89e3abd4e3f57)
(pk 8 34 0x1742b24f31f7ba35333ec1d7a63cf3fb939f7d697a028cfd10ef10b922345e3d15ff95c654d87ba704bb0d462056495c9ef7aa2af1fb3d3c8564b28c5c81ed77176f492ff4533db70d13286896ace9bd5249a89dec7134ba4834e8e0d761c951f95d7cc146a127bd9f4cfbe60cacd7af39b352ba1947a47cfd5b15e6782a71fab99ebb3293168670164c487255063cc9131fe29e4751f169255cba41d5904c58fc0f2f9fead80bdcce62e1cdb73eaee3455e799cb589f8f208b43d11f325dab5ef38939e1f92499f5157e9759a15ad5681e81aafe6cf4725af7739efa632a7d9092725557e62ee54cdee8ad31695d1f4b05dd9f95e8cb4c62fa58b4dafdeae70c953e8fd2e8d6b53858856b1362fcc67d31bbd9017b9371f03))))))))
(br 58
(br 194
(pk 9 24 0x18fa6f38689fce639597e0f13ebd9486947d30f9c842434c9358c05e4d122addaf53c0f46bd58eba007e70a3f1749b28a82d17882f0db767fa281ef516b4c6ec4c0d8e01c373c4d3d2e86b4d562eb3b9c623f8c952d2afd330a9cabe6cffe9c5a0b5509e2ed0d672656e2b3cff55957a6c7710bb267e315f8955eae00cfea166edd31a1a854ba68ab761bb9a4c7e3a1fc5e85678fd2ebd390ef9a6b298e48cbc44d9ed71f0e77fd65d08e54af8a02ca9a3f47cc6cf2d2afc169605b299c976b32c18a4bb1dd6e99aac9e49c13c28e40cd22fe687cfe4d498a4d5d12caa6f085a5f31e5d89b295cfe9231fce6c3fa6cbe270b3426139a573f18eca02989369b2e07e4b2f8c4fb9a03497297324d8754283a1a896b01a664b4b89db849c9a247ea3b8b1c5a134f652a33c2b34999c3a75a3f191792deae2c18d82735e63275a4b17c500896e708ba2232d9394da7cb)
(br 152
(pk 4 14 0xbf1113011507d8e5d20db25537c363b4d)
(br 186
(pk 9 21 0x82cb05d77b5a7b4c7cbb71a7b5945830fa627da048516db328b0dd5966fbe411fa2f11b4aa029300ecb05e68bb05cf32b195f8a94157d0956dcdf6d4d336dbe3d005e6aa837a08d0a78bfbd6d93d05965a238f699a497d7ead8bd051f1922e26d4742f13c05723917722adc3a6d01c4747cfbe6eecc9e65286684e3bb1cc76986e8bb524998f0413b91c9782b72b30da96cab7bb2639a60727a558e9014ce9255ae9317b1eaf4c65e8121786934ffa14d5f8d93ca41b88e2daf3e371f2b6be459241d14c91f3b854d1c1bae996d49111f2f13b7174fc01978bf969ae2e472ca9273ed31dcba3f1c91821da936532ecc5f5520c9ea3997047e733623fb50d6593c7e72034971412d7fc2e80c370be2f26f3d83e583ee5b41701d422af69c968ad968d85b0d20e2de209d0d144d72cb21c13b)
(pk 8 29 0x9ad7b6024dab429fcdf4d8aabc83dd6515a2a14541eee98f0138dbee720cafd92a8628a556bab2dc44aa172dd76c75e996037265425986238a491131d3758d831574c1bf972d5e851a2e4b3d90761b6e5df98391d60c09b769a1abd15163a8696effd5822a100a3b9c8a9434ffdbf39b50d405edd7660d06631b6ffa2ec87c05ddb95dd6b5085cc65be59be5543535b27fd6f06396c26f0b464df2adfd147e760abfa780dcc51f0183e5d09dce2b20c5d029a50d78de509063b8de0b9ff158bd372d148b8ce476d96d5e93dacdf821b))))
(br 190
(pk 0 0 0x0)
(br 194
(br 34
(pk 8 32 0x127262782dc95422dc955569e63c56f5358da29fe663f968ee02d969e6265a58160311c5a11577aa2df8363f98ad44d6593973ddb324260b2b975945a92cf8689fc44ba747c05df9b23ab71dc547e0182e6a4a2e10e47535ea3f4bb897f854e0dc7e6f6c8f579c4be30958eed523440f42a292c3acf7c356cc7ee024198f04788d8e53cb715efcff565fcd2dd9f0d3bc2be2ad9a4c6b532a3c47d57ee9a27819c8e73c839b1cd787c350c60f12b3f4c0ea1ac7b7054caba3793d552dcbd56af0a8bf88aa172dceee4b7a724eb0aaaf2ad90d90c3551d9427012b8fc069a6267a78c6a79736e28c7721a8c5c42c65a1ae2e769ade498f20c04d618f5c92b9555806f9188183e138abcb319060334db4f0db293f3)
(br 26
(pk 8 30 0x7bc7d8e92c58a98d349b4f22811fa9caacf156b05a6c929b9a3a5a80e5db888f0ea6afc769b1ff9c3e65290d42105c6f03e37a692841e695a14d535dfa4e12e96a3ff10d59cffd8c3fc3becb9e680e1097c1731874cb6e15479346acf714b329766702249542974fe0370e6909d34009fe590c067f671323c17e665d796e738163c67ec8a8cb0647a6d5e9e67a4adcba60a33dbf39815761a8213793d31eaf18f2b47d55c82b964b3fa4a3e0309c05e5ee9aaf27e98c2e5061b)
(br 18
(pk 9 31 0xbae47f356fb6c193d66e03a5c173fb9c830d5428a8fb0a782c550a9a139ad1fc2570d48592418920331b736cb473ea3ca6b06e59ef544e58632e4295c9b74cf5b95d2e8fb0a85ea7e3a44906548e4ee056e58668c4fe8f80b9c832aadd76a7268cc344f0e3dff93d5bb91689bd45f571d0cc7d5e035613c741796bb6e4db3f0af7b1c1727a39cf01c7f8a972ae9c1d86a3edd257109e92fe8fa9c0416cf03b0a4dd60203651684e4d926b47c2c4fcf20dc8ab5e3fc34bf8a4782dcb579f9b7c52c4d9fe3e2d1dab609b9fa5c5dc35aa650b59f64c617489318db7ce36f77128c8fc55bfb3bcafcc1cd84a0647f3c8326d3c3532974998dc98410b912874ff56cc60241cd5787cb7d3124886c95aaabc095fa8ee73caec65ea71c04353160c6b015d9dc2bc4550b39e293d9ea705e652ee7136b6a90d7127e384d5cb702bf57d584c446394b72a9ff4c64e793165a6d2e327e4d93c03596b7dbcf36c3132b74d950afa85ef501f11254eca5ef864c85af05b9f3)
(br 10
(pk 9 25 0x4d5b8868eabde50ba93c932a82fcc15f3cf4cde68aacf53ccf46a8a62cf196dcc7a6718f83179a6c2769934356ee7190eabcba97259f8d498b3d5ba68ff0865268fdb813cda67706dc7f28ed7ee71331aec3ea7018ed9768f4dd974364d9ea692cdbc200e11d11e95d7e8f8ecba864947dd68cf6de5d962ab3d2e9ced56ee6ec4ae5b69b1edd3436fe79a6dce8d491db1d355ed3194b86d84fcb7a7ab09e9585ddb15add84f3551489496329747d960d58d1e9563a0d66a9c3607db60d46d563b578c956cf455b8ed5e1397e7a09db83e345b1c969a1b27a9c0fe102444b32b9db456ec0a63c6205c6f557927bde2dfcc94dbcf3688d4176adce3f79894dd98f6797f6c63348384203ec88db70184274bc8c4ffb3c5426e1a8896fceaf02cfeaa3b2ad74925d67a7a3a4dbcadc555e8d3fb64b72e82fe67fc2edb884554f538768faf9b6351753de2112ecc797d1f5782dac27490183e9ac60ac1dca9bdb024d99a63c0462af0adbb4ccf5d83a9a07abc055efb68d5924552a06854098f32b49b736d31880d343b17f95782eabf31e656d60f4b531e5d8093d05d5e2ab73be5b9)
(br 2
(pk 9 29 0x23e79f36131dbcd63e5b747f2d4b9bb7a96f0731e1ae26a44cbcf30b9240b9b5b3688bd0c0b8f97e99a6c5452b74dc2135b9f9c56e0ebfa1ac2350cd7be09b0edc53109e9b3c1d61020dd39e6137f25a661d3ccfeaf7a8cb1c5a312a92c263b5b09f101e36133f87496bfcf4db9a0999d37b6af4b8c9f83b1f16e671dc27781ab09bb767a1abf79b062a675395c64f2e3277f27aec83318982d47d2e2e8ff085fead30bc98b75d8164e4bd7afc9f561f0217f30c547c859990a4a17a79e72e9a6d8e9848fdb859e64f65d6c5505f33508e87ff28849e8d477ccc16c611cc611eddc4ab3c8f8740867a7eda844149ea0e1d36f2d6e33b7614aabccef65c93bc4e4cb7a722133ef131a2612a8384f6e109568fe78572cc601fcb6e28bca6d8b36cc8e9c5cf8f3cb30e1a83a1673aad8f16fe66241868b6d24831a2de536aa01c8f974f3cb018d1b70d4c683b1cc7b4d5e3109cabb2328ff2e685d4d65f7698ab9c625531eaf4f26864cbb6cf13188e82e2a8596f0707ce7e26da7ed129d9e2d03f6e7f38b2e6c0f933ddc4a936aa41937161913abccf33ca83e9b11c0613a6abc17e673b55960f4aa5d196c8a9069991eaf4fc1b9)
(br 160
(br 143
(pk 7 21 0x324d46595e4327ec33426aa4d7baaa55b169769993ca99eb780c51d566f6d6e4d31192a4b638bd7e478cf0a15069a4c7b4c2b9b1880c2b346d951323d7e31f233f64ee18d7926ac17f3)
(br 185
(pk 6 21 0x9b0cdc39a56e2a1ab643b57f324180bc9275fb29f0c4de5366de782e47afc17e65bb2d394ee74f00d7c03d62ed7994f7e76797c171f)
(br 227
(pk 7 20 0x597e5bcbe9e1b9ff327306b763024350df84dbd9678b7adc55cf20d5f0727a55a799d362bb679f39ff03cc65a98f0d5248f578c4560713d85de7fc153203b73bd955eba3a35a3669fcb51160f48f47d2417579064f56e77)
(pk 9 27 0xca097fe0341d5e3fb73fe2531c42e959e765d058ab1e8a27f07a63cbb73b082e9e1a89e6f24b3cb4a71eaf07a0382e4f4e7c212d6696ec63120c6d87c0f38f7986a7491e4f407cde4f7bc4a6da79ce07084c6afd916eba034dbca3e929a4faf7c64ecf36edd56048423120db21a8ddb1a9f6887f5b86a0b9758c0712f08fe3333f599fe5251f5799f34c26f01418f366b5ce99a4edbeb437ef10742b1d8b1563def2b2dd54554f403824db10b3c378d4c149ec6418e7c3b2afc18fec20b134cc3527b3c5daf7902e3ed61bbcf188185db739dfc3e67cd1d01f4cc170a6dc9f85e6550d69e1dcd15edb1cb4ac7ae955e8f86e74bff27a939e5bb196e3509b039546f6ece94eeff855cf35586dcef01f646f0142aaadce7fdb1fedc288b7dc9b1f00e6641d1e67cd8c7255f830bb0a0b134cc93b3c351fc3e6da79257c4a67c7c0feb36fcabcc2cf031d9a5154557f5397c0630606f52eb0296a04b6880527a0bd58c48315bcabccf9236d74ee3fdbb0b59371f184de3f2d2b1e9c78ec5127a0b98c1e8c48315cd359afbca56f))))
(pk 9 34 0x8f82a93c751f6390d252e0176de3cbb1dd142ec4a4cff34869f84f2cc5c4929b11dc5ea70c6f2eb558e3b8a47e4fc202cf69a9c24aa84e1ab70d8c75e4f18cc85fc547215c71c7631a19258e7e26f1c7635015f988ffa618e519bf90b34f3cb7a734e2f98ca9b348665f0d9b664544af2ad91f3f27a695d7ea7318989f2e41aec3e79818c95b9305cf4a6d0bdecf24aeb2afc9e1af99bb65b054b894f71d259796e051f33c6cdb9a5bb58b5eae237b2b558e674514e11ff4c3389b4d363097edb3c3506b95939b7aa67a78ed7e1f1fc4e9c2624edf38ed94ba327cb16a9da66de3a3f5b26cce4b67a1465ce8fb545a8d4932cc476c729f4d5e97613fab0a42119ec29c62f79e7964303e8b8470c94f3970c47423e3e23a6cce2563a4bcc9e160e951b6fe7793fcc1fad81dc3359e63b2d332182da6c647c3a041bf9c21449062b0d98cc78c4aa1d27a73956dc0fccc630edf935c56e1d9b2dc521ae585db7022b62fdb13996e2f720c04470ec9265bd391)))))))
(br 42
(br 218
(br 100
(pk 7 25 0x1951fdb1743effd334345eb3da2df58e83b0a17f665d035adaa3bdb9e9736dc81f4d81fca4c07f091364cf086dd54dda7067772c351b7e46213a9c0f81abce4da7324ddcb4bb39b4b307cf266ad0c7c791f3f05bb6c2be6b5533dc83b96a74b19ee46726dad6dd2ddc633e679f8479ccb972eafcf5a7f30df6b3addb50a5da626cb01391153cd137646cc2cf4f)
(br 101
(pk 0 0 0x0)
(br 96
(pk 1 0 0x151)
(br 143
(pk 6 17 0x6f8b512d90aed4115b71dc5f2a4352096974b553e5018359b2dcc42b2a993a6ada89698c7c856319a11168edb50d6cbca6b8dba83)
(br 185
(pk 6 16 0x23e8537f4c8362d36e3150a98987284576dc415f47cfccaf3acaacf16e4498bae4679939115738fde4aad9a1)
(br 73
(pk 7 18 0x1c641391783e3fb70a82c3102af37f683d08c489b3c832a927cd276817e8abcae55019752e7f11fc2444cdbe66da72ddcbef88231b76cbcd6f11f01abc5a572ea9f743182cf3920caa4bf989b761bdaa263b5f9752f0d)
(pk 9 28 0x4d6ced8bf69881f22cf57808a93913127cd545536f779c35248b5044db5badf1574c558920c1bbe1b72b1689bcc5483acf72d320d02862cacc4e7e353b33e0226d339ed29e636f08990645bad93bd6fd10bfba6265d31bc612f27ad920c7f423273570eb2de9c33e01dc28fbcedc351dc8262ad916d50943c6d96b1851fdbdd0cbb76caa0f9cf454e1576b0e9831d962d5e40a6f906e72d33c9cd29b56e551b5ad4e6297410d4e5bb96f872abd12419be0eadd0a6f9c957a261369b4c775e7245526612ae98dbc20adac55a7ba6fabf690623e1f2207cdb04b4cf26417334baa46efb415a14c454df11db6990655136788367b91bc25ed3932e1d6188dd4140a41b4d12d9b72ab3f1e9bb4efbe20d04627df79ba2e95b29adab781d063b6df75f0c047e8920caae89eb4e97138680498b374550809a6df0c489542d869745beeb5ec83acf726793d485db700a3e5d579be41ed2a8a755f30fdc734f307dc96e72cf826d266ec35bb)))))))
(br 226
(pk 8 24 0xb36d16a4916d27a1a3b3bf75b38298dc5d1188b322db2790d4e5be1852165ccf117118b663e33c2e9778f6a5e7c9ecb610e8de3b745b6a73f2ddde3bb9c176153a6d5e63c62e40eb7d9e314bb6a1a4f6c83f31dd0c40516f9e00adfcb3ca14ee378dfa12169d9cef3bc8b6462a70dccc3182e45c4085fdf6998eead93d0d00ada3b1c76ce3b59e90d9e1a866cc83dd088120cb9967e1150b4f08cfcb77b0b90134e54c2196c83f6e5759985552e721b27a9c2c65954091dc89068943534364f00ad969930fd5b18f9e4d330fc051bf19f3772cdda7374ec6207cfe22ddcaa4b0e86d349ec30a61658119f6f1f3ce5c79e5b09063782e01462d91da6b9ab)
(br 234
(pk 9 34 0x4d31c5749279eb343c9e961d84fe5d4d9845ecf5999ef0ab59889f4265e3d23e41a6d25e6a26b0143f18cd0bc6c8fb18fe764796eb3e8ed0d44415edd663137c0455e4760b93f6a688b0e99c85641c17b726f4c2a8361107426513907f2da9a4f6e8479cb7e30d9dfb2679d8c608df378569c5b910af4d4e1b6c90f33d661aed00a869fc45a6a7ab184ffdea13bc89747e6db334e9d2fea2df69320b93745ec23f53b2afcfe826d931fcb4b70b857a673c4ab6c80537864fba727637d9e9e1f0c5c5b65d2ddc5e47e1fe9e53d51e111891e0b9fd2e3f31c941d0d6d718de4f6c86f77b4cb3ca3f53ee86bef20edc230f53b6ba57923d071bc9e86e38ba6e8896b5b16bc645109e58ee2e72796e4c62a145525e6ed1c2604a73f0dd58559ee4cf3bf3)
(br 242
(br 143
(pk 6 23 0x7226d25c98f1dc8318b660b6893bbc68917dbaaf15e9aae1462dd3e90d36da868fcd2a701a5d95668ad320a9c6f05c7f8ed7e62e80d95335fa6c6f44930e73e68629e1b)
(br 213
(pk 7 19 0x7c5a448fa17741d611b98685ac0367abd374c8f81f2dab3a2c7ad90da6b6e3abcfe07b1d1f01db9938c53323c076b721131ba203b4c627f3b1bcdda733c5a1b18a691f0d33c999e314f)
(pk 9 30 0x4512d0f01d057e3b05cc6a7dd04462d50c76acd4fba1b0b30a2c483aa7d60ec2802abdd1a8db6f0d1fcae9e112a57b0e9b3ccfc733c9813412ef7875e7c643520edc05b23f105435b4366d48f27a9d5403a66e21b7ef1542e2a483105144764462a7720421f61415fa144a63b718bcd348957b2266d410e783bac79f7e99b6350b61a1b33d3c556e86444745fcf0d50d2799eb7d62a87a77d7bbe3bc1d1091698a914437e7cdda733cecc282cfa136c55cfdb34a47d0487b3cc6bf428e83b0d3746e571306f8e9731d0dd6311558e976b0ef98aa7667a0d09bb4e0cbc974767f0a9bfb61d53a0eeed0d99edad32ea783cc26f18c67db98e0a2a1eaf2e81ba3e3a8285156799ee58e64cf038661a1ffbd66854573b1c8f01ce759b4ec351de62ab394352cda319a0c69eb3755f307f85b489d31883be661721fd7e1a3b3383c0c4ce084cf7abcbad9b733e1a1a8ed344f59b8426f874abb633e69924c31f798b77444db04e431679b523c7686b0aad5a5bd3956366797d3cc26f7df)))
(br 250
(br 143
(pk 7 25 0x71c90eb5dbb75a631826e9744d8e70dd150ed259de77e7f920819966ccfcdd4e379a63ad9b23edd5ee3386450d53a0ecdc3add329bc8326e8e77f96c803914ba1a77ee9c3508de63926796e5e3f71b75b2bbe633741c566f8efb62d50a1a7f77b8db5a6ab22f446f53a5cec396c9d686bb682975790602d3718c6686cab4f)
(br 185
(pk 7 16 0x3b424476dd9e8a41da5583bba190b37e3e6e9f99e76261dbbdc9d137a9c5b911751fab26cde7f364b54e6d9d8449876e43e3f9277505f0d5ecadaa71f98ee7cc3f1b36c62c2af50b9d8e5d01134f)
(br 182
(pk 4 12 0x3d5dfb6223f699c99baaa1a9750a9c6f)
(br 101
(pk 2 1 0x55d593)
(br 73
(pk 6 14 0x36db888c7ba726e9896fd10e73d5455110e648852fe650a3ccf435bae182111cdc058bb877444e59b898e924de1b)
(br 213
(pk 6 19 0x18442ab9e221a8a5e756c7318a1cfd333dc9dea7e8877eddd3133c32db6e2d399b0aa9e889c9b4435e11479b7373761a70c6f)
(br 227
(pk 8 24 0x3acf5fdd116a842825d6398edcdd699d6a158fac2fdbb5b923f1477a7b0d33dc329f3702167f79cba2c26122cdc3553b1cba973d325b0751e1133fbc29dd042f4bb503bba828698caa8567e3d1ad8cefcf3966e779110e9c35167bb0d17f9d8e972ebbe3edadaa2272632dde5554e47e29dee8b3786822cfb7c7a21a63db9a1b8cf8cf11839ac4474aa3b907373920f14b7c7be3cef679d11108e16398edd143ed3d3870d33f370d443a7074c6227a71ea5ead228bacf61b70d4ddd62eb8f2df9c83eab1cdac667b86cdcdda703bb71e906868dc6f)
(pk 8 26 0x55a0f6ea167a4898c7bd4e9a1b31bcd0d0c6214354267b6e0e038ee239de4c554f410e6e479c363ed2dc6a6eedd5388b0a25e5343637e98d6aa0fb90bf6dd127a025a3de1a955e7d9ba9da67253912ddb684db5e4186f67c343670cc38c7bb2509144f60e23f9fb4dd6336a5db8e7c943d1ef0c56fe66eba30d0d4cf70cddcdcef67cd0c4de1bd520dbb6236e8544a2a096fc66fee86a55678d6aaf2e40f9bfa6a10dea42af3d84428aa49e9c7bc906cdd4e17ee9df0d33cfcdac6e88de28b0726361ef6ea7ae8906313be9c3622f476ccf70d9b9076e897844277a3c4b37a5cf5a3ec44ba630defb185f7987599ee4d70d429b49847371d))))))))
(br 258
(pk 9 39 0xb989b4226d311539ef4ccdbaedd4b673e0c5af74eec71305b97b94cd15bae954b60bf7e786a16f0714477ef611df6e1458ee418a247cf8da23fb6dd1774db0b90641556789b1c10b3dc9de8f184e48875b733e70c6e61010e7c118b902c75341f71b693d74a70dac6d98ee8b7ef6dd936ddfd19a53bc367698eeb3c82aa5bf44e33bcc433ac476383ae52c221f16eabe60f1b447bc55f34d0e488e84584dbba9a67ec8b633e613673c23baf30788922e949ea66dbc661377bfa220916cba2ef8d9dbadf7cd9076dcaa18e3898aae4dbadbb33cec7798c342bf2db9be3b188ad85374c226f08d39c64561208e9179855fc31da61a708932ff599e23a62eb3cfc4cfbdcf10fb042af109fc4d86a2cb4ae96dceb5d1686a2a1e63ef23c9ea96ce7c351882ea71bce1ba2dd375078ccf386e31bcc7ba27689021efd3377696e830ee65b72e89a9d3371b4c9e8dee886bb26c9be63d5e0241b4c62e8cdcb09ab1e8920cdf4169eea786c67eda5ce40761069551631a5db6f93c2ee40a2619bef7d8e725527868ec853d288e0bc1d96d3744440901cdd71e998750fef0746a869b20b86e414048d8de6e9d9b6274e03d6a1da6a1a4f0dba531ab)
(br 266
(br 143
(pk 7 23 0x21b759ed68a5b9350a25b253884171fcde3f4b8e885647bc176cb5a2b372298bc8de3b8277b3dd10846f05c831d8b5b2f20df076d5696107739ee8aadc3063b7d28451e0e73f2b74cdced5e0323d368942ba23a7a8bafec71323d2e82e8ed1df9ecf4efbd51263d5ee890602d318b8e699e9e1b)
(br 185
(pk 7 22 0x22412f088e9944237a9df0d7eda63f4a4786c9ed91db59054e8fb6bbc5e1ab3c0617bf94e166d17eb153bf4cbbba30b74ba0b152ddfe495c07d781f8f91fbf377599e9e4dd386ccfda114791c07db8570c96ee2557b1cef9540fae8ded901b589bc8eda61b278139)
(br 101
(pk 4 8 0x1ff6c166fa2a5d85a67793)
(br 182
(pk 4 9 0x922d79f50eda9d8ed31139)
(br 213
(pk 7 20 0xacc45547c1f6db76799f4237a9c3150e39ebac0c76a0eeec8985a7db757e3133d144cfee8984c7bc79db910d41d70c6f2de9c63aaebab15cdb9e029b578c436f29ba7971e6cc623833b7b4ef890d4ddd611f3e07cb4b7d307a1147abcd6cea70d886cf6e9754297f33bf64c7260f)
(br 227
(pk 7 23 0x1070e96940763d084ef0bba53862255088e9582ab16b1da6f31339ef0ceb30885d29c336a0bcf3cefa8db86a67cd0c5d161d919fdebf63d3861088954f333c4add32679b6676db86a419b734b7d977c6edbd386c6f)
(br 73
(pk 7 19 0x5bed83ef30bc7c748b5b1c4ce4dbcf27a5a2a8f786a47cf0f8fcfe0eb936b181f77c49d2e67c7f134291e1a88cd28cfef6d6ee3d1b73f5822cfb710bbe9710bbb4e33f6cc647b4c3539d936d0845852ea16b745d29c333f76086c6f)
(br 241
(pk 7 25 0x699dfde163b6ebf45c29712b58cf9e1aa6817da1cba3b7d296e1d745d29da90774e9769babac712f459046ef6e33e160571bc8941f2ff77bdac354d6d92d9851e0891e17109ba20aa9748338f3bc3b86dc353a28f19e1727a894161e94b76b108b7dbe677cd77c610848b6a6f9f1bbb5c3046de9c366eec86dedcfa103e6f)
(br 52
(pk 6 18 0x20ec274475159ec6c220a2889a5d15d16e9130b9084dda708a3c41f74c647ec9c308d08de1b)
(br 45
(pk 6 20 0x1dfba8acdf6898dddbad566ad395435386479c94e44dd6d1099ec2d53ad74adb38631744b7226e82e21318fce50d2e55b9d7e632a88ba267b92d4c3123a612df6d08626f)
(pk 9 29 0xe910f262563b8de0ba9c44c79dedf4486f6cdb1ab1d425513678c24733e1905a26c744bccbd470ac8ec586cc2aae328764dac73fdb2156fd11bccf6ee9e9ba35ab1b3ba5520550b862a2aa22c2894d0d8deed2e9855311ddac35478c20f895e64534c637ba538631725b88b6cbcc68915a222ae38474cda556ca253d1339667cdddb79fde1a96f4e1b03e53ed5793d4531b64425b8895623dec7ae3744557285131d19fdf424137835db97ed8ab4cc38e3f133936b19b73c3bd3d0eba23f719061adbe67cd5109df423786ea2c538c59e5d7398f6c3f26c70127accf8ded339e9436db8dec7a55db70c0ef78428f056316c8aeea85a6553923c47b4a11044ad539260e53eddb31906552d58ed30d86a396988e79de8f38611a11bd02af5a34f743500befbf226de94653133adcaa3f07a2f1bc476c2ad7e39b498ddc8b916ecfdb6986ae18b7556136a3f31957ba5bf44c2e4ef50b4c3511f1e6165452fe3d0acc4ddd637c90c6c2f3fbb36616b3947867c00bef7eada7b6ddb2551be443a3b7562393d318aa0a259e5a8a2025ba2f1b1c4c45a67255ef0d4d33bc8b67cf85523421b1d1dd50b4caae1987)))))))))))
(br 238
(pk 6 28 0x6cc9db37c5a41a6796e51f41152145a1b0701d42d36e91e1a889b69e6ee10885dd1538dee3)
(br 262
(pk 7 29 0x84c45780fc1eac56dc04dbe898d82a3e13abedc96ab799f6e950f27ae4cf14596a5a228b9cc22a626167cdef04b4147acf6537765bcc0b527189719555b393bd8edde7d3441507227448f989bc3533cfe9e1de63041f0851e1b1defb0c58cb449eb370d4bacb5f8b7ef222667b92dfcf91e3a6d85fde3f20d2e4786d04eccb778424f5d291e3ba1)
(pk 9 37 0xf2c5b8b093def05d5e024f739546165f983ecaa7508ad076786a3bb396f5b1053dc0a37f6d1233aabc894ef8793c1885f7488ef66e4f4168389a3e9744a848a1adae8b0673ec63f1458c6830d99bec8cdc1741745ee954047e8693d745a6a153ad12ddb23a20e5e5f8b353edb2eb66f85162f2c3ee86c36fa5efcf2dc6a77810eff3225a29e8173f026ed5e8b01da6a76165a1ae8a696893d0fa1ab077e95178c74a9a1d01d9b0ee8b66e637449e9c7b0f78c435726d9d91217e31cdc9eee9f666ebac72af9d8f4e48facd0f2d451612b54410c090382eb367a3e72896173db9c79115bdde94b7e8f786a18bcc441f2d4e58c13df305d663459fde71e3f4ba3ee89cb0ba519646ad4e8a212ad0602e71e87b37739062b07ae94b5454350744f9aa85598ee9be4195568831744c692c2d343c9e80e28968a289f7aa21a84c4209dcec8c6cf4f0c60bb166fedb1e888093d0847e976393c4da6a7399a558d8133137c8379f44a686c9e838516445b98ee821d92dd9b98ddfd28c7d11d36a1a9766c38bd666308e9a9d850f4571ba3420eb7a223ee8a941cb448ae3cdf1f93c44834343697539def7c1be3a7210ef7d1e32dc54fbdf2783ecad947d847e826f))))))))))
(br 218
(br 143
(pk 7 26 0x1ea62f70e8e66a083bf36d189fcfabf3bea888abd37c93c3fb95d0d9be5be9fc37a8fcc9d7ee8a2a24df71aacefb4dc56e22827d20e12cf686cb7a74be50dfb76c8ac826218979865caa3f558df08d5906d95f9b51d0ad7e97611fd442fda6ecd925593c623f37c045444e4aaa8b4d5e2b20c836e1b2d174f8675a1d2299a4afd364f0d93)
(br 185
(pk 9 28 0x2fdbdd55afa668a7d1bcb74b30eb358d59e35c10220c93f80b4d5111f2570ac984574ef1354435da1bcfcd6e482bf179be7f148949641222bea919f7923d337b9fd5e50c10f9bbce115d08aa9563637c7c7d91759fc062f915f95dea5bae8bdb47e67931f6e45f3795676ed4e33f88844bc22ba1302826e9f9cbbe6e85a1f410191f5d08e109397933f9ce67df8daed97476ca8f41891d48b722772dc5ecf74ccf47cf62e8123ee71a51ac3e6bdaffc85221a81fa16788faf99cba04db148acf38f74bb045b8debe7e47cfee3188fd06a21126797267aa845c68a2f1f99f566ab92dd75b7cc36bd68545e49f320abaac9b0f8fc47d4223b7e4cf2618819aae426aa2df6f096eba1b1b861b7dd0c5fca10c5fc8a28ab0f99e44b7d33f904c63e1be2b3fdbb9ce3db2e906a16d4dd3f2ad85b6a2112635eeb3c7b17f996eaa18a791f726e8ddda83b6c226722207d04ba03078b723511bafe73e62de832a8dfc79ce1d4123e459eda5b812dd54837e07c23362af2d936a1ae1106cfa8956e73f374ec4ce6ad)
(br 213
(pk 8 27 0xd9174abe67d508ed488336e3b1336aeb75ad7e3a71b6a6d7999fe4ba97ca1339a89bb34366d0f80f97afd9e25508886ccf5530cd33cfccf726da8c7c0f8361287c37ab367a26d3b189029c96984b76fa989066f8a9c644da35012de5512b3c6d07cbad68a5e3d9ba3553a5c06acd9a899ee473e62a8d9bb34da4c33e03e2bb779bc86d3477a607ccf17ed0dcd3a74b865b4478f9b5a79e81f3d98668da622d3f174999e0fb93dc6c557a96ee7cf5485eda550c7d4da5a79b6476e54e11a16986c6fd485b0d0b48f87c45acda167440c542f5d429b6296e7fd308e362a9f96f4e6d26617213f336ab83b2e3d7761a0f10b6f04d62f2ba244db454dab9c832a9bea74b8c5a67f4f)
(br 73
(pk 7 22 0x3091f4dbc85efe5dda0122089691cc23f368e9aa3507488edae49b6a25fb3f4e495c55e50d678741d22191bb24555e89da7f77c927e5be99048e2495f68bc7e1b8755e225a96975399499c96ec27f2de6d5514123fb62e911ed2e6d26721f368ec5462e7435a6aa2e8984f6a48ed427d06bacb7d33769c7ebf414bf98562d1d8d8bfab37da6314f)
(br 227
(pk 8 28 0x67ed8dc174344a3b3d7591f2d4bacd4e0fe3e7f59a9c572dddc31f323f5117c99874c35da6db91133cab11fef5999799e64c5ad3da224d1a99f5120d02818ed8b55169a686bb50d4b2cce72eaff096f9e3a3deb723ebebf13da1a8cff3a88638f47f67c34c334741b9b6460984ab45d7a8fc5537b655da0eb936932dea2d32dc886a33d84ffea723ceddc61a9117c1a3798759f45ace1f6fe9713868655ebf23fb4c3ad4ed34345a960dc4608bf1ef766867c3bc3717ba5dd6b558ed2eb3538b4aa26d35476876e4d91a888aa0aed2eeebcc2d868767e67d44b7726dcd1d1cb760ea9062616db78f8b4ce265bb908f984608de18c34b7d33769ccfa8ea42bed1b099c9fda6c2a74f)
(br 52
(pk 7 22 0xb71d075848b4c11c21f369579c31820eec8ab14df1d9b36220367bcfb595cba0fb4c22e551418f839c36eb78de5bd08e761b76da9e1a02c1de8b4f743501aa2a139074162a0244aa37831da765a6d2600dcb4c629e1b)
(br 45
(pk 8 24 0x7f658447169741f74534b78bc372fc8fba3f1537c5a0fed9ac984d54f351da2233c57b40fe1d31544c47cc11f68e3617798faa1a2647cfdd136d5444265a0f935ba315450dcf70523e11fbcdd4f44cc2447b2dcbc22b7846a23f435e65247c76e4dd2cd1f16a9f6d516991fc22211726ec352ce89b4c4762d135f86a679133c76e4db511c623b73447f087cdb425feb1d1b498d8460862cf394f)
(br 120
(pk 4 10 0x377bf6a8a97d0447da41c22bb7)
(br 100
(pk 8 28 0x1b5ad35168ee0feee1a96b6e5bc4713545e69a1b5d6d653a37ee756c8f9fa1a2b4bfcf0ac6d99f2de43c7e4cfad555385ac2623b1ef6cc244cf05acfdbb62b4dd1bb59b6aa6d5bcda351137730cdc7ecc1b984adaff6e3eb31336d54760df9c450d369e5272b9cc3de1b8de3b2d3769e694316103ec2b709ae95ce303db2a86a222ec34dda71b72a3e3b2d19f1f0cfb46ed65bcbf261a889b6a28696af3925bb6a6959e6d5bc9b6711cda4c9613f34d0da1b66bd6a5ccf7211fdbda9a57fe672de974344d4e6bc25a9b5251fb7169c8896f510da050636e553d70875a0f89eddb3091157ccdb34556129f753d2dc08f661720ecab9f510da5c33e6b1320c362d39f545123f4354e97614f)
(br 234
(pk 5 17 0x61394496ae337de63153b58ed3436d936ae8a1a4f)
(br 241
(pk 9 36 0xe4776a8fd2e1b894767d36acf0d535b46d31034e3f3e03bbbdb913ed5a6d8db1f024fa376eef3e41b3ce7c78de17fbbb6378a937c766d18a6bcc3a3b37e48aa6fb8c8906e72d57cc3acb7a1368c534dbdd154ecba11e7317c647c23847b56ce7dc6d98a6cdd6174404adb5375b4fad6a12b8dbdd6d8f96f6697ca0770b6b75be41f7ad36c6115dba3e45d16d36988accafdce238fd2e0483e9a828f9cf857848f9891f892d4ef00a7f0d764df0c78e33e309112cc5b52eed46f1b4ca63b6556799ee52eef98758ab43da50fb4d778fcb71d599fd2e3b3107cb50d4cecf2ddc88e5bf989385bb04316d4b3390af0bffe708b7c6d188129b24353ea8764835eb54e155b5ad42159c8edbbff52d9cf8473c5486a9a5ab8cc2df20d02985b4f33b739bb6ebf1cb772aa6de44a41a6bcc8b58de11a153942184c7750aef1ecb507a99a6d43b655678aae5df0cf9861a612cf3ea203e4461b7313a222d673e5607dc8de189d9686cd622c2314f0893)
(pk 8 27 0x31738aedd4b601dd20c365a9cf8a937c031139c211fdbdde32686d5e7247368db1f11db0d4df20caa820f9747620dc86fdc33d55c80a696a6d5e4366f906d91fa96ce7c54b8f33e20d9f5139e1a2676ed96d0ad6e626c8d5ac55cf36c34b767ab60f4b50c4ac47436252e67d44df0de535a786ff181393cafba033120d9e20eeb6f930b957954365a2dc8931b774da2f1bb58943bba3f1bcba3b0c5fc31e7358d47f86bccdfdb4b89a0aa5dd42a88e772191d11c055b71a6911c8c733f2411f314d00eb7386ea7da0feea9b96f04a755bff96a6e8d4c2df20c9ecf2dea2267277))))))))))))
(br 226
(br 80
(pk 7 24 0x1ffbd6e7f1d8b58ea131e80e670856ec9cdf79b4c3b1aed110eea26db1d6e32d480b88ff2cf71542d38a7b7269703bcb00a10a9f6c177786a9ae4778ec6f41d0d53f9aa8bfdb846a8c8c57edbb6c27f69b1c4d514ba7816e7b1b29be59c2ba2c7b0d49ec208f856644c356678156c8f9f85b4e973bdc9de4c7fd30f83bb3131b)
(pk 9 34 0xa9329dc07cee6d959ceaf47cfe89652a78b4cc2828525988959f6ea708fe6ad98c8a68051db6b6431e9b3747d4e0b7383fdbacd84c8ffe67bf8f2de9cc23f852dc6a7bcccf7619a62cf20f7471314f0b7238081eb6dc770a693c76cf0a979f7a96da6455b1fa1ada418adbe0c7e13fdb9b56c80505c83279c4ec6237a9dc831db0c54ecfb7055fc4b82dd01a6c831d0cc4b4c5bbbc76e58ed3449ba62d9f300a5ce78c59f6cfe3da66c1aa24796aaf4dba2dad344907e4caf7189028f63f43468aa22ac196aaf0131e41b4cdf9a78f1ce7a78f339b72ea66bf4dbdd349ef241ba2896993cb3688d8b35f1941c5173b8a6626f3f6ed34b9de136337c547b11dc4baf2838dc23e10c72c880906a11f9b500a2b1bd4e8552da1b278ed4b6d95519f1f31c98884e1a5509e58052dcc40099b70d93d358f84767f1fc7e268694edb6782e6fee9e6aa1b33d3c764703f2e0dd9e79912df2c7f8691f3f32c999e3b188135133e686cdd4fad83acf4ccc7b090601462d927a6b9ab))
(br 234
(br 141
(pk 9 26 0x23962398d0d92313921b2b595d663fe38fecfd310d9e419fd4e3b554b8fea76539189336c35739f9b6c74f09ed71227f6eebf73b68ec6f53855f173a098dff7403c6136dca679ff1ce743cdaaa2ca6363a9d07a533f4c62679f99ec718d9a5d1548559ee4c39ba92135db8dd1188ff18bf888fc274e9708c133d3ce46ebb55fb9c76a52822a43451ff1cb7a745526eed377a531cfce7896edb44b8d569a1b27b6493ba31248fd66724f6563bb531f4c676797c99b631e9473154e5f786088adba2a974a0307d3613b3db46fe9b64dde74d3598abccf72c59decf538de2b738aaa8099e9e786778d926c7ab3fc1759f1bc7638eec94118876e4452ea769f932c4c6271f1099f98e0f3bd9ef2f3e5d8de3b55136e210a0f9e0bb9208988a784f684e9d2f47)
(pk 9 31 0x18c83ebdb7204d30eb7048af6eac99061faa8e7882edd53a5cfe1b47da6c21885a48bcfe5d2b88e60adf38c51fca85577decf11f238acd3bf1c313f0c4311bd98fe9e3271b1ba6796d99da5c27aff6cda93d6ab1c987db272aeddd160bd08d93646d16ac2163d52d8a91da849e8ee4f013180520ea209abe9804edd39660ba9fa3b45bb18d444111518caedc3574427738edba34f778d34cf4f0885c15daeddba55e5514d279b52d456d91db8d06da390d5b64f2a90670c768a4780566ee7508adbe113786c0ba0e63046ced5089b9c4584ff0ff855e1082dcafbc647e77f4582ed36ae7edab0451f2f16a9b55a6abd0d2e36e7f90de53bd9eb757a1ad30195cdd7f414b83c2b18d0d1318e86dc3559f23ec222868ff74ef09dbba2e3111085fefd94b9bafe1bf534e9c6f1d8f547cd3c27fdd508f7b7226d88b1863da7f42afd044d2e0f2dd0d2b08d38de0bf3cecb7e8968dd55eda791f73b908b9d7e1182d637a9db5b213fbc939d1c2d96782ee7169974d7e82223fd3ee8fc222b152fb9dd2b8c836c93cfef2a71bc7e4cef67a9d847e86a1e37bcb8ea26d9d99bb9e21f))
(br 242
(br 143
(pk 7 25 0x1b603842e4544869b4d721c9956d0a26df31edd2dd064473c6ab2dcc493a6c70c624b7258abed4eb30105c76f29a9b18b908e545698fccf53e38c72ed6014927e618dc89a5d8505513fa9c055eab18add8ed3d91e5c89a799fb4223b5596ec631209fc7eb3dd33f1dc65a6d1b)
(br 213
(pk 8 25 0x16f042e1b4d07c070ea2916d36a369b6fcb7740b61074896eaa6ec51f8963e34f77585acf1ec7e1d31b8dac62d3a8844983a16aad5454a6bcc367489b6d081ed1537043a0f912ff74fe67b761485d6260f11acf05d541f4d6b723375518b4d42973f9d8de30eed382ddd8691ad93eb5acd5603a286d0a6e9d893d08de975399f0d11129547ff3089303ecfd3155caec8d26f1c525f1695dad5edad318a9d2e7f4f)
(br 227
(pk 7 27 0x3a745d1da3baac46dd9beeb1d0a268a33b90423155088d4071543b9e699ceb37576745a64b63c354ea88cf55319d25bb936a3123c7b01d4edd24edf311fdb0750f386479d20393d5458fb405a672a79a111b09b1c5ae74f104b444e4ec6f)
(br 241
(br 101
(pk 4 12 0x44e5aaaf2bb4c628d1fa9d2e7f61)
(br 80
(pk 5 13 0xece977862b70be11da1aa7dd112a847cc8f8d84498aae46f)
(br 96
(pk 1 0 0x10d)
(br 73
(pk 6 18 0x1ba2d6d391fcc8aa0679c733d5c18ed8f9b4fcb7a7e76c9be2b1bc831fbc9fd4b673e20a748a91dc62dd8297)
(br 52
(pk 5 19 0x185fdcb4d1263ccdcc7ce612b18cc41de31fdb9b53a5b20eee8ed0d2de9c6f)
(br 45
(pk 6 16 0x5b8c48fe11fb8c2ddd30cd1ee31b76da896f56416791fdd1bd569b244cdb8e6eade1a1ce7b0b8d4e378ed374d6fde72c73f8c483791f8e986b8c7637a854eddf3)
(br 38
(pk 6 21 0x9939b718b686a9b843770c91bd9462d6a16706aab5530eca9c4c225a6dc736c34c2dba6699b4b4c6adb8d94e953a1a72af130f81f6da8855dada82891f3)
(pk 9 26 0x33ddddb0103ee50a4b0d7098c7626dac72ae69b5224db35de626116c34cf114dd30ab48b09076e5bb96b36a378fdbb046dcfa8882145548a2556f23f3bf746f154ed516cc167556d44895cea8bc98c76d91fb7474db1478cda8173130cd01fdda703e1d868c6cf3091794dd3ed28d3b74344763a5c6f0dd42a71ddc6ab1d8c5bbe6308836ee5c60f9136f754e612d2498b68379a679333f1dc9fd4e26a5b60ce7cdab646f1dde47e63c8371b7557e667ade1a6798488de3b4dd30efb718aaa1ac3510ab39c36eda39d908f1957acda9b4c4763798684234e55c34dacf41d3ed2f7ad3bc198f81f23b6555459e671303ee50d63843b71d8ee31718fd0d50b5a5d4eddf30aa15edb7d301efaa9cdbb9cae73ea8bc8ac898f1bcdf1d906d936ad6dd8207cdbdb357ad2ac36caacf6e0f4e7dc6257955b748b69df4e6d6d41d41aa217edcff6571b4d563d80e8a976b3a4fa41a854eddf30f70d374c46f1d9866a05017221118a1e3b553e8dea750aac36cc95d2eb3223aa898423b647abda61f30cd19fb5853611db36e6aa207eac82e63e237bcfedd1fb8d429753aafcc82cfc71b4b61a6d2619f))))))))
(br 80
(pk 6 26 0x50bbd93adc9a4f42c5ac62b42d890d55603b3d148a6f4342d6726a03ec966760436fa66cd3ee8891f1b0efed5be3bcc224c7f4f3bdc867190d9155)
(br 73
(pk 7 22 0x9645b51fab4936cc49256986240f8d4559e49670210fe9847a70c91dd36934b925c8e5558e08bbccea13bcaa2db9becf6b8210dacae92aa3bfbaa137769bb4e3f4bf98548d90d3fb4ce4cfef4f)
(br 100
(pk 6 13 0x6e9c8636e33d3c0fe119672dea29ec23a8feebcc3f748c4dda715ea24599e7334c22a462a8986de484584c7b7377ccc7ccfcd8aa3611af)
(br 96
(pk 0 0 0x0)
(br 101
(pk 3 3 0x14ec3b655)
(br 52
(pk 6 18 0x3b859b912451476556389b3cefd6d3076096f51089db1f16b4c7b42b1c4d9e69eb1d9d2c618cc23a2b79223b726ed387723c7b451f899b55398c9e9d2d96d436846f)
(br 192
(pk 4 9 0x62fea107edde61d4baa2c713)
(br 45
(pk 8 21 0x6385c65523e568deb4a3b3f8ab5a844c238e2dc56e3da2241c29ba636e7d44c2cf18b646f1db90becf82dd2ff684474c3c623ec2625dd93bdb74c67aaf999f511b86deddd18456dc89abac109bc108d54230afb3db6a22df6b0b8de5511bc769ba667e386122dd8218edc35daf333dc9b734cfa88dd7ad1d18fb09be5b96f848898b41f2df4cb7c70dfafc781db36d30f1b1c1badcb7c277e7c7ce3574b8d3dbacef3b1bc234208aad6cc2313fab441cf61719b7745532e1d31571fcf8b7dda7)
(br 38
(pk 7 21 0x312bda0f8745aa74107a02418156582345136e3bb8c6244b71a89b1d9e0c51f1deeb58dea153ec9fc6555c61380b7720d9e9b73a9cdabca6b646399f30955b231a8abc63068db91d32dc5179abdb5ba64ee8b4c83158ee9a82df)
(br 31
(pk 8 27 0x1972d661390dc94580d41422aad63b8deef8ddc3c661396908accabee616d54e2083f6ee896862a70b4899eaa39b334a5f284585ba6d30ed8c4e7c770d64a5c76d6a730d090637b270aae45ada16d9a5c6f30d09fc234ed620ed98caa455168aedc548f673e63d125bf1a9c831d91189b56d1ce79662d632dc08fcf7c2491b74559875b26d4762a46f4b8eea10ce16b538fdc799f33c93854e6d53476d918d44b72aa68ec55cba637cdabf31edb4c83579559e2a811bbb4fc82e4db518f99ec38e5bb693)
(br 17
(pk 8 24 0x19221b4c5e682e7dddb6c862aa16970b9187741ebcdb2671b986a211cf16e288ee9b8431da5b959b7ccc3b324224cc2cfc70c305ba6f8ac883eda378ed3551d306582aacf4622b31e892be48a566ad9752e57b7671da9de5341f22dae946f1fb8f33e03dc7dcfb61aee81f239543a26c70ab6e632236c7f2e86e748b536f22b39f0d5548b9031ef11db01639559e3f2df4cb7722dfbc62e3796dccfbbe67b6d44d367eb1fcec6f1b6db6f426ed3f694328302a8acc83f6ef322cf4d6d33db51d9ba624141a05)
(pk 9 27 0x196ac916a3e892dc3e9a312202e36d0c7a5319b76463c7a3b308db550fee467098f08c7cdab66dc0b76c47da556b79a9ce4c4db830822a5c8aa636e391ba96db26d561fbc6f83aaa2dccf80fe1a88721088fde2a73c224cc2cfc70c7dec21b97d4e378ed35511860a683e474ce88aa07c43738536a76cdb8efda6379a08ad538a9c988441f1d9b54d318ab65c64703f511e452024308447ef1539e0aae6dcc7b65d11f8eee3ccf862cf112d089320b3f1c77ed6107c769ba641f7ad3f71b096fbbb061d52d9cf8a91dce43698edf8f1363aa21a85bed9550a9b859e6322679d8c23955b7738ecdab65e47e0dcee31ccf815b8f08a91d91369896ee318968c2551f86a31b7ccf8e5d319f15405b19543bb6cf089dd99f1848b977c1dd637877a116eaa2b0118bcaa29ba65bd3f6946eee467a139f60cc60f472aa378ec62e36b539b54d0c7742bd30aada3fb739f60d5136a378ed4ee34d18e67c828379a05))))))))))))))))
(br 250
(br 176
(pk 8 29 0x3965cb6719cca25c4548ce623381db96e319b3287c27223f4d74af2194193ccbd971b6a1a4d0ac89d104e31993091b70898d66ab4f61a98668ffe66218a7b3d9641ee81567a191e397f1909dce45349eaf36a20d9fba27ec99fe5745d67b9c9e9ada86d4407f96b37a88b9cf7798ce3dd1449fcc78be6271e34b9c7b483434ec365988a3e1a92c7e970fc99cb0a14cf1179f25a156697393770ae96f5133ceccf4f2df2cca3b55ab)
(br 156
(pk 7 32 0x19f6ea1cf1451263cda8fd0a029a13bcb59be0486f4dba73e2a59b8117396ef01c36419be71ee8a85a6768ae718f6ca2436419bee8a5da6a14f2dc76cdd14df739dd67ca173a28edba3f6cf10bc836ee16d03b6ff44830da6b5f18c6626cb2d1f779be6f)
(br 141
(pk 8 28 0xbc4cc6e71fa9c446e9792d154e3fe21ff8bfc2794db7f178098d5b67eeb776573a844b23ea11c700fcf11d30cfab1455b2ad756ee7db6563a84b7224196e356998721a7d3de2226cf56cc611e763b4d975499e3c9598f0157a8e6f88ee975cea16539f675236f3ea272391791e3943483926d435539378da61131456d009cb1a8eca71c7449c4de3fcb14e45c57602c8b65b47e868deaa39134f0468fc3fa6ecf72dc8bbe3b6436b779c7ba23780ea171b4c6286a2b69fcec22ab3fc6223b58ed0d07a18ee98ebb3e1b93bcbb6986a3108554735e37d994f2e1b)
(br 121
(pk 7 24 0x174998fbcdd8ffb9949a340657ae966211f95b7f13d1ef090637f8edc63e72dda6443553a5c6eb18c7cea732e986a5b912d081410eeb3d5e93b6426c319f451b6e8b66ddb79c49cfcffc49b136938af111319bc77eea799ee4e22ef3ceb40514471f9ca9d2ed33b)
(pk 9 33 0x779de2f1dd0718f74e3ca6e4f6c77e7976e73869eb3701396e79dba21531da4f13c893e0e71ee8b3742a493d084aaf501c3b2f1690d5e9b7159f18b90d46f4b8f542a1ad6e3bafe469f7841f5c8c65a6d26393f50ba24d2292e30d76d67c6def71699c88c7c62af2cc7e266fb9dd166e2b6e971b5c775fc2fc247cde26e36bbd9603e7a8567c627f3bedd2e6ec7cd910b08df8286d27e799f3693b671e59f7a84cfb70844f17a150d50acc9e8421aeb36cfc3f1b3d4dee26eade3e9735e1083ba4e3dd10849e8dee731f79349c26a66b30dadf6c0bf6c0e2121a289e7ee954214dfbce44263434aa6fb65259b933be3e0760741f69c93c4c45a6e193dcf20dc637d444f598fcaa71ee893d08514368689b8a846f4b9fd1f18abdb5856e521c8e4edea23a4ed90dc6418fc5a86a28c5c584fe37a3e1a9b641dfd9b80eb31dfb734633784f2fc2746bd147fba7c31b4b23c18987288ee8ecbac713509caa2a6e1ba7)))))
(br 258
(br 176
(pk 8 28 0x1be7b98974e4831cf3bbcc6d96b7450d0888246dce1bbdb247d8d0d169748337c868bb6fd167ee898372dd04df1338dfcbaef22dad7c47b77b3c374cc89c308df80c2b2d0a2c7367d0d08ee97fb29b36d7fe44cdb5fcd31e116344906afcb30b3d3c18cf671e70d9b8fc3f83eda5d6674a1a761b21e86b88e6fc137111b91f3f4bacc224ce7437099e9e2e86af74372cdb3bab)
(br 182
(pk 6 31 0xfc1d579bb1e90dc63f59f2d282e23a9bb6a280e71e37a098c63b6e8acd8e67910da9ce969a5d0d)
(br 212
(pk 7 21 0xc244627102cc525576e23b4f698d04e27bdd18d0620e7aa8b3cf24eeb8a9c7f3da5ce417e637584c6e73911db9a33cffb69e1c506dd33228396aa7616d738c4daa693ea20d72c7d8dee7779cb1f586d0d)
(br 266
(pk 7 21 0x1ba63ddd17e6eb3da725b912d4e920e8a0391e47c3f843637f786a6b108224b4e377056b1543c1626256c9bb31b9d341f1d3b50c316786d5411ef610846f4f29d9e77a28de23ba374bc426eed23e82cf2786c211bc082fb7263f39e297)
(br 278
(pk 7 21 0x21ba563d1f9fd2ed68f9b559f18b0a9cd31098e3d8fafdf0d85150f1bdd1622f36993d054fba0db6d444347d67c62d9318ded61a895c8cdd8d144d1f44a1eaa31f44d915aadd12ec7e630db2226d95fa1fde83a1a11822d2e79072b1e645b2c667ebb70d46f4be5864da7fdd1ed4dd0436e959e08db9587b6d42351042e4cfc71ff1)
(br 10
(pk 7 27 0x1f02d828c4c31f4543d6631915458e2641f3c0fe989e11b772679eccddd3de6c8d46f33ce26d8f94e7e23a488eeacc4f72966ea3e0d2a9b84263658fc049ea8b1c04b969888df34087e910945d173afc474350fb76e8f667c1c72b53a463de1ab5a2401c8d396ec61bcfd2fe6085b567154855cf6e8ac73adb5ce39d91053a5154c133c21133ef18eea1a827270dcfd16111b)
(pk 9 29 0x18f111c9e91e87a0e1ab3edc8b598d34cf6f9066d5b2da379de1077476a28de5bafe1bde3f59b8989c57f4e18a9c6a1ec3e826d9167ee81f0139ee402b2bdf6e6226cf0c7eea1a37b6ba204cff218d443673fcdc90633c8a28dedd4348315b6b7c2272a763bdc5a18ed4b0c863b2189bcc7a6cba419be26c715b6a2cf3c566374567c6f9b96364627f63a5c4d67cdfdb4f04504df7d69c30c79dad85c6dd154b673e86a2a927b69b51bd54e2744df18cffb6227d3a3ceb3dd639c954eff31ce79ce9e8aa4313786a418ca92f36d27b9d8e26a771edecaec6eed99566e942f10b64047e23845ca5d1f2dc9abc3e08447cc279641d5439ef4f37628dd4b73b1c4de6623bf7462039be26c754435db560c76e9759955048a6245b2868c7ba41c231c8f57a1a5527a63b76d4377bc7e21012a93dda9a4f5446fd3088d810a0e2b2a86db47e971689b1d8f76cddb769957b21e4fe1b90d67d6757dec2e338f3a4e1b1ec348f744dda70cfdb23d84eb7bd4fd2844c437c11b7de2523d0f09ba9cbada8bae4dde7e8b)))))))
(br 266
(br 143
(pk 8 35 0x2f19f2f912eda34efb8924742157b97aa6c77249790c5a7d5082e8adb9e7f69ba2310b3311537d945bb68a1d36f1279956f848367b4c7fba6da713f1d2e5b930325def5fb2acc876e59e78458c6facc420b9948f31ba27f55b7454741db3edaa16b450a931fa5cca2f3fa5c62ab4498c7edd926567e994237e9d07279f44c62f2e23f449078e5f977641cb7bf9e032798f4d396cacb3f563b8c62854da2edb6b5b4d2e6cbf9df98e4ca288aa6c2b4e83db8df3b6b1be0667e98c662f732a84174db1eba51dc21f215b6668aa9e1ad443dcbd0a252263c968ac759f1898da6108552342e3396ce506f24f4d44b74d315b1d421ab7ca8ec9ba171bc725554483698c514ee08bb1b)
(br 185
(pk 8 22 0xcfcb6e2a6f8fccea73e1a355cd57f1680491e739ebc8f1fc7e2f38f790ed5ff7493b2b1d15cebff31e7b63f35648dec773abc8f01e9455e7a1e67c5338bc8f5089ed0df155599c266fcf6edaa886a1ed74dd3f4284498fb7e18eb1d309fd3cd30d4850c62bc96efe572237975ae08446c6d7c3084047e1aa9d7e82afdd2eb1da6a123d51d93bdc83fbb5dd7790dd105a2b6b4c0551393b)
(br 213
(pk 9 28 0x8704652e67d086c1f4d3371d22d96d1d9de3b0eee987597e9b6d0caab1d144acf16e176c8c4369ba667eb33c4267d09b3518f8de11a7104552eb356ddf6ecf69987a2312b99fb2379b69c0fd786cb4cf266cbbdee6773ef7daa3b63ba2d31880ed190d444aa1d3de0b875429753afda6310d447ccf3030dbdb9e799161538ab0b3647c4d146f0162de67f2a8ed4e1a88ae84c2147c6c18aad79e7d84ce0237a9c7b42a85a6262336acca679fc558ed3da344db694b9f58b0d9959e316b349fc23bb04dac2db53a5cd37f374c4cfc722cb76df30ac99b6b507a01975ada62667ed671b73c2304fea70c5b530d44fa69f989d5491f678070aa7058ab4d2f3611af0785a0439e33fbc17db53a876906551899e44cf8909b6b18a8edb0ec87636678988cd23d7608a6ce77fdb1fabc8f5facf9b54bb4c62a74f)
(br 227
(br 224
(pk 0 0 0x0)
(br 182
(pk 5 18 0x924f448a8ee1b457a8b504625d9defec7111fa5da6a7)
(br 101
(pk 5 19 0x209c9c793d0bbb9ce1ba222d316b1e8423f59f4bb6584fea7)
(br 34
(pk 5 16 0x316d7450f01dd28429a71ec7ab3e70c7b23d4ec21b)
(br 80
(pk 5 22 0x2f35150a4780e1a98c4a3f79a9d662d63b4c4ce512551b7b73c3697)
(br 53
(pk 7 19 0x31616da3fb504192523de1a9e74e4196f8f402fbbb4426dbcd0a47e083cdaf4877dbaac48635fb9c07bbb220912fcc670dce23ba861c7b631db352e33f691f18aad0acf744ab6e1abccef262d3bd9ee4316d4cf9a3a1b)
(br 73
(pk 6 21 0x3bef70188e7f798b4babfdb6389b4ce4b72297448dbb72ea148f44a6f086a678dfdd821ba568937dcfb63b86a47b6a1b)
(br 44
(pk 5 11 0x33d4ec2dbdd110770abc065db719fb7acda351bacfb7c7a77cd)
(br 35
(pk 7 24 0xc336db6e2a8a0eaa89a14f4a5c866e92ba52dd8cdb9e36e798cba26c7bb26d61745b1d8f5a7acdd1a83acf5b95cba96679259fb7cc8253e1109b6680ee1b71ed9e55ed1ba6525a6c741d61a9bb342e6d1b06768423b80a9d05c6f2e8b05dcef362d5e8937caa5bf4534350db4db5)
(pk 9 26 0x3a0fb2d337ef37f6c3502c210ea2f476a08414f50f71a2f79113638dbabcf057ba5567e981d22e42a9128e2b0eb9c35dd36d9e5d0d5b50de34a6b02d9ba2907744db260aa7da5febef36e79b6686a1b1af0886a5dc77ee954dd0e955d2b3ce1b1c21b76b2e9cf4590436dafbc3a5dda83ba73aaa686c55edcf0d64b653e3d106ddb28521b5535e68a26f567b1c36634b86ad655ed3d2ed43d8193d9145b71298c471682d0ad902f68fbd626c708e9985c9688abdb9e6d1a9b669b46ddfe72fb557e3f31aad662d413089488422636eaf3c776386a5bd3883ba5567e981d22e4012f87aa4f7bd0f6c9c79c30d58e10a9cba73d16411b7b50774aa74588e79b6686a6d1b92d94f8f441b779b3d8e5d31a5c356b36f69bb34366dd93d2ed41d07b66e268b6e44f3d65b957b73c3529cdb5fd933e69b46ddf5eb42a0ee16eaacdf67892be2bb469ed61d61a9bb343617))))))))))
(br 241
(pk 8 31 0x17e1fb71560aa70d5150a453542da6330a1582a2a9d42e7319cf44ef550c4ed8e26cf0c5b46f0c668ec3550a9db536b58ee6733dca5d4e238b58e26890d41e31f511fcd5cf31e3f6eacc6f63a9d2e3bb8d42d689f31ca0c18f784226c75446f50ec80be79af0ba2225530d44626d8a3da1403e391f9a53f99b40759f4da68c4983ae6acef11678dea7188ed374c613be1567d148b686acf6c846a267a25e47ee331e6f906976cb741e3b1bdae08db021b7dbbacf2a96f513bf65e634c473de54e7f74536846f4b8ed761d8d82eb1c224c5a8d2b9ffbdce379574282b3e1aba23131a9c7e97db4f)
(br 80
(pk 6 20 0x1b40b45e8b4c10e7aa2f31336e843677a78888bdfb267b93769cc26f4b8c7cf7452ea73b1ad1f05a2ed16aad8b12ed8ad69eea249e721b2c3aa2621155)
(br 73
(pk 8 27 0x2201263b4aacf115ac76f367eea9f652e2a9308d44c3b7de26c759f6ca252e10a846f538ecaa1aba2453111ab33dc823b3c5fb58e3b39111bcc34e3f4b369847ea72b80cc67f15a893167abc8f50aa2da88f33f752e7f1df0f8ed0a67aa8a8999eddf330d0987599f511d056459e378eccfa60acef55225f74a3f797190a6241a2acf9b537c6f6cb58eccf11dd826d1b0e4fed7deda47abda65f4f)
(br 71
(pk 7 22 0x77ed0ea241f6395535472e8c98f544b45ce41b6c143071505f08a953db98d9eaf4d22337553b1df6ec73960aa8f443633c6fc7f6b0a5c8fc52dea267ec9b6846f538c3b7599e72763dd58c2abdb4f)
(br 101
(pk 5 19 0x26226d4658f403725d73acf8de82e898c7e970d54fb63161)
(br 53
(br 52
(pk 6 22 0x8263859e8a2b1054ba0e44e19d210a9db4daacf83aa7598b5951237e09744515cfba67d44b73186bb241d9e762ad08de1b)
(br 45
(pk 7 22 0x61718ee56ab68f975ce827f0eee88c1cb52b654633f3bd9ee4313b0c4de18ade9c3f5b86a971d98c5595ad5b8908b0d458e11a10d9b5c645223f544da4cdb8e3d96f5b33dcd59b59e3bd3)
(br 38
(pk 7 16 0x3bf75ce63719de4461ef2af4483b37d91d8de6dd095fa61b18cc4bb565dc36e550d4da99f516b33f4cb7f34d0d9b4c4e699f6788c1d66612a4b52844273eb0d9d1d91d8e5b530d44623791633f6e05)
(br 31
(pk 6 21 0x33dace58e7a444dddb3fd59b7d173862c626e8b639bba6479c831128a36e9247bc353bcde188deaf1369b1ce444423d76b5d39b446a2416d3b15445d1a1)
(br 17
(pk 8 29 0xef1b4c76c6f13638ddf0b1d2e254d09dee1b7920dc6108ec6f6e911848d44af2a570107d3595e4272e9bee71586c837ba4a5d67c76108de4733e17fb76c5a522e72a8f3b76ce67d8e61a88ec6fab098b5adb2778116e77eed5b58425ea5b152c7a631f9b7c65bf44cf726eb6a5bd4472da765b988566fed28838f66367957bce4b72210a9c6f36e69bada99f51369d9061b40a02fabdbb6557398dd10a7c36e44a71a8db9f5133dc62389a4b6b5e67c557237bbe3091a106a77aabca686dee3bd3)
(pk 8 27 0x718c48bb4553445ce6fed8ad2c3ee8ecda3508f4dfdd23805eeeda29bec150a1aa87a218aab33e77e389b3c31a88a91b43a8923d67898bea13f1ef6de655368dd59854ecf6cb93028e3db11dd168ab8e3b0d44d9e37a84dbaccfa89061b15219fb627b435538884709e6b503e569b71ccf9a1bab30a9d9ed973deb422c2dd4d0d8ef4c2e98cabb6bf2dfa2d8ee73901f0edb913cea236dbe67c222ee3eb7bd835446273b2378239f420c76dceccf91eda8446a6788b0a68c74c838ab9e77da50ee77afc886a6deb1bd42cf33cec5be78421d539061907c88c46f5871b76f1e96ea161538ef33e61e7375f4316d411f754f3551077ab73b8ce44551f30da05))))))
(br 44
(pk 6 20 0xca0e91679758e9777d829e96a98dc632c7ab3fa9d05d1699c96e44b72eb9ce58f87bc350fea761efddccf6d53d4453ee80fa0db91108c24684ef9a378939ea73b)
(br 35
(pk 9 29 0xa1308bfba37bfb7b4cfa5b0bb9ba35ab63899b535a244a63308eedee954225accf961c35136398855b711a8907679d9b71e96ee46f36846dc765d4d544df6389b33e1ba70acddedfa22a8aa4435d31b6a133dd63dd59b5318cf7698835025bd44b7e333f1e9ba1ae99bbd12ddc8de11a7ed299e6d4776b0846f0e9c888454384da2262117d36e67cdb67f99b6a26da736e69b78f436814d6dacf0d98c2eee32ac47f3f693d3fa0ba22aa898c4c2aed91ef0d58e6da1364471e82522e467ed2ae98b72dd548b6b9c74cf393b17cde6eb6d3af5a1df5397faf6c013b6be446f1170b588c7c7991a889b1c0aedf7711d3309b79ee4f48dbcfa10cf8d6929b1aeaf698d0775515091fcf0db1c4c1a52a9b5b52dddfa66db0e3d0dbb6bfd108b0b930e678eec25b85fad07742b67ba66d6333cfc11b7e31b6dc7e9769b0e3d302b6df5ac19d26e8d489e31dc41edcadcea5b308246defd92d462b0e088c435b773a143deeb5afd5e3a2dcc4bae763b6a34f68c5c7510ab3c44ec31379b49b869c24e1223b73aa48398cdf451dc0e8cfdf84c67a44addc3522c718f5b3c5f18a9cec23513bf4c6f33e8437a9)
(br 17
(pk 9 32 0x5fb7dac272b3f563bb9cba6363b1e82fdb9ce122b711084c78aeace5ce632e9062b512c2177638eeb3e6d733e6df184353a24e58e1a84357b217dc9d82d2aaedd516ce12a898a876b85cb1c770d4c38de113b61a8a9b7af75043637b33ea8b1caa6220874899ebf0d5ce5d31b1c57695413d0847b41d7c8b68ff33e6116f579f510ad9ee46f77c6ded0a2abd11848d082107dba6ef9e378ef4ca72a2e719c15dbba5567afb1cb7a7ef0d4cf1110833f6d87bd7da61a8dbf5a7639c85cf486efba2feded2a8c225b722538d4b723cdbdabf36e7b9ccb512eb1ce42eef855cf3b33e84d66f0cf87b17c0e9eedda683ba31aa8dd2da7136399ee786aa34a17c7b22d631ed3d29e9859edb420c7bcc2dd222ad0abc364701f01b6b2a16dd144ccf73cbac706bad425e19fb6be26e72eb1c770d446b617f69f8b7cfa88c292f357975e5348b9209bccf18a85a6c711393bd520ea298c7701dc36e0fb9c561aa69130eb63b3ccfa89ba727667889c95534761098f4c3137a8437a9)
(br 8
(pk 6 22 0x7f9e26856b38f1bcc63d954558337c4411a3b2bcdad9e0095fabda5db70d58e6d4a73b8abd136d08ef229a1b6c94fba378ed8ed7a62ab9)
(br 45
(pk 8 24 0x55add7d9fde6dd3ee89b1c77a9f0910d45ba9c8b930510956c2be41dbb1c770d4dda73bd8c2a91c7a6e9f98e63109b4478c55e881d22e52eef9e9055ac16a7b71ed9ec70b8db9f5107f2bb58e222fb93b209bc6123422f8899e22c394dbe6c708d3aa29a1b1bc77a629daf74aa72cf4536952613b8aa762cdcb39b4fc655fe31859e70c21b7d33bdb6a237a8437a9)
(br 31
(pk 8 19 0x7383a7aed5f4111dd2a9b73c770d4db4e6e8c2be45ac7637e98c246a207cd76e6b7aed3d23b6799eaa1b1bcb4dad3262f8610ebcd9fdf6e45cb1e4ebda6355b3d512e91ebf13639bba672188dd5f4d91f8489ba351f63770916cba2631dc356d6b3bc561098f4c235133dcea4659774db9e47a6d5e3b86a3fd3986fdce65a89758e72171bddf17c63cf1dd8ee89b5a1)
(br 3
(pk 8 28 0xa736caa3e82d35f36e9c444c82e436c72ab3fbc3508b6d4422213d20c437edf698d059fbaa8b4c35639c94e44364185c33d7daf69d8be0b4476f744d8e6d4aacf27a63011faa2e89c9e914587f36f0898896abe0869cd7ce5d638775133f4ce7a2ccf0d5ef0e9df9e7ddb059c9ce44ef555f4b9067a974e44d8ea6e9aa886e9c353d233daf69dc96c826f29ce8c7f6cc25e3d98c5447a5a82cf49130163b4cdb513914f6e47bc35094426d3f8fd2ec7396129c89061b0b85fcf3b17cdf52ee395b9bdf31ed1bf33e6d678569131ba21a9c954b5639de23a618f7444426b16f9ebe221b0b9366f77c5fe131b33eddc353863d91e6f955c68a16fdebe4411ef59f18a68428ba6779d96f5129cde1bd49562fe1a1)
(br 52
(pk 6 28 0xe996d47cdf4b9e912b546d5fef1deddb23b63899b6286a16eb39dc94fbb98caacf38f33e047bd9e70c21b7d32dea2189bd421b)
(pk 9 27 0x6d82bb66d98f5ed23f5166d23d44f19df9ea89b46a5563855ef22083df848b919e31da760fcdbb711dd2ab3cb7a89c9e9145862087afed41efd511084770d43ba7739758e73d166db8c4515ef6bdacf133914f6e458e337da3b7382eaf4486cdf20caaa8b6a1a9e992d855ef611dcda8c41d53b690c54c67a4b536acf4bdbb1dadda81dda6a863d6828fed2eee86ac71b6ef0d709108f188245cbbe493781dc26108f9eb6a298a0f18a98c3511dd36e799e047e0d6f79172188ab9e761b5cfa883b5f2dcc4bac73bc88fce7a2c53af8dbead607cb454c68223ba1caae786a1573d848318b8ea23f92d88fee832be0fb690d8e6d59f6e976b154edda8d5cf1137594b7a7c25b8d58ed65bb6a11e31048b977c8f9bea5dc13da17d54ed85c6311bf33e1b7b435dde89b586846edb9eea1c3a624eeb3d1ec04e4bae763d1dcbf6e8ee5d15b9c363b22632df8c6f33e84dde8b1ca8b6a53e982b36bb534b44c422550d556a8bcd35b5b2a10dba2378ec6261fb4a4908f8af79b5da1d41dd0d89b1caa3576e78a72399f319874c556eee4b7a88627667d0a05)))))))))))))))))))
(br 10
(br 278
(br 26
(pk 6 28 0x3a5b2fdf43c07318424f1523fba319bce3cc78fc7b05c99a3e63c549763ba083f6e437a2f6d515780876df0d95542e8b4c35)
(br 143
(pk 7 23 0x1bf9e570198f44a6d5edd69ba21a994adbf6eddef1d86a9b2dd8cca5e1a25d98c56c1a25ba1a9876cf9a660e73c4d51f34dabd12d30155f91ca0b4db28931aad2c33f7aa9b2a89be63d12af69aac0669856e621ce79f86fb2ed8ed568931eaf0131955d11d33dde8931e9b57b4d56315453c633f975258ea889a5d05d1da1b)
(pk 9 32 0xc4fe749be82e8b67ed1bd4ec270cc27b1be3513638899e23a63b93d0fe2286f78c6621167a1a172dc6a6da8b4c234e3787bfac0fd099e765e4167817448f90dc833defab31ba21aed8c5853c147bd546e889c338f63d508de632f699b67b744da62679d9de9e4f43a6ad8f5d1189f99e04cf15b9302aa86d7617885546e87a3e97043428398c8894e3cdb3d9c30d9d2d6f23f6c9dfba6d989baef1d05fba3f50b4d8e270d33db586a211a71bc762eb1c5a023f4b95c4cc6a153a6caae8b4d5e314f9a50ec654ecf6c87f47d4eabdbef099edd1391104282aa779dfbb84869bc2af3d39db119a1b083b978f0d4ae55db0163d1f82ed9545a62d1bd2ea73fb0a7bef9b6ef18aa2e8b4caa0272b44250a3e64b67afce3d846f2d10e8c4188e88ee81f8f82f7f3b1e663b2179fc7e9e1de097fa617f443f17d441de6e2963d0eb9374ced9021b36f6f1)))
(br 26
(pk 7 26 0x92b3797107d945a49b71f8f677c7c7737c9e7793c6f07f0a9d1f599c7b0b2cce2da8b2d13a5d165d1da6bc9be3a822fa6cbb07c54077d69750f5b93c7b318439e66e5f55db0eea232caae91ecbb44abf65a61a86c8f)
(br 18
(pk 7 32 0x1bdf37becf405a962c1ea0abfbc7b83db8c6e5f5a39749d163c7d6f93b8c6aa5bb7c6edb85cdba17381cf9b3750a298f7be2136d55047744957844cfbc875349e44a8812e75a2739050895249378839590c7336f563882a5dce6f97cfee2e3435b4549d830a6645b3de9bb71d83d2ad39b672b50d431885b2f301a845488296aa75446f794d279688ef4c2a6f96ae71ece51e31)
(br 96
(pk 1 0 0xd9)
(br 222
(pk 7 27 0xaa6d330ad8c83b7caa5d2fcba3a25c3c21739e86a290c4f7f53a5cd9c2679de1f8f85d1898d17bcdf2a8ef6844e542631bf96da5526392aa1ac20ba85b411e3e4dc2f341132a8bae7be48a1d91e72d94f4b0512b6a1a1ba84ec171bd4e7e5a86bb6d3)
(br 262
(pk 7 31 0x19e3a9e8df73f144817e8b4cc6cdd56838c7beddacbb2ae9ccf3da841f0ad56769a66e9e0ee13bd6884286b68de3687e6336c7cc45a651d2e81795b282d15b789d9563523fcfb622cf17f1fb341699bfba1965583b68750f452d101d24171bd4282e373a1bb6e19e655508c83e8f)
(pk 9 37 0xf60895bdcff2d28cb69453d0bdc78eea14341766e8a084f60ef398c6f44ba21ef74c7f799ee18568682e379d8459e67b94482ec2da868c39051be350223a267d0d05d9b8f6115d80d3689b7745beb456a11bdb49e70dd11051daa81d778e44220a3ba2423ce0b86bb6c198f616d43542551875a2110cb4d9d8ac1f7107a4d491053ef376c8ee22386b4ae486da828f876a768226ef6d448e93d0841750b773c6f8380cf78e8123b98d420bb169b09c1f44882ba36e5d8f686b9db4b44e1a0e3be301f6d15b7a72d467b3729b82454a9dd1099111c7f112ab1d3341d9ec28fb9edc75bb4222efde08173e0e761a261c35365bae750a2a953705d9b93d15230e71ec2e888bbd0d1d0e442e774417152221a8ed4e02b44cf20a0f76eb5ab0e3c9e98d8504aa47a1adadd7446f4d278f7bdf3865a2d9d30c66aa6bf82eca1d738427bdf8fe5a4f53b3d18cfc638f8cdf7be0bbeb46fc21ec56b476cab1a91f5f968c531)))))))
(br 18
(br 156
(pk 7 23 0xac0b989decae3cc68a3d9cb9cb44da9d273ee9be36f3f6463d6220b875f5a20b6ef2749b5159be41b9d0aa54b65a273eaa05d9e63cdab75b2e3544b474cb7a1364de0e9cb4498f7784ee737c63b67637f6863cf4f)
(br 121
(pk 7 23 0x167c3b8444d6d9109d3baa6e6350a1a6dcf3769cda4c6dcf042443aaf73f45874ba2a737fbda9508754ddce630748abc8e04246a25b957bae717f647b4343a631863e23d1f5057deda8cf559fcc7dea711d3374d626110349c8f00efcaeaf33f696f4e29f74fcd57f16b9f88ef745ec88a9bb9c3ad359f5a26db3dc863db393b0998c1eabda6a8906d94f)
(pk 9 33 0xc22d5d8f66de30d7a28a3f59eea9c22a9ba1fb632028ff78db67c1c414e9dd3be9dce1a8896fd1ab0ab4f16beb58338f74454a9c9ea1e5a98f71b0b89be5541cc7de0b86ae44f3781eecae7cb3d16b8a482e432fe7b9c549bfb6e34ba9ceccf2a8ec9fa6310e8bda9acb2d2e78440be8866cc5bba65b92ddb6fc5f56cc43bdb2856b434cdbb1804b776d3cdd39434aa9a4fe705a5726fedbbd0d4bb6b8ce3dd13b0f39e6462da8e89eec3f7acc938fd1f20c17cf712ab0a1a73ea11523b96ada1771d93d1bce3dc6e8b4d4e478c567ea2113fa0e891bc176c8ffba00d6fba556799fa667aec629bf49bb8329eb611e75f9de2622e9174fee75fb1d688feda9b231b319eaae4dac77118e6345b722b32ccfc3faab909eb3769c6f7df3889954352ec264427a60198807472bdb533cfc557213397398c171f91e227f53b8da6b3e31f2dd90753afc8f544351889c34cf0c98bca24df3a4b44bfdd71638e68e5d831222b3e9d25a2aa396d4cf26418fc7293b3966789b591eaf69acf9fd3c2cf2dd13f8239fde65b67a238fdeae32f8a937dc50d6d18eda9ceca797f3)))
(br 2
(br 34
(pk 6 28 0x1caafbc5131c51344832232f3cf6d49c3319dfb6dd0d3cd5477e78e8bb4783bd299f071bcb5538c39b518a686c9e3b2d1)
(br 26
(pk 7 27 0x1de18847a62d77ba6ea7b1c3f63e6a33dd3a90ac99ba57373be9b863121895277c51d276f30e8b5ce928fb083e82cf147745493624e4ba5a9ecf315b9da9152820fdb954366fed80865b73b2a3efad1979152189876a50d024512052ed1273e7b60d140483e35791ed3)
(br 278
(pk 9 33 0x3feeaddcead98c055e0fb4ce4aa6f8250958d8140743d145567ef3bf083ef3e83b3c3fbcdc58e9712db8ac427796f0684c34ef237874b7dd0c4ec88317f5fb295d052eaf37c4da6729e189be2ea1e8bde713283b3edc260618a59be0ba9c7637bcb7489cf844a944809d30e73d761bf9e3a394fcb0df53a5cfe8f86bb6c2c6958ee8b4da5dd5ee79a678e911ef74a70ce3c9e83d085ce63c310ba286385832d54ea1745a6555a230b9cbb1fee8754ec71307cdf2a8ee1a07a99f747c35316516b88fc049ee8b61410ea9d5fbbb4830d8256eb2c896a1a8c43a11cf1ba0f116fb184ccd99f34ca9e18ad12669b8e29f8b5acd358e220297453937d0d3b1d289edbbceb48327a021aed16686f78fc04e535849e5af399efa65d79deaa1d8dd580e8849e2f720399d150d3a4c6da03a0dd8d0fda28a625da0ee9deb78399eba5bf4589e6f2dcb7cf31e63745975e7ce7c6f4d2ecbe8f51200fb686e38e9a10626f1a86c31a769abdd1d9)
(br 100
(pk 9 31 0xb304f79d39e5fe7afad7443db91bdc6e711db2172d84e74f0435ef85619b705cc4c770c3505e5bb2db1f6ce44c8301d61ced9db08ece3f01599757e22d3dd509b5c59e9757e0270c9f9f14db388fc9a29060272af7d6881f39d4e47a8f82e1ddd699d25aa846f7f68cb88fd1f3927e786a5bb0b2cfe5f0d976a770c926f0fe8feea84da4f7147f3e290a7f31e0270dce268a72e35a210edd77bc32dcdbcf3772c270d39f585de3335799f342ff3d8fde5d5798f7180b9dd1698c435dac26d9b68fee86a22978a73a786db4a34c8b3f6883223de252f9766d9b37e5757ed08cd6584d3cdba7269bc6ddf8755e77f3b8c3e62c56af31e5a8dea718b8c369b8e021a81b6eb16e7db03d5e1aaefb80f7ee5a223b3f747e8a92c7db1bce188834aa6e74a5ce436869d8e8b2d127a3da9d1f617187637adf7be6de67dceafef69b643539c183acf6f8f33155)
(br 192
(pk 6 28 0x7fcdc076598f145c6e71ecbb4574598831ef656171db9d2838fc89379065a2d367a9c1750a5d8e263b)
(br 171
(pk 6 25 0xb5ea2aad9749e0b9f0cec9a5f630c78ed83bce05cfc2d4d745a29adb336e9d040b02f6e3f7931ee8b2e83e9b4cd163e0eadd4e8f82e8a2a82350167b4d5e41ee91ea1)
(br 143
(pk 7 25 0xcf15596dc8a96ce7c1e86ad65a2f3e618d070eef7d9f05d11e6e4edba63d121337f8c6faecf5397798f37dfbe02af9a394f1574c14e7a68ac04352ba66e31a20331e671076d3405e513d16991eafd920c3b1b)
(pk 9 42 0x630add99de7c3254efd35571864aedc549cf8c386a31f3a29e6df41c553d83e9a63c830d9c33a489de1ddd2799e77aab0aec2091f05acc4c4bde45e3cc5a61a9e632dd9bef3e419debb07c319a1b3bf647f4f6798ecf47c3731e2b6120ce1ba53a462e6a5dcef07461db413107d1436449e74ba5386c7679cf4586201d6320a1e20ae31520f8a2e3edd0720c3670ce7c61f7be3d9d244c2356793c1b6eb0aee4b66d974062c60b37d5b01152e301c41507def83e3d876dd14888e4f13679c9874ddf30ba2e713639cb4d6899fac61dda708d0984de18863309938f01edc7b2ec1f0da0e8a70c173a488993d9e6111f3e23eaa5d83e9a03279c374a74ba2c1718b91574c0629e9c780e6fa0e8a70f7be748f6449e5bb3f75c6726e91ddf33c62b44cfd611a13769c926f9a50d3ef611337c0741c83452ec7b0da69d24f386441ddd0886ac760a6fa289b4caa5df4410b3c8f386e94e9726d9c7deb44cfd65bd3984defbe1779eaf744ae8a3f53a5d66e37aa4b4cec2dcaf7be217cd04ae8fa660b6b1f89a2989e6df20cbb679c8fe031fcc542a7612aabcba47977b2413f9758e0226729e0048b3d5fde1f0c4351bc04df791d93f4c238d8a73cf8c1f508dfb7d2f1))))))))
(br 100
(br 176
(pk 7 23 0x4d36fbc356b7f13012cf9fa140dedd987627514b99ee4dd1da790aefc22767ce92d5333eabdb4e228b08ee8f715edf39977e41ea29a1b0dbcf0d5c5cf07d907f9e9e679adcacfad136cdd1ec8f4441f74ecc38b7223b279899e18dbc34d91d86cb57386a3155)
(pk 9 28 0xd698ba2d0fef01d1548828426785e2389ed839c3217a217b3c2e3d888878b58e83f785a769723d4f33cfc2797d56ba5032e804a781cef4b0dd250f2d462556105dced9b47b011fa5ce4db66261b5472ce2928f9bc6ded27a3ecb4b9fd842eeb3e3ba10fe9e9ad91f9c8a4df428986d51a72dc4fd9259d2b31da5cfe0074f16e78a40f0dc9ea1e5a955c9b61761658dea759f18d37134dbda555086c423539c5f9fe690cedf3d719b7d133e1a3d8fc86d080a9cb7226d61a896e86e99b6e46f3544c6faea9c33009939f6b2bc95cb78f9ba7e1b0dee75f8986bb277ad139e2656998f0da794ecf3b01f5e1f33d9602315fb8c422ec62e753afd67dec19068905c35b774a082a9f6dd2a1e8a83b4d9fba1326bf80abd4fb2133f2154ee95c9ba85131fba5448b7dd5ff16d57aa20241812d96b00372da0274f7a873c9a621a9870dfdb712de6c7e1ab2b9ccb6ed99b56f5157afcef00f3dc9acc754877bf89b1c7ea705d7fb61ac34db11652e9b7b47e5b9fea2e75f845c83d2e6e89a796e8a4f5d2a1e86a0e74a9ce1b6456e71bc62aa6d392aacfa5d4e7f5a21bf3))
(br 80
(pk 8 34 0xe201c6fd082e46dfcc9e86831f559b3dc51fdd3756f833093d36f38936f9c83044df0ba2a1a70c0595cea760d543147de6c272a75091ed36d4350193198ed80acda6cf23f3774638923ce1a9cdf2a906f350ed0b3db27b09fc645603de26a123e08536f27fe2cf3a4c64f2215e9a9d124187c36f7a1aa769ee9ca85688da0f735e8a1a8901c7e4db32d1dd45010bbabdf2a809a8a9c8f69a87643672d84ddc8a44a11f51d23720e7edd0ad8d140705d42d79e23a25de37d3c5ae720c627f33f883e07d07e89550d6986d2ea73b)
(br 143
(pk 9 35 0x167cd9f27dadcefa353317dbe5d1780dc86f875c4069a83d15b969015789ae7ddea892a90d3641e78627f82e4b5386a8a3f0c64b0844759e41ee80accb8e7a9d3639f70d76d67d1263c832a966620ee13fad14b8625a7bb69336c7acd315b9e4acba030c9526b1e9b36dbe555780906dab1c79d95396a5756c065d42a94d80abd4b663caa6f90673e2a5d1188ee1ad44b70a9b6239fde63d1241a154a96ce7d67ccf3b95c3501b742b9b719be26f3caa6fba27645314d8215b29beaf157458e394d9676e5d33f1c3163d4e5bbf8565c832265e3456b046dde5baa76d3fb5f10c5b4da9303d23d5e4180b8e682ff25bc28a90667ec90ad279c7456d18cfc41dc808ac54feda5aa2b8ea2679dc6ced98c047eaf4498f2ab69fc568ada96e6286a5c4dae4f98725518afc65958e9b31e1aba2896ddb4f26c6c08d0acf92c06e353db9e6563136add1da25e4364f4d2d1d3)
(br 101
(pk 6 21 0x18ed69b5780dc45a432b8c515d126dfdb50d38e14b98e5d4486cdf1dc98fe6f0466b67d42d3)
(br 185
(pk 8 33 0x1f850593d2dcf6447f23924081f6d46fadfccc286c71de463e2503f145f3f096a261553cc6acf0211ec8932ddc99e76085e66f3746e8bccb650a3a610f89b3caa3f3977c6df44055ef249dce418fdb2c34207f5862cb4e06474efcf0ceced837e8b5a9c832aaa2a15a20e83e378ecb44dab648a03ba3f3bdcb5a9d2c0fe98cf42a2bc8ac8341c8874213ad0154567c7e45e374ad92d136a0eee9ba7611379ca85ae08471b031dbdd0bcb72dc8edd41e08f626440fb6a77b9006372fafdb23b6578f6795cba0dcfcdb6d44ce47482999bc10a28f6f23f20dd293d1bcb44dab66840bc4244635117fb7ac7fa733d36428183ef2d6572eb1d148b957e01b913f30d83c15316991f1a8fc1ac12e89ed)
(br 96
(pk 0 0 0x0)
(br 73
(pk 9 30 0x7eddb5b38408f9ff67689c2df29b5795c07ba2a6255678565c4d8e6797e1f6cb916a0e4f45e3f0dcbe574da282cba63c8301578a9bfb41f67b1c4db5698e5d118955a75103df0c55455e7074aedce7c35544837922e359f08ee968b646f1d9b6da84462f23f1bdc663c8337c1f59f2d1545b26d476dd9a56b822a892aa316edb8eee36980d15ac32dd7f1549a5fccef3fa9d146bda1a98c522a6fa29fde7ba851db1c4c5b91cf368ab05132ab8d0a73d10e6dc93ba9733c9994b59c08efe3f2170edb1c4ce56899e47f754e5716a5b4c0e8bd8e97c2dad9679688ec6f6b822dfcea2fbe5f847da2d2dc3e1a8dea130b29be6350957a22acf4536cfcd9a74b8441f7236aff6dceb3e9750ba2b444c16fb2625d67ee9bbd1626da846a2c72df4c3115509066fb65a6554cdad9f04cf744ecd33913f36ec6d9ebde622d1fb4d9ec70dc6f05cb441f1da5d4f0d)
(br 213
(br 192
(pk 1 0 0xdd)
(br 52
(pk 6 19 0x38c76da0aa2ed31db23c4688fb18a227de2fef1342abde6efdbb3d3514764435167c5731220fb65b42d47cc6e8ee8aa765b818dcc3acb7d326d3846846f)
(br 45
(pk 7 18 0x110fbcb288e2a63b4aacf13639360fb90c97f1f6d719b4b73d698998f61d1550db9066fb3de5ae0abc23e627f41538eda7bb3436debb4c59e26c769b6a11021221f56caef2af744b44766d4629a55a89c975558ed931e2b52d9cf899688a9738eee318b7483f3)
(pk 9 29 0x7bb3cbd66baa709d360fa34fe031db5acfb971ba256cc535b5ba154c4e4c1768bf9e1139ef0cdbd29b7330e48d47d477959543177b3c89346a18c120c82dbb26da8c7c224c8218b9cdb22cf01f73a3e4daaeaf155b6a25bb92d0db56c045a72f3ea157a9c8db8ab8ef3132d1064c76856e737e6b3c2ee08fed3116ed9be26c7016d483316cf57b771bd4289639b4b7641172b3ee7745c6419689b54d6cd446b55189daf5a156dc1f15b6534dab6b774c04262cc5548a8567dac6f53b8d34da8dbb61aee8aa7667e99068145518a8e319b7122240aa7dd678aba60d56896fce3698b6a67d4456419b4ec6d316986a26c739d92ccf5112d12a854e973f9431f0ebcd8e265be79755e6dcd36a718182fdb5a20d408c36f510070535e6e528b0479155616ea6bc968b6ce8df8440c4cdb331370ab9ee34d9dfba4796e6237951a7e5b309ceb0cf864738af688e820b86aa7dd2a8959e11a889b22dd0f8abe61ebb405ce419bfbb3423e2d4d83d1f9fcba0b8ced8acdf07de7bab4415ed0246f2eb1cc6e70137c832ab6a02f6a1454da5a1a89b1ce4048337d512af4423a6af1d987))))
(br 227
(pk 8 24 0x3dd941bc7c5a623f9535f39bfb7b59e1cdb98c8363d59f1da9c88de151863e76a670dcc2b792af73eeb3de6553bc99d12d78f167f0b916eb31695c5406f29a5d1d86a6fedb3db51d0a8998f6470ba241acfa29b537db5b285679688ec6f6b8208bdf05b59f6ed9d3cf31b1e82e3d91e70d67dd28fde4831ddc6d32d11bcdab5a9c76da9b510ef3120c7e55dac74b8ec6f0dc654f0d)
(br 52
(pk 8 31 0x65e64f42bde658ed521a5d1f2e80c1087d0a8b848db86ad661a16787786ed62acf1dc5ae8bdbdd27a70c8f338c380abcaa194d9741f3393d3864780abedf6914355a21d1da562d416793d1ed5ee723db53769ccdc55cf3b0c266e74a14568f6108ecc59e8bba72a7db57a87646f185ce312351154620e4c8ca162a728545c36e9acf221ab59d1da6e8638764223161a8854d09bb4e189bc24e7ba2c711db539d81d10b1d4dd9b899c327a47a9c76a1544e568cd2861ef73afc5a37a9cc61a18451b74541d517912914d412d136a61dd1bc7686b7c83b3c1fd3)
(br 192
(pk 5 16 0x1eb9587bda6bf16b9cc47e1ba5d8e26a11bd4e3b)
(br 241
(br 120
(pk 4 8 0x1fc244db9e2b36a9a3b2d1)
(br 45
(pk 7 27 0x6786ae720d8e0cf9fb3e3a0ba250a2b8447e0988658c8296ddc6f83555ab41ddd20c8a854ed6cfb7130c76844623bab6378fcdabc906e359f6ef9862b44db3418edb6a9cba37b9c4d8ea1d90e5667f539cf8a90d47771ba2c711db11cec14e2b20cc6cf3dfb74122d69adb51)
(br 38
(pk 6 26 0x3cc516aa89152392b12db9069a3122d66d4c6daa736ec8dea1062da0bbbcc683ba4180f186205e10d47b77b054550a148337ce4abd120e38473c821aba23179b6d44ef263b)
(br 31
(pk 6 20 0x1718ed86a029a55063b7e3ceff3e1886217dac71367815e51b7152f274f7a686a4191726e863845ab71363b6a779d81f67d0904de11a702b5507c8d443bb0eb)
(pk 9 34 0x5b8aaddcc86b85b46f50b5831b76df1e6d9aa7006dddb2d638ab9ef3e26919f2b3116a0b9c058eda899b61f08b77ccddc6551cda57b7ba37a9d8e26cf57c48dd0c70b9d4ea113639cedad11bb9de3a2579a9d4b63bb3c886ada9a825a26d456df20c553b0e48b0d4438f0ee86db73173abc74e58e37a9d4227b20621564c11523bb8edc350ac3e446f50a9dacb45341aed16b1c4d9e390d43a63dad42a71bc7ef2b3e3bb8cb45bbe61771b462a7db1bd4226c7d91c8b4ec3cfbc1f52d89b1c7722dd71a68b504b454e3b15b7cc26d1686f8fbccc47e6fb3c044db520c1883e46a3deb403e925544a5c96b3228fed88e2dc2e947e2531b6b8edc35638221edbad563e14cd15c76ea16b37e08ab9e18ad113045c86ac74bb5a9d4237bc8fc7771acf968b77cca71770676955c6da9b6690618b6a9cda5aa16389ec83cedfbcdb0f91a89076d3b5eb4154c8eedd65dce7c3507c8a9c4ad66367b6986847791e333db51bd51088c5ce3bb8d2e7d638ded6a750acf9b56ef982aaa766d9a59f41a05)))))
(br 45
(pk 8 31 0xe35fbe91f98f56cc628b9cc774aa6f85dc3520c8141f1683167ae34547dacdfb782c7136780436fde0f81f6fb9de46f539069a45c80a262458f55ef3eaad6a1538de3f7959f1ddc67aee907e6188577e2d5398f7459be22a120dce26c7395a20e3dbbac586a3ded9545157b9cdf59f5b90640ada8da632a8ee6d3187be362c2707a0f954c3d1ef3095a5ddb1bdceaf44b1d43b239caa6fbcc88c4b44daa6b66a23573d341f417452e7f20c7ee36b544446f50a9c814ec18e16c9b56ebc8ecb4535b74c5507a28b069b6ca2456c7a63798ee2a5b442837da8a65d64d69c569b4a83d415bee844b5ce145be26c739db0bfb582b8c4d150aa13937cabd167845063cd5567cb45e48336a9ad918d455e3091d31d987)
(br 38
(pk 7 28 0xc23db3705d83451bd4e3f7383d4137d6fb6419ee3dbc88eebcfb582e820f9bfb60237abc8350c7cda8a6d47e3d93d59f578082e6f9060d28dea1537413b8dbb26f80906352a99bb0b8d4ed91ed82a15154202f6bcfa863e188d55e02419be55e8b3cb7c7130c2cf6e07dbee759f7920de69b4d18b64b44dab90f3ef07db76edb510c3df6fa63b)
(br 31
(pk 7 22 0x36fbf098a3f041f539179863347facac5ee731e2d315780ed0548ef84e31aa0b7c07f77d3107bf1c4d9e042738a2de62b59f53bca68de45c8a7ef177102a0c1a82bdb22d6a11363b4ce56881915ed4d3157809becf20c4d8ed36d46d354c4db976d4ea11363b4f6407c8318bcc8a6d44cf54444e7c6f508fd2e7f538a91dda6e33b)
(br 24
(pk 6 26 0x18d54311d15dba1548ee0fa96c5486a1777939f7198eefa15448b58dea74d36a368759e631bc1f16a083d53ed86bba33e9967d063b)
(br 17
(pk 8 25 0xaaddc225798dea76b5f8f3631dd7e026b2bda117d5798b3c3bc2e37a9d67c884475c85dc2fe78c66222761e4e895b576ee8ab16ccfb1eabc041eb1c4ce669843e1bbb604bcf83e5ab06a1152e3b71da685df9c6e985473131ec583e032e862c3e43f9ae71363edec9140ce1fa476631698863ce2acf667d5e02da9ce1118b67cc575106dbf31386c71d984882e3fd39b235db3e80abdcea8b33ea15a241cf307dce3d88e3b59f56d4b6e31a2c8968b7534776d410bb9b515b7c2ae115b64dab75b74c83)
(pk 9 29 0x67df6b8cdb247b311162d1f1dc9b6562edcdf2aedb33e0f8b58e267203a45e6311f6bcdcfba0ee2cc76caa2d639e6e4221f0ce72af7443a1f41c56c72d14d36a11f36f9e799f13ef26b68d48307efb9db36a0223a241f4d27a108a9efcf03d4a9171b54230a8d63a5c076f85b5146f509066f9688ed9e6d5ae086d87de6446f53906e32d136a9a3ba886d3296e61ca3f51d1768a21adda56159979b16622b59fbbb60226c7544e599f50abf6441220f86ba60886315f78882ed637a9de663b6551689b1cf3721ced874c61f03e2ee08ee8d479fef1cee5142759f18b8de76c72be37a84b44df3bdb56b8220e6276045fbe6d477ddd9ebdc271527a3dabc470107d37bd439e0881fc2a70d5d28ac7ee3b71dd44830c226a2f0dc13dbed31db67ee89b1ce431e7667c055fb207caa1ae9f7ad)))))))))))))))))))))))))))))))))))
(br 157
(pk 0 0 0x0)
(br 186
(br 156
(br 143
(br 160
(pk 7 19 0x1ff4d80caa3328ebcd23216c685758ea4b1c0efb52f05f8ebaef07b3a5aa5ff9ff20afd3a9694b442d98dac299a9d982b8bca140900a20ced462d1497c9e9d2999ff5bc17b2e3a35330dd0716a6c0e35939a4b)
(pk 9 30 0x65318f6b367f974541e87dd79685481f1d342f3186ceb24034ed550c7b5047f6a6f86d35ef16f556b0bfd49ab194717d89d2ac4828bf7ad1c63ca99d0a19ff11647a342de86039be22c437510ff4ef4cc702e4d594ecaa65a12d4c7f6a2b1bef31149c67d6f55bb8a19ff148065a4795ef607a2a954533b88ec9387a862221adca96a4830d97b5a9aa4ee4d8eb5fed452019684157b9a8f3c7532f62f58959a65bcb50db198ea590907337113b2f9ecf6a485625372252e38a45ad63a46a66e2f3178cbd4436b925d1dcc7b7159ea5a4794abf4b38ac43a754d16be8aa23b750ad50b6220232af318ee2a2b7aac5c5ed47da6caa4de5195ec362f0751f8e69b299cae5f16afd3314ade4b26c478a5d4da3355de4788b751a25493a50d242073ff7a7c33f7c875ee035f9747d0e9df01ca9269afc3a5ab58d996f66b28f94637d2906e34bf06e48af7bc719c69bd9fb24d63724c68aefa49d518efcb4bf34a18c77d496d1a4f5d873efb773a40cc75f6432f61a3a628ca04f6b8e418ab4dbb80d34875dcc7920131a6ab6536ee435be6cbdfa93))
(br 101
(pk 8 33 0x3542f41ceee6c11736a6778d86f81bdf58ae39acecd6be387bd993ca6ff47f8274dc75715dc4fa0f8c98fac7eaf390de517bc714a66479a5360fabdfa3f150e84f2968df4da8e022f3385bb22257031fb1d12ad84eaf07d9477153c7a0cea288bf34f632fd45c374601c41cd5740ebbc453312d1a14d57d655eb88ec962f5a9038a318988bc767a69d6cd2228b40fc8c8ced3af26fdc9b530ca8ca85ee4d3fd15cfc2f13258fc5515421b7baeaa93551d425ef59028abdc5a5f1ab47f1ee255657e854ae8ee860fc4d7562eed9e8a93f5c8bbe7ccb461df59eea68b8a95f34be2d033cb7b083fd199b35e9fb5)
(br 94
(pk 9 25 0x1cac45618cfd7a56c9b4c271f638bf461fb91cf9cae97b16b5bcc04d2c77ea18be2d49f73dcce5298be3221812e8182dca2f0dd79e6d38a320217ef6b7c90a4f6a11b324fc920346aff5886fa2d0e8e3a6f7c72f64490de9faba3f788bb95c87f1725ef96290e9af62b652e8063a224c1d9ced8fd8e5d711ceb111c9ec51d945647589748f3d6af42b8bad1f20e594828b47324b78ec3a981a3b453f4667290b2e98a6834357bf216b2808640d8e47dc94d5feeb70cafa8e6c50a29250d5e0310cecc753d335927299c9e8edc8065da336cf623de69a29949877e4938e537e8fae4cac77e9f90cf75bbf48a63bf5275b90e4abd954619cd8e486ba395b912a6c8531bb951b5af45d2d5b7fa26e3fdd9fb5e1172b9f57162baff3dca82bcd72e984d465a158994aa345031b2fd1329a6dcfc345f94cc703d36b4d5da521b93875365d158a3debdfb5)
(pk 9 31 0x9b2ba49747d9331882a8cc74849bb12c4bce2c6bf1df08f796f386479d201421178ec1b90c52f6d68f9d2ef5f95877925594c6a5b01349fef20d81c2d7ca6ef651cb5ea4d94e3e18e3e2d7ab587c3b89c5ecac4c0c1385f95747faf62fa98c65a2bed50c2265bd8e9acbf1de280cba6b2f2496a84e29677e38ec3aa50a97b59a8c7bd82eef1d98cf6638b41aef65a064ca5193a8a9768c1e3648f4d8831689b661a3b0b7f4370ef1447a15a42868a52b3d075c323c76750ec03eca6c2723ea27ead6f6117b53d84166a38fb5a307b9f00d8e92bf0e9ed490843c628073d84c8e2958ccb3525de886d61347dacae536db1c0e7d1d4a9266a7ecd937954629fb5d30ba7d07b59363a26e471182c938a945e9081cb52f67721a5a5b89cfd20a4858c56638b5a61b9df2fbcf94d333280f24c6ae498fa6a21b97da8e7cfd3bae9213d8af460f394d3f))))
(br 160
(br 143
(pk 9 34 0x195be1d9e59cfb1da8e1bf9e511c5d3b8948d0325ee850a55f129df0dd3342950bb5d798b8b75fd914a0d0ecfb2ed7857d43fc04a25fa315e5f1793d0e9f968ba5d65667d7b11d0a0797abc371114f99d5331681a5f7b80bd5a45ee350f031745d671f7cabc9274f1f6999d4bbc414834566c590bfcd4c3f2c8d6927234757d8355a2e9ddee6703446ac9f64f693ccdff29b1a54c3bf59a655ed5b37c068b9968da65d9fe751519fc934c8aa765bc0731d9b5433f99fe752c8b5eef29b7e2aa4edeabf3ecb2ca3554c533ed240aad37c2f3f295c42fca65b7f31be8da301aea26de7ccdf2a2dfcc2f6f81802aff360abf157b9d5e5dfc70c792b2bd80c3f3b0dc9e27a4f2f5fbd4bea359bdc5a96074fb2ed8f95a622dc39a4f2490206cd0fd2c3b672669e2b6a83b7e535980f58f255eebdafcce0a6cc1d3e5648360c516aafcbfacef8478381b34bda99ad3c3395652d14c0c924f9b32a6e8cba494d9749f8e2cc693)
(br 101
(pk 9 27 0x22e2f06a341f151f91adf5eccebf5191b36f7148b47782c275ed8b17e399c52bf19f246bdf938ba960fcbcbb09c541f79518a5ee19927058b5364cbe1feb093f94d4befa4dbbc7df73bdbe670b797d192c7ea1efbac7fcfb7999c0e63bef9642f24e77feb1cba79e1c9abc5ec520d5f96f2f736ab1787d879928cb4af6735eee63f9867dc7d9309a66b2dd8fa04f350bf59bf8efd2fa8c5b033168d0d35dd17338bbfd55b3d5e92dee5ef2aa2ac833a9768baf6ca69f1e3b99cdf0589b871504c0c6fbecd4f1eb792c7e2ee3954195d5797dac4d6788b2235a4e93edc9d742701aef89bdc522a2d4d97cfad7ed477c3b16ced463d8b870ea6937fa9a9377e632de3b1501be87bbe97a943300f1f7f5ef365d3383e5bc775e2ed1a9a74a664f55652ac81f174bc98fa5d07c4f880617d7b88662a5d07d344e8c9b3480d5ee234cd2c898a83ebe17b3701d7eec395f34fbe75339be37f4cbe129351f78762fd51f52c3be037d17eb53)
(br 106
(pk 3 4 0x2ac72cc3e3b65)
(br 185
(pk 7 26 0xf2ed525b838b2ab01fe5ed4eff9ae9077d3ef1c24eed59c594b0c8dc8d3f7a8fa4c2981bd426e8d63974371d098743e07ff7c6fd187df2bf6aa8c962a26522fdaa0677d5eef2c8fcd22a7da665563eb0a6fb1f1e7e44c7e7d338c86ea36b1497f280ddf47d77fc83e02ca590b02652aa96defdf05975c9cce371dd9803476aff3033196f6551bd416f70caa83e591f89a3f362d)
(pk 9 27 0x28c3b63d587d32557b651073b26921697d2ef931fd4b12de5e8f84ecc3e89f9d61077db147ddeb34d2f62f3b5f2c4fb1731edc319d9d2108ac5f1a2d3dcbd9d9bb12bcbf4efbbc9ea66748b4ce1b8bd1f29b580d6479aca5857996547d7af3eef148098e54df3398e16f27d1d134909b05fe9dfc731a8d5e290512214bf7d8c937ec70cd4651bdad7be83adf1f4df793b2ea983ffbc5d9bf9517376038e63cd98fc9c528dc22330a8bc9ed7a1e178afa3bf66cb785b2ecc777eccf2522e937eb28a90628af60176af6a17b778e65f3e749df6217c3c5277c3792058a5531324e16dc9daa635faf86fa6d7ca62955afdf178ad8ea3bcfb16fa32aed1f98f2fa597b8a4beb329a585993ac5aaa07725213be749e9149ff2c99c5a4b2e937d4fbe4db303c3a2f529251a0ca76ab240b46a66b229175df528744a3f4c6a52f0a5179df128f6bbb30cc77ebc6516333455a3f30339a3229259f5ea7df0eacc0f7271b89a8bbf4075d96464ff808bd662d579f7c3a07eb47cfc1f)))))
(br 176
(br 100
(pk 9 25 0x2df1cf27914e6ff457ca1eca78e496b6d01b769a21ae893b6b8cd41fac406854dbed7e639159263b0994c6453e2f507c75570b7295bda2aaea6d19b4e4e9b1790d371d7e592f89c7c552eac4360da9bd45dad8fc2736134de384cfaca9b2d08c928f68bc555fc7c1055bb1d1f70dd28516d93a8fc095a26debda6d2542d6c747d645331cf77a469da9441cba49c9a29c66d3322c7d5ebf09ac84e6a1ee4914884d0c769373ab6f79b47bdb7eb593d1f84e032ea8d35ad90d9e8bd1f1d8aa65571d84e0f969c9c9b72755132eb28bbb41fe29a137153013ad983f14ecc3357974c7324dd1af4654d9051486d464c67aeed6130337d543f02b72b3f42663a3ebd8a1b91c267b175bb6b03efb15c880626c7a313c0f2e8105b465e63975467d3f31c5a2f01369f93d2953547661363974068ff271b3357b4cd8b468a4b22f7a9a4655e2205e3ba87dbf930f)
(br 90
(pk 8 24 0x15de4aa9b7d808bde7ccbad8eb5e07e50081a49ed54c2721e653d87c6526e3c9c0f94e3e1147d0f295ad7adacb3226c0ab6fd1f94ccb260d8367eae65ba9be7ebcde7d8b1937cea8782e998bd5ee2a192798180f13e38448a536d63f12190f1314b8d88f24d5427c9c7fd1e59155bb17df98e3f169d9e5c45ad979bdd5e9a964270595caa0309d1c67179be06bcfafc869bca323b4f0666d9b3ea34c7f362c04cb4f6b197b50185a2737cad8086665572600d3c3e1353a3)
(pk 9 27 0x11c014d9957eea418f5a4dc9c7fcacc72d87b8a4bdaab62f3daa985d63bda83e2dda2f156ce3e2aa50d2f94a299a51969aef32fe937ed4ba5f02ad9318ead937f9acc73df2735c90c7da063e083fd6d4342b5d1cfb2aaa4934532fb509f2756d2a947c8e3ecbc26f6a2a1b97d3596d6528c9fae193d66a64d21e35bec37024c8fa9a2b52296f5202c737c26a6ffcddbbcf671e4e2fbfbd167ed4f73ec54a19966cf6b4b663bfc52671f7e55b277a5a51bbfeb86751784f6d1ef83ee2e7c5e752d49167ed44dcf6a1b8a1677b8ed6271f5bb271d9942f3fcb4db7b59b6a426ea3b56ca7461522d179c6cd3533d2b38aa82bf3bd2f50cfa530479b799ed49ef30307ccf668aaf55d1cfbf7d0d295c5ed5b7662a97bed55c27b2ca97521f5b0a953261df01bd7eaddde2a4eb1f053fd2e9cfb16f70156d1f5f9064cea2f4d190dc93f44d3a9327a4265a0ea64df2732d18bc27932d32c6ca9093938685ac7434ea7632c526f906548bc376613ff554f6446587a4982e3bda97c64a632f2975368cfadb70efb9f8f9c4ecfcca13c5dcb14bd594a908bd665ac6fccb5509c98663e3b59)))
(br 182
(br 194
(pk 4 9 0x32f9c92fa286e9b07cba75)
(pk 9 27 0x2c4fa69886f2c70ddbb6b26cfc2aff31c86e4ed6af1108f963dc345f66ef00b2395c27b3117efb1dacfa838a5eaa5f35592cb31b2c43e2d0bdfbe52a85150d02b1b431fafcdb2f1dc4374dba8a0b94454ade03e1382caecb05c366fbf58fa77b3a407c3762395fb8575e6f936af92d8c7e3c02bbd6f1555c2b965a50cd5c9d0749da4f2cdd41e58ecb78fb3193c87d332eed49294fab7a2807d0cd92d11295c9ecc82a6af3279d45283f108ea61794c4767a7fb4c52cb0a7368d716d65b581a290bd74ae6f8aaa8a926c36e9007a7073887f36f501b622a6a20ccaecae4e7d0146895ac45eab31955ab6af4d29af8656398d5cbe0265cd9be65abca9c3b5f8f18f3707ca512a37680cb4031500ef6cb353a8a635a63c50307cea2a13a6974ae17b2f298f6646a6cfce90a96b58b3f30b6d6ab434510db1c8e2eacfd4f7460bc4a32032e85ea1f2c710eaa4e286b1ff7c0b52abcaa9cb08f34446d4311c64069aaf77b2fcc1fa6a87f7ce2045ef4cbfe6320318f16355e529372c5f3624b67e0216c5e636ea24cf360b2ba42b1da2ad1a8950bf455a7b4170d9a444ceead63a89d352d727b303d070c9e1b245237d4c9e07))
(br 155
(pk 8 21 0x249c5f424a9974bfe4cb647953d507cf8611554dec981fe4e2ed781f17665ed66c295fa26a65d6c83f56727494d89c0743d6e9e8f6267d21acc26e6ec110f80928b484ff978aa03adc6765ba07f88c9cfded72804a69b3e8fadde38539b01f02376e26f92dba0fa99378e10523ea8ef1302cf45553715d20e20a5bdde049c3748f6a53d500ae83f427b53fda1924b1c92472bf4e35e139d2ea3765311d8e7a4c7250dded5425d96f084e92ecd)
(br 135
(pk 6 21 0x3703b4dba9166b6437136d0807ccce36aeab8fc5d0d979aada5f15bc7f3b23e19f71dc54dc9c9b7496756519)
(br 194
(pk 7 35 0x135fa9ed31555bf7d9e8d29386d3419f7b555a7fc7ee336e1cea3f66f982cd50f8330331c065e176a6ce1f0d07954fe913540552c73ec9e8fd5c3ed96e24311c04d2754d5bdaa9bca6a94cfb2900c4e31d5c570ff2716f013c5b5bff59d761b09d34ef894fb1155b1daaba2780aa45bcea0201a9b1d2714cbc520cc4ed5bf26af19)
(br 165
(br 188
(pk 8 26 0x2b9c7c9939bbfd176fd1b3f62a93daf686e3afdb20f8a975aa1b1165d985162aa8c0aa45f8dacdd7720a2edb65ff8f02ef669e1caba6e7b94cba2efced06c8688286ff5be17f667eab9eea227ba9facb6e5b89c9b2de5d84f1715cea257ba8e6f955173cf4cdb3406a32efb51f0d5daaadacd7e13a68abe45365deded40fa6c2751976f3b57c3388e9a2366f2c59bb46894f4afd0c5756c552e86ceb66254d29)
(pk 9 23 0x5e0312946878d946aa7e8beccdb941ee8c93ab8dd8fd94ce2a92743c972c22eefe39b4434f6372aa6ff4109132dd7c83be7b01feadc3deaa8f88d5368bc0ebb12ae90f12ba4268b78e7e91710bf29e9007c7d52f6ae7ea1ee972716f59a69ad5548bd750ca6e5edf66af10f60dd5c5f94ed4e35160aeefe9a6c27148bcb5bf00c9b53156d553c9b7557e03f6a0517a67a5aa7704bd875a2d25b3d2954aa2c275374350716c57e94fd7483dfec84f6a2f5d1aa4a76a01a6dee23b2c4a5d1b8bef4531546e44cb32c6e6d5eaec3c57094272f653761dd75b49b9a34dad2b88e59ed4aacbd5a37fcd336e383746ca2f15d176728c6e33948cec9c67430b7fea2ea6e06a693d21ae98e672df69b61e45e8c52770bf1eed5b8ad41c863ef8b2caa671ec9e9b44dc3bae88b16c1f61ea18bef4ca4da3129748756485ed4522fd500e4f50f63911762ecf69a2ec0e65b5180c7a6b6223d38e1778e5bd6c26e65b51929d27ec3c1b5189cf7f6a299b17437019a5aa49cdbc49e2dec7433af27ef))
(pk 8 24 0xfa6d33294472f9c314250a1b36d3c70dfcdaa1f94c6f94d5b12bbe648bae9de238d853327dafdf11ef4c79a1eefcbf652f17a90bbc6e879108ee900ef6aca863fe522e8a40ffbf27b33e89b6ce53fe2ea6eac029974c29bef8f26c420df784a3f56fcc0326f2c02aa9a5356d7c3f11f68d34d9ef3d0364736c84adcdc3c3f0156ca67511edc5d9445563b8c5ce93895d66532926a6fda89e5ec378e5d07c67ca3f2fa3047a11747e10882bdaa85960dde3d9ed27a0e53e28789486d58d)))))))))
(br 106
(br 184
(pk 8 26 0x51e9b1c475881f7237ccb28fce4ef3974d1c5fbb462c770ee4ead8c88d98fe37c9be48f3a769afdd7b03e9e3163eee711562d9ba6b938bb8db8e273939bbe3b65fa8914e5699359dc9d5e51acc3e138be54e28669b37311968f59b6e9da478a3c733bdc553d2eae36bcbdce4fe9727edbe86759fa85789c5fc7f227acb93c7ed7b91cf928c8e1571f336e3af796652ba6bbc2f9c78fb5be7488b16f31491ebf793927859b4658ee2d362d7e3fb882fc9e6a28a1197014d651fb93c9)
(br 44
(pk 9 31 0x32c89f7059be3f9216faf7bb939a7e692a303d32152814a3c580718fe9be1043d7768d31edb1f81ca6b337d8b0c7b6c0e6f51eee69b932cee54cb224aaac642adf30e69b8ea416c9e1c7f1be8971a3403a6c58121fc661ea9c7e9759b6c0e49d4a8fe4830c75e23ac4e58b20d56bdb8b87650af9a7836c50581dee4f3ff931eab2cebcf5e4e7271530f8605194bb7ccb605d3b93e52b661f681c831dde7ca61be51e08ef97dcb31923cdf2a6df325ebccb37844ed07a220b2995e54c7812ab03a796686c58a7cac591e0b3f0df0581ca647b16af27f90fd82f3e83a843a3790c7fbbc96a546ae24c55edf4b8762dea7d1ee0e95e2fe6bcaa70acb9461e8cbcaae3cf1dc4faf27f16a78418b25ea855394ccb2f7e79799f8f77f27f270b5a61f38b93d99c42cf616f168b7fa8dfbf151881d4659f2723c45e69237c039883efe6583eda02f772751d941657d314d25acaf8b39ef1240397f4f2d56db369f99766ef0c68cb3c72c91ae4727fbfcd)
(pk 8 19 0x1609dfd62d6f737c3d680acb453fe11fd14e5c7e9507a65cd1155afcdf5ecda1f09ecc2dfa69aab4546ed6b37ecc8f4927a5f29c4bda052683ee453748e58f14c1e27b2ccb29128745a5709c967dbf08d40ae64a288140489c55c5fd6457015b303ab85b1107cb3e297a89fae44f3293c9c34f68ad38cbc79777b8995837227bf8c5decc8cdd6f5f9fdc9c46cceedbe31fa9718bba8c2940d2883d27b160daf868ecb6c6ee8e6d83d58b6702bc88b97894dfa6fc1)))
(br 98
(br 94
(br 218
(pk 7 24 0x3c7be88ef541f6cf574b8a426a4c57a03ddbaee69b9f6443f6fbc6a4c7bb36f447be9c34d9364ef39cdd6611e8c5af7db2b5590651bbc5ead92dad252e3f0d44716b16e8b39f5ea42e8b66242d1d10f66e71531d4282c88da472cefcff14cdfff)
(pk 9 29 0x635db640b1abbbffc8307a4b85b0ce532b34c2c31e705c655dcd334467a5b5097c0b25d4eac7494fc7ffe0f76c7f59c482b74b8b1cd2caeec3544906d38272538690f47d2b1ec5a87a850d6d44b6464fffedaf4414b27485931c49ca9b902abb8d41bd93f79ac1afa4be33b6490b3fd5e0220c99b01aa2059a24499c1633f93a40406c58d48905b169e6bab19e8c927f6a55b2b80abc68aac060b859b2fb58666df91a2a8aac064f78f3480b16af36f52411ab9c7ea665aee6207a3457605767caaf4915fc93f5a6d0a6dd5977a6b79eaab5e8e89774b1c7ee7c5589bab53358c4ac065d24952ac6a3ee536928c6b207b6467e70eedabc74b9f3ce98b0ebbf7165423da0e3163ad165dbbe28832e24c150a1aa3536538e3a1ee4e19d0ca6e0ba851a2d9720c1eb373f8e9028797654e5075989729ed9ec16cc9df42d390aca6623a638b4e56455cdb28ab12bfb93b2ace2483b926f9d5119c6ad32efdc82d320c6883d44a0e20a7d01599c8764dc32e282bd8a06f3144a18bc96a166e8a193adef3267d0f39518744bde59bbdc45af7493e9c8591))
(br 84
(br 137
(pk 5 16 0xf33ca9eda6d12e1d0d33b16bf4bbbc3f73cbea49b4e7939b55cab38c687c395dcd)
(br 143
(pk 8 22 0x17a1c10141d0f56c18c172153ff92aee5dad167fce7d8c31cb8df73e679a5e34827fa318d350f434b78bd0aa3cdcf3b312883e66f86f1c8d339c9f90743d7aab1d1fd46fa2faaa53603a4af504e7da6bd9f5567fcba5ea4cdda15266e4be05b5bc3725ed20b28b0e462b7f7bd44d837e7d0da3472fe43c9403e641c71f9e76603d61cf9ac89b8239bf6b2f768af8e39ab5ec061d43422c77d20ae887c5463f08bb353)
(br 176
(pk 5 14 0xda3deff0d31af78a0eda03dd2def8e3c052f6df6e8885565a9)
(pk 9 28 0x63c123d67a252bbbd1a79d99d68b5c4a808bdb22efdc4365c5a1f38b923668c74b98f0d6318dc8ee2ecbdfcc734e1b460ac359ea6888b7a945db97d28cc78685793af67e319e524fa0320953fa8d1aab598ff8a8482ab1fa5d670d38ee8460e590bbc408c35d17f41c5bdc80f18c12ba1a8c86cb8051fffe74a9854fa5d2bb93a4a342b8e31af615a3868bc7d3f8bc1fe2714358eab41ce9112cbff5f8fafe3992a6393ff78fa2d393a4ff3705b05243fa35c9d462d6ea0f83395d8fcfabdbbb6f8a3630a72e3f41c06592eddea37baada67f59c344718dc80f6ecadee8b54df58a3417fe3f17aba494c2f0f809fc0385bc862916a420145e7fc0720a23d311acaeb780e7fcde1b2707e08fc5356d82b1c5b67e4577bdd783129a6665570157adef335b2a8ecf83e73e3f2ecbdb33f9afd5d2193a9a8d96ac535d10453012fc950aad6f69b1d9b8a47ea301cff345d8bd224c4315382b32f7939078a8c831fade6de38fea349412d39f2a147ac62c6ef5f982c109b056f53dd02d8d8829fc7e64e0273e7fc0717b745abd0eef3e15531797d9e99c1f0d80f057b6f8df18dd23163af47f072f62a74a8cdf4987ed))))
(br 102
(pk 7 29 0x17a0d83c775edff87747ad3393a78908d9f9f40407cb423240ef3a4ed9b7742dca41379427713e1e2dfa636c77520765d66431f9c796f1bd5e43f93b690683fff8f3bdcacefc43078b55ecf41f2782fe377693b43de99c46aaee9711dc9dff808fca60dd1bc78e31b1d177ce72bd89a360207c10f67753b5351)
(br 44
(br 80
(pk 7 26 0x53154d80cd206936e76d34ae3457b02f871dcc4f3519c7e3d5ecb2ffc3fb59edca3534c46d82d8dfff44777bda2c1eb4ccdc63b88bdfd660729bff519c9c78ee744d6e262a6e27f7ab6593db270c58e41473eba36c539b5edfc7effcbdafc7b36a8d3ea9bbbcc9dcb4c41463e8807b3379de0395201e84b4590d0a533eb6c1cef4b9120eef5eb93a48fe378fd7a59727636d748073fc5)
(pk 9 31 0x8a1cf99beded151069bbbdd26d952071120d2240d155447e02e7daab6a5c66231c1c6edc8ddc29ba2f20a395913c744fffc2df8ebd393a5c79de169551911b5af6c548f6dd31e2a4dd7b1de0d71ea1374828c70701a448a3affcb2157285528e45536bf4169af66f164ee3bd6f07ae3149f4457b1654a82f77aa4a98e4a3075365d7283964ba92bd148e95d0aaf16b4d94625938f1bc883e7b25983433be28fd66823facc83140e7b8bc7e7f4cf681ec9bf1368e4fb641f688e92bd39ef1d2f71d1b716f666efa6d6320c31449364f22561e22ed937c57b1c9de52bfa9906ad10625b69b6b3a4a80703e7bf724b2a6cdb2a02d31fa8ca7b44d956d69afcbfbdbdd07ff1f57e8380ecdd2ef56b117270ea2b4c7eb20f0bf362a4f01639a54716b2ab6327fabce4c7bd854b21e8a6ffdb596ac74a0c2aab879374c32536d4139ef6af6569fb9c632238fc05ee0f4ff1bde6537450757906bd8f677cb13c7d7203b88dbda53b30b))
(pk 9 31 0x3a497086c7594965b4dfd1a74b93bd49b0d2cf2b1a4dc3d9113c9998f0d0b66edeabf41d4eb22223b52020294d1107d2e6f7f5bd9bb97764191a7ea359947c9fff1d20db2c314f395920dc4748794ce42c5ec6c770e907b40fa6b6bbb058f61d51f79a6bd8882c9e597760f4a73f0392e727f1a7b404fa591dd567231878fe724b5980f783726e43e1bac727ad88ee2da393ba42bd3e98c04832a06d36f32b9e6060b1c87c6df7cb518d6069b6505976f2574f1fd4c77bd825ca8dd3727b9385564598aa74282cbda99ca8c8801a6dfc7e22b351deda9776418e43be6e8ad162adbff8dddfd66a3391fade03ac0687ae26ce5aad6d11a22a47706950a2b85bbb55b524194c3a8b26e21e3f8d91efa880d06d3d0d60d25c4d7961107a0f2051a22b044ce1ed6cdcfa3f7aaf5ced49060f4bb0b6def8f603af608eb2c622821ddd)))))
(br 90
(br 226
(pk 9 24 0x67aaa6f8df2b2b7e3e09761ba1e4b85b5ba353856897713db7d12d36d7f0fe626fa355e037107c5b66538c5364f07c5a030e8636665e4e7f0da6ac64143c973d8aea24d8df4351924b408db1d10e0833e5df851824fb113f4dc9de3dc84f138c8a2cb49391c976078e38b95931c644aca0dc741f1565c635d8bb7224e63bfa79058e4b3fe590a42a19f613b64360f92c0f492ec4a0ef1031057c37e4e3d60815395ccf4e405b22d6580c271761fb3589ad20df4a8e9b46955a7661b27a0966047f9a937969737c7f287287c8791ec9dbee6582734c3edf16a49c9dc9e66d5e7e0193f2cc65c3a397d95aa15390642b35181d31519bea532eacfe15bc4717f1b997e50d0dea10de485986937e5bb8bbe225c70ca49f98e1b8928f49efe3eeccb3f355abc31e39fb2d2ee3b40b6e43e4957533cc1f65727790432b2a97d3653daf20f86de76629aca49c83771bf0b)
(br 218
(pk 9 26 0x8acb298b4b3698a4a7b52445d3a33e9c4fc557f38d66a33f8b40512f9bac8d68fc527d38b4c0e2d393ac83ee89ed0d2f4d79b8b524e4727ea135b93a9df40decc57e4ef3490b13516dfc599ce6e86a997ab2508e546fa3ef99e724b205f2701d663f3d8a6dbc58cdf1679665bf9cb9382d6fa2d18f7cb169fd828c4165686964633eaf4e4f9b88e18f99ec7aaf8a4b2bf3e8fce4ee546853f9c5b629be2d2264bb51d1dccb14ca7888a5c2d997f7d82a8471c551d9b98cce7f7be98a7ea29cd4e333047d30b675a63d66d7d1fd3c0ea30eaf4977a92f7a7b0f5cb4d4f6e4e7116c3772135da16f58deb50ae2cb38f1bc7750969521518745686e5a86847711d6bf9c8b50a1c9de5c3a57044166e01e5b93cd566ab5243a43f69e45b5ef822d3c2c20cd50b9b8ff8bb4a5bc2b427bced8348305aac1e80d5bc3a4d4a287816531b36c09146ad42816da3fe3511fbee4e34edcdc0faccf601dfc0fe983adb04e9f73375936cee34c27144b2ca65c90e9c9e1f515e85b3a4ff147aa094c02a1f5144af47786904f37ad317904dae92d3ddb4cb999c988a2590e9661628db46ecb412ff12bd9)
(br 210
(pk 8 24 0x4691c5f1452f7128aa97530aaa6faa719ce3168c92c771594341be9b73961ec6faa86c0283e1393cb24ce1efe24bfb1c4b64f0d2c4e7938bf142f18aac539b38c52b8aecbca2d21e274368c01a8d54a3e4e2d2b8ffe66fbcfb2c1f09ecc747bbc78aa0d4d49a933e2a7cf9178a141bbd55e574b9cd5b8e316557bccae924b1c8344a4d948b4fe7dcb0362a65e84cb32d5ce4f245a457f07c274d422d3d0d5f0a2451fd8f961b0c54cf60ba1ae23ae32f7393dc42d9c7c5af22d6daaf560a86865e5b15521a02997333778520d429a84e8601b2d1819a6a8abd9b0185b2184e86b89dc25cc5e54de7ce40403941f01f2883c2750a8cac092b3c94428e538f01d9b8a91ed0a799a90602e75086e3a256551d09c9e01d1a2926e36cf044f2942a8dc757e377c9d0d0b)
(pk 8 29 0xca2d01da64f1ffc786d8ecdc1a51ed4eb32ed2e3f395184f72a341368e58faca57f25c594fb12c6cc4f04fb55c327db243f3faab18e52e2ab7652c28bddd8a4945278b4ee4d51594f723bd47b42834ac71fa5d66a73958a8daf2c279c8fd2eb2daab2b9421bc16583ea620b6a8ec4431fa8d6672a607ca531e4f1878a16a4ccc830aab0a434a0bdfc6f885aca6b46f1edade63f2b8a41a55f9f4a545494b967c9ce42d0d0b3ea23af50ab117c74e594cc6e4533f14c2d14c752acdc5d11fe0b376d05d463a0b12f16ed3eba24f01b2c289bcfe5336d18f601e28760902b1e8fd665da1edf537))))
(br 198
(pk 0 0 0x0)
(br 66
(pk 9 26 0x1fc7117a2a6affbe1e588dfe27e16c36c92f826d2378aec38c16b3e8fe4a9882b351b939599bb2acf877ed6ec52a362d0a533fadfc49ea7630e2563f599ad36a7a69be8ab791c38f10526a4aae1fb4fac590ce3826ffa8999895b558ff37456ce587d1f9160f8f0b6d93d99b81bedb321e8d3e93cfc868a823da9f4ce24431907882dac9e2dda3f11ce2d36ca0ec593d61c861e3cc58cc78b706228a33dd36faac0e7b995a7c4f7d67f9c50c7e7be2cdefa0f902dd391c51acdd162c7e838829c7e6e1facc0e5a31fff8e3508df05be1fd58db047e87c914c886fef9a8cb2d7a927c7a1e0f62d2182d145e5341221ee4be1bbc177fe6341cfff12d28fdb4e3c745297d5616c7ad16b1c07278743765a34150ffcdee5332c741dab72707e3453bf393adec77207793be9c9f88be727975f8743765b5c3412cff64a69b4344daaf9b9385b5586deabf7bd38e474a7a9c721dcb13cb4f5c716f16c1d7d31d4c7de23a43b0d14d331699d56f5038535da4a1556955c5965f4302d63194f7aa1a6ef5bf996939ad2b8bc4759f65588c47f92c72d285e931a64e7fdea7ae6e7d72714b0d1d1bd4ee244927f0e94de3d6252b8c559)
(pk 7 17 0xfe73ed9449f58e3f8fe5312a6e38170d65ac58f0a968537f1d07628e7f286ece90ef2765b89fa9c10dd2a64694ca574cd2583e46f99ad376c7631f8fe3a31f11dc16e431298aa0ee59eb595c9d7a2d58852d8b91dc160ec5076246f53b891)))))))))
(br 114
(br 178
(br 110
(br 76
(br 133
(pk 8 33 0x4789405c45a2346b5edecac246e388f63ade4dffc47df8fa44071bb6314d62868a0dd2f250d18e431298d0d7e99d82e10588ed62d155892e86faed1b7bd76f78632fdc8b446fa9aa4a1a8a02e19b525863e94d952ee22d3be2f2ba4bbc868ada96493cd8b5abe6a76af862b4be13b09f45ebf2c5252c4433096c25c14d2067cd3153cd6b13e9a4bc303d47457d962e47a514d6e47446d7db9aada860a5c9ec97853fc76a2a98c890a9ebd8643b3555a57b90cc3e9ef9c9c7a29f62be51a7fa98555e1a5c5e1a354c7b42b2c87ea2bfd472a68b349a3d2a78e12e6a4af646fe6598e54ff09c332bc8d56b870b59ce535c42f3f88d4c041985e65350d11b1d14c77f65be8645597b453013fd35b5155e8cc26d619f45496af3f)
(br 109
(pk 9 29 0x52332768660ed788c1d9b0dd146d31b888c9e65f6039b7d44f618be297ae58ff1a3befa0fbcb4f6d2164a5b3d0118d36128753f0936726192cf59c7e658064a8e4c39c94524b5265361b88dead52209a180edbd56b2d6e7fbd44591e1ba29867d6a89496aeca1ec63b9866f26b613fb1a1422d9c0cf933f476b8ff48fb0a7694a64727bcb1fc4e7f88c166b133fdc4b272ae3fc53688c74459b1ec861b82ee4646098e971cc6b582997110e8befb02f8e19bf92f9472372bd04375704fb47e3edb4ff27e618c65fc861ba28663f1f65c63826d57196d2498649ec2734ba0becf313cb18c2c9246190cf762b66c436d3e82de633c51fa34799911c1659b65ceedeacb4d9336a4ab9b78cff443196d1f8102de6da7d8fd96199fb2e935e7e9f44d1ae4075cc69df411349305da22431c48bfe3a98cb28f5e254aa44f13b0a5c67f7dadde79c69e65257cd9c49b8d5333804b1e35cc5323234b471af79a6cbefd33a8e4d8cc9639a6a04919e6d2537f2c45790b0bbdba3df4b88e6312827d68a5f349f48da3ed369da9a54709dac86ab93a3)
(br 103
(pk 9 33 0x1fcbe273beef613694e45f537e8c6ab5e603961a9cbbd4d40f3fcc30ea34fa4b178fd84e45a0395c5472fc9b6b6f34af6af826193474ef07894967a5c48a6425b11643799c93ca671137d2289c7e136d57b890c4a725a09ec52eae18f59c89a8e22fd298bd1abd9fd960d0b5371c9a32fd4aa515415470d87096c47111167fb88b5959c2b0ac454c53c700f12ee532b14c5bfa4d3e8bd0cff8371d0bc7729f78f33bb0c9804e65f0355e4d2b68e14c99ec53e310e28a6ef339f42d7da1a61b2cc8dbde5f4345a619f602193b8a77e2997d3d9631fe9de7b18c37c7c2ca496ce6a3b59166a56253639fc9059bf25894b7b6fbd5893c562d17a8e2fdcc9e7d8bcbe4c0d1f9a4c2a60bd4d9c5397798c3c72f547778fd945ab16391635fed78d579b489fac5e22d476557c90b)
(pk 8 27 0x7351996d16c531cfd5e25659166ac42d9720c28278b80d722643571199cbe1475755ada25f1955fd4da4b098e0b6dfd659c81ae2be6712f2af65503c6bcb324d735b97b1546198bc5a5f9cb69c68d0a0b132a834705110cc320d2c9ca688b30c9ee665cb32ebc86ae132338c22ff5966c9a45da1d5bb5bcc7eb116c9027788c4d25fc01829a728557a5cfe67137f8fd639aa4dc7323983ccb4b269fb88bd8d0348cd592b126d2563148d219126874474634af6432c99db4fa66c689359ab13f62b8c989bcb2fd78108cab48f4b99cf7cfb2688c334b8a4fec7136d9a4be47a43e300d784d052f7a01fd60c0324a56319cbdfe85935fe2b53))))
(br 104
(br 91
(pk 8 27 0x35ce88f52e569f55e47b3a031a6692feae20740c1ed6fe3fb9b293ada2736a49685b04974ea480c6b5ff2c82d78e4eb6b5bcb0c4d674062d1b92e4601812f4a69d6a88b2dc52158b1d25aeae20a98afb4fc0315a97658d2270ad4f0dc035715f2915179a36cad23056ee8a6fe7d4b9346e4f6d630be5889f5c56abc7d234845609f694a026b04b893f6880302cb4b94a9a8a5765159fc5ad66bda4d6fb9806574288e08a69d2b8e89a0613b5e3823db16b3d187d534d60a7fb5afc25dc6a7ae1d36de9de9ab871d2ffc53bfd4cbadc48ad60d30e74694d31a0be970e61a5c93b55adea6d8340c3063aa6d656492091db9b4468ae649c713fdc2b01874e6f763a08db47ae1d954765bdcd27363cd45dbe79492d3698154c0e1)
(pk 8 25 0xccc5f957cea086b6768c1ff3b17615f88b35a822661a8c6b78cf33534cd0068edc5f45d3bb60cd6e06b52a3a42af349be7f93d47b4594f2033ec5bdc4d36a682d6a8cc282a3139a56058ac9b252e233173a9b6516a8cff1ba2f2eef6d6b133fd8b04d4db6f54645dbeb77189f9e9460f7b808d29ad6f73fc070963b6794d529e4b49b838e796d81a2a4ff65450ea0a8c0f5ec55a571733b99345613b1d4627ce9072d955c35b7dc65f9af7795babd7b0103))
(br 84
(br 109
(br 91
(pk 8 22 0x5a8d79ede62c06bcc8bcb349ccc36a4694f19c8fd5279fa847a9be962869a43a731f53d6f65186f3f7274e45a33e5f936d5c7f169e60d08b9777874965319ef47e2ffab082783b4417f850ffb6eecfa3f51a9daa7ab1f0b69472ecb3658bc8d5da47af34d4a6c77f30c69863f9222e529fe47ae89f4e4fa4ce069eb472f1fee7d29e31bdd24ceef3e94ff3c19ae08ad194458fbf492d045b8320ac39b58351d3777c9b28d2ea62b47ebd39614350562231d22fb639f306e5ee2b53647a823355)
(pk 9 28 0x3bb553c9b6aaa65bfe807477d2337967a868981e82da3b8a213b490729fe6f97cf3517b8cefd2fc9155cc13a8bd49255cfd6d824c330615a06c7259868d6d65996d414ae7fa488b1dde5476537def3502c0b0add6c2533e97e48da437588986dd059f425a7925bc77e5cc1fe97c04b99c8fda433f92f8fce67405ed1166729a34e47e7d4b0b60a8c7db081e939629b2cce33026d3b4a613927faba785f1a54d9e6c2ae58343f9fad324923fe391613c12b10cc3a441d498b9ac4f549b7362bb915c074608b4f793fd8b37db43b3526c22e8cdf45db70492d6ce279547f068d325967f9b60632dcd9be3ad7a4afaa36ea899f6c751e50372de3f671f63a50d3063727243064dd34dcc35b9b76f0fd269c2c7684e4e0cb0e7fadc1b916a79731c378201d18fddb26aaaf79b63f3))
(br 103
(pk 9 26 0x2f406e7ac5a3baf69237ec4c6c193aa6288336714d340f5ecc692cb96a3bdc2c5add67bb90fd4d1e904db34993a92731dc53b1131ad9a61ed8ce921347be6132491eb6cb16b0321a2e2607b5a631bee626a3d535f2c4a61f5fd2fb5369c269a16368e93499f426f329c124f78fc5a485de2db89e6166197ae54e1fe5379b59339039de73626d19dddb6d343351cbe73588887499b4a72e61b18dc929d4132cc33a09c9b5a3e8fc96577103c7d9d5351ceec2c26e639afa787e2982e4b0bdd2e727764c5349b61c8d5ea1a26198bef60dd1e0defcb211619bd92934faef97bcb04c6ea737ca7b4b101e0bef2c49b6ad66b249379b696f1d00e0e39b633a4a8e4f67a9d15de6690bc1994c70ba0a02405f9866d64f37dbc351d9e87504e52ecb2b9cdb655079a94ebfc260b2d36d7b4d03fd)
(pk 8 25 0x9ada1b70b893caf3a42d38aee4857d322b969cdee6d5536a7648c6556191aa337dde3913a153527cc37d5dfe22f358e62c9e6433cec911adde6737bbf93b7a926724bf8fce4579a3feb1a7f43ea4b58fcfeaa19f27788de1ed53a791a2766ac27f9b8b06646195f39bcdeea62aa68586422dff386619f6435bb1cfecb484ff29b053382c465977c13d66c3fc5a9e5333931b6bf264351d84e61997c7fcd1372e644349b090d546b556ab1d9e9be8ba684e5f19b11569cf72c92d0427484c33e88cffa9d35ad62d54eb90cf3653024be9afe4d936a67faf628b3d024be1384e6adc45d18539b079b66dfba8d7b116a88ee04b597c0f4dfd03)))
(br 60
(br 82
(pk 8 19 0x222f86eab446ddcc7a75f8989f461160f6d8251562e3a7048b66dc71fd3d5894645b6b45867a216ba433ed14c6f9527809b523c2d89f63460bd71fd0c2bed9c7e6283751b6a422a4f514daac4db8e4fbd7aa64788c2da6a8dd127a868070537cc2168ab1119d14646c294dac0bed05f789af47e972de86f9876ae249d6777e69b01e06154eafaad38ed8a646fe63af611c8498c7263713b250d219f62a22c77111e125cfc63d7a74334d1937c04a78e9db58d18e914218ca3d15aa8bef0994f1c6dc73bcc816dbe4ef6d1188f78c121bfdebdb7be37012414230d2de17008b40b43769fc1b931fbfe012e30df55d21fac8f38f4718fdedaa39ff33a2964e92a01b1c4fcbbd1c1)
(br 68
(pk 2 2 0x1849edb)
(br 109
(pk 7 26 0x31625b505353b66df76a70e8097c17116345be9068dbb771a2d043a348bbb2ee5f1870bfde8552fad72d88b1a2df4877bb6f9901bc81a79a8d9cdbee7e83c694f0f66fa7546cbb88a08cd5100cdbe5fdb7d279e58df4f0cc85a957a9c748e8ce0f20813e9c18be820d2be99f32c8bfd4d57b5dc6db52b13219fa40f279bc301aa29ad1c09)
(pk 9 36 0x1141619119dfe6a73e81947aee1181ea321aad4d9d3cd9f11ee500667dda930c1d77bdc3ff2be519694606ab9e609de7d26ccefe618954ef70b6554a5a084e83faca6f0c498a6f0c4b6c7538ced22ff9996d623f4b8be4c67f71bea643116d483267f325b694d958e33b7860f1a42c27f25384cdf58f96d21bd504169b03c47473cc0613ab9e4065a2fb88b44622d960784ecb4636f6fbd486e2a32988c0f09cc39de330632199d1875dd3d5e4e819b7ccfc78b0a7e40d6530dee5f51c0f152f52bbbdf490da94d9bc307b537bb1c332e437a95cef198a906607b7c4c0d8bffc6d1a3cd441329a0658b026688c07c7470126189a0833e437ba8e1988b62d359c67024be4f5467e812bd6a75cb2a73f61a3f58b6fcb7fe6d49e043f7cd4e9ae0c5a7ec162d94fdaee7ed19fa9e2794d5d47086a761497ab5db4da52051872d2a344ebb814edec0640b7ca57ba8e1d36a060b62c033613b29fa7869a868ce851fea9cfa6182eb1338740d95b50427db00d46535784e9d570c8257bb7))))
(br 98
(pk 0 0 0x0)
(br 56
(pk 8 36 0x562e657e1d41428982c8b9cb6a4afc1626630ea081a2a419f577022366a0681e696b5fa09e66931e3c5d249a9198f3b965a8ad05d791730e1383397ee5bd1c9a82a675321b6a1a6196b6ee1cd207a8e6de6309cfeeff30db17492bb8703daa67f32645e0eee0a9951d3aaee02e1c460bc235e5e514c65e7e463c5c8babdeecace30e1d51ebdf064eefcafd8b65b02a9b877b84eef79a1a26ca0b51c0f1695c553c3380898181a570588d947d9d0cb2d9461caf4682a39ecbe45dcc13a27119b4acd4d75749137d211032f84fdedd0d41791167327ea4c0b3408d028817dedcbe634d79e30cfe53a1302412a4f51d949ac1a1a1da32d47793578a58b46a1adbc3a973fb8aad157951d95ccc319cf6b0edb6d1)
(br 68
(pk 8 20 0x2789e6bf322c4fa3d181af700cd791e645bddff5122ce6260b13d4747133eaa13611194dac1a13d540652c11fd4751a9b8096446fa79019b8e27a8ef608e2c22c5fbb14c346bcaff5a60f2d3c2ee6d85dc05c34d5ee7457d181a7f91722c1d9d671362dfbcd4705b45bdf1ec10d89156255ef19f5407ce8cf836de691a2cb51a3c620c5d5e9d1ecc3386c720e7a34583b7209b7e6b74ee50169a534d7c8ab6ccb4665c59371c67a398ecaa315f300ebc6757ce8af9d4f31d1715f2b96d4732e74af33d1935969ef1e5787488cfe651f3d1f99682cf41a338d111ab4677d02df)
(br 196
(pk 8 28 0x60a554712f0a96151d111568db49b0faa3557b90c040de451be99c4581ec14a8af4dca34d99d3c022a49f38e909cf8a4a53facf91e03e0c68b1c8d7af4486ef3fe0b8754de754c328d3694a14ad31a33bfadc6de170ebbe7407c1eb2f6068aa2a9e6a5cf9b4ac0a8d237cdf5ae5b6551c46bdf05a16d7b6b3d014eb2eeda8dab3c5c97653dc7e9e8b858a3aa95c05e4cbca8b9330cdbd6e30fb6e34d)
(br 46
(pk 6 13 0x1e53aa30e81ed52c5b3a6d5a0b4e84ecaa36a932d9a5fe6057903d25b5aa58ba38537feee2053080c86d49cedea709cc77f877bb)
(pk 9 28 0x7980bf279e50a6ddfcb2bffbc67139b734136df7ed3cc1a33f0e7bb48323fe754fb6c5b2d1c23db7078fe11667db1351c47ad206a4951febca39370b52043fe8da32182e262b58e90b2ee971ec7ad1ff19ca6d7137bbca6d97bc9d368eded0cb6f7d19c2f8de6aeeaa14f6ea313745842d8d16a8f7b2eeaee9a8bff8675551cae34d1b1651d7947cf40f1e6abee3c30f62baadef096ca80d5f6e30e7983ccb65b19cd16cbbabbbbb006f32bafcfa9ba3a387b5bb48ad3232803a33f997bf794de6d9e84fc60f7de8aaf0ca98cc51b7dbba34165313612dcfe5305a4ed8ad157dc334d84fb4a3610255adde6fd68b20b9df634a7fa8e8ad60ffb79eddd86890d8e4517bd4e2b53c1993a8aa313656d6728dae1ec2e728b23b60369cfa36e8d1a7d30db782e97798ad0dc42da822ff82ea70f747afea71301fbc2b470af4753d1807c70ccab175ec57b1d7e1bb2bdde4aed623a4bd5c629c51bee634ce5a51f8ef9d1e9537bb8a8e393d9eb7e22fdde39c53c712a4f4ed1a2bf8fe5e8088e4f57ceb1d9547b433f994d8b01652fcc8cf2e92461467b6122d6118acadb7b19d46d6da4f2abc81aca4c8b9efb6d6ddca3fad11cd1d))))))))))
(br 102
(br 98
(br 156
(pk 8 29 0x5a3a4b5af0aab8559daa1ca0e7416795d09ee94d63975c56e73945e96a5d67508ee654d2ea8f6bc7b1d3a33c6791681ec232a301677a94d5ecf4fe5a93546655d69848b52a3ede5fe136f613b4bdd4a75e3d6e2118610877392d71639582e90c165f3f94d359e127f93c542d73eeed6e42752f1e5ea0ccb16a845e0b3b930572d39f70ed496a022b40f2eb1ca6af79f848ac9ecf4fe323b9e5fe9dbf269750ee717fe4e35d19639fe72aff7)
(br 101
(pk 7 22 0xbd7ff5cc9de3c216decf92a767a16ab8ff3fa0c1dca8d7c1ce97d9770eb91466d8e8433a5d4d3988b339526df7aa2054c9c875215395d8b33abbaf59e9aea105c3a83c1f763fc57a935cd11a4ff0cc7ecb2496930feffe76501)
(br 66
(pk 8 32 0x1dec73b9ee7ff9c262a7f35257bdee3db9c0d1911927d63a775cbae954d42108a39536991294a4252d14ff340339cff350e419ae4bcadbc24ed62dbb0e61bd50d08407508a5da8a5724bfc87cf0064cf286b1f8d15948bb45483f30a7aedbd14644a4b294860bb3cfc34a866b1de6c7a7f6de0bb8e5c249defc4599d5dcba1901f38471c8d9d3ce52d5b454831d38ca65288bdde65d20d9f4e3fe8c1aa57cc6741b58ca9b894963ed0a0329cd51a9cbf03993a742e16c45ce493bb5dd2b6f679e475a97228cf2fea732724b7b806832d)
(pk 8 34 0x3069aca43bcce351f69c783452b80de606cd10f8b52253ccce570101afcbe07e78878e6534582b49a983457fcf8bafe14d9dff0935cfc2a8353a5c2a0138fbf2d18ae20e9ca7b78832d10967cf47f718f37f6d7fe2d92418fd4e9700c834d5ebc94f6f1df25fe43b9cc89a4d267f67a7721d4e7997f706517cb6f16a8d5e2a5d4d21fbb142554c34988b4ba8cbe7f36fa711728b1699cac10692eec771346c858b3fd94692182e549b3a6de5a7f1074ec2d48af0661b9dc8495ff2e1d9ea8e9d39b16026738d27c792769250ea33c7ae8bb5dd5e2a21f288765833344fee5162b343b97ce4ac7419923bb3c5aa31365798652acf5eec5b770ccff399a20b2babce7cce5d65dfcfb9c2d9c9062bb7))))
(br 206
(br 165
(pk 8 22 0x2b91dfea6c733cbcfe7d84e28d4c0ca35d05eb996ea19e8cb45d8249dadea3dfcf80321fba993cbe0b1ff34825fca657514a8bd186703652dbf177cc0d87f2ca7fbd48669484745d33b9c162bcd3defd46d50b535a40f0af62d73cf991409354381e2bdb8bb960684e5f1df2d15c2f281be5b5c5af37a9517d4f68153b5945b3d2aa12d5239c56ca2d9c41cbc6652217c5df0c568f767657f9a4ca5a7475c87bd13d8ed516adc06848abc804664244e015d1376d7a7f8b50e2ee0c2d298890f7e1121c776b218e97d9e79d1c43958e7da4f5fb1c5a672ee5c9)
(pk 9 29 0xc9c75436d0bfe327a6bccc38247921da8d3ae398e44f716eb93ac715a698fee6b43b10270bceb25fd1ada3a2198636d88f7ae1ddd0a3c915974ff7f1ffdcc31edafc415da3d8ca6e567886161b8274954284bfed2752d35eef328574223a493bb3c3773b8b2c50e665a3a74d396438660b6c5aee8b8a74455d04096dfdc452c70e809d59ef3e5f0cd05ce2b1ddfe6bdf9b53a272fd1a827f0338f982751c968b97cfe0346a74ffe309eae139fe8252b5a35e73463abaed18fe6190dae0b7b92db4059e25b6ab8aeba3fe0a42e5bd41396d386a6758b3fd351590e3bbcdea2f952bc0d35fdcea32ea99b75d17128a5b6bf51aeb068269339d4c79d2862b5a14549a7729bd40acdc7298597ecb2d3fc2d030b515fca72771e94f5dd28bee923c9e92717f544b64edb8abf4858ee21d6dee8a842892717afd8ea750bd44a2a2b226d430d3b7887ae2f0ea34442c8a7b10e1471a59ef1542908f6c3938415d178292534d776776545365a6e412785ac769af15e6cfbd))
(br 218
(br 62
(pk 7 18 0x32dfe734d7c97e065a3fd9c970b2753de65315e69ae2d32dd4a8753fc7e9a9739b3e74565ff1a6a43c91c64196bcd5e92bd551d5243b956a5e57a0b7cf1a6a2b0ac7e839e9a647579e7071bfc45bd5fd6e3f616d38e42bd67c93ed463a5d)
(pk 9 31 0xea4bca51910572cee1688b0309c68906bcba532080fdc908e9efe630c75f36d54594d3521c5673e2eb28b50d36ebc841ddd4c83bd2c9044274d4a6a705d0d545866a6e16c061d3b8062174bb66db5c4d462d258ad4f6236f9d26e8a6d0393d2942d82ea14343a2bffc61d7dbc1cfbaafdb7a2ad28f5a1d6dba50b6b14103a4c8a9f3c28828c93f94d96f3e73349fe32af15754d4db2d08e79950602741bab9f36d0e2b70c6525d15d4874275c75b135e423bbcd4dc6a68cff01bc85b30ca6f5cf3f9b42897483d7018ac771d78c43c5c98ca4e09b474970a2db15adc777190d74b5bcf294c3a52a080f6f184e39b94a6619fd048b12db57e13a743bb8dfdee3af936c8451e782c277922c066b0b704b405b624cb1a76de22d043a15c876ba2e2533fc47a51465a7f87506bc7f0e911a2e94076d0b63f2aa1aa39cdb6511549a859673e908c8e31d4381310f442da8e90c2456146c47f3b92fb7828ba8434e3868b8756ecb1590e2c5d4a9ffc3fcf922eebd))
(br 230
(br 36
(pk 7 24 0x1e7f8c74eea3f999ce1b06f23cfcf765528c8926f09077f3412dfeb73c7357877f2ea51a98771770ef3430e9e4979424aecf54ef71682db79a9475527a69908bdc337fe329203577538a915ae30bb9af6e7f58af5741dc0a5b8b4fe829377d6a1c49eed09e7)
(br 38
(pk 8 28 0x323eede9216caef62155a9724cfa96d4e5ab9cd160bdcdb9ef1721d091dc338934ea33fa74ee26ca36f3bb744c06cf431cfba2e56cf42ae1bca96c21c18a313cf2d212c19520bc8c974ae898674b6f6a96adaaf23deaa75085b9a821b11690ee76a477424ad04c73b785cc367a350d50bd58eaf6d826782d57732574180a125a8ad738eeb745defae34a488bc78a97921b02b5213bbb1073a34abc568b6dc577326596a8c672a6ba18095dd5581484ea40f794953e504f177396e9a5509c83f775)
(pk 8 27 0x75327208e9e3720bebc26d2dd50855c6ea5db71350eee9e3f21dc0cc951cee276e9a4f1521772aeba9cfad032ea7778f60515a1d58888a9019c32edbe7882222affc2da8562478ad1b7ba48fcf249dc67e2c76deed4e561901fb8d2495f2ee500c65aeca114172b11a2cea177605042be6bea410e7bca9d7a55153ca2c976133c572ad3b5dc987c899fc3a822a492eb832ddeed73bb92872095ee949116d58a96cb56b8a920f1856a36e97cff718a9116765605085ffbdcb7439d4b41df69af09cea7f6bb3cbe3fbb501b16ab45a7d0dc270b6e6754779f1fc77edd9e954d306555d1fe4c5f41ca65a115c5b4e3afba0c75137997c2779f6a4569abdc535d0185dcce70c8716c5d09)))
(pk 9 29 0x72daf3159546796d3b8cfe534d0b472139b67417629a03b9dd4976bbcca63458fcfe2a5c675926bbeb4b4a16cc9db7ba521c0715488a9db29c41b9519fcc9d9e171d14928954564c3af1d08ea2ed39545672c30675d7e2d17eafa365750a9f328c26ea173cd8651ede799d4568bb902a77be70dd50de9416ba9da52b4e1dc43a6ae1845862b45f3ca108ed8db3fb522da358b8605d8651b6e9c721161d7710f9dd2a2ee304ea36a4e19c866c27f15c27419ccf3f729c515fe58a32daf0a3d29efceea28b2bd466dbfb6f1ff5dd28fd9e1c375a76128e852ca105aea32518b75c8332d385ad21462e1a33515b8632d8ba5193ff18efb402fb62eeded7545ba5145b8c2aeaa6054272bd88fcb4a05f2844aed77292537d69c373986eac2a747db8dd02d3f83c4bb9f63fa9be19c7bbb6edcf69370bb87ff1b86e2dbc2eda64ee9608478850d7a898ab1d6243bfbc9ee77655459e4516e88549870a9db0f6b50b5b71315796d842caf5290f6832a8ace88defbf8a6ddeaf728a2e433d68e9d2bd)))))
(br 174
(br 160
(pk 8 27 0x94eec4bfd6d99d953a60c969e4e9876a885ddadc2fad3647834a2fc28472bd54e1df8fb038fbbd106e9327d6e338f74474f76dd113fe7c321c2a6e0841884be42c1f3057cdac0bb8e09d2557767b1645ec1499047dcdb1c8f777d28b29b744214125abd7e223d8415ff23fff165ff8f6673bb0f461caaf3718ee7f97e869ad39045488e2f23c8674c8430e84892e704fc6bf60b0aca42e3bc95dd42bfa129ec7d93134a8cabcae3dfffae449d5e4bed69d4d73961c1c389497183d33b9cff8eedd5370b58ef29a7fdd759fe084f69b0af98991e1efff5385d3d2488d6e034d9b5cf)
(br 180
(pk 9 29 0xcae0dca87a52f212c97c458cef7fc7b2dddfff9df266b55e1ecc9ffc546bd41b8ef1b94207c721a5cc67fcc7d52ea2b9d3a5e8dce94d8b45e1390c472f9330628b6e80e0b23d159773ff94f733b41fe0c5e7fcb2b7428f68a7579a5c4231bbdc4868d1fbd48708643a6cba869cc995421425fa9aa6e63da459a867ef03356f4ef3d8ca178cc71e727c9062d65bd55e6d574e9c40c633f21d0a2495c2711abdeb094eb9c871fcd191ecc387b2513a2d11252ebf4f7c14ffd3a12a74cc2877ceb550d8bb413e3806c7232158c73fbcd31d0ae24dfcf31df8a139ab2c2606bd00d7a597fe7be5f60a132a6725e69967b09bc85afc90b558c2f854ebd51a32a4934bb2cfc64f2632d0a91894a48690d592169c16cb468bcaed56d31b2a589a160554739a866995d4270133a752e2d0b2abc977685ad69348c222c9fe6c28277bf69754dce1afd1affc446ee24f3fc5a23019fcb314da5e3de1)
(br 190
(pk 8 24 0x1086e47ed14416eb71745acf993bd58f04414da90cfd86b06048fb83ad21717fe410b7ba690d24463d89e4cd72e4850d010f1ed1eff41221bfc2e027a535905addd82e21c82ed3fc868a974913a11070660e2a4ac857dac7251ff9301c1750a6c13fd21a84174b884b3e60984dc2862d307257e86a6dcf83d0c7260ba0c241657577794378ff5dd94dd61c73f67c90b2724260fa2eedbdf2c3993a0acf952596324265a1b69df424210c70d2182e7dba5829f51ac74e9b7ff90acf9b509884447bfd04c2eff80e424aa7ff5817e22545cf)
(pk 9 29 0x5b9aa8d12a749e9d54ec7cf39c2c64da18295db4e223f929e6463f168fb03d65f35f933689c34fd0a868088e7fa247da78bc7dabc1e3a55c06c74e888b4ea288ce79852c3f42e9093d30e2a4b2eee09dc2621003e27f49b9c9643907081c111a2479dd12db38f6d2590e10ba203b271ff744eb1410993b1954262493ef611dc7b05a68829fc20a1caa213a82193420f443bf23c8a9679b189b03b6894fe25b58f7248a44924132cd4917e14d8a44a61da339efbc1b837632601a0a1836befbc98470597cc4db185a4b03861d939deda9af53fc46bf826d251afbdfc415d169e904fc03cb8f38416da9ac726c90b5b5fc7e7ecb934064c848c9d421bec374bb581f9808f6dff6a888944314fd1f7058e034513113a9050ee8af315bf504abdd8374b9d446d6268b6e42416da26f320dbb1ddda2b27a1e88fd7fe1a1e5d4ba9a9b2dd25fb97693afe43114b9fa063f9925cfc827b0c6d524e2f63b0507bd11ed364323d24527d9d4bf4b0ced5be10b83abec0240c270f4577acd2f888a9339c78b555220a7fd364c648f129de7b0985c0b4281ec15c45a23c2890b6085b0d90805ba8f7d14847e85a7e3))))
(br 94
(br 160
(br 230
(pk 9 25 0x1346ef7da91164314b5c7520dc68ba242acf0ad1bec07b26ed4c243ee79164250dee2ee0dbdf43a2ee0b8ba4cfe9ab5dff530744c4cfbcdb7829f346a9c4ce1ac94efaa30dc2292530b6267de6751a2c0a70f3ec47b126e4195276bda91162d52da6c867fb2975e3dee4f35dc3c1868b13e489a2467a78678313d13a960a3fe58aea30cc8351fcc9d33d8e5315b2ca90c5e7f70c6bb4e2ca793724cd868b0e8d313e465d196b8c3241a8ec5b8d12ea3554c8c05e251a92ba10675d717a2e7f5386634f94d9464f2d235744191d783a3a91f3f7605c53dbd091d39f041d1fca905af9e267d51a123ec22cabcf984e5ccf677b8a97cca52ee529f6a345d0911809273df9c699d6b8d15332a08d10ac8f5477d968665b8de5ceea0dc5f75926a92717bdd94532789b8615c12e9d7061164f7b85324688ce4ce3c4f2d1f50c22e09d55cc383ec48f7b796f0178d2d7065eb39090b506052fb73f12298dc8964f9e02eb52ec105367be93d1ecd6b9c432424b539f834116c0b81e8a8bc7504c9dfc7d5786e0b9839370b66741205c598e9721ac897532b0bacebd117449e8974a338e932124485de3dce2b4927abd74445a9267c57720c1eedf4e14e12f3d7fd)
(br 106
(pk 6 19 0xc765386b25f130a2d67cfa639875f889968dc607a47a4ddc6b1eec332474965979c0697cf5a154324f9)
(br 98
(pk 7 32 0x4336372dee2bd3d9062f4296a296b158ea12f52c8108db7dacaf5acf68d08a98ad0905f6f2192c2346085c30b664e0b707ae29be822fa7f7fc2cde9305f148ea35ea7b7444cb79c3518ad093fe16cfbd283b044db1cf6d6267d3be7fa1270d243deb8522d92c3d968fa5e64e2bcf020df442c7a4f73cb27f60d8b3ce134e6bd9f)
(pk 9 32 0x744c1d0ac9e6a9fd4d1e4eb3b58dae3d1d37e5bc1d5a511f0921842e73cef497d716943bb63a49ac8263a893e9136de7c66bb6f70cdb1e7b6d723d7b592d29f50934b169a906c1a244c45c67b08d4796f0857a5a51d05dd15371d24c442d9f5af67c47926e1d3ed7e16d68b4797cb4a15cd42b0973abbac92e3d9483b8b14f6c3da78b4a74b387b7ba27d13113d69b784cefbd4ae3a2304de35ace188d9d74829b5bf88c96b22b148b567dc692f3653ce36247fa75e9f4442df4a111ee8c3e88426d74925ba464b51ef3c4782b51afcaee757a3c0b9eb4227b5e93dc6bd8e9ff1628f1ece9cf13ce91ef063e8b6d72c69c67ba5ceb11eb583db02fb4906db0b6f373b6a4fb107482af57e70db458309e0babde4f5b4e74b5ca73ff9ed7b7f766de3a6cf9ad0a9d25a53396f386074462d7973a3db45fdaeb2719a2307621d73a9ca44791130b226576054d4d2b3ee31d679ecc185c468e8850930e0d574f389aca7567d8153520d120ccad4dccb8349bb8ce19f49e8db5957b7beb3ebdba2dbcb7993a2e46ba5129aa4ddc6171167c1))))
(br 90
(br 194
(pk 8 25 0xc19a706261d4f339cd170197c4619a8eaee14c9e1d6387a00b867b30e1d72c509459329b09fc510b53cac28c2428c10bf9428e394d6a0eb1c4c84c153b0df8d6519d16261ccb090cf9c3f18f831aec2daa36f4e6defa43b78f6345144c5eb6b0482bf469fc8f484c63b3526c512c67446f56f7d0951ce1b1a548470cf71217d3a920f44b2136f7d14c46fe09d897c37f319d2ed71458b751ff592cd78a148c64ef458933f3cc2ca145748a67525b582cda8a5748a34e60d21c231c103ac7e705a5d83452789af4ea28b5cb1893df8f)
(pk 8 33 0x6315b3c3a26d707a9b518b490b3d46925765bbed6a332d8fcce0b4b842a753450ac9849a73fb5a2a5f0627e4cf13484d12cf8e85a2981a7f33e9d420bc70cd5ea301e8ad67f905a8e19a2a5e4cda78f50f587dc4ea7e513c08d63a5124893ddceba95ef765e714aa379f8483af202a16b4d54ec1a29fd4619abc5136a063bb3ff99ceea4b24346533fd5e679453536a19918f3e1e93de426515f448e313ef4a209f90c9688fbb09b384f345959c628fb823f1fce848239e33d1bff6de5a986f49a8e9e7ce07aea1ed94a28499e5ee5dcadb5308982ee7f1ede57d4751a1312ff87778f5e777e43d8a28a9e02ca897bc1))
(br 70
(br 98
(pk 8 25 0x7a8ebbcbe8963919a57a436d6b9b44ff25e5945a3f05a5c5a9d24c9214fdd9d8e6dd1cdb12d8689e19379e9ef2e6b9f9270b28068d12339687a00dfd3ae23f14f0871d77987a93e5acf7c762cff0ea8c4664c630ed9afe60101d1a42f3ebd4b9a5dc01b27ef0db5a5f36b6d5377fd468d3bc5b05be94414530b8f6bd26869e6909a2c238919cb54309284c6d48fd8e2d51d381a3959c96790b42bdd9e94d140bf3e1a38e9d52dbeb465a944c1)
(pk 8 24 0x136ca262b00c1e8ad61d352c4c82c5aa730e19c84f78a89112cb7a5106779f01a2a8562bd26c5a35b79a30926ad73d8bea1db196123d9d58f040e88c16da848b6422999dcd054b68a26c74496aa73d697e2bf2db017b888667567dae26f51777390d8e6daea8cff0187447b4432cda29743311d180c86f29206bdc166d455197d3a7f80d8b2eafde7de6a66df500df25f55a632982f28919b442d4673819b6ba6db2717e6cdb3a975eece29c48055173ad49984f775a70eaa67fa129b799e7dcba034551bf8a6751d4b57a637abcdc5ae574d58e5d019fe230ea8cf7ca648496a67452245dce949bc10c9c937f32b80c98b4968a01e1229eb45729d184661caea29a299143363ac911bfa9cc3f7849f2fa445bcca27974a8cc9d3ad7018acff2eb9fbb))
(br 30
(pk 9 31 0x14c52d6923289258be8ef724e8a6399169d51a7b978c3bd430f9e18e4a8d56852a64c8870c61df689849179c7fe88c7190cd1875b4ea35a5efef573a359e30fb799e164924cd8dccf2495d38f609e7a9c337aba26b51adb449fcc6b5ef20c7e9743420968572ac514447b3ffbd24e94ba1a233eb3de61ec588a2fbcc9c11cdf4af33a4b549261c7b6f4108624c1f4a6de835dc84ad420b15cffa20c2c73c9f791397713f28b50ef48698361749fcb52134615987212ea4345b539622d6a4832d4ea108cb0295dc5dd4ef1e89cf083dac2a5b78f2c382ca6cf1ecff8210655ce16ce93fd5682deea5b60c61e2e67a2420caaad05bdd4b6c0aaee30f1773914d642056533bf62ca3f53ede70c865a55fa29d226c205c7b57c177ac803579cd4e6b5eacb2379f70e434b8fc31cb90d14ea4dd19fd4db57a5ea79b6279a5fe9b00ca936e6f2f71a4e6ae79e1c03b42375261d48c86e1cc77f62d15b708e7f336e8ec1a74bac21525fddb4a69e27e7853295cfb7fa299f9d648afa31d47530ebd57745c0d59fc739afcb27bc25fa5a6d259833fa988d62851f85b466dc5106ea29e799d7)
(br 190
(pk 8 27 0x14dc98f6848829a2b134a1a2d6de1ee0827fa4f77b52c746b09a5094e8a725e5c3b028a38335c5a6458f7c50e6f720cba267c5df3ea7fa133f7ec76b16a0936deb16050d1412f9ff7a80d815b5168e22d3a339e7ea124fc5886960a80f56407eef2f5267bbfc79931a73aea6c5fda07afd4f3dd278720e0511677e2c648317cc0dab4a13ee7fb5c13b14f6325b162d971e605cea3b02b067f8b53a2525b08a8c918e95b53feeed84b29371d)
(pk 9 31 0xfd127cf69068b8b4ff01a6d954736aeb87056f78baa6a1571ceae7b05397773f5e5cc992f4e136d79bf9b708ce019955c999574a67e9185f1b46306f31ecc68ab12ced88390b9e1a47846fd65c5897db0aed1690dce02cf1fb2fa8a3ca65269d119964ba9ee5f368bd8b20d9cf3eff11686983158d0afeeddf6c8f4f19ca3fd7b90dea3f2b9dfb441a9b6f1f69c3df762270c2eeb12fa8e5d33b16733daad11bdc8332db8708e5790bba4dc07be65303d4f457fee1deffa0aa799de6f2f779f32ad5b526fa908cd441c276cef2cb18778a2da8b5174d48326973f9fa0346eec74acbc8ef2ca4ddb54f38661c6347877b86f750a780c55e526e79fee0c4efa80c5aca22a167a8adb84cafd114e9fe65b39b165d79016a49e133fddbc797c93741bdcc1ad51707b210aea3ca9d11a4bab48bac74ea8c3dfe8baf7418b28f62cea23c553c3a93e714dee34951fdad338d11ff0962c5acd5ce34a3c3ff52310679eec2eefd51b9cea3fe12cbba4dcb545e423306b65c528a3f798b4f64b60cc6cf6d0f74649908fd3da431a7b98713d1e3a99ef72a830f6f33aa35174d58ed2ee12da2bbda9230ae2cf36d67883a327e50f67fed29091f0d7399))))))
(br 70
(br 206
(br 165
(pk 9 29 0x1e8ce9a1727a7d84ed662e8c6b9a233fdf82cbf1b9e768042206ec3bd5adb45f0f45d573fbca2a85626909d5520b44979f0c1ef98ea9afd11975e6691497c7db06bd01a8294a8be42b5fc8ba922c52ee43c917e5e177b98d4c5249f2d56ee0690c161381beacd02d5dea295245fac0191d08ea3398d4de4167d8ff35eaff37718c56c965aaa5ebe67c38a4d7932c56c903c5289d176ba403f69148ec7799e6a32f11ca0bc52065d0ff03f30584e02f6cd348c79ada07e502c0d00ed0198f5201b717c03829ee5681613bfd6217e2cd21781c5c84b9d5c0b0ad73c92bba9940669025b4be9b464d3a82d628a7d2ba139240af406a33fd0e14dad6dcbd73697cff45c16927f01a125a22f7e0314a85149a677ef94c49d0c43c73f54a289e57c0bbf9f0d0e29227901eb7a9d13ef68e846fd0ebd42700fbb770cdb4beca2d7950cd8f7f3e3dc0d9d12f3450597c4601bdca7363f48c16f517b1daa4ae7fb49e668fd4dbcfad871597ece07f93a40d17409fe8b9457052a521cce5ff216d143f72f9014d7c345bd45c17b46d9b3fd9421f2946062be59fd9cbe33e7a2bc496c1)
(pk 9 27 0x2d37694d3acb05d14458acba73425fa4d45032319177c9ef367950eba149d11a6c065a2c4c682d65a3ef1f6bf9af293416534516b684e2958b5cea8679178b58f7a13d29928891475f4afd6e2b7121a1215eb3ce38a623fa9b074f64e9197453033ce1649b5251ac58f6851efe71c06b7a71fc35b154324163d86e03b5a0a9c5abd17b8bd486ca10e84bdcbafd92e71ec6b466ca6305bd75c3ddf8445a6b5ad1a23654d0580f1c8d3c8081e9b10c2c0b6a92d4703d4e9d5b948fb09b93d44a124b46bdd3612eaa8628657649366ac142702db5e2e535d7a7a48e2d0b7581704fd0dd4203a09742716e3edc25fb5b16c744ac48f298b1235383d4dc68ad3a46a1cbe139d53411c248f1584e752f80f3a990b716fe2c4ceb8bb942dda2ea6e58b16bed79a74069a7560a3d8accb8e65d68bafd0a5357a3))
(br 66
(pk 0 0 0x0)
(br 190
(pk 9 30 0x618ada2f77dbd50a0b2988cff6b8a2e720cd6de0eb9075ef2e4b8750e792613735897b118c5f96de729d8249daa109958ce68917cd62434c705c16d4e8e829f943cd86574439cb0b6a4f398e26c59fe2724b6f11cd2f6138cb9f762fd4c9b144d2f090097d365314a690c5f8c8ad7c6ef0919bcfa8e5d21396c721f96a96a62414a17153bb92d2e1b9bbad5f5eaa6ee89b7c6b5b901db5844c2d9b62a1a0fb72fada86b089f4aa100b6a4806025303cf488d9453f2799b263a0984de4092c5e573581a7427152e3a1334583b8314dfe1323194251ae904c5ea603bd447294ef8a5947d94fc92cff6142a6b582c5d4d39b6ab90b3a79f656a53628c97bc70994d8e9a4689826d454e9ad84862925b8e588db7a480d2e5a60c53799ff97d7fd14d847fc0c05949a14de535964c464b8a6d72607090efe925c509322d17beec56ae131e69b88d362d15bfecab0e26c9aca7fbbbf264e2d2bbd49c13cd379c6d82499a01a1874a6f3d6411345dee4245dc0f16874ae2f6fdf2c3830b36fb163)
(pk 8 19 0x79d887f0a191d35e135e68f64d0b452157b16b9c46f3eec9af31ed09723fa6e158d4ef3e3dac4770e804e59dce5be518ecf9ddcd45a305d57a30ea6de67f4d7989215e413bf8f66d1d1fe8c6b62817d6455baad33bdd2103c97cb31f6b282cae3fb12347f853d64a6875e5cba8090b723632e8122e3a9b148d3e45feec04e050749a2fcadc0623012b1eef3219a1e65cfe7203f7c19e5ee34db9cd35a91441eba8ba3696f684a28086302462b29534cbf7018cca73382ef77a94f7e7bbf82cfa034da6b5d830ee2c25814d8953))))
(br 198
(br 194
(pk 0 0 0x0)
(br 62
(br 160
(pk 8 34 0x1471a4c274afb0ddaaa33e8becfa7a039c78eb8bf7c5a8914bcc7beec3af641a8d154a9bb086e46a7a5a501fff744e18f6236cfad41a45ef52780e64e28b38f49baf62b44976c614b716c224f5a833e8b49ef317b16344096a58373af675dbc8d748ff7e3e95c46bf2ea8c831901adc54373a9f674e78a32b1157bc9742bb3e04d3b5ccb2f87ef935a3cf16dd160a22b18bbc8ae1ea24a32b28f6f2c4af292373c74638ebf8aecf2f83b82b6f2e83d58f98ebce3a88ccbf31fe9e79aea0cc58fb5e9234a78bc92fe2bd3b2cc76bf985f3649e72bc0cf35d248d2548d4e42469d285235e7247b146e2ea77d4c1397a6d4e4b969276f1fe2d7f14c5ff30e9754e9b3f918569173241b2d361d49ba8e3ab388b4e9749d17bc895fc7b691d6f617)
(pk 9 30 0x1e7345caeda3f4ebc9d49e9709d841c7cee1195300de7ac161a4c61d7f194b8acbe3f6173bcca614dfc97cb518ff299f708641e26e11387fddcffaf2fdadc58ecf3a42eea5d075cc579979f19e6b3cff19dcc56c581e53031fd34e35e692a4634855a637f8b9a4ff9d11a6c16b7150a908b89cceda0bb873277058ffe446ea27acf9588590dec2b9e791d4ee9718c8d360b28caaf651f11fb3ebcd75719caf438a25f79f1584e065a152f62973dde57db9683d17b2d6780ca69a561fb0a0cbb4e450e8299d90b1cfa0b975c46b493b548a5c7b42b3dad5eb11a4642317369625ac092f85b24dceeab49adec4f4398e744f22c57ce91a6c0644d1c23ae5d0a58fce45ca66379ade1a0c9feef4f2b2420f7e2f627326ca23be2e45ae34a1c2b6f66bcbf277a8e5f588a2434adcec72afe484a61d3f0ac8baf6853203679756f4f24908fdf429e990e1bd))
(pk 0 0 0x0)))
(br 54
(br 141
(pk 8 28 0x51e8fefe4045e1bfc035dcae9b7d68ab520f4e2ffa2909821dfd25f59fa3bd0964a39662e6b28bbb0ac48024d2e82bf5ed170ebdd36eecb2ca8963918aee5792408972ea145848d2ae7fbc84ce6f6f3e7bc1117fa49b945354484dfad544a09c812b26545bf1af2ebaeeceecc1a122304c5c1e413c9319c6ed4b580f231caf974239a8bce164990dad12d549148bd5e0cc5eaf4df2ca3f54ca88b354d526d772bf1949ae8e43bce119cc1cb0fb2f9240b9d350e8fbbd82c277a8bd1251e2e4c27dda35817681f709fd7397446eed3514454d76a562f3f946b435895dea199659fee425fe425aeb105b38f7848dd049a294dc868494d5e8b170eb6fef)
(br 111
(pk 8 29 0x3072efb6aa1abf6b7798d8e0e9cf853ea1658d0c84a4a6a2b43a438a28ba24832ea99fac70eb5daae76d5dd9ae4620dfe7eea4d62b8dc3a0bf79310b2e4a3dc0243213effa2345d8e7f9fa21dfe515cc641bf75c02ba4c968dcf0943edccbb9cae590afbb93776c75fbe833e53bdea0391d172f90e6ba0ce6219f7eebf294270588692ae5d1f78e1563a98bfdd934eed1124cdbde253bc762b6f145de43119c9f58299c0b8b9542a294c5fcf4babf034873fcfd034e9061d17e247e97f5d15251241b2cff0a7ae861d022125fdbe443639cebc22c875148744974c6dac73bb7fc1)
(pk 8 28 0x5d67875aabf0cf3e8115fd17c54121d1a57b7d97e5d2fa4f915dcc99a92e8dd9745404faaf5fb3b1803dcbe8757f3a5ed0957a49f445a75df140ec9025de9aa12cf57e8bb02abc4597768ff8919ce6d66917be1818c6162a139f665cd931ff5e22c038a134dea854c7c41d4b0767431bdc9a2afc370e8f7d5ed60b09f69e53a0b2b80c54d75ee2daf731a99097914574632e88e26087d459d6aa6d476b4b9743a125a5de03b5afd9d076b9f087d2a9b3cfc935c8cba9d6d3be027265e6d2d1166d73578949b5314ddf8229e109a250f1c3bd649b1c524b3e9b495c5851562978d65)))
(pk 9 35 0x36f21bccbae22aa67fc5ec90feede0386ebf05dc92f3435a1bc9da30b6c851229950b13cb41521d4c8c29ed799ceb10d0ae2c71d35874060ea9b888d8f04485ce78fa2fc116b690c076bc5007723ee7d8893b47b42ac493ad1684e8917d779a14ff2988875b78ad8e3cb5975cfb50c7b58b3fbc32c74fec910c88d16a90c7240f09c06199cd9c1ebd4a8ff0befd2b920307bf0c5100f1c4fd700e6c5e5d5f8551762f9c4645d0e2081decfd154187f94ff5acbe15a781229e5aa258b91fecb891cea42bef20d1db5cfaa4355a8d70ec76b5ec89ddc67cb2f7cb66315aa20ce6a74b5c2b8b8fbda7eea4fd1a2be288d656273f42bc7bf3fc2795d1cc715bf5cc63def3d1b55ef9c879204e5304ebe19856e7cff92c59cc8bd2d9fbaf3433bfd361986edacb5df233dfac153c92822baa7df13c31952b13ef6efda2f7a9fa152b5ed82bd55c067edf92f8b20c03439693))))))))
(br 171
(br 120
(br 106
(pk 8 23 0x1facc0f3285b3c5205a1886c62bdf8ae5e7f32af9378cb32bbbc0f39b1c0909058abbb3faa843d903d77d09fcc795f1f03c73157101129fd7cb4570b63ea734997cfa5c4a07b2cfe29efe6bfe32e69363e4334b1d5faa7b996cd2fe616b5dc52e2bcd5981e8be4779fe8eca9e4d3085bb2693fa29bf8e55424cef721ade49178bd455ff1bdae2523c4786f8e7aa1a426ea3e17374bc070fe6f8af7d08d4c7c335093c860382ed72aeb0b404aa4f6390d34af5f0b1fe5c4116b2723c176ebbd8ccb0dcfc7ff0809cf9d)
(br 103
(pk 9 26 0x15561d8ceee25147721cba2aa699d247ec1449549725b13daf09242e32d3aaa7f60ca9ad33715f9593b1f53f79c30fd4d8a2a2f23e97debd59c24ef30a0a7fb89e848beaa4cef174dd9d8a13b5b7c82849c332d3524ba5729c8e9d3fa128f864ec70566028ee435333bc0517f1884cccc3af74154f7e97d09f719c02b7d0c5f04cad845e3f39a7abc04337b86a30e44f189bdffa820910c8485d4eb3157bf3c33d2711e0ee222dffa2a9c4f24f8e4b5e99e5110ecd2ebf1ff9857fa4f0364a66c767985545eca572ea7460e8f092135e1561304550201aaa3308309caf3e6ee04be079578c0aa795a6a28abc043313d555ef9c7fa626113f72693d0e15656f87feef2f73cc697d49247773e5ed08be864cd213accffe6131870a81b34e3849c704872a9bee617e081e0f4ef4ec49cc86b8620a27627e1905df34279e67d0926e5f7ea79e6eff78afb)
(pk 9 30 0x109cb75b1fca5a5097b3c7326c22bd996734632aeb82d17b0b5e7566279e8af4e425fcc78aa9d3f958cfcb6e4ea3e7f199ad1416be0cf960b3c4d85667f79f6f9969d313cfb5c5a2b0ccbe6fb644e439aea721812a3af5e7d37dc9b24574d5393427448a2ca83bdd415147f0566ba132e9fd853cd91d1ef82c2bd6bafc7ecf47deeb3dd157cc5717b7addcc55c31dfe16acd03caa5fae8c742199664dcf4abe7c84a0526b0b1c4589d5e5f90e3e4d9224ed277b5eb8282e15eb3cfb21df85af9ee1383750e3f98bafd50b2978dd9a7dbbde657a70a2a76e902a2417243a9799f8d26367b75ff8a2315e92cd74e25713ec25539f90d3c5d57a495cd26b21cd9d1ad36f40f424df63a66d512abc83c7de7d4213bbcef9d3740f4323ebe06e8fb5c1cbb4142f9a831ef2ec582339ae3e1cf66740f3767a4d2251f89b8a9d249e431cf0accb40863969a445b18bed59a4cdfc55a70bfaa4713cfd665398cfeb32bf9adc3f0ac094449c9a06120569e31635bbd4274579cb98f5e5eb1c2d578221286cb4497cb355578fc5b9422c029e676f95e55650dc04c78acbee26715595ad372cae923fcbb1d7acf1fce95)))
(br 110
(br 109
(pk 7 17 0x2f81bd639fdba4b4f6d84cfcfda7614b8747eb291cfd15f2818213c0a0b38be3f06f85043a41d67f4b9919c5ac79d2759626b333e7a08712577820b80af577b6c65ba9a85a836e0dec7adb435de74a0b274d5ba09226745875563)
(br 103
(pk 9 27 0x3b9adbeb321c7d80d61415e95f5ea4d9c69417096c93ee73e93b33a1d03db64f23f35de632beb3f91f9753b1c5e3f59916492f585072b5d8ecb599057c64829e492d38fccbf0137c644e1bf24af9e924bc7e6c9bebd27cee0a26b65eec9d7a7f37c8759afd8efd13bc6194ec7c64e477e8bc8759afcde0b593b676cae4f0b60c51de0b9fcc6bf53eb37c3a4f4143193af54e6c9b2640f0cf5abc458ffbb2ee0498cd906aa24f79a266a612781a1f664563b93e7437e7535fc1dfbd0c32097bbcc5fe0a6f9157e77e5ab53565ec97b331be5e0b4514cdff3f2f6cc1959f1a6a3a6cd398f746b929a32721ce9af2c199aa0b7ca8b4cf2ee168dbe39d5f8fd661d31b2f75e6ce4e924db9d08e44bf6775243a6a82578aa89c397cce321d5380e561f9be0490e5497fee1dc4f9aa240953bf4098fff0c6563f6bb8a299c517985a43037c73297b270e8fc21c0563e3003a99ae363a9bba517aa2cce0b90298de613876f449d92b808b51f0cc06f98133531c2b51ef53ce7c98924fc14ce6c97c9bcc260d55)
(pk 9 30 0x38703c1b5e2b4331f86e676532c917847f29fcce124cbb1e75331bf96f739a9c9d0b0fd5d669b154471798d2e7f6597c073ff046ff9865d7c2bd659d69df15aa759a3ec72fbdd0669dd8ff854e82b325e3e25bad2773d15a6c5e3f39b1dee273dc0d49263a5aa13599d6df99ce659e58bcfd3f0bd3d4e02eff097efd5ba05067640d31ea399cb4892242c5ee22d2f72e0866bc897e93dee43025e6cb4ce6cb74d50e134054343a2fe333bcc335793d36513cc64df02d4e93354727913fa16b8f64a7cbc7166b0e6957bdc336cb753504f6e22c9b47192260b193508f88bab766248fd7adc0f034d92bc2d578982145a4205cb17875c55eb75fb58b5851f673be8e59990cc32d9926cb75c74e01f13fa65a1d3613f3ca3d76547448c87486bd34b776aa356e5f32c7c459bbd7987f49a9e25638660795d973a32e0a579cc2c3a6355497c8fcea6d66f353aa81)))
(br 180
(br 135
(pk 8 30 0x32a58a4ba9d3091c7fdd6a886bbd2e3e2d128bce7f053544217c844b30fb9530e3af432b7f0567a6b025571a8e322d2b8bc9ed509cbac7d90df17af70547e5ce739f3f70e79f838977327386bd23c076e86a63c028c3b64be371d7bb08e4aa6ec1804fb3bed5149848e2a9d6e81e5f09c5e7482725278b7bc9de26deb1ff8dcfe280df0a5c5ebd6ca3f828242d354bed8c3862ad782986f4c197a5c7f424e8bdffaf4c63a3d4658e7fc8f50b744a296b11c5ed5c14fea39769c8f99454ca022a7fdd4a1e700b9ff4436718d3c0f3297e119c274d9f859ce16b1854bde74f094f492ee2ba8e0334ea6a44712e38f48546ed63192b88a7bc3ca6fff73becfcef107efc75eea873f0e2def7b97c218a63bc9798ed9b70fc02d58aba2e95c5aff93)
(br 145
(pk 8 22 0x4bb2dc6f2d60223b1c96bd319e4994f94e337cc62735ee884b07e7092ec73fec82c026370e22c5e84b8d5e1389effc04c623bd728cab98e7e3be66aa9451531efd65a6d8282ecc37675ff25a0ea6ec74846f0cb3b14e3f709cdf61ef275365534bc811fa66010b8f9e42707a6faccc67185898a11388e2f3fb898fdc269e7b9523ec71559d78278e3f11c96434b8bdc48f31aaa55c239c62eb18dc77457a775)
(pk 9 30 0x1448a33f93ad3a8bcc6c733427db88a547191fbbb37c5e6360f645d973653a27276bcc16cc3f79d1f1f99c86c1acc52974eaecd39d7c54aecb2cc5ec71fcd857cc015d4f22b09f613b65aa4f798a95c4731a5f5a9c2efb9ce5d364273d29a5d8fb54d31454c665cccf7c727b8bf8143f0f1f9cce4b6ebf47e71ea9bb318a90ca10698f4e294b95e6967362f3dc4e4f4e858ae21a1b98cceae7512a2bf4f4cd798a5c45e3f79059de273cdff6a9cf3614e4303ee146ccf7f29760caa9b2853c7ef35d266c9d4c72ad5318bcd5cb60ae718cbe0d03de47e5509c99aea6c31a8666048f5a71ee2f21bb9d5c4266a85079d0a84e7ef93aeb26d66642e8dc78f9afd9d178fcaa574d9e96ab8c5309e5fb3a9b2e8bcaf2e258cb1ceb5ee7b90c640827f219c18fdb26caea6e3e286cd2fe64ba79e4d4ae966169acb279967e6a4d492eddd08664184b677d9f06e5480596dce4f16734a26c98f5863efcb1dfe561d5c694b8a2c151f2ea9edcf2f305b8a1a6c9e5)))
(br 190
(br 52
(pk 9 32 0xc6109332421553765287066d5e6328480a9d085ad8c09745ba514d92424d12288a9105ffc42583631e53a5a5d3be61432297c9d3195d93e51785a67640b0480170802948bff4ffe9b9b21a513a23948bdee437a9bb20a4514591e9082b9310d27339f7c658cefb05457b9bb11dd238c421a944de0fb109d26b48f376257fec66d428b59f7458a220a8a77c47b45884b188e06e415eed78464eeb428b296ca247ad16099bdd299ba2e1a32c4994085872a77c8b765ff1e75a4ee88ae97a86e6ecdf7b89eca66e763d0a1247b74ef91574168906f0d484471bc29459aa6e434dc7c89002551a8858315d3a5a3ff1f6e8a25fd939f1ff31a3eeed83a6e2a4778388fb2bfe3fe545ef763b55ac6b1bed6577fdbaf5ca2f858bd333d447714eb74b4bff726c5ae8a3ee26d71cca54c1c84b18ffffe3fe31ba4efbff47c4763b740508faf975ad34ae2a9be8c5823fe21b19bb4ccda8a2dd08514cb83e7886a6c9b1c10cccca1612ef1483d370879624ca6463cfb3)
(pk 9 22 0x3545e867d85d3a9759821822923dc6b458d5386e8b41ff53ad671e0ec7f74cf0ea7452b45a0f2118d0764e8a3ecc9cdeca5ff26ee150b9a2f269a5745df34d837cb1ef355c839698e4bdcf7e72ea6677c4bb88b6ab2a7837323d498e9678ca0ec9f584c3aff8c164a673ac70bf884c1b8a89f94d8bcffcb8f2024eb99069bb2795d3cb4b1cf2d68b8483b3cc8333abe67fa8eb42d366c9d2eb2d8f9ea3be861db38681aa28de1dc15332f800afba123d0d451bcb42dffc9d0b3fe3ed74fff89ffa66868bcc60b41f1c2b9339dca8a25dc169b97143b3245750b1c4bb8f5d92d29b97931741392bf17a5cba9e9d3df89be0b3672bcd0c02dcfe523d11c3a19825d7e5ee3c8849633248aba9b21c7c1c37fe0ed517642c713c2e05e96cbe05e12321173a0d4428a63cf1745dca9b15b355))
(br 70
(pk 9 25 0xc70043b2ae06bcfbed0759b2ceb9479454bf989cba4cd9c27f22b1e09077413d91a44d2ef51fa2adcbeb321c4e59a5c2c6b0b822bb39af2cfe5a6112f14b5965d05ce88a558336005b32ff2cffa2a7416f56ea5d04967f9a38617f79e4051939682e7fc5712dadcd9c21d22ba8045a164d9709d3a7453f97eadde60b3bc4e9b3672a691e0be3813b18479bac4d0bdd2284e0bbf4ef672197536f77f3582d4ee2f32744e9622ec9d44af5425c5baca1d3fe7f25fcefa8e8d17955fa3df41128fc64fc4d6ae977a80bcd969b2ea685ae2bf4b8055bc91d6cd8e64a0a9b2fbd404ae3f71638f22b64efd612693719f028d49c8fa6e08c2042ccb3a8901e79d37059d512aa47c63cd536894349c249b28527b312ec9ccb065984e6c9d55d24a1fd0be7432746d0a77c895c4754171c7389524ce6c64b415d8c7e2d4942582935a6e49d3a1685a348d71e16e11f71f74a24658e0285a610b71d93a6dfa5d193ff4f21)
(pk 7 13 0x1ffb5499fffe1fc927e517b669de5662f057ff12ef83c7225c4ffc9b3d744bc99d306aef04c21d3f9a566974132212278eb3ef005e60ecf8fe557f2430991cca43f54b8de6592827f3c9fc27244b8e499d2759f1f75))))))
(br 141
(br 143
(br 127
(pk 7 21 0xbfdfe1e78a57e5ef9578e4ad98b218fc3c71379fc4510be081737c563467972cc5fac3d367ae189d69f6d37d33d0cb318f3604ce069be51ebdfa7d29e967121895712cf4cfa5d198511b9e5f3ad1499caf4b112ab8da6d76e8bdde436b42d38b36b8c6ce7d4b9f6d525df86f56b260f6d9728f)
(pk 9 32 0x47f48a3ae8906e852197c52899b08f3cf5aa93c8c554237d90acf6b19c7b308dd49e6fb8b4d2419c0918d69fa129271981ab702025d5bb97dee9b2483e524eb008373acdb37a93025c7b32198c65fa8cf93ebc8f3d5377e00d9a6cbc14409d5adc48f494b0fd74494d834653407cf716da4e4308da5ae4917cac869b6bba402c701c176bc242fb06fd2323dae434dc146224f5e0153e53f462f3ef714f35364392b76b91ecbf48eae3c678dc4a7a5aad746a49670a9a3f3d8ce33cda78b324e49d502d77a9313cb37e014d196f966c733d4e3dea5c49bf72189f91a486bae4bd11b8b1c9b4d85009edae086ba779c71317ace5cf22f7f0637f3efc923c93866af5e90a47c6b586385d712dadaf19f0c66bd7f7b32cc6bb9fa71c49d8f4e0eb5a78ea511cb1c730ab314483424ea7ed3ea8f50c6bdcc106293b1def2e24bedaeb77966e289274baccfc92f73e19f6c682976eed723c2b19e99de5f1f67e3b5c718936939675e46967372e4b9445fd663c1ca3180b5cd52d78ed54b99bc903d7db2bd4995))
(br 185
(pk 8 25 0x1ab0a0338ce72b27974bd949bd48f4dabc64967d4d90c9647b3c0dceddcaa232e82bb65d1f8992d5e4a8527b28ae5ee415f3c32b21b8bc8f33e15ca488a85df8e11e85725f2ea4b3d42226f9f4871a2359e23fb954df33f1cea59bf0fc5dc715827fe5397c521bbc86663a7a7fdaaa1113d94eeae304772d78481d23a097774dbf51300724469b2f1cf9079b6b90ce4735e3fe0854e55ee351cfff70cba9ceba2527c28739569a4fa8f7cfbef2ddc462f2ea5bf81e1f3930b1fc0be3a0afd9facd62ee3a347ea12fa4c5)
(br 101
(pk 8 29 0x63cd428bc21ac6551535449d684e198d9fd2f4ad127fb9d15350263eeea390c079b342890e90c4abd4d457cc9249a9c1b587a42b1c0d03cff6bb9fdd94ba4d5e32148bd0a13bf80917abc65477518e4cfc54995bcb065d738890cbc350551d355ec97b85ece13b29415d46514d73f23d5e0f57eae7234fc9748f4dafdce02757b90bac75af6509a15145e3f46abd7e47ab8c85ec7bd35467becfef7250bc74bee417b91fa1b761cf94d3f95cd38a2abd57c1)
(br 189
(pk 7 21 0x6e2525a35aa748745e5937ce4b3390ee78ba9e82ed66b8a59cb8e486b36b8c47b14a14899f4e0b3e84f542f203cf64dafa6d98c6fff373ff6fb05059af141735dad1524efbfe2f6e9643b0d)
(br 94
(br 177
(pk 5 16 0x3e1b1b8c5e855e92c597d85e86e70ea28c88b1fa6c8f)
(br 213
(pk 8 23 0x23c4a670eb3dad7a8d21a5d665548153a0899141bb91198e64954bf9efac23c154e7bcb84ca4f73971b52437e98eb854fc21de8a44d5dc1745679bed6c7448a8af4c166bacd2e8d07a67579755dcdf05d9e3f26c390dad04f5a7ca38dfd1acacf095c8fd044d3d00c7dd982ecf218fcb3d6be328fb1361fdd7ecdaac14f70b539aeae973c9f8aee4caba794f48f4109446d6fe2baccfe434b82c89ea60d4e066ee5449cc95c8682193f6b08a2cb9efcece652cca88c67030fc096616e7aff86188c99eaa223f72cabcd73ade7414b8572974cbe4520b90c7fee7da12238ad6eeaee0781a7a4b2af1f99d8e3edfc045e2905c86e497a79b)
(pk 8 30 0x15485833fe8aca7a45e4b926aecb5db64dd990c90b4e5c4f564b31d38d1e31acef432f763c89af05cc76bf8634cabc80cc7875667ba480fe19af5c92ae6bc539d265c9232f27fc713daf3dd1e7b89e54d87249275cfcffe9c425fdc6339325cfd5e2f0bd5c323b829e57a4f4be03116b3145379e28285e7f037ab593190a42b85196b9503d478a28a2d87028d79c735f9c163f8c5aec72338c2325eb84f58bc03738ddea6be382d9f66096cd8e8d179e91517cc418bfaad34b874585009182c520bb3e6c31359300e492d9ed32ba18be59eb9cf82ecf2c90d364f5a647bcfa4e500b540b2f4db2d38237f496503d750428b2a097445ce41c7afef39)))
(pk 8 23 0x3dcbe1388c5e14818830267367c9fd82994c8167f01b29163fcdeb8caa38c8ffced51780ebbca33e6fa24635e3fb5d390a7d49c2a7e3fae8fe7be3a24aeca315ea3c20d097aeb8a27f719663a318244584e119fa6c9eb0553ba53ea265d9e354aa1406e963849f1d0ad6ed42bf48039b89ca67ca27ecbb02877419b3ce3ed1cc709c8dee4c65ea318bc2f7d84e3ef1dfc854b099cf42978a179fc9))))))
(br 156
(br 117
(pk 8 25 0xf6592ffbaabbb3ec5585112d428fc0f2f98cfb46b1f3dca840b4cd0a8908aabbb3fe73c6712a4840c71e345ef00c0caab1c3981818b120b1fdfaaee28950a82487311c63e5ffbb298c331fb1c0f153f594efae8d473230c4be39f29e352715f894067daac7d424f31b550a2a07859731ac7bd0b432e5c4d22317b2b05284e4463f219a5957ebd6779639eeba46c5c25e90c3539f3e3f555ce2a84b084b6eed6e3f5bbca7e91bcf90e5cf73dc4409f61f6aa9a8c38f0db6f75fc247b51cba71e56380c848b7c85a19f9f1cd780ce25559583168e7cf8c3953dd8ef29e4280f548dcfcb)
(br 99
(pk 9 34 0x23453c4fabf11dea8fb774e9cc272e9331bfe42a5a3117a15c88cbef3ea1057e22a7df8d5fbdc513ebcf97d422f4f15447ac4f4310d8e069a6b457b8aa12754d73a7446fe155167541547259c84e2312d41405750a7ea7542bf57153185543033d4965f079e5f48aea77eb1e7e2e39fa7e33a7a68aa7eceb7455ffbcfb06e279f2753d5ddaf52234d3abfe99941cf89f4eaa18f9488c4af501b1c9e9a2aa2bf9ffb8e3d38df9c910ff8b4598a0b87543fa5f11b1daef52e5088845eb0ad6e227788b79d3d61496e89be4f2a81a0269f9152d4d12d74d3696b4334c2d856b712edf8542b09908c846622180fdc16e78ae5157f470f6459015ffb8889e920c626f9bd1ae8b372fdc50a2241a35ffc1c9e8b2e9359ec74e780e34bdcb284ee8237b8a88bf4de41a12210abfe698b446cf3fe2afba58b27fd7446b19659e03c8433955a5ee223a3d5f794630b33aaa22dd0bb90ab332742e7abfe1d6ede80631652bcb9ea97c7cb)
(br 189
(pk 9 28 0x47fdf8914c40f258bf2b1ddd91ff3efd3be397eaea84d7965f1182c27316064f1a7e457317ab9cef9fe1388c072e65cd778d7e46f96b2c5e5dc21b385472d7b852ba3902618a69af93c16138c4724618f109774bc7ccb67bd433ad14f5570b5438ee202973089c16232ea3ee63d74c0b426f4ae18e39adc915fe2bfb88d1f9a688aa2eb8c44e46225149f40d942705873744df2f399d3a997349b0a17a7b8a19964b2e8738b031ec33638bfad0a42cb8c5ee169193c27a1a5c4e27b1c4a1d3ecc7977b84eb77a9feef5723e63cb89e86fa47c2c9990daf88577d7131f5a5e2819f9174bdac1371397c033135f0e62df41675c20b395ee139df05eb738953ad52b88e11d3cff0c7d5de6b4311b1d1f9baa4d30c5ee72a11ce2cff35e9b771c88866293ff9c31d53be69ac94f25e12cb818090c01e1138474f268592eba219cc7dc435e5b92f918470bd9e0784e979d6b71119ac2cf262659692f29e401758744a292ca5d42e3278a2f53fddeae1bcd616ace135f111c567)
(pk 9 32 0x174fef53ce3b59ac0cae2b8593afa7c33efb803c20b4e968027a40c272e95dee9a16a7877bccf16bdc1657224d3cb92c8ab14ba7bcb8bef42a8192e16624d01984bafe4618c0c54314f0065ba61557117b8fbfad501eba0c752c7a2a28bbd8b3e88e6e584613886063e2e9fc23cb2593b1231274a84aae3fa782f8985ac05ee1382da66b233d716251bb73809cc7cba2ef127728ba9e11b580c512f80662cad31f90daa2530859751f9a2a84ab22897406ef3a4529aae0fe46bd9a7d1890de51f971d432462a30952d699af28aa626ade8fbc43e988126a59ae5c47a069a50c4b9fc8fdc2a4d6310d9f3be4d50afa819e55c7f5dcb37715c22890e7df467c3351dfa433fda6fa1f5c8fd5c2b2e019882c695d28e522384417c4f5d518455f48c558fbbc2739854d603f23980c8dce7fb55c48aba01c7c49c5ef26fa3e3165fb862277f38974cb2d2ba78e49e19b582c4ee9f973974ae7f88c62033d7bd1f9b3367))))
(br 111
(br 143
(br 181
(pk 7 17 0x8d7d9b80d98c45f35e15fde4676f9ea67d661bf0c44f0275793be293ee667d35cad0c69c6392cf133a73f10afb18897737c2a863f5997e43f21f916427d42ab35f3d43199b3c934e5f0217ff462bf6db07ee21bab9)
(br 176
(pk 7 23 0x18df49f659469f535191f0ecc9ab1e509a4e21af5afe4029e5d186f6fc759709c29fa5459af88b61231af7b3a1d48d3afe31af624b33f1ef85ae7d79154cc4a976b1163f57bd64834916653521afc43f2025b7dbc997533721894476634a33e47a7481461c93faaf42fb1e542fbec86f57bbcbfb9)
(pk 9 29 0xfb00afbc9f0ef4d586a4a751a7d6e837434f4a8486b33f34dbb5e2ca1aef4854223998b25105ccf432fb2f899ac0d3b064ff2aee894688cbe1f835ee21c2bd5f499e3d9ca4ee334855e5d43f3109a15fc49cfea13d23f0ac29f67467cd51aaf7aa84be2a4d50c31f71a5e462868d483f191e6ceb811e4982ea12186926cf027a4d62649f247a1afb35af807d51a7dbd07de5574edf82a9d71b2afcae860cc4372aff2f513343d7098a9f90b1a42af9e5f415857f84839beced4059e8d05dee671f6c19271b9aefdcb3735c891b7a47a48939fa1a7d50bbcc855ae9d5ecb9091ad66f4f76b14c1cbe7f00666ef4b8fcf48f62942eb935ffc852124f5f492abf0fb32e6fad42ef1890c44d65527c86446ffdd708748dc7b117a97c6766e999bcfb1f9338535de9267de3e19bcd57d232c9cbebd6eeb266dd3f88bd41e8872149c2a035e3a73cd7311e59ccb859e88bdd0afa4becf7a86f75bf0ab4c374cd5f4235d7c8c12efae908acbd9b1864270a22c8f395fb8cf366266575c6233ce96604315715c4f02753e932231d24c512eb49f4cdc867e3e97d93de4512eb5d3a313eafdeb24723292ef7ab5cfebfa725)))
(br 157
(br 181
(pk 8 23 0x47c52751ea2206be338657c7d98c2b1cfa3398c9e8489cd7946b8f9f50a32c76caf5be0e8cb5950105279d716474f787462231a13877fbdeabd6ba137f1f5398c313cc7c2753a14ebac6ee633311f4693c0a126314a9d33d3359511e0d0b027d6e40323ff0d0c738dc2ce7ef0a394ddf057b89edf88e3e068163a47d0c02313249c43a719ca9eb0a9998d8e4f921feca8a7deb90c27149fd335d)
(pk 9 36 0x20e0323ebf78c91e70eef927bf1cd939643173e8693bba05e6e2668697cb277d122380ebbd07bca238dc4eccda4ef927535e1455ee77948ca93de696e9d4933a068ebee2b1a3ab9c548c6509df66faf4524797d24937ef77266e031f6ef8f911ac4b6f2bf7d1be7e07512deb9df23d0a2a2324e3f7da3e86bdd265c8d5fbdd7a7d92711a6606fe5ee723249dbbac10f7facb27a40c6fb5b48d28d2a3f00c93cb872d7d73a458fb3e847bce7dfc0308f9ecc8559a191aa0ab3219fd746da49947ce64f59b29753aff05ec25a5273ff324ccf64e80fd4976726623b307b0df5cb2ffdd4429924e437aacf9c236990a59d77f00c04c46b7c8645f49c7eb308e66d325f2b1c7ff521803c68077a93d7ceb4872472cbe4a855ea1ba8486312f858d3fd18b2b5489d67f2f5449ae04ea6ba34c9df8e00fbd1e698080d9e997c9163ab2b4cd2e305c3d2128d449d404fa4784776a49f74657484e0b9f5f0cd7233b5165ba1e8ce9ee4bdf704697d7b33e933b2b1c0486f2549d2fa124eacdf8cf4bec9d7ee300a439414874d45662756e85eb63))
(br 206
(pk 9 30 0xc62bd98df2cc5663c62a632e8668d09f8fdc0142cd75f3a8e3637f267ea71b9cd299c28637aa144a4cd7f718910cb8c8c3fafd8f4cca7198a35091bcb3574eb4cfe23292145d4284ef507a13674cecc0631431c7aef283b285662d37fc128f6f28942486328395f8cea0b3fc7c6bf180699bdcba2b66234b00d1e3ed3c32b209bae7871c7c467197499291e2eb272c8ea44e31288dfc3de788b57a4c51b263ceae60b9bea1434b247c128751af7d905bd50d45152e7424f7ae427f486eec44960e67bd718b1c9617711776af7f09b6a3ba4dfff09a14265d11a485681b182d073291a51ac458d3d06227aeaf2f91e234946bd4ef82d077df0a80d0a4f354d9a130d18c2e41dfbe3709c7cb3293f5ce9d3a9afc649e28739d7f1ae4c9eaf42a3e42dfa4dd3a4792711a497fea8d3f8e91f23f1403ee59e5278e68618af82c469296133bb3ea223e0f766c14c631d71542b4d3a23058d7f86858ae622d5e3bb3d277405f91fca95c96dd4eb2e0ccfa7)
(pk 8 33 0x1aeccbe5d0188d258e9084277dea49cf4a34b239d75054d46454169d42af58ee65998b77119df46964b3db2515cd60b4e83d084d7037367965250cdb0b9ffd082a069cd78a7d025036384ecf11966ba49c6bc70cc93b9c046275a85930d0c606cf07a2a856a97524e493a1889633cb3d3c18a7ea99e9389eff3548dd5dea4c633c8aa7927018cace5c598c7ff41dadc6e952ec721af4ae47c7c86a9cfc655789465eae36edee5f1880d24468f8ae1b894efa4afd1f17b0dd61293cfbe8fa19277a9c931cd3b2e3f1d0270d31c8dbdf4bdf192d2b1927128d107a436749df8618d7bf8e604efeb3d75b0e97be6527a3c6b9bc3b7a7d0a3332cefc17276bd4e3f491169675))))
(br 106
(br 181
(pk 8 27 0xe71bde11c9329d424463bb8b4d47034ff73bf8e6161902192a1688fdc4e9695f241e0b5cc57cebfb5ba2022a2303c3a0b8ffc4657efbe710e91cf6fbcaaf75f9c493aef3f94d7e8c56b67914ee3fbdd95c74c0ff2013de8af7639f7c29f3ee76b4f126bdacff7ba19ae23b30931fe70341bfb80dc719234b4faca4cc8c0bd342b164f01a54322a4f7f3dd7e270168dca63428aaf9a7ac33bf847af6784639af9649277966e0b17b3dad7e0ba8e7df21abd07a7194462aa72f84e6df1a8e0edf81a49c76ae16b47d9eb357b93c9f872642a2367d799e5e024a242f1bc9a7acafd51cd3892e4fa392b8e3df16e369bbcfa73791cc9bf1eb3a860bd8cfc31bfd9e5966d7492c8bc5aa77157)
(br 191
(pk 8 24 0x1904f1ccb3b953e8e4ab4c4deb96fe27f38feff35fb9a6ae1fe4f10aa198e65c93f39f8d1f1dfcf152e65d996659b1a5c7e16059572aaaa7398984f2d14fe8fb8dcedd88be4e52f7e2fc672d59e585b1f157bd14cb2647f9c2693ee638ff89adfc8c49263b964867d1195c7e8fa5ce4d97f139ae7901aaf92139fef8613f79fe2d6b746289e7f9934d54cb1a996773cf1837c58f99646febf13df42de2574bb1c863f9d)
(pk 9 28 0x6fb097acdacb3a123cb3f51ce3bb7f750a63d3f0c8f7c2770ef671f0befccdd8ce708afcee4caa49274c8af6611bf9e5ad0abf26598cbdc279524897ec227e330847e743d97e132a0a2308e546f9f9842c632673bd57e07c2854e76618ecc237f1137ce6e28fb8c9ef2aa2160e2aafae79494e9fd1f0fd5c2df6f28a8ef96132741f7e35124a80f72daebf492373996fe8f907f2138322f793edaf0a797fc4652292d75fb9d5dc98ea16b1cabf29f5420b88cb5aabf1445e2bafc4c3aafb30aaf85533431cf9cb0cafb6e8bdeec73eafde4ff72f545320aeb4ae514cbbfe20b5cb6ab1f0b72c9a455c86a16fab5396af79144868a8fb4e4994654759f78d9cb1182e3f19454908b64cbbf63b932c7cee08c51bb263b8584e131acb55da93fdc57e28a8e1ab4c2692672a0b02fc9a67e51d0c27454f1965a509de60eb3e5f63d116a49e8123903846928315642a1144cb50e9bbc1721d3914359dcf)))
(br 101
(br 181
(pk 8 30 0x759fe1d77b88c2dfc1456485e516a8564e5b8712ee6b4fb5f8569cff1166239293dfc852727df71017beee17a18c6f72e88e85150163cccbe2e83446e58b4df53b645e7fafcbf5e0ab5e5809cc0d468c674d78b0c81a7df2fb4c5ac72c895f4a7ca611380688fac6fe3823d79ad0a75b5d8e54d65e17bfc6f8670f39e7ddc4d37bae9ae922d63974aae735ae2c2a76b851bed6af5774344efe2fe9cfb3efa34faca7fe78af9d11d8ed50167b8c53f4c7859a62511dc5945a7e57)
(pk 9 31 0x1f4a9be262543648c7ee31ee92614f73099d70aa15baf225e27db584cd6fe9b5fa0ef73ecff2a9890c33b9e4d79ae49312188ef2d6ae09896cff6588b4e90ef4c2432ea75eef3e497df1455ecb4d9bb0c5fe5c7f8c3aebdf7658ffac2b0b2f42e3f989074cd0cae7d9785eebcb034274dbdcba3113ca2e9f8df6b0938bf0bcc908796557e2665b7642cd90bee139f679193edeeba34ab8afc465b7c0d11deeaf7e8fc5e096d5cbb947f6b311746f8a84e67c2ff72086c9bd11fd457b9257b8e484ce292f8a95c5b96218a8b74c65952b24bbefc27355741a7e7f53521e484e2d11159bb2f653cb8833cb0366cd4a49bef7338acae2f013763ef28977cb1f63a8dd68512afcd79b8b38ee24cfc8fb5d235fe03d35c92ea6c5efb37667793fc992774fae4712772dc8a8ae5a135d32c8b50a1a9b219fe7815791920eafacfae423e39df429e93271969222cde0eb263b2f13f5b62a5b2ca0701aff28e038ad942711cff01d300fde2a85ccde420ce843bc34a0aba43a7))
(pk 9 28 0x1543d8ce5fd67f9f5ce922247dbb09dfcfbe9b6511af411ebb305d7f0792f362301fb8e70a157d50d1ff5cae971dd7a92547bb59787be3e24d812f73c4e88d546ff13f093accfb2f9167a14047ebd7165cb0befc8f807ad242aeb4dacdce41d5c27119ce0692458aa08d95f0d665709cc60dd6e7ccfc147d8fbe22eb8b38eec146225b39dfe26b3afd113f906e77b93ae77b9f5f7d947e4b17acd24badf359fe578500b58fe3ef2845c96bce9740665f71d3e72cd6315f80c2fcf42abc9d927309edccb1f67facd5cfe9b492ae424e232404d2230bd8cfb215f57e1393abf32d84e2324ebac593af2ce9725de51a62179c86e97435bacbf247b3701115b9f6495d2a9279c8f81906df1e5fe8539f5bb28c4aa13809ce46cb3ed2e03f719425b65a5c06b770e72677c33ec8f6f88ca47c3f25d09c46d6852032148c272ea4e7b59886b89ecc637cba5eb309dfc0335f9ce456892cc44c9f8d7a06b2bc9eefb17bce597977e6e5f98cd87df3b5659275eacd6e971fdfec6e224e6eb33f9ad6bbbce7b71fdfe972213996fb32cfca879cb7e6b5fa6bc698cbf97189df39acc3ee3e067f00fdc05f0c7f2ae735c8f5e1))))))))
(br 110
(br 178
(br 111
(br 106
(br 104
(pk 9 27 0x32b0e6b8ef6c45d61ce37be13252898668cf7c7249ded9fe65847b6dbf1615a6167479dd89fa3732828c9b68d85ddb2c8f3fdae7304b19b5b6519f784ec3d1dee431356ead19c7ac5c0d7bed90c1bb6ead0258b14637a3ab67f94796734b033edb60d6a1192d8635b16daf765a2fc64783345d5b5f219fe6739c518ebcf718546bea0a5728f2cf53390ca6d727caed68be271e1a8e0d87f2ad8667fa2fc62b55ec739b49569861382dee45deece60551a4e2cda3dd96a34b0bfc26a334889176b4767f2ff0afabc697340a11e5a88b1c569863c356d4745c61f8c76af288d10c9cdb4d661f71da5cf77ff535c89af14c324d78e639fe73261ffd5858e23135fa8c69d71a4fd4cdadb2d4333fc4c61c69cb32fdca236156d19fc4d7e8b95686f47db3fc7e55b8e619d28f5dca3cb258e6b530c33e0556c332d50f21a2e4bb08ad6382c96a389fb98ec3e3ab)
(br 82
(pk 6 21 0x6d9dc587a36ab1c1765dd62118e7ff58e57492203a051029478757ad161b866d49cd475b0ed5267011455b6396f0a22ee63592f91e89)
(pk 9 30 0xd3565586c57be0221d6eac231b2b6ff79e33cf1cda8a4b9d15be317722bf75263619241b6185dd7c512487bab45891df151e56f0644ab817761d7914bfb6ad86d840d892b601e2ed12244c8f58b5cf6453fdf62f9522fe0579066ddeacab0c3b6de628becb60682434af8112c0bab27d46e66dab60b6d158beb4cea0a892f98dbbbc8373bdd836ae4499ebc672fa8d972c892489b685b6bb6f31f1ac7522c8ff10d9e2866e35052bb1ca255896b23db528a696599de4abf757e0c733fd3a19ade2292cc2b793ac389145833b80d33816935b1d2770cc7ad5ed00eaeaf067c29d1fb1d4152ef501c4a83c6451b2c8f6726361fead433edaad25043486c9fad8eef22f9cd47791652c337ba2c495651d3eff1ff3a7b9446929bf72ca3133960d5d6a22a5046ce1986c23ad881463d6ccea5a38676bd59f5644fb69da9276b11497d8368f275e6c32b678679944fd06e82ab87fa9a8d7ca3af1ae27cc3ce1cda19c2ef5c27f4b8374e814c6720efaedb2fac446c7073a3f1b1f69cb2ee6d433d5d772ac99f60506cf0c70e77eed25e61e6db9f2494435e8c51879ca0ab887ab75612db527f94cbee516491b39f2ba0ac8375e4799)))
(br 98
(br 174
(pk 8 25 0xeed7257ba743bed610ee97561df526f8ef4eedab65d9be64059de08bb55de87f4b8975c837a27145afd698ebd4b9c898bb92252a41dd178c4d4e72ae36eacdf1356c0482bbaee1de33c7c396aadbb4aaefdd9c3bdd15e44c9ecaef0ee5fc521a650f53a74e408666c3333c49e4897792cc221da22f31280d13bde88d0bc647a5901c86f5826d573de9c32ce725057f10eb6be224ca2bdcce6f96aeed2f5e6d11dd7a8213879be56259ae87a9c052e7712abc0c410203796335c640d70eaf77622d362b1fa0bdc4d12da19571b)
(br 54
(pk 8 34 0x6da9d2556b6d6d5efb0619bdde7562b1d336a88bb2a50f01bb45a96551cdf1d2042beec7fedbcb27fd462a47b749dcbeaf00ababba08ce339b4435702445a829a40d1f9cb6f02070ebdda943c770cc3457cc7c66da1e038addd866aeed481af71dc5daaddd81a19b07c395d5f3a2ec56a0a33b87344069dcc6f30d4ab6f0c7357282d1c6703578dfcbbaa22eca92f84103aec09b7dd8e90197d5b15ae1d1405c637cf65dea7c823dc19bc379f91a2f770e730ebeb40674ece26610b7b9b7c38ced26dce847e60eef76d2b9bab29ca95773cdb53afa468a9deee1dc61dd4868af97b5e15ab8ae15d588b5454dcdf39abbb52e31dd760eb0a1e5918f6f02176059581206aa25f3980f92f5b45680ea55ddf5b056f24899be9d1b)
(pk 9 30 0x98177045c4b5cc97cc181bbf6d518792dddabdf5eabc0195e1f17306cecf467e1d472588b2f874c18fc967d1ded806c24541439a940d0b65dc6a7bea2aff2fad09d1d6faf4b2d485b3953a24c679c18b95844df2a4573444e2ec58c9cd5efaf5bdf3a5eed6e1c0d56d3a2a55dcb2d48d160c120cab73a632bb2ee1aa2fc60b7af54e724b6f88f9152e344a2ebb0df2205141fcc19345ce435f256e35771523451404306a5b0359e88b1d8d1015db7ea201ac91264890481c074b2632b0101c31eee0cda8b3062e2ec596d80e117acad12222ba987492cac2c590345f245cc9b5171908b895fa9c3b814d866bc32c6056569f4df8b8c808180903b5e1ee7c56d3a43d5d5ea603bdd9ea2a25c601b7d7a068ac6c21e5701ed9c9957bea88775299d9e81206b8d5e0387fdbad95b792981a5bc45a971aec331239f0201e2af4f63fe14e9ca7da377ab54e77db29f689367d27b48666da9d1e9b6da2d7e6158d21a8cbbdf499c8f4ee1f90f92ef2587546021d2771770fe6cd7f4b9f0ac8be1c3a4aebdf1760fdd26ddb4e9b661cac7b0af77038085d34e590a74e7b0e88eb600a13da5ee6762c5692cb785b3bb06a77d203ca2cf334439f2b70f5145ab)))
(br 50
(br 127
(pk 7 20 0x2b55b2b7195bab4d8511b0ae7406d1c3995a8e9f06d176915c0d13559baa6ab425f55f93eff3d53543c7fd1be946636d86c6b5fead8ac568cc2b3e81a6951c04b9f91da89f2b6728c5339bfc4de4ae3baacce1351a7c829d0deb1b9ac2b6dd58098bb8cc2d2da8d756731e190e533fc6ef5619f31bcd3523d06da4e3069571709f92335a1e51dcc9f2d535639874e559c3c3d352c81)
(br 156
(pk 4 11 0xd4d5a57d64f36affced5c3837967da8d17)
(br 133
(pk 8 25 0x559ffbb82c96b151b6bbb27b29be3c33fcd255eb2b0ad5c51e482d46d73d59c78619ac7166d2b9be870345285aeee19d5b29fe43be955a670347f8ac9ec1b7c1ba5d6c0b3cb3b18a336d9cacb53fcabf72ad8606856da16cb123fd8321ca21dc1a6253c4f637b8c79644d38c6092b13c0e31a1d566fc5cab1dd466187728b8c3a6f810adee52b5c516db8d41519f3fc2b6921c7fab9841a4b1b)
(br 161
(pk 6 13 0x97aa9a93ead89f4d45302071cd0e27c332bab22ed27495b4798e4b29eb1ab56ad90e2b7f88f57)
(pk 9 32 0x5a4bccacd78b1b4ac3b84a53fa96c458ce4d0b7e3f0ad4c9b05e3bceac0e9c90c362b52e3f2b7997ea6966d8b56d9ddc49363737cdbc598e44ac517d6cd405899f4c31f94cf38ef32b51c8f444d3cb64d4c37982455bbe0d3163a6ac330dcb16734bdd4140d0db6a3167379eb0dc090d8893e068ab4c30d8add6eeeb66bf706e4fb38666915637a385655df987121a263d5b6a3986cabeef578c55a377f95614eac4b8e853bb4f9a4ce7fb527309ff25342bd4ff90e792629e386de77ec2461596453d53ece62b436069c6ff7d26d3f11796136d37f289e2253d8326ab45697b8ecaa386e230346d2b732f53515a06aad6386ea3b288c660cdfec60d28f0ee3ad711672cb3a44dc6659d2c7e4630e8c6371ff23226fc5c05dfb29be4f6d258fd5c09b2895b4a64788c4b0a82de88b0d95bab2fd2c6fc5cc73f30d1c09b4532335dea483ada978d3ebcc52b18088f1b95c7e763776df56f362cff3984a9bc20d81095fc524b25cfec663df98e760131e50fe562dfb7a24b5035eec22af6e1e47afd4dc5bc4255b0cc204bf8b88b308d98c2581ca97da0af6f448c310a1e3b721c95b5c961b6d57a7)))))
(br 58
(br 82
(pk 5 15 0xb6b9d412bba4bb44aac630236d02ac8c380e6dcd4221d6f807bd)
(br 64
(pk 7 21 0xfa49f05c4b9f06772db074733b756798ced8ee90867562b41a577d698cb53ff318ed46dbc53221d279d35e13a6577945a9775b08f4748ecfad6eec331bd5a4261a9bb6f15aadabc0cbe89c23b898ed5604a294d468785b18c7b1d81c61b90e8476f6b9d204025d8d753651370ead812672206902b067480ca23a4673fc88ad5793dad965f7d6b06df0a75687)
(br 127
(pk 8 29 0x36cad09dc39bc372d9b4addd3665831dcdf33a1eeec19ad4ff4114404e8732732d477ad95c0ce14399dbb9caf8974e51fcc37f772f812ad3d5e39f1c6049f1a2cdaa7445ad562c1a9c6556bb0a390eba0a4af4d751c5118d6eb2783abfc23494646925abd486a634a4abdbbcb97671f98d7a3a72f50f021fcaedf28c0e38270126545c756362ec8a9758b1c3731ead559c9d84c32bfe6618da23626c76b79abcda204b7b060959)
(pk 9 27 0x10e51413999d832cb77318b2bb325a90f21c3725a4bd5ad9456cee58d29f5458e195d81a5ab0b7739898d86f0df484eeed47056b7d0e1774d99339b57d8e2205b9abc61aec635ad6c1b1be275646de663718bb2f86d861193ac65f55a6930ccb8e8732a896a21dcf6c57b7d04a7619dc49321b0173a9219a297d363444ccebd3986d865ac48ce8a9e2281c0b177158644b3ac403a98ca3bbd721ee9c3b3f2299ca645464573e6ee4c44beb5867703b5ab9135bc39f02f5ebb116e34db5d4e344ce1b324544ac4b7a7465847b18dd256cd2e1c0d4496a363b8ecb172b230e1e0a35b5188b3482d92e2b8715aaf2f836658154728e770e9fe87b7c0847a6dce93d47116a301e1c1be3102ede1d1feb50a3ed90c45abcb501e1cee198e4c35d81993abb616daad398eeb52c393c56bbb7d6812196188a8e30f123fc367371b6ea2349814d2cb57b87096c45bbb327f86687ab))))
(br 66
(br 127
(pk 8 24 0x7a8989cd2ddc6c7ff0ea391e8ad21d168c866187456533188b27d7cd7f31d934a6b9be9a8ad7fce86faf9ff621cf5d5b539863b51c562b53cbf2d4d6a6a8b9197e27d18122b3eb6f7208b6fb5836b521f1c0da989cd8d657244ba1d0ea7463beb947352cb59762b0e986a72694364621dccb61cdf27dadea61964bb15e11c6bee44d5be68857362fa9e4b1cc9c64f2ed9c0ed76df31b6f278ee439cc37f5e2e2b0347d4f809131597622c27ad9cd65f93e428d3e06b398e2b5fea39a4d70ad2b23d4da4b0b96db78742b7bb0adddd8e642b5a856ed28d8815ac4c56069a4a64fa6deae6278ac4b22c270ad61a8e9ad6ca3b8739ab6694da2e87ab)
(br 133
(pk 8 29 0x128b12b1efcc68b94c3a397d434b7b68e19d23b0e964964363896636184ae4731bea4b91767226b29918e4dbf5a8e1d1eca67d37e15ed14df47d6dc77f30c5074ce7e3eb68dbdcb3d190e3746a8e534b81a3f7762326a03c5d5b095765725f54ef72433be8c9e0cebb6570ead82cce2c33cd5fe45c3da2f35593ddea577762326ad206935dbdbb8ad38eb652a2b164f5377fe632c9ffb443dd388147fd0e6b42772d8d87f94adf7bb2b692c875a8ffc7214a63d81399ada29a5dda2e29a28ad7fb96c33bb8b61ccb5a3695a166d3fa8d0e5abdcc71babd706b62bdca6432347e3714cfaca1bda61b1f0b5c9)
(br 103
(pk 9 31 0x5aafcc3282aed832993c458814cb1639d5b1cca7e132219632fcec5aaadbe19a71c3ebcb97ec2872249397e45a487fb4c7c244b38beab26393867498692c9c761e8f8b2240d62e828e44fc7d49131737c89138a895f1327db5acd2a0a0b096dcb604b8c44afb96d9596cda729756cc301c9f2b027475f0ea1c459c7ae19670cd583ada2df32e38bf171c6be5da2ea3b1cce51cce2c2b613933b2a5d47638cc6e06e7d44df84cac2747319170994fd41476693381a9763ad66a118c93e08e694d6b96d4762e6ac76d79bf86432c188e6325a29472657bf3999384b6970bfc6fe5f96a568c67e19ab1442598cd168b942dee4ec53c73549f4ac8a4589fa0a27d9dfe144ab176675cc9c28b7c8d49c0d08c8b1cd05093934f8ae4b6184399158ed9c5792658a469ad0ac6661e119c4f2639e5da15ad77f47a09ed1292c0d4b9f63db5d957e0b37ce628a82a28ec64c7c2137f3fcae27)
(pk 9 27 0x3ea8efc7229d1a14bb1ef5c689939272c8e5866ba1ca3da58c54926c974ea339024e5beec56937844cac1dc70ad35a3aad13e9ef30fc8f4bb27cd64bade2c15d3c5cc727f3d184935b2b1345cfb0af1c56cad3d56a8d47da56da447a2327ccef351d8142bab456b987e51e136e38c3268ba1ca3b5b1c3bee28faa2319d3ebf7f8d6b1cfacb776f76b6d6a8ad4496a7fa2e730d9aad74627ca3ed19d8bd6eece64f56cff2b31c9f5f83d837d5b497749467643c56b791bae9cd56bf313e22da4c58cee6ada2e39b48ad0ea6184965c7f1d02d87692fe68a396183b30d47a7613f167d85b47e56a3d18fef32168c45b6a9ca705c767d11eba4bfb458e41a2235b143a235306edf225170cd4d6c26bd19867f4398648e4fa927f8750d46b6b094e7e1398605fb88d0a30f58a74655adf3dc13f9b5bfe3832daf0c46567d6ba496406f98fec356c23eeca0aad8ad19cacff1d88d2502856e6e1c2349613d5ccc34394770edf4b335635c87a363))))
(br 64
(pk 6 24 0x5780916a9453b95d467fa7568b0e9c72644afa36b28ee7cae1bc3cee9d115c7acad160b8e93bd12280a43802bedf17d15eac7539b505c02bbc427216dae0398c09)
(br 102
(pk 5 15 0x1e47482ffb06560ed5a7404bf11778eb74873fe3286b5f945c3c4393c0e77e580576a7)
(br 198
(pk 8 23 0x3bf907e7702bf01381402946b0e79c1946513bd8cf287394117663014503abc8cbef57efb2c9f5e8fefa613f05a4afc93b4f2e404e2c1d1f82ce60bdcac3b888068c067d4521d5c2b02fbb5788c7e72cb0ae8c6729aa22505cefbbcefd67761603b180b43d2d8d2bb45019d0927312ffc7eef23d39b6958095c0615d19774e074ee28f5e035102f87f3125b9d0593ec22b0dce6c5bdd967915eaa96c64d587833e5f5f80cae6b39f0215c159)
(pk 9 25 0x76af26304abc39b1a1cbb5872baad3af3019f6379af42d8c704e5ff8429d2baadba86959a4033e3779612b36a40a73ef71dd61e9b9f66901558573a823a03ba4f203be61ea643d5c2db5dee9d012cfa1a29cdafd4e4bb1ce93cc9984d74f65d1c3cf35e82e16d516b9fd4682b79dc55a75e5a47f33b088cbe2657890d24d3a28bbc86673ec93dd02b5c06c443e247f2269de41615e127d46b0e260282c60d23b5616c728b4f55c3cbf15b1d5fe43b5a361021de08fe0b3ece9775ef8694f3984c127d6b997050e1346861c09f53617703911e66901d05d20e3ec44c2141348742d80e5643b74c64406d164131a24023ab20c6a3144e4acffaac057e9d386e343dd2029062806f212b05cae28976ab54562ffc56bbc81561c15aded6a36b8a25db7417544814075595dffac5ded68ee6963a254f83)))))))))
(br 127
(br 141
(br 161
(pk 8 27 0x37d0f77ee86d6e1b9f66b8508fd74e6e97a8e7d3588f37c45e055ed1a7dc711e6faf0ce1d28b1b7b7c9437c368f1168206f89ef96f6d9537487be8bddea7116bf00ae5c61ba547faf6589493f141761ceb5c39be014827be32d686afd9c35a150d2fc702638a8a4af856bc148ba1a8d1290dd607b6c86af7627d2de08ff7f2315ece57b915748b7178949388cfb6aa1f0aaf34bb0e6e9b6fe74950abe8d58d29234741d8263b75f0c561a15725bdfcd9faaf0d8fbe01f54e96d852ae8788853352aa3af600a64efb146eb9620bd9d3df0c49ca9fcae290bc075c4f6ec22c743777b55a19b8c05de29d65b9193)
(br 159
(pk 9 26 0x4f0a6ff45f77159adad377733772b4d6bc353976534f3777da8e7be3bff4a87f9c41e55ddc96238097dbd562db0cd6e2abe2f8be56199fe2faa87beddfe90f7f6c569af88ed6acaf6f8d71b2ad3e052bde91acbe7bf5e57b7d4f814e5b6bdbf403f5bf525b25eee6b534688b32da5c33320e6d7c0a54d737cbc652e7d9e94a2c2aa7009c7d6496cc846694e402b5c6fb5d89c58ff0c1929c1445cbdea4c2902e3aa61529becf49bb9bbe3c2853afa3b761524e2f578c807959bffa1be538295e25b3d2a3a9fc83a738cbcbb512caafdaab1318052ff587690c28df6df79b6d71124f7b0c8b8f6b160d56db150aa7d3ee8db5f7761aa8ea7024d2fde3066af712329d8ee22b4e476b12197c1997ca8331d3d25b8ad793d2f360e85f14ff7888e5da9c8bbcb2f862a58b1b051dacb9e5f0d2e01547119339cc70a71d60e94d4ed7156b1370ce4f500fc4330f1185b6b98db7a1a728252b0529ac754231fef4b542d80e82f86b143493b5a14967671bf67)
(pk 9 41 0x6c0f7ef65543208d97ebb0dcb2b10e94c1b6fbf476ab0201a38662b09bfc6ef8826fd29c2b88e645827bbded3c856ee57f50d3ec76b15e86e4b713ad35a49d962f2d5aaf546b8751c333fd7b29949244982e6690dc54d6566f9d3814ddd8f5e13dee2a4d7efa3ebd494bd91801e5e49f77467d4cf86ee728e2f6520f034d692ee198fb1acb263b12b1c3b025efddaabf57f91fac746bd5aa1b81223017b86625927ad7b0c76a5dcd91e034e6f70cc02b2c46fdd7538d70780f533776bbe9abac2be304f776f9fa4a2301e296ba343a47abfc87d533d21d14ebe6e5c7d0ccfb0d82353079ad43c567a5e56e8698623d9b7ba343a6f9935cf2972f04fd4f27d3a48f30d2771633f7547d324d408d6c1215e504fa70cb21377bb7712b579d5e13d6159d92d7ece39afb74018214bea1e9a80e7497faeec3a344cfd6b99ca86726bd95fee16f7d6b89af68d1d805530a5d3ce3e90f547793c700eef6df622f63a5da3c825bd6e03867c15c4fa879057f6f0bd4cab0229b9dfb5e4143fbc672a63936f986236fce18fafb024ce59155888b2368e6bcb91a619f71c37d87de3b19e098e4c417d710a75cc3779eb8e2b93186e9e73db9)))
(br 151
(br 101
(pk 8 25 0x3feeeddf3b5e2256b1dfbf451d1e9c27ea34cfd87237e18f4b5a03af4fb38eb9b7a34d68ecc6594d5f50a063af22fe49d368a47ac2d6bf4304ac704724d777026a84fbf91369581436d646df927178f7cce2518331ded5e31f8f2352c8d2aad8fa6bd544fdf8ff8d8459c0cfbe1cd9b6bd98634dbbf23d8166bae38e0c528addb1fc7436df1fc9f23d579273ed84909ef9df1299cac6f8458c363be569b3d23b46be91a3df71778faefb901a30a51f65292758fc313edd8e77ed6156bbbf466be11fd9c22d68666c23257a46b9a71ad036634fa6f5d0b2e3773395398365ebf28dad0c7aeadb773383419fe9470217f393)
(br 66
(pk 9 24 0x2a726fa7c394fbe9246c3b632aa31efb055549da9f67a45e6b4746f86cb5bd8be92331a11a45d1965147fc2722f5ec8c46aa206964be69230eb08bc9f075caf6e60edfcfbea1ca7cd69cd2586fc37d14369254e43714a14fb178e6fd7b2c9f5875c0b7142322f5821f5ca37dc2fbfa0a19ea19ff49af390e7eb7d173d4ace633d18cf56f716fddca947bdb5c0d3f4bc4fbfd7e4c693ec672613153d2c61908ba4ef99c54ff465189b7709b4867ca300d51d17a35503dbbab62a52bd4b227ae136b9fd7b21d179a8f532fa7a99fdc9a99c548df7726b9f5248b043a39231ffd57c138249d0e6c06e6ca5159fe33b9b8a2f467f35cd6af8bffa1edca4bd5ef4e19cf61b1593e7f8c69b3efa8ddb909f1851952619b58bcf7c4a26bee348a43626f862f9b37cfbd70ff9f62f0d8ac993e9a9c8757b42937eed632e908b3d498ac8c334e3b97)
(br 96
(pk 8 27 0x5efeebb489f32a3856cbf737dea54963c30344593e19f18def3631c2cbb5aad39a4a097c5f14a5cfb14466af108706fc3a2f83bc536326b4d7ea857e9c59c298a4d90f8cfd7d10f5c69237f0dd88f886e252c9d292bd14a1585af1a17b7f295fadc3735af523c7b33d3924be230ee348f05cc67d7a87409b7847d4333dcbc9f5ec98c27b3f9ad55a027a4fd51d854e1376a4b222b00b7c136bd37b3e14bc5f43dba4878dc6de7d5459d2bf22d6b3e1bc68bd69eb41b8bd0a3a6bb89f4ff14691121c565aa345b0bb21f5c567d1f5fa8d0d788744f936338c23338955fc57e0143a70c7f6eca7d72951e08d777103867e2af179d2bf06f7b4d9ad3ba3)
(pk 9 29 0x114ff11a6c0f07bf05c6bc27f8a7536f866ec7fdc5e96b8a5fd0a4d875adeafd6bb8812086e47bf445f43df4d9f6e36353831becd87fbed797b9d4288cdf0ecb88a464582e611a6c9b2d17de688ad39713fc1db8c69df3fefc63c0a58ade479faabc18bdb06efd710a8d04912f762115a2d8c02dd957365edc937816bc72562f8bfae9f13e223f5ad3ad2951a2b6323c76fa2c6bc5f4fbf8fdc1b7c7f391da3007d19482ef70fd2a9bbd86a8beb9d2d6a7552fbdce6024bb5ebc7de76328dc8fa8b8397ddbda47d5876051c959eeaff5399d251ffe0918c634f8c6fa6d2bdc5784519ff9104df98f629be39cbb8b045a9be8bb58adebde1d168b17b557e3b7a8c96f2d411a36f95ffbc4d5d75ecd69c48c19be9473677b5b55c83b042315fc7a585356b8a496fd0dc4a45d663017aa154e7d92ce294fd227f28cd6af50b56bdb8dee2ab54d1c19ac9fe736b9eb36088a8cdf7cb0e7eb7c2bce0cefc4df78454604bc0d2643))))
(br 156
(br 101
(pk 7 20 0x566ec9f0e91d34dc8f12ac3c5c551b0240cf9447b45027175fab647959dc619ceffb38eed56bb876a31690dce7226c71864adf057ac377b19d76638568d47191dc082b739ce4c871525d8cf172ab18571d147737ce57bdb00fba8e731793613f81a31ef74b60cf93e1d1dc7b099f6c24b129f5ff23ce42b61a2f9)
(br 81
(pk 8 23 0x6fabc077b8f60d46cb2f1e5d817d7d186def6e5fa8f6caabd08c935fa9eef20cc8812692ab77034b24c7f9a754130481176028f1b6e5ea7f110d96f2a9650a26fa37c026fd771d9d257add6a478bbdb60c51dbb4b9c0134aec02bd7ffc79212a8d402b2088d824778a0ee1b0b9f403c506e4b22c338d211ffbc172fbd4fa429fd861876ef53a5b6090adeb171d8943e93592dc4af2557aaed8c3fb491e8d25e45d528f58d2568d23a31954c9465484fd4e67fc02a38b8abce01737b)
(pk 8 24 0x481236ee5917676eedb6e8843d776930c61b19362a5655a5dbbba395e1f55e46ddcae0cf7bd98317ebb86a19af6da8069598ea3015f8993eeeebb866a386b814db31edc0d7b9526ee55add8663c325986af51d548a14eee11d1bfc26c048c9fa321914741713ec631ac9ff18c8f619283c302d6c27d3f98c0d519469f34956b0c5617cb68ef51beddf1c51c0933fc9b233581fefc613e2bc876338eada32d0e3a32fa4894b709f4d261618ffea3b9c6a38baf412c2e3984b7034dd8a43a1b94ac7d65f7aa49f48c61895c844084fd18961169f7202df0f60131d1b5dec6192ddcb27491e0d918ad36c45760daa9a5dc61ed19b08c3b1130c8f2d0b53e11528eee6295be34dec4843a3b11aeeefbd8a5e84b24965ebe8e71d96d68bfb99125ccdf17d3e696de7d23d5ebdf9)))
(br 161
(br 101
(pk 9 25 0x22e7ebcfd1bd75896f13e637d2be9c4f9dc6ba7c8b0a3b7947bf35f6c636deb15f1a345f49bb116bf3e93e1b4788ba3cfa74b6d0d3fe5627c869f61e22ef63194ebd8ad3fc38078a2bdaff8836fa5d9cfb6ada1ae1dbe5edaddebf37c3adb11c5ac79a809779f628c6ef0e86d56b16d9f5142972ad844adfa2d63cd8bb7ea1a7d37b56ce43a4d9f76c366f8adac5ace456b22edf339f4083326a46b181277dcefd0bf897b71573fd56b10a68fae0670f399fee2ce33bbf58ce3a17df8ce0467ad863199bb484d73e978750d5f80731a5168cfac42adaa8e47a6ba7c8b2622f4ee272d8d82737b66bb98e2aace4dee90f0395e714f8a99cac3b6ba1c2fc75cfc55ddb6df05155154bb7eedaac367e99cdd95876873459b786b66f6c2b59c45afe6a479aa49c8f3529f639cc9ab6c4594a57b395193899c8f63eb633520cd9c458e3a9457eaac5e365056a66a33eb066e6350c1825b6635795ab116a694d686c6fb5f1ef627c1daf13fae4788fdbcd70246c2227de1f789ff6ec3b43e4b63bf5c9fa5b01aaf11e558c23caaf74e4d57b8a77b02b748fd66b01a549f17af0ea219dad638ee2a21cef9aeb8569c63323ff16742d6b8bd3515ab10ad1f5b7f)
(br 81
(pk 9 25 0x32cff4b8b5156f60d8d5170cd584fae5f39809af5e5ecbdbefe8270db7cfd5292e9382d46f5d0f11d81456a737cd74f8b4e4763ed8a2e5e37c9fdd1a49f09c762d3a54e734dbffdb13e4d76fbc11b5ae2022d11c7be7df24e73428374fb75bb0e85517b559677d7eb98c9f391d8754e2dbf6b15604c69709cdf6d8da9ad2a1165685456ac5dee22d6ba6c1a14a9381b966dbfc985469abdb15a4581e5d89fb72d168f14b6be19ee8bb3255ab6e62ec4b64d5be4ddf94b627355fe4ddec2b55debcab4ec3c2a7338afd554ea5b3fc072ed0f5ec6c5ed54b3e2cfedd5afd5e55ee96e3a2a80ec9d7bb45a1e8f43b9dfe3c365519fd2bcab4a2cdb5f37614aed0d21a46bd90dd75f855be11b98566c15199313b5e3c3259d694aab45e22cd689bfc4f9be275a936d715427adaa5429327f9b627136ab7b38b7c5abc37f)
(pk 9 27 0xad4eaf81ed6fa4b50daf5772bf6f0bf5ee1d832b4517dbe1383ae5ae27f6c47a9dbd8df6bfe9ae6db5a13df91a691b956e64537c55bd8acd7690dc6a6bcd26373396db8dfe42895af8e3bdbe5d97bd607a28111a6b57e1d45ebd7b1594a22c01b757eb0358e460a247a6123def398577ea5b23474da3835511611ebfbeca53078e0471b6eaeec227dcd8f5622bfb5ff4c703362f6875795edf11bf4046fc57d065c45b5edb2d40adb93edb2257ad5fcbc31ff8ce195e4fa3ca52bf8716ee200a47a7db619c6b991a4b71afc8b16e52c2b877c35f8b4523866ecbead8c3a8e9f0cf1a1b3615016f803889ec9b3b25be91a42d38ecc67490b0f43494118c9f4d7bfb8c510bc42a46470dffd2bb81c872a91e2886409db28e3526c5615c390d8bae5babc63d72156f2154a15dbcd77d4348f2bc942a460b6dde387f2337d569c44aaf5f010c89c02550d29f1f58466956ce613e575ca34a272b7c62aa8e693fc55da9bb012607634719b550750d8aa71184b8e27df423d64e89c23267f851037b1b)))
(br 177
(pk 4 7 0x36f2ecc61b0dc76f501)
(br 176
(pk 9 25 0xe254ff33bd427b796f4d91e8a9d1d84a2c9dfabcbe1cd9c18ca702abdc4a866138ce4c67dddc6377366b4fbf8089437e3496f237c4feda2afd7c1efa7dba633cb7f08336738a37f44a1beef93eb197013f7dd7a19ec49ff50556b456bf5ea637f8687b850bec667589c5f672436743faffe8085b157bacd677f1cc8174694ac7348ac4599de5ba9b218bd5e8bbd48f3913e27cad1dafcaf7309f47b5a6bfd09caff56388727e49633627cf658c536f1f68f13194d9fa9d1ecfb63bd4a88fe31a62845be36ffde27d7b320b9be2f1d865da8efd1c77f9c2b3ac73898ced7f5fc3fb7cd6dfbdcb118f8a6a6b4ffb0b521b17b1cfbd6850ff85cfd3ec5a13b1f59adbb4d9cece6eef2e74d55c99c45293430c8ed857eef7e96628638d13638d6c7fa15bf7c9adf61efc28fe2718d9dd1625971fc556346c347e93029e2aa498a8091e1909d3e729b2de5f1b813b184ca84f1d7e4b1295b134d5e40758bd5e26dfc543725b5a6a02e22546c509a6d5e8d4d65c2a8f0ae104d8c762523d3a5296f17b5abd8f0aa6eb11dc0d3923)
(pk 7 16 0x36f6b8a4d76b4e6375fe4867db8a13f356f8c68f7105e4fb5bf9c91ec31fd14e634046bcb9dec3a715f0a37e5dee2f30a7c745fd1a1dbfe978a453e1b0c76dbd4ee2435eb575914764a023608c8f7ff50ff8da34c37a80a9c4f9fdaa238a4076dedd1180eb39bf)))))))
(br 125
(br 151
(br 165
(pk 8 27 0x1daa6a0d024cea3afe4ab78b6590e0cc6cc7bd8f0c459a5466307866779e2f9c65956344cef3e70da5c7fdfa635ef7734e2d5417d5866e6d51272dc4489bdfe80de716bc633cd4bdd1935a39121b4d4e3cd217bec58cc0803fa43afdb639e2c567505eb276b2546bd8048b24f3b060366a49dad0fd2f6a86eeed2e562ff55cccf79d8e72dd1c7eb495a0d1890273ba9ce22d7a2b63aac49c1b8b18ec5bed0f4682e7fe40de34e605c667ad6d1419bef86901fd0a58cb0e7373a8d9c65b39b5a39cbbc950e3b77e01fe68e067d6a1b67a22cd2036c69aade4a24335548fdaa556f865a952fcfa4c607c90a8d5cb649e74b958bfc5baa8c51c6f5c439a5e55b67a1b3997c56bd44dec6dcd5cf369f)
(br 159
(pk 8 26 0x521c329113bf24478bcdd94a25b1468c304764fb74938bce37b4eac51a6336f77c9f1bb2bc5552adbc99d34a3df25525e4aa5a584939111ee9316d68e83ed5dfd51a0b8e9ad3ef9df24ead85e52d576a045f611f53be79bfe249cc5eb35a595bc6d83455559124262c8a349f4486c2daac665a89f22cc5d6c1b7f82bac5ebdb9afe8c62c674fb6e8ca5792c57cb2f5d71ac527fb8be933b9b7727d7b1f4953e94faf84b5f6b6bbd5e67fa8cce0d22e1f86710bdf6e479c5d467fafce6893c8e25e45ff92735a0f15a2a1b56deb8e06cbefb9b0c72bf269457aa0a35e6fa436a3338a5e9)
(br 156
(pk 7 19 0x1ce6ee51c4a596311faa7e733388847f3a34c677b9e2f1291121d68b2d29d2251edac8f08f44ec49e79b18b6de9b37673338ed67f4e37e711d2768d7e91e9bbd3d57abf1d235ea6b5f4a6c331579b05c72b61ec756ee40391ed55ebbc457e2cb19fbef55e8898f1cce3b2b)
(br 135
(pk 6 31 0x26c7e6ed624fb6f05dde87966370b02be97391ac6fd0e9277a865ad1d8ad8e2f6b01ce66762de6bf)
(pk 9 32 0x7128dcc0c9fa14a512b8b1917375d4ff01a34ebf48bb9e2cc19161f8cdaa4dfd23a8a8d12fa82a6c4fd1c1b22c4fb76616a9d25f8a18ba37d29b2fa7cbc04b57ea75a42ae8d84cf61c323fc70ea6888b4da758efd2d5c946cb39a2b094a2b46b4fcd25fdb027ead7b7d25e22cc6e7011e18aa4a19d1b8a2bff2957a7d96437bf1f4e389f17b5add47a6b53ea701de3c7743cbf35add1dd7b6ddba6a15bdeb456645fd5a24c68b9d247b98a3bab484feb9513ff485758962a45d1847d1bd21c79a26b8e6d746bde2c55510cc89ab02518086daec75a853e43daf8d7c27a4171ec05c45a91f46fd01c765ef1c45b59d27ebd1fbaa27a9f8a399ce550ce2ceedce8c3fddc2f1b0fd7c22057a6ac508b4b2e6e3432558554e9f0ccb8fbc59aeea2ce39fb2cd5198b7b9a24443abff502f3ef8f6ad81b2e52b6c4afd779657ed55549ad3486652e26a911536439927eacc62aeff9d35348a96b4645026afaa74bece25c73cb94b8eb8897c8d3696acd688d3f22c0c9fbc8be3408d21b9b235c4ff9a4bee61f958040d3ec521bbf599f398bc446635a3a670088fc7bf6bf3)))))
(br 135
(pk 9 32 0x973e854aabc74754b58a6d7b27554bb0cce622d4725cac2b4f93b171ad2d353b529515628b84e7a45e554ed6c2a9dab2770987541de713efd3e9fad3e5fc4b713e84474c71a319f614af05c8b95fad6387672562d2e6961916fcfd2950ae30cd56e75fbc930741993c7235ead7434c3259f8c600ad6753868d18c52e546ac9fa4a27daf9dc50a7ed53f90ace22bf0e8ec2511207588876e2968d08a6c217ef9df5b96586ad164651ad219f9dfce73f0ea328b80bedde01bd8b28143287f255ab7bf0ee0372afcc5f381264ef2db77b0e296e7fc73770f0ff5470128ece01d506f8ebf7393823a8ea7d23d0d15afcc325a70199f9fa31b1cfee35e8a437778cdce09dcb675d562fc874364d95eaaf1058e7eaf3f84fac52d935c586c3ad531936eafc08d5856725a5c6497a7f3)
(br 143
(pk 8 27 0x697f43c1bc595af399f0ca4376aa14fa614fb0d2c22c5dec635a52dedbd36bf13fae2623628a896fb319155efa24e52f5796de2646b8b58992c45848f14bd6f69b087634d9a55e7d98623894ff27daa458ea5930c9eb6f435ea0bbbcc77e30cd2f5117121c7b27c4dfcbd99cac3219bf1321a8f1598f9e0825badfbc8a802ce732aebc2db6f2de47b5f5456e73869d721375686409a5c4ab1535159ad7a82e87a1a29319d9368d3593c7094ff620cb0e9c1b6b8368f9704a7d01c52691d98dc6fd63a5d95d4fcc7131131b29cca76921609d4472945e4b10f7ededdfe57e11671d8cf2ee7067ac2ff97ff3)
(br 141
(pk 6 30 0x1f6e24c52bf4bbf86f54dbdf6ef0d8758e8bbf9ccbcbdb49ce3b5fb1dd45f61a828fb7a13ab1af8ee54e34c10cc4a8d7aa8c471f80adc6496d685)
(br 175
(pk 6 27 0x3f88e7d9e97a84e29d7647beb7701711f9cd7b5ceadb19376ca2661af6bf1fc4d6be8dc4075b3d1f4953685)
(br 165
(pk 2 1 0xa3bdc1)
(br 123
(br 156
(pk 7 23 0x578ec367faec6594be528378d3a95094af7f6701a56e71ff6f21c75c5947359545dce321ba147e5f07854ce199fe1391a6708543baf456a9fe28cac694a72c5b995e750762444daaa23db6f21cc32d7c8676b22cc3468cf467fdb0fc4bea199b)
(pk 9 30 0x3ac261ba86e2b5ea3ab88ee350d398c3076756d8dbfb9ca8c38508f4a3957f2d12eac31baea934b7e2bcb54b2ac74565db903651ebcd25f9169b0355b2acbc09396abfb8d948d31e17ac487f25cd686ec696bf1912dcbe84dc689773d29a9f489867f6b179c36a94abf128e892c89dc50c844ab7567dde857156df0cddafc4a35a8956c553993d5ba1e2f2d1ce2e43ea28695e7347db9d22b4e27721c55caad8bb6d2836ea2b13d5ab6ca844732ad20a999ac6886a7add7efafc97af1d9276da6abdeb096541a17d548db6ec691b0ad511c8d2f4352e7fc11d77121c56db1da5b596fab0c9165458a4692f3fe3b453ec96977d35d8b3a85eab5fa6a8b92c5634476be70947d9767056348d81a19b522aba8aa8718cf7c75749570eadafc04a8eaee673abe9154365b5e19caed8aa5e72da8f363adec11ab6de2c2bceff464522e555ec7fe3191fc7fa5e175117e413d8d2ae1a4d65c0d6b2695ff0eb6e8cff1167d8ede4a57a9f4c33f03edb994d45a2b3a48f43444c3c565bd17339d40f55950efab7ae73169ec12a4e8d7fa33fcc379a7))
(pk 9 32 0x1d51a6362f58ad55a1b5535d5934a96fe7fbcd7b5c03756fd45ceafe62d55e6bcaf69654dafd1a07b8b6e287516d19914a2d821c6adfcaab7295ce326953b995675850120e128c4abf416bb91fa9682ab3e866731edceca02a7610777ff29b5fa15866b539ad7a9867d3f15b46b5df49a45a2391a7533d89647b3523b56c94a0bc4751176e3b3fe23abb91ad2b134bbc5ccae6292351e853147f670ac4e24f0aaa9215d68e5c851ff7d72ddebde4af6eca3339651a2d295b675397182022b14171a32de59338947d753a48faf1d4b791e1b05cf0df4ab607b0b6d2e737f3df14e6b8e71b46ddcddd79aeb7b6c7be7f4286682d68399763b71397f7c37ebc92f16bc239295e333a5b6751935a6ed947fac632edad5b159a40f1fb09c86682736db2bcb0c4b92ebfd4a82a8aace22dfa2b761c551b46bf9cc9d868cf56bf156ad19af03db633b941611fb9c04fd4161398ad9eb6d7b195f8fce7c80cd4657cb8ad55fd5b116ddd0584416b15d7b999db65799652a851d))))))))
(br 123
(br 106
(br 152
(pk 6 27 0xb6bd991c79ec8f4272795dc3a2faeef0c61c9eab6b15ec7f878a8b68cef6379227251ad47e7484974c3f692e2deadae2d6ed18f0cc6655193daeabdaf2f1e8b8a5bdade655f8f0ce47ec3)
(br 161
(pk 9 27 0x23d7eb7612b8fdc7b281e5a9177d11ed52cb39be183a44258d1f951f4f7d0ec2079cc8f1dd121b652b96a55bd82523ff87f29beb596a3eed9cdf6429fd7be1c5549df534b94dc557b0b620a7fd8f562448503ca67fd62c0b414c0b172f61b5fc6b747d5ecaa90cf6e57238b1f6bc13bec16dd158bbc350543ca96ed20696a4f3b8fbe718cfe6577c69ffc14325ecbd8d99d7fdd887e31557b0dbec23171dd6e7fdadd7194a768fa90c125c2f735ed5b5fac47edb761c60baed680d824715c732a4c3d8eddeaf6d23c2d8b1227d5fb9cc59df5e28d7b135d1e3b3a23baaa5d22b7415fd125a88e7d2f7b6829637625843bf8b6a3ea92bc1231fc33164a11733f7d1757b171a7155a7357df9623e1dbb2b6d177efc696a16cee46b177b2f64cc1769696e556daf63389595f5babf6ba1eef1362cbdb4b91c56f0f644d74b36f69ae19ad4e44d0fab)
(br 143
(pk 6 23 0x1ba719ee0c52ca48d8976e8baf63b982ed18756713fcecbda9ac4c88e49e70b6fcdbea2594e5cd541723f2fc980ded2c856c58245e731898124189394bb747ebde5)
(pk 9 29 0xe884f89c98630c945fb0dea1c6fc9a99c3147263a3be26619643afb39c97bc2672fa3bb530e867c1d69044331d6ee7df1296a8913065f671e7615884eefbf877b0df60b6e82ee3295ea7d2cac5c4e726c6319624cfe7dda18fbcb2028e745e2874af7289136d821112a48078abd9c5fd62014fada2663d51f8d2496d295ea26e734986c72eca01cb792c8f0ff9314c32e78af5d524422d2aa92ff053384e089433b40171373ef9c5b85b57e2380ec15ea5f930e74bc3ae7392a1ec301222c6354e16bafdc445471562af61b13348772924e7267e6d7d04c3a092594e5c268d5ecdb7ea381efdf1292dc4a667588b453d73e8a72ea5071a5b55628787461f099ab1b84523dd86e63468fe8a1b9654aab5ecfa3f4b9d9aa57e3a2a16cdd887af316ce17bed52376995888e92e7187ea690bc94049f8092631c139cce1b1f9a5aa514b5150254a3089db9a55b5ef28da83aa5b9fefcc3ce8a2673decee13659706e733b2b652b93548ad651cc12078a93d5e19a2e595ee24da30d2dc4b71d151f89d5eb))))
(br 151
(br 112
(pk 8 20 0x46b5c4cce9247afcfb8b36f08cf044be2db68edd1b9aea306ed7139a56eaad3fca8c5b3ede712f663c5e5874b6fdb156b9a3134bb705bbcd8cef511711d026bf33ed8778a6c8f22e125853b4e31a851364e8c23afde5bd78ff9c9af467f6eebe51c838b0af91fe0d6d28eb6ef87fe8c823eb951f128e6a45014a30ebf8bb5f094e72c82711d6ea14966d5629aa8d7fde713f1fd1a252c9ad3fc3aef3a4ef94a2282c60ade3ea4d65c9abd7683bbc5824ffac55dc771872a9cda5def6ab5b8b0f8146373e6feb99)
(br 139
(pk 8 29 0x5f8f4b89f4afcb5c3609aae2c116572e2978c9631ed31714633f2fcc5eb874e68ca328d3ebc5f25c6b4be55a3d703697a339294fadd15b54e68f6da246e2b149c89496a3be93868b9bedb3984dcbee2d57f8bedb8a1d46a08d69fed558bb0edb0e895128d3f0fc3739ba2d05de77d470e88b17ea13e2c90efd1dfb699389c9f58b53a8d2e3f3b0365d9fe1981e529f4aaa38aa4b7d2cf6bbeb8acd78a8bac48bdea247d724f6d8751a82413b7a84f63260fbb6c63324793b1337dbad753a5f695)
(br 109
(pk 9 26 0xe925c70ce22b377b67f935e8294bd1dd235acec631b8a3c4a2feb8be7d0d85a932b23cce257f6e82b97a7147da7dc23cc13e86e69539feb1713b1e97c31d8c7c4740de4c5306e21d7ab7427963b4ba9dae7e36c22c6cec4daea3976b745dbe131257cbb7a86fc50f7a8669762d6ef2dbdbb9fe4d1ad73ea9c2b1b0ad9c7fc2c63b20c50af2c88cedd129fc4946f12c86e3a7d23dae14845f65c8b963ed387d6bb188fa70e8ecfc226dc53bed7b125fd4467d5ddeac6a76ba6a47a342b6fed22856bbecb0e9ea7e5f1dbc822efa29f4a52fb2c77c4b7a76d46fde87d30f10dc04eb916a97b1a6b9f8539623e9c9b5f23452a7da32c88fc23df04a74d5bf17323e89b91be1a88b3a471e8f2f0c7d22112ec77016f076ea397c6d4cfaac8d4b27864099aeb8efd8863328d57b896f588d13546a7496b67cd72786e96c3a18e423b3a44bd721cdf1bfde1d08d8ee9c4d26fa6c04a25831d87634f86b558d7706cdf3766f6c25a552252d75c296ef11f76c3ace06f5c9852dd4aa562e28d3fa3)
(br 103
(pk 8 23 0xc6bf6719f699cac68856e445af8be9e33bd211eabc68af9a5f6136df1e33a2aecdb36c8f637d26a568373f17c6706ebe7d9a5c49e7d11e7f172ecb15ab6a1ccd6c5c569765af2d8448defdcb63536c9e673481a225ddec4862e1b9c5b4e2ffc9a5ce5567d8ee561a917d7049625ecb87fab4e53be961d8d622b496ab89af143f8d6de1d416d0fd7cc3de0e8fdb76cd715df9177100a7f8bfaebdbf97ee4cb55bb9f4efdf92daebd3489562c26d991cf68373f4ba9cda9713378656137f86a23d15a0b97e244b73c623d225defe733eaf4373fce47e973b)
(pk 9 23 0x457a12ba6fd211dac430e072de1da8c5b36c35d5348d695a1b913a5157af56d1f65cec39f866af398dd9322c46d192ca39a8fd2e15ed390ac9896e615868af98728ebc1229f945a429a8f7ae128b30e690b69751a6a07546fe735f86ebd4bbd422fa4a3f83ae52e2f0e8c6aedadd46b7af467e27be4d4e626bb6e42d946375ebd52e6aed6ece27e12edf5cc97ed50678bbd1215c94bbd44c55779cd3c89de76e7c258898762cff8b80d34b89cfbf7cfa7fdaeb20b276be253762fdf80e3d5ad6750517c1e15d78ceff6b9d21aad47f96e16c61cc8ac22d76117bb8666db9abc3545dbe1151a2e5a9b7ed8661336fa362fbd123bed53d57c1bf12d52c7d3166fd194cfc6a486a8b91a56da2734a2cfd33ee6ddc6b42f3866bb93ed1a2935268b94ee77e6da6a16c8f4212d43515a2e51e0c346266cdb3be3)))))
(br 156
(br 174
(pk 7 18 0xc273c50958ce70de8d2a8e0398c4a5a44dbd50053f18f696eaeeae18c44b7c807095df3de245fd5357c8f2be9e3caf91ce2ce39c2e9e985aa7f02e4a2b2324a6ed5bd1cea3ed1f955212cfa9946a85ddf338ffdecb6b79723295396ab8d14db5dc7ffcb9ea208b8a8e8d7ab547e59ca35)
(br 112
(pk 7 25 0x1b6da725f0768d5dc7fe151958051ec168a1fa2c96d16e3ae5977389875772bbb8aa993d5c45bc7472cbbbfe7d6d2de8e2e2c3b02d2d856737a190af6888fb73fca377cb2c14e2fe59f014587bd3eb18ff9b76c4a605551d35dc093eb9f0871ed7a558a447d6dbdd7a7f0e9c97d46b52dc724a928adabd0fe2ef2df1354435)
(br 109
(pk 8 30 0x3298c6e7fc1bed837ef23c77579be65bbf77dab7348c6b265e23bdbb8a6dc225b2eb0ecda3b6b612ab19fe561dbe88963f21da8e9e0a51baaa76845be9a47dc2e27fbc9911eef132cc5c5f09bc9fec6fe130dc67cb2238f450a56311439fe4a7216bd5c4e4ff9fc3b1aadcefa2e12b89136936b1d2ad10a3725a344a386b2c6656918fd43a23f89f88f11a4a5bcf488e7d3fedb16c4425633881c9b8698377ede485272aa4edadb48db3e6d4128477f6d6bc1b38fe6d671d0ed2c253f13a3)
(br 84
(pk 7 26 0x16f762cca6d5e1b36a2aea8fa352799cb536fc9de1d0ddfe22fc51e6d93c8f0da8c35a89e5be3edb8a3553cbf910b76b544d465739f115b0e9b5bf44df23cb26d79fdf491f85732677fc55a88ad57ab67fe50ae3b22da4dbce32a9b7e7699c4ae27d0b68d8413f2c2fe793f3fc1b1facaf52163)
(pk 9 27 0x2ad712c8be0fc6cdbf1e5db16318fe4895e58146371af3898c37a95732794f3cabbb6f655193d36d25bb7c896d43508ff1ea3115b874df6a62e7915ced21610d56ea36598b47a794f39a1c3b1123cdf21c7ba88e6b547b8db78462b59fec5a4abcdd8fc19cdc49139422dcd9e91264de19fe1052de3d85bd48b0fb7d5a650f7e8cdb3b1fab8af4b6652ad734399546d2518ecaebb0666d94e44d46868afb7b6abc8739964ffd511e0b96476a32ecff5eb18e3b6449d86ecf4e923c45977378644aefc9e54745d46bd03d36478c90e8f4db1cc6cd27fabc8f5a8e2aeaee8a7d8ed4622c23df2d29eaa07f8a16ed3b56daa16b18c67e2faed4644b945f6d5dc3508db85ad5a361d88fa9177f8f2a319fdf2c874e551692d835e2692ed1ece22e3bdb445f909e24572a76c325bddd9d221d17e357967029e5cf86aaee3bfeab71b7e489b6360fd0edf1b7e4c63f0ddfe5bd1b52ff843b029cf8cb55791e73e22cb793cb2a88f6d4b068903fb706f6d1736aece4e7d1264b557049e4b2a345d12a896a77)))))
(br 161
(br 112
(pk 5 16 0x8f3a44a3b6338ed9bed60261a6dc69c6c4db672ddb7de0cf11d11cb777ed13)
(br 109
(pk 9 30 0x96efa1d5e2d654d41245f06b7116d52d718721d8f7443ede469a236b620b51e3a302d78f7e248d0f7f8d442d6bade1589769815aee90b0fae9e2de34feda8684a5a346bb833ba374b48f8b85aaa5e196e8beb88b12869d24a5b824af71a8aac34c5d3c7f23ec5cf85a5ba3c6a11e355a86efc312cd525b2faa2aeeab2ed1739f0ce0dbe08b6053271302990d66ce191e9b41216af0c258684ab527ed832ae6fb6d1a6ee17d0a5c4e935adb6588b23d0d7c356c374b9cdae6fb291c19254db02b5cdf45cddef26c75b6e422cc1b56dd0f15b6d0a3192877c412efc5aeefdd6b1cc4751d36973ad23cf486ec249cd7a7da1b4b5fc963a7d1f4e972ce32c48d3ae2b116ad9cc995133ab623c4494270ce11252d1325acf9a46a2ec7fc47b7429c52cc5b09be1a9fead2bb8e76e5543cb7a3b9f05a88db8b6ab42d3eb8273b17ada5b19c746d25db1b234d71f7d86350d05baef216b11c04a2f2e0b629715bce27614bfe0db7d6219d352d116cb4bed91a961d3f)
(pk 8 33 0xca321b0663df1fafdc6e1e240f67a5f26f2d958b550d6b16af652faa8d91e866b61b8aae63f913c64c090969cb3ec65a56f08bec5a5936e44b197d6e823f2c4b973164aa0ad490e5d954e6641b5ee286a39c5f5c3fd5a2b67052190a59c7603ed62cf86d686e73e5a33eb825da7e6b85b1dc34ef4d62426ace1b0b5dd9a4cbf9cc7686ac52e44ef6ba4b6a0a75a6b4e6c27fc4724ed6250c38acdfda3b7135e16fc025c4bd177d1af35724d498d686e7f0eb6c7677f1398b52d044cabd0d39c4a5d58330475d5e5f08cdb6991796a484fc764b00e2acda1a19748abefdbcbf6f83a1b478777b43c399bfdf376bcb743e9cb437dde4b6dd5abbaf62b6b671a6a73262ac8f193480f13170cb16af56f298e3465aad62d4bbc4bae6be10cc69c985f49b7f089164b934f)))
(br 101
(pk 8 24 0xa3898bde46d97c212e5cff110daeddeef9642adad5cb30df91433e691170f112d7c31bbe434637d958bd1552eee8b0ffe493b4fb32398fe66acbd971d30864752407931e49bef584cfd84ace652976c5b2c61a2e657b37ce19ab1a7db5c332e7fc77df44cd2e4da6330c323a77b92ff58fd2e4a35ada693fce47e7636c8574b19863218c9987dedd6aa2b2c7ed7128ec96ae58b58ecdf2b9863f4bd38a3935392c56e5)
(br 160
(pk 5 16 0xdb795ec6f5a5a52de77cd68efb99de8f2b8a9a59425e73fef5)
(br 152
(pk 7 14 0x79909e709977cbdeb8bc7616c30e476532b58ad8451f096f947e323637e2e169d950675d95e65c947692ef24ea39df11ca545d7e2aae44b6ec437efc8f5894abd8ecbf2b1fb298d17f5)
(pk 9 40 0x30c4a2c8ddd1bbbd157246e0698f69644d4c7b437178335724741d2230f2c2f6d1ff4b428efb02d5cd6fdbba8e5291e2a868fb15256e8e976cb6aa14028675bf7cbf6d35a25672ade30ef9108df80e90c515564b416afc2ddddbbb4ff21e3abd9d8323b03bac1d25114696953fdc68563348632d61bf8d65413d5b557aca590dd14767f97ec3238c60e8df0ec74a9fe6dd5bf9b7c66a9291efdf1fda46fdeaf7621debf6b61319622254673b1d71bc7976cb6abfb2a2f135ac596ef31b888a34b3ea1518c37b45e2236998abf5ef5cd62343a0baf4f5d6b1daab4c64f5c445967fc20e9294a85e705ad70961aab3bec3b5ce9a9a4b26161b886efa319b52cd731e1589a4631d3fc31bbfea7aeb1ff0e9a4c3bd0a9d83a7f3ea14a53fd97ce25970fbb6aee31e565a5cc32cb59ebaae2220e96af6855fb5cff718bc9814ed32f28b5c6d6bd63115ec337bb1659713fd7eae468f60b5c45255b7e47996cef8ff1a0b60a591ecdb1475abde6d86984052c78c3ef69a40f6535a6d8a2f058a55facc2bb36db55637185fef6bd1f6fad7358052518d866bcbb3df2490fb0cd5b6a98c6e5ec9ed711da5c4a4b3f))))))))
(br 117
(br 135
(br 156
(pk 8 21 0x3ecc92898bd7e1d094edaa7125166ecfb12b2c884c27aa138bde30f1c8d6aa8e2b42898552763b7717a980242e3b2c1a1bab65f199c454a6d524efe7e98c45c3bdc371d866261d456aea92bbb6dfab715b2b1cc3058b43abf6aed08e8601664fa76950d43317a2afdaa024309e2e1541d028b98c55fd0685fbb857548fc24e55a403aa11255c7b436be01f314d3ea2fd51d95e6e2593b524e24b7837b894b2ef63638e97df23c74af8648b2caaf619b545ea501a1562d76bdaad218bb1ffd52a66da1c6a90cc6e0684ee6f7012422f7c6d9321b0b54b6f7867ccad8bea219129df4f07bf6e0b00fb4461fb89bff45d7a78f2a344e35bea49e2dddea53baa3fa6dcbe7)
(pk 9 24 0xe22d0cdfd2e1bbf57e2af08b4326951d7b55a971dd88a85a0d29768612b2a93cc96486c619779ec19153d8667d2a9f6d76a93c028f7c86631b0e25432a57ff30f6f3c718622c76b98cbe528943629469f5152e4385058fd6ee3196ed7188b0343334933683b6226f311023ed0a5912866e292d90ced4a57a8ed2ec70dcfc22bf04f5464437a80ebd58ed0cc51270cbfbd4881bd55fbd56a13016acc27e19631fc4b8e4d43a7636fda3c30a77708be96e68a354dc7f6d1b319a69c26ad88b6a91e251e19cdee326d3f4a4f48efbeb55cb6238514dafe61496fd43ebf9d951da8087562c76bb744a77c765e6d9b619b701398ad71a8e8d1345d7b27fea288a65eada3f23d77ce09bbe1322cfbe3c336dcc2beee70d8212f0ea2895ea32373f4521bed2abd3556469c742895e61342c6a9c76bf19dfd14da1e9dafe73e03a2e85469930f390aa7f539cd2c2c7128ec3a4316356294691452f04cfec701ccf56133cdfd4e43225a8ecc60d36a2b9d1e3b52c81ef53))
(br 143
(pk 9 29 0x5ecbbd51a5fb93edaa6dc736935333d22cc229bec44fe3b06b96c34a983c5bcc2ed42da6ae5b11746618d93c56ca4f5858e1ec2edbd0f14a9ce52e6da3294db562368ec4b126d57a96956fd12b2d78db466d1de1f1933f9c7ae5f61128d222db68cb72d57986e5bab28ebbaf61a76c8f5ee2e2ad8a2704a3cb5b0b788d1ee98c55145174d5ee6ee538923d19c1a724a2daedd35c67fda337527236b6237f46661f50c6faab11f1230e74bd445ae269a987c60d3463b67cf40368d946c1a22cc4fe8a67672b17a86c942ab4a33e4786cc333a79fa1bc757821b5b051a53396b98d6265519309fa986458128c7db930dc4472957eca2b08672071d2e19b69ffccf70beb61ef94672737db5cdbab36eb652a9804666130f7c5e70f0dfa06f028c70156c6c95b54e973930c7875e128ccaf46a286d6412ed4539711ed0a47a9459b5bbed9bbb69311f3528dc4371284e1e35b850a2b1dac45abd45cef72ab2186d5b6705fa3ad8f7dfaddd7baa3f495b5cb63395b9f3d38b6a377461a3d77a9b451c4bf6bd4c1b29fb80d28ebdb62be8daa038e2fb994a5336f6b772be5caf63a5cbed72946c7f25dcb5c57ee3951b3f995)
(br 151
(br 109
(pk 8 24 0xdca769f51a14c11fa8cfbf0d1437295aafa48f47a634529f92f7a294a455b47aa43b57d1db54043aef46fa837f36d3d5b43a22ceb4efaf8dd11b711e8914d19d22b7ed398f04c864e92ec765bcd73ed191e430ce39b65f55a2eeec57fa2fd44335b1aa4cb991ab53dc6ae44691eb166ecce64862b40f56d8e63d1bf94ec711617a9fd271df35df43bf8e7e3efaa298efeef06453ae8cfa5cf492715a89a325ef47d55b9af0cee6ddd46fd1f93)
(br 112
(pk 8 30 0x2bc7e029a8c779bec1a63be97c33bb90a3ebec5ec2a38febf2f8bdde1d51d1b46434b92731f5682866b621ed08b3832fe7d6d1fa5fd46a909aedfb6fa5f3231e8cd79721b54ceddd8db4f7c568ff9fcfa9a90c5fda9719db682af62ff49fee518c8647405cc7df714547468054b9df724f7765d9ff0cd6c1db10cea977a8c44fdf63398857d3eddfea431f9276ab6a941d7b932ad3cf681a51ac389b55351aa43ac714a5db4fa3f0a42f6cefe516645b9ec9ea32ed1739b9f19de63ff9ead4043ffb75b076beac33930a3ffc522b44c8756f5c5e823b24ed50eedc5)
(pk 9 31 0x22422dfbee0dc2b416674b92e473d539bbfa85269282eee0b73015197667a45d5803bb8d9562b2ae2c8b9a44cf9768217be7860138dfae647a2ea315a8e078e68f4786675f14e36449b6e62b79b1d833cf3d6a87637566a80b9f1ce2edd1f8ddead9cd7a328d1ea38345f14ee65fab03c8f4d4aa49d3c53f19ca8c0688f76a2e293d634c5db9c6d2136d49ca7d511e83c1ad188bab1c88b47a0d6c39f51dba2bddb4e4fd5f0d7a33ef6c74d051dafdee7a8e8ad141feddb87fe646e38532e6d8cf462b5ba2a5c538b36df439edabb98f0a7d3396f7f0d7ef0d9654e723b638747d5bcef0b83a59b1164ff8757e529e905cef8a43dbe8e7bd85ea7f6ddbf6dad17f8b3a55dc63edc691ad68e7cede67d1ad291addb68b3e9db5b94b469703cf4bddea8d2ddeffa2935c4b651b38acbeddc166adf8a37f1d07bf2efa39f024bf9a291ab17e08b0f7a642ec03ccd598f471d90dbaddca3aee448f2d5eada5196aa39f9ea56bd2adcbdd2e63c10062ee927bf6bc31aed6ec58ad6eef72a8e75e82a88997c33fb7b)))
(pk 9 32 0x6b84a3f219e914b5fcd5b46bd447178b43a72da51c293cf71fbee646ecca8f88649555201b467be6dd1d840f62c32e66e9688e19720ca143781486c160ab67df28d2709399da63877e08e6567befd2f0c0f0cf990a33ba716ec8523b690a4a60549ebc77ed37617d4ad8470551cc672f53e1bd57d4649d8e078e811a3d79f58e3c3376d756cbec595e459b4096f16afa37d2069cb7e6a736d7c518756eeec786689786dd36f5a6f0c8f45c777d22b5788b8936ebb9921ec4a8b15b895e65f3e9867d2a33e8ece94bb77398be14c81ed50330b6e737bb7712d7b0865e69a9d261b557efd51edab3cd3c3c30b12d28e1586acfa1ade22d3e86ca96225f50a8751ebd9aac30ac1186e4c86b4cafdfa23a0987b59dfc41044765ad52b11865e52b69924ebf2fc762249ca542965622a23d58ffa797daa16cd485046ac5e47aaf5f969aa54569272968dfcd2e23f5ec50670dba330cfa5f52dcbdf3277bab697398531fd42b4343a9779895ee77c458cebe545bc2c10aed1f714c90c9efe3f0dddfce0b209301))))
(br 113
(br 139
(pk 8 24 0xa8fae50add6df377877cab8d0eb157745cdfd735e155b6516d18542afadaea0968ce58fac6ed3a85923afa96e6fdf87b6d45d6e7f86d7e851796582894bed6eff702ba7f34328c03b4fcda161a46c90825de2d65296287503f1ce956deed6ca6f93d2e1b6d1fb0c7d30d2c6b2d1fa1454e474da6d09bb557e3b2ca297c2fed77dbb22e2cda524b2b746169eb8e7e0ddf463b767df331ebc7d6387b2edc851da6d6192cb251c5251bb455f9b71c4a61c922afc8a7e6def0f6e454dff225a8c8c1)
(br 161
(pk 6 21 0x6bf9c545c9e6b9521514d35e44dec2aff2171c2b8b7397b75215ad2fe66e9ad67064b6b63ab5dcdfc337e79b7c2d823eb90113)
(br 135
(pk 9 30 0xeaf3738a9ac04f98898f1c2dda24e971e92f1697cfb620aeb37cce3db8d766b5f9d493bbe15853cc372b34af62d6337d8b0d9f50a75057ccf35281ada227dc71d4663766f81addceb563fe3af99786eda5b4fa792f0ad597cefab68516866a67d7faa6b798558e2fdac58bb62c1a79e3e7057cf5c0dfcb9c86b7357bd5b0aa1c56a145e1b672634b8cbebf1e19e7e5ae04618fe2bcf142a76aef453fe2d31a14c7751f7ce6d3aeb3e9d9b58e79eb3ce5d7b18fb62e6bbf0598f0a63834da523fd6c61ba8b4069c150bce7ac4fda57915b9f6f53a95be30ecb475bf08b8a451b7f03437016aa598eda7e739cec721a28fc360699c04df85661b1eb4843a46ff91ecc373a7adb06c8af4632d45ef0479c9e90b543642e39da896efafd7673ac8c6c722910cc6e6d0346efcd14b24f023b5779d8bb1a91167df9428fcdf5ecd2f330cad6ead80af9add608c193dd68a01a1dafc175739e5be1e19ec43224f79b5ca53eac52f941d6f6f70e88bbd0d70e2a6b2b4297b6f9df5e2bcbd2c7df77c77df4637d81d693ecef9767d1b076ad1874efe068086e3f9d)
(br 137
(pk 2 2 0xbb1397)
(br 171
(pk 8 26 0x1b6bd9930c4bac75d828251b2d9d156d89a57b1d95865cdee77b1857cc86df9638e25d38cb0af65aad9f7c9e973985aea690efdcdd99de649f5856098ed73986dc682df35f9dfc057a3f130e63ec63734f010eef66df7ac4c7a757a298297ee66432e1c4d7c4fab1cf8d3a5a39ba9a46de15ec4cd2a7ca672c75cdf35d2e2f5f8ec64fb258a91e7ff3f21377b05456b21c7e826bc237)
(pk 9 29 0x2a7496ab12ff6d7b294443b8a3a0dafa14df2ec798a7df63b55ea2f62d0ab737c3704ab61b2b1d1f0d5ece6bf416edbb97edf3d59dba4b07b2ad69731e1a39f596446088e851d2f94cfb750444475fb0cf28606af7cc2f86d56bf318bd764377eb8bf0ebc94a431f88e73ac1d2a79d881aab515aecaea2ff5a14e66f986c71fb55040d17b2bbe7d0bd2e77d7e63eb3fcfa4c6b4d7e63fb7cf3869a4fa7747f6193c2dc581a6bc27d3043c30cdcd5e73a0bf498c939d52efe5297c19f67a8a3efc1279df03585bb338bfaeca156b930bf4b417f2f3efb84788d28cf98746e17b33e622d735b77c71db2afcc1be9e6eaef37c5efcc3d91653ab5c76ef3cdcbd57e2ff71fca5847f4e021ee3ad62a6f976d756caf0ea790cc33386669121b121b5a5fd44ba7b913f1c97f22edf5fc371874e33e11fb2ce89d3abecbb22afce709a5e6f29702a723b30f59fe6957bf80b9daaef588888ef5731ad614beb8efbe93a16eb3be5ebd0dd8e3f25))))))
(br 133
(pk 8 31 0xdf6b2d4786ad8a48b957f4bea31458eab4635da6b5e6f8ffadbf9c73d24a8d1556b3d7156ca6e36b853df960cd97b64355c4ff713c53e2e4752f93fc98b17b5b6bdcc5f930f08e3467e4951b89863faedbbab6048eeab3928f16f2f75b8fcbe547f1d4df434c351bea356e7f96af56d970d1020abf90cc32a88ec2496d4f3f6bcefb13fdee611b8a756852be1d6b15e5db59ad4358b617f4bfa9140956bbc04c372793f21a27a9d1986f59c1bb2dac7d9f5fce5deab55e61b8808fc8b1150a92d60b1f80a5c1b0f8556b895dd7871357f62c539763af5eae23f39016d32e8d0dbd984db7f035e4beaf435d11fa8cffaf4e429bfd5a27f13e8e586560ee5)
(br 135
(br 101
(pk 8 24 0xe24c8603bf898bd8e2ec12ed45da7a411317bbe7e8e8a50140489ebcd0f58862ef5b0c6b43cb10c7315fd6591642f17926b16b894265217e385e3a75259e91db77bd9415f90b1760471266330c4af76bbcc2a4b058091ed74d54c65f630c670beaa4167d93159be7fda110bb23c4514d4ff1485130ecb8647ba58bce3048aa245532187443f76db8492d9df2ed959626fa33b58da5659362c3a7b9cf774b89aa999074dab774d4076dee2ef30cac33ab)
(br 206
(pk 7 21 0x7979a198b15c37f33ec1615a5e14eb2613b702eb67935bc9172f0f0f549eade0875eece79c27e8ce34c37449e80edbd626d5eabf318ac3ad7321662f5e07628ce8621eb58b5cc6a8e50cbcf1c434b12c0d42b5ac4a6328a138badcaaaf751ff0a6aa48f20b0d563d2631491ea53a817e7b432756d0eb5bccdf0344d8b19ff4049b521d5145f2ab5781)
(br 105
(pk 6 25 0x78f8abb12ee22cdf157a8fc7b4693d0eaad82a89141a1fa9461e39c50c21ac3b18672c554eb294027643209fa6a6187562cbda0de5dae31c76f7179cd7a61eb0586fe67d)
(pk 9 29 0x19cf7035ad4756c9b55eaaf196779b1c05470a582c6b701ad75e295be2b01782f54f46bdb77d567d1d9f907ff12ca7b78a651d9c56ab798c7627ddadd0fc4cc63a6d8cd5a1768badc8705566fac4553b236bc1b8eb56287df79a14ef8c63badb4fb3e8ef997f229ee4f2c0e996c0d7f3162b3e8cf9b682dbb8fc37eec3549f9cd174533809d7215fcc9f486d56d36d58057bb2f088241673f45caed51db5cfe7d0fc748636f17ac7fda30da91a25d8c3db6f81d32d6af3d89bdff4c598b26c71fa4c1e8a3a8114c33c2017d1f67e3f81fac30f0bcc2c37c0ed28eadb3d03d56f705de1320781b8b21bf55ed65409cd4871561531d8a67e10dff5b39c58b156b01059f49677c7e459dd8678a0901a7706e5df9917e337c9e9dd9ec32672b30c45d4a5ed64ab576f37101ac31df2b65ed9b68b8a98bbd99d96f317be0ffcea279917327533aa20149eb2f5488b916f3578a94c67f45d9146e3db08acfe45cb63986fd227e976060f900ff33eb7705895eac2da851f9f64397))))
(br 139
(pk 8 30 0x82bd390e94a3df7788e0e92eef51f51456c323d82e36ebccc147b5e9878eb131b5d2e27a6af204809b6bc327944acf4c5a99c46ecfa618d12d5adc8e65c4f26578ddf99f465bbe7a19437f4af2bcc32f8668bb9253bc2b8226dbc35c58af7226da976f8e245bcf6c23db4561981ea386b044f28c3dd18c53db711cd784f29868a43b69be1379b77bc4bae5427931aedbd4dc3ab6bf5ef6d0cbd1f43216a69671155e7ae1afb48fca1d7ea0894c8c6821d026bcdadd98ec9c17a793298cbb626156fbe9fab51cc71b7c4fbefc326eef660b5ba31eac782d74521a2e97132987bfe67e2f652a8c7728cf6b1ca851375)
(pk 9 29 0xfa721d452f8660837d686a34533f237089aedb7dfa7ed7b298626f5dbc510dce651c1479d39651c3447be88b6c3f675eab643453ccf563973cce921a2b6dbbee4b87d723f53434868a19b5f96132c998621a9751f9947ad14cb72b10cfe64c6edf49cf1c22c66db29bf88f3f4c3af2bd9caf6599cefbf997e55b5a86881262f6cdb7fc5339fa44f22c3214ed9ffffc47db90cdf2bc6614e5137a8ffccb743725ff5ee3f51b28399ef6c8f113a4377be58ce4db7861826bfcf5cc736d847df149ad2d55e47a2f4627964330ccfde2bdadde02551e197d8fe6391fa5ca56db1c29be92faf8b2f9903453f736f2b56c9731b6d5b1fb1de5ad3c33850d14e348661b2859e60de3447bfbf4d6b6d9482ce2277c5243451fe5d847fa31fe1abd359324e198e953169aa5dbb97dfad629d78750d468652eaff313017adec14f2c16e8ca9fcc3338542a73261532193f579ffcc35fcc6df9261fa9bf48705b29530ca3af3eb18a67f0cd7af23ac25ebc88ec770e7f33987057bda36dbbb2f91327b87579556ef56d75))))))))))
(br 106
(br 171
(br 226
(br 123
(pk 8 24 0x1e5dd836165a25467ebfbc552ed56bb8b9e8e0ad1d568dc3fd1cce7633b6af1eab0951582bca6afcce16bf9ebba4b2fc37c205c91f9865dc504c8c2c1556374d025e4ae730d8b4d4d1fdc7fc770f0ec174e6bafddd9ea969a90a1ee944a3c353a6623a489a3e8913863c67bb2aa555b2ab43c7e9e0dcb7f71906e5509b8d85160bb23ffce0dcee60a7d8edbad951cc6e2bf5791cfa5475381b1203633e55b349f94ca7f134bafc4bf7cb)
(pk 9 27 0xa38738fe503ccb6647e2be9338afcedb31ee1c5769328cc34c2c547e97ca82eeebc8396be07aad035331f98f7d2db0dd2e5515659a486e1ccf3a65bf827969e0599012ab40d43d6ef733b9c69c59d92234dd86e256a90c1d826a9f9c78ec457fd415eac741f2a5c2c4d965732d95af662bd59040b19ca31f324bbd676686565c55375055981e2d895790e32a3955e69990c8fce95dce49f7f255a75c38198d855cfbb7ba668922f8f1dd96a495de4d2ad8a2ab2ce6a74121cc13b22762af90f2624dba244c9e7317f6728372ff389c4b194a93de535071bf4c5f13b3726d581664839dd380919f9da677e5578017b9d6b9c4e9989f7abe3e6951c47c2c544c05b35524f6a419eef6c0d2bc8f95c27ca32d48afb692be6c944d363d5669fe8fee74cccba657799d11f8a92737b84e9990cadfa91fa0a05e3bc8995c2766ab0c79ff8faacd22fc932459d9a77))
(br 234
(br 60
(pk 7 19 0x65d9b879ae704fe673c95054e9e3cf356b55ce3f32eac9e574f8f29f2d2cdea83bc78fcfee282d54b8361c3c3b71b93cc859f7a7ebc19ab5fa7eaad4ebfe7e8bdf6ee4e8cd784f8dc1e779693c2e1ebf1bd04fec28fb057e9a65a07b9c9a65c476ab4eaf8bee2194fa8e9d7e95017f55feb)
(pk 9 26 0x7bb526769b9c361cb36a49ee74f966aa3998f4e86c39684c274334c9dcb27ca84fc1da6d72ad384398f51d3e6443afdc62d1d91e65b578ca742773aad7c17d3a63dc7a6bf7e93e9a32309504b9d8d4e7fce3d57ac0b6fcaee715745ea7f598bc4fbc2f47f8a5cef0dc5ec643d1f715fa182fb1f79fc16cb3b389ff82058fb262a3fe9f3184ff5ce3a0b4cb36ad2fb55e6924f156ccc4e65cb17d94cb97829941231a1e8fb550771c720e5fe73d4c8c71b8670acce3c3b195f389693c2ce718c666fe89f51da6577be41dde1b69ba20bd384fb2cfe0ba669a5729b8e8eced5bac6479c7b8ebda2415990c4fc7c3715c9fd66b2d13e76e2168998d5663cbc6bad84d7c694389c138982f1cd613ce863db27f27b18ab041b935982e7ff9c1399795fac72b9b91f16bcf295dc2c0f5f1ccbe641bd5498f60a973fa4aac6331e7baae3e9f1957fa502c084e8e47ebc2fb1b1d5e4f9531c376599a741d15ee72d27d05e60b13154bb1a495f59a631ceb8c0919cb0af9436d605e75ee32895580877f4f7013a6d6cdc65aeaba7b7))
(br 175
(pk 0 0 0x0)
(br 218
(br 52
(pk 7 16 0x47ead1444b0b1d9e53f34a39b39554cb6e5783c734f2681a55b472f8cc544fb5c5a8a2ae2455f47cc88397dbbeef3ce6b73197bacc2d96198b40f7993caab715fd4e8ae23d7b8581e4f32953dd3e7c33fce90787890a3d38f1b5c370d97adaee455b86fdd22f78948a8f4eb5f5912e7c09d3)
(br 60
(pk 7 22 0x6561168b3b7bf04e8bb26904ece2289cec924d96fd51c09f6e749b3315b02ebf274de67aafc7f1f3768297139ab7185cc4e2f04e5af703c333ab327858175e09ca89647f29955670e6561c5e2c38bc75513657e3781a9a4f13e25aa3bc7a5bed88142e1d8c9cd47f707be23df9f62a3b7ab561e9f04e09e49fde647d3e4f79578a23092eddc3a5d04fe0697d5e4f79d69de7)
(pk 9 30 0x1d1203c27e300fbfcdc7d9455ef8892fd1f1f92dac6c1e025f157efdbabc892cefc5149b81a8df18cea8db47f29bcb7225343a4f17eff6c8142882454648f5870776441d3ed6c3aa47ed166ef24f01579a4e6a38ab75dd8a2d909fbfb7438e3bfab197b45adb2cdd214d51cb3178557c9b96a726ebf57155b5cecd50c8589fe8a34b7e8fa8e71a5a1e71c9b90f3b1bdc43a65d738e6e66fc38121d902fe8694bf2fedc2db30bc0e09daefe17933d4fe99b589b89c791ebf1d5385f84c2198f9fcbf26378edc5fb0f08f9bf78968fb5c1683add2e99b1eabc56749d41cca1b21ddda7502b0837d724de9c76fd3f4fd03a0e27de613786f87e9847e0e999df66ed9011291e1d05dae06b76dcd961d677d79b73a6105af927f79c38f69f79dab5b2d9ba5c3682a6e04f3acb04e5a26b72524e1fc4e9d2f31ef445797c1cd61d91c7e2d47d2c83b4cdb13df8bff7e21288e26f717a24366be5710fe3ebf4f82759899677e5f97b0b4e1e3296b6eaf1df1fd6d92dd7ce3fde70ed1f1447f288f16e96b383b5c6f66e47e29cf98d2d7b2d3e87bf42c3817e3897ee98d3c146c61ca5447d66e1de72a4af8f31f9d55)))
(pk 9 27 0x266c25b80ed73196e3a01d0c37c1dc60eb080e7493c87b4477ac3b3f59806b089cae0b03c9e3f59a1ebe1927ca8fd37c51866a3e4fa0e47dcdee60a748decdc5e6343efd333373b26d1c45e36cf92697c27a8abc47c0d138d62734abe249fca2f93a1d1bcc7ebe730505a8eca9a5f0dcd28b661909c05337b95d5eb351ca985255e8926c7cfe2ab7fd24a78738f81e928793de465b45a7c54fed74cd174fbcb595123fa7c5283847f8647ddf3f5add1f5711788feb3d69ea763f13f662891f3b876b3d713f0f3bc9a6f8a611d03bce8a73d7812f1e28868a1dd255a54e898f4f52150ca7dac7e0be58bed3193f8755143c33348cf3303caeadb9c8fdb90e3f02ecc37c532d3b56652a4f11f558ef58fd960decc3a4f4f8336e5140a6980e05e24657e748de83b52d7a7)))))
(br 143
(br 125
(pk 8 31 0x2fd66ffcb20b91e06bd4fa57bfbca68883654d73a5bc2b247f3b8738b4f865b4fabc0d4d013ea4990ab7265fa7e4e8cd384b738e1ff5afd24658e3f8a24e8d6b6a86c49674dfd7d206e969f34a669d2d58f852e09391856cb589476e357be9986ed50ccff2dd1e96fa7a918bb7db01cd48d90e47c51fd8c3ea690ff0f08653e13f842e05c33f0c76db2a62f1c32924798f0cdcf8b7b98243cc6920796f5f9335488a497cfad4afcd9af794d390254e9d4cc5e3f5989bbf282adceac28898c76fd0db371ec871dd8b3f8396732c75fa5eccfd265f4d6579f3)
(pk 8 30 0x7195dad9e896e5140f03472655b2a8b5c56e02f5b3f94b704ff1dd6ece9732f530e51fa9c4b720f0f285691e91e7f8fd4e726754c96503caedddaaf77a8fcff1d9ca9d2e5bc123fecab51a786fc23d5e6a7c5f023f85a5572caad9cc0432ae193f35e990d2ea759bd5ef5e1957a79349b1c8d0948a3fc112f138c290ab7b4c25656b2d1fd8c2a99729f35a184a7ea74b8e7d4afc759899505bacce1c736fc9bdd8fe47b93f4c2b245e024b5faad5ef233e65998b6516b35bbc6b721c4fa4b8a290e21f089a5d06fc9eaf15999ee71d6cf44df49fe0257834925a3207ab65555a2adc549ffa3f8852bea79a0a25d58ca0e4f05d148a5abf716394e7e979d))
(br 157
(br 156
(pk 7 23 0x79634bb55552d6c155131e7d18f63d5939cc6f5e30b3adc8ce544b35b381a7dca6a97d85af399c743546efef54b9f4ef914fbe1b1c0dc871dd3e896998c0b6d837557199b9695b078ee05db8b23a5bfbf3994a90c23796569fe9957d8f246bf37e197ab527f63b59ac8c47a7e692447a7d34475fb4c7b7146b1d214bc5)
(br 181
(pk 8 25 0x2b6437b8a4872fdae4d23f5def1635ea75a49cd7e72197e4397daef74513c7c8de1cd7f0c13bd4465a7accce7d53d6141397816d6bf21876ccfa77e2cb37f150b48d1d07565552117bbf83a7fe211b33378f852ef88d3272ab719ff7beb8cead88db217bee5b0da6a35e49e89ca31a6647f9f588731e3bb7f6b16a1ee264d796285eeed5b6b6ea667771af29a7d0f7f5516fcca657bbd75d1f1a2ddcb56b359ddd1db65bea4e1ccdf844a86754e2f5998ced76a5c38deddd15c6f2c596bce19233ba7c0dd8badbc90e21cf711f380b39f607956b99b46ace73edaae1f64da2c655a237b80b1e3ec9f2a73df93ce702ccbc8ad1ad23278aa1e63eed120cc5c72ff4c852ac8ff4ca5fb2c7d8f34b711d3c9)
(pk 8 23 0x5f3bb4389fb31ad0e8f35e665966e892d524bf196716a05bdceedac733d83c541b13aac7ee3477b9270daadac54275a876a6512f2da9a53e60a5ae504ebe27d0f2ca151272bf55cd16673ad4c7a7cfa5b0f345a652d4ab8d56852326fe864469b3a26919948d17acc7e7d5f9910f35568fa7cc15342c3911992a27c8e27d1a8fafc169de215292fcddb297c32fa851556dfa293f88df0d665baa425c46653eab4331f0cfba15124bd5b297dfa7ea6bcb8b9cc7ac7310f99a3e9f21be1bf4ff6659bdce7d65f71a5dfa024f6511969ac7f32559c31846c5f3a7c63d9dc6f708c511dc1e5fd5a24eee75949a85fd3bb62edc4f952fc91d45)))
(br 185
(pk 8 24 0x2dac37923f6ba668d5fbf4be2936c1655f315de257995ee43f5715e9d0a219ca7924a8d7242b8e39f97f10bce4c078f27fb645321df2855fc36af39231962ce99b8467dbf1cdb7ce079cfee777e423a6e179b671aa918c9b70af77f15444931f8a1903dde2f157b9050f3c8eb55fc8fd5ad705c8f5f8dc7793357b5dc9b66f6af3afd1a5715d614897e504d99394f212c93f1fc3b394532675fb28fd3c2f15260ef6c337f4e9f)
(br 206
(br 87
(pk 9 36 0x522cc2d1f7b8538b12e153e3947da6bf63f90e66af81612d9817e45e0de15fa5f7c3671673408ae4db37b91e07996f289f4f01e4490e2212ecf5cb79c7332671f3d6153e47b297de44e15f593c0f558bd1a8fb4dae867977c45ba23a1499a580e19f517a8292874b35bc058b2fe34c5f765f19c4fb94ccb222325fadf1f04eb3f865fe99e44fc4a151e6b59abb1c86fd11f949e5a0253d88e4b6a86e43b36b79bf3393c8f69f98a3d9b2b1cae54339fe2b4b305966ef997ba34b32d0ee678f965aa8cfb587fd5bce9f27b297c55b47777a6fd21b1de75e9238c3be3b5c7b24ccc0d149eeb504a3e2557bc874bea3bf535fc7f2ff1e9cf309c07f3b295d5b47c923a9a6ba7c93fa49bf10ebf7aa8e5773acc5533327653055539d9cb44fd5930b731e8de73fd662d8fa149eeec8fa489c7659a342c54fe25e397c2dd331c9bf470e257b85be1a66853face6c5)
(pk 8 30 0x4f8a6cc0f2ccb5ef4713fac058e5f1aa4174f89456b1cbef7324f7e89f0dcf2445ac72fe52bc9f2a12abaa95f3a5b894be038b5afa606f5571b16320ed544a32db15a0799ca263d3ec70948d56e45515b672b7957eeec0f7ba7c8f6bb1d8b0b1fd953a2713e57a7095668f9fd8e574cc990a7a43717bc8e385148ca58b4e32627e3e8382eab09c3acb244f84e27cc9dc57925fd55eeab152b84fe613cfd2afe7286352cdd54f75788b5c372cd1f7c323c076be511a742732ab967c3bf51a962ae2c9f47c076bbd404165f70ed962fdd1a5735afd09c464a2aa18ab8e2bf98f6f2927989fb316931dcc7f38f8625348edfac735a4f44aa9e64a66145fc540f0376b1290ed54b278ec0973acd3e269d0edaec771bf4448f338171f13f974cd3dd3bb13c54d))
(pk 7 28 0x6b18fd33ecdb7212d90d0f3393bfa5793f4e33af97f66a0a46ad97cfaf2792643b1c8672591f8e63e7344a08f36be5571691f0b3dd5e4f1f89b1ce67989aba179cd37f23e19c8c52d7660e9689fe3c7e47c7f04ca4c2a1deb4172168c61d6bd99c39f899cf769f13e59d7a3e222a2ca0996389fca12f38bf4ffbc51fc547ed39d554d))))))
(br 98
(br 111
(br 100
(pk 8 21 0x2a213236b7344a757a3f4901a9e6b5447e13ffd12db2b248fceef30049ed09e058b1fa9ce55c2b7ff965f887acfaffd515771fb6e11fd6626c29b658b357da3b9cfc50ad3ae30165bcc4afa403b7dcf86359bb33f9270a5e14fb15a49fa45d90df406a79df51309af969721a93a747b12fb9af68966bc2f98ce1d7d2526b44d77074fc3f0136f699c869e7bc94aeeb24c56d96bf1fbe9254ba9babb93d846bee98f13dabd8a0126887551448acc235776159dc448139fb847b621b77e9229f88fb389d77fff87)
(br 103
(pk 8 26 0x9a53b90c2f7dbae6be231915a19ab61dc4b65df79ddd5a22d0f02d8ce1d662a5cb6dddb4ae10b6d5b55af343cc65bc3501d1c776688e8bb450687721f1489661dc07de8784b1499568ae034e8fcee198f6326b018ca82b2a77bd0f6d89e9d6713c2c322b6b015980dbbb876dc20d87133be32bf49cb068af40df1e04c50eee7e24344e3268aaf2c8ac06ed53fef33764d6f0869347e43ffa9ce596826b3b8896424e4d04e4fa59111d208770de91218771874ee036b7ba00dffb5cee8adb56c769e1597ebebd4b91f824f36fff034655e160efc679b870346576891169205e1578af967bd480268af5f5a454117feb78c5e18e99c0b3201610320924d2e1d945699c350878f2c5f4567a9d39058fcfa10bff7695f5a2a4ce5ab774bab7b6df)
(pk 9 26 0x38d7cce5f8ee56d12ca9b1d493398c93c3a66f705e10e36773d3411ae253c89cb1c3858adda15abb0161ffa99538f623a3e7226ca4f494e96a99ab8bc31b54505f63ef40bddd4914fcc2574cd0a4b0186bbb9ee923f7a8997ca8c1cb1961786c7fb8ff8756c776f0c3bd7724ce9859c6730c95f80cf712c58bfa61a2e640ac67fd5ef8ec86048cf5a989c2cb205352cb11261d96c79ff2bf7919fddc345ccbff3116f4c7bbde6a8b8218735c4a3ff49e6067b8d44134a8ebedf00d2b7b48ff0e162f95b70e921622f595c77c5ddcbc31301accd4a6c458f0ce40d132bacead1cd9f4c0cabacf6a74df3e88ab6670ef84778c825723e570d1cb258bf47396134f877d3c665d770eece71b1985655b5a8441dd0d1299ecc457a37d4fb578670f9659013bb97b04da71ebacc7b2ad9b3396b146dd495b412776af0ce59644d998f33ffe275a98b8428f1f0b398eeddc25b7aacd36696581a3eb3d05224c78e6adbe94ea8299cd12a4998df347b4a39f1dc16645aab75dd764499670f4147733aec5d99d786ddc069e040b2b7b4e5acceddc434cb2c7f3a44a796aa8bdebc6b89034fa61672b)))
(br 141
(pk 9 29 0x1f8099d664c64366937d048655b9539972e24957f6508efc16f739dfc4a8d850c951c9a72c15b3021d30a32e619923ff13ddce7fc70f4bfb8adc4767abd3486607fd27d07b021d2cb54fae207866937e1ceadcea3b55c4eb50c19912e69c72157f826519971cf66e367a07a09cdc42c32021b15af43355a5cbc7f361ce09059f436a72ccfd047fef4920f13933950569532bf3988ebc11e6d7a2f017b8f7e70b1fafd2ea713da5788cdb2a0b2f9a594565544f906648a91ea5d4e690cc4c73e47e02cacb4f2cc92e3f2970da0e986405ac868d136d279cdc63f4bbc8e62b25abc652edd44b2a9e4ab9663981e558cfa4abc1b670e8ef42af6cefcbfc72179cf72ff1179cefa1577fd24b32e5cbf392599c56df1b7c4555df371f53c3d86e9c1e1ba55bced5a6dd4939af58e4b7a9f49ee3acb23190d6a4593186cbf58c6ce17b7dc6f221ac647a546f8a5cbf9669b7918ceb7dd9eb3717966df713927a18c671addbbacfabbbff671dda639bece76f81bd6f11cddb8debff2b3bdff1cce21d65bbdbb8eece3be4bff37cac89de0baf45ecb393eeaa43639ecdc5af5c2b24c2e39303)
(br 156
(pk 8 30 0x15471e2a45178c616c7153ffce45ef5eb680999b2bd3d5b23e4647f2867551a21a96a079fead98f578122bee3393c16bb39b882c5ec599d6eaaa3bff2ee6c04b51a2f7e709e2bced7a900fdb56fbb37d7a1163c5d956d77af13ceeca7febd01778fc8e482d015dab6693fcc7d44436a55dd5e3b93d392fab67f98f7d6aa396059a903a64911f911f65a5cfedb230d12ed15a6cb3ff3617a77452ecaa7fb3f96a78c15672b1551f19cb47e2a95156a2c2bb8fca9a35ed51bb0791456f42b511eeaa8f9a433776b737be092b092aa5a1615179a4e5516bd013208b028d23d21b2f8c19e5b179c7a4bbb3feffc471f8c3b8c326891eb54d3b71208d5bcb1b1b5bb9579c5ed7951fb2cdd8adc6896557)
(br 120
(pk 5 15 0xaa06a7b5bdc460206ef6ebc99c7b1dcdb5dd6ee3)
(br 101
(pk 8 32 0x259ae6fa1e86a14fa26fe3fc690cd277912975e9697acfbe3da1e7d5f8556763190146af42bc26992136ec923fb3d0313e23bb3feb258cb8734f90e3ac4c0d1a6ec8f40d5e90d850a5e0fe5a071493aa77b89270e39ffa749d2aef4524e10a99da18e4a292c561b448e793ad8e324a18c0d5c73cb0d656ab6d9cc4c7b5775f8bdd6ffd5dc7b6737c0caa57ab976e5949213db363f1ac063a2b449ac6ce725790a995795d96ca9b1fcb8777feda723f4b894447b37e9c49e70b)
(pk 8 27 0x4963c272ada74aa3e3a3f8d659a3f36926fe13fcc2fe263a19ad8940c2a03cb2bbd7899bfdac4db6230cb3a6dcc1d6dab8c23f9b3591d58461fcd8107f15135f9cb08373606e362c7f612f81abf4d91836f78f846772764936e63a570108ead960f2bc8faadff967a5dce4fe591f8a81e15af9b49bb16232052baa9a94eaec31aa9c8aa54c30a1fd99da557f76aeebd1fd8f2148c1567d60a9fe4b7cd6afce339786d123f5598e540447348046647e34c7999ef85266dad4e26199713654474cc566fb5aadfc1b5598d8e5d96f4cc4dce93c63fb9b2cae9dda6d1ec0d6dadcd21999d1f2bb8d5dc979467738a95c46da6344abd14165df9))))))
(br 74
(br 210
(br 202
(pk 6 23 0x388f7d9b82d0a2511acc0332b3738e8f7c4a4b39b3705a149f5f2ba3ed521bc7805452ed96a7)
(br 141
(pk 7 26 0x3fb89670f01dc7de76a15fa57e830a0dd9c173e97caec58060459afcf685f71fdbe4da1982e54b966970b03b2457ca4ce34e7189c01935791837179f4652e3d98f2109d39de18d92cb2827fcb)
(pk 9 29 0x13a118180699b3b1c33f198c541645845fb8ff5e5757738f2c8fdf847f0b2d9ecc618f9fd6683eb93aca862a86e578195dae7f3bead96aeee2434effe46b05c3ae3df5f9273e84e27c4feb97a748d0b3bb92178f6ce27e665f7189f8f86524e755f7065eeabea59a18e64cae610b4ca662a159317819944d251a573761bf10550188f4b53e2a957a9ccdf0bebb99bf1322b11cadd45c625cebf8e9c38062b8416272e156779fd55c52d8ebf135774e8d8f6e713e0b1ec4cc6dd89f97252fce7017fe90a254dc9ed770e88e1766ecaee4604fe4ff121492056f18ea232c4b7f0ea3e973ea8f5dc40aff96f0a2c8f63b2717e8b9770ef79ce5e25114ffde4b3fe65afc0c9f2ff08ffc1c4f85c3a0be322bbd5c2cc29842cef8a4f8a91407897f4dcbfe890afa3d4f5c2b223a497f1f6389458cf13d78c530711f8a4527f09c79665be97fc44a2d5c54f0cc22a034cd5ee296779bb27f3d18c344c9146cfb9b0e5fa5c4fbf9289f65738eaa8370bc742f6ecf601727d24549625a8b745070eaa83b84bb2a2f888e23db82a7)))
(br 202
(pk 8 30 0x5ff74f89f6faad5e3feb8dcb20eb9a7d9ef3809ce163faec0b8a73c7cc91f27e248f8bd34a75b7e010e7da3a64ddab817aa7b804676e51b79d5685468d747ecdccfa5918dfd14b3d55fcd8170eb55333f0fe65a61bb5caf3a136f72d2edaecacf5c62f5f8278f82c734d814e99c2613981823e279d0843a9b274b5aa57155f8bc33876c91669f4490e0299aad4e95d955e73bfb0b4c8e6b95dceca5f0191e9d720c9fcffdcf38429d26e24325f016778f1fd7647c67549dc2595ff1308fe9c462b80f36eb778951a732bf39af8a8e7103650ae982caf81b91ce320f39caf7289732cf282c3ff3eb6dab4039259919667e3f8fe9cca1ff388d25c5c79eae37fe65fb29c9654e4f8fd3ac2197fcb)
(br 94
(pk 8 19 0x47cc67272633231c14f89937560232a7ca97f2e4dbf8cf24c24323ec62f4b9fc4c0c019958c060882947c2d74375438ff1ea8b5233364fa6ad4c9bb87016c864ce144772956b9abc0be050be1bce35f9c4cef631f9072a8ebf099fdcf9882e4d5c2d720a18947e973fafc4f2cc6d54b1fa484dc4a7f3fcb4a47ae1d2ebf13739c9184cc69265abf054db89e672fe8a319fa5cfa1a384331f09b2c971c611b9d)
(pk 8 25 0x1149f4bb551f5fa4c1798995ce2632480f09fc831f6bbccc8cb824a19d918de78e10283dbb9ccc6f3a3a745d9840b296a676a98d8149eaadb3ce0653e014ff84305c810c1c82fad3927a04f13fe256bea441d276a84dd2163a74c9cffb1e84204b0566e290572d8d5672d727ab78bf1b3fc343ef3706d8d7e9d1d0a836e615aee3570813289b95c459ab0dca7f4ba668af5131fa1ad7cb20f118408c602068f90c4ce4ff11efc63652b2bd968e44cd456efeac21b8803c4c982e1605822b7bb5d5686f38040125c4c12fc74c7b16f73fd9ea6aab1563656e7a8b6cc580865fd1f2ba5c4ce5c597b21cf398d0a42eaafc17e635fcd5b35dcb89e626c27be2b9fa5c0b8fe390a1b65ce8e67f0998fcdce9d71390ea5c97ff))))
(br 66
(br 202
(br 141
(pk 7 18 0xda7bb582cc78a86ec5eb87bcb00ce6db367a914d27b88fa2abf02b560736c5b293c37f2e687b5faba9c16e526adb4470ee4b8b162893db44ff1dc4f0300fc807acdf35e681d1bf3bf96659eb23)
(br 111
(pk 8 19 0x2b9be6bbf99275ca3e892787474b67ad6623a59ae9c9e77c49c9ee4f565a76fc723a6d8a0adcb22921face3f566b86433acab89434d69cc74ff2fa6ab34d9577e4bc21929f6e50fb05976db3ab33993d8c1b8fcc66dc2728927c4d5be8aff0945663239df35c8c45a9c44721627cbf1f90df0d852c86d9897071ceac4b32570898f5cc22736c52291c7c05c7c0b3f3183a7b4cd964f15a8e06b58ad53c9f20775c7b27df0c45a669b4959a9d1f6aafd0d0c9848f7c912e6c637cf86e4948fc503)
(pk 9 29 0x18e2cfacd70b32ab81389ba5527dd548569f3280ddf389cb0af9aff0c2a4621f85de9d47c163fc35cef51fc90eb648ac32f29f0b3d917aef9dac5f6339f88be1649d505be728d6c7dfce6edaa10a6953343d15567fc173ad41c6f06e171f18c87bd4c61b89c56a8e2f4ccae0b9d2749f05a4b8c4994df7b8c7f3950aa3e0dfb29f739f84f98fc9e4cb5c167ace8ae1da17e581dfd6fe065d93ee26bd513ee4d7226b9b474ece26d5f42a2ab67f82d3a2d01be199c9547651b633e6edc44b5d9c8c7e3c8f4160315a83bbf9c3dab897963f4f0e27e2d6ba48ecfed61ebab847e47058bf685e213fc46da203111ece53b4e2cc31d9fa805797c34e8471de23eceb1bd131f278eb70505ed2cc6e7ff1431c7c1743c4a891921a2c913e9d9622036bb888ce6fc2ce24557e238bc569cd7cc798c5a6dab4ab7228b9c870c818ac02867371cb6bc78ac7e015146e66f1f054caed96a79b)))
(pk 9 25 0x7734bb6599bb67cdc463c227d2c4fbd5337f26c526cd935849f6d1651573ad4c149b5f6a58b1fc132aad659aef2d565278efe64d5760593e3f4b26c49366c4f6a88deaf331ec58fcff820d0f2e734c7ab8f98d295bab4e81a015d2b282c54ab9b1fb688b5d498e7631ec7f5c6c4f88b5163605df9517e60fc6d0d9b33897350a8b1b22d5699e24770ad1c54595396109c4f2867641164f5df381b039a32cd0dce84b7f79b09cd597ed75597c5f9233c3410b7604677a8b1db8f391d2684b86b371b0a9f98629ae9b964d9706cfec7118aa5cc61d2537bfc44c3ff30cb919794a8be3044b41391f80796394f957344d7f399d00c753fffaee448fe27e633a4855fd2ed601919bdf3911990c88a7cf33f0ae584708073a7993d8f5070758f7a52d5b23f4bda26b8f889a8b6c91f37c105e06bf4d90d7f0f76cc158777a1a9a80aabc694264f99e8fe6c9e4b1b2086e2343556414fe1b058a88bcdad2ec63f9193d96e2327869acde411db8f08de7072b7d28ae65c28bc991f9d1fd2e414f311b2aad7b8c895969b5fa3ee38e39e098c9f87370bc23d892486f5b0ec8ee1ce7cef289975233af9ff04362313329fc555))
(br 143
(pk 7 20 0x8d258a4fa92f30cbf87f3255ea4309f332e193f00637842a8b3639045b96167bf2290c83364f93d2795d334b9c8ff2827d5dc80614360099117052ec3347d90d2ec2ca57558fd7e77004730a7d9a290d9b4a00b2e3f35e11dd9454073a2632936119c7)
(pk 9 24 0x31c0ceb8a2d20bf8fc4cae977aaad6ec0257627808bd9e8fdbb41f317cfe86a4b6971d13a9af35d8747da4eb27c2397a585daad9a13d64fafc8b3ae78f9e62f8e98f412edc892bb3fbcc6e23161d9b90d2e3f6f7c9e27f6892f0a4bf987f82541b27c2c0327933645e1d1bd0714a3f0d0af1f169cd7b140de6c464f63a75ce5106c5e0b15014e90c6f1fbc78752d5479b92ec553347c2fcdd15ce7e23128a27fa24367d1124c7c7da7ccbac253b46855fc2ee295cef86e0b9cdacfeca28aa82f928fa1afc8973044b293293e26505b6881b118e9760231f34cdd3dce4d43368fab389654bf8a0d9767325aad95ce2a4fad47389f55da263cbb137689768d27c6c4b0321bd75c05cd3375dc910c4e8db393dea7adfa4e3fc01a58d8969e4f864a9549b9433ce028e701534065213e73f7e27eb82e4d6724e64e4d432b7ea774d8c62f4ba34fa63c27448bb7f0091b597c4f8d9ce0606c0efc03360e1)))))))
(br 120
(br 133
(br 157
(pk 6 17 0x50f9da0b42b592717bd48b96b747dee46b2b68bd7e3fb9a5c3e1fc3f56035eae1e69058cf755)
(br 156
(pk 8 25 0x22afcbf5f178a9277a8958b13c55bb3ea344ce49fbcf87e37249fcff39a2bd71c57ccc16bf339bcae7acba68ffbb50dd1b1525ea3f3b4a07638bc76712d0b42d0b630b42e168be966f0bfe55edf3529e5783cf3e2d38af9516f33a11071b31cb4631bd426f91fff9cfaa91f0de0bdd43da234297ccecf3d21bb55352de594998ff0a670dcf4b295217891ebf10c9e5e1ec8cfa128bcf8726285e8b1a7a994acb8be4317a84c9cc6c176836e2b7855171c35293a1a82894546ef68b3147f128cc633fd08ce4f51ce6234a0cfb488d8b0dc1be517f159fe437f528af512be91789a92fadc4ad960a49c814434f21d0ac5bcf8fe46a0a9650e399eb737c965e32b3aad46afdbbb8cdf128abc85768f619896fec70f62a6f552dcb)
(br 186
(pk 6 30 0x3a51774527a4b20b8bcb4c628b1c939e6fc2d5502f0f7a98e7e57929b46e71931f20fac466d0f86d0b8c74210889d25917c7dde2543152bbdd35964f)
(pk 9 39 0x5aed417da1efdf91b4233bad0b7772a92729bb1b8717964d495759a486f51ccab331cc1e4cce78e2bf69299716978f82563888ded705dba87a0e597a8a29724e2f8f9b759ad8cc70b31ec59f4fbe330f2c65a479ff1105cb2f51457e2ac1d2eab6e9273eb58bd8ec581e8780b764525c91192e1f7b8f6851527b2cae13d0933d03e8e96068ad2bdfe9a52bdf7dbb95e3301a4b16af90285aaa578b4a8571c495f16eb8971f13c2d4bf2692de1da8a51f43dea4f21af8ff89542f25a4bdf1efeb0a83c839f6c66a93cc6d943c36f247a554255fff95e6faa26d2bc796a199556e7d98f1599ed0d245f4af169e96398c5681e856efc38be4f14b682ee7bec731a1454f49f40f6ec9247a3c36ee16812cbaf63b8734997e4dda3e5bf163ce598f15a5f6b8663ec903cb7b7734b8723196734b233ebfee11caf3fc8154744a12a89be6d2bc788b96dbbaacc7a780f5f118db5feae1d1f0fbf88be53317b741f15429e91d90c4a57469652ecb3f0e6a3ed2a8090c39ed0162dac96f333119b43e3dafc16f72ba14549ecbe23d4aa660b6b4511d8e976bb6cd))))
(br 105
(br 94
(pk 8 22 0x11ffd4b5997cff3c9e5ad3f84af0b8a7d8ed425f376c25a7bb98478e79cb05366c254cf430bf9e7e4f13fc54e33b2c997e797239691cb18aacc731f2d43667af91ed771574b81e8ceaf4579f6915e5b96d525f2189f0b2585b84e24ff935df8be1a8d93e08f5820b27d2ed743dde7fd9e15e84cb5f27c0d059316edfb316f7be105b120f4c63f639a5ae5f8f9eef28fb0a191f1dbca9d84165752d8ef575f1bda153e92bafb5c5e4b03ccbb30a9482cd646659157721867572d55dc6c07f9f3)
(br 206
(pk 8 26 0x65c1c0fbcc7905f5aacb56f17ed369b7673ccb2bffe398a564999e0fb2d81717d39bb9439628bdde5a9116f956c732cb48fd5239d78c72b88dee59263d21b96476878a72c5f2ceb2a17b599ee4d78eaf3983cda07b2c73e7c49ab713fe62a342d7982cd61f4317d2c8d2b646d79cc4bf3e27d0f7b81a164334bc81f03b45e6d2639b91cf1cdabe63cd1195e3ee1c6ca5a68526b7b87d163e4dfd35919e754dd13eb507b1a12d3e5e4d5f39934862d0b0a256e29ae96632b6632d5f9f6abda6d7b97ca80d1183e27eb61690d8cd25f39b55568a6d2afdb708c5b8e47d34467187c5526ef722cbc2614f)
(br 234
(pk 9 34 0x410facc6f6e82e3f60ad5717a9276b3181e4313fee7b95179b25aab5392e2d7dd562b6f858e732f855662f0b03d66068ed04cb627ee0265dc41bd70ae0a430163aacc221d6d4f345aa6a0a5dad4ffa01e9f7b8cc7ba7da9558eeb71f8099c1f21b1cb3d96f985071fa6b658e8a438f8ab7dd66d206d3fc627fc80fa8e9f0cd2e0b63969e53556f3ec151f0b42dcc0370a3e3f7971afed0b72d4732d1bdae3f639a436d526cb1e091f42dd0dcb3d49ae76e2509ce5c3fa7dad5571e58d048c11fb707ad9a13646ef1e5baf9b3fad63bda17d3a09ce78c72bb5dc5aa65b6bda7bb1c6ff9538a4b24ccfbf2bb9bf4cf84e5d8b23d0534e7cc2d5045a59d6cfd199076769cc8fcb97d8e57539b41f3f306e4475e07d3c5a8987699b7ccb676aa39b2f7c195e672fb484f8ca3a7c1bf22303d9a6af10e6fa49a184c5b2e145645e2dcfe9c442a83b3cff9b50bb91eaf39adcdf72c21df2d7c3450a4b2e584469a22c78211e46bf3389b6bdcbe73219fef25fcdf3cb)
(pk 9 29 0x4f8bdf2b9a6dcff2dd0c79e3d63f76b8b2eeffdcc7373e3191ebf2b8a2b50b5f7118b7a7e2d66efe9cc6a01fffa5dae47983d62332739c24da7617cc19072797ff80e13cf32e9c863fecb2f11ccb3f09a66d641f3c86e473ba148ae4f57e76948d4cf834ab3e971ccdcb01036ccdd59eb914b3f97c4638f92ccf6d7983e6edc476034ab872189ed983d6b9fb1f793f6bc1e1976faa75b5d14ce07a051d9be17744b2ee73ea8bff6783d1ae5bb22aaf425cc67b7dc4891f08fc82dc52e2908c5afb86d4e9f3cc13549ff153fdeb340bbadd02b980790b2c7186c2119cb71b0ba0521b5a241eb194fb3871e807a68a8b5151f25a0a5daf8f5644fb2d3c8287a25091e7f4be6b32dab92f5eb7118666d38d6ffbe7cda84b9f3883cf2df23e26839270dedf2dc1e83eeff8fb7ee0c2f10e0e58da4d07cc479b6cd8e3f6ba1e2970e762f876b57e9b72dc3b08dac48bf6fff83765b063b70ed61a9cf9878c1eb1865b3f70e4b1ed869c9a232b8a83e27c1e37fcd4e63579104232ced97757a241ebf47e8f89c1ce7c3b6353e79347eeb37c863b44a9d9770d5ffb3f68d50bc22bf13f43d5450903c54e7d5ee613591be9fa9))))
(br 98
(br 121
(pk 9 30 0x7f3befc3356daad95767a2546b5c367f15fdcd74b03c1b8a453ff90ff6ef20b81ebf546bcf2688ff4e7982e63f59a5c8a35252e36ebfe1ff82d750b747f631f67fe3e3fe6fd641c2ea719ecc358ef074256eb78bc52b31335bd5d5641e2931097351c051f794d5592c2f43d4290c5213ba39df846dbad5c6a71bf5251f062ee0375a9ccc7ad8331e31fbbee377a395e5fb739837ddffe7956c1e96c3be9d6a39afcdc6d92f9b2e633d33e7bb1e0f02e5b82e5bffefa4364c76378b0e9a73d60385dce3dd40a4b9c6dd737fe6a447f5c19aad82e079b3ee4da70b35e7ed77866a4af7318e68ee3ff1407508e7bacf15c81547e2c1937647f07bcf9349b5e331cc088d577fd7717f3459df81a45da1b5f3dc8b35fc63b7102d6cb31ccde1c1dfdcfe8bffb89a94516cb915c7547dbdde5aa07a363e18f8a4df75b91c225c7f3bd798f4f)
(br 125
(pk 8 25 0x9a962ff91ef25333383d4145579afcce6183140793309684c08fe8a9a330b7163fbcd7984fc79ef2bcb4331298f0d8aabeddcce079f5346a554c61b7a9f65f5581e9addb163f13418f905e72e4d3f8955eddd9e4293013cf9867667dfd68a7d6a5331cf90350ac7179afdc0f3fc67c2469298668527e973d4362d31e2f610b5feccf73defde7cc9af24c57eb25a2a5c0d3fd8e3f13c587f96f7f34a5c7eb3268db1c0f611317902d7701e793f3ca6a5897847b4289a5c67ab63c9cb)
(pk 9 32 0x38d9c84ab90e974150b38e506bdf484abeab482772bdc6fb299fe1dea20b3bfc31f9da5a1cb1cfb6d1ff052bea9111f70a049f47e77c7d4e962096858bc347c7e27c4ef1cc26344f6c8b53b82c090913ab0b47b60c96c784c7733aaf162ab2c1a02d3db70c928e731a4faa7112fabc7df50aecee61981725d1c84bbf966c83dddc505db258e398589638d2f68fd834959d6c57e1c4b1ce82b8749023bc2da9113ed963bbcb3d4cd423da147e027dc219f692c8770ed7496129dcd9e9feac0bf4160f9665a58aee60bc597ecbf39a10aae5fcb6d63b3d0105b8736e118f9240a05b2d5b15a7fc2473f3712afb8e31e6849dd7c4f0f4a72d6bd9e0cf6407acec186ae331e5a97d564bdcddacc1e11f0d859875d0a19a09647326f334ff30e2cc3ee6d9702d84ff3e80a1c5eb334b7703dc4aaaf1693cfecb8ab7)))
(br 77
(br 175
(pk 7 23 0xcb268a65ed259270960952685a5c9b840bc7c2a040f02d84aa2d659fb8ccb4b89a0a3e46e12302e269a97612b82f16168330be1cef7165b6b4935fc23f2c17e6454cd840f799a5ee6f9cdb7c95e7f4f)
(br 189
(pk 7 26 0x10a232bcb514e6f3012087c436de207b0a3e3687c2607f78b42c9e4685cb70b75b23b7ab5769fe1b964ef7226850b55c576ec4667f12795e39cfcb235355fae6da70ddb971251c95d35421f09c50a44c467d2c9fecb4295d4f2e9f)
(pk 9 28 0x8a7c55e2fe6711c0f635eaa7679cc0f5fc528d129a9835e6713e17348569cbe3fa091bce58fe292f81e676ede60b07c7f9cd33459a3f85bc5f44b2792716bcc05aa0fa35e50c8d21ab84350b54470de0a6bd41f712bbcd6f1c8d52937da905de7967d2de1b3768f269dee5e62390c53ae43c2907c5a020b82caed711d366614c553b3f6899b91f79e3d9bb2378bcd14476b82ccf5707cfc296d27caef24f07dae238fd0f3772e0589b414dbee71f91ec4f850f9feaf03e040f9f8ffe6231280fcb2682d9672222557770e0b88febe10ef748fa187e23591b42da92ab2d7c8483d6588965c7e48f9673d2c32e69f82c9e2393e4c26c1cb85abc94153e0f9cc1d5cda433bdb4981b4fe136b0ea8aecb62ab0b903e5f7f3e8ab5e09555de463f89fd75783c4f89fd74f15d842c07a522642cd72d9cc97fa44a7c3673bb5f30a3ccf7c3da2f9fe5950fe8254e5aa40f62cc782ac79aeb7894c24463dc9653e41cf013bb4f0aaf8e6da1636c1571f9e65c2decffdf129641eb5cc7abbb8762c04164f263f83e5f2789ec996fa15ef3b53f1f19c97af6ba848f2de07a3eef232d63)))
(pk 9 27 0x7ab69a5a5ea8d42b569c5e16c50950e1b13db21986cb503deb71ccf48b5fdee36c9179a4877b86f2c394f4521c36b77b8089ee75e65899cb649e7e0127b7625b6ab9972e07a1682d43b5b36639c7c7793e9c3df7fe24d7b867e4394923f2c924d669770e8f9fd348c79231fd7ce47e8503c19b7c4c068108e5d662fb768f8aa9f066ae13e8a973b3facd1f4cde62663d561bda0b17cae1f0f2df0fa2b1d8b1dde7c9f730e69f22555b47ff2d68b47f6405afa09fd561ab1c4640a198bfc3876879a29e4db87307a1b70ea13395cfbe41602d2de4ae13cb9a2cd3eaa25c4f2c8c43a3e65a3f35bb36a9d9614d988de67282ed477bfe3ff961998cd4c19989f11f126bcb6b8914668526b995caa59b6b38776f9142d6e62d3eb798b25f2d0a0211f79be0b7122098961b739a4f95d4e975987eff8c2a05cd09fbf62c04f3241600896177e6907d664faacfe439a27d556fc605fb8169e7191e1)))))
(br 123
(br 105
(br 160
(pk 8 19 0xbd1a20c5ac6a496e16791aa3b762dc6baa96eb0b4def5f70965fc4f77186f7b99daeb51541e47a0ab6d246897af344cfcf8b347dc557dcef7bea928f5e9a9356805e4ebfd865b37d47ef7ecfff21e56b84ad9b76e9085f9e6755359528ee7c7d9accb4927f6e359aac8ce2b3258b5ea67a0e0481a2a1984e6959f55a6f79d9fb0b70d3a552fb3d2572fc04968ea08b26f33d8d476a82d28964885e76e2263f166ac04b4957372cab32d12510a3ae694f)
(br 180
(pk 9 26 0x490514b1f9bb6a86d097aa345ed69703a46cd554204aad341f1ad2cd5bd677867c0f18e5dc47dea96a4078cdbaac3684a5833e5bcf3ed61f2dcb58cf8dc47c078dd2e8486dc43f211067a9440f6a51e9829815ee37552dcb7d7da52dcad3cf95444f3ec654ef59d08590dd2c29f52694bdc3acd56238fdc52ea16b349182d7dafcc622147c781a9aa1790ee03f6506144a9eef206ab63222d27791846ac2a46db8d8a3b6464a23fd061b551dc2237083747b8a851524aed51f81f972afec47a9e30cb8a8b5adc69c07ab653ea93d072b75636a64ef57578b54255487a0c134240d1dd474849683a3efb55db83f25ad5143edef6e0f2b9f4d791fd4b09546c2d412418361f5591a5a47a552a065f7436619fcf955af9c778ea42b311c9e84b187e1b4d0cd2e76484dd09f7d3934a8f42d8394287a5d56ff9071dc1f23d25a8e57d49a953cd0b63e2ae9cad01e0faad071698f594e57f253a785a9450916aaeced)
(br 100
(pk 7 20 0x2b63b5268fa829a4b24b4d0b4e1d4e87ad56a1980ea743dab6e20ca874a12246b4a6e11193dc44cf6e59968fd794f2e1c4ae0fabe66a719a6acc274b8b24cdb963630d38747622e28fc9)
(pk 9 29 0x15b28490a0e5b43b514570cdb24c513c83477efc093ea6813f7da3f0f9252c06eef1892a15f8f3ad428d1792cfa5a1472c1bdbb778c5708c21b5c2e72d1db88a2dde341d1e424aa4638e843ae22affc3bc5998ae06e19e8b75ea9bb78cab6609833b4adbf6bfc2265a23144d4ee9e789e46a3b0c627d11de591290b2706ee28178c3bdb4249e54855e3243c44da42f5f9043a6705fee23874c619c919ecc2da16a85e924be20c97a8e4611b4e113224507c6455667fadc8f0ea0a1299bd524da0fadd05ea9277154a32e16912aa7df4cc2aea91bb88a4ce5a9efb4d284bbdb248422e24b31bbfc85adaafc41c917e5bcb62a906635a8aad2dd1478c79c2e2da9319f0ee46d71f0b50cf97ed964f19d56423eefc513cb6648443a99b3cc64b5f8a92d5ac7eef7ed965a26b20965aa6964670b3d07cfb89e7f6b5a33e6dcb05e5aea9231551f3f08f2e1688d99b55cb72a2b6f72b8b5a907f8cb5156d1d559ebf20d9cda4c6c20f69c6ced92de23497fe5b9924cb8aa6b3e9c71d9af))))
(br 112
(br 180
(pk 9 27 0x3c95bf7d95a9eedf4258b2dd552d4223b58372fc26d2b44b2def27e05fdf846ff928eaa6ec92b7b5b91f68f43ef3d11cb8fb90813abf6c1c50807c256ea6e3771c2908fff607ce4ae9717bf74144d79da4cad9fe1fff76b6d4979f11a4212de1369f8ff11cbc51b456f790e7fbf65719cdf7eedc43f90a3c55e615541c4a642892cefda3fd56cc31aa896428dd35216b08e5375bb18e96743844a744c7fb12e0e491436e13b64fbf77763bdafe71bcf9fee6063b71dc25ab7762d331bcc2875795dea2bd2e3e2665aa3e84bd4fb1ed0a23e155309cf59acf50ea3fde3b3bd1e8ad2de90b911bdf147e19dccab663ed0ab31f9568455261ef85aa5470cd09b770e5ba1cc78e75eab43e59bcbdd1ae23b3fb0a28768f2588e79f6301c63dd285cf8f58f8e60977661e1c1f1350f7ed07455c5918ef1ccef66a14292c71b9b91cd64736b4598a55afbe39bfc2f2639b6eb098dcfe45e223252d)
(pk 8 29 0x1ee04e5a442891a126df9114967d812bf77bd5668ffb8aaceceaa8523daa4fb7ac15f8463e29154947eb36e98cb4c79e5c395474a59bb08f7833fd95b2320e4550a5d1f7791999145a4a47eff1605d1f3fb525bdba839939444b1385aafc097aab6dddfbf70f9866f19fbaf3cba27185a67229384e2ddb588c7198f52dbf7096dfdddfb4255e549c499ee37c28ad58b18c6631911fd1eaa924c7a8e9983eddc01eceb50cd09f770ec5a6ab7841fc1996aa91ebcfb0864476ed6a8e9bb66ee7bb3b8731e9aaf2b437fdfc833e5adea7d9e564abfb721e7c7655025477263cf3e3304e20e45e7cb78f89fb99ee2de78c2577d09c422df5098f3debc4c765490e13d92d3cbdc7709cb557a4b66ad7edcc26554919fced))
(br 91
(br 160
(pk 9 23 0x16e31e12968773b348779255e3dc6614957bf613b5a5b95ed6d599b8d13e954276b95d4eaf70ef37e389559783110eedf2b756e30ee4b1fb5c46ef71b8dba9c1dd70724bc79a5843356deebf17e77b7558d6f1b6dc382470f7ecb848963f3eb0b58bd4ef23f96768aaf540793d56cb33abc0911bc95a12bbf1a379f68496ace8e31f9e8ad6a9e649a54ed62d87eec4e5555b98cbd51196e8f376fd9278de4d56f9ddaa80d4247727ab79091dd9cfa57eb820cf7e7ef5cfa5ad523cef8dff2288cef3ed2659a49ed770e737912d664907491cfe591e2b4e6f3dda9c8387759241d1dadef27d6b7ee0a0c7f6d8ec8f539f47fcb9a1f444b40931e12c9213ae4f212e6e31a55484a3cdbc0aaf79632121fbde48ab7e7d21e0939f04bbf1fe59f5c6dd34694f1064f4d778a292df28f5e49fd8ef0ff64f49abcf)
(br 135
(pk 8 27 0x35c42eb9d9f47f908feef9aec662c1db71515ae1d5e443b5938d6e550a92304d96d611c3bdf8d9d5e733fc0f37fc9a489f5427d8ec635bd2ed51a53c4acb417909784d2257104b647c65bed08eda0c278569ddfde41231bbb39b6c456e11825931f9e9ae8234b1c2461cb7ed428d12964fa5846e734bb6b56ac4bf51fbe25918961d37cb28afa44452a91823e83c7d3fa7bd4c22f9730a09878c091515baa6aed1dca26d1d88d384bd72de7df65b755ed5119f50715af57931955c6fdb889515b6fd9e3f)
(pk 8 32 0x38c2337637663c74d6a34ce4609dfdac0d554a85c6f5c242f1354fec6305cd269f93ce7ae1ffdcec717ef5c94225be08fe31e6b9648cfeeec9e45ea973995c54d23444a3f413b9ae4b59a5dfbab08b8a0e73154517bbc4a7f258a3aacf35c2b47515c44acfbf0969cab2adfcc7b47791d78fe8d18f11a0ec152ceb47df1bb429e98d7ef548ec3be5897c4cb820ffee5e7df05e4be3cb151fc4dce6e1de59c7f30f1955c3b5a08f2384fa719c39ddfd271fbd7ab35df646875df309a241c56aad16bcae61d625fa8e8a3cfd9125142ef1d9bbd71ceac4b6625b59f44b77cd6956689bb167f6a135c94aae3167d4c3150757b8dfb3cd6484ed849663d829cf9f62a31ea13fe61ffd8292dfb6bd706eac7341d577ee2cfda2a894fc2aafa72d)))
(br 77
(br 189
(pk 8 22 0x85d7c2672ba82b8a1e4f578e84e0efd83b96d9867b3e302c4b3437b8d661ddae9a54cfbdaacb41c463b27bf6254b09629e4731be63cce5af5c2fd86dddb540f0ccae9a7fa5c9e1f03f4e1359e79c412df9f0e6eedae28a0e9a849dc2559a12f5f71ce82f785b9e4ccef95a41c39b3cb4b29ad750514556b8957bdfe46d38969e31e8d33b891897fb0ec4ad571308eb3c4cae4f4dcb724d0ded)
(pk 9 24 0x128ef377ee112db3659f4cb4b2bdae737f87be59182744256dd73fc9647089d683eda251ed1a5724e2381a118a7d6bf12ce1e3df5c44373fd8b376233efa1e7d25b2dc45259f51fd330df20c512d44912de07c1ab33bf5c236ec73f2799a3fdf5c9c67212b76e249c55291562b3cfa33eda683e71822be5b48e639cba70ffaeaf658e59d42da9e59cb84ccb46c853ef6ed879e96abf6857447d3b0efd4e8b659c46b792c3bdd19c67b72239b16d97b92c13c616931ff5e59424f725add568ad719331b8fa170894fe2ce3eaa0b4971f1da0c4c71bcfc7f695dcc7f8f1de9b0e3b034aa618f898d112abbb876deec23fd93c12db8744cc7ae6587279548353741c8eb85a3272de3391e32c89c49127b9559c6f3be049ddbcf98f34ad49eaf267964cc4f3b418830991ebb963))
(pk 9 26 0xcf1f08e77d0746f4596e2927926233caad43dec14b483469fe4b7153a495413c7daa27ae3be27145bcf28f86d96237765ac66d970d755b3319f52edaa7250b459d086ed547cffc292439f44612aaa5c4d1596441061ff26712a9c3311aadee7dfd8d6d94543c522fc22b5070586ea74b9175cfa23714913c58761ff7ded707cf7dd2dc0bfec8f25196d5422c625a0c2d5bc25288dff2e4cb20c41e2c0f0d9070da2f11cea92de65856d6e0967c5582873bd96e616ab8e69ca73f4b9ef6645104b50755b3acdbb0fae24b65fb8a42d5bc3ee5a0c335a9e4b34b86e4b41d961bf721cb7a2df823de1bb8eb85bdc8958c71f70f9ba21c3623d98c7c15586c3bd50f710cfee878fd2f254fb43fed36d98b45c89cecb33ddcc21efeadaa3f41066e44c5123fb4d2cb3fcd)))))
(br 121
(br 157
(br 111
(pk 8 21 0x598de7f2a3d99758e1f2d98dafb6bab3f446f2694cd0e55f197cdbfb35d6f5c31d991caa3bf6ab35a58fc938a4d6ab8d34b8c450f23dc96647a199cf39b47deb43d4314ab2b7b4d28791e1371131bd48e0775efcb30ee0cd941d43bec8f18f2cb1b642ae639df9e77773b8f5cf522adcb9ea430dd14b26bf0ec1966526ee5f1b17fc91e59a2e51ce4872c509eb6690f6d6c665ab8f846ab24ef79d)
(pk 9 32 0x121328bfb51be78cbf387a137cc6d9178df5f0961d31d98e75f6760a97f7150beb69dd76a93a484b3d7ca596ab48c6da87a2a35ad331b91ef3e1d2ca5c7b50a1e3f165ad0cd69df1a5e90378b1a2776f0e2fd718cce49ecc70fae963ecbe6334a74a43bb1e654e9ad16f9642e88ade58d70edf8f84b96f9359c71f01b957ecdf68bc8e3ec01f5b15ca25c26e1bfbed14eba9c5bea15b25f935ae7d72f88e078b5ea2a63c8c736523ef21b6f91f7d9ad19d272596f15aa70e3339f31ea7237bb2357dea6569118a9106359fba851a2f60c631d35edd710c89bead84337e66d6967ab5888bd5b239ae598a6b599570e7ba4299a128a1a98f3ecb212c5ffaa1d770e2a6f96644db477a96916742d456b11b4b55fcfd16b5b54469d0cccb147fe1c557fc46bf75fb6b5455c3b2866693f6ceacf513370e63ce696fe739ef94b4cb831fdf64cda48fd1c7f293dc6647dae35560b155fb9))
(br 171
(pk 9 30 0xe37a8decc4701e5e03dbe59b2723e42fdb599628a92c4a71bf62f2d228abf60ba3996bcfefb14732d96bd4c786d35667b83c0791f2d09f93fa680fb390b658c90f458c78afc44f9cb3794ccef7f1f92d0f4d539d8657dfe90fff05bce250dc4c8f11ce73f23f2e06ef77ac7c8ff788e2a6543c98941b81cef4782505d9d0bec17bee9c7fd34eb44741d2effceca7267fafe0dc5bacca7ffd84377ccc4cfd251791f1b9dfac9a1bb5bdc565c8f9bdfb1d9adfd8f5cca46a1e478bc26e45e259a1ba2ce18fb1b8775c1b8746a3f1375cec171bd4e83ba7e81e4b10635c9a3ffab7ca47ebcd24f2bdcc9a76eedce09b4160fc64b5f6b1af5e9cd704ffaa16a6a0b8df8d5fdcf2bc8aaf37c9e23e566e75a0b67a66f53f89534e64b9d1bbbec3739a2ba512b54a112a1e5f2664c5e138a3dcb5373c3706e8dbf06fab666acb84cfc963549afdee976e8bc962da70ed49fec73af2660f16f6b16abdfc7bbff1269effb1f01e9b3a654fab)
(br 178
(pk 8 23 0xd57f2a8d179af5e4b53b88fd0422e77213637195fac72ae6912e79f39f52b89895c6f746867fad66f969aa570c7aaf57c36b5059717abdee4f1f92d15072817fb9277f2b8fdae7400d7f9bfad669178969ad73a5bd793eac12eba5dadc5947e728f0b52e2f67898873fb58b48f8a6b9df24eb9cfd72633df8c2bc493866d51ceb349ef566b2351c39f92657b5c8fca0f1cd3a850cc93bff6aa34be1b7a98d0f6b93c467d8981ef28aabbf)
(br 167
(pk 0 0 0x0)
(br 103
(pk 6 17 0x338fbca3b3e1a4e2d79a355e7e9f6e63fd1c7d97c44d75e72d534d985a9e425dda422226fef3ef1fa0b3c468fb2b18df650d83d51c467daa594b456b3a137e9d1ccd)
(br 100
(pk 7 25 0x1cc9abf1688ca3b873f75485777538990eb7d765164de676ba8e3b0d171a1996bccd26ef945acd6a97c36a71292d5fbc39bf12b286dee39a192cfe8bc53a59d783fafb9abdc41e339f93b1f)
(pk 9 35 0x1663bc8f723999abd7e2f2198dea5f3fc4ca0b1bafb2637ab050e97c7675a1b93326e6cc965a1a895cc46b8aba4263128edbb1cc1a2cdcc4a3339eb639b482673c696a79af15340a0a5a637abcd4739d7c5fa662f131debbfe89424998b6becc548f7316b212cc6cd202d67732fb90f3fcee7ae47abc54364b5704f5e2f786a7389f11ffebc6fba740d72b345eaf712bb986c9e8def0dfb3259df4696e50b416d986d472c829734304fea49daa1bee65e1692ab639d05799ef1a693f66f789e553aca73f1259ee0f39e29113cfc7307631f7e06b54fb33b93fdee9d79b2f11786c968a43820ce4d070b4d72d79cbe4b0d9962457fa4b726b38b791a56a909bb2bb0f7f66118d23c1e81ee2e65fc11ff18ef724b6b1681e274e10a676d969fea14ccd6e48751f89dea3b775083d4cc87579dbbb53bcf90a72e36db871c8b45213720d1bacce2a164b53370eeec2ee39f18fb2948444ed58324eef0fbd47fd05bfaa3a789f5b0e9f79a779dab6d82b59bb51f542d27b8cff34b54e7e24cef9d7f39c8c7bf39af2b3d3a8ad5149d68951b1f)))))))
(br 113
(br 157
(pk 8 24 0x3a6fa2a15def50d9a5fc2cebbdcbef2ca07ae664ddb5496a3e671ac744766e85457ab1d5697bf23e4b63b7799994447b4baade46509457d2d5285231fdf46bccdea2f4eb54b3c71966e3a62afcf56bf443356fa431968e7b755b755bf77f32aad9f68eedae64a8e611c86087bbf9bb1ff162a5af2673eb1d7ee4c71acb246c64e8e888971f0cc508e09bef735b919f6afce7342ff68e696f51ae5a2f6ee590e88bc997bc7cca143e72d6daa487b336fd256dc8f31f7ba9c36437acd3cbfc8b8b1cc1150b)
(br 171
(pk 9 33 0x5b9c38642c239c71f8a41f73d4ec3c32a634cd9ea790afd663cf2933c9e4f39454838e6ff253a573ccd908a2398d80f3f3f704964863ea7c71149ed8453b817336b2664cbe2fbca4996d82b5495f28e74e53eea74c77ac7c3b85df6c20c1edfe32d32a1e9e131fa5de5b67f3589b9f2bf38928fc53ffef4d496ab8d34a47dd6a4b62380f149486129263e2f87887ea63277745777c07ae779f2d998df63d093341c528add23d0f258bdaa634e85a65e69a92167792daa3b178e98790c99d098f82bcfe511f0b169f8adbdcf4a686e28dc2d4f305a7228b4172e492a5384b17f60b7c914bf2534868798d1f153fe4c131d31f63d7ae259667f3b6cbf6976aafc2dca2616afe3e4979f19011fc6e746bce8fd665767a6898cafd1f6718eaea70dbcf86f670cd2e8f9fc84ce89b65aa07ccc77e54fab)
(br 178
(pk 8 23 0x391fdad1e87a854eca65672188c3334e3118a7c3971f85a4c7fab284b24337d3a1b8ff3594168a294b87da2f7964efbd4529a4305b1c374b9298cf3263fd7105359e7d9bba5aac9e07b9bf1f6f2e404f3a595c725a90a84fe03e150f31897ae396bc732d58e4a99f3a15559ec82d6d78a5393a4b2e639f8d7e68a4c0375894be574b8973a6b5097d56976aa9fcd8e02e96573fcbe87a85aa5b63de521c722550b1ccb65a9a26631ff1c9)
(br 100
(pk 3 4 0x5f95cce49ca3f)
(br 210
(pk 7 22 0x6ed3a7931fbb22990cdfd7e1d058a5fce5eaf74cc3a5f8f924a8e729c64d9ea700f495fc4d8ecf2599d96ccf7f327437345fe7ef414bb99668f8a9665a77bf8fe4f9d4b95d24833bca2df)
(br 105
(pk 6 18 0x35ecadc655685b66077055f24c51dff31bbc71be9e56e9c2d57ef01db379b9a2afce58ee1c98bf347e9741047edfbc47afa75cce7c64738a47c9b872b81e39c1a68fd0777)
(br 50
(pk 1 0 0x9d)
(br 240
(pk 6 24 0x4b6db31c5f23e925a39f33f84b3a599ec721649739315099fc77323eb31379a24361dffcae79cd31a75837997d35c6fea763acdb61b03c160bafcae677939e3e237b99ef)
(br 66
(pk 6 21 0x2b8336e2ad632692fbdc1d1b9d1ddfd66235f8995de647e68b579bbbe7065fe9c5fe3ef)
(pk 9 26 0xb789274b9a6643599be5f49b9e7c657538b4ce08e599692c798244a79cd47f1cbf5f3dca90ee69372b87dbfa295ccef34d7b9912e9f5fbc1df8ccf4b1e19651f14e09bf7300f63ef37973323dfcd1f6b9a570c9516abe5fb872fea90cb398e511ffb997cd29373396b0937fbdc839a3e2639f0f24815ee0cfadcbe326b90ecfbd8b24ea91c83b66bf25b163f417a8ca3e5a972b9ff9c08f72893c9362cb4df7d2693396fe6a71507fe55f4a9ce7ccee665c6d57f0f37325b3de4dfc771c94d2bf7f694722aa71fa0898b4d2387387e373a3e1ce2efc6f3e89f1eab5cb61b6d138daebe38704c2454e771dbf785ab7eedcc3ffeedce8493d832f96bc95df49f5e6f74d3399ddc4615b0ef68b0ed7cca7bfc73a42d3932e61cdc68497fcc65a447efd9c939e396f85eb333a3ed521bd53314bff0e93e420eeb773194241e99d3363a2bcc8767a2897c4bb3e7ef0781c3c240f6e97c51156ee3d9a41d1b6bef719e97f2b8a57e9bae971fa0ce9ee5911fffc638d8ecae590ebcc871450907a93760c126b47cf7b31cfcb1628a4dddd95ce7f9fbc9d1349b9fcdf37637c3a820f79ce7d938b54ee783ba12289067d4d1183deeccb748ab7e31656fa8b))))))))))
(br 111
(br 143
(pk 9 31 0x32daf9f47ec2020f5332b99394157e77c220d0cc230d157f7a39141e8a51a73e5953a5cc86585a4d73a1f95c36af9338cb283ab88c8422357c34ba0afd4ec23394f516aae2a323b4ebfc2f994bbc8fdad1e275f4bd4bec3c677c7e32da8710e154309d39b55c3756208c784a92c8722f19b6ade42a4c6d267f24113b8a436436d539fdee4bacc367d2f95d054fea7e9064952023faf0361d6f144cbca8292c51d7e1299906890fff4da517737861fecf4515f60caf04d44af7ff651f6c7da8e47bf796cce19ccf8f3549aa40daf60dda57edb6b5064ff6fa050dce660c64675fddc596bc22bcca8e04320cfd595e231fea741bf69249598c8fc67a744fe84a21e7aa7ab0ff3b28867dc920451d6abe51d56df2a0aaf8fc7315b32fc98519983d39f18f066955a9f286cccdfb66f542bdcd559025cb67d83d5f894c7b06a723c6459ea9af2be34234a998fd0f0160d4e291a5f625ddca39504ecd7ef760a6fb5a18d224e4b56ae33bf594fdf26bc144cc633b7cb389024833ec961d90cf7d6ca13772ddf98649b443d60d5699f1b9)
(br 157
(br 87
(pk 6 20 0x1b75a5c7d4285fad31e4398c973195194afa88e0586d4efd9ff1cd68fb92f0c64db5682e7349feb3)
(br 137
(pk 8 22 0x978e0452d7e96adeb82fc690a846bf19bb195fed2c8963b1f5390cc72a6d194114b65e48fc59718c96c7d67b996c776b6cbf46a2382f9dc861aed3935c757ee34131dbb874ff9652c8b1f1c61e9911f5f15b61c4b2431f6711c2d4ab68cfa91496472847f3d1a94bf259096deaeed83219dc330ab2da09aec67ba2ec916423cc7cddb16430cdca74cf44bf21d5090f9f5491f39c1998ff74eafc7bfeb1875ddb675c35218a88e8735db43323f1433e4f2da7d9e73d4b0b52a5f430ad3c9)
(pk 8 25 0xb34ba29fcfb0b796496c631b9d67a4637d428fc8c85ab3ff7ec45c64b37d15f0cfb013ee393ab347d1542ab4bbca9c86ce3f92ce4df599487bd9b58fafe1149cd6e5c6ab4e92cf25f339f4c8cf1f2337c741dbf2747f2a33cba66ca19f2718d92d8e435fc10675c877aed18d0cc157cab96c7b5fb9d3acf4df42b8c445f2c997947ce89dfaf14393245e37b86a330ab87ab0ab482b1a258be66152e15da15c724e8f897330bf0ad225b6e6e03a675cf625f91afb425b115088cff2fc5db0df155f8d32ec74cdebae3bb8de42bb45f4eafe29e608efffdfb5f874b2c779f7e88a58d2350be550f521b62a746eef1110e960b9e931875fa453d8a9afea45691bf9b9646970ee7718899c513ed15564b8539d0c4b998978faa425b7c7b0a4ad3c9)))
(br 171
(pk 8 27 0x3f908a0a0cf1d56a363e99bff282e51f696dd035fb377ae43151bb1b73335d7eccd7431b64c6c64c74b6ee3f46ab81647d7c040d6a95d8e2a134392718990cd721d9b98b326dd1286faefd490bf663bed8fd1aae73196b66ecf4521a3ed237751ce7ae65b2586c4b8fd5892439086e09ae2c3a2bf633a5b28fd9ba1e43419206a8eddd336791f32b3639cfc9574e973cb8c373a7f)
(pk 9 30 0x12b59be22cf4289f99fe23a359454b2f2f535d2c02690cd473fd948773a15e71c0ba731e6667263c37bd9d1cfb71964efab629796a9ceb3d68d6397e3659b497e65adcccff35ca8c947652d4cf5663d392d5c05fbafd4eca1e8168f0b3676b9f6ae37b1c643799c3341496e41e8168f3fcd20dccc37a82d5c7cfa55b739be3213cad6ab4ce29ae47bf8920585c33918179257d63ec3c03e790f02f26344b7308dfdc8921751deaaf0101ce6cfab21416bf2b9b66a85a5a347bd705416851f459d511d39fde5c9271ed9e215c82f56af00eb0e75c0f8e15d494f42118a4172e6b6319d0e639ae7ba4fe99c461a4ae19eb9277ab1809ccdf19f29571b9d7ef24c97491dcd7db3f35c4e28a192e8a35a945113fc36233f8ff8e0dabc1fd8d709412bd2dd153ec56b05d77f6510afed696824193fb9d))))
(br 112
(br 125
(pk 7 29 0x615983add98c9dfda0acf8d04b22538ff685376ddc172259b962c659c6a496ce25376b31939f4130fa87a33cba35e6c75fbbfdc4c0422bf89bfffdb081e8cc7f7d87fc3a0e0f7ae6413289ff8c938dafc8b319d54e4b2f5f70cdfb41228f6069fbd619a0a5c3b24b32794c586628670bd4fa631ecdd9fd33410e89c7c49c2c59fd8f)
(br 133
(pk 7 19 0x2bfdc07b5debfb7f258b7a4c7c7f1dd0c0eb76aa57285ac16fd954af6fed18fae92573f115275fbc7f16addeac747e5c736d9bfae598fb872b954f3e7e84bf64f39f20c852ed9ca3f9e64b5bbc7e21e3e0791f2fb65fb1f8a36e5523eae3fb69cc7ef55b955c4ae07bbfa2413fcbf185e820ec90cfb5efe454e1)
(br 135
(pk 9 34 0xca1624e2f1d23e7b10e198f62394942c625ccd092850d0aab4c7eef092eb78efbefbf5ac5524f1a5a038de7db74556bac8ece661f53181a576aa8425b9cf58e258bd94fbd627f147c2d3774b4295dad0d07ef1ef1f279cfb5c51f90a42f16b7f35c987ff8d56bbb32b9219bb9ebf5acb582279ffcc6b2a8c8e55c872d10e514b9fc94433fa84375bb5b8c5935b92889a290efdfd9ee450585b4221936b7763b7ebf6ddd71cd8f3bbcf4ffb4087330bcb4fa5978f7b82dca790eb755a17fe8b27fdba5bcc9dd15bb5255034075a0e5ab8a84eedfafe4259ea081eb72d5cc7f8a1463e971fd7817915334b50b1f08877d90cc27e61fdeba08cec22d3ec86c581a7fe3317bb91f73e067e3f288ffb9dcae7eebc43a123b93dcc71d490c9e1dd6712b96f3653cdf56dfb264105ece4cdf4539f66fb4d96b4cd414c2d7fa2616abd096537dfb730cceed3cae60a65cf9)
(pk 8 26 0x1eec3ee5a06a4272db505716b2192e293930a5a6673e43453eabfc8fc2fe5713271c17ecaae1c4cd61d484373ea668d116ea3e5a09aab9710bfb60e97369f9b52c73fbcaae05a169741cb8e6d928caf7638955d2e9088abc569944b607a292cdb0486c29e3cabd33cae2977f8ae5f6d13f31336d3be9763bc91a2966e99abafc373bce3d9bafc7623a12da968a46eb16e1deb8c955e42c0f39a2b3737dac33e89b4450c110b16a347627213dcefbca353345639cd7ed6dd95e6b571ae16d6dd81fe6178b40bf373944b667f))))
(pk 8 30 0x20d2eca23a667df24e04b58e635568edc5147ef541133555b6ee0f5c5ea1d19258fd052ec28d55bfa2fb0d985163cc34724e386c11f77f052ff3a46acdbb0cc848e43a03d31b1dfb145cbfb2b3c1d97551dc7e822a44bab28fc6bc43da59e65b6eea71456ef3ef735f2a8e19996cc1e60cc198f19a0b3cc6eec641deb6a89a1e998a285723b91e23d1fc4a672c8cb96a95388897566a90668e998096b1e0a4efa9065c946bcd630b9327aabd844c373fdaaf3ee5b024fb717bbfb1e489dab1b17c447753e515ea3b963a12d490e28a745fca3075e7f318955dc68a129d7b866db6a44c8773e1b55cb)))))))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H4 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · exact close_prescribed hq (not_goal ha) closedAll

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H4 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4.result
