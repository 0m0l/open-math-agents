import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4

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

private def cellTable : Nat := 0x400296001367c9f1800619f07be000c1000df8001b1ec7ae000f87a9e93daf41ee79e000f3000b13caf240028e001e3000253c2f0400078efbbd000783baee400218edbb5000a43b2ec1e275cf1bac799d58003b400138e9ba5000d1800661d073ce8b9d0004b800579cc72e001bb000f680009c00034e3b8d00006800871c470ce2b85000f7382e04004320002a6f9bd8000e9bc6ee001f86e9b937edc1c86dce4b6d000f2800739b46ccdab650004d362d81ca6bce6b5d0004f8004c1ac6ae00153000c8352d41aa69e001250009f800719a468e0006a689a1800631a067cd2b3c6999d35ace1d466e0015d00063332cc40006a0004c659958007cc0007cc9b250000a80008400016000046398d8008a98c62e002230010f312c418a61cc7b0c641858001018460cc8b04651818001e1805fe000aa5f97d8002f97c5eccbaf500049800381785de001ad000482eaba4001f4b9ae45d97180053c00336001945b96d2deb61705acbcad5000b38001fc00378b3acd0007a2cab216858e00177000bf2c2b016257e000830003b2baae4000e6001c4569592b6ac4002c8abaad000d880070c000bca9aa5000d52a2a815453e000d45394d2aaa615e52cb4a94669498005e400366000985194528ea240015a0017a50941286a040011200037000078000093c4ee002164e93980083c0003c9ba6c4e135800831344cc9ea6500018262984003a497a5c4f92d8006812c4ae001804a929800254002b60016c4992524e9212848c9fa450006e8004b92047e00185000b523a8e11e46e000af0007780042c0036e0002f000048000411444e0020a4491122a8840005087a1d000fb21a8611642c8ba14461092328440031e001704190520e8211a40c90a050008f8003a1003fe000a9000cf800174000dc7d9f43f0f91fa7c0fe3de000d1000501ea7a4003820008a3c8f18006d400392001f5000f5800090ec3ac769d50002d800138e839c749cc3b8e51de720f038c799c43d8e180069c001706f9bd0009e1ba6e40011e001b9000e61b26c0da35e0019c358d51b66a4002de001af0002a80079c00422000190000080005c0002465994330c919a644004046398c338c519e624003b061984340c11a2600d22fe000ce2f8bd1a65e0e02ec80974520b98002c4002c20007100024800758b42cc5a9642d8b116e5840016e001822b8ad15e564002ea001a50005e152540aa29c5594d000a2800218a428e000a6288a18005f4003244f93c2809d800534001bc4d9342709914a4c40010a0013a258958003289424e000a50003480010c004120002c2388d8008508c22c47915000e88007f88821e00056218851124209020e001e90000e8000e0801fe001f01f87d1023e4000c6000501e8790f63c0821dc488ed00051800658741cc3a8e42487180039c001b4378dd000e58001e86c1ae000741a8698003086819e00189000660ca3206618c368c41c06112e304002e6001561785d800774003bc2d8b5000220b22c4003b600052158550ae2a400224298a5000a10a2284001fe00065001028007e84c12e00200128498001984811c2688d000fe80011c000660022d001140822040044e002240f83d07e1e400442000220e839800848380dc1d86c108350861a0440ce000580c83108a1804e0bc2785c1702d800504001001585500059052144002d2000d20982504e1202c08e000c90005d8004582007c1083d000ac8001f4003a80d835000750320c01c05c0e82d0005a80038c003140982405011800464001180781d000f08001800c02e001a8028098003100801c0680c0400502a0202200c2f8042e001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x8030400108000000000000000000000000000000, 0x249201e41000000000000000000000000000000) ∧
    ClosedState 279 (0x30400108000000000000000000000000000000, 0x8249201e40000000000000000000000000000000) ∧
    ClosedState 279 (0x30400100000000000000000000000000000000, 0x249201e48000000000000000000000000000000) :=
⟨(br 162
(br 140
(br 146
(pk 9 31 0x3de8437bdc7a5311f25b4ba7c56e72dd4226d4c9212af3adaf4ee94e72329ca5162b720a0b6f6551a9789e777db556954db9aacda538f761a2d902a136c3d9212ba724dc58815dcd11a5f28739bc7b74b3a264094c05f70df519136da69740a0f1cfd89e9f899114f8acb750e11240bee245aa95c6253dd4ca5f957afb13c7bc9853f75ffe925ee9729b51443f255c4aa672fd0d5093f38e7ee4c193287a2dcfa9fdd3a2db6c5b0b8edfa7bb8d862313d2e06574d517ab9a47739cb673d7348e72671c274ae978c728b84bc92ba4ab80a4fc10dd3eafb7e95852e5cee5e10ebbd54f7fd34cf9c67a93bf6e72081e9b2ce55cd2a8dd2a67b9b7ca7ba444ef5d95d3ab834b71673e18e57ca7973cb29b72ae489c6d5d3ae99a1bd2ec3244e37381edb1f67925529b26212ff39c6970b89317fedfa8b327352e4f6b8caf2534efbbf429ca2b1ebf43494cae3e764ca8fedaa2332c9459e57cd56a2fd272869aa9683565f985ae35c0f9daf4269d64482178262daa6aa17e91629b55f0d05d86030d925fcb97f34c29ae76ab8cf2ba17b0dceb797d2a5ba647aa76abf54b588adde3f)
(br 166
(pk 9 27 0x5d80f55902f273ee04b8fbb46fd7797e976d24cbbfb748ad4b4bbbf9f28f7bbe20785ea8c46d55edbf40cab81934a54f772348b4d84ff2bdc2b77dd9b7032d1835eee44dddf9b5c977ba6d4e111b9b45668f9e259962995eae2bb3db855e5bf9b6aa237e9ed137152f26d7fdcf70649bb135ef6e9d26f43936d21a28cf53cfb9a1de516712b7486bbcab9377ea8eac03e6dc88c6ba96cb8c893ee6dd4b2ae779a58ce447db5c34e5fa4fb24ee067ab8da1cab9b7bb12b1429bf08a0de80f2f5e4be18beaa452e3ab6954f20c81928c0b495711b5079a515cdbd5ee4fcbba59c9c74cb68f36b94a4cfb113cc7aba2b1daa32ae5f64c68da7b8dbf3dc95a9ee79bee6fa4fb13f1a460a3ecfb6aa1885ea0aa8c8161c132e0d71b2b223d9e436fc36deafda31ec0c6eebf38365410e1d7c7e4d997de8455d7faa36e9701e5648a4814127e6f47e651a2915b53f5c87b4daafa47344f361d3697bfeb)
(pk 9 30 0x2e2f66c1f2fd2894156d6d48194d87e37a2e89a49a5aa82e07aacbfd63bdefe4a1a97a26233ae8aebdeecf7a59584b77ecd73ef2976050ac1343144af4382e5f03d51bf43e4ce1133434ab5e372de1097df7c4957b5ba2ed57dc7aa9714aa04d437a07dc74938c6a7181e17a488ca728055b49655d11bec7e32dd821af6d0ea8d17458555627b0efb496b83702b8bf499bf6bd943e02b02c22d9bd8703c172fa2e27a49af580527349aee23b78eb7949957d87cc680a1afbe92e832ac56217daec46a5bac1f35c0e9c5b7b8c3c6a889ebd61b2bc922a8c43a2e7c1dfe5d753a489eb606a8c43ba41778d95e6fb35cbf5f5de70adee0d932e368dd45e385ebb01a90ac41bd6872f8552e2773f5836a32f7c8eb095b03de42a972f8ec2bba27bd81f51a704b545c02a2f6f297ebad626af2224da2ea19c6bb73bec0795fb85da92b4b855ce5f546bd9eabb3dbf7bd139774e14ddf916e2e086d7177c80e543426962faec937b976a4a76b9eee30fde4b19b06f5e5042d77b8f6bb299a2ebd88c3f38dd65145d6d7e7bbee9cf7273edabccfb9)))
(br 160
(br 119
(pk 6 21 0xdb9e4f3eaf3252afc8871474e253d159d41c2b4d0509c6fb8564602a0927544f2afec2bba7dbccf8d5573df0c2b97)
(br 112
(pk 7 26 0x2fa4cbeb1dcf10e7aca9be4ea13b92f3995cc37d8843ce8ef04f05f2b2f75b0a5548abc9a44cb16c368c45a4d5a9934693e5585737cb0c78737ae520bad8434cbbe8f15a5f0e44c27f70aade8b8ec7a61ef153361a7ccaf7e22bf19575187a15d5b7d86b7b0e9d18773397981619c60ea75ea97815136142699b9fdc2a7b83cf792d5d1745ba9255625fbf3)
(pk 9 25 0x1e57c153eeb0460bce11f1398bf75098ea3456c38f6ca735d7139eada40e8993a79699f0f3ce0bbf7a3d5abcc14e3031b81c3512f267596f621cef5573ac32ca39a7f34e77139893975d39ef44f488ba5f1e823bd92751b94c1591617127e4ed5eae711cdd61ac37a1795732637c26373b9289fbd070648f1f60e924aeb139c757299abb9aacf3896658f3d5d6f482df15cd9f6ab494be183a9285ef2bebac3b287b2f1e739b74961d2e9550844947aca6ed97b270ef7dd6792b44de2a66167149619be5f5ec94b71cf28693e0e2b27245ce4df3ee39c1d86116f9345eeb7a97a3416c380963b13bac56f153344d7c653b79a672e39c1fdc0701ef5cc39faf2986de8dde3a54a532df0893f656134bbc7bdeb9f679f42b0e65613e2c27de9376f3baf8a6a4751adf38b5791966e6a264915d5871bd95a979220b9aa9d335bd170aa4bc94fb993eb53deda34a9a8de6db439d5cbd6f45d16fb0d4e89ef182c76c34bf9956467dbccf89)))
(br 180
(br 105
(pk 9 28 0x2ecdf1a17eefd96c827d9e48d3e8dbbb038075da9d332093f7911fd9bc1620d594ca44256187ed86f2232b558367ca5e6e2215d0ae1c2b004f0cd80bee074d9c6f2e2537502a86837a2eb783fbb469353b5e1106a50fc1b7aca43ca45249b52db7de6ef0ebb55072387e532b21e15296579b6e3523ac753884c3d3ac397068529577af5bed73edd7050852fa33ec8c45ef92f99be1fb52f475ef526b16502869abedc47c4fb7b83cd1570d4ac1c9f8680eea29cd93794c32dd9435767d0d7ec9be6ca0768cfb7530c8eec5e86a6828a6d779909a7ec38fa2872ae17b0d63aec15422d793f4a9288dfb219e6ca950ab46db9f65d6a0779a6f0b685606b1d621af215bab0cb60de4bd568b96c9df29721feedf22cf3ef940baa32dfd9ee6543da39a23298f3ae210154ca5e636f2e79a7fd60760e4aeb45b08688c8e0d1fbf4ee5623cb88f535215b565084a5a39a7bf9847be47ddbf)
(pk 9 28 0xd7b3f3a8d10adeb1369dc8781bccbfca05c357e3f2fc5791298171589f09c613cb93435af0701c469aa2196ce3fb3286aec22a21acbc914de24d2691bcc6f05a86ab268d084354ee73adec05eacacc98a36155b0ea1970adc49cab0aa6b261ffd8dceb0a19f0641d840abf09c2c2b03f938b482e24e5cbf1f897eb65328d5081d7f36744e959a9c42ba764c9dbdcfaecbdb4bcc2215b7835e6c29768df7be6532838696c1755b9df6dff7bd2544e21eb64a6b6f868ee285de68dc371a0d0650c9433be0e3ba98ef29d8e53cdbccadf971e4f2a643ca4dcd6df4b8695805f764c5655cbb372ec0a4bbe53470acbe49ade1bcf80fee299aead930df7dceea368158405c9a864fd56b781dbee74bf581bbee26fe55bca7976155f9b5c0d65597de87e051bdd26bc81d7b64ca46e064a1bbcfbb540a1d8856f971a57dfa158f0940fd74f8a18f7526adb4615b580a4e6b5d4d15a04c760e772dd21b43a862368c3f508ec833302d47bba85e7747a853f1d468db819dd42236a869aca9f6ab94f2e38b4606970324a530521ec8a387be74b))
(br 185
(br 105
(pk 8 31 0x5c954e30afd3b3eeb18ee24aa75b7207dc98195bc73e68b27dcc724607f1f3473be29dbf764953eddb92aab2f64d560b4783e751096d33fb16f53b9479d516bb2a395310a66cfca463a2e8b03c176338c0b83ff6231bc77d5acbd764050fa07d4727584e30381e37a960269f2669d5ecd0b689ccc21519267bb736a7ceb9a0a377b0e6ddd60f5e91f551bf7b4dba565dd797a03e8586f4ed3bedc9c528941f63c426a2de549abd85c5b31ca7ddb8e618f177501e0b8151cbb275de5b6555c4026ab1bd7a5653ee14653611bcea4e8582fab975349e0a66c5af6a1995cadef37b9a9cceafb5f22c8ef7c3)
(pk 8 24 0x1c8433b7a3b18ef30b8da0e79ef88e9344b29d6c472339aac612983e5bbd03aac16c89583b6b0aef587411336d6448117c9e156bc7734c3861cb686f2b05b0f9c9d1ddf839f7f7aa4228962d9bbf58615ef9ea3f6bc0e067b09ce435d2c1735c4e8e233bd254c82e7523fb97a5d07c27ba6652dad05ce2da2593f7ab22caa52c93056f7dcf73d9ee5bd5cab9d11cee694dae5ecdaecbdd9d916aa96e0aa4fdaa5eb996275d6ed55a5904a5af4149d73f586b3577a500b7aa49f3d8d70958a4f72bbfe28f01772471ac1ae1bd18e73c1dc42e2355ce917749d9a05d344e47b1c73ce39c2e37255b5f876075fc7bdc01d276247deb08f7b849d77934d7c4eb1122c23bed704e77ac4abb5dd64a6a279857c37f388d7625e5))
(pk 7 26 0x176972dc0f05d7de2b3f45cea9f0ecf41a4bc245fa7116d7fb610f63c2f83dec616bef8c31eb6479186b93a6a392e070b01abf7a271e9ae0ed7cb69d0585c816fa3d3ed62f8eee9cefb6f8f44ec21ef5d1)))))
(br 174
(br 102
(br 140
(pk 7 28 0x12bad72ddf629a730f4f94c520612b62d9e824749110e037739f335d0ace533094d38c43ae9ddf7620b498f11e5ef9a718e3d112f6647dc7a65a91e6a9a53bf1a812d710effa74ff8fa11e440c5c15501fe4ade3249e9e43ad1a99aa7c4090e7708817763c71aeb6ba52872569f251a610f8d43587ccf34b83ee9351add0d44c6b84a617)
(br 155
(pk 8 25 0x19fbc6ba0fa9991f7e9266d0eb8948e478d29593a0aadefca3a52b2fb0c3a977d96f4405cac3e49e25ee667fc215d2b5b121ca57923eebb8c7d0741f99389bee224440bf499fbc6792b4d8454299c217fbeeb8939a842274cca8b8a099fbbb9a5cc3c4383e729985e0137eb0922f1dd7089b4ee3750b8a67670ac4e1505c421a9a0702fd223c93c7f60de2d702ae4bdbae52bf265e05cb8273fdf2276f1f41222771b9e3c21d2dd32099a0ef48276704a09aee20c1095a845af21b4b11e95af4d7eb0ba4254736b5c6bf15109cac2991daebf0381eb73a4c432b0338a5f52f64a3a75e9603e8ab3f5118ee5ef1b6720ade2d03f1d3317)
(br 165
(pk 7 18 0xefd7bd9b64a1e86f79a71aedb8f7482d4435c444da44ee679309382d44dae2225991d45c4639af245b13a0f3ba4c7a261334122df0a483861df6ce17987928cf7774bcc544748dd04eb73e99)
(pk 9 36 0xe0aa6dc2f208ec96ed9d333d96bc9fa433994d179d23d6258cd8445b4b44c492b4fa9cbec339b7d2e0b33c1f7dbc62d302d5c6f4d0db2b45cfb5b73c21bd1bc8b835bcd5be153ecfb9986aa7955292f9266b57f2085d65d3f1e14a0c4c53a478847fbb64fd132886942f92f19a9ddb073c836fa5c8161854be3a85bec92c0a856f1bc999d4b63d3ea77983f3a24494e896284ce74db9042225ce3df53b816af77dcbc070afcb978c22a2e12ca53e24be2771048d133f2a3b3a87080e8f497aa86e5e270d398f5e32515a7c079aa5e7d93e090792038d52f7103ec790247b9987d42a89a698e01c7ceb5c114d25159377cbda59339d01d1f354930c4c342e4d86f0ad1f07045be7723ec29217048d3dbb0c84e51936e7d22f6967d94fe45a492b5112296f9351e2b07d445a5b1228d133bdd924f22a89df81715bca84d747d097e10d139dc5ab72fc5b05c1f9a40845eac21bc4727b79d38b9a3826a4c4f1778a991e9c9826e04add3e5434786825d20b5086e13bdd))))
(br 96
(br 140
(pk 9 27 0x58847d543212ce3a938da33dbb229d492dc0c2f5d8c56a9f0e3e1d36e52042f5dbcb466a535d1ec79c67d2862778d175b8f01b8f2da48e8a62647b8c521d5ecbe3dca322cb352a53ba658507c3df33cda88f4ab9ca7759306d241f42a7eec47a0674932ea2944dca82299740fa299a9253ab0371e59e4c0cc853e38bcf942d5ede5cf7e93823c53ebbc069d286850e312bb0e9daf1b2242e2c9b9f2a8a7d7258e5e9de22fd0bc0cc5093713f1e1ecd516189cbe8132542ae8d16d74e36cec9a148161c0f5eaac99b0e92eb8753efb73fd179b075a89664c3f126c3e9d1b904ef392b29c3bb9eff8dc1f7911062d0e8aca51f845dca10e9f7fd4329d6c5b3d8f084b7589338f53ae836952b23f262d88749e72eac75326444996a1597cb60da9cd4a61f0da1)
(br 155
(pk 7 25 0x65df795082f2621181123b65f50bc8539d0b29644341335af2156651824e5e72b9cab9294b3d9cdf599be245af5739bf5603dd478266813bedba87ae59997ae4b894117bcadfa204ef81e11344f139e29ef9b43ab1066b1cbec8bf4a4c89497c682f5ec3afd3b5be5f3ba544e038660fb2295b382504c9f1739cd42561697de4567350b0b6799)
(br 165
(pk 7 19 0x8fbe9b241bc5133990b74931e0aa071bedb3712b6e598ab856dbf4e65ba85c505463e6e50329bc88fbe23c5cdf924d0729cb70a298590ae64da26fbcdd03e3448bdefa8525e34fad9c826a8f13868f547093a5b30f9f0954cda1b8866599)
(pk 9 23 0x2742bbaca0d97b6292a0e8f267085e16995c8350cd76739994f7cebb7c22ea29de9378956734e44d1e5b949a85e2d18f84e374c3a3965e5311f03885fa1d7150c6ea7209b5cf7197cccac9d15af576df05f8494a4e647c9995512216110ae9c94a4bee2c336d748e15399563da540f9a0a9c8b41b8f0fa2406cdcca8271f4d15929cf07149dde40c8f4a4788a56f4079f40edef123cbd83bcbcd1f23c56178dd3ea16c41bc2a3895910be6c071516f292a75cbc97ba10d30a7e9f3ba9c112ed2bf42a069f5398436c9cfa61f36f8a5568cdb9c6c50ad7b5bde51c116f9b894da71b085e77650c0c281e5b558ade77d3ee2a62da6d9e6fb0a6d1ee2a147d3e9091f53857c25836b7a7d8664e2e23ec3cc98a80fab11f0bfc917d7bf4d1cd186177d94a7678389026ac3964d1cdfa710cb96e09372f51f2ac44a412ef13b22209df3a25712b094ee2456b78f54ee781a65af2dcdbbf4a71e656d0258a34850dd9c9))))
(br 78
(br 106
(pk 9 29 0xdab732af7e476f5daa9963c0d89384c1b514f92bb54c3b702db70767d14f291ee3eab204cdb9b4156f63db89256e02db53f0eeed3023d9b7d547993ff0df5e27ee624791eaf7245a2b0dbe4480976c904eaa72ea4b4b0dc25e67b22dd3f3bb28b70f9ddb096bc026854869f57a81347d0667b27765531d9617feece90a625fa6dec7715ea566cf2a596e5f4ab0b7dffc88a28ba2a8e4bb5b95bb4f1f4b97d7b4faff126530e825ca541613af453e984c13872f5b704b2bb8ee1343055e70c994924e2d6f9266dd625181b36f84ca772dcdc538b80da99deec04c92f72b5efb38aa60854f461db97b3e8e2e1dedb226dc6f8f0566ceb9c56bd7a24f95ba86d1bcd9125a58240fbc89ca1cad95edbfc29812a71eab927f9098eaed9102e8664432f07ce53629f9b0efb852f425451e729536e771bdcc2727fdb38fff1785ebaa9868f53e8b92ab724e533cbd7140cc2a8b70ea7e49bb3ca4fe9948732bb85db47de964430f80f95bfc2dff77c1794c7fdde114d761df55cac27fa6dc93edf75ffed7)
(br 146
(pk 8 25 0x395e80db9148f648a6945b3de50f6ff248a813269609951fe0d995a888b1f293e24dce63a0aa06c254b60b26078de826dc38cd4a6ff909e538e9f0e36b822527c4d2c4ba3398ede9cc914cce32aaa9f3903c19af62736ee78deeb9b80bc21ca1192732135554e28ebace89413241256a70767d7a09c10ed83a24bea1c6975dd4bd07449c68cfc9b70753eeb96e6e0aa51bce5929715b9da8b5330661536e3b25f78eeb81e956bdfa59bfe64994fe117be5ffdf044114ac2996faf582caee1abb)
(pk 9 28 0x36f304352df67fb0e5b4d97a6ced4c0bfe5b3a54cca51a6c4de911049af93fc3dd2eac35ba3568d75aa65cf4f8dfd444ea4ccb40da52eadc11a5826f69b27e4abbf1095a89789589b129526a5bb084d1736f2a964a7fa54e3dd3aa7dc80bba65738426e68d719d9d7b29dc894ac4ab73fcee08ca9d3842edf1877ce33473ea9f26ba56e4135554d7ae50efbea637f2acc6f45c3a75392da13850a736e710a96c9836852afd4e97545d4bcb6560a1d4bf2cbc4566d5e85e9f5fa52b16f9e56386ecf25bb294d0a7fb4609a1a97a2ec323796d9106d778212efb0ffc14b466fe7ea59c5ab3a94c952138a55dcd934a4cf212ca6489edd9147d5dc864d112ac9ca337c2df05d37a7a9554df9f4f57b231c5183690ca67405f09b7208a37fc71d5acbd821d62b5c5d4c9a36af329c16f9d4c1ca60ae96fd2628ff3b271ff8241ed5416349d10bd2f22c7cb7ca5ff1d91dd816b8dc7b633561a4eb5209cf35dfae271ca84c354337db3ffc0893fab752ed12dc0fcf8a5afbd125ed2c65baff7330e71a751f42f70b5c95c9ab8b1912272c13db89c9be22556aac646e6b76a59846a6c9)))
(br 116
(pk 0 0 0x0)
(br 90
(br 112
(pk 9 26 0x35e4bb1d67d8628c0f9fe56f23b5cfbd1ca9874209fa94e792b42bc615f499e1b0c0decd8926c3788e45e890aacd871b937205ff7485e5bf5c073d0d2e2b75f3ae69492dbcaf4a621c8e374db89c93936c1111fe15ade84fb7018d2ed6e4dde874498380fd2119501c731371f026f5e5cf035ec8ef19d5951700985e9d3ff672f4bdbecfb2b31205e6e1259df7ea5ecbbbd533d576e9066528b9dcffc137fc7d8a1cdc2f9b08948ec822ee0d9a30b9da53644bdb8c53bd2ee267acef5ce21906dc7c775b868ee0bd260fbe2d9f287fe5f03c7a2b50c439c6b10ad172fbb93e2273c3653ef8a1f5d6ebd3ffe43421c1cfb16de4b39589032f621bfc50c2ab6e219851e44e5feb9daf18f4e3ac43a0fae79e4ac340df6bd4722e2b7504ebdb574cc43d74f8f476d39ff428f5c0f384f3a3b7c836bd7de58f)
(pk 8 32 0xbcb15bfb77a7395e39814929aec2edef4a8b57116ee3e370ad76141d2a5224ade8437df0337d7b50819a8dca42a34e3327138f91124a8b8c93170adfe03ffc92a10e88f81bf22dc1b7571429f65d72871d42d3e302a629b50190f92476a875d7fc9fe8ce7b91fff60bfcc72cf5e8f2e339064791f71f0ace5dc923a0e478c0dedbe22242dc2475d2bb15b7ce3410ac8fbdb896edf16e36ccca790bdc8dca52a7f997fe2b32217c7b7f671dccae37abb15a85d271b7e6c4c8d5ebae0883168a37dbaec11129f298dcee7193271d0a6d130bd0a8fc1))
(pk 9 28 0x14c1baef0e3794cb782272ec54c12b06c9b25a597ae3e5ba746d81824acea9f2526c90df280d1f7a899c8bdf92adfe2f6528ebd7394ccf58c9bb0dc959bd214f7d2a6daf51336bb847f253c92d83ec9a14ff06ce9ab138aca6170ff9b30e824aa6f49268ff523c850bb8f91548f9524efbd4f653e47ffc9a0c8f4a49e96dc0339bbb2936936e4ff7fdd25b98106f8a75ae35c955d84562899a5cf38c7a779a74ef9ec9be9a94c5208224b758c9c0c7a772252da8d5ea2874df2227b290d7b6bc9ff13ec9dc166295627e0b3ba7ee8942623a97241376159d5c82207b9e992dd247bff935fe0da6bea970455ba463bdb5dfabfe9253315ae24ba9cbd253eae9cbe3e5b9aaf9036ee94fb6a09bd2082444e39263712cf8a611ff851b0e5b6b8ff35c5bc1397d96e4144c1b35e78f10996c84c2dce855d8f749fff5267cbecfb71c71d1c187a3b8537726f905d8e8aa7d83da93f3fe3d111aa3a49c934bdbae91394747f91f24687a8ea51aadc931ecdbbc7391b9040c2252df0c1178eb7ccf29799a89713a54bbd0dfd26d1f))))))
(br 180
(br 102
(br 112
(pk 8 31 0x26b0dd653290e93de51cb659c51885cefb736c0f13f390733dab8242792e639674581e6db5748615cdb2acd12aa0772c3228c72f6efb7fb09ecaaa5ea8c0f1466db19352e27a6d518745181ebe6f9e60866d4f7adf3488f2e733451821b2a856c509f1f4346f26c1c2e05cc628d222dd7aa58aaaf231cd9d26e08fb12376634986cf837fe7102fd6ffb580e6b4d3dbc66510d930d6127ec32eb59922d5c17e9)
(br 140
(pk 8 30 0xa2192bf4aba75ab97fec10c4f29bfe0b5112a8a647757e972ff3f32721874bfcaa5de124451855d347544303c220e89422717ed7e52c250f5d8d7460e9e94d983d1d48822be45dd01a966f12874f2d487ffc08726949152daafd0ebec11a72dd8265f5d4c8ad4c110b739766a351d588de5bb9d4e993997176244ad46856a5a436bd930596c96863c1a8584542b789e52fb73c78def2f30fcd69f0d1183fba1735e4a0bb3f655146a108a5c3a5de162987acf250dc9c70fcc09edc6f13c5196ca625ff893cfc1fdbcbbf605f572967fd2bad42d5c172d8adac8f3ae96fcbbc215a972e53928e8179f9b)
(br 119
(pk 6 16 0x12647888f65abc73023024d83f4b5e6b0d137a528ec9d7256d2f688ea8b91e6f2e1f65c19a4764bb1ce8d2b3f539b4d1bb5749bd2a26a74cf91e07351a2433f8f4a1aff)
(br 105
(pk 9 25 0x176bf3196c3416ff7932da6c0f4ebc82e8f362105c879a5765b04318d1ccf50cd9d37f67dc6664c170992efb1ae43781d7e99bede4543979b77b05cb6561100e564206757d8212ba761918df470078bb2f3aa9c42e45b630d0eb5703d869dc237c56fd5f88c3423d55c874be6af30ad1c2b7f85609603fc857f627dd18c4615839d83b0dfb29369c88ec62de867df9849adbcc1153c4b354e919ab838563a6aafb971a32b121a3fd976d44ad221293cf9976225c5fedab9b6c325f4cc911d885f6e9d97c9cd26aeffc792326e68465ffb0d61e901c8b4a06bb6185e1a47d6c2a068b158180dd7afe28edb7bc82fbb0acbb8b2396c16f3cf00f550648279355065777a5d8d72255b8975542972537dfe9f6eb936940ebd9a15a6f49a8f15c8551734735aaafd2dc728ec34b9a37525ef5af351d0fd97753b00f5bc2ba1cb97676064c61578a5b5d7d8b64647cb3f2d7ba4d587be75c6fad80977586216bd42b78a60efd7905fcf8b0eba437ff1e09bf60e11498e468b7c2044e526a639678e686bf9f)
(pk 8 21 0x23d74cf6fa7d7e7949a5dd27575de3b5f87ff1e6d715fa6af5e38f5326b35510174bb94c8f53a4bcd35affadd22a4eaecf3bd2fcdc37ba23ffdd25eadd1ee26fba8f584e935b51a08d8838e6f92f9ddcf4d83a842f8bc5fa759b6720a651e3d2927cd444117f9d41a52560ebfef1daa47265fee3420d08b5966e91596e67bedce9702fc81c348ef351df177ff11e897d3a970170d52f2e79ae95ff59d869eb167d2fb76fafd766b3fca67172a274ffcc5759d3361cafa2ea17fdd32e3e3edf139be22e5e0ba9af434bd9a7fda9c0a672e59bfe214b874b7cea1398f1503a5)))))
(br 96
(br 146
(pk 9 28 0xef8287accef73c223a17694ac4b551823ae3936245481f94b1c322fbc8304839af5981bae7f82a9c69b5d9de0781f2203e4c878663d13a4338c0f3bcca944be5660936888255557e85e4d83037763f28652d403893b98797d1684c7aa7138365b08a3e03b29b82594694e95293057da1c3511f22f8d22d297b7f8ac0e10f0335ec9b1790a57e86ade06c5ac41933751331103ac75886cb31187e415bc8f81dfb2184a57e4755bc0e9b3bac729e42c48534a070d096ecd65308866d55e9a80f05331572068456ca40260daed8384391579118deab471280fca72fd3b97c0ea72d82cebce4e916241275074c9285e3b1d46b0895fe138164250c58dc8e0d86a9cef941d39539372e08a671f2ddaa1ac10eade6a77538decdcf2ec33c936ab3bd35ce03d56a69d6138efd11b570477adceea71ad09823a351a0d3b03805f1611d1a53b487b9e5bb0c76476e5ef26a244175ca4957bcbff)
(pk 9 32 0x63095bc38f46f03c9d856aeb2f44b51508c70382129b55fac8b90fdc4d54242a088509b1c12ebb11b51ef423e856d0fd3712dbe5ea528a693b626a078de27c12767c4f87ec091f08dfeb03b070cacbaeb1bb88ec25bf6609ffb5e6a9fe723706ca57a2dd9ee2c118c494344f343cc3e535ff6e3142fe1d6f33c46df09ba410bc1b47d18ea1bb1dbd66f83f6af32928688a79e23ecfc2091add50cf86789657dba6b5effa7d432d18ec7aa16441cf3e717cd190a2eb36aebd05b0c76a1238f5ceea3403b9ccf7fca5aa51f31228e7fd1f1a90c3a9bab2ac4e15ceb7d3b56a5e6aca06c88a33546a85ce1f81a2522bd20986d5238e86e8f8919b0a11a750365476fbadcf65e18a2b14f7ead7617ead22e706b69566391f645de1aea84bad3613619bfe77946a713efb9c1f0a26d570a5f5084b3c277fc56c375acbc9b6784b978c7244ecdf4deae298ebaa1b0df9d06dc5d5ce47cee21daf0749cc8e50700c95be8e2b45d3336dabb28c71dbcc4a1b03cc8a860e23ef34d90b9e69cef3108edd608628d3a7723e3a8695827fe9999f8447c853545e104ca5e2f36e0ea20d8b1c1c428ba2ceb339d0fc36f3a67d9a135db0a6dc936d5c197))
(br 90
(br 165
(pk 7 24 0x19c13946a5ce3e8e3394de61d714f845d729b350dcef2538a9cfd20d4bef9761ddd4fa4e45c27dfd9c1a822f7be1ad711e6cbb822fa85be75a907e42d61ae2c60bc88837e9e449dcc603d51a8d16e6b0707e12f28e3507e47faea71db1db933c7ca1daae729df01d36ba47356cec17197660bf62cce07f82b3698f)
(br 163
(pk 7 15 0x2ce0bd98ac915b5e9aecd4bc4f9d046ce7d4660daed8cb371f6ae1acea5426e817a11ac04c654eb5ebc3b609aebd5ec1789031b8d21fba9339468670adaf0c1aca6a5316e3a50ebd7b07)
(br 192
(pk 7 25 0x4cc2e153587593478bdbdb7c34d661fadf66b8d7c46387f3a4cc2c0be723f048cc8f31cfb21d3ab04de5f66b0d81bfd517317458554ec3353589d6f6fa8499f90c70d83f9d0c76b85185ceb6780d8f45a8b95f1e98dce2783dab84e0b8c9b6747a86df7e9c7de6a2e4bdcd87e7fdbc63a14165b9adf63d13d1daf)
(br 151
(pk 6 27 0x3a54d4be2ddb1e9dd424aa98c4f10d88e46842ea3bc5c1bc44eb91d1cdd2ddf645a660b3a88745c42085cbcbee749553cef89e3b508f44f94f2fbc11f6e51c5f8f06c4b0af0daf)
(pk 9 30 0x1e60b35c913a82e33a141fdd1a5ee3c17868bdd896ebe8b9ae75289594c4e0e1a46e0863e19d7be4e81c1a05cec28ce1a2b032fbc70aa2ea745dec1a210b03b7af14e30a85ec0b045be1c791e85df0ad7b998fd9f4db9bf1e8cecc5ed171e4eef9d4d586c179bed44360d2982c3f2446765350b8d7679862995a3d82e2a376650d19d424e18edf1387582999a757973a52ec332c7aef381a9d37c750fc68741fc79f66165d4e3d1d91f86f32931bede4b30594a85e6111d93aea389d8b37c68df0938dfb166baec673b81d622cbec515425e0b12df0d7695258f5c9d0da258bae0e45c7e5bd9be216cc2c262e23d2abb12d52975de70405ce86f3c5ebad0b3afb009aec34b10de797b1e0b97a8e632c41cacf2b7b05f605c794966eb6adf05e9ca1a2dfa47539ae0d96242b7885bdb8fb7df6ea5de2e4fb1d8544e77c30375a3de397c43af68b79baea1588cecb2e091d0c7e76ae635d1dc05e17ad82e5c66c9f5d7b388f975d5103bc8eb7b23c17420d47075d6bda2d421facd621a79754cb9ec3bd4db05bfaf)))))
(br 84
(br 146
(pk 8 40 0x33bfeb12fb9e29916e39773b43aea7562fb0a89d435eb8133b7c7a90daa5b9a5e423b8ffe52d7a537c187fcce940c83762577c565f4fae7bed6252bb71c46095db2253036a5b1c6ea0499ca6f6ce294ac4ea90d766a6b53819a5aa4aa96d82e412eea5ba4227fde4ff876cea3ff172ee77d96d7d171191c8b93f9a4ef94a74bbc12c59d48ea706c8fbec76855f45d6f52c74afb9cf45377b5305047511bcbfeb7355c894d54f5fab79b4ee9552dfe00bc15f7fc7af294ce27e721f9da28cbd604a1c97257542b9e5b8ab7525a58bfd2058312888605296e5dde9ddfb34c3470e4765291cb7ba25ff91f123a29dcaad1723a154b0466b5ee7a6da34b8f5766915b7dce52772ddfaff9b8d799dbee78f4ff4cbfe2335819edcd4a4066452e09aab7748d)
(br 122
(pk 8 20 0x27caface35d06e5299ae6cfc4ff2c4eb0b9c68b948e3bb04b15fa05daed54f9dc3a79def597b825f291c774bdd53aff5c4134b3b976ff35cac1abb15b50420b9d0a89d1f421138d03c0bc272e0d796096d3ac9fdb911959fb2ebb7112e0f1d146a8c4b894841e2ce1a51bc88c63b6cb2fc383b2759195a6c2ab611b1497c320d8db1181e9f92fce18b9542e60bf41bba1197a71bf4b3aec4b0d1ea6fee689a231abbff)
(pk 9 31 0x1a93406d1f47535cf749d90fa4e44d9d972eaf7f415eab8c1d6d2091f5d9829574b1474dd123ca6b539cadf16dae4bb8cd9c5ac0e9582545dacea69ac56c152c733774ba24d571b29ae4d5b4bb0dbff6076eb2abafd17dcaed820b5edaabcd94765be5212718d04ac2624d2e47c42ab2b3aceeaacbc6f2ce1a0b3593b0ae927d8cc10c5e8362153bca66bd9c767e1d75e74eae72ceffa6c8c4281e5554dd2f53b747d61d764ba7e6deb084f888265dad8ebbb3bdfacaafb52e433141b726b1cb5d12dd24dcd61869c66a35d5a742e4d5da6c1a6e9f20b549b06c8a5cbbeb1199131c6337674976a5d7994d916f9ad0a25564c518c7ff9f6d77e8cb74747e0827aa26e328544b2da68e4ad87aa9d27d12ab079346388c248264be1c77d63ae75b4fd4d4fc4feece3e03e6c23b2f355c61aa2bc55607e099aac526c564d394fd3ad70ace47453a695dd08fcd04352f5bd65efd559c6855d5d81e2335c7336173891f5582d74971d0fe4309d114992e94e2a5dd9ac6b1adf13f2ced765fb194d71afd23e23714d790e9aca7ff47)))
(br 106
(pk 8 31 0x137c85e4abd748adab63a8a669f73da333e74ca9f4da2daaa2151d9e93edbaede39ddfa653c705f1563e9d363b9e4ff5e58fc4537158ee792b57ae1b6f5cf4dac4dc1ba9b9ef1c9f8ed365bca85b8bc6e951a1b9d37a0b0a9af0c655bb2237bf49f99e9b3b86aeda36b8d706a57f84a4e9a6b0edc786b8b9c6bd8ffc6bbe22d296e953b8740c86a7cf8fa2d1ff647ffd94974fb5795e93a1a3779df3eee8d46eb138ee7b46770e93f4d86b7d0afff4857446aa9f82d7ae253727927416e5bea24ecbaf59e3ae42debabc56bc34c3d75e4cf0173a1545dbe530d72748ad44357dc5438e4a21fdcd122c7719d2dde4c3cd62b4fa882f711b8f469e75e0e99c9f21c3771514f8ada9ff4b)
(pk 9 37 0xca4fc4e58e948f2c711f35e795ab1917cd7cd4aa2429aa58f23f2b9c05b5ab0662760ffc6b6f1d64419dff6af1cff60adea212da11678b7a694ca9e3dd7119138ecb87fe3dab46b61d4bd2d8e9b5e65bd8e3b3fd32563c5bd049f635cb639293f5bd2ef6c740267fa15cb0c79bd75d21a15341551983b32e7b192dcbd2ae946f23e60b48953fb10e3ca6d159496e0ea561bb9ff1497f291f2e772c7b78d56e3b3fc8239c11ede59a2b7144a5be7c685b4f8e86ca97a090ed8f4a7191e6725eac4b63b0dff32e08ecd81de6a163d75564dd0e45ffd3ea2bd97f2b469515b58953e499aceebd3fc341d97a5824e361869aff41c65e898f6ae37ba463a7d5db0b8352a416089a1affc79a482f25b10fcae7996f4f6e0dc653e8e3fd1290c7fdc73631c121da596e3f3ae4a8f7fdafdf1af6ce95ffd51aaaf43a24e3ed9d363d53a7daac152cb6b12f72b9e525b8c7559dc47e57b6d57fda9b815654d748dcb1d269f619b5566b517fcb1d2ae29d2ff85334d236fff1ef36a3a0bb55be2219cbd125b96ca66b762529612bd3a445ffbaca23e83c4ff897ab1b6f457361a2739588129faadfaff89cee670ce3a4d58fc4ff82ed6d7))))))
(br 102
(br 204
(pk 9 36 0x7383e2084bfd86489dd4e155981e1f35856613b0edaf3f08b9c151d9a63c8b15ade07b93fe03c4cb9ff8b87a7587c0dfa5b78c73ff92e8b538b57606df75d32f45c47fff9c696fb9089adae0906d9ebc4b4b1cc8f526d2f804d4b23ee7f2f35ea381c6fbcdce8e6a7207cec146e05cea8d9375ddad8e58c79face8ff8b9ac6381c2e07d238f4d46396e9d16ed9c2dd1d82776154ebfcd6d5c0f1fe4628c0e8f45fec3aef6e58623af96d4b3525ffee7039d456bd146167d83ecf3c88c1711cd6a705b0c2a479ad4ee33ac6f333c7ffdb9d7a2bba0f416845aef33578d77ff5d471189df672f2b25c2c766fb1a96755e93c1282e0752d8dd7e41f35d9f9f76f619d4344f126573e0ea56f1bad36c330f1383feaf33d46b83c1c0387d4b6fb0cea17274ddb04e1f0594647ace7deaea8c6a9103e5a2ff93ef9c0bff88b13bcbed7ee8ea7a9598e4e918d74ecff48e4e23912351711c9ed9cbb97146612b52ca5bdb825abcd7b443cb56bd36eb14659daba754b21e352d0de964cbbff13b0de631c0fcb818853e6b5d851ad88cf3ce72bfc1)
(br 198
(br 140
(pk 6 24 0x47ae9b73588ce463afdceb3c98e72ab3f01cb8f5324a6552b7ab5726c7ef31cef39b0b89e15ce97c2b7581b57e907c3b34bb8625de7a446165b2ed1)
(pk 9 30 0x4d0923c35397babcc7fda692af4e67707e91b58cb6bf23c37039bff1331f842782df6c2f3ba085b7acd626bed7b35fd4eaf31a53b95f24c5ea6e691f64c12720e3bea8ed749d5f09c6b09d21656748da64fa5f7344674dd04b1817eb16ce7084f0b143f60b22c49c8844674b99d48fc79262a0256cad6f702fb6bd130d0a82dff13e2e791cdd67827e9058844f5fae98c6b67bac468b96de41978978ef0c0b02bd7e79c15cda58247ac33aa2ea722ff652f2b01f093315b0946a599e8f0157550c756f92f244170e83fd21618fd6e73944e5c0907d667b20b299b7fe64e5cb68b9ea18f1ef2f188c4eba6a736aa649e479a4ea9935b9d2e27c2bd2685c279599ea59ca3985d27dba4be47dfb1e1181d1e634d5d1cbfe2df2e910b0c8f5f1226895b88f173af54d53b08e7732094c8252bac0edf5d07efc8989b1e072dc4b984edf07d35ce6fa2e47726abd45ee91a07cf426fc9c8248c221987cd6129a2c16099773a645b5f7dae9351cac530345c718d3992676d2dfe089168b986ffef9b4944904f6e232867ecc2c64a32dec61044f5a962b5ed1))
(pk 9 34 0x3d8f39a6a3844d6231089ffe9d05daf1587a996fb9cd675109d8c6e7a7790570c3afff4592c7af9aa9b9988f6318cff4a1ac2d518c6b95a2e8e73bc832ed17e5e368ae2c36cad173322ced4e7535b91665462794f6f128e048efff6ae0fa5b8f54e998f5f04e19b679cd03a4f1ebcc4e3be9738474581c3f7136d3674be0ef4b9caee8b61aada8f18ebab6e4bbcee92ea04bae7279ceb3b0c8e1b7a5d1cbfc7f89e6b91f471588f930d39fa5853ac32647a5b5ffb3fe4df4b3c5d72e75e89eeb7904ffc2c1d959d28f9ac9a9c2abd05813e2cdb5da26632d82ce6eafb0c5367c2612b95bc73e4f34e3d509d4d60b61d2c02990f36e6b8196eddfb1eb6a73981d844bedc99e5b89fe5ceeb6186ba67c26cafc8c6e543359676ae7a8d26c8c73137fce6c30f88e2b5bd7e0f9b5f6d5c469d4d116ff0495af62745c777482bda2094acbe3f508d46ba42206d59a064eed5cf6e0dff9225335b0cb77544bb84b30b4f8741a1f00bad95bfee92328df86b15b8adec375aae44d0feea26a1884937382dabb55843a5361afe6c6af31f8297)))
(br 96
(br 192
(pk 9 32 0x270fc110fa15af9d08fe12b121f97c7a6d71034c8445188daae703f4242a539bfc619d9f27eac2eaf631c1f29599b7beeb05b96197daa6b5597529cccf73f93543bab9a51a8c6ff918ec34d2560c5c3182446de31c1607fad82a13992b8b5711a69eb56a8cc3174f99f8719e50bff28be6bff81f03ea4c1ab2657abe6787a1b27e2e47d9a30ccaf42cc2537407dffc2e705a6a2e7f8fc94c1b339ce51f0ba2f8506c3f5592275509575e8ef54682b72ba6f94d6673058ec0f758192b0dab88c63a6aafc8542bc133dced57fe6c1bee686ca6d5991f39dbc1eb0b7ce456ff1c939d427ca35e630e36ac4cfff9c7f98e899ebd06d1c0630b283a94ee247aa72f677ff791fe63b0cdb73850d1d93634e9e668dc03f317739aceaa7723992ea894c6a12b0ee644ce50d822eb7b18adbb735bf4e6e551f90d7ca55ab8e6a378d3345a2e2d1e8ae6a9cee1ac33ffcea19f14d3e2b256aee7291ee080735e36a8ace6a10d3b91f3ab0d85ce8b23de81b0b8f)
(pk 9 32 0x4807855f59b551e48accf4ea5f458b4d68f25c54376eace5e4e13e5116ff3b04f1e97558ffeb9a8e23d3af4c28fc11fe7347c4d33076bea7723fc3d1aab619b689a66218b9ff60aad3344d662fa5d830bce7fdce85631331e731b74a37b265303bacdb42853ff87c4b8236d8d86e7f226a39e6adce7ab1a2e6da6623c78de85129cc35d6a1353abcd572e0711cedaac25603e03958dee566c36872fb5e3d4b9d40fc2aadced52386c6fffd9e2388b13854e11e0e95b188c4f3a6daeca137231f11021b344709a8d66e726de8db0d9767ab286cff06d58ef2773b081a3cee95796aa84224a9b7ff04a7238e6f23b0395aad821586d51a99859f7442cb80f72213988e7607f55523f04c73eb274dee725c5583d1db39dc224be1369ac4ee7ffbc8364e95af42c61e691715af63ccf9f2ad82d5d9435ff30497ff9be34120e0dbad512e26acc128cc21b06858c11d059583c07b052827ba7f8a367e23958366f30b0443c56dff55d52357feab2387574ff3acac5dff9be2e0770ded1))
(br 167
(pk 0 0 0x0)
(br 186
(pk 9 29 0x671fbbdb3b9e231ef923dfe52990cf94d63d91f6a81b7cb7128ce523da6ffc8f771b9aaec224e83fdca5531e63c8e8bc5b9d4e74cd1e9b47dcdd7a64252ff492617adc39062b17fa47a5b9b88f7299538f4da377729d320b45dce47391e57d2b53a51ee71e9de7c11f488fa3b9ffe791f6bed576c3a7cc60b45c8e727fbff949ad63a0cee35d8d0bbc38d135c67fa866711b9d09aa35bdf6c8b54eeff9f7563d81a3cb63782dd211c11263d82e12958ff60fda9dc9f7d26b254699e6086a9f9d860d5f0acff1c8d169bcf2733e790d473ca3e0dfff1075e5162fcca7586678481bccb63d1a97c5f0709ca8b91eff0be672dbcc6a6c5f4594c3a0b9c6c13510c8fb672dbca6cac3f31b7cd6090ce08c7f9353b97ae2341ad6df1ac1cdf7f8a1ade08689903e424b30fe14f3364fadbed1ef186a2f2a9dc8e913d821f96de62173af85834e0bec1b27e676f8ac8f81c3aca0ba223cce6b356fa843f5ed0abd13d1c03655f04839a9023b618f532f29f6f88ed621138244f441b827485967cfffc273)
(pk 8 36 0x75f99f0ab7d871391f10a667fc28cee5ee2f197d3206e2cea79a718e539fff6d5c7a35858e46b0c0dfbdb9634cbcdcbfac7fb5cb703f823d02c3dc11a5ed339f27582d62af425e9ad7cac853ff9c3ce098c0d3e7d935becea0b53b950c79160b42b047a4fa679ffe27dcb89a9f64d6a72dc16c323f1717a5ee7dc83e6b7144d8605af8163f18e0dbed9e22ffebd759fe277d8ad821a4f3fe0ab9cbe3d13a8576123af931edbce70bb89aa34eb7b3aee73a98e09ef18c761c170d75b5ea1589ff851edec5a04b290eb889cd62c5d93dac1b322b79af41b33df68e076867f815e087c6f23e63aa33062e6093c7db5eae6323aec50b5e56fbfeb7d1)))))))),
(br 165
(br 140
(br 146
(br 109
(pk 9 28 0x1963dddc9c2abd98f85bce6d9ad3a3797cd4462877e8e5fdd4bbc97d8b428f4bbd22d8143b449dbfaa87d1dd7967219fa4f1af8b5b354de71a2e695d8db9b1664888509ade71c59b653ba79ab37fddaf2de8cb7287066df38cd2b10d7b88779353d11646f74d3ddbe9df2ab6dc2552edaacf7530130b63a8e054c576051eb7cd48b7f8d73f7e9c66979087dc35cfe3916215d91e5d0a3c9b7749f96c466942ac4ee26eec145db9a42fb9aa5d8f8ab4dbf4e8fcbb5d0f7f4d4e336efb733c90fe8b6bc27f23d34a15d20fecd4c0c8d6a47fb68ffcb3cb5c6711017dbc62a12935de36f9c6127f8b0464fe4bf73cf84eab33fe75f3c8f7dc52349f6a4910cbfb41e8e280abafe735fa37b534fe118b79050ddb3477d4916cf4e7a8ca6f18bfed14e2e2344cd6fc1eb7fcb1f073c5cdbdbe4b602ebdbe2d9ebc65331f4b9aa2fea08f491602b9fc88c6f4bb5c4b9efb81115ce32996efd1cf2f533840df9e6fa92d7ade6d29bda5fd8bbb6e79e5c6773cb1f749af911dda50a0f)
(br 121
(pk 7 36 0x1ba337911c489d86b1c6eab4b96ea6d5596e738ec890535ed7a8fc536d0b6d75235ff4f6bb8c28ef55d645ce52cb3bb8c5bf7007d78b539ddeaab1ea6b1f22e84cb1a29b6c22d4d2ef774a6897780f5446459aeab74afab33bdaa117bbcb488206bb7b492d66dbf5429aab4b98fbdc4677b551)
(br 117
(pk 7 41 0x9cd6eb8b5e2aea98ae78f89e7f1dbda2753bcc58279ec3066cb0ceeee95f42f1b97f09b5626929508a5a943aa6ddeaa2f736c3ae42ab13afa9a8990960cf1f2edcb7866b105f964dfbb0d4435f5f9ea7137d7516a85fe46eb1cda5f5080da94bd6fc6a7a09316a2e95336c240ab36d5453d5588dc197d426d297a9a8f414ef)
(pk 9 32 0x68c15844ac410c59a9ee63f3ea445a9bb5f833dbea6147077d9f515bcda3773a5c2f14a39dc07962bac452d4c49fa71af90267d967b2fa29a23d91ceeb14580ff5ac2131f5b835aa9ad4e77659a866690a45a9a17b95bd0a5bea8f773cfa49de4dea8335d9a4d685589aa9ac7090e494fee235bc0abe4cbe7598a5e754b729d167b06b100c1669e3c2925ad766bd70378901ec7dfad5c19ac8ba74fba53556b11ab831bd566aeed536e697a9deb33383f34bae3702bc96cee3d8ced55394d7c923b2fa6a154ed7ac4b7108ddcf0d0923d0848b97a7d7a88d563d9fe84db035f80867efae7bc542bdc761fa9c77471ad1725aa845d1bf78cd5e2a15b742533460d6d66778c474eba7ca23af71ad1cf7e789dfa231ac68c467792998f9e837cfbca2ca655c4627874a717d097906a7546c34ecfa2ca71e8eb94d960d4fb4db996356cf7853dfd5d20316fdc7a1d473db562f9cbdc060f9a0c0849042f65837aac5e43a3d5f4dbada6868fc02a9116a43f558a4c52e5febadee78f5625bb8a2d823f6829e66b6cbb04387dda49ad6d7))))
(br 151
(br 120
(pk 7 24 0xae0629dd92bb02a267736b7d9124c7b126fe84abeb0afea031a6a16c1e10d6e99c92e41a5898887832277ec380caea77023d24dd4da14a38629b902bc83cfe515d24c7a270bd4203cae3b2e9b57c34e4c3c9359a4997)
(br 180
(pk 8 27 0x17e1a772440c1d466bfb368ceb4a9abb16cb8d5f909b44be4ee296a53f460ea44eb27a383107cd8d57e7716ef9265fa154c0dc23f0753aab803d1efc3f7188c52f5f7a32896a73b8544f11b56e89574149d2ce5dfa0659cdb11ae8334f936970e37eebbc2dbd978e1a4259dd954e330241776d323b204b245fa1fb7d666d13a63d649d58d55db2259c0f01f36fd06e7ea7863747a77b0df95c32c74b73520bad74ebc37e05a11a4ee9f119b64ad73aed511)
(br 112
(pk 3 6 0x177841f11aad6c0f)
(pk 9 40 0xc9b57c20fc079437f15c0b7e50a97985f7d3924cdaf203cfe113b97d29a80a6218832e8cbc271f339899edd5602faa8591208d07f4ff570feec42d0814a4db0325046ac6336230f141e852466ca70b4d0f7e07ad928e93f29ee280fd79a81889b5ed52aefd259b5588ae9a5761a8e308a46828c43a2baac8e162fa1fb0ca1352f35f87538b4db34bc579644ffba0fc1e28d955930142c31c544e5d91aacbeea97f3a1db307e9904576a76af179058143a9b77974fe5988bc88d8736aac94ce250ae944aa47b7eb12dcb64159b22499dcda3d894b513079b623d39573223ce97e0cd4221fb887b7795634a70880f351fb88154f7934e100c1f8c98a0899d76230f81b844595ee9266d7eb2a8a330989757c4ea70913ba3d0bcb0e308889d662153bcbf9750a5f61c76f38623b9308588cbf6107814ef0fcde0fe8e5d07d9636fdaa772869e0b1dd4344bb0623353bc23be08103e6d323b1ecda9d713567f7e510529eee724def95672df4d8fcf51d0749b2bd0897542b888cf34f1c965c0f6f3c289aacdb6f9b4d24a21f440c1e50e69810d0581901ea42151cc34534db28d588e815f6fd76697121e624b814176661c64c519daa23eb))))
(br 121
(br 160
(pk 3 4 0x3c9aae88ce3)
(br 139
(pk 8 21 0x1b9be17ab5e26c4df9fabf73f5d998fae83e9da53d5453911cfcbcc0b0cc53b566a7af2c2fd4f59d7bb6d97ec89cf12491ab73ad360fb2cfb71b44e16910f0d719163d8a6fcda7195722d8f94deec2825fdfa5daa9b576f57bafa065344996c7ce7f6bcbbc38c48193698fb9c82cb644a61986e27d5d9b83ec659129bd41f45af6e10dccbf6f59b677b5c16a97b623514d2c7bf5dbbafdd739fdabe83ef5981490ddc745985b4ef7965b4639efd7791299c7320a7753a78e8e5bbda5db8c3172d4df8937e53fa5db325c49b423b9efccbab7b69d599b7ada335d2894ef75b50db8438596c37964497ac97bf16afaba55c76357738cefd5)
(br 111
(pk 7 25 0x32f0a38845b73fd5249144d3a5f83fcf8b45c7abd96e6d1bfb5a32edb64994bdcf724e8976c2cb63e75b48ed122ff0b8ccb07ce32445a899b5a359957090fd287af3b2eed7649971da330a930e3261c8cc24b91ba309b7ed096b9cf1b948a368daa84b1935d85de38c7f47ab)
(pk 9 35 0x32d843f2aeb318442857bbfad96e604732446ba32f9efce7770bbc26d6b88daab3d1885927bdfb195dbdb6bc46238fc82d553049dc3f7183f759d73ae77c26da8b5e29a0b54b70fefc474229837f681f42b9eeb205abbda89a74477e0df9e879573bce7b368cbf718cba1f77f2dc4da9b55dcf65f82d394705b0c4e55d24c52dc82fd4eaccef5da9b4611fdcdb38d353aab7b586d72cdb446d530affaca3013856c1243fda758fe13362173efc8b7196e6abba487be13bc25e6f6b37eaed32a111a263db55d6d26de7e1169a9953bfe588446eb22dd6d9c822338db4d2b3619debb68dcf2dc226be4475daef2a43b9dac8bcbc63773d4f53b5eb365b3f20a9b9d760c5f8926e84eed19ee72d71ed21eb369748ca4dbc385df38baff13a9dfbf4a566d19b51612948b49814c18f7ae6927ec6566990b528958abbf74d7a8dad189118962cf7413ddde4dd52ad37ad8f863e53c2d40910cddfb2dcec9acc6f7e9b5e2905d68e59dabaecef36d8735c9113a74bb7bfb44f3de882c47be88506637a3b5538e3736a8bf53a77aecdb3489ed18bb7b83e98796e27c272a76aef6c253a6db5c95d6be917cef6c914dedd530b501b1f17ef68968dd663f1397))))
(br 111
(br 113
(pk 4 12 0x4d5f584d5621f98f91dc46b7e5f87ca467)
(br 137
(pk 6 15 0x4d4c977886feb3ad6c1f38d58638417831d7328e03339161891890cebf02885cee24ca3c5c06bf2fdde05349cb5ee2d463ebf0290a6736d481f0c4ced7)
(pk 9 28 0xfcebb12fdc57d3da62d5ae9324cd8a3932e2af81f38c146198ebc4c96a4c5f6d17c5e35542f5f370ddae38a38373c11fcfc711a26d9d8703c1f5f47b52463e6e79b4c7d765d2f77e81b8dd2eceaacbb96946bd2819a4ce0fdc8bf4ae28aacb38a49ac46e0fbf5564173d84ae399f1c9ae10afad0e2490986899cc2f6e5997764339db0ce2f598a3d68e510f8e36d8305f7e4faad748e0f9ea475f41f211f8e2974147b759e3e6d87ebe7997b9e50f623ce882f33adcd230b2c42d54db2dcc4c7dd6052ec0ad7517a9b88ef35f4e34d36c0a5b83e7a5d2fd1cd263e5899c1f559c6bea5521ecfd3932ce47b3ea4b707c1985aed11f885a3b4f5280a2f22e64f3972fb55fac4d528edb26ab7e9b482e79dec2051b9aee21e3a5212dc2a6a3b6c9989748c99eb2e85a8f7d2668606252ba7c21736f1c70e32dc03bdbc7c85862dfe3e10969c75bc2a622e95749f36aad9c0f4a79af9fe7993cf687c6b8195707dc6acf30fdc5cfc231f03338a1da817fa84267359f1848416c5f465f58bf4572dc94daed3ad85ed971235251b933c4d721e1f80a2f798845727)))
(br 101
(pk 7 29 0x50fdc5f7dc4556d542ccb5e1f877ccf316adcf3459881f93dbce906f202a986276ce253a72e94d36845df3bb2edaa533496c163b79428540d4e410e89c931ed3542460e94c3f12f12096e06779263da9d85484b25ef3e088912a9d8f81d061fb9133d292b788cc7cce02b0875faeb9b54f037b4b75f9dcd2f33ce14c7c4eb7f58e5aaf764c671ea9c4e5b81bda532597)
(br 90
(pk 8 28 0x5b3dc454525c9770a35d670589e01b907b57086845f499eb6aa7d777fcbc854fa9e5a062d73dc45c9eef23d0e9483cb74c90b420b3dc628113d1c23b5c19a7c0a910e7ad420797e0c4f058162653c62114c87bcddf830a7eefd799b2cb0bc62e7296aa7c3f7107d02e924403112ae17ac4e36ab8fb416279ec7bb8948897efee72dd4e2bbcdd23102dd03a7a5cbe6d659c67764dd63d0e9ef32e753a7ceb50b64930bdc5e62b96e0535c9c119d08e24ce5fb1f)
(br 160
(pk 0 0 0x0)
(br 167
(pk 4 7 0x7bb9c87df5eef6a3a7467)
(br 96
(br 166
(pk 8 30 0x943a3d1463767e3b53a65875f545cf2dd76a7ae88f244753c4fee248eb1f1288fee0ca11205a574a207c655c7612207883367ec3f93dd32da778f74711e6494d5cb38bbcda2202207aebcbdb7b1089dcf3c7ce645da8b9262cba0cd02944b322056ecfc3f1ecdbe608829c40ae44c9edc7ac05fe3f368c78e951612a79dea42066d8775a4884767989029697556c7ceb3d943e78be2dd53cadc47cfc36d29fcb73dbce25ef1b9e6d0bcd9991b895dc3f1a3f6bdf88e7f323f2f1365a470bdcbcd953c55c48300f7ad5a4367e1faecef2ced549be9d60ea3b931)
(pk 8 28 0xeb1c7366260471dd10e3fd3d6f0f73e06bb3bc0a189768ee46be843301f72d7b46bb02bc94d740e88e444f69bc79bec902dbea866d96415d815454ef691c4dd38c42a7fa9ea2ab4faec3ae707ee50aed3e3b73cdb44d240d7422570f75d5bc574a3b08eedd77d5978f3abf51ec5b7f239de05088def6b14ba090bc1b1f063e62e556057bb46995d08a85b43906a736c3a5b98fbad56619558452823329f44e14250eb979c8b556caa1fdf4d1d097614da77815ed1bcc7f5543eec88a365564c81459b6078de1f8750a0fa48f7a105e94ff56a74f9b4f7390603f681446eb2dcc7c9ceb9d))
(pk 7 31 0xce16bc67f4aeb399af53b9c6e22ce13440a499b12d99ed0677988468e252b87e3f9e4ae5331427faaa326b6c3f0e8b4676b946de53a48a361cdb0fc2af2e277a7d1331f3783e118581299c754bc6e778c763ef54dade3782c1f239fe146d5b0dfee3cbcc31e719e682c9bee235bc570fc4fba12815aa1f8dc3a859a5b9b249b0eb78ce3dbac9d7d))))))))))
(br 112
(br 162
(br 146
(pk 8 28 0x140aaebbc7bb55cdb93c2f0a727e75b8a34eba4eb95cbbad5880a945b1bd62ab4126b8c3c93d518dfce0e125ef08b6c39b69aab257e8fc0d148997e1cbce7685e4a975bc24180153fdf38f9d2e7142f588ae7703655bc7aa109f50a79c0a0e2a9e79b032296916f262d8fc247aa6149960f094ce34f85e23105b66dceef50281c945b50c49876f4d7229cb3bd44aadf508ecfe3d0aade0327c26d84f35ed8766103f9c152e01eb6379ffc83d37d2f0a6db81eafdc30f27588198c4fb9f93586f34468b2b70c4f55889164df1b2679ab01b8a1a3d18b9796e6b5f)
(br 151
(pk 8 28 0xb1eb3b948c21a4bf88760f2f9c72a8c20b155c7ad167156f6fa84a4b70d3b88738c0cc70bf1f434574afd1b4622ba6c9361292fdda2e7923ad81c652996c9315ead171d95787198c9d3db67b6110cc5b65894bfe664d1c4e15f2a9c773453f583e49b7c0f0663b0fcd32e14f99f00d5738bbdd67702b082798e4cbb2f8662722e5c2bd08579f32d3e0e65df2efcc929c0f9891d6f4bb9)
(pk 9 28 0xfefd1a415e4220a586481e9f43f1a07508f4dff729ade37fdfc895beb64e1b89d5aa75bc247a15c30f54e07f537e5c79df5edc5e384a2d87e322e9e49f329d861a0cd5a77af6e255d161f129a4b77bb8a755aa7a9dd72988779bcaf8778446f07cb6fd1baec3d33f56b025bcb27d5702996933ada45f9739e2cca37711a0d1f93b9831054737dee5275a5c73f7bb03e6232abddb6340fe114ee6b7a9e6f83d51b0d2f06376c61196c1f31c4bd69b69f5854f1f94f30d684315a626d4e8552ea181ea5e0866d94ef7df0fcc6c3286370e7b839ee222b7dd3ac30881e7c1979cdea74bdd92fbe110fd1dc89269cfd56db78da3090d38c82c9929248de6e2252ffa9e74f00fcf56570ae13d57146a7a75fc2783c6595cef1cd26db99347391e5c4ee3b23bf66d6c499b4264a1a9d03d56c9f48d5e481e48aacb624fc91ce5bf872ecef329384fe427df32f391c0e3bdca87dc039dcbe525b9b1feece48ec9a4bf4e7d61f89237f2075d925a492da5b06a39ca7c3f7b82cd)))
(br 102
(br 100
(pk 6 19 0x1ef84065be4eec94da40a6c278b468b6d67f07c2264fad1c23adb19849d199248cad239b6f6c22eb1192a7d34e77d)
(br 146
(pk 8 23 0x7b6b75ecbe9745fae313593b165f5fe458914aed28829b3e1ffc9bceb8889ff72545afac647427919d77b94e222f7d70d5f5ce15079a4ee3b1cef27f3fd2f7b18e3b6f9ac6f29c1add1c067fa7cf2b66d61a2c95c8a779063d095aaa3aed4875aba3345bdb36d3a9fa8cf729c8e9f5b530eba9473997bedc07765b4e87a03bdfb9fc2222c1fa8eba92df9c55d4c28750fb9da17a2d96e7618ecfef2278467c9d1dc23819b64cabb094c75cc31c8754cf90f0ae8c154d1fb668c44f14ec93ee64ff907476e2917930d2cdeda6ddadb197de9)
(pk 8 31 0x18aec39cb9d65237df798e72d2950c6ef307d311c98c3a07bcbddffae6d0abb9a78e7c65d8d0dead086ec1f0889e64e4a75eebdb48ff7d1a5d75ba3837da338a0662b79cd170d8b0c6b43a8e4896dd2be9189d1985a065253bb72f19026d0d0b649725f469847f775a5dfdb8beddace5f7571399e030b54afa59d430d7b61133c81f723e83c316306336f194c221d73118a73a0de23ebbdccf13fa803f7d9ccf2dca71988e6f96bdcc37d33cf4c3d2639b64907cf7138cf0f80fe93f9be46279d2f7bef5c1c03e6c8ef73afbe1a8ce68925206f768ca66d0887e5ba685376351d7d13ba5284a34ce81e7f24d7b1fdb4c3e1398d32e0d9a8e8cc47be93ab6679b6076b00ee434fef54d1cfb9856cd6739f)))
(br 174
(pk 9 37 0x825336e28e3d248fc9bd41f5f434ad59c046b462eee7bc647c5c914faf574a48f4e358a5d3ea7813f5de3ad95ae4b790eb1137a3125ba7d2fbc83024a62aa9f4fa6938d62498f54f6fdd9365ed0bbe8f2fbcba47aa791e226fbf9bee3e6e08873e8c1bc8ddeb1e974fa9234ab5254f6f94659307eed1c125f659b42f0660facd026f558a86df189a46e3d53cfe34372045185e6d0ab2ef6f275f7d954227d4bb84ebe1020dc6139d9588a44e9f5b9fd2f1e920f84d3e1018448fc428c9fafae964c1f4a7afb66d8e59e20828d063e681127f0c794a49b64ae23a02752e4fe5b8f4c3de4912987406348fdf7483e204b3c2b8a4e13db99e9b3a29a9d5abb5f52493748f54f26e52ee7d62125df3dc413a7e3c18832e6ce9236ac6781976b707398ee32bb839d7b1092532ef937d4071a03b3ca70f925c83b8427610e92a9149dd8a29c889138b8a61e9f4e6f2f6cab67b0c9c80f9107e7413ef889be714e60d9a6299e11250443e3bb9a5eef)
(br 210
(pk 7 25 0x1aba2c1f7d9e0f849721c973bf2c63a8c6bf21ef996cd181cc33ea7cc43781983b6e19e63c2e4c25bdbc63471dfd22f68bc2e2f6c68ee064a0d72f2e26792ad1c87d35662fc7bd44673)
(br 166
(pk 4 12 0x4a674750b9de521b576f81cd21f8741257)
(br 160
(pk 6 13 0x3a6f2bc92896126efa6281f7c077b76aa559560ea6f310a34ab4fdd75699c9b233db1d71)
(br 180
(pk 8 26 0x45856df44f1689cb7877ca795c076b37eccbee1cc50ee12e2ef75871efc28740f03b9789c358395c65df3fde38dcd6e2eb2d81e2bdf4075bd59845779b78eec25b0eacc5730df58c5ef0985c5ad1c2b918534aab0e9bf2ec388b47375884afa14e12dd686b47b2f6ae5593895de55aae09631def20e4d918efb7dd8ce2d9ce5bd8d3ee26fdf5e4c407b5966ab94bd1981e6b426becb8ce678672303b9308c203bbcbb3a133db89c77d5a04d96193854fe113adc42a396f84c681324cef2edcf6e62987ceedab89cf3ab4fc2eecc48b7c2672ac5b8677d2b75530b580dc7c04d999c1e0307f853e9de6d295f557163560e0ce0fed86738f918d136c3be0391785ac2b93bcce407d697d03bac6ec2c50699c07152388db7)
(pk 8 29 0x5f4842f3fc797dcb7abc6f308b13df5370af33fb10f284e22319d8c7865daf88bbe855867f31758c6e485f14eb3d1c9de9d4f23cad16fe29e28ae0d3e84bc7de6532efd4213fc8fe75680caea7b26fd2ed8ca1d9977ea084231e50e14074e2d37fad6316f3eb8912ec7f7d07e0cd0a631a8e5d8e6b7c8be885eb8ec9b45df4fe53d5d8672c9916bed9a04deb1e37976371fbad4f0d8cc3b8b3936879096c1306b18f75a43139cbd49bbb53de4ce6575c74beb7c3e03f77c4e2d63aef5b34db88de1d3bcfe9f5d6304eb4f65fb2c33f96e378a37175dd8c708a9e6b9f))))))))
(br 105
(br 210
(br 121
(pk 8 25 0x68c47da347a7d314dc9437778e4696e1bf3d869a733dbee066d3b8ef0470f5c8bd9d5a76b3f3fd865b819bfa3e06486347794d8a1ed5b5623edb1cfda0d4b7e11347efc47d1d0ab336c95ed4781cb845f5dcfbf352fc337497e39fbcd157d78e32ae0cf2a707c17ed0a77ed7e183975ed69135de298b6fc69c25b5d6323fe3cbfc31ccc4bf1111d1144f62df08ecc525e4b552c70725da8d7da110f631371a4681f59846a33cdfd49330a098419441c67cb862e67792eb70e66e06e796f35d2348d3a48c6a06089ba5e3ca2eb9f6f84b74bbdb5a75c8f0697b308fd725c56a3a873108bda3b37e1cfbf530c51ef2b74a1cfae062307c37b37596ef1f05)
(br 146
(pk 9 30 0x19746e791694bf61284055f8885a76339ed079f3b896b4f164d13ec8a3e50a632dc0f7b4779f93fee28c58ab9780e3b67e76a2c3f19d2468eb8eb528c5c22c4bee96d3e3b6070fded36c845a33fbd987f1f916c89c5b181e45d6889908b47d9f71a7978af7150a7ccd18c31dd8b8b837dc2a7d9212f7c091f64dcbc7d90ccf7043249110c21409f1f9f67e2f7768656f3cb624909db78a7b96a65e038a46b0f05e8b3b72044181dee3903f9371ef5a1513c469a33ba50a071d96ecfd164ff97f05b9f01c5e8987bda6374a15cbd56ad0fc8b8d398cf86096157e65f73292f2fd6e4599c19b979c9ab3f925583ce65f9281d68d4e7ed3fba485c3970d7c97b4fef18330d8b4d72f352dd7c2f884e6f18562c9978979e31785a079f9b38099878e74305ea1cf7c22870cccbcf329ec060e65e5e393b26d2f66ec322c6314c95688dcb0c2a2797c6e341a736a568189796ec2ca6af6ba43b12c9d7916bec39731)
(br 116
(pk 7 21 0xe261dea4755bdc1f86e8e0b74a6a3e7181e77311ec821b8381bafcc4341f03f47f5f5299229a3b1183eab9341e399729c1dd27aba4c69f844147b066ab0639eb00c140e62baee787e693bfda6bc71df893f687e69292091f23e5)
(br 111
(pk 8 21 0x1c63f2e9d81904ba0e1d96a5c9119c0f7581997c85c333de6075ed2f84033ba22b76ee81ea2679fe0767ef15ee154bc90141498dd1f9fe0fa5d5607bddd6d2e20af75ef3e7591c67237b4265e1f1a41ede3e3f03028624983994b46de790842ff01ede168a9cf2883b64072e05e537e1f99e2d23ec656207015b47199d297e6de2e449086e843b3fba2c0f4288eb6bb26564cedd67bcf97b6311c0e47dab93ce2d901e888e467b83f93ed0eeac29f33487eeb50c0de33523afcd)
(pk 9 33 0xebd95acab175c67357592a9c3db83a0ee9562794534a03e3233bae5c03cba3e52039b80d9e2161acd9323e632da4c5c672877591d5a1f949fd263283b681d07a185be603e7b901d97319fc6735759a43f7203a500f95265fb697de44be5a7618d51f2930f9c58940660ca37e4a4983ee4ff1c9ba2c4f619b7c64961f48bf06c257176860cf0765250fc76ad72fe10dbcb7c924ca4d4f7ab3c95d8627ba67c0e91c95c83e0b035174a48148c7107368dc75fac199a40677e3a5fb6cf25a6d22677b8c8203f3ca1c0706039ec07e23681b9e37616301e9c236103ae81921ef328771039279b57256f2f14c0c0c91f21e179b729e60fbdaa74f9a482c2e7bac7b0a89eab1b81a9157d787e623c62d070ae6ed18f6b8fdc47c6e1b83bbd42e23bd495682473487e7af589fbf1680e79f59897e0c62866a10fcd23724ce31d27cb14aeb68c0c14cb663cdee2b838ddb46dc82f69deb32d84407948e5f9bbacf618b52ade693d334f2799a2931368ec9fcf8ff99ab0d2eb7)))))
(br 217
(br 143
(pk 8 29 0x1545987be8af34bbeeeb9d7079c89bddb5db80bc14c59a8bb682f68c3e9dd9f8bb7b1c678aa91745f4a5054f603686e968d29179fb88ed5a198962a8feb7610557c8b0eebc55fb897b3f44b45c161cdfddcab8ec4f07ded2fd1d4446f255df4bf8b2ad16d458f7fe3ca47d4865fa1d6bca6ad713995ac7c67029cbdb2e00a3668ecbebebaec20d33b5e2eda5cc730eb51cd0405e22ec698f8cec2e9399ab3f6be9e72a1c25bf3522c0aa78d2fa2a96e33837a46bc41b4339524b8ae1ac205eb0bae548e54f79512fb978e5cc1f2aefa55a09ab8df80e03fc83b75d2412ddc5cbcd66975ee55afab4767259df5c4689a0f59ab5c61496e10bf63bdbd6626511)
(br 167
(br 146
(pk 8 26 0xbf2151d1c6fdf0606df98fd598791643984ce0331355ca7efb406199a83a85f712b2b936c59ce427a3d19229af8edba45da51c66de518a263731f1db7e9a86f33b7eb4651de45f5d670a726af6a4392bf44c77a526eadfa1d2f8fc68fdd435dbda5f032e942b7c87bf8bf2dc36481e39f731f02a8638f7c673b1940fddcc2b5c943ac4ef6ce77bf22cc4c536d8476410e9cdd2a21a5bb7d951f)
(pk 9 27 0xbf7b923162d31f61dd6d7bdccf1fec3dd2f553d58872f9ee16197d6ac693655c2c4cf775f978072ffb82c3e1d2cc3723e398aba991fdf0befdc43a8e19e27c961c3a55d1301e760a23a265f34bddc4a20a1d126148f97c7e67bac2fc256847bf0336c9112f7ad5814471a03f0891f775995cc0512b7dc6fc621f01c4c4abb38cf71d759fcae7bb5be8c394ce6ff5efd16310f7cd64b26b33bc3fc0e0cef0568c47c697ffa036d80ecf089a4dea0e896391cabacc2f23e67e534963f108e7b82831d1c4fff71ecef7313685316fcd5fa1d613983e1d82599e3f37c4705eb124606c759bd40f24a6c064182a387e11fbf0eb28145eeb3699e940711f07b26c135101f4eb1c718fce621f13312892a4b8a2d4e67b1f2cccf33b9014d18d0439462c991c40bb92df8dbbe06606ad24dccbbeb1cda4779a47fed))
(br 111
(pk 9 27 0x3dc07179e310bfc6f0597ed799e6dbc615a25f5ff298f929ee4a0f016955a5bb08ec14ba6723fda429939f56b5503cc3d35ed5d5f463e465fa7deefd717b56c8f4716c55be0550ce3c901510a3bfe9e29290531f03afdea940c7b31979dbb6b17e926370cf0638ef1f14afdeddb7e8670663654a037eb3f7f9faeddb055ccbc5ee28aa01c0cc659e31cd1c66761178cff1ccb621fb5546e198a5ddb0674f0e3736150ccb7eeb2882947f4e3a9ee233a8717edac2eb1f65166fbe31819e3efd71265e61f3ee47332a3af9af1c8fdc5437ea9e67b5175edcac233884e38cf690cf667f066eb02b881c933997bf5176c8f6c58bbed615f5c4e63c6a6fc29925bb5e50e47df640e355bb23ca3714d0c52737a91ec7c3f24c5dc9719041fdbc466cb8bac47d7e230707ebf26fbbacd905fb5c8ab80c5f3e5466afd127aa9c713cbed7855c4b70531)
(br 103
(br 139
(pk 7 24 0x8f217b566bf47eaa45fa9bb2bae09db92aa0fa886437f22ec0e8782f731cdc6b11762f534328617aec0e4aa943a73c78b53050e4253434cbc3c7c1f032f53753c765325e02943bda0bfc6376171dcab76ca77d901c548b13cc603e3ce323e48bf55ead7d6167e65f6819839164bc219f10f75b094d9fa2dc259dca419b6724dc919)
(pk 9 28 0xbe994211d7a75d78ce3926e12cdb4fbcbd955df0bc95c53e53a7e69bf7d29126e611fc621c1f79025932f12f24dbecfd3433f7023219c6072ec5324c1c7198f81fdaad2b70b899f893070538b46179cc44409cc9367e3d8977d1fdcabb92eca60f91c55c0ee6b3611a3ba9b3e08df49b03b8c9a2f252b86cdf490ce303b958b5e78f8b42f2fa9cbf9a4a15d2652731cd76edf8b19c116508e49171ff1602590febac4930bfbb6298a925fe426d84d899b6e05ed21a210a26bbad33f05eff0ae5116c7e28ad2167e08c5fddc8e4c6baf745cb45fd4637b098f9b625e379f11d249e38c5727ce45e07be85bc923a8607bc64931f5b5f42ae5e8baec29953e458bdedab19f9099fa86f1b97bc75210b989eab42a7c5708bc7c75dcac5154b711978e78f90f16b84b015c73eca8647d99f1ba258ffcfc722a08df4675db8ad1789f7243e4c22124f7c397f8c7174d13d568504bdc9088c9faebef9f645750e5f8f))
(pk 9 34 0x68cd1bf8e47262e12ca47798fbc66aab066313fe56bc5e3ace7d765eed838c5e63fae265071a34d3f8331ca98f4a2918b5ebb7346caebb68eb0c6fca43f727313de46755b979a81c2a47a7174a48f93f18a6a3c95d727a4735f98c1f795bc7b610b6faa181c199a9b3f4af8211191f79349c76bc2f19dd2b30ea7c92d72929cc44bf29f46473197b978b4ae6102a3c931d60e8f0858f97ea42975b92feeb998862104c5cc7e357581f9783f0e5cd66c263e621d33c33108643fd197c222326e31f1cb9976eab4797c997905438d7bae6271cd40fd369c53bbc0f11a7d497b40e623d88222044c9a2f43720f90847c0eab5d929a7d311fe9c8ee9c43265e348e66a157d0391f3f28653fbf2f1df5a26a9ce6235d5f421d55fa0731f315d903d9fbc60cc8e118b3724c71b09b74645c78213115df3463c54b24762563ef31eeb349045e339b4931edfae2c28aa14928cef2b38f0e8891e9a0e047463dbf4fec3c25976e73124477c17bc7c0bf473e6c80575f7ce4da498f663e070bc3ab7884dcbe897fb97c8f50eff02114c7262d9c3f78d574ebeb5e528b3fc97932f3711919c5a5f08b8822bf15cdaf72fc677b99e0eb1f4603e7e3950e3fd2d3cb7)))))
(br 224
(br 146
(pk 9 32 0x128442a3b6e484ce4a27eca5fe3ebb36dfaae2d0a896a10a9eebf3b6422ae2e5a45bdcb3bec85a7648bf6916213470a370d2de7e10f211111823e296f08854d7cb84433ec88c4278a33904221a5cc7c5b0a5fcfaff1e2bfc25e43cf1fe72d7b0f1472adcd7b59265f18c622cb791724daebb9bf32e13ec81ecfc843e3ead4b243f39875965c8b8517e96acb7bc68ba148c651ab71e38b1522e851c6d96fca2d1db31ba5fc11c5ab4c30af141f9698dd29aa2f1aadee7f3526b998fef855c9429dc22ad4a339fcc7cc69af6bdc199abc5512dcb6be3daf75586b3f74bbdeac263edf3f94a6b9ef191c2238c7b0e96e977fbf40aa19d8e4fe5f18783f7f298741f8a97d0aa23ecf5cda421d93c1686c903deab331f32fb58419bae6a0d06a50e8bc04b0615369c8ee2c3b3f9aa144f55a2c2abb34309e6e67f6383a5fab556946f399247e056f8a7ed2fd8fcb98994723387e76239f)
(br 166
(pk 7 27 0x1b2155b349c6fd1d81e409cc92466316f72dc1a945be27eb2a2ef1844944a35c587f306bfc924f3dcf61da71f175a2d518f5eb078444fab0628e5f53b04d4bc9118ea2734f93fee27b19712b97e7dbf137cc44f2fc0bd6778aeda2f8ed4f63e1827ee07d5c4c926a5b1ef24637628c7b286acf718b1f014349e3f5a7ac7231df3ddcc1498a7c6928fceb2bfb4ab79e9249c667)
(br 171
(pk 9 32 0x6cfee930a0b25877b85e40ade6c80b4e71b29cdc47e82830e8423f3de5c226a8e6ceef0cfcdfadfb789814473081484826c8b4db1bce358e4911eb58a61569b63798e1dbb37cfb7c2053bc6381f4bc9f01e63d629c3f1d8765c9242fd1bc63a97a3f7e1c65cb6f157620471e12a3539fc14e041e1f90a3a7cdbf52b40f2dc262164bdca6737ab04c8136c76ad0b1c4c7678df015254f1ecb359dc476e1bf290fd639b211470169cef42607b198f924c7cfe97338b63deb451b0fe345ade6da9e5383cbf0b30b1431fd4c631029287c063156929b69f31a9c166280c8fc4c375382fd4d5e673f20849fbad1c198979fa6a25e2d6099bc05498631333c0c4be64880f31cbf111ecb605b1f230ca837ec28983f0617bcca60fda8e3c644665bb2fd29e7fa1de3fdf07e5373143bb38c8136cb6078443f25a8c211a4e3df7e83f4af311835ccc2a60a6f8940c147b7a96cc6f2c7cdf06bf4b642499021f8ed9f835fc1603b7806434f29dbec6519f0a80d29fbe603f3d7ed)
(pk 7 30 0x2ecc3d6a1c5d383338d66064a111ecb610e168d1c477fa9e2d7490b2e11d1df37dde0336fdfacc7623badeb219dc22a703de6e21dab4f9be47f1894c2abdf36d451353d4ef37ea7c0ae3ee189c6fd68c3f028b584b7346c2d78165c3ae2f34fb51e65af73de140ae6028e7ef8c984ce4589f92a78d318c6e619e5c9263b1944dee3b63e5f8620bed))))
(br 203
(br 121
(pk 8 27 0x67fcf795311f0de29dd171da4842438ffc3ba4210f9459f9b74e7f29de3897b3f38cb76ce7698862da74884fef14c3f22d67ebb72ecba4a2f7479ddb388c8ef15764fe067fbc7089b79fd719fd3e53c60649baee4a77961e3c716a3bd4fe3b55b2a9ca8dccd2678d2639b6393b667fd21dba20fa1bd65e1f973dd9f8c69e78e616d11cdae31cf583e25f2e8c6823eb4b476e5ccf31ba5569aa20fa3b10e2307de2bc6a796d75e4bf1171c7bb9b50a3e3c7bae3b27247c316d089ab460432978b)
(br 139
(pk 7 23 0x78db2692edc42ddba1476d6f5d9e5b3f8a79f30e64657d860378b1e9230f5397cb452e5e4a23cd58e769b42f038331d979adcf1686a72dc09625eb1de6464e398cbcdabb27685e61e68c932f45f5c23208cade3c0ee24aab7b51668ccb88f976a5be2e45c17bf495568e5b81fa48bede16e4276c2165f72887c17f98e3b28945e0f897c733ff3715f08e2f78e10b8dda02191db51a398335118f4f)
(pk 9 26 0x2886d95cb419926cfd851e4656f0b65c8aa3433c5fae050e8cee903a2eddb92671d9fa5d6f6105e3425f1e8b1a32be45d17e3d18e6ff974933d76b787ecaa4269178a899ee9a930ad9c97f6b8844c6234591c5af2e44283d8633a2e920f986e4b7d69fcc3972dfe603e91751ebe7f81c8f25ef3089cc5986461db9a5d569687211f3169fe39069261e5f36b0cfee9f29425dcd0a0d864a4d6d24d6f11b0a3de2812c764971a7f3fde6b73522c8f11c76d24cf79f15c80cec11a203f779884be2eede42afa5355394e79b7f5cd181f48951e68ccb9fc56b945aac92b67378cfb2f6ae81b2eb79d842fe08a388ca5426ad9cb7f99434e6cc5c4a2153968734bd3a3c7fb7bcae97cff5be509be60711dc99e04b0a324cd33fdcda39518b0770e89b097c671cbf909a9e756459ce9c79cdf24d7bb09a9fc4472c3c61f874f)))
(br 169
(pk 0 0 0x0)
(br 196
(br 120
(pk 7 25 0x872dbcce40f29c18a35694bd51e89a1319cfe2788de4975f0aecf00f878b01fa4e9c326f59ee1675c94ef1283c23a5e52d5c99792e1a1d29ab354d13f31521b571d9a81ef70ea6863d759ceb19eb43fc84e6e92e72cf15b95b226cc57cb675d769c071bc4f6d976312c41c78e5d6d27bcfc9)
(br 96
(pk 8 32 0x84fe3b471d799be8ef7293fd86f1497cfc471788ccf364be9a1bea6426c9a8dd7d2fbcd34c4dff22b9763648ffe30f77242b6486df597f5a9cad6d83aca232533de65307c40a6b90711cc6f2d5c460ccdb52f55fa91761a2d4e4595c44e7baca7188de061f9de1d12f16be97d4e313df5c9447f70c5048b53bd4ae1a07f24ef0cc50c22a10fcb39465b4d7dbbd4cf2057d07d4e779b66375c8614653a8c9bad079573e68cdf5f4ad0e90c5c409883e37cadf7499b7dbb0cfe31472b548a46a9c5f66e7cca316315c9feb01ef2718ae0e67e107e31cdbc6364754e115d93692708aef33fd66d5c9216a8c31ab33c219a55af8c6fe0b625e1af310eab18e812156fbdd18457110d05b7d519cde6679857d76234d117d756a381cc207eb36c955713)
(pk 8 30 0x1e442ab4d0d6f877c7afae7b0d3453294a5f2af1ec31d799369c573912988940e311a298312ef868ddf1e5b874bea70d1f84aef02171bbd2e6a3f03b6c55bbc8ed23bd4e1b3f241fba5c7c4a316cd3e0723fb967ea38dcc3382c4fc78f659d860b1d119c81edf399fd368991d041de7f2096ef31ed9ce63daedc60f9cbcc351f4d521924ce62a2623ad1ccde1df24675d0d6fab56c33f580c3f4dbae53329172e5b97cadc33fa7e3c7198835ca9c24832f91cd5cf8f3f94a7c16a7391100c6f58c31acf1cb0c2f2fa9d2e651a6a695f5cf18dd8d4659211210842206972aee931a9d4f7c0b1caaeeb070695c088efbe1)))
(pk 9 26 0x459c947aea7368ae473fbdc338d50d7d04bd161ae911a4cf9432038f7a339857470843ea20cd84e54319e9c217fb0c21be89a3dd39a38b45d6f14f08146774889176c83798e5ee0b748e68b573db5a038e89e45df48b31d2556f33519d1f2e53ba4de7305a88ced789f2eab4922e6afa7f8e5173e4b9164659f8ce68c943aad363c39cbaedc976a1c6429738e6ad19439b2e5eb79fc6949ee10d125e9de48ebeadc0d2153932f74ade7f367c647a7ca54ee2b7ba5ee225fa5c1b2556528abe61ccbfab1cfdc4f31f2b7da0b19e5d12c8ef18454eba9a5f4a6e4d1cf8d9638be51a321df2e2d0bd6f25fe3e897d722ae7e7f4f85b16455c317d2fe3e5c4bd9fb9ea1b0c978abcbde329cc3c5db9de5d3f171a32764a19cbe5d6e6bda85f65efc2f3975f983b62f38eb7917a1a2a9438d0691546d726ad1916885b2624b80a67bbc67cfa61f8c9f51e47cfc55dd20c77f09610e554bf44dee5323b5e679a4db397187b41f2e8f3fc594f347f033ddc888065a33f8c52e42343138c0cfe26d0dcf9df)))))))
(br 84
(br 203
(br 111
(pk 8 29 0x4a0cf2efcdac7daf2dca48f5dfa87e6dd3a71f35e5b9c7dc647ccadf4107c37eeced6cf7e078f65ba38e3692ef1917e4fdc63b3198f9c9fe316f949b255d97aa6bc696bfa2fbcc7a1098cc45bc7b9e6cb7ce383e728b05071b564b5ec65298f99cf312ebcd9291da9eab31482f5651883fd20bb62a56a8f6fd1ddf95c6a07ebb4d470548663ecaf5eb3acc7dbed7b54e373ccf1ad744276b9edf33de63fc218f0ae9da97238aebf365af07c0571b2b2cb734661d51b2d55fc4da8d43305e5376f718f9c68fabb38a2bafc2bbc7cb739da8a62a83307ced632b7b2d2f5a1c653aa1fa9e054a1ac555dc783275eeba647c75f88c4223f999ed1a2a8d9b78d4f5565ec0abf3fb0c62be6595c06ed2dc67b2c573b7d405eb1aeaf1)
(br 117
(pk 7 24 0x6553dc80daa7bf9a9ed47feb359c4d2d7ac778e3d61875d6573dc2bb47c5fad55234795b4533503759ad868b34b55877c496a3f01b7c142fd4daf029b5c7dd28d66729797c185f7fdec470510b5ea73180cb4d2e7b2c1d3debbcac73bbc7286d554fa773bd19b543f56bca6cdbbc71dbb6b7dfbd528d5eed9daa9fd36f538e2761b2c94efbe13b6924ce6fcd8f)
(br 115
(pk 8 23 0x2f455316ad19e7cc1de967e2722c5b5638d7f363575ec738afc31773524d488ee46a6cb6924d4c7cce00eeb579badcf2e93e10b4e5fc570d9932e354b9fc5a311d96ead1a93ba45779dbc310ecbff3f715d2e7a5f81f52e5b58e59d7b923b2fcc717f254bd42afd7ab19d749259c8c97725d9fd56bb3492ab1edea339fd34b76796f63e2387dacbf4b833368f648a743f191f7c23c7c91312ffacbf7797faa9ea77617f30bdda463fd3be2eb5254915c623bf9b0af6975f)
(br 110
(pk 7 23 0x17692df390d41f2e37e156fbf4e88c93aa7f1fd4ff54724d590a7b11ce41f5b1fc9ccf0e7bf2164989cb9f346f82862b6274bc4c9ac2670a4cec7c6ae729b192513e90fdbf4733d5a57)
(pk 9 28 0x1a9ef87ae355f30add346d96faa617235df30f10af4f1aa918f86a0aaba3cdf2afaf1ab8f87e3533863f876b015b72751ee326efd5a7f8d6a67b8d7a51e0538c9b356ab22f53bca471bcdb731f1c63a2731a9eb71b3b56d30e6dcc7cb60fbfc475d47a98bf8f1f83a6707838f678f33dd255c3a571ad7788c7eec0ae5af252779ab58cb475bbdc31df18daa0a23b697c9d014efdf970ae6a6d63e15eeade014bf74bb37a4352d739a35f6bc5f63ecfc31f245f8e8b8f4ff0bf1621c5a0579119397b4e91c4da1f94bb58c320afd2dd099b5aa71b5fbe3bd2e2158ec674650e0a0ccdb98afd36bdb6a9a55d7b2201315e338f0ef2b94c4e84cda48b5eba8f6aacb776c65c7aedaa0a55c055ba6cd88b8f1196a8d69d13aacb6c3b55b3a1535bf7ed7bf40a6a52f31f88eab7b9aaeade97e217c5a3a6dde39c65263e5dcd7153ccf243ddb3df99e9d38c3aa6054d6a9eec7c671867aead8f6877911fd77b689ae9b733d34dafd38daa4bb1f8cc8f1fa9e4955c718154f31f52e528b725c31f76a75eddbdf2ee697eff6a9577e8675b874274bdbca1af84e973d53cfd6d0d63fa4060a286339b66f14a2ba9cd9296177)))))
(br 189
(br 111
(pk 8 23 0x38c7af5ef997941e3f7eb775bcc8584a1c1fd8823d2f7b50faacacb6a5fb7daac7c77926d1b5e6d73cebf56a88788d7a936ac4d5c5aa9f3ad43fe8e2bef8eeb308fcdf5b98d95fa053132d7e6d992c4e32b8eb4fb2c8e3f65188bc0265b913eb52d19b69d148fc520a6ab2194ca5d5629bb15c2f015851ce35fb8833ac6bc417828d58f976c50197bb1c202badc52638bcf2fa1f35575c974c7d7e71e5127e380aa46a8291c537ec26d38f7db21e36c91c62d5cf032f762f307c765f1f569ac7a9f2dc57b786b2469ca0f99e67)
(pk 9 33 0x33d6febbdee9e5ca5ceb95c6bbe1c8d725a8ae6d65807877c97d9dab2aae12d7d4db5e178d532d908f2cb7368287439c362f512ed5eb3a799ec89b1f249aeacab588153e6a314edff5835b1f06ff3bc5f5ce89875eab1311aaad8fafd766d1e962fef79a719d71a91cb62bbd4e57fd7c46a92670279761369c4f606bb70967f8ce9bd6ba2dfc72eec5d2f715dbeee3575a262b87e9d238cebf35a900e2aa642f38bb98f8ae716b2ffacbd82d3aebe919c296bc235989c5fc358bd3e72e2b15fb9f6f264d631739ef7ed1884fe771ea9d6e972fc0c2f0cf765d932be92f1784e32edf88c8f8ced4d1f11cafd497e77a6daf53957617595fae1a88eeaad32bf01fb89d9fade22eeb92fe6cbb339d6fe6ce45b9c231f97296c97e9736ba4fe3be5877cb63e364b7d63bb497faa976abefe503a27da8ecf1359fc9b2b97e2f1a8ffae036c8d62bf8e7152356d03e6707b079aa67ac14fadff7c7bb535afc142be1806f2537e714d467029bfef24f755ae9ac3f02b7c6775cd3cafae781ebb206eb68c7b7b9676155af675f9a9cfec3e9111a89d3ead5fbdcff15c671ecdae7925347abf4fba45773e2d9635778f))
(br 110
(pk 8 24 0x50dbe33ccac6991a0f8e5874bb0d5a5f05b1f2fa3a6123afa233198e18c161d15d2ee95f67d2088d670c6c894c6707c3a6974e111c865f4c6a5e476aae911a6b678fa4fcc336399d26b5aac3119f2e467e60fc28e8fa34c26e4a6aef88c613183e748ce4339c75d250efa0d290eadef339da93f748eca3eb0e6dab11e685f7958f32724aeb99c376acd80caf24e935889243db5afa069d4d8675b77006995bc29b4f8a4ff136f8ae0f8ce1d2518a5cd62327eab08ed6f2630d5f5be63ef6d3e79692520aadaa88cb38741d33c94dbb2fa0f91c82bb31a5dd2a5e6b11a755619e6fa8c8869f51ca5501faa8c66284c47378f69701e4c9ed255a9f1814a2bcd88eb38752198fa269dbf)
(br 111
(pk 8 26 0xb5d30b3d2e274e9edd34c6ab3bd7e4b9315cda995d6f81e3718ab758b9e065f8e35b8afaa3158549be6af65edc90d5ede190dea38ffb88e8988d21a33244c5318ae0f9dec20feaca5ee82495f81a2639d9e489a9b3d5dd0df0c16615df71aa084ae7558f86e5bb0818a4953eba63ed4571088e3c2eb5cabf30efb64504cff6120c933c79a699e2331f925b1c777e3871a535a865af615231f6c99c8fe9)
(br 109
(pk 8 29 0x39535d2aefcef257453f73c7cc6c52fd6e525d7f18abae3e6d176c52b86b56ef0aed7bc72da7ce4c3bbcabba23fba27364d938d45738fdf424bdce66efc9bd0e4b83cbf3144d3a5f9195d9b5c63fd7668631dd199db89d7bb4388e1331a9956ceddce637ba7c92227fbaf25ba688271e2edaf61c228996ca574ba62c5df04577ea17f9c1f559d797791ea7cdb799fc16c35f4ab8444e90c0f657bf485b9abbb6f6e4ab46f38cfe112fc1e5b6fbc74d9af2b9c94ea89a138bf162d739dd6229988b7520cde497f1e3c53bb26e59229b9359fcce0d4576ac9368765d6f11bdd34fe07b2215ee8c4f26b1e55fa976ab9c83a9ad52edfcd6b12933ccee963e2eb2b22f5d1afce535be3bf5e52379a8b71c6e3ebbaa29dda74b63f)
(pk 9 27 0x613584d6c9e7756f09c3f4972d492d63b9e8ae35b1156d9f27aba6c717462d18f6d5e55ab115efc6b410d97392ebed55af28e348c6c2f71d2ae690453bf790fc6315431fc2a45dbdc6252d1bcd3a9f534466374a5d564cdfb5eb8d41faee1df0c8e123aeb55fb7c5729718e7f72dc577488e62c33794c3aa75e3c8f17c748f212fbc89f53351d5f4e47b4fa2ff488f5cb72924b59ef37198026e4537b21d7a9048fe9058cf8988d56c7ccb3492416c924c7f7c616fb1f9918feaa55b6c645be0131fb8c71ac5be976aa6daacf1f4f8aef70bca6ec6b31f353b96e492b9d715cbe22bb5f473867be23afa6ad9daa9b2729d97bf18f94857bf364e335d5067b974770e8445718ffad5e573c82d54787eef0736f3589d5abb11a86f1daf20a9cc7d56529a71b54bb551e67))))))
(br 77
(br 189
(br 137
(pk 7 20 0x6aa6a5ce4ab8356c0775246a657763e38ff4670fc9af71d12f95ee0e3281d8fd38d4a71d038443f7787b54e5dd663e7f0dbf06828e44ea199e52b15f8681c0b841ac9b5eeb09f4331f299cdee0d12f78eade473971ddc8d57acbae663e053541d6250c6bc71dc7235fcbef8ccaa1bac1decc461b8a271d2c37157662d322d67e73cf)
(br 89
(pk 7 21 0x479aa2be5b0cb713a3dcf687f680c147a15dac1dfd2aee633873ca714b75f4e7acebbf7991e77111dc5bb5e13acab98f91733ac4d647cd271bccef1eb0afc680f8d79a9d3e06f2eb874223f)
(br 73
(pk 9 26 0x637e1dd1b0bacef6f01c973fc198f9b525ac673bd351ef32f1d90abb9874cf38abb6a8e7ed6130f596f052fd439958f8ce6523e0e5f8379b56588f6b03749336f3fc3197b106b327f8ceb1b79d7940af365b9ef71fe0d353e5bfa44461e67a86bd9ac62213fac62d4e2debeb59cc0e35cb99ef77c7dd26d17d774974a3c4bd76f75b9c54f8e63b838d63a112157d9925ede63eeb1ae7d19ca79a53f49ef3ed402b9b08d7ad3e9de3398f989e80ef37ebb42a9d7b0697238a7fa75df40755cebcaf76101e58ec97e2262ab471f58a4b298f98a8b7e943b0a9c23a33bc31feb38c4ebf03cd479b4ae1381876409762776c4ef779b52fbd61f9866435a4839cc8f6a9965971f1f13a2de3aec937b5d7b8379b29de692b80fb2a8745ee92be91cc3c2a726a0aa5c1dbc2ffdc19263d85d275cc80ede479ca68ae07943f112d)
(pk 8 20 0x30b50099cd962dc1c0a9f1a86603f9b0dcf09cc2626b3fcc97e5f57b7c7de3394fa6516620c92c7cbddfb0b5962fe77804c19957e665232154fb0dcf30f1395c2c46b2c071553d1ac18b11a1aef6f2f706f323f2cb5174f85b98b5e24c180c7e6aa7c68c7cb5a88aa625bb48692d78f80e23e736a3563e1a198348ebe8c4e671c5a3398f9b536350771430f1bcf0fd3d036b2bf8e25d3e47b596bb815c1f8e0511))))
(br 120
(pk 8 23 0x53aac73123565d3ceac420e358ff768729d741e7bf49d2abd526c589e2f922abf2479cd695b84ab53b565c9709fdc2c399aab24d1e732d9223794d5ac2974daae2f99f98a3dac34afa6c913fa5dd255a7ecf3de647f74bce1cb8f5e493364a5623713ade7239c2d5748ae654c8d06aedf8d60cbff72fd766c5d99e68a494422ba2db3b9e9b6a8efc31e651896e5d4a079c862461bdb69a3918a5c74ca035895fae108ee46538f32fb83c9)
(br 96
(pk 8 23 0x6ce3fd50c44129b549471871b5649390ef3c15c188949e382fa39dea6ad732977083d73b9b4d9291bb3b74ccd82b9576443f92d79d73222ba99c8684754d7bbcf30d5b8b729fa83abaf50552dcef31023ebee1ad74af369426447229753bc90f1099e2b9fd769b73cb71894bc7c200f4744cb7329f398a5285b474f89ce65724c869a31b574d4fa4ceaac37ac119383e571cd0de66d4d88c160f6118a261a6167a7c2d37aacc629cbea67f0d799cdd2ecd05ae53a8124df4729bf707)
(pk 8 30 0x37350667155a693ca5208256a8f27e6958c953394c9ddaa38ad5eb9ac221a83215de6d4b1f4668d3f4ab11b8073d0cc4ae28bef1f28718a9b694c9dc717ae6bf54e91ac788c90941c1e2529b8cab731d196d4a1db3a5c6ebea6bd51e99399ac23e38537b6734dc7bcbc756aead892d182a957394a736bc82b11ba91a8dcd25b588d0a6f715c1d946734a64a55a7196eedde24f580267f58bdc1c6b3393eca1d5f44e977bb22a1b532b563cb135f94b76abbc35adaea2a8331ba2deed51436b6a220ea5c6b33afa217bcc86c988d23c3aa4396794c222b8cfe38622b9ad5a996a926527771e10351abf85e5ea114daac6a8e7f3183ec35f453eb4d1371e94e63f03))))
(br 102
(pk 8 27 0x7916addcded391ee594c8e928b3ae64426ae8ce3df4d3bdc4c5627b4e69a06276cbc729508d2b7819497e3f3f8c5218a50f3ac6d7fd781fc38a1477f9420ff11a15a938ca39c89ca6c32bff7063be735f9ab0ec7cbf32cb773368e7a39b0d279234fab416f721e53798745a6798d8793d25fa84349139cb83b3be224581f4f71d396191c4f74b98e744df71937548b35a7da8df93426d58996475135ade3d10b0d7ee798bf4f797284a46c78c60477daa5ba7d443b1e7198fa3e9fcda9b2261da179e1)
(br 96
(br 162
(pk 7 27 0x9227739c5118f4fe3da85e3bae11caf34b70afe4eb7239f715a35327f79066233df9fbe2961508fd6f3adaf2dc365c1a78f9ca9d16e789b29cb965311adef31e0d15f542b889ee117596e994bb5542df6a0d31f37facef47943a308bcff435a91eaadee975bcd5421bc46a08f95bc9b63e2339e34185b9aef8b7e7a6c3f7135ade9f15c7a8f0331)
(pk 9 27 0x39ad4efb94c6f7961b9c0fa2744c3427b706a3e6781b13657905b1831a8e4c6c93dcfea115c441a112938c8f90267b7ca6d67391822e72915d51cd944164fd429b036aa230ea158f86227f45ce977bb9816caa3ea11f1a2bcd063898d31f15dd70898684e69a237ab1461e6a874d531047de89ee9765628a7cccf28b546207b0e7f317c8e6c39e9469c46850db9a67f38b7be3dfd50a1f2883f5a7bab66c07b1b0c8535bddfb247d6f2865cf3be9b08c9ab1326336dcbde35d91189c35875bca25716e69feac2b8883e0782ce5aab23d63cd132fb8a4ae7978ef74939351ecaddf057eb8e8c544b70638c63aa18b2bc7cd532a91a346112b9a8f63791f759c86bca4f109ab607bdc42231ebccc4ff73cd6b1650d719916c3411f7b788bf2e2ebbf9ee0ecc9fc57a11454bccfeb787536e22d95c226af20de707c1a0f26e870a392e65796b7b89d869b045496e1769f2df47420cdce72a247d7b79359c77eb0ce2944772c6be38a1c3f7bac4e391f066f1c6943aae78e61a217ea6c3a2b98f9899457659c723ed51ea5c62f1f8f))
(pk 9 32 0x5d8e4f1cf56f1afc9d2a4b74cfaa840c6af891cdbcd01b8cd8dbfe9dfed0fce361d0a38cce55c3d8b68e49042b66ca652eb78c4937975c199ea70899c3f7b45dfb546433d090a471edc784eb8fdedc2d54f96cdb7a9ca263d98dd2a29a4750dfabb5091f11aac49caef29c799442a94de127e47fa98c52e40c7b3653542235dbac7408bdae52ee723987f542aad36d5299465346dfac532338c1b421be3c1e14f13db35366dd0a5bbf41b424d1147fb885c2e713a2672bb31aad340c35d64fc8e533bd326df7c9d479c6e66a8a49baa0cd4a673713f4e639f1352998cd6c3987926ad101fb9967337faeeeac9bd543daedc4e637e44ab8f6efd08cbf6a6d6f3994c627f05527ef6c0f28cb50b9aecd63a25dabbc074abd5b2ded82cb76ac51a8991af3d67f1ae5c1bd2513d3f5d2519aa542670c3fb8de59d761d89bd44f35ba4c6f69ed92d54299f84df2939a6c7b1f))))))))
(br 162
(br 140
(br 146
(br 120
(pk 8 27 0x65a1a9df62ba54b701a904dd9ee933407ce3d22d7c532b01cc89b73aa5da5f7cfda58bbe74da55af52c4e73bde7cfdb12deee65973f41957ea795f4a4a85e974d6fa2ce4a5040c8e5e47b6bc8120aad4b11a2da4d5dee34df652926de535867206d57e98a3b20a5cb7bf37cdd4b3dc69e6c44abe0672c399f01ada4b54071675f7dcbcfe5f7a819348f45784f55bc2a27a5c534ebf11b465db03248b575581b52fcf79fa101a6a49256c2b4d4ffb88c92a1a7d4fe427ea73229eae49064a17950c46413953a96067172c99f53505)
(br 124
(pk 8 26 0x2579e74ba2d4e124dac6497e56fd1b9ebbe9d08b0c12e411c2a597e09721789d2a5b82eb14d61ade3d1debe4aa8c0cc39634117946f397d4e2b61b2c43a55d729bc8e4441752d0440ea8bf4225233d5a839c39b6b8d77eb5e896df0bd4b0d29da8f6c8a6cf6ed5455d4cc253e7508bf25aaca234d25fb39c791203112dd623dc2df2504aa9422126d0bc7b7e391a15bbdaaa135495b)
(br 194
(pk 7 23 0x112f2aae76fa9fddf6b19b053ce12df05d6f9b5b04633348b67b04d116eebf473cdc5b54e7230bf6af389deefb45a8a54ea961109f21df45a9ce9b9235ef2bd4ac4b426374eb97ac456121a6abe32dfa2d25cea2511a5f7929a96116f9ce0cbffd4100c7aa5cdb545612921a5fc3)
(pk 9 34 0x3547aa9a7d76fb4d36e37a52ea6d2c4a3427f97fa292e9bdc837dcb71ca6de9eee7077ef2434abad8a1cba70180d4cbe223d52a9c5ee19281a48889c1bef5cf97ba914f3d96120532aeaddd7490a85e2313a556f6197c563d9959605bd79538c3991ec45aa39fd1519971776079ce0a9b44c810a88c2f7e84ade2724f922d7c75f9de5ef3e6abdd7446fd59c22943dbf42f2dd969532a59739d12c76d333fa5476fd205aa116185446b797d2eee793cf3b0c17b4612e4341916f70f5a1d2af3ce7bd111945ef931597c02bdf9c8212c32f84649965ca2232dd46a616c9c0a4afd2ced508a69b692baa2a8d6f10e230a9ecd0df9a452039b4d3574fc0c80f0bae4d6916c1e61f7027dcb6c37a0ae6d8976940655ddc55d37db1674db6e6d936d5d09aa361c1736c91268ad09b26e7f71bcb62f7438bdb93745cb726c48e57ccb278e7cb0c9a354812d0eb172cb04b6c4e39c34bade0c9a12a8c4f05d6f508f4db459223796fd414f706f4e5b38e9a0ae905c4f1d8f59472be227bb8c04abcf3653fb8456dd2a60abeae4fd9553b4e59cc520b26f7089c66dd6b5cf74f9c94e9f29ab7f4f7d5ce31c8ded59734b5))))
(br 166
(br 74
(br 174
(pk 7 20 0x3c97644b10fe5e62f72afa8597873020661c93e60a61f2aa245e77ccaa80fc38218a345dc80f55c26087ab3885c767f1589fa5cbca668b8ac4eab4864fc0f659edcc09b74a8955aaa04373d881472acf387245e6d555c0a2613a380fb94bef3158ee97917727925518e28dab9c0c9bf)
(pk 9 29 0xbeca7a8abc3a557ce7e0425954fe259cf2fc40f30ed77f13818c765544aa898a34b81ecaa409ea97f3bf00e259ae3f7d897bf471ddaf3d6fd57225cf848faa130fd56655bfa78bb61d94b7253bdaa03efcdb89606f2a5849876bba5f6db8246ddfc907b710fd02fb4266d8dc172b2ec6ef2d5257e8a1dc64fd1f4aba85240c3f3d47bbfcb38aff57025f579e7205aa287e23d9de61c81bf087f11ecb72ae779af94bfd5c378fa1ba4cc514a547f12d4b08a8426c70ae2b2deacabb8123b2ab573acc52e84c170fe259de92a581b54f5bb509ae55f48d738d7692a1036a95758ed5c9efb604f24bbc9fd977ad1bc614f9977c66252fa4e2afc567397d7e0f2a33cfafd8e7f23f053ecd70336daa99a96e29f18aed09aeb911c0a72697a9aa6a828ec9eba078157572f7465b93f3bd32cafb558f60a1fd48ec8c7d1ed65e84ce59521bed519dc0bc44a9571976ab8211edf77a55ce31fbf42ff9b9ce48e11322562ba843daa32fa9e89bcd8709758a31dd97814c3cb851c9bfb1))
(br 110
(pk 8 32 0x8fae91eaa4d5053e604d713c9334bd965bca886e2fd6a863098bedb8ac61c63c544aaa94aa8ccf641553e9ae6920bdb6abf4190afa54fab0bf12c560a506fded85e950903352ffcc6819397930fd279278c39029f44e9f11bc9ca8f19d7e9b74baed8710f6d240c26c384656f6eadfab2f53d769d790b87b4e8acd5136443792044f510cd74266ddd2fd1b7694b9c976c1e29c9e8e92156170d65a854882489b6924a0c884e58f812db8dc82f6c347e0d31f79ba47a7f4b92225756adc441bfb13c9a828ef91)
(br 102
(pk 7 23 0x236ae4bf9bc8c565efd974653a72ba07bec1a0d2b2f81e7f18922bb134fceedb5157bd05c23caa35a5e79f48d4bd9d1cbf862a1a18da6ed8c7e48954911a85c0b8237be4723d1a73f4fb87991bc97c569739351ba9d4bd135466daeddbd6fcc3a5c11e1c4afd6bf6e74936e39db533e4baef08f2ded8477e3f)
(br 44
(pk 5 27 0x2ed981245cf15a9ef2e732b694aa3e356d2a9edd13645936ae774936e55d424a1f9ae23)
(br 86
(pk 7 21 0x1bfd98f89ed761daa3d827f532604f294ee35f286ec5350318a67f24f6ec1318e28d135464761d4bdfb7e7dbbc6bb8f260467e8d4b8956fd8afb76aa6a3152613ea305d746a4ad3ab8c3fb9dfc428c1188649fd2e9f9a9c60ba26725f54647326a26bb6d75c5227ba888d74db24525aad5ce2efbd)
(pk 9 40 0x3db98c8fc00aa71fae50bcee15d5708b55d7778a2eff33567d7b77e38dae8fa1c62bbcd4e17a9ef2116a8aefdee6b9577d89ec0aa311b2c3d943aad46571f11cf95abb096cfde60cd171ec81546c39fc571dbdd3eebb2d4edf53c56f211bf7135d4206820d4229f48782a87eb1cabaed8aeca1217bdc38f92bb8cdad56bdde4a06b13d95478cd59efab839e71e553dce9f10e62ef146409b6584b3dba7dab1488aa31df9339f743f7b647bf13d25abb0ca84958c88d8a50c4c389c457876a8dd3ebdb779571ed62651f94bf3ab47d1555abb817ba4a2623fb72fc3fc88d74aa35c5188d8c98a6ac8928f671b48ca9d4f8f6896cb212efcd59f4f31af6d8c97fa5506fdb9edd9108261dbc4c6d91bece48e07a49aa71b2a9612294fbed963689e7af062a8c882617949dc7bab3dbbdb659cbedd25f6c64e3f71df1989e245ae35da5ab87e9f838f3a88454b53c5652d5779570feac7b69543dbbbda5ab9566af31ec0ff738bd5953f04b14e58651338e455188e131e594e54525f625ee4765b4aa896c32773db8a344c4662b5ec8904940d7e3db6e29e0d523b7da7d445658fce2eda082a8ef7b7176f2de4ab9c66dc1ad75461fd5b5701fbdbac525ab902722798aef28d864ab8988c77e44d3fa5f9cb1f))))))
(br 121
(br 110
(pk 9 30 0x1162dafd1f9c760f834b60d43c9344b6ab0d0f4869b302a4bb2ffd6f43f021d597f1330b4a667a8322db1f2b2fd979405f9e5c314e86f98560cd88625ebb21110e3b3fa9d3a529998fb5ed5594f3c3f18b6ab10e89aed331bc4f56a4b2d970e2f79fc97a370894a4d3c6dc180f8b62dd495df93a5b3797fe308ee74a94a8a755b7fe44da9f7f872ff5e63ed517a49b9f19933fdc21f9a72211cb77e75d4bc7066bd61de33497e1f6bde5e6e936b55288788f8624f579b50acc7c4e9745c15e1de6519043138ec845ba704234ed29034e8569b63e459db0c7dbdfde92ad35a16c3e03e9fd4e7a78e75bf256bcc15c2671d6c48bfe72d9b28e126b6270ae9ca320dad797398f91e88a41f6ae450b6ee70810df32dd5ac880fcca93d51337bc9fc31a10c4359158eb2f2cec339efefde7bf0f52b39791899579efd4ab5e2c25ceb0efccab764892ac082ff6e5faad25458f9ea0c9f6e13fd5a440868dabb311ec6943c486214a1e7b0901ff5697b689bc9b46dc191bc69bb38fb22cedcc088277a368d731ff3498247e78a11efc0cb9cbf4fcd2bd3153cda94ab0fd7e2963ed42b0fc376598adec89264baa06e923)
(br 120
(pk 7 27 0x29520ded9b6d5cda49b5ec364cd228df8d314b380c3648eec3538dc7b231481a0846974a5fd594fea035deaa9e256a84fd724c82a7792b39c4ed51581924cd384cac226efdaa77cba11b6ab03396a11b0c9b72067681968d56f51201cdafc0caacfefb0d159cdd)
(br 206
(pk 6 25 0x24a3b0cdb65904b65db1487d4e1f887d0a9e58ee4d57707eda36e508bc9d7123d8db577e2ee4a9d94dbb9e7755b5e3da843f4eba422126e79b503)
(pk 9 40 0x73cda0451b2659e8421fe28fd335173d133aea4db3bb5eabbf39e9c2b26fdc3443a75a313c21b0e5fb221f03f4f798ef9415635e64f7eef04e89bcefcd2fb53bde5c0a3c23fc315635e6fd53a9fe30683f71b085ef32fd4a9df6e422f261c2b1c8882187ec6709de7186b5c26fefd4b6ad1fc5e7786e61e782188aac1fdf89bbf68d56e3309b6a79c6fb24cd2adf3496bc4834e37e9edcb689b2da3294953b289dcea15583f3916f9de5865ab94942c3ab65bf297e441ad2652977037e155b46e96bc488dd050a2c9f9c42f1b26b7b0e29729729e569d61b5e4863f09ce469cf85e60eee5af45aea9ec35bc56f377d11487efcd23907d87f422f27abdcfef2a7aad4ec36aa1122d87cdfa064da61d1becbfd7893d86e287ce529536b2c2b5ba26a7ade76bae73ca4db2149794b9cf1b938a7f9cd8a577237e691c8489ce35da724b8a39e4faf2e9c507cd2f2645ce524cf5bd39ddeec09267f6977b8a35dbcf0b50c379a2e6c21470843e55f92cea787e45cbdf9aefb09ddcf36a114a13ee4419a5efd8473eec6b466ae97d948304250f3b0d2e17bcd3344cf3ab36df8b776fd084dca177323e5a32ffc652fb08819c83f7db5d5))))
(br 171
(br 91
(pk 9 30 0x368fe1bde563b0ca4d7a188a96b142658cb8d77df910848dca6224990253ad943714a1fb67950e89434773854a1bf94352510eb7dca7274a51d47ac9b3267f13b9fad4b0311fdd7e62589d6e2417eb54ef029bc933ad49c6c33552deebf2b174a5ee629107f3dd0cbe128b36ce33de5cdb943ebca6aa18147f53bd957e34791110f65937761a270ae26ca9730f91a726a3d60d08fb93a7e82eab6401d0d6f2dd3aecd73f987f22336de334926313c909892b25696ca653881d39e4ad169552095c995bcd97d66aca59d1313a96f3a1c16c49581e3edcaeb4697ecaf2116c97c18e232b3b81e27569a5ee5f79035397eeb113df298aa5d10dba26c94613a787cbf14306d755c3ed4b5d7e1ad528f586f230dfe4c348cf8c64460f96dae3d67fac2b07ac47a98ec2973bdf606c3a1e6a61791108da4f536b22d1a6ca59637350df54a6b108bedfa779573d9f73e82253028dee805b1ca1d96c8a9c6e1b9a8188a5c352b4b00a35c67d9ae3499787ad86086ba55dfa1a71a380a29137e632ebca3f)
(br 111
(pk 8 22 0x3768cda9f1f81263d6f6dcf07e6903ce3014ca1f23d97a8a7c71fb8ad472d8ac1feb0281e123b0a95a1f651f856db2f7453ef7c9995d663ec2051587ebe0ffed48caa562178ad155d6379c736cd204e561aebec4e8aac22be78148e76b6438e5f310aa2e97139b66cdbc38cc6549539cbe71bedee953498a7c27883f07ec262caa1adef723b897dae355f8f8f738ea4199277b6870fd969507c136f14b52ef283)
(pk 9 32 0x63d77612e78adf6533bc7b6d553edd9b73ed57298ad639dec89b549d6d20a4935105bbe258fb853fbb5c59fece2db4fb227781e6df0e1af76974e81efb7bac7d4e3060415c41d2c16f0e236bbdb71a73df554125697368330bc0967724eedea5f3fa7d367461ae0c626d8d7e29d2984bdd4b36e779c72a03ba290152e0c936453695713bd846dfaff47ed2c7e36e4d8293f352aebad19c7aa58ef53d94b0329f162214dd9ae778443f7be51ee6206c7c299ec1103cb6e706a28b2431b3432cea718f8931355d9de3aea788bc96c24c55d7398fe100d8fbaf2673b6ceb051ce62da07c8ef7970b7d673cd9bc133e0b662e7e2a44da5c1ea9ee77ac4daa72c7ac77905d6a4f7113df9e29d0e7ba7fc819a95ab123ae88cb60624ba5bbb0a5dc9b1206c7f28fe123f1cf2df581e07e891c713164c2f094aa6c8cbc0f37a7cd575eed52bbf)))
(br 181
(br 111
(pk 8 26 0x2939c7ec33fa7d5aeb09df724be27f4442e2bb1ec93297efa92b5512b8e6a27e4e55ce335c0ded38574465db8fd218a62675d122697fb52d1c52ef17e6a3f07e0aba77aecd92fdb63d61adefb0927e4a88856c1ef3a4887dc7f4098ae5f0944d866ba96f708e7ce3ab03db8a1ebfeb7e94bf467ae3221f912ae4cdde2ff8c860856f09d6611f9264a6ba38d40b13389ae6dab4abb4a96364bec8897477618fb8ef1ea212aecb68fc543deea59af566871a1e863d2ddfac2212ec5412d28b254df0cb2ff70b7179322c2e5fd5a92fcae1f)
(br 112
(pk 0 0 0x0)
(br 120
(pk 6 24 0x25ab2b96e414bb222327e6d64dfa6ad1926353d9326e4dd0a967912c205032257935f7349e4d5ee9bbb)
(br 92
(pk 5 18 0x136f552f2041fa3a260b81ea2695d7baacc2ab22e6c0a9f73e84ef717eaed4b)
(br 119
(pk 4 9 0x1fa9d2a3b0665baada30925)
(br 105
(pk 5 15 0xb42629f7dbc96ee792892953ef7c32c4f661dd81f972fc0afb7973d863f4a9de5fe1)
(pk 9 27 0x265e43f52112f9cfe45908fc932654bf5f61882b9f42692fde4fe054d97e3f7eb9e1f163b9ed0e813bf148fd2a84cabbf4bf054ba7c0c92669bd22cd5e4da475e9a4b615c3e6aa94a8a636e4ee74ab192dd2e0cc7e5fb2278a970aae7490fcd2d5eb0c6e8d7f528945e87c944e9743d3314e5b0887828ae9f5dc32fca62b83ef29505f36e92fdb4bf411ecd249b9e84d86129b6fc932ae5350804c575279fd01f4588d63948bb7e513bf4269d73cabbf4d249de97e9d2f9260fa137eb0d363fab16c6d0fb19645cf01f4b3647208bf7a3d9372a49b2cbfc2f23ae95cf16e0287d49a8a7c9fc29bf55a6ef46cbcaf72c93186a5cf2bd675b4f11963fa2ecfe840fbcccc99b2d042f2679e65d0cb712a93502dfb0fdcef15a1f4d96c1b77e6f07dfa29eb4ab0d7a94eb697bdd91cd6fc53326dcbfbd1edaa85e4de5a2ccb998051ed7b7ea643c933495773ca736c4689a8655c9373c879a43e21f7621f86779eecb34aec0b849d2993fd5285effa16c04c7e6e08e28765e47ac18ccd97423ad6f7673b0fdc4a9b07e64e7f275de8eb0fcb9adf9ce3124d86973bde5d63f61b1)))))))
(pk 8 29 0x310a5e872fd3feca5e653efce338f494f489f7443b7ab98f81faf8db492fdb2a14a87e2fc4c47fb3295cb64e028dcd52ac3eb09eacd46e71bf5cbd872443dbf02af57de3a96952545d2fe61387eeb029a96df6abf19e60531f5207c1ba4959f27c8c5f2c457ba4a1f8188c8b79bed483153170142e0fd0453d2c265eb0dc94f3b1cf4f39514d09757e8e36c7a1fab56ccb9fe7248f3348943e477daea2d7c5f3b73d4b24c573ada9ced9508773e50eae254a9c6374f97f0c0f832729a235e4952396d42899b22fead7c0d2fee9b))))))
(br 119
(br 120
(pk 9 32 0x5bdcc82796b064bd8b23766dc1988c9dad9ca7ebcab85e06953e9b5a31620a7a29faa5735e78ce5cc4813fa07ea7eadc18b919139036aafd96ad8a5953d453fda11ace5d472341a055384f9829dda5c0cb22f3390338a95a8e4d7d89a9c53ab9ea18aef1cb739a9d2b9615c9a731e923d4ab2c56a10d355d9b85709770ac06a714f9be4f22bd116e480ce8c9befd728e586b0d2e50b22d40da7b0fcc2b750266d35cf1124a7a899392fb4ffc9dd966a159e69e1605e1bcca7ba8a7b51ecb84ad385b90eb254e9a77658ea439b6f3254d5c9e502e3ee27dab4f1ad12dea7e2178d52a560b254d7dc922bcb389261ad50a8c5968fa8c9fc33f4a70bd4d960b27f1610e2ed91bb8775dd3deea7f305692d65eac6aa94cdd155eec89da0ccdb1d789abd70bc0afd659dde68b2ed2a5ce52b36288318b97a5dee6af30d27e2b02f4fc940c62979a75269fdc8907)
(br 125
(pk 9 27 0x29e71b9b0d747737658f49a565d127b8287ebad9ae688729e1cec4819a1249f916dc5053a7fa83659edba83e9714f06cb1584a3a887a27c3e26b92228d935462338a379aad239d4a6c8ae9573b8d60e489aba0b5123a5c56b7a25b5a511c9aef1a7aa6f5e45529eb79cfae178f46bb16bd63bc738e19d4da1237115136ee94e9267af13bdcd5a1a315e82ceacb1e8d68e92973c91cdb491d959283596bd0351302924764cd334efaa38ce65361ae9ac35916bc221277b5654113bd862b65996718d6bd2a1255d046baecaba8c78a6ba0b5e9e4adaf1dfaa1215a9c369e6d8aba7f997af344757142b514e9c53587cf7619e6883254568f1183e07ca2a7bdd8607e6f5c4271d4ad4f3729ee3e612db9c4d62b97187f74903546bb249a88ec933ed7a5cfba7a130d9a7707)
(br 160
(pk 8 31 0x38107aacac10d8705d1e6da4922151bd0989e9d0fb9a564e2dcec6214c15eb2ead14cd67c4fd0a5de72c0339c59677da8611538580b518d45327398f53e6bb8b0eb178de54f21c7902b57558693fa7a693f9653e4305dd14e3995f91d8c53e43c35a3f70bae7e54e2b4ea5c351f86618edbc6c3ae90425ead78abf26b4f50c351eab9ee0d49da1d74242f65a25a7543ab13cfe0e4135c27829342764fdc6f6595750fc8ecf56abdc2ca7c908f98560775)
(pk 9 29 0x75ea848f6a5b6bc5b8314d3f2f5d54f269097a5ba1e2aee3143ee56ba3a8d588b74900e3afbb0d27c8c5d7f6c3bfcaedb3a874b86b34973a8ae4b0d2635714275afc9d75e039c8aca1c6e086f15560cc43b5586934f2def26d2784e2879a4bb59c5391af92233906627a5daa505bcd26b8aef6b8fbf20c077709aef6bfdc73499f7e64135cda9271477e8c6abbda92d88e67279d50338ad1ae882d6b4f1c68eb43c4718fca1177340e239a5aba6d2ecb7d9626913f90afde4963bc7a1f13555cc065a9a9b4abaebc62307d364a6041cfed1bc750dea8f7e9e5ace4e6a6038bc5d935a1ae4831a8fc14351263bd4f2565815c9912724dd6a9b7f3c51e2213b0d1e77238c30755cd4b6b16bc35743f951752e9f4b7715d885e5869503bcd3724978f538e41be601d168f3553f90568c87a747603bc9594f73248fc7327f3e3cd3f2794332f3461c79ca9e0cc87b464da718a5c18bae68f35113f5cf13f93735394c1fb54ea43314db96ee2069b5d93f1ed7d689))))
(br 112
(br 160
(pk 8 24 0x2570e7a84e55fb7ee9f459ea0df60e4eef93607098e63bbbd4877b9a4d89562b7aa9ceb863283b7c9425e67338deae2523477a080d270825e4be5be3d56a13293ef0c353a078ac8b5f8f1fb34f12ded8185476b2f2924fcbcc70337ce84cbe48a48a7d5a27ee1e5de197bf4a7e1da553d5eca13032f6d272679411df3b349aab478889b12dedb816f81e26e1d51ac74fb9ded8de0e84c82b164dfa532fab527ac3784f05e681e0fa2f736111460b8df4f1e89c17e68efc895538cd75f3a7473ad43cad971340d3a714972abac4feb44ff27333269104f39fccd1bf5726bf42f7ceb784b882e4159791f9609837db92f709de7867947bc6ad9f2991eea21ebd6fb9d1ead3ad34a707ab7c94ceaf72b05)
(br 125
(pk 9 24 0x55cef2984ea8c1fdb9b14c190566e9f8abb8e2af76493124cd2cb1a46925283be9d96e7c482057eb2a499c7009ac7209a49f92aec0fac245db8f5a486d8856779b70d75b8a93d4ef1129e274ac95bbfa7d2a21d42a1f5ce392bce13e51e79d572f52ad1d8a74951bbc8b79fb9cac347af93bc357c1ab1970aca49338d7b509575e97cd29b0acdc944a0ca197cb1fc1abe52b1c51849574936e7aadac45f9d2ed04bbeb26c1fcceb7b88c0f1da496cf77acd9cc353a8f3475f3c2b1a49a6c238401e1b0d3d63bad62252b24e4c769d29e352acb05653561f14bbc5ed3c4471fa724cb82ecddbd6c4a6110d8714c3e0cd869beb2d868c33e9cd760ff138c951c6929f3623e4cab81d569f9ad6030dbdedea25e950a6f613e6ac59337e716de57ab1cb0a8ed3a6b01ca584ac9d037513f8444c2347527d6c480cf59b4a0abca9cb62b1de195a7a8a536c364cde9c622b5f8f)
(br 115
(pk 9 36 0x11ea64de5ac53a93626dc0de437b1cee5f36948ff19baead2996d7a5db0324fcd91c53724db8f8a43eab976b149691423d6fbcbae9f5e839b42f5694976c8e0f9dd6396dee9b34b0239af78807295080ce6f7d63ee8cdc65888f37190a6db9c5628b1248d2edac7ab3020fa75ee4fce371410d61ef3b2cbe38aef349ab7346e44e1ddc6bddf025c8c54bbc7d8d18a5ca6df4911a3cb1cdc0cc091c7e1cbbc6df8888df720ee9c223d509ee24df1b1e2db9e3e8531fe4524f07c0fe3e5c1abe472a353b7c071e77bcbcd7a7fbb14cfa16f7c0e48eed61ad48be37880c1f082ddd81ec512ce3e234d139cdbeb1fac8f794e9042f2ddbeb12ac6908b6f595706febc23bbbce336713c493e3f0d134e7cb7c34f5f39f6be2f989f72e08b9eac61123f25dcc278463c9f558d2ad3577eefe4d4dbedee7194c1c498c4c3ee8f27d6e8b83f5)
(br 110
(br 180
(pk 6 19 0x1810463f4db58de9d24c9b9a9b37e6f6c2a6313ca4b6fdbb0fcdf8ccbb4d3af3879cd6d18bf469c275bd37d84d6e28d2a60a79cb92ef6eac43ca6274d07)
(pk 9 23 0x8e564d5377844643d1ca6e73939829ce19acbd5661c3007f0dd9bf870dedac305016c70aede730aa56b4c2535eb9cbe734ac266faed36caaab44b07dc4be15311cc998e44eda6373f9618dae71bb0f7cf56fe130d461be8653cda9992f7aaece6c981a2d5189d86e54323e1cdf313cb08aad8d25dd69ac79bb55b8bf70e3596cda1f3ca7e35bcff645b7156f26b995b2a07b11be520642a48b2669299d4be37b69cd6f3593f238c3f3849e396180a572e37c6f39caeb51302e1f5bcbb974fa07139ad5605fd44f4d3b0720fe6ab41ff27305713d54d3e81d2e319d16cc3be43ca611b59ddc4739bb7eec5dd8ca8b6e3e2f70c4b38cd01fc2c084129b6edf9d09ead6f9b6274eaadfa777158ec3a7e29b996261f0c1c58a3a6cb80f09ec38bf56d649b9cab4d89e1089f2a6b0fe69569a5f9d17f0c9707dc0aa364deda75365313cb6b2f03dcc5b79981398ef7cab61c8966e123783ec9a75620e64c0e1af264f4fe1f508c313cf9faab4f39990966f8c79c27cb85ef96d9a5ecf8d6ad30dcfbe9a13e5eecc307ca7e11d97dce87976a6269597a229761b9c3f29a4c15a689e9373057f))
(br 105
(pk 8 31 0x24815be56f52fbdc1f79a5dc4a64cc1f5c926ec4f3ed4e9d7b8acfeeb8ecbe5b29d3338dc4ef3997adff350c19a2fc82392fb559e7dd3f248439fcbea76f9cfcd564f1ca5c35ea3f4fcd07e9b1e1be5f49f3877a83e477ba7d68d76977989e1b84727914b99f0aa2c7252233bd3b4627a5c621a0c8f03ea9c73f74eb923e7c924f7129dded18f34f399a3edcf988aac3efb1bcb39b778a313fa4327ef24711bccea5f4fbdcc5209b6c2a74908aec0ca729c10ce60c0c9a4c647e3196def198c69f9774131554cabf60fe978fbbda9dbe0869558f3624cc31ff90937361888764fd7b26c7e117d918da75614cdee2b151273ae40ffec762b13cdb6aeb1de5362d9b786ab1910c1bf557ee45cbc7d694e1ccd92735840c83e533bb46f307)
(pk 8 27 0xa7007752dcd21191de7be13a554b8a7cdc070cd21bc8bb37922d5cee2347d5586b58daef3afbef3373a82e97069d4acc9fbbc73dd4c82604d62dbbfdb177846edf0d7b9c54976efbd921ac0bf60f9256dce970d7b83124c9a3e80beddd9b7327841f55a6cdca63b4e8540eb449f8ca7f530888da03bb08b9c95c96249b99be6f918fd1e2ae24de60ab120a54e31269fa746d0dbe695009ac74fa4338e6b27ed19de739b3dd81149a6ec1ae9e93f53ddea6dbec9faadce56738ad1c4797e28f1ecbedca494b38ec0d625b73ce30661fbf52a79aae34cb4dbdc1c2dfb8149112aac53a2d919a410dccd))))))
(br 105
(br 217
(br 171
(br 190
(pk 8 20 0x36cb6106fc69f7be5fe17137e9c0506a97337ff42938e0f9cca677bf7159c051a469cd571bf2e737982b52345296c72c70bc0ac98692895c6edfa3bef835a4abb1f0a69da852b6c2126b60a63e061a4d815be49fe856949b6f82dcbd3a40846d215251be2e05fcf59171bc0a666dca6b2f78a8fab17e963b49856cbf9b0a70b7df66390dd66c98435e28ccbc69fd1df3abf5d050372bada8fc05016f47b4860cc49d8e9d5fa3dc4959405458311)
(pk 8 26 0x7f9f7dc1707e8ea2ba5b07e34733778a53ede0645ff318fbce9c05ef93a42b2f426c38ec563fa041fad97d47acf70fd3640a8cd12ee30ff4612fcbdfd333a8a831fbb7e2b611d97cd20b8de9d512399469932d81ea3d6c63f80a9d4729c6f972f8c9a3aeb1a8d464b884180d95480d4456032198569bbd3eca9e03a701cccd2e221e73df26f29296ff14051c60d638fc99b694301c966aebad4584a7cfc97a074f9e69dfae279df250a885e6ca3b03458c4348e4600b17d629837b9b67be579a130a616f7039d11b46a2521f2f4029b85e4fce3949e6da068f4f810cd5d76f94d26028fc97c9872a2da3426220931114833de681c6f31f01cd8a7064aa985a4df0cd94dff30fa36a50dd847e0353d36e9b3e5a34ba2c718d07edbfb))
(pk 9 38 0xfe74a9efb6873fc597abe9998fafc498391cb725c0e2d9b91dee2bba4c7c7ff24be7e4d81ce69f797b88cb6499dc7675b5bd27d2fc4a4acf25d9ff189b7328fd8300efd712f8ed762375a666a56d9c0cc7cc4e945cfe4756a89dca5e463e653c424b95819fb3e34ba943fa2e9c765ec95167ea1854ab64c43aea49b59fbe3ee953d7c52e3b9785f6ba33c9586bd715cccebadc5f473ac5711dd689aac4f1da7d4fa731f748ae5cbd4a49351a0314b53113697bd4cd3af7108f2f70294a75177a438c54413ef5e5fa6d814d435334ba2d7c317ff39a2f88c16ad2389e55f9a9c427f2dbce5124d53ef79711303d02e36874cdf1f54621d3e8b2ce1782f9206df895551d8ee931f97318bf0b7a9ccc7c2a6ae972f1dbdd5b56d9c4f25c1e578d34a4b6fb0c4ac46baa21128887f25f8f11c7f3183e9727e71afce661ecfc569ba3958681f8b7492729ea63e0c9be5e6d784443ef8e256f72875689efb059260fa9e5f0aa2d1e1fb5e110375))
(br 224
(br 146
(pk 7 23 0x25efd5ab7b9a1932ebceaa20ae8667c9ffb37cecca0beed48c7d04bb6513c0ee93792e720cca3fb1ff51cafc7e328fdbe078403dfb0b8c63e2515cbaf86f18f9c6bf75d09bf62c618ba1915c930d097e56b9111c8ac140b355115cfe234d7b95a63eb6ca10ab4fee4ca073784203cfebc0c9947e395f31)
(br 171
(pk 9 24 0x7180eed8caa307e8258f580c93128fdbea75e82845552348fd3a3bdccbbbf4fd6bd4109595b4eb667f440653ee56c5c290675b99be6e25f30a33455a0b96c46fb7b9cd3325030fc1493f2014f3ebbe7bcf9e69e753ee2da31b529cfca0684c44de0294817d6c7c3f815f673033798f8380fd6c1f85bedeefef336c0ff08880b34ebdf9dc94f2c2a73b83949ee52c7c292fef4697b84d4a630f9f014dc8b2ff5cdf0fe9c5ff33a9e60511ad15b7ebdd184ad6efb0af40f2e6179cb4320bcd35a0af3252937efdfa07b28addf65a732fb97c1679cb80a0c21719437b96c0c16fd8b8160e7ba26c65ea05dd9bfd65b11b1f01f2118e9f5d88c563b4b9c60ba88198ede56aefec219a623cc849717787052fd7642b2f4e88dd61586b19eed6b4bb3998d35f6b60fce34d08ac711904e794c2f70fe4322c3f7d8452e71bddfabf6f92fa8eb21597bdc165b4bbece3399b31347)
(pk 8 26 0x177cd263e5311662d0f7e6fa7e21e439cf3b6539eeafb68ca3af11cebe629c0bd6bf6525f23de8699cf862fb68daf10ed42398af85698829eaf385333bc05753ad7d3e3f39ee96877931f0dcc54924764cc317f38d16ab3bda3039d49fafcc7dd22b9597c68a7759439dc935d8aee92b31f2902bcdaf5fb99e622062981b16d4e6a707dea0731f44c5774cb82ba71debfa190d1acf81e0afcd13a453e45ff3f53ae49e72e53829e6a29f1d97cc45f95bf53ead8bb74209ebf9453af9267c5679cba7e27446eb2ed8291f4ae3d9772ebf653996d1c4b854871dbd41703d569f08763e4fadba4a19f24ccacf2be7da5d1fdc63325d64a90dea3da7d94f2ef1fcd)))
(br 210
(br 146
(pk 8 26 0x9229a2e9a6a0e7b9d4e555504886ee71cb7bf1ec90cd555550624f5e111ca91acf94602c1d3f17eef71b191954a085db0bcabaaab84718321de560b7db0cbe923f017e7d47245c0bf2070ebef24c3df28c077f17fa49fa68281a5f15df8eb86060ffd4911ecf20a0b27d8f94534be752565d5c057355b7c72fb073b8957ed7cb80eab490887e93a190442337c155a2785584e744db0fcfefb7b9e42c5615cb93eea5f4937853054b8160ea19c77a83f03b97d9a92e5fe93ecdf97ca2315cc435070fcbe7529a1)
(pk 9 36 0x7cea61ccd16977d87d5a63e9215d6c0a61fb948de4ba1e6944ce30151c075b91610feb0f9c64744dd269bd0efbf028fe62341bfad7ee6253c5eb3991d4327196e69750dec434b94cfbc80e9734a2603f5a2e31a725c7b92f619de977d8388e34e69f84550f83e11a5a36a03fe29a5452e8b31f38cd5174974bca66f730a8768df7be07cc2a7ad38d1748639a3a2692f29f1f80e7b9dea6416101684e61a6a71f12b24f99ee0d399022b1196c696a55c38ddf7e65f33dd8ae931f12af73125749abc9e526408ac1ce27194b7c0d04e796e86acf20a7bc924933f23f07e8e188ae18f9a5dd20ba480e5196c3f7beaf343bcabd6b29d641294abccdb94efc77b8c639d653230a6b53eb782d2e899880aac6da759a329bf39819ec499c607f65ff104456df8d38f817080fbd60fc0f639f415f59d6b6a723bec46f771f537dd6ca637d9f60c46c7c63f3407dfdeefb65070bdeb637d82dee7181afca2e384c20aca758394f332524c0bcd03e0b7d94646f1f8072b0aefd34221be7db226734e65195f94a2ead24fcfcb9))
(br 189
(br 42
(pk 7 19 0x15af8696d8607c0dc9af971495aae030b2ac0e5595b7c6388c172451ca2bbf5d292f273349b6909fd6c3851e77a1338fb7ce6fb7eb5ef56186bac7ef707e7def8bfdf732fc6277588aca4a6c7cc34b97c4f3af99e473621b91cba94c19cf293bc0c923fca58bae3963e492f98a13618190afdd3e0e2f15a0fdfa2ef2928e7b9ee026472fb5ea14d5d621889af1cfbf1)
(br 56
(pk 7 24 0x380e63e2b07ce41ec4355706c5cd455d480fea5fef9a47b03ed55ee4fc6ac7dd71ed7a49b9e69bb7e987d23d97b98f8aee94dbf40d0489e1759be49073cc6926ca7374936c7cd4d20352038aec4f33994fe89b251e72c3ee2f248ae7f004f09a5af74987d6221ec61cddf8fc4d5b61f1)
(br 70
(pk 7 21 0x97ca07cadaf2863f0561feb14e2e112b586d7845d68b846b6c671ab2cbc472402dfb1f74943f2278ea4231f68f7c11390ffecca63ee2051cf59251cd5d245f99a4d792b81b7e18b8c17b1f27cb750a916c449bc31d4141fefc786272fdff3)
(br 200
(pk 4 7 0x1e51e5b05a89d58623)
(pk 9 25 0x1497653546694d949b717af5f6e1f9f6bd03a9c1463ec60d3edc8326e324bbca861bc4702dbaa3158682d09b8cfbc2610298fa3d2edf38c23f3927907de65723ca79a522bbcd87a4c33aa7ce4440fbcaafac07033aef8f94ce49b0375f280dd4bfdf27c2aa62b9ea584072b17995a4c23f1fd1726f955bedd2f7718fe937ae24d3d7dc44a8c9792a5e3af498f9f646eb0ad021fa9c8f7598fb19d61f051b6ab7da48d4c4475f8181f0c09615cb82cc3a24d3650f2cbd7cab9f0ad57ee4971bc846409c6630397efe9af2fb727598d4edf0ff085bf56bd56924df7113c9d4ab9f6f97c071aa11160e50e687e3dcbc79569b0fc167d8dba55552abee5d74a6bf0591c472b3a80dc9337f5118ff94f92e07eee20bf09bfe642661bf1115779ad98493af589fcbe0fbcc59561fbac2b92a28bb883e2ba7c69258648ba05135e86b0bacc67df4a88ea9ff26aaf503c783e0a491775e237a957341f397913ff70763203e124b08fc77ad91ca111047884663e922b07ea7d675ba5e5343f49711198cf21f05a443269357c0fa3bcd440d697207cae6ff90c7dccf8d25ff9f72cbdeeab3188c2af846c9248ace4a663eb6a55fd9)))))
(pk 9 28 0x1fc314dfd098a6bb072b2b66615e1c292b6a11cae2e56b9a26d789e3561f481ff707dee8ba9c9422d7aa3038188713f0cbea22153fc675cae0361b1f06f2b07c317f10e2bba48c2b3fa9e4be4e9ca0fd6cf2ca075117effcc74fb890d42bd5f02b0ca493c4655fd83f5b3dd1cf718bf84ff18479779a2d45754e13e4c5c7f2b133a791311bec3f7c7c4bd334589f4e6a2bf3340f9fb7e1fba82331d6ae82c1f15b7e84dee074d1bcacbecfd6f53ce67bb2bae9aa23b67544c56a7ade0b8b86dfba697dd60b63e0fc566d8440ea7a6fd856cfcc3114cc3f29e29c20cc31730d2f906f99886ad0a344c1cb995f6348fc1f1be2dc95a1150ade37b4398de43f5d245aba2c722b0b128ad368aac4f74a497daf1f1fd1842c7cad7354621c0a27ba56f5e9a97ca1819029ce2c8b95cb8bff2458fcb3aad2e6d89e0531f2dd767f0d3c83ba4569231c30ade4b6578f)))))
(br 91
(br 210
(br 125
(pk 8 37 0x1d5e7883eef24dcd94c57a905d7358bed5bf0316e1a95e39ea92531ba2647792534ba40dc548ef425f9183e84d51af6c99d5e5af6a8819aa713cab5f495691d810d21587e869f2dca3354826c131a62655a453e8a7f6e2082aa0aaeaa7d50b6eb2f2dc2c08fa8837f8702cb6414d0b8413487dc5eb912fce3ea0b9bc5b818c4ee9f3492624669ec9f5347b38b49278c97e95508deb0d7eab9b29295552955aa8f6c8bd4820f9a5571a5eae2771a46e10777791c9cea8aa370379188379e4a6acd24c9bc4d2e31de7365790350c7810fe5a1de3a20fb0c4e7f265e79bb2f33cba8a35734ab79f728b0def4e75ceb7b257c70dd4e2765a14b92ec35f0acc4f3139e72a8f7707)
(br 160
(pk 6 21 0x696bc4ed334624a0b5f61970289aaca726825a26e065c50c9e7c929a6bc1d3f1e45aadc549c0fdaa314cd594e646c311f4eeaf301427f7df)
(br 115
(pk 7 22 0xd4d799576bcd617ac46b3bda94ce7df9ee9a6aee7197e951ef1cbfa11184e02d21af8d7e5e6233a9433e944a1f539e5cbae4fb64d7a4c5f7707125e77ef2a43bdfa85e52e6bbe3b8ef9a3bd26521f957349d5cc5314fd4e4e7dfa7d11cbf6bd7cf6499cf0fdb22ff99e63449b983548e584737fbe6f9cafc8c73441abf4bcdeb)
(pk 9 33 0x71b6e29d9138fdb6bdf63592f51a83e8b3a88da33588a5cdbc40547a082bf35a00ae7e4ab9056e0dc1d912f9de472dd96f3714e2348f0d7adf80faa398301989e6a4e2a6770fdbe27cde84940645607c43c6bc85a562fe0bfa94976c0641d25e639bce5c7f038b756a284cab92a67a8fe6d9487f223542634d8b6869d724cda692864dab2f8dbe44692cbc699bea0c98cb9bf8175220c924f994f88930b61f3dd6819926f26d597b0ea5e60593208c5e6597a93564a261a166aa0d7981a1f40d8e76b674a94dd74fa314944daf06c86a4c0a08de8aa9f36bdb0bb6a7d49f770a35aa463911b41d2e2dcd5722f296fcb1368e6fe3d819aa4868fc03de4196a934350f3482d7e02edaa54449d680bc8dfc1689a7cc4f6deb2e349461396d44a49e0df33ce482f58e4d639116ae053223f35004c19261b8190bd622b35ad7da3c35ee64d1f24ebbf07beb279257f4203207c4f64dedafc0df693e52e8f1897dee0e1eddc108f7d6533b81dab82c3f47bdda37dbfe1))))
(br 95
(pk 0 0 0x0)
(br 189
(br 160
(pk 8 37 0x7bb0cc09af4da7459d4629f59788d868f5d1581938b96f6d4437105eef127aa03cbe2b2044f7be44f3770724e4c076a647570a652df50c94dfe9fa4de29264c1e131c4d5cda46f0e6ef1a3aa9de6070dbcdb986ad27352a8a73f0504673f929bce6cd4ee71691fc44eac31586a86c44932a2eecacbd09b0d2e45989ceea50cfa4324c1c56558d353b905fadf34b572955c9b0281def84029cdedbd5fb3362c25b023cebc0ac3296ae1aab89e02e4daa77904920cb8cad61065e2b08e49267c0cf584f09e5c2c118473435e315f3b29973f32d75d6a5e379aa4364c1ce740ade8b136572e4d7bafa7d860d4dc78be92ea265bf34229f618dfe781)
(br 125
(pk 8 22 0x1acd74788181c4ff99a1af307dee4706f39dc27a107d6596fa726cb93e624d79bca3d7c1af3e307773b9eada1cb32dccd656e1935a434a152074b9585f0fa134d2d89e9239a9088bf9415526d9796d3e4ff3844bef729f2038ac9b6b39bcd9641089ded5612483137c6b49af253d6313d5defc39bb8fead654551194857c0a7efd749f9a07056b60f9fc8e8aacabb6231a12c4be05a9f29a53eeb93f4250cb8c40c8d693d789fcaa11b7b)
(br 115
(pk 8 18 0x6b0f5ebe5ceb1a9abe71afce2a53e367dc7539df09ef72977381073ad36849bf6286fc3f16da86a6aec0f1e97eb2fdcce303278eee3935aef125cbe0e4d479d5e33908fb9263945bc6eb6c893611ae78ef365d63f376e727786efa7dfc9f0d479d5be0d526b2fd7c933483f6a03bb819912f261bd65150f19265a65e66b399c65881fc73496e179af6a711117feaa5be3597f347beb05e50e064e36f94bddea5b08c79d68f1ff9)
(pk 8 25 0x3ec22a11377e7707249cdde36f76ad1de341a07398287bf52ac3e39392fbf909560dbbe701687839a822d6015ea46072f8321cb6e072db0d4c5ff31b43548465dbf9b75106690d3e9b4d77c7b635cc3f87c02d6ddcb89bad0ac3e899a43fc88167f4265b512795734df04fe675e68299ff380ac6ab015acd41994cb116e0ada6bf221883a7c0597920579144cea533182de7369f26e5d93092ad604c4db56e7868e54834561fbf1fd7629d7a7c3f24c0c9a5aa7ad59dd34d4f626acbdacea9f6ff9eb2ae799241cfe0397cb67702b46f37d81b59afad00faff5a7d036fbedead407a11433ff59ecf5348d15af51bd132ff5bc868181efcf23f0afc635a4bc8885dacfd6381b17f0fcf2d53e953ac454e79077db947aee12686a856ff7))))
(br 125
(pk 9 31 0xab73cee0641ce3ec655a92ef78e7b784821241dde49eaa617aea91cebe530d0b2c7b2d8b60639e44a1f565e2286cacb702ba89f1796bd84445f612ae69dce65b05f580c68d7f59de929abb2d86b2d2935d66b0d0bdaad7bc725691378a90ab4d38fb883bdb509fc4f5dfab2606416cb73cd2416a9cd24ee52e30ee07a786279cd5f1cd4bae753ce5137af2d6f01e84896c338b5889aa55838446990ceea12338958a6ef3adee5f08e100f34ef5d88ca4b72db0c5612219dd0266b4a233e27796e8235e0e6bdd63c4df17b677b54940ee36dc1de5d4f4275138acf73aafb0cbb7148d39d2ec315d6852f5a1f5ceba87131fceac3b78eb9a7f1fdad13139d69e3f82d6e257bb89862ba19cc897d65b82f11f37e1af8139b26c1dd73bc07f24d8361032255096d958c9481b0fa8a46995e512cea8f3bc56c2310d295f3b86defe266beec0693209a557)
(br 160
(pk 8 24 0x7b89e6afa5c5f29f512b4894156f00bafa79aff325c7bd3e6aa33f81adca7e19d4619f713df6ad05bdb1bd867dc9f202a080e2fd3a4a9873f2560156ea11bcee02b53abf5e30d38de3904abf5d524b5753aecab4ea3579a37f394fab231b7c0892fb55928af9d4ea15bc2aaafdd38c4c9b53e100bcd03c14fe3781dc0a432442b1a73d58a6e70b44d87d603b5e6a90dcf3b8e34a89904a6caf50d8f)
(pk 9 24 0xd902293038d99b61bc7369439377fe4735277057ef424d94830773d76493033b94a4ab4d42235965e2b79f905015cc0507b6b7fd780a7379c4c7f05ce6c3b0c7b4bab5c0b90d9728b613cd6aad4ed7a88c5256cf350dce5b02bc64bb993c050ff873cc94863f5596c4f9a4864d05f9458b724f38612bf8143e15d69e56e0852ebefc6bd8724e63da265b7ac27d60859725218e5fd137ba858494697653368e217bf8feb74978ed7a8656a916ef33aa2ca57c73278f39334052939c3017c8e5e5af35a5eb00bd6299580a95751e72736a0df70a622737780ae32aed23edce35e67da689c2e3984e365c274d1bc0f72ff14f32124e7e06dedfc44bd7d6837c63f919869c929a1156fb893ee8b1182efbf20fc0f1e6b32c5235c8365c9ff9e8f35aac1a3f399dc4ea75089e92b6479cbae5))))))
(br 77
(br 124
(pk 6 29 0x1fd2a5b6188c8e9b3696e523d86f5b546b056f89d751e6a9f4d01f937e49d784ab93e2271afcef)
(br 115
(pk 8 22 0x6c9a977d6752f81ad5c56bc7339e1a0e5b8315ceb8eb495f4dbb6bceae7d89629945a7dee279beb962936bcb7365e7e4759c94cbf627153e692de2a95a0349bad3a692ddaf01aae1ae7ef80e7140c90f108ae5bbcbc7365b4eb6aa72fb7b8eedbb5e63e62a3de6a4524d6a75d8a080eb179e11a8d6ee223de6cdb94aa9d68d76459886234d593348d554bbb0905c63af6203bb96c348271949a422ef)
(pk 9 32 0x15c0eebf3cfe49bcd169f78ef7393af93aeb73a654b13d3bc0a6c9aa2b96e6265ef904313507f09a4926abf770c536069a5bb7cd3fa6fa937eb45b9d3e60f96ce48e7535568d26cf517cc4934ab0d2ead74833d4ac927a83772910db43d795b84e15fcdf9e40dc96c0634f50c6fdabbe796a6f8c4d4ee5b94e1f15d378435834d01b9bc828626dc0bfa034fbcb5e9f562d5524dbafc56fd520177da7ac5b8c4072bbcce49bbe6a7a8ea0faa6a85707533cdf9debb24a086384eee31c9fd75f68f1e91cd6a2b17b94cee5f4f8d657110acd249a69b4620bade9713cfef5749d2eeeb9d2d93ac45af2ef7c9f35c289bc9d20d62f79900d360529f205e1a9c072e75a5dc80bee2b1cd7f7669018e57cc47bbdbdf29b55fc39e5cc8e4d521e994b967490b2feecd5f5559a5eea8c465b8d0bee40796ee3edcba9ee73f31dceb498e60ad4f33ccc4934dac4ee7bcc8140ce13dc9b659e35f26dcf91ea9d76d7a5cdf312c4bea3e655b9ef31a79499ee564aa996f2fbcddc9b7b8add40b7bb524a6a6c0a1a0c83b1f)))
(br 110
(pk 8 25 0x4dafa54222baded60ae4ea5e4f2e6fcd21464d7941b322646a91ecbffd2ddab764ca858f834eb80a62f3962108a84932af1ba4930c7f40c9b4e752d534ef97663ebf296a5f83549cfea5b9f6ffa5582d8fba4576a8a414bfd5465f129b12b1c8bf9b255420b87f8bc8575615bd664316ae913c6de48ea61f39c9a5abbe0aefdbe2745cd5937aaade42b2bad9896c171bc221b10dea0791c4e114e92618d0d1713ce792f21bfa4bf9b05052e6fd56b13563e466f8ffea95351f8ab529d302925b15cbf15cda9550e8fa279265596c4fe22915c9371bb1ec63e0c995bedb88536352390f2d9226ddc4dabf4bb2c149b7250a3eb8d8bf402c91fcd07b52312ad3f345758b8a6dfa6dc27bb0ae52d615d4d9106b7c14e7970c5c83)
(pk 9 26 0x221c6725d9ac4bde6a4a6b2f14b52481938be5706aee69266c9b42490d4c9d53e3d91df93e6b05df6233f9dedff3944f6a8adfae9328a7d4e55ac894c9fbf42f9ccd9ef36fcd90af2a08c90ae341a9baa718d6da4915e84bf4a958f5bb6a7af48ab24f290269318446f07ce4a6ef1ef94f706d5508574e110ff65ee70f12b41fb9ce72a9d4a48ac199c7284c5360d990f4cb43d7bf08b55e52a5f5bdbe27bf5d31e11b7de3b97ac456295b94ed58cbd5e31ab7cb79a5338889d3e4e4d69b5f98d133f708187e0a352fc6a8f73cdb98c4357761ec5fddfb8ae6d24cc26bc4bf8f1a29532ec937173cea536aa55e842feecbef2a462532dd62164cfe91ebb62328754e29f91e0c88ff7188284627654f97dfab178cd67299719b16e9715df6fd4d14f17b8693784d419c4d78a6ec9f82ce72b4b1f))))))))
(br 200
(pk 0 0 0x0)
(br 174
(br 120
(br 146
(br 157
(pk 7 24 0x1ae7b5e1554fa7939a587b71f26d023773c2deda2e1acb22f4b61bed2ee71ea7c1d844ddf9a9d94b71417a974e09413481783a4c1253b503ef817839854b03b509258517edf4a125b8ec0f24d4b538dc7b3dbfd38ac3661c8281c1997c95faad3af7edf0147f8596e971ed1756b7c19bf4bec3428b79f598919185c24df394e9f0d83)
(pk 9 30 0x14c1fd3ecc5c5273847aa11ba64e706da8ae7ed59fb761db06b4db2b4ab3501a9bf4e7045b36c3655ce932777e1da872c25eab6597f6f50ceee75b8247056c4a1b7f0ef6f3550c5752c767f1ea8406b7a71a94c120c19a875e06daf03071265bd28774dbec82211eaaf040ca2aa96114d0936e6066240c0f94eb8fef275efd29ab2a64bb7903f04cafd410688383969d18394b69f614eba652a9d03d96fd3d812a8bdf6e7bf493bbc8a84fd7304824554760a095d8150aab1396c6e3d353f67d4e972dc0cb5e9f4fdf6c7b3bd2c25025afc7bbb24c6e71c825b897f6cc39bbc77fea17553aef6c1843b281a142412b697df195e5b6078e49c21c3b571eaad0a2512b9972fb9d3efb079b828bbecc3c915d4ccfe9d4d286fc24db0a85ef2f1b0cbe30cf9da4934ac2b070582f00d344b9ca4ee940bcad9d84828b93704764a866697216c192cc825e47b208dd8401307667d8ee76e76197c56078527d432e7959b2a6d8417beff))
(br 106
(pk 9 29 0x7480edfba8ec757f958be0c066ab3b2dc0a2d1ea9cd44efb799a1fee47f93a9d560ecd68c7ff3c9a6e1d958ebe629dd437d71ffaf1d5e44ed5cbf3fe4bed7477ab4d4a29dd4319acf26928d92533c1b72a7799d44e2d970e4bec33b15de456f30592d17dba6efc9ba79cc7fe325f8de8603c37d8ea57189372e429d52efe8b8eb242b1b86c2ba70acb1dc87703a724c76921b7dcf8d181a4854ff79723a95cda4db9b197d8753f16e4fdf9d72995753f563bc21e3a2f3afa557dbbc7075fbaa9b4c67460eac7289fadc1dbf490dcda579a3abc9e4afd239287cf68c6e050d409b28954b7bb0a64ae25bbae9555d3c76ba1cefcd2ed362f24c977774936369eca79472bf1bbab3c5ee6b528baeba4af490aebe62ef285be6df3fde34f87b1d0d05f74a66a257175d78909a51b2cef0ea9f55254e3f917d93e6aa6dbed2b3626030d8ffab5d89f6bed8e66c0bdcf72fb67e4094cfb9f029da49b2c7a21d2efe792b8fd3f8e47668e2cda514f1d00dffe5a3493b24294f357bd78c88369b5172ba9a06cf2541556e5d0b35e3afe5cdc5963b3b9e41a4b4667817a4029399fe64282c05b5727b65633d2b5eeb4b)
(br 102
(pk 6 15 0x22735bec129495fa7460dd39b7dfef31b5a876cf2e8edcec98ad3a9a6a40f49d52e50e1)
(br 90
(pk 7 24 0x1b297ea7d4ae454f78e3705bca5da8d3be65b7eed424669f7a43fba43774b37f895352956b469b15c167f83768533528ef834b9a4b75de097ea2a7ba41b2b13e4396de6953fbc97d366d20b5e92c3515d9fe9715afe645f178765d6acf08299749d5a991ca353ab2f1265b235489c7ccc3e58bb76ed1b85e53ca4eb7e2db28a41b7c6f0a659ae08d)
(pk 9 26 0xe606cab7bcde4171e8ad4edf2974f1a848f60977a7502609951b74b6ab34164de90a1e6a882abf4e2a9c5a532503179370436e6b9103ed8d43b942c38eb466dcd2d994684ed5e6e789935de4da793e8126f49941a29e5bb2efaea127da36a3b8bd4b1be7fdfa097613fae97993494f25768d94a6428438926e59f490ef34764993f15d0a5668fa5e63b56256684bc94c81026ecee7b7645fa95bf35226bb4aa7b92ac55bb9abcca692c1bb645d27217629741d9dc6ec549bb52d9e3284cd2dc7b36ead514c819ef977e6537e89d4b973a994495fbfdc9574f398e7d29f0ddd4275f875be55c2aed622b412fe8439b3c1a3bdb0ca6f2cf727f9da17158752a851437374b1c85084acea9765bf4acf80f5519ebf559d8e652f3e912ea81313bccef33cb76aa535db5e6d59a14063a3927e079b4a6b342d8e3ae3b2acb158dd25424b4b37d3e037297c19b14f3e061b)))))
(br 102
(br 140
(pk 9 32 0x5d882358c9eddaaa9ea5937341726d846bdef929837cc49bb4a6197037cfa43a05c94a6a580c687c30e9435266a7c1f35c3ac5035d3767461d4345c957abaf279e95126d0279a7e79fd87452f8af5c81f07cd1cce9edd87d4496b85dcdb5e694de672bb4e4da13195d2f75ef2fb0325306a914631626c20d921d6a53cbeb961ba5e6533fc4451391a7b74b83e9f50846fc2677e27078ed873b9e517725f5bc7224a650e7c9f9d27cde03cf544164d7d82c7a53920814b3eb61696218899a7ec9fc76279f7b6d78f54f4b0a40dae4d12bf4913a897c73626e2963d9ae72dc4e992db0cff16c1a4c18faafc6e769b5a35bc48de5b728bb0d7d0ab9c2f139c705a64be3d2dc94ff1a58b0948ddcf5e8f54e799911050e9f725f290d08fdb52697e11495ba114b9a0b973cdd8f)
(br 155
(br 119
(pk 7 20 0xb14d4a7146e415bc0a82c5a0dd5e5edb5e25b1d174fc78750715b8a4c479260d968bb5ee6162a63b26bacde3b471e68ddc6efd251104537a49ae968d74234f1293746731a53c94563ac9a1)
(br 112
(pk 7 18 0x1d8f4bbc9c8a6953a9f7950bc71e1aea61ad30d3c5608a3f7c8f167066e47cd11e5a976f8fd0634753b2fb3453615f417d84b4cc522af6c6f76610705191cad7efddda754bc3af6d939203a494ced2529239363db439d242f361161e9)
(pk 9 31 0x4d23bf4da928273e3d74e58450afd046bc97de3b8aecee12ef97f2e40ba4da259a0648f9b249a84b7b9b09665a0d50adc556207094df926c8a80c1de57b01cb5443b9a1da3e9f1781a2ddcfa178ef19dafabb0bcee9f53dc46efd6fece1ce3d75fabe9dd4f4968d7ee93692aedbe1788216f3276348fc2a41bf1e697ea89dc1f5353d32522a47faa85d2e2370ddb4e6221c9cf8f2087476cb8e78a7c777ea78dc17084eadf4d926e20b82c1a7625ec3797e8b42df50951c0f7905b7e3c734f1ce7c0bdf4193b3337e3d871b9fd86f29d4730ce42dabb8836b4eba4ca25a3b2953c1a8f2b5f4be85d3f240184be3dcbf4b7e33fb0c4397de476a7a7ee8e52e8131c818dcb75f4bec33fa6f84b5d05c76499f159452615f9104c9f8a7fa36f1307dc41c070d239b3dd12a7e3ce653efca75e14c8f96f497eda0695a9e413ae3fcb83e73befd3d5a3e25ec57432f20d523b03f3e478e92f423469b72fd7a874769f07c1c4ec7b8b981fe99a1b977ae76afafd3c71e414d8eca4b71da5b839c61d71348367c56a1c26f88fdf0ea99d7bf399491e6e9f368889)))
(br 160
(pk 8 26 0x9a4d1549486b316afa6783aa594de6e9341f5f49ad9dce8fa999dc53a593e2aa87c4397d750b876f3ba52c2194b0992205e609df398219dc6f29e190bc826dd664adb6099ae3d05ab46f4918e0789d4b67855503e5adf05c4e21cea2b18e99a48a81f1397df3a5e0ec26fb866c53fcc2f2f83e7579599fc5b9313724a33cc1f0be4e2bf5059fcea2d69558657674f216986fa92679d8e7361da9547113838a8be27c98ac279d59a3e5ea4329794b03ed7beb0c94bcec2e1539dead4bd6284f3a52f1ac98c53567a48ac9b5d0eefbbe05c2a8f8a37b7)
(br 180
(pk 9 37 0x756b8872973a4d475f8c3fb7389de4a71e569363c0783368c57a6bb7c28c1dca6d12c8f072e38f5dcd5f8872757ea72e4dd79091e7623c8476d78c5fc07fd06dd1bedc84a74e23e04f0c0623c8f7aad15908322ecb51708e5a5ec7cd4cc756d91f3ad5c5ed1e9d5a3b61fd91efb61888fb074d4cc479761d3c18c7a91d73953c0f3fa392f1e6a1d4e8ec56a71511e62a5b57058ad454f0325364c8ec3f228615538ede5455a37a751fcd6f3ee7c4801dce4c4a7d3ac51ae425a7ca5e65b63235c97fb3edb6d5cb6f2c334ab4567f53a7de65224c5be93626dd42252a22b1229ce9768e27011ebbc9fd862b131e3aafa76c9857086f187304cc7466bf0c75b05b96aef207ab54448ec079d7380f5b89d9e0a60e3ed9f76e4f6ea5e53d7d1a1d5113afc0d4706a647a2b73a4c10c3a84d7ec3248afad5cdb9a9f01e77885b72f6d45099671bc0f659ab080f3a9f7915afa8f1da3e137ccd56f3153e3b6a1b0b9e43292dc73cfb5c75f247d3a3b0a94c8e17)
(pk 8 31 0x5f5d47a4a4cdc97a53986b5d77c75c3066a6d253ecc4757f30ce7af3caf986a57e2452563a818394e4e0e5262502e0efb3108f16fcd01cea47c8ebf088522ddd5198c54384d40e737997cbd113fb5e292b1ccd1203b8d2e8604a69c96c16bf61923e62bd463f9a2032f68e341ce13485476bf2b70c48e4c4db254c8e4689c56a27f8b899cd089cb0d869e36739120881f35844ea5b3c3a9f6caa82c639dfe4da473f8aca5af08bcd8625454f33c4e29f89ec9aafdbe6281c63344d7156f93ab0c4e67af6961a6e23986270440dd40bb93193166acc164dbff2a5f3a05c1a108b473154735c6ea5a82661be984ecd5d4db4e9859e62b5f2e02229e6d50dc8970299739c4c4b71bcd56b0f9ba188e5cd8652538f2ec561ddd9f)))))
(br 96
(br 155
(br 140
(pk 9 34 0x2958afa11cbba2e5e58697df2ee2e73c33329deee3bf5c238d2b1c73ea780fddcc847bbe2238e77dc504cb19596a7b94aa3c4d421fe84a1c894d76a79c8e8518df929550948edb9d9301e8190c99c4d8737ddcbbf56954a7aefdbaad7d4e86a537ce76fa55586831ddc4445f791d81e315c8b4caee97176966ab4529559bc933cf77824a4f65d86aeb220c4bfa0ea093f42254f958ee231e12df6bda336ac5e34a8dca5967f2fbcb0dcf67e8ebe97b010ee51ca687be953656f2fbcd68b4cb561d0ddc422cfd3373de33f9949e69439930d2894a19dd24be6f8947102854260f8b54e5c14e2e3758e7194b965a5c1f0eb9e99253b603d912f62d72928f4cf384a0f392b03b999a7f45c95be37568acbe5b7db94e84ab04908b742c3298ac761387ca189a4cf82b4d292168c5abe9dc269f3609bdf5378a8133bd9fbd52a2b38d766d0bdc9c778ca5a373905965ba9ee2a10d37f9e0a97d6f13b229d03799916e3a6fcb9ce21c2442531b81cfe1)
(br 105
(br 117
(pk 6 25 0x9bf5510bc54fe2107de574074f3bd86e289a6afafd509cc57291816d4f8465e0f7cc29f2968cdc72ca232bea66a1292871d)
(pk 9 33 0x4adf37e6b08f6411688e41ad3f8ed863aafa9e238820fae75c53df8aad780c34fe3b16aebc835ca8a69dec2411ec73be0775c5e6f9d56c412ddd76150c0e4a5623d29040c42158ef4a5f56a6c7b1789626fd4cc75615b28d3f3f01c99a59f01db22260ebb4d91d84c50f8752f73e605af1596ed9d36f5208bc7576bad7a7cc0b673b83e71dea77b0a6cdf4ff5cc23a417e8ac5e6d297b76cbb739a853353d156431d739aebc6df3b885665b9b434213b97d29854bcb8d21e50560d4a23e1bbe7d912f94f8354899795c2983e726d95b3f4f844342e18bc76a7a67cf713d40e4923e6ddeaad64c5ee2411ec17e1087288e455ad22ae12ad1f3a6f9a37575d4f208aca312f934795af6cee31c8ac8f8754f0ac1d448aaeb85e0f96e770ecba7cdf4a01d1f168af26393a8acc9a3c7b5e55f153295091ee6ed1d57b78cbef2beaac56a7a7d427123e34e788e9fa51b3d58e51c7bfd13fb3871a3b979ca28d59b72fb955a728983c55cd9057d4e981315e436487b11e5d4f64d3a524b95ddc68ceabb12f8dc97de4ca34b77ea7ceed9c56c38f32897465f792903d86be8ad2482a11d08ff3cdec7))
(pk 8 30 0x1218d00e74e50a2d146c8ceb7c8f90b24d95d033721d7951075d851cd80e533724d6872374c96e75790faa5e0df551471ca084a8edf295f4da2b9dd44ef1117b8881ca5db7cad12efa680f10f89a466c47c218b5ea243471ae73a9bea60a87d3a77afac98ca769a6dd3e9046e530f7be1ac9921a3e20ced583db2b8f88edf4112bbc71fe05aa919a99ea34ab9d14eec292482ba3b663bcab73bba75b3ef8aed7949973eb9e899b7368ec7b0e8950b74775bbf5322dc68dc83660762806723715a08b70e83a8b7c3b996cea7b2e116f3c88a862b8b4db2052e1a2af1d453e070192bc8b58456a2075f2cf674ab294c79c51ee64db8a649b73009ac5fa4cb8ef56bc0fa91c6b70da1)))
(br 157
(br 125
(pk 8 27 0x9f648392710c97bd985ec987172fbd5c596a5ead0b47b567f56bf42b86f35db2deae706c4a0f712b25e840de51cf7ab0891a73c85ab99834e2976732a089436cc850e8546ea10373a5d4e4165614730888343afd158f5cf27c1c12956f047c8979c137b17c0e9c0de50684d0c7856957e875e347d16a149fb672f6a7794bb9dfac8b2e491f33710af082a0cbd413f651f66031145d966c4a89032dce31ba851f5b39c5dec430d27cac45c46667ea7ebb0bd7d73)
(pk 9 30 0x42844be8e62b10b027be9d2c7089ca097ac51cdd9de5f046fa1a5bbf6b4532b4ac353af545c5a97ab2b75514bd42fd0d58f5b1e538393be623c1c22ab3bcc20cce57d03efbc86d079d0d2f4dbf3923981e7c81347f0a9b551ec82d788eab20b8cd4c536f7ce661bebd51e6f98a93931b7f53e5b81c1051f1ed4ce326e85af7e9155cc36f4e7b3dda2403d8e976459606ad1b9ab672380f7a58ec891d3b421a1dafa9d731cce4d5422a5f7d567c4731a3137d03a3c742d9de38e491dfa9f1c7e679f933c3ae2f5248380f03bcde353d3ec32f9be2a47c5667902ab07de54c484542cb356452815838908874e35d9a86b226797d429c8aecd421e7244a3d2b9cc28f9262e1b2f44d83a740d8778de60f8362542ab040cb9b5b3b26f1b97bf9cc9d72f25c12e840dcf16b9e3ce71083e04b45d569f06e147f3d2f871893647a34e79b936abb323fc924a181fec9366e40acc55c9f339df46150debcef893564fc0f0d6118a72f73c4b9c1a77be1cb9e249b06c43350d715f593794097d4a0a9da0920bcbbe3cc28f9d104deb7290a4791ea647dbe7ee11276e3a5f7914c537247c1c0723d3819f99267c2bf51c95bbee6257a2f))
(br 163
(br 140
(pk 8 23 0xa699038f1fd437ecb978439494295c430bd87ab1da48e89f56ca6529ae3961da09de47ce91e1fe3cd1ccc91408a56cabbe87759b8ca6d7b8f94f7a3b936e32996c9c3b025a6a0852f2081a6af6774ea5e3c3a81c38e3f24cb2938e27949b0ee7417d0d5ac894c3ecb53b1f2bf482925baf4c544db3a5424bd71a742f03370a4915bcb60fab5241b13e55f40c274ad4d9c7f3b494e9a84b0cef4ccac8f03ea468b60d9abf66ec5f435fa290dc78185e0f89d4f3652ae44aaf42f3b67d285027773dc5fa9d10e120f819a8dc5b4cd3e1)
(pk 8 28 0x1b5e81928ecad6130cd936e43534e664c0cdcafb1e56b512f51c8d1890daac1c4e90dd13650d0c9a8f569ce4c35cf2992de845766a2f6843603a6b647a06c7f2de2d45d9399a05fb292e79638d39e22a191229d98245ec48b47a8bd0d0a0d8eee8ad715d45cece2247a6c8696e6af5731b2b3370ed257442d5506c340ddf44bc3af5520b6fa7739a269abaa1a2e49b36cef547f3e5099c5cb786d0a3b5b315840e5bc24a6749d253d266bed3c8b8de84343dc30fd921d76b3158ec938c776edea10ee5c7a5f477661158e5eecf9442a3e66bd5388437178b6220710e097d90879d28473b793b0c50ecb2e08d3cca761afe0bd84ad357b4cd66489ec9de1d208f4c59d710db89dab922a5e06c33aa69b4294824687b94c35a3fb98fe2203df4d186a5e843e57))
(br 164
(pk 9 28 0x326971cd2a2994ab46397c5615d589389df91caece6df8502bf29a242bab1e9047613afa5d0b3a08a6603f9291c73726cc5966a1da241b22bb0d1ea870944db03b0e56e4c20482071203de883366db91e8e47b34a23b5f04df49d5585a8e9978c7aa72f81e1438e2483b3818f366ce20ffb22faeca6723f8ed98822fcd9b807297203bfa1566be868f437942b0aca7158ec1ce3348efe410d00eff8606d4c5395d683b7f61ab5915f5937ec9dee61e97d7b52f272b4e62b8502f4ad543109de3619f6f872b794cd2e06ca3d4283a84c3961139894e611155535865661a629b77aa3ce95c35e3c3a88f4fec34a81e4714e12ac4a6c7f310cb53bbe77156341a5a7606fa98785670ac4f422ae86fd903c912acf5ab96733f31efa3d4ac250a273503e9cab6ff930832fb9430d0b362bd5bca26d5c63a89aa74a7c222239e62b290a905e353a894650af247ab6faecc3a0669562b0dad09b4347618362710e56a15fc5696a25887208741b13832f9dee250daa663b61d7d0d4ecb8bd2b0aca77d4e0962bc704f93f93b0a9a1d56b2b9c1)
(br 190
(pk 3 5 0xc3a777c15274761)
(br 90
(pk 4 10 0x61f9134f508372876570bc7a995d)
(br 182
(pk 2 1 0x7907)
(br 166
(br 140
(pk 8 33 0x598c4854fa3a5e9ea6e90d4134faa125c3945043d53df4cbce53bf943409942251994362e73a3d58c55f6ec3d46b7dcf38c82a1ab5d4cd171d8495a9e972eb912957beca72a2e70772aa6fbd96ae078aaa55b5702d555931def6e417112a389540d8657df2074e44aa9d23bdb5162c4c2053a07a8587f508afa52f62e44c3e954be945fb394e4ca8112b9e7d23aee3c0ea8c89549d84dc0a3353dcefd7ec905876fb575f50b24941e51967e151ea3dc08970ea5e28d09a2625562192245c872fbc4f2be7723a9c55f9a78ec2648750c76842b830fe718b89557ab1e727ebaf2c38544093bccbed39428e4c9d9e713ca3cfc8891f2e5d18731cdf13a39b394271109c8f1328651822fecaaa1315b91e4febd83e8a345dfae289875e6a7b0e91d5ce779976f4a1cb88eff0a1c8ab8147c99b)
(pk 8 24 0x1b69b7a8f5656f9cc0783f93c946656294f4f023e7cca7c5c9d97738be2b5630e03e9ee7f28e5e849dc4e2ac57d415fd53a97dd1b72380f3a2f13a41035ecb72fb2fca657d5389cca315f4b74ca9c4e97bd73ace3c4ea3da303d4e53d1c7684d932d881a20bd4fab0d22f2e24e37d0aa20c289564d1e99470490a95944381e01f1718c7b9048775e23adcdf7f16e9c7a092b2f7e5ab9471e62a5e6adf79a9c6e07b265b8f44e8564596740a33bd930ea8bf5c8965a1591071ca740fc46fcbb89d8f31f7d3ce9e5ef3c903b3a0ebfa488f4211038f453dee52acac2b5b0ac0c4bfc868cb7a111eaebc80f07f324957b381c0f5d208469e5eaac8ef2115d204fe5b2896d7c5b8b8f47fa793895562ae5e74b6bb0a01c8e77ce57))
(pk 6 21 0x2a8981ec3aac34492587ca40a397ce6371ccae04a38bc0b9d738fe122253a0ea139a65ceaba71e813268bc609f23b5d)))))))))
(br 90
(br 121
(pk 7 35 0x4eee297f8270c9f57d5edd5968f5db046391c924bd6f4cdf68ba74632f7f720d8113adefc8f43fdc938ebce0fa53c7b0c9bbd24846cc9b5efa9b8ac0df9f28221f4ea7d7a9d57bd26594e5c0ed738cbd834c892ffa2a785634d5af)
(br 112
(br 146
(pk 8 25 0x61dd48dc761d08406ff121388857b785b072a4abf86f433e0304548681c25e373d3ee4114291ef4623f9e93b3e29fd891db3f238a786cb13b9c4f844e41bfc7fd893ea452ee3d189a304a7d6238fbab67727f1badea11eb9f28e329738f4bebd3f8dad2842ba926c4bd95d4e5b3d385a56bfc4e0d8c57b2f69cd27f1e8ff11f24aac59437125f06dcea79739e29c78e868badcf8314e59a562110d7a875ab8e75b852dc7abd23a5de7040ee5ab7b95897d42ff6ce61b9cae16cb8eab75e95b4e311eb05c52132b)
(pk 9 26 0x3a465bdaf57d29eb7793f8397a1984a7c05c0e8bba6fa59ccf16a749f7194c180e97874df4e3071323824a79d4bd47429f73e9d6464bc874ee0f89f27ef5969753bc9c60c8ea7e08bdaf59e060e037fb92ec9b364fe753fd8230418c53af32ae5d23a41dc578f5542700907d70bc0eb1bb3fb90aa0c74e9c55f53fd712af59f29830e91d3f176cf05c0f92f2beb05ca544e4fc5a853fc1f4ea7c3a7744da40b8ea7f919bd41f679c7c812ee269f5ceb136819644e2b94ef112a5f09e2cb08f76cf27cc57ab1369ea2769255c50bc273716ed5d171eaf671c1c9f34c28d25ce41a720cb393f33c855f49f94c9338b8a5f4b497a70194651d3e17dd82b8ea35f667ba4197d0f80e554bc8ea09856269dad3edc4bd0a4261f658363d23a9e61c720f9c53b4930841fe2cb75d637d1a41f75d4bc4bcdc2f2991ccf2deec0f3b875497d7942872857f56dec0bc960bc65f53ccf4e91c3742baba4443b40f8d521d0393aea7f2b))
(pk 9 29 0x5d3cc47a48e31cea2ba541217b2b2ce2c784f893b98f241b85ef33510889b2c8b2ceef2e4f6e5c754fc29f4ebc494f88a54ebf95d53dd2d9d2ecb0609a2655f472d4572387c0bc4af6ca5b9a5af50bfce93fd491f32644acbb2754ea79da71b93ab9fcaea7ce730e5988df7a5e3822ad8b867819baad84c0b93a977325a9fe2b97b5d53d3e9729369c6bb12657f166d654999b2dce7a65334b83e7192f248e7f9499f4206c0aad9dd81b6a5f664c8de8eb425f5c63519e1bba494facdcf3a9fee92dd744b2c68a4ca35bd8d75c574a81b124911509fd36821d96dea0f836123a86fb657c4bd99649252a3a38fbdb6af33902e1f29fc83aca72f2ebac4c7037af0ae37a2656788f9d22fbabba474a737fb63ab8f9edcfb2c13b8fb6ee7b6626585e933a43ee793a0d9e69e0f8ec5b98869d49572cf2e924f2a62fe51d1899e01307c9373cc8f114f2ce7b8a7c6292bd927fbaf074ed7958a54e49335748329c49750fa729733d740fa934f15a885de88f850efaeff11f28e51b33ee78c5c605c8f3a9e59e163b21a31cb71ff75c4e271bfa1471df467f483e38e7c722f36456241ca7088e9116a975d869fe179c68fc1)))
(br 60
(br 134
(pk 5 21 0x2ef8ac425b39b25bb7c340f2bd4571b85e5311ebd737198aa12506dfa07)
(br 210
(pk 8 31 0x3990caf7db9a1250e1dc5f620973ceacaa582f4652f2ca5849fe6e74a983895bd091467237e2fb27f0ca979c436b37780ee20baf52baf38c9a827b733c2ae684acdab0de2532afdb12e456626fb6e78abf2eb8488765bce96df3994cea2d7d83bbc077233f0c80e1b47b5fea296b17493f055349ecb7cca6bbb9b4f6cddaf297c566ef38de66782e7b720c90173fde5e65e8137db059161906ca6f6fd40f7dbb555af6ce4fd251f8ca43134dc95b39c9d5e65bb2c065dc079269298f6a1369c6f6ccf20b1473520647)
(pk 9 38 0x17a0e147243727e961b4cb7c922a588df28f30777632628b16bd9517393fc1dc52c44bbc53ef58c8a3e94cd32df252db6752d7695779cb8149650d3bb4aa52aa433166ab4cf209481a26471edc1b148ec9fc6e2b2dc24341b6ce4fc952a24d3e9240d1c1b2a2912633b38deeecd424916e6e0e73e27171b042569627eeeb33492b89e59eef486471b8194a260ef4d2977caf2498ae4bb2f137dc716e940c6e6559e58f6dc7299448abcb66e32cc06cb9a379519ebe9cdc96679127c6694beb8972dc09cc59d5ad8e6e7d471be99eea5e8919b131bf2ecb13b9cfecaa99e5ee553b738a2b9fe37ab4ea8e26e5c111d4c533e924bd15e696e120f363a40e757915dde4ac10933dc49fa7d24c6e0690dec80e3bddc24cf629ea071a6f9c5de82d706e3aebcb69977b2a849492ff1241c2a714760aa629a5917b6bb1ecb647659a77569049ad72cdc6299de59cfa8a4836a5eac18f02ba527d25a58d7fb72c5fe77051ba41c48d762acdde03e45eaad2cf894bdb167c59ec6521966822971b05420647fd)))
(br 86
(br 140
(pk 6 32 0x37297f82e1e529a84949c5f50ef114684d9344de647655449ac259ecd9b57513d58107a0be1df6d544aa28c8e89b268cdeda8c866284138f42cd1ff24d9c1a8e629c87c9ae37eb7cd7)
(br 190
(pk 6 23 0x1c5ae1252678eaea82d704d3bcbdb726a1befa133f92ecf29a7c9fba1beaa4f92a9c60bb3024e57db362a8877f144c3e7b71e73)
(br 50
(pk 7 22 0x4a23e53c895fe652f69b4a2bd9a04c72d9d7a9b32c6895df24b7a5868b5244a170ae8ea72dd2a0d3b06ceacabd50bff1016263c38bfd25c96e6a03ca7f50b7d4c52f8bd5cc92e2e307524e37abf75e07)
(pk 9 31 0x7b64d52c629adeb5ed9d3e8425de9b9dd1e6901ff6483e15d9e3db83acdb5f554f8de8f1d75e0f96c7b120241d3247dbf246ed9ceeff7aae806c1d3e9105c4e2b2983e7f8ecb6956ce24839fe7b75e94c4935e49fb5ca5bcaf497d49526b5c9b075e827677247c6e268399f741ecc9076a2adfe923449b9e4a5e95cd72f11cf9b52209fde49106c6f2d9b631d1355899b5ca33678cc28e131b7363ccd0d5f4575e83e9f0b91f749b29e0ee57cb4606973f91f79cda7d12776bd94a7c2734f647f1a1db8a253f94d96d7aebcc13952e75679366ba90f57255a7eb78f4ebe57d0d1612cbecdadea5eff1feee33eedec326717d4a41b4ccaece09d9e5709b73e4e29def44acad7896385ab1cd7895e80cd6f1bfeca7b3cc3df4ead79b1af566a2550e80c963c8f530df7c36484a6bc919ea69b5d6bc358a1ff34e5ea2b8ed7d6f8693f04a6c950993fc133565136253e91f6bdbe3715d1e6db297d20a4306c2e9f350d92ba77d543ac7ae85d9802556bd15e6e4bbcc4322551b8191dae1d0386edf15dc099ed7a09edfab8c3d59eca1261f5fc4a50a28cff4d73))))
(br 178
(pk 7 23 0x4b8ea8228d4f15a6863c933c1f00fe0a492aff4a4124c951fc488924ae356d048237a6e26c7b5ca63a104cf4d496bb8c13aa328bb227526c90329b9c3b76a3aad3fd19e526dd018472a9e7526e5c1f6ce9d2978cae8aead26e096e65993cb26c393de8b7796a29736ba56305aa334a3abd9e220b6773c7b3aa3e493fc94e29dd5acb65df268d)
(br 202
(br 101
(pk 7 26 0x1344f4b57e29d3a436ca84daa82c79f482ce94aa59c7daa838123707fb72746786e49d2c52977862836ef39a7417218e603f17e96c0ca4cf490435338b8c1df34a6f6c2789cc0d24c5c643d6cc361550d0aa584a74beaf8ad4f2903043204e536e9c473e942b2b5557029d4906d054bd131ceb477a3ec1)
(br 111
(pk 6 28 0x559d64a969acb297c41cd78ddc7f4959d2d9272233f0c9edd8cacce352f328ae37d9c06c1d4bdc8cf733a6ebbc71d7a094b055a35de67199e3dbdb632ad6094904b6c52cd1f03)
(br 103
(pk 5 19 0x35dd729b5ce9529918a4364437a592a7582cb15ef49b7afe936ea52cf60915dc6cadf)
(br 78
(pk 9 34 0xe9e2750aa8667a14a4a6414ebf54b0d77713eb60887f89c616ba81fad39651aea4e9d7b98bd2f41f1161923e3d9056650e0aa13d5a9e39ebc16bad2f894f91c6fb2452f89d50261558b5e4126dd275a7a750ae796eca71a65fe39ce46e9733cb6efbe4d94bdc97a73748e7c4448f8361cc45bf8c8ee72e31cefa0625a74efb9ebc733d847dcee8e70a19e727fa7de594a65bb9bd91c4a7fa6da7c829d56b2b9e9535e723988bcef5e385e923d9c4eeda49b106e43055195cd489049c5136a4eae656091cef8aecad7a5233711ae50ee96bb5ef6daa981bd2dd0acb290bd4b08a3e8a425ed8454b3895cb6ee1557813885559928d7df3894313253e81df152ef52a5b85e0aa9f494e342d8822a59cc2f2dd96d55be9f494e3c666cf552fba04a14e359cda3e3d5c73a4e9b94b65419a5f4becd93765e4133d8a7a8f53b679dc9d0fb29e4ea0febc0f83c6fb3d569d489fe55b0f34fd0b268916046f3dbc13103c099ea5cd867a6f88dc16e4ab71f3db08cd09b2ccfe32f0db7d3410d3691921ae1b33dc4320869b0576b8551fe9ba5934483ec33aa94b3b926ac24cf5307)
(pk 7 21 0x4ccd1b8ad7d71bd594a67153efd71019efab4dca1c12749c7cca1f37047d4ee2bb2ca77a4d30f2615ae5f4e7cb826533fdb388ae37a5899bd09b1197bed54a6f54fac115ceacab15d4a3aebe6c52c5715bc736ac765b237a4b8c86e52a58ace2b5e7b)))))
(br 210
(br 204
(pk 6 22 0xe2e67cff3a83e7a8899e25552f0d6f822e63981dae520628c35d76e48920ec53d505134791f)
(br 78
(br 146
(pk 7 21 0xf6e96ff4a499753948dccb3e3fdaf4f8ae209876ee041c52d2af40f35b3b0e3fcbf6638c9f116fb284bdea9503dbeea3d94891c568c22cb645323161ca7b338c8f94a7da868c08e39ae62cc26494cb37f8ace62ba64133edf0d41055568a4253e9a44d132eb3c1)
(pk 9 33 0x4f9fe01dedcfbec16f19b6a2725f4bbcb7cea0f813f983e720e7567824f62b38d661b3a444e9527106d93b74294bf0e357496e08a081ee63032a0337a71a5e719d3b39c587ba713a9072b7c340d73dbea5ececa41297b6bb60aa535145ce3e7f0ae15e6c26426fff51813283fc44fe7d1ff2c3fb0284c0f7685e7f8c0b5c1554495032a63aa7d47db07328ea8507920d187e26b9fc4e21d21994d73cf8b2ab09987f2797faecd6fa4e083a1109f111d4d6a679ae1ad79493f6fa4d98e327c9fbbc42bcb9fe753887ca6b30550bf82756a35628257a71a51c684ccf749fe7551055079ed8495859ecfc4e2b2d3e8f6953a81ef6daf1adf49c66acf206c0aebfc52ea2c34f966e333c519f27f9260f9d4a75615e19f510265c382d44ff29bec1b1d2b5c8a7be632e65292f6e01f2b7d2a4fe59b562f324bab0ead791aebbd203b983e7f9ed925ae73719a116ceb31ed99e850759a4e1938b8d4bd827106f1929c89342551438eecfab299cb5503c6af910326ae72a612f235e6c91c99e1b26bf82c27d783935c60ed99edc9b8c844a3269cd1f))
(pk 7 23 0x94f8952669dc8b8f4da9b2e3ff46479ee3cff1ec93a33aeee271b8f421e569624bab5711ff74bbd22ea52b268843e0882c7a5f15a489d747677795395c712bf31fe351fe0cc8cd8f16822820fa7cc8e09b2e2e468da8d6e9757f291e533144fc788a4ba5ae3adf0d)))
(br 78
(br 146
(pk 7 26 0xff51115394a68dc571fe0e4aeaa2150de6b7cd47f9d857b14c89532eb9ce517b9a7156fbd2f5a4a5b38ea823fecc3ab51192074560b3afe94acc22159ec483a0ebfddc757e8d01cff4d7303a4a25526bc1d4c35666a720ab3e253a905ea3da553e71f298dc605cc14697ca736ab30d7187fa9ad24aac4ee7619a5326a2b53ade3d35eebcf97d2a15f9c1)
(br 106
(pk 8 29 0x15f8bc83e6049f50a078734fdaf4fc5aeed8ac4e8550f0e5338a8fa769dc3b17a540fb5cc43f6c3b35c1f560d8cf03c9fbedc4432e8c9ae0fc27d233c17a96d5537ed9aea1f0203ce33352cc73a5fe2afa4a31ae078aaa4fc40bcc2bb263b1ae2f1463742e1c3b44c2756f6c61d2207f027b66b855213a59ccd09f0ddd29f0c81bca7f8aaa28cd7c882baf547db6aafb75d9628c0cdeda98e953f22966eb1710ebfc272f4c76fb9ffa0bce356ebb2d3f0adae2ac5778e087edb55146fb29b7dd73b90a6ee2cb9b07a55df44fed97d9b7db8bae533fc51b7f28d5d284d36cb7eaf5c457911b22b53a2ef1daf2dc19922be8a7facb3fc1d4a1a7758995b5c5be4bb50ae21dc45627a5b8a06ca2718cd37ed9c7df60b0c728dc8e59e1fa5bbef2bd716bc3aca851589051b5e6c9)
(br 186
(pk 8 23 0x952b84815bd6aaac1063e697342ba3c494a43b7912238765546f0478d5a68365f4bde74fe52434fcb130f35282c734d354a9c610ce7c1e902d8a39da821966859f53c24b608d2c564aa2c15304dd2d96688fc5d8657d06f8929c50e98a525372398a7cdaaf8acd82ff157d3be143cae93f9fecb27fc45af6cc51bce9fd1aada9ef339291a047882c7a178dc1b0d52dbea25b3929929c6cf1a9cc94354b293150a9fad)
(pk 9 33 0x73de6c6462992dc5bf489ae960beddaead49364bea963271f58b5e302ca246d11bd1d7f4bd8fa269afc426965ecfa531d224a6768452a8b949ddcf6596eca1d30271bc89f54ce3876b921c7d057874d3b30e2f1edf13abcb0e6053ed2c5db61e146bd68dee614fc1428882224dc74847896ebe8913b984f94da522d94f879a7101e95c13089b4a7c8d7845cd0960938f190bd660d994e2e66d0bdc7c1547308a0824dcca2fbd25bf1346252e3738c1b426d4e926627798daeea1994ddedcd05538a65d7a2e2fb529c1075351f45745c1546f4266197d2e750556bc29826ff2684b04cee5b799a9584ff111619c68b8ac24e65f5d52e679fe35e5696138e656a7ea17a5ecdcd493d9633d28b82ab897a17a96d4ff16f5a534a0ae6b844dad1891b8d777296e31ae94a6ad62895e2652fbd267b5293a5c685797e96e0444b99c6962b3fc51ab4f61aeeae933daf26b8c13e46bad937cce9376326a3def9c44d45f04e3d2753fd6638dafb386bc5fa8552c2f2dce339cabdb14f516f89fd59e3983ca451ab49fa48d))))
(br 111
(pk 0 0 0x0)
(br 134
(pk 1 0 0x191)
(br 88
(pk 6 18 0xabf5619d574bbd2129492223fcae3537045049ad74d91e6bb90df7c135ae2246ec173b226783ed7905aabcd9672df2547ba457bd)
(br 50
(pk 7 24 0xe279f49fe92098f56b044aae8e9b5639e5aa3c22f3711d466d55cf569262412c538fab2de3d2c426958f64456570756e9901b882224568271874ece8fa750583ed7b50938d2e72413fc9fe52e822d51e4fd87208d7281e726783b24ca4bd933fca5cd4c9c62b569b83a6eb53d57654224d61de4eb1e3a797172ad25cff3979a9e9f35298c752f466c89c69b24cf4adf)
(pk 9 29 0x35e0782f26d8adc4744263b242bd551980eea433142bdeb2c53cf91eea89b46678f5320fa9e3db057d0f37af3e3343a8e9cc914d8a07ddcbad444426925bbcb0e9f47fdd27f04c19a90dea89b88e9a83e679490a6a4d14e3c95f55d2908e08ff9356943d93152bd575c60612372dce2b26064741b2954f64d21144ca4a6d5412c54663d696e303a9424e31db9d0a67b0c83e114fc7b18fd208d69e627e3c4b9e3114641a3327dc96e0ecc8f6c749c1d2b486629c682df1d25f43ef275f88af367b2b32f3f97bea8fa5320909bc97a2988d6a910cad71f26dc564432cef6daaaa9c75e05ea28ca52f1e3ae73f4b46df659dc0f4290ab73671f7029334ad3fdcb5c74b8ac45729bd6f4e326ca4a6ee35ca6245f0d921a5031e7742277496a4d4fc036a629ecdf4138b9ca53c6bd2d79c7ca6c11bc573fd1e2b1820e555a3f66483b82534ba9ef307ce594d5e399e5271f56ba52982e324b141d8980d047fb5dbf91)))))))))))))))
(br 120
(br 158
(pk 9 27 0x3097e34cfca0539bac02ed436cc0a338326f7cb3179d6bb4a2ceb4e6051b928320aa7e1d958732b1d32ab4b3e24a2d12adbf8c23a37838a41a1d3b67e2d2fa9c1dbff902f930321d95aa32ece8140e4fe68b61a2ba250c76179ccdb6502a55354e07298f1d72b5ec0cbe8b94bc99f245997f3b841ab38f1e4abc786b2d7e0cc2b333b7c1041e11d176944a672b0a337ebb4d18e6daa342692ad0d6f9fc97acbb0b835762cef69f3ec869fdcf14b67bb8f30df95bbe5daef12e9173fd985c43dc4ce61eb3783a3f95868386c53e503b746f4db0987ac552a05399263d45bed20d067a30d36b282f527b2696cf7650e4dccd864126dda732ae0526ced27e05e2353382b5da9e8b61d36e8e83bd6373ac561bbe014a586f28cc955a9a0dc7b260cdd6e21d060f637dd06cba0f0df932ed974194d030d510712495d26c1d4e05399d71cf7906cae68e9c42f3a8ac3ad5528712039a365bc81c14263cb3074b)
(br 166
(br 186
(pk 8 24 0x2cca7b0e343bce6c8764206fc81ce6a7a49889541d0860d1518a0d85cf34b48b222b3c85e244d95ec31f27f9e5fc4a5766037d9c469fcece653e9639e342f0437d9dcd40f7c3fd2c1f0c9864e2771b8f7ced236491050213148833e521e8b4fa9e4adf7e8740ca456fb1eecc4848ddbf4ef0e835c729674431d835a44efb028420e18b66253aa5b697ee77eb540c0afb6470405297a4419)
(br 94
(pk 8 22 0x4eea83612a78d631512d31407c28a1cdb429193b826c334525d6950aaec1b253587662aed09a4320d82648b4c411836626abb29f54882462ebc7d2fc09925f9711baf870f29f1ed7f3aa1cc70a79d8561d25fafe1498ad84a2870771399ae44d59f47d0914989258a3d9fb8733f5b53cac95364d4a4425a56d29e74662693f61ec793054833650ab352d626229eb2c5fc9f41cd4956a957296ce94e78b41b4fb89a81b4a56458b54bc910312128bd66e78632a6a12a2c532a54be7f3fc3173f16a16866ccb99c6d5f85e6a064b67329050ce18c281ee78f67f158ec5999e26f5e7)
(pk 9 26 0x119689c079d792a3fb3592d2abd46d81cdb3bc62052d0d368dcd54f24696e7129fad2072fc7bacb13383c1ecd34b7b2038ceb2f146a5e48a9d132fa757e3da131dbd47e838f677905d6338c4cf0782b07f2244adf7398a2553988c7b5db885ce713f92fb05e145fea8ddeda96bb19c8f237144d0a6d7eaec8f6fb15bc86c02836513f33e096f260481be2717ea54886faae70374430483cb2f03fed1314cea141a4b7e05fabbe39c5bbe42b9c257e97ac1b86f1e976fa44be2fc580fe753c240d85dfafb06713ae2dc5c19bca5429c44836fd8239e124fca554fa9d7a9a52c78f5e37612897f8d4251f5766a8ddf1178f738ed82c3a49aa2d9d42bc8490985c1e4c05cfe315b49428b7f6e70338a7ec8acbcef44c0f4eaff29eafd3270a3747a269d23efd8a2ed6cee1a84c1b597b55c59f81badf65f739c64e19b3296ca0d9b4821793f3bce6df030281c27e671cc1dd60534807839d98a03fa9c56f26c14e8dc19)))
(br 152
(pk 8 28 0x2969d02b97b9c1a65c2df5f8cf662721726f2e219c548564c1ca586d3cf33e5da6dd702a7cc9839a449b380eea3f9484b7c95c4db53d3f0deda1bcc40ec8a7b383c277096aa3ace92789c5fc6def80cc4941b7e6db31935b7ecb2aaa5ea21aa31bc7f0736c190d9aa066d96cebdf52ca5c437ceafc94626d89acd4b53c17032c3204db486340af23131467297360d05c544e3b0256726149d3d86744c4e536579029b5ea0f036a7ad9a48ca5836f2152fc488d4f3ce1a22746718e0bbcbc66d8ecdff63d9019fc36cc0e4aa1a74d2fb091f784d24a065aa7f038f603cda98914086f051380b4bba1674b38a7448191bd3ec99a40a62b540ebf926d9760719c7b7a81584fff600a42c3a589df64126e4370252e1361c33ad8f6c99a4eaf52344c379de55)
(br 172
(pk 7 18 0x16b7c07dfb554b39ce8683576673141df501b541c53c1c1a0deb792d9cdf65216242b09ba1b76f0d14f0b1291034ceba1eefcdeff304c1df3b1957ec09ba6292279f1a4167344c4612fb5dad0ed885f61b)
(br 180
(br 155
(pk 8 30 0x1ad7eea06c64c51b9b6cca641296fb0e31cfecafd5db882e2edbf6736058380733b6720bf4a4bf9dc98148b8f05e14c3b7e0e1d6941e746d338da170d3aeece28b4b8323d76850a8682ea499b0fc9a4485613b177e243ac8a9e85ba11f380d7463a886c9a748f53f62df62f24cbcd68b59af6c88b7bafe8b4ee75f88e28e8965c8f0dfae8b23c1c188b8f134b2ec28c0d96140e31c0ae77daea3f08eb83294aaec462b52c2435941a672fd963d4fc1)
(pk 9 29 0x3d2c230e81dc2bb0741c946f8bdc476dce6c9065c369980f4b06afc4babc8ea410952ca45a628140c41cd43605532749f9ac820c8638c4fe070d028ce2d3649d4315bccf90ad20388d866c854f9ab2bf40abb0c986d3fc2065954c54d84d69e4fd04d2d4f21799486ffb73b08ea1b2db0e230b84886d4f7433a7cc8a7c940dedbf5aa81e63a9c88378e7f19cf649f0b8671d11b7c1d4b0a0cf5b8738d2cef6aa7433a143b701b751997a964a63b7cc37619e9e778eb754f9de61bb0c77f1888d22037853e171a8e80bc6633c873e83a98e1b35e3227e9d6292ec2239b05f7e18893eeed99beda1683786c4a076214efd7637125fcab9cd5d5842ef26ea37352fb2a84fe89424da77028321d7f5a452ff4bbbf03613ba9c56e78c6cc124ac2695bf294bcc7803211bbcade277dce80c368fa8cc0f36bf434254f19d768f6511aee095a42ef8a80705d84bb8f4a97c9db7cb855e5e652ba2753d82230b))
(pk 8 24 0x3ac4210284d46726071b71e6dc3b752f7d8eba8c848276e3096fb138ac17354ef6d91f65e6ca15fa8995bd6072fd026f037ac6f5fbed3a8f5b0de75d9a1576bf27c1c3ad8442fbf152efe6a060f1d70761158eda97aec42fd73bec742d5b04c78b3ad6d873cdfad7eb17e8ce8f5d875c40faa091bc6f4296d136eddcbcb5c43a970910bedcecb7f066ca07a5355170d1b8756fa5ba80b8854b0fa1d2df909998ea5e84df73e079b62d05e9e1b71722e6f3fdd))))))
(br 180
(br 102
(br 112
(pk 8 24 0x37c2e7fa666b29a7ccf46661c9a96628dfc2be8de6d0d37ca4be8329bcdfa5f53f11d8a37891199ef6eec5d8937f261af1c6f61071494e741764d3e0623d3ac46267bceed7d03ded8747505c8d346304ddac5ce530eb697a8ccbeddbccee93133755e93734c69f33c3a0ea581d0733e74dc6d73a5c524dcd5beecea112fae294fa33ed9e238d2faee5311dac471d7b6634ef1184db76df3a98c629711d9ef6d3bd6c1)
(br 140
(pk 6 22 0x6556a11076e9138c0c9b6b17394933031b1efb713fbb12a8233678bd662891ba4d8fe68098fa594bacdaa78ac35fe35107466d1baf40f5bd7d53d363a9f)
(br 119
(pk 8 28 0x5bd362d12dd8ec9e425b79fc371d5f5faa745c4be487927d73518c79d73af16beaea6a2e7f35a9dcf4fbf44421bd075d2736718def576d5e23530231071a8445af315467d3c58e8753926bd2ecc667a2a85eeb81cdd2eda3c74a347dd9a6dfea6415883687159b71b9d705928ac1dfb1e01dd4c6a193f8ad26fb753a9e9f2edcf2998976da47a68552ec0f744fc6937e60393f4d81ecf19e0b6a68c449b1f89)
(br 105
(br 185
(pk 6 16 0xdcbb3a4fa9e0e03c782e6fbfc9d2d1490f47a666ad9c2b34c6fe2e5f4cccf2cbe9ea77597b8416bb6fb26517f8329f86f3)
(br 163
(pk 4 6 0x274fe9aad4860b9f6bedd)
(br 176
(pk 4 10 0xeafd03c591f2fc7ee21d53a9ebd)
(br 217
(pk 8 35 0xbb75fb2db8a8ab4161106085d65cfe03e145d4e2b01e9e5dde91eda03521f92fd66a5ea87188bd97df02517c59d545154da2b2878f1d65da1dfaeb538db7adf2918df8bf632872e9b0e8b7f6038f37309451ca1c7ece4797e0e01d1eead9d175bc8f6307e2aa68cac37499b54feb97662478a82589443c1a2ca54f18af46294b19a8d0b2fa376d27da746e1a0b1bc97c981ecf0563a99812d761a6782ea2fb47dd11f162121e266ebf62b45d742b0d036fb1a9c7fd3c05c7ad975a407678cf4781cc48c4114e2399f5dc5fa4cf5524453887d9e4eecbb525eacdc4c553bf4a5aa937be9d03c86ba6a03da434cd8fc48d101de28ecd)
(pk 8 26 0x17e30fe781bfdfa3745cc71e31debccd4ba07df3f934c634df10c58ac5e62bad1735717e949b2bd4d79dd8ba9a4231c79886321a72cdd47d93aa693a75c13fb0457e9aa73fbecea6a3a4e8eb1e9abae29b45d4e315bc9d2763d8c6f9988b51217da674f08ee22aa231538c703aeb3ca723b88c75d88ebb213f9b60b8ad1ead01c5a6bec4775971bf74a782d9e31c239a3fcba6cead203bf566157d9fe9a410b7aa9d45a534260bc640b4983a4fcff38df6fd1062e75058fb17cd3f666239c63135290657a4d1bbed7aa1bf4ae3cbb48673e3d3303b680f2660e479718cff5980e47ba91616ad538ad34ef716f8c46f6cfe2921a38ff04b7d80f2f3a3f63c0f84235faecc64d07628213aa5d1d3a04b4cdbe7fb486f0396cea77a759f93)))))
(pk 7 17 0x698cddf66b33cea970defc0c941294a39c641e2f29b1fe226fe10bcd4541f98af6c17287e686cff1d2e4b85de4237f9673a2a2f6758c78faaf2639d53ebf5f7ac1acfce8397ebb7933d3abaa673de40c93612902b6622756aac4096998b5fa078f)))))
(br 96
(br 140
(pk 7 27 0x18a5d1fae531ba66950bc0619a9cd65277510eaf4d5fb1ec314b23d647af50a99bf40c68a2ff0945c1b11a9c6247cd11d8b7675874ac29bfc3b842db081e9d13a6d1c61f3eb1dd48362373ef9949b06e6b08451e6abd0fd6207745ba785a9ac3aa619f)
(br 105
(br 163
(pk 5 11 0xd19eb69dc986ca5431180e620edf5360dbab3)
(br 111
(pk 7 24 0xef9a99b9e067766d518f5688fad9abf5d621f849b744fc8f87eba9d75a38eacf058ea47ecc0dae91e9e5d91f47bfc55d94943f3523a335dacc8c4afd5ea912afadf7e8ddcf5e949fbaa88dd607353ab145de8cc5295e91f350fd6603ee99f0a61f3)
(br 93
(pk 7 16 0x11f072151c979b5688de57d06c61a503b191eff53c1283c53fd98f0bd155fa6a372751dd44a18e5ba73c079b79948e347d66ba475db68abb9e58e948fa2d86f31b9b54f5b17b366a9a5b4e9eca43eb)
(pk 9 31 0x39e972392e23958399e7d90fd93058de086ad01c8d7d47988b1cc4958cb4314786605ec6978b1b93a3151dfabe8551e0de182f0601e77a74c6c325d9e949ac5b31639885e9b7eb9e4703a711c47c3ab1ced6ab1e55cc575bcd4ec333d6c15b1e1309e6692888316045299ab63c6f066679c6bb14c1cbebf67081a2c165dd9e5061a88dec7473114cc6c30726f0862c5023e622b5e99e62b0277b1ad8c081d0f59bcf7c5986e62c774beb29b6f2855118e01b025bf2a153af2b6d9c069d97758dc51c3bee20725c21077e96c1139f963cb7f8a302fee2b1cb4f15485dc7b02b3712911bc54723d2f86ba479872e6f96aea748ff1446f2fd710395bfcc2bac30ad3c23d8116f8a10c2818dcd1cccc9a3c0f23aec6f2e58e1992e03c7e188e0bd771f664863020e464ba759e2ddf5d461115d275848fbe2dfeb88560e4ecb83783a5c67ba854c263df2c7477e87eb353ca786de611c30ea0e1fbf4625b31a6c791e2153306d6e2de49f99e9707f3ababb03e56d))))
(pk 9 28 0x6192ecd73cba34db88e56fd004f540e27cc6626e0627435ce629daebab48e1f8749615098b4eba6f2b6797068dcc54100e47dcf3bbcdd75d73ab4a662b0ed9c8e1f9bb2b68c61b8437486d42203c01e5d63a69815996c34626b17b9d5a1433365a5b4e86b7d1c476311d37b381d474101e7c9bcb0afd317ac7f4e84437893a0380f2e16d2f23989d4fe4db580e56be93ac70bd6588d7153c4ba515277c83a075edc4343f0aa9f844df587ead5ecb6b33f8692cf936a41d70f59c6b1cef486f2770ff7cb30fca7aa069bdd0310ac3c29d1125d84ea41714e8ee6c838953a3aba52058d794f87f96f4c2238916788cc69f3bcff05a6cf5948c4f64d4ef08818bdaaa741543798c1e149d1f85b853ff2601e1567be03af5661f81ac4d4dcb34edd30a5c3f6cebd3518ea8378392948d11f898e2ede487d9b0d2a52b1612f794371a998b4d40f1e2d92ac586df089be47a6e51a970bc9baa3a8380737f58a6c2523a318778f1d4b8ddbe3799ed5bd0363ecc1123cff96e97a066b1bc950a0794d21b0adead5d47c1fae8769e6186cf8bbaa9f4bb0948441141e21b)))
(br 90
(br 111
(pk 8 31 0xd735d9e25aa7142f18db20981373de3994c51715995ac4bf19501ef976a418b3cdc679af2c6bf319ed421e24ce01d8d936a9aa71c67b37e94f597a120933a2e2b3594bf4e335c7b39342586ae2fd78ebeb79b2370915afa8f6fb48f3e2473db06c2e379aa3383c8f81e9e2f59e161f88b12eb03b54566c8bdd9f12cf7c850fda438f66878cf179d6070bcd7bd2cc671460dbed3352f4264fa6f4781c3f9d23d3a16ea0fd6699824715aed2eb03b554415e232e5535b9d9103a1e1599c17e5bfc7f9a8481e086b9682fca4cede328934ba8a5d6673674a9393b82254374f9f)
(br 93
(pk 9 34 0x2d3281d1f4850e9bda35db265a7721e0ab913af1544bce36b20bf4718fc673f42ff5b3dae3532f5ede5bcfebdd39e3831ae6be27175c671881ce2ca8be6e351275c8ead2085e1d7e897a1338da33aeec671ba3dc66c0ccad866c80c764fe6b5d9941cbb4101cdccb1e3f8dc0c48670968c6ee2bb9b0ffd675891b95885eb27e2b4a836031210ddb88dd7d03b5d8cb32996d360863391c6b4d96c8f765e8961e9e27425e0f67b26e5e0b9221d0fdfac34ab9c56ad7961d751e110b0d7bdbdb25c30f10bfa865f4eaf7d6f6ce70634f15f5877a3f88825a8eb2d2fabea781b59763f2cd7d71f1a81e501e12fd915ab4c625ed18137ab333845c66ccb1e759ae6e14aa3ae784839ce076516a9e59dbc2216ea1aebecaae86f03bb711ae0e7e8919cb303e504cd9c5051eff17d22ca485adcf06d4f1ba3d746b0611c1)
(br 106
(pk 5 14 0x24ea7fa7cd73fafac98c703c1b0bcc330f7dac121d635d)
(br 84
(pk 9 28 0x4fa13ef17f6a85586bea143af34d83a0c6e5e8fc1605bb88a5ce36f97d1c43f6c8cf5f1c7dd4f22a3a85afad46aee178e33bf5c970fc0d3e631252dfca29bfcc9855e4759753d74c617a54a5ed82419fe376fdd93e716a08baa5c2f53c6be39c6956fb58238242a1442521b79b9ce729beb0c8de2d9485cbe84331c31e9e5eca44a97b26c161c2a47214128b6a9ad940dc29e70c80d48251cc704cb94f153d9037facf32afaff23eb287edf5eb9de66a3709bb30e1d3386af319f543b3a0e8ce6b0904ce9220dafa06bb2973b1f58b6c3426bd855ce23eb3d7b1bc5a1d2d8ce1b158bdafb3ff63584330ce1cfbad119cfe4cbee0981759c6ba5e3583c8511986eec0ddf4d6ea1bef842776bd0b9ae9e0b5f77d42b26ff26c67c7d4719303184b34b04cd67f088752a274733d09b0dce0d81ebeb1a75ae35bc94a7d4ccee06dd4c6338ace37ea5d76698f)
(pk 8 24 0x7dbfcd43f2167cea519fe2d7d9d5ceb6f6ef616b5ca32a27b74bc4735cb83fbe8bb5b84c6552d45c4ee723e6abd426be816eb5a5f4852d426279f067ad3ff26c082a0f08e238fc675bc10c72662d5f4bb3783b2ec0b286c0d75b474ba7e14a3233821b8f890c4825ff1e1d416c996d45be9f7175bc9dc5b3b8752aff35cd267a15819d388d732647e151996706dc576c086784c10cbd098f1b9360d7d630ea069f35bcb5d2a0d82c1f8937c240daa03312060b791bde822d7d64eaec1b61f04093bb5dc70dc6b897192fe613ece91ef47431d77c4096b8453a0d82d82853382b951d77c62719adf6e27768d6f3654f71f0c18b7f8ace33b9ac2f2906c026638fc35d)))))
(br 84
(br 122
(pk 9 35 0x953dff89d5ed85e5342a7ce294b541738f81e04b566828ec543090d541f0ad567a2f2e09e794a9e6aa12c626c2663126da3a9f268ccbcdb1bc17e3d604f1d1855cbb974a2a076ed2ec9bfcef1b5c61b6f7f4851d6132f58d3e291ff219769fbcc9ba34ba6ecbcbd61885e6974ccff078a5c677bf4ac7b63fa5faef497bb02f4f295dd8a9ea76ef26cbf5cf0bc3a956aabdb38cee524131269d53f3acea52a78c662b38eb38fc7d0924cc64fd4cbb9f1e48c13a33aa5c172b2edde715682e531377695fed705633cab9b32ea32f2533558e745ef1a580ccf1cc6cfeb79139d6249f746a5b51ce94a69f18af6e8d94265212c393f1396738daad1a7cff3b9aa5d754bc13ac951d111c5aac4b1d9e998d43308929da5bddc2f38b684963e5b9e272ed7af6c22cb429df4616b8c3a29d7b34976793436ad714ebe3e6ca861085d7c315235f20929bfc1dba35634fe51dabd1fab38c705f8b54e39316771f298b3e53269f8bdb2f9f3bc1dc161aea74e26ffb0c883d8c967eb4cd4b4f9a8629fc127d3533f2935ae15b2a7e38eecef3fc129a71f03c467f9a9c57b69f5aabd4a644d674137468ff13f4ba2e0b3ab5508898f)
(br 146
(pk 7 25 0x7f8325298ebb04117fc5bc9aca18eb833bcc57952c4a500daddc0b18c5c06625d54e5d825295896f4d23a3ee96630d256a03d578e6def42563af6f25f3155a69589de0e9d5ab9e2b189dd76e768de3a5c34a4dc124bfa0662d9b)
(br 202
(pk 9 30 0x8e69b44b88dd4bce3ecf243fb9b17a90fadbe8fb192ce75ce935faef38b55f5744deb11f8a97b192ce6a535997b22375dbb26d0a08d2dd46f846d752f9b03d8cbed912ce77b88240ca5956284d0aa5eebbb5d52c5a75ce92fa37f97d7192ebd4acd9ff218dcd2416320a39b35c0d0983c9bfd38c67bbc5b6b063f59046e7191eecd4951c5472eddec640dd6d9cd4e3e11e272f59d7447b111e74334f8e2eb679674eae8568b9fb4f03d9669c67789b754d7915a96d9cd2a7bdb588dc1671dd847c65a86bfdcf9d6ff358d77e9fe0dbecef38f7d260317b3e476196bb28dd0ab32f52f63271f26c0f9a59ccaef2edc64dd2c35e5df6f277bf54b38d4f6b26ce9a937741b3111c8234297b5c855f41e7153e855fad1b7ce33bd4b1d4cf4fa96266d218efbb2ce6a24587c5743447e773b70719b6b82de46edf355dbd8554b0eb778635d6cf28f8d71a23f3a1ae6ff50a4db8c1b209807a14ed73cd2ebab42a4a719dc930306f7cef64420ac54320cdbed9caba96cede6c4133b94c6ec64e3bb25f89aa7574778d7b23ac19ace31b84af4d40af5882659c0f427349bfd0d11a75741b1f85f5ded74d1186bf41b4869d3523ebac5)
(pk 9 33 0xe374ee04dd3140c743137609260c6ee51c61d9716d1f2577c06067c4a5ed81eca34c650422326427f821ade34cbb0e7516767b898c3a71f4ef5835e40a332e0f85123e3a6734f1e7cc9c5c1bed8d6ea42b8f8d41e4d059c7f2a862c64fa4c4d9706ccf3aadf919d1af9162239d2b1c7dfc9759face275837f8e39543f31836149f9de3ca45828ba7cfea78ae69dc9506c1331584326e0669da59824ff592fc493428e90a4a2b5e9fe3718b7cc527ec152e330352bc496e836fa1bb8c23aa52c0f0eae9d4c54cde53ebe9770e0d9dffa3199e078c667b15ae5d9431d7e8569724c175bb63ff76e251571d6b5bcea5db3c47db2257eb6e65636f87e0604939a0b64ccf68e754b0fdfabecbea83a9d60b14cb741e3eab536b052a33e96d1cea9dbb0e8fa12c8a157d46677b7cc5299c6eb2976edfa5db5cc6430549a42a683cc642b5b8849d776b2f5d32c868e6571bf422035dd2c12f0bd77a90d740cff6fa97aa75e08469ad79b16711f5db195de26a8d0de1b3bce26ea5e07b0c1d53b0e47c227784ae9ff3a6a8fc12e3319df119a3a99ab822527e77bc81edf60b0e6cd765fb))))
(pk 9 41 0x64c745550552db22c6412670b7db7d99f3a4fc8f8de85349c69b5f41d2db191e3799e1b02eb47f85dbe68d363f04b6e0cee3f1c5e89410a626ec37f11d707d560582ba3732833a99f1058c9b778e47de631c23c48e94ceb04175d9a03a96ea29075aa96e289a499498dcf12232f34fa6ca7cdac646ea58fccf0be0e0b36b050a0ba6d8c9b778e7187e37a9e4152dac6515a56449336b2c6e857f93a6bc47f8de546aa0e0dea9cf0499d36a59fe4db582ccf2131fb226d4a82ed55b01f7c12ba8f0fc6738eec52e3cd64ae2693141637a6c1dd504bf82edf0fd0ac164446c7017128f5d0e8cffa17a0e9f41b1bcd24173c3f12091d47b54e3ea58b1ef4a4e30fcee6edf02e33fe91e22e2716b1b202658f83867b66a4ae7a6c6e2ae2455d9e714a4d201c4fe82f776a844e30ce82049a8ed2c47d36d520f10ff8fc13464a3fb104848eaaf6de399e2466cd60e3fadb0c12b1c2e03b8f824cf19db70ce94338241d76a619e671fc1cde411c7f89a43f0cf82d70cf6aa3736e715aaf1d7a52dc7c35a7fc4ff0738dd3500e9f99c077b616326677199416a433e08413726aebf4497aa5aa851c74b04bdb976ecb63f269fec39c55ebdb2933d0a9f576be9a85ec651f348d)))))
(br 102
(br 140
(pk 7 29 0x598ffec10d95512a97a6374538fc3e97669e076247e5641c38918998c81e0ca58c5b36d88cbd3dba5e5518cd9afcbf93026ece891d53ef89177d286b65dad3ec2c132e5dc2eb00cad84badcf03d4e2b53dea9ae284cab9aafcf657b445b1d11ea713bed33466c98696c1ead27e9d6b9467c0d78ce260f47d299b662afd355a235d87c6f)
(br 155
(br 112
(pk 6 19 0x30d983eb822943f1bcbb03ad07cebd3cd623b9985a43ad682f4a9d318d06f114b1f9589422da799a03f857d11a6a74e644cd2734735f588efb64ce72e07)
(pk 9 27 0xd5061f8d3bae9d5761be6b15eb309287e35aa9a6ace93a4707897460dbf1d6a6fabb66b116617b59877c44795211730a68e9abb0d1da88ac6ed9ce71e07035851ce6038f7a9020fda447ad0ac12d334b83ffb01e16f21335b03c10d135688c2e1f0e2352efd2905d8686a78c37637c8468369e2f85a5c22498308f77d61d2e869b52ebb7045a48f2d046661f9f6bb0f9e35d2df91516c8eba039b4b9e38f9a2260f16f080d4f1a08bc57ec798a6fb49b5c43a48601d471e6d06b143ae2eb4b88ed2945ddf534fb6923e1c03dff2286941bbe562559bf437bf3698445c4e6525471e1f9bef6093eb9b4bebeb0d7544160f3a82a928ad7e615364cbf28dc41cf55d06c4de41ad27694dd7399d5167a8fc0bcb8f2b7841ada398c9d136eb31bd281e9b1e2896e3cea3a05a6856bb441e74ba1a458387453c4e79587e693b121631e0c6e1d3b8b4ea8130555682ef536ee20de3bc85a977abcd88d7cf658dfaebb1d475733bce359919dd9773411bafd12797f269580693070b658895f5ea697b6d57e9b78f58ed0ead7115a6bcb2d28b63f176e22469769f4b))
(br 185
(pk 9 34 0x291b2622ea698a2e9f1ce9628a683ebebf57b399acf8893a07a727d4bd9c18a94dbdb1b8b0cbe4eccd9fa9d5afb18c533a78a3aad03d15f40b87c313b250e03af6ad4da4c3998a3ca74b0c42c1933290fcac149883eab566175f8a70fab4dea39300f315df31224c3103c6f0393ac65211618fb206bd49a2ef31209ad26efafa4e87c167614e0c0e5df34f8978ad8625ab4f04424dd73183479360734d24d1d143de9eaa4731f8bd63eed88f061fa9d7a0fa9e220fc5d0bcd05a8ef8069f31ad126e319c669363c54ba2f7be411da8824cdc4de88a3c0e0b18bdb1594b543f022251ebb296cf3f846303e53846208ef88c31731ce3c6331c639d276689a0f0716f9dae04cd1abc50f2f74f23c1918d480fce71f329cd74118c22a61b87f85b4b10df3aba2fa56b1353f7418f1fb36ea8c5181e411a8c60f84d76ab3c9d0b73af553b8acd84176316f0e2b3f88ca34f27efa0b052c217078c2c66dacbdbb74f9297d6c2de1bb2f77d0c788a651a885bbbad0f8526b11b9c2e3b213b5c0fb020fcc703289a8ace698702e815f4161687ce61eac7844631ce66784734160fad81f38b19bc0f9aac65736bfeb)
(pk 9 30 0x18432785aa88d82617bf54eb776fb067f159b618f088919aec340f6d0c634c53d9bf16c46473126d33613165c610786acd219aafcb3b0ec98de471f8473e3182e18f266978c812ce23139ac15c98de8b5b05c5b398578763054b4630dbb233c9c466b7f470568a7c7fbe8e2d75f431f2f120b6f92f0d70ab18d7beb9c162344d462e1cc293112156113ade11b697d7d5b16c2b870d5461f2b65c4711a9c8118cd2fa03ebeb5c16ad1cc542e614d8b805a9e75568685dff26a5e376ccf035764d6237f0a1e1d2aaf55d97519f345ac3512046f2d8d26edafa8e618983c67a5c563797ac69ac28bea97d22d87750db3fc4c89c4edc0968bade315105d8d3e08eb43e44e68bd83d9e77d62fd8c6f06bcbb3d349ab69982e2db1a885b6305ab5666bbc62337f58ff3e00b8592933615b4f8de2356affadfc3efb9d52c30e0f6099ab182e6d80fbe88c6f05bc6a3740e8f))))
(br 96
(br 192
(br 140
(pk 7 22 0xc321fbfc6f1db06f39deeb0ae543a23d3ce5f3a52537988c82035fe913ba743abac326af2f353c3f6b07f9314f54eb0961a20fdd61b0c53ac9b88821b36d4ea7984183f7111569fd94461f)
(br 155
(pk 7 20 0x328751ecc53843f169dcdb08811477f0691dd735845199b677178769d06a207e070ac277711dea996e9cc0d3183e1fafaf1cb3a6c2a52140d2a638963c50d1676f5d44db4d4660ad8dcbd1c6de2fd2749585ba73e3ce78e81bbe29a3d8744dc42f1123dcc1aea0cd1919c55145cf53eb8db6d14f7ceae394f511f3bcdbc7a334a976c50e92b36a7b8bad289)
(pk 9 29 0xbe5698ec353929cd8703c46e75f4233182abe88d932f43647cbe8feb44ee7539ce3c61893127788ac18e1beb33c0956a14840544d0cbd110d08528adc5911035a732151f633282a34195a8ba2c1b30e777d1d6c677539ac62fb73d916bf5be952098ac210cdb3c95569d79ceb27470d187442911bce6c6619d0ad1f118356f36c9455ce59c47c1e7b231c78fed60d8c6cf89a88098f0d9951c2c244ebe55d9b46e24342f0888ce6c2fec6378aaaf391f0fc16a2678cf0d844313a56e89d06d22a09b3f048a8b4e391f0fc814589d75be2318e8f4acd116b363a791e098f039f32a09ad35ce85539a8e8dec99ce3f29cdc374fa6a1477360b23d1f10426ec6531678e7e51889c6e6b0361804c63e247c1784e2129564db431ceab476898c706d7d351ec954416e73599fbe2fa6208fa0899ae2e60939b265606cba9f11a7944e77ab1f5f908275993ad1dc1b6360485094d988620f2f4dce3e2933c7617bcd960d8d404e2656baca4be0798c4ea79a3898d2de1a0c7fe204f9f50cb3afe9f3581a9ec135f5458631c470acc3e25d5)))
(br 198
(br 140
(pk 7 25 0x8597159fc4ebe9d77fa133bc35931aeccca1a42a3f8a429bc2fd88b47447ad0ffbeccc1b844dcdba15a5f0c1883f22ed9c4cc284e74eba27986c0d0db26c39fc1b7d138c5865f7930d370a6da6ab54eca1f)
(br 155
(pk 7 21 0x5f521a6cbafa6a8d365ce2b1d94cc62d4260fc296774ebf24dcccca1b13037df4ac2aea8844ee1fe1478ad472eb0958b5134e83af510f47a27aa502d357d4dc797d10f4710f2b1da151310f23f84b3bbd72f62bf22485618566fd153d94db73dd7251207dfc9d323d76258c7813cf50c8d23ee707)
(pk 9 28 0x18f0bcd751e2b03e112523e0dbadf059abf6b4c2ea8b81f15bd43a850382d7d06f0d440fcb90a8e67a9e4ecd03e241a2f072c7eb92b9d3ea2e2b037c57501efaa2678f20ec63d6776752f30a6c4c75dd4429513a9e37afae74711cbee76f9282d7d06c4f2e18cd9366129dfad03ebb2a23aa399e1a03af668c55a6353c5b62038360b2570928ac42e75f4e7635689d0a4d8ba262d52f3098e619733c05838173a2d45d7d7584cc22b0381b63c3eb19e9d790e71e1d429d447679e66a9ea20fac44a2614e106cd6a7bd5174ba6818d6aa08639b0581051d9338e9573ab4c6fe90dd42797eb53d134d792b6e83ed5b306ab534ad8f2b4a318dad51a8946748e0b095ae5cad9984e2935251a9b0f8c33a3183aef92ea897c8e67f3533791513a262e0d44d352e5a2f435fd9e0851dce05cbafaea3fa9ccf512382ca7751fc3e526d8b4364da5d3a0ea9a8e4ae77f364a53307cc689bcf5d9e5)))
(pk 8 29 0x38acdfd0ac38fdf203a5e6a3f09790889c0dc387ee7b36441b6ae097684b0553ccecd38a3e378249d651bf8cf9e4b3e36f0498e3c9acf031ca302240e376301cf64fc791ccf546a247d4cf247d36c1c22167f0c0c0e1aed7d1bc49b6c6bb2372faf69d212cf6447f09adaa5f7c86f59e1c5f47e47e3d82a35a60d3c1606d0c942432ba1bc68f25121beccc3b6cbb28b1df10270ab43a6dace65bea9e5991c2ce2b39a30e3fdf6cc6f01c7e083a14c2e3d51b540ee260e102c6fc313ab534915d9a2ff)))
(br 167
(pk 0 0 0x0)
(br 186
(pk 9 32 0x855db59d85587ca711147a16b412db1592b7cc23a711a569bb5445e161dbe85358e3338adfec61ac0cc8928478856677f98754e35ea9d1cf2122226338c3456ffa583b44110d9432ced0e0880d88e18f287f6a5928c45665096d8f3c6fa097f97786cf9951551745a555aeba96fd30f1188acd671867f6c944aff5db7c35fc120e4f8129545836c656d95561d6237739c7ceedf7f3cfd91f0d428ded504417892862735a1425e8fa8f93b8dc9d072753e6f6196237098495de4fb8d4b679f66d1eb36657f189f6316b5ecf34b738ff84cf20c8ac7fa53ba9f88ff1a11ff2df1592a2cff3d905c35ab3a24467fd2758a0eb8e68470603a22b36d5adf0b1c6298220ccd5957d9f32cd15b7fc987f4f215413b398468cac75a4da58fc35712f69671879895ddef094bbb2df296d67ff903a9c369e06248fa81a434a9eca26c2d511adea7f156a14d52b14b094cef38dacbbdf7e986534fb312ed9deb78ad1e71b7cc0b0cb7363fd7d61a74b640a151cbb55c1137836063c6cd7a55d5ad553c817da14b6471bcef0333a8a9c178273)
(br 155
(pk 7 21 0x14869fc24635ed5a29f597617bad4b5c47568699ccaee5d958319c16c1318e1a7701df5331b8ae3c41f6cca226b7e853123b419d7667791f7d82c8ef6c2215bbef9d7aa759ae85148308976d9059cbc3e47897ea75e4c16b4cd098fcca095bfac338da219d94a28b06d5758e8169676b9db76c121e5899daaf6d3310f1136f1)
(br 140
(pk 7 28 0x6c90a6c6f31ca7e2a86c9ade0fc43a1d3aa2e26381a7d07f76b78aaa7f0f9477c1f85891c381f058371303ed63f8883f798aab4f0c77905a89698759d4e0361f75a1305a74678573bec09e860f10a7d51becfec3845335bc5ae28ba9d4fbe878a42fb4d89c519ab26a18b54e59c7f1e47)
(br 185
(pk 8 22 0x7decf3309376bb3b54499ab8fb88534310df48fb187e4fbae16f6fd0fd5bb6ddb8c77d83ecf18c0b8cecf53afa1fd3c367eb63e73ec62cad5538b57d56d106e93b70ec831997bed3318e226bb394c6eeb9dacb2f45e7b6eb6cac5aa524cc44bd867b358dd87e7b0d71bd9a8a66bb3023512f33bc8fca8bd3bc8f87728d7710be86a71ae3f15b554f4ab593338b5a7dd6117397a2b05dce77b291f1b9486b887aeec11e203d9ec602e1f56a6663cd8371113ab2f652f8cebea26c6cb23fd6f34cc63b12ef882bce6b7f27ca59545aaa77d83189067f7d836b3339ac8fb9e3c0fa15f60da26d556afa604d90fd458607cdc63b9d667f35ef9ce6b0b)
(pk 9 25 0x2f423e39b21a95459cfb1eb0fc12ed4550569e412f4bd14c4bccebd6d72c41f8968c12fb68d2a9d6b8ee22f3eb8ee1fb9e6bbcd4f65a7cac091a31ff40d8c75eac463110de26586b88d967847db04a67be75dac9f8f0c6a7d8ea9e3885b1a181f2b6f9660d91f73b51d93438b67c1650dd41a637f18661b5fac342119c0bbb4a1cbe0c9ffd0580f05c16475f4c9c268f1f81f07ea61a6bbe05d76ea2ce8fbcc488987c1723e9d61d1e75a71760c348f9fd873af127cbd7f6f82e75a7e8685212c167558b885444d633f0ad0ca63b647c42e72388f82ec635312fb4e0b3581b9f0ebd6fe1098cc985c8f9ac4409557cb39adc53e43870343e412f855ce4705a747e5126d8e3f2d693e75136510e9c67bb7eb7c345a0d936eae237d68c68f93e3f33cdf6b27e882d4f8b81b3aeb5760606c42fb18e8f3786bf5a7e6c8f831e7c7ea24cc565284c914daed441b03c9b1098ec37d8ff13030f8be82f5a47d1e9d79bed444e75a708fd6528f51090b3ae75b6576fd73c24eecf53cdc4fcab262719c1f5f48ef6cb3a9d4f4e8ee29f5b9d62a786e245ac6d1b8bf4118f1d)))))))))))))),
(br 120
(br 159
(br 121
(br 133
(br 155
(pk 7 21 0x396106eb8b60a0750b4669699263b41990f38a49ba4c3d74d30838ebd3a6a6c46e968e66d346ddc99b4e2c0373cf3ddc734ca4254380ca406a62f249ccb80c5d9f729dcefba21389e2355deddceb919309dfb39ee162aea7921de89e93336dc9a63be169143c6d16490317a5cb313968bec639c849b6b31fefd2e17904ef119a472560568daa737582576d568f4ec7)
(br 160
(pk 7 19 0x26823bb357739cee0a739b9ce49d991bc20975dd48d8c7eb6993469dbe6d7995dca5ed4da85fa46c49e6346a2f30ca72cebba9cce72bf739c3702f9aa33acb9767709b6db0bbacd2e6173869be5209de656a0deb06bdaea4b893adcc3303)
(br 205
(pk 9 25 0xa64982e0cd5754b8720d2e233faecea4115515868eba6eb86aba831b8ac5bce5b8a5a9aa1aab5d699abc605290a9c96ed3ab7668a5c5a6975cd7aca258dd4e6bef66a8b159afd9ce72cbf9cf1b12eb7b1ca224f6f8c2cebc1b4456e7cc069abf097b8ed97159fd161aeb84e6e302c2060bace9c3b65c56c251499af52a82e8b2efae24e49e6fe630d07cb0f61a68c2aa0c768666bd49a5d704a5c439b8d2ebb571c5b8f61dbc258e3866d18e7f40cd439a66e356168ec72dc1c51079b14b5e99b090fbd9475472242b3df551bbed5188736cfed54961cb30bd596536bc1465a90642a4cc8b547b5b0d7739da664419fb9377b236f73d9ced32782f1a7bb9cf52e1c7ebb2c35a1d2e3d9b877f6ae9abae12b34e99e92d226fdd3519bda3db98a1b9498b39ce7eb89e8dbecb2971ee111bd305b1889aafdc695487ddb0fd8f752a92a9762467fa9ee73b3cc65946c46ab1dbd64324358ebb24fdeb7e30a4c776f2439b27427ab7bcb8ab977d96d33619f4bb4cc6e9b5d5bd3ebbe8e5)
(pk 9 26 0x7be6e729a9ca40a39068aa6cd7a4dee2d86a9e898cd7f397419e1c196e6bc29e10d72ee0d3979d0c0cc5349868928945363b077b6b34580f2e511788d4206da5742434c794037450a8b75e14b81bf4db598ad96617731b5069cad521e0ba1709972e71dce632f4d6bc34463b47b5470acf296df66db5536056188ddcf32b09372fc6ea74cc24937594d367303815424d1ef846e6d8cf052c7e73b56c35a67e81524e3a9c99f3b9770146e3b8d69b4a5c1ae707d5edd4378b25daf04b96a8263624c1584f76bc1da61df3f986ea70f46eed3a8ef63b9ecb4b8d2739b8d1b6bd81de3e99a62f1a429e6ddfaed320d08e62c249773cafe69c6c8d13318ecea512d30bee9c48fb4a21611e7e0b7dbce4582dfcf6cd836ac170de9d1dd8cac679edfbf18aba29b699fc17270af0e34d9637740dc28bbca2b296593f7ebda536a96cf6eaeab9a4cc56f142ba20d9a4d4dc289367c902cf3925da1436a8d1335668173636c2e4d34fb46db541b751e66e1a572e4f))))
(br 161
(br 165
(pk 5 19 0x35bb2c2d31bc4f1d8f4c6cb47b2b3f3fb0e8b42823f3f6555d59f9cfe8b61cb6f3352ec3)
(pk 9 33 0x916169bde4a0da15fd2fce0fa28da1c5ba1ade99a130a9e4d7754e6361ca71ffdae45386cde1ef8c3fa5dcbc43948edf60789a97a132ced5cd585e31bd0a73a5c36ba15118580a05b92d949ad0b3a034f4d6d5d331196d741f5d76bc43836f2fe1dcd0331a662c0dbce18f29afe565d25028f4566367a88d3738870b67ef57d8c73ee6b08fe7a73e4cbb51ade05e1c40c596cd328ce74d2059305a2c8cc3b43aec926d7887146cfd1e99658f59305b19775702d6702e749a5625391db29cc27f15c0a667b79e5ca7379759e02cd7defb096bdab9229f46f4e8a1cede605ee469137d94605bedc0ad851c59f67a10e353b991dcba99ad9cb5e3d1bcd25d94e989cd7f9d39f627391de5877eb9584621f9c1ec4c53bb391bc7667b4dcf94397769b29a5c099ebb4cdf69b13cbd111347f38df0b1734dec2c95a66a993da7a69a4422afb669da9d09a5f9cca2f7ec896742299a15871bcb6d9c560dfce1b014499e47b183bca3d78cd5d2f4e5b29d96de328bc69ed121bcac48f3d13da9d44c0ac386a3ca12b28839fd0a3d1acbb9ddc44c2cb66315bf65466c7b79ee817864f))
(br 105
(br 143
(pk 7 22 0x1e32ae17b2e360516af60b7f35f4e3c96703bda2de3ba6bdccf6aec5cd793c8de19ef2494f729f5f44a27606f337f970377fba1bded9fb2c0cd4762d24c5ded7e815e438f2ee6a2e4bf2ecd81e5)
(br 115
(pk 6 15 0x1e3f5e6c1df98a01e58661556ce73c7bbb32da4bf5b976826a5fbbc6975d0f1ad9936fb4585eb335d3)
(pk 9 28 0x12aec16f556edc25bd4a3fa6aaa51514d6e35f76d48f1ec1ef2c8dd225976ce3965fe996b778cff9eee6d4231b0f603e5aa332d6deae924ced15501fae14dd79b38e6a975ddf87b74bdce697c326ecc6bef69bbf5ce3aad16f1da37b4ee9b598e3bffcf1fe22768d26bce3bde2b8da6c55fedc7746f554f646c0b3971d7545ff159da198fe7324938645c0da367b497fd8d347f9e3e7699e71e5c7f028e3dd9cfd7856eec37e8fee6157bb7e88ecccbfb4d8b63abffbc7869eb8f69b257eece23c4fc1c07678d3af157b32de8bfb0e3d9aefde08d4dff1b1ef8ddf9efd9c75eb39c28d9c2fa66e7bc8f3ae17a98330280a299eda4ed699bb671ce7e412dc49feb0d0f076dcba5ab86f342229b4ca1c878362b11981999d7f686fff310da9cc179a6ff748ff3b689665bfa2e751d75e5b9ac6c3937d9d9f85477e48f04544a273c87b97fc4f6bc1b793dfeb2ccb21eee4bb020172d4aa33facea7ea53d504376dba417f5cebb31cdd6199665324c764178e67814abfbc087a9a49e3e776bead7419bae3b20a436abea057b9361bdc88c1993f3b839ee2f26dcceaf6bf6fc59a9e8c186e727eacdef68c18d)))
(br 182
(pk 9 23 0xca066a83a5c370889eebc2248d7bd1126d7b510f65693dd2e11ddd33edef452e2aca2b4d34b4cd343c9769bf80d571e729fcdf4397ec234c9632482a1baf4a651ab1bf4fee38c3af651578512f168ade330e9c6cbad33f92e1b0992e0c03bffb82c53a2e406995133de61afb15a75d2f19fd2e72765d9aa0d1b7bde4c2d49bd639d34b976d31daee536546dfc466a6ba038f0d23dfda6eb043adae88ddedab24931e74b503e73706afd916a9a86f1e29a3dd2ebbf53aee5f8abfaa3ca7de5dfb86e0dbbc646ba66a9dd2e0c47bb48ff739f296cc6322c18d4457b1590f2fc69fbaa6ad08edf786306bf7ef588f636ae9a08068ffd15bde7efb9fca09c6de661eb65509e36aeba45c6d866d91b45b524ea9332b3a7ad34068ff21e6ffe384cc246f4cee4f01844eea110fef370dcee72d3973547f726a92e93d42eab479dcba99fbc10e8dbf845a1fc647fba514f1e2b396982c6f5d33def633ec5631d75ef4767)
(br 189
(pk 9 27 0x7dfe9af74a6ce4ffd66a53479afc22b1abb8a5d62aa35dd9d6fffbc4cb50d2979bffa63586b77d73af36060d8b30b979976db97e06e3e502df785f601375afdfa056bcbdb58f63634ded79987aee5038b23c54cf78c72fe0318d1f966835ea637940d85d6d3e96a80ce468e69c45d6f55987a4a8653ca658d79a9e89a6a3325149c3158bcca24d7617b0d98e6e43d772dd4259b2b5019dd219d9da6ff8e396e0b2f1eab7b54ed18f67579b556675bde99e73dee40785766befc520bd3089a66bdc8d2482da69afe7382aa9a0ab71351bd7d08737bf5e6bdada82aa5606b9973ec6afb017a79c02a935f79cc2265d0917216fc691bf192e1605b90697f96fee380ce7036a8f535e51b02b8e89a2da60b02dfd87fe0c71b8b3f9374201339f4cd39a9724ffcbf2feecd26adb2fdb739e541)
(br 172
(pk 0 0 0x0)
(br 162
(pk 0 0 0x0)
(br 158
(pk 0 0 0x0)
(br 196
(pk 9 38 0xdc0dd6f1b4c7a58eab936220369844e39dbcf0f7cbdb32b53ac0ee67d89f4391e6932fbcd3dced4cbc9a5d68b6ad39af1d7dc7a1145b554ef6f0c924f2e9580e924abf69cb935acd32ec92efb977c60b5ce5dc83dd59764a3eb3f1682e751ab1ce293f0de664990463b2255cb1da5b3a642f75d944ad6ed132ece9ed9aa9095639b8adf652769c74c905d76cf1e3bd774cd31100bd38f5f94ae9c72082eca5bb2e6c55df831774c9b9259f540aa9c639fcea7252232ce6a3d65d1b0bc91566781b27ea31d13e92d98666b4fac4a4784ac5ba317d5366597749c7328d18e351194c565b39494bb22dbbb08b4cb74cbae75cf6d5497d503773ccabf73b9e7fe5b39f7d98f70d743b328dff5d39cb631db392259d96ca0b45bcba4d603ba976af1e8991b27873ef933dcb353fb26dff69a0e1)
(pk 7 30 0x6a61ef73bd2e72f28b929d0bca5e655aedfa56445bb6498f6f7904771a2e9a9d5ff2747e9835c72fd37d669ea9166b84d79c536f768cdaa9c775ddced1ed16f25b94905fa77926117bdd672c2739fde482779b73b72c771a750b8c325ac5fa2cea52959e3ae04d36f72982feed9371f5331cf993f355d9cab936224de99dc9ba30a7dfde1ecf3e93ab54d6fdc229c78465a83))))))))))
(br 133
(br 116
(br 162
(pk 8 24 0x59c9fd97cea8db0c761ed365a1a0647a52c75ace1aa21544c5ff193dcec3895c85816b63feae0d2fcd02ce3fb916a29b7bb576043ff3a9d2ef1b0d877b82d17560d3fa2ca4e48c1ff546bf643da6d817d816e81a5a991b817744386046a53ec19cfaa7bb539d640b720dc4b48691a0637eb354142cfd997de6c2c8142d56f71ccd978b8baabe2370291b8b3dfcce7234b9966bac3db5e90465b2fe4d16563af9d51a756f2ae88a41c0a5f63)
(pk 8 33 0x4983bcfdc462b3180e7b3a94c0a4155d565de900aab94356c565a9cbeb789eb12bcef45a65571593f73cd20b3fba4a5c57e4155875d73a2eaad4252b1d4e2b2ce1c0e5f7da8927eae709ba1cd2e715ac5faf57daaf2e2ecdea9ee4df1cfe2b18e27b9caf2768489ac98c1609e7fa13545c6555ec701abcd9d645615b1dd0f46e63509ab3a9f86b63a84572e7d996fe77ac4a1d79da8b8f6ac0b5d15ff62b5f0f4bef75de9144ec88207a3326d4c62b13330240ee8d35e5595ff67daf6cb7aa6fa5873f8bfa2249a4e51679365c42b289ead166796c0e3fdd8d932caa2a4abc33c6e97da5d7c970b28b192f4e2b15e50959429b752e8dbfcec2b09c0cff5fbf40cf2d4bcfe5efcfdcc57ab554b0d4b93ab2c897c7f15b1b9))
(br 111
(br 161
(pk 8 21 0x3b9cb2b4dddaa82c1c73ea09f47cc779a0edd8e079624e5c7381de6eeb38d37715ebae4cf59a6ea851bb7b20b1cb1a68195b194cb45dc0db931a7e1fc36d5cb389e4996e67a68e58ca362ef3ec39d362b88182d8cb5275046ab9eb016d37ab1902b10333dc70e0ed0b56eef44775167ef5634551dad21dab7cb34c04c76d89a7e3a85ce5dd376904f6e2613da50a8aa71f608ad1606065c5a8c63fbb5c732cf573fa34b3c0b33ecf08bb45a51cdd09ebec325cf5346a7f2b09e06d5e8816c7ed)
(pk 9 26 0x3dd3a0b8ec4257ae8815b2ae6bda0bc94da0e1af3a44772b13f3daeebd8840cb2976c643c2b3b23054d74611ea9fa5bf58bd9fc0fee2d15a15ce977b7cc5bdfd43127448161937c6150879c21e5ccab61b60e3b85216a36a9cf85d65df33ccf3f195f8e2462cf743e576b54d0ed59fb88ac5ac39aa764a61cb32d0f26aeb1877a8fda0bcd495c99443f4869e74c99f86a3de7f6a521e655da203b6e349379c9e36e931cf758c9257e38ee4c8efed61d7e4159bb4ef58bac0c7724c1ccfd0f39d8cf6b924ea9d925c49b1e88d66935cbc660858e4aca8fa517fa24e538fb4cb0a6acb15a2cdc513915d04cb1ce50b9fb8b54b68b1babc39ecda9324a4dcfdc58729664a5a3b595a4f6b3f8b22fcc8965650d41324b4b2b912671ca69393557c555f17ded4588d6f16b8925c8ddd455dea32d292655c0bb02bf346c62aecf3add81875bb31a7ed54fd769e6f59215976e50465a5371e763f590a5f4d1195e2d15ac732dd9cbc738e3b3abaced07125d9a46b16d373b8b9e0652f5446eb109ce06bf69b8bdded75a1))
(br 106
(br 161
(pk 8 20 0x69945ca661bd8d4b4d3ed45ce057eb0aae06e5ce39766c0b514d11aefb4a752cad6f01bcb15b9d34ab90b7ec2fe26f5ea581a7e26c76e9831ff29b472c60538f6252ce4740a87423cb6993f06eb8ad62e73f8ce933da739fdaaa4bbc7f263d61a8ae98c5a81318f4c56274a01b607ecfd7d9226d4dd1059281657f39449c59e693a59d868564d74165f0766bda562bc769758106d3a21e8a1460668932ddb7dbb260bd3056cacbba4ae77b416a233b1945c9cdd2eb4659557b64c6f15fce0b7b53472db15ec349975ce567390e3b528162b2739cdab3bf9198be6702947ccda1d215c8377)
(br 171
(pk 8 26 0xfffb05a90e8dea5fa98c1b2d39c33492bc71d4b7f01554ae95e0cfdd2e75f4c930a7e98c0a2142a2f438d5774297bf56d14f76d154517b8ed5ef9cd363527f4b85ad533ca6512aa6bd758a5cda927fa532bdcd7c73ec5a2154fba5daf06657512e28d930298d75a361926a3dbae217057547ec6ba60de1f516af03656455063bf99d57c1ee5dfaeb32f461eddcfd6a1ffeea44be578cfb7725d47cce38eed4489db68fec6799e72e0a24bba360d884c6054b959198330602ae8e89)
(br 166
(pk 8 25 0x17c4cdab96aed0a4a6d3570e9e9ec93f3afee7dd461dad74cd305d7ddccbf1c6a777bae8461b2bd269618ad456a5b3f029263d78f6f0ee934bbdc486b45a61d5bc18339291645f61b94b0f4135388caf5d3d14c1778deebe2fe7e34d296876bdd7d155432f1c46488933d1bf3945ce61d28dcaf4936f5c770d68f5ede34cb4c567e3b7289c51266e29a573bc60261192891d8aba27b97db61199778db70efa6c79477027bb849583692a2466def669ea8ab9a794be523b5dc3b70be3bce69d2c19b2625157fbd5c7b1570131d84a2b1d29fd297aa73beeacd5067d8f6db9f6d3a267)
(pk 9 31 0x1d77732969dacb58bda067578c7ad54595ec3a2a93f78e2bd2653841691b3d75d955930eeaded4998a4fc3a4a46dfa8b6bc8d969fef19b705ded052754c16a73afd91b2efdc285da28ba2ca4197fda9c6f01abc911d9d76322f0e2df74af61e74fbf1cba1715f0a0b3ae9877a257892e95e0b31bdaa3ce1262aff624f09f6631d969f7ed369c516173ed0bcf74a28b127d8de28c27d3299d754f6cfc8b9dda1d3a02a90e4e13a2f0a3cc5a4ee5e71596d1bc77b619e63a3ba36f3b7bc72f994495e6513a36c3a1443b0cbe57b0f3afb8fb0f6377476c3095394c16927508cabdce8b7f12936d32925370480de1f73fa205c92330f5d1482867eb9a1e82675c75dc24c46ee5a1ec2806f2d0a99893124667be3e8b618d89461eeebe5ec5bce45ccf0f79d4fe645fb43fc76f6969fc946ed0e3da5bdcacca5f52d877b9fd6f78e7fa48dd621ba8897b5af0397))))
(br 101
(br 186
(pk 9 26 0x2b77b7e9abd258dd2a1bcca4f5096525679c718c3669e3215ba668bed3272a3266be922795e59e70acbe16d985c6992bbb2b5e3b4902c6c6ce4e2ba22c84b92369231abca7129a27286de156bc9118bd215b93a72857b197c251b5082e3750c8179e9e1c2db153a7481755fcce4a7dc3b50b4c183a230eeaf2b1ede66af446f2f823f565997cc175583ea6566e2a5adce205d358a370ee9bdca8c931b7b2184b1ed6c69abe2c2349721b6ece594199dca45a3da855640e09a6f7128eaac1d605c4606646d920bc862507f65d9560b44fa544e407dbb2b60a481976c0cfb4993b8768c6af39fdb32273902e8a3795966583074dc6562c5bf4776531d08b6560365e216fa60b8448a85763096d9c5ae94d1d2a53a27928f543098810b8af255f33c57ac9d36f0ae88812445a15f3c6ca1393b5ce46f23f67e82daf0e9dafb03459c96545d3846d244a1c38267)
(pk 9 25 0x22d4e8b95ef717e89d2677b9da1d78c27a3695dd12cf7a778e3bb92957a3699614b97df1f3b5ee8b2da25a967a1de879d623b4974cac61699283615e676d29aad16f1cb6a739739582e398bb18bed0e25a13912a95be14d0e72394ae731bc627a2fed39ce43b5d77aa15962315a36fd731701ebcc6a12dcb477390ebcd94485b339fb24926042e0ee1d76522aeece3e92167fd1dfb15e5375b46e713d243324867f555f4995f7ee22feee713c8bfa827dd8ac46d21ecbdc5757d2466c0976ce90640c03eb413f6cd25a3f69ed5dbdcc677977ea1dc88977be8768c6f3a314c1f683685493db2f7e2cfa7342b1b46e26f3f4fb513139af72c21d6982861d0e9996ce3819244e52f45fab352d422bf4c578ac10c63a688ce42dd359b0e0b630b385b57f69445672e706cbe94a234fb4160db9c94469a4f0ac4b2e0a8559))
(br 96
(pk 9 30 0x10b9cdb25491dcedfa3a17b9e76904ef0294dd699799295837772558faa03abb2bbae7ac5af3b56f1b815d612ca15d5d0c2b8cc2bc57b195c4c212ceeaf5f26897574c2664667a16ea2631cbe4cc5cd850cb6408362133dceb136ea9969bab1ba2cac77f3466cb443aeee05e59295b5fed3edc6da369b5d8cfdccb15a640da34d94f16272f9d4265cd37e9da7f8dde3b2ca5c51699c23f7da0d89cdae7698ec3a7f458d37765eb85eeb029eaf34a6872b6587752d39d0ef9709d6127b4e3cef5ca053e3ecb73d2a132d0ad7ca25f5d02ac4ffd517c18fd12059772138b5a628b17dcab9768d6e05b85e621ede6ae4e6d88d86852d8cfc39cb9c39759b64aeecafe69e55288589477579582bc2ba7ff6c31e996c56be61dce73e31e3777b6b16561c0e6935832e611b795345673cb8fe7247ed59)
(br 86
(pk 9 34 0x65033f3d89b4a6e78b4c534849ed7be592e3a17a5264ec83bb396e25fd0b6960eea86fd631827f74a7b8e89e50f38b7745b578f668856e95f16cba3baa3f85bb1d295e6dce39488705d665f65093b544ce2df58b60b827dd222d9ce6705d930dbb8fb777498c175987596eba5c6364cadaa99588c6e7eb3b3549f828ee1d8e88f4cf7e2cb2555955e373cc0904ea628199b729fbea51338938a71f1c2f04f5c773fec4123a3bf3994a52b54f7c89a1d7545aae71594f989696eb029c594777fb2621c5a4152cba6306ca42fa622f74ca675785798ddcbb957c1209f6cbb938a88cb965a71da3369fde6f1dd605c2149296fc53416f3759d6561b795342776bccdaeb517e8ac57b299cc673996da33a8b052bb94b16fc65c278ce579c8c763a5c74e2739cb2bb8c0875868529714a4be151488a374c63bfb5354b4bbf5c6de3da06dcf84fe6dbb8accb4258ea9469675b68effa163edb68ee4e94999789815d2fda578de05dd714596e3bd08c0a561051f65bf04e5ce0b0eb0e0d9fc4fba9a97d359)
(pk 7 21 0x162a1075dde6c23fe129b8bb90b3acfd966d295082c1199bfb0c7743a0d8cfa669cd36f94c26351898e394a6c33690566b7fb49d971c8eec65201321e8b19d36d379a5fac0fa1d58fe8be11fdb04e4d5c6f033450a61c2cda9a2ed1d37b67b5cf2e19cf141dfd2f82fed2e1b087d1619d355d6db996726d7b40b33b183)))))))
(br 127
(br 161
(br 117
(pk 7 22 0x6c9d0afc37e31d099672dd131b0eff88ca21a917855e1a7fdc714657cd305b7bc81d7bcbe40b1e1c57a8fddd12ea80a06fed7ef533f9d2d9aa3668a1d1309e5cc35749e233ed6ceb9af7b0fda02d3a2a9cc349371253cbb5a34098daa4d56f10ef19dc77d0e35a18335f658f)
(br 109
(pk 6 23 0x9ebfed07dfb5ed4310a2c7af22b244c631ce80ee8578706adcd45c2d3cafa86c169a2ec38582bf6e1828e6ffc3387bed3285cb99e7386a5d94673186c633db3633d1)
(br 101
(pk 9 28 0x15ef37efb28dd96717f0e852dfff16df7ce06caf15bfe638b7fa4e82994ca45b2bed34f43eb10c49afbc987797e8a9887765b39b4c20c9bce01dbd16998b476f2a70d8d2d3f782c562f9da155396d35e457ffd94772aea21ade0da66f3ef02a7fc9f6f5d978e5316a9de5ef05a44fff3b1dd22e05609228ccb3b0effcb8d6c26961cc3ab9671bc1ac2cf26e7ea582c1ed1034ba9de4565f9d26d98effa0b6de1a2b632de1b3393ac699b04466b7e8150993c56408f5519b6857d8c7ce06d6cfd065664cc0c7ae706c675d92334e72face79539bc156ae9d5d88d35ef45c6f5f9b6f18b47a59cb66b39a15f6a7c39345f6b3b39e5e3c633b4bb0dca5df17ea964860dd6c39444396c0ede5d976ed9ab300fd41f7c917739587a05fecb81697730f476afe097eeb05bd4e69710e71c9352c14795de702fecb64b9597fdfed)
(pk 8 26 0x61a1973943a6debaaa065ea55c76d7876e6dcd2da43c31aed7e973d7759e502fcb065fb2dc732e965da989bf3fa6aaa37306b0f5843f29aac20def3dfd67595996356c52fcb0f11ed98ded13d84da6dc69ccb729bde8b077170f6429578f57bc734e6997ed45996717670f6b7367d18b6e60c1b7e0315e67e239fda45d7eeec3b43a143d9a45dced0f74a2c385ecfdaf2d15f16211de9cbf3b1dabe38abf6dcd31dfdfc4f69afa2579b66cbb2ec6b9e534c3d9da6dd8706f7a04c6db1daf5f8f4e6eb7e8afca91e40b2dfb47a232bc779ad1c79ad7ebb75a2d2e6969a960a52c69a9ca731d23c56f7bc67330e25ebdbc647921b981bebbaddcf7df80f5ee2031d5bc56b63be98eeeb698ac3a2f2ecce6089e06e26d1a3b48786836eb8f4560fb167b625a5c23ffa9693))))
(br 89
(br 146
(pk 8 25 0x13605f6afd3434e6853ce99dc73fd3b03be98d8bc69d99a897a74568ddd3a42c85920bd298c9ad34eae9cf3e45c6cdb9e34a3b8bcf26a378b476bf5d3b92e50d83d8b9fe6a7302bcfb8eef6d33181584bb162b53b0c05e879d13ccaa761f910e55af81602192786cc2423b5370a4e837f62e86cf4c3cd014bdbbad8d40636490a21c8783ebc88587eeaf196d1bc6d506e78f4d33b5a8064152528f6d7896ec2f0ffa8ec469b8aee3bbc88f9c3d8d52a04ce39dec25320df9365d1bc160bea791ed7e775dbd4056bfa4d99def3f4fd338674a341b7059ecbaef1b9ed0fce3b49bb2ed2a04c2255ca636e9f8edd33d5c52fcf7779b209def7e5c1)
(pk 9 28 0x27c5d8edc2d4f54f868847abd8b4be673ef04c344b38d8d7da2f8f6b19de3388d1bb30b985f6a62bc74c1051ad588d5e7fa14762173bcbedd27d86c1746da6b37b7de5d949bf28bf45e305afbdd037d40a7a929dc0a0ba9dfad446daa2d7664efde7da2dbc86ca74959afee9ea3a1ac58365b539dc46bdbdac660a3659b8abda6670ff1a2f2b01b510e95bf4879b758872f9f2b58df8358705cb6237b58c22ca068206d8260fb9b53e8446a34af0368c7b3183dbb495d233fa8eef74ea1e65e23ed744fbb2bdee0de986bf6d37b8449474ef069822bf6b4cefbf2ed7ed3159d9ee3392badb38440cbbbf3bdb71d64174b5ebb24fda0a1af4976361668e758bdf760660a57eea9eaf6a883bf51bcb6af1461dc5e564295e77875f78735544d51a6308a0bddcc77181036ce7655c2221daaf68cec26305d82b39b))
(br 177
(pk 9 24 0x635d1a95a6df634b4e3cbf017e97fdfad49a5a539597e9f9a6aba6daa5f81b4cd562d53b8ce340d05af6f7a6daf6a8b6e8af087abbed1fad5f624d9f8d1116e2518dfa538af3b57df5c35f1da1cf1fc9c75e5b94f6225b1de32a37711b92f1b9d0ab63bb8a75363d957610d6a9c73381ab6ff069aabe3ecc739d3361b667647bcadea18dec233ae927ed1b1461ed3b92d1a25a9eac93e38ef3a4285bfe636b3c61a5fb5714ccb7730066745bc8acda1d029a3bf35bc7b10d658bbd358e57587639dae3350c5a8f78cda9d2cc549776bddd264d5e4669b4453ff876c7fe916a72b3de0ad4eb698758536f69e63cffb5a860d88934562d4281bedaae9319f71e9b7b93f78ee6822dc34eef7a3d85aa0568c77537e99474671df9d2e6b3bb2ae9a333c936a6dff2ae1d69a8bdded2cde5a65dc7917aa5d33aac3b34fd2b2fdfa2dddda63528d34a2beb32a6a3de444c9926fb23c53baa29a2b35876eda36f8cebb33de0bbc96eb67dd0cd31d0f4cb6d4a12bdef6fd875dc53fd99c7d9faf795f1e057721c5d534bafc5a9b946d7ebcbfe057596ecae3b5c1)
(br 73
(br 151
(pk 7 22 0x5b09e4f19c466ba660fbe8994ee3796cf4bb6664dfcb7ffcb7983f71b0f6146a3d75b3c5bced4e2133cda0b9fd663d4d9d269a7edf22dde4b3e715236fb16a3c173f8f5e5634b288582a9f369fd4e9ae76308f614d7fcef23fc9b5876b943ad53f94b4782822f3d724f6a696326f62491f1bf2853b833368ed85effa8a5)
(br 146
(pk 8 18 0xa5bcdbc6745afcb76536b2c25eee179a352cda6324bdaa6ca7bc8d431267768dda799a065a9a35885e716f631a4a96d304668c657e5014b7f73d367653681a14ed21e6dd36cb3baf6033cbf9cb7fe8439cf764096cb27e81308ac4d1847e3ee5e72fbd819dd282f12bf44bcf825fd98ecb3f78d1fb41bd30abf6f3becb617a14766361e694ed1adefdf73f476e9928323b81807eed496960bc6b7ef78c60dfb912d)
(pk 8 22 0x111df4c6705df6e952c73b460db55814919dea6d7498ca6774a0619cc66d25699762ccc797087496fccf05a6beca1cc2c78736761f79827fd5e8b6ce78fa9dcf88669b9cec6cf3361c76f796e0adbcda0d22c16ae0b5f875cefb52c94dae9937432e1baf7b9c1702b844640fc9667a6d52dd61d25f51d694bb76fb42dfdae93deebde6083b6f57a960a3de966dfd1daf69666d0e9c7014fdc43fb1bccf24ffc67b18a64673fda7fc181bf7dd3a58567ea22d4d33978ee5a944bca6077b16e633d450e9338f840d7ed30b6cc3a6218a81be7ba4d513b36974ed772efb5a966e29cbd0f36efd4d9ec0e8ffb9f29432ee232fd0294fa3bad4c14a119064dbf2ed8c8cf7b12908676780f58dadd7dbf45a1553fdaf52cfe23428ce6dc0c954daa9bb1)))
(br 65
(br 193
(pk 8 19 0x9d631ac97942bf4a2920766a990a45dd51fb3ddccf1908a6d606d9e06cd4ac5e18aeeb119de596f7b082277e2fd26837d606f4ef6650d26dd811fd3f7db33da98536d5b10ce35118f18f4cf19dd333ce10e895abf4376605089fe3c2a215463388de4ff13c1b1598c2b4294dcbc3a67884dad57a89f240d8f6dd98e49edf913df1f0ac8d2f349a114913c57448f028adae9626bba6c568f68d66cb349a67315368f6abc8ad28f652ff422f7867c2eb30928e811fd3df85ff0d5d92b294d6215fb6b30ebada8d1b5d3c1)
(pk 9 23 0x4ae76161dfa853579f31ae819ce4385e4d738a82cc118dac6c73d288c905af02b4cdab11edef6527c574b126362f6b32962159ac27f9973ee291b11619cea70bc8782b9133c43ee1588f4dbda8fabb03f702d2dcc6a355333c362eb5ffc0ed2c5bc106de477d30d1cc05c1367a59fa1b367065152e7c61fa1ca5fb4fde71e5cf3eed6a6cf1675868366727c3a3bece5db8e413b4ef27da836d7b2c35c44385572877717ab09aadd1e9b5d8749336efdb31abf4034bc782b8acdef11eee9b0d3985e77b8e50a60f548552d66d19052ed3354cc0c9f8e8fda26706777350d8a6f786834ce5be1b10d5b3e1c9f94be2ffbadaa530871d38fb4fd05033db62e70f1fb33022b1d977297331de3468e6aadff32fbae82cbb1a8b4b9768b0c56516bc102d451b63176ee1d6991feea274cb9ded50da52d))
(br 57
(pk 9 29 0x33e991f9433bbb05660d6b7e9637e71dea698e8b73bdd821cedcc302c9904439ded568dccf58f19d269639a99c7de52ce6498ace3bd47bec504140bd66efd6497b94c0a55cee1d0cfa6976502f6999c68879594b7b5cd28730f6d6ee50d2854178d36b462265709657bfe3bb1bf4fb73bb49f69c8f11b991e812482c1b7bb2c28439ceca9319cb77bd910899efb68e7c2de3dfa9f566cb84f7b29da6798da30bc2aa58ce2df0bec16ffb59ce561183b233288abc73bfba2cc36ca7fdad82056d1dda62b47b0bdaf768d3e931b1178f4282eca47d0c9f6b19c27f38afe2251a13e69027b9bc8f2dc5af78acd6f6fd81b31b3c85737fc38ff62be3663bab642aea7d4916fb36b15fef13c411a46c5ec152cf7a37f646dcdff4b81b5da96d3a27db3ea36a6534d4352c3b2d738e2e50294ec4e2d658fbdd624819738163ce28756260a1e1ff829a4fa872b7fc85e924d2c25fee52dcc9986d2966b72bc1b1d9043ac2033a73ee27156f1ecf6cd3b7bb5ff037fa52e9ce7eb33ceb71c0539d05ccc22f589a66b34c15b478aef39d8cffb59ff339b38e9b4ed39e51c71a58dff35bdbef6a33ccb62356d3b495cf3988f9)
(pk 7 20 0x1ad66633b40a2ddcc6706c051d2ee9652f2f671cff7c0985e749b3eaaf7837d6d5af26a9617874182df6765a97ea35179577d84bcacb3eb204db4e9ffbdc2b43d8694ca7f06d21919ca6d78af768ad026bf75a6dcf0bd960784617fcda33875a90f028d4196fa5bda34647a6d3f9fe2f10b95ac732b0cf6af694fde60a5b1)))))))
(br 143
(br 117
(pk 8 23 0xbfba0b7239fb27d4ec161f705dd28b0ecf5860d8bf7344f3ff1cc9c1ec9ef28aa71543429fc7a5dffb0d644b2459a963b2cb2c1b3d0f63eac4a1c9371035bce469cf0aab46a7458f434da7724d48599edd05ded610d712c9cbded0e52b7b52882ef73b86a2ab3f04c97fd7cff8854fdfa6cfe123defc15fae20b9497dc8f497ae2260de15582e373de14f6987dc5960d12fdb70811a6e0bdd1652877a2eb9b72559b8bc97cce7b66c62ae9181b099f389ed4fa8b0536124b759fc90de37943fc975)
(br 119
(pk 8 25 0x515bdbd1b3a8ac4a0f360dadca2ee7f168147685b1c439262b3d146ec90edbba1cb1e2a8561e87f3d16fb83b55c44a0a06f6f8e65ac73b81814772bbd996715b8afc8f295c9fa73627b897c977a47b1d9dcd2c33c72b6a9ee65bdfa67c79f7725da2e635355e39fdc529cac5fa34393da05fbba5287672bf9ab0c6ab70301f04bae942f934c9e36ba62e654f9f6e689ef2458e94f1b91a42ba8900c2b36bdb4e7344941b61c7235a1d433ef2b0cfef28559)
(br 171
(pk 7 25 0x87c86ade5f168ecb21782d7b4e9b44e0546c5acfc427b7ca5611bdce230a41aeb9e8a49465d6f1e5285c33eeb9c76eb875a6f7c2c5c52e7c1588245ec162d125939b9799e0df68efc6923da262e5efae055bcbbe5cefe1817f037e5a6053981df6e6a78fade5f20b047656a7)
(br 115
(pk 9 29 0x288d5d2f73decc5fd317c4f492049352b7dd288ee6a7b549b46e0e4a73d89fd2e633ee36c95987704f717bf7343f4b9d3eff8ec5f1e981d35bee82f5249b38519fa5f05eeffac5841b3fa4df8316e84a2ff5bb711dfdeb1c850719d84ff9d84fa27dfb451bb7bc0ded3dba63bc1c03dd6dc73a94a7b4b4536633e09252eb35119d845affdbc5f7b563b89cf84e20e75b11a5f89b10a37ee33d7c1b3c74566d328a37ed49136e3df9037492d4493e7fc9c6ee760f921563eeab8f54e5f059de5305eb703350c71d119eee99d25c932de6624c37da0e938262a82f9f5cea2e23c7093fc6cbea2e73b157375fb98f2c11ba7d661d38e92f19deeaf6124ae269b0dfece2969bdced0e9670ac105d841b19dd758a6d04f6a6cb389dab88c6f19c81612daeb0421e776871d9ce7536272f96cb7dd17def53fb419c7536d78365f2daeb57fb23e8258674b97785ed254d836a660e9d11757d8a850942dfcba5a617bc0e1797da69767fff7959)
(pk 8 27 0xcb6a0727e1787bed5880f7b033690a181c8b9d44ad82f79910f7041c0dcb8f783dec076d77157037267d3db15401f2daa9124177b5d73c6eed7670ee07f77397ba29297031501cf6b4f07c8cb3b8ae8962fe851eb0de40d9683ebfeb21ddd26d7fdf6e0ebf69b67034bbdaa29225dca47627512141cbec3b4de311a2cf7ffc3775168855275060315b5018bf67742b4ffe876838545e3bd880c75f789083e3f101917af3fac8773c7b32d4936862c29b5820db2c93ce753d305eebb6392448439fa2b924912779f5102fb1c779f369fc9c77591449cb360c91fd16bab2f7f6a51a04f4427178b5ff46d63986245923217581777f0d5ff4ce17dd1553eb67236438367d293fe4be3b38e09d7905cee6a7)))))
(br 117
(br 115
(br 96
(pk 8 25 0x263657bdb82e24a2963129b564d357b914ca5049323daa14596b3db45349f7ab896dab97caf4282d254674d37b6263151e3427e6cb685a09b3f3aade9a920d9486d9816a2f25f61c6f4e95effade852e86d3434f6490dc6849a8ef6d7b4bea188d46ac27ee95e358d826acab5bd626d538f63d8c5f4a558e63c4e590d81b599b974b2d65bd9f96427f6d123ca257ddff97617de47a6c39ebe08272a904c1f6bde3bdafb9eabacf049cdbdee8363a2c8d5a6af27d03f79fdee8f1ff411dab2340eac86b4d55514b2dcf24cd63729a6c0cbe2ce98663935eb8a5efc4f7bbe1)
(br 146
(pk 7 19 0x1ff08fa4eb18d83b17bda9b9237e22361bd3059e41be21a06774db19ac6e4a99b912b0fb8c269a917c281b0d032d82cef42bffef1363da97fc95f6eb819dd9669bbc49f6b790fd9c53825d7fc6dfcac97b53)
(pk 9 31 0x18eed66117ca1fed64fe8546c1b138d6e40693599ec40f5cc5178cb3b9ed4c770b9def7ba5ee0eb2f4c58bae5f3b9eca60bbdaf73be68af6989c4f0e84ff6a438f369a76f973c52da3694b04b2412ee13198404c2ebed4463a170abcab8f6065eeffb05cf69b67f7919874c6ef3de18f0aca98673de8de1773dcfbc2e92886fba0bf7a69d6c4f518f085c5dfb05dee7794defab309d43b720874efb30b345253ed9de39deb311a6987ae69a7c77fdb6775dc4d348902c1ba1d70d89242e5d51f783b56d622d6545eff6b519e579b4177b56388c4e4290a7ad61edece3e4ba1b1b4eee403c2779e3e0b9c736bcb9e7144e77f79efd9c5d6ba6c12937250b2671ec52ab9ff4158eb78a5ab8bd4f537033bac459ddf79c5d4721d9ffb350e1671557e3e8bf6f05ec515e51cfcfe5dff8af5f18d8ab20bd666e598af6b75c22efbcc519c2fab06396463a38556234d7bb07da34f798a17bed35b39dcb219db4a6bdbae35b321e6dd3675256589)))
(br 103
(br 161
(pk 8 21 0x6b167335611dd108d8c5b9a3533bc97e94345b45c7857b1a2f0cf204f8de5b4efed11ef7ffdc70a694f1f515ece39a8ee670fa0a96c1f453ff9e3ecb36cc3c76eaa148f4af79ab5831c6747f8c762738ef21b23c388be3e432a2f799f8eadefb659a840ffc7645ff257bc7d42793ef8987ff7bdc50efe3fb419fc5134e3fe1792aad0ef6a682c541bf64a49bdea58ed8f8aa18cfba2f79ab3f2cff54b578af0661f4fb737b40a8f78e1ad128c5e08492b9)
(br 113
(pk 6 21 0x9378c33f3ca196a3745b4636e376d32c5546d2711918f4c38aafd9c57cd8e6e39aaee14dcc490aea06e3c8fa58d37bd5ef1dac3b86eb61ad68b3ee3dee36b546c4275c1)
(pk 9 28 0x13ea78f52c817e8dc171d876ee90b9351cb3c8cbc4e15561875d4f0acc2f6a816fc171efd7f68d7eae59f92679538423b68b78dc8de3c26fdcc6f6bffd778c93161dba20dad97ec2cf3ae6714e0da144ef3d77523c0a6d7b9a3b31bbf4211d9a1db64cea896a730e8dff0edc6efd232f78dadbc6126b58d68f5d8778c7f93a146b1acd1ae89e4edbc503ad62de34f9ff74db928ddfbf61a3c71a59a14936b4d109e38e7de0ba2cf717a98af6a29eaa9e45b57b8a2c2f714724da9926f73fd35d21b154a72ce163c1a8aa455cfc4e8f15e6ef21b2156637126cd4de529ee8f053f5e3ba88bb323dac5361e89649720d9fe35abcd1b53a91e0bd75f34c73e5563c94f742ae46eab7fd0a790d9acea2796705b0d1b78e3cebb567e393ae0a0b7bc1b257ea8fd80faf362cb1bacdfa170151be90d233dcf14ea5df745a14957d7b479634b0d6cee6028ecbc8ce6a3b4d535e2af63719c0b1542fc5c78677711a2e75139ad3fa1c1dfb45fbde0d82dc9e3153b8ec9054329f2ce1bba97e2f3689f1e5f94fc80be3c0a7578e3b729bc49b13c763dbedd2e61cb9feb2c670e89)))
(br 109
(pk 7 23 0x489e2e4e3e338a5f0dcf4e3361bcf88c94e3dd652c748fb1029661d770dcf6de5e33c624ff02c7981645977e0a9fe06d96e57e9f645f7a63f9dca59119c27f2cbe78d181b72f1cdc464e28f42aebb6760fbc371dfdeda0eea633bf42f290ef8de59fa2c2a6d590dab2f758e375f8ff527717dc8a62e299f2cfde74ba8b34b1670468e472598f6b)
(pk 9 28 0x32c46c8dbbe3d36ba6ea273da88d34375785549f338d46aedf278ee42f15e17a915ebe1acf9dbd716c675bc0a9b2f9cce5dc8f5f9aa2c0a757e94892c8a1a59651e1a8b0a8f46eb33f87f5d20adb4c6177339a854355e1ecf94b0dda86f1e3b6d0ebdc91670ccb2cd1e05775f3a88f15f4b7e90442155ed62cbeba4b96b067aebb7ec46a3243390e4139ee39f64e7bb9318d9e7c15aa6daa7ea6bf9494b3bbd5aad9d1b3950948c6af732ee98afcb2ff09d4b23f8af16d753e9fd0b6f7de128b985f508331eacddcb28b6aa588bd12fac49144c6ebf75975a82c671df09ec3de9942c346d6f35153ecc62bd7c421520a96e4b1d42933ed63a52cb352e7db4e793e3bb90e62af3dc53625aab338a3d1a9cb58e7b559bdc17d9c724e23625b39c504836b7ba586ed05bae5f8f1c8e5ae0904393b55e373b9c76aaccbe7f608d2369995ef74d86ee4d6ebba8eeb3ef3deff))))
(br 115
(br 105
(br 161
(pk 8 24 0x578be1d9c77db43962e43e93a83451e22f45ef2fd0f4d399c9ffda513c7d365cfff8a1cc5dff61cfef18850a1a57bc9b4b641678a24f0d9c4a562515ba3d7e5f8eacdff3fe29d1f786831ed7303e4cf69cbaeb17fcee8533c1b2aebaa294a1dca868f36b6745b2a9d727917a1de4420c727e1c9f9ef5b2ce7bdcbd8710a86f2cfcec8b61e69a627af88fbaf3ed36706c2c5d3babc9fa6967792dffcf6d115eff8d63)
(br 171
(pk 9 30 0x2c6367f16a15f629bbde30366f2d9242c77fba740be9bde7dfb48baf65fbaf2943bdef4b7e3c695eaf71d39ef6bdde5f67ba49b4bb0bbdf754b08d5f363691f243bcbb2d3eeb819f3d63a5032255fb3c77f797ecfdda10e9895eb36660d479ec298f5f8311b6794c4999a2de34d426f68a42c53baf2949b5d05fd8ee2875229b1033198fbf76dc0bbec1838fe765d868a775ef13a1616fbade5d211bca1c97922986c941c9b40977a6f6d13d5ed413ec57bede4fb8f2dfb82cd271ba2eb037662945f7ea64c697607ed38a0b99cf36a961d69aed6652756a3b8ce9275cd33b204945e6932d8ae78d24786f1f52edc596ef539935339eed38fbc53b30e8a7e7df8421da914c926d4cbf4db2d622305d6c53a7348a7661db1c9b0686c191b45bf78cecf0cf442ecd937ef459b74cd221be8bda0ba6a961d06c94bb8cca5e552ef260e2999ed4ba697363)
(pk 9 26 0x1f6129ffdccf5fb4c76ffba6ea68367d9749b170769af64b44ff962e3bb44afb12cdc99170cfff410be65c7a54fbdd35b3a5d663b0b8ab9172f6e3d1251df2664f43b671ddcf58ba5a1cda8f59b0e0ca28247fbc0cd45ef47fb4f6b48be0dae81c1aeca8c3e82cebf6f238fff3de14a77f2c5b603f49ed41237930c0e4d2b4cba3029ff74b8371e7b51e97f7956d25a1dfdc8d897db1e5f59a685cec98d24ba678b738ee639b187b2b7f5059dc4639a99638f68d95752413ecce1577329b197a9b48233a3f4aa20a8bdcef38e23398ed537e38a9315f65350b6775def06433b48677ff4c33d980e8f7abda754bbeeec535d1d6a2f8764f81ffe47b19ffd36aa87b6d1b706f78dbdfa924bb469699a67b2ebdb447b74d8c2111f125fde76819ea76df82f4a87816f68ef0706401e4dd1698cffa7ecf3dab13547afc77957f52081b98d)))
(br 113
(br 122
(pk 7 16 0xe95935635115fff26ceed6009e58eea46b2cdd83b625da339a615da98b2db976944a1d2c9acd47b0331d2c5d49b5e774b92e1d359a6bec71af3ca43d94a96e79b6c457991296192290da69ac926f8fe2c1)
(br 52
(pk 5 14 0x3b8e87b9b492ae6a39f49ac6af7e98f7e9c7937ed3da9b8225efd4c53a593617)
(br 57
(pk 8 25 0x61087ec1628b1816d7fb56582a5836f73de77297c6ad0a0b9ef48bfb1a8957397c924fdba4b6af7b81d6a1b288364e2443e8c6760b996516ba5b06e97ef7905c4a43ae78f68cf4c771c51ae489f89ab4c6bee6d8afc14ba9659308587b71f78af0df086e3c713a7de31acabcdb1393745ce0b83609fcfed0ee7b65a14172aeeb82ca66ad6467a8de683a9b4a4b95e7bdadd43b73cf6d173)
(pk 9 30 0x248363a3d94c7b319aacfe61bb3144e0faf7b4c87dd1ad041725fda3deed863c495beea3dee2ca0ffcff9d9b3b6e1b9dcf6accd8eef6b193598af59a359b3836be2a9a662aad3a0ba494c3a947dabc43c3dd1590371e21e9f7ae27dbb6915e6ea70dddcdb8b273f5c6e1d35a5dcf2dcea2bd2e3bbd85957a8e98bf5953bc72eddaf119169b6bb4b89ee7ac4d2378aa859b4f9ed25e6d28bf593aef73aa15cf7dc7ac4d6690ea0e58bb592bd1b7ba481a69a91e6e3bb59432422cfdb86e8783a0c99e7b54c6a834b7126d7657b99766ce6ad3031ae6d15413dae49255738bbabce2a6936d9d8c8e8af411c49b714d2eb89b6b412ec5a7d5e31b52eafdee0ab19e1176c2af7bbc69b4e92c291e53b505a143aff9b74d936827620b09ac2e20a3cb463232209a92a1536ff9ac9c8f266c63d90f1ea9cdb836f72c5291f364fbaa5cc6688f5bb531ae7482cba58920b7bd2d853af7fb415f758c42fb39e5c27af9759e851043653928de9b18c2e3c1db19dd1e852dffc31e9cd12efbc2f7d132cc3366a1dba5c947564bf5d91eb24fc82774e8ffed73c883ddf9b58c98a6b352dca6f52ff2d62374d0a66bab1dc1))))
(br 109
(br 140
(pk 8 24 0x1a68f770662765b4cbe3bac97fd7197a6a4ebb68a4deedef58e1dc0abedbb55a6cabd88d35fbdd1b2d82c1b4dbd6ecef664cdacbb1b8a7deedf675348de857b96d7ded8365dfa9eddf9639391e167ad12ec87558d2864f6d4de5d77dbbde528134cdaa976ed58ebf6a65b222dd76ee5206fdb1defc0bf507bcea25f359653e9761d0a3782e6c1c2fddb0e5975cdaa2b37901ec53652672ff672ecd307559b5ee3a658697635fa9ad2f6ce25e2fc697eb1e5e6b13e44bbf1daa9edaae7ad8e5df93fbdc3d03bd66cf546d6667032368bc2ff3bb9ee3a13cbc9)
(pk 9 24 0xd6babe73a4b0e48a3e687a5a4be7eb10b5e67c0ec9d9c17a3df6bb1b05fe992f189e2d3f89db3a5de42cf2495f721cfa4932ed9def6780e3592999cb675f9f6e6e705e076280ebe2fddf705e72038d5f8273913c5e9ae75f9abae9f36ebd628131aaaea4cfcf52ebda36232c6ee49fc3d2d2441786b91aac74d73fc89f6b3325efc731e0d1fdd7493d7bc76d3e8f771e516d4efb387be302f9a798f69a664f02f1a275fbc655cd5486c5339baebf359ef346dba8f07a2f4f8d589e7674cffef686bdb45396e29bf69ed0fa1db773dbb3a140b3d2682ec4cf1fc7f270d85f9bff1177706ccb72c3b18352e7b40967a3b6d9d62cfe8ac80c9a69af729a5c5e355bbda5d9b2cbae02f78eb73d10e53097a8c27179e8e965d74f838e49f8f525d77b40fc4ebb5877b4f2e3cd78f5b4533223b66659ca7d1b599b5d76ce6eb1097d553689d1b4910f5ecb12f10965e6ec71721bcd038172e395946cdbea511ecb0e03a69b9d51ef6accda47d88d6ecb27a8136ce728d8674b))
(br 101
(br 116
(pk 6 17 0x3bd638dc58e76930ee04ca59e975641de780ee791f78a04c07b3d883a728b6bc6ee7ccc07315ee0bec51ef6ddc5929aae2cfb43d46d6e1de0ea4a580774d2d6ee794cf8d9c75048fbf)
(br 67
(pk 9 30 0x1e4bf625b86daf2aed9cb1691cfbd2effa888bd9c764daa2ffb4c93739c71db2dca4be3deb96253b4927d7b78ec904eb927ea24f43837d9c192c5b38bcf553b1979e48ca4924f43dff8c43d0ebe68716eda9055f3f28c9d57d2194cfc68132dc7af5ca75eaf185a46bda1b6a22f771ceef6ce6ce97738afb13d9b3ebc3d5b83aa62aed30ebdd0af6c7957b4a2a948336d1576d8e76129ecfd73bd8e02f0d9ebaeb1ded2aebf738194f8e2886dcecfcea8bbfe5a299b38331d143f5c8f5b8bbebe44530697a59ed9d7534bbdea193dd573d4f614f5da4466d14c1901ce5de24d623a1ba9c19199df7e29ece5d03874ef05d1fa78225cda3a05fbc7277d32c48c80eef16fa1d0261a75f6701b8b2c6eb439b4691a3d0f5deec6d478c6e6fc1d1bdab89e065ff738f4d64881ce3a96526cfa6bfe23672fe2ee9161b2e98e71ca4b7058cf2e85fbcf7bba5cb7bec1b1224f69aecd65bd6c48dd7bdffa3846bcefd7292ecb496e539e81ac434a96d1b46a9697033ed59)
(br 151
(pk 8 27 0xa1fae5bb55476c160cd16726d0136bd0261ab17fceed0e3d5138967d7397b54b05ac5aaa0cc6e7715fff4fa88744f639c437a27de082ef68cec8bfed33b80266d9f7c40ceed796e3b2ebd999f893519922185bd8e41320af9e475c155dff6d317861ea194d7d21916e37f29f75fc7322713b2bf9c45538a62a2d0a0cd7d3e504cf4fb33fde495192443d4096385f1e45bde67ff1f6875bd334866ec82f3cf1233c9b4d25fa4d665f69f5c49678cff2c3c3b13d173bb672bc7bce7bc7aea3b728987963ac44381baee75f18785f0267bddc1a61f21905fb38f5644782e239272b784169634d30d99f7a619f743534eed303292f1f15ef2c3cf3ed187c555168705eb323da516b2e70f4c6e713cbb3524a3ed09c6ea18f6c2f785c59c15f1cbc95ee746dd633)
(pk 8 29 0x3a5ce3499eb25d9a8f032c996c0bcee491e82492bc63964825b29a6d9827c9fb820fbd63b09bc232c97cefa617e7d7bf09cfa6d7d39a716618f13ded4919cb606cd3597394f673679a0b80993eac5b3a66e78b3e38b73ec9dfae1a4de5bc5520b0f01b59164dfab8a7597b446c3a36923b05c1b2f85aac3a19c5345c2ea098dad3cfc0b9398566cc3befc59070eeaa6ce276bccf58b08bc73b3f5f7fc5f57aacb3178d34ca738c7acd2d8d2e750a6be368a1c1567d843da2e2512310e36fdb30b07de29d88c3ef29e7dc7675fd8e52ca65883aeda6bf2871edb1d2673d878c149aff5c721d46662accb1f0afd76f78da341da5b3cf25f1ed9a0ca145f1a8ff1cd55b3a3c0ef79673eeb94e61e1a773aabdede737))))
(br 93
(br 106
(pk 8 21 0x5bccf376447648432bb2949b2de54e725ed4399f9ade3294d39538ce50ebe24dccab7be3c3a144f46a6c478d527771791693607d77b42d47b3f7231b99ff392eddd70e8e5ccec75c3e833516b179241b1ebdc4f429cdd5ce02afb4a5341b2ea8b91db8427e5a0672604af73bb8168cc6f06defc99ce179dd8cf783637bfe9b8f23c9be74b95e1bc369d7d89e9aa25ddbdec9441b318a1ee9c51696e9b30dbc75644991342a3d48b56f28fd96fc8bc9ceb21b9bc6d1edda9b0f68f738dfae1d9cfbc0cdac0cd36513d977ef770d6ed1dc1)
(pk 9 26 0x13690cbbc2e7b671b937d771632064158e2ec6eee0af9b3bb5ea5b3837c47755c6de0c7873e6e3db46cf7620936c27be2c17b8b36671ab0e2b1b5944dbed1dab3370f65dbc642c9ec1fbc59d559638bdd2ec64198dcf606b36aacb16689ae96349d73189b7f78e972fa8836f7303c5765db4b553d8820675479a46e6db3b76aaa8c764467191780331dd4ba74dae9297b9ec74bb612dd36eb81a2d66374fae79d5aa905ef38ac6596a63fa3c1b44d2e4fd3aab7b519904a5529bae0ccf6fbc8f6b5ddf9ed8b2da6b3b591466c2370bdde388eafded9a0e23a52bb591665cf6ab059858d241724dd251773689b2bd2ee70bd565916f15d8f6436614fd34ef30a982e3ce366672c7294295e59458dcc6f69de2448fbae94d27e37bdc3bab6582f6049b01dd55b2deda58e72647b1f11466eedcc77167da59b22d2ab1663cb736b9e7b4b7bf32d21a2d6f410bf8419cc5bdb42f58e7bd646fc4c2bf78e714fdde617b5cf34b55c648b338d))
(br 85
(br 106
(pk 8 26 0x17676b2f0476a9304dca1c5955c2ee89d7f72d287478ef9f8cf1a03d78bc24faeda22fd74cd2e57c6c778eec43608dfaef1ca59fd8e60a3675cf41de7ec17b8bc1b2bd0abe0ed267d0ec5ef6b0f926c1aa417b04dc3b4bdf8a70936e39570f79e1d8aa24c5aaf16a6943bdb42bd463b5ef7490f6767ae0be3677b3f0f72c3d6d0dfc8ef761da594b164a25a5db92671d846e2320cda7144db6d8e16c6c2dcfc598cc37ccbcea16b3f4cd24593d5d7bb09ced34cdd2f76554663d2ae59dff511db0f5ca2615963069b9cef62bc42fb0d6130e585af26b0d61646de494cc0263b035fb0baee7409b5e2320dd38732d61e47b9c345aea3d4367d16a929613e0b4c0c357ec26b25e16a9ce2bb87bff9f163b0868b2ed1bcfa9987782772afef)
(pk 8 31 0x8f28b597cf65dcc376bf6aa6288f2c97eeda53e35966964dfbd1553e904bf6d05ff68c6e730c7dd7d9dab27152e8da3374a153e7398564363b5fff717d1b2bd85ac61cfcc36f2ec36234bbdd3af7d1d305ebb370d69f75db3bba9984a5a6bf658decc413b42151d358e51065aaa2878aaf693ef7926f1daaafc19a782770db52756aa50ebf35d9b2c212f4c5e2fbc762859771dd87b554bac72f9d4ed65b4855f04dc688cf4c9f1e9642f774b98b349f7fe58e7b1bbc75fb227698ba679d9cbe8aaa59ac7b7590bc0331fd71ae88c2ab8dd154a22f3486ef6ec8afeec9f756aa5b2997f665dd591e55fdef54dbbc3ba894afd4b4f906edcc52dee57b9b3f4fa6b672cacda6bf29611d))
(br 140
(pk 8 24 0x1b737353e3db0e4da7e595d391ed9bfb26e893719977de3b74c6dc6ea29bbf071da8546637b0e927b66c174fa69a51e43c6fea0bc2aaf78d0364a69b964daba0ea23afd94de536f79a5eed37795720871cee9b6dc174799c6dc8ff6a6b4d1669d1209deebb9e4924c6dee9a7441c43cdc7765fb6f793ea2f7baee7fb91e51d37bc82f6d6477bf1570db90f50ed781d742f773aa2abdb20b9ebf698dbb1450a65dd40988cb4c76fbc1ded8dc6dc6bdc8255c18d376bde3bfa8cf6639031d)
(br 161
(pk 8 20 0x1443b171460d0b4d3ba1543818a1ffe16dd38e1cffe98f45f67ef6bed3a732190fbf682d4e28cb4a1ccffd4e69b42bcb0eba4f1da630d8f790f50e1a55d5e7d868fb0cdebed1b6810e8cffda33ace5b0557aeba32fef89dc07b899e3e0cbf767dfce7d9aff68ce4fcab87707c2bb34acd7effa98e457dd0d038f50a2bf9cf2e79ae21ecd9cc770d0339f0977881cb39a735ef4efb4c29bff8f)
(br 175
(pk 8 22 0x338d1c8381dd56680f56e28d9466c1dbffa66dced1ba6d154a607397f126dcbdf1e3c62f28b905ea235dcd305ee51b037bc348c8d4290f34aed3e25e6d53a3dd7119069ebe3e0d5f72f05e5f72f7dd31c79b5ab96dee3d46c46e71ba897d0a9a3bead74ee07bf05e8f737d9d91b95391fff29cf473f1f0dc7a5db92f3d6ec8d8f48c8c7af2f6232cfd1bf18232cb12f7bcead557a85f1e9327c7abb0a10aeaf9875d55b8bedd334ba9a9b0e80f1e764e601ee8dcd2a2732fdb72f8d26a36ab984cb070d7bc464ed23d5706b980f341cfa23ca1dcf9)
(pk 8 22 0xf7214ba2d9b071b98c63d38d8978bb6904be3fafee5d7baf85b8b42b9598bc22c1c76f7c2a7ce5ce632aec22320c7ac281c17e17bc691ebb5582dd25f36bedef030d69b9c4ff68e6886e1df0aab0731875eee718e9f51719a7b436fcd34d0ce72d32fdff1a4939a2fb34f08e5342e4867dfb5866cbfcb23ce7f6b6e761d8e9da1da8a68ce1d06822ae713b9d20c17d15f9570d3b397bb98921ad361479ba7def715fa890b34851db9453404ced10f3b534db71770743b073b9575fbdc078f7301db70c636ce7403c9748ec97b0eb0b18764f3ccfb89671b18dc79c8f6989e8279f796647c9546075d1b9ddef7e19c4fa21b))))))))))
(br 109
(br 220
(pk 7 15 0x2e8369a3b681327e49335925cfe24ff618b29a4d138704f4574ea852d82e8f3f9689f58c9f24926f91ee8700af273d7aea848535f7566d4d67fc6cbda36636a836f6ae89ded9ead5f201f96a096d2cb9)
(pk 9 29 0x22e1a0d7f8e65c438f4d7ba8db423ae5a2e7f12eb86a04c76cf2b2c300c5e590d65b674ba04cce39b1776d4322c9190cf9f91b67e068b83358bfc5112ed11773638f4f2438da2b46da659516b0cf426bda84e72c3749ccd62b05baea175a2180ea2190978e36ece50ed1854421b3e2da7cea8d9a1cbd8668da7ceae409fd1b88c87419a99f84f910e3d0e42527d5ddb0ab463b68baf60cc55ce525edd7b3fb1c4db1da1c24e6f182d86f72ca8bb4f1d88f3ea725905e0fae58e17b59ed0f649d544ff35a3621e85a321cf8d63a147ad10dad9f8f456999439d473ddb50c8eafd2dd972e8966cecb9f3f46991153daed2d3f478e679255c4ef687a4389bea464ff5c4bfad08f7a16d3dd451b5ec2596339d4ed6ce922f1638b1f43bd4ef19f5efd1bac4439e9b5b3848660cf25fe46c5abd8a7249395413f6f6cd41b13b926a8acd2f1a37f89c7b8910e052f71eebb93511958869b48bbc7c78fac8351e9af6b6758ac745c2a21cd41988c9654382161891c9589e7f9a887970ebd8ee41983ea36d330f6aa868ad62896f1a8b591b35d09e5a1cb46874b88750867eeda864232328f3c6b69258f12c332c976ef215567eb13d4f8d4978f215c9ac3542f1ba92f))
(br 103
(pk 8 23 0x51d7968d7f5fca2e3735a8d8bae2138ed0eb7b9598671530fc61af421969d3bd40a9745d66eedbf56475f5eb714dda6bd262cb6873a77f8ed75c6a939f05a769d56f7ea7da9fe056a9b46e0e75d3e972320e8e43b4e49a2e0bc153e076c40bd7346677a81dddb3c7ced772c4da5baccab83351167ae768e61efd4058f5b01c5a5933944c63702976d251b397b8e836e2ee4b2e32e1680bc5d742ba890ce6ce3a837faf682e3c24d6c4ee95d7e82a8bdd1b3f65cfd59298673d8579ec7476d335a1)
(br 106
(pk 9 28 0x5d9e65ef1dda698e987cf8efe22b46daaa35ed650e757129dde050bc465ea064cf1ac6e3a2b1773ed7a4c1d7718cb5a3eb80c8e295eeffa1adc73b62a88139f0e2cfbf7c73dbc5af05a379668c770ef5d0262b24d2e178a7af7abf5e3b43866118859f8ec659de49e9b5f34a6539ecfe8f748f3d32416353f95925adee519727e3618ebd9fd3eaf0ee57867b8e7e38adfa8db5e6b2bdd43a8ead36b65f12ae7937158d63a34c93c89d91ad9e32293b78d52d24d25ed95e8f773c8754c6b299d4679b9dafd3bda9edd1f5c4bebe2aadc3bc7424fc9b9ddb41ac5d6e7f2bc930aa9363ca7cfc57f97b45b95987bc60eb68ce7275c8761a5d64b1c68d457bf50a5d7263511efae0e9af6aed1d90f6b27b968d5261a970336d8156a1bc258e4cf5dd8ee263066fd776ced13d5ecb0d7db82a9b6a194bb682ab9f976362dce45bc66a190552ce97352b0ac34b2f74661d4be1bc63ed6ef6ba46e6d75c569233dc926217db8741994e7c65f5c97773a474e4ce27c0d95bb49f8f168572e0d0b67d6e8db5e4cdcba89)
(pk 9 30 0x3d9a85649bb58e8cd8677bcdd578b5ed7ba3697177d7a2fd78c5bb51238e6a77b116ee28dcf26a778ce7a0da672dc3389588dcbb6aaf4bd08d4bdbb8d4ed658c7e6ec6327efb72090f2ee8a6ced12678879f3674ccb1c6e17a66a7f527e591eb5eb12bd367726fda498337323c133e0a0156ec6bc7b5da89db1dabded1b9a963edb23d76a9cdc89fcb351a7ba4927da5b1cda9c8720bd7698e3d080a13d084ebc779cc693a236bc57c793c37390dba8b1c8f24c56671ba36925bd08ef6a17868b692ed15ee627e0a35b11ab93ab58315576a508f6f2c8b5ef19a6d5ad961576aed163d099c2f03314d6450eb712353b13f092cfe8d6878b1dad1b2aed79de17ba5ee35e9cda5c0dda8972517ba364dcf8f6d795e5927ed54b9c8d5adcc2c963b5dd4eaadfa7716ee635b54b8e756c46d18ce994da82824d59d751d))))))))))
(br 165
(br 140
(br 162
(br 167
(pk 3 2 0x49139be4f)
(br 143
(pk 7 22 0xd315dfac23d75b0e5b169fcbe7389cbe34770aea1aad662d34dd2dd3c225be6449dc3b998b442188a869abad9a67af181c9423f228d873fb0d64318d853f4c18b51b73bc9fcb6c9accd2d57eb90a4255635e54f9253ce4967c08b9f7)
(pk 9 28 0x52bacb1a287366dd173be1553daa12f699b73e4d03a996e26cfa537da68daec0aeb0a849644f49559fc9471c697ca6ee12ddbadfaa2d502a6dd72996ea7bcfa8a5a88990223a20786987246e80ff406ee6936ecb1866ea8bae37297e848b54f34c59fd1b3de6889853445eb7ebb61b4cdb7588daba489eab2cebafd03b9cbe5b9fc269c37e2d751b72f2d575cb753db23d0267e84cfc036d8ff16ba71ce78d9dc79e71ec0fbdade92c3cd7b847868b84f45e334c577b8169c4923d187593d1734dac3b08ede345d86a70af456f59164eb93a9cf4b355a6d76a66f99fd13de9d740ab67382d7689c0cb316a2f71a10ea7118ed8b7946deeab6a78dcec8b978b5a39f9900e3c814f89f04a7d4e3cee3d357a2a78a636b651fd39fad35763bb0a27be6903b4c34ab1fc4f3aeae2da63b603c240a8b9e4d0780e69559a624572fd38bb6d9172544ec3679c468ba8e187392cdc5a26a21a455b39c8f9223f9e2d87b3015a6072cec31da6a4cf9169a03efc6f2ce75385a27dcd33579cb24d07197a60ceb5b4f8b6443251caa1bd380eba0c8914fc45097eb4934e75161d6f61c5e19084348136f2653fb916f78d94e8dbbb931)))
(br 166
(br 122
(pk 8 22 0xc4d255d66d1ac4a6492479c859724e7ab17ddcc4316d6ce46d4f516b17cf47f27034a01fd68d94d66d1ac4d69304383cfe536a95746c9f97d66b13d8273f97cefd659ce49f9fa0e922f9a47b7e916ec6955cfdb31a356acd2b3ba7e915321eda4daeba9d4f2dca6d50ea7db2256a120946feb54fd255d1094dac7706123d8884af2412ae3db5446ab03cc42507feaccb392066a131e06bb94a9dce9f27e1da1)
(pk 9 34 0x9ec3ddf97b97e504dce94a46f56096c977be5d533c889dc6ba10ec6976ab68c35a9e48cf541148ffce4501e421a6bd636d5188587720744beaba8d9ce1da67a92b4dfb765583d225586ddd5db15ea2b9045188c3a27d10334c7231666eca690dea064142115dd73c8492a842205391bee4f3566d89e421a06472d58a3161334c1e5dac905d652238984ba6457db96e06bf7ea4324566f759c266979d875d1ebcb9ea78631b37c9d4e2565bfc760ebb9562431066ff5c8b578579f1e5ad6212999fe7765d106225b26a18b7dc8314c72ccbdf254fbd4ee2b9ec93f2f8d071c89edf1b845133ba85fcbe49afcef52f043e4e491033b81c22198524d4376459c12d9f8436fd314631ce3bd41b21098bc6fb7d31ec077b2c89edcb3a85c0dd146cfce38c77ad101eac3481d42a21b812ce0860510ecb2ae7374eea63984d9559327e2857c74a247aa04a6212cb1d359dcff13c4e51f2033be6cae83a64d2038d353918ec3202b4bf0cd9b55937bc904766d322c6966254e2bb57249675d9de1a498b094264f37eac59c9a79e557872488845e598a4a9c6e7729af81179858d857579e67cbb037e81dc862c3fb976f2d4f5a18f))
(br 172
(br 186
(pk 9 33 0x9944dcb2dab9b4ee59c7a5b2bc2bee235d964d639d50d6648161938ad1aeca414060e1202a2710ecba1fb9ac0a236aa540e59c096a77f8d4d69407ab07a6b1138a52fd03aed57e63deffa11cb64a1885e6f7aed423455ad96a49571b1c0d2f6197ec8218157689928f45a6ff9559ab572cef34cdf8c3245b10c56eca6494240e53f2f38e79bb95e5f2ad49eaab1a5730aec5f6b0d2c8ec2f22bc50d41cc857a1834f32babc992d03e85648940e259e7862106bfce45fccb646c893f6841a5ae11674dea2cca86846ff3c657243151fe3b6422bce7dc9bab791e7a62dfb88d566af51cf9bf110d667352dc6ede45855a62378de494b3868a71672c1969e3e8cb7c1ae412d27464ff2ce691682db6019686dbc0b920d39f706d582ddf1641914ee7b72daacf3778145b9916c688daa3152837d6fd1b31)
(pk 8 21 0x93298740a16b78c41d24c6816be67029dedf37c8b2b9b2cb071b732c1c8c2b89375ef844499541d89df83ce8c922b62de19248670d7bc4e31044762d0f7c0c4c1e4925e0537dde49702911644eae12fbe1a6195daba7c1d76272dace0676b01d5e4db909cf5be2307b0c9221d908b2621d8d069676195b077c98e226b6658593f4903ea88fa3a26421e1396fa337ebd4db5da4b4807232cb7cd4e462f9bce98a601eb79aa2e0cbc932aaad8744aa77863d2f01e9116d672f9020bf71220d08ad7fa251d21c6b5bde60e29779eadf37cf6caa60451914a7073befccaa2786af85a2465e5529c341cb606b5f98d6be58e3231c533b0a60e55cd2414c9158159c1a52d49b0394fde13884275379905eff7ab))
(br 180
(br 163
(pk 4 10 0x22836644ebd838695d4279e10919cd939)
(br 146
(pk 7 27 0x68cc4d613d9694db8b538f56223429aa8a45bbc13c1e4586396ebd5b093f5880c4839dc07aad6c0733916ab2ea51a03b5117fa6ad212396453b962b3f26b760698abc124ac21bee1ad969414df1196c67029ff42267172e4584b914fee72258b359140648d8628cd58ff85349e77c8b1a3d11)
(pk 9 25 0x4a33976209a640bf51a55c37629bf219a5661d06a28910ed2f1acae6446b1d31c316f844571225055f87598ade1a3c98f1619d672fe125119b606b90666fe5b5729874d44a6710feb83919afcbff5798ae530e92814d6641e2519cd627c39d74cfb8d68b2fc372477ca4f337ac4933b97cef0b4481989bf3212838d3512218838682ad5141b6f3ca643bee4299eaccb0698b7903310da6b4b325fcfa1d758454245ab26615e67233adec8b0ea8a1cc9ac07e63595c15f236bce2cf32137c35fe0a9dd1621bd82206f306efb5536697225e71ae9c7b716459aa0f96051098759c761203f3cee5782b83831299c4be603726fe1026edcef373c76b1294daad84e5a5324581d32372288c94db0cefd348efe77619eacf3bf085c8d31ba50dc8856f0ab2627875cbcbe21c570796722dad85766a2ced91380f1a10f3213da5aaf397)))
(pk 8 27 0x3480399f33929b9cffba5235453646218ed3352d904911467b7048f5f096cd4eed1c4d763562ef9e4ae35120d5dec5ab509ef4c844d47af31a0d2feed2845cc7f7a261d98fbefd73d626c84b92dd32bb29ea773ac427c815562ba84df311feebb9d134a4c9e842af4b97fe736614c9b22ba842494a6fd3bda60550d36bb46d4f3e27efc250a2de13fc0aa169844a7df7e80e9e17b11ebb91e8b6af4b99634d26b1e1d)))))
(br 161
(br 162
(br 172
(pk 8 21 0x3cad97ca5bf4e59c24032be5914f3ef44b265a9336f10e4865bdac438f4be5bc2cb7e98b60c25dc09ec23b2beae2a7bda64acb1eb815d295888709030ac584e3435658886928871a60fdee4067136916771ddbc27af97ec3de59fcc9492b2c4a243d1a34d2bc8a9170d1d96fbae7cc6ae764534cd6161db95d3dfe54e2f9685af7cca6c5d1ad2299b942ef9afd34d2453b0a35f1acd562d742c27bce660a9164fa70aabea1a421bb0b5d530b49122c2d4ee475c4c9b278556c658913d1659cb7dd10e452331)
(br 193
(pk 6 28 0x5bc8122a66db50ca1f988865864a318e02c4c2a652702ced5a4889e32c4be66a79bba7d970af58b4a422a7546d5c465b5d79)
(br 166
(pk 6 21 0x78b96454cca619631e73be9b3f0302cc8cba7313b86e4c9f84555f65dde50bc6990c256f279ced41a31c3977519a6d5ba1dae9ac22b7a2628d8729b2d996c91)
(br 184
(pk 9 24 0x1fcdb1a4a45e59dde310ea100e2c0eb1cee7fca2b99665433578aa701ee32f315b3167ec394bb376c278381443b4ca60df1421e2dcb4225693b9be16d296ed3313bcc899cb7643101f5cae656bce2279444e72d9222b9fd6f1d84462214530e252b933ef3f9ac07e65213e4f18379f0c270c41bbe0775c096fef14db8fead4a1892f10e1245c23e678f2bc8f162629b6d0236d9640a44e7792d0a19884626ca070c776e61a298643aec25e8b2706289e1cb09d86079fd16310d75aef7c813f25185240bf668618dbc94feca11ba78c8993d3b93c544c21062710ea115d32278269cc3965ef5bf398681ca6a178a998b265e6d4bf44c35627361c816aaf5245339418b945227ed8a1c4c953650c219b67b713ce6077a83cf14cadbad22da436a516799209dce44ea7092ecc445b5df3c5cb1fd132785f6acb21cbba112a2bd457eb97)
(pk 9 32 0x618dd350474ecbca4ab78b42a273a3204b351674aab7d95e2a9cdb5b23c9f1653e553b8a6ecb3f1766ffc636c3113e2d7662fce1771689aecb6d6f13d9f89cecca8b69087ad8d3a6caa0f0f179c438856f1d8b4262e6645d09a657007177446349d9741e770177d9fbc64a2236c8bd35f0576f96eb64a8bb4ccaa4f089ab286b0e28d9fadf322ec59fcb715cd2772fe184ff32a347b591473d38074f8735926696996e45618ae4a99f29703292ae5b6d33619e2acde3245951ed5d6c043374486b667e27bb2e93ccad25307da73adc5fc5393e2c27bdb4cb2ab26086067f6abad672fcbf8f6a329fdb68b97e7168458730e11189fcdb0c48710a8457151e4cc621d969945a9de289c31279ef2a3450611ca188b413966cf170caf813cebc9e1c4261e6659d51acbd765db6dabaf8c7326e669cfaba3b0a96c47e6187cb22cc92bc6c436f8876579849cf86152df91d78705bc311f18c51730ecfc4e06f2c34ce9cf3e67f10e39c10f4cbb5d48bac48d3847861394603c43e4db67922c4869288729d6de65ae6b43cb0fc5799dd6f0d348ecfe48888698af3697e722a2e11799a9a63b702695d005c8875b4432b78b92993f7a9228995babb6c43e86189681cd681)))))
(br 166
(br 175
(pk 7 26 0x14eca4c93a1485339221d18bf435333395703d65e06a189d7b75b542199088ae279de055b266d518a9e1329c1cd5c3a33d10c7e71946875a63bba5a645f3cc96c24f0e4f045acfe34f2b56843593cae61c991ad25989fed8a2193d875998dd)
(pk 9 31 0x19c2c62d96b1ded85ad66212a1ba6aa1a66113bbc61af57a709f9544a9884fa7c98badb749394e21cfb2cfc0d4303c8a217978c2a272ef465333264c9389ea1855fe993231f50575fb8ac778d62a7f21135095090a4f1e18b289c682a09e63759fa1327ea1bc618d389cd5330732daa84cb39b4ee1a2736c6d8b7f0746d9958ccf44c1e0dd5217260d998943b2aa13c95c6d98e2ce7f27875f2c7b89d9dc770ecc80f04e0f6d83e90e45b55669918e03c2fa84f01c1f0997ed40edcca2cfe1d35851dbc6caa31c4a992141aa37e81d4e273533cee16f0b9407bf88ce172aab3993032175748709a844399c22f28ef33d23b69512ad5f439883a5701c218fe0f19e7632e19328eb1867d31a776516694293eef39faeb1b615c3b45bc904c4d5331e97c4e2cf4f131d3574fc4fc2180c8d7a857070ce15f5769167278a369d129ce7bf3f8ed6f52f64c0f02f381948673b14d273b02f5598b44e28d8266fc788fe764c9e31ce7caa110570e90a6274ccb266302f3a4310e6dd22213a50b4eb38f499f212c39ac8ca72ccee189de3c343a53e099162a27a864c93af8ae33ee9752219cc709efe3b5b))
(br 158
(br 127
(pk 7 18 0x39c0f24d22ad0e9d657817ce3bd0cc369d399ca7279b661d13713bde59e2bc442d31c21c0ae2abc6bde2b8ed9ea2e2161bca2d430336c5a047a69c06b384986f67a9cd2bb4d8b3e980ddd19ac71172f481e2bf3dd01ae99e19fac222fe551465d948a2e3d5b)
(pk 9 37 0xd86e9023b78c7fa7cac37214afcd2a74d86721e455fa6f4ca67f7e8f6735dd69d3d702846623947b02aecd5d7772dc3a04f112ec7b770d24c0a5310e7377de2df5af7ba59f92605e20298e8b02a21138f6dee5e5313ca596568d08e130ded7ef5ca7f18ee2353f8e83d9a9886d255cdb5ac33bc19b8a29cdef02b3c734375abc22cdb45cee77a8699b2d2237b26caaf18ed8603f2e56c5780ca708ba4355e4550d1774b38ecca16f2c3126545a50224e43d766938ccdfa4a2d3ec8e34f9fa863b619143424af3de4f1cc596e3d7497e3c52c2f564c09607b0de365518e6919f1628d9fef87be9f29fcdb2f82d4316bade4b3b0c1c1bdd261d7ef527ecf058c7ca1d4581eeb50e84679b63c71303cf79e63c3ae2bb44b27e0cbd63afe9c0cf3f2e9d876a7ad06f8a03c244de456098c72cecaa875172d90374db6786dadb3f7394392297db607059fdd233a54ab9674a11348aec8ae2f7e105afda1de2832f578adca47ba69c275b03c59cce7485929fce53361bb88bbaf191576517546f7afc8103c34a70b4ccb67f36e8452734316baf9cc257))
(br 160
(pk 9 31 0xce19e3cad4ce142a216511fcea40b3d39cec10d430899e6a94605a0421db6270e75a56e512f36c269c8983aa339c8c578a14c99d33297b3d864811182188736c2cea733902b2f065e08684c76c438b42f9c33888a303848c283cde0d5266ddc0887658159e8f31c01c78ceb399e2d08eae3aeb4bb23c38c380dd652b2f6a89d4ee735567338c338705a6fa326144d366d9ccef4bce7a1094cf1e65079132b846b5ea07546be65738e8e703c817bd7b05baeb4cf50c223283d870e815be3d12f5884d3854913098e47ece44c9c0e05919ffc92e214cfcea8cdb03c31fc8f40ef50e845be57e18db0a8d35290a932948a3096a1b54620874aa4562152d19522464c9623710cd0f4218a677c314c95ccadf0db5f08c6adb15767ace3b7a1d955074bf2a7707ce2ce0f2c70e45cec0d8b211e8308348a86df4cb4c57e7122ee1d91849cf2a01f3e218858703e9cdf53b0a3c7a4cb3c9c29f9ca742b10e86231e876262d61c0f5bc4e3b0b0edfc220eecf78a33fdbca087138751761c2ab7b3f08d43ea86739cf4e0c2307963ea84846220524ccae702e9e851e2b8c55e23399c3ba19c0f5d0a8f4f1728c70d2503a663b79619b62df3)
(br 146
(pk 0 0 0x0)
(br 179
(pk 4 11 0x1cc596e578276e27396fa845b947695)
(br 172
(br 186
(pk 8 23 0x4c894230ce23b793bb8233e87a2a1235efa2ca444dad38df3c5a734875a3bb2e46b42cb2ec1689edec3237c4f28779903a4f951612cf29de4438b54338bbb9797d7b1e8ed1622dadda57329171ebcd16358a92249dbda62b96f72341c56a2980da8892aa2b8eddbc33ede2aa757994423b45c5a59c57e1930f2de578a848f4954265996588de60555e48bc8845a3b45cb38f49596a16f987cc47218af088ae4a8bb7c6ad62d4c877e6486b388c6a86a7408b7e1919c555a1a041946541324d5a48842221c4c6dfec991c1314fc528701b8a25552f0f5aa40969bea41d6169ace1c8ce6b4caed16096216ad38b3984b4d2d358ea736c2196fe8c8a552331)
(pk 8 31 0x16c79312c5aa4a6212caa0deb6098a37e9aacbc8d84f26399e3b378919732ac424423d058aaaa1a131ddbcce2449e245aabb286161be6c55562186f2d33c48d389fa8c8c70287493096ae3b618986fe04db0b64631da61277b197aace5daf8219cc6abcd674d8f7ea814518deb6d5d2e7b2e06fcf22b914579c8d02b7c1c7be7d1bcb38872d8f14de59cc70ee97844d4aa76910b45722890df4e6afc094e092cf3eccc9f6b48990f568a333e8496d7c73118c767985a41bdab86fd5bf043244258ce9542fb2aeaafc3a12821d90223f50afa603d9ccc43b1317e9cbf6d3bea807597c4cb648b4ca784d212f50b0120c2c639022716a9ccf077811d80b53b4c21af9944b3e8399c5f21e22890c56ccf18e2bb810cf65e59c4f39afc77fb20f))
(pk 8 34 0x44b367116de9b5ec2fca438c25b43ac48be219b42219949c1f40a731870e0c24b796f151157813abc0f288703d2a3b3b8259b61871a61e5fca498b40e054a9ad12e2c896152de5f139484e814d83e9b68be50388d2a3b10dd9225a51dcb788e1bc8c201dbd22cbca519229a4e2812f776424cadb6a827c3d71a44e126d618edaa6dbb81495c811c27a1155f4209b61950e111ed5e1a8b36f28f5abbcb0c1f52afea7264da358a9434e3ba98afb78f45b7f4592bc95c3bdf))))))))
(br 105
(br 146
(br 139
(pk 8 24 0x185b167f249d8c9830d5f2fdcc64c8bbb92f7521dcf9678b7978dbe7f208f6f556aed75d71d9ccb6d3853c7d237e4bc63bc306abd4f01db92a19b77bf73274f44cc991ade9f5d267ed61a2cf69db935714d96f1a146eca529ff753caf143bdb9389caec1adb65925fe078ddab97d0ab7a2f263bd0b6603918f6d593c73de7dd3ee2f55983084a74e685f64c1a140f749cdee5edc95ec397)
(pk 9 32 0x32de3d31d922b3727695afe0321368de3c75a8b9a8978ec073fee7b83c037295773c8eeac4f0461472f722cedfe0882ceb1ce4d67fde6626a7d6f42aaf2c59952a544fd184bd16279ab2cc09fcee7fa547685ba015a3458ce8b89eab6583a197b4fa66ab2364bc6f03c25f748bd0d1627b19a34af4994ff019cf72f2278ee2d66050cb1672b1dfe7714f3dd2ad35e2a1bf48a5bc91c5a39f02bf4b7497be8445832b83dbde45113b9fd25174ab2c8de4c4f50bae6a6e1b827cf9dc2a9a92072ebfc67067f4a8439350d3cbe3fd4f4fe183bdca688b3ed5597ee237aa2c8ba2e49a81bde493389ea153cbec31a114537e8cd36232ac1c0ce65de24d9c41a366a75fdc0c89e45a99246c0fd32afde49adca32832ae6a379631a4a366a659a72f06726d7732e86229b9340ceebb46d96d302bf4be370da15796664ff5a61134c147fbf997dcb7229dc19bde1acb351dab77c925f8f7729fb557bd0b5af52bc438dccb16177931dbcaf510e7703c4f1bfb4f1d097ee603e92b72cd4672fb0d4397))
(br 186
(br 175
(pk 7 21 0x756f48902d3299ef429277e5568caa6c52df43074e58c9b934ee57328afe65db98379f3cff64e42a0a0d06102b35da875694cfe4579819d2bb9a1a671c9a6c6a11b8c77673eac4f4946e6cca03774932d59cd43119940b7f631af9bde451b89e628f3d1bc65710234f7a7e3605070689e054931)
(br 183
(pk 4 7 0x1ed3108dc82dd2a799e9f)
(br 217
(pk 8 28 0x1dbdea1929146837c69f44b658444bcb3a9d4f1ee4bcfb2338748aa1a86495be0c05e50adbc1b765d2654fbf89fa1bb9e32cef3160d4fb558e3284bee1b45764f77f1cc2ba7c61dc5cbe518b3dc0e7cab6a4f9a99f1b1de9e037bc46ab1696769ba5fa8b653511f30cfca630b62c8ad91b4073e4a7f53b2dbe9a452b86b3ea7b4c5f1a9aa76f82c9e116a5661d03bdc4f2ddd72f8ede48a896df299fd4f94da29bc9b97fe617fcec70dbf30d11821b2a2d25c82fd5f9bb84fcb00e42c1378a6d877ee9a59c10c55eac2a5f4901c8b2325a114879785a4f01c68331)
(pk 9 30 0xff3ba6a36f267a5543ee79889eee5a692032b9253f161ca54571199e8d987f8ede4f86f485732f9bf9873fcab3eccf9fe9c3398a074930f3b9fcff15d14f753d0c4f8316adc4557fb6410cf9437275c1f48a50e61e07ab5d29be4fe0b538ae8ba2c4653c924bfc064f3106a2f7c15dee658dace21cf7a72499d6f792ad7cb622b3c67bf8a6e48d81b96fb2c10d56390726f2a979a8bfa1b1407f33db80f8cfb869a43de987b27bd4abf2353381e810571d17cc3dfd5a6c10c2207bde7f69c58439cbcc8bab0b0612eafa4796af355667c4e140e8441bde2b81c4f329db10cc6e903ded13e0d6f22c90181e2d15745879a61d364bda6245a2e5b5f877ee9f50b7c571a656a14e629fa1bb916a722e7de5be6a11cb0b59e50dfc06caf7bc525143061a67ef9b2b79878b08649437f7200cc7c6d1a8bda921165a9c058b50d7c724f9083e9fcf7ca314586211f22d13c315f045af980c8a037bf7cbe6cb2c6c554f))))
(br 162
(pk 9 25 0x5717c0e5d4f539da9f29517bda6291a5a37c73fb7047cd45a65ae5e25e7f4a9be7663209c71ba9e3664cf738c6de69d6f0a9b2290a993973b815337586e22109cc191621df38f9d68ca076fd385517fb223776f50281dd6375bc0f03230b7e48145d518b516d33b88cdb3fd3c3def7a7f93fb97b4d2e8b36594db25e1cf2bcccaa42c2105bac0e34f2df20446b781ef33deb5ef458682e882081f2fb82d9322995936c91b79f901ef91b63119db929e4814ea5e77e367f7c990a5464d163b7e90a2776f5019df72072862bbcc0ca4342d256f5589e5f9c9197c2a62ca63966dbb356f9cc73a350d2a558c5dc5716c187fabeb0ae0e2acc41e1daac8c074864146c9e748ae2d81f97c8d915c0531370e4c69e0856d16cb357909f4f249249359f3915c6916f18557e68768d88de69713d2416abc3)
(br 122
(pk 7 22 0x939649db93f8d2f82c7f8d8a74c1ad54f1169fd391b7950ee93f9d82d5a0ec9328ec0e8ad350c27d38a72c27a8706d5a36af15acf9775b0c7f0d4f8f68b2bd97cc497965af6eb92a9e8da9da735d6ff0a468310be6a7ca99684e90a72b511)
(br 106
(pk 9 25 0xab7fbc8ab2dca7f18948e67f9b2523150c571b9bf97ee679a87407e60c6499e467bbcd162329e36a797d27a4852495d87364a5e333c3af374e19ee798dcf916af2ecbbf73fcfe9f2bd4f05b0dd210b247756f767bac8a33ca72d4469258c1efa32e91492881a9929986b6c6ff70a9083b0798e6553a7c77e4dfeb27fcc37bfb0c3781e16539ef24c544e14a203a73f8ed0a0b189189b40a5c7b8d821759029144c2a7f05e099250a49230aa3640a263ba5e3c8ee892a9ea5e7b98e92c33653e856799493ee6a0b03d5e45b1b91285b3ee9066233ca492988dc31e5e24c292ca94fa313f28cfc5843bf8634f1fe3665031b8ae314957995a97b1db2d977c8981e428c7dcc6233641da2e492f70edc8d0ae9255fb9ff04c061a8b1c6ad5ebe2ec4f98c2aad4f1555451b1d2fbf6453cb0c5b2df01e5368afe9350c5c9963697cd)
(pk 8 24 0xbf5d81e4bbb9fc8a2b8452afd758dcb6231ee465cf64c764cceca15d25788cc5e58607b9bfd3986e28ada2cc4fe077ed197eb71d198b58f2e1bdd846ca8a18a9da3034bbb92e4bfee584592a7bc6e9c3df28997dcfe1115c8a7750d4f2bc6ec331bd5e67cfd1625a3175914c6e637c645dfa9da63588dc8a6781b197103cb6fd7bbacebdf1a1d044313b0c415c62b73e1aaf0ca1ab7eb8c97664d6fdc3121cf70eef68512f45f929ca60f0312af1989eb4f4f1efe44f0345862deda3a21a2b94a1303dfe2288aff296f81a2dd31b2c704f310df545afcd06bdea77ba5c22e2953bb2d4f1bbadfac64a67b8e995cccbbed4217a5cdea5267b0c0f3d6497d7ea795e532d892342c5dc92bd1b2351f3))))))
(br 175
(br 63
(br 137
(pk 7 21 0x7bd32d19cc990de230af4bdef709c77ce535bee83b372976c462b98cf73f024ce5b3f6a6998a5c73da9146ad218b75265db988aa467bde6e297ae7e61eb1027fd5054c4f7d888aab05b46113f9b562b37599c452de4e499b5eae7feb4c19eda715a914ff3229f770c68d4e60a0ee565b2aa532054e7f399a3231ee94f8544b77a9754e7f29fbc7f33a6daa97a1)
(br 169
(pk 5 15 0xedab36b4c537719c62c28f3510e8b7bc5898b9dea5bb9ea17bdc4571af339)
(br 113
(pk 7 25 0x24a8925c6def774bdf74e31ea7310c9c3a29e3dfd9629eaa5110e9e523ca3766892d69aba5d49c24de731ca42876b163f80bbf6b32fc7cbbe04bf25eb12dc8bcb292339a052ac74d40c6f114d68b47ddd18ffaa0e790f0e5588ab9a8e94cbab7296abac0c6b966719662a6c825303c9f81b555fe57aa3c0ad573389da572ac671a97)
(pk 9 30 0x3b974d6057bd1ed35f9daeb036a2701888736a2a35bf8d79e479c5b1b7994c440b911b034f8544e3764cbf8f78aa1dbdbb7659fc620575b4f0f5c221b4380c6811ba1d7bc21e35a70a733c77eb1dcf1fb32d473cce58d708d49d2e35445ac931e08e3cbbe210b5819ed8d23efc19e159e1d8e8bf21739263f083b4cbdcc37428744388ce6a2d41106b3fdf9410a65a346cc4935d73c0ced717bc0ad31dc457e11b99b44eeb8dc996a428ec161a2a8da8aad340d7f7423411387467bfb5551b83467c9837190cfa68f01887211ac44bb261e21f781121778adbae796de2e84468877b7359551eb1c9384e2bc6675f815a673368dcd52e36e5974c9885deb333cfe3bd75ac3391b4cba2273ca0c4d60b5994aecdacb6990f33ea80aca0cd3089abaed54f94a68e8cf08fbcab354d6e8ba34ce5bd8a7ee162188712abdf337b04088eea48997939248411e7f34bd8863defca053994b55d6a1b945104ee71ce69964c2218874932988ce72d0fe62932d14ebcca151ee7a5d85ef139ce0de369868e7e657))))
(br 70
(pk 9 27 0x7a2c4fc3511079de35f9ab49145b5bad4206990ebcc7131230894336e5e0d27935603c870dee41d59789e03d4650b8407f027f09d258c03f2cef3fac77025f75d6221d360dd579f486ad5e5b4c0ae2bb651ac74ef359a2fccad756bb45b3f2040a0789d5a0b0d5975634f535c656206d5f482262b99266c439ce1cc88a79b33468c7685624d1a52314d9a8a16b92f782eace5846bad42ad865cd516b145ad3443bd57605bfe574a5c11f3189773235b10c4fd2453e94bbb6856aa295776f53bc9f924c784454d6b0474c69a114831a67006a87849c4626488b734a62b8738418c4b7f980dcc7243a17dc9a1adaa0f07735426a37ad8778717cb637ccc3b7f2681a6d9e7ab1ab407859169bd202d3f851cd37dc1a2d93b76e35afa6e480c3aabd5b0a4c10ec394a469bb2dc9aab75c0f53cef2985e6b7e5fea936e66d7e8d6f72ddfabf299ccbf634db5535cb2c5fd6650bdd84e48111b557ea1ab54fa60530afc1834626b2b8675f7bc338ae7f7bc0ad361e98f)
(br 56
(br 117
(pk 8 20 0x3ca1f37f1ae4a186f72d726a73fa85ac21c3384f7853dd22e9119858a7bba4d593568d8358c1ab799e48a14c61d15cfee939f5149ad1b42a4aac233d98e6c99391ded57a98ce67dccf72ad226a77a4cd09fe26e996536bcc45115cc45bf2fa9ea174831c9cd8c452934bd423f79cdaae2a11a46ce7b9288a948ec570aec69ba601d5a269a9244cef036783ac60ac6cc8bcfde08268a46a788ae6d6e863ba5d6b03b772cb39258e396b34cb3b211b69a7aaa36a72ef48a11afe359f2866de667)
(br 111
(pk 8 27 0x64f28ce61992f9575a725d8a48a07e15d04318ae356d558c8a7d44622eabac214f997ce0e3b4ce36ccc90455dbd81d6f2fbdf940f73da633a86eb631579699f706769512de12e9b9262327eab7a986fc0e03a8a9217df95331d8a5cb9ef76788a39679da236aa7335afc535629f7bddcf69bad436a015bbba65510739923140ec618b8fbedcbaef69924c78473d6216499c07d543963f790af7319a87d0979b5d263c99757c63397f2adccab35755585d6490719dcea193b64e5ef78f6d554311b8aac520ed375b5467479c8319e63559a9ac4e4981b9d1f4f15ccb73cb703a1)
(br 87
(pk 7 26 0x205d23d9deb31bcb6ab0e95708d43765696f89848fbb9267a883ae647b0a4af67f514ba3e9572dc1ca72f68ae72935568daf61172c907d73d639c7114ada1151165cada734c8a073bd7689cb5889e519d569750ce68f5f7b88db8e503bdce5ceeb310239a31d59859ec996cd2a2714f9164936872a5daa71d62eb6c8ab9a55d766473ccac7229cd42d499f3)
(pk 9 26 0x45c7a5bb0cfe99aec86e077b32dbcbe655b0bd2ea780d1403cd6a28e50301e697ce2fea7b58e8ca3dcef735cdd3758e2d5c0f3532e192e74f9fcc6e97bb4dd61d11f966d0994a35645730635fca4084432ad32f139ccc25b2051e77bdeab2ae8a56b4def8db0cc26b292dc8cb9e32afb688bce234f807ca5b914232d41f42a9a2aee6356b0ef9cab7fbddd156babe52eb53da7e623ce66e6145313cc07314ba3cb606ab38a339c9a88a47d6330f1b2d88fe334696788a46431a24d516b25c8db1ba708b69ae403b7a68c48ae2718f39922912f39119359151b19ca6b35d9ab9faf96c47a8230df9d26f7a333d7ae3b6ac3776c6b027746323ae69b01ea9a6671247a67dd4db55d7b1c73eb99135ef56116235ee4a379532f7bdda6c33f80e0f24df902657bda66358ea1539fcec6ab775aa0d6ee57bda65b50bac0f64f08a562a74fa84fef7731272e7158988ce72d9))))
(br 113
(pk 0 0 0x0)
(br 84
(pk 8 34 0x778d47f9a62e544de6d3364c2f3b7a15ce8d96ee7b88a6e42333ebf1b28af73ddde7bd5b2cf3fd11b4daa6c4db3dacca21d4f7fba38e59aa2c167292634ba7de6357733b5463f781d6beb0c61d739157ecb364baef29a5daa6c7fd57bdd732350c2c6d189de6e7ba89bbb623558d5ad34499158a75ca7d5cf02dc5b222dfa6c6a671c9172c9ba795ef53dd77632aecd311968a76bd53e7b6f51da8cc45373670a6a7d7f95a63679e4caddfa2ee156f12e963ddb77862dd720608447de2ff59cef7bf5960cd9fa7d5a1152644a452cfd51cd3c49cb3127daa8b3640b995d318d643cc6d54ef6788a224ce98d9eb19f4f338d02a1a1192450597ca4eed374a2cc689bdcae0d19deee94f9ac6e773189d2ea746d56f794cd40dd78f)
(br 117
(pk 7 20 0x75d4e7f5ed6f2ded6651462692d6be75cc73680a99659a35a44bf35d8e1afaee4e7b0bf5d74d874e6d91ef77a7902151b9fd63ac5876f0d3ded9036866ba7995482b0a2b9cd3203f32df1b0d6432fbae922ba9e7b745f53daae91abbac5fa6d03018d069094ca5e667)
(pk 9 23 0xbba63b34ef45ccb2d7e52b1d623533a6c99698ce92bbd534f0a5c6be6073580e6af327ed55369489ad4a6c5c4e282775c1d85e68570237a876be6235bda369b88bea453762ff8ee9fc5ba2bb8a419629a35f1b46715a6064bc38a0e520603e996f9601f551881b884fe6973f8936c97515cca22fc928a2927db11418465de719ad30f72c9a457f6bca35854fe3117f57d677bde9779b4cb13bb8a4a9c62f7a5c1cb124e2c03b8f998d5a997bcb68bc25717613839636f2ed1729a9ac62bf6aa9ef3725d65975374c77d88a6c732d63aa9d77f32d6e2b8eed445972fa9f1e01ccee2ab0b77bc1ceee24d7114e145ca18914e4d28f50ec40399ff433aaf546dd24e3bd4932ff586713f0cd56fcda29060cf35740cabb0cc8a74cd35fb8bf4fe69adcda996aaa5f2c61cad36a119e3355cada33a86312969b4618d8876d0f18f3f2ee19ccfe18dc74956b932cb9cf1145467057293b644084f311b2e44e2124c0e9e2b8d)))))))
(br 189
(br 70
(br 146
(pk 8 25 0x391af6a6bdc9f7f1acce0f514e64fded7b92f5994d36bb699b40a08d096efd7bcc27b98d24efe21bf4cb131bf9634239e336a7329e51be539516715626a11b5b0d2e8d99685aa7f02a4c9a49568d6a926f69fd4e7151b299cd16df02bde6271451146ac701f359113f5b7b876e6dc46299bcafd4ab2c394dbb310bc63730289f270d68d2efd7bd2a5bd094cf76b7e6f8ce11e90c5ce57)
(br 162
(pk 8 23 0xc48132c8ca4da9915ca68a1886adbca6d16f32cbcf79aeb9b77929e22efafde4b8a469acb7589fc9f844a6df7bf282745a138e11fd35e4c32339d332d420a4d1d766f7597a6d2e4df0396d368c160c0dcb1679aa73908818fdcbeb7bcd6055bda88db914e579acbc07a9dacca421aeece3ace32ace4e61b18e4379c2dd68b383cc472f2d858f5454e65522ba64cbe64596751313df8102dfdcf130e4c9fb95544e0d933e2d93f7bcd04bdce8a522ce9a34f3be7bc3419d7362dd092ef7b53fd58c3ad3903c4da6bcd17caa72b613c923bf)
(pk 9 35 0xca9263075d6a8dcd86274936e79ba6ecc3c606fca7ea5dd694525661afd3d6ecef58917193a499607549f7167835248cb61aefc47ef31ace15e680dab59c16f26389934149b65e08b90bf59e898f08a8dad862353bc9cc2de903ce5a69a0bc3832b2dc8f6fccf24dfaab3ccd029dec6776e8539fb8e2a1f74288cc66b02b4c620b499b0d665946596881e67a15d2a7119d3ce39f924e1ac427634dd5acbc0a72c2610b3780d1167cf531a23d1cf546b850c63624f0ec350b9d4e42987e627e9145afc859e8bde3dad9d24615d8c77cd06a17dc6dcdd582cf7c27bb925e4d0e6079672ef547ba20d8561d5a1defd92c57bcf78a8d6773e9036148ca2933674b6e63187cb9a2cfef567be1488463581f564d39f77f195688de5167b9f811ac3d89ef28da6d126a9f0e4d272edfd0a0b1de48f493521b76ec2279222b2c621a079a513612674d4e73bf924de6dcef4bab5860b559ad67339e42303dd2f79876296dee7f11728ffe6ac16087dd2ee713de516a8d0a7fc23dead166374cd84fe046a92a103d7e521a63654bb54fe5b53a2ce4166f1b5ef3f8c5e4a6ef1cbdf4ce705df)))
(br 113
(pk 0 0 0x0)
(br 84
(br 111
(pk 8 24 0x7f85e8b369173e116ef288aa452b77e9326c99ceeeb031b3aa65efb0c93f893108eca7cc6b12dcc2619f521499f10c24db3c9db90a23a18b431f1c635b2e94b0aad1eeb7ebc7ad148315c6dd977f9c1193913f6b098c2c6db65870581f943b765a9790f7bd0afd3bcf7884ff566dd740c5733d1fee2ddeeb11088d2ec305ade3d35a48c595c7cce705a4b7dc5ef3f89fe7f37bb0ca9aa318852a06b7b544ef7a8262931f3aa308616e9eeb67b7ac6799d84bb1e6fbac63b551e2d37b0cad7b85b9)
(pk 9 25 0x2681ba5a611bc95d1305bdcef0463a6bba52f79ce59fdd2899def74ab5575852e451b473d66a524526fde38e5299d9c97c20c73a6175483659abb9d663be7b5d2525d55c9f3355ef354db26c2ab3b94bcc6ad7c495265a7bef7949fe456c80732c2974d9acbaf74d7496e524535df5d9de7f3659e3599cc68f1149f53b593ed59a11e998ce27796de5aa8b36b4e3def267a46b0b265fc6bc3019df7cf253effb9ee6b1b59e8994bcb0cffe64d269157e8baa35bc46277b4a7755af7993f7478de7b42c799f631b34e36b0baf7dc888774d2313375a96c0f05977131b7ee977bcef2363f8c5e551fb5be2d4282d35ee77a5dc89b11712dd6271c2f2294a69a830e83963ba3193a170bcc6fbf819777e3797724bf9acb30b1874efc99a329818746ddf79bde6b5635739ca5cfe6dcce5d559eff6a5cc21605c6c6779b5e5))
(br 127
(pk 7 19 0x734b818bb375dd246c938ee3427450aabc8f71ada1cddfccb79b2453132ce6e05e70c777f0f5ffed49702c3ba4458dae88462f2ca5fbfccfd16347fd5945b71e6ebdbee28d5bbc277f9a5bc8a16e51e8b2f13a9ccf8da57c61ee1997c9349235fe7f6b)
(pk 9 35 0x6b61bfc67e2b8314ddc3a392306c2fd01d8f5c15daf2c71e2c77d18ce1fe0e54773d38bbd8622395d3bcc3d5188d16c36a8f5d2ab735d89a33f18f018382b9ddad16e7bddef1a97018d667b9f31cbf87ada2c434468d9e9c50375cc49a1a274553916b51fec378da66d36e1d1df45d7056e9c9fc31f713a369735451c9fe9225e2753b10de34b9fd9f855fab136a540e311ebcec70e7cdd29a8f7ba8642aae7bae3d08a9d48512b854ff6d18f90339fe7f7bafcc40865968b9a8d6c8ef5b9eef79b71bd168f3dc69cc1b7ee37f8c4227855166a6b49093537645b4596791e855fe493fe68ff8d97ba73c9887d912f45ac77bdcf5886a94d139962222f965a6ae4b1ede7f092e31ef7c59dc6b2774bdde631035bcda81358e5b977b38d6fe039fec4ba6cfe6e79ddaf5c7f835c8ef6b058f23d6b927f193496b8d8e60d14062cf1b972f639b945de373c4bd886d9d4e7f089e37724a288a34c8b691673d70edaeb56ce5)))))
(br 84
(br 196
(br 160
(pk 7 31 0x3567dd03c37faaacc216d541afe5b8cfeb93ea445ff277bcc529482110f60c5dadd346c5d1ac3ef0358bee28c4669cd9d7357be3cba1d91ad34d92231d130320e58f7f9a3f54ba7f44c46d349033cc7cd1e635964cea8c5364961a3697dfeb11b9a9f3f81e2375b0c5713a5daa311d)
(br 184
(pk 5 20 0xc3996edd0881b7d2203414d97e5197faac89c85199c0f0ce4619fac7b699770a337bd13)
(br 104
(pk 6 19 0x34607876e6747f3a361673bdcf519c386772332f46673dd7b8114ccd2968c6290d94d41a6d2ec2c356bcc57)
(pk 9 31 0x229972459d7dcef59a13845ac6f4b9de6706c975ccf19d957ec648b762bb550e29e61bea426b391f6ccbded93f1165779bd9bb62927541db8ae2206194232457369aa0daccb1b5bd4ec3738ed5927224267b0fe6b3383c24446c3738de77b540f44cceb61dedf6a9ecade25f3629aa574c844671181b235a2978e98e8cc2659f3ea73b97d5794f6f468d8eda8653bb28713738cacff36f867524a88b541ac3873876f844f377b3d2a6d44c7b6ab9efcf335bc67fa9d6f7381ec344c223d95c35450d738300f9cc467b9dfc19c7b1a59cd5946207a542206d5087741181e1a6752f15c0dbee7828d87935617cced4f5332f0a331c9f9562b8c5ce6cb2267b7e5c07d6967467d655bdb0d6576784adf45dce6cac4b7ab6a9b6c881e7583979b1e6738bb1be6c506adc3b74dd598c98e5b39f732665358638d15dbe90cde35a4c2216f0aa2c34eb83ca5f4aa9d86cf78e19ed53653168cf5f111946b64777f738ae316fdd3267f2fa37ef84790615e7cbeb114dadaa7f3bd2e5b929d7795896e522d3f9de8d92a9cc4537737e6916f39624a55699cd4471e12be756522b94d4e0690cb7ef))))
(br 111
(pk 8 24 0x194c5089fd3e8b9ad9fa3de679832eef8b59372e9ba728b9fc5dcad9032dc454a2d1b29a4ac998977cde39aaa07be4d8fe71ed729a823fb0d369e7395cc353c9c7a559ede7618ce6353c5a03e68631e1ebfd7c5f971c5c756afcc3cb65b928c52e72f32b41a7d4f0195c0cd84a504f361f79e626adba4912cf76fd09d7d87da56aac6f2d9b733c57037e81e7b55718a23961ce5c7fb9ed1159e714a4ee066b2518aed7bdd9b21db9eddeddf975eb3463117da9f8beba37e443db62dda6a446a52e718b7cda69717996e06825d3536462df037b71917c6788eea9e6b6f976912081c662afcff407d64bbaf5473dd03c62cfd7b35a9e8bb7d5196cd709762bb563c526cbcc5adf53dc894064a52ec899e9f47a235bd15d6bb33c9)
(br 117
(pk 7 25 0x4629c781b57da039b5588c5336c791fcf33f2e93e514e66038b35bf0ffba0c9cf0a6c28b75c0c85ee419aab94764f1ca6d4bb364314dde35cb1aa927d4f2b96f3fa66f1b9ef1d4e3b63d3296e8cc261ca8b7bc7ae78e69eaddf1cf994eca9abe6fa3d16f3c31cb3c6a7596915a6f795b6f3fb0cbf3fe9e39f36b)
(pk 9 24 0xf632a4f4d5669dfbf534c3c45de57a81bf5c529964a627177b54794a4527e536ab0a263a34e699c34725aa81371539fe71cc69f2ae53cb8f7be3d16972db557ebd4a65271dcf36b0a7def0c54f11968c8a799f6f8a7b2d4f25ad2e0c923a571264d18b58cfd62e925ad2635d58d77ea789c8ce7c0136d759488cbf47be57e83251ae3d4ed4cae472523d849cf9c778d17bf2fa2c934f7bc7bddca5b8c7cdd74fbc62753ca52bdec2973fce4d6b74f2ba2cff249fe8b38fbe18c6c31e734dca9c1794ba56f7bcd4b8337c6b06c2975b9c5b469bae5745196e5a3f3346672ac75765d6f81b505e3cedef5616a71cb36b9e55ef9ea5b832de6b6f9ca2bdf97670937b917b39cf756f3f917be31cad57bcd37f9bf2ec375b67ddce72c2ad5d252fbc63d53c6b4e257fb55434b806cff289c94a8e5ce54f4d6aefb0c729ff7894c4274bc791e312b8f6d3cbfe635eb77))))
(br 160
(pk 7 21 0x2c69e6996592f28d9e6e639d395774fe3fcd3ccf3bbee61c797c37290b2c58a52a3699037ab2c5739821e34cfd6eb91bd303c491b849aab2aeeb9ec23af311b734d951281fc8be8f9731)
(br 166
(pk 7 18 0x2f8be77e51e9b635943d3ba35ea8bf56692ebfc33c900dffee3946ccf2f9fde3071c9adee7fa71a7168bb647bbfcaef7075fbac8a1d46c1a0d2a5edd72bbc9d7199dcf76900d4c0ec948b4c7ff724d0cf34134a22977cb916f9e62659fc7f0b49f74ef04348628d9355a26f799)
(pk 9 30 0x15634941d91299b446eb6a85583bc98b552a3b60862dba114cbccab03df8bd98aeb92f6d499659725d769c06c38695c38a6a65771da0eaded84435d63d6ac637e3bc6f2ce49afca315643bc9c917543b646c8a9c0f6b31919c353628cbfc9bdbc214ab76bf32785aa33aed6924e4076515def1e895abf36997f767f3cdadd2ed69572e1fe73769c5583938518ae9bc261c983b33ee038e54afc3ae63584bc91a4bc5a54ebb99e6d64bbfc924e657761a9eacab45bde21d5c55c59dc672516bdef2730b67e75b55915fb4c4f4db0aed687aa431464556c96326282def53baeadaac3932483c6b115f10aac4f64cb70a99515626b3b8edc916f4ef213830c48c4a6b3b95c7fdd353f8370c27d37bce624e52fb4e5daa49118f44cc2568d19ce5aa06bf0591f75ef35759cd135b25ccae4771d75afdaac23d7903619943b8d92eb614d9cced993bc4abbe61172a65aa37bcc46b6358356fba4feb41d115383afef780c34aecf)))))))))
(br 171
(br 119
(br 105
(br 152
(pk 8 23 0x2e975fc6f4e8c59315ac4af368ddee19cd47b546a195ecab136a766a4dd4f9298d4438fa2b9e77abc3791bd44fc6f7ba54eb9b9ece7a331bbdcf78dc90766c2b51970c75500aa2d55963da993f0166d199283b2ec087b6a1ed44c63777143850e6e9748a49298da31ec3d8cf219353b91433147dc37dd118369acb1231f4c6c9b6839365d4d83bd43bc4372e9ecd234f7123740f4298dea7f2da6ac482e626c97ddea6a8988c0f1286d3e5b7d8ce4ddd4d319a42e7105c946e95b3)
(br 117
(pk 6 15 0x26d1fa6f1bdaf579a335394c0c5950c8eca8c6fd25e2cb75c0c1645368f6533bc7a8a57463d51f2a7efb43a9b712ca3358e0a2ea293f1e3d819f1730dd2acb7eb5)
(br 103
(pk 8 19 0x1cd571eaa66f1efd0530202b691445411cf468f4568cdbb557abbb6604198dd19ca9dc3a9f40be6cda311da7d2c93f36fc47b074a6519731bd4ce4dd988a1e3b023a1792eda02a6ded4bf3d3e9e29b8c0b6f445999cd02b9e2d05ca1cea99b55479cf55c5337eb853f7511bc9f91b3718b994405b6e8abb61ec0a065e05f1c6d55c62cedcdb943976cea8f7afe8a1ca2b2f6866066fd3f4c633176d368f6307)
(pk 9 30 0x114e7e51154f15a865ed1cc333aee6054fc45e78a32f62f143fe8afcb3ee9fdcebb182a57d139e177a857742ed43fb98f280f1628731d98bb45517a9ef93650382eba623cfb575a4455d83685514a9a8f6bba734f73694c6396d5a9d47b4d09bf41b31884c3c735145598de933e58e451cc9f8a1cef052da88dbf68f6f521e0bacc8f63326d2d39a246ef109b33f1a5d3a8b72f3ee151723656c31ceb53e3fe1316c364bc93da8f59faa898c6f4a00e25543a369f53451d918ba62d7aa5c623dcd1d1152e3dba97634acd65e411ec87bd4c6078d231e1f4c0e46df643c745b0ab34ea3782d74ce5db898c0f36592693f18f89a5ed0c597fa9b06655c670bcf7a214c6334671d2c5ed975680658c77730ea6d7bca590d33562ba73c82eb9ccba0ec13579f6acca7ca8dc071ec170661ee6b2cda3bfd698b23a338d1cd1db9e33abc1ed64dac639cbd389bcf0bd7b4bbfcebbc933928cd0992e1b05ab57473e7963b192f6221d86594a7b4bbd329cf6954b9ff1b00652c946cbb0e81c76ded75d62150598c19a36d338b568e667ea98c794b2ebaf))))
(br 186
(br 161
(pk 7 23 0x29d4f07d0d45adefb1c7daa1509b4388f18ec69f45a6d5e1dba203359d29f6715e7db6f5422c5cec79635bd25928c4d436867127c45872cdfa0d76a2d561a16b41db3507ed1d73b6fd0394f95188c72586292d86597da4a857f11562315bd2aa0e845028e9db883b95ed818441d579292ad53a1aabcde1bc692a7fb3679172bd0a7f0b)
(br 169
(pk 8 21 0x1114137facca32a6bb490d1eea8cb60bfd817c326dcd04229c9237b9cd22108a6f691fb6493bcdb71033ec1c6728ca2ea76a29bdc9c6dbde7ca73dc063aa6d30d8231b74322b141b6318ca62443db1b4e7d357b8f7119f05921fb4454a9a838ff4e03bdb827b46836817b4c67f95fc4f6b6c955122f73fc379e6d2cc73d536834a914a60b01fe843a6698ff3782cce02ff64893c5a8dbbb8f255f6117160a68477608bbc534f98cd2d57b5820b8f02dee56a7305218171e275d88cc6da494d313ae6ba6f305)
(br 97
(pk 8 31 0xcb663fab74c75c50646e3b2a8dfa4ae2d9d949f5cc73378cf6a34fb67d8312366ad1de880f4cc33ed01cffee19e3e7c67b58e76233c6817b7951833866fd35868ef5a06e3c3b7ef93da0539b23518d66f9f03d6f111172bd9e569183afe05eec408d15a6fc89a311c7862abd621abb59a368f2536ede7b66795847e41d15b8922bb73630586b632ef55a6408d6c524d11ec11730d2360e0ed95c78db03fb8c676355acb1a2731b71e0dfe598ef4437b8f6f69ad7603aa60eca29889282a98a1a316ccdbbdb7e9a3bb02e351d31c86f6a441dd571074a1c4c1463632c8aedcc31e8c898368519c0c874ca219cd66d27ec8b78e8acb66905cdb7ba9fdcd)
(pk 8 22 0x1767f8ac1b8389474c6b35d8fecf6a8958b2a4d4aa4b5019298963a6226639509656edfa4d066a032ff0459e6dd218280af559f10d18c3b62b952bcd63106e3ca8cbb4abf5fd4305fb477e5268636b58840f16aa8d3f5d7b1589aaf6a31f8c9a57b3c7ff6b2bbdbcf691bfb34f2269dd874f6b5bdb36ce637bdca2737f93e8f924786c50f2236c8d8cf7074efa09b29133b6e244da83a0e599ec1d2102c4d519ec8197ec9a4174ea14db733df0405d3226a322550e713488ce0eda986cc7349f4908f9f9))))
(br 195
(br 151
(pk 8 30 0x1145a5552b2ac9188f6d30d3b9e728ff4d45adea70787411339149aaf02ecf1fe03e69254ec65786839367c079259e56479de079db0c6b7e302a5b2e3b01d35aaa232284521b4c8144c67fb136ff5d8445a45714d698746f26ada7ccf2049f33a269dd50b6a71d9cc0b340e971599efb6dc7dcd3bda70a11e5b26b42286b4c2aad3188bf5e40e7d84434c6154b922f271a703b4cee5aca2ed6cdb44d3a079a0b80acaa0ff6962fd1b9dc8af6cef656873fc3a53f90b)
(br 158
(pk 7 15 0xb65a5b77ed4d856b48f9a5683c2b69d395b7b1149b1f6f01eaf16c5b2ba791e737b527c94e56c786b4c0e4a4503c5788ac95a5946cec3786f8f7e8746e9d4929c44b60ba369a05d9e1b)
(pk 9 33 0x565bdfe0afd03deacaa89c460baa32050a25070ea36c99f736450b6b48f0d2bc564113bc88c0f0e9b685d50b42d874b8de0ec267fb983553566850ea361f7c6f7459b5295e77698154e922239f342281e3b6234d3eea3426779b61f411c38de152d82ee602c9bee1505dcdb77b74f13f0914df708bd53607da71223a32fef550a3796dcde67c456789a073fc811feb7c6d1492cb42b6432d545312c63c2275c2328ad1a360739e9f78ef18c3d36de973fe542dcb4a4a9fea1884952572e69dd623daec34dc2d138d5ad05d369716c6cf6a45870e81e3794e161a2292adefd0e95e227f8f7fb9ae64d25fdd9fcbc2b29e4b2568753c8a11014778f05d25b2e495e498509128c15f253d0991a3650ce685d0e36e2602a2fec5efee8264294f2bd954e8da16c773ede58bc66d73e3ccb4aac51e47f14661a33b54d2b36506e994f113b734c9925d3bec2c07122e6cf125a2bec172ead9980df6b992914e5e227b41ea1a666db0e39a4b188ed94af6edc0fd788a46379e3058f6ad5b42a1359288647ada74459f2055af22d25d6411a733c761b)))
(br 204
(pk 9 26 0x6bc1b513fdf6f70ea94fb319eddd8c60e06468c7a35129fd71d65de52a02e634a9d19dfe3eec728da47fab46630579c918d366aa6c0f18f44948ab20288aea595119c9f58c7b34f547f95ac60d8dc42fb2dbcd478a14e26bf51c63dcc6bc13d7f4444796d8c7fd108f754518c6a88ac620bc918daa7622888dc266eb27ecbd9d463f25916a500bd55997798ff4b845cc111d41793ef96060d23d36223aa3cc631158dc3647e502818c60e538b65c8f0b80a450d08a5c8431f3267f64b9d54ef20b8b4ff0b16dccad3ffddb7144b422796b05c596331536359cfec0dd68e222d58f13623ee31bdc1cf94408e3dfe0beda5dea92c670cffaa265839a39f15b1ec724a3a6f1bccb2731fac631e98b34445074f8d607751b6e60c4aa9eb13a95e9f18b5ef349725a65939b2d8e22a7cc633965a6d48f0179b2b63de49546ed96cc5f704b24b175318f60dc78c6a2b2cb0f7fa7efa88f05731ded36a2246412a8b24ee3da2e5916a2690c23cb07399458c0f4296c9bf758acca21b6536ecf)
(br 213
(pk 9 31 0x33c1e2293e4cdd52936d633d8d5b24539d41fdc33f5e1d228cf95628160da488867cbb4cc6ad35828cf05cc6e6a5edb7eb5e07b26c13578c8145caf4582c4e3b791241ee5e0bfd925fb5a71733de9c92c60d8233e598f0681dc5a65923c3673d53dc28c8383ce67d8ecc731ab688ad8f1286c1d678170b3996467b1902a2d584c1ee8ab4160dbcca64a1ff467d314cf1afd4b252f33c6382ed36320a851fee64afb9eac63fd09acda66af29f39836632cb2c7ce8e798c626da7cf6e2e153b62745b5e7b5aa92750d2562e5a7dbfc9f138b5a9ed06e5cf6dcf65f1c2745cad99bc70aa1516d79cf439cbd2aca9fa7129467c736318f93db592f65791b2bfc964ec050e81b5903bdd36cfcb2b445478f69565030392857b9cffb9a48bbda1605c264f86cf7a222ac9953ea7b30d3dabb2138f4a91ee64fd663d8b344353faa45c06b32e037f87b6b66c750b7b67b514cb66c3b0ca36d66318c166b789221b1e0da891e0a227bb3db7)
(pk 9 29 0x1eed334a7ded844f295aa5aa0994c9b3a05e366aad8fd9999c2a25974d90234915664a9b2052e158f01e47bdfecb66da2fda2f7ed6bc67267e6b4f20ecd01c677f914914bd111eb640a1546130b3fd7dcd0d93308ba8e6a2b222ee659678ea2dc7b0c922952caa306c812ef4d87399eacf7b40e9b30e3aa2c61fe0e3380bd15ed92a6eb15db89ee972285dfee7a7d94d41b92a700e4a3d8e98a53f5e589a63c8fe246d82bdb8b5feeb33468f58bef4cb36985cb1caf59a39a86f2714a1cc52051b5106d8c1ac7d8b554e7345dd48b8dc07455ecead9c070539a86b3712c75ecf12b4eb1591146ae8d917d845d1f17a8de3cda359ec496b1d01eb247b9bf44447a2a54f79a03273e6a8fd8c6a2767924e45a899c6f5e3fde4058f59b55764fcab2a992a79b1cc74e45c633b35409b5fa37983a054a81cee7b6366a8b9b6311375595ed73cd4168ae61ce7cdad3354a8e71753a2c44d0e317b53595cf53cb8c6b245c6767e592f))))))
(br 133
(br 155
(br 115
(pk 7 22 0x36c931a683301f4c25ec9a97b9fdc0795fe40781301d96464922f169745d83fba362331a4a6875dc2454874e7bae65fd8e739377fb380ecd83aecefea077eea25db34e5ded83b6734accc6419d01c16fbdfa5d1b31e10da0e0380e0ff7066c24101efcc762715d9dd62c22d79338bbe781d6382705b6d628d9dbc6c22d4b84b88e7167bc90b8a477bb038d9c2694ba2cefdf)
(pk 9 22 0x1aa070af455d176279f34bbb11af075d11bcb894c91ecc99028d89cc6eb94aebca54ba477e12b1b099a925dbf1db1eec71ef77ed87b2d613dd3326b4daa2df5dd8de5d25bf12fadf99eec3a6aa57ac0a1687d2ee19a7365ffaa554af2fc4aab6746759ec315369276876e8ce24bf2ff9f3a03c173adf65b05c957f34247b05b0c4b25ef95446c57876feea74ed94527097e5223357227f21e6d5d9c72294f7cd1a6a9e2b10e01f7dcec9caf0758dea7bc92ea482cc6bdb5708d9c330984adf7449a634946c5ab10bd9fbf876241ddc4554606419afdea637b6d57317ecb0cc6f790740e05ba3da5c8a33b0975a1e2c5a613dd2f7fbe038ed7b7e8f62d0edef8740a33b0b9eee5d4bea934e63d91449a665e137e5cc2e3bd4494660e24fbba67e67a223777883))
(br 158
(pk 9 25 0x175ea6da894d7ee24a3522b2c25c57f663bd6e162967ea27bf05c5f0640836276b463a9e4a6d9bcad57a89de17f87b3ba2b7acfe0c84aff34d79dc9562069abf354cc12da31dce4111bae48d02e0a2299c53d880c69b5354456ebb2cbadb029debb6f9fc9424efa6069191708bd106c3a9f3f7b67782e2b01bbf7f5d9d5c5d7d3096bc95e41c48774ad59515f9873da495f36690e9873f9465e4c24ddd17f36c3873099ce75a533a8bf67e7f35d35794e61ad408fea7f697606c2b60cf4e53b4c6f79ba693d8a76d29cffa61b2e8ed58eb1399def6c94e2905af353685f5a0706c172bc68910d78ca60d8cea72bd3a0b98a0d5b1ee68378a1e2ef39fab53af57b4b74473db53af25339f849f8ce52690ec91fce2d31ec2e6d9a1e2e123381c3fe1f68db9a0d8fe81498de5)
(br 157
(pk 7 21 0x39cdbb64ed7edf86ddc745713adf724b30b9ce0c69cea65f967ed3bd3a9765b53ad483448a41467039ce3a16bdf4cc2338e23569c27de984874693382cdb6c825c5626a07ed39d7edb8af07ca5fa5dee6d874d2eb97f623385ebb01f125c49fdd6d302cd8520deb38cd88aad694e817da6281dd726f552e6d874af73)
(br 161
(pk 9 29 0x273134c07971b65fcba743658fb60c6bc1969aa354189d861d97450de7302ac4be45791888d86855680e862dcb01c5a5219f2cef5fb501f7c311299f2944ad33bb81b2899d6c7a8595e1bc0b698392a132da74be1b6085a857eacc0f619b6e7ad351a2c7271bc42f275d6cd81a5d98d15696c658ecd131ceb97429de34c6f20536952b4b41b2dbd68a16fc44c1ee050989c219a60b84bf06d760b3b92e67352ef280de637f45766f81ac65f08ee0e6aad80ee6c342d389d2fd1790d25739b73c96946b5c096c6ffb14ead2da2d177ecb040dc4c43c2181b6910ec32b30e84e162342becc4dbbac383b634b616e1609b10d2e07a7440dd7f2b56d86078218a344c814bb0f7e9d3497f4bc425f45c97102352af158628d3a36d281b43a2e16059687f6db0ec30fa569957e13792b46d967ce40df95a0f10e2d45de5939988a7f2501affd88b5b61bed09b97d3c7981cce9c2d75a9c0c7b2922b98c2be0b7ec2cadbf24434d4db45e880c9bfb0185997978692933f6c0b6a5dd9e58346220709a54efbbbed)
(br 162
(br 87
(pk 8 24 0x53bec2f58acc975ec29773d2af6c07259a79bf3ccf3fb61657b6b3df01ca2f28bae9b77679737b69abf524b9294a04a26d45d162b05d340a971514d14a7296a7ba6b05175d1a539e688252b33354912d22734ad4d151cf26e2b3356131aa525db67ddd063fa882c0aad25355d771282bf28ba8a6937179549164c8c31181ca6af3034cd3af51ec0e7345a69ee2db985c0ba6c8c4d85c25f16f74d22cdb56bffd86a91ba65613ba1305cb607245335d03409ee571b)
(br 186
(pk 6 26 0xe74cc76c38edb97a2d1310a45910a87f9b6d794d2297635841a214d5b254ad449bf661da46da274e4d832408810b)
(br 105
(pk 8 21 0x26c4d86d694b98d7fdb0e8da9e4d833bccc069dca7f4a69d0ad688e1305c9b036dacc58f66b60ac84ad5f7d819c6d2894e68b169937dd69173982948588a036d15f92ccd29b2fcc41630c87adf665527746de5b261bcd2e79d395a0c7b15a0dcc7f15268b7c94e071b3ae8a4daeddc735d94a9f29e65dfd8df7312da6b46f23d4c7ecda6d88cf31535105760794fb9d3b85a6d858a68a0701c5c28fac8b8d15d1)
(pk 9 26 0x7c5d66d976fe02c1baeb329f36136b4600553d64381b2ef825f37f7712efef2c981b47344a7b82d8603fb609fc07954bc463be4c8768c1cfd3f42ce64ad51a6a7d84baf3bc6c762b4581e184b0b53834180ff54d1eb37440673f23af0ebb0d043538ad82306b52a0862b211db9c2afd952f7aa269a9d2555f035e70b1a03e553963361142c0f25ca34cd874e96cc4e796e2673a6f044516c5c0dad50d16c353b5e4603f28d8172a25655225d2f9a6894ca4a9b52fad39fd753c1a561dd38dbf30ac942cd7a9f71ef951779355353cb60b7944daa815aac26d257a9a97c8a0c2a7bf9868adf74fc462ba23260746d348a95e70b42dd6a75153c958646c194817e6ee16391ca3152837ac879b736976ee20cd8ef2aa7bc9d64be679fe82f06d5b3bf))))
(pk 9 31 0x11b510773c175d599b729356983b9cf1f73dea41357d8757544dbb6cd3df18e8ccd351eb8eb8398aee1283a8df86732c1cf673cabd915aa19744bfa6921d3983bf64ba525ce6fd5128c89d99a605ba5b1285d870631410b9d9365c4c4e855d8a332fd897ca483a978db64c2e57904060a36cc7f7159a469aebedaf73914a61d5896f54628932612e6ca5da55d6a3ea6ab2d2917d19aa6ab98494bdb69a88d58ba1424a72a0e88c1482eb7b831297f76489dcb3be7e6509579240f97176ec2e4cc4fc1dbf975d7b60cc9749f767e4aae8ec9c520cbba632c33c10adcefef18bb97aa7b92f919552b578380c1d4a690b5e74ced12bf92bed90490d4cdb80ffaeb12e3b9497b37a976ec7b512d99cc4fb15f74898941f26315776664f2c073deef2807bff5226b30b8ef7e8324ab2b2df62d7ba7587589aa945772c7f4a5db12bc1c77dd82e41d30ad2545faf706c62e329d2088da9cc59ea81fac32f55d3589cd937e9968a5db57a84b48d))))))
(br 137
(br 115
(br 105
(pk 8 29 0x9a7b9248dfb549ed9a4fcad4510dd936264d9d0897607dff153667f5bc629f3b929147b21e408ff18b677e8fa29d2a86210f7ea6ad3dad23fc2def74bb46c9f9768b8c8c512f77edd33ded3fb1c66a48de629dc9fb6721eba453bca6cb069152f764da20d633ec451b059fe670ffba57905a37a976c64fc22bf1d1eb7652457ba26752bd3abf0eb3cf6a6afcaf73031bf69f3c8b3aa153e99dd8e79605e5c10f7f826ceff24abc679b2486b55350bcef314ed0aa90f4cd7650e5dcb87492af0663028de8cf8f949347b8aaf151f495766a55db40d52753fc76f27f4bb8e59134d0b93ef25783b359e1490e7ff68a67f9dc3a92bf4d6307)
(br 140
(pk 8 28 0xd39a715edb5ea73db5228bb94ef9a77e5478c9b46e14ddb52ec17ea17f3e994884b6b345fb5f6899fe6b3aa5cda0b538cf360874c44295fa275a57a2c22a71bdea9a8503df60bc986722c93dd5a7f1bc43a4916bf3f95ebd8de0b089b48156a4dd28fa9a4bb7f8676b1a65cea341a9a2d2981e0dab52e754fbbcd39d0369a3af78ee42a94d698e293afc303a7198cb9ab79964e7f1efae379d4cb9f14b50e8ef3506ceaf6a7fedc77a88ef2e6d78fbde0e3dabf1a7f65902857d8360b6324fca68da9d240f08bdef50ea6cef41)
(br 175
(pk 7 20 0xd30d32cc59a409d7494d7f94c4108c2a77afe6e7e5109d439a4a4812cfae92414d94d9e1278b3dd40eeaa81ccbf55bd673e314810cef77debcea799f03b51b69dc70f8433e7eb7b193ecf9fd0a5b1afec210858c3661c1bb32decfe9c165ffb9f61a7fc930975ab3c230d9a9b110f7bb20b1bda1cc6751db3f6a3118c744d6ada7f1bb4d96621d3a6f67)
(pk 9 25 0x486236fe73ca4d51b1786975dacda7fb3f13f9168226f539d8973b7b4f6cd5f29ca5b711918d35dc6f9aca6735d8ce20b518ddc411a30fb65cda73e9c5a5f86ba9dd68ea974d5d11c906a6d7941168de6dd74eccf4d46d24946e1dbb86effd9c1d7f9accfd8c16f6b4653513db5a29753ba4bdb6f9cc6e4a71568d236fe30fb819cd517b65ccf17e5a7c6bcb088b42e3726ef82b7e770d78d2e14eeb9df6ff18f464d7bc1e3fa6c5987dc8dba8675d3c7d3e5df211851162a2342a367f859369cf74d5222c4e379045aa7739d5f61735f35eecf10a466338b220b28cb9c62fbba4fcbb9b1b81ef7208173be12157cbb77935ef931de62ce8fe317ba5efe4d99af34c49276ab331e11b98433c96f9b7771d434c936cee0bad11b3f36e34751acffa97c72f9f7ddd0e81c17cb88a038bdaf22cea971aeb8ed4e34f67bf2ec3505befe3273fe4a25f84f673edf0d110440bc91b75d33cd14efe070d08e321b))))
(br 111
(br 140
(pk 7 21 0x33b26a239c2c33d99595e03c59fa6f08bcf5981f2e5d0dab4120da56483a7596373558ab48a6d833750acc4bad25df7806dd4de48a2615cea88457708cb28ca8877dbb550737d8ac989d5a8ccd26a41d33554df71a40e5b6180f9aa235d30b6ff663ffb976eb0389cff963fafd866e856bfed)
(br 175
(pk 7 21 0x315d6732d885f60d9f65b06d459e126a05f7fea31fe86f33d482668c6315c0cd338e783c964c56cf5db0cd2d30afdcb60782d4319ec6fd1cf07924933815f3c1d136ce25d4b324ea9a84a9e31514d039a5a7c4d318bde50d020d94ac44ee374270a8362335bed1364d75c5fa0b6a8c4d2d3ad3886f35716311)
(pk 9 26 0xe72f82ea2ba71d3326c2423782c4efb32612379d5137dcb9ed0bd97aa3199cd7b5467066f1d96972f8486c1697627dbee2c4be13e7ee75996c2b156bcdbed613465b0d861750db3c4b4f355edfb0761506ccfbf53c176aafdf718d4f33ee862677f054948116a2c1b56b7ccf110426ea8cdee5b0dbf84410cdb50c169d2f84bdeba33c2a680d867126d5d0a8eb4f308196337a690477b557ebb1ab3c7518a74cec219d8c489162b63ba4d5d3ad3ecc25bf20b5e373fbadbe06f0b8bf4253f1d4170b01b75f79213f9a61ba88b3f82ebd8ade3754d127bd125c2455744a230b698ec12c631b58eb4f1ddd64bed73838ea8a6b10e2d92272503a265f73926e9a4b34bb2627205ce37986e85cba76d300eebee7b976cf7c15cfc2b2ff8c35c9fb126cc48dd2f6765d4567e5ef9c8225038901fde69ea7585e0eba2533905ef67e3b78c2c33d3c19cad245afb61a5c4b7ba2ff)))
(br 139
(pk 8 31 0x52a20b89c43ed4d79228dcdafb3b8ee0e7325df5d0a452fb77459fc977cd6414b82e4519d97a61d1bcf685877ee2683b5e7f5d61923da67e0e4910f74929fcd759fc7fbf3ef0cbf2fc86b4e6246fa49b51609f18ed8ce0ee0cd7b8de0b4dab4fec30a1ed7ba9ab419b2c0c82e03877ec074d066bb20551a9148edf59cc217949ba24ad60bbbdb6146c4f3e074539f12fd6bc7912172ea28172d26f16abded3252765c077f2ecce40b9d5ac21b1b49b73e7dd6d7a9d19aeabc06cde6ad98740f2d98aa279f704637f92bc94ff74f257cdb0b3c75fb40ac314e9d3c22a5dc5f7ed0e3fb4da33a7d4ad5039c501e495ed19dccf614aa9e6bb1)
(br 70
(pk 4 10 0x6aeb0288914a4bb124d737bd3ed3)
(br 151
(pk 7 23 0x3d8a67de5cd31a369553def2f66e2f1dfda0b82dbe2202feb670f7e40e6d229280bfed2e459a77614d8de7f5682e14255d8508b0b8bf40a0792da9722ac467dd6abedfae23db4c3a33b0a5492222fe4bf8c34a2b4963389fe761b5ffda6157bdf6601e4bc953d74468d9d5af1de6975aab4e7eb7bcd311df58a7c0a1dc1)
(pk 9 31 0x49fd343da9bbf75a55da59b8a0bb55792bc764c08333aa4bec4b4f9e9aeb837f6a28ced504feb670dc74f7fb60929b4605cb1dcf691524a4674dbdc765f6604da24b3110ab67367c8b4d969415abd96e2455bc2ad1836fd53a4b22eb3bc9215abca6cb7b591f50deb467296a7b7044d21ef6a6d248a379363bb6df9cf02fe4af679fa53eb0f69ecdd49e5368db2ab07de243689cb12bca432bd3ebaf19bdb1ddab4c1c3537c33e3b3041bdf0858b49974d58e7f1568c07f7255528edbde3d9159f8039aab962566cfc5415b1c25d2a2c55aa2173dd83368cf75d9159652d57b6bb38659f5cac03bad89cf0af2e54bbd9c453ae08275e01ec425e79d5aa771db7b786eb9b83df7e451256254acd1ed7b75ce2b5ed57b61bddb6b08129a97c603269bb8ee074592dfb674fa03bc68b3692a90bdaf7bcd9d0bd6297780e5a05df34c940a1d7109658883b8384f777c969e3de0ebb2292aaf1bdb6a9c5613b4c3d7578152b2bc9a6736b08ee0ed57bde338aeb9dbfcbf4d792bdd73a8754f33daaf68453e25eec0aa75d42d6b226adf73))))))
(br 139
(br 121
(pk 9 23 0x4e9241e5cb6235d058362cc1bcf0bdcfe77d85ebbd3ba4105c0a0712aa21c49f602e4c8abf69b05eed5973d59fbdb6ce8dbae410326959b572a856d320baef534acc63836a276e69a667bec6f5112ab7566e701d74366a9182e5b05c4c45c3652bf4598ad52dbed45820b3faef8c0528774dabf69b2817771ef35ccbaf20e1b79d746f7bbcd860b8b843922e71a762164cd8779384935a2eb4f04d337616ce1bae8d2ed14206ebb81607fd1149b66d60d1aae9b2c9164d5188f04b7aaf78d3c141031c0fe7c15382e0b35f58a09b4d3365c10bc4efb3b5ef0d4a86f9339dac5b5a568287dccdee2373cb63b9a0b56a9dd684c497e945f90b224afb16a365221e7403eb4812457610d465b4d36cd516914ef6f04c4c12bf73bf644bd51a75fa052335e770d5275e5934db7bd3a05fb05d1f6822b2fad75943688481d4e7f1754faf6ab2b2cee3b0d04fd943205848ad50d2875a6dd129c77d656e7e6bd9614f5eff9ce75d4bed32c0e453b53313a9d9fb2b9fc9750aa2cf59)
(br 115
(pk 8 30 0x228ce2d29afcc575dcf598331dd4967ea358e82f07017855fbaec98fe43bcb2aa51e34a9713355a0b0bb35acaf75c5aa7294e86afc26896336c22fc3ba224099b03b9cbe6910fd320e09762e973b44ec98fe94533a6b01d966ec21ad2e277382d7f76068da2fb44b66fb7975caf8544d7b11836124103def032071762ebdbd5f68b3f95e5d0cc74b6caa25f7348dea29b4938ceb0b3c23cf7071262a2c0ccd0e9148f52412bcd237bd54536ad05b98579db755a0b3082cdbb04a6291a1d36bcbd4ef2eddd11841fb4e7f14bb5d6d8520c026d9cdaf6cedd30b40e3c26dede7520e5d127b694b178e679dcdb090d25087d9d2e2768cda2503e4c450685bf0183d832bc2f33daf138a776ebba23b436d9c13219009b274e037359)
(br 111
(pk 9 29 0xf706f1e2d245ee2129609b62aa92aab15bd2374f5115224164c07ee7ea5579c61f55d339da1c5bcf4e97421e14ba25969473d88ec4e5b2665f426c3a74876ae55214565b1d97b038efec1b4e9db04b4c9d3722f050a3381c4f9f81b23c8bf684da30bc4e52af04ae9a5ce6809f7599b8ced1bad0985e52e792201e193f5a57b2cd220bb2abdc0fce6554a37c910afb15fc417909e34a072cc194fd34ecd1bdacf7a206f0ab4124fdcf7684dcbf049417512d97d75e6d7afcc12161ab453ef048314e108a2fd50fe0f0bcd640b0d5aa3d622966db20b0e0b96c5a17a9eb7933124b171ac8a4acb519d254453b27f68a41b0def633e5453827eabdd6731d925954827359b9ecb1fa42947679dfb8b4c0def1cfacbba224a212771097e6e4ad1bace76f3f4ce75bf56f4a849cc33e8c6e8b3e0b0eda54d2f682dc5fafb568fe99b053aad7d9693e8a6d8dbd339c33a2f59845e1202cebad2d9b710fcec38de9d2bf2a8d3957396dd6851682cec058b445eb043094ad6987c533ce771693aff444c24ef5d85e0943d336e88036794dd05b98adcaa5b79a7d0abaa1a559)
(br 90
(pk 0 0 0x0)
(br 87
(pk 8 26 0x3da0b5ed974a75d0c999db2953853becb627db6380a7fe780627dc762cdd46d243487476da6f68905cac1c4a3cbe0da9e5c0c29899503206f9c07579f676077eee949cbf9f340da2e92e281b45d2a7fd186e2b71169495b2e7b128ec593d81977cf496a8cee768d2f441d81d3a855d03032239a1d7b69773ab545d68d82dea9b6ab989b746e84dd665573205441b269db314676a9766c0d1b73bdb4ba4b3cf6df925ac4cdfa4ce3de69575bda76dcf030eee8cf3fa6b545a92d30375b057e37f226653f6454ea8657bf5d6bf60bda409dc0c99f3f2a81b5972f0b5163b6408dde4b206bfa28dbdb9f)
(br 105
(br 162
(pk 7 23 0x3ddcf9afd64d16f33bbf96d860b17c8988ef640b0f5e0602ac8eca1bec1774fd5d3dc14812d8a1cd832eb6cf7972efab4c0f8200f04be9d2ccccb4062153b97c2645cfbbaa4374ba6f5856fb25c2d75280a451d7bb4a2cdd38cfa4cd040cbaf79ec23950192fdd685f91b0cf64812b72acd92915ef75a74117aeb74c0695c327d969b69a7bd37ee0b7ad1)
(pk 9 33 0x1b605315ea57ade3b7ac762d7d8c1159b50a48b27331d36915c419842fddda872bd1703dd75842a452fb0d9f6baeb45db3836533d8436f2d976fc0572f61d6f2dce86ebb255f948b60a075bc76d38f1137f1d889fbabcc545ade5d48b980a070629e2e2b7dcb83a4a4661cb69d4b85e69ef5a32a8ed8fd0e9237695ba73f8949cce20e4cd28e78863d6ecf83a737581c18e79fcdf23dccabf625b3348563a1bbee7d75d73332a9181979949f655535511ae85e4864d1ea6210dbcca49595476bf56814c54b9ce130dd9559344dee9d1ed21afce22b0767e2d14c0e4080641c148a2d9f04375eee65dc9079f7998360f4f23373c7615aeabf978f183a501c0bcd976780630f50ee80e00acff1dd21085025d4aa5e3fc273e8b1956485cf7ad5bc932e0788dcbe6c16177e54bc0f17782079b4cf4f90ab5369223ba0db2a8eda5e886dbc9fd172159f74ed28fe94e167eb992a665781bf1b2a80f2e298f59))
(pk 7 24 0x2fda5ed334597de66b1b3cdf2c3254ac1b86ec416f701d17b7c600d7fe305bcd64f6969433454342ae9cd1b7b9ad63d69e5ac4bc6b7f50c6f7d8ad16f72040acfde6c305ab7c62cd17b45e921d6be0b42ac89782e21c6e9a33d3725ee3679a3791f5a8d86e5cba2c86cf1837e524ed9f0b417c2ab42cc2a362d2ecd56ca936c764c16777b8bfed12f46c419e15fc9f4d92955)))))))
(br 121
(br 105
(pk 9 34 0xf1d04d7b0a8365195f92aa77884912ecef5329788c2a8569f8ce7d3c76adba65bc69408fe8325146fde1377eb34266d0d22bfc1842ea3de0d6459679a8cf037be5cbf1d7df3a411330d1ed5a0b29bf42fd608eea6c145ddd2452ec9ab4b26797675cc39ebfa22b538c59a7356816e90417354b9d4cf06dd71301701f5b6887e99a68a035fb4fde5d1a5d922de4d8c7dbdebdbc6e7ab5873fdd05dee4a9297f309b9203a7f3d1778c8794e3b06e5c5333ddc67fd831838bb99ef75608eafe6bd7e4fc7743d933ddcdf67bcd137f692a5ec34283288d39f0984774c6ff017a754c0af705dfeeb8ff4a4984d76ba731de86407198336586ac71d8361618c7797068564ccf3f836b23b5a94e3fcfb59a22cb98e734d4ea630dca06d2ebbe60e5100e6719ac730c6b2d432e79a8ec06e64ce5c39f9bfa6936367980e62d1354d3f86fd8817d88ddc69a9d173f81ecfd3a1be62d4269746d347da5e6c19dca28da5faf04a77d82d2597466e78301889f72a2cfae7406828d8ed9332dcc9d77ad2cc48cd82d5a9a3ec6dddd2edea0b4d9657b7eb2cd2450519306d3630ef3606487b261ab31deecc645349a90497d3cbed)
(br 140
(br 151
(pk 7 19 0x63a682d4ed50c74eb565d6f26fd96d4f14be68de0b206ebdf9552e926dbdebb35228696d864469a9d25c2e897416973f8def3898a3913fa9e8521ee05932ea45ce84cebc393a16f31bc47a608674e783b2d1b7daec46eaad)
(br 172
(pk 8 28 0x6a1a439b6e7aed94d4357f6f1fe1ba62054ab5afba3cddc320a321f2a977810b6541110ed23fd77ec4a8324451bed865954d2ca02c1b290ebb356998aeb26efd4ee725e05ad9764816a745aa31fef3d32da4b2a8a306e9e0d2b12b7f2e25d2269b15ceeb7e94deb34206fd3a13a87753594bb4f5d915e61a4d629a9b74bfb8fb0b1665f2cbb14885a6e04815469d36c34b791965ce54785ea45bf6a8bf9b621a2de2a9d915bd3a55c466da6bd422d57e915b73484efbba6595997d7ed)
(pk 8 29 0xc21af753d3656f994c2124534d443c533794560df334902a7bdcf3207eca77403fdae8b4a640937dff49afb79ab65c7beea69b6fb4596c56ff01b876aa9cc5ba2b4d4b9fec996d0b099faf342a360ddfb33fb3dbee5203a9e5974de15bae161ff754130ef0b65beca46f07085222d56c900cdc070df0ab64ba95191743349b6eb5381ecaac9977ed649d5d0dafc829a5221c8acb5d297ae8f67b366fdf6a5d3677b549a0def6106b0ae9def7fd88bca2b79a9e973ab26c284f4cff4290abb2411e9bed2e7f914eacb493ed266c1cca2887774c910d984ff06cde038582dd68b7daf7a2e0d922977da146f495d4df71fdd667eca972efecb6db59e7)))
(br 161
(pk 8 24 0x8ad35bdf7959fa668b369f669b1855cea207d7b0c51973c6ed89d0d5a3b8b8eda761932d4acdf6ee850ad73bedddb63b7e86c775bdef4fa8b63015f7af061970e537ed50281c95ef67ec38131b4ca2a21cef4cd886fb7bd9f816c71cfed53bf80d2ecf02f97252912f10eb7bded3eb2ecda51d3291db7b6eb61becfd31929a53afb59917baa3ed076db697250d8bfd332a93ab2cef7e9a56784f69b5fcba8b9a495459e344ee5031180f5490ddcad37b0e0525429cca375ea6780cc6f7bad16fd2b52b3f029cd87ed11044cba60d80db6eb33ccb4e03fb4282dce7d9f73637d13ff92fca4d3ba0d4a5f90495e367e0dbf5962217f4445d73ef5e61cb06c944b2e7ea6cec191765b5068374d74941c51c2977bc14fb7329c35337ff3)
(br 182
(pk 7 18 0x34c6bac94d534dd356513f079a02fceea349a60e4fd8c0b819d4631b84ca31e169a749dbf26ccd4f410180e688d4f01b3cef65acc81f22cbd8d449513ad22e235f94c6f7399ecaf7ab40eee1de0b8eccf5fa36777bc5bce3ba506e103bf976eb4e85e6a4569ab544758981d7ec32e0df3)
(br 189
(pk 9 24 0xcb26936cc1936c665bbdcf26a896796f7ca01dad8e319ac178311176cc693abaf25b15b9e23658681e857d9bc1a06cdb373ca596fc071ace68bba9b02b0bf8d3bb29949ab0a6dfaee0b196861a2336acc17fd8da4261bb8d37fe712bd703204cba20bc4586f7f93cc6c8996fb4618bd0ae739fddd4e7914ead331bc94d3602dad34e7d131b094831cf1ada030dca3cb5b2da80d95ccc20a1fdadfac2d516bbece00777225253398c7179fdaa0b0876edc35940a7f2cee82d44e62b0865c07cfed7b815b1ae8bdef13143f6bbd68fbf6b298cd6c2454d64c34d4d27bbdeeb0db32cf4ccb14a5c1b999435fc4ed132cd659fdeeef0979da20ba15ce7f7d9be7d3cab51bad2dbde2b6bde79c1a2b354d6332e98ad0b90e4de1cd36565ce9cf0afb30bbc1ad37f01b3c060a379ccfb0b2fcd40afd3bcfe9d0df74122e2ed69a99fa945d4e9d39bc9a6f7a251fb16fb4cff3)
(pk 8 31 0x6111a6b26fb69816eacd24fda3e82dfa05d25f66e14139a45034eb4fedefba4bcd90a0b4da5c46c9f3974d786cc8134c078a6ebedfa246ed3361d4f662b05e267d840bfd174905c51b270a0539fb8ff39a1307268174a82ebd9a845e5d7bb0a064a9d1ec5a8993754bbf74d80bc2c9b37bce60702b3cc35a0347feb6ac96169becc3ef0a7b9fe260d0739ba816d3295d9ce173561057dcd5fd029cd049ac2f7a7a898ded))))))
(br 117
(br 161
(br 143
(pk 6 15 0x15ed356abcd46ffb062deafba851295fef3082c4de495966afd7db5e850b3ecf7dd1be7d873f9cbc25f1adf47da73288d)
(br 115
(pk 8 24 0x2e88ede50e2da228abfde6db2637a14b628d8713744345157b2637a1ff622d36a29f1db7ddd6794fed185a79f937ef3ded4c50a3f6bed9359b0f5a5d7bf049b13c785d3dafcf23ad306ebc89fb4f3eb4566161e4eee8ce416dc36cdbf8e245658824536e3f4c69b8fbbc1aa5aa96646532eb093f65df88ae2ee1b6ecd9872bd4e7759ac5e3233bf0bca66ab7830af299dc760dbc687819a3dd42463adef5079aaa0cc2f7a9dc249b52b129accc3c5a44095b77da3fafd4e2738f978d6cb315ed3ba409a537ef2fded4dd10a6e37ecb3f8eb1816f1a5)
(pk 9 36 0x6bc3b2ed36a9e12fd0e8ed0cfbac998c2f65ade1d0bee98d9378d954db96c6f65a055ed3169439d42fb2c6fa39f80bcffda08145e7f85aa35baf6d69a6bf511bd6f429461ae9f8e5393ea716edb2d626a31ccfc9e7c618e7d435887d0c6a7f2ed3c777102ea56fb5160b8f0c63788593ad10ef186f5f4e83684d160bd795aa74582f35f794f3df5ae5e999d74ccb5799e1d5bd0a0bc394f368901e699add059e3f68ecdb84fd9441bc25ed3d8efedaabf50d8731fe92a31c78291ee60cc3945f639b1834797fe38c6db4280d9e19c49a6b3428efc8a7ef68cad7523c8ca2773985bda16edb5e9f50c9de125db833a7a28634533dfc9998c07d30eaf635f9c7cbfa1a5446eb27e697db56b467fe2a25922baf534ade62a7e8a1411d1298b3ad7fe3b550c7c5fc57d3c3aca5170a6606cf11e91759d6b66acaa079028b4299ed57da8fbc229490fa26dd2ab3429d5e39fc2cba7f3afb46975b98d06304f8eb4d186c1adefb229b40d8d3bc72f1afecb33cf7d15d4a23c7b54d0b84cbd335254ce35f79b7091bc19360a75c1)))
(br 140
(pk 8 44 0x3fd6396f29e1eb8dd1368dfa6d9bbf7dacc169ad51191bc69e17953c16fb1bef66dd96231fe767bfb6514134c1637aece8ce618f4cc18ff12eb35799a6eb1a6af3cbb4e5147c583617595559b548164d1b4e88efc30ccdd15b7d9a86a6947f59106e5fed0f1fba3d4ecaa10e98de8505a4a663759becd7361a6a1bcd19f286734e6baec2a753dea9b458b5ed32c7b4869dd9b0b7df83d5249a7ed8f7a99469a8ceeb05836db00d1ef71b9a916fdd6fd7d86d68a7c9291edd61513a54241b30a2ba8d67b8f77b79e0663d841bd4d5e60a3aa3cd7ef)
(br 105
(pk 8 24 0x520c774182fde679342e7bdd47b6987596eb3bcd4f68ba6ef70858bef7d80dcc4577b880cbbeff32fcec37cb2fddcf51d39e1d7a94acdfa1575cee92e257b2dacf8b314da34582fdafb33cebef0e8ed0bb192565e517e3b68b717add39b2dfe256533c7b7cce273063726794a785c9f9533d0a5787bfbf70077fe37f8cf754934d8def9b1a36a670154f9ea194f9fe9558e372ae3554aef1fec51ec0545176fc17ef0c7ef7d836951ec8a9b3de0dd719c83660dece330a53645ca3d8e7e56d598152ac33ff4c06f1b4ca788ed1bb526cec6a71cb9668c46632efd93f4f4905a69feee3fca48a4d8a9dcd476cb738f)
(br 84
(br 151
(pk 7 21 0xc59a5d48a6d8419e1a95504ceee96d8c4acd2fe7e429f7864984765a3270abb1b1f6ff3e2164ba9c63c1d94ceed5454cda30774353821af699aa31bcb692be2d4fa1451bcdf75a2f91423adf69af5ccba677b9e6dccf7e88a3403ebdbd364aeb2498ded178456b6394f2d32ade2df1c2d0bcd72c17b0b2cd7464ff98a90aa78ff450b)
(pk 9 27 0xbda6a44af11bdefb50f749546cef1bdef36efd3ff95bccfd7c37037769e1bade7765a9e7bc19fc6768d4c65357bc36151aafadfcbc957f994354f3fd9f8ddd6f7df93e5a49ad117799f56a6c79742c243c28a5ed4bc8b4bb4f20bde9533fdc5799eea44d1f3616a2ec35d2289b7fe4cbf7137c6ff26af87ff8ef616d69e30b11e1ba781b7ba3fdb01bf503eb97c7ba9359e94794d835bd7b68d967f3b9fe0b4795efd50d16a773d5af3653b328488d0563d5a9505a9e9b75d66a37f696f5ec5a5f796105d8613b2da974adbf21eb782e56af99e6a56e8c8f750679a799669ea22cf9d54e5f16a9efe61af65f1a659d5a31d94f5f61bfc109ae15bc3791b3f18ec995a677a8ef67987078c59afd94d94d5e2df874d371aafcbf2a4795a3534db7587435bb946391f7e2338f6320c7f1fcdef7e10d96f19c6ed544631c94ff3bb2cfe7786708eea69b6347553c787452c8a3efc1deb4dc963))
(br 77
(pk 8 22 0x12614d54e327f6ba92fd1b9485a95ee5f9a4df22fd69242c4886c5be8639e76ca5fad08c192862a0d3585c772dfa6f2bf0abadfae7e4c3a35cd00e3ce7b586bac3a42035329ceea456f8d2b18c67f81a6829ee7b5343af28b9db99ef138364af70aa69aa65f6b0f92fa4becffa21fd95937bcd6789b7509a8d3cd37bb0aefaafcfec382cc2a610d6836855f3ae7b00bab345d5f6786b06fb3380a07cf2683abed4fb1ffd779b2f90dd7e6b7986d8e319ef713fc07f7744219d9f4f3ae61caf3527ba9ee6af)
(pk 9 29 0x1ab7efb898f6698d06ca4cf7b9a98c0436364df6f37aa4322099464d23773c63752fd9e798cc67b518d467ca27b17c63b7b5807b1e1c515f9bc23c88f0e7f5106c4fa2b3de6fb1ecd31a245fe1a363c39aafbdee98749204b6fb2efbbaccf06e9e16f6a3aeb9a358cf7594c4692c61d19f74adf2d541afe75b6e039b3391306c42fb1199e1ac3a3784d327036bec36594dd6c631b4dda3acb79e22f1f332fc74d52fe3e499669fd18c30dfbd56f118cec6530ebec16f71ed1f968602f34a645ced3e6dca4e7d0c35ca4e1de1a9e5ffebafc806d18edcf4ab2c6986c6b1b551628e9b266d658c66f490eb0ef73b52afb9f18fda0d45d0c8bfef2f34d8703cea9f1bc63a29a6782df61d5bdacb7877e533f3034ce6b298d7a635f9a9efe3a9adfe23363350d5a6c6be6d33cff798ce495bd7ed6513d88c44cd4cf19c7bc3e4a2c3cf834bf0eb5f536e5f9af554f0ce1bfa34b4c3b355e3edadaaf782e0b497bbda52eb479b66c6d3887524cf05d87cc150406ee868edaf65f169d54bc766b05a54ba0e877a692bad6f79a84c9614d5137549a8a0edd1ffee77bacd537029aabc1d62977d49b4bc9102c2e3d78a6c0b1efd799dc95ed73))))))
(br 115
(br 105
(br 158
(pk 8 23 0x8b3b73c6723673e6c972ce324a746fde7138e98d2eda43386fbb49714fcc9831354bb427ebb9b64ec4d31a35206031a9a2f3143bcb0699d26cc523d9a6353763975ef67877e9acd7667b5036edcc8f53346e7a3643cf69cf3b63d4b670ed9b208aff7a9819a634e66abbbf3da73c771e678685e5906a934b2c69bb64c673526cd2415d93f17e879d8191dea5cfd3256d15ecb46d76730d05ccf0320bda926999cd24a8a2998a9b1d4cef5351d2e8c382f3e8aaa0cbe6cbb60646df6a36bf65547b265d8190d976347781ecb06de4da1a8dae9de487437b54d07)
(pk 9 27 0x50c06af6bd7b1fedb45cf7d682cada732e36255476e7c1b14d9e9a26d98d2332fe6c9f605648b1ee0e0cecb40df6e08678fa2e6da9c2f6a41d62bbf780db4a7d36bccf1eea6bb7a96da653dd9f14d14bb119166ab41ed1534ce33e485a075fa4adef70333c8a9ad31a5dafc9a3504d339e9985ecb69fb9a3bb34e2ca72c7cfbcbb1a453ddb48bb6cbb9beda27505f83df6e4fcdb1701fd8380d9e633ee4119f243467dd914a70d8bf43deed3426f59aad970db1fe6f8ded2366dad22bc8997e59364a2e10cf95a8da4ba962302769d5aff1cccd186df96473c6b3c03f3c753fc68a79793f74e7ccc1a878a652b30ee8cd1fb6c73edaf3a9777ef6b3f032d189fb5e5f45d5a05fda9b1b2deda05d12c9f68b81ecf974a7b9f6f629a4fd63b26d19816588f7688f062f07bf74d33cfef1c9419a3ee5838d2acdbb9967bcdaae067cd86796d192b88f72e69314679edfb3ffa81dfb85c9a7bb885e5ccbc998af518b76ec4fd1e6da6d62fb732c1a989bbb41136eccf1a5d3b4d0eeaf28d96534cf11a266293efb5777e33d3515cc771a323ae7a3634c669f3aaed661d5dab1c354b5))
(br 93
(br 161
(pk 8 21 0x28fbded06df6453486acc9b6d8171f5a084b7ed732f6bf47bda21cad733a95b432d3cb0985a5661d9d2b41774bf3ec16f7ae9d50aad1bd660f041afe00fc25b5f44a1d7e730259b55e07d950f755e2d73bcbde6d20b2c352e75678a4e677711bd661d1486cafc98cf2ded58736c0e7b7961a7701d49436bc18678d03e71432be3fc9c5140659af86fbcf691f3607bf3df458c633f8b44bd6f3bbc94a5)
(pk 9 37 0x3a8bc825346c0136a06e2d61db8b40dc66e7874879cf778ef37658ebe3afcdb8be0e59a919f8c8d7cbc8ce69e35ecce6099f36b780fe473bafb88b57b994e8beb9669a945bc752e453482dd74db097e89eefb1aa992b05661a0bdd03a50d5ecfe88aff74bb268546cfb67ee5e5347a5cef342d999e4eba9e715ebf4505ca282059d9ceea1dafdd70b5dd36856b068ce37b092f250abe4d5fd9935cc95fe5d9845ee23f8dee26dd9634dd73d5e610b877d9cce30e4d4cef3998474ba351d19d1e4a5be8a6e32bf05e0e05c46fde0e92779c538c794c3a4fb76bf9b17cd669659de1bda874a6bb5f91504c8892370b1953b9eb794c49c20bc6b54d1a99d7f66c631b89dcd656a6c181c537f3997734a2372683e09e4b784f79ac0e086f15351b4cced1b929ce74534e01d2e6b825bed))
(br 111
(pk 9 27 0xa2af927533cc6f69cc7b523581c543ff07c74f9955853ac17b55a6a63593b451bf0bcc6821bdbc5fe26135b88dd963385e76d98199057e690aa14d6b79dba60872ffda34efd8d750ab3055454e29a4c1f72f6ff5242c91aafade67d0c69399df672ccc22bd5a92c661b33de826121cc2aba935967c441f1d7e769b75bce60c921787797cf3d441bb2bdee076ce1177b97f438dd4b9e76a3e98a6b78e7317adee3346a14df8540e066dce299eb7bdd25352e7f8060fe3b9ef6d114af9cd33599acb4fe108bada6306c0ead7b4eabe21c19eccb467ac8d3178dcfeb7b5e6d3464eee2f1ccf43cb37b5e31bb466ae7b3fbf0b4f6d667c5fb1cb319cda67ece9452062aed9d96878026d6d7876e33dda2ee1178b3bf6dd8c976d23494b5398be6e3de4fefe3ca1a5289a4ce2927eb1d96316cced351ba741739977c4e285546bb38a75e42b3d8c8cf3b99c0db629255110fc29f349a32370bc0cb8adeef0a709a320b5ecb1b9a8439d5170aa925104ce19cb7e1b3d5509548dd836380c2abf24baf696ff728c867cfc7b39b89ef1e5f5139c0f77cd45)
(br 99
(pk 9 31 0x2fa2f18535ae79ef57b2cf7e1017d6a98f634280c2eb7a66298dbec1835f5bce66905d9fa36bb16436fb4cc6e0b42d38531f2492ff2eab50a57821bc553a3c175bd9fa66731ba36937b7b9661a8ede2a3dc0897b2e2efb592cf3f2b7c68db9ea714afa6637f6810f6f67ec3a496deeaf5edcefb678739ef5aa7da57975fe5df789c1b495bd330ee08c6d60397ce298af547baee78756f9a33cc6fb14d104ec6b7bed66b27335a673e46ce635c945e5cfe5f97f763da499e0556ec878ed8f5fa66e765e12fd673e121a168693841a367b6691b4d7b40d2417bfb9d96bf4fb58ed1d346b34780d65af2cc04c6bcb2f99ca2925d99defc113f76b31db862a3c5ee62bd34168f0360afcb20bfde19cc606b3527be89cdb745196929a594cdced795759b4d15442ca2ee745318d76f3fd1b4098ed7b4660784b3f7997e3ac71846b628330555145036aa3dbc758e99b2efc451d18ae65dfb5ea531ba9c351be135bc7645bb77c7d7b7a9ccdbb2fae9b73f6711752737ba36cfc2a8533d3e9a927f87be5d10ee0adee7a5cfe6b4cc2cbb7672d3c602f6b56836be2d21f2e22e8db38dc97cb3c7cf01fae2fe5c2f22aca5)
(br 209
(pk 0 0 0x0)
(br 87
(pk 9 32 0xbf47a6a4b0e534282d741dea73fd82ef752f6c826914f103fc0ea77934a6c04cecaf3faa37ab1dd86d9d8bc3b1d4cc0b41c6f61c177b69b46cecbb6d1afcfe8f3489a339de9f52755f8c3b1d2f7d8bf03b6de2ac8bf594d60f387607078db0b8b51b4de98079ecd29b75ec72c799a1e5dafc828f19cd267bdb29b46921d03dac520714f13dbf1db3a9d7eebbb4c14d8db6926fda2d51059fc5207f739e3660cd14d999ef6cd66d6dc1dfa7ed81cdc3c7f43936d30432f14ed29b9cebcf0055073d87545ee5db209154a3ced59afc41e783389ee7bc79fe0e348e8dd7e55c8a4da0bdb3fb98b28f73d0a1d4a1a35f7b529640e428bc16aca1e46cec45b1d824178e06a7972f6d30c7a62d510b7eccf4b9fd6476a093ef3c0b7b51b17977dc579b8168db488af73fb4c743dcdb6735e1)
(pk 9 32 0x5ec333aa1e59621854e7eaa81c768cc9fa49a5361d277959b180e025a1eaf2f80e2aa2fe8c8f7334c4f1b22a66970de57b5967b39c5033d567e388aab2c122905ce29b334b9e734cde3b6758e6b03eb8bf6aa97f347325ef697ec6065ea7515ebe1df3a9c8cc635f39e8c41e7a94cd2e6b3bc0f88b22879134bd4578e836486ab82eed1da451d8779d2ed19763a8e8af67bae33da5ced603375def009a7d7abb54c615fbb576eb9a5047683216615cc5f8ee08ed31c6606f8cda36346c077360a912261c04c06b1dd748657b3da8ad6715d8edc6b411195f87433bbdef664cca45bcf6a18c9f99e9af69c42ab36a20bc2d66f718ceba0f3c8a55d4b674ccd6f7a5c0db707bd37f077a7d14cf19deda04c04d76076158e1d7abc71afae2bd493e879e69c5db5038bc53b1ac9c66cfe296ddb44bbde2f14866d0e8134788712aa4e6a4bd8ebf033d5507567e390f215e3b69ddb5d7bd1ef6a2804cd55428cf6d59167ae13cf88a8578e5fac94f67136cc5a06c19998755f21515c5ac0dbd46b0a59f23c7b3e7a5)))))))
(pk 8 33 0x295d3b62e857bb5e2139b9d6f78a0c5a035d952ec95f93fe33bc0df10dfde492b4b80ed67b57c6b6792e42b58bc076206cb203bbc59ba5fa782b957f197d624f18f34575ee179cbd742afb4cc4233a75440ce75a7d85891fe142da7945759e73e48b37b5e45596caa40fb624a9e0b5ede34ed9959ed6a14cdaf74973c367d7b658ce17ab45a1b026b4670496b54175bdce924ec2a88ac1b97024124bccbba5da1c5c612dbb768758a54ebc37d9e37b7c9f60dcf9ed35a792e19c496975fd6402f2615ad2a9caf))))))))
(br 105
(br 143
(pk 9 27 0x1ddd725f72c44aef1b5f844e20692cae46fac2bd3c6bd260bfb2c312f495135e36c944f237f0dd44c453bf8bc51c34916e097ec36d08cfe22698b6746be377b1a4238de588dba69c63b97bca4acc16c3189b4ec02989cde346da7ee1ceedef2e2674e8da2c769708832ff2ef87b7592cf8930872b2cb3a2d2e775f00e361dd62cb4da9c57732d59833089b5a6bf7bf460e6b373c6ef7a5e9f7ceee29f52d95a892d9524b54f4f818ddef511a5212d3c4f7d94f1dfae294aca1553d5967ef1d9fde44a49c6cf7d68e60c86b76d216713cd596f6ad793f8ed66157be7cdf35314448d95b37a66fe591713d130b0bf82ad189573ec33df1b79659fbf7444aa7a37247bc4fa70a94f3129f24d39f2f82dd17c0745b4d7ef1b7dc5ef758bf63988730b9706e195aba977593f69b0c14c3a58ffe4a7111c66ca42227e51d74f4a3b9e2bae13c14b75d8696736cd252eb059880e9665c5c3b0c487df3de227bdbfe44dd394816be3bfb2529c15c179a7d159)
(br 139
(pk 8 24 0x4dbb2b29c5e17059ab312e590536eb5fbde92c232fa6aad7524533b062fa6c13e4a682b4d7f1e1df18b3acb23421298cb22c8af141d152c95ef59ae9fd64351eb609eab15b4e6cf84f1e35f8fc30035f531584276237dc58bf3455a9ba6a3156bf864fc1c591356457cbdf0357c154abf50c464d8300e0c8a420d7da9e485b3347b7c5f7f52dcfca4f8b273cae66cfd4b61b7c369e0a77ef78ecad4ea7a96069a952fb0c357607f72ac13e2cd94cc2c3b9adf1439aab2f9584fa73eea30acb45753c168adc543658b365877d8420503bac4f9a25edf15e491feec397)
(br 110
(pk 5 16 0x15bde06c310a5c0e75799f458dc344659496df)
(br 163
(pk 8 26 0xa79dc15cebe353a4a9f3350a6e547ade2ba368b53ceaf24bcbba1c28e549999d5e5969746ceccb521b90e1bca9a3062ece929cb58e65f159e523efd254f06c9ed754f49514a9283eaafd2ecea6359a54a5fa8f49977a6769680ed42fe6e5411336cacc0d4f478afef0ef0cf231a677e772975c5aa13565a5c7656129268a5da67320bdf2819357bd6f7ea854f618ac680e0a458b45b8f3faec5613feb92a8b36a3d4c0e0aa24c0cb5a62b20ace69340f291b75659a86d2ce209e9f82331f36451d90646fde1bb565bf4ee5fe511)
(pk 8 29 0x13fa7a5e96795b94ed54334d94967565915be9b0ae7525508f60702a4b65b7cbe1a0c8b53bae5b3abc9fc8c8064aba23237d76872286d2d9621cb6752f9b899a5cebacb4388714e3ca761e717f16e2a53d4e5a5ba5b2c34594a8b9d48a92cd96febc0335a59154f2536525b7ddd7e7b9aff73981ed32853f7a9f68b7a922bf4a45c99a694d9775ad7cd922e5ea1b26254fda6f703c8d9d89f1e4da712afc2cad0601c5ac996f7df972088de4c6baa39422038f7791578ca7c596c7b4a97d960c94340697925d8d80a2200ba593e9e29dd2dab42abb6597d645b77159b292dbebfc308b8fcbef29)))))
(br 140
(br 177
(br 181
(pk 4 11 0x12f967f1392eb2215096e4515df695)
(br 146
(pk 6 24 0xab59a5d3664d5662d3546f1c5a5035a617a5d51e5aac9e951ecb75895a8a36b50469c4a0ea7932eefb15ceaa1)
(pk 9 38 0x4de51481c9d4fe6cfd8735e5af15d701707cb56845424a09e0f1615d25b0e519569625a21cfe1150bae87baeadc0a2673a2cddb3277664da44aa5d16a2c5d07ca6975c074aad12ae9894bf5de534b540b342726a8aee57e95716c32fb58a8422c20534a9914ba0d05c4a5de53153d25aac222bc953becb722b5586c2f3b32e84b161ad575aac0b35f69b79cc9a65d9b64df6ad61f8c19fa590c22c339d169baf3ccdd134c906ad85d60522aed5a4fea301d4e4dc972a02fce1113884577dab495f3f25580a9553c0fa6caa61992c959378c8af268e6b50e73bcac389d865d9eb554f108ae1a5b67f78d4f05d4d51bcd36ad7dcb995d44a93a07a568a9789540ab2f6192cec392afcc3e76e5dbd309f165db6c0e899a603d394d51fd8f6e547aabf7b659c34225460f2a36d951d993607525460c951e76e5fbdb42659d3afd6161970227a26fb59aed8b3087870ddb690a313d4bd132557ae5522c9565e054a81eeb354a361ca6f2c3289aa39a67e4de7162952b2e2b9e64b06bf9334e08fd995d456e5773292afd1372f4cd51b0e21dfa07bed2a62652b70fe79330e45b0eb3b04dfb2a210e10cdb15df689aa3bab279f7)))
(br 117
(pk 7 28 0x1edaa28de310efd087b79a7af2fcae4880f0dd773d5629dac6cc3373ac0a06ee2ca54910468351b65fb821e36ba6bfca2d12cee922792a54ed369663ceb13cd0f2cb8f8d89da69aeb11a544be61a597f1fd1ef74939f97947765452374b3cdd49b4f)
(br 111
(br 174
(pk 5 12 0xad5b1d92394d5fa5d9277fcc37c33ce5c48cd39cacf306ab)
(pk 9 33 0xb2ca22e7e899756b31945732314a938bf3115dd52ce387a919ec9f11729a6b3df1fcabbb8ee3758faf13ff5bb3d5a40b88d1e954fa90caa4f756228f69f58fb6067b65b1952f12f03207b5538e8b15cd234a92efd5edaac0cc54aa84b79cbb6f85e078197ab190355a7f0cc36fdd8f65fc59573d901d3f38e7f229f766f6cd25de4cca0c8b7b72edbd5aaf3834e56ae7b7032a1e76ab24f55f9592b3f91114b376a7c565fd15bcfe8cd2af541064d577f94abb557b607ce066a309fdf9647613e589ea2b67a819fd09c1dbbe3754659d2a104f2c0cd15fa0b89e0708da6eca5fa6a17d8bbdf65520607f38b54b75176b365a8bd79cd245e4da628f382ead4abd52476a54a6ccd2db50ccbab289d925d46dac944192b3e4aa0f99e679a917f44a564ead40df9396cc8a27b4deddd81a55fa2b34b0cd5e72e1397e2f647160673403e59d9be420ef2e8944f79d8739fc628f3969e72e9f34ca3e6b20f55a3b2cefb2d6cd26a18847ce7f7aaec31c3ab524a2b6e05869f10a5cac3fef8aca438eb350a7f9c0e451eb5f7e5ff9b0e15f8cfd59658ffa62d75eb27cfe5fd134cd2bf7593fe6a8f2cbf2b39dd492bb6679cbe1))
(br 99
(pk 9 33 0x3ccf34964567ea74d3b64d668f55b289afb27eb17aaecb3f3b12c79a365bd542d35599736bf0875edd730f2dc1750b5572f2d9381e579f38f33b0353a6988dfad75a856f03ae8f54e31920075d9a5b65dd1569cf1e1523e9de7949bd57ea85d6c31b332054a9db091eb71b23cb69bee02b523607a591e4ccd7ba4bc6279711e2751ca6af18d664622b929b2a179b0f3e2ea66c2d3119e3e8cc48d12c927e66ca9c0dbe9f4bd3c01bad643153cd9a92207a292ab34c919f1ab95df6d324d9596ad1df9a3c4cb4eeda353d25a55fad502bad84ca0cd925508b6571a71f7e5469ad550d7654481494a9b2a1617dcf925f9f39ce5de59aef8058f0f64f89d763cfb0775dbe02598e552c056a5d7db4fce365da696750a54bf5def8193ed54f7e80f084382bcfdc9ab3568f52a691cf974d4f1f7956ff7798ae599702f1db0a3378e0ba36caa59497bb2fcd2e06a756b7d45329f47e1968bfe746f7d66cbca0b85eb12297735258ae39f2cc8d93101e9d4b4fa54f764c998f368aedf4afd196ecd2b35fbaeab6589c8ab79b25d47cda55faa64fea91f42c225057585a3d4c9b2a175925d691b0c9725e683ebc699a9d64fb2cab7cd4f7f)
(br 115
(pk 7 26 0xa1cb032365224564c9faadbe9269833b1a69b5fbc859f4d757f44ed3e8cced251b839a402fce0fea23cefdc5d9daae032bf73ced25b5538a2775cb79b315198f4ed364f649fbdc94d23722a854cb1b30a13b9b4135)
(pk 9 30 0x14d866d10e27037b8a24596f2f0e64cb3b30cb2f724c823db0a9c43c966c8945fe5aed2ab25732e680e7c189b2a7a5586c4dcb1450b20d1b7b82ea28ba4bcbc315a6915d75d9fcd953f901cb85be6bcddd2cfd034592afebb36525856c34a45cd2e9863b3ee97326ca9fc986973f91564149923d7ed55db08dc9b4b254fa5f2cf32ba60ad6396699d8760d2a3726cfa5d25f58cb4bea02acdb0d4ff32c4634234cdd7ef724cda5b96d1e27188adfa5fa5030bff3ebf1dd6f5495d91b3109dfdcf15cc821a74a557b97e94bf525fea9162b371163d83315aa7fc2758325db4863372cf3973f537d714a2a877c6152fcc79b0e59889553dbec3e653e58acf6c2b52f2e2c4a3171f0cd7b2d45351e27158c4dcb1eb89b4b5326d873e1da29e6a5b7c1861caa9d1705d4f3b563a7cffe6570873fa972e0e165be5b49019be180e764550a3c5646e96ea136968dbac0f2d4e755094f258acb213f9876e0133cf7c7a65dd6bd199b2f1b5))))))
(br 133
(br 111
(pk 9 24 0x8efcca73b0dfdd20842e281bdb39b54a3862dfbbad4f619b94f7722d26fcbf5f2eaff094f398332f12fd04a78389322effac5f17d267617cb4465d3d4961de37f00f57965d55d117fdfcc5d9fc76cbbb4b3dce7cb32188abacc979deaf6c0c8a73df86282a59a5faeb6aa9e5b9a459773427f9904e6235fb2d4b6a490be9597965c7e914d25fc978da30bc4f31b081c6fbe0b61d96655f52dd4f30d7ac57617a96c2daa7e92ae98eccc33d44b0db39ecce3babcd2e4acb16f55f6bafe1d5fc0b5f5dd5c8b3cd336aebf3545d68ae5b6552d323d2d1a83273cd0177ef3a787ff373bec9575964526bcf55abb8b2b487f65546234a81f3a66317d89e25e896cb5d4d6872dbce2e18817e68b96d7512c9153c7ad54d1a96d1592fcb68b34a75d2cb493fa96039897d86f72b)
(br 177
(pk 8 26 0x6216b4658cb9066915fac2d502bac0c2b915a3994a894997abca4b0eb334b88b48394e706cb68c0efb6a267c9aa555b7e2c72a5dd715d4217928dc375891968c8a3fe5995aa55ccb1c326c3efcab4fe0b8f57e0b5dbac0e5a5ba5dcc0737599a9f6efe62c42d36c3038a364d5649a5cfe13cc4a63faee5afe2e866db2c0eba2d53b8bd5d701acce661bfca56ac7464adbc5698a6a500e5e64ee5d256a450db06cfd336aa5fec05b2f2bf8ae32e67c9e70c3993c7b6a81d76eb2566427b500eb5dc278c67477a180b072e09f4fe4777f5ff9ac85729d9516b79b6a115c8ac375acba821532b)
(pk 9 25 0x4a25e714b29796e6e761c30992d7feb8e34ba775a8461d8b9c2ac271cda0c2fd2a96563da840cc4cb53dd63d8dd7ea253d7e94b70346fcceb80a31a59e6a5a529eda39832968a619b863341c3b753cc56736a5fc6ca4ec16a2f2d7be3e25ef1a2c95e603f38dc0d66413561ca4d0ecbfa2e5cc318b0b4652a135032c4ad95326553bcd4245034d159acba8ac93beea4c4febf028df2d354f2c96cea02b98772e03b6bc6e70dfac8a79b50efcbaea165df0c429cc932a7ab31bedce372b68c6ce5266e75da11153339c6f94160e738309b2b4f4b264872fd4ba797452cb4b60ba750d4f5923628dfade1976030bb3be759ccd7e7f3554dd6386f4ecbca5961a9fbe3a5660b7b65bbf4957e0bbddbe6d7581cb3ce52cac6ed403c6dce0b8ae6d74a752446596499470cbafef7f377)))
(br 119
(br 195
(pk 8 27 0xa7dd9cc7ad182dee58c6c07959da9f11bbb771cfd5663b3f5d73b8ac7635ee76275d27c4824f91b2dcd458c4776b478e6772b05808f94d452c63c634f0505458a2a9e182b3afc45b61a28c69eb20c4d68f4fb8bd56c2342d31c7db22844b7236b305ea9285b4508cf80a821d9891bc31ce6d4259cb3c9dc5a597b60ae3786a792a9b160b7b93f072e93e1271b2d7378e0b491ddacb3e60e3973e456ab2562d3059ddee6b61b5e71c46a796468d6950d2ccb9346eba5da6c6c50e0e4bb58d7e4820b2ce5)
(br 186
(pk 8 27 0x1f6d4e6ab538c6361acec451b243bd5c6b9b22cac4fa6e4f482c6d18a9dd74d94c577496e9e53f0c9a0d23ddc95f6d0e5b968edab8aecab315ac8928da8e59a9dc572364f032510b61965aba6d2a0e6bc1400f3f26ac2d2b5bda60b53c572cfec89f7da86b378daf3b69a66066b53cf313855666ae8caecb0eb7c6c57e586953b532eba2c4fe4da5916a258ec2a776982d9669b0e8ab49b245b6b28e8c3492f3e639c6cd7b511)
(pk 8 29 0x2261f13ba54d57550b4c8a071b8ee711a3708b53cd2a592b80ea122904160675ca7b8eae6f51de7cc316d3c7739b9eebb4c6e45bb118dbc6cfd24d4f4bca94e157a92678e9ed365f20c52edbb2ac899acac42aa74fb0e88a293568ae9f539d5e5ac1147a7e4994ee116a298576561bbbc8390e03914ea478ac4675929a9716ec353c6c715ab5ea128ac93e5aa1838eed53d4c965a1c07453f5a1c8bd2ad7b66ae98149521c4dfb74a3fc8d3456d13eca988d75e5dd092e5717734b7ca76228c4b398dc5662b96ec36541128760b6216c5697653b26c781c9be497593de894e43f0270259c620ab511bcc37752cb5e6d1a0dc1dead7a545750929cd633611b9a2b88dafd50aa9c82f73b9aa3c455911cb)))
(br 161
(br 177
(br 190
(pk 8 30 0xc5e361bae5a6b5bcc62b03d9fbe3ecb539b6fd7db9d86a1a9914439dc29d4cf1f9cd79886b0f16738c487066453bcc853313b88761e2438ba11b56e7f15c50f0d3313d3a21de2ade2d45943a778dd434e9c0ae221c09650d1494d58707d78ca79535811a77da2ca4879140fd789def61ccac4c3fc91631658af2e3c5065db3f6dbcb5e7f108b40c806d60f0bccb0a3bf0d03310ef7f3201b59b64b2e2fc7bcb1da634e2c4a6d64aa7031105ee60bcb10a3bf0fa11299bca196ed86410daceb0b13da6018886aedfa7f18b882394f65deae5d8280f6ae9da25bee9320873e8ee9b73f3)
(pk 9 24 0x39c1559b276b0671f3fbac936a93ccb9f86a8311a702f0c7f2fc0c2ce6a26530e0d625ba866b4e7dd99c73ff332cb816973bacc4aac310fe3113ca10fe361d9faf6a79a01f2a6c16514d1d8aa9c7c93b76abac931942dfd4e65b33129c73510d951ebb22859b6f19a86a17a1c4aa359b3264cfec3a866ac329b5180593c42f36b04a16d69988674c9939e3a2c302f9cc39902c32f53817fb29f551eae2b32605c4dc0b574cccb2e631d72eca146624bcd08ade64c231e6bc6d98d39e2b5f86051e9cd4ea26a193965e28dfd8706b9c956f0bd87619fc23ab91320b8161936c0ed5d879b2784f64ea38b1331618e526499b2f02cc4b2f89b04e4365921f9915669956f9b0c70caa37db0f74066b04fa74cde373fdb5499fbcfbba73ba814ca8a656aeb2501dcf342d498232a44ca8d4e1f58703ee9b2c0b9d22a83c7385a1e61e693a4aa13fd49b12a83ea258ec4ef1a6611615468b13f5722ee93a27d1022dbef9961f900f7d967e7133cb5d9b563a569cdb58aeb0c56774b8c4fe57))
(br 167
(pk 7 31 0x39ac937f6bcc567e40ab44f03f332cc4a6a13ce64439142c1573bc6d477fb2b6a378a9a2b839b76e163bcd13cd2c29b3de0cec4bc94464ad7bdc58536f55469d02c1ee5e731b63585bc68b36ec28cd366971a189d871b7fb13dff2a25827e5564c914596962189dbcdc53551a55322ba25ab45b4e45cccf3a78fea7658872045a5ddfbef0ccb2b)
(br 169
(pk 6 23 0x3cc13c52940fceea88ac8aa7508ae18bf8ffcedf02d9fb97a66a8c6e19b750beca5e28b5e30aa9d4358ba8d0fbf1650f5c3b96b537c87019d4570d1179)
(br 172
(pk 9 27 0x1acc90e452dc95423150d9456fd90c43581cc3d51ab728c4ed166a4a13f7c8b2bcb056fb9be04fba70c4a8d13146fd91588ddefc7d8ad2d7dbb8ee4f5b2ce571dcc625522c86409b6fb3b2ce13c8d4436192954d5ab9f73e84f1de99066604f5b32daab5a6a1359dca85b357656b539ef6a7699aa3122462dca9bf162122cae7413c1ab5aaa175a6ade2d1037e59d4e2b063962cd2d32535b122dce150ec89df8c7288ad245cbb6d349890ced3a499b76dd196eddf712cd3998b3d460b45796ad7d922460f5b39b534e706699958a85a997811a06863a6c0a8989c43aecc4fb1896eeedf78d62ca76266362c42086f154fe644cf31deb6de2b6bdf62b8579653d888148662fd9ba0b4ae65b179bdedf13a87e4a77d88722bc62def521c9c6be8c94fbb73ef8108d6714cd6ee65b684e347de5b530b4f294e898ca76d66d44bbf0ee43a86df1b6fc15cb3592843e553f9916b7dd11)
(pk 9 36 0x22ec396d32f275929326af794c0d624a7d95ceb5b5091456ee3bebc357063de164391596ee896d0e3f89f34059da9aff7f948b9fe66658bfa8dd62b68dfaed8b0cb86fc620fa59d16fbad3a80ff218ca8cfd49dc824fdbe072db6716c79fc4e22cd01d6f943fbbb98e60a65fb64ceabacdff78c6737e8140e2765bada8db16bade4ea931372dc54e99915d7af1a7960c5f83b11172cf32560375ab5c5a64d9a5a6eb4cb596207d70395ccb34accef2a5fa2e9afb5d3f857d368def03b7cdf34b4f2857953117f966583158ae954ce84ec15ceb25230db6b6f83cb3ba66f1bc55d1dc6de592bad6c956fc58ada1f91b6e3622dbf9e4b70c59d6951b58d6661a49f35d62b3c78b2ecfd3b29310b393c7a409f7165a01e57ebadf6d5ccab38587a0b4592f50996b369a8417be56877beea2a364ecc16b62cc4b7ec2b1cd395aa01e63a6eb32fabf4fd75929dce3ef962eb754a9cd42fe33fdf36996fe693b87baf1cfeccb5271c5b86256fa540e6d2db8bd5f67713d62267966add126e381d135d978ab17a8b3c5c18b534ae379de611)))))
(br 189
(br 77
(pk 9 26 0x3f934a761e5a551316cac8af19fcd7c5935b5d72b7dc8db2fc8694ed45fbbcbcc97cb10d459a9369c5b775d75c560d035f3c97dfc99236b0ab8d9fde324f7c57790a8b4da6b0447f6b5f37cfe34f7b7c19b3f73d62770345a640a279878c797f304f5f750f537ee4915a6be2fb3f06699ff2c7f0b0ab588c5a5d8da3dbe2f9e6ee6c938935226dac4405d1e2d3fb5e109fdc7c7ce2baf1b24cd48af78f416b179cc8d9698d9d78b51b611b24e597b48d68ab1568c74795a6916b9927dcf1cd916cd82c2d0603efcb8739a4d5f058440e367de066351291a2367a97a700dadd7287db67284bdfc63bdc1abf272eca8d9a1937c6eb80d4c4609db31b47a9d32459596c1af3c35bc2b75baecbbe2f9d6b6572ecbe9915c46fd5fa540ad303b0dd6df0d4531)
(br 106
(pk 0 0 0x0)
(br 116
(pk 0 0 0x0)
(br 84
(pk 9 33 0x16f1a63d45a740f44dc57556fb6ca9d2ab12dd3e5b037e86ad9eb3ac466bcd84c6f7a6c4d997934fcd5196d246226d882c9bd7bb34a740f5d5598cfed18f69b715f2dc2fdda29c72c0b5d7d9b223d32efd46ad375309af8aa0c6beffdf946c9af58f7ccca9741692fb113ef0dac6b2674c11cb8f0294fcfefb2ec2aaeba955753a0bca06ee416abf58661cabde5f9aa4c8da64443be59a1ffcaecb6f7a5c6dc4cd27bf5e31616982c8d88f5ef8da6a637eb8bdceb6c9153e74aebbbde560cbeb6b7bcee659598d2a35b4fcf39a7c4dff74f844be8f2b962112dc8a6d46661149d6ec22b145b647523117ddbad8ae7bfccd3d51b57e525b43cf355f585ff336fe85f2de5493645715b1a54bb12f96fc8a5b81976df6e94abf4f348785a8d57e5b977c5aa9768a43cbf29f308976c60629d5254d7ac635b1abcff4d795d26365c4991894dfac4b7653577cd40ce2cac602facbffa659f177ce973503dfa63457be58d)
(br 146
(pk 7 32 0xd33534a3310e5bbedd7299b54ef25f88c5b629a0b15a36f7618365daa9b4a9b77e814be1b6c4227929df823af36e7f162d72b0c6b1afd9914cc411a118623be04bf28440c9a5efc5364fd09abf4a60514cc72c1a57)
(br 166
(pk 7 18 0x2b9adb52a4af396710e6dd7e9f993654235df1882bcfbed2456315b3ae6a36e22a118956b697d78bf991a006a3e5acd93545bd94abae552efb644a434d968cd576c6dc19509d7fa6af102e5962698dca1b7cae93f818575b79f7)
(pk 9 33 0x1324e9fdf627a547ad175e5a5c25f24a3c098d5635868db9d253e2ba55d28b2979182e079fd3a0b32cad2e34899fc918cc23279cec66ddb32f8161a6c0a5551bb7703cec3799d5e52e8da8c9b710e117adef614d82dee9716836ec0ad30f4462127ef27bbaa2c1679cbb4c2dca9531df834ac658c79deef2d3068c7cd2e2b08db70f7cad7ba8bca9c56b146cd790fe3068e72706babcc8bc34adf818bf3cf56ada6465ff10af6232bcd5a35bed5671324e631ea9dd729887229d5cbde3653640aa10315de57c28cafe4a89d44658f928e99be1a6968ceb3129997369524d84b10d06fb6539782b897ed4cab13ccd2e7b812ce0b89e7511a432d8d7dacbcd6ec6beff4f9cdf228c45753b4c0a064b93bede3168ade42c4516eac0c1bc40a5fe98af0c6a4de5814d2d39f2ec38dde535795bcfe2b05eadd6d37d88a165f9c729bd6869b26c197e7b53afb59a6510d6ad36d77e0b2fdd427c30aaa9cd251d7947dcbfdf3688de43d364c66dc5b1b11)))))))
(pk 9 33 0x8bb80ee9d252fbaa185311287263c6cfd9937f23c8c5bd185f118b990bf35ef3fb08190416a74d822c7949f08936bef7fb8d1dd98da8f594d967ebec2f19962c93cf6ab5e65d9c6b3e5db6e776d144646a93033cab5d77e7f7bf9c277388cae7553c17e6bb9356cc4d317fca2ceafdc30e92fcd45d5a7f53c8a314dddbf5aac2f79a7d6062bcb9aa11269d419ab28d494aba7885a73e99a5dac47a68c476d86eb915764d64991a2cea6a5f2b1af98bb24d930f50d5a2305a2c426b2662cf9305bc63d24a4516ad2f98ccafe08b96c2fed61881b55d652b62edac79862fce17f28c5333f96c460b2293818f8efd5691914a4bea1a2e9f2b1fdd622c33289c56c32fbf4c3fdc64596a196b12bb5faf705a3c3d8b68d862b13987cb894ed2b88a11a792ebb08a2a905a373b4cd5ef6117ee8954b2c2d7f75f98d))))))))))
(br 117
(br 159
(br 162
(br 140
(br 146
(pk 8 22 0x3d426b103d2ad5cb61efba961ed380b8624c5af9cbc8c34ee538e7fb97c15cbdc43f35c0da8bd8d91be5eea298d28d9b5d40dab96c8dfb9dcdc35d2e59e43ecdc97dde4f49b1b87d3dde4d5da3dcf61312e99ae123b2ce5117e43cc5afb558b0cbde930f36d173f9dd4ee788cb606cb74109c0c581f4feb374ea691d8551b2f8bd0503fb7bbca6b9094e20fb327550c246e4fc35c2c336e92c98f66d256ab49dd7da64f)
(pk 9 24 0x2d83ea103a76986b28c71e9282ec35917eac59fb1648c59c38fba2518b21ed31669c8bc382e79a502f96e9fc7f4e8dd446d2c6e8b107450f34a868bb4c9b51ca657da5575fa7f1a22c6c26e4fbe91b739a5872595ff2513ec0b7648271eacbe8b081ba5e4a34e99f72ccb1d34c84e9d598dd171ac38357c1b560bba4ab27e4f6ae35122237489e370fcd77eb55f6ba05899e8177488d2877f8ef375c2517395992b49f74b27427e9b571ebefc975fc05252646848dc0c933b82acd3ab102597c421a13b56592221c6f7a7909f7acb30f3b887798d2d442ebe045ef9ca652590c3d4cd2c2501c8afe486e65354914e9c2b440ccb7a6b9e72afd26414a2f18540a7f489878953d207c83d13e5795eaf6cb4a5173ef34899a8347a055fb81795f75264e5171b))
(br 160
(pk 8 22 0xe5ee043815efd8ee8f92d25ef912af72c6c793b29fc6ab096535da916e04691e4f3813483c990d65f143b47dd1ae9d898d792f35d653fbc887271ec01231fc4bc65d3b398854e27b0e7c0dba128f53bc675a59e33cfd88476161e57a6a6ed1a5483bef302a96717329fb84f139b70a364d161391849fc7f21920491f58be7bd38483c009ed58d2f27649558d73d11848ec4fca59fdaecd)
(br 180
(br 146
(pk 7 24 0x1ee7a6e23035bcbe6b4abc9a808498c4f5d3c83b66e6b01095dbf08b8ddef810ed8489f3679d514e8bbd3c5011e9add76a92a64ee0a651e9d97e2a1e827cd2c5f53a6cc3d175594f4b0a97b1b119fc71cfbcb7913e689512f7bf945cd6ab1552757a3bca0a8a75fbd0dc04fe4888c3da59bca5b28932bbf1)
(pk 9 25 0x8d8d70de77dde288c6bcf80b087e5f27f8b7c3d2578a6be55bc6bbf8eb9f3ade8be0d423461659df225c88ea71a1a59454b4f9d9383bc0a3512daaa74df1ba07eeb194f4dcee61e5f508d539fc2700dfbc77929b697a1a3b434175ecb73ed1976fcfef72529a9cda2a02aa5afcfe0a6313d56bdb8dd121956f8bb0e6d857dc255ebcf14a9e4dcc3277f64d9098fbb33d6ae0200df87e24cef6b87b6f128a98136e519f6461a32cbabb549d3d357fd1d85495b44af70aaf43bfb2fa13125eb2848ec4606a70d2109c5bf7351db2d138e441a4ac98349fac61f0c8dd95ab74124d82b260deb6fb2b227f61927cd0a4bdcf8d7d8d7711165b67e7702f110e1f8dff6a73a89f45fd98c1b56cfd7e7f5ed431089f2937ace2690a8d24f5f8044e8e6190cf459a546d2c27058a73e7dcfabf109abcda1087a3ef9957efd7150d1116214fa7d8531634ea0fa2764484b2edc93ca61ea7c3a6aeafc559e9dc4ea75dbd962693b5f6b))
(br 172
(pk 4 9 0xe0410ca66d11a279f9de12d3)
(br 185
(pk 9 29 0x5916674e62aa59c789c4384f7d92d97bee23fdec72f4869c47c35d12b4e035edc52cb0d742b12c7a0051d560fa696c8ff729e5476a588cbdc3990f78fa7eb871d334e2fbecb4388574991ab83a78b61b0f1db1701c6cbd53965fc4a87d79bf41f54640897a2c172d91c4639c6c8f27ba9291b5e98d7b13ae8546f2da967167cbd87637dd2ca74bac6e423a6aebf812f8b064a78a4f07d4b46c556382b6638f7b45c73085b69c8b897812de2be3ebda9c6f39cf975c937dcab4d45d852a4dcfc02f783e596f9d416a77bad8ba5ead8de2782d4b8f6f965ee13e69ef4fab86a286e63c4f0b80e2e5e909cdbe5ebdec221a752cb2c30597d8c4853ef8d327cd1ece39377a61ea35f84f409cc5e919b41f4e60b9bd1c3d5b4f8b21f058b10baf81559398db322145d3ec6f781f61d6f1eda69a0b6fb9eb0f4c630f7653a63b31fc9ef78595d8969dfb6ae1e9ad8936c0936ba7f35c0237b1c4e98d1efcfb8f0f575766ac4711d8c2cb39f3ec3e7bd287a7f7ec8dd3aab35546c9848ecef13dab86e03345e8171e6efb59885324af784fb8d5fdc9dbd318841f12f1d965756c08d8dbb71d82ec99ae063710bac943f5b07c02f77da682dce5)
(pk 8 26 0x6175bec64c9dac421271a747aac760b699de397859f6d6f732d39ee3b3d16ede39e21526c02bd75c0f8467a0b44ceb9389e8d97a44e55c83dce8ec2793eff5bae736ff592b8b4df61a425976e89b5ceb8a88df598c4bdd1c126bd08eb0b597f176e723d0c6feb2012dcbbc1b17ba69859ba37d1c3e278551b55bdd42653ae74487a59896fefb90c7593deefb2c88556159a7da9c760b13aac6b9b093edde9abad35f3eda1c3df73535aea6855433e0251cd23d55a434fce9670d4b))))))
(br 174
(br 146
(br 140
(pk 7 23 0x3c9e9769d7b72f1394d17004dd4b10e1a29b9794f2a71c35cf350635d312b5c6ad25d6ae1284c914d252094e43de8d47a48ae8dc94059a77e201664bbc402a59dc3425a65e90e61eff8dca6ef0f41699f184393314e0bd7426f183727ff2ca71289404fbe26b9abc9e86ebd0b09ca651b8abdea669930f5d2585)
(br 155
(pk 9 28 0x32f5c066b7be2732de86ec3c166909cbf7b65f45dc08a35b52c93666ba509f4c8563292412f70b4cef37cdb99a85d75f90e6fa9e544affe58538507d0582aa55bea5b4d86e91b7265e216eeb88879913b4e27589b596bf0eb8a554b5eb3f3918e990925f21e4b77f4e0ec29ae42aae1235f7cbd72e63ae4cdcbd1b0d52c4237bdada74c3cd2e20fa00f93c96c962eba31d3225720a7114c5bd5ef41d6d8d2e28bffc536fa54db0eb4d7e7f715ea66a5f5cd5dbe99bfe8b9b7638a605589b4427369b8a55e2874ef5f94a524a668f8b3eb8929d43e324b0f12b93ce594e6b8961728e64af1999a0205588758cbdb698a30bc7fe23da557ecb01f5cc9815bf4e632ab9a453bd03eb99c4298a84b98df2069ffef1a08eb8a5f4e0aa183e874a5c6f7844a1d4985652f496e9d75d79a58058283255285ea59d7e23736948972aebcc5cc22f8a97b419947)
(pk 9 29 0x2976f3972f4fbc6476ae050f44d155054cc730172f64e9ca5c5cf384d1952f3bf12370a0d87a1e675571462f7e34557027252270070ed22aea62998e2989f0a7c3de5ee279bd26eff29cc9d0552cdc0637b326905c4da950562ec3987b28e6162106d865f39239dd4bd0af1b97a7c480d9ec260bc05f28bb7cd1952f3b9e42fbf59a53297b72fa71d6a2718e72f8965234b88d52dcf68cdc0d017f07654f40df2a36769fc1b0e94396c2f3573cf709c6fce3d7509c419dc2a713883050d1831b9b4142a85659dd94486e1de7a9ed2f4cd96f6dcf4de50a8a5ee448034432360a0d7f0f4fe2f0141e45ddca5ca84fe529154eaa779bd04a378d9d5e435864138e3d013af94a52aa704ccdef659cead186895fc04d5667773dd74a855a46537c272fbddf036bd38a599924a82c153d32c5d4e85ba53803be2100df1f290e8de078dd6f4aa397cda2112cb12939878ffe4df9d01b52f625122755e52f73e5384e5ef7f2b9e9f3d05469e46fa981a9c7a1af1b04d6c37ce9c70e55cf394bd97b47c213cf821f2db6b91b04a53c6475d44b0646f2cd26a00cf8f42737538c28e025a9c36489f293fa653b9a75570bff)))
(br 166
(br 102
(pk 8 27 0x2578a7d7a4dd2cdac99096255ee093653713564c2e2051360a08f33657b8b02ff9bfa6609b417357b2922395e7dcaa488f931281a98953ebd857ccbae6df02fa78c8ba938c94bd1c6982baf30eb7d932bc8ec51271929a89b63fa3ce9ea0ff4abc8e734cd2a7f3b868dcbe2778c6fa98de2ea71e80c1703f7b825eb6c0fcf8b6f2f3ff8d2154df0df1c0624fae5b36cd2df3b236f4c53794a3fedaf2bd97d4e3722e930a95e03bf6f9a890c7030c72753a4f48d3419901)
(br 78
(pk 9 33 0x2f4537da654be26b8a314e7d170b7c5e46e533d3053e377fd171235cbfe21a95be73df782ba6a0dbde2605be4dc2949b4d76aa3de51e664d6c197a4359f1209936154076ebb77e5b4109ba26de54fb7df68fa06494a6d554bf28dec8257a4cb2e0b144da7ef52a71f53fed4e27b1d095bf9bc88a5e0997b747b6aaa0aa12c1647edcba4a9f6ffe8530557efaa6d1f1ffab731338271ca5da27345cbd126d4f928dcb3ff8d58a79fd0abbde2732ae6d0d7fb7f191c6fde4e2d5f61d14607dbd18bff5d18131c2fe4de67441fb716daec891f5979cc43a6d5e4aaf575be6a55a9948aaa60f9b2228ce7d25ec6e151ebc54bd7aca3723f826854eae85cf29b6098110e2764c1f1464174e98d5be7f5ea6cbd55d2a5ec2e5eba59db9461ea8e7e2aebd51410dd3ebd9cc95ff157a23c82f1f5026dce937665e9ff6512a8deb04af84cdb791dad54c953cffebd255db13bbe735e9664e9f2bcc726595aaab2218c71eca2bdc105536c96fc530df0567f6054a33fcbd65f2c9a14af7db82eb602194953e4e212753f2abf0d086f4d5dfc21fece2b6e219043ffcfc4abd1501314177ec9)
(br 72
(pk 8 24 0x3febd3cefd2a84c74e96b9286bffcaf9bab10afb0cd32bd47133ff18b4495bed1bd4155d2c08d717f5736e96d39ea77961d3269297de097e347a8e9ec4ac12ced5cb69f4951fd13795ff36d09b574cdd2c17ee458cb4c35f0e6083f63bec2a578bedb0eeaa934aaf5fa822552f43f132ad1f1b6b620b7de34aa98ff9470a3b5826db815e96dfad4410aa75cdb5e94fa4fb59c55a0a38854b24fbd5cb1c59e7c9421eaccad73c92de9ffcfc21a252f27e55a8a78513f8cf25f3b62f4ddff47c211e9d2bedb32a3ce8084ea9af6152dd5b2257bedc090ac3e0943a659c155fa47c8ec66e89f0f8534db0405252926299e82b66f323e36eda0891998f6cfc78ef69f60feb4c9fa15d0b87f97a3424956202fd28724542ffa336449fb04d74a69b73)
(br 202
(pk 5 12 0x33f4a92fd608f602e21ecab4c421aba25bd)
(br 116
(pk 5 14 0x57bfdc744d3e2bffe1284cc0cd9910f22012ef0224c3b3a1a37)
(br 112
(pk 4 6 0xa7eabd2393692f2947fe2e9)
(br 111
(pk 6 18 0x2fa66493e09fee7b8dfa54fe7eeae7255ad966944b9138fd967a6714717f56212048e1560b8922a1ff93f5d)
(br 96
(pk 9 29 0xeb94f46753e3d1a8a74f94d5c9c27bd2d809c7c45c046df8ccaaaf1ea14b36ae78a6c51e3a2e7de97a8f9d71eaf595477ca332cc853ca154650a39bff9ff990edd3a37477e8299380b812fbc8549fb9e71f7e84a5104279dd55457dd14c9d01dd13a0447251bb0ca9798b9311fab122c983faaafa8b60aac983ea2baf5c1313dd73c42f20f922d2a9edcba7b7e89189acd3e98103c03f18f653e503326f2d8e29dd0f4efcf03f3e824af78d423d6556dab12ce9363d49819af52b321db79a7e01bcd5a085e8f649cdb46fd3c732a164ead954911c7ba9d20fa94532d7042c504936080a881ebba6429747a21c76de44aa28d9325559553b824723e899040f2ead9b60fe44012c723f911c9cd427a264d3bea651e90819f3d427197a3e7948c926c12535ebc9e794afab644a1899e68e7aa12cf3923a6080cc13fef676cdb049089c52c11089c549f65f3346af30223a97e452457a3379a49b682519d0a7c12bdc089d91496ae2bd6e6c814e946c9f1)
(pk 7 26 0x352507fa982f3734ba4d77c24336453e9960874cfc7a4a9f64582e7a66544a92a6f18ff9538ea767e1d0cd91233e92bd3e9960b9f4130dd262574fe982129bd3095015324d7b1e92f11e6744efd95ecaf0a94b7d82d1b4ee8d4a09caa0875f7d3202695d73dfa8f80d3e49af6eb9eca593e99466d5c5faa1c075c760a3374dd3f613bd)))))))))
(br 171
(br 121
(pk 7 27 0x584e18f2418eb6034566750b3c6de373de6066b0a7f007f47fa444f3b25f6cfc810a80922f1c1b09466bf7e9d5a689b2ab9e94259240a541f0bd4e275ebde05a4bfc2e17b927fc6c017da2695ae612fcf18abfcd744c1725050bf157f8024e8e0de75cc298b96f1505eff746936cd42a051b6e642fbc8ebd4114e6ee7aeb2af5246392f9)
(pk 9 30 0x1a863853e0ded101e559885172d84e8123b9e5eef689b61bd3349a73fdf80a6abffd28745838536e28bb2945fe472d9fc173d80fc97f3e946cbc6b87eb97e6e85045f057b68d8c836578efcaa5bf7ae233eba86f3c261793fcb66d83310b29fd43bd0ff06e3dbc171bdd78c057512417e0837a761c63b3fbd36de6de8552c856a22f83e335d3395144195ebd9d5cd3e029cd4e3b635c3375d0ab345d8465710091c2afd39a13793de0b7b1db429967efced3ab9e0ba54d575485317a604eed55151ba886b69d0374e6a28e1078e70a033df37f6af2ed0c1733f4aaebf83982b7b06b7a146ea705648b7d15987419815ef1ed7ad1952d5ef34aae82e423b62f674bdbb8200a74073336c17f28d8bf23a49d747c2aa953b83ec105c57dd46cbbe41c5c64ef50a014945c177da54e66a8dcf8cf03df6a72052a0d94ee67f750b65f86df6cfcbda7a26a8d9fde72892f4e6f8f8dc2fd4c13a9deded75feeb8e7e453c4132a3fbaa7d28028bb4d669f5871ede352d0a6bbf4e606494a750855ef1c8ee2c15d07df6151db3f8d))
(br 186
(pk 8 30 0x14e17c156aaf2fbae2ab3028dd577a0da36120d2a2ddec94739f618f442a18246ae39fe206affe7bc811c7ffe501bec3b72b8227c1f99fc8991dab885173fcfe4a6daf60aa54f457def91e78261e0b45c2a9b238740aa152c95857a7f4fbcaf6717f9380df90285c7bda84ef31d68c1727e558457f9508840abde92647680fb82274fb09b85ed31082effe54a91c94bdb0502138292a0ccb7a1ed2c9fa111f6560abc691b11b7f8dd1d7b1451e9c7a3fc9ccf11fed966aab02636a77d89c2fca0dbccbd22e24ef2dbde0d9b7e45386c89e5e9df)
(br 191
(pk 9 33 0x21def377fd25a6a29502bc6cb20bf4b61d28f991ced32836757e4702a57152a7355bca7f245de57ab368778c174fa4b2b0831d34ecabe65c101be09cc22eef297c7d9794d759c97e97d2a58fcf02a8cb0a4cdbb627ce6fd18ea2e2c1368552469979e95a0987462a505c8ea7793d3caf4ff5375c73a105e9474e4aff1afc54b9b07a38ef78c702a259cfa5443e357fe9c8206642ffd6ca7f274814694fe653a397b087937a1cde7d21551254d82e47f180c6101257d8abfe00c5c0651803a673309cdae61e926d86144a479d3fe47f27fcbda3a080121d4e034ccb784a742d582e8982c068e2579c3129af88649a26e12a38a782628d8cba483e3127d4050f8d7f829dede282ee9466f1a9c0477de9a32c432f6fde60bcf493055f5745c057e9b558f5ffa0987a89bfe4982ef3b317b21c365e8d35030df4cffbb48e4906e8e5df)
(pk 9 31 0xd70072b7c9320902a10309611ae3c634d759b093bef6281fd1985026f97c25cff31940192fb07d82579ea4c1b2a06a13717b376535d560f866fb0a9ebae523b2604653dc2c88184897a5ef4aa9d4ccae950b2dcf4cb04af3dfbe067b09f929b2fe53fd829950a5425d7033052df84210aad22a098021f3f9020b508c9c6c2aa1aff7ffe4f8d706dfb228bc91aeab36a2fd2b7a84a69b031fe365f090aa9caf7537c2fffc759206993ff8356c646ffbd3f84175993f2ad40326d4c33055632416447b23e2070a7532c309294f47b031aa13febe3fe547f124cb52bd1c2383e1badba59107d20adfbe3aafb04423c6972a7d4e57a64d6f48d9ff9255d3836697d9eff34ca5459d297b75999d7539b6957987a3437579ff06654a7fc49bfd22540705ef2131ecc985ae9874012095e5b4f91f4d95607f7cea29abc953e51803d2033bf2535c48ef9973))))))
(br 102
(br 186
(br 140
(pk 7 26 0x1369992c910b0cbe8d96452c7ee5446ab690cb3d5319f5fb3571fc7f845bf0a44c284b2de579bc5326fc9649ad481546c31bcb61a1706bdb9219cfbcfb2328a674c13ad859334de91b6a71ebfef789c176aed371619282c0bf946cb25b8f)
(br 105
(pk 8 29 0x61e12ecffdd2e2498d46b251778d86a2ffba67cbf7aa761a842aabda2ef1b8ba4feaf319eb8cf5bcfb2fb505bc649a7512485dff748aff7a2e536d37c171d96aa537113dff4974d3b7249242ee98cc633ecdc433431fbefc61bd57dbc110dfd3446f1a2c1774afdef2d94c93be8bb8bffa33c9fd64e9731e48f7adf951bff6e95f9bfef7f9cf4aafcb2bda2ed1a9cdbe66fa89fed19b57ef79cfebe980bf5e963905d85c44f45a4b573fde336b0cbe0b23c7843d7cf65cf0ea364d4791da6bdf92cb883e98c8f8b9fe29f8d7effba5bef7a517cc2fb1daf6f28b94dcb88e5e5be46d1e3c8f9f046fb6d47b0ca91b31df8e5cf29afdccfba247857fe7dadeb215724d85669aa28aae2a5a85a378ee7b6775c2f29a368bfdabc57a7c175fa3de416fb79fbc2fc7f483)
(pk 9 31 0x164063b11d663cffa7fa48f8aa2cfbc632fb0663579acff967cc92fbb7902f1d1b13cb6d357964e3a84a4a62bc5367832f7c8db2a47cc82f2c757bfc523b2c94f7c57965ff1a02ef53e8f793ff326d6fb516566537ffde0edc85c8fe9227e784fd47d2c1641af4d63d1ff325ecf8bfd31e3ae57b46b3358bd43845e82b1f24f32a397fa84e6a22ff4943345323ecc2f119ac194435924ba5625b3d9a5fd823faa8a4a7dff37a84fec32e91a2d937e51e2ce10dd5c2bce58fdfc4578c692bb2bdb4c17478beff46d0f15f3e5395e8f73da6f7aded25bfc745cb7ffcfe7d9ea841bbe59ccc5ec74d7a47dc947b4def748f7c8536d71388d749363f699d23a23c79ff4b799b88db5478af7fa84a5be2cdfc3b8f5303b7a2342580c0eabcd51f85646d2ce3c2e3fca6bd3511fd8c7a679f79ff478d0b31fb38afe905e1de14556ce4ab3292f664b25791fd22cd09e525428b9fe615791f66e906479c8d0754defe244c8ff98590d75f898d13799a87e0b69d2e43)))
(br 180
(br 146
(pk 8 27 0x1d848a64c8e804a4242a3c89fae52e55425f14d3602120c7f3fd283ab3295f9199bbd5b668ff3f8d18665a85f06a11b929ad82ee18cd264ca788dc533221e2b303368dd8c855f63ae9359ac109250ddac6f23ec20bbd09c77034a94bfde58649bbd093f9223bdf2133bb9e953507d44b13803170a9fde409df3708e37e04d4177a238ed8c696b264f6365bc8b16c1885e6f65210a51a306253a47ca7e7b88a76f9dc1a2ee2a10923e2a793ae466954dafecdaa976e71deb167736cb34a8b91f6d35048e8ec7a486d679256911c6ffc9d1b86a96c175389fec11fe3c5eb804173d63371238904ba8879b85e45e960cee52d834e6906d4e9a97f97a97e2854d2770bd4e376d1b3fde94bc8c34e5225f2c62fb5b9)
(pk 9 28 0xc25ece8febf63058a3726d89e09fd41513884ff3482d82a5ce9b6278d0689da82368ea736dcf2f7113c7a1bf60dd5c007ecc098e1560bfeeb52f245360868cc5197e8da3b58fec14cb7cbdb7c4ea59b63d6091d45e44f3198e395f5f837fe0f304f2e42e06abd453ef33fafc3a5375c1746c25e5366a238054e0ba9615759fe578367c943eef57e0bb6891b7c9adc8153fd867f1d8d7ff7c8c793b819d95eb09261ab36a81e1d2bcbe9fe929603123704cf8f4d657a6462c5cda3a653e4aa37ac983f04d98084feb26f571ab9af360654cf64a5f9932d43abf6d7fc4f85d4b7db95ec99a7898c96602d5c6847758d9d3ec9b04a54123748736da35facbd7f710b817694e9ab8d3ef264dbd93ec3f4d9ad7e7f473ec77d400de97a9952f2bda302ed4e5b4d6bf0d64f04f24cc871ea2d7b3f82e59b5705dc48c3ac33d208d09bfe3d354eb26e96d0d6ae1d488021a9cbcdaab3f7dbb88d7eaff26530e803f60d7f0aab864dac14d923aa27c6b1cd))
(br 160
(pk 6 27 0xf1afa9ce6eb616099227b723e28c16c3078754e89661ea8c4bc4e999fe77034ca2c429abe5375d4b119ac7937c8afffb7c63a7d1b)
(br 198
(pk 9 35 0x238d57b4dbe23b5c1726441c3957f38f7a726313bfe341702f365e9b6cc2bef5ae05d6dfa02f2a946042c35fd446fd25a76e0d05c17f6e26bfef8db7e28c2bcbe27afe68815fa3e981711dfdff11ecce4b3578175b05afd3333d219af199a69b8997ae7d65394fd627bc628de6d1a2eb7bfe49a9623832bd7e7539b7c4932724caca980420d0f7934ffcdb5352cc3bd1e824dcea720b4cc7bde06cd6199e07c2ff62de28d7ea5bdefbd5298491e89161a8b93a0b85a648f26bf9c89ca5d0ade39f92f82e5e87cffefa388f8661a2d4e274dd13ed7af2125317a0f8775589bae9b579be5fcc9dc6fa64efbdfe0ff0a8851375d1ef2f33a9ac2ed35f7d88dff2d82def6195ea38207c1a8e2f67fffc781f271ff8f2fad80b595797bf618e2bda533319068863b3c9bf781f18f8247b5e1)
(br 140
(pk 5 22 0x3de7b9faded553b0c8c57bf97d6da69b52d851e0ba6a3690de44f7d8c7)
(br 146
(pk 8 31 0x5f9a4d2fa2d33e51b1eb09d5c406a713dfe52e79b4db9fcee3b1e80f083529c5acd3ff4caf413345ba5895c89c638d91b357fe6b1e9c8978ecb2b780fc5138554c125b0b472361056d1c6aeb6b39357dc0b0c422794eb29d0b803ffa368e9d4ccc6c311cb7e4d5a5b9e3d7bcd2e26b3a9b8274dd4b108ec027311938a995ef935a66d5c4f5b61139dda1cb3a847aa761cf8034cf937a6fda13)
(pk 8 28 0x1d67f89dff2fc4e3b0fbcd8cd10afa2c37fcb225c4e2e67f01f57fd863e10ff3be40b6993c239b07ffb6931b08c3cbfea0b50de3b0da48b04b1da262bdcde671d654e5e8ebf6c3218af616d3af4c59bf1ff7cf15a6898dd84480bdac684d2d17046633fa2d5e6b466733ac12c94fbe2a5836a35145dc876fb7fd441f13d86a769bfc1649ee3f67ff28e4d2c81f3edc81dde894aa382d44beda1d6e5b6de3fd349c9a016a3bef9ac12a5944ddcc7326d1f8bfe1c95f13118c745de3a6bc57fc8984e89a383e9ad5eb0067cbf18e5907cd7c4e27f9d69618fd59e34cfc27d4c8ffeb7bed519fc5787cc6e3ef18cf7a6986473aeb4d9ccfb31dc7c867a3e15b14efb722797c470868d82def69b0b0c11b68682d86c23fd1c4737a36c631cd617)))))))
(br 180
(br 96
(br 146
(pk 8 23 0x26cffe1307540247d87c40cbb2a58f42d0ec32f4d6d0e7f89d7c6bff8d6021287812e44e5f4a53cc84270247c0287a8675c9e2e2f6468e4d9acec22c1894c9ad86a7508a8a8cfe8e4c9dc6c13a3687ba9826a0d80271cbe6d43c8f9e9942d563263be2233a928840cdaa10f4dc778dcdb9536711ea84543b7f86f84d53abc72374277392fe0876d84d52aa1368dc762575121a9b4247e379c836374a97d667532cc825286e0c0475dca3f331362e35a71eb8a2da1d867f9947ae24e39214a94e95cb1197a2d7495215ecbe45cd05a2e10b90613d0c8b47cea4dbd2eccf9)
(pk 9 41 0x486306d6ca512c1d7964cd46f009b553345dc4578379b29b745b7cbd373cbd933e752a75b786f017e80f9b0fc1631a151dc8b6d635cfb0f0ac566ff99548f347246012209bf542951d03d12ede77867bfe3ae3e5bd2201304ef82a488f40f5091c10cc6bd37833e25dbe6cb7e087e0bc2d9d09860e1c487f66b1baab2148f894912cd877a6e59e56081ba3f0a827583c5db779fa63b88857782ee88ffdb847cc70b844cc281b05d66d73d95c442f6442ef9295ee2a36386347611ea65749548c3c7a6123f7b31b8cf9967b2eba10dc953e06e8c88c4ecaabb2fd1466b000a0bad966d5d3b81bdb9fcb7b3f8bf6f71511d685bf560c68feabae218e47c3c080259b8fbd55600cf81e55bbd74b3e2317fe29c2a13d5d6ffb0a3ecf308d72235a088c8e633fc7e23e1af225f68c6e217987a8f92c2ea8d))
(br 84
(br 146
(pk 9 35 0xd51ff8bba7535848719eaa52ab562c6f4e875432b3ffc6e5db91f063fe0fcb2c04134b01de80774ea7f6ff49b778e0483772f6c6691e8a47fc041a9623a96f20331998a5225be6b04e58bd9bd8e37c1b5d72f37546eb8b3b94ab2c0f589adfc137a58e3680f48e447df38abd359a4beee23e44ffcd8009bc5b226fa9a865740f3bca562774eac752d96bd7f9ddbd514d435efb6e7a501094337bff8dc89637723f2e88263a6fde8c70653b19d41d773aed662b547a69c235af58504410e818f54e151dffeeb8c3fa5a802e931cc9324a299bb2cee167ebb0b22773ca5396a9ad74180f9e79bd209dea5e0875126717b72157fdd27fa64d5cf5e8878352c6a3f1a26a92769d5679ba03999cf4a35cc81b0866af8b1d285c5dd9fa4c98e6f6ea9b17d4e7f9db0ce79fd8586275598d75d2991d8698bbd3fcef1b264bdcce2e30869da38ff53ffc9b4553b98d1768d1b4d4cde394f7a1a7999266c7358a8159b68d962523c6c76c2e79aaf4ea247f1c7a73abcba5ff0d4d9e831cdf2064d12c31d9d4d63da5f1)
(br 111
(pk 8 28 0x12a1b6545cfe477daac2ad0e57935c4f5ad6f0f4dc46270cfeb3bdaac61acc67b3e35b2a927cd6ea138bf9f8f5561560a826bd4d4fa50f6e86beb559dcff5d5eef97a60a53f6c4d4ce11884676affc4f80894f5be7fbfe65c1354ca684fe513f95acff4a80a4c274dd2d04c8fb55cf209de635d5eb143be11b9ffab7138bbdae23aeac4c63d78e9527cbb76ad5253bc671f9fa35e34b)
(br 46
(pk 7 33 0x3ae520b59c53fc2a210b9fd6f7975d36957eb55a31848f1b3ff7c240b8301fff17ef472c64a05c8cef1e52b68da991e81e7720926778dd940d7adf6ab269b31bfe6b23f3418ee417fd42ec989c2a06756b2bc95ff31ba4d535ae23b55be3f1af88c16adf42623059de47d34d774df46d3e086e2855dab)
(br 160
(pk 7 22 0x3679f45a366e3a996adf7e90463b3f05cca328dc24f6533bea6499a809c4d75403537e8f5c74630cf13b8deab11bf532bdb7cafbd09f09357a59ca1d1b2fa7dfaf6d56cfdaa94ab23ec8874c56b8946ec26fcdeb2f6bd75)
(pk 9 38 0x72ffb3d4fd4d4981b674d9da58ea562534d32e5b05cf07d3ba9c2aa5fafd9ebd6307d7439842194be141fdec65c3bed61addcff13a6e8c6b231276f3686b9f04b6ca8eb0ee1dc6f44fa6836d1a9cee4ee13d03f00bf4f42e0665df1aef64db780c0bcfaf6d1aad1b9989f6b4ccffe2d502e84d56eb0ec29d46b57986f46d233707a173ef97a134a6317b1b4a8cea76e719f254d058ef26e3a5bc6eaf308919d4b30e09fa2ad54edc6ce3ad54dac59668d57aee0ee446b1e86ec23391f644a52ad4c226cbcfd4a2366b9f0ab674d984ef792519f282a9f768d61d9a7758f13ffecc3be84ee89a72f0dae987a86151388446ab1db6b6fa366f8930de98cbd6d37c7a6beb3ca5128f4d63b29f5a33b95e8de45fc37e2caf11a9cdb6f4d19c6135712f44a554f6f2f72a36f28ba7cfbdf05dd0c75b3094661cfc998840f0a88d169a31dac122f6d6026db8826f4e2fd338d6d72ebfc6bb7d7ae2854d24fac34ef9852695357eb979e3e9a36c023f1afad7abae26e171764bd9bcccd64aabf805ef62d3e8b9fde5293e5d35ef4d6130d71af84c3d66ddbd953a5de231daa064a8b9aa7cd6c6e5ff)))))
(br 90
(br 146
(pk 8 33 0x7ec83fa8cbd8e62c8d8097bd74cb88ab94f2faae85ea10aaf4e442f1472a75f036b06b7275f578afb36a9c42c14ca147b2b3a428f4a31231991b31c3d4ccff7d9fdc46f3cd3886c4155ec1d8d8f4bb0ab380dc6c24b391f0e88cc247e0b0eccd6cb1429de6c1eaee53fdc5f6379c454251c05f95ace4daa15e9fe38b5af9c5dc2581329acd4e31b4282d8c9d18e363d33974d6348d8f7a58627872f9dca2750854ee6d0d37cde0600b28becb3600ce89e141f93c4200d3885534eb8f84ef22119c2a7f8eceea1353b22743f1080b58698d93ad6b3b9e1d0a5af88065b79f40623fbf743513e5713b86bc5090aa9dcf1780d8ce3aa0fc0203ebe0ffc634583f108f435aa69ff9ad4214cdd7ca4ee45ef91f4c82dd20f)
(br 151
(pk 8 27 0x8d831d12d5e72fbd98c4e6ede365ea9dbb73f85c6b75634210ee294276c45d09fc023b7a303f60b54af1bc6d324673ed29f32b5d3275508873181e65b15d0047ec12f6af19fe53fa2dcf4c8842aa733cc3cf9d78fa8639df467a22594a87d74389f3dc30f59f0fcdd75aa1bb57168ced034caf442b1951ddf6d50aef8172855e13debc51db0435d6875ec77655ebedfd2adf0764326516278561a391b3261b5d0e81b557a9f711db33c42fb7223aa31dc7adee660617264f46e2bc84bb162730f09f4e4aa96d7d45ff077b498e3485d8773c72ee06e215318a757018fc2fabc7a50cffd8d2021bdf68e13c2c012141727bec218e4d6e8d)
(pk 9 33 0xaf048dd94da6ae5d7048fc7267b7dd50a55e45d734e9913cead5ef4165bd3b9f85eedf75e47a27a389b26d7beb848e6c750dea54762745c7a99a668a7c17b53a7d3ae6f416c1ba1702e07ea10371245f1f42943627d82f7a4ea551f05dd275d5ac6cf2fee9388d24e757023fcf84ee2016797acae79d53ee45dcaa40147cba7db9b8fc47655ec21e915f74e4c70a4a95ec13973d44c631a91a6e9d6161e8fe331a2df0a31ca2347ae97d82e9989ec08d5e1431d7ae544175b1a5ab91f0fde28765328dbae1d3bc2a259fe4285ba5cf53a7c1a4e954dffc3d60e190a9d16dc98d12cc39ca9ef532baa20de18f44040cf533b46391f8038723e44b0fee8c6c094dec85013215746f58e7abf6f613d1d36173d45b8513c7312cc6d730e3b4ca74273dfb09e162f744690b864ef4975d3ffdf)))
(br 112
(pk 7 25 0x7a86bfee9ab3fc1b7b06d2d6f3f8342eebbcb7c24a635a6e694cf8746b9af34d9d56f75de5d23baf5d2d4764bd7f1273313a36533fdbe29a506ffc046b7fc358a0046b917a129499b955a2e1a099f12ba95e4d3d20b2956c6da3699469abf4c57fdd2e391)
(br 121
(pk 6 30 0x163b284abe51bffade1792836274de6a64ee956aaf5e2c78544a0668fc293a15fb09cec8cd63b5b0c79b499e151a026572796a299d90ea6ecababd3912499968981)
(br 94
(pk 8 29 0x6b749b4abbf4a65b0d3ea10af54b4d0098116d4d29e3b8b1e3b2eb83d8f13e9544d602e797b6225f1ca28247dbdfaebd8e65774a88f49805e61552c0c9812f53532e7928ed6b2c7ca7778aa5a895e9f39ee4f65aa75d2a773958e9379cea6cbd7a904f654b38ad5558199ac0544af4dd89356f89ea604eedb5a7d799aad8ef1fd532d9c2ae79813baf5d72fa4ded8af678d7624cca8ec9e4cf0095e5f208ecb69492a3724d3e993ba98cf4fa535b5114b186ffad46bc314ed61aec7352fe512b69954f74caff73d329f1ac54374fca95e1fffcfb1b887c78ec9eb36757e86f2a2563d165b4aa20939d00fda68ceab6875ed0a84e7d86ff89)
(pk 9 31 0x9a794a82d28dee4f65e63d5bc27d2d8efea7369266e2cfe38a6ee3ae0919cd93504b1e64af076fcbfc7647cbd6a22d2ffc24dac4e27cdef46b7546cb18f1165b244ed4fceaaffe533c7714cfe8946de64ca6691fe28d6e40d4d59d36fb035ac12d45ff23ebe0de3e661b89ca44b7a3df227dadff47bc8a6f5ae508f9abb596a2694a890d495ab836ab3fe4e57a7cbefb1f6495360bbede67a6b58e727fca95093aaf547ae269aaf577ec5b78a67af4eea59fc6bccf3b79d49d273efc9a30b848013d5e82ebaeb84bc94ef60066ece07ad7f71b0d77acb58c861ac1b37b96a8fb32e4e367b27fa9c6f61868b1ca37ff8eabd6b3aeee1bdc802910dfe28e402359bc76fe5eb679a35d2e3cc32960b98d35571f37c4f30dc17696a8d2ab52ee9c97bc98c9b0fee4331b229bfd3fe0d4a6711e1dbfe6b06cbe47d8ac7ca49808939f5bccae5a32bd824a9b89336b28973daaba1a3f)))))))
(br 96
(br 192
(br 146
(pk 7 24 0x1abf93189370d25bd81adec2a12c8c67a993587be33c963cd8b9d49b16a73268e14fe72c4d865f3296f59118844e0ee7e36154cccbe40223cdff9940f53b0d1350d172f91c2c630ef1b118844ed550a66c3792f9b69d45d32a700a1e23cd05bfc8da2d33c1)
(br 118
(pk 7 30 0x6a8c70c700aa33156677bd42ad6af6aa7d826e21b11a75170915f56df13bc82c01e0dccc0caf37721db78c2528af226d6be2cd1073e4a542d56f8f4be1b5bee8bae4bb6592151f07c1b05b0cbea2d56304eba59a250859421f29d8c6335e7e31ef87fff)
(pk 9 34 0x8e2a0d42cabff1db291be2078844e03f0ad5d43715f4c9c9d57ac32e86c5f67bad4e5df2df37d4ecaac6005ea1b53cbd6cb798f6371d77be43f18e0105a1372756f8e48e9b1630a7f29e9e58663ba1eb7d7a124fb1bb91b618557b3bffc72af15e65572b226ded08eedb26aecc847ca7264d5e994a9def6dcf32836bdc2d61aef75406e687b727561995acaf16613e235b0aee09cc95fc8d88dffc1f2fc2803854d45dbdca6657929cdfe7fce472ffa25586eab0ecf40c07443f259d07fcadf7e9280a444a154c613a881965bea14d0fcc644d07fe702df1db0d6f5097dfe00a3e44ea31ac379d3fc59ff89c47d8c9544209802dbc4c2be759e21e6b7e8dc4e630aaab0fd1c23a0bc570267a1484b0550fc0c948fa7e358b30143c940d0aa106f044733f885955ffd441f1198c1b253bd820f3d58267a895e47ee8af07e476f9b723343ffe27391cb9f7a399f02c1bba6f8f5170fc829ffd1fd8c857f8efc443c43ef59faed1c23febb84c6993fdbe4a5dbb89b7514fea8d)))
(br 98
(pk 0 0 0x0)
(br 186
(br 146
(pk 6 20 0x22d51cdfff8b09c44ac807ff17845e5ff9d8dcffbfc3b8b9dd4e528b9fe3b5461ac32b2fe3667fe2653bfa39e4819f29824fff91eb6c4fac758acc4bd846f03fc9c86c77a2cbf820b)
(pk 9 35 0x651fb2c68557a85aa46ffe7f9aa3fc9e89eb8708c2fde7bdc70e91d362268e1247c61cf2d51f05a6c3ac6310fdee3991178133e9f74d86791386ccfc27be549a5e95e1259390376671d2befe26accaf4c2810aa2e273fce647c42f31184a2cc13f78c730d468d93b44db55c86e23707ec9db1a26ab57b0c7aa8d1b36c57d111d421f98ffe44e2cffb4cda7fac5667336c741ff9a1e11357b8143cd5e68b65103c431ceb8111aadc64346d099b6a8c65ffb8e84b1021d95e87a84d43f6aef7aad4c37a8aa36f8f566c38d47b95e68b998592f620981ec68b2fe139bcc2ab159847f08d10987ded555570a3961559ef23205e673f208fabc0d738418ed8f544a723799eb94db08e362bd8a7bdc74a89c3611f1ad59a22d5e01fadebfe4dd115f4261473141de2cfb781b6f102a38586b118b667b73fea2b361cd8e3fa8de79d58b2478211e3609f28686c47c319ee461e9aff11c2caf1cbc857b2ce987a54b2b2f5d925698944b558af8d876ccf0d922c37fc534771102462bc2cff6326bccb2ffb0d1b61cafc11ef72c8b5755875a6d53fd8271c8fa25acbdff05b0d2adb7f))
(br 146
(pk 6 26 0x11978ed33e441e057a2706d6237473945c35099fc9b651b97cef9a036819d299b606f04f33322ea76311f0c47ab32858c713)
(pk 9 33 0x3fa685189aaf9d0df4cbdf269b18e437aa122be6c6b511fe5934f7cd7ff23e67a38a1274dd441b2c9b7d533d5634a29b0d157ff35139c9657a4a6b4ea8ac4349bf28f949b4d1be7fc5196b2f66bf9ec8cd29a8fee4b2654984eda7347486a235fbc166f5427fe65cf486df3fce670347d4c667bdefd1bd63de6dc34fe06b97bcfe0fbaeff67faa1d7584b2c4c4dabc10ec358d57a9de32f9fe2703fff796ae07e660c72bdadbecfcffa2288afffbcc6a259fe270953bcb7e2678d951350cc3c2a212f89c1a16510da9c8969102ef4ffa25b5837044cffcd78605b3cfff94cc57bfac80360b595787e757999e3489967fe2be2e273fde5be47c27c3f78ff02c1b38ec98540de6e5e272278234cf3fbcb91946976d1761cfef223e77bd0eb181f03e596555be06633918e0865e82c3a9560b7cff4ce8947c7218dc20643d303ec6a2b1d2a6b5eb90433ab571eb97873452a3b591ff228b8ff4ec30effe39c10fc0da661605887c63fef9fe878c7e4d5c81f780b72ff83ea2cf00b6b57a9ccf7fcbe414cbdf870364e2bca5e165f33dd718e997bc8fc2836eaf6b1fdcb97b22127f8b3ff42a3cee1)))))
(br 186
(br 116
(pk 0 0 0x0)
(br 90
(br 158
(pk 8 28 0x36cfa3ccb1769804c4ac56f1ea840d2a656a9978d4e79394723606ff14fefdf059be9f2791b6b23627bcaf8a7056f60ba39c9ac167f1eac91b23e18ff1a0ce12a180e846ed3b79ab2b0d32698d05834b2fe36e165acdeb30d7933d955207897b4db4d1f4f8b25ebcb293eb547c37fecb04ca60bf78b25361a8425c5cf0e86a9578cba612f786fe2953ded4857933e360d4a9aa862161bcbdf3e23fbfff)
(pk 9 31 0x1205d9ecb3e995081b3d13ccbbe8b5390b17619e4bdef8548f993961a38fed617b94d636be3282f3612f79ad42773fb0d645f1a23859165fb7902896f2c313bc6e3a368b99614da15095382d7653e23bfb4def6fffc086899950344338fee4b6f279997988448d12deb2ff86ba24e12d305e0805e368e2753bfca711ffe6a6b7bc34bdc1265be6b510d99e1c5bd9f9517d163d53a7d944fd2578d603ca278dafed4e7ddd910f3b61cc37da2d1c5961c54c3ad9136a17fee1414ede45fdacb4d131d93c6a6b99abc27c6c5b14287bae1285fb53e091b5139239db307cc8b65352db05f69911d5fe4727df90b63586fedef75d82af11e3ecc3b62795f170ec8f38a36e7edfe08eee3b5631e5b4289c9b6d7930e89e560aca3629fbc47f3ff825172fb29fec3a3c174289ef24279840e1c4ec11089e0baca3c2cf25157cf80b5fe91219655eb161b0e0bb7c8dc289e8f1646a55362be7cff45da68f9949b225de9b5c476af4ea85d71bbc6712df7a851bbfea2d68ba5457f94f83b71579166b1dfda7d450a9d1ba2e9546dc88b1f8d0f557a8b0d7b9b3eca144f4eb2a2effa362459358685c16e96783))
(pk 9 28 0x2f4394fa4cef74aacbe37a36ff95e28666cb2236451f417748322cbec3964ff4dbff1e17ef406ffaf4d26b7946e3cfe5b0d13a385eb286bf89377b0c1b2bf0cba4beffb3c1e937ff4f8365793f379b65b6563e2628eb8311e0dff01f498d37c49bcadf1b7e38ebf119d6252c8bcd4b36943b7c9654c17484eef370dd8213bbd8a713ba9caf6560891de3385f4c1b948537a3fb596417466936aa3cbd31a7caf37bfe2bcbfd268c6f1314dac16dc255ca4d7a5f2bcc64747a99a6173e3d2f9eca9ca6d53146752cee4ac885e791db9ef1b0e46d1c7ffdc795e0aa9dfa77255914fdb236474c95e679dd35c7fe5e8bd250d8de695fd26aaba429c791d7b0657964ee3db69f68f6b3a47f6bca27fa48f7fdd3e4e9ca79bd04b195e7db5bf5a995d2163a17a539f68d4edf6536890263da9b701bf57b45bfe629b73bd5ed54d82ec10d251f8354d36f8caf6629bbf5be0b86a6ca611c763d1f048dc12a6523d89d8271c11f63120c528d95fc4ab9532c5c3b2ca364a2aa91f291654d56c1f20d7f916851e9648f8768dcfc786b0de981fc6ffe7fcaf29f4b7c17ef)))
(br 146
(pk 7 20 0x45e7ca1c2bafff8b291237051acc289c06c63fdea391f1089b47c3236f21b0dcd4ca25c97b0b07faa46e6427a1412bd393bb1a65fe4d90f53b8150cfe8b9fe374eb573fed5cd71b059ca66bd4f808d6f23d46fec3d357fbc1)
(br 216
(pk 8 30 0x1657b3599efb4caca152aeb3f8dc24d5d745c2abd3fd1c4713c358d6351d3ebfecf7e983137bca71eaf640a2cff75bc6ddb89eff83cf79fc59009fe12a1a18853b0a35b557857a1fab8d6172149c67c6cc12bdc82a7f05c40a3a64ff6ae2746ce42c3fe4f43d1b08f1b7f3fd32f7b5739df0e4dfc8165789e996fbee66653578d885bd474c86e7a6b630242e7f50bec7ad5c344f53b0caf9f)
(pk 9 27 0xd8d76f7f17abd821d6abde0da2d5dfa07a54720d42392737fac248d89ffe23bfd0f3fe3d9f1c8d6be2775b29fe60896fde93efb6a2f85c27a8f98e5420f82d3345d6f15e7a6afd13bfe6559f4c86fef4a81e0bbac259e05f915e409fee5ef22ca39821b5d946d7a151bc7ff4aaf543593f8367553bca376f3913837bc6af26ffe06f053e8bb587a1715e7fbac6eff81f334e81b15ed6a71da66bb2bdb0c24812458207a86273fd6f05de457ffd1bd5c7593f3a59239de1a52d19a97aff45dc9ad8c1503efea73b9fe999adff2451306f36e48f964d5c37bf0a7d97a7bc594fbf60ad0b59eb7b091ada93a1a7b167c67d89efeaf03d290abdea16b57887609c7090d86b0dccc0dcf9ff9503fbe2bfc89cf22bcf5ff07dfa278d86bf7b909ccab221f7b165c9ab7d19a668dd105cc7)))))))))
(br 182
(pk 0 0 0x0)
(br 162
(br 143
(br 161
(br 171
(pk 7 23 0x4fa7ffdea188c7b7d9f74576473b79041385a7e3609098dff91d12c3443bed456f2f8ec4e4150d8582bd83ee7e7a88c2e4af137d85efa7017ff53bf94e1afb794a82e0b39bdeff92814a77411afd2f2f)
(br 195
(pk 5 14 0x454675ac2d661df675ca4593c7565b2d38d7357d4b73c7adf255d)
(br 172
(pk 7 15 0xbff7843e7e71fb16c48cfc9ead3b5bc2fe579a7043f9bb22043bad02adeeb5f92bb995a613d77df12dfada4573c0daf2d82a34ed3b8ee439283402fbca7da25b6f8206e522c2d4308e6f1509c43e302eec816b60d699dcecf78ee25ae8b3a8678c9c455f09cec2473c562cbaa62521b79e30ef3f65f2458575fff)
(pk 9 30 0x8cc7b4d1db0d6f6a869ca6bf5a25a9d2a157ea260bbc8176dc95124d05151815e5a66bacbd1f48a9f4a6d5adc20d30e17ea2b44fc3bcfbc790bbf3adcccfc3e54624327e1cb7a984dd11597ecc39667b05d3ebd4fb730aafc1fe245a9d9f81e13cf6d572f26ffdc5f61a6b84f7565c15f3edbe257ca336abad43279d6bb5a32f150cf61dbe5629d2dab51436f94257fe30f55a2d5f81519805aa4aee09625e502a3375b684f6500dd93c9d68a0915c318624755fb78ba64fac022720e56a926cb5f9cdbefd4a92b0c696f3b2860ec24eb59cd225fe31bcbebb6f1ac944aee122a71d783de9b0f1b5046dcfc5f1e371f0f94f17d4775bc2402fd6ab3f73329199a5aa7302bf4d78b36b882aeec330dd22ede4a64f2c681f4e3871073f38b8ebb12c78e64c3daae24a1b2bff1ada6017e8158653b98f5cbc0f2ceba5b1bc762d0b8767fde33d6189d430f5e3771b44881f21bdfa170dfaf26fec09f1afe546d69acd7f4e25ca615bc8acaad5fddc147))))
(br 151
(br 119
(pk 4 12 0x2f229a814a6232775d6bd4eb14ac9)
(br 112
(pk 8 23 0x65611dbff3b8d1df9476c2d317fed1729e24924c5f4569b6ce2c3d61e8ed65e2570be73e27505f0c01716175b4c696a3ff8dcf0a8bea5bf1615cc325369c9a65eb1daadf6a7613bcdb1dec2a775994767d57c0acd0bed3ea64dfc463b1fcc76fc90cc3bffe2cd57e2bf536535bc6ea7758331d89d7c1f2d9270e33014bf1330dff4a3fe8ee4fbf78ab02a6c463c73d7ffd443b2725ef699eda28439db1a7439f6762710a9d7b758ae739f)
(pk 8 30 0x3fe8e78a4275025949b68b7da2ea74f9f6473d09da73574061605aeb9095d7a48f493f66da9c12c0ff029f4e6bf05ae884a7a239af8beca1eade2dffc4cbdbee7c236f8b4b3b7bedc9d83f9d8f6fc465f0f70e59dd05c9ffb28d3bc53a82b86453982d36ac6e17eb435efca92b78dc8a492170289e1c762fa48596c8178ceb150848cbfa28b95639bbc7b32afafc0b23bf8bfa661fdfff08492be4675734ab11c76bb20b82c552ab7af6498873fa6a895c7bd7cabbd81b4d130ad3816ab59814ef5fba84bd960b97e76ad09d14fe731ed354ef7b4c42bdcf80b93ac31c7ff8ae39decc35a9505c733b7f4713bff61df9de4e94afddc3b8b917a710e1f28b0e2335e16453ff869a61ad893472b57dc808ff8bc175bcfed305ebe4f)))
(br 121
(pk 9 27 0x4e91b67f8237a48eb0293b3423a78d88cbc544c25c108f27e4164df71936ba6c93dc6bf827814d77f0f6b30d6876191b769bbddd4356b87a27e0968ebc30b6363751c21688afe75d78228dc02071b39b8ed0ec22107cc3c4382d45864bc2d53a49af56a9c95ee11baf3af7a2c5ac29b26e0c6da1c4211e18474448d7e9a9ee84e08c80afc26360b306e8979aed0e2dbd8bad780afecfe36bf29d1c5a0b5144d86f73b0e5e8cd1c8def69b082c23a2779867f78d660bbf569467d1ecbf07f0e3ad388f935eca27605eeba5ee9ada24cd31a68100985274407cae09173705d4ebf1a02376be89b73bd66519a9b05d8a1276feb2fc910bd66370dd53edb6514efbc377bc1f476a73b5aa0bacc14a2fb1d88c341761d661df74dbbedd7835a17403e36edd4bdd6cb122707d4a2d34dea206682d668da9cadc3bde2d0282e094b09835fcc3e7e3ac0fa8a2405a2769a81ae92bedcc8207d096bb90233734ee84a74771b45a8e5)
(br 116
(pk 8 25 0x32b89daf13d5afb588f63d41fea75323fea86ba49538819dcbf9f4a96937fa628d35a498cbf56a81bc6ea0538b901186168080337c424e49373daaef06aadcf6582c4f13b55f6531ffc803d294714af8d3e5f6aa2e1a769b80cf70cce212a715cbe47546fd03011edf627981005b77481668394778cea9f014abdb73ca64a73efdfa6040acf829da7764d14992edce2a433ab2f551f4d5ed9dd7e534ab9e8a07a8a02933024fc01f574bf437ac0a68b1773e6dfa0102b0c3457749de618ef1b3d237165f3a80e9c22bd509d58de051b8e56d35f61b3ed709f055f9de24931bb22032b8f54ed50d4cba6e9967a94fa446ce45a0ff16dcb39966f5d25596f5122552bbc345dc32b823f122bb53ee975027a75f4b)
(br 166
(br 119
(pk 6 23 0xe900b4c24db905bb7621aec897b438b4059f3bc6d44d778ed7966c16a9b738af568c5a84dcbd7b35dcb8868fe16f164dcbe492a57)
(br 111
(pk 6 26 0xef028aa2c945fab13902a8dd225e92c99b5178cc4f35d12c8792637ca1ebf84f7b78c92b616713c7b267c0a9fd2ad7a2c85a677292fb289d1c60afdd27d1772328dc579ffb)
(pk 9 26 0x16659b0e5b0b648082efb13cfdd33fed71bb55d646c14a7e9045056ae0dd27dc8d424d666dfdd565b24c55873ddfd272bac0596e78a6eb3d9a69d2b8beda00bdef669eabf42b9668b154eac4d4da49b9ed545dfa05255d1bb4c18beb1d747a7f6994bf495cf179ff453feab75f12ac8daaee89c27f711c544607974078abcac53a23a23bc934c8e6abe23895fe2ccfdff1e95c056988d24f19aa299405177e81a2c8eda2ee1d469cff9094effb9c1bf1e6fdcbd1b028da8a3725304be0553ade2305dd25b497d818874653a7c5a8da132f91c177d9fd75c89e08be6fce4478b35cd3394a38fa327c19938b80ee8ae5f49ff872a7bfeb12758c534a6d7524be49905d769b9ed7891b8f627402d359a88dbf5f97b89d75f73e09a76a9ef324953f48d2d32bf8da6d7bdc8e1eaf8dd96cfdf621c5a2107abefe4c9190f587b547fe78fe5f7686e4b1b539320c0573821ca2cbf9f53a4badd39312bf894f7f46588dbff3cf4c3c2f306654524be15e9c6b3e3bda34dbed199a91cbef189305a60cffb945f195)))
(pk 9 34 0xf7fd6a9de37209edd914e9817bf4d1994d95d292f535416a77bc0a76f3068b4deb174abdc5af782cc33e5f06e5ab93e7a7f491bb28af7e1133b9f5397df6f237e2289affdf6757961a362bba525948c228be2afd0bdab893e0ceae9053dfd62def25ffbdcbca4ef7eb8ffcbe7f1bbac8a021bbadc528e69630481ff90f0289efb5d7baf6e927454583b366babd915823721f94ca76b1c2710f3b4900bddfad502a924bdd2a542286f12c912f24c0a955d517c7d63a927108ed89efb5ee7c27658967fc2c9f7f27d94955d0abc710af7ff32a5609fc270b2d09c37ca8e3291649ff652d1db5bd7b7d83e3d239182d471a32be23e54fba8451d808a55a2a1ee0bac575d945c221be3e22dbd7b30dd12f2ea39268967f1285bec4f11c8c5be3094ea028b2f8b4778615ceb4b08e5ab7a136182d44a4e385746efb2fa9622e0b91a037f294db1da9c16deff1b4deee4766da9dab9e688af3e254729f461d87d860377bf00efcee2bba55af752d96d7b0cb556fb1154b34bded79b6c31dbcab4bb3efb55ba4176aea31b492f9d44f45b2893fe17c0cb645119d4970ef1c6e1ee18edf647157ff52c469f2578e37f51ad7))))))
(br 151
(br 125
(br 178
(pk 9 25 0x6bf109b90d97c5aa37759cc4649b2c516fc1197f6aafd3abacb10fc082aeb3ac4ef4ebd78467c626fd55a7d83e21d2b872280ecdc097b7e0275d7446434c093f69a548a89621c93a5986d79aebd9e8a5b5e99515688c8a93aa7a480967d67335d75da4eb0d62d3296bc096e0542991a32d764d135ed4ba7084d72cc57fe2f621a752c4e457d8557a76018a976e6975948f52a34a27963ad66bfbd78a07cf29e8787fbdd797a5fd3d96e7bc6bab34501ffc4501ffcec7129c3e026e07c45c39910f53e847acd93f4d34acc02d76dc211da6a4bc510e7f08c425a0aa2bd4d750cc627bec45275ebc7ca38dd36e6b84fcb4d29dcc6dfaccb012ce7037ec361e5f9bc0c9142a4fc0239b4b4c931cf5e702ed32d7f665fd9786f31cbfc38d394f146f70259c8d36743d0ec184393a9d86994a926a5f8c012ffad426bb4cd59b0dfa1d745bee8057f849ba8d4b89614e37f143cd2b30dbb4f59d7af2f69670202716baffd43788bd6e271c26bb4c0265d99766e9219eb96fd6f35f87ff59)
(pk 9 33 0x165256c5b77ae82b962c82c42b7af6f189ebd44b2745c1511565d716bae6c76d2a499a4a68bed12d7b45c172cc02ffbac015ebacef52ba730bca20dcf0d4acfade7fe9c2454f442da6767fd240205b27887603ea1f93f0de5bb339b4c8cd0eab0b49d8794bcbd4aacce676375d73c2f6981bd42716d628ab22d50ade8ba9c8738bac4f38a76b55cf2285227ca27a7ffe21d2a651aa7509e8021788c352aa17f1472c7a9f2ce18fe0b02a9fbd921a37a783bd94367d87242dc945486899a59622b2bdef153e079fffe654d21dae087bc5a7a26945c8ad7b2d9f8cbffa2e4e3d7d92677acc439ae8965ebf8017f22b4d7e37108b476f140d9621dff45d4f869d0f800d3daf0fc4ea7923b35d2a5924c6f07cf1dd3982c35a74b1171b951bacd76bd886f55bc2aa1a768f5fb2c9b3f75da6a11bbfa9661c9a7af6f188765a755acaa775))
(br 165
(br 161
(pk 8 26 0xae1d2a110cf423a7116862f8de4265409b630e3d78d1c1e53cd06f3d6993c37ad99fbbc15bb22f8f6e85fc3bb9164e204ec65212054e270b08e4513a25bbdbc71de309f8415cb69b3f53e185d472fbba99171e117295b51fbc2701d3b4c3b687bc522884be109d82def5094eca1f238bf11831460b50a98351f9548f1089e0b07d16d3510c86a87626ceb102b55be450d69034a3eb3e3e453d549b73bc4e7692842be0b78a23cfc0377b7d126ac416a10a8f4465b5d7f)
(pk 9 32 0x3f8f54e22e50fa3a7c71c8e44c4f4796b43b7c7a1511810b91ebc62fb791f4e1ebf83d0f82591465d9e196fba2cc3e160688a5394dbd123adea72ce7f05acbc469965a09d834434f034548f27a6dfa0305758a332e1e48dc5323e89abdebaa15bc7aa7ab4c3d4e0f82cfec32722c5b5462a38fbf5981bf41f119db0c6eeb30ca361c77d3c167fab2f8ef8f22b0afc859365aa3352757d1350ca65b30f8c150d44cecee4086504b22c91d9028981a7c7b3555a8938bfa617e3e9c5f2feafdeb79442c934f17dfc27c330dc88f92a75ec7ab7ab5c08154f109c91865bfd305b08b6fe8e12a35326df8a62182588e3b3d9c48bc31312afe53af11c3e92b86d32b56f0656aa36ae3d059b6069f514d7ada9cc3a9c81119b65bbd89d9577aacd30b56f4a897b5e231b44a25fd6fbcbf2706d3c3e024945854fe11cd29ade0789cb63b07c4502a39c5269e3b4370c694971c22fa51b709dde7f619f26e984f4e55c781ff79960d4772d7))
(br 115
(br 180
(pk 8 29 0x7d97dafeaa1a2e633ec9e457ec8b442153d49cab0175ff507d78addba2e15139145b3a0d59c7f43caddbeb1abb5dd70e4f914ea2dbf1feec835764ec6b8d7f51de3f5f98e0b7882afe2105ee88a5eeec8b4a48c6bbec76ba2309eec854b30147114be45967644c65b1bc43b5745c4615c389e6046ba2f082cc3a38fe4e757de4c228b4b31b3e48b5764d21a749b7d93dd6bf32643345221a28f)
(br 205
(pk 5 18 0x1493aac0961550c4601364ec160fa69fdbe3d7d9d4d7)
(br 190
(pk 8 23 0x17c3de100961fd8b4def0587b450f6fe068f11ac93647ba3d164545f3b2ea3c5a2729bedc096defa2149dcf8c9bec7b116acb3c9f76dc087bf7e1d7c812d9d43d85854763f91a3c2336eab6996e8a7c046997d643d154fa2c5a10516ac157517dfc5f272cd76e01bf1e30871db07d6872dac4cfc8446fb609d130f0fc10cdb11cb564fe878e043da28f416b20b9fc3e0dec3d0c1f0054325ecb39d9ab7d14cff461f64ed9ff022c44543c04dc58d0ca5432df3ec86f9fb460f8259431db2c6e0ca25f0fc10c47bdb0ebac644b1dcf8b387b47fd8c2596c4aa52fbaeb239d4162a1d88e0223f591b9)
(pk 8 23 0x35c9e35eac0c7fc98fe471bd1e7602f8778d847643c438f4e4053e35c2d737b0c73b03cc3937f0041ee1d7c0edc051e74170b67d1e399bf661c4272c67db4c0f5f8f5569a811629f169d5d6d0e9a61eab7f108f48c168dec39026db574d68713d56fe9f1e8a9be721f26c73f637afce3b2606636875583e21c7ab62267513d7c6df5e408debb284d6383e5b270e2379c0cd9f65518ebb2eb3ba20de27472f944db05cb38b4b6233b17fde1f83e2fcd28e99f766015fac87678b65e273c57213c218fe2a376d1ea2162f8f55f3fa68ee43065efd94fa3d5facd3e721b2e40cd4a54432a5e078add))))
(br 110
(pk 9 31 0x5bce65f06ddcc2e0292493931cc220ce8df870dbc95bc19b08a85e56c660857c6843349f83babf50208dbd45615385e8131b8053ef1513bf0ec0bccc5c23afd2adf486a78d3935ebe9a0d695bca66decc61e1a0b9af1578ceeb25bce605e11b75bc76455f53d349e2f84f139d4e49161b2d1d360587c087449f97a45bf11e9c5a6becca33e7b17ca7614778cee8b9ca7c6fa661d34eaf56b815326174f00fe1c6f3dafc3ea8c6f493b897a28c704303f7b30f1331943278ee76c9dc988a4651c75114057c1ec9eb3493183f4e50d4e898c705962be7661cf94e45025b2c810a9046e5f2381602e4a78a325f1b821b7c638bdbfc28e9f212f402b0c43f5f7a2fd5b6e4fc9dbf168bdded8a9c2f7ab980f11ce6ab392fa2a2c1f6b8be2f8f6caa8b1bdeab3569285ac89b473959cd32c6edfd330d9672008857c01e04e201fd1b210af9d82a0b594c9267c41029a51401391da9fbe35fc7027f3d84529d6a7cd513bf17d7aab07dd4a2591e89d5610d198c77a89e07e9fef)
(pk 8 25 0x6be24c0e9e47a55085f3bc7a023445c3005dc751f93b3e29e43b514b1bfacb09cf5659671bc4bc43a77ed6277118144211d3c34c2014d9dc4e8e1679d23e1987a718718e237e88ca9dfdd49f6ad727efc450572d84e794b39f4ffb6875fac5765a9848ad73ee7411a2d4b3f817ecb6ab3b513ed7cfba70f4ff863f86bd3fedd401d5c9f27d4b46178b5423d512fa96a7e7e599d4bea1a8411d594fb361017d9de50ea19f1b987a86d0ebb2c2ad3a97c51b502afcee211a5d2ac0bf648bd5aac8b575329e225afda8a8f53acb138ecb355b812288455d98de76be245fd869a778f1d43b618554b8f24c2f09e6e29915ae229d79e0a831d69c45771d70cd8bea219d5874e98c9dc313d8647a9bdae1469104f1ac3c1b4b02337d3d66271553a3f1)))))
(br 127
(br 163
(pk 8 28 0xf1d846821fc96715d5a379fd249bee3fed4694ef39415530b54e3b63dbc6f28d8ca4fee6de7584046b74f70fe54ca8966a955980945494ce605f2c39b62ba682e7f28ad947ed7b5597b2559bc6154a9cc0aab46cd7dc4f74aec78dbe19c45fd5aea26712788d660508c2efb1ff2c0bb5699f71b9a008f52baed173610ff24e69a34773986807a4fffb8451af22316af63d14eea6f28b6f3866538f95edd72fd14464017153bc6e29974c354246cf4d52a7f598147ff761ba63cec39a2a7542f54a904da2d69837933545862b877b2e8c79d3ef4b)
(br 183
(pk 9 29 0x39dd53bfe3b49609af257810d2f5a4e3e4c24f02948576d252ff04bf49ac8594882c764abf2d0afee23a3c930d1dd4e0b55967bf23f81749d215778e9df7f7fcf182f1b23679a21b1609d1d16be2371e15ba26c4f0fc768b0af821ab7acd1c9b07bc56ae6d82d67d4593dce2bd36a3fad2c50ca1bad154b2575e8edf78a7f24cdb11e4a3d1b55bec4677adaeb4b9a3bdefb26e890562b317e3cef52ced17e4153bae88e68efb55f11cc8ca20251759b48ec31647a966e7ebac146af1ea7c11e7048ffb13bdec2a752c4f2d915d71b0db7eb7b5fff1e2b9bf8da945fa3af44ea5b0566237db575147aaddcbd60f49464a99847671228eef4948e233b48ab9fa2e3d368e6bd7705773a718ecc6e23ef8027322b7dfc2bdd3dfa43b0dff92a539db451736efd14ef8df0736eb1b9bfff25c1115e4952b4b22c16ad17e9122987b371610d29e2c1ba60b0aa3b573cf8afb59cb03d61eb79b6f2b28b0ae3d7950d7a736aead2dbed566dc4b30f172f68a36f15ee11c5f0faf736e7416a260a259e87be2944ec896b24e09fcd2c1a5961cfe5f11a2c54f788cff4e1f)
(br 191
(br 119
(pk 4 11 0xf1c6ef4f22a7753b4d24da8f11cae95)
(br 161
(pk 8 24 0x29dd67e6d82e63257b605c9e453b88778df61e97e2b8438b40ff2238965f6873cdd7d8815b29f2aa9798c44b698170e4f0d24f15f268e10ef2167d9023796c5aca6da136f83e279d94ebaf6c4f44b3bbc7ff03f153adf255ed4223bcaf7af5bd765a1c8a23f8c4661e2390e3d17f2854341f05d687af2a5eb34266d88e5721327ae96fffcd021fcad94e6f16ceccfd7cf14b4f16b4168871e83ef950de3653df12c51b4d886b79defcd788e1317c2dad1a7953828d31ee5b5e5b029a819e31196d1542f787aee7be25ae88961fb780f9eb2c6ffc0dbf47ab48a8fac2279b71ac2645ad91c8f3b077abdd0dbff569036f047abade0f8872fb2a904d5cb4345bf564cae69fde0d1)
(pk 9 21 0xdf13dd224bb92f376fee28808bdd3f97e802ee0096a85beeb2f45484c9e6fb2c921ccb74773ac54ebdf7f35e74917aff222baedf7f6559ae9d9be29a50b68b9791e766a29bc829351ff61693cca7a3fddc10522b66f21e504ec948e8fc9a7d50c6e1de57d9ccd7a86731cfac5732d149afe7b9b9dce2f759b0a3869cb7bba468e6d49b95e2de956a2bf1e9b6fb35e4ec7c923eb4f3d67f3295c737ba380d9468088ee9350e66d897e49bca652d2f468dd5b772aa0553bed3ea9798c355637a1378ad5cdb6551458f43ea3163d10ebd61239a944dcbda19fc0a0432788ea25709fe427e1c1a0da1dd3c8044f32f265e95c0b1efbc15f288b3cd16d3bee8b6bcf77f1369daff24e83e17acd4261e8b15c46c1378fe34e97b868f5e4b674bdde776f244586e09cd7c1e8ec2f2cef7b082e741a8a3781f5fca28e0a362bdd3de53f4924aeb79357cc3a49e9368404b61e0b3063653ebce67f0d25fff)))
(br 119
(pk 5 14 0x16b98146e498ff75a66d1fc5416a28f1ebc4ae9549)
(br 187
(br 161
(pk 8 21 0x1e8413c997e658dfe4ae36ed225e025d997f84bf050af74b669ebc2a009c712f45afcb4f21707a4676621a54a1e26d38e10085a2a11e086f44b0a94a2dbebb225fe41f3502c4c16b06276f1cc2337fd87fe2ca1a3d2f0ae4219b794df660b4df6050f8d6741550fc8518e61f7e814d5a68f7d9ffc12a3279efba69c58edcba13fff9405ab542d1ffd431f65437ea859fa2ccfc3f8705d09b97ade157da3c7fc9e89dd23d8cbd5fb2cd4ef7db9e457c7dd6d6fae0bec9ac09cd757f4bdd607ec73e3f764ad5b32c2b91a5574e66afd61ff85aa5f6f06f8b278d1a863b2b87a2a1e9b6defb22c5a4f179932874bcf143e98d756f896168b67145efb7c7cbebb2897e47fe25ef88e5f87dd615c044fadb956f35021fbce2caef1dff652fd32e98cb1efb038b30625b7c8fba3b702d1)
(pk 8 23 0x47bc9fef48fdf74802eb731bfaf749d9bfee153045b119de8c8f749fc7a3bf187678d7e7b945bba0163c7a731bb2aeb511c27f9698ef1db802d5d66080414278f454024775ab5cc51f20967f09fa331a2cb5840edeaca5e4f11e364dc898fd49b843211c9ab79695dd24d77357dbdec35191bb31578237ba1349f16e5ef191cec644c8cea578ba4bd377bb2638e470416e09ae10c9f67374828c1279cc5a45c4dee011de9273fb318af4bcd7a36771e1b99fd17bacc7ac8becc7941f5f3c9823b490d32a4f9a4af49d31b1cd25136a74d99d293be6fe9b0bde2680aad9476d196d1bf708c2330a381fe4be0b08e498276c9b4bce07978471307f562397cae16b997f944fc3a86609be5f39d5dd3183fff))
(pk 8 25 0xec9e011bcdb56869355b56fb72f3ec028eb365329e8e6c6f1bcb7f04ee25ec99abf49c5cd5a279837a4ef584f233adbe8e119bfe5d6767d88ad185e7ac989f946082595babb290566bd72f2d89ef72d305bf74bd22b462a638d85a3a63fc858be2ce36f24d157bc7c917f93609b4c085e535ec5717c8d91c46f703ce6bd94dd240f99a6f9d91b2f8b49e238d0ef2836e98ffe00414761f))))))
(br 163
(br 146
(br 115
(pk 8 24 0xb717e5fd7032522a871b3fee29ff213cd38ddbc6d433d3516cdb0315c687b90e4ea1a2d12cfef24538a6a2337274826ac26ba86bda6cde1e85cf7ab1ee7bf62ac9d8c4f5d2ebc9e58c34d0e944fbd00cb574c6f8f9b44f12f351267e0ac5a8650d8c01273cde84e6580e98c61739e9434bd9b89df56b89b019a2b49c37bdfbbedc8a1968548b3c93a2ed9cee761a5fb69a853362f1b94bc9da1de9c4a4191de276112f3ba9d1b0edc0264a3750c2a0674cbf237d8273b2b8c3ff32eb53a063b64dfa9297b370d3fe3bb1c37893f5690b4c135b4e8b71b10b674d6dc3b6d96389c8c9bfb04f5afbf708c6deb5671671d84e0c27f77d8695cd4041bf8a9d9311a86fb0a94c6e5b27d1)
(br 125
(pk 6 15 0xf5a7e18fb7ed53d4054ba2b3508a5d3dae13d86a3f64e96cf37abaa1a71d97e7377143f189d4bf73d54eea7a8d)
(pk 9 31 0x519d53ce6ba5101015f6398d53775a6e489909454c739129ea2021dd693ab3ab28cda593a7f8dafc25e29e32ab3eecd4ebf0625115c43f55b4d66716b4b32ef4ad5b726dbed56c9b57426bb268ca6a979dd44d5a1ca2439b95aa242395ee2e46d66bb160deecd3c232f36b2d7a16e326bf95f8332e8e443f9b31af4f5097eee0cab14b4545aad5a8b8dd7a9d53cd7f38624bf426426b66ab3f70b629b1a846e6abd032179fcee254f14ee8f54e2703ff3f63b7be1236a73dcddd7368f400b92d93a9e09a2098b004b6a3e574095b1ea9ef625e0a9664e013ecbde714eca2f386795d0aa8bddc591291d8044bda884ad16a845b3c672249d510a9bd97e4a7a79e70c797aa9d6d8736d4f6b85b530ad582453bf38ad3714a9add0e7cd806fcd7733c627f718405c0a6b0ca6bb9107ff3fe381e2086a21a9cb6f7bfe719a51d3015ff658dcef73269d9ff2df2717735cfe29736d5da675559af86c993c8b11917931089c439b57afd902af67bde5aabdd589ec31bcfb25eba618a67df96982d2c6bbb8efa43931af6455463d1baaffe5b35118e6e89e7bd3ca386fb3a8d)))
(br 166
(pk 9 28 0x8c13c9fb1697a7649bf1ec2493ff10aad7a4a49bf028b45ee4815fde3d5d1320556229ec927a22b52487d7d925b3e41edff5f9dfe5cc49271e8145ae5e89884d556fb39d392ba609f888c5735c3f0f526bf028d049cd8ddff65644d72a93f29885fac994beac233d9ff730f6eefd31de34e257279ff1d84e0c5bd5c174e8c9843deafc04ff24938730f1317b01408fe0affc76933649a587f3dfb2482fb9e48aff9663457d50ef7aca3d93da54d46df515c1bd5dfb26b30d69f582afb5ed24c3391368b3fb3b1cffe61e9786a262115c4f3ef4ee9ff3ff362fcae2d8bd90e4fee02498b16db713c2ffff37e4e3fa09c34ae27a2d9692692522bf4d754bd7b9465fa2c4a960ae5e809af9fb0aef77db99e414533565f582301d3a201725e2765ba2d112fed4e3b1688d09ad9b68b67e9d16c89acdf68b5eeebf8eed222e4c4afde99762e5fd10b7ff03f704f946878afeb60bf5b9)
(br 171
(pk 9 35 0xfb538ed746c9db4a9cc27f761cfe8ba2d3621319b446a725ca7bd98146e653191b3765891b37423c3049dcec7bb65a8125a0c8a3fb3f50cbf157b8858676c10891689c1f5864503515992fd83b68af71398164476e603018fdaaf7b0c4efd2522b88ec5b2b5a3acb4682d6325398ed86bddf6d753c22dd2f5b2fd029cef629f432fceb30eb623139b9ab186e7b06e257b4415352866e27ddb8138aeedc949797b0fa61c17060a82a0ee846f3f9d139b20fa4aba25f2a0157e8ae60aae597e44b63c333f619d8cb877dbacef7a8978871bc0dafe4621bde3b2c7d322dfae8bf0367f946f666dc138abbc2d5edfc370023fc9897af6ba3b0a81890ef0cc3cb329b259f17bc8a65decfb2a197e243b06c377013ef072a7bb5c6b928dc128a25e8b619ee0dcca7884453b6598d8637fe02802733bceea2f71aa884a4f8bd4da1b4b)
(pk 9 30 0xa123eb369d77a8b1ed4310e4e7775c16b9b275a75a98ef4902f485be54e79a274e115ca26e1ae139db081b0ebd9dda63da379613bf84a9de7fe1bbc8a1cb937e3bbd4346f5f9fcda46cdfc6236fb3fb99764ae3745b0ba5665fc9ba3a80585871d54987bf004d6c579d11b74b9a2d7a9d3aaccbb241a5b4b05ba584beebaceed792a24f3930d732edf9e45512cba5a15e8a4d3c1c6cf09812088cafc19140a6d7bca58b4d73bdaf46d3bd27704e6bcedff92f1c92a4e63469f9a22ed2c48bf92d5614e9b877d6d43510922cb27eab1b9c44252efba413694d3a61dae1f8c3a92280b4cba7b1ae639b702731b222d1e9fde39a8dc6c92cc05e6fcf5467d61d803ff2324d3916248ce369bca1878d0e5b6aec3d2aa2f18f5d729ffcf1bfa964e16d38b724913a4870f625f7ee0ec1735d85f6e04fee91baa3cb7952c2d7545887095d08a5b53a78e77ef7c3))))
(br 171
(br 115
(br 140
(pk 8 28 0xbf07c3ba2531fc9efca4bf532366e2ce20994f2ccff0e12378a709987d54f5e3eeb111c01a2d2368df9e3ec8e02f7b3076027f1b9b4a28212b1427364db2cd91384e6f5988efe7db5003ee7f1bd666e366133dcd961ceab3e5e2b7de3c84d7e8a4389b71f72cac5f61a178dc468f4fc1dbafc8ef73263bd6d44312f2f8efe05f744a3098ef96c0827fb658dc7e138efbf1bdd3aea5ee788f009b6fc8e233cc4cdb22b2ce7d10daf7dd11b4dd099a41a4dd9dd09cc09b3c74cc383f479141f1bc0575b71449cfe0fa6d1b7928e99154fd617b09f716eeb46c88dc4e6defc35660cd7)
(br 165
(pk 9 23 0x118bf47b69439b31628c79097fd711c5565e1d9ff7c5ed6514cb6bc8adf8d883ef025bf1b5ffbae87befa094727e48d8d19597bda802bb7476b2dfcfda38b02e7494fe6ffb9149d16c5c59d55167e3e36b5c8bb97a258978de07a8ae82c4289bc553f5c3b2ce21916d90deba2a3ec8dfe49c46c43e9c8ef7b9e8b9a7bf9fbc6c6538a90248649fc544d1b07e0bf7ac4eeb32edc2748675e09e3cb49b702f174c38be3f2615fc5cf2d4d31a8084bfde274d4508445bf7953b4c5bd70bfc3a7be1d9be2735017910fb8309d74c3b97855744768c9284f1e1de2b7b7022310ac9fc016c97b2c7e3e714ec178d921f182bee8b8b28a0050f3bc016178c0da6da3b4fa21fd636d987647be3b519b5c68ef5ecd77bc414dfaac738ae794c45d1984f66a1a25e1ae9b0320efb9e4ada7935c840d0136e3dbdee794da3355fd98537b6c91b353645e46ce2929fec574ad6337)
(br 190
(pk 9 27 0x36e292c849b57a2cf09bcc793f698d38f29af6e8a759c205cec4084b4c460c0096c340c9fc7fbcd3605d62f48a591b8eda7d36ac44384f2f791d80260efc820d4fa50c83ee210ab2def010304e878d09e7d2f9e56458aca281f2c8039353b7cec45d02159b4584df9f6f65e0d235d0ec424513909dd0336bd170b0b3defdc8b1213af596123b0ab0f919566ea38f2887f7440d78fa36bd09ee97e0cc0badef2f61f796120beecc1ddecbd034513b5e5ef90ef7cf34135978a42180f3bb7d5198e478bd8706ff267e6df8a2f8d09c348443ac41acb7171f32c55484cec8159236f2372f64e2f64f668bdd16c8107de41a7d93fb3fc394d668dacbc10d7a3bcdc63e4c4dcfa3b18ef1cc22f2feccbfd3369a8da346fd65d0d6591d1b3c7cf79153de6d356fac703123b914dad36f8dc8d8ceb3b9857fc43b11885a31a6d05ed45fa0e981fe12716cdceb3b8ddf6d797a0ff136b6e1b6f65f08cec42f2d79af1bc6cbf46c9c8beb8bdd790e0d150122c4b64702b61a6dacc24a60f8b646d7)
(pk 8 34 0x1fc8e2709dddb40962310aa346c9979f65d750c3eb89b6c9897a686e21d9f89c5a3ba20dc76ffbb72f7cbc27d19cbde2c58d90dad9bdbc9e3a2365ea2f65a51b2d46ca88911b365d768c4bcda273ade9e4ed17cf0b14a216fa1e2336cb68d151ded1b233473aa2c54e7ac596df36c173ab468b2386aca9784382ef23753a2c26e88a1b737659ef9d2510f9098b8df0b0bcda78f3f28b6e0b82b3401a7353d4dc4eb30684c6596c46ba773569b474e1536de334d8759ae82e12078314fe62e119bb7cc234bdbab188ed7))))
(br 119
(pk 8 33 0x459f6052ecb0d0989c16d3305add4d01564f2db8d58e9e028fc073a03ad72f305d4ebbf80a00faf78f3551a784f17e9de49b2fca75161fb994f60b5c7e839d88184f18f1191efc7d5966d69817ca2d294e1204b99ae49915deb3357ab4cda021631f4f03baf71466d23ab705961fbc738bfbd53a6dc02635a74d0092964eae5e6335ca3fa31b9e8c4534d4f82609cc135a6be30760d1ecb3546da71622ea9af2a53851e25b59f5cfee5e84d742a636bde38f4a9b46e2d2c97437975663796c6e1561bddea0cfc82ec89ef09f135c7ac7ea9758c7f6454bca6c9b6d3c6dd44045145e0ce9822dad3dc19267525bd0d)
(br 157
(pk 6 17 0x5477f05a9d86a5ed7a130aa364a13366350c02778c60ac27f7027321e6972f759d64f5a609fde3b2cdb94dc0a4334b5ec24bf6f7)
(br 140
(pk 9 31 0x6f88e34feab5446dcb2fef4fbf19bed7011b79e5f5d0fca3a6e2b10a9c40cc65996a1c586bae3f0c7f28ba2645c26da8967aa598de6d85435a68b88446f6ca629a7fc40dd3c891f5b74db9c7dc824d9b707c04e2c08d38f30b4d8134c8c8a45c02613d3fdc78ef2a6d569a3c84d323ea9a09366e1a4098688c42370687c01390d910de4db8085b7107d69a2c3404d1778e3730c8447741b9109b6aa3d8178e013c759a28d9b71be8cf70dfd29f6247d984df87b4d9020fb4e881f8b22d1c47013b8c20f28ad9dce04c7768819a1dd89848e34c33b7e3b48f8b378c8806fff44634cb4029a30cb6b146efe3f5443c8a1bd6de286a336d837f74ab0805a7c41a452fe3cbf29b23ee9ac3667945dbe8b008b28fc31da9c491e21304cdbd33683f533ae8a69cd07e34bfa214f0cb8ea837c7919c52374228088aa6dbffca7a2dae0c7dbffbec35d5135c426ad37107d6215778c3a2379b27f10af5e37158854bfd61171e539de8af51b24d098eca2518f24d7ac342621d37dd5a22916598df434262710a338fba5d2ce3fecf1c69f6536dc1bd4d4d90572f)
(br 109
(pk 8 34 0xe212b3bf0d314a5ee45368a6c64befb69b221af2b111958e0214c07260d9d1eea647805aad18e389e29d04b680f2fd47fc4bca86563b9ef6cd262a6cbe4fc8abacb713702edb8ff8e38defc01df21e1ad1b220df6d558914a5a7ef2cc4d45bec1fabdedf6b86d9b6bce77b45ff75c43a362123bec15ba79c350c89d7b049af1745b55af68cbe009aec988df75ab17e949fada00919005b76f9fb7ad3228286e71017f137ff0097d4f22becdbbde056f9fc6eee1396575deeb)
(br 100
(pk 8 25 0x9cf7804e645c7b0bdc3796ca7a86bd8ed5b759fbdcf71bc1f0aa9ab0b4c77446dd3647e10139ef724cf7bf36e6373f22e98e9e2369bdd34769d5ed5a4e7bb0c266bdefa31cddc30238f671e1af652366ad05fd723c8659ebd2a23def35cde772fecec5fa47a98353f2cda84e8b887dcad238097e1a1f1ab1f9635c230e5e99ef6dffe0dd6087ddf6ba597f1aa282fd3df60d4e8b5fae9decb3fbacee4537)
(br 103
(br 95
(pk 7 22 0x13b7e475bd364553d2a8da6fb82dfa553a5fe1016136bd74464505d34ff97bf31e24536b91b59a26f7239ae49a9c1637a9e0f97d77466a21f7a35c9c7aafc8ad795b1e244e5e90bc66adf69b194f459aec34efd9449373233d5)
(pk 9 34 0xf79e2b1d9a8becfbf717e23ee89fde9afd43c4d97f6f36869360317e2bd419b54ee51d3355931a3621243eb9d7df33f21e765db310f00ab7df84f7aedcdf698d39d2877b46c8202008bfdcbf6fa291e1db46f79b40401c22287c43c8445fbd1765a3e26a72ffdcf7fd05ed1915cf65bdd1f4322c1fc790445bf22d5bef73cf57733fa7531219390d7b67efd4d78c6fb785ffbbc58b892de0156b2d14d435a62d1508b1ecb14e2d34d5afff117ff4a9b7197a66dc25e359228a6c37b23f54be00fbcc2c6df5eebc14e4bffecfc48039331824da25ebd8debd7e97c13befb05d6400893b24c2a0557d57f171efff8fc25ed732f54cfca1f4c61df7b9aed36ae1984a7744d123b5ed7a6ad35d30efebc4fe45b7baccd73081225ea6df0070df8ed379955f78408ab6efd0d04c5b4c9ad714d875fff10e4997cc374c378d65ab4f2e9652a3b4ea2cd76f868026f1efbf6105cbb1e84cada24ef92291e59a79168b82ab669b24c9bad426c2f64ba8b8137d944a3ff45cd2fcf31ec622ef9ef7a2412b36f9b75eebc635f05014bf0297d15f6605ea8ccf549ac4bfbd06622afc048b22d4e75faf6c7b6448fd50d73))
(pk 6 24 0x6d08a2a9d1d8dc879b7fe5681f2b443f0df9142c8ebdb2d644661908dbee75b0cec2107cdffe75b18029318ef437d79de2cdd7def94fb10b3bed7))))))))
(pk 8 35 0x3ddfda68f15c6f05aea8a48b4f77131a2dfd75d2d5bd509dce9051df2a79c1036989c3c65945bff90fd4206bad33bc7a13002e6f72c96d3cba8e0aeb21f0072c21ce6243bfc89e47e0a6ab5965974b5255d77bbc538a3d69a3d245789615c7ac175cec3753c65fbb9ba4247ae5ac925b746dd423dd7ea2ceacb0fc1f6a9281402025d425f4f1ef145a9c07d1fc3e7509a79aa8ead2bb9b4cda093d54f35cdb58b2d65aaf75e8dc4f2a3efcf481507e9efd3b4951605228d3cd160a49c54e6081f48118e13e2fc9154e12f753886c93889a79d56382f1bc89c7a3b22d78e590de54e6012f44bfa43f69974191457388921ca7cb1d6b4ee5b0184f4f228f45769d18fc3a5bdeeb1edbec2bf))))))
(br 102
(br 186
(br 140
(pk 8 25 0x5b1acd6b68d9dc812bd7ea66babacc6f0fcf785b0e3fc6ad77d2dfa629967c933342db5bf91716e67dc27e90ed964686dc7bd70c291bb5a2c7ba4e8c2f3dc8c86f87795bd2a22df8de9a6d2cc8c186ff788a166a71031a0d05ac88bfa7bf4c52063f72392291b7f2bc0c6f12dbcf6e8b256893544e4aff73dd354bd1981afafd1b9096d569869edefcf186fbc0dc67a4a2d52306a6c6f0ffd42761deec32a5e8d89ebeba43f6a2fe6c461f86c9f3)
(br 105
(pk 8 24 0x11b13c72958bdfb4d439d8f13dd292ad26bf8b67c8f5fbfc8fc307ee3a308e9f8f749fda71636df54e22a75cc1d8b291cdfa4ba5a6ad34b087e9a34a2ceafa22b9b467f9b84a61dc83df13e8adf713fb4def61479d88bdfa3cff23e2c765ef1691fbea701cf9fda62a027c5c7836ced7a9cff4f0e5ef06e931bdcbff3615788f06fd776daf6ced1a6aec98d12ce6d374b7c8a3de0d5e7f5917b2bcc6157ecfb5)
(pk 9 22 0x9c0c3a7f714f88e3af162701d3bfd3e47e3c5234d48f6b14cdadb227e61157cd148f884cf497a8dc20d7fb467bc358418d6074e22fe8b3061d1ea9db39157e7779b69366a47035bc7e35ef82129e13fd35257e77cc8e4061a276aed61d7922a6789d9e61ac979cff48dc3ff983e89ed353cc6c3893873fcf9ef0671407ee357714e646a17e8c07c4f5018bcd48f8d1afb33dd136a633d469e6fe7ba3f84a1bc667bccbe079e6ee8967f53b46c34d7103e91de178d7a5e6725353b9abc1a76a6d12cdad334e64db83a3d46f144b4c835b5a6f203f3c392b7cc252d9de6d34a9b514897d261e9c0bda97df36aa7b711987d5d3ef243794a89ee96129da9cc99df29f5e6b1cdd2eea63a7cca69a57bf839e2515306631c0a3e19a8e3a280e54724e036d09f7de4be7f13c7ae98f59)))
(br 146
(br 151
(pk 7 22 0x75d4f7e454f909b75f4b394b0b5e5f5de4fa9eee2daf8423a3fc59a8d5826e36d169f53c761561938d71dafa478d88c2cca516c237477f83484de354d29f8902271ea2dab9de9d03cfe23a99b6b20ec428e013bce4db4eb4cebeae1d0eefc5fa8cd51637357c111d1)
(pk 9 33 0xdca72867c244aa611cff946ce62768d43e31cc582bab8258ce2b24fdf4be8d061bc9e6dc4aef27cec1afe0d75b9f5f46eeee90c6e70c1a7a794d511685442eb9287bd3df9dc94bf1bdef3e3cd18b066193c7a3b1ddb7254eef713dfc95779eea250e1510bae61bc80419cc763d68c94d51439a2f71ae99d0957d00a2daf2cac5854e8dad987dc46e26dc5b53e19fcee3b4711c6f2fe9c76f2c36a8dcee6936e77915ef3f83c06e78746f23ee222c4afc5a426a3704e194515e4bfa72911c0562779b73bc917e45b8890def7c10ded706139b98c077d06a383790914811392f3bcdb9dc4afe394a8b4b389c347a25e1d29ba4c627cf84e63c3a7b7cbe1ba2cf71fcd9cdef75f40425864cfae156bf7c46c2bbf440abb48bc4dff7845379f37c68fe1a94150dba35116b677178e17843369f6f8950a864fb04f18e0747169f1209a260ca8abb0b67278b37024627c862cee2b5729ebe59cea988ae661f5084d9d0f61afaf7126cefc475f24b96ae30c490537822cf3a20e1011e62d4f45c4ea76b94eee0c8b4913cbe9511916cdd17399c52513a9c5fb8a47c76446454fe779b47476ff))
(br 178
(br 111
(pk 8 28 0x1d9ad3542732918af5bf38afdbe77591ad7c73fd4a4d55e758dba083c7fb7cb3aaa15fd6464416b8957f21e026a803be6e0a9ead6df0ddb813393d5b735006fa467aaa9d164016b6fbcfc5c20877c232d2bf2f89f242796534f335af88c8730113d2aff07c71efa38eebbf2fdab0a297e71de6d5229fd2a3943c84b7a89e46a1931b46526d35699bd8c91f009c5cd84c3bebea6c863a32e46e3fcdf7)
(pk 9 26 0x6bd7802eef2526a00f7f00b9852e78716655bebeb09aa289976eaa839bf8051b6b31a5534e39b8034e01e1bd15ad34d5c8d61bde48ad79c9ada846c2638fabe9e72ba661ce2fec28fa4ddf5eb2188a373023b25900a9c3799bf17d07a0ac5c40277296bd4e17a2ec3459d80384be1535c45377f81bd2b93b54e29efb08917e378541e22ac85e4a6b80424e459114243b7e6be677007d54f17d6b85b45f5ccb24a8b466992fce66f2f8b47334ee4aebc22acc5a6b8ec2fb7b5e23009cdac03d17cbd5bea7061aee63b46646efce78a9b45af55f4e22479a28af5f5ac734258e687a337aafc371200b2732c22d115669abfdf7f0e6fd868cd7d568492a65c4bf9a5f16964ed3ba2de2935b5ea0c39afcd5164ae5af4c9b4379a5f539dc5a38a2b582abf6f9cc3a993cfc57f17e6a8a128b388353ace1d6cc396ca1bcd34157f82d4e8db91ffcb4c07be03c23fbb881993d57e5a61ce6be6a0ffb88f82bfcefd1b7913c947ad79fe8a8b53b08dcbf379377cee4d992f87ad67b96c9))
(br 210
(pk 9 24 0x1661f89e1d2debe655390d57c4f9ac3b04160fab469e3078d4354e9f36bd5873141bc46eebbf01b9ea761d326f9b94602d6cc628fa9bfde79afc0c4817bee2e5d72c9aa1f794a9a80f8d49609651b33cf52cd1bf35668f336acefdbef7a286f124d248d8fa1bbde0f069170e3816ddac8c5980669346b7d4ec315e2bfd48a994abc97d1f43e14c3e079463193ccf61cbf0b2683f1b7bdfc9a6b6fb1922874d72fdfec17584a4361cc547dd33540d322bcd572df791e9ad1b3fc4f1cd14507ecf3ba9c03faabf456fa65eaa73b8581baa48cd61c24c0b986aaf2641e495315fe612df4fa37d2393581ec3964241f797bc07bf89ea22f98cdf0fade11639ccff0e64cd792fd297e6bbe13937ce658404d551f244bf0f81b3524464ef1bcc507f190e81a020ddf0eb883419bf320d9a73f5f7)
(br 166
(pk 7 31 0x69ee2556cc11bfb8186951aed92482e8ce1c1a76a5e2da04caa466b9aa286f7e02279d6c086e915381abebdc4663a49df66d5c0c9c7293bb54049fa6c1276b1cd5cf35c3f8480a28744f03c916d0233b0961e27a609e0f3fbd5abb0e5b7baf98a114fe275bcd277967511198f826e9)
(br 158
(pk 6 16 0x3fd85ea0b1bb0d321cc4d5188dd25324536f557b0e031277a7dcc16996f9658c98a9b748489e8fa48bd55a6f49)
(br 218
(pk 8 26 0xe42dd6f34cab5be0f1afb9ee244f082d1b586874d5660fc29f53c0c4efd97bb813cd7b35394f9b627012b757114d448ebbfef8d6df3b9ab8cbc4e5b033b184341eaf12fbe9ee6f0041f4d86fa6c38de3de6e1bee6a1bf997d0dc122b8bac3b7e3f95ea2797bc040787d82e22a3a2255ac394f5f4ada225eb3adfcbf07cdb4f96739eaf515397e1675fdb97fefd55b33c8c7f00badc4d5004698a00cdadb0ef701af8756295018bce2beac9810973)
(pk 8 27 0x3f94c2a3b11418fe2308c45beef9c53dc472ab625e7bc908cdee93697d0777d4f95fee151bcc3b6e3bfd472be918fe4bc68737d2faa24677ba56423096f9ad7d7b825ded4f537dfc37bcc8cb9694a9ae79c16aa3becfdcdb1deb6530124afadb86f1ffd41e25e1b8ff3bc76e961809a893dec33600ea8be9ce15929eeb00a4b59be6f8946dc08979ac51915aaad3be886af26f2c9c96cd6be9fdef2331cad02d26fabe2d8de5f1dcd6a42f589de09e9730dc06536f92fb9fdefbf7bef8939fab0cd65912f702a72ae12689bdd2467f05acc3a0f837c3e03ea6b22b191460b03d6c378926f3fbc6916ae5952f139ac4f03f0e246b46131da66d9b092466a34ff0044a97b4d9553b5c5d2f78fa0de63ea9255a0b61c4f03def2186f779d2bebfc13))))))))
(br 96
(br 174
(br 143
(pk 8 25 0x1c885012507d663b9d11c5fab4287adb5ee54e4cf07d244e0b55a57bc65015b16e7d91005aa98db1bcb7130748e09ead8a89b04ee85591d4e69a94645301c12af8806af4fb22e6608bdabd3a37a260b7ea36f2e2477384898d5f4caaba01265966a52f1a55fa29bc74a06133407e1018d0049d85f797d0b0ae99270ef32e65f4bedd148d39cf80d85820b23b92d14c2bc2a27010070406cb564511c76691f2748e6d9048f874a30eea6e63bc8fc401be97d2bf08a48a3431cbb7b7103c221b76ef8f8ed1b5f476c5af285059b647c2bc851dc93a0eb0dd30f1007819f408ca9f2bc377332cd1e80bf43ae791473471ff0460cd599041692274f9366c77324df115ebd85e950097c760b16bc56546c42f299238f70851b04d0a00e0df73f)
(br 155
(br 140
(pk 8 28 0x2b137508f6c8a9ce585b39b5d707d953f5d7b2aeb168e87360558f530bc518cc5a1be3d9f808a2a1ebc55076a15387b479bc884da383e769b6885ec8b267b29f9d761d30b6cc4dc663be452bf419be0fccc179280cf63447d1411368e23d3d931db0eb37aaad3330f2d83e4abe8694f11bed1b93698783eef0c20dbe7f11938b4345558acc82fd6ced32964d3331494da1a77a288e721a417ae58a39f9144ec9b4c957b23ac73bca533f22177ccfe6ae9914082fa1b462d659e6faa199)
(br 105
(pk 7 28 0xf653d6c168de8d7d0eaacbb74a912d197aea153af2ad0ed8cdfad5482f536d477c6052a84760c777d911b75dc92ccc4a07ef144eef7d3d1b250ebca29878df770f9a301b91da157d4d539f6477df5d29ca9f)
(pk 9 32 0x5ee556a122936a6be99fb2794e3324def8537769b14e611e695c62a6556523b0ef8a857d6f9cd04ca6d391a44c1b57ef11ca68f8e4beccb2a848eba0f94c51b7d91c275c8a4dd3de4359631d84db06cfa88a6949f9d658f053df369cbc97c2f4a8301bcb3f2f9c758e5267e79f1938a7de8dac729bf430f37bdf4aa862d5f48e72b79fda3eb9be1a72f1b3f998354f9603f3a4737c19e7ebe8da342f659480e542790cb29db73be3b30f09c12de35396c8e6fe7e1798548772acb37e668d91fad8b8a6cfe9e030d9f09ccb7d24cd993ae0cceba995ce601e1fd08bb7faeca47534aa7dfabeb4d9158a6434a5284e29df50c8e99514f92bdea7bf434574ab14238a31723a9c2a83314eb9ecebcfa66b1c7652f2138de4a59c8ef1a7d9fac5a1ca728680e9f1e033df14f4603ebb674aa7c07dddf64c54cdfaf79cc349f2bf8e75c99cb58948a46bf5ef2993e8fa08089246c728e23e4cc3de6b5344eab2f6621a3b1447f532c78080c4ea74fa65845e55a8700394972c8110a31c04fb2798f13902ba735319fb7d1e652746def4c9ccc9a5010bd2a069f9d00e149562ab2f6bef2a72b49c3ea17137)))
(br 127
(pk 7 18 0x1cc851e9dbeb7a66f28d9e49c38a3b0d3869ae09d760bb9573e15f29944e9fbe861f3556733cdf4cad4c153ad94f5a3af4e6b7b13b967c06eb8ae4aad2fbf4ed50c35851c049a9b19ed4023d0851cbb941f5ef1351ede0bdcd5aaf11d953a999fdbebea9c4e2fa038614275fd4361c853bcbeee99afa1dd115c04a1c01898351c85a72bc57d098a1f)
(br 164
(pk 7 29 0x1bc1cd8685f85be6086bdb94b958e2d35597b0ed5c9f434a4c3d95fa2b84adbde56a542b09b67337cf6e39969da154a928aed5c2d45dab93ce97ccbe4043b8086fa986fa2bdfd4e29d5ac885eb32bcc3948a511d36cb3f796f952504201e5e7336c94a66dc4c5725f14f95f54313329e836ac7347)
(br 178
(pk 7 28 0x113ca12c6dcf0ea5562ebb2ca48ab7a9e61e37538ab7dfa2d07d22f1b0594ac5e280e9e03e7b3f37d4f3bf8c9b410ed0a3a236a788c849dc1a50869c6ddbcb0420cde866d26cad07b10d6f2b6eca740237a864a55e109495f95c857e57f32d591f79)
(br 115
(pk 9 33 0x485a4ecfcdb5ec0f0110ba32f1a668b819157b5790b6f215fc3af52f6455be3c7f094ce3614a16b6fa086274e095efc84ec985828e27662099f832bc4e76478751b53bca6c01007cafb9f848a55e6078115e8fc130dc3a9be27ec82d3ea736b7c6eb313a15edb9e29c210cd95f240105b3dc812e472a7748f133727797cfe68dd75264c6f3f97c7b770ed3e4e1ba52374e71c0453d9c20808853ef197dc472fea7291244c51d9935242172ad5780157a68f4955acf1495f8262bd3e8f13afb756c2055e01ab09c40abcae3c8d359caf644ff8443c3b06153578c7b0f1fad7686f6d9041b90d14fbc80984a4a7ef266bdbc6b17bc6ecaacb7b6e7bca515e009672733c6d9249b3007d5cf711db98475c8cfba2baae7456abc4f80cd46cb3ba251d06e124cd8031e64c4fe31a96bc9cf12beb0f)
(br 210
(pk 7 21 0x1053e34f08359b9e4a45289163dc4370d3bbdb8ee3a1df91a9dcfef5617139a9acc19b442f2e21d2292ac73573c778f3bc066e6291f123083c1721dc35c987b8b574a8ae731b91f5133c943b96ab)
(pk 9 29 0x15aaf193e2bea49855f3ed353804941a6e0aef83a249f47614ece33209aa3d826caa93f6443aba095405a64fc0f30229cfa1d34d07087734cb1a3bfa97b0973d910ec923d878832263779490e92af612c5004065198af790614e21da770610dd2b63dfa7323e67afa9a779480cc18857d44f8bc89075845e5d951c6f675d5f4f1c46e24af36ca48fb7c96486f9647a7d62fd42b7d040657906cc1bde5e385ee04f6e41466b306cb1edbe8fa2054c1657a1474641c9315fa7f019b059fae57ae98ef2f19869d3367e079049b15fd742dec928fa5e14eea3c519dd932ce924100d1308d7a9de8994e0b938857a7f084885e5d7898a37abf4c1df5399109064ab37464f6e6f8d4958212416114c83ef1de7dc97c67ea69f9a4fba325a3b5480e9c041a60dd7783733dc85ef79deb318221c2b35f46904f6f82614677491d15ef7a3e5f4c10494647f97a7d4e57ab626038d99ebe863f464f6e8137a8829fe05fac130072c068a1d3fb927f8929cd421cbc6811c93bc99ebeb048fdd9b13e9aa299a492835f4bef2a7176d2a9f35010eb9ea099e32373f93659fc761ac13054e52f25f508dc9c7b1eb601b04d82df5f51e01146b692adab))))))))
(br 192
(br 146
(br 151
(pk 7 23 0xc19b4513a361be6621fab90969a778ecd49b3be50eefa1650f1f8a6c14a6a9dc5e2cfbc4eb096744cd55a731f92808c14ea1e25e1522b26167ca7617b76e77921df0406879cc6e1a9d3bcfe4af7b2d591b64c6b7d0ae01a33e65b29dd1631c953e3a1641a134d353b914ef0ebde4fa55db33049f97c6b4325294e8dd42733bd943abb7)
(pk 9 28 0xa20d348e46c424a998ed88cee9d64c4bcad634d39893c8a8279e0eaedc23b0acd7d13949ac5d154e3b3c91550f27e6d4fa231b72aa260089c2a6f1dc344ea46d793b1b576e78cc20c3514123b95c8f4459d9443f0159916940dee51b9d5589785476cb10f90c34346cd51716a662764e3ea2d66a77a8302da18dc495716ad3ecb2c4e8ddd00386fa15d7da11e442e402bee19842a367c1297ef61564c9b3791c04caee47d564f8ea84caeb93a68cbb7bd83285947472cada156191f3b892745a158b899dec2af34e3b8491c2f58869b443d4bcb0d2a736a875427668de3066d9d176ab2c821a9f1da8515fe53928ffa2154ccfe1746f720cbb73f8554e5f8b04e194966da6a26dc9b5668ab1d42e78477221f4586e7bc6ee1a778f7045143c2168cacc19b642598cef23e22d0fd522e2a94361a2fc6bdbde1f9451647daaf789c045ec1bb9aa66794a45727c7c69fcbe3d4d59))
(br 125
(br 90
(pk 7 23 0x1f9043a9b85cb4557100a85e3a5564af7f1382d24c637a8ccd4f2545284b7f87a06ee0f4096ebade2dca878b241452fa1f8ddc487a9e7f8bc0f9b70431c2b8e5f7c8cf19f3236f94cc87a2a9154fc332f997d076ecf87f40855334e650572d8869980c9788f4e4df16084759a12fb742f03e341faeb0ca62d05a9e57a9dfc2ce56782f00cfb58af4f89)
(pk 9 33 0x1ba7415524da52eb83b732c8e94d9f8e638e0d3e3b9b95ada0bcdad2ab22d19fc6d53591b48c806da9f1a4c9b4a6b1ceeffd514cb26d452af28493255f3d155d765429653eb3f09eb2ad8203299adc4e7aa521242f5fdb825825929a1268bed51aaa7457d5983a57d0d59d66f33d5a6ab18a7d532f5949151c061668d639fea189a09aa65429b55b7d07c17ef18217eab9e77bccaf4f81943ef7922b2848fc991b685d753aea26f2152284a9e8f82041e7fa38ff6b4751491bcbe25ef33f9b4ee20abc6359453ac8c57d9788e51239fed66311bae264d178d62283d866384544c1ee65996482c331a4ccc59f2679367c0bcd647ab0aa7de446634df51ccd73e8ff79890ff5631cda92f22703f0403c42634785388207819a7b238ccbd8261eeb44756e1ca29b3e93513a8c15c888e9f55b676b14c57b3e1467d988f8247ee8a659f177cd9ea1ec7e06920b17dab369ddde65032ca9a880cd6939f80c37541a9a1eabcb20fd7c81059943ea33a4955933e50a5a5f49992a35a47cb3568fe123f29514d8de47c2ac9885568e11d4418f6f24e8fd4f75cd62710fbea7e267a87e4f83fd1497df50fd3bef01))
(br 118
(pk 8 34 0x143a93595e21ad64de6a11abdf5646dd9e0fc8278451985c7c15378b31995720accf6ec891f0af0785987540fd12998a27e46778af6a80463b0eb30fcd62742ce8ad3797d1b11afa0fb2647c16b329a858c3cefa44c3ea79045194c8980e11bd9333c8f8b2c66288cef059684297caf009eccee105acc3f5f5c45a4c87fd49927cb42a4561bca9d443f314a60b1077cef4e99e63ab2ccb20b39054e6de7f61d7d508c68f824b4c23f42dd)
(br 111
(pk 8 21 0x9982aab4db9abc4b2372389945eb14d9840abcff5091cb28785e2bc76ad50b3f645d73e0ab3c56f5b3b70fcef11cde14ab15faaca6abbc5198e2bce3eb743550ea883326d4f82ff3165c82f7f8ef9459ba07c4c6fd5a2642a38ef99228192e09aa3747c43c940c4b950a3720926b4b3472158a299f0c7b2f0a389943243c8155a691d331b7b3512ce7e7443d1f0ed4ee5251d8413fd2cc19de47d9e027e8017785322178fc1feaa9e3230b24019971474fa17a640292a7905fad5be9fa0744214ecf83f29ba01f1300ccccbd629631d62143d245a1fa9e6320a7c9f45e53cf3cc5342c175b9e774503322a4a3e650bc02991154a491f67e1)
(br 195
(pk 9 26 0x1bb81146cfd5a9d36abc5a1fb7ca7854152bd1d65edfeb398e2d7422bd1f4fa1b95ee787eca65f31dc744825671be1d4cb6bbce2151b53ea6e79cb7cff3990754a16ae8579369c932f32bcd6e787c12efc12511c8513bcab44704d3eea566c133a5f7db26f224de08bb83aa5d36854f1896557b6e7a76cc0959a64e6d5628e8af759944b05049d3cd1d75671fef375a3e28658336656d73c8f92bbd1467bcc8e711d23e77ab5aa9929a147a9eccf29f59cdfa1f928bcba9d4d3975bd4af209b59331ac8fd31a5448dc4edf22d65827f87ed55083a776b1ae6412c1413acc62f025dcbb82cb2cbcd978e13084e1f1b64deb902ad2ca7d85b4248231cf37d156da2307cef099b1051c132a0fc19d3c8f88e8dafa27066411af087ec3390bd629530897953cbe9b67d96e394f0fff5aa732501)
(pk 9 25 0x2afac3291eb44bc72ef11fe823fe84472641fd69239c19b2cc12833a20ace32897125357790a31de390f61a6d96d19978bcd82e791f75a65421ae85fe4cbb84e102536315643b07accc6bea39b6e2276681e6bab23e1666eb49b77807cd9a826ac7e799ad7d13b891f03d57132af0465393fc093da987ef6dc66c4a73c89378259cd48fdd00f04ee47cef6ce733539e82b3d528ab41d99a1c172b2e263322ee47dd629f3cc1f31ae098b277ca16502bedd1b9b422c5ca1c59a9654f23ee22435baed550a3a8a641f22c8fdd31b8ab7c508b06eb7143d4f4ce190a2f007370a378f53247c1f6aef35153ca394046b5d7997b72cf195cf91d673c2f797ef5e3e98a3d39ed621ebed13ccd67fa8268a317549be2695664be965cfad1ff4247c2cdf47f13274d64ee503e6786dea7))))))
(br 180
(br 146
(pk 8 31 0x4363bdb2389d4f73daae206179a8691f5587566452acedc15388cda06b788d34ef2523ac7589acd566776a9b4048a6aa6d964751118de350136e0868dc5ef2a900f1bc020d867735a78878bc45e25d39e61073378ab32ebb9c0c6c068a371275c242f1d23ee40372ab61a746dca47d76e0a9a9168789c4661ea7369d82a006f797c845a5c153d854e4136bc8d50fcad2ce028e009b90478a02776aa8e17b69d2edc18d63461eb91d6277381524a59f29e7882de0401f2770d60bc74550bd6f4aa8556b36a91ceccb06e08c19b06ca8a1290f55a862c2f4a9b5e48bd9d4359a9e610e7d5e3905aab67470623e19b3a29dc494f1cb0c4914d63a53a3eff)
(br 125
(pk 7 29 0x843a3d6ac3fbeb9e23b0f228a19938a4573d4f4e88c9433faa6288f3659b2c6e776ced195e9b45b88b4be450ebdb73cc5269da748f94f14549fc25f423579fef3bac310a8e2fe579a7d4f1b361f8878087ae3a432c36ce7143ad554557ea55aaf1ca53e370d73d4f30a288e79a28303f1e914a72919132ff17a8582d67993a123f23aef90048f91c213b3595eb309615da7)
(pk 9 27 0x609840b22c4a98dc462db795ad647c1d9a4dd9afa319437d14cd43f3583fbea85145091b0bcc6ec50c2d48f9dc2a8a12a1358b59e0ddbc2255239de23c1ba2bcc12362edc580d82379dc3f57bcede47dc88f35b393766be9464291c8b0657b964473c4db56928e5dc9f7ccc29f54247cdb56b6a66ded9c7660b5a6937679f8c653075a91f715087fea30664990677716ce372559ea8cf16935423b6504e1ced4d9de9f11f0a2afac17aa0987650fc8e53ab18a1f949aef8af17857a38de47dab8f54f4c809e645d169935bb48785a1fb90af28f29b4546730aba9aa7bfcca4c96a383f50e45984b3adf94997fb0c467027fa3985c8eeb49d37cd9ad5d7a80da8a47e4779a9f76459d84ebb7b551477713fe8400928183e8edb9e15799b38b58b94f3c1713fc37cb2adcfeb392b51c0bc212d591c6e3fce48f3a3f308dcc394ff4c8afad711191ee8ed0fd1f306870e1fe8e6288d3a23e4e3ffc51febb731933d51963f4e80566315298cc89ffab0a0557cc51bd9ebee7e23e415d004dccff8987ac29412ae715b39b7299fdf5eda8cf8d)))
(br 98
(pk 0 0 0x0)
(br 186
(br 146
(pk 8 24 0x95991d4f458ae45df5e41f65c5862d4abc897cd8e4744b0824ae27539ac1966c2954f89d4e3bf127d8d1727ced7d53dfe4e9a9dcfe5f53d7d28af6e48e6e05e763408d9136a394ca4ef7f8576990a360664e79ab2ac57be86b0b572fa1a89bca9c94db1fe0951c4cd6e28e25511acdaa9de47da6116214706d548f9de1a87bde51530071744742310b1945a8ee8a35a12cbe3d3fbcac88b2994874879ac346e277223b8e5dbbcaacab7f8e38f556f2a73fcec065728cfafa8de5)
(br 195
(pk 8 23 0x390fd8645744b6ae206ac71d571b599647659c8da3e55b6cf34f3cc591c898431fe45abc57939c716a9e07ecb84486f8279d5982caad39885669f1ff4f2be6c4ab3953c8ae956559be91b4a91e146da84812bd82f798a1d55a9e5313a7dab919aaaab42cc306987abcc38b799ca5412e2990d16a7516a156a170932ad0b678ca57b9558e468afa78a78d47058ca8aa136d172553d4ec3c9fc329fe48b8473ea7bfc53e55963)
(br 209
(pk 8 25 0x265d75797d29b5bb91f10a384807e313860a996514278986accf7d04ddc299b7c637769878086a7c08b43ff315e6ae0951a8e130f78e12e2d4e2c604ab82c247f3369ad1b61987b8178a63151e736e2c2cf15e509e3c16d30f53cd61316138da99f3f228ac81d250fda60b59acb590a6d0d6787aa8d3a8bbc6c888c76ab792716457be98ca2086f33158436ed9deb5ef0ea6443e8ac857187a06fa15ead1b112eb48c4fb84531d67abcf338e631394408c5c218c1a9bc66da2d36a794d9e89afa9a778dda6f353cdbd555c0aa3359a7821a0ea514c5e60d98a7ef08ea636d8d85e4e6f30d1f83bc48fb91c88160a38e6144b4131388de4c130b61a2cd3a797d5a651a2d306894f7310f15d43be81a8f42ff)
(pk 9 34 0x391666459772569a9ec33fc247f9b9ef850efef69a9e15eb6cc59470dab396644576b018ae12e23ba394d5e4cbc88dc704f797d318850a6791eb406810fc68f33417b9857122bd4643f612c9ac5f70e997b6a29b945c94a2ed0df33de0154713ac95d0a9a67a36af0af6607ee40b57b2c8168c8e9b3bd8c2728471095d7d13a368ba9e1a770aa2d3e7f84d082323b89cd5187e6aa123e8af54e8dc50903369b53aca7d4f2fa2de44e2178c2afd75cc6851d9bd56cb090598a9d0b2dba3ef32b874658c161fa9cd6f34c88e2ba2e2aafab2d5ccf23e2c91e841f8bc207cc493647c0f4e98a851bea3c20599b4d2ba8789b5966282c3f79a74d48f86a176732c2f0aeca65e26db0de64ab27215c4b671d063ebf46521bc71bb2cd48fb2209eb51b0a8854bd96f30bd428b4c82c3ac1323e4094bcc8a3df4a1646a3c2d547b1914762937c086194fc3f54647dab82f0cea6e98ad6323e1fa87de36e38cd95d94b3b9e4a6a5f74d0a1528c86a75ea47def0ed98571ce99673528c8811ac2e2232fb438387))))
(br 146
(pk 7 25 0x2cc251d94f162d4e3d139aa4584f94d62bd6849aa2699ac88fe4be09a786edb29091b9fcda71db38af944e3d61b5723ed553cad0617df4ca546835601a0951a3afa5f1bcd0ef126b5f42a949a3b530a75b3a2288eab2c89d3361afa0c474a53f9351194c1ffa8f434efc115a77ef)
(br 178
(br 97
(pk 8 24 0x5692a654d155a1dc764c16ab795f477940b72df164efaad361c591a208a729954c364327f26483421058736156a81869fcd5e61dd9c5350bfc413cacbae26d044ca0abcc23b871657c4dabf4c0aa0c550ee89477c34fe4aa1c90db3a3e15ca1ca66a1d2b77d561a47ecc29cd8fcf8f9c9e695faa79fea2596f89519b3f8dec9bac468536b9e526ab32876987e2975886fa592431a1db907eaf30a6c57408ffbe4da5c1)
(pk 9 29 0x50ead5915b19e507c3a4d95dfa657f97da797deb97d7f4d398d3cbbe2de0d94a1d916b1ae8495e2b961cb3874169a5350c7a9901e18b44ddf4d559f3055ac3b6877f857b0a9dbc3fe66843d5ecadb7bf936c89ace62d29ef8b2155f258523e2045aa16fd585935819da2ce578e3760c294a9efb72177c6ae459484b73df6f8457d59ab45fa4a47c680736a1698749bad25081be82abeb7d32086ff26fccbedd91cd7c94b3c29968f890f0b28d11f5db817c2ea8fc4264c4095c40982e48bca164af32392beb440e19ae4321dbfc99b78f56578a6b7096c2467e6b2d51ddcc6b7f8b2241d9a0372df53194d61f5f5fc67f7d2c9fedf35a88de7242267c6090603597e8b4e54f3adac5f449672b7d4394e7fa9e6b2be8428c41eb1a429377d0d10b547e4ca9c354f47c5780c49fead0f0d39975d39fc59df265c753c94a1cc12fbe3ea7a75e28ef0c3f50c256f1fcdc2acaf322cb42fd3b99af9))
(br 194
(pk 7 21 0x9a35e51adfc255e35af83f1a6a09e64d6e630ed7ef0af9a128a2bf0dbe4df2516781f2bd8c0436b0b1fcf560d0df4f50aa9e125a7bc577986914e39b47f40bc9fe2dd544d5e15509b5bebe9cbf047fa72ce12f79a869abe6f5793fcc62bf0c9acf3b)
(br 166
(pk 5 25 0x3cc74e4bef26a7f9286b4e747fa09b71dda736b3d55f46e778c77ab284b04d82eb)
(pk 9 33 0x3fe9c6e1fe6b2b91f2c89c7f6305787dfe2c57e4c0fd130f2fd6882adf239b50e88de60ae1f3fd0a7f20b2aac9d4615f7d0d59b7c2ba85acbfc0944ff151fe0ecae61e8ba9d430f9cbcc46850b15e7f4cb4c3586512ba9de47f0b2081f7f9e35f23f3baa2c85bd466269b2a3210decf167cc7b3ef02d4c722d5466798e6ae368996b421a70ae81798af0b597852a33443bac8d1ad160be5e35d0840abf0e1f944b6262cf593b4bc721d8931c457f857b9c126d91c3016f389b3cc98ae68daccf17863851f14c70fc8153abc9c0b44c4ebe1f16f5f3fc9d2042ac32987ead7233cc713a66140ff927407dfd6f61da6655bd76d0a47c6f61875cb187beb564a6412ed85194e8ef82d899a85e7f1eb0cd61a5f1382e9e39093fcaf148495f3e93e8bc59c8bac31c32f1671ea2f047ff922c63b55ef6aaac8bad7b8504917c165226af2ceedccadf63063cc9640d8642ace6181890ec7e6ae098feaf1d3cc1f3ccd77b5f0e6261da5f7dc203f30f04352f78a9995ea1c8ba1298b53aa8ca32a207cde2bf265fc24eb3d4e23ef7a88581f409edc2aa93b4bdbe5905bad94cf2559bdf910ae463963f5))))))))))
(br 174
(br 78
(br 146
(pk 8 25 0x9f0b39a596d54fe026589ca0eb2c123765a5530e284a332946c6f970b462b875628cc83942f1ecbe9509cdf89c47fa54920d9894cb5f47f275dcba604ad854be923ba182dcb4e3d09e9e1b93313cf3293e954f5588aa78a96db3a15cf698d11bcaa7aacbe8d6a003455a411ecd29b1bd772ef8e42a3b1edd753b7dcf005dc7a21559aa9e417304b2bc629f2e59ab9e3fced4f1ea8627f2711ea9cd5d779c1)
(br 186
(pk 6 21 0x6ae91d3fdcf04333c7b228e6ad39578d74c349de235f21399f6609dae5265951f09efa2292b338260ef985822ba54a64a12d37111f6aadf79834f)
(br 194
(pk 8 29 0x1a9fadbe8dec10973d4f5395ec65663d8344e8535c25cf90ca65fa0078bf4d7737bc3adf299beb63ffc81bc294c05e5fa7f96dbef7874a1e3e9c4956fa9bf47b0d39cd3cc347f9a5b0077d021ed32852565329da4a34764dc14938ca84981299c4ae3bd3dcf7e835ae25405fe35df7bcb42fe512b28be8db37e967ef3fd8266b9686f950da996a3a2be1315f820f834fe121d53a150210789e7d2e616f917d489e69f252d5b0b63648c096d254cc14ebceffa8d52a5b79348f692ad6084995ae9b298d7df7e83ec5)
(pk 9 27 0x6b86b46953528a154be74f7e323d92bf566e26323a9a737a8749bc9d1f5c096c3de09c9b647d922595214a2b3810dcc570551ed443494ad68a7f16560a369924f02d499f22146ab52a40875e4e6653bbe8b6297acf26692437ad124f8f55a1e93b2a14af3f92a983722b0a365164f28f6e5a375c6137cb06f37f214cdc48ffa78f48fb323fe4326bbfe65f4aa65c5847676854d47a6b8e55e659aa29325aa71fd7b9f23e88fa36172895738d85787ce545d733d3212730e9ec58cca48f47b22b2a57c86b8d6523eb1d84d77c1d84f24bef31f46ed8954f1b0f35099a357965349dcff598a2271a84373bec107d4e745f468bea294835b2ebbc97d33ca2ff106ca874ebb984535dc4d951398d3d5c9fde4ed4a875d77fa9c1b4f0caf1fc99c75f5d2f23d53d3e954a6579a7de323e90abc64ce39aa7de3208d33c3dc6de52664ca732b495453af323d929063ea433be6aa3590c95e2435851ea9ea77150d2a9f512bd820fbcd4d22027bc3ac5))))
(br 72
(br 105
(pk 8 27 0x115d753c8f2b6b5be858f75c0556ba8ccfb20c9bfa1bbf9be941d00c75763c94dad9e7c4a8e0f9334daea3323e65ef9fd4f94df17c760cd28cc8a4a479ed3e371ff4ebaab7e98791c1f77254a79e67e037fa9e4a4acfa9cf2cb560f9351dae47b281fdfd31fef25175f7cfeba5dcb7e80d74c3c8eab1d83ecb298ba9c95a743002533b9aed373ef0e72b52ad5e3525031ec2abd95ead6165233f7f98f33fd4f4f928094b9e6bae91f73)
(br 87
(pk 8 24 0x6b92a0cff0125685a35980ff4941dd3650c5ca1b394b5a695213452872c6b4f5394a81b5d9173c947ffd03c8ea11a3c809153ebaee7819ae9b0ee16575d0f510bdcf4fa9b074a67d4200a08dc8a4fb52f7a31ff2a2139f1a4fd98b67a51c18f26d1f741d3d88d9b9fe7ecc8194dcf14d1f251ed75cc00a157d50cd5d751032392b92749cd7fe847015107c9144d7dc2ab1ed1eba73df)
(br 177
(pk 7 31 0x540c02f14cf245626d8b50a4290e55ecf7d5b04febe876809dd6271d4575428a61993087cab471a5f7f4a60b7320200f985a0c45fd5d9aa784e9536656129ba54f1d2640e9cf323e47291baea6def5081bf4a617a9ed353ca9e66aeba9e15252994b98bd8d4d6b81f39b4cd755836f6a753c8f94d7536f7875fe2b6f69d60a661a458f)
(pk 9 27 0x29b6747b2aee11fe141b82ab299a71e619f6ce0d17a7d11d85c590d2a37243991de6884d7d47b907d3e8ae9f06ca80894f7dd23aad3476714a69bf3186eabc47c6ab09809ec71c8fb5550a37308359aaccf4a94da801275ca641f73de536f34a9286f475d00575674794a840e431bb09afa8df4a914b6a1588ddfff479e9a087f80b991e390a7e99bcdb7fa7dae4d834c9851495e637497f8ae3fc9c82d7bae178d9cde6d9f37e64c20caf798080d7f4ce179bd79e4cb4d95e6a173c0cf622602df50a3dcf6a396f8ae7fca9be37b0e85509226b88537b9f784e4266fab26c9b6b81eab7a96e69a552bcd1e9a3c952adf6ce4fd913ce6dea3ddd06b7d7d4d23eba069520a6ff4030dd4808ae47dcccadf209cd8295509495ef37bcd40d4c8c890d0aab659f5f4ff79872a72a74bf985a48fa23d86eca824a99491d))))
(br 116
(pk 0 0 0x0)
(br 90
(br 146
(pk 8 21 0x3beba985e1ed480542d39f4a9a82746472e96fd1c5c9f1a4f9ca54d48ef21a8a6591bcb44d6f0aace378ae7f5d10e532e9c7ff9bd84e7a23a9d769e1172c726f59917124abfb4c6a7a1a79a79b91b3691482b350d748e6b8b7d713efaf74303d3a232851bcd446dcb8e524d3c133e10bec9769c9f3ff2c01be86f5d3ecf91caf73327c726f270d0653b8ae8a7446e4529349d765ae8cb07c434d38bbfcdf7f1ee08b6bac14eade375f40f109fd0aad13bc987a661a455f)
(pk 8 24 0x388de5f7ccaf04648ae47a4e2ce3a799ba9e1bc18033265a38f3270759e52be9c6550a4ce09c7307de3deaf47c24074fba2bc67afbe615795f329134fac1013908c9ec769215ec11d93ad87b4880131c3e4c81914b79617f29ca55faa79da06e7a653f7d01f3d96c90efa65fa976c693f98e7750f103e4fdf533a60aa388e2114917296f53dc843ef3d7edcf7b2f98ed3522a3f745b07def2f803ea476b802069f4c9fc3e21058ecb640afa2716966b39c802d71a72d25ed95a6ce98f47f9f1db3394c1bb0a347708c8d229497b491eb04dc4e69dd34d7418ca3db95d53072eed180a9ea23b538e40cdc7ffbc377f0dfc94e1f2391f1ef7ab9793fafa2da1ae9974c49a63fc8c86cc93206d41eb96f6a2eb81e6053eb903005cbff47b5dcbdf))
(br 105
(pk 7 34 0x27d3ee2854d6324fd56f54953cbf1eba3900a38329fe4957f0f6c523f9e390ebb80e9c374107ce7f9b2ce2d44aadfd1fed72bc8f85a534e91ce4c08f66b82dcf5d0ee515fa6f787206ca391bbba9c72859a0239a19ef9d1d9ef47c1f32d58330deeb2c8efd2088f376bb4cd5cfdf094dd3e1df460063dc8ed4e22ef9f653e1be6635fc837eb4c41f783ecb65217ccaf9b)
(pk 9 27 0xfe4c8d368355ea78f6369e623f11a06a78ae579a80d4e43010996abe3a38f4e15ed436e80de6ee009220b3faf6f7bd57d1a2edcd749aebe79dd15e3a075acc8bea61bd3a4e50d6e804bb94b73e03e319cafd0a89c010fafae81f8b9aee29a92a7a7c6874a6ff06bcd29b4d7d045f306ecd85f36469ca6a52451b9da42a3aecbaef21d0135ca1c823dae94d37962fbc8fe60ada668b8f54f4ea6bca4808b64e714173c1bbfc02cb1d0dd969989d3ef29d0d6b9ac7856bf8d73cda6b9dc95532e91f360cbbef11f7596251aff2e8ffcb79936ba36c695fc490c9fcb8d977dfc088547dd372eb8b50ddef29ea72bde3798dd3e06026a6b9bc1a6cbc94d37941a82e4e95f476154d1ca6bae9915e741b259109d0165e553dd7f529905cf17dae74e9bf4992fb9efd955d4d88b1e8f8270e3f5a2cf24e3b953d2ad32501329bba556a73d5fe317de7a916e9efd7832dcc26d9c0401d5550dcf532ac021a67b46c8b196bd95a6cfc19a801ad539254cff47c01fd34d047fb5c7f8fdf))))))
(br 116
(pk 0 0 0x0)
(br 180
(br 78
(br 146
(pk 8 28 0x9e6b4ae78ff47e74c607aeab4bdcd9a4d6ab02b1627005ad173b3d4d63b94378a63b0a2deff097b63b73c8acbb306f167a3fe554f1dc24379223d23e27cbbe002e5fe3b4286be6dfe07a9f165b6a994747ae79af09c5cf6f915947650ad9cb63947d56005acec6899b676bc4b2c3fd28a425ea59c8ddf5b3ade271b8e51459d1625ecbdf09cf49b37e50173d66d50d1f84edf6a98d430e88562278ff774a97d66e79ac7aa7d381a03820eb266d4284acc34b6a76f91f6a02a378b7f8e69c47f7daac22585003be7ae515c42a1893559b047aa7b9fe4229cb5e183a32b7f0a9e25666a67)
(pk 9 31 0x524a23ea6e6ae85ec1956abd45ac8862b5b5c84fa4ee653698a651d6135efdba5d1526d396f720c574b084b88e9ca9eeb557d60ab59f9b8bef4bb8cbd2629ddae55b046ee2b373d74bed6b5b50ab3d457894827b6735fd72b9ed6376bd4f29f3e6d1ad1499f23fc49dcae45bae4fcab547e653386b1ad3a37cfc9145c7a6b16bc8978553a029af519c77954ec3466993be1d74c3fe8ff12a2eba2daa4bbe6aa019279d057010a9466b24410ccf1082c4f7e98c598bd219651fe9d28e5799e6a52a0272fd70247d339689f65294cfab7c6e45394d146cfd438d700e10b3e26950f7401119d9b7dfa00a52d39369ab5e3773d8577191480754c24a52992cd15cf3099eab22a681ed26fea8dd76144eb88098d5e0ce1679f6ace32f1a57d6f6af0a5d931c18f1f781167151a9a5ab97c0cd17577d0edec8675ed8266f1cd14a80bf469c2138ce165f6ed68cb392d8f5ae6a5986750e8a992bdcfc10ab9f5ea374d5d522cdaed58a609aef51f8d))
(br 90
(br 146
(pk 9 30 0x1fe37a3795be8b933a28db913c4265f24d80983f3b543864faecfdbe77cb0a0cc396fccd149be268e861d1b89b793bb906710b9d1875be0c49c55aca7f9aa16eb9e2db7d3338a0cc99b945daf1ca29a5aa33b89b71d93573ecc428945c85df73f0c8b01ae88ca66ff509a9676bc764eec9b9ec3a7974023445bfc9c7a1191ba747a9542b7daac3509ab88ce1d73d4f5da72f6f2ad46c3a33af9967fa54d536b136936246e1d61b9e1ad51eacc5e0cbebccc2aba524536ac542a1b0c4e1aff3b0728f36ba29ea767e8b805ca662758a846e3f0ceeec373cc522b547aa2466bad5df3486e084f00825f962750d7d1089e8503cbed2ba35b306dc056759b540f32da818357d423f0ff59884544f1bd1c0ff29151b23ac46f50c425303daabae7a84ee069b23259b2c8b5f1d6b)
(pk 9 22 0x57e52ecf9743784e378bccb4fb5d6613ee976fac12b859cae024fb56b0ca5798e4759b04ee8cc026ad663caa117966af30a91d9f9dd9447d1b5a3328c3786be8c437b79726513b550d333b98cda7f8857d16bca9d17875f194e42a3b64aa3ef353d8374723f75afa3901b784c88c9d9bbd2032dee4ce3bb2a2c720cd67f88ad70ab077c47c2f73c27996f8180ce53ed505ac48aca60bfc7e2747ef36091c8a08647d0433816c16deccbd92b67c4cb7133c228af5ae82ae3436b01e71bb7d3190bd917159ab4c6d71827e85a3327358c75f404151ae72eb1d9b4ff4cd7d6dc69232c10199c024206527579d984cc199238adb7dec0c850b2eb040fcd4fb356af6d5c0f6085e06a12bc47cfd966a71d435d0fc6bbbb5afabe3402d5ef3009e51d97eb8b05e596376fb0cff538ae65cf89))
(br 146
(pk 8 22 0xde75c824b96031d82f11c072c9b521dc6637e21dca8216b13bca2d7c720660210aff5d4e8360caac71db9e451d91216c2a8b4a3817321bd4ee25914e8ede2f6c18120daf38a9d5f44e6dcd2da4173d97a345bfd5a35512b39c520b544ecb2f8f54e3b5d73c06d63f1fe8b23b67618ec4ea71bf7c01396a65a3e14f7202df03b6bad2942922d5254d5d36a9eff1dda9043f1a6599c0f)
(pk 9 32 0x4466b2bd82a7711144854e4eeca37b2c0e9ea62b5ed59f0aade7736dd67e474864d12213b5af809c8de35e5b51ad35ae00cd99537aceb996ca5a9f4a9954b9e370ded753c8a16831169f0fdfad535d4f4aaefa9d926e3325596e2b5e571ae01d18ce0e728dcee7fa692a3301238e4ff3b9ac679d104c0f7abad7400f4ccb577c853897d0a59eacf5c8ab5be4a06452fc7d35a656f1e9ca7de394a9e34ef9da2f968dbb15198db9bc0cd28f58fa5698ac1311fd448df5357c6f3a324896aed84755cd46f34b5e8a36f2a020dfeaa1c7af590abe821bc8a6708fa8a50ec88b5bf960aab49131a6ba5915f3d4d4b399c33a0fe85f16f1268098a957b633ea8ff32f583c65f58ddeaca5f2fa8fa23eb32f32b8fb15340433a873ae7c48b55352af5e3aaa5f4d48a71f644e535ae228dc7e15ee8d))))
(br 90
(br 192
(br 146
(pk 8 25 0x9f2912f018b58b76e898ae3d10869d7c11d95ad6359384e0f08bad1fb907efe0360dd23e608e442ca5d8d8ecfeff45c2c9b62fc573c7a2ebfd14f169c00e5ebc39ca34ca063f809aead6b472b4e4d43a2705712bb3e7ff22ce6f9e2b935a3a378611ceed636f661781e9fd50e72a9ccb3e27619a9ac15f2ac82684771a3bea8018d8ff3961cd8545927e279bdaa5efdb005ac183fd1c4a74339bd5b9304a37cf1ac129b7fef93a5d090d31757c109e27074ec2a84d1b64d8237ace6547e893e3273ed70e91c137b350e8cd695b7b12f6de353831abbcb203b302a9d9fba4f8d13e25fccbbed51c9bd8c3fc044ebe88e670e85e596219af6a61e7f1e849ae6d0a807af42d3bc97b635f)
(br 111
(pk 8 23 0xb38b2beac916fa76b3b26154ed6947d4be9ed3e5f44e47cb231d5e07cce78a2d1ec1698e1f13b04fe6f04eaf25e03eaf8553ca2be8bebf9fe1513c4d7ca21665873968cc7e6bb89dc31cf5eb378047f5f6cc2cb5af9870b17c5dbb385471134eabc9d0b4fa9ecf35594ff4cb8a7c16c619d0a07d1307f7d056148f81f0b4e99ebe19d8c33a157d0fd1c3b9ec8fa335f5de7598e23b5c1e71264de0b08fdf4bfef05e3f08862cbdea131833554b227b5e7fa7c2f9522c164e1af109c8e3f19f04060b29644cf3f91f578955bc0e269f71a2a787743d0ac12bdd)
(br 151
(pk 8 28 0x9641aee3361d42a3acc1f0fdfc13d1c6387e28d4e6f0b2fe2be8dd0a8e1d07d4f00b5e25e572335f4dbace22d1ce28b653550dbcd1965510a8e8a22ebccb3261d671bc3f53afa6619c84fe338f631d174e9eca661544d96022d5387e36ecb4e8c70f9965729cdf5a568bf7dd5d3e4c9fd5a161bc63afa9f353b8cf449d2fa7f1be26df61dea31ca267f788dbde3382cd6b4d7715153dde7161c850313d2ab7b0e5f2cf5acf0b56f114ae3bd0944ce9f26d9e33e14061601cfaa11162a98ab78b4a7bb8e8cf2445ac10558337663915c7e256dea7b05457d65b50d7572443ff7dd2de2fd6a2def5107c571abbcd718e0f)
(pk 8 29 0x54b23d459043e6790f4eaeadea2f2472e9651445d1b2d33ca7bdc70e3dd328efe6b3324cbcf3f3cc5928dd45d787100abf283e474ccef0938ebeb5ea12b8cf6d01f13abd469cc633c8aa742987afa8d84ca80c4e5bcc64756a86774cc25a8d55e0301b5f78076f8b80caf7eb69873b9b9ef22f3c6be601b5a71af8b53ca88a5791d4e079f91701fbcaf798c773cde2bf2dca9e3926c2a50ee7a04dd66a47ca46e6294cc3de31cdd967ed78257587a73bfde6bb291c7397be1751753daf33fde477145ade77b9019666406af15fa32fa9c952be197d318dea33e097f87b0f1f37654aef8adca7f9dd8657df4e38ae6789d4f0af7447e653e637f))))
(br 161
(pk 9 31 0xb78d7bc1ca9dbd5a1fa84a177067998f9eaf3deda0909ead7bc55e44ef3511ec58b78371c396361e1aabfa512c42b18c7ef1dbca2c5a67a88f63190f0b1875bd5e4e31bde7a58bccec8076f9b2f68b0fa1ec4e3d16b8e0598dc55a2d1eafbd3943d0fc63bde9b509b4a61d7979a2d7b32b8efe2334d849fd1333c8aa2f788ce6da7c43a5336abcae3a48f969c475132b1ba77c4dc589d12cfe3d954d914a65f1bcd210cb38ec428533c5a35a191de5af09eecba423fef718b61a9da35094f2a0e830c6d4f24fa613ef84e3f9904e078a7f162cd4077b3889c680e263b2f245720abb9fc4f4297dd23d6fc791e690193806edb7a6d6651a2199e5bd5e4d821acea30fc3a5ee142ceb369a389f0e650b16f8fc30190867e1d7c38b6f61987a9dbe1a3d61ccf770559453bd94f1e2d108ed160851ede69859dde61f80d7c4e4f01ca810fde650fc0efa15cf3be9138b7f6b)
(br 140
(pk 7 29 0x3c9fe6f68f8bf52a3db7c4e0cbdab91edb9a9b4271a0d52672aeb30ebacc2ba34abcc788f232421a036afd6474c48a99163f2bc769b4eef2212295cc8b4e6451b78d4def3e60d2aefe44c21539bcdb89c2d871fa6dc7e048fecc1fd2f30e0f5bc42f31ae6c7feae4d85b22dfbe855ca69ba20bf7834a4a6338aff3e9)
(pk 9 31 0x46ccac6729b5f433f0ed66533cae2ded5d2531bbc715cfe45f31aa3e33db7238ce346a0c5a5338e7fa744219cb7b56315e1ba37a9874cca8677f1495de445edf1b23605b1c28ad5789d4e8da54ff5f121b19c59e6dc541d0fc673da6c39c38777d10921c280c554bc8ed6353bb4c3a060af12fc790a57f48d689913729b01df423b5c7a9e05a64ff6312253c41d29bcf0c9b4795c8fe93f86b94ce28739e2a210fd7d1af1748dd55b30a5a84fe62bc63ca2befb66fb70fc5aa12984ed63d8c72a5f66c2133bc89fef0e2c62f93dbcff4fb9e3db2c1093c787e4aa38996b71de633dfc6bef3ccbef7b9e3db0d3295e914a5594c69fbe996995895ef7a1453a66d79bca54be5703b0a678857d139acdc679c6543b9f138d55e15296509dc52af7afad531ba51efd5f14b6468ed35d3c5e328ce8ea787e35df77ca7b7c47908dc3f38e9569a15c91f877bc4f058e2e58cbb34e7f136433e3ba929e570dcffbeba44db6812d7653e3dade7d969a36f7a9dd27f38f94af27da8af47ccf7989))))
(br 118
(pk 6 16 0xef94da371a09711bc793ecbd274a923cae713d8a7ae47b59d3e61cc7964341633e08c6723959530e3e34a5a6f31edd747ce9df)
(br 134
(pk 2 2 0xca3a8f)
(br 124
(pk 5 24 0x8a8f2c830afe61553b5af1ad7c0625963a993fb2b46df1ecef4db555ac1250d)
(br 104
(pk 7 18 0x8be31e628af65f498cbfc7703eba9e6abc95c8f24326bc51c6a242bfa48fe652fca32cb38cb889c718f6315e6c2ff4ce90a5f7194db882c2595e66ae9898d632d1e3cd591426c39b6272873bc2bf986e081aff3cf19339362458a7996cd)
(pk 9 30 0x48dd0b1e992bc2a0eacb2862b3c8fe2d5a305f7d354897d4f0edc9fade154d22b196b329c94f8f1a0ae3a9b9111e2b8ea6ba674c8a3d1cf2738208e2a1b88f04b3c4e28af360b5a7d4f4c914af79b2cae7f2d9b6856954169d4d74ea98ca3cd62bfb638f4a3c6b03a7b04c7f14ea144737a9e47e08bea7f48bce9f6c165a6bce96a71314f1f1381accbda36a8f66ffa74891591d9dc2a18e3e75b40aa9d9dd8290ca901a5a8f53c8fd52bc5e15c2a12952c929153257b47e391ea48edb89147a9e95798911a6d0599474ce2ce74a146f1e74b6c9f4eec56092a8f5923cae7f215accf256686e8f779d2168cc6bd1857f5530fe35632255510c10d51a269d8f18d7dd196736c25871b94f88c34c95ec66a272929bbcc3e933cc505d680690dedcaf4c8ddaf7938a8ccde8996d7d0ae9f86f953f80c4252f7fbc95ead4cb29fcb615e262bc0efa9136ca62bc0cb2cf2faaaa824b21519c572995e99653fb0cba32c65f6ac212cb0c833025949b6bb2b7b22539bc416f6cdb36df))))))))))))))
(br 162
(br 115
(br 78
(br 180
(br 146
(pk 8 30 0xb593314e0b08b4ab3b3c7e2b12ac17716156a09173e8993d3b8a86e3fe700767149c3db4942aac436ceb10a9fef48b179ff1238b690f615f9ddf1f7fc5ab19739c06f6370bc4e37f3ab5435589f438b4ed5d318c4d6999fc4f03a5c011b9dd8425c3f7c123f0ecf5c58238f675e8558787a0ec049fb079d142d39f7c264b0dc53639adb39146bbd13cc67192c953a178b425d4451e8b4fe0edf879d576df61094268cc4f5b)
(br 151
(pk 8 28 0xbd01cb3bf34bec1549f87edfbb2ab2eccfa38a0fe6b5c6be12fd04d79b2696f9c5012909784bc97ab5cbe2d9f82194635e25a2e55d0c5f99ac7610518afff9f1227631d749f63156762f92fe722fec3b7fd6c18e7699ba8bef3117f77bbd01c3f18efc518ddfcfb5d93f45cd95d5ea867f2fb9e68661c520e1c761afc7d469bb39e6ae82c9e39cbed778e0642f644bf5da2e6d82c04abd79fc4f9dfd8776bb19af4fce8d7292783dfbf14fb9a4f8ed76c26313df67fbd0f77f878015208628de68b854d96f8b5ff0a32acec84625eb1d1)
(pk 9 27 0x39cbb73884c6fe739dfdc3c24073160d58d9c88f5b30fd8d8437fb5113ee8fedf3561dff4f97bc3d9161146fb13fcc12d773ffd3a5b8b462e1ecb1ee777ec13b57a296a6fbb8d4a5ff0be897fe66bf8852d7450c3f04d4dce1e18afa512d8e6c938bf55b0e154e87e7f364d72770212b63ccde3dd6727ffee276a66991dbe62af7a2d1a410e88a5a8e1e5f0555245deced4cde6e7a51ffc3ad8b64b63914ffb649c040aac5e384a4b70f8b970a30092e27f75db9cb60bae851eae1dbdc6db3f2f8d98b51275d802b6609eaf9325c6bffdc3dabae9fd3f872ecd700aae64582c502e1edf89d449546af7605562a7e13fc9fdb9ab82e10c8b3646e4fde7f600802ab8380aa5ea903808843eddc6b305c079c01fb28727e0c9ce48acc77c45ee44b63b35d747e7135c9f34bb10fbf6cec3ac4533e4f98e4509fccc6126ba4b1dbdcd975)))
(br 159
(pk 8 26 0x1f61ef396424e2169aef157c7f5918117af49a3d92cfb4581e97559d817ba5b279f6e771f048e9b1927812d7eb32d83ef70b13a245adf722d84ff14096977ba082daed93f0934b74e84bdc7f4b3e0093b259b8be25c2dcdceb30f4bf34f76b84e5f3726f8e4efd93449cf1e01f099d8777437dfe917c27baf717cbb769a1efb9b8e3ce5a5d1bc78d2bbbd93516e4e75924bd7bc53dcb73e3932682a4761382f71bb2aaecac44f09c169964163b5d007ecc107399ee017181f64b7bcab0259a7f60713c165f25399af3f0f70796764ce4db13df782d31d9646f2d849adef4ea08d3fb7bc51bdd3a21ee5767cab2ac9ef738d75f7c5be5de1a20f57d45565b59a743f5fb89ae7338f383edf63)
(br 124
(pk 8 25 0x2e91565c7cec8b46ba1650f0b4fa6ffc5f2b8a31cce8f4243adbf1469d631642a76ae96e0e6b54a7cffced63b425b41c7ce972fac57591368af7f7a3fe4675abae34a4662f114d66334a7d75ce1798ca57becc9ad723cbac6c26ba5d174e8a320535f673b10c8634877e12064d284c2f61c9543d0f8be9763217a3d742f4c2dbd79c8a126935c2fc117fce2718a69acd36fb91eacd8ca7c2f30515ef617fc166e0ed12b14bb8da365a68f53e5b94aeb9c6ebf73)
(br 166
(pk 9 28 0xd44f5ff9956d62132a98887bfe6ca2cd6765159109d5cb8a3822783cc9f0213cbe97d334ecc5fba032170e7af2b84892f1682ef181e311d82189c8af3702caab4ce6fe5d72135692c94db645769900bc6213964c1dbab313065c1715c30f2116bcd1603e5c5705d1e30f27bfa2e123774cb29fc390222f04999bb6719aee2f525359cd74171ea2eab13c5734d65e7f63041e076e9fbf38cbf0135c94e636ce313f889f4097edb4fcc15554c1009ae7fc137feadc08c1e04197895410d8cb268f1d975b63d80417d334d3271a4b255e81784ce6075f804e49155cab6edcb3b22bb7113c02e06884f60b263b7139065ef5fb1abb552ed9cc8a9f8048105dc4f65ea48c7d23334fec6bc595503c17b31573d6ac61f66710b9660f157255176e89ab9578fa60b02717259eaa7fd220cf38f310356cfd09b0e9d36cb4bb3b109878dcabba739e9e7a60ef9ffe69b0e4f03fa4ab7120451aec4f3f9ccd759bed6c5f1abbf8f53e728f381e774b6cb3426f31e904e4aba2e173fe2d40b0e715b16de7f613f7f5625eb3748c74b9fc7a59d8728b93ecdcbe61e74f50793fa66bb57c1f7)
(br 96
(br 215
(pk 8 24 0x3f866f7afbdc0bc28b986f43de205dd10f8b5108a4101f44c62cefb91e8a320b55aece39d4fe3d6b4c8b26e0787bbe820a8ef9e92ca5f760ac4b105c737e66319674f9c21f4448e79041f2e10402a57c1bbd948699b30d65940bdc6eee48677ba005c662bde9f51f4013d8c60f2437b203f4f0977c6b49935ae8eee7bf8ff67ea3df3ac2993ab4ca51751710aa4597dc7cc73bb48a73c84218b0a8a1cc566d19eea499b8e64dfc76d58ed9915c76939be6e391b86fcef75f0e7dc621f2e967cc47966b41f1dcb852be2290402d9d67ce8b8f5560afb87a4ee2995d6c842ab1e8ec5b7f7989c1f75c1)
(pk 9 28 0xe705ff31b2628c826094bcde52fb3712d89348802eedf18ee9c757ad3268123c02008a5e4131bc0f4fb5a4fd6673b1a5d05ab81d741542c0164c51a3cd69f2d82a85674290cc25c0a75746d5f10454ad9f4b9dc0f2eb9c15704940fa618c2ceae25b0f87220b8d7adf59d682a1f4f8e33b2d82cbe3d38e2bb8fb89d359c676a5e078a32dae9ff2705af5ce63a23591fce3c7cf5a7fd3e4e73de9d52e5695ac171229d5ce4e60f98b395c76be2fa3c2c1bafa3c02637f01e7705705ff6ca4b02c4802f7496e622c7af30593a8a5f7c9f1c69fe7bb56c232627ff86caf49d3e87af525bc736484814584e16365fdc9ff3d4c9d43d973fe941dd16b1db3dfcc01732c7e23a95c5eb9854ad7292de600b5af932ffb897745e66b15d2eb25590374bd304dfd3fce09ca35ae4571db6f82bceb12333d714cae887ac8d9973a8ef3ef3c12d))
(pk 9 33 0x1ce1eb9d09a2d660b512d969e3c79e616f8f3e73a28e7ff389c6f1876c3c1f4582d66f318890278838f1f9c253e45ba055b2ff915e63b36a7c9c6b752647f92ceaf7acc7645039b53e876d62b904c6ba7276f8271afb7d876bffd598c242af3739648113d173907da617eaeec63a7c5fa25b0c73b3811e837d6a2c7afd92446382e07897af79cb671aae3c6b39ffe571a66baf91ee7ec5593c1c425dd3fe5f3ff77a456a3db6e731a8ae89e7ab8c7b03b4dd2163ff1ea19b2a27520512c1f03df65b38e0b8aeb31eaac767ff4def18e3daecbe0774fb91ed361c7b38cb6604d31da08c5e6ba2bbdcd7c13a4be6b73610e42c4fd1233021d11b3f6e55638fde3d2510f0b1cb5c0138cb63d589813bb9d691e154e38979f6bee95d163ff4ff38c9b3f364eab1059d9649f1527894e732251d82cada2bdb10c2a3d0ec2ad912f3ab9c61ee77dbc536cd92cab47a750593c62e95d2b57c59990e40f2fd69c6d7a435eaea889ee71da75cc9c74fbb9c2e2539ab4ae56bdd826d0e40a862796c1745d63a75f63b7482c87a7c5fe75d93aaf7cc0aebc4f515d8d79f73acd7a2bb58824fac3aed32752fb640eba2be096a9))))))
(br 90
(br 53
(br 161
(pk 8 27 0x119816632062e17b2cb607884dbff6bc6f1482747bfd302cb5c9a66d6bc0f7116cb85be67bcf57a3fe8ed65f89fac6b2b92e4f2b7ecfe1e82c7375ab87fc3cbf0305b04c10de287e2758bde6878b45c59c2df4c1ac477ff712c4ae896032d2c6f4d9ca1d6b8a2dff67e6d04334ac5fc0593c7bc3f9c7ff612d09becffa87199fc3e5f9913e3fcf2dce048482a4ed58e0389b67286eb4522dce7a698bcda50f7d25ac4adba7395c5d3d1da0f5e7ffcc4583127ab4f87d1)
(pk 9 25 0xbd93e7fc4a5ced359682419a6d714855d484e9e58a75e059ced71f8d74fabb07d2ed78bcbfeb04c90c625ccbcdf18b9ce48a026748498df6272f65b7da2dcf0bc5a76bf641f4b8485a8ed739e1e09f31af7a0904dfb646b849b20970f6bf7dfc139b3ee8f358b10170f9207af4e4d5c1624b61e82d2688251c0fa8fd8d951092780275debf816926b0fcd75e8e4b5c0c2670f27d6bb1ce88a01e5eeb50c1f4baf4b7cb32db2238fc537e3642f5ef8c06016ce1fa135eb9289ae479aed1bd40e3db8e591e997904537ed9d7a5a2b99fd880dff28c7a5c48d7e639d67496edd45627a5f91f25fc18fcebf3f82cea6287ebd16902298f78dd20fa5ce78797e7f2b6c70bd7a496c8491fff2893c53d62bb19d8933eff9fc3f04a3b7cd91e8243f7227b9ee8d91b5ce4cbce7bfae91e7a23297df79848c64b))
(br 67
(pk 8 21 0x3d0122919004f7d63ac57d42b854190462d33aeed7c44d7dae2df2c0e8f1fd96e76bf7c73b5c7e3edc1891b2752f9fc3a98f9e3112f3497387e5b916fc9d1fc07878e462905246cf397cd7ad0334932f70f4cbce4b2fd5af7b8ac48a2d7fdab9a5c3c2f6987e68dff13746d1dc5fb3bb2fd14e3845739c713c5a6a16b5809832cc24dbcbc12ebe78dab33f9dc8ad21ffac0f4c73bfb8a881ebc1234b54861782fd30f6e7454c95a571f9af17cd686ba409d4bb625f96a4b6f85fe60427ae73f93cbb9907d2e5df16bde609f79cf0f59)
(br 95
(pk 6 28 0xb1de635ec54a89c6d37bc0fc3c3ddf15c8fff9a8be8ad9cb39984fa323c7e3d9a62f5e8b1f87bf9c3dc88bd62fb64d1dfa4b5d)
(br 137
(pk 7 20 0x3b7380b5bfe97076d7b2c049cbf6a72f378a6f62f92405ff73c54016d0d6bee79b6cc7389c8ea5befb2f8edc9efba2eb5d9ce71b5cc961bd75cbdd6d782ae514017f082becb39979b4e2948bc5f5f8bf24db7a16a48189)
(br 46
(pk 8 30 0xfd64ea9f00df81934acd259aee913c2f2fec70b532bbc39d55189e3174a8699a4bad1d9c9fc3df3af8ffaca4b3f9e810a3ffd2e726b87c5f29f717cbb5f806b42f165fc4f07ed76fa663ffba4b164be76b1c5999749d53e4642ae1fa3bddd2a18908eb3c3c290ed7d7b2393a4b3fb87c9049c8187eb1cb2e1f1efb03f0df33cbc2459fb738cb1f0cb5ec89a437f986f179fc93abdd006b262df4789c2d7201319e3e00ea7febf497cbc12019f73a864fd8eeb4c84fe1e17d11b5761783f7a2cd7e17bad7a761dffc7f515fb8780861fad7d74b3060f8a6fca2bb170b7c515c0f9c77f16cfec9acc1f23f0f5917cfe3f0be7185ebabfad5e9cbffee1ee400bd4ab85f7b07e67e0ee201106fc4f47af5333b9213c28cc601920f87e72d76b)
(pk 8 26 0x3d9cf7635d99b5334bbd44570f691b097ce6370f4e9a5330aefe970fd04473187c27a3daaad9d3316cf97e3da9387add7a4575b58bb41b307c5bfa916ad6a2c95c2ae95f2e9640352d84b417ab90bf52718ae6d3518e073b5ebac1fdd9239d65be31394ff3c3da132aefb07cbb47010825201bf18e07164627b75af5ea0b4ed7a4f368a78795a2bb48b3cf077437da7d7a6913dcf104b63c0118b9e9f0a8b47b257688abb8bc50425a0cdce971edcf65baeec525f9265b48823f0ecccc639f166645bbadc441bf3f87e8bff22c9f2af24bee2bd568d6b29773cad721fb5c75b6c961641f314db7e8b03b4c4f7bcbfba7f7fdbe994f9aeb3d18a27f5912f7))))))
(br 66
(br 124
(pk 5 17 0x165e2b469fb338d176f924820aaa4feba55d7a124ac135c0bbf)
(br 118
(pk 7 21 0x4ba3c6c93d584acd748b52f70322d935d09ff9742e5d0b01f4993e1ebe5d0193d6413cb964626b1db87f58b31b9b216ffaeca62e5b002be125b364c62145c765909ed6ea1eb8cf9663ff5bc72ccd5407a4c8f116f172872ae5e93c3493cfeb23ad6495af1a5b2ed1da5dacf0fe72edd63d20a3dce2af7abf00bec5f0b2c9577473f770fa23fbdcffdd7db9)
(br 106
(pk 8 27 0xe3c9c9205d24fba55758f627b9c4f24163774b052e1db89eb32f1bb67b71ecf5af4023d9ae6f39c1e1af3f2cb5e719570088d75c3e8bed344fa4d09a2a804de29c713ea588601371853af248bd629724d25893e271dec8e329813125c6da39decf3cbf302ee00b5c4a70f92ab93e67ebb655d8432e1eff8068982e27b7d924e3e0aa9f45556fdd6175649005c3ce7f19abd4f9c3c718be966a89e9ced63a5c637a9144dfd651df2f42c24b20c80d8205f5b90879edaa9b68aa59296bcab929af17bc5127067c599f4e7f105e55a905e953e61952a9cb8c38e66167fc933e7f1555e6c320b3a8f679afa5cb272e224ab6ba7e09fa427923d80293c44889327917d9d4ffb902ab8c965eb5c7dcdc32055dff7)
(br 110
(pk 9 25 0x4c9ec010b21e3b70239ccc3dffc739727e8fa5db491b4e7bd70f02d7cb72497cdc17d88164f23eb9b497ae43d9ce7c70f39a436fb2f9d256c169edc3ce5be310debe5db33f934469589dacb9f45236af92582dcca37a90c821a4edaca33e80f2dbf7670f2fcd176d4ee71f209481602976fa7d4d590427f1bcbe16727872c73b85e7b05b4b221ed3f05e4ff5e23e9ec2a8feb6496e605f76b15e82ced6041bd93699f4695db05e014fa9165a383787baf397981a7d2624c575f38e1daf4e2b5ed215f9ee1e6a3702f69b104f829f8e6365cef1eee4b11d447b032cb4d59e26bca1906671515476cb2ed6e21e823d8dbaf499ffe78b773f6724b0b08cbdeca6564c13053f15c16ffa93c72876446e49b04a59643d76c4990f77147067c4110576c04e79b3b2c6e9f1b2c0aeddedf8ed1afc71a564698aa15c8264716459b13597be3dd924c6a4f1ca4dc348d756be634b9c96c76025a3c661e86ea45b836ce733e0082f690378a475eef83fb480926bd0aa919e44c652d9b3)
(br 86
(pk 9 31 0x1a9340ce3314eae71aed564b724d7a03b113f7738af4d26e3078fb8e7f1346940fc72ccd716419572dcd2b164d8271b87a4b3b224c70f17f1bd85e49f113dd20aad9daa98ae7bfeab20af476b515d24b7588b20c4be39c5acb44a387f1254d43cab876e2416713b8dc945b819c79ee9121a45e03e7ac87a5f2ca2ed195715c6f258e22ae24c9a5e1effb46a1dcc067349649766d939e10f27e0673cb3cc5e2ce441219f139faa9d3ee74bb413258c8f74a12179b3823d94104b8cc52dc7b2d42785af4abebc4104c90327d099db661bf05af24c6e0234805af51df0926aa879c7365910da56634e8d9128cc9a34a59cfa732f353079e250edd7ae7a7d486416aac539808020d5198101b9dcf2ae4f02aadd4830fc4c3e091926aee9c5674bcea302a55166ed0626f4a976552dd56c564c55d99c6825592664933e4a72bac88edcbab64fa93ab9abfb9cc1292c92d042957df04e3a214f3bdc37d1711db263c12b30b071d1410490567c582735dd2a8b3994f83325d54b363bf)
(br 64
(pk 8 29 0x196d6d7876cb1bd058c89dc4155d24fa53b46e1db43a3d49aef147664b7c6b84daaa249bfb87a5a6fbb5af632e247e0a8f0f11ce1fbf2e3cf7ceb33093921ad4e5ffc92c92d4571abb58f62bba54476c1527699617a4b2579ebc73c9d9c7dc9b15f37dff55963b5bf9ce6b45c6b7524cb843c0bfe29df1bc0267f6c827526c82dc8ffb912609f6feb37fd64290b7daadc5e62323a3e919e1d446f1bb81589c573)
(pk 9 29 0x1dbdf97e20997c6e6286e3970fc43525feaafb83bfba9378e3cb233d9c60b2c55e3fdc47098829347d23ef137c8cbdc3ced65a3eb1924dd2bd713bf3c3738d7e52e6036bb55596f30364521b05afbf21e5f9a3d7a932e131b80c5e23341718f3bf29bd1da68f2e7d35c9f415789c41563e81606e7bb9ee79a93defc8781aae09d29cd35ce15393f9262b9dc9d6b7fcf7133e0c1f1eff9e4135dc46e55ce39c7b3aed82f12a9b1124253ee925f720a3eb2dc3cbe6b24cd76d304abbf3fb8797aee370378a8b1dbc53e43ce64d296bdd2233b957ff9ac573d8944bee7b9c6a5330f73e3679e7bbb43164df9eee3e36d3e0c992570f4fe32609daffb901a49b232217b8af1e693e27885f74a331bcfe12bf4a06bb70331b9b3be590bf334862bafca5aecc25d79b446f724ca31e3679e370abebd272c231edff55d98f1dae7c71893879c6e610705c9277cb235e24db42f1bafaf4499b272bd188dd2590f59e5a7c496becb1bf0f10f4fb5e945f7f32c2a855dc5df2ccd0d72521b04161573926f14b274af9275e73f555965eb87b0664e5ff2657ac4377265aaa82a419)))))))
(br 96
(br 110
(br 106
(pk 6 15 0x143344f68ccc10faac1652abde64404a2d782d262a8db219afbd3228ccd965b4cc64ffc528cfa69cf983cf)
(br 98
(pk 6 13 0x35e43cf61f3b5961ee668993344daf0b07b0fe44c89da49b69aa9af364f767cf58e373b56243ce2b2273515ecfa1382ce65f90ccb9f)
(br 34
(pk 8 30 0x35e452e605334fa499152b71fc6b59b1c8cda9661985283764cbfe5714ef9fb2eee2b10f6da58b8e2cbffcf162d7960f6879c7451ab7c3d52d9053ef3b7146c8d921ee79c96eb11e9b5be76930879dd6e2df4c765154e566b1d44be3db2cda6a71493229b29271d62ed1143b59364527f365e2aad334fb5eb1c6dd553db8c52e38bb38d9604bb4558f39626d5f37ce43e366cf046cb225b9b4e72bac4c09364c96798828797cdc5973)
(pk 9 28 0x5b94f8879ca09b244d36436f887a4d33cfc7276c2bf9a7cc0ac43daed2e236bce69a8acb3b1cfb38ae274d39a332393f1536843d626a82f7a33711a8f4ea4fdbe21fe3921d8eb1e78b758de876c86da21ebd78e97357fc627b72874c9ece7e591439fb711e6549dd64ad0c7f6e971ec2c592bc96738fb729369b7ced34fd353e841fb773d96768a318887b646e71d3e9b688df820a5cf43d04e7ece92c16b11b887b9e71dda2082a9814677669de9cf5dc862674daaaec173eb2c82610f30282a2ff9dd3e83f566994e76e7fdc3cd791d64e5334b85bbfee1e9f38a7778e87926726c94854c0e982dd0f593987b39856f4c0b87926167680fa4e4b13fa67538e6043db6704d3379f6edab116e6d4fd97910d4465f62b2df294d3bd99ff2dd7a2b96290c1f521eddc364ed26699bc4983f258b218c96bb24d3f23324b76d98ad1ebb452d936a6e088a41ab5f00b3b496c111a0c9))))
(br 118
(pk 8 26 0x2a33b41104ad4138c0dcfe768cd44e0b399d8662dc97ae955514bc162d204d48af16b46b28dc41f3992897ac83bad0581d3e8b96e74e7f32b7dc07b9cb6baf736b885500fa084fee1982a9b25b598979cf51809ce594cc5a720f8040f5d7b89c7b80964da06156218b40fa5e00cf8b39db9555a2395680f066972dde68f4112084b5907d2ef72f8dd675aa249bb92e27e77369ad7c27721b4a565562de714564167629f7165282a29276c9af45264ab719b26b7ecd9855c05e6b32dca5aaa8a3399b551a4ca27222926f7559c721e52425a0a3c4ae86d592acd9b30939f11b26fff0525bd6b670aa08dc02ceddaf4f9b5e677bd)
(br 106
(pk 7 18 0x3b5da3b3d8dcd9c131416f76aa1b9b2c8925aced3185518ad54154499142584fe483f1980ce4a4b2ca335155c65e0a7ceeb12ddcf7ba86455c48dcc89a6c505b55014969462b4de60bbd32260d14f84af4e3b9e425cfa36f1)
(br 198
(pk 0 0 0x0)
(br 98
(pk 9 29 0x12b47763deaa20998263b70f649bb55d4edce7925917db8dced6ce6d1db77ee4c9ecc8e985512b9f1f43dbeaa8fa9d1ed4aa34dee154a3aa83eb139ee3aec5790c1097911efdce3c6669cfa157f7659b4b649d2aa33559cc4a16c55e95a69564b2f3b70d84b0aadf6bd47dd7acedcda3da33718ffa4ab5aaaaef338cee40b7c6e73f2d3e92690d1981af576c0fd4628c8a3a556f833f73fe52466d9359199896c73c330b5e8dd76ccb379567b0330f94555539f1f46c8dec73fe53326b67ebd3f849dadf364ea71c6e5f1e8a3ab2ae5c4fd5d696c523b7189ca895a8f5186edf14ab767fdb25dc663d949e3f3c757fd51b22df37849da43d3eab498d63da8b5effb4676f9963af533a682466467911dbaad99a6772c73b5cfdf65a64e33df226f83dd688e869d4f83e4170259cbe9ae1e6d96d247707cee881f6fd59964bc375db03f518c51b8f6d7af6994fd995a6ce6d1db1bd5662ef9be7a5f2ae68b724df6da2c8cd76cea56d46b31de65b21b89c49efa5d3e52123b16967cc298b2aaa277ec9af769c6b15e902067cf23337102a5518ba33ba5c1)
(pk 9 27 0x5b9e3c865f25293b926ab3027184b913d968cb3499668a6334657e236649a324d626d59bc76bc488a09e31e36864f0ef78cd3f14aa197a484fdb95739e1b25973f3da62ca5293df2245e8de69f24355d6256b6894c6f1dee378f055425acf5512671b141db5a936659989c77114bd19bcf2689b8a3c461db96e7635e7a7c35bff1f5ef44b363163666337ddaab718adf1caaaa7dbfa6527db9e6e339fbe878df2b79eed92c79957ff71890ec87919e45b221e21e7ba92f8b52e2310f593b0f75540862a8b165da92cd999269b93e971b8ae5292cb7d1a082711e8bdc1f1dc552e213dcb4375f723b496ae3d3a85bbb4937f45d333a8845aa3be6f95cbe514579978ede23710f523b4d5549916cd63ce0ed92f7cc4a3c3c5dd559912f1661ef3f9c248a21ec89d9a919cb9ceea997168c4bc37d461ff9c7aa374775f296c9333bcf8be5d492da3a66d5dc3d1990f4f84948eda26fac493f7145145476e98ec372c87c776ae78661388ce65e1507cd47a4d5f2384eea45cb8ed591d8b4466ed51ba9ff303304b5ef19af8cd3e6a972dc13cf6289fd13c77b735ec09e6d7e87322ee55c1f7b8d93758a5c1))))))
(br 84
(br 118
(pk 7 17 0xe2126c8327e1f9489f6ec763df58c62fe1c8a8ba5dee8273a2e3370f119f12efadfc4fa039dbaacfe3b7ac7f1545eec59e1e4b8effe55890ddc7cbb3f8434e86feef6463076c9adf598e1b9575ac506fe3743556af9d3ee1efb1bacbd2e9d09058c7e9)
(br 124
(pk 5 13 0x7fc0b6b166651cb74ccff91165da9f0f7cee1e23243cb39f357a37)
(br 110
(pk 8 24 0x2fbc545cdb1e96dcf058ed2704759ad9749ff84fc3d3e15aed59dcf1ec577f1691d64e79d8b18abff38a1eda976dc3c9329e74cc691b5af0bcb770f295ec67be6f8beb2ea3d91497c04dc16ebf2e5d99359c5a31f9c460f9cf562cdec59c545f9d17ffe319cb47162be464cb7fce77ff145f776dcecb010b75f99a7c209d8064831e4aeca787b587f45926e2ed3c7df2b45e56b59a893ff8dcffb2d4a7dc9e38b773dda995ea7c7678ed63b62a96ce7ac94cd17c6aa4e02e718e2178e6955fc69df4866b08e2320206bd2d918feea42663208dd7a3de5892fbb64738c90079e5b399a776d497b76d9)
(pk 9 28 0x191092d9e2e935de6b14f836fbc727e3cdafc3c8a70fbd23312fb02789afa31c41b87c9601c865702fd6f13b48acb70f06c133feb3804c9490dfc575917c13c4b2475d32295437d8264a910dd26cb4c6f343fe828b568dc55548864fc2f5e8c6d1e991494d2a4036b98170f7993f5d2cb22ad1b7aab8c6b01b5a336bffc7a8bbddf60b2b6e8be933fe63e738bfaf4eede9b9e31f0f05ee7a518dd48cdc6e913f371fdced91b3af3895f1903368dcf34957228e29b21bb5b3ac40c9a476cb7c6cb912a92eb8d246f8238c4a2f24d25b7cd6ff9a8aeab1bab4c15229926c914ee69f4a336289b219c3fdc6f4f93e75451b2d238d28158cd357ce2e969a7de62bb19055acf1f0e36519b8791895146df3cc15938c247f722fa48bf5191de6ab6996c3d097f749d2e7ff8c56b23ea33c6476aae71ce39baf37c4e7290d3490dda70ff74f9d4975535e6bdc715cf605e6b1d9459dabe92dbe7fcd65f4982d9735b646bdb396e1e392c9dae9365c3c4a7c8a0c5f0d92359d34dc9218a966919f9a7dc3c9312893a8ea6e453fe3ab64255ad7dd9ff3d88eb236dc919b5a901))))
(br 124
(pk 2 2 0x30efb5f)
(br 98
(pk 9 24 0x5f17d2ebc71eec7b0aaa238b7a01338edf37c7b76859719c7009b52ad7ad61c695457adfc43e1e5d976d276bfe6c976cde256bc49af559893ebb0956e986a4a13c3f9e498d6e723d34e12f9e6b4fb8ad784fa79670f517fc575daa324d35cc5f70f1149c9373cadfb2387ccb24cbe776f9768a1db82f3bb643d81dc665aee7ce6364f1fe78be77f7833fe5da4be1e7724cdc09ff9adbe591e80f9e69b6417b48dc941781ce315c1f03208f6a8c13ff659c7d79af39fff3c74aa8c93fb7046d2bd1a9eced24dcf0644bb3b684769399ca6928c5910de65efb74b9fc2493e6a8c26e0a3d7bc3cfe92e7bb914c1597fc932887ec4f189f48e8a1327d37090df87828c43f05218af4484d57ff289b8d94fdecd3ccad738867fd82b205570f3879ec4156f8d21b599665a7d32771676920a1e493784e6e12e1f1e095697cd2e1e7710f3d80ce0ba4a28255d4636710c209cfa70fdf1ad13b7f3fb703e3701b6449b997a7c2f0f6c11bc24a3c3c0ca19774f9648e87bccd6eca234eaa0fb2290ce2b9ef786e7b55a7d4d4cd89766299192032bbc1486946098f6e0ce32fd6b9a9)
(br 70
(pk 8 31 0x39a5554fe9f00990f1bdef6f83e1552dd7a0aab122b2dcf3493f38a0bed629551dcec14cddb2d485f033b424e5ef76c1e1e01e98ed5b9c727eb1cd269de96c8ab13879bd568f73d97446ff0f370d6df093b7878df243718c7d1913b4d376232ff804d87364154310662a3cbb6064e293f55b9e52923765b8c6b21eab7bcc57db9c527e37499f47bcd20f81b5e52a9c776bd8cc4d0311d4819b8daab4aa043a211c9ead44c4671a449a625b1beec0c95a1f38a0aa71d56e793f1b98a7b)
(pk 9 28 0x1b9da8b1dad206d76bc69bd1ecbdfde4d92c6bacddb227bdc6cedc92c464864f5592589ee39e65f5139032d18936a7d05eb1e79ae70f03499e39aeb1771aeb1cdda66bce9f769de975641f070bd6d4a3b7d82f6b365a66a3704bec7b6fa3c6e6969b675eb8c9ab27ba4b5c0be48f744f6e72479d00cf22370edc6124ae94661bcfabd2c89fb5c467d32180c3e25d3073dbb8f9db21d14b8ede1e78f9c3e651e5b9ae9f5ee992897dcb60f8de13fd338c4e8aa59694660aa9237c18cd25d2095ba2a9d33e9b217a6494d3bd2c8d790c6ce080e89efef73d91144e389c577feedd27b394eb3b738d4865ae9978292c2418de0f8d9f0484b3d887b4dd80dae5da5558dc425904c8f71a33676e9271fad1da1674cd74fb7c2419149f82a8d7b146669b646e1bbded2bd0bc1de9b2c8a71f5e03fa6959173ce31a60cdacb0bc57644c09c773ce35896cd20faac8a373de321eee355b4e75829f4d710f372af5e7247349a914a58a4861ecdd9a48e34b5c03bb524f676e0fbdd5a71f0bb489edc469a5b5d7db9db3a4b5ebeddab91c9ead3d87bd79769b91387b15fb29f5cc3a9ace46e03af8bd7a17c1fa4e990c6ccfa0553d9262e2f95dbe2ddae4523d480fff39ab5b3b05c5)))))))))
(br 140
(br 143
(br 166
(br 102
(pk 7 20 0x2cc491a7c452752f2992493d1483ce43148c6381e77fd8d3a3132f57c628940eed7a8cd24d5f9ded89f7423e209feae460e1fc27ecb3ba54695c4a8f2a82ed5d27193efd4920209dabc952f07b87fb3d78803440f387a7e267161dcee493ff2ffb966929f51eb)
(br 78
(pk 7 18 0x35703dc44f0f6ff651a8ffc76cc57cd22fde9cf1759b879ed8d6fe4b2ff7ca209fdc27d67c6219fb30faa9ed8f5af565584afdfab9cbfc7192757648aba2bf2ed8b53e6bb8acdd27aa05872ae2c8cdab902bf213ddfda60228eae28d932c9cba46fe98dc8abd6557bfd97dc566f5bb)
(pk 9 34 0x25036985fe36552fa49674b9aacc62c6627ffa5df6c233ddfbedd8c9aee20642fbb5a7d60bb60e4fd96e95df6c0cb55466957db9ab19426e26bd58eb5d426c39aa334a9af57218b369bfebd4f965c3c1979c88a4e973ff5ba462c938cd72ad66bb6e049fa0921b49a61e91aae1249ecd51ba5875ea897c73d5a4aae17eacf5ab964d5e5c81699c809561704e971ec057afd512fb9c82d5dd22af56e2d3187abb33f9024fc0ff70fe3d01471abb26c8d171559ae412ffacb3e905cd5dd6ba6b9db24eb9523b022796636cd774b0e27996b7038bf4425c45f5e81c5a957e9885f0fafdff92800b48259fd875f81f87d5b8152d3e2cc04fefd35c4f6191e9227b3241ae4726ecb2327240e2556197e9020b89f2e03dc8028e64d25337fd7e40b2ded9a967394b84adec3a74a20b9024e5f2381fee09123bb4e956be409c6c881e278f58c91c82b34fcbfbbea17adfd30abe9a5bb2f5043b734e8a3313c6e73b0e72375169a3ef17e9ae92abfb)))
(br 161
(pk 8 27 0x1259d66227f335f6ae9f47a31c46153bd740eb41f2d82d084ed5b160827fa7a61ba71953adb427dea387a99fd81d82bf5841badc45a7df2f01ffd7ee45d4581e5b4a82e2756becbb0699a25af40a073f969b6945f05dab8ed2a5b96d17e1e167033145c097a775edb2a89e8fac9bac3b4701aae69af99f87c5f989e89fad8d307cc49476f643b2daea91b60c8db6909cb65ff14b7a4be1e019d97d76b437efc9c0e48b572d8f4a334cabfdd1)
(br 171
(pk 7 18 0xbd5d5edcbc246e7f45d430185aa18294976f179cdfbb5a03fd6d218997beb7af40f8620c491f57c93a20959926eb453ac5376456f8b3e7067d9180eea8bd40edb3bcbafb5ed6fe1e274778e2d2f80a7645dcbf0c6e7bf394549fd743dcf72778abba3be15168ec0a7fd31bd667bf1bf0a190d13fb0c4fff1f6f738be3659155a5159cfebf13bacdb7fd179f)
(br 121
(pk 8 27 0xeb458b3b6cd386d5ca2a55afb3f9281aac11e1c913d330c7dcbd3a8edd65207e32ff08de00993119b63daada6bd646fcd702331bf3f5fcf5015e917acc34cc0fa19af5e3896759d949336bc57061eca4b3eb5f8e38b2eef4bdf195a768201dfe1e71b65fd1072b70e9702bf3de929497a2f35efe039512b7a4b967e9d966c3ad3c60fba9698692f74b8917a5ed1bf294b8ddde7388fa6a2c32d5dd2697a89e73d580f097eef568f47651a1a4dd)
(pk 9 31 0x2498afb87a2e52bd9c53b47ab2f8b15cb74a80fd20b9f744a28a73eae73846a6b4e7718537ba6739145a0cfd69148fbbb699a4b48ab7848f52869dd9697f43229fd251dd7d726b57efd35037c7dab9245ba2cfae96f3b6185bc97388476cfd7e06ea2fd0dd213cbbe75f95b9f9aea185eba6a0fa881c0d3edb1cfd6179ab096df6d0eba310b892be7535dc4feba06b373a388e751cefb5d621907e67172b403d5a2b575bc0775f613ced43238b775bd8055f13d457b45c0f879a1d28ffe30ea1bb63139dd4d7ab5f2b415f61bee9270dab819a567c99a52ec099d7a603eaea7eae882f27c9f9225a2bab778f87a8624bab0e2e51254c43e2fa39e9cebd67eba474901cc4e2afcd7387835ed4345c94b4495f2ba2c9c176230df7e06baa24acb55b9e483e8ae24e3b18bc7749cea4fe0f68922b798794bc5546bdb979b4fee75f2ee194449a63d13bac6f3fba7c64708e944e899b6f15332f9267cd72d0213113c0eab58a262f8259a5d375e29c517cb437b79b4fe03768f53335dc53f17ff19faadc55a016bc77068ae950cd796af58651312f80cbe1700e556fe1e2fa388aa18b5c3ef61577ea1a2b9c5a2ba5586e1e70f02bfe954a7bee97)))))
(br 157
(pk 9 29 0x35e9504f24db4cd5af154345af95afd03c8eb206671d14d7a4b2cb48ad6df5849acb43830ae95f18bfa63f95786064a3d6c9d645252ca55625613b4c92d657f4261a2d1702badfa2335c0c76455096548779b8ff438ae61b344b6bcab35d262fead671d756d275c26d33ad1df6119fcd0e95cfc999bd846d778031f245ef3f621b555638fc924bc6d6bd840e2b3b0e2e21e58bf9986eda76ca41ee66bb039a71ebf615e8322e59b6c0c0177b4c6da2efc8b0b9a1fc645cecbf591028e3b6b4ab07c317b7e21e0e0cca4bfb1c3f4a1597e3f01f4e877f9d24e36987e6ae2f188cf476d7b6870de56064abf0284914bfa1659fdfaeb1dcf8b42b0b7ce9f44c0f4eadef15af3789ce7fb45c2bc339c92fed670a604cfbd7968b38afac379b7c0803eb4232df5b4f9dfb2b79e2e7e2744d3e2d7dbf86396c7e2b79c5a8bb5ec384c3fd0cb3b5e37b2ce2965629529364d21f8b4ada5e0fa16a4c0c1ffda39a6bf03759b24712114331698625a66a8131b8adf652270ff9786d05a597ebee4a13900b9d2a522d2ff0f1c3e961f)
(br 164
(br 171
(pk 8 28 0x1ef258852e2302ade4580e61c483d3a38ecb3678101f2a77802235b7be180c50f0c07fb84bc536827f5098d953bb74a919bf463acbc0eecb240b8d128c8aaa05547da5e954fa50ca3632b3acc8b9b8d96d83112520b5a5f841316581d11b817ac18d0cde7f0e8c89a216b7cd72297f2581409a1b656cddb87d02d6ceedeb47ecb65ee9510ac42afe2fcfea1b64a1b023738e6d904de09257ac8a68752f7e5e560c55a8ba2591d9a938c3998fc2ba582d95b2e4be1e5f)
(br 161
(pk 7 17 0xad4a988db4a92af56ca48e16727d783d5b854ae65e38483eab5b4a18ad518b4278b5f0f5dc2da2e88acec99251397ffe13ef912c2a776f8f48effe18be4744b2bafd7adf2ce2d310c52b5e4507d6aefd7fc571d81ec37f)
(pk 9 29 0x37cef322709f7dff1c74558df848d325d0ca1f8a23a8ace56d2f3fe64e5db4c378a76c24e64192865fe1d58ee03b6e8c17ddc9cae2294315cd4c3c0e8b5f6fb26a156ebc6fdf8acb4bd0a9097a21168ae3f16e2ba902bbf0a97e8eabc30ad49ff8b3fe7623f021f8debd230416c914765f2387a3b55ade5feb4bcc9be4ed7857a337ffe2ff0c2ab14a82e6d97daf2d2647e5ed09be232f8ad56072b89485fcdf4a8fb23d4ccb55a8b3bc2a71d96ab3ac02be7f1fa0164e6600a51d721d14a9330b95a10cbe2b525dfdd9768e36f81026663f16de29c55da88b7c097c8e8783f516903eb27130822701ab2b3087e455da8b7cd3a311c5fa3af05adf138dc1bdfaf8096376c24fcd1fb6052ff8a541735fdc092770dfa56a8d12daf30e2ed0e376ae3d5202d6c81471c3e91f0efd6215e5b263785424172c4d36cbf8fe3f6ae8b1b914450fc0f645af5584bcf6674333f4a87e6d81eab2dbdd65ec9ffcc44591c9c5fef8b5e3c31b72c2a1231061eab6c8aac8ed31fd2c2df258ec4e211db621bc71e9868ba4b1db108f7c61244ba150d4b284d197ebf9443e95b570f75e78cfe3d4b8ecbe5a153bf0f)))
(br 101
(pk 9 29 0x24b4588a7325b8ad30fdaffb1b20cb724b4a0afc7c56b65ab8b417251ea6a4b0f24426d9fdd467d8db1732496ee4d005ca8a3892dcad8379b2e48c69cd2793342ff94456f70a1fec194bcf8022b4fd589fcb08cdebf267dc7761e6d5d4591cffaf9334245cb8dd4370f6bce49ce78267ce29dd25929da25e1ed79ef2eaba5892d34b67d935b2e4240492dde4964f002db320ad58e48ce1e0a0a93933ff156db4225a5942ee0089e77becbf5b8330afc76154697396bce31ba2c267f464589ce1e2a4503508dead16922a8c155f2d8fd99509140c02b36bd2a8e4e9dbfe2cfad7e768ded335ddd624cce1f75cac91716f3e27e66687b437b97c248effac5af39527d83f4962772f6cb63654ab44bc6f6175afca20cd1d08d90313a4b2044aaf8fb0a849101df987fb944f40ae668b13a69b3f6c2bf75c91348d44a4275b244c3d518a9ee77967ab3ec2a720627ba158025a8e0df249e45bdc0ca5e34cd6f5d8048e23ddff9ff1ff0774074562031528aed86f3d01b6c37ab40bd609692c516a45983fb077a6b39a45eae75948323b5ff4cd7b36c829afb1f88b99899e9d12b5931)
(br 87
(br 171
(pk 8 23 0x2b2fd2587f5a4d1b32581fd0da1cacbe22f2f24b2ff0f5694fd9a3718bbfb47014c9df915a6473b5d6b2033fd5d61714baf4769a47064cc9ccfc930afc75eb883373d432f948540a43c43de3a2ac79c97030bc8784b4652455d44c46496b209e5e2c8a96c4f170d21fef833365cbcbeb171370d3be07ff05bee3de4b0383759be56d301a924b232447de4da6b27dd2e8d1a3c51692daf5e9aec236fdb2d9351d172c8dead08c95e7007ec8af701d4b2202588cbf9d0f06038185edf294977e711480b488b43c82ba47031f876e70b6fd1723bff8614d2f3465be07a751707e879fcac23814765be70b4ac073547acc429e5e7ad2d17426eb0bdff9f)
(br 178
(pk 7 21 0x2f65cb42aba496b2139d933ff00eedff3f80b4d7ef703c817ebff346b8d9015d2cd89ea5dd9f59162b3ae670b5e00b9e71ef89facc6f35da669256d13fa1e726545164ba57dae987948b325af9745d37dd9ae012db7ce72b7d83b019a75c4b2fdfc595f491874c6f7a93cc2016939c57ee621ec0327dd8a3ef7eeb34acd5196f0c3d70f38fd4b)
(br 199
(pk 8 34 0x151ecfc0ebec2626b9b5259c3f26998be767f009ff2fac6862f969348dcf5e89998959575a064091ead0fdd63b276ac4b2062d03d365cb60ae5fec15270568ba04d6255e6585ffa11fc63be13c562faca4e18979b4b26cf8be47dd1688c566958877f66caadcf0540ef5421462b6d1b49cffef9f786a58a67e880c6e93db25155aebf6646c8d377db01e3c4e18815fabd59265ea07a10c452d9c2687588b4ad2e47b5c2b032cf3c58af9b8eba203991dada27ea4bfa135c3f0385a5601b64332666ebd1c569df1fc198dcbbff814e2da2d296fa501b4dc4020524c0e4a526d4b8548797f5e2dbed86ad45d25339fe7)
(br 177
(pk 0 0 0x0)
(br 167
(pk 0 0 0x0)
(br 165
(pk 7 21 0x1dba4d767ec38de5b39cb385f32a261e6d0a93b8129091be49ce52b150c25d207a4877363cfe1195c349170735477c032b32ae998de5b5d93f03d879c3fa8c7f1d96c6f5ed6445ca48d519dec29227ba4961fdc23c3)
(pk 9 30 0x4fc147acfe4c911bc3f0a9575980417924cc9f2bfb213ad09f0d1edf72f266b22672595536dcbeac316c8bd26836c9331735c6cf3c55d14b29f257f42b072cd2b5e5b8dc2b58e59ded87e278560e36b5f7cdf3adb34220932c53efd4144cac9637b298f0172d12aa01e2a9f2d9a2ee6d897b4fa1eb2f0df5a16ab5fc7fcfd866212df87f768092bc5a62781e57e707ead01deaab6d8aaac32ce27a3ee9c3c6dab43b9a1b36756d5c35ead572ce4793c2b84cfd7add039a669e079fa467e2b27496194e84a963170f5d03df64897ee2bacaa9b6a58c48273fadc3eacd325575734f0c29caa8fae2d255b4dab976c56e7aae61bd49f445fd1272bbdb0e40a26078c42a29a1fb9220be3dd6a8cdb09c2e05c5601ab23c9e13eae0c4af7ce722fabac93e247395b882e6d89feafc0993ad00d1fce6dbc545d561193b879bc2b75a485517097da3cb2ad546df36d567beaefe4f97f470c6c90995877c459d547bb300a56a59ce62df7da3c7e16acd56e1e068b89c4f61dd5b)))))))
(br 194
(pk 0 0 0x0)
(br 171
(br 163
(pk 5 15 0x6e373104a961fb72f70f5f8de22e624e2b1cbd369672f4cfd40ced0bc1499c2661ffc2a45)
(br 59
(pk 9 27 0x70f1dd7b2cd1544be8b3879680b5abf618fd3b77c1f382f5270f125138791543239de5f619fcd325ac9ce6eb797b01d14c3cfb5f5bc76df8dce329ba2d91456179b46ddf091ba26b7b4673cd04fd9cea5b239e0643d43e75bca2b28b2285624be6ffd802a19676758b0e660d97f5d6bf9df6e1ebf033ae2e59459440c4a66522a01c1819bbbad7a779fd2a6c9b46e5f2cd14cff9e6fb4855864e15b7d2f4b1f7be3bf9cbe5d051f81b37e3b22c3322aef38077ce71fb461556ceb7bdcb26fd178d2eb10ab0c0ee3ff0dc4ac446f1cb6b1e66ba458fc8abd619b28b97a3648b665b0ff9cd7b49be6f2381ffdb9eb49abe1c63f2b39c5fcfc46ff80ed961a915bce2344d43205faffadec2c32b6434d0923f5855cb7f6b790223615d75b8173d115bb397b62ffa2e4715937dd4445a199fdbc0efc0645f39da0bff48e4cffe69515931)
(pk 9 26 0x5eca9ff0624bd4962419775ee047b7b6d34997afe268aef57cba73f9f87ae81e2770f7be1c817b6628a7f5c08f6e3387e446c8c5337fcfe90d5a4fd04c65eefd364f647b27eef3f5a4ad4d297fdae0dbbba64d0301df0a41406e31b8fcd339cb62301471345a0b4b24b0669efaa355daaa5eaed9a69f8f6c8bdb2097cc08fb92f87bf41979de6d96d9338e8846a20e4866caedfadf0381b8130eb3b87a8f581fb3f00ef8c09c6c33161ce2b61bf7a8111cdee1fee364086626ddbc4734ae9b69ae1e1f919ee1fcb85b471c7752ab215176f6962042a23459b65b39fac424ab48b7c65e73f0f387d978564736d36ea9671c96006fcb7440ffc77149649659c491daf1b9c5c3c5660574266837bdbfaa336c70f418bfb1da4d9502bf4476c8179bfacf7a2b2f04f0f3463f3474be79ee378a51c235b007ece71f9c6e9c483faa5d983b9677cc37a6dbf09359de909933b35b02f59e39262a759e3e95e7916b386f2df0f0adae0711c46eb1f83f9736c1b6560f23cd08b9a0536d44569d01039ae7f0ffec1882b87d2f263f93516695126fbbef7d746f37c7ea5b0dc3c2a4fea45)))
(pk 9 30 0x7381bfe4138d7b66a2604f65849f8970b4767bbe5ec8d7a178768ab785586fc9792c24be2797fc455e84b36c86fba3fa889e92ba4e24c97eb39efcf72745c73dfb5e379b2d5516765fa6ffc37dd9909d34ffc92aeba52d20097fff3f8912c9696f5f04fd9a4fb9a923f85a6feb13cc43103006cf0c9a2d3b9c6e212c9b0c46690300b5c6fd0d764d24d92d422126f12fc6f2924bdf34a844f2d126d90de2066cb97c37c905687b89b2a2bd1cf25b497fac7eae8ae0baf56202596f396759804be15cba6a486fd78b62792bf5c402ba4e7158922fd00976d666ed82b2d2fc9dc4bf9bee715d97f25d78664c21b256158b79cffac9bc4e952fd6c37a52cea31ec5ffb104cf7a27ddd837bd9ba1393c379220bb8164d51a8afff4990f7be4afd7ba7e03dc6627bbac1680bf5c4a3223095d7593f4096c4fc339dfa27b0b5fd4eb035fbfe9773b7c57119fbea14dd6f8935c3db8cf6e7ff551b928fda67aa684aeb4d674b))))))))
(br 125
(br 143
(br 151
(pk 8 31 0x37eb544ec017f30e7407c40e714a769af36ffca33e5f85aab10a5e76f4e734f7cfff655948b42d4795148f476163fcd07bcebd702ffa666fbfa7c2f25299278e5b7ee5ebdab4d277b2c933b5765c0897a25a66ff9fd174f8ec76d6f2dd154e7494cc71e5b5e8aa0b3d150044baa529f589dac2eb1ecb703d8e093ff78c0f05d44b6e721059ff25ebdbed2e2ac37465bb745c9727b81a7871bb38b25f6bd58948ab9b98a3b208a46992027de99c6ccb3476126624e9e0c520ed72894fbd546925edfdd059cb69f4b)
(pk 9 31 0x30e6a7909a5303aa29f258ece37b82d5a0c3b9d92538ef42473a59aa71b49c7db2edae5a53f4c8253d4b0734c7b84e752b312af6fc5f53dd406d5eb29f3e61a20cd705a2e2791d7ead30f10b2d74ea25bd267ceeb398e2a2bd7daeb9c8f4f3a82ecfd5a52bea19fc0aa5bd8e73a1697d7544e76386ad5d3e962fa1e4f92bfebaf1545cef1ca97a764e14ba7dd2f8be52eebb4fe497961271bf3ac2c5f43c9f9507d2ef70be4e8bd12fcddb60aa7c75954961239c9d4b3aa4b3d1ba9f246180b4c5a71d7b4961bef427cba9e4bb5c76d7925a5476070a5ae9476831ae87f3894494fba4edf97b296bd3ac277afd2ea784af4df7c3f87f92bdaf443abf3b0e0784fab12e7f49702bdf3c4b0d7d324865ec3b81fb2d9249203ee39dd13f71bf248924a388f3a2264f4e9fcbd9b725aa35f925e1d74e613f8af82b446a8db59dedaa320446475113c0f5d9155ec253ae04c3cb60a84f8c03a78f497aeb2c077e7fff924a57b7daeb9c21133e29eefa5cd))
(br 157
(pk 9 31 0x92d70bee64971543b2d71af92f0c8b84f243fb1c39866a4074972a24afb0c4f6bd2ba1c35e66c329d551ae2fc96ab2dd4607bad420230138e4b998dc77b5d7e11e873192ef96694037e4139b1938c0e7af14a933eb30c2ce7fd9bee26d3b52a7181ec72554d7238f512c4995734a25a54e32787eb3ce4907ed79d06de1964ed0591d4327496497e310ade9dbd059e2bd50a480492e55be5fa524b05a4bb4e62f495cf59272f6235092d5f392593c234737dae5f8fd3af1bf8a5862433f59eb166fdd2a1a853a4ac9093ad3b564ee19483e472f958ef07e247a591bd974b24968c32d6bdc0adea19da8b8f4d73c621e7368b38ad711463d6dade232dbec56a187eb255a4b488aab37a0fc3ef189e2d37d1c27ca9c0ce93be28b3421b81dc521b4c82016bbf81fbfc4cbd9640d968973352dac38e6d1fef566b22c831fdda2734bdcbe52158fd24592d2f616c7808b25ef3ca8c6b375c96256f6746b87fe31af3e4e8d67f6ba4b370ac4e1)
(br 163
(pk 0 0 0x0)
(br 164
(pk 8 32 0x2fcc3733696f61f325eefaccffa5c5386619eb7cec61e4ecbaedcbf139182f9588c95e2de8f56f264946fbea7bf92f25837d6956563b92f23b26a79680c497ad72fc6f05a2effa26a2f15332f98712d642750917595e87abe6fbfbc51664b2f4b4254fd797adf2f65c253349650939ae5936e588e0fca542590925d7cadff354b425f18dc82a7ebdbe39bf9ae076171c2c804931bd139d3acb5ed8ed81d85099dea5e376c4bd86b7b0f7023d5fd64ac3f8b42f64caecceb04b0b2ff431662e26512cacec0b675fddaffbc65e9fdae1b63b12f3d50cb83b3fa3a2e5903ebca11b566663f82df1f7fce3bc74f04386169dd16b0484ae25a77730f49dbe6aac98cd3c11f1411fc0366f6cd73574c0f4b)
(br 178
(pk 9 29 0x73da33f85e6dbf4fc17ebd258dd7a52012fc0325a551ece600a4b5ef59ae38c4c6e9252bb3fe6bbf1acde4863b73acd7630075e24d7eb26ab9ee9ff5fb30a180f97591b9b416acb59fefc9792d24d77b271233c22ff59cda4b3094b6ffdc4b8096668c2730669544b35d17594e8fc73126ad2c1235dd278b3739da0cd2f6cc2bb5261d78248c07de9fc012f74f543892766d3bb2058713a89c53f5889e9509009ce47d6036f8f456270bce29fcd3d7b540f75cb9d6e2d78069db9c45eb5987ce0cf615a647e734d08bac88cecbd9d13f8961f948e72e5f5985e9273ffce75ebf97ae72710f6d3ac2f631ff7ce7714a18f9d045992c0137bf00697961686f75899181cfcfe6f45c10cb3a88c78417bb13f4089febc2df7e705b321da049d3a3de670c270fe5bce12d23fcd0ec5bf6032c7ac7ea5987247f495f1ce5a03bb07fd62fe4c2d92c2ffcb9cec9afc4aaa5ec32fb1eb815d124565ac9becde3181b7cec3b59166ff2e49c3284bfcfc5a59ff8e3d659ea805223ada5025f8049febdace2971afac2de700eec694fcfe236b8d2c9d2c972709e65864ff5)
(pk 8 29 0x7fc6185ab2a1156b3bc7a7f02eabdf008dce6d30fdaaad5ad1663c3b9512f2b726078209bff5a89a1e49336ff485637511eab434b99ddec5d27e37f5033d3278590652d737cd71dffc7f611eac7d65fef8eda113c99b9a548f3f968b227f8a59a91b816bf5980877563bdae20bac7e0886950a8958790f70299a66487621f7bffadf386b80556079815fa4b091fc55874e96c8ce7a2005a77689b5eeb39afcec99ba7787fe7289d8ae4cd1cf321def81a6bffee01de99faf62ceb26b8f459e2ebbce67e374e82d7b7f09e2a1dfb846a38611a694932f4cc1f545253a6b855efff2752cbe97))))))
(br 160
(br 174
(pk 8 30 0x6ff0f0a35ec2709c148fb7655cd1eec739c54c9d98ef7bd672efdb04aacec77a6a045dbc230f8626f1f981d93902f6e5affaf5864de70abc76edcb39fa0e7180385c097d767b725535c25e37130f15b8e187f37b755c02bdedf2cecb7b72ad664d015d9edc954f355ccede2613b0f0b4ea766b8bb6c6709bfe305be68115fc7cf33cf9cbd8166bc70a96e5f26b8797c566c855ff4f891a7e6c3c2bcb1fc9f5530c3f809573416caa9edf387a92708437bf8f47655c149a276138ded9573df66e3761bc7a13c95584b8d2f3af98524e3d35d4b496f1c56126c97d87fa80a0f40a9a7149c0532a594b812ce13f0f49613f39ae3b091597da825e0670fbd0287b25f997ce1f09a84d93d6967f4cbdb7384f34a456e05ccf30750a9abfea796e1c197a49b75691)
(br 143
(pk 9 26 0x15212955ab43d37a2cdabd9fffe0789e0166fdaebc6bd6193326734d7a4b0a96b8bac49aeeb00a86778f4176ae0b1bceebd55c914bbb1649df26cb924f1a675786054d7778de4f4f3a8247bc3c24adca52a6a01249693bc77164dd6a58dde313cd5bd9fc42734bcf838cf885c3cb7f8fa5cd79212ddb89ef1a4b3a8edaf6c3398f5be7613cabed564105d17188edb3f2dc9fbd9fa30f4bde8db95df09d7b751fc23ba59eb47af1ac4ec5b914547fcef897b731c62280a9e40bedc096705c4f5eaea55bf34df371fccabf6c989ec30ff36ac76658370f1bcc35ec1716a2e49c9833208ecfe4e5ec6f520864bed563d12f72f1bca58661938ede39045bbe78e27f8cdf3fd6b5cfb3ee69bee1e2d2690227ab417d64a8b7f387b8c8bf8cb359cef08a0ae61220ad5d21b1938c4f44c16ab7a9df74ba92ab1ecef53cba5a01253788a0659cd16804b371a433bd1355cd77192f9c13a4831eefec0f092eeefa966e1e924aa5da8ca7a4cbe1)
(br 183
(pk 5 19 0x22c0bd9ab4913ac0e3dab205a6ea5f1882f9ce69922dce5aba09151ce5b518ad4b)
(br 157
(pk 7 32 0x138db92cd903b8a4b9259d2182e4094389ead3b01ea82c7a0ecfe3d2ce71b8c9695249fd26cb8f22ea41dbf88eac64e4b55bbc92c92e9e1db45291ef2f37ce325bafc67337cdf5e9d958fecb039ce8492df6d0ef181c423b6cfc167315a3cdab11ef0f0977dae495fe7094ea962d)
(br 101
(pk 8 30 0x4c84c592e4cafbfefb152925dcc5fba7fddc31a7b552338d96451b271266953149fa91e9100587b672cc8c82abe1df8e005b3af3548a4a7345b02a10e6bf25bde02ecd76f7dd1c755d6d33b56e496b38fa32d75a516769266edeccbe0b050479611c965f24d571b8018f1589c0c5b8424b99b0a2e76416377eac5de036bf38ee45c76b13b5852664d7090589c7a0aaff0f0c6962f62d9926497bfe59dd509cf164ebbd4f01b5c6ea584917e1e734bcf84cd34eca447249a379afcef7b87a7c95ff0b69e1d83c927a27936acf7eae2cf9ee9cea3)
(pk 8 29 0xc26bc2a9d39d166bf87a97fe646c8bc95970eec46e78eb702ad94a13cb7259f13276b115bad14233d00c029989d75ff493b36a657bbe017554af562e239a289cfe1dffc0561e73d460b992f97a946ec25eadc7a4cefa5ef608f4ce7c205a12489e0b45d4252baffa7c4925ae2848b3e5d12d787b34ab0b6faa3a582afb11b570542c5fba76987aae4b39cfb5d13c6e17a9692c25163d232b57c6b808bad3233aea34966b8485e71a9611b9cd738fec025d52c0f67e92c2ac3cecffb9c2ce7df3115a229df3b577029d61c6f67e84d134f8767a999cf74bba6248a8062c8113fce40a26150bc3b99094960a9e8055197d5a5a0b047ce4f52ca5cb93401e752d3ee61d9fd171eaeb7da64fcef54692c1697e1e91))))))
(br 165
(br 143
(br 161
(pk 8 28 0x30d868ead3bd9637af661e1c5b91922dc77bd6f1dcf4959f9340f2d81ab4ef76987746b2d1536c4e3091c547a9a4a6dd1019d86f30f1daf62d0b25db40b7f2b48a22bfa6be3ef144ebe2fc0b1224e89dc3b1783369b54c2d4ade2084496c4e95330677986e9fdc80c4cbceceb2ce1521054488ceb8b9456c064f0ec1dadc19261085816e574d26b92a38bfc2a40590843076bab39c89ec38f623ad1964a5b72950aaf65a3916f8a5f9d744e38b4952a6d9e82ab796e4578a6daf9aa2785b9d929a80543043118f57f466664d9677aece30081d333497da734f7ac427a292a547a9afe3497cb6728b8f52ad33bdaab307c10c467f16a6f131)
(br 112
(pk 7 26 0x216b2ccee6d3d4632447c405525588cda52719b963ba6bbc9f2710c90329e0a5d91bde075b9c70ce21f09f08be0f09f7798acfc82a19b62d03118dc9798796b630cfd686276f1a5c0a908ec6252c34b83ead47093ab7f33f13bde5f18a5c5bce17e6a7dcc9f123275aa7993474fb9)
(br 105
(pk 7 26 0x16d1cb4b3adec336c15eb4f8b391d4336f267f3ac2a47513b266ad168ecc3c2c45cb28a9725f31956dd01add2449bb560b6435588d93511d9053a924f116bb719de48bad4f0098b576984a2bee4271cd40f0edd58befe6d005d64cbfc6029b677bac463155916f62fd116dc81c27dd4fcd00a8350d863b8bb997)
(pk 9 32 0xe2cb7e8156229346418c40e2ce53857e7f45c4539114c4ee7688a94fe7ee58764b41169e71c5a7fb38aa06d1bdb69bacbe719678438ecd48a8619edc913bad3e3b151da927a899248c163de91ab08eb4eb521397cd64577115fd2ee7b3368d72ab714a9e5baad44be0b4e89f7b0e28c563c40a525992b0c8a7f702599bce772522a1358c85e2b66e2eb36aec0d2ab701915c60bd67844ad1f788ebe07f1c27005452fb08f6b736aec2f8ab529f1988b15445f1c71b91dbef0d62aa45a35fe90fb34aebc06e64900b2551d9aac4fba3706f2f9351f89c7c155ce29fc6f677b0c164ed680ffab55041a7d5a6d3fb9c6271ceebd88c8ad559a331db1acd01a6f8d629715bc5aeacd7b5557388d4564956ad49c99568cd488e0a5d9a519bdefd1ec6f09e493a0b56af6086be7fc255967aa0bc1949fcec07037edf92a1ab2c18d76366f7b0afc0e589884ea40a39a6a4345eb0279aef1de488ca501))))
(br 139
(br 164
(pk 7 28 0x7feb0fc5ad792be3ef147a6111efe2c3d379b6b23fcccb778c0b3ae2cfe759e9cb58a1ac8450bc2a3be0fc42a1ad80fa7a214eb26e8c897b0e079672c5fc8cbf3722e3b6454cc4225e02a39fcd42a2437ce7ac04ef2b44624b70fc4bf0d56004569e53ce78916358336cfee25b55a9ed71845ae7dc7f5f)
(br 171
(pk 8 22 0x15a4550cd544a9e5d9a9f7b77b5116d1c13960cbc16c32c478f9157fd6065896887819438191250c8a2f3acb73416f3ca86191f5ef8e31179c7e7658a687e17b2d3eba6308476d1cdca2ba77afd9168ca2760b61dbc9a6300b508dce0580d04c3701891de3f5bd3ec36b823903aab0ec371143a4d026d1b08dc84465b11cde2ffddfcd4e3b2c173a67e29515bc2aab110963ebd658914e39637e1f9aa662574b175f10179f969622d3b6610bcf6e6144de3e591445eb6aa71c24e2997825d64561210b3e87998300e6622d0cef093ec9fc43af59)
(br 101
(pk 8 26 0x15589c58b253651c8b6303231a91651713cb46b4536c023b6167595bcc63b6232de2abd94804d71b9e9163d8f38cd01555937b26d30b31762121d83a2610d677aeab45ab2136f13c76d242c5ec7ab784c99f11fc616cc6760b50e6635d3ca2ba01ab2b4b6634aaadaf046c676035918d6e2281a3a9e2956697b0a812cec9da2d858d9b118c16769b24502afd2556f1a9e2cd8a7fac064ce138af181494469ae28f6bced0aa7d7652a6cc580dae37e71aeabf7)
(pk 9 33 0x1c7150157e06992522976e7b70e38aac5ab767aeaab202add9197e4afaa08e3c098c20f5e2ec157eb717fea53ce547e3055fcc27fdf0291317eaad3497de30a914ffd63ddcfea0156c8173ac89f3445a1e6ed316424be22d6ac47a81378c6e7f6f88404bb863ac84be25552f34a2dfa4a08628d132055a4513da6376b07ed707744d9291d79f96c518ed94b0e8b8b40f4f9fc7aba2f859a392249bc168216aed464f04e18c23c7298b4d06b12dc76b3ce45854a6cc6ff3808c38080e26ac738b663c5a7c25171d8f5240eab6fb5c02d679d869a8f5d4095bee591bc1aa32d9b267ec6719492a8a482d3a1789e6bb0e121552b5d63b0fc5a920b3662cbe290a84dd08ab27a73d89cefedf09ed62ca6a8bd576d5011ae6ec3471d7243bbb2c564a493864dd32483afcfe34f22b134c15eb59032d18fe9a925b6fe7e75e19d73e53ce2cbac04110cf43d56b0e89347abaa2c309ab049b88fbc46b92d723cb))))
(br 105
(pk 6 23 0x238b21610c5eaaf1a5f0c0bbd8dafe00aa351619dae974b23f3c7c22ce7e2c83e63ad1b4f5c3064a24a690ff2c3b9bbee421a785524a4d5429f)
(br 95
(pk 6 19 0x4d5ef9c051e00f8c8b273b5b4cbc36ce01fbf1397f8695558088b52d1e5a4ce8f4475fa26bb1bc45bd94a4b5ed61089d96c2ef5ddf0bcd53ea1)
(br 112
(pk 3 3 0x30f2ce4521f)
(br 77
(pk 7 17 0x803af61976e769eddaa1f23dff59c7c731459c2017700586478b38bf9c57e5961004d97f167c703eeff5993929e452f8b574e64580a2e2a2ceaa4ce58d4590f8b2ef68daf65adcf709e76639f)
(br 137
(pk 6 22 0x238042316a689f9c47359732d3b860f916bd91676079dead65a8b0c9c1f73af6f1e7ee29ad7aeac4dae42d4d1500267fce277b97d5692062b4f)
(br 203
(pk 0 0 0x0)
(br 121
(pk 9 34 0x610c2b334a6e5bb545644bdb3bbb6bd9879f87daab2d2e217baea2e16cabccbc8a50ca871154977bb62c830fe022aa2cd122d334eab52e77914ebf1d96f75db34d53c155bdb90e7594d7ba89a4945a0f8f53b9646427b814b897a745ef2debaa9275d685547a7f5d512507d1ceb2c81f61b96b13b21915c732c6150cafc4786f71bdcae9aaeced19c70072ee6ccfea11e9d80d96005e3a555abd9c51ed7650ef6dfa523b72cb61126d292d51dacb4732c4ad9a4c1b4facc2cb411a576eda25e740f8edce6330ab5ef2ee4c22971d44943f473bd77c6699fcef2fc0796bb2617f3bd351eb236d982ceb2e4697fd554f1ffc63d30a3cb2d671f5e39c59a1cb07c47975b8b271c9521a26457b804450361ae9ff2c59c430ec3e88be31b43e36816746dd31ff5f3216400df9ee1ff5c2d5574c3af36d3556922cc8627926779c777)
(pk 8 27 0x411e2e7e9bcec38a35892865f5cf97d845fe730fb87b2ed44525c8b8de2de7592f9c7c60b79c6f3588d74ed1c452c987a666355a7c4ea1d78471de5bf81e2313d1d2a7682ccfe2e92ab78a5f7bd332daec8b535ee0198d6493776bcf149cd665cf996feb70b380f6a2d5d702b2b797cebf14bbe384756a5d6788979c51eb5ebdac4953af1843d76d7ca9a80d86d7f8c764ad3018b2891d7ec98d6b23ba2b2d422caf803ee1f))))))))))
(br 180
(br 105
(pk 8 30 0xec9f2f8a916fe4a1da294320ced2ee5ea1adeab13d7eeb5138e8b8197cb4c3ca442bd12ff6ba4d212446f78acfc4627e6c5c7610d17bab4162fd5987f994b70f2fd085fba8e3ee7d6c9f4b97cff4f07ee1e8bade5f4cd16976150c42bd3f8057eeb292395925b87e182aa5c7856ea22c8ee1e5b1691f86fea798d754457be4d45b6414b52663f75afcacfb7f10947cc6d8556f5460738e61e6baebed7c4d99d3d843ecb5ee3b3f959ae8e18ccdf34f91dd65b35d849e043e74f658ec468bdf3ccd793d566ce18533e29476318c425b8f31)
(br 110
(pk 9 32 0x2308ef77a52a1bc51e87ee1ecb11e64fe451ba54465b45cf34acf88f7b26684d908e2a9fc30393bbe97739385a119382e6ff997c278b27c042d9709d1cdf738f53fc3c01073b087cca5dbe00b263d1d88dc3d1d4f2f8845f515ec7a9f53cc45e08ca37e27b0a2daa3d1df99fd2ee1f258e1ec99fd76cb01cec6db0d33274eef8f4e70b39d7c5fc387e61e9e5e96a7dd41d9fc6b3f325f38e2d9b2777027fc309f7d161d91cc49f6308c4fc3cbb210864b0db172e752b1b23d509157b7465c08d9378d2fe9988a470108e2a625ef7c456f94f985601a24ed8850a3a9e9f73b0fd6ec97b2a2f485562781d767f73af9bef3752fc02d42c5c09179c23410bc03963781c7522df9aa668b3978c4d94c9aaf8a4d67c5679cb98c0b8c51cecdf08d1cd43f08f9d42213af0f6b3cdc3c2f908d5874ed98ec8b2b546387b488517546c3a9e2b5fa381f262f9aa443b0ec9fc09337f1e8b323c32291f899f9ad96659938a34ba55447a27e5cd)
(br 100
(br 143
(pk 7 35 0x1669313a55cf35aba334fa37bd516f1c63b978844f55b0e235fb87818c7439a1cfee5e8b0bc42e1f76476c5b93a278a33d5f3ee5c56a2d7c2a23bd2742b8613cd775589ce8b22cc4ec4d4528e1bd476d623b70fa5846d5e9e78e4aaf9689f73addaa35ec4942f6181afa1e9f3315055fcf1cec152d0ec3b17ca8d5e6b5514f538a9ac2e71d809ce3fca933a79182a9f1dd2cb31ddfb5a4b)
(br 157
(pk 6 23 0x1b412e4b24bf146f702e5ebb29f337b925a2f3b0e2b239878b4d74e89d4b1167ca5f0f27e84b35f)
(pk 9 23 0x6c8ad9af4d70def592c4caed2f365026c322324d915db4966e1f4b2ccd7143c3e9659aedc8a50d8794b43cc32d2387fab469a27496bafe6d510d3f0b49970f49652d25959bd8627d5517b4b213878e3927660270f4bfb84f35a451419bf42f4a9ef324770f1f6a5a39ea4b364fb00af8d69154616802be114d961fdada4bb3478be1e9384e6f6327c95514968f22b8791d58d99713202c2779ae47d98f4be718df9c692f88c622726656c324b970079cf14547d804466f0ded92478116676bd27e251535eec4739d7f5e4acfa9717965582f230eddf6e13f3bbb0ecd9e71ba8442bdbf354d557b28f496ba8a319693b2a5b39db236404e76bf87933a79ced1a66fecc0aac4d7e739e4b5f1ce7a5f509b2c3c73ebc6260431bb22f3e5b01948815d54faeeadc3dabc584e73809ad9db922fb72fa3e3e9da2ecf1e7cf401953b5423567d7673e95566066ac37ebca5eaea797cbb3b5b26bc62d200fb976d71aabad5c1758acdc3f9dee972d8ae4bf509cd7f0f47264d96d12b8718e9a0aa96a797cc66cc58b7fd35c8b4798dfa5bc9652cddde25c636661e276ae3b2d9620259fd8ac5b6d0b51d3ef73b70b5)))
(pk 9 28 0xfe451085e715af3b4ee5b9ea1da7a2865aeda529d6bf2ceebb3be70f1190094b5e774a0140271f7ef4cb3f8f4a56249b87a75d74388c9b52a775bcc33d32e5c99d3c45715af5e9cfc3dabe60f79c9be665d2ceefd77986e1e61829ae7c3ade966d76aa3dcee30d74eba8d3e6772932e3cef38eb1c252ceae75ea3dfac29f3bd3e8fce1f742547b96c394b5c6bcfbf4e34eaf43f6113ae9887a2edae087e6d7915aa13c0b34472b251387e8f5d5ed7c159d4953d22adea7886965f293bb9c6b98b0af41c79acdae35cc5aa77b500fc3c754be59dc626a99b46e7292fd085277df0fd66a797d4231589adf9969d6c9aa56af5564d7f118578611f396c05ed89e6a73dd30e3c2fb57732de6623bc9be6e31a91f08df999fdc3cf3c30c5c3cacfb15e5846c66ab69f6019730e3cd4a5ead5e884163d31804b68b6fa3f9c6af9b87bb82877189fcacb627aad5188ded987e64de7356b92e0e25554bc4650e6b8958f53c42c22791cd7e5ec397dc3dd64b))))
(br 110
(br 190
(br 102
(pk 9 29 0x34cd3c642c9a98cc961538f19b2d3e63292cd424be2098241dd94b9c92daab19774edecc59a7f7e4f91d9966c66333190227a893f65a8860cedc8decc66246fcde34858b37b21f6aa5f97f669f6aa413166f4813d34107f997987c7b2e53ea2977398cb197c4f31940846e04c73b0b2411d855ce4083f19febdb05df994946350fd9bdb65e1082b35ec817f05b4cd2cbd5264d574d2a6d7ea4b2330642ae2f335505c3e1bd3f6ab1917ba776c2607edc1b75e3ab5e0fdf9abcfedcf146bc3d99a67b31f4c09678c823df5eb4884b3f63ea2bdb3cc5a6b3f96c162b35c220ea98c8d22cccb9cdfb3e79b3831aa2826f406c65811a42a925fdb9be364d37ba673c13a60b07d7e17926691bff4bf59904c09696997cb66059785ed8c0bdb2deadd8f35f205aa1507f81c99660c5ac66df38ecb1f9320e74f554a9b4b637b2a8b28fa21037b282f30550321f97fc4d29705dedb19616ace892d7e497aa9abe673d3f11dab339335675c43020b9bd7fed87ee61aa4b3f7cc879d6332cd7baa88f32a2e74f83e33b737acd2a5ec7d2ce642407e3379a55964751df230be6b51739d5e3c660c6959d3b73f7edcfd452cf543cc8c926d295097301)
(br 90
(pk 8 25 0x9f5edbcf27dd3204fc73f65d6295593b9a41ef2d48b6427b6fd69a54b38dc17ce0583eea1393e8c72cfd7ff313ee583e61ff48cfccee69cedc0f8a6fc56e7d9c593f74cd2d41a79cec562761d3abf2ff2252e38df466464ea3d80dc74cd98df3d9b2454cbcd91352ce4e8848105e1d96023f83e77159ab54232d23971e4b0f6e71f9fa0fdab7cfec313c8a970f7966c8e5c73aa7cb1fcc4892cd237095bda976dae73faf4627727e13cc6e771c4fefc9f74c379a637e4e89d4378587ebe1af8ccee06e7e44d338e6af1d7a2f1a514f312d53f72c3f5db)
(br 96
(pk 9 29 0x2643587c5f0b6ab2bd2ed876878d58c01372372f7f469a09af43db2395dbdeb5e31618844e9f4b98cbee71ba7d392f5b237914bb6f6e2ca7e1dba9a7be02c9fb9f931be4b1ac99592f4adce97393a887ef8dcd36c8eec398136c9621e9f925b8dd8d3412f722467764969fbb53f02673d336bd766d0ed0f4cb8e1c70f963a9121d8161f205567f5988586232da7c3b03ffa56e72f88ae438ee456e74cd7bdf1ace4d0e7687849ce73b4dbe277269b5f7ad939e73db2c8accd33129cb143198a5b2ea07d66df604d3598acdfe714af9a83ec63510f0fbf4e77518ecd913027792e4309ffe83e24f22e6058e743f7d9677267323aebcdf0f8e7b5eb113b2333310b1f150f189b37a558839392c4c859be1f24c1798883258833ea12cb339ed7fec866bc25be92d219cd91e04999f010878d9e726556df16a7cee316b1048ceced0c497267ce359d9cb0cbf430acd63117e2cea0fd2f0c4b5e2ac8ed39da83ed564b10449259b9cf4fb2ca42d49b9873ce37a75321783e1d9ad0f4b8dced265cdc726673739c75eca4da73a1eab4fa74d91b93bd9)
(pk 8 26 0x95739d48ef361fe9ec8b278bcec8c96f35eb5e3b07d5635996afe80979339e2a61ddb1989517d648f19b5892c12cdc37b18b159cb0f586477398650cdbe7230fffbe289959496be2f92e3b0a8b456ff562397dcec73e81e8275999bcc42c9946009973ed5e1daa0fb9d6701f7693ee581f312389121a4b0e57c9364c37bb6331d4b7332afcc59cb11a770e3cff462372389017c669923926cbd7b02319c8f4621536c10c8e519d36ab9cddb3cce7319f121b26471b9671a469fd010924b390a3592dc27315e84cfa4cb18c73b874fb9e9db8d6316594b7c2f24ced1b899effe8bf3a359932c3d5ff147f2fb186f1dbaf1505edf798903dbe09c266f2f8ed18bfb49e73e7b24b031636a6aae4e7754b83eb24cb2dac6acb1ed4b7c466b2df497e63709bb))))
(br 66
(pk 9 33 0x3e391cce412c2c6bdc3f9d425f00a86bd0fd325def825b0e8e0f9bc07eeede2383e0f397f8c7318dc9085b2e1d5bee446811e6e637364db1dbc75672f05c46b2f36c4bd7b18e3b87e90cd91a6cdc3d32a1286f42a096d611d7672d979977be02db2f39d0ef97932c6312739d6cf30b3f3b87a9ec31e82583e6fb58b39881f318434b88d645f07fcf34c391c9e738df473b4b821a9e0ef9d875bc473d24b9545c174b9cf4f039bc475f619b623a748136dce0b89eb39cc123f04f11adb26f34b9a4765f594de04327ce6f39c18e8e07378878116819599644e6d82cdf5d9cc76590a932d22d36cdf0b0f87e45d581f2c726ea07c9fa05340f2b054469a40a649b8709c3e9778cd607dc8f4594d359670a958312b6f8913c0f8de76364e4d6150fd2aa13cc42249792c2e660543e72f36181f5f53ca7b0dad3303ef30b004f53415971b24e07de7566591c0a971ebcef60588e8793c36efa879c12b363265cce2d54596c7a5eaccd20772f2ddc79cc3919e756c34d4ca5e4bf145b399f)
(br 96
(pk 8 26 0x116133adf27e92cbd96bc61564cc640a2e231d47b3379cb24974f1e8de13af62d226b2fb761094eb26f183eb69f01f014f9cdcf3b82a62fb7613d927e16f7cd6c321e6d3b9d564311292cac53ff65161bf10dcbc92f3fc99aa98802256ceeb79258a916b20fa71d2e59b197b2707d3ef32fb9268574c1583f56998d907dd4e53e766aa590a96c0a6b39ade270e64b39eb29d611d97c4e3d58ba81f65c7224728a2cb55cb0e75508cbef72ce61db8ed924b2c849c9628dcbc6e13b65cb0cd644d966297b1cb724b7729f4273cc83d5909229766218cccc6730f8d67bc5bce277e8465f1984c59cfcc2cbd1c7e70ef7d4f6589c43c146e73496752cd93f31cc4841054cb670bc7b644e63d359dd62027e9c779e124b6347)
(br 102
(pk 8 21 0x71387b4bdb3dbaf64e3b35a5c2b593f404e388c83f66210b1c731c92dd427e1e30f1d56f9c7527a7e330ace53ee713d846f05a5c76d3303f6e0083ebe2ce581607d64d556c197aa324b75204c3bd579c6aa5b0b6d88e6f11cb64f0f664b64d16756a855c7165ede596638e27a1e25ef6d2a270a83ea79c5648c0aa2dda709aabf7edeecb32c8d7c424478b4ff985f738c730e8f19a66454cb2c3f69bdb6a83c73daad2c3b81302cb092dc34e4deddda7cbd99710324fc3791daa82d6c0f355090f87ee669b7c3f34dca8525967e6c3248cd)
(pk 8 25 0x16bb2dbf4243ee7698b73e82321f645aa9918e8e6043af3b0c24b22b35a653fc3c18f3bccd2a8c2f094b83e1f925e44d971c4fa998cd76c12d3798dc021fe588cc3e71cc0976c1ccb07d648e62319d8c6f78bce386271f08dc59e27707bf14d60ccdf99bc76bdc46e022fb2c3bdf5b933152f65415b95ea54da179d48ee1ec33f5652e2459158b643de38e3ca8ecbe7385b7c998903dc97b7639178566e73cd92c0fa9e5f4d31b2ead3e4963b45c6f189c8d68e078f4b23f64b0b1acdc95f78058f6032af1daf2dd8487aec7537df094ff99e383edf31cc976754b8841beaa12c205b8e5881f21b910fab0dbc39aaad8083b00fee58e58db3666591c9e73)))))
(br 124
(pk 7 25 0xae54bcbeab6580b74468f1ec05fd1de71b99ae38d0f035d71cfe6d35cb68f31b46ab1188476c3df0148e230f87b397a62968ce643d2e4505aacbe4747df88259988a6ffde7db2cef1585f3e7ebded46a154b83f845fa1)
(br 103
(pk 8 26 0x116f3973696d44214b909b9a2c9d2fccc4bf6a27db27be18e1204c6e4f3229b28b4cd6f13cbe973b0db510b58dc89e2178d1e4611cc6e879ccdcadebd5d2d83e0b511dbf4da23c5c2aa14bb0cc3df59144c57516f7478878deab88d841f45c05bf312ea67661183efb92c05e78a7f4215d07fc6d197ee6e401768e3cba84d9308a203cf68f7c58ccdeea136586bf430c60139b93683e6c89eea1f6e7cd866aad139cf839f718afdbe8f2f9beea5955d19a7d1afc66cdc4dfc227ae996bb39858abb64cb9f157157015bcea5923a2e8b6aea23b2f82d844f5df3175463c4f365e6e2736bd3f0c4d95d27e25b3f7831bb6f89ebf36505673cc0fa2c172e23ab)
(pk 8 33 0x8b8561f10a667f5d1dafc5898af7ef6bcb2c98ecd7297959e31534a2e3d968e7967bd96d308dae07b3b7598f1855bf6d8d75f86635e62ed7222cc5a8b36f0ad86b702f18b965f135e73dccb815b5e154e3ee29f482c26a3b45ced2dfd0bb78f9b6b372635597e82c2055d35cd4b718c962fcc51c2cdfd09762da56ae9f5163db0aebf41996ea23b559ffcc5f958f731702695d9b68b6bde692dc97f2e475d478e6e3ec658495977a5da5c8eab4503b6addb1d9fd3345a826bda4b7db6416e4be0f89e59508b386ea5f98c4f4ba8431ab9f30ceb4b0ea71c7538e822155df8b2626d65a96f3df))))))))))
(br 102
(br 143
(br 140
(pk 8 28 0x7a8569f92171210cde5db291d9ecacda6023d7dd6c9bd605ca354602e0129f7409b604fb948ed87ab873253a4776528b8f4b73a81acbc612c197a97a2cdb618ec4600b90f93587ec7b9bc1bc2ec3426bdbc74d59aa32cf76524fc766d8488fa4c24f13bee4fca41f2fb0c76409b627bedea5ba2316fca292d35226165505c911554765b5978c745902d5cdb4e9448d35f627c4c5f15a6ac9841e27e0fa8a7d760e4d2f473ee3d2ddaf27f8c9362c6bf4c6f3db83ca5e911d896497b44c6492ef4629abdb36e9455d6e513bbb3b89f94925ebf09f66329b133bc863dcb7d0e5f611da49ca966db5e06544043bb52f6103d26f51648fa951a2d45d20c1db35ce946ed78181e3b61391f8b389fbcd37dbdee7034860bba48ca29a8983dd)
(pk 9 23 0x6fa5c4e1bf9d1cf53dd4404e73d0e4ae5c94c98a35b9480224399d67817fb1af9d270de2de7789eeb7aec9d4bebf0182bd62ba23fcb9c66929f63b128f242ef89c94849ac9c200a4b731ca687f1304806773ea3749a4661ab46753fea1535ccaa566e3f30f476193fa7dabcd52c249103f9a179249c223b98b492eeaf6592781c3b057dd249bce2d0954939aec316e3b4701b98473d1daea68968ac87fba254725ced262c12bfff09c2702e7a028b39ae85bfbb3c00fbbc6235d621908b72b0047baa52d741cd0e4f2e993926f8b4553bf60b7dd35224903aebac1e5d1280ffcbd5ecd4027378d163d16e5675496df03dc4ec2f62ddffd40f247dd75f60716ea407ff357bf09747692ceabd8040ef19cc4f16b7c487a2d6fa2c5bdd158ec4f7de18b3fb739f7365c9a3794bc2eeb27ebb39b5476c2971181e1fe9))
(br 133
(br 140
(pk 7 16 0xaf2fd47748c2392495b4591307fd87f019716c477a00bb976f7c251077380149a2ba179757c2b4de73def6092317c9dc82f69b9e42039abdd632f564d66d305c0237ac916125f75)
(pk 9 28 0x16c5aa1e76ae4bb9a2c7ab79022310a6b0cb26780147751be6ebf6a80867adf9fc9c1714615b19eecbd547f71df6d79f7351c7f23edf2d9ddaf31e109c1c8bba8842b2f4dde3a2c5196c16c36bc177d88476753f91847ce00b546388dbee73d42e59cd039bf84e345d4b7bbedc82a377382ea5bdce585a88f8842ae73931dd0175fb95979c7004c72d8a3038e51c73f615efaded5cd55f774474bcd3eda82ac615b3cbd9fce38accf350ab2c76c323002e5d44c90a247df68e0b3fb9c1761459d467cbc916965749e16c0b4773ee887009c6d596e79aefd00dd86faa8b42623f103afce3e3357551dd248cb7f59cceb9a2efd82c023b39877c448811dfc638e896e3ea0fa44b3bb0f2b04f7d8555190217dd1bcb2f72e9656c7a2dc92ae775bc124776a65fc5ba69679c421265198d96123b5d04fd924c6fe10fb8f57598c4a96770bc16cb3ac8cac596a7a947ecfb5fc2e42375578cf2f91f00af621546270c79708d222a3bae621c0b7517c2e5d2d6f846019a35286ef3817f7e9))
(br 127
(pk 9 27 0x7a97daf7fadec20b26d99ffe77d9865c9df725deee77fcf7f561bd8ff2784f4abf9d63ff5ec2af2ccffc4d78afe05ee7fa1250db7abb1a57a47ce6eb57a5deee27bffd6e146fb11b5524cb730ffee23b5eac9d63fe55be5989f589e3be7d097ce7ac9c53b4af34acc3f27f543197a0bf575aa76b5e0d7a49df285cfff3f4ff75a4cd7f4b888f9cd6e3ff823b3fe54209cbe4bdd8545fe6b3189e2d5ea55be1dffc3be27fc76618f05c56df4abed7ab28e5f8b2f1e3c7a529f05dd647306ecd2d50b63b7fbad828982e822dc931f66bd164f1f057b2a3fc049a73ffdd3be209678918b724ebd154fe3d6fb8a5459ffa5cb3acfe29579b47a8b8a6cc71ffedf3af55127ac0495dc493ff673e7696459771cf2404eb7bdd2af3ad677615e3bacadc764d6017bf08b35bfb91e05f592b9f21976014e87eb31bd2e5d4bc92ecd03ca3218bb1fef82d43fcd158ff3812b0aa7cfedf3b15eee3fc5f95e26b1affe357feb22d8461750b4394658c82181e9b82e90ff2aee92b2dbec9aaf2440f6fbffee1f)
(pk 9 29 0x1d2718d60adda6b1382cef75075d658ebfa658bc07ad9aa3f2387ad713e7ad4a13b1aa842baf1c509e27f87fe24d0ae7d869733c0221120f8560faf655f040f98627a44bb6bc6ea6a94719f7704815933ee460b6a7c76d561de80f8765782079acee9717b82e47a71dc54227895a9d48e5a59143eac31cbd364a54760ad12cf588f842bf18ed38e634d13d86a20b610e380faae8ed923b0ed4759ff8bdfff9c52a21ac567f9249079645334c3ffeb3ad6e35c2ab2a739ae6f961fe5c0787dd4138f7dc2a27bed247f2ec3f2e13f3bfe7fc8c92e735c029d47d2ae27bde6926ef498608f0c76658dc777a61bfc974856a2f70f81ff18c3d9f8ed348070d8524d7dec87bdfff1fdd449d2039ae5b509b96ebd772e96cc631e16aa0b9fca5f62b138877394443acdaa1383738afac37a59ae752c8edc80596ae98e751722e7b91fbd477482da37096f183ededcf272f62a3915530f054488e27958439fe961bf3827554f7c37fcc33913cc307a96923ad1d7692278545afb062b970ae84d796eff802829a7a0e65d2575c7b30ace443b0c7a8f11dc703a3334bded70560084d1975d9346b6239182c71c1e16c05879eaa43effdf))))
(br 174
(br 90
(br 143
(pk 7 18 0x1cf2ba1c4ee73d0aec477f1c976a5ed0c5f37293a91dbe2edb10c0baeb0ce7c43207d42d504ccf3aaf481c384ec3aeb8eae4a83cba910ac3fd2305ce719042f03a767d97fe496cfd7a2b73a8607716fb2d137cffe51213b9e4849b7af615a292c245aa1b7cfeba0bb9)
(pk 9 40 0xffdfa26b9fc4090ed31ee881d886b78b476cb767e066b8540ffdfa20207598361535ce77f6def65ed7c65927a5176ac47f95015720f9aefff79be2d07c8e5ba559f82e5f3fa2e246fd1ffb0430f02fceff93bc70bd62129545fa4a2d474bfea41f5eadefb3f84cf95e5e8b5d4cfdef393feed329e95e0739f9e0f4dd225b8e419956c73967fc3e49470def4296fb0caf5f97c24ddd427103ce374e9fc256f07df60b8b4d67c73decac285aff95fc4409d10dfd4d3fa1bb9cac29013b40ebf0bc57fbc0dd1710971c14b7daf73d7e7a1796e6990bef28589ee57dafcb7ce2907030def5e397c24ed4abf4d5c4e63c73a8a2ea1e533c5bfb3fe420ba544e657f9c51d3e8bf7a33fa4f7b50ab057f740fbdf427396c38d5e5b06ee87b2449e75985e5f852eb0f2ea91fe5a42ca9cfc1749cefd749a9482d82f7a890e39d5e35492db9c0583ff1a91cac7fb2c2a0dba77e6413f497a120b84e8e7592ba5e85a640672e7578b73fa49ae57c28b60f9c84324aca213eaee73a4b45672b13a7c73a7f4be391274ddbd801691582e6baccbfd303e7a4cc2aeb9f064b))
(br 72
(br 140
(pk 8 26 0x69f79c6778bfcaef6aa690bdeac54a92d59943d39f3b36446562a08bdcb1e5dc4d960623f2e98e37ad2c6af592c92ce5ae04f9beddd29289b22411bacdfacb698872daac2e0a1c9fdd1bc0f6453a62e982efd55bd4b78c92a1f01f2726d589fca179db0afd1587a09169090abfe64997248be7a62193b0c561701f27d5cf1ffc687f3e7310d87492f89ef6653fe27ab4960bb10d25879ceca6aa657152bfe38abe0f96fbda44cae725fcf2c9a5285fb0be9525a48acaf7fd3ecb0b68bec936a42b9cc3d6f0bd86951597a1f65bf42dffbee642aab28be4eb6094ea48de7f13bf52af372493b4af7d89d3295357fdfa731e02a1)
(br 160
(pk 8 26 0x1cbc7b87244dbf530edf3fd946e213d55949cd7de751b61b09d9fea092b44c043d55567b1b744d09b5f764261f12826ad76bdb7cec90a0d89dbefe02428db802972a85bef1c2456414672180d80c4fe7a1c197b0e90c10d628992271ee86e92d4b10b3f941f6b9ce84cd74a97b372f68278dfcb75d0b81f0aca556b32f4fa90d1f519eaa1edc7c013b25bbdebaef049bef3376bcb724577f47f7bdc62af5e75168430178ebd20946401c3a85bec434932bfd62fd02a9b8acb703d74e3c649d36c564a427131ae7f0fbf46dd59c6bd96e48aecd01bca4ec28de77904d41f03f4c2130c57e62724d7a009ae2b2d32892f8d33bf99c74ab2d136325f5ddd2960bc2528058794b3ccadbeea3280b4396e5797cd74a9d79d42092fb7def73a7d509afff07)
(br 180
(pk 8 25 0x2b167eb9410d4b3abf6ace34d6458ca74ef0dc10cca1b7daad3e5bbf492d28a3977cc3ce77537dfe28b9a59564e296ea56ffa841c5d81d588fdfa097ef56a0915f98bf3709657fd3269599c6bd315451c7fd4b0ce3cdb25038c52b11ef65edc85e79deb5e10ea4d0f3e1edbcdc930f6c4dfa5909b7cfe06fd251eca9e69a255fef937f53e0624d452af043a7cdb4de77d9da10af66d9e828e6b6ea22551739397a3d55bf8935eb3f3aa7cd5636f27cf5517227287adf0f4eafd3fcc3ce5a5af352381a971e1d54bd34e74884a8e530f0a9fe5b09dabef57196148e3d4d55a7c9f272578e953512f9ffc9afd4a8ad45ff9901)
(pk 9 26 0x1f67f8028eff8737eaf12d580f1e9580200892db5ec532bfe4e1bc7a6dc780212c64ed73cc52505538a3fc9ce377a54ca11df7952a7fa9692c04cb9132a3e9f5cc2f77ce692c0494caeaa5b5c991328e27ff9c8cae688abc38a396fdf692d5e7fe54178de5b36de6ffbf81e05fffdec57dfbc758edf4960d86eff940f3d1131b67a35fbfcf9437fd0df441ee5ff8feb644c8507d5f874a81fc0a080a3ffc79cdcea28265073ec3ef57984ccffc56a24a3713a54ff244154f66ed66bf7e9ae51f5314ee07a3adc57fbc850bae94b398be37002fedf61fec1b13e532d13cee8af23bcc174d138ac9161cdb47c3d78d9fa86b7a3c07759661e55abca21f35c2a214be6be5273fbc76f81f475083d0199ff8329eafffc1751215f6af50a96df3a8afde2df94941710e5bcb46e8b8e3ba151589d4b79b7dc86ea2f793e26542105ee596377fcbe7dd596e488543ecfdbfe1f4aa967bf7d7b3edfcf79b49c1709e69470cbd6fa64ac8513aeb978fe94917fd1d42ff9d))))
(br 96
(br 99
(pk 7 20 0x129638dbf8e52ba57e5030cbff0161ef8ef5b9bf259258b45e38ef1f89245adfbd55d8e4e976ae408de5b0db19c28f6990127e35ba5b9e3bbc370dfd549ce0897df07cc3c0dc42a2b2bc2f2fb0dfe239954c79efa1)
(pk 9 36 0x248215ee4882652c73722e27eedc9df32ebc04b70a9255e00ffc5b42e0944ffb7893cefd92c249083ee4732e0d89742726153ec32bcd1bf81bd5c4115b9bfe24eeddd08fc09f114812df016507c1b13b8b05295eb792e15d5c7f8ef7bc27bb774cb737fc0947c02ff3a12b9e023aa0b4cb77fe3e8cb44e7c13992b896871897389c827bf7c4b245a9f8d5ce57836e79cf239449f2bfe47cb7713d0eede51ec90bccbbe1bbfccb966ffe96e0bf8995879241395874e8b5d4a21f7fde60e5f11e84ca36e1b39bdec8827fe01f22ff17a0fe6a5e7b7609048f83cbd00a5517ea3e93f7a99495ec995b723e215285eb79b6ec5da5f1c3d259f2ed956e15194f5866d5bc42155ee1ccab637ef6ff0dbe5496fd0750c92f84224929fff9fcaf39bc63fd44af4f9befe7373959ff15968ca06b37e9dea15ee489cbecb16e08f6c1d25cd28457c576ac470529615ff3ffbf24e710b2b8924f6697c1f78cab2d5d487320e732a5c46e9f2f425026069f4a8fab79c43b4331de94eed83cfe4fcaf71ca075bce69f3d128bdab84374c1fd23effcbea18f))
(br 113
(pk 0 0 0x0)
(br 198
(pk 8 37 0xcc94be95f6c56a28fa84d8765bcc1c529215e918f1cbfde62883ffc1703fd2db8d790d66ef352d9edd4bcd21aef3073fc2484b4a8bd2559bbfa40cd477c963be7d52f3db80f4b6fa65a557dba3fd4a59d3665252dae994860b96cd50bef007f516b0e9b95ff47a97819ae444e83a89edc086bbfef34ca8d582e738201d4b779fefb73dba437aa8bfe99644b6e05826bfa898bd35d25a646df281942acddef323ffe90c489ec0cd4d27b72d946197063f4c7fdae12f37db8194a3d135141195dee3105cc3bdefca72f370228cb60ba4b4c0e8f9a6c1492dbde71e3247)
(br 78
(br 171
(pk 8 29 0x275464a3e92610bed0a0e6fb8f8b5826214cf92171d924bf8f6650caea9649477c2a80d9bca97b8c945c65db15a6f79ae7bd2af3e22135193fa4104e2192fb3fa550ad55525855e62d1d97bf9c657fb7ee87dd2f01315a6e2b7a7c4ee52d35dfa3bca8a7cc92cad4bc119fa7c4389dce945a154a92aff5bd82bb1e2ebfd9fa553efd3a855e692dcc0a68e50147bec2afd713fb05ef03a96af)
(br 99
(pk 8 24 0xf808a7a57438fded339cd4b9da4ab7af685135497f0404521fca27405874f82d49cf82fb0872712377283e5a4c92bdebd35dfa17004ec932b692c0f78202bd3f98a7f96f2a00b6dd8237520aa7f3c7c0171b4f29461dae7a5d7a2735f2a4b9260f1145cf9524d77e8bfff3fd2ee2950700273ca510083bf476fbc527652a2b3078996f49592c9593e614bff94e6071d9714ac789f0f92ad69634a4bdf)
(pk 9 33 0x9544b6c17eac4c13fe54246e52df1ab8c7f87cabf7bfe38a495a6af4956671bfe856f94cc88feede5296e6d308f7389c931d91db15c95209c8f4aab51ca92c56f1a7c2a6bba429ca92c4eb14af39c5a9089c174baad2191edcf35c56f1a7c2a9d2bdd292f0eff995267a5e87c951fe7f5ecc91f72dbcc15f3fe24c12d24d2c1b9484ba47647b35dc7bb69f52cfe8fa5f39bc62d15ba9ce71f5e9fccaea32f2c7d125d7a4242a13bfc7677c04f796d3f1ae010de15ff65b8995ff30f4bbecff2bd7a9f61854cb6f4fae769c7bc6272f8b456fd32ef86be506d86b1428d7f6d3e8f6d37e8d7251edfad3cb78e152bdef5e9fee2a590e09f2c9652c3e0e428ace338a272134934c49cdff957bc7a8ed5b8065495f1def5ecbfc40762b5e008d0ec3943bc6cbab69f1c100effb05258ccabde9f8213a9ebfe52276fe5f3128ac7a5b9efc16fa2e993fcc678dd)))
(pk 8 30 0x7684972a09dff57bdae35e432572279e09ecb197e83296bcdb4b84f25af6473aa14becb3cfc72bc5660cc93e254b39dfedf39c27df253aade13942714fe8ed4ad78f6f79b8082501df6329960c79af091b9fe5baf4d74c12251bc973b05fa8f4fc0fbd4d4ff35cea471fe496e79fbcb612782d7943af51e126bb2ceaca475ec8f9e7efc3b224ff8871fbd3a8b9fd25b7c2f4ca3cff7123dd1e694ffe515bf4b75e92bef3df74caa4f365c882fa5803323c729cad7b9ebd5d1baeda6e332adf2449f1d2afd5d6a07f7c2d471d2f7d582e9ac883e52d708e17faf137e3ddc6a4abde99f54867be04cf7f16327bd3f04b8cffe99331efd411b71c7dbe6abce7f5bc5a09954f809be8f88e82f78ffba297bdcf8200c79ef57b9)))))))
(br 180
(br 96
(br 121
(pk 8 33 0x12ee8aadaf5d0380dd64a2b496cf2dcbb3e633f2ceb61b0f6a803842ea1ee584dd429930ba89f816febaab59f394456063d61a6542ff0156793b0ce4ca87bcd873aacd0a008e7cd2a84d0ecbcf2e0bd7a014cbad42751da91cbcc7e5bc46bb2446f7096a199e77b9e61e07aeb1855e606e40eab6a96e6da8402eb739ad323d65a3e07a6e970a9fe8f81849de0111fcdce24446e743c247d6ecb3ca23fab83747cc6e7ba23eba0d8fe6996e7652f6a1c8b7392b547aed11e6543ff)
(br 143
(pk 7 19 0x8592cf57b56e767e07aea69c8aceabe0f67dce7f3b87b957a72974a3b8317f893abd38e2bc22eaf8fc72ab4ba38cfe4b2cc3f7161394bbffe3bf53e751d6c7b78b728e505e95c417cfaf4eaeb61120fd7a060147c496beffacc764754abdd5)
(pk 9 25 0x175d65d7e96f965d9f42996ed15ecb60806c44732c5742bb3b4d68571c4586c462173cd4b8bee7ff86b65a91799601294a1ceda7a5d976af50d7d82ffac53e73d0942467fe5ccf6a01b2fbb55e5b4d78a9f36e97108bfff126cfb7821bb515d7fcbbb37119e0ebd20804478fa5e93f55cbaf66c4d449b157c083630aa271d7f84b32f9ec25d514592aec4825eac20120af4ed78e21dcf25d7945dc096d35064784aece37596e78e957ac27743c5f1da247e2ac04b1d9ee79f1ac9f81e43c6e631ac433ab32389f2ae7713f072c405ad7640f1193e25ffab22c3b9f3a836a24a7a23b579a2c522099fba318dc949c5db0058a7b275d8e07b815893acf01b3d6abb23acca3214cfc02d6078dc7b25189c6ddd48ebb844d779dcb74c95ebd03b0957c259b63d4e53887a896365b0872c70ae20370aaf36e3523d590a428f8ed109b7d187a02971ea2401c1714a558dcaf39ca1cb192b2805569750b8bad76e39fd08535768876c290a7a2313aef38204ef495fa25c4025bb0447eb3b8f7d401cb67ec2008dd7ac2e78ee97297be71ddcf42878e5d4ba57b5e0b618873fa145786cbd91884d5d465d7a2f8df29949cb67573b3e4b)))
(br 90
(br 143
(pk 5 13 0x5b98e4eca52e7390583fba51df0f5fc3de928b573fcb983ff2eacdff2dc8f89)
(br 127
(pk 7 20 0x1ac43cfbfea27a92c0b8f15efeb789f6b820fd6e21729aef6357fd44af49612b0a1ecfb55ed96215b995fdaf33ea322595987857922210591f1ac7bfe7a5f05d44cf5b0d63ce3752e2b0ae899e6b472e8d2d53ea4b73c6a6be34205ce7eb3191caf28747a857548cb01df162ee7fe84cf32b575a7c0267)
(br 133
(pk 7 15 0x314ac4e429c72ef4f6d22ca21e697205c4fce5105f95965bef8df017182aca724898c8ed70e6141c475113c6e0738c63b89aa7baf22dcf34acd820b3523a89c6f6e92e3bf12bc0f4201ee773e5d8723accbe57bf47a0775)
(pk 9 33 0x39c45dac0401166a1ec5f6975d1b87f160efe701b1c47919b1dec0224013913d2ebb44eb36804e28258c6f7a5ece7d10605938879ad9697031ae88d22aa21e97bd25f0c6b06dff5ebb77c371c887a3e71e2caf33c371676243f29b5a4bdc135171f23e769c758e87b7d6229072bc6b1f9fe77009bc773dfa3bdeb0c2a2f1b452654289fce39210fdfb7b4b81c0d161784ba9aaa7503d52f5cf2a73945ff6bc246e770fd7aeb697d919fb9f7c2a42e1ae9b5625798dfc09632f9746efe976a80ff406cfcb627a2ffa54fb36f143a3d7a5b2f9d5154d7c40d8bf44eab789da8039c5033b6b30f0910e3fb919f6f3abec4e1faf4e3e6b3e6195818c367fd8747b3f50c4257b5dedc48b71f13b7dcf3b7283bff85974ced509e8813daea18044f959f9fefb23855ceb1caf2f9da65a2fd0fdaae3962fb578e953a837abde396705ceafe2b3d06351489acb6474b97c4eeb27da43f5eb7f293f9651068f1dcac9f756a9ab8adcbd73bff42c1))))
(br 113
(pk 0 0 0x0)
(br 78
(br 121
(pk 7 26 0xd738ced10e5b391e91e0975013fc37413b8e75e24b9a974c854763d2dbf4e335f9c2eb8c16377e8ec4b552e7f96c7e10ed65eb2cffa2257989ccf039ddce52011e99c3739dd7a476ba5166b3b8dfffce7ad6b789d7a73dece3e7f13cc531aad7421c7e3381c760050f5effe1227a7f1550939e4b048ed563d0b0f7ccf303cb80200dd81e8e507eb7)
(br 143
(pk 7 26 0x95824fcf94cae2b555d2ffa54854af1c4a24e7d7994942cd0eff9d912b939dfccad70117b94ce3f9591f56e35537d50ce13fa3c74aadc951dd7cac24e7882b6b9444b1415dedd0e34a3f)
(br 133
(pk 7 21 0x12af729d96d16c389c2a4d6589cf56f6a80945d2377ea6b55d2c7e265b3cee749d9304fe5b9515e97753895805e55ea579cd2ba04b72f517eb88be8795e636ab909404d7038d58afd3a99e246b4b)
(br 127
(pk 7 20 0x352f9dccf4ff12f9ac9b9f89785ebd015d4f98b9497ff90a41e93c726e55ee09aaaf60bb55751e7fb78e3655eb54cf2f99c4a7195fd0cad64a9515a3ce76a5b19c04cf3f67daaa48f1c6fd53af1aadc3f)
(br 124
(pk 5 19 0x654a19f05aa9c778e5b65b0c569f43d43247da3599a5cf1b892dcd7)
(br 91
(pk 7 31 0x690c6e5e75eed957259f0584934e487cabb39cdad727e3e84398ddc00a7ceaf1722e73181e9a8f5d24dc8a75e9f4db98a0beece2bdb35d1f7296e878558603d880200b5a3e6535ecd6f1d97e8e655aa4af1)
(br 171
(pk 8 26 0x3d4040143c13c452d72ec1c7a9ac167fb121c6d49825a843832598d194a52499d46e10b58bce7093a90f45c4e58a9d5517dafb1c37acc2fb58082cb67f71f1c0f14bb80dd896d17059fc95f662926973a89c0f15501695f0589d44c6339c634a1ed781e68caeb9e2907093bade34678825821b103d75433f9a9dcc545da1cb121c4a259fade6338e14277daea2e6335cf8eb4b4ab5413fa15)
(pk 9 35 0x6c33521be08a55e76a5dff2bd341b73ced23f0a0369a753d73d2e76c78dbcfb5e021bd9ade3482c4962c673b8cb160d1ca09e2092fa25bec1b3b855867f738ea8b44b3fcee1510ef1dcf2e3fcfa899668eca563236ec504a9fca6dc19b883bc73b80ec3c75f55bdf1f632629042596b35b93e56d539dc494be658515aacc56a96eb61b6be52e7a5d6f09514d318ddaa156096e2b0de7da8d54ab53ff2dcc618d37296d1676cf8eec5713a82e4a2b6b80f2a1c795cf73a55453ed5005ff4a6700ea26959e513e914982789c79e2b4a9ff4a24d8aa09983ce150ced5ab74004d721c35fa5ff38d824145cffce76e52dc6b45c4b67fe3daa149b8978335bd1e078ced535dd2ea35e78e38b17c5ba3daa62a7d4fdff3fc16e759b8a3e9fcee6ba51d94ab0c2a2b27029692f80802e33c7c4d010cc8b0bae8033e1162f6dd3eac77b6011b95778e21ced0709f8395e76bc734b1469515be573c52ffa56a9629f7fcb727fc452e2ea154ab588f5bfd))))))))
(br 121
(pk 7 27 0x1f3e53d7f49562b54829938cbdd58176b8ac6df486f7a65770ea1790e774ad79d6b73fc751273802ebcbcd51f8d5e5eeb3fd35951c378f087b8cce1b824ce474b89d951643ffe3f8fe6ee7653bba4f419c48ddd2993bdd)
(br 105
(pk 6 26 0x11f75eea49b9e95015e93f397b282ec106eec25ca46655eaf734ed004dcca8219d8c0f2dcffa3efd15a96651f867ba92dc5d68f)
(pk 9 35 0x4d254fe54865ff7393f2a7a068f5e974ba95588ce1b274048e59d433fcc62dc54e24334f45ba567d7a02193296f379c014a16f2ae365ba4af990f5d4ca5b93296f630f3b61aceeeeda64bb271273729d4cab17fcd47a59cc695658d60facebd5019291c82d558af7cc00e088394ce42894db6affc1715858eaf35b8172bc6733d3e929d5d2ff83c57c78674fd754865719d7ce4a237dccbcd764427565af57b1b818ed8fc4a1d405d63bf39ad751ea5cf3fcb76aaf56f00654ec9c4a48e5d4fcc82ee90aaf600abd1ffa0ce472552658d62f11dd4e3e768081e8f6a98dcf355d0fdfae2b7b9021f3653d23b2d56ba57af667af4eb258676ba5c73c28f4d26289ce4ea3760894e534a32134042e27e7318bda38ff28ac1f9d754018f01dd17694ce02fd633de802f5fd15e7f9337a4c83209cba46e7543c628ce728f21ebd5d7398ced6abf4ea76431f58dcd499739e9d469cafd255b9d64ae75d678ca6e76af4b77e98d2a4a19d8a2b6b8ea4c804cfbdf13d5d69a00aaf9dc4476baec96037950a6798c0b9087395f7ce0057a59c0f10e096772507d1582e8b73a25d58e3bac64e78f6a81b5af8421e8cf2b4b)))))))
(br 96
(br 198
(br 140
(pk 7 23 0x521f06e140febc6552767096f37739ca6432c5c9e7933292e991378a37429dc17a592c852b32dfaf6cef158497c6b79b9bd129cf25ba8392585b87e8bf4e38494e169c968aa90d62123dbf493293d973d34953aca8787eb3012d132db0c1b35aeb4aa45a7e38d290f59b9c5655eaca28227eeb69d090ac33212e561a84e40d9c84a87c58f)
(br 155
(pk 7 17 0x1768dec7a5d57acd568f6a8acbd6fa39862a23a1463962e6a289967755623c7b0cc98556f7aea3c56b317d1dab3e88ebdd797a97fea24a23a66f5e39c854d78336ac48f3b1c91f2d68c425f1786d2faada3699fc2b9fac40ccac2e3618ac2f75892f5ff1baeb9cd57ee5a7d5ed2e7309a1)
(pk 9 33 0x1945b9464b7e8b3cf7b673dc738c6ed19485396f494d18bc92c492e0fef925d09cfe65ebcd8736d1747c1cef21e2bc7a8b196af3b945cf459c7cab228abfc728a93db352939ee34e9462fef3f6847aabcac65e75d1e83fbe09f3c22bcc60b51195ceaf68c6ef3899de43c07376eac2bf29bf7a2b7ea8928af128e5e8e3f7b0c78da73acac5638f490d7dcf59884e4933aea91e39caf1fdcd754494abfa9c6061fbf451a434744daa6591cd4e73fc2b7ca4d786642bf085e036ab11bacc99eb11fc72657a47524cbae84e750efbcd56289ac6e61f557a4379a85beebf7921a6446bd58a69ace685d5411b76107d7556d550b3c30c5535568981c4ebbbe6798cd41645e6584b60b10e8b98ccf30c4f3f58819bf2e2d03a3ca5ef25108579d44be25f32cdce5ff18dca137dfc48c332da3fabc290388c4edfa21eaf9445a161d98e2beac94930fcc6e701e6951dd478c43597392aad1c590ec9ecc88f67946af303a3c8e99252bdaa377596ea17717cb28b78cd657a2a94b084bac5fff)))
(br 186
(pk 9 24 0x3d53e8f5579fce31bb7de7ef6a9ff798bcee6592ca09838f57fcff38e376f81fded56591f50a4b3551de654631e53fcab9eff303bf81babc3647cdb4d51bb6dc72f7b297c47bb03951abc1667e1c33cbb7739093ffd42723e1cbb665496ef1dcffaa47cca0fc439df24b55f12b0a5c9ab0efd0bc7a8bbfecb2389fddb546ea1085fe5f2ae7705c79bfff204bea199f9586a123e7ff9dc46e727f8369f18a1875394ca0d86031565acb9cfef1d4265bd01b917d1f57945ff17806bb29ca36b1a7c1b35618548fa8448455995bc76af7122d7dbea11fd1f5e8b457895192c8b2b0a594beaf4f9fef1c2457ffdaaa1718f02dffacf9e1036f3e7798f4af32e1d5634dcb0f259dc95c6036e6431cfdb87702638d64bd55c17ced9b95cf71c5f277fc0715762d15080ddda84b73204f464b2938e1fa670995e6bb06658fc1)
(pk 9 22 0x9d1ea6a828f986e787dab87e62bde2bdde3ad320fabd3e03f30a8b3175e9571deffbccb2eb5bceb7fc0728cbff120e6561f2666bfc1565df3b28aac56eedb9daba15761f88c9f85f01511b8de4fc943f73aae0de0843ef45fca204935dbcd6e7eca51bb882f3280f8e75d8e0bd56fe2bd572580a35bacfff542feaaf68458edbef8a4e2b201778274e97c070423dedfeee3fd25f392faade6b45cb2a21079d3494d6039d5101275449ce8cb2b187feb4fce7f30ef95d7c492c20e5a24fd5e09d053463bbca3822bf55c8e4822bcff9d89ce668e4243616edbbbb0cbe27ec64c858ffa18f2644237138afe71cbfc57b5bf4720f9658ca235bf94ef88e2dd49ddbe23f385b449d0f85ea1ff8e7ca73c3edf45c2aad1d5c8b4ca863c3d73a7e6a159bc376b0357ade2d07de3a846b5f39dc84843ef8ec3603f470459275ddfac1f3076b5596fb057a179887421b891f89957bfe8fe1)))
(br 90
(br 192
(pk 9 28 0x33b9ffe3fe89ff0f9ffb33588efe0d8ed3bb939e4fdf2641f5b9ffb105e8b6b8b7e219d5e3fc1f525128ddc101b8982a72c950055ea27771c579fee258eef423595ea28f9d67f1d68e0ba75abbf583ea28e087c958515f1703f871fcdc76891eae58c4f3072c0fa2dae51bb2580583471ebedaa2b7bd3e0d9ad82727f3fc2f5883e7fcdc7e24b72ea0ad25ac9ff771d913c1f24b0fd7ce5af4f8ed7fc1b05d2a2783ed79eade4cd098cfd7fc5a631d95089ce7acea51c129036d637096a1e89ebad5dff24b4fb7d745744171d6e5fc2b4717d9fe616eaf3f9ae95358dcd5ff849a8af0b319d4e5831e264ed579ac1fdd04c58d76311eaf9f18cdc6345badce8b81804d46e5f2935b91fc3e2bdd62bf3f00d12889ca47a39031eefa65750a377f8245f356be2358af8545bc63b597b0eb78b44e0f9c8d6bea18cf0b81b9d45d74c6125da3ef1fcb77bcd61bcb59fa7d44852118d9e73a642cb78d7278fc9f45a046b0f88e3d297bc42e7059ef0fa7d455e009649c27e8f1e51dfffe5)
(br 143
(pk 6 23 0x2de3d2f62c5a1f9457c6ef7925c5c6f05dbe0fcac2416c3acdce6791d3e7f1951c478b0a8844ec373b052a3d4f96fa3ff1ff2de9)
(br 115
(pk 8 26 0x38e1626f27d5ea453322f6ae73cce10859a463397dc963fe88a1f89ffb33f816b316fbc266cd5e7f13c878b53e3f07242c631abcd22bc362059e2d45c8f47511da57fd88e3f121ef5f4ff49cac701abcffce7383f57a7d46f4a3be02676be3e5b8c76fbc54c8ed8b8b4423b22d7c7157b597b69b9c5a211d9dd0f1fe4b07d05c4e16eda6dc24febd9dc5bc96071af882c9e06cf43b27f11dac6383eb7c24b7058e39913ffc0cc6be20c3fc5857d46c1305d0a473ecb1b922a887abdff05a2fef08190cd159)
(pk 8 28 0x772d1daaf05d0a0b33c8b630cfd22b0cfff0916d6aab1436bb52affe5867b571408c1204cf348adac962ecb3679dacb42cc8db166281fd4293189ee96a2bd7ca1d969528ffcc5588dc240ee386ada3f0ee6b4ab5091bbfe6dcbb633d08af60bfe5b8b7496e26b7fcd4575e2f9a74292c26f4496fb33d66152cabdff4d259c7717fdfa7d958c966a2dffe5eede71c1715af6863b243ccf1a99c92fecd67fdfca19ddc4637fd64d742374a94a88489d1cfb05def108ce5f045e3dbb77fd4332af59159ace92d3a65457a91b83fc1e716716073b9a5ef49617af4560da8ef96665abc56a2077bdd2c10939ceefb109491f03fabfc338d7a4d67f9f1f6a38248a2e0b61c175bcfb234e4b717f738dc673fca1d1e6b7bc3f4fb9))))
(pk 8 30 0x1ae0b5e95478ddbe126db813196e71f12ce82da333daa7fcff99557bb119e663376a5b7d94246fd273858c5c39de29782e4e98f31e98c56abb932ff98dfe5b01fcdc155bec169d47b8131b4cce2dd766b01e50fc6e1273ca99e07a383fc9b825db23ac47b4eb7f192dcef19c460b31e99dd1f910ce4d0ff07d43beaa6fd5b6e69bfe77a3e73871e5520d9c7618ac67036af2c96cc61b46e7194d8b93cc2ce9951ff4b32ba665bfef1aba67a97cb77fcaf4c81a4b05e0ba7f439ca92c7239f57796e39d50b696409e1c7224b1bd3fe731e6ad588e92e54951adca3ef7f1)))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H4 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H4 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4.result
