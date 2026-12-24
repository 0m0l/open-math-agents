import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3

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

private def cellTable : Nat := 0x4002b600166779dd80045c00134edbb50003e8002e9d875cecbac771d580055c003fa001e6749d1800719d073e001d70001380086400404e5b94731c9800841c871e001fb0001b38ae21c670e0004f0001a382e01c26fce6b7c739bd8006b1bc6ece9b75000bf8004f1b86de001406d9b5372da1d46ce0017d000ce800659b06bcd8b5d000c0800311ac6acd6b5500088800479a869e001a4699a580033c002dcd1b45000c2342d01a467cd4b3c6c99d8005a40017200075000f2332cc40035ccbb2c66995336ca4001b4c9b25000e58006c19063e0013e6398d800714003a4c5b150002a312c440010cc3b0c631858006ac00190c1b05000ba302c01845fcc8afd000c38002b97c5ee0009d000dd8003fc00072000225d97580005400018b9ae45d17180088c00424b7adc5c16d8007c96c5acbbad5000332d2b417859cbcacd000602cab217a58e00161000742c2b04002f6000925795d80015c00088adab5000f02b2ac4002b0abaac571552beaa16254cbeaa4671518004dc001060003d0002e29aa64000b0a5a945394929ea44002f0a3a8d0004a8003b14450ca2a85000a9800539404fe000cd0007127a9e13e4eca0a750003d8004e9384de0008a4d935800621344ce0017300063262981324be0008d0003c25a9640014c95a55000a68007dc000760020e499258000912448e00048489218007b12047c93a3d0003023a8e4000d88da344a1192528c12e45c9ca2d0007d8006491444e000a5000c12228811243e0009f000b821a8640017c85a15000e480018c0005083a0d000fa20a8210840e000fd000df202801023fe000a83f8fd2127e10e3ee001a3000e8800738f83de001a83d8f51f27a400158799e50003f8001a0f03be001b23b8ed8002c8ec3ac789d5000658002840037a001c0398e51ce720e838c749c43e8e122a7015037e0012f00035800260dc36c6e9b5000c880017c003f06b9ad000291aa6a4000e4699a50007c1a2680d833c6c99d000cf800428cc32e000bc328c919a6440036e001d90001980081c002606198500089800008c02fc6097c310bd800828bc2ec6297500104800118b82de001f02d8b51725a40007c59964318b1800680b02be001342b8ad800348ac2ae00091000e18001c40009a00019001168008a0a428e0022500110142500a227c5293c2989d14e4e0a826e00076268991524c4001444b92d000588006289424c4a9242a89118e4840034e0006f0004411a4608e22e0018c228898003508821e0014b000a410a424002c841904218818002d4003de0021d0010b0fa3e4003d43d8f500010800078781dc3c8ec1f875800778741ce000430000e800048701be000301b86d8008006c1ac388d41c8698001906819e00162198658003406418c3f8c5000bb80063c001002f8bc1805d0c22e08016c478b50005b80025c003d2001e215855800464000b4298a5000ed0a22805413e0008e1384d0ae2605812e0016d000af0922404a11e000e70006e08a224003320019b000ea082200420fe000de0f83d0861e0460ee001950007b0721c40039a001b80d835800390340ce0010d000da062180320bc1b85d000758001440041a002040a82905614400082000090000d8008782408c128450010a042104003fe0002e0781d03e0e02606e0002d000150320c4000940b82d000ee02a0a01a04c138240b0118004881003e0016a0380d800494001c005815000558002100801c0480c0300505a0203a00c2c80437801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x1030008100000000000000000000000000000000, 0x40040249601e01800002000000000000000000000000) ∧
    ClosedState 279 (0x30008140000000000000000000000000000000, 0x40041249601e01800002000000000000000000000000) :=
⟨(br 137
(br 134
(br 115
(br 154
(pk 8 22 0x197ca6712916eb31863def2e25fdc5032d64ba2e718f67cbfa26bb63d44ae718fe23d0ef847b7304bb714e2f0d58b8868b3398c7a87a52faea9bc8bc38e8e7c223abd739139649cd5e8aab61c0e0924c03bd6739cf14fe75ccb5e09a9ce7ab77b3e769ec4993ce6c39ebc700b67f6dce8a1b352905cea196bbd871bfc63573aad8e1224ec8816a41cb92f32c574451a927917de29e732ed8d71cf25f7149419c023902c1ce52f7d6db128f48a8b0f5dec65c8de6a52241d8b65dce8ac77b19e80fe15b)
(br 98
(br 166
(pk 7 19 0x9eeae3adb7970f757292b62e13ab98593d9c7975f8c15bad1c219c057ac28abf1087318f8985b3577d9d2c5b4fb046877927d8ad9743409c5d7a734e759dabd5e4d6ef7172c56db5dcfa69db865c28ccb6db7fb9a397a71ee060b37358969e2dbfdb7e449fae232ded15b62e0f99d15020bf45f52d9d6ab3afad)
(br 173
(pk 8 23 0xf0f96f6afbb0e6d86ddeacb69f89eb092bd47c9cb46bbb2edc6df6a9cd14fec93263d9495787cfa503c0ff7e384bd4bd4481e64c7d64adeca9dc5af7e687be27adb6336e364abd03eae2771ed143e130f4f05ddfc7c9ea4878cd92e72170e73d40d5eab83e09f140c0b64adee757b58bf3dd58a30ded6c93b56f0797a9af6cf635a78f666c386f67eacfe8a35f38b85a9dc2e253a57a061963fc55657fb89dd031d2b241fe3840f4f5bdc980cc3b7549093731f5f69177c1f6e17195e97f4f77f738fee785067e4d6dd3fbac05250fedf61d46851235b8a923a24c9e17738fa35e49a887dd3785ff90df0abeafb078066a5a6e43d5d9)
(pk 9 32 0xd3bf99d92a32cbdec965cd877345f9d7c3da739ad3c5519ef770a31eb462f5f77b57ad8fe77d969de945aca7f69e0437bbf9cb9e8c8ad383c7b496c3aeee8cd19edce55cd60587a9e0f61407d156cd194685e4fc25c94dbc4645177e8a30781fce4084bf8f76f2d806cfed9ceb237a2b3e357c38a323746fd0bf109451edd58cef09d7ca4a31cd2c930d59dd19ed15021f433b4b4466ef58a468c2365c7196d46eaee8c51b39655f6f3c2d612725ce09523dace5ef352bdc9bdd6789de7b592588ff400828fa6c9f85e4e7ca785951c252e671016caab69d0a251f6c8f4cb997f09490edcf252028f5eb0e7abfc451897bcd6297240def64caefe25b3bdeb75738b73938538d79ded63bf385ed3db7be2cb3a28b63e5905aeee6b24567b1184bc2ab0bbdccc08c5d4676a0417f08078f)))
(br 106
(pk 8 25 0x19c02e68cbe582beba53eb7962338e7ca461b43c39977087d41b9aca24736e6495824bedd615b127c62ea79379cdd9322db9ac2e42d947d3d43fc29c7ddbe753dac8447f8fb5964936396cff429ac97491c9c5fd4ff2dc512deb22dd63a804ab9fd142e0705f2aad683d728fa4b1287db78f049cb0165525908c0e0b7bf96d9fde355b1cf652c7a180b2b118eb9d061716b1daadb3f8aed930e5f594b1e231201717cb3ca593e7571358faed)
(pk 9 39 0x61c563fb71f6ab6c075585c3c3642c4a4b63c17866da0ee89d6e1005cedbf72ee0b2ef3f32cb3de0fe1e60e8b677125e36faad8edc265bdd5e0209f3b1a0ce73d80ec7b70996833e8025fc680fc58ae4fb547fef69db6c780e4b6fa0cea34d56fc31f53b9b6245b1a31f7d605ae40fc39570da0c741f866e9f8ceec6db6f9fd0c4b1e8e7f82e7f8f9eb30709a1417ab4363c87016ab70b1c0b41bddbeef16a3a799dc968605bdc258f27f2cd398eab0f1d355169e5de0ccb09bbfab8e7473c3b6220b4e96cdc3c3b0d069f8447d128f40fffbddb60399dd96b23ea0d776f93cd613e21ac9e128d5b522fc1eb6d6438dc50ab2672df93c81c941e2fcfa0fb6548bf1f4161c817250289097c20f5c7964384a365915c25e16da7f8f39a3aaf2ae267929471feb97857e1302ddcc738ef8539d67440e7acd70cf2df3d67f2d953a15a743055dc17251d23845b03a2b1e2df856e5))))
(br 124
(pk 9 31 0xdaf7213399c94c68d6d9a84a2e75cc742752adb5b9cf94e799f8de19b6eb079be963d6b4e7ef27e4b6f97e831f587468bda78b1eb06765b8de2dcb078b4ebbd94eb63fdabcb965f8b507436e8de0569d875c98c5e3e17d79b65a1f9b09b29cec777bdd0a4d55874a663b518b2d73be368bc9a0b37c4c5bca71aff8256a3f085cec4ce05bfebd36135aa6e7e26bfc2d935975be5fa43beb008fa9facf299516f7db31d16c9c788443e5729b657e91e7f3d6c75bcf21f0d49562f1188331b2d56af36b965f8fca6252c2d94ec7865b79b26a7e22da93e17861a32facd468fa42c961365e231d5187c7a0c7466af3acc50cf5aac62351d4fc4f16ca27e3a131f9c8b65171eb478b5fc9b5b6ab6cf24d8fa1b2e539b62102e2c0639ab5ba39b62536f7c10b67fc4a6be2af5bcea0f25bdcda01638e896eb93eefc7a2dd336d6cdf338cd0ab3710ba6db847856d8eb55363e7987e1)
(br 127
(pk 8 28 0x4289c53cb886190d97d50dcec5b1c3bfe7fdbc593bcea5c42ebb9aa6d0b98c6d459080e1f86e21387886a73b90c5702b960f57e52150f1e24131d9b298ada73aefd09a1549342e635dd02230fd6f25a6c3ec7b89ed0d0e6ab1e8b3aee27b0fbf6ce1f46d13c9ec83b97b377ade3fbd98c539dd763dc68f6ce5943ca217fb9cc62e05fa3f7713fcce4a1b58f7121090febd0f1c6d712dabc0e4f9663e3f827873da2dfe4f63bdcc3ae33dc061fd516c11430fd93079b1b15eca45c2972077bafa8611529b096dec73393e1ff214c6b62251bd7d6e84437f3b1e86234d99c87954bfc96e27b0fbd6068f98b15a1338058e6be42d9757af501cb9ca21fd9877acc3f3b54e5a3c117f3c8903d76b35b47)
(br 109
(pk 8 34 0x5e6dbfc5c5b4f1f4fe4203a185e796b23cab9edf506b25ceaf3463ea4fde5e756389216bbdf2183fd7b9cbd0dbec969c075d96e0c66dea0116d0e79ab3d61f59c734e6a2c46d56f524ff17078969c02ab5d99cf5ad083125e3e8d0d5760163ade217beb4241366174355a386b2f354369dfaef1eceae3e93e1449907f573b4ee243be3fe0cacdfc7049aa04b6237d5ceceee273078ad5e8580e38a1891f21cf5aacce01b236cb6bb8c9ba24f5e9edded3acd8e24071f5b417338b2b617f2df159fdce42741aff8c70969ef677db6249f00aec2f365984ba3739fcd5e4df2f3692801b31790b4e9b36a919c65dfdd1126f1b242ee2863fbd90b68b6567ef3a6c671f1b)
(br 103
(pk 9 35 0x65171f4bd3f094db0e4f1bfc2b2f6e28196b25ee7f211b6247690b8a2a35766daf0a73f96aac760cc44212d5de0b60dfeb2ef368141e115da0487855597e05adeaf7840e0921407b28af73a8456f00907b6b907bbceb8eaad488729c71066b09f0bbc9e37ac909cd873fb24b58e9642b6ddea4adebb45009d763aac74c53e3680e17597fbc85393e42ef7b9fcebb8b2424016a4a32b2e1237b0e9b172795ffeef7b9ff64ebb884c9f638d9e49652fd3fdfcc59c27a101d1c2b3ff1d945e0d9d419644bea8afd90917c2c93abbcc5b63e108481c17caf097ef7338077f35bc84c9f1789e18311f3a2701dee0fc35590abbb0e134213934c38fa38ff1fb782e6daf10b6d2c833383ffb2f3c26ab45780a911d15649ecfb6d9890a1aac7d11c5c37c421836d83c42da4379850162b8ad770fdfc1b334c3a3849a935214feb5fb1316095491d36db139ac1fc3969e7fc262f5cb292deb)
(pk 9 40 0xab16cbb468fae99fc3e5b63a150b102c9fcd9e49ae9e516c9c963d645ad633cc08b4f68c4b59c039185be4c7623f16d8ea65587b56dd341d9272902c7d06b2ea499d0a039dafd85d9f23dee8a4f9fd16d57f8f5c0ba6631988cf24783beb7472d16ab42d96b0e7650dcb71176862c462caec47e5d30381f99d16cbca90f598d8e38befca6c0b3392d0beeff27f7c41ef83377fc87e7975a92249afb2ed931204f9450099d0d496eacaac6643e1c23431644827c9e59c89bebefb740243a04f23f559eb2985ccffa428f756dfdb116f7596391e7f33bf5fe2773a1b28fa4f9ad876ad5958424f67d88075314ad3b403edb0e8a63bd84e2e7f4588c8b866dea8ad56da1ad677c2e5e1575912cb49db8d0322c7cf272c9e7ed55dcab0384e8be69b7bac452565eb1a6d95fe23179d16a05fa671b))))))
(br 154
(br 165
(pk 9 38 0xd0368a8112804e8bc2fe6864f498f4117d5ef61eaccab6a7534a9318ef7b068772686fc6208e4d3f51351729c30b19f28781eef64a06757d4c652eb91e543ae0647b4e271c625babd67c83174a5e6313971d69cc4ce253bc9dbaaf3282d07a47d06827d2d4cfa7a313af15f5598ae22def29c254118882f63f0f78f13ba61cdf604e53a6811bd895166acf98d9748355e2b9a7a6bb905035987732a97d5d610d6f2f67f4b29d7a3a623ea1c1465be150d3f129d515ef488394e4d318fb021070b8721faf44b62f668bbcc64d1f4a5842a3d1eb8749ccadd612f5aae43ea0e2deca42425fa98d6636fe28c2eb7877078acd1745f68cafe55f503e06c95e9af8f61a05def3e10a2fa43bbea1e8bf4e478cafe47a157d069aebc75d8c499e1ab349f6bd91e413ea55160bae48f13e36e82555905d4ebacd03096de8b1798e286254d2fea76ccfa145593fb7929d6673b4ab2ac957b0e3463a33483a3c4161ca38324c230f0e8ad0d062355b4a05a9d11c8252c0e65cfe626880d82e2e9358bc3107e93d99fbcaf478fe82b37843d355b)
(br 166
(pk 9 26 0x55da871b7425e4bd81946757861594e6e09dece681e910998394f2923769dd39a0675cb8250fc642f134ed7c76166e67d899ffb4575e0c4c6d4368594ecb9bbc241e9124d7d5e3378dc45c193173a95f7add105fc4935f2172e3dabdc5e3d269e586edeb71b89af8e317e88854ed80185c3f85e7ec4361c9b99faf42e88926be2365da40e13c367b178a5aa1208926bed2cbc506c65dfcea7b17a9267c0f0cdcb5ba67cf615d25debbaf0debc8284af20c08841dd0c5ea496bc397598a20abc3ddb3c90b3863976a67c4ba4d93b4cfeeaee4eabee235ba8ff94e138eebd32ee2bbaaf893e4c3abfb3eaf039c45243cce4ebd1bda0fa5e4f0e4f1877fef39303c0f14249d5773ad9f61d1429c1ef61fe92818ded3ae5ad9aa9de355f3ada767d94e2f279d55e5781e0413b5f65fd73747568ede95b0eb6c41c5e73d6bda75f0e379cd14374dc25edfcfa3fa940de35793cea03dbc3fb744e51bd9690accc6af01d6514dca59fab)
(br 167
(pk 9 26 0xbe291fc4a064f329deb3dbd739b8f79a47f57890db8878feef8a578e33d47fb334a09a71ebc81ed79eb00cef2f0941a134b517727cb86ee5bd613e920abcd11bb897b5ba51a92672e8914921d006d6f5816a71538f6f420b75c4064ee523d7495ce9ca9da30632c00b1b2b0769e183d229a29f61c9ad9c2055cb9377d6685769d14f5a921e09c3cd4488a1265dc6bd344064159bd7c1e9f896fa40c266772c9a3a27298ac4a5ad38a9dcc871bc5f79e2917bc2b33dea3a29d9a689df7245f5f3d7c3c68bafe905f72fa4661e6e866983125e7af813490f1adcc660f5d7c3339dcebcd39d7ce68481f79a62bf82fa5e4386c96d3bbd59a4e73d33e91eb6abd3af9b84905eec9a76c2f05fa5775994bbd0d149dd19a35d8776d93fc21c62b843cd37ae2db371f442466111d5a905667310509b8e6528f1dd648aaf6507af49e37593a4795e243b66252080caf09373b5031d12af430b2be06f5f23cc6a42b04b712baf8ebf148239b532f66433520acc4ee16f5c8f1d693a77f15e318ae4f69d033b5d1d269d641e4f6e4eb3bebc20702b857d35e120e6195714baf9edfcefbb14d98c6d4f0b29c160127995143d40c82b3292bda2f699c93d3f0e74ee8ac9ebc7)
(br 190
(pk 0 0 0x0)
(br 188
(pk 7 20 0x613295e3a5e6ac7e923c2fa096f1b15e413be10bf9256c79a93f412687e53077308d8456f72c61622bc6ef4311723c1a460d878a32eeaf27f08d5cb21120789f4eea23dce6ad39075e410964845c5070eb7)
(pk 9 30 0x690ea84757f78d5ec475121dc3ac4e5d563fe511f9257a063a3a8f41962606210d5598c7d37523a83f2f386a242731e52292acc1a73b1048db1e2158a11cd32dab4e273777b4718941eb7ace0609652f18c7a1df08b95ee58858f357969de312848719b952bd948c435655bd60d5209692f9d169c5f1c1cbd2439eb41b1dbd5ef084c84d60f40c82753a2e5e5e27113e7cd55396bc2cb98a151e170879f47bd7785c42e2985e893c7aef4e38e0f398244e6f3894bc26237999ab88f1cc31df51f6f0bb293c94b27423d8b6df5648de832785d5eb933868d2e637abd928309347d59c4e2f5e1cd2ca71f5e41a7359969886de135208e41f5273542f45a58f79746378925abc74e60d1998b0ef09188f8a7f27e168690e7ad667f27ec43b8f5bac56823e994950c2e296567104a381b963d7a7106ee579381e64a912428c2c631d257a1b0353cbdd38c2c243b82ef5e0611e63625a12bb7acb242ba94aec4e22d464e3c561dcfe011859719d6d3abd0eac627ade5d15dc4e1b27877578e40ee25b86368aadeb9baf5cb2906f29eb98a7839d39d4207))))))
(br 158
(pk 9 37 0x1570d98cca5615f975721d03fe4783db7ce65e680e7566535dd7d05ba79de5a81bdf861ea35435dd7395d70e86db87434e7ca736cca7329ece535692d52c79067f8dcd8fdb4e5e23c9ab1dee81f386d0d8f714dcfcdf623519407befd91ed54b2c8f2d41bce8d3ae352abbabca6b32bd654bbd8e2dc7bdcca077ea6c8f14e539feddfb45a182a81ace925b8816055dc4e0d0fca6bb59a1a6f7daa464db4dbc3137dbf39ab877138dffd3f4db29d6f4363c0b9dd28b6a8f4db07adbe3e10e3e4dc2ce2b7798b1e271f5eebecd5a7d2e587e0d11f6459cafd91ed56f834cee89d759ba323007d206b0f84266fad36c7a30cd8b5c4f08684db81ab236151e3310d97ea379e8de635f5ebbeb77ef80eab744ce0f79c2bff3c7b675da549a4de19ee2df0dbc949b0b82e0b98fca7832d2af24d8fb08da97d8787263f6d77138942b0fa6a91bc3943591b51e72ed8a44c6a39146b74936cb0c1f6652530ef2d536dbdf06bff06fd937be27078959f6d8b572cfbea336d84cd6f2464f6e01d65b6df2d20dbb29c4a0f0d0265a542b87b789)
(br 166
(br 110
(pk 8 21 0x1fba76db29d8f075f3929dd9063e8f42bc05e47a412f13f23d17b0ebeceb2090b94e21ceb2389ec4828dbe8263631873f0d454ea6f5647419d34e5a1e3ac1e2a016301eca709a8d66bb1d63d5e6e339d65e3ae145a2fff55cc7894234e75bbcfedbd263cd45e54b5bf970ea035909371245f59cd8d594ee9848045f1f426bec5e07893d26e9b2736c3da1ed38a38607e91041e038fb09ae5d5c9e6fdd98c078fb31b6c447f0af8ddb6f26ae009db337cf775a29bbb642785bbbc7d3440f2707ab424bc4161dde6ebaacd763a5a8e9b1367541b4ed23d1d65384c13b337eee7e1572f0dcbd3d94ebb19d77069b34cfc7f9793d6504c4c65a6baf5b)
(br 106
(br 112
(pk 7 17 0x2d8e8b6b748f2b65a75ef8aa15565587f4bbecb6b4a7310a82d0d9c22ee0b439fa1179d7dcd382c9be58ad0d8f1d676ad11beec1c7597cf74b0924b40cb5a72df4441c7d9bad50f31e5ef61d108ab11c1d6e963d3669cac631e8b60c1169cc5ba3b76690f738465c3178f9be7b6969c5e152b4189)
(pk 9 28 0x25a7c38252cfd533a6c4d2743b06ab319030c8a3d218238f4719eec2afa447758749da73ffd7210f5364b2687e53085bf0c74012ae9633a5531ec22fa8de61156d85d0ae20f3da5defa088eb4f20edb0fa3b110b0e2315acb4b189611bb187424f4301cc5977f89d64966b1d6de3c690f1203b89ff266f28d8a129b2e2725b487ec389eeb9ade311c3d66afc825fe1faecc66b37c7a475585db832e37126bffedb150f34748671f239d55b7c32c964730e9e59a619cb4fc965b1e8f7063daee8d73566177392171f70162727dd9786c5ea36c23187d0bfbf61ddbe408edd2b6359f4d2d3a59025f3fefa210771bbb1a4f5f2691d270ab498e3c1f30f8cf5da496f3067fb720f88dc9641a11e9a4c25e2f5ff231d60887a3e15bb16f7c5b41d368e1d51da4deac3ae997622c7bfd6462d62f71f5615812f5d220f4b77b05c4ad))
(br 98
(br 124
(pk 8 29 0xd22e141bc6ab6fbdcd637d5731f10fc5955cc6ddb8cc38de67a53268dd6e9c01af34e77ad9466b26cfc0f9a34ff4e5aab1bd79acfd6763c9a32cfa2622deb03002815b113bc3ec3806b7abcd64d059fe7f398e36a9519da58f268b6b5be2ad555c31face9e2dbbca6ab1f50c0a14e4d0fc5b5a51a05b6f296690cffbfed528cd266db0fda755816eb04f38c6162a2e10f77b7d56af4731e6fad0b53d6e840103fe175b4e8231ece578cf6f599f94c8ab47f6eab6f84496d3cd83e11346ef0790700abdded1c6e8a06f1b89e14b358b86890b960f5b3c6eb5594cb496f741a149e77b71babf1e1727)
(br 115
(pk 8 31 0xb2dd398cd7763dc5150afd32e33d9017872da28acc3ad169f46593a07fe0fed9aa96457f8b8eae1cce320774b22e1e6e2a8a3e3e96c4efe2c879dadb1f4c28a7fe5914277c32c062e13caf8b95fce43ec7d7183559c987ccb1508fb9d5c75fe5a694caf87db9cb745c24ee375fd14b6af0f03ede079395fee1d8320e063dc16226df11660dc5b6277b8bbd8730f19b4e75cd7d3f7357775708b5405ba8af76d8a8f9ec4bab0af720782ce227d82d9dcc2c83271b92dd5cd3deab62ae345ad0c5b631d8181f55cfa06f65ba34fb3c21f5966f7a8d64e40da57b847a731e2ba3455644f722413e773466b57a151455be3eaad0661d64c2854555b6169e260c3b743cc2dfc4e8a41ce6117127aad5ef70ba06dfef)
(pk 8 35 0xcdb1f27a069b4316706555f9742bbc1f6dbf6fd8335e5dbb96433e90c538add318f132716b46374f0fb12099f8e83e2e2f5866e1e43d390c75beb62d3730702d369f8dd971a6709e1715428a315b74d8fa7ef1b8bf6db57aacb6df46a38ff6d8facc1f1420f1e4f49a2a24ce339d69cfdabcb66733d4515a18ead1f5be8d55a126e04c78486e43946337bb6c7fc281a6cb6d3f90a9fd06f1bcb888fb6f755b7c8426b2819689ccec20547f1e6e0163f970bb4e276f805ee831ecfa13bb19c4e0f8ba59d606ff0bbc1ef61b6337b59b4e7f758165327e5d02e98acdc2e315e9c7c01a59080569c063fb7d034682dcd1221899b1e1cbdd9e49b8f41)))
(pk 8 23 0x311fb753f6b901ac8eab7e1c63aa3e4b1d4414b5a2df0965b8ce42af3731f778c187477f9fd565a76f4ddded155d8e317116ec23e1e7e1db20127fe1437aedd57b7d6f558fdf94b3727e82ef7b082549f85c2684dddebd11479f95590bb6cab93f1b4319d7696421052f9cb751db67ef29d0c96df5590897ce51ac1c0f8df762a5adf59436217ecedf018ce17cee17da0dd8088e86d38fb04d765da0f845da12d0068261c7c5bfe00b4a653e775e85d647a7fb7e2591bc846956b0e01bf5b6c78f21720db955dd1a6950c3ed5705c82f394e34ba71389083be67784ed6db3bb29cdc256c1b00512e3872e476592ccb81445a710c4c9cbb623a1d17b3))))
(br 111
(pk 6 17 0x59ffffdc89bc9ff7d346cb329d8f03807867fb581b8e7ac2fdf1a47d658be4682ca61fbac863af49297a85794eef04fcb1c669a359a6f9c05b0ef2cad43af4ed8f59aad)
(br 104
(pk 8 24 0x214077fb259c93db8d3601d9cbb2fbb301c03feab6a96f03b6dfa6a3b90b3601ff6359a82c43dc67d37187dfda773f6beb573283bb38165c9d72c9b13005ac7d018bb4fc79f80773b719c9f8733e9f80ec70df7de94a61bd9cd91bad3f4209b94e40bdf42217ac01b7b0e208577acebf19beb2bb74471ade6312674019bf3803df5738e0d8d162b9649d7ce7fded8559680a099d94e2600cd994e63aa1a72cb4ebe65389bf66a07ece592e731416900f0d8e30ea9fb653e1c3eed81b63d080ec742b0ed50d7f07af0a1b1edc6059616d233e538039dcca742dd121e52d2771c65c96989eb9b26f54d40723)
(pk 8 26 0x267093eccb17ec9bf8e966bf6dc6db319166b8e1468f79c5afdbeb1c8e77a087e2b057cec69b29acc36f0b546b8608ffca6112683729d8f3c8fac7bc2209586f6c33e91eb15a096ac9fc1ab363d0eaf280e6db29c4175a29b6af3f947ce0d8690a208d8ad8801ee31c66f0df64a626b6cbd0cdccae888e575a06ffcfa0acff95cc2f47b0e1d5940d414dad0e9046d0c41b26fbe6fb71bd63a85bff95beebe0e9576cf8de0e95761a5de51d37c3d7ac5b56018751d3c6e0dc727e65083e568838f4fefa5343035838166502ca601ca701b92f75dd5875a8d89767d2ace9b81d08d2ca7c9b9)))))))
(br 127
(br 145
(br 146
(br 117
(pk 5 18 0xa81ec9461d6d0d90514874333bdcd6a9d8727b49ec754d87785)
(br 172
(pk 8 20 0x1048ec912b96fa874361726e18eb470358f271588275929904e2b321759d9504b9ef0293ec9bb11417af15cd936c78b78b99339d15f950dee231b10497fc235cbed2e51ca8748536ff0ee0e54d0620928ad0d8c5372c678a3ea358f74d49326189c46dc625157f1b1d319a35bd725c6fa92dd1bc97e73778fe3f72c271d87a47f9291dde6d13dd15241a737b996ef5ebd7b79973243a71d6c7a6ccb6488395a70bbba2a6d862531a3c6d2090b1)
(pk 9 36 0x9b218dade855d9d61c3f15dc456f2b22e62ade6eae51c6f15ba336be8f267d742ff82b078f3c857150834f2c7878378b8aa3c23c515bd9ac05329d5f5eb9ac6f3ac8e8d4105dd42b9ec3a9f7387fcb08ad1ff4291e0d3da0c41cac78ad8c007ff957d252df7a209647e854367cb268c0cb39441c78944e17151193efe3a98f47ef39cb96fc9e6be81abc23b2bb92c1ac7a7c84a7ee26c27c8d646c4ac78affc1a7fc716f1676f433da0cec2dd1b273b19349e7321a3d920d413abbc7f39e150bdce72a42ddcffca475e85c7cc93d83cd7c1abd3abbc57a72bcafc3acbdc4a0fd0637e5ce60fdfde58f1044fcb71126e99ad4907e664d31d0964e1664a99723935ee9b11fc8ace619bfba6a4b893684d6251511c331f0a431f69dae3fc27659a529934fe2b43bbd7a1f3b0dd2731b4e1f95395b9623f9593f9ac8217c97fd7a0bb5c793a63d92cb5b888f0a1fbbc25337d59f3fa7c77a44f3fb1)))
(br 154
(pk 8 35 0x2b345453b4efa92cd6ef428bd03a3c87924125a049edd33b1c731cd499c46fe5314868ff8706ca96f5eea81c7fef03c661487e4b78b88797b209c876f5e9d7c0e175dc3f479aa56156a84e378f106cf7e32bfb3eaf64b4ebd23c1eeb964362933161e99407f0833a08eea866bdcb0b93c559487a709f2470b8a737d46f7961de1cb8c4347fb247b1dec8a0eb96bb89595ed0311bf99f03bcb1d674852c7b9632fe170cbd91ecac73b1ed1625b7eb21e8de8af267c6e215f39a4c5e487409347d1943785eb)
(br 112
(pk 4 10 0x149d3b43677109afc41a7b65639eb69)
(br 158
(pk 8 30 0x3ea4a8636172388c860b8e4d7bf326ec0df264498640e533c38f579e62c7840e8be20538af9572cf8933aec7bc8e8de6b3affc0de54db7ece6ff4e3f91d889b11764a9afadeaf359746c8f26f388a47ca3a12a5a0c257f3fd4c338f095d60d8977ee597ef2379ac8f26d8b18bb0a1921e52b11c7a653e98e65328e50c8e1e8fbffa406a591cd62b40ca34506c934287a62d2afd50cf918ff23f2f0955781a674b1d6908fdfc31ad0c65fe6ebae6ffabaedfc5deffa26392637ec7066fc070f18d0c1583ca1127b1c4abef8c6739ebcaf7f3aed2f1a0cfa15a68070cefd1d483945b556f67dde08bf83d325969e591e69c73b)
(pk 8 33 0x218c4934215f38ca92e9ac475918d8f434dc5b1daaff13921c65fc21631c6eb9bf33aec8794447f19b78d63ec3db3f2de03f900e1a794717e6aefefa0e8df38d711e07232cba345b9c21bea79e5d735b5535495702ae4a9bf153a34b428b89602a1e27f9fcc426b23e20e2c3e33e11f4f622ac9d2fdcb35887c79fef5874ffde6552779ebc70f8762c1917bb1fef5f13b1fc96bb87e3ebdcf6e2ef0fb54074314c585f48f5966b29b17de17571f4fff2bd18c0e01d3b837761cc0ed56eaf4abb4ebf35492316aa6c072aef5dbaea37e07ef13fd57fbbc757af5cabb74074f524df125)))))
(br 113
(br 154
(pk 9 28 0x37515647f012e8489f7e2986ca33092795f87453299503525e93974dc2c4f41cb8c4943a76451707e138243e8b889314a19fd030941893745c49a63492e81cdfa2e48fe0b053167f63a29968d273171d217c278bcf0ff97399a252e89d71d93c49b0e5d6978c25cf7157899bf32e6e4f2e9d35f1cc8d139ed8f9729623781298c725d310f0e52f0b2502641cba6af68489a570ca58756462fe4f2eba612bb812c6571db858cb2886bb40ba6538a52b3bf09c74a50d2cdc65d0080ebb9ec761f90444ef79acb2e915f59402bb8573b0fc838e1cecb0e8a8b6baf244dc7b8301d7a3b09b93c209b132c9ec3aeec71db24439ad0686593e8075d30746939077274c48945387f3712b164996bb906344eba2c163a35de818c67bb24f0a71fd4aee4e293b1ff2e9063b2b31927578afb2a402bd09f249e81f3d6ca4bbc60e7d0d92e16dd2e332b32912675dc59c1235bf9d624c66a499c5b8a6263caf5dc9c7fca4164bc2f622cc9d8719fd5e2e16c9d1a02c19a6e44a194b22c324589159c2e12f3038b37f02c1ef332c03adb24242e7be9ea830fbf630940dfc6432eb89378d82193af0903b3779467b1def714dfe3ac95)
(br 133
(pk 8 26 0x389066f61d2e2e6c6bb8b2c47c915d971ae42cb9bf3b3fce7b65c7b48efac3945213242d7a8cbfe86b7bbc1a32e79fe673a4a0e48fa5e63e9fed2e77588f7227ffec38cbdc842e3e10a18de0d59b5d142a7534424e73e383eb60f19496655e6b20aeeb3319d623a9c6edd7339f3ec795e6f228e7fcaf4523a102bfb7b8ca366d6f373acc7a081c4b1500e8437ff928678a6363b248e7b0a722a10fc31fe6e4392f3efadf50c79f731bd3f3d83c14f150c8fa41f0ae0739f4e5c8a26dcffc643969b900e158a9a1a4ae03a2bf6b923876de594fff2280e84b3651973835e35bc75ee557d3abbc9c13e9434d9a67e7f9d7bb9c1ab78219a8b0cd0512a183c87827589)
(br 112
(pk 8 29 0x8b63d3f06a90ec44b26dc26943eef02d9dd025bc9e8605677536532dcd46aee6e250fd3625a7e4db286b80ecec675beb29ca34ca8739d3403a98cd1d27f0c4f327992e2c7fff5234af64555c3f029504c545f6483d944bc4422a578a9ecd6bb93c3399a7b531bc4bfe072573a92ced453227c31976f2c8ad9865ff99c84651a63038074dade878f2c8ec06b1cd8eb6f311f00fde26d0e3a67d8d7d21cfc1ab7827e8a8543f363aceeca058326c3cd9c4a81971b9ceb6481679ea8ca1a97850255dcd0987eff35814af3c0539c4d953f2390e1cb9ae2815dcf61fe9)
(br 84
(br 146
(pk 7 18 0xcb5dee1c50fb89083ff584b335e1d4f2192619a4ba639d8f3aec3abcea64a96f1a21f86af22957b93cdc3a57ff075aeff0f98b581d6bfffd8c6bb1d1a2d6ca9b7ec244ab62ccd8c93d970cde89eea19bb008d6e9bbd651449ee9348454de1d3b)
(pk 9 29 0xdca8ca3434a55d5b8c2aa340d7a015dcd6dd5913ceacdde25109ff94259f79936ca34c5fa557622d0c577b4b3dd22fa245a35d5d366ea9c85ba6478ca9d779ea97dbd329d917dea440ca8769b5dc5889146434153fabced3ab741aa409c3eab4a1af4497bbbf1c3b3f4a8fa1233c3370fc9bbbb493cd68d00b28958fc4531d0c9ff7ec78544bcc69ca4a219d9f853658c5212253169455bf54cbcd1a559c0d7711a2a8a666cdf8956f0cac957ff571950e7645dd845b2e799d6f32ffd5eef41f10c9641b36bbb4b8abcb3fe3bc74f88715e37787db54dd8e326b0fc1a1127a35776912b28f88716d2117173d6c6b0ff164f88ec9670e64c506987d52bfccb38e7b2d87dcd715dc3c7ba1b1ed516ffce9a4ec244a274d84a271109537c4215245ff46afa0533bdcaf6b089d44a35f1c4f5b61d364d9a52df10cd3fae7298ecb27c3375433ffb541a7f2da2c1e3b088fd990c9baf41b493e3a4f45322bf1e5227bb91))
(br 63
(pk 9 25 0x399d4f6af02dfae732d36547f4fb1803b1b0e519098255ae29c905c762c251f1fd6cae13b0cec60d1f506b33f8c69f6973d771d9b8e82a447be71185ffc9ddf6bbd6f79834848b7d22835f6b7f87259fc6f1d96c248063b0145c9e3e9489e2cff4594b1ddf223fb046f79b1ca522d23b03a0e1ff9c520b9ef83ce37a2ff916b6e2151fd3e67ca459d87dac13c589f9b1093cd702c4aef2a3dadabc4fe913f8e693b0f888b30ffd686d26b30f826e7d692594f835ce432193e1fe96fc86965b06917ea13e3948aee43dc8afe31ad0c870a919b36e58f52525a4d2cbd930e072d8390d3f90e2b9ce57cf183fd2764082fcf31a447b4a72e0e3350c3ea4b0476243b35a134884ea4516c791c12a1fd6c915cba591219d73c866cfab1ee78fad2cb349d9363ea90cb9b599ac4a1fa18ec4825810ab2d98fac91a3911d43358754b48cf4ec849d9c8c12708a449f09c488f0c1d697bacd8f73cf7634f84a19287f11527d678f4fae73c8e2a6b94dc85522dc86430573cf1ae5b84a9f5fae1527cb6e7a92225dc7c1f3b9b519222a7d4eb1e3bf084fd243ed53715da4d6beb399)
(pk 8 23 0xe4a9a57ba0ccb23a7c4f89f23b1e75cf418a87c5c5993c584e7b431e22b908d3f3ea4318729f6709fe719ac7bc67b79b7e5b0fa2db89ffac8469259d74f9b99e188e3b1210daa6f169e359cf145c78f71a7c9f888054b5cf847fd7acc430e921f19771e91a4ae696b4537b20ba199c0e433589910ae3b375cb4a343efac84cb0932f948e271f84e253bb79393ec7d5996cd64fe7c672c85c9f9f779d1ac39006c6bb383928fc698bf51f52734bcd09d1acb0ce4ed71a49729fea4e3c171f2341f7a7eb3fc254f8751ca8d701dfec7a109c1))))))
(br 193
(br 65
(br 154
(pk 7 22 0xe24fc2b32ca9119aa1e6e37b9c5f779ed162959b2a2bf9acba3f8f4292b1470c8794f643038411e8fd7714929ce413a433706a043f469ec0720b12ecc7c2b629037549e6b3aee719453dac950ca07521e85c1ea1d7b74cf8e1d13549d847e9de4baf093d0a37a19ed9267156e88deb)
(br 146
(pk 7 25 0xa9efce47237d7209ad724f33b45ba105a2e639a7711c2728d13fe4994e71ff8c12b3effe34ff8abea4d39c507f81a08de86848f396d24d4dab35ae7fb4e3bccc4ff3fe2f84439a786784e7413a73892ccdb256c33e93983d15e44dc35dd1d76ca793a5ca98d2badde66264a0882fff081c253c2bd9b093b)
(br 134
(pk 7 28 0x11445868d7848725aee3a649af373989021e1f8a54c56128b9cb3b2c80e1faee525bd212f16fd48ca0dd315c96814694c391599d2afa6392814c65912ceee23b0a619d03f48982e21f2f2bc2428e13f48e91e42f32684ca4a662c72d80e0d29d49ec3dc4539425e68a315a39a44f91e1ca12479b095b89e6e9bbb)
(pk 9 34 0x11a925a0de61f98dc6cc3d1591c0a7994cbb76d200c6485a2e745ae43b847e4827fb726bcd489be757894448330b029edfb1eca5144bee0d39deb0491737aa2684bff1ac71e682b2072e45336328e19ef01a23130049506869e55770d6e76fc4af0b48c2dfb2395702951f4f65b69ce88e2e34428da3c5763212a791dde29a93c8bbcc172b0562fa424ec72c82524d711edeb2ce391cec0777b544a1df9936250cbb9415ff1e1ca33d5229f33277e09e769327854c2a565973bfe6c1de5bce2c3bd5c9be272cec1cdd84a2e04cd875667611a902856ec52025311e1832a7cc523a67d3e4bb39d4bfc778e1596fdfea8396e11865ffe17387e4d40aec123d0cefcdf84b7136656444b2056e94d7686f09fd157708c5854b247cdf1354a7cc4d9914d9b2e3874ec01d2264187e6743129b88e75a576f35d4f8ceca099596de10ee0d29bcafa1cade8111b89ede632ea448a7487e296e2db15dc8b22ffb1d1c2e5d0f))))
(br 57
(br 154
(pk 7 23 0xf0b449361de338de8be5d35acc6adbc2f146f07b9dde7b458d662fe458f46e3fb9d4bc22569cf6b623c1745993fa34499acbbcf0c85612b6172de4b8e3f87705ce7b338c950b674ec6e6893c3bbc2b7af41ec3aedbacf8de768c71c87f6b248267779ec55eb)
(br 146
(pk 7 32 0xd133aeffde59f72c9b86f09349682171a2173ac489413ee09c727af486f0e569c13912bdd5de73bc9753e35d6c7ba2993c9bb5f48af9b338fa4d0bbc9e186d393e433a4b0a928457aef69b786e0b7844af72da984a2db76202f0df699fc94cdd8720b48aaf5de479fc228e2581187e43f29bc27fe1d647d12b49b9ebbbcc98cf0a298d040e298d29d3b)
(pk 9 28 0x338829659a17f9bbc61c7f68d7327f89096e4ff8a797aca8467d06e84a81cb7efd498713e2fbcfdbdd7a237fb969f98bc2473745e267f1cdfa2f5453a706b81687af1287d7acec192a67579d4bb03af506f73102625955247693702e2c8bef6a9edcd69d3674af1d9acdd1a8326ce8b86b2a35efc3c7159c59a20f73d6c578bb3e4d73ddefb41703b4e297acced5432db97941204976648c01c352699f825d705fc2e2784249a675d94c3d318e42304b9cc853b4e7685cd7c74ce839b0e5f3997f11ef08ee65219d7842ee2bb3fd79aa653276091d80ed3b89da63578fad20f2999cd66fcedbc52e76e19738fa69257576fc7673889a62c1e4df1375671c4c3b21e5474f84a2b116fb47d46bbd9dd8e0394c22658ca92cf885cc627c945bf0f93c91b0dfa1afca92694c5669d2694c5c5276631ebc315a3e520cd286641e25760c7c9970e09330c7619250482c3f329f486cacebbe584f3a1ca0c3f3399748a43c3b4efc227f66df845a4f619cae2818629df43a0abb31898e7366173c3948edf8a494c6133634e75bc884b093da285e2cfab70e4460947216bd4eb1f5941e929eb1afa58e5b5d)))
(br 81
(pk 9 30 0x2720abc1a7684972a5e1791d9d33d63a7b0690b9ea49bf788253151ab614ec99b26f6474d84bf654475d1fd7d29ed7a3b7edded573bc91c1a754dad9746f22b7a14ce2b8e177b982910bbdc55aedd27c42c1639d456f5cc14127c41609e4ec25c40b64418d0b89b0937a1c8855b8dc435b526095798dc48744f1a23c4f138deb63b09158a7cc6e4991775ab49716d0aa19b904d736ae81cef0fb64ddee2a22a965d6f279ec2768dcf4287e86233f8491505e4c78d364c1e543d6d24455ae6aee89e570e0ade59e271478b61e8afd0f4a46f7b8a80c5b5d27c4c8673bdbf64f0f49f1529118f6f348965eb0f482b7abcd73b4ce4f8aafa51bc2453ee3b15f65cf3a8edbf7f2cf92e85c85ac6e72d1449b3eef6d5dcf6f087a0381e96f34309238b636bfa085b3dd9f2d51d357a90de0fe5b9e8443ee45e210b9ceaa424f68ae254b32c9ee6f2ad5452daee6c5d9d3b2c856d7171ce84b62da3872237993d6f7ec9f5d8b)
(br 89
(pk 9 26 0x1e84a25ee0d579bf8a2291deba7f288ef66927dd75d84a4ef31ee9f09b9cf675de61eb7e916e69093b1ec9ff0875cf3cebb4f871c5578ede161de69152640e4250ccbc9e7894ccb361e9cf1dd98f3c7c21d877c404cae2b34713e914df2c27f2bae4ddd8f61e193ae5434634254faca6c7d41b64c32264f298d7e1396760947c1172cfe0bc2917139a6dfb6e27c73992ab3520cb9cd257c13ac66bf68af2531584c3d3db0e659b5dff36ac9bbc2477da813d6c3950de81bdddf1a23e449efd9aeff0c723c4dfcd9e53e713b691b628866525630edb4a662674d937e123845fb3fd3cdf04095de6d37ae1c1304ed6335cdfa0e643c2db6f311383db8dde4f9153dfb7f8ec2ee994919379a3f5c69319dedf04566d5d0384f8904bf98c8e5ed7827facfbf61489ff01c2be28a19693b04c30ece8e23be76b89b17079b4fe6b157b8b)
(pk 9 34 0x3a8be7d715fc336437853e43dd69c0b1f45b1e9e5bf4f13ec16ed916e2d7d1bb7675b24752c14e6569c68fd759bf618fa458f45774d7d25ec9922ca05aec7d0bb9d7d258a90cb6f5d8e2a2ba35760585c7d5f564961fe09389be5a9897726726d9604dfd668a6865613b5896da59116d72df92999c56c7409fd898c60a393ee7d21959457eacdfe60e32d36fd139b4fed3ace196cce2b31b9dbf60a044cf0b96b23e98cd66d693d6767f9ae1101c21e5ca6da915b32809f68b7ce43cbedd8fe916fd36eb8cb0d3e196fca93f3b3960b7399d4852915cadb55ee17354a9aeff16cca2c6b4f9bf469f436adbdb88435b6dc129aee245a34716fa65cf8453a46d1e9666db8cf9b96dee7f639ad642a1ee73d87e4ee6a047d0f5a73192226b365710b93e6d1db04a6bbf98437b2d83e2de63b4ecb3943b052287e652fb54ab914ca34f30397df09160a468883f1e8b632857af8edd18bd66a956d1bbfec73118d6da429de40716fc201e18d1f5c86534f07e53caefc11cd6b93d94a655c6bbdb24eb1db55a714c599cc5ee2b6b41)))))
(br 201
(br 65
(br 154
(pk 8 27 0x7ac72b6697fbd18f2d9447dbdd11eb2dbb4413a4587b9e5e86882b35ee23281cd6256884a1de14313745aed1aca68bd7579977f5b42f39163fada16293c47a2fbcb20ec5bf97a76f64323d5ee79eb63d0b9216c3dcb8a588075d928ef1c3b1714a2a2d64f601f4ba2e727bbc2ef0b38f601e287a3b648762ef1bc224cb6efd5af45745b34d1790fc1eef158a5393cf662079ed6f0893d04c7c08745cdc6dd64dc78e379b8d1e1befc8c851e9eb697395)
(pk 9 29 0x10605ffe444d5b290fbbdcd305ec1a2a29d53f65bca0bf98ec85478dd0d99ac577e93e8d0f91eff6ab9a81710fcd39d16c959dc76d2bb4d9e1692134ff950949f6e1d787044c070ac8b9b05dac6b91153fd3e21f710869179c23a78fcc7f98cb7fa3cff250567acde6b6512a447c11fe8dfa4c40f295bf2388d783fe1eacc3e7e80e9b3b338074235c344203b05fce2c4c18a7f9b93e620d00e8ff093648e9578393b305fc3a1e7872876c67ba93c30c6fe61dbdb9eb600ed73f91e422e217f91ee73d87ca832d8f33456ba53173b930f4554b8aee9b38abcec62528be18bb265d82608fb2b242ab2a4c78dedc6519adeed114a7807ef2cfe98f00f17f603b81f051e7ac74150f06bf66596dba053dea88b659d964fe42d2479eb0ee0f38470dee715cd8cec6d2b7e08cf163bff22d6653a74109f9b0944dc7a6deb84548a58c25c11be9086ca2967496cff0d1a4dddc0394a0922528e5913deb3bc7))
(br 73
(br 166
(pk 8 25 0x2091de16927b54f3523aff05cfa3f856cbcefc3a765d81c7fcd91d871df112366b62eefebd3d9d42e3a5d57b88ff15e11fcec0297d15aa172e81c03dcb68529b0f877239ec537ab62a61f54d5850a91da43f14f99ec760b8fbf8d73f8a9b974afea7b96c7576271d9483cfffb1ade355f7ae855bdbabd61c2e4fbf48e3b0780ed5ef0a8a33b2925bcdbf7dafab9cd7451ac3e7eff92d9fb2435b0a9adfc3f9072fd8cd1278fed6da39eda7b57b8ee97a525ca781c5b72c3e3b2927dc49febee33fbf4d6d2f27ee1d0c5b4f33d521f715dde130e8e61ff66eea8dbde125ecb29f2cfdc1e94cd9645c4d9c654813b11)
(br 172
(pk 8 26 0x52798778f14879bf2b0bc89653e6fcb6174f14950ec9c2dd9c13c814c7a4471bda4ffc12dc33fc7d27dc582dc15c9f8260d66937fb6fcb66fce9d5de29f31d9aed3a084ea4d1df8058714b3bcb28ac3f5eaee373a693b0ed049e291db3faa60f843b7ade6291da29ebc78ce4a50ac3ae5f693d15aa54c120bc23b18cf58fa115bb21df10bb69366ebb792587e8afd15bccd73d66d5d)
(pk 9 37 0x32eda6e0ff9ec920ebd0cc957e0a46c903c719f3573a8776d2f883b449e2787b7e4323f11fc9feb90c7d36b635e1d57c29138be1f5db3e8d61c8e415b4d8b7497adfafd96f2de0fe9c11f4d3947b3b291d345cf1496baf2cbd6c7ff18f6946bc89e8e2087ff98923fa7fa907dd41f7f36c28b69173cbd7b238dedd5bc3e36b4b1dbae7adefe71af33bf6fd4288813e393cd6b6259ac822b6e98a6c9ee365fb7e87d0ac3b1ff5389b58717705fb649fdfa7fd79adda3f8db22bd295bcd6c93a8dae7609fdba608f93d8f1dd92f4a7ed1aecefd1fff7146d3cd4b3ec78b782d28531f9cd648bdb297a74b336dd61c5b3b23bf7bc0f5ae8a7f7ecba6d4d8b9650a7f6386ffd07b3e5d23bbd153e6085648b75b2927c53fb1c1d6ce85cf5907dc1fd1a0569ff1c6e24f988831705f685c3d30e8ef08fea44ffe9fef59b4a807a90e378dacc6172a01ade8ae8aa77ed9f5e915d17b27b4e3df7bdcf7454f89fdd1fe44cbfe1f123876fe6ce58f6da41779d9876e85f1c9b5bd5)))
(br 89
(pk 9 27 0x1ae14fe85dc2c573f9c53ffe7f938f08ac9fffc137f8f3103ec129c3a3876ff9ff821537cd98f159ad740bf857ee92eb3e2abb5993e9bff3f9cea466bcdf5311751edfb73fc7af8bbcff1727d14fe766d0253b7ec5789f52370e72dff043b2b3c3e6c793e696e12b13968e79acf91e4aa90ed829e3fa928af09892c0a434793c2be2da15a1a298ae5e169378da2e51eb2257ba6d9c815cb408065c637ba68a31f9238ec9efdefcc3b4eb791d367577ac8ab8835e5f68defd4535cf580a8f259b5740e3fb7e37edae20d1d779fc1e8f3da28da7fc17eca327bdc9f6909b9cd7eb89b1bcfedf8d73b397824f0b81c3ef23f89975ee4fbf66b73888df939b45426a456293ebfba275cbf792e8c52d7739ff4e76ba44f6ff3ff4b0ee2f09e11f370966a4ec9b0a8f9fdbf478b)
(pk 9 39 0xd6521fbd77d5773b4846f34514f60a6cb669da8a68b693b9eca035b7c2e260a08ff8eef14f99ee3dd65dee5b13b2260cdadade853385c6dd51ecc536b26af9bc25457a6d6fc8a4296b247c2e2422a784debbb121a5b29d1f987a6716fc9059f4dbddeb0feda7ad838f1e67f5bf1cb63e09d6daa63dfd821f0b9d81513d54f843223e8e96d0dba636fdc463c1370b8ca4e7990a9713766cef41306a76e314e9c63bdb2294f1b8cb4173c562af3050636e524f1488ae522b6b7b1e69c83bf16fcdc5b46e9f1058f293b039224fb74c67f6a87cb60fe0a3801e6d662b13bdc9fc17387a3a7acd736ae9e11bad936bb411058c5d5993cfe8e11ca9fc261541784859ac7d1f27c6ddf84fe621a456dd331fcb7bbf56f2398f1f67e1e8a88567cc2715f3a91fd8f0fc393b8b))))
(br 209
(br 73
(pk 9 32 0x19138edc576bb9a704916fda5c40af3223d516651f3dc309cdd2cccbbe1e0bf648ad84e764d01574f5a398286e25b26b5860f95aadf974d6ef4596c7a431d1dd911d82d21e95318f20e62c198af6beae5fb418ae1959712fa2e2ab94bf098e9a81319747b15d16012e8c17470cba29d72335fa5f7f65b26987c70cbd672d17bf0c9db551c865736157fa187a4fa4460a3f935aca9bccc13566ca6fd9eb7391d880516cea0e6c576a936640b03ecd59a21e0b9c0b132e97e8126c7a48a7da7318aca6f346fb8641cadb69a4b6f09ce742763877436270b2a191f2447a23ea983366091d3e2d87f7e13f98c5eb6e4326dff664f07a349bca3b0539d26ff608a99d6458f68bff473d6d390686c70ee4d2dbcc9e0f45b5cd2c4f0a2db48bd538fb8c6ff459eb6a9aca8ce4b2da768eb1c7a826e8474f9918f22d73d69f8f6bdcda1bc8b3e477bad84fbc2fda9232f5f2baba7e1dd76f7299bff9e1378b09686d6546e83b9122b69a37e75c196c9af25325b18f70ee2aff6fce10e2cc989d67acd77f936de36df4c70ef84ec2abb1bdcec3bcf9a9)
(pk 7 30 0xcbb046ae85491241a1a9135c1ee245a14daf5ba37bf6bccff3906d7c91852147c812173a2e2bccaf20a39ec6be3837a11722ede22e2908d752545212e72dbcc1acbcf16c3f3b0c6c90e2b6860c35b1b4eadee7b85b742e8f1aeb29f0a8da1a06b5b74b67b15b3e910a5afdc76c7d51b45bb26b6e98a142dc8a135f739746f3d8abddeb))
(br 165
(pk 0 0 0x0)
(br 167
(pk 0 0 0x0)
(br 176
(pk 0 0 0x0)
(br 181
(pk 0 0 0x0)
(br 89
(br 217
(pk 9 26 0x4ba4c16e099b0f43b4df84c14359b2a298d5e8e691d9d02e3f72239aeef6ade7b0684bdcabbc65012388f3623c3784b224d26ee5bc92ceb8abcc25de6bbc2c79c6693b4f815b21db33468a434f4f92d8f2ae27eeccbebabc4f9d9e645481fb2f588b64ecf6c38b987e27ad0a04ef56b2cb0e0259b319fe2031ea293a4fe7ac65ae13ecf2ce212d9fb8c3c88c9fd149c9227b45358784a9b192a0b83ce81e0133b4e7f451f44a6bb25875d8d7caa438c2b9dd7607a7dc47d3d8edd70766e9bb2c907aec547c8d10a650d9fd2a9c4a71c6e21af929fc8fe563f93934d5f2e33cb5dfb2ed367b42b3ec78cabe28320a8e373f899c4c68ac907abd65fb092cbf9ad6fc383e4df2cef07fcf704e74a7d64f61f3763d36b90f574da5984e2e090fcd937c4f09d04fec0fff9ec3c6ed707e29cf1d7f1fdb4090b8cb9e6c027b339ae6227216bd45ccda59d6f335950e83d769b39ca93ceb8c7873aa2bf619af1b6e4fd796bbfd48743bde1f3b8b)
(br 166
(pk 7 22 0x7df50cd7b7e4b9b046444b6fce83d032ebf473bfe1c3376750481c91294f00ffb11c9f7384b4bf61552718f5fff88743a2e7609291db0e61fa613ddd66818e31d712e9adb43b30e0726f89fdce38cdcbad7)
(br 136
(pk 6 18 0x97fd9548449ee2bb834ff0383cf0dd81259529f2eb2ce72761c1701dae3fde17995b334829b44f9d)
(pk 9 34 0x15eabe9f3de92782f6f3b5924fb89ac6b81aafa1bc383fe298eefa9496b9d4c904fc1cf8de7b305affd22757da1ddf50c9afce64f138d7a73a443cc1fd95ffaef182647c07e19903225fa1337ff433d9d57a0faf778a9751e0e373aaf93c1e6b5e94c3d787fdfb870b78abf46fffaf35bf8652b7e84dcb12e90f9d859ff9913d3ea50a01349ff7f1bdf68ae4b738044faf5c46f0f5226fa4270f1d7926bccc433e13fd7417747f4ffabefa88f851a7fdae057cffea4171940c22b7acd82e2fb50afab2eef0f9d9fb8767ec9e454f2d70d3688f1e5572fa3c0abd5defcd187f97525e6d3bc2dabb91c4a3fa7d22fd1b4e8da4e46d3b27875bf657d664bafd9ae15c396457fc1223caf10644e57a1dd57de587ff07803fa61dae6e5d778ed6d15045ff488f04edaba563c8e1f93f7eff4d8653ee8c63e5c4ba7fe1c916bc330e1933ffa2faa141a4f846bdc43276a0e0be5067fd7d29870e115f97019cbc78a9b4c3a14775ebbc5270e1e195c667c2eba818648fb21fc9fcc0977e95e9d8faa3cdbe11e147b13fd3c0f3b43bae41a4f79369750adf845ebe4bf78207))))
(pk 0 0 0x0)))))))))))
(br 157
(br 134
(br 172
(pk 9 28 0xdbc7a194c963692884de5b1b7d7cb58aa71b49dde637a192d06bb792df846d631bbc27425e68dccb41aeeee59f139bb8ce3360b36d28c6f8516616adb8cce36adb110bcd8f295a16fccd8caa761da8dc8c0f470974e13494856d8cc9aa9c46e2e8ca6bb92fcd023a60e5b2169df523e52c8b9b3496e8772d578d4ca4a522d3507ade1cc3de98f1f5f694f7967fc5b322de883265a0fe2d3d5b6f4d5bcdd140c5f2cad5c987d23a5953129b94993de0fede59752cc53ca9a35d3b8b4c9a332b68e3a47d32d65b8de675778978f29346b91d29895d63fd69ae4b1afa474a5725326bcd3d4fc6a6d29bcdb6ab77bc8949a6e35cdacbbb8965ad2291f9954c0125293662ddb5dcab2d3a696fe107ed3a73283b8f4088db577169294c6d6e63ecde6bf3b)
(br 176
(pk 9 28 0x3bc7193b8beb797a1e8e6abc7a1a7876d461f2e2538785e57a7ad13c1fcd3bdfb033288e3d09acc476afd1a8bf4b7789e58f6dbea39bc568edd2dd17a3466b8c53f33c9acd8ef2d9399d565adcf18eb564eedb2d785364746a28bcc97a5207cbc1fcb99d0c676adcb3471aba8a6ec15c47a728dd35374984e52db55b759dcc68d694db894996908f75647b6dbe41cc6d4c78989589e31b82a19e569b371e2a7df1e897f557083cd4a4de686f099cd71b8f58f570dc8b62883b1691ab13af8c9ab34bf27769c4eef29b9388c6e45f1074b4f1acd85f23677215de5e5caaeca370f54e5a2782af5ccd262428a47914c8d66cbdfb5f537ab03e6712b29573af94d0de605f239e90f5f531450799d91146a1e521ead97e136516f4862dcd5a4950d8f14b4897c23b3c2727beeb13c1e8bedc66ef72d947619a9096184b8f271949caf5b3c266f31d81eddbe57bac6fa73d9a7cfed9e35eb7cc9b6bd2f5d6f369c66465e8ec5f6d98c256e2f3519295a3756dc46665f09ede6c7b48c9ebad6734e7bab6d)
(br 160
(pk 9 33 0x2d0f593f74b8a384c4a1ebc29b5dacd945ef1afa41d72dd2e322a78dcf1e9b264b754669376b1cca369fb4fd2e3099aae49dc872d5ea6d4917d95169311e6f22e7ffc6532bd3b023fd32e28aea1de1c7fb75e98c22c935bc69b3dbea868a536e92de675423513db93b83cebb2ec9430bf74d7df5258de1ea29091c765308b0ef33a91e66ef03d785499da5ac96e697b0e765f127723cebbd7319daa4a3592fb59f0cc3ffc6f1ed1cb2871cc8fdb005c2cd6378be63469edb6bb7561cd25b147391f8ab85eb8de75ced6498e6c472936fde69dd1ba116966dfccb2656c278af64cb1aef63505a14b315a7566a346a8f746a4cb2f2854535a349e76b4fc4265f86b7afaa7b3469ab243b93d49bf5ba853db72287af0cd9e4de07a38b4df4af576b781e8a43de86c7b1)
(br 182
(pk 9 28 0x1e11db48f67d292fccedcab32a49fae29a73a1077563d0787632253dbc647a15ce439487076dd68dda69334b9dacf25ca69bc5c6819cc6e8541cd71bcccf2a4cf64d8663e6ce5b4f8517fcd25a96f329988767d4d4d6344a41e41828d53c33f18d7dfce43b70a73cd4c6f1bf844f2d4b3c31435b9dc8688f4d71ab983c529e37428a3ab91ad247bef6207e5e815dc7426a4c32cbc0424c948ad46e575cb2e91a9bcdad98f01ea95ddb5de39c29edac292a5cb622237293a0f7283d2f0d78f3a31ea98deaf9c6930d6c57a37be8b5484e3d651cf9a29e3d0c6ffed4784e2e6228a3a1ed4e784531e919b342276524c7946e58bfc22d1ea9345052f4b6ef524ce7592d9460e37929ecd5db351549b1e877208bbd144eede6c0117eda0a76a30b3458f028ae0ddadcd9f5199f672b935778c6f65d25f60bd46ef2e33ab1e1bd8f21d0a83795fa294accd48c4e9b34b14309cc45e6773a6d0cd534a621b1f182573351ce930f46a767f89cbca61cf1f030bc25115ca685f7ab7fddf)
(pk 9 27 0x5189b6b7bc45eca7851f7ced1abcde16914794ebb66523ad97add3a7ae2d1ddba713796c667623e9230fc41dad1dc5edd199ac4ef32da173875ca5b39e9daa4b9c838bc35eff444445fd321d800f8a0647db478cca33b401ff97e5f1cdc45edc013fda816270ecdfc7b4e538898c8bd3c40d87e36f1b8bc5ea3d9f2e339aa711fcec79da18de5ee919b75e6627693c85b4db01dc5ecaf824a8cc9e5316e137fa2769fa32dac0cd3a71aaed3f8b9c647796168ef7c63d09da5247ae446dd42b3e326aefd6e088fd2f7b2a73dad9bf9f5eb998f47148bd49a29091d379dc5b5eecd073624b1d8dec3bf48e7ebdefe90eda51411473f4ca6de6439443e329267de0357a8516d0b988c6467666d91e7eff9b6eaf373908f68bba71627799acdc9d58cae734f44dde66d61c6f3116e28e3375fb5635bfd0bbdec47a58dd4acc3d0f)))))
(br 154
(br 167
(br 172
(pk 7 24 0x5cb55eb7d3aa76e317d5ecf91ebb97d8949dd352594ca5da9412e8dcec4d120e467d909f08eabd7859f078355ef3db03cc752af5cbc29e784e78715ee7a4276925ab8483bc93d5dc7a8ae6720bcd7af093c5222b4f099)
(pk 9 32 0x2e5d49a3b3c316f482d22d26b114c9c678f45e75fb2316ae5ea8c1ab1b22f093b47bd9ad2f195cbd2123c3c623b8a4b2eb45ed10e65f63d069d41ed9ac46bf1b89d7c3bbd73b59f0e652c549a060570b7aee27507c5e719c82d2ca3b78424a4d5f7c213db99689c5ad17846b33d49ab88f1dc1acf9dadc524d1b2525883ca497d9f3afbd7713b43ba28c68faf083904a4dd943ab5bd229d8ddec5be13c6d139cbec829e770767c29c82436466bcbc23798f98a4b11bde36ae1dd0e0a4b9b11cf9c0f68aee3b209f5125d3d8838c7ceebe315ec518937c3643b9999c29e4519e1c37f0dd8b9758d07707ee8a44a1d739ab94633b361d65e65365435dc5e291223fc2359377cb2c959b7c6285040d358beb4410793dbf493c2f626988dcbc9c2d63140eeb74866bbde03de7795cb73209de11db497ce68a622f1d54e33db19c2fb1a935921d771aa08dcbd942ff081a5c97a91776a2f787ccca522f3561de6df532e86e4e760ed3448dc6e76110efc2522f5a37389da2f6e871b73db99abbc6cfe90bea4c12a5e11d92cbdcf9f514b44bcdd6aed257993d87745dbc7))
(br 169
(pk 8 28 0x6397ae60a81dd675cb8c66dd121db75dcc7a09f5f35ee7cbd850a879ac3b6be40dbe2f657577133e1eb7971e9cdd3eb9fab03f2e6515c93cd886e5246c7acc49904390f41391f84c78ee7e83206598c79f1ddb35529dc2cbdf5c9667c144bdd00e4091b8d24039d56f2d526d1007f5ebc49ace8879d709588bd1e1cb3165f083d1e2f3eaed39834660ef9f20877562ac7bd86481c272b9f2d359ed9731d22940d92a4c732f9d41e0cf1ced5e7db5714810559482c6208884ec5772f81f660ee83855570287a8a6b0eef556331a3bee4dbbce37ef4dd15ce5e85f83768a99)
(br 188
(pk 0 0 0x0)
(br 172
(pk 8 22 0xe6895850a0f2d6f90a610ea7b4e65a084a4e0a3d392b70a30355ec2bd0456a1094a36fb0ecf8ee21bb522699c81a49e50359fb784e37d6bce3c486718cebe8502b758a161d6f10e7c522441ca5d3303592bb5bdd1ab5c99f655599e0ef873b55e0f418ce90cf527507acf8433b0bc263c434f44494d0a5d3515cceb31bde11d230e59287e43f84e593b1e63cbe2d3abb9e137ae41193890c7cb5e9a367c246f6cdf26e5f663c8cbf3ab2b0e1c848575a55b2d646fd255a09032cb3da7371bd8f4fc25a48223525596a107709ce64f49b776a763994887c790a55b9ad2ad4c52626655918faf96e7d448d4762e170b3171b916990de33e1f3)
(pk 9 26 0xe2d138b3e75c1bde119941966bc3b93c0d34fde6a138e590f5096b599c8a7ded2c7b66a0d5c277b73a98dded3b55e0f4b79d814f0b59ab90a0d49b4b08471a2cad0d184771e137b2233aee7358e361cba8d2127b984a18d6a933b38e92dfe103728c6d5cef689048dced940a3be39c4c65709ddd84a579d84ba2753590b25ce0183446f4d239c7a06b590aa763c6be49849f8d5e126f1bd29673e1ddba8c5438c68c4e410d1b7a91d0e325b22d4f3ae768c631f3895d4abee7f5c4f051c9d92cc1b59651e648e35bd7d429d7ef12ced3991e8a1dcebbc6b7afa5269debc864d378e70358d062164a92838df6431d95a356ae1dc33926f19dae8b1e75ede128284a8f3a886bc9e11bd0d3b563d3f5242364e752f0904eb778773ae873bf88a50ac79abbc60d5251a4387d96a2872318f44e4102abd499ae3b1)))))
(br 126
(br 178
(pk 8 32 0x27fcdd6feae03ff28dde6139844741a0f1bd5f2904a099d8755f38198789478de19c535c9b09867109c70ae339d6c91bd1a1ff94519f4871f3447e3b285f5a3763cd9a5744719a0936374726976fa1d3499dc8dc3411f38933e226a3e26833193e717acdf523dde59a96e7d01266e71bcb7ca125859b5db65c5f2d2fcd71bccfe63dd9f5247191ec93fd46af61cea3ae3834be8aef59aacc2133235db642e762169cec2c5c4bf21d0da4badb63b3e23097fb2ef82f690f238e33aef19cc6f5967d14d70f8125ffe4b2136f29de5cb7bec1fa91ba085e6db73a119b92dde0f069ab9087ece11bfd15e3293265ab07d0e3773b285390474d733a680f5cb5f308c12737d556de6c6d8fde6c40f5dfd)
(br 182
(pk 9 28 0x31df5431f5dc376b9cc66d594963787e8a17fdc59b5d0405a907f483c2412b919a1b9f89493c8217f923cf2d2c6c9325aabc636b3cf4e83e5f2148fb9349a9493d5eab35bcf4872483e3247a776e04aee539c3c4ee6f03902b733c25e7a93849dc3b6326cde79b93ca0a1a68533717fc7b85c6e63e3b65715dc4a70ecb8d0a424129073e5e32e935ae47b246f3635f1fffbea4b73a2fe874c92f0996874b32f309e596598d7f4ed14fa9f9d6179cd2c3bbb9a548de6c82292d7eb6684792f189024a43f9b69ca293787be792df309be721df37f4949b8eae5e6ab621961f1a9992d49452ed98163786bbb5ed3390cb3079ce5fbc83d725e6a69c7e41b3b72e84233434d125f7a4062fd48b31d9aaa76cd6bda5e12e1635bb97e37412edf400db98ad18a1cfc4d352e8b4e9059e166629e8ceb482dc96bb8ceeb1bafc24bad5c1394196ddcc4d335dc52c42637631d9ced7338a568d7cbe638b71d8480ab4c4bbb51d9b5b)
(pk 9 32 0x5a0ee17c2f9af45e5d129de323ecc78cbd7abfca48f6e17e954e610bdccb4c43aed905a4e66261bbf38c4ccce7fe38ea18336dbf48e3a866781b2597cf8716a5ea3133f96e81848bcf185e6e24e29a6883f0e5899f9c630c1135ad524622fdbe9f71a26619a3866d39f5b2f45b6ea4bf4ed4291ce633696b9b65dadfd46f0a359bcb9efaad98e66af70b5bc8f11bcdfa961c9a0ad8b6d462d62f091991bfe127f523abdfac91bdce841996ade1cf2622f358a71795d9ae5189ae86d3562781c38eeae2f0277c926b28c74617399093e31983bbf9f0c9bc8f06fe2111978de612437a09a90eb884c25e3f738e483c09b75cb93711daf48e12d2058f519949463931273738798e496503f637607e48c88314bd08376a56ad8af1c776bba6c0fca3207c511984beabef)))
(br 106
(pk 7 29 0x1664a2f4de3db260f4cc4b29f9b4992256e5587ab57a4d996c1c4103a28c77d8e32844a0f11b9da4dde65a12ca72c9cb6d39575ea906682d65d18821416fbdd8e2542a93743690132de6ca258979a2d5b090ae1e3fc7df12e88da74df932a6d7a5a3e12af4a62320e32637b0c6cccb2ddb04a6ceb77)
(br 118
(pk 9 24 0x1e125e598dae133c8d79b649c5dffa1281cdc658f4331f5ed983f5212e903d79b7d1556ff5ed9b4f38dc79de80e9c052063d7f903c91226eccbd1e967e1697994b4a3a2700741c26e590b5a0a7c271c7b2e00c3e336ebd0d7fd7583fe71ae49397921ba91e8e5af5e123e69fea9c96e5aee33273f4ff33123071d03d9b496a79669b12fc27b13448749cc784ddc12bec725f8cf52014cfc7990d7ab08c0ae61eaee525f8ccc21a08f1fe679b24dfc7a6dced38480e82735e6335e9d6d3b9de4b6c614c1a0a4f1f5e465be55c07099577a635a2d8b66685fc77e9ce462df303ec8c0e7e90fbe33d841a398927594985ce5a03808488801dab89c6646525a6132cc70b8399fa7283d5b1102a92e588c1c8f85ab6ab9df031ba13083ec6794d14a9ae46b9be3a28535b16c3e4d09c7af214edc5b379b0921335584e95b9492bbed1249dde514b58f744e3a7fc6e1a51ebbc4981477936552515cbdf1a2638f40f49cd7df134946b8fb1ae0a47867871ae139c6e6139cc32d7019e13a6f9bedf9c191c6d76391e3e0fe7ff4694db7182349a9d5c2abc92f)
(pk 8 22 0x20bcc668f8f5394dae46606b143784c1f719fe3d3fd8f792b88dde63d84795f90465dfa41bce63c777d4662b91ecf9ee657aae5fe0f59210fba5b9946642fd4f1fa8217ebc9e47b0e638ed394acd253495c8e9b1b91934a65af09950e4b34e3b1e25f9956c4c7610c46757cddfa75258c7cd0b5cabe7ef912653581e8fcfd6e272d650d178deb94d88ceb84b8e65473bd8f1204a1ff67f7c79b387ef093f41078e8ea1d4f1a5dc6658be0f629b18f2b0e10a7a5b7c4f2aec95c7982c75070932c80c1e39eddb0e4f1130fa437acdc896461207))))))
(br 117
(br 146
(br 115
(pk 9 30 0x402db0c8cd2b3ec0b7466ae3c3eff653fc96571e7a075a7424ff1c80b8af96572236e659ff7d007be997d7089aef77f8f684756b79398f18f3a4ed517edc5be514cb0e50cea12018313ef1c3a6bdb0c5baff6db0ef2767e3a8e8eb8f4341711962531375b0467b9d3248bbfdfaab23bec96615b8256fc4c90eb5c7c7fb77bad93f12905cd346276ab978e6a8afb65e2d04eb48c0b1bc276e12a7ccb096ee72c49d3e8c4b7b21d725f5773d9964b5f977f2371f81f233a5dcbfc798f5de7e6385dded513bc8fa4b72cbcec17039ff37dffaae22581c856d236e9c6f41792f55b6039982f060bf4c1c8393341ba372d56ce0bc5c0105cbf54859cd7d9d0d76dea8fc5bfacd51d60712128dacab2becaf8f0946b872e23a575af22cef96daa1fa0df5bcb12c80ed58601d64b6e9bc87e831d72f21dde3b19b759f6485d8e17ea82fb6dc0fc668a4b6572dee759ae116399ddee25ec39b50cff5917df52e34377b0e8579639b45c866f3fdbeb46ed5126e99f173a96c1e33db5e9880ecb91)
(br 109
(pk 8 28 0x85af217899336757783474ce4fbea150395eb7e4cb3d9d702ae5033a9cdefb62a1d411b7bc2ae9c297a5b3a8350a77bde48cbcf956c73696d5eef2f1edde9e0aa0f6475f01d5e5f6cae9427e99b649848cb531d0af8f09c4c82e0e13c46c7d587275428d7c3468fbc54ef3a5b595a10f970532f734910a559ca9fff7cab1968213b68b666b3efb4274f1d339af5479856a9b45c3326aacc2df03692d7027dfbb1f7e6c27b24fae49bab157be7413950aad6b9aa666a97c3ad626fa6fad9f2aecbc8ccd7221f2bc6bf75b62208b765fedbdd0856b0b849ecd55ff99f0d7d6fa956f2073fd69490af787edc624d7af77fafab901c9eabdf13f1cff1f292b6146f3c4f3d0d5f54926d041e01f3eb96e826d6c72ac545cb7b7fb)
(br 167
(pk 5 15 0x476dbbdee75f54e13e312b6686ce66743524db6e354e67094333)
(br 103
(br 145
(pk 7 23 0xda01cf727d53780e5a518772e30a77967ca9afbea05f3e6bfb657b3e6688f17a17880743b1d0c62ce38c286d03a3eac3ad51f06f0d55bead717d03a0cd63b3d8bec84f24ce5849dbec8a57fd85e7c03b4659dc67bed97d2ac732bd8daa4b6ee4ef2fdf)
(br 169
(pk 7 20 0x385f01daa4faf41e0300f56b90ae2e1d8bdac6bcf957ba399fb1723c4e74439d174d93ee2750d94dcb3d93b9d709806b7c51223b2984d945e473aad38bdb558e2acfa2ef8b43a34471bcc5f3ae51709aee12f2c4e2f1be778e120bbd9be55b401e6c768200f360d6ea067317d9f452de2fbd83c2e6d1a2ea029d8b6f4d61fc9)
(pk 9 29 0x1cbfdd4e0f7da7b55f24dcc1a2dd9a1d29b8f935e849d5b742e578e7d306ea8df4dcf9ebb571ab56d737dd3a57c6ab9b3e6b97ce5acbc8dedd55ff8ff7355a1c7bacbc9aedfe596a8c730b473df23e6c74da5f7bc0e7535d8e55f01ffcabb254310eeba533d35f67f7cce5ee2a4fa95f37d0e1cdc1f7d347edc1fd714a752be36b392af7c0555b7d4655ae309c29e0610f56535eac7546267b91cf747ed343bb7dab85c37afb6b9e48239d93685f1c7ec0e8f2acb8d53b759f430a723d4afb64c2ffe0eacb3a6cf5c9cd70ae26b90b9abd198ffb7bbfc6e290a28c8aafab40cea9179f729b2ed9ae2c91046c85b2479d6626a957d4b5acff05ff6d51f0f5f7c22056e90eff5c85d9f7edb361514a32caf5ba1745733f6ff4f8b5146c5323c742e73596e86f1d383ae306905642e85ab5c9bf148bfe1d277ec0e2d5928d72fd86d8e3937527d66ac5e0d8be285fbc3e1465faa6a9cc36d749)))
(pk 8 31 0x6f80ec71d0073378c76ef87c4565ffa09be1a171f50637d040a171d2f0cc8c13272d7b876ab0dbbe415a0f0bbdc039541a7e4f81a1b3a006298a7053a5804b4c915f27516e3a089cab6540c034527cea23bd91ec77444ebddf1d7bcded8713376c9a8372ceb0a7778f676dd595789c6f0b89156b42e4a45670cd370c2bb0e5da6cd5b78356505d300edf252ca7c0b9d862981c1ac4eb36b757a33079d5de670ba1bdd0a7b27eac86df2aecb5cef7469bc703a83bee21701c68e3b463be2b93713ad6466dd0bbdcbc855bde47cd64d875ed8e6b7b9b42fb6088f6abafab44d81cb48edb2737d6f37dec8f069ac2e6baadba3327d72ef0f7bfaa4d9bc3e76356e44aab179ec36276d969561)))))
(br 134
(br 115
(pk 9 30 0x1bbbdb842f659ae76670bc7dcb21cc49f4685eeb05c760387e3a114b4fce232c7b79ff324647dde375b6fa282faa5e71db72c073e82f17252160082c2fc784c67d8f1dbc62e2faf4667533bbce65b6faee0beabcabc74b44a1d81f2803f580fffb892ce3b63791b1475c0c1fc90dd96b6df39baa13900c4617670b6dd6978b57774cff6d8b8969f16ad9d67667db2804cf5d1b969fac9575ebc93ebbae5aa3b132c96dfe8abb81cdbe22eb7ba3670b75775936c0ebece6fac664fb09826763ea34c97f88f966fb13bdb91a716e5e01c2faa715b251c82608dba34bcd5caa40ff92d9030babdde8b7b8395b0fd6465c7dbaacb4d72f2163c97bac2de3b552c0716d4beb63c3c2f1eebc1f4a836505d0ac38de8aef459b4ea4be235eac3f3577e34aba7e65bb994e91a1fce13292989c7dc1264a0704de4070792d5e9f32a907dc6cc308c2fdb17e12f6d0a3232db6465e378b9ff95871bea9971e9fa19aa4a1b91bbd870fe48df7c6eb6e584a9f2914895b607098daf2237589)
(br 124
(pk 9 31 0xe99285cf24b6d9d26c7534eae39346334cf0ec199c05ebfcf982ee99f49b1f07d1c1fdb6fa6fc83ddef745b1cdaf30cd3b5247d5999e25e20cf94dad86d2533998ab9bfac17329976cd7e59c23b0fbccda4d5c92c0b5f6e98cc463e99d66871b5c49e99ebec9a25121af6d363f0dacabbf2cee47468fae9a92b37d6418961c12666799c4aa62bd0eef192d87c055a678e8fadf12aa72f05b0aef2998b7fc8f23f144a4fbeb45b554909861287212bec9ae99cccf33a1ee8a621c1732119b1f5e662195b0cc48954926d90ec1077bc569891c5fbe730785c856e9962ff9dfb348ab2a3329298e026ffb9c53e3fdcc7c399697c5bcc0fad05cecc8abdf2985c65b424197e4bdcb4fd9727e42c1e51d77c7417250745dbe4e714fa6c3e124731dbc78c5be7903f1969adb2ddf3b009e45dfb7b978cf0fc94272316deece3ab93c184b1a41890ca385f367933988fb7)
(br 118
(pk 9 25 0x3f63c1bf2e63d0e68cf29f6a8022f5621c8c6ba58264f92cd7bb8524bfa80429c331f4ab32bd3e6957711938ab27be49a235dd72793792c4e669b6a63290e272ad4f92bcbc4fa5ad18f270ae646c43b6c0729fd9fb15c94f23904e5a178b80803fb0fb714bea5325847a2b69694ed8da6f32fec335b35c174f9b7aa19d98265e0bf7914ef170395e5dc577835f594c9a5b4f1480e2505f1e5a4f9b6dcc89eb91f3a1adb795870d88c03aca990a3f1d45c7e5db65c366db0e78e154ceb1187e45429d1cda2298347da4b6aee72de5b7662d3236a284ca65b5383635ed8ca2d7736ecd8eeae9f32939764513f8fca694393684f66bb8fa85294f36c7d0889cd67b27dc5de4a2cd539349dcd6d84e3f09c8c36b2ca65fddc4abb17ada74e6f16e19639ed92db32cbc23f6cda5b01d17577c2fc9d77178bedd6a8b45c5aa62d4b0fa5246370e5aa1745334d5458531e6f12ccc4db96785336dbef8ae6de3d946da8ccd27a5c6c90a70bafb6cd1a31b1989)
(pk 9 26 0x61cb3fe737b9b5de650dac49a4a2f23ef862e7b261b6ace7f52ad3e7592c736fc590afd8f98fb34f217ef89c47a5a2ceb23ad1686b7bff77b7c77a6bfc943f4937c4a6b87c6de8d5e4b12d68d80592b0eca8abb21cb48ef2073f647f987d0b80e45ab4d90e0df98b7c87c4f0ba39906c4e24273a2962fbf6124389c8932695e9f5ea6caf5e8bef609df3ae6f8faf25c66d358cb4da1f88b30f7136b109e287c17369282e8e3da6c8a3e57b3e2eb317b74e9e607db09f7d66db7ec2efaec93e32f73aff6772532d061c91cb352bb0788d256d978624bba17f92c99cc47d5e639ee08b5ef8f60f7ed1e45ffbea31b90c49ec9b7e41d334ccff63bcbdd9cf2656cb30784ada0707c62b66799c03593590b19c97884e67ae22f9b06fb2cbc2247129acda41bc93ed9369a3333c29c4b7))))
(br 154
(br 118
(pk 9 27 0x322efc84c8252333549d0e15c7212639b68b569a2922d20b2e17ab55f0ee57b55af87213b6c38ae3799a45532adb8f6d50d1d5aa8f0dbf34389443dbcdc8f0e40e7d643d9035ba3793d3f3450a8b228fb01d6f118bc27525eb2d93a4fc521f969ba1ca6b63c6b613ea82e073562814bd2b9ac1c97ab651a14c364d5c38073715dd37b0bab04fd639968cbdb0bb2f91966fd216aacf18b9b8b5e31d178ae5b63f48ccbb37ae4c965cdf594c248f26b3c2cbaef41aca29e38c96f53b2cb9ab8990ed21dccfbd734825925190fa74db4283534463597ad1ac65b64e54ebd5b0abb72f607922d45b1e1dc1a1384b8d3f5789df1d7712ae6284622b3d4954e4128dc2c5f64ea5b0ee0d088cbd75dd5f16e1c37935eb9cd6e1b796af24ca3be44d658462426b3c366e6949c32db451c839d21199eb7a066e2d52127ae4a2c8e41a6790ef5c464e6d8ddf46552bb99e12252ddc81c2aede07d5df)
(pk 9 29 0x7690b89bb65305d93aa72c3c9fb4a26cb349f89e34d5591e813eab1e7e172d59ef31fe4276dad82563f55d37907b6cb65bcf0f65f88c9dcf0fc360b0ebb20f4fc668d0fca65a8236dec233d950a84bdfd107a416ee5cef17639deb60396ddb286a7969a20183d9761c0d7523de3372a06991176c645c7baf0ea65a43babd6c1dc577c6fad8ab3c6793b959a5395b0b81c77adbc60d150bc0c6f869eec8645431efdf1ed073bf2e06c0ce8edbae0b7de7561cc5edb6176f80e4f8b0cf7289c8c2a1f5941e23270abac4d670977cb564070ccc56f967403b9675c2e1175fcd128e3208aacbd90700e1745a78cf2719e7bef4fede7102fc401e5c5a060d153551e41372d82e23db8aaaec9aadb228bb4a59df396253a16f966622e930b9354e3af2b28b6f9a45bdf12b734eeaac096e33c7034b6648d29bacdfcb85bcfb5a17ef1775796cbbefbcb1ceb5965cb7bc2a2e6aeeb6f29788755af4cbbe53791e30ddb36f1c41626d84ee8cf06af4240e067e4e6253399eef7d6dd268dec3a0b57cc12ef9a7c7642701db80779c58336ef2db09f4b1c6e1a6e978ddad7669b92c9de679e120ce7d95719f162c19e7f9ada9))
(br 158
(br 118
(pk 8 22 0x3544df329374fc27e5073361b3743813f2fd0e48c4d80f572c928deee1190e14ec979829c736600226579cfcb0e32c927896aede0ee3884767e45f809366d666515649a23358fca626a6c6cca9e6514ecd4995d64db71ae8a1ae1a4ef64948a452338ed80dca6465a93892addf1d6240d57853990cdae2f81c8f37f8a0664ff8260235c4a2fb593630a06ff5dd9675d91966b9643393366e5da917c136b779d7e413eae37ebf55b635d038b04cdb4501f2948956f3c00647943f375dc4a53a4bb09ade79ca740f4269e03aac4ab20d37089fcb6577f3de657b7d940408d98953b967ab8e88c05a917705f44c924839d24e358d15e8465ad395773f494cb67fd8e6df9b55de8b1b86de12055dcc84ae78691632b2d2658f46519e89d17)
(pk 9 33 0x93a609896da2b97cf308170d61d8f74cd6b9e7afb1a4f73565c5e64a3340a5333804eb31e4ebb01a0a9289b964be785c74a75f9e6a44e197997ece438cd134ce123ed0cc7c19fec7aec4e86fdadca3271e4d892cfcc1fc1a18e786bcf283edd66b36cf3ca9b2702f90e94e249683338cd4321cf2db21c9a619b0d93cb56472009fadb1921c2f365f6cc0a8aca466501cade24fd7e058b40e2d32e8c4e1340c02e50bd9072c24a0789c39029a563cb4021771835bf484a5fb9e235d9a41e2669258c9d60f06aed69cbb3746f28dbb906250ca7e25e7b49a619cbc7883f1a59e30bdbc2aeb80e233a194701a2e3c89712a7146b4af5cee7175c4be593c11c30908d96133964e59be90b5ea4733a7f6638df4468a672790b5ea9fdd9d68307bcc7a1d0947424ec84d9f6540ae02e786f8c2d0d1dc71abd773ae092371388e8bbca0cd2839bb0edea0f23b7))
(br 118
(br 166
(pk 9 33 0x12cdd0bf1301eeb1e3a1c92ceb11b5749fa6f3d97bf6f2179977257fae17b5465c99ecea57b2d36bdab0bf7cd625ae5e4e6657cf63d9addeb6bd3a8e36f888d70f9adfa73e060a01357fe9ae7b747ab87c7556d53597faf8df197edaafd4f19eb6f32495e6ea7dd82dffa5b65f9cabdfe2499ebb63d3dbed2d55ea6e29a55e8abd5a16844594f4fc119b271a58a57bac57a7b5cb2ab8d2b589ed5818647cbcab27a0611015e9d4491e881d790536249d57a5bb62efbc5e1f601359de0add2d8cc0307b646fdd8bd56d2b2330093c4c55b937ed9207fe4f007b85a217ed9034d80100c4c3d5b7bc47b3a20287a82cd566d91f1c6af1f5c44e096ab2ae4de887cbd7acb04416bb83f660fa7803b84744e9abbbda6bea9de30e5e6058fadc21113bf6ff1c637aad5ee24905f5667b9e2308ad29cf6b31f5775e8edd9e7de2e191d61c466efd02ceb0eb0e117ec6f40cd7a489c111d018cfb209cec53a22ed207)
(br 186
(pk 9 28 0x947b2ce385f12ffbc866ee3f496f4c7cd9175770964e84fe65ddffd10c8e9af6c071783938b1fa4abb9a8707dd3fadb0916a694d36bb824143ec0b2beecbce211595d808b4be1147a5e74615e3195dc8f092fca6cf068abdbf304fb43dd9b63ec0b038644506f4405db63805365e03b0faa2d02c9bbb02f3c231931ecf3a1fba4cbc835c48f0cb4ed87db1daabb9acb20a3a36cc8eac85f0dfa9aa6f36ff6f7941c7763289f245e54f77d10c82cbb010c9b84f8cff01c7582c4be9aefa4695dc6f3b7fc3b83414692fc9af25355ffafaa9cff67bcc250a47834963d0483b95ef5fb067a3aa17bcbeafd8ded53ea81aac4fd12cc2835ec1a6bcbfa2bd0be2804ab5a0383433cf1460a2fbf7b6cb146112bccf81d0328f549ee2fdb7556c39ac1bde1926c3f2d2e30db1e3afd8a7b31c396ba15f592c1a4d22ea9176c25fb1f)
(pk 9 24 0x1cb128fa31f2e265b792f4ff19e0a1372d0755efb7433f51fbbe8a6f4f37ccf9b193beab65914838cbab0389e3ae9296795b2de8196c39798edc8270e953c27759a54d997d5ce5b586f0d706c9c9424f248709ef8c37240fcc4b01827e4b609b3c323d11b33c84d68eb7ebfde47c37dc3a401dfab94532f32e556cf13584e6298f8465aab0db8aeec7a6c9af25334c50e4cfff0dee28f136054381f67d3347b7e898261a5c89ce8740e21c7a21c659e3891e930ef8f632b794197fa6e13a694dc1d8eca26691d67e93ef8cc7a797ea3c0f5b84fa56c7e934b7cb77928ddfa13bc9988cc264692755a2b8bf4679f37ce9be32d9a37b74cb30b1ef24b67d8e6fcd94c33ab13dfa52dc535b6b8b6f2193d2c7309ccd372691123c7c6fb76ebc9aeab37f9319e64ff8a54e9f921bc6be4ccf1d1f413d2e5a2ad2f)))
(br 102
(pk 8 27 0x54c7ed8cb1fe4f2c20b8e43e86960f49772f5ce3ba1847ce8dde3cf16aee8632836d8550628020f5a5050d72f81c1e8779f9dc33db2e2235dd9906dc4b33d6c19826ede2615f632171105c9cc7bfdfadb2c98f17f2e789602caa096c4b0bdd8c2c7bfdfa8acb9ec2e6f05629460bf3c2261322d93cfc27e824b1bd875795117be2702cc46fe990e75d144fc97f46e262594d737678cc5841ae8397c88d484a1a32a62fd11872278d790f5c42e1f096cb1e7b1def08220b5db7160f56c4b61779698f271de962e01f6b96c7ac78d7f5f5585c4e0f9193f7b6fc59846bbf44eb3ce7c892c93712b29788b0bb8b1f9714939e58f2f1ff16fd79b20f53d1bdf632ef3164f5b6413331e364d656489)
(br 166
(br 84
(pk 8 27 0x3e187e12051d279358f30948a54c3928d56e8cbcf61799b9ac794d777075c8b7fb2c946331f13eec82179d796e30ba641791f5cf5dc461b29b1e6e3ace12333a3b6c38c8dd467b809498f4f67cbcd7165ae3e1f628d71ebc904452f3a0f9ae05191bd1482c79bbcabdbe1b6772cc7ddfe914961e83dcb5d9d44908ea80f8fbfa63dae3aebc9e5e09e5ffa4e42a5973aa179d07e2985cb5d87ae7bc904a8b6617973c4e63c4906ccd2b45bbd31)
(br 111
(pk 5 19 0x3f4b742bbd9f61ca64bb23af7dee029937d46f25ec79c46e82ebf6ccee5f2c8b86c3d)
(br 76
(pk 6 23 0x715907c04d2abc4b5be61f088b81eaafde1f60b970b96525e03aee293a42c17e69cdb367d9761eb9e6e3a17ada79d45f1240b)
(br 62
(pk 6 25 0x468f5a4c259c792c1eea88cf6691f18f473a5ecfb2167963f9af319bfdaa20c55902ca4bdcd5dd7a6283139ec52b671bb30b9eb3013a83e2e02c145f)
(pk 9 26 0xb959809ccd6ecb0e232d2fb7592d0a6155bf5b61e0fca8cb75c053887c1f7ecdc33dd011e86bf10f2accb6dbe339a7dd6c47695a0f83c5c5b3a7160e190e41616dfb87195585d5ffe697961cb4a6331d3a34b07d8f1bda4c25a8664ddab7fb7c5ab7642de5c7ed96b8a9685d2cd36c2fe64b378a07cd03d5b197fb7455564b0b8f3ec2f1e23273f5ba32ff591056c3adc65d8ff32db7c414b691d0181f01799708dd68dc9caf1701f5ee3760ebcc1e37808c2dcd5d9689c01d3ce5ec40c7e8f407cae40155e3c51fedbe2ae1ea38b6db0580b00dd802a46ee3ca41edf2da191d3c8d2c93dba3e7fade931eb459d95781fe647433dbfc5cf28b34b64b6f9693d6902d03e695e33419496c46db2d0f401d20fc3239d1bad76d91dbe1707b098f3d8f7a49dd65e2e47da42da09899603b899b6dd302aec4ee7855ed8f0daae28b44e6efd3088da43d02aefc96904f28ee6b960f628829e523a22a382c1eb9a835dd568a3ac7904b57a9840433baf74d2734023f0cff63db60bbad34418f475b8777c3ad287aa714331e9a965927087598e4cef2b9259b69ab65ecf46d879b6221d41119d7157e985a50b)))))
(pk 7 21 0xdcfd411bdcf6fbfc64932ae28075bf497d06a1b9e33e9b20788dbe89ae7a09b7e434beb5c6f3f71c3313c96c86bf45f1923c661dcd76ab1da4f6997fc0d75f37e28cb66afc6653c7a4cf7201bb66e03a0ae4f317f669230d65be4658ec393dfa7eea9aa6f2eff623ec9fad717ae7ccd24f5657d86c9a53239be1a79039a4648e2f09bac75d989))))))))
(br 112
(br 146
(br 145
(br 172
(pk 8 23 0xdcba0ceb6d1ae5b1e31d2599ff24ab9b1bb2d021d7cc577f5971a35a59275d788ac380f7c15cbeb259acd1d7ffcab9d6810e113c0dca3af8ee7fef02bc18093cb264de4b9d2ba2ef2ae257c8f5f6de349bbf5b55d7c848f34a2a6f7c8bb68d05f8327acc04eb35819662eede0dcb69129a9d6c1c42c2fb1129c6f1983ccb2c9065781906b8d6f0e98d36d126c5f72c4ad39219ef61c29f2d3c2b59bac018eb5f5f0ec31fc57655a3397d4519d14236f9b31907a41fab3728fe3fe5df396a4b6da7249e6a26e0c9b53907bbcb4afe5c3034bead470340a74c9699fd4e43690e55e6ebb2eede5bd36ab2b77863652d0ee76abd77063b0bef2aedfbe2d3ad1c058bf3f5d)
(br 182
(pk 8 35 0x17d371bb59f5b96199ce64eb136af9463783dac53f26a32e9235f1153b39fcd717fcff051fe64ba2f0691e861acca1a92df2e31efe251d19179afb4595d11994de3ff430693c678a6725c67367c29df51bdbf25c28ff7f74464c39b1fe14360d423fdbb749a7fc326e7f5643d217a9253350e4f67f06f2b48ffcb2797e8ab7ef8c6727578e695bfbc37339ff1ce870a3aef7119b3b2e14e4b6fde46f1ff0e6ea7bea7539b3e63a3c436717a0c75ce47c53750a85a4d7068f8f6018cccb057c3ec8f20eef3fa7e8127ade0d5f5ba6b0fb1)
(pk 8 26 0x67c73a20175e861247fcaf65197c840f68a06e26ab1c7d8cda3d81ac7b66da0e5798e0a9e45752bc5f6f0d71ae75335e19bfe861931d834741e47bfce32172e20ea320f8ade6a5d690287db7eb992cb988d1e4eacc7198e302895926aa495f0a1f07a1a06d2b7946e2db1113cd2fadcf150363cdd5c25bf24eb206769bc2ff8c865ae1e8194cdc8f5249a13199b422e21fcbbd8ff648384d4c70c8f3fd58ed36197538ba2eaee7089fd033aa135435b663ba16f65da5cb3991f15b6f67596b24d721509d48a648b563b57b5840f54dd857f450db24e6f2335a58e293d586c391ee72d55b890f78fe21bfa7e2f325edc99bf795e7677a93f5ce3e33bdaa7bc74d89eea2af6f3bcde2102ff8ef7fabdf)))
(br 159
(pk 9 27 0x67c8af628c32633af7f216acab74221934f0d749868b5ce6735e8a65927502a14d1089ac6f39946cf97cd237279990351908d6d155ff89eff277726116eaac7b2f8384d6a4f88d2a3739757570845e5ba769adc50a0d2790878842a2f8c75ed1329931b98595f033a95e9f8e0c640dedcc635a30b6cd0d9ab49aaca845ba45214f13d56dd0d0be65072eef26e0fceb7098c5e2b4d9fd0a5585f4fc732cec8a3986dce54c75a356bd46e20508aac648e45dd3b5924f0688baac7726a4c76ea6be88845eb60a9922e3b24fe1117cc7198798e7f5b21ad1ef8887fc7c732d835b35baf1aac3642ad31d88c71eabe63b5f2acce96378acff15c305ffea30cce6fe1998e5c3363c84b7ea1af9affc6f1adfdf55598951fc66f251aae281a6efa8de253a95fbaf18149e0de5c5b0a37ab321ba6cff0631e532dcb18a786c0dc505df3a22d7f014cf4d9)
(br 103
(br 123
(pk 7 29 0x15f0a551441cdb9a8d3584c1fbcd02c62f9d57712bf9ab9f2690a8f20684efb2e607ef2bb98c0e9f9eccf40a379b017de2534615133ad598cd1a92d29fa8dd3339d6e6bc8c6268d5bc8e255dcabe5acc73cfb20fa329805e5a6ef81af326dd80b3a9ab36d49b26c0e3709b1ad01b671cb29e451f)
(br 105
(pk 7 21 0x15eff18ecb7d035bc42326067f97ebd666c31b3e3964da8f09f77d73426cfb470936ff2b9be0f5bc446ed631b284d76473f83ecfeb791de4dd1a019bab15ed17514665b231b3f78b797cf3fe753217c0777afcbb4f108c7fe3e17c7f0bf36f2e8906070d00fcb5bcab47b4895f0fed9cb26f7c9e1f3b)
(pk 9 31 0xfcb84c14e2ae6d950317d49778ec36073a9ac1efd803cda1c932e77835ba1be14eb525a44f1b23f27542df922f8ed0335bbdc4e7ad9a6e0d2137c6c53bd9b26bf03c01cebd52ac349f921b2fdc5159f26d0bf62cdd6ca5f8487fbea300ffe07ba20340f14df758a7fe7fb22af2f8e7f991fc1a3e0ab7cdf7efbce5dbdcc3df2d1ae8b297794ea638a1343ef42835059fc0263d541cd55c66a929da5c9bccbb561cd46e4d08f3ef6e01afee65f14673dd397c4519cffc2a0d1f39640fbf1cff326fb548ac6363cb19fc5fb22ae0120ecd76ef278ab4d638cd28c3ba07290be62fa4fbee061fdcd0e40a38abe5dbc3607087713a84d6f5f75e09e7d64af6fc3f2e9bb1c27566fd0aab595f643be6a8f9aa4d1372bfcc1c266ac0956cf4ff421f798a55a048737518c87b1f68d3461323ade3736ce23cf62123d145456d2ab369467584c9b55c5be2bd97e0f1d855d4d7920076897e6bc981b1c851fdb)))
(br 105
(pk 0 0 0x0)
(br 82
(pk 9 25 0x1beaf782d0c02e58746881c57064796faf3a96cef2de38561defca65ceac3abdb35dec74291f64db3777f386e1a3a435b1f18efb1d956f6ea04ef19f281cd6362ec0f56f2197bfe316f03998c60cdfb7f9600e364defaae3a6647c2a32cbb7e51aaf540fb114e0cf71a15c455aeb7196f24ab4d0bfc64386c6fd9dcb21dd329a7ef2cb2df978632f6c77140d8fce9e5778ef1f97b96010cb6f065f8dc83058126d2cef1c8941b6a9ab1c02db2b1b656253531b96833abcc6f3629c5d428f8b2596598c390f8cbb7bbd49e4c31b9d07d64b60384bde7ef28acab83136363a9612b18af691efb20c7e2f72c052a7832a747371a12047233d63383c29fc1f02975cd216478b36185fe6ce5783eb659df4281c28d3574d65d181cdff2c6ea4d0a2bef7ed8b99ba6e1766dd3216632989b4f5970990b409a56e2b3969a0fa1c1f591b1bebb948307cd283e4a51b558e8d2e84d976fa15b8ac871746d9f81b39be24c727f0c2b1b97afb2fd6f00bc9a8fea61fa7e6ec372c26c8bb94f5c66157c95957a05e576d1159e6fa5bc5e1ddaa475d96f03d590a2bb659ca2cdbc7d8f3632e1f6e76238db2c8632db0ad748636c72d833b23eebff)
(pk 8 26 0xd20d887692b371bc19362b2ae257343e9f98e19c1dac9f920d9cda72e3acc8d1103331f26aac470f9574b35cd39a180e4d15895b84d53cd394d29b3071be9ec35dd7d94d960cabe5b38f5ccd0da483b2e249b370fb1cf60f35a7ea4c36631d8e96f6c0daaf8ab2e7f6f8afcfe94284b6dd68a1316e6c1ecea7885a5d5c7c4d832379646c2b383f0904b51d81c1ece8ec5e9e19d64249f6dd2d8bf362b1d8305c7694f64f6a57de32fcb7958e35da35aafdb247c4fc720c9e1dab17ce6076e17cabb20385f6339f96df0bf3633e5c429a591f9574284e52bd06dd0e028da3576bb8bc9f6acd2385e9a6ecfcdb12399ed353769326c24125e6a8b0a0fc9a151b55c59c9ab2c93557be3517a37487f2b7ae7b239badebb0f16fd3cb37ced960b))))))
(br 154
(br 166
(br 110
(pk 7 21 0xb203908c8df75fbc0f79d585f762df18bfa72ac923d2898185d9216e7b3ece7a75dde71ba211e71defeed165baf19d7d3dbc638a04d53871996a80eabb7564c62f5bebc17b44635baf5ce31bda742b0ef1b3e2f9a5ebabc3d06be80676aad169337d5e8ad53b4656f01d3c79e9cc42fd26c7a1cfc2dd38aca69faec745e4f3b)
(pk 9 31 0x1bab2199a56cdc6e42299bfceb6818dd69846f5e19d5d247f6e8cc83abd56cbc68fe3d0b50c50ed6357ee10bc2f86c784d665a8abb373b55ecbef17daa03bdb1e7330b6cfe6a4b4fc7566a4caf371499c7bad53f8b84492cb52ecbe838f6b4e8abd673ec73802f6f25934fcbee8a358c31d787b2fbabee96ba2dff5c7b0539c806d7b566631c7560c9f577455727ecbc51a45f41d76df558c2cb27f46eeb0ed577b74e043654941c9dce36d97ed57ae6745469462f8de3270318385e8d5db3edb6ab7b2ae22bdd7a7ee8dbc6765c5f16eca06c3b9c71b7f887f01aac616db0f16d5eea2937b125d13abbe955681b4e01adee20f768cb7463a092d8df02f35bd76cfb2deea71e698f0581e0c0b5fec9a56dbe1d6e76f7916bd8f6a9ab6c07622bc3322a14ee7538ced739143dc44ee76798c9bd872beac109d0f03875e931080ee73b5aaac4483e88776f4f))
(br 167
(pk 8 21 0x1a89ec62a98ac5e77c30e3d51aa2b9ccc86bb79f4c4df221c36f5f26b4e4f650384f43bd732127464321d27d31d6e071f7e3846348a8303ce9abb424a930163ade7dec6196583fca59331fc7f6fb1a7e862fc70cd641ec93b4644254e5720e622153919efdd1daaf4508faf8b266337f1f4e5f643836f1a2b4aaff791e7469af257ee31dfae31164f753cd3bcb2b4a1bd7c366ea781cef09306fbc7eca653a6a39d0fa4bbf257ee322b75769eaba917ab707fe625008c5a9e72a9257c5190631fa1f4992246e43c31e82f7987752831db9e3bb6799fd65a73bd9e6adb2cc53ad2624b4e0d3500b293c3ec395f514cfc7183c314a980e3ad2055a7b)
(br 165
(pk 9 34 0xdf993064e2ddb4a19a3c93aa93319a2018cc367bb7a0425519deebbc64b79953aced22e7c0d6130e1ccca36a4c75063251c50e41b860ff4e5ceb3bd8496f31dbf9a5de3d0367f43cb9b8f7e62b25bc61e18c778f37344a483895e7b622956d8cc9ea9de367c3fc57b62127ae7b6d8a495e3798ec25718541a8f0fedf8676f4091f149ef1848edb7031482f952594971bc681631ed3d6f07a4f598bde332cd12941c33478eb1222df476061886e48f5d84e6c923de7de65cf6c9ab324eebc55efc0d55c500c76f1ef99730a920d3391fea77d59f398a30f0923c9e33c0cb8d92dbdd0f60d21d5b7594eb1992de7de3fb71978c8f41b6c7613a731eb34fc96a9c9e75b4e31bcd48dfb3a6874accb0c7e6bb971b48ac75a70e72976d4b79840d52628192a04523a76691207)
(br 169
(pk 8 28 0x57d73d70abd70d28c71a15a75229ae131cc854772deed0ae0dc785f7af060eef6069ecdc74069938340c71b08d165034af0f3b48f40c71b4ea40d3db0f0b1cee4c34c7bdd585f295f994521e68ee87f7b14c757f3b41c50554c55c531e55fc66dd05206248044aca0d418481a63752d69c7a17f9c643d309d673c0d6f3719835575ecb9da06e48af2a1e19dd54e3b12849d4f62229195261164a15158eab656ef44e707717a2526d1e2064037f1d657ae330f424f6e2f1916deab1d97eddaf41cb78c91d96877beab69c78eea48e84d658ac756f65d491d98c0b16aedab48954885890a7f409eb8441e75399ba15bc8310a97356f62d229653a31891d72e25688847714521dd57a710adeaf612ad06b7a0675e207)
(br 188
(pk 0 0 0x0)
(br 172
(pk 9 33 0x1c9b531ade19d49450de533f9329a1abd0608c68ab3ecdd08f3e4cc8ac328ae8dbc27b1a531593c5717cfaf29fc250d08b74cac665e98ce87177e313732d460ff482b67ad460e79e510b505a90c61d15b94cbf23352f3d29804393515a7efac631b3702d77bb1fc68a112c0849908a795d45abb27ba2fac368642cdd02755bd033137e0b009974e769d06ecb438cf2b1d129d853bf159ac794a72862b9aba2649be37a379335329aa8d72be093e8dd8d1812c946c3a186ce6813ac51a877a9d095621734543479e66426e5252b349a7540d774340b9ab7a78b443a6802c6778f038503351261c99e83467b6442ea19e850d97e8861706745a7316515ced27bd28be727a4bb0fe7e18dfd0d4629006cf4538e23fa2e6928631c88b37293d0658587defcdfa4875cb1a596a656583f059bfe899318c459ba7432692d4867a242dcd3cb2ede4581611a2ca30e3da4613187706a349e3b5bf7dd13cdda8183f885fa8c76319989)
(pk 8 23 0x108d434697f068ff64dc4abbb9a0114dd9d40da4c24125e3b1103452626a1230b207654988950abb729f114c52fb1fd8ec93cd7a91969711fdde29c73561091fca402091df1e6913b80f2861ef7684b14613183631898f129abc62f29b2b4b1a19b84968f49f8ebd77572775d9c676885a4c2ead384b1ceb96606fe4f18e2b88445ea4c760a63876fee759354569ab)))))))
(br 126
(br 182
(br 106
(pk 8 20 0x1846413fadf8ac3ee69fe33a74bee742200c1617fed07d8fbd7cca75248a8cacefb77cf70d0be64836569d02e260f925247f31f7458343dac9fcd9cffd2eff9a2d28b1cc670a2db5c2b679cf3453d1ada536e9a1cd2534fcfef723cce4d7610fe364285158cdfa4384990163a4f33dcf716496cd6caf629f9834ffc70a3429d691fdd3496ca48f346fd3acdd09ff3fca854a724ddc706887327fb0b7e1fbe849134cd9262df91e147e7fa9f803f716996f9e61ac7ab)
(br 82
(pk 8 24 0x1b25c1902fe2eba6fde7044cbc629907fed5c323f33de474d0a053f863b376fcbec9a26b7127eb1148cedfccdd37c704dbc530d03fdf86c0b1d029757a9067f860fe7e31759de76ca13be3a612fe43332fb620fc7fcb849ab934ba675f55edd3f1bf98a6cf1b995b219fedf1b31639c56c22132adb8367632c48762c0b9b0363446203be9542b2827ba9f98397e4b1fe190d6f1973595ac6759310a9f0610e6126a1ee834e803631f)
(pk 9 36 0x1ce02c71131f791d80ffc7d87c769b677170abc8f3fa0660e634569cbe436883fd5d56f73ebe721e6dd6c141a0696d775bc3f8e739ae6435c7ce813ff6110c546474febbb5c9234441815ae0237f7124c3be4d8dc431abb72d834da7e7bbd80be7c40b2163b013071ac5f691da6de6d39fcb26818e31f1d8b04c5516bba6c3ec65cd1240b1c44c491f1120dff92e8bbc8b7f96ae94cf5f667069ec71b1debe24aac670d58268387ca8e283b8597c1f7c9bbc0289a1f01b4f06625a5330764afbb84e73ee06b0803cd0bf771bf6c2ce83a5114f0f738b45a56cc1c5bc70cffc74d286fe7afad3c2da160b22d846950685bf0106ba2ef0f07e15216fe43ade0d73979bc94c29a19517da52c9ba206cfc4b9b64a0d9dd482a85558e935e4b46fff29065aefe21c756c2b1766feb16867f749ff7d85333902ffbeb5f61b0f84da584ff7b090af99e78e1979868c1cb4fe4dfd6c2cd3edd212521355efe5)))
(br 167
(pk 8 23 0xdfb31998a1c1abecdddee78782224ba22fa0e2cfbc5d67b8804d6d3ce59b7f24e7ff9eeb36fca323df5739fd768a13971663607835063373c747f9465de5bf20e62bb45f76563a68df4a41dd102c5f6513f9c741e2166ba971871e48e676cbbfebc237288983ad19e455d37656cd398cf5a3373dae3464267aedcf2e8cd15ced419797372bd8bcda72df716a8ce7b51ff4a290b2ed8d72bd973d28ec83b499ff58cf6b19198cb8db6e2969d55c224b7dec3e079d36bbcb4edd779fe8b5ee7312fab45f6859e24915af8a3cb9c4876cef4199efe16ffb51c79ee885faf35f00ccf4522f92cf6ce7bd7c16029d3f875afb8d50d5e5a3a099a8be57a3a78d7a2db3cb9cfef66446b5d27b974491d46bcb0e8aef238757641ce33dabc08b76b3510b169df8b)
(br 187
(pk 8 30 0x2d7f9740fab2dff6723c1d674eef18ec0f2d423de93259c8a37f991245bb66d86e509eff7b42d033a8b77ccbaa27b541fdeb781ac3f83aac0a753519a6d845407e3b5d9c276acda78bdcfb62cc50c4d8d833b57078b20ca984e8541615e2639c406c61680ede71152b1fdff920ae2eec7c0f1563887df136ed941f295a5d992e855aefc3b190058d97ee9b1dc595bf429923f672188dfdae7834c7526af231ab07fa4430caaedce46bd10acbf3f)
(br 159
(pk 2 2 0x1b2137)
(br 160
(pk 2 2 0x5566d5)
(br 207
(pk 7 25 0x3df173961d971d8be120187598bd8083e2c42eab7d78f320c494655b51594b48e984ed67dfe1fb624843edaac44f3376db48ad0d9f4595e9dcd3dd892c3907d51adc51eceeca06b0ddb259efdca5562b0da92614333bfda4839a242cafe73887dbc76481fde4599)
(br 192
(pk 8 29 0xff36cff3fb1d6afb1592d0d84df8ff8ecaa4f5c74c5c4129dd0d93666fdb966833449ecbfa2fa52c486c3aa2d30b3853624dd98ad0c0fdbefea46fd497c62dcca75d681eab864c9df1c0d33183bd7ff32bfcf6ce1d6c6746fd8ea950c6eb04ffbab8277d8eb7b55664f1d82c38d6f08f78f70cffc7183ed88c7542bb999568c5925a73125ec75b395388e6c6f19eced7f8e32c993f7c7401bbdee016ab8aae1c776617456f41c29ff3396ba21130aed6f16ef855d4ed32654fdbe753077167cc6e8ade150684afb7ae249ccab24ce81133a8e93c71ade3b74465c53b8494fb3b43701ff8162f992c2d63ddfe676a879efc5365ac71919b7eacf5f27ef32ed365a0afc1892e5bbf8b54e729e2f695671816b304cc55647018e9e673a1150f36c64be71156b8b)
(pk 8 27 0x2654a60547ea4f3532a75d9b2e296ad39d1a68ecb33513b62983f5394f75d3c96707773cb9ef66783f3a12fdc5f64974e73607ec5b67b4d93625b81083fd7f6c6f25814dca974f63633c67fbf79ce52ef610a50a4f4d9aaec5f33d877b80e399cf73f46e32a4f23aa742bb02ade367b79428ec2bbf2fd560973766ba55acdb8ba258fbe0e953b4c875957ed767b183efaac210f726e6848ed022faedfc633a0527b0eef14e38cb8ad))))))))
(br 166
(br 106
(br 167
(pk 7 17 0x3fc7e0fc6ca631ad0926a6c5d0d9fe039751a81d2db34f93a4694cdd9b28c3ec9a67863b4ca1877c98381e05e9cb8757502693fccc0e09739a7c8fb05774f2e12ce5d63fbddfe798653091e8d600fa60515b6f24d28cac1b092c6e20393c22835f5e62bbb22d9862e6840393462475a1b091e9749acfeffdf)
(pk 9 31 0x490f4e5889e69dd1456536471b3ee259d0216635602efbc993b89255f16709ba5fb2114f2c8e3714d8b8566f72a751c98fde75211125f6a0cc6058c9803e8a2b7401f1b21e75d7602c40c2b2e876db4bd29c65e57d03ecc0f422b15804d85ba2cfb58e361da7192790bfdfa65a6cd3866c41e32f4a6dfa3202d0ee81e9dec89e0141a6dee5a41de50c7a009667ffae41cd6db8bc40f632142bddbb09e84cf750be93fd7318b466037fc5738fe0f75c63f23c61b39b9c3d798ad7c635186300bddce62475d9075927a6e29d2a03c16658bc9e223e769be4b3cc33d7651a7a1ab17099f3264ee5d889e7fb3f9c5d4679afbd76e9ab56fd3778879877997dfe8a070cb17d3607739d73aa29ac42f71c6542be5c4be2d3807bb228f4ab0a80de4d6ce125b8396484ce5e4ae21dd3cfed1593b87a75dc576c41e9d456bb2789a4eedb30acd76cb9d707bc77401b58447e7e2062a15cbb9c3d336f83d5a67b6c49b8c8a6ea11931ce1b1f69cb4eb43867e4e844d3ee11d78f07cbe9c776088cb0802ec8e94033aebb2f9baff15797387aac1f078bfc4ed7b))
(br 98
(pk 9 26 0x84330cd09ac27dfe8de7bf731b6c332ae697de3dabe625c31d00b75e93ce7e6e0c9aedd65273a7e845c2818abd7359589a2b4328c797390a3d1fbc6ff07cacf6dffd09a42565c6cb948de1eb9f741ee9146f3c7838c3c6641cd67b088a80b81bf89f619e571fb70b78067595b4ee98c0aab4fcfe6729864d2dd5cf62a76c81101814e735ed3b9d77360fd1a0513dd3b498f0f30a7e2b23b9a6e5bc9f76339ef640341cd81e01acbd86e2b69d38f89bb2f70fd9f10c78fba2326518cd764f734741e278fda5ae434ff4e1478f8182acf41e51b389eba69e729c500253658f02cecddbe4d7ecce3f6e92d02372ed7bca92328ae78dccf334691a69d36194c471fc7e8dd21b8df4e671f9719aeb30f51a6302974a6867433bb05933a0b33bca050d660175e9abb2b0ac1fe957b8ed887028166ebb1d94e6d6c6fe5de5ce43df2f6587217fb5454cbd7998035c615e70cf88af6e87ed997c789)
(br 118
(pk 6 16 0x2db887d5e3a7de098f85776e209924d69e5d8041427ddad01f5df3912774d65a74bb0fd9a9243bf5b65adf1155815a757b2c4f715d96a6c3e67d9d55c112ef88eb4a157e3d1)
(pk 9 35 0x6e0243561e6b7b87acfb12cab27720e4fb014691deb8cccb35d79e7a74da907b3f01ff9b9c7980d3c5f7bade1ea6d4888bb59a59d450f96f07d64ea62e7a7f36036378debe248be4f0cebceb07bce5f6ecddd10a509c600ecc421e10e6d0fae0cd78b58fcc8310b19d003535617c71888140f6b2a1cedc6342ef1ac92a40feaedb1900dd1597b9076f87f525987bcdcd40a353f0e57706efe421e9b6311158319ace7b3de53f6fbdc0401eae328323a93a0be6591d36a6bc7fd25935f40ab61ab806b27f063b2bb5b2ed571859d556fd7f87ade2da39fa119f843adb492f4e9b528a1fdd079970bf404bb10bd7370f5bde68afde722f887a216cddd179b07634da926de6ef2cd96bbade2216c366eb7bf5e6a422b2627cfdcd2160502c4903871bbdee0387d9efba5f7eb96f005ee60eb3778f80ec600c446701d0c3b91c55ce01a2d585fb20f43e08dd8adb6b641bb425dd8961f01acc1f1ddded089da5b131082965bf10031f04c848a3ec61f6ab2cb0773c75eb814dc310db4ec7b9e3277657b9ece3197d7d8138a8660edb151f1e6ec373f59108fb1070f80cbb0537e25d88bbdec07a9ef3935b657ad7789))))
(br 187
(pk 9 42 0xd317ea199e37969290ef2519d778dcecafdac9aadfbf91e6a9d21028b79565df3b4d5af08e67835ae63c70c7bfc420e9ef612b531c3cb7b7fdce230e5485be47b4ee706e0d662d6a76b8872d523b4ae958ce2f6af63a7e084a98d034d9a83c3970b54eb7b8895a569ed02d399c984ba33beff82dfd8e70aa9c129d7dfb7afe4a062fbdced578127032a4ef6f739744d737ec51ac63ffd7690798a7802cb05569cced02c7e954f433128cc2842af5cac2a744f20e0f02c6663bb206e8b552d38920737182a1542af3ae0eef735df837aae72b358959a65b8d4aa72eb4ec67b27814fde2ea156a975a727b1dfb196fb9de33d90815c7bc0f44a4d8553dbf2cb54310b3aec6fcae53b42bde6581d5e7798ba843ea9931687892a5e302d2a473b5d16aadf92f1b9319abd4ffb9da4ba1532c769c2a4772676abdeed507b5c5bbe7b3f78d590232b655c5b6b39fba3295696fddedf6a99c4a6140975a72d97b6c4f1f)
(br 118
(pk 7 21 0x63396261372dcca6818c90e267f3cef99e24b5ceb19ffee6849bf46bd5b9e71ff1f856071b94e9c1b06da33671136672cbe7070cc859e0d19e64c9039ac03d580d7fdf39c01dffdca1cf2b72ecd36694b3d396b3bbbc9429a6f2948d6b5a7559b98ce9be326e65b1cb652123a5e7381226f20125bcd8f17c65366b3196b3c4a2f1f)
(br 172
(pk 9 23 0x88a31dc6f27ac803ab34e1cb7e38bee59fbf67ece8d58ceb4ff7e92802a3095667b45ac62d5f9fa4682cea63627b98ce837b556b6ec750387f65f53c6c25865d87d8165fb73298ebe98c94fd9f8fd620d2d746ac74c3b8ccce725eec7747fc51b75dcda10083ce633f90446d872fb7d84bd1fd1099a43a92cfb0e601beaac8707b64d9f65859e596334ab05f4679758ccca01db106cedc47adeb42577bd7d9c2dc2756380180dbd9f67ea0cb59c26e5f2c2dd161c2b87a358c12809d405b18cd2584a2e15930b6af2b0ea301ee8b189f564d35bbf33c80475cf0dcf2b59eec3a83803399fb5c64f5d84bbecf99303f677a54308756c767d9d5366ecffa653d2ac998e6dacb1c6f0d8ac1ecf9d5923bfa4746b103fca40c1df25ee4a64cdb3ec81b12396168d1d633284a3f1cdbaec1f99b6c164fc0b077ca677585f17d2e3f5c3c9f803cb920095d0d97bf)
(pk 9 33 0x33e08b9e0f4e6c673c3cdbf5c111dceac39949ddfb6b18fbd76fef1ba237b1c4d39a928578dce6ed71d4c97e1bf98c803478577f18ff63fa0e1e87761c7a5c733bd76fcbe4f1fccc1bb1f999eb7c364d73dbf43d50032f9944e50946f1b1cf5fa24f1ed3593f818859983fd537ff1bb49886cb506ce4ddf69d5b35d107bbde31917c66dc638dfa6ba0e143353d61cdfa9c9bf5fa7e095bf63b78cbacd37d3c332f1496fa1088cfce6e73f44961eddfa0e6519e14642ffd28c1e62d6c7037fbe764f30cc87feac004227b4ba57ed8d687b4772af9fdcc73fd1fc0fc0259dd295c8e109971896b45a5c7fb622d15d4c423b84a4dc797e31acd59a5c651aed1ae994cbf098776e2173947cfdb109adcef5fdc6016be9fd7774a5f4776e34db28d8fd0173cc4dc1dceb519ccd63c80c0c0b1fc4fcc1d288e1ed62221eb2a798f7997837871d7dbf8e0d993e66e4f3396993c6f33ccde6e7f19ff636fcc361fb131f7d1566b6e5f6e6dbdf8ea9b650dbc6cbd50d))))))))
(br 167
(br 102
(br 146
(pk 8 23 0x17449a2b7ecab2dc8aba5a03ef867538b4cd298ac15d4e9f89c071296c369c0f8cae890336f5e215a76814b20704c30f9efbf458337c4b87cb0722bdb8cc672ba2d2637fd969fda7438125daf811bf49a1f922b7c5e121f1937ec9d91a336380e1f72c6f45622d2eb1c2465222fb52bc3b0d9ab97ba72dae8adf3ae76af55c2f5dee5a75b62d2bffd036d909cc766ab335dbe7547)
(br 134
(pk 6 15 0xe35e3d2d6ac566815f63214efb7198dcd4483713be9a6fcac796a524126662ddd317e4d471b99296783ddb37e13b51b014ddeb9d)
(br 166
(pk 9 28 0x1be116a35bb3119a058ac0a1377b9e176ddcde369c4fbf043cbb5a4c8e320cd8b0e1b77924ba131f205e5bf19b9e131933d2cbb3b09d5fb62c9a2df78dfebd2ebdda8cbbcdca64b6d804fe3b1e8f6117baf564d9a1ea0cce31a9bfdc2cd7188ff109a18ead03b00f8b0e67689fc66bb3b4f6e58679dae4c65373c56a4d5e6743ef07a8e4b41bdc4e5e0d7863d5207a2ee5da774cccb5b6af0d891a56e3224c3e0183d013b7d6db2bd77a4d068d2936c0312376736c77cf1ce1f19b70f57471096e00c1656793713a04249b0c2d1ea39bf625d8d8f7bb00cf72f0bfbc3e12528d5ee7706776c2cd248be3bd5ce79cf1dbcbd7d0c4c86dcc669f7e010728709eecdfa9339bf83312ed1c131db3c62963bc4c96f238c7624cbadb4575757ac924018dfaba0662e73199c493a8f81b3b0f805cedfa0cce62e791c1637526bd432eb51db3)
(pk 7 24 0xec518cb70939e0daccd779373b578d4166fbe2b7973dbf7bb968a5ed38365a73cec48024a6fb10dcbf438f4df9d0bf6e5243eef7b8161e8ca29798c3f1d3167d91a824d476a786452cae69373d66121ea04568667ca0902b2836d71afc4261dd14b222bb5d17205172d6932f6063705bab8f5578cf09cb642235f71380a3d31aecea5f2cc768e657952db))))
(br 92
(br 146
(pk 9 28 0xef6ed605455cb123a7e55c3aba375a7548966864e5786d8c87cb2ce508f0f4e2f37f49856779cdfe65b73b05add89285ac5a807db0dc8199d7890cc876203a792c563a257969c2f6e6d2fc10ed5b4cbf2c8e3a2519a9315b0e69c9e5ee62a760e9e8c1c5f021adf657b72b81fa1e5c1fa1cbf70727a8153909c2b3743b299c572fbd3946ce4271201cff6eba07757e5c3d7dc75c43a2fb0ed61eace43ec03179ce768c64e1e83239b4d75a0080302796bae463862d6e1f996058c64e15f28b57e373074384e7613b687633a4c6701cb51aba5784feec72f19601c9d49ae5aa240396a3924c72a713a93f75c8bc8e2d039b4cbf13744e4717c67fecfed8b45f179b477bc7f2d04c89b93d16bca7e864389dd1f70fb419fe4b5f5b344ff59f5afc03ae84e8e2fc1f5ad71efb6a4cda0b1785e5d3510f0ee5af98eff35dee6d592d1bd234b735dfe42b310685a9a628dfd72981c92c32c9d028bcd5a4c1fdc97d47234ef5a475c9b534ff691b53572e5894fe76691223a93695d1b43b03b28ea8ed5591bdf)
(br 134
(pk 9 30 0xf20b5ab93656a80eef2fc8717efefc5244593ad46ef85ad5ac1e6fb68d1934bc6202dc6e2f8111d9c6b146e6412661649db96b96628df30c8bc266d095cb2accacf34989426ef9bfde1f72c26ca128a6b894efc998fb54fe03a0dde19895db76aabd725e13f4609250cd4d49157438e68e673c89b2b96095a1fbdd1a39908aed39d6b92599ca6f774625268dccc3f2fc56ef09b10efa62d32a4c6d8acf1a7368bcb5b8dc6eb4dad476133a2cdc41f5ee59a8d6933689476cbb60fcc465c47abbccb69de4bedb81ebf6d84c6b498dc8b2b0940b6843b5f283f3398b4f7239972121cbfa931f5e4bf46a05aa0fd0e5e4099c0262b9251886b8b116dc443d4d70f1bba2ead40f8310f49bbdd5cef745b4f777957594f0de2ffc6b845a709f1128d7471ae839c4143d728bd6e9)
(br 154
(pk 9 30 0xc8db559ba335abc7ad2601c9d023aecbc8dfb53ad768359a05947e355309fbdcb06c756adb253495b9cca33f2d49ad0ac4a0d21c7d74d1af2e73533838514a665e9327eeb5999e1cb1865174e1ab490757bcacddec6ed19e6a527cf196fb48917d19e862506d2d39395e1edcb2d2673bc9cb4bc3fabc3fcc3d5a4dd72759d0039386d4db6b2d2735eb838385970bce31d3b1fc67232658e3169ab9e2e1430940bf949b3ef45ddee9c3abb630ef78d427965ef44e7abcbddf3cf4ebbd345d43b306cfe6769d4c67836a69e1d2eaecd4cc0d9d34b93cbacccb69d7607016e0e4d778ac021f84cce1b29b4ebb746dcdf319ed5e67938db13e604f7977a7026ccf6af65ccb6ee89a796185b52d2f15c37a4b35b9725ed19ea624853a05e652675af04a789c5e1b1d3b8b)
(pk 9 29 0x6e006af32d7a263a09d3b97662fa28dc018dc4f0197845c59e6fc185fcf15e268702fe72deec1227248be39e251a1e6713d2390f0c2f73f6cd39d04c6e2c0233f28ddfe0597b961f8fa09f8dbf0f7bb3ec9d7a57a38922fb66a34133a1203c582f004e370767db6684bc603c5a7a3ab978caf5efb637468ec3713ab286f48b3c58cf3253110233df6b319db90e7587ef19a49c05f98ec67893ca684e637679db0d8ce0da3ba6d23b2998a187e120ff9612535e33fef8f74f23996012f8b12b9ecad413c4f24f34d202dfb8a0c36121117bcd7d239d608dd822cb6ad384d5e055a238d25d3ade6536fc250fdd5ee7a2909fc66ca79c71468eef0f0cb8d87dd8f76387aec5665f7e6b662380ba456c43d5a5feca12e22f23ad1179e6b934a6b321c00e9f24229ae8d7ccb92f0bbee518906fa31492b90ff8cd906c25b6d39d8bacb92dce670fc222bafb6d9fde600d0c56df121b2f4493990e3a3f8d8498d17f9e35c77a4d24f792680b0c041d89530ce37760db101e6236db79935e4cf091db4b506c8ed22f1fc3c840ab62e93))))
(br 82
(br 113
(pk 9 29 0x87864f6535a2b24cb6d63bbc269d52c38a6874991c273236b510c64eb77a7b883d94d47c2536f4c6fdb6346d7edd5ceb6574d14d7b6378119713b732ddecafd849aa370423c31973a4eba3051665dfdd35cb77ed7aa28cfe5d745d43a4502ce15cec7462ae261fb0ee99074f13477726b6da189cea18424fbf5f57252017070fc4fce8984f14eb74d92da1ac9dd36e31961d15fb6337e05964ec1afd8930fc443a2b2ae868a53a4dc427ca0c9da399634242746a19b94ccb35d746e21cec1d8a4e6fe35943aba0d526fd91c27045d0c76e52dac152675f4592c933f856657ab28de348e15f4d159ebc06976d5de4e4ff2814250c3f06d255dbd1abf84ea66b22fa61337ea4273a469a8493c6f3599e44b2762ed260eae84ada6586fcb20365c4ad16d1a382cf8bbee35a79232cd46bf64e33a90cec76d7100c4e29b226099d865a98ea3442cf49b71b754430fcfe2509f7e378b296d18e29f59d738a7d18a5ac6f306937ec3a0ac43a37a4c768fbe0add652252c9daec831d272f6340f299fc26816fd14ed1908a7ee22513acfb835aa32c0fcf)
(br 169
(pk 7 25 0x73bdceb01d1a4584c5c694c56c901f9e8139e441b4483e2d8e03938dc05a714994d7a1c36c1b1122dca5d5943291df91691408ac71a0603af5259d6dfa7ee7b28bc3e7448d78f4af3b3df886f4991676628e251ee24bad447c1)
(br 81
(pk 9 28 0x816a1365798add37d442a42f3aaf10d49bc8350b0d722861c9fde45f5e43370804d6c4cf82313e8ce2ff3218f843f9bfc3f60f4c7933346e2e98bd9e8d1a733435dbdd82d4f3370ba6cf4a51a6a6789d1c36b466b21a946ba6fa99e8bf7db87572e26346b7139bef2beafb676572cf36abb74dccd7298ac5ec17fa050c94f23545613ccd9e5e5f9a8942515f9008d71a5a49d32f82dc7fd9a1aedcd693653c8746e870f91dcda72fd49b966a2b6cd1f857798137f7e129bc8b533b1bf6314434535a4c0745ac94d946fe66d12ae865a1e5daa8174cd164abdceff1fecf75891fe25e6129d9750203bdd15bfe78badf87d8e6ae0183426f735a4565e47633c8e52bed821f31967c97e2ae741c28d2cb588fa737eba0eaaeef32e9315f65e57d97e7507a34d41a9169c8f65c3f9213c36e23a9b9e2532e40cba8102b3f16faa9225489fef75279c6ed6c16386ebbde3ae19646fbf92240cec9daaf43125273216fb7e3a2563976816fc02438ec889c1ada23b7e3b12c518ddea4c635c9d2fb528a2b29a043a2529864763e3)
(br 73
(pk 8 26 0xae217f509a2ce0e74a456df8e6dfc31bc6b88e0ed782608f83d8ae58c5975c99dee334525a350c6f61c56d5941f99d15bf2f149ba38e6d190b67d8eabe1dee7fa5fac3b972978c7d10b6a399a95cabe3e65f7e77c6b7084ea390e299f498f184e3d0fb71d6ffa63748b7e6a6df3218679711ebde6644733cd49675aecdae0eca8119e743d5d0c97e521795872345f5872ef273eb3a158f8644e8ee58d7578e87dcb33e93652936080eca2b6a4b15ede0515bf3b39c7687cf)
(pk 9 29 0x91751c96622b3ada7861e87dca3725488de2d8b6c325a3572058fac38dd75d319097792203a29aebb2534e5e45bac6a125609ca1311e93678abedad3a444a7594c5ecacf87a28d7ab28163e834645774c96535dbfcce679d7499d0cf67c66b70952578aca447526dc7e1cba4cc63ae693c64da05835a236b05b94da7098a3b2372b65129aa443d5defc5203f3c1e8af1221d5f7f7ecc41fc111c3f51dec5498487ea346972a5bef76ebd46f896d19168d78d4b11799eba3298d74e27650f77e0259ed384c393372d1a4b18efc1284ce8a3253652b82986c15ea4b3335456fccef772d95bfd30a466c309758f7778c63eaf6e7479331ab1578eb045f02003a4d1c21fa0496535f53f06805d385cb19a17b3d943d5da346ed4ceba2909251bfa4f9f7d817df615839e73f856cbb9bbc2b3359e65e931afc59f6ee7b0515bf6f9d83bf512b96f773c3f45435f8351a890f5cd0084fc8cf6e02c9c73655cc885967999d9941ff3f7e35621ac7ecf7d97d9294c5647f3)))))
(br 113
(br 115
(pk 8 21 0x18c6d3a7b7343b1a3e9cd1ed6a7f99ee51fcf76ac7088b6a656d5cafa391bf10ca387f522665375d2b34cabe8aec7716d251d4580742ccb9f359edde67ec8feeb19f578e4cb699f5914e216cfe399f0eb6ae964e37fbdc8e4e1b4655e6aee2c71cbddde1dc1dc573f2cb999f6721ea6eb90fdff2223839276a313ddbd27821ea79e914f57bbfc57735a00ec777b6968952201ce965b9ec292d1270289594d73dbf994d6931b58eb236c562ff30faa655268e779fd1603ac8d16ea4139fdb4a313df)
(pk 8 32 0x1cf0dad5a32164d4332d8f57c64d75f41aef7b87adea835c8d4c64e591f79b774c8b47712d12832c7350e37f6e13db869e67f0a7436f94dfee4d87b2526af31d16dac399a7ea4e7c51ac0f45abcce426b229353a47198afa610774aabe6727b1aebd7a89374c8d2b2bf1dc5b5fb0af2bf373565c43f359a8e9bb7aa1b7c3f4985665ba10779e865b026fe50b275fb318957d13ae4d5bb7dd343c139eaf126b26d1bc1dcdc1aef3d84c8e371a56b3bbe31dea7ed4d9465d30f55a13bddcf25094d52cb2420391c350391f7c6b499cfff0ed78d5e0628d445deefb5c37dfb92933586ba0a5ee7b45a05ceff17199293c1ebd7260edf12857d30f51f13dab765452d7461391))
(br 105
(pk 8 22 0x52611bd50e391f451e0a28c853a1835a96a2fa4c6b42817f149ed2e8d72f52969117a5a87a3692825d3c5ac009288b701e6ee28d36e95260a2933a335c4cb6e1670afa2f651294b1949a45061cb05cd712e8bcd474cf5f6ec3a31a93533c0a14e86a62bdba68c13a45b5038aba93149dda0e7570b1d36ad71a808d47a71ef2792394ffc134e5e45a9470d747093149d7b3935772d65c9b9c3d45946a4a9f3)
(br 193
(pk 8 26 0x1cf27f329a915bfca4c91527e7aa57d29b6b0506f229e7ae4d71c1df587c26cf7cc4dff1b47adcf3324fd7dd221e046e6b0d945794b7459468169304cb287a0fda9a4de65f31bc33cf9679e1d1c0fd0ec12385debd5e565a7526dfb2e6ae799e3a426d29a181e9ad64fe2bf343525e11ce89de6ba218f559aff25a45aa8d1589ca6135d90bcc5e489b4f3e60fdcc1e8b1b5d34689dff0ca60d15a919e529a0fce949ae9de63837d8d43d692e8c5b9294986ea4cdbe59ee73bcf7cf5d90e5374c6d318139e3f21898c6bc52af73cd4e90d74159bb3d1c6a0f54e8a7b61d8ecfb880e13258c9ae537f987470f64423ffe090f28565e14b1250272248b5c6b16a4cb92f578dd17cf72c3d07e6a2f53a53d)
(pk 8 27 0xbed0df58ae2f158fe292edabddc582a4d891db843b5372392d947a0adbf983d26e5cb3021383f408ad5ec5c582cb8146add948a8e09c56a5a731b892d950e2f1b8569a746a420521c7bbf2fb290fde61317a043d25234256e6aff1d40a2f3c29134a4fa67addd1b0ee584c62bf1b494af8174d945e6fcd587470afcc258a1ed242548bbc0a1e84c7f2f02c575973cd75c978d5efa6ad39d43f36bc9880ef3d1ea873192cdc21cbdeeb2620398c4a1fafc1fa34e85e6f498e77071f9e954e973)))))))
(br 196
(pk 0 0 0x0)
(br 102
(br 172
(br 118
(pk 8 22 0xb33242729cf0bf6f33c60fd10be0237956bb73cc1c37945c320b022ef68937137b0e2702c65bfde3992802d2af4ca2f84f2f248728d871965c465dadf496d9cb2f9760208f7f4e558b9cb8a3449c0b1a525c107a8cf1f66bd90f5c921d155e0580c1ea63c36cb238cbff32ad1945391e49be71bb15b5ce7f3919673d76b47699045ae0fbb261d1c920dc52edc48e81aca2b960268c6bddc4e6092a7c5ac17935c4e4f86cd29d187e21700e2c27f9611aadcf1f608ccb1f655a299f76275a0fb75328b9cf118d8acdc0b45b5)
(br 123
(pk 8 25 0x27c67a911af46f0d8536429c91d13a348e1df239829646f253cbbd572a79519be43b6dd1c8b4e377b8b8dc175a37bf35489a91e2b3241648f9b213ef24a8cd14b26e5f1cd0abf2af7e8d2cbcae4e81af3d33895f37855f1e173077947028946fd68de08c17b984a3ab00583be129517cd7356dbf6609850a345b8f02922e9a398223c89bc8d1be2739718b11cb9865fba2ef6fd0652db11894373f08c11e0bdcea8abedde422f94ad591282d2a6f3a1d0598386f8d45f2c912d13984468b304eae5d1b74ce05894bf3ca94b)
(br 113
(pk 9 25 0xabe0e3dbeb784885d4c79531f87778940b80db785f0515fb5bbf31e5a0331ec107406553e61db6ff217ec5df1f82862ac7e263c26cc5a8d71e784adfb74b6fd6f33ed157ba224cdfef7bbfc658e8d4fc1f62514c940d146486ba22fbf62b7fb1ca996185f9f9676f2cebc055bd5e9f602c6e0867f7f05ee69485de836e5985f6fbb36773c4e5a6953f30604dd0c957467c538b82378c9d424df63e4413cf0b8eb50be21ffb7c1af71984f6f579bf37f055e3361d3f3272bfcc132819664e869f13e24c96bae98f911b92dc97af70d18c07bec11d4514e6185c20e3a9f779537f0620ffe0e5085475fd6f2cccec1651d719113e247392a9131b8972d71a286e942d25c730522d45bf240a5764473067e4b409d5de0d73c0d43253044a0c0d35ec9bb7e426bba4889cb43ec912546a90be24b7e17210be1c27101ac849d19d8b)
(br 111
(pk 7 20 0x27c2e7f856fad02da97e2924611b7b314633fff29bf5e16efefcf2666fae8b32548c336697e51a35871990d7423df147e46e5d02de5a82e746e58cd46ad5c8144a76a8bf4d6e8af8fc104aba6ac7bcbbccf599389f26a90bb660fb6a4de79fa2354efd82b20cf0574f74d028a71e2eb52a609467530423eeff67c5d5c938cc5d171753e06bdebccaa5bae7ed8d405178b)
(pk 9 31 0x182015afd82aec4fbf5f642058ee3c5d8be3b8f103bf5f663309516a11185a2fe08e984cf11f969cdecee72d87b309a6f9f9d4d2bbc6ffcc30b81ddf8cd02d3815767fb1e2e17d6e090b24eaef3219c7160c1ad318ee3de5dec3b3b9d3b31367e6950e44c1c17c1384a72fd9bc0b1d6ae09838c9d5a703ef253e176a0478f2dc11f86bc8b05fab374c4315daf902d765fb7f94425a1f66fd8322a60be55c0ad38077a095fc79d120e3397c463eda702812bf8f4311b44a89cb30580aa6794383ee7e60fcb01457053a7e028086f5fa06e26384b71e538303eca86f7ae86d3969bec1c66cf8cb0e41a0f8259f14fd3e0ab3ef05a74335d030fcd294c0b6a1194c0b6ff28c7effbcea175d2ec695cb195e806534339c82983b3ba28163bbf8b30ef2ef6569cac41e3c64dd5ca64d0fc5660e91458cb2a1a9)))))
(br 182
(br 173
(br 105
(pk 7 20 0x3cf572b9d894f224a4dfc7f518a3df1af92483c10ecde37ab0be288a5e3d228d83620ebd2fb94ed165d2de3d608b94986d9c0d93e02896087d97e37a2a0e256f87a543b6a55a904a2c36f2c112aaca5cf3563)
(pk 9 35 0x1841c8f5f5b4e1774d96ceeb30bc3df26fe08f51d003658e8bf776e4d3f582d29a88cf394e72e7c8de2b1f002cb63d95771f9be5ff2c7f533b0ec941f2a12c32e916c605f6ee72e99241ca90c56e4e8f91bc090674e88a7c15e8851cca853bcae5b8e8fe2b1bde4ab8e657047c3b6a1f94d3f65a4c151e88c4ed38aee79fdce2b63d48746dcba37abda2ef91bd2621c97d63195432fb1aa68a98c76796f72373dd7546135077f2932e8de3b7ef9eb1e0bbc8a35d608ac09baf3c2c19e78529ebeb33cdd8f51a148c2bb1ccf78f7c27a465d2721da146f6fafb3198f2158fdf0f502a32159e3786dd215f8910cdc227acba38405f719b82153d4e28693269ed7727d9dc4a8b2972c1f675cf0b8bca4da94d8f4fd959c319573c75c42e6a55e3e282ac6835bcc11f13e0a8633c59833f5c84894e7e782bc79bc677baf58f419ae35f28944e1773c6f5bce856af007164fb886704abae4fd86c71ee2b9e0f9d3136f08dc4de6092ae854248bc7ef863e8c3a6f498946e9f7f31ea43a1339fc4ec05436ea2c88f69111b51b))
(br 171
(br 185
(pk 7 16 0x8b229bf2595d0dde8b623f78b05cb454fc964660e9c62a45e4fc7a18b05b9285f957bc62ad33ce611f7984ef6e35d38cf4211c59833f03d6f6f31e356523fd1fa3d11979d916c15d)
(pk 9 26 0x1338e0b89d8bfb92e87a65c49b1ee382424d3a77df0b6e5df9660fb92c60f0b2529b283b17f16e32ebc8e87a7f33892c15a00bbcc2f7458d8c7133a792ef4587ac4eaea473713aadeef1a31613fbf1a25227dafd8b9e5d18bd8c162849bc2c4fe54fc96292521b7e629fb8872255c8a53e5d2d138f463ea539cc6ec7f4df9d792b9751e3c3d34a0f73bb4ef77d62b949a2d68fd2fdf98fc116f2c84c7f3cba179dbc8e252468b60bdc4f6669cb7c616f0bca63c6c48f61d9722713c2da96631e296e3d577dfb11708b32699a45b712e8a7e7b04923eee8b52922a0a02bdc0423396b58e67978c7d24d173bf4650a866179ca196d45eef01acb1273932d48a72834645a8046e9306c9f59bdc2f8b0083edaf3cc93d92dcb7b994166a1202c5bbd741b290a8fdb3151b3d814ba5a12695b985cb73c5e4a1479281b8b9e39898d1420fb61068bfef1fd9e09c5b1c0237253b11075c7b050ab37397424f7bc6b7894f638ea5398a45921e8bc655a2f7e9d8ebca1c529239aeb1e8a27f9e02d89c44c9f6cee1e83d6aef3072ade358b29bd))
(br 166
(pk 9 26 0x14908bcb597df8b4d47a21e710828c4cc6e6e80df51f0435603cf826e710816bec4613633f00624125a170ff8ccfbc652e71b0af20e7b6580684d28057a3a0b8f9a9d85d092d2f1502c2a366a1706ce876466beb7e1c04d0950880433a10510faf8c789a85c2f2ad9dba2bade678f483559d35ffb4fb556e21719e76235bc5e13298a37291d9245f02e2f891cce712543ecdd9f8dc046ec4c7a581f05af5a8247a119a9ccc2670f796024031f2b9851401a7a672f03d25dd299e1345355a17a90c47d87e4398c9a0102d142e20d0d14bed43d218907ab46e171b1ec54260bbf00a5e13355e9d840b39b88d88546cb43d2e45c76b33afe0907d0686f72eaaca54981514ce7b8f4bc4921b51b97c023a098d841c16af1d1a20a20e66112978c3d55950020a3a371e9c2cec3bab0ee283ddd0ecbc5cc875071bd3f1b07d7441cac5da4deebd6eaac221d6ae597ef21f628c8436fb5881b055a02f10ec4c5e5234486a5ee1f78c9a5f975ce55ad028f4215ba3a67d7f4999e3b33974a362fc7a3fb1ae47ca422ab6ed7)
(pk 9 30 0x933b32dd1efdc844e3a3a63b19d073199711f6e068b9ab2594bb8fc6f0ed3e9f92dae0baac9467a938180c9828e4d44ef2c7178a10d26e609a990c7644a4c6be090abdfa6127c96676207cc71c22635797a1f48b5c6e194f92e1b28e8f45263eba0f41f6788c3ec0a4f91e57dbcdd7f0ec3e74f6e7a0ccedf8d71dc17ba471e432d33c46ef790f44f53e4d1db0e63a178c4eaf73c481dfce47b7ef1bafb0ee23d4f8dd850339a29070f909ed06016335c4eafd13bb161c84fe8a5a3e1211558ea0cf6af00d92094fb70bbe93652a01ed99568654cabd3e53912da321c029f99e2f1358f910af3d06272cd8a90eae6bba6c78af971babad5cf2d5f4c9119ec5c7b91291d3354f8890c7cc82e6ac6e21be0a0cc6ef711db9f6f21e1c2eb5d1508d72e94b7e1219fade328dfa7f67d872140ce6a4bbebc1af9265cf1d350cb247b5c635dfc29c9afaf3847871ba93aa0673b98490951b))))
(br 113
(pk 9 31 0xc137cedde6fc42c71bc558fc1304379d8726372154d4199c1542c626608ec5c630c74cedce7b1bca51a8b21e783b1879ec7e1df5934c6c935cc58edbe26fd8f488ae4241cf66fe2c2a6b90a18f5309ef29be760293e21cec3e25bb31ea568c7af7f894d2b281502614fc85b67f2941bbdcf43459964774dfb6c0e77e3b320ee2db60d6fa44ca5ae799599ed3f0513e031573c7eb86105014ec4ee7a45beb53b8ce81c130455fb4363c5bcfc386516265bf7403973cc81751ad55cced933db07d7249d22dbe73d3e3b6a3df7c2e2a2b918ae46644e5946fe0e3c9ae783bf3a050c2b5e30e0d1d64ade17c1672de4996f77f10afe309f1c11ef9299f2b1a98f1773f6ce7a9a7cca26efff4cbfb2103789c9370466e2e73292953b42a4fd78278ee79083bdeadffe7128c4e24ba281adedb309dabd7bb9e758337d7aff7b146df6b88446ef09aedcf41ade7b6f8a892b31902601acd0f18b5d013f9275b340a34a4753ad52abdca35c731f74b9af247dced177bd16b787f91909350d3f37dfece8d3d94d8edd6daeba7824fcd58235dfbe922c177adef5c7c77a2f7cd5ebb74cb5e761d93fcf09f2ae2bb3dbdd22ef74d958e93)
(br 118
(pk 7 26 0x1165acee0e173c4ebb87e438ea9c2af6e8b8337db0e79bd73d5e2e3d49f67d8bf6599dc9d56b44db955cc71d73d00cbb0fae43f40b9ad389d776a45b4a0f9b62ec700ecc0cf55d7d4b35cf175abb8067bca57b1f96118982edb1ebb9e2eb43e745c7bd56c700cf6df2f1ec3e689358ebdc11ba4d6dd7aac74ac05ffd6b1c66db6ab7dbab9608ad4caf779a84923346018be3a3d693)
(br 104
(pk 3 3 0x16b0e32c7)
(br 146
(pk 7 30 0x5bcb7c3df19aacc793ffe545f40dba41cf61f84f8be7682a0427329174cd42a7587527060ab2575ba9120e7f13adeaf6583ef28cf9527dd5a7738f2d163d945c7fc35305dfe5655de81fe3c2e42735264f4a68126b0ed70f63363deb8bcc8770e53527aa204cbc8bd94cb69dcea4f6ca4c87bf1f37cf6c51deec7)
(pk 9 29 0x4583ddf9ff958eb7b7c65cee27b2a6fca6193bf5254b58f49972c71f1499efc4d717daac711ba32fc26af5bc6f63223c63def3c8b975bf7f8c98eb3f55955e9d76eb24ffe707c5dd123d5edb2ebbc3f6eaaf778cfbd559562eb0edd7dab36739f102cbd0f45e2c9fb5c2afe45edba2845e9c557bf8b125cb7fb3eef3106ba3bed527f8e22cb48763dce5bf3b47cbac705fa261559d732168c9bf02cf33f2e8bf16d41bc543a3e355181716217519c7977de017b16fdf88576931572231dde8319319319ae3d645690d0adb29bbc5c913a7b15984541f6bad5ca6d95e3fa0641ce33d8c9bfcd76da118f2a47b6c65771f63816177459224b2978f19e38677b7f7e544e6fcc998b9c0b48a94722c861470c5a55aadbdfaaf9da598eb5168772b086f621d1fa9363a3a343d7c8c4adcf325482395dfabcd71bd16bd4fd8777bddaaff639484de4671e9f)))))))
(br 92
(br 118
(pk 8 26 0x8d0ec108f968173ccfc78cab3cb60e9397032ca99645cb2dc324e3a308f493af4cf251be9c2565374f45665c1f88c5c2bd2d3a04ab6e55939a72afc35d26790e91331825f33d6417916f8904a699f6747793b48484b8265b4e33c56df0bc88dce8cf694faeefcb6c0feec4a3623ccbd59a48c3633268cb4388bcb88dcca607f8f8a25103d39595e232fc648f00c66dd3b5165317c3967c1cf2ceaca379fcca41ec8349ce88726a90333e3bf474917e60d172ac4fd3c9d72e5957a5e6ca254509f1ecf1d6d)
(br 134
(pk 9 33 0xf211b9a8b1ea0f60ad3add37e8cf336da18cf1769cbf6fd5ee8cca5aa34687eab5ca7e4b1f465e5456ab74652334624d1a1f68167d92cdd9c8a644ad461f8acb5c5aea0c6256a2b745c55c8b941c20542c6b98d7e12b6c1665e8c5bbf69c0b88c958202168ca1ae5e53f15fb9070acab5b826a3e92d1a7748e28b3aef8b614cf4272c72cf53a894ceb9419aed405e3da72fc5ad20212b7305de7d1ab04022e195f2569cb2858f579bf11cb6a33d6abc56962d0099ddc51adf7e31e25c171e8c60b5b36234f0cc41735c2332db21d14846b16b4db4d2e4ce5be400effa30fc69db633d224c3a99a594acd39d00582e58c9acdb85d14fc7532f2e2ef09c7883c10bb74706a46248b07b1e0d455a28d9cc7f120508b77e8d29b4ee8c9a4694c9b0c5622ce63e895ab72f4eaedb4125a1fb1e1fda9b5d359b1e1fb967a57eae5775605ba32fd9456df9ae67f3)
(br 146
(pk 8 25 0x20c9f451388e14dda9660b338c77cdf632cb6814e5928046a27d9078be3611983d784aca0546bc90eb35783fbcefbb04ba668c66bca0c1e43aecda67d38d6ac812d57bbc362d67293a73a71278e3591a7e580c15f559948ce897d34e63368e4ce05f2c7d34f03057de49c68e0cf79f8fe2c93edff95ee02cfe1e14ef246592507e5d6313e3b8e9f2e0cf2c4c3b7dee1167d98c9eb5a8fe0a436d86cb4ab3385d02f24608d6c19b9565a564fd062372cc41430aff741cb19d18c5b65945a1ef25d2fd3f17c642ed557f7e91e4e8f27502c79753c3aef3269eecbbb315e3ef2994925780cd4aba39dee5816ca47469a848da0f83f3)
(pk 9 28 0x1943612bae8d7d070aacb49e47b0e0d9691e32f28af7233706c34c494fe0cceb2d6f898b1d13bb8b0e326e5d0fc4e1284121933574506a7c9ef73769cc44ee89fc843c3a3f70f279a70e378c98c225d71035cb1398c86baf737312503c4bcefc6932919d6819ae6e4af734acee833113afc1d4fbb1ba5186c4667b5028ac67b184f0c41ebc63df84edd5631b3883dd90ccba06e5b7e5af3be6eab33c945a741ca0c467f214c9cb67558dfd93a5ec5a06126d5b7a4cad3c4251dd3b688342374848f1dccf279ab99d5eab6d1d78b4e0d1d311701b1dc5c261398720d22926cee63c4bdc941e6feede4dcdfb1ef1bf1a8fb4fc6456b346b1e6e2702c25a73193a5794f81e740a01aec2e07a14703ce61f8016eb1fdbd5bdc5f33cdae98deedac5b2b74bf12834ce1b73d5eeff3))))
(br 116
(pk 8 30 0x8b22bfd68b5e57632628115b49ebc514c59162e65635c8024602ca566dc8b4f32a98a49d95be5c68340cc45686a5de3372c0326a04022327acda4dcc6052a455ddf864d5954231acf1e2905fcb286ce8693ab7c87888ca62b0de51d27aec0f8b32ae8cb4e2e82da90c0fdaf927ade2f8ebbc46438a36e270d4ce3c9a26b129bcc438c935b84ac3d4d58f5a2fb026fd6b1ee6488eb74e63361c846c8ac78168d5d957fb21c19d9f9299a707b779b486d94235a77991697cd3b5215dc1)
(br 113
(br 166
(pk 5 13 0x2ccc99f6dad25d5c94a15969072d4bab92714ad31e9f02b88d79a91)
(pk 9 28 0xb286df1d52dd745a4ba0537d66af078ea1e55c8213e8ead16929bb4a7eb31382361da594948383c0a3af5f2ed95c951089da8eb128ea0f4f63db84ba13c1815722eb18570ae76f4b0b01559aa59f129c5f5919a27a0ecbc5158d58cc1da5727fca1672cfc391bf958d063eb1cfe2f83d5e858a6de2959f98e9b83a1352cae8be75408eadca72b7b4b2c5d236d05742322e04a65a444d2a0c13494c65324f2ba286bb350796996799f42f22077df695bc7455720f0b90f3432846bb6455ee8185c947d1bc7fe55a6265fdae4116d1ae6a16e591637990f106a6d155d13e4e6157bddde3bbe52d57ecfe0521b8f356d7eb9e176ea110c188cc7ba3910959291129c83ac8ae65ae42e76990daa7cd2c3e98c005977dfe37ae80ba4c576814692bcd3f07d636d2061189465b1afababb74c9ed4368c93ba3198024a4f316eb7195b44baa353a3d2c7bbc6a8dcb227b85d5e0f5bd02378f57fad19c94c6e050e4c7499f6546d694d3946336c0dd3469a8636e9940c056c9d9408a787779ed0cad3a0730374441c35c2d1a32f5c22dd2cc30ed79687dbcd097d1758d5e8d4093d3f1bc85e63bfbc1))
(br 115
(pk 9 28 0x244cfb0bf556459a4681caf7005a9a52534665956233468de6923063505a2c83e580b63ce81f7c53e3d4e2572b9ad3ba2f730734a17495a8c93c2e8b1d0fd073f094127be396e132dcb346814188c65b425b79949c6d5212949f4fe368da2a75cb1f506330758dcf1bdaa331f54a341f8cc5625558ae1c6d11939d1e5146650212ae9cf5a1565e234a1d6d652d17df85708c12aeb1aadd36ab78ba2718db5c1d6f1ea36c18040a2b6e358d32bde45d193f13bfdf5985cd670a0f9637f2352e9859c227c78659189c7e8112c022365746e5a0d3d08c8d5d12bcb96013d85e3c118108caefb37c2232d8c7aad2f4cfb34a370132ca184afcb15ba3468de15d68dee5e587409d1fe4637a2b7502bede59f643a7e1fb1e2b0eb08dab2c4d2803cb072b491ce141b2996bf16e9d7a4b34a326379139a3278be7f82d22d405b69fe279f8ff2b13bbd22c1c31d9dc2e8cbf02a045b6f3fc4f1a3449e3e996bd418085d02da8b645def21913b6b70a35d1a04bfcb7dc1)
(pk 9 30 0x1bf269b5720785c52dae0e0559e3dfb1a35f64d2b2997dc68564e63c7a5231589c67870fa439344e5fe50570e4d652989d16bb0baccce51a3319e789afdb1ec38cf9408ab6a5eb7ed56d0793d166fd7e173ac6f04a319843eaaed461c7b70ba341b6a104ad4a83aa4ba6b2cf9ab553f6d2fb25271bf27b711a7c9640f2c6df31a72503377ec965083b9bc5c929395017de8d4598f3c8eefcdd6e8d13878b25516d40f2fcab07f99117e72d852c599d5bae58cdb2fdb54ffe63737e4e13918cbc79bfd39a7cfbc934c76a1b938cc613da6369c3a73e8ce8d3d10ecfa8ce886a12fa9631937cdb54b10b24a0f21746c4dbc58c66dd3f8e8be378d77197d854692c3b1456533c9ce186f2f5b494bf3dd0759a1d231847755fb1ad584bd18f2d4da2fbf6b7a7967e6319961d97041f4e4cdfa8f285390e156e677b788ddfb3bdd98c322ae84c63da67a14ee7e3c24c2be4048d3a6fe5f07d0168c6de582afe37d2437e7aad354b056823275d))))))))))))),
(br 152
(br 115
(br 159
(br 167
(pk 6 23 0x1759f5d19b5b4c4e41aa49eb7573ae8ae73fb937178c698d8a334d540d34c4ebb570b9cb9dd5dc56aa7398b77dfe791f)
(br 160
(pk 8 28 0x429accd853db2e5e19acbb52d437906bea208aecbbea5fa1a3842f6e62e7b28a13cc2cdcc87b529fc75c98b85eb5f3d9fc616272012fdc99969e8f772ff09a883b6c806bd4f451859d7726c93d9ad72e39f2f4abee60d428cc4f5edce7f18589cb935c90402137fa1609e852918997904c4757364b41aba7ad7c5fdc2ba34f2fa9933974dc175acffda71726f71d6984395ce6e71990b46923c59f2fc26bbb7957c2e070a167b3aec900d14616272e4df6ae5ceb7bfd5417c5cd32ababb8bed59750bf429a9b8cc719ac1a196a37a5ea8c26a53d8d7dfcd30562ecb9acffee1b20adeffd5)
(pk 9 32 0x1698a14fe1b0ceb9fd4682e7697edd5bd23aa197f793aa2b888773be0b8cb7355a6f62788ca4cb216fb4fe850df261fec91a645675cea677d52886c4c1d7fa24a0641d7a627f5ea9f8faf610ef671620fb2597510beee78fbaa02597b9befd132385f9c092b7b7cd66f64dd2945deca2e4ffc7b3f79d7a333745c4b7acbd42cff52a281baa09ba9ab7617a96e7b2d5699441e75dcc6a09f3a7c355eca54f39ae4a20befbfca5547f86ee475a1cb93304773568a75727264e5cf1ad13c649ad0d1bfef25a68f13d68555835149eb98f29e8790cbfd50653c6beb2d66a87a94df24c02757178982ee26b81819d57dbe37f9aa36ab39b0cce5f88ccf2d7975c27af43befba8ab177f02764fe4fb9fce09f92010990b07f127c4e52b55a605cd7e37fb3eb2fd3f4c89e926bb3c6ea6984c52b104464ebaaaa19516a8357767dcefd595708baecf3d5df565cd10362e5bc4743eceaf220defb9ca286614df75188eb9665a928a32bb6abf554ff01215a613ec898642e736ababa14cf710ee1e6abfbde5)))
(br 165
(br 160
(pk 9 27 0x366a29e351887cd1ba0b34e8a25646b2c8e432f20e35aa8577350eafa948a3f0e8bcdc8e735a8ac518fdfc3a6a3628c0fcbf9a473565c7f8642afd8443511986c8723b2bab846c27265ed0fc3786f7f67eaf80a1a655f9553d0576590b1d698b8f6b6ff0bf05cac250d9dda3088dc2be1b1185f15f008f5418753d098bf4f35f708d94bf5c9fd9f7d4ae38cf6768c2c492a8de5b204bf34651a187eb97570b9fdd714bcd2f194231352bdd3c131954aceeebaedee1f85eeb19a34c681ff82e36734bf120b93cb68e63de0574b35025e83171a6d43686689cd552fc170af91e7e77a0875cd14a2979a5e118d848a571c30c734ef9e85e86d186652fe94529390bde6a344952ff8579f8a50b9587e67c617fdd06e288aa2294bd7e1d72f05ed52a798a34d681893de0ce06f62fdd48d4706456a21283165d82b9d239a65f8bdbc5108ea70e436752fc3b5458c8a26129f)
(br 167
(pk 8 24 0x21c2f5f84b1a6a55fb2e2761289ab284852bdcbca30c2fc3ce61a6a5ef4f45f8fc618a7f8d6a545553c6643752f3469bfc6d3f10cd43632cfbea8a1e82a4960102b96834693d124c6259d32e3b0c24df513a6d59429619ef9a7347e2fd14f60d67cce58432820d9cc82feda32ed666043a95be7f3ab6bfdee69b838be18af539ee7070cb6c3259a500aec3f31351decfb4dee1e1b61a8ba61377)
(br 111
(pk 7 29 0x286f5285cbc5fbeacf79eb64d15f2308d4467dcb83ba30bd2c52b5f1cefa17e7fa8c8cac1f48feb0970d771bcbb91c0ba67343452a90815eaa5736eebe8bc7d5cba62b6a1f5235ca3515f4fc15f41bdcbc5668c52c36e4090abfdd3a20d2aa35ee05b6f6ae94d28db06cee6aef6531a09022ff64df51f57a8cd17ba337f18cf20903cd15afadd06949aba6f1bac2b2b85e75804da6a323f)
(pk 9 30 0x850d8ac1a32fd293517a95bebd77a92337f842c30da94865e759d7dbe0d74c56b906c7eab19bfcbf170722050e52992fdb2652df2b9fec242902866a75aa71d1594a95f50e86d0c3f326167dbe5fb4d94daa37fbbcd33b465ee8d05f9add74c6a3f08d52ba70c9d147d068bd45f77a1ddcbc862f1fe1514d31990beedfab09eda3e83e04409391b3fc9e8c85f162cca6a6d1b7bc4fb2709f79606ce110f2a88bdee28a58d7f427bb3a068cf51ba82f6990a2e0b87bdc2f68cff8b74c652f1f91b3f204fa1f48cdabf10e45ca189f6ee32330d9857a9597a915bdde0db534cea835db71fafb496cf97e8a0d6cd14656df3999f6791bd8583f0eddf06a2be14e46c27508c57f58cf3abeb3add31a9d4f423e68d433cea95d1a7ee7c08cb19adc5eadc3f31734a2f7146eb4092c650e31371b03c3657b4322e8b115fcada62cfba66108cbc68db8a3df272bbd81eea21fb7d29a94a9f6ef1d7436d5595404d44d4da8186529898d76bbbf597d7cf72b7b41))))
(br 171
(br 167
(pk 7 28 0x526252b29d4ce4252248ad371b9d38a35a89c7f2f69beaa2d6fe21b5d24dc240355f7aef25f8d6c4870fc49b2eaf1eea70dac629173ed9aff78c7d5fcc59f54ea522af53e2c4528f88fee4c02d7ee1a636c562a4aa8fe2f47)
(br 111
(pk 7 29 0x5cbdfabeafdd32598ceabbaa70071a32d1cfe14b0ef452b4a7e80bcf594bbb689ea8dee23a90aa463f1cc345f91dee51035bbd645b5235e43f5957996c9318167584c7d2978db26e99ba7c52a097d95c0b97a69a8cfedaff1bc6472be0d295ee02bd6b22f1baa9044fa39ec2922e4fafcfe7b3505ccc5ad)
(pk 9 27 0x15e5795f69c21f8b9a60d14a0d2ac57c36f37c8d42be43b9590db0d48a36139a360fdeb002369653f95d3bb9d6290bb1bf4cb1a18e14b17fc1d9c27ad7da28538a46d973389b3b897763e9cd1722e2bacba795a91ca3c4e2822a91c465e559775f8bc059a31b235fd78d030bc59e50c9c63ee594585dee96bd0345c9f5900d920bb4ccaf583ff76a0fa9f12db6bc094e02f70b93eb594eb8d05d951c9f2492c0a01b24d33d69174d650675bdd7e5914a9f6305d1675238d4fa748b0eb51b00a3f1841a2953e1bcaa465029cf5cb32d928d7b93d694a7ea20fccb64bdca259e2ca47410c5b475543387ef194a5ffe8961fc5bdcbcfd1d65536916fe4fa3436e5aee3f1d131953e45aa8e9a944d37b9d455458b9eb1956944cad5b44b0d8983f7261723b28bd9c9f9cdc7f22cbd763fc88a357c8be8aa710f7a9f8ce836a6e579f56f6485fc58b82e9e07e2ee7e50bda6f77b)))
(br 177
(br 111
(pk 8 30 0x45bf783dd1b9d53a7ebd3a85c1328a1beb1189307c5a04869f0dd45ba0f7385e14513246bf842879feeef73d9acd309ec6ad93c3e020faeed285e17ee98c2e4fe7733b9165e1f4707cbba7f288e8b527f88d9502bbfe9e49f6e797594b6d4631a64fddd0aca6a32da7fb2aeeb26a6d7ace8cd309b9c7a92d02ca52515504617f39708efcbb9eaf07a8dd1a041f0bd1b16a24342c8d23ddc0211c5f291af58dec8a3376d20df5b64ccf5ce7ac7d48b2ac9d64b6a13d2ffde685b77ad3536a2c498c954f58b53efd05e0a8e489443e553adda07b184ca45f946fd7d4b60533cac7f7d6f54282bff7464f4d5b95ce8cfe8565593d8d6a30fbf5fe7ac8e5541)
(br 210
(pk 9 27 0x4b2ecda2f09c85856bf29cae94b427676e41b52eeee434b0b5880adacbf496a257488ac3b99f65b770ad7e830cd2fd49fa5e79410ad9cb6214be91338be7e1786d024b1389c59ecd312c7d55e705376bd35bc9f5926734c0ae59044e0f3ae8e14647288aebb5dc6999af496b6ba503bfb9ecaa617d5e34511b174681597ea7a09c525f164139d445b2b489d4e7f1ac9edee552d4336bac2e3ea8e5daa85b6d4ee15cc59f7d5762e277b22aff9a80514657afdca1ad55eb22c5f7d6bcea759eb19a159dc6574a470d9b4a2c9079952f9d64dd0dee172ca7a9f2ece680b29a6c97b9925117346052fdde1313d05d9285cf8065a735b82ea216fbceb4fd0a6beecb805f7370bb2f647d4033594514cc23fd132f0d544033d9545f7b97e1334dde8599506b2fd3543410f528ba8028b3485a38a29f1f)
(pk 9 28 0x1783e52a21260617970a4e12774fc223ec5b2b24cad30bfdcda7383d64d1194593baaf9b87dba2597d54efff22d16da2f9442214e86bb954bfaf0090f29177add23988ccef1f169bc89dfee1aca31331239ce325f199a61eb677abc6f64e76d07bd604e5deb6621f5ebfca2dd13078cdfaf66a024b3e3e5e42c24b6a17bcd40e1778781ea21dfee915191c71af47d78c669dc25fb97c36f7e49df031f5376d450f91d5455698960f34ebc021d7b8be53845c2ab779d44ec9579b8fabd27707d93c68136a06e8c6bfa7450652bb779de1eb241c0faf2ccfcb2bd1fe707c1e5273ada881e36a5b9a25a8897775914b5338233f39fc64e28bac5868b68be76b74dc3e2063f65def77ac0f924aa75c1f8b7ba7e5bff7303be5176492a874a2bf24fea899c954fe862171515fe68a372be55fc93f604bd64e7cce217ee734bfcb8a30a19b4c7c4eff578f6da759d7195dc5c25d787cd48a2e9f)))
(br 185
(pk 6 21 0x375cfe89bbce7d32dc993cd7e2c61ca7fa8c9e90aaa0d7b8bbbcfd751c9996d1bae897eb3167557beb433ae27224de37129654b209eb)
(br 198
(pk 6 20 0x16ada89057707d2c833ea144fef7e84ed2896da0ebc5bf87c4954910134ce2f58cc9f6559)
(br 186
(pk 8 27 0x57066d7ca32d2e3734cb890d8f9737704b6a92af024cbbfb9c9e43a7e85dd39c6cbd732e4f6ce3d999f5374c9850a331f065af9daaf3d8cf3e118ac1f33fd8b36684dea2f5cdd127a0487118cd9e15c2b883b9dfd9f8b27c96a484b286bfcecf0cbf4abd7b92dd16509527f41f51b8d909f95c99ecda3acb99f1f7d5b35ce27bf6972365c9af8fc13fa5f19b34a378c3633ddc754957b4c1f83f438e8669e8fb9e75f6ebcaee5ddb44f5c619b3b85bbd1665ee73715eaaf73c52fcaa3d83a24954fb79ecbb89063a33af33976bd1f86c64c9f16f7dd17eddca096eb5f0d7c24a4afe2d7a616520c9e32e7b28cf779c1fa2d73142717e0709a9d767d842b3ac36f5f48815fa3335f27b2469a3f179ca6e891859d3e2a87ecfb66b2ee22d1265bb9cd47fe0d)
(pk 8 29 0xf2b53e21423129fe773ce637e219d1a468092da8e636634318d7e05778e62e78c8bbd3f431fcc9fe2432f5a349e97964f5145dee70d8ad031ea86328d317927c4ce251411b85f113a3e27ce2ef209c5a9eb1d1f73d77bb13f146b1b8b4c2730fc9e2d09d96dcbc736239a0f78576a31510d8057ab608d1afd34cf61b068459f3993d15647d0cbf72c266317ea235595ea8af58dce9489c96efb7a1944e60939fe957a6230b5008fe12a4f3c8d6797d969feec12b8c6b27056b5a65250e39f8c73f2398d836656c2fcf88d53a1431cf8f5b9aa742f38e6f6b7897fa330f))))))))
(br 133
(br 159
(pk 8 24 0x865cb75b42a292c567d46cb932411fa57f5bdfafa9da851919b2a291c337bfb5ce425c9bb98674315a294ae7bccc9cca61d23aabc8f6e7ff08eaa8a32e7bdc9f63a6af35a798ebfd9f790f91ad37265bfdc2b4235f869b3ed856e0dbf8b817735257ae75cbed7267f7b90a6c551f7513c5e398df129021cb36b79acb9175f4e4c2e0f279499857fa2b992682ee6537932e855bd9dc1e6a42736e210fa15ce75b2968dc6c8265378a37f14bd7fe279bb2788329eb9f313dc99494c8473fd3f4044eb955b23fe1bc9fdeef373cce47374fbf90bc8cc46e73d9cc7d657994c7f27d4a06ccb3b99e561546ede7534dc57717a6dfe1f2913)
(br 177
(br 160
(pk 7 27 0xc91224e19b0ca15b97af92fc34d030c4bcc37accaacba351c23aa95c553fad1710c488b9c2d08b9b38050617bcde48f27d95360889131df97594110516d104565e69b097adf515b9c6f29c8050736ba515ca65ad39a372c7d2a8553d6250cbc871f52f6575aec4597bbd0641cdb726d9de67392c563615bbd045515c83974f)
(br 166
(pk 8 28 0x9b0bd9bf29eb61398a079589ed4869fb984f6e8e24aeddebd7afb9c90844da0f33a35029b2b1d40c8e5be72ec5e6a471d758a4dceb0da989e6d409a8e8b6dd68e62e4373949e566dd362f12c2faf5495a281e2db6ad210bd789e12e6c26534fc367589ed6b2113af397685034116caf17124226a05d2e6c5b133ca7905020d896af0f3555bc9d4226d33f9c378e7c63688e2e110093cbf795d8da2b9544ea41b81350ea0882016709c754c42c27a566f194699ca6e8cb6dfcc078b91ada739795ea426a79b42268cbd67856a64dc34699f1704ffcdd2f3fd98cf46acd37d18bffd14c75d5f36862b810be2f02d1c2f1592c2609a95504d1afd2a91db96659af53d048d20d35a89)
(pk 8 25 0x1916f9d647e8926ecc367b46ff9dee733888b5b412ff7eb516c336dfa83610ff5345eeb20f65d566a8540bad4c2dfd4daff861e5d77742aacce4b3d68123c4e7309f98b6ec9b3a0d35b579cd662f2107bddfab2abf285196e0973cd32b1a6ff8a279d48422b335a3835126496ca677939aad5e2e2da09fe5e2417dbc19d7339670dd105d09e56c267579968858de2b34422158796ceb0996a049dcb651b9d13d04378d84147c504edc433f4098ced35f2d57a150c5f2dbcd942515b479b680482134534c25948e7517a914c4282523296aa2afb5845f503bb4db4ed3bccd3634d1e34cd6414dba8ad15facf9cd642e857f)))
(br 183
(pk 7 24 0x1e34d90d1dcf6e9a8e904f58b63e07d6b988cc9331f4737b21b2e1b7c95c6daf0f9e4484f3f1f5b83fe60f9dfee45fab668cce6e742090f9ede371456e94cdec83e64cb8b9972b5582703dfe3a6d5a35f177ebcd0fc836ee8bc1e9a6be567d486e77207a09fe42d9327a6d3abf628c9148c6f643356aa3683c6d30b2536d33ddd45685590b88ce6ab7f)
(br 198
(pk 6 28 0x85a507a7ee8bdd6f72cc6ab22eed361320892459a212403ef2a9b445c4cfa7884cf8722ff43e7aca402af34d949f59)
(pk 9 37 0x36e7324bc1bcbc24e199dce1b5b450eb12f5936f616dbdd84fd9f985b1d2f5a191787c045240cb6278832bd45e85238f95ece6983e9b7793ce6cf8ccd35799e570afe33772bc90a9615c56dd4293c3f33d766999f9dc41ff985f0f8919c27245b149bf70699b93f9e6467caf371048f8d3475dabd3e550697e2e49e97e698af94dd1bd9f1209bbb89fd7a366a389d766eb7a7c2ff391736f7ff17177cf2945a19eb39b89ec747ac2e2b5d9ece6e693d366799c750cdd16cbfe5b6a07ffcb35b71412f4b767cff715d7afe7bee9eedc17b2f23737beaf3f733cd17915df55d8b6a316c34336467f1649059c97a4922daf9e3fd06c83ce73fbc5b69b2eb7826148baf16deb1ad7e33184cf4299c6686f33d6d9ae223cf8b6f619474565399543ce273139ed1474ddb465325ae2e732ffa29b4967ac827fab0672a355bed33b0efd4333d9269ade850686f158f1a68906f271b12d687e2baa8d31bcc8666dee2e5ebcad8da5523bcaf51ccfaff652197b9c1ee2015d87e138a03ccf17b43f16ab649a6ca0d0fd0aaf7fbf8968245b53254a1)))))
(br 136
(br 109
(pk 9 28 0x338be0cfe633387e851a3aaf5e91bde1f7883f1599d485722cfaa505f54d5294571269e1b47ac7fd5ef32cc2e27d34506bb217cd079441fb527c422f9a624ceba34d17133af4aab93598ca4a26a0f09b5ce9a0bdc3d89c11698e8cb818fa8d37e2c82da1a55297c69a3c418d6aa9e819fc22529a8151a1f6bc5f20a914ac6369a67952892c91a68f1b5545297ca37631a2f895e5e6bbdc41b523c35837b9397b925ea6bf346365949413dcf6e69ccd49ea2796710b248ce13b4ebc2fc5878573fc4f42d9372f27f20e52a3516527dc52a08a567ef15475da99c2663209163f35ca2f717cfd6c6a1545d162fade1c93eb9797579fcd9e452a3455172d6fa2d7e29b509329b682f3f0a71ea658b48d2f7077e9eb2aa053f355105f2f029de0b1f4f3a70bf88a5cfb079e568d47e3d4d3c1a7e64e774094c536d4305e3445ee1510f565f34d394429dcd1194d3f32d0cdaf21f898460bf920cb4b7d315cf78d0c9c0beb20da996139b168ac3f4d826a2822413f76bf22caad5172d19cac2b5cb68bf1311f3f1b58c2b33a91add302e56f232da5a133465716f8833528b7aa1b7123c9f468deb2d4bb41f3)
(br 113
(pk 8 25 0x17a7364d15e83178d2972c815291a498bf1673a7c511ba9b422e811262f93cd6c2458fb1481e2079c77ca7f420cda0f4f8bb50cafe773684c9ee59489371ef01e2eff0ca9466428ad315e731394a2e73c093c26120134ca4d5fab9f32f43bbef6204599673674eb7da658494508baa8fe25a9bf5deff26a04aaf341117beaf61d14cb2a8bedd19935de296356c816f9be9b4325a2c12d7cb8c4e32f74a5288ff02228bfe90243a7cc82ec279a09dee9a345f40ca2b7aa13d6d36b32949a7342aa75bcea09177e9ec664245e207f382ffedf59f7)
(pk 9 32 0x7b81458517dde466b70c2e810175a136bbccc8a48b90555fa5ebd68d4d85b2af7bcd49de7986d33a8868fb21aa3dc53e098a31a9b1793df585d3f14f994c3f3ccac2932b909acbfcfebbb8a345e1fa6ca28642538aa4ba67b8b0a264fe30bd96d774da34369ac34118614512316e28a2a62b8dee9bf7543316c68acd73e82e118a57daa3597529fa8f1654a499ecd6ef3223dcd5ea48468ba6e062c7b1566cfe1fa19adc4da3ea92bb948bcd508aa534113e1a993fe064286bbd936977ef3a9ff5e79c38aaebe296af905f6ae51af588227c17f183cd5d77208bd9dd666d1393d67b77993aabc4317d30aa6994a8f795b1c5a9a6112949e513a85c7ac3c87dc2b4378cb8ca22045c0d6a1f907f4fa95c73e99ff54485dcc90b64d0abed3f7d65224179b1389f0b9edeed4458a36d5a27e70bae49e47b3e7300dc5367b7b9a6d50a571a9ad0e658a133a6ce22e344ea21eb12bf1aa6ccb5dc5e1733d5f6e9bc62b90d98a5fd76d53a6a62cd365515c7d2fecb285c178d74ca2d578ff4f3560b91e7428c5b085b167f5941df)))
(br 112
(br 166
(pk 8 26 0x29984533a33f98526d680fa1675e6dc13830dfea8a375b4691c9e8dc866c4d8fb2cda7f86437e90db8917a867e4bd56adbcc5a651a4381bc6798a75856848112cf06e1e754f40c9b8a42aa3a9845bcecf8eac449358969e3993e28d642dc7535b3e2412646e1bfd09e36866e5a629b453599764673b48e368d457eaedf6996f3c442dc09a5aed158976b462d28487522bb6a78cc3b9d53bed421232626e556d1ce44d766a65c19faff454fe4c7526d3dcf412683a2bf422e704c929b39e8c9abdef8a6fd3faf4a52d45798c8cfd30789eddde457b15d58fe0d997e87f67ddf976e0f9bc2b8a1fe14483652f98bf6798aac357b27aab45dfd5)
(br 182
(pk 8 31 0x278f556690b20e11056a51910a270cd46ed13f823c991e32d3bd98d49ed2c2bfdf567c65367f27732dee6b34411b7bbd03cee2cd9c167badeff23ce90cd4223a7f61d4945779a2b799641c927b8c847ab8f8146bbe3139dae48df16b57acfe843af66f9894c5601bfc3274ff945f32e246dfefc41e10ff9947dd33f9029b1b3ff74562f8fe66218a6f85bbe86669c9fd5971fcad02bbbdc666b32299b27363afac9ef714dd652935021f195ea2bfd0787304d3c7cb57a9ed56dcdf716229f9b5c2b3735b9ceb25bcddecee5361d49456f9ec844227ef94b94df07406b30449e3227a9371095b5c9a3612c3aaff4cac45f55)
(pk 9 35 0x16614a3331ae11d4e8bdb663ee9a3594f629508debd1d72493bbaba92b3653715b988fcf8b7ea3a7b1929eaa59a1c366eb0af4666542867ba956fbdfa0afbcf6555dcbe7b8a54f3277dbcb315502bbef3db3bb28e971a0663aa32feed7106112dfb80867f779212d9eb5135067542d9952bc9eed7154d7857d43314bd1cca5554219212d5eb2e85157f4e68f0c99819346b3d6d9767d4940ade8519aec85847bc33cad2945b146f19bd60acc8516bf27b5dbf4d77d549199f6a16e294613d7eeca2b6240909fad75e9846b8accf39ee7bad8b674b37acf75a1d6950c251484496532acf24eba07de1e1ae8a5287bea37b9cc449355bdaaefab1ecea8a0a386d6a9dde335b7d46bfe90aad95fc8a0e6a55b0cf3ef623cc9a923d9914b870a6aabd4223f9315486042a996f76f004aace21198514ad5ab1c9a3f9c67f545b757f14af5b683e2d9538be3eca33325553d7a0f957551a7fff3dc77fbbfe1a05ceb7a15fa19dce335e94c968bee7f17b4493441e426d9135d5675e27b9ae9b4291daafd3dd666b3dd6c6cf786627b9ad5676beafd429aedd6f651baa8c9ebdf)))
(br 109
(br 125
(pk 8 24 0x16ceba61bdeb352a86d568109c8dcd0a7592990a2c64a52d1ee1e1759429642e2dd9a956f368f587d3e294ae2dfd447d581e510f8b7de6d5788f1717c1f75f05e7efd21550b65552a2bebf03352c18ebed1d1a96bd722bc5f9066b68716d9c3aaa9e8f5bdc5c99ae211727d7a34df5ea91dee51458a52d23cbefeb32d60d91fd306f8b1ad1e335659826b30afaa75d35bc9f5599874abf9727b88c8f95657a9442aa8b65cf7336704f6bd9e34331955b52b0a57b9eb35526cdcd7115caf526d27d6f14b0a510aeb446294d6ef29551eb1f07ec8a58b33b1)
(br 111
(pk 9 37 0x22fea4ffebeb0f95e5f80cd1b246449909edee698ae133196f7daa1f289b54a0ff52c1a35a7f29b6a0fbf9168e351c9e45fd326e048515dfa555f7d5e55e6d6a87dc1cdf24cd5c8f532bc5ecf435df53917ef27f0f903361333bb193e8d2d9b53420f4ee63f1449b6f1a84fa2e6df5713594dfa1f88d3345e7b7d4d34b359ddf5a7a45a9c9b5d33526c377c8c3eaccb6e9b249f7136959bebd48465d19fe511707ba6192951e4597865f55b08d1a29c32d52b13567c1c6c9c285ffee8dd327a5f96c648485abee0eb78f85f6d861e374d1a36b460ca24d918a2bf0fc634713d065e3690b47be1f5a14ac60bbcba6398f9782eea0f86f528cba6758b2884d0207a987e865a1d7a6a494945acd0a2fbe19a2944f17f253432d2cf7cb3af16baa386f3cbea8f593a9e56c67bcdf2e5375427b3e26ae4de5b7fb54bca255ffd192b1fefd5ead579e97e857799a0d37d4e5f541918d6daaa1ee1dff42fe9af43f23efa34b978dabbc3e5b2a9341e14e2b8ef52abcb9f72db7c7a93ee25eba74191c421a71a8f6a41ad3a8aaa27d57e268ffc90db5eb)
(br 160
(br 123
(pk 7 26 0x3550a43934b5761f8d60cd335de564ce1aad60c23deb26d070a69ba3864d15b2e26e191936ce288996a9435d5593d6cf4b64596da741acaa9171a173397e658f5865b65dd1bf4d19a60515c560595734ad387ebb099eb2adea35b78567d)
(br 179
(pk 7 20 0x7bb2e6b8cbb3e295ce1d5f23c322e3759e98ca64746947cafbf4b0cce1311a0c5299a6be4734a23ccf737a81b6bd32f545f072f4322f76488670cb65e39fe8fd1719f7917c4849b350fc74a25eadd399af8b86c118b9cc9ace331cc51d577b8ff9ba17479aa272a58533e4d69ccf91ea9c19deb9712be65da2744d6706b0b9d26c299ccaf9069f19b8acb98acb64257)
(br 203
(pk 8 29 0x42730aa849b2b7e8c8b82f2d5f8ac5b368f16dfed73bc06f726ede4f973c42b26e15a972be0193e67cc9ffee5296c26e2ce158cf4ea89fe672a85c64b6750ca94d7cb935921774dd1b9ab95f61b33aa9728727dc47a88d1a513a8113e9d419a85736295ae42fb8e3ee329fa348e75b7d98a52882193846ae56e991cd3119aecfbf555f6af41d5fc28672e2e42ae53dc4e6a15aa167f8bf2f0bc66e51a2944452999d7066ce7cffb7aec84b617f788fe2517ac0a3720df708892326ae6bfce96cef550ae6ca5d5)
(pk 9 25 0x67beeb21715cb6ef45954837468af93e4f5d9450c3a26ef5298c42cb0b31a19968e33d670a23ecd67e2f2fb9b16dae042d4a5b3a6723a6daf9365b23cfc5567a8d5bc85166bba97e13db32fccb99c33097ab347a8858aa2f066a21c60ed4d1b4e133197f6f14b1a4704c0ab9346f2d38cd9f172249ae14f6757c8f3072d3a45ad8b33a530eafdb846ac1ccb029a33191c9e2f2b80baccea16ab8b633e208f57d7acf8b99655f8309a343ab39b3505d8393ee22fbb10f3e2a8e43b6f375e941cad33ebf2cfcf5c42f470760da8478b971a0643c9157fccbb50ce9cb4fd6bb5f2db3d157f2e551551cbf46a89ba050ae0567a2f3442ba884d37f68d70b91e9f86cc6470bd9617a79616c941a34d5c4fa1ab83b4e5521c376f1acfc7d71318e91ca2ce56352d9eb1d35d0cbedc9698c2b8fcce3195436e24f33a1958744d1a1582e5e6b93d1c2b2ab9afb51613510ed33d52fef5))))
(br 180
(pk 7 28 0x359bf4979170b4c64cd175733b3e2fa7e346a2ea48a1191adeb146359dc527af886b07a16426767d1a9b3ff78afbd5be5e5ea7ada83443dad493d6628d17dc45e526a5103d9d36df86b6b793eb217)
(br 159
(pk 7 21 0x3d294a75732b10b5b1a29ea4a15fe42a49d57ae627275cb67d559af8422ff682664faea8d17f154fe86c4e4c2fbe3eab6551ebb3139734ebbfd6f42ac8cb7c171b1197eabb905c26bd2ca7a343edc9d4a3c41705d0b27815493a8be3a8d126cbace6c9f)
(br 158
(pk 0 0 0x0)
(br 102
(pk 5 14 0x42fa69ef2e0e2fb3e7b294d45eb6fd1545c178d)
(br 167
(pk 9 27 0xea8f35a343aa7a7ecfb7c22dbdae0ebd292924ff2b32987e3e9d5f5ef85fa986297ad7a15f072f4a57073a33fbe5a0f65b6852d1dd8b91f548e83c657b1a4717e5ed31b457ea9cd9f0f2f891578bcf5b838ad0c2636c683da6477345fe22bd493135f67c5769f788f34de5a732c498be518cd3d9686b479bdfe6a9588ffac47f072105331b6acc22326e89f5a9c47d5f238e9d42637b545e32d660ea502bb47c2d888f21cd642cfefaa8419a376ef26a198cd189b9dcb264e8d0669f5e464fea5c4734fecba0cfadf2f186cc873fe98d32f77c5f18f16a9cceb9a23ad4796b16a1fd5f6b75e33ae1f93dde3573ea6f7ae635e0f0ae660fd0887a66f9f5b5e5c529ad541ba484fdfff145ec8d3265dbe32b93db58b0cd2d67de57a8f669b08af334df6a7b28a945acf47b34c7e27bde0f67)
(pk 8 26 0x218de458fc3349f7ce3fe3d65e7b1937d54dfaf67c9a2aa896517f69fc52b8aafae94877da1b199fc9ace04f07e55e2e3caa8dbbe8f00b9bd55cc528f0fdf69fd5e561f50acdeaac973595257a23ebc642675295561fbed3f851bed334e6110987e2f06ef82edf6a14b3f6776f8aa4781bbe5297866a7a18389a19d58ae4e2faa324c4eaabde32d077626898aac602faacb77c6883df6a15ef48334ae6bc857b927a27abf099d3eb7d60da9549e15f4cae34be43fbb20cbf4f46a616d3877bcd574cd188da74d0da57f5f67727da05cd0afb84266332d0b7b09a2e6aef2fcc6528e87f578777c3f4f44e272fb5084d9cb79aa2aa94d5df3390bfce722f954da758b1d7297bc5565bdacc8e539f2de75779be64aaf582f173a91d924f23cd337debe27d)))))))))
(br 157
(pk 8 29 0x7b91a297979ae5e31f53e9b27c8cf75ab974de379a044f95c9a2950a69a926b5bc9a4fe77d44d1f532ff2314b362bba764b3c433ba4224df6d3dca2df48aeca56c0fd72bb9e605cd15ceb74de625e3259a9a42675f6ab21ff46613546186424a958765594d87eb793dc5d3178163abb4896cce863e07acb5c746cb83964fac399c834b659672cfb9ae4d1cc3cb30d02f316de36d1994a19ec8faad8b557bbc8e55)
(br 164
(pk 0 0 0x0)
(br 106
(br 123
(pk 8 29 0x389d3b20d9edba0f713da585c1ecf934560da95e7f5143ebae7d5d37165d4915d6c58dbe313f06698da8f37cd16e835149ae583ca53db24eb91e83657f7b80ff7def54f78104b74cebb3ef22b2883d02dd6112d4b1647b54d36790a812894abb5eaf25a75a92f73ae678acfe4d6b90ab233f9cfef2e26600502a57ba92cb91e6bba7e63f853173990ef1ba2818440233436b26b459454a3e3db7ccee70f9849fb78e68b6fad86a94a6bb8afb23c3ee456f65c7cb62fb33a94b668c7aa8aeedf3ac66c3)
(br 113
(pk 9 27 0x8ad5108e4dcd0cdaf5818b17229397da4f008493eb96ab245289da70a297dc85216bbea26dafbe590b87c9f19dbc8545ff96d97065df6b82e967f17c853a218b099b2ccae0f2de42c1bed4f9be816d03f6715ef52d8396fea9e7a40b394a4f4b70cfac86cf425025bb93a69b0fa18026fc68a5d54b2eeda32efa7c1ce5cf3d6fc2886f6f3db91eefa1d5b07ce7a9d9c0126f7cae5bc2ecf44f5149b3a8afb7d7dfac6fcdade2b9a25b593683d0a1cc8743eaa58b7ba2bfcfe35d3e2959e14e68ebfd9424a545b54c802734d8e309ee49cef1aef7a38d0e2b82f1673fb87e7b85c4992ed1ae09174fb1cc49b4c853dd9ca30fc25ec1745d5df02b8879b3adc275ba70af705e7e1db782faa7b8fc5286936ed1927aeae670ce4b17b56f7115dd345bde16cc7c9b39944d337c5ca55ea4d4087c6f0fc6b94a641e87f44f9923eb2fa9b467323dac9d7119c85e78b0cf16848b5b3fc9668b9aa64d6b78a7653f13875094592ca8a3fb697ab6f7df61)
(pk 9 33 0xa5b41eb27b459aedd455f5fe67aac736719d3e515dd6acd0a331451a5b3dc34d8b48ca64d1684947cca513e33ad713d9086716798b8a5ae29ff1ef7ab63cc5dbe9e16c8ff34d2f466b2699ec4e4d27c468a59ca8579a98b6df0699c650a2bdc91a863f23453e63d4ac21528b7a7d693442b62f89046ffdf9bf232f0c247c6788ca227e28254c3f39a3349a831589ceb4daefc865b4b4b9670c99fe6299d35cf3b7c087b8a5991ade67b7c565b79afabb26a6c570fc86a55653d522c5dc8c8f13f642e7b7345778cd33464090abd48d6f14be41ef38337f2e2975484483f4382e74ce2bfd16c8716175988c4e52be852ea96f292c7d3de34f7bb1170c2e3e29653d87d3f2b5922ca5346bb78dfe2b138ca0d647d5bc1ef773aee9f2de1f27ce69e87e9b61)))
(pk 7 22 0x5b39616a94e5efc589d6f3445bf73dcac2e36e57d6a21f82ed34d8ad4a7f1bd8723dce69bdcb6ff795d87eb78ae671f591f49665dbeb78cc8ec3ac85c8305ef5de86e58ae2c179b17d143e2cc9ca2e6a6c3e3f93d5dc4eaf3ac7d196f92cf62e8bd5015f510fad517ff1b05dde8374c43171f2f)))))))))
(br 157
(br 159
(br 134
(pk 8 24 0x358aaad8ebb5cb509763a5fa3334ff8c2a2291abcaee13629b4d0c4a9d0e96d1cb23aa1295e325d6651098aa1a08b402869b3ad9c2fb86c43341338de63e981109666cc8b2b4b7ce4be706ae46f07b3e8aab2945f7f9aaeceb9458e332d4d91c8cd2ff469d4d4a275c8e5b211390e4d3e88462d5c42663c31052e69ca2e61d98c4ae2d8cb5aec6aa234baee8bc81fd14a296cb937daff3331c823a5fafa05318bdfe312b366914affb26b6392e5a4d59a6c8cb325c75cea38f8c577138bca45566671d12dce82bb7ea0426b919f3)
(br 178
(br 102
(pk 7 23 0x426fae4b77a6ae29f221620ae7ba1ada166390b1124aac9558ee0047cbdb8b64d07fcb83816326710b5a4ee6795504ebef2b96e62c72d2935733c5e7398b1ccf67a179894b0727fb8d6f2f83e5aba33c9abec5e8133e53a659aea58abae5ee74436eab02ccf20b5154035bdf525c22ab4563b7cba6a4b5e91884b65d12e5b92b787d1c6223239be84ba4bfd)
(br 219
(pk 8 20 0x79b3616955bc663b11b8ce4633f7a971390b56698b98a2525967258bc4c55cf7015a0bfe4c5a3349730ccc86b36fafa135cae89a5e846ce5eefb7455c92e5d3df492c23ad8d12d895c676ffe87db8bc9a0fa8b28b51c4e2dc36f9092c6f72131b88ff44f45622383cd6e7c93f4e667cd1b988dd6cbbe62044b42c514ce5eef8b4974684fc9e6188edf5d16a3749a4cc4dfd41)
(br 210
(pk 8 30 0xb60e956f63e92e466670bd45565f6fb7066dc649796ce69d2697c27e45b52758bf4b2108db0b651725fb7074a2638ceb25b29392e09b933f1bf34468e13ae8e6b8583bb99abadefab7dbbc602a3909d6ca4b7aeab35c316ce6aacbeb45f80334cd556336e5a4bb116c84875f4115a6fb712e17d69ab14106f212daaccebf7396b292cb92058904be5d4511d2e6be63084b892ce73919691c63e625e04c938c67f2e6964e86249794120dab765bd1644deee205738fa23bd0e940ee26a5cd0fa74fdf27360db89c96ca64b52198b3933c5bce83a52720da8c99d94d5ccf2f5488db0b074ae7a55178c96e628e5d1896c64968be6430293d65293551b3)
(pk 8 26 0x73a5c4bc0d1a52bede32d92cc2ca25f48dd930ca233938bcbaf304ee841e3aadacb1d56c45708447733ef4f312e41629a376ae6f9d6de2f15652b765739186e97691d3507d4aff17fe8dc6b6ff73ade626619a52bc6f347135faba17f3fc77f8cd566b47289a89c1e632930e6b39e9d85a107768cfd65e218a1678dd7a3fc7ff48e524607af4b7aaf38aa9617e84fde29dcbd3731f31a59c1c25af31d85de9725f5b1bbccc4965255fc71bad9aa0bae21e918b5178d5c7a542dc37b9cccb925d0d6cb912ec7cc79b15a5d07cd6e715da4b6628e23b49a66ae22f37358c54a0f258bec3b3edf07ffc69fdca0fae9fe667fada7b03731745b6ef3f7))))
(br 182
(pk 9 23 0x820a74c4160fd334dc43e2f355d9b16a6d2e2082cca7486eb3c95c08829d81f55cd918b772269d6fb5877b94a421f119980f4113107cd7d6937c866b0ccb3e9978e9aad8277a9d32d93d346ce74cd7839be29c3e8bf48e164d5be68755663089d8d2ffe4ceaab3571999f672fcd6bd7bdc8e3727be91a6d46a0d3a599d9a5ccb7c9ade19e7c9dd8e630695464a57bb9cbc7c1ca0bed344a55d29af98cea279d4de294463267caf66c71f6e3126fa80b6a74f7d56119b0d7fcebe0d3571261384df5b7d4dfe9bcf508b665f9c3e24c8464a51bfcdb8ab2f0a542b3edc7c9b3237e70bfd2975dc1197aee9625938761e5df28dc6e65cedf2590e4d456a79f1849a913509064d1992d7735412abccbbfa103d31d5a9b59ae44ed21f7116c5f8f9364b9acc7c4e987955b8b625c7d3655651559f0c6e75bc6b7806c9418ebdcc7e234c7c1f528df7dab1)
(pk 8 19 0x9968e9b74f5cbc667f488c663dc478ab58716dccc3b100f96a1162216dc6f7a7913422d16f1dd186e4f23713f34ec6261f19fe478e398e79f1bc84f76223c510b4c47ff119b8ce18765ea134dce6442864b11d974896c4eb1bd4a312db28eaee51bc6cf99dce8a4b228c53cfb52c3b528c8dee75be620d58b44f54942d6dcc97138bc20b10111802ce2de734fe865625d73adf33cd98a44d7225cb6cfbfc6556528dee76e12ec5a52c47373b55))))
(br 171
(br 158
(pk 9 34 0x1cb7795a1faede7a4f4ab9a319e7e76a3514bab9639d633840a64b2b393d5cb6cdac771c2973b577a4e76a19c5774c3f35488e36e4e38aed8ebebca94b2c87e5ac4f5ff70352adc22f276a2949d564c6053eae5cf469758ef75ea75b2d989e52f39577456f3aaf465875902845c5768d3b4c6e9a29a949f572f725f8c6709dbf34d2af7b92e91bb8654b91f921eab4a5771381605471692cd66c21652b42add66c7313523d72a2593b5d197eb7b291da5ee6e518612e0b0fd0a76b4e864f793acd63adaaeeca3ca3a8b8ba6facda2887e6b52418984bae944d66a1c9d1b70a8fc648f59db13d37be937723ddabf5d1bfd7d5c9487d51319da1302c1faee6ba4dd0cb915359b26f9a4643148fc96beae7c624ff17e9b652309945666db7165cdabeb146e4af275dc5abb648484ca26a6e4b13e93b)
(br 178
(br 151
(pk 7 22 0x1fbdcce5290467add3625d676d36e9835726a75f70723c3f6e52511234b9c49b99d63a9b7bdf625b29cea589665e89f1852b2513ac8e6ad2f74df38bf1f938f1af5b8e9e7ba44e673adde37ff8b2dd0e1489c5f9f4037aef75ea39af54add95fe7592c2508bf5d45)
(pk 9 31 0xbc48889c614f16d362923af51933a6d6974467387e20ad7f94a231211c449e7509acc74fa10aaed48a4db18220ae24f10507ca0fa125b215990e634bdf6f48632da7c2ce2c97390a44915bf5c123a275104dc9ce1c624b34f196056484cc625dcd0eb391cd41ab639a16d93ff727e8259f8c24abf887ab6cc25288e6ce8c3f20e4b9aafa5a865788283bc669ff91e26f423d6c9c1195e974323ef4478287ef5ca22720a6d49ce5be1621cc3721847aad21d3f2aef2c60336acc7d1571fa44d33516cea18248c261f45389bb3308923eb2c5a5b5202a3ae4a22742db8b446318cc30291ac230df5729602cd31b899cd226d3dce985cd125948ed61f4592913a113badba6295abd5b97a46ad1f4973533a2accce47e56696957c9d2c5abef28dca4b6415992ebd6918589c84ccef1929c4f75beb006370eafd6f4d87e6737a4ee2942476563b08bd59e5db1a9f51cde3abe7ec1dd6f9dc1dd314deadb6e512393f4117ec27588296ca8710eca4225aca94b61b1))
(br 154
(pk 7 24 0x5b8e8663b527716d04d3e4d57c2238cbd7bdb806833b47d5bc85ce3b7ec2446c93a8decf804da6d6a42576623a6a3b2d12e52236d96f7319451879c748476222933edd0704a088377184c447cd2e427246aea63bd189b96fe269b9abb8e89c824ee512f4ec7d18f39097a24edaf189a62dec58dc993c6269df4ea63ddce690416a7)
(br 182
(pk 9 29 0x907641a9d68eafa6a5f87e0fca52096a6c750c6f0297de9b6c8f3b5ee12092313ffce987e439d321685ee10e1379399799cbec7db35b39a4e38b584461d37d1188703f733eb5169ab66bc64ba6c8224d388c97dbe4c136d9047423b32ae3d44eff3b3c89c747a8d47646791dd980b0602c30ced80a17889050da5fe245286a70d1ad8fa273274b6cbd3b1d35b1b73242669a1a443fca089b8b316dbbdcbf06a9e2db2d14e513aee6d9d2cc7b4b68327a084b1fb9a830a47ece5a9b0fae9ddcbb9d1b7b47e5b2106b6ca4d3758e70dca2ae219186d588711a26597ad90eabe233df6cdb3b0ed7ad46aab9de29ce4cd66ce4d9db9d64b65b90764617926753508869b5f23529d7dd323c6bc91d191ed9a7b979e89077031fafb196871bbc6768a7024a53614e46963b5718e652a11a85e3792cd748e905d620b2b38871194af1f386359b77394938bb926e27590405b53389d7d847ce438efb84bbad74072dcd5c6f3ab9b6ced2093f295092ceb7bb145fd)
(pk 8 26 0xb5fe126ecf8c22d716397bc4989cba714b904e2ef6e37b316fc620b2a58b4ec271c5df100fab80411bdc96bbb8d4e47513ab8efc7e4dac4fb904fe98e915c91c9e24c7d7390bf5b6f1804eb6f0fd69375bcc2cfb1fdd94e2491f4e4ca31d64806eae378e35bef0928e3b11d4448814a224f1d14e75d2c99ad5eb91d7e806b7a7978b6d423e535107efbd0b45ecbde1209231f6fba79c9aa7427bb4dfa39a389311cec17fb848fa24c7669dbc5bd9a1a663eeb97e94601b9364f131cc7e224c85ce37a95e36d98e3b12642e7313778c6f55f6111)))))
(br 177
(br 160
(br 145
(pk 8 25 0x3a2b8034fb3e3ba34221997a0c4af8eaf5f21797ed6c76eca15d2e8a12edc571785737469adde3356acd1c510e4dcec5a136493e37b89ad8ff5166d6f5d7d28b75a97d9b8dee8c8e5abb41945950415f3ec7104335bb98bd9cb3157127717a589117bc98d064f8d5c03b217f9f1dce6ee99f231cf1db8dc976397e5a5713e5b14ef8d388aa38cbde9392350748dcd5062a27c7763b1)
(br 173
(pk 8 26 0xaf38770f6f8d0a479fb2f35b75cc1af9dbf1057e7513f6eb8573b11edd39af4664125c57f46e9b20bf6ce157eda8271c6e2bb24976e93e471d9abdf3e0ddccd676f39bc133654d3215ce37d940daf8deb247a77638139be24dc69c2eec41d346e8e24b2846a233a7c633b31d68252e41fd617b28dee212d66be45a7397aaf99c6f5d13ee31415471788c6759b70dd458cb4d4f28219beb84b7619cd73854c9e39f18cde158a71699dfeb8e6aa71f713f1c81b5855fa8227d91a605eee9)
(br 115
(pk 7 24 0x33918179ae2f5caa750548e7e4f846bf08feb6ebdc2327277b5a7a734971782c4f5ef9f668c099a9ea826384ca2fc8c8a9f3542c25cf511c57c08f3e558e27a7c5e11f11d9c5da0ed6723372b9c79a05808bde68904b1bd3c8ccb124767540cd5f5af4234f98d0cb44e59424e3cd2098d9)
(br 82
(pk 8 23 0xf54ff7cf9557a6ee39ac7565949b11f92889f6a5d1761877f51bc6b148e2cb762313723c8867192a93f14ba3a2f372ae4722fe98c4fa2955648f36543b355ebf5ebb7496624f8a92e5d23904251e39dbbbc877a8a35f2ca00cc505fb1cf36879f18c0a25e6371af9358ae6ae86917999d15fb65231c7bd225e3bdb9d26d7491258548cba35f35131d1c23cd37444967db91cd64113eea6f0a8dd448e249ac5e3a41553bcec3743113525a0c24f72f0bc157a4309319b0eb19e411249dd973)
(br 208
(pk 6 16 0x2f3731c2e7457c2f01099e66ce6a58771413d2fef488ea8a1d97ba0c8ebd40b9cea4fb88ae864b89311ea5d)
(pk 9 31 0x6e9ef70f575179a62df2c925db84ccffb9a37343a82fac6e5e5d045a92cf75106327cea46e6fd346fa9092e5d20892a2d37627bee9ac737bf117abb459b35bcc223b0df3e5abd410f562ca513467bf11c6f1f782adc7641b2351cef2e6124611c51c49f734527ad08f9a11a3c25c8e6c6ac473097d5e4b42317a8bcaf8f52e8ec8e4116c51bcd989ed192f1954aaec6fc48e5d1d9eea2c60748d2237b9b2bea41311dd96e9931a9a64f339d4aa85639cfee38df53dd68cf142a8a825d31f5c638de7586ff37ebea46fac96ca37472a9ef145e9d48cecba45410f56239af4d7c7a9745725b8390594977d448dcd6cc0c2ab23734d65de2a3a05358459496f3234508d548e3b08d44f7622f0af8558e7577a1565763a2f2bda0df3e55c567dc39651ba3beb734a24125bccc5f51d9746f45ba53dc4978caabd1bd15036527cf7b2e22a0491a45147d7345ed4bbb8428afccef31984cba0aee6dc1dc53792cc7cf4f26a316e2d9b39a0a510922f9e89fdd107ea314b8616a89e3289057a55f51bd14f72f1bc89eed4f7b2620b))))))
(br 164
(pk 9 26 0x114dc7cfebbfcabec6cfacccfa7739aabe510eecce6b15f4128227882762adcce31b1dd6154b2cc2adfcc3c1262838853ae1ec934d8e07b9d582a25a53f7d46f65451f4961f589539158f9b9d5ed61a497523a4ee2713bd79e6d6c46fcd04edcbe1f6cc463b096d148b51c463a270fadeec35f259cdcefd8be8a1e2a62223cc76dda4d28eca2f2cc482725fe0987ba27eb320aa76eb9e6d45f32e9e4eda4eb2584a1b2ba817c036e671793beb2771ea799197497433ac96314154e11e90936ecc76cb64c45f1393b8c8de9e15c945429a64fdd73b58eaf0beea0924aacb311258ed53b75762f9b10654cb23beb72d3f73d761182625e48704ff847f59e7963b4b937946f4504a6de6438e7ceff5a154b08cbe1d7e4da1dd9b298d14965a2bb75364e3715e68f36ee7b3824b5740af9b76279a7e3b345662dcaa229119bb1d02bb288ed539d713e9144eb3ae62d2674d9b8064b869f)
(br 181
(pk 0 0 0x0)
(br 169
(pk 8 24 0x639b46e57cc6e4e199b8ecbf1565c8726fec3b077f2e7150cd5fbf6bb9e65720ad0dcba5a41f2a43b0cdfbf375966bb8bc822631db91e13d78e904418a5208f7df92a4393589e45e5e8d79f3b4bdaf6e5a7d3f65e9fbe73ab758ee6372728bee044ec53c4e8dbcd88e2323cbbcee162a6d23849ebcc47b739fc66686b479759f42afd8e5ebf57d6374df073dc8f34d8efad5f1b26670207bf6814dbea4fad1cc1ebd7d6768bae8d3e67f1ce8ff617f073f7ee67f90d327dd19ad7a6e3303fdf9d8efacae24412fc46fd3c8ece6f76e4d4d9d67998e533e26c87d1b44b758e337b9ef0213e7aad73491233720e9)
(pk 9 36 0x3bc0f0bdccef6af5c4eb88cafecd42ad67793f9f1b95ccf3c70a3d2d913eaf478e721fba3b40a2f288ed0f05ee6542b642ad4ef238ab59c7779c49d7cce64806e16dc66a9cc2bbb9ebb72c12d79c25c4b8baedd134251c399575f0ac88d72857f3bf6dd653e0aa6ae9de12bb8ea89f47ae241d2c2b4c3565359da4b9048ffb33d9f13e140f759fbef11eba9159339d7f1c39a7b745e76d5f08e1394e29f3b4d601b24236be119234aff398f7613c24a49dd03457d7db24719577b1db827f43d482275dd539dae267b1fc609dd3bda63735f73c64fa95f33d96ce904e8e11e9327f9cc37733aeaf30946e21dced2eaed1a596b2389fca4d07bf6e79d4d3e74d9bc47fa8ff63e58a0d789e51f299623a6afb3b592654535f3b5d7228a9357a76f8d647969ca735f6674f9bbde187b826c80c4f8ee6785f94eba479c4ffece7470ddfb27c4e397ab24fbacc727f74e7d242b4c27f89bc1bdcccf7ae01b669af867f3a78ae38ca30eecb9d6fd950e7e56923f89ad36418a32faad1681e2f9aaee1319934822f34894de38de27db98ee63c9bec965a79c8a13fb0be51693734dcfde37216c90efdfe8d364d5cc9d4ecb269bdcb52c2adaf331)))))
(br 180
(br 167
(br 178
(pk 7 21 0xf3734525975a45739b592cebe374b9fb39b569621cd8c32889a247f9cc3a9a8d32d59a1f4140c4eb45e1d27905e4be430873ac5145e27268756cd84e518def4b40f2f9ab8bd9c2f914d7df69aca31b80ceb71bd1975c2f8e6bd4d69cf8c4b3270032d62510951afb17a117a844db317da4d5db6319babe1d7da5ba1bd7c84a26b61)
(pk 9 27 0x26c10b1cb25e766af5c83e5f46b885be6a27ec35b936ba2ec312e9b4b0dcb4bca23286bb9cfba37f2b91452c4a29e42553b3eeae4f208dc73a4634313a6dc5873ac96bb8dd2e638fc6e27bb2d2196bc7a588e98e7ce19f2257d99c870ce74d06f56897b92cce89cfd978f5fbd2edd984735132e17dffce2f27735aaf9af9fbe27fc0cfddc8a3f688f65cd5c499d7d57c8730b2422658d1e7b32eda9fb3391af3fba309cd9db8b45f906352c6ec6c31845fb71ba887363afdce4b2f5e9a8deec6f9f375074977370d618e4cf2efe6469d10daa88dc973539c7e821bb9afc6e4d6736f489efd92e6e4f4572fc0a81b89ad6b10f0b92f07805b8010f41796af5398b883c42ceaafb1dbaf5cf25d495dcd4bb6641f0b05ab309b7f262a4cf0c405a9c9e4b9d7dcee16311f2d73524659ff3003630c4d434b0e62f4d2cc1ee3ceb961ca35246557c67e3b3e4b12371b80d9f2ea192ccf090bd685f8f365e822826b140f39cbd57d53b1d7a2767cc2415dcd74d9))
(br 123
(pk 6 29 0x318265ad4dc5763f925c3c5a57cd7a8d67e5101ee6132712e41bbb2e078abac9bb69b2fc3f3393ec39661b48f32896b4aefb7c5de4b21)
(br 169
(pk 9 30 0x59a93f466827efda28ae48d02dd12e346b4b7cd85e29c41d38b49bc42d0fabe19b50d6d48c6aa226dc85f87ba8826a5a51fb448d4b44e51716be19bf6e8c8fe71207d7968ed9848f529352d7dbe4b303c4a163f58fe6caf9fb0692e3a42d56c7acd37482230ee32479cc570af3ff8a2bb1d119a8554bae79971bed3985f57971f3f8cff0becd5635f3c42fbf4e70f39ba813f33fcbe7e11e1e4e06627f7722e7a339ffcd319cd9cf0a19d5f6e1b808bdfab334e5719bed1f83f39cbccf19bed191bad35d225ce70ba26cca2bec643c0fd2695abb138e8af12856e697535f7db7a9fa01e18c3ff7fa156b28867c5c9b1c4aa713d9866bad23a3cf9d04a9d69fb79aafa05f594473eccd1abc7aba66b20a699caa714748e89f7576eb0bcd45f19904b4f2eae11195c83c4a6c49d90d269fd2e9357247aaf8cc643c5f20e5c646ad16a89d46b0a768935f7dabb03b8963acb2e4d2df2359fa6c4f77349a844eb1f45)
(pk 9 30 0x46f32d33cba1fa19ab9d6b93395dc96524d93e11a5892ee1fd2af3259b99e534598fb08d4ccbf0335113aee5fbab83c54c29f294798eb28204f6c979ce54d5bab96e5d0b4a9365ff959aee792f17f722d51865f90e5021fbeb5dc8cb92d6eb53c8cc538975dd361f898906f6b2e2723247b8589738d5d6dea39db93b93eaf89e19f3ae5496ea14d58412e75dc32d481b39841f415de90e66be72786eb7f39e44c3b8559e14ed225723227f18232d12523a096e370f97846ef6ebf56f1515d839bacf510cc2f2fcd6e1625ba5a69e70cd498426872b96912525d2fc3bafb1921c3ff1bac9b591923c3920934cedd0987fe03344fda39a3d3f3ac3933cf1de877049530a1b49657a67f3b77fc1a4b79b0fc451197e9d4544b936653f15563bc01b24ed71e73c76f6e8dc679fff0699ee16754379a2a104b89179ad6f27c3e130cc23e733abc0f0cfbd08854619939bab5b82548541eeb1fa5e6ebd13a6c83cf13f6f77fe110a96a882f6e745dc48566d0a1f2094b52e85ff31fa24cd62a5e230ee6a638fba609bd3f4d4d62f91ee98adbd158773834baf3e2094b175d46f57fb))))
(br 123
(pk 9 32 0x795dfcc6e3ab94d92eb65d9345727a9bfad5626e51041cdbadd9ae5958ebb9f54bbf56f5d8b6d5563f2eebf0a7ca58db415d8fab437b5646be73d4e4d09e44dc1b728aed8e472916afdd31352d7aa14ed1d5ba132893d08c652b78fa4b72e34834dacc9669484e87dca16e6d2e0c6dca56c9725aec7e2792fdeab271e76d76b7b2ba64b3858fc84c75a477797e736985604035fe3af48220a9289abb66a92db45655b20da8fa29a9c535efa84e846a9604fc2cd63ead92d68e7deb784e97711a9bb4d02da17e0ab96b48584cdd7a91457cd3f6da0936571f4414ba91b45f955d92db6ca4e139d05577e6ef1d1f6ac42db25c553f4704d6ebf5109cdb5b25ee5547263752275b4296aad14978636db9a8b3dbf33cdcd23aee1e6dbae2ff1d0c969f20c838ac71171e18dd7e553b4b48e3e61)
(br 125
(pk 9 37 0x585df6fd1d0e425cc29ca72dbdadd94d4972ebeb33d6c9b1c3999bd336c25495eb2a349f63a7a39d6cd474eaef28b4e6990b1c9f7d6274d05e25ab855b756268276ccc6e5bfb44f4db0927c4e38df6b1d54ba6a57b466460e604215f8abdb235a144bfd9a253b2e4d70b7ae6d918545995428d7d74764baa8ab9998c67a6a73b66aff6c6a2789c46defb730bc1b87edaaa34d79a0aafcd53e2fcd9a253edd58af525bfb48181eaaed15557c66846e2a2f1bad92e8d355e89a678e59355be43b1389f2daa8a9ab86ebf5a3991fec17f9dc98a538eca2bb13a348eaf3576e9a66f3c8ed2c4b8c7f2231b88d8e5e4b8d7f6e673568f8a5b676bbc74972a87c794f9daec8459f9bd0afeb744d1c85b28afdb66b2a9a317f3f1d27a3359a3897818a1ae488e6e42b46f2892e1259f3b2e8127a9f9492cc833426a46da3acbf4b355375d87ca3e45a3357e598e45b35196d969d2ce05d18c624554b4104d12516ead91d22ef5d93d2d7eaad024b118c9a777)
(br 111
(pk 8 27 0x6e07fedf53b5f6b9d924f998a212e2f17c4ba1b74dada6bf49f3c9662cf9cbc3f27c82550c65cd966b6aadd0cb4b96d0c3f73cd549e508468d25d77295e97ab659f38d684c6b96ebf74e1bf39a8d65977f393e8d0f90b8e9a26dcb77fc2fd488d2c232abf49f12e3ffb031b3dbad383d350d6cd327ccdcc6e33e35fb6517ac8d6d48c82861c97ef3d02c3576e498df9cf2ba6cdbd4739ea57ff369ce55f533916cd5492d68ff334968623327911b724d2f7d63d48e14e237e87e1e40adda2a57cda4b9d79c4ba081ea234eee08ceab7853aefce1f5cacb52c93f36239b45d2a4fa6d65f5ae4466aa44d7926c0fdad92afb3e70a7289a9e572dc5bdd1ac095c0fabcda2bceb49b1192e3b352d409b87c82bb873f686b07af79cbdb2a48770fb74d3ffdb)
(br 109
(br 118
(pk 6 19 0x3d57e5ce324f5bc5568a95f13b95c42db755e84e9f375a6e2fd8d36a179d127009b79718d681eb60fb6a5c829ffcf642759c709fdb6d)
(br 160
(pk 7 25 0x72b94d9d50c544e41a16f9ceae630a8894e6ae14e5cecd3fd68c8cc4fed9fe32a9fed1cff4858e1af9c378ea889fb2daafa1f8a2c68d2cd1c4f32c548db92f2cc5f92355a5c98e730156918b53d933631ca3cd1988ef5f20c72f28afcd6d7c9be698eb4d402955a3ce4236da73cf66145de67ad7c77f96105f65dff6bb5ba570722cd47ca09dffb)
(pk 9 28 0x6b7d57a7534dccbf3686f19f3b76dde35955cc718abafffe70afecc27d14986c8550536c75c8d675f77a18cd0dd6b355e93fc771bd0ee3262538d384529c972b72e6ff54e5a06f67cbe38c1ebd735906aa7e7212a7126dd67aabe55f6985165c1a59f4d0315dfe9b55fb96c9a34cf4b59c9b26346e9b9a573313414a763b5a3455ccb9cf91ce4c7731e1aa77f97266d7c308dfcd7f894e5a4baa72143292fef506f730fc84cf5b265ad5c2bae7ed1ac6bb925d5e7d4e79f0bf4ea9d7a346c9c2d6957ccd34c81fdaffdb0bf208dc6e7b6d66598cdbb918f4e8193d05f5513ec9a6e2359531d44cb14aae0531cfc344abbdc41ec700685fae2fcd58e0f2134d1bfe6dbfef51f5db6ae06fb3a777abc54b22a9e2fd362539071c6b2b882860a1555c137afb182fd3b2c6b516101e8ee98aa6cd51a3ea444eb7c8d6c77ae8d5cacdc4bd4a88587fed6c18454ede759b6d56b93e99)))
(pk 8 28 0xb30301e8e2db517bbc20ffa95a16a08bc7c41578edd85f0fe398ed5ceb7b8ad648fb1a2d6d1496c3ed30b504a475ce6b2a07a8fad32fd03e8e9f07fe51ea824b8fae68bc96b502face9d984c75faaa0b62a1c8c9543e824fbf6475a61bec470f503d1d05c76c526639eb66a4e293c9b348eb5924173bd76eb6dfb5b07dccda43e26a9f8faba03f75c454a5e4d6e692c8de79a95cc71cd47611853e1d637d5fb11cf503ec77f90b08f52ab6cd66c4ff9139d8c631c7dcb6dba33b5eaf5ce3d312ebabba19c2d2d668d0cb6ce82a3ea38ae5facd3f1792fcafa2eb59a94bf4664673c332d97e3eae8ec4e6a63dddfa415136c96b330bfc3b5689fdb289545a8e57b6bbcdb2a2dc716a59fe657d7e8cfcd584d5b19b9)))))))))
(br 112
(br 177
(br 110
(br 166
(pk 8 26 0x43368049e334569313773a44aa75d7d8c99d150806ff31007fa562350bf4c49e6ee76ae37f2374b94c5a6225c3679ebe5da597db312c066c55372e82b43ba8a27991779ce72fb49cffa5e8efe32bd1c9b185666d737f24415912b33d1a26c30cf4f530eb97d66af1266c530eed22aaa59b89ded0f7f056bd1d6c2b1fd6a350ca642c3332d407d97c03e275897661fd2d7a26af20d3cbb5539c3c84a6159e4656accaa670444da59e00c49558c83caa62fd2a57a3ba8becdc8e3333beb25fc866eb72cbf5992c64fe1b2e93d20ccf1be6d5)
(pk 9 30 0xdf95e9fed93d01a5f6dbfa45e669052bc92768e7db79c0cdf69436318593dbaab6d22a15ae6dfbe39fb39c3d0b36cb6a31add4426b35b216db50c1ed29116fdd67bc6b96dcb73abddedb9b1ae64f77effc2fd3d7d6d936dafb26bfff4c747906ab73ccf469d66a4b65690dbcd0cdbaa0ac3399fa8de6bd4e7a0d5b3ac96ca371b477f28a5d0f4bfb7b90aaf9ada57a15fafb576c16ad8df55e977e36d9cbcb3d05774a64fd8be73334fa85f6dad866e7c6642ab3591c65657bce27edfb7ff16f7c9b6afe95e4d00c4e5fa0f23d56ff5939af57d8857dedf11b40f3342a2b4af5fa4f465febeaad9c5b3241e42c03124972d33aacc653595f5ba45e312fe6ca4b6932bc92ccb5cfd6fe1ca98e3eadb7fb1d3f28ce6852f957559dae8d791cd6750dab0b04c84d61a796792e2e3f316b4ec999f3fd0b29a065f10c30f1bf42c8f5989c98cb8c5b6fdcc1d2acdadaa11d0bf18d7e623a10d858eeff648989f872a0cd10b052a6e9fa19aac96eb962f8cad83b89b1d76af9b55))
(br 145
(br 154
(pk 7 21 0x2355e33ded975a469ddb3520e2c67a2cdefa33e5028c6fac8f353392ccb06c4afef558af7f43649bef829edb1133a314315a7bd2459d774376dbbebc4e4c8c45f3756da53c31d7a1b4a064f5f40a85d5)
(br 160
(pk 8 29 0x4ce0fd19aa349ab30acff1bcc63ddeb0c5714f7e4f3a35d28888f747f545cb8fef2eb25815bc92e1b9ac9c132ed576ca05c19657e1acff6604b2bed36f764a2c745773bbc0b5d219362bbed0e298690dfe4392dce7f13927a5d671bb10dd06790d45cb81ace6b65716e13fad3bd5721b3d96edfb25ee7511eb45721531bafc668cfce2dfa99f73d19cb7a229a787704cfe227076e9fe28d73f1370d1c6f1ab91cbee0d887f5a37868c68333b9c74c53f3fafb2c9aed2c334ef6eabc29e46347314684c976518d912faba57d)
(pk 8 23 0x6b73d0fdcd66be6e7f1bc058278e6e5635999da6fc2b55ae07a3c42df8d78251a0cce3a37df621af1cb2c75b6ff4b9cc737ff03d835e27b04a3693ab7ee723dfeaf8a2883ca337f7643c1451df79228d2d33c8e1323d5eef2d993076c0eb75b4094c010052db6d207d99a944ac5b02c9abd4dcfe475a03ef48e4b9e951a117954e3accd086eb633bf896a64746bfceb145675e4225c0c31ac6b398dc9caed6ceb0cf96db46803565dd7977a57d21131095e7f5a9e89a425a1dc8e6ec42f8deed1a2aed43da5ed1a9bee94d5eab40d7d31016b66c73359db562c76a29aadf3b49e9145199bb5cd5323b1cecbbc1332e3ad946d2e731ffc0f4798fb6af7b)))
(br 82
(br 180
(pk 9 31 0x1add50ac90353c8ad1037f6f1ba26b6e875fdcbaa7374de06f11f07dfc2ab61acfffbaf1ce5b1bc9ecfabc96df8eba2768cd14e7fbbd013fa439a27edcf6d53b7557c9e3377a143c15bcc3f9e3f4ab8ba276b9eaf5e83ffc1fc702aea3e64cf5589f9525ca72278f9ad77351ad4ca28a7f37e755383f9f7790e621b2d80283f3639e7566db3dcfd50a34f19355af4b6ff2e90bc844d52a090f33e1886226785b7eaa7791bc659f1f4f73d5eab02b241f641ca4577351d5eac733aa73fbbcb7be6f8b6541bda1f8e32ff0a89ca15923e0fea8438e8da04557725cb62bc89e465150a5d2d90c36b8127331ae133dbe2a30b778384ea76856f4738316c2406e78e9c66d64798ff0db902f24b2b8ff971bb38dfa32eee8d3401b9cb10f68abca99ce0dc8fe815f4fe34019b0eddaac44e2f1848777ea6c0b0708e806b276d795c22a5ed7a0675070806a209d504bd7428061f19a04d7daadd31452efccdd67c222a01abe7e61d9f57fe8cfb24d9895ffaf1aa779b578597ae8bcc226aef262cfb59238e37ab4f8b)
(br 192
(pk 8 32 0xba5d2bbe876dde6078909eb64938d708de62e162afaa2452cddfe5f91d3f3ac77fa3a8716ca00daad632635bf4bf193345e6ca4f1af55769fa88d7820d1828d07eaa2c42e446efde217d6e621b7e84bca1c5b567e64afb36543a2a26953f1c65384838ac975e9d15da44dd3c1e87160d60d4e31456db197bbe0cdfaddde62f37d485b67345069dbfb06c838acd69b370d753a7aa82b20d8df415beb71d1ed4321b183cd12792eda3595514a3146df2a3b3b4bafd111b975faff06b7c2291654360bf66d6fcab5639ef42476ef70b54e3a550afe9aec8da8aef7fa04efd57f)
(br 204
(pk 7 26 0x10dbf7935b7ca68e7eef4d466c11af36912f7fcabfc455755597a2aab2d84c2212db35d91aec486ff5ea3c32db35f74fe153a9acc5cf158c83c8f096dfe90cab14917979a29548acecb834337f5c50a09ff1ce0c638655f7e955ae2aaf7eacfaa73fb74d63e39a146b8a2f69a2768caac1edf59ef36c432ae6dd6d)
(br 222
(pk 9 30 0xdec597bceef069deed65710bd01c5ed9a20259f038efd97baa63a891eff396436db9edf7ebf66db689396aa759fa97156fa4fc6c9f9db7e35fcc55ca27a2ec8998e433689b57043a376db7efd3da00cfef3534d84bc99e8ff0cf35fb890e1ddb8d3f1337564c1b0a4da19c609b4481c70455475bea0cab8f9642a92e3a2f680633855771b9e6887df450dce51a75acbfc536df3b89ab82263b778e37e878032fa718718895707995ac6b6f869548e547edfe0f658e25d3446d0f67b9edfc7371aa9da3b53c468898e1e511571609a2ceecad6e7a633749a04e05a77ea34a24d339ed21cf30c51ca55c2aba79df428c3592ab18263627bac0a09432abc8a83436831db71023eff746fd3195733d3ac765502ba709b41e2a45ac9b29d0dd03ba1d89814538663259fa431f919b1ac55fafdaf5c5be67a3b65779bf91029aef33ad828fcd)
(br 210
(pk 9 30 0x4dc599c53799cdfef365950cfd418a91e742b14e8ea97d14f743686e241c7c25e6c15917cc1a740b0e57dbd4fdc49b049a569c75774d8050772e44e6dd97d7987774839d47d0b1657683aee9d29161a53a2f6ac8abfd07ef0a66e55cb7179835d177a897aab2d8ec3cb259e6b4425d760f9542dcf4e72b2df8edc5de33d0ddf22e5a2bf6ed0058547d8ea46f57739ea0e488f9a20d7783c06228aa0d957d99dc5d1069c60f39eb681a3742c0aab7ae6c2ce7adc61dced5d83cbad536bfc55542ede83fe4ddaadfbcf1c9b3cf2acb55fef5f746fb7a3616d143195dcbd5d047bcda34b8e2fa54bacf07b47cba1a0eb4a45aebcd7715bbcd10a857cda0a1537c45d15963b292e0d6e9a2679b67e450f07d7dbb036ac8aed1bfdd6a8aaa8a6d579a18cb7e5de59be036f4a6ab2a0f5da6cedfd13702bb94d76df2ee871dbfaab5f6444c5526caa2c75c3470665d37458b1b83a58bf33cf9adf6a9be1a15fd0afec20e1309913515867c77535728bd7dc4d11f03ee7bdf4a832385347556b)
(pk 8 25 0x5910cc99dd139ebce44dc76513f412ff4cf502cb5de44761551196e7a08b45cd7635c64f1c77806cb0708b85b8dcf1977b58ed534abd151c43f76498b0222b298c2c4e4c60141cb6516a9d0e7a3e8f1824fb41dac8b5510642ab735dba2ef2ab68dd08b6d8e428573cdab236b45d165878651632c223e0daa8ede60ff442adb144df15eb5ed28b1dde6d3448f74565da36abe62a953cd0837f546854cf0a79e5198c9e7bf1882837fa31bb90ee78cfbe798c66c1e74f3ab0577e8d8c9581fbe86dbe3a052aae8222a85468bf0511ea6ab638d2ef83e2b55793066c876e15aee23d4c49e4fe8a029536ac9543f0c1dbcccf559fdbee6fd2a8a90caaf333de57719299a2d70462ced6b13))))))
(br 68
(br 159
(pk 9 32 0x7c8173077bd132d1d7999e0ee66f5f19e44f28e3cdb97cbd55924014b9505f2a248ec22ea0cd6c761e008bd0f594fdcc33058e7faab1dc59fe151373d0b227838e07dceec733cad69c7305c57c1e6dc8e5496e6bbb4ebb5972d0b18ee61f0d22c3e5bf7084b6e6bba2c6fee3b29a897a0f6a399abb486646b0f32b7a5b114b346f3f0aba99f91146cf5e3014de33e770686ea3b211c05a31e509bfe9e68b511d57af322de96ec42f372d066a76b749778c1ac91afdc657d0f37ccf78d67fd56648343f82693fd771c7eddb04c9b21f3b4f01ee68aaca0dce53f4f1d84c3e4b82a9e839779255d9dc4f51550dcabf47b8be1f55ac9fdbcfc47321d0d67716a590da9da15bf644ffc72a884aa248c87e2c4f31845741f2ab06ecc1373b9b03efdb71dbccfe4b453043e640f76b48346b553cfdc28c56f32fdd192d0dee552ab637c7d5)
(br 166
(br 154
(pk 5 17 0xe62fbaed29e217e627aa9da4b2ae59313d3d13f7089717ebc79b9b2c3270637ab13cecf3d5)
(pk 9 35 0x12216e46ed56244a97ced17b475ef4bd71cd55780ce589157225d9258edc2123f406913b444869741808474591425508588816695e2aa444537ce40ef99775b25d06d3bfdcefd6aa6cd8584a79a53869fcc250b5384759b9557ae5ee976054b1d72e10efaf8bd01b208883136eaf1c605a442b3ac364726a28af7d799567e5784c6709b4ad572d1ad64d8ce74492a996e6a4564c9f955573f4ec29929fcc49457ceb3fb5439433cc7da45d72c2c279daf268ac694ffde051519e8157b486ceb258030c8522261a3bbaae8d056810133d1daf53ac49696abf49665a5cbb27f2c015784dcb02a35de2413e697a7e9dee11a50aeeed38e9ac25b84d29c327065eac9878838d28f7f317c011c9ed3f91c44aa4b46b4e5ad50acda0d0da4b2648aae48ee9ac7c2ad3aee1559cfb6e172c6fd5ad432c9864dac0a00c69ba8d1f2aec1cbec3126a0d3c0b016a84f429e84f42ed14fcc670c8890653c240f76bf7c87556bb9b6a299df77193578a6265dc68ea1bd7cbd09b3eda74690b70b071a53b244b84b2677aef962a3b4123b90c26cf211afcc75ccf79f346a3aef7f19e3a767e94cddcf4d3aa72ebc4f91197b843cdd3f92d7a5ea1738b84915db4ad9cfc7f751))
(pk 9 35 0x4299dfb0f94c3912655db92ef2518a6374d3373c65e7c8357fe9bf7597ab39fa36864fa55a0f806c95d3f65d2eaa783fa4cf2a247049e67e39aa778fdd83ed4696720eedcfe915110675c9faa28b59830364aec76e7a0f81167c496bcb198384d92755f57dbd7c01844ea1a3e67fc6051477a6b2f4d6e748974e6d2b60d96ebca8237637e1268d159b8defa422168741ed8dc6cdb62579bcabee72664bfdbbd0a1e007f651c7044c9de2a2ddf40ac71928af41e9eab00307f3e05559aca8e66b7af80aed8e679fce7abd2883ffc9114d7a4b8e8ac365b43690be64fd1dc4b8c77ae65576c704a14fd92dfa3aebb4988733ad213bf0d8bb53f32ed0e157e946322b77b9cb96833130769d0c96d2970f215bf73da906863a689acea018feafb8c708fbbb410e54363b3392cd4b4ed39b1d83fbdf03d54da155aad137e688ab8e659d748a5dfe41d7a32869b35609aa0de0950165301736324798aa73fb54aadd5d9ac7c3cb38f83fbc7536bbca2ed36fdc1f6eb49acd4a29f8ec40f78ab1dfe0b39e8c8ed7502975560f36a78cffadf8a1af0455ee0fadd9)))
(br 61
(br 159
(pk 9 25 0xc18660b127edc1b6959dc2998c050b5d87b5a8910131a58fe29b10ddf46ac11571339372964ec5d21b3875ca87c4742830acedb81e757b0ad0d839233c0877cc8105856363386c0bd20d22dda1990864c7ec8dd0f15550be7507881c768955167f803b2c748877069c2decd2fe45423e4587cec3fb7f37ee06e61cdb9a7652b5d8c99e85636338ac145f8accf23a2a0ca6cac4c415cf418c99d0abd5e61b1dc082715f32ac98bf0db70b968345457d02473da29ddc6e67159ba9a9709a561b6a2a8d6dc4bc0964cd57710b2bf27ed5836df21452387b50e67b0c474fcb62b97e6e6718f94194cf2197a58637ab258dcee6c626e86ff36e2179b3cf3cf1546c67ff8843ffabb9cf3b04437be37ab0c9dae794c84970d3d3f4368663a53c2a431f2d83f02533ac967fa074b28ede6374dd5)
(br 166
(pk 9 25 0x1c407f44923a5b214fd65ee3b1553ce9df2865303d5e9f63af88256c124d1314687049e6a7de7934fde5609124b26ed20c7485b9ad384d3f1590bfe1dfd6e0081e2673d6fb9aaf2386cedac42092cf9373f8d789daef6b578fe263b2aa0e1a8aba21f371ccd40b8d216ef6b734aa4221659327aacd09b9afd213a3b1125c126e09530e44fdba05a5693119fcc531b1b8ea1f0628d791c51207cc853f14c4634fd157998b555ed297048a2d2c310ed4f68fe451d8ea0fdb1969dd57b68961225ae8969a25f9842d346cd5e685b2ae3ee471acdb5e03e3475cd48a8aae269baa61ed0099e564b03f542baf6979bb13cbbdc281ac97655c7f1101359b0571b0ca1c5b455d39efef2488efcc12971fd762df96e0f908b6cf3fb120c57f6fa408369a6209f2321dfd238df12f2009599db8553f45778ee6c4b1dbb04b69e6327d56dba679af8de861b158c52c3302372f4de84ba35ef825bffa373b3ce285f6d4f0c9bbf5e7aa0a12bef34fd773519a12be5643b7d3624ceb19452e8fece4b4369ab)
(pk 9 37 0x6f2d9537e778d6747c6f3c8ac839b2fcc153559ab0a4b956e579ec8f8621c2bf83e2ba42b020a8fbcc51bb48d95611e143d5e1dc3ec9550be730f9fc7fc15d0a9fb6ffa01a5443fb41bd99d874524cd7ceb8de06b9a1b49a9ad76a9d0a06f796c7d5e1928466555399ee7a176c3d8fee8e6af6dbf81dca8c99e94d7cb8c9e86d267944fedd5da29d68539de8851f578471c097990e2b371986c13fbfb6e8de6739f024f33da50d0a1eab1adfa7b5e83d8edb5dd5e2aea247f484c81dcaa14ed7458ea9cd6e251351bc861995699133cfebd02b7556af07ff90a07efca70ba21f2fb227f1bf78c9a7635dc330c86eb21a597ab514d6d149116c658eef7e8798c970c95d23729dd8b6dfb114c625709f3d5f71e50b6d94d5827542b7e32d25d434506ff77c27bdda47cb26be9d44908834d2d455b60555b255e32df3b41e55b26d)))
(br 54
(br 159
(pk 8 23 0x2da143cf642cee41ce624924ced26a3a4d996bda67826a64da16010bed1b54a8f7d10d623163b0a84d54d5c716c814275bcc2242da71d35008921f5dec85f2147d1516557ba7e351113f6e9b0b33f6f024d04ef533d3059c8aaa5eab4cf0bfe654597b79ae9cf2a982543c2ba4f3758ee063dc3d82d5bb1eedc56534fd826721669690b5112e2cbd92e1587bac1b2ec7da864fcc1d2a4bb4e2b4db7d76ab6e7d57a975766ab615a04973de9188725fafa156ed2ab79814979f99c27b16fdc022ae6a7ea235b1cec7b55aedcb455ddbec7c14f)
(br 173
(pk 8 26 0xc60dadaf59f6900d8debe0507ff6ab37efdb59fbdf1c667953b463550afa2c7048bf5dc755ea25b559578b0492ee691da718e0d1ae884d779f9ef760e956a2f71d16fd19bf65b778a9bf2d8067b3f99ee7f722e487813ce6355bbd920f0fd90063a85419cef60f84c55ad5e09e5b1cf1e483c1fe8aee2e8cd656d56dfc10f6d6d2914fdfa7ae91052383f06d3b3bacb057673467fbee9fa260d9a50ed42a3b9b0481b5195aed7d6fcba7ea38edbb8ec3b5a6bc2c69429c59543e9f80a5c5a34a0a531d6eb04c16b5dd07136acc14da15eec9268760d9dc36bb3044c850f1ad44b49b91239bfa70aa7eab4bb74f)
(pk 8 24 0xf772c0a555dc45ebe33d3a04957796d1b36d5357a2af099eebbabe4407e45e6ab24bdcd2a887fbcce6e57f9b9a8d73cd5064b80564229b1509993122bbfb94d36013509892b276b0704cc51a1cb4bcc8ed39575dc979f91aaf6d2bc496e87d361308dd9cd369d876121b3741af53ac571bda4abbcc3c17ce9237a29c18ad3f5dc8ebb339cf454fc3e019afa14d6f315f71ba74ddde5fa0cdabb41cd297072f701079b576a9df519bf4baa69f97e1edbb8e7ad6471af34442abb1d9b17751734970d8be9b418aa1e6d23828b6621f0283e761233dac4bc8977d38980337134a7ce553cf9e0f289b467b539c1ee5a5c2ba2aedabd18818a1f3b22bcd88a66d35fa83ffa33cd6ef7d244032a983805641e1374577338dedf69289b476bc6f98b7ab4f)))
(pk 8 25 0x2a95007c507436087cc16e60e02b9a3ec65924d48b5118dcf4f62aa164fc585b9b657735288d44582ce14f13d82bd0a794abcc64d42a3e7546e480a41e4965e4b4a795a773485b049aeb0e7177645836443b169fd7a2b2ff287cfd910162c676ebb3b66c5565595dd1a6a0189f7a6b25cc62ac0cf62a65199fd1b921e21207cd1d41e4f6fae9ac4f8503e29cd769a43e6165507dcf71c915d98da733ac83d7a9d61eeec1e27a119d2a9a34c60259cee5da88a255e7ee056558e53ca7b2d9da3b459bbccc7c1d5)))))))
(br 159
(br 167
(br 165
(pk 5 13 0xe987861f73d947a43e519edbbfcfe28d3deee8de374ca81bd3228a6955)
(br 102
(pk 7 19 0x6c651b672a88fe4bf259d35310998abba10b058635152b313dc2b3f20d84e22ab342c8325d34835a3b6e3745854dfed22e1aec3a492902d8ee887caaabbea427bb71d73e546e66658ab33247c5be4c217f9332492c75d855cd55630732abb2d6e1b2cc345790ee15c723e08347f10d4e2fb74662b65ccf91)
(br 66
(pk 9 24 0x6e2e8d8de2c871ed3ac6e9af18c6660d869eef6318f8273cfbe851e4d54f72a339cd5a2b1bc321e390dbe9721b3c67f2689e7cf06c9754e5fe910868855455fd81e20cd5076392ee748ac83e2dec3ae514359125e5b8ebe90d954529c0b2ae65e958a80a75ee7ed0866a6298d87b4de788e6f036ce977c2bd31c1c7725d460dc36e4b14ce77edb8551c6f74c9737ccd258970d740f19a44344251af628a67b0fb748576be9348e335906b9ec26f87b3f7e6ddd33a1d4741acca429c66aee6a7b4432d5f5ba28cfc88e67d206c9a85e466d27b45629e29c8aa3eadc7233569766ea64b1c1cab7ce6cb9773da362d0d9268621f210ea36faf4e6cbbeb433390dc5109461b39ecd3cf8c2ddf29a29759f217d668b2e4d1f57f3d91d16198e3643c173c3ec213554cf524fe67add65c36c7ed)
(pk 8 27 0x2b7906f7c9615d221bb269e6eef1854ded22d843ac5bf8636f648be9885be760abcbaee89551564bddfe70ae5a794dff0ea1b9edf06954c5cd37cc66b595a07a88ffa5fe69912ce0f261bb98efa6bb25fd4eb2fc57196c5b357a97af986fd34b8c61b65dcf5d98834cc5f86d4672715e339ec23f6363a9d19a4b5d13634530de509b7df219f6668d068d33aeca6a4374d3cb0974cec39d6f3455da35e30d9ed3cc37772f521dfef28d74ca67fa695618fe43e913))))
(br 187
(br 165
(pk 5 17 0x32fd97e53069ac1ef73f9829a5512ef6e79da7bb08a7cd563b)
(br 102
(pk 7 21 0x2a7b0ae3a2c4f318f9a90b3f0ef88ca677c6c1b33558ae15afce72fdc9b64c9a654386690b3f9d46604e9f17ba2c55711f19f76216ab414c6fdbdcf61caed163d5f58ccbf1587d3ff227f8f220db7ca6670f87665224b8ae2ac5bcaacbffd329578ec20a98f7c5663c08ae61199fd06ab792ff04325507f1dbe2a2aa13dc30cfbee253437bb1d16bb5d)
(pk 9 26 0x4b8fe3ef33ed2ad259ca86c102a51c58fb8aecc267b9eab39e862a73d466790e7e8433993ca21638789e1a6543df31dec29e5fd14c36fd26a043ef33b3cdda30935e62a26c3c14f6064b968c98924fb7445f54e8664a39dadd35b1ceae71db7dc9966524bc5aeca2aa79991163e2ace9adf310bfb3853f3e720fa167367e39bdaf52ef29fab2aa13cb7ccd5948e7b3f90b5ea9fa4565d417e2f88cfbe5932e38689e762abb44694cc71c54d642c0b3a907c10e4d0b2e86d251acb393090b609ec1afd558cc3c8b63bdde4abfd3206c535a6699e3355ba31d984870ab9e734289365c66812931984ae0286d56c43bf29f8638e7f3989220f033a94c3ebb35ca29ef98efab7d3f79d22ec6f04d226b3c3fb4042b2ab1df699e3a2121dccbf73ced6f840a9b161194ad7466325db059c53f22147f9307d2e7261ed81393424d3b4ab0c746364397e86a4fd1d6f9d9023daabd25586d023a2b90e732919f313)))
(br 182
(br 102
(pk 8 27 0x19bd3428d8359f0e4632d4b12d0e15df1c7a6c44b319ec76f7111697c4b86210f6649743958ce3dad400c65ee36cb99feb055099e4b8ec1a8525998c5ce3143d598e557d62afa8acc57e74cfe9a74d5665dd5316887740a673194c6657244850d310f8acbff20f92c5717eab2b2d316fb087f6f98dba45b1298c6967d656364b8aef25faaff44d054cb7d8f82fd10b197822a3e0bf82f61503508cefa60d5bdc7eba62b9075f5ba4b8bec7c13dbdd161fe241954ec9f888039ddb8158cb7c14bfca679eca64b19fba059fe750cbe98c7c2f8eb70f6b55d)
(br 84
(pk 8 25 0x631587b445b94887056525d7717f0de43dba48b611d42b16fe0fbf7dc318dbcd0c1be31af984ea555e83534551cc6c1f7f26ee8e61b0a8faf4eaf77f99ebb986fa06f7c5483a04aaff6eb254c6467998fd7308b7d163233ab135ee4b90e3348b62f331dd5925232ca4b066dfcaee791ff75ef0c2b5640e9fb45f46c65fd62df1cdfd0513bb1c6f5dfccddfa8ae1514c6e046e872ac0a538509bfbe44b0f989988618dd56642962531da662255e9375853c74d094c9663f98c8dccc8737c6c85711f06c7f0f630df8b581fb37b889e41f6e7f862987d3f25c163cecc3ed286b6fb1c65b86c6fe6be81ac4ff82389fa67d9a179a907680c5967be5dc346584e3a793)
(br 66
(pk 9 23 0x3750da4b0b33cc1df07ff4e682d563cc3ecec1bd39af655af5da37c712e6ec47b0f9a76b0d1eca98ebd7539d56aa3fd9c0b433107d9c9b903553d9daab63a74a3a9e6dce297608a8dffccb393bd095fca7b06a1610b2b0f6fbaad15f0ce1bccb40ae050b03e858ebcf936e19ddc8b393556274c2bfd155314c56b0b1fe0a3394f32fc66fd370fa7e1c92cf64ee1115da436050161f3459aa842d68cca8675637fa9c9b114f9af769bea793eccf292facbe7029a21b3a93d06892c71966e378927f7feeb7db3435c0d8e8bbd1b8cd323ace6c89cd2582a79baf3d3712bee1611433598d0b39a326b6927dd58d5e6fd3d9663ed3b883fdc0f60aadfe357f2ad5455111af996f8d7fdcd2f21f599ba1e9cfd257c7f97c1fc45a4295cfe1b344cf2ab7da4960fa1c0687f5738888a63dad44dab67e4fed)
(pk 8 23 0xdf7cabf33930d1bc322d9e68c20ffa1de4d54df15e08dcaa54df753cecd2267e7d8706984b332798790c65a854cc48c5f10cdec2bfedf1d97dc101ac5fa1d6e611859e3b3f7cc65ef5660accf76e67bccb4142595857c45779433d896b442dcfd31c1307fc553b083a44a8f9fac1d26939a54cdcc051cefa632fc575596bca04c24d10733ca9e9166b0ea9ea17e8f7a5c43ec92689e957f))))
(pk 7 25 0x14c61108eb48d9bbc9a5fc1b7319878747c6f822784b42555588705a43e07c2e390b11ccad1b8f70b367b9ed82cf8b8c9e737ae67aac83b93355e9d76e9fdee8466754db1726aadd9733da44f476ea1413ca8d0f29355eb3e2f8ccfebba443e9b398887b9991df2446e33e0b242284c77517c53fd7261f19f1))))
(br 165
(br 167
(pk 8 23 0x1fee78e443b3cdfbf89f7be31f8390e2a67a995544197f5af5192b28b7cff971452dd189abefa63fb1c315c8728a6a1a2be0ea8a0d6656ba501f971565857e8c87d30db0ca2b8c65f4e970acd8a228fb9cd335314c562aa4457d4c616fd98a774afad7a97e55d0dd3294d81e97636e36bdc6522ef1f8d3ba65f6a70c615f9d35c63b5dba3383b4ee98acc6be97e0d2a816bb1c8c29665dcf3694cfe2af1834aa9a2b8a734f82a27b95b09b4ab0cc6df29258c2cf5e3033cbc343aedd18c2bed4c87d315dd606656fdb7c65b867fc4819369ed14fe1e2ab8c3dd861a881eef3695454160d5de90eb2b608dca99f2bb7dfb451d6eafa4766d2a8d81e1b79afb1cc2bee3f147a4f7158a53055499953aeecdd1b1)
(br 187
(pk 8 22 0x15855f345bdd567bb087f4e2a0db7e9a55b2a9853f32ab497edf8c8a74089eff13c7cd3b6c3087536fc43d597ed3af5398adfe9f85355efcbf3b4aa81459eee70cfd5bd567b068aedb4d10decef1f46afabb15c1ec23bcf7ee8bbbb2a883e1d72a7536ba6bba6d0215867b5e9da6165e08542a0d2ae68383d9f3f984617b65579f68f91e60b5b6c79fdb160a69eb7ee8d026df9fdae997eaf42b7fd71b48b1fe89eeed37e2aaa078ab48acaa7bab622991edf7f985022b3b)
(pk 9 23 0xd946db1982b05b7e51e5ce8b093d0ae64c7dd0572e25c3dba33eeab3b465e2db4ff40d547b90a1e3595df857f42b0243ef3bdda6d37e2c1270f48963a644d40bbcd68b6103c24abc72ae5bdac7636b19bf2ac11347f53f36e6dbfd94dad2aaa221e5de6a4526e6b19a05a4c207efdbe7f3d81fbf5bfee8165518feda07f566f163735f6579951bfbecbedecaaf34b0a9e6dcc382c4ab0298c2a75c720ee4d7a0788595af1d5da3b1b8916e150a7f325a992e096fde36f8aaadd625cf7029b1bb17d7b6dbdfb15f659ec9a04f6326e31ab268fdbf0fd2cd409a33da0c3c0f0dc3ce80b3b875441fb5d3fb862dfb3489b8d80f2a1507b1c109739951f06651f76fdcf63b7c6ee6abef3f5b6321b6faa83f25f48dd56da3a64d4b92c36146c465d369746ef18b499aac9a1b375d1f3d03cd5d718fd66e3f12d9607fbf9b18a9a91b9a5897198e6e1ec165c9a6d610d)))
(br 171
(br 167
(pk 8 32 0x1b40edeb74343b9ca954620aa9dc536473f9ed65cdfe36a99ac6e3a655d5eef288ed1adcc5cca66a24ccf160afc1ce71bcebe999c974929267f70abe5bf46a6e29e36ae3f90ecd10a6cd4486251bdd14ce5febb239adcc4755d210e87f65d05eafdba362c3ec8b831759e6936b13ddf6bd8dc346d26e2ccacf5963b2548a58c1ba16b3da6c42c6d3fe29a2d1c45625d7267b35bfc116e4728aa86d6e5d726f3d22c1636e96fc1a47b255e637f5a6091c1f969ee849b673557c58558c7bc722cddb48bd27ba2d88c4678b8a3723aa8d82b944ef864b85ad6becf6d9aff78d972154ea67db76f5c9e65ce2ceef1acce3aa4f39b486a25f96b700634f7015699e6cf5f48d75f16779be385c7c58c6e8ec961)
(br 155
(pk 6 22 0x25ad16ae99dfa38d943f7f23bf4bf5ea1dcf6531ce1ae0f94257dbeb19c6dfe2d439536f1c109467eff35f1c6bd4a4aaeced339b5b8ec31ffe08abef1aebd541b318b)
(pk 9 33 0x14b687622c17ae3760b88deaf1cd11ba5c4fe16cada83069da2aa918d4e59a0e155bfaf5e2cdb414ea470721886b492d54768d43090a435b99e0e585c4e2c1290284dea47bc09af06b2954cac58247db7f8473a68464bad3561b54ca26ae232672ea1b4c50d9c9b70284c5851ab38c52be44d582c9278358ef606afb0d915684a185255ecd06dd16e2ff239533e3db89bde845ce13ee052df1c0a5798568495e3686da41ca30abd7814a95eeac97f9edeefe088144baac250c0b66a9cb4559dc028913db32a8ec12a63ab79ec1acee67393dfb72ada9d5f2b06c8e71fcbd3f97403e2a31265927259afc5367313dc5917148b4763b3bbab8c4aa349ec92883595ac0d82576514354e7399cb8d84326e752006cd95462f7062d782aa4bdc9710d3b4aa29ce16d07630c8b290a7e525fda5f5b24118ada5184babb8f266b0c6ccc2769fc9ddc58e52e4dd43b81996c9edfef723b18218b7643b30915e0db332c506d4bfd552200624a824a61b38acc44c592df835976cbb6a6360cd8b22429ccb65da719db989aaeca27394a2d55148bab1cf16e2ca6ab7b041aab8a49728c0a0dd263fd)))
(br 180
(br 160
(pk 8 21 0x10cc989cbf5064b9faea3d40b19c6ebdc2b1cd7df68c966fed24b89e1186431642866fd3991e7433a435d5dfe753621d3dfaf26241dce3588802ce19d38fe31db4d97e837e91e857f8ff018c9d47ab6dad9823a4ff0227b44fab865a6fa1d6321841dfbfe4f23cb7b5b6da59dcf6c734644c601e22fd91fc7ed3e298dd5c223323c01d9697ff78667ec43998ae25a478be6e54374e944f6860d3a94d5388a79fe1d86d4865f41e5c9669ae910d47881bcbaae13cabe5eec51be966c6c90feddcb9574d8bebe98dc4a32219f4397cf66aeff33e368a69732114557069537e8a4eed25d35a1909847fddef5b)
(br 166
(br 167
(pk 8 25 0xce1d629f8cb0139fce08842a36d80c7a51dc327ebe5ef3949521d4e33cce45cbbf8f5ef4c4dd5e2a5a6b4f0c9093db6cfbbcd68357ee85644bd28da53657b732edb6933bfa44cf2ae2a5a63c40371ae5ad3d92d1b3622e255a4e3cf1a53a070816e0e15f38399357b7475f2600c88f5caa7855838eb6b312f8fe13245a568c5eb58455387523ce62125ed990afa867f6e9cfa5a8020eafda517fa719e243bcf38898a696b312c2be29c8824c748aa889a17c00bad6eebc93c4ff5ca4516e33bccd93642c4467c88569128b4aee2639c6da79e33dcf7986cc54c01216620a33cf333d0b489d6af419eda4e89b3a79b9b5bb)
(pk 8 20 0x67a146a0926feb6dd5ced489ac2b49accfe20880dfc312fc1f80bedf3ab34f8c6a857b1ed9773978dcee88b8464dd5cdd366406fab73ccf5dca6cfae3f3092d61d974f33e6daae33fec37b9dd5cb4d5dfb00c74bd4356123f7c5ac6e39d0b39466b2a1edc50763b3e571b7c59f00c54d5d873cff6d7c278bf7d21321af9dfa62379a5ec31e3fb02c7403195934bba628457b7ce6befd8de5da5b4827cb9648bceccd6fd169920457134337157e64b359d51af3a2fb433de8cdfb191f68cdead19ff40a26a5c017f0a94588a26ba70e8cb5342c5a62e8b6c64fe60e8d69c75c47e2681629b39a9440b66488a99d5e8d31355202cdb10f913d0bab191a9fefa1b20ca5571482ddf9c5))
(pk 9 37 0xfb4e7b984997e4d36e754e738c92f4dd09aca85589d70d72665ea73cdcf6c532d9e61ea442210f4f0ab2ee706aa709c835cedcde1d15cf8d6e747875cf7b0b7cfdd18e1cf37f3b42a663cf9b93850543cf6dbff06cba7b4b038629fa6e73892896d925a2b16cf516d0e8181efe6727bfe4469dcf9f0eb584b0ea9dc5fe6db99fdfa334297c9b0d98947de3a365cd4e66ae1f97474b4e4d88681fba439eede7ef9bc6512d41ed8a79317c0de1608d4e7b1bd8723cdfbf83bff87f737eaa7757cb81a5bae117a1e2f9fdc6062f45fdb41ced3ce15146aece330fd6e155bb65133c8b3e36cab581f6f0e4ede09ff7da0d42aa739879da8acfbab8ccd667dd16a7874b5ce2bde3996dfa7699c418697ebd49eb799d092ddec6bc2693d5a716f5601df9ebbdb77878fea23342adf8ffb)))
(br 185
(pk 5 19 0x15197e9529826c4da862daf63aecc7e7522ca9db1daa81bfb3f9edfe6171)
(br 160
(pk 7 20 0x3be1862f3c78aff32e2a6bb22298cd76614b341869ceffb39745779fcdc9e55ce7a75c49069d484d1153a1542b294566c132590ea44ff0a6e75d925bdb228636ef7b2a6c5f2398ad834b32a778eedb55)
(pk 9 30 0x1ba4d21434d6863757f5736acc64dce1e750cf2c6f491c62def32b5903b25bc1fb6a40f068be2493cd7ceac71dc6b594352536ef731b7655e39b1faca2aa7f39d8bc62fa928664ad7ae657cc38994502e6aa8aa7a8a71c0f3275d7a29af3f8e32a3bc2f8a6daa5553f0be79db5e98cd7e65e9d945224f3ab04e72a3cf9c08621c6a5ba6b5523945822395156051abd29b5703feb062b58e516daab987ae8eaa5d3229b223829f6c9ec11536d99370e2b88e68a7a5312d0cf5a6a7516a6cdcfebd3ab9eaf711b523976df462ab1520e71582016cdf5cb5066a2287ed9ebd24b33ae22ab599e5de7218d60f70b18fae37b4137319332d7aa436f4766297f2a1556b6f749b726b315b2778c777ad73de66ae2a5660796a6c75bdd9664d890fdf5acb64c555afd9dad82cd6cab6b74baf33b50c1ee4cd6bb5bd0232b24f4cc2d63610db6f5e679aa18b6fe76a28356f429095ec4e7c7197b168ca0f2897554cf46a6d7acbad9afa14645a9e8b6dedd39f6c1ab9443d6b751abd3396fcbb14c26a9160b8acff82a21399fb6e629a2b358c6ca92af1476dba159499553f9edfee233fd))))))))
(br 167
(br 102
(br 166
(br 159
(pk 8 25 0x219e415cb5c99c0ffb84d64bcf6751ea21c6c8d00c18aa3df3eec276a099561b71762854bb04cab72a852b7e78552ea67e2afbccfd88550ecca617ad1b93c36745a2ecfd1c434fdb90da9499e27ee9ac99e0a3a7b2d4194c4e6a542a31272d346334cf009357729bcdf4866161c6e66334a61b1d1fd08ddedcf1ba933d1444865a63f69f5739ed1436aa2aa3a160d984e2e9b7db9abc9d836671994c5ef5cfadc99e522b92ee7a1bc95455dd314b)
(br 171
(pk 7 23 0xa7bfdc84ef7f2e4a4e3007c6cd3f0fe22d462e167f2d2a152f3bc39889686c07643f88faf9727da223b8a19e22ef312945ecfdd8c2e4c5ed5279c54e23e307fbec3b88bedc39ee7391d88908deec5e6a2af5f39cf38e717d700b8a4911c24736e2f099746e362edcbd976b9726523b7386c24b564557b5e3717844c55e7b7955)
(pk 9 27 0x75661d1fd672e132cf9e3273cbf74bd3ae5479122b1db3c37ec7b3dd1d76cc5555e17844113a1d75d5e52e2ab8d49eef13d54cf3157dd89e3a1d2a8e0168309954cef7619a2fd0bb30be5511310ac6cfedc13678c24ba39b6e276376fdadf42b007667d6125267f91bdd9693f1b27e2f8d04824bcce1b2d0af38dd4aeccfe23708bf89f8bf3ec3bbf7e33bc94b113dbf471548e32bb99d2e37239d2ccec14029a3cfa2b0eef25cd4f6275782beb22ee5ec1e5dcf57bab80433941b4a272ae70cafb77b1a94a3b9d006db0da0de31d6e2b2594ccaf8cd2a0afacb3b898dc3627c1dd86ad1738c98d72efe2ef112e833fa939e13152f21855bbcb9eaf2686ce9dd2854164b9a891c1c9e5e7070179da2af7570d92e309cedc673a38d41f07006d18d1dc92e546119c6db68184b0e3fa9497e21a951792fd38433b765873b52a70bcef9f61562271b907cf0bc16ec7071b373a310d948bdbf53055b8e8f97c2ea9464871587e6730aecc474976797600c7c6aa602c494875fc5d3099d0cbc52cf5a0d8bce712326b26e7b3d85aecbbc4e35e17adf5ff7)))
(br 146
(pk 9 29 0xa8612b8d73333e42336f885a6334fee7528869234fd7c33539190a52b5eddb65d236a70336bb3e0dfb951d0cebc561bfb977e4f35e4f15a129891425d72dbab406fbed9aa336eaaf946cb94a4f6dffb0e479cd17f6470c96b9b7eed7b5fa52a4f790fc8f61d1465772594daa971fef76e698ba54156b8cd84fe911925db68b8e357ddfedb1213bf6f73f8c94cb42a848f61dbedb454334c9fbf1b9fdf52119b7424c370ca6375af28b64699b8e9d9ded40c9ac6e8c4917b25eb8cd1d0cd6987f6baa7e16f76e8a57917ba6a48cd196e909ae736fe19ee2b727b8c6f2c2b4731cccc9e6bffb71ee2b9cd4a251425ca8c2ebb9327a3819956e87aa309ae9125daacfbdd141ae7c70772f870b4aa3c6e763e0ab3ee752487ee54e2bbefd284233fdd79c5fc2a1f67cbfdf9722bb4c52b7def65b8bf31f94523b1)
(br 178
(br 159
(pk 8 26 0x14d0adcd8e7f136cd0d15e466b96b9351d0a517401b0fbb54cfb997a66211b3dfa70868c053481bfb745175fb7d4971cf9ed578c56f2334521e9cfc868e530d42636099d25f28dcd568abef7790fa56ec4bee99cca37ec5730b83816429113b24aa670d84d1313b9e8d7ed06dc5dca6329988029704eccb5490c56791d1ed8daa319983d7c89e199dd49fdb8054f62ca37418e98bc99ee7a44ab6604eb34f3fb7794b8abb52991d0b12e1b1d314b)
(pk 9 36 0x6133e66e790bea478617379f5d7252dc3f2d4513bdc8602cfadcc7ab9efa94ae59dc41c9dbb292c55592d191f6fde5723d5cf2913b77d4f6ceecac627eddbf45716520e7be9801738d1d19de5758e5f298631f14ad471d7c2f8fa293c9a55c29ca57bf0b33e215298ca35923ca41a69b6dcebed49638a56af4668a25d1d881df723c0b63b76a0fbfdee32db239e5489174649ffba2b6dd373c6d5edf0bac6e73d7528a5076d87fa16ee713bae9aaaf9681a7ab7c5e5291f718d7a8f177859bf29b90a5b96b13ddd373afb17bcb6ca572df9383f74c964d02ae4a62b090d949988f17f60d99f06bbc5f51949272a9bfef684e1df9c6e66297bb1dbeca13030bee68a6134c44612d64bf837ea540cebee9bea0de784e577f9fcff7b2fbf733d0ff73dde56134722715f7ea53fae47f7b1efddccf748834e797a0ccf56653fb3f67ec9cff8e6fd88bec9dfb313defb713419a6df605291bc6b96527ddfa5125deb31d0f98a298432963630a383652997ff1223b3c97d5))
(pk 9 30 0xb3cbb55ce2707cbc84cf57b7ca4c6bb07c479baa42594870d9ebef90719ee5640924eddbe65b3e052388ff2059497f7b0e32db45550b3bef3de2f9fdeedf94a34c2325d19b6c442f13acb6cc27508a29bfeed30f7b2ff193089c8e52f5daa114f2c9544e75dbe491daedcb46b6d4a1bea89d3c968d0933ccee765212d19b4e565874579ef0dfa4f790aa9aa65b617aee3807ecc5f4f6e472d094199ccf6da35e5645f227784595e5f51976f64b4ba3242336df5732ec7310dbea5a4734d15872ef11b8dc7655090ee922f9977e3345310d847df5d0ff7883afdb37cf75d17d9773df552466dbeaffb02f59b727e24c6c5d4b1bb394c562e8e97c3b1427bcc31f25c6e760d8ed6856cf03e851554b363646787c1a7b5e9a675525cfc7177dd76476b8d70e70dbeff45b2045aef76db10761dc953b7f5491c71b9dafa126ffec8b5c241c86cf7aee7b5))))
(br 82
(br 159
(br 145
(pk 8 27 0xa63a0529c8d8a6e0ea20d5d8bc57159be7d4e94dc1cb9730cd9ccf4671574c04e0e565c89e1b706d164fdbc69737d1d36e1997236be9384ece8d1addc1ad3b2fd66f8de1afcdf12c6c746e56e4cbf5dd3d07468d7ea9ca7be5100aee0e6187dcb65290a719a372b131abac2a86a9dbabd295f40315cbf468bd0e0bdb81a7534c106d0ce5bfb9caa390cb967099d3531b9d6a86f4f49a75826b96e834a6bf4537da8cd21c962b294b90c5e512fceb2684d7a52531d258afc90c1d5cb729238d6beaec4ee721356e86c8eb94f19c59975327a8a3f86c96672984f0ce73318c750ef5ee546e7f296fd95d096ba477927a736a9a6289d7b9ab3c7a5458af9e22e0c26cae5a2afb2590e4d0f8adaa67b9e6a513b)
(pk 9 27 0x863b790d944577dad55c89ac4028a565c4c4e1b15955c835ba9e7f1541b2baa6a8573e0f3fb9c1a9a6ab5719f4fc937d8275713572af2621c3667ee61a920d9ffedfa89e598b6f8bd2ab2d663f3855547ff5cc5fe1f068573e5f7e46b52893737b84fdf22c9c8e7f683c9a7934601bed2699eba3139928e2f3a6fe75f2a056370ca3e4c73ff06c56df550a9fc1ad5d086b211dd16379b8fea68b3e474f3189e5e3aa771af25ce5442c3d82277b223b55ab834fe15359899f3787c38dfce70fb442acbde82f1f71c932e037310ec99734ceafe42d57ff2666dc1b43318a43e78750c1b0dee5b35e346935bf0cabc98531b4390cfea52186dbebb9443fc4f72a6a1794ccef22b9a8276b32f72b26ae4ff74cf4332f19d341adcdf066dcadf429466dd15c5773573ccf29dda78671392ef2bbbd44f6e13cfca6ca27aa53acb91f47164132a3643b66f989a299468d23834843e6fa1bf6ddba15551b1362de7ed5d))
(br 165
(br 145
(pk 7 23 0x5104e746cdffb836eb18e553c2aa51ad4e2b83f4b9ee69a68a57e779a8f8a74e4325d8e8e344469a64e7bb2df5df1c6dc67be5cd427f7e39718d30f31deea52bc1f062fcfa431f2883939a1872bf721f94dd3398deffbedb8d57d7a51a9269892cbef84e512b17a68ee36b1cca647a19acdf95a943df7f3848e6b4f0cbdc78e23dfc972adc138df3c35c73b)
(br 118
(pk 4 10 0x9ff750f6e30f94a2ad78cd976ec135)
(br 187
(pk 4 10 0x863254d37b954d5c572fc1ff98871b)
(br 136
(pk 4 9 0x37e65934e652efca64d35b689c36f7)
(br 139
(pk 8 22 0x3fdee2981df6ebe7527b99d37f1cc354af84f73ef04e3915955cdfedcc496a523c6ae4efee78eaf951914ad3038ceaaf2a15eaee6abe4b946698c8e6661e055cc644d33238bc490087c4f0aee377bf6a2dcaf4b8d1aa9d639e9caf52e39ee8307bfd870f946bb1934da9e753829345dee6a49a871999a6543347b0e7f193cca2a554eda7bafb26b83beaef318cb1d0da7239ee83438d72dd33bc7d95770e7de86d39790697c115eef73df)
(pk 8 24 0x21df5865115cfe12431b1d3719e32b54a768dfb6b7b48f3f837be68854ae7793ff4a5c9974c63b3eaa63956098b7fc628b7cd3248d3125fb288dec15e957c3d9f23c672f4902a5774de31ccf1b46498cd245c6327374cd324b2eb4e1af09a37d24b8cfe2e3fd9fa5659492498beb1444b573dc4da48e64d46bdcc7bcfe6983287155cde653f5c49e9cf72922bde69a8cc708e4925ca612e98aec77ec68d9640c3ca98fde31c10724e74da657fe9433a767ccc624318b993424a91ed387cd37b95466bed6f9fefb0933838c8ae56f72a8249a6f3fa9428f794a379a87721999fd063a6d1ded1873bec4965da24f25d7ae8da727f09cea1e540f6fe9c33cf80f274783664155490f352947d778a8aedf276989a795f69ee44dfd9fccbefb3eaf2ae29a8a0c5ccfe1a9fab7))))))
(br 177
(br 155
(pk 7 26 0x5123dfedc9e07a925cf3cfb05f5092a1b95db54ebb0a365cd6a9db6dfdc15ff090aa5d1c2720e2f7bb51db74079b4cf9e3ca123ef8547cdb23aa92c13ccdfe07a3c24dadc33db0debc9eefa9df51d8dd1cff1f19f1dba21d55bea66d855b6bd46f55f36a10aef9b64e4e0e8f077c70f9cc8ec4425194cb8cd5976dbeaef0fb1dbedd2a91dfe731d92c25cf1b)
(br 86
(pk 7 22 0xc73c91d8eb747d7a249ad16689dde40ec949ba730f39a75c71541e85992556d21fb8e6fe13d6e75620069dd825d30ba2819b0b7107ba33faec975ddb424a4a2f18bd22c174503079d71da72ff1dacbdc8ebdaf)
(br 154
(pk 9 25 0xf60a44aa52dc86292b7781e39489442b12d60cdbb2c07b5ddc86965f86642abe5d0cdaaee0f77f9856121cb2466e773d94a209bb9a8d5491acf04d9c97ba35bd73c893092e795286df3da3083c2652292b5dd1aca6792cd5e63712dd28b7dbf531d4db39f3866e76e7395174bfaf0cc1edd469a8dc4aeed339d9e8336ea9cd49c53e8c445315c1b25dec73adcf6fccc1e61339a613eeb7d94335d5dc964dbe95e68b894c8f1c6c927b965d355deec157795a190975926a698cbd71bdba19a7aaf84b7c6c8673c74ac145d02cd315c7d79934561b069de30ef9a6dd6e63ed8df7efe268f4b0ca45f64e152b09e1b75b8dd76ca8b3a21b7798aa5c15a353bb1d94a4a66b6e99e86bf37e2fca9492ca6a31fa5e0e77efca687149a945d15d91ec7db049aaf93c878e1dd7d6eb734d7a8db1)
(pk 9 24 0x989e27432584c6456e70f0881e3b81e4e40f7311ffc27b7a9d5e61c7640f9debc0d9f70b7d47471803112f4a954495977b9865d84ce63ee5232375d2a9a892d6099746cd133915bcc6b3b2933cd444a22a32557521a39bf3143dd2984b5d02f5de72b8bbbeface7fa954cfb8612fead18bbd182b956069737ffc2b9d8a62f3528f92199125e9ce477b8c32bee671878d6298a6d6ba611ab97aba35b519b73ea846b76155b985538cefa6e84ed68e259a990cf96799bb137caa63bf1750c365db7ec48e498719ad2212549a2f740c5e475978caa553c7afbf092e2db1536d897e199e951dce7af7a46ddb773c6edb3b09c54565f856f475763b6db089e471bdf4aa515d0772e300c4e24c9e323b0faf8b1b9926134caaf4ea218bcd3132ae75ee37eddfc7b9d09bca35b6c468b3b28d396e01a19a6f35dbdcd63712d4159a326ba334d76fab9c967f3aca3665c9e47ee8567f3b1977aee67570b7baa73fb1dba6b45aed442af212a9c67fe09f64ea116e69b24362aaa1543471f))))
(br 171
(pk 9 25 0x6cbd7310e65d22a9feaabecf83b86e924217e3bb4c2701b71cdfc2fdb89ca6abea9cfef2ce4d5c06efca6a49a7b343134ce284e6ef54e34dfdba8c6eba0d9a6cfb9c741c8ce74d3c894a0c68bfb7655dc156ecfb24d30a765270dd75442734d083f1b8db2e47bc997e4ddecfaa718ce909a6ca5172d774695c1b1a64e6b76c218efdd306975ce27798a5e91c30f38bdee01f11ad3ceaff7787d471d50e9d5edc29c3f92e423a476ece30bac5f65f9adcd57d72875f43f67dfe7f2e8c254428edd776cd272ed2252377f5110e23ff9d86e015cac93d1ba1ceb68b0e6ae14e428a36ae94476d46e868d298fe915119d09cfc991c6eef41a194c9e4b21c499381bee49ca4d574e22973ded784f146c0286cfe5fb7299ade58c587395bd67d8723deee79a94476526d63aa706d897e129c3f3576cd7791e5fbc9cfa6655dfd865e92211b239adb9744fdbaa786dfa2bcafb550d45ee4ca4c6cabbbf6a4a35cc764b94c8e73ae9555389)
(br 116
(pk 6 24 0x5ca9278c065f4a00cdedc61f371ed8ef4d6b551cf2efd8e33bebd7a1cd15b66b73aaba8db0f699171dc46691609ce552a156131)
(br 118
(pk 6 23 0xa4f79de855edb157fcdbcb9d4d36393dc5ba29857a3377b9af50374df5344020d0fd06ca1dcea8a611993d823e6ae799e7f)
(br 164
(pk 6 15 0x1349b3b60d2178dc9abc28b9ba9a66e90bea1e0de9a40c7ccb2eb9d4909f3ebef78841e77f8dbbfe07d5f156e2eecd)
(br 180
(pk 9 32 0x97150da0e2c2a6699668cc65369c02f1af5bbc99cba07c65bc31355e5ebb81f1b451974de46fb65d2598d7757997dd22d2e6e9d70d763753068bce86e87e325bcd14c4a333d4e678f3bde78542b16d4057ebd220d2f4a99e6ae783d44cfb1cd61dc1af341a3c4eee78bb5e4ba19b9169a67aa71210d45a72e713b745f165787ca2dd0783ef2d16d97a559213e9dcedc86248b22d88dee71b2bdb65184a2d4e29679ce79e6ae60d8dc0ddb188c76d09517aee4b18a99af81b06afb62e7af74c6b175df5fba32fc9bbbf2bd1662cba88c4a2c136e2ddef335f28cd6a706d9cdd733cca439068e92e2f6fde55383657cf17bcf3a65497120dc5fd8bd1afa7baba92699cd2262dfb05172eef3ab89485f5e14d79d5220d511344813ce4a3cf10c27c6cf1c5b84b9fb60fe4c459d1bd790f0487714189dcbc1e2a57deaee0fa88eb67b9e64aedab08e73a9acc2e788837de0d9cdb6837799fc4d3649cf51354890f041eaf7f)
(pk 8 25 0x6e0f45316fc255e0d17bcca522fde38ffcf3ab05063aef0a44d27206e6d39333c6bf0e63b8ac0333ef44df31344f27867ee9236c501a9117b9b85825a8f86a2f2925c73f3a729e8d6af0fbf9521b4e136409d0c974526952985548499ba35dbfd643eba0ad445e6ac90a945fca6ff5d8d13192e4f2721a91459ee781ec77d4ba875e2cb7e4cb3bac2199b972c242056fdc2dba30b3d7703ce8547c13cf79b4c14f389ca9a335aee0109dab9e579f42a74cf2bd45d117bccd359db)))))))))
(br 92
(br 166
(pk 9 22 0x28908c89c5e2b33c67b092e5d0d8bb15dcc73625d1b46cbf13d8dd239e84cec3b1ce1f3ca62168e0d9745e3b2d1cebba48464a614feb5ef923a18914de6e164b8ec53121b34b104b443afacbbd28e7d5ebb3e7561d65c2f2e798c59e670c88061307199b68bcd1110c5cc366d1794d0c9c33e7a78ef5107a3451bd369bfbe85f5a4b89e5e359d923c2c1bbb1ad8d78677f06cd43f4309e0e309ff2e7074d579c6f44e2e8ba5eeb2bfcc12b446bcad0d84cf2243b0c4e6be745a99f67fd2a23589767a78513a28c30925ccf530bcc23551913bcefd269f25db3c0a424b86d8fb83b7af5de3097da06fddfcea2deae0504f1579a44c316a491fcec01a39e5a4696f51a71279ebbdfb9d55e69a9c15f21b116c8a88971691d0d5e125fc999673d7da6b72c44c3a5ca513b3eef29c28327ba233e2a4553abdb4308d9a47e6962f5d1af25f9445aba3b23bed029c991cbcb9afbbdf10c5d3aa211715d89ca66eb513c439d1b09bccbedf6b106fa64b8cf3b2ece9a3885c339d7e6231438d1b9e34972ecef490f9ed7)
(pk 9 41 0x78626fc3783ee5d19b6f2e3f8d6ff01f97c73ab0e38f540f739d5a2bd10ec4f77335628c3c5e4439919b6f48c7d2b4e16dd269cdaa8e421ae36078fcec0793d85f6983aa490d3ee29ae86dadce4e6331c6c16fdf53a8cb8b6c8476a53dc1e69914d31b23d780f57989aa2fbfecf70ea8a3cd3cf33cd238cfe69ef86105297c3c1655daa71bc4f9f6511255e0f6586d9a38d84f74f0c25e9e85ed33c6657d198c296437fd2beca64d0d9cb0dd51f42fe998e97799a4d21e0e1211913a2a3969eeba1df20d85ec24bbcd15cef27645e230a3fbcef399cf549712d35578cb6d971de698921e6a9db0e39f3dfb34dd9a545ce6aef8d7e228b3c0f7523ceff757e3bd8362b96908ed8229b57daf2f306d34137963646ae9779a616fbabdde5134d88cb6dfb798cd1a47913ddb6d2246b09daad329434d84ec615a4b9141589dba916990352b8b9c52d7a29bece350d616d8c9a72943f483fb0a9572e63d446b094a27352893ca62f83676dd19e38d34347bcce7896d))
(br 159
(br 66
(pk 9 32 0x1add70f69c8441bc5b9af4977da5d7967c84a57fb7f886a2f6920ed3a0ca6df65294ee4bbfd3cc71379abea35773f12e8d1cc9e4efcd3893e7e532a27c883e6f8234b9897e4debe1b63b2c2ee2da8554582ea1d72ac702946b841e9483a7728b9da73cd0fab35065858fa913a92eae132dec8e1ac229fbd7da763b28bdd7439faeda7638b84491858f53aa1b96d39512c2c4741c2f5da925c0300651c117c4b82c524791245960f9491d822f25f931d725c9e2f91dc5ec45aae8d4323b9ae58bca59497344cb6e9edfe1e7183e2b85d725d3da639a7545b723aa8a65d4692e2f1d1305f2a7502a2d76350f33de6e4c0dfda5309a88bd74a2693d49f6bf8c373ee3980b12e26519f814746b22c1079c4730f17a4e11859489ca44748eab85e0eaae05814ab2b044e41e7188eaa1cffee48bd3934c8be4c6e9e2783c2b822c2d8ccb098bc2aa42f29f27dad5a31a90e34bd4eb2afa531bf98a25e374703e444dc1e6861531d3c1458ab7375571a77a21528a377f1b86ee45d0d9fd7d15cb454abe9f7818e4c14d6be974c63a3cf8b1c4c87cd1961315f488e1b91ba99c1ccd1b948e9afb883b4e51e6dfed3497d9)
(pk 8 25 0x6ed237067830655154b8dd8c6ecb791697965745f8dd76e45cb72d2b8b96ed2fe3f938974d0e7a49fbddb9d64d6a1be9e9fce6de18ee4d309fc1a517269107af519abec9675b289c5e372aeb49fc352279cc7343e634ae9823094789e7a5227289509f8e107856d199e9c50e63d91d0ef35b8dcbb7615f98981327afd8de0d7f90acbcb71bad269ffed0cbb090e33734b47d43795f6ea62113d18e9e9572a15c17da63a6b721c516f4c4f7484fe4d944e537da5a55d75cd47085642a5cd9272987aba35eabb269d0ab4925b887a6bec217b7994c394380b1433e70e84c13865a2734deae75d22b49cc69b90ee69b9327bddbebec849cd2a5d3144ac5d5ae74316957299d611b))
(br 180
(pk 8 28 0x43c117d9dde65a624d3442fd2f22e5a3491757786d7668c5351189cca9820b1ea055b989697c1470722d47aa3483059a307e3660e7da4fbb028018d1adca88bbe22716158565b76911ba5ebc39e5d65f686c9a2a6887e536304d723ed726d36705d5c222a55ce60f355e8de349716957af5d9d2345aaf375874bcbcca65e06c74d5a5bf08a453fdd0aa45b976c4fe5d98a946b649a4e2941f9d4cb46f15967d9a85297d2260e6b011c9c6a88529ed13144a51bc8ac98dee473b7355d8d855f8969443d64546a42117cafe21f1573b70a6dd745d73afb578d837d3085b977c9f69f6efda885bf1fae45eefdcc5a1b8bfb)
(br 182
(pk 7 22 0x1d2989ca4aa7564abcc62f0492a5571179a5abccff1b07988ddab76063a48b133de61b0aa9358be2c4e12f16635e297539b92a51a86f0e06fb78b69736507bcc3653033aabdfc8b17f26376fcba8bf6866989fdc9b045e630d8fc613f9cf1b45b9)
(br 177
(pk 9 24 0x2a81e7f25d9f38f7af53f8b0931d50e39163b8bce3a43afe93a36ec23185ec392ff22c8b5df16917998cf02852b47ab466e8be7edc66581b70875db94ca2ca47350bcea0d036b0174e435cff24bb31371114475d92dcc4d5777d4f0dc4986c8e4225d8f46679fed1884ded61c6f1919f765dd4ed279693686ccda727faf159b1668616baf2ae832387dfe30878c2b0b5f49fe4814cb69b56ff581624bccb46fbf17916a2470d881b0e90e9ea6fc3e5a1bff206f632c3c65a97ec42aa0be3e7540c538e372fc8717a189fa930f90db489df7f167b7ec6eaaeb8e661712ab041e39a370f3a867347b5a8a60c83e21dbb1bdf45a0a432f38a5e2c079c63bfb1cd6a4bb2b6a7855fd7433d8a5acc65541b2b1c5e699b42a625ae594d1a971bbf97a52bb6531844f62f69c9fcd3d21acaa3d78089c375e9031b1dcc243e6bfc6b5231c38bc6edf985fc73c7700aed824b85fa5f8944668e8bc696fcd184a61b98aa55f5e9534dcd0f83ec260f12ee490de428c0c8e1798fae783fc516dc5e1ed3a10edd0f9a3cdb8dce828e593dda786b2925dbb9679f3178dce866ff1b14d7463a4331aff6be984d354f1a6fcc2fe37bdaf13)
(pk 8 25 0xb43ea1153d8462cd37ae24d8e55608867edc0da12706e2863b468a36d397e0117a366f164523ad146277fd274feb1498b2afb48bd0fbc5517fc375ad3e46a07ec74df6290a47fd2b4a22f2791ceb2fc6e3f438b7d6148fd89164e3fa189864da671c722d5443ffefc09f48d8bc74972fca65506cfe3347f7221116dd69b4aa62b97aec7fd9fe6d004276e1fc58db8e69801475507e6eb909dd9177dae80315eef34ccd0db497bc5cb12f9f6d7fa29a99e2f006f642351ed57a9c5a6d06c7e131792e863a87b47e6373d49ceddf6abd92fe359ed72ff57a286d6e8d2ac95161))))))))
(br 102
(br 177
(br 109
(br 139
(br 171
(pk 6 16 0x5e551effaab01a441a7b0077a11bf8233f85c74ab16f5d7683621746254065555bbcd1e7c837e9fffc492a9d7d824391847b8c01aeaed227b1799a24cbb6a63)
(br 160
(pk 8 26 0x41812f4acfbc90fc4ea2fbbc60ae341bc9cd9238fb8be2e381b258c20f2fc4d10165f1c6bd20d3d93ded324fd5ff0b18d1aeb9504d9f8b1028d058def6419a6c93ae8b48b54af6bbdfc3f97c54d321cf6be8b854593c1028bfb33f99de4e845c2eeb50c664ac999c24c69a6f2131d164d82ab87aa161eaeb9b262405b0717ff5802fffd18d06c9734268db32cc5950f6545cd47210b3af267bb2ca44d339d66cc9175d3f0a9d760e171255382be1d18deb8e89254b49755dce24bae38d9728da724f3f875ec2e0afaa72fb6464d309e09cefd398e84ceace10b660aed1daf376096a244e763124059f8e764ce54beb53b576155a029d6e13f69741c2ab30980b766b164617c0add31965cd5385d76aa1d734634b66659531b24ed3260c5517106558461dd2f)
(pk 8 30 0x1eec6831c6af7ae41de948c2bf0888c2ffe95baab2cdda11b5305fd9f0501fea7e75738de621708ce8a7097c1791857c23bb0032fdf4677f54e55ee8023a69576a9feb0be3433dd8ee9c97d42aada87905018ae5d158bcfe672bc558387d8be8d12438eed48d28fe7e919aa17ded1a8ad025f9ce55f5bc8032902b9c2fdd8e84cfe4600c685ef4051d02cd284c01d9967f5b839a9fb765d0be5e2273c79018bc4655765dd78ec8317df433f59fcd47316153ddfa65ecdd558920afb4c09d7e8317b859ce6316b31a51720ffc737b27722cc82e15c3973d50895551529fdceaef3511bf5fa52967dce8afaa77d5e4cee243fb)))
(br 111
(pk 9 29 0x2fcff59d79665718cac7ce783136342615df53f069ec2b2f3fc5383f021c85667ceb85c8f34c269f2b8668afaa204b4bf6afbbf7f65988bea59992cfc9523456f3f580e4ac64ba695b26334cb5f76619eabeb42beb0c1520ce619bee6b0a3eaf0cff6138467dfdfafd8ab9d97ff3571df53dcc83f7d3c889186675d5391ecf9758e6990a14ed399fdf519738ade5c5642b7de780f8bbc67567d65fa5fb1df58515abcb34fbf6f2111cc56cf9748f2bb61da1935e9db0611afad119279a57b92e9f0e45e6984ccb15dc1cb327c9d29a7e50f7c156d88502becacb3e75f4db1113fbee62f9ec7f85c1422fab4e5fb2307ccaa839793f85783234bc8d33bf34392ae86832339a8d60e78dc77c0fb2f924119bc9757beb7faa99dd0c4c05b50065540afb7342b2b9fc2617efbc9020541bdc2646afb38b)
(br 118
(pk 7 18 0xd297accd736c8fc8be37bf63cafd57f58aad186c5708da9e57e0cdf15c460a204463955935fc816dee865feb6db85e405978cb3d56661352b10ae72ae5720ef5d7d2a8de65ff65f67f2b35791f)
(br 146
(br 34
(pk 8 25 0x6bb55ce42015edf624bc6c902cb57d0cd2719f7568dce549e2f4ad91aedf325d354be215af8e7f91bab5e3f60387f6c6cfafa54fec759429876c86192bdd1ae74b33180b18c0bf709300894ef7f4a719c3462c2541905318615b2e0bb0eeaec2fd64ce976fe004ceabe42ccb3134ab32a7f78c75b85ba5a571f12e64fba35766482c05a0e31faf80a858ced18c70c495780a338cdbe337d43132ae9f3fc27d53f6565adf19ab)
(pk 9 28 0x812b10e87061757aec7a9fecc631582b9d283913072f2be7f1957df4fddf13836ff23065d9aec65afc9a6957d93d5e3d4049f67b1380a66f90398132d0da32fb3db75aa913f92297419d0ac0115828162748ee10e85f635a11bc84cd1a15aaab1d3f86d0d07d18e70b9ec838e3579a6012a7b8f846eb83e15fef105dae0fa7966837d66b804b4e83e173fb08549eaf2f83e2bb20fe3b108c744e1b2684d7d8467b4393e94f501783b4e49f4afe00d78263908eec7f5d3460fee82715eec195cd500ceb8c85cd320cce5f09eb2dc6018bed71c675cf669bea2b6eb9de319fd2e80a1a3677902c284c2ded0cbfc26563df8f392e15f3a51a67b0e1210f5f1afa3e34d9234c057d73bea5d78c66ac27effec2fd781fc907da6e726ba7ce70c2ce7bfb679277fafb0315c46136fbc92ee74a432f08ff607d848dff0cdf4a732c2b4bb1823fdfe849bffeb2fa023f7f6221799014267ecafb625d7d2703905f8d5600ba36d9f52b19baa6aa187db6dbeff7934dfb02beb184be0155b460983f9291559a69f63f7b6f2b268c022f8c268c0b7b85d923e3c7929f3d43ddf605b3ed7b56402ab34c4e09b462f956bd67dd440eca5c422ed72b3f))
(pk 9 28 0xe25e5f6556491e836f8bc55e73df6c1a54d3175cfbb324db346fad545c15c6da91635f7dd4e7409be2e11e525554f77537c930ab5d766ac7fd82e62f5c8f17ed742b77f4db319105d6631afb73434a393d4d313ee0c6308d2e4d34cf5e0d7dcfc012bf700b859d70e42e02c0ceac96bda4d67204839fb460c6020a672afe462fd898ab98e34e720ed93791a50502d1617125cd23c276634a8d1b2a3105ef92a3bb70a34d39f88c15f489839ed067f12463e20095c30872b0e4132b99f743aacaf4ab24ebb1cf6f5f2cd3c2e2480a5f09b444088e44ebb9a60e22e0cd7118f53467e0593f5f46de5a8573759cbfbb08f5935d8f6acc262320c7aaec6e99a14efd9ed069efc63f82ba32d01404052af27402fb8c31a017356516857932770aec265e0b85f5d8138331959f9839ec1a1c863f2e74fc3667230470b662c91b3ef5ced3239ed864920b97bf6aa3eab)))))
(br 113
(pk 8 27 0xb4a62b7d6dd17d7aef57b5444fe0d3d9ae698be74499874f36c7c850685258eb8b275be0a53259ecbbaf0efae1dddfd04e3919be81743b75ebb83beb4296909ec9a12248060d4192d540a78a24c5f35dc42645dd8cb961f7ecaa21c3b292e0469823beafc11ae97ee470bd773b89a6b2c77f8630b02db10c5bf67ba7df58c7ca4612599ed0e8f90291beaecbe88ceda8db05ff4ec12625fb026725825573a31a6ff10ff811254fdb96e0ee8cce3351ae22b92c2655cc3ddafa40999f867beb5e782e8d2984c02bfc09ff949fa1dbe4b10dd8bb833f9d2ccb347c11be85ecff428562c3afe40c31fd066743b313c55ae4b1f15745acdfe12db4fd7d27daae8540a00890899c876560bf6d52aa44461363)
(br 111
(br 133
(pk 7 21 0x812b22c5c977384dd120c358e7fa7c8b32238ed3d7c855de76b2e3d42eaf46bcefc09c5ef9ee00b0316576c13ca2f05f1525c584c1a3283657e9576eb24d302c566325d4a1c1a151ac7710b90dfc26099d51ac70bb460d034042a0b124c955c8e0bc2676829fd5ee2178b0069f17e24b2496bef7c0b85da1317bf402e7191242f160d5798c46cc4fb5)
(pk 9 30 0x2f3c0a97017bdcfdb735dff512e662f3b42bbfc6f25bd785579fa225a9ae584d7d9b64608f9e7602ef99e09aa846df2d33d06fada9fa678defda2dbe857d0cb7d72e34e59cb02952928d9485833b5de464695cf765dd3754c8b5a45accec13df08dcb550a62e555994a5f7e0cd34cf1bdfb0e5beb37f841fd70a67ad937ec9eb6d5eb305e9a7fdf4a966aa3cf534ae3397d65619a396fefc96bef8383b45b3fbf7d4662b291bc768e496e0edd25c573208e9a2b2955198cbf43ef711e2c96002bf552fadbe79a6c10147cdb96684e979e114d259a8ec8c11f3d3e08f9ebb8988ebb8bdcd25acda30ecd45505678b49f09bf6fd25cd4d3dff230e2e321d45d77656c9afbcf099cf230bfc44fb508a45820283786f6bf1602ea87267774a708f2b6c334f92f9e73e34053daef00b8b11ff5a5c0568d66488880242e7b52a07cfedb3b746ca2a23c6f7f9fdfa4ff3c8e533052e6a4ffc9d188b8392d230a6fc2fc59f5aa93efd6dd784fcac23163b25b29a826b37f7fa44d7dcecf8102b82a476c2648c0b7e42918bf17e66f96f9a33cb7c9f2abfd699ec63fc3))
(br 118
(pk 7 22 0x3f9025f9a335c7b44e2f11b8393d8a1d3fb09fd02558a73e0b89a31879ee5abdbe72c44ae35ff6530aec72ab7c4e378ca1087408a717b044e0b919162711efed87a984498cb6c3a558bdf97d2aedf84622d4551347c55d7d0fb54b0e9bf4bab0748c972fa7a92cab908dbdb17bf117765513b8b049f470ff9)
(pk 9 32 0xc227c2638b5c6fe5e791687c8ef45aed9896a64b966c5488b43021e54a0497cbb63145fe885ec744f90efacf6ff33bf46b95acde4eaef29a1a2c8b5d470b5158ef71994c56ef7fa5ca5fbfb05cba5302c034709c5a0c5e31b364a446945674fadfc00d9f7d6dd0e5067f8b25ff40567cbb020d3cfb8b4c897b248c6902d402e2d565300a7ecab31d4d3cff98cf669efc1491efd3f78c645e4d73c816baa16f91497eca8170735dfe753468a0102d76116172345dfb108ce9e67e4fa38b52cdff3d0c5eb3550ba54ea42235eabcf6fd316d881956e9d55e7b27d9090eb5fb6fdab82028cfe4dfbcaaa440b178ab760f5f256533541bddcd648668ac5ad774236eaecb58441c0b66861300175de342cb0b1ea68d664b41b9a0151e19e343f241a6903ee6ead099d2063417b05c42e249e4bee8cd36c9b2bd729983c35d3c9748517631f)))))
(br 182
(br 159
(br 118
(pk 7 23 0x74cab7f8d7f9ce9ef89dba04815cb7453b3e08cebf80132db9a3f22a968df7c7220d6b5057e8c2f43c50030243bc99a74d4c32dd2126806bea589e56bb834659f41aabab93c03459fd977fade6484d72615bcd33f9bef896fac8713c23d37f915fc8b8e45dc9e7b0b66598ab94ac6ee5e22785cbe6ee09cd2ab047b659a6e202094eaa3e6fb51b185bef2cf)
(pk 9 26 0x6fa902a45566726b9cf68108522966302ad098e87dfa2b0853b16213db7dc473e59134c7b4e98720a3fa1645fb88897025c8f9bf7d318d82e8ae85e728563edf0b86a37faab1dff0ba366131aade44e31421f6051784dce25a9c70a4b58a5c1ba6688b96afaae2a8107728299494e3dabeae4c6363fa7ce7f70369ea445e8506a0457f189c837970147de49755992a96f459542f2a9588e2dfe6742885f90be7e6226dc9fc22f2e0bc41d7347a9a205eeb53a8f827a1308bc663f7d10a75216058fb18c61fdaf8aa4e4215f9ccabc2cce631f1257a33d7564951a6221261cdc5e9509af988856323308e7f50e71c7f0ae278a808b77437ba9cf8e2b16a1cb31b1f0cee5c2c224f9904c7f7942f7cf2797a5ab6e07c6665c55ba64738fe399f85311844af99727273b92de7367c1a2f2163d586ae636f428afe9063331eafa6559ce4c78590a190d213ff4cfd1265e7ea7d8eb2e08d0a7be162f5e9d4a9578e2b96efb745c1))
(br 160
(pk 9 32 0x5cff670e8083417322f1d93ccbba847b6532d65352145310c1029d8b84c17f76399cbab4c4667523cdb730a71bdfa43b3e1d31b7874c84c393f4e67509b38648f0ce5e18c71c47afc85b9ee734515adfffba0cb447bbfc0306fab3e5f92f758e5345312123f9c7f7b91f8708fdb2992c6f7eb7e5d354315a29a6137390adef704782ed7740bb66dfba29093c7f8674cbe1cce116ddee2e6465d828a8fff1ae3f0b1b85c15c48809cf74db5f88cea48dc9ff8709c190763c29a624076445eef3a8c85cff5fb8b7f712470b6e6217478ecd355c21024df6dcc8b41c5d1465873b4c5540cff81466db178ed4790b72594d87092e98df44b826713889c28645dde029790b6c677f82c05dbdb8756e3735512f871ff0d758c7545154ea6a8bc2cc4a8aa1245f218ee0954843bfe3ff141d14be9d93d9dc3a55ca0b90e1c178335151b)
(br 106
(pk 7 27 0x25de341988922b45dfb6dfe1217d9e3389c64d9f455993c06c38a87573be258d89684629f86d5737c5fbe8cedd15b1d15877ba0eae2d9476478e7acc8740ced73b7cecdd1b310907db9836dfff82f8737c44e254b31ea5619f713e49a691)
(br 158
(pk 8 25 0x73ff45cff8500cb5d34505c6d5e1cffd5601a3c64c4feae27f39068c171656772d173b8cec22abc91879c89f6cc121cce86af0d89c0b249cf0d9fadc4c138b04c761b0be388f3984716c3804033b436aa2a95117bf622fc1a81bfd0dba8af70c88967067bbf84787655243325b8a40ae73c44902de308cab6c2ab405385814eabd7be498b9c968f5124832700b1f0455b708c29db78211b2c4e795367773c4c4ba58cf940585c2639d9bc8dc8c482439d9aadbaa9c4ff13b7091b0db74c8c871560d82ff5afac23b913acc26088901426c9458d9fcef7cd3)
(pk 9 30 0x4e7686151b62edf37fbd564b8bf77b7e84234f34ca4638bcfc0d2a2780b98c9490fcb4766237b3edb23ddadc732959a5b0e0449769c91ee16699afbbc5f3bcbca5cc9e14e768a5680de16540b8ad990b7c64ed0a72d2b83276683b7448113b558eacd3f1598c537e3b20e530cdb6557d64f409344abcfd37c4b9c87e5315f26fd7d5bf2f5eafd8737fcf49ea284f0c12490a5564d739857a2fa2ba7bf4092e3a24ca6c39ed9c4f476672961d02b45989dd1484d2c7b095dca6f27f1ec78e05e4c1c499caaab2f825a22b1548c028933978aa7b1bc19d82f357096daa85e56f5f339838167fb30ab2fb75d1fc56532d3dc8cf6694e8e78be252c1197c850d56671d678cafc5170837ff767c66c399e4b975ce4b49e097f76d8fb02efcab90acdbe002b57ab3e4c064b04cec49e204cd2b83b0e8a816dd98725533d3f2d3d9562e42c4112b1609638236cd1790e1faac567653db19278aa05e4ce625394e7093a8464b6daee8320e3a1275065aa8eaf44e7f3b1fcaa326e8b2774eadfb32071c4b768b82eba216de532809482b3b739126f184c036109c01c59ec46617573a8049edc1709f70effc17e202cfcc62a36c1)))))
(br 113
(br 86
(pk 4 8 0x3045d8e13779ecd75d21)
(br 136
(pk 7 44 0x19623fd934561dd9f068aed53f844394fcaf6964d9f6cee539735be057e996ff156e464d327bbd7a61638b3837d6bb88c9a4f4f8b89c65ad34a010c934d3e2e058062717c9e7b3ab537f89d9751a2af7)
(br 118
(pk 8 30 0x2b1932cf287e4d11b3eda72119b7d33d4a7232cae1ea0a11fe9021a744faf396685beb98313aa9cb04c0b94036490a6e35565843806b7aab4cc730ec7334f68cb5dcb3417539155a31aedf42c18af1c6689da2e1300cfe3264d3e375a255ce864c91245dfb1dbd1b6460d1d40a7e68a0c4e6115cfe6bbfc64be63a784fb25fe2f8b8ae137e90bf7c4746ed92df15d49345a72ea7b35405ff5577d0a8130ffe63fecfe7b3093dc7bc14e48e0542847fb2afb5d9f1bcd3016b3c732e427a90257553a6b915af7543ac2fd3f8ca7e2e7b0585ed9a62b84e11a3b9525a7237af45c64d2a7e7b751f1fc3575567cea8572db193bc4438f718ffaa1c6eb8060bdeb1cf6124f601956bce9f18b22d8e5535cf6698081f6c7459a7be018be05bf67b0fb518edb194f87dfbc1)
(pk 8 30 0x2ed96e68f52e4a908f8bb3283a0dab6dfa116fb740aaf0ba646f9a9506b3e7f2174d8e69b5c2a3e638a583c6817dfdb37ebc35dffdca0147cebbc6517fd861176eabd6f429daef6dbf643fe0e8fc58575ca1483967ebea891459d709b250ae5ce63e57fb6ca31228b43ee653aaf6a8c9daef7bdfd51119159350ccee7354aa3592e275579badf4fbd727f7255c67fd638b9dfff13da633986fa7f8f83fb60fa13dfa67b36ff78255))))
(br 146
(pk 5 28 0xc2c254c1cf6e733b7c3f158be4f217fbf5c4d355b24ea4f855755e3b46bf64bbdd8edb)
(br 118
(pk 8 29 0x279a610eff73d8e3269f0f574c740a74eec8e8334660e27550de67b5c55217f984bcfe419920c2ae46aaf281215847c8333da8b813aa8bba95ee784484cf3d9d5dfc48e1c9d57d11b2e4bbfc3e089bc55af1559eef68c89dce93e125fcd45c174f3daf58ef5f739711080e2c6990d588b7b069a654e6fc47f4de47b45d066db25160aaaff559777a33b8bb2aac55da847c4232fd065707df910ed71571d3e61df)
(pk 9 27 0xe9a7aaca6a8f8761996ac3a4fee98e8453218faaccf166fd9e9aa7bbb9762fa0e7e2159b7e798b02c8f739e4aebb0652bcf579a6b3798d21c599ef4c27fca1621efc8c863f3a6a6fd3cfedb6796d8862dfee9958b554970d32a96efd882363aaa45593ec70d72b7fb61ea1f5a8d1d1535dfa0fa12fc46c5fb9112ed5ef1161f6d8048f34c233095159ec8411acc6962c270983aee76efcd307cab94027b866fb39b7e4e93e2f710768befd7430a16d732856d99dbe0d7e8ad562bb9c84db8b35dfb0ad5455ca7b6393e2f71e983b947e6fe7e77bcad02df529c7d8e4fed8b83e55028056aac75c8435d6aab85aac4eaf2a57954441f4f3bc552aab3207caa7ee2db7b7f83f166535c6246e2b930a2f7c4f15d503d58c2355c75728133b3e6771c8b9b0b2ad3c174593d345a0241959ef7e05f7e2aa60bb0e478de0d34d7ac7779fc5475aafade3210f9ae1fd98ceba9747))))))
(br 166
(br 111
(br 207
(pk 7 24 0x7f95b3df565c365a2fbeb72c25ae8cf2b8d144fa2d178cf5d49c3b65317f0a6d975a8e7812d4b88d0e4bf2b378b4c828cff66ff5d1262fa15cb468c92f0cdb3b146669b683df85739c963333d45cb7d68d5ea131797affb9e4b91c05efda722b1de939da497fd)
(pk 9 27 0x2f1f5e79ebed06810bc6bcadf5c577e80aba3b0141e55ccb73d2e0788ef4df96977cf45efaecf17e23d225f0e13348bc57910160291afb7e87dd23b25c572b1cff5d877d476d28541b7feb047eb8ac267a82317c18560adf1d8924f489aa264ba05ef6608c235ae0e4f436bec9beb908ede57d79e9ebefdfafac1dfaefac6f7d46485fadf958765759a054400c18f528b2e7f1dbf5e5f5b7d4ccf9a42ecb7341e207a71c0bb3e43bf7d17ae9790785c977b90bae1b40b501464057f073bed22342b4e5022f92e430c7f59179a64471bbdcd196912f6965a259f139a1ec73a22e751da0f1250a1ed172f96633cbc760a734c73f8decaf83db41780b7c4c11847221769c8ec9681d269484eb3489afa0575c8d691192ed390160618885a4b35aa04e7193278723b77bf74a8845c53f1d7692f80b83076a256b333ee693f7f6d01617b216a0574146fa9b4898b45ba4564729878cf0be4f05846f2a2d39418760ab308c4c1e11e1cbc2f35029b49ab3098aca7220deba69cc29a5fca651bea59ef864ccc36b))
(br 101
(pk 2 2 0x3acba47)
(br 165
(pk 6 17 0x76561e5e7613b572c8dbae8c3b7460109b9b03a43597f8d7d94ceb0a25780efc4f54fccdf9b79e3495a5c2b4d046511d3b0ecaca681311b)
(br 201
(pk 9 33 0x134cf73afa57f33bebd562d6712f7c7f33efd0a57a13cd7e5ec88ba87057e63914e4cb33c872590fd62bd6a390a3da1cc08df1b270aff42ef9968f5f22e91dbf0092d84012d25bf5021b62233c8873963ac404cb1689f73ddf10e7d16c57cf30240938fe4236274b0679e86d0665ae959c1b2899fba6fde65d40935baf5d3d3ceac67aadfa43b7e273391b509ad55e2306d767e2d2bc9eb7c46a2612f38b9a2757f3caf05c816ac52e06daaad5e6fcac2f4725cc2760d8ec562608ed627b56766734a6d25d9f6369a509a163a098924b99c4402315a1db089cba57a44abbb045571d38fb9764934a21676273f57a62e167f48a885e26258792e6de70edfae3e30ac972d13ee8563da36ad1b1eea27398ad1a3cd1d13aeccb6a118b604a23b77bf4234b90e19c04bc43b086f2b207eb1fd741f568bd1cfd13dfe9)
(pk 9 33 0x19f676530dfbcd686da84d3da72c49f63302b8beb7eb6cc232f26d1a9847d3ca1c5b270b7465f5b6d021b3f93efd31185a88b5744ff3c5e65acd1a024b84f902216784cbf11bcd8a78bc36e78ed3d1ac17a7efdf5a0dcf0d9083655f996b7089ccb299fdbf5d6dbf51a4b958fd2f350ba34df902766b7b89c179d9744c367b43da4fad0bd2e245c491df84c2ec44e5d27d9960084d229f17a35fa7fab12c2ee3e32c9957d216f35026ff48ad1cf3690d8ec037e8a249009feb53f710bbd7cda9105ec8513b77eef73cba2f3689769172f5a4ec2f24ce7809c48e3b4f9a584d3fb56288a2fd6934ad6f93f56175f5662d4ba0436c484623af18bf6fcdfadd228ae8bb66e79b42e489446466fd13acc74badfa585a8ea611dcf15f791d0bacd22012f0b51d086d2b9f82b232fcec534184ebb07e91d39d746c41979b4563b59a5fd70ac3b1b2113af)))))
(br 158
(pk 9 30 0xfa2eebdc4d3078be6d2c9a46bd5627dc319ca3ae0ba4bb1fcac4b1b4ff9e2cd75ccd31a338afc856a602b63afca6952e6575b48adfa8a673b41e62df36b6d77c5ce7334a7594c4ef2b31306f543afced275b50cd47869af6d9b6c23eacc86e6811a78e478cb542bf1e52e8160546bca38b4d5562bf2e91946985e4a60b95a1a8bdc2301e4669856a9077355edf37dcd572c98d7dc5734c090d74b3433574ee9668126a1a5c1307f3c32f7be966c608cd79e122abfae5d4084f48564b82ce7d99446942eec33292e91633df7ffc48264b897472d0d9ae3dd2e6486af6104abdcc4b86f1c8f05c8c7fae9590f54dfdb31c13480532d5ef5f495b74d187d8ca4675aeda856393fd7e4d79047a449aa1b0972ceb309347b4a7268dfc12c621c26fa215d62313c18568e6ea98216364e13a984aecbf02ef8575611ae94d74294d02df3ac0a973b)
(br 159
(pk 8 27 0x10b4579bea5d3088e847f27aef89071384292e5f079dae79a6617346bccba7b171882e7b2e92f4ba83639c3559390f6e21ee7908ecc2c694fff20669c74379898d2e217b2425d5da3515fa47df027ff220de0915a4c4d226ff79b07dc0b9e373d28d28c025d798c2c7d19d08964e4c77b199d5fa611d48b7d82a208df5e972e14fefa8af1c9773cd2d35990aea3a8d1994624ceb1f5fa8a7be0a45e7aa0bb55824bb29abfa3b2399)
(br 182
(pk 0 0 0x0)
(br 210
(pk 7 28 0x570dbea611590afabc6b3c7608e92faa674306d4c17bd356fa15d34326678d8837eef30356bf6124292d564d1ab1048acec37ee8577673cc8da66673554cab73fccb77e0578ec1097ef5435f7df96b8a2ff9a5b8dc45f453487a39098e53f25d)
(br 116
(pk 5 21 0x1a4c2fa8936fd02b3d5469d4d37f83b30b6da5dde5123de5c5be5d61c5f)
(br 171
(pk 5 19 0xedaf1fc6c6164b8b6ecd44e50d1a1070d9a2138ee663898c2a663c56d7faf5fa35f731)
(pk 9 37 0x1e65746b5556ef6d7ba44ce1307a88f63b0561e1ac35ba1cb83ba3107028b8af1c2b917d5142edb7b40d1abb40b9a3ae8d5e5f9a6d384ccf95b69ee6def0f5f1817233db7556f72fd50ad74175ae71f749566db690a442e69a05e5de4b84d4c6d865b29a62be93b272e8761da8d8734c6f2b739087bd536c5da7268af5ce4314d2b47b3aef7b99c6c7b349d934fe531ff7e8bfe115fd2f6857d51a53457bc31b497308ef046a84d5e3bdb17bbc97797b9975133aadfffb21b05564bbbde669bfdfb478cf1e5b57d1d918bc97430cbd5d2ef08c5e68c972192f02ef05d4582b37efdc86217dc767b23319fdbbfe3f7b6a6147b625db5fe571a5fc224d298ad7d52beabe6db3c3611926333df743b92c8f738defabc9b766d302ffb8562fd3aa3db696efcb34227aba24fd86542c5d1a01d21316c2beb19e248f5ebdc5e6a69f1349a415c4fb8eb86696b3dc6dcf7d51582f33077faa3d834ed05dd4719d82e8f6e86b0fbd1a73ee79d77d476bd078e30bf78da7b699aac2ab320270a074ea94ca243bc8e825ec366755b9c85825d71fd0d5bf5597e3baa1334bcd94ac2bfabf4dfe089c9349734c31a9ed0da6479690bcb8b1)))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3.result
