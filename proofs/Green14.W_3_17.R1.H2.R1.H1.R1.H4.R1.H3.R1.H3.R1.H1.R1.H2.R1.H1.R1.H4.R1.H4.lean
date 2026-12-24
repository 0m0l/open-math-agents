import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4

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

private def cellTable : Nat := 0x40023e0009f000ea3d2f41ea79e000e6799e580069c0008a001d2789e13c6f0400230efbbd00051800431dc76ceebb4791d980024c003b20004700111800129d474ceaba5000183a2e84000ace7b9c759cd3aee6400134e5b95000b1392e4400262000c70004238ae21c670ce3b84761c18002dc000ca0004d000eb37ade4000e0ddb746f9b98002c1b86dcdfb6d0005e800311b46ccdab65000748000a4003c4d7b5d0003a35ad64000d8d5b55000cf352d41b069e000ff000b534ad21a668cd8b44701a18000f40002a001fa6799d8000d99c66e0021d000f9332cc19a65e000630001f32aca19664ccfb2500048322c840017cc7b1d0006731ac640036a000a062989800734000aa000866198530ec218860cc5b05000c3800531805fe0008d0009a2fabe4002f0bdaf45f979302bc4002ce000f65d97580045c00310b9ae45d171800644002a4b7add0001680000400436002265a9698008a96859e000210000f2cab216658cb5ac50000b8000196057e002125795d8008915c56cb0ab45b1598001495855e00072559558007815454e001b0549518002c95053cb6a9c5c14d2eea61a052e001a5000dc800174004020020e519458001214450ca3a850005d282a01484fca4a7d000528003893c4ec9ea750006a800381384de001bd000fe8008440008099a644d13180071c000760005a4b92d8007a92c4ae001e64a9298000e12849c97a4c4c12526a9240015891a444d921272904001920016e4791d8005f11c46e0017b000348001fc000f48ba2c461158006811444c8ca24469118007040027c87a1d000a021a8640022200148429092168411041c8fa0d000d48001f10440e0013c40901800654001707f9fc400fd800604002e2001ed00102800768f83dc7c9ed0002c8007e0f43cc7a9e43e8f11f67840012a001823b8ed1de760fc3ae000fb000851d27440015e001ab000301ca72400154719c4398e11ce704002460016c378dd800378dc36c6f9b43a8d920a6c14a35e000990010680085400412000090001780087c001c86799d00008800038cc32c66994340c91a2644004160002a318c518e620d230c69984350c1800228c02fc6a97d000ce17a5e4001b45d975000408006c8b82de001122d8b5800374000f2001b700044162580b22bc5995c2d0ad172564002ee00197000e18000d0a829e0004300116800178a428c5294500027142500a627e001f62789d8007740037c4d934270991524c0aa25e0015f000c58005a40038849925000d71224809423c4a91c2588d1564640029600136228898003e4001804390c2208580029c00332001e9000e7102404003743f8fc2087d1063e4002e43d8f421079800344003583b8ed000a70ea3a4000d600083000ba0e2380721be001a21b86d8002a400308358d41b0690e63407819c458cd000658005586418e0018f0005a0c2304002b600077000370ba2e4003fe00219000130b22c4000460001a158550ae2a40040e00202148510a62805a13e001ef0001909a2640045025895000128000604811c2488c1384580077c000cc21884110410b6204003a2000500f83d07e1e05e0ec2f8741883980034c00326000cc0d83506e1a4002b20012e0c831066180380be0017f000f28002382c0ac16855000b00521440012e001c9000cd04a1202608e000ec0882104e104001d6001f50000e8008840000a00216068198000301805c0d82c070158007c01404c0e825000e5022084002480781c0780d800594002760018d0004e0120400a01c0580c0300503e0202e00c3280435801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x30008100000000000000000000000000000000, 0x40041249601e41800002000000000000000000000000) :=
(br 114
(br 186
(br 137
(br 154
(br 166
(pk 8 25 0x70e065e2ff8b5b1c8e3f80f579d240f65a2f15581d3dc015da8d5ea97ab6a4db231565611cf8f48f3b9fde1dfdcf27f063fe5654b553e23b31b2b35f4d07fd8fef7d46af05bd4237d83807064886999a6e2219ede38b83f8d9abe4df3dc45ef8e2070be387f7a223f5efa7e8f6d6d9993f7635088182e357f2f0dd2f0b7f49f03b9878ab5fc8e0c54d522f7c47151708d4bfa038580c3e6e1ab54556a07145b416d71d)
(pk 9 29 0x3f8bbfafb5d8026eb0c17b31445e7a7d358f55e798a8eb3d656b50a2065fd7d3534ccdb6bad6a70ed6008786b0f2ff288bea1621c5e6b7ccfa3adf61eb53d4903b4d8e178222a49afc4c7e71862eb59a3ad1c578aa8cd6eeea1fdcadb35cca9d7478350b1cd1d710040e7ae70ba3d2566c40b802b88fbd79f5b5344dd667fd4a37527ee3662237d53e5566989f5cc474383e2c9ff5caffb202bf35f48d370192579f5ce9f2fbca6a087ed80b92fb05fa68e39cd638070dbf8ccf7f52fd5e447711f56bba7c6a5f03c8b442d25e26573b2b6b84acee8fd395bfea077f1fdce5104addd52ea54b102724bafbf0b004759d4a262653fb5cdd19bc5cef44f81a75b9fd76c2634436279fe3ad76de590051c06ee6bb1ff6cca7ad3499a31ce69f7f23acd3f491583))
(br 140
(pk 8 32 0x723bb6c124acd7643b5d14c19be0f8fd1daec7133878a859c11b7a41c2110321da5662ac412525f01dc814b216038040b6d118174603c34064524859cfa87b8145e332c84645ea8f91f1b0adb4cac351c3b89613d08dce8200b0df7ca91502b69880dcbfa68e5b4fed36628f8ffae438438d9acfb8cc2611aedaf9b017042319aec96ae262079b9a402650a948fe8e176db9d86cc80e058d8bd34e4b2e708cfba085c1e008ccced2c36d4b3f235)
(br 105
(pk 8 29 0x793b97c1b8d79e2cd7989d42db6c761a61856daeead586a7dca682341059ee8f9c9b61b81fb455a6ee84e5e0bb6c45fcad3fb5446d49bb3d3ea321dc70bdac0e1703ebdedbec1bc35dcfeb6c4e1761af46aa64360753efedb1fdcac1d25dd1103703bb8ee330f20cfcf7790606f6f6d73af6227dc0e9f6d8fba7f1ebc1b208329571dc004d3c0e7b9ba0ddd6d83db4bd91d9bc11fa0bdfc8b1c7dcdb33fb088473f570fe36db2a3be7a8de4b22972988fc6db906e9afe9b7aa62575597db4517f5a99bba0377151ebdc168f9b746af3eca53f00daddd5788ac844464d2be183f61f9037e573)
(br 98
(pk 9 29 0xa32a5fc54e5e5ef85605616d09b0c235a8d424c35e83c2908cc65fd0f3aad479ed3f9cc746b7dc416bcac833f1c9381fa635fa80f6b758fea35a9c9bab2112caf9fd033f6dbc2c011e8180c24876ba7eb3c34b20f139dc7e01c1093d3a88a3937088dd6b0b82add032cdedaefb0b0043f6de2ca39070d55cc8820e681722856931508dfc16cac876ba2d32b0d3cd660f5a9e8033e598e4882c8a5a878f73fed0a9399588cfb3fa0468a44e2833fb66eefcc4e7d9461e160aa1582a7c19036550e3fbc5cf86984fd309fc1befffd3d06eeb0d3dd4611ede3dfdbcc34462e6abfacac160f967f61751bb8520908c880c9bbc38881beaa7e53ddc790622f58603e555b1e1b46436446a9a8baa41f15b96841b8a06ef6da1308d8761bf8e4d97f2297dce499baf52a7be1e078a42883f2d6698d652163bf7befe826e846d41ec308cfd3547bf7b0b19bba9f29e0cef6e6acd53190c65e83c363aae0ebf6aed13ac24f36b9c88bd44f67dc8e9faf)
(br 155
(pk 4 11 0x823895cc58e5932b0d3997c77f539)
(br 77
(pk 8 34 0x11d33f6f328a2926a83dadae6b9fc4f6decf3ea49ba1fcc82fe20a5a6afb40b01e178ed5bc5a704fb6380c16bf3e11759561703e1a471376bcc8a8a1db5efaed6aaf6b8d6ac068e7d73046c37be7baa2d3033991d640b621f75a13c1172f7e28f77e3942fb2f14523845d644da4db6fa869bf98564fbe53f2b47f7a0b06e9fb5436592fb65560c7a44f76184556bd3508dd82e22c3af3cbd7690416eb078eb473694b907e0464ffbe6a3f44fbf86cc6576ab47bbf6a8d4ee0d46af0cc2e037ff2ae390ff3c3ffa90e75c16d20f295eb2110fd88b3253ef4c64873ad867dc515a91d1e2a82c2eea4cf33ebdf3b844ee8646c01149fdf9407767288d46af27dca8f591cbe768e4b23fc741dcc733f9eb4d9fae2f87cd)
(pk 8 28 0x391f687ad07e4e864ad5f08a3f68c2660755e43bf81ffccaf29d70feb2125d9dc18fd9f7301c44bb7a0377154055eae14a7d16f38e73cf29f148abfa82af01bfbe389cbee53acb2fb1713ee63baece4f49fd72ee026b3f8309d040c8d0b5e190fae68e4fd7818ecd5f56babce1d868f617be008573e7a80b948e6b4567b9c16515dd7be7afb7f57b51b98fe8f3dd77a9ac7e1d7ea2e5d8aa3a1b220ba7d33a6088fc8acf4fa8de407e44d40f1d61aae5bc06ef34adf61e07c9)))))))
(br 127
(br 154
(pk 8 30 0x156538c41b778e80d653e7ad33ddcc6a1fdc682be330ba7d1a1355b6bdf518ac04ca05911cc0226ebe6316af0f773dbd52598010306e0babed5eab4d3ae4e1915b21545109a08dfb5da66eb36e289e068bc6a8b55876ea2ab32f89d528d6b0020583237e609f8905011722df48b9a9f166488b8db7d49f7aa3ec33d57b5d1a174fc79c59d5667baa71cc8dea1acbe2daea56626359f3935e235d7b650e8455ab3d33d62c454397b0b17fec0b353ee7c17c745cb5c705d4ec757aedb445dc17858c6c8dfcdd54a7ec76b84deaab06273a9160f81b6826cf716f1a9b786c6ac66b1782e9ffa8d6e7ce4d005fd57b693f7153c957)
(br 133
(br 146
(pk 6 24 0x1aebd8e35b8724e6c2bdf935fc4977ef26a64cc99590a448fe7d1571c7c32d7ec741dc93ef29526be7132e6cdb15583c07d32e7868598b4d4efdb57c5e4d2fa58e60ceb)
(br 158
(pk 7 20 0x1aeef3bd5c47d96008ec6f7be9ff19052d344b7285834f5fd3d5ebcef43ae57f0afc6632fea640e0647ebbd1dcfe72b9be93375aa0761a627532db4cf9a99153eabda6ee095938c5fcf6b9f44ee70a7e65937c017f46f1c466e517c9e0d9da34bd8de573e98a4da1d3f8489d1f358583)
(pk 9 33 0x11f1fc9df01973c7c0d16af77e38bc48ce1cfeaf036b018fe8055ff60721dc6160cd1ffee358303cdc7d83c1902c0c6cd42f0f946e77705f67b9b8326ee1d26ee80c6bfd51abcaf7187c1afda4630c03664dccc48d560a19abf1c779235f3ede47cee35178c7e309fb21c0b6b17ca81cea929ba26de6dfa62e1ef97b54230df185bc5f1f3ba2c2ded57f0370f8be0cd33f85c1b8183e0da9e178182c9183fcef86a93629b49874e1c26c039a0f6b37e81826eacfee1b1e3a689160dc60fb6a4aaf0d01b32b2f5f0903859d48fe385c0a3fd26dae874119be0503d484f9ac352c39f8ad1d53ec19b7e3b232c5eeaac363b9561aefabca4174b41ee74b5d8d487117e6d1468195548d62d36d3ac4b9a3555c9654e9bba6eb697d963bac5355569b69d46af995fec0f0bcdf06e59915c0dc5e990906f7c0edae33f8ae761abd00c6c0e1265b6c7c0ff29d6163ac1ba97d950658a52cea2a05abad426ddd45ae51ac04159b85ebe8d4053533868ae3b8be968f9e6d523fce8d71a03bf429e53eca9d78e63938cb148ab0d07a34ea6d0b7dedcdac769d799e124b5931d86be9c60f61aaa4b61aa92f8a4876ba6b4db5ac59a02ea3f5c6590d9fc0cc4162c8b9ae4c1)))
(br 98
(br 146
(pk 6 24 0x1c3bec714fd94eccbee743a0f2cb6aa5b20a70d9a4b65889b2194b223fe466b0aba9a35e0192932aa53f8b3ec474c0ceb)
(br 166
(pk 8 28 0x34c0bb5269b41908cc937cd9461e8b088543c2c0bbbeab1fdf4f1fb5819949a037a935df4ddeafe07a1c6bbf82b682b5cea936c8cc645471f78a668da2af5a7772b595aa7181e5f7bfdf8d59b55daa2c78fd858e1c53327f5e9aafe07b79f3364450648aef9e83e067435a11aac876de0551abdaee3058916ad6f5e70b93757aac2e068b3f819c3427264bef5198a4cac341ff63f91c326e7cc19826198c81dea9f81cf8beda039fd7a11996632fe129f8ffce0f1bae3253ace6e9f8e1eb47f064dcacad0f06f8e09dfa7eda7f6561f01e5f71b742c29f7b3c3ae26585617ab018dd0df0d08e1c747f2f6ab13b682ecd341f02bd437ec8c4d8eb29b6aa5f67dbef04173e3ee0b5f17c4f17df76d7aa8dceeea6949e217c34097f032f83d3f334b)
(pk 9 30 0x8fd581dfceeb36d4c8fbde07d2c6b0b62eea3a1b45a6eb0c266987b9ceb39c9cc34d6f5049ae0f290a42db7ecfb593d46c79c3218fda593261bf6628bb3698e56b04faa1969a3a173d7559e45ac8161e29585cf4a52dba1158aaad33192c8a8d616eb08ba7090790ed6d70ba1959b0d38d964f040f01ed62de0771a9d0c90eb36997e08142ee76de9bb0d2c816975a228379ef17d829cf4b459ac558627b0d07cd17c5107b0d7a86b31828b029f44f3d74c1ec3417f625d6a64ab135490416f51989ed35595751a704873eeee83efeb9d34cb29e6586d784dcfadbb36065dd29358c367fea54b1827abf85605718be6a9a2fcc83004ab02438d9b69ad07ec368e84c52c5958ccfb6b85d3f657869eadd4d30d0f264181e4ead03dd47e3d47e0f3cc1661af51b45a9d5e9a4b9f)))
(br 91
(br 210
(pk 9 25 0x229a1f6788b5466214b3a9eec37f439e108dfd51cc964d13503cc4455e33329adefbfaa7619642f247dc0d242e0f618b78526afe8589c22bb5192ccb228542f94048380ee63512b1fa93ca457e1defb0d85fc03154916f5783bfa354dc0acf0fd5c7dc0ddd7f46665b0c6a1f89db4b2679f873073587efeedbcb2c20b58af7d3f618025757b7d3e0308c32e095ca454db84657760649c22b5858bb6a33aa6d4ff6f33ccb6527e223be6dffd0895ed44527edf6ad78f739882df3dd5f0c9f16b660c838cf2bc10a42dfd1088a58f75902c2345f2bb816a35795f8c08f0d868cbe5198ae0e15e4eae82d608e1904603b2c191cc19c9832feefe5482365b130d7178ce31df344cb13cfc072bc91ac570f0b4f9c66f8736fe199d2564415971b28be0cd7d5d34448206ed10a7d2c93603834553f1964b3ef15dd7197f4015da7d5e59131f)
(br 196
(pk 7 23 0x1d6c30593f2a77018799ecb6de4b20af953b9ba1372bcb55665b0a7e128d2facc1e758e6fe42196bf869320b7b9062c3e617053ed361a6a2f81c6a6fa3501618ab0b8d3f6d6ca2ea46b02c464b3f8be6612676112e7e67dd8d586827c609063ef04f757)
(br 203
(pk 9 31 0x1628a41897dfa4888fd7f41c4b7701e2daa059ddbed3518df3fa0fef8cefe32d869a8a823474173f1a637b79aab20a4173703b0dc223e960fb4c6a5914e180c5435bbe31331f30d293306c06df035a5699062a0e14ea8ef62837b7952ce07c1786ca645ac8b20b2ba4e9888b23533bf9868896708ae0efc7f8c29330af868fb370d9520bbe6ae658fbf46594e0926347f7319f070d4614858ffb7b4c33b7d65aa23e0e541529c247f8f68429893868cb09b2ba6416cfaf0befe8b3e986838aa080c2f958e6b12ca9571097c79bfa1d23e37e99062cbbe6a1203f28e67f060bc912c820dd43572f18ea071a68b0c2c202ee2334c1d86965162108c92d6bc663784865abb385707092a3b9be6a7f728278c074d0605c68798303a2c6a5901ea40b17718e794d8671e9916546f5fdf0e68884af845f61a10c932cb243a973f2092c67124145832b8545c414bcf3f80d649a25afb4c6b994fc4b6582359196fb1f15c07c34d4d3e338c1605aec1f940da5cf84dc5a0386f03bb99c0c24420eedfbb9f80ec33501f28af16a300dbefe06c1fdf1debc1ab7f6f1beb247d464de5e308ad7096f)
(pk 8 22 0x1a3b2efd710342ebef9b6a7c1f196787a919786e8c905b63423eaf527709b2a4a8abcca1d38c82e0e658b7842220f2cbbad1770a70c3be3541cde03da8f7c8e1329a1d6aaa29f4b0a1077f1cefe8f285bc5f2a8b75cd00e4d5703fdfc13f884eb311fdcd520f4c8323e1df52b6aa7ee753ddef947cbc61043d66cb156988eabb692b1bc599f72818cb4fbfb6f3ac24ea6b924740c4bcdb8da6cfa6535df5706ea29f6dc026d7e3a455e796b5984a82930f9f864c81b0abd865bc0f8745fdbc2d3f))))
(br 77
(pk 8 24 0xee6de2b9df449734d165811e892b2a2f711737df14ef12af41ffdf25cd6a82cf711903e712495c96d923fb4fed5116171d484387d8653cf98a496443a64d4105a2c3c1b7523e7a61b6d4987e22a38fa87307758b567d782c55861df8fb8aa5675bdf339ee21cac65ac27f1c4598b0828b33c7d5d9f76008a79bdc3807ab3abd41e759cc97ca6181e56c511f39884519a7f61a9299079d5ea4505834fc1c5dfb991f3d0af7e170aa2ab81ceb15ea453b5c109546d53868eb32d86cfc570b06a3f0f33d64574b20a64f5a90792c077f063ff29320667e9b1c2e8d559d60f4fc96c3152102dea9f8b27)
(pk 8 26 0xefdfd345b7a3afe9646676f7c0dc4addcd510d1a9ce6fe884fad12ca8c1b8ccedb277118f78cd16ae11dcefde88c80f9a9973e36ab964ee1390c59fc2a2139842bfca1eaf81d3e59728315c3c7715dc6c27bfaa3bbd15e7cd12a758ef86073515c3c59223bff4cf733f8c795161ddcc8439b0d82991110b8cfe5f72832de1081b773ad846f3d3a106596b9ba0b94a0214b1823313cfe22964746b83f8abc6f2c836e1c70e2a80ecb12b58a69f184ac77cf112bd51e88c9dfbac7595e6465879052c61a0e5f0603f28afe3f51e1f0e3e0ba7cd6e503078de593fc9))))))
(br 152
(br 154
(br 172
(pk 5 17 0xb30dc05cba17dacaedb46f71802db2b9eb4d994faa7)
(br 90
(pk 8 25 0x114357abec0e339b8ec013dda5ce8f85dc6b36b81851d3b0c513f88beae42e21d7275b642e546f01805ae11aa2a90f0fe43f93835f2cc876bf3c05343eee36bae27b8df5edbf6c06036135c2fe257e5dd1bc2b3f1dcff5e3ee6f8d9e7bcf23528b91cf39efbbd4fb64dea2348353eb846c3099ea7870301bf86faf046eb3e70c80d2d22daa882fbb080d5147def8958a31d438760375d386ffee55504fec2f5198d09a9e41ba9fec13c1ebcd29e8dc6e61d65f808df1b3875ab6d16a6aa43c08c9fbb9ebe5b6f347da4076e23795e00b6f6f26ef734a9f162f)
(br 164
(pk 5 17 0x1b20dea2a145cc0472ae03b36b8a2f56a7997cee826e8a87b68afc71d9b8190045eaf)
(br 94
(pk 4 9 0x36ccc0e8fa1467fba085c48fd5c6379f7)
(br 200
(pk 9 31 0xf30723d74321589d5a0c07f16113d1aa935dd6f7d56a36d719ea0e9b6553f69b9a02b30b83c3b1f75d83748cbecf769d3848c6f486ff4f03b0a8c49b8e9988d8ef7856cc7ba8d760c995ed94edbd71dce63e8ed840ea3199eed76dcdd67aa796bb0c0eacdb645fee6bacc02369e5adf7d6a8edae6ea2d19a8c0db74760c3c7be3b3eb4dcc1e808fbc75ae077da1dc879b98b2191cde62721dc615acf3621c1fce0787dd870d17dd3f13dbba0f8dd46cc067fd706dcb54ac7bb98f44f375c6736bb641ef7d863fc7cf71fdab4e08e7eef0378b1e1ce6d6f7706eec9b84a73bed1e1cf337b58e96a11a2c7a36dad56b9cc026b7ed8e43b067f0de06ee68ffd4605f4ea9661f26f160747a72010ccfd0cd231cc36d6f07f6f6f1cb4deae76108d46698e2ffa3ef53da8a691df21685e9e4de2c8bb7e390085c91b6c0eff70fb8dbbd563eee5e9e00a3a5ab7c1bdae30e46db43df6c28757)
(pk 8 30 0xcadcc7dceb734fd0caa2daf213688a2568341e3d1446f808aacc2b5254a022af3ea3e69aae2e39c682e3fd660f3ee2faac744f3701d06403734dd9ecc3b9cf34d0785617404cc7582e0c6c064d3c8bbed56d35759b5db54e61de28d41739e680a2d9435cd5de37ef31d77e53c1f5d81d1bd77c548ed55512b5551abc40e8aaa2e307bd66b4c2b0ba2df5b6538cdb6650adc6b321c2e01))))))
(br 134
(pk 9 29 0xcac772f9bef9231fad53dc0ca7f233616d0abdf4cb69cbce96566a932df688aa7ef7c5bd5aeeae657f6aa89c57a39b8e5c7ea29e10f056fc6c1f4981d69742008cc521f652f51fa008cdcfba0f179970d026c9f978ef8ed3802da2703a378b7aada78fb80cdd1ebdfcd7dbbcd773404566e2723ed2a97d9f74985cee6559bc8bf0d3edeaf31346d86d3bf839bbf0d55a2b5d4e29eccbc6f07923064b31e6f57790ee34fc54ef3d4b7b6b5dc936ac9b32fb59e1a170e42b3566173cc53f6734c86f6f1ab86ff71bc1fb625f0fef8deee89d56fb1ab48f52dfb6fc39dc1eb35905cd134bfb6cef70e6dd4ac9b659d73a1e726c134af9af8685630d6ea646f2caac4ea90f05fd49bc6cb0fefee61a87719dfb64e2bbee1706f6f498ae010d3ab34fecb29ca4b213db0d39bb8de21bea0f4771cf504dc9)
(br 158
(br 105
(pk 8 25 0x37461bb4a5a611986944f586a9043aba589f9c72b2e3104ae27aade5ba0ceb16596cf786abc1f1fad56d8e2f231907d4edbde20bc830642918c8348c6320089cdbaf9b8a8f497fdcc73bc18a8fee1c6fd5157ede03e33c8a5aa2bdd2bdd679c30b785429b0defc7422bad6668ee07d06d40eb8c0c7d7a009fcb2d3fb829a06aac4f32ceb6792aaa53f793957bbac377b9d1f1d7b4db288869fa56f186b3af321efb0c0adb919e4c643e3fc74e1d2ccb4c9c9f5a62b)
(br 91
(pk 8 35 0x1e4aa3ae2a7eef136e847e8371bcb332a56c308d3f7be77265be8da76d0fd7599cfe3af08df29d1754453aea4c3ae7be6ef193f4d06375b282a971b4c9bf6c349a6eaaddf9343ed30615af8773d37c6ccff6f06038eabd46f7c54fe4fe9ccef24fd6556158fb5fda3be172345b6b20fb0d149eb2c793bd3926dc818fe074fd7c0668c11c1616d01f185bc0cad09b6d14aae3aad0ab8d70701f063df77fb3d7423eccdfc8394c07e26c77f04a57cf7db30e9050e898feab53d8522f9c75af16b8158eee8ce69febc3ff0ca3a91f6aa914d9efd7dd63b857d9ad808771b705d0d6a3a8b586aaafcfcd9274b)
(pk 8 26 0x1dc7f06cc8fc95e52be37a1d3ad847a7696351c9fde4ee9362f88c1b8ec4e0c067f2c9fa319d56b87611d38b254632a707c07424d56d7719df7bfe4bbaf018bedb4b13838ee3b0292dae439517bfb7d09a2f5a31e52ed4d12efcf743ba5967ec4b7f1ddefe103b6ca59174db6e7f617cce4fa2a2b29c0cfb82a3038a94efedbd85dfbd2de1aabdb51f3ee3da308c55856bc623fb6efd3f76c8aabdeab57d9dc23198a4bec207519f6f5aec7c316a8a1cd3b6f3b95df6c340ea9276b8f5560c06be18667ab229baa920edd9034fdaea73d3f8fec353b5f0d4b719b785237e1a51b54362b3ad7db4787ea32008f7d14ff18c830ff70e962f8c3a2cdcfa14b901a3e7e8ebc223e0de4fa99b1411bc9a8ffae1af18a86a57f9a71fd64dab5c39adf)))
(br 166
(br 160
(br 175
(pk 7 20 0x1ebff06fab32347cff8e3b69387347fe3faacb7d7dc45ee73876d3d16f4dd466f8f1dfa0513b1fd51d04d85fc98ff63741868d7a1d8f046db3d0eb684839ba3fe91adff7de22e880ef7f8c1e41778333db7e46df93befc3b85ef6bd1f3d4f7f23f2519efd8f7fe3d131eb6dc388661d63c10d1f2be0cfb0b7d44ec0f81856f7c0fffc1ef3a58c926d22f5c5461b29)
(pk 9 30 0x66c9f5aca68741ba8ce9e6bd45e46ba1f69a6c0a06cdd5a0215877b210f059589f8e7fc1baf6bb1d663b2a76d91aed6a1198756773a8cd3987df80ffff930c61fff493c28cfca7da54ec8f64d986ffce618bceea7015fdb417bee77f269a35daac9cd756899b587e21fea44bec8a7a6e8e20f004e1d7751199adfe40d54da3e9324c013ed9e57d6b6c6f1a124cff1eefbeea2da8a3fde1bf5b52ca637c1926d92de2915e7fd93eeb7232b437bfa4f48872460d835dabc6f65309aa50169b4330470eab519780a75116f8e9b23ee55d782b8b5b4251e7b6d763799196f056375124680991e3801933bf37c6858efe5593d877ab8e9df0ca0f8880bbdf6eff65d0a085ef516852dd203522794217bf82fa9272b43ca9da77e270aafbd28642caf0bfc80d8effcebe12378891d69fcad63b9c27a37dc4f68eaf9877fc79612f08dbaabf5))
(br 60
(pk 7 23 0x72dd1bf173870df86e9bf6b81b93e6b697f4c06170bd5bdc5d120a29349a0c1ea79935f360b1781b3dbeec23d70e17e8871ef5d9bf5a2545f387efc065fb89ecdfad1343734f549afb8026f9c7765bc6503dbad3a91c82e8b3f995d0cdf51c38cda219f7cfc70e0906538185e6b4b08f0f769ff963cdc52ab)
(br 56
(pk 4 8 0x1dcd47a5fb781dde6f802bb)
(br 98
(pk 5 19 0xdbcfefbadf81d9e350046663253bba0b7be3be118fd3bb55b5163b8d4a79fc6795801b541)
(pk 9 29 0x6654d7953b637eec1f5a8dfdf0e03075ea378a428c9a5524f66daa35366f873485e9f4c19d445211aec6f6a85c050daa5349d175621e4c54643327f959bfa49df276a83e3f8f49ddc7af76d8a48088c72333f85d011483e07768443d58e33a42355aa43c761be2c1abc13f7a8c23459fdaa6fb4cd31c89c1a6a2c1f548a5aaab3781d498fbedabe9c3df4cfd22d21d1607452a893d887d71df51b310ea881bd56fd5fa9300452d3459a7a47b787fdae0ab356fc9c274c8aa8cbec2da29d28ba8987208781fa6930649b8727f4380776f4d794157eaa55692359910eb50b7882557ae0d2636d6a0fb2b2e2016463b6967edeeed3aec9a3510eff89de41bd4e4eff15df36ff98353df6f074064a8df695464cdbc2cbbafd348175c632efc17374100c839900a0cc948ca77f72676fb31b7ed9b666823dc7f2d4a4dbf6ee2d741029fdf550e21cfd22eecb880207526da69d7064439b7806df9275fa6cb54254f661eb69fccdb737c7fb0554666d37f726b1de8cfc74fdb6ef07c6b4e1ab0e2f832121eff76d879eb5e0b18eaffee61e0a4f1904263571835247fdc141619ddf1a10162d7a794f5bf1a7cdcb3afd0cc18679b09b)))))
(pk 9 35 0x1b6eb54bc42bc9c24fef137ca95f49b6ac98704d8a496405a52c6d7653cf357b68aacd1612afdd94df31ab6e0314a02efdb4545129ed73fb0c2de6a032fe90a62c7871337ad08743d539b458d5b6ac2c0a68084b280c52af2bf68668eb2583214aac07a50ee1ac70dd1ffb69378b29995dd0946afa1921c43e7b9d5621c2d2c1879add6d54b651a86566cdc3a0a5ce8651ac736ec749b2b097755643afa581959995c398696f19e520b6f817c3db7ad4d3752cef058917f6dce075760cc7808beb23513c5a18cbbf22b6a1905a595b5e0f1573a34294343755e962eca6a926ec376e064eb59be62766cb2352f06c5e299909be3a7ebb4327aa73dfbf789b66d560658696adb0945897d0b3c0d7c546a07533f6d33926b6aa5c60f18f0eb74df55847eb7bceed25687cb5ab09c3729e2f0328b42df64d1ba1e36fedae378ff1a16530530966d014b30e1ac3207fcc8e85948591671c0d9bb9de23d1771bef4cd312c5d66a9405f31c7370d650e1d52b2ad4d55995f607f0d9965816f0b05348cbfb995b21757a2d9b9c88eeacd34a682dbafb3eeacc35538efa5786d86c9)))))
(br 117
(br 192
(br 75
(pk 8 25 0x7a1e697f51642d761212e42c3412ba4d76e62ccd2387e359ee446f2fc760cdcd25667a0b0ceb4df32ad42e28a082e8ec34d1bca421753dfd50d642825739accfb8191127eeef594744bdda4c595dea9fd795f8b27608f7948523f049e55e6bbb8c336445216ef22127f31914d844cd9ec6f7f5b7a8dc6ae08bea4b91628223ea853e4b23bc88fce3cf12e27211ac435e19b12475f6ae443f1bd9e21417a6a885c6af752f)
(br 53
(pk 8 24 0xfe90996a2c7613091791c737f5a9eb5c95465b870d43e6531cd7fb573ecb2211f897171aca7f1865a1ddcb9988ae0c996a88e1e9592aa491c762be90d432d594b8ae35323ef2550b0cf1c731d07c8904bbd968842722bf9b2dda10ba8ee37a2cd46576257aa61bac1fcdc776f897171cc97a885fc667f50cce619917a9e6112f3d05948f42fed0909a48a4f44e09471659b0b1ce3b23226b1a9167f3d7aa5c72ea82bf)
(br 185
(pk 8 30 0x10866f2fe13027b7f7a95932772882777471fc886fc2e227afb3efbf02884fa238455d9efb71fa897623d0b7f72f0425e523fefeef3a91f496673109de45d602c457359b5c66afdbc53860a4667a3422735bcb58614915725ceb9a0662eae7336f211b7abff45ebdb8c218e9f4443e04aca59472975aa691cfa32c8afc07c49bce381537177a9ad5ce61a9df97e6b2f579ff5903ac715f0cf311e2cca441308a3b0ca447e31d4841103faaae92af1bee60b1e1fd4f5ffbff89b03e61cdc4ed708fdb1ceb2c8ee1abd731a7f967885ea29311f97b0dc6fdff57795689cbf359abf623d9b8ccb2c87e8d3acc525ea0b1eb98e7c64513384e4232c973be6a2c42fe67bbc438633bab87)
(pk 8 27 0x1ac24f71db4b236199ee64ba6a08e60bd708ab8443e4d46f183fb328cb2427797ed7de9a99276922bb1bc7e823dfc60491591d75e13d185cea6711a4faa3d2caec2e0be1895bdc1e892b9385daafe25cbf3b3fa3fd985fc844765fa6bc95fd49ada12c329248f5cc841257619e9fdb735bbce505eb17e9e6905f91dac47e91c23b20b49188b899fb75412b92e113d7951cd0c7d369bb4ededb81cf334909f7de312f15e3a475f42782c76d2c75fff4feb6f273fa1391238de7275286cc1791092b9cc77c6112fa692e756b8842f2913d66d635c2c8eeb0889c8a08949eafdc7ea3f7))))
(br 177
(br 125
(pk 5 14 0x2b8ccb205daa0a8c54e7de06e6f5dbd476256e5)
(br 165
(pk 7 15 0x18e96109785eb25712e684e2e67ba9342f4b493d39bf8ee27e50bc2b5542e734905a6912d5881722b0d2cb96682f0443160b84e17199a9cb9582e3365235ac212f3995c452e178ea4442241ac592e82f2bf)
(br 102
(pk 7 23 0xe612d12656644d6b51bd8613414d490bdff5705fb749351cafd0b27eefc27bb8f0f86379e837ebf440e2f06e44d2a13ef8a9625888b9b496b14242e335a8e20723aec6f1dbc9ee7ace1104bd23956f0eea779ca2c435a085dcc5e516731bc16170852c9aef4709ea847220b1d448262d7e11e5)
(br 75
(pk 9 39 0x84f2e60591d2e9905eb59b7bed51c4fefe81d1a0dd3f3d31114d6795d2c21737cc57b315dc8029330dbb554970bde5646ecc8979257859043f2ba190b896445705d983f29b25ce40143844ce2bbf9ee924baeccfeca3793dcec770591c9ae68be502c8e80afc8d3ca6ef98840e10b12cb94bf557ecb8cd02a64e47ae69247121c97bbf6d56a497e0b1ca5c7609e51523ba892212587e17499bea56cf1bddc4b2f08afc7f330bebc8b25f9405d549cd51fcbc9fa644acdd7be2d19776185ef0e3bf28eae51212c8afccf0e3def43f1dbef521bc6606abc228e25d88ecb22cf90974eff285e25869cc25d1e34f23f3be659e45909ca3d15cefc84bdf76787dfbd9f9591a7f22888bc9c39bef34ab728ed347113a9588dd977663eebf4b15e486f0919acdca2aeb51)
(pk 8 25 0x178f363eaa2dff491d81c88cdcafbbfbb0d2b6023bf4aad35e5cc4b237ef6f0fd9e30d2bdc516cf7f505b79943f1500566f9a1cb3258b3221f812fbb9fda696622870fb91f9a493d8fbb0d170e657fb61a6a2bab63a6c82ff697194fbc4b128b1aafc731cf3cf29702e2c2e1f88e441733bd248bc481692c3ad0bf4b75758af19a3a7dd552fd2cea73697cc5e1207526feb946635fb2fcf417673cb1569b2dae4af7536c92388e9712c4ee54746a9931569cc972fdd61f194a81f8b21)))))
(br 172
(pk 8 23 0x1f6ca6b558fb5e1f90aec17559117e7556abdeb3c1092bef022fe54eb1d8a58675723bc8845e845fd16c35016787eaf2ca39caf23a804d63fafeccef3951e958bf1481532aa9ad86ab5b42e5972a2de748979a1fdde446a7aacbbaaf6d61acb1bc459ee59405763535bbd7ea337556f2a56af4d38acb1209e302992e8b4fa29164d65f8a4c4fb8def2cf6df66fb0b22c8e0b3f85c246a4b9eb8d5f04fb0fdc63557)
(br 187
(br 75
(pk 8 22 0x223dd6a2442c32282ffa5a37ef7661898dfbc59df523784564afa300e96bf96630fd4eb4b4c4ae9aa9f20de0fca9f8dfb9d99e3df21085644bcf4b422dd2b84877e5deb153f77186427732b4ba68ecbf099515745848ee07618ec89e5ba458668b4709e56322c8b2e679e545bfa11dcc88479f81d6798cabc2c473efb2113369721daa9f735bec66870863a39935dc4b0d05eee290fd5c9a79577284a08852c2258a82cfaf0972baa295e47e3)
(br 53
(pk 8 23 0x1a51d52c37fc889c974fd46fe9a46fdd1ddcd233108d5642637ee220f81c6670e25f0cec6fdc8e11c32f12cde08476efca04dbf712728bce5d2f5618af6a6903bbc66fb22c64110b1d8a5ff4115e2c975bf678447145802d2f7c76c642fe505244d58608b925d32273aaa49647211c998eb25cde17889dc6632d594500233397fd04765933a8c1baec6f0961a3525b94ebd71ae724b8de70e3897bfa6f914bf03fdec33b9f7a44ba97f11ceb4109e3)
(pk 9 27 0x1f5b71a9cc5fe9f6a13e2caf799f6fe239c98908ef61b6e73e9e7f54534c488d2446f3b0cf4b0fbb845fa7b0d638849de4eeffab5e262127541a90bcee2590a692fea2d7d3c572f7fd041bf18bb11c3754b0d01aee2f0fc4270e4e37f288e9a125223ad2446be57f487258e4c48b344587d370d0fcc739c11964d731303f8614858528e23ba9565fd493557ea2b8895e8e8b114eb723196b92c2c4dd14cb4758bf4725a5a179084421739908e424bf535c8b5263e1a4e239d699b315c247b8d6bf8c4fc3e990d7ec256eb0bc4b0d52c34ea0fc96aee36b846693c7ee15c88a484b2e52ba8def8c32d192f3974842f371958a28ddc8e769695e3dfbc44eaff8344f874685ef7129f8efe4ef19a7ea3417925aa5ea71084e6f52bb0c8e3f049bc126fdde6d4ef7f1eafef28b5dacc2fb5117fc477708a2ced8c8c504ae9ab5697f5554773c25f79ca6444af45a391735ff269d917461d8904f2946ef7fd7084965727e442970e2cf91dc7e387ff8c59f161bc32d8b877f1ce18af4b2ba38e6aa95d1d114dcd6593cd2e4c9c92c442f125fab5ff45bac8b6961a73568e2e3237e1fbfe3b790941a92bcaeea8bdd)))
(br 175
(pk 0 0 0x0)
(br 202
(pk 8 29 0x544c395c9b870ebf0b3ad4b0db7802ad63964789b5754555099d4168bfb2a73de586823f6a9459081fab03e9fa02973ed76ee95d869f6474bf2b1bc57333eee4659c62f0b8deefdb2ae750992e77404fa472a202ee7f55c2eae0f9e6d57f7032e37f4fa0b2cbecbf0cf0d2f0bc023b08f2b3c57f223aa5320b1bd86b945109b3de50109622397efb40487441e82dc9deae5fe8a3a37aaa135455202c6fc89655732c3442d60474bb2b2237a4dc97e1367bfe8b094cbac23ab8f362963b87dcbc4efee55ddab965ca5f9d67d825a9cb0db7b1cea379e6c35044595178ae45dd9ef27584816960925909dd08e9199cb6f61a6b6782d89320b5f81661aae4b4167a382794a41fcbf45511db498e8e65b0d3a9e659728aeee2910bc9d6623f)
(pk 8 23 0x5faaf64222622b74cf4b1d854feef3bf6584c3f45aab374bcf5ad6183f270f4578e2fed72f52b2fc5242bb45bbf0d2b5cc1563a497043ea4baa4cb25bab7c974746f6a9644bf28ecf712e6ac345787e752125c6a5e13c15d83b4bc585e165ed8897093abd42591213dd16672c8d5057e774d7a9459dc4fa40b3a9cc965245a0e7a381e8909fdb5c55c65fc17fc42c345ab44eeb028edec71397eaa9b2eb4b848eb778a9cd5e676aaedf616364e70e84722d955b1c6f5da0200a5e3a059488f86873220b10b58e6753452e3b69590484fcb04fb058b986988abe672949cd96111a8449ce66b25d5aab19c1c1756b0d2fcd6547b9eb14770668e9735908ee13a38a4efd46b153febb9)))))))
(br 172
(br 102
(br 166
(pk 3 4 0x16df177d88b0d)
(br 190
(pk 4 7 0x7d754d69b0d98c3fa7)
(br 164
(pk 5 17 0x23abf17f669f86d16b6f692f7caf2558303b3c2ead7d8deaf)
(br 50
(pk 6 24 0x2bcedde09b578cf3d8de70e2fc1d17fdfb0cce7bbc9de71559eb9e9a67bd231916afd86cf3dcca7a8e1f90865f561b1d32d01)
(pk 9 33 0x77f16cdbd535562cda4c60eef0ac6a3aed77586ef039ee1197da53532c38b51bfb8d436eebb87d5ffbe19c1c07637be353bbbc2bad08de422ac23b454cdb6aed4e9aab6dbb86c6a59cc843ef856bf17e937be3798acdb777436e87fba7c38fbe55e59c106a42116d62f9a9db77927c38459bfb3699b2753e9098c66356dafcf9c747ddba2feac7d9b7b0bf4d72b4856fa6dc10bac6a697e1a12fdf47d6dcdd78b0d4e5f55a697f16f316896aac199501c3411a257eab2131b6d05b5863ed9b90254fde0bf77969ba4223485d4be2786ce4257462af2db5fb49f7047969c8d46f7790b946fd52d2c618d6642ef69c341a1092d31e7809bb37a8fc3b9ec5bcbba1361847bc366361a3b8fd9636c898c690647dc6aa7bd3f1d97c7137d32051e2edd7e1b753745fd68361fb89e2477bab4bcbdf5da673c69a96c9ee673d2a1f8bbe1bf418b4ceeacda021f9ba45aff0d4d55878e43284de2a90f8efde9c91a1dbdf8bcf63a955f856cd8642d33e7040c17eea4212f7e9cdd6787eaf471942fba89e8d34950256eafb89eef770d996117215bcb946abf17f350c8bfdb0ee435a29c95fd8dd1fa08bf13d8c5fff751abc6f17)))))
(pk 9 31 0x975f92e636909b4cd9722e3af7a6b0cfe7a39a71a96624dbcf5d8d837c61ea2ed31b65809b3ba9c09b75591f882f503a351b3eefa25db6b33d0936f94cb008aaaa2d3b33e859b7ec68acd783567acfed5c0d8cb3ad98fd0e8151697efb15feb070d2a416278a9cb4cc39965702306b6f6dfdb36378fa0112f5e1f43f86901590f126ae82d632807777930edac33dd57eabdb9516ef1a846c34d3df6720a97dea13756c8bf6518dbe00b0cef31ed79558dfbcd267491ae5ac6f06f075eafa3bdd534e3db5e0d87956fe1dc0e36d2f2c308cf4fe798feb2723507b36af1bdf6973366cb8acaa56ef690deea63171a5ca18c6ddc231bcfaeaab793fb0df7661f9080c3d6183eca42db07bc9c8b25faec6f6dfabeccb07a0ca5c54bf9eafc8d12389646883b2c59751018d0f1fc5cefe3226925ebc22065c7edc667bd345a7db6f05572bf0d0350695f8699463a96d217a9fcaedbb5844ea3f33))
(br 177
(br 92
(br 158
(pk 9 34 0x57b1a5853569aad6c9c9fdca2a052f64406a2891ac8c36f6bbe8666e54de38d4c74391ba62a7bc42454ddd0af630d5725964570ad5163f7e03ed238c64b0e764971a25d6edcd71691aa119bc35a615f3814e6934447e5edb79e038d6574896473fa695fa4eb6793f684d6da6215ba1f2b5544fb95d760dc6977a58381a8d3a8c3ef6716a8d4b14bdcda76798f8d5aa5918f4c8de518c1976457bedae2885c8880dcce57a2a3e96efcead33938a0c45e9359e5422794b392c844d41fb8313d35a5fc36e0da6fe3ffb0fecf69667a95f95d976e5aa25ed91690826bcd6591536f9437d2c896ac3496159ad1461afb21fbc457b1091cb39b2d4f296d523b6f07efe591572884d6afd2112ad2cd6c4722b427f60c43f31ac21fbd30b39e06e70accf4b36d0e3674dac25f3e1a1adcaa634e72341ea8d7ca03034a58c26cd11e6fed97926e0e8a66cf14362a2b8b243a6e50adce97)
(br 166
(br 154
(pk 6 20 0x1ad7b1107536277f4548a0897eafcdf654649bd44a34df8c2fd35df0d9c61b13cef2a71ea856bbe7dd6846e7dbc6a0f)
(br 230
(pk 8 27 0x21c2f714878e9fdf1cd30f18f8c366df168e3c76b1f69a0c1e1fb8c9a14ccd9795b517a92dc344b50cb1cbda8436e30aa439c66fcc341a45196b52c31abf0d285aa1fbbf0983c448ab366d0c9acd3f990ed237e13615171a77c0debbcc7868affee7e8fe36f56abfa226b0b8ffffb87e91986abda5fd6aacc45f702a19c718e22d444f0aaadb8a198b438df754652c5e3feafc7178ff71ede357cda6132736f6881be9845fd52d97908891ff0ce3c3423ea541309ec60312f2c76d618fd99)
(pk 8 22 0x1ce99544dbc918cedaf15c5ff13bbfe31a134833f61b10ee36d8fc033f8edb6af3956a281489f33fe6a954cb642bfb69d99e254dd9ab4248c0aa881ae37386c87bd9a61e0fcda10d977fcd44fe07548edea4e3f89e15ab5df94207fb3fb8fc187103913fe1fcd33c032769ff8aa4c0e1fb55be09ff6ff8785087acc3f4dd3146f445b611b698c27af10e9191c2a287d6f6f876d0ab2d54dabf516b4ffe7dc470dd983f8c2721c50e9be6b30fdaf1c54d8d92306fa32ca603faa19598a5f63421ade0efbb8ae367a1993613819137715465ea15aa6db4206b9d9e2959ec9c521cfeaf4d7d93cfb01a1eb2d3d74d916d7eb6f4b36842f377e61b6dab43f63966d71d072a3b8b44fe509f65086ecd5e0307ffc061be3c715746552f504d829ab42f11792f0d)))
(pk 8 34 0x7a01bf9c396586758a5ce09a5608bdea93ee14aa58d575e64661f3a4db6917ca69de44847dd8675e3a58463aa88d410cd79f504273f94b51a68deda0f0281848d4cb5a9fcbc1f0e3d5fc8a3817fa89c877f6dacc7e0fce746ab40b5e476ab681b6d6a7f03ba412ea08596fb72113f92d46f2d22b7b19d4eb7a91d88fec4255ac71385643aa29f9ee3b220f8a40d918140ead53576758d58691dea75795f9b2139afd5869a547ae1bff0186d9b13cbf545b22731110ac236a3fed4d05dd60fb0dea00abdf60f1091ad6a323a1b3cfc8fe54ea2d4888a6a214ddb55ec372970889c6f45a6508cdd6dd8e0510acc870b84d3757a6b0c1e12e45869bb3ce51c11dacb084a472242163196ea1fe984e6b59b69967f99)))
(br 140
(pk 5 17 0x3d03a45660f0d856134d1b5978682123ea79e502dca8e6b6d92cc635)
(br 98
(pk 8 27 0xee24f4d377e7b856f7de423f50b8f44c009961e9a3d1bceeae1dc8769dfcac31e95b1d15dad5675a715c57a7b53ba03120f91032fec85ea6b120f40c4bbbf69b84645cad2131bc65ed621bb8695d1c72e755af766a7775551ab4c874d3291d9b7f7f998a6e0f0b884f372b1877ab0b0bbed961ab8b3fc5a66ee2a340f2b79ba1581c5cf3ce2782ccad5c1b5558698d3f093d45aa7b53586f62229615fec36da37a6ab428e91ccb7a80d2d463bbdc4bf22cd8db48e65e912c3d86a6edb85cf3728e5d4c76f)
(br 210
(pk 9 32 0x231cc21c34ae0734796fe19369c82177a62db0560926ae5a81d9ee603eea64074e6decadae5368aa359e43de019e95c7dcce936da9b83b97bc1ef50fdc486ab977e0f3584ccb6d26447de671dbd5d47ad50b010d7efd1113d8a8b99895f1a96923ee873ee96b04ae228703927c55547982f5edbcd1208bf93969df26d51d80cf0e0e25a179a0ba85c57dc773d30daf6daed515556b4661aac1e1653f2a595ac32d59cee9f95af5ff2792646b9a091645ff038e6824b790653edc82cb01ca88a0e857774d3aa9c2e4bd522f94066cb98588748ef56b989eaa9bba2d3285b746a4d073c54c5326798b6d162a21790681d01a6a3bf3c422ae4d3461d891cea896cb36e1e5d9a7bf944572ed1a62b8eefd069c11c7c25f426e8d45c2a07ff6301885ca7a6b53bd424e63f)
(br 189
(pk 7 20 0x555cc4212633aa69ca64cb2bacefa5fa6fd06fc0b06e8acef884c4a8c696a2e27b3d2f685be1c73b7150855101aa8a359b22b987edb98e1a1d199a09bc34ae6a3990ed63c8ab65346fdff469c9d40e8e755da1c7)
(pk 9 36 0x4d7a9cbe62ae70bb6b0c7347694582ecb04dd4167717bb35715deb4e0b87885ca3187343856c35555398de4f372a8c7aea06d6942e2a6bc4c34ca4d508b839b1bbf59aaaa73bdef9c7a4296dbd5e084eb8691db5ea57728dda70780ea5606a5843b798ead1c91da69bb6e9a996d15d2798ea9a4b5a69bb569595a6a03f2a9c1fbe1c2a4969937edb9233cd66e57a783b7c3b035a5b73a83c6a8a6eea65e2d51572a9e0857c3496f512da9698ddb36ab954e0f4dee24571468b6e0e13f9dcabb1bdb60df7a9c8ae29c44b348383c8ebd9d5ea25abb94210746a9ad371426c9a77d68ff1a8ab4ce4d365a65ea2e20a5c68df0d84696d510aedb46be48a9969b95660f1e7b29b8e60d12e8ca3e2bba8b156dd344395cd99ba0215a6b6b4d94c96a9d660f7201d732bde6cac6f775660f49b95e62999601bcc1e794b4d23b4caf04c34cb5ab9c553243aaad3397748e378d45d8c6373b6a68c6960f53a3566757ab581e57037affc79694b03545a68b03a350b8b43dc347e1adcc4d214b46a3a177fc8e859891))))))
(pk 9 34 0xa89e616fb7761a75b9cc532f53984c8e8f9c8d4253f3df15d8e629623b9942af6dda21be09b4568cfde9e7bf78ecbf34e1a2c075761a33f075deeec33ee11834b12b92df71f7e2a5a0e2bf74119a93f330af163561b7c895e15dbaf5742c3544252cbf45f9348cf7357845833763a5b44f306aee913b0ed7f34658cb2272c3535ea472bb4bd3ce1c220ec379115bf71bcbc0fdd1a1df15ff223dc9e9fb99edf410d8bcf33bd7e8feb9ff45a0f280798b2c119d8bc2f8f8de5fb6fe521da2472bb1803fbe0a591c76ce3b8fc2bd8cef353237c8b9db275aa4728ed3179dec4775f88eea37476638b0bf4b7d43931f0daf32fc876963bb38c61e424d31d04e4969ddad4caed16d11cd598ea39a1b17b9db21791576dcfa1f8d1118773f51ab5565bf112584236ee1df29a5be18dcfa2759e6dbf2559c43bb6f4b0c26e74ca7ef70f3638fb986ef94684d53ea1df0d5f8f5c367a7)))))))
(br 180
(br 134
(br 112
(br 166
(br 111
(pk 7 22 0xf5ae3dd317cc449e669e44c37dc999a6728e066bf8fa47bbc88cd3e28efff04b9c9e7abf8f47fffa51286fbc13f98f8257e4e5ff27e1bb4bbdea7d00824f48e81f7bc11eb904d1d958e4f437691dc77f2fe4fdaa4f004831f0cf8aba3bc6c667fdb3fe7f47c9f8fd093d7700466ef0325e3ba7e375a61f3ba772f8f1ebc9dc7376db1be7f92a8ebeaa5347cb327c9)
(pk 9 29 0x10546633842307905eaa4011ea83852cd53d723574d97004a3d96467d4111dee32dd231906ef501f7bdfff10529e84d52f56d6467d7fc4ac971f06da44ec759b4daa92cb8372ea3e256fb7f11f7f3d3dc48127d84ea828c8ff1b03a1f775dc128fbdf199c9ebff76b307a7e176d6b9c9cb4df03aa31b5db0d8471354cc231ee95de137a8ee2614771dd2c12fe3d2563be904bdd851fb7e3f91f18cb1c1eef3dccc3ef55d86f6c6a8befe5dfe777a59eb848a7b9e90aba7282d346e927d638ba9ae76d846c3779e8cdb45c9bdd10eea87f91530c69d3ef4d08ca38f11eef61bdce546364feb4d38f987e47bbca3eba4fd1e9a5f47d5af265770a9776c3dc6de5dee1c5d797f05614ba6b59f384ac3fc3f244b12699ba799f82d6d84a497fd4fd01e477ba68ea0ddeb081f17f79de2409b5c8e07424df4fdee77bd69824151ab5f6a96177be9ef83ea354dd8367d0081b81fda5df7bdf739b427d55ac25bfd254820ad3495aa1fdbe3))
(br 151
(pk 8 24 0xa5ebd71b944ea91eddc120f78878f81f13833945e331389f327184f323f426dd04c7ab153f75ff20a78d9b5276dc62f12b82439889dc3863eae30747a47cfdf409fae995a1f7902a6e43b5da60f59b6a95bbc7bc513be9895368921f4290eead33e9ba9a25cc89cc5dc8089df63ac155af563b9c139904eccfa92e3159f0bde56298c856e71fa074eeef4d4915375fc15799f9eb902d098be966517cd96292936ad07a1d6d5eda766078f0e054b469dcf773ab5df0135496db14a8c1bbbcef3f7395cb5c72f92a647c66eb2c24d87cbe954dd7191ae56627314051c3b91d1e037a2782333191524f2b6a02629a991fa7f795d)
(pk 9 27 0x4d18f9416d809951e96d336c27a5879e5e974833e4380f25b8d969a7a0a056c79c82eb03e48824bdb4a01f05973218f9249292d2f9758669ba0b9ee0a8f3d53b8d07d4047e54e7ad762c8dff196daa93d1ffde9f25544eb69b2b3fa4a0d994e1bf58a0acfca5b58dbf2fa72a65c64385503df552a70992deab375166db4fd2c550482ea8e7381ec327e497707e93cbccd54a7f659d65d06fd414a4b2f08eb7abd20be9b607b4b9477a317b0bd60ba8f5e455a5ce273bb6eef7dace9cc21445416fa9fa3ab09e89d668e06fcb4d66d70792b090e7777b4b4f662db89dadc9ea9f2ef994ee4fcbe9636db9ea4fbd46e024fce4959e24bdb17d0e5c5ead612e0a65e54ed70f174f5f42e8050f922dedb21d959945fa7259958980ea50943e65eb044f54ba8e46bf5d31e45d63b90fb301772c8c516cb4daeb325b75526502a7e4a8089e9a8e4fc7f4b07b6c8eef6b929cb134b8c8aa9646c73eb4cba473d4fce5049c404952d32289f41ead47da6853876a9fc7ebc48a5f3969ff83)))
(br 127
(br 115
(pk 8 27 0x1369b4f71471036aa681d08ce51b073bd522a3306e013bdc3bbae7257a97c99c308fb7c375d1974ad8413ef807c9dbe9fb8b7bbad1519c397dce13157a9f4a56574fdc1d3103bc424fbbd08457b89ac0a822ba51dd38d9857ecd50a89d37a8ee86debd418f525a99f17cae17228ab0d3584df257ab2c99ef1a7b10231207ca5e03b55cb3a1c384daa5d126f823063f586c209f7dfdc073a03f7bbb0a39664be73aba68aeba0dfa8fd3cc0d3e9397)
(pk 9 27 0x9ef3bdee030dbb8a4775f0bc4669a53ac126a0953ccb8bceb2ebbeac4a0f09849d63b1587457138ae967b9cde93e2906aafa7342f4df506e48e30784adf98caed5c13323bd5e4a7dea1ccae8758fa655fa9e64b2ee349439839f729ea4b2904d572608875cc269f14cd1d4d3570cdcc5125989044a4885e87c1aa51ba3b3dc8aa961a7e7715d4e9a327a9abfa625ef3e8ce77b14fcf323e9596092904c90ec279c2f994f8634ee325f5127baa51f33a1d58a1737cf4f0ee7319414297c5299493cd3ea77a9529dccef2bb692a7d352fdf04610b38fbbdcbabb0ecbb34664d290be7e32fbc73909ee3372a3e969f0ab9cbe7b8cd0ae677b9e64574d922ba9fd43b778967bdd91f2f275629c381ce6658ef8c65e5d25ead5120da7c5126a59d53f0953bda3))
(br 115
(br 137
(pk 8 21 0x36afaa15f367a33172ad889cd3b619b99eaf334e68da085ccad5d1f03b6cee7d1b2aec641df7a69acda25fa5666cbe0546bc556db6942b4deae65444c18f16db2eeeaa42e620d9b06da505c9f759cc8db06e0f5c15e3e3606723197acbb69baeea75ca629482257bee76d1508c26d50bab8151c723ee0dc23576dbdf3d154c91d1f17bba4dd71259bd5e2127d926c80fd52487695484a8c2349b2eb36b892f2e7aa2f9f)
(br 117
(pk 7 24 0x2b90adbe5669317a4929864b7a17dbf1bef500526d11efdab5f60dc95dd377d4fb7a8d1ed997b1cf2ef671ed2b15e481d1243e6583763e919efd72e4210bcc3cbeeef2f3cce6d2c479853f4777d5344e79acc6673429e59f94731cf95dc92e59d)
(pk 9 33 0x42f51c57741b8d9f79203b3849ea750a394f42bc2f91e6147ad3c0bf41360c05a5603fb1352ce665bd5cbdd5f1ec6a14462a9351a9585fa2fc38be1365c6dfb0c4ad1a03eea1d3d7da1c270184b0d9ed665eaba91cde74c078dc851b0f2ae69ef5562f32cce17775014c814551a736ab95be0ae477a730644da8cdd4cb0def9a7268d32dddd2774f554893c8188c558608e340e2feb7af6dfad3f101bd406c7d212f2e4d2f3b4d1ef0497157529aef9a76639d53cc13cb24577a9ea49e95459b72cdd72b6e4702c93d4bc26120a2ad23a6bdf6dd017dbc40a9532134681be1bbc0e256122af43d5ea508fba15a56426601827d4a5545b5e4be6afd857d2960517dcccc07e573be3ef3f716f7aed9a72e6c9014b1cdeb0d24f3de034a0dd461380cce3e7d0dd8fb2d26cb80ccb770fb92d46dbde92064aa906fb605f4d39272503a28aa51d0603db335191d853ee937be7d618cb92cbe904a4d0bea9d16606d3d89c0a96414af52f9f)))
(br 109
(pk 9 28 0x53aa406967d862a5f6bb8cd90e477cf7335731129093f84579d13fe52c1e51d492b90ac9fecb8cd65707c4261c93109c3c4a8a6c8389708ae4a964c898e442996b85cc41e5410c9f3de5698cbc4544ef262d72bb8c424b07890264ac5079284dd4724a4b477a83be82738cc2472eaf520cf831be47f7c0517e08374692a584759591c6aef8279b33e8346e62522539c22b80e967537c8e7d61213095719785f256bb529894cf322a08a20b45e1216f13a959d69977a48ebb14ae130600fa35a72ba2e97c074d4f317948ba75eb85c6baf9041a583b7bf3e29492ba8c9633db3124a7c3c19afb6c24844b4715dea94efc3340a6495e0b9d3532259f1f72ce0a7e93145de03924a009b73e13e564975722bfbe4ff1b082549a75739b8d3a290da7e8cdb62251d5cb08a2420ae101af929d66328e18ec8183c4297a427e0f54a591d46312ba8c0ebc38e7d4809aa53cc071af3ff)
(br 143
(pk 2 1 0x5f39)
(br 103
(pk 8 29 0x559963ae8b4db62f8d3260fa7b4b54df13d6fdcd46f7c543579b4c734385c510e43ddd6562aa30bb2cab626518ed0e768d4c5a5329242084eba46bb642aef9bed227acdde62214b2904f903e0755c4e728857b8f7ef7be42a91e7aa2bd18e5aba219f4cd45e72dd862ce9677a092ca44b9919724eb2cdca21754d208d4e452e78426afb98eda44e2aa76d37d010bf044e2562fa3416895b2edbd909d0535ba28b68bdcb0c821e34b9b32cc9a1e3f7df5184e2fec8bda48ac307b6d2d8482db0bacc876137c4e0a5449ae7267c14e385537d513289e6266d5d3f339e6bb09490849d1cad1a7340fad3541eea79cd99c07eaaf82fce59d1b6ab9d603e536bcce74d47148a81f240732499f5d)
(pk 8 32 0x1efbc99c529931397d89c09ac53acce9f8d5cdc6b346a767c9f830960e93ce5c411296497512a3849077e3712f47bd3f70cc6dabe4596837469c5069f8ec4f1397c120f3e9cb0c76450bcd02fd49f2074fd266d33599ee074cef59f0d41bf2ba338ee8c9a3b06e51b3a7e931381c6a8eb940bcd5d03cb833cf81f27bca9dfc619e083c8ec8d868fb8cba948d3a9c61f259cd8619904a4c40e9c8aaf862993df72be6322aef65fec7575935c6a725cf8ef72a7063928c53869f4a03a9f3992aee9db38c96e51a99c0c1e9d313a95c8f0ac22f)))))))
(br 146
(br 127
(br 166
(pk 8 24 0x1de0ddb27713aac77c77748ff19de96b2e77e18f69c7bce2fdc42706924aa6b96157332b34f54997c77b34c9ec718dbe09ee89b7172ddd1abb82f2afa698b8c7ce4a4bf7ce307d633b49639f71fa2711b9daa6f81c5f73a68d4cb9befaef336e28bbba6197bb86aef3309dee07e3e092598de90a11b87a30ce71494d198a86cdf719fde3ee7039ab8403b1bd01f29ab19ed8cfd00fdef71ea15959379c9c7dc2ecd98dce77938d5dcd17bf74fc07f3d99a14f47dca6d864a5f5e06318c6ef294fd536072b765aa08ceebd2f098af7a5bc173f4ef7b8261d9485ef767b25cb863c72555f3c58b3bd98c7119b55b47e84644f256108c4af47adf39c184d342f457f)
(pk 9 28 0xcb132cbaf3fe6c7afa120909b6e7ba7ec343a5ea9033ac5592d9abc2ee59484593abcad1334c3d962ad96ddb57c293e89eda5f0d84f2e4c9f516dbabc0ae34fd86a9156cb6f3857890989cfe9f9f4ce7ac726614df65875afdbf60a4942b43a3b61aa62d698146d75cd9ebdf144ff2525ddf47d3509b4d32ab1df361773815c6ef1c4df428cdca9b8bd5eeac60e1cecf708a95ae6fbd13dd4ceab0384dcec3375de17af89def9fdac3681b93ba1cdadf9a79becbb2d521335b119739d28ef84fb26b1fa7b98e0219cbec59722b3d9c3b0ceb1fd8609ab13e64674a1498a2d2554f3a59462881c5bdb24b7384c65bd3fb4c0a31d973734e64d6924b3430f4ceec627738191d8514bba7762d2650d2173d924f5fc02b3d96ff64eec6131444e1f1df47b47f24aa41c0d3f22b8d1adf01c27738df278497d1bd196554fddedb5e6706f31afe3826eb24924258d84256f5aa45b3f3dc261b16f1df2764eb01d46af8a277b75c6e713a14a9de6993b2c991ac1a46a1ae373b10e27a2889c154beee08f943792b1f63e6461be0e9dc0e1baf68895b8fdf0cdfceb0cfbc7d14b87039a336fec34b73))
(br 117
(br 115
(pk 8 27 0xfb1f4cc255ddeb3314c9a6af3eecb15d2bba5e2bea9e67be7ad52284dbf5a699598f52895b5a491c99256d23a58548f4ac77998d361fa92bed66d52f03aeea95a4f92bc5735ae2a5623c6999f7090559ec94cc1be984b33b30197d6381d2732b779a9a66fabc1b91d1a27b548ec992a8c0112d995ece93970cb252395fbe0201f2e65e4f28039c399f7b94e5ab1ab982fc315339cd25dc659cafc265e9c996667dde5aac703ef20644f578cb5cdcacbe9)
(pk 8 28 0x46815ed619d6992fa4f7929e68d298b6aa8c7665f49e7d4ea794b1d666c4daea562a5e45a391ae62700ec7029ee924746d78911a5e2a7597d26c1715720744ad8e7ab1196ce46893be646e8aef5daea0b95c14a4f6b0cbc29b312b19fbd8e1d890ec1a0bd62fac6d69a627f9705fca8d9bda6db3235ad32bf04fcbe917e17b0fd51c473bb1a7999cf745bc9d65f19ca81457b317d9edaa6703aef793adacc53280939e4ef1717b552c123ceb485272b97c0d6925b98e6af3595c5f9ac97738a2f66f94f22f0bfbcf7239982b9384e5e07d3468be78997b2969209f4d2867271c7d44293be84aca9df162bfbd1c4757ba8d65692b7217c2d17e64e1cee07427671bf68a8c735232d7e17f5237f5a4701e2c4bd))
(br 102
(br 167
(pk 7 19 0x8e2355b6b482318de8348ba30bdde7be472da65bccda7dabd782a838ab89e37e28a5ad2c34dd353f7b3b8a06db6934deab9a6c679b6fcb1962f23cdc7db2db4da76068b8d1e8e5b65fc5a634d23c041185f86b3458230691dee077c8fd9a02a379574d6d53aaadbb4f9c75991f6bf202990aa068b9aab26979c8dfea3df38acc0d3d61b8a2f468deaab5d014b)
(br 177
(pk 9 26 0x11adb1c5b4cd839ba9917af6237376629feceaad8b4ade73362e6de38fb9bb12b74c127bb70bca91ae419dd55ac7fb55bc44f79316c878960746cd055e9b70cdd69bc479c5abc61dbf36e6da5de672cd8ec9f78e66d14cb9b224dd2289eaf69b1de1cef1739cceb7e267dab58e13d5016fdb36e5a6e6eaade266d88795a07c6cd03d16ab58e3ee2dda13db8dd3782795967a8466c9bc251ad3077c1e7334db130cc7336f626c5b69d41e45ae5be4d0e5963be4b427de1bc2bdf6602e2ab2f4986f57b8e5eafb1bceed3db13c4bdf94b3cb1c04b346b6ec71bd5ad94d6d72de2e75598da72436407c4d7c6fd9b38e51ed3ee6e379f7c51b77a712bc1d5540480b1db3b61cbb7ff7d08d972939b0a145a8d3649e8dc3771555bf5c566d2cf2db899b6d3cee663b9d1f1dbdf6d093197e9ac8dea8e22cde4b0aed9ceee03ea81b68491caba7779a4a72af109827f6d30ac28958491de87b662a8b55e0efc058c4b413b222f679c54f72392d16978ad7369b5da6c2a90ec76c826776990edad725abd83cd57)
(br 187
(pk 8 23 0x4fd1abf47ceb39bbc79d6aa4798bffb8ae0763771efbbaac469a4fcee3be13618c69a13619b6e675a498813572f6713ad14d1672ee8ef827de098a896c8bc11839deaf08c076eaaaa751b3db2eb317a2cc5e653a7e08f0c0e13518bc54f709f5f23df17faa6a38cf667b6363a4c3665c1c47a701deeee6fdc3be5188ce1d56ea23fb60ef89a7e2f23b0d2c63e51e68b146bfdb3923a9ce63bab8ee118cdbf7214de3ab64e2abb18ee11cd1fdf6fc99b45a7a9c4faab469ccab7981ebc19df118c7efbba8b47c3303a256f27dc8e11a3f5e428d94e6f4fc77c6208dcefa9dc53d5dcaf65afce6f715f4e7768a5917ca762ac7bd3fa95ccb6d8a989a2c3ef390a839e57e08d5eeee567)
(pk 9 32 0x3dd9072a4343be7b8182bb21bd23b0aa1f62d30e50abf77747627aa5ba38763beecdcb0340ab1becc877e26711683faab475388f2d37d59e9b01c4f6ccd36566fbcd8543cf5319bead778569ac3791c5d67a89856ac6fa6ab47fb4bed66cb9e2289ddf67b82d54b6df40b41a392a69751d4fb2a24039547de44f14566ad6984d569a0f7f763126d2d18ec62b3ebc4c79ad909f3ab8118f63aaf7951af67a9aa69be15ef7d3644d55559a6c765d463309d98a2f322c8b79606131f7d40e9dfa6c35585618e2d05a0f9ca3a3b0de3831c5b8f661a62d6377bfbb963e81d618ef2e0562d7ab96c775fb1f7db22daf55ddf1463445a45ac71971ad68c957572be8698d7dd361598fdedb2355b34f5f12be1c2af77398eee9f55533d9aace7cd84c51db8f5a55a453349bf6d53651cc886d5814ddf5e7b9346f3bf77f7db80b74ab42b66ccef2c355aab168563e1512b5bf04cd13fec0389857658eab0af38fbe23ba0eb936c37a1a3b038d69b18af8a645a0e15aaa38bec136578e3dd3cdbee607c37dd55e17e4aa06ea8b1bf8d1d7647712f7df58675b361347))))
(br 92
(br 167
(pk 8 24 0x9c716fe464734c1a5fbbcc300acdeb942340dc8ce3a5b615ce24b633df80a4d8cb69f38ec0c4b035ce2bd48973749b699969901c6bd5fc69234ae54ccbd1d818fd73e992c016b3232b92db48e3f46aa31bcfbc345ab303e49b577f778ff032f0c7ce0b457d27f37c1e673ad1a31ba8f7d463da319db93d459aba0391a8c5497da6bc4dafc377b6cbf08ce2694d9364dc574debdde634074c7a6b2f1a85e993d79c76cb2c51c473abe467261b9dde06e995ee76dbbcbe3b67fee1bf26189cfe6592d9191687c4b342db1d58c25b59d4cb646935ef3)
(br 165
(pk 7 28 0x1789dc63baf0315a35d38372737c0cf71a81adb82fd1be95426570923a4af989b39c47050b92ab7e90d2b90b4642c051add1b2be80b4fecd99a492a737aab00af57e24f94046ae51bfc63bda02ed935c8d6577f)
(br 169
(pk 3 3 0x57720549)
(br 155
(pk 6 21 0x5763599adc6e3235728ec358ab44aec7463d31afc0e49880392f5c91f1aed338bccb2594607b6ab)
(br 183
(pk 1 0 0xdb)
(br 172
(pk 8 23 0x1d539ee2d21d6981b1b9defe6fbc5342bdead15bba0398deab8e59c46c63e32378d1a7bcc2bbf9eb4a651b8e7de8d1cea4032e7a6d646e8b5de45a0e6887ee98467b81b5edcd13c493731ce3e993df4ce5833783428b43ed3d99c76a88d46bd13dc70ef4710e3e48dd303052fc2a5ac4f153f0f1690d2bb98f4a2f2038abfb96e3fb08b456fe733d00d73fb4681424bf009cb028af52fc390d0173653c2ba5f63797e79ed89a9934f3b98e65154b4c2b87dc8de68896dbfb9cfcb3bf365fd7838d4ab50ebec0e0083cd9afdb3)
(pk 8 28 0x75a23b6334b9e713c5485d909956a91225ba60f37dde07d5fc66989d4f0dfb2309838243be5e47de45fa242bcb4c5e16ab9e42607339ee8fed19ce63cb19cb6e27f3a340adb8618dae643d859a152b5b4e4f733bc81dcfec51f38b3f227a90299e6e2cd89e6fe463def3995ea937c4f2a68e4d90aceab13391986e6338f5ccae27d9599df27f67d95ccb40f0ba6436d170e37a58c6578abbcf4f76c9be1b0bcce62633c4484c4f10af4c7ce45270780e673d0cb4a9bc779ad8f455c45bb2fb13e66a2790af5139f4d341b992cd2c8f995b3fd82f12e5e9e744e6dacb0a89603abe8b49c9cf6c08dccf700296d709b65a2d506ea701d37bbc73db5583)))))))
(pk 9 27 0xd133bca7efc38ffeacb9cb65d1a9b86c429c49db4fe3fc7cc746e9d31a6fef25e3eec31fe4379c0a2b8e5a34e6307b946597a3587661e99eccb3429cba3225343ac34d69be746bd40aaf008d37af2ef1792de622d5ce1cfef53ccf557a142331bbc6f3dc303b169dd1bd1ada9acb8cb25e947dde7f39f9411bcc7b9a9a3b70110b4ee739d1b86db779d4a761a5896c6319cf4e73e1b6ce1c37c5ab8c65e3d1efdb44ce1bd8dff36037b995d8cd41b5f8027b8f6bc63db2ccd6aab6e057d9f45785fb9718dc6f237f78cac0a2a99352fc013b9be37bbc367b9b757c51fd5d5e076c86c738b5cb7dacf4b68497e1bc36daea0df79adec61bd672617e0e8f55d3f73dcfe772bdbeef351f7cb9a40232b35f21f0568f9f7de6b3dcc6cbbc8f377ee8fef20fa2d7e1cdad6b3e511f61bc9e86ac6db1dfbed23f14cab6b78aba5134fed6f4fcde073ab684b2e09155f8020058dded1790e6c6b30da2c0fca3d47dc6e28f7baf293fb38bb61eab98de5b6e54ae1c469d84cae931c43b3561a9dc5559ee6f99dc6f24588caf7a57805ca37d86fe3efb637fac9)))))
(br 158
(br 111
(br 157
(pk 8 23 0xeb35d7dabaafed777ee0944d877eebf26c7f0b4ef37ec8c8d758bac49f03e99a9f82762264d6318a1d068bfc527ea47f4fc8a853c668eeba2284cba27b2a8175cbe3eb18d9549ba4fa407f332789d64513dae13468c6add4a91a637a48a336829b8cdaafb5d83c68bacf677e98ebcad7637ccc4a6f16b9149ff464074f6a49f81e0938fb9be5de29a58c69fb5f0ee0fe41fa77a2b4c12faaaa96ba02d901c016d86c6f2e874fefd39b1dfa322740e6fc16bdd89190737e37cefe49aff3ee4271d58f18beab3eb64eb54894cc669874f1725d09c9)
(br 115
(pk 7 26 0x728537d0a66ef6aa0a3dca27b6cdb12775f01cdf8e514fa2fb101d5c6f9380f5603cfdc3d9ff208d1ee53d79789bec619b9c3727c2773a434e147a37e664e6cd590aae235c91bb27dd24ccd0ddcf63d351ef947db6d2632d723f1f3eba0cc969ae5bed7cba9fb8b7aada625b4c9c85f513026721689eab092f81bedb9c33572ec9)
(pk 9 23 0x926aa4936455f9f6931d5c9aba27e6eb8d25f55cc95daf9b26b4c3a097527d1e292644b49e67571e99d6374bfea2fb18efa7ded75f22b8bcb3ea9ccdc9b788768f26ae935debed29f94f54cf9ae8fbbcc6ab068768f13c3a6d97f8cd37513ebe963e80abe3b692ea1d66da6a93ac684fea09e6bac3e3c5f63bd5f7a9c765d0998da649343ae68be6f1dcf8d96f938be3b4fd5bb637e48ef5f12092cb407b52481bf79a66d386f5dbbd258cd964638b44257477aed9ed8ce77a4d0718ced0a052bfc537f487ba5de6f8d89c375dc775f228ef4e3b9dcf9346fecbec8a92ba67b202c74e8cca5a6d43e03aa4633bc46e89486cf736deeca024fb7d7cef570ded671649a20e8f552124e1be674e319d8f58d00f1a38af9d62731cd048719abb95b913c12070bee67c712697de2521192c85e727c9e09d31de493f560ef999cf6a5a9744d1f1cb56b4ce5e2053bf3a4b18632942d3b4f9)))
(br 139
(pk 9 36 0xc63bdc999d532d96d08d5a9ad2559ab0d3f5df34aa2fa70e6f95c71099d6046c608d1fda758f3ef5584c8ac3693bf8a4392c38a6ab8f3993498e7e5213f92249e1d9cb49d657e70c63b73a686d861355c93acdf249c50a438b7b492c6d43a52a3570ee64874eb3b8cc9fe44fcaf18f30a407edf8967b6d4c9d60ec3379b1a1abbe1cb19a8e794363679748af5724730a72f1d484fc1d570a44a75ce72d1bc035cee4d4fb86fa5315edf86aef6ba355be2791dcc8ae66854dd9ec5bc87d3138e53f06ea933a75aa3f49fb7dc80170e1cce9db8c8511a3ec3271cbfb48ef145a5c8a4eb029c3f91e46e9527f12a6ecf2ca54a584e263944d9f75a28da4fe37a7ee489b5d8f71a8ce971a3ef2f108ce1fbd86131fca92d5b040d449f7ecdf13db2993f81426f106f24f2af3f92d04541bd3b4a349ab34aa5918aba15eda6f11fe8091361325ab5b702aeccadaab49e72ec3b0ddf6229bbde11826fe2edc80413f16cb0e6cf81db496f6c8a466a9364d90dc7744d9c3f7cf98cea57db15fd4c4da27a6a7d1a92fb3a9d66d82998f)
(br 125
(pk 7 25 0x3945477958f32ee26352b375b23b3d06e4af8bedf3dd02e723dd651a1d4790ee52297e68ae9632d04249c8f28cc6aec49a47a5c28f6d49a272fedaac36fbcf7921306e27478ed0b3e4df515f491e66d5d3ed31ae1)
(br 160
(pk 8 23 0x115b635b5b7a476d7626e9e332278fb8167c62db5278ba8bded9c43eee3e26dc6afb960efde6766dae1b139d63889edac4760d0f252c79cf27a389dc514d13db51b84dbf51cb04eb4f535b5ae936bd80efe4281d8cb0af986298ca809ac4f3190d7d89fc45fe29147e81aae1f6c48bde271daa5866eb96e72a4e1d028d1b1c53e9b1e4f9e2daaf04811d7355143a297d82de21e166cf935850d27eb552bbe2fa6ab9887b524e14b0b944cbbdb17cc63c5f9f932558cbe207fedb740480edaf84c3f89c3a759f7523b84c9c77da17c1d5cfb09b0bcb11cabe8fc78268d9f826994f82826db5bde20c29d8528d3b81a0740b189)
(pk 8 26 0x125f153faa429810a736175ff4d1e3fa3d967586376347dfb9980f521fe0d7d9d61d702776ce6c775d72c3fb18d1c47fc22f949847d2965a0875c6f2485f51fccde42d428a4f7338ec5f14b58bf373ac4e8d3b84a663236a5a604d25f1543a6b3b9d67794a1c7fc24d695d36da75dc8332f8a9f552759eebb812073677949ae4f00d63da5d336eec2921abe6055afb0c64f72f8ec3f2419b1c7cce1ded866fe4d758eb3fe10b448c636b1409d6a9ef2a5be66f962917ee2f14149176b535eb1fca17f5d522fcc9d6f569a4f38e874cbeae14b4a7ef171908d5109aaceb43aa99f)))))
(br 178
(br 166
(br 188
(pk 8 24 0x726583c77e387b747ff50998f467a3605ae35085edff4f25af5165a134741816e15b1a88a22b2b1c3e1e3c1338a1be89c5c3d331c5092d038ec8a0dcf552c2c33d5677f474cc3dd166874dd14e3af6438bda7b31f0b0e6397ee4a667309cab782643a2da5a0f30e068cadb8ad11314f509ff67619cb49af84c609d98dfadd317ee43aadf9b2a4e55a17d0a5c622ba92c63226721487aa76893c717834b771d6cc7297fc14de28f1b1bb5a23d98d3c73b0df91f8a7141fc31ef9b08e52968dd6716ea5285e14ed54aaca87e86f3f9ea3c0e0cf3aa03a91e4bf4c789b7a8f2923d5b3f1aa5e23187930bca8b64ad2a903db5d)
(pk 9 28 0x55be87ab4037d7da4db37e2a90389d75aedae3698292b42a13e9872f03a29b2d80dcb54e0672bb7e37f2cad0a295b9b3c69d5364391ce5ed43aa91b38c0e741ae9e9b3eed76517c47e3124781b6d98dbe25f131b5d4bb2616f6b091cfb9ba5d17552e3d5429c7763f526da6caf8729ec5fba1d0784cbe546e8545fba16cc26a9b74654ee329f6a1d2f92bc44f77c04c05ff42a1d14587c5f6029b2a54b185e8f7a3598371e4b4fb129b490e37ed52285e7f6dd35d34cfee7bb558496adeb9a60e72da6ce215a6bafb54938f14b7181891e99de3ff1e20c0f8f32aa566fa2ce3d52936c29a7daf89ce5ae91c4cfb1978db24521c13ae59c283c267d9c3ed43aa72b370278c7e89ca75f6a91496d3f50bfa60d834f7790a7498739698c31940528fd4eabcee59f77fe34fbda5378cbb14ed2747b8d8a63c6fd5f5998c9ee3f4c6a3719d5b5260e599512bfe4e68acda4538430d1af9af34c62753b4db8d0ea6eda6fc1b34d660e2a275d34966278f0a57585f43eeeea14f4f031b6a8a6db40c8dafb660d83a7a79f40cbcabdcb51d499c4d52a4dc778306f4ccef726ea9db7d9841f2569af137037bfaf18faaf14b548b3d933bf8c54e5adbff5bc7))
(br 151
(br 160
(pk 7 18 0x2a4139ba02368d3ad557d83e3c67ccb0121cc62f5f09a1d3adf7cb6dc0dcc82977db706c1501f511e9a3676549baad71b440e17fbcb6529f7d99b02d58b7cbb602a355a636b3c53265358ed0d)
(br 159
(pk 7 23 0x1b21372ec9ca270a632c8c5bda9229397566dad32a0217c26fb0f4dc0ec2ad319f11bae1cb363a4e892754f14c9940e1356e9815ea3778cf507b68520ee3404a9c73470eab788aa1dd7)
(pk 9 33 0x7d81ab4bf0ac7c26388b65e495691c1c065f81d3747d0aa35d0a6bc07d7338dadaf9751f3ac715da4c5f83bc5b207cc836f71ceba755e6bd185e55e9cbb4073de3c2fd0eb5da20636857281c5ead3ac0ffb4c84c462bd7e762ea3cfd0dd3a7c915632ec77c62de1755589d349b8dd2fdf447808c3b2a7df671bed0a55cb699ac7d157580c93752874eb07829ae261f43fc4876ac7295035f21cd5030290d273232ccd6e58de7a4aa549eb747baeaf2d8dfc68919a93d0f2fb91dee40e3f42675abd568f6b8bde5e22ae3631c8fbaf34e58eae5894d3f23832fa4d9e1cb3e504cfd554aaaa4146b7d394ab234d21d3ff8ccb6c085b43b2452ad3964aa06875aed956cfc76857bef26313aac26a94d39a71e5c62da55358ec0efb23dba9de523516797f0345b8f9c8317d522b247985e16b8c0e3b655ad23f69c607ab05ee303706b69d28df76556d2fafc01a5768f3936cd84c7b1ad3026b6a97bfc646938f57c8f4e08db5c62dafcd38cfe2fcc9ea3da680b1d5e1ded02e1f5)))
(br 136
(pk 9 31 0x1b46aef90d78a1d6e92a9dc0e7d53b65d4c65fbed66a3138beca6b6d478fb598ef0348f168ec8dd24b46fcc65207e6cca03c7dd8d4e5b290311f445b75be9667d7883ba8eb396b54c908e5681cdd6def55b964aec4e633fa3dae23a3c18bd8f3a23aa40f3abec7a5ba73ef0db48e8f3fb4de3843b4ef586d769b693bf669bf91cfb8f1d419d6ca4f9d86a149dbc4b66323f50abb6ab197e1bc9c176b4a7890d17915ae654dc2eab25521c4ea91317f080343f1c86aac4e43b3649f1028a89f0f991243c87598a915ae27559cbf6fa39170a89de81e6e93e8a37ec366d28bc3dd314b692d1bdf6d93dd244ac645556d2809f594490f136588b4a45f72814fa56f793d65cd11ba64512e6c0cea2a548f37d5b638ad7d1392b6f28d6be153e8e2ca6affc0e468b78e035a74e7513c04067af33a3eb951eda6992a7e5f7169c2b565203aaca769ec14d5a1033755a342caa0768be80d1fb721a46a5924798c9e9dcf333d86e25453957c0f8456af92b4dcac25faacfa9a2e25613b852b661071e6a71db6d3a9a077745e753bbd29e02065396e4b9f5)
(br 171
(br 165
(pk 7 25 0x217ce99ee071da7436c714a3472feca2776c99be53e91cd3ded11d7e14d3a6b6c8d0374e94f3b44bb67f615b077867e87a47453746a5fa755a6b236a44ad4e9a7f038ec271ae9830365fc1bbb373ee453af3637a7ea3256d3cad9a7357651b6f0c17b516dee25295d1b42d35b2e751aa34fe47152bf46d3c9)
(pk 9 30 0x13f3acef2929d3afb779375f404e559a7cdafa9a630a56c809aa4b3a1743a21e6e45d33c928be52e512e10798f3db2c3d0f4e8313abefb03cfc2b499c6f0cb9f875cac24e87cb68d3ad52064f8e19644db4a698cfa0625c8ca5013af6cfbcd8a732fbcbf0a413b2e74276d8a2434b6f33ad0107c0cc3e3b367dd3d82f9b3a5ca80948ed5e7dc761038958dd48d0b8a4b6e56b86e04db8fa80b64c6c730e3b3ada6ea3af743b4b47168bc9013eab59b72c6c40afb0d524a63a839b72a5f6cc6d4043d9630c0f888747f92d6556881c4a60b5bad972ceb6d7dbc59b56cf85b6eb36375eb6bdf797db4f6376a4bf31b0db63b4a7dd3c93ec8192d632c94ef6f9fcef7724e179204198c03d7e4ba875633b01c6c5fad6147593a69a8fa0a5f4922d98e2d4071d8502ead36626cce0bafc56fcd98f372cd013d4dc87646a70b8a2d722a152aa689d1c5e1ee071fabb6aa8d0114b4a7eea61edb95b535ef9fde4fb115866af97dbfaec0ff7dd193ac0ddee03cb6f36dbd05d9da63c46c5e65c1d76db2ec0fca26ed732139adee3d294e83815d))
(br 181
(pk 9 29 0x2fdd4ad0572da6053559b1db40a50106d3751b71aad52d957c5b25ff0b9b79f21c4e45acb12596d55399d5aff84c0c2e5d3afc8bc698292796ff8bd3e65852daadf27599cadf11962e4faea028dcd881fb59bfe0513b5d4ed954ab58f372aa456b1f6ad9bb7eaaa036b69b3ed53b7129a340a0f82f3e8b41380b6a3c86a58f2521485ca701d6cf9b7c9e68c17fb0349f2d81acb3ce9acf1cdb01a7ca40a4b69ece26d031a4074d80adb5788d4f831b69b9263938f38f3a4fd24d463c078cd2633cdc6174689d0ad33ad86452fe6c67ff8bed62f01fad6d33a3e14eda02275d4a11aeacd815016c8d9fba53538dbbc5b24a62bde52981b8eda568f371f2d1f538d5b5b289b728c6d2cb197e648cb675998721cc79f1d5d6856baad52fa01b367d43a2add6c9745e631a97e6747)
(pk 8 26 0x63493d228cbe3248a4f70a4ed1f3f9eb94ce5d4a2d8ab8dca8099ccbf67d93aac5dc0974be7702a657e319e974ce8d3aeb8d5819a19d373b90ebe994092b6e05728ceb677d7aaceb4b35bbc94dd31afaa4f11b296a95f58ad2f4653589aec36ebecb1e7ae9a35663c529d64396f367ace871d6a59d6ab22b4d1aea1957d1ad369b59a6f8e3d6b574f2fa0d9f49416c906f264faba07273d396b5dde656398e073ecf8968738754ac56959a4bf8659918c3da9094c9e64dd2a52d1bae2556f68895d524646fb2b7f89fc054b3a9d6451952a6b4f78c60344d261d35c4e37e456955a6a1d7d811bad96ba38f494c6d229365a7591c4c97ff1291b24ea9a2903697cb205e6d363ffa8fb279b9eae5ae8971c92fa478083))))))
(br 176
(br 133
(pk 8 25 0xb61e6fffa8cee7a12bdb6c5f2af22d96f1aee7639dd6e2c47e7edf01bfed32902973c5a6ee35f0aa073b8d4252d096afa3fde25750cc97688a155fa73fe47d46be7549b5d2c334fc528b6a84625bb81bc80ec54d519dfa67a6da539681eec17a59d3540df4b325818fd3d7d866e7638fd1bd285fa67d4ebf91f28f8c2e148328c3c127e9162f0add8cc6ae3e723e757a22a50d5349426fe4b8f)
(br 175
(pk 7 21 0xbdfc4d5637e34bfad915e22e692d879a63e3b2b791ed225311cbc5fb914f5b7ae2ef380c2ed22f1d914adfe496daa70b6d3a63d8fe30bde5765d6d25c9b1ab851e035d07308a4eed274f78bc83d26c97ff0a2f7c357f0df8a4e9fa63b0a7c974e7278763fe2df63192f22a5)
(br 189
(pk 8 21 0x1c606b1e8cd3c636e749b16cbc17c21bf278a787f85a94e728f8f681e075d1ac4e451444f17b1c27e6eef84356c5e2536d5ed52d9156c85af5639154e06d113da6f4cd3afd13b28e38f8d40ceef2e75df57e92eec2f3dfe35df9d23c0fdfafa7a97494853c3974fb5129e2f5497ee0b97c94576c092f03df5b5c64a9d1a287d30bcafd9f619f8c0f350938df68cdbe4d31736ed8eeba2e8317e9c79b5046b6ef6da502d5380ec780eb9d292c6aa5b2c6325d177fb88cb3ca8cd35fd5646e734df40e9740c8f4a092ada8b29)
(br 210
(pk 7 20 0x11e3df8d26f26ab3b6c966abb88f5487b68a93c33f1bd03cfd34c19fc07ea38d6c49df4e3f8dfec89e6cbf978ff1e4399b450183412711aecdff152759c1eda6cf193b4ebe17bc5de3fc781adaa70f7ffc6429da53d42af56d7d5d)
(pk 9 27 0x1e5f5dfa3738efa56d7ff8d70b6cce708deafe35d4f47830ff6ba4d97ee285f408dfc48c3aa8f819ce9688fa4f4eeb7e63217bfc58719fecef846d236128fa7ef0e1fc1ae31dd13e7093eefd34816f1ed1ced32fd1929a5fc7bea7397ffe3d065c5a605bd0acc1ee7253d6fd17ee53db62c5f124f17f6c7730d19fc6385bdeda34f544aefa2db671a9e54bd027a6db6bc3a71b49eb65b4127eb6dcec645f098509fea5423e99ff5f742b31517deb9ce7f534c9e6c8adf8e936bdaefec92d6d6566c9bc3a068a26ca28adf662feb9ce7fde93cd33f4cc7ab6836be4b2e2adeb67d4edd8e75b17f8f7e9a62d915c6bed677b5c5e25dc4ee9d3d13d6784632a93595bdde4578bc8edb63d7f05a647b52856f2f8a99d383fccde48e1313c2ab36776b9377f17aec8a03528679bffc9b950bf09f456739c655ea73af6d96999c596af87f5b4b05f0b78f690a7da7115be1fea52c7938b30af54df22b2aa6ed321d4385ca79e829b4aa7a0c9b83977460f5d)))))
(br 188
(br 137
(pk 7 16 0xcad508c5125509e8f066ada873a694d91fa6a0abf8a24a1308e14d94730c7f06f337360f6992bba85fa131bd6a8f1f54f61d581fb45b1c56a0dd1e63242836188ee494f5b5ba23b0cc64eeda9a6e8e27aab23eff2626fab362912a37155b038b7c504a653a5527a3f83db)
(br 167
(pk 8 29 0x5273ffce37bb4987558e7ffd488f0a078ed56a9374199c54c5e39169aab5493c34d4b361f61bbc1b8532b1cdf33bf8db5254e19bbe40643a7e978dd1b0ac86acd16850ab677d1ec2a334a5a7f12df237744a133bc44b49194ba906cf779c711c5bcf76f8c654ffde419520de933ba86e92993c129c2b3653a6acca40d267625896d7ee92d3dc4fc3c8c7a25ba53f7465846fc76d7078a5b4ce7f5498f4e739fc1b92a44f09e515585606b36145e20b59427e4627eca63b1a386f638aa618b6060f13c77de9862381e4f37bc8bd567e87b865bce5aac8ef71521696cf5b48e1f0ece54b9d3)
(br 127
(pk 7 28 0x7a8ec26d51b34f65c233b9e9461b8260dfdf0cfabdfa60da5a0d9494645e28ddc8c1b8b2ae9cd306e63d12a41eabb33d6ef8cb864b3f8363afa9a71f68a69fa18d429a0c8b1876607b3dd0d58b16e7e3553e5c1354837b54d0b78fd632b7688bf7dfc7f74296178ffaae32354286c66b14193c4b48f977f552aaa4670f3be9c2fcba2cfe77b195)
(pk 9 29 0x237787eb8a155de4b4a11786f7f6d34f1bc8dd6d78aade41e3bba9cb0d46137b9aa0dc5eda690f7192d6324fce1d9c6de36a37ba608d34d5773f9ac11e18eaf4d350b6fd47f31dc83027aa3f9fa61fbe404b79ee4dd93d2464fada1ecd9adb64f09e773fbcbd52cf577f741b5df4cd347714c66af79acda2787952868f72aeead9ab464d0e3e5465c43be776356a4ccf4e7a0fb98d6f4cf5566b21ad22a5e5211db2ad1cb2d86e734c7e8796a8778c2a73524b34d8d6c0b6aca3a9b03b46cc4fda46f348460c61914dd3afa93c72a1714278780df8a05a360db9150de7e8e64cfee8dcc73f037a563316fd501f186321bad41ead397ada7aa5ad89a631491d528b47ceeb7ce071ab4494c2a16766d765d56e95bd5267470aa289b2263bb2cef7f7abc5a2f23505125bab5a32cfe4f25b6872dd6d13d71e5865e9d584bd19a4d71454a113cc725354bd70cd2b3639c399dea9ff19ee1))))
(br 224
(br 160
(pk 8 26 0x2a46cdf0e87c55a13650dcce0612a709895fd9b10d5c79ce210d38834f16b06f8a0dae2e7e3c8c3326ad9dce77f07ed07a81867710ad516521afb034d6e2b6f8e47373696dd4f14047fbed537b3bc2df3af90dd93ecb89ee1b0373a55ec668e90d1beec457d8de8fa0206a46546a969b29cafe734ecabf57d7b0e3b4eae2949e2f3849367f0db0a8c0d69b66c29e70726b6994df33aadde7f13cea3881914951f8f04f5b0257c5b618bed637fd0bf8b7b278a1a2da2becaf7516c0d281f2932316cdd02d4a7f6cf8837594eebe19ecabf54a6a9e73c709f7b486f92f056c33289e2f0354895a6e435eafb07895adb206b0bc427ff)
(br 139
(pk 8 26 0x4787f92a69f46be1cdfb231536769ad3a4351e2f83e743ad343813249234c04c693717a95a1bb4e9acfa07db606f21b6d29e739d1e86b4edf9a72aa69483bef45bc7e9b7bdd7631c7db6066b7d65a51d7e887cb42d5198c63314b9061e99ca54919564dd9871998687b897127f20d74e94c436f619bf80c9346297d15bb7a3dcb433b903046fe7d36c78d9c42284b8f355231ccc9c0d1918dd684f4a6435b7a3cfa711fe25756913c566e176959684919742127f39c75298f63cd17d21ce5a710873e9c576d919949a6ea278aa77ec47c7c553a7a03e63af1a92b233d1ee9a1d1bf1e3d73848d66999f624e55250cd0eb7e8f0d675ce1f338544b468c3315f5e3)
(br 125
(pk 8 23 0x4da8230bddf1fefaed242f9d251db486b351f3df093df1bf4ddef4ef03e2d892a4ae32c607f6cb89536c647ad46c6f6d08665e478916f368f5b7b9ceaf11787c7b6fda5e9eb61eeb7ea47cc647e3cb5ef1ee8b7c7a6a37dde3d5bbb049299c76c7495d8d5dd04ade118c5e92438de4fccd6adb1c3adb4eb7853c3be9ab1552f5693d5b17bdfba376882dfefde3c6afa4784a4ced7bc76a3ead005a58e6d5a8d99c12f55b19cf5d4d2f7fbcd2695fe72d6740756a095b0ecf7d5f49a5b3dc7bfadd8f4b7fdc3503ef5de94319aaacb67bb48f7bc076746f922d84b9c8fda6f81da5347635af9298c2370e3fbbd56d1f1a9be4ebd3d649dfa4287c58ec6318875b4b3fa30302ba6f15b1ea512b1b9c5b2554a746bb4d377b453f31fbec3ff)
(br 185
(pk 5 13 0x1aaea72fa1313d0eab43eadae8cc437fe068badd6d)
(br 111
(pk 8 19 0xbc19e3b90dbbc7f92d5f05ac60dc246f6d9e9ddde9d31f8b242f2798e78b95d037b1a4b91daa237ed547d26c23646ef4a3b8ee13b1b916d35753abd9f79d1e790d9e826637958a5e4ddadee1c5dfee37f653a7a8a2129afa17e90666faf8f5b2ba7d38b241c47adbc5279dfc9fab78ade520b526cd67baf8d6a56d30f3903db22fd69acff2322881c5b1489853ea350a3ce7dff9a66b75)
(pk 9 27 0x197aa8751e6926ae9e8cf251e1774e1d389acd31dd751eea1befb5a69834be2e9867ef91abf7b2338cfa7ff6d0f72be3edb612bf4823618ff3398dcedbfc916bd149c41be287108d861c5e1c52e28373d6d319a334cc60d1e9866377b6c94f2a9e8562881a85fa3fd844e919875d0bec633dd15486338ea8a5c838e1a3cd11181a79633cbd548a49bea8f78a07f6c31b196d9eaa452dad5736fc7326c428df691fa36716a9aa231a237c53c7ec1183552fe69214fd68becd2df1ef91a986f71481b83cc7aa22ed54ffc85549374cd31f7fd3f6d9233f67ae5a946abe97674699d57b568566b619748ffffc5a4f45df2da31ad4cd8ad6bd37f47bbc337aa91efd9a6379cabf5447ccb5e55eff9ca8dde07deb0cdd54ad9954a4630688af74a17755f4b7ee879cbc0713fce58f0a3fd49c38f271d12150e834e86299a273c57d9f65e94c8d5b26c74f738bd26f361314934ad22aa5b489b02d0f1d8f71fb1e6b02d0698ef529d53ba6d915a4e0f1ecd034ce9191489ea935b9db269da13ff9aa61df50e07))))))
(br 206
(br 139
(pk 6 20 0x3b8f739dcd47c92f4cbf91e96f0ec4f0dc9adf03d3514aba323ec523f8d3f2388eea559523c8fe305a47091bfbce29c543ad37db8f68fd16fd238ae392f116f42b9cdf6332b27)
(br 125
(pk 8 25 0x1871bc4f462ad32a0f646f131fecefa95693f7533a4a6b9cd5f51a6cee777acc7bfbe2f7a23a00b9db43e07ebc0fbdf4ad8f5258c6931fbe65ad12ac092f7ba4b2b5a8c8d5a08cea955495edf3a8025a97ad8b37b8f7d316fbd9b2cd14f7f3d96f04bd55211aecf525363a093dc57095f3a579dc78a34fd5ecdc78de471268c1d8f851e6e3d855eef23a6b9ce7ab339a8afdbb66d693d7398c6bff03)
(pk 8 30 0x2751fc50d99c8e70e3b375a48f5d4d24d68b665af2792f05ead13e9829c2612f6c951d81d26d9b38a1ef1e92db7781cefc22da48ac93e489b339de07b14ad0bc4ae952b4e287456dc4fed1791444e56f16e4b915e2b5d37313627284ca6ea4d9c50b42a914511fd1cab38a1d34dce3854954dbab396b9ade6a6cc7231baf89a735f61c48a47374df3dd14c76ad34cbcc713d35748ff13bc2f5b3dcdd2a2ea3d9c569c451789f656487bd7541cd9eaffc3b8a26c94228d44c6544eecd348ee8c82b5dd4a2d7aa03ce3c7c83237f2f07f8b6c25aa3ff1574c78b1d81ec78f1cbd41c3c9fc2df168c90d6ba21c94c4e7baef9c28b6591aace9e37e455498dae8b6983d26cc16cf5a4eee71c5d7f4709e92ad7d9dd6637825c83dd4c7ff836d)))
(br 200
(br 125
(pk 8 27 0x2bf4c1694f4dc0eb527ee1dea07a3937fb139cf91bbdee77d3a959267bea33877aa373d52a8d9b24ef46ac7f446f914260b50e96daaef9a28cd37bad89065bade936318cec27f5f1ec2a345a07598df3a28c1be9abc4efb387d2479a766434d2b30377a9b61d1baa79df26ab7b8f48f5ea9095b0dfab2d6957fd9a73a09529c911fdf84f7d8ca849ad97fbffe6b79ee72d065786dea0663db)
(pk 9 22 0xc8cefa7115c8f28b4b5134ca78b0f0f69c6c7fa56458fd118488fa7d70698c9c455b27874e81b0743a095d0c6d2712025316476740d9c4874f4b6ba8f7f21d0398d567f139ea747f5d37e0fe713d538486c16834ba77f210e8b395da02be933419253a6baf9cb5340c66274797754d7336d925354aa2be8750e27a6887daafd065c8d515489d0e72855bf4abb1fc93694135d69434d7808af21ee2c635ca674659327649e4fe136ab65ae6baaf6f116b7c52af44639d390193b6827a89501bd355b22e952547de4e1c77d13d1a12ee2c0187d6c8eda52071b04c9591b5db2131b869335f6d1bc299d09c95ea4a3e9ecf9cad2eb6d169d0d80e3d462a9334e13ddb5af3715a0ade4feb72b7391fd75f06875375bc5b9364dde1c52d504e69ad8304f5f0f01ebede16dafab26166efab4659ce8fe77c213b9dde434ca1580ea416946510a3260fdc3ad30f5df637d173413a6eb6fb3dcb8dd90d4e8fb27b3498a229ee8518088e450f4a79dbff))
(pk 9 27 0xe3ad13a6aa471a174d6c56a2c4f5bf50bc18f55b6969d180eccd30313a8be2d2034ecd313fdf16d9cd3b323b871d4260e47bfb0ce407e4f537e19f0fc6e31bf3d3381a27a2c7e9fcee8fe9b6de5b5a56cd50719693fd1539c7ea5411c4ca9cb36c33ba3c47da9a7a126aba86a2a473748a75f50bd2c9f92c9e15f28b3c47a9671c237daa69e3196b08d5e4f29607ff0720ee212d071ea334c3c630699c03c7dd80d3f4d136c7f187aa581dc53933942a9b8b36d3c315fc613c1ab604dea5ed3742dfa27942453dc271eb9df4e23c7b9e98db6cad9e303914af068f7d779611fa1227950f4b68fe322bc849fe093dc0e3874ff8ecc7a832dbcb4b08ff3dd66e3ffaf85e1fde4bf540c67644f7f4783fc5c64269f8df835d00de8b37a4b6a81b364b47a667beb6698fd068169c3d19793f3554e7b5ef73c409fc42ae9bde31aa3ffbe352f5d191b4d74f707a9d14db53ff271b68ecd65d3744e473fb3861ae9799dc88a18ce1bd03413dde8a8e5485a25cd7db44f70780d676dffa5))))))))))
(br 159
(br 210
(br 134
(br 160
(pk 8 24 0x308ced93f849b26ead889d51abe3fc78a49b3e0f0150a4341f499f730ea890efeaa53f3384e04810bcc8423bf57789ba8f149d3c68502dfabe43a03663bcca0a61d5142bfacac6847fa4d884aeb32fa52cc97fe2dd2b14535ae437093fa367bd4cfd28d1117e3c8f0723deb52478ff52c3953a22db44db46524a13d967b628452d94fe151e225b544775710f8ff80967fd67c09ca77612d889fdafff28c8fbb9db127ee3774df3ccced2c70a523656bb728318f12090bb1da76c8f6ca1c6def4d69caa78b74d130eeeab9eb86fb9022f61fe8f163b481d86f5db23d8bfa5727b344c38bc2ed2f263f74ca6c79f14b6f0a0ec497c2e4a571eecec76d87896e7c1)
(br 158
(pk 5 12 0x308a537bf55ca6de6af2cadfd0198205678eeaee3)
(br 166
(pk 7 16 0x23db67af83c6a25ef774cbdd842f2827209ea83d6cf23cb1216b89094bffa09e31fd0ad2ef092242b15b85392130914109e1edb7f57642d1b3da2ee619d3d42ace47c48253a5e3b98e5cd9130cd285e5f37c94ce337f0782f9f92303a854e9aa6a273bc10cf3e3c13797f504f3eac26209c783dc610e7cd)
(pk 9 25 0x5271c08531e13cb61e6d8aadfb659cc7028532322cccaa2ee23a6e507aad1a77b38be236d479a60ed736d645b223df8c7624ef1fe27fe8ca7dc1e6a25cf04cd09581e7e1e3c49956628adf8244669ca521ffb614e9103b6943fc69dbc52db5d87d1f4fde9e796dfa6b7011dc77c217c4fb7914d313b7eba163b941954adfb480cb6f09655b1dddeda48c4ed11aed82f13fd00cc7994b6445b0efb449cb472e6da3d9c8dda6b207a52119d9e478933f6d510192963bfbbe8c2d9f221b513e84a688b2ed306e8f23cbd267719e3e6bd1b6c942ab6d2fe36c4a3c3b894796c5e5f339c8791fca72e9ec6987a753e8f2fa8c5e72cc94d9a613349a814fb097c4cca3296db6940f1701eee628f0999c7294b631c272f96913e5c2c58fef1ddbe6531963b4a6e785f775db3c264ac73effd21534b66fb48bc4a26f2173fb8ee57f0f7db33b1d1fc7043504c7a09348447c12acf0d45c5b3fed928244d86da9ff5))))
(br 146
(br 160
(pk 7 23 0xab3107b5c7963b55a6d751e7e251decb36d1717de40222e305a37e50b3c0d22b68b6170536dd460bb0a15f7c8d5a0b94af6be0f3649e15d78f1269e8462e34274f6137417f8b3dc6e5bc81af99155bb28098af8ae80c9b55fa8c4efd7e34da9a0a46a6bf9e5b332313f814bead0b9b3344417998f19189b6a5)
(br 90
(pk 5 13 0xca7317f684d328b0b8469a311a8bc0165c2e18b9b2e2f0bb2c79296c1edb)
(br 158
(pk 7 20 0x1a6571b57dfd1373ddcc76f112bd9467ed3336f7f2694412c73fd587bb79398b695d9e809566ac33f9f40fdef5098fbabc6734332772fbf7054575f36b93e84d37bc5bcf3ca67d68538e1494556397f1383204ade9dc45340e135f66d1a7f0320a03b0856288e1c4c4f42b96074df67aacfa05991ce9)
(br 194
(pk 7 19 0x6cbdf99c6fb84b2e1c62c6d57d32bddd7cdb07468fec244239b308b8c43de35f46b1c57d372c2eb60aab879f4cf346695ece7f0909928a95ef4571a998543d9b32eb642804442f1e32cc9a6bf)
(br 176
(pk 9 25 0x652db4a145ef5d09a7a690d0d980bdc27716f6d377f703ccb9745b361528c8d5b16cbd17b2cbb5cdbab1def345aac2b808ee7bdf8e2792f8786d87afe6cab17e2c1c2dc59e9442e65dab34a4274a1dd298b3dfdb2d99c2edbd8e22c6896953c9d8774d0ef8460b42ecb9771ed0ee3b774a5c62f47c9af4d36766ccd9eba132c5997270a71e3c69e77991d7ef9716f7a7bfa2af2e6a45a52bf7853080429b7a459c42fcd8526619ff76d8f70bf2ed537c236919b648742b6d6cdbe310bfdf1c5b14b6c55b29ad537db47a66c28f3bedeae3ced26eef12ab2d81589cdb1d3495c89fad8b677bd5585cdb83afb8c8ef522fcedc6d216cefefe5cef36c5916ee7a8ddddc21c60ee5e3c37ecb8cbe15b04afc5be32ab3bf48cbc612ba891bea547769613d718d76f1f7612467b9874d1e85270d76cc271ed479981e8f6da527e7ad90bdaa07156cae384db56093b36cd3699b45a495c91235de00ca280384bc2be5a61cb9dfa215f52512d485d34675b6d697f)
(pk 8 19 0x1b4da12bee3396d7708d86158f255681f04950989ebe7f03d5bdb797368aaefb6d8f563fbfdc53661b71f3dcb3ee2f7181cd3019a1a57de2e33ee5db6069388709c27b8a4f2eef4050ae5ad8cc4ada33c79b57cca1223c4bd0abfb6c1876ab4ca41fefc70bd6cf115638beb64e0c9b4f49f9a6be7a6dadcf6d8562fe93497ca95e6677846d56d5b31c51098518ebe8717f8cf9b4c3bda38b541dfe5a14870acb73433f6af938c7dadb32b8c66279a6727f0689c56cf6f))))))
(br 158
(pk 8 25 0x9f0f58c7814775dcef12c331318ef1eb226cff9493bd063c52c46ac231aee480ccfc0b7facacd7c72ec86bba2ac21313a0f9125f51eee419bbc4da823fc6b96b8bfba29050e1dc1d9b499d11b1e5f36f242f942674c9c2525e40aefde27d390598e78c3aecacc299d32f8cde45292149c53fb78c48fd5573bcee8fb9401969b4ed47cf56bde1c3f784f193bffb8a252026ad88acd579b78280a4e69591deee8fc7a14891f176af0049c575f2ca4b950a319a131e7b82584d4b59f69e3)
(br 178
(br 110
(br 96
(pk 7 20 0xc58c5eab079ee9a1e6f4257b958c71fde2571b8aff9ee0e829cada70a4783277e5cc20e6dc4e2b861a79e935ef55910af534ecf998d275407e51ea3daa0f13bc81d2cc5886534bee3497a8f92b444e63fe894a3c2074780faa69fcccee501fd4c631c9797f)
(pk 9 30 0x579ef909354a47d51bb9ae48dfc13dcfe3c5971bfb6a9f1c6949c48cb78909be6273ddaa672fb96c74937d760f1284d241e57d1a3ebb2fb48343dd7070be3da23cd645bd6a13d9484b76d351ffd3fde250bffa928f14a7e2c5de88cb8531eddbcbc4f7123a34ad269e11e3a7b734e0463e9eb9a324c74c8785ec217e93df8a2ed29239f1649ec8f4fb2b2a49770efa6527f7bb9e47c4f6a33dc76d2c2f51e6fe9fb8dfd3bf29dd2b87a16fef31b4e991f3eee9df3cfa2c93d80e95ddd71cfc57d51665961c4894131fca479281d2caecfe9f3d8b4ef8348efa3febd4598cfff34a9191f3cf71c795ece71be827ae47894991e77e5187e6365a2695aea565e097f4eeb512bd1eb7ccf667f5dd35dc6afc2ca3bb66277cdc6122de77c7ad5cbf8719ec2626749ad5ca1265775a6e2bcd16b27f4e2934a89c2aced3d84fe6d3810cb1e2bed5997ccf4a1c3e16712f280d6dc24fa577144c622733c484da7b3fb27030c9166509679e9f5c73e873fe1240f1585a4f7179dfaa0712cf98e0772d7b0597c8713b0b4da29ff21309daa12ae178967d26bbe09abb96779481ecc9faecefcaf509b9381b8eb2409f4e5bb2572da6573097ff43b3de385))
(br 70
(br 206
(pk 7 28 0x48fbc5e520f9eed267429fd166324569ec8730e2a7f43b87b398849ef02bb04c2754d3ca1f742f78c4d516578f0ff1fea4949b4aece5451cc0abce5851dca7097681d73bc6a07b198c90ed2c2f5337b68b47b5d779e22c2795ff24c0e89fd271ccf87663789234284b944e2a9f6abfa81339eed2dbe3)
(pk 9 27 0x4981ea10b7c5217baae176983e6799f1e49c085da7a214f58afea8d2a05e29a990ba3c4c8b467799885c1f40a6ec39b6599882ccf0107ca8e59367b692c942fead24043b8f270d59e8b9f3541f2596c25c6f57f4bccf12b3cbf360bc2fe365557eaefab987549bed85ffd10fae314b5edcb30eee9679b2c85cf34fb28f51df3c7670e61d0ada135bdf73dccded827a737690a6ccf09f989da65e12d30ed2133766ddd651142e57eff342b4da44eb61a85d799b6799e6bb71b7aa80b2b7759e650573c9ba19626785a7cc20f6bbd4b68f1736c0e2fca6f30f30be781d933c4dac425a6e2b496d8736cf503a63aa0f72d5eef95cc585a4c39ee075db55e55ed16d8bc577dcb678b3e7c319b95f6852c621137aa5eb7eee87c09630a5dfe50c4cf776da3c25aec2f579b94e52a0fa7cd48f01e4ccac36798c1ef212792f6db4c594873a2314c89079b68f2738ab69f3cb6c2e134f89c1e5479e6c29bdb9fd6797a2f4d895a6f9ab5aa129959b9480b103b9624e03c649b29b662cf4ca4cca2e3ee938b1b528f3ab05a642e1307d7ec9))
(br 206
(pk 6 25 0x4e498c263b47b94c38a84b1cf70f1cac75c8109b1dca8a7aff5a2271ef3ed2570648736c285dc6af)
(br 96
(pk 7 30 0x2f6b99fb7e6e59141ed36bbc4798934d938ab8cf477832162de9aacb577e0219ef30929ff31521daeab5df137a829622f6537cf9d785c47b0b8a813ee3cfd73d27370c4a5c62de2737c91ff70a55d3e85)
(pk 9 26 0x33c103def5f9a6b4a14a79f75db369623f3d64275b9b9fdd9bdb1644f60cbcca792c14d3e2dec5faafdd77c4e137af590339e3cd3e075ca870556dea62d140a195ded84f648d3ed357eecf29b0c56659e5318acbcc8703a9f1e6e4f7695df7bf713c2b4f70110157ea2d4985de6e5693eedbc906bb1fba6dd162e29379f09edb6c777ea97284d3f629261f694b3969849b4bbc1e8f25aca696f4f039ee0fa46075a27df3c55b724c1b6fbe6c9fe7b29a8d27b779adfa6acdca4b6b7891b94b67bb4b6857701064a4cf34d5e8521526b27b92794a7b6e027dda4b6fee49dbb968f31b6fb8db7dd376225e79481d12f8dfd36d4f2bd64afd36ca24c195983c7167bd3d370ba02d2798566e2cd33cca5f731969b5bf45acaaf4f22dddf9b2b3bbca9f72c16e30b8eeb14b16f7f5374289c877f72f0d17985ffb6d5e4b57b1382dcb7cc14cc39f703891d7ebfacf7a786ad982c1ecf7a89df77f4bdc61bf0be3c134ac2f5329ffc72d85293508072906b96e33e69bd785e17c28ec0e7bb4abc9be3bc8f744d78f6deb78539e96329373554206abf4c381f1dfd57b8dea27d357)))))
(br 160
(pk 8 22 0xef7fdb6118ed8e5099c3cff8ec6cb177da7fef66dc8c2418b1b6d8695a231c8c867010281c27c81680d78ef84fe3ba3e7a0b8f36816684f1336915e2068bc0a12276cb74a9b32b2d3e66267859a20e22d547ee2059bf72c6749f18ad33dc44caf6dbf82db14ef8cdf3012c4164afefb951b35790ee5ab426cf2f027af49b36dffc48aad7144f1fe138590f37284221e28d882d14a2d72c26ad4042a337092d9ff671f69e2273e6c71f7f1058a6e221c665b5da15898e6fc2fb3115371783438c046b79383f95f)
(br 125
(pk 7 23 0x14656af82e49ebd5c65b276f7c542463c7047aa57dd85f84ce19bdc9208c16750055f1e0f4d06e6f99c556ad53df2e17838be51b1e923c92c71f18c8dcf5959a64e31c903e6bba4fca91fb333eec7a263da4fedace8db3f2fbdf7a7b0b48bc0a0b1c49f9ee67cba6ad9a454b7b617e7fff)
(br 89
(pk 7 33 0x44fe45a600aed4665145b5b6c5958b7b3c0eb498ca6e6337c87428d7639735ffa053571c7ab5ca84d9584e11de56682b85c87a44ccd268d9a7648d122ad52b4e8498cdf72d0acaa72d36f5bc228f2f3fa167d18772159a6d828fbaef1cfecdc8543efd1a2d2c4ab5984cca545e115f0bccc0a3d614ecd08c963fa787a23f9eb38f3dccbae220527)
(br 118
(pk 8 31 0x15394d066beda4a14e91fcf42471c2c4097dc667f74c26a8d98d58848a9b7446337253fbfa1181d0040fedabd0118938235b128343f96de8a4cc332dbe6ab08e4c4ae4d39a15036efede03200bfa853f8aa685e669bf2c7a0497a6e134796d30347f93053ff7617e7ef509498460f0351f8f3fe613d6184cdd7cde2729a7a952f6902be8f5ff0a74a3cb6854dfee2e3cb1ef16db3ec90d5b62742abc0d3b)
(br 167
(pk 9 22 0x4b6e29b9ff4cc62898fb55ad7509b7b2e293cfff44d3fe81aa47deda699a6a130ed27503dcb5c45dac79e3f83da64f18ceebd2db5c8fc5984f7d51eff4ffc5202db17149afe9826dd1b727fd329fdae0d17c09eded365db5779ed50349cff95a8f83c3888ccf8b3fb4d236bb6828efda77898a225a61d1f6d8781f1ed53fd5991aa2f218e4cf76d0e5c05877f3dff3dc48f2edbb79dfaa5b6d99edfa8b0ac5121c2fbd38b696c1e0a33bfb10d43cab7e79bee5b4dc547d2321db12d83ed2a8a4602ea9fe498c6631ea9fc9eef3919bd35098734ebf409b4d3f149cb19ff440cd235f0349c17d236347d3f23e63ef3ff145f1230f3fe901ec51f3fc93098c768f678467fda6de24671b7e6882c510983bcf633876980b162947accff56fe83234e49b6ab1c387b4a3e31a3cf51f05c073c0d6e2d25b6a8cce20cacc6dd1052a2be54614da1327e7a3d670fff85f67270c60b3b692da3cfe852fb163267b08c71e0dcce77bdc637a13eacef33d42725277d98c7aa927f9d1ff3317dfda2854e8be7af0e118ff5e30e2f93aa5aecbc793fa33bc3c1369ab3e67f58ed03eb613ea9972909c1ee4f72f)
(pk 8 27 0x2938aef1ab0c543c26457a8489cfec747d5e7b1e7269c21a9f76903248ce5240e94852c314df46645ad93a297a89f816a2ea81e26f27af5694e9974cd7056d2f2a44e6292bb03da5b746331c397bc8fae470eab17e17ab473c2f36e79c8a7bc77896cf7028a57c4798c3c636dc9196a74d72a0fbd50a2f978637947da5b61e87049fd14e5016889c1a7ccffff039ff9ff55a2ab156d089d7d84d3d747b5bd3a03e3c77faabec8d510981ef4d73f9e84e1568f7725e3487834e5ed49b3))))))))))
(br 198
(br 134
(pk 9 33 0x47cebfa3ef247bb8fe8fef6b8a51a3bcd394277714a0e10aa7e41c3e5a34e683d66069db16d09d057c9bcb1cb7466138edaee589e7b8a4dd739cb3d281f8604c7d689d9aa8b966e88552cac664aab052ac5c829dd21fe8eed8ef0aac46643ad8ab62036b6c5ce0f13dfd67a3de48f07096dcd2fb684c6617c739dca0f3aa3dc77b135b2c42b6dec35ecdd72bc55a172cb3fd4126387cf976448d09edfd1a43c2f8e653bdb0e32d1f52323b34fe84d9519348d37b7f4c59f52246df52b618a2dbd34298fe48da5649ac7032e54e965c64ba223a290a60539d07d16b1e1d01d05c6db7b1d864a59198df0e1f3788a3d9fa60b87985f1c8eed9230043dd0829b8dca4a22b672bc7d40ddeea3242ce991f347f92e677aa4828107e916f091d4b7c4bea31d235b3ce120cf907682ebe050243d042614ed4f81e9429d926f93cfa8efff086b48240a372da19635678989022ebf1d23d026eab456c744b6885e29f2f91feba203ec426d706e6e9520afe853355af53fb0c44674a21852098a1cee86da22de865f30532844f6914d440f0be8f7fd1f6dd4485d11db492307951a919f0b5cdb4a43af746ef9acd890ecd123cf6d0990e9f274b)
(br 152
(pk 7 24 0x1a68b5f6aa2e9b6a1978a8daf8e5b1ab9dc9f4d71256b485c11caf64e07c91e28f7982255120f392509a35cb13904a8b7ce4156e9d487383db5c82d3ea6f04958e45059075c3906b1d52130385505e98d2952c0fe31587416c3ea4a90b157395e9483a625e582966e72a42d1e920f0ad1a0563b5dc65b25ab545ea17)
(br 146
(pk 9 29 0xf44ebf30e78aac5173987d406af9d4f21e13a3c2761d536352ba66139c49fd1f1d17e0fdb0ac2885dfd43af107b2eacb553615a3ecc2550f8d2343b093d7ab4e9cd23cbef9e3b139c1e9426dabd802b9deb6d7c2fc770a8cd307856ee7f138368badbbd16db7381f4a1496d5bc3be29172e6277e15458701fde39c8b9743b34ad8532e4e65e2cfe4d7a5b8f1de478cbfcca668577b54b6f2db9c94c4bd9397bf516f5441905254f7d577b613103d28979ccb926e6afcbf42db0b65372e6e9a6295f6b889f55143ba46994894e30f7385daeb60ad882f845f28c2477eb471bcad9ff69875642b233bf6b09e516bd995b6dabe6df982e877f62d053f31162d9a148de69b8ae35b33d29ddae7d047b4fedf17c54fa8b61f2d1dd0a1f7694c7e3abbd74d1615bbf619fc51056546fda5ae8f638151a59a343d169bae5ab4f569bcb96339a4d727d679284db66e36ca9b9af55f6184c24ee936c2159144e05544c44da35455af14289e6ebd584cf56afec852adb318bf9eb1a3fa54b)
(br 158
(pk 6 18 0x47b9ce7276391a5fc2d3098555c29db35caa97bed7138a8558b9d4ad0aab3dda46ab56df19a4796b9426f263528eaa28758ec69a2968c9)
(br 178
(br 165
(pk 6 14 0x1b4e20680d26e7c7897fd7fc0ee73e89627d5049aa6a072da3e7bb6f8c856d29491b62d0a5f2292c4e8fe525)
(br 219
(pk 8 23 0x25949282702864c47256a573b1c2618ca7696c572a6212ca66c74da96ae6273ea9f51613093e61e14adb1dc65957b963c812ecf58daaa309a68963c81508ab8dcba22527268c69b1ed263a3c9699528d33b846179f9c74a96c89194296b626c79374a625b02b0c328718ce79a05a5231d726f19e2735a3189d29a9ca7d5682d374b3076781a4ac718f4648273a11b72d2836b6135983c737b2f6969421ce384e6e13b14d09f0e98ae4dcdfa6ee3a51cac853341663a58bb676263c580f291227ed236e325ad8e7dad507b8d4202ecd2d0c4492b4d8f8406ab4516bbba8f796b0da4f4941e9a73023976b4d6626059585)
(pk 9 22 0xcf1b09b1dcead0ac57426790b8e620b432f9c74e284aae3608d898f377428b61c3cfbb971b52daa92a136d9e6339497384cae8bd132bb7e17d2c166a83b9c48e5a59cb6512ef62513432935df73806b9f7ee398e8533da535565705a5af8951d923ccc72f94c3161d17ca34529ca4b971e756454d33dea8190d9a8eec9b942bc9b0e729a9a5421ae884a6ce9c63107c9738c38909816b755a271958ec2ae38c6f9607e1873e90f61723a988c4a36663cdc22e3b4b4d9cb5b164145bcf7568415d8f47e622b4b110f372484dcee2a6e6a4b4e7274a0939fbf9ba6728ae921e457d329a041654ef05b44a3739f58e0f92450a6b40b12d8bc5ff07b4c08c6e726e4b4b768e5a3e315c52e74320dde2da9b8a261c1e81099fd28a8f989939663fdf302827a2ef2f8f71c5f0996566e56e80b024536d8a71950f5893a6e13a58f24c51f38d9e625673a6e233fedf06fca7e25a2c55e8ce163d123de35ba9)))
(br 160
(pk 7 24 0x2acf136bc797512d81a1662438620b2557d46ac624ec764672d8fea7af1951ca60d81ad971abd4a63fc4f52be49b3df313b648b340bd731c4a27b896d46b357e8ff714ea454989894459a2e254d0534495851efe33e3dc65f0f0b61e0543af556bc436d2dbff)
(br 102
(pk 8 23 0xd50ade8f4bce0b12369dc47fb44234ac37aaf966d254e58df957cec7bd9a7b4f991129cb5c14c6a2e2f6691117d50359f24124e8a28f796b233742361915a2134abd88807d5254ec96fdc31ea98ed5e7153b84612db276f6388ee0e236fc49dedaedbd9e62b89158f341b0bb6ce71a8e2ffb6f55b259dedae2263f74319dcb9ff2a7ff3c3c47bcb18dbd26efc73e62e779c40e9dd531f2b12ed97b124e96654b6af08c6b971108f75e1c53cef28c3d868f36de9cee9e94c7158e5eab74d5c20b1234582db26cd986e49ce541773cd31f68c63752eb8880fd5035b48699717bdb0e496398fa6a531fe07ceb6be8b32f62e5f6b92a3db64742f6a8b4cdc532cea259c28d4667fd6c85268be39a48eaab4646ebdfa1)
(pk 9 32 0x1aa3bc7e5c61d1e270d191723f684f6e1c8a7f528cb5766906c9295b6bb34dd990e47a29970f12dc4869f58748c4a2732faa45098a81963273af855c9cbfa88e86fd53d1ab0ebb2521c0b84e71ee9455ea70eb61a6d1478d72efea8cade0fc99cb72997b548d424762471e7a8fb445bf56df1b5c8f911c6be8f116b85d85e4cce34791e17511970984bd755ceda072cffa7d5d9bea8b5c0a5f19934be447f72f1f0a61478f72206566493326f189c79d5636d8742fffc7f2157c0a278deb5d33fd44e5523fa9ecdbb7ed50145687528e4fed3da34c7fa902a592157be63349effd5fc643ac33b9fc4f37d6fd3486a285be30b7714a870666ea5a532a20f3748a0745af6cf23bc6230b71d127d1c97c872845537090eeb8874d294f536465c6da7d170c69baa3445f2a61c1e8729f1d3e68b6df8b60cf42019d36434016dabc91b44196e98dbd3c92fa8751d72dea85529bcb577fd0c71f45b450aef3bb3643a3a05a1f0b914067df6b9fc7f4a7cebe3f1cd51cec677bd69558decf1eda8adedf1a9fd29f5c5038c6b5e3228e3630384c54638fbbc630f38ecc63e738c1f0e88743e6a147143dde3c2de7bea09d280a2bc784253e71e1fd79d))))))))
(br 192
(br 158
(pk 7 17 0x4745272f1c5fd573a0989de37e3dce395f590a451317388a089c23b748c3c2dac74114d586bc7acce8fa2cb16397c45a507fa6b98b18639d0d9e8a96463cf23fd5ce22123555b4f189697197d56a978b69f59ef50adcef27a0d5e28fbfebcf9a444a36333d64e5df9f5e212f22cf7c9)
(br 146
(pk 9 22 0x5259890db66bf05355e381a5f8ec45174fdc6437647a0a6ca8c7e2ffbf0b42fc1bf5f91768e9f56122aca7a1f90d53c5b55e91448f59a8c52ab0f006c79b3bf5b4bee3038bf2a2c8fd949c9b8f72765c8aa9b63b645f9b2f5c617038df8bf2a0f8a27f47b284fa4cb8fc9b853078b60a1b83f6c9f3cd8eda46a296b8a2c725507c69a4f42e0dc7a74f056d191c783ba103bcbb296c86bd4f4665f919a66dc8c229315682571f3586d24a0f16ca2157f0a4e2e1731d1bd4627349dd1e47af91e27692fcd0ff395b23cfe7bbcc59370c8f7d2502ab0e15a3c168791e0a1317d46c3226d5e7b8d427ad1bf0ac2633a5078bfa4279a7337cb80b9bdc6b64d16f494853a22d8a4510342f5afe95375e2da6c28b65406a3d89468fab1e416adb49a4190df864d0f58a53c0e8f8fcef3b9eb0da2875ee2d98a5016c2e1166553424522ded1eefa66d7dfd3d4dda24ae71c4d04af8476846d209bf9296c7f2daac236886fc83e3aaf17cde273357)
(br 140
(pk 0 0 0x0)
(br 134
(pk 8 31 0x1de476cc1ed7237ef1447133a3e0761c72b4e67e1316c4928c477130228d897633573ba363c329063dea6337559281935d503e094dfaba5fc4e697799c760f3dd867739dc8b624d7255da157b07b9cce3b8f1ae5c07a04e4730494ef7f54754243faba1d310aceac3037aa629f83dc81b67242d9efdd677b62434668f95c5e4fce4fe11b4a48eccacbc75b72202d172fbd58e4d92291aaec5b0f51f90ee0f73ea8b7bc5529f89c0f12671a994268f9f00f379a9dce4ef3babbc9fd873a5593e1ead2da68cc0f3533907092b5d867f18917992423340a2773a753281078ae6bce9a66e8e83d258e2ac492529f7d0230947d3f568bcfa9b837038cd8eb38f088d4ca270799c23095704ada7d25a78c4784fde028da68d58ac8818fcf)
(br 197
(pk 0 0 0x0)
(br 178
(br 110
(pk 8 25 0x751992258b679be2892d197c876147e39e631839e61445d118fa67c31a56a9c83dff4f9d7bccf2f39d9d562ca17d53472fd5ae4e4784c8f993d1662d0a73f912948959de254ace49160a39d50951626673a9cbc50af0e72df30283ca2145164f89b1904e97d7364d4cbd4d4630279e633fa3c5bc0d1a826633f9e9be9f8b4a2f7a8f5cf27265ae297af2c31b96e8276634b93a8145e13a50f31d9c279a7ffc66e0d43c8f0b41bb0a05378ccd96724e445f56222925862ddf91e95ea1ab11c6c5335605be443e1a7d3594c7329baab4d72c0d4781c5ef538a4ad29a5fe31dc1b81b92bbe3f44375952d28ffa77a8451a5c301dcb08cf3d132757)
(br 166
(pk 8 23 0x16c8e83bc6a105e68e2b6053ce89f7c767836ca03e2f6932a567b68b0d8706c2deab8e3ac33babe3c968f22671b3e5c1ee7bc674f25ac32f8b6260dea98f1ffdce361e8c37bc923038bcc79316dee354799c1921d06f548ebd31d9c7f71b650320767adf8bca4b3718935c5b9be12cef8149697c7a26f63c8db8a771a9baab4d1781965c27fa19c4c9c9fab46ae5c5d56c2fe836be0657b14816a844ec3f5)
(pk 9 21 0x8f9912b3cef52cb11bfc647bd0b3eaa79033466e3c5106e7b240b4df7991f862c85dc88fc7dd9a43c0ddb273838b2be050b9bebb3d71cf816b0ce5e46a7bb48de7185ec61b9eadf32f7694e5916b1e382533fd1df2499594dc9465daff816deca9f54d3feb36b82d6227618e1c3c59734622f498e025236559771de3c1b99cf779079eb8ce56c122644a4bc4cab243b5c590dcefe6928a959c305ce75922b90bcc6d24a5b1443c4398da4d21eefde2129a5b07f1c3ccfa6be67bb8c956413cf7a99cc3bc4cfe727af2c51c8f447374f8b6639ba4cf71d83f1d0d72ecf2a6b4c37229fa422e381d6798e5b79ba130e0f90d8b409cdf369445a2d66d283230e5b49bd99bab4d03cc6b53d393b978933ce2cc7724741bc72d99d46af42953ea139b9efb2e7132f3f023877c91665fc9c978e7cd93f3709bd42f65fee079a97b317aa689d529)))
(br 110
(pk 7 20 0x6387bebd59e2b1ead691891be38a2943fff41a31d2b91283ffe25099f708be0e1883c2d22815e2ad15d700fab34e29f431f143d36498e63a48a85a47cd0ae5dff33e8cced231bd5abdf1bf8c7547cee7f099c9375da45f2933dff17b2b15518a237b487917b4ce13b4b8d29c66325921b9569a9223d1bf7a3e7f145ae27a4a5c3)
(br 200
(pk 8 29 0x1b55a142e15ac642f4ad5108c369347cf9adb4a1556942fb6f9bc9a9ffd08d1f2f994855b1bd2529fd0641bcdaac6def9ff50d17c14434bec3362d1481a1486cdd499fdff579a477c0c8ccda0a39450948c4af1374c4be0987d983464df7d23eff9e9c97c31d991efaa5345aaffe8958de137605d0dd923ca81c172523e6ab75c72f739624c23170953d92330eb5c61139a14b748a0b9537e838b3bb35c1d8857fe33ab5c549b77e50a69294f5f1c593374c6d703ca836fa120773aa3c3b44250de1bb18d85c5b2a62ab1eb4cd070ec71f0b49aa37fd5615d39e06ef709e3)
(pk 9 24 0xe304f0854c217bf9171af93427ae2688cdc5c7b8f76971754fbaeca7b8d6c2aab5dae24505ae85e49ba4ab632d9eeb361c4aa33afa501b93cce4df7e82d6784d6a3d2d8463317bbc171e378780aa639b8499b9348cdc66af2e483dc5f55ff291ff0e3baa0689df319d252ab45e7d0290e4512b11136120bb3a4da1d77e036b42d26e0699ddf87827b4d267e31145fe3f504da4d2b6ea310909c9e131882eb84e32afb5c1e5409bc9fe3b374ca06fc60f4dc5431037f9b0e2a4383c5bfa161b455a5c49c0b343e61f0961da5aad7228bd9e5f3eb8ac2271514b9134a4c6cd8a113f491e36276b784e6af37bcb80bf7e5c8f050cc88e58163a8f35452c3171b1381b2f98a51513b49e495c6b6bd9c627c27a84c5c330cd8d7b53c4b861518d2b91cbe824c2719a16f369a0f1a16971466feaa209f2ecb461a9f4e37a388ec4eaf65d86778f9b862fea3c767747c33d26e91e4ebdb8e6eab4d4914e7ff7)))))))))
(br 201
(br 166
(pk 8 30 0x2f78e26068bd717fce60b09ca814d915e322a2d9777b68548af9c6e782d7558567d0b8055f0f16ecc5b729d28cfe098cd5af40b49e72198b84ece348bccf9ce7ab28f6904f5861e023e72cb51f39ce70d973bc4c6f33891ed8bc8ef920cfc11ea81f47cf50affb543f0ac1d27fc6b6947f3bb6b116cbed53aacc66450adfd323c76bb6474f2a3c3d597bc33e8885cc7258e8fa170f09c2d26e17da13b98fe0aead88f5463b569282d646da47d9c253f619dc7f5f07a585e17c7d56daef0999cab2a122722abce6c712c5f0a4fdab3a4e9ac18f)
(pk 8 30 0x4f82503320993217c4eb5a68cc68b49902ab78f9ab7b915bd9c9de71039bca64ee38cdc084d980a4329594136799c258ed9178fcf104cc8cee5ce4a256531e2d6c4eb1995c667079eab5f481ab2042b7e7d5b12542899bada6b878a2ab155ec7d56f0379ec4cf1f8959459b318997bc4b44e2abe2567258c71c8b5b1fc1e592fb68904af3cfc38f26502da13569e93acd8a2e74a6a892bd6cd5788fcc72504ee57db21e59a6594092f05e054335b9e960fce41bcda76ac3569e331df67e080e6600aca1fb1211c8c47e4447be705cc9d697be0951cf86cef636c929cc0579eadedf618262c13b46c9ecf98c943d715442a89e8d09f56f82be3d1739110b))
(br 219
(pk 7 20 0x7e084b085c54441647b9f8ce335ff3eae2330a9bbcfb4ffb5d05de454a47b6fcd5c6dd75987a3425d720ed35cabcb3de22b87a347e02e0c0b44258332151da75043b2281250fd664aac42a8d730b20b1d8ab6d9e1373a649567ae4ca59ce7dce5b3c67d84c722ed82159041e2e63a7df466810aa738920b11115468ae420b39b9)
(pk 9 31 0xe605062fa09812f9292c451a2792983f794fca8b3636317d4e84244efd71a8868915458280563712bccc2b20b9c28c7e625b28410792998a2cfa31a8dc8c40a993d0053f45e10989f0a22d73292d984dccda50901b028d6d478d5340a8b856de5fbe6331113c424a64b6b9949c03c3db2bee590d17915b4b607b746ee462881da454739a8d1cc2f56e325807c7b30acab7d253094c15170a27b5e7c1ba279b98cccb8e39f479c72517d991ee7314b432476744bb43b12f90919d6cf48b03b238f31ccc7a5e2255b9c1effb230acf4c44e960931de9debc4a6a7392e9268971e63796939bd896093380af71c27414a31cb824cf372841e41639539af82533053ee2704f055b0fee7a317dea2d21a7d12b16b9aa1e25fe8673477db8e612213abce9e6fa3d26d7b7fdae6cd582d45a59ed4d21a1598a58670cd447a77a7ed78f9d8532b63fcc0d528aa7594c9badc2f4655c47ab8ae59d59718f3ce117dccb3a8a7e2bf79ab3e35459348c2b3c5772d70b))))))
(br 165
(br 198
(br 154
(br 166
(pk 8 24 0x31d8ebd8bb8de66bba5ef8acd8ccd62709e8a05ab7b7f144e3305303a146a8e8b914ba471b1f41b6de7be381c895ecbba9e2e32a6d23a45c61593e1dfd7cd4a636f17114b5975df388b1edecfa2e276984c55b48b3e4d6173b908a4fd9b4dbd9792498e8f4a9befb36b935a69169c0dd38360d7c19a7dfdb4fa2ae701d39cb0b997b37d5617738de63ed17da6d66d723517f08fec20a6a88d51d9721)
(pk 9 30 0x1b2ad047248e4a13539e79ce79a3963e090527bf02d04b69a15a7df44dd5ea37f4b2cd9141706e33234a2e9395e67e2bb12c1db00776d8574b68f3ddca8fabc6644820a6aab4c8e5d6eaa205e8d51554be0745109a9cf4956a0737d0ad3611982d057e3f82cd9a319a1d3d1746b967d36cd0ac36d337de5760b0ee3c0bafcf95e8fe2030be470b3e99d4eda4ed96119bac19f8bcf391f042719b59a8bac2da9f73a9dc6e62a7193b6b5569dcfef13e986b62d834691ceb198967cd14520bd0374f838b734e51ea5c263cdc3551f3994dacb53f9eb0bec0e5f9f49c545aabf0c54765f9dc0e454d32efa0622a351cf42c0b6d1530c686636db257391015d345590372b9b90233ef291b05ce366a45c0b88c16834e28acbf1e60e0342e0747cf73ad5ee7368ca3cbe6bda615dbfa17ef34d3581c3682478bf28566a05cedb6a33f9ebc81c7fc3958fa119ee17358e29a72cade4795b47d34df39139acdd2fed1a9fc2ba705cd51b3eaa44ecd857a605cfaee1302cdf3d350ace5348e0081c185123c5c1bd7f64f5a67d0ac26db3f16054ebda8d173bae5f30989cd3359ebbf098a91c4ed95f3bf9a158ef9b2521))
(br 134
(pk 7 28 0xbad3851992bfa3e1b06e1351aedb48ea761a7e28d8909ee35274de291840cf70db108c2e1df45a22cadb4e6924b72cdd7be7f8f08f11b7f3c314a928f2fbc5e8865776c8f129f08512c37e44a8c8ee70145d9ac482544bf7c7bff5ecf2e462dad7765d8acfe0a9c7064b2486cf8fa2e18cdc202fe4964e19867f31215b)
(br 146
(pk 8 27 0xe3e59ba591ddb7ecf35772d267d0ac515381553cec35b369ce6b5bad0f2e35f3b98772d5fe608d9e2a35539dc0e593eb7c7d69ab45c04abb0d6dc8660badafc72274716dd604622136d2936adb0c577716dacf3738aeda2e2df19b4ecd315cd17d5505c4ddaafe45bc30ac0a473ad2c3b26add59b4c5b6e535964f3258abf85b629b1a3b80af5a6593fb6cc4d6ab13b99a6627745aadaa726b34cf41d9e173e897b4132a317f18bac731a3ac5f85730a4c4eb47c208c4e9adac33fa5)
(br 158
(pk 7 31 0xe4ae3eb16d519347f1b66a59368d5647570589ceb17d88bf5e035915738dd49b9857f40a65dc2f28979ef1359fc0d2c9a1606a349aba9f26bcc0b35269fa03d506e4c78830569aa4faab09dd62fb17f49f591524dc98795bee306d9e7d3751a136d153ac525f7282908d1f9a0dcf1e310aab84c2aab5568d5491c5bdce06734edb)
(br 178
(pk 9 23 0x2eb0a2bdf23dfdaa3a88c8d7d30897f4e523db20cabc323bfa7a158d6f91f46030ac794817b4a91bf1eb1426473f81a7e7a2df4e3130e9c16e52a4badf61920df8f0903bfa2deb5036dd5f18557c458d426348f06c72b57dfd6a9e526119eabc6a1ac7e9a8c8f2ad15ca5218e9d38aad5b4cafb412275697c0f8e14e5a3caef9a6edb036391ec4be960d4866a4fb288dfad08c8f0667a9d7ce5f38c3b749c269302b6b6d287cc1aba2c24e4c382d12d136c3285ca45848ae53b4125702af8a12717f4dce47d38afc622995919bec2fb30ef98a4ba47c9d2cd0faee75b9d4e034a9b2f0eefc3e9bc9c8e81965f2b0fbcbb4a7b532bc230efb57164b562947d13f191d742bda6e0a2fa5836db93116ee7bb6a9d1f114237d2b8aedbc63b8347b86de9c7844b1c7c893df4fc95263faea299e942ff91dcee56c8b1d8e577455394fefbc97cf293b60716ed45b119e81bdbe328e74962da513f7747c260c7a4b71914550b5e2281ae8ba7a4ebf)
(br 112
(pk 7 23 0x23f352418bfcb4980b4a172ce8741b728ee392d31c9e474889cf292d654c79cefed39df2ae2988b8639fa476d031731068be629a03cbb6ffe0b997733e558ab6a4d35ade9f2ffd8fa9f65d5fbba1490b829a65f3381bed56a68cef40f8cc8c51c99918dafa593e223f40661d740aa8823dae33a15fe7)
(pk 9 26 0x174e51e2e8fea76212429e5c62a7b43a2e53999fdc203efd1749ccbcfd582e47b7c0aad45098c54e546fed238ffede9f5f1b7ffc0e4461ab1be2e5bc171f15f37445ff6385c0a9323a3d85be9612d880f4c27ad09dcbfe1b206bebbee584635f117eb5a6cfaab43a059f1874cbffd17e9ca7568a48e0555ed0f45d5a546d724b227fd3f3b0a05f6f65dfd216ad3a2de039f7cf9c6d8f2ad3ead29d7dff23b7c25b6e7e365635c339a33543722aecd53b94a172e14af90ab55d17149ad3a06576cfd323a667a038f0f6150eb6556051dbbf6d9dd9ef98be52968f891a3f69a27f6aa2f088f613f91c9685cbb4c8a9d63aec6607fd1ebcd382e7cc0dfd4331bb68bf7529b2349b32e520b99f391d739109787fe61e30e249a589da622ab313e95a2eda2ff18bf84adc324ea91f8f33c0cf3aaba077d7c0dd742d23d4625e12e9d3c220ddf80c4608fc9fd6a9abb84587fedf0fd34c88be764b71a74f5b68f86cb7cd)))))))
(br 192
(br 154
(br 136
(pk 6 17 0x369097c545b47c16ddce01a572fd1a15bed85945c0bc7831cf1e599d6d6b3f98f3a8b4dbe6cbf2088c7be42b17f84b6af4a614d7d2354f76073642e07e69d6e7259f)
(br 146
(pk 8 29 0x3d2d9c65bf7c23791ed19e8d4c3a6b6ab81d3cd1afe77429f77f45e2bd78511b3e8de396d0461f76ff70cab6378326d222dbfb2b923de3a08ffa4d8503e38c35b591dc7717d6da6c545fb4f4659aca6723bbe8d57e0fe1f772c9ee37b2bcb854ce7775854be756b1eb98d64e0385c268d66cf451328c311353d1ddfd9b5582fe4af5b2fe48f51ad5039fccb8e591fdac7f2f89eab098a27ae61de4bac5f27c20d48986b67acbb0a5014c2aa355215b2b1cfa4359b77e7a3bcd35b2e27e7)
(pk 8 28 0xb891e1aa7c8ae44ad3f1c96f9d01b241f63e6c0b22c5a47ff472bf2bde4be5ba71646d5108c4783492d90d2211fc4e5ce8f538ab6a8d8e0d49c0f85cc0ff248e75f885aa76508f826d0b2722a6aa2a76b0fe1591791702e5d0b48a6eb0d1a1312991c224ea955b6abcbf538ab9cd653b9be8b67bf183611c8c8e936279fcda4417757d66c17b882e7155e3977f67339179fdc448ef1be7343d114d17dbcfea7e7247cb926745b6b0372d9dc2358a9f8ec267a9d5da3c4ee33583089b3fb68bf938c33e28e2f2722717d38fa4745d9761a3cf42603e365501ede0bd5bed3ada9f8acf82e8a7dbc88bfa3fceb2e6735b6836229fe32b5b4a8e3ad689ae69f3a75f57)))
(br 158
(pk 7 25 0x1cbccaead1b614840e37a0b9ddc077f47d3a51f93686785642626769ff0c77cf085e57d3e17dbe2e9fc520dc0e3b3df649f1190a6613062ca387890939d4eb14b646f03738febe8247032febd7199e058371c7899273adce62130aaa915e7e062179216b4fe4739a7)
(br 164
(pk 0 0 0x0)
(br 166
(br 112
(br 200
(pk 7 18 0x3906c2211c42e10d19fd5e3563adbddc7f61f91aa3622149dc5d1f9a22904188b0c1a79578c3bc8b9fa0947f186fb38373911519ddf6c28fbd38bff0894f793eddfbcbb825e9b5cad4fe0ba3bfe5415ab519ba7ad90acc974da2e51e182f34ad457fc9a8e4f)
(pk 9 27 0xb46713706fe756dcb8a13df2fe5c84f24fcbc9baef56373fcdd1f6d0ff92ad02d9a6e91c9e0b82b9baec8ef7d1e540b5761367a26e08c853fcb86e108d0cbf4674dc55841561c844dc471e632f7c174dd255ef7c235d21426c61210d86e97e9eede66c21e29ea3effaeffb85e7a2a2136f97be663f94237aedffdfa26cdf0c0b8ace9eefde2865b2ca6b8a2d14416a091ba84c3cdb91ba1cd5b6455d0815e293663973d77ead30af83ffee3fcbf5051426fb24262828f265cba133b0c9c06f2670ff0b4190ce9247cb81bdf3de311db51644e28a9144cbb9ced0bde97c2fd52ad88c7fe391f81b898563c63c62fcd1b2ad3921154d7fcbe5d7f1c87f86d64585e48c66198fc4eff8304f8a4c889ce550ce6eda5f411b42d9249e30a5c654411206ca61719d51f339fcee459313275397d3281429e59881a49c932e3f07b84bdaa11a4b0c4e074191acf59b1fa06f2af1383e85330a427d7ede1509e321fb))
(br 98
(br 210
(pk 7 20 0x64666c4fa8f7dd3a294e9d95e5f2e8f3f84d040e0ccb96f2761433932087e70e2211bc81d0a939b905c6f34611c23f435d57f4cb9b7231dca4849d3bf03c8d743dc8e7cad18cfc3bed2ae338e08182b32da269a0320682ba9f44d9c62a5f09195fcee3f4231063cf779a70ee42527181910c98c40e5f29ca45f2a7227226aa7e0cc2a79d089fd753fb2d)
(pk 9 25 0x32694f22ba6e8dd78f191f7c2ff8bbe46328f0b4828a622f950840d6a7737ee22da0bcd0db923c035d54bc4717f375e4c5ff278dd0166cfb8a112b66e172398bfef24d0b44fe3e9c0dd943f86e0a790ba9c54c7546ec106f0622e45d1137cca8212475a9dcfd105b5ba0b5359eab7967bc21bd1fc66130bd21bdbdf1270e47034fde4ba65145b423e888c227ae4dfbd08de5f142168fe2a7a1bb8a0de1184c8ada2af7d4a6e84e1de416bfcf99c74068f02ebafeda3f447a709fe48f7be2a15af9fd717091e0dc16f182b4dcdd08cf7e9c848f8b1ca667f2e38c2b4e06159e2bb97032f7c669f3d11272acd910b6cc84c0ab4e297fc26159cbefd7c7e91faa154517c1b8c452844dc424fb244da4db12ad1e4f02d4c8de50be6ff855ca1a6175099d1c2c8eb403079a0560cee8f7ccbe8f98cba11fad551bc9d48abad62e81de42605a6b47bfb8c9f7278723b6a8d6af7d5ec27aa79d))
(pk 9 26 0x36f066cd3b3f0c474e8f84c2be47645031fc1c4558aba0a4845653975f6ac3fa9eaf686cb59981aed5a38af8526f97754123fa3a936ab8a356d3bb7f09e4bb65c771e3f04eda5f6f96f7fceedbcfad51442306dfc0d1f3ab0e278a45429a70982b5ee3c6636f15a3c70865fa13cb78b8e5c745474f920fd4f6626eac56de0a69bbed5a5f3d09c1c8e61ff9123a15410ad586c1b846da2e3f412424708af844eff603938663fbb8a42516226b0614d38da82ee271c4be1f8cc6276298f1849c2e8f7a2ecec28be618b85f77fb228b0ce477ab8509956251e42bd31d0d0290a545bdb67cab3d098ec0d053f716f09188753b4ea3f571e9fe32153e22174fa22c73470b952989ec8c5cad928f02f970d4cc442384f413921ac78ef460ba3cf4273e0bd7bf81688b3cb5f2ffbdf51b09ec9b2176861772e912de61a2cdfb81977e27113f819e908ee2b49e1674171105c0e42ff86d3acf4f948138fe317e9c9f8f9958ee424fcdce1d9193f321df1bbef843629b2d1981fc313c5c5fda4f93991a669cf3aaffb8ce34761478c31a8b8de6b4dc4e8f19ae9840eb50efb6a6524ee3baea3c5261ff916fcd)))
(br 152
(pk 0 0 0x0)
(br 178
(br 151
(pk 6 14 0x1dfb74d78db63d76a317e9d5ac738e48a308d4265de4b236e36d5b0d4ee4e0dcd0bc6b7709cecb6073d4d14e1132b606daa70397d844ebf)
(pk 9 30 0x256d2f7f6ca7e3b3dddf99c8ae7618d46b7ae3578df252bcbd0a11a6e25674c87fbfc7938f68d242f2759d5aabc2176b5ce3577ec2c371cd09b9e4dc34be48f558280bc9586993d2737e3db4a102ab5373d2685793287e934e36f5652c72345cefcf33471d4c78758f53b553a626d9e7b81de4ff9701fec433e57499292652aa4cb16ac8f72d26ffc8e1386b1e797751becb79f67a11bfef20723a69786b2f1ac949c4b348fe368e11fd06a792c459132368ddc56162cad26af5b0ba5b62356d23a9d16a75857e08649deb2e673f9ee94ba6eaadb257928374eaed64c3aa13b3e8db4c28e5fa685f4e55c90f5845ddc6e8308a9f8d87ef2a713ad80dad831ba1b9f6c42ef7daa3751d9eab6d619a34e0bcd29d87c530c0d4fb72972548cf6f4764e255b2b5ddfd13f6b65cfe4aa119e74e3d2d832ac5c5bf228d28edc80eec6191cdd0b44a954ad2dd38b62e71674476254d593334a435d58a1fb72cdd165cb1b6502eb675a75fd2a69c070724757395a5694a53163aad35242906ea56dfd3cac81ce725dbdf88a4ebc989c939dcb64cf142f84791b03a691d4ec22fb0bd65c7606bf8b))
(br 146
(br 102
(pk 8 30 0x7d0acf58e3e9447bb0e1bfbd8cfda759885f36c3024eb25639897d1aa95f87dfbda7f83afedf42f9546d5b1af2c5381a845be5cc91d1450d1422786eab242d916dd91bc3f3bf00ededf40e38a35e4235385d9b16ebceb111f42b1afb8c5d3d7ec3086956181d65c8d63f679330b7171d38a5fabda207156dc70485c0e46b11a97de9326f923d1316f9d94227bf4e33e19efe13eca231130b9f6ac328fbb4ed8e6fb0cdd46e03b6b0d1f3d19fd86c1b5b1f44c3b4a32af9247f348b3b9e9799b850bfb337)
(br 194
(pk 7 19 0x16534959b0ccb21f88bdde466595b469dc6a32ec765af77f5e155c54998597e30a9a8b79b3167967ec1a91e8648619664cd24b4db6ad987b22ca1aa916f362e2dbe894b781ae6cf3a22d9171465074699b2dbe95f9792932c9dc51615f8466e85)
(pk 9 35 0x22c8b7909c6f0ff4aa2ff2deb9c77321513e10bc7a2a0b4254617ece10985eb666e345b92e77f3ec56056b6271b0fc26756275b9dc667656e5819ee3b47c4ac1b97c8e99846379e8664e1b071df93889d645152551453f73856c2fb11bb27539151bc36279b352159d6e772dac76077706cbe50b1c5b2adbbec0edd1fcf6bc47c1d1116f8da20701f0b6e351d9df68a35b0fc14d1a145e9ddb71ad68fe11b09dd1a158d732e2be8b6f2773ac94f5f68dd5a4cbc9e9ddac77509e2fad16df0c13bb8d495435b9c86989b099fb8c6b1f84c0e7dcc3b717ffa8e92a9796f30c9932adb540ee33ec56774dc27bea7ee3b1e70db5c67f038563b186765f3fb8f2f462716f17cd1df942a773b58d426036ac6f0d66e1fa6c28b628ea40d66c54510981d346c226d4d3ee5901ca3998fb28cba206cbbc9166a03bb8b6a38d019ea59217e119b6d08c0ef2d79113aebc3be7bbeafc055dc1b559ab3d3587467599737819e8a32466157f3375a2de8517817d87b54ecac27a2c9be4815c9288bcc39ad95b036b63797c6665428bc4cc2490dad9118eb6ad30e357d8563f17)))
(pk 7 21 0x316c4bfa681d3f3dd4e2505014480c233faea485eb609291568a2dd3f9015f784920d1ad1e37a7e4aaf2927a626c8e139b6200d8c79ee799fb729c05b34264714b1093ee6e8555915e2fa04b5a684cce8f91f46472d81a4b6f1935f67f6d17))))))))
(br 204
(br 178
(br 151
(pk 7 20 0x134a4b7cb5f678b63da78d2cb2aa3ce52703977c65da3805456e9c667afe10271a9a0b0fdb76394206aa4d6168540e6dc3566d03f5b6135dd93252fea580e153ced21a8e815b65955846c2b651f1c90a4b67d36cd0a6740a6b394b7858e2da58b71ff31b3b5526eab4bdafb44f2ee66c9df3558d50a472ca74d6072de03610362b1a0691ddc76e325f7be8f8d5e40ebf)
(pk 9 31 0xd933627529969eac5337e44bdf99db2ad6fb9c5e4ec6e797e4ea3219ff91c6b4ef28dd67b99943f17ca94ae52397f4e5391c94a4cfdb2d86b5d2d8d5efa8dff7d23cba4a05374e67d63fcc4b840da50fc35f99cd8e5f9f5954dd432292197598e8a755581db26189d56ba9a473bb93946ea52d97e375dce59a118a894d1fb435162d39cd594efa4716f95b62539269ec35b365e7d3ba3436297266e14c3349bb6864e2b0e36d74f51e5f064b85bd6c6b45156397e2e0f3da92591b21acd9c8ef5227249ab0c0e2dfd927e65f228191e940b708725bda4a799274f30f7e4536af8fa0c92c70b916a44e253ac2e257239946525844ea53cdb58a77903e5cf3031171cbe5925bb02e2a7b9d5e5a118a213375b2450d4cb1a5f4d2381c6d857e479289779a3ea33ba49e69c4a5bcbf17925e81ce80cb2e11ba17f74758e72615b01ce9574e153cb4f326dcfeecbb5b2385019ccd3e6a722a4bfe477d298b0f5e69aa728eecf772b6c8e5b494997fc64b))
(pk 9 35 0x229e29b8b84d86970328d2e916eb1f67475b2b36a90358ffb88ca6ead823d6f05a5df34fa4cbf6dd9b098baf9b38e2a22a3a65ce257208eec0b222902b7f14bc8d5ca471fc9a7585a3d4a9336e45ca47721bcfa4a631c89f76dc68b924b1276c45f20a619fc7fc236d959b358a38d793ce197c4f65392c8a8356c6b7f1be0ee316c52feb44b215db038fc653c4a76e71a3932f48d00916ab35910d445c64263b3dde47f2cadbdf239ee13ca3454685c6133ad94c86be6e5b6ecda5c114e7e527ae33cdb6b6db88efbb447adf08ccbb59ab1d7f4c26a07005f6497e8517cbc5f1fe963231666526b65f91c44fa173ad0a0a02f38da990346afe846db1d81426cd88c90fc130fc964b9d63bab3d2fb9cbf428bd29085f4b93eeb2fc8691d35ce2a4ffda65b70296cfadb544ca3eebb2d9ac8939b608c873cfb228baf16b13d9e050ff363c058d01a394e526d47a5dce4b0d60d5ae31125af8d78e08b590b6d3ee622c44fe379dce587e1b02964e5c67f615b23afa06ddf1ccab353b24937625c78b78f2962a859f138424b6b2fc1625ff))
(br 96
(br 154
(pk 6 21 0x35886e2a9616ca2ce5b4fa13dd8faaea8a74572fb98be6bcd8a8af1772d7b5daa214d050ca7c2259088afc5cba7576ab32b6c16824a065d478cd3e15c9)
(br 140
(pk 6 22 0x2566dbea9d169942b0902847629bef2fea08a81dcae332819714513d0ae8d3ac25d3119c9)
(br 98
(pk 8 27 0x1843d13bcc14c61772c81de5c64ac3cb91f1705511ad948de747703b882af43bfce9ca47cc2351c103bf84508d0acac4e1582c7ebfa2797dad7165ed47ce08fc3fe1391546929b4a488e4298b139c8a22a134d79569f5b4ca44daa4be07051621a8b296b059d6b8888b88d624a290b908443f0508bfe11bc9e9c8a22fb15a9e6297f7469642e22a533045fd1ec314ad4ee11b3ceb729285d74579f)
(pk 9 32 0x3df0c76416d3ac9e3c2b3956ac502d92df3cff5c51981c775d0cd7cb2737fc6fe115e7c6f858071ec29f398ecf4bedbe304ad4eefaa0762ad5ab8f4dd465916f4e9cd5a7f19974bedbe523c576f904463f0ae8d2fb7d5e2b82ab5ff0fd2425167f22235869902c789e336dead2ec7e71b9b683f5d07e292b9115e7e1447966ac835a0531171d6416b13c2b14a7de28b09b6cfeda92220556a50522e8d788a8373ac66db3e8481485c24a616251bf985ccee7a5f210184df3c9d16e30982158144f1bec4ba9217504180e3d25b5c6c2ffab86b799120b0ac8ae158df623f0cae8dbe292c909251669edb14929ce7c9272b56dbfe7d3fbd3c4e9f1ae08b8191740dc62ba9e3cbb1f888bb8294e54322b1ac5d3e212de02ecf0879dfa353965ca9d5d81c91a12280e0988c5289c3b8f719fc775d2092895b76e27b8c0a93846277758aec23f18bfe453f972091ed69bbfee378a34940a929f0b85cd))))
(br 72
(br 146
(pk 8 27 0x619d69a2a332a2f985e2de1985dc01199c6455c544b3bd391a2309d8fb62da5c7915c8c5d7c5f7309df41117291b55e2c132055f6dd3ad81c5725b658448a2334d6261989ab85fc6b1cf68a85dc91a61622718b5a2c9714a538d6c6face6ca3cb8235084f6d817eed08dffe81c9bb726e88a8f3e28b7ca03528715bedbab008af5b7f455cb845b7595e1f1101c8b0b88d5a8fabca45b0894e39565b06422594b90c92e8b7cd51639adf412b03356db4d2c998af773691317be43a0a62426a705e65aa08c02469f5d3c0a597f4af0abbb95e68c94da6645e15fc9)
(br 154
(pk 6 13 0x39577193a34eb1c8592b1c019c71557922b911b7c5b78d6af5f15491709c2e0bbec101afc3e94daa2656de578b)
(br 140
(pk 1 0 0x7d)
(br 134
(pk 7 21 0xcc1f0197d65337c0abb5b51bdf1d8abfa7f1780a2535847f2dae8ba0ec42a4b22018b7e5896f208b776c33925db3cb9a7c4b3d04ff2b63327f1e6dfe9f4547adb2211ff9c91e2f8247b6d069c23842f5584db5378c7f5fd46da822a62c708cf76dbcaeab997cf)
(br 118
(pk 6 22 0x5c4665e9a7f0cc1abb1c4b6f8a4f7d6ce409cc67e7f5763ae80a2bb7bfe8b469280cb6f925965c2edb)
(pk 9 35 0x29dc62dbc9f3a738f6cab624d2926a2e5c53fa7978a7f4f32e0ffa02cdc039b8ad269f23c8f06dae3046b6ab612e9c8b72407ff4fede679ff078e33f2a96c5e2da9d23612e93fda077fc5f2a5467d260c8a8ede336a8a58e07614fbfaaf153e974d6db0a4d578bcdb56db1c526617f65c96af63fa6414525b17c1a25a06b10cd3f8f2bf8dff4b19b2969ed9e7ccc4951ecacf4bcb6afd69b36866ed6f0526d8baedb595bfe14f2b3f2e2d832fa3161ad51e7f77ed50196de585b5f5461211b6dfd538537caf3188482ed6ca29cd7b772994b64ad36d6f15197d923e8a51645ede14f9b6ebc264afcd5c7d930ae38c477fb556ae650b91ad62de4afeb6c5baf6dd2e08f33ec313c0c6c9792d4b1fc1f88d093f972846fc7f9157b12c553c7fef98feda0abe08d1ecda6bfe5b6218f1beaac9fb1d5e3f5fd61679f51f322f950cc8f579792e9c48d749f72821b3c62f7cd9e2aff9cabb4d91efa5d6dd9b46995ac94f37285c164e3149b1db6cf590cc79066323f6140d3cc576b7f5aa624536c146a3cfa37fd3c0c93eb2a3155780dc87d77e515f8d4e37cd629cf73))))))
(br 84
(pk 9 30 0xc718949cc56092de22797c0a04661071780e5277f262e2a9c7eb54b6ff9f4baae25c7a3405259cc3fa5a8c0e3b4eab8fc4ff648aff8ff0340aab572df914a4d32758aaef90d25719f42f3e410b15d052e7fc888d8266cb65f27099ba6b26a5c942917111dd7f1f95bff1e8974ae482734796f4f8ffb5828fe3f9767c526b18cad83717e0889bad57fce4eaa747ab8300776da5f82f15c44482971ddac2e57478bffa3f89a7bab9ad7c86aac7bc7a355e7d3ace5ca2a2297e093e5bcb89e33e4e12f5bd3e272fdb7a4d3a79814fa6bc247ff4573194154b95fdda1396d647a49ad9fd1ff18295f46d39c61625911220b682e6ecb8c5f516b6f2c9ac5eb8aa2bd856009b40d5c4e9f118b0a8d6f5e5efbfa77149345c2df92bbfbb497309ddcc315b220bec22e1fb96c4e8648da895a4f2a326c179a054b15f1c174b8a9cebc2bccbe8bf1605f0b91ca521)
(br 48
(br 240
(pk 8 32 0xc42d26495dfcd72dc64b32b6e0b3d5e612118998f9c1108b8d67d5b16d3423200b5b29a2d3b908e2067272d1bf9e9307d95bfa8b6daec6253242a55ef7ceb15f9a4e5c423b22bc4cbbe91ec4482465627d5f916b6abc2e0135e42cad36bb92333ea771c7cdb5342f8e5b19b2e6b5c5512bd2cca4e0ccbf046b6ee90b949335fd6d89d6abb3e8d6964403396c7ab9278b1de4533422fadb043324e37e74a7824c81c8a82cf4b24a0ba984b6e49249bb622ac1a69ac55b59ebaae148964c1f579f42e270b0a8bafa41e59b41d5eeeb8c42358b8d666971355e7c212ba3c294b0871c8d62bb410300dbeba9f73)
(br 140
(pk 4 10 0x1162db253a0b13b1c0a1741)
(pk 9 29 0xd6331563a190e6df67b1256fd4f8bf4e4ead328a27f098ab55567906e77d3f70eedf3fa4e7c8f79da794b1df08febaae7fc8a491ea78b096d8ab2bbd3db7998f73d3f76130b9b6dcef8196392cf321014d3d26e56a9dc25b67d4581802bb6d78bbac74f89c32326effe57cfa05ad6ab6d491115719c75e8b4984e42ae29e06b1c4ee3591add6b636abbe6929733c9ac42c235be25ed3eb8c55a5b740c86574266d17825593c62420ba515ccc82be4d17db4badb57150502eab650ab56fcb8a5fd5701fda177f5f40be5f8a064cbdd8cb04b324213143257a75716d0292d163d7cdb4fa5d4eabaedbe4e2b9fd5e9fbb6cb2133e911889f947148576820a6d7d051e93619c9755c0bc129084aa2c2a277d014887d5783e42e549aec0ca0a2c464842b2b6032587fb287e593eb2e2d94db3d262a72928b3cc8a4a9d1485e7c3300ed795e484f513288a5c2a7d2ca6e678b9c89de2057285819b7cc5ca138f559c8a576415d30fc86f93cf8c4844baf9f5cc8f67abc67c7c109f0a4c0a8b6d8e3bb57251be4215c156c47d78916c89f42124d6dca5911cb9273e2b96ce682da9f72c7e2da7c5cb7853)))
(br 228
(pk 9 32 0x2dac82fadbfe7d3b8ec0ecf573cc79ff4b35e5d12c7e2ba4ce914c5bf6c922bcd4b805af4eb985b5725cf9349dcae4c3cd6ddd0353a34ba59250aec485fd0fedad7f35aa7cbc39b103eb7ca1e725e6b6667767908f32418b62b7884ad5b68b4789d76daee8b7934d3d9cb6b16c5ea70ac155abeab08648d6a7da10b2a8324911037fcb693032454deed3a0280cc9f9ab82f1cb10adb5abab42b39bfe963c88abae8d69435ad81c4b8f9ee5939b3db63f0bbe5f4b339fd37028c676a75262a9233579f09c94eb494b8b692f9a4c974e842920cbe87f004542b138ede5ade4b9088b6d7679a743f39f282aaeab7966c0134f72bba38b8ce5921983aedff16e3400ac932f324bea75347f12e3db7a7401039657136e35f34d1f83f5d09c5d9ae61bf1f9e45a752b111e3999bd3df309e7db79fc9db53cdbe597287e7592c94438e9df0840a9d2e92bc5b58e27315f8947f58b36e612050b)
(pk 8 32 0x49bb927ca4b3dd3f08d9e14909056c7ddb0ac5bc73fa92bf3949c15d1b5586073cc074a53516cf65dfd4e84386492dff6567d13a3c8a5daf0639778bfe724a7f61ee927fa1f92d6acf171e6293090ad4eead9cafe819972b1aee215e59744e15b3cbc926b31008424b2d91265048f1396c43f36d842526d6b559326ea5807322a4f08b90ac03d7b6c6bb89c73b2437e4b126ecad05755c2f4e8a4b6092aaf790b89c2c92722736f5715e7400ad82c72db45c15a995e5c14dc1e54b8529d9f00bc215a4cfa72df4163819881912f3a5d66d3ee573)))))))))
(br 177
(br 198
(br 158
(br 160
(pk 8 26 0x5db086631296b6d884627f8c6298e9e59eda86425b62166ea29aad4f8fe8ebeccd763fd5142839ddbf5dd13dcb49b01fc8d9ab0a8c2dc594d0cba1f1475ae3d7f09cf93fc50474a6a2db3dd91bdfd3870319e78fea8a3a7767a4d90f85c6ae646da1ffc4c66bd93ae3cf10343feb5f3bd8662af64662bd4771f1549b4dfb4d957cb0defe86f3c3eccfe791b8a55b17189b7bc2ae3fbef5cfb131deae8ea7c18f17f8f22a34299ca6dc1da43f2844f0db6cdd6d6b8dd4572cc6e34fa6ab6048ea5fa3e60ecf71aad5d1acf6439873677d4957ae148c756c4eb0a46ccfaf6dc2d55)
(br 146
(pk 7 21 0x1f63899aba358c864a43a788c97693dbd80655cd3633ad0ac31a9dc526f55471c7e38c78f651f6660a3180757fb6246825ebce112f3736f35a3a8d71b1e69b426ab15571ab0dce8d6c94826d3702a8cf316f25cebdb12eb26d47)
(br 125
(pk 6 21 0x2bde1e758ceb77ed752b7286f0b8f2bed5566fa7c634fe905793466a159a5ae14281a048edb)
(pk 9 32 0x242bd335a4b9690d7373107cdee73ac1ad426daab329e3566ac6e5e44f0fdcb4f8ef63cf18ddfbcaa6b5a46be84bb811895be227b29e36a759f626da779427584d6a1586c4f128d151ea285a72da6e84dd39f655a4543976f7c8a81472491af28f84b64876391f450cd94357f4089e130609596115569d644db0db668d37b31d88ab97b669d78f9b93f89e136d23b36bb07d5ead32829a7c54eb7db6f5c794d5eda7b6791d77ceb54abd0a1690ed2450508a4791f3c7123566ed5e0deb5bb57839d0a1db4ab3c66a05b75c2ce710fe24959468b3cadbc553443b4c03f8a3c1858b3b61a9cb6cdc06d6393ad3edbd74b91d3c45eeb67dce1355830b42ad08d443842a1ddd7635778dee2a691e160c062d093fe9f3a3c5f647eb9e835684e26be789d0633fe821c15a6f20f1c79fb4757b0645682de4f36adb23daefe05af33ed127eac4fcea1c187a0f8a033973bce6be38fe8379dbd2300e72ab25de5ef82e3a6b89ff67f76f156a817710a487e5e5535dceb8b4dcb638ab589ad3fb27d9fb7b54873ef967dd599e7ea74438ac23e78582b6c92e65e281615c7454d76b4557))))
(br 154
(br 146
(pk 6 21 0xa79c99e98a8afce073ba68b7b516656b65cd35ec9455346f8f4a72db72bfa86414c6aaaa69e633afdc6bc2758a8fcd16d339fb3a91d1a5f96537)
(pk 9 38 0xb22e32e4979dedb7b5db21e05afcbdb4c9f69c9157203d29cc106a2343c2ef305dedb7a09296456a4d32a4bf4f89ed556d08bf11032cbb6f5df4f8569a81350d7299d6fec921c4e82e595294b20bf108819c8bb0f3db894d4eafd277dca9f7bf7357ce481936e16ca6bbeafbd82e4e2fe0802e5a00a7b77b545e69f27d28e42c0172c7233615fb29926efeb797b2fe2cae0180da6b54ae51a8aa2ce4b2bb468028275e9b429e6f1549d502d60b83c160b8a9b1705306b8dfff14fad492f41747029c12da155521cca5d6984dce0d35a6ef617b9f0b72a884f85d5894c2aaa5e2f4f7183d77da622ae47404457e2e756a194fb4d5dcaaab8dae59393ad04268dbd83c6f5442fcb02ce5ce2ae840b5772c664a0f1bd512705c9f0bdbc1720def6c15e7ef60b8b0e7a890e5b22b5c6aaa994ebe583d0516273aa05a6d61c9ea1907a3577d86db54da1535555a89c16a89aef65b6dedbb702f6a816d2d42d460745aa2bf1b1d65482782b8f2db8c2d91b65ff41f14f952f1592a5284c19a2ce3fe5bc34fa043c07e40b07afd340b27d349e831630b3b90df5103c26a8acd16816b9b8db94e6b243517229ac9454169b9a7bf11ec5b4cca27f2e818513aa257fb))
(br 188
(pk 6 27 0xdb07b0d859e319091d7a8d0868ccf18c0885235ec219a223569845c8c7a9b92b50280e7c8735beaaaf7fd164a2a0b)
(br 134
(pk 7 28 0x104ab72ea4b5f67f13de492c40f9f78902b61d74a39026b2724e7884ab3589edbb9615aa5b58e9f78b9c0a6ea48916668852d80ec2fec586da40825fd53795aa5020dcced13f9be15868c9136c5560ac2615cb19c1a43b0db595b36dbeca7d55569c50d93f0a6be9162c2b0b6c6f69438c287ee82744bb6fbfa0de7c104cd4b15)
(br 183
(pk 8 33 0xd77f52c3d25bdfe2053a95ad95edf30f4b7d827c43e352ef6cdbd131d426784d7926da649857e5a8267d1a626db2cd80dad2fce3daaf615df02a4ad80c06bbb953a056d8d5b51f1c5c65b25ad14963013f6f32840d69b0db497ed96d56a740a3549f24f9f627bf087508ff46af6651a897f34eaefb640a935207ffcf1092840b020993a2c274712e693ed96d40a3cad2919fdfbf467f7f2cf1068a1932b748151a1ab1be603925b4d4297e54b6a491d742e0b9c4f151131)
(br 155
(pk 7 27 0x3d26b5f3284d2961438ff66a1211b5de2133292d5563c68d2e7966923b8e1371c28fbd1092860436e8efdab2adb52d2b41414f8858368e2b0551548d613478ab1209eb6818155142a9c16b525aa4c466295f867bd82a309abc2b02b4c8e0d87b4aad52db9889e0b4a1522e7)
(br 146
(pk 9 29 0xf26b55b122b3c1ed761b689c2953d8e72d56af65683bab1b2849689e779511d1bdfdcf633e7971978e839858fc601c8e520f72db2e30289e7199bfba40d5e7e604c746ae54663c5bcb5b252050a99854d94e386c96ae3a615e315bf2f34c24e3d623951aa4ee8fa2ddd428a46750bca689eb622d89972abd9b74cc69aee89e270535459765548cb65a44f61181b4f7f34581ad3cf269a7fd31452a2c3e58064cc13a60a0fefcf68401cf0aa65ad0c65243bfad3c70f46b47c67972c66b7f6026656be388a196d8b2f6559b31dc8d414c66d959bfa2765f9cbbe3656e179d0e070aaca635646063bb971bed524578ae247fcc72f38e36e3e980755e9b10855be78b1d3cf4c7e59df09ce35cf6b186073bf93ce7b8d2d5c391384e009ce786cca3dc378e790dc743963053ee8e4fbcfdb239a67de7e5c133752c31b9e713d5cf34a8d)
(br 178
(br 185
(pk 6 22 0x21c9550e6e81a056d7cd94fb3542bc80fd3893ece3c7d73597e31d5e693a4e46ff4b25d555ca81)
(br 152
(pk 8 27 0x1e27704e74273d763795236efd0bdef20f836b6789eb653a0c0a7de99f36184d5b56d277ebd94277edd16c075aa956f53b6b6426d72e8482756d30f1e39e0f350d27725b96d756f0a76aaf3c2c7a7da554b4c26124e3e62604c7094d52fb450351a0b46a377c5a63fd7b6d13942d95597425ca2c0de38dd31c3c4e6cb69daa7df18918340e741de91d189e750a4eb393a266a3d124eeb8f9ceabcf9a1c299269d3a796fa100dadad09e23c523653383cbaa53091a7978ed7bd814d7b5d8320f562d6b5dc6064b3a5bb7e53887f9fa786d2531b06fa32f9b2981e0cf10a6053fb6b9475696252156c4fa6c1b1523696a78871237a123555829abca7b5d4654e5c8a0a129eb6d69140d5df3fbe68521c42a592b38142d5cd9719cb1d4e0287c9)
(br 86
(pk 8 30 0x14b3cdfa078fcb2859b78af6051ab2e47b284e9bfe5b5734d2d2c9ad1aaaa6e72c4dca49bf792d37d4601b1dd894cb6e372f8a5faa969b085dfadabd81a4532942e5296bb8c575bc70a59e2423ba7b6df2e345df8b0db5464554853236aa9614c589d43ddf10ad3226d52c8c8749b6ddfb8ee846ad709572db2e21eef964d679aaaffa6e8d725f803e590e966569aef9e20a730211fc648e5f8b4d86ad67b69b23aa537272ac272ac91a68fd375ae1aa56937db5fd2ce7a8d5bd0234e799e8f1bcf50e525b2cda7b922bf95550a14b397e3d8b0b)
(pk 8 25 0x258cf36ab497440d2d2d69b63aef8d53a050184a3a49ca2ccf138920c4e8557e817c4ba1601ca4679239d7f50a439e9a226650157418538e14c996c6894a5ab9a2093442c96b54b40bbbe14c990b865763e5312c4b10e15d23d1f109a34573515c9fe68569b2366e33fc4ae3572c7994be68d035165b6b8599524126513c09f3c7fb0c7e2054684b432ade12efd7b5692995250bf6c7ef24828aec663edd13588674496bf02d1a052397503372056da44f52114261f0ecd8192c9accbbf5867279a34bf4dd022749d303e3a5bf15550af267891a73dff7f55cd78d16a872bf74e546e89cb10f37c272d2fd77c8e33ca566079d23552f10b01aefa2c17a6cba16d5cba12632fd1a0a2a62e49cb4905c09f657271f34097537f172a1))))
(br 110
(br 152
(pk 7 21 0x1f64efe6ab50914a4d8e450981a3bb4e8bfb7a3d156d79d27d9fa6c86f7bc66c9fc2cc371d58ee7f69d528d5a1e5d831fd4efb12a9ca7c3033b82d0e3ba9ca7d27f91421e9de825a3439d3c3c439ef180c6fd39294f86257ae36d0a59e1357914fe5d73e5ca7120f48ec509c3b93bfa9d16d2e32dfd783cf59e2b)
(pk 9 29 0x1dd46f21594f7b44c62ded93dc4eaf3d1238f4fc9ab15e4df06379e9e06d3bb23cfd01a8d747214d392878778f0347cdf69fe9de65ebcd4d24a2fdda2ab1fa04dea8520dfd2ac2a04dc59fd8e3cb3253962b77e0a58fe6feb90de038fabda429d11a829a8c3718b649cd24aad5de701766a8c92140986aff1e5d1bd764fddcef2706247a4738ac16548f1ab193bd3516727f319d7579a55e1b8167e80ffa7a5db5e8c06df071a6948e0b38715f97ab3d37c6f5a9a667ddb1856cc35925ae903e300b4fd260774e3c5271a77c4f66f99e6ad25d15129092ecd0179e7cca40a5d5bf59aa31d0539e723505766feb54167f09e5894d98f6b8a4fe0d34d0e85451ee479ab48dec36bbc8a5166bbfa1708b53b951630ad46f7cd5936d2914ad37bc370192b640a2a6513c4e1318c4e7b9de4dab40edadd3191fa05ff46ad7339775ee32bf0d84ffff))
(br 86
(br 160
(pk 7 23 0x94dfc6cc2b1d5a073e476f66203d982d9c53efe93752e29b39e67948a556bd9cb06a536bb4dba15481b6662270ad95516b3643b696c97ecf85842dc487475a57b9f3dc8aad312505aa56629f2e3)
(br 202
(pk 6 23 0x32b1bc2516bdb583c1f68bc40ccf096d73bfac6129af7567f5231ff4be9e2e96f2e45197f10b3975a477a10262a6505f2f4cf1926227)
(br 164
(pk 4 4 0xbb49070a9f21c531d)
(br 190
(pk 7 26 0x3979b0c4dfb3f4cee279ba9242f2ca149bc7545c677ec8f4cc8d1597397e2076cbfe69aa24e14a3a22cbb8c6a27e7491b216b10c44f06445919cbcbb2ab4f615a14c8cdea9b3748a7fdc41bfe5ad854ffa16e2d349529cd08b971647447a15ecb8b9685148554fd4a6bd9142b13db36925b74377c9a87)
(pk 9 27 0x64fa9c1e72634d7159ee37fc55513324e550ceec1b8df5d1139d9b03c2a3c38b3cd31ce7a7c238e96c0f0644a0a1234bf9c9119591e703947c64fb9e9cfeeb9a6853d6d9b60de3abb2c555bbcb6f1116bb934ffa7f54f046145669bca166830dbd0f3e459ff7e90b0c93ebb033ddae15abde5460f25cace3bd9179b01ad80c889cb38dec774c4abb42ff6a38e74212e76d13de2afd77e8f5df1aec454a68e951a9b01ee427bcb63fa068efa3916f7e69474b687116ba7f4223c285b69864c6032a790f5a323977ebb23a9ec6315e39536c4494797477d2d16f1513b66a46fd01e14ab9f115fdce1357e90a2b329b7b9de9ee38b4aba88ab9ff221de5a3774e4d9a6b6279b79511c46f78e04e16efb65ff72e5fa34da4ade0a06bbe8566c4eb7f9727c4e5d4956859544fd6b2371a140d29e8f3d050148a8c0515adfb5d77cff11d27f54f4a3a76b86eb9065b29e67cdc710f77d242b3135cff29)))))
(br 74
(pk 9 23 0x4ef94b3db751123389ee11d31bc48df7fd36df605688de873fe4f67fe14cf619894fc77dacf1bc1f3e21db6b3e70c7fecf66a1a8582dbd33b9caa7c8e3782f8cfe80e6aef0aed8871f0e5b3dc48cfb439480b1543f427db59a4fb624a055ef4c48cb15dc1e0b217557637b8cb6ad0cf84f02da4b67bb6cdb67bfa3556ffb6fdccf35a7dc68b970d67f220cc9f94913feb69fd30a53e246b639e99b5bd3ed714a9c1e4bf6cf64f80ff66b07cffb5bd7b4d07a7d4ea168e981d48c6f0a7293d68a468dc5bd76378fdcf19f515ec1f1bc5bcb7b6638a7b4fd82dddfe851a47f64f60a523cb8b8a46252d73dfffb7426a0c8d36852ada10167ce4d67cee242985c8cdff5d94f14856cf6de38454ee73b84b6c0efe57ee1674205cb94e029165c0e0b0af19c6cbb6dadf9553ee85712292988027f856b3ef652852db6c4f004bde9b5c6cc11c7fec745b310adef5ab4a3f3e68bd4d33f6b5ca17f42c77696dbfbba34cfdb6d9278bbcf4fa51bebdb23c702f8c4fbfe9b4b)
(br 194
(pk 9 29 0x49b5da46b6699fcd306bbe2461f330a83a5dc6ed7c716f56854a627b053775efaecc6159e8376b797bfc3c6ec31dd4f54453c299ce4433544027a7e917426cbb2de1994227b8c556e3a6fd25a50bc8aed8a539f546bc8e9bcd332a8183cd50c84b4d55bc6f6db5f2e2bf1fa11a78667b0dc432677b2f73e7426a7ff6cdbc88073e0113fa75e578df974387874749f1580c4db57b36f7b81bdda8f1cbde990c85a4d4530d7b0f34f2f0a3298e2792ba121dba2844c1683c13f1c43cfd68b627a3976c4c214cadcbb6417526d8ccc6199a8f2d48f3ce3d316f36c1d0cf5cfe3dc6b3e7fd3f3dc1ee2c28d748f6848a1123cf62222d94ed1af34402e2a7c13dd12b12d0b1b6ce23747cf4f69f29b329dd04db4fe0dd34166307856b5354287c6eb6ad8cfa6377489f69e307c929ca7922445e5332eb891b115e3548de9e2a55cf98a94d779e05b4f68b972159732eb62ae58cbc60067c6981e5cd429dc6adedbcb84b8a53d51005a7a22db3ccc85c715beec46193963303b481d067e7ba8a65b22dd30cd17c508957fceeaec4a864033e02553ab7e557fc4f1535cbe786a4f6251a8cc0eb3f6c19fb)
(br 220
(pk 0 0 0x0)
(br 185
(pk 3 5 0x1ac894a9d66e379)
(br 50
(pk 9 24 0x8522dfe8a16bade398a6f424b4e72731d2cd3cf189a64e7f9664b5f3692d942ee8a109b23796aa227e74d13d5a3fa5f2c63a15423febf4da14e7858cf4b63d298c65098b49cb547ba73938598aca4670a72f4c25271ae78eefccf1cf69cd2a24f27d2333e13096dd18195af4abcaa4f8aceffe93e8a226d279a26d89fcb9a55b961e34e9c4577d421293c1ea707c3e994ea163c70595e290a41d0a45370a21f1cc3fd01dd3349ff6f914909e6669117fe135088ba8b6c0e84867a635cf18dff428023399bfa0073f8a57859a669b105938d2da7f3d8b401458d67fec062930a8c94dd479e8a6140b8e8ccef1fe7c0eb4854ffda6b6caff2029d7e790ac642ff4452ee2347962466b23705acc9c4f79ed507b5c5b67a58c59e67fda842506ab485f1ee87fae263ce0490a96cf35dc5ce925b2790ad32db5ffe22cef473f970b89c3ab5aeb3cf196b8caa2e7277fc270f947a27dedb08196c7aaf9fe3)
(pk 7 19 0x18bc9233b60f2bd0e14dc28495e3be7da4f4270acf0cf6d1d3bafb3cc290a167f474cf37b4b6ea26db2eeeb3d896ed1e0c061e964fa698e15b6960f71915ff21da44bda4fb912eacc8fef1c7a9f0af9cfb5d99e336568e867b7510cd2dd091d3783242abd9ee2aa2127dcf89fc7331bd5a159e9976276981d61312290e247253e3307ce356c5a8535))))))))))))))))
(br 216
(br 158
(br 176
(pk 8 24 0x886bcc9cec8eeaebd9e5de773adb74b4e9132942a939742d73ac557beefd9a6175dd03564b5ec77dfa656b00ddfb24b4ee912dbf48d059132b366caade62875cfb01f4bf9f6aee771da8d94eba1409974c5715a551dc967f32884de6cad4ae0af0a5c4b92cef2595dc6e715a75a59b7cd7b34c453ad206b56fd14b8c96d6f47f25dde26175fce5028e14ed89725b9cd67a8d058362b6a7d92c2b3d73bf8de138f34cab070fdc68f66c8f8e6c9f6212ad9f326fd4b6b09b3640a39562b3effa42e7b12d943cf1f6c474b88fc6719fd5c72f2e71acd4167163)
(br 178
(pk 9 33 0xa5f34b1b26ce3a3c29fb4b02aac06b26c834c31acdc9bb1952cf0b12f09b2f2c7499f73286d0b46d3f116749326fccf25b6d5577e0b4d63eb8ee63498e25a83f89eed269ec3de34f3e3c9bc298c897862cfbef27f7746f6dc741bf3c073e9f98ca4c7ebdf1a9fd5e99699eac551bcce8d305aaa696daaa9703fd33db6f55cb3c47e56f1877f8b8aeeb450ad51bf0fdc6aa84e04eb6cb1d9b2e99e528e6d93a6be3be6d31bdb64d2923a3cf41a299ade26474e2d17749de29aa3f1b7de4d8fe31fcd74771df347da64761e92758c4dfbab1f6130d894cd7a99f55a197cd1ecda59b255fd570a4fb34e65cbcf6b337ca4f8ffae53d9d3cfb9a2cd58a4fbb53198fca4cb59e8b2813cc1b962cfc76f26fbfa7f31d35acabdb1fd74ef27c53fdde99e816306e479770efdea94b519376cdb3baa5bad72058c58bde11bc8de054099e7b98cbc8de3be7f06117c4fb6b3bf5cc6f46be53bccf631bdca593fec93574632bc7850f798c0ebbac7152ba6a8d3bfd123e66cacb5da67afeb93e616653acf9a3aaa13729adc697)
(br 204
(pk 5 25 0x1caa502cf78bbf0991d4a68b53763abf5716d9e69f66ccadb9d6215692e9a4b)
(br 190
(pk 8 27 0x37e9372b4e8bae51e657022b93c1abc39064b7bc9b5603db935c3fcc0613b1abd9ba719ca60c9dfb57b901bcccf2351668aee72209e5290a50278a3ee59428dfb558ff4b0ff0a77eb0d84e1d515792c0a03fb40b3f49f627b23259bed2efdb2eb13acf47d3464712cb8c96c62de57529af6057d9bf5bb5218ce1c0fe6d2f2727cf09086f4087e27a94ca4191429f22a632e51faaf7f445c65904a59e67f1bf5cedc0afb10c28ef31b9695442a84ce345638afb2753ac9de70a85a0e41a842abe6c77421b09b233ac63a915d143758c84241b3a7d584254128fb4919939ca165d337e9a6ae97)
(br 218
(pk 6 17 0x8fa6238cd8c8ecdcd3fb1534c2c6cb96147897022ab257817c856cd989b614f814233a8ab0f4eac69fd98c553a244fe9ba1c734c8426db4d)
(pk 9 31 0x4792e9f5589e9a65790679a359e02ac80b020ed5c59054dc4f3ec7e9a162e9abd469aff3e2ba3c52454f87ecf2cc747f6992e799659405e7468ff562bb20fe0c8e8f3b98ccee74dde55cd31fa37542bb6fd33291c89d64f80d9455ae4fc080c17c418d5c0b1ed227a7d340cd381e30cf6dca18c633361519674c846c9b25591729f0a58dd0994977917b035c6290dc755c73024c81ad7cfd313f364dd2a37f55ef2592d78dcbb2699513eaf0a4fb4dcbd7364de779cabf5fd7cead86156311b82ed8ff18c849a528d0e3574c94265d313c0b9b18ccb523bce55a750daa51a378ffd3efcd2e3473ade38e33d37ef5489e8d31a6bbf014cb7b116ab87de17ec3322f99a79b10af6efcc68dc701ce876b2e5238f48f022435bd5f36655ed371020dc6576346a698e0a35d5dc5fb0a7ba5a9fe7c4f25ceb78898ae037f10ba67f775fd19ed97d8ae9f8bc80dc8ff3f3ab56d87d82abb6d1f239157b31890d4893f346aa5c199a6df06e35005fcc64fc08a5fd04c7835a87125d5645c6cf6d8aecb1d728acab7cdbf4c39b3efa14b))))))
(br 166
(br 192
(br 110
(pk 8 19 0xbdeed763bfa0f8f04f8cdf35dc6ce3f93f771f826c73dcdf0fc6f17f14071571a5bc6feae265098553937c1fa5791383de9c60fc35e38f6907a2de40c132f8dc2a25efef2b53d365dd5e310fd5e6ae28a83d745d253ed42636183da41a23cf78c6af277691bcf7032eb55867236613fffc722460aa41d563f7895a84f0ec306e17e5cd54b48f1b01bb8a9ea9ca40da14d535ef228956af45bc3b256da0997bd77f1efd3a2c8a7e93f3f8336f5a8bb0a8fadfb2edaee5af18f761a9ceebdad4bb5e410f9f)
(br 70
(pk 8 23 0xb881b8c6c40a02cd01d6dec94a7b1344ead1531bdeb81683406f2c66c966ee42a0b59c154ba4ad61ac4ab571049507895747e3382a057bdef8c9f13a640cfef229569422633a640e3501dee2ad7098a70d3e5e9b8140764d14c657dc06ba0aa0e4fb96542f4b42fb50bcb7852b633ff4074fc284a520d128985e4e14295df856d70341e4b42aa375682ebc2bc6539a4a442b30792b960712b65340ddf856051081d95c64f89852ce63711dcca3bcf8b79f707926b63ffb)
(br 60
(pk 9 26 0x13eb35d4def6213d30f45cb02d123d50be62eb125059860b4a94f6821525d946e9f39a626d3f1bc6320cdc493e2a9b3cb2d8dd7b935dfae971b325c372b4c5cb7cc0a29b07877d6af2777196cf49416fe8d0b0d9c36bfb92dc66e12b33192e5b41723d16d9504ba5685e24ad5d4dd34d77a837b15170eefca7b05b8c0e9100db89ef865c4a49bb9e84bdab566a7718d0885cb3392be60b285ae650ab9b0896c99d71302acc956c5372d8e585aa17ccc6d7229ba12d99123d2e914a85612f2c97729ad63bc533e37b2d0a3ef2da113bf32b3d8a67f48851b1f8df411fa93028de4ad510b687fa222e7eacd3ff036ab73c5718f5cb7fdc654efdb206b8c5367a1b8d3c0e8670a22499bf086cef853ff151bdc6f9cd26a841b67b34f631be6971577fa7926f3e1f815c50a40e551f3ee39330fec323bd4d31b8c1b8d8fe63509bf4ba4d1b3786eb4f4d4594d80dbdad4d06e4ff9285c5143ff0fcc6e31df04825cd58e31bfec6e58a1150bfee35bc7)
(br 50
(pk 8 28 0x134fb50a6e7df79eda9fdb4267c292e84a5a68beecc2937cca5e639e8a45e54699f179fa2e2f73d8260d0bffa6b9f6946f7f7fe1a89f4af4968ab5c0d7fde47eeb795e03afeb29387dca51e5d1aaa212b881537138cc8833fd93e528f1bdfda711770491ccf6fe650989dff7f4b637b4d9422f0663850e38d4d1afe59086fcf4164aad4f99c2af182a8e71c6f23878293bb4b2b9f6189588b6bfae288566472d8de363dc21379fc0de56fcd3c96a7c4e2f04d888b781d0d8d47e2841f954f83f5c5fd1114fd9bf53f9b1f61365e848e12e31949c32c9ae2ad090999e6e0f0d8be5fa1506ea44bb12eb5c2b2288535f314e9a571cb5137d96a1bfe5bec971087e25d89147fc7508c4df38d9df36b8ba6fcc856fb22a5a393b92efb1784f442a155f36d7fc8a4e14896b)
(pk 8 30 0x523667cb6d0b8a0dffc4e9a4bbe672c8f072122816b131ca816f187e634ad94d6d22be662d130ca14dc706de1c638ff7e8331f93865215b3c9530c4ae7c389a81bda829862367a93fe806d8d85a71c1f4fb449713884371af180df1d5a7870db7eb69fc6bff18cba1362e9e48b5b67c939bbfaff87e4f952d8871c6a15b93960789a6be61683f67dff3fe454e2105a65bd9cb06c69f3e5bc7112907e6fdc72849b3e27fb8f0e4b848a914bc1992605a5602f14554a634f49a4645b370cf8cb62defe8d4424b4c7198fffb99c4e2ffb)))))
(br 201
(br 190
(pk 7 19 0x1c8da67498c26670918f44b35089e66c9c256d52989e99cde38668a092e9536494e4850d8de93638fc5e8b3876d1de6f0349ffd6c7fd1f49a5fada57908bd6c09d453a9313ecce5890cffa15fd9b2b33964b4a224513c5d7d953fe127106cff0ad2625b19480d1156d2e1792ecd8a4b33421f85501cdee36466bffc1fae87f8984f6363b1)
(br 194
(pk 7 22 0xd74eb0d4ecadf3654f91586dbccae741e77d390cc5a3e4efffec5b43254095b630a6cc766138de4236f5b0784d88c4cc62ff91037ae63618a82d277971d0b79d4679c44f4dd2b41a19eb75dff0919fed3a996cdecdfa5b4fbe6bd8a86d16f25a96bf35ed95a17fba75b7e38ef5b474c6b36c98e666be5cc7bd814c1a0b4e82d47)
(pk 9 31 0x1b45095fb18d159b0986c8ee772c56cdcfb1516f5dcecda848e7da6e39dbcb35db5c6e763336742268b455cb4f8d8e39d2389e06b9dcb4286cf9bee1fff71c3dc7458bdce1365c841349b3964691965cc8f9c5e4b57b45a0bb88f9c11882f6824a885710d9dc4f5ecc6e772cff0567c16a9dae67fb2ea3da25b19b36e85ce21ad239aea13742a837f8e50898c7d763026b63615e58eff1f693f713ed889eca1140b5b476ffb107f33f67d89af68e92c1ee772f646bb64c64b03b8cadeb885532a77ec262b36a5cfb36fcce57b73b0c0d253e7ae7cd2e13c555c41e25c4dcbb33fe22d6dfff3bf396951b467c83f7f36d29b23c73e7ce0fcd092327f86538e8cf4269378e3fceff2317b66e24bacc1fc128c00b3b09f64f18dbe38e7e7e771bca712f261fe91cc37dbfb0c8cf1e478332bb30d576744f956d742379f766cb6b89df99928552e89e13274672fd0571f9c2b0c8668e36150b0a8576f212649d0cc37ce1548a5995fee2de111df27cbdb2dae37d82c437b1aa541db3ebb8ccf7ce598fc9b90994b3e58e79fb88d9656dfb3ec45d75bcb8134ddf66537fa1598fe7f885b4e31a159decdbb20b4b27)))
(br 111
(br 237
(pk 8 28 0x3ca3dfd164bec8fe8fad8bc6f148df82d1bac775f0fdf8569b8d694056cbbf45053b34e02cd32d0b9cf6b47f9f0add925a38b44ade777e17cd254ca7dfc76b35d3c9e49c16a6856451209fbf39f64169155a15b91eb642c5d56879e5880f5b4794ad757b397d92c52130474f1cf6294b2edb77a3c1e7f77e451bc9689ce589049ccd03414c27fe9ce0a1598826082c0f23eeebb5637c1e5b148dfff)
(br 246
(pk 8 21 0x18852b313a538fa2ad0cc14290be2c4cdfa17bfb9c671e0b26ee581609f6b673eb83c6b6c915cb219050a62cfb4dc766c621360ff6c1e4dffe0b3370406bfe12b1fbbc5eb672dca84620f47e1fc73598e9366b06a68eeb6bd9ac0aad07a6b96c703c3e660dcf3c651e717145d07cbc379ee774eaf7ff084a4d23514c58055d0b2780f9982663f973b6846f4dd2cba0535c96e73ef9739ef672e0b8c1619c780bcb9cb65a352ea14bc5d9d3fbffc3fdac9c7f791ea58830a3b87ddf8e02c58d45203f1e744bdb9f)
(br 228
(pk 8 23 0x7dd356a3308cc67ad147c475e9b2d6db1fa69b60d5d1acde6b9c48e839f75a4b1ac9755b5d4edb17f3bf8363377edfa5089ed76d83df62735dec050cdac4e5b59c78057d9acb6b37f25a516e2c598deefcae745999bc977c1bae926c665fb8fed68b5f323fecd3b64d3d45a6edb778de1b36ddd6dc78e02d31c5885f66215948159fedb3d25dde9af9a6e02d7f2ea3e7baf645c748ef936fdb4fc153a0287cf89fe3b9d7b365ac2560a6f83cf71894852ee03f6f9f27d8e0dcdf7da6efe1aca675fdff85dad7da3ddfaad66290b)
(pk 9 28 0xdfa2619f3b8c0e9d0163c6c528b71c5e2deb8c717a75fcc7b31493c0563b139dbf5a27737ddf89e09b10b626e3d94b38c3c3a783c2629c7ff89747e5c7f71da4d96bed83c974d1798e2ded92e2f4c98fcc1691542274152d208ff82d8aefdce0a6414fd62ab5919e802efe6e2f45a997cde41692e9d9f059378b014b63307ae2efc974bf5ceb31492c567939eb4dd64679d966cd756c127f8c059f93fff10bbf27e162913c97bd93ee43f9b7aea3c16bda2cf763a3ea77f705397fcc782b301d1f165a35d736f77ed749b5ecc4dbdfccc04ece3e74053ffb78569905a6ebbf3dc267c1389a581c7ba26521d3f1c835a291ccd07ef70ac420509c4c94c45d2782423149efe42f148585f17563ffae1ff63905ec609bd3feee15f386ea5a24c79a098560508c8a9a94974786f5d396c702accd74bbf9ce73b5c429b9fcdf22a84b7164efd98ef9a6eab4d0dda9b051fe93662bd8fb05158247e133ec2d0349e276b))))
(br 210
(br 190
(pk 7 17 0x1bf7698cfe3feb6ce330522a646777e2617894e8d109a67657b8f03f278499dff1ef1914a9e425747a0e3f37f718c7ff259ca507e6c97af68b24d1642319d05e24931fb965b4e9536495ae7263f3b33cb64725532070984b692328d2c2a4bff03444a43875b27)
(br 160
(pk 8 29 0x6d82732ca68f9be37e9195593fcb5c44f0a4d9ef6dd6cfa68d089ddf89e2a35726d2324137e388f5078c2713c871c2e3bf46fc955df89f1ecc96827d948c92d77e37ea10aa55b64f4685c62117bfa22335c4e9e6d936278347f77e94f9b6aefaa26513c42b885572cff1ee7a9fb6514dab3bd856790fc997f3d0adc637ec4823f8b7047e291fcbcc7270bef65a8cdfd499a100242afd71c78e1e41310b)
(br 50
(pk 8 28 0xa8ed3f93848a6c0d5df22a4c4f332e9fcf40d0968acf65cb1f7c733950f47ee42753cc9be1eb4a713d5a45558461263ed1ddfc3bf1e9f54992f1a8573e3fa7e13d9581fc727e3f092a07ecaf1dceb8d5ef4fcf595848d40d0ac4222b3290f71c52278bd5a7118ff314d7877619e89c87c91e944539f8b1dc23a5863f42b51bcb8daa7f6b994cfff1afff5689e9f17827ffa510b8c7f899c6ff9284ce5161e5c452937fd3e5d0b237237ff885fff75e9e2dbcb49c27b880ffff8a53999dde338c6709f2d432f254ff8ab8dc386a161505ab5b2ffe88775b1f9b6ef097756a57ef9708c2f7f0575bd5ad74327f336a984f43348c0209850d42e7c7a05b3f8b0bc660b6265c4b42ef0aca846d97fd0ca4c01058cd0a3669cfe3f4918cd0bade6d09104e2df705)
(pk 9 22 0xcccce6e2828b094536fd3ff0a42cfacc724210a156c9f80221094dc7e19b4f0243effbbdc638a2d1f68bba70e27b9338d5f6a3487d95974b600ad76c45bff26523ceb78377153eef4d20bd3be4c5be31283a31c5974292562d8938c84931fa464dffa039dc70e7f4bc96ccfed7995b7c6a0530b1e3712949c76a3f8eebd618ee9c6faad2b68e1f8c2b9f0a41d2d4b5a732b4ada35311dffaaf02c296a2787e1e7f44b958a46a49cf89e1912b2b5d9d2646d87c47d98150cb5ca79f6509bddfd0eca77dc9db37ccee32e162fd122cca6e14e34f885c38ad134a0fc7dcfe0b79056565c7e66d8041efe83f8232ce92e14dc2a3d66ce4f93fb6cacdf18bb90b84352f699320905ae9ad9653c8382cce068548413b4260f0ac2aae227948f714885a7b0fd0699c91b969b8f71fb8c4e17acdcb4f928e2e345a0905c3b28530a1484ae144f02c9ad8357f49b4fc8a1213b39cab4968a81db53ebb97))))
(br 202
(br 57
(pk 8 26 0x73dc3f71950affca3149e5e96dc6547fe4bb582990a2b0dd034169536da98a4c973fbfe5e14bfe1f094e0852ef619e894c0d0fdff71bfa8b0a529fc4ecad04bb3a54463929c14b0d6539710a0ad713d94c253c71b4158e06950a8acc77f5df0ff515d45bfe14b171dece58a49542b56ae2050989ed77cc5ecffcef9b684dae3424ed6a65b75165c964a129b112a90a271c2a133dd4e12da4a06f783c2a342c75ec1f162e80e530447779fcb60a60f894dc60fffd9df22c5b2a9da88f58de59725af62dccb6f9c168e7857f4118f298efa307ffc63ffcc777fce4bad31ee2691f8ff8ffa8ff463259ac56e304853cb2a20a82bd989b2555698b2e4b2f1f36b4bd4d85d852f7510b)
(pk 9 25 0x251104dba1099e4c6179c930731d2cb6159e4bcc76b1fe0b01b04366603978ef0595987a5167dc63f219da80edf058e5a411f94583dde37d18efb791e3f19f2e39d8e7aeeb67973e8877c716f55743a7950e2d663ed79681c0d0d9c7a34b0bce488426fbd19be5c1191f38bef61582c63620f292533542bd563af6ee9e82cc4a450878c75c62df0bf2b23f0916944e6325d1fa0687f3a0a6f1d9592ffa63a8d3a4aa1582db5cb3586db7ffdc671bcb431815a245d5b691c25dff3885d6f1fb973f2db55e42485d131b0bfaef2a109a136b47fe519283cdf77ce86602ffd7112e468f2d87e7a342db3ee4e474520e13f1e390a5e09f4e2907fb2da4a3c3f3888efca86e5df7f1b614c6ef108b7be6343a4da2f8b215b45e0fdbab6e30a7fe05a2a1328d3f7903774fd907995bc390ac60a4cc49aa7af212fe0a767fe05a7f7fd2f2c6373e184bf372d2ed66cb498d232ab0aa478df293093c716d718d0e39e49c293fc7f4a9639f1c2a9ac078b3f92c717cc3f07b8dff6d8d0eb82c4b5c46192c430a934ea3cc655a8da6c51a13442980aba4296f6df38c6d115986376144f6cab4962913a5fa5e51f19a3ff25c7dc2ef751))
(br 178
(pk 5 18 0x4f9e8299c52ab77e275ec859d3290a5496cdbe614892536bbfae3)
(br 208
(pk 7 25 0xa939fe057183c05154f72f66b5d3289ee76b84d4a60a93a3a318285507ffc0d3bf747d3a12d16b27f7e85b3fc7e39cff4b09c3ef2d359429953c2971d171915dfb65bf44f4fab4977b0ced616a5fa02ddf6d82ea2358a84daee313e5c9ba3a5b4b8d62525335cff92d8cca2ad94bf4d65ed2f514eb1)
(br 228
(pk 9 33 0xe592ad8aa64150945c292908fe0a9a4b80f77a6adffc5b3652c974d7f54ee3c8c0fc42fe9e81516634d17abc4614977a7bee6cb9c2782fcc22e84a42d6156ddfbe7aed645569bf412b7fc71049b7ba7a8c15347fc9f375a9dd6c5216c9eff8cde1c3f03c28420577ab5b54efea6a6eff81dc655f309b95fcf471ce841516ee8aa6b4dbfeca61545bff1d77efeee37cd6dfd16f25c5e0b516ab42dfa1f01f847fe3fc6f84314c3696b60717c2bf0ead083e34261828b6168d46382b2992d1fe9b8bc6855a103b8df725de9e4e0b0142981fde4cdff07829ff276dc71a3374b458a44b8b416308a52c1eabdfa4dd2d31d8aefbe60b6e2864790163a66ca68b5aee31556850c8ab2f7dc976fd1fe63a580a169aef6116b58f9b5e57d092ed95681414d7143262279d195b1d7b051fe274fdda4972e92cb7b60a9560ddcef2450ffb8b56142661ebbfe25dec2bc605273463a36796d20e9e56169d232056bbc94e1f71e3b6cb50f149ce9704e77a74236fd854fc2ab5c52eff1d0ca2d55a2d77c1e0b4960b4af9cf88ecf82d61a2d568496004ff5df1092e865ae5b3165)
(pk 8 29 0x2af36ad05a7c5e13cff7ad2129f155c4e715029397137ef2d4d059283c0d5582fdd2eb456a58aa2926e275d0a32705bfa06c2aac1e059d313280d0a53f16ff89c2993634233627b8b909c840549b0351689d7b4c9af7e942108a4a844270a486b4d6e3d91c848551c40d2507815c50fdc6f4e7149954e73e6d3703bfe9a9d5c53e4ca539d2dc791bfb8e49b24dc2ab59b034c4166555f7e26e39ac4af40a3dad558de08e3aebfe2926aad95c68a4a6216b41ecdaa6c0d310a40ae307a745764e1dd0bbf6b9944f0b466c844f1fe622f1339d2e7392c4f77e37e0f0991cc4d92ab960b56b64c5711fedbf3)))))))))
(br 154
(pk 9 29 0x4586a4e0ded9ea2e6f04e45793edd16b6f0ada666d7e215440c13fb475ceaaaccc4509ae3fe15ec167591c138162278ade2792939023639f4d668d5d0eb279b94755081853af36f986da2c2d309c102e3c137397419e5a831605b0ae2e7545525d8b409c2c1f9b22c4cba418b551036ddcf3e174a6c26da8d69b45a15acc4eb898fdce8f3094cf362aa97efb7427dcb68b4023116d851c17bc5745fe98311dd5ce2139475b6fb221760cd2f669cebba5ed1be5a56f6baef89e2215bca2df67dcf88535cb13aaaca3ad52d34d3107b6ef98c8e6ed3739100422bf20fd8b33e112eb4d8020fb44eb45ad3030b108b8ba5b618ff69b8dff3947b0acd1ae7109a270e253d8547897099b1334eac7f2dd448f06699cfd8b5a37539d74a7bdb236c897fec467813e6a96986cb6073bb6b642b22a3566818b3e6172722c9e0bcd6b)
(br 118
(pk 6 36 0x856cb69d6e77bef9a584ab58ef1cdaa20756a1581bec1f1ab6c1eaaa2c6fbf8a9cb4c0a470b8a566752ebfa9a0b)
(br 146
(pk 7 31 0x65ef2bc66f987b52e7cd9a31aa334475e19dc94d5102d06b355a3daf237d87ae717e1baf6de58e5b5e9a326784fdf333ee8cc356129b75ac09eb633f23f16d5f512efc78c4fba32dd48f3a7b4dc9c1f87c620c7dd1acca764cd87e17ed9a97cc4a75ecbb29977fec7f9c38186c1fdbaaa968b156981d1a825ca68142e47)
(br 178
(br 160
(pk 8 29 0x2f36e7db2db9a4c6ef16df33758e8a9193181a3ad2994f9652857d878ff31f640c0f6b9b966ca07b9681f6a25d7196644aa94ce6c2d9eb3f1dae4afea8c5ed103b0a64ca3f4d5589f25a50b8d16d49ac3f5596c4bb7670523f0db366eaaad709aadd41622d22d793adb38e5297e80ddb8bc7a2f7f5953722d4b44f83e33fad76da8d563fb28fd846fdf984d8ea5354db6e14f4263bcc364dd9594d0cb5c14c2fb34d396aac2f9f0ff3fc44ca14eeb68645bb31d6ea4fe5c9afb555664b7e64fd49567dd7f88260cd16b13fb62f26f9e750fc1f2916c5b1fedcdbcd89)
(br 164
(pk 8 22 0x2bc42f2c8c7875227e77ed16fee7a4c9d5563a679bcaf7b8253cf7dd663d5d7cd0a2762c6f5a9dcf57b2909bbb8144ed7d94d4098cc64fe67bd0b34e846ade37e7bed6a7a7f4cb6f1e0d16956efcdd2d6a50a67554eb2844eef5798cefbdb6b6ed97cdae06d691f868b2bf498c4ae6e27c177e8c69bbd0a54f63b9762d0cde78d942279d1f3cba192ead56627fb204b55d1aa740cc68b590f)
(pk 9 33 0x184d7068bc6acdbabc425c807b968aac0e354ddd4d6c37f45e3f2b6740fb281454d1995789d1ea909a687e06f9915a6752d9e9adba626c95496b6ee5aad0afb688a424262393a7c555a3bc49d4df2d82fe2d733d370fc36aaab5a6e452e53fa720cfb35bd396050385056fd7a9d20144b5c9e647dd4bfa650fcd67ae34eacda61302ab44ece4dc2e053c5966867170f8101ed2db033b81426daab08d1eeaba13bac0da740a261399f3a078db5cc36e95fb665fecdb29428f55fa5347789826f476db0f6171e2cd769b915f8eb6397f1d60f69814b67f07373bd4e7a055a93afe4dc7579f6c7a93bf6cf705316b6d2ca07bbf54915def1033fa69e89c5ecd98ef19d034f1698b79ee27fb65e2d1b6fb1ee29f107bd2b67e07f8c717bc52dba30a5c8ec9d5d3ece7096a0f4cad81fa5d40797b0b3db69f32b496c7e2b784ee4b6af4791c850f35b3a5)))
(pk 6 27 0x1e4486c665ef16b638ffa4ab810fb62d6b6271889c6bcf2db5bf36db4b3687929d455ff07da647390b8155a9f)))))))
(br 192
(br 158
(br 146
(pk 8 25 0x66ccc0adb9eefeabceea3da237ab0aaa972dac65c2619469bf788a8d096b568633357b44cbb2d3f631a5c63efcd1130e5ac6cabc709bedfb4caf631e39f6c5dfb48de132934f7a47b192ebd8469342b4b7e9ef9de35cf07d26856950888f709dcd11a267b79f76942d791fcb23a6f23f1c3a7e79b7bd2931c6c72fb6bb1c6f6d79064064251e0e31836f78d5c3bc7b092ed23798ac82cf7ed36e19f68fc7897378eedf019bd8caf26fc74fbc736b598756113eebca4fb31cdef4a3d23b9eb0a8d9ee28de330d891f62b5af135848cf46d1b96a9e4efb48dc737eb69c51e56c7c6d35e30cd7be714b1c9)
(br 125
(pk 6 27 0x62fb8f368c71d4eb3dfd8fb542aca3b8f416c92d03a958deae31e923f568537c9302417b8b28135204c418ae444ba395b3e1ae1)
(pk 9 26 0x697884ccb543dcf1a8cc5274f633faaddf9f616f24ba483339c8fa4cec29d329cfa7e3b6d09148b2c67b8a8f73f5dc9f67debaec59db99f1e7dbd66d24d7474dc266a91d8cfb65623fff5b5c523a3c253f319568fd0db5bd7b028ed0a666334e7b08a43f4fab84ffec232ac6de6af3dcdd56b96572ec9738964cacf73ba6e6faac1cc71fb9c5d3d23aae0b19abe14db1e25cec0725c24166fc7c0742957b5cead290aee7491c888a35a5c0357bca6133d358779d573c48b1c6c415ec2de2827371efd84b502e7491e3340aaf3c99d72ad944ba389972f140a6ec62046cea6501a971cb192d3136c73d1a8e5ac44cf9bb9daf5277e4525a22d763a6efb125592e1fe367885a9bbedced76208b02ee0cf3c231bad7811a9158ca93d1a83ec8c2337902ca2203bf9e2ba40c78c42c2625ccf63471df248e0a13b9f4aca568e0b1599e5ec0a454dd8c0e7f5591c4edc810afa5ced57f72c233495d768292dd09b3ccf770afa4c4a4e705c7897114701dc563891be3c4f12ccddce78e744231cf905866fe8fb540fc699f2439f138a3c65e763508ee3bc16b856ca66c97b4dcadfb1ef7abbf823f239cf55b48f59f02a92acf44cf83)))
(br 166
(br 152
(br 48
(pk 8 23 0xd3d9ee3ac77ac31b65d16770b79372e6ab50266dd8a403ba429cb8b78d41faf19425a41b771f97b65d94cf77cc66355a8a5064c453741ee3539dc52033768b5a8d62d1712284a94c2adec3f1a8cd5172c1b2b6e33797e8c7050d3c253707e38fd3b9eed771b545bc6a076bf6f0dd82e2855544120b6e2b56d8500aca4541ab194dd270077b77bfb5dc61548e896d5a9289cca7f8296d0d38ee6fc28fd791fcd41f36f5a819331fc7e45a120cb50324adad765c3f450cd8f373bd165d6b84c6baa63f1fd8cbc75516bbe6bb33abc26970cb94e934f715958b7b68764ac0caedc6618dbc97716619e9a9165d061a8cad5ea290a5d3bd15fc6f8a4ef3557aec3e3d0371859370f9d)
(br 230
(pk 8 22 0x3484e2a28537d38d094ed3e74f26629d17958d45beec9dd529e7de9da4969e1c717159b1786c137f548490a4e7dea94e4a6509da7bee776f107ecfeda56bd33de1ce4fb123f9fa0682d3ed297514c70df3bc60cd371c3c3786c256ef08c1b9ff331bcdd05ede17fa798efb9043c658b33eeca7831fdb213329e9a768bc0d35c498ed70f35d28ba0aaca8212da2a720b5f307cd0f74f1c747a4d1bb4ed98eb0c169b2ba671d3c55328ddda4d126b7a7ef269e350dff701a9c9c729a1e29e6e881bf1dec2b59c55ae129a3ba717928cba585e40dcdf7f4594ee1c33eb78982af183cbb97)
(pk 9 27 0x12aa512fd9e9dd7182b5579eeef3b8d50a691d8a72e63eb78f41931c53a6cbd97d39aad3ff18c80a77b4fb4b9f629fed8c9dc09bcbb55510342fbd92e0b1fad70ad14dbc5ed36cf60c6dffdcff05ff641c725c7f8192597e9763f1c84c3cc32566c8ad7295905ead42616fd54580cb2e07576523501366a8a64b81d3d57ea2c5bd76eff60bc193f87dcbc0f9a9156a074e9e632739761a94ca7da1544e5b7b3fb894163a6a9dc0b067a2df3a5ab6b361e3d639c81903e742663eb7e9b31c1e37b48bd971ffa783bf569ba4531366322a1681ad761e5c661f9352fa79abb78575a13d3cf4fc765d3a0df8dd08af6557f765cab0651d33c6f9d56a373ec9ee21155ba51689fa129d3b0a05afb1f8136fbd71ea94f8cc75ecc7e591494ce5d56ba17cd94df61313c13ed3a13791ab551d6b9ba1b67b4597895c63781a5c6bd39c81a5d6d0aae32752a6be6ad6b7819093fca71eb3c7eb081c36f2d529c1ce8cabae3276084d684bd87dbf)))
(br 75
(br 145
(pk 7 18 0x33e9cf0e2e9a99e42331cd199f1f095e8fc7ac60fdfca724dbc3bb8713bff48f98ca3bda09fde20f92fe45d31aed1ea31bd26e286f77338d42538c7d4ec64724a9908cdd6c9fcf35aa73f4273f935e911fd97072b4fe23ff)
(br 67
(pk 8 27 0x134dd2d5f305305f7ec644d99db5169ba17a8c969c8ecd07cfb23bf4636d033bf2f4778cdfb0a37d2e6fdbd8d69977e650ac8a35fcc73e5a9af1028cdf60b638323bf1cdbf614c741c2171e5c14fd8ed973dcba854d2097b099e1b4a17a5c0f3a2a24d5d492281a7befd37584663f38dbf497fe6388551796b2354985ba7b9f68a117aa723d8c634b8f4c7c6ff951854e7a5ea892e4a25d1361fb8c761dcd411bf1c697677fd2d1fd3b544332f47c0c8954f3a227f23dea371ee3dc8448caee6f8eec8de29b8491db4ce075d05e4384e33bf4a2213761327)
(br 171
(pk 6 25 0x21b8b9df3ee935191ddf97a4891c5aaff87e37e3b414ebc55a0df8a40e7798c44e3bf4543f7fc8e4519e391d63cdc12c708a65ea4ae8ef221292e588709242cefcc69925a508dfa5)
(br 210
(pk 9 29 0x18f9e293dcbafeed3f90a3f5a9258e24c70718b58c7efe744e4dd8e8a6d0914bca3e3f4bafea75376a9fecef80d0965dfd4eaecba29673e65e936148fbc9498bc5361fa4dd39669456a6e928b612213a76cc8a14d389713b399f972b68c57b5bfb8a597211dfbf9ea51678eda922163b89bf7fe31d8c63a3415ab2ec22fe319f322e35e4215b28ba65331cb6792eff92aa196ca68c9dfe388444244fbf4ca56e6c9db3be6ea6e13ed04b398f9189863267230348bb5347f37e038277faaff98ece5c42c4563846226b4d3bf17c12e98e0d0fd32ff99d29b22b09a842cf23da15b546fc377c5338ead14ecb34bb1f9e28a4903245ff0bc48cf21228bdff05b969d539484574a8139182322936a77903198ec06bad50ed9cd59a6d0864eb43d7f4a095382d355a924ad5030acdf2912a3d4f3a09b528c2be37fc6fd052d)
(pk 8 17 0x3398c25c55dcdddfc747cfbf6b17419268a40a6371bbfa70e2f7ed6ad23a51f36b1326c90bb35cb26967dfbe6451debeb45256d195add53826ac9bb3e38e2e791cfe4a67171cac9c1f5d84c0fb8b8e0fe49568b3a538425e1169d1f632526bf9340c6c2f47de326cda4549b416cd5a6b68cbc454df3dfe28bcfe15ab0ac17df813dfa060dc759b198bc6ff181922aaeb42f03cb8a8978c6ad7b4b431a88560b7ccba4af156a6a09942632dec9c62f9b2e6509a5d4f)))))
(br 86
(br 110
(pk 7 20 0x31b481cc641f25ea53f779de16a95b48cb56bc68511f041946df0168506523be3cee256f7c1b91c948ff18cfd763787129e81ae80ceefe0325319dcfe675da4b9128efa70c29b51ea99e133180f97ff)
(br 200
(pk 8 23 0xd0fd1f5781ceecf3bf0781f359eef23f1e06a14dd14f292cc4346256704d599ec60fd6c29dbbf40fd4f039508f1fe303d35e8f46e90a688a6e5ec6fc3c95ae471ba8a0fc6fc55114a9bf4dfadd228df855f2d26e6eacd5a95435f2fbf72518c5e9ddfd1c3f7a3738ebc0fb7c764d8531b3c0c9b1d0da170ec71f1491d070ddfd7a378373f99c1df3398e3e32d4926556ba8f175dc42f257ad904a45b0f8236323d3de1454211f81c075591c3)
(pk 9 33 0xc4bcd7632ea4d99cd765eb5a4a13966a9343506ba5e7a670fdcf19eb45d9923f8a090700aba45ff2bf8c17d79e90decb3bed50fca1039940d036f88f11eba16885d09bafee5c97110acf41665e69bea893816a3cd7cb91d28670aabd97b15103bd81a07317f05a0ae8ba263bbf456834dd4d1308f77796977b3c8f0f4d71e5c95bf68cbd92e191f3d7904ffe67097159e1f89ccc47831bdfc7e9a7fa3fff7374c6e33b83dff05bdf45b0c4f3710abd6fc1f387246a3032a79e20ac0d30cd9067722d69ba639b884bd8972790331368f4d4c65aa8fbc8f59c50cfd5f3723e8c7a0c9ee275592e1376109dde45d061cb7f389c81e3a15c91ae4dc8867c6210cdcb0e3a10b8d8667796937d779723a0c9c61588b3e488fcb9c7240c8cd5aa8d1953d3c3290bb9766f5b03db46fcc6d96b9577b1a14fc0d3700f66646391a2d12b96063117b3c0dc726dae9b93a69ba15932b30acc64b9bae5a28c5e406fe5d518568b4dd4d265dc48efd35b3cb13e19374c82485c80d519ca6b8ddface48a8aa7964df2329ecbd9081a62ff9c856452ad63d0231e3cb06d5bd9cbffb3c7a9183e3ac34d51b6f156b80d28d08560b29)))
(br 185
(br 137
(pk 5 14 0x1fe6f5127fb4bd46e3272d26747d24cacf79)
(pk 9 28 0xe3109ee332d9beab1def77197b48de4bbc91f166979630ddd777e671bc6fde8dbf3c5eee679484334fe198a546f7d373d646074e36732acc8dfd399ef27f4fcfd1eed7d538c8fcba747e8567f1f8afdbdcb1481a37bbf5ed46f2064cfcba748f838df9dfcdc3016f1ffc7a9d02aace9eff81c223f086684af0d4e11797f0cdae6bed2b5c39af3221cf04ace586bb4773de5a6d0a9d3bf8c42c6428cfde67b187e7f6d8f089f74edae5914c6ff94e38cf5ec6f6933c4f3736a9dade49d6bb57094e5216816cd3f9e97b6a9fdb4d60a73e9dff23d4667e311dfa7fd6c0585b16966b525549b1bd0c9eaf650b5db516a68a7b5e380b63a9d638284ee7c78a5342b3f99c662711d2f4dbd92e5b3d651e2f7138257de74f129aa48ab34e82f634ff5d4e1fbd3f934de71ed7fce347ceed2630cda76f07f4631e3aec9b873cb31110bfe5253a759c372f6a76393a3f3f81a6b7fc272387511ebbdae47ff4441b9fcf0e0b463cc83816b38c6c641fbb8467e03b1f960bf97aa108cfc8e5e4fd1ed3891e3c644d86fe4d99c9687e0b4936c7da02d49c6fb069f68b5a6c447faa20b40d72c3fefcd62d9c7e3665edcb722cfec5663beeb4da7a6ad987ea72694cec9))
(br 196
(pk 9 27 0x6b99c3f3b986427a17f19e24405b4e96a6e67f14d77e0b2d1575c7dccfaa78d9888185e65f3cf484077f413c4cb511887e6b323f9a0bed14d759a146a1f889e81898f1eb0cafcf359fccedf1c6fb0bd9ef3c7a42c5ade9a6deca35cdd867235b387e667199535f66fbfeb60bd377f0aa031f9c88b699d74efc4c7a5d1e34e15fd9f36b3f9c99c6356a923cd68a067e26bcf549770c175ad34df911423e79ecbae22be6c8cca4dcc7ec45af94c10fd8cb3755aa4c5ae226b22b7c0d7e73ab893ace7cf36118849544566c8ddfbec4c6ba8a51974def65d3d29ec24dd1bf6188aa2821335f2c2f616cdd9b6b94f867a53c26824d7cddf9fe26fe2424d735a24dbe615d3b6496b69c99e65d71ff31d71312e18918394e3f2e2cf178192130c4b3a6f35c96a239e588fa7275eb0dec7f6baf613061091f97198fd3f9c81c0c491eb32556b6ae889de1a81b89da3f54e098faa46f04391d445d061598694936f4f9b97fc1575dae647db0dae47acf3d8fd3eebb2ecde7b85e4a7bbcb49ff2e7715415754b667b96ba33f427d83110b)
(br 42
(pk 8 29 0x146033347849bacb8f56c65c84d6524b8240a43b4454a66d1556a4ce5c078b40c1e77f348b43fd77fc1548aefcdf9fd0b2cd2856d51e9b799bf863717cdac5b1487e2f826ba6ef989fd91e29035d92ce81e8f08a5cb5f253d9f65e14adbcb4f2248e6d53b196613d08266e0560b349262636b0988ffb0acc65b77fae47bf85a254d12b4fd524d7cc8a53fbf1fc77dc659e0f096bbf29edfd241e471d895a3c26378314ff10e21f94f5b6d2752eba3ed6dff3fe970858ef983816136cf53bc43f673eda4fe6f84575e4fb060ada54f6ffb54061678cd0554a256719d2e63127f6215b2764b933cd231e7998a48ecb897672da3cef1c7c86fb7e3758c91e3f3bc6af2fe67ce833fe8a7fe0711c3)
(pk 8 22 0x6f9b58e3ed9039ee3b25ac27a05bdf8a7d380b796ffe933d4e0711c32a5df9af5cefccbebb682dbf52a98614b1ce8ba7ae40b59cf14eb2b04dac0b72e118f70c442ff2d1eeb9c9242d2fdeb525dae5b0d66e27f325e6d1a885aa0a0653b5c0d6509576f35b19b7891ded2633d6a9c427fb82333a8c24f47e6dff82694d73dfc7efc0659ef9bfa1fc134975c852165398c98dfd6a8ca0c26ff97424e45b670a4ec72daa7d3972154e0f6791ffd49266d435065d9dfb)))))))
(br 154
(pk 9 29 0xe489641ecd9025ed1cd9165c91c8bc80d0da5629f1885a2d03566db58c92cbc44effa6be6e584fecfb653af1022630917a67738ff19b6535da358c930e5c4923f68b5e46abf2f65fd7e926097b8b12c966c6a0d337a6dfd0adf30d5940fbdb0c7a357523c6a6f928339d25c8eaf28118b91a83d1bb728ce41b0bd71c994a892c595b5cca66a2de1378fd8739b78819dcdf07a042aaf6b89944ace4e2532c59c73461796a05883d35ce8e51a4ae8e771b5d02457d9949491e53545717cc5bd9b45c5a7dcf827137da6a2d49833a6d3edd46f4d65318b2909662523b2a083c4bf68b5520981afde516af57e8a9d4429f058b806952cabdb8c13b33b9b7a706ce7bf646452d765b4721b67055fb04db6ad8866a92506142c5b746884eb6bb68788f09b16dddfa68caf677d118ae86533a55abe625f275f0e2a9151e5af39740c427761b68564eaf0260fa3374ee8f6d77e070aa4546b9d95abdd5cb1951ed2af1a81fcb5c40e772d856db162a9a816b)
(pk 8 33 0x6b2c988bcb6d74dccfc77d8c5423501b9d7c4653472fd5e0af9b6416d94c7e20f2fd14d7497cc2f520daad7586fb1c7535a8d3599e054dcd78e788d6ebfd2b49263878d9ae2c5ef29964939f02d753d19d3cf45e8d7f4d6457cd3701a6bc724b1e2c67c0848d52d2d5741747721944dc48dc0a2c2e3a81c91ce3b5c72a12ea9e6492472343c4e094e6254b50784d1661b3be4720cc856a90292d4a04838e1796a65c5062e9f9b468cc6b5b1fe034eb0aaca1599fb264de0deee3f1f74fa40f27e24268f46b68d8e77aa7156d5f9f75b246b4a2fe6eea63284843e706649c22d94b29bb5d917e9dfbbc82d6556184d524e93a50be14ce7256d7897481b641e1f9baab2e84cf8c70945b681ab49684e0a6e2aefc4a4e210b9c8553583e688155b1220b))))
(br 210
(br 96
(br 166
(br 110
(pk 6 18 0x13e4b9ba6f95ea3ef6183c0a7cdebfa2901d749f8b31d389c0a0f250fc5e7a9fb55268dd0afec78937f5236b3bc52c42b49)
(br 40
(pk 8 27 0x18c8ada0a65fc4e5aed93440b522de689512368f7893341c932917494451ed977a2c54ce1f0147e5dffccf4922d68d1f99a2e28280a54bc15459282b5c1e7f4848b563f9116f5dbfa922b67b69152fd5c4420ae2ca892923491556b0fe63f8bf2e791f977ff0bef62908b999c9e7a7ad41e7fd8c2c7f0a41f5c53f08df32f05b2e3b035383cfed1850bf9c4a7079ade9ea36479b1fd29fd67790bc164ae77dc56b8a4558c0b7cc679e791fbfec4ff82c557b4972c73074b863f983d5604fe65e6572d9b39c12a2cf27)
(br 70
(pk 8 28 0x2f1d8fd7f4a11f70fb8d1e63a20fbfa0b07b8e4b5cda107c1a7e719c7240eec0be281f2a43203a0a684ef6fa148a56ae9a7b4d09b8aefc685cb7f4ca947fc29b8cfecac5524c493fd1581a1a37181915343f17e8bc4df256b84c06ba2785614f726a44bc5249542b59f35db17ea1949b96cf5ecd648d25c7843bb10353948d79b38d560f32b5c947152d156b9950afec984e097b29c1516257f24ca44fe9f5c9bc6855bf05cf8e4ef3fa547a7c4dc1a7c2a8af7e632da1d81d38c667e53b393725ea407c64fa959783e6b7c2bfad727)
(pk 8 29 0x1247f3ef0cbfec24b4233015b48f8adc62a7f757aed9bcf0387ed6451fcd0838e887c8666e68bfa5ef4f1c58c944f6c9a334e5160767995979d083a53d26b53f8ce49bf27f15714e468f1ec87eff99ed12fdbc4a6bd756fcce379156787e070cd46cf2f0ff91e6c3feec67ff8f11af676f5d9b7b1fcc22684ffc32c43fbe89173cc40e2f4983dc6d713ef6310cc53b1e7b542b7f41ed72566c448ad631f4f07cef1561255ef8dff0387e1eb17ccbd5b5266cfec27dd6a161a2722a864a7ad5e41f6dbfefb9230fc0eabc7dffbb78d082ccff999f1baec9c77fcc136e5a1945b2b4dc48e48d6f7dc9e7c6b6883ebd8840e920993a5c066ff3e0f49a37538a6d6aaf35ede27c9d235d88445fd5ee14037ffb145b4f6342caa7308a4a2f6bcf36c56864bbe5af608b5c90382d3e212941))))
(br 158
(pk 8 23 0x8dcf034d50b5e088ab49542abbf267c420b9f988edd51268280c24eb09814131b25c62bd55db942c2850d6fec9631490952ad3acfe1282096b0866a6e451a177ed724b97895094c12d613568143f719a3e2d7678ac6355b0d342a9fddfbc42c54bbf2156a6ed722a642a8b7ad4fe857882c9e12b25dae1f15aefa65f336fed1933eecb2e848a0ae19063334b9fe228582bb50aa8d325d6154b45b46856af15c59b23542ca2376f3cb1ad576df4299f3a05aa372a348a216b856d6c4bb9f)
(pk 8 39 0x2ecef9e1e29b57e85aa55bfbc2d5bcb23acdcbf31b6557f35eda6c298b13c120b904cbf05aaa03c4e72ade9f0345819cd89598d6abb6dbd1370bca605c5a4e82d3f26da7884dac0b9a57a2c48170208105bc586d12cc16147ab792ad73cf51680b2935b38cc679f4d6d138b8a9742a89eb8aa2220531b0435afdf3a909ab406443ad688212bb755fe6c068d71aa675b24eb6e8b0b02eac4f2767c0b634d92158eac4817882325ae1733929744f6537fd899b0b4580bc5fa4e9f0e709084e9f69ee6e494fa14b2fe89d169ae09242e159aebd2e40915b22b785aaa1745ada50a6e27393ad71544ba154242b312498ab552ea2788cc89417822745b653442ca250b8e6047e2a4c4240d6af10ad562f4e83c16ea8105)))
(br 72
(br 166
(br 160
(pk 8 29 0x2acdff2af718cf8e9b8cf46799f255f11945527598f3b2c44fec8340fea93ef2e677e94d999215423980df31f18e63b34e55a287747d6665a379ad151c705a15426ad149cddf9420687e62773ccf89e867681f5789f5c2780e1ff95684d3e7f95e1e0a6e2af5df16cff3984e2a8c514959542b6b3c4d9285bf4c6af3675cca45c73c49cd6f9f23f68f556134f978c5adfcda78ec92d19dfdc56ba7c9f131fe278d1d93fb589caf0ff981e939ee225e9359a16e237ee36bb65b655ddf127b7e60f14abd5a73bd82fb8a6e0749b8d3e730b26bbd1f329374524f7ebfa63696d94f715665b57937f98954df80e54dcfeb8b663dd99cca731f9f30f36a5a2f27df34d42aa41f7b559f35585c1)
(br 84
(pk 7 32 0x775ff6cb5c54ee936d0814233fa7c1f052768ccdf1f2b091fdb4e5bf8727dcc2dbdc7efea2c16cbede07189785bc71c416933bae2cbd99975df23c7e736b0a6d405bd89f66d97dbc7117b55fd1081cd6c5fa4e25af4111)
(br 40
(br 196
(pk 6 16 0x84a7974bcf37105be6c75d9adfff2ed232e3b617b1c42f982c026b7cfe5c0c7105bc81dade9fbbfe6df79ad4acb62d805762f05)
(br 228
(pk 7 19 0x225442f28b2db5bdb6179c463ff9e5b7b0256db6fe9160122c88c79e33ffd88212f30ffe9a7acaa5214bff667fc556a14e7b5bc24fe49b1852438e1ebf8582649a452e617857fe688bcdf80215051fafeaed9ee2866972d74838fe1fd77adf4eda8b6aad5b69336d4f14adf9cc94979f)
(pk 9 31 0x63a2091bf2a825e14ae2312f0294f39e7853f459e0fc6e6719e5291811d12f3885e010cd9ffd0aa9d6a1183c7e92302885fdcb8f44423e285ecf6d078154638ae2064a5dd2028580c45c547cf7bb0aa5c2915339fc2605ff8212ab614ed9e46b2f1956c7e33ca843e5fd51b6cfe7211ff9282c86417ae31730fc7ba4d6c14c9aec3f2dacdfd821fe6d62667f504940c265e3198856fe88a687e7324af7b56a4ad6a12f2da8c76e289581a68e21fa1967814e60b7f58e1785e520123fb6bb3fef733d3f17e902c4624663335ecdb24973393c10e799f26459fd9e0a66c6376712d9e4576cdb79198fc2a1377814ce7b96d9bff85bdb65ca7d6f084cc0f4613cbc23168bd888846858b580563c323fc92db366b33aef8ac1fff41fb5be080afea49885aa3229f2ea561f8dadbcaa66499492e2f9f1565d222f6919de45e59e0a49fe1c5ecdbd23cfcb87fd8d7ee3f2d8cbe7dd97b6519545716b364f98804db0bded9e8ce7f2a98cb6008bc44e5adbce50c87fe9e057772402a5a684936fd77c492a99035692bc43f09aaccacdd98b6160d083ebb6da19491fec43ffe80f24c4c57e6658236ebb9853)))
(br 50
(br 228
(pk 7 24 0x1de5e9f890bfc8ff690efbfe0b77516633384609775258e229f290a64c2f779ff6829ef5699cfed1638021182d272b0cfe6df80b29b513ed1719ffbde4b7b60a73dc614ffc5e7fd6c2305bdc3dd6cfedba303e8f3597547fd3bd6adb110aaf107a7e69ff8a43ffc92a8180dfd3fbc61f01bf9ff112f33)
(pk 9 31 0x1c397b2a8464a5d004b88bca42f0b0a56c6782c9ad5fd398c6db393f8bcdbffbbab511331296c667314888859574f6399f3cf59a2d5684ca114ae377c0184622159492347dc5954baa3498ff2d8cdfd6b18d34f4fe8f2ea8df8708cb622736b79ff008cdfdc70e76c5e3f05242b3719c3b541e7238b2b459fc165b358883f243949db9ff3dec6caa056d3b9ee8b41999d275bc77c24d6fdfa19ed09adea79cc9187edb08b1ca44263884d6f9b9aded3c7244db7f3969bf6c518ffe9df0cacaa1587c539714f219622736f8c2b6b7866443f4dd711e5a0b3e733fc05b524b1d9550cdbf0bd8eb649316b1affa4fc2b3bca4b69337c234fadfbfa7335a4e560298c584e16a8c84577c5516adf89cca214dd954a8c8ffb5c14a8caefcf8c4ff432cadfd088464c5618bbc233fc0cdf179a395867adf9e0bd88463133b31ebfacac2349856b5110084e935b0be2c2f138597143271b19235d8b9853))
(pk 9 30 0xa60db73c13aebe62137d46b31fd2b08ba67f7acc4f02ab4267f4fca7990144857712f33e480c27c66a9289ffe194a8c97ff405015e5251614d6ae36bcf85e0523c1b8a27b5a804af27d75de11a4e926e49e35b1eed56c8ece49ff2254dff94724a362af2d975fd59ed8951e5b4f8fc29b490ad9ed67cc4e5ecbb4f617e133ccc63f24a456de89f37970e1f866f265a310fdcc6210b5ab4445649c62f0a6d887c7aad065ec11a88198db6336b84c5e4fff056f692b7e009dc3f1a19f33c5591cdce41627fe67747994b66bcaa8b1b6dd252d974ca1187e0b8646d93b08ccb68b07cca9367e9e178273c1f837f55ed25b6d99608160bfd3daca414f6897fcd7b148e1f8cc4e604b124605495d9c383c8b065d6d96ca710a2982ca429ff9715db6f8c212df97166cff984daf042ef3f2e3f3e602b8d231784d77c169b80baf3f536c7)))))
(br 158
(pk 8 27 0x8139095a995b43de041f01925edcb550952240b8d1cf77bc814c82ccb46af09a6b15edb7569ba6513c3f1ac1bbf09a6abc1794cf992e08166bcf1acdaab11548ff32a59429a72cf578ac8271e7d54e3358a46bcf55417b78c71c864a804913585ac5554163b94bbe357aefc92492d0277414d2041b3c16c331abd64064b2036b639a296ee87e2ad572f9049641425318cb2e36231064293429a13656156b23e634323881c66c8c52d35e4924890535beaa35a58c7e484cf9f)
(pk 9 37 0xa6d7b5442b7882a3b28daf4984b2b47b2e42d6c74ddb604c13594a58a8ad6384d527ad215a05d421b39201f8296757fd37046591998ddea37971bfeb3db0f204f42b6cb8d1a2f6b7bcaec0e2099425242b5a9aca6ef9fdff16f7f41807c1519be5929ed1939e9a084ca3f576eb1624ba9742aae2129902f81cba4a4db7964a7b3d5c4ba1545c9bc59026849212b8d99071c2b157235b683c294b620a71db771b0b3c2b0bbfe62727f32a2d2824f21fdb36224fec16d8f43d2c59b163b90abdb83b7152673cd93585c84034b4a25cd1f87cc5b3fc42c37f5ade3f0872b07c81174b253aaf62a8b7fd9e9aaf23e493c2a6d8b644296756dabdff1567a2d3524e55500852129a06feacce5246922c541d1e421185cd6bb429645e33578d6964a5d3d755a843b67f7fd024765e28d7197e2784de42ef98d0a190ad8e0f030057b3f8abfedb458cac5375988a69e9759e728127092e4feaab6c4e5d204945dff2225f2118b51665d1672d6319b926bcaf829704df3d7797338aa492c0c96526fec11385662009c8583f2a6c97b6f983f722decf545241615aaa276de599f0a38b1563b8d3213138dfb3c3f4dd1a9af2d92105)))
(br 84
(br 166
(br 112
(pk 7 22 0xfabc1638879125d1fa7c66ef5784c7bffc62f41fd99c99f6f411894b967f76de7f1fbbf569c9ef97147b84d19e7fe4ff79ff220969008a47b92c535fa01d060f33b5daa0f8289bff78b36f25816bc1fb684dde2957a2c27c8c8472d76d72d3444f4ce7f4145bbd5eff95c73fb89d3f25b96296b014421facc54960b1ef269f4172c4f97)
(br 160
(pk 7 21 0x1a251f9774521991b94d7af60a5e84c24bdc53c42cc724d424b416bdc11ad8e3f8349e0f271dfb8e62da6b6d0a4c732913cef763f8bc164e7f424e6820f61a9cc53f775973dd7606369e7bfc2a30781849fddc0644947e1ddff64fec36a9145eef3d004d3d975aa6453e4da7fa7e3ca7e919e584b0d526e84cf473f117c1209fc18ffae0b9f)
(pk 9 26 0x184c67f4a125d1ee3f479de7ffc99823ff7f42442035aebcb5930439b2eacd1eee1e72e0d6394916f47a770314bcadf9974b3e7796a0c42feb9966631efade1626f8e4afea9c448ad2333d66f1c6612a73dc548a0f05adab7e23ade211cd9833c71f842e639b58a417cb17aebfe7aa30945abca77779097fe5263b98e23ffe5b73631b68784e1666dac3fffd6ac40572c8462f22871cc7e5d9827d6f34f5aabd9b0b422907c63668b2efb58d7cb059785d2553e568f32bcba7c7e14d8ff8e933d31ad5ded28ffeede7927ddcf714885cb07166770314dbfe0a68640d9babf4e5a1fabce6cd81c5e0b822eacc1ba8c1ed73ddde635380f1e6ae1251fde9dea37907b698dfd61d25df72c0a06825e61ff896bc8f4f8589a0c2b5183c8216f253a517a7e533a59aec0d710597504064ecaa0382b3621198e7cb3974e237b)))
(pk 8 33 0xc7fe977c5c4e0088863e53fea5ae20b544bbee639951272db58a47f0c60615e8b36d72ca4648a3fcd7de96e678edcbbbd83ff2ff8a8d6c70b8a88af6e40343f17ed5c5df8563ffa101efd079712765c79330a6ce6f34b87378c0902e5d50c82f031fa641f5ecf4ba756383ff223663dd8e332c974ceef3d3a8a56c18e3eecfe865660f1396d970b12e7fdac1e0b25a56240828522848b5e8658ea756aaccdec99b12399a106852e4daaa396aa85cb6d61307c4f14cc844ff05c5e74f31a190955546b313decf2b3742c40e9caefb2e1cc26b3c8cc5d4734b8a81494841379f4a0b2935aa21544f0055e0540848d6978b))
(br 204
(pk 8 41 0x47b1bbc2a90b8cf64bbf3970b5c8a7581bc56a7f732e99f02f98bcb69d1a1459b732aeca4048864e535ecea4b96dff77516445bd77c1490d99711fb7e92db60ff1f8b9299e18e0dab94c8d3dd65c6fc3b994f1ce93297e39aefce9fdcb8cf812f1cd99879481691f80d02520d6939eea1e5b1c856676c1239839a39a5cc731e4c58d19d616dcb69914aa58edb32bbf4a36c1ed23f68bbc0c5259774457366cca2f4b829f125cc141f938e6820f65c5e0092d3e5b4dc5bc2ecd89c0a290b)
(br 228
(br 48
(br 166
(br 190
(pk 7 24 0x148959eefffacc292ad93f89ee8c70ef47116f5dfcc50ff47faa42a05270cd8926051554dabce77b18844a57b8b3644f03c92f6e584f2a279a138a78fd9e29774f9ffd7b714eec5830c6667cebcafa97910acc633ab50cc9d164bd1)
(br 200
(pk 8 20 0x3c8a8a50cbfe0f995b188b68c716679084843fd398eea71dcf78f4f825e7baffa2cef6318ca67415795199fa79ff67b8ebce3693dd1e22dfa219056fd4e88426bc52db29e014cc27d6f399c65b2281314e6acce791a76ec5c4cc33af69e3ffadf265db6daa333987eb31c52607fd2bd3ecaa937cc52db59b4bfe095b0a76eca2ffb94ac0a279eb48a6cdf0fcee9f5796dfcef2bc539e9f2bf5cce578e73efe67bfe0d002710a62c24ffed0023f0aff76f27db2791fbfae303b8a0dcf7578f721398ff26774a41e499dd29cf4b)
(pk 8 30 0x1ff3b84b6927b7ff69f9e0f7741f06410c9decff913bbbf433fc392653614bbbf336eed88a7339f53def6cdf31a3ccc033e589b7fcdf8714d9dc440c63bb2effe0a0024e157b3a03b6c0a38a7c3f7f0ccfe6fb8c5364fede290660b46ffda8018b1a79fce622b55d9473a0f937baa9b458a72b0abcb53e0fe599ef9bfecad16075ece3bbaf11f22a70307a2c52db5795fc724008595e62d2936d99e52ad09ad4fe0b4b274b78af139ae073e49c32e29c6212a8b27c2c14af3388a2c0c67ff15e4f37087fb87e6cb234b14ad8633311093fad56fc4e69e9f5ed164fa4f746782e567feec7947fbd4acf72ede9adfcefa7ee0c82cbb2de5dabc0d52da8f14dab4c693099fc1697a23c8ccf3b79dc0cbb0fbc4ca0f36f92c4337f3ca593a165de56e5a2d5ffd12c0e93b3)))
(pk 7 31 0x799083b5c8ae361ad576e635abc4296053f3408aaf653cc5af3dbf44b8b5374e9a47e7f46621225f8af4b5b0e6124238bc81bc45bd9ef984c1410b99427f155ec955dfa4cd12f6c1e153de753ad884dae060f01e053a45568e297177c86cc16dad2c9cf295ff12e92163b81db586c29ba755ebb7fd9e9a274082e2d3ec7))
(br 24
(br 166
(br 64
(pk 7 23 0x71abf8c3f6b8bcb6d6387f7daa69ffb64d58b33edf8e1d3f3731ddc1e387f24989d666b19ffe947fe7e44336b79cb526770055e5b110fcb32f0f844a47873c9de29bbd95792a593f3d2d7bc710bc49ffcf7915ed5634a37d1e629f6ca59a64f6f2ec529f9d027c7fee2f2df89dad3a655988ad433dbcad4b0bc483)
(pk 9 31 0x1928dac0522985e01111207d742fb312dacce7a07eed6ccaf6c29e258a49958c40a1f9301b6f1ccac42b305b4abd8e6392c1f3d58a1582c0c98804e69f492915fb7acc8a0f6b781fcad6fc0fa9e9b9b7c9a9d76538f4f9fe933edadfa3d354acf44acdf47c1f9387cfe63c73233bffe949f290e1e7eef223ffc79e6783e3887e2f03af642693f94f2d888464c190840caefc9ff3182700bf833327d6fc4eaf7ccd6224b0156ed404bd1263f74b3fb6cce13196bd3d6ce5b58b6bab503ff309c1fb318f149b83f3e07d6a22f4f03b3d76f98296f23c52934fdaaaf4dc0a4af4f31494f83f3a579fdeec52065260b0c71f3fb6cce53d769f9ff066dede3b003e4cc49e3a5854658c22fd24ca7889ddc63b039fdaa7a0bf4bb0314f3be039bf3f70ce958676a1ddacb799e073a79019bb10a5c3367978e33322a9c9aa53c7255dadf8bc424b110321fd10b79e6ec4f62935b6c0c83e4faec5326a3314917b4f))
(pk 7 32 0x1ceadaedfada54884665d897dd468cce6c473af5ec2b6b2056aef0add421924c8b6c5deb56d2a35bf8c776f99e68f7316f6de9d3f8ccbf778bcb61fba1490f824c41492059a31399107810ad81444016b5ab94ba2aaf19a69380bb6085cd2e49469fdb62715b37fc38c58ea953e33dcc2c4bc7))
(pk 7 24 0xee96c444b14a5fccc4422acd96dac1e3110c91af6e49051ae6b6d8e097f534549c92343669f24a5dff458974a13762970b00cb60116cbccac140c80cc99a7bd3c0f81f2763846bc2f290020c14662fba63855c62f13f2b6d89ffa2bc5bf99fd16cdacc421f35a4cb781f87dfd3ba5270e960b1ff00844a588423babffa296dc957)))
(br 111
(pk 7 28 0x66f1735bab337744e3b37cf71ef7614df91cf6f4eb8ae3679ca2dff5740816b27538c920d72c6fcb64affa7cf4ff94da5c2be7d99f332acc4ca709ab4eadb9ca044e1e1fca6cca73393a8fc2716be6ac16812da7c421332a597614dae91ee639ac9944e9304654117)
(br 75
(pk 8 29 0x8fd96d2e84b3d243f6fd6d92acc4e05628b0c47f27336d8e3db931894d8671e656f2d5459ea379d1beba25722af6e48ef935a139ff71f76ed5db6936cab47e9e64553abdc79e8b53a773d0932964db3bc925b189368fb692de27cf235739bfead77e8b399a0039ea569903a7309ccc24e48a5945a4cf9240562ea59c0895ca27d5d773a160fcc5245c6cbc58b684c4e174b85d0953965de3dfea06bc5bc30a052ebca6c5d7990376ca672b34fa2c3bd5eed9e7b26127f31572d66ae81db12c7e25b295e2e2ba7c9caf930462bf)
(br 57
(pk 8 30 0x65ef03ffe7cc2d237627fc4c2b662104fcab516feab8ca97408c49773019692fc279d823fbb6f2177288a0504e7244b310287f765ed24964577e49130cc9c975685cbfdbcdd15c1961848851e5b2fd3a0f72aed1631b31125cb2750feae960b015e5668d05c94093e9221730b8f995f3ce625b34faecdb9349830bf417e924bb311949cb60fccd24921e8b71ab85cb2227515d1642810853ae649aed24b2738236f04269f189385c42965fe530a84a5d5762bd82cf34f81576930df0515d8a0c97297b330173a128a2bad9fd5f80a44b314da5c15624215c1594732d8fc3c6f60bcb1a47e822e028551577e865b7469883c8a176d25a05160b1125c9ea449fccf30fc44e62bd5c142e24b28b2e61fe78b3a32107e5747888852cfe938b2c473e527b)
(pk 8 34 0x57063cf0b7f577e0cbf5b779392292a041e5b258a5706bdca332c802d27520c682cd915dbb94fe62582cb36671acdcb244b162d909375f9b69701488d949abb5ceffbd1a67ed1e5cf6e5f8e6448d0f1cda7bbbe1992a05b74c82b104f05652cc935b1f8b6597292c66efd77c5bc1edb6ddae8d78bfa7510b6915ff4092e724a9ba743f05be7cb15e35bc3f5b9339fcdcb7753a25f96791baeffa65019228b109b6a70788b3ce57b40a7db77f41673924b81657b3729266639af6db77526075ca224b8ccbdc91ce340a2b90bfecf3e63f62115f87cf103e0a21194a95f970922b6e79953f319f3f3a6dfe97bb32f70c83ce5ca5946a044dc941f529d09409658a2c1602e74af04975d8893854a589e651f92e2a8b39310c43e429f02a497e0b17)))))))))
(br 178
(pk 9 29 0x25a052535320eb4bcdbe6921a8fdfd0f207441fe78eb27174b60740e9929ecbf68a48586a131686b75c580bcf0925d16a658e1fce903b672ca6b56192d0f3d66d9e2f09af69d1a99e165d3366b2742e4a6a64cf4724c0827a22b7a340fc753b6cbae46b037329675bba92474d4e8929027bf650950252590597e4b32b6c4e13b7094ceb23a65de25ba7b6e05469cb999b33c7592161727529e84cbf63ad4efdc65acca0bf901f3a974d02d1dff3f89d0b273362735c099e3f3bf12094b049d664bbee66798e4c8946baa749687e7f492055aab4d46bcb9932ba2722d2bfe4bb90639a2c16272a1a12482abf761aefbe64b8c73a8b49532db0b99b5f84c13470bfcdaf794c9d6b36e9645b8e25b6e3f24c5902e4ca1397e246b092a6b99e866b58e5ed89b3cdcad50fc47e342a2d2f6dd25c92d6124b73a9)
(pk 8 36 0x4cb5829bbf3cc5267ded3ae6a96557189690b0d4e9ba3577ee2d6f39024738d8a94b98e605fd1af3d971ae6e0a6865767f90272eacd91cbf742c725cb6db07b6e6559a7c7f00d2ee302a8c017f4ca6bf172a759e0495b9e6b2533fb96a43364494d9fdf9b652718fde4e43a836cbe6470581676e053eecf72c26a9077b3c42db5e5c6357301697efd4615645f3dbb9545fd13bb7e53a11f9d639b29b585a2f60bf115098a4eb4c98dc6e702b3db7663aa7e9c11bdacc0a1e005bdd68db1ff520629631bf562ca5dccb6cb89704b9753c51ceb21924a044ca9f4b83108b8a8c9ad2c0f4f888d65d06a8b6c0a12cf328849c4932814248e37aedd5020b1ad2a7c4e9d8b))))))
(br 183
(br 134
(br 169
(pk 4 14 0x9d16f428a45ea892b4d972db365925bfe17)
(br 160
(pk 8 28 0x18a29af07a1fb48cacc4f25620509a94d72c9a41622618eb6cf21d3f04974b3622a881f557393f69ad18939345cd66d4fcc95579c31076c66619a73c2269db6287099b6b62f24641b8356397325b55f92cc9c5b1724c44e70a316cbbf5583d9b6184dcb2db6c2b1388b5c2ec399ba888fcf6b088ef13d49eed277fe4b6050d8b6458b5d5a6b5ed06022f60fdbaa8bdd48936856690567cd81264256b27fe42702824d8e8a9820cfb885cf9580a6909cbbf112bef7a0f2d9def1314152b285dd4fc4ff2d52674462f71eb6e3e3d671e96c8825a97a0ccfc3ff)
(br 143
(pk 5 14 0x20b16dd4ab5867d1103bc8ab4aade26b4d)
(br 158
(pk 7 19 0x69a14f26d816231809a65de584f9594f9e40a0231dac39a09051e914048755b94ce21ddde6045bd851e856b0ef03a471d576c5d3d0649e72a5e5ae8d35e0413f662d321de30406073d6d8569c2891359014fe49dfb4459a4f9dc44b26b0cf6f49854e9a82690612db49b6de321eb4d3ec2076a965ca4e37a6a0b6db57407696dc0b9)
(pk 9 34 0x313919eb79f4ee95baded77f46b01657023787dd3cb0d9e5c9ab101819f2030a2f1d44b02b62de394ac6ad903af67d6d3b938979c8134b4d958fb0192c2451ab0c9352499f428bc4e13738fbdb3a837295830e51e067bf6e73536f5c9d3ab4e793a06fb274a38cbbb6e38d294ba0731367d4909b120526ae087a3ed87690d89e04139f4abdedb496dc6777288b64516786c0e158bd7b09b11d63ae73e7249dcd925f4938e693d32b0a75242b178d59e392754f2c4a75139023582c7ab0f8516b8d4ca851796d376d07c278d7ecfb2721d553eb9cd37563b962e312aa80c918fda7fc9b60a325ccd2df9243983a5d45bcbb4925616d4045bd6cd2872055521c1fe27cda6132eb95aa8f81d1e5bfb428bc54f190618713329a89de5561773a6b58ee4209d04d595aa2f167b96ad6bb0cd6754f82869b10b815516cd9a145e7dad9977d07d5572d3595ab4d6ab109d66410ec604a8ba40472c57bcb6e50ad9c0c954440e6c6a15e9967322ef91d6148717b9d34e36239270558a7fec0a450989)))))
(br 146
(pk 8 28 0x1e44be117b9c8bc8ef5ee2bba00aaa4386dc9e59452990b87d4c8ef843724d2440db0bfa15c90725cafda45a50990eb096c9709b4ca8772287047eda66645d4b08bda607692be642e150ba2f2ff63a7d54a9e5aac92972284c8765751c92f37054eed2c3319caae4bca6e2f0ac876b13a02053084c4ccff68dedb127bcc4e4a4c26d293bb6c6f6ce19b60230f6c2815a44ee7732646973330b815019a3ef4c732674d35c67d2d8d45e077f7af0a5891f8ea2d974dcafcda02aa85e3c1757a39e4361333f6b77e7354ed13b4b1dce698d0383c8ea8a6acc52034958aaa578ba028f4b)
(br 154
(br 171
(pk 9 33 0x6181c80d2b9f2fd26d0bf71d0222ed5548dcd8d4c594c2a9b4808d591a0594d5a0f2533dd86cbb4a6a050ca1e7d26cc4c7318d20e6cf35519f9455a6fa69d98fb6fb6b4d664e2029f31bcb46ddda74c61589e4671c2ab29acc9fcda51524f8596ab94cf0179e3c1692381c0127e0431796b491c0156fcd98f556de2f0aba7b31cc45e00acce57dc25484056d5e36da5f9e55530edaf2d1523bccc60089d9bc73ee0740856b30aa9d2fdc7d40dc44ad2d619c3cd62703b0a68ab648eda630b2348295a4bf59a748d7d3598c540e47e708773e3a04880dc3ee0be8349b4e8df40a0228802bba567ba355edb9f2c94fb43bcf9a88952c46f9e88838a923841f69f4ca87d828e46859e794a76b7310cb98e7a6c72d8bd3e378b7ce6654b95ce9f6d8aaa7c6cf7796b4594d9b2fd3ad56172bea9c9454227db3274fb04a719b6dca817329d3f6193e38a5468f5841c0b49488e66d912ab3142ee87fd8810b53a18f3e2a8daabfae566df6fab32501d7e11c233d201f4c15b36fa8e2da04a99f2a5e5cf3f1bf69b06d52fa3f4f713efb4a0fc313f3f331ddb57e3dc1d84c361e51cd8e0b57b9d851d663bb69eb4b09180c9)
(br 136
(pk 7 29 0x9e474a06d1da57b404d6fb6559895883cc2b625c70de633a079a5eeee1845d1ca830f01257db1da64fbb1010b9a2aa1efb2563b4d019f0d6f4231a8ab96dad27b9d576809f53e9a0b828f9d6c98c0c71729e6db793eebb57eb96b323cbd7108cb6328d8a9d50200abcfa80a68991e5be7)
(br 176
(pk 8 26 0x73efd91a06878e7a5ca2f0b84e04d354c79de0129ccc7d5b58ae79d65c8a8a6e2b2991e5e0b5c5a6c714dd1a0fb485d2801c95877cf5cb2605dd1391481d244417d47fdb09e96d77c6f3eed5b42b0b3ec5d3705d9406011f675ce3d4aba1de04947d46ce91e1641730e2ba3281ed46c06ba6c0dfb57ea754f24175d3bc025b1cc6c9d9bb9c5e54be950a8f6a427ff185ccdaba6d92159f62e1317bff3473f1904d1b020707c44fa5d01c5d1df64f5ded7614d7d179df1a61b885fe9911f63733613f4f698c5d7198f27528561661b30a97d8159a6b4ffcc2b6873ec66073e9f6ba2abbdb)
(br 181
(pk 9 30 0x11d86aab691cc3c92048efb5d5ac04871d74cd30688f8e557963330d6af2943d4b3e79b327cc7e5a1d6baf65f8b2b6473e8947ee4ff93cf7406a7e04d37f650c13964fbe8fba6bbe4395f8e57ede8dcd8af0d91d6726e22f125f5556539d20263a7e0ae2dfabdb36d754566aa9b6fb3734d86d94c86b9df4dd8ecdacccbbe8e22f2dbba472211d9d1a130aa27aa2c75c53ed76d3e88acdf64e23a358e9fd93bd0ecd036b6fb0e3a6d369d19acd7117b5835274bba97a4731d8c4529778625334089e9bff0fb9e47ebef4c6f0fd11a3e7aba43504816d9b8fa4dc710baecf5f6bb0c8d6e51fabb47c232a5e84e7df200e6cd33d3572f3e06d753ee1c7daecd6ba7b846419f06546745ed6afa37aeccdb590d7da6e9d41450b8b5abd753e9d4a13f06ba44672511f2d1b6aa37a0a7c44ceb6630cf53de1e4c752fa2324cd98df607444d603b546abd3adba4d3470b)
(pk 8 29 0xd5812e2953e3d4169ae25ed04ee8f23c053ebafb5c55127105ebdc06914fa26b30714b8e17b4d94472240480bc51d5513d3ed91974d8efb17061024727994ba0cf5f6d963804058f1ef4706b346b4c7ab6d2da67ff8f323acd3e7d9d1511d3f5e06d049f1e7dfc052a74fadaaff2414fb1ccabdb6444fa3309fe3ce0308e776df8b6f4e85579155688c0abdcb47a35b4669f73b9b0894448f252390121dcbb96b321a653942b7d02d64a95fa7604aacfb1c181d3d1e810b435e323df2592fceee506cdb4e02a7820882cf5e50419e69dcc81c3578ac9013d485b496d6a2ec14a335984cfa736b4d)))))
(br 188
(pk 0 0 0x0)
(br 178
(br 198
(pk 9 35 0x549741307926ea426c5a6626c513bc1aefe04bbe627aa77271f89f6b646b8cea5b07b1aab2443819d54e0f68b8c81f1ab1766e6d388538e77e78f515ff23d1a1240afce84bfc2964921d8155beb9c40c2829b223448875d43de2c769a9e4915ce0525d68ad81091ab0f960380e4b4d989b6cbedcb2adf50a43b4c8a1302b9d8ecf9f0afd6563816a477bcb19d51a06a97db089836c3a5ce0db4e78c7860d8c787cb1868d03ef2758c05453bea4bf2d8051375f1081fb654b48154b915b8e39e719f8ff607c93bc4daf3e01a715d4a04e6ee70e67c1af2d5edf66b30f5cbf3e98974249c62813eb4c4e5d61cd269a64e8e56914c4c6c354b965faac4e052da3d85362c541d3c1e3c9251285349b1a636d1760462ce33a059e8d254fabc66d7e8502be68d2ebd78ab4b5da5b31d493e0adf9b06ef614fbba698c9f7a4e494734926a62c4d628a2a5691f1a2da3cbdc6b5e7de40a63d526b07ab15b1aa1019acf53f176b604dfa0324b65d56d79ffb0b726d1e8d2a605e4baaf7f7e66baac9c8f792a5484e357dcf81557c62dafc2fc1c59452eb8c4f84adda46b8d53242a5d9a2586b1edac614a3890b)
(br 204
(pk 9 28 0x33c2d548953acd5ad7144cdc6b6ce41b2a7cb2346a51751473862513102bb34c33a46b2b9d8e1de04b2929adb14b4d1ada2ea2b0b8d86b547a9daee66bbcacd4e5469724a2aea7143d2db4a3c2c1bb64c636ee9024e5edc85d6b778dfa51caba8a13e19244c7d754eb1c3c7d1f5c986730691f4ef19d467444a7f86b629660e40edb9c40f2c02f79ca8556d131e793a2281b8dcc495696824a8bf329c978949c5d47cd2a75c40e923ee29e8ff5d4fc8f838a981d701ce85eb2e3175289708276956ef13c7952c614925adc62f615b38dae542f8c984451af6cfda409a96169559bf59b4c0b8f638fa6c9f6a6484b9b3e899a5c89cca2a9ac38b13566d3d6f3989d1f22b9d8e654e92a38cf0b1ad2a68a4ca2ae7639ca7517ff36c0371b528f71890b4d7fd86d2654b)
(br 192
(pk 7 27 0x17502731d58d4ee5768d77393d4784c2ec95f98c6abb7fd883716399d7691a24b3c2b51a5ce7c77b99e83cd34e8a1ccbaab31a9dc8c44f44925d0279b57ad5b4d6f9c09421247b9a7d3721c1c812702967860297ee74717fae328c6292fc357dd1ef25b616d1377e0506f48cabaf101a5a40b93bf0c4dfed9b9f1b71eb49d509f327f965093827ce474a23cd)
(br 216
(pk 9 29 0xc427bcf535b2812c9eb8db6129d3b5e7c12e1cd97dcd28153b6e3ac327f08e5747ad9624d4b732043d16138a915869d4fc522f73bc5520f1a84a2cfa5d66e3c78c097454cee7cb9b28b638153aea04cdcfa9d31ab4ba13da57dedf6ef89d5bccf0dd3407bd9d13f526a03f8857bbfcf814def1df08051578cdcce2953d80ac609d5e295d8f2ad884e0dd77fe64ec584e8f4d4591e07149f4ef3e65d744ebc3bd3e6c6246706e5584d98c0a450375d69ed37680524d81ad77893e6c529a7d25b962a1685113f03528f23ca914af8713712a7b32ebbf62a5eb484f9e292cb64864a914ba7d730b32e5d18cdd6cf131619755ac773814553efb1384d1f662052d94f982c2735dea6c0b0d168e152fadae44e4566de205738aa3d16d63ec4cb24dc26059d22ab49fd23d277ec0a93c715ad33e17e7a26c7de399bcf09b5cc52c812db5826d74589752ca5489f9c09a5b6a3dcec36309d1c274e98be605329eed2ba692e942da4b40a178d96d850245b1b8dd4271485a5)
(pk 9 31 0x408035d7d4dc54291f6744916d635e6c07a42db635a50a44c9d653bb5e4ee38ea8fab5f363b96a777e01e744b8dbf41e725b4f82c8b6b66e48cb85cd0caf34fb48bda6d9b35a589cef2581d867765537de26560cf9da80fe5373953b95ae9f0197d732ca3d154e9f7f492ca8165502f5d660f3facf9b951918c996dca2f2529edb458ca527d0a5370abe9153ea75999495aef9e5c736b1382e9487a6e276d09964cac70a5cc0f929a2dd3816cf81ebf0a9ace7aeb302cd62f4ac38d130e796922942e65b65d8bfa4dc3c5bcf3b631ffa7cd696fb89d0b14acdb57b25258ba4b1f58723c1cefa9690a14bc715623373a1f03f5e6b0c3b4a3d89ad3acaabbee5975358e724fbeabdccc74d795edff311caeacd020f6fd254325b35b2e4e1f456755e27259ace7fd32f170a391ac9b9ce36a40b6adb2d727c4c737d4591ff1129cc9c6578dec8b2a4083c956fd1f096209ba87250fccfa6b32b0d7b4fa2925c69b8385586810ab15edaf3427f9e7a276bc08181d169b1e05a8147c25371af8c8147ad41c4e54cf9c6543387c696ae667e12053fae478f67d149fa50b35)))))
(br 175
(pk 7 25 0x79b56171b11c5e5a4ebe79e157d3493c8a46e384c8e7ded23eaa6d67b8c0dacdaba6901aeb68aabde6658605a23e0d5a8753b08298fb6205b44fa48eaab1d5e4509a593a285c6133eb129f6c90a80c167c03bc9501f0984053d07089eda9b664544f014c614631a92bae3174fb2a139f205deaaa389)
(pk 9 35 0x408aad40b5d01c46c35386f3506d9144235ab54662acf3ba35b4ce03071af0a3ee53cb4bb1e47f1b0c8f9dd1d4ec729d64073e6d3382d2c9c9f30975c8fac2c527c816c2c72c8a53e8f40524236191c734ee325816bca71888f02c77192757bcb8c2c8893a7406f42cfa53f2c0b69b6502af1b49cc306b0fd9f664812ec7427053fba74a481148e74c66e37889edfad60304c4a5807331e47889adca13c6914716ba9d8604918113c0ab56d25b8eb406742e67e15b600e16d72a73cd64ef19f49ce470e6732bbf407962253c929d035640c7926343644f5752c44771a3dae05da09e65255ba601d6cf9b53e8a3121d244c47a6ec4538ac938e4d98ec40acda35a625e27cc0b62e527790ef020c8172b535d533e47a2822e769016c9024e6b57a7d2c27f61e29702c2da7d09bbf196a48ae523e1f78279ccf08172d611b3cdedac26d2267b2844a2a74f94e10d7d56bed26e514445cc902ed40b4b08d7897e407b661031dcde3be05b52d6a1ec09df3c6d2237948f4a255c9792489f6d4ec49fe72670ccd9ca3e9)))))))
(br 192
(br 158
(br 139
(pk 8 20 0xda4ba7e8d37cfea75b53f7914429cf1f55f4a6477d1d18a5dfa64aec631b4bd18f9c32d2b9bcd519a75e5fc7b760a748fc15944a83f44bbd791c40c6fc833f927fd111b867a2e77158c5bc29d28228a64ec228a1a886144e57a8c13cfddd1a0dc0c3749de8de7f15c4edacf7d81e934f3956c7037d837693b3cbbc56ec273a1570d79d562b9d856464278215ef0d52307cefc73ef29904df43b49a75c37bfbbe8dd06979f0cfd29d2947)
(pk 9 30 0x1de2ce1689e66fb2b7f481777384b3c0de7e4eb3a8ccf6ba1c43f07077fc9ee6179bb049d932e7678ec66f524521adeb64fed65922e931946b553a6566ebb9022b78a49323ec0d5aecfb0cf4866fe37e0b562f78d2bb5a2ebbfbf0827a355d7f31779dd015d8a614074b8b240f7891dd0240e93d2eaa67c4fb74ec4b9ba7a8e35e7f9c184fddd647ff23b81e7546417a3d0f8ccd52cbdf559ad75ce9229af368533f27fa4b21f5aaaf4969773b27e1fa4da47612f5b23e8a51cfe7799843e11dc89b62d98d3bcfe3b693b83bfa1b031b7bc07ab25c0cfe4707fa604622a3f585ef84b5502ab4fdb4035957b09ee814ff48ec52475d739110e82c705a1595cdd1ab96d74c9e9640d7958aa37beda11ddcdf790acae3bccac57bea36d68abcf73c0e3b1c556e715631e8a5df8a2674fd5e63ed1c4c4d6067b8f4cd322231d58292bde3ebf9e4f4ee0e118500e531d0a81a2237eb8b969f9f6facdb1c71ad3df5684bbebb8fafecf12e0e778927e763fd5e12a4c231f969ee54c5ae2299d254f38c2eeaf30e9035921))
(br 166
(br 172
(br 75
(pk 6 21 0xa32533767ee30f62bdf5db682f859b198e2229f8181c63144eca730b96421728d8cfebb03cb8df65d74634a1d82edabb03b1b09749461dba23526a81cfa9718cabcdb64dd144974dad)
(pk 9 25 0x3c430e16a106815b18b82f5fa30fa6cb8c9926636e8bb8e71674efe69a47e2776a6be8da0be2efd2bdf6b636a85ac06d29d619769197426ac318bd682207be80e86acf1c8b5283f549bae84df6799cfb5a1f71ffb896844b423f6781c684fa22d6cb85607e744b420f32d31c19569a968faea2ad5ab3c707e6c7d508940db41e117d0b0cdde63559284aac7677cb6a36d3572e4d7f170974340e22cf0babc1705c6fde20d4d4339708b2aaccc6e59462e7a1f73d2e8df8e3f4ea4a63678d76fcd934186ee38dfb6a1d2525c7f9d62d0a21621a0692e3fd716cbbf598a27505c040f0b8ac3887f1d03f17033adeccf9d15686a0232d6b61c6cd2dd396faa70955e3b68892e3fc0d00fe3bfb9dc5277fc511173e92ebbb31662f7b1f5cb5ee2999e5102f66bd9ea692e5b145a7f0e21abdd68cec73319efad603f53f079d3d5af38e8684b69eaa43e28acc447ad635908ee65a3f01f0cb76f144250cb29a4c6841e8b54a7973e8cc5653b3c6615ab416fc3817b7fd9465d6128c2ba79d08463176a8ff974e8395))
(br 221
(pk 8 23 0x2642e94b6226d45094d3cb0c634a4dd15346c7a8e3d65c5222ee0dbf853c51de2261bdc8e7f578de03d2bd3a8b6ee259d5ed971b02e215b5081b2930f9e6de1be9038ec74fd26f129a4da7e4fe8c6a2f790fd252889da763948a70f0bbd29c9587eb0d4f9712b39fc24ab538fa974d37769b5a534fe671d9efd81e7c54ed1445e293a782ea1789eb0d5a1227f96f1148ec169d3c255b326d2505a4518774f14bbf6185eacb66ea6e111422361706d29e56d564dda3f4240751942fe3f9a46f54d3f69f5d)
(br 200
(br 152
(pk 8 20 0x37162c16f97506b516bec3dad9d48ca51fc193e8484a735b454d2775aa8c4a65d6d6c879846fbbd58d2f7fb855d2b4a976b98628a0928e9e1ed73bd475a53cad33bcbf8fff6428903d2e7903212d25a99cd3f4fb1d3dde1e7f5690ea5c7d2eaad6ac27f145264aa333675e69de2754799a771bc13de06a93f9e86fe56d533df5de79a36553c39decf7d819f7a566aa29f653dd59df261452962bdd23ea465df3f04eb854fa8083dde9a97a7)
(pk 8 28 0x88842e5485451bc65a474c8d8ee1ed713f3de8c5c53dcd07e441b5a91c471fbd08b9680c8314f687534477ad5034c61b8f49a82df51c9b03f3190ed1effd6c5b14637a40dfd319fcdbebde4e24ff3ca7d10381ba33b34857cb54ce7f1d8181dc524e9da2fea6e6625dcb08bbd860fc85aed56d085d47d0fd3f33b3d1cc3e59505eac242afe8ede45332821fa4ab34229f849ebcbfa4ff544215ad25f47082b84d1a36ace88a688711b57f2d5693034ce5b4e8a477f86a749ba798586f7d4ef30e8c388bdec349b5d5ad39e24649546d854e6752b1db0c45a2ffbecc6d725dea51e45c33d125111dac52399c6f354e206613d797b95f3a0d838440ca5c5186366325b06e0f1d9ba82b506dee95d))
(pk 8 28 0x32e1345dfccdb5d3e5d4fd044a2d4e5e53a6885dcc606ee2b6116e227daafe27155df213a7e1bd205f0d2896741fcc65fd3a81b717d8fe4574eeef5d9ba9f83c9504182eb0d4f714fccbc48ed7174aa083c942e9d7bae3a3565b31a5fae84faad3a8ec0c4b5ca79a09d5410785dc50d8a92b4a74a43fa2e2892e6307c749bf65b37546215392a75ae2ec1157a26ae9e745ae1fa2ed22e834e94e522125cf368f3b5b21d830ade5a59d6bbf08b6893741ed52e335745d2a756bb581654a56b88fe22a6d9f2e85c17ad374a74f94f6da5b619ba2a5dab4167))))
(br 154
(pk 9 29 0x19f0b136dc4fb8c56c67250df867353eb5c4f84b661d29d1781c558b58f43b4b5e252d8d5f69a2ad5038b4d715ab40de934de1033b836b6af03c101df6b4eb1415182a9a8ec3ba29b12db96ff81c546271c702ebeec7f13b6534c6476d2fc76071bf1bd1a2f332e39706c639d31ebd5a0728f0ca38b4662a7d239ba15f39045fb69becb8ecf51d358b746363313907e66e8d5b7885b73e855618091a7d418113fef1b74b0d6c0c662f578d431db9f5e9f702ca68b42b56a028e911f46ad223780d39ee0d9fa7906ce207de75e0dea9643bd1036db8358e947db3066dbc05a41807e8d02d173acc0c8e3b79b29bbb098e7d8d06d88d1252cabde603e0736ca6c21b69396a3674cada2bb1d84a766a379ee404ccfe59538660ca39d2cf0f14af1c41c0ec7ee33a33d2db4a37612cb8a1b21091beb096cb20f9972103bf0edbca88e6103bd6a91aeed1252c86cfb80e47811e9dc1b49856c7fe723244041bbc0ed9c739f2b82d36bb1de2c77353f8bc42fde7db885fb8ebb178d42b4d03bd116e381d9c1bcb89c45b8e6f6b9ce1fc373d039bf3aafd77a2f36b37db299f571128aa2a339f)
(pk 9 31 0x1742780c09f45931b32cd0e456b8b3750f03114ea2459c0a38ebcea74f801949d4d625466349b1bf1c586a7b06f481c66cf5869ba9ed1c12452397efea9c2f5e6f9a52b69af8427f02f2076961b6b3c7153da7d4e4b010450f8161b6b0bec7e00f526769793194d4fb6ad5efb0d4f64a475d235cb51ce8eaaf23aad35b4ec519dcfdce0f6caac51469428bd2fe8593b3511ba588521f9420e66d6c59c25d1ee19ad4e468a23518cec28e1a506fcf736936aab0d1a8e46c04ad1d974482e0bb3f2e0dac8d099b626de74175f80ddfa809ac711d91c51a96d9304ad277ec77fdb3661ceee757e790a367dd985cdd2fcc65b7f4fa6b1dc5b319dd01203256a1dddbbcba0733f0849a76f048e7d0a39b20352ea252297e9d3ea359b6d54b6e47622aab4dc70f5f629038de1bac639dbafa6b468ab08c4a23eddd521b36f661f241332098081e941b15bab0d34feda421f60415424355d4d19b6ec4764715138a5cec7220b))))
(br 210
(br 166
(br 152
(pk 8 24 0xa729ccf13b1e0b7db6064fe53d18fed26e8ef5c995184b542ae5c4fc51b30f68c439be099dc7049beef3d6e98fb66d84e79fc032e621f1db6cecb8be9c7a8a54ab276ce486fc936ef04d59bb4ecb82d5af11ea28fe0c2a8564cd39953e8d4f7228a49d26d1aec6a2fa71dfc4ce2db7c0c1acfe4d8ef974934e194e6f914dd7a3b0acc86e491fc354fc5114b6cfe8085e24a8fe6ea4d81a15425f34cbc75c7ace19c9a70335c0cef6f0a517845d9e8d53a0d7456e1a755243aaddf9fd28011984a8db62f412b7a4b65668b2e86676215deec0e09d74d29dfcb62469d4c9fcce9ff7ed)
(pk 9 25 0x538ac05ae221542712b3da117fc2d10a8da214cc84ec3b7a0257b3d87134889cfe0c98f6843fd1e9989a45c3ae109fa9d33e9f1c120a4e67f1ded4d37c4e850ac89b59c29bfeb3c0bd7264fd2a69dac6b63878b6c782d5032026de38c70f2a68b581c2ad2c75792eee835732bf1c574465a1a87c849d2467dddd37cd7661ade1e71156781d3b7615579113ada37e15abcea28e798e0a6fa9a389cd5a0b34ec8e326b0114e6ad61ad5949560c1ad58d6b32a66079d56e49a27979a379698ca74dfcf63112d8c3f78c60d841c7bba4d26d63ff81eeee19fc99638d7ff6dbd18777b39b532a131c51dc5ffdaa9618df939b4ce22e3bc5cb825599c2a8fc19e7806d2d67a527f2f4a091ee117f9931977e3fed22a0bc5ef90754f254359156bc56adb24bf8acd09906d62a9285638ed3af59e3df508781e9450bc4db28489fc0f2a29c35d))
(br 154
(pk 9 24 0x1374ea5c73e82998eb6cd9acd7730e60f68b481d5bcb303046640dc42a8aacc115381c0dda6dd2f2d3bf2a1137e1156f2d9e87f734d1454e56f31985e84604563467b37fc2565fa0aed35ae7d3996d4e39fbe7a3331e386729b3dd0476639165d3a958895e2ab6889c29b67150b0d705e2ab0ac66b1455bc41d8a682d663b063efdd7773164d4f1cb8e7ae39e9258277bdd1603b52d9eaaa31e0c05b6335980215571159f089571680a642fa18be9a8fa4fd5c0421b3203047d0f2359cc8cc46d3f8347141b0101b5eee9b646ac221eb302bdbc68dd07a0a85cb1ce7caf1a81ca8fb9cb150a6db7cc1e22c7317d0f9971145a73aa83357bfbfaab3dc76ef0ec887b90a9ddc513195ef4227ddb1edda047f9f27e080d4fa355a82f2d374f73d314a1fc8d9e89027a074fd66ab9d00dab40a7c1c9)
(br 158
(pk 9 25 0x14677db345db53d4fc2910e130c323bd4b362094e9175a6643fbd132df5ec88308a4e9a2905372c8756b6f09d0634fa41aac2829db012682b1ad52f29d22e13fedef0ef045c665aa9a03bb835a97b22854042b8101987c704425f31dd59fd34a12051452440e9ad2f2829d08b4564efe5115fd4fb44546a09bf34b940c9cd23b434ab1dfb81f6eb8a9c28d6b90ea73d3fa05ac43f9687fab3e6d6f7c5dd5891fcf7da3fe93cc11a7fb6abac4d73fb947f06166d188acb2caa6b2196e95195ce9a786eacf7459bb29f5c6bd3e39ded77f14fde59065b4f67c69d735952a767b44fe277f4b3b454711082d8c63149fc25377aac767f2235c68fb987c706b1bb7b3c630abd07c445136e136cd1bf566d359baaf7befe429d18744feb24e95e43a43fb4b3c76a908f7d598c3321069f13eee7b04d231af654a36b4e8f67d34a37f2340d69330568d3f69da793ce9413f93e0c716fd3c9)
(br 164
(pk 0 0 0x0)
(br 196
(pk 6 27 0x55b5d0cc0b17eb44c3aaabb3eecd9aca7b33d5be08ccb68512dc440c1554b656f7898f3eabb3004414b0120cd20768a881822e35a029f7d11)
(br 185
(pk 5 16 0x3bd4c5a3f5b6ef3dc667a7d9267216142a025d)
(br 146
(pk 5 24 0x5965d8eefdb2db0316cfb1ad11dde8561a99b08a235894ca02d7256191556f14d6d)
(pk 9 31 0x3d4a12f7d98f748ec40b5ae903a27d6381e3be5ca5556cb0a750135aae4bcb699fefa9d34fe69c303ef4770f50143cfe393a4a2f3e87ec383bf3e7d252b95550b9ad57a255bbd9c6130e9dc71ac284ee992b5062d89019dc241cd730f6d48a37ad29fa7db6f2daf7d35867f5d1f3170d59e05d8edda6cfed7b6c0e2882d559b70fabf462fa61c0479d9a76481e319dcf6a45fc51ef92a76496586da793d0f4fd9c657a28a7175ce2a1c0b94dc2952438fd0346b2290f629fcc6f2f7da2c2996d5591bae6b838b2c448933f229742cbbbc5aedb0736eecf736cd45d995a9a5e91ad3dd27e072ee7831b724062586b32c9570135e659e03f16d253d9f15e2935a69645c674a2f2a48ad717b481cf71fa61df492d52c92a6e6359915af1a33b8aba1ee2eab4dc87405345122b692e88ef5dbdf61b39acc4292e98a85a25f9643593851ade8678d2e96463b31235e340b5aeba6dc5c94f56a0c8d359eb8aab33914ba355ab0ba88b32f117414de5c5c7d926d4a99789ecf88d0f3abc4c42e7b95e634a14b58ee9f93f633d1a83176aaedcfd1239f38a9f59cf56f8182359e91))))))))
(br 204
(br 188
(pk 5 20 0xb65d14b6818de9a852da8496bfed630f8f044231e0c3ab8855738a88a029f)
(br 146
(pk 6 22 0x25cad54b99fc7ddb31f36e8c9f3ca614f8b1b2e5b07acc3fd4f385708dfab0a51c3ee896d2e2d8312e964a1501)
(br 178
(pk 8 28 0x24d39b6041e2f2fd5a5b114e6a71dc681f015982973ca653d58e7ae07aeb9cef3bcd64391594d01dfac2db81cba35d5967aeea264a566e75696cba5fa352d30c1ec38cecf2ea9cfe92e71db0db529020f4724a194d468bcfa753d56b641ec25b4bebb0be6cda4643f6abfe4b40d30a2aac5e6bd697e0f0db9e878a6047a736392e5df8675d5649a768bfe8b8d17e635b337662d9fcbf61b456640acae94e49c76bb365d6b20665ce35a50972fdcec7d759a386d6b73b9ecd48e68755a992573938129aba7f45a020f23acceeb51ac24b2db95bce6f98a25dc693f7731a680f5639da932bf40605ce2b79fd0131a57fc4a80a5c05ae603dd5dc81ab923981690e4baed241f02452fc94d4c72e92ce83)
(pk 8 29 0x1cc7cd7b204d082c43b74fb94ee5ed08199569f4457153949fe4bb986ba84a5a38431949566dacd78d5983cb633a54fb9c6dc86af7a22769f2e4ed594e44591f8fb9b738c70129f942352f5366599f42d1cd026e9287e8d07fce7d7420c3e81ba14b89780a2db43de2ab7283d1a9f7bea3408db689edb6dbd9e47257425b65c168b1a889486305a53ed7373ab5972d9d49516d72454a74d6e69a2a8641ee75996c95029f0816b73064e35afc2908752346be93f014eb45ca4a6d229309653149ac48c0c2a14ed0a8948cd3947b637556f7d5a8d358a92e45cd9f24f7d1d1685c7))))
(br 198
(br 111
(br 146
(pk 4 9 0x34adb4466071a9be734d31)
(br 188
(pk 7 22 0x31e48c3a56881dde771aaf606db29f8ec964948017f453f32e2664321bef60682d6b82c37b0e279f15b1d03414d0a22dbdce5b252eae3661f89457929a496e8551743c0ecb9d5ac8ec6ad5372c97e6281)
(pk 9 30 0x56068d41e97145e20711092fd9ecb9d48e27cb6b143b4ad21bb2e29039d79cf1812ae340f9a53ce8c3b5c91ad745d438ba4e01c0d73af6c38a466ad39ea6c96814df46a37d35cc129f3fcc35a722894dd439576678b9d42539fcf5de6f956bb3e31c6c6fcf9df9ebe69d3ddde9f1aa506dd534c7739ee22f9b5942472e8789f65f9df33eb2323914df789ba73275703737d349d0f254f8fc4f8c649b0dcf5d0f3849f4e6ae9b9cf7b11cc6cb8a2bd8efbc45d22fea6964bf0fd1a81852695f5c5c5524bd5bc50a9b90eb32289dae8d2adcc8e164e86b3fc3fe041f351458e2ec8c8d624ea8b3eb5dce0b65d665f8896c95883ee99f13964bf65c3f3cde29aab3598f1a92558b22da7f1ea40d4d2a66e375146ccffc44ed727c14f48957ecb9ad2e4f81fdea731d8d253556cb9aca43752d98df4fcb29a9263cf0f4a5d47a570716c49251c47157769ba959acdf3dc8777ed75a9fcf5a20e9f3192b8a458103d567f2fca98d23a74d69a3b253aaec1)))
(br 102
(pk 9 31 0x7def312db9c8eda854dd35ca6b1ab5c8120475925d73ea989a4c694c38e2b6194299cbada45035e2d773be65b6381e7c81e582a7151ac14d0ae5311a855b67baee636e4b1d3717111084a877cc7f8a71bc7b8b54a11505cff3994f3e6d15215684d51ba0de844f8efeb84984919ef6609f9894d4db5d39f676f0876b220d8320dc905304b1d5a5d3986d3e13fdedb79c70da536cd1a4c77b99de5a26fa298e2b36ea4d894e9c4a427cd8c074faccbb560d8bbaa22968a9b4342b7cc7facd0c829967cb1a9f6ece76aec8238e8642b3e829c98e9b455841ee70acba4b970552b7b555ae74d42accb392c25d3969cc44438db1c0372cb69cdf36b1b0c0e673d36c9b6bb09a489e614875cf666daec743b4d5683dce7b9b6ada486f64f8ab5ce66b738d9b541ab568491d3f039567653ed369bc6a6d8b29de9cedac673d98fa3554dc94d612eceab849910da755cb6cba3494c4553edba6e79b942cbf)
(br 201
(br 48
(br 240
(pk 8 29 0x16cdf3bd2b1d9e255d2fc24928e59157f5ca453a9ac4193021771c88c71a42bc8fd3713e14c5c8162250bb95b222162b9acbae63f9e9ccc44ed217331a55cbf239d4c444e74fa5c247ae67f5fc4b89707330cd3f1a3d39b18fe7adb1f9de7adb7931b956c924a16114f9aa942e625f87ed2760fc2e25573a9cd74824b95d9eef1b82be5c6628c90d67dca499ad29653aad3e705371524671cfa2563afc57751fd7457538946904bb026a8f52aedca1604c08fc5d62539eb9d19f30b909b46e928d5f33cc662e2a75092ca7d0262ad2348f0412425f9a52ee539e1)
(pk 9 33 0x63a9b82fa97c76dd3acf2eb9c66756dbdb96ab1518fa4975c4c65b519f5255cbd9393bfd31e6e2b916de6d25c2cdbb5b9479b6e2a9d72c16b20535f98e2e2131029988fc053a77339c838eda8d6791d972c9d451155edb74dc576b3ea4d026dd2e126de44ab1f88416157321962632fd0e7784ef4bbcb8ffce6fb680f4b9ce48974a3afcc7ce4b1866bf12e425d0fcd43d632d836ee1f888ec2177a5c493318e04b65d11db2b67446e5cd6f5739a75b6198d91b9105987fba4257cf1d7b358551052942271110acdba255d3eb691c24ea1f906059e8d05855cc6b6287106a6c42620b5c57e091e2177b3ec253b9b94b6222bf384e829407ea8955d742de42413b9cc7e5fc28e6854dcb26fa08669502222ee49ad2e7283c2ec65f9f32115d74731f9a89f8d51b091d372ea048ada270fce74aad3a9ca16f1153115dcc4bafcda42170a65fb98e63a1cd6e7369115ca9f4733d2e85842bd87ec7171ac4988875dbc9e96d8c92b8afc82bb151cc2c73ad1963b65ce358b87e2eb12fe145fb9c165d3995c8a1712e422fe9c9ba52154f3e6d310bb19a93736decb65f8a988549c2e14f23))
(br 84
(pk 8 32 0x37a74de7c3ccaf3f8efe91cea27e093ece638a3ce95ca25d64bb6b0562a93e2463bc3999b5cee66dbd9a566338d36ec93f024fae904833eb619d2e161982c88ce422cf0aacc6d97420b13af65d46a6e594098eb62e276048e751996444b6171f83f165cc16c477e7e9cf442dae52cbfa9b888562abd89c4b89de6116b1cec27774222aedb666d472cdd4575d468493f0213b112e1633398953e53acd5c6659058c6c446ec9f2520588fd8704bc123d38b7ca452e84e944442d92379c211117128fc6b6391897415f9cec708ae81f3e4b8851a40ed165cc732e95c2c53cf94e95b77427d0357b6d3ccba2de593131c8b95374697e81171ac7f9b)
(pk 9 33 0x25d2e07469f64b96f998e34e387a4d5b3e07aacfaad46deca39d2095d3be212c25d27e04828a7ccbdcf916cc5d90e57bcd3b8ecb98f2663edd29f346bc5b72f73e6a1abe64e253968df1ffa3d23577e9db76c9f48af123a041a65c33bd9bec25b2e94f67afe8b84a33572af0975d44a35e52f64b974942cc25d2ef1c889f572a00d07c75b5fd14604d2eadbc8ae536c9ed4e351572c4e4a3f18d888e98d3b24544e439be4540b082cbae61b71df3eb96e561c2b2280df98889c162a4385cc57e611dd9e4a1f9889dff2e73989df0dd0e3cf7dd947b612f4ec2fea7e5957a4c8e22126f999cfca41559ce0453bd251dfc889fd56db5d9e4cc4a3f350c3252e2be38cc33a56cf0fce6ad1293a7cf4ec398fcaeba252eb0a9c1612bf14e1ab992e82b392c7a26d308b8a89ec0ff38d71a3ab121)))
(br 219
(pk 9 33 0x2492e3a8dff303f977b0903535b4fa25e9e3a287fabbe738ac8ea293e949d0b2ef948e91274338eafc49bd8fca3494f93d94e6d4b8e053db8bac77295274b38eb12f64229d263ae6037536e59282cbf0fe3acbaad6a635196cc45cb3271749db3538ea943f3ccc69a4bb9444b60aa0cf87ee56df1d1a8120b1135b71ccc57212f64349577cc6b56da2d13a3597117cc3f17175ccb30b2fd0e15e8c55344b0207aeb082c8e8b8ae6662225f98484ef1f9ccd455c7586474dc8a53e3a6965ca61222a2b9399762172086dac4512029ab998831d8104b9c849a3f13f1d730979f18f052b3cea61124f8ba34c41646b9904e702871e8e73b65d2a6e9f3b977024fbf93e4fc9330ee744a25c34d22a04422be492bf351353aae735dd109f6ebbf0ad6650b648e288bb7b1f43c9fe844e2de5ce79d14e5fba7e0f1091dfdda12099a7395572748dda1bb8e6b66d85291cc2eabdc1088594e0b7320c096641813592b131c63057e3118f1c8175205cc44422a3985855199742e254130ed7420f65d6651f39ccd55d0917488f4d55d2a89f1761238d704c5021227085cd348d2a0af682c22170fd772385)
(pk 8 26 0xe52c83d1aba2eab5d4b6dab892edbc3b6b15058c45512f38ce2b1869d09838e3d2ea05cc72e048b622ab8b9cb61542b6d05816972e2c999ce4338edbd3a1f90cb1d280215424ba810ace62b3e3bd882c55715f88894841f8b8793b22a5111bcf23599bd32f76737423fe96756a0e6dff29f96c4399c972ec20709c55e8f4cc3f45e7c0f0ad39e82cd6214d7f445dca307b0856068e24e83bbcf5fd198849f176b88b693e164e8ab666adec1ea556f94e91d34247f09d55d57)))))
(br 111
(pk 9 32 0xb517229adaf8e9bbd558074de2cb41f2c9beef68b19cf3a350b7cefef134aa5d529f4e62b7be6d6b355bbf145b2ad07a685d6ba48ab8b9d8eb173cd22a8d62444b540a5c571f89725d7738959e6ab0b8d5e60848dd776d8ccb607d98734fe0c08a4c77a0098e3f0dd29ec50781b17144faf535b38e732ae7443a4a6f92e9ae591526f1e6e374ffae12ae1eb9b9fc67c413f8567ac7730f2d9f6fcd0b88b6c710fc0e2df096eab8596d9b9c173307052d73eecb8de12aef13abfa226b5392e767cd9b646efcb6452ca689c2e9d45888a2d93dc2b0aab33d470e615454b9b5bc46b02330568e39ccb5cb6c709598897ee71d87ec4160ba08bcbf569dff38566eb5de2ee8ab57378af3e0bd5d3e22b63fcd0455f6c0bd6b65955e2d7714647b3320b5e902b35589cd61e113d63833e7276d97e9a0f6b89027e77ccf74e9be4555abc9b0f71cd65faad287f8e8fb8965cb29d2af65b73e8df3d6b04eae1b83de2d71f863abb751c6b7520b1066f9b5a746a9f6d91c9d6266c89f3577315b1d2c98acd970b5d0bac4116b158d7e2b566d5adb8a24763bba277383cea5b255985c169f8d1ce4ba521)
(br 102
(pk 8 26 0x3bdd4756a81ebad263314cb6bc5cb023af38eb8f04e57be72b59dcf5cc9aaba733cb579610bb471c5d81468d7c740d685641b35c4cee70aaab4a639131c840ec5c54bbb5713aa0b9cce09d5569ce176a9336654d3b5c8a15ab5a282944b3e731b46d346ebeb64b5411bb1d6d2566c7dab9f29de93ff306db5ac9aabd736c9fa72a20cd25145866b6d3dc2359121d5383696cc2deaaee390e9055e4371e9db73ecdac51794fce73e5c24a7670abd31ecc2fc2095d0acd60b8fb8e123b2231a9dcef66fd2cc2fb496be6508562f65c855c2e8ba6edbacc2cbf)
(br 201
(br 84
(pk 8 30 0x59b6e8162e28bd1a4b4a165d5e221b68bc46b7a3136e3abd97a31adcd2e39998fbce99152e87e120f4f8541e4e171ce37d384e35673b8bc9bbd09398562a7d4e817c75583dce739fe0be5c54b525cdf07a8c5ed91442b4367d7b355b53abae849b9b63a443ae5d0cff4226721ad666c2e5b21265ce156cd5c1293cf92ed915bd9cc49ff1053558574a2e39e7f3625df727f08977d2ac575bda2bd993f023d4eb1de2daab219fe96c1b8de2b9781dcad95d27cd7c71240a39aafe9f7729dcc6c77304b5c1)
(br 48
(pk 8 21 0x270a8972731c868b82f84156763ed0967eaee2bda75dd6d091507ae9372e92b1df73facf7661771c8abb6e21309b7ab6239c098c7d5f8e592d998c8699ceacf63b6e8d2fc4e4b9cd02176b0ced5108f5744bceae12815ecbf469656c1bebbf359b9cf317565b48e2ee10925ce60920565b53ac307e592bbf8ba1e23a14e9cf17b3e2e9372be94a27d5c2e7dc8e73789ae976dc71292eda474099c24c3b95972cad95e69736335c1)
(pk 8 28 0xc722d759ab84bfacde22ad6f6783c36db97199b51db73cd1ae53111b9709678027988c09d422feb6e79b951a6247408fcc7730251bae6f975660f6d08760eac09ce7ca343aab17b685cdd498de12cf31dcc4bc742b20d991cc67ae851a634e31cef53e93d2db69745eae813a8556dcc4974a3fa2e730b0d4ba40a7ce6e5539e6da2ba529f37048e916c1c73a8ae1663319d18e457e4f9ce97409749f731982c1233613b9be732cf6825755cc20b5abdf25d023791d4eef4fc0761122be39e73db67305e9fdbde8598163b3dceee2e9dbee12f4efe9e6e57798be659058974adb19a35b48e75409cc4b9d9dcd4c65f8178881db5745d8e63f2db75985ed6db3ba347675238238e970bc2cc4bf31a04e71dd1344d14a2a5b16c5d9e127321)))
(br 219
(br 84
(pk 9 31 0xdb049bacceaee8fdc72cdee7503804dab3c2120bae83c6a2f184033a7f3b856bdab98801dfa8d2776e15cba288cc2a98ca3221093a8a8fd55a3585b7d3613c5a1515e7cc5f45d0b27dcc07156d1152e1547a2e5d469891c24ea0b18b9d2b0b37be38a91c2ee731d745712591098ee74b9e2e63985a34b36239cf42ae92e8ec420b310fd28fabf48c0b9f6087e6b27c3e9eff709dac4fed8e9717dc553a07c7570534322bd993f0b8aa25de63ea393ac43b7518c684886acc4eba0b59f1757139ac76592fd1adb998ba1631730868b929ac212af13a9cd1a6263a5c161384bf705635b6c18112836ccd9932ffa536a7c5d467a6d2883704c66d9d4d05c42571c7a63093f81eee37efe884fbce0b81ae733dcf8562f7dc825b27432bd827e7cbab89588b60ab85d51a4107c09e5860f598d5324a75093d1dab502dbae8865742c82e60accd87)
(pk 9 38 0x3faa7c77424506e155b2dacb9473acf0945a4344b84ba159f5341edb91cc72af146905d4ab7889dab0259b107fca20d3b9857dbd1d222e24fc771cf59723be63fcea8b4442ab3d1adb988b984e6424facdce6d62733d4692a041ecba5c9d0b07fec89c55d0a9c4293615928a212b33ccf444869d53ecf096cc57114d16c5e3a37e3fd5a27c76dc7d6dd669713e73e5d5c8f051a10b982e161ea52eb6e4778a355a799ccea0b3131ce8cc0f6d25e058712ebf3944b3e115567d829753a34f43f111520589566663d98956e24135b655ad51cead5c46b75e5a46a28927f9c573597eb3264bd742a162b53556630536117a1965df3572f6c755aeb3cc51a592fcd62e04ab93fcef1151105a342bcfb98ab73811df3e7505b3d1af98b8ae79175d12eb3779cdacab332cc4e5e2ba04ea476185d9767b9c62ba4a7a3b4fc7e1db197f4a66383f4a2bcf906059e15734684eba138589fef65c5e0b6798a345c4a3557535b2288a89c2eae7546a04e6d60fccc7ac65fb0e25c259ee721d1))
(pk 8 25 0x63b13eaacba0a63115ab4c735bcb4fbe26e8fb0cb2b1ed98474badb9c452aa730b69082c66c2c9c1e9f0b8440b9374df38e0be5c1f3ebd9e41e0dc66da22158df6630a7eafc71988ad82b8ef4742fe7ab3115d0cc9bcf8845135308e65586d627ca2fd5d8e97877d501edfa7229badafe8372e9ae755cc70353eb51ab2e28aac8b49c2b2ca74c735a5d1a817898fb4bf276648a1fb6e25d8a5167467a8e9e64537dfd06ee5375b424b256c098fe25b26e9abdb69645c8175238ab9f59a746f238ec7f2f2db94ea7aba09d7417c72db09ce6a4531f6a7528459f731039b6cb5c1)))))))))))))))
(br 102
(br 186
(br 134
(br 158
(pk 9 29 0x30c2b519dc236b9da7cc46ad50ed7c4f2ea3e61f933e3c6f5acd3ce13390eb32d4efd3ff5a3c196291d861303bdf7929e7ee4350111d74b52ecddaea361151dabd1ef414ad7d5ef57fa9e6a34f31e3b08caf59598dfcadb2645d1756b049fc783167cb683bebfc0d6b846f09aba0f6cc2ce1c83047b6d3539d4ee6db3ea8269a7439ecb2d41f57bca8d6667617a20818d55e5933aea3f947a068fde1bb4e3cd7ab42b23b6c1dcd1c70deb33fed6a6ba8c1d77ed21ccf6daf80fcd2dde42323831145159b2c4dda06c46d9c9ad657f8fbdb9e2aee8deb523cc80d320372ba5a83ba71c552e761a35793c3ad505ba622cd58eecb56b394fca36e0c06befb742eea7e2aa369a7d4ef7d5e677a393dc26c80ebd6b59a65b4c2327cecc3860184da3a9c6f33eae9)
(br 169
(pk 5 18 0x1ea6b0e0b0d6b83c4f1ec6934499d664da726ed3bb6d25de43)
(pk 9 30 0x30d7a3954daed33ac6fc25f08ccdb0da7309aaa492c3414d7f9f5522a6f9e6351bc3c7a5e131444f1860ae9840ddd6c8ab3dde28fda3c69cfdae7348a21367b6cc8bf560870cda0775ea3374be43868f728a23791f84c36a10ad5ea3f34871b5bf4e0233456ef2335fef5aa8fbd6b15ce3b2ecd175c8f4a2137fc186f03e5f2b7833ac8afb151bc3dbd30de54fe0bdf6ab0cba595fe9f0c5eda91b4eda1197b6fd43aa7de97cc5254e9af7c6f578f7d6db6d01daaacab548a975b5dc7624862184331210dbbbd53269d7495984d1e09b3cdae4c4b247eaa49a7b0c8f61b3d26bc215ffa7bc23164de117bfd612490f03c2a7796748b7777ab384c25869f81c2ced09f2d7db35c5961ae33def59dfa43b90d2b0795bb734f23bc13c8d4792ff721e1aae5ce677d25dcd5c3db1eb0f61eb98484f221af24b3e93ca692b099b6f22190bc76935b421829217598861ef3368ee427ad64ce1b6aacc48b26f2ad245fda3bc18f3b0c4843be8e8218fef34f164de31d72f17cb22ccd356ccdd156bb0c43da13678483cd2d54cb5d376ed461a57acf08cda31fcacb)))
(br 146
(br 155
(br 140
(pk 8 28 0x7249b4cb7f162a7d0bc924d4f0e5a7268f29ecda02cf6da06c447aa8f5a6da773153a2d7f8463784fd5466998aaa49a33b9cb398689fddacd467d5541c4f24c5caae99e649cf6761528b64e49dc0e91da9a3ce52a45ed5590ec766d013e987d555223a33b4a946839f5df833d568ebd2f134a38efb26ced095e13640e8de9ffbedb88b23260b8d8b2a94c81ca8071753126b7e7d337d08df16c276277f9649268c776773b2867f7cd9a3692fa35ce132ddea0f3eaaa228b3972b2c1b4b)
(pk 8 28 0x2a7f6bd937efcefd94cb2082445828e9645708465e1d3fbe958a9e1ab0466f01a4bd44c137f8b37212fb1108c27b22651a069d7269c7a1e7acc4119155ed1eabd7fbd606f58f823255377e1312b63aff24831bd04517383d563111796aa41e1339ab5962ac188cf63c20d688a02bed903aa48a7b84c3d819f6e66cb93beff1cd58a2f5cf0f70aa5a61a3227989965f7d9cd4e5fecae72b48a646fd23bbed4e7606fd5b1ebe9f84cf436509d665b6abc839ea36913df622d97383cfa3b4b2380751cc4555b60a6efb2cb2b5d9eeb7e4132ded377acb2ad09aab3245ed33682fabbe51fda9daad93687b4ce4ec6553c5bfcfa98b3cb248f04faaaa6592b7abcecaf4747d56d2fb1572b9db2627ac761a8d39731792d8c5ffa492bfcad5f73bd67))
(br 158
(br 133
(pk 8 31 0x746768f167be67734ef6da9916d5454593ba3989b31a4b0ec1b9dd46ef6bacd26e48fe51a31aa9b95b59ebe05354f4c369c92daa5faaa6bdf3b1fe7759e62b37765637bbd538dcda47c6e3d80e7adf4136b372bcb4d5f1f0bbe74d7adde72354cacd7da647bccfacf06728071a9901a59cb1e61a5af5a6abd7c0ed37ac34efbaab5fe6fb54a156b1da6ef3dcc3b448a68cc88a15b4ccf9963f92f64f1525a3f5e74326b326794c4f40cfbf61a9cf551d9cec39160e79bdf1e746d301ebc550c06b31de9)
(br 105
(pk 6 24 0x1ce868ed932c23a85c9888734aaa0f2856c35e065f877cc0159b4db6851d29e09b46e9341284d941aadfe23a0d4c415f57b0a5855ce658a262bfc4761475cedc82a7d30ec6c57c5a6f)
(pk 9 35 0xfa119643ba77b46a074b243e7b56bcb746e67f971436e7153d030f5f741d1d316ab8a7bb23347091a0caf72b0e67518e4a987c80d329ae2b4d8ff5192cc3abdb79ce29d9dd1b431f64c6f369f60844bf5361392ca0bbf4d195df7cc725fb98b1c362a50838ff69b29ed56bab449b36a02b3155492d878473aea308c5bbd56a1b3cdfa3e33f6f9044df8cef895bdf5fe37b55b28f8469aa7ab08f28cf26504dfd541a4c8b30e7d4c614701b6ec8ab117cc876dd86a5a1b036fd285c8aa0bd59ea38d1e886e5537ab38c3c23bcd7d6f95fa66790c455310d7c232115fe128223790dab53f338fae756bd4c8195f846d7d21887ce8d67accff5563cad0a1aad9b954eefc73b215a3c26a985664e554c191bc50eb035f09a0a190723df6fa2a7073c06953c254f3d26e57151e54c19f436a34b0198ebf340fbfdc534dc7fa695726f589258975ea9911cb05a6726f10d851a9354c0d3e9ca0a3896af6776b88d57a29a6f24b667ec61d0d8699ccf114b1cc13130a39d19a98ee8f9ae50dedef)))
(br 159
(pk 9 28 0xced7035e26254ed468de32c9a6a8d892dca8d1ddf49b86afdce3df50871f9917c86b73bb5e6d21b917e5516392fc97eb0c57cd30fef0c49665789bf74b4f0edf2691aafd9cf17c1715fabf9e8b739f668caefda673d05ddf16aaa4de50d35f7aaa53f3eb96b5beb382147b5aecf57ab5331ec373886ce5b9c986c147c8fef19dbe2a8bab02b4b2f23d1a1ecf4fa5f8af996a89734f74051f310af2aaae7431894459b1d306fd895f37686dfb14532f4f0f6fee7baad962c430bcf44aacbf6d726990cec5f6da98ad5ff5222590d467d45bcbe62a2693eff0edc9073cefd9f1aa98bf661d83cde07a0e9a6451d220844bdc9df866547b4dc530dda131dfd4fbaf1be8d2fd58a14ce91af04e4a8261beda8652d7286413758e28a3c26da5fa34fa436ba59328353365b49e21aac543efbc37e8635650ba37d91bea79b4bdaee53922ea63972b4585e19197485ed272f21f0e7dd4ca209e6d8b156554ce57e7752d058e1)
(br 160
(pk 9 23 0x441d98cf414ca14755beda6bc678ecc67b5ec35c52866a3c61ed21f946e1b394868d54dceef3d55587463ba8f5b83598eecf10d86cd9ee08e8d781a7770dd91a45e5fa69beb77a67aa6c7179ee0361aa9bbb0defd3847bc77dae547ca568f9d832e6c268090cf73d5decb0dab4669170bb08f9c190c2e3d076d6961bbca9e7abfcaf8cfc7329d6a985ccfc8d1eaab958697e437394e30e868f079422f834af770acafc3697a7d672a4f48fd92a6c6d2777bec346b69b5e4ed9edeb11626d46bc4eb29e227d69238ca867ae5778df0bb7c8fde27b5ec5fc35cf877e1db2d33c0e136743a77a959d7b5aa13df5a5e4dbea50d7b5cef63845485b838d4d67af81c8fe199cf1c25eccaaaa6b74bde6ccf0f3e8aaaf8cb9b07b09f45cbd5a934fd7f846f7d76c32299c76cf3eabdeb63aafd5ce1d19a9cd66cceab46b9436aab0ed01b1153328ff4981d556155aa57c2ef16d73d9c1)
(pk 8 25 0x920bb3c93676130ed7c7d67bc58ee561aa7dae79a2a4961e124d54c31a37d88b7e03926ceca76ebdf7ad46ca939232a380f0d15394ad1dfb464a1d777ad94e709b73570bd637dd8bf55309df6afc829fab47146b3d5517f846f3ec6fe58dc72b094f86afc37bb84d9eeeb0d04935edace3743dad239d60de0865ad6997dab84bf19588f7ec77a755a6b6aff08d9e5e08b4dd9b61c5fd5b287f853235c8d19b5e00a3709bafcf357c9b36add31ac92ac5f9b4e2e11549b05e341f653748ed68cb56dbabc6f9ac963a3753ca9654fdb48b8d37426ad0055e35559eb8dc0d9f25cec72dea6cc3caee9cabe612fcbccfaa91)))))
(br 158
(br 133
(br 113
(pk 8 29 0x1ffb633be2b7ae9f68677cd3992791f75038a99fe71177feb9b70d0d9f34e4d128b4336aff27c9e7b9d4b2d1058e439954ceae761a2781c3731ddd3dde21b7390c0eae1e2d3b664e1c1baaad76e93425961b33ed754c9f4503cdd529cafcf470ff8d31155a76d27c3b7e94e96b45c9aacf54e8c5961aa9a6e628b6daab26147e59f352c259b35f3e628a6db0341f1ab8a25c6b3d53499e6a369a2cf4e57c2c83e25966bcbf3e57e9b23a14d510598fa9dab5e728b656378d546d746e8762d17e3526a9bed0e6992d532675cae8b8f22c47fcb6debaab5de2d909b4c9682266aa0fafa3cc51a472b9c83155da2ca29914d3a9a2cfad749cc99649af988e7548d4b22c18c3a195ecc3ba82359932f9ca308f6b8a6dcbfd65c8f5ce865da58590f81c5323c1da4bb8be5)
(pk 9 38 0xb14e5a4aef2dbc799977e6bcd265554d826eacdb262e53bf47846ad03e453d72d7da0f906f6a56f7bd6cad1f12ea6419a54d4f1530ac1f6958b35b243b9caf161bf558a615e2f8a3d5a8344be55f0988b7397f847cb32c8c997d6c95de647d1627d2f9d14da5c577bd662d7099e6861536d6c34b243f3bd6f2d5fe9b9f5c88eb64865ab5b0d7aca78dfb6ebfd372cb5dcc696aaa96bce8e0ce579ee891962f283914c4efa3746a3a3caf833903eee0369e0348cfb3ca591da5efa34e76f12dbf739edf89a5da5c177a64cb8f4dc4bd703f462b6a1ac1d4c47dfeb245af3cf1f41b7a9f2c9eb3da9b3f6c9f0359eefdb28d157390e7511a9f07c1a3d7ce4cb039895dafa61373dce0f96a96c34868fcf89fbb77bd6d906b33a9c91d1a03e5a708a557c82bdb2c8d3e7df7adb34ed73d753165e61edde8fda4f97e4c4c92db793f340ec736ac868a58a8d5cf9e8dd7c66bffc87b4685fcf03ef3539f7498cda6da7bbb8b243ed907d6c34f5a3a3ce5ae8f90da5aae5af))
(br 105
(br 182
(pk 7 19 0xd57294edb83f78fbc5912ff459d807bfcd4dba9d9c2893de4e2830174eb7076071bb79dee503ac89a59bfca8d3c440ed48acccb61a067262992bbc91a54ce356bad497b65798694e76d559b4c8baa93c8beeb943bf23523706729b6e46ad325f179c3b2abdd2bbc88e0db64b1b0aeaa9d9e81a2c0fa5856d39f)
(br 169
(pk 7 22 0x115aa05a5b1ccf9a11e5468ce5781ceebfc8b9c5fe473c4b46a45b637bd6a908c89edd73d381b6d8d40eb0c2b33d39869ac753aff222a80e8dfbcdbed46e8464f773b8a1b31554714b0d79567b4457a2a3bcb76eacc31e3516ddd5313eb3dca4bc2035ce0d3f)
(br 210
(pk 7 17 0x619c9d482cb12de9862ba5af8973428a08f52f94c31474c77bbae4c46a57f291676f2672595f680c0b59cf116e4dbbb9d6827513d86a961a4b792bd38bfd359e5133a9ca86b8b25cfe7bbc064aa8cc304664dd5579ddf211e5089a96622d6678f60cf86b869afb7869f04fad91b2be1187c4418eb269cbdfcfa7b5)
(br 42
(pk 8 22 0x6a0723044537004165b8377be3569aaa5aa7d5548f3cc31167ac899c327ebfc89d845def22ced95c62aaa584491dad98165ff564bd736c115f4b7a1441bb9cb24b55bc98affe522cbfc8b6f545722c6abfd9eb56daa5076a7e27b0d5692c5775599eaa675d39de7386de8af4e228b795fe753ac166299064f8e6aa4b49bba035d54c9f1deb80c9e25e7abdb48ea4d9e4435c2f27be8b1bf36f90da4ddecf590022cdffca22b1c9f9361b56bc81a8c75f7a464f4569c7d54d86f7cbac25c48a4d4faa4f92d016790ed76c8a88f3cd)
(pk 9 21 0x36d4e45b93395d5a357792d9e2a25da8db17848bd33d12d74efe56a916b5066d957c5221f6689e6582d324ce1b3c6783e96996dd8ebe3d202bed732d9ec3069869a72d5288f74c80f3a9ca7698cf5a1175b0d11664ada90fa8a4b27f4e06c2cb235cfafd3cabd04aeb703697ce4059e0a7c502988eb9ddb312dd192be9dae6bc06ac3923cbb47253c155c699ec29aa72a4594f6aeeaa66ded354a7eef569d75e5f2b86781b9c367af5adfc1afd4b35cf84d85b9648a7ca9c22cb3935b6962e944226af2cf2bc162c93fb69672d771535dd19e96eef793eeeb2cd3b31aed22f946eabcdb074446a1dc5bbc55527546b4c16b3a71c5610fded407c8adfbcbdf73b3ca96e9f27cb5e2d4c366d93f4f5e6d27ed49fafdbc57cf9b676b31129ee286d9ea75929f977c38db224b0da7c4b6769b6f53bd1b43354e4ff793f7f8461fb9b33f0be16360cc28b05b6d8645d79de1cc9eda2c6aeeadfaa64407c8da9b6ce6d96a0b574b2692db6439673dca2fa68301d1114585b732d5ee296655a6e57a036df3e24e68e4459fb552115736c6b4cf40dca7505ace9c26e2d)))))
(br 91
(br 182
(pk 7 23 0x17f85916deec19dc350fa3ef205a2b5dca7a689eb0b1e9508f2bc8900c2f6f1dc8ee17be8fa8ce5e7683503ddda9cab2110307d16a3db0e56ac34c2171a7b5e238240d5a5791d161ab56da8d35e52ce502d1a0c6c3d225db54b24b3dc21b7947ce258aaa8e572d757b0d7a0b04e12b92d9cc761ad35381b6c8a68b586aa15b6cf8af25b853e8fa3d4fdd)
(br 210
(pk 8 32 0x90b03b9715df84d357f87b32d460b2c9efca418f817a6742fa092a3bd795e712be3c120664de4226a85abc23263304fac1268b94d59c21de29f747a8f6719c0f4d88b3e5fe0740d3e239e0367d38cf0ad1a57e10909b55b2be3d48dc561a3bcd3159816ea47e3c0cfa0361bca7951d553e93114b1ca61a0c3e0187db74dc8a67775e4dfb14f7347080ef0e19edeaf26e78be544bd70660e3c0ffe1c064b7d12ce2035d89187e7c61a0d0586299841f3ea3de5fddca351c55e07004e2ddea8e55d4537cd84733f261c59e07d1bb9221f79fa7b5344f2968d5a8d94beeacc6a48cfae2932a149a298ce8d1a9f6aa5aeb96aaaa34c516f597fad73cf5f146a444b9f72ed)
(br 175
(pk 8 27 0xcc237c23478354c26deb12f6f453774d3d2667ed91ff333cbef2b211dc2137aa03f28fa6109b2f913c80ce5e4298137843d8457c0115578e2a35d12d3e5903046423796d47b0b3d760ed50facf4f88cbd68742f872c84d8ab7c388f59658f497ca6dd751c5a00deb0cf8e2db7cc668f10e4783a37ac5b50db0d3c3aaa35827198a641d777406f3157be0eda039b27d4bcf49861f3ebcdb3bea8873ef28df612f9748bc99eb31b89fcfa7)
(br 169
(pk 0 0 0x0)
(br 189
(pk 8 25 0x4c8be2f85a658e4581ab2f2a3346bc6a6733ca84d897b6c340a6c369cdbb101975b6da6d597204d81acb13e0f545fe50df258abe6f5aa6b347d1d08ccb09b22157ad86c680d2c8d6ee2296232529b908edc362a63ba32872a6cc4bd71659648c57d52cf64231f10e4bcf167c8973e30eb9ab9403894fa29a3ed759a2c23728301d394f47168be1363b6b5c3db555e2a591ad6adaaf6c897552c87b246131a910cc0e2d3e03c7c187060e5ddb72816c39ec312ce5ca7743ace17d2f0d33fc80e9e37)
(pk 8 25 0x4c826d3f068090104dbb8b25457d50af85967203a9d5357a4d14c716a8900e0cde68ed23daabe6d0538f813657efacd159639ad53222cb57c8590a6ce053e5264e76c7520b3c26d1aa9b0d6da588f8185b6daa597be9372974db11933a8de46ddd02f95ebf52c26351532d85b7a64e40786a9c26d1ad335bd1dd86dad71a2c2444651ef2350327d5c73aaee9846a031190b3570d025659d46265ef293e6703a73c8cef40d2e2d048be0586c1a3b97c1dca0dbe83228720e7ccb33987540b5715f0c061336d9dca7d094b19e9db42fa9ccb2cc169a8d165d1c53f794980e4b0b2babc66e533bbac363c4382583afc7406163cd9de585aea71532cb29939cf1331d35f1cb2570392d9e4637))))))
(br 106
(pk 0 0 0x0)
(br 77
(pk 9 29 0x8bb5df90e4b221b00f08b74583e623dfd64b1a9136f530452ebc076a1a9dfa58f6037be23257cf8901ec9b73c22065d8f824475412222336f91857cead533de62a72bb246ce0911579152657bdc55b28fbc86d9e67591c975df8a2d50d9d5322ad967a3e67d70ee9f612ea343db1db48a7d314b61ad74cb546a8b0e2470c3880722389bf51846627b845e84b131a46acc717225da82ae48ed71feb57acae624b4b46a1106e91987544b9f47de43645976e4efc2556d730b90b5a916d3de53e0caf27fd62383590d59d0cc2c34d925bd41458378e25a3985acc2b28fa8cab396779e50e41cb2ab4fc54cef279cf03408f3d539f7968cf86f5a73bf368af772dc3e67a58d4232389117d230df8ae5b83e75846b55f0603d71ef92bd643e9121c1ed2c8a278958faee2a7a07d746af216ef5eb5fe27b5c1b83c211d52b6a6aa90ef4effd65ab087b450efaff1cf1908c061b823d57752665abc739e17c1abcf63e79f7caf790db3d65aec323e55b67caf5aaacb713def8ff6b9c387b2381c440e9caa86febcaacfb5437eb24f91e9d0c0757a648a37aff13daeda1ec12c1c4f21b5c8ec7198aaff1a87f0a2de5aaa7389b47cb211f2cd)
(pk 9 28 0x764b0f62a6aae7964eb5aa8c8b395195c4ac8e3ded568bb2591507689598be622b92b965dc3b3512d1fe48be534754369de7eb8dbdd3ce8b6e356ab5f9c1ab3d057fed51d383b2fa0aff51847b45f4b56b54876b9148eb5791233d7dae4506ee553bd6bfc8e2f88c18b25f6ab0ddd539b73cf36ad70f6362a619dc76062cd6871222a1172d75d05bdc4f0e0e4b1522b5c03f99146afaa77ae5e46a7986c1f0f6d56108deb51a2ccb49abdce3c3f7407ae2fe7987df01acb0c554e166a653bba095925b3c4bf5612fa8ebdf6aa9df8332cec8b33e9d5a75bed26aa846771bd6bb67c30f16688ec49c8ff56b6e25b3845847611f29b7069b9b757a651ef5b0cceb207fcad415a2708f41a2d4e7ba5a6dd9c76d3c6a796dc6c472f66d725b8957aaac7226cb3031b18ee62d5257e18a9b38683b7aecc8ac27ac36580f913519647ed61bae089136c36d0b4b8d1662cd520d2d796d5586b5c3fc6b5e2cf29476a5aabd467a967967096c3b6e45a5bb79c115b424ee80966bc77458d5e4f30adab553b4535a89b55066d679f43))))))
(br 166
(br 124
(br 139
(pk 8 31 0x348234b35b1c0a71d17fbf4b4d92771070fa63b1b80efb81bb4f1dea3936702f6f1dcd477af01726f577fbe3881d19cfbd2f7133b7f9cf1dfb79baab1bc1f03bc8310446630f6da9fbc99c6c6de635f359ba937bea313c3d81ada1a93e1fa4c7ab61a4723a555ef204db4b8ca8c36f2ca607671c5eadf3cb4dbc56b48e3889ee74cb6846d5046c6af0f734dbc5c06bf27ce40edb6d7bea301f91557a199e7783abc0d1513db5eae7559de1f4d21bcbdf0f71e7936846eb1ceffb9347a6bd3f3c8f69e6de860755e3783fa601f2a0689e6f847a43da3c69e163885da603a8635578191047ba9301de52635a8a7e1ae923a36821713d90ed33487c3d90c6f2f)
(br 118
(pk 8 24 0x13f2680e4ff085cba0b5f8e326d30ccf73ba19b62330c740736b97be7b8576c3dabf48335fc78157dc0132c719336e66cf68dde9eaf7f725a3a0397ffe43ef0ccd42fceeab6903bec3e119c383d9c91c2da5cedbbfed30fbecd3f36bfcd623bef9dda5a269e0dc237db8caff7fc1f935df21bba173ba969f978776f616f9b1c5ff27a617b91cfd85f35ff1bf5e7b897b79e3fe8650bba2193c476fb4d569ad28f0583)
(br 111
(pk 8 23 0x18690ebbeef2bf76eb8af601d7e2d00ebec63894f55e38dc74918d42e6397d2e3712d86ed85f23a585bec05838c7ff0bb5dcebf01fda1d26d09ff5fe10c78e91526c1b9eaefa7e178dcbf61ae4634d45a53d6fc2fa62fcee98ef5a79c643cdbcad1eef30ddbb49ff6fb4d3e0b43359a62e2e42534c73e6b1c47e1fbf3c1247389b0b30a0b1eac67e392d8685c7135bd72b27ccf9ae76c98725a0f0bacd1d35b0d13f48046879f821761a6bdb9de9b1ed365f8be7286099cebe4361f21943bf7ad3935a2afb5c0fa903de8a90f63bd5be12d0fbf1baad73ec86faf8be1e7abf144f163a38be991317fc8f70fff6f)
(br 86
(pk 6 25 0x2cd2f1c9f170531de17513bd0cd3c7a5e6b2fc7f8f10b6390c2f7b31c8e8718c3ef5787150bfc851910f0d391e90d6fcc7b635699ee67)
(br 181
(pk 6 23 0x1ecf88dee39b13f5a06af817b58e967750ca12281b26435a6d869ad0121d1ee73d0b8173e4359be69187bb6af2fb6a7d9e80a65a6c5e4f6dce455a635)
(pk 9 33 0x5ec6fdf6c75fe551f84d65f7961a17f1534eff10dfbb9668617dc4e29c4d74f93c37e89237fdce3ed140d78a3734f0048e6e92d5f0b4108bb7097ec702285afb09bf74d4169bcf03a330adcfee8465fb798fce77a19848707d86846c7f4f3dc2461bdd73b1cce61333ee077c85d246df792f93e863339dea4732d868cd041f4fdc52f20e3b45e8fb8ccad49a46e77921ed812169fd717ea102dced76d93c9fb6dff1781d56b9f552cd36479ec999d565fb458ecd8bc7a25a6ae97ef0e431bc55f321c6ad30137b78bc6a61a86057bf6f5f93fbd8434732dea963446af0f629ef843d5f749a02f22f6aa5cf8fbb3f6c5c0b4121c0eb0d3ee334fd9ece5a69e0fabde45ec238a8e771de7e4335a7dcea379d53185ef41157d35aae74fa59a79cabc6af20fb0d1596a5ed99ee5a5fb5c4bd36997cc7a86d31548f4830e9f19abdcf9ec70b8a90da2f0ecf63783e715e9e6adb0bde82385c990d405a643bcbe6172fc86c351d67b358df7a0f8d5230c2ce8e8464578735a3c919dc0fbd059c8ab4df3136fc61434126aebfe6b4fb9cbfb7))))))
(br 164
(br 140
(pk 8 28 0x31b2be67b5d2f7ad1e656d24cec8e2a17ea94e86d70795a9654423b6c748e895580eff45a7e5e009f3f596686074884750e3cf44322b5cea2ab721d327221ed12c0ce40eee568f7e6b30f22da791e4fdebbf39458ab6a8cbc0d9e65f1bc8e656d615992d6feb0ec5ba5bbda4f40ec99aeb883a2c0c4f08d231c59b569ad0159b6e0a64fd0e49c7411a7e8b59b35b6e0679a2993fbd90e072f1a31d24600f785e0777e5649c6e69e2deecb8b6e0e9137e14406871151c990911b307b2f87803ad5f7891d2c8fd71ae5d5d8a87b225f726da706966d25981a0376e4585537240de960369deb0b384f10c4f68ed32ce447dbb54dabef27dc6a378f7099c3693ff)
(br 105
(pk 9 38 0x14e721b7fd014fce5a7b81c9f1183023076fc1dc1946f62eec93ed692864caa34997c5f4b2cc734ea38dc4bda0353a394f861de9fdf29d7f97fcff7809ba73594ed96fdaac5f4113d0c85d4e9f4b29e3723e780c066b07fd80d2da6172e81ba18ef56472f3bca7f5b4f3baa77be11868c9ad7f8eed327b0c8e0dd46da6f0ba2787b5ccb395197cdbe9c8de4cd3c8ec31577ea8f58d423a73699e1e2aee3891d04f5a594fe477ef6e91bbede46a65aac7136f275e0d755b76d17b5d2647c21f6be0c1eef3a92dae0bd2d0c548eaf34f499966ebd24d7f8289785f0c97fb2b435b85f5a07d1c015799b8dc8e90c6a48ca7fac21fad27b73d61769ab45526af4324769efee498bdacd76d05f3cd643bbcea474b222b52c1e0746f1db546a3d35ede7ac3e3886f1b2390c3bf26ae167)
(br 91
(pk 9 32 0x4ca3acac6fc2b52e3ef1405b2d73aaeda6bfc2e92ab154c91f0fcf1a9dfa3a80acf3d2c787f590c6a7dcca12173d61f1bc8e7ac1d67b123821bff6ad69b2b6ecdfbbd647dbc48cbe471b1f6b3414fab486967dd1d12f6f238de07436f30eee7ae9948e074fc55059ec24fb8d46f2f77082f58d4e1fec0ed769e783d3292bfc6f09393748e43a711d77d53ba6f9eed50d8bd565d23a0ed701dd5a61743eff1bcad9935811cca7c484ac96121b90cc901c50b7dc82327c3d0c2fdd1c183b878d55e2358a56aeaff411c511a462a078bb5ce44b8dc8ece1baad32d2cad0f7ad25a64fdfe25ae9ac8f864111258a9457cde28b49397accfb472ba4721a9daa3d8ee97a2cd653d79236dfc8bd8910d2c4b1c754a156956d6dbc770647fd897b4133ec312f3cd94708818efdd156a8de5f846fddae6be133dd3b4cd3c5f0f5d8de35474fb01e968e979e6075ff12c1c4b471a8de0cffff73fe4b568d897e4996b0dfbbf7883cbe072381d3452c8bd)
(pk 9 29 0x2f9d5ae720f796d33b0cfb3d6464b4f30d8ab0d6f4ac6fa587b47cd725e115a0cdfb55b406777ecbb07618a27bb09e622c1aac2e72a36d32c1e1b6f8b708d5a8f9ee5ec1ccb6d4fb0daa3bcf62aee6debbcac47d1d7fb57fe37cd39f16e2e8fbff5e259be2a1b03a8fb4f3c87ba5d7b2b0d8edaace1d9a66983c5cbe0c3bd534f33aedb43b077cc7a0f34f03b69bf5980f0a697eb4302a83db765f3646ad22b5e3c8e92c0e35da6c39919c5a8dec4b5ec5cbdc6eb334f36edc6988e2ebdb7d664bf58b72a86069ac88240f77eda67778222f0c983fccb4b7ac01493dc2e8b5db0b5de4bb06499146f9e47824be65651789b06b771ba9c1b82ddeae81eff0bf773f1dd1c1846da03475e6559cab4ea0dddafb5df5ef3d3ef99e87b587742361a9cdd1dff75157c8675a88efddd7b07d1b87b8e80e872dcf48e963baffd500eec7dba106f5aa2a93c265a1615583751b69ba6f33616e26f6a7132b77a4cdfec3038462dde9e1e659ddad23a55a3cd4236b2f8be962de2c67b5baed7fcfcda5d29d7d32d31a9c81e78079b7cd1f67a7e27b6e43a3912f))))
(br 94
(br 210
(pk 7 22 0x1d53305ebc749479de45b67a436103b5428b5bfbb0d0883db6ff88b2286b73fed3152181d869e9ad8da463dbc14c684f9c32fee053bbeab544457b69e7861c2b64656f41dbd869f7c7692681d6e9243a7a9b1b4dd69be65089e457f735d4d8ab6f07a1c1263bd10c8a4cb7796d98e7668e7aef9d5052c0d)
(br 133
(pk 7 21 0x2e2f3294f4db6ebb498d5510ad6fc7faf67ba3dae17259868f373a7d9e6b2a6cd45c67f4d51dbc31f4e9c466de7bff71c914f56c53550e54d953786dec3df23414b3b10d1767b4d9d8d0aefa1910c567ad130dbdaa22a9f7cc876985310db7bce90874e9f12dea4d1effa08a90ebbef9b4db55faca61ad530d4369bdb)
(pk 9 32 0x1a634fbfd6864d628ac526adc8e4f89eda5f0ade57b63a58abdb98f717cc7fa64d530d1752eac5cef559aeb435b0d09bd366b96ec73dda28a6cad3f93c23559c97b612d9d3ef48f4f8ab288792ddd3b3bf481e65ffb784d83daff63c6f4acadf353f3dd1f003e4dace0e8ced3b492fcd69846278ab453e7ba3e67933bb6c654161a2fa58491ccfdb04c9ef2377acdb26dbda692075dd37c8dd6e2a7a2de7f4d38bd8751563d4db5d1ecf19a3e093b6ab9c936f9b79f92334f1ac6e34fafdf5891a5bfb96eda12252b61b0d30ebb1db0f0b1cfbab57b6d1e1ddcb773b55ff4b1c56fc6dcecb708e2c777b9ded5f28f896ce48cc3a433bfe962bb61e716473bb4c4f47dff77bba2abd878c227a59b6ce77b08919f48d5a6f46d27e7dddda564519da65b891c39c49fa5896be69bd80e93cdbe4a560f2fb1c2e27bccd6d9dbbcef8a62a8f9bf4e30da56d363a7ee37e4b44f154d2dcf63c49f585d16ffbfbadf9b496d3c3fc9ec722d6e7aca9143)))
(br 181
(pk 0 0 0x0)
(br 254
(br 200
(pk 0 0 0x0)
(br 139
(pk 7 25 0xeda60f8d0aefb679d355a8f9beef33cbf775182fa4f5b6d95df9322c1ae225ae730e69ea36da19269af523b6cbe7a07b717ea31b0ec2ee473c9b381f39e4cb70331cf80637a9e5e778de55dd79)
(br 48
(pk 6 20 0x5c175ba2cbe72d5bf5df6569218753c53e2d243ef20d2643accce2dd2db6ca32cf82ed39915)
(br 41
(pk 8 28 0xfba1dd2cc3a3deb3c92c1ffd1ef58ec1feea19490aa49bd36d33a190edb45b28cfe7935c465db8ffb2fccd775196643ba7fea2ca8656c79742dc1e99dd45a0265aaf0bcb69d4e51461d53e69269e43aef83b32ff27c192d9e3fd1f33807eb67adf99cc3e99a7bf45ba4d16d3c8c8b69b6e6747de622d34ceabc37ba4f9ab26a333adfb3ddd646dbf5077cdb6dea0cce9fff917e463722e1dddf848612633595)
(pk 9 32 0xecd9364c35143779cbfff4345a194c933a6b35df3aa48a7fcc1b6d26ca10d2cbeda27a4b0d59afdb701a1c4b67086b74cbfe1dd19d4cb5680fbf33aac7f91db4e75c2cfba2dd2cffeb85665a4b2a026ae990ef272756dde9f8459e173bca3e5453cc375443774ad77fb2ff9ffb318d1fe4eecf8b79243831514f69e32bc238723bd7172629e49faf4cbfcff2ff7227f6465e98ff4c98ddea3239c8aeb8f3671976c32a5e78b9dd1dc437ffba96b361aa327e2d24ea991757ed349b6e2a4385c568aa7d6e17019a84b3c07ae7fd2cead3796dc26ab38ff6d8eea8c3785e2c1743acc5bebb29a2e4eedf843d508e135b832fd0cb6ebbef9a2d1ef512f9c4b5d6d3e7666bbaa49afa66998e649343bc95a7f8a8c32607c1a8ddd17ececf1752ce432837fccb092e9c8ae1a03d31ff06c35465d01ec986f74069fc203126cc781f3b69916547f9cb6d6e3ee8b1fe351d9c8a90ed324fd661d3bef22e73a683432eb6acd26990dbdf4921c2e033b61807171ea3156b80cd43d06240f88c53f4c9f3fce7bb33bc927b625e7dbf6fdc4b6b)))))
(br 264
(br 200
(pk 0 0 0x0)
(br 54
(pk 8 27 0x6ba2cf36d99d0cd3c36934135f64540784ffaf9373c6841bfe65e17ff3bbe17ff3da415d0df9eb79e98560dfa1bd6cf5457b73d29b2a486f7ae7c09effa697546866df64bf36fd3657adb62a8dd266717f243fe0809b659f1a68b6541158f0b77ad25a59486ee9df097fba145a7ed551bdf1508c6f4f9794f9e2e6d0911ff4151974684be4fd4656ffdb7a1a4ccecf65358b741fb1ddfff427fd7e8dd014b)
(br 24
(pk 8 26 0x898d84765b93e962e97ce5ff493cdb496bf930300b9dafd1682d3154fbfeb393774c631e7927840ceebcf6f248bb5c6fd3b6b4df35df17fb66517ece37f3d66798be9637e7e4c63ee97106dd0b897d7eda157ea7c4b6fc981ba135896f34969d68973f733fec01ce2addce0c9619e12fdb635156533a18d522c88e2db2dc5ff38a83b5f9beca9f93774934b026cb74fe78973f77d82dfbadb6525a1cd059e7c9a58193ebbe43fd9ac935f887b667bd66b21fe603d55c44310ebf25aefa7d5a6b7ad71c2699117e0bc98890e6b7dedfbccf05ddd2c4f198d46f6ab4c178a661fbf10e7e2f60fe6611ed77cd5659ab862a0bb3db6f1a856a31569be60646f6333cf46f69be606f34586f7ce9c432dc2bfb6dc8a6bf2f)
(br 14
(pk 8 26 0x1df166dd1e17ecadfba1bfffdfbe621df3f211a0217afd77c053c376e778bc6cdb8be091d920ceebef3c45f7c9b29af8623cbef9a4b6e7a9f0d83603459876dc2fdf8bfc1f429293ee9c5d503737856b541c742f8708c84b69d5de25c149c267b2c6aa315657709620a5cfa4df323d14c5c37d981fd72fdaacac612db721a8de525a68b21c5477e86631bd053ea31569a48bb0b6b2b574873c9be6350db6ecacebb127aa07b6186a189ec6afeecf4f91682cf6bbfb7b6ed3396b5514ceebcc1b37b29e97e8dc65db5d9d9765f91)
(br 4
(pk 8 34 0x778fbbfcffb65dc2fefdbfba072fcd3d25a6bbe73f9411a83150bf548a66f7acbfe4c4348d9444237108bd171231b843655df0dae2d2379ea4e9c41936de7a48dcfb75d927b630e22ad31a5fa342b88d5f6064bcf17e616511319adb6fb2181fcc7cc96f5916f5e16dd944b935d9acf67ccf25aedaadb3bb14df643670f596f4e2ea4a3c5e4d664b774f34f86c86218310d22fb3b)
(br 139
(pk 6 18 0x798bd7eb6e8dc2eb89b4bf168f9b9c26d16173b1aeef9cfb61dbd08a8c73b2c5afccf93266dc187af3e4e7c69bcfec064b2f01a7e63494fa3c0c9a7a8c550ddd)
(br 113
(pk 7 17 0x5cca826b5d8b7dbc93d517f1b9263639417adaa1b0717f717da7ceea59279e2fcf49643127aa0679431bcbf5dc5a0b9124fe632e7b5c4d73461a67b4b6da8c6f6a97eca3569b18963bb04685a68b49b197e0fbedb6f3)
(pk 9 32 0x3dc6786bed3ebbe352dd94d65f9cb5aa8dd711de9f599fe7984c986ceea2cbc2386774debb171220dbde6e721c2fdd2fc5bcfc6a0c179306d236546e11bb7700d269a2f8b2468dcd3c8b179a791fba00489acc376774def2c3318380c45f6b89e7eb05c173c8871620bce1a37e52b5bf74bffd6fb69833e65fc9b288808db7d97cdef97e82caa3698b72a0379836c62423716d8f00c0686ffbdf3ccff8465e0659ec752ff791fe46f61bd65fb2ae2a34b01d27b64531ff0bb5c540e33774bf3bf7c99bece24decb75fe5d796ba7d35f61f478ee5e774de2fbffde0ba1c364b0bdf7045be9bd6ca5f8aa8d1b8c377931aeec07b6678f86332b13db3672d7f767b7734f7adb6cad527ee77c89338625b3847685e8fa45b847c997c2b65545e4685714b5da37117cc4b2f7de793210c459f23e96db06752fd26f9b28a848d0cdd4d32c54c6f1404d65fbe693e7248134c84bcab447e723e68b75d4fa486ff4c2f82757a836da4c55945c03018bab5267531bd661df3651135bec56cc065ff14c6f7ad351f3aab49379152fdd865ba7c07f66dcd0b6cbf7cde645ae493670bfdb3dd498551a15df6dd94458637e677cc8ea33941229e98aebbd))))))))
(br 200
(pk 0 0 0x0)
(br 274
(pk 8 28 0x1eb116f9d9bed24a8d7ea195df0ad94ce06b3cf99133cc37ba23b71250e94c659f17e22ee8463c0d8689e4fa1a0bedb75cd759bba367388a66e200d0f5d5a633d0359e6b5c56623a617fb76d83ff6e821fff3599f65f8be7fd7e95ba6d73e6c35164c41dbb3c686299b716f266b9f36e8b0637ca5315a499cbf36f0d7cd668624e4accdbdbf1b30d4f8bebfb8bbb4e73a2d044f1bf099d4516d61a546ccff0ff6ddf34763c37f848aff9ac3fdb7d702e97d7e446a07504ff99699eb9f9329c6ddd7d9e606870b71dd430f81fc34933b06e0b3d0cb28bfb8aa222754b)
(br 54
(pk 8 29 0x32b046f5b6f0d93e0e8b2f0ff8ab5eb694d3a886bf10f9c21979a11dc6c5bcfaef8bd8bb0d8207f6e7751692efdcfff3ed1d7ada79a677e9a2effb9df7b20c45e131c9b299c033fef594cfb60be2f3c3a16a82b5faf6d3da19475b6926735504cf845c43a898705668430e0e7c5be7b2becd6bbf4a66dd76445fe9f37dc57fc5e2a37a3e23e2c9a86d334f417fc8e0c07b733b28c72603db195f79e22dbae39d0db70d9cb3c73a1b4436cfdbc5505460bcd46e4fc36da93519ca08ab6ecfd223c197aec3b379058c2f22d0d25eac3519c8abd1976c6f926bf21b6b38cf655f1a7937d637a375d8bcc6db474d6cf9f1b76b22eed3813c277c1ffd0ce79f2e8f44a3c9f82f7cf32959d93ed3d26ca21d199cf5e79b2931d97d7e22db6d4b)
(br 34
(pk 9 30 0x92d30ad8697e0c91a7c7161b285c5b8e24499c2caa30f68642682a564708cd6d01c7962b197f97bc8f20cde11bb8b23cd45b8d84445833191d94c386350db6eb83fc12457eb8b0d3598cf317a7c6a1b7da1c10dddd0a02cf6f7c6f6197e630b8e2a365794b1b72590c36c31c46af2da176ab288e90896e4b3cd710d90de76cdb6711f1723cff4535da49f71aaa2d34bf4b7117cdf6b89adb7cf068a2a1d2f6c342b49ee9052c1a4c876511151ce445c3fcb76ca8d04962ad35985d85a35a1145b4dd4177212d0da6f98dfa8ce455042fae49b3bd22da461bb73564cf4938b6535896445bfcc4bb88bf79896357cd331bbecd28623cf5246f4fa2db7be65f8d594d6fb6d9cb6b19d87679a6b3c3fd8da45e0ff45c9af9b70fae2319a8de0ff8b7a2b4c67fa0aac5e242fcff6185d46b8ed896171b3488e98bff249cf9b6395fb391e0c6dcfb0d462a8f0b8bd0ddda7)
(br 24
(br 98
(pk 6 17 0x4b030addfa5af621e98d45df313f4361cd56582ed37cd8cc2ffb4df303798a9267a06354fc55a661daacf73e8b0def9d38cf0afba8b1559af6a769b5514cb7fb6dc06bf)
(pk 9 31 0x8b6d92c918bf27cefd2c2e996b80f554e03c780d7e7759677956d73a1a0a4cee90dced5670430714f6d957113466e24476127f63bad706d32fdb5e4cb151db54ce8643b2b9c492e90d3eeeb2a08b8f6371ddef4b266e222c4d8476ba197c181adb538ec79edc876536f4b02f264c17e71bf3e342bbe435f682bb46eb8c5a00d6edac37db2b51acc55b68621b3aefa4d96299dd1e43a371d8892c0baff10e449197fa3ee2a703ae8cb6c98e59c5f4b3cc0c17435f8ffa2d0c14ccfdd4aa1bea71160fbdaeda80996d56d8a94ece2fe4c8a6da80c780f9d05957124ce4ec2aef739b70748b759e6d8bf59b29e60afecd649a0a5896870bebf2235d0fb73d7a75a6dc9f0ac434b123dbb2926bf12cecdb9a92489cf7139cca73dc40cf34385b9104e1259dd063b17ab02e02488bae8e28f8ed24bedae732a3c969f3ce4ddd4fdcee8305f3c650463e4e9df61dffad254e8f4fdcbf6173bfe2adb1db2a1cd1dd06dbcf42b1ab54794b499d90ed330e2a8b1ff4b039dd14d77cf36a8190fa9d9edb637be65ed3e7f8cbb70ede4e57e6b63))
(br 14
(pk 8 35 0x1dd1e2e1b57e9be997398c6842fe2d1e67b6de5687ba4392c4bfb12dce439e6684dbdcb461172f05e08875f836d99c32bc22e4593650cabf6db4c877d98c87f303754682ee93eebe6378a97edbb5595b5866712f6f482dcc67fc342b75ed34e7f3dd03272d05cbd05f60cbf4980cde0bfcdb667657a03edbbede46841747d0d946f2fd1b9e8d44bdb5d86cec6dd7e441725a29bfe452ddaeb31797df65f896ffbc97f85b4fbf99de46ef926db82f2447618aa1926be1b05f4be66d917745f4e17b9db7837035e29a996dc0fa18191bdae4506a749a190ad25f3208b8ed462a3fda6ca0cf60d84f36ba9ea2ca935b8d4658b30e32edaee7c1958b9be3b49a71a1932dd3e24c5cc3f74343f622bbcf)
(br 4
(pk 8 23 0x1dd1dcbde41b28b8a1c8916635deb85f4e1159ddf6d196480f4c7ad95dd9f04306cab8a8de52c9fdb0cb3e4bcf0476ef4ee8bf22db699adf7f30431dd438b061b657967c969b484a09743f77743648d1f31c992d1b8bf22599bdb69f3d1701593c261bdd6dd94434885f4e791b7d86b1b91fbb14f26ee8bf3ccf034b3d8f11bb0d6dd77cff7a7b7c3acc17cf25be679bba5fbed8486ce198362df549b16353ee074c605e2dcacd3d760fdd2336ef9b0eb8bf79c992d3eee9dd066d4322d22fb3b)
(br 139
(pk 7 24 0x432dd941dce03cfb651eab22d7d8607cab543d8bff7ce546820979673bd3e06f3b64cb1822be2f5196e93a4921262e4d7ef2632f9fdee2722df4c362fe926cfbec867601a5bc9a6ae245c6e8f0ed7e6f888bc87b4f98bd1b85e2e32c95c577cd69f7d92f3ddd)
(br 188
(pk 8 26 0x7797e473b80c8bf2de024f9facf0d0fbadddc47ff89ab7d330d3eed3c23c5f7a08d418bf1dd6f2623bdd48c9f91d3556923569bcb193e43497fc6a0a65fb88bef1ec8f36fc29f3ba8dff31b7c397e053434b650f4bd1b9bc27f16b8b6e1b41069a5fa4b54e46aa332c551bfacd567006f46f779d5326323996922a3569b559587491eeee7823b3c9ed99585fb4836a9a790e3569b2bdf1a7bcd9ecc346ad303b0a481a7c360f90dddf58c34969feeb19aa6f12f6cf5c7c437a762fc9637ef5a3ab891)
(pk 8 33 0xafd03e7addeb32fc5ab4d3df61581f48d0c8b74b12cd3deb9f491a933a60d0db682cf20c981362ff99ff2a30d2ce2df352992da60db6da751530eab3f6f01afc11d2f34f47af697e85190648d462a82dbcc3bd679acc4f6934961bdd1b65356e24fb384fa192c685b6d549b288bf68dd7124c4bd15fa64ecf992c88f33d3c56f9a7db4e4576e1f73e69bba86c35b65f91c5594ceb327c867276f98ffa1be65089ed35d8def597e37e32cfe16d11d717e32a4eab6f7da7c935452c9fdb8360d14cdbe1a0acbd4a777c1fdc4516afc137596a377aba32065c76e7f91474664e64b3069b77cc231b844a91575b5f61b25b4cf317812cbeb44f1450109b6b5d342a915322af5a4d9514cceb8b6f3e87))))))))))))))))
(br 160
(pk 9 29 0x2385ebe4332c499f5768dcca28b0e2f987329acb74744fd1078f753b589f5dd86289ac2e1bf174bf9e1e0c3e781c5b512e2bfab2ad91d4c32d8cfc63371e65b83dd6031f4da6b0f6a9b238e90f56652f04f4dd76be4b4fa2fe7eefad3bf67ab7d403ac3a389188e6cafbbf09f1e0f178313da18c391eaa0ed1dde8f9751edd1df26bb474ef4ff455532ab5860f7740c0751d9b34b740753f4048e625f93ccf59dfa196add217afcc542163bf06439a4d36fa9966d39d7f48f74487b603c8a6eb0da2dadb431dd30e8677f1f0bc9e8e21e9559964fd5b9e09e867f843b5e7554d335cac2f5ff86f97e5b8bceb5481c27bba1ec0ed15d36e466def1d7e21743eadea166bbd5dec8ddf9d5f66e88727a3a7dd55c246af8bfe74d123b867de431cb844313ddcb707b1db238cd7fc3b87858bfce5da382fa77ddc1e0b24627b7fc8ee78f9dd3b69af)
(br 164
(br 140
(pk 9 38 0x1b47b9ae7151d5521a6eb307c22564cbd346d54e8fa3cee37c27b0778746b7eaa6bdb5bcd3d526b4dc91b2b22a02b362004a80f6a798e32621acbfe7af54ff8781f789e07dc53d288f76d09ddff08ce5a79a4d1f3d0f6036f8ece29463a5ac6e07edf8f56e2d5c9ad7f98a7e28978f747d1e7b7610d6479bd69362db8ab281eeff06ea91d80fe137c4f548e2658fdd4e4763709eb2d50e31f308327ebfcbcc2076a309c47679fbe06e06ee468bfbc9f8acb64cb23db6e2f47ca8f59af856ab14b3b70ec48cdf6abdf03a9335b47d71b8464a725607e3dde062a5b9b5dc27b9bacc5e0e46ed1538c5d51f29d1f1c4d3c0d1bbbe480e9d4abd1204f62fd122bbdb55504d8a6c91b542f7b9bebb47c7627943b1c486d547da23b81f3be280206ffb48a9e9e614f45a00aad5359a3b26433e8877b2ceaa3bdd9764f07b2f72656f031fb91d5d9233bbdcbfc4f11adc27b2f001d2924312b14d94f47c27bc23b246bbe58b)
(br 182
(pk 8 23 0xbfc2f0f8e5ea4a6e0085fa27212a732ded2b48e2c7adf0ae11df8a1187cc223200584e2096e6e2fba1448e5ee493c7fcd66eb735516d3c131e179aeee99785643babd6e2f3d32b3534f47b95773f0bcb31f16e0736e24be7276621a81f1ab4dae2ac346edf30b4f47a3feb1176fcd4657b699c86aaf004cb03a72e86ff3d7b73d71b9aec48e8ef9525445adf2b4fd3708b8e9a81cc53f775a7ad4b3a449b47d4e0dd5ad7289529bba10f1d7e20ba6f24a9ab34dec6ddddc91db52d57c197fb45766917ed23a4ac4f60757923004a96957802072a0397fc74d4c8c0ffacb2ff81c1d07b17e567fc0f3959ded95abc0e98da8b28ee5ef)
(br 230
(pk 5 20 0x23a5993cf5fecaccfb898b95dd0055e9f818b31635d28b4da1bb2dcf3)
(br 189
(pk 8 28 0x264bb0f5d47ddf8d23da654ada2ef45a35bf5dd8740454deddcb0ed03cb2736a0fae533b585aa8f9dd1b8617a65a4e5d3ccd87fc3f6b085d66c8d677c4fbdb4501288ba0f32d16efc6ad1d3d9df1e2a17fa86c83a65bbfbdb36c8c9689e2af9b5dfdd01545a7b05317b154c2a77cc89e61696f8a23b92b47c762e8367a34998f54c7fe37620f66fb49a82a9d5b26246fdd031ab097893646c2b32fa8b5880acdb42e2b7b5f00d0f688a9ad1e61127aecc59acb648da8b32d0161d26f503f3d3213d017aa958915394954d6e30edbb5dbe1c9196595b95fdc00c759b0b3df762c8323a6fc599b79801170ca7ef9f63a7136e32bb0365611aff54d165e2b43d5ebb12b7aaa6925f39150ae79be79bd6b703ece19)
(pk 8 23 0x116b56dd1bb551dbb6903b54232dccb45aa667af8a9168e36adc3e5e698bda6d46f9e48d76d5156882574cf9217e11a584bd9b67a02b722e3e3b590cddeddf826ec61d7d24ca47237590063bde1c3c9bd3c2aef6cb481ccff4f774bec32397b3d85e1f34c58b7feed1cacaaf280e0e8959b2171533d8788eaedc83dac012fa491c6da768895abc0e79adc0e9a88dd1fd63bc120f7a825c87d1f1db549203ed49a3e8651e28b455eeee7fadfdcd134c6ecf775647d69adcb7fb422c9a40c3d3f53b0cf42347ddecf728b735308e766d4da6bf516f1e2cff72f1640c2552f8b1a86beb5f0356b07c4a190fbeb65498a217c756fd860335dfe5bbcc68be85ba5affa3ef52f6bb6e5f1ddde8f97c3ccf59bbad)))))
(br 155
(pk 8 29 0x151556ccd34ebbe9b9a6646a0f72c911d9362af10784c8e5f5f8cbe51ac9249d87f93c7772d2b0655fc901d97b5dd166aa6df4b1dcf161dff7248eafd9b73b1ea61f3655fa29a2d6cb6d5fab75c48b6d47566f581d329751e3fcb7610547647548d62c6fd1af59751e075841f17e12b72a67fec95b32cdb9d8efa6d17fecbc1512532da2f66e6e175ee2d8ebf22b3ddd72ab4871aaabea32eac5f1dcff24e10797fd5412774738a512ccbc55565d775c9de1277facf34596e7daf)
(br 184
(pk 6 20 0x6edcf5b12dd331ada25aee6e8ed8628e8aac63345fea89e0f6b82abc4c51a455590fea36f251c8bee8bfb8b9c5ec7)
(br 169
(pk 5 17 0x125a6e45c8730daaf9caa6c8a43eab95555fb1dce5d6d53b3c6a065acd)
(br 111
(pk 5 14 0x30f56db1da34b7d16dd95ce7237eaaee8bcbe5d)
(pk 9 32 0xd37797cd373f611ec8566b9493631f7c0fffbd6071ddefcd2d51dcac1f0544d78e7bae54302bf6d3555fddce5affc1e3881f2f5fe86af4dde82bb64d65698e29fabc4ad856e36c0385dcfb68d2f8467b5569bc5ff4361188ee7b14fbca79364c1f72a7eb345afc77b95a65fa1abe3e7fcbf130490d55729d87dc2321bd69acf77588c4d5ca3fc26aa83d5f1e3d7859edb599844945a29bbbaf989ed926e12c32f9f74db721a6985b76a3510e190ad8927ae2fecc63ca3b189645f5fb907a3af596e2cd78ff0ffedda261a2b96dacd528f98713d3faa8b5631ead18f3ed0d1af4349bfecf59aaa7147bc747be8b698564cf8fef26e175b914c459173765144d1db7bed50ba3af581d0064c655083e1e67d7ff456e61728dd7e698ef16ad3107c3fffe4f38c9377dedcdbc55994277a6ea9ee90bf8b22c5f94e287ee287951e692791bd7aad351f15be649ad243432db170f9245a69a61f0497d1aa977eca54f888f8bb9db6c48b451a9b76a73951be352fa7e8717e8b35a6978bfad0c62c6a2bca6ca6f744ca6ebf0bd39373c9917c5ebc99aa837d532534768f170ffcf6dad55535a94d8eb89f487228bcba136dabf5)))))))))))
(br 180
(br 146
(br 113
(br 133
(pk 8 29 0xcd853eadae92d553a3eae714cadf423e2d1bd3ddd1422e875370af68eebcd25536c84dcc1aedd11b6ae688577466d9fee17c8c0b81a8f846bb3dde768fb34487a2e8b624d2cd5d760e3115e4c6d7d32e0f465185f231d44962a6eb925e71b8cdc98e81f552aa7191e60d6bb7ea3ad9790a38e126205317da555d4dba6b372026ead3933231f6a39b771748fa07431ddf29618eaef1311ce647bdd59a48f64c069bf01ba6c574754de69a01adbbcce624869baf9233551a9b2be0d2aa0e69af39df11936d3b4de249555a61d36ebb54d162a992c26ad4790cc3942ab1b7c473a75fed2d56bab40da7349a4f07a2c8f1a15c577278707895b540d3f08c8d532f321a5)
(br 140
(pk 9 26 0x22cbbdafb1a149b5548b1705e688f176583c8b7984f75da6dd7ccaac47f94726c5f471fb8178f312f91debb2459ee0e3c769558b313b9d5ca64c8c077d8fdcf323ee57d23a4db2a9a6648c516920bc98ff4caa6aa91ecc3dccb405fdc7ee15b6576b354da4c7faa628e997f9ca4fc232cdafaaaa18db91633c93df51fbb5db2a75990ca18d14e6f05ddca994f36dfea7db215464f22de8be7115eec93663d436136c79018d339e272cb2cf4cdbf3a21463577144268e99c8e5ff549598a31bce5a5cb856d8d0a4ce587c473fcc792c2ae07c4f406347286e51b235a34d393d5bf3dfcbbd426cbe288f554facb397aa3e6dace2d4e1a86b0aee19766f43be550ac8b4753b4d84f4b38f2ce662985dc7b451f53a2c5123c2a1a9336bd4ebca3e91ce4eedb21c92146f72c1f1dd1ebfc268c93a7792ede8fa2e3303946378cc0ef20fec9bf76d5e37)
(br 105
(pk 7 22 0x15d0efbf25dc3f06f0d537261d595ac3935425693d323986e2670da637eb80ece0d88c2a2e51a6292e56baf879eb13c65e1a6a517d1c734b3a91a4a4336ee44b75699ee518ef8cb1f8de6772f1469b924d5cbe7579250fe9c9a43498b)
(br 84
(pk 9 24 0xda6d62a7196241e80a298de8d3a821b115f6d19cc4ac0d3f15ebd014538f15e0b08da737431e773d34c492d7cab2ae9d291f618afb4a35ff5637b554e8a6d1f23d2ff12e421b2fd64700fdabfcab0b49451574dd0e9ea3a828d4c9c91e2cbfd467bea3459df6abcc8fc887aa7246e4ac0c7f779da43404d4f5a3aaf8f8c743626d2b79157fbca3e1bea22288cc8d88fb56d93bbae3d478d91faacb1f486d78d1973256f7af6914ee5f0aa3d72d90923e364125671906278e50c8fbbb5e3968f38f930ccc38dfee60d55d051c5713d1a9669a613fd6ab46929eb11b648691b864dd53d3a99d87d49f91e674af157613d57c45d101ae4bfe2cfa432ff8d3ba0c7a361afacbfcaef589388ccea8f4b16f5c5325a1b4d0915df5328d258233b9462ab0fa995b0cf5c64cc468ab5e3bb69e92b0bd7dd28d7f97fa5379dd57bd71f15cbe8af304cfa1245aeaa99e21e9a3a7a521a34f599279e5aa3d5fe715da34dd6d1f6bd1f046ee6d1c78c825c91ff7c11a370c72ea61219cfac828f4565857da79419a418f97fc046d578a64d7d1969ba609b0b69176433bef5fa886e45c9abfc5f4b12ebda6097233a53d7ea3fad)
(br 134
(pk 5 16 0x1b57dcb557f83721a9c9af4439926a9eacce4723f4457e1faa48968294a3b3)
(br 188
(pk 7 24 0x1e59b5fe820f63a1d6dccb6899cc5eab31abae826759934568d3ba1d17c48bf4ef517e4cc72e8f88b479151d17c1f7922e5deb64672d26f2db8ddae793d625a6809f4c5263ea5547d96359a0f3ddb3b4128fbd59b99dbb4591bc99d8ed96fd10c6d52fb129b3632e341bd35991abe0f569eb0b9114f2f552384f75)
(pk 9 26 0xf43582af08c99daa8ea7e478d887ef9368c684aff2d366c6df590ceaf12592d3b936bc72d4ed59a75118e58a2cdbd18a361dee0e30f6628d0d01415558e674959b4c8e3d636cb251cfd423223c582328bab07c68e609a8c91dea6583cee73be82e4bb0460fc657f94e4ae6947fdcf719d2c9a0c81f798c78f3ba8d67958a9b2b9abff4c8fab01bc6c5f144697e02bfc454684c121d69b720e894f2bc1d2bdba68d69c522f4794d3a9aaafa28c0e22afcd08c99cd135554dbd6828cd6fd7945d590d09681d5ff5e8b8d3d3caefb9a3263baae9325aab1b9341692f8a196a39af359fd81a47a4cdb8b06fbdd79b61bebe488f65f2aa6468fbb53262d77149e22cde6ddb8dc6595c3c45c6a4b5d288b809cdb70adf672af5fe07e8c5ff27965f748f6aaaa0f7bebfcbe936af2b5ebb44bae03b3826ea3ed39e25f554c4fac23393ceae608d4e6da4d7acc964a8b8d1b2dfb59a08a24b15e9c2692f7cc5ea53b6e194ee6d52ab1bb449a0f7bec331db798e6d33e9a6ae72b120c6f16ac1aed7d9968f3ed2bba72924d5f4159aabeb1874606352faff770fa579c49e3308daad1365a38d1bdf313441dc54595e8e4a728797)))))))
(br 117
(br 109
(pk 8 20 0x32cced2434c95db2df037191c4a1256517242e88cba5615ea44bd472be5fe5feae949949097a877da26734d781c3f5d87b8246b2b4c988a8be2bea4a09fb15d0cbc3757c8a2a228a97eb49525a5d42f1421316e4fd733bd5a2962b9c8dbb949090f68d6eaff52b1d52c948646fab451cc739a481d7f8f1fb3751d5689250bc678637c868e6c8cf4867d14bef04c0dca213d9d5368a491c474a2550969ba8ebcabf)
(br 127
(pk 8 21 0x1b7bdd50a07619ba133117e176d21ab856758c448949226644b562f9d634490b4af7f932511d64a5758a07824292905d4546ad769b1fe1faaaa9b94eb145325f0b0a1690a5ef5856bfc7f9b47e428efa2c8be55540736beac53a7d79e5eb2ba50bca2a98516bcc826509375f124c962a515cbc2609162a078d658b721a7e2f36f97be772a7de7d544e617a353f729dcf286624f1baa14b)
(pk 9 27 0x15e08d6756fa97c710efe1bdf0379ab06e37c7d03b0db4c5b2f7d5a13fb659b55d5699251d6ea43a7bee4fa1589259565f32d3783eb6a83ff3de559ef62986ad2ad5a24ef994904d56f5144e9e852fab8ab136292c58ae579b3550d6495eae6cf2cef85f59ab62829bf5a59c65e43f0b8ef962a512c5a18aec8cbe35394698e536128e03703fac8deff33ab5aa7afbda6f4f7930cced5792798e928d8b09e5562e90dfda0746a65248e12bf1b2e5536ab45de2799d52759661572ae3975090a3ef89f8ab9da3aaf8e70c2ad206d16ab0cea152faba4ec53df61b48a2732ba2d88e290c99d206e6e32ee8be67753bb62c90d45097d9646945ef85643619b588fc822fec8873262960ef9871bea6dd252328749540d49b12b031a8464eb13db425ea570ad1cf7cb7693123a495d629765d9abbe348b24d0befb1d0e8b8e57fd4cd314d7eee2dc65c2bba4987c33119555c645f065d9a8da2a8fcf1619caa282477795197157484f4b2f)))
(br 111
(br 136
(pk 8 28 0x213e501eaa4a27a7e8095dae8e8df9150ad3f163a0aad1ae7087d95daac4d5a4177b5d9bee85d5539dba124049e99495982426ea4d63b92ace4aff6414a47ce5ced725ad94ca4aaae5633d76d7c7935cbb13b140ed91a9d53f4cc2b94e592aa89f1e3a97c80b9a998e15b442eaa9f524572f471d5cedb54cc6288ea8e75a6a6749345747646d7697a7b8a62a9b469cb6d32922b9fee543)
(br 171
(pk 7 24 0x1a3552aa866e96fc011b10d5c73bebfbf4bb5557fedc3acae4368f2cd4bb3d0aea1657a40e6573f2377e825ba73edc51853498f07943f54c25a868e5ff6605fa4d2368ead01d7ee2ba8f72b52b239c38f40275aff6bf2d661fb9532a98555543d5f129fa34efdd3498d4e9215d9edb74d5d8bdf6b35f7a431ebaaa61fe98e643f218daef16d8f3ef22bd6ae2bcfd299bf5)
(br 101
(pk 7 23 0xefa190a2696bfc169a25143a8f8be254e4cd55eaac992b44305756a9cc98f397fab914991df538519a3989c78e66a29d5f4ca9aad32123d4392132971eeb15f54a9aada694216ec8f95fba11af9d6077cf713d7c4c8fb7400dfe699bc5f4fe3c5f4fcaf248fc3a17d5d29ce6ad527f4ec636426f5cebfcab93ea0de9)
(pk 9 27 0x29f9b4b4903ac743aab6ab2aa9c4358b5512e680e53d9ed3486acf48774b63a29c28bfea30eb15a6b47334a9eb342cfc742dfa855ec2b53c86b65ab36ba7ed3a658a1be0e12e3ac76d8bd7daa8746f805afb258ac66cb67e17d4f352174ab924beea6970e4c97c54b4beacdf6eec9a9935284b44aaf15f45aab4d144236da3da7b2924a3f086d2aaa585eaecba15a20695bcf77ace3227cd6a886c66fa1d470234cb5c2612752b4bce692be493559868afbd5fe7de514fd34fc6c9d6495f49a6ac1759b198ef54a6b98fd6264974534dd54bba80acde2c73a91cfb5311ca756ac552be5f74ad1b179ee31ac5d165cb16159591daa352c5755f0475653b8abfc6adb0d88c94e0e56cfc4ba453c8d637891ddd253a9a47f242fc2b4a698cae4b5b7aeb732eef096730fb65a0ee53d54aaa58b0a25a34eb252f03e70eb158d3f8f23a923d73697a9a529267e472a5320998d1f4b2b7d494ae47268916297aaad20dcf10755b6deb3dc8e636ab742bc75a45e993ba2524942fdebe2b52c8695bce5b6dcc275cf5239cda50a29f2494d78cc1))))
(pk 9 30 0x2ff24bec86620f32bbffbd5237b9c82944a513a85f12d7229d3d1aa984c1683dce405dee4a9bfd045f317d84dce0f32e3cb73a9efa50afb424537c28287c89ed778abc82b76c8a19fba9584c17d161d681c2792a1886fa961caf86eed5eb8a8de46fc3f3eb4cc42ed122b5c4f196be860f396d90b996e84e9e820f57054faae5b989cfd9b277a1bc83cfa50a59d4431169d28ea4b2537b7c1b1ec0d43e0b961df03a6595c72ec9bc834e62fb619ca51219cc27a5e915d66809243cef7d0ba3595895b4c8abfc8621b2c32d7de253c2b4684c6f6232ca251f38ea957e0f6ef3ace492e73907f91c6477d96157bea792653c9e779e5c89f628cb8d1c3bd24cefe59c915c52ddce433be6e53c3f1cc6af94e2ff7a52a6724329f1b8715585d1a433ac6587aa6229ec9d6a99ef247ba510c7fa4078fc2a1ffdb1072be4938ac506ed53dd7f89fa5d4a93caf8de2fe92dc27a50ce3705d420dfa5e5e9e58a5ed82e3d2a0739f94ee24bd8d2144c7d158f17a175724a0e992c7a5129d2b0d973cedf5))))
(br 134
(br 151
(br 111
(pk 8 22 0x399a40574b68f2d8d9d60f6ddde5d16d6281c1e9f8ee490e2db96b8d40dafcd82774023d3c4dfa9c381d3f004bc733909a7e3b2fbec4f6cb46a5bbd76c82475c8becc7add86cd3db6008e7e45e5b9f2189f7ab35563a4d5f1de15e49add23beb822ad7ee2f523aef8f0264057e0bca7ef521d9ed715b19ee09fe039cbbb5feef1f5dd7159978bff64323ac4792f0089fef1deda58ba323756cb3627a65ae2decdce62b64347)
(pk 9 31 0x1b6cb1da4c01315aab4d6354e87bdb1aa4ad9343c6d0a2f55bbc0e411303e756a7d3a974d6432493d1ed1d521c5b7a0eeed3a2dc14d579ac0fbd17f2876ad55a49dc2e1b6d90e7ace08706d7d5568b3d9963582ab08c5faf428b734cfcaf5b6db75aa03ea0c5967d5b479be8fa6aac5e6b412f99f5cf507a6a4a6486439e9ae7c1dbee6aaddedb730f5cc6a9d2f87fb945b157a0708deb6dfd49db516f6d6643a73d41b6d8199a62e5479eacc8767b07dde77a6daaac27b0ef6c8246a6ab797d66e715be64b32cd6f0bf480b28bfe8e4c6c5f4049e2fa1cbb6db13ac6dd9e6c9f9741b795f09ae2db311fe1f03e4cbd6fa72d3bf6d7b078fbb2b88ff73bd59ee7c7b5e4fa69d6d7317397d0d6c4f8cafc9dcf46d6c7fbedca4317d89acbd2cb36bb230045e62355390d6a6747))
(br 171
(pk 9 28 0x10146adb4d5e62fb5a986beda7d06c63a53576b54ebeda27d777393ace6d468c6cf083b6531b57b0a51260bccb53506c3bf5ad7d45b0637c1b5b157a095ac8aa985db2073ebdf79f569974beef3bacc1eda2a5e656356baa6b505c94990f1b1ba3554d6bf67d0fdc0cce2ae2b44f76c80887499a7e95787b491f63706c464cb1f67496878bdea6bf2e085fe9fb7d3a5f7a8aadabc2d24fecef1a40c32def4ea3a6597e08cc3d8a9ee2d60bb878ba5e1f0ba1e6a35c9ff796cee1ed1154903a8c7a5b5f7aed8ba4a2aa5679aed9c8385d420905dd6c0b57ceb7fdce0c6bc159f28ecce351844fc6d76eeea356da755eb51baced11dea9b734c51c2d879eb4ac3203f6f54d17cf9ea2a56e0b6c54be0d9db5c6a473b99d66d2efa7153de3b0ef069334bfa5ef85fe0e8d54e9f7965641bb004180707ec5de51517f4c5f6b20c93cde9df0a136ec19ebbc9fdb31772097c968abdf3ba154f6a29f4b394ed72887772cd7901dae10ef4edbda53877b64dcc61bd64b596c29d3ba9db25b774c56a7a6b1445e06471543)
(pk 9 38 0xbcee5efb72bca023b0d706bb828ead915857c9f433e991977bc4f7bedaaa836d601f5f3ea6a16091d6bbbcfa330ab91a375544f990045fa3338becb3adceaf7fd2cdbf51b7c8f4a119675bd6776d347bdced366196efbbfb04ffb0fa58360bd2fccd16e4c25d98fba1bd60740f6cf255a605eeef9fb55b6fd589ebb707a5d47bd69f0f6a332cce8577c135a7edac321bdff117ebd6603ffa9dea940bfc41aacced737da5de3fc865a8edeb3bb6d969953a09a80e483d6117af80d299cfb04cb7a8d455b2daea04aa5f0669aac132cce33d7a7476f7e4ae2fb69a1441671cace8f78b6b4d0aa566fbbd52b336e4abdd42a89e943cd96545e259f7fc99f20870348abefb12cc96b1b9ef9d8b7b5dd06fc85f3f055e1544f36d9c07ff66cfa967d8b6f366d725623ed2eac2f8bebaaf4b498d5b70aa27af67de9acdff6b10eb2c96ad53a4b5dff17cd0f024a03aad975539eed8aaccf37fda6bb4fdd4ac5ee537d0a9d18e43c17fd240d53b6ceb6c89e0c2fd9a51d98878ff4d10159ba8f501258aed89e3b317a9050e9a3fcca7d4aa43471ebbdb6ad03524a69ba4542f7beceb1d91f5f82b54ffc5e483b2d004df066d8ae973)))
(br 158
(br 106
(pk 7 28 0x1b5ce127d2ea34f53e75a0407ee28fa1a5b1c2bb721a55c14532b5c8ae5aa1d38d76dc868aa0b38e4eeaa65aa655cc8a73d7b5533b6312fd52431abc6353eb9e9db0c93f5aa665fc4ee9219f7a3f340711d789628d76856a0e1bef7acef9f8ece32c656a0ad5eadf8e4c6b71537551aa6504b5d9d221a0aba3e0c33a581903971db1)
(br 178
(pk 9 27 0x3948b6a64d3569becea7581a7d16a8d2df64fa28b4d3e3d816d578f69c6d9a76f593aee1434ead63b4da243b1877cd6ba05977d9ee9fb6f299deb5d1efad0ba4697ad3c7afa7ae3a071e87c0fed0962c936fef2158c1b1af29ee2157cba074fcc7763b9e9cbdbd776fc8537e9c6b318e27d4fcf6d41b900df65ae969a7c516d53835633b3946c3b6717d145fad72aba918d966fd3c40340ee4b75f55a6869f0b3e40aff4dd5347d3574f1bb067da29a4ed4e928f9936a9fd45f23afa960723b03aa60fcd356d0b65a65c464180eec3907522a8dc0fdbf01f945377526af691ef2e1035ad5bf54c96438378876fa04a6ba0cf5ed9a2ed5807ef670986abe4e9503fe6e77b4c265f1b54c871a7be9e794358106af775261ac6e2b320dc793e7ade6067acd51eeee11e8e5f5f647c7dd73b3ee74e5926be987692db4e1f12308e9ebe9adb9a2f54d6dde38e1ba8aba0c4b7d578773bda674e80f5c546d3ba757)
(pk 8 28 0x9dda5d4097c731a61929f06d1e9fb0886e53f732c26e74d1b47b0b4d5e857a0bfc4f29f77ad1d0fa15a6ab3b3bd142fcd268d9cb9c181f5a818ed3e034553f9048ce06e5b788b5e3db56108c07a62ae29a8390737d404d7891ed493e8d69d8437835706a8506030ecd7945f1adaa3c39e577b4d5e07152df0848c1ab98639a76707744a1a570f80087d6aaa96f4e9f9dfbbb07613cf2254e33cf93f3dbfcc631adcfbe2ddb0cd66e3906aae12e547c013d51b8a2aef4fd386ace7f8f404db476c216b5f9534fa279b6ac7d9321a6baea05a601b699ee28620794c70a0e20c76f59be774eea8fb3701c6dd9a7ce6d3fd890e42aacc68f9dc872bb54439dbcc006ecbb3ca5ac2063fd6aae8113d90e033d79621dd1a7d55694b)))
(br 166
(br 139
(pk 9 28 0xef0f41c3d5fbb1c9c5a67d47b6aade59cee87ca7a698c5f2bc358b39639eb5c38890e57d1e7d6d6ca2e7e4bbb08c81ad7ddb386c5b9ef91e8564ac7d32ac7f97eda6517d8ecc635995f76e586de4073565c3e06b76933191f6e53ce5b2d37da1a766dc4f2eecda665061d8962b252dd46f253c0f48ef28d1e9a1f23be40c6f9db524c5cd9c722bccd1ab360f29ea3338919c766da63551d6865a33f7bd00fbf6e25d269d58a98f66d7195ae4ab8acdb743aa3035566fc3569518a8b85f9bea7d28c3b9aab3194fda3c5e898232a95e8504b3bc8a846516a3db9160c8dccea3453318ad993fe285416c788a648d7d66b73ed2eec2e3d65695aa19de5f51a681ca7886d755a8c3bcb8235f1517e29e19de725bfac2fb3d981e3bda5590eec0f21dbf2ed7e3ebcb19a43b5f2fde9de0c6777a68cef97ed76c1db2b21abdde3fc011eb3ddb4856a329eb31bcf3086f50ea8ca7abcce9aca32c7c9)
(br 111
(br 124
(pk 7 18 0xf28743bf91b5da426719c26396c3ef2698386cc7250781a03bd3dc968f75d7c0dfd44b3a7d820be36d3820092d7ab9c6ae44a5b6903c075f83b6646416b8cc3e9f85c011ab9e3c09b7fc9e43)
(br 106
(pk 5 18 0xd3c64f40ebb68b2b21adfa496cbf31bbc638facc4f65532eb7)
(br 66
(pk 9 24 0x3a9b24adde6cad9dd0dde9dd2f3baa10bd2d58a633bb576617ace08d47d01cbdff73b54bea78012cfba0eff424159e91adfe1576680ec92cb37d21b6fc0bf762d0b7dd55a4bc98d05ee7743dc3be074d3eeba1d3a9760935a52d47482169ddb7e9227f04f73e81ecc7b9abcedc0b9a92dde250bd4f2f90d274897761a5c8ddbf13cff8adeec12ff353eaac770779db9dee78a60bf049643b76ab0eff746b1d348079672c0bc1db90d7797e72d565ad36e7315c53a7d21887667f853cbd76827245aecb7156bf04ea475c94fee91d0025e868a79fe3ba01bfc6ba278bcb1d5a3232f43096979f4865693d6fcebcb0bdc9dd3df6e599fe365a453009d4fbcbbb2ecd7ec6b8ef8965f3ab9cfb6617c10bd4f20dbf3dceead8f2fff74a79017fd91a4d91d779eaac5f05cebe41127d20e984b1d7fd0d2ff962194f259ff1f)
(br 98
(pk 8 21 0x58af58c4ba4d9ffbc5ea828f1ead895e26d0adf1d7086f20f7574d263f24296c4c0e42b9c2647003f8778bd67e1dde1c2483decac68577cc5b24b5a62df5da6cd96c9b36fce78bd5062cbf5f10cc6e505a71d1ab9c5bb4a513d958417d69adc0e72ee2d9ca1bbc831e416310dff9762dfff6e689a7ba5b47f901bb2bb7e79b6496439b7797421243653c74cb712cf353deae75f1dcbfd4f14f833f0d96c7da27aef12ea25faf849f4e4bb3504bafd84a78f93746f5f390bc5312aac0ebfd3f7966da46a7d4797d14c03cb)
(pk 9 28 0xda103b0a35046421ade3ed903b5407ef3cf3b4ce45b9a905f50bcb21674337ff850945dff3febe38aff0497dcc11e91e6be47fd7e2c799a61423239eebeda6c8615adc14fd2ebb2d0f53595a6dd09caa23fc06af8ee96eca1765569b5b20e101b1e2790f5c356bf3ede246e5a18cf57c79eee965c63e9854e8376fce331e42b8c9a9f47fcfff95f2175eec637140eb7e697a41ffb900e6ad2b7e8f713623e0b49972b1b7c28d62da78f47b0a7d0baece417429caac0e7dd28742b69b218ff49b31ff738d846d15fecbadfbca75c51c59585da466397b7bfe41bb5eda6279f47bf393a0e3fecf874307eef33fe1b8cc5ffe5ff1b36fe28e5cd2f9c50dd8a15b4d837cacdbd3a7a0dc974c286de5f830b160b8376505c717142347c0eb7e65775ce6dc97ff493eb4d90d16a799b855bf5fe63e91bcb6cb4279aad0e837b2d47ce1c0e0ded09945b0ba9eb153b04bf219f56e3972d8e9dd216cc0221402cd81dce32aa187ffba7fcd0b379546f09dbb4d169d656bed7216b4218d3f85b33fbadca7c53)))))
(br 83
(br 117
(pk 8 34 0x2f7be5d1ab4aad8e672fa142bef2a725b92dff7935a4aff45967f66c9456285f342d97c0ed28e38bfe5b8a24df7c6a715e24b1311dbaf28b5feb1608b6b52785e778bd0e99c6a55cb7a792f0cf7cf7d04be5a87ca89e41e58d782fb7912b352501e2c35b7e4b2dd7fc79e74445f78d6ec8527f2625649c530af19474be4b7a7a69861723b4a092c91f7adf9677f9df76d11abb9de77cd09b0c717daec3dac5792dc5e17c7adfbfe288cc5d8bd1df674f4154d96eb7ef2cbbfe1ec515b1bc83cb2581e3712cd1bb3bbbc0e172095af)
(br 113
(pk 8 20 0x12b07c871c4967985cca72c365f396f10bd19577f84b1bcd4e8bafabb8257839050af5aeda78a9bbb279762b0675d34e99f4be073dd763ea58facb049189ea7cfc36a35598da6da29a3531fec15a8c6a51dd8467107f944d1632385e2cca1ab6f5e5787fad86cbf049ad17dbcce70ba9e6892c1e4c82170d9cb53c934a5793cb68a6927d2bfcacc24c6ee44f79328ac15ae879d7b2e5b0396e8a747b66ddca2da6d93645df65eda6fb30e437961c9c43cdbc10392ebcd76557eb4da7436d147ca3b3f4f)
(pk 9 27 0x1ee34886e4bfe0a3e8776d46f2ff81d9cee2f0ef85e77257ada46f851970bfb227a7e00aff2f09e6f9d3c8023be77c98cffdc794fdb7668677c5a10e746c0f5d03e82940f17b528d2c8f3bb4c6e49dd9e6bc4b49a8f714368f817eb6eeceed22bc3f64d714d9286cbbffb8af724c7bed87c2fcde58dbaf4b22c4be51ed2771df36cc6ff9dcce8f0f6f2d36e5aee8c0f251712895a67fb968f692eadf9f6088b0912b47bc97608bb3f13c860b953fe2b8514629b7fcd923a8cef7fca6f49e63892ca31df1bec604a8cac7c1df118ee238ac3be5f9258cfffd8e23bf782b67e2c9a3de4a309836647a15a6c516e5e3aab6cdce2f22c9a3e636dca392bfdb6695d219a529a6770906edbb6cef5d0056fc862ecd9267bbbcfa4317bffae1ede9e696709fe51eca1dfbce5a72a31de7eaf7fd1d1dc498db6389460787b475ce72435f65e0bd7e6b6fe4afd700477ede9348be4ce325f12f48029a0dd1a4d87b06fffc513f65dddaed27ddb6930957a8de5ee417fd26cf6ab6364ee8fb572c3dbd607e29a4d76af0b92ca7a6b0c23d1)))
(br 160
(br 41
(pk 8 21 0x5d8377be69eb4c11981f3297bfef251bfe855d85bc2bebc82f044adbf96432eebcef3fd6c279263638a0bba8fb7e21995a6dce49bd428fb1f57bfe3fd4f2092a8ccb6b9d4c4c654fbe8f1df68d91c265d2f966c56cf27a863d3fdf6779dfe70905ffd1187d269eafb50aff28f9dd6c7f8cc0ed1db1b268f9db49bfe071c4f4b6ce2db6d34b70936a4deae747db63665f44c621c2de021765333f2c7dd363fc4ae149ffd91e73b1b6fc93faf3ed8966fb433b)
(pk 9 26 0x2795e8dc27fdbbcb738b0412efc27afa8f2f8837173ede499dfb6c4826fd17eeb4d9e473d7ed9bedbcd3c1f617155fa072dcc39947f8ed0c8ddb625931b20a4c3686985463b30ed43be28fb5cd778beb366d753bd28f67e2563821ded9ae7d610f88e98c1f5797cfa69edb824351f13fcb9cab1d94f52b37de4ef7a41435859c46fb6c451d7bbd0c32c3b673bd7e0aa24a27a4c8765569b17d9467434d613cfbf63ef38b743315b7985b6ba467d66c869fffc6cf332b0c267a6720b75ae4716dff4a792adb5f6b4c65f16a2f1e215e784c25bf75f63422d8cbf6c4eeddf1b41ba35b3391c6672d2fbcbfeeeb096fa47d2dde4c6853ccec5aad9e9a790d611d98777576ffb4d8ff430aecc6564ff0b0dcfe46f31a4c5b2fbb81d0a009075c3da3e2e85c86f21eccb2fb0cd1fb7aa32f))
(br 82
(pk 7 17 0xe765ca7f383ced345fff91cfb63077b63cffc11ee11e91d5e23f7b38862f996efdbb8a8241ee9e59ca780c9af2c874f51e9a4719e0b4c3da9229ee5f4fd1fffbc8d9e41f16c8e8b3a47c6793db06b5eb7)
(br 98
(pk 7 19 0x49da96c8e6369a7e379f742a4c5abd289063ea313d28f25aeb97d868b08c00bbcc68f2a47b5b16fed468fa51df036f51e25332d86652fcfa2a1ed1f0ba16cc79fb396baff618d4a78eaf106e477aa349a0ec9cb17765b70ef89e8525a8b1abb92632dcb1df0050a2dcfde28f1ae1)
(br 167
(br 62
(pk 9 23 0x152b63291c519a2ec29cb876090ab553cc4bf2196a342365ac633d6b0836db8ce2ffdcfeeba61ef18c3e046c7b62faa4c68f6da4ed41b0ed9672d7cba6ddff0bff73978bf4658740fbfd6e090c6516d6acd8516732c138a80c2a3d841df756b628dfbbd428b7c50ee6927860ff720dfe2db08ec3e3d27dc4ffa7e4fd6e53d0af27fe0ab2dfb8b5a6cf2db45b4f146d733c113da6d0d3bcc4c6c2ab30e8c536d36fb2fc8766af0b636874c6bda6a8de55e69e3422d88e368ebbd6ad7004fb67a9b1536ceab4d3cb1b0cf2c35b2a6d6fb61eb9e71def7fe16c6cf556e77fde50d39621ab6a8b5c7a2e624313f4c9b84315aedbfe1b5bf2fc1b3d2dde41f1bc3db6ce56c3b8a654de120906a6e16cc1ec760ee4dea6bca8ca7abe2cc73280696e0b5ff615f4d6da8c6332d0a69cd3b2a5b6cf04b5278ce03f6c1bf6d37168ef9165f1d8dea3699a7f611fbcbec3ff24d6e07fca7e319a9de8ae79d)
(pk 8 22 0x5d8eb705b6777ec656d93ee26db3907082323a698da4ceb52dd5e6177ffc1db1ad5e917c501b168d47bed8df191f7996634fca78bb48e2356d871617bc19301dfee99da6cafee8dc86a155eb5430f48e0f4d5fe118f477f6c4f0d223db64693bd8e7bae28d41e99c5bf3df16953b42af3ccd3ce910ebdf6c6fcfc6b04829357bc91e2c9a7ae5e103e0bc16bb08cc82f46bff0f741ff99d1e3b6dfd877c1c21c5ea7edb2ccccc28a6dc7c4561f216c5e3c933b0e76f9ffbedca3779e58d1e8a623b9de8c7a4c75ba2d9d2397cba078a6f4b4c4ace5e546db0efad8f7bfd869a8b1de2899c4ac6b053ab361a6bd47c3d82678f1a64d1e8b5cb4d29fce5b82db6e4c8ef5a3cf4b7b33b1b))
(pk 8 20 0xe2ffb6a4846c3ef0f6172dc779fa2d5e4599cec2fbd7799c22c2abcb14ecc6d7ad18f4cb16ac9683677bd49a7ebb049d1c9dafc9317c7dbdd9b529e8b43e6ca4c5d674187534f22d423670df7ac509e765badf8abdad70d87b779caccbabf47c671dc99df24a7874f4b58cd96bcd0bf31b37c546e1b4d77bca3e2a7b16ed8ea4132e2d47cfad73378e755feef6b8aecb6e8f927fdc2f62836ce05d8e8b471828b3eb5d1f53c197b327a6c676d19ddd1e38a3e1ede5536e5c3a45d7a683606eaf2ea4b2aacf6516a3e93db5b))))))))
(pk 9 27 0x35e0494db819b736e077fa3e50a298c7262aeec95c4bab50f18f1c2f079de7c07a54391f6d49b5699daad103a7fc8bb341dc9790390e9aa9a70bd1dea2530e39cafa63da9ddea631d8c71df4c09d49bea2f318313eb64fbd41ea8b66a8d819dec7240f31bd66a3bbde5b6a8ade51b714ee9f673bad94d17bd4db86f1c63991a9539f03f233d3b91d40f06852b50eb31e6ab811461f5b03c0cbec653cd0f35b470ea0cb6daad788aa8cbc2dbeeb80c5ee54d318f35b53b93c4e53eccb2c23950afab44c69a722f78997aa0332c73af3e248df5559d6da24fa0392d2e2b54264cb2c8aa918ccbf1349ce39ea7d63a6a1c72ba878cbd700e6a3876366923d38c6658cbf54a59a9c8f92d2472a498941a1b5d925f4138d29fd47f8e5b778aa5a48e7dff8fa32cbfff23849d794d52f5b032bd5b31a56109a69872ab48ed53094045b727d9f8b)))))
(br 198
(br 159
(br 146
(br 112
(pk 9 32 0x1bb6ce9e89b69b4327aaab964b59777eb8acc95ce25a2ab8a1317fc89e2aae448c38f15edeac39dfd5413069ea969f312cf5f7150c94263950aebc105317e1b05a1fa6e61df32ff9ae5b8b5101dfb0f30fe098ea106e681e0df4a8bf4544f69b7149fdfe31c7ee5b8a1ba8886bfd6fd1baccca932844f86421b9cd855112fdf7a607eaaa189e6d2bb238aa78b89b516d9b61ffd90a739726c74efd94fbb37911a1e2a81ebe0693734fed0a22cbec807a689e65d37f62e07f39348b656cafc4382c41f84aaa555cbed0c995f2935b2c387dbc4aa2c37516cb17a8ac54d9872848a86414d55568bf8f042abcbec6c8fc9e6b8344bea417962cf214a78ba352cf12ff1b7474a113da6f7eea8bd3ca79ee711cb6b6d1f5bf2f1cca63fcd972a5b2f9b680d3df122c3c0fcaa454d61c53d7e1c58b5c5b8ac8246e1b13d66a8b6614ca629669e9b34d8b7829a732636ef28294ff3c8b337eb72a31d462b0a4757e4d61cc7d31731cd761c9315b4815f2d512fd2895897f9cd30cfcb61c7fb9c54e4d348c93a8a0bc92cbfca39308c2e4b6c9dd828b65cf57)
(br 118
(pk 8 32 0x126e542a6ecad0caefaa23d5f887f3268ac093bb490d8b0f08a22187aaa2f90ea603f1972c3d72facf166bbe7dfb432db55451458b8e32e6f632c784ccaa6545aaa31a98a26e89e8f0988734d7396983daaa9b49ee172a69aa29baabb7b967d5efdf0ac74354fc234328512b0f68f6130e7bb6d6e152e47627691ebdf38dfae529b3ea17c85da558485624a26ed1eaf98e990a15929f30bc74bf6dc00e5572612fc59cbeeab90aa89d5554b)
(br 123
(pk 8 25 0xcc49a3749a6ffdb30c3e65dbe50b6dca35ea27b44364a121ed6e16eeee71c4360fdd904468f81c1ff92b7ba569cc2ee730ec7328877f8364382f52b904d9d13ebd426965576c78879baa56dbb45628cd2828951ca52f9052f48855fee85f21b13995c965bbbaf53badb4a6ffdbd0a282fb3ca5bbbca10ad2f42ebe628d6d378f4f294be469bdca188abd25436d3965d7e3d0717be4233751a720fa7ee07a56961b8cb2ebfd85b4ec93256d71936f97ab26e53de2158a20f5fe1185d5325b444f09b9dea8d6d236ac95ddcf0824b4329e3da9af83f0f188b897684c63ce7d17e5f0983c0eae2fde6acf7c15f9ef4687af7d89512cef57cf0f52da6e767b641b82b78f)
(pk 9 29 0x1b7c9dd7fbbf6d83cead722ceef92555fed34fc6a72c3fbd5c7f8df3b9537345f508d609def72b748774b1f8afce2a212ee15aff0bbcb955497e92df6aaaa3533c94f26f537323da49e3a32e6d38d20b6becc3b6e123d735dbc4266dc2ebeab47a35531af1ebfce5867754c655f46aece320afbeac3f4162329ccbe2be3bd3dcb5542e1fa3553ad3e655c742e1fa142b54ce63ecf7bd8aabdd02d1eec8bf05df84db50c573d27886773e942d743a8d1dd8a5e126a8d3f618ee237939aff6db9e3e20bd45aff20b9e5105dc17cff50434156b95e4234697f1ec3b6e6eaa5a4f4267247e8a8c4f0da51bc65e69761bbfc519ca19d4854b162afab9efe126fa91f6217e683c862f95c498b0b65ea3567c11b334437310d88878496db0e7dfd3f6ee13d1adbc324c739a5fab1ca5137448651c2b498b5495ae231a4e576beab61bdf25379ea4313cf53931db2fb0953d307d7e258d19b051a4d4164606a34be2fbab112cc782fa69dfe7304649e39cdae7520d690b7f97fafd5c4355a58f1cc2ed535669290c0776ce5a5a28ff91a6be05ad778928bf06b4260f1ce68e63437a087c733f73e8bed1256ba0b651a07312cdca1bd3b))))
(br 134
(pk 9 27 0xcef29fb558cd0f9ddaf6a1ca19d8d5a4c565e2da131bd9eda78436689664cb5cf1761ecf691bd26be4df53cc62945dbb92ad587a10256594fb2cd78bb62e65dcf95ebb164ee4d8f09435a6486279e5bb0dadb4ad8ede5dd1bdca72d5d86dae674090d9ec95550ad7b2dc3b92c273b30ed9e07cbbcf3f0e4f7f609b7eb323f3d84db4590f3bd9efa1b57a58afcf37c93ef3ed6785ca7bfa4e85c99fe44356c4b2d8db3d9f46a9f1676e431712cab21d8a1b5699fa472b658a9408d8e319194b6b897e2e85664353ebbe729da33e876ef0a6d6f9430e1d4a3cec5729a962a7dca4f9ae1129a46d0a7d12d8a8bf4b60dd6fc8fe51df0edca7d4ebd42325988c63d4f0e5ceda676787a8d244b5f03ab44815e56bb19a1de7c63af8dbbdc55a8cac709e12759c5090e8df904e8eac110de46f18a5becea07091a5bbd563bc3dba3df6761a56b891b13e817315972678fdc5748c6a23501b8a8d4e1d9de631218eceec36b84dceab7aab4e5b70c7483a39330ec373f734dabc425a3aa2189e826204dc90fdda22a8fb684ad50279cd12317d51311e71d555b49e930fdd049a8dfec1d93f5cd21b91b8b9a5284f64b0a3236474976e0b955bdb)
(br 158
(pk 8 22 0x1e35309d9915b2e5a7cfa45d4925c8d407791235e4cb30b54d3e853b2eebc72ce493915347cea3e1bf0bc4ce793b22e16ec8b65cd4728f65d264d5fca314d0b712f276074666fa15a49fb5338f56a11a3de55317d1ef28b1456ac4c738b9d5fca729df1672f16d09c2f0e54cef937993a8b34d8cf35796ed2674fede77825868f694fc86722f849d51fde59f92cddf0966c627b1f6c4ec0fb3977c6d64059c87d8e6273b9776454d493edf55c2badd5eef1bcc40eb1c6a22aa6b27ab5db18abd53cf)
(br 104
(pk 6 16 0xff7b6f39c940e9a069649ede2b3246921af3b11f5cf0a45ffca977b2eeea483effa2c6ae4672cc1dce72557bbe49a8f4fd0a5f25f58236fbb73a6e5f90d432b540edc2e4b)
(br 166
(br 118
(pk 8 24 0x39dae7f85cc76d345f956796ddd03d2d5e6de55a7b655774c392c4baf7fdcb5da467fc565793d9519a7fd8fd9f6869770a0bf6dfa6e4ddd42d98efbb5a9a926dbd5e8ee995e7d8b0abbb6ba7e3b038a85c0e8d5a6f649afc2cd3023a8aad25b6b30ae969b8acf933eaec6a6dcd2bd0d2efa9e4dee9dde5a156e2c52fd87bc0e8468e96e719852beac855b774a79710b36e69d0b6f6f2150d3ef6ef3)
(br 84
(pk 8 30 0x3884b2366c5148ca5f2cc39a4c8f8b0c8360e25a0d1e77b12df4db7634e3e9a75ce2ad72d5a72609a2aef9880e06b96c74d38afa5d9f45b2f97ea15df20f2cc43cd32a25eb90ea28f3d1fb23d0d1e7b70f4712dc93d745fd8edcec24f0b8960b8b70bd5308381ae704c2584e5b19b7f795ba53a09bd5df5a8be0d73c106c1b93b7e04f2fc80dbb3562ecc5b1ff77ad8466acec1347c84ea47e6ec823cc1a7624660aef9cf3845df1b5b8162e2da3dde73b1926f32ef097e9d7fc2f3f3ec6179c1351a469e38dc15d9ce4f2ef6e3785edfa5)
(br 83
(pk 8 22 0x176159361049c953107d99f6ce63a1ba67d2cf6e0746649da9765b8e75b77b0c9976f2b507438b0b96811c9bcc667d48c49adc6f3e81d27b063842b6b668dc86a3e69619329e7d8e93fd12ccbf1b16e01cc6125baf8279c1e874636366bfc17c2cc6cec516f3448c7fe4e3bb73ec1d1be74af5d9a8c3b965bbfef563b9de4e70f2ce2c93119ce24c3ae4a275292cf36982cdd2fbfe366b9ab440735e3d855e5b3b3ec10b628837560af9c6effc26696563b2a21f5fd995613fb2cd0d2eebcfa1d879f6a799e4805f66377fd1f77956ce77b96a0d7b492436ca1dbe81d660ddab4463adc98c395db)
(br 160
(pk 9 25 0x1e216b357bfe43425e5356adb3ba05ab5b58e6d7d93fb03a0090d13f3cce7a5b59b6cb727b02d046c66c267ed2529eb7e5f8272f6f059872dacca97a5487de594c7bea49d447ff6f4db09517d18a1b1d24c1896afaf9fd81993cf2dc1f3381f5b1e8b605e794207820d93c7aa7bcadfc740767e11be2cc9ee7e1513bc2df36dfb03326656b657b396e0081d1de7951c212b7ef29df2a21b678ed6fdf64161ddd57ede6781d65cb6c347d3f0f6b7e071bc665b8ec5fd794fdb11d82d93e85d349327a1af319ec396effa196383c4bb4a9b284f4f72dcaf5fe5be122b4a7ec738ab705e45b0fb6cd28fa3c16c2255b278eacf6b8775ac15bf79ee89e7ff6c076385e3cee9d971c3596816fa18782868d96d6398bfe7a07a52adb63e4c86b0d44798bf265baa2db20add9b4d8ee173163ae2435e41f3d1d8da4624cc6673d61fb59b8a0686ccfff836b60746f0396e0ec91b0fdbe84a93059eebfca130f05851f3d5bf69b3e99ca7c743193dbbb)
(pk 9 31 0x53fb1b65f49fdd190526761da9e63a4f6e31c3a0f9b734ce5f8bef42e6557d97f2479b514fdb2fc2e6dcd5b24dff72e7482868363d5b650537cc6a22d1b187eebcd85d0af6caa63d68c3a5a69b5f481b69b2ce8c648d89dd6786db63569b50ecf51f3398e8abe085c72ffe4f36c367f8c3d5891afc628261dff1874eaa38e47add955b624ea6d714e98aad954bf17fb6f320f2fec0ddc4f9c998a7476dbbb0b725f35ec2ea347c7a76caa6731a3cca6df93fecb9f3638dfaf7f65fd7ad76e15a534d046eaae3db45120bc5e91ebf5a8de170b055e86f9d6996e3b55a485db6198a9bef9324674c9dd11bc27adcf9f92a6cb53993ee891c11233172d1d5a97e3634e756af716c7667db3ba5b3a7926f556d32d52605e4fbc36796c78eda6db2dd2361d28da16ef31b6eec2bb3)))))
(pk 8 25 0x1f2ff357384c4f788f75fe5b879b72ca1a5dda92c09dd9516d6a857392c0b59123318876e4dbd4c075b95568c095ada7254622a72d10cfbdea3fb61ee7be766a0f92cb2332df8a2dc5b625443f6607fba3149b6f428738d87aa59778b8ad131d53bd2b5bc94f89738e78aa30351e077fc6c120f5df51a682c3e3931d718dd9de6f0c47b37da6d4636b946bb0f6147a3ecf79e07bdf03e3fc891d4d64ef0b236d16bb95484cbe4fc3c0f7533c36ad2fb5ddf84c968dd0f7930ef556f23e7a7252bf3e279d54a33cd5aab961efa778de257a6a0ef8c79c94164335c6224df9a79ece7f1188796eb8b96ffaab6704617947c0e5baa66f98d64a9b36965cb33ba9fbbd460f837156a9bee2a959dd47d4daff4f987595b2cf4c0bcf0556c3cf4d7358b))))))
(br 165
(br 118
(pk 7 28 0xcd916befb328ab942e3fdcb374b6ad2dd1d6d134f45efc423c2e3af9886a545f03e117cff01804e5f74474d5f1fe1766d7fc5b3c2b318a661e322db9210d6bd242fdda4b37b70d3e590abc3e616dc4b5d4356a08769b67ed7da6dce926272ffaef85cfae847bb0a48045fbffb734d0d084ff930d5a6210d76ad6ac5d2d57f6d5d530596555)
(br 146
(pk 8 27 0xec0cad36b08ab1d4f044f30b92b7edce1723c290528ae45ed1555b9d84ca75b95550ad1a4ad35f8026be3573c2995b6f4957e69a2c51410ac461fb95dd5db0ceec40669bd23a9db6e615de26f5fe8d20bb8187689b15eef8daaea10b92cdd53b6db2037a3ebc42fa6e522f0c942b30d8cd0b176b0de4010ad4f34e63bc58ff55495873c315718bc58ebd84d5abe28a9ceb46b1f9650bbae76c988a87e1334eacfb045709a9c513ad1aad278c426f19a3bf5f4711c55367942fb3b54e45123a37080d66eaa7cdcb4173af65de38fb5523ed2aaa3159b4543bed14597646ab0366db27207c4c103f34a98d17c9e15aaa56f23b74136d4a6146aadb4faf2d3c30c8dc9891d5cbe2e4684ceb7891c22b755cc4dbb2c34b5b)
(br 134
(pk 7 20 0x6f04da94f349df14fa3ec257c92af0c760937ce5e8130b1e23c8386c215cd338022511f9a6761c5427ed9b2fb16d89612dad982d555b9752e73903704a113dce2a8ddac13557892555db0b9f647d7d88c7362fa38c4029f5b)
(br 112
(pk 7 30 0x1b6d509f7633a3c43be3b47faadff0ba590d1c8068d9e66eaacb72c82c4f64efb4d1d8b4fdf62ce784bc482c44f4900496747991c1f21acdaaf1db61b5a989c99daa559fee757495785c164aa772aaa598dc2fa4cae679d49316792334ef129c4846410617ee99ea7238482cc5e272d30bb6ca93b3e1163645acb3c95e215f28dd773a4ea2de29f90dcacee4b5384617036b)
(pk 9 35 0x14acc5f65fe0fb2346b4d85ff3101f3b6c104679483aa008f4d52627bc668eb469ba2784de22ad34fa283b839adf9d1f58ec282474f99c86a3a62961d6e56ab9cbf21a9335a64b7889e9f15ad01ed853b4e083f3ae539519f5ce6254cc5ce4509e4661c0113cbf01ed92cce7f85f82af3c68c834e7da1a008d51ae720b11fe5fa7d2493b60b54d5572c6e13a8f53c13c5b69735ca67cb8df18bba3d6406f115316a99c1209b6ab988b31eff95b8609b4c3e296395fa7c16e585249c87704835380e6ce807aa955e551846af5ecb3970ae0cd608ba96715a3b67ccba553f5647a3552f13942a6e5485917b4c75f20c973825569b4e9f08b051a92934dcbe11b10c675b4e7e52ebfe415f46a7d0e1057d56359d4dc835a6749846a757eaaa6314b6b14effa8d26d5578c516ecf32fc8733b6f6e3d2b8d53547c6b2bafa8dceda1875f4b189fe54eab348b5550e61935b4bbb708d5e4b4fb9caf5623674ab098a91d3f47c0cef9e7b4e4d611d95c969d9311dbb554dd19d5cbacda1a4d54c547663b6e6033d177df1726a5)))))
(br 177
(br 146
(br 160
(pk 9 27 0x6d3d07bbcf36790e074d23d0a071bc0c0f7ad2451fe656d81e36ae54f0d84b629dd3cf25fbbdae577ac237ef16d569141f9eb5db48aad038346777a9d5adb3712d49a1485735b8f148f3ce5bccdd9468da9ea11fe75254dd9b2287e3b0351aa98c75243007068e29fbc9c5daade035d672dc55731d76d146a28a1d2cd846a84de26693ac8aefd521f81ddeab21b3c2be60fc7f91b1d5590dcab8a1477f880eab06f2c130cb5db58710ab147f83daead5754c120d6d034b4e5e18eeaa6509bf766eb5c8fef693d1bab784da0756aade25c41d1d3d370687e12a9a1c4de5953439b7562bb5ddfa9d536966ceec65b1fe2d8ff3e089b96e42d4decb681acf4d3bad95701fe6f68d2780d10a3ba9796123b867dab91443ad01dcc075f8e6a104f433d51b5d5a77034ae735b83f2dc6c5bcf2b669cb7bd946d44820f66c4f25ac378d543d0717)
(br 188
(pk 1 0 0x39)
(br 182
(pk 4 11 0x1b272d767b07a2d11cdaa682c34d)
(br 140
(pk 6 25 0x3c58a8dea8e14a8243e3c5ec5b6e45dc4f13890ae41e6ddec85c70a81bf318f16455984de5ad91efcf96ae9b80f3437f954c38a51d74dcaaa96e8d)
(br 112
(pk 8 31 0x19550a0641b6148fcb1bdb67167a4dae0db2926e438edc652b8e6d77e65e734cc72e2148e82698d88f919ce3a5fa6525ad731ca93beb716e826323b689fcb545ceefcda44cadbc72c5cbb5c54e7bbe23ad35451690eca4a4efb2e93682d9930aedc03595970a7e7b564fe6c38c3be62dd0a67dda193d6dbbf2ee4ccad208ca7fcdaf8edb9af972efa5a43cd32ee7d362ef9e1d1f7786daa227a5baa3267fabb943f5557b2ca6e8d)
(pk 9 33 0x11ddc1befd4e61ad7d84c2552c355b698d34ab47a9c3bc7e58ff31e144f3bcdfa4c071f31dbe03f265eb496cd2ad9c72f1c1a794529d2935dcc4c6d22a18f1da6c7f91d229e20d31c1f9637e318998fa406eb9343c63fb3ed89f655e8f7c1c0d3d790323ec7b642872e6ab5578efb65c94c67712834d113063d31ed9a67f80d93153174f04db631bd518ff49f382b264578b9d8e032caf963745db2e06abe59b2c3f7516d3612d301a9e779fe1ffb71d6b89f92777f37381c2379277d959a8cbb0e72f1ceeaf6208aded1f9a06dbc29f9709b63fcd16ca197eea39e1cab79604e2cf41df37b6935dfaac6f396d6e8ee832283ce5b4eea880f4c9dfbb6b8a9ef8e4d3fceed18c726db69b5b812d2f576cf55e157026ae3b18e31bd2c8f7c8329ecab0b4aba331f4c29b3372ae4d1a2dc26f19ac31361769b5568dee8f59c3a7abaaf08f124644d5d0caf6e746a6eb3387619651c1369e7987caaa856ed9b5328d53035576dcc4d5c595e9bba2785512b6dc870ed871c0d2298b9ce5a6db63fcf5a5caaa99457471cb2de69c82d5ec4adf62ae5554cadb098b3493616b5974dc951a3da991))))))
(br 134
(pk 8 24 0xe4b3347faa5a5666193730790e1bd6cf12dabc1f0da58c3b4896b6651559b112cc5251c9492359f04f0969aaa9a2a9f6deed6a863167b1bc13765ba6abc31bb35254fc283975d2a93296c358109967e40fcf5590d34245d8d95258a874df3c0fcf6f251d5843ad8906eaa0db6f852d6690d2ce53ac91582312deab5c1ba3e1589e30e86408b8b6430ae6b452ccfa99aace6ca05646a730ecb724cf75249d47311830e7492cc53f7619d3c2b39a681e863568a380de812974e5aa5db)
(br 158
(br 106
(pk 6 17 0x76d2bb469cab4af591666b0c0d1f34bcda95e935a95fbcaf5ab195f164d1d8976af5b2962b9feb3315da2d1f39156dc1364efaaa8a663cf0568383aa8d53526af67c9)
(br 202
(pk 8 27 0xf9dad58471d199872dc8d937d98d5345bba7a3949b0d52c2e730e118de4735a498f9401f7b0ab84a8c8a6b54cc68d2dd5fae54b24cec075aa3f9eaa8af0a2b5f60dca05aab77c24924b6b01b0e04d5d4ccfd32f70a69bba3bd591ee7855199c762ddea4cc6af7632e1f08c871cb191d86b501a4d5c72cef249cf15d2f48c6bb1dd977d9ac634bb53ec0e142a164ed4c63258edce0de930f2603d36201f7a0b4b6ab4c8e8365c0f9d86cb730d5b3d16aaa15e6613d558eccb87ccebbe2155cb706098b3bf3cf3dbc030b1ac7769e108c63928f8b34b11da8c62ce458db3d642cc2ad48eaa896590b43)
(pk 8 25 0x77dd98d9e331ad64869242b1699c8d5b7049886cae0773b3c6aee35c59776a4fce93a31092b8e2073dc978476118de8f8d572c605886cffb40a6a2e3f5c5724d886d16cfd21d97bbb7a6bc23b219c98d0a065dd3d656b56ab7eba119e675905e5c7a3b5733ee21b1aa2d6fde618816e526ec78fd915ac6b4b21c63bf55ee7e532e1ab3cc41f69aaa1354cdbc9bb24c791e4edaa2d530b04ab825e902962a73426e769b4a4a39768d27e2d9ec618b96ecf42307c4f4784cbb9a920bd6f2ec2516d272635a8b39ee7f2698d50a57378165722dc53cc6a38fdb3dceaa83fb79760b42b2eb7063923a2d5ecf07d24864cb83d303f53642efd7422c90c0ea235c74cf4b5546a1b12d5cff)))
(br 166
(br 106
(pk 8 23 0xf35f066a58af79eed724f49767667a52a20f0dc7cef77c981d07c0172d5ee7d238a3f4e6943934d449bede6a71573b381e15e96f313db729ea7f103ec5153c99e632695243b5ec1e87cb8a7d21d87dbf0eca7b498d6baa03ed4ffb28335ce5ff157947d664aa75a8761ebf2bc72c60992b6ef21bb53c69c06b39de1e03d22af4b5268d74934ef958e9e0d4e8f8ecf403bfefb5c41d1d92d1d0f8bf5b9112cdba51b282247ff932dc4f62525b5c5566671dbcd87167ab24c44ac3237d531ca9ff0f41438bf2dc7f8d91f07b9649dabcabcf11fb877e72a6ab90dd44ef06b629fd3cb76792cb67a228eacccaa14f95577df3a89899c1ed54ef9291d4b32e4f6546bcca35930d497cb2bd4f24c6c6bafc541e670aa4532a1c1b062b)
(br 118
(pk 7 24 0x31c77e3a2d3f646ad5ef6895a490ed342c9fd91412d3f134da92b9c4b6624ecd7e59b12d4ef1abc4aae24ad32cd885bfddbf3df57c32095d96e3be0792b63a2de9b7578ff4711cbb6ddd3c169e848d5a643ad79617e5bb4cdd5597bb5b30b0f9893105c98ac934b)
(br 178
(br 74
(pk 8 27 0x28c23799de8a4b52b2a89583e43bd0347607309c4919bbe9a2569e793fd5269948a6a63a84a3b7e3be7c2c7a5ec2da4a122adfb546bae7fc4b41acfb312b4d0caef9a78e9f21c0fbc39de26636d55adf9df4424d53567cee0f038ec6c30eb69f9746fc9684c871eb38958b61f478e27b8b7a4f0e5b8486c3ff3c7b712d6df824edaa9605be65407690d5a674f22e7a143be53c08f4cd1d849dec67aaba7)
(br 110
(pk 6 17 0x4befdd1deea14e5ddacc6ae8425ae3398721c2c48e8c543d6503aeddd3193eadeab6b90b8e5ec4d38456e8780fbfecec70947c65c2c0e96c6f655d96faa6ab443607b5)
(pk 9 26 0xad06068def99941f05832b59c0cb8af33dc062847a0de60b5b874f07ff00d85aeaf8dc1c52b6bc6e037b883b5396035e65098c7ab70382cec074b77daf6ab6b83c979e5a8c3f14cab636f174838b0bcbdbd1d6966c79b1fe630e4b50e12d73690eca67da8ca79aadae065a5f75abbe397b799c2c215f67130fb7d3af7dd142eead430e165788707fbad569b8b34dbc46258901b18d461f2e2862db896bf632abd6c8ee956e5a1187428dbd467a657f6adead09154ac27967cef652bb532ed08e2f2ddec23565ce2dc796af69b3686577c872bfe63fc066b48a5dfd3b783e3db516eafd0b6baf73e474715180e7c248ad72d41ee2b498e0d4ed77a36f5b671e83bfe63e78d458a0d9e7ba672cf5714fac5091edab5d46ff8ff1a87c63994872da5cd194b661c2c4b2460b01e397bcb1a84dadc439d88716fcbbbe2b5565d3be7c1eee835bf2dcd33b1a8adf0a1263b3b36ff816d24bcf33d6b77ef63637425378731c26120da60646a04506a784acc96cdf2c6c53f5463a2d787a7e3a95b5cba3fc248a0d4ebbe1464765b5bf6aed0dd9c50d9e95)))
(br 86
(pk 7 17 0xdbcb1fe49c9058b61d8a3d55b935393ab5072d73cb724c1696799e20c930317e936b858a83d0a07e9de8a3e5a9d7b30edba498abf50aa9ee956df45a3cce7b1d026d6d7143261cd5a35df3131dd8eec7551498a9ac0bbb31b544b8524d7e61da62bb3)
(br 66
(pk 8 28 0x29d94a8bf6b893cc8e15c233bd2d8ecd906c713a558e935b8133b3e6ab17fc0d35c4ca75d80b48c25957962ac2cbf6b98b6e7aa7b32cc1be205ed29cb658b6a3d06933ba2b29eafe708e1603ff8dfa7cc58e43a28fb150b30ebd9aa7981d69b0984613cb7cd8e9f29eafd32d5269d691d9ebbaa72cf969f0f18ce582c6737ee72d4c6c3ffb34f816afbb39e9d29517da5805a502f0d56a8816bf17ec407cf66c745a4e96e93096a83da428cb692da61d83a6301da8966679893335ffd8163be4fee6dc4b377bc9f6a8bfe7fc4c61f9c8ad324d28ec05d9bfe4f02f96716e3aa2d754b71bfd3c93d12ceec27bd02d76e70613ad75c63b665f8df4e4982e7c6aa46dbb704d2cff36f01abf35)
(br 222
(pk 4 7 0x475b72dd7b6ad9aa2d3)
(br 160
(pk 7 24 0x7cd6c5442eb4cf1d8cc7fede63253102d7e05e46e58f9bb85cfbbabdb2333a14f71c5a4763316d6e0e9e9bb230eab0b3c6b2d2af2aa9d7b0ac5aecfccaf0764c665be78635fab8890e3cb638c50ff6f2c26dd365383)
(pk 9 28 0x28da5c65f34e914669a057482f3ed477af1c43c42d39777fc3ccf4a7b96c8f16ed75477078efa3e5ae110c9e79e773b03d6b6fcf44a6bffc9f519ed383d8c331e74e0b03abc1e5b92b091a74a3771dd3bbd8487da2c5ff96a950a07afcefd912b16ce254db68564385b4c8fb542bd13bca9de1517748fde179eab73b6e5fb569c0692d07b9deadfd99a66219f3a7c4848d14164285bf05ed088a7fab7b9c266b06da1205eba9f6e639aebc1fe23b4a77b099ac181d00eadfaa48f4d86348d4ecf930c7f6158ded309b892605b44c67b3ada0589ea89e9aa24c647452482f6f66698c68b48cfbd53556f8a2469f612dc0ea73d5bf45bcb3c45f7419ddf4f066ecd918e67d7d39a76a5bfdab45beaa3a354280ebf29cff31d0ebbe068bfff93f5ef9cb31fe5fa53fe7de98ab10ff9f0279563b9e9c7295ff58a453d3fea74f9c9e87edc69a38d55e779a7eed5b42c35079296edf8160ff8557b960b0912b48db442946942d079e9d3d0cb2b558958de7fd8db4d513666de6a03fa78d53d07fc28356f05b8a3ff840d9eda135db926475473aaf429eadf80d23638173e2b79176e474d69eee37))))))))
(pk 8 36 0x72eead789ae354dcf425ca070d41bff02a70f604868e3931debc40c8e633943c86942ec1dff819a2b0492ad1fe12dac32fd7b6bb1cd6fb5c4536235d4a7acdcaa6b15b21df5189ee7153a78569a7dc0c585c037747bcad46f4a32a9bf133dac98749185e2e8caa4c3f635ef8b1537cb77efb29e09b3ce5d6ba40b59f5632dbf1dda553499314fe27bbbf54d259ca75b32e5baa95549bb03e9a5bbd21a16088b60b3cff544ba2797e154e42c05d9b101f6213b7102f76cd14b)))))
(br 183
(br 146
(pk 6 14 0x54a5750900d2a58968e25911536fc8eec639c59ae4acf8f104da944f0ba5ad99e2b20cd)
(br 134
(pk 8 29 0x4d33f69661b2dc09873fe04d9eec0cdb26bd96eaf4b04bffae09f885dfda5b68799e4096c86c4e52b9c7259750299f4c425760084c7f96c5943166ae4896732ce4eaa12dd9ad353a40b99a8869a8f025b2eb6aeda2f1091534bde076781aaa5bbc826cfae739205569b24d2ea2a4723754dcc124be5895b4b7153516c54674b6d13d0f6cf22a7f643733e338c556c354a5897a55a251b12d753e902e461eaa6d40a84a912399f103a648a161cd04a38ac1)
(pk 9 27 0x756a96486b1424f535ca2ad69b96e7aad7cd260f90d087663fe48e516cba490ecfdb3e966d9a988573a62350d89559a3bdb4d68f4fcb74d9d458c3a6e12d73c233641ba13e93eda6b4993fb01b6d9ee54e90e93357326becfaf13aeb924ce8f2ea14b6c755988785c5580f4d9abd6a6147c12d91ae53cc1671c8ce4772b996d64833443aa80c9b53db1e28fae49338785e04e55dad4c45546707b5ba76b9a418250cda4ac128e21ed44362810ac794e2ce9927197a2d9ff8b33f2c10575ca94523ddce8048391454a1409ae0e0ce8cf837641b88564700555f12bccee42e166d90255f6d713c8886cf54db48e414fc09d4fb0f004cf670c704ff5543398e0b49ee0082d55724f99ceaaf0b82de475620f593e61b21d999e07cfb5b6c4f4a091b6ce1cc1f4b3c2ed77fd882c1e6b414b)))
(br 146
(pk 8 35 0x128ab6781a3569b65c45296e11e76b8ff7d9421731caa68f1cbbecb708aedf33dddedb4771c54ab6761daae5ed05b5550969914a134e1156dc2f666d4731e3bc48e158a25b8d585348a2fdd91b5db6b37d99ddead693d36accab95550373b994682b241258d1d482fb114dd39b9b2c4856110e2143cce95b2b373b2ef9a6857cb2845467e5529ea5325a1250b6ecde98563ad7369fe1769b0fdcaaaa357b2c91cc56c72d85b6875de065b4d69228a90a67d36159a79d5cea3fda6aab951abf04703bb4d6c91d07691e8cd0aa9b7ef7c77cb8d7c3dd36f79b2cee76db9a18756353)
(br 134
(pk 8 30 0x1de814eabda64a7abb1db0de2e76d4fb5dcae58f5025983eb4754a07e7b9cd53ae38974475e5206ac8155a5b04d96b8552506ee70369acc015b1f30f6bbc5a6155516d72b1db725fb3ee9c6dbaa7df6b2142ad824af12db6e4b5b566e754df6d601ba9b75b121dc6f8eb1d4eb56d36e04b6e5b5d0a6b7d8b82e5b9a2cd42596d8b636c76b81b10db8785cdbf292c0902b2dab31640ec33d69db1a9a36aeeb1cc47606860db641ec29d7cd9e0a67d5daa200bc45b33c173a698b69b74310c4b451c54066203fb2ccedce53bd1de699e93d27d98da95a49abdb73)
(br 158
(pk 9 27 0x1de126d6a877a73bb31bc876b80f6a45166f5740c33c98102db40d0c4581ad4f72bd9e124e793556e721b4db4955461a93fd16de51536e787b3b9164ab84cfaa85566ce612d59d551aea8baa7143875cb533a2fba18c86fbd13b1ec76636d4281d77526e29e9846bca7b8f41c8b1197936faf01ddc8df3cda356786aeea9699ed38f4935553b3da73a45b54ef46729f74eab67b3edcd72d40e31e533d993af48ae858ecf1cb9d0329ee55a9b5ac169ae858f4ed302cd4b71bbb2aa559de860d26576d32eaa98e9cf59fb610caea3738ab4daa9333b5eec1f3cc7fabc43b59f348ab9ab3739a76b4c9ffb8b1d9b4c79e61af0c3b62cc68173a7c77ae67bcd194e3ba1d9c861dfed359e67626d4598b947f83737d3486636781a7c6c0312afdb59)
(br 166
(br 106
(pk 7 25 0x3617bfcbf779ee8742b4d31942d11516f544aef670ee298ced521c8ad16977077267733d381de4daf20a87b398694b76949094c69f9157f9dc0ea4dded3b715354136d3b46bc3b7a0a6f49e913e6678298d45c2b16c479da20acbfa7545042254ff0361e0c07953dc8ef108927a769eb5c364a3dd10bf2b4e0617b5)
(pk 9 24 0x77b7017b54f058ef6f4e5df38c667bbe883bcf79863edd237a369e7b75d24cd7c74345d078329cf35094fa6c26b9c5bb9a16d75354ed73452b8a8b5a819dd87543d2d81e0cced522ddcf8067987b5cd13bd77b761abd2856c25dcf8ff6982c0f9a4d59aecf40c174e1f3683dd0b5c9312858d5e26342a6edcfa5fa7d8e362ee4daad21597e9f3ccfaaf156a7d3da193e9e857f60b4d24c3d8e1231a97ecdb1da76fa6c4fa563b9ea6cb30663e9c90696727f2331d394fa7f62fdc67b3323f2e72cd745b2ebd2cf09518fa5aa7701eadee74aa51ae9a5e9a708ba4a354d25a178b4c19d0e6c633e60d8f918b63d4ace698931f5c63bedcef9b369de59e66751bc5b45dd56b8d5f4c76931d3eb33a8a2fb690f6b8d5b44e915cb1bb8e1e634a3397566cd8d74ed478aa5293ed79361db1b684a6d3c116b2635e7926f4b6477966460c14c5c2dc6b8a24a935fa2a255f7ec96bba2e3de5bc745b8927f77265ecc27a920a77643927f65fabf6e77e883330eb818ec0efbb3799779b26995748a8fcd1d3fcb73eecc2b2bd0e1702f661590e0f85927a65de6cbfdbc10ff6c72fc96b3c86c982c022bdac767ba3abd96e853e9a91))
(pk 8 30 0x197685fb03b64c6e2836f16e7bb5ab4912c9b7470ac07c32366b1df6677965321a7d4fa186ca172c488c91d3553728181da50ea8ca143b65761427dd212b30ad53310aaa333b65768b85688020d80efcfc103aeca125a7d31067a035d0aa676ca4d171d5448267352376e45d54e58d551090aa50abdb75999d26a9e9905b792178119c24aab9648b57aba25c28b751767aa925a3581db204920c1e31e8a9cd14aff9cbe745b1dac8d5995)))))))))
(br 192
(br 146
(br 159
(br 158
(pk 7 25 0x1347b5c9df3dc2b5bf29e572e2650a34df789057db755e117f651f33854be8b55a1448eb5373985c95ec21354dce9947cc38ef477479cbf0e8a6762a6cfa47787c86d96b4a3ea99110708a9446f2adde1df3cfa850d96ec772c6fc968debb791db954dcfb43790b85cfea1a41d568dfb6fd1bd7682caa227da1b1)
(br 166
(br 94
(pk 7 19 0xec0ee3dde8bcb8b9e88985866cb5b488468f9fde3c22f4779ab709e5f068441c9a8fcd2aef568467bb088abef13a929ca0e788a268bfa7ec97b3edd80e27aef1cf28267bb99c868516ef744ef5590c17152fe10a9ddaa38bdf5c50a11a3e439a4dc727f4611d26965cec432693d6c2ac2bb6c8382e654103bda9b)
(pk 9 22 0x8f16cef76a79875362d94ffee31d6fe6459ce88b7b23b96cbfccbc13742b2fb291ff7cbfd0ce4ec7a7adbdc3b36468e5cec6f21a3e7b8bd4f0723fde41670af90ec37ade90eab66b8378a6827171d6c75418f2fb2be6716ec50d680ef79caf6d103ecef4d25b9ee332845e073e65443bb7797f8bfdd3c2b17a9f971ee3e112937697c88f43de59ef8e8b47a95bfb8bd1d03a3e36618ecb62e5b8bc0efef1e15bbd1631194a8c6ad8e8215ab709f4519555b64a34b9e2dd7bd3606d6dc9629df5a159f6ec1e1533d6c5e7d56b234598cd0b7c54d2dda2071799cfa20f14c79b9e0f1191bbecfa4a445b9f65e0db381c76f99f5a6d7b11046245bddbd930e2069f47b8ea37932a9371e3dde413961b3d9f58e7acaf097b63d583bcbfd997d2219b2476a6c2f8e0df4229e968119c7ec55a6d6c5e229aec3c5791986b7f81cbff49536d2c31df3688d1f68adc875462f690a89f85e4ced17b850b544fe586da22a9a7d1781e2c08deae5adc0e3b693d4d21aecc51f459185))
(br 176
(pk 9 30 0xfb16d56b67a1d96d7e4abb249cd16ca22dd98e2da08c969ef397fa085b93074bf25d24c9dcbf03a2b84d922a697c5c5b1efe15f978de04f3346b4494b67dc5107d7b690640766910db26bff0a7ea96199c125444d916e2c713dc3da7e8d33acd7e28b49efcd689c53b72d1863cd43d61d94320987462f79598cd3267b8b1beb2d047aded2f978de7b8f7d921ad23b17de8ee7a1b08c6f3dc1c37e8631cee6b0c9ada7be5e3336c5b6f222d956d3b20d356342a5d52d03f3a9eca2d8e29a8dbb3685f1e2228b0c23f667613d38b668d21e6c01da4935f9beef144df9efaf8f70c8a30f1a1b26951178c9a597a33659c6f14f14f9a37b360756c22ed3884b66f39f76647d0de5941fa6c2dd1acc2f82f28bcaa14f2fc3519a3ac78f14fc229ef59514c53d0d2183c3582f2b333936ed956df91a8b2d9a6ecccaafb17a19cb446fda9e378455fb1cb2626d5643cda09b45bcaa2f73b6f3614c7218483c0645089e2f4325bfc3b442363fd99ecc74363ab7e5ff76378273647436ab2d85e080ca3c14da21b1bd76c730e6751d9976820aadc74cb3730a08b7e5351f69208785b1190da4ec5b9badf99ffb976b23f)
(pk 9 26 0x542ad71e8977cd04878b7ce073d3f64a909a3e0f24d9577ed3c535c442b478cde5df84a4dab423aa076c90ebbf03b652d0b4858dc2a8d54426865ce9bd4cef3755349b56e104de496a3e0b51e0f46e9407c7daa76155f19426119a8a66fab50ce8816b38af1a12a337bea90391586d23d54915877fa37715531177ec23b6cb907a24b7f7fad81dde8fb490ace366905c6c09d9699a1316f32e716f9b1b5b07b0ec6fd45b6703d28855bc78a798e3f5bf67b650383f00647eb7355539d2bd55333b37b723c970d842dafa8bf56fd9e6fb49d41b81c2332b0d843b39096c994c74783773cd0386de2c37ab37b78e8cf9bc58b6854307e63adb375e4dda5de434d61178aaadd1d28429e751b6539df3d277c998e5b83aaf5b7a2d8ca729a17dbe5c1b336246931b0cb4370a2d19779b314c5bdda3eb646e0ecf2150d5357b0ac85db38decdb96d10d29363d321373bd5568b1844d52453233b1dc77ea4cba83694efc26e3a5559b2b964b5555483c86675f076ea17db843855559b7a9cf1609baa4fa13d6ad6f8a21872bf34b719df47c0eaf3dcdf618efde67b3bc9e88b3f337162c97e8c1))))
(br 165
(br 158
(pk 5 14 0xdbd1146a191bd7f8a23dc2a367d68565588b0989855f0ccfa7)
(br 166
(pk 8 21 0x37ac54d3b3dcdf178560615c2c353bc9b4de617a6ac7083a25e2c50aac39eab496cd21532a1268d989f6557c7f82335844f559973baf2ac459c9d856d937426f2ad1bd87345ea73da32ad629eb39867d827c961ca10573346628512746d5144cb8e728236a69db081b0daaeff8a2ffa3cd924e5059c639eb0e8c2b1b067d9e284d344d6572d8613c75686cf57c9ac358a11a0b365b8257ebc3ed97a33b3d179b56ec3793238e876ce1ee375b)
(br 118
(pk 7 18 0x61ab613daaabc76770d6694eda53bd66d3f1dd2b0235b65d7ce4c45bd68fabf0abc211a3e771d9e989f4af5fc929db4513d172bcbe1361a3f37ec2a5e2f97e9aad24e8aac5ee726f9e36c9568bd5615aaa2e4749e4742e2afb7d21b262aae583ff65b17c6e85)
(br 210
(pk 7 20 0x3231df6b364aa73d151796e850ca2567a3fc9be5e4a156fc3f57ad9565fa2cf4ca621f8bd0a6a03832bf08ca509373e9ba74f77e134685655a2db8d4f6abaaa703bcb3c767a12d903ad956e4b659546b375684db768a145e1fa6af8b613539a2f476cf0edf586930fd0ace1fe3acc4eacacd8576914629abe36e6c4c5e855543f17)
(pk 9 35 0xc8c673d2af7c23145b2e2a7e4509a6b0c36b6d1038b60c27b440ef3976516ebcaf19c9a2857f91b29d8930ae8eb45b313c85653cdf2cd199c7e05b5f9ba3b9277f35ce498ef68f7964596c5519dcb40d958714f243643576d103579e9baad16e37cd8b6673ab440e068b153ed580e87e15ab4b729f9e338a37a8b3b9f7229c742e4aa72cd94f569db3f6e24adab576f2afc2519783283923dc2a71a2cb264967678bc3f354282c5a350ada2c6a11b8adbb440e2d81b1d352811ad8bc0e6eed0b795d39370cc3af19ba9646caa66f960dcdf06dba9a456181d5e06ee24d6dc5496d6530fda20761b2e651daad9ca31a9dccf9e2159cb78608ea79616e8ed5a1540e3ae7819d6e59e8a10d8bdf2df30bab5d0b1d16c3b141fe7b0b460b6e0dac566ca71f978b6bd928d085cc3b6586cbb1ccdd6c2855562b2feaa06cb63dad036f4ca130979efc7750b699d9e0d9d8f7445b8b65d5e569aa68a2c360c7a779b3387f0a19f470c113f5b08e9c6ecd20e1873eca3e9ab6bb0399d859546ac36df8a2a46a6877260626418fc9b37338954ab3c65c21cb56e9c4ab5ed16dd5b24bf5f)))))
(br 175
(pk 7 29 0x180d6e87278e0b5b78ad36287a131e3733f7e8870a6cfd8ff24d898a1d725a2deb437aedc51fe331b3c45b9b5af8e47d046fda5cbcfe2b4d8ff25a43568b71b5b018920ef6154b63b12ae3b5cc7218df1b857db930d9e6542950be8f8d5af9e695baf1eb5da4c75f72c889eae1587ea998a64eb)
(br 171
(pk 9 30 0x5b12a88127a06becb8ed2744c22a8e9f8e688ee8c8217d209ec4371db42b7e798bda6d6d1d1aaf6519db2a8d9f7ae7886d9c6381bb7ceebeaf0d48846476a36d7f72d8df16e8c6c77d22875c3b453154da6950b38272e344a13b890aac23b692f6cecba5a715a2dbcdf0aaeaab6e66cdb8266e1b2ddce0fb1e0b4d80fcd8a275fd8de73a35a2fa5eea45b495775146af34ad9ea15e4c75f31d9dae2dc5bbbbc8890cbe2f1217b1ea207c2f3e6f6f67dd36aee7554a90a7abfcaa9a4decb8b7850ac5b8e23bbb0de0e0c7bf6758c75628956e2e118532159ec530df788d6fd39d3d372caf6f99176ef1199ee3896e29e364b4a137df6bfddfb47a5437cefda3b0322b0d54beab65601d770ac51612be9cf32ebb671b77787b6356b1cb73dd56d70ed9c5ff2d21a4a2eeab2fe1027ecb71bcc6f6bc04f78fa8d2aabc28ddb21b69538ee4c03f25b763acd1d6b957397d4e57896d2b6142ad146d591036f45153abc45a4ce53957798c7686e61dccee58a2ab17b45330425527d678ecdbe1619422ada597d90c7e3ed05d6a65590cbf08fda1921a21b1cc704853ab9ecc3fe496c943f61b1)
(br 182
(pk 6 27 0x15b3218ec392d0aa0dbbf130a0df8bee3c56947c36e5a8c89b2d8ed8777e67653bf65ebc37e555dce130ba357d550fd5313c2b)
(br 112
(pk 9 39 0xea2a13921e2ca7992de283883505324b47f914389146ffedb2caefdbf46fc9684d5ed360f48cb548ad714f67fb6447dbea15bab55c931ed550a361c7e64c80d0d96eae0f69b4a15221eabb088895f1cb259250cdc31c1906f36075764355ebfc5156af63bc17dba8fcbbb885607aa7a4daead570495539d5371feaa87ebe5e72c00d936ba84369925aae2a0d89114dc66c7faba6f25555f0f4eabe5e146bf247eb8c6e167527a777517edc122ff14459b1b59495df9ee676b9ba12ef66dcb578bd9731b4ab48aae4de099bdb8776d4c9be3b5f2845e15b0e9d7f82ae2c91fe784dd521b6c9beeb2576cd856c38d095465e5b6eaf6d46a0baf38ae2842f253a83436626d950a0a63aafda6d1a1fb10136d47ab8a7e186df3253173a9d1abe12af110fdb7555042bab096bd42aaa2f8fcd30eb6e2cd7c3f43a251a50aac5e22158b89e7d)
(pk 9 35 0xd23ad3b0d1ed711023779e9dfd581afb5191369fb5d4ee5c794f3eddd1f1941bc99f16559bc6ebd2f147567f9262ac7ad2b54e65e4f49a43a7d5e7d78072f0bf08ff0312b6395ef5a489cb558dab8ca416168a379212131554b6988e28aab5b64fd9a55aa754a64268f0be79325eab7515c0fd2760de5e6dc7413747b5a2be938aa10de03131b9a213d3617b151956753b01bab8d8ab6e8d0fd377385e14d24b535f16e6ca655a8fd8af277e13be1d16ea7824c2bea9d580e51309d6c76b86d1f047dab57ceef13eaa6342b518be4c9122b0e92149356c48fab5a2ef5704bd1bc852b91ba525f669a9aff24d38275617fec4932c4195a7d32f250ca0989ef38edcc01ebb1d5a620f77eda35f8aef0e9fdfe880eb48565679bbcbbb7e36da3da3571cf9c50d5450d4ce7d28d6dc1ef3b9bbd5aa9995b649c549a7150bb3d7c146555c957dce0746aa61747c4f693daf3e9a5d58c065f095f8329074bd67947561acdd1a1754d7c0efb49ba28aed557197358a0755aff2ae9dce159e3463783c657a750fc764b2475b1156ae24bf67)))))))
(br 134
(br 178
(pk 9 34 0x2db3c6d7661d3ec20fa75f6620e45177ebfee2e7d2cf7d9a90ccf33ad4c4763516284b3d370f2d94f51b2ce2e123840fda85d616f3d46ad5f1ce87a22d8b66584d0a5d61a64f5ae4747c764a350f1b03d573ef30b7629ebbd0ef94d398b673ea2f04ab69a6e9ad9ed24ba132a32472fa8556073a9cdea3bc0adbc956c5462f4d428e7720e8eeea6b239cdea53d1f196246a364d9f0d50e25af68a75c53ac6232c6c65a54d7a9d4eb789ce3c4786ddecb4fe18479dc6b4abd9c4eb2d3495536bb6e473a9dc6ad29fb531ce286acb39b154d5e776dcb78754352c55aa7fea646f5de434d3d51ceb0d7c4721e2b45eea11bc41b925091c2fa95591ae6434d5f05fad753af5c722dfab11c9883d289d65669e0ddc572118a247255aa698aa533a439b641ebf3e0c32ba3f533a140d9196cc8d1c6aef696b97c5091d8ee755ab5d661c86757883d3e07a5a7)
(pk 8 26 0x102319a012cb43621b5c5b757aca6e060939924382ca1c0a48c7d5b74a3bde4beb53556c51430ec95ca49e86d9e758187902f5549baad639f5b7079de4c8e0375348ecf5ca05853a9f8b39f250a5d997f667d58b3e4247273d9f65e1da05ae6b3d239d448eabb06492dbe90f66598d3c4eb08ecf59e3d81793eff76640b591deac46bdbb3d8b23635033abcc23c2bcf3d811d8c4b62dc9658951cc2ea06cf63521cfa030fabdea2e33ecc5906b88bc8ad733d283efb21ea6599c848ec0de5f62f1a83f4e0bd4e86590321c3632c492cf877ab61310e6ecc3de1184dea0c07eb11dcf8f1574ef591ccf8f6ab398676313d69f7265bede43f7611a90e7d165dd5fa46253e99301bd73))
(br 158
(br 178
(br 139
(pk 6 17 0xbb0686aa8f796e46a1dc6a8db47253c230965321d475639cf36b191d5a392bc3bf9e0667b1ab4af0f94f92a999fea8f)
(pk 9 38 0x1aa2f498bbf2b8486302f146b7c6fc8e3b0640ea80e747a8706f3d7907c4b4a4d69cb40b1b69552bb6b4546e7b30d50a5759a8d163798b6a76ecd2e746a6e63277d0a29f16b32ab3a62576d4f8464872550f6a3773546a8df0a7a7610d173e8f65c9f6307c9fd23508d76cbbd6d968ee2de435e3237a7447c28d83e1c7493b1f23a4871aaf2c05ad754b65aa069d5a2ad32e96a9e31d8a9f4dd6e2b88f162bbd0907c6a43839c528635e2087021556f81dea3a37aee2e14858d27e6e939541af88f592cd5cc5962f91a368b313ccf5e54638997de03490efb14a7a7c0d0642c6a8dc99756205dfa34251e13646d72f98bc419a51dd647aae4cb31ceba495cf337cf5a59c0623b26aa9d665a491e2cab6203573bd0eb316748a7bd3bc06ae1be0dca7526bb69339964cac9c5da759168e2378ac6144346a494f4f9e645c28868ef131dbe123450ace78c4e339e5b8ed461df0b66c246fae47d54579f0907ccfaa3553edbeb95d4f3d8a6095480f3c86ab796dc5177ef16b9d7530c79ec24cd5a3d0a773390da4f46b5e3a795a58af5530647f5))
(br 202
(pk 8 23 0x3d7a4235616e73ac0ac1d5456afc291e870bf0ae76b95c5368f9ea8d25a5538b312a6ef65976318571444cb1569fb07d0b0fa6e159e9bafb21ddeaaa3d5b4e3d6ab0b1d99c0c9d665bcc56b9cdf22ab47c884659190e8e93d8bff6aa83ed751b49e984dabfd568b0708bccf48ec3ef2acecc4366793045537787d1f0d8e64ceb45aaae727614c75467d192328436ef0f6816b95506cd9e9555f6932c7f9e62fd4d8ccf0897c6f1cfacefa55a7aead160a667a2ea637d9639539c6749a2be479b8cf928139e3cbec621c4eb905e7d1872167731a2c0c8ec6ccbc98b170bc98ccb7384bc4ce3b05a74720cb723c2806f7b159)
(br 105
(pk 7 22 0x44acb53f9e0ee48e11a9e038d88b14c6f79778c3b4eb08de615323bdc8593206b9cc30b3b8de476205a2c448e8754c1b9313f175eb2117d3d1de455deb19a140c6f55bbccffb0acee7783af2e4870fdc4f3e8d4ae2ccfaa643a7)
(pk 9 28 0x7ae411cf5f1965f09b658e9d6227c1a18be6f7381604a18dee75c73b3c1989158c10dce0c45ca3844db57ea0c6dae5b9cf2468b1154c16ada71c8620c257ccf2a9b99cad45519269dae5589aa64908d5b2c9263ce22845ca9d0ea8ccb6bed2490ea7519966dd76333d1c1fec50d642222eb1c476455ee53a8fb230d70876cf673d68c22d3de6ac5767b2cab1a9ea357c17d24899765bd6758af226a9d67bca8eae2c1a919b9568730eb83bc595d1eaf22354f82c8fcf51bc92546f7c16ce6d37d5f87bc221b791937ad3eda172d14c169def65c3e14f22aabccbb6230a175c725f22469f648458bc8ef542a5f633bda22fedcc46a3184c28ae990acd73e03dfe278bfea0c03cf61793ba3e036378a3422d5d7997933143a32c2cf5b3a6ea31ceb9868b05b8a8f5199cee9d031cd55253e0fa4cbb6223de1dee73c268d4982c73269c03b9e2899c26f531058cd3e87188cbc231069d098ecc60b85591762155c6ae841f9f2edacc6e4c389e15c45cbc5552a51c69886ad70b22dae8f338a27a9d1157b0c56042672c72af32312bb2c8b3161a9c26eb43fb))))
(br 166
(br 178
(br 159
(pk 8 23 0x7147a36655b478f3c22d9fe69ed503a9e612f12dc59549199d679aace284b61325a10ee3af67a35e598e07671b1afff9d3d67a8b3c3bbd6fc8a8f3be88bd770a197ed5a1b1345cb7178edff68ea8b79e8507c98cfea3d0f614ec7f87a93856731d4f0ec79ada6becc6d262a110d2d16fd45ecf8dc257a3b7a9940e68e7b5da584875e078e2430f67ba3cee9f9c50d90ffe2f19f3c7add6b85c1b456112bed853a431312b1f49aba2f5b505c0ef537ccebd89)
(br 165
(pk 6 12 0x8f2dabd91ad4f48fcf61162c7ab584b6e28329cc7ad4d5f174c75f51b6a849aefd8817a367)
(br 177
(pk 9 29 0x339878e53c69b893bdea7339de79bd28e7e350b7279e53cc84df155dc4184ef2d717fd371ebf47a852f2e28a72cd08ce25654cfcc9a653fce5a689f9eb0e073967e38d4a74d1297a4db6bfecf6509da9ae42b3a4da1857ea9de6f16b8ff61c8635d876510ce2937fd4fe29c5366ad2d14f121d8e2256b8484da42da6f2c0d06db0a25656a8bdff23c1cc7696700cd3de94fb7e268331c0ef6d4bd9173c859d3564c6cb898da6bc3d636c9ba31c1d6831e383727d98f54d5a36d33806934a6757a8fbc13ab18e8e8f7d9bad96184d0c72fed8e3b31b3cc7dfa4b69c53bc8377e676abc4487107cc75ad39dc6fd26f98a707f1c0fa5b89279e2f29d0c4abaff80c4c9684cdd10e50d62831fe11abd2663e117a74a10df06bb389b7949abfbd1f7a01b4bcf7a3e72eb591bdf319de682d619844c0fb4994264347dd3cf7daa11908cee133b3568c935aabf3db43d7253da4dff78b5c9546daab17b3c3cc27a8a6c8c8749abc0d7cde2cf3b8ec48f41ebda3eda3fd6a74f29eddfa684cca228908d26ba6713a1f3d1ec5bdf1aabd26a32eda73cef3d671e8919f2e65c0cbc7ab70f37aaf3ba79f)
(pk 7 21 0x2f7a5e4ee9d5a8ec776b9e96ba67cd38535bf71c969cb375ae4b5232ab57b38ce259d508d27a9929eceecf558a2d917cf83174ff036ced29f6ae6c4a6a3d6d706244fdc58eaf27e4d6628528bebf7086d733aad367c5e21a5a73cb0ad59e5dd1))))
(br 98
(br 226
(pk 8 24 0x6bea2550b90ef66b724af28b31b234798c2a8c22cb196b69a4f1455643788aa3ed14fb08190923d1f6de635dc29ad47f60993678a172c6de0972f26ab318ad8cd27f61b4fa8c37b5b3c63ea17b5214e5aed16acdb3f66b54da64efc1a7dae2562435ed26c388507b2d35265ed1cd795407eaa1516cf1aab49591b5c2a9a99d3625d24391c154f51635697ab9039d35c434aca091bc43b5a7)
(br 210
(pk 9 32 0x1aa53dabc9b4a9436a8f8570aece1d97795f4532da74ad31b31ea568cfb8bf265b96a1e116abc486a772394a1df3d84d55b6461672e7c5a8abae4fbd5e48ab33a9f4544c22a9ef125312183c53d7cc6b8b5c182a0b3eead02e9d1f2dcdb26b896ac33e132504b1af9f486079540672fd4073a4edaa8c232dc5f0b32b230a0fb956661215bb9c396e5b6130ebbc94e957c624aa7508a75f6b9a8bf167a2dc5fcbaff09836516a441253b296ead6d6788a4c437783eff8cdc65ab6a73bf84f5f2be21acc4ccfa31859528948f3d42af96e17a26aa9c958454155f2ea773c5f0611bff4984bfe3c2aeecf31855eb447712d27897f87b49c90cc4dd678a24453fd422798443e5b3b9ee1532e103f2e77ce9b7c28e2f2d10ee6a5b120aa239e72fd6d596254598db4246a7a43b4822b2f96932211cf0efc89ba5b1dcc611aff56a6eabc4259611ab08e935a8d3a11cf79b535594d5b32ff990304665754e4f)
(pk 8 22 0xa71dd4e8f3979e4a135f6465392977495bb46a8d74f6a9d13d76c6396058357c18957084c24cada4aad25ee9c0d7d262796d91dc406fa3965baf8a22fd6b5c88ee16dc856065d0da642c2a6b04d9871bfb513c261e374d34e72031222114a115b87b058553c43d2653be84c4f6475634dec5c2d878510aa73aad25f02c88e70b2ce84be8e6a829aecd61433a2556587b5b0bb48188b1)))
(br 86
(pk 6 23 0x7fc9556de51677714ffce96ecf529b36e59e9e6070f425b5321fb512eb81f0616eb49d0b47cd3da5569309315f2d526ca6ac284a16d510eda9ab3a7a5b856b603b6c298b2cdbcf363)
(br 202
(pk 9 26 0x7a16b892d5bf45e9339ab1ba298090345d2a9adb532c79303c2e9943a22f319da6ac0f8a1db4e33dd946a94a2e8312ab1c96a9d1606e284bef5c7ba21eb0b3cdf6a1cd96a8dc954e221213fb2d82df17bc6f2dda5ab3a034b5a74516f4d93add02f4463e2a15686b4b6ac53d1b0e0df4eb569b1a69d94ba620684bfe541bc2c8e12b88b76a61c2dfdb168ab5e833ef1c5a6da4b155653b2807aba393357fe5af2cd1471bcdb778e05ad71515af80357ed4fac62798e9f9a7542e5a82b0ef91b893d115aad83be94fa1f01da7aecbbf26a928f39334f690959c576c21588b23fb3eecb8de8fb49dc25b51ec2226e858f3071bafa6de2fde18fdb965f03de81ed909bc42e04641fdec35b6d1ee38b6233f144fbbda84fa7783ca854cadd0556c4a55176932a935a1c99ca83eacab03c2b3ac75b5abecff96d8926dd568b6249e3d11478ef443543e7d43a15c536365850f79c5070b9f4735a2a16b3f3bfec8f261e51b75cb31856acd5d11296ed5338e2cdaff5192b0be7bdf4e3e8ee2c9330f7a2da79cb0b93cd53d1224ccb7adc9897cb72225f21eaf8385)
(pk 9 27 0x10c672bd9612d7d50397fbd678afcfa700e2a8a7135e635f05be580f5e8621bd29c4b6859ea79cbf505f5c4d6bd9e074b6d714f65910555384d8e6582f90d23450968a7ccf7103b68453a2ce9f4a732eff66c45eb0a31e6a64b66b95490ab1c8975a24acbbbfa76bb48df81a5d49098abe66bb135e1956894f56fd169378e714ef9d6135e696cf6d4a7125a82668ff222d93af19bb57cd712a9d7d1458a63cd0ac0d32e948abe12620b13cfb5631db6e2155954670aad763bfea102e48cf5605afa3d9938a2b1e898a89e28878940b44a79858780f34d95f1df978503ca81fb40b5ab6a7fd5e440f13045e6fa57e9f6499e222db4a5b7e77e88440d121112b133846485613688a84449fe0276a1f8e48c97daecacb0be127d226533a7c2357eb2631e94ccaa120735eff85490590b3a222783)))))
(br 164
(pk 5 11 0x1c98b19acb5597d861ab5edc5101ca9d6f1)
(br 157
(pk 7 21 0x8b21adb9965c485dbb4b118b0e07951648e3199396bbac6596fd97bb0f95aabb579218e57cd62cc28b21e7967bcf1cb51372c1b79d529e06dc9e2eb07d560c4a13353496acb33b2aaac5e3562a981b59031b74a074691d32c53eab653bc369a4736f9e650998aac0d760825164732cbeaf1703c6306b367c9)
(br 190
(pk 7 27 0x1e98db54ea357a4dc82ff58b6933b5cf561d1b9ea3655668eb245ab4b5c86639d62469d48a92c73d6642a9eac534eb21c96ac4f15234eaf27a8daec55b70aa62a95f22e7c72fb0f3eacd5309)
(br 188
(pk 0 0 0x0)
(br 169
(pk 5 19 0x31f36d25fdba648704374ce6383a27ab0e63a84cf4deccf5627ac946e278a9d67d0925)
(br 183
(pk 6 21 0x3d529eac54e06772dfab90ac6224fd5cec9379a68d4c4b6672e4a374f8550ea94ba8f77e50b0debe2490f13c5532127d)
(pk 9 31 0x1ea612f38a3bb97ccf32854edbad9ea6a68f929d1e4af5ad4360c4ba44bde39f106d8c728b2299ca17ee7c5397d86636bb484de31665399a45acda5ce4358e724b24723b9d4198773a68f3eb4ec8d66d578a7cbf560351bec4ffd4d4ce5b77b48cb24c6b36bb121c10ef75dbbed2526caaab2844f154cb4dabd3553310f093e831a6eaeb87ab6b57890ce32f14351e9f653349e79e158efe2c4d2879a64aaa55aa14870594c0db1cb6992aa960a1a2db3cbd5e9a1e2799deac749b45ce388a2daa37fd9f6a1ab2a2de47f86c48d52677aad486fb4537147167bfe8d13d28a8466b4db136e1964d8b96ad558c762e5a25f375326709d987231657aea9e984e4c52904d5769f07b4db2a9de65b52d7c81f9eaf0f867e3b6e852156a4a45038bdc837c52c56726594c8c4da229e8f2da3e2f2568c5c10cf04362a9f46af9066837eaafd1c56183e0a3e1b4799d14d0a3b7fc82e5e51b89e2ac45b16e2cb7b365357ac8b22f8ab1554633448e4fb625fbd6fa22d95320b47a266730d9aa2154b3a94d13c541e1abebd426a6459c5254bf4685ea719c703c5a9bbc5954c463652a7442dc9a7e554de7a0f797acb7b392cb)))))))))))
(br 146
(br 172
(br 167
(pk 5 12 0xe415594ef0d6cfba7413381bc4f7d5ce43)
(br 133
(pk 7 25 0x3c43b2fedf6ab5cee486bfd53736db480de86cdbecb43973508da5f730d9ea641ef11254b0e66c9e54bc81c86bc5de51f4643d8daf2db73f68755368f239ee0f2a229bbad8db9e820f4fce1d537bedb61b4bca552a71f36eaceb)
(br 101
(pk 6 21 0x8dea11adaa63543a15a64eb3e92ab9ccec3b42672147ddcfef079522dcc93225053f0983d53738b6eb1a81c86671dd39b4bf1e7abd69)
(br 165
(pk 7 25 0x1867afba8dfbdac397d0e9d6475b6642b3666e6defcab43465cdad88b6fe89f6efd52a122c9e45b65f43b369eb7d5b2fd18ce33e5f6e6ddefb907d777286f6b0a09e628a1d0329e8d339cba9e86d753d5399d6c4c13c6413df4eb45aac7dadf11ddc50fceb2cbd69911d47c222cf27ebee3200a8c5b1ec6a3c3b08d59db70395)
(pk 9 29 0x1f6dbf2fdafb9819e81fa40fa967b21ab7e4323d73bfd662f714d942ab71551afb393d78846bb59b6426e73eaff4cad80b5c856a73d5483c268d6e8a269db16c968a8d2eac2dd4cb651a720a60687553040f78b68e655869541cd4c730acab75e2136d471f7b4262fb986c9689ea9694cb9c95473e2d93ef2c22e55399ddee32a372cf5ef86cc3a25ec1b9c768615054f7ec4b46ee143031d96dc9b5f5322df391654b9150f17ea639d97889044a88784760681d9e82064342abbf78aa6133ea65ceefdcda3097c4b914426e715539deced35610c7755ed3eb49a50d0a366db7347861f694304db673483150acb6eb05fdaa9acc26071aa642a90d789f5b2ea2357ea4d9434fdcf4dd3bf755877eeeb19eac14c8e9b8eb063bfbe3bd18567adf255d9683bc58ab6af916e64aa41ab2ac7b28c1cdd1d9df86430aa38571f)))))
(br 178
(br 165
(pk 7 36 0xbef7ddc0d823716c5865eb034eac3942c77ad91aff6530fcfa4aaf29fa640d7cdc51bf32c5de5ae50466cd8ae521af5b0bc9d8efdf914e583bda969521761c8aefd1abe2fbac3755aee556c119442ff281d38dfb8556288abef2efc5137ee65b9dcab6f4da95862461f7da4a8d5b616189962b081bc9e928944d4ec372b3cbc30f1a1315473082e06f5b0b0e3395ab)
(pk 9 29 0xd20917c095f456a932df5c45ea1328bee67d0eeb4d37b68a592a8e677e996b92b0c5bb9a581d9e8a6da7d6321b9c5edcd1c5f05dba1304ccaf6d2d173994fa7325531ab5d4c2f5a35ddab05c1fb70dad2254577afa298be8ea15ed5a4aa7d21e38772db4bcb5d4c2734aa1cd66c32b7eb83ef61cd577b672b557a255a35dfb97b2f6df549d6abb882e676b9f4e675aa62f68aad14f596fe6236f6867ad7b4c8d873095f559f461e850eb5d5675b6ea354c6be7f8728cb3db942453a797ceb33aaf6b9c56f4a2de3b909677e8d266b5be3aa3b1d7c4b8f266298b7b4d76d5ed282e9947a35efb9d8e5b8fc867d25561c0185d8c5ead5f238ebb72650dcecf19528755f6deac5b678f9875d562f129a1d54b64c39d5c54b4ca04d59ae873221f3b1c5fdbaa630b95492d8ea9b6e9542616d7d422197ce6e74798756ed1ae8f996de3e31dc91f5f3ddb0e9ebe4343ace2194757a207b6b64db8e136b8bd1f9e04e7ec2a961b4bcb6cadcf1d9b59cbe95965991fa90b91f56457422fdc26d719ee6177424517afb9d1adac73395))
(pk 9 40 0x56cde6437e1eb13dd3b82b223fcb2b14f769544ce5b6f86c0d2d17b1c3f46b93adce04e123a3a3b88c98d56d23573aa6d96d84b4256f4c2073c3bbb482d1ab9049c5b6d573b2c6f88bacc71b0e31e0b696b7d9c720d6e1536ad81f3e1c3bb0b93d4799c7638ae2f7c36e7c3b96e77136044ce9683ba5adf12e51d81b9368fcc38bc8e7136a9a28ee8e4abdf6184661c155b0fc0103f7b543f746e8f54dce3d67658ec0fc88e4c9502708df7a771a8f58d48c2b9778b76317dc4d932c38b7658e46de5b68f33bdf1de8914de454532c8d5a2f2ae5537d1be4aa8d32de20f1960fd71d99d564f0d2b775b5cf495436bd96c1eab6a8199c5edcd7dcfb2d012cb07ccc7c8f83b0b45b234a8916f65a23eb7b625af107afb8a6cb2b44ad27b0c2bb4ad8f73aa6cb3ed1a1bd42df96d39d5a1745a61c3616c5d94c8e4d88b36be143e71d1af5364cb37daec77d1f43c8ebda5855b6a19eb2de28d6b9b46d8e54c9e5084c8e759d5ea943692dc2068612d43fb2b780ecc32fdd43125f98da5f870724778b5d1aeea5ae68f81adabe2f5445fe711f1c762193c6143ab0d987284438f21a13329f40659f2cfa06a342b17b9d1f759967af3cb60f257a85e2db7)))
(br 134
(br 171
(pk 9 33 0x3c4eb73a6e81374dbab267d64aa3ededf68a637b65d50265a758e2465b742d95ed8612776387506dfdb90a46e3d9d40ea31a96e9d16ffe2db7de62740f6f564efa78ea65f145b6de854ef289744925dc09d40eb579338d5840c24779d34f1587aaa735584ee752ad0ee78959c817aa327fcad11741a9fbe08d581559d67a065d2044cd03d56b20f3816ab4f643496a75846a671dbcb5c25f6497d12e78df092dbfe0d4f041bb31a7ed3a3b6bb954e06b32cf1535ac7d409965e204e320e09679edb2ca8c96b69027a95371d4bd34d75319632ced84b6b54e81a18fa592a309e91a920d4e53a53d7862da4a9ccefc16dbc4b22bea35904ed5a7a1a7b7d356a7759b6cb71ba8a8d45373bc418df53ace49364cd11af3d64590378edcf59acbadb4096437d98d6b393560ce9bbf5e2ab40914511b6d396ad585f66bede3859c9cf3d612a019820393cae60865b81d7f7db8a6fc3ad525531bcdf614e9e8180cd54ef5255df21c36931790d9f)
(pk 9 28 0x11b243d96252cbac544ad646c1157d9ad6287ba8363b679a8cb1d43e6432e49052b55ca67d9a9ceadf1b3662a8cf4a8719651fda05df90ec27a8d638b9e61477275d60c0fd72651a154875df51bec0c2ec7ab12a9cb3ea032f03ea61b4cead74f0b9e8562f5f0eec71b65af63affe9bb36254344f54d2c3ad6d5a17257abec6be203e0be81f3e3d4d3273d8ed754daae525a14cb73249eae734927916e4f53b9496bfe8f2ee756a2a9f09596b67a1e0675a1905b2db53906b47d4b6dc92543ae4a15cf662f8b8bb569651e7d49b9b6c76ef4ecc8e7efa8ccf2cb6dab0205f6d82369bae23fc86b3d90ef2bb5aa8d9b7da5b6e9f3ead8eb43214db39d5a09f7c113d3ecf62a435b24be8b7ca15b5339cb3a4d352cb3ce6cb12c433ad53075c9951b5d9e05d2db243becfacf6b6ea1066a46ab2596ca333be9f8b61b7d24a1a16d2369e25fbe6d5aa3f8c9ebdbb6de2594ffa89))
(br 158
(br 171
(br 178
(pk 8 27 0xbdd994e32d295837743d965dc8e1676eb99ce5774dbb3f79349d035990ee53eedd7b25b8403ab2a75d4ed53ccb2f2389f4de12dab40b0af6f7d4ed2356bda8079d7a491fe06676165d0ad52e9e91d6e30edd14d25ea5d03b54876cd7b26769b46c8d9d1664cdbbd774abdfbeb395ae0db39755a7ab56a90e078e3ba6a4be6a743a31b6a9d027a2fcd56974eee167efd6b36b5cf3246ef7933a9dea7a061bdb2af9c9ae77dab51a23a2b090e8159bac1f50e0df34cf2dd465b725acf569baa939614d16b30346fc3d95b1a6171754b3e52d7df1eb3eb80cbec692117d6db3bb65e46ab51152d3182d7cdea875327dda4935d3923292812395b52eb508fb0669ece505b16459d3ef2996e9a73b5b1d7b3562999663a3744dbd9896ed33ad4b2db43)
(br 226
(pk 5 21 0x1cf660d3740a6a655a0b4078e78be925cbf64d9f6da16ec876b88966e746c9915ea5d)
(br 86
(pk 7 25 0x3ba76a8cf3aad22dcab2a531fe53cb2671db56cd5a5d2f9e6e50b2ce4c05ceaf6ca68b3e84d80dd719de8de6533e99ed60ce7b89b6145d85b8e0dfbb72acdb46a07b7154f96ec7358ff4321cbb455a843dbb6f5)
(br 74
(pk 6 20 0xd6dbaad3aee8c655c699db5a6cc0b6ef8463b25f6f5a140eb94ceb50ad77f2ab1ddff6758ec8d9a3fc16bbeb533964c69d59cdc926a43896eba7dea45)
(br 96
(pk 6 21 0xb649574eb51d9749550253ad4ceab1ded5c50a57ea1b5c068ae7bb6fd1bc38818881d6781dce79877ca37bd76e9f4e8ff)
(pk 9 31 0x348cb11b91070dfadcc6678a6991eb69a7613b81854897b7d8fdc7f80e1ec892aa8d9e672ffd314c066f7f7db924fc0c7f88a9e7ae7406437a59bc9647fa6b0b58db2b6a29ca88915ae1640aac4ddb929194e94ad9c453a7ef612ae656a7a79b5c8a2dc0e7a995a8ecf34335f54bfdb60f8a0564bd73c1192e73fcbad719d0d6a4505ae394d0a4dc7ddadecbed96eb89ad94c2bf67a855a82d3a4f62c831d9ed2ac281bbe26a74bfe29e5cc6ef53ad5ea6f8de7a856a91487a231a8dded70591d84be81ee914cfb927a2e2f1db7daac1a7577e7c1c40e23bdc38c291237063bd3914dea766dcde611dfac5ffaa5f145b4541ee9cad379eb48e740343632df819ebd2456bae24902f0d998c06ee3dcdf4d1cb41e145ba9eb2428b7fb3fc8e80776cbc90f63b66d847fb7ecf8117bdd96ed74e9e6cf1bcc6d26bee8079710c5bc5332f4aacc6597ad9ef5db00e86f62c37a698cf7429e6e705a8c3db4bbc7673b59ef28c223167464f50ebdf56b2997d232f115468466fb736eb93e23dd27f4446b741a6df7e89ecd6bbf8e45a050e2b463fb33b08de06d24533fdcb25717d))))))
(br 136
(br 139
(pk 6 16 0x92b3deda9304dd4289eb333da6ac1ef5c06866ddb8b33e36baf6cf55981dae05e921adb9111e22eb7a3b)
(pk 9 32 0x4dcdb05a86bbeb8cd774f50a6305a37be6e7efc7fa64e5cd8bb929bbd6fb429d5b6ccb3a99b68a05bae79893b68578a646fc710f6f2cc7649ab4d22b5d8f266abedac873368e21858569c4180d42772efed598d7aedb4996e8f8169a76142b7a92658ead6bb683bba1b15037038d0d3f95dd01d4f0958aa33d22976071a939d12d3b86c54e5add1baa46f9f0438a079b84ad996b9a4d73734ce8b392d75b8e9e9bd4c53cdf906345bb6aa645462360858e9e93ce18dae7c63472cc072211aa68dcc6efcf34edac85f495590c7d9a54c6b0d1f6d24cec111be36630f2c98b3fb22031aed9f73e11e72a603828e36f5baa67bae2c2f59e661c3693794eb951e0b35cc8ee47c1e791a05a35f365cb704dd9ef849b24f1b326c7b9cb16642ff82168f59aed24a7e7966458ea9953db3968eb2eb27c9a9d0935f54d333708a9d552ab7391fb48f0445376dfa80392eb54cc67cdaef57390e99824743463b688cd4fc555bb72cc064b765c8a7aae5429ee4455ea9901aad828fb9d3e8f3191f30f7a6aae746d23a448cfb8d76ccb8ef273c8fe39ca6323f9ed279b6d14419a6d0bd72a6828f7acb))
(pk 9 31 0x164d244ab4d56ae2599135915ae0afecb36ba6edb992051fc41192633fcdbc711e0845e216e509bb5bc55a228ddcf9e4721b1cbdbbc0bfb56be79e59c0d480fc8d62abbf3d4ddaae521c942a6bac954349dd7fad6a576636de79334e9f73b2a88a6a6ed572b1eef966fb4143410c1b6eec4cf8bad3a53c135099825d4fa35cec75582ea50e2a64a0be92c8d375e29b92aab516a14fac76dc864b4da988af159b1c861172bee4b2c55d9c9904b715739cf9ecd95bc827af166d66798aa2a349d35d4c2bb73ee6e679149b549ab504db9661f6cdaab2cfc552e54133d8e49075c9a31c1439e2d716ff682a943234c61bea696177e49302d5728d4cf40d5b5c54c90b27d0c3593fb21c364924cced827cd7edae14409741b3cb72fbcb6a3dca9233d399b436dc126483f686487b317cdb9a4ec1a99b6ad4b75827bad351a132553e9ba46c16ba38828f3bbc55365dce92767aef06d9d6626ac95fb276d6ac26be79f47d219165890db8333fec17e28293f5)))
(br 160
(pk 0 0 0x0)
(br 152
(pk 0 0 0x0)
(br 178
(br 159
(pk 8 20 0x2c9273cda61b6e435ca51a8a99ee5aac3655f3b658e134c90d3e655ae1e1f605ed0f37535e648d8436fa65d1686a720705cff944a177b77d0f228e75da29a5db0e2f2cb1c550c799ca5463e727e0e5b81b8f3bac837aa2ce88904baf52433b9f594a9b301adb84b6a5ca976ed0b4240d54d42726ddf4c7453943c2ca561c6107f76ac9baa05ab5ce25c76dcfad5d7026cdea548f613bb481d1f153ee7ac929be5f14d83deb67b559b1bd9ece569e932dc2cc7c746c5923d2e880bb347bd67a69ebb22b9495233bf3e91e25241ee76139ea615c723f5cd72a78e962d8b)
(pk 9 27 0x237bc3c0e1b2dd8427ba451a8eba246a38bdc53eb9daea921aac5f2a06d9efb24a35a62c3c0c43eb994287ed1f6d21de4a8dd15347eea46754a295286252b57df3468d35b24c4d9f4cf1b24f2ccd95324d61e69ab0959e43d9ccfb89568a3ed26a448f989073651c12d8da977e43914a9520d91c48a8bcb26743758588f344691a357154268a56c9a5d625b5668f3aa61b01beb5dd5b486e58e235251e5d6a90eb35386c8ee8caa6e717c191a9426da2531532baedc2a3685c590d2e84d8ee59f48e92ab9926ab51a1b491ca066a590d97cb712539520f3c03a93ac6f6d0f68b5ff613d4fcbce530e7ad956ca3d66baa31dcb6e9403f746f558ff15a5e17d3af94f25b48f739c90ea7569e818dfca2dd18d6daa9bd60694e551965aa3a7afa7e064a9182f8f519ebd6c24bb716d4f1d08e0cd474f6aa3ee74692b69ce38d61af0aad536defdcec30d92a849ca651adbcd8b00f4e0b50a9a4530dcac55685ff7acea77179eb0636f281ab42c37be9fa69de3c8e03cf3d6ba53c97df5))
(pk 7 21 0x2ffd8ff090fbb72dc942397e9ecfffd84a29a051b8d76e06efc94b715738bd8effc589edc9cefbee82f05afb0e394924a5b66590ee7b8574bc5963b2f91c0965ce1c018a6d17be0611c4addeb20571d22fc58d41c778f9036a32d2ed8cb1f5247f81a3eb323eda2c9e0bea5f6e74d22fbf47c0694b2254b40b278550a89efa058ab904b1fbaeb)))))))))))
(br 96
(br 180
(br 134
(br 117
(pk 9 33 0x62ab8dabb569d55cce13f4c57211d7c51a23af9d6e517caf6595c5e7b84376e46320c755d1be0f81b4a4c0ac3731765ded732385c5e93698aebb35dce513268e68d178320ba846bbc9c1a39764210a188e21af0a21318a732a3a8cc5c064f7a0ec6b8d2ebbceb3d476ec659fe197f7861332a746597a4c6284f0523b104d34cb9903bbb1783719c85dc7e9d5324732843de5d09e0dae0084f2e3bcf80e24e6557416562788acef416b2e2f2384640ad532db4ea9412b93a895a0aff339e61c979899c67caf5e50ae303f5105dc7665574040122b5c2e054689c216257eab38c507cf717aff729d65fe67f515fbc0fce89669e8eeea799901c573b06039f8f1cae666cc535ce6e4dbea7a779dc184e0a4d4710d291e6c97ba813737921edc0f9a64cf44f66c93198b90daecb8ee314f4bc738dc8294cbf957b5)
(br 137
(pk 8 27 0xaead3d73a3e1eda2a3219d93755de996b8f23d73cae66dfa9aba4ea2ba534bbde59cf2d98f02e77a62523b49e828bce523c0a967401f97db2547a959db4dde8fbcb48bd6a7e85fdb3d097383c86191ed84ded3a6b0eb736fb5bd5307b910c5f808c5f26db1114317651da62b5f6db3750ad2693d2fb4c3dc9dc26ea6c99edcaed019f1ccc82772949bea656314869f3165c0ea02993a92c78bb18bb25ed5307bd5c9d4948e1b1bfb769fac9a0a0c72477a95c1e72b395)
(br 127
(pk 8 33 0xbe17cfdc133a3d9a41f5936bcc49da3057e310bd6a846cba143dbbfdf042aef7179557a0b2eab3adaa2784c3da3ef59eea342bbd36ec0a41153144a1b8e707e45705e278c7a0fd49a7a83e53d67ce36593ae5259902f7abb05a0f5702884c5c56a89ee74284c629ee9f32de4eb0f6f59f88221573ac3d9d50aab72996f577b3b0c04ff6d71fe4ddbab92dd9ce4b56137673d3ebd42eafa63d6280997433d4180fa198a6c8912a8deb1ee1e8751a7a3153484824a0a099f4c8569083d010f6db97f6b542bc2b39950532d115c1e214a33bee2bfaa7c0f98a7acd659d9c6e5179e8841e7533a0a7c5105a996d771a6fb6887b03656aeab3ee79a157603cd65c0a67314cb94792ff577abccbb5)
(br 152
(pk 8 33 0x82559ebc44ef5bb20e946e0297a4d9707cfd6ab8cf5267b87b5481c66bfc5e9f90c9ba76c036fb58db06f5f79345c3bf7c3ba33d5de2609658a9eace4120b965cd6ef4a719c677b4730ecd6f067abdb9404d6050c503bbc728518ace1277eed9098e7326b6d8239f7c4af5b7c72be2aa326f1d38834ee7156c84d329a122f3e90dc66b1becb9d076405e83f21cd0aa93b55a75a5e42e6fbc442f1fabbc96bc729913adfb2ef58375dbd70c47dcee637dcb68774e9333bc4553f6187262b4c0a2af17955a4d3f3ddce6b6d65c2532431399d7d462f0bbb934629e819ac4f0f)
(pk 8 31 0x3d128c51e5ce23773dcb15ea9da4733145dcd10b9fd4cb97bfe0f03d2afaff062a66144ec9b04835e3def39fd60a2cbbd695a59c5702badf4b44d9070f60c75b3998b78f7bcfa3b57a0ed87641f56da7e3143d9ee25435599db21353bd6f225e5093b9cdde2f42d19ff36e726502802a53742e577884628cfff34ec99abc762a828e3d15c827606ef0a2ce4707b48cd29f45424e7c63d0323815050af5aada54ea8bd4e283d8184aff3cddee436e718ac8da2050cee51ce6f52ba9d462a136c998474a4f7515cdba79d1b75e33fadca42c15abbd3a2f18a1275399bef27769da215295f86bfc516c84c25345e6fbc9dd3ad2cb)))))
(br 137
(pk 9 39 0xd51fa00a3c5d26cdd2289edb9ee31456a3719b64cafe317361ecb54fd1ba3eeedb3ee5e3fc7ffb2467a367361e7ab3a48ed3a73574f87776aaaa605027a1bb2e85b7778fd3dce6814be1deb65cfba7c5fe47e66a67dc3353c1eb7fb639c91ccc536d289a53ea692b7e8507b4c941d1cb3f9cc7f81d4eab8c55541e92ef7ad537215f6e0254eec68aec0ea0212621707bd67357f21fcbdac1832b7d97ab57b3e99db5ce0fae21746e4f139231fedbb447a7fb521401cf6fee5a9eb6df6178342bcc0353cc50ed840f2e42dd9cd5d3aaa8153e811543134a98347f6c55a66285d70066553d6aa33eebb4fcbcbb4afee3bc6e21805aa808c51fe73246d77ad55338ec6c3ed2b45b7228a85da6c7f1fc67c5611fe75a27e9b6ce735712dd873b0fb6653103a35553eaa643a05a68dda26b0ba460b8bf54198b98a054fb5c372632e4cf7ed9dc678110dfceb42b445d80fdfb66d9fe7140277688306fe6b2ed26fb450bb70a9ffd525e5f61be5)
(br 146
(br 117
(pk 8 24 0x866b20232d2c79e586e632f9409b9bd0fa7a331dc296ee357238e33ce140fe5c0d2dc8eee4995af5c52395d57de3ea491caef5499ac79e6c9438f91e6f41ecc55f9eb3d0a6d0c856b1eb729361b99268572ed1897fb9b15530864f3e8a221eccc8feef49bc81ac53d0930e31648f62cc34a470a8ef12f5d40965c787bcb217d68b57008bb856563d00bbc577f12e5c628868565d27551fe3bf2896a65e852aef58a7a15e33aa0924491e13e42a8e3d932519cf4510923ac5dbbd4177aeac437f1fddfaae51b50cec5b82e874775bbd693017ec91e7467f58bf6dbcf20136fe9e2ad14ec3b0fb972e10d1a07e48f6f655ea473ac1c2a92cd8c53f87ee77bd09257ab9647508865ba4801076dcfb399d4959b41d311f8cfbe9af)
(br 127
(pk 8 36 0x2bbef97a66dd9218860eae57c5894ff3b04f95555302997218b96e33b0d7f82d21bcbe85f25202bf67751977c117757eb03e3e3abb89402090b81553063d37a343d570ec36eaef21c90481f945731f39d673a0cd0dbdd81876068236d1570040a27aaaa9a178c00924bd8d9352b5bda2278df5ef7d16aaae554c0afe34d24fee719aed169ee15ab950762bafe1451778aec62afb4d1bcfee56225993bcc50be3f9be1edefa9e2dee357313b9eec3154fc6f18a3fd5372a64bcd908636289f49504fb94f3547dc1ebc43aaaa621f2b0ddefe21af9866fbbd5342a3e6657cfc4b7615e31ea6bbfd67beee15eec367d3d07a3ad718a2baf8de7999414047db3a52bc94af562bf2f34ecab1bd3f6195d0a4af2a99dcbe5ecb)
(br 167
(pk 8 26 0xbb0d7770a80bec0172b6c3b9a7dcbf218579243410f6f2bfdeb72b19eb5e155de20edb39b6f5adc4d572fc1a8d20ba9cddaff2385bf6dc5004bb06ef7d8f3767baa6e502a4d958028b4157bbc2ab1876862badc7998c0e644365bd01bab833c284faf573887b77a351f19bd6f2e54fccb17d4e6efa9b5eb521c46cf52be1886b7a30bb28a9d357f9eef48e8b31a4d5ea361b7c13d5c51779d4bc035735f38e477a4af179ea2babea4b7a02cd90c93334c934fd191b190d33864998f5bd5572aa60537433658868a47697f)
(pk 9 34 0x2bd9747c671747565fa7e45fbebb68a083f6cdf56a8a2828b2ba3eadc332fc55393486af773b3dc1dd79dc0e8f88ccb97e6f01bd7fade4e2b18b146c18629628300867de1e6e6f54585d1a0e376e5397aa9c0eb8aa981c19e402ef7ad7c379cd5e875aea77ad0a07c6399fc5f19b21c95f98dae827abfd1977de038500eafc867361a1504c676f4795fee286cae85068272ef54d5549a2deb3bebdca37b6b7c9251866f371bec2e85559dbd60603bfdd42bd7b955524ba866e66377819be00bee2b8124372aaad37d855cc6f7aa98bf7f0cc7fe5cbc9498f40249f79d63d8567176f5963d01caefe3b3b997a4f25e033459cc31b6a677e6c0a933d5db29b4b983da9e3edec93fb17e3baf15c18c65757bbda40dd46f47e48f7c1d808ceeb15d973f818bce680aaa67f50aeb7e31cb2c01db2025747))))
(br 158
(pk 9 27 0x9a0c3fe13541687d73f040fa1a4d1bb8c6fc936f39a33ede99598f9482ae72a09067c48e49aa8a4df547d32492199c8a76f11ddc8abd52bebb0cbbb51ce9176e54192f44de3611d829ca052195dfce7f35e6115ceee568f198a62330cca3116051f18a072487dae3d49688ec8a5f7f73866990059b18aa93ad0e9d19ed795ea19768839ca65a7178c8e4fd0f67a3184d926ff00772ebe9df249ce938ad15daff13d52d2f55aedcbfc9ccc760c2a5fe306300ac6be3340b8c87b54a77d7f81c1a4c1fabb1dd4ec507ba308b6281de84f3a671066a05ebc631a185bebc07a4e5979fdb1caad869faa51a76453eb647125578b0da4f40dc1b8c0dda47f1d9ee49b39bf3bb5bdc8e5be4da33eca95eab0040e4cf8859fcd80982f19a72fb5add8cc06e9225313bf904ecaf7dc9d855db4ce5de6fad6643f815537dcfaede20733802e55a818cfc8e32a7d3a9cbc5cee599da476061b29eaef531a7)
(br 178
(pk 9 28 0x8514f8f09bd465f0928b979ebb73e984263b0ded155799c7223c08eb3278b2817e3c9e3556035fab4e48a50b6c0bea68ed22ddb86ffa8d8e4052777b498de20f36d7e16f674a1ce10322e3d52050781e4ace09c0bc48b65d33940c53ca90f84c761bab4dce47581f7b6c32a0225e27aef6dc0952c638dd4c61e4721d7ab959647a8d8528e74c938ce349a33f8ec13a5c26338d84fef5c58969c3cf083128ef6c27493dfbe5675aa4f109d132cd1d32df8d81f809372b1e409c996a945994fffee4989649f51acd894c2038f922f7511ebf428bd26d321d53ea47827d4a8c20dc66d954d258112b6c9fece5c31a2af123a9c3dc2ea0f6c294925bc921e09493d3298e0421797086e1f4970cc925eef2493bda79465bcc2bf396a4cf7671f425de71c090a2fc23d71d798f2b0bf931f336c27603e4b950e9e6453acbea9150da144e494a9a09f5178ff8f08527c28f206499b2f6dc8f4a3d4fb1eea0ca6ce31cbc4659295e4f106406bcdb272accb205c892b4261465cd101921e4044e7c1334b3bd55e748f6133bee36fc28fbb194c5)
(br 86
(pk 6 35 0x1ebc6317df458373f9782d09a95a8c1ed50f6c303a9c7e9ee8f897cbd671bb8dbaf838f3eebb33b48ec7fa48cd26af)
(pk 9 32 0x12bf8cb5e5a5eada0ed4ee76b8bd6a66452185c08dfcb70b7bd4fda4f700d316b85e4c7e9eed2b89da1d5aa512f1ed9ce8687f474d992ef2dc5f2f333ea2dff21a2ed2e9b45955e571063d0084dfb1dc99d16bb6342bb4931436ebef50976e0db53a5e671da03a6c1509e655ab4a8d2a74bde4cedf126fb0e268bcc55deff9a7be32460732ad3c95dd1bd427bd337c9d21bd5a65fb49bece1df4249434fbb4dad462d7854d71f612130046287b15e313cfe151721daa75e5865aa53d2f57897fb8677648c0f08db494a7d090a77199c94cc3fa59271a9f5bcfa9ddba908dc9afbe2a52284c86d93e81dc69ddb139dc54628f687466e75fe37a3e7ab88b7a7e8b5dbfeb54a439146284a2a9d49db5f3e8978dcb66c87a214f1ca5494e9f76c18024973994be809ac2627569f59b21c8ad75ab8c2e7ddb22a316bda66fb09fe0cc7e8d6f30834587da3a63360fe14330804a7879e6c66be25fb3ec634ac3761ff0ceb69799c76019787a9c7fabe1439ed57f81d257a1ecb5c2ef1f67b6aee5fefbb2ef599c0a8b97b0d9b7ab4db4bee5b2efb257f2143141dc52513c1a490b763b1feaf8f)))))))
(br 198
(br 165
(br 154
(br 152
(pk 7 24 0x197d93c9bee57fb2b4509a3db4459df39b3268ceb55b4c16d36155f6e32334fcf75fe6fa52bde8bae729e8d519ef88964c316ec723f0051f16fcfd47c6f1ade80228a2ce45d077f46b1f83f5ff1e479d831fc8f98ace18a1705a1af014f2e7f3b61339e8be0149914e576fb57)
(br 172
(pk 8 24 0x2b9e3b636ab91174eb6d69aa553417d0663b068ebc2e4a3788584f3e9d4df8aea3a714504fe36db6fd2849bbd27c391f3b26fca075195c015799d8439068fb1ec213032454a637e628ae30f7b36ccc61f64f17d029d487fd16c98a6db39e8ae4f3c4f1e55fe9a3fb970d4e78bd69a7f462b8d832d3b0c5227a672fb94b31e36916f8ba161fcc55fe0d999bedaa73d51f919757c22e6dc0a78b23173e82d37c36c2bb4789ea78d29c3d06974ec61f8bfa3d84444f02a5)
(br 192
(pk 7 31 0x1157c16f13e8be0aaefb65d1a0b22753964e112a2bd39acb21755dcc2f93bac9bce02d354e0eed530885f68275f4a820ba3e2d262b88d78af4654d05c905e23f1cb72ce0ee3887e5bafadf8a9d6e717c1b368f9e82e732567266a3338a282bfc61cde159fc8413b6f3babd650494c3a4db7028b2427d45a69ea34af1fb888422e5713c22212a411fe1)
(br 222
(pk 7 26 0x16228b706aa6db9cdcb0fd7d468d579cd1f791d9cb546d13d14dafa37656db9f5b716235b2dabebdab4cc2ea34667f13db772c1689c457fc4f16b1b63cc1a1f9ce7a729ce672c8ab845c28d57c11651ae4439ac2b211fc4535aadb70470ea6e43adc9bf0ee7eefca9f38d75205c69b7c4db9987e0510a5)
(pk 9 28 0xb2e5bcaa68d2a64f062a6ae84ceaa9151fc164b507760d038a888569a5f98a1f85c870cc9c3169d7c3f99c68e585677e666713afa37c43317e9c8eae14c610a99aaa4383f170a657da2fb695c870ac8422ccd657b2dcba221597e8d21c43ce02a3609b466db89dc87f334a5d175a82eae6dc997b055d8674619e136c843f26e2b8d81c0a0badd843f10e562eb9abcfa3e8ac9bf62bc9b21c21aa8be5d98b533905d35538d0844f04459381d0fccad961bbf144eb5791cfa8d4d029ccbb15aa6aa93c72a9b6e060578b9c2e7f4a0dafc8d04f536d4a2785c6287f8b6d77edbaa63157ca9ed9f645e226e106732ed5c5736e175f15e6aa61f8c53ad1a822be192c78771dc848fe554c0cf7d2e139442ce8f821da732dde24a07e5be738c3c8c5cfa6ccd0c5f28d17ca82e8a116ca393529b5d618ae67dd4d740bafa3ddfb6e07442e587eab3ccd3ad1ada7218b53399297e6605d74be4a039baed1a1f9c8afb739dabce19)))))
(br 140
(pk 6 18 0xc33aa37fcae8de09860b9c2a8027d6dc0f3a6f3b846333fe720089d1a175553a4a054115db0846d6a6d9ddc60b69b9496bc21314ab035d)
(br 175
(pk 8 35 0x174fe0b67b65ff5ef6e7d43a7222d9ef243edf68be010c55d656459989f841f29e4c8ddb7385c15b6f24db8c562494346d36afac98a1953fd8c63c2ce139556747423fcddb68dd46f2ffbe662a74150ad304ff643be61b539942fdcffaedc607d7c4f2207d1526a7057397662ad445f1a9dcc5d49db06eded860dcf5b4456bb6f21b35a3da62eae34cbe4edad146e61d1a1b5dc11898627b4ceb54c44821f8f394985cc2b25a81575b76d872ba628e585cc73b46636ccd7c247e20e1856dabd814b77fcfeaf11554bef20b139746692945f679adcb2dca130ebbeda7d73a343f728bf048386659cc6285c2b21)
(pk 8 32 0x30847bfe47e123aaa06e582172df6f6d13cc2be8fcda565c63a6060fddfe748f1b2755c0c96e1713d7b6d0f8024e8ddb74f984c52e894146617b4dd53db82d3a434b77d93814894e3f496d812227f6d5edcef167a2c4edb8031e5d9cab9056e1720d4c835e11314721653b995f3ecb8ae0303e7fc2a73970ce38b1be0a7ce73a01c786f87d16379df8c82a3a76dc665d5d8c54f85e49460baeed80a96ac19fef8ee3d6ac33f9ddcb5655b997cba332ae7cabbb0b8bbb6314a3164c34d063c8ea9a344f374bedaad2aebcc216414a3329e4b7c7736bfb8c62846a754c0ae71751cbee6259f6dac82aab3f9cc39c6b4dc89e5f0b91f0928de3f92b16d8c521))))
(br 159
(br 146
(pk 8 23 0x328484caebfc510cf68de8b1a3dfb633d5b49b451099ce86fe6bb6bc4869fb4c1e132fafcdacbf187a26689a862e5498a3d7325d35487b5551f793f8376951aa6fb0043f0b8c54dcb39e07abece1eccdbe19f64f51aab3750ebbf15329643f45bf687597618562897e8d623117048f6314317684c62fb3284dcc77779fcf4bf5700231553158bc23384d9ec2875bf4dd69559429a2b072e6f9abd96eef73a3ee526bd26af9ba611dbbd28875233d69970dec57e4d312c8fc63510c47e13f61650ea6008c4888fbf8c7097b3b779dc772269b2ab9349aae009641f1bdf6315550baa63f91cf8f)
(br 134
(pk 8 27 0xe4ee08de7b837338cebeb519bc51f0b9dc3368ed8e7490708b3e40f0537cca0793d3443390f6db3149a6f8928f3cd29ab7e22feb446fddba11fe8dd52f990c4099de5dd86930bb5d341ecf30c7a0847951f518131e85519c889d8cf7ba5fb3c9651f02a691f9e4afeed2b53ee4d047737176b23b47a09963a519c67bc44befeb0904de8dc43599d164c51cb769bb6c49a42b16db98e61718a0f9f)
(br 178
(pk 8 28 0x591fc8a0f1ee7aae7e4b9c8607323e565c6f42a7e72c9b4ccaf3dae9f6ab96548907925ae7b171e07c03f2bd68956cbbfb4c7f4b462490e3d340cb551f1bffd65c7a6f4099da78c03d0d25a6fee32d4fe3ca103ea37ad1217fa379640b9f4d693b1a5640ff18c3e98fffd18a6a84f43d8e794943956f4584b8d9e37ae24e21a7ebc1277847f0f73cd7e38f1be3db96e73ee69c702d23d3fa1bfe7fc27cf219e3c62b847247a501af5c6920f9f17d62b8caadaaa34081a037c87b6191eb251bf93fa49f87be528ceea447b1338f35737ce31204cfeb93f84c3ff853fe2ce7928edce3fa1a69abc62507cf9dea321a6bd30e491f16619ee938cf40f3b638776f32fb73abb653)
(br 152
(pk 4 7 0x1cd7b9d5554d640abb)
(br 158
(pk 7 19 0x3957648c0facbbcb21f0f60724c866f8a328dd6526bd6a7a57f28e207c0272b6f0043ddde117c77e303aa2e55a9e87b32d34d770a0f662995745b6311b7cabe57496b9ead43da14ccbb199871b)
(br 194
(pk 8 26 0xd119c7a95a3a7bf69a4a6286810ef08afa4e8614d2a7910bdedadc5c0fd4c1e110893cc52a4868f22074768b42b3fecfb694283e66d3499bef2a3db8d296372ecae7f04e137d1ef20115c0f77bc28147b6f0b1299e3163cf4663616e941e19afb5ebf7134c50ad33309dfdb4a8f613bd4acc5699b8d113c3b8f221b6931a057b46ecba8d0a6fd79257e2377f3e6d3004f9dff1e24c786e47f15a48a27b5c072246e1171516d33d9271b142b5c134354f08c244941eff9eb3f2b6da067438a25a2a957a1928c74d021b0c58f590be4ec7abb6c5f6726f3bc96502a995)
(pk 9 28 0x5f9fc54b733db5c5a20b0da15a6c223e4984dba532fcaaf2ca3c3146725a50c4a19b9316165eac8f68ad51f7290eede77edcd0875664b4e532bcd3874c62d385194da63fe6f53086ef4d746594c3e8f09fa65f23d2a15521636ef9a1d69b4a94dd09f586f64798aae47ce9862b02444aaf17e4d9d77b8a8764be60b67b8d851ed34286d774616e2dc2eecc477a95ad4fea947c4b1e86cf596d8c604c33a18ba4ae632fd0aa349434719ff3fc93742b61ae2e3a95da53eed8675da5874dba8b541ef5c1e2ae2a3721a1b42b4d851f266f871edc7287b6f990e5dd4c57b5611385cb28b0932a04bb0ac089d262ba53385ebd9e6f825718ecdbf0abd7b2b72dca2754e74079955653cfab572c6615ab8867592f28d4589c2f1e17fdda4aac2e68aca3c88e794a10fa864f1f44c4e2c95679949d939a24aa219e56443d4315409e8647df33854ff09679fde4b5a337d1e6db2a04b2c4f10b077ab9149af313282c23c6e594f40ad5531985f4c221385fb)))))))
(br 177
(br 111
(br 146
(pk 7 21 0x72873d575edf32bb1a69e8142d5548e3d31445b623a185c73b9238c696a635b118cde18abd387a5baba6aa6052385d550fc86244b98845ac95d44380b48e4b995b713ccd5dca39a18e58aaa19d4c4b98a1fec9bf4bf30e726f9946284b8b042507c2462b3e088a2cb78f)
(br 134
(pk 6 19 0x12eea4ee84ce68153afb12ed611dcf4c471180a45ff4112edb4a251726a18c8e689208970b8c52184b64d6737b3e23d38978f31)
(br 118
(pk 8 22 0x698c573be62dd85c5ba181f8dc5d5902e2c579d65c57dbc6605c08e76c742e767ab89015880a8b15dfce4c51a650bfd80da98168b7511c0b7f40c902e9ad75ed743140d2a45b98aba7b859de7702f2edf02f09ae5721a49980bf62bf2c0b5932b4975174f447d3329ba1347d530ba3d280a925954c2e4318a4769f382e1e7882c7bcee401e4e7b3289e78709aa4b2d2c2a990c6fdcb39814b9dee73f989c82c8e811bf251f2041da7fe6b)
(br 154
(pk 9 32 0x162b2e7537da40a813dccdfd6365cb72fd5ae76b9d5e54eb50cdc866722b1b0c59a0d859766f0661be485e0562bd1e5e637e6c47db84e9b9eaaaa985d35ae0b548568618ad602ab837c7ee0ddc57a2799473ce172effe0d8df6a77fe535a5de7f4a2c87ea52dcec5b8f0e474fde040239c1657714b74588c1d8dbb8b700895bfaef02dc6516febbc01cb8e73d65cd6133aaac6c96ec0bc981129ef9214df1e7886286631524b71b73be0d4d34e2caee5b98f43f835cea93a83702491586f054d5a86f00a376dc4e2bbd8f3921b36256fe8cc33733ddde0e0d9dc0373d9651d958e27ae29764ac0e4d170ae6b1b15fc9bc52b7f00bbd741e653ed5971da4aa65739a9dca665d9ca5046fe378e7bb7a40826ca795dfd6dcfeffb2e3f5aa0e365a23814ae9273d57f5d1aa77330bc58e7729273038e6685cea498112ab8e71667b2ebd0078a3d2583b65a9aaee37bbc7f07c20c65dab89d027fbd817372c8d8f4fea9a0a51ea18958b26f2f6e493de23ec66513975ce722567f1faee3145b91fbd8def17193940b64df2c8fd6dc1a2c87eadf6f1763631505ac7a0129fed16fe8d757739f)
(pk 8 31 0x14f49314684bbcf3394585dff2396e00163e568a6bbd646dbc96ee7762ca1866654a09fb650af6d17fc876dc4e6b45bc85da7cb36eaa18b6c8ebb3d7799d4cab753960457b51fcaf3a04666816f8b33e24814cae84aedbc6f3d5aaedcc6c7f851742c8b0ffcab3851e14e160539205fd0a576dce9dc231bda53486472523c4cc2f7205b64e1da859e31a05be8dc591b5a9e8c55dc1)))))
(br 183
(pk 8 25 0x7184bd2059dcdcfbf097899d1aad490b9d43fc2408d8257493e44bad43c73cf22db242174470f4b88489ae61315053553678493886541f8884d86a757b8d5349b2198dff4eb3c0fde9e20f53aa6ce27a75a5c617578cf6d28a98ff2ea2c873a254b9ce7d1e621e2279f19f9b8f3de748fe53bbc88e9493f327e4d02d35d88777ef133e7c95e40a154233bb4c4ebb40fd8e6862ca5c4fc1675a8daa73190d2564c530910c55d310b)
(br 84
(pk 9 30 0x5a199731bb73a372ec491499f8745a0436cace5c6a9addb797e17359023f1fc2627790945b8c1e810baa61b21cf9d457732743f34dcd3e5b97f5e3492cf942f2450978abc4e2a2bb962a7ae554d77cbf5ec3e34e746d1acd93aea3a8adeae12e534863a87f026992a3934642d1baed1706a4944ebbe2b92cfaaaa99b705dec579a05a39470526ca61721886d366702a3cbaf10b82dcfa634c14c390d77c4e9f05d443b9b879abafc7f3d4d0ecff5e0b72f915c02813981b951a372b498ce751d793f335aa4c43a8f4c9f378f5ee3d2b9100502737269ed26730053e33fb048cef6f39af6ef47de4ef7603c88fc3922133989e9f49802bb13abde5b79adf6099ea57285cbfc2355fdcacb8de6b4154d341605c79bec28139802bb8b4b9764b90d05ce39af6a98e21dcdccc469d904c4eaf42479b9877348d9373b59be3a8bbec0e1f8025bb4882f425b556f2fb0fdcac339b49dd9c1247396ae8255babc9047e2393c27a515c22ed5d1f2dc3f73a35fd4ddf6aa9d5530b876c4ee9a22e521c797ee321)
(br 75
(br 201
(pk 8 28 0x8f1533db72ca7050d9be71b98ae243372b572974bb222b98a579385ca318a6f8890a0aa6751ce04213f88a390247430fb57af228bf419361b9dcb3291c236a626b7285c42434a2b929044ea9a4d7a05e42e4318a051d9667cbb6d23a9d5ed93aa4a4df6632c8576fc120d18bae657c08aebf0b0ea4adf1f8f4e5a30ae9505b486761f877b62b8991ca725331cda8f604e61ae9d5efeb54f1db0fd372c915e502ce238b8db175398a1eb685cec84471085c1657770ae42594154c6f5a9d51f0bb9462a055e1fc782e7a5edca0648fb57239ca04869b82c267a4a4421116f9df929dc168d4fa6e4354cea1f9cd86da92672cb942eba97)
(br 228
(pk 8 33 0x2ac9ffb3923a04665b87c22b99beb20947c22f48e37ad5e6ec72334fa050c39c9678c52e9d56a47408cd767326115cd3bca2d4cae5679ac8a4d28bb572193902229f253a8fc15d9cb3de229fb9d4f46298673430fc769d49db00b1e4340a9d3ec603f4ebf4a7f03455240a0dceebbea9becf51a752191ce69bb948a2c8eabb793a7a51ff94593143b9273720087e3db56da043b226f844760746a7c86bb5a87e5939a4b691dcaba2e81ba5670274f1625458ee45cb1e970f7d8caea33b1547a2d1f79728026708ee6576512e6f0ec7e23910deea39891cccfb6c321)
(pk 8 35 0xefc453eef7fde47fb0d5e954eb88b79d71ab833229d23b0de4bf4dddfc967aed1a7535aa6590675709cea4aec8f042e817390c4a920b0bae243b3cae5d4eb912fb712e3f0158844481657732095d34eecf31187b8b9d53390915dccea423aa2c25e2811adcd244a2e19a4b11d59e8b095d9acc488e6866d195290a3c7a40b99e64a8f5d974ceb5139c84e0549aef3c92970b0fe48e74674992ef9b2b1c59f1e4e89722ba25f2a8dbc9a4be6e5988cb40cb2b00445e632cfbfa23ebda6fe99608ab618ec9488463f7628cfe6577e7b9ca5db38c9fb3888464975c648afe802b567a3ef26601f6c44849d7357fb)))
(br 66
(br 201
(pk 9 40 0x2ff6dfd0ad972b7b2b66da663139e600987059bec35dabc36079ceae0b2390e22454b8e74bae81ea731411bdc7a0433408b844482e8b05c3c6282dd57100adbae2aef9908ae15c5bd2e37bbd716dc0a5ff2dc68d7fd9ee76184cb2174a1c88566a611625397b8b319a70e7c18ef60b3a12e5415b0e92e623a7c0a4ab893a8108c942e0854dca5db7028c54ea7d04c5864a3f125cc47f1ab842bf3a8bf69a513aae81ad116a6109512b8c2c573142e0a8c5ad10911b3b71082f16a2c62867924f09e5bc2de94216154d26ec72544a3b7296416d2811123ad4fe3146617458da5c0dac89e9d1f897253bd173a739f068168fa183f999c81de2a771a755e6fa3c44075d25d5db45457272c8c6ec572109188ad3e8d3a82b910592176787e38d5e0aa67898c0902862e99f04ca9f0b274c64325cb22173fb)
(pk 9 30 0x66a719cb7e36fd5738e7473724b9714e93b947a42cf4696502a985c630b05686029112e73750ce21f990e3c39accf83a82d9d16db4d9d678a8499608e643414f93e97478fc3e60d714c5c615bfeae822772994b2bb110fd530b8667f4b8ff3e10e793e16434a034e69f71a740b17b7cf6e677913c14e39f2bdcd5c62b23998f29022e05c1922e21f90c94fecf4f964e7f613edc4a8e2c88a3d3e270b1cc4e92ea06dd41b41051664aa67d8598889f6861f81e579f1f6ca62273ab9d9e54ba0ff6e54caee73a7aa723d9c265d07b9d9e8b23a488ce89cc424b21754d764319e04eab56dfa124951499d2c956ad1544e4a72e59f73e473aa359e13738490c2edbaeef632b3c4dbb2c8290ce67dd4d261f908957e12bd5787e2f6055721dd0917d946e4b22a3981198af3e8f15c44b2fb8f8367f7fc0ee7150bb48fd6aa7d461fa3fc9cc2bb39097e4f9cc2257e283f1109929e90b6e272fc2f842cb9c5810decbb5b8db9c8faf39977852639224747e390d88a3d645bae8e49c2dd5e7cbdc59b710816a1459cd044e9ffb02d7e7697d3))
(br 48
(pk 9 32 0xf4719f25cdff54c9302409d48a08ea3f619ade4c482941fcf88f3a431524a7d3ab54088a4c94ba13b11dfc139e7859257e123a909ce0b02c464886ba126b1adcd3a07cfb3c3b5ec4485046dc7e3d1e914b9b7731e7263def413bd29f62e398550c84bfc2109282fc806c954454d6b54eb9df3316784975fdc8c2540a8f2ea5fadb18a4b8841e4a72dac4abf129accd24494bb2e4769df30cf6d466dc9cc602afc65eede60d83f54dbe30c60b3a23f3f04335d9094e62dec6dbd1db6b2b65c24df6147abc7f5d6788ff9ce8a98c63c313ad4e66d9109d2e03eb64bca0873f985894efc8dd8f4f10b9ffb5711c3f358abcb4a8d152be9ce5f897b9a69b728b09becbf2c87e756dc4547016a639e7015942e0b994bf0b4b847ab91d94f5c509b9d5313b6e43113ace88e1fe7857a4d5c1e759d46ebb3925e088e73022047e244b82de48e752fce55fa8b67a04c53735a0b6e028bc92a6e32395d861f9e88e0abb7330aa6622ada6109bec0e1222ae02e789564651f8afe5b716585cc72ea0de921d3)
(pk 8 30 0x27c93572e88ad4694a3f4d0b90c9f1cb13584e0475db93b244eab8582a7c6f3b914ead56dcdf0597e434101436cbb9c86db8a89c89ce22e405a57391de2728710ffa1d9dd247eb56ed4e3954c7e27de9fd9c7f931d45c9f57e8abfa0b5d89cce6fac81f020dc79e5a42e417b84e78b4b925267db1090fce4ae4b9eb98654a2682697bb617d8248abb9c05751aea63bc9867a42261cd68d6ddce650baa64b9e3bac8ae3652e66e62530e2a12da3f21)))))))
(br 171
(br 137
(pk 8 27 0x3dd799cd57f03596d54ad4548e572ececd35e57bd3a9117e753d21a5ba6e1b3ada60b53d5503dac43a4722434fc0b68d7bc4236a333acbf31426e8616c5023ab967990e06928d40b4dae620b0bfd8af3a8511c67530ec7ab56d5fe37abc86b3c6291c3d0ad10daee4dca6b81a8dde1194e8ef1672e00f2ed859afd201e7b1b36eaa038ccf3518e2a780d5faa69751cbb6d34ec99afef8eaf50a3d1ddd9cb6a6fb980d36d867a79d4aa28743d971b503428dbab914090d0d9d6d368aa60b05d64d6629457b9b5e7c10fbc7eabcdf4d0db45a66b811aed618bb6ab1533abcb2da3f46f6ab4d6ae60f618d14307b6b4cd6271518a1b221f7024e0f35a5204eb531b5cf6e6193428e73e3f)
(br 117
(br 146
(pk 7 24 0xd6852ee4c777b955155cb0b777675bf1ff9586cf055cde85c4762d90afa6da62172fd4282a988869acb9b6446e9b595d05533df152ca1862a348a5c3991c765ff14455aa98934d76cf0abd00445d436b5b9be66257db8a11d486515fecf55a15b777b65b58647311f886825ba3476cf313aa5)
(pk 9 29 0x32e7f6aa7c944bf92dc157be39a4cf81dfcd7498b593cb94e22cf79ee12cf27de9b266619d95c3f9e92c991ceb1bc46b38ce4ee28fd3dc7f129304733590caf16579d802e59de51da6a04c4d672f146f3dcf425aaa9a49f44ba1a0bfa9f2dd9e577712e1d673238518d414d597ccbf450f67a576b98a03b8d7321aa5868aaf72bfe7a4948c3da14c34a729995cfacf1c6ec00efeb2e6fea09ee12bb12e6f1d93eeecf3d2b83002033ca314e6cf093d2b8ced436e862716769d662816a91db4c9699b668b3b78b237cc53eaa6dbd34a1435f63d4a57aba1597408951a0b24cdccba1843cb9f58715de6759f60682c43499bede0ef8a629ff5913a5c10cc54b84e16a995db5a654819d0171ad64434a39240d0d869a7a2a16e542b2ea998becd657251711b045098a06dba6881fb626bd4c7dda399507a0dcc2ab65b53503a625d9b6d414ebedb76ba18c45cd9166067c7591dcaf9b4db41781c3087314dbd0d717cd029d3585d76fb31222a66b4b988f6088818edb4b294e561b4c44942f0a6dc2eda4a839e3f))
(br 152
(pk 8 27 0x2bc82af2074b6ead399e9463b7f19eac0dc1e873a3bcf69d242e43036faaa5198a0b1e8daf6e320d8365dae2ad2936a2fd0dc3bf7cd37fbfa03819bc4903af61dadc3718a596bd781bc98021e8d83dfd07d169365cb2df00dbe3bf265fedde970d9a73d49a05fdc95fd56852b9be677f40177998a75eca7578db2e33096b9d818cedf4fd0aef3be2c55f776037452b83c1ec18e7f606e165383c1628b0c543d9d6bfdde574286eecd32657bd409be1be97670bbb81e11da754cdf2a43d2e2506937a85086f462f78941f7da4f48b7af34dcc4a73596b8a8971df9f0c37abe742e05dec08fc7ac318a593faaaa982c6677cf)
(br 185
(pk 0 0 0x0)
(br 134
(pk 7 21 0x2183cdf0aa1b5188a3369674e952761e9de1a9c2e620471ef6d9c374ac8ea935a4dde6728d2e170d89721ad40ec34d82a982e50b92321b440e4761b36df4ebd1ee91e99c083367da03552594e85f6ecf398c5)
(br 157
(pk 8 31 0x1b697112298ca7ee0dc4bbd06631bcf70adb4227aee7f77cdfd26b153f619b64b8552841f698de930b989fed44ba49319897908a7e129372ac51bda44e0199b9ac8eb1ba1ec8ec3bb4985da685796708d78ce2c9eb45ca434942ec39293139cdbe1dde46f3966921c9064921b9a7e19bdc1ec36d5a99c4e9749ae21731091b3940d3e9cc4beb9b61e25d312d4c2e629fbcd18e61b9d0cdac6906a348aaaaa6d3218dfb96da9d5c4244e632770da261bf88e0e51dac1)
(br 182
(pk 7 27 0x186a9690377e7eb0c0e7701f28761e0091a21a946ca3af9245114b88461c97b8a961b4a5e7eb51244bdee8c66ce0accea35442eb8b693845be25f5c34ceb54496b491552ffa512879760c232774b897d730d52d6f006d48ef4a3314111299d6069761cd7da7424fb73)
(pk 9 36 0x33603cbd83d2ede49be75b5c429b8f5d4251bd301ae589da6d76ea5c4406be915347d2573b65348a27f17ccccfe6de9c4e25b88976e876f2d2b8d78880dfb05642773d3abe64537da67d92e5f9f32fc361b696f6757dc9db9f3211174c3cdbeb867757d34e081692f8a6ab895279e12edfa215769be6754912f88af9e076b0249dac88a5c1eab6469f8566f855229b767036910b3d6a95527da986db0e5faaae519d1a156a7581887649d606e5b368557ad6f69bb3c017d96553359bed311172a476c366cfa5954da69af19d085894e4b946f1699bef9aaaaf145a55a0d2dcfa75867cee61289bbece675c9069dd2e51ffc330721dae0f10be6128340e37ed707be6ff9dc7fcb74b52ae7d0ed345c253b9d1fd57d2b537d9e1e324cc8ed394da97470035ba476961abd510f67d9ba5caea7310b98a1d83c44a773123389b9a41a769a770bd9db4a5ea4a1176334bd3b3c5906759239839be3dc88974701dac0348a9cc522952421728d894624933b1a578e503bf8feeeb52773d3f04bbf98d29d8594b7654d0ed7a30b818c5110b))))))))
(br 146
(pk 6 24 0xcfb655fd659754cb710dcde505b7c2ad73b4c476316ff66b2fc43ab079884a8d351e57)
(br 186
(br 134
(pk 5 22 0x5b90e9743a8eb888f0cbe675018f6d154b3d740624d66df262ffa0a8d1e9f)
(br 178
(pk 5 14 0x7bcdb41e8656a8f7584b9c36475c534c5f3)
(pk 9 33 0x34b8b99b0ae2e1590e6616eae3db3c865f44793db40dd479d7bc8f444480ee2ba4980d7eaff98cac8859b6738148eae0bbb2ed3467461f3e75597e2e456d53d482a2e5f8dfb8d9e6e9ad9b6d01a3bca2dff090f61e0442d2e3315432daffa2de4d6ef6931ab4bf67ae2936f9849d5d636d1e35531d5880ba3b0c55b5e516865342b11a8e0f9ba5cc5c6d72fd46334312e0b77f6ca2c5c02c3a0697338bb3c0dbd80aea565a865941b61c261879be2bb576d1f6a230f5e364fada8f13cc6ad2fd530f7284de352110dac83b374ba5fb6f54abe88ce073721822052180d52d917365be7d2842cffc6d761bf469f43d5e9745a3956da472183c49ac1dcea15942add94bb498d34d65f84aecceffbac221e81aba6775a4d9ba2798de22eed2fd56a30b08f187f4b9d74f245b9d5dec309f5c438eaf60b28e0cead721d1aaf6d45a5c26f11d75a6b315588654475716e6b1f52e9262f334bfc201b360b0added152b0f6d55d4583dd79bedad2634d5c423addf59e4dd17c62c8b2976562a8701b0c68b23668d18bad66daed88baaea773b981be74dc55c6c2da7f0ae5145a4aac8d5af1468a9ba1355bbdb5537191486929badd9e120f9f)))
(br 158
(pk 7 22 0xc261815c556ad36516336da5d1a2cfd9ac0b1606130184a381d869301b11841ae985ea9c076a2c9996bb621d2f3462ce31cf11f4d3e4e848b384c3ca7d00f6d8bc4e36730a1a6dc9a7d4e2ca5c36cf9249e7)
(br 134
(pk 7 28 0x3fe9781624ea9b0d84b76984f6a1a6f49c18868ea74ada61c7a7c34c9d2e9f313ba3e08db1442640938144f54cb76d23bfe9674d29fa9d8647e73c5f4d6d957802bd4a0323c14793f3a3d622ea048878a8ced76d8934c0f82ea25cf04cd79)
(br 154
(pk 8 30 0xba088670325cb47d0481bb24a3ed34a16f248fa44a47789f5a7ff12829ac3c78aeb4c089e78bba4da9d1f924aad21966cfa22936ad54c9c81d91dd0c0fd32a524f73c41da643ff84f410507d227773beab5398cca27f122b65cb029ac562e8cc4a87ce0c05067e20f37c2e8e8d6d01f02d95d03dddce6bb5151872086e04672703b445486e723d781bc1aed6ac3694be44a0f6d6bb0c7eb55fd7db2eef739654e639f02725536ca0c78470817c316175e5a2aef3193965e2d953aed6ada7708fdd97419dda5a6da8e4dc964844bb1e1145e15799c2c8105cd)
(pk 8 28 0xaa08f4816d4711f633d6cb68f50c070218e051d840c8ed28fc16d4085513e2da73a1ee13384605a5175e8dc67b1aaccb26162cdd805475d19879698f8db272b2ae246ab7bcaa21544f3394f9e09068de75a65d5dc7b9c2de549391cbf21888ccba1740a504c3cc204859102e3c825479c9b0c075d19b1128f605d42eaaaad5597e63693121c1ee289e273385d5381db045e14f96fd531e9b93f4e0f23c3694af1303f0e0b6c828f3a37dd4ba335d8ff4d9210cc2498f2059c2d4ed720a50a9a58cf5b5f369e798455d40b2718d84b20c4fb0c18b9d07817344aba33206edb605fb))))))))))
(br 186
(br 137
(br 134
(br 158
(pk 7 30 0x16e275542b5bb0e8e8aeeefeb0db2d5358efe439db9b9f6871e41a9ec237bea34fc547eabc6bb51f7e52c8590f8277cfedb66d89c15aba5c27591cf4237e7eb71650e2cb6c1ff7c5b9670897af04b5b9488ee59670574b9f50ea375590e6b2c91317911c1a64f4e5cad7093b01f36c19d6d94fdc8b255a643b0c57119ac235ee579d24f92ed3778b722d29333b6d47eb)
(br 195
(pk 4 14 0x11d9cc40d1f478edf6ad55b4a6a8c8699)
(br 176
(pk 5 26 0x1eb1137d959adf66721aadde8f67ad51f3d6db940d37045dcf4abc9d64d72996d6909)
(br 104
(pk 5 16 0x12e8ed13dd1f47b49eb0aa606065327d157939)
(br 184
(pk 3 3 0x1ccf83f5)
(br 83
(pk 7 27 0x1e533fa0f9a6b7397d26f590e9f85da5dc93256db03f5ea357329be9b666037275329b3877f2452ca7e0f122bda8ae6c837ae105be9a7e335705fa672968afc64771737c5bfa90e2de6ef5abcd65934d5e721f26be9112e69adda21eceb05c4bd4df49b15dcbbc04adf676cc38d36d9c3b055a91b96f843b7a85c5f430968d78aed375097d37d47)
(pk 9 31 0x47db625c51c31cface711ad4ce1da1d9e479127dac4e136d4c9e9dc25de0f36c76f5937226fb4c7e81fa88971ed35a2218334d5feac2cf093947692b48703ca8ad5bbc81ffd4747fa4db4591fccf315a1fd095a43b903ebd9e7b703e7c4e698451c3310c7b13ae2d213e4637e43b92b5d439430f1cafff27d8296a0148e98ccc8c26d27556b2b7a8ad09add91a4db7fdfcde59e8f951918dfdedb5fd79855f627db82778ade7d142f1f3efd3e8dc3648c7ebfa7980230c8b947db423d0addb64d568790ed911e0fc845b6fe87b475a2f59f88ebda5cd3939b93e17f3a648a0753f7888b58d30bccc0eb2b7390defdc919e60376cb515c64ea6fb9c0ebd23a1f1dc3c8a4db60dd8e97a4c9707d1e877a844ed1f338fd67bcfbea30883edbaf3b8cf4c1e8740e11ba14fcbde954bd51f47ad4cecf1d8197bdb01f8ea7e43038469fd9246fe8770ff9498021c916d8ede4ca2779a8d5e2e036769f2dd2e9326b9153bf3c0f670456fa44bf9478ea727ba3e8f797f4f5b781b7d47eb57)))))))
(br 154
(br 166
(br 94
(pk 7 26 0xd3cee6fa4c2b46ebb1ff442607945de7a8361f03a7d371ff443d9bebbf581e11170280f237b35193c55aef54a2bd1fcd3474399b21d0ca7c9b9381f682ef507da2ef519bfb782f1f05fca3c3fadc472b0ee46ff046f606febd24dc4e43b6f03fd85ec5df6b7db1eb0f696db3823ebc26b)
(pk 9 27 0x34c3cf28710ee6c8c160687a777f1eed83ca7b5f17c9a87f501b37fb28e79115ffc42dc6c1bbd84cc3856d3920591dd4d902b29bc48e1597e335d90f9c19ce0653da3e933b0fd3dc20311f5723474d7f1ef936ddc261ecd3f7cf18fefc332389f09d5ea0f1fe3f9da8cbd996480ceaad0b46e2e0dcfc1b49bec1d08ed2ef614fc1ef25fbd60087b7f51e2e7a542f6b735b365e0b46e9fb6c872476a06fd6ce10d5ec7ff537e8dcad2a38bc4ea9a36ef62b05be98568a33056e6865eb8e8160a5ec4f3745105b6c30ed3d8ff09cd2f7b215add5a8644ef57acea2e2f69bf7ead7ab36055497d26ceada1589c5bcfc1c2393af65f34e6aa2158151b8a82ecd8e31dfee742bd83a34f3615aa50ebd4ea8655a270b8343c7bf39cd2f82cefd1d514327ae6cd99fa4dab4cd82fa1115d5b41901b65377dede2ad546682bf52f81d5582cf1cdb6c926e755ec4ff61503e6a83eb705dec26daad7ac769b8660df61e04fbda7e2a3fc5c6855a1b5444e0566debe734c5e02e46473d79b3ab9ce6fb4391))
(br 165
(pk 8 25 0x57a4dd782da692e73e9db8a65151159b19912be4cdbbb004d6d10d8bc778f9b7eb05bf14bead15db28526af01d64711b2545c2dfa26d8d1f5e79c2cd7cf9df964bcaf17b59cae71b7f199f737eff698377ac0d3ade28f9343e7525a1fc88bbfabb7381b87edfe4b4765971946e1eceae72ff170020e8fadcbfd26d0e14ac6eff5df93c82c6fc7db67f7706229df835fe8f9d4ce2727f9cf2c8d0e9f9ddb63c45b51ab5efe9d6bb110ffe576ee4dbfccec35aa7e756d23e1)
(pk 9 29 0xdc92a5f76c3e1eda4322f13ed7c2b9181eeb688eb39cdd85a68f23d9c9f456b9944eb53f90e72f9134f76d76591f6ff4784c5113b366510ed6223feb9d6d3219885c1e0c633f17b9c7f688f322d512b37c233dd0e87e8feb26991646766c8047fbfc7fef126b2c2312279bb8c6d4738f8c2b3ca6139d65ca37c7e81ad73dc6cb747caaec1df3b6a6e068a2d96b89eefaf0a8f62f34de84521c2efe5b8a82983da3e86335d801b507b67db0ce92b7156986da2c2eb06fa3f7f87ebfadd3707bef067b5bf7e256fea959a794f3998746ee322b03525840a9bbd0057613cffb637d65eb068e0b8d75e7acacbfcf451314dc0e7baa2591d5b5d63b65609c3c51d2443be57d8ee3d847440f8f9b7cb5c619146b5d26bb050c6b113d1ba4abd644e9f3d1785f08463c02a3b64fb8457fbb9aea7aed3e6b3bf0097f9442395879acc6e2ff75b5cbecf623bb9426b1dea4bfe7de4863602a7e3c27ab3641bbbd7fab5525f21aad5335b98311dca7730acb38d3223d4751aecfb99de4622386d47311d8aa69f3650c2f839b85c07aeab36d68a88f24065eaf7f0b)))
(br 118
(br 158
(pk 8 23 0x5a96ad65901c7a1181dbe63371663a00ad3cdf54f5fd600776df0b165a35eb554d6e3ac86a969aac0e347f39db0191da57ea2c9be87116d789cb71872185a375c454fa052bb9443c6aa61f1c4dfb3633699877f75c40d1ef79883dbb5baa6af6fa370ec06d3e3a16ec2d3f48862dff0e3af48a2a998bd63434fbf5b9fd9590d1a3fcee3b46ea98e6bc3e3d2d7ecd27e856a983207b1fa7a2b3703ae840bb634f4d26d4d5ef32af94a99eed514d86cf9b7caf69e9a59f580d6b45)
(br 195
(pk 5 13 0x9d8faccac3c7669b6b93f8eb1da38e459477ad760c72476e858cde2e74d)
(br 155
(pk 6 19 0x2f29e924e88583e64794c9c516d977b28740fb945bd7aa607f62a748a2db7d8a81d587b34bac93e2e71a42d88f5ca6292865e2058377e3b6daa6e4d933047ea3b978365947)
(br 181
(pk 6 16 0xad432dacf0aed8ecb5d26993c32dd50ee8669c2fdbff4bbc6f9ded4778f04e36eb055e50ef5af42c5b90ee9cd21d15097acf5de8e5ecee0c055af383b9f9be0f9e81b93df33)
(br 165
(pk 7 17 0x1cb1bfc19cb95535a8d3d5ddfaec0e8af5e2b8b7a1e68dd57bd60696e2a8d69a28ee1616ad43ada0746aad855373becfe0521c764e72ed88ef13fa296e2a7873dda2e75d9cda96b3f32b6d531fae52f)
(pk 9 32 0x2b472456185994390b43374db32028ac513e61eb574b4ca1edb6288cc0d453ea34a932eb09897ee9939327ad7b72ca61319bc4eb1397c5c1785c4f25aafbdab44e53f9c07b6fd5851434327f6d887a4cae5924fc0d1442f57248ee1f13b6c5c7332f102d0e3361c333d6eef134ed4bd83399a43ada7765314552d3679dfbf3c5fcbeaf03aad875a2c8d521edb4e7a11d08b90d9e3fcab6c43bb3cc36f59b44572775d8a21605a69231fef5abd4f57048302df33232b4a6397581fe72f7320eb69bd85c905d94db551ca65f56e018dff589c76167d72854544bc6fd5cfa05835861580d1c89c7f8159b573bf75b9c5fa13d734173642cfa05c2cfae5cadb61c43da69bd68702c875fba4a395fbd4c4507ea1fad88e59e0bd6f6a929903fd80b78b9d5dac17ddc9c0ed547b09fcd3c76e57ac7ad7616773d6b2e5ef1c8f605831beeb0ee16070b9a7cc99590cd96cc8a80d64db527dc7f92396f9d61ecefa45bad7ecb5618d3c15a4ef340ae997fb9b5347365a8b7d17f036197cbc1bf6a1ecbdeb5d9de6fb68580d64171beef5443d85dfec354d251c5b9c89f6c1b6337))))))
(br 86
(pk 5 15 0x35b9814434f858eccf7264d4383c0b6701e780e3d6aaf10f94bf49)
(pk 9 29 0xef59691d8599f9a03d708cce008e5ef0b3b3a40d1f317a9eb7798be67d9a57c32a99ebe840cd65aba556d17a9f4af9f77b58629ab2fc39a7c99ea8685652b69779f40236695bd7efbf8d6af6f8d70b54f0cdbdead402c1bbc8e28b69ba6b6961b09f3cf65fa26c0e6ea7cc3becd63fcdc7ff1195adc16fb336bf23b2853dee1efc16fda7bd2684c8f7f88fde0daaf7ce77f09ad87d08febd97e53ca8d37acd8a6c5bc6ed2a30f6334ddea3cadf0af76a07c0d56da050f26e773d7936f65cf02efe4700b06c8dffbf796908d8679333f53f2f1845be7b61a3a0f173d005b79adf68f67bfb87b6899e4c91877834fa8d3f0059e11b69fdaa0734f33d8b85a4cb74dccef31dbd6ae14f5723b9dae0f3154dca3bf037f44e65779e632add5122abb95530f9df5e670181fecfa23e6a87d5c0e7d4dd32799940d5554db4b2e56b98d48aeaf72729cabdae3d80dd6579cd868f9893f2455ca67f53a1032f03499ab81c1b5d262bbcd537f1d8a9f5ef87b51abce57b079d662e57a02abd533d313eb945e2aea35de91db55ebdb947e964e4f9fd9d6777adaed85747c0b7adb06a99364c3f70826bcdbe54fc0b8f1536d9c7b9eb549bb)))))
(br 127
(br 146
(pk 7 23 0xed4f178fef50d169f43be561339e66fd93554623b1f83cd33d824dcf10c7a0ddde6fb3da336bc9a01157320aa6afffb4dc76c59e8e9154c3d57c90795e973e889257d3249ef08e7b9c1ec972fd7705562f0fdd45f92e0ceb)
(br 134
(pk 9 30 0xd36f9e8ecbe43bc53f46b8ce32f18e16d3cb759b05d2e3305ccf3e17890ec970615225a87cdf5b8f7fad50782dcec3eb5431b7f18051f0efc99c1ed3cdcf0a75b9507b6bdffee2d43ee369a3e1b064fb67d5876e3c20046de4e9faf67b0ad6a798192de4fd0e34e0dec2e19edef1ad59f1d0df61af6b1dc7ad705ced1f0ae684aff9317d7fa08ed373580e5f1b0983368e327568f1a0b0bd35a8daaf24745d1f656a7037065e1534c1f4fcf3035b81d1f1d849acf7e375fecf579117cd34535844a9d57b7390ed70b9e3374b8cf3c9d92b5199d5e0656f66c8abfc2447d6ae0887b5799f04f707ad53edaee071d67e670309ef1ab341f7954b44918cc3dad40b9dbba3e3ee33cf33d641e3cbd66cf93794cf674fc3b4ca6aff47c1bb95a21db3ad50c1ed87bc6209430fa774ac66e5227927e451f08d3e0751a0b5c3db8dca5ecb)
(br 154
(pk 9 28 0x1fc36b73d61475761d8bdfa8d8153ed35d8021dbbcf57faed6e0d97c1c5f5f9eb041b68eb1f42febf64745f07ce191c9468897c2c55b5369c92e72fba9347de713d1a5f6b364bf55b68ab950c69ebfc9baa2f88ccc0e1bbfaff1b0fdf7c54ee9f8ec074e2fd9c3d1b4dc4f07d3f228ada8b7030affa3fe16d2d41dcd229a606afb9c541197adc8717e9c5bed0beff47c882e7b263c57da62ada0b6b26ebffec3fadcd36b7a83ed1157d93f22c2633d3bd794e3dbfdd45f26d3ddab853bd54abb0c262aa9b6b94eb3aa0eb81b5f1add42ee74d6111623d40dca6d0b37cf71bcbc86759d4005fdcabfd05ea1eceb498abd3b84def97fe14fc633b5dc58789d62aca4fd6e37e756df545a4c82f35c419abd167566d26cdd6df59b8be5e3dff3351a03156b0382e073e0bf3a9dae43113159)
(br 118
(pk 9 33 0x6269bbc5bcd658ff1959377f719ad4f26bcef8fad4165fc5ff56184d8bd3d1d2ddce759eb347faaa5e35f2c32433acbea721dcef9b4d5a6ebbf0ac514ca3e3fd5502abd1d2dcd613492a17b7c4e2ff921e0efedd47f0667b2b07e9daac54ee8f8b7ef00e9df4fd57eb37c47dfd9e9f9ddf3218df9780e4e34f9b85e2189cee8f9eed51dbdf1787f3d893eb07ebc14f7c7c383301e99d3774d1eaee11a9d56be07679f71be0d6eafb502f21da9fd6ef7eef4f7f7347bc3e1db73ec19cd8050a6fd6d3d1f03f6a7f87ff5dfe10c3e9badf85ca7819ddef8bc4f1b8af12daa717a7e2a8faffbb1fd5ebb6b3bcad16f9eddc235fecf34f034fd571d61ab82f622d66fabbcdd56abc1e2789ceb531ebab1789d3f32b6b7cca74fc7eabc990bd7d3703e1f6a2192b3117fd6c37717fb361f8dc621ec0efe610bdfccf265ffbda79de0fc90a97ddead13ad4253f5fec3bb01ddf8303cc7940faed1d3b0b)
(pk 7 22 0x1bf3445cbef4abd53f08dae750590dce0faff1d51f7a3d071e25dafbd413ae8f1817d307dfc4fcfffd0d94f66d855682056781c7b618050761318c68ac305b8c83ddab44233dcdf71a7e5f47f545ff904eda6521dfd49fd9b63a6b2fcb707c3daff5ad399e1ec1f792b6084c0bfeb699ef36ab0c3c07b6f5f0f6d36bfcbfd7ef1363d633cc74b73583)))))
(br 152
(br 134
(pk 8 30 0x8742f9a5156e0d26074553f6b8774e1a60db547360b4d2fd55b6bca8e9dae69ab43c07d080dc9fd4303ec38b7f10ef9c436995018bab80cfb156bade643946a641f789367b3d0bab84d86d700709b63b591c964de03610197b586b6b8370f6ef790ef4b0a1d5455db61707ceb1d6b35e2376def4b71bffd0047bded293611bd37269ad640f83db5b46bcaf4c9cb8f5c3b0edd0a5fa61d32c37beef199eaddc62aa3db730daeb5bbc9dda66c9eab90c43e3738de097d3b6b26b610bb383441cbe0db7bd7be11b546f2c8ec25d643b08c1edb8d56676df5076b2d16d37da5513387b7d8b3b66df1b5c1ecb1c89584b9c1e9f87b01f1947cc653237b6b64345cedb69cb4ec555e25d0cd2df0df6db983c2eda43758afc65bff2a31aa76676df519d97eb)
(br 154
(br 111
(pk 7 25 0x1b27b59f4860dde74879a79d769fba08eb93673ed9cc7649b92f114edd49b1beeee406ee67f3d5d8e68fed80dd0d5a7ae4579335ea3d1781edbf4edb3f8389352f583fbc4573837371387eec83ebb77802db218b772821eedb98861e78b1882b70b1be410dfd60ec0f35640db2c90ba9d7c7adcce44f569ee7a7d3185cca78aba482fec5735965eb1de1)
(pk 9 23 0x2c9162b9ac72e74e5390fc65f621d3b4e6a482c9ad64386d65ea7621bee3d4fd3319ce41d26008f5a2d04fa760b77bed26008b8a95b87b358d68a29b67b01e17a2fd31a4d859ccb235d18ae6f117d6bc1b7909e56879cb9c2f8de89d8a8aed39a07b0f922bfd9cee675947eaf473ae2a213d37c8d5a0b413bb29d38123d21b87d65f6396905c581ef683fe4af1646c5c723543703b5d655253fdbd617db17c2e72fb920e6e564cc3ca28cd24596b681d64afea30c7b5e6b3981b4e01e9cabc4230365941a7a9779eb922b8b8edeb46fe6f809fd486e4eb1fce9ebe865047251004f56b591cf784c0b35fea8ad377cd0142e7309a6bfa8ebec0e93329f4010f829ee6b2ca6feb64fa0b00586654dc26a935eb95f240fab9eb1ecf708f2c8dfc2e2b551a76baadb46be707deaae82759841bd675d4e75bd43d9be9f9e90ee5fd6d8020f2f))
(br 190
(pk 8 29 0x55561dd7a2b09a60d556954837d77ea6b3b788b2668a1a030087b3e95baebb9901badea09499fcc6031da77defa8c55048743ada1f33b874eb3d67d79535df6c8b3b75d84c869f487f53d426e6875ac95c9df6e605bcdfa5322f498cbecf6f59ea75b4d16799e81bec0113ede69e13a6964fa6703bb34c9b995f054f08779033eb98dadf9941e6956a3aab319baa36d07b4425b70b49)
(br 86
(pk 4 9 0x2dcbc91a490eaa82d26b7e4159)
(br 210
(pk 8 33 0x43afa64760c619fc2c513298732ab338ec26db4e5bf9a53ca7db36f8f6f0c6db1505014d5dfd653a7bb3bc0ada6343273574cede17b2adf90d45aec0103a3e65b29eb8036bb8c77341416f999673370f997b5d7f84d32e32cedf9b3ac0185edefeee3145569a7584db53265a194349184bcf54e0f8ed7613eda499dc679802b769b00d4f3fb17551c6874d7f4b7005ea6f9e6c2cf3accb3969b69aaa0b5d8bd264c3c42d7d329babf5fdd95b6d76342bbe865a6da32add34eb493932da6e080dd0e927265adf9e6820b69b4db09bfeb0b9f553)
(pk 9 33 0x15e7cc15b7199e66321ce7117a17f6ce8a4db757ee53da5aee3615907c3d9ae875513acc3fac59309d90e0e6b4c3fa2834efaca5faaf9a61d56f16181adb84d1ad929ea969afb982e5e29c0d7c067cc4e0ed85a406bf5343a54c7b1fe8a2a43b986fdae5e1781bd62e30adf4e68438285c3c596d89dd654c0df66e2a7aecf791577e2884d5ad96dc4e7a43965a2cb66c2c80dd8d46bb1140e69be1eceb614fccb9ba4c9bbe8ab5cc387afe06e76c27d3e7eb54ebcaf4dd0e3e75334f8eb985c1e2f99014173554e8b5686c830ba1953cd0501e8cdd9e7983efea4c9361cbc05feee321deb346bd9405134197c548722f45c6cd81564aef5a2d5bf3d7852665179eb659b62e670093223a2ff060a8b6d156dcddfdcc383e48cf307802bb7f47f9cd5e16fb6d33b3384fc6ae594326b8c1e066766cc60ba9f243f84e53bfb0d780267dd9e8d3af5b9a3b6356bc7b475cca7758bd530b83c0dc8fe7420a8b3280c5cf41666cdf6c87499b6011859e7f59af559871cfd67d2bcdadfe3f5348b78be615db3d9bf5332c29f37d456fdb36f480d871bfde935921933ce7243816aa390783e55830b))))))
(br 117
(br 146
(pk 9 29 0xfc0bee7b505c87fb711baa2efdbb7477b9d31fd764f17d0d5a6bb6ccaa413247a6b3fafc7313c262f7584373470245fb72ffd43973113103795fe173abd5463d13c0ea985d25fd04ca6b142ef490b994457c47431cebc39415091de4863f17b4d2e36911cbb4ca1fa189e21cc9ac93ef09873abdb8cbd2a99d430ed6f50fe09a4bf9221a38e67500e21be9124ba9d6dbd4682934580eb22ff417d004c6ed8708b4c0d24efea393f9a7bbd959788e2e1d5c8fc470522e352e1dce6b2e500477b7e2f29ecacca28952477f1117fec4b8fcd3145f313cfe8dc349186e4516c84de2f40f87e222797ccaa91d68fa57f8e624f59cc26a9b2c7f35afd43c51cc28f7e4aaf2d647a6055ec8d1ec7723bc9eedd6185d2ea932867b2d7789d61ca5ccad9317daa5a6e3430fe8e2635d2e4f237e60e5f4eb5d96537008d3145cb94887297af338e7bc4f789eb5a5bb3dc66b9235cc9a662921448be65fb4bbdd46248ca1b2c926b05fd45e1faacbf32e0904973999672434caf95)
(br 134
(pk 9 29 0x33cef4706075d097df6439ad262a17579ae75fea359e75a6e2b80cae1f3952e2ba184fae15fbfd33ec5dc886c4439900106e6f5b4cf59055e5aae30fdc4f5e6f16407d97048e731cc1b959b06fd30ba5c737f4cc5fe176591d0c32c3e752ca4d5fc6065b1dd346e433ccd39324ffb8becac3e03e9bbfa5f7d93a3aaf151bc2e93451cf6b6e568191db49e6b577736818e637d46b079c3822e7a0a6dae55c7ed0caa67af19cd1d0309e9736f008974dcd79b36af68e71adc65be6a9a64d732dcac8b2176dd9ea9996f266788ab69ca649703fa44f01afb5de4d37a4cff42eae6b8b20d5ee33ad0ed44d7a832733a8fbd3555f34d2faa61721b6b6ee4ef054378e81b0dea3b23af4beae3d58b28721f5542e077f865af53acd27771932c5e3b0ac3e06e33a855cd5554d6e69ecdd1d9e6a99cd7f9391d2561fd450fa39b50e03db6b55b2052874da4556e3b833dfef7f42bea8dccad2e8d004c66eaf23a7310c8e1f0f73bb97fd5e97019d8b79faa51b84b90dcbacaf7519bd5645ab6b9469944ad7fb489d533a95ee679b591)
(br 118
(br 209
(pk 9 24 0x4eef11c2d86133ef49c5626b11ea62dc3d8ed7fbd6755789ec12f32ff289a5eb7193a91ccb553b40f6a107bda9709e64798e635d63ac759923a692e4f1503e07b7ab743a3f4767355477a3aa5628332876972a4f31d96e69e3fc3beb04b0d35b532735907b1dd78b711c1b498da8e42b5edae62ad4caff096d7596ffedca07bbfc0fd78bd555ab95968616eab0666d42efc65aa97be750180fbf7be9f9d5e80cea8e09f58fed61fab23dca8ebea7a9eadfaf6d1427991dd6559af957c4595068a2136d1501a393bd6bd9adf604e1f0b2fe909d9602deddbd416e16e57b7d9ad530377e5e5d8df9e9eecd80cb2e6f5cc8e66615625a8abd51d1c4f339817377db36c35dbd60557ab9959d875952f91dea73029f51af585db40c7638a5cf13d2ff5925cb141b3627e5feac31c9ddea06df2ff37fd63fe91df140b196475ed8b0c07418ecd6ad3ecd62aae4fd3)
(br 230
(pk 8 28 0x5bc86b88cdff159ad36d728df84e037fc6fd3f77a934cb47adf5b871fee3cc037677ebfc620fbcefcf66cb5b4e748efcf47b7f77b54f706e38ab99ef4aeed5fdcd312b73ac0d551fe65729d553312f25c698fe95cf65e3d27e3d96ef31e7f8739df13db4f0a999a453d2f7f9c517b9df06718ae5fb73bc97179c41c4df061d79ed55549d454bda42fd327953bb1dc7437da5c816d29aae624bbef0c0701b97bd416f4f1c4e7a61faeb4580e0cdf05bc8b6f8371bdf7fc55de035bdfe7190b7996a2f48e5eb5e579dac871237073dc013cc3d96feb)
(pk 9 30 0x66d46a5d5a7ada6bebbe7dc5082a689db71501c5bdc6e61642fe63304f4bb6e2f17eacdbfab11eb46a5cc5b7179cc4e3d93272f980ac5536dc7ddcd168cbebfee12ee4fb8cc5e0373fb3d60706fe3a0705571c90d1d9baa909bc7bf55a356e5f04ba9d615ad138992adcadd0c0b2fe181f2348661e98866fd6eab6584305b0cbc0c0042c3e759d40b65187aab941904e1617cd1a7a1a4a38935627f510da5de2aaa9d4935621b49caaa2717ad56ff64d62474aef5314b89ff2ad4972b89c8eaf5fe0b8dc627232f19016ac3daaaaf26e181f8dc7f4bbd415ef01c3739005c546f7f87e83f59b29a131c8afa887a49a8e2193aa51b8023bbacf5f58e4ec2f0617b7c0b7509c5e9759171ccc5ad761a41499b51db0d5ce5ca35833298aa67ac4f4b9a6a11ec6aa4d3099ba8d316c951cad5b44f6965343a3b548588dc0dcaa4269f8938a3b2c9badb9eb27818bc0987b4bbdd3f26894736a65d61bf07b1d8585534eb426392affaa65474f6ab0ba69ac3b997d9d64e6d23ba809576d0fabccaa9977ca2a6c6343776aa6289644ead559fd94c2c37f32cbd7)))
(pk 9 28 0x17b54c6f5fec33f87b45138a211794433ac66b2e5041cac9d6868e0591d0e21b5e68860111bb97d26e7d7526e43170728a25a55375945ad4f43db94cb48d2297c3cd6535959fe2da6bb198e2e28bfd47aad426efdde7abe0ba387b29e1fba4c4f414d002c5373eb5d945908e1bac54d396b84c0ef5aecf50c760c060bb29432465aee0de9e0655237aed86d70381605bc4dc75e8c397f6f07bb50ebadffd13f0b2ffd82fea030ba1cbdfdc7f5f85bbfa7f6d4be33dadf54fefd9aef334d0e3d4b978febf1fd2f45bfeb89f7199dc876de5fc98ec4300aec3e17ed0070633de982bfa937ab0c055f1df83fb25cbdb4bf7f79ba488feb5702c757aaa63300534ae72278a97c874ba6525ac6fc68029fa3721aec8751b54fe330de7607f485df17d6710e20fdfe22ddd6e1dd7bc88d4bf28760e4689745f54d1d6d2f28df3cf5a6bbc0e0d643db995e0bd7c73d2755495f04672a27a345f0b02f5b99d7fbdf2fd5d1d533ac15ef23ac85ddc6fabfd633d979e68b07deb4305f8b7324fd6d557ff70b15eb21ddc2637bdfaf5fe7b8cc714fc0e2bc9a2cced51ecd276e53d617f7831cd5e07fd6750093486c404d78f63bfabbc0bf526d707c663881b9476b5bb49e3))))
(br 172
(pk 9 29 0x3cb426f51d8a8bd5a6e7abfd9b779cabcce0d9fc55e26546b94863d07d795257db03cb22bbf97dca152bfd4bfb672ba9ebf62e9717fff2bda2f58206dcbd41e279d5e4db57a3a76fb7d2bc0ff95a7e777ac6c2b4ba3716f72becbf49aec5fe6fd4f55930d0cf57d0edd484799be5fb593477c666c0a9a6554f3c0f02a2d47c0e65238df8aa342ff9a75bbce51bb65f7d9be2e0b893a9962df8c17f5086ff9d46fda612f50bcdccae3cd99d9ea985ffa26faca3e3b3d12e4f16ef3347bd763298795ca8cb25cff0f7bdb769e3db7e33d8bed82f1b80b53097ef2c84b95bfcef7aa380fefdc431267b575bf13c54eec8efe9f767b25ca7a3edf12e591d9e94f5d84996a9c745fe978dcf5fee759b910ff9fdb55d5a8d311cb41443595b7a5c227f5901afd9ee31b36f07865591733b8f943f8da3737dde15e393088f297173f95d373397ed2013bdac11dc88e97146ff6d4d5b90d1f5581d22391b518f7c844edcadbc00afce58b3d4ca24b27aa6b588fa466d2e65005c6c672b384b81c8e3fdca279108dbf31b483e5faa68b2cbfa6b097f1fd53cf2a665932133)
(br 158
(pk 7 18 0x543b4cc49a7f9d0d4c36db395872a7b7ad4ae2c8fcf54d21da61fb59536d9fce5b28b50c83fd3155b9cadb499be00b3ca79e884a9dd88bec9a3f21cdcb52dc0149815ca5afdf79f6591ea29fdca6b1b7ee6e2cb189e2a1b6dad52e678cf6456e00b54db1fb9c0e2b)
(pk 9 32 0xcd8862b26fea21e9823ea2e0569b64bf13c869777e074553713cd115acd3136d33b3c430f31b8c0bb6a4f4c0172aacbf17b4b8ccecf5dbbcc642f990e137227a2adb98c43b2da27856e321c0a650b84d881fb68f52349a3fa6d10579ef23b07fb6670e4c43f22da71eda4c876df5107c7ff5004431b37da443213197ecb019e87e6b71b3cce5fb6bac43990f476632fd9b79d36899c2187fa66772b4484d6a93ac0c482ca2ad552068b71580222cd2347e46bbf0f1ff0c9bfa886a93ac89b6d8fe44ade1f9378b170ca2be74b886bf7190e33697216799c251cdb1f8379678ecee8f9fcef3bb6f26c367b4598daa6d9fa79a959be009d08f98345cdc07f654dedb0def8460379bbc2b498058ea1d9e5e365efb48ed26b731b0d16673f856d321ddffd38eec361787e471388e06e76d3dc76075b9fc07b647eec8ec6e029feef2236916b12336c190e677907db70d80f6fb50a847d5a29f8efcf5b4df845fd5acda28edfd09aa2dbc2b739ad2e47c07b64b86de48fc9aec76675f8a1110176e1f92e6b3e64f0f57019883fd3358aba845ce62e33283c248edb99753)))))))
(br 159
(br 146
(pk 9 30 0x42a4ccc22eeef1fcbc6f45abd1f0bfc88704e63bf199c4a2f1457693569baa3091bd04331b3e8cae6099aaf7a0ed0d7e0bdff484a0f3b592692b49645e7f55e78861dce79e5fafb4b8cb2df0aa08bd513284907d4b7568a21317d5c95323d152dd768b579fd86e59baad250993c622ab239d4cab15dfc9917899655319d2b54992a5592bcb55dedf392f9b2c5050c570146320fc29f75329e4441775fecfcb88662822ada2f7a84c7e0fe4c2f15ab1cc3f09ac8b2cb9be7d49c580961d0eec721277c50b286bfc23d038aaa50586134377aaa07ebc3b453196d7f30d2a7e229bc21c167498767f6217a3fc641771ea098e13c88682ce5bb8c25326fb9dde2f47c7e07da299cf0ec88fb9afa611ebfb699dfdc7f12f2cf0fc5b94faf16e7aee3f911d8a78ecc3a68ee45cf3106dfd7f8fe5f9719d0ea3afea69eb6f2156e2f498884c3e13cd1678fcaf22ef269517a4c434d771de3e17bdfb571e9888676c2672509becb27d178a2da935f84505ce1fd0e6928df538f)
(br 134
(pk 9 30 0x679e50dea674eed1bd7fa7efb0999c95522890d138862443997ac79366e25db9c80f2fbecec8a09720dcf7788bd7fb8ccf3e40e95a8be660a2dad92789dea136dd3e7384db99c0522caa15a2d21a37a7d6aaf67b1710277b0e5086d462feaa3ee76d0b88f2f82d584f2891f5fa40a5348de7985ca10da1a2ac594c627f8cdb713a7d952618f392ab44e71f897dde1312e78ef0267e13923c8fa9ed506e4790e8d566fbbd02249d2f23dea73a57958a1dbb9c734df5feef098bd031b986d4e7d258ad9558483c51374265f397ab559e08651fe37bbc86915ae50ad5eb6ab0d0213c3c5113b1396dd3e937d1c964be8d6b856d909815eae74161a8c0a91fb62f5844cdcc127aae32678f1bcecf306e6f81f3a47c3ab14479dd19ee7a9be67e35a99e22ee719793be447916b85daae35a8bccda42fa6914e55ec383ddd942ef4e84c4f4793bae3bb4a74891ed23b4a139df0c931cc9ffb87b9cc2675fb2a478897d057b719282e157)
(br 152
(pk 6 30 0x6b91fd735fd677822a49fdb7e8b3d099c739e72c6d9550a1398d173a7ae6099790d23c3d34942a52abe7556f227094d21b28e6ec259da9bd41952c1e3029f41617)
(br 158
(pk 7 22 0x219d9147d7c4e636979339ea4deb37d05ae1df1abc9222fd75e619d8b20a7aeec62eea9a15dc246fcfe5709b6abc0d36e938a7602b2ef5695b99779986fa65c0a0e448b7ae4c771db5c55aa42916921f1bc8b77b8422d73d4132b5b845260ee77f5c68dcc73a5590d7645111b)
(br 90
(pk 7 17 0x57c1458de6767b446609cd10d12417247fa9059ff60b04e248f3d427160513c5bcbf9d3c542090b1dcbc8bfb15c2078b91e2d5ee5a891384e542ab0dae9a8e94f43623bd2a3c1eaf0dc9)
(br 166
(pk 9 26 0x1fd0a71e11ea6b8c145f715b52463e34d8f35ca8fb47c98789c930984e934a09c29c6ce0f822144f30c9fb3d01d84bd84d59ee7a2acf61f09f1d1a7a683a33e3d2912df8ff1efb86f1fd7f3ba3e8dcfb02bd3fb9edaa3f81c8c781f02b2f1d20a4c05f5678de221ecf79d04ad4fecb889ee1343691c58215055f49b481cdd3ebe6caa1372d5a7521bd3c5494e29e8483e0a0b79fbc201bb5fec6f0be113b3f090f65b9dcf63d170a5e16edbc958613338ecdbd9f5e118fbca4c7985fda3a0f98648efda8fdece3cbbd77652b128938fe3229043c9a1652b233a275a84614f33eebb24b1b48b72f1b1974996a44f338d9494f724eec344bcbe2d0a4cdf69619e68dedf9364a17ec46e5f1d2effb86ccc72c34c742a2e6394d0d65c1e3f4f3112f10ddbd9e3307b693b9a709c6f5ea22fee48d0a0f9f42fbb2182fec36f18881ee2f7e61a3349989ca94a196fa799f1b97a0bfbd298fb2f0ba083c95fdc1f0323fe5c23ca97bed9eb7052ecff23ebc053b016f65dc9215a7d607c6d4f)
(pk 8 31 0x1e64a43492fc2e278a8bdb754c1c98b449462862187c19d13c56bf73e9f719aee6e4356a35e2674cb3ca1138a85513ce571095d8142f13be0905b0a45895592417a89c2aae2278a8cc241e92bb02d4c2e5dbefd813efcbec355b4b6f6a21a146c050b13710d4312b28cbc6f225cf2093ceb6856a45c99f71985cfa02890584f7662927f830ede5ba573a347661928f99f1f3a65d94251617059f5775e072f48849bea304c7abd9edce6702a1c6e027f5827186c86ca2550907c443310f20d4cc3244f151890c7fedc529b11fe8b497d8a8290604e51b82e74259e335d9f54f653)))))))
(br 165
(br 154
(br 146
(pk 8 27 0xfb29ebe5747d1b8edc6489ade45f8b33519c8a2bfc6f338029dd8aea323d070472daf0acfe0653c231dbdf221dbf86d1b95eaec37f7413395f9b28cfed787c951f791bcfb2dc946f4166dea4ccddd876bf17efa3bacc905e7ae55a7d85d7f8f71fb8ec0e1fed66db21d9248f145109929d63bb8a2884d167a7382714f4e6ad3ac72ef865f8772a92b212ac924f14b2733587e2f27e1)
(br 136
(pk 7 25 0x9a5394d2f81c664ee5c7f119dc4af4cac9c4a76da3fbc68cf1570d9e2ca2c523e752c12fc17d7b1b23bfaa5b7417d818b9cea9be80d3ee62cdd953af1cc8e27a08a9ea6b6e576d038f74a7d0be1)
(br 166
(pk 8 28 0x16f170a2ca129ec89e77e0afe6eb0e69df81f0b57c0d27c0b1f02e2f51b234e8a206a55438169918bbe816e6c261147dcc02805d122be65317ad3080a442ebb47358bda553ea75f67366d3f566701ba91e1f82d26be85c2287329ad9b793365ea3da014fafb47c8b230157cea3f4a87a47138566502af9d4fa6b55a28157d226b72ccea372029d5b4c37f0b87e2f1142a66be3d6701ddb367339a7)
(pk 9 31 0xfead2742d62aec667739dcc230991c79da9e9875e6f8bc6bc29f5a93f9d4a0625030b199dc597323a68a80d17ed20a1ae4039ccee7a0c8e3302a4d7654ebfc49f1e33a8f5d8335c5a0eb0b9d3097c9d942f93b1e1647739caa5fdd1b8155e6b1cc11b1cd97415fe32a8c2b145efaff6d2e97d1f02b2984c234d4a671cacad47a4b528f1f984941cd05adf61588f3a7baec9cca1382cba36050625c318696bc3f2bf7d60328c6c3373f1d513a7afec1a2d3cdfdd6a774107d26bb1cac80dcd5ffd1cbcd89de58cd76068151be324921f9d45c32b5d2385c26b140ebfc19cc3f339eaed463af0bfa6b1cfd9144eaf7d1147d2742c4ab1a4536f4a6bd9643e85a1c8681734c20ba992b973816475f47c4b1e050b8ba4ac308d1ee70bad5ef8aabc19af975fc338f87616dbe2444aa303b692674fa131513cbe8fa7))))
(br 146
(pk 8 28 0x7d8287b4ac11b7e0aa3ab67f2ce4fea531561a9e29f76277c3e35ac998a7cfdc1b35b8d46a75fe7a8f8de655cf9314fcd97faacb79f649561d99c37974dcd68f964559baf2bd7e08eaa1f82614cf821dfc122cede50b34835e0fe94cce2235e6d5657fd934caced88cebf4a0c5e4cc3f5f3f994b16097857165dcd3d7faee4d9e8b493960de9ef20555407823fd787e3b3d2ae142a3f707ef865fe138cc3ab73)
(br 134
(pk 8 22 0x820aabbd6d53b3c242ba7e5d78829efcc88a342e2a75b9e3c41a72f8481ce588825e94c2e61eab85d5f3e09db80b5319e65c63c6764e979d6719518e1818571e3323d74134adbaa6734f905c91e26ac2f3bf739c84d8673620523c485c8eb34ee76462f02ab44bdf91e2a807045cfadac233554bef14f8264795be2be43427e1390bd74e39f184885a178b8dabf4e6a8be4cefd860ab8939f1225553acb6e255a9cd)
(br 152
(pk 6 27 0x5b8be1785065e2702aad97014bcd68f45bd63b061b65d77347f93338a9f6e4e6ae593acfaaf6d15f8db773aa60b25)
(br 172
(pk 6 22 0xab150ad62d58ed37030dfafb230529ecd9c704051b2c94fb702b4e9bb36759c8188ced68443643416ae8ccaf55dd85cbf25)
(br 158
(pk 6 20 0xee22d51503bca7708146e8b2ba0c07b21308c6159473ed0af4c3261f48e073fab517840bb44177e30cd7d46a7)
(br 164
(pk 0 0 0x0)
(br 188
(pk 6 19 0x6534aaa347ceae5ba16100b35850d5fec3339a30482366ca08a2450acfa650289e1b33a5fb5646e7f16e1f396d930aa6d6abdeb57)
(pk 9 33 0x63c64a714537f63f8962c5364e12afde5632befc4e1f28dc6be1655ff8707c537e405554b2319a93cf116cf09fcc7b0d6281cfe47a703f76469453d1c5985fde67db084e8e5fe0eb141805b5671adcbd4ecbbd6da72ddfa9daad36066b1a14dcc50d7197886d19146647396d611fcc414ff7dff1350efe7a44149b371fd94efd1415e89d44717f180b4e61114ded4b5729544ab71a5333ab46eab57c4e4791e277f4bd5b0471ced7847abd2ab6f05539f52fd30e9333b2ef59ad71412fdd82ae377e5eda722d7bf5f03ac34109ebc5dad05ea113e1558a72f038ed86d51501b8d89c90ab56d53a8c6fd35f34dd2607586be47aea0abd8705eba0bf96508a94f3ff9eaf26829cf7e33d2a97eb446f1ec29d57d581d619df939129d9fed5c4d1568f9d58a4551a9d6a2a0a3315661c8994ea4fe9c5defc2be44aa0c8e1bf7daf978ba5fe45855fa396c8e6a9cd6adefc2f5f03ac311ec3b4db2e05ab53c792f61569dfafae267bb1c734e848d7986087a236ad36e593ab86cfadb97e592554f2987d9787166e5f0a5d3121a7d89ce505e40ed55c29e273597b28e38236aab6e61af2fc94b2a985ec272c16939848f278523ac47a8f5f91f5f3a7dbe9560b9b)))))))))
(br 171
(br 90
(pk 9 33 0xb50b9bef58ff0aa8dda5971dc8f52c32fbc47f61810b79d9e294f32d5f75da8c6651b3a750c424ec1738579da2c16f5c90fdd4e79f24c45396270dc59685489ad1b81b64fb91f487e798a7ddba11fd3f81b0fdf78fb06da46e933bc91dbe616b858eefe816fe40c5b8a1b4fdc46177b143fced19555780deb6cc1238882d0cef0fda55e3b679be3f8321c449fda778ede40e3710d1cfbaec4fb74c445dc5d0388c90ecdfa31fd3ea38bdb95e3b27e4c3f05d3854d325e48477518ed8ca700f9ed3e213fc22063f5fe8b2198cdf33736107d29f9eef24346e43b64fb9bebb3d68e792196eee2108f84ecc61db0c93c9fe047f1ff5e747f51d3b98763f30bcb49842ca7771fd867576fe91bd787e4f9d903243dddd3b62b38e28fed41cf082d353a7f7fc762f6243139119ca79d155a83c7622868ad731cd4f622c0bc4862f05a6830df53d843241babcf74fc7dc887e43486b5d1019dca37f28ced6a23ce3699c0721e2a373eca8de1b17b45ce6fb58d62b79d5fcb494986c5e9f4fde21fa7445169406b5178edc6516a71fa35bb87e9f8c48a4d85f63fa35a432d359d8ff842722f2feb5cd747051cda18ef46e66697)
(br 210
(br 158
(pk 8 26 0x1026115afc0a9e8d36fbb1db64771243016c09fda57f856aaa6f25a24fda4ff1b8c4072a5f21bd1df3dfd226dd3a071d83308fe6fcce75791db3daa069d69e3f8639d5d838201afe036fb3cfb9e612773d0be0de4cf773e12e3ba77c4e277dfd9e7a3fc5f1f917f4220e876d3c1f33aff7931b49993a4e832ececa7b3c82fe7dd3f578a88d382c9f5fe636787ea749a33fa6949a79310a3b9177e55563de2818ec927f335387624be6317f6401d77c26731ed6889731923429ae8c574304f6b7930fdf2427f5975d)
(pk 8 31 0x188fcea0b4e87d78d3b967727ca9e11541e0ab02b503e0c1f84ecec4661d6e279b6bc5a206623366c852e4f97b3f2e6731a2cee53d0ae5bfa3fbd1d8ce970bc3e07bcf456a83d6a72cccc3762108467614a5a998bc7e31d78d95f27156881ab886250a14b713d5a8fd33c1b555dae17315d36e4d62da5d5d83f1092e9a7d69572199e4b90abac396a4e1710f4454889f4282d265eda05d385f3f5183c766268c085aabdc4c47ea985ceaaf15c85162402d3f818d19254990d07a9c420ad5ea73d31bc8ed265bb36ee0f746974dc117d570a92f2cc2ea10c5897108892e88c4eb0ad5a9b94f6dd9b25332bdb74698b68cd029d6b15c49845ca34e83d9e9b85cd606165d28c96ee49024b95cfbaec2e2721a7c811fc1))
(br 222
(br 146
(pk 7 20 0x3584bb0fc54aad57413e85c83ce2a2f5ce8602da899d059f8461c49765f617502f83d1a6ebd6dbb67b58487fb72ecc2b725dccd231a1486da7f314a731b3c9dc6f3d5558615a08a2dafee3b679ff4467b192e318db444752f7b921252f76bf1ced6f4f2196e12d57739252e852183ed25fa5af)
(br 154
(pk 9 33 0xce53fa78cab3a0f9dd46af9f2746fd51459dd46fe3d6f9cee59cebd9be28b5c1e8d1fb3e5f989f4ae6b43953253a83cbf35b54550ffaa7a53d973dd7702b51985467529511f894553df083312fa7dd9a7b3db2e1582cdf408de0c5721ae2d17425f7f74fa74feb50b4261cb710fce5e4ec91fd462528e9de23bbd31569f4d7cebb238cc9f1fca74ef381c2a82d7c8e3796e3b066f807cb23a7c7eda3fc084a5e5f96e378fd03b2f6a252a3cb08c9dd3f84e70dc6f3b096ece25f96e070aa0b4fbb5cdf198bd16d940a8ddecbb691d86635a9de7e1fe76482fbd816181f46071d95f763df15a91cee7f2bc3e13a37a720cfb380677e7043bdf3cf9d45127649e526049d1558755e632a997d7039d6d2180e05849d168479a9e7aca20fb9847493a7a1d469afb5b2815c47f40834761dbbe161bcb41fc6e6b8aa03beed15ec945e5ed1bb45e27dc2a9cde9256e14f62433d21a8eb6ebdaa2665681aab549ba1583ca7f391)
(pk 7 26 0xb53c245107ad4d6fee6dc2c1f21b76258dc73d1128da8cba0fd1d533eabd24bb754e87f8f15c53751a1a5a37b7e9422767c0a7cf5a9cea0f2562fd6794f578372440ce837079dcbf1457b3a9acfb929eb3c1885730791d24ebce17095aaee0877e474fc3f35ae97c5bcf978a7b9bbd6cb906ec4ecf33a49cdcb578ff57)))
(br 234
(br 137
(pk 4 7 0x1f91dda327572c669f3d)
(br 42
(pk 8 28 0x1e8816753b6f7177edac331a2eec0cbf65cfe941d8862a8fd1637abe7cbbcf0862ace80aa57671db0d2b5dfd3ba2c2f46419317902443cddb39080fe7c435fb989ac4ba1f3902225f2195c1f4dd26db93ea782e601b967dd466275239cd975ab3cd622211f90d6dc48a34b842fa51c99d61745a49b9955826b9219d7c9444c553739873965adecc4fe229297238c5534dd26210ff6e10af62492277510d7e25e7c43254345e21a738133)
(br 66
(pk 8 31 0x15c43e70aac277239fc76171fa0729eaee732fb7315aaa6dbccc163bcb74bcf8e74ba2cea53d6adbd44bd892f726418b48225d0cbc2521d2fd0886121fd7984893e111fc09cf9e06d5c972dc5416e74698b6f243b7384261d6efa53a4fac22a714f2486fe81842472e57cf845f7088596e156dc7e0d999d526e606e4afc10ee6816dc86aa60b0fe7cf59e73a50ec1806e78444faa88559d)
(br 30
(pk 8 24 0x2b876e70dbd5dbfaaf671fa258b06f9f57aee9c8e7739c852e0fe4c2e40a74bc1fda83fcf27dce19deb3da45e5777ad53a6361a2d29dc8f041dab89033d386ea33b9f72dcfacf9f7309babb490abe4886441fa7457221710cfe16e555c84adcf0555cd7261087e5e35cce8b3b97e972712f3e0fd5e9d6b8e30422571210b9842bb7143f3149a74ce778409678885c2b61213ab9c9392b52389d532fcd6629f40b6e7333)
(pk 9 27 0x617f52e223090abb6a744bcf82c3ab590d3e11574a558bf3c1df3c124c9d0ff0b98977ac9a5fbdf414fddcc693923b87e122f1c5ae4aa7039511125ce69d2ee098444bd3ef4c61b6f92444e6cf09811e82e25d5f0897739d997220b08c086bc2223f15e421f82d022449c3044dc89fd05cc5bcf8bf930974a6f9cc46744bda997cf48c5bbfa7f5cd375bf1cd02452653c1209785c24cad765f8de1b5184908e63f0974bce05deb6e1f90c24e66611b5853d53abc7e9fdaa37a5d3ea982cfa9b95c4b04d512fe9cc7322617537c573ebfe433fabc369373bbb3c25c8c9088b8f5762f69709c27537ce6cf19709c2f7ddcbf0d824eda4847b0c73a2ba0dd8bc44168106d3ec2477f5975d96e074e8e63f1d81b2fbd7f4bf65d3e22664097d3ef58882dee409bc6b7f49d2e218893ae7ce17fd8af49fd2796b1a053a3b4a398bf3c2f90a345155486a097ebb3e9ae483)))))
(pk 9 30 0xc2e639cdcd6330aa81237af1cfa1251ed44facf185cf6ee727648621fdd92a04ae445ee74d6d3ad560f54dac55e28d145b2aa8564505a7d1690d1be9a0f1ea522a7c54514310e09ae6b3fa8c66db95f85ccdb9b773a71ce48e6452e187570197a697e17359575e93308fd53312a262971af9c18b9dad2e7ddb866ab11bb74bb9977042225bb1d9f6370ae715cc73125f92e173a18ae7f73b48d908a8f429232e7ac8e1db86c679f10d287e8b4bb51a48b79f43425d0d8122d6dd2526b533023a5267361f6f07f7112eb895ce6cf2e2429243c105c422b8fdcecf0558b5eb54525b736e46f633afc656e6e75c53e4143310fc94fa22576dc173a2bcaead4d13ba1c20fef6f59886cbf4e8ae5ea9ad4759336e8e39a19d0911055d2976166ba9c1e1772d530587e7d2521cf9533320857b8855c2e719c24173e92f5889f4bf4341222a88553e97d24e7022a273e5d0ce8708de932f63f40abc574343b7d45a3eadcc33e01a1adbc91f48690c2ab9cb7220fe093e1596e6d816ddce8b454ce212f8c2c3c919a94da6c35f2ec3c12190ee6495fa5ebf70f80c2b96bcb0fdb754cbf4343e6b5d)))))
(br 183
(br 158
(pk 8 25 0x102c5b227bc42d02dfb6c89728abc4bbd6781321a7925392f8605a053771884661fb3df353abf6828a5eb4da6cc9109ea9cdb5b3225c810b3788d678ad59eaed3f7784cbe33126140a146193dde429d3d77e2bcb309e68fbd67a9d04c192e61e38b205b57625d74199153cca2c9c992358a184f46b5d0a673d21f38a799108293ac2a733b8d376790d1c9218bc64c0897d722a9c4304939f)
(br 154
(br 146
(pk 5 15 0xef35a3ef20f6d6187e8f3e99d5e7701914d15)
(br 136
(pk 6 21 0x9f9ef3a8f8cd76e70313cb24727fe47a47498de9fa76c511db604fa1b3bb49d534547d17)
(pk 9 30 0x13c886cbec3284a7b4d02bed26bb0fd511bc8e2ed4cd60b9984d253e8f81e0aa92cd8ff7d81c5df17d336bebb1f502454f8144f3a3d6b34a493ccda4a385d4705692be4502b09f5b26b6524889ad91a3d8466bb03ab5e35327c2713c0abb6140a3a188e1742b2711369d31bd6054743035f66b10355d21c50e2cd4c2e8596e8743d3e0290c5c50c94a16e37e454a47130514347942d2069d40a074f97c1e7d7d8fc4754c0d3a9f5279c3585976683204130340a454ad29f078cb253608a8238354c9c0a1542e2188859f5e20ae4b68373e9d614dff9b5020547c8f5e176f529a54f24eece05ae8bd6a78bd1bf22f7eb1586074fc271301a26c5d9367d41344efe7562a7e335d84d86937240f47d056284d870ea9db5ce03d2039aaf2759c59c21f8af906d774dc28f7d90e633d09f5cce110f1be3616f2ffa08ba923784d85e4ea673d8119c5c7b4e1132a489e0586d75ce2f898310eec3f1851e26b510f49740ada5ae19fffb1e8141ea77acbadabb6703f7c21b9f91e09b0c082c4f6946e5d0dbcb9e74dad72ea3d94dce8fa9de245280de4f5b2bb039765e2a61a040af275c29aa74999b1)))
(pk 7 28 0x1a5340ac48e8fa4dab5ae27026442b4a670c42c95e8c462173a0291c0b6267f111e2c63f6c3738ad1332f2860f4981390c3f4a656d6bab4cff109038168a6a2dcf0407aa2fb0aa27bc40a674585d2a667c670cf27833e6509114589eab4d059ad320fa995a677164984271fba8c43f6d3589c6f3384dcecf49aa692754fbec1efa129f5d475cf21)))
(br 90
(pk 9 27 0x253391c370516a885520649f75d8cc6d6b2173a69882cd75d33c7624626b1f80f45b481bc4df4d5442a975cf3a43090b814173e1d8ed1ff7d4ed2c462ee1b154fa8da261235741e160a919247fc8771e51f39d4c2258f31ce8269302739ce4e73b10380f245e37a7cbaa70fc1816d71554aa63789d053efb35928979d1e25a357a05fc039ad3f62a73d784eed2af1753f71674df346ec4be41fc794207c095f253ece24aecd1ac4a0d33b0db455a4eeaf4d6121153e7616caeceed2818b4b8fb8b77e77fc6f12ea6e18d144a350546d722d851c31c9db917e48655a490c6cfdb2aeddecaab8b1309b2c50249fb790b369e5a8ed20a674f29eb14548192f15da3e3a79980ffd1959c2276a3794b89730a34edce48c0ecf0ee3ec304c595ece42096d0aa7f7894f9f01199a7e2c7f41dfdeb779dc476322e343f05b08373)
(br 210
(br 166
(br 75
(pk 8 23 0x3280a9b8a8adff29f656ada02cf815f8938bacf4519c9d93e30fe96b461ccbcfc103e4b898ca32a6c79089427765d9fdcc138fd1f1d9fc9709974e6661e6d3d263dfe93a13cb8cba535aeaec9d851fed4b51f978990fd91d3892bd9b19a6e07c86482b3cf3314915a0a15c7be65392b4dc866d730ec8479999be1f8ff6a1246ecf1997b0cad130c4bc9c1319dd8218502aed291)
(br 152
(pk 7 23 0x1a1673fa1f3c49c5e7b98d04ad1322ce84974feb98634b9d89d8525cba7a0c32cdd4f01f3b1f8da130fe754eb7e7dc66cac4e63e30bc5d0f88c7a8525deb6d4fcf74999ce66de377174ce3f837adc60a5c5267325d86da8b7798c26337f6ec9f8199ccbb294f71a8dfdd049348c230cb6ec2673cf)
(pk 9 29 0x12814c5a4efdebe66269edbdfd6977e7f5a90ea7059ff9db88bdae22454c9387a663d8f7fd76cb82d12b3b689712dc53a2f559710b22938aa07d3a7a798cd371e8fc1fb384d5eca246a30161f996889384c27bb10e78235e21924e82f653dc9c19460fcf1224ee581526675380a4243122526e4e1377e251162af493bf930bc2c86050787f5431bb3ab57422a5c42e64987eb535cbc4a97398ce42099cc8842937241f8498db45e93764ee782a9af1e630563f115b594df35c4a49ae2633b999682fcf1d9e84cce178912a5ccf824e19e3c5e7ac4a484c8f4bbf4222e276131e7a8fbfbbd647ce8ce14d71e9ae3f6539b7ea48305e1693605a51109099b242e5a2d04e63321f7e779dfaddc643f47c8af984cc8f69ccce4305a8c0aba478451e0e8e6a31fb5516b53d49b319dea3120ab34d7158ba0d35cdf9af866d13413bc2694da11ef695a84c0cf505869a4b9199181bdf99c9d030b50f147f4d77ac36a9be679d38dcc4b89c88fe664effc224993cf1843e32d19a3ed2423df249bb5a8d7c2d29d25deb5d88ad44e3f23c3f1225d74ab3bf3cfe7a7cc4975e4bc19aedccba8f7fc5ea710c295)))
(pk 8 27 0x264b3c0cd6b5754e942456b90ef11100f90b3c24c49703926d3b9328b813d2ac49fd8644bb558fc927f93ad3d6a98de43f6790e626725cfef1a33c5033a1108c95d732743c12622ea981e4bbc608efa995ec6650b814fecf142456966d86997160a53fb285509abd532083742ff96ee30cdade4afdd7e8b7cd9e9ba642b6d092713b32a733975b4266b499f38b0285c267c223be7c0ab88552e8898a52f0c664250cf14fa2c86219a1283d0206073c63dff71a7c1f17ce90d6acf0b))
(br 222
(br 66
(pk 8 37 0xba3fcbc452aa21546f29e99066b72133b3dce124110fcccfc346997738490c7a8a8d6225cb7bb10c260f5c505328d61cfb6e0557aa611f585c2192750942706741dbaa757e12f2604211874ba353ae62f704259544ba18c55d862205470e6ca6cf4f83436050452e735daba7586270babcbf21858a78bdb284dce9746a04819d6195e798d93aea4ed4cc2c4b8abfd6920b09c97db8ff0bc15767317b6dd8697398970b4591d9e0f0940ae22182aec897e1706c5bab9cc44246f21f2d208887a4422ba97518cd1e9f12ecf4abb579cf7b22c7f628612c11cc8cc90425de99d7673caa3fc76f588ab97e17187091bce643ae15f2e9d3140a659e7554c870b8840a3f)
(br 111
(pk 8 28 0x6f23e95a483fb553a3e973d11ce67540a482eecbb1b0947e5e1cd2eae2fcb72112f050a25c4209ab9ad3703712a9a7d0215a34570b12e1fa08840ae79184430fa227f122a746e65c447e379a7aec06a1c1fba895ac7611f5846f62b87ef58de69f3e970166e1b1882f6e255f85e5715c2ce7a9816e6755a8b71f8b77a31bd816bf0c52ed64eb4f4dd1a1b7985c3d1e37b3baeb9c279d09d1d023b4faa60b5d9ad2e9b814bf468b71f9cc1bdb85d0c45cec13c8b7224328c82497493ab6f409cc0a2dc758212927361211af6e1ad2e4e5fbd6415382c0a733fceb2e25de2629902a48e7b75ed376784a2cd6bb2b884886b4ba767c2e08a5c426b3a8fd4f)
(br 39
(pk 9 37 0x893a4aa7796dc4a1e035aeaeb152e45c14faecd65d8db8c2e6788850dd977b77a8f0da34844b8442ccee353b3d1a5741cb8d69b8fc4b8ac0374befbc8ccbaf4f4dcd6e286cb70baa6829945a7d9e21091e859784a4fde63b5d478cce5abda749d073c605ce0522ffaed1a1fbc8568b4b80b61c89b544ae135ec2b7798de44bbd0f12b5a6e4e82b9fd5305ac2cacc52e45e8a6c8e814c93a16e7090ad1a9ba183f9f0b85722c27f4dd3e8b2fcf33a45a74ff096797847051b718f33a1f82d276e23e758608d17790d5a7a1584b3d1645ae9f21cea9bb6e9d417307e3d224328c9531742c24ea8138ae63992faa71594dbc3f9d3590cbd8bd5c11614a0b3969d4f7d1f0597a75027f4584b3cf5b9bcc25bdaecae9b9c5f2d3a83f70685a13590da784b95cbc0b3ee30ae26653aa05c60f4939a2c97820fd3a361708b3c7612c2db87704ea7306d6e42a79045715ceca155aaacf217acbf6ddcecbaa6d20507e8e92734f82c1f9cd244e9f21cf3695aa5cd57f4084aae7369409a52ef5910878f4dcf367ce89242824a9f178452e9d6f86ba5d3abd98b5bcd6e7225b86de47fb5424e617678157637)
(pk 9 26 0x6dc5eaea88c35d22f584ed6caa251aea5ae069d48ac50210cf35d545842c7983ca1671ad0e5f8166261132fc4fb703d4e0b6bcfa5d325ec142be7d2f161387fce08f15974f8de6347cce3b3d719fceaf243a6e8b11f6ee6059ccae36398915c24ea7737c1eb533a6576d2477185d02c304653622209e466dd7eaa8ff5c40ae354de25d0fc79a18e75d4730858448ea8c086c833e9ba64e73a3d0455d5e8d3b12f85ce474de7506dcc4bedcc2bf69211cd02af3d1cc85e42ecf12f1e3988ce8e6ba1fa9c1128e74ba6778aec42972dd6a1b5787e12e4304dfbe42e25ea610e7b0d282f9d9f084e624f2d54ab5aae3138bcea5b97ef24a1757a6e430b17430e2709b6af6baf59135a6e1b71aec257af5aed9c67f2358dad64276cb87704fef9e1fd2eb5412f57d1))))
(br 234
(br 66
(pk 8 34 0x1adae767b56b652ea945aedf372c2b49a2d188fd87026475db64baad13b2e15aa5168dded34479236e9722af154c81409994ce5d84f0abc6f0864856c3a4c6605084055bad40ea88ce92cf6656b7be6055bf6171ad63a21d795f712e3052615dec1f96e7f4957818de7a934746605dbc5dadc88ce0625c8ae272c7e2ad57f55e935d5767815ccf7b1b57a5c3f9f364430551aa5ae9a6346856276dc5e241f9051d26044aea1fd1a8b51bbd86f98ae5cc35e3bf2fc6d50ac21227549b98220c2e8b33ae2a76dd46e312f859e930902aed1feb0e322e7e08cec332a50ce0b4e02830aaaef272c9c45ce6d5d0151d9e41811784eea2ba3d029f77e65138584fb70158ce80c42bf)
(br 42
(pk 9 33 0x4dcb09bd33aa68d059d46681b889d0fd6aae43b6516aeaaa977901a3d058950c5509aaa158debb57816152682171ea762dce6dffd29c4a493a3b02b98973c57a461f98f182172e765bab9d4e62ad2cf2fc84571fdeb4e9cd9740a5c884504bc4322d5e9d2bc7ebb0ad2b9d377f4d5733aa65029293718883f122f6b274d68d797fc0e921754d6a7a93578bc0a8222cf4d059ff430fc253fb71ea74ce33b16b85488d62672c664505a7d0c9ff21fd5d3a8eaa85605413aa042e2ec4e2ca71241cf29e4c83c6fe904bc2ddb4455d042650844497b4b8a97e4225e712e25c8c927442091fedc4ea5c42e665a30d5d1f4e9148da70ba65eb45ad4fe776793aea67c90284a87ce738fc4eab9112e1625e7c334fb9a042744e955c169f35bfae73ab6ecf39ae8ba5e10a4889ccfe2744174374ba49cc167afe83fbb5a89722330f49b3e811981d2e5f8972eb7d9e8b094915c8ecb44deec141b251bd0484fb84ade40e69e9d0285565cea1292810582107231e128fc426f9785e111790bca7c3625238ae7377117ac7e03cead69583)
(br 30
(br 75
(pk 7 24 0x14e09b2a2d2e62db9be931897897bb33b3d285c2dd5c3464ee9371b3c2c5747113963381a3b1154d282de42edbd3e756dd9e935d19ebb570fc144599d2a6a64eada225f908fe434fb8d9e990ff9c9a0508859d4d7249f7308c08ae2273125d8948a04e66b179fcbf33)
(br 39
(pk 8 23 0x1de44761547ea9dc6821b0bb6e622f208915eec9df20d8bcc6932fc768242d51791e45c61fa089484ead2331b18f3c572a6787e2433730aa49cc94ff91c209811cc9738c6c163340b6e055d8bc267d1361091fc6333f8425e0d91238bf7ad045f7602c08470c59c6114baec9c2b86cd3f29b96a739644ee33458c4bd6a1215c8828473cf22f1fa4c22e6e315c4584e85ccea2f49937dbcbf21a882a423b8fcfe15c8fad3e4fc421f8d8463e085dd4e5d6fad5263f9784affe44fd28447e115b91f4efe8373e10f1bd6f41f8873c21630857e6bbfaa77193f14da063c9fd49fc81d50dfe67765a2e84af67c2ecba0526508cca7cf3c908aa484376122767)
(pk 8 30 0x3283b615790b4837056aff9fd5c72d2e212211990971b6de69e93494bf585051c230275058c65b890898fac1b7326e4302a08fde88849a7975857631a85d09fc4dd5d261f8285d5315d8abdeb178368e8110d1a2f41738d0a042eaf110fd2e4dc2c2125dcc224372c1675408bc3f39cbf614742ae735ee7c1f88a69d5029905bc988bc9c06ce5a8b6115c7e94e6972be9c3bbb7940a6425262ae31112e5e92d6112bc873c215f93e7fc7f31cfb9c9f6572c48e9d1e21c5a0a5cea8127dcc8fe28afc64fa09d51ed3ce59106c14629f930e6ae2ec29940ae32a41f26579e2f9d094ca77491549aed3729b178148610b982cfb8cc73229a1f8e6253fb7)))
(pk 9 25 0x82c386cbf151572a6b3975e2f059b2c45711bd8af3e4f95c42971ac9bab8ac4b9396fe744b8c5955e258b71ad524658222b9888bf129315c57617a8f867a4765f90824e682fe738fe369d4dc244b8fc9d23048d8a8d53413982d2ebb114d0fcfba48bf12ff9fd3fb70ae954ec2051fdaaa79d12e823f188ba483f1204aac1488440ae625d17fd2095f8c4a9d0ff6e6d38a94e2b9b08b7612a398d9d4bf2132d09c379086c7348cc53e9d3598c5f9e2dd95a46ff8cce68165d28c9ac277f45a5c2e9b8ae44220a2f0eab7179093a21820da767c0e89185ba4776ff8847e017dfa5dcecf0935a6444e62efbf570b814efc8423dda743f58d1eff8aefecb8fe231ac8ad528972bf7822b908fc21921134f07765a311cc7e829f1fd1f3a0965d5c9f6303a927143f210fd47a14fe9d5a81c6e9583))))
(br 246
(br 54
(pk 9 30 0x32ab486b55783d26271375757eea88de731cd1d262b87c570f1f83f1b20f42cf31150a14faa2ad0b98aa6af02d4b373285fd08283f13baa4895b75598a375a98713b2e65224997eaf6312f6551ba646f03aa9a4aaaaf0882a6e1f8ca50c16dcea1b02a9955d29085777ee719909429a2a4a39ba9fc4e9f6b24afc2465d059d1883c46040508abb0ddfa7c4e167aced4eca9f0ac0a2f13ba116f1e1dded161dab891a1a3e08bd61fd201fd622d556e1474215f836d62389709cc451e0b499cb6740b08cebd61987a2cae6b5d8bc376fc7b9e82dae2f6940884e6e723a4b19166539c11bcfe88da93a5735bf88e23eb8ae471310d755a754082a8589414fe09d39fd8b08b981e378562e0fce6424598f396b06147be453a2e85a0bfe3ee3f095743daa07c081bcfbfa1dc583b8f211e871217f6ec57108e6eb849d0b8886dfccb406873cf6490687eea907a2fbf7ac48d7e04f5e057b3a989ac22ae0ddd93a0a3990c268b6113a7cd7048242491fc1a574f9eea73ab9eac8f5db9d514e9ac9d8b05962ffc337f16e7f5d4a07d3413823f0697)
(br 110
(pk 6 25 0x10c0e7d467f47a2cdf1110eae946f10d1d9e7519c2d3211926dcd6e607c083f1bbfa79b0a6e65185027a750f92e0f538ec4ba51a2af1e25c1bc915c891b90da25e11e371f9473705)
(br 158
(pk 6 21 0x451662439140cd3c0c82dd0a5fa9ba3a7f22c229b0acfba8c66d545aec5d1b46e9f21dd0a5cd65d83e4208614e74ba7ffb9c6219304ac3e3f)
(pk 9 30 0x7e035754d974fd3e31129303f572aac6e73b20bb8245539f48de5d490c6368e41754082c2e848dee842e62a99d5066e4a8105a492e0a65c828fb70e753a5c4ad676d1af209865b8dda842751e8fc7b5eef19aa6050aac34f8deb523974eee738b2424c5a5020b6739cc516272b90ea7410372dc142692dbbf802893189d560fe08dee856a41af574082f3c07e47cbedc88ae9f10e91d85cbae745ab8a642504b5bd8974710dfd3ec367e5c22cc52aa52eb53b8de5d4f87f3f4c46f5c504ce074fa14b51fe5d9e8b5323692339272f02750195c2c1b9330c5eab2542b3daf6810fc257145a57220532a92e215bf5aa2d3cce58fc431b05532b9c251c2ecf4924c081405109295c88ca4e10d44654f89cba79a4d84cecf5c5510b0ca434b87e2b23aea11f9adcbdbfadb90ebd530f882cb8a97526ae865533a91c6f3fb0a04c6feba134f32a482c10c1ebb2e7f3b9d3c769275152840d11cca45347b8607cfa4c338299576ae079888b2e3f2bffa3fd184708caa38b4b905afd63d3f9e6af338ec0a0fa04161299494dd845ebf))))
(pk 9 35 0x13aa586d745a5c3f651dfc58bc4e1f98b0df372c42a94300a9782188d8355e8b55349155c532056241b30e4e15aa59461f3d8b7bfb91ddfa0aade2d4b87c38037cb97a5fa119cb7b7e5efe6338bc84138210b2ea795227219e1c2b10dc403e5cec7fc33454ec32dd510ad6a72ee23f16efe8ecc43f10c987182e9b45b7632bbd995a5ebd5cef3f8deafd45b4d9dc4e177199c76e851abb0fe3b570fd2636a983faf07f32cf9f01b8e040ef2e94ae47097655b911890df346ab5b42b4d497f57622312749a0abc870890aa68b59e13b702709d6e2a9f0b8df81584768d54b2a5c57f20f317cdb757e99c875457167abc2cea1084297417300ae6db84722a96d4f9535fa118b46f06e48bb5a0b828c5cd2639c5aeca32ea7c05ad57016bd052feb04a0f31be665156b91ef4f7656796b7d5d528d409b5cc8e49c2db829e6fea7c25d133e7d027510ee6db814d16cd1964c10ca0a735d151ad5491d3efe84dce15a35dfbc59e62276dcf354c0543e8446743d6971b3a84a4b96b5498bd5ebf)))))))))))))
(br 180
(br 78
(br 146
(br 117
(br 100
(pk 8 22 0x249ac4999e898737533a4dd2fb5d248edad173be4f13be71abc6e2dfba3595de68b348ea4f22bd4c38bdf4fb23c29e6ecd203648bd0abb3cc8e75317a9512c50b2c669fa484dae7dab9d62bed25b312655ea7a0537336e89ea72fe2be934528e7dd3bc717a96f243afbdd44c8989ad0cc7f2ae5819ee1c7c85375ed90b82eae851ae377195536615e65785de28f3ad328d32c964a7bbba2a5e42c59f4af3dc7d3881827c8add8f7493ed9d59532df4e70c2b1e288bc5bbfb4465bd1cde1ca91215c49cd7ceb02861dce646e9d6261ef0a0f7a2388cc5e15bbada13470fe12cb3147f6d16f32127d23c91874a3651c0a8f17c49b5ccf403992bcc5797784bf84d2c7f75715dfc24eb35c96be926d4711d28af164f43)
(br 104
(pk 7 18 0xcc4704d9686270912b03a4c6837527ece389f664cea99ad46e4135a1ecaf07ccc0f97887160992f48d490952b5681f683fab2fc43f35e3307ef57f81bc8b7962d2b09b3619a39974c8380e5e0bd2c1313b2cd74a2aad431cccb8afa9c91e48e607d97a46709afdfc2fb685ef52cea8d30d2a4925cc094b12b13db51a7539c9b12df47d2a8b8f)
(br 95
(pk 7 22 0x12c3f094796ee3038bebd76b31987b7a83723bbc4ea3097884c3e388e52311e4aec6609a5677e91d7d5ae1ec1c4bdde338545bd1cb2b060963c5f5e121edead106ebb45b8a3881d660647cb9a6ff)
(pk 9 29 0x4ecd1a72315326b66c4f2590c941b8661f55c3e07defadc6fdbf6c81f0dde806effa4e1ccd24eaad16f3f10e87fbc9fe6c437871fec57a3df7ca9690931977b8d9db6bc6fa4cb7049f6f7bcceda497510dcc7b0eaacbfd115e9f97e5f338e39b6d15559f749f515eef4fd665e13d53df59abcfb9ac4cc9f790fdf599ba5f7a85f1a7a9c443924c9a3c570e677a12fbd233dfb1438d2b2be7e6d5f87f0fe93bd6e0e43a5786fd7928372b744b74fc3e48deb6895b563c691bfa35e34f49b4a464a33e1bd426da3ba07494e2e1b4adf87d628b2d6abf8e237c959dd5bd19d6344e2f78eef78c644bd4ef8ebf9781d3ccfb9a2665fadfa48e22563d8049c4bdec282584c8efe67b3909577a315553a8077ff50607efe0bdfebf2e0bda2256ef6de38a8c131d7af7c7b0adacbaacbf6add8f47a8f1630d9bcf613692f9eb253f1fa071fdcd0a3ffbe120da255c1ee7e316bcce75a492aaa2564b8f36c756647dd8262c5f15f1e7d404e4df1292d2759cc951d6198a2fbd47e4d212936a81be5eff))))
(br 125
(pk 6 21 0x4336526bebfc7116f07ab81f952aebe03a55761f428f770e3872f15f448e0662338bfd4069afaf4a9f7c7b16dadb)
(br 94
(pk 8 26 0xcc4392d2cac0e347326715da28ff381f6e86ff3654bee01e8d0e99ddecb39e3457da249e89cd03e57d21fe672fd35629f777462b4b97f6d925d496472a44b18d32ef0ef998d66f6a9ab24e5dd639966747bf9a76c9fc3a8b4a37da37630e8c92cedb65c4e9f97e2ff51ebdeef917bf0e32e647b34b71bc5732cf5879585e5bc1e3fa51e596fba2c714fceb1e936daedcad23d9d654929cb4b0c5614276ca3ef213f4aece61995729cbbad13eef5495f)
(br 87
(pk 8 25 0x2584b076192377cc8df8ef2f35a02a9137f6da2c553f31693930c3da4c1f97870e5bbf83a7e0ffbc937afec2f0f9eb8f9ebd237aecd13307bbaae99e5632dc3609bd03b2b08db649378c6ab337f24f781fd29f80eeeb947b47d52e6753949a3f66d1f4fcfa5ffa8c34b34d48debb490de6624b4e1e466b3a893d253d5cb17d4c37a97817abe1bd57f887b54ead2fdde37aeda2337298c1ee53f4a85249295c668faf9ee215ef9)
(pk 9 30 0x5768fac120753f947999a21b8e5a56e79aff08dded6f65601dc979f4fb986037a65838a914e69ada13618f14dc7eae00e965e9a1339bd3bcc3f21191c7df02f7b52963c8d619bcc41edc80762c930c1f1871e61b9929e7df318f638896a41ee68df72124c83da51c436ef0918a8d4d6d09a581fac098fd17aa4df7bec3f592c0e0f6ef19846f2071bd5cfb9c98a3458a7227bc846d14997a504f95c38542adf72fa83f1de950d3462a02a565f98d0e81deada8e2bbca5aa752ab49b23a681d153924b7d1aef0ef9cce79926e0a071cb2c62e97f0de715c8e794fb3f23c5e31b903a35de92179cb4427b1a95bbc0e661323dd8948f23deacbaf95c6f5fe11bd6a7f2799364769778e72b2dcb15f614570a73f8bf52961317d5c8aef2de3d24f71a3e7d601d039d71e799f71bdcaef0b7336faee7e2fe917c73e2b924a35ebf517c5e8e0c55efb6ec84acf2253fccb479a7bfa7eee9a3767adfed6f3eb383d95d0a127504c93ee809c91dead31639db)))))
(br 136
(pk 7 23 0x1fc0e119ee1b7acf49f87b55dfe61a1b2e7d8c55f2380efe73ed253dcf53f4bc3dd2c993a29e0f6f21dd224c3f25946f24cf5ad9fe29e173daf12c29a781ed0a5f76499667bdecb97e5b4d23bcb4e1)
(br 134
(br 186
(pk 8 23 0x1a2e57aa4989c91d6a30f282f1eccf1e8fa4c12f587b7a9fa7ac2e79e55d30a3a4bf935cc65b09775c7f06cbab5357bc3e48cce921ef4805f45a7bd45bc4efb496119b2b6b87b07dfde60913bd1f4868fa70781bf7aef68b683cce8fabc3dab98b978c123de3752bcf67c7f68a3cbd1a5f2dd85667d6321185b8861f577aa734f0ae29eb32f695d47fac0ea0266c66e61a55da21b656f4237741e8d0f68f405eaefb517ffe34f920bfd67cfb13ba83)
(br 194
(pk 9 33 0xf43173ad97c5f2f539cd27ca3d3e335ab8c27c9daef40e9f9baf14c9531ec73dcba5f3fe9f1991efa3153ecfa9ff47879eb24474a1def466b76a79734e9d418314d4bf233692fa7cea734923bfe4ab571fbe3cc798bfe47c27427aa5b5d4e074132a6ba2db113bbcf525317adbf5e8f6d41a74e7659eb1b99d24b5737f4797dfcb76bb8cf528ad4ad7aef54d560f5989c265fe3d2c4b433d67ce39d3d5d4b57310e685ff3247a7ff7c27bb1e57d88955e4cb47cc5356a8d3fbe8924eecfaa38b69a2f4f9d60f2fa49d48e9d5aae8fe9d67122593ee76bacc7f8f16e647f5d16d897c4a747f09d0cbf4e479fe4826ea496712f49eb7301cdd3997da78dff12d28f70d189925a482e9a4b4c81ebe92751d78c8eb62f90ece25a49586bc5b3aacd3e85218bdde8f3f9cc4e07b2dae4769617195)
(br 158
(pk 5 10 0x57dde161a9d1ef5995a53e344199d6adad2c2ae7f)
(br 86
(pk 7 28 0x5b2d8f76a5f1fecad5a8f85f0ae3246d169493dc6617b4923f5ab9a790ac31befea73ddc8f7c8ae0c2f9f2d4b6ad71bcb2c5b47f28fe478f68d2fb8c0de4727b3e77794f71fdcb1f23dc7b42f622d9fc4e8e3334f4913667ad9cd301)
(br 210
(br 165
(pk 6 13 0x2b8bdfdb7c5ff7fc18be2532174b47543b1d5dff22a655a5d508ae544b4d66deb032eb112d4e5d3fefd251f67c068d21cfe2f0b92b9)
(pk 9 24 0x2df977b14b2539598cd5e9f3a9b413658a88fa8d983e61a5202ea4e395965d47bd6e34fabc0d77f1c5b1ca754e8f8917d1e0d4ac5b0342b2e28bc9993bb4ffa504bdc52b7a8fc2036d25ae93ace365e9ee5d339288c277c81c7b0c6795abdd9a4576d1285a8f997bcd1f593a5b62284e2ff82a133db37f1fcc52d6fc2aef4debc9d808ba2dbd12099f9312c862a9d03c0c96e36d66d84b73ee0fabcfed2b50a9264f21ad91e4eaee513b1ecb4f95228ccbe91e7971880f94b4c9e5969f3a92b2b5b4fda4f70188dd5fc8ff3938cab4bbc4f69ff5ad49f92f94a34380693f5a7ddef2ae9f03275035b267089ec2ddd89cb7b49e5f716cc50e14de5c1ecf7b501fe53f4981a7c873eed227bd6f1eef395b96ccb72ecf27265a644f675255b72b4d78ef7a9d0fede0bb95c6f13dc5f21d841ba4cf7199741f4b3e82668ba94930f2bc9ece4397a278fe72e328552247a94da3f9cf892ae8a116c4c98124f6465083c4c2747d5a7d3928427e307cfc47892fb49ee7a7227974fef2555c9d3bf651f729e8e2aab4a7e6597d320493b9157509c541f9f2f))
(pk 9 31 0x1393e0fe0f3d989eecb939971f0e68a26dd085c63eb5d83d9f68c63ff4b1572c65b966d5509d2827f7692ae998f81bfe729f25239ff9f996756b83c955c85ef1546bcab91ccb3abdf53a345bd85c95346e3046c2723377ea9ff936565b90af24b3a47d0eb65391cea0eb50f48f3cd192d1f257fc8e53bd5b1e9a103896d4f27386ec3c9fe8fddbfecba8c684cc872dc7b1774e4b1fa38b8c0c4f643bdc0616c7b7fcf734f52b5681b8aeeb44f30a7938b8cce5baba5f0e27b21c67eff5813bb6d6107b0cd3d3216eed2c8e72a733ad40e7b886ba2da5621748e73dead199ebf8ae5b313f9e9233873af48617a0dcf76ca3cbaf58321c2e6585f274685d3f12df4ea27b6d1f7ca7465b9238a891c87872cb9f7184e0694d546e068f6d0923e3d03613ff89b35d136da4a677879ebe3251f4fec2cd9945c063d6b7720b4e26da42ef7cfe13656c6406257f53d8e45d4a7bcdc1ecd1c32677b8c2478738d19ce0668b19ff8b56149b4addff795689d473f07e899ee09e171b4986159636a3d878caab8b62557a21b6b455c57128516fd67b9c996d23d2d9fccb79c293625e613a9284cf9273132d8e2a85391791c94eaa3bb49e5b30fa24cbaf))))))
(br 158
(pk 9 35 0xce248371827345577cfba8c038353bf99c9d7a4b057a97c06873e8e32aae4eb92740e7ca5362d24795cc501b8ef2773344e1edeb69395c43f6ecc604d37f87f89ac50141c1bdf29cc4bece3933aa5eabfdeb0f6073151f38ca88a6fb93f76d25768c912fc8ce817994f4617e7deaf23f54ed53949af09c4f1557bca3e314cfca4918f95fc33c94d6953b8d0ddb1c73ef5b36cacf306eef491eb6da94d9547fbc50d9b29e854fb94e4c4af3a361b66355a68369339fe050a378c5578e768f53ae5697aa157c365df79e620677ecaf6a07cf40ff2aecbb57394fd6a9f3338c030571a7c7fce94fe4364bdbc994d7a9c90d7da74aee55a9fc55d39e63f5de57926285931b420167c0e435db9679a5a743f514d27f43862dbf229b946e8fa8de43f59ca3b53be4c365da487b3dd1f795a99f94576c019b33f340732620372937289e9fb968dc054fe5d1f518a936d472cfb7ae22fd8cd744b10d020e5b87d4bf24526eb8d7315c8967e862cfa75c6f54916ee3573d6c5267993baa388875d8ff3dc1e1)
(br 106
(pk 8 25 0x2d54faaa75abcb233e94ef3ade2ad908c98d4897eca917a7e633dda455e5b27d0bad49e751235aeb8943c934b32b492181cf76c9f455e43ef51b42df5fc65ba8d2649bf9c86ff27789746af790d81f379de8fbc99696a3de907b28f55c6ce2f8306c5e1bd2819a6483d4f5b0e52a3e3fb196e1b12bee29ef40dc617da81de5e66a83c4a676ad49a4ce4f3dc7bef9a53a65a2d6cc3e258d8fe0fc7c874f34e99cfbc9895aa9d1ec4d720f7be379271f17ad897ea1665b2fdf6ca50bf830c64bd247f90dcb0cfab14c1e7b96af40f1b3edea1ec873a8dcd2b547d6c2cb40e0ee24d07ec536503935563f4f72fe4d3f24f4926b666c0d4609da8efbdf04c6e1b5b8cfe574c37be1181d1b92de59b2194f57e8877b3893177f26e0d1ba483696baf2e35798a39bb)
(br 58
(pk 5 12 0x93790d89cba2ef746fb35d87d76927a5d51a6a3765fd6d207f96b5)
(br 98
(br 210
(pk 7 27 0x9a4f697f3657cc5760d26b309e1365986bc5bda389b7ba3f84e4657bba067b8fd6af78278c5b59ba80ffe0f2bcc42604f689508daba279eeffa510c95c8968cabe7a64694b609af390780fd4c479a87c84f3e987fef13c43cfffab8d919c9c54b3f0483436bc6b321c96752526eb5af39429f49c36bbd5ab6c3c67bb9613c3cbe8536fa90be4d55d18a71bd693f95)
(br 226
(pk 8 28 0x11e3d81dc68ff396a61155bb5646b7e331c47b13c6322afe8f9ab0a2da59c8910deef523c7385eb3f16a659ca1a15ebcb309c71e722af43ada87b48ee9ce15dbfe0c16e3cfee31eda27fc8ebfce40e0d7603dada18d09c83d77cc73654dc2b4a9e27e13beca244f3dcf5a50ebcd53bf8e4cd70addea3397ce473741e646ca3df11adc8f4e45c2d8d81a4d3fb31fead2812598dbf8d5efc261309ffbd0a1b23ef59b5b8fef573d18a7cfc1bd20f4e9eb329421ec66ef07d26cdd337dd5d89eb34fc7fcaa0cb52d5fcf40dc83672957472e14075da3c1bd4bbcdabd845b9facc25bfa740ce4b6246280d84ba7d198ab2f9)
(pk 9 25 0x1713d43da8b8998ac0cd24e2f9747f319963faf87ee1366d41713ebc4b453f2033de338ca84b7bff4309e5fbbe3d716e6c1743b296ae30ae37186fef5bcc2bd86b56465f73a1a3ebbecaffa8cc68f39156a83fba0fd71d795efefb8cb2654ded5d89bbd24c06b77f0fd44d87b85babfc23126f78c060f73a65b0c0fd1b8da42a3f47d374e1e4de4f72df0823850dfac1ba54d95bbfea3435df4dce42304c2f747f5fe1186ccb6fc3f81b2a158c8f0323b697d85dd31928cc8a67f5b8b7b7e11e5c4a7f34238bb249f78aaa4379581f7603d9573929c83d870baef8a9ef7d1873886d6fc966ccfc0f8ac09150aaca7a4b3a92a7ee756aefd4d81aed6c631a1308ccfa9d499fda4944ec33dc93157a03636524edf9eb85620554784941e3f436a32a38bdf12d1c1e4a3f47b18f398c65ab6ff81c6283d92bd12e89aae4f704c281f05ad107ef79ac7b06e72239c4f4ef4aa97f337a6d6cdcb)))
(pk 9 30 0x1c067f5df93d090db5c868f819eed52ec1c7bcef7ccbbfc78de38a0dcbc25bbff0ae33564c3dc2f2cba8c6f1fe4340cbaa7652ec8096ef59941b53d98c8198d3fb371927ff4a369fd46623f51f9313bc90cba279eb792143c8fbc83d467af587c09851eecc7fc3e1e60d7fd766773e553c9fe2707b774b71b71a53cf2d6c798f2e9e6c771b089cc61fe6703b55c6a747dd8de6ae569f9958fb3f09032eac531b28ef4b2642f2e29995bba1206b147dea8b79564d28caecfa8ddcb24c3e4885799281c8f06e30ff125ba49fcca43b48854ef8d512ee9747ea49947f93038247fdd9e5e87ccadee77463bb0649e923cfe631ff14c686ccf29337dbf0a31ecf46f392ebfe673fa9daa63b8d526294f7b30381a3cf321da98eb53cc2da3c0f9df6d6f3c3b2b30b2ad4a79324c3606859bd98931ed77c62df2f6f))))))))
(br 134
(br 146
(pk 7 35 0x19c7db9559d613239d467cd91d017da373ccadd33921bb8ef8cb8d310be4759e565ba58e6c56be129e11ecfcaeeb2ef7d7f996efa319c6d32037e54c891e55ce51d6ba64cc2371a68bd1f0ee5e0c0ef3f67b3debcd3d975fe8dd017be88bf5ae9972e1d227f1f4e53a54981ba3c23e719757cfc5ebb3cc8eda47bddc69a4c8bc49bee549b4a8fd661f5)
(br 151
(br 112
(pk 9 22 0x3d736bb47d3e060a7d176620a960325bfbfb896a78e5aa757fd91ba1c53c06dbe55cf2e35b96657725d9cba8f5f202e7b392b90e27b6561b5796fb78eb23fc519b64fef5c98d3c3b728e0fd7d655e325bbdce4305d8a69ce765d2b534879f2b43cbe0a13bccf57225a8d5c17756b82e8e937287d1b1e6582b1fb5669fb31d9ba07f299a79d696d70f78f7947cee6eaf8362abbe7d47ceeea9a2fb91011b65359bed1b94687ee932c72352c3ce50edca68ff4049cf54723cdd35d7d66da2aae8f07476d91ddbe69e77f928cae5968596b192f6b747c3fe741429f19df0fbba874dd55599a7ede07de632c3d0129f1d38c8d0791c36ef2638b26af3ad1a9f34f3c8ff12b1d9d61dbb9be3632fed3beb132570f8fbca25af91ccb5df556ec6474a6fb5df0183deaabaaa791b329994d0ea536587606e57188c99195d77d6630efaaa98e369374f15c9c5f07d1d6bc6b96c1)
(pk 9 35 0xfaa67c0e11bbc867dd6a17996730cc4e4d12cff151bb328239d2c9ce4bd013d6b67c9f4312d3f66fe579eb82764f86cbcee627d404e679b2eb508d4e5707baf1dbf93e86e29ee1dc7ddef2b3a30bd4605779ccf33e8edea0ffd8dfdbc9f930a732c4eb377bea023307e7cf5bbdd9ebc62fb39c606ef07a9e74f5032a4becda59ab6a2ffda0269ab9231fa79b2ebb0bc5f06133ad1a17fac132ece7b9aa076bc41f59d8f52f839d11bb9d5211bfaed3a01d3f2f5aea8af9b24679a027b8eceb1fb664c81878a9eb4e8aba93bc67315de5013984dea8f8ab2eaf3cc17bf83338f1014b4e83eef71acd6a2f20c795a1fb44318d987682966b0dd548abf97977eb20b99d48ff553a69c91cefca09cbe571db9d2c2e0f3120ccb9457cd8fe25c6eeeb6f34f49b43aef6b9dd5df3a7ceb07b68a988eeccbb17828fef312db4230387b4c9eeef5198cacc0f2e7ad760523e76e63fc99f6829f02b2eef398ed761f0aeb775209cafefb7280857314d4c83e43060f9d09c5f77471fc0a474795c7e86dde73404cc3c57dce054d69b36d75fe7b9dce48e2a9f9d5760f2fb55d))
(br 74
(pk 8 23 0xce9f32d8e730f6a33dc1b92cfbaed4e773d69f2b8d93b853f7185df59d84f1d7db546696a97d741b7b837ce0d9529eae6bf88fe1faa36dd206d5ddeee7b9ce3f73ed962b954d722529ea94d4cbc54a662d6808cb9f355e6f50261b574fd1affa8cd6e77a89e3b78a94d3e80a5986ed4ee35b0aed272cbb691c94960d87eef75b338671e6ee239d86d5c668098ae9a67dc61e2f)
(br 111
(pk 9 27 0x14a60d94f03ad42d0a084651f20e969e34ffee809076e3312c38a27219fd748e137397d2c63ea4180ad87c0874b82b6f5fd8b5f5723d56f94f300f2fbd68ea925bd4e482faaa86c03a9908deb83a59ece32d6b6cda0233751a7a0b98364747de987d4ac2321349b03e8faf9a52ad9f4d3c9feb9cd5c15d753e2ec78afea4a7d833a35e74d3d327d313937cfb9eec25b728ccfee369f2583713cfee712e6ecd8e3f77387b77974274b2509f950116dd4f707ee23218c7b9bd427279ca3b8fdd3bff0ae1fa71f44f6a1fa9d4041f6b92c67dd174775f47e884e09e03e4e7551b7bdd4f15cb315df5a64a8fdb9d4578253c620a738e8e74b39929ccf85bca79e65194fb3dfaeec273b9348f7f575d9d615e697732050febafaa95553a5dcfb4cd9f17ff9c8f1ff4dfe623fb90aeba0f59a0a38d38272ea3fa51e39ec9fabaff554e9fea175fcf512bfff723aed7f85a129e2ee9f59764b06e0f4d239d47e81bfac4cf72f)
(br 101
(pk 8 29 0xcb2f4d688cbef3fb6b9c5bf534b38ba787bb03e834eae15f55ce9a176d3faa2be29d5c9d0172975eb1d96c5cbeef145b53aaf7299659bdcee5acfdce6ab38cd7620ae879069dc80f3b404f717bd5ce2305715a8d628af347facccdf3b945f760dacdfdfdc5b0bc14052c6b07cc8e5bb1eecb2dbbc1f6385daaa73ad35321334f7399b12c3b65a9cd3c4667656fee1b4ea95a65a6ccfe72539743669e5ff56205bd8e1779f7695a9fc668f53b55a6e612deb16e95846b5545899d5e2f35674f5c23318bd57c8083fc504e63199050e6089d1f77b69fd52f11fefb5d8154e671ee96739f)
(pk 9 32 0x16a6aa7708ecc25dfac2ea7e1e7ad6a94be9aa303faea79d3d79b11f3b1f1a3eb3886c59cee919d4f5723ce5eb5ab106f94666d01f3f13b1c2ed57f75721d973fe3631e7eef1fba656f5c54ee34d72b6c167b25a355121a021f03ec42c5d517d2c2e8d77608a9df35322ba3b36aa9abae43728aec5015d0b155c1e53d360a0294bb5192cf81f252783fd011b78fa977ceb623e775b7f3bce577b4a3ce6fee4ffadc61333a94c53e3f05a785d4f8691b5b3f9be0732cbe65f2b51ab8ff1f33dd78fbea3744ce63e9a41ea77253c0e77677195f6a2be11e1ceeefe58237dcacaeec5b7797d46675ab49fdfdc36c4339e1fbdcef57f79d05b733f0beb60a6cd9bada43255ab09be074ea6a8c36e846631d6d46a747ad4b719d9ab8aefe4fae93f27977ce4fb9eb84b5d7a9ac4f09b9ce73234adbbce6e533b8d851e33317f72eecce31b8617ab9d95aed6ab8e6c1f4d7243411fe4b7d985dcf712ce91e1ee571978b65d05))))))
(br 146
(br 123
(pk 8 33 0x7d88b3f4a7332ce5ea2ac30945748c8f9fb866c64cf787fdc06fdb8d7ebd01038e47a1f7c339fef1aee83bef35fe1edbe67b07429bf214df193df069e45c7996e2d09e4cd5643bded530deee3af3cc0708f6c53fb8337a2ae33debd97a302306714ffbb0c4ac867b90eed71d798a0276714a332b0cd2cc8c94e2258272a309c1af5af7a4792b5fe773eeda073dd9753c3d4ae72be28a02f22fcea578f1bf4679b310d8bd6d65d7f81d56ef3dcfb8d80dafbd3e92d85971e92dcc077777c6e31947a8dc68eac51be235fe19f7b681d867746e80c7c17d86bde9dce59779415395ca73b3146e80e91a71e6f0ec3ba393)
(br 117
(br 104
(pk 5 15 0x23dd5eb558550db5cc9586477a97ee4d67af447339cacd1f221c5854bd26d5)
(br 198
(pk 0 0 0x0)
(br 74
(pk 4 9 0x7eccd65dc6e7351b4b4c66ef)
(br 94
(pk 8 32 0x865eda068fd7185cfa2fab80fdd7c8ec39b8bd94d16b685cfa4317f1ddc5f67b3eeee1df3e85dbe1684257628cb8f7183be66bfdc65de37eef76a877272f0b7fef16196f4b78c64fd0fd0bf54877bfc80f58ca29d449d04d94592c8fea3bed0f5d4e44b29afe8e6cd93a951abfdc06bda33bcb7178df65eb90ed582e8d0b79785a13ccb73fbb2fd61e6519cd90daaca6d7519cefd59d9959def7489f9d5967b8861467d6ef58ad5196f59d8b73f4663dc3f4496fe409f9097acbc0dceaef7a619def748df6a8cc5e9fbce8fd832e7e46fa97ce6ee43a1b8e26c3d84cbc6586333f2f5feef39f958a06e2f7ae8c3bd711ae7a46f8e748dfa30bc3777bd0bc2a5f1721a8d62bd617bd5d8cdee1f)
(pk 8 26 0x243f95aeda2c3033955546f2d7474263cc7d737aab454ead114dbec146576049784c54e65b97d46f359abfada41501df09cf6aed2cac965e1f7da8da2732dde9e4f224f505ef9cdac51b2c94f725bdf398e60ad32b91c2f7a5b82b951f5cca156faddd0f87ac24dd2fe6eb42f432fc55c8f7effb99ec771a3eb12bb23c376b8b788667b1eceb6187da47133dbd1e75554cbc43c739c6e17ceeb3128f3a92b4cf593c474f3179291cae2beb20acc948e7b87eec2fc33d7f6d201f1c5dd12b689adf7eb46e5bbcce6d2d334f7b94ce32d104bb8aeeaa98f3fb331cc712368f2e15cad218bd1a8f15deacd8efafb6939facff15c8716d52371be55c568bcdfeef)))))
(br 74
(pk 2 2 0x166773b)
(pk 9 33 0x128bfb78941f08cdd8794efaf91e2328f853ec52f3191d6aa7dc8ff7cdf1fb91ecb2dc27c7403e3c7ee8da30ec3a9dbcb8ca9cb703aaae732db49d1f11aff47dea127dcf76a8fd3885c5eb32dc0e1faa3f26f8cc7b1d67b39f748fe2bbc20ab9d5eabe122363ebd55770c6137a91cfa7a5e01a3c2f7a0777afab81df274109aff23abcf5124bcd8ee7e9cccb51e88a3120df2e80a3702ff9732523bd44a2ff933bb1f596a311e7620ddbd37c6694658ecf6a7a2f9454f223ddc06bd1e9c556199deff790e22e765b8ee5e518382fef905beef1b12c540ed2caff53355a2c540d058ebe734078c253dcd81ccee3c86a6ea31fecf6cd9cb1d665f35d16a3657010edac579472f4f32bdd877a66f95fc66f00f9dabeec1f55e7606ee87da2f257bc9cdb73fcb70fd0ee2dca5b828c83411b1501e8e3c0339821b99d87c951b8439bc6a332c563c8f1df2853019780fc7ca321e7c56883f7c83b82e70f976ee0dda207ebc0ddc382f860717c77165bc7976736323cbc4be31c3d186b9d8dbbcc65bb8c0e0dc5f28c88b3b6ab8cbdf792dce4eee53adeacf6a38dc5da56f85ea346e5379b024ec0fefd615cee0c1ec33ee8b7bebfc2377abccb7ad971db1ce637e9))))
(br 194
(pk 7 27 0x35ebe6b4cba35e65b706e6758a9d56607aecdb4a3717acd46d525aaa678101a644e2f5f2d41a3a5d3fc17ade28dcfb99d469f25fa8e6cb1d197512994f404ced37a8fd4738deab617975285c47090f0277339e699c95a4ba7d208fd33facea8cfba374f96ccb0b92c121fe49a9f2fb4f0eccc99027d45b996bbc609d5a64a7dc669f0b83c864ba91eab726628b)
(br 158
(pk 8 29 0x17c7acef3e5f9a7f53b4cce07cbf84e5a467f30486808799a435397c4fda3c5f46984b14f5e16927c1f5d06e27478327eec19b077377cb0406b746e6ac9849c1728f13db48f27a71de1f431cae596e7718e57281036a8321cb70390d0c7120c3e0353c96b7e93f4e4ff1aa6bd977dac0ff8ae2aa8249dcb04e34373cd1fc6372c8c4f3f4bb2de4df3639aa81f11921c27d354b49d443af906a669bf832ee4c366ab2d1bb9f6e032519a72f9464f81b097723728875f690f80f1b99540d6edbcbb65b9fcce976b57ade2e53ccfbb4db4e78f46e6599d4679c2a725aacbe7df50a74373b5cd3c872281ac27f2dc7f9f5aa1b208e2d7d38f2593beb1bd265d3eeb566d5c38c76a95a9151bf6cdb5da65d03392ba9de6edced51fec44b33)
(br 166
(br 98
(br 117
(pk 8 19 0x7ac122df2a9d5eaab066ba1a24cf6ee7ae7e06f1e3ae7b06ad691bde825fce59387c132396e37b965f6dd5fa21cefa0a589c4a7ff61aef4fe969d6970e2a01a75a471099fcba1fd51e64715391df570c7741559fcf6d407ebb89689ce4638991bfa759ec7767c38f4fe3db563727ee59d5aa5ba8c16a6b691cfecaa82b5579efaea503e4d323120cd13fa5345f6d947b8c84c2e658fd9f879aeea80fd4274b1c652da46f66f696654a530f6c8db5eb1bf9)
(pk 9 28 0x1b2d51efd9ee126dc1f06fdbe6da652b826dd045f0e039e88ca2c5f8f04658c23b9bc8d4a68bcac5fb318fec3754ac8ebe074ee553e8be635f878741656bba49dbfc3371dc8d5aca6fb313ed0c48c69d03e53deb415fd703e3377728c81cee7e8304bcb2b8dcd5a32185db4265b92daa15b2b5d3964b8f4e86571e5da5345a9e21ebf7411046ccde881f94659547e9aa0e69774ee99b77dc0fdd16aae92c96ccd11fadb84654603d71bca38b69ca6790fd49facfba8da595a2fec4750595b4d471ec60908c92bc5961bccf7b77d94f2735cd50f9532a80fa75a395449ebf237928e2258b6567de37237599281fdbbede586d14999bf8131e17458de9f9eebb693d7d9a63d7f4a0f1fb5e02eba1f2cd290d041ec7a97363f999a22ea3dfdb24b2371751f91e8fd19bb84e12d34106f36a784bf2e2bd41ba4c7166da6331faaffb4fc750f3dc6a85bd2a4c0f891becd9181fd71fa7ba51917daba73a3f92e9b5))
(pk 9 36 0x12b4d8bbe720dc513dc955eb2fda41e9bb3e717f1b8c7ae79d95183dbf8a991b5df47d150f0a8ce97ec5dd31fc0d07a94d94df632c79a5f212b63d16d1f77c50fd32a87a8c4743095b81e719ef09af0f2bab143d87d79bd0f0916fce076a14ad7d6c8f07cb1e51e4a6366456b8e5ab67f37d5ea31572da6fb2dcff1fcf31e0e12ad9dc0ed32f91ffe0cefad303f8e13798fa5d0607db76986c0dba48cffc037ec96ae2f11bcf75df4fc36db81fff4a5c414c367d035f85fbb12034faff81c275c5f9ff045b849be4a08ef3f90d99c6f3dc0ff14f394c73afac512ef698869f9eefa3180827ec0fbcd6c0e475de7743ab1577c1ba0977deedbdf6f599e3ecc6badfff5477c790cf7714be5b86dce039e8370f6ef28fcad4df7a9fc3e2567036909a70e79c1eadd6cd5e72fcdf31cfd14cf318fec0d195adcbed51751f1bf7670df46f30956e7ff794776a70956cfae7693b89ed5788a84c8ad72f9fffe0727e264c3cc0705f495b7bfe3d7fe4c4b5e77dd91e0e3e9fdffe5e1))
(pk 9 32 0x1a7b2ba56f554d6bb6391f1f58a074fd6a6353bbd66d7613dde26b90ea038f027aa3903a45d3faeab7363ff2b5d663ff79e4ff8e9aaf27eee037b98c5d7a4088cb4934ec7dc09dd9c40a52e81896d72b2042f5dda3d7d633bfe12f85f79ad8f46e80f1e05b25d3fa69dc5f3e40b5cfed97aad4d779b0b9566aaa8c5ecd9dd67d51e6a4c6e5bc4be8d0d8181cfa3b23a4e9dc81f202d77fcce75aa48ada5f15788ce454aab43b02470f23cbad22f90ed961470ba0d29ee7a77ad8aa65e2677531cbb2dbc472d3e8f34fc3e80e38b7ca1b2ef36e4c753dea9ad7718bd96266041e43acb40480faa6898b38131df687138bb4640878270f6717d1bae033957e8e13302dbcad76581f79395dd71479a3879cb26b61bee4b7aa1cacbb32fb7eb6a3501053549d6543ed994f16f364701ede362db5668e44cb2d0e878be0ccf3e01d56479bc639a717d7603f771a2a32cbeb61b338e3bba316c8d3976c7a02afcacf34e2deafa89)))))))
(br 90
(br 192
(br 134
(br 158
(pk 8 29 0x778069f4fb498adae4250a81558e729996f5497f1c655e6281d46ee9faec721277eb0c5a724c783e092734a1dc61987f06335d09719968f1fc671f1ddee5b83eaf205f77a8e7d623d89cc911ec4246776393b2225dde6f8cd9721cee8f13aecf747d9c5b81a8cfe438c569493cd3e33c21bc1b1cae9dc16aa675aefd642a1c4e8158a7ddce8f1cd38cc3141a4862b151f90fee5327587b5d99cf251b93ac03ae74fac81af3dca38f88acb2c5498f0deaf314f5aad768fa9dae32e8c6f18ac481471d8d2be0c3ad1f29e31664f76dc76ab697391ce49c3127c2f5cf)
(br 154
(pk 8 32 0x2f23a9c3dbfe7ba68b915cedaa7f2434965c6f2a51f22270bd28fd5180f4aec45672be7e497724d585b912549615dabc6f33bac7f213d51e7637c3f8b8fd05a4503a9dc667256d1123faa8d77eb0b7472f8791e9f46a8d37bcf5750064e86933a3088818de5f1d98a4affaad3af2a3479d6c4f223021786f0def1348301ba783db44e074073f57cf98a3ff38d3d973333806e638303bca7f3e5f2183d7b315ea77b39e603fdefbda8c7219dc67845ef573bd64403c243b58fead2cccc4e43bbc1e473d7864fed339d63621c09ce439d13fa52a48f29d179f74746f6bb2e48f097d1b86c220c944e0db3b9deb62793b26bbeec0d98a2f4ebcd19eaaf46e1b338ed766117bb90b9)
(br 152
(pk 7 20 0x1aefe273159673ce99767718ef317081e8710d11e76cb9f824157cd98cb266cc1f3acbe8b5975dfd815ea40c043d534eeb330d7ad41e86b4a7e628b838fab58e5eb5306bf5ad4c545abb42bed01063d50d71b5cce35a683619dc955deda1dd989c1e36032fa5)
(br 184
(pk 6 19 0x1372262acc8e8192d21d5379278cd6972278a8bef5a91ca67c9021efb108bc92cf24d4b6ad4eefb108bc76248710d27)
(br 172
(pk 8 35 0x12f593acf0907d58f356133bdc83d8628a6e0fb2c32fbf960671919fa855d4c403e7b0cba5f788557fcce11b1d1f59b8c1feb79611d9dd3a4a77fde0756875373a828e4f51976622776153b8c760f3d7cd5819d5ba1c746aafa8e5df023add4bed61103314f5793a908722e9906d9ef2996598894bdb121a4aa9bb653aaf3ba9d7fab415b4eb3698a6798b599e1e40bbe7e67f2c54a718aea0621d27acba1191f8f032dd761745fc9e70cad13d91d387fc0402c7bc6bc798f3b613b82fa4c3de7adc8cb0285a119d718bed2435e4e41882b8d96758bc09c628818ba253a1e21a4c89396b18a509e5086dc6064a433439cf47)
(pk 9 37 0x24d39e096b64680994cff62786c6b27626eab43dc8b3eac13aee318879a76e051e6d55687562a3ee362678f5786ff59dc0722798ef81bb69189d902d227cf0097f2f49b1d766762cf71ad4761b7dc8f53c098f67d1886b32f8ec5e22f3844344d962cfec86e36b84d013593224ceeb09c87ce101621ec8d26409151b0a9c26038910f8de26b392fcd2020508cd7197fd4ab2cc5ed21b6b83c54672757b08edb772ba04b94040a558aad44f616916f429dd1d179ee434fd262a6e4eccf5b3985c8dee76384c02acd8afb2ceb23fd4435669aba2e4d4cb8c1e5f7acdf3eef1364f59a09f2d21bdc84cd6da7ad75898a138317cb2ccc04a1aa44ed286b6e6567815ae3141eb31997c768e5982765967b4266975a37bc36af189791c765f4d7a9f643555aed227b6e3372d5a9a5f13b599f1f1a5899c3d288f19526cf7f339ee1ff2e0c9dc6f65bd48418a5d627ab9790675))))))
(br 154
(br 171
(br 152
(pk 8 27 0x3b86cd72ff5a98a774d411ddcb655129abf71c3143c773ff39a42d3d6f26719d39ee8600dc3e4b48af53872f87b6119bf837e5ade79feefe98a9fa9c0dcc01c66d26fb0a04314a2d90db98be0c7f03822ff583f5fca7b5d3f3b8bffb9b504df0f6cf6ca69fae2f5cb9ef167aea613f31515ea40b9b496e075383dae7bb9ebc5f01a95b990e43555691bd9b3699b0c369a7f02e02a33b30d84c55392aa5aea340a34516cb9d712fbe6bd9f382aabec8721a9a0b54c5eff262059c67771a5dd354e73af830380dbe5a99d347eb5ce1dded23b8f63677d18a3676390e73032a6df52bf23cd19dabc61a08f687534be799c38deaf1cfbcf5f22f73a8c76fe7a99ce78452ba71c3bdf7f4d17abd538b9d)
(pk 9 27 0x3b17de4447ac3703834fce63d6bea3793b3dc1bc77a9980e2206df5781ec89ff072492afbb28d9c8dddea3639cc368b17ce8d643125fdcc4254b54916e19d8b4b1dac868bdea375aef580f9d6bf3a4b29a68be08d8216b2a492495fb22d273633836a11b56636170122ebc0dc9227383ed21ac2d3451c31784356a36ee33b0d88558e42bb66d0c1b06b61ee0cbb5a80c1cf7fe9fc93467f67eef01f916d3f6713bde1bb143790f0e926680f6b8d91551490390e31738d19cfea319b493a2c5f0212facf5c910bcae21193dd5e061997b6896d4a3c724d543b039d2681a345f022558bea111d819bec3059145ebb21a35de6b10abc875398ba24e93af37f4f70841c07698b1ae39f7bcd1afebd53f797e1c86924a3bf59e4f3330ed66713c9aed48d5b0c5779ea4377bfa6a04b6475a979a2b54dff82f7acc539a49109d7fa141855b339b2e53dfd0bc8aed0ab8ad47f4310f484d2fef155011bf7bf1c73330317fcb1d88dc79d01bea03648f5bfa49ee2f40bdf3ac76b5071dc85ffe29c557bc81c76ff96c42f5b3e1))
(br 165
(pk 9 29 0xc2112fa084cea2ebb069f3ccf2bfd14035df58ad738ba9e66ebc6be310ee60ef0419da48aa9c1063c2f7f1dfbf85af81a66dc6628a27cc4c834e0c9d735799c9c612e98af5b2e9d088584e3611a489e8e11e62b0bc8313c55042e98a3679a7d24ce80abc950d2d82e16ef30a314156b55349b3aa3e7f26ae8ea23bf8396a073988c1836ce277ebfc47716cce9a4392662b231991abec346ed6808a89e0eea78156c5e0645c42a4defb8c9fddc95555036881d039be8fbc8c5251b2aa6792732109e2a27336fe8f1ae7d3ab523889fa2d8b636f2af47985fdfd39ad5eb4ebc68ceebfce27a684c0cdf468a9ee9f9e67f0f6079d0fee69d2fc5f39d4f099b6d019fdcdce11953a34d21b3e2097f859406629ade7318a6654c6b9f21a6566c9504bc25f5b0a3f2e18a2a13144eacba3ebfd4ee73992846618faf1c6e68e27f8c946d010b80daab529d1c40c9548ec23f577041780abd9b5b8b)
(br 177
(pk 9 29 0x2747f5d7daf6809ac5426e749478cd021427ad9d7109b09e5abda19a4b6d6059106e3c9d117dc08472fde2da35fc9d37985e5028f19889fc0e4e10c2df653cea1b1998a46aeb9c40ce888451cea53cf31bc7fcb8ccb600d0b51af2bb61b37de9d50c924c4a441b48c8593a8e751fdacbf05f5dfd8dc2cc2db5ff3ff7a2d7cda6c4e432ea35aee7359562079d80d42f7a7436fe8467dd765d3be8ce3e325094f1e72634f1a34f729e8dd767108c7a3ee71981c76c55ee6259f4d1a2624977feb0b360513a5ed1fc4265e23c67fd111be5e361ef1f1df11ec52144584ba163b879f31d51cc4770b08e13dd024e9f1291e68074711c2d34d66288ebb5b14ac442da48ead545ceff83ea93f84fe4ee0f4fa68446662da8674e0c65028cc86da6365de40cee68b989dfd40462a370d8bd34841b5796c4e47ce74b3a4eb58b65e2a73cf8949d2f5396d5ada0722bc40ad27f82688b84e62a029a778b)
(pk 9 26 0x11758f39d2180b75979022e6b1285dd40b40b98ea736bad5b4ab8dff7bea302e698c2692eb539dc25453a98d4f9181dff35e04e612bad3f553740b9a4d276496dae4ba419fc73e717419ccea7589e0301bbb0ad5741b3347ccebb0ac9314aa85e0443c330ed275296d01472486f8890fbf0a9d468f4f8a9aea55e0190674c45462bac478169405340e7f038f5ceb688198b840feb4eb9896ac36267b8cc5e1b40502da11b9cdd47c540ee3693fcf91b527751c581339d1da4475d4f8319708fd01d23c580f833a8ab6a7cd6826280b39c1a0c7eb8def8cd1636310185d5986bc737f33a8c9c475da09d85b492184d3aa901462aeb9c317fe6913d3ac7405ce5d9f27e2c1b8c2276409a736c48b3f4cea30f1eb24831bc1e62e757b480b5fda91e074ac068b739acbb91902a8b38c662bac0b9a4973374314467f5181677e430a54598c0e734d47bac5b06a91cdddefbca8cfe3b3121))))
(br 146
(br 86
(pk 7 26 0x9f9eb7f84c260a481bd1b3d9059cfe3373af99640748cb0dc8d3b5199cfed7391c64c71bbf78cbc3037338f64d3f465a526ed0824c3d96a7a2c53e14923beef319ea9586a37b9a419512f5b135964a3f97c790aab32d39214b4654655d8ad71ca1843776bb6cd19732922f5b34f79a5be0629e17b581501750cbd294e71781c781d1f3fbcb118a73)
(br 198
(pk 7 28 0x105e6ee3b84d26cb3663732e3db2a85c869ba0aa1eef3699734b163e31d2c309ce727a18a1731a0f3967b9c0d5199cfe63690ba4ccac2c3098a2dab14a98646e6dad6c0f35b0d2997094168819d71e7ab9897c896a675)
(pk 9 27 0x22c49e5afadb3d9ba275590ae472a9254ce5c628265eea9a16c4eeac5e4fe5544684fc6ee991ee763bc7c27e139234a8eefeb645837908b771de8d6c777f614281d9e5e30d6cc51afebcb38f3317d486d66921d4c0a7d83dc69a53c799465ffc53f97cc4e54f266aa1d97e083f4beca4e38a12a7bbe3e719c8ca4e556caab38998f739c9ba9a7b90d4171aff3bb8a0e151979c145eddc46892ac7099cf349b868f8df118c4ec778f25798546ed126d4d967a9dd86070f6f575955fef76dc2e65039143d8ec1ff4f3f8b14eb2fbbe4a3e3e3be89479b2ac97cb5cc3a4a769796898cfe7703a3c9cc3531d5a4c513f252771995341ec365309ddd963d3da49ea984c62bca097d844e8d78b8d866739d2b44ee75a18ea2d95692ed2b9af054c9c75d781aacff32e71f71ebe3b693bcbecb17d8f3c7f4328dc8273b77428fb95a579545321a8d1a273ff781d7f8ecafd24c93cafab17da53718a826594f46837393f9d526076f8f3857146607845ff53173)))
(br 158
(br 116
(pk 9 28 0x28f2fe44ac3daff21c2328cdf0f6af7f4eb0c6f91275eee301c189f723361d38a77211a8cf7033b2747ff5888ab2c53d5e0354d474e671993efe3b112735c448e7ae8e3e4fa3e628b7f665498a32d95b7453196bd0502e59fc0e3c27389bec305b6a04c34fdfea32be7524f71391cf5c7e130a1c230bf2417c611fd661af6738c893e7211a8c6297dfc9961d38af5f314784d4edaa94f89d046295e814faa65f55cc8ad8f6589faf73e47965b689faf3156665554b1629bdf35d7c0aab2cd1622a761c93ee6212b0b23c7c1ed1f07de4fa6459a662c1fe279f49196bf932d7bfc51b9f5b0c2329dd66bb2ccbf7d54a36509ccc92dbd4c29e556dfb5ccb9f77a09a7b6514d4e629eb61ac577a9ceb18a0a39368474e6581c661bd3befb9971fe37222f8e6051c758557c458807813ac4e7265a742c37eff51bbc9ff5aa633c3a4696b97f86e4fd19d5deda7ba75e66447810f63cabd3acaa25305a43cf83aacaabd6e4ad39923ccfb4d9eedacaabb72ccaab15326aad702a748f4e3c9b6bc4a63f66595416a6e4394f32dae7ba743dc78cbe3204e48a1618a8f06c6075d3b6c78881bd67f23ab4c4bedff5)
(br 118
(pk 8 27 0x174f7c8dc18ed1f070186e03cfc5def034fe47d28d1dbc5a2c332cf77ad1f3886203a05cedd0c03db9f7c21df0dd88e5d5b806fe4301b4e17a98a3e628bbcb02f8dce215dcdf4fd26f7cabf5a3e6603b9ccb09d5b0b1e2390c147ae348d31594c2ebb938f5cc834631b8ef76312fc0862862bbd680f96e8121d771bde2debc4698aca61ece232f96e730f1865939d9331e038077f8f8f8904855895f3ad8b2aabdc6e754cfed5469fef420df2c735a36f94ee27f4ff1cd48e59654fc40ab3921f7616cb0f49a7bc8e692732dea69038f6315cb5d91d9d3089d1bb6bb8c4268513a04cb7af18ee2fc6998d277c238bfb9c931f8b)
(br 110
(pk 8 27 0x3a8cefbb729f0da0455f6b3058edcbd4d3dfd51bf9c6be3bae8bb1f2edee1fdc816b14d606c2b7ea99964e62e751f90ba6761ef739ad3faf01ace480cbba4035db91fdbeca60b2398bd69ca7c33c4c4cb39fd63c37dcb188705249966be129c191afe5183986ec65b187965cc989d71e00e7ccb3fb0a8d1f6881da9a3762fd1bdb72b51f57c9bec0a5781c689cc4e34727dcf788f2fa3eaf239c8158f9c8ff58b)
(pk 9 32 0x2b44e17dcae84dea4716e04b590fe7093fef8b77dc2781469ee1adff49df769f855bb9973e8fb49d95b863fb18ffae793923c5a8c19662b682d25521d52ef4983756cfb64eaf53adae8b328b519cb5f03514d1a077399de31e11c4bd78cd23b37e483b9f3977a2dc6674951a3f4e318473150d566586285b8c65c901f799c035d1db91768c06c3813ec86e313d3f198181f08497236817189ec3a423455bcc8685e281e11fe043f48fc6df47cba8f339dca56ab3b285a4126593c07aa1db49bea3175fc6c85bb04aad4e0ee7194cd8839616d06a3e77338cc866372de6928f03a9d3f18c6b8ca9664553f906f81ff556a36d823fc0a9d5fad90f981b196f9949869af317bcef79c27f59c3a7c284db5e2a8af6a3339a7b2e6b57e8dbd40ab371cf8067f09b5c7f0761bd436d968475a61ab13f32aff20dc9fa347cee3fb1b9cab39791fa8f998337302214df7f2ff27f6a04c6e735b65557207a465becee4ce12fc79de7f696277aacc5eb4e613bf18be8f17eb))))
(br 94
(pk 8 33 0x65f7b4426651fe4e7dcdf1da3edb9adeb2d9878c0ee702c5d9ea9a3df63bc092a4dea920e41ec25b61b2de225c8d567581d1a33f1cc62de0781197ce646266572cc34799f4fea397716ccea56fe9740e8f8efdeea7af1932c8de33467a65d51e08f51349d2937c48e47e128d96083c13b8c4d351af15442a995a3026ba98a77324173a1944443128121d3fa20a34911dd0d02a32d8153ef31b8314ee249e18a81185cb2d9e1773aa6f52a8b)
(br 118
(br 184
(pk 5 15 0x2398a92e7250bc2cbe8dd26d2e732cc57217e66058b0c52783d1ecf15)
(br 186
(pk 9 33 0xbef56bbff34da32e696f1e17c58667f8932f32c717fd3f43ada0bc96ba2cf7c230c583c5e04d27bf47cbe3fc2373a9fd51e1b5f86622dddeb67b2dba1851feaff9797e076a0558e10983cdd47c2367f78bf37d1ef5d689cf58c5ddff09a193477199de876a066fb92498e9077efc28b599ebf5aa8774dc28e04a2c0c159f763b8bce575fd1384bd9b2dc14c91a3a074eb4fc0d37311962351c57d6b5430bcfc3a3afc9fed53b0c233d63d88d5fc90797f80612bf5680cbc2e2de4315c2c368bfe1ec0e1b08ddc77e3013fe1f36077fdfd3744f688a8bf0bdc3871c48eff1b84c97bf0e477f078461ef3c3b8dfa3709d8e320fca6f7c23155390cfe05577cc85db2396e846a7078a97f662ebaceee333d4e6a333f1fc194a6cb1ca3e9175b42ac37abf91d4ee31d83c2721835f1deed1f0b)
(pk 8 31 0xcb1cda83b1b5b35e0455e261e33fa3e255137ccdbac664fe3c1e063af496a7f4d32987c7196940b16e6ae2655abfe37ef2d19aad86a963b49293c9a262689e735c73a4fe775d0258ee719b903471ee0791a1a095f55406e163116ca97c650fa3e3b55aa5eb124713d0a5d7399ed0a5d4e98b902c18c6a202c49ca1a32e3a1ff87b7012cb62061307c946390d8109c28b7fd8eb08ef711a7591f65ae240d8ec49465cd0486c3c65f380b12f1252393c545105)))
(pk 9 27 0x3bd1623ff0eba653bb9c8f92476111d8e1cfe1c6d851ebb1d49cb523a644c4a72ba31dc9976e2f9d7260453d6adae7029ac8690e9a99284aa93902368533dcb495549372db58fb77239a95b1c97c0f73bad581b99493acbf54fc88687e85ebe43a2d46eaa933e89a27232c94c92a90d34a16ddc6ab13b5dce4702b123c5f2e91f62a3aa70652b671fc13ddc7e78ef46679297e7f96ae479f15ff06d9e8e67b8dc5c22fe49ef84e1ef3dc553b8d6c3bf192b6e7f06e697e2f7f46f7913896a60637cb693c2559e7a217f53bb8bf50794f38e071de9e4a27738c5fc0e3b47c5e2540b298e6754dfd377084dea2cdfc1f2481d118cd0723dbfaef0c7ba4bbcce657a8bddc395b6947cf709b191f3fbbe3ce303b44c6e7179dca9c79a20a7792a664946c2f330c991d01993028d705db9ba13323f7ce2a46b62daff475f877f46e2c13b9d538f2d4bb8fa303a145e67c097681d123e49e9f8537cb2c4a253f9a43d1f7916bdeee75a9d5a8f1cd498f1c65898727703e04b709e398e6f179679ec8d566789ea66472a7894275309516e3f884b8ea9c5886f1259a679c9d60649c59ad379c995d9f)))))))
(br 134
(br 152
(br 165
(pk 8 36 0x1cba79174231981d37499aad0bc6c93b62e451fabfd1f03a35269bbc55356846379cfb66dbc81c2f35b47de49ca8d2e0cfc9f70f6bfd260dc6f08d5a1b72d0bbe6bc9a6eb1d556da487b3645d5e25fc4d07b7f08c0ea361a3e9f89efd6daaf6f80b91591cd73a4bfabdb53f098f0bec50e1cba37f90387b37c0665a4db15b6daad4fed4f71fc79a8d2e0612da0df5e071ea569f9d82e6b2a1dd58970080f8c78bf8a2a99ca48ab8c2612dace479e25baa62e835187b32c3c9997b97d8b789732d01f8a0dcdf499cdfc4ad3f27e6f2a75ebfcf7339e6ad5ae31de1)
(pk 9 31 0x4cb2c5e12e4489cfbe536928f231ae97db568e7bc1edbe32fa32688370f7512cdc380fb2d554dc2627545918df4553cd025b6cb3301bedd4c0bc4b6cdb0dd96a89750c9332d7c65aa6129948c0f7660f6cb926b7f1f67acdfa8bbc25fcfb996e7346cc873d7327deb8971ecd20f999df1ee654de53f5bf7d97d326bc21bc39cd5d4fc65824865d7f5e2874266b47d531ecf74ff5c9fc784b8de8b844bf39b6be9203e43b2c5c4b90d267ba7e5f4977a3e9ebc2f07b7df90bdaef20cc6ecdfd2cdb269ecb2667eaf53aa60f624f77225d7db76a0ab6debb322aa6d75384da526a49a1ddcf97591e1ee30975b83e1e1c9feba5deb349cd14a728a026f83c77a5629f6de2ad07b0a3b532ff2f0e7d72fb0914f3196b457fa5d4e1466b640efe07fbcdb12e439c753ff259c9358d7320c2287b398a996934fc0777097acbaa30519331a76c36fe9ee77039754691b91da95a1d5483dd4c737583df38a9b95f35b44df67))
(br 137
(pk 8 31 0x9a61fadfdb6a9113ac3d9eed28f3ee9f9dcb3219396b88b49dc0afe547266676106bf5b4bfa7eebfddfaa426c2772dcfb8335ce764db4cd78db33369e1dcabc72fb9b6233ba87f20d3f95eb4fdbfea03019f7db61bd62de8ee61fd866b493445b6133bb4bbc1e0d6647920a28a6dabdeb68aa2c30463f58669eeeabdeb689befe8e2a018ef0ea387b3ad88af473b1ca0f0a8c45199cb87caa44501d42d101c1b947fc28f30c7fc35e3eee5da612bea3b87847db57baa5c23e11fcccbc7f4d6d43a758ef5e2ac321d0f0bacd0c4bb090eab08d5edadb11179ca8e736a07925b7373c4c8890ed9bdf519d65b87b3ddb67ddcc9aeeaf54bcb6b647f0321ad907bd6330340e7b91d35c8ed256a2f2189)
(br 127
(pk 8 28 0xb9cdb44f7befe3ff2cc870e437f4746f9a7706f9a7639bee399995eeb7187f4319abed4e56718aa6a63b912b532b338733a7ec21ecd138715614fc4fde75b643fd9935be0757be665ad7c8ecf7cf0fbb111578cd66cf4cd58fbacc861ec710db8c669f8277f125e06fd8fd8fee69913af9321e1087733ce67ba886314cbc5b4be4b54e2107d48ed9e21c3ac8c555156a69d72439b7c5e43066d49314b952031e39f266a35f30c8d847fafa4b6a9fc88a3e9712d6267e894225ca9873f1856b1d4fc7f065e491789f5)
(br 117
(pk 8 25 0xefd2f25f07cf37354d6fdca33219dec325677c93bffaa91ceff08cfc99211bfea24f283135dfe5ea6f1b7bceb365cab4dd13a69ac66a9da95ed27dcc5345e434717fb94f71bcf319895a4c769f9dceb47497f55551abce5f200ed4a8bee8d2d53f2f46e92544cde1d7f827d2032f038ec66347bdee446f08a1bb1d86ad49468abdf1bcfeb3a4dba59d4c7dc453bf954c0ed784507aee4450349889ca34a149f508e07451796d3eed7af17bd466249e68e77688cdfdc3ee5e92d326f26736a37d5fce5bfd537f4852e0428e92b332ce675a64cada28bb8f706f55bf1bdd4afcf)
(pk 8 31 0x65819cf4bfaa73d6d5cefb8d3f1d8de22af16f016f7f391792390634bfb990ea707b5c7dc8b8d6a4967db0cb171da7e679fb873061cc6c0dfc06860f7199c6f57988ee95893330191139ee9fa9c3ffaf95c6675a8deaf6f8770cc3d81d2eaff5bfaad08de433774c8184c339a6b7f1bcf53b6934f92e313996421be0efd668853f199871107c91f71ed513ac0df61ad0ee649a99336627cf1fcbc7fef05579466fe110357facef249ae63fb15a90eed87fdb9fb887b45efb13bbc4892bd815ce2a1711dbd9142ee76bacc8606e0dfcdb10c68476a5c7f73237c754c073407c66734e789c5e1243a38722f220669cf75)))))
(br 154
(br 117
(br 146
(pk 8 33 0x1cb4bfaedda32e855abfcc4bf6baa6864bf1a038ed53b4725136b0e1444aca8e6d2011ebb7df17eeb368a286235cd53316ba370b8a8fe87866d7517d864e7ac4c4f1e646b45c65aa7713bc3b8db44f3a9d6008181be93dc0d00fd7ae57b4bd6475e7261730c513dc54bcf5afc3cdcccd1c1be8ed5799dda45e065f80ada862746ea9aefbc477f77297ed7795fefea2c47f5b289b90f8d040de40e7197f5ecbf71466e51c4010b9951d555539221e028f)
(br 155
(pk 6 24 0x152da82758bcca067dfbdfd405aa7bb483bc9b4a3b6adf914fd46bb34d78ec6607145ca8f)
(pk 9 28 0xe422475fe7de35463cfdf1d7c65344eee80fbcc3eee5fcba9f9dcd782379781fd2179cda8eef72cc5ed27b90ed754d019f344f37ac7f9faf348bd6bc6328b9869f038bc0101bb4fe6b398a23f8dd7fc1fea33febfee7f7c327ea63c3838bdc82fc8ca2fa88b1e7a93e0173d8df5ee6da3317bff343bfaa08b953620bc90cef0f6a395ff92d5a4009eb3445ebcaada82f24bf03a3fc9a3c6d70bcaf772271c98eca7ff44fdc648ee5257f8cc770b1eafe4739e51cafd5313e8679c04396b8220fad4f13be1f0fe2e073b910ee8e279d6f54d7197784d537182d1e22e6238bafe0779047bbea826f8effd72bd63cfbc010163cf71bd3f2f09fbb85ffc1926358f31faaf6fa8d3f1c5a2398dc6baccd6f34fc87077afada42e03bee3bc040685d67e4f70310e09e6e66c8d14650e46efd2bcfe37a77caf508a88e4f3366b569ccbec385d345f8f09ee191cd9bcd262f9c381c8ef5a370b8323baff1c44effabeef9414640e0a677732198ea1d549d65f005b2af21c45f5f585c164df2136aa3d013dc0e7c35fe68e1756aaa43a09ca169bb3d94f4056605650fe5113b8c2e657f5764768b494f3cc1367746e5fa028f338b)))
(br 137
(pk 9 33 0x11a0fbc1454323ff28f33b03fae6b89caf1db9d076aa47f73bbe6cf59a0b89d0c6635d9eecd721838ff341f6d457d87b3dc0ea36ba3e8275bbd9b9f046430281d52176222b0c66e512b549513feb2480aff6c0085c1193edd9a0bf2bbc06ed152193e3be690d52c37f19b235681ccf5131c2fce08dd65fa498f90958fbbd6a8a1d47dcafe0691cf3b57f89e75b5c2c8d79738eecc3cfd4bc7701fd46653daedbb53d504c4f592d7618bd6ab31505cfc17d1486dae56881dfd24eb3bacdaefea7f1e017f7cb7773d41c7177ed90d26d101dcc3d81bbdd3f1d9be0b47abc5e4426f90351a9facd52793b73d21102a8c0ed28f99d5e131451ed1059ebb5d43ad1df62a70e2391548bd3ee703e166b4d0f00eef5dbd7b2f28fb45ae3bcf94adfde26e8406097d1f7768fa8dd21f9c05f9dfca202b9dc64ff1e249ffd40a27a7c8628b5dde5fdb02d884c73295cfcd0d61eea52b11375ce5bb6c077f6ba383)
(br 164
(pk 6 21 0xb31b01a19aca90f046d7397acfcf5831b5549189eceee3407480f7621d180f2f8b3cd78b572ce3b9f31329dfca7311)
(br 127
(pk 7 36 0x1fcedcebfe7d1f5d8cc65a1df2802d10dad51ada8e83b4573498377f53f53b8c58b6a732284d3f689cbe2e329a0506cbd3e5b9fc0e27832d4a80d5a84d26c4f54badaeb30bf16ea4fa19ca427b8f5e5925ab3bbc2dfd4ea4437a4b1)
(br 77
(pk 7 20 0x1766353bbda4bfdca35460740eaf61b6bd5cdccf9eb06030554989940136a3a0267b211ebeb08c3d8e4bc738647311b3d6a703aa912b08da2e51bfc837cfd780c8bf88ea3e31b7d6d4ea67)
(br 152
(pk 8 31 0x5440c661dc74afdc1407f62ae61cc1bfe53c56aa00cd1fc330349a3a435f636f91574200a4c6f556a3350514735546c4e54736438bfdcdf70bacc1e2f5a82fbfb6c763373198376dbbd3f07fac4f6065469ceb54da181ec0c669ffaf5c1b00886919ae4e4381b06fbaaa03d9fdde1ba7e7ba1da9a5ae438cd3f2f49aa6e403bf80ed4547dfdf49aa6a9b69539873c9dbfe0382d759bbc1ed61a437005860f49bca7ee577011c8de0dc863fb985c1efea7e7bbbebcdb20277c3a3b72a97abcad68c34bd6070628b6bfe2a335aabe6f1818cebbef5121d26a9a02f5417daa5a2759b61b417db44eb52b49aa611b0d521347d010dc4f358dbf50ba9dded2bece0da9de4a8caa6c1ef9bec14c91aaa7dc2ee366c0f71d7c9)
(pk 8 27 0x34bfa2c7f3b36c06837245f18e6216b0ee787066b0dda8d75311d7e0b706a391151530734620351c1e214744fb47f6da2c0fec034775862e5d45faa6176d111f7a562f11c8417b545fa96a17c310bf942b366de5ff779f76d80254488fbbd40dffe0c3fd45e5460a7ac5b913d60c762462ec39370b83c23af11d462dc8f1842db27b36c76ce03f6dde51b90357ba81d1fc7dfd4e5de80e18753b7da6a3e009ee636953acdeb3171bbde4fb8e5da9ad9028abf85301e06a9b683645c60df6c0103ac306652b4354d9b7f113ac0d07d61d85301bef1d92092b7413b6bedbfa2153a2ddef20e60ccd3bec31caa56668fa9d0768e68efacdb0353c27009eb6b187b508b7fc5fed8a99ad57c299f733abeec873d755)))))))
(br 146
(br 127
(pk 8 24 0x1d855328605d1a8744e5baa6cb7f2a75101a0ceb18f9c990db0978bb730b89d168bc020f3e6d606e2f7380572b996e2f46e067ddfdc734c2ea4d03469d4d701269534efaaa4d8f914e6efc39556b66cf2f71fe53cea2f499973c8090c43544fb89e779a18e0af83dce75934196e187e5004361793f745eda0f69b3dd346f2dd5355501fc39eb3b35a0a19336fbf93cb08eeec0767194d6bb66c0b9e964c93205271fd96c25b9d60f338f3cf71a347fe73ed515f209cf1cc22461d345c633ccca871066fe1c3b7504f516132c14df877d9d6a75e397bd9e67b1c9)
(pk 8 24 0xf50ee48ccc6180c1fd5ae480716b98e70118ce68e0367a5896867ac133d963c8bf168f96eda3b332fddd555de7deec6fb3cead35e146d7255e808022a473990ccb3bf18af92ce08cbc32ebc775f1da340c35f79955feb36fab94f5c6e61e934999b49e2bcfbaaaf54146e3b03558cdcabe3beada7d67f6b8b7a586d27737a994ea8e2efd66540516c44b4115b04ea328945329eef32c8ef37f4bcbf0f0f86ad1d9ddf6bedb5e2aee951053ee3317cbc54576da8fca72375963b8c7f58144b1177eb742c3238beaa25b957e1fe05d71dc73f5cca18fe779febcbf3bddd1d2390da64e1))
(br 118
(br 137
(pk 8 24 0x1a6d722350fd639038fd32ad5ebb60f1d5371d5cc900ce477db4cc9171958872af4c9be9ba190e57f78cd665bbf0e7dc0792173154bfb9c4d924713bbf3c5e2aafe5e474d3dda4be5fe860cc4430280da5f70f62dfd555ee80a7e81f930bc6603aaa2994f4998fe1caac6e17da83c697df6c0d97b443dfbe6dcfc3ef6a8dfbc8ee78ff5e5556b7696178860e77e90479ed17be1ba27875f875fea88875aa56d508cb3d2737f249883c2367bacf5d7bd416ebf7ac4ea560712ab690b8bddc7217fafe66910da21edea7385ee1789c867f5ee39d2775dcc3de46e1e1be86ef4ca38306d9e67facec0703bb0b)
(pk 9 29 0x1ffecbdc90df2f917d45e72438ab6c4f9a17ba9363a4724c753b828ec8bda1da386ce45ea9937febf138ee3b23f745fda87f07619dcf71dbdf0da7edb5a97e963b8df55bfb99b661c2fea59692a89cd0c3bae6a9c593a491df87475530f861c5c2c734582ecc7dd8863167ddfd3b81e370e1cebd54755e86778e1d0e7e778f624f79aa86075f8fefb3eedf09d5eea77e88179357b8fd62feec662ff03a1abc4f6875517da6bba659364cea05afcee49b33ee02c9eda2735b91dbb19890077f2dc4a58e43bc95d89c96d52f8aafcaab7ce7eafe4709a697c677cd3c7e9d6389c383e4b06e2591ba64cb6d07ceb0b4fd5112d512c3ad0c4bb96e774713ad5523bfa72fb8cc4709751ffd5ff692f0d3de1b9a4cef88ee1cd18b03f761edea2f21cdf618cdee3faf5b231c8f6bf3b05e688906e25605bd5dd3fee8bf2deff5d8bf92097b85e8eb7c473bda8f7ef3bdcc1e10ef8f934cb924bcf12c9d76431fe95a7e7ae10780e4b065f8863bafe055a92ceb21aa2f5620ab147591bbe64433fd550cea60f034fcbc3fe79d95eea0f606b73dc218bdde92b713a376d4cbdf32ce63295778f))
(br 117
(pk 9 30 0x1e44f657b69883ecf6050cf9faf499fcc50e37f78e86bc0a9fbfac25f94ef86f33ca7fac24fe4baa818e7f94525c6e67e6c8b71dd88bca3b8eee32ef7bba388debfd86a325b540ee57dc277ddfebd72bc39777afbcc40ed771b950cfd09098a975c5719219881a8d23aa41f71b54b73f87b33c9eddd3ba4ecc7cfbc037958645f791cc6ccef4b3e75e9a39094322c07d2d3ff58396e547c8f5d44160509eec7193f48e8dd175503e780f84b9a9dfa896e37aab3e22f947ae2eaa0b02f3cf5d7a372b5df1e56cff193e7f3d6055793deb91a6b797cd6647e7b0d14d0e57b0d1637b3df76f916f24b6790e773ca1870fdefbb0daef71a39e7607c3ae7c96434532debc9aef412e97c869325a35f71f7e359aaa6261bd64746f9e57bb86f46e7ffee549554332d03fcba447bd68a65ba7def9eef20554d9e69e4b696f8d3ca873301ba4e684b549afe6bc79f70016fa189338a9f7bee3205a1b7c0179f5926fe7dd77de797746e3b00b3e9346e7df49eb33774f78e83786b06bf9cb1e9a8e953096bdfe9f6f9dddecf1bfc64fb9ee5bbc83)
(br 137
(pk 8 23 0x2c3f331e0d6abdf6c891c40c237cfbce58740a8d3d73e03fa91b4adfd86037724cccf72bf6c0628b6d87a4433ba47414eed33e6b4c9ebb47f333eebb36de63fbd75572a3d87341fc1445af1aa6fa95bffa9d6833eb355416e5f252b6d9dd260b47555033eeb319b4adc11b0eed82fbce5e53ece2bd6e10f6bbf393fa3ed7365ebb6990dbed6606547d73e93014cc16e51dd1edb61bd5eb8d3b)
(br 127
(pk 9 29 0x35f29ff9d7c54c44b21d7101f3cd0f206c61ed919fda2fb99311eb0735efa8cec2f8ec183412638d1539a54c8e836b7b5dfd29e762a9f86c258e4331c167c45b1fd6a7f52dc3fbd5f6a89d68faecfbb9e6837499ee1239f7f414df35eceee52fa350d3f6ba9d175e4584e4325b6b0c1d5275ac57be9f96e8d57bd4f76f82beb1bfcaf2c33dceeb15efa7fde72b9d5a7757b383b9bc603934b14afc37af9038cff961bbc1bb65bebb2a704aff5a7e6d3b266ff268346a29de3be663e9fc33cb44679136ca4d89e79f7ce86a69fb8a9ba0734bffd69f8233b52ba70003e40cfe1567dde54eeca793feb0ecdfa28acd1ff3714f0357af80e1ec0cbeefe33c87b4c81d5206c67cd522a7589db27dc66068b5059b5ec8ed4f5c7ad8ddf66599af351f01c1f39329f7b9ea6c8157b2fa0cd4752c27b1cf)
(br 182
(pk 6 19 0xdb3b9cbeb366aa3fc66e85ae6db5f1ca7bee685bdc92e7c5fee82dfcd2fedcfe181ed86a37acec0a454325f549d60dd3faf267bcd91cafb3877c60b)
(pk 9 36 0xfe08c1b1926df2cda78fed1150da7ed90386e4b18df713bf769a46ea97a9d6c3db11463a9e785fe0edfa2996e7b9552f8386d46f2538198c232a49be41f0336cb31edfca9a300dfde57ea6033cd4f649a5475a1ccb390dd72d98a66deb8d3e0e7806079a6351b0ddeee0bb9b9c390e0fa8cb7cd4cacdae3fc237bea566b413faa4a9aa40d058cecd235bf6cef7fa9a58247e427f28b5235bf6b7b6f3cd14c3dd45536ba1d6db9f3c630dd764d3b0bfe5c899637dc9a5f77bb84ba90f6ef4fc1be93e62775d79b6776d21cd66ebdf55ab42fbccd06a561dd7b0c6b0337dffd445a03549d6e72fa02db9556fb5e79ee4b7a849c8463b6cb3daed054f265767bfde119969bb64eb7a9ca19599ba29eb38bfb091eda3ed28e99870e03a37a3af7dfc66036ddf347cfef179e28f64ece87ec8b54cc6d2a31fe776bb670e6829eab7ed92a67dc0a636c8ff469ee0fe78c75e6c9d8af9adf26d19b6543b13c62698cefba09939f1766b3873cd46e36b83eeff9acce496933ec12ca325bc668374efa650ca2d66dded2e844f61dd996f775f693153963934167dcb5104d87faa69187fabc16c3aabeb1eb02af83dd55ca4ffa82c8eaf67))))))))))
(pk 0 0 0x0))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H4 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · exact close_prescribed hq (not_goal ha) closedAll

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H4 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4.result
