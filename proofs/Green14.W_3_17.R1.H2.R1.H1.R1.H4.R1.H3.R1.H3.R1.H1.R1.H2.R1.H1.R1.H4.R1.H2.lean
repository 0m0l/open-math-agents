import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2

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

private def cellTable : Nat := 0x100058800274000da00043000f8800119e478cf2bc5000eb80009c003de0001e779dd3beee400408edbb50000d800001d875e0003a759d58000f9d474cecba4781d13c2e81e673cf3b9c7a1cd8003a4002c4e5b94731c98002440037a001a6719c538ee240012e00084709c1386e040007a001be6f9bd8006ec003a8ddb746f1b9800304000ecdbb6c6e1b58002b9b46ccdfb64721b180057c002a4d7b5d00046800429ac6acd6b55000e6800181a869e002090002534ad2400320d1b450001680076c00044cfb3c6819d8007499c66cd0b35000e4332cc1a665e0014a6599580053c002d4c9b2465191352c81b063e000c7000b331ac6400282000870004c312c418a61cc5b0d0004a8003718460e00125000e3800639805fcc0afd000b02fabe400244bdaf46097930abc40023e0008a5d975800561745ce001830007b2e2b81725be001750008680005400048b5ad5001082d2b440036cb3acd0002c2cab216c58e00065000352c2b016257cb6abd0009f80023c00330adab4571592baac16e55cbbaac6395580017400368a9aa5000892a2a8400188a7a9d00028800794003a0a5a94531498006594851e000d45194529aa240014e000b450941800324001409fa7c5013d2869e4001fa001a24e939800669384de001724d9358006940015499a644d13180015400416002250010c8008592c4ac96a550010e2529412e49e00036499258000a92448e0001d001078008192047e00203000ff23a8e11e46c90a35000fc2328c12245e0002f0010a22a8a40040089a25000182228811643c97a1d000728004b90c42c86a1500071212844001c2001864190520e8213040c9da05000b4800464001007f9fc400fd800368fc3ee00069000d01f27c4001747b9ed000651ea7a0fa3ce000ad000fa800134003f600229000021da760ee3ae001ec3a8e91de740f039e0006e398e5800648e438c789c5000b68001ec0035e00074378dd1be6e0e036c709b50005b80060400112001c10002f80078c003b8699a4350d11aa680d633c6b99c360cd1b2660f232c80994550c980056c002606398d000ab18a624001a6001b3000c680073c000685f97c300bd1825e4003385d974308b91865c4001ce00149000ae800678b42cc5a9642d8b180045c000a6000662b8ad80078400092001f300109800058a829e0000f0000614a520a628e0022700111142500a227e002210000313a4e4000404d934278991524c4003f84b92d000ef12a4a0aa24c559242b09115e484002fa000d02388d11e460b022c5b9150004d8005908821e0013d0004910a4208620e000b3000418001c4000b6001e9000e50fa3e07e1ee001d81e8790fe3c0801de0009e1d8751023a0821ce00057000e18000a40006600011001160da364003d4358d5000040d23406e19c378cc1c0650e232400270318c5000750c23040017c2f8bd000678002a4000f82d8b4170590ba2c07215c448ad000a68004d400328298a415051800294000882789d0006680018c00080258941304909a244001702388d0007d8003f84410c22884140418005dc001781f87d000888006203c0ee001c5000390721c4003601b86d000bf06a1a03a0cc1e864100318004dc002f41785d000b78006a02c0ae000780a82905a144002e2001ac098258006282408e0013a0882104e104003ce000180781d80013c0041a001f6068190360c01c05e001ab000dc8000e01404c0a824058118001f81003e000ec0380d8003780c02e000a3000bc8006100801c0480c0280503e0203000c2a80432001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x30008101000000000000000000000000000000, 0x40249601e00800002000000000000000000000000) ∧
    ClosedState 279 (0x40000030008100000000000000000000000000000000, 0x40249601e01800002000000000000000000000000) :=
⟨(br 137
(br 158
(br 175
(br 151
(pk 8 24 0x1b40b30909456257029eab6b2cf276309096c76f3597df06852ccdd8c2ce036cfd5b6513e94ed9002cd6e42c7136da035965b31f699cfae107847d5b356e301ca242f33083476679b1b4fc12e8a9d5bbfccc70858fb8e33f30566d2c6c40565c68de6cdad37eabe533282a85df1f6cb1f59984a7c6c1a05c71e9f54461ad1620ba747df201d6e5cb03ac2ce3eadc4c0aefaac1ab2fce9502cc26cf85)
(br 166
(pk 6 21 0x1b71c3742bfca693a1f0a405a78d1a6cf3d53e1d31d84276583eeda55df29b4ad940668acb3d367909d83f42ce39e9d2cbf31a20a39f1b)
(pk 9 32 0x361f466da0d0dd36a7c2336ad90e3886a87ad6c846d0a4cae2b47584c791cda04df76e39cf834de0b692b87d6c886a85cc2ff0c92ecb09ad91a80451cb108e83bf4a65b3082d461f0d84df4b3dae3b07efab2d4e9c41df34b55f0fbb55f0f94cca4b69519628399a6ca3dadb17c6a1f2a3b5d7f2986496e3332edf55f48f6e0156ecb03b29a6b0c99931d03a4f6e5a3f4ed374b4a69b421db0e380cad94d571c3edb291b0340910be9d95c2c6384fdafa1753a1695da4a676226b3a65b0871f4d0685202b2c0757c363a4c03909fab4df184b6167acb79a134d4e8b963ed18346ed5b4f876cf4a81ded49a9e15588d57192dd2af82daef67a47359f4375e80c53086bced44da028690a5a53ec20569f42afe533399ad94b5f47de31ebb6cb0555de66d25e90e12ecce35215542ed0e86a5dd96596d32cbf951a6633e9bcd6c95c6d1d0d148a93154d6449f487956caef3af2030eaa95de667fe02da6af2bfcc076d4f09b3ce268cdafd92dc7176422cf4f08fc3ea7c1657ed7d12daa578f9854fb6d6cbfd4d2aa6cd9ea746a26b6675b749dbd)))
(pk 9 29 0xfdfa6ba9f5965733617b948f56c442a75b621c9960b6906adc32fa2046f2af05ba275b4a6daeb76df983b2d1e76c88cfaf261f50d9e6a8f489290a16e158e4b360d5fd08e3dba422a67281b5b639f4841aaa4c5316c9a5aaa72929c2226a79069389e6d32fdce34b056d910a9b28ad807fcae2aed0ebca9f25a6a4b54a9c633ac6587caef763bfd6c9292ecb2dcc2728b8ec3b3d554fc4ceb691129b6de23188762155693d2d1544c446aff299487ddf3ead904a9f56ccdad8745b3b7aa710a036c4a21d05bf52d79b949b553975c2dd53eb6d6c95c3b53798049c26964b4ca3f7abe557db1691be1d55a9f4dbfcc2155b23194c9627170ec72b70bf9af712d90e5fd393d6969acfd0d3ad4eb7c02097bed3dcf4d56e05d684d4f9f8363226d51005bc93ab3edb419768d1be318247e32e22b7569bcce2e394ac196d25b084e5bd5b9bc0213c73d6039b25a0ddec2ad9eacde43976ba2ad37a157f0d8dc4a6ccc84ae522db08ce0215602c3e56ef30f54430fa946b4f5b74d804fa28bd5487d7a012153bcca2b75685e397c0b309ac6a2b5be016da5a26b71f89ca66db796fe437bd394ae31bca0e012986d09e645d13ba3))
(br 166
(br 98
(br 127
(pk 8 30 0xfb2d77d7847ee3578c57f40a3cf7174feb2c36850c74b6fdf4acf7aaa7db6a33080902f1805feeab6ca4275e77bd6b2c4284b082a26a695f0aacb4fe2fa0e1b30e9a6b3c3faa559f7849f4f94fb1d2d813a6b727df8f73f0fc263c4ffb6715b997b4fd186a8ac1f36f64b70287d5eaa838be1b419854fdb22cb0adb29b7bbc528e3428cb38ecb2cba7c7ae9c1f96b1f683deca092ad9f3209a498cb5fd784954fab8c7774ddee7141abefd35a8c5fdb2272d71abdb6f319630d3ea66d8555ad678e636bbbbea8bc22afa7e8484e6c267e0a89986093f8e2fa9e079dcbc35e3f27a6f953a7ec90adb6d411b0cba4ea8d785fa3f41d950dbe54dd36617b2c7a729d4cb7cea1)
(br 115
(br 118
(pk 7 22 0x1f98e4f7386786cd964d8cb47dbef2c495833f63761fa8edf29fc739cd35f31258c73546da1f510f7c2f8d965a90de090254d509d0da9f2ad964dd5fefa3c8543c651805eac710b4f81501bd472efd50d94d5954db432d2a9094d1886d4f814ec423793e9f77ce253e76379a95af4722a4282b4facb2b)
(br 145
(pk 7 31 0xfddc0a8d7fbbef2c62e0febf8cb87fd3388eedc09a7293d8e2780acb0e6b4d68113de6263a7acde3d4e5e90af327d3e378ab33e8c719ff7c33fcca7f94723d04d08f1e008127e5d91215519a6d9f3d596c7fd074a7496daac6359f133e872f51f2d)
(pk 9 26 0xde387ce22cf5bea71cf65af0a8c7277f99deeb394b7dbcb76399677bd3a60a82ed8a71f41a5a4f3d3adb614a5a817d266f77636df412bf82ab2c7dfd8adee0249c28859ffa66a130cf3f1965353fa6e1f650495f54209963af7f642214b56f93c7eefbfa143b33d3738d48ad73aad30df9fcb7853f188c6812ade87e9e713945ccfc72728d8c2a328f93fa16fe2067f3ce1471e2443576f8ab0aeec76434951069e7a249fa90fc32f6eb43514b29dfaa42f3c70df8e19f785fa728e4632acfc047aac69fd03659972e69fccb1e7f89ba163acb1abdc56d35e5ff6db0f86a0a699fbd347d3e149f9eadd9ca83798d484d2bc77b7c713f9697871c77cb6b47a3d96824e4a31ddca968e404aa1d1962b2ac1954e43e9fecb17f7f60163ab509f69f1067e74cecfb2c79fb74f87e3e3426833e8ca7d5b9967f9a69961508851966f2150e9bd8c69a738e742678268852f9c98f5a428abbb2df17e7f15f73a7f2bfb6b7558e8f6a87f7f0fd6f8e4768f0fc7d0221c73dfd9b)))
(pk 8 28 0x151f442ca4d04738f9deb7efda4434635b78438e01519bda7f47a720ac782a1e3eeda7f077d6b790a65a0328c04c7968fd09366a6b611e89a6e15479bd2d07a7f2ba92df1bc4e6ea95f6d9890d9dca63b8ebbe6df4d077f9c2574dcc21f5571a9f1706f74c65a124bbeb43a1fa927bfde6211fa7f53eaf24afe80da5e61f7fa3de85ce5f6426de95ccb4a2bb1fdc2fbe5b649b57cad731facb9d377d764f1a2eeaa1d38bcccecb51e534f31ff7931f7481ff730b4abbc452f43fbc26f31c7e7af330996a7d37257b29fcec758f586cb)))
(br 114
(pk 9 38 0x53e1f9b5dcf4d67966b2f9eb1cc564cfa6116ed9bf402f363a9c6ec5633ef8cba1498ac3e13aa54e17b8cb88fe6153fb5b63a75508aacdb447358a52d6f09ba6ee0fd8ecefc5242a7c09026121d678430afa6746d41f8d54c3ea72921342e91d61e132932caa677f349ea33a7cb19ce4f0cb42397b87d25b6f313fb21acf1b9acee9683cceef8e5eecffc6606ece155c1dc35c2a482e9ef3406ab55691f9353e1bbf4658ad7f7187dfe6747a376d79ee7387d0282839c22b53e9183dd35530b6c855e2941db670aac7da7d5fb4658c8ec3ac3b171971d20f1e7bff82ffa0e85dfaf16dbde9da684dc2ce8869f2bbd915fb44ff71915467490a52658a43c1f4b30b887a40d764ba7c56217757b6da44296989da21e99ffdf159e13a28e0e9960dc523eaa3d42d2ef9cf7e557d25a7d71afddf7b26b3319a97f9d866db2d7767ac3dda67021aedafea7c52ce1f078efd79b6a4eca7ccd08cdb78cda6d2bf6cd46585c96709099b4be930a59a3da465908cc9ab8abb457663515b4bd57e33de3090a85c652351583c4c51c7632cfa94db3d586d9)
(br 106
(pk 8 26 0x7ea7f6893768d65d8c3b4ffbc1f49d7287f78426ef7a6d0fc05d909f996e0953e1bbd92241ef337b8cc38e006aa103a1fb88ad9da56fed249bc262f5e1fdb2cebf47b8e42617fcb404d274131c279ed78b96e659bd372115a983f19f5e1359c56f81ee56d521d207ccda8433eec816b953c2e319e7d36e39ace2420271875ed181fabcc3dee9afdfeefed411ecd542e39fdee6d009dd0428e67279e9b54c0a3c1f0f30814b7e030c768947395b2f66e603c9b8d3faa855280271a7f5518de679dfca69684de8e56faf092bc5ef4a87b2d18fdf0252b3656c814b9c3fadf53e0f4067679dede5ce3cffbc2a49fda272b3)
(pk 9 28 0xe36ea4a35531d73e34fe5bf794aace5196a7d98ef666f415fcb47be3bc66db677a6ccd4fb295d4aabc8f1de5a47dfaa809e631d9db9633bc1466372033926dc45719037534a80419738975e32dcc80f6fd91991e32a7d2d1970a06cbe7a32e1d55253ea0d4fa480126840177a057302bd95b86e4285ff6d07ed24324218a9f851aeb4ad8d1ad7f33e367f122480fb26d67216df2253626de586c8cf8c6a7614ae6642fb2ab3905d9540614a4927f063792d4d6c83fab418e467e8c409c9ecc460191c0d9dd54566f3f0c832fd9b643942449ceda53b98a400c061d3f74fa6c67cf66fe27cde44b89ef04ba7c84a64a6b24809ec906a55c67de5afe08d6fae6b653cda41c54a5b5dd878513451c94e71cbbe9b2f82604f51963677d46ee17ce653e373d6084080d3e58d6e3956b6ea8a32f84e9d94ae5824ee6def0cb6ce277a5a08e4978ca62b5c63904a0aa92fabbcee531cd0842529271008e49629a314bb884e629aa568c9acf5b64aa42ef412580597d92d9b9e398e432d61))))
(br 174
(br 118
(pk 7 28 0x52bdf7b02562a3339b6b4723d769be3cab65a9d095a2e550d48c0d1b91e3daa762b2512b3788843d0457ce2a76c51e7acd31f9dc630493ca6577b4dc3707bc44f8c876d62c666b2cbb2aed0b9b434564ad2b7c3273911ed48ccaed20d329bd6edaefa5ad9)
(br 114
(pk 8 37 0x67aa1a85b6399f58ef75399ed1f5ee1189f2af4cf71b8f62e71c8c7b1f07d4ad9252a9392cdaaf35107dba48f0faf4f6db127cc09a3eb847eaf804ceab113a7544977e9a8f53ed1de3525bd6c4c752a77b9dc9e2e2beabb4e24b1f9ddb13ac3753a3c450930262e42c77eb5d3c16cea9cd6122789fb4ac267bb30f074eabd9999dde842e5b5b21bff8a453de7d3bbdefd0406e6dbda48258e85ee4f10be8843c3e3d8341eae2911666b5b24a32158929ede11f115441fbc9bf53721af6dbfc56824af73799a3de276691e93344725747bf4eb53824de1ba083cda849f73)
(pk 9 36 0x123a2e9ea713da659737627cd91c99d3682c5cd34d9396dcaf7d0d68c7293ccf8e56b02ece84b7872ed37b38e78f1ddb6157451ef75328c9c2705f69105c6b0e9a7463f249edee63012273eaab6231bf4ce3a33e226fa5469798e9efe7dd174c3613911f82d3737bf43cec9413228f394641d079adfaf709d3d1e13299630fbd4e142bbd5f224a190d3292c79ed09ef63f37bd50abf0dc11bbc636983c73468989e3284079309a1831de7b09112da0c1e4a72994963e93c675ca3211fa0d77dde3fda0ba79a608d36f25210dbd9f41e136b10b3a01a468189f1c3b3eb303ccd0af5397c407c5cd3412989cec2a6737a341e39928fd3292c4ee552a54e11ef5ccc7bf55cd0aef0152714c7ceccca740e13ad9443b42332ec72825b38abf5c3bff7e8fdafda4a70bd50a443d9c48c7b1c6d8bf7b3eed1ed4cec4e57bf5aec75b5cd0af5410ed0876de8d3292c95fe9e13f8bd03c4e390c96ce50ec7c11834ca4b7f9c25fbdae666f563db2ad)))
(br 118
(br 113
(pk 5 20 0x397aa280d025b07d694fdbe8300aaca7c6f7a3f7ee39de8c37048cb2d9b99c71a197e24f)
(br 160
(pk 6 22 0x7b2f0d3af0b6f689f0a3da81a15b06873bd9d954d4ef2b33299295a32edf10b6c16d271f656c9dea419838e20e38ec3d5e2285)
(pk 9 32 0x1a631bbc17d4f9beaed6d8d5a45b6965257a3f0089e3f4ce6f42b9b3a520d745071ab485c4210a9f7af61ad965cccb13fb56c87b32c841aa6362fd3586ccb41dc6aa354b5a6defc71ec4267f5519aca46a31bbc447b4a322b06f98ef5df5a0b1c8236bacb42aacc7b9825b4ee06f8b304509963c3d80ef60b4093d9d1aa46f3dc67b202de73c7b658659c8a61a3d3f14fbf47fea527a3929b3691c6f62e37998de7582d0bbca5a68eb4560df20e02519eb2a0ce2329fbf5a6b4564f4a213f47e8506bdbbd65b49dd1e5b158d4d652f125190486e57490f46f2cb4dc2b4fe38d4722b697e85eb4aea743c18de9dda4d65d924021edfb8e6b53a22176925ad067a2213f278d456520d5b207d3e0cb0d1a95d363dfd47a032ed56010499d96087adb46d2fd3b8fcde8f3d9240277a78cb3b0ceb6b6eb492177a4a2b0c998f6711c8a3adf34c63695da9c690b9a21918cebad29f0599aec7b32ff4d9e09358f4ce39d8aac893d6771ed18cc89575e0467a73fd1146f7bc56b634f85dfa3f5ed2451da55e2b77a3d4e95cee1e3f8d)))
(pk 0 0 0x0)))))
(br 127
(br 146
(br 166
(br 159
(pk 8 20 0x147147c2498d46ef831386a24d3b3076d979a5abfcea9c4e83999070dddca3bcb541b29f8af5906615f9dc65c5c29a65d2d7aad50abf0f8cb4565083d1d50bcd89200c284ef742d19b3d733da3d36773f3ccf661546ef07abda46715b67b14d8445319dc2a6754e348e5a3d9856ccd8f6f577df995ac66f55cc4fb4a9f2d9af25af60cbdb2ca9b6d8ef14e72657aa92d197c6669b20c0432fcc1b611ed56cb14602f35974fed)
(pk 9 26 0x2fe4190ad6a77a83d2d77b320c6ee992abcca71fb2d203ecfccd6433609bdc52feef34cb468b2db277c167adee399ad03189ce8f13afe661ba6efcb64d68307a3cee8539de632c8436bc2f642e1b89dc6e261055e9dbef64b78c37579ac6ec3dfec180572a30d8e4c3b4138cb20e9852bf6ad9a7cd26b2090ad666bfa9f20db232c57e6da1976d710acf6410f832fd6cb8d0a7733fd3bf725bb5b25f86edb42c1f78f71f659c62cb0e506cd17cc371bb7b30a7b3de53f7338dc57e613bd6f85a1530bd91cc5f4f0a3d78465c3639b65734e81b24c51142436a77b19878df1295f6cc8c16b08cccb1ee6c71bf3dc7b212015aa8d2d6dc528ed92d94a32c495195ea7d062bd8f685e32cb5b232d860cf73da12bc8af6b9965dca5a015aa6e644a7b20ed9334db286e06ee37d4e3541c4faaa9f779c64ecccad232d79ecb7bf1eda296a0c676cae4778a4c24804c2a778d36d230c5778dda0d65afd6c9a2d9e22c29659ee0b8d7f12598cb0cd2498f7eca6c51c1db2249ed948266f66fc7b3d966bf5fd6c8a3ae4ee3651fe5a69596654ca8fcc5d90a32ddcca9b5b2a35fa64d16cf6b3f))
(br 167
(pk 7 22 0x2dc38376ad96b9b76cdbc64388e2cf257a851ed6baf0ad9877a928be3f7b2d96d9e10fe343f5b3e628dc6eeda42c46b2eef7a839777b46db92d2dcfefc53510da7b57c3ad93292d18cfcc0066d6153abf211b195bc3b12dca34b5dcf704e3f11464c156d5ce55ea69822cf5fbbca2e5)
(br 173
(br 156
(pk 8 28 0x6a369abdcef461ae9a18dc4f7197aa5faec1e59f13ef0cb9b7d55fc68a5b6bbd902492ab6439b84c249aa7ae545316976695b25dbd6f1187df3a0cf955242d28edcf5edbca550b75ef52606946b7b4c73184d6a588cb80947ecb5c0d619e120e7ba4cb4352bdeb54e34931fbd2d1f2aabd8925a55cebfd794daf595434aa92ab7b8abb7bc1fd72ecc23a034986283ed02629c4f5f7079eca48b8ef38a4e80e4ccad77b26157c774277868ca3e493325a7)
(pk 9 24 0x1477944e0d474e0eb58c65ffa25bda06fb2779acca5b689768a06a0c18ddeccf747ee3ba8cbb1ec98c6a74d9384d1b64aa7751d78658c6db5f1dd84490f0c61cfd1878d4ca160eb16a0d467ac3a631de9c835d8fca76b49d0c75f1621605c1c261f2d19a8c65a9d7eb6514bb32e6d7b0ea34c28a6a18e8c1fb64957e21d1242dbeee3ba8d9d452cf0cf6946b7c1f8704bbd5031f9aff6d7c31e68da630b1b6a946dbee0b38af09ebbca551124c075beab06fee18f354a82cfcb647e138abf172d921eaf79467bde1d8db8134299701d65e356cba2f57798402a30e85f497324834f6689844996954cb92906ca4271f120c7e319acb134c0734556aa0b006ddb51a2ecf7836d35aaad9f317653d50590ed8adc2670ed167cbe65deeee83a4eabe6b69a3235060b7cc741d51b69ae5a3d6519dfeba4b1308c63f538efdaefd2ab7d6c8e4d683c7b5))
(br 155
(pk 6 29 0xc61ba6c2a0d33969252761c87ff3d6a7467ea094125b6a41ba20d597722d65be6713ac721f879caa74f0af08cb8be1b)
(br 181
(pk 7 34 0x26ef6b13acfaac67b1d6f80492e328bd915f3759f55c18be71367adcc2a751a811070fd14f092da71c896c559f19e2fb1d0699367a784bb13a9c123930929c68c65db14116cdb81f13d199741a5a7e518d83e659dee5)
(br 183
(pk 6 26 0x139ddee65694080bd100db9c233eb2ef538ae6b93954fa9c3a4c176b2af983ab9968cb7b283)
(br 160
(pk 8 21 0x29a2a0e1b74abf78402138733b67c29aacf40e74b3c53772c3575924c26d11cf343ed8eee26d5e5513de2d5228b44f0d1bba57b0909aba328e9d2bed42701cb3ca393abf2073265c7193c71dc85b553a93b67ca3588ef119eb2df3d86fd1c084e32e09712f085aff55a4e9cf8df692c511a9d012926690a5fa36b8cb1be2738984cb8ef6b0063ba881222c297ef64cfda795e584f8cd2e2f655f7b984e34245a55763cc9b4985ec82ca209ef3f)
(pk 9 30 0x34dcad9349f99d29f4870d5a742d2f0a28b9855e0684dee58bfea8cfb5dca31c9bd6e13463e99356582cd2af3f0fc6fb587e1fac5a27f94fa554b1036bc16511fa8c865a1c74e352ae3a4d0b55fa31bb167b5dfeb2cb60369f4af29e6a7017b8af9abd634daf6f78e40af482ceeb666698557e4275bd5b56cc1883519767e1d12dd2ee152df75a345f1973bcb2f4f986cc239851468ba45393c736ccb82d5aff816d1a496a6101058930659f4096b4e515e10b4166760cc213ea6bbfb4051268d8fd11464d15ae32ef5837ccba0cfc023c726d63b80ab5f4428fed6af43f9dd367b7fc55f83749eb319119be35c9d246b9bac351bfde2141ba4eb1fbdd06e305d93f7eef7b6d8f6777d18a4c264189d38a2e7cbb001a05247ac13935fbbdfec73b965c19469ccdee708f5fa94fd1059de2753b584e460c765cc7495cd027b3b89f53e92ac92a357cb2e56510f911fb82ddea6ed9696a96a9f7f9a8beaf6dbdc1a9b289895528f3a0b3b85f68eef63f065fbed95965184e5b061319f7c1c1bf64ef0b87ffea702ccb9cf855b47cd639f38714dee79ed5fb88cb))))))))
(br 154
(br 156
(pk 8 27 0x3622a741d7f7ab3a3db51a33bfd1e4d2d05937110d2afb84d281aaa1b1595f51a89f05d315b6c53454eb32b38ce3606a51d7de5511264b46723b4a7c04f58a7c9f17c8cadb1e0b04c5fdc6507d472d6693cff55a7c4fc729f0b08b9e32f79950d796d17b35211198679ace73e4b7bc893d6220b524b594673908c789fec8cfefae792c40b735e5a659cfd8cf46820759f6253a11cf93c98ce77997af9e546923626320a8a4e80eef19e9c84b1255e5674f592416719690451bc31e36227779042e5a258f53e4226455c8f3ddb4076d98934da5aebfa9d9c624f1abc865aaae1aa53de08cab6418a3ba161)
(br 111
(pk 8 26 0x114157bca9cef5428f70491b08f7fe662b0e74f5353e0c2f64ffcd513fbc32ee209524a3d4e31ec453a7ec48622bbbaa87eabf26c546ef38be9e4ef2d026f089ff297854ffb862747fdec823da78345666675abff1c98ee01e5a0d53a7adeca34e2ef5529f62a7c16a35aacb09e38e96595eb64ddec2a1d1cc926763cb2cf6aa6cf2d9c4c67911dfe6609e9a9fb461278ff4f338be9b22b6395e27a4b0b68ae5ef64a7c8b6592532274ea8c61b50e7ded94fc4fef19c74fa4519e9f4294c4cae1547f91eb675af16d4524ba2ce8bc24f5a0ef65370abd45653133da6ca0a3c160b65a6cf330e91)
(pk 9 28 0x5a8bc9505fe0d1fadbd61d3baa8a4b54f328371d147177d322f7d4e3113ffc65bf8837777967a233a23f2496269869d1d8cb4aaf76d663e81b6a5f09c6c7ae9f0feb409670fce496a8ceef64a3eb2c56b7d8e34bba0d48532d3e9a659706f635cf085f7846132e2b986fe4b49c571254b33dc5e2b25a3e4a5fc54cd8ece45f6429c72b8d8a46bf74187d037b205555fc366691816ae0dd79f87e25614c9982d1a15ad14e7ebc31e13a99658ad0d9fb099ce7c206c2af8b05ea5fd56ae17bd633f894c3f661f87f65858af1f4f9b627c539ca6414aaa6cf3451e6653e2a711f71d940bd986e4a155291abda4e2651dd860e63be517a64e253eccaed34631c770b18407f57cc711c2a6dbea0dece73d6bf89d5e5267b48f0e8331d96bb877c713ed2df7ac65d7854f88396827db1e5fd2d571976914b9cfc969ad94b7e8c6d14938fda5072d0aaf0b1c360d9c8cb8bea7d9c98a3552bb082d1e991ed947b2bb4515f2abc3196ad4da2394fc8ca7d9f7f9)))
(br 158
(br 133
(pk 9 33 0xcef27ea034180ef36ca29ca0e135201107c616196e70835701ddf4294cce394d8378e64570fd48987465de222ad822a93034cbf326cef792be9b77c8fefed6fa061f0a8ac947332da533389ad9bf07c4d7f6e1f6fd56ad7f62b2243a1f71c2fb555ee8a13391142abc1a57968556d85a671c722996bc99dca068cb4556816aedbae17de6844da986c20e27cd6a6fc43b1dde4f94d06bb8e61f395fe7fdb2db42bdc98a645ca7d16792def1be70bfdae7ee750182c357add1339fb1186c70cd94472989839e5bf42a053d6530bdf9fad62263bbdfaefb427040be3db8c7260d7b9f8ce659541a9413968cb129fab8e51fa5a831133c526c8aec486dea1565504e542b625a5897e16cc3e4c82eaa14b19ff6eb7cceb6481b9c772b798cb6d89952b65037ab5dfefd5533ab52df72d9c684421a2dfdc1bb6cb)
(pk 9 36 0x840b384db7ba2834e7c12852badc855a3f1dc997cce3965b4621b2c7952820d56996295969b08c30b952d55a1c63d2424e586c637c274e828d74496bf59cfd9a5dd066b1142d1800b3a0d566b69a36388bf425fe21b7214fc2548959632c9eb6bf1466d46a2bd691bfc02b6ab3c890253ccead745e6d88167e6b0d6b633f2d4c956dc0bdfa9591dc49b465ccd14e50daa70bbeba6ef86c7e385957f7fb8ccd15eb1bb26b65b6771aea8372d9f42c4482c3429aa6647f64c02e88fd3c208d156c8cbb89b7c70272d69c705ad94cadd5e3a14e3f918fb4b12d9a2efba665455b2af5bb08b655b95c4abde55cf2b729453d7fcb683ad9113df6836cb2bc00e39caa749e91de6e8a5a08d7e660ddaf55fce109cd90ebfc67b2d5af213572a914277c572d80bfceb3ec2f78a55ef52ac6ee30292d67596b65066b1f8c6827dd71dcb61b5c2feff46fadc0d613f65a91cfd9b3bb89793588ab4394be09b96bca36c8733f31c24f30b46ff1e614eb7f8c6674b5c4ab8c2118778732daebf39))
(br 166
(br 114
(br 133
(pk 8 25 0xce05ef042398ed6bf88f67ea31568d664c72b1494729f08ebfa1456eeca9eb076d9ec0ffdf8c377aafe3352dbda1eccfbce738bf59d5b9dea8666b0f8d78deacab6c7baa83abd7f429c9eca9f0dd54d9e778a0622f8e39367874e7cee0f1fbcd2d416555e571c62afe8f41d9c6386e8ad27140a5aaf05a39f4cafd539ea472efafee333883663f4dd1f4f96ef62bbf0efeed2ad7e9482ccb2fd7f42bcd020b3b9ec636754e1d312caa106bb66dc15faf099a3ed9)
(pk 9 29 0x29f03779a5b5e2e771f8e9915ecacfd7bcf1c82efeaafe85655f2a46db0db530b0507719fa823f39e31a3d4e6b07bd915aabbc371f69f6638b6edc318fd4e833253e73ce155adf68cccb1b4fc9e9bafd6e32ca7d25df0dcaebf98915f578d3270b2a82843534d992adf94fdfa647339cc2811ca5a928f2ff4b6ddf1b6d7c65256b469ed3a6a431affe5246db3ee57d40b89cf959a4b4a9ceedb4ca9a0f09fe7047185fd6dcaa8465fb83f3b9f48bea35246cc8fbf41d256e32d29df6c9df7ca74ddf789dc4fb34823e311dea8f7cd695689f29a9babe1f389d96b8a39afe851a5eb14fb4f839f61313d35b94d5fc734a8f0960ed86a39c1c4aad990d6c3c62acfc992b77dfa39abccb0d447f7e0bd4f5e9bf4e15fd7e856da1cae7d0f894ace3aa173fb24aabbe76629eb5e83a9154eec27d5fc3eb757b6c9e74cad1e53465ed0fdb54e39a17b))
(br 98
(br 186
(pk 8 26 0xf53160914474dc825e2de289aff54ec854622be051334513502a57f1475bdfa0ea7dc60a5242ab701611c602f64929b42061a7e6e02f3c8977c0a4df8c11d55df028c5d91326f6ef31caff68846abf4d854efa914828e46b04a08e6fe77e2cb468955082c1e1f66b6dec8474dcca5e1526b4b4941be3309ccda2634595e66db74c99625b142b6c96cccaeedc56839892293156932d298122e8105df98409176b7693045bc54d89d182704837e1e10ffa5337edb872081ffa2a4109dfafe3529854bcbf1f83db62f51a6f8c0924bf5099aaa09438be6e184fc12994397e1e2f6b21c61aa7ecb7686a0f35a2f88cbad)
(br 159
(pk 7 24 0x17e3f539ae5a0f1fbb6465dec9c7b6b719ea353e4496cc197e96bbe025fde109f994fb08d263004fc65cd69b07bcd1e2fa8e643f32c2dcc61893675fb4d94d07a65e68a577ca6b3ce9f196f65072d9bf771077e4b56fbd9675dc5f0584fd3e0f79a0e5bebfe3309073241a5a9e0b4cbe248a32db53611c9b9ba64ca6139)
(br 165
(pk 6 16 0x3ef644c36daec63120fe9fc1687e96e93bfb5e36f96fd3e6b054dae237d7860c16a5ab73bae6cef123b907dece9eb7ea090803785f4da42b7efe0d9c72d41aded9)
(pk 9 28 0x84eeaf1a90548ad7f29a6c9b9474ef5419eb38b4bbc32daf69b64cca5bf140b148392b6df1f29f4bc4f58921693bfae24fdbbd041e418f07cd36b3bf027f613af83bf16e7b9cdfa3da41fe32df26839096fb6dfc411fb76ef2d07dbf074e5072744cee022fc7ca695d7850753e32d14c2942296e8118d4e699cdd3bf9686d468f6da0decaf09e6ca6153f6c9041beb7e0c3977e5a450507ba68fbf2097cdb83a9f13212297865d074e2df6132c7ba1da048df05b8d3741216d5b28f17d67d268cb19ebc232ef3edc6d32d7ebf84a924d6b9a5ab6501adf6996fa5b1a35f9873462b4734d86cbcf00c5328ae5653ee2688cbb4d8cb9a6d2f3c1e8d00a0efc7ba4a65b6651894b67cb65844941d38836f461586523f9890789865edd37bf05a9faf6d3d93d98284db09de121418df359eec265804a48059507b6d466505d6a0d4edb1f560d67296c5309486db56fbd951973f377129acd32253639bbe3959f368acd7c6ab131ac5eb782358c2a472658d301bce9c622dce546d115c32ead460226406fc8a55dfd684d1b6c95abf2955a356e69cb5fb3f))))
(br 115
(pk 4 8 0x3ef4f9efc6559b10b285f3119653)
(br 118
(pk 7 24 0x126aa657f71c13f05b1d0e550fd5dde870dfb203f1dca45f2c82a62591caaeca0e0971f4aac7b2d3151e034f802f6454c7459b15c2a118ca7729ae6659465529b9b6de59ca9b22adcc552db64a7d5a32d08f5c7b7)
(pk 9 28 0x1c59d49dd9aef0784733478733274dd8e8e28990854e24a8719608c3b5600a9f3b8ef7f6721c6c851f829f4be1b70e0b4dc01f73eba6525f0552a468a37668f12206e99290a08c43668a14be67c17e0cf5a79e666057b82313a43fb8d41632c7e990174dfd8e66d8cb8505f6632d4933542983bf2039340133e13f345005093fcb1c70628e32c844c950abf5fc215464d375fddc2390a955a834cafce439a9f52a8189928cf7e4285ab3ec8e06ca940633e850eafe1b712050a9f5e74e8853f12f987cfc2670cb52a7c6ed467d02bf6196439319f419287ed11b89953ab761ff3419e75691aab6ccd273291e94e23b8dd5e1f929961fbcce4830a77a7865d682f524f5787ddf7e1787e1eaa4af7428cf8bef36db362865a1f642486fd93d4151e17d9cd119a2a9ccaf7251f22bf6519470be4ddee51dc4c23cb40aed8e5a4bf3323cbc3cdb9fc2f39883157f9a19e3afc17e3ed8e6d11fb56bdd9ad2b7683968cb0e58e810e9475a3f4b6dc1cfd91c6b5b632d4f94c4d028f046054b4a6bed9)))))
(br 118
(pk 8 31 0x165a12182926247ed70699533d371a463dfca41151bb34483955538ee671c7676b4632aed0ce8488d42bbd47346da69037688f798e3a6a7bf5c52968751a3947a49de9e385ea8f4693c87d9228bed7af728a7f1dae852d9495d1e8755bc4456c8d81f93d092aacbb77e389f2d13ff51ed75b21b9b3c633ba9cce52079105e1c6b06394438e4f1aa283c96d692db88249c77888b5905fadad242653699504c607bddeb1fadcee72a9ccb)
(br 174
(br 156
(pk 4 6 0x2d914121349288c00fea3ccea371)
(br 102
(pk 5 22 0x3a56d78b5aaac75fca4d615253294c4caa225f7e830af34b702b1f8db60d2da8d73)
(br 58
(pk 5 16 0x1dffc9e9932a3de20d25110a99acb6b8d58e3ded)
(br 114
(pk 9 37 0x7fdfa3c0a1699cee4f3d639a0685ae5b6d954ac2ea75fc1a0c1fffc9fb4d65235229383e6bd6857950695ca47340ce76d9ad236df7195f715e857f40ce72db5cce574dc1a5227aadb48c6a1fe311446aa46bf94b6dc60d13b6b845394fba6ca46af6d8d41b3256a515a42dad71a97b320c212be2709bf778d6b4271f2fc6327a484e446b535c6da918ab7e91addb7dc1a5be8f56b622291834972a0c7150306bfdee0910a9adb2571b6bd617f507cbfb340d5e31539dcbf4f1387b094a29f71ef5d232d835b6e3a547cacc5e4a83579c4b656a1839366141f2aa9384b67d7899d6efec73578f6450a27afc3e52270b96e2b5c7bbd89cccac7b350ae929422d704331f6555e170a48d5389fd9585ed6298f14f897e12bfb6cbf5b017ea42f1827bf1add0a0d6d1b8d6ad1e314fd073c46e35a160a065fbe97f6edb06b8c9444824e4135bb90f4e170f)
(pk 7 21 0x154eea71137fc9b5dec1a524a663548c370ee856c7aaab8bc50e04d68b66926012f1ffae006ad7bdd7f1ccfa130753cd11aeb4f7871507cc49c5ee1525137e9ef0e8f02f355f2be7321d63525684c948bcb6bbdc70c52bcc4e5ec16a9e8888eac51a8f1386c8b692a734412ad1c80453e58121d7d2bd9eac33d5124fc1ea735f7df85bbf21e3)))))
(pk 0 0 0x0)))))))
(br 117
(br 118
(br 146
(pk 9 29 0xafc5214fd7b298d87f4617335b2aa28e3355399063a33fe4f232dfad36a455b2dec75c83536f13940e6e6463182573279763dc08051a83389a68cdb3f349367ea3059c7c8cc9f370261c0b31cdf691f8bb58dfd10b96f0597c6db585d075f78b48cb46ba3b15ba3c1f91444a0d9a3e9fb941c8320e8fc94f8d9e7d9217492c85171d6bb0c7f541cbb2c475549f3601ed9196145bc6585c65d4ed7ae65ab896c9299bd90daaae6a74bbd72e42eab38a1c9e8f57a1465a0de5ec17ee4bb446b9946950a716922bd94755070b80e32c3432d46367f95553ac78d0e6a35254e24b367a6d56b658ed701e0405db3c7eecf8ead90daa9ed5e8137a1fa23d9c41aaa6f5cb95e8d67e9eb6a2394d0d92e7fb654e139db63dc502fd5a30d57c0def8bc24f2fa1dfa8a533d94dd735e0e3d9886e5aa8c734253f7f1547b06b5bd29a91a0e1b94714e7b95a93ce139d7f4546a9d00a04e67ed5f0b43cd504b6deb678f7ae72ae6e8909256ea79b8cb083bd197196093950e810b4bb7e86f4fb335e3caf793d8ded)
(br 151
(pk 8 29 0xad293d9bc7b815cd0194f809ce18ff516b53782455b216db9a9f4d8cea556388e7c8da53edf5a58aac6f9c5e24f28bd8f58d9ef748de79b9bc5c214a9f1a87aa2f65bf0618f48f5b8d68a23970a4e388a1c455b4ddfad20d4b0e55673afe55c3b2a6f0b402b7c130a63d39a4f6839564069258a9d37c496f1c42c6cf7a5b3734465140bc444b67eaf0967acd4de6757cb620329f20b3f204de4b7a51111beb7bc1d0e409ab7b1ec635392dde3f08f8e169e5fb338f5c46796cf14cc8f5075c7b7aad804a281118d092f4bb3498c6f82de2ab538fddfb13f424e3a06712da0357a15faf12c416839fdb89253febbcf472da5b6c55e22677287ac52fa34aeb65ae3796d08354e4b264a7d5ada6f2da0fd71c8a725306357d4d0a5dc1c26cc29fa541b5)
(br 111
(pk 8 27 0x6f2145f0fd6e2afe66f5d339decaa86f0fd9bd1bccb85a11d9539d0725815b9ab4f8a7c54b6f65055c37aabd14d32e574d96db6f95290a7a0b6f2db6ddeb939d6a02f969b9fb08e838bbca9152e9f16e08f4bfb31c8fde2afa0add0af66a867008aab8de151bc9f9b0cb8736f4b5a1beb4f49b9cdec663f19e57ce198dbbe9c51b790b6a53f54f6a729f68add2d1cee50df0acc881ccfd3ca61b82ca6afea7d070ff1c9b7399c4f151ed3669c238f2e9f24bc82a729b3d8f721ba0ef577c368557d2d1cea96b95214e76555a7293c1632e6cf1133a6ceb2d66ca9c4f854a7371ed8929f17d9ed)
(br 156
(pk 8 28 0x4f250342ec51e29ad02516f5392ce2872ef6c81ef52695310548545c698ab78e115bf6c96e71b7149f0de73a9af8e7571ce0731d0523439289e2fe71dea599141be22be1c95ea7b7a51b1ed90375712c5069ed6cadf17c886f7b3107b2461d8ef56d9b62ef36cad50453152ab3189ce53a525c1c1babd6a7b5ca2ed0297b4680d1e039bfd445b4f65a58e81ef073e3bb2f636da5e7e38236898fe40daf4fe19de8357a22a75acf58a3de25c7976b7c16e919fc8cd24d12a99d39553caade7b0d6cde7a627828a2a3c7b914f898e9fed69f)
(br 166
(pk 8 23 0x74927a8fc871d0122ed029e8038e1478e364904a471fa0377d682afd837fbcc7a32ec9354ef51a03049bc891be0d1ed285811ce9fda44faa948239928ca37ac0aad328ada80d3fa143be5894de6daa7a559fcefb64a6f64da3f51bcb3f6ab857b13c6b0abcf568fca6a9de5acf9fb5bb2ec0df1e8ce354ab6f9dece9190641bd12b6c3739c2a4b18c032742e24ad5c4d378416573dadf518ea3ee457d9ae4bb4cba6d2aa4b4dadc2531d73aa16815bc4b4da156ca05ea3caabb4c8ab6c5240e38e7f655642dcd2d5cc536c3537e3a14eb1889f4f82cdb7395c4f98953aaa3d6cbd823c77b1cba7b68f125760b5b27089f7b2299b8af232d9534d998f7f295b6e3d8c6be028a8bc1092665c8cc9f15694d9de7bb69f36bda5a4b07)
(pk 9 27 0xacdb58a9b6acdd7f2a8282ae2a746251c6a063780bb4378296e2da8f58b046d7ee0e52a360dcb67aed8beae2e555a445d10da059d6f4a5ca58bb63ab526ad42fd1a3434831c4c1815ded88a38e63f9635f456eee51a33ada3d3c1fbb9029628db528ca335dc9a612ae88fd8ea35061b6740d78db06c50a956bcae58a34c75ca9d40a356c9492a00b142eda4a1528c36e52382340962ef46836b65755abd242d9aa6ca3dea570b88a2aac7ee7f0d8c44f92bd837fa892aef5a99c1b8eafb648ac76d378250e3b23f6d4fe91c957f0a9fb376747cb4788863baee4f3c8c33dcf9dfb51e31ee52445fa8755d19470256ac4b91be0c45046fa30dda84b72119476c8150ddb5e747dcb3a359849a0b01dc4bbde7cf63fb92489f4eba232efd79f06bf9c49fdd3a496d89f01d7f55d18cfcb40a3614a328c177ece3ea7b1be5b25a3d566392e1c87857888abfd9))))))
(br 146
(br 115
(pk 8 27 0x4dc3437aa1aa78b55b63ed8c40d0febba628fd462516b86e0a4daec9ba489e6f168bb4d9c8fd5b4248d4c0d4461d1ca6c36502db5f09310f466f1cd38a26593642eaa536606b843631d6b3642bfbcca30d0dc62db330d9c232cb9d7a7caf830516fb98a55b989e27a04a27ac2e738e63d41c6c1c27cddbc5f1c8c42fd1ba20bf8e34da5067ad1511a34bb27bd5794dd1b928e9f162494185a32e5d8c68d27bcd2d6b28e1c968477989faffa13e34cb0f34f1ca8ffb2646b95ecaa25bfa7ab913e9c3616bcd46f667e47a6bcb5faf2a328d99bcd75b8f)
(br 109
(pk 7 27 0x9b3d378fc65d3fec85f394b55f1463a6b4a3d28e0ec4651c0872a3c95246b7ab1afa6532dcf6456a8af8eb28a28cb7a5f78a7f2ed0746a5a1a26edc7d7e3d974d0b720dd7137a313ee9bc55f1c94dae51b846ca7c9f7306c0b1ad46de095bd53d2ed071caf34fdb27a946eb8f2aae6f10bbf53cee6688236bad5726552aad3eafafc3f063c43e1a5da2a5a8f4fe837913e1b49)
(br 103
(pk 9 26 0x2fcc976821b98ea2e9899b91f28e04171b24929c21ac3b1deb6d0a73a78494d23ef334de51af66e65c87de6b729a1532f21bbc2288fce7438f503469938436857ebcd6ef265dea3790ab9a7bc9e665ad4799ecd1b6c6c7e05b65d3a7c4ab9abce4016e5ecbcdebc96c9ace7a34c87e6cc75b22896ae8bd5b408817a17a306ab675dc49cedb0f9d6f52534d1a42e9cb4b999627a496ca07cc19ec87c357e4291a5db3af15a93e9f056e64de3aac15b92d94da058e28eb9028be6a53e3e53e6f7eeb9b6e75f83e1a51cb4923a19648c6c99e43f6b5196d7227fcae88dee546a5a7e8fe0c17d261c3f39d72afbf51a3935e0d7ef2a3af25a72ae51a177916cfd46857a799e6df1be658f306bf3595e65d463e215e873bf519314465edc85065c29beb7ce52147c37ce5ca85f5b2df39496083e85260e6b6b7c3a834290a4c3f1f4794d6c7f07fd91a84e9f27c2f86e97b)
(pk 7 18 0x7b38ef228e9478fc2e1bc151ab65a9e78eb76af2f5bc9bc3bf56e8fa33d93d68c7c05288cb80402bd7b251c7468e75cb92798e4f37a3c5d7e27db9092bd92d1f93c5f710f2f4d4b52d5eb7db23d0d47ee26580f996f66b5ca5a4f479e8e2b10a8f56b46aa4c2682b56bbd9097e6d89966b5b29690aec4f2ff8e32d2d388fc3e8f2e74ad9f1))))
(br 154
(br 156
(pk 7 25 0x36c83b11152310f9ffde9462013678741ae7dec89a9f8a7adb55467838a796bd82d8d145465302fe752aa838b64c03d9f24b6206c6928c4f59ede92d66249eb4f0f5b3d12991b3c02847b1cf9126cb54f9bce73d65db6c4de402af8c5324203ab8caed418f)
(pk 9 35 0x1fea7c1cd5f7a9306ff66f1feb5275e7f61a6daff61b2db16ffd0377cced199d1e2dd78c54f8349ed073267d8224a58b196ce74794ada8f69f37cda140d4d8a845a31f6d5fe8539c6dc705261505839550682ed5563125415bef2c893466ca763d325f06ec4de8e8278e372d67f12c1aff4deb87bfec9462ff0dd3741bf998050d3e99c0d5a81b047d5fc7ed2b7c932d538fbb63d6725bfe7f837ce4b5287e4498050d5131d4f92cd8fa163a2a30d66136c46aaf6ba0817366f3855f6d929ce677f8db8f2d04f6a086e96a492ea84de72882ccc7e6cf8f1478ef6995253e66a3198580e6cf1ca5aae4b4a31be0854671e53aec32f95527b6906fde73abe4a4b6d8f6171f99e295769067d1f63c943aaa4cc74d999f5b437553923e0e99f20dc668a4a11c0d5b57bfd374fa6507f67caab3ab7ce2b2e80d67cd13f688cb10fa0b4eabc2d0098e4f29f46a9d74628df410ddeca6c167e08d3f00feaf82c239c76bddfc7bd880a2a09fe404f44f7def3c9e8e9065af136c78ef20bd05bd8568c8347a4700a7f059a263d1b6783189d1b380d6f1346b4d654968231ba2ef4c95f56d4dbe71b3d54d10e85a44f2947ba72b99a1))
(br 90
(pk 8 35 0x15e429b3592c6a57255b2a3452a93410a6bd320b19dea999b2bd0d3e130e4cbc722908986ca7fcf5bf01b4fa0ea77eba26b996f54163afc54a7c65afc7b2d215bbf489bc3f37abd7e2e7adf816f47d96805236b8174fcd9ebfda8cce991cc361961aff2b95f4b796db12dda3edf93225df2644e298e2e55b6a2b942b936fec9be9bc7b54363e912a27299c32e64728b9370a85cde4b2bbcbbf14f7e9529f1fb0d453786dfe0143de4687f150546174dc2dabd924ae67b)
(br 111
(pk 7 27 0x26c89e401cd9da4d9254fc7d63d53acb1ffabe9b79824c4bbd05b6a3a7478ff1964fda8f6f0365dc539bc4826f25518fa9e46e3a5af46f32a3d6f8a6254eab9d15a4dd5f32c2d1cf7e4f51c525299894153aafb2f7e4ce0d48c442a66b5)
(br 158
(pk 8 23 0x31c4edc1a6953ee8bcaddb57e4d98fb62d9c70d3856e5b37fde82831bcf5d198ee52fd36172635d7e99ef7654a5a06bf5528353e0b01daf8e77933e50714df89cd94672729e96fb4cc779bc366752db25ab50622173341d464526db2d91c0ba6c7e88ca21f0dafd4fbbeb7d06678e991ca092846411cd78ef66ae85147e6f23f63bbcde9ba8d066554365526172b9984f68ae99db2fe5a38b954937ae3901)
(br 74
(pk 1 0 0x71)
(br 166
(br 76
(pk 2 1 0x65a9)
(br 125
(pk 6 21 0x1f4dd5f1961b3cfc62a3caef6aab9a8c4ddf9cebf87ce28f2ec37de63d3e72a092db691a0e15)
(pk 9 33 0x1c605e29bb49e8b3ccb2defcc48df37831cb5026b015d9e759bc530439adf13e6a1b428717397c7ed3c823f58c83fdc525a52f142a98de94968b80fc5379cbd5a44f85c9ea7252996ea5ca0b96e65c1c0ea951bbd0ebf82c7325db0ef7d9b5fde5b4ba6ef8149e396da8c96aad97b25998ef3679c4bb0cb73b6cd85c2a4a4977c367b37b6cd9b3ce2caaa92a957fbbe1b0a85c92a4976feb04836c8deee58e46277a996c93e76420c165a3e3d97c96411b25176e70255a6584196bbd4928a7fccf0217c562936524a119a6c8c7b197070052d728d366c94e75b37f34b682e8c0e59cbd338bbd468113e39b3a0b5b3b677b319dcf1c290ad5b232fa549cf7e4adb17edc417b1d428541f1748c960ad50fe0e666b3d4186fd91f42ebf8f23d8ea3417aabc41ed1a8cb63b4c0afefecce153d5492afc96662945f65374f87a6a25b0473db89e63147a2e1d396a062af854e871cddeafdb214e5543d6d92d178a32ffc41b9c83853e8a43f8532c4f5314eaa9f5fc699bb0307fff969f5576f873f367eaed7324aaca67abf9c81b739894e3f1aed8fa2ea3da196654afa939e2a0e17bf36dfa1b414dabed2399eafe3d6c854983380b36d97fec8cb57)))
(pk 2 1 0xe57b)))))))))
(br 152
(br 126
(br 133
(br 115
(pk 9 32 0x28edd65d1e1f0919f3596e63119688d96d696f784bf3b8054632e49409adfa721be3181411804b7ea4b4d62a26e7fe4bf8325ad34b1814720b419a9372b4adb740a0c65db6170921ce4d61526eee5300f785de74fce3bdabc3721e6ea37e9ada4ecf40bca0d1a3f1977b7a8ecf1f26e1fc7579cf0dcb6a409135e12d82302c7c7273c375794c3f176bf18c71f5f814371971143d3e2db678b76a16b4fe396c5f14dfa5ae48f1eb53e3ba9e38e44d72cc3ba6e7e6684ef33a18e739b96324976817b0e9487e2e1dcfe343ff53d59db92dd23b9c9b3c66c7fd02e9d358d30fcb677158d5faa7cd3eb8ee9da86a1733345a4928d1c908096eb52f9378325ac7f26392c92f26b2dda4fdde95cb210d8d01d69e6e7dc1fdba5a390f76ea5fa6cf3300a3c961fa1234889ad7cc0b7794f9f949eccd026919f7963871a65a721af99ac87791f1df375b3ca103e2f1e439973dc87aa427bfd11133b)
(br 109
(pk 8 24 0x6b8763ddfa7ac741f8ea4996b0d9e4046b7edaa9d0a7cadd6c96302bf56a0f3f19721d6eee42260047e384d0f5e13441237f1cd6ab0cfef46bf7deb40f03cfc569fc390bcc72b53bcdc2ecfcee7ac72af81f5b723581b79fb243ee770462a387c1837c37cfd5fadd8c38c65153a4ab52995db1295b23f41bd4578d074e4f70f2a391ad67bf90d3f7b7177727796978452a71bf5f5687d2d0495b0e2ec9f8f)
(pk 9 37 0x26157abe541c025d86c72bfa7f252d9aa2dbdbd94dd020f6ba14e76d95c5b0bbf66b445095a38c0f435a5717c8d012b7bc369e15e11c82c818e907cea7367bcceed75cfb225db26b4b42b87e87d95e140c2a774b7c89ad7dcb655a221f8f3d925718d664ad0f704ad3f5c855e6b542228f1a9ee96969ad370fa644fa616c9d7857f721111b896b4cbf64ec94d4d942bfb57bf4375c9e415373c859dc7732e81798ef1eb656a96f39ad55b1117a9ec2a26d72bd3e10bdad93caba98ad07ec777fb9c5fdaffd94087efc8dcf75b3b9effa792fbcc87b64f649bad90be3944ee28e91d3c232efdb70235b32d16fbe177ee1d7f66cf3bdc96cae4f3bc31e96afb62f5128022fdfae498894dae7b5203ed906a1e2d6d91739cb65b27e821fcf08d79d35cd69fc5f40da64b56ca94dde72d41bf9bc3ee2076cbce1f537f635d7f3db4c6a7ad9d07a784a6f2771fbceb181e277279e64b64cb8d6ef1ff7cc75c96d01bf47203b5de61d197f65b10a4987c89731e02c8a13b)))
(br 115
(br 67
(pk 9 33 0x625ecadb68500a2ea60fbfb8f14dcf02ebf095387c171feda6c8cb94d48c6fb9c3d8ba15632dc73b6cacd414ddc6f8cb24a0d02017b1117d46b563a1c65de46aaf3916e4b69dde8319740924f4455a2787fa688ab63487a37919e538594a83e737a963409d4718e3858e5a9fde45f77cf6fded5f543735c7779c69afc2572d51abe770abddb608cfc30a7a32c11f1dec39aaa98ad5184fe398e02397ba549e573c569cfbe6bc0c373defc2b299efd477b5578ecf52b60e6b6a7158233d9ea3db6360ad55560157c0a470dcf48d2794ad51e7ab6dba7c2d9f8e5e51f725c8f69f05a05df0dd545f1cadd2cf71582e96d53dd6c275e5a472c60b9c2a61f9962deb8a63705c37b51a6959c21f1a8466751e9186e8d27ab52c17a7d5fc64b435db1c8cb854f5953b3d6e6e588fe9b21b8839a93c81db86e63f91c873e9b2d25a5bb9110e56af429bcebc372ef54ce94c6a6e594d41c65954cb9ed632dc351fedbd68f3b00496c712e5aefa0625c1c2a531a9af0abf7a8ac69a11b5d03c66bd53dd72724b54faa9d8d73b38fddd338404e3be53850725a3d4aad0b6ecc299ec36851898c565b31273a1)
(br 72
(pk 8 29 0x524cfdff639abecabd5560113e1f0f53f1c24d633b205158a6dd984ef84b7aa1ba142383b09d7ae3ae51a1f558054627c23ad82db632c85423d47d76b3dddb2a5232d46f276411c78442274d73b35c2335d635f08d44dec74f5c766cf24a0d02918230dc6a2b7f60151a3de4844c26cd72853909e23a8c3e2b14d989f181cc98fd4faa6deb807f790f86c65bd988420aa987cb6f608d2381465c5f6ba3dc61748c56feccc37bf0d5fd8beb929ba6ca82c3edb0dc36f2be14284718948cbaf16d7e66310faaa474b)
(pk 9 33 0x14cb66b578151e91a061b86dc652806db06ab6db0f94c767eba4717d46f21b428be4cf4d60b298dd86de502133113e3db69fcb6f627b5db3c238a62d9f9e99607fc65bf7b5f50cb1307feb7e1b9973df83f8d34b0a6f63c2409ee9f29f46a15b627daece9eb1f9ec4d6316c2aa31be2d8b71ab7cf5819ae6fb3a2bf725aa500c1b8371f5a815890737b48d6aa642a5a9f1357d51ae215cef6532d94abd3cc7bf217c87c44c7a75183993553120574d5ef2bf29da955dd4f92d4b1712d639553d02f2555e1857b3cc78f63691c723f65f06d6cd9e299e9962db9eaf0dd460ddaff6131eb6ab77212d1f9cd8ef3478bef2a30db2ae9823196f671930dd23ae4b684b725aa94c562910f8eaa01703f948fbbcf55a4f39e23c64b41453850063c4d562c7725cd3e42ccb57b9e6968fcf5721e9c9a9b667a469e553f54aa364d7ca9b70757955496cf629996332b3b)))
(br 109
(br 171
(pk 7 17 0x3cf1c091ccb50a5747aad54f25ff1d6a3101c6eeb3624c2a05b9007968fde60f73e29810c684bc20da923d2b62f64bb0a8aea642214b6a9d98e0f47db25686793ce7d469248c770275bcd6b4f8393b078fdc614e5a2a4a855fd5aa7c37d4eab5df02b651fae01e37215ae398e424b5b3e4cb)
(pk 9 33 0x37d2d367b3a1753889a25471dad465d02ef0f9df0e77f99ac2ba30eff42ec65ceca6371961ddb8456e37fd90df3979af827468d5a80401f6506b935a5aee77b623f7ead465c3e6b0eee54e93ca60cb865eba1d486cef9477b2a7476b9419addc954f8a62f0dba5aee40b5854b755206950e3e1ddc89f4fbd46e7e96a6fbd6791772d391e4ef2d262debf5b8e3cadc7639358764d72ee5ba984fe531e5ba68a50ebf87c4f9254fbcc658cb93de5de3f991dd0e968fc3c3b3ba10920a6c47f7202805b9127d9ad014dd893ea574fe35a7cad39afcade32647363a903627d4fb2a315fa6ee34ff320206e675c24abed68f2c6051580fe9f4951bcbbc3a6f8cf675c62b0fdea1f5a56eb91e4f8926a26e79e49efd478dc6b79392b41fd7812e5de0f795f89ab4568500b1e5a0d8d306d5c7c1bd3e01290a66525a225a3982db20da15084b5ad1e838f894a79935a95b240c9909d9e4856aad1dc3ccb1c653ecba671f9663f1233eca8d54954296cd59d91dadf3cc79dc725e11713b7f7))
(pk 8 43 0xe65b4796c9a43f00bc8be2ebfa9502b96bcbbd0e6bd237db67a2a12d81e9aa5b2521e8f3b06a76e71cc3be9856c49301e8f67481903039a2155b92d05172ac3bcf93158be0b46fb8c7f7f64374c8471886bae02a0ff752356dad96b8971e36d2edc27a92b5aa1cf4f7f386ab6ad9b9a59d3be4cf51e73a6e3be4cfd552a5ac738bcd0e7ae9854eddf5fdde5b3a8e1cdaabeeec3654aa0691a34a63986e11c62d77b2354dd324a3e246968f0a80e015ca1d5ab5136b92d3e7f70a53fc6057be017b25af64955caa8413e6529ed6c9eca987dee7a6583be4c547a37cd9e39aab953e739242382c3e76429bb5c65976ad41a9d46917a8c73d932d85537bf))))
(br 154
(br 111
(pk 8 22 0x74fd76bd95fcf66d6259a1b95c624ec2b541e9b9eaf585a3ac67090b465c6f8b3c1ead469147876e2554dd1eca99dde8a2273e4948c5fb136a3db13d1895a5eb511363547bb2c4c553b03e1504a69bb33d94dcf6da26711117d3e63bd66c4dced5c7b2d9c536f653cc625adf64ae1b9a26746a5ab53ce767a22aa261ec83572f53eef59677da2227a5a9dc51255a9e3d628bd4f8ec8af7b453eda92688983ce99dc02daf73b42b319d6a7a22da664a3b9b0ce5e7779cf642cadcd0dc56e9917bc65d3666079136c95e8563dc6cb6f52f23ded659ea6f6cdcfc0ac548c5b2f4b)
(br 106
(br 67
(pk 8 30 0x4a7f7a9f1380e3f111849a675ed13c7d5633e9e113ef080903b4b58f5b6789e0932e31d3c048b04f3ed34992b412b84f8ad62f5b07e121605a5acab486e2f35a9c4e6629cc95c95068cda7acc605b6bb9de4f33ec4ef22cd02c3c5e5c719cb41eb2c9459e66b58fc96bd607eac522ed92d4d938cec7a7c82b6298eb5e139f197669ecfd95c443a03a8d3c35ee58fc1e4a6b0b7a31c3db4ee09e8cf677cd3f6095795c5e2b1155adf345ee014ca48f403cb63c6d66c655758d59d1beeeab31fbd4eb533a091e5353b318e0b69cb4949e048e8d6661e5e13319a992bd31ccb8aaf6281e44aac1682b07f692487463338d72d2a82c946254a6cfc32e568f9913c31bd1f93f9)
(br 87
(pk 8 36 0x6e4ed2af8be7679c578427f7265fed5df7b2af09d1ef36592d27c0afb92d271b0541e8f73c1d11cb2ccf11ece9f06ea40f4b4d329d713646e220f4a02bd84f6cf75b1e89d1e7b6da0a9f3482277384c1e07fbe547a79fdd956d96cd48f0ae5bb4411f8893859aeab3ccb4023dc75a93db4dad67b1353198cc3be427ed4824c44b663f85bdc9e05bd9c6a8d6262b367a3ce2daaaaf6bad444bc2b66a5a52db359069f2baab5c3ab504888127727a467113edb12dd7aa3526cb6782b6a3f13904996dec5)
(pk 8 28 0x52292930ab4d14935fd5603bbc7467e914d7dae08fe27d785eb5d4c092b3cfad9ce67456e98bdafb633cd16f689c167f08fdb13ba785787dcc76d9dfae7157afe0b252983e649689c78f3f1de7da68acfd912ab5be6888a487ac9296b59dcd9e8391233e9e177894cb8ac6b268f5e1098a59bd0d473935307f336a33da12bd1327f279134b5deda8f11257b31cc766abcb6d707b595de70e80e453315d4cf6db557a13a0bd63d3307ec4ab8ff641ac3f99c70791226ec6276d47f94fe639e54aad6c6bf8bde73d95847f68a9f2ac2fc75e177b6859df63912e2d736d796c3ad882944f7da98e0b2483c0eb7c0469077dcb6512ed14f3b46dc73f3bcb4022dbbe642b2532e1312a999ba6db1977a3d6cf25b1e7949267d94f)))
(br 101
(pk 9 29 0x9682325bdf7b8d3da73925071c44f3ef53f5e15277ccf3b23d61ebc7da0f0d7d504aeb603aceed9695d8914904fc62bc2ef89fa629db16e9f14857a7d4e3f671e04ef769155ce4fec732939cd10d90a27dae9a9f2f868cb51e7ca0a8528e2b49cedb2d8f87ac9de5ea150786c94ba6a7c428f98a3ebc25acc2a373455f7cad2af1ab1ce76da9f19fadfc4f36de96d2c1396a9e1fc73386ea7d0aaf1147afef26d66567a84e5b3cf7c451e7753cb4d9e790f34485af17cf3d247f7e4ac5bad1235bb5339171c59f2d50748e145db2d248cdb4e78f2087abc95b6a47eca71d339c8758463e47948e6175796d5c2dfa93d6adadb14c7d3e19b1ccefec1e351cc45b62b75b48be68bcabce7bfd963d52d47b301c5f579e55c3e33bf8c4333f0fda8899cbc6613adb6bc85496bfcd9043be75a45e1515809b048b4a8ef472d2cb22fa878735a226d8f13d6d4e577b)
(br 96
(pk 9 36 0x5a6bba6b2cec92e3d69c45978e6b45670aabd4ea741bf9a2ef35d3538c74b2f048cba6d14ca8791183c6ec8900a6e473f39f03f49d6af18fa59caea4012dde3a9d029d9bf83e948327388a41eaa6753a2b7b21db2c2be425b1d7c231139fed056f67cb6b5d5ebf95decad0cd9f1d4eaff4618e0a1509d57cdd05238054e94c2df40637d1ea467e6e9b4f084eaf84238c52c944e07d486d3c2821b9ac275e70a92b3336293c212d75fc3ff64f2e229672ba8d06ee2581ea42a7b6b80e8f4538f7831c4fb5b7374187d7f57854a61b83deaa738a092f94d948584b464b46abd7f6b95d4e7753af55b0cebfa6eb41fa3cae0159667cd7b85599edb632e532553a1753bbf626dda889ea6c496a41d496919a99eacd13e39f4b40d0a832cb661bc506fe387da4ceaf656a849c759f778cb9d96912c3d15eb247ae25bb8179bacb2499f90249c8a949ba2ed8544bda24dfc29670a6a4945b138bb9e60d67daebfaad795b60389c2a4b1e6d92d6c2de3cd956f3d5edb3351eabf247b396da55c668a712db6c2aaa4a2701db68c8f31e2bd8af2d9fb0daad0a53b5ae6d1d16ecb01d4ebd97aa092858176af436d695d8eb50ebcbd454f)
(pk 7 24 0xb89cf58e4361bb6d32f547afeb2c926882a6892598f74896944905a29d2969a2efc529a3c0ff70de680f52709dcbc298a575fddf3f19aa4ee535fc5e562586f9f9cf361de292d70bd94d95c9ea7254794decf70b03d65abc2a32e1d1a9ac164f4b4f436efafe171394debd3)))))
(br 158
(br 133
(pk 9 34 0xb0967e05f7a5a6b6dc75fc5fc7e96dba06efaa86e53091edc0a5891258c56fdc7691961d8aa740725b068d57837e3bf55851ed5f0aa8e6db260b3b92ce314dfaadb2196bfef9b54c6d1f093f52a6e23465c3eb7c78a6d0bfbad85332d04637192e6407c99630dc96c8e32c536e03e3b33dc16db4dc4e9f013368a01429c8efc736cff5c6d96a659c2f831a354e8254805146a39fa643ba951adf5fc56ce85b6da43d6cdac3f837ee3a155639f202f1cd9e449c43af1ccd953679c47465c2e7ace71a7c62b163db53ed719d54db89001a8f1c7ebc26cf0df048fc2d3c22d99709b3f786633f79689813c4bbb3acd9e9e16917c65cced677911ac16ee10eeb969c8693dc7cb72d351c84d19f41255b273800d1467b40befc74f0888cb99cdb47fa1ae5a63fba8cc60a7bc65f1e647123a0b4cf98b6992659ccb19932a47eb656fb3a67f2764682c721b338772d799c5e5fabf875062277e092d08b63b338552d0eefc4ce2874192d397ead9337957)
(br 175
(br 77
(pk 7 26 0x4bf9352839ceaa09dbf1a148bb76582d1aaf4d86e2932ca6a7c96a9f5b285596aa6d52b64514b391c7bc56d99acb9902c5c8a13da9e10e9ac9bab02db6b2e642e7be44b5496c65afe0b5b20dd9a642304edc5bda53196155fd368442bf05a8d1a1babc2a32de55c6b15e64cd65aa85d2dd7)
(pk 9 28 0x2d8b701af5fc1da26643b2646df8093b039995cf36591ae25e565a8e4d3629b2786ea7ccf9e6679376c81f910eafe29efb57f335b35605bcc4ccde80defc7e2b8ab76e319f55876bf26e243b9b0bad925a65ee666db2e5ac717e961b15aa9fd94afd7f3124cae2dc9a06150d95dae6b665f87c4e0e5bb9c32c6e6385b6c664b9ba9f22cc96cf184c5cdb13694f0874d6ab45596993df23d625c533312d713559ad65ed7081b1d0cc3ece5af27396f7c2762f931eb6b0eccc6f90f2bdcd62baa31cef6cefcc88932db2643e73e919d6cd4965a5a1496cd91465c3e2252d71ccce8d4ca6d6c5bda03e6b6e8d07d987e45b5366db5876b665a9f06e5b1153e6746804d348ee3cb466a496db7e1accc357ad56135b968e29632ea7d36da3f7a1e8ff68acf5b3a1736a5858564507f15ee87950a1b00fe1b94d41ea9ac351968b3231e653f8e6af42a6d7fe429a6cef8cc72dced9809ab5622812d676232d16e9f16c672d7a0b76f54dbda32dee99b2cbf1702b785b5b61b86ca61f01c9e968cb9eaad4fa5cdc0fbd05865ccabd2a4dcf4e32668bddb42a532baaa1))
(pk 8 29 0x211eab63d56d2d16edcd329f91d338e77d0a1445563953d18b665afebf0868d5c5bd71d3aaa7c4305336596f6c8ec0d72d3d53efd5bb718ad6e99672c964e5aae8de4a34b42aa7d324b225561d18c05eabf19608daf5e3f71cce80d564f0536f8efd3d6ab1c8ecaeb2c9fe43abf172d913196b632e2b4693de66700bca5a1b0e92d5ba91ea9865ab8cf3259699bf065edd3232d1a390d96f1c2fdb267465c890087565a65368d5b95d6cbca59ebae79a7e2b8c31efe292c5c8a7a6b09c896cd507c3967ac897902bcc0777c983ea532761a27eaa0af7dc6223b42e214a8edc7696b3)))
(br 166
(br 114
(br 175
(pk 8 26 0x3fb1639685efc629192c56a7d031eb850997dec9ec9d95fb61d99f8a1ddb225f198e6582c271e2b8964d7f718f6aa3cc4a138c56709edeb9a098c4d4d6d28f71271cdce3677b8f74f9891d8f61a9332c1dcdc7f68f77aa9991eb246be1a7c3f2dfd73a7b3568a5bcb43b1d7e8ac47d2bb487f853f467ad953ef77aa799ada96c18013f6399624addc21763ef57a20d7fa544fbb0fd150b3)
(pk 9 27 0x3689cf401420f2bddc8aae624a7c7c6582d1976903f145632aa59bd90994dbb6c838f26e2bda0cbe6e93f33491b36b058626dd3c0769d63bd8117e6bcd0baa89c85c77f0cd4cc83f0849dedd907f0019b3cb77a477133979e5be7b021d008f4cf8891ddeb4fe9a54e39ab148584f3f830cf804164f4185fab6b16ecee5bd3a01559eb3f0950e9ac163933e1524760987ebd9a424af77a81fcd7aaa89b6cd64f065d3e04723b8796c6e12b865bd0fd7ec73383c96cabdd4fa11d8afbf278cb15804e71d05c4e8b775f23c57107b1426ab7eb705b8a650741558ed7f0ecac7142f75385ccdb537968e77bb48ae0a0cb7bf05f4d2fc3cf5310ef066e7a31edcbe69bb61f996579a465c02490bb1c577e72674bb8126e73ff639e9f8a0c4fc5dfab487d4fed3be951e1df57c11ea907b3a311ce28ada5fd9fda538a0ee31968f4df3426c491505553742f62906256f55553e8213a3b292bc762b8cced9))
(br 106
(br 133
(pk 8 25 0x9bb6a9f1d03312fd6936c7a92ace851c5d56713383c40bbbf73d617331487b4afeab0ff34338d66f3205b3768e5ac17d499dc73c21eb66f7b7cdb26f573f8d60fb3a085c1e051b0d9e3f6bb642907fb8adfad23f2c6b2eb7d3c2ab6d14c7930e8699a98e1e63db23d6f74496fc062534e4e908091f6634d631ace2776744d6fb1c7ece339eb1fa3dfa171faa4a6aacf695e5a06c958e33e2f2808e58e5afd9)
(pk 9 30 0x7cceaa04e3e3a7a11e5a7193723c4cfc67cd29e33c041be021600b898ece1d3d406330e8adb4160aabe6e7b2d638d4cfb41e7a7133b2d2125b3255cf0afe1d0fd321680cd1624130f5b9993d1e0b3d2acb46b3889b35784163a4b5a23e4b45366cd478899e13bfee33e80cd1058bf7956358cf197338a3825578e00379e5d9a26a3a92a9353c280c14db2a898edb24b6df24ea5a319acf436a7ca41693504ce0e3521b182d8a00930cbaf0bf6094ce3a5a05ef79e0f8eaacf47b4a786955b2197b7e04aa26406f4e4d9e09ba9451499769c719804e22667abc537fde57d58a60326ed13b3c33c5d9d5be925e577b1fd90f4672d02ccd026cf5fc9ef79bad921ef9fc638cc5c66675fc1e16a9cdf40e957e9dc2a1d06e4cf4c70b18d3fa0a0336789d6f956d1389287f6cd1823ff4c3fa54da157bb35de32c7ce2bf8addf2986587c982ba51e25a39677d49d90594d7eda2e34ddf3b29bb12248cb82e32c5635daf77635fd56390525a279d1ac65cf43cbfd3e2c6efcfe17d3fafe96cd928f5df421ac07d97b))
(br 109
(pk 6 20 0x4113b9b23979eb4fab42ff6491edcef1475699671d3b8e53aa7cadc74b6ac2f2655c7865a78efab47ab80472a54830ada49)
(br 202
(pk 8 36 0x927ad2b715c15255019a21b579065a4a764737b77c7b7136799cad1edeadcce6581ef3e4917d4ea1465a92a33eb76d9c7d948e289c169941ca3da0163da3e698b2d24d7af081e96addb71c96ff653253a7ee63eb3c96ab865d5ed17bbf0bebc2370cb4b0e72f12d0b4e2ce9ddee292d36ef8ad08dabf7b15908461760bff65a854792d77da49674e207fb2f3e2fa8c7319f53bc615bd9bf816bf01)
(br 98
(br 102
(pk 5 17 0x31f353c20f654d32b6dc5f51a0432cbc36db3d98283b8d4fa7f)
(br 115
(pk 7 18 0xb773fab6cb18154a8be838474782c2b1a96c6afcd291975bb8efc27fa85509b6188027e4c58d4c2fb5996a7c1a632f5e8fbf4294856658f80b2bc7efc5f02a3c84eec9a8e6c11c3df5bf55a9f51a5a2f2dbfef692fcfce333cc72f9c25f958fecfe9f25b0197f1e24bd3cb63a5b561892b32c32d2d40a9f4f12de39b34d385a4d69fddea7cf50180506ab42d18db3f4337)
(br 85
(pk 6 26 0x7c19becc5ad00e3abc9e96a3c1f830bd896daa9255eafaad6a78465c637b2534368541d36b6317fd48bfdb8c63c55b996529fd7f250594d37)
(pk 9 26 0x3a6570aa057851ebfa9cee739366a9f55837f355f6da6e32c3627d0182cee85424f099e854a64a52af0fb49c59d77a9c6a6b550bcd9d363bbd0a73e0f27b6c82fdb7054f729172782ee125ae213f6caf5bebc23f3f4cb925dc9904d4cd07adc471f25014263e658cb6b1f82fd20c0a0c82eb778bb0f4b5fd82e5741bdd2d2ecc458efce24a1969e2d098b19be810aa5ba411fe0aad7e2b634cb7ac11ff35b62f8cbce80bc17976e7a709b61e96b3b3704ce9d5efa1208cf0bb6c09a77214286c156b1aea9df264df3a4a1df271acea04cb2f2158e07f1e089f25278044e9f1764957cf7b744627c5d9df7a41f76b3c5336fec7b5f7e810169f0538f076c6253e947387f6e6582d196bc25b8cb0b83cfca7ce9a91cefc39e0a50cb1f1a8b1afde587d0b5482f4017118e699a1f0d894e685216f842665d360fac6f7388546a1bf57480aef9c44d0ab71cc9e1f99615421fbbe15778c536d27ace86d4f8e6fd79681579c50a5347ea0a6abe27ddf7e09557e98f04bccd75abc82659fa0f15335e925b60826f9e9c7a6ab5a314d8e6a7de5a6e1564a86d0829c74118bcb3f7e854036e8531d2802ee0e35afd924021b1b6c5c9fecc5))))
(pk 7 30 0x3ff647ec1209f9e83de5b6c65bbccda7e287308c2ffb8bc3f9fc4136cbdde178f67368c897969666d19adde710f8507225ae597ea9f72c961e2591735df5312d7fee28cbd290777edf1d1eaf52452b4bd5c53f6cafc92824e55cc86d97a9267b233976e494f2292a12d9bf87ed5a1b6da0f2389dee2b139697fc6da01))))))
(br 174
(br 182
(pk 7 27 0xbeac096634c3c2680cf76e63858cc4719f26ed663fe8f6f487af3b1882f53c3a52dc9c1d828331db56ed4ee24a504f68340ad87644115e540805a5ee7392a9c09fa7efc73b79f3bcac7b04127092cd6ce1ec8a138933a2c392bf433c3e742fef4d90a9faf4ecd2ef078895a0e2dc10bda61d8b8e679e6c4e4b0ed9b34ab6e7bb655af5)
(br 106
(pk 8 33 0x6713edc5bd38d53680616b621533b6da6955f9dc99e7aa52b14aaf462411ccca2168fb48b86b321774a9f87bb3a71f8784dd8ed905f789e632a99f229985a1f02437d9a7afc5b3f2957a0b9b8f426cc1633e995b2bf0274f0fea3f82c56b66ac38354dfbccc6fb342eb6416fd1cb499dac6b04ed3be3c843be06bc7ad76823f35a9c7a6307ebe0b4c92b690912a8d31f2aed0d54c2e0bc7a083e4cf389db9043c7a4433f364a77d0bd9b60b0139d15cc7ab4e0ebac7599f0d94875d39315f56d202337dcb4f84a2698cfc0a3cee43f90ffe73f05bccb2ed23fef059e37f486d157ea7137ac05bbde6511d0f1338ef32b9a7cf958708ed88bb05a3d65de68a33ed3fa6b3691212f)
(pk 8 28 0x2bc1c8e70787c0f87117b8a31956cc167badaff7e29db25fc7411b8c9ba10bfa793457abf7ba9d7f2597eaae341c16a56c85db1ef1ec79b5de1f5fdba64b657e5629222077e1e3bc9c28ce5f8ac9afe1742a0f566d2dded09b43be62a541ebfce93318bfaa1f695b23183d4e222d98a5683949578c4e995d96e05c9b628517fd30178de83c8a85ae29f7ef2ded9256606fc55d90c10f67adf96d0a338fad907909a207db8885e2a3d07711e99e6d969b)))
(pk 0 0 0x0))))))
(br 157
(br 154
(br 72
(pk 8 29 0x6d04e5ab5049e9d86d067bd299551bc16fac1e8513345030a8a7fe4a3b666d1dd967faa84d9a1146cc858504d9ef38e46a7b197318f68db5a4d2dad669990edeb1eea92d35b78d14492d28dea4807611ee0caa847e25a7ace68984f7e237a8c7e55da0f78b4924242dbd13acb35c6954f4b63b3db5cf583cdfde55338989cbb77948351a6b6920b4cb54651128356f9127699b503c267f5b14049d8cef4616cf2cb8d09f696d0e424677a5d91ad9e517285db3b4878761dd19391e0eb3c194ef67d76aad17)
(br 77
(pk 9 36 0x14fc537469248dd2a3059c4d66cf778cc6cf5a9308e6f0595fa329f699e7e0e2ba5223d2d7034dea6bf8a7d97a28debfdecc780d265eaa739ecb619bd9b1e99b0a648bb452a4e6627d5f15bfd7f6d4d96d11bce3f3d9251f2d28d6a2bb6782cb53f15e34569b6d1bd98cf659ecd10b46c4fd463087f11a285a3d31b6ba2823123aa379d32ce3679bc2c3f7ac246f1845e663398cfc491d1268dd11ef6a36b46657dbe3c698c2cc51b0daf78f47e8af13d64a9b0b4928f71223095467b7b55e2168fc16c7cb431a6d151187a10cc982cd9e039c4673f56a5adab2cc268ad449273d8b813b526d98cd5e5aaad726dcf5fd1a73a9f09ad86e1342f64671e0b548160f2d8fc86b442a7d84b533297b2428229b7b6792d99fac51969d6bc2a4a6ce8cba3565c452ba8c9d784077a2b3891a33b9fa7c6754666f87b17488a1fec92d0b2502d96bd6035e848ced633bf8e47ac2452f25a61da4b7eb15d6c8b3251a111a92154c92b490b68be3c66331ba64934990b6a8da7bc8f7b02430a3c0a32e2f29ec4df4c9eca24905bbcd6d2dee5)
(br 82
(pk 8 27 0x1d5965b24b5cf5976d21689c6a2b047690f25333d86cfa31294c31f8abe42ce7115fa7411fa2426cf0717459e9d05bf647f9653b268cf0c60719e8ca30ea49574954927ecaeab0796d145cf6f4ec7b1ee8d4fcd916341d909ad1e4ace495397857c84259e643f178d43e534caaa0e174d99d688af548f4374632e2f318255f2484f4e23e8f621dc1c3a47bd633cc92aa8e433bd2baac5616a9c925347ad9ec674221711cff78ae8a1777c683d5becca2399d62b2d9ee8dfe4a422f294c85a1657dac1d6f0374b948247b32ede2699c4d6991fab416d3ea7294d9bda7eb)
(pk 9 31 0x65c9d9c4145c7f31998789f19859a688de81e6a09dee93d92863691761e3534d11874f617a705f6aa9b55f78874678f25138afd1d3e49710cf46a769078487a16ffef0aaf44f471a6b199a6571cfb39f8b144beb111b39a657519d60b1168cd651175bb46abed2493442d2282b93c11499e8cc6689c45e168d416b5b947bb42c59fd67b0fd284db4cc168d24bc5a47e6baa34d1acb176174e0b43b177144c9c4f99c16c79a6be51ed551f9c5e36fcb42bcb4e545338ac26275b2500a4cae1a2bc78b65e33b2cfaf69ece40dfd64b49c95ae2f8aca55ed2738bcb67b04d9d2d8ab2db60c0c6ae0b3b446aa6cf34c2e367e90efbc27f59ac3b53aa85da544faf681a3d0fa7cdaa78f05c27a2058bd3b33292b9cf2534cfad6334bbc2e6b1b8f5123f53cb4d9e4b5a7a2738341205d3e53e3b5be831e85d18171a068772d67b528c935a4599))))
(br 158
(br 77
(pk 8 25 0x7eb6a32b89ccd6c89a288aa7ead847aefc5ba741a9928edcd76b2fcc2e3389ada546758cf8751a32eb5d105c5bab4cb39bcb67ea3135b90701823344070cb21e890723871e8df834bfad18634dace796260b0fd089ccc2e8a5fab98532fac4a87417bd419c4a2b7569bf5c02cbe99216bfd671d89c8b69913217e85fbcd738cb6f45d98cae4a99138ce4c2e8b2d2a8be196ce139c54642f411bbc4d4f85d7fc48716d5b22612511c65a38b38e2bf21551a96c944e0b1c584abb5de417ac26cc676f7a99b2c42710da0eb74ca8c4df58cbf3)
(pk 8 33 0x65915ea644ead6c40d5d8965a0bf78b64c1da2bda32fc87eb2143bfad98b6261b5fdf5afc5b2b33ab16c969da9065999d9ea8c36aa833850be64b48511945fe52aa5faa9070a431441c2b34c89c96cb0fea86cc61d1cce76ba350612dfac6a768d418dd0ae3559f5ad95c26a6525ba5b7ea7c9466659ae1dcb7bc098a2ed2db2c32c34db5a1c54fed670cb272abf43b3904ac6acb0ed65928595cccb2e14fd4480d69f78b7f593651adc18891dacbaf91505a5de0b29b5ccdb65af47ed6e7a7128c2fde747eb38f5c5198c890eaddadf6bcb55683f30cb991f1d8d9b890ab2d3b712ff4d87696b371db914e65253b565fdc203979fd627de28d676fae0fcedfb026cb29f0ed2d38b4a9faac233a679682cbc5789afc16533b5b198685e945f95f26a7ebc9ed9))
(br 87
(pk 9 32 0x1d85835fe7b439ca81744a30d6cdffb56c9768106827f44cfaf4afc6583c23feb5bb35f8cb079c7bc3eb0b66ae43cc9b6b41ecfd688c2dded27bb7438cb5697657408353226af9f9f58478ec3bab46bca3f6d7fb5c1ff5b35f8cb4140835ebc4ce4a274506772d96f1208a8a6931cee516378f9681bbe40c4ce62c7fe551b3c59c15b893dfc50986afe208058a5e15bf13db2a710a1e7fbd0a86c1aa35b272b315c231ca2f5b1eb4acb138ba0e3d13e32cb4a9b1141687bd99c0f2717629b64264e495382e8cbfe24d3de383fbd1ec5789797e73cd9e7664a767784cf15fbd28c9cccece17aa14f6a61ca394bc177a7670a144e33fa99927688af17799d4e272da46ae8551a0e0d254db8e64175b2ff0b3cec1e55332607cd9ce2abddf96335c9bbf5b07616af5719aa8a2b6357a57d57c4835fb8d6c97ef6a4da1ad6c7e138d41bf1cde2afa6eb646ad72f4cfd72d)
(br 123
(pk 6 20 0x3e50fefe08d55f5b29b9bd467296c7714b654dc72d0b8494095dc6688355f41cde1529a6e72a8c772d6609a0e157a32ce529ed4dbd9)
(br 174
(pk 9 25 0x6107b699b5c3b7a10f7ef6823b0b948cf8f6aa162abda114d840d9db3fac136b947789984fceff670ee6452d715899ecb1b48f617ff550ed6ccd0b14671ec14a0d4b1bfb158ec0abfb8cb77e3d2db8ca49984434e15a9f6a643b664a216d3d85b2c4229908e6f6f2c8d43bf77e46abfd626d0c11a8725743b4c1e06f87ffac4def8936a6eac29bf91cda2e67069849457990e7aa4a9b2beb97e42daf18a3d5fb36727c99895fdc64de1fccd0a169ce37c1653532450b45685e23daf96c43b4261a05acd285cc365fa8b7074e41e520d2debbfd36fed237182357afd4626ab268141078a5ea6d375bef1058676e13fdaa418a330d9f9175c3d26a6bf90f7ee33b2ddc455bf71bf5fe820d30d963d629cafad360d0a8e5d74dcae5e1a25362bd87696d9)
(pk 9 30 0xb99cd37e8beb7cd9e70addea3d367adf5b8ed0885a2214cde9a26353ad9035ca3334cb73253ee35d8f504b65b3c733790999ad6e68c51ea9c3bc2e6ecc3c095386372e90ec3b0d4da9d0a52a7f69d1196f137bfcf5548515f65e5a473b2e3196196af9ebcd326f5221ff77caabfa98a5fee5133e611bc5986ca3a7cb60a73c2fd159eb662f4ca1ce74d8a3b496d4f9a2527623d3287719caff17fb2ae0ee8c8768334d9d9796a71780ed2723ba3261cbecdf8a6a7cabdf696d1796f5cf64e895bfc3b9b41947e62da919ba2d2f12242af3aad707e72859a2e884aadd80ef3ce21d43815fe33a748df31bed72dbc5a57f6e29f5bb3531497db206747b17e82317d365b23666acfda1ce2f1696d5f89d6fd60632b8fc2dfa7aaa2bbcdfb466f78a16b94834563d6fc9ad90cb5f85dae6f40a0d5af343a9f1ded2652a2bdacb))))))
(br 102
(br 167
(pk 9 26 0x13c2a7c93d6e79b2c077e824ece5744a300fee32d8e407745061e4f099d065b2b25afac3b2fbf2b8347aff398a6348d7b05f972679132bbd96683481b2dd130b9727b628d4b47b3e6b2c7e873c979cba7c19e52df13eb7449ed882c12d77b211cc2810a6cbf251468eedc3bf2ee50e6447ea26573cf2e03835ae793928fa2f12785ee50ee5a513cb382ff649f1a1fd96f4f2de07adfcecc415bb6279172784cfdfe96acb779bd9d680f5968d1cc6254934a7f94a5a75b5cb6af69389bd65a6c764e2fe5a40abcdee987c4c369694acb7fbd929b2c23928ac2a9e10fa8d061b14bf61ceacbcb2c1f13f3ef148ad377e799e765db817c872e56b96c13a3e5ca7de4e5613c8aff9b8cb17aaf2250272ba20387dfe519c9bd06519cb1ad75b8b72d1856e6f5f96d2d27d68a499d15ba9c59eaf6928bbd7e6fe5feb4b)
(br 177
(br 123
(pk 7 21 0x1e56fcb96d5ad7294b4792dfabd96b9a2e5efd0712ffc1a57718d1666f0cf9755b5cb60d57a8ca4e5e9fb9803835d13395ee665832ee64c48c99d8d65bcb56adb72ee3133976bbc4ecde660db2c179b)
(br 113
(pk 8 22 0x5f8bcb899143c16cc35d20f379e29471d6fb89bfc3e05bdd0ef157b49bf9712adb6feb2b6fcf245b5007fffad46f4f26141718824f9976d92898ac2b8a65865a2adf3456b08c32d25a1ef319d18c27ec0adbf23097c616f185e8ce9f5f89ad59ab2d15497e57f97419b3c9237b92fd6b2d9a419ef2e15e395f46e3137128cab3d9a357edc2398ef57e1b2b9bd9a830aee3344947a520bdb158e6ee1f44613b72fc3d06291bf22df44ce0d4b4f2513c8261a7213b7770561b4f8897928e71945eb08e2dfd65977e1b4b6d4bc2b185fb5966641f2e528d1be8cc7337fbccb4f25e2773)
(br 109
(pk 9 31 0x3dcde2f186b4ee4f78896bdc1639519cb8782985119dfc9cbbe57e89f27bc4ee659c632c773dcb52f054d9263b997059cbd578db80a1f4dcf54f86c7aa2817643bf93b13f836a52d2f0e6a9ecc1cf669f0cb8d63b5c28e5101daee8a5bcb880fca0e5283b2cb2d2d6730a04c77fd693de39a411f053449e7ff95bab5df1a923d3e8d2b7d931d496ec2ca8a4e5eddecd51ff9a560f84641d6eec8a40f1b3b015075beb8875a8fa34de28f971598940a35e36e5bcb53fb5f8c32d6ee792313cb9a11d6eedcee050462f95afd8df2dfc5d32b5bc37e39dc6c969c83652625033b0cbadf973ca8d6aad30bd9b84fcd56ab8d89031f775683cf5930d1196f649fcbb3405f2f120c3cf2a4836f2f094db8de96a475a7194b5dd92b55c52c3eff5827ea68bd972e139b272f6ead2795de2969dd071961a13f97518a7c9cf98f060b079bde202d6965934695b2d09869e52d2fb98a7c6587cf456ff024bcf3eef1397cd2f844afa865c4653ee5f5cae7728eac5)
(br 140
(pk 5 17 0x397518cb87354f41e52969309f92b8359a8d37bc55a61)
(br 100
(pk 6 20 0x93547bf97ab6aad3d37c1397db2fcad2d53e72fae6bad8f5e5847132c7a5ef3c5397196bf38a541dc65a9dbeb)
(br 139
(pk 7 30 0x65946613d1962f1bcadbdee08c43e4ac714706dd23b4bcb40ca341f52be5aff20cbc1beabdbfb0fa061bbf3cb522fc5c525e579ee0987d91a25265a9f1485ae5cbb101bdb5a5b65903123df979cbd591f92fc534ad05ea9e3d92f3b0a3832b4b4d67a158bb8957c62865f7beb)
(br 103
(pk 8 27 0x1f7b0f5bd6fcba051a20f97968b7e5d4d1be8c0ff915b5d6593d7e5b814d7d3789e8d7e986f4a0704e5ffc519bf979195cd358ed7469eda96eec87af65237889f6b96b7e81f2e7b21e3ddb8771778b5c7dfe52534f2a35527bc4a56e72faef540e0d785e0976535eece904d4ce0f7abd913eb2dae91bfca5033678af6c0bf5f46b7415b2ac2faa901d1bdf971be4677b45ae5b291eedd84826b32c2be27c65a467755bff255b578872f502a32d985c4e5c56534ee0f6d94a8cff309be089f78d3e3beaad5029692d052d8cb27afd6e612aeb85765bc41eafbce82761ef6d235e1359e8cba35ec95c733cd963dfaadc6b1971be5ba91c92bd9079edf8d739338e62b07996a7cb2e04b55b2f)
(pk 8 36 0x72d676e307a0a0deabc2b70ade65af34092db2cdcb36fcb7446bfd2d92db53a29e6dcd93d1973622baa4b6dc96d79dbd55a398f25e774099cf5f5aa8bef52d93d4f8f2762ed88776ead16ed5485e659ee1da7840743a341ee8af0a0de740beb1972f3d0eedcb2ebc5a9d996f51cd5a724caa2be5c79db7b11be52d6913e07de4bc14b2ccb31c5cad3953e4b5ed025b3d07bdc1d8fbb217b9e1dc1c779dd525bcb82ff5df8f39dcdc35348b7fac8db536fc8e45639979e9311fdaef54dd5565b973da520dbcf3fb21970bbcead37a6ea3079eb9757869eeae61))))))))
(br 172
(br 133
(pk 8 32 0x10323b1cfd8815fdd3db28e151cc36663d8a2643fb83dc643adfdb3ce1d73cb7d6211db1253b0ee0a0cd6710a875c08e5e277258233585706b2fc88af76c4d677ae3dda7ce6bbd3bea239bfc2a661d729ae0ed977f2d2cb1cdc65f22ab897ec876bf25a0d566b12fc56cb2ccb1c6f738d994c945608e3ebf98e0a63d3ebff272aa86dae597eca9cb632f9a596811ca5afd6c5ae5b8d00bf9e5a8a33e514fe68b953c2bc232e7a1d3ba6c5f4084cef8e86ce53d254d999b61e5b5e14f0bd45f01c65e1c96156695c73745eca9fa32cb0d31d65afe832baf083465de717d4fb786b2f296dfe4abf92ddbaa6deb9d95cd74b1eb30ec3affb2ce88eccb0cb5fcbe158685fab53e2d9d13bbf79b5)
(pk 9 32 0x1ed26f3dc714729f91cd1744f661d56af1cd1bdc07f1d5e41f6452e57bd181e614083e63d3ef3439a266b8c53cc77d7c8cd617f9bdee8aafdb0150ff53b2ffe3336fc53968a2b67b2ae30996229857eaf5b1976a2508c96eb9b679afb2cab2d9df4b5e24f5a9bc65a6f6caac27ec315325bae83afd659d887968c44f96dea0b8576c9e32d5af71cd6592d1ac77f9995ce1261ecd3e1372d194c944e6f27bdde2e319651b8c65da868cd66b529b5dec82eaa760b9ace5197141317557b95d9a5363acbdb2d59a96135b06954bcacdee9696c764b611e4be79a7c1976a40e3b098f4653e1e668b81dc7729075b4b4d8897e6fdc663acb26e136cb6d7468359a575a98565d3f78ad8a66b3197ecf9eb7ce208cce5874622f8af814ec6c1eefbce3a8d857f3369f3c8738e84d3ccfe56d2541d86ceea7503e54836abd11ecf9338d0a4cb271571d6caf86877658f38eff53af338a0db1279bdae7a4adb2df195c91dc72d3c8551a5727ab52d2773))
(br 182
(br 166
(pk 9 34 0x5d9970b907fdb461c17af85a3be5ce5de9c4e51a30473e9f8a1cbd3e3b8bec83e7a817b909a33e3973d53ef662a7ff37d6839b0d7b65e17859b64c358d62a837b26f0e6eb0a39d81f0c06f797395982f80c45e5d36734b3332e154d9fb40cd63529bd5c4aacf5ec9ec9cd076db8c84d139e7cb9c4946bf7419ec9633f9a0ee768168a0d364a0e665dee837b2356b967654fc51392cf44c84d07e39145f7b85a394fd1f63b32134e3f65073d8ec3a33f6e1cd5cb7d84266612c4d7f41cf5bc38e2d550be3b4ddb836e9f1213ab20c761e7a0b58416fb26b36ccc6626b713b49d9238796fec82fe3b092cb3cd34f64966b25cd2062a35ee613b923b44e6351c9e18134c8153f238983d5e553b7ec33179dadc1e3a05bd353e611ce035238fd92a956281669b9d4d909d3b28a079309f970233a7db663fa59c7ec859f73c70150e83bbda495b626713dfac66ae1fb4081e6659eb7205bf1d1a1d48e39610f54fc57bad)
(br 158
(pk 8 21 0x1798ea46b96b89468555a137a270c272ccbc2adb7378b6b7e31d12dab5b64a6b796317a8adee81b08bfeb247a7d5e17cb73600e7296ade28720a8a7de5a456f1ebbc217de85e954f92d6105a6cf301d99f5a5bd13a36e45273b1d9332283303bd7e9ca0e71932d9cc76bca1731271875e1059bd4f9375315d78734a13f70cb939552cf50d10e7b54a62b53e37b377916031e8692deec212eaa9f28ba2f71dcd93669299cdd10cba5bb195f2d538ecf120d5b8ac2e4af71d89c968ec364c7c1730bde0f97)
(br 110
(pk 4 8 0x19fd6728355e26a7cdead)
(br 164
(pk 7 23 0x6619fb2167a45d28d3d9b3f4fa4731fdcd3de21feb73ec2e33d9b76c43ac3d554fb6d06716c51a7b56689f5999e815b6cd454f09ac1a8117dbd2d103f5bdc2ef5468ac3eab295b579ec4c4e39)
(br 169
(pk 4 13 0x4b5216835b6f5712393da2b8d7f72e27)
(br 123
(pk 5 22 0x1a4cc5f53ee313539c5b11974683b9692898792d7713e1dfbb6c679a4b06add362b29)
(br 159
(pk 8 26 0x3999a65a7b8792bccec017dcec1e261255f648a817999b948a2632e9b0abd9db0cb97d07384967b34fadc5261130d85ef5a52d6d9296cdb79f1d65da4ee71745e64ceffd5e13cf36f64d67799729f6629b712d269466d2f496b09d8b69692307fb239e80c12c23f612e9613bb6c23abee37a719c9a22b0bff46105185984c96a9b74bfac9b82eaa0f3086c6997cb4969b7b22f86c6a7c73af2dfd4f62031571bcc120b8d62957dcf51e6c091976b0cb9c9282aef799306ed9bdfd91dc3cf73b2be39a5a9b5385a6b29d7883197ef7b92b08363b7783ce26259579b8c94733ba9c2e61d24187ccdc69b28a5954356b719156ec6a87f3bcb46b267b2f535a9f5e129b37a0a23e65c3a33e5589f46df970f5ef3d39f4b573662f0d)
(pk 8 24 0x4dcb9cc2e03badd31dfea9c038bf3432ed10ee7acc98ceb32b03e27fb6e13056db942f5b1e851c171f55b62f7fd1c2d6f31a56e18d6e65dcadb80d0714e5e6c72a97440f697a8059d9c8efcb874a7f405b7c5fceede5a0ad6e7694399ebdd066b7b05432f6e1a72eab450e9fb4b5367753e32e8357a58733cc2f6e77978ecf60381d728cb94c52dc354f8a772f9ca2833dc71de6b57b4d54dbce2b6d92bdce217d2dd1295587af7b94a2b99ee3a5a0b5156ca7deca7cec368361))))))))
(br 123
(pk 5 16 0x4b5e59a32d0772e4b116a92d07569ebb9a9cd6e34d8ec4ce5c5cde0d)
(br 113
(pk 9 35 0xa7d6eb525bcb898e126d0fe63d7286ca59a8d0c7f2d0186def9ae30f98e73f22ddb85ab859a2a1f46cb4e5c5c52832b15fe5d9a969ebff21fc3d71797b2c5bad13ef2b8348731dd14192d7725b7e8246996698cb9bc5b7a2dcd92d8b6a3d7020f31fc95dec9659034f9ddde6f745ae5b1df1c0f2bf89a69b197cd2f031f972fa34a6e11cb4f86dd15b8acf35bde0f0b4a6a4657b1e0c65d052d6131ca7de55b15ae8d0696c7b996e5d84ae56d960da9334bc0f969024ee63c523ad15aa778d8cb079dd062d8b86b92a1ccac0a1a93630567729d71ef7dd9c72d4cb8f55af107cdd238b64de0e7708d022d65b5657dee622d65a32e32d4e83d02f13953ec24b4bc1b0be5bfe0cb41d86346172857f1cc7839b3dd12d8e584eeff55fb2f33f4aac26f19f78ad465d5aaf9dd7e8102b8dfe39b7106c25f15afdaa92d055aa04afe45abd0b473e5feb)
(br 146
(pk 8 32 0x77855e5b17eba2af0f81bf9d91b62698a696f65b1d4f87c7a27e018b3d7357df2b63de7ac7089e1bb9a6d4fb7b2a0f18609052904de564fe13c92be665c82bb8a3d1dc3c65dde1f7103b418a1f66bfcc26bee9b94cd66153e29cdf7bbe392db8c3e1afbcc3ee318cb07914ac6179438cb83c6b9b5b8e463ab2479a66ffbc50722a5312ca9760d38a0fa9fd98495eeff668e6f654ee8a1c025ebbc3d39b5c6be9ba224a97dfe8314f1fd22fbb62675bc2fb0bd953d53c9e60c9ecd3898977aa92b8d4e6f2b22db834a6f60f8bbeb)
(pk 9 32 0x17e2cb46bcd020f7d672b62bfa9f2f52ad196f24f0a935b83a4b5ac4466bb5175fd0f2d558ee35b731c569e0bd78b796f982f6580a2a17f441732e3d179b3c3abfacbfec6592df20a64f538bba2d8cb4f5f789e32f024c2f05f2d35a056596fdd374fe9b2af6b8543c1d16a6a5aadbfb278e4af5bb1caad4efec65a6cb8edc98cbb89df69ae6767886f34f3ec8d7367bab984318ab614dabce78f57b379ade79a43df9499a7320bd4ee8767536f31cccb2e6f5555962ffb256dbf91869d3cc658df53ae8b627a0f7118ebff5533cb947acdfde596ff40c36398e9bbeaa31fc9cded030d94df9cf7963dc8e55d77794cd34d973612aa0c8e5a0d5c5fda9f6694d734119763bd9079d8e51bc63a90f3453ff91ece6038f32d15d9618e1fcd3744f24af3a0db1779ac83fa6f34e04658cba6d0e5e2acb50eca83de67294c2f82ae178cb5b00b7e2fa09057e565965e5b0c3550494ecf3bb58a4685c95e2b727ab4de0f3d2b8559a610d))))))))
(br 167
(br 87
(br 145
(pk 9 25 0x14f8bdeb8da4d9e155b9e7dcae7fc3a5a4b6b4563d11c62e5d2c73e1df9a1d5e1b87eae1df9d2d56a0cf50a399fe9617868fd3b15261dae53ce5cee7a52ad418474de6d9a72e7aa7d2797851d603e41a2bf4483f500604e5e5a7d6a5ae133b289ef6599c3ae8c1254773c2eee88b3c02168fc9e1a719a7f784a372793973fef25a2bbd28a04a476674f077f5a46a739f14ce7dde0d43a4af08377251090ed65a6eb92cfc38cf0259c1baf8b3c2d53944bc1d8e40209596e5c937845e77b720e5279b96686c812651ad2e53c2b2fcecc5cbc9d99c3db922492b3e31a362379a6e4debd0a06d96512d947cbbfc6545a5304bd8b95336deb2ab2ce741ddc17b33db5ccfea339dd2c72f6e0114d1bbe3b53e00f94465bbd5ed5e793379bb96ea663f9dfaf26ce41373f587bf54dae5ee4b331da7ed)
(br 113
(pk 9 31 0x2f08ebe9ffb972c68d3cbeb71bad02e88a59c736b8e5af972e79e61507b446b95469b94bc5e43d6587f6e72e1394ed397f2d777d066999cfad5d659e56e1fe672f5e46a79f5872e5d9c39cbae565a0cae7107abc9e871b8a5b50e5b5f9d372b972b0a7d56ae11dc65db6b3388e65c8e7eb2e6cb2e56cfaebc74d98355fe5de90e2db95cb93d02bfd23eb16b69d6bf339470eb7693893d5e5bad20c027a3975d5ab2cb67f9632799d5a8341caed2a67ca94f94996595abe5a25a4db4ce1cdc9c54651f79f59cc839b94c27cb834fad6cb938d3e2b36ae49eb74b54b4abe9c00afd2d48e81a35aeb9fadfa7a70abe0d35f8dcb94da456ef2d94abc540111b06da7a1b0aa14733302f936a34f5ae58b4dc96c2b53ee504ee5b3cf3c6ef9e4dbface47d6ce8cb9968a7d0f658559c2678b34a295186978ad3d660fcee0f6653f239f67223af017e6dc19f9fafcc778bcfda6b892d95d006319d6b70780899798e59adc1a5cbb8f55d5f46707f7105ff5c3965a0959e57fa49e331e89ef095dca21eb5631cfaff9719bc94c57d9)
(br 177
(pk 8 21 0x985e76f65e20b293b89c3bf74dcae439728355cb5f9e82f73e1e3d798f4a7ca5b0fe2e525f5bc8f4bd2dad2cb5fa5a570c74ee5c7ae7e6e56b5d1aa772f6e1e4bdea9d6e969d9043bcd99b9cfde1667f89f2a5fa0d1aadf3053c25b59f518f6449832da360a9f5cfd653ef619a4b8d5cad51adc5707bc9c56e2b3da09a6966c83466760ee92cd0251745ea0f6d9cfabc512f3d9c5e8f327a341ae35fd6ecde7970ef2b9a2b735cb93d7e2b1d9edb6312a5e75970242c660bf73de67bc14df95f34f3b5ce7294dd784ef4d0e3529bf239c763959f5ffd68d06ee41af72e56cf57b33a4e33a70ed072b1cea7db38d3740db6d77b83567c13658a7f27a27ca973a6ed)
(pk 8 24 0x1467772575bc10ef970ab4b3a7157b69b54c3b2b429faf6bf15da42a2bf51739a5339664e5e6c7992d8353ecd364ae154dcf6f39ebd59d1d94db5a7eb1e766b9a155eb2dea395cfa6d32f33dfeb693f734f62b2cbad38a1ca61e335c907970dd5e2b5965b3d802ae2b9db6c1d95e90561d5f0ae46ce9331891ed29f677b29b069f5b321c24941e273dee406ae51a819cff38c4fd6a7d36f24c25be766cd571cb784fade717abda4f617878ac2b4a9b66c125b6592d6d4f36b4a1d7859553e4acd7b3cb82f9693d7e72fb5956683d3679a7df5c192d4d8345e9e157d4f9c4a6bc24f99a7))))
(br 143
(pk 7 28 0x2e5723ba353eff6613a99325ed2e54d83467d13880119976ab05d3d1b3a9b7fba2717e8c68472db81f5a07c194f0e4f28c13d1879fbcc4218d5b05b67593ccef369251f89de872dc95c2a31bdc61082af72b771bfc5ee57e93de6cdde9b8d208ed4fbdcc2529b697793d72ad747eb15c7e53a570f7d6b779b78ad2fbf19d965c94dc6db15acb07beb17)
(br 164
(pk 8 26 0x12acb111f920ecb49a58aacf6e880e2ddacf9c7cd3aff2d835365fab9f8f2bf0fe0d9a6c04ff7e8bd36840bc1b38b3eccb2efcb60d4d944f6f4a33cfb2e3406c2d52b3e530a835b6f77f92d3e990fc9508f56c5bedb3f2546a88cee2573ddc8ff30a10a484f6e556672c52255c48477e95dc6cd32bfd88534fa6d3c015f8df59f31976db2980e0905a0dd12902d9d011686f674637f90636696518040f156d96cf69b87111ec5d6007623f04bf41e5dbc4bc9906f98c0306343f712fd67c637a1fbf53c4bd229bf5a7bc1fb351ae4c4b2a17f919a79e9ed5e156d94cc2d26fcd12a0abe3333da5de25bc9e928a896ad67d7f4296339dc6cd6d9096ca61fb34630d96efd5feb)
(br 171
(pk 8 26 0xec9d4c425c8b8e5e313c49ca99daefff53d5727e4470a7197ca7d84f365995570477d63f0c6ae767d642e362413f07718ee0904a3791c94cce2ec95558edae5142cdafc74f973a7721accbf339caa3719f5a9854b95729f0d2d9797ef6092cce7c4e7e41b93d94c1e154a3ac92d733d3e7ecaef9457f25143817f5fadc67d77e3bb08e7b340a6730d962489f533d4364ecc942f9b3d855489ba1db0c7a42f1fb073ddd24a631b96629e31c85203ba292c2af7fb49fe2a53f9a51a1572ab7d62f02ab867e4f3771dd9ecb2e439b954474d9f2e7d77e255b2115ee9d3e51696680e5779855c613a35ca33e5c34b99b4b)
(pk 9 37 0x7d6bf82d9c06d2e883f5194c03e5d10abb99cf78720dc9c5b10d9e3182d3748ce2d2ef0ac07ea4f03ff2f366794dcb60b39dc65e670a94d1b2e75cf52ec1baf94dc6e509185f055ff2b97441619fb16641728029e17299c424332ff07fad2841ee7cb8c9c3b8fdf99c5ee88d23f2396e5d104ab97266b946f615b99cb6e8bcd6582824f9adcce5766615960913a8965ae4a7de679b77450e25759f5a493d999db1093e50e0b6b9c49e67596c2530fd5c49d21fa9ce2b927f790e2b3205febf592cd9ec66dc998682f3f39492b72c4ce5b4d9ec4f7e07ae4f7378bcd9e73edb3f29eace275b483c2a57f342e33ee242d52e329f92d9efcb867e7fc5ffd736770fd6633db6b3e6983c073b96caef33f78a110bd8cc4e24a9b3ceed2150b4fdb8d7e7b8d0b97fb366a6cffa2292e7ebd88fd86f80b972d8c6d2274690afcae7b4da78b966bc4fda43ff73cf7a9c2b9962d34f929c4fd805b651029ddb127d967927b38ab378e402e5d5e7ed8ba267610e357428fc2fb2fcabdfa7728f977f9d6d20094f985e4f8a7a229673d8e5370f063b)))))
(br 154
(br 125
(pk 4 7 0x2ba09294a6c2fb2c17c1660d)
(br 202
(pk 6 20 0x1fe4c8a451372adf7b95d6d006689d6aa4cbb28a9c7e0d0b5ae2fb1d992d9b3bad47fc55fdee2f928ac5e9bf233838e5f65e2cd6d)
(br 139
(pk 7 24 0x821a53795255c7f77d48bca6711589f4465120fa85efff6452aad35ec8ace227db63f0b8dc82f507a5aaf94c56ff7b2ca938c423c50d929b598a66cb7c364b50fe537965b72ab8372ddfc02bd2883be6cb)
(br 174
(pk 9 26 0x2a389d11e8c651278e8a9d82be234874544fc87707076cb0bc263a121dad96b0613027cb49da2ba274e0cd303f1d364b0255c095964c1ab51d19f5196edf1e45703bc54e2bc9af70ec3d8ed706a6caaa41db5151796d6592825ac04acb51b1d6ad21526531cddf578af148ab683b5ca29beec22f63057c56fbc8ace99380bc593a2763ad565bcf83566837f05cbc4fb7c0fa71d3b25a0c470363570b82451bfa6cb6524a27f384e1395c99042ab50b4bb14d44717733a4c0bbd0f03eade275862477bcec55cef9c26316b94847839166e27bcbd4a565958793b7af13c6cb2f13de69c946993c09f15aa8cb7ee3f87f22e3f9ad0060d4d91ba0ef57b83c95044dfe11c0f03e1fc12631eb1d2ceb53882f469531bbdd070ec98777f148796c5b4b17228ed566b2f35ca71539e58ddf41c76cc093aedf04e2977258b95b9477911c51a8b6eedb38bbe05c74bca61f959ded)
(pk 8 22 0x11de87a03fb889d3a3987ee237294e678e22d0f4cf744d304acb3447ed6397be69a30a769f134119eb7657450ebdb5076aaa35aab5e71cc26df17aee299ba6bf86e093678fd933cb5c4663d1a9d0ae080753ac712548b5af5025992c2eefa0c56a2358ec2e717badf53a9d29d3f04f9c12a5151af2ba26cf67511962266b2bbb8adc751a9d419445a22f9d11945ec9cc539d876d6a741db5c11580966a4f656c65c3761cf98c2da89dd5dea67949c5df4463d1974ddc20eeb70749ee5b2f0ecac6b133df2b9d8a292b9fb12542d04a5b9427034d611d6fd3e80377c4c7a5e2b898c7e582ac717acb6b928f599ce0d53af75be762b0b4743d5f)))))
(br 140
(pk 6 26 0x2d70251d6f94b69eaade6008781e7e40b33b718039af6439ad1cd2df2794b4c835ae3db2ce35b)
(br 158
(pk 9 26 0x5114eb8dfab7c2d74472a89d9785e6594e8e8a54ef5c72d58a2af02b8c711456ecf101034fc7b462cf095744afb6ccb2f3b16ddc3a72049eaad0f658fd867c82fd85a1d9962639a0eaa9b55a9f2f71f988a5e1b888cfd28b9f744bcbb1966b1cf8e81b6f854efcf144ff77570cced4888dc61adb7f86cee010eaa94c944d363db2cccab52e104e5739290eacb130dfa85e72df84c9b1cb141af5d3712010bdb6fc72ab85ecc676fc2aa43955a0acbd73bc232bce52b2cb8aef4637b9289ccd46a54a47e82263dcbdacafd34bb1e8a8ad6f9d8723be88093b96daf73b87334135b5cb3d778bb013455ed77760bc3f978e41a97676b7def7e2709f15385eaab05549ca3b2d051cefc8654c665a466b4b54e3f55007c89ca6f70e9285f7e0e8682341c0d7bd9639598cf8d045ba30cb9b99)
(br 155
(pk 6 20 0x117a755faa7fc834e514f88ed66554cb2e9c969b3d2c969ca6bc701f6597c32d890ef5c8ab61ca777f25a945bf2d394d9e027953f3215)
(br 114
(pk 8 20 0x523b137a43f8ea083c178770feca94c5bf05e762658800c632edfe4a17989bf0bc3e1cef38d8e4dc21d8777f565f902bfab5fe39834bc094f3bdbe1788e337bdb1b35b666dfb8ccd66968969bcc978e2bf5253e8a74d4b6eaca7d5cf53329f2f25a644edb709b69917d50bf6afe06fc64c9440f180556bf89ad8cec2f40aabd46af65377f95c2e371d8742e2f0d97b2db17c1e38ff8cb2ac18a06e178a4e45da41ddf4f8af9a17ccd7f9)
(br 190
(pk 5 14 0xbf55bc9dee596a0a9f13068cb7f8e56666fb2a302339)
(br 82
(pk 5 15 0x539a993b4ca0c5159fe962bfba0ea7c94ab1b9dfb633e3597a6c73)
(br 182
(pk 7 25 0x578cddcb5fcccd6fb968201072dc76fbf54f9785e5f25a2a525774496a08754fbf4727af34089698c39076dd1af0ad6ca5434b634a13e73a049c3d7bbf4bc7287a041a5711cec521bb85ea79ad)
(pk 9 32 0x195578b3d377f97813e7292999854a24a573b8575539c958ea73b6d3b875ca83358178e89ceefe79dee729adae4a274c92d06b66d711e8b655176915f7bfd9a9b257b99b1d323f18c9655da8335a0e9e822bc438e98e0a15968811d07f792ad8caeb7676e24d9e1ac2919fe07f1d2548e572ae540ed9f38878ae4b7bd8ed33b295728cf3695bf6367bbeac968cfb1cd9edb668234092a6efe0ec11cfc82aef19bbc1e728fcf466ee710ed3caf8115d6d5683075ae5a3985e1a4c2bceda215fbd497c2da1de65a39f50ee9f0cd48cc5eda52b7c3b710befc3b5b04cedb43ae521ce46745ec75be713b28277e65af553e2ff18b63925928999a9f4171b8440b35c5fea7d36bf0ea65c6ef3bd499625b15a50465a9f06bfeb4205b71cec87467aacf18c1282bc2a4abcf36874bc7e17b9556761ce76f73308c0f73e36979c9c21a4bde715e28c68392e1c3b4f3583b965e8ac71fb492976da273b0af92bcace1418f7258e8ad486b3b5b076e517bcb8a082f3b39cefaf389ac77afe77e4e54196c567093968a7d471cd21c2ff933993dcf39a71ad01)))))))))))))))),
(br 102
(br 146
(br 136
(br 159
(pk 8 21 0x43b9e93adde189d8cffc81af19a295ed1145d6265e5431d8fc4e9cefc08cdd4198302b797bc8ba62c06c588b674ef513219f86c761d55747f61a6ceb07a9c2d3bd4dea0fa194a9e2c1fc52b06c990e4700fd106419d2517e98a0c268b5b21bf6bc51135e58fbf0365a669f958eaa22f4c37b87d2836e2e2deadb9ba887a04ef83107162e14de575916cc3ff24a68bf48b7579b1dfee8dd219e82e41c3f95ea7cb14af3f29ca75dbd5444a170e96ede79447e6992f0c171b1355d24187fe7ba87b148b173f94e3f45b494cabf577653a522ddf1741bcc6cb2a538d1abc70fca374f548d4e532c94a2d0d9828c32a3d3bcbd4198b31c4c974a6e344d2d7148aeb145e8eb677365)
(br 158
(pk 8 22 0x64d2ab86532159aa956fd3ac1a537b999787ed2e234fbcaaefa30fdfa167e8cf15df74ef1a7a45b8314bbcfd741a66a3c71d4fdaaef34d461f63b485e3255a929887dc01ff58e69aaddd8687ece7f349a4bcde43190587c1a855d2ad1a50b82d337bdee7e859d4e226c2d4eadf37b1c7ed548dde17317fa1469a5f48c7d244a9d3abd0eb310f94d34df9c6be14daf5d8305e232bd9c177b9eb058240725da6acef4f349e7febdca2db3f1e99da49efd1fc54b00e4492e6980763f44ce1fba87ee27a3ab31f8df5bff2854e2699ebcb0fc00c75176c4bfaa38dcb4a7e8d916f1c859b33863d746e8eb06dd7892bd74a4510b6f65)
(br 182
(pk 0 0 0x0)
(br 166
(pk 9 27 0x3f3b9a6169767511e2d04f9a03224d6bf40902ce53a449ea032ecd30b43641a9e3c75bb89fc5e1f779f83d01b3b7320dd468f630e907020acf5fc3373779951e0f075ad4e7ed5e3f41b38ce8fabbca000c2eda71e5678fc97557630e99cbf83064c50365b484cbf551923d941dd20cc08e216854369b7b82fcc45e56e629ecb553d7b82e0c6f17a1451bc9e0f25c810fb6c3b162b04a2a6d2c090b59d7528968f0a8e0f3aa00c12313ad7faf20c163e4b9dc8f69c9a3aee63ab31a636ba3ffd13c7e65224f56f9dc41c1e3ddf06a749cb5bb57c9ef73d3a83d0feb7ceea719f7e1697620d363a7582ddda47188bd6f9fb53a8a5de92feacab2ae6ccab7c5ed2834b84c6c3f67114656f8bd65aebbe674199604453389d96854d8c40a4b9ad7f34bb9a6596771905a0066642446ab8f2fe36655df32291419f1f16a00d234b33b2a315d57cca6bdfcef420599d99567e79c7dcfe5)
(pk 8 29 0x4b3287ea78b3396c6675898bbdde6aa1ae4b8b7635506ba6155fd658eceaff7b8be95f8e2335767a775538baa10252581d361f7e94e2f483ecd658ac2e75bce292304b038992f16bf8fc5d557e427510aeca72baf024a21b09bba040fb4cee7ac6b157e0fe93cc2f4e53a7e53a12cbabde40bd42e65c70a7a54e4b9ad0229e75ee42afaaafe3f79b1dbc694a532d9648469c775b45c494c542835e5a9caacd5e6f31fe6c6240ff8cb7f158cb1e1f0dfa4fcd2919eb6d7940065231579d62b539dd9a6f1fc599a25e9fd3e53e5d3df73)))))
(br 171
(br 167
(pk 7 23 0x174ccb1759cfbf579463048ba5f9d12f34ea17c1f93cc39e4df3f50fd103e975f0c6ca7299a75855735582d0e87f4d99748bace184ef26975745eb209d69e27994d283a18cf43b6d37258bd360b5d41c592e41825759ceea36c4eafadd117)
(br 172
(pk 9 30 0xf2554ddd07424e2833ac0728c9d18cea6a396d57162b09be555564cbaff6f0681d8b3b798bb37b28afbf291d9119a6711355c9d798c4ced472bca58e5bf83e4b2c44ce2f3253bc88d2ed427f72c4b6f1d84fa6d1c8aca13eb52941a04e3ae5bfe5737474956f5518edfe43f24b3290f485dd15ccf31671271e511aadd5cceb79994ba0742358f97cd457941e775bed8bfc120bc7c24a3a77c1a2ce258a0573379740f65803ca83f52fed4b2d996a8496af8beffbcb9b1b1c0f077cacb5599d510bc0e01dbc6faf8def35437c1e09639ac0f5137b51cf943b41879bc076c5d12504f98c6337aa12581e664b76379884acf68e79939f2d96c7ff2e62ef36365144cd8eebf122835b9b8c3e6982f535928c5ff659953626cd01cb2c969b2113189bddf16bf8d3c719b73273bd764d90b3335c4ef174f)
(br 182
(pk 8 25 0xa75a4ca001f99a45c826a5e50a87ae9eecfa6e87f03ca39a71dea4504945c4a01bf4bb19e6b63b286965352ee1c3974caeb2a869e7f59a4bc4db4c3b1d371ab345e3bef0c487f53ebf325ccacc291a71409ef53a75a593775d3068ed0fe79b326e186dc489df5da831a5995bc69059a66767c621ddd709af67903735bb2e77945e43938e519e394a38242ea75ebde6b2cfbacdf165cddc77daa1)
(pk 9 30 0x26c395bd8e8327acb0fc519fe8eb6aafaa865670e13f996af3699e3d11d66f45ba2ff7b19fd67114537de2896cbc75cd0b83a1e094b1158737bfcb3ee7c6a0797b1c9e42cd745df73219d9fbe426aa318f5c5795cd04865ef321e6c1ab2c9b4518d943189dfa69902169b5964b80e874b14567c3cec6f301df72d3669ba20b7e8745c01d471cb2dbcd622948ed7f0f92e5e5343f854f59bc4b1a7368a7b3dc7bcd60d5965fc34464afac4e65b51bc48d16bf3843e53cebbc69a58262afe2714f345b26677fc8b12ff5f58b8d34596c073b4fd213c1d67567d2d7e597dec70583fe42f9b8a54c0938a50a9946b86273f4d6815cdf59ec5e03a2f3748b50fe99b03f9d5969ecd8d6ec6b34c974950c70feb7d8e675499d77da90a4e9b411d8d70c9b01debd2552cb4b45a08edd6178abae88318facd4efc582eca29458767c7ef1c4cd6328cb16d74967fcae832cf2c35d42a2313ee8938cf87144679eb1aadd85c632c50fe1d79b62a74944ce2e8976c735879081ecc2061e2f89000607f1ab))))
(br 185
(br 117
(pk 8 24 0x6f494e9eb6dbac25d22e33107c4238fc4e5342e37e29eb5d350df15013149f0269cb99165e5b9c8db1395e416de13a8c7eb2cd8bc8bba21faeceac70df0dfd2f127bd98f4e45b7aa8cf74feee613aacab7b26ee6a321c545391965997c4529c5aedf9e4d25ac3cd8df10e5f796da1467bf44f99e2b62c73cb788bd3e2378d6e6790bf0f4e5aa29ed8e28b7abe17751a27555b317e51d205f8bc81554cd8e751a8efda76d9bd49e2d25db9619468b265ab88f10b5376da28e92ea76bc68a5cd30fe468141a1473fe61adcd7f3309d3f91e61679d22a09d7938f32c8ab3a5b33cdb6747e5138ba8eb8e02c4958621f4aeca32ee9d1be3fb512e5ae9675467104bf5d61fa1c4fa2d89e2516719)
(br 112
(pk 8 25 0xd3172a3f74c1aa33ad3704d343139149ed8a0a9bbd4e4534dbd118274f37834f686535658c4d3660b0d317b3a04620b07dfa2705e97294613c541579dc162e3fd9cd34dacb3785a3fba0fd0c3f9b8a57904ee3a25eed0d36e329dbf32aea4581190649c3f6657832a6620b5a61b06c3204b324d820f4353c187e69867164e89c8309671366fbbceb430583ca6e88a1faf0b82ca48a6a2718bdd0ccd76cb26dbfc807791f8df3d9a6cb337b9e60b62ba772ed9a334f4326330c85476bf2099e7713e69a46863acd7d2191d61933c2e273cbb9a6e75fa41697adcc7779667ca4fc503fbcaf261dc3de47e27749e01c4e9c38748f617258a270c99bfecb032b14ae59140e0b7587)
(pk 9 33 0x1ff736d9286deaafaa8cfc59d46d89e27e718b8346645ba58835ae70bd50ab9a0dfef25d8645dba9d70e7f95ef33b7285dc3d2710ffeb411cbfa2d68e6cff04a0df5a6ce27b6942a792689d044c6796da2ab58944ee16b1c6f9128101dd178ad43f7b9e2cd8c5387418d62a0b470589f49a62318c876990ee5712430f01e24a863f1027bc5df98a26395ded8bc4e2ba763cc55ab4abe4aaa24ab1e6c3ada9f9ae9bf73c4f12fe8b390d362f3c9fb1c9b757454ee241e875dfd0b22aa1ddef3ebc633bb36d4982757e4122721fb88756a6435b32548754a718c98b6a677c39fabb2cbdd48d70f9289d5faf48e2254e290c9516090c94672f224abf72ee6c934ceab711919c83153efc2f28b78f37950d55fe75a9c94f203eada8e7134dde0bfc64d5a9d63b0bfddfece144acf872d42c87d1c0cc3ad4bb12c517957ce910e32bb8e2af3a330b10e168ddd78e9120c99e03b1d621635ef1312d467799289cbb3319ea7713e60c5a963a427a707aef9e4185a0b56a68e979a1d77f42f3cd9dbcab0cff2ec6c701d6aff17a0cfc18d9da5fa696fb98cef338bfdfa699ed4e129aa099f48ed3ecb)))
(br 178
(br 180
(pk 6 23 0xf17141133ac6353a8107903e4bb4b0353c19329389fa382e2743adf07a19d816f625b314509bd74baf1218f0bb6901fc412a73ac63253949e716712ccfeb29ca719fd)
(br 100
(pk 8 25 0xbf67697d642310ca15d138bf431831589a40e327100eceba6f7d76a4f175bd9401fc4e203c462f18b3a79eb5d2e88c6a7429a24f5d868aef6227bd6638c6de2ec244f18fe2de31a15a6042eef3f14e9eef6944832779ff90fc039456fda8581609745a4630ba14ee1f538bdde78dd27c78bb0c64b53c58d3161f038ec03dd3bc2df58aae799598d16949d18c131e0599574ef3f8587)
(br 90
(pk 8 28 0xe20ce3bd50a7705a0cb101ca23f7abdcbc26bb3c595fe88ed412af632dd2d4ec57daa133a2f6f1bf893f43c26ba2b7a9d6395e25e63b8975bd9c21e92ffac71196ebeb0593878a5c46696534fe9faeb07edf3d6409d63166825bd4e914c6a7138e50b8b31c17de1782f18c4d2ed4de65170c60cd3af287b193d693a7e0b7a94f0412459760cdfa9cee3189f4894caeb29d7e1e45ef1949916f11384f0ab54b12feb03c4ebf43ba77d50b90dface83c0b039dc38ca176d1438c8bd9d7b898c63cff14b1a284656f0b8164e67779de3c32a4715defad549682ff3789afc8476cd0eb1bf06f51880ec7550685d1e6f674f)
(br 80
(pk 8 33 0x670f7455e096c504f5874a20b2ebadecf79e3ad3d543461c3a0bfd19d399d728cd76d40393c16b57b3db157de7ba2aade4289362d7954ea743af3dd13ac66cb0e527b2888b0f670cfe2de33b94aa3f4f80c278cefdf15382e2c4d6aafaae69c483ef3f4bc0940f921c18cfd3fcec555179c41640f90bd4bfc2a78e6bbd8e7e87ad749e2ba763870bdbde5bd9e19fc5d153a83af0f08f17bf63cd7abfb1a82c8752ef11701a05de877e9766883d4eb1d75ca4f7938df8758df04bcf66a74ced26f778bc8b17bcbbefc65e8c78cc5c6601e1c5e6f5a874e523d024e01efc675f288cea91e2e33e8fd6439caa740740ccdfaf2e89d8072d4df750af3ceb18c16afbeb3da9c6f4f1e2ce3993ea9e7fe89f1e7117bbc83f25d72a1)
(pk 8 23 0x245ddabbd0fe0f2035ac38764e0eedfbf289bc1909d746fa1affc484638f33c1bf4ee27258edb11764bb522d9c67ba4185c073f2d4968b510a297de34f9a74f2de0dfb504a04ee0f7e9bc4ef272a9d0b016ce832b1f26f5d1d85cee2f28a199e3c1d64f160f555a97945d0c255f5fa8ba8383a256d4d2ce7b478b18b3c49ca74483a4489dca1ecca2748e7f13258ecd23aaa0ef79a8ebf8727fff22d4e3f41944d4737d3be78ce832887e321f82fc80e8f78a1af33a45229eb1a9957f9d37b34ef1710fd671348e63ff35ef67b894f3c4bb3f53c8b3dc3944ce73d980b039ca837f69ba05fe3ad163277411dc3c1a5aa15d2a83619167617d0c1a72962262e5ab384c2e820d212059d3c8b6748b3d8c8d597bb)))))
(br 192
(br 166
(pk 9 28 0x388c82dfe820f7aa1a9cf5aa9eceb3fc5cb2e28e7c96bb204bc4acaba3d60907e12ce5fc0902a8e7b34cbf0f1b0ef67712aa275960f43ec659632cd206ff4beecce9c4f62f7b3d7e75af289d17e217a5c0ffd2c4af23c090fbbc6cb3f658b99d8166afc45c463f6713cd166a3da66743e7adab96f56918c7e2658acb53a6992e1e1a9659329996187e3533995ff2383e0bd79947e7acf681712bfb761f874946a69afceb43ae99e279145ff2f988b058ba47223b3e11d5502bf19e04b387e8f7ebc6ea581a9a67b43a3c97689fa4b8f89996bd0a33c646981f09714791e4de2ba4b9391669671aa1c7eaa17436b956cb1386b9a650cf7726805e2c135ebf07bc49793423ebda47e0993618a7faf72bffc5d8b130b825e6cd1b0987c2a33c2d538c989e233934210dd0fa1c8a1f0902fbc18ff9f9499b232c995e66745e86ef7f64bc8e58b3)
(br 159
(pk 8 22 0x3f5d645bc5e64b6743c0faf596bf2bcbe578f83f0fec62ec5abcd1479764b596f3ff0effaff2dbcd7e6563b475792d386f83c98b999d8b33aca4b3b3d7e1f2ee289e903e69927623289983e1bf95a3c5917a22e57a2cce8585da38ee37cbb0df0b68f4e12d6ffcb9f1257a9d47e60bbac26f11fbb1a8dffd13cde21e3224765257b89cd30cb37b2d54b2c99e21eba78df833d13cc4d9c30fc5b20328f9f16aaa763ae65504c66052c316649a5dd9625f997516ee458d946f3d4e5da0747ef098b0f57d9542a4716e1aa84b8a268b3bbdca7de45dd2ea2de7d960791562698bb990d944b7794632ffe881e9451453292c4b7458d1a471722cca36344b1665192bbc4ceb0785dfe661b5a976ab4e0c994ccebf322cb9b35d2581fd1455ffe9740ba377e3a9)
(pk 9 31 0x65520d8b2c9352ce229a4ef51712ead7abe45ad956e666f98e2ceb2956fdaf1e54b2ecd3712ceacb12cad6c6f79345962fe796cab7357ccdf322fa6150aefc8b6535214f1de22f3a09d2826969909deec87eee34f34fed7679eefe24b2d7ea50a1639d7b12c2e7bf34f5d51c505fa23ac965e17976bf190bb66bd42aca9a6facf6aa9e04f79dde60b3eb8f09f472c45ee8b3149e7b2c313ceb0c8bd658166397bcc6ed46fac19655cd4ae9095f1666b443b86cb6f3049c53cd2962e21da85acc0bb362d7e0921e5389099573332ede7fd9d8e3dc4fe83c3fc7e2883c3f1645d78bc2f1d14f9e49db9c51cff9976ce8f3cebe0cb2863759c47987bfb344f38fe89659280540b39620b4b7bbeb22d0d9483c78e286fac1e33c5bdd16fc651b065ecb9e3b47d2389329ab1c1968acb45a0ae9099bcceb07fe84ad26520b492e2d9c2cc5525cf897ebcd0a7b7d6714ff1)))
(br 87
(pk 8 21 0xcd0489e7fd96699166258f78cf788121e01fa2cea74167143845b3a58ce4e0b4122e22d3de59def01cce81bfd04d358c51302e95dc713c4c61e45d38768b0e2c6185f36d1f487669528b46278624bd38e0d34b130be97b965f9e1b22cdba2f10799a1d75e7fa18cf16777a9cf3c9ca41aba87259a7cdcaf296e899de2163e62d4e33d565cfa625af2a9d1255c29e2ccf1ff06277afb53a6818b90e1a48cafaaf145438150aff0b99cd8f1af53b9433bbda4e282964ad1fccf27e83da44f5e670692cf3ff3f6d54ef3ecb19)
(br 94
(pk 9 24 0x26ce799d0e0f0daa1f4a58350cbae89a66727b291512ef9030a32938ec65660dc582ee6f489d17e565887a43192c4e7cb74de0b2cb871f0834ab6512cbcf54f09b13f95659dc4fa614049449ece56799f984e0b4392ccde7f58558150379cdf7995df4299ba6535e227596ff458c832dfe6cbf1b45acb5d43fe9ea660d52a2e91dbf4b17b83c1b277d7460f848b339944a4e33e3816bf8bdfddf8cbe636191f28f84ce9658b94ef0a39dce3e56af54593d4ee889626d2d622c595163b9618ca3a0682f5553d7658b125c513c2e7d70e4fa40b7c83dfe774593d4ee8959e25a2ccade0bec44b77a9cde9b3959c3b8b56a7cafac198b3b8bcb57178b2a07ad42db1d255b3a5064d8d3bc9bcb2d9ef28ce33f4502d89c6e8655254ee688ddc389ca2699d6ef05add8a38f5de545bd4cf461a60b151c1fe4e578e9745e6a35d43fed7813a54e28eff32b020661fc4e253f79452cced89dcde438cd9ecb0d8961abf8a3748a669b4f348cf33acb2789e2cba897d773)
(pk 7 26 0xaff2b544672beb138072fd2169de873b7f90fe679d185e1a778bae8ee03a13cd9b1c87178d84ebf559e7e59c877e85a17776c73334dad9621c2e31d2167f985ae24d163bfb7f999a5ca6707f9e778ce8ee62ff4a784f55bcfb2d0db15cc32a305dcabb1629ebd16b9bc9c46919fd57c364f65))))))))
(br 114
(br 136
(br 173
(pk 8 28 0x46b493d0748e8f0be1cfa458c9e622bb206b5ae6f053b188a0a2b2be5d931eb839bcc4254d31764ff37f9e6318b6bf9e2032f48efc37c36517632a82852f05f0fe53e9e9bc9ead0fa2c15377f866bc8a2f0b9bc9eaf167d507de705e53c3c33b9e9c27583c7dd2820a6f014642e9bbfd155c654a13e152c393ab1de5c57445a6e455f3d379c4ea8f33a713aabf5a772792caa32c7328685472f6c416aa05dd40191abb3a83cfaad3ac8d7a95dfee7c871657c462844ec5702835072556a2cfb37046cf8463de816ceb79ea9e279e4fddd08f3e2d155f4dc9432428125bc9c41df3638e4668f5723de9bf34254590d79dd5f554323576716394b085e77068fcf55e8a86204127a7ae28bc8a94ca260d47e9216683cdf73)
(br 95
(pk 8 23 0x211e646194b4b8dae2bd1ee2e782fea764def713742f3741765218c86abad748c32523bdb0435e5dad866f5fc341747d5be88bd4d682aaba39f42313ab6c1a438721d693cdf0a69413e83cab15edc51020cc8f6c4c266a48ddcf5eef5079e50ae8caded26c45c34ebde66bc2868174f47e68f5ae8ad5b162caf0e8c41a3bb658b7b83a84428edd21bd57f29a55dd4521d72d3cab632e88b6c56f54391c8b6f1db08d2698f3ae1d5a1053e15c6efc5668cade15c695a1f73104f5a51e174532899f5e50f0ce7b8c87b6759bc8f3566917d4428b7357)
(br 43
(br 225
(pk 8 31 0x2bc8356fa8179de7b1fceee1c756557dafb67763e17123edc51ccaf32fa8af6545526d90ff8abdb6689f193d414cc2b028cbb6ca9b65e9617fb8fa57c8c2e02d7dddafce9a17b9e7342b6685d3c99e7aeb34322f330ad2d2384fdc4f9378a57eb9b7fe3ef766f790b989565d873fd94344470c75ef37aef18fa47a78650e0d77219118b8cbe5020bf9c91bd05c88e35f0cb7516d11d6ff8a3f6813bf788ff2056d978ca17758d0e67d189c5de6f258445e6f0bb342d3b8230e0dd4dccd8a45f509f6574cf5189333537451f194145fe19940b7e36e19bf5c820df70bd9ab81d401c3adf389e85f16af4468342a3c4c966f12eb4cb73)
(br 251
(pk 9 33 0x23f1fc172b776cd4f1cce16542ef5afb5dc666fba460f2062915e8648acc8b82456113c4d9413af864f2ff84f2b4225995c6de0ad0c32e346a29bfbefc7b995fe9e6562b34320f43db09999092cf5b6826f5cc328aae2f5d0987fb68647a10c99a29942e6d90dd38dcf3cf5c1dab089ab2ae477d36d2e478df0c84dbff2ad2e1f5fab9b613a6f693d468fdc68f0bc58818d61f20d0736ddd57d237a80f2f4b94a2824bb02452b219a974170615be85e3277b28ca3f0b82a3c2b828bd98d161871763f178fa1f3fe2b8ce20b09d46bce88da57e420dba17c8cf326218f228c862cc811be182c810d5fb5d9447a235fbf65d874e471178ad2e28a6e2e29d25f6d1a91c46ed9be0f0b9c51e40bcc99eb482dd33d4e6b63247d75fd58271e8a0537ae9086504261a6dff99ab910adb68505a099448dd6a5ee662be8aea57c8e19c6271657dcc0526e2e3125e93bc6adb45572bc56c26ddd109c22bff21d2395dfe650dad)
(br 238
(pk 8 23 0x6da1cbb2362c1277338771e053ab8cef4390824ee1747978ebe48d4f0cb7f419fb2980cefd691a1a34d570a42b6ffc5d1191cd33af9e77881653be0d75fb207bc88c60b04f9e77d16d31f43c65438685632b9f8d36c0a02f7ba8d11cc4b0d617d0f75944fdbbb5be8b0baac12689dc4edd8475c91cbc7dcd11b6ecfad7f214618c96ed0d79e7b782f40c39b60543fbd4863dfc279c0a83bfdde42661744628fabd7b92c33bd5d8ceee438490496174f02d02de2ec4f8bcd123edb5d9a69f9f321c672f1ebef3beb4df73)
(pk 9 34 0x5cf6cb998c385c960d131cc871f696b902d3379942b20eefae68d1aafef3050ff6da504c3b60f3b82d067a9ba0ef579ba61769ba3319669c61a15a59090c9851573d0782d9ad23b45a9dae1979cee4baf2476957dd3132bb28db87458341ef39163b8ff70355f2b8a3b5c0dbfb347c2613f70b973afbd4615ce2877a4ca570fa786af548d5f1c70c155eef0c89a083496ba428a61399d315b79c68a9b8a3b5d5f410f9ae737a90c34e30fab8db8d22fcfbe1cddfab0edb6421925d1661416bd788a0aaf5d08e26172b222b8775ecaaacde2f71bdc96422b1c7e7aac9e1f7ac55d4166dfb51c77c16b99cf0f82b34c213a4b6d9dc3a15dfa91d405af079dceb691d9564c318b19f187caf2b0fe295e1643f7259238575f74ab458e684ab27e3b34e2fa06a1b8dea4f3d4862b378885ed8759a764e3fe77c2fd7203e3207ccdbaf1ccba2f57114bc642f3790b333548de40e6a3cec85ffc676947aacae40beb5c91cbc326bc53354b8fbcab61389af161df285))))
(br 186
(pk 7 25 0x31692e6810edccfd9a64b83cbc05d25cd861c1d51fcfd9947e4b90f4b440d77c4fa67521cecd2313b2bfd68ea34badbee24d1001a795238ec1aab6bf9e36d070ead21c8efa5cccdbc439893c4f91efcab1f1850c872787fcf39957fca4b9867e93449717bfc8941bbb34e34ad66f9)
(br 225
(pk 9 33 0x4f1c25e870ebcf429e798aeba6452142bdc3a376689d49e31afa3cbf264b0145c5286ca2df8155f93cba68a0e9127984cccbe70c4eb5a2146323ff82eee1887d3caba7577652fa38fcb072d07ae7500f7f571dfab7767d5fc2e9340af2ca5c6ff2593d16762b88b7875b39162c9626f39bca50a8f32ab6e6a7860928a0ce2d89acc266ad3ac1eef379093c87698228457f9e0afa215d7a3d4b1eb1ead2892ccc5c873cf7d0b0c8673e92f5661f2178c4fa4b45987dc0521771f45d9327b8f3433a7a2c451eaf908e7fc9d62f3c8c9e7363413af0589f5fd95410cbd5233acde77eaa2ccd564b5d21b0835feca17909a23b42bfceacd3e923f943c5219947310dfcd7ab4dc8bea217a97955e90ee92dee57dae1a82771ea1bc643cd2fe0d5537b2a224f47994abebfe5fc6fef66ae27a180ad13d1d6c2428f57c8faf1d75acd37dccacf)
(pk 8 25 0xd22091783c2e7a57836a823829566579eff4de3c871909b33fd2c49a0b3ca55a790eee6bfb90c9e56babfc1e222f8d10d2393dea3bdcee856ba46ff8d017bb8a48e8d56a10e78960a83ef53ae24d1014039d5fb6734ccebac67b8c67ae0f7fbe89f9a27b788448dcf8bd6f9a68baf1bb344ea6f7fb5cb30bbb3e923c9a61e53396aae3f202994cc32aa0bf782e7602c117f058517bfc865d868163b3ac2d71dd3583c6b0bc5c87761c4fcd065de9640a3c16de07e3fcf980b2f3ad6f89a04d142a3d9aaf9bcca32f7ab51b73))))))
(br 116
(br 139
(pk 8 30 0xf278a9217b95fb53dadc139fc35d03f744d5c2f2baec78d31bd9c742143afa9cf66b2ba08c9a5065229f13f6d4af00c212b4f0ba6f86abf2f60d56a750fe8237cf4ec99cf65101dc4b1df2bdd4eb54781f77dd289adeea713ba9a613919d6d20f2125be85f030bcab7d3b07f0d1a224d40740b3a169a65aa8a0198e32434a7a81f7567c7c3ff12e8adc67d2bb38d6de74d3cf51a8fa3ef42787c4740cbb3786b0c5e7af51d5eae31cd2c105fa6a90aca52cf274c4fb9f77c5f3f5ea04def3cfab52d4c4a60c339f50233c32fd7b92abfe5231d926c11592d8e699bdddb8c62f3c6f4f295a8ec5)
(br 111
(pk 7 22 0xefe9bbe55224b3bcbe11052abd9c64f95eae17ce67a7d2bd0cf67a1dece7bdfaa9b8f4bc2b399f4aa44fb2a832772ed5f437b7b91bc6654e62b68f062822b732a732ff386ff119e1bceb5479e7227d5ba6e57ba56c1c7a479799c3d3997c164379cfa91a3c6f94d2227fd408dd77c5613af15bbfb86f2ad21889dea90ebe47f9cfb7f2bd06064a55593c93)
(br 62
(pk 9 31 0x7cafa59497a6e8389c1d9df5f3f4d5df5b18777f266f41862bcee6b294107931ab84d31a294311358c95e87f53bb7b056ad41bce83bd6196e4c47f796528067d92cde7bf7088a6c348ec717dae593edc6bfa0bdddf7d3cf3890423f89f7b388d47d77633ed5bbc82d6413557c73df609ebfd4654afbe6f0f61e6213a039af2b3f2be6a3b79cde17c1b706325c4f8d4ac2b751a92e2f29a7af3b2572aafa6cbbe65423df6b9e90efa3ad6b47821a93e410e7ba9cfd56b562091fceaf3cb5fd68eef38b59bcad05cb7d7537889223bb70acb7ebcc4af657fb861ccc7b70f08755a2dcf68061e1ab827d9afe59d66f1d7bcecbd5fdfb82fafa08d5ebc6179e904afec64b912beb4679c59d1a93c388bc977ae54f635279c75a3ad5959ac39bec71dbe7098e6a7b13fdf3bbd708f7c686a3a8f8be9674c73d6e0f2f33874fb1a9c2831472be717f635339bd5feaef3e92d4c53bb2df1a84ebbbaf887d38273d7f2c92c4d945787cdef725c541718c6060e6ad137a878497411cbbb01d066f0bebdee418b0dde74c7c62819d957)
(pk 8 31 0x862613a315fd1ae379e4b2902464d7653785f033ebd469e98311908919116c51ae373dde34c3eb4e997cafbf95bfd974bcb11cf4b905afddb1c2feab6b3d8fef717eb5fd8bb5a6a70f4ccf2bc32ec83d71a633d5c5ded2a7059dcb1a6ab48d4e0b0f439d91be25c9cca4a7301587a1eb8e58e2f1146c50b12b2bea9a8e80c942c61f9ed1c64ca089455a3f31b1c80e1caf7d38fc9974d38ce7ff6797656aea39e13a33d4ea355eb76ad5212e44980e66b0c5f3b2777aa083cde9b8be29c2839282d5f3289dee26bff9c86b36e18d1ac70633146b1cac75824f7a92e9343e3b97888fa7733c77ba57c98dfe722b2965ec43bce6217ca41e38d622b05a0371ddb73dfbc87ecf3f6b5132940dd49763bfb35dc631f3dcf3b22f408459c86f487df358740734cec27c512f57))))
(br 111
(br 143
(pk 6 22 0x137451bef3419d51af344667e46fc338b625122910e984767979bf4ee1e79be846dc79e46a96f8e0be29f5fe37ca2aab73099849e5e86fa787e8f6f)
(br 157
(pk 8 31 0xf957503758fed34679a266af8acfb5978a6f1fa9c8b54f5adc7a3f07a0d4e8d362aaa7468c6a8e5bf9a4ea5ca7554a3d79eabb5097547ad204ea268b255971da9ff47d9e9057629bc7e5d71446255e5f55b903fa08ecc71af81eb3e689d68631a047e6f22d2e625ec53b6e250036d8744bfed5f11bc0f18dfabbb1168cc2c53db9be451da47159b10e9a27ac56fd408efcc861659fb702c5a711fbe8fa3a9f7f4e2db0c8acdea78f0a749f7abd63fab56e6245623fa46af898f5f6aa7ad1e3fef0f715c6ff74d546f899282d5c151c7467bf51e7ae08f6ebbc2d05a9d6e3f1be262b2f)
(br 164
(pk 8 20 0xf316819f42b31e9a34f4fa677f95f1649a3a4b87f0cf3f1c8d612e8fd4e9a64b3fdf46f8e554c36e34c7dd5bcf3a9e637be28fb3dadd569b857de37cff7d2ad2cffba6251e81c8e42bbcf5e49714ef7ff663fbfc3c85819deba9bfa98481ba71655ab2ad165f0c64674d1a6fb31fa28dbe88d55d68612aef57d6f7307e4b7e9f4c4f2e325ffd5c74d062bd9f9f6ff48d032cbed90c9f06879b757984ce7e0b5e5aa57ab816963ec9e71c951d7bcb72dcfb0f3d64f698c704ebeedf176d3446eb02c7bf74363fe8c96e57d99e93)
(pk 9 31 0x15c6397cae0262bcda3adf1dbcfb77534cde0d138cfcbe4f3bba812cec7058cf026f46f90af192b82d02ff3ad6e547309a68df23b63bd5e576b7633d67c9ecd2c57379ec701d026134d1ad89dc16f13f3785bfa0fd06671897cb281a2bfd0abaef2b8f32ff18ecde69986d43c99baa2d65d064abadb3ba47066bc16575ab1d731d984befb19c0a8fe63f4192fc55e5f6c41641b78c653feb1cee2c6dde7a3440cbeaeea1e0f7e5d4ee9ba198476f12bc79facd5aa0cb731e1ad467a4740a0cb7f32ba3cd33397c9efa178e691824faef68a9d3d67963bbe9cfd813e79e7c4b7af6c4317718f6f6a0b01d0283107dfe62dddc3cf31c8e832b57d87919093edb1079dde2ae1fc6812c72a3b399d2bc79d34f753093e2197c8a10cbec70f3ad73f1674ddde77da915f4baf555308cecd1be49678c033d4a2c77e9d63b12df44b824fcd0bace5f6f362fd46beccd31fc8e661468e4c7207bd7307b39027d4f1eb9df13bdf64f8239ddfec77e944f65e2ec5e7adfa4f57a19f6611d92e3c73e8b7796495b6b995d556aaf3c97937a5bad48d7a97))))
(br 106
(br 160
(pk 7 20 0xbee38b7525c452bef9160aa92ccc25e7c2e30254897ee9a65df22271c337525ff8b179ef10cff58bcb75578dd9e62c1680c67bcc0734df4c7163ff47f1d44c7c3ac341db64aaa91d16a5a6eabeaf09829f42d07afe9b9487db682f71399bfcc3e70c4e78975abbcbb223f13a8fe4b59)
(br 180
(pk 8 24 0xef2c9d357933e52f0bc9627b62d747b2e7890dec7fbb8c0f26e9aa87ca547f2c93d65f4d3e557c0c7aecbfc81888993cd77aff1887def163ead49f9a68eaa2676416db5784e2dac4317a2c9ee98c4d66f1138de87dfe3e113f34cd547477d1681eda5075c4af01e4502aa59479a6a737ed89499ada385ecd2e35c59228b7fed81693aaa6336f4d3d67db496afa6d88958a2b54b844eb1e312974ee8fb07824166b6685ccc699f702256755f21143b62397f9bc9e8105bdc7b1e22be83c249496713ecd35dfd)
(pk 9 42 0x3e99c6ae7949579ad1dd8c9701e671af07f0eede786674d977b25411ebb1fee9f63aa589a01abe4fdb1a85eacec8bbb7a690ff487d312abefe012f3149e4bdb35d2ee9bb19a6c736cfaec6d2b52683959ae4b338d5a38bb0c56e9c8f1e436643f729ef89439f5e1cfaf77715ee2f7f7b7031026b95b1cfb25db25ad4cdeec2116eb9f548184c8a45ef8d4fbb66b979a6113aa9af03af13630745e274d7d1ca56a130be26664b68f562b0fc8e2513e9c4d0f386fa2e1eb8987c6a7ecce07913bbf151ff6ca5a3ba6cd33dc664a9dd959b609d1b7df64aabfddc313e824d071395e9677db6a48f43fb87d54aaafc0c27d3718281e4383c0f36c8a24d336de8135f03c7cefe680bd3af10ead2e25ccf3c71daebfaab8fcf10e170460f9add4141d5456410557c0526607f40ceefbe4b02d00c56a766a46afbcaa92f6c1cb615909343cdb1fa1e4cdb8b564593b8d54cc885a092780f45af0b7bc4f6f48e2f5ab1c0e2798eaa272c4070792c6aaf2792e5526eedde047864ba6c92c1e357e117c23aebf84e9c503053b24abaf2590575ecd73c4b1661312dfff)))
(br 101
(br 109
(pk 7 17 0x3dbddb9761fda8e98e76f562476ee7cb707bacb78538e2c02e3aabcc68b39f6832b97c75b1c7465462f3babbb2bbd22cf7e422834b90607b39ade7553d675e405b52f5cdd38387d5f7b9dd0c6fbb1a9c678ac91fcbbc2d5ce3c79d34eed89ec56fd3d3cc7ba64f45ae6b7cd)
(pk 9 30 0x1efc8fd1a9a6c777f95abea9c3df90eb4e91be712c4bb5e519e1d47847ccfd6b3a91ecea70487e2bc7f9089ed7cf22f0c25c14cef38e553ba1473b51dc3b9a5e0490c8bbd5ac732b49f6dcb3e6766bf4faad115b87965033a60f3b217cbc4397e9a6df90bc46dcf286f55fcd3339ace9a7e6844d2f429129350723b3960173491cbc0fb734d5abbfa668be4f11439955547f3385c73d62b7cfa41c4aa0679ca9a6ad77d134fdd796ec7b633cb42abc73f3cab79da903016bc69e6aeba6f2ccd798539ec71d522191218ebceb53bb1d6e8186812b74092e7a7d9951e6b46ab49f731e6fd4797648de9174da457bd6517824028bd2f0e3d1721c7ebd409173c22117a1a0bd68ad4bc6907b98db7a9e25d4e80ef33ea0eec6397b9dc1275b72181ba5d35b9d5023f0acbd73e30e48618bded99c51cdb13a40f19b65e6dbb9e71e3985ce38d69f20745cfa81a3c89cd8b))
(br 104
(pk 6 26 0xb9870f9c51d5cea6258e053da04bd073a65d2faa08e3ead7a8ac129192a2c35a5654644e13d7c4a2f0cca4b)
(br 91
(br 171
(pk 8 26 0xe603ace0aba352f77ad4221185e2e3a85fe7346dbaa91c61d7977cb1675aaeb1fa63ac299a0b9d45e3d59fbe858a4bd78f39a941cff6d88df4467ac164a5cc8acdbace4b8f6cc2ec7796f2ad84aa35984de7ad6a75184c625bb1471d1c2fa47d591e683155afd3eaac3e1746b4c5a89984757a0e7b2c8c6754d91a9eb4129254595e7574dfb9a5d4b866db2f29416689d02985ea30d7e3cb3e25ddeb28a6de3b4d79e051854916d5e6246c20557c28e67531c5c25d2058b1d5995d9417331cd8e6542964def28f1bf349c57457987df2db5ae6b1c8f8d74c4e65ff)
(br 176
(pk 8 28 0x89a36edb0caa8df63ad5e629a416db1be6968a3c9cabf71a6aab491776576db28d7117be812fafe4a44b277c64ab93a11857bb08a3063447469b773e412c8f9a7ce234c3561f56bcb1dac8a1f2dd8fd309179ab5b8d662f3b447185af063b70fe46f39acc25757878ca38edcc314518b2bda5a257823aaf3c3e592ba3ee9e745d38652b928fd55745fb3ee241195af3b0b6dee1f35811939a28f53966e630bc4f58fd5a1d049cf8a743e2c166b41a3c6f9174eccf222b76f2ead7fc6b1a6f11be4423a43fc753ad417f6c230e91615fe6679d5f8f058643d9cdfeba3e7766a419ade7f72f)
(pk 9 27 0x93432d239b1dee0bf355cb266ebdf15233371965a5fe8b7d46907e63da9de6857f82de2d2270c71edcba571adee230b3b68b5fc737fbf5118f65f106757b63965de275d3315c9fcd0d78e7946697ca387fc1cde98fa7fdb95c128f1f0fa5de6ae89f1a995b70715cef7d6dbc6dd9061761cd5db60f7782d06fad72d8ea742a032df8dd5d346addb9e1ecd75eb76e30cd6b4be6c7812358491d6edb1d3b7697b338cf5e6daddf474edf8cd273dae09d91a04ce758b2b8e1ffad2288b5aa75d7e81e18af73142994fa6f31fc5eb6e662f26eae77d8435597fd51af14ef776afa1d1a39378bedd0239e66f51ce3cd2bac26d985291e4fe715e2f39f063f6930aad6e88d65c5f22f9cfa39a91627fbbf34aa32ef832ca07fca8b7999a194a33979bc6b569d5ee6539e1f33f1177fa61691d)))
(br 94
(pk 4 10 0x1f6e8bd6ec756986ddaabbe8b)
(br 62
(pk 5 17 0x1e733aff4ce9f762f89f20e689d167d9066ca0e18fa9df459a9076c3e22c8eeece64b)
(br 181
(pk 7 22 0x45aeb345ee98e6fd0bb4999f4192b4ef147d117af04dfb62f2c13ecde838ac744e6da5937ff0ebb63f2f1f5990482eb9a40d84820c9df6c4e664b8cec2126ac76d8efb56a233eb591ae79b6f33ecd31af43534c3e8266ad5716283c06d73082f6c2bed8bd8e7541dec71c071a45ce95bde4b3e89ccc2fcd389cf44706452541b3a8389dded3e7f21a91)
(pk 9 35 0x331df9a59fbbe67117863c5db338d0ce3d9ae78945e3d7362ab8334fcde991627b9aa9140b6bed9848a322b0ab4bb6ff3ec597554565932db83a2bf706bb64a7fe69bc2e2f3ffdcaf7fb2bd336e6e7f84677f5d7f0be1419591859ad217384deeede6bf9655f74af2b7b1afb646b0add5e962df345e4b556ba2cde856615adc612ef4c5677e4747b6cdef357bd914a38cea9747c74ee8be063996eb3a69762a2ccd9b6e688e612adb3bbce1cc3fa75f47d91c19698fb2692e75a04fb33874d6833d22ccd79e299cf4bb23a6fa48beecd31e19e6ff9bc8a8b6977bfcd20cc1824198ff94e98f92e66b75579fcc7b1a864cd8e4b158beaa1d3a99b025fc6669c6699bc5ecabbe299ab4e9b9e28ed35e738c6554f608cb122d7abf9129655619f91d6dc56669392de795c853c97a0b6c75b76c5ddb3aef45c519af71cdb4b9b773e338d17fcc22323)))))))))))
(br 106
(br 112
(br 136
(pk 8 27 0x3cc0efa3f69b340e9fcf31729837ee424ba78071f7cefe77fb191679402c521133112dee167ec1d66b5c84d733f5e36e2ad8cd4ffd1d50dde2f07a9d33a8de8e4d700e96266d859b6957f14f351e17fb90b94157edd01e162b1f8bc2e52d28691a9c6a36e2c112a987e4c5b1f7cc63eefd47c38dbef887eed1e3565497d751b346ba2a8c1e33cf4164bdb5d1b36c7484b75643a2a185c96e37bbcdfa42a30d93d9a8f00302cfdb79e65473e5d73e535298bcd77a0b14eed92f740b25d2132b3dfa8f0ad091)
(br 145
(pk 8 32 0x1e83cd6ee88cf58df435585a097e89c260a0bf27e83f49e52ef3cde015acfdb945b9dca600c075f08a3a6c824ce69bbcde7b467bb5cfc2edbeba89ae28b5c39b63bdba6ce8e1cf1f178fd0e6b799fcb7379ee685eb75b1eeb70d9ddfee3f20f3f6fa12e7a6933e82bfa9a2cf7b9b714b63f66a78a6ba6d8967c2c4d9b1e159e70dfeaf29948471886c274aca87c1f2668e517ee93470509e285a45ef1776ce5799eb35bf42cdb13bd1cf138f0167f2d91)
(br 181
(pk 9 32 0x3d6b59f1385a772cecb4d0f99d23874fe2b690286bfaf72dc6338a9d3a69fd95779a6fd1aa8dacba877a439c96fa4a714a47edf63d43978b7d24c68e0d9cf9b7b341ceda1b8c16d2f322a1c629fda4ee5a51ac990ea456fd20feb7728fc35f12fa35c0a4bb58b133a7f25cd31887c75c60ff982c27a5fa0fdb8fcfbe4d34567d5b8f7f56c3f0fae96f365fe32b143ed2fdbbcbfc397f0f9fb2632562b48fdf44ae33f73f9a56ea439f3f9fb288a2db052714ad910fd1f40d16dc5e147ce1c09673783afa729a4fbf13f56d9a3f4b19a7dba7ec726f17ba64a78e8e3f7bbca107c6e59e888543e351d9f953cd9c87f35d9e7f19dae29c268ffc9e2b71f956ce51fd51cdef30316e2b0edd3f6091fbcf358144e0396efc2701de69c3eca20a8f0b3b6ecd3d21339e5fb2d8bdd377195172ca8e93a42b7c5f7bbfedd794eb6c4126b0da9cf445e60e8f99df4513b96efaf3c2cd253ace227d870165880ea7213e826dcbbe6cd2d8f77df9e87fd75)
(pk 9 26 0x267d43bf5f43a875fca6ef1352a3718a75c754a158f8ea51ed979aef17a0fe8e1d7482d4e9a3ed8e6e8a697f74f5ee3a9306cc5d8de7c787cbb65e276b015c62f7ead8b625db0fa46533f499138cb653253d3bf6c3e2314fd09e2816fa09438d722971c8db225e48cb11cb4d3edca014889c79950c47c1bef7a7b87c62b71ca9c4ee3455be2411817fa28750355b5c360507edd7f788e4546f1ef79627d15a2a9da3b4cf36b84abbb6ff7eb49bd9a59e050be28eca815fe531a87c9cf2efccd3179e08e27779f6a713e65499bd9a3ab3ad791db96c2cf09dffbbc491a13bcdea379e2769718c57ecd0f8d273f5d365de6f7fb36dcb62cff98c56effd1e281b24d483fca898a69365951514708e5bdf97eecf4508e8e5bb7909df9b74274e08df9886bb9ef26f5ba8eebdda390b354f04f2d381c307c24f1cb0e4099f1a8fe2268f779ae1d34c4c9fd232b21bebbef29274ffbca8178910ea1272ac41d3eb493d1e229422847579bbc444c87472bcd7383f9477fabca76d0ca6d226271897f13829a3a12dbd0123a813889a9cb1f2088bc8315746cd7af1882ab61fe8e276b67))))
(br 126
(br 123
(pk 8 25 0x66314036392dee2615ba87c6d0357de4a6ff0450e81b33a81fa448eb2a6259f8447e81931d41b6b79fdc14e24b2eed239cf18b5ca5d91e2ce3c1538928913897d37837eeb61318b2ad1cdeba9b26673c2ad7860fb4cff2c83e59430a8ff2543f1b05bee5b35eac59f22e247e6877f9a6819655f29bca196e6c7578a3c0f5b4da514dee1fdd26e17289e9ad0c75ba1e51bac3e3e8fb3f9121e54caa1a9d372e8babe1f7b9a90311260ea58463f6cd2278ead4ea7987abef26b3c9303cfccc9b8fcd)
(br 113
(pk 8 26 0xfbde6f1cb486cea3ba094d4e2f379caa36d9d43c534a75a41dc70f33b65db65183fbca36fb71e8be3681965fe0fd53d298ea6a262993cf5545473d48a6a5d205ed8f4fd07db9ddf44f3d57e3ca2e02ff651a110e4fab610163d17279bf49f46fe25d169a5561288ac2f0f130df46a56c18f9aad5e819bc36d721d48b41687c7b46527530b31983cfcd203f67f4878bc2d712613d37f882e2f14d39dcc27994b379ea36b85b1e1fbbc0527e95787a163f63be89ede693e9841baa553f35ff51e52133b513eac150fc9)
(br 92
(pk 6 27 0x10b353705ae92b470aa06557a7d079caf1054c2455f10f92ef99a3c7b485d0e1f6b949ac6a53)
(pk 9 33 0x2ee8c4ba5274e7ccde72c4b3650c569fcfd8475cf94fcd8b48e8b717db2ae485db245445561cdb158fd92d711c6bf24315fe823c7a9dde1b79d56496c1e3241e5ddd57c9efaf2fd2be463f724fa5655ca9e6ea5d82325f71c44cdc6f4a77f34534eab77ebc4fa220f3f28e6c871e3ea3f47420d391c0be4b62172bfc9e7d10b4abe15229b83fce2535e06b74d8ac87db3517954ea310d80ea3799e6fa3e8ea3c2ed743b48d4d7ee5247a987c4c310a6d5638e5233bdbba2e980a2a112b0dbdca67b8f875b73bbcffc752be466cd3473c1659ef73bbbfae0d9d549e7bbe9b0de495436af93d36f73bbb965bbcd92c751aac67dd32939eefbdd37764c7436b8fcf2b70b1bef78f283f6b113ccdc5a0b472efbfde789847ccdeb52c5367e8a6c301e16863529a349d3d67726fee13ffb7278e8161f7a07ca63f4dc6fa19e67ec7ee8ff829cf0e58cf96b92f252227fbd7d03659e648790c56afa6e0f229b77cf5084daeff3593ca59272859f6a7a0fcd0535dd967d5611fa3faa771be75a01a46af944b104a058ef287f11cf0284ffcea58a3ca6129a19ec7b3))))
(br 133
(pk 9 38 0x1e8a8186c1487ae1e10b4fa03d59d6f3dc4bbdfd9a6c91a90ed47240d453f99cf3d282c1b324ce568442deba1d78cf5988ba44deee535cd7ca89ff13ce201bd25cfdb8da69d4e5baca96db64a52271e217bcd8cfcc7d79cb631874f514df4603dacee812894a4ea00c67d65cea7aafbdd6a86210dbe90e3de6ff3351e681b5b0afc953af1394ceb63e1d25daebf94c6a8a64d7d0ea9924d90fa7f3f6aa1c0f558a29a3c20f91fcf3ffb35c5c7acc145528bd5b324af1f1aa2a06bf2dbfebe05a3c6f92ed76901d74c973d150e3f77137337557fc46907b1c7e81bc8b66a6607f881efa870527c0f4a3cf24e525d8ea32dbbe0f3ddb36cf55f692607b4e69fe0b8db24efdb07de9bcd217875d01d9a6653a4bd19b6958e3a35dd555a5465ae4cd8bca934b1638fc1493407158fde628ef958fb60de4903bf1d7be6df19b6947b360eff875c75b13671d50a58f3df929486b1fb8c155f789296e28a498a4d536f36d91)
(br 105
(br 123
(pk 8 27 0xe21a72bae458e5f928a8a373c6c73ddc4f897f31ddd44dfe1a61fe60b3b9ea5cd68108a88446c1558b2a26ce71c81a1dfee505c2aa681e1187168f564176f05ed76c68ec75bc0fc43cf8e1f88b9e1b51db899ac22f5fef308e8efa056dd3779a18fb7a4b9acde811333f91286cb2a473c7759660b24619d91586d366f0fa45a74721b95a69a6673334bcfe49fd489c781d2ec9773c93a45ff147ad22b5973586c09ace8cf3793642a2b71a1c51ee380a87c3b1d0f4d3a90fe713055fe7f99efa69a2e089bc362a1631cf5cf2254ad91e3db51ae6d7e3a8dba6729996a8f27cd2f21e3ea3cfc1db713cd)
(br 113
(pk 8 27 0x16b4eadc3aee16a1dfa0b78a6e699ae3e07a916efb9a6f32540f9d42e7ec74b2393781db7131c9bf1c2d0fd271ad9a66c0f3f34949bd15ae1f107f753531c357531e6de26fb2e31c3cb57d426dc78dbff0ebc8eb4ebbce7899e284ded2528f67308efd1a9d4528dca0eff90fecf05fcf7e83956d01f6357b255ecf4d90e5917d20bb9e677cc7eada6df4db9b861d20b7986afa713ce6ed45572a6cfb9a5aa6d084db0e94fee885dbc7d3d6d3e451b096c0779a04bb34a891242cd36c7d37ab3fc2e5b395f618c3b87b3f8881778f7a0baad467aaa3f34b096d1e9b37a5c6f1caf5a6ba2611fabcd28aef213d1f54616859545c7e0da9b51bff4cd9b55a7fc9)
(br 94
(pk 0 0 0x0)
(br 116
(br 139
(pk 6 22 0x17c72e55aa04ec6c25b05867d59f5362b7783be26f26ccdcea264dec74a190cfca76dc758f)
(pk 9 24 0x558d5e5dfaed1cf2360df192e18f891c8a2de3ef9e0e598e6225d3e1871ddf5b1207fa590f1cb9e119fc9fc3e25da5cfaa07aa8d9e7ad5a3932fe13f3677f38eedcf4feec8d262d306322f13b90f1d00c56a74726a3ba031f944b11153a07e9bde189aef3854153ec3d363973c4c35764d3638ffc8b134d8e80c729bbbc45ca28bf5bedc13ac9159364454be4387bcf1f78c83f7c552b4dd9c0f1b3e5af73966f26cef113d07beec471c3f9cb571889566e26feff4671589bce19f9bd1caa23822f17789f9fddf3521e18d1e6ea75a69e82de70cfcd9a4be7d13579d606b607e19645f3bb750da7f1bc0feb87bf472a75b103d449731cfdcf5534d7396f95ded885a5165456aa154dc7275913ced38a16e46abe540321c2fb38624f86cef5d96bb139456b7478a9361b15f91bcb7e70560615a7f3534aaba640fca03358c472b577cfd5543bceefd78f29b5b88b625364aeb8c7bb3f724274b70cd2aab7674447eb54a4335d239134f94f29ae1577c56366f03623afe2088d5cf77c2a27ebce5349881d236e1140df61df8622aa533958fae551b4fe3125ce8b16386d02aa7e0ddac561))
(br 101
(pk 0 0 0x0)
(br 157
(pk 7 24 0x10e062b1e8d8d5b6839fb7ca3177c1e1feaaa2a3f34468126e03be954ff7b159b1a4ea3c79f552e55fd3f45ac0cfa2b77ff92ecc72f9d096fa41b4129a0e8adb078c4e5d706d02c9394f5952da6c0f3ea12987c27c56f29547f03372db61b51b092743c365927d7985c2a27ca6fd1a8fd96f2af95e787d2b47)
(pk 9 32 0xfa1e07bd395e4ffe1e569a7ffe9e4e47537d373ac8746168fd1e51b781e75bbd1eb5394bb797459c338d9591555a61461e68388ea8da68fdd118ed4e53b8df788ac3675a3dfb65c66ffcd9140af79df56d4df922d803bd6ba472dc0c17d164ef7c561fa3c3aaa17e079a795a833ea99a941edb77c071524daf2a87662bc5e58fe69c9157e8fe1c8af2de4395a3c6c73c07790d82ab68f1583db736b76110e36449628f0bfe514562db956e2e3d37bc9a4451b745de6f78bbe728073ede2b60df90bf0d362ac2b734c78fc560aba9360f7d7acc9559dde43af33ed6e0f68e8f0b9a5ea5c0e7c551d58cf7aef94c626f2171b473a8d79a49df3c1ed56734c6343bf5aed26b3edca3efcc6f66e48c31e2b228bf4c550bb62db2abb8978f3bde8d7b7c72ddbcfdb08f355b63901ce2510b9bcb6ce23cee712ec0740658a04b6a337b09f8362d0c3467edd33abfcb2e379e1b729f5a3f9c3ea12dde5460ebe9fffa806c7f438792e41d0cbe2b2dde273e7d4dc9751d547b4d39e3ae6887243f5e27ed02d8ba901b943a9b9f56aa347a12c92e59ed72985a479ef9cd6cc258194c18a537a3de50de2531506e6ce577ccc4b6e6a1f)))))))
(br 91
(br 100
(pk 5 16 0x36fce352b17cbf81909bc2b172cb344f9aecd4a13ec241fdddef155)
(br 123
(pk 8 23 0x2be1d26158999acb2a69a79e396af310574709947207364e340fdc2ad99562eafaca4653d735cd72b4a2de062973d7c263931474d97992ba6c95776d7655a38af6c66d1c63fe133591ecc1e3a95e687d9587db9f6e2680c55c0d3ca4aa56a6babeb2e35fc39fddc79d3f3c596b98887d709c0d7c228e227d0ad79bc6fcdbf21cb21fbf0b9bd5f48d377b8c6dd5e6bc0c2f9473bb9b2cd2acde75d1cf43552a32571bfe287dc0c91fb94d9ad1c629bb8c5256155b)
(pk 9 34 0x228be28e05362adf2aafd533b25523a3f5c2a7da0e207576c57aaac95879d8f541edb15d5b2592acd518beafa55fc15312d82a4adb1595e1e97e0678ac863147f5455a778c3f4b8fa729476fe71e7b1479c46f82dde7d55a09fbe28adb2d92914279c79d0b26afb9496ec7159f65b189a94c4c447e9b2729460a063518fe7b713e6f2064c2b624355b2096fcb71bbe776070140ec0c99a44cacdfee159446a6b3789f114dda7bc1305d1c6badcad5e5b40cc42078efd25edc44071d6bcb67afb18fa4fac9540c541aebbfb57d51c631c72d8c4a6f0ea61157dfc5b439a6bf94c79d340ce2591a95f2b13eef9f6537f6f2cb7315abdd845b93552da50998f051f9a0bbf0b23102b73de789f77c3f99ce568e713b96533ec9714748ea3f8396b23a98ebb8e296e535f538fb154796e6b98bbd370aa0ea771fb91e839a5b1f2a956ddb65b11ff)))
(pk 9 25 0x2fc3e31c5550bbbe5203e2bec3fcd4dbcca63a3139e3e4b83c155f279a63ef6cb60fbd7f6429b02544c207b389f9264e6a3c1f3f4b2adfc152dd1edb669588931f66979172899cfa8f1f8890be6b2a04896fcac1aa5220b881db9a81e44f59b14d70ff34965b4799c5b7ecd70534c4a4b3396cd327cc42b669327102278766a3cde66da862c24b9ca0be48a6d629f9c9b0d912ec1542114d8456ea96a871889ce55b95644d641f39b61e9b90c50d32712f34984b61139fd18b721dcac20f6d9e50afe0b3a91e6740ddf3ea2a6de436db2c87c1e5b05d1e55f8074f3783ccef4550fbd8715724fc75b74b097ae7ad2fecb66113e3f35aaafefb02c3e7b9a02b3496f269adc6a17260db356edb2d898cf9ca05ac9d4890babee993781bbe25b244cfca6afea4649898456753bb356e6b1155b6c4b24abce1f0549948d57f53ef))))))
(br 98
(br 118
(br 111
(pk 7 20 0x5d17cccf45358fe7d9eab5396850ebbeef394858366dd15188fbb7538536ddea8637cf531223328cfbb7af84bdbb28ccf5bc0f25dfa56dfbc9f96f99462b9a23468896e071442cf55a4f791ca0d1e3ff3889b5a44d41c0625c883f9fe09944f957ce31af)
(br 126
(pk 7 23 0xf5d320dbab4226b668379478d36fdd841ee9dfb748e1b15a1608e631259fedddf1886c23dd99a09ad06e9a15b6337971e553921d293e0d8d615badb255331c236f5f23c24b2333d79d06a31cc2e5b6f1df8786f71566e668687216b4d3e763fb6c95ee6b3f)
(pk 9 28 0xbf9c8dd2665d4df4c39e45c87af29a3942d1e6b958ba2b407e5bc9b34ef723d9c10e5a4a6f73acde8dce9ae32156eb1daccdfa5145a8d1f9af127946d2af1c9ac0e0d9980dc56b2896d5eb7baf17ba8c321e3c8b99c87557a439ff31e5d6f5b96d5f04a2c7388d47a327a5c57c1cb7177b67aba9b2ca32c8eaf96f1a8a5bb3225d7babcc40cba7a4de7e40663c9d830b9f4c2a2fa0ce48948e0abf75a1296d1aa72bfe5238450f5ecac72983cd75b3f63e948ea335ebd1a71794b8970f4d98a29bee5538f9cf35af2c7d989df16fcf6e6396d16af2be1ca6317a6b81c6572b342a5183f4b91055ad5a7acc37b3079caaf5bbcef7110d865790e793511a39d7b1eb628831fc577a3d0ef2eec56efdd31d64eee19dda98d7ee158ab3caca75aaf8be6234f957a1cf2878a4480f565d7b93ce5435b2bcaf55dd0564747a0d5f2d8c4b286533ede8ba828d792de3db955ea557ca389cc535f65b9a903fbd62a470e6946221f5de2820b4dc94ac3f788df058be326bac96ea66bad9116e39956b76393d0e2b3cad371113f154ef7f38cedd6fbf)))
(br 134
(pk 8 27 0x1d1126f3a7a1d060b913a9f5ae4a3d650aa7f57d54b78bb622c35b00f4387048c9b644a64a449f4ff653d455721e38cade1bd97c422cc7b1e430d06ccdca33ba45e686f1f76e573996e2a08c158f4dd8e07be92e638838ef53c75260589a3c97078c9166f47add4e0392ebfc30551e6566b94660b5d078df1fa1f9d099aff435d01c16150bb4d0e9ca7a29d08e66f058df2577855750c2e578f3e866ea33f6ef39ac8644b61f6da1da7eb)
(br 104
(pk 0 0 0x0)
(br 83
(pk 8 34 0x2282e19f2f3fe14696c1ed89bc073d3ed7f860c97eba7f2110ff613ee9b2ac950f8d42ffe5301b8a5721258b3c8cb62bfbbdea53047ee4597331798230f9080b97e2df280e7287c11a1ab9c2bfabe9b24c08e320cb294ebc423b84ff26a624e53790c5afe8a0ce5419533ec2e4a2a0c8ff8be4eb0a96c160387d0e652c94d3e93cf4e5378bea8d7eec2e8a562c4823115bdf5d560e0cabe8bc625c218d55158be2f0e85fe7359d43e6ff27289a0e4a176b8d6e9fe0aa104a0bcdfd8c4955f15a15ae5355fac7d62e1979554feaf9f47e4a2f45378ad0771a0aee69de0f20cbcb27a7986f3cb67286d0e351585dae6f66e398e3f57d1a698d42e4b8ab057f431a94c5626af9a6ce80e17ad439163f2f22dd2b5f4af1f10b94a2a32ab2887ce22cdb7)
(br 126
(pk 9 33 0x14d27ee9d9ed757d4efd429bdeeae558099186afb45e2aef30d536567c2ceea701539aba6ee3ba5e0e70ce5788886d0a3513ca836857995e09a43f395a619f444b7541fc3c73fc7d2fb7098f80516fde1c399a94a62b16ffe41ffc8f9ab4872fa0d461e144d77c11ae6ab46b5cf30ad5a437b9dce513d358f6e7a18ba9ace67ff07f1df7d91c274c70261d06b98c6be188130e820b8f073188280afa8d41bffc8afc39454615419bd371f82dfe13a12e0a446b0a02f4c43ae685558c56e0b3f8446c2374ff55638986c864f3958ffa3d0974c7705b1c121b3edbbc839d542d68f570a9c9ec72ae3f9e4df6c5d4ba6987506b99e9c954ab6ede103fdd411c9d54ef3e67e91f067d2f0ff7d21fe81c9e3e979ff0573afa10a68abdd92ae9abe79c38d439eb94c230486ff3117d5c4793dd468ab899ca26f1e5e75a8c4feeb6eafe6b30bc22077f5de6f27bca1c14d605a0a1288c3f77076be51e3812f418917d088d82f9fe68160281c7ed8888545e6f8f667bad8cd6f74b711530f928b95415b349b1fd3f95dc67679cca66f257b84f9f5e74259bf)
(br 110
(br 109
(pk 6 21 0xc4b5d7f8b74c5e15863557d5504bfb78be19d4074dd1aba3557d549722e08237a04fc332f93ac5e184d17dfe733b28520b35e20b41888c86ce5)
(pk 9 33 0x871136fdde2b6ffe44b9129a2f9cc51c3482c33a94d17ceb1477acaabce121c2f64a82a1cfbbf793ab2a3f046696522cbeaf86709318abe17f862fc1595532ffd5376b9be2fdc3eaa1ae35dfc5f2db28d65eaf85e6215654fb0fc3078aa3cdf9cc151f2d828c4ee4c64e9c28792f1a96df2c30780e7af50aa1628268a51d5ebf87d54d32991619953ca5892e3582ba1b09b21522f27a1d41bce03bc55af73ee186f854ea23544d0aba2bd461544d25ea9bc86fb4dd9557ccaa14bc325b8a2ec28da0a103e82321cc7d2f2ebd615e73ec772613e27f290c0e0cd54232ad80af317fe348bc4c078b7faaa142a2a86a82ff42c5053dc7342aa93c451e2f9319172fc84d322e181f74a6170468f3c9332b94351790bdc32ba1f5fd5e857974d283faa7f9fee99c2151cd9d86436f4501d4e84361f9787c539a8f24dacd883ff3fa772883f7546899f56256f892847fcea9ceb3cbd1ee90e69e2faa216f2ddf95a6f0f098d62c8b7295475bf4dc3e4a1d17a8ce51aa3c4ee887e45c6f53cd))
(br 111
(pk 8 27 0x156ea5bb450f33ab4691afaf34093cef041cdf4fb7a5683f398373195c59d378eaadef20b34983d75fe8eb5dc7a9c5bf963bf05d4643f3cbad18bcd5e4a6f3d8b10416a7f2cf2f350cde1957bcc0b8b832dc07a19fba96ed3176fe34bb9d799dcab5d457a3c6e9bcf51b025d0c8fc9a9c3f79c18cc7f7380cba1922d9a1bbfabe8a3a33afa0b31e9fce551c87eea7ad74d3779d6660de741b568cf479a726a0466af83468cd16f4156699932e8fee61fd397f1d20cf42c8aaa7d07f9cde6f88a1b2542bfcccfd0574ca8ce092abd0c2a394085a2c05add74958fc6868285750fbe7478be75af904647dbf866faff267fdcc191d3d2f)
(pk 9 34 0x3a1be3a9ae758a5892e8b310adf8f5c15fc5f41caff18ebe63aa247545b94eefbe592b46ca656a1d8e4c46b1e2be8f7ad1722afc7587639795f654290e0b6617997ce1eb8724ebecde59b740a0d1347eef90f16fedfe1c7a78f14bfeec32b3f8ca9a0e0e6efa0d05fd8fe2c8e0c9305f568b46be95a656345c750e9acf5df7fbcb29be602c17bfe55993fdcc7b9d4ad7c228e9b227cde2f312709ea6eefafe537a8982eb707f15d502838b09adfccfa838ce7f71ae6621cc562f13ed70f0bbb0e7ee593d4113189bc3a83afa15543c609df27dae8557d3764ab31a6aa9bdae8779c339afe45e9873337f9aa2ce5136501f9135ad3757d5a87935061d189d44bdba06fce177c41878b8a0ca2c990ea618c1c650b7faad78280a8636e75385276a8c83e5ef527a7f0ea7b54d6359c55691d5f1f0bc470fcac70abe0bfb8a6fcd02ef4bd4399d55a3abeadcd3cd8afec826a7aefc817a1b22f9c5f1341c2e8f337fdd))))))))
(br 90
(br 126
(br 113
(pk 8 25 0x6aeecaefd3fb3dadd29194a3d11bf5842b1f4543dd12ac18c23603c578910fa4fa2b293951eb51713e9c27b0a8d1ede55b2a12a3f289c843da8aba53c1e5ad696a2ec27dc705c0e62de8aa06594153ad456ad1f34db9020f211f8ad8ffe55a3dfeef638fc0fad5a90a0555d4250fe91de3cc78357c4b541f2b7783f6a3aab9162a0a9bd6a2ba303cfc3fb70d5f4bc692f406591cad4ae4f47ab4fa831f93)
(br 111
(pk 7 21 0x31c648e60f2f5b81e7cb16ff22ad2df1df45d220d8a9230f3ff3a88dd62ee9c839a416f3f5eecd446ad57c0c75669bd0fe0b1be81c032ebdc73612bc80caea9c6d1c56f742873bb367e8fb8e835f4dc3775c63f6d9624a81abe91b477ba15ea1fe68996b9556aaab837d161254bc8bcabeabd23324ad4efe137a06afb3536aa61ef)
(br 101
(pk 5 20 0x1e73982341da3bfb295babc39dd668fd2fff07f935a765025b1d55cc2f2b3247d8e27)
(br 173
(pk 7 22 0xf94bcc2ff41d2357d5e4aaa0da91fa6c561f06d56817f6f741de782f9bbdd0283f1253434030d647167cb0062bd68378ea7116aaca8beeab52357abe4a537e22d074368f749eafb2a2ecd)
(br 123
(pk 7 22 0x6b41df98f555e517f6d726d4df87c2ef3a1437a4bf0f1115b54b21f5d63a0c368565454bf8f519f4737f8aeba17235f46f56abc88a21779e222c6b7482a2bb7bde018450e75b733444398b8d44fbdfbb1acf55aa7299bc170f4a111f8b)
(br 75
(pk 0 0 0x0)
(br 116
(pk 7 21 0x43bbb9b40caac22b5b9d42c6a97c87f3e90d955950f8bcafd756a237ca44f94e11c2c26f6c4a6f3a349b2f712862a438bdae61668782baae25e79fbfec2f40d9b1e4d9c316459ea1b1d037d1f59a61218a9a83c20f9a92a1abdd29)
(pk 9 30 0x15c5ec9295b9d58eadba694099aae755b9be01a0c57222be5415f53d66cd256a30c2d717012a5f69bb6f58744d7f6caa099539a14b79b292cb8c83a57e109bc0306d922ed1ca45f74184c4a6ebbe6a82ab42965fe2749b99aae2beecc91f1df0dbfc5ca54ce25f40abeb8c2afaf38bf956b9cf7396f74197a15b6f50faba2366814950768ea72977d3681860a9a68bc4b67c22aefa393a9a24311c039f56e4b89feec6f697f6689d4a46cef8390e05ee612eb8db68104a0a194cac8f788fdde2b5bbb8366f11654d6b77122ea7279463e878fc0b3eb5fb5be91a2b125cd302719cc3d17391f43681255b8bc47bb1acf46b0f568892eae2bba87fee3bfe55e559751adcb13d3592e17257727a9e1e2c4330dd3850ad77a96457db36ebd073e5521f073ec2f3b6275aac5f746117712a729adcea95367d81902779180aa1ce540c2e9bb2af11598f5ac2e259d418de451a3f389b7051c61398afb184e8e46259764d7af054564a6ff3815624b2728aceb1157e48bee9d46a1f3ed5))))))))
(br 134
(pk 7 31 0x552ffaef5a93d0e715ba46afcd869bb367243959285dee5f8c8be1b06a8d0a8a17ce65720bfc32e51942313617c9b35baf56eff26e14e31f23c5c97558ac32a34b0acab864c1d6731bb22b9f5b182c07137a9b0c8ad6e84228745f399a420d2bbfde71a85cca27f5)
(br 118
(br 136
(pk 9 25 0x20aa955021b7a900cfdf638a31239d57b3d1a72e91fb2374bb3f8bb918d78a4527faba6e611454453fdd6bc59df5f47877c5d27e1c8b3e53ad55395ea228f2782f4a07f4038547ef1c16bab577a10544574ab0fc490e14d761d0dea40a1d2e933845f95d8c2ba6d4209650ad74ab7d55ea83aff4bf6228d9656f9bb211559c8ba4459a42d77590e533491af9c0fe3529a03b1d9577afd4ef529bce9e8fab2d58ecd1fb3a22db7794cd236406eb2eb88fdbb168f2cb5c5c215fbba865357dfad7af0fdb5d222de1df854339e6bedbd6ac593f206e9af5e0ad52178937859b56be38a6794bbdd9af1635d64af8513a255d712c7399135e72cbbb29408beef9ae7322c6adb42eb96f521ea8276794878e5bb2ca1bd6df5d7ecd26bc08eca476aad53a110b9c8d95a7e11bb344eb1f9bd3644fb2a529184ea7f2c8367391d9415c5796ef4305a3d0ed253f7)
(br 116
(pk 8 28 0x1b180c54de7d8fd1eb7ba8199b370cdbb033556a9c38e6aec558aa3c7ea766fe82ba5e8cf5aa735a6c8fd031a9bd1e7dbd56ee27bc25a7f411535bbb654956ef51a9be2c8b9190e176ae966b2af954eb737a083d169197cac8b5213f901c1ab6e8d54e2a522b5b9c52345a99df5f2b5fa0f5ba6d234dd5f38a2d08a6c75b907fab51921d5f40d6e6f5a94d54d619f7149bd5a42f713eb743c3154567ec3774830e5bc1cabea6f40cbb38a2c6a6561be548cef19252240d5f7b9bddfe7)
(pk 8 30 0x5140bce7af3a04a2ca81dd438e5ddf1242c590fbe398f3c1cc486f3c522c8cf3859235220f9d0d6b8ee50858241147ba2b72a2d238fdd79cf219889d08695eb6c3c3965d0b8e4458e351598e20546316f697a08c083e2cf52ea8bced6b786329cc151ce6e79eacee9b0f5bd6a80c12cd1aabea917047e5f0df8f062258f5a1896c613a12b0ccd91c73776aa9fffb22c8537a9c4a44fb7890b030c851cd690d0a6a38f7677683b9e2b20e15efa6c732ed521faa5cf519f591ca4143651f8c8ab753fabe1cb48c6a52b2e82c735bd486ca8356a29654dee41c75a8a3da52c363d5699473428f4df54254f12d4fd96b478e3ed5a894795aca2a005bd7ec9ffed6b5e3b9bd2e27f9ca737864fb1fdb91554071f911e995fa01c8b1c2aef72a1)))
(br 110
(br 112
(pk 8 23 0x226f86ff3a90d121f66fc48a382367c6dce58975691280fc4ee1fbc4ee4b0c86ceb040b19dde17c3ee9f64ae344d0d54d03d9a22538d0552e4dfdd047cb7618247d8c906467ca53254dd96fcbf17e3987152fc8b6cb1250c9f5ee5f955e5bca1bba8306b5c515e5650cb79414653f21ff4a76685d162321afd29142eee3aab5f4397e87e4620c54f1b6ca3206baeca398c4ee1b0f855378f14fdc0e683ba197bbd61cbcde1894ea0cbc3e17858fd0c8e49ae0c8f9e37411c233c64e974c5fe0c9473c619920a328d7693ac56ea4e92ef753b7e3b9bb1c4eba8c67c09ace9377528cddbfdfa3f5deeab125e1c59fc95fa18d42d0cb4a3d46fd1eac5ee1622e5)
(pk 8 33 0xfa7292e2286d1a81bcf740f2995954280eff059cd0844de8343745f48c39834bd56eec3c25a97a169539bcadba32f79ffb641654e117c1adb57debf28462c311508d9cf08774f522ad279d51e2a620a93ee608faf92450bf2bc664d5348561ca63fff4d45d17a11fb1fc624b9dd54ecb8c1e354385529f28b85fee1f1ee91de542973425575324d43e55ef10fca11557b8d4bce34a2128e32329dc5e421f7b86d5465ad260572514c9194329e68a22e9e8a8fd73178acf2505a10ba356c63541bfc3e0cb944d2c25e18d7432ec4ce6ff7a4e042ad13c52fa35fe7322b9475cd5888631eec4d745d152f55bf))
(br 117
(pk 8 20 0xfd15ba2902def782af586efdf90d1208c1a171cdfe1b428bf524c0c8aa10d4862819864344715ca3be81b6d0af58627c6a11c0a15550d9d93ea6f5ce882fa40ddd1f9153bf42272193bd0b231a66d0a69efbbb2ac72e7c7325e198fe532cfaad9d3be6e03a6fe521a57ed79de1cfdd7ec7ede3eae85491ce626376bf3b242c7f27aa8bf8643ba4f0571fd5f213beacd83436ea110343616714dff8730e615ae77d49d14a9b7fc5c9)
(pk 9 32 0x3bea861358f55f2a01a1cf43eef05bf47d11c937cdbbe1b3267f26d39604f8e7ba8a8e55f3653537765031b17a8194dcd08b35fa6a26520ac98c81534a929afd19049ea6e552b0ac1567baf5668637189a4637c12fa26f24363957ce51abd412918647cbc10e5e226726a5287a6f63948655f48e6c6f824974397489384c524e0bd2dd1274a3e688193f525e18a69b37b27dc0bdd546224ba142ffb85f8b3645675685faf0bf54ef178c9ea7dff0119786444225d7bc72a77e9bc53a672baa77ac82b3ea8febc972415177245ffeaa361eecd2b7d1ca9d6e19067f49a13bc5da18c8bc340e6fcbb067d1fa8c11a151437bd77a19b05f6384aa4d01cd727e6dee4e5835df42b35d4890d24f2ec1cddfa8d0a44958e61d62b948031f1e8d85fff05ef55e63c18ceeaba39a151546a43957e5e6754931ea5c3ebbc7271454da8c971beadc71710ed2b2e7ac2eafa286357c17fa3f0ac9945fe5e17a15182761497194b))))))
(br 178
(br 66
(br 126
(br 177
(pk 8 25 0xd278ab54ebb1addd3095a9396319e5a24f5aef17bcef125ad4de124f12caecdd2675e69e4d19b3a3137d921e326ac458db878d4718c1ecd13b4bb1afc734950c411a76b4a34d8c42fd0b06d0c425b18cfc50c857ef5147059b7f94abc17cd0243e0c66f257136ad66e7b6d74a496c912a0e6d59a68bfca5920f53bbb5fabfbe4db3a664fffac93f0926895810c6b5e888f66aad88241e33571991358e357cab347104ab6dccaf8b4881e6bfd36577892c7c572c503de3f604938b804ba2ceded440d5f6c86812941d6b5e89)
(pk 8 26 0x7b8161ae918abedb34df9167241ab9170c4b335126c7c2eaa1e455552d5a87c90568e79a51e62b74a445d6a05d11cbcd556a6f2785de5fa83cd1a62c99fa850e0941a055f103faccbbe2ff689482fee0b8f8576f272504e09b9a13a5852d10bed886cd09e4f302ab1c89c05570bbbe79830b15cb17733a81a73c7471fbe899237cf53e3c1521e2c124a35435383e4eb502abe397ebc8a3e6e8bdc4db6422f0bdb80f3cd0ab43e53744aba3a1c2c431ebf1fa5b98d9bbcd65d9ca37c66f431c79fb7e0f26e1ee97e5ab9fa41d5243939755c45c0d2357d6ed5ad2574d936ab0ee89123447c9bb509efc14ab21d55d262ba2c430c3ea72f02bba2715db063e8a0c89394664ed20f3d6d8b91))
(br 134
(pk 8 25 0x7194d543ee8a04e2ce99c843608ddf130c8242243ea3f8c60b0ea1eddc67eddf025dd9a8e4f37a1cbbdf58a04cf1602c3fcc67deff1e685fa171be6b6c4ded254732bbd4e8f110fa1c4eb5863ce4ead436e89125def0b87d9ad28f3e83644ee4f22e1cab277fbd13e0c3f3783ed45fa17559e58dba6e8337a9c448a7e1e651f7bc4296877f87c4f269140fdf8762c8bcd779f4364f0661cbf39999164d5c1cc86ad7ecd3ea296a893799dd12fdcf2afcb7fa0cff31c7)
(br 158
(pk 8 27 0x18ec933a0e0905a9c442e5766834db861fb1ccc67566f1142f30bb2a98a141de6324d8ca664356f37a3d4b194978fe3d8731c998ee516e050689b88f97e1b6484abbb53875363140657578b11f07dca2c544c7e898ee8a9e1d5a0b1eaafcc44bccb105dbf790ccc96676fc1a4e9b8a75b4b5c6a39bfc2ec966a4d3322442ae0ff2536574b2afcc4b697294cab2739e13869b6ca10e3db9487e4ee89b423a33662cd2957a19cf1cc1aef84a88603036a9018d885987f5658adc7d4498e3a0c931d6ef1105912c77a7e9dc44fa87059eb4a030db24ce831d110c1fb3c7b96ab5f0aa8e736ef95cb7cdbf10f9896e52f)
(br 110
(pk 9 30 0x7b9ae648f86d7e82531782896ef178994f34192121d51374da6937c6cd0e80a3e6719eb4c456e699b14cee975ca064cb0d759a4067a161b745cf19a3e869b29d78f444e49ca1a19e4d09506ba30e0fca78f1c863ad744449e895be8733d59aef127ab4de45b94d235e2c3ee9aace51782bce7daa93cefe5d169a76405bf26db63663fa6d743ee88560827db45d78f4e63bbc5eead4d8745e4f4219cfb0f3d0d58bccf27a4f5beab1cfcd0667438bcf5533c5ca11fd125887d82c38b14ebc8b260f36d0e7b97a09c2ef4302abc4c642582cd81f4308f1658b8c3617bb99899f60f79ba331f55616f3a6e263d9b652ac4c322fbf21aea112cdbba170ca4639abd0d367d9b684878245a9c5136f244c5835d12c44d8c414e20d28bce72c35d27f9440c72c5829dde71775d15f41fbf22ccc6c66655fa0abc973606d507c0c828883cfb744f4a687cfaaf0263e1aeafd7606f193605e48fd08a8e8702a3cb12f3257eaa4227b890cbdd1cdfd21c3ecd7bbd48b27394877462818ca270cf8898fc8f2f21cfa22df473860b41bceaa1ff22ee6df8f22f01f76fc7f9acaa0b2629d17acd89b82e9abedb40d0a5)
(br 111
(pk 8 23 0x389f95a049b8d839ddce8644f708e2b7c70e65e40c598efc2eff186c831e31fadddf19aec30660c5f23923ac40fe4d79e47af2470fce33963db923c0936b141bbe607f0febcf41cb7f9c289aefabdc612a368bb76458bc3c21f92e6c14810acf8ff301fc637cf59d65475be31912a7279dce22ef1d06812af9f4cf326c817edfad13bb1ccaa3fa0640beab47eb753a1677c2b44a9de60bab1f6660927acb99432a71d)
(pk 9 24 0x25435d41dfe151305b4619f605b740bcc746bc5133109b94d71b06c8ff3c90d6bc8189a93dd1f3622c37abbb40a0cdeaf2720b24e613add4e0b3b9ca7ac78fdc1130eb38b21c8e155de0a43f9bfd5f928229d51c3866f1c73137ae0b6dfa872ca6ab4cd6f0c9b0b9f49e7d8e887b6f52713637743e92b254eb771efd6740adb7f9046ce591c9b33550154e9a45936510f6c0a0fcdbd7b73f6f329167abc7314736c474dc59161d8a830e723916cc28e5e322dc9b0c82d9bbb3cc6c9bd70160b1e0286dca4383199e9dd0dae2f29b4a286e04057d0149936732dd29ae19db35cb478e60f271f69bad8b638c78c4495fdf16ee4d1b24d813f08370677b9440e4f18a606014161b78fca7dae92a9fccaf48ec7ff1cc3329a7f13c5cda58ff3ba052c3683798c5ea86b7cd))))))
(br 42
(br 134
(pk 8 24 0x9b16b8e9eb547fd67d79b32abcd4db67d696ab38887bc7d99c450e1e798efa41d7d27a1c462c1a3eb6648e2c98fd04aaa1851de9eb5258ce1e6f22c896b9a07aa931e284a762d370d8e25e93bc5c9b877a09a1190fb33875168432b50f96e965bbe88a1e28aa8bc69b1cc12194355936111bfac9ce999eb8e9c35506c9b290e57c87ae0aef13863750640dcf74c96264d82c32672ae1a794f74d957d0fa6ba63e76419438f3d5089bb702a477f6e98c78cb76508a8663b7aa1899c1f9a102628b43f6332bfb4181473f3c26ede29038b745fda0c731bbf)
(br 126
(pk 8 37 0x3305ba27e7a777b8bc0b3d2244a3502776393d994c7afdc672d6208f00c7211baeec23361191b243f2ffd13e3c9baf0a87eb305ae898bcfca6338677f223c0ae30fa0e6def7e11553fc7ebe1cf5fdbb521e59899fa3d364e38e3dde3101c26820a5bc329d3f645fe72abe1c528f37aa8543aaf1c95f929663add362f511eecd0fe43bb9e87444b5864f5d66b1c661fad6dd5e0f27388b80dddb725bdc4d26a3592ff0ab37487882dabdde502394d8671e0f0ea1938cd3d922f66b4f981d4bdb0d5ee53ff8fd0fe86871a736e80a87265fb9e3351eefc62dc469c7291875990fb6114243a790ef94cc9c3847ec2c15d37ef98b)
(br 190
(pk 0 0 0x0)
(br 166
(br 62
(pk 8 19 0x24d2c45e7ebf0fda129ab148f9570e1bb3396163fb67c61d3d9eab9b1577e4e1caacb153b1ce105ab5c67f93db8af419cb14e219428575c8ff31985cdeeff5216de3bfd0a57addf65bd39023a5385bccf55789b6d0a72939360bbf6507fde7dadf0f9c4e5378bc446ee165f8bf1c717193a591e83406b735d6205b33e912333f558d47f335df643a795e9b5f939b64b3313779f4740b3bafcfbfd101becb15bbad8b)
(pk 9 35 0xf56609389df1d5f79c07f18d9bd05eeaa8553a394317a2d1e478fe9c275e4f1fee357a2c6df68481191b6bb5e1b557e96ef1d948b5393ccd0e1de4d225377b3d60feb2e4f53a18e536650ca11d0f7934a76d0d3667ae2c4846da19b162c91b22eb452d78306d5ac9e31b6364c5890b9442c7395d902d8f9a961169f067d995a5a6a3ccfcccd6399938db6bfca2b3cee9b7a99aa8f3dbe3668f36b874acf2726d621b7eb1dcf10a0ce7df88b58b3a171796ec3dde1f73a87225069d1dcfb17848967e21647191761fc58c5d6871e3420e4fd993c69459cd383fef6501e9b8b3e975f6171889632668629bf43975959a423a075f7e6012b1bf336695615fe3952c194ded9382c105c2fa89c7b718e0fa25e7b60ebecaacc9e3f6aaba25bec6d8e8fb7d29d9aec019b78e0ecf282c72f3c16691189aa92c11abd36f39383a0b42639c4fb6553612ab75382d03bfab))
(pk 9 26 0x1152f24f742c70f84e1a795ae015caa49e5ff036e52740c42394070b07407178e62172998287cab3f419123971c4e225c626907c67ac3745de0aaa533b2ba1b21b3606f706f24e29e52bfa642e3bf192650e566846c42cd4555aad7884bca409572a0dae66c78602dca0fa36836540a2f4392870f948ab5f0c8701ce529260dbd71e26884ffe9f18967127934326aefc326571b9e06fe51494d5540d9442f7588525eef046350cb5d0a534b06d5ebaf7668e52ff3cfff513b8f6c21a19358e21f3ca6ba39592ba26c7ff06cbc43c640efcbf273110807ff0d3fc6586d725836db21a15fba2831ca6314bf2710b243e3989c1bbf0ca1e6b8fbb03f1187f3edfe5f8cc37792c40658dff120d01c4eba29ce8e89894e92194b29fecd0a17b721bf44143138f85ca003f3)))))
(br 50
(br 104
(pk 6 18 0x7c3960cc2a0b1fc94a62bc39a3c310ff664dd2e93974e2271fa0e817894dfdb2adcafab6384cace32f29)
(br 126
(pk 9 33 0x7e8bcfe1a1c2a40ce347ab9ca775aa1d3f94ee91e2e7a0b2254eba6171bb419fb5f200f4de377de503558168185467e6c1f533d5c21fe687e47f1c32c41727a89a387e0a4d88eae0df4599a3a6ddf0d87ca642a1cbf6cf5298d59a155d4a42873e142a765a6bfb77d8fe27c47f413bb8c3ed1d9b35b6bf23ee87e849806dcf671ea4c92b6eb350a6693e914945fa6f692b90b8d2c334fcb779287e55f13a1c05694b2fd44cd435d17293d4866ccd8d6dbccacfd0adc61f74da3b62cdb64a530fccc2e7ac987e96153b8b10ab1ceead520f94ab57ea2f3b71ebfa57c5e84688bd5c837ed287199385c06c0b1f0515bfb66af41f94ec6935a50ee895f4709d4c0f89d0eccaebf262178ad44e18c146fb4afedc81dd15d032989aea15df7761b17afc11b9e19dba915d362b1394ed91)
(br 134
(pk 7 26 0x1bc5fb88fd04ca1b2b92d0b140fba2ea1dfe685c1f1a8df079295c9632ff3fc98430d9901f797e454247b3379b643de173bf344bff133c536217d13112eb29035743c37a20677a593684ca43fc68f0a089e387366b9ee28725258e5909c266dd0abbb07fbc271b0140e607f3f09d9bf36e26a4d798990fbe1cd9ba685ab)
(br 158
(pk 9 30 0x1543675d4307e6c731886481a1bf19a42537e4c15039cf1c49cefa72c422552683d7a416d88f94a2b100ecd1f3190c640b80c03d69df01f1dd3bf0e61252936ade60b977f6e1480eff5d3ed626713a0349af3669ef120871c7341055b9396670956685e42523243271c78937c3d451e180e4bbf778a49dfe42ba26f30ba24179cfaf4dabb5d0a0a8329b77c07bf79896cd7f8450a1bd6b880c0e838510932e93f189bc75bb1fc1258a1859e4c8977a03558649e5d272bb31082a21856ba0313f194ed9141b22a6ca452e20b7e292602c1257fb6cccc742d742aeb297e5219332fcbc84efc715c0ef37287587e16ef8e44dae19830bb831f08fa94e5568727ec89431ccafd120c00c3e8712f1cc7661fa18e6570c946ac070659c3cf054bd26b90899c5074d8157473651df159c5fa0b74501a0f345e1f02a6efc396033390995fe66f3c6cff669a6fdb64a66dd4fe190655d361fa1afc9)
(br 166
(br 111
(pk 7 16 0x163ec80c3f39b707871c319be331d62ab024bb7633ac720b0e69d0271abf1fdfb06c0069b13e030a98ea743fdb8bbb7cb7f3a81b760cf98ca9f89ab55cc4b10dbf5d8d36851f60c72ab3f6f30df17c08ccf3689eb2c472a74f1833ed56578f0bd28e31b55e3dd)
(pk 9 22 0x17e1fb5f7ee377d0a4489643272c5de176330e2fd34ad5f9f82c44e3db8a750ec7b776365197ccbfba3cd95fb5597e662f0cab8bcde677be81189ca834d8ae53b1dc681292f4d8c8fefdfe0b4299907130d8f972b0a27bbc5e3e69713ecfa5be38bb3bf49f9fb7c26f24d5bbcc72a745cb5595c8166850b4b0563137a9cfb1fbbe5bb96fd068579a04cc170c8643872b97ea68f586cc962ae1c12befd26406a677e3fb2856bcca7179a6cbfd8e9fc4f857ea3133429eabf264b15dca33e327051985fb9e7ae18bddf6e7eb282d8eba0dc18dd9e7f319604854b38eb8bb209795b92e329c2ce3711c38e310f84c2aae13f52298f929bba64f9c3294c2b1d75e30714938196bb28fb8579c4f0f6c75add637e8141a3ca618c987d574468f1340cef4e856a056e3515dfc5d29fca4bbde172289ca6324f7fa14b715ead98ae44bcd8e2705a05c4ef7fa00c69bb8e2f7995c4e85334bcd))
(pk 8 22 0xe39ae52ec8939e2f0bdebf55a8f09828fcfbe683744b11f9282416ad2250357898159a194225cd9747d2f0f8999a18a3816082fe3f384d9a0bc5595131fa6ef5ba1ce09747ca60f90317c30514c3f365dd710c860a734d9c5cf7785373c4d5f25017d5c6cd210f8499a26f52980ee5bf0254bb57ffd059d0289b8c326602b8885747ee8a1fd4ed743ef1099bfae3f52092c7d7e1f87cce6debfee882c6a773e9cae9afd370ab5d0e1f1bb6da6ebc9419212fc9336bd134326507b2a9189815cf22c0c11ba6935e642328159a5fc563fae92cbf42269b1393ce640d4ccd0adbab))))))
(br 74
(br 166
(br 139
(pk 6 22 0x68c3273d279dcbba58eef388bca4d2ef93c7e564b0263c3f6f3246d6e66697282cef5d2ec9ec70dc1a04eff3)
(pk 9 34 0x7d446521bab179bd62770ba9ccc4488973dc4865071f52bce77550d8e6a4a9ca12a7d8fe9438fefcd12fc9c9e18dddde5fa0849754c8b522fc24bcbf9183354774a1a8d843fe75fa83a41253075885c7d13bce1b39432cedc7d07dde172986cde66b157012b1652fe6cef47f98ba5fb954d8c5f6e4a17139950a93489799995dd964836bf830d432271770e04449ca8555654ad3ee0e3f0da4641f34b086ef5779c967e8121f9bbb0da00d3f8752341cf3c9394a8e9b12d3f9994dea861cb28efde414f1de97078705786ca82715babd070895719ad2185eaec9310bd047c82878e0b88bf955d54e29b29ac73d594b7d72c579190ca6bce27c6ed02f50fa0c620032915a2ebc870a4b2719577a0c3e4b1ca532721eac1bc758bbe7140ab6fc141f47d73c7511a0e4f384d7751fcfdc58fd0e45fa8ec75f8231889ca755d02c941a6f8c25c0ab43a5f0be9d391a0e589ca558620fdeca0fa781f8b773ee594cf16507fdcf593d51cad0b8ace532dd0d681ad25a0e4e3e89cee728f58cbce4f79db87e173ba0d4ef3379e99465ef7d8834b7787c4ef59fc862fc7db))
(br 160
(pk 5 23 0x65162f294da19d91fbbe1d49a21df8e787a240a095e8a7f3e8ddab5e603b6c1a66c7)
(br 134
(pk 6 19 0x15e1b8c943af38b44d1cf398f49f9a1710e6329aa8c8a6ba4b0f2ad0ecd0ebcf5577958a63632c297ecd0ce3844c58465f97f0d766cef32b3)
(pk 9 33 0x3bb226b2432529b21b6e46ca5786992cc4e3179ae8db5357e0c60af73d799289cbf324e67da06cb0c399e37e090e9f6830fa060ccdc11930d997e2fc15ee4b48cc4a6b5cb55a4d79b8836ad333d37bf47e0ec33e83aadbf2c44e1f8b007bf1141bcccc32118b259297edead0f2182f03bce2686a15755cc90c8af8a64878595b6457a4b2fc9cc966649bde27a0393c961f338b06434db79d287e5e85575d63a242fe28bd1355c19664a0d3289c5615294295e7ecb04e2ef3788bd59518aa85cfb29ad55de72ffdc3e5211649f7148a1e4545938273ed6aaaae09d5d9495b6677a648683925577b9788b05069f6a75eecaa2a068179c56aa2707b38618eeb1dcf0fc5eba8f42b6c94f49e172e939494c5602e2c4e1b66c725a0e68ca197bf25ee82ba0d8381955fc51618aca4cd92ba9b86ec9ceca0e2bbcfbcef7eb4d77c958e397a92c5666bb5427177179a550de0afdf129df9758e195fb3416e20f097a05ca258ee05998bf341f7288fbfba17bd3276cc94b06411e2c344b9b00e45bd851cabf4d93ab9e6006c7e3))))
(br 110
(pk 9 23 0x2be79eea53292d950289f02b0deeafbcf03335b75457c3325089d744ffa897a384f9f5d7d99f5907f45bd4c4b1fd3f9cfd5742a4ef2b2a13aa64c32eb29f5fe80a7e8ab33349c89a3266bf59547a1c9666f944f5f0159ae504f362c6500e4cf96e8fc4e4b55db0849f92095699dd163f9c480fcc4e72ae868bbfa0b1100fef389ba270a2ebc2666fd61bb3ebf18b1fe8ffe2590d29cf45b473504e2c3f68e0a82bceca99ad1eefd64a7daa8cfdc66960a8695eff1939e7e8cc14af1979cfad1ce15a9f657939cf863e0999ff8cc7c1fab257b916ca458c80a5ed34c7f420fd7881a1ba02bece7c10e67d7fa21f7331b7ffa39cf9b04bcd5d0c8a87dea8f06423ed93f9a8cd11ff4bba6916fa3eb9e335f6199bee6dbd4e7cd9922ff39fa7e8757973599f590976ef388bc6a83414dd522c0703e328b1179cdf1355a672af99cf0de3)
(br 134
(pk 7 27 0xebcf75161f57da4fa3f47a1c31b79c4442e5dcd22c278c9b5d850d6dc67df214ac27fe1087d5f255d6dcd9dc9ef35b89e778b694396e97f5884ba8718ad5ebeb5ba6e18fad99390a327f6ca4d9d8feb438f3a1f3c1a65c7)
(pk 9 30 0x15f292563fa14e206dd3c4a5e44db64a96e3097257509927fbc90d790e1257bd7f67283d6c6e3bca25a3dc632dd9b324f2abf36634888e506e891221bb6a79b9e2e86e74e20385aa9a3abb568f66fe9563fc0d426555b5776ba55b38e79221663bfcf1889feca70f253f1e414733cc347c3247f6a9b2538bce03a12d4996c70c4374cc426626870fbcf5de3479cf31031f9497e53679b94bb27315687d07413d3944ce2ba171a9950c51ce78e605334da064db8fc89ca5fe0dc7072e3f2ad02c3ee2ef5d40cf3e6fec1e5179e1dfc87c5ecd4318824f24e4279a70594475d101c5aa5aebc5ea73c62274dbfc1ee321395d1c7108878ed8c01f1c36dd1a8b04599e602cd8addd8c78c81bab76d9296f6c61a31666961fa78fde38879bb517488fc9e20ffb6aef63a10863c3e875b92b6c975f0171e2228e11d1a4aba86b766b6cd62e11f389b664bf219c385de44db6c7252593916ee0479b1091255b92ea96e13c582be30bb35e5638fc42bca4a4faaa25bbf54e1707c84636a28ef3aa844e50e7727bdc958e4b138e8ee43c78974e28e0e92fdc269e2779d8eb55522d360ba7eb)))))))
(br 134
(pk 9 32 0xfbf5a8ce24b8cf7ebad29f089f1a2b3eb1d26f6c1a19432fd940c63e11fad4e8df63a6d07ae378799c66b7b58cd16c77a0c6450af378b6c965712a80c225d7d78e6bf4ed41a118f5196e6b51ad52e22f5cfad2eb7873916e8d3d798ac1199acd01a1496fac3225c0a66fac8b6d467200331df586445e7f12fecae0d728be3a78e1e7f123951e39361189f1af32bbd0ca2ce7d6e84fac723ac329e6543bccae73e22b745931a4973d379cf519ca1dde4f47835b65faba144df590f9c698d137c678c5a26bcf778c4ae651e31647b31179feb1bc9e450f828c4e7a1efc08dca33fae2fbf61e9c90df5864eec0a1b153ebf51cd37d68b42964944e747bb1be33e0f0d910492edc0b36e0f4780e7ba6a26df92e6c3d8bcd11bf5ed90df5e3ebb59e26422f80545e95d1c9a7356e17d162b1c967eb0e58fe76d8990bb23eb33429a57f0c7e825f89c0afaedc7b9baec70f8990c8cfad366ec458cd5cb2aa4af7138860b15b7ae3391cbfc71ee688644646986fafce422d4e51a4fa625d8e8f335e814322eadccc5659557bebfd60c9331d0a15d63eb8b431dab0be05ff)
(br 104
(pk 9 29 0x15d8e63b2a04568b22d1aab0ab8bd70caba045e270c6b1af575af141c44eb7f8bcce6f5b92cee1e523313f9c34b0bc5deafa6ca46170f9e2cc44276f13867594bfcabb51787296657a186fe91c6605d2d1e65ef0597315c3a190cbd1a39f16696f07e653f6a2814799da6b75dfe2fec22fb03f8c2fc222064d78b5712c7f73638ce195bd31590e0ad5b090eb245c69ea44332987d1e4b158ca1a34bdfe72309ee15b30f928650d165cca6a2c670d5c7764a39ad5871cdeaf15d0ca68f25459bd02c72fd74f2bfc51cfc222070cac30a21f5fcf24c724d87fd845bcdb68f77c937ab815555f7bbce2217de63245939e78d22d92f349a8f79c455a79d1a352e79cf4984e1991cfd79ee617865160537de515bfc006b7639cf196ea31bebc96e24322291c5e7ac94582f864cc45020392e4d3d7edc6261f13bcf7995dca2b444ae0f0be5ef342ae9ca437a2be492c0779dfe2b3945a1)
(br 186
(br 118
(br 66
(pk 8 25 0x43bbefc45bf9b25d6b0f0f74007063c225a90756b3ca56f9691bdc3243c30bbadec61ed51cc9e775fcbb49a2b7bf7677f9f49ea1974c3fdcc55e974c950cde1cfd49e1b822d6ea1c32668393cc40df7b0d5a712ec32cd3ac37e20784540f0d6bcef129d2919bce24f68835f48fe2ad4a6fc336e5ba9c32cd7799c628337ad4a503460ab5315df9dca4d7748b6eef37a8dee6669b98642e1e1734dd9aeb07864fd8577f25ad77ddeb506da26f1d6f42b0acdbdc7b0ca3ab156dfce84b99d133d59ae97158274d35abf634cc41b6f03726d19af7f292e70c81ad14726b4724862e7a4f4d669a0cbb2e6eb0b3da6ac8bde0dfb9a04df9239832c1b98d992e269310beb95b6e43e44b868d199ee5)
(pk 9 25 0x2e6f4b9853a7be3ffacb9f4c7b6a28e4373d0620feb9b206625b9cc7ab229f386f7a842521b9a6d056e6b4f1d8c0fb7819ead4e799cfae6c733b239ad2e67596451caa2746ed5a53923bf4677c9b18c56f7f207e41d51b945bbfac85e2c9113e5d34d9cab71cc03f96ab327bebf94c68677a33f9d6ead4195af395af399cd28b56cd337a5cc3ff3ab7c956d126ddf49af3b88ad4b889f31a2b6a81fe7b786398d643bd310df379c56e813473a3acf3e956aec1d3cb7f796ed562b1b2067795a3d7dfa4a23f158fb439eb3a6b5696fe4570cb79b23448175ab59d9b14758718a3941d2cd77a06ab1d9348abbde2f4d638adfcf749b5b8c96e79badf7e194878714960a8acd39ba46f995aa346b5b653159ad05025f0a0cca2b75a1c5204c456c5f71fdcc0f15b121d6ca67661f87f6ab9f78f22b4319e6899cfd92ef7b9b7e48e2ef173248779ceebf0eb24a43cc0315378d96487177a523639dd1ed58df9256c6bce23fa0e8f2bd47aa64d7c64dcdd912c5544d685dd14680eb557cd3b706d74ecaad5f0bbcb3d469754a99e78679eef48deccd609f6ef4c184ba7dfeb3243ae5d7))
(br 126
(pk 8 31 0x3ce843ae2423791c8ddbbb0be34732c9a3923c97c182b2f1bb2cbb2327ffcb0d923a90bdcf0b3c5cfeca63541823055cc2115ba0de68436b461fcd8841be0a0df7d77b45734d85d062a5204c14fffc68c6843ffe58746d42321debc9790cab08dcf0fc9eb5cd66036db157a856841f317d07de8575452947d26e9bcb237fc8d2f7b8ef7536334dda96b9af1438e5d6519443a6b79ca42a1b27bc8cc5dbcb50561d54d3745e4732c94bfd1abadb3acfa4e66854a4ad437e19a4686590517a4741ae675a34a57e33cd5dd733536177f608c36ff2535eebdd9253a41fb351a34d15d3ca375d546f9fe423a56d970bad4de3966859fa4d29bbfb7)
(br 166
(br 50
(pk 9 27 0x102ca2047165159bcce1f40efce5ef133d45cabdb139296ecca3f6d12134de376e32518bfc4c2f0c27661f6acd27779667de12aad0d77eff718d21eb82ec7f147267912698985cf3b3b705be9ad358ddb5d06816dc319067a9358cf9ea0d92728c4d333afeefb5dc642684a864fda0494bc3f2fdad92359321c46ad18a6c5f279dd02ff37adc361977e686dc0864b76a6d259569a56fe7654463139e26e33bb36e6fac9394637e8473ed021b1fbfb412233be941c4d0c5f22f4c5e527ade77fae64165ba1e8e50fc08f584f78c9baffdb13324bc326059ee61302c4641a047dbdfd17640bdf11d6bab7c72bf1f9a237612a2f40b8ce52c4367dbb9fed2b9825235fd6add2c0f77b9668aec7ae2abba3461adccaa7379ea8665378ac833fef1f4bcbf26568c87e53c47737887dc90cbb8bbdeb99c54e193f5deb763761bc9133d378be0439824de37bd21c57d85e58a042f3dff0dae66ff3a1)
(pk 9 35 0x1bdc2d27f8db5cb5d763086b5fa09379dc39379f8ceb14d9ac2bf3a04fbb997319ae6219bff0f9cf3ecbba47348cdef574f8c0dff97343b68625bceaa665e5ccdef39f4fb4194b4a2bd50c9cef10dcc647ec2590d57fa6c588d89dcc9b346042e5be833b6baca049ac4ebf84a9f4d32c503291cc36439bab23443732dd9887ca4ca193959237646b4cd643ad1bdc64e3ec187afd866045cd2c732c94a18dda0506e7896433679656cda04ff40cd177cd6ad3db99ca40b3903dd8f5a699e33ae7563760a118109775a89345565f538dd9a6b3e77693d652672c84d0236525dbafc1b1a2326541d951f89737927d94c44b7964057a81dcc3e27b5bce3ec1915cf26fbb1fb521fb4082aabbb0ca4681df9a5ca04656f70f66db61f74cd6f38ac0b04e99a506e26fd026f39e55b9b8de7654946edb70c299bc15bf40cc4ae6aa179b3b282f7719ca2b39ecd25f50cb362b79dc672bbb419cf25b35ea4e32454ad2cf0ca6c957d42e73d0c6f2740dc672b33d536621ea5978abd23d39ae608c2e2f3d65272bce83a199996e81cc3f193ac1e08da4cf25d6bbc5e9b29796699dd7339489b7d7))
(pk 9 25 0xabc920ffc648d99a9c1cdb6277fb8c2f142ed0b37648ad2f12ec735f988a71b379d6d273f59f238ec63655e4bfc4b679a358c83648eb1225fe837454e6f3954865ef41c4ee37aeb97e0734c3258877bc05f57b9550691d944e457ab32fee8cb2328dc66b3d7705b65383c2de84e8947a7b18cbaeff9b1079202dfb6d0485fe6934e4be923f446dc8e4272dd135be48fd8d4fe789b43ba683a4deef79e37b4a92126ccbd8cbf69d34d3e5ae89bd2e8a47779bca75ce786ef34f3ffcce192e6c94563540dd31cdfe521f20c006e9855c4ba239df8fcd221a3559de47109eb3014647a4c3782b5872698e88451abdb207e5957ae55b5c42fa313944d6fbb199aa877cf2f1a4ff1966999d61cd188952d893c07ad25b5dde2f7136e31fd56db0a99b28becd12e0bdc6519055de0ab29f509a78c429705fdd937f9ddf9671938976e25b9423))))
(br 202
(br 74
(br 118
(pk 8 24 0x53955d6fd6b3d177e7388ffc95a36091e73cf0cd7e47ac37a169e7770de902b57c4ad68869bbe4d328b78970ada883f925e0c8a2f9a2441a87e368379fcbc444875138878433b9a7e47b9d21c1c5d879466ce2934971d037568b1880e2cc8ef529d5475f96681bf954fa46616454bb990d5b7f08ae68f709a934cebf9de347ee938ad5794ff241444aa6c8569a5ebc69f2f11448dd21d7aa70fd9bdd9205d2d76d4b557c181baf4691facba1637634ab0e2f80e66c972856fe9f88a4d3942af27ed58d6b1299d60b22efe0a256798da40f2bc9a634ff4f1799b3ce541553ba21dd5557deede4315a7f14960bf946f3c8d8c7ebbf)
(br 126
(pk 8 27 0x5435d178c444a66f163e22bf93ba0c22f3e63792c6a827741bc62c37911d053ce0e79f182b55df20c7ef28f1b08c6b323d1647e488bce15c88ea355e4abaec817bd5119f59729a08b3d4ef2f71f85ed6831aaabce1d11db0145fa48bbf036cc7e86af6492c058b2555a3425575e5e72c4ac76357829dc3a75b4da8158f4192aa92d5ef3ae83da6e6745061d358de72c58ad7364ad73409d750e514b82cbb3cc74e237db645ee08da4778b79b7)
(br 160
(pk 6 20 0x2fc7cfb4292e6f1be2f4392ddf4d86c74458fd1aaa558cb34cf04abc97095172d377e4dbac3f172243f66f3f91d70f5a5111)
(br 156
(pk 6 13 0x58b15864f39264c7ae88bcebf28dfbcd6ec051d0953280e41ba7113a3c6c1afcc9af3cd33)
(br 166
(pk 8 27 0x25efc4b772c4f42e43af2e65e49a36066b60cde5ff9c55192aa1be52ab3651c517ea2b3dcbcab14657b9f8661529abaac4659054c9657b8d8ce0e2c859e0ae4b338a590457c91f117f2abcf4a62f7b9ac1f197719f9c5322c6fc50a82ceb378158a3f2f10c2c36759bd94caa2c7e977e0a5f85e182ea62f8af732c82b542b1d21aec22eb61c8c8b8389bad652599bcc93b068538829dcbfe33b2f392939a61dc3b0ef7378ee7e648581badba1b245994950a3f117925e325687eee960f84b183937578f904775d128cc592d075cc3eade33bf540eac49de7db08f73e531bb860aab6fc27b99fa9613c29bc4b13a52e7f283ebf711dd56d32fc8bd32f04f230cb3cd)
(pk 8 28 0x144aaeab7aa180ab345555d6d92d5c4b7583391ab8c897afad01733158bd2ea244645b31594f248bba15e1d50dbce6d89509c755e9192e1cc915c91ed8241e661d192d4bc2f7aaa1b25bcebb04ba8b7e479924b89b29e2d450a8334d5cb5670c17512247eba824a855755339733882d568d190eb3a7599a2a6eb436f38337eca6f09c710157e4b80eca12e324e6f862f36ee8ac2b8ab322219ea69650faabdc4e4b07599e8bc146fdb0a3a557f141c0eef49619db1cd36ae2b434462b3ccde7001a0eaafd5ff18ad3f697cafd254794c574b42976b98bcad8b7b8ac3266178782594deaaf5a8b1fa4d429c7250741cd))))))
(br 118
(pk 8 29 0x1150d956f04ed791346cd53cfca8b18ba65d3ca0c6d7e3e5bb148319212479526efe1b22a0a92efad924272b448755b994ebf2afd6559a61df5bd067516bf147bc9467afac88efd544877c8a6ebd0869bd7d6bfa3dd178e695551c934857e6ff387b546c875ae4889b9845ca51cfd228efd55fdd5fc320ab2909ca58a8a0c4fbcbac3792f4a2c7e1957c550b86cdd41fad1e4522f390bcafe5ab94225625c939973795a951fdcb9843557309547bc4ce0f14fc82a56f388b246cb558ba683bdc96cc6a39d8c6d54bb04bdd5f3582cd3bf833882be48b82589375e89a33d4612a2aa1b992e12f909d73cec6a309534c7e33f2422ddbf796db251205aa99b6e1923dfdd3ad)
(br 126
(pk 8 26 0x10eb52b9bd055f0ea5a88e686719646aff15aadd145554c942ba8aa93814c3e2de74788a890ed91eaa4f8d67e262baaa1c4e3fca8318b2ba00d7e799b3fcfd0fee08fe9c63f7cd4eb50ea034105870149c9b3f3bb1f09ddde53bf5657c3ff1138d478701400cf37ece5ec679dcc42222547ab12aae61b55bcfc844e614c45fa9b89dee3f71cd872d050dd31cce31b57665508b310ab8afe496bf43b5cb3cc59ca3989da5a657c2e91962d3554444df996269bcbb21cb14743022ce6d0d5da55e595fa2d7494731f0eebae88aed5fed89bdfaf305e2cd3e2bca64c78d7e4848683649fe69de1cded89891fa01abe4abae89e34e947fd94412247a6b94e237cf5551f8b8450e4ef2d211bf089784c4f1613f7b7)
(br 158
(pk 8 29 0x33aa877bae897e5fbd8b77e52538bf46f867f125d8ce139a1a8eab360a04ff8ba42879b0177e96651d2242f5d2b994d4424c2e211915d987a842eefa0e2688c43570c5daa873295c3286e7856190dbfc4f6c572feac852e02a5e6366bdc1dd27d9942e19437f85e4ccc1791049dc3a972eedcd22891358cf2586c7592e77da6f4ef462e94d237b8afe52ea528ff54eab33837b6ff433315c89b56e8a9c33c52f254269171b70d942f25aa82acae9bfc274cc850c172469abd92e5)
(br 160
(pk 6 18 0x10068b194da2b8c84eb0bb36b4ad1b0fbccde45bb8163f663ee9c329f96416a7379dc9de7)
(br 166
(br 139
(pk 5 12 0x7cabb558ce1e25e92a93d690dac3f3444ecc7effbb8d6d31a6e20655d55747c3f2f)
(pk 9 25 0x665fc74e2ba0dd5655155e551934d23aac42ae336506c54966b0f84c3f42568c99465aa8a27c6f02cbcbb56bce8a56c3865990192ea8e43a58963e0a189ee7bc10d8624e2c870ca2b29163e36e1a6d144f9395a96ba4d865167a098f10c5756c587d364db444c15fe76575980f3f05bceba568d90a9a6caa1015cab1036b141de70cd0c3398ca3326c5465b9aac3f5719d51eaca2fc929a0a8a5ccaeefaa816ca399655e325fd075bb22f8d152369a1d395d91a42d51c5739e3645d995b7d73054dea73bb2a1605aa3817368425d56165747ae69617b4c0f3ce16d3740c828ffe877c906dfe2b298ac2acdfe64a9c596457260a13db07ecc3f148b3be9651c8b729c679aad36e3168e7917b6ae8f299314e37283debee6da2e09ae5ab5370cff2189f0fc585c45b329c557aace228e9b282335711c22f8d5af55595c4c149c201a98989c560e558cc74ae26596511707399361382f9c7a69dd055233244d5f79bcf736dabce22b056294f0ce7cba80dbcad446320ffce331b2f43f2873cad0707592650faaf6d0de7056e85ddb8b43211597aaa2a5))
(pk 8 23 0x32516e9874148b26f393666098f4d8abf5952a3b4d330fc3936eb0c9ad9b5d1374ea9f2ed992192f1f2c345d793704cd3989607c5b6d04059b17a3c2547357962458e8d88bcd38df81e4d9a41efd1a3797344c9741b6eb54e2fe312c23aa9549de732a0bdc324b8985d8b9b7e4597a51a25575a13795a03d0c303de8f5bc4b979a51653179c43286fd37a3f3418c367e20c89d7ef52b555090ce61cd2ae863b664b9e7a879991)))))))
(br 126
(pk 9 30 0x1b636cdb2b1be2f3592a0e17693d20f1e53165bafd1a3514747bb25b9cd5415911cfaf479fba4a49487f0f05d5ef4ab951455fde6b6112ab844d76a59ba45e480be97af28f27b1fcdbad0bcfcdb2b0f81f6e2884eb2ae25924f568ea58b578ba613a4b6ddd13eafa06517996412af4148c94fac969a2f2bbdd4c5b9621587f6147bbcfb74a4a6f52517fddc585c87fdb14f99ad5a3c85c97744071fbbd5b1eae30da9d31f0496592a78625829542e2f2e9f824b285798adbb16c9cd21b340ae9855073dc6c8f53159ef0a7bbac052274c2a3e0d82547409ad08be87fe41ffa8bdb847f1fa0187d4e75a0e092a38bc22165d8c35f7880063f37d9b5598b717d07289e8882374d9a3ceb254281f57776b73d424399596f5b16793327cd29612e2e461b334961f79c46bce9aea04365bb379d499b6a5919ba4faf940a220392c52052bbf27)
(br 123
(pk 7 28 0x8709786175882bcc94bfcd3334fc80a6ecf2d1067c48b38bac8f839e6460141f0f3378f943a063a3cc5a786799db8b73f6c4064e99f99f6ecd294ddfa3cf48dafad34c286c12f165bddf2e8a04d30ca6d5e44bb25b9281e13b622f90e9eb8922edca50713e593b27597c87e710c150a444bda91e07)
(br 136
(pk 8 21 0xce9e65bf8ad52b3e1c2f794bcb1e3aed4813f578567a4696438595e758f6291611c42a8b42abce79f5d924615db0f9b64b875e68d388fcbcb9a32d78fd85f91cf668cb5eae007db4b7bafe1917d0d5444a6bf69a0b332f6926cfa2234b4dc7994db860f3cfa44411c6419cd1b604c3b627140b4b2b17142f66b3194976a32a2cfc1cff31f7e2fcb314919594a1436db0fd2c2baf2e6a62d52c2cb9b31a61c56eb3490733877f023b313e2a142e1557de75afbb0fca0da1425e1e2c8b5736df4dbad21fc8bcb9a59c487111a8ac5e1605fb8e22fb53495c7cdb1966a5)
(br 116
(pk 9 29 0xad29f2798b351d1a813d229a4b7d2e79a8e6a7469a7e4f2f4b2679754cad4499c673ec1f9cc51d9d2899eb48beedc499b5e527a7968a9e19623f1cd4e8d34cfa67172d277c82d7f439e9131343eb4f92f0d3e55a2b9bf14893d5fc164f45b58efd3e7113c9e5ebce4b8894cad523ad12098f0ad5bdf07d5acea3cfa25e348ace5792d6259228db35dd95c710da988a3e3f1be6246a8b3d34a9478894cbce9a25df5fc160a2182b287ef39ea3c9e51115fc89aca87569d917cd8860a070ad4bbbc568fedccf339a7e51e45cd24d2f17cca339a6a445412987fc854b2758bd55ac440f82a240777c648a2fefb1f9f5a4254b1339a6a76690ebe8d358e7ab94f91ae6cb7f391203a3c96ef86fdcef08d7975def948f59787d2438493c4f4b3bd645d1557a09c4454e4f4582c12bf965ac20eef9bd5049c59a27d04fb57de24f47a2d7f7583f627d5f1714eb05a6e53553128f779585ff70fd7f4da3c4f94d438545f39f1905dc38722516453f5fdeea41d6452ed1175449ea4a8d4255d153a5dbf4e2a734c7e3182c5cb79778243658a4d7b92edc871be0389757854f5e5df754e53e761)
(pk 8 31 0x1a49343cf50e8d34ccc1d67236b42e58583e876930a354e2f1907c1d0b4382b75ac45d265f38176b3f1e7e78f05d74b766d22f22c15f48a3396950e68995e2fdd232ac99ce7c87157b84465de0e92e448dd80e3dd88fcd76a25de77b864258437c7e0aa70b87d5a36c655c156617d231459412ad0bbbd4ef702864898f06961517899c3aa75697d077989713a053ec5817eeb09cfa0ead7b99814321e0c3750e051be19221f56db9a487ef0592e30e555a698cbb6452a3c46579f916fa3e865fa0b34da20ab30f87d73f1e2a3a9ccc7fe72b4faba59552ef9d4f6fe45f0c3d82ad33479e6fe191fa04a27d0fad4ae8bcd)))))))))))))))
(br 114
(br 137
(br 116
(br 127
(pk 8 28 0x15f1e5dd56177e6be82ff1df5ea6c522cdc162218c52f21cf418ddc5956b937ff38cad7c26bf505939ce7aa13be53e27ac786a2957fbd2c3e92ab7f639b62ca9acea2b17ce70794d41569082cfaaaef816716947f1b5fdcf7bf884f7f5591c26914a3de73e4be352a82bfbdcc4495b22976f200bd3f70922ab4faff05bf43cf7aa3aab59a0e18ca6bfd0727c78cc835a4f41d1fe22aedf1c962934ad833e965e795d082bf122115b7b)
(br 165
(pk 7 18 0x637b04c6837571d6844c671d05f7b3e99eacd63b8abf884ae6b39cf7fcb2037ad3d60c82f6093586a3b1548560925e0dfd84958eb5fa1d1ecd4732b871e36720c4d234118dfa39e0aa46734cecd714ceffd796cef6f)
(pk 9 32 0x6b03c71e363a464b9d47b492933c6977b18ea395bf565df3c43df5a3b8a697d2b87b1ea43eee7c3139fef07ee92483750eb7b0eb5ddd09f79df4d0ad8dd22547714571d9255a753dafeefd5873ceff9e2b558afd5bd94a340f831dcec77934afa0948adea65d316bc0f73f92c96c81c79077a1ecf54913e7a8f8c40f2b33bbe4b9078c7613ed36ec52c96c31bebf418f4d5778d31a82e259d339ce26f55fcb6597887d4d3be842b0b3d2257c63f51faebddaeafa0e4bd27d7967452127b9a87cbaee0786afc416bf8d317bc412c716a8ca1ddd21672c954ac22b65d7a118f9b8d25689b87c19d6349b9179674dea1fefabc4f858e6ef24e3abb937af8515d1bf88b197c78a0e34455e8493422aefa3b8a7a8f39c6a5bff14af7d39a4ca27259082cf4b68f78b7846925fc2b2ebfa3dfeafd6fba47778254e572a38ea7fdd46a462a397692eff2222f2faaabbcfa593fded0703fc9c662559d9955f56bd0ef527b3d6447bfe4283a9cca13eeb2c8edee16124ebe5dc0b3dd5dbc75bc9ac3e4b9e8cead5be7af283964d30f1da466f25f8b3)))
(br 111
(br 115
(br 103
(pk 7 22 0x235d7df23aa8b6742ae61d3eff52db09dea27a9c3fa77dd4463cf7bf45a63be8e65f0aeacfdc9e4c6418773a5577deeb9ae50670abe054dc1dbaee7799ed4f779ca8ce7adcb79752e4691)
(pk 9 32 0x6d9d329c75fc2b526796dbd9e6e439b08f6ab6633634f5ce7573003b6167f0b845118d73639dce20b46aabd04ea95d6c5cbdbe891a15c63982d72e12d8f7547a23ad43182c88c22267446ca92e3182c73a70d32bd50d098fbdeb9c0c09663e8b5cf9b65b3b2061cfbd2491fe63af91fed8471e98cefc77ca77ba3ac7b55a7f736d3d241609388fcee8030ddc0fe75a3c630eb0b235cb1d5a709aeff2796f65cac911b9f36df4ba76663ee547a337ff78258e318e674d3cdb26711f9cfaac3719abe853bdf47d3f3881646131fc032155cb60df51d7ee79165999df71f944e2739dc64795cfbcf4a2713b93d725343630596cb961aa793c9f99d1ec75ce9d76167d41ebdd7ceefdc1bd53f87fd8fe7ab852323437cb1d8eb2373b74ff21436bde6552cd595f3e976a8ec735b2ec5ae6712354ece9bd5a055a93ce2af975f48bf72d9a386abc227606bb95d73818557fc6bdae9dd035cd165b0b488ceb3feb47692713a8c2ffa72ae747305ad4f47afa23ded231d874c2755386366169180c7b57cc28d53bdcf57bb1d0a326f48c76e7fd))
(br 157
(pk 7 25 0x6c564f64a3b4dc7d662c609a1380611de8922d568760240d2ea7172fa161b8167b54db00a0999f4644933af8f476547613ccd377ae9bc4faa80e7d6746364ac547804d0ea0688dc61eb930b3a712c88b11fa8b11dd505a3cde7a55665d73928945b8b5ff119aa8ec8b91abe1945fd075a69370b57)
(pk 9 35 0x791cf97cfa2c6f574ded0a76482a8e4b48dfe7d2d878bb4f03c7e5155a14d32daaabc97d89d3494dc8d19e7d288fc9ef77f9a6411ddb01fe249536cbf5a01f5be255f788c71ce81eee07945b13dbdce656d972e62d1e6830f093fc56b1c3c7eab5e557c63757b96d5502713e93de4b984b3ab2e77672b47319d51c1fde07dc9de05095385ea2ed3cb18e6e9aac3ada75f3e9e6e499736a1ecf24deb47eafc5e32b4734a3ad51d7235fc07f8976af9dd1ffe56930f7e4efde1341c6343fa6ed89cfa3c9448ffeb5e8f74e2edeefa09f9593f4faf13b23ee4ab3adab30afaa45abe46bd8cf42bf62a6e1d6f7ee1fc8eb47128bbc17e603c1b5a7d18d26bcc8f093ced4f74bafffe3dfa62f9dcf3eab32e4e33346a047e819dce315de1b95b0a82839723af8d52593e339155f5a248dc8be68513e91ccd7fab1e7bbe2944ee0d05b2aae675eab6591926e7a8b229eccf8d235fc7a95565b539a2591db08e11997c9e8ab96f)))
(br 106
(br 154
(pk 8 25 0x1d32d8755b57bbb1136df0d05793a7fe1456c973b99874da8a4c945b83a04274f3da6098eba6616b96bfbfdeeca926f19284ea0fe7be5be58a04274d311790eb1d9c038cf8e75819b5647702c58dad3e4632dd7f9e055fde7ddda4734cce07a297666f741c95b1934162d84a2c67bfc076380befda965f4144cf2203962698c6691b280c9cb41d02aa0eb39e2538e55f2776fa0e80e12798f3ca4719c3c4e87d055bab)
(pk 9 31 0x1031582cf8e935fd5615ad9167c23d4b36cde6769753bc34534be535fdf2bea8ef95aaafe7382de2c73de98bf9f6bddf78c1c552a95d785c1e6f5ab5cd622e325b6d892bcf452973741247229761ba09152c6b5e0dfbb3bd2435da1c6bc45fa35aa2bfbeb61bb0d25d4e8f8fbfe25a2a501473c7c9dee55bcd99648a3a87f6c23ba658e294bcf1308bea0e7718856e70f22fe8377a359ec03347490fcf769b1aa29d7779e7d3d6012885aef25b62f705b48b8562ca6e4547f09f17136d2c6b63d0b99f1c220ee949d2c67ac92c72a97db5846b3d7e8ad65da5a6037aa59297bd59633ebcd982e3ddaef15c78f4c7daf3ccc2f6a5796cf261efaa9a633b5164e52f740d12948acef338e9a6013cca6ac58cc7c9e7c4858fcb6dd4f33181b1ed13bd13d2e34bd3ac784cf7bb34f889515bc356d221f59d6cca9e41a3cf6dfe440a27cee318a3b9a86c9a613a913007bdfa7995e4df4277a455b1d5bc3c2da5479dc11ee84e282c3539f691e52def7178b))
(br 101
(br 115
(br 140
(pk 5 20 0x2fef4e7cccce5d8c68f5b18e61695de68a75a9c7e014082497)
(br 157
(pk 5 17 0x7a93bd207f0c6c4af2acf85a759ce717791ebb36ea9ad4e8a2b)
(br 167
(pk 6 25 0xabb2ebf8499e73ef951189db6d679cf1ec13427ad3b9ef9359fd8c073a93c73dca040a56976db2be7469aee97)
(pk 9 27 0x63a9d00bb1814017d41e9638147de33ac73e6320fb601450b4bbad1e99cea3ebb2123d490d35af3ce85cd3de319d616849b55d9a384a2807254bfaaccc028a177b1f4cf3d47be9afe1739f41d01abd0a6383e124ad501b2a063df995c2e3185a01ce8dbef7d1ee2a781372639cc92356944677b89991ace758b2d61700bcf3a8a1687b8e73eab3acd67118c02f3695dae4130200a2d50351d463c69e389ad6339f216ac4957a6971d6a28375257228b95ee9bcd0b54cd723a693a9a23924a0511ab4cc2e16a34fc8a4913a14ea8036977ae47eee278eb34d5a663f05cee37852e925e8ced1fbdee3b9cf8e7d75162eef7b9f78ce9dfc7a353b8098d5d408dde67d590b2378381d71ae4ee9e4e1ec6ee35fc2d42a2e907516a809a1ffca779adc2401e6c6077bdeb3886b8feaa7713a1fdce2946abc7ac6b84b18afab3518c70b884a83af41d3ac5af33bddf6fc883f93d9a688db6b9025f4f3d8eef8e63196c0502f31a6f9771fb409dc14f2f34294925ddabc74ea450d1eceb3ea236746327b4d6958f56ab927a5c3580557cacf9df65d073d925274e28144631809ab2eee2cbf4c24ea57adf01cfa93a88c6379e171d0271da59da7))))
(pk 9 26 0x2bdcfa9d65ca8e7583cef15b1abfc1d7241c25c6af0787748af77f213e35e7dcae48d289e1384e32d5e9f2b52ad6c60fe27c3de7b029f572319c4d673fa695bb10b9a424bbc14f75a1e693e9d32dbbe495d87d72ef3d9103d049456228524ae55475c08256a1a7939f77d56671598eab3470f5d9037277a787e7db2e0edaed82bf4c7b15fbd72851c99de674dac75efac6b7db68df2832db4835de296a3a75f048c613a7b0eaf8470c1c94963548cd6f57247fb83c249eb4ddc49b3e39fbf8aff92e7dda2cc0af49141d4e09791f9acd2e2ad6d93dee7747ae9ea5cef559ec1eb953bdca507479edccabab02a066506a34a5724f15ebb7b0e7fbc45f4ef813bda275db2b52e790936d567527c1c94abf713e1f2ee6606b8ab1bdfcab45c7502fe60665118f03ee61d5e4838bafe8f35129f41e5d834ea58db6e10e7f6c890766b9bd8b))
(br 110
(pk 8 30 0x7eebd4e20deaa07154e0dc9c774b3297f38c6fee19ddda7bcde3ebd5fa657fbdcb122d5353c475776629aaaf5da5529a1bae8c62b3c1e677bbe509d3d7f5d92ebbf4d2a8fb4a92d746307bcfbdc27453fad35cf2e4a38357778a9cded2aa2fb6962bf8fd3e53892f0714b15caac3646e0dd99c7ee239ffa39ee0f37bbcd655da655d7381f8ad35ee657b19b6a0b4713aab5d7f04e8a3b471b92cb11c994f6f47a947b3d8f1bc34b605)
(br 166
(br 95
(pk 6 20 0x1ed72359f67492ff4dc563f38a9f6c6982c20cc1c478cb9cf48aca4b0eb16e833ee30b3)
(br 86
(pk 9 31 0xacad0f0c8e6ff025ecf5727cb14377534cefa9419cfa0e88ca8e1f0266e7a1ddb966f693d27a2c097b2297c56afa9f6975176caa45ba69b476d9e8d3dbde1638a357f0a9cbbb6458b3d7ec28af848d54efd15864ba23b6cdb8b3d41dcf348a7c500d5f778d445ef9f44a9066e6f159df1ba0e6ded3d11768b8127a5dbc5a46aa7aa0c8a43c6a12a173d22ed41dcf36dcf9e2146ef13e9dc9cdb13abf1f5e05c120f0c89ebdce1f769eb306e826f1a8ad1e7382576c2e27789ea0e965caefb984ce83731a9db6a74bb5c85ab7cf5bbc41bdc7bc441e8ed66d3dc58924e699159c89adaee3bfb5e799c4a904b3fb43e02389ad7297258b936bdcf28a5accfee41cf515fe07bb915ec7b5457742ecf60cf58b3d4e33d4e85a7592e698047267201a283c721700986eb3ab9312e90738ed39f3be8314836d3d6b7da5ec834920fbd175b1a17483317b8bbbed279f819079e58d42a4691cfa2725c96b246bfc8d8b5b18be1d3a92cc2271cfdbdd87b6604ed709a6b25c4e4b459a4d21e53a121633587e9a493474ba2313eab69bdde4104bb8c714837388a127acde833abbc5c357a57dee67458b3c971392e3c12f143dde8f0b9cf748387c96f759f3)
(pk 8 26 0x1750a3abac3eefbccee3aebc7539f5586e80c3e29b7fe0ea5f8ba5ec35bddc8ad8d33ae6a812debf88558d55df3586ee98643a0cba9895203b75ec122e0dde852372c71e7e9c23179a141e6f3d5d5914b6cb19649c6573856b9f7caf51cfedc513aea143d9a2492795d5233ec5ab7e873e32f113aee9a8f5fc2e0cac8d6e7379e832a62c45c50ba6eba770fa3ca500c4fa068389ce72b1e6ca9d5fad1d0355b4d8a2b4b11aad45c53d61)))
(pk 7 25 0xe7d1eefdadb3abccb25fc1708e64abeed24a952bebe654eff59b83f23222b45d845db62fd7f0b6ccd48db5ad888e920f04d24bed3aabe9b9244183bd90753faef3e945e641f6270d52a8facd04d4fd332ec7a51852cdb34c6a7d3099da9a6e66f19d18ea9ad23bd8c483af2d945b66da9da376672c9f5164ad26f5cd053c664bf136a6e58c3e1b9641e523527)))))))
(br 127
(br 136
(br 103
(pk 8 21 0x1557e772f2dd8951bb344e7c5517df9f4cd5d5641a934c58efe6694a3b9a2f3756380937c568b4d96d908fbee1fc8c2bcd1fa0d4b7b96c9516d748f4bd43bb45fed2cab599a77829e77bc902278fc1e57f29ba191a825fc6557d2938dd4eb7f96d9db11d4712ec6a40a5aac68fdde779bb38e191b8e0d3e8006ce79ab235df520fcbd542ffd2583e166f9494924f5719cd6fec7afbb1fc5d68a486b652aae1bed2ce9eb7a85a31979d6661f878b705faf303d0dac670a3cd9e2c48f6d3c8b17bbdde1c5470751ace8e4679a675912fd4019252741eaabb7789bc116929991)
(pk 9 32 0x223e6682ae5fc37ea15df21f98ae925cc09c516db48ffd0341d028577c531679f25c6afe2bf4c85d7337d477fd0df04a092d7f57ccd94827afcc828b864dcf36645c0afead25a484b28b9d9ae5d0a815fdea6b714a2490d04452b5d0e70ad838dfd7e9a104b71652bf97f42b31aa518c66975613e4b42bbe83957f2a2da6b6cfc431f7a96de5aacd30451b940a0e8577c6e3cabbd55f0ef0ec7695782ab4b61f5fd1622865e0f2ef4e07edbd59aff7ea5259eb179763f18d0e869196d5f2b08bfc949629668712c342b6eab69086341c5621aa25f56919f6896e48dc736c3ef52bfa48bda429e7ebb9376d217195c0a777a99da50de71e40aaa2c6329c8978db18cb7953fd274ad5f7a9ad561ce33b8155eaa4f4b0d2aa18f2561fd58d4397ff338fbcf509d538d5a62caa1a5fd5506ac8d3ea92abbc375c9a5492ab89e47bea1ad8f526f73c62ecac238d4a4bfc5b5c391bbfd981609506aab1da5dceb558163a73824816716ef2902f59c4a78d0df6b0efe4f581357bcef40d6853043db1117e4fc77b92ff7))
(br 146
(br 185
(pk 8 31 0x34c68ee00bda189ead0a0fc1879cf9a6e1340281528d1ee9cee2c64d2ad26b3d79154e774599cbc2ff719c636607c5f5f99c57bc8cf3eb2458679dc778b337b2cf77e414c57966777dae11db6e30f8bfe57f2cc8e17bac8dff2ac128659da79e33da8224aa2318ceb6939f2885d5e8505d2bfcc44a0eb3f995434595b36c865e8374cbb7fa0a6494ca0d7bb778bdea11d0af38a1dfccbe3bed0fddecd4f6a29d8855b4467bd8c65db683c5e41b3639174e0d7f916b206c8e55b8bccb67594f1bfa4296d5e4557aed162dff9543487b54e247ab6641f995eda7726ebf33ce9b56cc7ff33a77f37b87)
(pk 9 27 0x18ef305ebc17b52133a9cab297945af7f86ef7251e295058ef75243f767fabd794e76bed04af7b7644f9fd3cd2c849b86f7cf32d8ca7bf6a42f9f0afefbdbfc1ab56d588cd6a45af05017af78a51aa052321437ba2b6bbcccef16293c4a3e631a2d9c74558edc8b145bfc2eaa592133ad4cd72622191c7adfb1a638ef55727104a3484ce52a75b1945e717e834a579456867ad4e431e1d6172cabf48cf877ea18241ec73447e2f492ecdb4e2486997daa475e50ba9c1e40806bd485e9629f3ab53447ecc62437cffbc22e953e24a1f83d9ce22045eef9b9b515cf9c4013f078b3d8c67e7c6791de238bbc7ddd81245f120c3bbc9bb324b6f995e4a2fe48adaf132a18b64e6717ca4f3c92f3eeeceb2cbfcee525b4a67160cffd05a970b9eb3b9463428915ded4f5999ecd3539d6716d7929e35de2fdc9fa84a7209266e0149af33cb4431b39164e75b4bfcf78653a50bd2cca3d99a9c62eec5ee7c8b8721d6cee14b2a6f725fbcc96bc522966b9512e5ee2e53a18f83))
(br 116
(br 98
(br 157
(pk 7 17 0x1c9060b38965cbc55fea4b444902cc64a8a547d89046531c786bde4547bc50233c02fd5d8630109d7767ac97557ec333159052d390d4e5dc39377d07d148a42f17e98d0e7897dde430b87f0c64238a5c5a4c9762b7ea1ccd14fff10f)
(pk 9 26 0x1df34467b1cfc3f8d3c9d6efbcf318a544b3064197c0732a82c79347ef9b2e0dcb7cafe58e3912f1a59a707c12a6a822fa9d5f5fc841be927eef4f3bfdd905f49b9882b4f5b2df3cb52ef86f56047c68dfca1d32513e90c196d56f588738bbc25501863fe110cc7c90e1e63fa4abbbe8121e23008250280ff8483f21af79061643ad9c26a791193c92254e7ca23d60124945c257a9f3c3cc5384cfbe2b2796ca5e7c828757ab20dde7740c68ae3181c83b175218d45f0f86e03660e1d4b62fd2c883f2faeed1a425baa418fceb46a3c1e0fa351e1bc15bb25c65318ea9e1d4afd31cc825f5fc833f1fbaf7960544d55a05483a7259f110dd4573a92aacc49a8c4a9588f5c092ef2c2f83f2791f0bca7f466aa53c12fb62795920aa8d526bf55686cd7d3c9d7c475ff1d5fd9566fa78ea1c97b89e21badb59fad88561130fe623bb8b62b10b97568d2882c0257814f3d380ccd8c3c9f0ff9d3c73f093c3f6e15e357ad54940a07924e4eaffef861e5abf679563961c988491bbf091aaa1f886aa642daf0fffb2340aa4efffdbe0dc0aff6b104e55c2b9249e0f8d359d3ff0074926addd78fe0cff0dca7cb07e0b6e00f56f252efbfcef16a4d208793c31c77dad))
(br 133
(pk 8 20 0x4c90414370eb3226f96863193304afd57f83770ab9cf0639f5efec73dc48d1f258ac3f4695ad62273a09c6818be3915bfb312a8adc402a90fc3f16d6b2a8186322835e74ce21b872c8d5286f3c7caf46853d31dc155cab0301de59acc7671cba8b7cea715544d1c5cea6ae29fe2bf4c58ce7f1eb84fa08c64b64a8e28281b5c37028f95a5f11555aaafbe1d50fa6f139d5e3a9c86e772c6dc73d6d7f)
(br 175
(pk 7 26 0x3ef566a5547d6aef8c424ac33a956dcb2e3292d95665ea432b06fe3fec7dc67364867705b4adc565be72c35af247f281e335db843552a70be5695787d6e5b6552329a83b284debeaa193d6e55ad21eb87ee106e522fff8d343ce8ebea06f55b16b4d933a37f2a3dcfcac27c6fbd6655941f148aff17d560f03c7c162b22d549d41cb69617c67ad1660c965b53a12a84f9ad491)
(pk 9 28 0x1bba715ff55ae49bc645350d665df1485a0e0f0d4acf22ba483c8779279fa6b140c6e30e8f1be0f19f9d52393380f56332220c9e3955a483d9b794525666f7ce3d71df213527fcce9eb4a4cb5fa8d32b54a590681a6efd551a86e0b1e9a486352ae4a2b77dafee2b8af5e622bcad7bd525aac16e36e15a7ac6309d27b88892e2a9d568438fa6398c55fea2b0dce11121bf86b15fb8892ce1215b38c45043e71d3cc86e5539c9c47cc9a9d311dfa70ab9c7dd8e7106a5546e053ab8d9d1ac50e7e3d738cc41f91956dc1ba67be08c6a473e82d9af15aa3c8b6e6254e3567533fe552b4aaafc683815ea2245ef917fc579b21f79f312e22b55dfe1f14ccbbe91d5e237f17faa3177c5722ff39ee335b4a651eb74a09f29f71cd952495b061d3855eef86ec9500ab58a6aa7115fd043eab252b14aabbf43e873888bc5df7761bbfd6e824ab67fb8d7f15874f8deb5b14547225b420dca7f955f16d284706fea08f555a8a07fd5135fdbbb52a1bba66a91957fd076badddf5fd96185306311148e43b35b994b64a4b59))))
(br 111
(pk 9 34 0x16a635a9eb0793c7f15ddf18bd32db39d070febea748c7baf21c1046433cad5b15c93c92c78a3f53b6cb7189f27d1f96f8fe8f7b2d43b4a88a3f437b33a9e2c7d676ac8a86c7fd116ab84be3ead4ee4f571ec7a93f14fd86c953995e2f2bc0cb9431e76b547727bd8622fc521d7906347b57ff0825f1fc5852a9dd4e0f225de8b179251ef52d72a4f0d3fd1555056cf763bfd6e7bb30b2aa08fc39c34ca06db53a0eab42959728528917bd9505a595606eab8ef68f2b85ab515bbdfa671c67b478760b33880f2b620f00fe8f779c5fbee24868574285a4f77a6ef76dc5068f7ab2b13e2b99e4563dbbc95598e9c52b807f01decaac27bfe9f85f0b1eb389fb8e4fb2e555aa08bc2d6382dfe9678aabbf256b4b23da3ce2738adde0f05bf4ff415740348cb27d004efb5aa438a06b3998661eb5f1227f8b5f75bd5458e1ef7916a1aff2f2d76caafa5b26eff7b1953e9ddecc4aabfd0333ad456cc15b32d4b7660daa8b5905bb5ab720cea8cf2da2d0c5ec9539c1bfa759442d38b1cce7afd42e599ef2a7757b6d0cb60d7fbccae624faad8f1fb4e672215a7ed)
(br 166
(br 81
(pk 9 30 0x1df39f6908e610dcf583dede7ddd89c296dc5a2a512c8c9629dee1bdd0a15ee7e2c374289e4a0f3086ec77b85d4c181f1cfa9afb91735f2389747c695e4b12f48fd9a272ec16b2e5e505c39e71e0b6358e7749188a485058d597dece12eccd875e0ab2fbd94b5ebe289e81a2b4b1deb0fef8e2a64379184e91a066dc5fb9ee74de60b18e94286ed35b670ac88667ab616b22c69b061b8fc6facb9dd2598c753c192d14cebf9dc3755abcbd6e458e3b77f6f62742948f5f99e74e1de2d793c73e7f0fca1f4a05f347cd6e011c9c2777b52a751c27c5252589d4a87cea3d7949e6733ce066dc2c060751258836548135ee0b638d1f3ab116bdfda48f629cefee4a62c71392d57bb7512855f4f1cfa0fedd9bdbb1a4d22fcf03c2cb7aa528d259ee2e3327116165dd78b77ac16ab57a06851392cb14599f895e756b24d46b385f1f5a34c57762f3d6a542f837967d3a99928ea7d7b718fb0a3a9cc33796f6993b9d473176faab33a93cb4957)
(br 91
(pk 8 21 0x2bcd654d32a382da51e469295b371cc56f4c1b9786c9f4c256e94f2bd8d6b23be72015be593edbe3955b6aef75746bcd569babcca490dd8e2f1f43e419a932eaf66959a72b4d255af8aefa9c574a591afcc99ab2b7e5204bd9fcd9a610dce73856f962f706aae2f6719eac2fd2a3df7c671f36cc22f39d32496bdfd5a3a185ed6e6891aceaf79837572bd947a8dd6e2fb42f339f51ef32c9d5ee32b34aedb4c8ac3a95b5483f4ad2da2f0de14f30b9e7e7a356e1f56b6bdcb78b166d5384765523249d572712ddb1cfd6e8b41db64a739eead8f27)
(pk 9 23 0x3565494161f5fd4e12cc5e57e462ec6f82cc6272599cd55a6613bc6abcb247df29a63fe54d34c625525569a663e4f2cb825a6a5c50c47b67b42f0dc67523998939dd34cab8ad3f3589cc4878ccfab20f67e70a716974da68dd8e2fa3adbb68ccea4f3eb6a15ec6b672c8dbb71efcfdc8d33dc875b756a04afaa7b42a47292f172963974cd6f77a86e99332297b69255c4a866f707419021fbc44beefdaa0f53955f49e45d1c0f6d7b2c83e2ba92ca58960ee7c2f7987775b7469b60e3d8f883a4a913907723bd78cd3294afa5892b25cab85eb7458d49eb93d63f8a5c9d47e4b9187f5a39f2297b581e6b291a96554d1249d5b7bc5b97abde65742bd473c587ff29842ba953abeb76d669ab6d7f107547e312164f1aa14ab6ef357decf71eff6f84f72736ac954abd35b985b60f8a2b9299de2275ca2a5848a5e7d23ab4dacc8377cbcdaef6d92988be45338b1d4c7adb7246af4b3bc525e4b14d525c52e72aa55737e6e08e77078e2098a31954f6565535229381e33f7bf4f68ff5013153d07459648b6698528ce3941ab44faf89c16594b17)))
(pk 7 19 0x9d553228b58c61d025a23cd255b061ac936aaf178f9ec1cd6e396ee217c68b733c3c3520cfcb3721ad395b1e13b4cb28141805e68d249eb1aa4e83dfa94597af359fbff4e47f88bd0e44872b4e2493f34b5a2d72a71147ed))))))
(br 112
(br 117
(br 136
(pk 7 26 0x35d3cbb77a3c7c2755e70a1cbfed86ae5e451c0a7d1ae94461d3d029f5729b2175d3846a73bbe2fbca06f579c502e830a4c5cedb7823a9c88cf0c11fd9d485b11daef213a48f6d037f65288c3e85047170471d3d14be91bd314726e7d5387ce17ebc82db75e29c5c1a1f3846f9d5faba547058b7238390a2269bccf47a9e4dfc85dbd290dcb9bcc2eec0ab9b3)
(br 146
(pk 8 18 0x538fdb135b482e4e2d86bb44c5dc11abd2545418b8b74e9e6d3d866919df956e1c48f4f88bad31a55ed34517c8293d79f8d75b320c48f6a29992e69a78d148e1c4cd742f9f3c3dc1ae89915299a48fd6da7905b60d2da1c2f1574170d3814ca3cd64e942d8bb39b5b74e3df8d78f5268b7b5bc289df34f9af7b13dbc1a6686f142ae4741ab3378953d1e1ac51ef68d68a1a432606d782fb7f89141a26ba4a5946924cd0e3f73)
(pk 9 35 0x672ade4c2cebfdea9ddeda6f095ee0cd6a74d31cacb874f402516c5fa31bc51e6f6d3e88f98cf143630cf5fd120d481ba52ad41d3285f31a42938629f4abd0e0b1a9bc23fe9baad5a7ada9714a6e7955d39855a8d491046f0bf2a72edae67788b46b36b5f6d4ef14dc2e99691fbfd84c31c5826d6b30b5de9b52e6f4f2b4f27a62411b4d6d9e70a58c6adb0c5f02afe0d208f938b3e24c3384f5274dc87073b2e9886f7fcf31d11b0c2453a4a5d156320ee78a41413f0cc374614a6f66330fa9fe6baaf13d29d474ddaeff35d9cde799390c9ba0eef78a7b6db4af777ae6f185b6b76b3eb97a93cf43e85454a79afecc4a4e3bb86bfff8cee956ce1efcd32fd3e89d5666a7c833c0c11b19a38d1cc239cf2abcf3fd9a2f6818997b06bfbeecdaffd7289fb02c693ca0cc9fcd4f0d5645af3588899a289934661d69db11fae898c668c30fc5c39e24de5385dc5de7785c4c452427da3bfca7946dc67134537a9c948a9e0db9891915b925b5dead3aafeba52675b)))
(br 145
(br 101
(pk 9 28 0x73fa9b4f64f2c1efeef8570a15c5195da8391ad3237bc6bf70e9072b3976897f15bd889b59c5e3b77cc43bfb7cce7e338cf3313d862b2adeecef3e577a3c7e6247c6857e78d63643a41efe7b1cfc6ad1138fd4316722e543f0d29af06afd77cf6eef5455fdc2ab0f91a1ee3de795b0ef34032b4bc3ad8fbbd444fd13ddc7cd880af3a7074345cc6bb94e5fa47394daf1020fc1bd53cce478b41f772aee41e0935b639a3eb35e445eb141f13d5e39654d7fa1f7f4134a689f6c45e4567117a1783eee83bcf5594afe0513ee18215afe6dd3619b6dd3c27572873b9681a0eab10377dcf14741e3ca476591ab348b05ee7ca1a71c32bde50345384f4ce87ea0353d02877911f332a86e703f778a7770d5606e97b81bf29e641c6e6b4c79b4c69fca8390b95433e5351d875df3139747a341ef2c9799930fe871145432b1a6beb41cfc71a72e70b8da3807f6684fc1ebccdf329c35ee3e68ef36e942f1d34a8222920f875f29c2ab2ca0eb187df3857b85e4aa57f13c5e6253b341f2f7eb63233dde4ac1f158937f7ac35bb3)
(br 109
(pk 8 21 0xb7692688bd743a2b250fa0c45f5b24a50af571bfe0de4ee81288fcff8f13de4243df3cb90abf84700a0eba862591e487b4fe37e129431ecb2f5fe44a07a67fbca04f7eb14ed89eceeeb1dd46e4ff28b59143e095c89fdd9ada27a949e5ecbc7af4d9262453d25309ec4efac8c681ff23ac9e7d6bbdd1f92796b110e8a7f4f619dd61d7ebc84525e92892a718dee8aba59049ad0f34f52ff33cdbc56c3b7)
(br 105
(pk 8 20 0x24d164874a3f770a8fe5f4e9a06e55643ad993e7874de105e8d9469a2831aff9145ed8a89ea8bb414619ea5224306b8fbc2228c38f63cee2d9c6766f7fc508ec4af7ff795edbcb9ae5e793b946359c33f9075e96311069dd88e57c3992fd253d5b3eb64bc9ea0fe60f7ebd69a52f32c62b08ec943835b43a70bb8eb24ae5b5eacd2da6eff438a06978f8441f6e0478a2f429241a33ffadc0bfd43ad)
(pk 9 28 0x20bd0ea0cde35159493de5f58f45f3b18abd074f0e834e753b8d0c7616acbb620f3b9eb0e7d359ea4f03425e88379a783c7eb2ed8ae50e314695856a23d6f1448a50e30d1abd2dd68410fa49d6af07fcbbb344e86ff35895e44e9b99ca8eef1bef707e1c39de4f9de1f353cbe9ef5a06dc905bc2764910fbc6036018fbd075e50cde7af6106f6bdfe3c93f99a3c684ea23d22cd1eb79e43c813cd788b25566f67f58a19eb5077938ddca2a7479789516dcfd3242786f70d1abcadd5e72ea50a17e2915ec87fe246e5d950d19c6f9f4d63f5c91be595378894d025faf50e139f40a11daebe140ca69c2857fb36be29ce5b43776b729e307e9c53f59e4ec3577da159a3944ee0907b8c94d67a831a06911d9e5ee7d478341e7a0291f33973d6d1dafecaadaddde7b59))))
(br 103
(br 105
(pk 8 25 0x3b1cbb31a91ad2f31abd5e8935e875e68339ff243adcef8c1dbbab50ada569b8c41dd08eecd444f87d9543bca6e72fae113b5c8f2eeaf378edeff83ce0f1ae6eef3d5622ad4df2461648ed046ab97e88ab4deb67f96e77ee74ddf3b970d0cee64c0ae5e21d79909bc5f3d3cdf42f0fe33ccec39fcd025b09d38537ff55abc6210f1b6c23928d37bdcf1e5d570311bfd9ae76ad4117d9251c42c213ed2356d43888fc8462189de8e2069e5f34309d79f189f557e59c2f993c634b9ff2ab2075d371aabdfe2264947335f4088d4ee976885ab635e8e21e0f971dc7751117a2e7b6af4138d6cde3f0bfcb83dea9baac51d9c57ed877dbf30d7cf3bfc6f95a59a1af2e3adb8639279f64ad9da5)
(br 81
(br 169
(pk 5 15 0x3599fc4f469a799b63e616bcf4dc7e691ede9119dc65e42dc885e2e5d6c4bdb86b73)
(br 209
(pk 7 24 0x6c4eab71762d13111d55bfe0b4b6f258d6ef73e94537d24359f1334d5ab2e5dbc5ee9b9f61cf4ff089d8a2f47bcb9f56e4f9211d2b9654700a350273e24aa1c75a37c4bb15bdc637eac1fc6a6b1f85a9e126195a8d1179f883d67c1a11c759396c2d132174bdd6edb1d828eb12d9f1a9d74705a512f)
(pk 9 28 0x26c85b38c471f09fa726467887a3ca667775a7b3cfff823ab5d64b858fcff921bcc283ead25c1efb96f35e3fc4737c79eb3c33f9b2a72fece5ebd5a71ab5953df91ebe59262b92f8b92fec433c92895bddb62093c87ba8c94f57bcfbc96cc9caa19a2b917d8433c32236c7caf27f1a1bfce9a55c96c4ffd189d84f1f7ce91a89e943bf116eb4c966738cfa68779a2f2b4b3f0c776e2ed9244776695a12220fdb3255ecd78956752797de7a0cee8d11426690277d2d1c77c92883f973f1b65f19c889ef4e136f255e50ad88fdfa7777317adc563bfca4c7a8c2435e9e357f8885b81795b9443a61ab3c5e13878f79a1453c14220fd3411c4e7b2b68e6683de4f56e317708b245f1db471477fbdc3e13a86d70881ab988e5664828c59c67693badc7e5695889303aced881eee1a9be0d135ccd7c90372540fff09d6687b6999dfec909d9f3103e19fe476c9bbdd0c56ff4036604d78878df130b502e9be57b9ec92b3e68a3ca2b03fcadc41fd3c7a774dd98ce440f72ffe0ebc572b7308df27ed923336c5fa7083c3be33d5be681aff2d8bb7b863d5b8b60ae5de49cf179d1f2a63)))
(pk 9 27 0xfc6ad2ad210d7bd9a37cfcde1d8e9d9e80608e3e9e6d64a89faefdc3e11c09adb049bceb44637d0ecd7898c2d8ed5e053d8631d326b44ad1214fab0c6f4850f815a39edac3da7b97ff369a49a0c2b3f7709910ecf171888993dc487e1f04e483e6a770fe1cfa116984475de696df232ab63f7b87ce755a18beff1325ad2b0edacb9bd6704f2a425b1a8c59af73d83aee114a8509a787c2b830990bdd0a0d2dbfeb4189de49951337fa86ad63bf2e2d077d708e85319bc35de476af2b189dd9d957a88fe85789acf6b779e6f3f3d7a6a6e0b7cabccbee9889e929bda69b96c95279ea4ded030d7366158fec9214d43e39f654ee51379e9ac27cd9851acde77534c7f13425bbd5795372c62b1d4fcbe0dfca9953d439ac12537be35669dd00d374298c7ae574d0ff180585654def71247c5f1bded73e5d98de7a8f5e72a78b7844fc09876703decb71ad06d3957707d9566331d932f081b844f851152a6f1d87ccaadf1929ce7a0d27)))
(br 152
(br 40
(pk 8 23 0xf70c49afeff2dee83bedf26321b580e1b194f0442ef53a1e2201de8f5e43969b9d9eab5fd054a8e61331af2af2425295e3baff27bdd4e595b38ccec9211d09965fff58b6fac9c0f38fc897eb2caff326488bb1901947f039630cd10e9a6b92269cf01d5eba5913ab3b14a87bcba6fac627ac90e9d655acb30d4fad0d0915ba1c4e21664f3d7c6a77f08ea7a1d26212557b5df58490e22d60ecddee27c3fd8f4e4fd9acfeda2b2ab19cd1bf8ba1eda43091321479e93c3a7626e4a83c6059597fbaab6d36d0bddaf92213d7bf3)
(br 47
(pk 7 20 0x2af4932ec6fbcadceedb09f79ee6252aa23acdc3533992d89c59423318f34353125b9321da254113bbc85e9c4b3abd560b697a1d088b5b1413445652a22db9255f908fe8f529e6ccce99db8678f215be6dd)
(pk 9 28 0x934c6bc442392a954f2afe3f7a87d377fbdcda859ad701e426f99cf5fdee15932523f36e9b49c22351590cc8275e66a794d34becf2795d31a99ca4769b9adc6b2252bceeac1ab2444ade44e82114a0f66a6577cf9c63fdd5e6bfba6f3e7607a10fb242bf7267bcf4facf5659a5b8b2b7b49e503edcb6a42093bbdeb0deecd6d3507732d607b24f5e6bcdb06dff70bb5fabf90b2af72936acb4a7adc7a1ed8b350c443e79ead0f9d6af1ab4b3445296e25f33b34779fab27233fc8193cf592f98fc4b56b71d55a222b2ed08cebd117fac84cee7aff29f248c1d52597ffb8e3ff03dd77599ec263fb2613772b139c6cc0f33cd61ded0981c13f2ff312bdb5e96e811dbf4a2d8aacf55a840f19e3da565d4e6b5b8afcc7adab62e8c59c26b1909ec563ab3693454eda272223fcc27222b1bb1dc96bc355b03edc07d6bbf499d0c49ed1289ae94e1eb73b3fcb6da7ae9dc84dc6d30989c94ceafeb076f5fda00d65c7ea735874873411822d98b353729fdc3b42214a4f38ca59889ab611dd334d9517de68187defb4f3d7c9c7f)))
(br 61
(br 159
(pk 8 18 0x99a98c31b319b584f48cf84d099daf28c4a883411d284c88ef044a7541bdcce709dccc9c26a769ad7309459dd1ceb9d4184c88773643e5136c35689f7abfc23929049d072b1ac63990ac9e4d6ecef9e5b2bc4c3cce6134d352dcbc2782992dc4cb758d98055b13c9198cc9f2e41331319a8a04d64a99b98761399e046aa72ca0e4a13c11659bc8ce65a3b971293ab3f)
(pk 9 38 0x36f98fd927a6f1eb2acd1ca15c9ac4f1acce839dc1eef55b6270f989e7e655e9314486dc6941099fa79adb11053f2a0f379b50fb84eb46d3d7a9afcc23b5c4495fe1f378fc4a4e6a3099d72423512dbab595778c6798687e645122d2d1d072919eb99fb388d43f4e214bbd43a8166845bcbb674d6ef04b68e5066764bdcf44e187be6265e131669cd635253383db13d13dbc3a3943665b076992ec12cd693b93c3ef73a948632720978decfcd5a336b0adc57947fe21f8eb12d387ca8ed89dcf59b48aca7168e4b60f1789fe28669b719b782b169e89b48bc89a4b70f8eed36555a867e23b7f42c96366274c93241e7c2a4994a2573eda1eac8961509935e278f599326e4a53a78476b84cbdfe6549cde82432193cc987494e8699211c26ac67af513401928c50d95664dffcd2e7c31da074c4ec4b5e251dddf1a821d1d99283e6561defe5ece1b50cef8d73e4daeff3789c5e5211d04cddd9073359730925b51a0fb726e4b324cbdc4f49c6591e10d175359d9fa79f5a852cb24d667469dd8084c96bcd3cbd5911ab45a14ed131dbb9ff9))
(br 68
(br 140
(pk 7 35 0xeea7261dead890e97558fc5da8acbbcc0292f146ae41e6766ef359e6de24d68746fd20af4938cdd437dd7a3364ebabc525e72fb47527ab5ee84f735f26fe349ea92610ebaa79b9460c5ebf875e6755ca3d5a6f99)
(pk 9 24 0xe7cee3569a11da3aea6ed733afe13e32887c444f69178406cef51ee8bd7f3babd93e40dad113dc14b9008f49eeead1126518d20ef7538740adb1ac9a90c4ecf719c35a393c0d42af29c994d582ff2870b476ab3793d4e2b993dc9cab3ba3d1a79379eb135c8fd1ba5926b26f5af17b9e8821e8483a6ef1fd04e35323bcd1927af2ad6c74bf6e93244ab68e6b2ae65faf75d874a3cc1cb2ba7ff9830149892d13a6d6c920f5a1253c0e792f3cfba883f2053f6753f3fc5a7fb393ca02b91888c6944decc83a0883877e8fdbb9c565e9c774b86af4823a3307c3b4c66754f951dd0ed653b6e8e107e598055616beb47b49ad9a3b178366482a26b8ee759c4a28d5bb00924529924964767a632352e41439a692b1443fb5de20d25faf2c925e9d3c2cbce8ea54d1f6c5e0d19e64a552e406d16693739f7bb34ce2f6636bb81b006993d6f27500fca34bb8e8eee7256c5fb74673d0b402fd3f68f6f3c8139a0d3799c673b0ec5e1e37bd0ac9c66cd43e27899d4e0d6d8ec4e05f7b49e2940dda21053d648cc991f3))
(br 159
(pk 9 31 0x1ee167dda69db6538faf2abd5a6b1113deee34d9297fa6ef51889ed7b47fb35119db8a7097bb4759f00fe9b8df41c839ae7469b4eb61be9426f458c45b494d64e09a7f78633596c1b321a57634ca25eb9adddcc2000f24b98c4b6d1c2fdaf59cef6b3e517b30bff400b476722334b747ff1b6dee6d9787ea7079d445a43e67719eaac983166daa7e5ce3c919a88cc6656d77fc310f689869b66d4f3a834b6517fb59ee4e4dc624acacbb6d26bccee3ae9c1a7a3be484d9cd613751affc276e1cfa9dcb9656ee327a4e5dc64e6dd79075111432dc1165cee7e17c13d21911ddad119d89e569fb5ceb137fb6cf4d67ad047a4e28912da505e664c3e1e17f944f53708e17ed20fae5382cd67a11de64f695787d0529b59cb6289d8949e6c9ee26d22279b3bfd0c974704ecd6e2f5796c1a3b3ab6da44664e5db4fd865cddcf5923b3a9b6e5d0dffee430d20c62d73d112c55a86b6336b9d4b6228704efae686316b993fdb897fbc96451d32ce3be8e7f9fe620daf20e7526339a546acfd6d9d62211514b77bb)
(pk 7 18 0x178ce1afbc31ed5917bcd9c62ab697ebdba1676d39fef7f523ccea7424f0bc8609057f06a9ef44f3d3a9ac3ed2ee1d7ccede7adc2fab26295d6f1df3715cc89c42827a27134a79a142f98b5c5e79fe3776ff5bb3))))))))
(br 117
(br 136
(br 104
(pk 7 21 0x3fc6ec7ba82db2524a460552a70837b98e274dfd87c96db6db98fe29d33d01768e437852269029f720bc79737f99e9c02a7ae6bcb902aa976db5399cf55e444aba27ed56ae6c219efeca7aa26b91130f78cedab97786e056f)
(br 105
(pk 8 29 0x5d9c45de12a96633b9d7e3ead89a0edb0e737b6294d267bf6d8dfe467ad1cba65fc199f4af85de23f8472da08be172892b6cde5239ab8a598567945d41bdc8a422b6fb0cef14b3168f95499c50b611af67612a92c4d732d89f579d6db3ab4a0c29fa8745da6d4508e6c45c2df7debbc5bb9415f999bc6f6d17ccd7e8d3d833e97eea1b2f2e9e39de6f1179acfb2a571a87c967782c58deb066e29ae725189250acf5b8620b38e4bb1f8be1ba9579c637f6aa5358e058b76c4d98675b3a66534dea26398fe7ccdb50c94e75517d0af333b6de8c77ada0b17ff)
(br 115
(pk 6 32 0x26ce9acfac709dc92efd24bccf31d38aac5f4f41cce80d1194502bfb2ad72b87d54de1b211d0cccf5ff)
(pk 9 31 0x6f24abc2d0d934425861cf66af8548ddf0defefeda4f4ce255b2edde3503791de5e7d0eef5be7dbf8372dd797c2e11c3545b4a69bdf33867a839d66fbf639fa9e4382430dc9efd08e0569a82759d9059eb2aaf1abbd547c02826f58355bcbbf2fd9cfaeffcaaa0d8d388b4a0c344d1eb0c7cf2eb24df90c5fc18ddbc99d8fe9b227d5d56b91b2118199d4f79a15dfaf3e5fec5395d8ead3339e1a521a0998b877930dc2d3ad0ea741088edf92bcf9444a2e4f21b33d219e85d047e4608ae55ddf40b7a912805bf66e9bcd54ce79d5a0e1f15efe69ef77c37e15739b8709cda6bbcdea54263742bbeb9ed8dfae290bf8ba55505e9cb99b97fd2764b96f1a86e3d58c83ef2ed04efdb06ecd5ddf42ff89e38d78a6e4bb131cbbed75cd5f4b1df52b9b09fe088cfef08dbe7793dc5e742a91c957d33a957ae20636b48d36c97fe77df94aa543ff625296daad029e55f9e7fe9225610858d91c72efb5ceacaa1d8edb2fe7941479f7a19d46fbe875ed88bfda4494ab616de928d1abb909e00b88fc2e818d1e752ffef5c90b56753ef92e497bb129d61aad9e7261f33b9c5))))
(br 146
(br 115
(pk 8 21 0xf28d0bf7220fd5240552af83a77f57d649c98b354f3eec8733ad85f2900e83945a4e2cec3378dcfd43b8481ed8b61bd7957ae21d9dcc07fcc7945b69b8b36a6f2d7f55e5aad89a1ee8ce11fbe77d5e3a7f65b04a1dd37977d730fc51486e2dc1abc83f2838e631a34f4590d4be6ba6e371636243516c6ffd8e68a288b99a78094f6f1bda6e4f27eaaa34df4f0cf54339c5375ae7177cb61f6db49074f1e693f73ae992e4dec13d79371c2238fa28f6375d20e4f0df6c8a2d36cb6defd2e63c1f48f5c49558709c98b76a1ccabb5590d)
(pk 8 25 0x4084bb17b0bb8d0d4b1f4e0a1485f307ce6f641ed827a4df0745c7a9469e992bcd0b0c7b1cc6b86350bbbec7073e985dfa9e31dec7baf3450c92d8c6a914926d4f56719c8d83796efb8795b6e0fe38615a68cfb98a1e8bafde2b5ba31ded7564132e5ed1ba5b651339250ee610af458bbeb7c2ea6295ece591fa3d55bc27bdaedfc28bdd38b28d33b2357d6a8718ce104bf45991c5f25832e5ade61d1ed1e6ba713e2bc8b2ce5cdd7588f1fc6bf459b9b475fd6af2f2c8685a755a48ce5924b7b31020ddec7ee2574ab8602dc89eb9f2cd3e2495a944491704720ca3b38a2afb2e3db7b478a5953ad9730df5bef6492d89b470d))
(br 116
(pk 9 30 0x2b4830dfc89f789fdc0c89e9b59e7af7c1bbfb227f7ae74cca9cdfd86e0f875e779f17ffebc8d24d67eecef7f7c4b4d1637f61b8df69858c8d835eeec37ab39e06f1a0a34d826a2bf5efedf28e64c7b028474d1ef5c7ad6339e69a4f80b36576187b398be1b9cf44db732a017d6be247f53500beb5e58c86e7111951ae92c679f4d21f78f87e31adffc1be6aeb3a6f157c6a863da18cf40aad25e59f4cf04d2ef19e37d05374b5239d050cee5b4a506b8d7b17600d5a77d75d6307f1cff7ff9dfa69cf1a6c391813b6f8fc2a50352a1f5d1ce35fe2fafe3d416df5380e3da1bfbef92c8e3df76397964699d04c33d48c95643dbfde634957f5be79d6459ba41bd796a7f3e23565cf0ea49fd949ec955a5be07751fefc202b2a9b9d47b2fb5c86afbfc3e47f78dcef81c18a4f6a557f1ec1472c8377c8c7b89a0fd0d4afe7d7caa721f7b9e24a5570972243ef57ceb78dbb305f57a95d39d057f06b9d39028f76e255920f7ccede5b)
(br 101
(pk 9 29 0x5a8ad520fc29f47b0cf3dbae67b8a432b49d2eaf05ee42c7a4f43afd2baaafe590b1c53dc734c36df92e4f4e2bab55cd9c1384f8e417afd5cc51b8f59a686caaac9645177ec38f63c42c50ef783a34d58c63eda9cfa461ae747e3d93e273585c17259f2c1339f41db5138df358b6941af6292e9e09c82b735a5cb9b52534c38abfaebbcb27b55223d98f0e9cc70c73f7e9aceb579eb4f5d18c27e3afe3911237c8269723a7ebc9a7e7e73da4d0f5ee0da3a230e804725abe91b92a2259ff304aff9d1eb8ed13ce198eb524db9e6b7468b424f9a738573fec0cf4968ffd9c4b51d63aad734b8bb793d631bd5950b47ea77e824ecf1cd0d733857486971ef1c6c9ea1b96d7357aea1b1d9c8721d25728f791c235ad412b92d8d70196b8e8131df4df56903fbe53f1e5c204d2d98c3faf06b58d7f39d035b87e3737d36463479d67ac459d1cfa621437e9d382ef470f861474c747dcc5686347fca5b2146ec7355cde9364c48691199df3989523c8d56e8785312b9abe41ebce747888bba740c83c7016fe42da94e1b950759d0fee6b974ca55f549c493dbc9e86c9c280cceab5c8bed)
(br 104
(pk 0 0 0x0)
(br 113
(pk 4 10 0xbf15487cea27d076baa964aea7)
(br 71
(pk 7 25 0xf3ff985ae3574c733c4617aab5bba6afaca64e76d87da55e37892cc2e273448dff5387c2ec75fc6a1bbfdb68d7af52e5ec023f378f7735396a3bb47b233cd7adc53bd9eae6275a99dd4356d5b1edde9b9cfb627adb1a89d6a6742d6c30c2cd4ef387ceca64b6af7fa5)
(br 91
(pk 9 28 0x248026c5259a0d1a8f288241673e6f63ae6379a9c47ac19ef48c2675a451f3f84deb539fda48eeec6dda914691ac7ff0378ba4db33b3e7785cd60b7f87d6c37cd4752c754c761096d58ede7f8757f551ccc35e1cccd54b66f7f08dfeac7da368bb77b4c39d476c5738e8f78bcc44deaf7b10eef35ae5b14dcdef15fccf8eba454a85b9bd1e889bdfe2edff14b98d255cd6e5b4cb6c9c5a88a4ae6b9a710a2e02aa92b5d996d7f19e6883ffea70da0a7acc4be9aa55371a85d05d33e9294bdab8d1f1c6eda173d516ddea39b679491d2bd9cf02f6c7dba814c96f543a63add8419e4bfe2faac3a99f3ed72dd5611dfd924ea68a951cd135fe6f0b874e792f762936d3d79b62262f99b4f43ad2588e555b6d77f986fe6d117471ca9d8d798fd32aa6155afea767174cf1a82b737bccdac24ab23e81b18dcb13eed573473e84737b5d1e3f53afe996d965549c2785176ab35adda69ebd4575b939c2f136adff4a7ef2356f14b76f113a2a3cf57252de379acf4cef147aaf98c2959f9)
(pk 7 22 0xf998a66e7ed7ce7cbb75923ab654ea3d1713923b98a351d52327c457b278fedc759ed845d9957a3a9c95c66168f139747c670292292be9bbd985bc65599774e22b0abcae6753ae76c2ee2eba64f387c4e61aa3d297889c6fba66f48db6b20fb15497615b6d75fc6f91964aea705a65286786e1aded84d15389c943eb90e99cb2aa574ce9)))))))))
(br 152
(br 67
(br 126
(pk 9 35 0x1e11595fbd5321d8773270a0edb638d43ef51cd7f0d0ae32aa919f9f1ebd8cd2c33222e5d3340ddd8e8d2f528eeff40d7ee342a66bc7b310ecf56c113b4221257abbfce4317c9c3b33f7089981e9673afd0a594302b6d3273e27776427b19c8e0c220f3d7bd6808d982cee935e670b5c5f0b1a0f558feeece174ffb718aab6e3f721549eb030d3f3de6b241deffe2d9ec7d238aaf708eac7bb31139873fea3dde58d6f745b2c9d8b1bcf8231da4652092adbbcf6c5b06a633304e9a19bd9dda54ed52c8f644db698cd4863ba27c1c3a1396ced232b199b77509df2da0c7741dd7fb8d0a5267725cd7ed0ccf733abb55c5b18fb9ea3c2ef2f3e37ce174c5f1cdeaef909a6fdda7bb9f48ed2689df3b3bd49e7a584ff71daef98bb55042ef77a92eadae6d0bf182eae5d2b912ea52ec30eddf6685c9)
(br 154
(pk 8 28 0x2284f05921893de577cf74c84af2b2ea92ec8e9910b1507669490a59b4d60ff75fcf3dd9b56427c9aa55ecf07b1d4e3525215d2be0bd90b562bebc3e5295a6a07df4174d4aabe13abfad40a77f8d071a92deeaaff19e593b082cd0afdd7442f662abf3d03295fddd8efcf954553bd34b55fd0cfff5ba2b20e3c2b5d52595397476aae340cb28a94aa4e3583e64c721f71ac83928a094f36a2bdad8eb1d875b4ab422c848883d067538f24a59845e332548752c457f2dbdd0dea2774c1612e4a16e9ec85321ae2a9c9f046b759e5fe091392c5caa55f7da1ea964b357)
(br 175
(pk 9 25 0x3cf1b6213e7b7f6449d638d5fc9dc7aea5dc78a1fdb965071d6c748e86771be79cea91988b1ab86fa199e3d73c79f8c3ce147b31e40e87795069183c4f4b0beef14f60b0b48941d4f5e33ab14958838a4f41d6c575d3ae64b7437baea9f34f716f5f2f2fbb5c3eefaad7f17fb7feceb6671a58a5ceba5bac8eacd8f106ebfe55c0c7ab77e5d33bb6770e98941d5f48cdb07e549699058adee5966a138c42cd561d2979abcb67a8a45bbb577fdaed24f2974dee6546aff2ddf8240a0795995a710eec1c87c67fabea844f4b6b22661f9c0f57a9c122b79c0c7aafda2c686843ad79ea58abe76635efd32db1effbce6b3deac04f9d53dd5edb5d81932b74a9d8a5b63ceab6c963bba8d4e7d0348e28effd897dd9ebb43179a464f63b315aad7f115df338cf7f6da2b3af99d90ab627d7876843cf635ee24af576d3a8ec5fceffb15fc86b0719caea4bf4b3cf8536b31fe1e83bbddc9)
(br 210
(pk 8 25 0x3a677c217b539ac44f4e70d23692e965eeaa051d6dc47f4d9796a54ce7636eeed0b28477e7cf30a2142873664b6db5c4e4a675abcf876290ccc768508c7b2477767675b6a15756a4f5bf98f7bfa2bce48338586ae214ceadf2f541c4edac952a7b3d27d79b4ccbfc387d6aad0b88b260666f3a09d92c85ee2fad554876c6708e6f3e776f666bac1dc32b2bc755a1238676eec88f6d3ea5787d549473431113a0714afc934a2a0a46eecea89a39abdf886639db3514c9da57324e6b75add2fc9d1341208c233244d426df53d9648ac9855b)
(pk 9 26 0x450b46787503429657f433456a6b33876b6525795b343af48898c5fd5c52eacc39697e949dc7add6dcff2100a1a0d1ed2bf8acb2523b33006dfc844bf0f34c2c00f91720f68aff2cb68a7283aab6c16af4334dc48b6eaf3cd13136e062f9fe0f7ab496d7ecaa0e7740db77f2b5e4ac01cd16f695e5b52579d8b657bbc299e4864859d627d6c84af5ab49dbc992a45593618b6447922d9dafdea43148fcd3319cc97aad8b8f392da796ead263a95a8b70c16d78b27645bff3c695b6d058b7b6cd0afc8b7148b0cccd4cd5a9a6295e2e8f4b08fff35e6889d6f73ab5d5486d71ac53febcf5521717c430a66ae6399bf59a176db7c707bdde495b691dddb4b34fdb7086dd75dc773510edc5ccdff10bca1bbb3b8255b14425f0ce2ab8eb4e5ba95785fd5fb711669ea3c8f75b32b8ccdf1d515acb752d247ffabc165bbf198bb7e0fb7428896cadecf266429f9d16a59f22662135d51e689dc164be3b516921e53ba3c630018059c224393754e3adb8248bc64ff3)))))
(br 87
(br 160
(pk 8 26 0x3b665d0a744804b16382c1eea767580b75efbf1fa04d79efc5675b6cb6ef92e28524b3b1702fe7ff19ac85b39f7ef3b847155b485c161f82c1e59eff53f6e98c0734de6a75324a260b57c4eaaf50bbbd6a5d01225f87e3b7ea273422badfbcef62914bf5992d56318ad7f253db6c16272d8237f85eb4bbb50a34dc49989ce27585d4aafc941e851302e636d99911dfd603dd4ee31acb9a6f390c5c9ea72538d2d322702e7366779c4f77f10ccf77afffcf38ee2e0b668ac4eff8513d7f56fac82664c0b79da3a4700afefac01ff3b31d4e82c2eb2457f9655a5973b006eb493f6f9)
(br 110
(pk 8 32 0x5fd7273917cabdaef73d09e4b1fd953bd0b54e989a9c075582da46307a18ba64963315f0d9a699628f333a7ae28ea55fb7edb33ad44ee99a67dda092858d0c63e982d4e4ab90bbd96c19eb99b5eb58344d6da467389cf20948cb6f3e1b962fea649d7045b4f8a64a557c829664a1abf7f2ef999b325d85ffbfb5de567c7ea718d5e1757ce7a1825b60569a9196dc63dc517c4e4348d4e4f5a9edff0a5fccaa92c67ee45826a1c3fe91a47257ea08d40a3125bc9fac1183d8a45c628e73dee4b0b6f6e93e1093b96338619c3e98dd83affdd047e45f55527199ed)
(br 180
(pk 7 16 0x165e92b5d7f40dfe13c2b8c176a86cd129147a05fa77ba779de761e164edb4173bdd251329c630780bfc2223b6633aa0ec084e17eb0250e867af61ac1f754e99258c62766aec1d848883dc433ef4f3fc4f000fbd9b6a0847251105e2882b190ecdb77457b3974cfabc9)
(br 210
(pk 8 27 0x1d343076efc334c0733df974e6f3e7652331d4e4f5fa462299138992bdcf62b59002767bda7b898ec231b4e9bac76b23db9569d59ad5a390d144cec024f569c222aa4a433d8b7e0b04ae496671761eba65b44f5e0da7ad391d650dee7b44d52ab51ece666ad5ffd674d0c767bbfa06796d8519adb4a5d86bf8e6f3e81aab6b5cfad9bdd1724da7b5a89d0c8a27263b14953b1c83baf752bf24eb3b2e250554ce1dfba6496819eefc3b5902d2ad84f7d7df3353a953ac6ed018ba8a6b3ad549f7e13672fefeb90b92a644f5e42e690bb4b981b891d)
(pk 9 30 0x2292698933b8dea35411f82c631c736fc7313a061fc29175cbf13a9c446305d520a9077fc2af7c5691118c1ecd5d8e2943383c2f26bfc4e821ddca58ef259a26740aaafe76b9385fa0b2edae528342e483b27f58160136fd54efbfcbe81c9a2c63abf858efc0ef3e66b12478e5b6c1cb16a148ae78ffcd4a2ac5d77e91e5666c338d9ee8a664baff64ed0997e2c42cecf3c51d7f5ea7b2ffeb1d7348a2bb924622678762ef5c4fb43b5914bfc56267fc51d8b3e97bef53d9559b7eaf846042bb93bf0cefb1d5a525db940681bfc3baf9eefe5993462458c7ab444afda97f33c89076ec92db515cf2fea967bc7b4f0cf324aca5c68a13398ab924ae3430b6d2fc751cf8656aaa55c49558e1601de9a6dc84befc09d97ef67f9934eda7ac743ab5556a4abffacff4796ec8aa847408007a4ea43b527fe967cf703ff19d4731bb2cb5db65ddaca8f604b5cd255c847ce79f0e58ad07bf9ef5481bfddf7b9d54e2b5fa9369492b357fea35ccd11bf29baa75a85fbc824e5d992cfa5904564c372efdea5299138635972239d627431dbfc4ddf14ef4525d7c5c95a7f635b33)))))
(br 77
(br 136
(pk 8 32 0x189acccef8353a0148e22cd21079d574f5a7cf40cba667bfe52a0b7fce282db159a294f3c568aafd51fece180a13c989f14e1e33aa1928e7d9e1eb6cc5a50ce2b91cdfc5d9e8e41ebfbf59a428f43344d24c94ea23e63fb5d9d4d138b68ddb2547ef2bfbebd71c4451e31abcf326ce335a7ccd22b4f1ea534ccea4f327fb8cd140a4226d73894df90603ab5738e25247675619b771ccebf27aad55a69099a56f713f6b5d6c1c51e7390f4dd68639cf2efcd2ea157d1ffeaa39e11815b638c8c75b49317cef38b6f5c45d3ee338fde50e8f419e4cda2d72152aab5c92ba956513d2ec2d27aab6da6d78856c4f344ce41f919a2ff9d6376aaa486f745da4519e693db642da52d357)
(br 139
(pk 8 21 0x3cdeaad7e3ad8a1824f6e7f85576a33c2d344f3f1ceaaf6d6b3bc05026757f1e19a05234d9437a838248544d3fa3d9f8cc670fec7583fbcc7275805a416276e33b8d1ec75abbd06811f8b8d61e1ff16bc620b7b908689ace44cbb058cf297b0b4865fa94282ef60bffab9a6c73fc3175667b8eacd75fe05c1211ac996edef9e2bafe91ca57e2f89d0757965fe4279f05325fc6b7b56eb00f6b7bbf47e2c7062bbd32ffd24187e620bc9aff292b09cce71b309c9bf58eabda330bdbf9)
(br 115
(pk 8 26 0x2fe6bd0cc499a06335979f38487ee85293bc273f1ca9d18dfad36e3bfca04c54eb485c730b47b8e4093f9e09293cdb99c3fb526552dce7f92f81705edda4e7f2798191ce3027f3d3675fab52652ff1cd555c934cd5e670cc7342f1bd40cf3ed45f48f747fbd79d6c8679c7bb708e70903bacd6a05dc90d6cf2b7ca98e7310374b69b24f136547318c12f4ce431cc16ae847b2abd7785c4d0233ddf32042669e93d94ae8b6b9ff1c8883fb9662c6ff05b486b55032cbcfbdd75b691c56af29f2112b257b5219988ad4725b42693327f98d36382c4eb57fdbfd63348e11cb727aaa146b40825037bb35cfd66b95f6673c319ab99c42fd66b41c0ac7f48c561740ce705aaa2976d77ba1b1d239384d6c5bafab)
(br 195
(pk 1 0 0x107)
(br 90
(pk 4 9 0x18e4f5a8ad7f2d61bdd54aeff)
(pk 9 28 0x2be63a1c12509fbaabfd6a04b0eadb95c89b5ef9458c9f113ac0aafb6cc7796d88ae608f6ba1c77f757285446ef33bfcebf25fb9f19cdd879e49c0f36f4d57da4998f6a7f0b1d442b6ab6cf5b2bde75ae974e6f388a12ef9804e957c96bd0adb2133ae5033c9ece6221dab0835ef7f20f7f89f3a89c5caa43076e5e64f6b34b89ae7588b1c5c0e9bf7417074bbb07f77b4815e64a2ee1867af3763d645572cd35fed729db07505541e175d79e14338eaaa109d597ef6339cedb297f8d3baf38130c857e1bbb56382e4e13b59584d2b8dfaa3dd582ebf134b9d08b498e2eaa35079c7f5ec507317c5bbab6d6a3527f19959197f75033c8e96e39a1094fd575c87563d934289c27ff0bc57984c89a4c6facac517575421abacb24a8645fd43f8889a3de8a27a228f5bb27df972e7c2d19e2eca2d13fcac23fa1b1fd174d095d7565202fde2eddecef41e68bebf30eaafa15f59cfbe529f3cd173cab2ccc8b9f2f304a476390b564e01443e6ebee3abbd7556bf9e9d6b93a6f60488cc8b1c28ebfacbf878eafd29f22908c7b7d6f2355fc95fbfeae779d8c21f7ad57d767be75e721fdfe632bffd8d5f5b47137e9b1173ac4e2ec8dbb3))))))
(br 110
(pk 0 0 0x0)
(br 90
(pk 9 31 0x753b3d8c50c3bb50b49bdc1de9b7c2516909feaac3b4a27a13de392c238f7fe1d87b7f78e3b271444bb9a3cf8eda162957d504fc571948ed02aa3bed34fe972d30c8062e5d87295ad36c78006e3672786242354352a4b5ae9a19e2bf48bd3fdb75c44d01cceb3e31bfd56e3b5189094fb49ead57b5d0a225632bfdbb18df55908c574a3fdabfcf6d7432510e4d6a4b4e2cb9cdb89f5a5b8ed2feb172393aa3d5a22cd3d3139f5d1c2ce45d2fd38d286e598921318614fa68ac9aef9e15b4a90c48657ee1589499ea0601110ac473b2292d590db42c5d91dfbfed7c908cc827fd84713b5cb184ffae9c539a9c926f76224f84e65ca17b8a3ffd67633bb4e1655b611d324b7bb5d04942f230d476b953abfaad01a05dd823414c92c95ee51fce7a4ce224779ab759027922be7f0ead112c63939f697ee48774abe56b956b632b2d6ff0c2b764eb0ed2bfc86843b4789e68768732aa7ba5f7df59ed6ee24a6fc35ee9096494d6f39e9de4c218b0cf67b8916dc8a0478f5a7fc2876c9172ebd8c93bfac3b13e0b4b0ec708052afea7be77d92527acf6052ec7ef7210492d4e77b93bf32cd410f)
(br 92
(br 160
(pk 7 20 0x14fde85449c2597318767e1f8ba92a1dc9a6389531ee90e9d2cbb1d0885e4dded07858f1c02877e94eeea75a476856c41e5138b4c4f013e5998e84f3de53bc879c4449cf3b7f82570f7ce7a9112426ec793980c530aa77ce0c6a71166af82da46f89ce22fb36fcda0ff3)
(pk 9 24 0x4c6fa0d72ff718c6665ca7ed2eb4d1e6d3ac377a5e96a66454e17437ea3ccd776a1cd608c722122673fc1cfddb3eef6d975095f55cb55da08c59ef7cc87110f2fe91db49549fa227aef3384a9ce4a0f2f86276a3c2d0583da4562739f412519fff90f2274325692898f9eff2e5e948beeecceb504e692366df96a13873449e3b37ecd1a6d8fc96c747f112197c43022ec8ff58cdb547f09d17c230afceac57de6ef3d9776dee3de33bd099ccc5593210913d4ed1e6f73467f2820f5f8c7ef2e8ef27e699412592fd6bf213383c67e4522b22eb1b7cfffcf8ab167bd0d8c026b07956169dd0f757e0984da9a6c727bc975c4111e967f986c652798b4ff01349587b3cbb58e63b4de78397df19e0ffac79e89f38f3bbb79eef0e5e8f4883feb71823f3e17c57c567a220191feb73cd1c91c0556bf79079239ca8fe7ff763eb48fe6396408057ef20ff3cd33ffcfbce73fcb247b93b))
(br 160
(pk 8 30 0x4312d9f01eea7e4b1d50c4f87bc8676cd6a4a7136dd42931c4d37bea84b8f5a129d85db6ff15b36fe3ac120aea285a4466674827e8a806272d45d44c0ff3886b18c77737f685645086d86264aba76ad198ed0a1446ac0bbb9d9e5da1889ef00748774482c56ba803450f278fc5d8e4028279cdf6d1122e43fb44cec9a1fd5e3852ffc7711620103c6ace8953b9c6cc6325aa8237eabd5afeca462890a513e780576ff33b268bb09176520156b887f0a0b00275b363f7ba9e73cf1476da86ab3cc73f5fc0f8520fe7599d3918cad0b7e9c5a7e4136999a9ce2d886fab71c534ec1e33225681c97eb)
(br 180
(pk 8 22 0xf7bc5dba85a1a38e8cf001a89ad9d4e3d1da78f6141d6e9eb0482c077a3b27b4895026088f7ad754e1684a8e4991e337a16a9d13c62ece093d7b8990277cea9c53c39ac127ace875990a7fd7a78224fef3382da483fa9c624e6fe2e911c9d57f4242a59deb3e4344a0c791ffa09d9f4b9208827bcce3dd2bf90fdc947aa41d262ee9d0a7f0e683a2f6a21ad57576aa264f1110bd318db3b0edeb4b35b496992ed543b42f727ad6ac01fda4450dec09695d1c9aceaa711244226332734ab6a7b711567f7ae85a145b10589dd4118dfa6b3db6d4e44eacd69151dc4bb0f)
(br 115
(pk 7 22 0x7d6b9384986d98f9e27750341d3ca674d7a7fe676bc2e7fc513c134ceed8cdc20bf3c8aeef62127abd4e8185ce791c26e9b6ce105bd9eec6caaf85761467563ebaf2b2aabde5a1dd8cb1a47163662b09d48d0aab867f9c714731596283b246785ac7432133eecaaff058ad3ca09433bfb8e369ab919e2b7953b1c84cdef26b3811cad077ba1a795fe761e575efbbd729)
(pk 9 28 0x1d341130e889761895c25d0ee49ff0a64bb212b9c9e7ed49fc392a1366d7cbfaa2958c860a05bd8caf92c6af9eca44bfe0295a1a08f544b96753c857399daa2c6bf231415c543135547b24f39a220fdb0ecc48e793bf863fdd3d417d6af8ad297f5f257f881fcaebd026b416dae42e4125ae8b6290d72847fdfd53fdf58ac3c23adc82369a35c73ffdc2b5d327eb5512dc933fd5e0148c2e26a54777f1045fb72eef943a3c45ee422645af82c168bbeb7b428738039a7a9555482e528383d0d9a0b5fd8eaa5dbfcf6f748eef0eefe9c25553dd78f5a426ee5ae4e795e0b1473c8e838efafdb3bd08e7fdd3c91ed7cf1fb9a5c95a1c0b22344bf270d7c243fadde2515f7f0ebe254225f73d8569e0ecd3225b6b76c77e8cff2579ee1d5a22c95cb59e02b39c3146d9315b4a461da10ef35de91efe792e4ec118e6a71133a0e424b5fd92fac475a99a21dd029dafe671cd93ae57d510b2616ac1581e45deb5278f3d7dfb34afd3507213b189c2d74292d55eeff991c26a29eba8cd8bfe41c7f3b257feb69a8063daabf9c72338fdd32718290eac5c9d90d2bdd6ab631a8777f3d0eda2ad33aaf7664c294b3))))))))))
(br 157
(br 72
(br 109
(pk 8 31 0x1d8debfd92b907a01abe4b8b1facff0f4c7f4020f79d372c67ad727f633bac536c03063f5a2d7cff3d18c5c69f79a25ce492e008cf1edca49fe177d63d0ba4964ff42c0c014b82f7323c68ea5dbeb8721cec33cfade27ad1daffe17eec76427a1705403008f6f97eb20b0867e8e40a72cb9675a85f57c77ae57e657e6df51663ca2c9edd91ed7e49e982e1f1dae5eabf2115b26fe211dabf031ed6abfa51ec7b498d1f5ed5b1b59e73e175ac29d3aa438a5275ab09f189863d42649e87ee8eb56219b885ec3abd26125ed7c8676248ee6442f39ad4e7b77ed0f6f7c4baaf89332a7439aca4f5b84d559e26944c8fa5fccd8beb1d8474ca235bed1d1a7ade73aa0185a24858030e8a5d887865d879f5f88b117b7)
(br 116
(pk 8 32 0x2affc32ab9e3725339b9673b2aef4683d6d364ab58c17ad89d38debc5ea825564cdc23be521dfd8fe806351d839f0eb534d6c6ef86bf8be58d5437919756486f621930b68326f94239ad7f5587417190edcb1abfcb27b25788f8355b2c65dc902bfb71aac0c64c3421633630de31a146357618bb2a55e591bae188dc7578f6339d6c6718dcb779243e68ba8d49470bd9048feaa432b1edc41f275eb519caf86760faa886f68d674e1250f8acbb1a9c4dcb1b9767ccf5f56234b3f5e7119edcb5515b5d6c6b5558ef4886f60a163af2171928adae052f95ee33387fea831a9bde792aab9f1446e999)
(pk 9 30 0xdbbad23a70aacd30f85a436905abefdc9428ad234a6d98cdb5d7882c6ffa9640ad1df59843bda1be36c51dae50ffc0aaa84ba4b3255b3a0031be821685cbbf598533ae172775f1785a806c96d894df059761f6ba061ded43aa85e9cda57cdaaffd6e31850bcc69c39ce4152350eae42f49a75d452529c5dec22a0a068f1be7b6885a5b719150a5cb186e8d0b884bcc2bada1a6d91402ffd7277b65dbf6e834f602fcdfa84c286f10f16c4f8fae08addf5f078761cf92bff9c1b0c85b640c512e8e7b556d267a1396cd8dfb009747b14b23d4a3d176d0685f1473b811aef7cc409341050d38135ab4b100aac59e3519e611be59254462b11c207fe5b1beafa4ee48f60508ef15b6ce25b8a2541ba590dc0bbd739620d1366c7545b292c92bfcb148dc611c3b02c30b899c43c0b986e804945b3bd1c5bb904a3ac9d28ee35517a8ab40211cbb40ae5a38e9e732ce3cd2eff3ebe3338a2f4ab0321a12ec46012c9285b990099cf3421f7e899d9d8c4b85ef56c49f3144e63a97749770fe011eb4d5625edc5b5bb09e6cf145b2add5200e1d389299c0277a395f17b5)))
(br 77
(br 136
(pk 8 22 0x875fbab19ce5b19e2b17ff9a4995c840b6df79cdf05c5623816a2d7d98cca46fa890ebb5437c142bb35d882bf96c5f0c05bfabcb19ad5ce115929ce5b41a064c2d2aee8b7f4aeaa8ac951e37d7f335796e6e55437e6922937ba51597168144c6f84d4999850fcb20dffb60e7a6057a4514502f5006bf96d56523764a1fef50079d30874577438aeda25d6d94a4e8c6eb1766f83a811beaa4b5f075022bdf9315c37665d6f67)
(br 126
(pk 8 26 0xdd0a16ffc2b417b48c33c63aa993d36da8cc99fe5e5d55bf17e7af37b865fd7c19742e3da0c020dc6bddff5736c0cffd67aacf2d480ff2edd98437e5e10b32636f96b619a1bd8adae0a7fdaac418b317f6ef30463515aac51c33e14858302ba6f63cbda7bfeaf0dd5f19ed0b80a5f5f8cc9ba6419939c3ef6af719ff746adb21572d857bf2f0cffe0190e46722ac7e918ddb49a5c65658abd0d7e524dae1bbfc2e4e79c81dd295508e99433dafd649946807b761)
(br 145
(pk 5 22 0x8a1d675caa9eb079d6daef21bbdc4f6f471497e8ada416688cf0b56a61)
(br 116
(pk 9 31 0x923a8f5255ddeba15c7d7614aa9767089a1de87f1fc7b0315ffd00c635dbe543bfce27383cd66f39f3ac5dc4616bbcb2ece58d06772c344923137b3a71446ef39f0c8fe27c84972df33bb19eb34c1e39401976758af06b52eb888933c695e97237f457491a8aedef6280f1fa235d9d6ab39e3117ce1719c5ae3515938722ecc6270d9028fd0092472bb5977f9290aeafe31b7c522d25d00de777a1c279b8dfb70eabb7f6f94a689f25ce7c2d77a067194a6cad43eaa6f7a6251e4337c6a3dadc3e2f9c2426740d0498f7325e2ba6e7b1a99d0eff554cad8cc66189479d6633aab42d19eaa497b57159c2431f0cf0f3890d6c43740f4a0df66bb00c525b8189c2c05229043d11afe8062b9b87c83231be07bd06f5427c994d1384187c11889f48ca68acee5afe0b37a6c9c44cc4c32e9e94d13adf5fd0c0a0b7f9aa3c73c1e918df43130594d3844ebf98958c86b624cc92e92dc5d98a1c1e7acab1fc95e7d23be559)
(pk 9 38 0x3856a3d28fe60a3f57c9da4d379c9827055719b45371044d5f8b0c4bc0cceedabcefd719ac4418a3e74efe0c714de3540a91b71497ff229585731270afe1f42abef3b5346a96c2bbd344de38f9add5ed715869de571b219eb742bcb74c637b198df1684ee86fcc86faa1f86b26cce2971c91438ae49b8cb6f3a3cf5e5a5c27d30f87eca8694938ce6e3dd709dd21ffed02eea874a460ff0c4c6a99b52f04ccd72974c9ed23295a8b7fec1a9964aabe739c5a394d55910c98c60d48cd2ad008ac69e8e91a06ff79c8aa2454b93aea64b21e1e8694ae56edb2da64f6ba1b2947ab70dd845125c3a699ed2341788df3d06e498626362f6f35d453d66468a36aae5be3f25d06ef5d2cadc6f96cd896a167aafa1a28c59d512ec274cf46f8051355e2b0b505232b859614ba51e87a10a2845d5743bcd041bbfcbb95434120c75e6ab2920868b3e28ccd40ea1552f22b62212f6f0bcde09a0ea3c8b024de90cb6420d6167)))))
(br 92
(pk 9 32 0x3d751213a9342546ec67962aa7a818e4972499d3e151fca410c8e473385c9281bcb1c8e5823f765d288c489c59e0f0161dfa1f38ae89aac37784d54e227671ce2e81f30270d327a4977afdfadb55ab3ebe9ae82fc8e13a7a8187ddda573cbaab29675e20b2ed0eef0b44ea3fafc2f6e20d599d024281dc9d8f614271a833d85474b9e8d4f394bfc27cbe3b2ec371eff097f73c5646eb8d5de1faa430f252a9ae970edeb8cabdef94851f37137ab8fe4de01897f10f6e8e143031eade1572338b956490b938aa924b9e6f5bd9889384f43739e85553d9a634cd6ec23392ae42e270f89b8d7e0d3850a7b0dd6c6b65a9fa5d9255f6d9e76a6f7a0119e689b7f59745a0b4ce26563db4733834ce9c43f32d40556615c99cec263b79c1a319ed1a8133876f56c01b716c2ba72d6e86fb30bf6e21599310ecca27b552d8476dd585772973eb79c766f3387cf4cc2edb290693ed)
(br 172
(pk 7 30 0x71b5cc9ff78b892fc6ee3ba38609ced1d5f0bc185f134a45704d347aa3fc9f20f5d54e16645332603e28be5217133373cbf2b1066bef2ede26681539d51345e038e95574cc5fe63d01cc9ba81550d2ebfd29e33215d570d1e4e3338d037768e78e78dc02ff0681ebbe67620386da715d33c0f2ba4d0baaa654e81b9)
(br 62
(pk 7 26 0x38e2bbc6787416f946a819c2fad56cc5ff19792357c5f40c6aaf64837824b9c5f5bcd5c2722935b0bc2792130f25df5d39044c73fa67602e92cc765b655e681dfc624a7d344fabd2339d954dc5e11ca6145d89d7e57ced37059495873caeb51cde6178baeda45db198ae26f5935417c078af6079e804d8315b55455b7ed45616b24340d99)
(br 52
(pk 8 37 0x1061bc55bbf5dd98938e1c838191601dd3fedf0e5a4628d544d13bf5fd6a8519cb52b90b9a6d38a49cba5664c7993f596a0f4689d4e17f27efc23a01817555f13a490edf5c9a3fd60dd7e4cf3f98dd8bbc76e3d850162778ababed779d057f1308e8138572ab79adda22c6bfe4831211d7f5757de6b727d041bc03ff66416bae5f5b24678d456bf8b1ffabef342a9d544cbc822613576482dce0ea39cfcd7154e31aadfbeb7b1e89d74345cb34a3be28bd0c1b932506f741a7615ded144fb4ba86d2a75abcd552313834955f99)
(pk 8 23 0x1c6ca9c572af6db24ae16a9c1b8ec9bcc2673158bc16ed2fc9d0a13869929406ffbd8966452bf79b6ce757a65a39c44a2c77ed1d55ae8571a1b68ae996633b5ba332b3eb270ac98bb1af32f02f8b7fc67144e332664a95a8cd282389bf5e9b6a9f5cc84d774738c3ac5133123517aa9178ca46e4a5b2093a645fbfd6794ef70653b6915989d54aaf42733262db8cedc76eaaec6c9147130e5aacfd5b38d5c73e95059a61d81d135fe39915eefc525fc50993916956ba1464abbf50daffe995504fffaabf5a69cf0dceaccbbb426bfa73fd15ecafd1e0caf21807bfff1ff7ef64cc297434ffb53fce63bb7c33fad0c4e571cdae264c878761a7b148edfa2d1c29715c7666ab1d2bc8a5752399cf40c37199d8996c67326b93dfac7cb)))))))
(br 92
(br 167
(br 143
(pk 7 20 0xccf2da36d7d05dd9390eceacf2de21d2e770590dccb60fd5f4df6944d139f8d1dfcca7335f925e687de4392e9e2ff4bd79b31b8cd4a1a9c94e7f28719d593c6df2864cf35f0e7f2622e59bd3fde64f3f6fafbb3cbeb3b09ad83b66c22e33be49e61187eb49a526f5ccfadded243e6d71d8faf5c0a2642b924949a35668f0f03)
(pk 9 35 0x25d72133d82e81f9f905feb21beb050ce79523c9ababbb44e70bbc569905df9ff577b31cf9353a15238a44b793f6d2a791ee4663f4f2e496d25ca66eff99a5dda4b3a64feb3fccd2e33f119df9ecda8438fbbbc96853eb26f137831849c51192cd1deb35e066f40900d0323f90ce069719a13df99e235d3fce4d067e63485238cf4740afce1789c46774f66ffd2e9b7ccdbf59efbb1999de70e0c3b930989e0c79fd6b9170690bc5324baf84b17347ba5dc3841b343f25282faddda6496f161219d86a15f7bda536cb9c2514dc178384f8cff2f9f593b6c178613f3d04957e42992582f74fadbc7617976c6bcbeb17ce7251ddc9845d2e574028504c689a1bf76ad8c5f378ede792ebf66f13eb5d8731097789860da4de86b9199062753ed874c99af1fac86e621f69ea83fac1a4b19ee92a080284de1f1dafd6cf521dec42fad3ccebab9ab0eb6d388d1cef0196263347ab409ede7f919c31b38733ba4f3fa66df809a66f51dae60d2527093e682b99857944968e0d25308eda7f53c2ecdbfad893af9a5e5eb198995f830c674b2345bb925896eef246b389e7ee0404fe98416869246bc92573560d6e974ecb3cabd88bbd))
(br 172
(pk 8 24 0x5e580c7e1e118ddf63800de603c240925f7a4d63afca2611fa04ef065b559b4ef6a3b236e9fe67e2418129e816c5e20fb966bc4e2d8bbc7ea706aeaffcb8cea84ab8d72c707a19844ee65cb78cccd0b8e4d31bb55956d13ac69873e677e4bb269e6e41ddd1389da868e41f194c6f940bbe04d3b8359d49a3b79ed0dae2d3ea9e27ad8766d86c279b79327778b6dcdac832ed73871b5990d0eb5157ccd631a344fb49679cdce9e7e21ca03559d8efda09a068ed84bab64696dc40db999a42b9a79736f2e6d2c7793b9a7722e5a8e699bd26bcd0e4f778bbd)
(br 143
(pk 7 26 0x4693c4e2e312d92ebf4dd324257c5c3c2ef6b8ab47ffacd4a27d73717cf2a4f2c2225df1b9e4c35653899c4374b835b655dd149d937b921da087d63505232aa977687ff0be8f2a65b5eaba55ae89bf4a22eaa218d28ffdd9e586197e4bbbca21e34cb6de187690bf492ff437934c1e36859dd3777ae6350e515fc18270f73)
(br 185
(pk 7 18 0xef6646e936c8d693bb1ddfe76a1db61cdb579ae7f69b6af921c638fe31f6fe9d333b934bcf9f04e4c635ff3c351e61d593cabb452cc72765d7d6cd34572311df76790ef6b0954cd9a3b28ff834fbbf239f13c6ae4eed22e69418e42ee5d7e3b77ad8ccb64ba0ed427f131d7373)
(pk 9 35 0x3f467e4661cb6da0ca21bb0aac4e4a214f3eb353dc5c43fee5c76bf4112e216af97e85c73167847288ec024a995fc3b2e5cdee4b639a617431dadd75057ea41e27dc866b98e79d85c55cb86ffb2e77edfbb0f277db84fa4f6aa0141d975cd7217da0f41255f930bbebb57e55f530a0a64964a0d2ae59c3a54e715d0073a04dc81b232887ecb89e83ef0790d7735dd9de5976744dde013baabbbf2cc5cd97417fbbcf6aa4a0d776ba41b307a1c019b5044c8304899dddeeec97cb1c1e0d5d175cc44bbf6e25ce63413c0213fa92efaeab8c4f4199c8cf3723dbdebe27c0d73da3b19a239bfd0300ae6cb97cb73b2aa88da169dc95debbe56c62f8ec5cc4431dbeb3cfb921da8148c2e81b78aacfc4223da423b77829b74709534c630084741cee81afd56d45dfac2e698c417ef5383c6d31f2b70684e70add0277431679764b538135fa0f5cc98e4fad85febf2acee1c3d86125decf4f05937430630db1855fe153fd6deba674c30e4686ed09eb9834dc1a61438e7c627e6bc44bdb87d041ee5d7e3b5b)))))
(br 160
(pk 0 0 0x0)
(br 172
(br 105
(br 48
(pk 7 28 0x5fc76753d655921b24adaf2660ef970dccd3291c56a4bfe991437d716c350c5b5fc57dd8aff2f13319e5b35d145d32aa0f0e39e7470cf01de5afe7c8fe66995fd55071369aaf07a3db4a50c762d8bbd9f984d06812b5f0e326fc376d7aa3c2e52777090c6c91a9572b5101f9078edcb88fc6431a61ce9bd40a1a3daef1e32513b9972ab131d80ed1c1ab51d)
(br 57
(pk 7 16 0x81837ff179d30d2bc811b96c74e1de70318f24735b5355dae1d34da6a0eab7e12d4f18afff0dc1ae5e18b6c919e8656799d90ead79c70bda431ad55ac7ff6d158342eb9325c7cb8ede60721c1a3990e396f15ca3d8f732193)
(pk 9 32 0xaf2d9e7fc7aa69c7e26b56a0eda26c772e53b9208c730686e3b3f080e3d40c571b8e64a0d7f876b6278fe7f9d4741fc40f8cb61b8345f042fe0f5c7313648ec72ce335c0071aab2febcd75b06bffbe1dba7720ddae359dda876558a4b1abfc9548f31f864706837577f823397764ea3872fa6d778ad4f3a3851cec82d6b9478991ec95b33c1ccd7f25ffa6e5c51ccf638edc60b8dce3818ffd28a68a18eefcef15d92f2cc77258b8bf64abe6b9716d0cbc87b413e372d8d5a69a686db4106e67bbb8a7196dfef2d497e69eb8af727f95c18e5e0cffbf0dcc7fe31cdd329159d471dafeabaff3e19f7d329bad5cb8a3895484adcbab131b979208c81eb9dfbca86eec1abf86ebf7f8e9c186ed26b6b881ffa18a3949d303dd647f3c99ed7f3e01efe207f2d78dcbd1c4cea7ff997e941aae2b8cf17b6a05077b3c4dcb834a476e9ac58e3a16f8cee8141ca50e45829b92aa9df799371b94e48af1e22f1f88db73cb8ae1abf89dcc799b7c92b97e3179e4a72537558a5e5cbc120d78a6fe72e51c39eb96a1a259591619031b898373bfb6aa767920792bfaa92962d1d0d5e26ae3a7735ff1c934375fc8aaf7e3f0835118ad02990ec750c375fb47457635ca07fe5f)))
(br 66
(pk 8 24 0xe114b36d0ac0def7b9cce3d779837d5322b13bdc9593d32d5c691cbc2faf09c9498eeeadcf1281b0ce24f5a94aa9d8f138fc9b7973cf967317abc77e7cf306928ac76aa91d26dfc25ab06c0c719c7cd050daf0655915c57f15a062966990bc992bdde7daf7e20c8e4dcec5e70b5deef3e0d1b95486cc96992a99df93675d049443832640f8c4b7f14a06396f33cc355c579d834af06ad74d159d5dd9178c3a8379fb9208d49e4aaa71b3578ac1e7a5240f973dc96e4e5fc6e61781bcb90fc86ebf81b9252d1c2f39cec9572bfff)
(br 222
(pk 8 30 0x77c7152992513333be77d30a5c5c2291cb10d49476e58e2c48c4958762525949df8ae35f0fc29eafdfccef9f2fe0cdbdd9555c072b5b5c667bb1839bbee21a3be0386afd6c27455a99bcd0466ae4b553be6796c1d9386aecf7130697f1423c0c15834aee2f3ff16c760d74d4e69a655501bc807588775e7ec5bb5035d4af725f8a7beb93bbfde63a3a7c6b92fffdb60541d7f2093206e9fb84c76cc4b6544cb6355fd0715b6bcf99b846780740868b63baa1df99ef325595e760d1d2f16d953319e718fd07ce9b4eb66a938d040aaae9fb92cafd7881f19309dfc775701d8ada87e30d3c50fe773)
(br 235
(pk 8 27 0xda69a2e292b1c75c8b921c628eef2877de5cd38af711ddf8272b8bc336857141a8389a19781a571daa94d7c39e2f71bcd56785da3d541c4e573974f39c5687370ed284e2b49b25143a45357b85fc77e57dc9af737997e2703218d909e3babb45f9db5ed42686ae1d47272b9730317099d470ec6cb24343121a453b68ef3e2b0befd0d5f2bcdcf54317afffc26975cb41e32ec7ee5cb6bfbbe5343738e1bca23538d44c43277e02ed95eae2e715049c0d839048a5ffe15ebddc0d159dde4e771ed228b6bf06b9eaf989aa4bdd8da5aab45c88fd4357e218bcffdc3fdb0ac9c3fb988ae323c3477e7c9eefc110e0ab9735fd7e57279890bfdc7e823baa0e9542ef4e33b7b973751fdc85ef7a72511cad99)
(pk 9 28 0x451dbcc64d5869e63aff719c60d279e96e3406bfc765b04d077cfcb1c41ba68e31d61af37fa3cbd7f6da644e66e116dfe3bb9033dc4070eae56c6f2c51cb715febfa0601c355c3f259c7cb9d7733fccc76944f2e7cba9d9a170ffd5e59264b8f5d07254c8d3152c52ef661586e4c8a7a8b89c31566e1d34de699330d979132f02eb64a764543aaa79526df84e86399546a2b433589937178a99af0eddf1a714a494bfdc9144d07f06874bfc326ed77999e3a6cc96e75f09837864af3e2599a91775f099efa90f257f06e0722bcdc837b99134cf0e584fcc1aae439e7926606d690e4c5bb50acccf6e42640f255cf30dfc9e7efcf2bf3d36fcfff97313432df7cb9a657eff4f35d32f2bf77c4f5f578b62bf8dcbb8963c68ac67b25e228e7084e18070d7f875e6770361c5bb92ab256c686f156b1dcb9dd0e2628f732e4eb6a5f84e1807ef5cc67abc519a5eed2374cc7f2f431f85c5b5abcdc5038abf90cf50e3adcd6bb4b9a37973b208cc9ff0ff2f38b262b84457a4e9939764a584bb9dc8b9e4ab9df5c8bfc97315f8a5ecc7a0d389c792bf80ef26245e370340ae30ad6c2fef9d972b9a50bc764a1d15df88f47f)))))
(br 192
(pk 8 21 0x514dcd37e9e9dee9ef32159390529034b64898f70ceb9b92c4cb1a7c23f4357d4e66ed17892a79f79fae7ca2016616f343734c0dd9814eed2514cabfc6c9258b6562f3d899af0fbb369fe5e66f33cd44f4970e2effb24a209413b27584ea43134eb7cd1f3494d34d41253baca266dd417fb319a58879a357fd79a3b35eb49a3ed570c666ff8d504baa4495dfd1295b4824ba5296397bb5e776f78615ad974a54fb4524b2f3f4679dcead2af2d92933ddde6dbbae05acfbd17)
(br 72
(pk 8 25 0x1f59993068dacfce1c95fe0be018ec4ebc7966a4267564e6974ac33de70c4a06abe01b9e335d7c486abad3dd9a4afff3c377de1d6cd0c5f7319872e7c684c95738529d0d6c3501b3e65f5214dce1504f7ff149bb48e5896c2b260d8183b4a66ff19e5b5cee442ae6b9779e89b34cabdb4f60d1da78f63b2fc992c1a7af392a66be259e6ee669317b680af2cc072dd9c956ff72eb11e7e736bce7740f9778b479f3818cce7a15d31353b242f398d1ddb3326477fd6894ee26b6034f3934972e3b36bda790266263b2db973a824824aff79ed2097a2bb917)
(br 62
(pk 7 19 0xe5d925c8a55d0d989a65de4c97992cd823d64a580dc994a0423b8ce3eed992c5caf851dc4ed75f85e9c1b8f3ed7431b8b6073686a9589a12e9e81a735c81b3448760daf81a86e79a5922dab45cf6238ae270a06b695acc9cdd9c70e14231593692596c239d317dfabc1a33da5fa6ef62bcc99abf2715b137dcb97b9ec4f9700789a776f89e559ecb770e2e7179c63f3)
(pk 9 29 0x2bd744cff3b2fcbc8df213666db9b6e6bbffa9d3243b31392cdbeec93252afe2646bcf8cf33b1eeac7b0a558690cabf225ff3440bd233ee47a2c7cb241aab750cf1ddf8afb3f1234662e796abf28709d7d685ef2c1b7329cee271d89afd6ce47f9989c96f55a26751ee1592da336d6b3c6af324adff72536869ffdeae0effc44df86eb9a93699bdd9a260d818ff5d1d91b5ff2757883bafd79e73a8bd9266ff19e0b493255cc9344030e0b9e95c8dbf6913d693213ed33d1c0d78f990e86db730af1357e4692f921d7c5e1d77e5ff3572f2d32173dd58aea41a777cb8ed3ca05de4f37f135755f91cbf3fc733d89c69f5afd5d5a3b068e582e91c1aff21ed871e82fe756b6beb437b898aef65d19e17d7072c4ebe291b8cdcf35c3711c77e79757e5f9dd79cbdcd625fc945e262b7f9f5a9819fe7f98fecce37b7b8cf25722e26eed0cba2f15bfc344a275f1d90c1b5646bc8ecf77e79a01d79c652ff5fc0c89a72fe773226a18344d92daf3571e95d92269913bcc2dbfd3)))))))))))))
(br 126
(br 152
(br 112
(br 154
(pk 8 22 0x482c6fbc872e2d3750a42f5de16873e67c4b03976f515c6812cc03e49643ba254812da44933480f04273b9129439078e87aeed743334113256c4f5874076928b4c13ed327c9a2f3c4c074155928eb661d81067bee5b3a1dc9325482c962b246d37f8544f4e2c4d142aebb9a2d894d32aeab44d39e7f99e05718d3f3c3a02c083f4e5b01dac1b29d741d27c954285a764a756c674a8d6664c668466a4ff3f264a5765922137b84d0a64da964a1729a08d7db274eb539de26097f9c4bb410a9d61753b9cf4d635b319e1d4f)
(br 109
(pk 5 17 0xad8521ffcab1d27a3c994a77719fb2ebd2143e759e8172476489d353ae265321)
(br 106
(pk 8 26 0x20acb95e9fdc2a69ba99259094cb664ff636d3c78364c6a401c300ef31ae1ffc73ccf8f3ae8736fb9391e867390b62f71f8985cabf264febfd370a8ad28bbe402f3c83f94cf3d480337295e2403ff8b2fd90ff484b61e00ffe6bbbdb8d3fe0f253f85489c74273ac6fa9c8613eba0e27c2d8252af05ab62f2eed15d4c18fcd6473db64c8488720f2dbfb779eb09ccf7f82ba5e82bda04a9908a64cd67a1d4f)
(br 90
(pk 8 24 0x3de1e9c4b5a6b279ee4797f7932270d768fcd71a278b8252fad0f15a2ff749d2959f2246f85d041f6e1795a67ceb53bbdb6812c94c2e448ad041e17a54b09de9ee84460e0f5586d4658a046ab2ed74147adc15bf2fcbf1478dad34a34ad0f319b618ad6d0d8b549de46dfb58d7fe43bd1ac8dda56dbb2a4e0df07bb8b8158d57844d7a34b12706e4d295376468bd3e1211bb3119e0c508bf89007fca48dd)
(pk 9 34 0x15c4f0a26a3f9eadd814e457875fa3d74d177658b24fec89a67add9a20ae69f9395bb311390ef4278f1b2e9ad1fc655a787485227f75aff4086b390e69d65c632cbf79fe44161d279a27be63df689db8b76a32bb47406449894d0355834d055dded2264f56bffc8237f6b7852cb8ce7a04cf845921d279283d49e4fcbe791e6ac118ca9ac6d56724115855269631a43fffb87f3215a78748d55d69922f77bfcb2db1e7a226d0ba64da1d5f8f83dc6236e7f8365e86ae005fe68bf5ac33f1e19e44777a821101cb1bf3cc8901c59f717bbc56821f2bd58dbf29bacba3d1aff4a0dbfedcbf558e8375b744f36c3bc9621d1156a9d70c5ee261ec78cf9ac5642f911171eeb3e585425ab6981779390bc4da64f0eab5de22f2d5c003ff12cf24cb29bab532f7778725e2b0e88878a7f32bbbc45e5b693c4c85f7c979e6bdb88755a504e143a0f3593fdc2312bdd4bb2178be55a3769e9924a3189d4d8cf7cc0af3c6bbd5735de7e59aea43908c08cf7fc39b7001da82ef295b8cfaacbe4c46dd55912ac74d7ad7ecab07bcf08f9add1a03a1)))))
(br 67
(br 106
(br 115
(pk 8 22 0x107179d673abe1f0e93de7213d2d56c9e1273813a398934c2b838874f31817e4b61349c27abf54df2a94d74c5b5977db963f5e60f742f8f14d2dbbef20957c3e3193de9552cd41abd53073f4d48d0719f213f094fdcb194d113d23c127a5342af58a696aa5766201bd199dc4f1e3f05a9e409656ceb201913a289a22773ac3a69856d45133c5b7fbb23fe3c31a7bcba67e1f72247ecdb699560781dc85639d4d74d134c72d2818e796cc781bf6a844adac999a57454d737ca6d3847796f30f8df41ccd955d77ae5ae0ddaa7f74d1e5306e07ee0e7aaea8ac5e660794c0feba9e51b4795c51dd34794fc21cb23fcca7d1c9)
(pk 8 28 0x29a1889aadbcdd29abe3f411eb9c9c03f79afe777c2f86ec73b3dfd9d6ff79c9ef29fc2ab2698bcf63b9ea1250bfdc11422f4363879321593889ce5977ca67b25a70896de741cf67a1cb77cb24a2bc3158f9e73d58c1b4c8f5ecba3f1f3b9293d98ee28e4a819f849ef390fdc021cb2cd503ab71b556c57277790f8fc374788a913cf47b721f7e8f598bcee8f1fa59fe155a81e94cc3e448fcff860231baa79a91491fdf43af0af5f05eb8cd3c15eea08aaad4e351f93ddda04892940ce792a26aabbeb60a83c45a56439ffc57aae9a0eafabdae862b40c94a4b2a787001b55b40aaccdd3225e6b9278ce3c661e0d8a9f84670329f7c9))
(br 109
(pk 8 29 0x57dd604ed4783691ee9d97ca7bcc95aa685e3e9181eb97b9d97cbb11152eecdb6e5d8700bccc706e59e77b7479ea4718fb55a23fa3d121b1888050670b24a723fde64396532647c99f35285d731c0e3918815563ddb12f4793cec8df3b86f85c7e85007f312174d7794d0fd0ed29d061cf7f940df690bd2ac14b2fe6296d29a09d915be5ba2c61705fdd05b1079eb7ab1d0c59ed1edc7eed1be53434107917b1dc45927af348e1b439e6534978c9ea7462b90f8a89c3f5c8883d238545adc83c733b8c40e7a7091a8352a224a150dabe08cd113ef617c179618911dcc302b724e1fb03bac91b6d5054eb079e9a6a34155431f10fee7707a0cf65c98c3a273d1eea85f0c0efbaa8fa0bc9b489c8950dea3513889e9d90fbe507c56e9727b5357)
(br 91
(pk 6 26 0x1e7f4120f6c51e1d79c7eda8dab9ae3ead23f8cbc2d55aae5ea75cb8c006d1f48d7574a17c8cffc7009ec57decbf575a88b473d77a112c295af7b72c949735e27)
(br 115
(br 98
(pk 8 22 0x73b2a0494d693f4c637ca7227b542dd6ff5a4d33125346f9e9a8534d5eb0a74e7b1e04fd569965e6093d70e13e4682ea886fd4e63f849c27e13e1cce89beeec76b8e54eb659aa5b8e58b756d5db0cf97f5ae70af57d45b53212abd2a94c88c7aba386317c7e7418d8ff7e7729912cd8dfa58d8e69b0e63d68c7839a907e4ce8eed33b3d5a52f477f3ba29025630c70e7394d7a9d137d0067ad4e13a7a3472d86fde54067afdaa52b242f34f1aeb6ba151a6dbbbab5e45254e77e7f6874f1fd97e394ead16da6c390e9ebf79350250fa3958553f214be0eaf87c16f301ce713de98e63bd18ee89e1213c26cb95407f2a9e6cbd39e48d775b93c07531117)
(br 110
(pk 7 25 0xf75b71a465356c60384757823aa538fc851773b2a29dc8b51cae5c7542e8f0b4d44ff514efc8f59f1be1b86c7e2b56d0e3957946a938b6439c9dd1a23fa3cf586a16ca9fa2e3f5cafcbc2adb214626a8f89e274b349a603873b927ba2ef57bcb5f9dde43e91bd02fae5bff21)
(pk 9 40 0x1c9eee7aeda889874793d725393d1f92b6f309ebd3f8542ddd5218f756cbc535c22906e5fdf57c166eadabeca8f88d6498cac63dd7af96165df15a0ea6aaff8376380fe09c534ab0779d9fba2f57c3eb1901b9c37f6c535b683a58a614f30dcb6e98290e275a847dd4387d3fa9d55a3acfb974a405e43a0ef997c015a8e51e877f9ddde23c9d8ead439deea9cba5e469df750f54ba970062246f94a7f2a97dae88c722b0907ca45e8708e27258c456f39185b5939f8c91b1c12a65a9a63540679e4eef962038c50213f45deec6f37916ddd5af4224a70fe0e6b68f3b8ac4faca0edb91c20659d71eab5def2c75a9a856e976a95f3f8145f3dd4caf69954d37bb2a81a7f02988e6e32925df9fe5235179a4eeef80ee8bfc4e2d97d46f35abbde43a172ff1ee9ee52a691cd36d86d0a4bb707ae79a9d9e7b9d1758e410f2baeea248df20e5b4cf2fd91b3f9ddf98d35ad798fdf57d64bb7229c2a9cf70da58b6e9829ce5abe53c9ab12d8e119fd8d1c46eaca1)))
(pk 7 28 0x3f11e732f5723cd422f4a6aaab00a643ad756dd0a664ad5a3dd214d4b5aa015b8affc2c7b0e1f3fd2b1c9e579ae7b44d5bff90abe77bf0be9c46aba5885643243a7b7447fc5cfff73258e3f3d625feb6d320979cc9ad42a3c3a2f896020dbd27adddf79a1c45ae5b5227)))))
(br 123
(br 62
(pk 7 20 0x13da1db31beaa2cc121964cd9d0ead50eadf71bf7291cf58fd4e82fec11b4c2b8c1f164ed6c5713bf15cda7696411dbac79cec3abf2b19db8cca6f53cd657e44b979538ac965b71836b27306cf32256a22b21dab9e685ff08b313eabd4597583b6ee317)
(br 99
(pk 7 27 0xa81bc3bca0c9ea72c677a72d82cee3453c62f3d3fbca35e6b22c60227ad78c001c3a349ef3f2d722d87d0e1190ee70fc0dee96c5f591cc12b900c7ed06cec8dff1fb1fbab009892bad47243d38963ef2ffbf086374fe85189d9e0b0bbca3de6ab592c40208d727395c77e75b8da6fb486d6e2f9fb00d6876872b3d472d8bfc76b91d)
(pk 9 38 0x1561b433a6af79ef327ffed636d9ae7671fcb7423055f0f8364c47963da7094c3e824f8f2af29ebcc863ba2737396d728abe63ed94d023b0fed655056c7ae70c4028d63ffac8a7235c858c76db35acb623cacbd5c93d3642ced4fe6ae348c11addfea5462398b879e6ab6f2e9a1c28b1b8d67ce72d8ec3b1cdc6376b3ef2a5505fe4d755c391dbc83e1228d7f6a774d26abdf29d9e83aeb21f31f8d729b2db112735ba466bc368eff01d13462852b8dc0b0ef682317c735c87d6e8d2d9f853237cd8c33ad74450a765c6a545421d0cefb49e29911cc2a73acbd4b5e3418743b26ad429585aad94de6a74693d66a858bcfaacd31cdf291b8e1539c59f22c97d6e87755f3cab87efc0d96c62e3578bef947a737f87d0a73a0ac8f49add4e798313e34bb7eb936ab8755a9604ee7d4a6b7660b9cf47a65a38e78bf0cb637c4c4fadc3a73a5)))
(br 87
(br 115
(pk 9 30 0x36ee8b61892f39d957b1eeea0194a061dac907db1ed07f51ec897572f473a0eeffee3056a94cae2c8b9d8e6f548e3129abc7b8d799075394c3a535eb6e18c5572539131eeab4eec363b7a63c0c3d97ae9ec79efc67a9ed5574f5495e7fbdad94eae3dadca6009dae8a6f4aeee179dde3a3cecf64abcb2ca8ad037b85676bb0f5c1d95cb65cbd0eadd0ffed34ff83a8cd34b2bcb6c90a837570ac9664d55d1a8365b9348974c44ac82a17f3299e602765d2b97566195417571b27bc28b6f339823bfc730afdd76e4baaf5cc0cc91654fee68e121d3d31b53dc62554f4166aca9eed30f08f4e6af8e36997c1bc8e53293ddae5357ca6182f052196e9cec949a6767a340973963055ac83dd0a71fa6863ca8733daaf629bfd5eaf7e0efdc0ac71148eafae56c6aa5350ae377c737a876a6ba8187a728f55a035adf8c758d4b3)
(pk 9 29 0xe9bfc3b1baad5e8f20fa4ff81814f70dd546c627beb852cebe0effdce0b457a46eb2e54741049dd231aa1fc0e9dfb9eff280529efea77c96ca9ceaf94de717d5e1d251d11525d24cab7f86dea26f411d23ae5eb0cd717825c49cef35785403c61dad45e1df7ed8878eaf17c8db9991ead4c7ad5b2dc36e32ec88ce14ff0b1dd133b0b72556e9bd55f0d908e3555430dc15239ffaee30998877ee5d4a0efdc7bf4f5c3bdc93176cfbd1a75401fd28eea62a8dc4ebe00bff723b69a6b8dad8d5691e18262a4a91cb975b4d48cc4759722bc6a366059dd6c6f5552edaef70dd0dce3feeed8767f935b096cd5f29a9e64ba26990a97ce98a7fefd2509bae155c665b74cf556052b85e74fdd893ffc9c67315bcf8985f238b75eaaaf9aeb75589a992c94265f29bf02e4c13f74120539efd5495ee7ab7297b05c764ad72d99256875aa65e735a467b114359))
(br 77
(br 115
(br 116
(pk 8 21 0xf23f5a8758e0af194cf45b43755f430256f0603a269ebcc06053cb1b803e7923b1d0e6b27c8faf954c4c7f02eaad83999e0101fbb046ab1d0ef2b2f65ba92da135a18bca6f2c3ab57939ddf7f81503578b6a499545b16decfc732ca1d1e015a8e5e4767964b673c23a06b531f716c7e14c8a3de49ef626e99991f5f3de1d5eae10ab89964a55e5b178127e012f8bab1974e673d0e3f7a8e76782faca102884ace706e73a062fd55b9e7ad8a65b861cc6a8d79f2dfb95f5d55662d82b545f1329ab802d7afab)
(pk 9 30 0x16d019a683abc1b660952865b88d7c4d0a08c6b96f1fdcba7a91dee6885b3fc742bf61fd59ae724209f89a9fd6e3988f8d5bff95c168d887f6393e093d20ccf2b98f6e04c3b314c3642523965bbcb1c67751205883169ce772c26148f0b48504c39120b7c8842cf442e780c318f56ecfcdec5f0246f95d550c4cf46782d6890dc80b60ce12991baeaf13ff593fc4277ffc5e63fad8b75417afbd8f4f68f21537b9e55c444731fda2d2352242e708cf77ce705833c7f16dd553d05c6fab4f71c42123c8b6145e5fd478aebe57c3fc713fae21c5aae08b3f37b10a155f91c131690ae9eab4e7abd92f7555b17cc759166e4c4520095dc6aa11c57eef38a7be29c75b90ee729a4e8cceec9fc5c7bf9c6b54fd8e776b2267a69530271fc80c12ae55efbcdeceb02ef60b93332ede72bd7c3f0fded09e71be092ec56b709e91ed8f9d3f61ccea13ac3f575b4f1a61fdd55b6c84871fab906b12e7fc7a23bcc3dbaeb332243a5d79847009eb0b4bb39cd63f332243a456f6a21c7acc8db709f2233168638f7b298b77b11e306eb63df9b255e1589aaae9e9e70c63648758eb729ffae41531217132984de9136a07))
(pk 8 33 0x9833d7862f93c97dd5edb42bfc44855c02c707ed89fa14d60397ba28f5541b37fbce7f91ecd08d4f715279ce3335c387fb38673bcc6a1522137586f8bb6deca621afc9ead115721a15b0fd7947889455a7b29a0bfe197aff48b66774b506d7ecdfe4a0117d8ef3abc6a7588aecc8ae7b4083c7bf25f915c8446eed466f23ac8bcce7135aae508f62e532d8cd3c4b2357b4bd175eebb0b83da4acb71784f7e83ccabb965bfbb33d9c44f1c708b9eabde60bd9c396f0a3d22d263ad8be533fee855b673a91eeae16afd6e222111159aded5a7aba162159))
(br 110
(pk 0 0 0x0)
(br 92
(br 125
(pk 4 10 0x36c9e3547a1d7e52ba86d2f7)
(br 115
(pk 9 35 0x8daa08ec49f934227eda4d0aa147f6b1bdcd4310b655d331fe3ca6023a7e38fc6dae2af96375587e1beedec27bdbd35c8ad45641a05acf7f67645626747cf050726393298db6cd3558adfda36e44693e320556260ddc97c35eace4893b2f3e1c872359243a34d6a99d713fd8894c2216675e9ee2e55b9478e24c97eb1d0355c6a4ea1d3c45464c764f3c1254743bbc997c2375187e16227ace909442b6ab6158546bc70bc8e2d82b708be2d9abce773f57d56bf7eb2a390a94dff5e29dfa174794c451a31bdbdfcc226d4a288cf7777e8565f2ed1edb2986e7137e11c5342de40bff1a6ff87799ea474b06e81bbb409eda3805547318b8d5e33c37d6cec70e40b44c7f3cf3cb7d11e7b197c7977b934a3572d7934349fbd13953aa35b2e6bc02e24d3b51fb1a76b5616ed5e79dde51e817a5596c891be44e8aa8454c561bf0cb6c77b8d45bb510f9bf05be7745cbfc986e5d5ffba18f75496856d8ad485be8804d33455e16a8de5025af98b6f34f11284449f844a7f7c87ab16d79556efb4708ef27f67e15a7072c679d1278cf0cfa253fba6e79483726909a6fec40e8e5b29efe39e679ddff3b)
(pk 6 20 0x4a4f579eca2d7798c56abaf52a097508764c2b5b53a14a44b250b1f8843daef7c905e3c41f7bce1bce6b3243b86450ebf)))
(br 116
(pk 7 22 0x4339999b56341079b50f0c58cc44c55dd237ce8427fcf9b5ce04f8dcf61fd061b1f9ef6f2c73aaa192ad82a27fd87648328bd806341e7ab543bcbcb7f6e30eff827dedff3f98e41eecb60a1309d5af1890556d54acaa5f368bab7feaf9a6e318a08f7d338e47d7)
(pk 9 30 0x17554b67fadbf45eaad8add0e4dc6015182c6a2fb5c242a16e730e62e33cf436146353f9544edcb7173d06c7e7ffed087fc7ee99b6e8d55a55267aab0d9d3856655438fccdd30261409429e3302c6667ed39da6aad2386cc74f1500b5b05cee8dba4f33da330504f96c9cb00ffb50acaac67383c3608c5b79c3627db75fd706cccd70952f65c8136e5b059ce7f64dcf1984c2e12562b43d8b4a2ab8e877ca8f111f90aeb305b4c12a8828f66daf38bed220f767e0b43bda15b63d931fecd73c60bad96f7618773d6daaee8efa4d70918942a75f08f7047b4f0c752cf1fc222396ffd8a4be33b91edce8535c856cda4c5b41ff530234b2e6bc6c6bef2cfd9ce53058555e08cb657ee6656a33435bab45f79da44c07059cedb20d6cf48528360ddce481b4a64a9278f5983f008da1c4de7c306ded6e1adeda4b94a52f22f43af82bb611ff2acf54cb55b0a63dc3668900e0b5d1621d01d72f281ff12e4714eb804d714d992c16871faed58b6ffc92be33012da194d08e37b406d9dd207fe33824f089f8cf24d1d292de7422d8e74a0f4c94ae43f4f43af3b)))))))))
(br 112
(br 145
(br 123
(pk 8 31 0xb3e093d6664b81365d3c810b654ab6984f058e6dea2694979972e272a3483390f9064bbcd1a4927a0476396e972ccd2de05655e89fc9bf974a05e6493886c956b1654cca8e8d18c3e0b1c94404835c9f9067adadb4d9ce6675bdde6728fc168d5d410f8e5dc83a70e56f25c02699ddea3f0f878e5d890628ed16872d6368b695074de953ae974ee924b333d15c38495d2d9d68155bcd36f5e7944f3c93b456691d419be8c3f359dd01a04f7c8a55dd36a30ec6c7e5b33b726c1b5336c58db15ba951f9e8763a80d470736d365b5b8ddd6540ea98ac471b6b9531f0b6515194c0173dd0d89f1f84753b2bb42b298280a39c6cbaa2854dab8a4f956cb2cab6d0a1f436b8477f0817d49b2d94e876c44f9d676d66badd991)
(br 109
(pk 7 24 0x872f9ca3c796bd71cfa35e948f7fc3f6f07fbf0c6d38fcee688ddc8be817ebcf4d8728168ede2f79c192417c7a0dfe9b14b9ef3469cfa18e7b79259a02015bc742360e3c3fcd0e87d446b3fdebf45e384a62f1b3787493cba8c35d19244de5b5c39c95cbfcde7ae51cb9f928c53604dc9d66f299ea790d74a5367a44127cce5dda069fc0a61437f80e6f27bcb2911b7)
(pk 9 28 0x1dc7735c3aaca6167ad8d7e50c87792da5215a7dc125477782de4d20bba0529e4bf4877297825877793a3027fba7970f39235253940ad8bffddfa88da3a1eb873bb94a8a3cd7833dc0b40825269a306e5d56a3691d80e26512da1d2c6b41b78d6236ec78ecde29ce20f35c18fc12cd28b629419ed2a74dc1873260b77396e41fbffeecd68ef329558ef49dd365d831d3f44a9fcedfe0b654076b951de7945565d55a9539bedc72e7734e0c83db2e6cb95d3652b760166a6e31712516baac765b298753c2f3484cece5e3c4b5b0e9c25141abffddf0024c965b8507f6c77b90997262ff4f718ff2cbf4e20929f49bc3ab728bbe5b27a5eb90a2f6543e2e6149ab8962384b37a3cb6871f8d4dcb27fbcdc03a1e6c4f008e5cb94bdc3693a3b137fa98a70c4f6bae5df2da194d950587c07f51a56eff4dbba0e3f795c9e45ef3e3c6a5366c673e1d077f403f91ea6a18eb691fbf60cdf776879db6d4d96c1ffd172db1298bd1a7954772e46a03b94193ddc038ec950c6a2fca906d377bd5a5e9a41f428742683a4a34ef513e0b2d86b74ff534da19e91)))
(br 110
(br 106
(pk 8 24 0x111eb9ce3611c15d7ff39ed258cca8284e3e35978e75321ed0f7fd2c6db9c9872dd6d1337e6837ee05f0a94764a8a53c445e74703c2220910ac3669bc0fa549cd31d54c96c9992092c824dee2f21eb8a2ff4a29b5c2d25ccd38a21521c97fd9ada531d6e4b9418f7714d3c778d43101278cf23ff57288d4ab9ccd1f09de2776d251df240b18dc93d0c5429938bfdd6c4a1faf)
(br 154
(pk 8 32 0x820d8dcd911f08366aa7351d4a8f105ff0635386709394d188d63e333f6b9062c63fdcf3c22b1d2110aa19d68d2ede792e1f5b03a67ee9602c67a1fda556db2587ceb4693b5de9ce1c644f5e5a9b4c37c788c46112230e82aa24e37c10a236cc66d64bdd2e8f3c3aa6ff6687da5749d0d4ebca73827bb11b5ca387205f214454960db34f0a70a1b384e779446311f94d6b896b69b4309cd43ef535837ffb4ce93c8f02b3261bcdb7aa294ce9d6cd336e8f5e2a2419f88f674e3a9443ce36990748cd3f4f163de078ebb8ea8677a990c27319adeadedb1e2451e7177dd3ff5ce71bc44fc09d5bb833b2b631cc81e4b5fc8469c6e938741e6b37bf84bb04a9d0b118cda6538821f5894c9f491e6f4b03d75dc534f99)
(br 178
(pk 9 33 0x4794c7e1f3441558da5de22738cf34852f4c83676db40da9bcce613dd3344e27c51ce7b4739db42799272c36619e7923ba51a894449fa3ca27ec3a83113469c11d23c7f1e636918d436485a725819ee3454dfa434ae2428d575935e44686d1c1b770eaeabc6a535692930cd4d077e5f9fb3cb4494e7428c50e539294404eeab14cd686b13699963fa224748205b3f3101b46b66c9b419119be153c729e2de70ab456a992d04e5051ef7ffa13912b614157ed2a145caee6d2b63ddeca9bc448924bf4e601e9c4a7790d51d5b761c534f5b0147e109aef77fc66995393682532d9ce4a4e2da3ddc22774d8e8cc2fb7a957e888ddb94530ea6de6535050e9e2996de2af46a6d040f29fb1cd0c07bf03a5fad137ff191e226f57b6bfc96729e2fd1987492fd6d87c8dd089cab60516e9c1b263951fee098dbdd7547f5bb4792901ccc387be269877700e3493e35c01b451a4944d351ce35a110e9df4709bdd3c23)
(br 101
(pk 6 22 0x10a354dabc51d119ce08d7ecd6d9c4a780294873949ef74177004741f41c9a43b6c14f3032985fba00f180eff)
(br 90
(pk 8 24 0x8dc4b35dd95518fd06046deef4788851d284e6a207fff69a13c3389ad20d5a491a86d04d1bfba0a9bd957ca13d695a732c6f76953bbc9e965d3890f431f82505de91b245ea72792c3b2a208d2d59acf03cbc078e6773d7ff12eca1a98d70885a6e77189ea03569cf1cc8f2ac89cf56a18e63127cbf394474dba3ba9b2435fd2b7dc9f1a43324bd1af7418d4f7431f669bd953926e1cdd91f8ee5e1f1ca1ed)
(pk 9 33 0x839b3b9a46c92a735f69ee53c9163bf0cfba68e94855fb5c36b63796699dc332faeb6ca6a714e0ca2288fe1d46d6d783289cedb438835327478a3e592c189e75c6c92d1cdfee43d3afc041f1ae6d2a0ca241e55e5a8da4074c85f876b13e5474792c6a0a1a2f29bb5d4ebf2f8d4956ed1e274ba41938e9e21b17ad8d746736f2da57e3ca982bd0772fafe0c7ad6378e8049b1abcb8721cf6186f8cd734dd4c8662f256b97ca7e724f70f94cf59537944737aafd0f69c992e536d329e003b4def53d09d41272580e871f8a69575e5d784ef35ad6790af78d0fc02b6ce7854c86f0f536b13de4a6ed02fd6bc8cf809634b15a5f27c4a73b345e69b6a6d7ecabd26f24f72b66dae4a0094f349bda3e5fa6fcb056ebb25d2502b354e4b17a09ceaf37b6bdc69a0c071b08c1980e5f9bf40c51cf34ab8cf2dbd0ec4a199ba38ef6e5a5af84ea38d6e51f87cfa7fbbae8527b6a094ffcbf21d4f3635416b3d323f7fa1a34ff4fed34e7c3617d79994da3dd2235fddb46642eba3cec85fc9f2406e53ca9a34118037467e2bf0fd3cd74294c073949ef43a6bd686b41258fd749ebcbf00b5d287ed369f0924be93a75815c491ab))))))
(br 159
(br 54
(pk 8 25 0x763dbae997125147814dbcb8e243c73649d6e9842fab72e94ff7535a9ddedac9af12d1b8d3ca6917cd236f730ab59257ed17a93ddcb8d694935d4c4397bb5eec9c6af72fe58d3494b1814c22fa8c6d987bb318528da6e2f06f687d1355e772bdfb7f8460fbddfe73c2b5957a08b2fd8b392ad3fdd5c631eec771d42492a338eb4a36e3a802a488cd02daf3cb269a9c2d0081ed64b9454613911d5e91f93e6538ac3eef2c81e9634f69e888ebeec93b0814e59cf42bd9eb75692e698cf96268a4d2f814c2bf2c8239b)
(br 47
(pk 8 26 0x3242a1f5f964b6f579bd12d692c271687bdc4dfa146e9a7b46a4f7936d384aa7512d951c6aad0d90fbdc4ceeff7ca4f345e59d6b189056eedb74b1a6eff42bdc9e2635ef3a94e7fa9dd49e4a2604b585e1e17a886b5d8d494975a2feecdc4b1aa9c72c277896642adb922dbd2dc77da4fa4513b9ade2055bbfcff2772e26757bb3107ce8ccc619c1a705f5696510ce9c6fb489944e4ad25d71069d9dc90d79704fb57ef4179a9d835bab6618f055aeefcea68a8de66b288d3db74a5b63aafdae5ba72e9da646a0e652ab67aba86d363b5fb8cb22c7ce5bfeea154e4e3ab5d991)
(br 61
(pk 8 19 0x134109e917a8cf40f436b0d74ea269ef2191039852651430fed36ad84db4a7f72b1ad9d990ee5e1f07c984d929e0f09c37fba8eca5070dabca2229b29b270bda5289e2f350e7be34939d43efd8217cc8f7c926e6488d6e773906d48a75c03f2e6b6664b09f90a3be15d4f5cb89c5642ed3bc567adab66d593f4ec5bef84a35ad478e6ff3b965e6a7338225614b)
(br 68
(pk 8 25 0x1ae945a275fd5a030d9afee2668ee3751a7462b0af69a47e2f53a0945ae850f86269fb84e47e52ad0a3b1b217603f3663bb1dd5a5cf2da3cd8971d40e5114bf6688cf92477a3b70b37546698fff36d139675d6edee478f999c4a4947df25c525b948475feb92501966ac68ea3ab24c2a6cbe578efe6b701c7e1b4d9246bde0149b435bb2fbabbe7ec971d40e524934c16512ca8d624c8472acfdbad69d317c80c124bf96699121d988cf889c938452e243631419b058370a713c64df92ed7ab4799cfcdba86ecb134deebf42eb985df010d7a546146eed13162ea7fb319b4c79b4d24e9c2b34933f34a5c75026ad2797)
(pk 9 27 0x4b1386c985070283ca8ead3682bf71c8df3f53a095a1eb65112fbcf73b978ebfeaf7180f5b7b8fd3720c334cec87dcba9d65cc294753b2192b58677df69c2af4ddea83a1984e70792ac896f42b7ae48151787d293dfe3f2c8eda38c66b1cddf326d223d0ff25eeb71156b302a9625435b6d1cdea67df03e70a9a27c9eef2c8f70fff2a38d3da7a5fc306eb43f47bbe22b729acc7a83364c0ab5c1e0db30fa55972bccddcf59b12bd1d8b65625266b2c8b70c9b8fc4fbc1699ff8f7970ee2bd2b724bcd0c7ead750ad92354dbd50c7727b4da445587a1985fdb8c627f9d55e9b8bdb42ab6590c66ce79cb99e4da5c934b6928135fc859ab72e7e11885f9b698b625eaedefc22f94ea5b4d89f3b844b75a739d6436b257f8156b5189f79adce721912c6773a879ae7b3706c44d783ba6f211758adfe1b281351a6d350d6fb4597f8acb7ee7f86dcba6d993dd)))))
(br 166
(br 177
(pk 8 22 0x19cb0da7f29224d346837ae17ccfabc83fadda3924ec9a39fb2c4d668e9e3f70a52765d4b76ba5c0db475392501c9ab73b9a64b9d9ae7797c8306bf3b91aaf6b3b18d984ec8ec044d99a8fe4b82c0064f53a68bd9eb93aa0d2697c2c80ebe4876f764a34b113177720d9920280cb141cfe9b5b81493e784e4f412521548949ae4cca7c912ed106cb3c68cc867a3babbb206d1cea2691f7d7f566ba6536fed01afcd1ad)
(br 167
(pk 9 31 0x4031b569af067542bfdecf709a64957afe62ac2fcf2b5071a2640cead2b3f360f42f5c4d069b709a75523361199ae02a7fec59648b3032989a6ebc0b1cb5c2fa6c05e7b78d7af0e7ccea3176468b5e1936ad40909ab76397fbccf5a3a0fe19b246d5a8143299fb1d7cd1a2175ebc664c7effb4d9d979f2696c6016bbcf2bccc39d779ffe57cd802b26102c83fa91d61f96332539e58ce7216d837ee31132ad640db3ff205e7e7836c268ed779eaf9340b8d002525f0bffe166af5e078fe0eafdc035692e58bcf2caac147579a6cbac28d5585f005994e48c475f2cf37647edeab67f1df0641c6aac0a338629bd79ed20db789dc8cc4ca64612ba90386760b57e295594dfa29a59353d56dd37b24845f35e9c3575431de6c2f932e4ed23da07cde46cffb4cd9d0beea379666c334fef3e3565ee4da7669337aad27)
(pk 8 22 0x17d2689c010cf2705afd75ae59a20049ffb9b3b2f6784fe66102c149b3327a9cce5bd9ef3344eca4d9fc29dd7cb00bff4779eff33f3d7ef67bd47446bf7b3c5a4bab7b19e76eca52379f139fe270043db6bc9e68a9d0d0349bae198d87c679764b8f72c9e169afd8c4f726bc6900cde4300a4ebade262b04fe513ba9e97769f2c8d51c418a8eeb327a8d2c606ee97b6b2499b968e0d75cec8e6596d5cb25069b2e54f9f3f81e2fa6c2a6f1d619e799f6b89a36dc2fb4d0bd6335c57740f4a1dd63262c67618d4fb4db925d4c89d4e2c70db5acf47c3dbabf4282d0daedaf7558b9169d8246bdfbd63bcc9bc49d58c174e04db93fbcbf09dd6b4d75ca149e2a3965368517d2b0e9)))
(br 173
(br 202
(pk 5 13 0x1f5fb95b50751fda38d1750e9dc1fb7419aef4f13f)
(pk 9 30 0x3aadc62039eafcbfad0ac03aea73944b4f0be42a542a335c4f9e9d48894b75266acbfc1e22760ed5bb46d72afcf56e5e17dd788f489ef9a3e279d5b40718aea166c1103d7eb3e689afc4be776b9e835dd07a2334ceb79e4ba0407347c56ede02c8b9483cd0eb569e3151b31a28f4181bd735e9eaca72241cecb7771a35a334f08c47aef88cf43f85a1d3581eaf213abd299dc49a3539e5e91fb3466b34f2c85e3f78965741e566946aeed36b7f2e43f8233971d46c18fc6ec8934c84d2bd6280cb21fc3ff883be64ba8c349105d9f01006dd8ea00b97bfab0de22f3f1136d07823168cd569ba72eaadefae5f8eba4d20f3451acebce9db104acf85a17cfdc49249751db9049fc7ffe7672e750e83c76ab6b9ac3fb73d4a1d6dc56ee654262c4c599a69e4693c0280c2d6bd6c0cb60ecfcf46a7287e5e163263e1ddb85f1e5334b627a8378a3c961816930f0bdbc13a722133a856b63b29b2bb4422526689dc9e3bed5fc9a12bdcfc0778b62169dc1e7a6f3956ecc661ffbeb95ad2010b4e53d37a0ce717cb2531cb1e961f9ca3359a7b485f5e135900e966f39db7972dcee8f648fcf4de234723))
(pk 9 30 0x10c894ecc773b251309d3267951caf48f4b0c7e2336b04e3b1b718e61594ffc0e09c88096e3bf70ed3229a5a6cb2f717dbc275b88eb8769e53b5d6e78ba84e449f0a111da128c16913d1caee37a7b9c7baad061d4d94d4177c826203bee4e963b4f779b40e3593d563b4329f88990071e0eb689c2cb924d4da3c02ef6d6fba13a9c5e3e05929a66f5dc93c4163bdd0c607078243abf75264be590101ddf49a828d42b8de59a21b26ca6e499ff5784e11a9c58c99a39cf3b0290629bf753091369740703c6b0fea72fcfc164f7514eb8a24467d463f697112920e889d4b189bbca26bdf93d37566bc6986dc0114475a4168839ddd29a15361f3a8be52a73d388733ae02fe53454e27130eb30052e44a7a305ba381699e6a519d28c88eaa28676538fdb8cc49d5137805d6dd9ee2c86ee8bca64b21134dc5f4d96ecc95b59253bad59dcd71da7f983b5d5c8beca93a2694d20e62852efa83b277380eef87c5e4226667708dfbd8182b751d53daf5a5b))))))
(br 157
(br 77
(br 158
(pk 8 24 0x2989f5971fb6cbbdaae3d21368e955a6f300954df18c6baf8841bd5046ae215187de62b2d8143aab326d260d91c96efe6ddf3f4f48900924637fbcc8564223da169eb28a09246f8c7a437c2c5c73e481f7af100a08df4dcded890885219b0f97634fc402f2c893f57ca6bbe86cf68df0f8750489248c6e242e9964956ccdb724da142a7f34c02f303936aa1700a65847a87ae0b7e59643e21da17dfa70a6ed3368a8aeabfc838742aff131710755724948ecc2cedd70cfcb751d4f19b0119b4f7c422db0e48dab33f8ebe6333a85c4d467f8a94da5376d96d5ee97466535727)
(br 123
(pk 7 18 0x1632d855b61b9ce17288474c9745bbab3789a691a7f55a06f35233d721d18cc145b0b85f3994873db0a8ad5f7987d0d64d22657bf32aaef50d4652af89f07a0e2d93798d5054abc4b2a62eb302a3c5717b9)
(br 116
(pk 9 31 0x411becc87861f2996c05b34202d0bf4a65e2993175ec4f482faa43fd07c846fa9a4677e06527e931cf661caec53e72ec7a1f682fbcb1fabdaeb70d974d1a998180b014696ce5198be0d5c57334d8fd03051ecaf56139180e40fbe5d6d6b8bd9d34cdace1c172c2c4d3266ba61391686146b8d2387dd368804da87fd0e6372a8a83c6a86af7fa0186c5f1348d3248e6ca564f45d1585aea34b2729f840741bbe6f15ba687da82f65517c029913438df0790a0cd9dfff4379f6b3c55590d81473fd8b191c7b3fd648d8329815238bc370dcfe33524d95d0f00c5919abaaadf5c9fcef97d84011666cc255421b0f8d5322b17bfc1e865226055b10f372333c17d6c18c2d4ddf3122daec566f79d9513e37dc61b1e8f60fb4398df5dabc625843f5487ef90e560f0a7b4b1bf64e8ecf5349bff7cb747fa9a11a974e789f412137b32ac30a667b549e58f54cbc86ba43324032633e985f0e5ecd67c1087cb53134396d755c33572d909c5df2980e0a164d3b562d1cae7117cfe68e1a7cb77d62ea69a7f3317c58eb95cd20a530387f)
(pk 9 26 0x4695c166f1587efd78b680e84e98bce66d21baef949b427e7171a83d922bdc85e872eda4561f295ccc9b75c012dcde8194abe42490dba6ab77d0a58985ae5f3c55f1a8c601f6ae8546f863573f459e7e0a863db0e7e8bbd9df14c1b8c23aa81546390a9040a58d0e93a4b97637c58c7acfc3743c1c87af8f5e9af62deeb08bbfa57d7618e1dfc257da3a9b11ec2ea85a8f4dd00d5f1be81a1148a7f46a3ed10fc520b1bf54ae57d7657e1d030fc302c168baadc9e835fec3bfc2a3f213d7cab90f9c23543260230dd8ff465881456aa8377c85239841b00dd01dfebb5545fade0f1678077acd6167de53f76977a63d872647b56149b050e5b135a8d075f2a9ac1e5342a0503e1c59fe641d0eda2e3d413feeabbd8ba6b29417fa479b1f1bcff37bd5ba642a6169a050083c5657d487d075c2bde530b6269dc8fd18b9cb8242b90f84743c3362da824ccf66136d29530987de23507a094d9273b6d32b959))))
(br 87
(br 109
(pk 8 26 0x3fc028582a82ff07dc90667e6d560b4dd93767ce574c8d2c6a48d02db8a7bea30cfc10b94d26de9b60180b0eba41ebe29ac6009383c92c97cae9bfcbeb9392fe197e395ceb8029d90b19f419b34da39caa3345df7cae99242a86d708c52af823518e5721b1773687991d5727a4c0b8a6eaaa5342cd359f13395463b2923ab44aa0286d75d09ae4530559f39411f5ffcbf0280a361b945a3f4c2ec350b9b77a6e72ba6a3344925355f437cb320df6ab82d016ef1f85d1e7a820ad1d5c055341bd541c1bb72977caf9e9321bcc7e2ec9dfaaa59e013b3f462467854ea270f0ae1e024b87e2d2ea89763de60ec0aaebf469d4d10b439f30094aab5835aaf55ff1)
(br 125
(pk 5 21 0xe779f719fe6a5b17c7e3994c302907550e5d625461ac285a599b6dabec9)
(pk 9 33 0x54152757cc486c2a4e7a0b7eabe3f43b9c738ba6e9fd0a21436b76d9634dcf2d7f2341d461dafd1eb92c686b741db65f79abe8193a99078c27e98ae370e72700a9b4340c9abe31a6eae0ec0b365b1515fa6139f80b0a83fe09ffd072a107051db6e6cd43b0b958738b8d504b63f40dfab942a1d647faba068374db6594ff7413ac4b27300a825d939ce3cc9cb3fe7a535e2b500abefd43addb7ae007cb718e4bc02cf5370e7c6fcea1b205518ee6db608d1a1734423b5d4eb91ad51749b15bf1ce2e5351ba608cd16d8ff739d8ad5f6bbd839ffef97ea47a3dbf359acf0d9003034fe39df8b6b2d71a601ac6db798f61c4917ba46b8d4d2a9d8bfba1729bfe5a88e4d956fd5f47a1dae177fd382c6f6ea9ca7950ab36d783afdce248ec58efc6308ea7299ced12fcecf52054aab280d1e87bf2aa9abef30bbd869937071cdd39c239ad1aafa9ca693a3b0b8b43194d0b55c2dbcb519ce1b29b85d23b6e6c119d4f47a76cac8c2f5d299e9a69b948c7725f97f952fd5c76593dc32d4768757d00d1a560c71e1f082c0b1764aa00ce73d2ed67d071f93ed20956d4e71a94d3708ed7c9)))
(br 110
(pk 0 0 0x0)
(br 92
(pk 9 28 0xf3739fa0b0379c3627c7291854b62685a3a15727fbd842213bb53b3cbb3d2c65348de2f31a855374d9eea94b4b5c2b16f5ca41bdd130ecd2b922369945b6f300dd223bca7acd6a72a9be852dd9fda9af23da10d3b4cc9fe270e3d8beff1086e7ad1e6b79ce127c565d9a4989fe6fc5f28d5230a94d6b8a6d71591a9b0dc4cb18b61b578165f2eac6b1309fa7e77cc41be8e2deb8f6434e11cbb0f57697486188664a6fc5b20e0dcdeeb5c2a86db77cf609add394a150e7a35159ce822eaf9cf39ebed332af003339d14959323649993474f5c0a31f3cd7feccae8e433526e1e9b3e527c838a84f686e76709b56cf34d83d1a510dd376ba642e1534e0190f6d3f81557da4f5d3744ec4c3639d6c1583675e24ffe658c9b0f34d1a4d9ccf3d75332b0a41c83adb2a2b299af0c360bf396ff1ecfef30e786da5b03e6e9968e0b9a8fd951a7470b86ef3bfe0676206768d20cca7f0ec5d4bc41b16ccfad8dc60b97cfd87381a34d37994cd82b3b2628bcc730774825bbf27)
(pk 9 38 0x2da7f14f68477e89f159ad6c4c2db0f766f18873af2ec39b46ce10a91a5eff1aa1d5bf10eb69fe9cda6f818a66ec87320d755853f854036a40e8c7b85175ee09feb53b0b67ebd94dff7eb5178f676552684555b919547bff1ed094ebe1569d561b3b3f69fe763515abd0427c98b8d73b57d542a8513c905a7b1da935c8255fea34072adb8219fc23a0ffa51ff234ffaa0202bd6551ca987adb571fdec7b1b4030b1a9b0a26468d175134cbfd00cfdb5c02a446febcf3f6ab0d8ad0a318235529d7cd78184c16bad1c371a8470aa0194945ae7b29a7f4c8e4b7ff3b00bba86265f1ececf4a6b59e03b1fde7816a436ff008b18d4dc7b7ac0b31184f52e7fd7c5c4b9621b40d077e0df431fd1b69ebbca3490b5ae0efbb6b0782c0b750081f0c191c4b98b24afcc95fff5fc382e8d1ddcb3)))))
(br 167
(br 87
(br 116
(pk 8 18 0x1e76b5cf27bcd412596dcb9a7c4f177cbc01262bb320d01ba8f6053a96cc492d05c494a6e1c18e0c86b3e7368027bba823f36c38f65e3db5fbc7294b31652c55809d4ae357797c7ebab3a7a75998bfc4f11ce5e8d3db1fc2ae8bbd9aaf9feaeb63aa0c02da3f09e943bbf9758897d7a720c04f4e7d9d15dd653f4c3df957ceb9a57cbc7bf3897e33a65f2be66e51d6467eabeb672418cf8902e6c5bce8f60a4b3a75675ad)
(br 109
(pk 8 25 0x8d3cb06e64170541d47f19f3d07e0a18db60fd452941b530b1065f72f67c7a7e9dd020979eafa9c6300c1bcfa60dd11c31eb9413e921b1cba275bbe8cf2015cb973ab5e140b2951e4858f6a6c364f7050dc9713ed73f09480392f13d3b1cbd1bdd1a79c192e310a8e40a1b4b0be83519ca86014effc994620c5c9718a18c6d701c0216b9bcd0e72f1946ab3ad6bcae47e8d539c805f2ea767a09ea6ec127aa88eba39ebae3b3471686ec2d05aee4b92413b3ca23f0e485a0d933ee9825e62f80a1b3959f68f063da328dca04a0d475a3afc4d721ce51b41bc546ad2880839c905567e6d2366ba672a1bbc877439a3995719356eecb186c4d26a35fef535e65732e78d0bdf)
(pk 8 30 0x96f258eebf46ae33c9d8fd9d691efe69cb6ad34a9e1d5f29d4c3d537babed48c1b567cae5dd23048ee3b57519b6cf974d4d7293ad38a425bbddf779c4bc9170a574a6765e0ee58d4c6a2f29d77ff6bddecbbea1d4f45cb20964a467b7ba51dc950711bb5e283b255b67cf45ea7cd00b177e94dd0ecbe083bf206d5ee5070cd93a175701ddc7e25dd3d8af04ef8d43ab473179314cf5ecf51928ef754e59f2677f9d05e2ad9b11ae37f964734d9eacf9c500651da29d6bc469534460bb93acb62596548fd0495ea4193270ec29d39cedaae2bcdc83a5de131714cd427070a84713ee377ca4b27feb9ec172f7aaec30827ba729d9d74467a1fd92b3e5b3de69d64b576bbcc2aaf94ea6668b4577715eea1cb24a522f99)))
(pk 8 30 0xc212c6a1679c54f63de929138ed0fc9035fdd1928d5972ede24f401892ace8fceb424bfd20fcc8683af9e4a7872309e1c864c7449f34bf25a1c6af45d4b3d5c945eaf39ed050d364f438b8014fe7ef69eca9caf2ab7123932aee7bf2e11cca9384f0cefbf098a8524efd0aa6eff3dd7cf7d7379ae7977138630265614d7f3dcb9ef7e7ba7995150554bbd3728a584fbe1313a19d94e6f1fbde6c9bdb103fe775f89cff13b6d7e6aef00fe839e945df434d9ec2c6bfb86a3b1cd365b694fe4f2893bbc2e919ed4c6f395089e77b90cac3f9f40dc6a368ee5cb672ee532a020def291a2d21ecbbcf05bde1df98e5fd3d9373fae4871d7e5dc0113afcef067a89a0e9b8b86951875fa0de67b7e8ee7678e73fa3ca72ae42ef6eed))
(br 155
(pk 4 10 0x6f1aacba06918c4966cc2cd21)
(br 159
(pk 9 27 0x6b24e7477699cfa1a6de46f9d13dd543e67c5c3b15cb0e7c6f96ccf85acead4ef747753bdcc773d11a6e4d067ded7497df3de1413b494550bed138ad4e4bd2990d6538bed159304e6bd2efbe51be69869b8ef4e2ddbb24df85be8bbe6dd3889494c92899df526752c178034297747f557aa4e95424922db9f309ece1127f5b6525134958927700bf45635bbb416fdd86fd328212542e4c947b674da2ea328824bb4115cd8121709f4a0984a24a99259dc6f9767765c1e02e9b189d8beff224179344fbd44c73557b93849ae7eb8730504a9cb1bbe522b1329c56f63b1a73abaa74daded3dd36514febf189b967094b2a86557b61157b4b70a430fbbe857aaf29ed47f30879a667ce555d40944925d37d4e0f41cbb134cf785a9316e6c2b4f1474fe0dc266bee1391f6831da7617ffce7296b84e15041e99c9)
(br 165
(pk 8 27 0x1ee6125187cb6d3742bf45d8bb8344616b6c128496f385c26851ec5c7b2fb5d8e189d85cb214c91cd5e6aaa4c1ad53b31d23db0ed44f3a35620d89a131c76567a8dd6c552e49a19348517d9a5b40da3b5c859fe0c0b805068daa39944c2b917dae9fde5cf31c035497217ca8035b3d8be171d8d6c026239945239a6f21b4ff363da919d1318b5d0af57cab63b270ed2cfd3d748d35d98fd8cab36522ede7931efc86c5f2a9e79330bb18084e7b676ac555ddc86a97ee55073c74293211df7f684c12b91fbb4635cce177c12c9d282db2921584761befd0b5b683d1251ee65ac19f04a0c2dd57b955ece7ce11de9206d33d634d45d10060768abb52c28d579c93cf9c433217ef)
(pk 9 27 0xd392818d3da3d984020be024be4b5da43e35291311283344974b13895a39dbf4ee41bbf3436ee9db59afa749aa00c367b55779d9e1bb36e975bc767bb9fb4e3b8030696918d27b53a0cba62584d74d0c7cff7a85aca9bd234dd097477d73bcecf6c9309591a8379ec7b9002770b5fb7497df16313ae9239ed09309c779b84e2bd785da12e0c993177c1ca360eebce3da12513149ede7558e66effc8ba12e62efa0324bb1bfc37d13b4c78336d38ac94fd2661f263c9a2a89f9852d8b82e422ade7a6c974ed392206a70e646449086396136aaeca7a74f5975567824ac6f85bd296258b6234fe7b8df2c565d46ba830eda6db171a6a24464226ee17623ec6021d9ac2e4b15aede53a22c6abf5a39dcfd68e3ba74282402166904944972c6af68308edfc273eceaddb6d37543b17288ac4b3bdd13da319b50dc886844e9b02c4b88d795a382489dade0b19b5d4fe69898be39ed4372f7e2ed536b4b1d36d37b8b3c094b1442ed3d134dbfefb5))))))))
(br 156
(br 137
(br 134
(br 115
(pk 9 25 0x165fc8027bcea9d5f9d78e53f99dd0744629d08b4a731a0463e74245dd59e3db9f1e5ed6f9dd8e758e94f7e16c350a1d17c6454764ae9fd00346bf80e0946a9c3ace79a4d3b8251a5896cce7ed975703e73bb8ef8e390e424bb18ffaa74b15f8e83eeb39f19dfd3b3eeb88a716c650caffa0979805a59d4685879febdb4d388f7563db30299dd31ec2c86427ebd9d8123d9dab8767b5e5a32df0f8f676b21d9ecac55809eee95e2f867e190a36fc33ebf159ce918840e570dc768035d3f5956e3c0b674fdd293a2658a34e213759759d6ad6ef8e5d30dded2747b850d8cfe153484b2bf82c4e4b5d2191af61abf3496cec39f393f65b39892cc0d2bced9c433bf2f43dc68befd34bf4d357ce6fe10c99d0ccce7d0319df90ced230ed5c839077b43384e7ccd231c4ed031cf571f0f6aed8ae4e0f8bb6b34e2910cd8f3a6b53bd9ea4eafe63ff0a292c0be24ae24b31399d7e453b6f)
(pk 8 31 0x45176f146bcde459ab3357d561afe08df9d6ff22f2865f1bb5be1db38e7ef97fc6bf89b6ee9afea5d0c48a3b2ec8a344c037eff559c9e61190c74223249067313b0d8bef50dc3abf97f1906ef5c3a8253130086dfb5600f960231db7d5c06e450201799dd18ae1a336503c1f13ba191bb249bd4665c70bb0c32b2e055bb1c965ea9fefdfaf724abea30692a2b1ccab60cb5e141b899bdec2715dfa66aa1df971279b3a3472bfb6ee87c118ceb63760fa49a5c4869453a32186bd50a6f3d995e9fa79b785402c719f59753a29d619423d2d9bccc0aa34b))
(br 154
(br 167
(pk 7 21 0x1ef5ebb7b576ded167911c584f7427a72234b3695845bc80c642cf11ca751a0b771ebd3f205a11ed11b336c1cca81027214afced0fa055f0c6cc841a5b3d9b44eae3b9bd4ee719e19eca7099f)
(br 117
(pk 3 5 0x5741d54bb14d6f33)
(br 157
(pk 8 29 0x510692aec587c3740c5f02ed2a286533b2722f6cb62bb4cfe1452c8c0b7ac2d15d7616c52e35d270ba889f6d8a3375e514c687ce26f8a5d16eadac172eb5932aebe5fc5df5136b64aacfa34dfb413a883e1d29705b5d5fc4e1dd25d5316266a386edb1b1270b0f97607e2ed57c254dad38102dc594dd0f8bb6abe0b8b4af93838bb05d509aaa04b6862baedb49753a0e32358b30a861686e3b5bebaa736c1c1e82536c494a2f6436640a1)
(pk 9 30 0xcddc0f739085a592b8e4a7b7cdb8e6d271dd7653a289d65d8ae3a189d6d25129bcb39ea3069395e5f53aee53aed9777ce3bf851bab6c701c570738eab9390b1d26a8ddf5fcb7b11fc3b106e2336bb9455e5339d8ed6ce13fd3a3ac74d6ceef80e852d99b1c964216b6f9e674965d6b3341c84970b41233eac531a08ffb5ec1601bab8ad67cdb5424ae3ada4a0d6b80e58a1c5272daf2965e231621ea763954ecd3790271d53a4751b4742d4ed2596c604d267c821bb096c4e76b33204c72076849d4b296358752e33631d2b9d62cf39f3d64b29afef20f5385a4b8cfb6287f42de15c1d8a2aba9d9addc770d1c83304a64a860cb303565743aab8e546da16a14e20d2ca04b6ab46a59077b058f86716fbb8baad5f0d9251aae8ada33b88ee8ba5df14b583d0c56591f285dddb18b362770d17c42b63a8752c0d2101d0d0a59079ad16cc55e9af22b13b627635bd93))))
(br 158
(pk 8 30 0xd89a4160953a89bdfa25c1c7521711a6e8d55683dbe5d433921828323e32ac886711b077fbc65d7085a4b6d90d5f68765779aadae511c87655c3d2f42dab9eba642191caac53b4b205b7663a0e0577cb266011cb5fd45259850143e523b339995c2ba890c316e15743416c72ab7a758654e16c0635ec4fd8041ac7a31d61964fdaac2a357a3918c85a75bb339b7a675bc5b10edbc5ff6965e20d6c4de847a675b00905feed5d6c5462e2119d5c6457662b89dc27ea14adae1755dd4e2665b06d0a88a596a8c7523139d7f1582cb2191d8f52cd24e1f2cf1ebb1b3a2b2033599827693369250a017631d)
(br 110
(br 112
(pk 9 29 0xea165350ac7f0684e9d901fdc39fb56d5e0aebbcb7fb8c41b7d2c4b43167a233b34c5b437b0b66b37989860f0e889e9c2cab4d48daeff7183506fe4307b6252853aadf2664aa88f63d2270bc4eefd2d82c2e9ba9819514a1d9d4a21a86ff4756f0efcb6d0689c50ea6200dfc497b1329acc738f6dad2f2f10db5e194ccd7eca21b624b4dca8ece82cdcb7e8797f28913c88e519aea2855fc5130461a6e1b46fca22bf43ddc51171630b86cfda28b1834ce4474517597e771d8d9004768a0d98b4c73dc6f13d79a29dd9dd3dc82510da96d0aa2a1485d700af73b17c3a850a20a289d94ebbd411c04bf8dc310dcfc614a1805c65f5fe9505514a6f714549c70a289dc04ff2929b8d0dceb189fcedee863847552e36b97cbfed0d3e521bd42a014132a35cef75786cd7ff004742f93f9da93df68a6ff450d9ea1d2a0d80e3b75bf073dfca2b6386752fe4fabdea27fbfff14c4e9dd141a5217ea5ce8a1b21ac60d2fac40d1da527)
(br 172
(pk 8 22 0x19d708ec3ab842efcf86f3a13f461d88e0117f2f864ca66a22cf08eb85d9ddf84f5619a69d5ae11ce155f526e5d878a2f40f82f2d1e7589a585f22860ddfd55ea426505516fccee8767a3d35a3432ab0d36b22f137a3e19ae5bf504d062761d89ca67a65210dc01d786708bb750cd16fce17fbcc75521b19e651886286e8379ffa6069e2a4274ec80ed702afc84e73f669bfde5aad7f0c8ebb46ed3f8e875118a55da33c1765210465599dba8a04d4fe0fae94c5f3f75ed7259d81293a324333b74dbeacc26a286401225dfb9649d04d5b71)
(br 182
(pk 7 21 0x3d9dad9241be240b9ec6c3cfda9516c3402678d6011b213b6988f5dc1701d5629d2513f76ecda4b66058d4d6eb3689cee8f1305901b5d38021b1542c67dd30d9d94d79c488908e82f8c48875b62844851347b48cf0119088edb104a3cee6db767ec3ad1)
(pk 9 28 0x4537f1213a33e0ceb9d4ca532935c9c921ec3cb3963a4955ed3768d0ddbf61243717430ec29b6bc523213a09d119ac62689fb3fedff3c0719e7179c8e07e19ad7f11059ef5cd74b828fe129468b3db13ab5decca531324a28082f740b22dd0dd01a9548c4c3186689492598b6da1193aa9ce353352a3102afe0b008cefce21b24b16201539d4e3b4588c8eb4ebcc970bf7508e457b6d05ac54e837495fd05e60d0d92e01ab0467ecb6852f8223e1916f6afe429380eb7c11842ed751b201335dd67826dabf3317cde492158bb1bca145fc6209436924a0ac46d431a053a756713e4525f35d6d0af6368c50a66ba03bb1d1fde43afd8b1af0c823f2c03c885c2fc3de8d3d2da0986337710da6a4ad79b5a211759bcda92b12acdd84bd59c4fd829e4203bf1a86de68bd32ec1a2f96cbf18f970cde16a9cd2ee716b02758eba6eca85505037186c37333f4bef30580e492d8636fa7f751dd546215254171835fe03bcb036df3fefc929fc6c800ed57aadae2c77485e649e99294a08a3adf0a82a9b92aa8999b3ad75d79ff9d31b162377b3b))))
(br 106
(br 112
(pk 8 22 0xd2c8950817067f2581b2332a67532bee9b64a53ab3c94d74acda17c9e181e3517cf651b7246da360da7f48c168613dba92e9b96039edee4c867ea100976d2266d29cfe44bbe5fab7372cef87fbabca2691534cf67b9a8eb3f880e0b78b1ed1c77488b2a6298681a844e280702ff5ee73afeb6693d049dc7b75b46e5f7c71dd5786c67c2d25f94226a5d4b2fe1a5b0acb73f816793a8deaea9a287b74986bee1490305ee2f8723611ab2777db4515b136b3dd0c12d72919f113d7b17)
(br 105
(pk 8 23 0xda2ec236e3d6736ac60dc9925e466ead710ff6bca6a9cf82c70ff5b17988e936f7cbf0f2fd2cda4e5b108b21687cde4ee75abc862aaa522f89b49df2b1fa69770129a2cad86f699d5fcb24e3aeb8da7a7567139621091a36b96523abfa633956020b25dfa49ab15bbfbbf818dad3035f96c72d62fdd45f55bbb7986c2ab725896a4bf226bed81eb63bed08a18a674b2aae336dfdee23f97f1b2fe0706fe7acb854589df5c270da91dca6a2f7c673cfdaea3b84ec4db9fab6718c4ff62ac9f528a594b1e94abdeed71f12cb24c11d559b1b317)
(pk 8 27 0xceaa82da4566f252983c6d15a90a9cece88ad347e6aafd222524bd1fbb5d42774c9954350b7ebc53745299283d6c131f699468a85ae5bed47bcffd3783d044494dba4f7269b95681afe07f9312739bc9c81bd22b4a98d3b56c5340d05084c0ff935aec80efea34dc84c46f18da45f00afe527be209c35abd2161cfb46a82f7250d8982ca21cf7f2709c5515afe60bea32ca46e31893bbe7136d6cdbee2617e28b8311637f5188fe9ebc4de9b964565226d7ab0c2ad0b8d892494b5d0729d31bfc5f7bafd983eb74fe7388bcc16699486d7f3fde83936c7ea86e4fe0a0fc506e841f590d9ee567bd19ef0c07cd5a7dfda4a5b9fa847b55981f7718cdefd3d431716f7e22a6556d26f64b)))
(pk 7 26 0x391cc7dd4bf6bf7c351d0dc9226668517cabfe524538b28eb2b2de181f0f73e8f538eade46e91aefe37bd2de2c6f738caba662e027f5b61f7126980fa4dbe24dd18a340216b1c5c35ff3d63bc9d1eb58f62c3ba4e8baea1fdc456025567535fea35e643ca7149da729c75775d8eb8f31d7f6f0274ed))))))
(br 127
(br 136
(pk 8 27 0x67290082d6f82381359d0dfaea22b6e656c516557c99b7cf5a08ebee423dc7c94f589abe739948437e9a8c252dc590bfd46af13290113f8062d463a059d4371bb28e55dfc77ad9dd6f806a82dd3bf6495bebfbf4370e9ddfef3c2d295182abbbe329c9deb2112b857a725949e7dbf1e53a8d557f11ef128f8aeee3b8b6e4574caaa1a04fd898afb457752d4028666da2f40affc633b2803e4a62ba2c34e24eaa74375fca6f6794875e7a05e6e3790542bbe32ac8e61c5a8e53f9fb00ad92c62f28dc7)
(br 157
(pk 8 25 0x5c4757554a27d01951cbb7fbccb29910d5cca1a5382eac01c3e4b7216930e3ffdb4330c51734e847107bcd1abf8df7f92a3c1f6bab96fa1c3413a742ce33ae768ae67130682c53dba39b45bfb13882d1ac242ff1339205b4a2d88bddee30594a2d37452b9a3ebdf91622898282c955c239fb068be596d41c722bf1afd0e0f68e4e6c4aeef6b89da3b3013a1355ca642a287388a37ef2c72ef97ece33a9d6c6fa05deea195540f266dfd334796fa50b4bfec4aa16715721299640701)
(br 115
(pk 9 33 0x8b5208d4eb7cea8521ceaae2c7bd8e45ad8afbf7fa14275721069174e72e2d5fdc672f0060a2c7473974584d4834cfbe4dc4ec733a34682377639a795e7c345f0dd0aaf08e91cd10b4622779a34a6715fccd006bf395b8ea45bb957de71671e599ca6c777c7203e4c75bb09794eaf3d1a5b674f592ee4b28f06ec9d7eb7c5ea7485df39d550223d499d570e80adc77f21387ed4490ffe8c4ea3923de502bcaaa7aee4935c483a1f79fb8e2df1d8443b51defcce93a5af79fa628b5ba3d6c06a23aaf27aceb29d46c73af4769478a604d2e13b837d6c3fde3b9d4d40d6107d2caf5aa9946cc525e55df902f78b8733e17c31a9c737f2d87775ad4c4b57097f6110a9a2e4c6a768e65298f8635cdbe55c73470b2e402392efc8cee206db96abf32bd66398eb62da918804877e55425bb379459fe5be08c84055c21b52c4c7bf3bba97f51b48ee2e3519dd37e79d390f2ffa3289ccca4bf1dc9abbc84d4e4be5c77ca8e425bb996e63c533472622377318aea69d6552acc7fa0b3478f15d84ce92fbcaa4b130f994a66601918ef16bf17c3d97)
(br 92
(pk 0 0 0x0)
(br 118
(pk 0 0 0x0)
(br 166
(pk 6 26 0x67429c6acee493f6ef2190b05d46573c8591c8531056fe17c98230c69350d06e532ae17d72cc843b8e804a66616b3a8f210b2ff7eefadf1cb1cbfb8f47)
(br 154
(pk 6 33 0x7295fca8e1b80e12ef8be699761385aee530247c968a651c8ae58e953a2ba894fde53c9d1d1dc351e716715e47077757bbcb39e52ae1ba141abfc9ac75596c168d)
(br 74
(pk 8 30 0x1078bc67db15ba04e28d0fd753bad55c8b01d2f2c02daa88a45a8f0f175555dbb1bcf4681f562d988cf8bddece16c959d3be19c55c75bfb2e00e87253341298bddecfc633bf5783d236d80eff1885c1a4aae5b3de1abe8381f75e34c8ae962bc294e4e875291d0b01eae4e3fd5efec716fbe79e1dde78746ec8940962a7757eabe2c5bbf552fe197ea627035942dc5a50be4722cc4cd56bff2e3915f47)
(pk 8 33 0xeb1757185b06c59c52759c4b56077f403b2a1aad793f98a640bc59383e4dde45896ef068e96c630e3bfb9e6cc754213115ef27523a91382dfe6c7cf49ab7d1b7e80ddd7947775a9c6ed55ea2ef6242ab49d348023b0e2ed56421e2ed17d3058eb9d05a436521fd1160575213b96c99042d13552890bfcb692294fe0fad9a6672890b88ebde1cf16fd7f9c49245dff961b9fa459d475e5946155d6e8f2acb66749617df83453de77872501f2c5d5c6f33382c9a43fb9cbb3099620716d097e4e2d98a1416b7c17d6255b3abda81f8b4294ccddf72eef215bb8c1b7f12d5efd21a301af318f2e42abb8f4710a4b518c55e436a2734c37335fc4f9c822d54b446772af4874077fa05ee9916efd6f8e4ce273bd096bc666ea3151b475fd1ab7c7)))))))))
(br 117
(br 90
(br 159
(pk 7 26 0x15576357e825b49b869ff167fa981b4e64ff659ceb1d2308e4b3da0916c97794de2aa8163bbe7b1c9675d0768e265a85cd1ca5ac971404d7ea035578a2b474a519247b118b7882f14f49669ba3cfa4459cbbb436e3fdd2c9ad6ea725e3902ba63db889174e4b29d5dfb61219ae2e51ed13479e84c936bcb81f7cb0dde7bbf)
(pk 9 29 0xfde5dc4bded3a8999cd2efb90a8d8dca922b472113865cf9d6e35da96a397ee484b526f1c8b99208c36171a86e2682b206ef6c9412125b081a1752a863dc5578ff7b57b5c2a570df4714dc8f52c824c7cd78b3628f7892c844d5e8524a19ed463db0bce5745889ea5348b175073f1bde319d5b45177e96724d491445c4dd9dde26f38f45e8c975b8d644022d69d00b78bb518e4634125c45a245147376152af3e9479d9db63cb5187686e7b11479bff439518051a6b38976319471c23da29604391d66c926bf6b77ff88f3e399c61a32ca2cea26fd78ec6e815ba237e4337b69936a27d0a5ab9c45e71a9161af159f0b4f5a073a5d8e50af388bbf5c416bb3a3c72495bbce2209a421b97c24c39fd35e9ca62bb974a3f76e3845af7e15dde23161763a8c9437457b0348b7e9764269ef57ff0751ec8b6cf4ae5890393ae42db16c7b90348aef8dd837f74708915acba9423e719375e8bacf16168efefa076a5b1a5a9c4a9ba46d2a70bbceae639759c7342a054e91a195f6955b5094ec71c8e67adaba63f7dec4aa6c207))
(br 66
(pk 9 32 0x5a2c611fd74a3964de5885ab7d4e66a2aadbcb83aab72557389498a38e57f9c8a0a1476152eec5be2ad59c9aea4a6afb09d467e5c3e5a85c45b54eef6b99bce8139c0be633e39e3321a14d5bce2c0d0edb977c96ffe1b0cf3a33e5c1123fd394e12fe13a926b694fe63e69110f45e0a1bbce9b321769e73a3ced1b162afff075d61cf27fb31174cc26fd72471ffe64dc719b6bbd75167534b3a3e22a30254d3611ce3dbae5ec57ad54bbb7fbb1adefcda33e5c6f3fe9cef6c4d651660de3bd99c6957cf53cae5de7dddc533b5f7e63c3d1c0ec9a1a4f6bd4eb9da51479d5b1e5caf85036d40d4a4b2e50314b96633c59a3df873aeeede2ff790dadc9c53a08e3ad5589a64b8dcba3629af136d174a64a33ce76738808374909d2abf0eacdb4344367b7d0a336d7b06d6fa4d0d4752894ae9479bdb69c36d35ec87665fcc8cc28ea49c1b4cdd20929989ca22588e14a74b815af3abf66d926dfb9e64899486c581206b394db15395f16855bec2324a6362915ea6fdb44edb0a86d744c978b309fb40c8b8506f9643b24372c43e5f9384e2eda0a0062cf3b6a9149ef25401664905ecf86e29c9292ac23df127ecec9b6a9a2efa357)
(br 54
(pk 9 31 0x113d0fa46850dc2a6764a530aa92cd177a46150dd92bf876d009d4821f43b69cbc5648df7e4501796a441615f9bc3738bbc2a6764bcfa375c876669eeceec67389242ad71b25bbcde46ed5fe39467b91c7b057f97e8d63a4747985b5921b8233a8c2cfc8cd568b25a28747baf30bbb6bdc915e73345a8c456f9d4021fb70443659519ea3de4cebf5ba141b6fa11df5cc16385bb37b58a470093cbcb8543e77d2a063dc29d5921b86dfebf51814bfd73381c516386d46670fadf01c96bf21b506cc7666392a06b71eacabd0ac21b87c2a45ff1ef5c55ebdf817471a4942e6f2c8491b661d6b1c58cd16e5ee4b991ce5f692c490d207ca96badd075f938a5fe7102a15dea5407d9f9cde37611d32aa298b64985b6e408c6c6103837d71d5161a076e5ae7177a8c3ea60aa107c2e66e9b6bd81f7bbf57)
(pk 9 31 0x5c89714dcb2517a611ce9ff629823da52e74d22d99734610dc8cc6ec904ee62c36b77f608c7475011a5487c4c9466f43648b3da337a3c1bcb86f667515e9ff4690545ae7c9e4947bcbaeadc4eb223c9c4f92e42fede41a7b7084f946af5e4345eb85db7f233ab79a4d2579f5180e739c8260235a8f9764813423a0e9955210ebfc1a396bda81cc6bbc371bb436bff95f471ce53c38577bb7dfd8a7af395b8867203dab08d894a9ee4cebf6a33fce4af750094fcb87357df88b7b43455fb6c3956d133998afb919bddd11ad268a8e099d84f38e63a2f5c43d28f57851b3a04ea496dc757a9f9705d2b24cd7e3606887f2177b33aeb24d133f30d3da8bdd9fe5b1984a6ff7f61f661b0ab25ae677631986bcd7ee5e4719a2dfe36fce3943c71876adf20d19fa4cc7751125b72bcaf612533afd0300b1dd8d0a91dae1b64bfb776b7038c724bbd49d4cd927adb64a08c23a65546b86d4b97ba0da5a0e264221ebc34971d7fde7d6f80e3deed23afed4f3889ea1cf5b7fe6f4799a46427151956af69046c3e1660e15ba7fc292c43983f9331c35ddbcdcbbfb3fd76bcceb5253ff5c59bf02e8fdf))))
(br 157
(br 134
(pk 8 33 0x21ab964e1228ec5b866633bf94d6fdfa95254119cd623565ae079d8b30c3b66819155cda5bb76b7c8a45d2737e2dff8760b22c37388ab295b77421d65de5333433b0dd7fa328d5f025f6d81fa6b6243b594609a33da42a761dd582374d3f82ce1594690d5c591b90f5cff2cafc145766435d33395fc9c2f84e761a2c87687272ec0aab1ca355ed70b54ebf96caeef991debfa08350e1d845985175059985ec21ceb0f90f9dba3948cd379e8dbf38a7f16ea90fde08ca575d462add66778b50a5519aeed0b43e86f630aab385661af87b43ed0d16d28ab0e67be1b4b775fda35df7e5d610dc5d61d7184e4bf86ff1666455ebb32fc4e35411ca29309c4c230e43426661f5d7bf5)
(br 154
(br 75
(pk 6 23 0xf5276d3196cce7aef3ace2bca4a07d5dac577384f4e7ab7a080e0ef6a1b62d2ff412980e4a275466f637a107c1a039ed55b65b1333a0a9c945c66b7d847b01caac243df)
(pk 9 29 0xab204676bda6c54d1a0b6df36b4c2bd7134283766450d577326c4e2ab1be759eb48d7f2d85a842edaccd7f293ac6fa0699820c455a35b2cb385ab7d845d30aabd1be993acf5a3c2d214a3090948ecb6ff59f0b16c8b16a6e82ef3ad56b3ebf82ca44d031a2c3a4aa99a71762c3d8a3e7acccdea706938698ce7f5fe2c67e59174e36e2d9c4a84d7f083767cbf9302a6e01645dfc63518227c27c63a309aed5e5d69b14de4eaa5d2ff0c2d2ed2339d04661aaaa73d84e77322ecc9ce528a5db4b6cba9453034ec4f86e8a4a52739397f39c1aaa0ae781d699c56ecf612a4951c282d3389f68de84616909c9d49a33daba429909a9c1eba02e94c9bc9d2e675ae614dc1616adab86de79d688d561d7fa34820da979e8d7fa887616a36040b3adfe4955a35077a7aed0eebc1bb45ec62938e4a74ba4593a894c72ce0df7d540df62ef1db6b30eb55c58a2ce36316e7a148b169c57f0f86eaa9b99b4a50a6aedaaa5891a3b4b8e502af2948eefbcf0d3499ca216ad9ecefb4b08a225d20d25d1a1393eaf14cdcce39553d96ddf30d381f665b33a9db42d5924e998cc2cc2db696b17f8b39db177acfaaa04075d332d9317))
(br 118
(pk 8 26 0x720dded0cb26d2cad90e2d59f19d38ce7f05fba15fd56c5387bf10eb30aaf8572d9ec2d3342abe87ea918ed28dace070eb5d7b57c11adda19766899edf0ceb616a9d5f0eb8c1a571da16fe2acf699f506acf85a80d4e852996ecc77045b2ca135c69afaad735e0df96cdef61d5186e5510c5671d7325fa2b447116839675391a03bdf1afe3dac87bab4551afe8242cd0a51a90681c96e1afeefbf2c9ed5ee3338c41a763f655d19080e1d38b49a25b25edfbe15e6f5b0bdd48cb28a16ead9c73069ec9916a14854e21dbb38b)
(br 84
(pk 5 15 0x9f53c5aaba92e1bbfc6ec73967662c02b3fae3aed519c425292f8b4b67b21)
(br 106
(br 112
(pk 8 25 0x2f1eed928da1a2308e0541cdb76501b3a044da42b530075b16911ed0990eedfcdb12a1dd9912859ecd73d5d2541da41633ed22c09ecba6a3d5dc9431f02cf502bf8bd3226dafd055defe1029dea6b73aa05dd8eab70cd735e2ff65be2c4059c26a6fc3114cf629277e13ff4fe5f97a0945324ad7a704a5bf3966daba9ab45146cf834b3ffe59fe315c6cc95d70a967d274d49fffb1173a3fe7f3ada45c36995d8100aae990da0efee18530cd757719b617d5d4d950f854ce43ff06dfc5fc5ca5b6150d8e7aba65d921a055ecea65ae3fd5ee83f7f05d4c1bfecec99cc42f8d74a5db4e4a9d932554cbb9d21858a6058975ce7c956746aae39c1a538a5f8ec93fe4ab9db63e4fe18abb8c36997f836fe1e4e378173f8f62aea1)
(pk 8 22 0x1e71468f71176d6ce3cf76cf967e0467ef0b4aa5e335d7b16c3c277d9cce8e7671f47937b77f62bb31df8a4096e1cd8b390ea95ee87fdd25d54f5b9edf0e78a1f33351161a6e2f6d37a7f229a99cab5705bf07d7f0299cb62f05e7edf99acf8f9edfded5e54119c6dab7b3da6fccc924bbcce27b5bf7cdb370068dae4b4e20d582c941a8138dae155f94aac0b5f0dbcf05bccf3eed6402d5dbb6c1b0ca35305451cdd906cf9fd9ce528f7f86edb71dd037371bb5fa066c85f7640d89a470ca5b6490dd56ff0685abfbf8372ccfe4e03774afd795e5f2777d54860b3355bf4d91797ef6bf8153f96caf322ae1964e2346e86eef5796c47d3999c46fbbcf67f1df9daa79828efd3c8c3d8599b6bbc5a28c02a77cd9cfdaf8e9806ec52ba1))
(pk 9 31 0x116eaa89a0a9c941aff0461b8cd04950d4abe45533a60bf5e1bd592e5dbf85feb3e37631271245c068fdfc8ab65d3bc7f242da1fa90dd411ed199ce73d32ff253f611c6d0597cea7ec96fc29712865f468233a9292e4e2fdfc24a8ad208db602457f08db68473f66bcce4a9e8d4a68cfb416ba8f286c97e8a4ebe1432514708e6628b9e5dd725cbe0d8466bdfc7599ab22a65b6739fb25310a3868bf35c55b16ddd0694bf4758a168a7b4bf4b9249446df94b685a9d6cd72912ad9bb8b0981a6cf8d96d7f018b1d7325f0dc1a13a902d2803e70e80354d105f53809a21d33db466496d090c5229d77e9d93f49ba9fb218ddfe91c6ede58232d88b0d9959f127255455f5da13bf84e8c855e0a1ce6d58cb6b7efcdb4e3520c305883fe2eafa6e37886ab7e4c36af4dc2ea65feba8ca5467b9cb456da6eb3ebf85aab321b8de84941fba29b37b))))))
(br 112
(br 167
(pk 9 26 0x101a054667c1676ca867fcadd867ce51a2bf12432b8462bfe94e4b5221ced0d5ee8bdc4a7f2019c8cfb5232198cf3fa2ba59099ac22dbb9aecde8f20b2b9eaeed17a34c2d71ee6999e7bdfb3f4568390a190f23654fd570ee67cd3f233c2708cf2168d010f7cafe3999ce115b8c9504723dfd36c3bbc7aa4cd1a4cd277258cd2e52a3406422b8ada574ceb2fb477ef1dc75bd15a0407262bb08eeb6a7b9067c737e672e42502de0acd34564eef378f7a6b2e768217eb899b5dc3b16a957e9299f984b5714e6e822bdc87695ae5fd484b576d3d0b208ac5f0e0f8f71247cde367eca4940d775fd5d99e7c290904cef721158bd6ca72bfe9e477d716d5d8724063ee1fbf656cba00c67ca5e6877f8a65e2b17f352642d741309289fdeb66f61ed7487699dc96cabbf69faa4ab3d5e55d291378bbe00de7a3797)
(br 172
(br 180
(pk 8 29 0x29d64b5cd664dbe5d901d5a4d7b3cd134c37e49b16b04a03f3cd79913144620d2ca0eef344d32edae3bbbc1280cd642f1f9442f7f3e99d340113a4060a6bd9703e27335d6b06836d7a546b5235930c4b7dcef3ea545cb34526e4ab8a6dd9e801ce901805fe5769359a8e4feefbfdaf9d3b52a31a354eba8e4389ac83bd3b1300b68af92a541a7f884ef8c6befbf66d02d0fe4adf36a1406ee15cb691a3b143acb9acf472a568c19eaf34411afe26363af194835fe19e316a39fb49a0464e69b843b6b9dd074c90a50ee68a9d1c9da0e26708ad6c6efbc43652bfbcf213592b7609f238c4ca701acf85f52f2f3cd15fdc4add9fb06823a5446d719eab34dfe3a003)
(br 110
(br 118
(pk 5 15 0x6fbb926b7894afc96b6f70eadf2aefe2df19561aaf)
(br 189
(pk 6 11 0x1acfdabd325fc98b79280c6b2feee09406a33b03efdf90ee41fccf2c4d355b4d010e193bb45175)
(br 63
(pk 9 26 0x100601c8d13e8aebe24333c3a13e12a754669827dd50e2679f928d055ae75331337bac1dda35e4eb580b51ca4ee4b4dd269a680c9401c9162f5b44ccc1a6b88cb3e450107f69d67f192b63256e00cef27c5bf6134cd3fb6afc4c34e95e3132ebfe1d7ec1f14d32b64586451d23434a4295b4b330bfb49bec429c5334394ac9d177b16d2acf6f751d6dffe1002b6d89fb7789b9c00ddbf9c6450db69a252b6d89fc36f906e90c3eba9ba9967c9dc86b8a8992b6949ce02ff5ffc85f2199afdc62673a7f41406366b86bbc51b946976fe5fffd09a1062a64238356c2e4b3316d2851c1a1d0d85c11be52529336d862633134557976824a5d5207eb851c35de008e851e9d5fcbe4067502bbc94ba4b1ab686d6d7200b9d4c0169d591496b93fee928978c3797e190434bb7f6d27)
(br 178
(pk 7 20 0x19863775fc4f180cc91de4a9ae6737139f72e09ae3965339c13eb7134f104d3c419d5bf1d7588c6b7d4ea77cf8b631f7b94d09a2a380118d639d026bb1a9d2f9ae24d5897d9280eac71c073ca41337189cb64a80db4a73f9e240609692fa9d18d4e101aa397d4d8daed8b5a79511972075589982ab446d2cd20c57bb6cfe18e4956e71d)
(br 215
(pk 6 16 0xd2d301d9d6b5bb3f65b1ac6b1f6934836e8075b46d1fc5dc9a4b07c77ba0ef1bd57e66f4934f6ac7af9fda5c930ec879933135d469e7d5e4932a601e03)
(pk 9 26 0x2cf8eb8cec9aeb609075fb6d02306a95c9130a3b5cecf1990d7313b6d46ae509a1dae5ffe4295b0ec6c4c3b5627c23a525b00bca341af533dc49fb37874a54a93227918a78c5bbfd342de75c4bd0ec987633f6909a36dfc1d265593b8c94a4b77269b5e0ecc4015b49a426bce4cf2880c011d1b069a2520543f84e96c1d771ae77147716276f400944d7a6e490fb4be3597e359d805d6992e9ae764ac9535a372433e9509ebdfe16f5dbca74d7e7cba01bf9a25fed0cf261bdac7452a6d9bff0899eaff721ac3d4e85f771ac2f4eef46f905b5128e03cf4cf3302697fef758514e5d3aa74689afcced7867ed2e474d1ab1e25db5bbc4cf43aab6d1aee4b97746a1371fc5b1acbab6bf85f3b5bb719fbd72529ae44b5235cf28077e116cfc26786c97f1345b28e55e4828e096957a3404d201048c61994e033f68d13f89aebfa7f4c96eadacd77a6b8289b8da92e8368a5f57a7f349bd4fbb0b63773a68d63b71ff8bacd1f1eb5d6ccc9458d4cd74ca35730c77af7f988ceafd5fa6ed130f783f876402d3c1fdac6f69f13c507f2ffde758bf8be37a685f28e3d13310078937b97e7c01b76c93f60da8eac749f))))))
(br 190
(pk 6 17 0x1ad6f9562e690bbd1c8cfb24ea186298cf50139777211318d4f9d55a65e7a0ebf77bfc0e3d08de57f)
(br 40
(pk 7 31 0xb8a21f5bb9029d9397e2411909ab76d70ef579856e4d2128b89337a0d03837ecf28da230bf616d84e4a3a744eb7cd30075be33ea7389a209ceb5cd231b5bd9e49a72a74fd8acbac3c62dc387392690bdac726153976c913adf6d43a9d77cd3ab07c98c25cd1dfc9fc42e5d745e75bc56c72a7556ea30f91778dcb8e4ea31791d3b19d411bd5fdb8dfe66589a6261d01)
(br 206
(pk 5 22 0xbaf3c4e0519e5890bfc075be79e2e0d5fd5661b971208dae7ec720106f97)
(br 145
(pk 7 21 0x2e501add962360dad8ee04bde5c7088e3d050275dde2e401fb1a7f5b1dbd838f4b970931c2022d805cb89c51c23abc0a17cbdacbfabd1185aa753a011dbcfa9002e5dafcf1eb14ccbfdca88ac39f4d06cad92a5215d7b5f2488c2751648aeac7718bb1bcf00f9)
(pk 9 28 0x53824ce80a199bbcf3d44b1518c90977a8de2ab3af633699a030dbd04feb91f1be377c2c424ee318df016b3977a2b6d2108575d4ee0f848e54e9c4d7119d8dd63d6164ad8a2b96b81436da26f5332c87cc4446b6e70159fc275b575371b3793a1dde49a61518e54eae44d92753885a2777a1eac2bc367f1959fd640dfec9ff8c01bf223050ac4e9b7ee18eb94ebcb1affb77bcfbdc0ae31b3b8a2cbabc2464849d5e258bcb51f9e49b4e00d5812e138deb62b930dbe719c60153a365cf9e212b36c38018a6208cf3f5cc21d9ad6c6e5deea75cd5b4c8a67467a032db59d45675a2359f12fc48662ba610b6962b17a9d756f89cd3ab2cf930ac6bba2f2eeb94c62559381b230c6f16a3956966baebd2293253b036ab04702adc552a27927396873b974569fe6e16e037a814bb7f835075d2fdba47a1de4dfc559c62fafe871348c6c0f6977f9e3b959db24c3e434e1cee5149aa33cbd359d4c2b92da9)))))))
(br 187
(br 123
(pk 8 24 0x13f87d7f1cc6af55d1af3f9d7ccd71b3cd9d5228f9e4514ceebcf529709071cbcc2d1a13f8492eb76f4bb518057aa27700ab9cb958eae5c74352feae00379b8c7ad473cd48e64a8df216202397902b7876435708e2b8db620f519d488e2976813b9b43be6e42bbd1c9d496bfbd4022b251edc97f1b21ed01458abb79fe3a0ec161c17e5c73310d37a57798503a755779eaf798c4d7f22c4059a2b1adbcab79e31e5c734a81e3be746782c970b906cbafea3b7)
(pk 9 32 0x368359dfffe928aba77528875e653f901ffa71ed255720bc83eae4c0f35acb94592db0e1312874d353fba350c9fcacea5313ffbc17b0ec26d613576bdfc7ebc9d52c515cde26f21d66dd1b5bc96d88cfacbae89b24eaa7b91ad0ea7612185adb6e0761d807ce75f72d02ea33c57ec61773aeb2620bcabe49a633aa7401bac57fa01cb7119e7cd1a6b8b16b9446ec3c0719eec6b76f325d464946db82f72d6e7625acbc38b9ecf468c7cb9937f0af9d257799dc918daecd6d03e09a66bf2e7b8b876f3e68d6b1630cec515adcd495b56fa0f97980e3a539d6712ec635bea757496e4c2ee7a5d7f81635771bd8a6f8aa7472ab41c36cabfdc680c4fc8b1dfd0e2b3b0ed294c876e052dd2cd7611047a4fab876de39258ac5eb65fcea39008e8766b0dbfb7aafe1d4694cc33f84fe3e77cb8b1b972dbfb790b66acebcfabed1cc17c50a90e083e4cde0b66adc051cefe5b3092bd8aeda6984e19e4a6f518c50eaae392c876e88a26daae1d73c2bdd5b6690fcb9de0572ede40345b71cc3db5c692c8ac3ee1325add1a4ffe4c286a41b18b8d5e525b35d5c58ed5b8bf9325b6b5d03e48af23a39a34c323bf))
(br 166
(pk 0 0 0x0)
(br 160
(pk 5 18 0x35d05fe258f929a2271a87765dfaf50b51a3d8b82ea47226661d)
(br 197
(pk 9 31 0x27401a28d105c4639884db918ca5d4d319eb3ea725d0233eef0b4993c62b5857750ed791584664219f77246b02fc43b2116f982f94cec25d5cfeff12d461b719d7b1a1462f50e99a346b39e82091ad75958a4ba34cc154ac901e754b1d675ba3192475f112f0a64dfddc0f249d61bbc3aa00cd64eb76de2e94e2995524a714325d1b7eae13abce4bf3bb0904860f1cbbc973f6a3649d90f983b29c525a34eb4dc9453bf779bc856c58cbde83e2f378deea5242f632a6f0cf6b158f6e874b64b0bc5344021684e0b0eaac621f6652a7e5c99326eb8c9360984972c4f6a334c8a943c56712921da9bba18f601662ee4a0e86d70f8c67b4133e33521fb0f2ed07fcf13bf2e18d04d765c05769a6177bb14db82f3558797686f57a334b00157ab8d673e990cf153b149bb0ec5c921e52a964067ecb125d026f8ac67d65c9c3d43cccbb5592b598482559ad025d82df2dd759eb18c6f9492dd8c67d65efc28cfd99e76af7f9624ba1412015bb2d9ec3ec9393442edb6d6773d96c5637e9ca72f87)
(pk 7 20 0x66a76b24b35b59d02dd668974fd72f65c859a0f7736db50d567bd48292ce92931a26667c4935938166f84e0f3914b082fb15c80f1b0ae927123e1ddc9749242160f8a8aecc49daee1db97af07693d8dea1ab9633ccc2c3c9237d02caa1c9c80eacab3935877e6f4011ca030ec391f33493f43d72f3d5661c910e68b3ef)))))))
(br 167
(br 87
(pk 8 30 0x172771d94c4bd715b2ad1dee130d4727674e16794f343bc912cafde293f52c870d2f0ad0f5d46ff79929ddde26157b9d9d617bf59b6c370e735033f608d720d29ba215934eba758965e5932563668085eef40c73248351ab957c954ec91366ad8af9784f9bcb8cd26f63b81abf332b9ecba76b957f3a2cb9ea1bccc7fa0d54c92a41f3487de7cb00614cf7d30695d2313bd42d049ce0b04d20199e2f072af468c6c4acbbf500635a720e2f40ae4ef9204876f592d34b2537b8c6ba2db4db92ee8e3baba58b6f742bd5e487539a3c0d1afd1a9ec35af9ee594fe5281ad8d0af5f23363bb7267c4dd0a63790db474b0ec24af6841f706e48d45c9255c2a8557d3bcd0e011c96494562f5d68e7b99)
(pk 8 36 0xeda45fb2bb46d3b6bf761db34c876970e38e6900d8433e61b90af4717fcd1a6d5b1cdfe1539c957f4113385ea857b9cb8ecb61a5d4242a58ef7217d44e5d07526682a66067b198a7b42a614cafc84b94b15cfe12d48346a81309ed7e0bef21d7f0ef492e9cd1c3d49049edee5353b3411592dae4a5b5f9b74fe8bf7b0d4edae0d0d7dc61f52521d2c2752ef4c909ce835f02a7652d733af60d30a7f02e9d324243bcb33893f63938a19cebb1af302d77bc69439da65e6f252d78186d0b3bb4f977abe73dc9e503385ea691cccc164b9c2f55fd7ef3568546bcc9fce1382d119fba3a190bd5eeafa157f06afcc25fd75ecb6de6b8ede44db4e75ce488766bf2d908c2b9da6d43f2e579d8e2ef3139c8714dff24bfb78769723))
(br 87
(br 116
(pk 8 28 0x75bc4d673e6896269a9d1c9e83d1ac76bbfdcbdd0bcec7095e5bf3acb9eb97469a25885a4b6def2905f80dd329638bc74f39dee5c7476935762b97f3b3bb5b29ab075cf3dccc773f85bab7968e79709623b197da977df1d5c4779d8bc1ee5dea8d4c96c959af73a6ae5570b5c1db88d65e86e5e294e561796c4e08769609a6d1495dc6862b5af7976a70d47897e29cf976c75bef95fe7579ca676bf96c8617e2933c8e317344327ee18c4c2df5138eb9914d98e14b3fc765a9a8750e750ecadb4cdaa1db478a74c76cc5799347e5ee866abef866777f1c676efda8773fbbb468ab750eb65f9d)
(br 110
(pk 8 23 0x7a0dd9b2431016d07773e58a47613f7346f52e67f5fd5e5d5cf7914766db97100573d3154edea0baaa952541b904d3bd1412ff008ec08ee75c15556d7f86c6f104ad46e3b29254b22c179cd626cd64bd56c8a1d4e21ed70e9ce8d0b50f920953bbc5dd5abd2351a083167733219d31ccaacf0e951dde710bb4a1cab7abf8ee18cca31d425e85a5da28635392c11dac09a762add42e01336d026b1fceb13e5f28ddc4077288de60151a9cd62f9a63763af127)
(pk 9 32 0x3a974eff99d80b726b96c6c536c66bf1a34b91eeb988e32f015182a1b8373b0d8c74d0ed72ccb9590beabf244617a88ff7af1baaf9af5469f79679714915d47517469643631792533709a7473fc76664cf30ef8ceef73d2c8351b922ade976771de3462af1c404ffec6396395f72870ee9b868c56de43679e8e29ddda386ec92b2ea6fee4b29854a41a5955539c4ba73f4d7301b1c0f2b474319d31008a6bba3d79e6d1c53455fdb75e2f437613469b7496a71c9c4f50d7f17ad8968395eee59069585cb5cff8632e8af3a535535926f4c5df9e5df353a1c4614d311b23dab218ee56e99e88e43bbcee438b599ded0ec36ff130ef8c7a83e8d995ff2452b03d5eaadaff718c437726747609a2fe7666f2ee36f2e86f2af2ec944dc23d7fe8e294b78939e67992bbc238bd15050ce76bf2e58b24371cbcae4e5ffc4ccce5fbb638c436d1c74b999)))
(br 136
(pk 5 12 0x1776adb1caf3b432d5986c8aef421ce36968d2979)
(pk 9 35 0x1440d97c1b1baeeaed06efdfe779d36c8e8217f36e8134ef958feda3e75e7bd523b9777c2a824a04db2e1a3edba83b62a7079285c2acd453326af9a69addec755acba35fe21ebfa6661b532061893a3523a0c314e7f1ac1457ed7fbcf92998e55691efe05fd1eeb841b6e9c546838ad7e5133e6676bfb1d04e17aa356c62ff1809a1184e15bcf970d1a3dffb85d3bdaf5384cd8ef32a801da4e4ff8eab39d07971463467df09cade57ea4bfeb83bb3ba66dfb6d5f0a9bd0ce17abdc1b321d836a52c77aae8dea0ec2baa1bed3cf0d66dd39c962ed8e8d189cfcb85ded70bc57f6ba656c2da8cd7b472092adfd56b7ca273dc8ab6b21fbd0d04e7468cefeb7d84772eca6469be3bb89de12597a73cfd42d42299a384fd32aed6bb627709e8d9a1db335f8d6a5fe90468dbad341a70bd57f1989c5f46afe22c686b5f971019c76b4a9d439cef2bf1da92febe5faec1229b7bca21bb5c76b6175497ca66d72eb6965bb1caad848d3a6a2d89c5268134c2a304a1077b4ba96524372f46dba5d6b0b83d4e264a73afe826655189cebfa997feed72ecc9ea19f5b612eb1d095ea4ba0968e2986bfbca35e6aa4fe7)))))))))
(br 90
(br 146
(br 127
(br 159
(pk 8 27 0xba0ea741ff5ab3a2f89f64aa94e53ef410d60b3677acaac83177ea30be656ffe520b2a2a132ffddec9181e51cda9cc82309f13b6c2eafbbb4320e06994ff5e18dea82a309c36d85d555f1f36d32a3432989e28a61a457aaa9d64b97e8ad6e88df41b6c08d5ef65fa489c1a359310e2320bda29d626aa1720a2d0aa76b0df0b751ad92862aca1be3ba189bda0b1d7f55290abfd6af7138f7d1351d56a850b44e593bc9a0bc546ab5cd2c18931faafe9b270955a5fef69b21a981ad75a9dc569b91956bfa05fc29b64a0d119d4f582d235e5479be1dd4fbc178b24686e72ade7a1bfcd60d45a6e9c9b2a681a48fbd2c17651077e58a3c2d3d631bd4ab4628ddcc46b271dc5cfd4b18925ff930eef67085af5299cf7fabc4eb564b8d2325899aed)
(pk 8 30 0x4a276533bdcee5ccd2961be19ed714af35139fe1a258c61e45d971addd546bbf1ad29164b06454206b16437eff5fc4e0d8ff119499064b1700717da4d9060f5972992c944e7acd6776746785a525362c16c72124809179224ec1c75bffd26c0e3f3294afe0b5beec6ab6c547f26e64144d8c4e7793257b9ee850a0d1070d4de48bb831f868c8a77cdac8aaca1959e19b1a37e92a0c5ef77789b59465973a97612a8a319ad9c8925c7e852e5147e03a145f922741a0a65dc4a32eb82d7f07c752f89a186965efdf093eeab0a8eb36da4df7a7f35a0aa90d9c265e4b09a1106ce022bfbd649b31994654a4fe6700ba233d06a6fcb2e001e499d7279e4902ba8ef154632afc075189c0299456b3de0fcbb5))
(br 117
(br 116
(pk 6 23 0x16a6f3c4a4ce15d2832cbbe9b0faad1a6764964a40283d70aa7f57c584d25540ac34a7125909d61cff8bf4d7748b4f)
(br 115
(pk 8 24 0x2237528cf64e759070ea3bad2624123d9aa05e8f643ebae85f0d388cf41c4c5c75446cebca139d4c604b1da25c89cc7516b1ad761ef5cd75344f4e1d5df0692e42bf96546531e99f8ea75bcd26b18d072474e2642675d1684db3a8b474fe1b82c36267b211ecd63c3aebfe902d70db7af629e953a29c55ea269271c4d39d8333a1ea8dca9c020901d9c0fa8907d2834094c862c1f048b4026b4a6d567ade827f47b68e8340642515d81bf396269b13c787bd351536919ac4e1d3c51976fc25939e1516459b953a2339e01d9e6cb9f2c9b751f84231cc6706bcbaf19e181358d5639254954b7651f513050356fa25061bb5)
(br 145
(pk 8 28 0x4e51049494da6c5a292d7f638d4ea9e69a92e8a3c371322d8f36ba0b519a5ec716b1e9ec7e3d19e0e4f5acd92441d9dd4bfc089b7a26db415782a0c8340a920a6e4a11ddf3d9650637144f716e40399d6a5ac50d92506a74789c959d5d1364c31e9ac3e8f6492b6c4e1b77cab5247a7a8c8f832496b0c54a326f4a9c4d0198ef5928324915924ad343653bd9ec595686491587)
(pk 9 29 0xeb0ea735bf7494546528f3d6d592850f52680ece7975f64993720935e3bcb39d7f57c96af0506eb2919a4c77a03a0334859ceba6bf76e8bf4022a146eb1ed4850a215066ef60d40f4634a9cb9b3dcad59273d0abb0c678f6f208fcdbbe06b67f101dbcbb0583f6fa729fcb2e94cd43da5b2e48c6d67c01168956fe490ff4baf4351ee4a7816eb27f33b9cd23e478fca21b0fb24a494f61cba4f16649334b1d6a2645aebc52c186ba192ae6739eb389fc40a75c96041240b5a099d5124896174a7bf5b62634939cec7590b24b7ea6e27a4e7429049d46860a435c8eaf2c3eefa59289bf4b36a4ddd1fde4948fceaa32486b91925d163b2a52a328e75c4aea1bf61c3187e350a87dfba58e4ff6a1b9235cf2aba36d1c4168e18c7cf58df34a5a8bf59d291f898683541049e83703899a7f4fe1854f136751d5fa61c67b62f63a26b53a01bab90f3ee5ee3825fa27dccf149127625bf466c45a63e93c4ce00cd85a459164fba2c7a6c6fd518a36a0d03b7c5))))
(br 112
(br 159
(pk 9 23 0x1760c13b141bfec777a49bc4b242b079d933232e85a1dc5151a5ddd49bbac3cfbbe97b0960b2994593a4d6ba2751b443abd9be12c4fd3416c9d27aa313ed1ecf3ac2e3f53a5d83fd8da5dc830f62fb532013aa789d250c1f4a20c8062a3f6913878ebb47b37c7b75df8e7418f6ea29b5b2523a729c049a9dc9705d44bf4b14c1aeed209022f140bc1d1906516b16f8bbb1a6cf6526b3a9f90c4e1c2a8e2e15c3fb242b99058ea97a4273bbdf94ce83cbf64a89eb43f9acd143264fcc4923354501f066b48ddc1aa5a789683a7324d6864b27a9c5c9b0bd1f780f7501fa45983408fca314e25022a0eba5ff146c1a3160d242b4ca1fdc4a8cd11f07377ef12bbda549de77c57a358a79d5dda7137e5d24a0435750d749a60a3c7e4dc3f24bf0fdd49e813d4b09cd640ed64d3946589240540b6c181e7e3be484bdb4e25ae89e952e9584ef45e7f)
(br 136
(pk 6 30 0x693f0f8ad07229ab6d360d39ce7cf59a73a29a6f9d6a7779bc24c1173f7d462457ea99491529dfee1fa14f05e3c16ba01)
(br 94
(pk 6 21 0x11a4f07e0c162053fdd7417014d8fd3715854debf4317827cdc4f8117247ae29bf4050d7fb42713a6b3a816c196280675a6d0c1e813b93cdfe299)
(pk 9 34 0x18e09443c3b7a2f7f637c3b9ba359dba359d4f17bfe5d41688cea6828dd25cb1409ad957a4e4919c56cee92ea23738d6eb167eeed3d60f9ea64a29634bd3acf5a50c7fb146ba35f85aef5384b8a451f358ac106e699675ae3b1f13bf629152bd5ee534d87b138f835569bbdd36535972b18e903f14ce958c44e42625ebb49fe9dde9e0b02b96398359aab18ccea79edfb140f27d00625d9719dac259d6290b320f4d8ec1a22ba8ed372b036cec58030ae19064f89fee252704ff18ad645b2ef5d2a70d7bc5e7e0f42628f43d65c676b7a9e27e4ba9d248f54e92528ce513ad0fe33d67ce735808cfb113c5a5e5a377801c3f4f53467ddef18ba54ebf1882dbc5ff8aea1fcf616a9c84de9b436d8f2231a507020f84a0a792eef07b62139ceee452b7e9062d36d9719e4d1ee82da8a3b32b4a99d67d369ef3d0c0e3ae8c270b348df3f1a52c1ff515a89119dc9f3d433e1f28a5a0c5f1e41cce5140dd20403a7b788f17d4a92a08fd3dec4f29bf504163f1ec513dbc763dba6d8f178d853676b17))))
(pk 9 31 0x35a8bd46a8d0d9aba3def36da9b69c2d2e49e0702e2f51a1aea235ced0ede86da3d973bc043b4a279afdf6a2b351aa735976934075d178050d6a095cdd47a4c7a77a7807248134407770ec3c178d45cb951b2a0b0b52c75a73b8f52a18632334e4a09049c4c4b018f00e31014f4cf1c29e38623223e8a3cff0b9b3d5761c8a5ad2a2f8305d77f4da136daf38427364905a194f0e77ee8025e0fbf0ac5ecaa089a8c95755ef6450783b67d2bfa1929ec67f7358359a27f112c1a19dd44b8a493b17b25742efd43a8cfcaaba338b81a8f067b1e6dae19e1a9e47d187b72de4db4da86caf8cf3b05ed34834acbb92426d478ec36b9808c76749a33c637e06369ab928f0b9f8ce554f274282b2fc9b2a82aa0d4f258549476e8ae6ba6b214283cdea3fd172387be1ddd2e64d67249734633d7ae64db6e49124a273da1628da2e4a919ac4e0d1d91f465dae9b6fd730aa1515de5fe483e1c25bd1d87c1ed2271ff88b5bf1378fda1751bc57306b25fa6cd62f5c9bc76c957c2b873d992848a4ea399))))
(br 134
(br 171
(br 157
(pk 8 26 0x10df6593b0ee8dae70a1457611458900fde57b6fbe1d8b8ba77541af509c6eb637f8984c7c5d8fb06ed94cf59b19e6e0588e5fcbb4dc306ffe5db50e56bfa0c6ec52ea1eb84eac3b26f364e1dab8a3533edbf68aee8a051a6741aaa4e98906a6ce7c3eff5a9766f24965ea27043b0ed15842eef89a504e1f26176bbf416ab252eb0b28927e99c7286ff1261d0774f543bf616407468c3df418e4eb6c5fb7749b12efbc5ff6a190f364c874d938339df962658cde4977a0d1a1b855fe056d5721d2996fcff1334be8929cb3b2e246a150695ca64a6f417b)
(pk 8 27 0x2d7682627da33c5652b984ce513adfe59412ed944e0d7a9dc960f4dc39d13b03411ced376b9295e4e83411961aad9a3e1db790c61b549369b53dec426577dea4361f109e3b21da714178b34d30e3c7ec745fb77c4cbbdaff253092c84673b1cbf50caeab249bccaf107df9fa0d410dc6a53251d954e3bad886e532557c96651ae918cae278ec98ca2ee24e25ecef5bed2270b94c9506341da7b78f6fd3850416d7ff3befde21d878f71efb04e0ef4da98e8167da1de6a095cfd5aa5876871e853bdc457e88ce84877b1ec7b4df78ed6fafe7113a78ce6d4f170e8ed47bdb283df419c9984ee0b1770c67822787a3))
(br 116
(pk 9 32 0x26c0893191248f87b504fbfd0e726f7af9fb3f9b433f3754870e4a1302bc43c2ab66aabcb29ab85915ed21cd90dac39629abad8c5f77d04954a86cfb612be0dd5c57c989e6dc22b92bbe41fb9bd36ec9061318c324f13ff53f9256ef107b2ae27ec341479f64b5e34937a86bfeca134b0b3ee7d9299471265743420995c85ef0c9fe7218ce3e5864d9a3e08a1adf6bec941f2723fdc1f4b4dc27593b136b2b52484d0c12b51921dac1e0ca58b2766f3ec61b71ad5d1e00b4a6c8bce65ef21fcfc1e5d82c8305e91be6b309eb37877451a11f15b9631a8761159fd1c845fab753a277b9b963f13655b135bc5dfaa369115103230c59ef0d6f3b3e3b3422de66984aab2ef439136a03c8a4877eaf4bf5c495672274b937078c6157f96315bbc92261f6399d0c15c0fc5f60044bc38f8df0476a6de725e7f1f6c26f1cb35df1e3cb3b79c6a1541bfcdecd5732dd)
(br 111
(pk 7 26 0xba329f5232b984965324abc2f99f18c76fb1be3ba5d04958e673bc2c4cb8f1aef74769bd6e82bfbd8f63203a155e653edec9653413392bdcae918354e80337a6e122b36cd8ed9a9e3ec4cce86f557c3224ae89ba2b7669bff45f1852e0d0c3b5946f7799f77cc77d18ed43eed8f0c6654547f9c1ef1)
(pk 9 32 0xd670a0d9a7d99dd13ad5eef8ad7536b726c9c391f7460577cb59919f219392439144fbda99410d79e9fc7acd8f906962644c95148b5de59c4c26f27ab81cd1c324adc9eff5aadd92dacf4dbcb1b9060120e6f8c197f947b5ed2e1364fbfd3cbb559d9e6506ed1f61976315834254686ba6724ad4be14d8c546673925412193b35143e4da59307bc4df8e194989d8e0ff38e251a9b32ad44e8a4b8e82b217ddf1c80f77c88e5ee5d9c5c64f8df18cc490c141227c2aafbda3c4310bf74887ac8450d75f42ced4371928f822fb1ad64372ef7c3eaa363484e9749d1f976712998903c14891be31ba2aa44de094393db4faae3ec9e22b57fa6c6f99f164fab52794612b2e71478cfcc80f590fbf467d9577c972625c4ba05f6965971178bcb5a83d242b9143807097b87c4c96579b4be6f0585cae4b4cd97248cff78db36177127d92c26ce990798487866f2ef893f1cef8243fe73b))))
(br 154
(br 136
(br 117
(pk 9 22 0xa21fabbbe1964864c1a7585a0155cd75281149f2a58b1a91774f3fbe591f945b100e83d38e288b574841a8241aca2e6dbc0392965c2c7e3212618644d760fc6a1b9ffded36185a0d3aecf8c70694d2110a995dbf6a29e79e7d9f29e0cba072481603925144dfe0d5d74604f3c1ad110f5d2ed348926a0cdad6a3fbce7d2eddeb76424a06c534a977c077a22a8a6e55da07c27f0277be5db23d02a8e1be8188c37c83171cda29ade8a88cfae88d5e8812b81cda7e7d6b0b2409474c5137f96fa92ba9d769e1ce9a9b0aa0873d13a3ae1a28ac9feda172d4ce7a085914b22c8fc180e8622acdd2bf6c944c4d82c14d63760cfb7fa2835d6d92c065dcd94dfded39db6534bea752ab3e31a08988bbc840519255daa4cab8d783135d05a91ad6f93e13955a9d5d130e6da0731d49a6a24b2d7213be2be8fbdfb5)
(br 110
(pk 8 34 0x515ac504b62bfa9cb57705855ea0e6d7dc37432663c0574498c932770b46bd705ae639297a92ef753c5b696a5abb9786b51535d55174198ab3fe584a86de7551302a2ca64235dd13582aafcf2208c5a522c054f6d7a450ce929b6d9b6a1bf4e759c4890df5125712f38d6823f93a744241ed881244b3a1f418fde76683edf469ae725ad9f06fcc85895151a53133a2d6440cfb8331476aabb1d14f2234ab3e2f2894f047e5d9eb8f2647e5347928b4b3f7473bd4a65da3d0c4d6f89e324dc2c2f1687f69370cbb9ae7082c67807a7118b36889b377aa1a9541257fa9bd1eb32b6a455d8fd11955dd74950be849996f)
(pk 8 39 0x20864b2e8924858e9e6b179d6a757db107bbd7f058458cc512735de865fd6bb55e2f7f9167645a055e4b925fe2f7acfe7e32a35411dacfbd57f1353a796a7e5ad50584ae936dd06de96ad2ef9ec0cf513d6c6e885ab7d743ec73d059dc7eef20cdf9b2ed67d7c22b55a9d226d5fdbff6b483cab2f2d8e04fedc714f51d93ceb446169dd14f5bce8626ef49ea6ff46976a7502421f6545e820a4dc0e3cfb55d27b8d0556366d857b7be557aeb8b5da4c18e2aaa2b83558ee6d02fedae73bbe85415926e644f13e09a4fcea591dced0deeba0b8b208c9c6954efa0a8974a2a06ff036d554884c56cd111786532863de2e9c3f178555f431318bdd32828b3b22c3e943bca8363cd242de6ba9)))
(br 111
(pk 9 24 0xefb4320c8686d4a8ac593b65419cd16a321fb7899e888f44b9145dd13c75776c475b578883b501c1e1699c899d117aa3318777513cdeceed1d62d65cf4822f3d9b8fb16875b51912413325a9151dbe1ecfb77ae7063b3c6e9e8f6cb93f81c4cea22a300e3b51bbcde6778e2cc712a3714aa0dbec1901ceeea3b1d42c7d9116a8f7d899bee9477f089f6b54b84922114b8ede7df2f9639f5502df6b54dce137a28bc76f94a7b40b7aae1f88f9c3d9369724dfcf947da4ed06e7a8906f3e136c28be6d45534f3d4e8032799cbb479bd95779f9e224daa04374d99d16ea25e0c61f389b3b4eb41173757da8cce4151bbef4b51cc9a6415aaa719db4649b8379f1d9432aa8ece1298737463db74566e6ded57cbb00d2333b14f5caaaa09b595e81618f696bde81753347bda4c26ffe8af4cadaae1d9599a7d8df18e1812bf8fc162b2262c751902cbcda858f79c1ca0e8d67d1e442245773d63f0b4fb15bdc12150f7d)
(br 106
(br 171
(pk 7 19 0x5be25f9e038478d6a0ae078b24a3de740c8b776385f07f4592a081c578bf3e8a0f31d9c9613d18e71f3a9168902fbefa19c7cbc4b26639f5647daa067b58aafabb1f1f63c33e8c9722359406449a7cfd10aece82aa8f5d61)
(pk 9 32 0xa2271a302aa777892c276f639852e80c896b3b89d65c89111b42d8e75e92eddea71acc602b8e2c96fb02d5cd257ab088cfc785963bcf58a9b1a04ae44f44275a931f622997965945aaa26a03059765881a4882a8aa8982d2f5747f162faa74070fba4dadea778cf846d7da91b6aa092c25547f538b3db11bb293ba644eb7c16e244cd155bc502366707c4ece8fa6fda426b59ef2c6f9ba65df05ba2ea146e7911f64bb7976d89dcdaefc7a647db09491e4cae921871c3fe705d1e11e56fb16a4f0c270b02d5dd4ef55038fbd8a8cdb163aa9d771168198947a6eaf8c65725b3aeaaad203a8dbc40d1fb7be5aa036b1be64274784e3e4c35d547834e751fd32b212df6692b7451e2f668c659f11ad85e7091565dcebbd46172e859e7d2817a4f105c46519cefa4ca5c275322f728dbcf1059dd019f4516f750fa4511a06f70f965c6993b9bcac27e8916cea5915845730964fbe707c987889408188cfdbe78df67016d5d126e33cfb35912824b6557f15be984c749063289bc12531f6040734d23fabcc3b4a4923edd56bdf4c8db8e49590355d1e8b4f))
(br 181
(pk 8 28 0x277abdcd6f38981f5fd1a530b82d469bc5adf0dcb1045443e4e1f5744c4e39111454eae6e8c121a921ff8bcde130de242725afeb7ce240e22f3ee8b5e26917fd83e8b4311446831b1f18344e80dd15be836b889624e5b486e12a5226ab2f8e7cbb272d56d6ceef8cec221a8c9c8935a6cf62f3efa9258ef44da2c16d212aa75d15be8d5fd5658924c29bbd113d86de70b54ef725d64459133bec2799)
(br 171
(br 101
(pk 7 27 0xf567413ba292ea54c5c1fc375a9280e86f3e575fc4eff1155d0c7c1a2f1ec3e8244a441cff7dcea180bd10156aa4970e501d1bce79cfab5673a20720ac9e75726cfa8f51bd96a273d87c3741aaca1a43564571f79d0d54f6e10efb44aa45fdf2289c9773)
(br 186
(pk 7 21 0x3ea0f8c970fbc746530dfb52ef6bbe523e92ea31f76984a2b3e83aeb28c27d4a0d46f6b3d76c3518546553654d36a984944db2aa87cc3075d2cbd87b653e976aa75b34b305f5eaef8cace919256a5d9d43ece86dfe75aab34b23726c9c4db3bcf3a9bd1a12a4bb49124901ca6cd6b92bc5552c5e0d)
(pk 9 32 0x88d2e83aea6eb3e317fa3cce4a220d0dbbe4f3baa9ec5ecd0bb396b9d4e7a0d7f38bbda59de792e3e93cd9ec1f2f26c0391289eb3781489b52bd4c4bf7c53571d1058ca979b2ec4e2897acf86ddf2b9ee181aa4533b99c5f3294aeff7b428b29ee081a9617cce06d5c79f0593a8ceaa74cefa1f78a6e5fd37aeb9f1813efbc61f4dd28ee514b9c63ea1dd39c4f8ce446a1f35f3ab992e284ba89125765335230bb692eb7da4caa8e0bb4f782705ff3d80700e965cc9c2e9f161380d8b1f29a46313ace777a6c9b8f09c89bcf6bf82d555eefbd43ac587d0460a8c5abd362bf9e4e25cd31245b584ede7af79376a7b862fa5429650378c518f0daa929ec9e7725a4911916b7d274620b410da8afeaa20e2abda4aeda4a8271faafe0b329147bce4b4fe7b279dd845525118a22ab94de5c33082fdf7f892ee4f179ec6e20eebcf29a0ae68d0583425495a56a6d4b93c926159)))
(pk 8 29 0x41c8881384322b57ae9295ec29b22478c64904b35ee0b59727c27358f94e6b05b785357144885c27baf76694f3609831842887f4845ae2e28ae7b270c37c340816ca81a2ed1efc5540d4584544b257556c5f6169dc992eb085a759623c4d89186170360ef75df2c1988c8a0a6d9b0d882bcb25138616bc4441aca1868c6e195eac3df2c9b6a9ded41be2c4ff637aa3db43e04bed4e6db536d7c9b053bb993bb5a99f22c0c2543091573d8f64c38922a2053d9dcb347f36d5e30cb1e963d632ab1fe329e292cf0db8cd3ea746231c8934619eceaa17fbe22a9270f8b5da190d1f49e77c099d0c9712fd1652a973835902419777b097d225bbdd09fb47b5db5930fa4f6299309366bbda28241ade30f8e382613a1aa85a452fe7))))))
(br 158
(br 136
(br 117
(pk 8 25 0x1c9fb8ab6df3a3364b87f06011c5f471524294b4d594d36e1cabbf82eaf1f77cce0387f9c82acfb4a29290a950e6ac455e0177d0692035240d24edc71e82c86fc8705b1d4e83aa99db5eac20b9f43267571a7d402576f025a54e0b6c4bf6baeca6f2ddf338454a085cced5911933af14829482921a86d84265330a06ff112e23f294187c92ae6f21865f804077f9d58e297d79f6bb69fda794348536493d536855914f7c1610dbb33b09d12480eafde6d1d1da1ce1b39a6a9309d181861ab0630c28ab616749435f5137ff7c6ffd3fc83bf46ab3e5db6c45d11cb6a1bfcae2a366da6437146937f7d06ceba2674fe27cd6ab77aadf827b5648320f6cd8835726c882aa40bff21ed9d1da63fea2bedd)
(br 127
(pk 8 31 0xa9dc43e88fa724c1a3f570f77d1f82cbc3e87b41336b38d43efd7f65f55119dea2c725c9233c1c2143978fdaeafbbc3e6d860a7e925deab2b0d680c9eef3f7b402ab0e4fc079b19e08727d33a980b2f4a0faae1f3584529793d11a0e498320d494e99d56318c4949724a0ebc866e3149d224bb403312157aa087d55fe3515fbc9724a0d5e2b63814a64a9b990fa4c27ce7297b99c570c4352f739c9fea8234d74444a25d82416fd7daa6d7ebdd4caaf7423ab1da5360b19c0ee8f792e1c815242baadf52df81f39d5d5412fd446c71f8342b97a6eff993b92500d3605279d62bf7c52fcbf21494dac802ed9b22497796492cbbd563ae540d31805324a558a354129851dddf9d90abfcf72fcadb6f94e7f52c8fb5e5f859c2d77e928bd0a8bdf)
(br 152
(pk 9 33 0xe30879b9be095718c0b5d864a74400c4c0217cd9377ac733a2f427a8d6af00c63ed2ba65762dd9fb9ba6cea01ef0855dc44ddd7ba9ce7278fc122b6557f63bd4014da9dae2bef4118ce24a263e431785c9e7587dde73c5681800d1211337af349ccdbcf7f62e5bcb5794c1ccdba976a55fe1b109363a2a7f1cd32670e59cf38a9d224070506fbe5d691bb53bcb33937de44bbea75643f0b6a246788908c7573c162103b5c569fc006af77cb356179d13387607a549bff97603cae24271c301e552bea1f01e54dce786c6a75d8c67c6233d5ca559cb295aada3cf41804eaaabfd2a31028770300e0797bb80c418e5807960dd4773652bee591125cb1b5ce8657217bbfd7f5b1f96777561babcff1761f4dc89d5ee2b2ef79ee4c4deea50ea23755508034e2df1cdd74407da369deea5633c1657254dd58a655ba0577d36f513212f06b3777dea48efe13a153a35e7a937574a41bdd4ec0e1eb96008ceb4a00ee8b96318bdd49cb7b8fdf45df49a33c76671df2bbf6f70dc85eab7600ed039e580f8e05a6dbdcb7bd58cdf2c458e4a99211355a9502ffdd14dbd4e5d91560073fdf8be17ca6d51f585044717edde77a24ce338fdf9360a3f775150aefa9)
(pk 8 29 0x6d1a86e7757cba76596943ed6ba082456ce158ec147a5902bf8459ea55054f060af7cb3f0cdaf71cce106a1b342e4cbf131dff99a631b6fc1bfa5fa9929deda5d3b0ab35083f4314e880070736521c27ec255bbe14ef69176aaf42e3f6bbbef7252f0770ca504eb53bbdb5555c691fa1d0688cf2ddd5c564b32491df1caa85ee9092bbc31bbe42ce6dbd4ac613b084ed64ef90978ae523b0d10cd84de46ff3f3d299ceb7d04922f186ea6c1a578a0a311af2b6ca8e7582c8917abd549777bbe4a9b991f0ec1477efc991))))
(br 171
(br 172
(pk 7 20 0x15677ce5b16953a25439611880e833b19f4e4a5e7cd3060f81f3a1df3b0e17b35b5d494cea11f489b45eef5715d86fc6912a6b289d6a34180e678e3da57d729d718e5f63a88835b135909d8d5c67dde7d518a69d2c4679846f7d9646c63a80e393b156bf2fbbd46426165)
(pk 9 29 0x143565194bb87faa3456db8c764b3517a14a36f35aa82cd9120d5a5c66b179092c160c1be1b2d254a4a97ecbe59066b11148179b18cf20d794ce5944e4765e5aac70c61fd56319ac9736a321ffbd0a7781cef44be82252589123525beb847d0b17d11312319bc5e7755419b7964b06eb855659b068bcda44ae4b398894910fe6f779d9b54bec016230db28bc76aa2bbec571e59cc36ca8a86223ec0b1186588e6c7d9ded1952c65421d995143e222f5536f1937ea4b1f6854422088c6709adfd8e55f354fe8724b2ada6f258bc841476ab7e77137860592b2aaf3b718c61ad5132fcda8aca6ddd1d9ae6c2039bda8501c8913899295fd4273be6e3bcd33509152cf50ed12fb7dce8ca677342ad71cd550aa33350bd41a451da58bcfbef823361495d231adf43f9cb894954b92a28fb46424db78b13b197bc1a7d9128524ac8162ff4bf4af74430c7ec7e15755651948556292c11ba5d8627c962bf79bc6a1b7d90d48852a6cef592290bbd7e9b2c9d6aa5de3c71f62ba89e5d52c92d14ecdb0e7761))
(br 116
(br 127
(pk 8 23 0x1d4739952ac9fb8fb32650a8eaa67ba49e23f520a9141252094ab94ed2fd4dca64a260935bc60c1fb498cd637cca4a577446bd8bc5b59e1887ee8443549624eb1c62ef8fc87497502536d6796ae35ac87ece0091ef1484a9c74331f688bea6eb7c0a9fc2a3f0f92c16058afbeb498d0d04da27ef8415bf8fa123f01e6c4b2ac9bbc7ece097778bf4f5b2a828037787d371f8d48979605117381694394977c9b425e36d5a9c63259ac853697)
(pk 9 28 0x31d74847505cb7563be856ceba1f4d2cb0ce30657cc71f212f31cc7654decfcd8858fe582bdf3bd5eb232b79e5b1dae5aae6d377f655af01cce2b7d3895564de4da59de2f33930fb37747d421f7d55f686b2159749d59f7d0d6fbde8629df60cc7751eb8eba713a967490cdf00eaf9a744e30ef84972dd5f5744c67c0933b5964ec523b368ae3b7b80eea179c8ea2ae89bc37f361944cec199ab2ff449b45ec777d68afda836111087f1157d0e3efd9b0bc98a55c8496aa4d88b8867d276437b90855544f370efbe6f03efd7dcd19a15745d5ea13e455a7b87c45b107fc4adcd7459cdf7405339a4df9d652e975a4844c8bbe44bdd648374501a19c5560381347eaf94809afa1127137b8eccad6137ba4584c66d157366122837b9bd9a970ca99136d2c92c85a73a6149))
(br 111
(pk 7 16 0x4d82805e589f2b8ee57249325c76675198485591e5aee396fa0e8c120ca48b2650c847b2e1b0cbe5c3164320a033fa0a3b41a6dd488d9f6ab43936356ba832fe53574762f4921ed7799c4c3644864b415d18d8ec7f1d872c4d766caeea0cbd45554832be686cce59117d)
(pk 9 38 0xba4af786fb04bd44e75406529b0f83554fa7741c9b3d4a6624649220e269dc56355fd06519cffb172d564920f54293e8ca1f963eaa9891b8fbfe819de3998937747727c75688a030d933081a26527d7da295d37da1f66c45ea1b5922c12ef7c0a4275f472ca9786276d1adf24acfaac0a3a86abe51c0320cfce2ba6d590fdf78e1b0f95d5a80d2cce410072199f2ed9757912fa7d8121a39c56c740326f550726ccf9fed1b71c9888ca3b55c3ef1d2c446511f1f78e19df696039b66e0b745d46b55612a9be1ad9a6f27388bc03a598cbaf2d65c6a2658a5c57ed6682565c2a0d593689c885e677b8997637d46af25cb223df1b4244524ec197fa065d8bce2ef24a0d0a83a0bdd75aeaa53257a83565d5a9b13b3a1b293a81496673ecc8daa55771cae850dabc4d815d1538e6228538b6cdaae37c189a5c94eacea031cefa521b2ece8f7c31a693ef86151446fd67501bbc3641bea0977149b63869b44d24dab26765)))))
(br 118
(br 136
(br 106
(pk 2 1 0x6e91)
(br 157
(pk 7 19 0xefc1842caba675be2d1457bacde0f3d673bed1796438b657795f74a76f19eabcb5fabe5d45fa975084b67ce24baab4468b4cdcbabfef8ce45e98afd8ca8af55971bebaafa6e0b2eddfc4974ca721162d7f4a3f59)
(pk 9 32 0x1de15154b0ecd3d39c7592fca171594b2a0b5fc693134d67372c674a255348721c5608efdd90b3f8cf9a0fdb3c3bd105dcdcb29a7a4aaf74cec334ab5955fdb60b0eff28ba1a359ad8b449fcce7e1d6eeadf72b7f62c7ca3ada6b5072ca19492bdd7f8b0bc8cefc75383614ddec7154d925674376bb2b0e3515917eea721cfd237ea06afaadf88b29bbce382693f8a524a2b1a4d27f15de7ed8f9aa722c5d7e6253c17f0e4ace90e562517216ad9b75236b9649f175e2799f68a6fd27bcb4333b1d2340d55b55f29f51055db63cdade430d5735d36eb3d559c7342abc925d48d5e498b31ccefc221e90da1549b7d4bad748d5c8b33a98fd42dd4a4590ecf044f21d9c6336e09b6aabe77abbac0b49f160b1fb1cd67c5170ce4987058fdb58e86fd21de95ce41b90cae491ca0e7ee2c2eaf22edf2c40a463b38edb1564172b99c67d78f22c5787a715dbd94ba48cb26ad741c1ecd0b8ac27b3d522ccaba831ca48ce8afd719dd2327ed4313d8e651975d4c438da914d17ee22c585c626eb698956bd4e06def75b50efcdbea63b7a3fbe3ad744fcd6d07afd4eaf7a9bd1e4af72ba1)))
(br 116
(br 127
(pk 7 20 0xc54e1f6976caa0bd95c43ed3393d9d17dac93a0b7108c5831fb9a928f68713f8e419069e6b1125aa92a90882aa43c5fde592ca24bad8d0f68d43962f92db9b46a8f2b93fbc5795f697f6b091f622aff110ef699655ea7d90a092c946a5745adc72f149)
(pk 9 34 0x16ecaa1d23384e354e713e7af135bce0f2999c36820dd066d3d26e5d29edabef90feefc0c6a829190e565d9b2aeb3c05ed711dfba84f2d5c319b7d59c1a4c7776aecda0dddef01687654b19cebfb62f1384bb26d0ef6a86c6a91a09a7bd644df5c3c88013f492ea067b212ba0c310e68ce2a37a9086ae46642ef7e1c63411ca7f6957cae8f55669d8b2948f57add2c4f3da3d324b78fb87cb9a788bb873d4dddf39e8f6c4555eb734fe9bc9fc8dd08937572cb8cfd93d3687ea569ce41e1d9d4da3c9ea75b9bd0c45faf75308a1d36a409f533aee92b5c15d89ce4f57addfa1afba9cde22538fe5d2b26e5d43a535cacd3ee535bf760ac00d687bdd4e33e1b559ec39079a6f4b1e9e22a7215a1e96579193fa11ad5a7a537bbdc59fa7ed59c354e25d912ef7b1c124de09a54c92248a957c54e0f206563bdb6a8f48a9c120f672071e91876534782523249c2ae5d1dc31a9bc9e11b715afdba9badc9e2284f2d750d055eb70a94c85ec1eeaa3caa444fafe70ed5909fb46aadaf87b762cba9652fb))
(br 127
(pk 5 25 0x31debb44fa01a4681b2a2b53a0cae4b32a2bdc0f828495e26735a3d0e524f)
(pk 9 29 0x6f34eb8e7a7668550a53ab8edef0c65da53c7bcee30b4ee2ea8a9d1e77ced064b7da5cce09517f6dabd94aef52b5cf863dd6535a5298cb366d7b24c32be867ad79d938c541527c6a435338d29499523412bbec75b78ce22b3eaf4dc2a8f3ad54fbf10aadad8bbc2f746ac7249bdfa8f7d9d92ceef46dad3c52e93a80d565d9d6ef24a64d10b54e7741518cf0e3eeddee4b3c4ec247d886113b0ec556e52f57ddd3da6cad4b37a1de74cbdc3c3f6224ed0755876b9f6715fc923f63bc5734132bd50af73dadc36b20d8ca117d8f6f54e56ccc321ddca4961699def160fbaf3b3da0bd44b8b4c8fd0ef732a785d91415677a774f518f62c83b2e3f5d0583caa3ee2cef651fbd46f9282eb407d6c37b8ae2c9bd9dfa4a651ff88ac33d6ae92d8eef9bd0357caeaaa33dcd1963c5dd387a9faab28ca9bc198945ef7e80ef53acc777312390269cef6f25c1657435fd231dbec1553d971c760b7a2ca99ea1dacb38fb31159decedd2e93e3f696e6f51a19e83d1e0f7b53e9d5be71e99dba31a6e918fd0c6f8c4071e92c2bbcb70f12f4e32cda299c624ec8a1))))
(br 106
(br 112
(br 173
(pk 7 20 0x1d424353f93f24876b3262b34a71712748a7c922f11f43cc96f03c0f22b2e17b712f4633b3f8443c7d173ad5992726938949007b07f755d058e5e8bb7f0cb720e012281479eb248a9e113f13d2e2dc3fdc2e58befc4f4bca82ac91f43c45e7a9c9e25ed12c5d9a78868ef4617a50aeebee5fc31f)
(br 195
(pk 8 22 0x1a51e33ef3c62ef3d2ea9d43f96473d4dd0f1fb6a64290101cc623d5d245e3d8121224b8a27a4bf89e239efaea1f6a76d2203b5876352553fb891c9632b87cf4eedaf703bee48ff23df03c12753580f53288befc2b179ae050d4e3269ca2bbb4354b145e94e2e5f951c4b5177348d50d4ea3079dfbcc9a4abbc6edc4888df4153b692c6a1b048e40efeca5f4a7203bfb71252f0e009d472b76f)
(pk 9 23 0x29d86079385c7cb0c54b1b8ddfa54155899f4a6e5d1f15d2e2f3b825ee424b15c4497b409b7044540f678a1ac5dbc01089240a37c9e39575b8cfacb92fe2e78d46ff777cb2e36d92d14226f7397fde78a1c249b868447c227d35adecb80093915ba4877095b9152768a705ee724a4737872fd4c6a991ce1a226fc92653c09178b90858927be1fb64f63249620700efa2499e71bb1a2464bb1f1a7915bc7a75f11fb1f40ebf2493631fb06948fde689d0e2f4750f0d5123f7922ac67f9e9255f631fb7700f01889091d7c4038cf7d17e92c933eae3e99ce7a3ddf5585f7edfd8cf379c8960f0bdbf9fce8e33eb9ce787539f48718fca83924b9bcdb351cec90f18d3f8ee7893b6ac8ce0f4b7a8e2ec4e86c9788d72a22bff6fdc6d1543e93fb417fa2889bde2b70d3dc1a0687b250c7c29cca7f0f834674b7bb25747522492226fdaefa909cb28f695972593c1af7172b)))
(br 137
(pk 7 27 0x2b4313afcfcbf491c8cf97ee271de24b9dcbae30f455509e9522a951ca5966dc3bbdb0c970dc1ea5497fa16f76fc165b8489a0467dde4925ebc676dd095c276b3d3bdbc7da302c877e4b83c862e5fe90a97e5639ff48617da0f90c9c2767518f76be8a4d4175d263eb6f79fa35aa4a0ac3d5f146742442fc4ea35740c85ded30c262e67049de3c1399dbfaf4f)
(br 152
(br 67
(pk 8 26 0x32413b4bc1898fbf3bfdd02ab32118277bb91e9418c56da45037514bf2704e16673bbd3245eda8bfa11425db705773910f2af1c1391a302d9d45625ee9b2caae9125283979ac0b7a826d090ac3cd355cbb3669b4605bdc56ff3badd4e53353dd28070befc568151cc856d349c275d860bf683d01bfcae03a8ff61c06e64377fa2b6a8cc92ba8e8fe6d7a22fecfed9d270390adca7a21ad550ca489ebf54e8a5733bddb44e80cee13d190c24838e67884f7213d1a912c7c94f)
(pk 8 33 0x29dfb9cbf68c60f3d38adc44da9e03fbc54174a07e69b4bf87aa3fd7fceb8d55a6b68add126f73fb2508f144b7bcc85e84f7047da22be119efed32c70aadca5b61b247ff2545218608a5a306e0873c36392cf5464e2595f4186ae09c72d64c70085a0b7be4888cfb897e9d47277eacf78f1ce0b7a71e3a031ebdd62cd554fe718f42c168ac899c7dd1bf519ee239d10037e3f6ebe11fb009486dc6a33bb1db4cf1e7d23bf7bee894ff9951a82a44364aa308eae5f9d467b24f5bfde73582a44bf57823de1cef910d949d423a095e64cd4227ba23dee9935884d394067a3f5dfdf26589b4f4883ee247a5ba37e1b1577e6785684ae17a95ff12c4515b6dc864eaa13c13be2f77a657c2fec855f463d57bf4d69e5905))
(pk 9 27 0xb22209358cf675597636c38443515ba2f00562818b35fbf3342a9418889ac67aad9e281a5907bbcf3ef4124bbf41696744972514978efdf917bbbd931e05f930ef7450b90fb4dab108bd4919275d213a7ec492c8085d3c2ab48fbbefd06a9f1ef7bf07d2dc439f6887ba3e71c0d1e51cf7c20d297f611c95051618bace5d3aa5ab84ba5954bcff2ebbe67bf252211590ae6b55bbf7ee2c73910cb3b496453395ca6eb79faafa0617c39495c552f388fda4a52fc42dfef9127f5917a3d9a3540cba48e3e0b0f59c8bf49235da15eb37ede0aa5167c4116704c552af721d3c1f8633abcdc2cc392e640fe39e72b7e82cd622992492e11d044b4a0f4337d195e7f9291420b95d5f0c5650e2c95824e34f5f92e439b9bde2c71c645460b28b9cb3b9bc67917c51e1bb1c4db5e71fb49cf0ddd2be952704fdf95e1d18715b38997847bb25ca325a489c27456d6689f0d8546ae317c301e511a85c9713ec922093bb3afd4792c4d5c67f711554d6225fe22be4d551ef725bf5c4ef4f1f4c908ceb20a28c4e2add59225271bbe111fda5fba8258e4bb7))))
(br 136
(br 169
(pk 5 16 0x2316658320c0526974c465aab3e2f2119cfd1e11bf9c481db5ee75)
(br 157
(pk 8 21 0x4dc86050b5949232c1450a4bdfead2492e1500897395d55459919533def5389126662c328bb9986f533b74ba5e6da4d4192bcfa951fc591ef59cf520be8647e8a848b29d11aba1f33c7fa691ad1670957440b73da47d44924971eafa196924a9525ce45267f2eac05594321652a3f19ead7f51255687855601388e5dd99cbca6797ff0c52f45354533def0fa678bc838b2192ed67bd4c4e7dd0cb16a5555d15d0060c721cbe9277f45fa4ff43420fe1bfc3f7393bf)
(br 159
(pk 9 24 0x4914a09d69b8134f38bbfcabd73bc2c17397e8ea4b4e43daca5f930781f325d8a33dcc5e451785e6353a235f916a9047c2fda8624b28ce057faaae6772632058bed9250d4e0527976fda43e5d3b82c549b8c57e0bda32eb864b98db2f6d6911c2a413529a1c513718a18d82dafee3ba9c87757ef71a87d2832f75d69521c9b7048216d34a6994a6642ebb85905c2f71945e03e0eeb6bdefcbfd72edcc7b14833e531384a61ff7974e1432ed051e652981c833247d58011bad6707d2907f49f14cca490a83cee0bdd0c81f331194a859eeea75564927a5e2cef3bccabb5d29df2d167634e5a92aad1bb0c59dfa29dd7a25e5038153bcbf1fcbb05ea7a3194f160919e1906e1059071182fe8d3a05a181716f53bee8e1da3ba9dde5e4ff1233889acf1693a4113a7194325343ffe17fa9170c03f445355135d44883145e94e40cb6846d70d9ac33a5f4e4f77bb1a9553a156989a1cb9e01c2c2d037766fc43fe756ed67c9e08c7289ab7d)
(br 165
(pk 8 27 0x344cf6bd5b3a655add8d1afd52a83744752946bbdfeec6e8a0dfa9255b387e625be6b18cf41209189771608c0a168eaa2ff0386fc1ba20ca49dc5dfec0659f032ea1b2742ae2e34926b69ad095229a2521921b980d5ce2efe3394913e58890fdd56f84aab5fa77744cf91a9736a2d15f469bb5275aea55fe1f0c90a65548b4a7afb898a576e8ae60bb6a64327d744844d5629547da77f0a284a9dd4a85ca7bf8914ffeb9b6865fb07c2e2dfe262ca71919eacfaef71)
(pk 9 26 0xa6f7251eb264589464a44c2612da71a7064f5929c60c43a76d0a8d5947ade85332bfceb3b81d06265d9c4a4c61be7a01cc7ea53bbcf5a086e52833aaad12539061bbdb5ef27426523e1312b28b8a4fc7fb4add879494467db153ae247e8f02ffe9255b45de013a8920af78c427b5fe6d3936dbe4afd1f8724a52f56d79f1f9f4393efeaae922c3c73a1ae9489978d12e89bebadf87e51fc3913e73674375f86cbbfe4de269081c44d8b11704bda4848bda528f0f85f13549557f4d385ea8652530f90aecdc28fe737e10d017fcab1b99e4147917a57c2a757e093884709f7d6c5feea2181ca652bad2ca0ff687cd1410fd050355299932eb8ba0d0dc84ca074a1147a5ed20533c3ebfb6c5bfc4c8429e9aff651c23c244dd75fa063964c8fc3e1fc5213fc3e4286f547bde6e6d1e125312e9134fcd70cf1b79ce10f932625df55fbfd54840e4af3eab095011762cd2cb7367ad)))))
(br 116
(br 112
(pk 9 29 0x5109e3455fe9bb3ad2675bd957790e5e918e1671ce39c9e192a990dec227b1912a192ed3594861bf3e1a91b07f49918a95d702a7caca73bd9ebbdea76523139cf1f07f339b3fab50e2fa6e01059c4eed8924eb1799a8612d69b968204d788a94a8e55a83ff0f1a9e2cdf94860fef00b7643dce3d43ff4688e52e3c5d5f2bb19633ada4ce17eb4152f25d9af475568861ee79ebfdf441bd78bbcad492087b8c7b4a956fa4492e318d02a5ebfa6e13f0c863eef8f05f516f0d51a33dfa7cb9d209be417a4b9321e73c86de67237486a708e73c9b93e3187d9a3f6b9f7b4ad7cafd7a9f51ea77792e8704b693c6561a9a466f0cfb91a0f4cb2af57799dce58e72e6458fc4fb0c27764e10566efd06dce1143870ea450ef14dc6467064e78270a53e51c24e4f37b5dde765123299d8fe350c9c225273f1ea32861521855fe6275c31bd2643c7c4a5e2986f68fb48c3ecab5c7ef11afba9)
(pk 8 24 0x7f9fe53f5413d3a979f67647da113aa83ff526433efdc2abe8f69e6313c2bfe68bbc36bebbdd902a1c3889753fc4f830925c920ffdd5444ea2fd678e7f2de232430abbd94ff0fcbd5444ff4925cf4de946bffdd2b6ea67fc0aaa1921745fa2fb6bdc97249e86cad264cbd53de26fcd0f086fda10fe44fd67d4a92bdd050e994dde2098658c6a651622c53fc78cf1260ceef10dc2252481baeb3c22e224fe91fde24a79e5808930187ece27848c8da45e9326f5699c3c4fcd2641ef7027bc87778c9940f067bc8d31a4d20307aee00c02cf28e594ac467d89e679e8fdb8bea98713359c527567cfa114c99472fd31837f73b847c4e11a81b8ca7803de8f568e7aa9f768230d9ace0cbdcfb111a87845e8fa9433a1ffa3ee9e25286f383d0ead091f))
(br 111
(pk 7 19 0x32fa830dc7d8ced5387356a0c1462674f1f6182c8d0ca5cde0642d54375fc4ca625cfbda31253e99c8847c43ed3de27e91413b92bd20bc4072992bf43626ad3bbce7a6f0f19d37568731937889ec50bd9c6f91231be85a68823253bb8de28f37924977add1f49ef5cd)
(pk 9 26 0x2706ba20b7b89f0176bf5148b8709c64373d87fed221a89cf6be117c371951aaa086c99ea13c15dd70159c9b9ec16870b496aa1f4799d28178fc5d46fd6d33b85dc272aa5df63d9d188d3c21488e1c4e1b62fd3d916943719a19871e16aa93cee7da5c242588cd7065b5fed16b3c231b0c23327d93d948b4c86cee0cb3a09f68f27f1832fd56be946de04ef58be33dae8543725329484eab0dd5a47ed22d2e13a521d2619167d7d9bc8b21bec888b24c33b9ecea53fe0da58653ef6afe775d256687c2a9b875b4bebd4fb2788924eadabfc59bdd935c7d6706b871d48c5b342323249bde73dc31321d2c674f22c451a2553ff4aaad1a3502b9cb3ad6ec2e2cf4dc28910a85e3d018d70e11673b92cdf164f133dc1099f75452a55bac5883161f9b916ec86eda2671bb8ea9645bf85569e0fd5291d5be284fe3ad45a492a35e556bbe1c462cbde8511dc960913bcf00f19942e6ee4f2592ef6290eb5a4f622f78b290ca65540acdf1))))))))))
(br 84
(br 146
(br 112
(br 134
(pk 8 28 0x9e9b0e303bb93c6c1b1513dbc27eb92503e4d74d82bff493c17db66a6432420b34bba8ca20bb345a0fcfe28dd0699d0eb283f778a13a28a0e4d1d5371e6f3cff128de5e9ae7f6071b04fb25485461d79936075e10f032695e9ea70c85af3e865f07a89f20ba783c077794e920529c0724800d6ed0feb3eb2e4f8719e3d1b47b89ab1e92c844f8ea832641dbe79a705aea29ac4ff115e7e03a3c92b7c162d8d)
(br 60
(pk 0 0 0x0)
(br 94
(pk 8 25 0x15fe5fe278cbcff2f51d92003493589ef41739c73addf90b49cb28dbe19c1bc44e5133c33d6ff120d89d75e219288e836274347b28924f0eb782e81b951883490793dd33a88375f633cfa71cfded2863ad94831757bfe1c8132432a7877ec3abcbbc43fbb3138d87f7063f359d7cf28a789cb1b2ff37897c502020c9e78bb25121d8e0edf289bc66ca7e109d48c411b9fcf48377359fd8cf1d0a3ba87ba4a030e8dd196ee04364fd913e7c5d1393c4c94cdc4a8c3c2367ede7c8900c0c21d29e8d64fa492191fa8d1e288ea38de49030183bee40b313ccfab02d7741c3f5789f486b81f720c6444bcc78cf2ebf5243bf91ddea0eff88cca054c944992cb38d0be39edf3d78923870e87c161905c320fa8b28031e403baa39b)
(pk 8 24 0x10423a513066018960543d20d0070bcfcf5ddeac95446278a41dd1018ba88eb322dda05e2ea3a4d00a7f1d933c2e1bbfec4f0031140ede0785df27c1804ee33c93e46c01f890097437e63c4f163418dd85a2fd1fd460b7b3c0222addbbc2efed3c67c6ecfda8d1e764de87f3e08cc9f3031fb224cec09e63427c14ba1f8390f3243933c8d89e07206bb952354427c6a1d9202456f22b490b34de0f0c8fda5f113cfd4a270b947cf06d78751fbe1d74340351bd9ea741ba416175d74c67c6efcf9bca764d4fe1b246f9e33c2b72204fc320107d33a44b510045c014b8a37487a31e575124bad8c078d1dd464f7a3a8f96cfc3ae87c1a86a337929ec59b))))
(br 117
(pk 8 32 0x8d1e9299d19fd8ea1a64f2361b854b9793f87826f05afe738d42aba173d7244f8d9740da89e7d42aeb6489f37a8c3fe686207cc51c64679506f6c273fb51d24de9c91cd2369406ed628de9e270c86cb2aa7419912a0475ba962052ba255dacd82d145029e669b8d5279a043642e4a9b5abcf0d87c4b075526519d684b516537fd8689e0bb3ab937a34e7349faec513cde03a1de429f3493cf9f91a7aeaafa8d990674dd6ef964a45f1303fd341bab4a8c6cb99e70e3237abe27db63a8bb4d39e46e1bc751725c6a190159dbe4a12a7666dec4a5d06fbe254b12ac86e1b2223272625a7165c4a39b5237a17f66486d787507f17a7061e13b26f0461b86ab291d928691abd37ae418f49f47)
(pk 8 32 0x563e7710e96788f9dc64875102e8dd377de5aa90f1491d0ee7066bda488d0664a88d502b987c5cd4b355065d4ee6b3f01c7519c7a1d0494de4f3d12d65fe6b0e868f67bea1b1e989937f199d42a91a28f7d366f2c33526eda4e753a8ddf57afeaa4a53437bae4b28d21193793e648714a58eb35d187cf41b3643a3c96b57fdd164197bd706c199bd1c26669d307c240e0f06b555abdee32a70b86c873a9f8cd3cf5259642aab578fb487481739291f7548d77f68ed73d27)))
(br 154
(br 118
(pk 8 27 0x739957f6d574b8452824cc1e37c5a3e185a77218aecb74bffa9f60e6d4320f3ed4f56ef8b5699246cb21647ebb0dea19796bf9ce4a169dee64f0d67e8f45ae6719f7b47ddd20bd897839b4be4a34d4a0432b9d766c5755ab1dde9a7ce5cc1d836f8934dafb811475beb984a8fc6c7a1b45bdca5e75be9bbf97359f277cba455d3ed940b192482436f3b68af1e4cac9743d370c2d3b93ebc26c1706191d6b6d2ed6fadd9dde7f25147abd7320d0e0440f9092e6b23f51ad5d13d48988ae8a1b2d78c9e338b03816f27580e8f3dc70bd94cdedb16628b99f80ef2c00c8b548ae7da5abcdd07a6c39d94ee8a4f7a22c1914f5bcfdbcfa8c9732906ae2ca70eba7457f75e36d5b50d998cd4ede3107910efb4926ff3a1)
(br 110
(br 111
(pk 7 20 0xf5f2df6d41e0547a9c4c654f06ddc7525c1efb1f6a687adf7f016fbe723c49027c82c451e4bbed6a04cd8fb77da4796bea5e0c625cfc2d1c2fb26eefb50cffa5437e99365e74312f4e4f654eeaa7da51ead7344ba0c9e3dba99d09125b40e25d1e6224dfc161bbc45a9fa09102505dea75182db13b92e3a5789f9191150df51e7ddd)
(br 101
(pk 8 29 0x4b9ec2a312ec3aa33585c96ef669dd7941e2f6d23d4f163292e926df53d6281b8b12e454ef384eaa9ed983e12359062d3c23fa5174f592ce38b13dace3daf4f545b62e886e127189d3d84ecaa77d3f851eaa324783df625c49774786cf47ef39a604bea2cd63b89ee8125dc1916ba050ca9532975f64a8a822a3d9ac09833d0ebce4aa77ac8fb9f91b5f4ca3f0c9a47eee3d4909d3edd1b5)
(br 91
(pk 8 24 0x20c5ed2ff3f6da378e9e28947ae83a4ef38241d4913914466b7bae99b34160978a3de56a350cc8b6c126b23c161d3599ef107ed57966432b48269c5ef74527c050fbec65aa6c5a4120b5387dee1d192a936a3b52e51a0c4e667d9f516750494a509c6a6649252979c27692ed46510dbce7d1f538bcea1e1bd549de706a3c5122deb359bcca27c65aae71164e947d45c5178cada8b12c7b307ef2bd)
(pk 9 31 0x3ac7ee3c5e3aecf8ef3726e8d47f52ad20386de75512c4acd276d1dd377391775f48f0cf7df5037208c8e8e9f1dcde7871b9c94543708e5d7acfdaacdbe70e82ad6358d6ee32fa4dc151f0cba72326d05754abfc94370472527f514829233a62aff04eed20e230d8162fc88b22cfa4ad2f127112ee1cd18fc327d85aa7078ddf1848150377d8a19057a6bfa08dda1fc837acdb1e7501c773ec5a678c0ab7d3dd11d3190a4660a3c9cb1fbfc1ef3d241d0f43e11c320ced41bb9f61cd5e35bea3029ed32970fcf2d9aeb288213afeba3af574d1186d1ef3b68fce38bf2de1f4bb2350feeef3916d717b17d8b3eb88e799e45a53abbc5ed2f4f743f8c9e4e28f178cf33458eef755253913a6d1edd4dbdc5e1927c388f9ac7d8b778bc6c6331cd1916557d038f45e19f121fc0ec3ff94f1e83f69167b62837717864e52e1f5dca2f127acf8c6d203a8c9417793bc59e52e7dc54c93769820e9a5f54651fc164b85a3f8301c24f23bc78fd049e993abce4e5a8d242992f90d916eef380e3d7d4c9243c0df96fe37f9947c21384f14a5757f4dda8fe13ea357536f1271f6cfaa9291))))
(br 104
(pk 7 23 0x8daf34d166f17c3ab54baa9169657e483aa39b2bc33e7f18e3da8bbf9d8d87941e218b35e66ba270ebb1bd419f3e0ecdaabcfe31bb3ec4a9c7732e65cfcb39d36a37633d5d5fd1e8b48d083f8b6f96f84a9eb2aad03)
(br 98
(pk 8 31 0x1f94d28a0da5e7c5f39d46b3e9fccd1557cbcf87d0fe661517d367382c724dddcb28d7d22a5c2d198985cee2fbcf8cbfcaa44ff656b9bc27999d4fe093666534e6d0d8fc561c8c87ecd4abecb98dc26dae322b311ba4da54c845365754679416d13de865f431ca9bc19aa45b99e69cf2aaafa2ac8226d4ba6cfcea7fb9d94944bbca2824ee197a615821d79c8f7a40dd0b9b30cf922b2ac87ede3d4a3ad38f497379119b69d4de7753bbe650cd537cda66e892e490e89abe7553b627a6f112f07fe7855d101ce75fc16f3e8f18c44326520dcdf6843e8fc124ba8c7d228422926b29179bc3ed2170f)
(br 92
(pk 6 23 0x3cf40f926e8a8cfb712e3078f3d25021b2e8d79e4be3edaa0e48eba66495fd469bad465abc908aecc96edfd83cde8f113ec2eaf9eb6afe0b12e0a18d899d28b733cc5a91892e42d7)
(br 176
(pk 6 22 0x2e077b1bcc58b3f9dd1aa747a0748fc17830f8e69fd93e41716459ccd84a9a613a69ef8647e181846be6daaaf5ccfb)
(br 94
(pk 9 24 0x4584a172720e3d4613d793cee32afefa0ec58fa719dd3fc1adf5fd37433d42e6c4593aea58278a136549197a222b32522e35d1249c75eff559947de87db492c7e5bed33bf1f5e5bfe7c0e9341d0209ed3d41d747f6ecb7db7cfe791fee32b3099ff239124a3bf9c123ec9bed12d2a0897febc67be8fdaddc588a45b76ce8ac1649b76bdee668b831946613ecafa2720c14e338ed8e2c560e9ad1a67cd8f5e70e9aeac66028d3e339c9227fd88bbb6ed4a9291704a76d0593c7f0637e419453ed75321ba092d46e8a0c1f73f39a9e0add179e5bc4bb512da62917eaff55932d2449b93de5aaceb3de88ce3c921f66c7c323fe6647100eea6ebc75a2efe07df6be3d66c9b1f40c955f39c88de7289f84f9343247db6515efa9b3cb357cacf3730cce74adb0dbdc8d8b0bc9)
(pk 9 30 0xe9e90706777d0b26c148b33c45bd271e62e3c376fd8fb7f02c4f4e97498fde48fd9f8f2838b8d22cee8f3d6a3f89ae9fb09d1f9c883273113cf433273cfc94103afa419af751a263ff23e84c59af5f09faa433609de9a24c909c6a8aba08d0c4c6dd8dae33da60d874f4941a8da1dd5bb19fdf1e4f66d4a899171e40a78f49d6bea3c9f50339ca71613999931fb4835d2619f1a19e45dfca6aaa72579d9543136cc9c4dc59310df44aa06e9a249b996b83b6a4b35da63e0d8ccd70dc5aaadda35ea9d024451b35393d027089928757d5d690bad7d4db3f98905c9c97238f24490637737163f09579e91c621d43a220918a25f5321d62d4e843c5d69bec09d8ab522bcffed5f0d909f14cf059175c7d40c684a8fa81712d769a06aa0f9883f2381c25be83ee725af349a7c8cae649))))))))
(br 136
(pk 9 32 0x75eb887738c4bef2ad0ead42fa17b3d5e368d7f632b499a0dea27a5eb8a3469cc9abfa51f837b4097ab8b334adafd8b5004074a11afefedecf77fcf81b4a43d7aa164da6d3f7aebadf0aa8c5f6673afe03ab5a49f731940db290d6ad211973169dfaf01418c41246c455af3e95fdafe9fdecf3f62b8b2d64d0885b1a77ba2ca2c45e7c758ab8b168ad6aefa8cee4f4fe3f550fd65b5d13fb55491b00f1a55a8d168d7ee280d808c4fda4d8b4dd7f7aa955cd6ad715edb0e8b5192c85949e5946a980fcdacee6b3aed208dea3bbef3ef552a17d293c3a6f56a8d6bee2ad645cccaf5d727ab43ab551a1b35788a2c85ea3bcfae823f2c28ed492b76f3e44ab55e8379c23479d8da5f49b2482c3e44a0c1e8f775397449662fa6ca391c1bad5bf56b9837e5e7a35fdbcd4895d101ce74d90b2e9895b9aa9dc3ab7c45e7d461a01febacb35551948462aebcfab4018b5ab08992cb5af79ef306a474d896fa190f93f8dfe75)
(br 98
(br 125
(pk 4 11 0x1fe220ca7aeaa9dde72577cb26627c5)
(br 166
(br 87
(pk 5 17 0x7d988fb9bae6d2298f02465362ecfb4f29cfbf326d5dfe3ed945611cb2d725)
(br 111
(pk 8 24 0x3b94e5e264159457a85e83ff2df6529a6f7ad7ceaf309d4fe1d3b9bc6d7f8b7cb3d32ab2797e729a267ec520c02fa32e9acc6f0fc659b3b4ea190e9e94d3cb7cad3f53874caed37dfcda6d3d78bcc6fb3410cf8a770eacc4d5a611907337bcd9a29f57fb7ea91e4fe41b3005dceafab995c3a61ba05a5e3eb34a2ac80c044cee39079f8fa2a4063a1f83de24f53bcb83185e937738cf3a5bede1cadc2b7f1e31608a63f2ff6fa0c647e9fae865fc2eafb)
(br 195
(pk 7 26 0x4dcde7a438289f82328dc6579cd6753f1e2cdfe758f1255da4a69c2db2507bbc5615668bc0aab8bd6e7529a0e6174c6a320c4c2ae2f4fe83bbefff70c609da063da3293aff4795ceaf39ebb8cecf8c21959)
(br 101
(pk 8 30 0x6d94a09ad4e16359356547357d361bb28553caff7dee39195f61cbce2e1d768bc2a70b3afd15c79e82eee32832fbbfb340debecc7da9a09eb1999fafe1582b6c370666c59e3987f159a2f41aa033d332abefd3b89f3f66b6c19821fa78dafb7efa8555c6d1cb3a0f0abedce0e7cfd0eef17c92767ed45674fb26d0e57171894d13e0f0a8bdee6677668ada7fc16599576ef718b3a7e75b48543f2f0bffd04ee717d0ca7d8d768fa7d8b9642a0f66a094c5e2b2bdd)
(pk 8 31 0x194655aa70da34d347adc925beea46c19a7ce27cee7d1592b34fc2ec5a173d3baa95c1e30b3668aee873c54d999ddf2a3c2adb1592ba67d708eb0c9bc0a7d7fc9d187dc5e531987ded5cd3612ba53028b76ba63384a633fd4da6f975f43e84b9c093ebd1ea507833078c0db69b7fb1d6e6ab7da35239f5e66d738c27d3846ed71855c831eff5342ea0d84cc6a2b7fbecc4814da3271b9c02769f8df3d3e92d7cdaba7d15bfc322fc787eae6220d4e3d666129f49a7dc2aff15928309a61e98bcef0433ee8653585d762929e83dde151794d551e32b353abef73bf7c3331ed871e8fb39bf83e55bb36db281609294d39d9a8f28bcecba6398545652ff188fbb4daee5d1bbdd7f368837474f5e6ab3abfcfa657dc1c666159)))))
(pk 9 30 0x870fb2b54e0bbb93c64e75729c9f04adaa56d7ddf6d53ab4a55f519f4075fdde7dabb28cb6e4cdef10f54e4cfb8f1587dda193ec1ea621c977ebd49ecd57f70faf4ca537b83d060e4525ee92834b74d91e4de8efa27adda63ea0bbd06f13d8d1f7df0f53de2b7538a96e751be65418fb68efd7f0acb9f5e2bfa79e2eea7298eb9502ea8c83f654b88afb0f032db1aaa3f1cd69b55a4fcd11afa5e84824ba9520d3d1e7d57cf59acc4da3d4ecd15a2bfcafa38aead278cb5c94a5e2b71f26c0f1088524430577fc7db3ee2473bc5f60f9f7155c577a2b36b336c1c9ba5718f42303d4b5c89b4448be8379d1acd3b81337078f62a16ba08ad64ba26e6627ca67ded078935a75a6c093113dce36bede9b407226d6688b78de2bb9c5466a301d6eedcb720c442a37cde1e4b8978f3bb353774b992e6db71159428761)))
(br 94
(pk 8 31 0xfbf21646d7f0fa3d1a23fb30c8b2967ede7078a3adf51814fa3a97c25becd811fba64b70d91478b0bc99e64e25a64ca270d948c5f57bcf1306c5f047533e437edee8b712f51de7d1ab9a6c1fe5bfcb76273bc06ad51fd73095799fb745370e83e94023ec13084edf1127709c741602dbeb995efd8f4ef06279f7cdd13c808d90ee01569a6866f411b24e589fe3033f01ae612a1d77ab48b7efc8fbc9552a3dcb27adf114d8ee5ef13c80b8847f33c835179d46b54c97d5c791f4fbb76134e58b96b57fae6b72f87dfdb8c6eddf1b9e4029f6f50fab8054900f92d5e594654338c641622ad5beff439fb79a35d15abe8ac49fed321f6fa7986ff79d6afed6f8af6893e5ba9664700a3cf6f8dd8d91679e780c8b88c0f2945321b575bb0468381e3719e41efad4dab2a3ab)
(br 50
(br 92
(pk 0 0 0x0)
(br 66
(pk 8 31 0x1e936326613e3e0cc030b3d8907c145a9cfa8ee1e6d21457d87222e8f067eb470547ab475f3a8d6a4cf513ddd1e451f6841e4afa6d5192c447c7b5e213ba482eb5263accbcfc66d1f6f5e332ebbedb45e0b8cbbcd346e8f1d47651d380f4734742686cae6012e99e12a02d699832d3368f0bcc927ec4d85dae1e11906618bc92ba13c5065982632864294fd74cf5e6496d5cdf643653682d73af393d432ad0e595e6264900b47398bb1956ec95e5ab61bcc922f2168eaf0646cb684e193ed01925e64fe9998044eac6675f3f9218322d464cad717c3396d7a872057a117dbc8f4fb17bb805495cc5ea355931461b2b99c9f6fd811af71203a3a5d5ddf7f6ff)
(br 176
(pk 5 16 0x1a3bc9dd075aa0c5e49395be0577d3226daa321)
(br 196
(pk 7 21 0x3475383e1953c1ab40239ab8daf78c67c57e24f2191fbd4fb5586d6e22ad095391e54eba2b7fadf7f6838bc37417533e98a8e226f5bbc55abaf54c87ad457276f868ac574a5301dce33deafecd1fc998336a15df6167aff9eb74396847df96efa8d7f)
(pk 9 28 0xdc79135beef4fe1c829ac3e32e24faa35d113d7acda95218fb713294574eeb98bdea996d05e0f26426d0987bec66274137dc1012846442ca6d34726ba478257305bc42a6b271f4d6ef79e80dfe7ac4a8fa6bad1943304b9a03f307c4d98a7834268e9e3ebb8775d825a6a3c7e2f5d5cd9d0599485fb223f3f97504fc9984e5f95383c0756ba29913960cbe93c3278fab527cd8ca7d8fa79c377970d7456bef4de7e5b75cf55a9cc1b27d066d49e84e8dbf564199d79c7da1f2418484abcb5be1d7c8256af2c7eee514c80a8d5c790287c94654622baefbd4fb40c2754a995fe1187a4a11ca6ba6f5bae62f258342fda83a64e4f53d4739f61942dafb5d569d35300bcc367c80e9979d5ce9a51ec30e434f28743778bd733d335d4086c98fa217aef4cb68bc892c8f115be0f26c98bd75b56a065c4bb335d258bdf5323e3d3ec264b197aad532c484e315aba6f5f2c195a9f5ea0aea3e8141f4b74c2351bbfc62b9ae26f47312af0d865330ce56fbfb02a0e1b8990835477f)))))
(br 134
(br 210
(pk 8 24 0x1323d852e427d7886e693083a437793bafb8b0b4da3f421b86bb5c59850c928f8225c15e75bfe487363e9386187c49e6346915f6c341c2d079c8ef809044c2f16cd694db894686e9e21dae079ee5bcc3a03a062c370ae4e58975e2c455f0cf24e0fca78f6c4450e8979a037d0fd3c72ea2507975b75c45642201b523d0e4f0fbce1a1ae2fc587c4e4b0ddf61afe445b5e2875be4de2a8e189ab90845d77d9b5a916b20d04eea9ef407de993a9d330c9e2633cca6bed5bea3570be73210083a33cd6860d6d8151a571c9b64bd735d2e211325d28884bae8d43bd0990bcf95c1e8d796391116c58736a6bac89d)
(br 178
(pk 8 23 0x1f60fb28878fc96dc9284873ec878f46bd10b78e38b221122d0d38fb65116badb6e493788884faf4ca1f43c316e5fff1f4efae3c5e9080eae6b92751575f6011cc92ff14cfd41fe1951d0506a714cd4be190285472f9295c72cec390f5c0cbb8fc58ced78f3bb6e860fd3bd4af3f0df19ae42267ade71fa1aabd4ae4aff25cd877c353908de962c2e8aca1df684612c866c32cd15f690ffcca3f65f79adc2fc81c86e260157f26f111af15e925e5b8c1a1c503e46ed06b7da007cb2938845bb796878b6685c839b0ef97f67908c8d0d0ea3c5f7c8b2b0bffe4d8dc8bd70660a7808de80e831f9f64499492f2ddfb5)
(br 104
(pk 0 0 0x0)
(br 92
(pk 5 11 0xfa379136fe404018325079ac42c222f387dc5bd)
(br 218
(pk 6 19 0xe28979bd77deea30469b348ebbc8d37a8cd377a9c2ad3063d8b135b8277a30915bbce1e0eaba6c00680d04844d1202e2cc2276e08de799be6ef46a05e75363f217c82aef399f)
(br 226
(pk 7 23 0x9bbe802833ad14843e1b232050a92eee1202935e792a354e13214f6c42fc784e1e2c87415712e7d00536b7412541857cad5b18615d06935e7a353643d722f8c37f2b56b79c01459122de8aede0052e9271b5c4c842d138be17d5cde1e0ae0f37a9deeb518c313394d8924b97ffcb73ec956a4f479af36008dbce227a1ac062cd725cee4f218361)
(br 234
(pk 8 27 0x10c21972d006547719a6b777fca6f5d0190ad4e44c97248f2d26993cee27453ad04635a9be0c006e30dbb1adc925f5be30d1808dde4a83214694d36db5e8208ceb694da34c29e0217ffb1089d20cf29fe5b62216f0063c7daec3218f8ba8d13f28f0d9278cf3e253a09dc9e13afedc6d76b3cbd8b1b44e8a652b8be88cd69352752e442595d162f9ef90ebbd0cfb21006dcbf89d069eb5117d045f97f64b9261899cadc80cbe17c5d9a994dff8ae37)
(pk 9 33 0x4e03e43fb492ba4a0f3784e2a1de28222ec6053eb59e1e166a344226a35d2b8887e6c425679ff41c7aed21451aae87de73120525c4537e33d0744b889243a7d32a7f40dee10932f95c83f28d011eb3c8fb42ce9a6676ea343e5bc52485f9ba6dfe025391da0e1574da344d8c9b5de26f39e31b353222751dac1306492b72f9ac0444a3043edad06b71f644de1687846f1bbbd8b0dc421f358af5707f5fc888e21f716029ba08affe17e0645b280332434e1f55d4608c9c8b5d7ab58610cca8887bfc049709f90060de5a4d2bc59ade73d13a26ccaf5279f7b487461cc1caf8b006083c86360040127dbbf24946c1917ce519c4887ddbb7a1bb081d8b172c59ed8a9d51fd0067771800cb2f6f80e69dba08e244dbe7cf227e58cbe735a0c5177f9884876e36147f3c3eedde79ad1af38795eec6672d5c83275a8091627fe13d0833e546f388a187c1eb59b0dd07f))))))))
(br 118
(br 34
(pk 6 20 0x7dbbead8b3ed15c645cd836072b63c6ecbbdf15d146508a6fb9066a2bb5897ce2b92e445745a355af3eb81b424907a0e6b4388ac80bcb)
(br 74
(pk 8 23 0x1f6ba1b8fc8a6ab98fbaa838331a7a45c78f719da1a7e565e72a91177c88b6cd8fbaf236041c9dd5526c9d2edcdb51a5957bce22975b973ef97f6d79dd14dca22ef95ccf3b5f6222bb4bd3bf1a9b06ebc3f1f7b5e29b57d59a4e21912f5e1e0091488943de7b710697870669b2b87407c9e4e4d3168379c1e234e175e9c8fddf5ba060177dac3349e9ceb5278c4eb0831b7b3c8909525c33274f4fd8ca193ec74650cdcc6b7740bcfe4867dd780b246f4e5d140bce015683d6a2245d7aec4391b782559c71607)
(pk 9 34 0x106cb0fc8b28342b71abce0f718b768489e66c423220fc9652cda19f7088878666978b19da8fb22d760cd30a9bd6ec97248fc51db55aaaae8141d1ef3bcff920edf558751e2c6c572245f7cada37f61f6f2230cf30e1b79edcabaf2195afb4d85a7727bd6e62a399a1ae68f79d5ae9addb5c662b526c657395ccdee4a56bed1e535df2dee8c4b728c5906b9aead4ae0f47863e46c51ed32d594e7d8fbf1059bdb56a6645081b8b2e999b5f65df24b06a1c7e8f45894975e458b78d32657b96b362b528c8fbb98d756551b88a23fd796aae83a65168f027c411fc8fb0f066b477d9855753757ad555b46c4565d678fb3dfca1cab196d3c5e57f25d2330f9196a91b6911f60f438fddf1f6cada4ded4450755a64339d1f64bdccafcd359f370c118666494cb3a0966b69b52dee1908da8341f4e09749369ac977ba3fcae6efa6c33c669a0d6aee3ec7dd6bbea3155f6f4ca25d5b7f26ddd4e3353da8a69bda249f9734d8c99d3885aa7079142725f)))
(br 74
(br 81
(pk 7 19 0x2ad0e2ca61ac56906b36cbe427e97a12ed3562e55b31f40545f2eb03be5bc86191b95a9b01de75786e5e3792fb10e78a45c3ba3a99489e44e9189ff51eaabcf730649514a6aa359f9d6af719e6e6795d80ebafb)
(pk 9 23 0xdafb668bd3617c64ad3d18c8a4f53a3424e725078abd366138e9a07f8b748aa649d3d3ef6914ccbc7bdefa3ec32fd81ef13943f8fb8b22ee8aafb7ed1a3eda63f79f91d4257322c1875f31e45a7ad5b1772e883e9d501116aff2b9998b1cd86edb39cf7ba0d299e4bcf296222387a99f98b08ff731f774018f0e411c74377ec772f2888a5c8be74c9bc9c368f79c446adb7e8bd54276513e37b4a463532bfc1a8f578894c8b1a94d5eab15f63edfa2cf1a8bde7554da29f4ca277a3a6cd379951e873327197fd374a9e411ee94d9a2f45738f28f7da1c64330c95769c9566c14ddbe6ac190f25c8f43ab4e71133009eb6c58bccf06a7d9bdeaa817a5d45e27d390d806d445b9d0ebfbe5478359ad8b6d5a4b8f43757ad55a1cb3b3c03f8241e3ec64024b9949d92a3eb317bce942add40288d54cc054d8472502df4f59c916de29a2c7c396d4b85e36f305f5349707a1c23bcf37bbe0fc9449bf9c4b84b6222b5a74cc3))
(br 66
(br 178
(pk 9 28 0x4313ed76a76031c2f5ae8b962ec9d9d0d94782c7b963ed1e771dc134f5bc4d622f3a021f9767590e4efe8e106efb82ab2adfb1f574864e66871d448446fabb177f4ee6b479fb44a9d058c40349510512fd18c7eab3f68f5cc40631448c64269fb47875f417268620c47093c33b85c1f194d84fa683650d999d431b90e70c114c8663fa89329c8446736ec3a254ce83288d268d9479396ab095490d644877d0dbce24ea0da5121b026a0d9d1be7acfd97682890ebe8fc4344aea2c95f6431b84e3f661f89579c17e4ab493787844f90fdf6b41ca0cfbf2fd05ae9f7cc43be9169b0dc9416b987487f79cca4a9b272d9ab4faab798034e1cbb84a9fbf28f097456a178ee1f61edd8bf8ca252b0c8f1f60fc93963ba0dc477999242fe5b5f66f1f6770f9948fe3f10a2fb09edd80be22f4d995faaa44267d4522f4d9a2f3ce6ed426650e945c67da7bd157a64914df639bd54e1b2150dc5e6506608fbb40a4a77a79066c7d878490b7712d0eea1)
(br 202
(br 158
(pk 6 17 0x19d7d92c6a65aa28e15088fbda6586328bb345e15f561855b4cd06264a3271336219907c6cee3d0952254e6b7d)
(br 228
(pk 8 21 0x558870e8a13917af111efb4207d3894bc07c3a3ddc6545a08fcd69b39f3ac327747a659827113ede9dd1fb417878f74d6914cdea9bb6a6d0c4ef107d8a9b758bd4673eda11da41bf121557a3f1ec790f4e7df181b8d7170626da0ec38327ef33682c1b8ce2daddc27151e2e6cf120b5b4c07beceef4428627ad0d2238e8377d9a464d324b68fc9baa3e13a546d535d0ba6ccd94d2773980269c78eb1d64e0f932ee553720df647c3458bd0c32fd539b66dac941e93a87f6985f794da86166d423ae082a731ac1e82fd21ad7d2b4331cb1ce2c764a38df9)
(pk 9 28 0x769df4a26716f721a5c1a831f63c1f05557a95b3222d289dee320be1911b6944eaa4c1351bca3e2c328377098f33777435e5337bed03e274c8578c1af7209325289bde2e8ab441f2323f12a2ca7ab37ba2bcaf307a65e30c863da3016b5b5d11f9171eaa9941b309c8dbb07c13a53bbc4a2aaf725ca6834b988e86329b8dc4a84e31112f90f9e464277d21dd4790bec3894c58df64aba05458e3192f3a67da0bf5e69b864167e4da2f51aaa5c71f9669d969a99015f6257ba4713c99b4a6619e600ceb3c978973185fa68d68704120f51d381ff2193af3a02d7f7b92a235d692c6cd675551e3f6df251718bd46de36c319cd8bc2d220cff61ba63712827193329c307e3ee6379f7d10ee3f67e8287f21b92c71271ddf67ef9a8c87d23a7acebcd054e698fd9517bd4cd467da186e270f0142e32b981fd103eb4f2ce82546f369745738f1749c883a22774b832772e6fbaa4c0ced36913d56a131)))
(pk 7 26 0x3ec847d935d059a5dc8a940b2702a94bc8f9b3a6cd040f419dda5ac970fb6847f27e4774f0d6ce8e9f6d24be26f38796b4f31188a3c263604eba3f34dad1ead0fb689f9d34a2998b1055be4ad0f3981de1e52244532923b9082286bd174613916e9b687c73bed1ef390f9337130c49b5089490c60edf)))
(pk 0 0 0x0)))))))))))
(br 78
(br 146
(br 127
(pk 9 28 0x9b28e6e67b4da26a427cccee266ecd686d71acce08cf8dfe3399017261cff0c63e712e6314dfe8244dc133654c92dbe7fdf86b52078166c535e4aff05b7349a8d58937049bbf57e1c5f9961f6a4d77d1aaf2fcc4bffd07666e1d5e9346267cbf9b97ffe43bb90ebf4da0fb9b7cc32eb86a64940d4dafd54e132b359035e601b0f4691bcf26f2dfee30986eec6ffeec83c338a4d1ea4393da0f158fd046b7334755f700f7e4a31468143e4e42670a4ce7acd995596ded36c332bee7b9aaa9ee4c864d99d943e4dfb90c54e79b49f74d2317eb88fa74247c11f8cb3210c1c9105ad28d339f46875268b2f605af69b74c67d0d626724d5236d587458cda35d8ccf098f6a65e39e6defa4df94e6b7987573250a8c453ee4e2990f1f91eb5e00e6935f98bb01e4da31f87443de1a07c34bd32866494dfb8c02a98747721674318d0532bf3621d653a2e78eeef592c47e49b920e81e6c6d06d790dc85d8a2cb3639f7ea7492ff197cdc69926d0912055be58bbf23995215f85c6aaab9f7042bf7650ceb557f6f7e25c64d936845e13a99af046a5572272531b51990ceb2d7481565d7266ca17f4ddf1a89cf6b76992490adff1)
(br 117
(br 115
(pk 8 22 0x165263d070dc670c8758ba26f166e4a7f22c9bb7b1448f7bba0de6e435cbc939759c177731e53c394fface9ad8e1731eb2861d409ad8f748753a887b72de6b8f6cd3c4f79fec670f9ee6f367aaad3d1a1b7b53abd7321e189ede5d89f1e278543768fe4aaa4f21f6713e903e9e3ddca1ce794ccfdf21d00c87357e95f4e15cb4313977463d93ddf6db1c39d533a8d08aa1b2723deddf02a8c986739f360066e8c16dd2e40e2c8be49335c936bb4329a42a226db55226d41723dba42a2eb5902d0f547a4d4efd1e7550fa466b927a9c4e3cdb7b21ccf7317215ba42267b9b11e2e676e695cb538f94efd5cd0eefa6e7ba30d)
(pk 8 26 0x1a44da93c261b08fea3873dae49e5c9ec3a7a9189a34345d490c818afe9795ce19c5ad745f806d273e15cb0d8d4d2696786baf4860d1b8df073b21acde3f8651cca9d0739c1a1bc8cb9c914c89ab982d2b25e5bc8d4a39915218d7724f10dafc90fc46f7aaf798037435535920a3d9d3d578f89498f5e2097581327f496ec6b6a820b4dc49521e01a18c71d25d02f4a24490e7e33a78f63c5d591ff9173cc2e61a0e7b713eaf36f39f46bca9cd7590d93ceb0f86e1513059b193372c8a7c9868452378ce449c5920544dd20add3ae6ddfbf0057b6f1c3462753a1de4591505576166d64637c31ec0ab9eb248d4912e98890db9073ef5d6097ebc4ce1f4335bcc69467ecc29bf165985c857379029ecb149))
(br 125
(pk 4 6 0x7fb5886aa1de27b43)
(br 177
(pk 6 17 0x3fc6b46e48b1f2b2334907d4df9ec6ec1a33271acec77c3e03bc537bfd2792b078cc5cd2de2f)
(br 187
(pk 7 39 0x625ea9eefa8ceebf797f82d732cb5c7cbf870e8550c536b5a90d62ca83fee34f1ca4e11eff4bf7acbb29cac4fb43529b78179bc9552529cdaceaa765f87af6bd4f53645639c7948ecb96b19e8c624734d90ea8c563b27166a8f62e4c47dfc1368c6a735bdcbc27011c5dfa7b53ed554f5a9725e534384e4de26f25410d)
(br 159
(pk 5 10 0x14f7ea2777e84dd61a6ee273182e1206e4816f4fd13f4433ee8d3ed)
(pk 9 37 0x1ee76597fa1a0664a117abe177729a91824bb53abef7654e71a815375be797ae31d94e5e1d959e51b268a69e07c9f36ef0f66ee8afd4f5c72fc996a843b0c66275a9c9ef346ae6864226c771bd5ff54073dd74f2b3dfda0cff2175544d2fcec5aed770b961e384c58e5f81c9b424f6626d1a08c7d4e24aa019b57576d883e2a198f9bb5be758ec6af73bf1d04944d496a3ad7e170aa18254e0f3cfb3596c452669e1d44d1880ee33dcec9c2cbbbd4632edb17458e8d3d0496203bbec93bc75a386975bc6d0e3b4764f1777a0807ba5d8bc170f13538f81fda1a437224ae8cd7ad8ba271bf15a9c7b0c5897bbcdeb90085c5314fe505c225d649009eb4318c3d6f5c5e774ba4c357b200f2be453ce95f19c922e9e7929e48f3ba847b7ea00ca41a66cab242e0143a727f338b152536741aca938120b8698beb98ce218ee62b0584f338b8073a46927f4f2fd2f33ab9c9745de33179ed076db2a038369c7c04d976fdb1e5a936b52a85b74ba2e4d979e64f43188c68d66292b447b504ab7e3d5f85c4e0f3b0cfcd08a7be53c785fb383c7d4686539207ea89d1eb9a34f653b92fdbd442f1d974b31ef57994402aa7ea1f1)))))))
(br 106
(br 137
(br 115
(pk 8 29 0x3bc370dee88c6a1239289ef8e8125c1ff925ccf867c03a4d67b95c67543655e3a041a529b3fa45b783af763d19eeee793c90d53c8b948cf9adb6f6024ebf737b3aef3580ec74f05d4e39e024f1f19d3082c3e028b0d834a44c6b5e048d2bb21536e42e55c242bd20b13fcc876e00bb9a52eaf272dc55868399d5e423189c05e65ba5d737477b485fc9bd160f908492e918b185ebc81da9841b3793ee4661f5716820333f4e4bb49fa0261f2796bc093e3caa01223c94d77c72363279faba513b8d62c663eaf63aac36527b7a1fb6f0cab9d1a71e75bbcbad66778924d39ece77bd013169e3c8fbbce713bfb1ab3b5e3d99dbc5be97eaa86e73910bb1cffdba0fab9ecde35661161bf)
(br 157
(pk 8 23 0x16f90dceb7bf09bfc3c819b9b11732abffd1cf660a8dceb0e5df18b8d16f30ba8ce74bdd21828342e86d5ce217a4a90eab4bbd5e0f3ad840d83c4eeed81f722ec321bd2fc54a25d00fecc67e2ef29b2748627ca60d3daaafc0e32a2ad76d95d373d8355609e214e1b8dea9c0f330b57b6c863678d5177cd9c7ebfdeaa8f7c4070b51e93a0b319deaac20adc9e2b9079fecd2e0d42338baf585e2b92e4437592aca879c4f6822b0b855a46a26950d982cb101d024b80472b74034fe919c4377ea096f74a4f6aa351f0e57206b6d05d30f40836f46a07d789897919766e068f81402a5e2c4b94d15a06db00949ceb703c2c578f862acb3ca6a2df41b0d20ae8c30dd5c87747f6e72667bf27)
(pk 9 33 0x7393d6e1ba4e9c546af6d813de079dee9e57f0cbb8e4c1643158f81a03d490c7d5e15f2039e53c36c7799f49c4f4ad897ffa15de61fe204ae977dd9d1abfb3d8994db121f7b322c1bb96f07ed57e8b654371f9dc36ef40fc8cee81e66ba6f1563f86b3f834a4291580679af21bd92a8ce24076a0262d46af1721c8cf20f00b1d56f37d5c87aefc9500c1adb79a468b0aae42ee893015f377f49ed6292be5fa6f0be2a175193d5ec24231c4e174587d9505ffc73a9b49742e531509d4f921c8c09d5c3dc6539b9a6a8578684534f2fded465f85d57bcceaaa8dde214f08e176c5bc18c314e2cd41aff7caa8d4a60af7bcc2e4ba8d991e51678d5d8c1733e390d54d0d8630f79949982dd17d0430d57c494a661291a9987dfa1723cbdfc49744ef36d83516e885c2a4c17138f15de63969137edabd)))
(br 112
(br 123
(pk 8 23 0x9054f20a912987742e11c532314bd17664faf243bf2b9ebfd0771c120e545d4b91403293d6555e1bf95376683cdee7104a42e919d95f08554486571b2e339f6c7aca95c9f0680d08db8d92c67a8e27d5c73c1bf28e73514c1c353d079bd0ddd9478c08abfca69df8f4e7ca89babb6dc61b3d315cc47a7d5be6a99dd86a3e889a8e4f86bd35752a11d6eca8f75c15d34a47b9a29838a4367f10ef2f127ab995db478356e358dfb89eb7431157854facab346a3e149e61b5134e1bcf718a2b187c6a27dfe156553f93ffb8a6e95837b3b9cf22e1f23fdd6e58db6350a881c8d4b5c5273c336c6c8673dd14c1c86a697edb29a5fabbd06ed)
(br 105
(pk 8 31 0x2b8ae11d4c7a1fff5ba65c6718d8807fe4c26566f3fc1f9a3d037fe5335b6c4c7e7ab9f3b442fd25c88cf92311d6bb69acf5a69d9e13ff7128709d47bcf9a66720eb187bde393788bc5eeae2b8dabcf2137d2b1cf9221f2665c6cdbf3dca6689a60fed9724c566f1df688b27bb35da6bfcf73dffc98b8155bfba64e74dd46511facb8bd0ecd479bc44157a00ff9ef926df19e50c1058c2388a64ef73df94436cd6dae55dddc316eaf8069ba0e9e53386c58f1fd726b8bb2549e643b704e180eae29a5c017d2de8c36427bed853bfe30af7f9a06cc335bcd04d125d9571b25532169893b8bfae5303)
(pk 9 27 0xf2db29acba095c6987cd188550d7eef7924ebfe467bb381e072b8eba65ba1c1e777f6fa0f9f931b7ae4b945c629df87f242bdf49c784c05f48549b5d7e7382cb1a6edb6480fb77d433394474acb7d1f726f3fc6a0bc3518474dcce1f0583fae6243f4d93120d2b37857f7b96d9a431352189ff87c178064788e796b34d3728a8db617e3be59cf2677f899bee54c670347cd617654df93b453e236d4c0f8e82bd28ff720edbc92e7b85f683e7e66b124c536f21c4dad3c125ceaf656fca6bfcf61b06b6d7283821d5d4cd66db7bf338fc1582534bb06b6c9bc5ae442232a6f4f05e4ae47eff7906dc62b867b9789efa6d7b421093c09c795026b69288ea4d49d43b3b6a987c42dafc24153415f101553262fbf09909897e161b6bbd1a48f86aef1655076dba6f3ecd13c34e9f18aca4cd01d0e0b15a18d7cc4153771affc41157941dfe7b315bb5c36539199)))
(br 87
(br 155
(pk 5 14 0x8f2bdd06805e6aa44b93f02bdc8f86ef9ec665ecd)
(br 160
(pk 6 17 0x3c82a4556e95f66433f13b34b7f69375e4389a25cc6fc22a68f77d08e91f7ce49712ab6746ec7e170f04579462db7e2e59891fb3ae2467c6ede7ef16a468ddf)
(pk 9 28 0x9b2bac7f312354feef8aca628e53500c41e3fdcf67be543da0e22c93d8f33ebabc11d5ca40d93d56f379611d740aceafaa0ac6ffc9b2baa8dc1539e06b755d3639ece4480e872ebe8365f1eefadf1576a3dde7d7b8e36544fc3ad4e790e3eebbeb1827e19e9ad95110aaa837ba4c79666b312ae23c9f822f1594db451c6b0c879b5aa7f15fdc22e2150523c58a01a7f77829893c260aab8b5111cfab2482bbc2a0fe1c79de6acd5437250ae79d9c7855553fbbe31bb4a8f739135d7b09aa83a757683d059d4a9eca4fa8627ddf58ebefc7a8f6497ffa865157c7d66793f0baa91eba11dc48055d460b6e4a6f33cd3f347a9bdb198cf955c95db6aa1a793cab9e85db585c227b722c42c3ca3f3c9baf872fa4460225de7cc4b845724b87a3d460900d581b9108d5bcd24b9158255f35b2a3f3ea3c360113711b63ceb12e445a43113d0b6d49e2b8050c44360faf0a70c6bc13888ee341d00d3fabe2b2527b2a277e0d426cd5f296d83489f5952e45d8e092ac863be56a4f05de8ab536681ecd951a93dae9527)))
(pk 9 32 0x3d9b6ea5c8188602ab77bfcf6cd084bed390cfda886cd28956a396b94bfdc7926bc8c664cba6732308bae4dba4af4fe9196267bf3350de6eed721b6d9562b8affeafb248abd721795e64bb04bfcd1775c5f39cf5b6625046b0cba86994db32fd922f2b19854449b11275babfce79c44aeaf5c8bd92f27a0f1b2e50f8c274d84ea61bbbe0f64d182b7fa3de61bba57049eabc67d73de15ccd93750753b1c125350c7eeed36f30d93de751ae52cdc74d6f3752a89a86577b16eb966a4b72dd4de6a309d5ccdc61393633b22fb25fe5d9c46bef334bd4a9377b0d82aa93640c7ebf17dc0fec947a8c79efa3da5fef3e2fdd2ecdccbcd5464c3573885c35415d5c9388fe5bd2a2bbdfba6456e347dd04b1d5f389dcbb52a58cf6f708c30882bbd2321bdceee3253dacb9f9d60118de70ae228f0b3894d3125118c02c707bcbce5e15e543b236478893fbe1d0ddfe9b57cee3c87bd21e490d2846dcc93f663ba6c2393d4a814cdee82ff43719ec541b26ef4baae5cd5bcd6e3fcd55420a937d))))
(br 154
(br 110
(br 136
(pk 9 23 0x411ab35aaaae933de7ba9a51bb83de4f44c7c69a127929b4536d661147a66180be5b625de873ae4c904a4ac334d033313a319f6a3626f516947a24669419ffe8186c9ced7745de3f34c89330dc869577a61760a8f4f657adbfee4a7acd681a23147b5072ffb59928deecc3fe98634143653cf90bcb26518e93cf2d0d447713cee1a0a51c7bc8c89b39e44b28bcff3bdd08b336f6b8c19e4487d26909897ab2854e7537b83ef7216da1bc8c8e799546947aef07a9c9b3f04874a36f212787dee1b0393219311047d0dee4f5bb0955cce725210d4663e6e4d8dea6da27936d8cb040d339935d05ce21b36ba6c870414f7136d7721dd8b094f71ba08cabcf9618a3ae9ce1b299ea4a84e7994868d39bfc8f213bd947e1d3ac9e66278c90c3166f2cd2730dfb9df7442f72f0781ef40e7bb48bc36ba5357ceedb4321264c94db67389e39c540ee339e75b4c581f3299f365be5d8e43a7ac6edb107a23778329e4d9ddd6333b8aae94e5d9110a5264bc66f4f70fc7d750d4fa4093886f6a8902543a6786ee9abc9cb7f8076522dfe6a3a98d31cb7452390c373317bfc2a7095fd11c9092bd5ae91cc6957d)
(br 111
(pk 7 17 0x7eaa45b44bda83a123d9ea0c7a64b7ddc3d22fa0c8829244de5eba79da7b1d5d436c494a66f52a0f0dc977d8f56a1693d4e3f43cd368f48865849efb745041e675d308fd1e9b378bc3122a7248d8cbe7)
(br 204
(pk 7 21 0x824367288dd94671ecd5abcf82bc63a3feef07b4be8cd257941ba5196e84e8bc356119b891bdb135b4acf93c74a29b6d1ca23328fb74f7161a89c26cc8b6b22dbc53138b86eaa4aaf3d8cac22fa55e864fb)
(br 143
(pk 5 17 0x66a2eefad273cd6a31fa3dde3eba3365248bcc2da6f11)
(br 101
(pk 8 24 0x38920b4a25730e994c61d251ca0a6c5e661f0cb69743a4fe4d2442f6da30bfa21f7a4e23f57936ca3bf94791ef6971dccc5e1949d3ec446d4d864c64e3f89a3ecce1127d88396b2f2c9a8f3cc6b4ba2bb0cc3a7757aaa5ce9c7bbd9a2f0c93e9c220c904892789a9218aaa9cfb3b865d1b536234bd8b0dc92a73ec323d0747fc8486b3e99ea6c6ab46ba2e3249121b25c127722dea7d9e8ffc862d470f)
(pk 9 25 0xf8574d324abea54e76d8477a8778b53551792984221f8143db37a3dba345ac9b35198fb29f4ce7d829b37a35d38c6935c6339912f74e7c58ce363d7ab35320d4479b0faa86cbb25249388b270f848d7ef0c32057620b0d5bc12f1257aabcfb5a8bda8e0e84d88feaabc65884ea3cca7b1ead554cc1688c1f0d45bdc123f479dcfb029ed2e168f54d2ef69163d246cc954f0cbac25d7d38dcf1ea483e3717a641b6f3ecd477b878c55536db7fa2f6a64fa6536ee9ce339a6534ccd4054da24920f8cf0c8bda58975f645859c632651163e3ecd938e887166526d994d7a788f5c6cea70b4673521ed3b9cf224924b8cfa4773ec79f6a6538eeceb99f51a35a5c8d44b51c7d9983fb4f4e77b194329432cd91347dee8190c3a624fb0c984d307fdc9e0531072d75cebe12486b1f5eac59524b9eaa4dbd8cc277aa645999a66a38fd4e73a351209dea582458c2b122d320c5627d4c8b13ec761c9a0ed36339c80cfbc630b9e491b0f716651f9eec257b51c3f91b8c5eff1e93804ec59c9f54e2f469249733c1d448f5c79f6a62c46e9507c82f59a05331af8dd3066a9ec5eba7bb083efb1bf9))))))
(br 118
(pk 7 30 0x3299c77cbce63ccbde6c440777c326bc59f70c1e1b9ea84f7db09d085aecaf294770462f6c96e87a6b79db556ca8d49edb6529bdcfbaf897f3e29aa2ef977d32536d0ca46f3bdc45578c59660b3e66d3fa951cf81ba64ddd44d719074cb377d5f01e4722cf2f5b4fb79c44d333310372cb2d789554a54645c34d9aeb20388a06af8d86b3d0cabde782222e0d)
(br 98
(pk 9 32 0x7d87c1a7d2ea195f7457499995e7d424581e6cda2355ee0a7d3e4eb78cda3c94842d3ec9e36bec989f16224901ccd941cf684d3c44642f2083dc6423f79ca28f1799a8c466e6536f47e8f74ddd8bc3268a9c95046b8b0cada4bedabe5902854e70f999312e8637408777ac733e1335fb95f7bf19c73f8f24cf6a98efa33f389753913dccc3c8f3b8bc4494cc1e53ba21b29559cc9161a19b65d3675a9d7404d7da2c4d9d69be4869bb62ef0cbc59467d046763de904972202c8c09f4225e86343d2049216ba3b45c441e4245b4be9168f112e59b40e9957c6cde3bd045e861ba6d74de3ad8a347e31c16094feb1068c67771b5a9c3287fcb8e2c43e237a25d136a483a972522d480e26d94853c4f33e0f22de8657aa232902eea7698f36997cf73)
(br 94
(pk 8 24 0x897595a51e7d368ce3a998643d73eb30c837160d47efa470edbb45a07cf9ae5cb2255e0eb5c1d23d1280338bcecadb360ceddc6b6a9a0dd2a79ca6ba9983873458966c4a868927f245d189bf27d225e7d072d6bcce593746f707a2cbe3326d1343249335abce83b6c1ef7863706820597bf6c67e144d1638e1b7b824a632d1837160f20a2e6cf3836ff2ced91c811106df67919519387d650dda84ecc98fa16c63a7a8bf1d1ae8cd9cf690ca26ad51249b4646ac9af56aa5af7c458ef9f2268de484c5b1b6ae965ce4a1f1cf0fc90358c8b2718db640e6427239067f07ebe6da30dc1a79ab73)
(pk 8 30 0x42408e9ea447d3953a0afb3d1a530fa4633ed1f43a67a061ca5c68835e49b59130da9d298b81a312ed4e8750186d02f22b29e936dcc9269848df42edafa811bb048ac950c9711693d1306ae9085e3c7d80736e9bfd7344936671886db6f7136939d4a94c957315a1bfd74fa4eef80e7d8641c874de176681a8c36ff77d4ea18f2e20b1a302a759374efb4c0f8d9311249a27a2502054c8ae6dfe261b34cbbdf52a53d226575e7d4681339b07c99a6e994dfefa131119dea1107f8d089a4d75037d03872b20e86c58dbdaf2b98ac44fb01ca6194cb49364f5f08d5)))))
(br 98
(br 134
(pk 9 32 0x791dc131d6909abf978a3cde69871cf0c2c6d6ccf79fe2c43f7333123f098a7c6326ba5d0724a6ef509ac89e3fb40c9322f39e2f2f537b5dd1692783c27ed1f0dde9280cc16977c599a19bc2c7e7690e9222f3883e43e73a1de928b7f68fcd666fb0981d94da4f09b292845a5ae9b9bd0dea1ba3d0e65251953d2e1933e2ad3c651dfdb56e34122502314df9789bc973ee38347d8899855ae9b8ad9a4a7d0795ee81cb284df64f661cc32badd36328c9953a627add637d98ea2049dc5a1b23ed309a3d3cf7cae9bf2c3efc9c8f5895d207f0e5bcf3d34dd74071bb272d6f9943701835df0d95bb7f69b3baad8e3a65574726f8197dacba19de2c192899fda7913d96089b3cb3538e765dd10cfd7b3a19378e4fc93a4b8768cf2a7745def11ebacf58233e6f8f2dca35ba6d9f9c40f97d426b83ff24f82c7332199)
(br 105
(pk 7 29 0x1367acebce36c7ac95a7e1d2bf91f7e63ec3cdbdf25cd6d2351b536b72bf9109f4f393fed66af20e977cc47da26fc3ef6931f63e2ccc9bc1bddfe4bee9b6d5eefb692bcfb28fb332b0cdf4d61dcd1f666822e05e0a9518396447d81c33212bf92f)
(br 104
(pk 0 0 0x0)
(br 166
(br 117
(pk 9 29 0xcd59241ce1c58922e1cbacecb1c9b13d62b7d1653b44329b5d37b5981d861cbef8921be87ead2563917aff287d5ae9a0353c1089a738b252cbfb27c3377eaa1b89bd2c75245cdc6f75909a49832ec9d3171e9bda6663d63a4873c594b1edcb769f3916313d33fb2159298979b0b30d98853d37da5bbe99e74c833673892a41cb58062c598394f730e82fe736ce745ed3fb1ca0931bd6e46add995d16b99d3da41f38729b39d04987482196d1f7e13a694da7d99d526cd23f0c9368bda4aad52a1d43a34a70ceb33d70de437b36195971bc74948baf41cec8afd30dc9b66ad2179c63cd90c6fb4197d89a8918914cfb27b5c37164a5b9f2c3662dfe5c779c6611d376b9cfb48b379ce1bfb50894fb4593ee7df1b54f6fb4956b7e0a3de72df390fb1f934390bf3)
(br 111
(pk 8 27 0x1c2cca6655546472f3b2e8b27ed2b82afa4a6f23caf0415f6f8e5276a998fddf384e7da0f378f55c6f40fe1b3ea0b3a8b7ded5ba4d03e4e951c630b50249065c46fbc4f5de8f026831be9d671779e9785e708d3fd3f2a858fb29956fb16552dcfcf41e490a87e5e9fdb7344e58fbc747b36e62be899b0155c7da5ad15f86aaa737b6817c17d379259f9c5883945bcb07c06fb4dbbe7a820b1be2f6744de71d)
(pk 9 34 0x45a6c98d51e9b8ab5d3f8820b7e5258c57eff34825e1889b1241ef95e399f506a8ae9447abf0e64a55a2923f8259d7a887a4e62f86c3ee315c9addb6310b62c2e4f57ce7556b9f4fb668d213db6b14affc437718fb8620a96d87c8918bcc5f0ddc68639131d148babe64aebb355464947d3589f57cae590ae6b8b866f1adf6cd664d8beeec36b98dd9122beccfb5b8e03d7ecc3e7db1c94def433870b9bc66bf79bd63c8f13574fe47bd55da0fbbc9227d325969553785ce7c8979b6f9d4c05d3f9f4af5a2f9ce7e18b6d9046e764eb2ca0e0cfbe4945c6df97e3ee315aaeeed1afec56bf261f88bf943e326213d7e7d8bb715cbfaf93db6531259e686ade12d69acbc66193be311f87cb212a699631b8e44d0bcc46cd22089add9b63f1681192539dc68ff314c4d7e662f86e86c757d4826f54dd95669ce58c4f8b824a69ae1acbe1d7e82c3f16ca93ccd370dd5c53bf0aea78fe5f0cfe219889bbe17ca637669ce0c61fa85f2b0fd50641bacafebe5bed21f8381bdf85cefb341ce76686afb0fd6ed27f33551fcc91eefa64fbe7f7)))
(br 111
(pk 6 17 0xbf2f0ab6d69eabd4e7d8f464a67daaa6e557a4dc107df9247df981e9489dcda3282abcfa194f06325c1e1b0dd045e62f3b7894fb550d9e9bfc48619cd)
(br 181
(pk 6 20 0x5694cb1df925e6db4dd4e22d73bbc4944a6247e7d865997e5e0fcc839c550e2cfb8279f1b8a6275e6f)
(pk 9 29 0x4307386aa1cc3991b0e2c27c555f4dce27dc3ea77ea32504fa19be2d32aa4a3f5189b3089d67a2f0fbe8f5f6134300fef11be8f255692451cb1aa8e632112038d5134f46c2686135ddbb213a9f08a38e81f27934c83fb4945e66a68e9c582d32191f83245e7a5474efc6912fb47e7dc36d928648b4f3ec69bc66ec805bf2646f762361b6bbb9b8a3b286c8644dbf2f8d26f05014137ede43651bb24892973ddd93ad990cc4ad43889321b9cee0cf34619bcee15538b8a7548fcd6d929163e0f5ad4ccc6a173d6a9bd0e25d954e335fbdcbecd6d9dcfbda3c47e16b6d4a9243a77439be2cce645fbc62c44bcad1935ccc6ce45f8bcd4d30cde1556c106f1bc4d4e6622ca722f22f685456c5bb23fbf2521ed8bf5305498fdea6504928f8d7bf0f89929985608396651f87db451d5aeec445fa998bcd136341541199b02fdf8fa6c23b6cbf8632a54dc7b04173ec95053262be109e7d267da9833e75e12b2b345e9b01c4366335893d9a2f4d82854ad43191bb5190d5a9b439ebeb6cad25e0888ccfb6d8559a2f414d9f4331355e37)))))))
(br 186
(pk 8 27 0x6bafc7e8386ee3da0f25c367d8be7a310ea65e732975a4a4046b2ca365356bdd26a343fb75cfc90c64afb2a1833b4f4e78c7c805a3887e565ee1d21e8e6c047e46e16411c327bdccd2e05eebdd04321e6b85ff718bbe1b3ecb7baa54937e14ccd655abaa3c96117fb47cfa4d99299662f3edee196d79f776315b8e4975fda937fe23536c2d1c83735b8689b2717e3bab55658d1a924bcb14b343ebf1b79f776311cb8ed51ab9931e24f52a1524bceaa6508c56cd9a3ac85554fb235995beebac219d3c0e06d651bdf1f659b75fad5fe7d422c9a3afde45ec93d568166d7436217d066268fbc63cb6d9b6709bec26d496497389287e4d46995d1cda815b61b90bcb29360726c35df26cc56e8d5ce47)
(br 94
(pk 8 25 0x175a120f13937eeb7cfaec77e4cc5bcf8cf5e1b79e8d5cd7408cb78bf2794dc943e8b6d41fbe66dae9962b9adcfb26c3777c88a8cfa7ac58ca995976d1179d5f91ca61f13bcb5fc33bebf46976dd13432595abdc5eb99f473e2c7b363c9237d89ecac28387dee093defc668b4dac9f44e8906eb91632955ea59bada7d1179c94043e2741cb5135be709f659254587d550de7de7a3436653379bf068e58c21cb2993de23762dfcb9e89aef99d5a13a1b34d025bc68f6e60d93448d9e4bcc37)
(br 194
(br 158
(pk 5 17 0x22526fcbf0910b39f6ae2bc30be366b15aad6eec64dffb5c3a59)
(br 134
(pk 8 23 0x863a6df71a89c196d1f5191645322b32846a8ca45ed0fdd089164e090c3e8ef901ddfff21c45e4436e924587cca3602e44850e4cfaf737bc5e43ccd334a0d333f36b27ba6cae4a674583d05842b91219134d9e7aeac9f5dff203a8de6d6219b4c431261322436109a157088d8b119e1b5bf7e43f2c893eadc266db719e199a0805f91d4333718f90e615bdf97e360dafd243192e6d932224899956f9126f5b965defb4244490c899c3c53411f6666718bb1c3776ca9b7d5c6af2fcc639c994e773387a05ac0793f336bcbdde26f332de06862c2244bf6307a65e4d71667ff2fc62353853caf3e4497e1179385120f001db85cbe9abc43e635846b25f0cd5c8546efa6c3fe7)
(br 110
(br 58
(pk 6 19 0x4279665aa0e58eb384f1e0d931075f6328d84e4c27b47db9e3efa61343e4276f9b5364424a1a326484397dbca5cad110d9cf27c58cbe7)
(pk 9 28 0x219cb2932ad8b1892aa9f67f8f8a787d33bd5618d5670d6273ee19471c63eee45a6db61cb7f994ee53da19d951636f3975fe589f66522c5e451e7bcd8c22f533cb1898b553ecb10903c724398d9cde77a2d3c650c9efb437b9f16674dbcfe474cb960fc4d69dfbcc3289e9b058c9ea9574fb420dc5916e7b5c2262184927e1351ce536330cf4db4af873d4bcde7d9d34f06c60ab08449eef6932a3c6a8269ab66cde3b3ee2619e26699c82b5f1667bf03e8b3787bc6182f36c6d4c8b9b072156530cc89c2ebadb39ccc7e1537c5c305f331e21a6c6aaf11ccc64ee0ea507517d3113b419dac3a679161f29a251ead19c6c63c625424461d0c59c985311d0c4df610c9c65951799875b43e7d8ce6354650d95d37925d317b698487cfe44921c3fccbe35909943e7d892468c368897e18ff8b4feaf24df9dc8b11991ae3f29c5a3cbfda7d8892439b7c7c0e591316497646d1156a256ff1853438b4dbc8e46ee2685f73c228713a9fcc39424321ccb6a1d374638922c118b1dd7579b4bdfe995cc855a895bea3f2c3923f35737990b6d0d464c39194fba31bb17bfea833cbe19f4626771bb7fc8e97))
(pk 7 22 0xcca63cc6d6c5f1ab4deaf5cd9c658f2ebed46ef8f5b4910ba5f8b3bbbfb617cd7229738c8b71a9bb274daf546f69579256ead5526f5c6c32afd9ddf3391c8b328464320dd4a7b8caf75cd6e1bd75924607cdab49284bf0d61a6ccadb0da472a9bc47f5b865369b9dd0889f67aa98868c86312f97e43659b202ab285c2af2dd3774d7b9ed1083ccbe7))))
(br 158
(pk 8 27 0xf50335636d4d941a81a6c7d69873e59bc89744396172cc444863f9264f790ee872b117e7d112ca42ad33ade3f1e910b8cacc6d71a6cce586e773e90bd351e8ccdba7a9e978442fbf194ada99210f8657e66312ec3706933366d24834e13d54e8c4cc3a54530b9d666aa4a5e11fc322f3885fdc861cbbb9272f32f8430dc192f1309faf06f747143448e7f507cfb9ad72f9eb4a80e26e1f2f9afea764e15d52a6208ce647036d7dafb05cb669a8ed71470c921b85f2249a8545ee32dd28e6c668928e644d7e29979dce5e6714bab817e4864ccbb5d572181dd8c3a83b8dee9b18bbe1ba092e4957adc4c857ffe59)
(br 92
(pk 7 26 0x7fa6c8b61189e9f5de22ce49b1b6b44d5bbf47347b746bcc45f9f9e458f8f5f4f3f3a07c8157a39cafd62818b13a0e7472226d62227d331f62d23a356ffd8fbc64597c66970a75792b9eb8c294610d1321)
(br 88
(pk 7 35 0x13a64b197671b307f347a977e5cd80e1914cfa5e4352a955c2f5d0d77defae4b833e980e13a71d2a08d5d377f6eed0eebcf8c4c686ce9d694d48ddf17defaeda3141ca6b78b001a035792437411321)
(br 202
(br 66
(br 160
(pk 0 0 0x0)
(br 104
(pk 6 19 0x11333840a150dcca611237a3e078caac61ba2f04844f1c5826ae970897e13094c8b89a28ed771a6f246132bdd3219178396ce277b3caa4c9715e6d5e427dd6885bc61f1)
(br 99
(pk 8 26 0x219164cd6984e2da17b688b0fad192b475fa93486f38762c959580d55fa33b88372f03df40597a233ac3e7155771982f0d5532f38bcffc95a093b90e644db63c696d862f35ccf17e583207d68963d246b559d68f172e8c8779f306434f4c5b2a8f3085ecc8b75925e7a54490ab4b345e8f0dd3261ba6c51eca8fceea74247ba68b745465dd2fb0310ff908ec96d9254716870163c8532aa9723cfa3a69bad8b33df8673ee2cbb7e993090f887df96f57)
(br 109
(pk 7 31 0x299cf0c98411bbb1cd0ea55d35fbc5e76b9f6ca899286291a2fd4bf6f115714c62f50eb1f9b138d9e6a86e22deaae653a754491bbcf8c5ae2fd168f576bbade4a3820fc8e116f267cc3683a6ee8ac0fba6919f61bc478f28546f990dde7557a84e4d5c39a58651a105347a6449bf574d99c2a6f77716433115c8bd494848b262b99de6051be309aeed09b93ea69b2f)
(br 95
(pk 6 19 0x9b4217baca1bc35f95f367d3b25d1526dbc6a0dc989d9a2f1a594655c34975f594fb571755fd53230bac84de491097f9348f8ce362b)
(pk 9 31 0x518742ac9718a8eca86ee7b395fbf2fcc55eaa0def55d6707e6427cd26d2f0c5e09e1ed36b34328b79c671f0a933ce48654981456fc411f8bd9d955d424cbe56686c97312054dde7110cbd5b486ce2f65592bf0feb90c676b7886c6f7b0d7e0b93ecab34ad2f7e827f374139cd231aa199f8d93160a9317e4f8f937e6420e87ca3b4869bd709c0a265d426dbf2205e26b25b5fa33c39b5cf799bc45e242bf652fcca5d8b4cb0a995a718641e990e92e6f0aafdfa29938b0e7c59782b9526cf94547c6522c9c9721a546bf3108be8c3707d9a13a9a65462f30b692ef321af1eaa7ae458e6c9411399484376bdd1683e3e8554cf39a2f26ee730bc53234937892e1bb36eb5c17f8b4b6dfb241942ee1ecf193850e4c6aa306619e85c97789bd9ad764bd4c236abd750592454c5f555c1a64333909dc54e2da1b6d924438b5379c73f20f3cfae38df90c733392724c9f3116a6bf4b8ca41424b9be8c2686bf43b24c26faa2662c4cbd5e9c115d078d44e7d3ac4cf97695464d615572ef8917952e8dc191f3c5bd5afb))))))
(br 104
(pk 2 1 0x538bc9)
(br 136
(pk 6 16 0x15d84fa73eac2e220aa654ea64b9eacc02ab867692c314eae3a4db84f72f132aeaada2b337e994e1115d800c6d6dfba1af8532625c62b8b)
(pk 9 32 0x33a7aaba2684ebfb48c56534e16d976145e7c2e7d6688abc9d32b6dd7ca8d44d4d9fa91a65b4327d9e45c7909fe53eca2ae7a8f7ea777d947df9b88156d3edeaafabaeccd1f7f6b78636f97541f06f57bb0d36cc9b110ca269788b22eb40744d0a75ae237dd15a3355b66d36affa689a08c2a3ef3ab917e6b715cdb199b7f62ff715d282188a242550ef2ae3ad5f7979cfaaa7dd699fa6172ca6737a8ef3e91c6144d9b15a7303822ae62459f7ccba95df5bf187b17070ded24371178df16ae26c6751c5391dd8ce9f990d285391c3afaf3a0e107f1de322eb56f4a9c656df80180ab36d1cf8b22c24f21e89a91b6c193334b082b1600fef231bb0d95bc4822a7b61ab928139f84461ab9983c0779aecdadc14db557a77e8b2f41eacf3e0e60cd4e19e76ab6fce152af36daaab9441515d9ab456b76dba4a28e2bcdadda0ef3bbf567b97800d2e26f69f60f2ed4a8ad548bf765408c7dc683a64ca43662bb84e31f7ccca1b139855556570560bce221388b79176f7499459adb130937c66521b883d55e7384246df70e754ab5348e45cd846dc9b12a0030769571df88b4d88994a70c55abdd71a5c9747))))
(pk 9 38 0x13604a6efc4e651bb2990c66861b58ca643f963da1d358ed7395735b61962e6cbf2f1f6f38a8a67dc8c4b846ae15b762ceb551786445134e9fbb6ca63762b79e643ecca75addb6b113273e1fde76d29dd15a4632848d13764cfbb093618467932af74322bb2c590cdd92301fdc9b89a7b95dcf159e5a9aa8be089b99186fe0e1e62d367e1744073d570faa844f4530ff93ad6e2f48db62f86dacf0b456664f5541c8b82764006b105250c20726c3964af70cc3f8678fc9575163dd5d16436583e45343665fed41ce7b3839f5a33e1f3f0aeab8a3a062649e09bf41e9800c5f79f5bbbb0d8750e2da3a9548ca66714744d79f0badd9adb3299bd4740dacf0cb5a91a2c5f6dbd475b87ce6eec45b4b6c3e28eaf04577a33f385f5489a37e41f76422c755a2b93926c6b59ef51de7fc80e76554cd0348eeecca22322242319a51585fb5ab7c86c4494f4ca758ad6e66ba34c31bb333ad6eba2b822f9b41df4d1cd233289f68f571762f68bd6e4b0de7113ef990cc3df1161939eaa991bb17ecab6d54e71afb86caa328b3adf4442e5bcd173636d32a6ca02dc52867f3b992eae07df472ddfc922c3e190d))))))))))))
(br 118
(br 117
(pk 8 26 0x3250dae8d249b6e691c3691a1d047f92f10975343646f9641e1d23c3595b8ab0d9374d25f20a58cae399807f5be7a228739c2e35290a3a6492b7862fc514a0a9848eb9ed519bd1eb578adc36cc449729a1156b2eed746edb57973519448925c27a13d5343a2ca9b1fd32db31e29cef3eaf01d76e419dd4506df69939d4f0c9e5306dd979f3f68d5b90abc97796b98b35cb937c334487a46f1b98e3e527f1b8291c73072dcfe44f4b8be1b9c629d90fcb9d51a9cfb48a1f8e212625239ceb9a3d05e28b4505c37d9b4fb03abc5222f38fd8f6e0fd86cdea2c4436399d979e0e3f595455cadf6abd1e2788e53433cb7d9e593e3329a3640fe0dbcb825bb9de239d9d7a25c89bd093745baf60d)
(br 105
(pk 9 32 0x271bd1b25d92fec2e9fc81846317960debabd1a3312e810d8ac3daeef1ca01a7f3ddf9562e758c4edb63bb3b2837f54995fbce0118b38f5bc1897b0ddf94ebc0db38f77e012fe34d16b92fc62fc8766779271972ce2c891e5cf1dcc432f9d6d2ab4699fc897b70ec361bb4b5c02b755da8a62b5c82364addddee3cae6e68f78a1a4d4688bcb6ba8c155cc8924bd21b25b493563cb3a06da8aaa777ed6a1b9ed6ea58e22bc924d6c70d8d72830da9b69d9e821e5cf17d468168e1d79f18ee78d94cecd1ccc9273a3ca1d41b6857b1914c51a1b186f0c0b9ce1582b92c6ab3d7e0bc7b8d9d35b694de2f65c9eea8442eaab90edcfaf3bc927b6a455521903abb4daf653b73483d056e7b419edcc5bae78e2c35c6c02674d77336d59ea0cd78df2046966bbd9e46e5ce3c456aa5f63d9071d56b90d)
(br 111
(pk 8 28 0x2e6b253b957c077e878bec7e770c3bdb2e4892c5979c44f4a75441b9abd46b70aeab6cb98dbceaf80e221187e225f2e4b93b8f33a3f649e88acbf4a6b3008be7151a06af0ab6cd1e192d8e337d859faf386c96aae346ae66d7db9c5cb623cedfd79dfd87f15c6b719c8e3322b2532281cf31e2f9cfea17efc8b161145550abc87df9674071eaaa53d5cb334fda3ed9d455c93c077a3da3229148bc89e7e0b8b0dff137868fb5f6668b048740f836e33378dff39e4af81c013f37c7bd9b479ccd64376c4fc666227b44eb0a89f0ff25d3789bd46b55bb8cce1d17c77ee11298227ded48c97e5903f99d034139d168a6db919)
(pk 9 32 0x19c3c586d4667114348c662eafaabd4373ecb5c708ac81674dbf18ae6326f57adcd7865b910d99d2351ed19a9218651772110d2347de3b68162e4387697a8ccde455eb9bd36b1c1c88a0ded6a6f48c1931bf57ae6b7039b5ce0d965463127b1d5f01f240119eb9ce195fa596ebf4364cc90e5ce38e74b97fb4bf7a7ae4a8cb7c89c6070062e284f155eee671dcaac3a612f77fb4a5328208c75c55a88df3bbbbf6b97fea4f0dcde19f8f21e7c2670b94cf3e7f6867cc54679cf3b6e67f6198a36db18c6e46682b9526b86773dbc6b23bb5fbd9497cbf2e7e56a3a4b052f6bf43a468397331f245871617c3c2c43f7ed1e675cc731a79d7438be015c9bd6b0611b0c4bb99128141adf0f38cfb42a53b99738fd779f8731cc7b9a79bc92b21b8bea35ae4843da67e4960f29b706fb84951ec87ddb49179279f611a548908c51645fb7338e7b964bdc06b39dcfbaf2dcc459991ce7da594d12f1c7e1b3b))))
(br 134
(br 106
(br 125
(pk 4 12 0x1f51653259d335ba25c3a46af8ad1e5921)
(br 111
(pk 7 21 0x669f6a73d0d875f62fb306d64de433ebccb24b9bdde1e669ca018eb5e169de7e3cbec512c4723f0f0b49f1602d0dd63d46698f3752cbbcef4f0eb38b27d8fd00d23654e706bdd1613e1b863ebbcfd66ce99cf4de5927f18ce3712e4deeed8ccf3168657b45912dd6be1fa05233893d47e7)
(br 92
(pk 7 21 0x201f91632f9630d6dfc823e68df06deb7fbce333395898f76c67e5c1bc7da7fb9db1ba337762fa06fe16c44619b6be478f66dd34fac733e91825072fde9b7ce3e9331e8cfb0788a4d17d6ea601fddd5c1)
(br 112
(pk 8 24 0x431a9309a984fbb2507edb265679bd40d9a5bede2269a9b6c563f0fa0e535ae0d3d89bfc67312070d5615bdeff684b530624e01d783e1a7c6a6d73d9283e7f36bc8fde275bbcde227a0f579282c96fb14cf279f30c6ddfdbfcfb1d3789f1e18bd74dae0354d2b14c570e79b6c56d8a3d0ed7f71ae96163f14dac1f6d222e206872b136db8c9496360793c169b84fca3de25d90e459a6f4382791e61b57f967417763d35879b7fb3dcd4e3798194669a503fc59a2ffc99dbc7392e73c8bfc0e8784df76e32a1e69afff4d2533cd9c7dba8e13f7e6dc16c43e3919f0c713391e02ef1f83db151b494565cde3ba5d0e07b6cf488537e92f911168f43bcb8bdd)
(pk 9 27 0x177d93dfa77bd48c1a3f47a6e15a46268f28554dfecd19d2ebedec7d267a0059e1c675d3d0bbfe3c7d8f29c1ffbcbbfded1f55f5f05c37dc5283e79d9dfefec623e8bbbca609f7378ce438f6eed79cd643be9be8c7fdd2592bdc7b9e89ed7d896566f35081f93c8bbed2357c918f94d466f43b2561bc4f27d9e59c120d2edfe6f0f05d27c168f49a81da6df3f2ce8fa12f3975e9bd6a29a9e5d531f68c97074cf4abc41ecc0fd1c119c3e53221f83f74966677fb800ddd83eaf438f40c7243af90dc4f741133cf134311bafb09fe9e54efc331f199edb6bf0693f689a952590c5cfd0f02e1227c560d5fb49d66983d4ab6cbfba82264b257d9b56ea76c4d687257893d041fe65b889a6e5d0ec7410792d182e333d25899c768450e37efd044157d0f7f0c1ba7a8c236e6df77883d4cf286b736be9ed0e23de2992abe1b15bc59a9bb6834535edb657e197e4504bf0fafab)))))
(br 112
(pk 9 27 0x218ea1d2f80203cad71d5be698cfe30cf6bfb8317533e107e6ea6bf97ec272cb7d7137519e89005e7dfbfb2fe3417c3ecbfb6e34fe37633cd66740a0fca64f55e8d5fff84de6970759d05467501c563541896195de34a0b95e147f2871b48ce7bbcecf13e4c19e4d158df767971a77700efc3fe5e24faf17caf5348d030aa7f41ff1d93103a5317ee89d1b46d0827c6e183633dd2ef1eb82f93fefcb8e5cb11b0bffe0a3b1f9eaf19f3f6f310db9d4ef8d08caf2fdd4d73af9095a7cba656ec2267adde635ab15eea72e4cde8f25d033f671c390e4b97c440ab70d0f7172ecea31d77fa343e2580605559af7e91895955e48d4c8546795fbfc0408c98ce1a720b9b50fcb86221d4dfe2e7f8f9b173b341f223985499e5282f0ce5ca74189a08e22fe4d77536d9f3fc744a86876c6ddde6f11789e87e26826f77a7b2853f2eca2272e9e7707cc8de171f88adc320f7d82c6cbe41e5318b329cca7736c1d3272e5f1e53de9f672fae41ff2dd9cfe19e31054cd9af465da3a9f8f44e8f7bb13422dc4d4c94733306cfd8cfcfe86eeceaffe37b)
(br 182
(pk 4 12 0x7a427d99c1e4b1de1cfa016681456c7)
(br 88
(pk 7 31 0xcdf376bc440a19328e58ed706ff96393646fc3675947b1e2fa7f09f9f7766f5d11dae3438029772ecd07bd82774c443dd32a597e194a0debe1f7e4679fb1ca4e80ecd6741e5ddba643df91892c1e4ba640ad70f89b303ef94dce70f9f6f63da5c0a79e5dae87da995a92fdc1eb2bdadc96198253)
(br 85
(pk 4 8 0xe33e97eb3239641b75043e2cae97dee99)
(br 113
(pk 3 5 0x3e9c3b4cd9ad7)
(br 125
(pk 2 1 0x3321)
(br 74
(pk 6 26 0x3286558c7343b2b0d6e32b9d3f96f540706f6d5f1f9cb8faeed3b22aed0ccdc862a0f7b16f0d23a4682a66dcd7192bfb)
(br 116
(pk 6 17 0x5940340eebdcd346817cbed410c994a60ca51fd800d1be7b32be7f194145d59639d4be4315)
(br 146
(pk 6 26 0x47ab674afaa313aa79dc3227b5fd8f7ee5d8fcce420f379b7bd749b8659d79e3f55f94125788330c59cd)
(br 92
(pk 7 30 0x67599eb48987de757addecd62271198c87d059128149d578463337dddbcd56aff90cf91e6f9bc6eab3c7d6b09fcdf42afaade686eed8ffee5310dd5b8895e5f2eaac4706e539b87d0ef667dafec0ae3)
(pk 9 30 0x68543da15b8999cfa53110c92bdc720de85ecebce87d980c9f63f57c6acc4cd6db0fbdbdc369188b4aec42e23587b1537a17b9ce8748da43e270c0a06d787b428774afcd0625970fa6fa1093d0fa18e4d65973a642e30dd0212f506c6c605d794c73a18f8435f74331bb6dc6530ea0d7436e9abc3e773913cfb711ab96fb47f9f93c8e5a54e7747a5c32f9e0b5d6f0ccfb37f90e8f39be136e07fc8fc23a6e0ff19e5dc662d14ee9bcf73280e9f567862449b93e1def6885f4ca12a1d03212b121fdc3e43fbc63458b791b041939369bb01d060d7b36dd1ec87f21d0f82c07b73d43936a15bbc8fb860b399bcceb525411ecca21792999c94620b1b87dacf1367239567df33c878f37b1bb33a0c070ecfe431620c44eb1fd4a8be26f6cc87f23d8dc3e351ec5fa65b83ffb044849e7c0bd42a039fc24f9bd0487f309e3f8cf624a6d1f7b03fe63925711b17bba118af8cb680ea73793c3eba8fcd18f0c6cb705063b4127d0fae99d0c2c66b79da1f29bec1e008dad504948fcdaf75))))))))))))
(br 106
(br 111
(br 137
(pk 7 17 0xf343f9ee09ab913de5ea06a6db14deacba9c979d13fbd1d1759c0310d2c8c3a9464f86d99655e4f34c3a6ffd1e868f37a0f19fe834f659151f2bdceb06abcdfc6591ed6ebaff0d97455993fa07b68064391ed19c77077c879f436b98236869bdde33d9d5d13e7eabc6259298ac51e8c41e05fe817e5a0181f230099c07cfe8199d23ff3f52eb9056291)
(pk 9 27 0x5dda278db627ef15a81237bcbc4acf31fe9ac774d9c13dce4bcebd1b565fc9e5d49f1e179d7f4b940c954e86397901de2b77e8e8756728add4ec70b5e6fd0f11fb47ed891ffab70db30b24a9ef30fed724675cd188ff2c73d8249e91945463f45f38cc67745e3ac0eea9c2390c3d0752aaf458bff459c96d8cdec19c3458bc6f9ec0d29e67eddb51edb62ab92e8bece2194ddb4099d5e2b3d1e511fde708e99028c4a6e32c9ee29e60f57892a88c5f79d726631917f434252ca2b9ca698991914eac96d1be67079f9237fae90f8d02839ee6c9119854f5e2f3bdcd36396327a3d72f28af300ece2f25d7c6d048bb7ebcf2c459e9371c668936bb9e78138dce1538f90e866b10e945b13882c8b020133ba9b53cab5dc91d47e1e03e09141f75e81e0db9cf489c6ab27a582d079759cf67ac8f6658dee326ec13bd2c9e09f31ce77e68bde6394d93d110a99da807c9d6c515e717ee8c7756d867b1be33820d8a9b5ce4b11b77d))
(br 93
(br 112
(pk 9 25 0x6d57863e487919f606b8c310f8a796f09f8f3d0ac8398ff617abfc48a4468d58275e4b71856a5b64386897dcaf58d9c93a3dd59d473fa3d96f82fcf55b48af25b9e1c1a4dd4923e366b6f3a33bfb80613e354c88815b4f63c20c5ee23e7a2b34a5564a26e36de497f0c738e7db41d143efd559f6d20b15a094a1bfd9af7171cf92a33ec94e7d58785b6578b993ae5bcf84ea650c4186c93ec2e0a27e6b8c15317fbfbeec7795c0de63cbe4ee3a511103a9f9279f8a4ca3cacf6493cf9e2ef92799e64d18eed88e5a50d1e0b914b99223d319d467a0d47888f847f45d4b80873f909074f43c47f93d7e804fb0b334bace86997ea2f88f669813aa2329c89a43cf283b38d6f2ee09b5868cf465194cc9ec3f99749416d2cd55dc8a543c233ef2daee0e8b83b0458e6e7b1d5282e720bbec1d51027fb1f70c169133a9e99b7)
(pk 9 29 0x1a5077fbc8ad9d6e777964dd26e3ecea1c713ae38eb566d9ddce13e37d248b71777bc9d5370ae3cafb1274971da314b79fa0fcd03c3d62a0f675f4decd7a2d49eafe482aceb23cc784927c78bb24deef2bcba62ce0c61e8cffb7da5d189a84f2ad9cee2db91f41faf5b89c51faf6bacd05a3d2341d046f89eb941cab7d3b97734ba3ef398e3635bb2564317a64d2a1be59e0f3ed98b3efa7b07e3d56270c6d8b44cd7e32f3fd46ef3b29b9ec5eceae4363451c59c881fe22c6823507a29f6c90441b814d50ecc350f34c9fd9c1ac3fb5cb4f28ac123917964f6ec95fd764a1bcf9745ef3eda27c789ee7f0287d054a8e4825eafb364923c30179724a84fa26ac67acf295fed6a797c77e77643bf3cdba29c4872f3ec62c90799d4aae7dc39df57e528a2f79d0d6e5fdd99))
(br 125
(pk 8 24 0x4a674337afdff7e7febb8cf652441bb9075dc8bd358e66ac9168c8b6e21bc46fb1fd729b91665fda8ceb70fdee150d5ae0bd207edb5b1c7267e4bf8fba08e9f383af2b51fa3d2d2357dee0f79ba594d9145f2c353974bd56bf3bc525ef3aac2a4a2f93cb2ff9b93fe90582b5e059aa2853372547b8cb28acd4b21c7e6b1a9ce4a82b527bca2abfa6db3cebe2e8d8d4a683ee4f3afdfeb779b6c8be94e3f2b)
(br 105
(br 115
(br 48
(pk 8 29 0x1f4ee7da0481e949be5de877777a1cd63ef92c45d8b41bfd2896fa4ab3906c4706e474df1c7dc572e7a3ef98810df90bdde3c666a06fca7f3cf9b97670f63c6dc3fbf459493a8fa72f34deddcbff6791ddf628efec23945cbc59bc667ebec887db3924ee0179cde871ab9725cd337af21f246615c8e4ffddb2503167fb0ac989740e1903e3bf3ca29e4167e143f3d3fa2d8e7db6c91dcbb8cfd92eb2819dd1e5b9)
(pk 9 24 0x1e46771bfcb22b66c5799ce33bbdf61f58ea6a192f6e34ccc7d8365ff2f372ec933a1d67169e5bcfd259e45ad27779e3c8740d141f7fcfe45ff6449befcf28b3da3cfac7073e51247dc9bc8b6fe7c3edfbe4d74b2dffcb2c937ae4270e860b58e7a6f15a1a3ca872f1bdff7e3fdce0d8a8ae28876e31237031f469dbf9c7d883b3176b9c6a6854d77bc50fb6ef319e2cfb5255df96e8b31291c63030c6bd309a008c47806ee59d95b89769359d6ef57a3ce7d9ac933ae74d195cd8a350f63ceeb19071bb6d0c7d07f1e8e7bf0d85a667f76eb91eed913cd0e797d8f59bcf8fb3119ebc8b727fed86c624dcbe5cf39a23d65bcd28bb70c49feac2a521b5cb6cffcd37e38f4ccfa490b5721b17bce44f7332ca2d92e5cde673c8d88dfe3f8538e8af335b24b716965cb9e99c660241e234feb2392487fe725c3a7b49ab7228e4f5dc9fe2c59339254837c671988c4f99e7d6e35d3e445c39eb1cb267fec2cf9b92dccede69a28b3912ac593ed16356913fe4de391106f8efccf))
(br 112
(pk 8 26 0x33b38d8c55e7ac9717fc9b7fd9b6739a9e4cee79cbbce7f1acf2ce7e19dffb6a207b97796f648f4fec6ee5faa31e8974fedb00a01f928c79e7487a670fb1d81058ffc8b86752403af7f655cfe3bc57e8a384779f5f944201f9ef3f262b1900c4dfadb6b9fa9481bbe18a4bc07a571cfe649445c3f2fc7cead201fc5639e1b8d931419c6f25e679ba9e7f4a3d47ee1d48feefff87037b6ff13e314fe83afd561f0a8be73c73d794b4912e73422e90befb37a19b62d0d8fb267ea29143878a2f95b10f9dde45c33ca3558886c7e2cf0f35b7)
(pk 9 30 0xec9db7d2f352e5ce71be790b3cc362d09f3eda87dd20b18ad66e0b83f6c9b9c8d33ba89ffae3eecb8010f871dcff177a1e8b8be58db60beb8e44d0e3e3d0c4741b9eb1c37a59c7d5a899041e77b772e7a7fb9cd4753d3b99c81d3e22979a0423a6e07becceb517e8cde1a85d46f117cded2d71ceceb2059ea5c2c50251518bb97414dc5eef00964973785af18f1e5f41f9a1eacf99c7dd2fd189bed724f1324ce83f8cf132c9cf37a3cee7e250884dc2ebdf454cc66b28389bfb2bcacde403b57fb8caf07e6b5dee72e3686558886e7d1647391af7bb34156f8a789f5f60f9e7c6c35af1307e01a3c691f1ec541f8a39f8cfb25437fbd03cd35e3971925d41b9633bebcde3f7ba1f9fc93f9fdabd6436221133db11c8f3f144c45f662790795e441f3e979bc358ab571bfb648b1e93b9570dee31fd05907a6e26151c8ada6afc8be3df1719e71b0ebfb45379d4667b7caff7186c88af7d1186c9326d43ac45de0f13457f6c94f8496b2039eefb0e159ce1511437f68afb1b9663dd95703bf)))
(br 183
(pk 5 18 0x37bbc5ea374d9252c78ad2afbf5e6b55ba3cccfa5b93)
(br 87
(br 115
(pk 7 23 0x458bbbc535631a9652c15a348d0706cbec572ecea8d0e9b29b824a423b5d072b117f8d72bb95b8fbf70874b5c92f161a0d45ca44483b4d72f635d2d0f9215b8ca6834a5ae33d7d0e39c5c47f7fc3218fd1143c3d35de806c7f1a85a11c96cc3df91ee1d9286676d9e61ae321989ee366544b7a79738ad234dd9253146722ac6877e3d9a8f47b8fb912d9b5e24912f)
(pk 9 30 0xf5acbf7387d7393478884d9a7e13eb22fdae598a565fe9a13dac54770d13f8d65ec98b78a8d6ab73d8151ee33efb9140d7c7e6f22b3cf988883a236e39c6e28554e36c5c1e31338bebf113b3c162b71856bcdb71e48d7f2a747835e25f162297be9645bb49cf8a875fb244fa0edb1a5ae2b05a469ba9c2b162ff2b551bce8f02b8cfbef0471c56d9a8f6ef7bbecf74fe0d1aa6ea33dadcfb578e3279a94d7af8623ee9566521e8abea3cced231963048b2a69d5a68be1b29ba09a4fa828f6db3a7a188b8fc98fb935e06ee70b05f8c599fc95fe05477788d94dcb24b5eff5233eb96ab70d1486d6e351eadc161ec55173a1c2a2c6739319e8c531e35e7f1a9eb6dc68ff103ba44cf50e754dc4fa51ea1c362c7a774fe750583598ce698a21a4afd519eabc6a52738fcdb7d3333638f22e48cec9ff0bed24cc94b97a588a3335932c6fdbf4122bec1cef385499f628e58c73ebe4113f16feac4b97823ae1557da6a9d6aafd21e10fb15abeef17ad451da55e73dffca08c6a0d9f516313d9f6e30462f1afb9145dfe33f98beb729860da7fb9))
(pk 9 32 0x1b55652676d929dd9ce52db1b2e68c6f7b07a018e37b9fc56a54acea1fe4a183d72f14793c872677fa8efd01f0edcb0fcc66bb68b9f28e84dac263f7b3783f279513c7ec3935c9bc4fb245e0704c5edc776d5392bc572b70b0988127deca9ff8fe137b5584705ee74a78df9a9e73f836f313675e27582fa4676f3596e160f3681df7160ac6d6e6b17a8d8e1f8bde59b967b71b1c6fa46b739f685d9287298a07ae4798b0b9bdad92b543992699784549d03c58bc723a5fc30742c87a321db86e228982a7f2971abef645c722e3e0bce3cf0e262f7990c86fb17bccce6b27ae424098f5a82b17c355afcf2d9c2f1706c2c1bf3e409a61d05dc85f17c82fdb92a55041efa433d8ce9f9a6bf01d024f5ca8d926d8f5a83df47d648b89ec7f64ad573de63afdde091a83e1c5e3e8bfcc17798582f434115a3c6c94a686ecea5599d3639dd0e81a950abf4368ad75f81d8b3682bcafd236b84736dc900c7842e45c50465679e1b6b06cbd3f97c243f3ef6b52e4357b33a6e1ba8c5e27049fdfda510cf7b5468227c651bcb32289b35acf3b2f2c11847378bdae1543c979d5f31)))))))
(br 98
(br 146
(br 117
(pk 8 22 0xbf1f0d4a8ff5d1aaf0dd734e42260cc15d0d6326baac1241f9025ac374eb3e0c8e8990f6c59fa6a439d6fd6c572d3148f3a883e69dbc2943873a676628ea32023870dca4151b8e4537a085c6f7551aade88b6f47b3ab3e758322d0661cf46abbe20b8a62657a9d26b47906d70d9eb070dc4ca769054d149a98e0929e35aeb9aa33ad68378835a689a0e42aadb539f9e6de4fe42b992a086c6f8b068981d3c57ba9eb5c9e0bed67a532c95f5506d73ca4d0e6f43a44a0c145dc786a9e45cfe45b8e93ca49ce454593d4e26afb4bacd7f3e6fbf)
(br 105
(pk 4 11 0x8aeea363a0e820f299fcd61759)
(br 171
(pk 6 22 0x1de2c583e2e0fe694bc409478bed5fa286e37ceb77a78a6b247c3069e25e20cc684452790c5a883f5f03e8c94deaac7)
(pk 9 30 0x7779a99afe5ea3b824a68fbf07e0e425358fb5fe0f21cb2f38629a79ce4a1547cf3fee5379a3c655f279305313da1b80ea7438f257faadc8538fcd3fc8436f37e9293c2e0cc3820b816bf5792bfde68242c7192897843d7abe35bf415be750b86eff2563ae6283a9ae293c951e7ffb83e5e17c6f7e170dae4fc5313552786d158ef55210aacd77ef77992bd42a1b2947f897e1f9910d181b1898941d047e43e4a6885ce13c58e08fc7c946a5cbac50f212a7b43f690c930e6820f0c9054d066e5e21f2093ce78aa313f73fcaf5f086c767b3aef4f8aa720a99ee1f4a29ed1ac990731c7f087c94bc572156d4c94cf78a262748a82070a23e8d7b8efe4075182c7e2e71832a6da83afc94ff264fe7e45f743064ffdad71705db5733103f15d61c091dc9e3f257b85e84830e41c5e7f14c9c784d1443d5fb9fe2e22c38d83f1a55d3973b92344c12b9674eb779446fbc92a9c2e9e1065e1751fb8e8f7838f09e839dd4eb98fed115d5086a8733ddc581d218b6d20c7868da83ee9906a2afd5e3aa157d55e6c76f))))
(br 166
(br 117
(br 94
(pk 7 23 0x3cb8b05ebb46cfc2624a61fc5aa928b1b6a9a870f8be56867e915f865f7eb6965e70edb9b4da371e1f6db6ef950ec952df2aff6b8284f88b824b6e338a6f02c0572d7f51d95436e59c20b31259298be27d5495b5a69163ea5437af07efb3ff6a1d044f9300a47a0d6382264be6334531374afa2bb22187e2d166426e7)
(pk 9 29 0xc73abfd98cc643a70ba6350ba2c82ff4dc6a170b0d9e5a99286fed9074d11506e992abc3627e7f874c91618c4ed04fc1108dbce863527fda5941dce0e77e3e3cf3f9d55a7a82ab3cd6873ec95374339c3e354cafea955146e453ec2e1b2a74113e1bb690a2c82e7263ec35dcb9d8e16a7f2794e7da7f27c688bfeaf8237761b22f8fc1687539bd075b86f9d08e1913e1c82478632731be75a9c3a59ab37df8ff862e39e09546261870ba8dd15051eeec6a41ff1c30e9fcf2d5aa613e731893adf914e11732af58b09fc7f666db6bfc84a78653218caa8164fd7828ad14d2c86c6f2f694c3ef38bea5515950539ceca647968211cc485a7393c14cd377fb25595250fc5ba645df86f5c57c541ce7ba1a9eb9d5f0df05d520f8fffe26c61e1559b5f65bf56790e1c37e7f1ce3537df887166eba1f2503fb4de8a3555873f58b3d4b2da4f86c37c5821eb0db5fe11d74b21f1ec173abe9fc5c7d8e6bf1eb83a686a45f55513fabf73ff3ac056f0fedd5679b61c4236379e7ff0dd730574abbf2ff1fd995a26aa4a825bb30fb68c81f6f5da5941b985c8beeccd14364b0d3774d74ec995bfd722c57c7efd0485e75d99b63))
(br 111
(pk 9 27 0xfb79f3a58cf4abb4f2e1a9c70b7875ed538aa64c4a6e53054eb74137da07f164ea7d385542a6549ad8d98757d0b1c69feeaa9bf3433095d0aa19d4fb1e04915d5b4b63552686538a8c858cfc1be38b334327a9b86d0ca68b05d783ceb78d6ae93c7ee314e7f0460464c435d927fd4eb9378fa365cbd02c5dfeb302ebc5b1c5738ce3c7d59066eaad0b0b4fb1f9146d0c32271645330c8ebcf04773ab6906cc59e0ea0fefe13d06e86ef7f8e166db8e6f27f3ec78eb4e6d8b22db5ce0cf7d331fdd1f43ec7edf3904e13a619aa1b155c39518cde41a0fe17c36ffba5922f686337ff09b7ceb98762955de6f5d2c60f674771bb34cd0d4cdf0c618c2cce9ee778b3a9f8e762574093bb8291c9fedc36ab1b67f66531cc41b71b8cf4d31c643f86410c67f053f853f8e795067bf5ea66ab0dbfd04ea7e055d8afa7f85458dd69c458b255d7f83273af18e679eabc3a79d07faf87ee7f6f2f)
(br 115
(pk 8 26 0x7d028cc6a2f0bf18dcb91cf7f543b6c09016e76694d4dd3ff1a471f7ee372ffc7c05fa6fd7d5305f27aac2a0bf73304b6cdf14d891efc63208d1a5daddf45ffbd529a553f38ee85481ff3ece38ab99ddd59bd5edb438dcb7066bc097dbfde66f1f7155548327d3ede66f1bc25b608ce157832638dcdea6d7af97e7d812e35cbe989456937bd071b631b9630294d640cba6592971bffdd5f2e975f55f166ac19bf57a4739ff4f7b9b6c3f5d3d425f6708311947a9a29302fee43dfb6dae8a5f8fc58b3e122dcb7173de35e79c3c6767aadf5b6555d385736d93798a40a9fd64e31f38c6517070bcfff52fcfb2e6d77faffbb06f5f0d8fbb7f707d497eafac67097ee994bccdea63127db9c739f652af8c5ae274f73debe1705a1d5598fbaf6dc3)
(pk 8 27 0xf78a3de2cc9631a8c86e46b3bf046526f7f85c8253ac641cc89f87250bc7c6255df9077aa63f136ba1852a62e2c714e34ddfe4a8682d7db2089f33435f898c4147a6e594c7e4ae70eec9f0b8755aca90e4ca6afc143e7a8994dce0b8d84e96ea41d60da6085c328a150f847209fbd43fb73b227b9e7f016b1ed92fbc58a57e1f79cdeb76d86e275f114ab26f3df8be1b293d5b85d64107dca77e86e31371f8a9fc65b6b9bcd6e057f94d515e318a9fc0a4345674f5555f0631fcd2602a99542c8acd41569a6ab48eaf1b83ffe2ac509c369aceb5c161b92978a663d5b37d0ea3137a64b1bbb5799898cd8d8f19b1270914cc3a70b4de3bf299485ee8ecba618c50fbfcf523899bcf766af2b62ca43673ae6f31d6dc95b6bafb))))
(pk 8 27 0x7aca5151a071c160d0e824623d13cda7be79b5f68151e387416651786d0912778d01ca28129414351bdc678741692334fc5e523104864fa860baf0fc32d21517b6bdca46b87730ea0979c8de33d42d2178f1483243b51e6616a991a1b17865731f1f4cc1be3a35aeb99247e7d876e8ca7be203f15e995e7c58ba63bdda3363acf86e75a7f0b54eca1fa1197c5552e25e644ba345e52da8a7a3d25d988aca2d3e884a74b87c11fd2fdd85a7d6bff9f61b223d2996484fb1ebe87822cd73178ea8b5ce2b4a3cb99e93d94da7a1534d3f8bca41aa329ae90e39161e173572df61b6f)))
(br 116
(pk 0 0 0x0)
(br 94
(br 160
(pk 2 1 0xfaad)
(br 109
(pk 8 34 0x1f328654eff638b98fb630065ceacce64abf1f1a193843a6b7793db133bace7c8f2f74cf3ed197c449226f078fa3606fc9962cda1b531e7e3555b43ef4c91b89bb2da9b5d405bdd1505326df2ca6ab722ac6e48b98bcfb72fd83d167543c30ebf2493aa0d465f0ce8b179f4b9ac62c7b42ec7b93b25c8467fb6e6a9522cfa8f74cde2f85d8f047d339d9c936ba834373ce9e565ba3cfb49992023af99921f4b)
(br 180
(pk 8 30 0x1733c82ecb74de270c32d73ade5922b5cc2eef258721ccb6f8caa693a2eb2868ca160cd391402fd409441a16ed2292d18bbe4331e797719433c540928fa781fda77412517a1899bc36b5519650fefcb9f444da72e0ca553a3d1adad777b291f9247f97b8e5d96e8f4d68f22f8865e764a4e83e9e8767113ad58ce1e2df0cf2e397379c54714324b7fa9dde0b413f6ca0f3ea3c441b328b)
(br 146
(br 117
(pk 8 23 0xbaafa6e5ad195f173891618d8d38d2357495a682d0664f56bbf43fa574942e7b16ac4f128b93f8db2b161b82fbfb8ab22d4fee18d86ca3437267a8eca4663cdd1ef24f2e8b8d8c0fe0ac1264de2dae51cd2458da64bb0587e9c4a8a990dce2d74b13294a78d47b1c644cb5e288adef1694793c6caf1745864ba96a751219153f688a578ea2e0828df5421e285d1a196d25af0d)
(pk 9 27 0x7419e06e7fed75cabc45b3dd28aaa1c3277012670e89c5868fff25d7af18a2e54e9d8eaf9ee5d46b3aa8bb1eee51691668c325ce1d5f2e55e877f6d779e514555533dcba468bb49071df2512e61a87137f354671b25ca3e8c09191f14e9d8fb40f9e7695f16195be73bcfa3cdb1a3f23f258ecea713ab1ee201b3a5bcf55c585d0d7243f528833148b8f19c35555f22a9a9d8e59820f8ce770563e0fc6ae8fd07e4baf4f283c7abe2cf7872e86aaabe8a594a0fcbde2871252b259577c59e9bc51cf2ce41f528a8c6d8bb9ba20c5c79cf135557d8e5345538d88b1f973f71bedf554b15bd55f414784b3f2657c39b434db8e22fdc6d3c8b12d750ed8a5433cfaa461e62c5ea718cd686151fd21fac97346c512dcaa8969e27b7896a6251b22fc55f9928cb233ddb5))
(pk 9 36 0xa207c8fa7e4a4de7649450282d35d30e87c8625c9ba45f13242cc98b6509d1b8c1e2c6ba4a791381dcc73898d84c24137dc706c7dae99b7369a9b9f2a797353024743bcdc2cc77bc8cb98460e97c73e9bd7aacaf651c30fc82ff74dd0e0e451f51ed0654aa30497691c5a29760abe642670dadc98e1a3fc1d28bb1c583aca8364912ab248cf468ca9e5dc738c2d6b727dbd11626718982757317965e733a66e85f4a05f2af21be976aabe6d326ea9cde1945b28ce87ebdb44e2846932254e6df399fc9f9b436e5fb2ad2cafbb229ad42e61c56d79f49d5be0b2d71d1e77278ca9625906ef19f6f5eeb9864d3160f797512c2f9d8c6f24043bb1c377486f38bca6a5555232e7c62ff92534d650ead48d0d1163437327b9df6aff17e49743c024bd7)))))
(br 160
(pk 0 0 0x0)
(br 158
(pk 3 2 0x662dca1)
(br 180
(pk 4 10 0xea82a7359bdd305a8d750c1987)
(br 60
(pk 0 0 0x0)
(br 92
(pk 4 5 0x2f92bcbbc5145ced424b)
(br 152
(pk 0 0 0x0)
(br 99
(pk 3 5 0x2e57378a1d328f)
(br 113
(pk 5 17 0x2660a649eff29bc4677acd47834a31a26058b07eaa4721)
(br 50
(pk 3 6 0x3b1a2a094c337299)
(pk 9 28 0x413580e3f5d1d63dde83a8d0640ed03f77419d715fe839ce44b5d268cf34c6a838abadbe48aea5d865d8f8d235e875f27a840a02ba6ff5d01d7347bbcee4c1cf49ac5f1bef501ceb6d85c1fcd6d419e8ac85448a79f11c34516f14c844d746c34dadd349d5be35059bd0c563f3fc23dd06909a4be7ebd02915746cbb0699f1099144cecdcd0dfebad73ac391500d9a1b4dcf2dce0061c871705a9933e2454239ee836be2c763da5cd0ba67382d7439d4c7fa99bc468bb9f6b9dded91bb11ee6dd368f9d43342f75322b4a87a473814f47288c3a1b263d72e070bbcbba91a843a3dd72e6446f7cfa0977c85cd303acc6c863e236e9d937815cb9e86f497313ce61b0eed8a115d133aae61a3cf9d91f1f9c22b6d1cc1fb99ceff130684eb5e47160bd7c428d3d11aa19c9ed3afb9086bd1ae5c72e360b1156999cb86c4cbbb5ae72f1be41a86397418f9b6eab5021d1109e3eba8666ad11c91302c535d923c62bca6797821b63417728342099e5d735688874ecc5250d8f99374ba5db9ebe90ec8f8a626ea381ae76bc8c0df90109e9283568748932605d413e36bbfa5d450689c381a268acd1cebe2fcf)))))))))))))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2.result
