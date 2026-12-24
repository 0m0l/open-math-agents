import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2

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

private def cellTable : Nat := 0x1000618005a9fc7ee000f1000c53f2fc4001c8fbbec7e9f58002e4003c6000607c9f1800479f07bcf9bdd0003480085400030f5bd500009800009e879cf4bcd000243caf24000760020d0000e3c2f01e277cf1bbd000233baee1ec76e00098769d9800231d875cf6bad0005a800491d474e00131000c43a2e81d273ceab9c7d1cd8003ec000a600118729c9800701c871ce5b8d000c138ae240013e001cd0001f8000e1c06fe002110001837ade40001a0022c6e9b9800871b86de002130000a36ada1b66ce002190000d362d81b26be0020a6b9ad376d61be6ace0b55000dd352d41c269e00152699a5386d24002be00156689a180021c00134cfb3d000b633ace1a066cd1b347319980034400124cbb2d000de80076c000c8c9b24651918006319063ccab1d0009c8003a18c62cc6b15000418001a98861e000b2619858006018460e001490003a80016c003c8bfafc6017d8001997c5ecc0af5000702f2bc1825dcc4aed00051800329745ce001350006e2e2b81725be000af000388001796c5ae0013a5a9698006a96859cb6acd0001b8001296458e000cf000ec80082400048afabd000fc2baae16056cb0ab4589598006d95855e00136559558004f95454cb2aa45b9512eaa819853e000c9000c829aa6400246000aa529498005c94851ca5a8d000528005894450e0013d000e4282a04002f49fa7d0005427a9e1424eca2a75000ae800174003ba001e64d93526e9a4000ec99a650003d2629840030c97a5c4e12d8001b40038c95a55000d92529440011e001cb001038000a12448e0020500017242904004048fa3c4891d24a8e40037c8da344991924e8c4002f2000de4591522e8a12c44c9ca25000ba8002140035c87a1d000be21a8611042e000b1000c9212844000c60004e419058007810440e000f300028202801023fe000783f8fd80039c003e60003c3e8f9800518f83de000fe3d8f51f67a0fc3cc839e4428f18002fc00280779dd000a61da764002b6001843a8e9800300e839c759cc3c0e52227214e38e0018f000e28007bc003a06f9bc380dd800508dc36e000ee368d91c26c4002ec6b9ad0007e800318d434e000f7000a21a2680d233c6a99d0004b800690cc32e000f9000b7192640ca31e000b70010b800878c430e00026308c18007d0c02fe000542f8bd800758bc2ee000882e8b98005f8b82dc6296c318b519a5a4001b60007d000cc16258400336000eb0003f15a560ae2ac579542c8a980022c003585394d0005e14a524002c2001c3001078000b0a027e000222789d8007e89c26e001e8268998007c4000644b92d0001580007c0021e00000248918008a09023e0022a2388d12646400446002202288980086c000404390c220851164209420c4a90426081142404003703f8fc2887d1463e0a81ee00169000508002e8781dc3c8ed0006980065c001220006f0002c8007b4003bc378dc1c06d0e2360721ac398d41d0690ea3407a19c598cd000ce8002b06418e001d3000d40c2304002182f8bd000d30ba2e06216e0019f0004a0b22c4002942b8ac16855800334001c6000570002280003c000082789d0011309a264004020004012849096244003d6000170011208a2204610c23885000ff8000d0400fc2087c1403d0a21e4003401d874148390a61c40032a0009c0d835800560340cc1b8641503180029c002c81785d0006205a1640022e000800a8298004282809e001b1000218007d82408c1284500039042104001d80f83c0981d0560e40029e00171000da8007381805e001a2058150320a01a04e0016700088800754001ea001fd0002601a0600e02c0781404009022044001a80380c048050360203000c3280438801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x230000100000000000000000000000000000000, 0x497b1e00000000000000000000000000000000) ∧
    ClosedState 279 (0x30008100800000000000000000000000000000, 0x249601e00000000000000000000000000000000) ∧
    ClosedState 279 (0x30808100000002000000000000000000000000, 0x249601e00800000000000000000000000000000) :=
⟨(br 135
(br 164
(br 126
(br 152
(br 133
(pk 8 24 0x76969db85c65b1198f52a8188cecc68a0e8399d6c6ae10e4af0b68c9c0d39eb32cbf26dc6666b2366cc22af319d0cd399b44a533362bccedf82dac3c31b0ac2e345d90b8b637731dc66a11d8f0e778c2b78f1385e26359bb0e18d17e26db6126969bfe719f8c4e2afbdfea10b83de8ce0b73f1214160052cd14d1d5dcb65fb1cd58959f30ee33d092d590cb7db31ef39e58e4d8a06755917dc6cfbaa6cd54ddbf6c9908bbc4ea0dff7f)
(br 115
(pk 8 22 0x31a31b0a07611590c377a391ece83e1cbfe84635ad6c59402a31b40fc590c61c0299a8476c5e384575b639e4330fbe4751963ac5bdf99c331955138f0e5f1dc37cf8ec371731c2f3a2dff9de313f4f42ed587914330a674d4166d3a838ee392fd420f16ff5fe2b63f303e3dd63d148ee1d230dacb3d1382ab6432fcc373fd3a9affdfa766b2f84f8e788b8ac7b841b6b9d3f)
(pk 9 43 0x4e8fda48db6432ab65eaa45578d17fb3ed9955b67b99cb7a48cf1aefa431fa6bf85a64d93dc67c666d02b5e49b1d4b415ce6895f3cb6d8f2b94dea69aa6b894c85550a8a0d99d3a9a829268a55d22a4cd96a57508ee9a671f83f90e7ddf4864e995d9b431b526d3dc1a9a8a33e60673620b798350a673e8ffbf1af65209aa323fff8ee463f7bd3a6d271ff342ccf9b9afb407d8665b1cce3fc756bab354cdb49c999c7745996239cb4961a14919ef559cc1ca616fef6897318ec7e5b309a4a513a2c573b1dce42d633f6840028eea16d2bc0aa186c391d5b0b4cc2dd799b9a0b4ccc3856c8ca6a258ed068afe69a6589ce59213fd6c39ebe3556a6303b1c7e12f58c330f489668cc57a2c6da165207c86332d338ca6a16e16bdb2d5839b1ad83ed7fe8787fcd0a87ec657242370c64861798a655b5606e2a1987ce676b222d939669ab65fc156b7a41f6b611fcef5)))
(br 162
(br 181
(pk 8 28 0x35e8a2edf8d5d298b8f459567ba148b1296fc4e61c725bd933e931ed138c36c790c22a9ff19cfc119a3c764fa3fcfa7a270b99fec7ca2c363ee95090cbcd791a4d619f5b60733612a997669a933bc799a4c3e6160ac1cd24e392ac5fa344a063f736da6b6adf98ac9c67aa21dca19598d1f856eb9f2a65911d594d88ef18e4b0684eff218bd35772cd9362c4329709ccd8a42b0a7642b17e18a20fd475853a95894ce61c2b7725e6d85df6117a42859d5b27d370bf0394a2df5f83de8f62c5c7d753aed47e373ec19d42e5e679d)
(pk 9 36 0x50b5f59a8edc65d8c81cc3bc53a9a5321b596ad965225ddca6a321688fa1ed0ba9c77f56935d163703942563b4e97e59bc4e4a11dc4c9a2902b44e6bd70c72d13fd06689cd4c3a6bc53a0717daf1c945fea730e2fe45350a2cbb2fcd778a6b4a7429038edfaf92887889e1f309dfa8b054b56b0781543619660d5b0d7d6df89dfed28a6b4d37169442b9be135990de26234cfcc53a9226db7da2a6e1889eb7dbf5ccbb9d1ff3544dcca63ba130c5f30e26dfbfca22d055cfe44eeb0f7a29b6c15b968aa5b8c1621cd1cdfa0b6fd0c57edb5e48abb857b3d4eba4a1c2c96158a4d221b642976b6fa85a7ea905869420aff83ea282f99ab598a13935d520b7ebe4b30549c2bc308656b657729ad43914dd4a11561b9cff2de7161bbd284d7169cb2fd9494bb6402cd17c354ac5250cd459ff9b38672615efc4d2b1f94de96c0d7692e2cc56b5113980af3db399efd89d1542a20e4ac3bcb452e66c5789bd47d24453d794422a944a798568b15eff1cb93058f77eed13ab952c39ce260c7a81bece4d050db84c909c895d511dc63f458fa5daa47bfe61cd5a2664ea750d9d22c5c9a9d08bedabcf1a3ab21b994d130f2f))
(br 112
(pk 9 26 0xae454e89d9b2ecbf4da56d4daf7d16b1615a69b9b7d453643f2fe6a8ee0351e11c6877d83cceeaa267de3fe09f3f1311a55f28b2fc5a23d663904f78fe4eff34afc8c596abf51309d9f642fd619d459988dc67e6425e3f87f23591dcff576971ff6c370fb6b3e78a8bf5160383e461e3f4a2da950598cbf16a2cb507c1ed53212f5b15cc25745a26f96d22ccf0cf7812e77594c5a49064cb58b9f3de5e71a8a26a934b554a257d99c7bccc8db51b9e35376d86ff13bd1e89c89e1990cc95f904ea2a3c847ecb23b6dbe2af09e9499b3e4cc7bc5aebadf67d5c13d2b6d0afd336148edb49517954ce250849b44dfe3bd0a2d19e112a4ea955c4af793afc468ae4eb50f56c5a773a99dfedb78a153526c777e97e7a89b3fb5274aa5f9eaa4b57e936671dc763d7f44cb2a68b19a7)
(br 167
(pk 9 30 0x164d6d9780a90e5340ac7bb5cb6c8cd95a840d33325c29aa168afb91de14def10cff33952ded9aa2876e954ed63bce4b22638f294b4f7d09ef4698d35e4e565581a0e1694b80e76e5590eca9c77078725bda7730ad6c335477cd76ccfde460f8aa87067b6ae15ad857b50ac3c9ae1b59b34e268781db31ca9d86d65ba526c2a8407d281d2ac37bdad4243f698f6a87e77a3c4a81cd4b5298c4e41f36cbdbf1b69466cb54e3f0afb643ad9aad6c323e0a0cd0e851596d862997acc59c58870ae6aa14a956676194d92c2bd784b16e69678fd4a97a0c6a31688e5622cdbce239c9e8345f3ffed42cf8bf2fd205f898e059794e260a2bb659f507c1501aa2752f07d3534547e659bf5526d868b462d07287df46da3fb354ebac3f26a1bd0cdf5313d110bf1369370db33508b54e85692423f3917f132cd8619ffc1a3f19b0deb59900e26fb9d)
(br 115
(pk 5 9 0x3fe65721a01425d0b5be4bf768ad969a8be2f)
(br 123
(pk 5 11 0x467fedfd03cbfaf3198636bbd3eda5cabaf2fc073e89c5f)
(br 165
(pk 5 19 0x88bcbf32c660a9b950b0cb352c6fcc5a559eedf89cc58f)
(br 116
(pk 4 9 0x39955779f7a226d4d1f41667)
(pk 9 36 0xf9f25f97b259cc5ed795a6a355cc5672755985fb212807837db6a626b95f988944ce733f0d953bf13bd1b59f22cd59016b3772f94597e2d67c7e63407cd1fede5239bded0acf58708b5b354cd81ecb5395dafea3b8eaed0f1da8b64b326cbf045e9647b3515c2952271ff886263dea2a14cb110acfbccae80517c1a3bcb345bf9cfb48a52ed99646bc33456379b0c5f06b66db0fe7a1feac9b6fd76671ccc783444762d739fdbf7bfe271e8e711e63b82a331afb612c7a5614996a14ab0c57c82077352c84b31772aebdeac91e62f82a276fde978537f91af45edf8fa5739f6afc3eb0e045ac5a7f2cf99899ce41639ff8ad0a0f5b01c17a2b8c2f7ab2ccbf6d54b5df36cc2f62f47d6fcae2705a1c0533fb1a2d4233139aa621ea59595dfe6ccd4cb1cf52c98721cbf6d31e39f11cc632ad1f526c46727eb2dac2f7f0d8c5b45be3128c6ce179fcfa75551fdb92b8cc757fd782f63fe2f85e4e2dc5045645317afc597b3452a2b658e82b1e1b235eb0c0e4523436aadf9fefef14d3114c2cda2733e7c0b67f2b52fb945878a5d20b2112b7e2f97e1113b8c16ff6b769871c9cd0e73cd0bbc51aef59f03c0f7adf89cbc7e8799fde9)))))))))
(br 166
(br 114
(br 152
(pk 8 38 0x171221ff8f262e704cf7cd29bd3486493c28921819367632cd339ea6cc2a44f770e41209be4cb26c16d2db6d004d744fac16d2db29a2b4d35569b93544caf1fe797a9d1dd52d933955354535c4ca6db69750305f30eff47d07c5631dd7f4767ebd6b28a90a240d148c68a0f9ce2637096da03e850e66f51ec5659cd360349d7a3b3b8bad8370f99b01bd1f5144d8599ca65b1d965ce71c58af4d51369b48f44ab462898fbccfdea8d7d41f45a262f87c8926ea66c0c8d06936fb5f77d5486c778be6e42930e370939313b7e26fe4ea86c962a733b3a854d67d4d43ee3c7bb237fffe25339fe88bd261eb456177f)
(br 127
(pk 9 28 0x4da88917da4ff9a0690d92c2c5bd97c89b8b3b89b2b145fc06bab0cf4f374714534ef37e9acb0371e13b0934dfb36fe2b478b253cc5b31ab45f7ce961621bb9e18b6fd31458cdbfa7348b8b66efbf71a740ec28050b87cdf9d81f16dfe12e34d945f32a049e85cc665944ee0f81c7662c38db5b1b38c9d3fa2cbac316faefd35a4d2632a07c2c0b3fa2d862eeaf07f993a8b16fae13de82b99d9cdb90d32a9b61f913b932598cd2bec2ea21f645b3bcff4d89ad71226c03f395fc8270c3144c00ac3ee41277842d975289d96609f78e7d97f94b125d610b0395be61f25416e35490cc96d939883eea4d5118f4718abe5d376d1ae0dcdcf5ae8bd335b2e73477472348f0dbdea93de8b1708ba8795d0f8793745f31c6f5ef27288f3133ab9ff8c21cbd331b9c9be5bf0baa24d9389066246b938dd4b297d55f1e992319eb36d745be41f1aee4cdc9fcd26663f18d7ea1b6fdb2270ddd7dc686f84273cb2c2ec4d23373848ec2210b6657cfed94d13aaeb)
(pk 9 28 0x4d338ff5d315482cce6ac6334ead7788d7db7bd6d3a052f17ad920b3398ba8feda2e2da746dea0f9d8ff86371c89cf258f1def931e77275b5161ecd36e182dd7485eb4ff0d9c98cc3de6eba5b6365eb6cb37bcd72be7907f25abc44f58f31e773685f4b647d09661c36f7852f91990d160fb0c5794ff48a179a8a59e8f566f7ada88b27aa70a42e9d898f92191ad2726da593485cbb833726f226adf3b8dac263cbe59b34f30db5144f1c16338db85828be17ff7bcc99ce4536ffbab660b1aeceaf81e696cd85d16f961998efa60d77c96759b54eddecdb66db2349c51370c7e396cee75d20c457a072d90b1305586db6cc167f737bca6fd75498916c3773d23e978b31ec5b6c1a0fa691663a6a45ff99b26cd2f463de45f326174dd6662b7226b3662f578b35b31166756289b69aca22b2d83e49fbcead24e44d5a5b139b5d67471a440c931382da4dc139dcbf09acf4a2e445639ffcd7315b1d56caf3fd9c5e318987fff6d10bd7d130b0eaa34b44c56db297865b368bcd962f7e14e9b66fbf)))
(br 120
(pk 8 28 0xda147a9e51feaf13ddb6917da64d8949c5bf7bed909a6a45b370b6a22f61b5a965d83efb5486f4b8db61ea7d1a76ffcdb7f85a261cfb7d5a4f513026220d10b15974bb35fd8be7b8fa0396cbb13376bc5ed316ffc1e111762708e96223c515d7f95552dddf6c84270f69145bb95423ce36d45a65dbfd53d521422b6e8e692897d131f44823c7c86726ddc0e2ee96718bfce3753fdd49c1f45a1b4d1f18bbe9b82477d20cd212c27a8995471955b552cbb7d83fb304e742709cd7128e4ff30ed8303c44662d9d8aafe0271309ea096a80dff355b336d484e49e3135113f9b4666a8345ee37385bec27d33ace91313b39c689b1a7)
(br 154
(pk 7 27 0x1130a8fe0264a61d84a62b7ab7266d79b09aa435771b4bd294a64c0aecc8a5f226b2c704957ece7c8877491993a3df96d4249c6782913139367ac2e36254b9ed9cc3bb933386cfb129e9f7134e8bf8e3099399b30f22627ded94b056af0a55b0b44cf4b2e34ea54e727336d5ea97220987666f20c2e6d)
(br 102
(br 186
(pk 8 33 0x5b3183d949fad58cda645bf8581bcb0e4948507d2b8d35016fe0687453f71e35fc473bf958c4d71af35e8316d26c2d9081c767fbfa6ae34521c24850f159eb448a9a855509b9ab2317507bfd15e40db37a8e4b33c82d6cae3b4d466c3044ad148af433f1ad1d6b424c45eb95505699a24691e2eefb36b8d151f9af152b2c7a05b10b6168fbfae9d4ba9ace1fe281834099e404e2cceeb52078b734f23316dfc098d77a4dce88b521105ab4bcff18f2bb25fcff621e3b9cb14bbb53a5d3fe2c8710eeab33fc7fb7d08996071c9cb9a3feb294248b599d83472cbc63867d02cfe054856d6cb773c8ee19b04f258d863b274099e8ee8a5dc7f8b0135718e3e1647ac4aa0d4e4c57b21619663b3fa0a47a3e8acd95f584934c6ca517ed4a459a8fa2f37)
(br 218
(pk 6 22 0x275b34585126f5840e5b39329babe5160f4be098f4cd1f751de8b3b8da26f27911be9aa2cd68dac711c0c56db1efdcd47a1bada2ff4c91b8cc7d7c8ef458545e0f)
(br 96
(pk 0 0 0x0)
(br 169
(pk 4 7 0xae8b3d3f8ef0541e13b1)
(br 210
(pk 8 21 0x131d9b964b4d1771852eba75390d82f520b3ed7cac0b5497c9d1ba6dfe8ab6334d5f21b89135f6a5270bbbec5f18826355ff4a73ed956598b87256abba9514cb6cbf9f43f9f6962c85fdb4535d1fa909b56826da9568a5d370dcfeeb3a4a83cfec2079fc2932caf9a9f2026b29a59824b0266e3bdb54e89229885ab8626886cc68ccaa636df57fb38d72c96612f96d4da93935375699cad0db1166774b8773157198cc6b0e49b317c66d8c3462a1bd7ca61c9987200af926e1976311b81c635b7f04d375931038fb37171367631928cc13174850bd789b2ed488d55013ff1f44b01302131a8291eb22f84a29bb2c8a7f47c9b3a85cd4f918bfb3eb)
(pk 8 23 0x1845b414ec1db3bd1eb18cc8539659581c5c22e30efff0e59c6e12c9a337a428590b3aae318ef0f56e14cb4d516953b87f3d14bcde44e7548ef6bcce0b3676d3a361eb1a9aa2c2415158ec220b1dd363bd165dcd0b8f34a59934cc9b4b0d85ba5199fc36d7ce0b1ebfd3870da0a4d85ccb52b118e66fbddc016d16ba9734eac5cfc88761504b3466c5c561b7f8d762e45523369745b18b63715d37b60980a85d6c1dd6e698c668b364ec0a90e2b31a6c4dbffe94a5be4e52ebcad4d8956417a52f163da6d2e620b0dc446bd48b6153ab2c17631efd9ce9a0bff8a15856fe0aa54371205fec67acc6e44fa0fc9))))))
(br 82
(pk 5 17 0x1104d90f569a3e676af23e3e944a9ffe655189b8be0d92c77d85cda27)
(br 152
(pk 8 27 0x4f13e678d14b8ad84f40b7f2196fb9def1f5c88befb7faa520a75908ee0c171210132cce8ccfe177f83873edc989d592cd529a8af3fba9d6263606ad82ec49d90a0a22735ce7f26c4afb6cc1bcc62ce44d0c24b130cfeebcc6314e6ebf6430b85885e6905df486eafb12b1ec732c7d2cb667af7aa42e9dd3d636a70e3bcf1a45637e8ac6fa0a83e2737399fcf520b2124b24da430f036591bc4c4eaa6489)
(pk 9 27 0xbf51b8fa2eed9013529282c5f7549319a2bec5b11d60baab4b89a6e89a9466fb1f71da69d09aa7725c643275aed31b37237d177313546ed2e4e0f0133a8e4dbb864550f77b8db3214c46e259383e09b6a0c62222c99df62e393829b55c44c17f66117505bec4a09bcb4828a3e83c66866d1238c2744c331718ce4cdc861b45623733ad3113277db5eea176986d3a55a96672be79c713a1b6c98ba82c131f41de624e2eddda7b3d6275c6ea51c94575fd2e6971100ccabd26ea1704c04fbea416af6ee6d39341449bba0aaa0f49016a216c65719bf4fed78ac156183d4a7a113596626c43fb1ad045b3319b4d5fb2278e1776cd541354a747d4533f301f7686c04d52b23e8330ed379649177642e30b99c1682b24da622d81317763bc5a5c765d2a99cc989a28faa914b7ca4a6addc445b73570e6931436f4622e3ac174c13b2af4917c4ebff)))))))
(br 154
(br 111
(pk 8 27 0x2cdf662112196b7fd709ae6e5921b7aad80609f33fe2667e840a4777305537a87985362ef1814a8b2d69924ae098be4306cfbe5bf11d6614b0936246bc7fcff40d2db9164b5684b2882a6d44c2d19acdf20328fe8e9b20269a0a8ccdb2a4e0099c84974e596bfd421684a2d0cd713b25be404f984b10ff4c85d61598c89c1e574d4ff1871c8ea689cae0f356fd364c9bb892d44cff952f0fc5ce60f9cb509fa24179530e4da1513531b552b24eb98b66e314b0a0f8ccdcb660fdbeba7454ce61ca69a5754b9ab1cbf5e25772196c43037529c2bf4c385c6da8f88e8341d75ad31e39d97f)
(pk 8 29 0x10c44a29a0eff954666c87987129fff7414eb8e0ece8221d5b16f955ffb60979bd16f939163d12ff96ea4ff78be44a7a9dad3ab099f72e84844c4bf69b9dc6a933661cb68289bff4eb776ccfc7f75168ba7d0a2fea5a2caafd368c989f93bda6b85b5a548667e4e730f1fc8f1456c35136715ce35b17c3e3d458fc5d840985998b6c09aba6bee6733e4ee44670261a805013753098fa563d67e0a0137a2f3f852277226709c3c946748825870274d55c131f5052d6cc2d49019f876a60cd9f070e2976af6ee7f8889c4a75620f06319a31db24bdf84e61f8907e4f85b427179504e7e2b8ccda098bcb6550883cb57f9d4742e3b8cb3e36027ff5dea7fbd2fc63c552cdd472537d84575b20cbf6cdfa6d12f14e98a0bbf))
(br 162
(br 116
(pk 9 30 0x3d3541de142a2d15e5d97e1096608c4cdac90eff41286093216978da85a11aa5644c5b86097e9ea5afb1cdaa152964c58ce2e9f7485fa2dee10c51e5d1f41623e6a15529d33a0a8fb1d16751f6d9ae535482cab73a6aa116a140e3b193390b8613a5a61867d1142a2a0a8fb1df66769f5126cf9e4fc6313274241504c3edaab34d4152eacee12a151e61f42edf89c2b938faa5122b34b9e1b59b7e45b3485ccedb7e98d6cb8ccb7302ebb598099282e679d6135fbd5230c5ccbd0e7a8af02eb32f158565a17a15f6a567dfa7a2d4b5f6af191dd086aa84c4725efd1db58fc7baccfa5096db4344d0b9abe5afb5e91fba82e8fe48d6c74c3ef7d1e87b93ad4419d349ada7a2a0a84949e3478da520bd5ef57a54b5a4d0d5ebb4d1f58ed981bd5e9ad77d6fc86d36eed73a0b85fe48ec87349aae9c6d3d62bb5bd14b98e04f64c902b3449acbf1b684afdf43dc9096dfb4bd58be749d28d29272684ff2e3055a6792cd35269cc2a516fdf6c7bd549a4fa2f09a4f5b9f189bbf485cf2d33d67d5256338fa7fb61e8f66abadb22cd692285aa45d04c9a4d7aab17eddcf73e82e629b8f117f)
(br 111
(pk 8 28 0x214a185c2d663535147d337cb2584b285b4b32fcb62dfeb8cc394c245d1fa2b65fa9a61c90978baa2525232588ff8fe98506b0cd35a1872be698f3108ab4a69a5bea3ab38355a42cd4d4e4eb8a8630bb24d49ae908b7e5b6cbafe9a4b68aad6d7f189b4c3fd72c5b1f233094b6a099acf90dd49ac41222366143c435d737f1e2738f05ff90890ca27470333368bcd51dc1e5a6b8ff8616f681ee5b08540dbcf35fe4790aa2fe30fb228830492e28a6a985a535d34b1018781a5e15e47c51fca3c6ed270cdfb131b50afd0a5c8be5e272ca64847d44c246da11799)
(pk 9 30 0xeaad7f8b4927d02a68a83c5a22484a6560fa39d204e68d2d92bdf9524e1c9f8e6054a2a8d37ee7bb8a2b348a72532b65844a44764b2515298e58eff4d12ed31fb7e07d4bd1c7b20f7dbaa88d59a6511f7658714d1293ef911996a1b1ab2b57730edf9e3b23d270345f30e3bdbfdde1429847989cc3b7e1b52b4cc5747354bd78be4f102b34fa04c3e9f9447a13ae8477e2447a14b2fb7ddced363987298fd35fedf915473e2a4b36d58e7bfd976698bfab9c59efcea8f3ad6934fc3eb0ecfce942da85fa81dfa0d17dfe7a59b642bbd7fe9367a6a5b3e02af6a4695ddf87fe99a17313e9a7c64dfb7f30e3f8ec0566e9199b5f767d526bc9d142e0ba6d28aaf6bbec481747c0ca2fd03bf9ffbf71b4c3fa9610df435f7e232ed39ce8729d6a89ba5ce5d85ae73f26c50fbaf0cde866efa2e7cb98fc1519f53e43b274140df732d14b3789761767c7e6a8cff46993a8bb4771961ad6730cb713)))
(br 118
(pk 9 40 0x3d14f492520b242b42cfee712935fb3c68b4ae6a8302e15abdaf31beea920147ead09b5b18d884dcd8a4dcf8b54a478c849b9af0261663ea74914b7d4378989b0258d649cef44a658ecae429fbf98ff88ba4bc7f0265375191b87c531599b344f225769ae070695c5a37d3541f44c5e5b1db3eff31878dde90e9ab0c76d9158c98ee0d06aa923def1ef145a794028c82c923f1eff8571329b25b25d4d25e579502c61d2bec481cf23707cc6ad44cfbcc5702df6596d92433efe0597831f9551335c09becc7fc46b3f2bccfb07cdc49b1809939f7c8a18ae950ef3be108a2f9744a3bdf6f5ce49013c30a592ad15e277f7e9aa89ba89b123259218fea60d1dd9f0e36904cf2e71d8351798c90d923f2982c3ef52b9fc1f9500f98cb3e12b534e133348860fab98b259f1b1a5fdfe3d13bf09b0c97a434df31361b7f04c13d46bc5013899ff843719613f81cf43e531e83e790133726ff90dd4e6027a7afb26549a07c2f1e177a592270907d1596693e8272d94c2c3bd21fac348fe4f921b0b3932bad208594a9eed7baebc84073f09ccde591adb17)
(pk 8 27 0x9a749a39ea4d18d74138fa5404c3e75530135fb3e2f8591f68e2eff80982d1f67c5f6b99f46996551fec66bb385ff326d8e658ee265123e31e26d3e6246b84996d9330ccce5109c21aed20d289fc871db0e6bfcaa68ec217234598947d8f196cbd144ba57c5f6997e0f8484dbf8d7c91db9944aa9a80e36cd2187c65b2439cc482601d8e7447c13c264aeb8dabc1a9c9b9da6517099e34135290ee74af91f552fcd38e35cbea963d14cef407cf9b83317eea5107cd3485cab917c9966cc3b7c9febf3f0bb3e0bb103834b23662fd40cdb74ca8a2177f813d9365e82ef99d7f0a2672bcd1894586f49bd45d3932a95db3120269b137a9454c28bd4d70809e9451eca87b35d5a65117192f73e3d899b93eb))))))
(br 115
(br 127
(br 146
(br 159
(pk 8 28 0x4d1bb56f1299b926d737e72a56162551ae0c9a9b35a3155924a1cfdc357acb3218197650e126dbdb27dded945d6bd3094350de1bb5c4aea9ee43d6cac36ca54be35c6bcdfb1bc3c78cd039d0f6412b9663b6bd8e5fbc4f2fbbedd53dd9ec33da55b22bc720f4e8b81753a90bb34bb3dca6d91283cc33a4e97cfb8baac3261bae81e9bebbb46be75ddf234d1c5d83175562e8fe74d6aa2efeec7937aa39638af25c396c43c92e639e03598c4ec7955b0f5)
(br 167
(pk 8 31 0x1ab061f4afb83e3b9b49b7d9ec5daa67466528880f6aa1295f6f5052748dcf8a7ebbf3a8e9d4fc50d2f4d2a76eb07ed61be96bb125d128a38f2a67407d44dd29b517599d1ca58470b145662456533d80caa2b9a2ccfd3b94570446603576b127b2a6742ebf15c572fb5aa54e5d0b91a75d54acf5900dd1cd569b773bc7e0be5a890baecfbf7252cd2c8af0c24f5329fa0adfb3e11ab9863aa130f2b7e0c4b8164a9af17ae7ac4b71775818ba16fb6fc634228b0cd1dd50b918e8174b1775267f537)
(br 162
(pk 7 22 0x3a8230ae6a2065d895fe7b7dd52c97a289de218ff290ac446ca1e079582c57b5fbb878acb336b1d9f62e67a9a18c2ac80c49fbb215928bed354e19faa964b98be9d1c9edfe5115b2cfb988b9344875d087a510b896b6f)
(pk 9 40 0xae5d4e1d92d95c269a4902a0bfd0841f6498ef643458cc5733d3554868cb7531951b78657b089aa6e46e5d4590c9b1290a8409b79533d896eb3329d96412ea7e3ae19bd34ea0f50bc54cacb50dccbd457b7729b25fa1726cee249e45f78a85f71f989677e6532e18cfea3f458315964b504a6c77329d92111a9a86153a02df7cf04a6cf66f1dc6695d319f8606b351dd167b4a8acb52194c9b64b64a23337966fde633c48aba649bfcf6371dc666fcf86f31a12ce5988ee0f936726d946a119b2bb4ae9d2d5cdbb9969aa541e5994d87ac26ccf8b21a547707a75185df7312cdbf33cad9f69b9d381ddb3cf3f4fc3f95298b32b378af0a9d7da307279e8dafb446f65a8764da14ae2396a2b7d9bd0dbb996c96fd9f73509c97e268473d8729b42fdcaa17d4cfbe18baf26257ab52891ba2c5dcacf8f2491ba4c09fb957585c57317f9e4dc266344aa90dc5fd62b3787fc88ee7b1d7ca1543d36743f1735fd86b9befd18d77c966fb8d7219c8ba909ab29b2b27985f619ed16c9650be9bd))))
(br 166
(br 114
(pk 8 26 0x13a75cbb415cdae250cf77722affcf6be48a89c4ba746bf537e43f904ecbc8020b5cc66b1e59baecc796c4c8af98c0533c9ac2eac45f098f86b28cd1de0fb3db35389763dd4b3192beba63df0ed344720a63bf7ebc4649bfe28f7c158b0f2ffccbbe5318ecdac15a58a5bc8d85c35de4bb139895f197faa9b30105ae4ae5126362ee8f91f6133ae2f8f2624695fdf934bb47e742bf1048778f938f45789dd578993cb1967ff830326ba6ad52eee5ae2747c2bfb362ad0b86caada2ecaf94b796ef35c5d8d864be6aca775c2e2169675d85029ab6cc5f24b12e893f5c5de3c5d510c93bc45178cd0b)
(br 118
(pk 7 20 0x25cf77df6df874ef87bc9dcf315ae5a1b09565387bae29daf8f0cb1aef94ae693062423915e55298acb60949acccf57c6b89588c4cfe6de29dcf1f4b175cd92829b9f6062eeee5d501bece34dc074ad7ab4c4f5c94275552e6816fd1b18be46e2eea52a89c777d8d77c9761b4935657cae2b11d4b59)
(br 110
(pk 8 30 0x52d3bfd34ddf00a6f14a76624a55977d1ae5112c6cdc696c763bdfeebe7715c25f22679910ca5d9adf16e24b3c260c03750b8cddf53a9c3dba4828890efea0dfe28e972cc642398d3574e175d1d6946c1ddaf908d70deb3fdaf6a4d35f245d6d1aeaf80d6e321664c7c0359371acddeb8c80fab11d5d9e5035dd7066d03890b98b0db27b788add561359b5e2b6ca0f03d95ac92ad1b98f51ae07f628ba8d82beba496b93418d7a7610bce82e5307988974dc731c073b5221564daebfe0b1e991d)
(pk 9 31 0xd7177986bf504a991664ea2fd2c2dfeb8f24ca975c2aadff1067ab56194a8a2727875d3c455092df52bc697ea6ba542c07999545f490602c1eccebac1edbeafdf835dd707fec91cc19261b36b5925fe5d405529afdf116950b35eb69c6b8c30bd78301bdc8ff680cc980d952449eb35c17abc49114d1f5d835fc7d68d59ad76645f2a8bbebbfc78a9986cf0b6b17d8494791915ed7e38bb244a2c735c16d2e6f2a9ab7fbd7788d9fa7892efd894eed5486ce6a25d895fe2f8f3df2b475b3649b5ad64ea07db8c84b99aea56b649ed563263e6b819544a5be6bef8bec77963135cd1debbc5fea917c6c67830eb66634ab1d926d05d68c5653a127b1dd6edfabe171ae062fb1c912acbb5696fbc4d64aea8c7fc770bb29ed6e0b0d9553b34297d525b3092ca74ba0e8da3e0eb56dde469ae12efcab7555207f61766b80d02f68bea5922fb3682eeef6befcaf901464ba4885c9b610b05c93eb85f6fc151932cbbe32ed038285794c3ae6d69a0b51074d7c7012977dcb2cc164a31f59c6cab1548eeb737))))
(br 94
(pk 6 18 0x88c788806a6a61f4b7ebd34d36330cb3f98662c095367938d7d74e67d5f1ba6db8220e62ca3f)
(pk 9 41 0xc41c07679df829cd5c373bd66f3d8d59933c18c7f267ceec90c998a65f0db7e3104840e23bf4568b735337816b6c4e65786beb750581894b7ce466cd5894628b619bc0d4df7346df91dcdc3632038b8be3a0b63ac797e6d15937cc1f039e8ed9e02cc6d7cd921d113f16c9d67ebca3ecdd52d310fa874579bcf69d0544703c230c743c4de6ff269fb24e61e3305a14e63a1be175075442e2404b0c74f26586ea2170d8fde24dbd719616519a982c1ea97f9385de784be4127e5986db2850aeea8ade5345f08ca93a4e15e55b3788bea52c844925a9b59f4d5b2543c5b1d6fdacd71dd3864270d72754b5c86ddcb562aef8af1ddb2115494d8f191270a15b50608ecc2e26c2cff05d2c7a07f70f2f5854b05b1515e530b9de1ea1f3167fa269c660778a4cc58acde09d6630598c8a96fbb0bd6ca14932b8469c361763dcc25fd378ad163a3de514c7b4d41567c5f3442efb9b5e87eb1ecf99b134e86ca8b318743cfb875520d5924326ae86c2e8b6b69e182421b5cde2b61272eddf9d19f4a191ab45e131bcb2b58356cc1f36b99bdfaef9ae0ee1b24a3d4e61d37b7))))
(br 152
(br 126
(br 166
(pk 9 29 0x10824b3b27708ef40287734cd9aa2bc336f1f876e58667aa2a198ed0cd968a9cc3c0a836f7f4336105447ff0cce6f71e737b0ecdcc2330cc3c5782c720abab1a3d1d9d4cc85e6756a8dad151e87db33ab1a2bb78c7646e5846657218ef31eb0577b0adbeb22d307966d906d4466bb0bb3f1bda6ea36c7b1ff485457f83c5df5613f43511c2c0dab833ab1fbf5b3998e1e77e746e1763c3b8b11fbe83ace55450584b1dada6a2c9c9fbb21094c668b205e6177f8395bd6c78dc0f66c00a3b87e4e2916c77d167585fedadfa2dcc4a532b26bbeb1e2b1299db2530586ed9954c404930dd67f4857e8a4298796cce3f45b989fa9d4b3870c1db9bb51690466d7a965705bab0a9d61b64578f7f4c3c79910a7333084b6c73545619bd867b219557800aa24b9766f35668a9143266c251537bfcf6a902a7e034b1e1c73aaf0c89d560fcc8a41ce3ff4d37311c7ea53689db50b80bf59c274845b19b985832d31c9a7cf6585ac9102a327e69819656c6780a611f81ff87e044e1fe3f515dccef8ff4c52e0a57ea752ec4ffa69854e6ab3469a1b2134f98f7b53d6389c2e6e138fda6025fcf)
(br 162
(br 211
(pk 9 28 0x63f4cff76b7a746461a121f50a45b070b8fd9263299ea0a752bb3bd5829eaee50a76aad144e663f3aa672add1c4e634dca107241b2b85865d5cb2984708ec44e3f05a2b4414b78d15998f4532514b51fff94d4a027b0a46ec62ca28be08d315d08c9cb0b85259a6a630390c7e82b24a67af7305bbb5ed92997e2b03b0b662dbdcf514eb3a3f05a6c588619ab85261cbf37ed1336d99b4a66fcac168a7507191870cd5daf2999b1b9bcd53d8d73219e115bd3dc6d9a9a98c7e157c85777d426653158cbbe9d86669ab8ecd3a13bede2dce8eade8b3f2841c3f277c8c86890e286cf23226a89cc4ce33ec8c9bc9a6ef758574580b3a8464336b8f0e68e6bf51aebf3ab8f12e2b4d03fe88ab20a58c814fcf5decd9a12105e90c6e63cebbd76883fd35b03be4de2b19b3b3aa9f3)
(pk 8 29 0x3d191f8ec32d4cc67b0d7e3dbf40528b4c76a7d4362510f7e148fdb5508ac1e7b52a9b4469f5a587e3195f028c699e08eb8384dddccd3c27b3f59d01502b666b9a2a7b86271bdfa2980e0805876f84a5f40a3b14c186bf860f12f8e31c023f670da854c4eefa06e452130592a10d9ae9ab0dad847e1624c047e2e379af082a2b7e83e683f659bc6361bd1595c250f030c99b9fc83f7a31e08ec66063d8ba6aa1618a3f4c9e34a27b369211592d7c2ad984b4d5140e14c67cc2ef40ab7986769a61e101f580ae0b581196fd3454a27b8ad3537a68fe0507f7c0b30614e6f534762b61ff1fb055b))
(br 160
(pk 9 38 0x2d5c89e4aa02c65ffb91154fce346639c1829fb455e67dbccb6534560731e1e72af3f5b0c9cb79318265ab067793dd4b3f2ca412ede257d42a52a8dfaf9b275fb432da10833050539ef44bccddd2083e1c99b9130e0739ad4b3372d931e21515797e8b3782aa148855e61b4e8ef0f08e24b19b2d45700a4145b19c33fe47011fe09056d3987964563f48e2dbd2fcde07158fc970fe68395b3bd8d19b07e1a2916d72dfa5a91a57cf2d375f31f42ed528dc1e25e63bf6a77d1b64101c33f46612ca2392d53a7a48b6a07159bd00a3bcda0f53009b4021ff21fbb4a78e03f33bff04f62abaf91c6e6535142112f339ad9cdb4ffda8cdd09fff2c30dadf33cda2e07e48550f3b814b8ef72cd5c290a6fc16bdb3372108ee18d8530eaeec96905b23bb254b339bc67532ccdc8424e87bd77d16ce783d4c12d99882c29b912b6f842a11ddfe6f6c991bd839151efc8f5923fde9be68ccb303b6591560afc65e181497667753725a9fe7eb)
(br 112
(pk 5 15 0xc9d9eb7a6a1ce107b04b61c81f3c14e48ad867b19bf41f)
(br 87
(pk 5 15 0xa53514ab75074283cc30f96dfac11341ec176b983e7886908cd4b)
(br 159
(pk 7 26 0xf733a6b57a18ef99bc07f22719da2a37b1a67d4543bd322fbe917b56484ebf22bd857a6e19cff48143c674d2cc762732e747368abb9454c69876fcb68b7ab07bbe94f04e60a88160bafa8ce770efa1d0e1)
(pk 9 34 0xf63bfccda57434517c47cf1ef6a634259872cceb0a355422f8ef31a12cc3966aee9a90d1666d92d5923b97e5333e8b19c4af52095c6615c6614b916cb09905f7d92a13095daf2ecbf7c89cd77542ce8c7aa5aa2eb0fe6867e623b24b33d8673d37fc63f9a15bf577092c5f11c17fa0f4bfe66ab25babfc6614ac5d4ff23f365847428539e63faa739d39813f4ee3d9f9933e2c722650cdec9c13e4ec565b0c814867ce845ffe8ef2cc15c1368ffe67268052421482afd754dcf4e96a60ad943b5415f210c64cc1495c326b9b4869d0a4cfbe0dd6c339e02534eb9d0be759aee666e45abcb50cbdadf5eb8527b82a9a8cd85261dbf0d89c1572232132ae8a5ae79cdb4c1828bed9809cc66e44b56fdabc1536a6a82a1be5b52d91c332b0d7d65b6f029d67b2d9f8b21b609454b57c81996e8e68a845f092cdc8293bc7e033bfcffca232e28acb65d5cd7a41414b688e06d950bf4ecea23935e982af9219c59c87b6af368b7e41e65719a014778be4297e4730ec9cd4c333b83f3316733b2d5346d5b15be5921f1cc178f451eb38ed0ad92d433d607cf6331da153518fe6c5526ba29cc2fbe21798422735df2a69a2b7eb24b7860f)))))))
(br 166
(br 114
(pk 8 23 0xd737977aca67b52c7721842cdd6096d31048bbd1bcf7989af70c0c166182ff412ce6987c7bb1dfe8a09d9ea3dc78f4dad784c27d1e958d33b01072ea65fa3b237984e24f4ef9dfe6627b0db69cde2d66d396c273fd0b3a8304b4dd4a2a7b6385ddca41055fac3347a33bf0e4f4af3c7ee99ec6d5906d433dadf123dbf4f2f49ad6d93b15886d952cdc9ed84476f33d9c26f7db6740c07d9cc515fe0b13b4c6c9ddf839e64d431dd4b618ec24ce0f99ef62b7be82817e5b689c6befc3b0af55b)
(pk 8 26 0x74591917289382c6ef2c0da5c1f4583d9ec7bbe82b7e43730dac3298ca6a42f31d8e4563a0fa2d9e5d69b660a256397659196bd86737a0ce0af23c8d85c337d5bb94d92ce450e9ee103a9331b777317cdf598e1707c868b6799ff40aef38f4582a3a3bc3c1b642d995f336e446ea52efae65258365dc33594d2954544e192f839d5e02a1e3a78d612954541d3bc0af7d03cbe334322dcf7706086673d841ec32defd88d66d14452c2396868b7cc141515bf41f1f44e3bc4707bec5f20a28a852e6fd28a18f7247bf20a70c858b31ddf0f20a325f10c181e7d01852778e82916f83cf20a747ea2df54cf06329ddf9ac5c08f2ff0ca745cf6c7bbe8b6fc86e6771ac252f8fa0f7ea4121812a81e828fbbf37ef203f7fbb80d642eff01b2af7df7cd58ef35e49263b89))
(pk 8 33 0x3d2d75b5782a9a8ec56fd61848fa149ed420b312933ba8ec7ac6a01587ac4323c140bec93073acdc31eb36a680e6efd2b520eee6ac47cfbff986fd6ae31e1dd7bf1160b9e378d5378ee11acc963458edfa4309828252a11decf1eeffe431b9182a858476f91deaa6fcbe18eb0d51de6ff0b99182fd2d817c8c9a2a1ca3b82194cdee59669a97ed93d33d27ac5dc28c71455d9b0c24cf32904477e8c6d51f5f27b651dcfcda998cf8f3fad98fd89d43c93450b87f9e3f42eb6ee323bc25b646afe9b4a27b45b285d426b0f07ee5e7a411982a23b18eef96184b7ec2160ccdefb2c81c563b4d40586c27a1f83c047d61fe87ece3571dfe3bbe45f1d0605f59386c1f)))
(br 112
(br 166
(br 116
(pk 7 24 0x134aab17cb3addf5fa35aacb62ec49ec748d356fb01c1d499649de587b1d17d3e571f427317904a04c4ce7a5b51094bb522e9273a008e924d595d6f140236a4aa82c9a7b9765594df6670589774b7ad)
(pk 9 26 0x90465fe67058c88ef0ce983bf452e1be2f5b0deacffc7b0936cf4a8ff618b69ac9526447ba9df655acc6f6e4d7b51ed6c1048b0cb15707905124f20b2d926cf0396eaa3d9f82095c041ca3f475ed7c0e820938922c8a0833a7af90ce4e6d17d8f2c87d138927bb4733aa48b3204f23c8d86ade5eb8594a46bcb8a0c80c5a9d141fba379eeff4515e0967059261b139ffbab31a7ba2777d3497b52eb213695479597cbd9525d9d1755224e2a0a2f92416791ec1627dd17449ddff75c5d01454e8ee0b24cf69f1e42490af3fe51405451f62caa673f1e534643fff0584ecec497025c537a5b1d3e7284a4e553fcfc487a4a6425670662c6c1bda99e5b2999e5732fd07ee866c432ddfb1edfac2fb0b0fcb25d87eab0595c3662b79a2eddf167747e551d96c4e2ef6b3bdc9ac926b25568926bdd414d325a50241e028ff78aa50511e95015bbc5655db9a66f6cc134a8a277d9e42535fc70080e4bb534cce36015686c2c1afb77ff77cfc059fef701619ee9976a9229feab058904eef3aa4a31a9492a67f939d5fb75c5dbfdf625199e416496204fc83f128926c36c367ade2c1b7a67b0f743eb11e5d505ab8bd2a64fb45916bb9dd9))
(br 124
(pk 6 19 0x15c9c74565bca9bd8e7b2ca2d353bf2b76af6ee3b9aa68a0aeabbe0b2ecdc0b3f256298cb617f29541f)
(br 159
(pk 7 23 0x7e536765eeb258a8fcb3013dc3932e7465cd5df433eeb786ec6d3185e8a6de65b4e6eb18f0cddcf22a54da1d129899c3dfa0eab9820e9533ae8ec17a0ab74129f783adbc567da6c1d457d9d8a7351f783921375bc682ad5e6d3dbec6eddcf2570c9d6799f8f454d0f03ff53e6b0e8965)
(br 110
(pk 8 30 0x3d5a99a24afb96404356259f616c8bc0464bf2c96f9ee9c253b8be0ee48f41be0a489742a416181d64b0c645f5abececb74d96e6d17eee5f84a7b2a57d623a758e5b1259c5e5be787b761a6a857e9ecb73b88e2b1d8d61d1da54ebaa5edde2f74e8b7f1d92cf97e5bea8653af2f2832d3b74eb24b233ed46c67a55ac95925b6184a74b25f9999f1254f37fc950eb3e022b14f1cb75d04eccf6019d2c97f5219c9aca2436933c9ed3a62c92fc5e1e094dd44d6128094c9363b3e3b8af04d35b2df0c5e0974d34da2eed2ecfb66fb6ee5b34ffd5c33e9b5b1d866d7d80caa7463eb373fd3564ff01648bd344a950fdd)
(pk 8 27 0xfd602a7e890f458ec5957338bc568a4681f07eb0ccaa7c4fb09982724c27e5b2ddfac611afb12bfc05923b8bc9fdd19cc337236eebed1a1b24b24469b4088d19ca83fc1619ab2cd2bb233dd58045eefb24663f63d677c024fe0878c2ce0f4ac5833fdddf336d69a7ea945078ee252b8dc48929b6ecfbd1a612f6e2ac06575a94aa33ca14d3e015db13f433163e8d13769a69cb36a14f7fa0f3749f0cc3f67fd4faac558fccec602aa65e02ccc48bb927cbd9ba6ed78267df6ae07e5c31dc4d65fd3b295bdfe5b30f084f99d4e3f63d3a1b2caac67dd19ea5f611d4d9f28a2bfde97e178ccdde65887656391d)))))
(br 92
(br 162
(br 146
(pk 9 25 0x9fe6bcd19eb2c8ef7e9248d350a65b126aac250d45d7901e9306a224d769ae790117cd10b3a96674078cb9b77629d091dcf23701cf982d1c5935cba6e433e66d46e622d7c7621e18b2245946a52327906013a87799bd5844eacb622efd74e90a65ae9d4e4330795f253c8c7fc61b135e0cd77e96f85aa4abf2c17f1ed32c80847ee29734ff5d81cd73f31cba8545b66c10160d96a97d80fee2b0bc77b71e4c8d64ea4a08f0f0b697e6b60b5c3963b05353b268da720f147a06ff03807d67ea844aa52481893d7e0996d37fb380fcb176b26bc2d528a0599cc4a1fb368cc678a509eeb03e69b96b934c50a7a9a8bcbf15bcb1995de23f6382dfe254503c2311afda0b12aa4c7c518acb1d8425347640f0f740301dd5853fd23a295cd115b29c1297a6c7175686d2ec9e603059f82bc1a12858384c2689c68aca69aa85a66f639e809ccf7b46897b21ca730376b7769736b3e02f2dd4dcea0f46067b382309a31a3dae6a117891a2a17cee5d594dcd0a66244fc75de5abc8d346fca0f3b51)
(br 156
(pk 9 34 0x3cb010f3dd350ac2390a592573d3d9bdcdeacfd0ecc7a9a25d1ede88e685286255e68984cafb99988dabc6c03b50ccbe7e8cf4c03eafd1d9d59d34afa481f3a030cd8e1d3addc90a6aa5cac214b211c9b93db98ed86429de21e7cc8ae3e9b8ee190c9fbcdfe3b9f4f6c13459f17ccb2f3cb790bff70ea765167d950ac1436eedabee246252c0782363303fee7dc48dcd126f3110ce15b45ebfd8f6c9bc7ee1b771cb092154b1c382dfe8a6f8b1e3704c19d0f7821e345c98f5b4391c143158646d84a667ba4582954dafbac85cc770e4c1bc9bbb133e2217e984e08fd599d9cc7b307f4ee21dd5989fa76330cc778b7a22d90acdccdcb578f5ec8b323da19b5353054cc17f8ccee14094317db5642c70e14b247724b74ae78d3c8ccc4f68b463c847a8867b459e95dbac7428cc76567e8678212ccb0f26a3df681e1a70dcb5db2126f656bdd46ba746b8922f51ba6914fa04a7751b8fa3906be582dfe5d274047ded0d85f53fdc0781cf924ed3778df1da6c46b88eb)
(br 90
(pk 6 23 0x16d8976120d47763d14bf37f331129aec3610b0bb03befccc7c554b2c77b5822da298780637e6a27ab1fa283d9cb29d39a9c1e9307ea28a35c3d86797ddac08be1b)
(br 166
(br 126
(pk 7 28 0xafcde82d5dddc94b323bc57a6a533685267198a7166e41de677a72d8f3ae1b6b1f70c32d6512cbb91cb5e8b6423e9230a6b9d229ae48bc5af12a6a51733b30d3b8e0ff5ff8f60dbdc21c9e93b85bc72d8436331d986537a563d1792128ab6680ac23b458ef0f3911d8527b158dc1c6b199ed64c4a76b82fb5d8f61796161b035b)
(br 118
(pk 6 14 0xc05d4eb4a6d06a2e9b8764a1f4f67e0c8bd1f70c19fd378cdad86161f534de1e03e9476a59e4b33d1b05dec95f7fddafb0d4b4d6ee73d7b5bed8935312d9bdf6599ee1)
(pk 9 34 0x18f7552cf77fb4df6ca80ad648b6a3ea2b47192ecc5e25be52fcb22b5dda25058a5c20c08f560cf5ab3d821b11dec20f06c77debc196b3eaac8535f4f0501ba86a3642d2469c529c19259c7e993d17b2892de149ae9cb603126b8a0f2fa74430cd3b1d74c70d706c4a72518b6aa403050e5ae29d5748bf617d569d3dbfc92b2016b4155f08a93529b9853184a7d2df3689349033dbbe849b8a56502e6f2d0517da6315976bd5a2974f62965ec2722cabe67189b92416a2377832c80cfac22f78a9dfe5b3695f698deb4750105aec45f6b1de558937b8a2246b858b2922e8182d014dcf69d31dd4d582d7676fd99c6bc501d6bfe688b02599240e55bb4a2a912bfcceda82cba828cfb305fd5e0c6ef20cbaab5ebbc54b2eccec5fea521db0dad1456072d83faf922c2c74d17cf63635cf45ec783503b0b643b1b1b216c72cad817fe1d991e81dfac2eb8762f7eb09f405ddaf86cca64afb1d85890a9ae1876431d7e162cf275cc5840fac1b296162b3d097333c53f)))
(br 124
(pk 4 11 0xe622a717719a2b29b4b2d986c5f)
(br 126
(pk 9 28 0x3f4e5347796676a99eae2c91612f36b246c82cf65efd9a9b916f9ae21fe922c22f9b4f680a3214afc5fb0b799c0c8e46b85799ab612f095ec779427b53296b336a2dfa677a11d5685198860f1bcd0d8afd9b937bf4c6818fd756a790aeac2953793e67366c7ac38422adc9cdf78e1c21156f22b9b9133877cb5f571cfb4dce480caec9638ef805127082152962b829e716e4c78d32e84a5958dc80db2861779c3a2d8e1cb36ef331f6721cb39cd2119cf44aa6f60f26bf29bfdae14b658f0b25af9ecd10d95df6a11774209e467df704d3183a62bbd1ff37e86c779b4fd336386599e1c3052f04e5aea92ecdac33a1ec86a661a13dd52fd45070cffa332b965b369887429d0cf8265bbc259bd35305e8ac53071ae908974d3b13a0aa186d0147bd98ed84663bc3c333054c74546ea163b5d4e2f62a038e5bcc1efa321d9f80f9480ec71f8bcaf61eb03b6ba2ca2ff733939999560f2186e16c3035b)
(pk 7 29 0x1af0622fb9745755975827a852ecd731032db0aa44404dc0219498ed82d9a014cd9895cb67b7d9769c62495499c3529545941284b4e043ca759174a206d9b2bede437613043c1a9053cd395f308fbac0cf649c74e806294266304f2ce299dcf68a113f06b8bc0783d5f6ed304cc7f87e5215bda6370444849c1320179e60441ed6cb35c779b5af7ea6e1b0858be1b)))))))
(br 167
(br 173
(pk 8 23 0xbb620475eb07c628d4a17edd53ba793735786e8c08036e572da57a895dd2b8459f4208b587822364826ca1831190c2a1650decd79f6522c476e9f815079b595acccd623654c8b7463750a2c92336567c7e249a8aa52dc226e24ac8af9f165f74ab9107a9594186e2b83ea11cc8338a7e6b75034ab24d6646619a33cbd30ccfc0ef5d8935179e8cc1e509bee99f15d208bcf41f69844aac42a9f)
(br 124
(pk 5 12 0x5b538c2794aa11128cb04ae21b916506375092b9f)
(br 212
(pk 8 25 0x1f4ef4b309614b253529f3c0f6d178af7225b1c8640f08b9136bd951f8de0e29c9f7a08f6a94bf05a542f83458917ea7a11994e152547ba75b90c162c90c194fb52fd4a4ac589fa15713e6e2d81c4d0201a733f4260e78bf32a51b942c4cda28440e6094c6e33baf4073f19eb01d9e12cb6468f43c7b431a66dd67719716238fc5653a0b2a723420a8cc075703c187c573578ee5710dbc5f3d2ceddba330ef6afd37d9d759ecd672e74129f16f9ed1648b58ccfca52c8522fa9cd33bb595c53eafdd3aa9c440302d63f6af13208ae436eb770a8c43ba7c59dd4ab24dd6d015b9ba3)
(br 43
(pk 7 19 0x53b746e8c574f80b3e10d5cddf7472b7ed0cb679d1f6ae0e491f9f40447ba5511eb53844074f91a2eac8d3f6b2ec478e334b29dbb4a03e08161153965ba7b192fd82362a8bafba7c22a7ed08cfc05a303ee9c987e378a8379f3a9b94e2ceeab93a63f554b75fe37b382cc7fb974362434ecf846de41)
(pk 9 26 0x866a14aeeb3d34b60674e9a8acdecfb71916467753a0c535f92a0e1883e556f014cf07a68bbb57bec66557227b2fd426d6498ed4ed53852120f8b2683e940397c4aa54515d6534c433ba039d04a8becdad34f92a6e2c8676f07d621b04667b45b59f8d6b266c470545914b9102a2b2ba4cd76e121b8483375ecb79d0d8c5209f83d192a14a2cb34d4150521f72260ce964c416257f9fe47dd2db67b44fa48cdf966e8d9baae1b80a311bec9233d31af04ab940224a7deada6573167edc464ff501782461e27c9246243dd619f75d4ae6b4f839449d9a93a5e3d4e8782207f2d9e3334b93e8c4f891bb3520beeddc291dc22ea4f8481268a1ed1f5272833da9d1b022dd4e8c577da48514576e7dca1ea332846624ae528899f37009f43607a8486c45960ee877320cc883b844aa9a6d5b80d253e4e8184ab3ba25774089fd636920b7a6a120a838049ddd2ccce0f0ccfa5d0dadc02228c6e927b48c2f151267ddba0f451571e45cabcfb5124cbaea9a9f698ca9fd99829ab227f6a52c868c553bd1a236b03396c90ce2aee59e199de62c11673e6b8b1b44825d7280e19cad67ac167c669f3f613)))))
(br 172
(br 146
(pk 8 23 0x45d6c91982a904ae2380e74d6931e7f5cdbb9acf4dcbf5cdf74e06a2fbee223591a42726376c96f81bf4a7e603ddcd7152406cf653f1543c03059aed902ae369df6c33fdaf2a2979bb9b59514cb1578e46837462964a9ccbfa5f819faaec3739a1d9b5fa575108299d6c320a1a8b366c0c7957288ff3e0187a84d12ce094b307ee6ba94553701035cf8f2339a539244a0d4f4ceff4988e1cf2ba3b5eb067424c3d44c10e49b24b5c6eff1c9e1c50dc878ae433bca71133ff76505f43331b83b7)
(pk 9 32 0x2180f024306a517a5711c92c97edb818fd433b0f02326d648520a4ee5501a48d7111ebc8f54b1ea1acc7a0f95b7254aaae5ba70ee16c34597e591f81c10cfd3dcfdbb64f259bec3277a75095459eb0fabf2d9141d8667cfc32166b8be608998d67e4964279458cd9983c5dc5f6af3994ed5fe585f594028d766c66dddeac64c499f95f248445dc186bb6a2dec02bcc19b76a0104225917cf1af2c1925eac916eec93699cf74a1f9b4ef7d8cdaa8aa3afe38db14bb1282cfd064d8c9dc9adb73c49b58ef17e1435de81f9f4b10c7752de3409246d110d7117b19db86653bdb258695055f68b6af2cb5aba3002aa6f17f894fddde0c8d1fa97cc026534ae55a7167acf60b37aa58cb5d3a6a6fb7269f5865e33e12445ed4a3933de7d38eccf925f7d6552cbec7e0ab24a2c31981f042528835768be6b9ab3454201592d9e4aea9339058a557d97416494a81b3e6e1641e7a8d42792bb2152c776090c66495d580799ed865fe5))
(br 165
(pk 0 0 0x0)
(br 146
(pk 4 10 0x1aeea1655a699c9b1d95d6e85)
(br 201
(pk 0 0 0x0)
(br 187
(pk 7 20 0x374bc226b671bd2ada482775770c88bd16726f95084568b1dcf6c95776318c0f340c37eb572699bf586ca31add10f99da33dbe6bd920a913f766c46efd031d8eeaee8a924ab7872597b0d7397dce81152f58d7dd484d637033c9759c95ca6b2142aee5fa7e0fe746d18cf2f34f5a2d834eb6b7)
(pk 9 31 0x6cadd39c2936a7ea221b3c95caaddc0b625e039b8d7078bc0d4fba3f508dd078b198021ec601c3dec57598c672cae2f11c15648cdfa7be44d6723b050eb2bb682a7b399518eb4dd2b35c2b2859e6634dec91dc57924aa6d03b621e1df3ca6af3f167b21f836d99258f0fd65909544bbb4aed77b0484ed677457375ef4c2be7eb03e3b1776420d5b5078beed456b2ebec3f553c80ce8323fa2971e03ea3f19f72d902d454489de736231235bc3fd334d36731fbd9e4ea3f53b759c05b16eb59a69b33c051894fcca23bcdcb6fb259d765923326c25b4cde239674b15cda5635e750c3d9c80945dadd0e674259bc6fd905b5ca8c43b2bee8182c6b9ad65d462ce866ea45daad37554f27b013746b63798c363f1766ba42ad65034d2b934bc16a71f54b158ed0abf044487740221ee9a606950b1b80cae22d66b0718d5633046b5956c6b63058940d42337ea9caece0598f3f043db65ba794603eb359bb2a570c08e7989a2c9096ddc869532d0a4db3edd6bb7))))))))
(br 97
(br 167
(br 146
(pk 8 21 0x11a7efb97c57a7338bf3e9966b7439553783fcaa1d3142ebe7b497933ee63e9f69a6129a75c75d1bd53b475f295dba3f37566b27dbaa57d4a75cb25d3ede59f1fa4c2c993626fc24e7e54d3118a4c7fd4df893da3f058887f1412fd50e411e9655991c799d3465093a992fd84c3a334926babda650e81e1287f653b754afb7acfd2df73c964396557241490cd2becbf072654a578bf29705e3bf04492f16552f696f37a383ab707baa55b917edfaccc12fc5e8a9049a15253d71f9660894b4fd1c662f99cdc94b153459b797e161c95678e0a699c5e52858fdb5c5419a6ca6d3b44a571242889647b3ba54e8ef459b7facd92f1663f752cb780bd362378ea3)
(br 156
(pk 8 20 0x64b0cd0f76540d0ada9350f22f3cee5e8c98213854cc4313b1a712b835a1984e5e13ee8861e8508f3510e2c644307a2cd5248ad3517a69ede8e8550899c4e3937822c48633ea8c4322a3d61ebb55b4e539392bba465388867ad6f84e479415f53ab7b692aca1156e48229acf4a83a4e4a83c66cf3d54956674da715e2d9260eb6ee7c10f0449e79ea6a3bc6422c7983d4c13d67df775c433d2fa764b289)
(pk 9 26 0x579bc64da39044c14a832dbbeb59dc8cda5582bf271f8ef09c27393aec4369cb262ced0f8909b7e55345f4e1572a4ad2ceb8ab1f87dad35eee8ea8e8b5f75ddd9e3b8fbba721b07c958b2a9174e3266eeb254fd9c0af6fdd698bc275b3b4970e92a31bacda76f53ae4a87d14e5665089cbae8e57cf226a9c9e54e8e0c7975c0f9f8742c9525758a460b59b4647733caa8472a52a9ac9d1a37e1f368ee672ab3e1d03fba2f9e878670308ca95472a1ad0ff29dadd359882c36c71e419274cd67e31272a8327a6148ef3dad94a12ec6283234e9a6f0f8b3116507805e79b5925594b2fa513b59661df34ce2c9ca54dd622d998667e07c5f1631ca198e8c47e1d6f12262796fdba250d95f5462b86fe9c164733a69bf3f128fa1f823b7f4f4b9e6d6b138aeddcda3f11c9b199de05e48b3ca1fb7a36084f9f0b3ace41e5f89)))
(br 162
(br 179
(pk 8 25 0x1394ecefb2be311b1979858cf4b1f827b73d1129c7e57cf4579e4366b978558937a634a5baeea126c85b4cdf6e1b1fb912c830326c6966705a7ce6a58c5ae57ceb98d0a4ab03393ec63f0e1163de924afa942906de4fb2fb1ea72df06cfc310de3c45ae0c99e5eff77d30fd640a864fb4bc754319852edf93ae6fd0c2924c2feaedddd4e6eff0e7a35d565488822ea9f87eb7c35f75cb2338d89418ce390cd8846dc1997e3f3db24ce11e84f41e25ddda6d6572d9645e4e7689232d72b8c79868e99f996c7858a5670d9e9ebf09a70e5fbcb2ec4ac778b1e75cb2c6ee816f17dcb2dd1286c0bcb1419b17dcb7c7657c36dab2595e2f91f99c4e59ad)
(pk 8 29 0xe74b39966323bd16f939292dcf625eb6f9667257df455209e4b212a4a54e8a5fb986d6c762dddaf919b7f4b091910e84192f5f8b676644d32bc129a5fb1e390da85560967398028b7e2191096d1bbcd3e5b9b72994ca116edb97e2bd427d077a9c8612ff8d655beb64cb3398d4d41253a19bc4e326453b29444f663310dbd1eafc56dd07a246a9ca32fc47ccb2b60e7768614653dc824824672334d49f2fdebadcaef9090b0e415c9f32614a2ce43bea4337641645514c6c28dd32ea8b1fd2c39d915e48216ca6711eee1e9db29454860b11eee6e7e4851e8a5f4edc435d597eb023f53d6f0f))
(br 172
(br 179
(pk 7 22 0x55555294b06d34f895bf2df0d7a71113e5f045bb9385f6f31a37706ce1393f9f0af8a15e5f6e33c86d6332cc4aed7da7cab3913e17d4e2f456d4af96f96a5393846ddbf7d9a216c913e7e59)
(pk 9 30 0xde9aa963b9b973033d9f90cda323ea30796f9f294227d80fb72b83339acfc6b46baf49a4acf87d15e3db799134ba59339b97acf9bd92391f8fa52e238b454f83f3a3bd46a515e67192719fb71fca92a5e01e7b372d68deadc157adc65c263b9b4f6f4b73b2c87b7a3b4f8ebefdd52111a147a778961ea33f11bb95bf306bdb8fc8f2ac931a5bb2c3d7b055420f4a9b58abb91db390b16192f15f4e29c578f5369f76a69343d144ebf0a5d39bc722cc51d7736b651fa6cf68c57b3e5fa55660734b7c8ccb378a1b6a953789b32271da2c1e2317b7eb713a55cc850bc6696635168b4e3978a422bc7ace26cfa5fec84d8ef0f758ae0dbf528af6cb250cf695465fa2d9f5b09f2f9174ef907a2858b75708e9f1de855084ef68a6705877998d7592d8f56a1defc770efd627d0c36a7cfc4adbf30ef2185f27c186d6b9f9eca73b90552ac80bdf91c7b42956dc6bf31e43f3bcaa307e8c4e331911ddcc17d3ff2d68b94d97ddf6235513fccb51ddbf6b0448dbf7dcf6fb2abaa169c46ea4e1490c3c320b6b6fdda678bcf))
(pk 9 32 0x2b418c2c3d0f04cef9199182f633f2e8c61787b788c9c77305ba6585a2cf246ad96a6d2ad34ce330965fd395b426eb1e39338ce55941385b6fb25a84de6d1996612cab33a68e5955c21a34ab2ac9d7119b34e12cdecba62690c1e8c1798d6c0f66e554e257cb995a6a10c7745b6a7e230f7d5da670a8e52a3bbe45fdd234ebb7ecf836cfa2d64e617878311b9b759f1f99e9ce6734333e0887a62307b05a64e0581a2eb40f7307c86d360a572e7829159923942a350b284b7c81f2a19afc4e6595d4e9a9d74d8d7399b9460797b2be52aa7d652dcc7567e082a5d0b3a9766a1ae16bf11d39df73e75d2a65d655a699c9b42a7c390c4b2d73381f53af9603f9fa62b07b64ebb1ef90969ab29bd167614e08bc3a4128ab29876df37b27a9aa4342a327d9f31a12c5f6ee4da56dc37759f68c12ccc431119160ad8a5460c18cd346432356d140e978f0b2c6ab34d9c0fd3be42cd928552c636d33fdab614b83772257755ccef92fc2deb242cac7a9f044bcceb9836e4fbd19))))
(br 162
(br 114
(pk 5 11 0x39f57ca706fb89ca79a5d988fa311b09d340f744fc5)
(br 201
(br 70
(pk 7 21 0x53a4c912ec7d52926dc07b5b669cbb02590395f167744bb4c2cd92d3a7a91af9f3446bb4c7d2adbac7aa53e35c76cf89cbf37b0c0e246f9a231283d359f316c8fad319fb1e8f765e23b51)
(pk 9 30 0x6ee0a2fed846eb761919759f35b05896f5a9a3e86bf56ef61dd3d6986d6e6dc92c8ab41b3e5286af101aec6e01fb877b041ef106677feb135cd29c670a0318b7696f8778b2cc1079f266bd2d358685038ecf47aba5f91c3454ebbf5c6b94bc1698dc4e42aade23165bf535af7b8cf816b2e8cdf71b86647a978730427364080f7475d88dc62f778bc38fa3af358d0fd6be0ab5bc733b64a89342ccbb0268bec1a8dc9f64ba849fd11d4586f0e28839e47d12296d6c4666bfeda612bcba89cc39a737da313f0a6bd6fdc8670876256b2e9bcbf613e87d12890c83ea4ea31b74d18b78d9fa7a6f5126beef794305ae047da967d414bbd4bb344af8c1b727c665d83005aeb20a752ebc4b0d95849f02332beb7e8e07607666340e4f827ed444fadfee0d402064fbb40ec2c306afbaa73e53bd77681894bb7dcd03b67c776b024f8057e43378c9ec48b7a7fbb0864fac36081dd7568ea25858228855e9a68974f20d55a06c3371d6693813dbbc8dadf))
(br 221
(pk 7 19 0x28cd7457ddfa065711b11e46cfdf96087d323c8be1b4298628dec4caa2a9b701dcc94c22f97e5b7c86c4e8b3478711e13ec3cb7c1035096dccc360989666b94456a10792ee8b728a840916de5b7335c65821b5be7eb04b7ca2072da6b58ce7c3f7ae19aee6d6a1232fcc2a16f36449d44b82329f)
(pk 9 29 0x5917caed3190be0cba7db098f6b7df7651f45db11bd44366b0dc535e7c7a2ff0b58c8b0c6f2b11ccb07a14c32ec4ec544737a1456c3d45d7dc3727f5cfd236df67c1c3c3f5dd08c947dea9ba55ab475f0c8e962ed84ebbdc37855e3aef5fa1b959841d4435f0c8aed6c015b22d18ec0e3e8ac65e1f32b62cd0180bd159bcc6852032fb2dbb74c2638d48bed9266c126e52c6cdad6fd2d82396db2d3750a5cc56ca9a0f297840825d4186ca732fd463b1921deb1aef5fad94eb059f04a95ea1b5e8b60bc5ba3eb641e9d10fab0db86bbdf9023235dad97ec3601fb9762de946b87974afbedf77cbc4b7791b86dba0c5bb058505722dd4ea4df26d2ec65347d0d97d567da681e8dfac46f608c515ae60b36c55425f8d7d632fd1da7ca5a9eb4d62b7045beeb9669a9edb9b54225cb2d3092d8ead7030967a1259b64fd75cb2d315a3269bb08c98aa49d21))))
(br 160
(pk 0 0 0x0)
(br 177
(pk 7 25 0x268af1983d5aca0676b695cdd550d9369df6fbb3ee44c44e24b5c7ea90a75732774662b0fd6f9222bf6b29f6f67a8d9f1195d4ecf9ae3fd66e87d2c66d94c2ae28eb609e83e54dd7ee19526f1be6838b7dad9f4595cbf4ab2f3)
(br 167
(br 201
(pk 8 22 0xcd394e469f62148d36266199541848ee9b4af13c964c4aa3e8b25f18e567c0805566535891982a6f0dfdccbf617c9c7a3737848525589df6ae1b9349f74f5c37234140c241e252df013470daed944efb7b88e6196f88e5d034d0d6056fd386ca76e81bc394ff73754eaa608dd869f1964e0327f2f506fbac92ea0a23bee7dc4f9f0959a83c05834edd1996a3727ccb0608e9cf59f7871e1f746eed3c89c7d19db8d74e53891f42f879192e22edc1f1994f2a4f96fad8682b249a9f4363713adf1199207294ed1a90de8cbf26ccb609ebd70ce9cea9f6b3f)
(pk 9 35 0x254e239d56b513dcdde1b0633fad76377667e368f69d8268b29a6a2330f80c787dd53854d6953204a37556c529c5badf7db2bcbee3e8dc0ab953e8d0db4e8a6b4fa317df6288ab52aee7bbeeea66c79cafb2c83a582faac6c5589f5483cf80f6ba5b05426f67cf4f74512ee88c4a8b9203623cb598bee7e52cc6b464f56517c9d2114b4e53bc380d89bdaca2ad451b9746feacfbec1eae2ec4fa54f70792466091baa5189f0153eb0c9f807747bb7d2deb92e297a9bdb33d15d2c09ee5d894ba8afb7dcfbe984ab235f1d6df7787455241c374695cb775a75682df55ead33dd4a25060116495d44715a291a397f6fbab4460caeeb86c4681d5aed244ab75415baebb00b788e0f2ae7c2c812f882a94097e1b3dfae52b3c75e2bd7129bf7437094be6506c44e139b4fceacaad2313baa7b97e2b9bcecd03752bc758abdd021b2c91a337dc0ccf5bb040e198eeb75081d825931a82924fbd6b7c572f9bb929f3ec55d606fb8ce961ee8c971a68d92c36203e7c0212c9508ee233307852cf9d53e253583b0437155a21518acd6b7197d894f74eba9d419d566c14f96f35310de519fd535eb9389f0ccda8dacfcaf))
(br 159
(pk 5 18 0x254f4aed7a189dbbb250524becda9b1bb3e1fb5a55f3cd94f65fb0d828a00c0a30f)
(br 156
(pk 8 26 0x6bbf486a972de23ea297611bd21a6c7ab33da55f2368dc0286fbb3ea9458503f99eb94f0c0f61887ae96012bcfd0bef457b0df3b2011f4c8b511bf4b5618789d9f3c3be73c17c08ecabc11982afdc082499d726e965be06a53af81524c188e0a03a50ee014ed6594afbaec3be69dc9930464b36359e04f9d300a969d2f8d73dceb956d3129e5d49e9c51010faaa5daa42bf5a282af50d493429365d033c944e354ad3010c8ab9e7d1262e50bb3dc66f154b2a9b1a15594f23ea74ef9a11dd5528af937019445102033ebe4eaaa2ac501cd2a4d74a8cd94de3b9d35a4c635acdd6f86ea5a94f249a6a744a06326d9b4d9f2fa7c026b3b6cb3ea7c9)
(pk 8 27 0x3e54db7dbbb3c0716430a457b0d940fd4df6ead39eeead66f1ee78cf5dedf15e6b2f8a64a15e0626f6fd4a7cea76ebd901ec33da2d54770cd0caf9b592e627f59af0f5d537aa929ccbc4533e80ab5e4b9af84a3ea44d6cb9e65417778f5b3a59ae7451ddc64eb6d0635e8337b3cdac9653b9af6b33d366f6ee578b7f0c08af81ba9b4aa5d9f9943fd6d969bf476258a2df6527cae6d456bfb461dc644a635920f457dc065464eb2cb0cbb19323514952ec19547f341281a9d5264f5047433b846acaba31f97ecf9388c7798d6cd86f92d5fa0601e69511d926ec1))))))))))))
(br 101
(br 133
(br 162
(br 179
(br 146
(pk 7 25 0x10ca62be5af996f9299387067ef19974cd7052955cd34212ffe162da84b57b3b5b6471faf9ca7e377fdae36fa9d9a54ab30d1db2ef0980c94d78b82e71ed9aef435d75fedb026b35e29b675ed3933b5ebed9f1eb5dac2e36d0f2937)
(br 213
(pk 7 23 0x1f673da373b6b4dda5b84c76ee810e73e751b398e4ff270e4dcff1de961b9c38aefaf4854e4fa5b32486f74c3b3e53365cb3f8d63587be8d97febcaf37479ad7c92377db4d4b70986e0437ef86f9115e0509c3ffee897613d24bbecf8726ea73c86a1edbbc0594a7d4ea6ff23af3e3451f253dd172e902b779f8ff76bf505299eeea96c25b718fcbbbf)
(pk 9 29 0xfc73f97da9c6afbe3f0b39653155e156d9e42abd6f84c0b576134bd0fc65ae9f7da7454e7d79e2ed6bca6626f538496fe1cf14986b9f8be57c1abed5af176a4584f77780ab3f387709ff8b3a535e4a1fcfcb3021cb5d3b3f78c7f3d6bd1f7db08ec06286a83bef27cfb6b74809ae739f9fc3bd2dc6d66e36c25ad7f1fc0b0aa417eaabce586f4a52ffa84377f9d86e0584db7b2db293807fed9b3e62d36ee8297602caed05a3e6907617d96f7ef1078c69c9e4f9332cc4bb58eddf7aefee317755e6b199ec7f915652122f4bb169e1d94b560d48baf7f8fe163fedf482569af169ec9c16caff77d5c011294f647e0d4166f32ff4e5b096c5c0e443f9244af333989c90a929659e34e598d073b2ddc2973039aed78b5ec485af5336f666ba7610fde8689efeb647ed7b09a7fd666520df8ad866652b33d0150bbefe528d2dfa0142fafd92454e02376982af16b668a6ac395b77c8af47e7624c5adf976d301f52967e02073662cf67f8cd6c3f652d79ea99ffb54577c433706cf452e2e2d4fe1e0594c04b633169ae067ad3e61a20f6a8096f48d10df9922c24a151cfa8ddfe2f89da5bf0ba84270bc557dd)))
(br 187
(pk 8 29 0x1a3acfc928a4696c134a8db606ed3152c7b8f9c7ba6b9c6dd3d939ac274c3f43105463f7ebef7e45a102a125a199ec3c34518fc12645d1db6fd37fc6d324394695d049f808a5c6ad8d336336b52c4e6fd0cc51f0795dba1b7f07e8c727bc24d355a75a0136f48775a1b6eb6aa5a691aed0335cf76ee61a27b431a316e623bedfa2d0102ad564be52095ce7422456a67ca11edaba5f610dfc9c48b62d00893f0fe764316be542cf8b64f5a4dc2043342e5d996fb2bb24c6eb37)
(br 99
(pk 7 21 0x77c4b5b9c29212ccc6846e70b168fbfa415095cf6639d85ae58fe0e1d90d169a10a84666a9bc073971b9815219cb2d5b0cb46570a466a11f5f259b5e531c8b6de470b67f19abb81c8f85219ec3fc2fc8c691c3b531695daf2872cfd87)
(pk 9 26 0xaee25a60f3c51ff82596373d9cb618504eabc212cc3b73ba8ddaaf3d90d85b7d20a84ae72d92f641c91efec707214ca0e12634850a996428edacadc2610a9aee3f10af863e6159985cb1e252e37055b6e347cc69cb2cd876f02ac25a1c91cca75198ee1991d94ea768cea37e602ad1dd22dfc4585493039f8b5c6b6a127cb3015684ba90d6c850956f33983831e6b65a218ec7d13b74dddf457877f26b87716b7298b6fe61c1ee3fd03b16d84765df6c0adbe09fed5bfd2cca605543af7c9aea5c29fdab1cb091d5b984e374b798ef11c1e8b6127d6df221a99aeca1db0e08f3b612d2db1cafad5a0e56d18b6fe23eb6e6a171b583d95fa12c7070fc3becb8b3161768b48d11938a63bad22d6c530715b166be31ddd269d287f14ef905d225d4a69ad017f88d5ae6532bb4e388fed2952403a30795f23cf21b168fdafe4efa34d3b63fe949c276e8df84b60740a57c4902318cf993ec7a9fe16896b8d2b67f2d5b6ad11e139968c7ac49434511e4e169908ed6daf7463cf8b67b7c3a2b777cbf4c613969ad0ce75a56c581d84fc6f6b9bc2cd))))
(br 166
(br 187
(pk 9 30 0x3fd2dab44059083ea50db4c4e2387ffe1b88f851f0c681f5da942ab707b59a2a2572cde0dcc4fc935b9aea512bfcafa2b4c05ac366fc7358366c854fe96155acdc255c2e035e4cec0bc7ccb52857d26b4f9b8bb02a5f182574eeadcddad9476494511c0437bbc3720ab6d6ca33090dcec3602ffed0571fada95b215614ab66cf650dbfc4e2389752c822ad35b85dce3bad0c4dc0403fe1b1f8ef7e32cc54e020a89d4b35dccd25d9fa3e3b5d015e702ba5a65747cd2483ba2df32b5f23897616fd6ecf6b37079ba2384737656fc7e8aca4ba02ff27174ae33170dc71f5f3db4cba437f6fcde333b0e7a585ba273735c378fb4dbf0bb9c661a87f4e697353b58867e259b1bcbadb5296d5a60499b37c75295d95c6354c73f170bada3317d95882e1bcd67aa8f286a734a6d68d27e364d16f9fb64249d4b2b7b4031f35db87e49df9a4e73f69ff88fefc3fe45db6c7ed9b7ed21b1afbfd5ad312a283)
(br 219
(pk 6 14 0x76e78541896791f085dacedf93794cf13b3f922613befe3b0b8e41a7e0bb0bb41c3b5d)
(br 99
(pk 7 24 0x176175390dcd4b5b45b1c0c8e9ddee659a2d8e4775f7c892fe048beb126dc0c49719556e0de93c9ffbe377996b663443071f326281a04489bc21299663971996e134294fbb9f4cf3965b05faf9d8765b459960d313f049d7c5cd10d82fa67b718c7ab4b8cded90dccef85cd6cd9f87ebb0fc183802ea435b154a55b6b1fa3ed79a263a40c62afbf)
(pk 9 34 0x15db323976631f41f218c8748543eed4315b1fee86fcc4aff648ed4a1387adc36d61b89034c8bb9299ae32a6d1609dbf0abc3db20b01c9ab6ea8aae1b82a578254c07617515e6f0d16c2dcd61ebe470375b12d15cc1579d8aec2610af883bd784b3c4de0f35794edf1bd84c2792c5b78b483c3f12337326ab9bdaca612d970a1d8042a0f1bc9ca63e84c7c6b3764b29b744e3f1d86a26cdddbdcc12760d3b56da6376abc25833fda5af375c883d95bb936d7340ca659b9bf8d627128a3f0dde2123eb5e56f33566b847628a2b88e0e3fd209d33fc9715dd437238cd168a3fc39e03a94cb1f8b87f1db659edf9a759972407f13b4ee3157539e3ce4d6efa62aa6c1a6ee2f0a8fb8fe46f1155d9495e491f84337ca8ef239ba310779bb361ff887fbfd269ff0336f9ca5ea03a59fe4b8470b0ddda1a93456bb66e969bab9c0fbeb616c6784b329936e6755721a2d961a66ab5da2cc6db2b6073091ca61da6d16737f30b2ce5e480b5b016b1b9dbcc7c6f516dfcd7bb85b0d9a2d88e9278c5154860e3e1b4f76d8cd5ccb1f8149dad8b8031ff939))))
(pk 9 32 0x2cd2a3978a6ff895ebb655638fa8a170a55a01d3b3c771983d014b56fd4a4e1ce7cea1a4a83cf42e578b214f55a6eb12cd2b6e139d542862d679e8105f59ad6e0d2addac711c0c2956b6c07498edb03693711c0cf2492d50c292a9824badda42ef13d6d4c5f745014d10cfad66b374f808f839e815af6df096658428a9f0169f5713f2a2d5ba69e80a2c1b940dedc7b1f405d749759f7dd142e9de5985a2d3e61a70eff132b49eb58ee038203de8b94fbf138931ca66f6cb3c867adffc8e6f49a7d67de20b6fff4079352a76efd827b56934dfe42fa59f3491c0fdb05f24df8bec923c48b5430ef6098801542372cc72d784c9efb2bf4ae0e374f7e5341acf9891e271dd925995cd6cf3dc25333c3e06ae8b42383c1ae7827c854d6fe76fe8044b28ee3e01a15da6e9c8861f038731f01d685c6e1cebc26ee78729f2df729fdcc73dd7afd1d974256c9509650324d20b6ddf0b93ea72d94e4345b2be42e35f2eb991c66fd1d9f9820b878dd6e33623b6c9123ccb0558e852151f9aef8fbcc0fed7c91f6bb245b95298c75ab594865d63)))
(br 109
(br 123
(br 211
(pk 7 29 0x45cd02fd06a9507f1f52d5649139ee06a506a6b91e33d24ddb6fdac76b64aec9a4070448f7cdd5737407d20ee0a574c5b47c4b74700b7e6abb49282b4bf4f0e3b096488fe1a953e84e3b749ecf2b643738fdb65c81b052b5a47c6c9a47ab69cc147c0436126447d1b58cb7e1f)
(pk 9 25 0x24b2b84be1cd1cb34a83e35b74348caedb40ae8e5ca3e59ad9ba3b7ca960906a85cdd1c76f9852cc7d36758b6258381f9480d72cc8c623dbe81565823e3d381ea74a8749f20523adf48fb96695702a3623e041f1f91f470483d6e82a55ac4b32932d6627d9495fbe47cca65543b78419a05570541f6511cfc694c1a61951d81dacb7d138260835028d68d82956307d6b1d358929a55825988ca6e8fb2609dbbe042581c6b46d32e4b3479df5701ddc8099606ca276b0953a148ca759972b62696cc384b6c89f480966e7030da9c7edb4aa9582792e6b40a87dfc0ed1adced0224360f06d8cf0e5c9ae8f9ba69b7798d3870129abbe3ba3e09a5351fad00f0ea3478383e23e6ba3d259b6836c7c4fa774e7d7cdd2a8689c7eda1b0739ae40d824da139d284b1b546fe52a7c12f4c9ad2040db1b661f06f7e56ab90a256da7baca37d6dbbea10134b299a12d5a47c3e3f2d4c394dbf0d88feebee2d812a8fdb307df28b6fcb92194d8c5b4f843ddb7091f59615646d56df0966356824088e3e0e86824ec03426b89c7e5cb05ba0f99fd))
(br 179
(br 106
(pk 8 25 0x1c683a3b787c706b98e52a32c3679420ec15ac43e71f1bc055bd0cfe32cf6b23ec7ffba63890c7bad7d1c12ec6dfb29f86331e9cd73966588bdd055bc75bf6519f9254c394e91423ab716b7e653a47e852e4776527c2467f4e6d6cac97470f8055bf75ada476fd5b37ed6d20e90d1f31e05077fc4e5b1dc46eb20b877463c9650f0a7138fe763a95038c9db877425978cf907aebbe5289c92fd1a7ba4b9ba936cd955aefb1)
(br 236
(pk 8 22 0x16e768bdd093965cb5b0c6f07732014953b73a732ca7ad0ec0d9d9c8df58612e6a75697342539916d6e6632e147dcd5a624303e783e6ea5486c67371a2d95862d9990c249f76b66c70d89c770ee67f40b8e972a719989d1ffd2ac332c1f31bf992619503bbed2ca623f619944a3e6309c18a1bb5df4c6b7ee9bbccc741385c75fdfae65c8542182a1bebfab4663fb1b28e9af0c0e3790d17ba32fd29f3c1ff9)
(pk 9 26 0x16facad95771c9fccb364338e5d3c390caa6ce7972d9a541dd662c6348e83dadcc9f18f74ae63ebcd90b31c3531c303a8158d9586074642a3b1cc7d220ed68a7d7890de331f64a556e4fa9c3e36d9e4b9ae1255adf4726f31568381503ab5947f8409c6a89f7474d2e860f82e9f6de391fe32a8c7dd6b3709e9c696fa58b7bf074e45598e02b09240f75ac07b33ff7e037eb6a0761b667981464c3d1c077fdadbe9cc76e87cd786a53d48c607cf154498ed27fb106ea4dd3b9bbae3e01bffbadfb3c721b6cda49cc737ed36c1605ada9c1d06ca492a92ab7e3774731c9d74768ed68493247f746e7f5b85cb6c927d4eb9a5087fed935477066c449737b139964b8ff2b9cf69cb31ff4dab562d5cdbbbfee8df4fda91d1ab9e3d87a542399e5ab7719eee113f94ca1f3089619a47f3b67b28384eca49679554e4f81d86127f7e9ffa7bf0dc7ef3638bbb667f3f51f5303eeb290cba957cb18375a6db283d86c91b9bcfed993ef91d8ee574aa9cb6b9a1)))
(br 99
(br 211
(pk 7 18 0x39e951f093171d3c954b918d38fcd36bc3b0298464863f12cef8335e48aa76c1fb549c6bc5d1f2db9996a10335eebe163547417a51579484e6e8f1544fda3c8dd422753811a73f7e616b0bbb4471f23ff21f)
(pk 9 26 0x18ff223631d83e1deb7f62a3fc7d6e35c7cc6e590a0f073589603ca9d1c1dc732108637f3e63eb31af3b0b90c0e3307b49637a9c2a4784b354483b8609196b1d848b96d78423b1d429681b83e630396fa2e1b6b61c2e38b46372f2587ec386b1d15e8b3d96dfc64b21bfb5b0c66e70a2361d4ea118d861e0159aef83c8f7f0b893587cd5692c25adce5a4119659bf639e1cd1c5b9ab7d2cdaf0931a470fd6e1d231d58cdadc6d7e11858e0747f4d16615b6ef2141f5588daa05ebc644c2c3916cb3691e0d5708f485c8dd1ada3e11cc9b7845c8311efc5cdb8863613abb59946bd5d199612cd54aadc65b0879cdad95df3ab013fa7c6a85e9c06496fd6e489211f80a3e5ab58cb0e2d2140f55adc1adf8fcfe1fb197211e3ed62d05c25b7e0d57478c64606a73725a81bca2e3f1dc47acae06992df41c5bf21af0b3f80b4c0e378511cd217a38fe00a1724242b78cb6112c46b62d120361424ec5b2ec36da31e57c8d3cc3dc88423bb7e068c3f1b5cda518100db81c8fe118b0e98a1d2ae3181c86575bb0eb009386e621707a7c69a86144e0f0b808908e944e034e07cde5a6b07a9d2a0657508485cedcbcf))
(br 91
(br 211
(pk 8 23 0xb8b67f0faad5be88d6d227cca92a24cfa24a5a7c17d7891021243502a23891634752bfe236793e12537e80b2c17231dfc3e92e4474e8146e1db662d1b45dc5a42aabffc557edf217af8b60e2428536d680d5b3ff3db7ca6fd6ef6584b1b4150206a6587cad011383f4e7e56d2847e93480a84b94aa9c91aded35b6c865a9247e231d538c53ea547c6f856c1a6341dc90352395daf34f376922a7fa3c7c6b2c5b055fdf22bd08b7fa7332ddaa131b9e6964b219fca6db23ddaddcb4472a6be9c3a2a47648cdac5a3c3ad95f084e2ee076cd848f3f325da3f1d92a471051d25cfe66c3fd6cf06dad181d25d8596f934cd2d70d43f0e88f252af91f58522abdd)
(br 159
(pk 6 22 0x375940a8e8ee2731848cf5da364b2999fac8f18ae79dc299fcd2ac32143462a1259bf3c8ef934ad89ad467797637772f9458ed9edde576561c2922a3b5f1915be9a2ac22bfa7f)
(br 227
(pk 9 25 0xc22d811b9ce85923d87c0f537c9722da7c4f8903fb5a239872b848d7cad32455bbdf25346057fcf9953e69cc36e0ae3228c1eb6dd07dccb5772b71f8eac91529b6b58045a074345a9106aad1a4741aad922a6ef0f8a742957f9d8c213eeb5a3ecade25984c3d7c35ff5ac75fe2dd098706a23a15f392c0a86edad261caecadde535bb5922cb1cc6b83bbbfa7c6bb5fe955b5b86bbb7f48fd2230e9b85ac4fd12cad23b24b97c90ca6d6c6318f9dd1dc7c363bb2585d944e375b886ae4f8bb125c9869d5a23fba15ba576375b06a698d86e2e1269c2ca479bac23117b719673b7690171a2ecca364b8760f84278d2ec0597588286a23d7608777b09f836171fa3e09a52ec7d01614908e393571ffca32b51f2dcf16eddcf35d2a494290d42c91f8bb125a94cdd2d616518ffac635d6dacdd1fb1da63b5f5296cd71dc3)
(pk 9 29 0x2735d56b63307c2a6b3b08b5b7f2e41f7ce50ed8e3ffc9bb879f35dcbb1b56ce7ac367fb5c8f4828dda12cfe341fb5a35b3932d4d61f9e07b2b491e10cb1d6b2db0e1c28776e428ecb62100a8eaed7d429055ddac767876185096c907a3e6ba985bd2428efdd084fe09d6c6c3a615aadd5ccaf927d2aa1736b6194cd6feb76df649f2c28b7696d42e653482108ea3ee36342d9d87646c715e7b31a5a83ea77f16c7ead218cd16cae4490b770ba3e6f2d4474e5ca55cc2a1d996952d82bb7c5b1fa84b92496a1d6df732183bad5dd92c632f0ca624db83751c2897cf1d59aadbea1096b70eab86824b6c26f2d1b3768ed7cc3b0d92d52e27002be361491535dfe4789734ab8725384fcc36f9e1aa82a54779ea7096a535cb65312214b6139e6be0af8535600286922addea723d4212d92756d258c898ab1ac22a1d238157a41b1d5f7c8f6393e171b86e6227ed5b03c74551e783aae233f8b4498e65eef64b8524540ada53bcb97683da5f22436fa48a84e525d88e61c5b0a6b849786b7fd))))
(pk 9 25 0x4fbfdcf48b637832ecc69960f87a70e023ea335fac63865740a18d46054ca51ff0e3b8dd478689c467eada05d99fa7601108b75a6cebcfda118f5877fe3a29b0c48b65a23a73f40b9919ae371af9c693e123b1aa8f06ac3138ea9dfe62dd1683e641d1d825bf2587798d02b1637c227c470174707cc46e1b6fc4ed669dd2dab4ff13fa4c447ecdb637d0104b9ebc5b634e62134d694a1f019f518269c635a802628c3234e8b1381fd62331dd13e6f84ad16c9fca0f9e358b474762391bf4621d56ad9ac3e6116c1a840e5a90c673c1d97255011f5ba8b464319e600ee8faa11dbe4b9736b950474f8e61aa36fd92e71230edd39ac058467f3dd39b1ac90d83f85b202277c3b5e3b6fd92431dca66f7e91c07c263e823e1ddc3b5a88d6cd60e612d093bae6463a69131f39)))))
(br 97
(br 187
(br 51
(pk 8 26 0x31c5c23c7dcdb6230bb0849f86cdffdd42747066e96eddf935e1a91ea5271848c9c67b4ed5b06c7ca33f16addba2776b3e0db743c13bf11a6c7cddc22d55cc21fa3196e91cc3427ca6b187ea7e609da2a75b304fe3b67caeb76527d42a50796cb909dbe335ca58b5dfb1cc4d74d138c9bbfa63775eefadc36528791702dde36dbb40c3f0b939c6d78c9e4f7e6fe8427571f1b526bb4c741d0d8feb43c9aabce8e80adba56fcbb06ad345a0a4fbbe73b154b3ee6062d81ba391b6cc46c719684b0ca33f08de4a465af31b9874f75398eed71b6c64cd1cbb1fb4524123f6db998cbb52dae6d8b475addf41774b6e665a965d9c67e4d87f9ea93756f8e61338e69898e2e5bd6b3e04b70b86d52ae192a4763a631695d5ae74293)
(pk 9 26 0x3744e37d0c9fb3edfbec8b1b0ff482edf84b3ddf7da9c1f693b0741d1b5384b5ad82e7cefdba921dd081ba556955cdbf571aed57a9662dd67c4e57d5ad7a053dcf0e7c8b5ba5578d2db2ba36d0fd8d6e24cd777cafb5e71aa5b8c7427cf9b7f70dbc982f1f31539aee8e2d45a55ace30d43a633f0feb4ae0dba39aead7dcdff29111927cc23f90fde4c45f2e4d7235f76bc4e046eb447cb69566ba54fecf31aa73189b12c22d3f348d9ba6361737b490fd4b7dc468b8083ed7b75cf1d4a6ed0cd031429308e27f6cdbdd21a0577df6fb9f6a50624c07bb4e07f3f5231ae437704640c9cb93183e12cf98bee4fad449b5cc15498cde1232b7414b94d3167cd7020ebc9954d232a167cb91696f9b6b4f9036b6967cda479896f9c060e810698cc5a5ad52e34053459f11ad83e4f8c6aa1b01fdf7e0135fba5c95413f7508b6c611cc893c767c36069274716f4f3ed2947d919384b0935e6a0a548db9c174934d2dcdbf03d3))
(br 175
(pk 8 29 0x2c4f80b3e62cae676d4a4caa5cb74d3f17dc7e3e982a1191c9b4fe0d1f8ee5cb290dac9d34276e86c7e2e2570d69ce844e793311690c7e8b7226d2d5ac0b5737987dd2e404fe0a84a6c7ca15b142d38fb19828fb29f3ac3c173b092ddd32ecc38fdb232df86c0ddf02c07b41f46399a2650ad9248ee952d9421e19eb27c3dd3e23e136c19ba688cdccb9b739bbe9af8666b324e732d3c5fc0ce54f8fa2447c07c584fd5a1c9dbccbb2d987031fa31f22447fd7cc984e2455b1b5e8f864cd795ee67f5bb3e630d43f2d2b684276bbb66e9)
(br 193
(pk 9 28 0x17c779ce90a9afc96577c1f3bfcc4ffdc5b1cf39bf0bab4674ced0b60f4af6e1b7d0170a625cab42e276e986ddcd2ac684e39237369a55f72145c87b21cbc408fcfe3695cc6124da54b4c20f0d08d1f5093672d6fbe2574a849ba5bf20b4ae0b12d646c39e25763b283d6fa9577cca5a78890c849185f5e09e65bea427612c7d3e4ae0d12627248bab5ccda3930e6b8b4c3bacf86dda1d874aec26340d4a8540ab0e56f69ccb4e590b6e2363d334075195c254ac334b352d16f9e316d16f9036c874651f1e4cdd07a57b5f0fa476ca59935877393612471d7c9df2eab1cb527cb7061ec249214a2edc725ba5652099c388627a12874c1afbf6bd2a150261e300e92dfee538ba3e01ad1d8fd94c65c91f1deb1b7c9d8e3b010f68505d6b6ecaa16b359cebc01b732f8ca1570dbe4e7f2be82924afaf696d852060f32fe48f8d8b6392d1fc2ff735e17ad18d692c34170dbeee3653aa8606a750add5bf0e6ef7ccafba7c65024fb74fcd2160b897d31dc1)
(pk 8 22 0x348e83c46279a430745cad6345bca5c96616c7dccddfe40ec2eb4a81e1d61c55086159a2402a860f6b199670a7ba7034b65aab9e22944c29728b31b5db86bc49e4d5b0a06237b73b98fcaeef9874a9668f9d8a70a8ec2ead47df2d61990df72dea5acd61b033b127bf1f877068cc8e1d16b7dddcc0a9af8b13e937ff61da4815126bd5cadd335fdf05a8477046de085cda3e83e6dd395d6e4da54a1d93db28b463449184be3))))
(br 175
(br 91
(pk 9 29 0x8f4e94c51623dd0a4d12e45c7d7682f866b9a60e0b9874f2bee52c529dec271b67cd62d3f05c8e3e27c7ed68f32d69542d8c4f6f9618b9ae129f1987e20162c3f8faac3fad0ff08043c55ab55c56b28bad83fada5986285dd1a63f695ad7460fa8c46f4d735c7d86955095c1efb8682e33b70ca57ad6b0d96fa37c8916b82efed2ea11dcf612b727296addb34d2a7931ddf2db3d8ccd595cd1313d2a96d144e6b9169fdd0f45c66a147d72cfe91a45d1f2d5bab777d36c3d90b3ed623078fad60486c62311f23e7d460f2e49f6eb3efbe95b95f99ba17fb047024696a57da6620776a84d777caa61736af39ad9ecafa95a65507c2f5a692731c2e2fb4cab35c5a0f91eef8ed2447b64335e7cc71275ae44b507c86db3e759f87f2a642629507c5be6d64367d8c3f0342fad845a0a95d9f8f9afeccfb990caeb705fbe8fee87a63d2b937)
(br 85
(pk 8 22 0x693441a9544933e04ddba25c68e7ed7eb60926c20f316bc3fa92e54edd699a21b2b9abc7008fcae7872448f2a8cf8914c7e8eba35b7748cc86b7192d49f0354bee3f61539ecaed3df91f0b00b4deacb63f0f5a3a457f16b1984a9c4fe10973936d81c7e62da8357ab2da313ea70ead181ff423f10b3e46612c31f31c03948dba3f0594f85868f992548d868f96a8a82924041a989b984f112071555d867ac38152e56ed6a77c8ae3f094611837598b6cc9ad8d860cfc87e8c6f1f0dc3e6b092d8c55f4d745c3d6d9ba053f8ccc390c7a7e027699699a74ec114eaf851fad)
(pk 9 34 0xfe093d93e073e5bbf6cd2c45cd20f21a9d84251ef566eab63e6147c73f669f7cfbed34f3309bd1f6903733be8f321dab228b94bd549ff1c038bb4d147d6fc0dcdf6aa6961214ed745556dde0bb78abc71bf77c97d316fbf813e4d22ec24350926fb1e27a2e9f031edb8b717c31fc074faa87a9f121edb807769cdd54fab0ee07ad3ec8f8b89f7ae6b7d56990ffa77f820ae471f28f293e31478056f89f498bbbea1037ab5d0efe93eb74f4efb4b3e250db7464caf4b3541f456981802252d7b5baa587d3f415a65d0337122dd6ac244bac3a5b3022395f1286c86624fa0524a9c1f1f8973ea966ad15a606db551243530ebc82f8886fb1dd820f6b538352e8fcaa4e77c4e8f3e48f83fddef9d28a09d306d6a0d9388d4a9313fd7fc4d23f61191932b9a74e622ad3e69db11c0a8a01270ff04ddec225742e93e5ce912a9dac0314b534f745d6b323f7a348d3d7d89729547c2582cdb741cca233f0fd3ed334740addc30249cda02dd4593e78a311d876e69699a51e7d3290d4d28f89cb977d8627eddbadb06a6e2e0aa8f498c933fb5e693e83eb7356325d6090c664f8fda65713a9f7ef7)))
(br 181
(br 85
(br 220
(pk 8 23 0x1c13f2946c866efd8dcba3a7dca955f723e3d175c80d86c39aaf121ec5d3e0178a3e37463af812e43b3a172f460eeb490c7ecfb6a78d1d2a9182c657a25b7ef1319df9d68837048eb3ef4127e2f9874ecd01c4fad89fc3730fa9c6eb6ad25ced90c8d341f2ab9b2b7e0b452340edc3778eb213f366467a1f8ee6ef1d23450c47cc6d2ded8a4bcfa941be95515c671f18c8d72fb83a1607f820eceeca6813069c1fad)
(pk 9 32 0x2d95cd907e8dbf5b1e4083ed648a5674136f6d946caa7218d27b2e45c6eca4f90d4edfabb4c6c874c40d9156fd192e6c8130f98fbd9ca4ad019d05e54ca218e8cd2a633da2d6ce65b0750d16d92995f2105c3e6503eb7a23cae7b15f67c47aba7300c5b59ec86072e40d4e3b95542ad074cd2b82115eb0d0a2e0b2e81d6303e08083b3a06dfa55ac661e5b80916dadf83cc3ca7b11fdb58918c1ee6434d23568ee0f96c177b2b859bd634598903975f62e98d72d6ca338f80d01170751f3f3db64b97ddaf3562d7e8345cd9c3450d936625c90c1e6ba9149666097905c7f1f0fdec5c98a15168fe5167cc0dbadfbd04ca82f4e0f83cb569a6f46e6d3ad3583e0ed6f88451756b1da46fb20f2e88dbcf6e6c61885c741e3b90c6ee182f593e6c999cf24333f0cc194aae78d6fc1f50a9cf69509c110c36891ec7cf6371e6b4ae0f6fc86628c47b6a70360b9aa8c3b8db26ad82bab7dcaa7912e4dbc5ba0f54b7e0f838f60b86e697b460f19b28cdb658d2a4de37a3d25c85f105c2d4e3da9cb512e652e98921fc7caefbb746e060773556fd1e3298d825c81c09368a6adba015554b7e570786c8f34eabc1f9df9))
(br 91
(pk 9 28 0x574987453d7377df723c7600815463ad25ca843b09600517c8f69d69507c02b62e9a25b7e9727dc2b19aedc0a90b8e47bbe0f93edb5097268d2cc76b77dab371b3695b86c5ad6aef0a7d0726e61d155c5d0f23ef61b8ddb67ea1285b67d754b6c84f21fa7c1e1f75b5efb87f4e6ddb91a0464c374799f1fb493a3e571211aef9720f95dba6e276daa9acf6ca3d83a15120387cd68f9e86d8c16fc98c39fd3d090ab1fa32da28f41e2c8b2dab88f5cadf481a0ec2adc0efd3b0743e8345a070ef6feb077f52a5b3d89f0a8ab2d5a5ada2571e98d726e0682a336f5871706e1f8bbd05c482e7b731ba306d0b9fb0e1b733d9366f23c1c7a372beea9259f1f93837f665261cec7a5be57dd550b3eae3ef1845e90200a19943516d31d0fb6e6d9d801ca5187dc541aa84f71cfe9ad8d141f3499334a34132a1daa84605144e68bee1b45ad807be7cb6c760f8fa0d542fd072b91f3a1387e572151a842ee6828be11a0a3b6e553703bc5ad857b98c407e66e4d800aae1bad8f42f1f22d2c073e8ae8ff8a3509867a3bcf79552e3d61f48271b9f205f71f8e954f20f9ec66a1074b7cd9f0763a3ec5a95b73a47d72002b0cf917951dfd3a7ad)
(pk 9 33 0x4ab4c4ae7b0782d2a0154e9b7514763a1b3d8ee33692b93e064d98a55ac0e8f9ba5484b420a939ec669509d90ef6ac1f1361e69634148fefca7ef83a17825d0751e078d78eba466560fc837dc7692cc6ad1dc74d6ae2cc4962d1cbf47bf1356e321456fe927a407008be07854666302eb4dbf0a3b826ebd8732a07927860e81dbcdbef91209c2a31eef07cae6499a5424f65cb0c4a0b27f9cc9356ad7f8c1d4788c252ac6ec8b824e95b81d42577ab13b6ddf35f3a2ecb8d9481b0c45c16ac475a5d550d586dbf03639ce2fb247b8fec6d539ac8fe5f65d35eef3c69b38669b06dd5a0edb66eaa54b820239618b98394a9c17fb22fdd5a621d1c2ea7498afb471d8cdf70e79c927dfafb6afb7ab719a4b42ede082e85079b493864e1249d748f1d6501c6389437823ab76536654c6553c6b0cbaadef8168e8bb58ecd9f93c682eca334a91b3654eda9603ae95ba65530729d2455b9181c9b01c5d5be088e2dad1f52bbe2e357f60be512376281d8263219e34246afed86b75393ef66ea9d6ed6550947cd5f303097dfbd)))
(br 187
(br 120
(pk 5 21 0xf76b97fb4ddd7adcdd0f93ec2e8e629d06afbaa4d11f9ab2e86d4e57)
(br 79
(pk 8 26 0x568f68d1f6103b0a633773568c3bc900e77f45412f669c34a815368158bc22ef7c5c216df242577eb24a624dbc720f9ec854f8b9e1d2a22ebdd17cd7c8aaa2d7d582fc6a58ad3041c8cae696d01caa8aa780a53a055c9fa3312e2583a471f126d2efd280ec45dda3f45c5f23f140bdb8cb2b2127d2a7976a3e25a4651246ba6d524335a6254d3815d935158ed63b2498b6c05a627fb1bc241f5b955f6e3568e48e6eb496f14d595c1af303)
(br 91
(br 112
(pk 8 23 0x38e3e3f71a2dad5a02208ab783cd2039519a57269951baf623be52ac645db85cb5ed44add27c8f3d8f787a637d381fb77bdc7d9405ac1dc7df2e8ede47f8df75b93e3a1bf2be4151996c698b7b169ad8cb7c38503ba6490dd28369fa14aed682a95951b6a52b6edcefe9bee7cca83a0e2408eab8b0742a469a6b48b128f89db64f8ff085cd6b4c48a493e8fa0aa534f6c04c68158846d10b6b4c5166307d2a0ec098d85c66adf6571a2c75b4b94a5bc140e9f18aabbe09da3ba27d721551b493e1ddb37)
(br 172
(pk 6 19 0x77d55da8b3c988f489ffb9a5ae369f87ee4c9dc845bf7d2a5a9d88e288c3ced77e9cf231a3777c7ec2e7ac2ace93ec3946d651bc7cf91b9381)
(pk 9 41 0x328fda5aae62529bb4740a94af9e59f7ab2d45aa10ff5b0c6b348e8161936e68fa4cdb23d307c8b950151fbb912e434ab0cde053ea707fac1f169254ec3235cadc1f82a8f81c2624177402c2c32723cf668863b48e9a4b49b1ae7e16fe924d4a2f8ec5155b67c467facd36e3972a231aa760aa7c1f2849f6bc2048f16f89fc76899f5c8d70eed8b7d8edabd9b98e8f9aed591f1b0f99d0540fdc9d349fc511f37414664367c82a7cae1b31274d73f0eedcb9539a774f6698a48abee276daa86946d662a153a543a6b97205cd8635c7ed682adcd23a68974926e6ac1e69414ab24b1cd58fcba1b19a299bc235cc4f2d9924aa82adc1e1b19b48ff75b6468d9b4b9a84083c92dd2aa2b09a25d0d9ab24e3e1fb0fdc1d57075ec03a7df0d1c31ddcd943f3102a3a82b5798d6e6961f334c581a8b12a95b331731fe536636656f462d96a84d32a0cbc332cea31fe134bd827377ca2dabc5f2aa85851f3c86cf6634a8da7e2d43184b73acf98beeb7354ccdb1be987f4e3f7491ae6b4551f805562df47fb54e1d34e7c5befbeda94d2b9451395f23cd13561be3)))
(br 112
(pk 9 26 0xda9f235b37dc6dceb71b9b38fb04f87a737474dd0247cfbb684808b7e0283692eb7d94aac47d5625a9c905f7db3051a7e69048b9db538db5c93ea75579f91ac107e5cecc09c2612e0a37a520788da2ca1bae56e65155fa43ab7173ba1b3293af896cb1fa523315a5cade9484fc3bedacae62a72a4053e77c6ed1657c8cc25ab329458cc9f3f53b592a05f62e46d5a125a26cf6f48d5ab89f62e76d1ad73f7c704b8d8b7c128c9f2e5952a469f88c9f0945a554ef87168756c6eb736c5c91b4eabcd2cac14a875a2fb202d3b771cc670e18b4482ae4362eed30fc0c0ada9ba694055ca9cae4fadc1f06f5beefb09dde0d824da38e4b84b4cf26e7452ab4b6b4a0fd183353aae2d82a536f667b989b6932341d693706e8e28c5a21b76c1c0391bafa380757538fc3ab65384988dd2445d76e6cc6e5929db055d7c29344671f5d)
(pk 8 27 0x11f37515949b882a967e7931ba02beee8e8a62041beea44376eed4fb0f05f3f3440c4bbeb64fbb56ef90eb583c246ee8e80aa74535cd19d04b59259f037475386df77c91f3f450fe966ad544db7442aa9225b0eb751f9d2e4f266ba2b6f493a8a1dc277c368aae77cc437a631b292abee1a9159f0347915bab70ff583c1aba391e625769bb4d586cd1c703bccda073da2c5ac365069a6dc1d5bce83e3dc4798fe9eb8ea2be56e0ee195ca57c95ddb4b4647dfa36950748ba5826630c09df37148b931db3b69c2337c2fbd68c78aa75d)))))
(pk 8 24 0x487672c1a090f34c4965da84e8ae398c9b11b1a61c72658b476a313a48b8db475a6651f8098f48dad2aa2b4742a2b5a21d718b82e36079ba75da814464e1aa103975a67b0da2c6d0bee83f1f07415199ec9f12699ba4e17fb03c3a5a3962385575b03c72d19ed166326c72c36dc1de5a86a2c1e4f94dcc136ed783e0939368b5f24d8ccc65bd63191b595df32a77c4eeeadc1dd21ca3020172cdd7b7dc3107839a4dc256e2d4a8b83a1be393942464fa9c1e1beeed815ad02a39139988e3e0beb009fe1)))))))
(br 94
(br 185
(br 166
(br 127
(pk 8 25 0xc4bef7f189c360f030574db5e5f6c86c1f3a17d3af78b84ee364b3783c36cf0b8e5ebbaf9fc4bd290f797c4fc6e7948d997f7e1109c0dbf3dc8f695d3c4c494c71b5a4d2313f171383f8c5be36531c853f5f0445c37d2d79bf273297872b5f7bf3a94ae83f5d0634f39a4ddbf03539283f6bb5e35d3f3af4e63f138379b3b5a7ae47a0aca795690d4ee606df9886e4a272e934fd447a0665e7199bc72f4b7c6fa06cf28b9a74368b299fb7e8f9aec32b83c3e0194eae62d23f35a7cb2a237738722b5b5770e5cb3bfb22b9fd0e9d47c27a9df750ff8c9f26cb95689c225912b48f3afff)
(br 152
(pk 7 24 0x85d5adb7e84857df4d7128cd4a9043f272be06dd7d95dcc6e33c34a734213b4e774644a61c5bfc6d6c786da515df269f9743f277d9df45fa8e33f6bf7ef103e5106b3dd7da6257198717c7edfbc4567a1fa0a63f7e049add5c806b5af0bbec4fef)
(pk 9 28 0x1b5529eb1f4ab97237fbcf262a722811dc6e3dfc6ebba15e95b51b32b5b4a48af6e37b8cfc7bde8ad44a735784c5c7a72cb34526fbc178b2e4d79d3a991fe3e8f75eea3fe18af9ec84047e2fb2e601019f36e3bc064fbef2d29c60bf562755b889fe11e605f1eff63c505d7242944cfebba312e5cd4add9a5bb2bd01939b5056dba5ead9b8cc4f77e04bc2f56fdae013aeefbcf7b4ce878f6135ec6ead7de8bb4dcde24d5d245da4d76a886c0dbf1afa40b87e1f9a2ad75c60be38dc3f0e545ada7be61b4847987e2ee902678e74ddbd4ea7539d93de7bfab6a1b6fc0c7ba4b32e6745d18f6966f5d92c0d2b3aa884b3d71bc7fd6c010ba487d4d732cdda55bbe5d6db67a53a52c1422b6e94ba7d7d8300efc4e4522ffbbe5d40513b7e223f22b5c9a6e718f1027edb2e8dc4efb036ffde16c0492b752aea2bf5fed335c1a8fae36c98713e4336b4c05cc0c7eefa2a1cf7bffb4525bb4d58dc1e1baeb3ca622174e5660bce9050e49282a95aa6f009be9fc2337a89)))
(pk 8 32 0x5c1f5fdd54bd5fe4506019afb4f85c43a7618a6b71105bd5666b8b3aa9f04a707b5ca7dfbde24638356a685f3c27f0c860fab54206df8ee6e09017a27582cf1588eca06cf9edb56d8ccc54f6e3bb7e4e088260d036d2db9ed94d53fcccf54ecf89dadef3a826fb6fc48ac1eae0953a8afbb28fe374140bbefb13fef15fa8a622299f758f434f60f9af999e866bc36fc0c402849617e29efeb33ddfa1054f637e507c27c45af0cc5ef6fc1a1e3f9383832f502624226f1dd0ed5e090627d3af7bd0481b9ec8341f67a9cfc67cfcd7ef8f82e04d957278a14eb9e254eb5e47cac720fe2bd21ca1c17bd4eff2bee853069211cf561b281360a3e7ea74dfba027af3f57e04826f4c824577a4dbfd14772e42907b741f7e8cc85cf06a9c72b651))
(br 206
(br 127
(pk 9 27 0x6b7bc67eb03a932e18dc247a2eff4f9e407df94a22332e46405212172beb37271723f8f9ac7e1aa71e9fe54e7d2a2df76fd5a2f8444e093329c5cc353b3dbf06879864fed8572719824dd0c1207f0f2886484e4c1f736784759521b6bca2ff56b7e2f85c223319d36e54a746ee73fb777968292437d213a883e54878243b9b833b4d5a758e321b6d51f09619aad27fae7a952219ff6ead2736f48884facdfb109dd56e2b56924f20612dfe536d6e1b5698a4147cf22e1385c1eddca4b1b9974844af8cb75dfb65162fb9131f5849651fc84d93dc872b9c1ef16ee8291e9af7974a4b769454a09679bb5e0f8daca129addca4b7bdd52ebaeb3108dd623b662b07b6d4a2e654908a7c7f0f3c61b994eb494c6fa391e5cefea97a65ff1ec1f458f70c774d9bf8f9efad0bea247d0cf56f7bfc6eea8fe799eca4e31653472eb7e6130bba89c6e0ba6c7c29d607d9445bd2973f9989af42eca24fc276b033773f6fc3f03124eb770f33c2a67a1bad3a3)
(br 152
(pk 9 39 0x1b3cf193d45248926edf85ce454d87adfa2d158fa7fd661db2d35694c92fd3d548c7a4e737618ac9b070c6496fddf7583ca2fd158521a238e7ac1f16548e4f497c433bd420f811dcae1b6d818edead32688502f112e79fc56c30db18071c0352478c6f4a254baffbbe9abd0c1c9e8171aa77e3b8d6076618f3f6c08feafd85217c798ee017a436fcc8d6c66e45248ac5aefa1b6af07c77618b9ac7d6915a6bf452e1707d423bb772b8dc5a5cb0cbfba6fcdfe79f8cfdd0a87f28b9d340ead2ef31dd4273c37b1ac35cca63ff57f85cc67b6d83e3b83f28e79e661f938dfbaa8516323bca60f65138b42fac48dfb49fc2e828be092970699b020bf54b900e390adfe422191c56062707cf61b77d1dc8a37bdcdf8909bffa935645f7974dfbd9fe4e2eff44942f509c2feb9a7e1fed8a510d8cfe0d14beb642238bec377d3dac8cc7f0f2ba3)
(br 112
(pk 8 33 0xc337834da2755d174a69ed3e71ad9a33cb4bbbe9abc0b21312976c573b8ff945e348374a79461e6517dd53a8b6e126dccc128a621b198dd6ebf2944462db1986c1e4e07ae404938251db92466454f91a3b9fc05b33dd38468b16b045ed625860d53b6cfc0f016dee8c375515160fbfd3ada650232591dcf2c846dd6376309f026e995395d6e6b12093334bda2c6b72204639250507a341507dfa66c36da2b19089727b45adc66c662234fc9d28bfd14c4660f23729a4577b318cd949d49088062b664eb5ed48a6549f79a76c1e5c8bac44f8dadcd74e6b0bf286da4da0d58e4f8e4a67f289742dff7cd7f8ccc4fd187e5b91758fdb49f312af0c7974ea97bca259311bbfc049de837460f9e4f6313f608b5865fb6c4eb7ad)
(br 102
(pk 9 29 0x5f94aea7d7ea2c0d9ec17f6182fc0b8d86c176a6b953e7b13eae03dfb6c8a6503244f6d942aeade2cf3ebb4d72fd83fe1680f33ab77379ed161f758b4ae3ba75bf609780aa7c446603ee7ee945ac1a0e2f8c303dd2f377fc075ca74665d77d0926a332e42359ee0e3583f50549b16b04ead732979838665d9818fe5f20a8c233eae9cc48107dca2d4d6395c566bb5b05863dee88c440e1bc1c5e042fb06753e07dea05823b694d76ccf6d7bf45acf6098dbaa2c8422a97dcd78317a777e1e23d9e6e32d4bf4de2f8225e3fc4afd163b9cf5ab46edf98cb96e918cedc0201119ac486dcd6f8f1fefe5e09ee4457f0943d48b9f5660ed9ab0dd4681e2a85b33fb19c6b0f9848cc8ca4b1f81b2127c44d98fdee6ecd11d68fe0146dd3dc1a86cdd5c9c68cd349f6d8fd6efb9ae47ce93add4d373756ee7368dc8fdf8d7ed2a5745d517a091ee7adc1a94d3a5f95dcc1790ec376976ea85242533d1c890fa1a9ee9d4f8346e05e7da538d5b8fc66d998dce0d112e4d69ddd0d99)
(pk 8 29 0x1822f8c10395b56bc3eaa48d2353b151feb0fd6e4e13f97de7c399b9853aeb77789367ae746237f00eb2a799527a9f37e4e08dd67e5499769224952b9cca13f951a3b9edacfa3c5acfa5e27c8c3c033e9ed534e22a1d82ed3c975cfaf0bc9f1f8882d064e29d168c908ff95427a5fb045a53978cc47754f60fdf80fcf608bcbf13ef47a8ca76f2eedc4ff80c905abc667b3697e6f60a7c2203a7122f3ab9309cac07cc117a09d7fed9bde03dfb0c0e60cea6ab8ea2f6bee94e27119f54457034eb98fa6ead)))))
(br 213
(br 146
(br 156
(pk 7 29 0x3ab3cd70921da5147d33e94de327bb040f0f9566ab1fab4825bdfae6e335cf405147d199d1ecd288a25e32bdff1ec860abbebbe6bbf4f47ddd0a205fe5f0af3e28a7404638977fa9b8daca7b2fca2c1454eb747d17c586d2ee22756d8be55a945ca91926c2ecf2e516625133)
(br 126
(pk 6 31 0x7dda66db29d1bb91054b326c0e53c2cf80ef6432fcb61894c3c866bb7b047bfed317c72fd33e2c5e3d36bfcc0b87a88cc8719)
(pk 9 30 0x1727ac11b97e9639f6870fada5131ccc1f36deddf539cc479e2b1a59edab60619c36c97e5328b045e7e0ba9f3e1ec1a5f80e1cfd6ce4c668b61a9dfe0f76b6826034e8ffa5214567a07f6a774915e41f4667f319b0404c25147d4383eaae686ef7a8864269c139f570e4d9fa4bf29b05f633c88a91d55f485d20987014576d2e4c45e8df6cf90e3621518781512297ae1b2111b6ab88d726259b045e04aba75e97e2b83dec9233d5cdec124b6c0c216980945b25f9662f5b1ef910e42f8ddda7b46866ce7c235733e1f4e013289ec5f21a9cdac84b30a4f55c5ec12b3910f81e9a83e7a6d17a987d32fbc2013d2434d40466c3e14a2c110b9745dc3c2b9e83e621480925c8a2d1eeec37d809e7c1c57690db0d8234ab9e86f3c562f925f67b19b91a101ef7a30de8c130903e5d4d23ca9cfc20ab0698f554e19a8ba751bc3007eb35fb268498bd723cab63cf776b05f703b0b3dcde84841bd4c88e29840dda6ba0a47bee028a451f749d669780f753e8135101363c5ffe1b749a4322a29ad11b59b39300eda1f009f4f2322eb07fc46a6613d02606f79891eaf118cb083e8b1b0481c5f2fc04a22f7fa18bf2d999fe5)))
(br 126
(br 152
(pk 7 24 0x3239ea0d61b0bbed9b5e53c1102ff944a662d2f4eb1445510d9bfa97533cf7fe0d29bf5b377cf705af23dc661dbf0b91b0cf7379903e3c0e73f990c63d08becfc24d99f86cf8c6c4c30f03f7e6783b5e7bda76b0b0c851961ea7d)
(pk 9 29 0xebcf4b7ec85af28b3c1ef67349a9dea2dec8bc5666cc390e531ee182eae54efd19a6dc7bfe235bb0cc4a6e71622f4831447bea0eed1e8f4cf0446528e7646a48f299b4f4d91103b216cdbf30d0a7dd20125d34f4a7dc8af824db0c1a072e41f5bbde25ddf643b617aa5373e61bfdef3ae7b045e2e01f05bf2315da6156cff1f5af71a69d445df67cf5efed39bbe80990e936bb47b523eade74ff621e22aa46eeac15b0edff0fe62b0394db63921d16c3430340f2d98b1d08630b978973695d16a121d6e06ed1f4660728afccf378fa4dea9d5bb05bf29bb4bf7350d3817642065e437691e3ebfd86644336cda75025167cdb2898d67c7d0b9a2a0762bef087d4f62bdf651a16bd15864d7a07ea43ddb2f30f3c9a8ac43c7236fa8447eb71785cb329a6a2d38de288bc6d172b2d8e46cfde8b9e1cb3da70a2cd4a3636e903de8dbea6e33deb0ea47a873decf10f8eef8be4d9ef69d45f3a36fa96f7e8c124a4af3d1a854edb1964b2fccf8526cb654bd2cffcff29e0e1))
(br 166
(br 127
(pk 8 33 0x16f9c248f1bba3ec78c626e61321d8f033d8bb96fa69f80c8f9f938e33feaadc360efe7d2fb11fe74d1709c1e5d9d27429fc9a22a371ca9652e0552bedc648abd01f54787e701e3ea4fb2ca9c0c22492e9891fdfb98c45da58647a97af39c49e32eb4bdc57573d619360f32d20b5ee46a5057ae7b91ec85bba6bdeed24b8cda35edc13bf173f6ca1739d8b497dd4df8fcda438beb719a2c9b3d0bb3d95a4c5d7c6ed7984eb9e3326dd56bcb67a4e3de7ed335eb9d5ae39bd1eadadd4be334ac8a61aa883f0bcd13d69ce5b8e54b0d84bd26c27ed1e996784eb2d2a9ff)
(br 109
(pk 8 21 0x3868d22e157b36fdfe022457b731fb73c62e6c69fe7f88bdec333c5cac1be7a89dacfd9116ae7237ce81e5e1cb063f1645c242c88a685c7fa4d25995cd3a59722f9d01bfeefa180f9effcaea70790d3bbf61ad82e5d3237a6a10834c4862b7318e1a1c9a95f6c1a2bc0d9b94b915cc88a3b7db24d70c2b6349b0ac9617ad8569d17a2c877db911ddbc07ca2038f0afff7e30e6b028a66f120695cf67236b1d4e0206e44493b94e361b9fb48db86036fc1ad2c35706d6ec73f080407cd147e173145b7780d5d769cd5f3cb20d4a62be19cc4987398fcef1f)
(pk 8 24 0xf78b8fc65da1b1b94cfb0605cbf8dbf0fdc7a4cf0d31d142e9d4786ee3db088195d16320d5b8f4df4a9cc5bf13b6def0163b5c5d8f9341705f66116cbd768cb8d6e1b6fd3547c4e2f6955852c0979ab2e9bffb1b818358f52678390bb8c1b8f138fc921b7a54b9ae8c9874281b5d06b8c1a8ad4b5685cc44fa654ac98f2af4bb7fc61172743c6ed9731985eb62d9cb1d0a071906bde120b85e379d03fde06db6fc53e3ea46d97975afd254a6888b3fef51fe70cf0becc1e6bb8dcc3f5bf78c984bdda095739edc36dfa3eff696f0392717b3dead8f69ae9655a171fb0b1cd7456c9908ff487f356ee63751)))
(pk 8 32 0x1869d94b326d825b77c56397e9dca204c6a10d21c0ec3178485e8a19a73dbec0998d1fe66257013110483d4e8fb2a481fbf0ca04349cf21b1980f09c13cfb0b6d82efa622743d529abf49b679666b9ce5337a183c9b24b1efd6fc133ff0ba9ff82db12622770c5944125e17cd04c50bcfb4e4506d3413c3114bb8bfdf6501feae3087872bf59ec13127409ae06bcc04cc93b345eef9cf485f14ffad0134e9b9d51409bbe3222b903cc4c36d1dc5ccf3d84b2944c5149b3301e7976964293d8df3dbbb647d2fc66322f2e58edc17093f))))
(br 192
(br 166
(br 146
(pk 8 24 0x52f510ae88bdeebe7a2fb4daf4e8306e28c914495305310b89a2e04cb6f79bc64cbd47d4eeb3cb549b8ffa9188b8ca1f6db22a5c9aef78485fa8df1c3f9d43d34f4a2f79a73a5d06173105e28df77329449d04f662cdec9d026da5485d4addcda5c9ae62f794422377ff7cd783d16372ec150352817d9085b34d2eba84826750be194a9d4dd60beb36bd34f5179415bfb5b2917d54aa2359bad94b0fa0cb654fc3ff8ffa53d3d9feb65d11021117fc5145da76e56be9)
(br 154
(pk 8 25 0x1fe753a84ebbfe7a0cf661d993b787b64f612d78c9ae7a116782637e0f6c0ff784e366263fda2c09b78a75ef82f3f87bfd0ad3197e8e4f406726df891773c1ce17f80c49b5c6b68aefd493adf81377c5f4581c14a5458b8b90ae2c0dbba966bb7e117bd3a3cb170d0841f218fa05d6cf67a9dc2eddd00caf9e4729a7a8b2db74c694f6f7a7406837bcc4a27a09bec67cc172db9b22a3313b66e713a198bb7e6bb994beeeb)
(br 112
(pk 6 26 0x8422ddd14b6f2dabc4e2fa0a6dae4596e8be5b4da57f9ba1e3fd66dcc41f377beca6e8d8b3d9b6bded6791de8b)
(pk 9 35 0xfea07bad69a6ed28441a43b5f34dd2c2c70d984f42566da9d4eab6b900d724dd2098b95d0447a6d21ddfff35e28da2efb31edbac22e43cccd2ff0917c58b9ca2f8120f76f34d2e822099665c86dac5f3cb1fece6a203f840be2f99ae96be12f4ce9dfad2941787bfcf25906b66d5e3328ab40f11e61b3e82261ddf783e9bb3ad5e5bef7aa5e5babda6a5107cd204db23e83e6a84f30136edba413cb597267c58be6e6cdcc6d1b813fb3c86cc2b93ef578d7fd831b4cdac2597be8d5eb65d6d40e9ddf92086c1135edcb356a2bfc9c779d4b6514e9bf27021514ebaf9b32f8cbec2fd4a0a138dab4a9d7952220989dd9bcb73b2596cda8293bbf1234b8369b9d6ffe35dd59e5b6c9b50142f84e7ae304df6b91b9fca2ff03e389b5bbab3cdaff591b60c5ddf6513df301aa629fe7d37fac11ef9847d6bcf5b2d67f31e2bb5cceaa930ac8e7fcd92f9fe537e8e4ffbf187aa8eea187fc554945ef2e79a0a6e8a573834f7ba4dd2108f6a2d33ff37daa4ba61fa953b336609810bdbecdd5a751b17dbf13c7c751b1ffd774d76539fbc5f7d9ba9b1f638c89d5a7d9b8360985d7193b75a61119dfb1))))
(br 110
(pk 7 28 0x358bccb26d9e5d35c4aa96bc04d45173e57dc89e5fedb31368cd4e1b0784304cfecf068bc226a8acc5abd863b85c619abfd9ec10fb701bad4ec707d080981e51fd3ad78bd94da337fa9f7e7bcff1f)
(br 146
(pk 9 33 0xa9c704f0db64319975823239373643d4c4363a86c5fb719060bbc83e0beb2a7aa732b2df2a8404cc1170f16e27fcc7dd00dcc486d422b110cfbc136d783768444a68b542d653068ac1e7d0cb04f41e6d8bce82eb65b8fa21831cb2150b3cd76c96dac1e0fc53be619e8ff828b37bf47f5b1599f0a8bb9b455e79e45d34cf3ea84690fea6bdec04c1e7b95cc0f0667ccf8266e0d88838cf8fad9b996fbbef7a74b68414517dda247bae9ca2690b80983994f20c5784417079e4ac257575e54e39539e5484404c5d6c5483391e81dbccf3e82ea21f588a29b140780faf8480e85da84121e6ad360b59b43729b584b050c0783c32743e6b37ada6994667b369bcba5bcf3afb6f84b8a0696ce4d603ca0e036db2a8f51ce1b2cfab28be623e80e29459f3d16f1c09b75d50bffe1)
(pk 8 31 0x151b9e96d9e7b15b2bbe5e09323ab48cf7b6af37e66d7f9d708ee54a19ccbc243bc868b03e1e2b76d38be3d8a45ca07c6dca128a9a2fb5e5935dccf5827f17ce9448b5a14a866d26da7fd5a7db734b0eb03d896e2e015eac13db48cf6cdf84b6054526b9b7fe02bcf3c2b62ef85f1443c705f870cc3d61e08bd0ac860a9ed16d25367dbf07e3e61732e4866e5490ac106f36bdc6f7baa47cddbf399f5e27a2f08a74c8c4876e6422e07b6916395b8c9fca6d6e66117a7dd0b613a46deee14388fb2a747d750b96dfcd225adbf3107))))
(br 127
(pk 8 22 0x1341eb723c2e2fb4c4b286e171f8aca62d5086dc8b2a7c1f2d80e1bdbe199589ef71baa85722e49c1a2e4c8b98f81712df8249e9c8643893961b0841a36ad9b39e1be19da27659eca98f83ca721db8a7a9252746ee3dfb9ba85f328b8194c64cf8f90b8675dfb5eb70f8108f61bc6324387f95860379c1abd723d0ad97f39f7782fef07eca921b23c2e270ffde13836ef276dd4a257dcd2dce32705d1f3f3dc0c97274ca1a8b1fa99f6d23fa6c6d0f7304d387e6e368bd4bd07f344e1fced6a3)
(br 152
(pk 8 35 0x1d7233faf319abba14a1d9325f91ec737b8c5a0f26c2d5b1dcc3bc40e2b1d58dfdef0b7cc863307bd01ef1158ff3cb6f70b7f994c363bb491e7f71a2c7261cc44a2b6bcf4662fb3e439a75df816e7f5242ddc77159f47b16ca5c65c88ff0f744e121525d83dfcac23d8603d5b326c4f34eb5dc2ef4b9dcd37c42b63d527f1ddb24a214e5f5093786dcee36eed926cb6ad13f680f7f530eec399e25f7885cf322a408c8eee63f7a7521becc5afdfa31194dbf6cda6322b3d17da55a73fb096184735a47d3f398118c1d42cf89cdced4d51)
(br 112
(pk 8 36 0xa71980145892970fc3e68b64cbabd860f5b87f4e272cccac463df40fadb210cadba76a1ef299fa95e83ddf59084b6af2458da329f3e61b6c722f68b460f4f81e07e55c82f03b4936689ec3c467b78ecb913547a7717268b6b6d92db20fb57bec1c39c9a411dd18bc36b63d94ccc5a0383f3c2da33bc3d46b321c7a03861645b05a51181e2c6ef179f11adbc132123299f9b76e23efa33c1cb6f121d3ac84669f07f46f69c642f5fee8cda2c256ed9b912fd9f07c9f37)
(pk 9 29 0x5dc9f3f329189a7e8732e180596dd825fa2cc700e2d18dd82f797c27f2bd96f4a1dd9ee68a2d332748c3c6b80fdc6a8093893644fb601ad1780fa7d823b8d80627eca20d88b3e5cb7e13a047e3708a3dd32b913ed52734d1126f516fb47bbf33ccd9f1fbd816f9ac8a5f74ed463bc05947ec63aa34f87f00290ef16d53aad1f86d18efd93649f8b377043d45a3c316cc9677a2d90b64ee6ed087f635caa775f728a68eedb319ba9d4dea23df8076a231167ca55b18d72c11ba6b98cf6f1089e91f30be05359f6fcbc08e0a7c039ff74a6d7e189f04460e3faee81cab28a6b8da24dca6e93e1788b1db6d96423b895bf67c04f4dd5177de2fbb8fb43c11321198dc0f52bf00845bf1b8bc66cf97e3d68db89f0accf4e8bddf5f716c84cf4fa32fc770ac44a27d0e68f749b321ea7c04bf032dd3a1ec13293ed51ec44467e3767d428b0f43c5e9c383e88afda627d666987d9d8b03c085dcff986dfb42844b6a11ea74294583d7e2fb04f7909d4e7111fefc012df070f16114e1c7e66c8bdf9b41ecfb2addabd8277166c8477a2d826627484e8fbb5414d752bde7b60b6c8f17b7e8a242251a7))))))))
(br 185
(br 66
(br 127
(br 166
(br 109
(pk 7 16 0x1e594818f23f1729eb5f638d3faf297482e6d749ae57c0c9cca650f9951eb9274d5bfaca4868c9fbbbcde61c91571974ad25c3943becfec473a775e55b7e1e42b54ae5cb6c366bbbe6e4ad06ab13e1f6c8ba1e12a427fcf36c796bcd5939a5cfd4e03620bb9fb2a7c438e6b41ce927dc62535d8e29a34d137f6857372db07c92438310f95cfd58da3f3c8b843836fd5f51)
(pk 9 33 0x2c9267b7336bd79a112be4d83ea9740aab1773f3de11e36fc1ea70df340ff39aa57d8934946bebc5da52ca43fad26845928295dcc3aca2ee3ddf819aaf933fb293dcc5af56895e54a1b0c78cbe03ebb3afb39cde43772122fb58fc35c75c6ee5947ef19ad91939c17daede7f9d329cfadf6d53edc647ebc06d94aeb6e6ed4b30448ff3ae47a074ebc47e0d76f8da1266aebdc344e3559bcfe7bbd72366967a46beef1aa653f063da51fc0fe3620fc3a2f9bc1e7bb5f35b7c6f2be5717daaf16fc85067db119f79a4121b03699adb6ce7855bc4a6dbe393f675bbcba12d72becf6c8ca6c699b5a4e00c480d65a49de2791590e0d34a6ddf310d84fbf679fc72db122de2ee3c5de62ee3bd76cab44aa24d049c7a54a5e22e4be7ec728b644a9d6fc3657d4ad7b6df69f0c4940e8f675fca7fef0db1e6c95894876bf8c6bc9425f1d20478c9cc7bdf5a73989e55ad7bd723c6472530d8954a570f8121d15b6cf6f9e7539ceb91e9f9e2f71912e4d0fdeb3c567ba3c62110f83a9f13ed7e95d06a93bee3f3a38c2b25d23f655117))
(pk 8 32 0x2b9b89f627916a3e537c83c17121be1987cde23a08fdc1d2505d1f0d8adfd5a1bce98637df83d1d2d9aa6ba77590c5f28938fc7a2dbde3a14944bf4e90e68241f941b0746ea26b894cac477214353a13cd1f834a9360f972cf134ea2b8ba1db41f0304b598ef47cdfe526c9a1ef789f1d2db3cd5937c4eb0a2da546b4a9bb7ee1321be5b43f0f86c1ecac96186e1da10ff3c854acd19654ac37064af31edd400afe1bb7ae8d6ba8fb989f952566819360f9afee741c3f05c7477730dd360fbc53a1b32a7))
(br 133
(pk 9 35 0xd611edc3288feba45db62fa3e0a9ae273109da5e4af8ba2b2182b6e1b1c7a403b7bf033abb774d35a090ac12f5941e5b3545e29ef75099a008b8bedb344f21b6c91775a41505eb7be8c13ccd78221cf4dc753be9ca33a89719d6dcb7fd13e0ffb04bf8028c47bfefc039f119e34d2e33f8bbc868f55695f6d88c0bec9c4f925ac4e7f690af1cdc78b5f83ba3d1820abf45d217d9ab2e8acd50919bb727cd70335b04dc47737bcc1ad652dc50ac8572cb6fb0916bf59f2fcf668e9d4fe06ad0e56c1f27c1ae60f37eba3fab6dd9f2fcf5adf7a709fd6094690ce58eee6ba6e5921489c0ddc937a936628d15fa2b6c8b41f39ad9cce4e61a7c8f472e68dfcc73713ebf1ed3b05ba7e05d15947ead45b25ef37915e9d41bb23d4384a3735bb046efb951df4336ea5903731f9d7dee58b672ba127f08ec38bbda7a8d839e03bf4b25e3a6a0212cb31745cc38e4485cb092db24382e1a8d9e371f97e7d)
(br 109
(br 162
(pk 9 31 0xc703b0cc1d9fd6b651747d6568e6cbc69224d1c9fab6c164b63982dbdd095884ef1a04c788c4e7224397364b6c25be45aa1618c9173a3760d688cb6d74e096ca117951b6caea7ad171a64f9b58f07fea69aee37dbeedf8d7ad16cd33bf749a22f79bb8256b113aadd20c03a7c87d7c17373e4c7a57ddc6f7b05ba12c6e62430242e4b1ee9d42d50e75a2b1ece5b7d1b745a3961eebe32d6371ab424d16bc68ddfd6b12d6e5d092b69d3a8f6e9aa6ea7dcc1a86c8c0cc58f4eb0ff4daa707890a44d93e8725ae30391e8515add730781ff4ee70cf69d12ec9678d5095974b7d42cd1214ed770ac244bd78d99d15bb4d6f7cd35cc5c6c79871c98f72c4841e856cbe5421a371ba243cf8e3903e0b7862bfa8db7dac2400a0b98f5a0662a724705c6ca60838347ee0897814db6edbe98ff0e6c98a95e3c9d609c8d73a259874d0d1dfb829b0a1bae846138f3f58fc1aee1ab7eeca751efe0680f0ad7b640723013fce8c785b7d568230d191d259f8d30e075beb6fb296bc1abf42edd3fb6556735311e7f0939168bb8735)
(pk 9 28 0x2545c81c3e8142b2b59bd3a1ed301c3e69f7d5a6b5b13a2f351c9bf13a2262951de6ad87374b2994186eb4d3a607f296e8edd25d024d2695b6fa771c0adaadd6c9b93dadff5455e78d21972dbe5d07c361e77da7b62e9f3349a1f4d6a8fc36ca3ab397920fda586079b5a07f7423b0eb71fab63f655b9598fd916c1f9d2988534e756d6fb7ccfd7994da113c6972624fb65b7cae1e2e2dc0dd2021ed91ccd4d96df07cab7690c4bb1ed35681f0d1cb78c9428ac5dfd18b7824d03a6ab7609bc040dbf1f8ff947721b9a85fa873482724cfc2e7b1298776b5e1f90a2f94d39d6c82d8be95734db88fdfa3005185c446f6795c47cc644d3f6234f935ca8b2194cfe1cb856ac85d97196637d62d6098ed29aa7445b6a2cd2a32ddfc292352a376db0c574f96c5c4fb5889ac09a68611812d91e9aa779a1c48247ef96d95c1ba50540dbac97d9ec1eb76c8ac0782ed6fe9c47b1c872ba755dd82a17e99))
(br 165
(pk 0 0 0x0)
(br 61
(pk 7 34 0xe584edd077ed9ea72e5056dcd6ebbe6bbb5e20fb1ed31f86f3f7685de268e4896c084e062223e7fccca78d1bee01cd63b983f6e9a8df5adf8dc467df785fcd7f33c9485c321c37afcb6479aefd3d07)
(br 91
(br 125
(pk 8 29 0x7add23c2581a9c0204d58c8bc5a6e30953a2e3d65fd09ca40d00562a6980b454f9371c53be1723de1c17c781d1200506bc456fd39731df12173f1f5188d153e04b5fb1edc231763dd7c5ae602221bc7b94058f62ad6532e9871cabb8340d1ca87e46bee47818249dcc7d1e88be4f3c1fbd0f83a75f175b044054efb8fa3f1394c7a1a14a3ecae66ab4c1f67bf52bb7c37994fd9f172e422db1681bf48f2fd1f2d83bcdf7ad)
(pk 9 27 0x237f1776ab52afb7dcb91f8e5ebb1e40acfae5e2d60f71bf8be1fbc53a39234c98d5fd8f4083dbf83b6fb5bec72ef9d7c78fe224eb8d8671ca9724e0714addb117156cefb5ce313bed0a238a6acd71dcae066223ad329c3651f9fe3e4a915fc3afb972530693e453f1ea1d5a2290ee327de98922f17c3a31ee2208dbe920454fe3935d14f6d7b4c9df5cd5844915695d36cfbd6b5e2f81a3c0be977d4edd1f9880b59f43e91fcc172e5f29565755422d3f97efb9c63e9e8fc64b6b4c5d9f65007910a4aefb50baf8be4e01b76916eb08b78236f1d07da675db67a1beb4bf295e8b917f447ac8dfce3d8f8089cba4a6bcba85789a28f96c40a7f177dc74578de2c7c5074188d0e6bea9ae73a9a55cc9f538f4fbe911009f93a72230b95d9f2ebedda2747c0da58ede1ea1c948f16892296c7272c910e58f0bbd2454fe1ab8aba6d51e6fcf))
(pk 8 30 0x18f7bb9845f63eb4c54605fc4ba47bec2b8e8091e9567bec8c0c013e807043e8327c171f4fd2b3d46b7d90562e871190ede73ab798d62efb2367d8f0307db61b078fadab1d5a47a54b99d0049d0523cf6d321d159b60a3e0f98a2cae4f972011d3d8568d9ec31737b9b2b6ce7fb070596b8acf7dd42c321a9c0b294caedb7d93e068fb9891a38c747c09ecaee6fba9e286cb912b2b6c9f789e4c40da5f647ae87ddf80efc7becc4a10646ab4d96af490a2e439ecade669e78adb2e88ebdfcd71eb67de0d)))))))
(br 73
(br 162
(br 127
(pk 8 25 0xd2e7138daebb6d86062eb128937de1cf50344236f190bb2069b4c9a675fa2b1d1f5ad82739f8de988be478181e22ad6bc13d2bcb31079b7fc7aa21bc5fde25034a7d4e37f89422c7ba834ac73ff8180c489456db391ecf4134a2b0363c7be35be98f6a94a2e8f9f2de1fc5bf44af78ded6c55b3434b593a2d8f3cb8c496d9aea738bce8a22c97459138bbde57d4a5b60613a88aec5eba8216454a27e0bd69ba318867a4f6cf844679cd428352194cdb6b75f1717c72479661b031754417f782125217fcd6219cf5175a75e7ebae50a28cacdb35c0c7f3a75df85f09428886e173e6170c7a6f4d4d72da7422d61e9f)
(br 133
(pk 7 27 0x3f5d709b5ec778801442a9b5ee13c96ff488e4ba23b28015e2ff22e956cd1ead8f5ec5d484459bc604b8d74d512b746eff1cb0e09556b3325f3377cd5b7cf7ec873fa6b7e9f4429cadfa916691bb7eeab6532b3f43c0cdebde8a9f6fc6e2771e08484c398fe37aca5bbcd1c8f06a1bf54290baf7e86ed58bbe29a6c9f46cacf1c61db2e132b7f)
(br 109
(pk 8 24 0x349673e38dd6e7e35fe1abe7c123cb62d8c1c7e7316e83cc391ffa2d9ae6261cdec308bde370d1cf3a3ea9dff8f30cde5b2b16e2b64b085a69a808348f31369cb30ffaa76ea147d530a7158ee347d1297dbf53a17d93137b1e61f046ae147d214ba9dfe34c7a3cca549491958ffc13ae6d35661d3b92c81475cd1d948dba9aebd863e91e00afe215fa0f313f1ab74e869822253e3d92d6fad793553ed3b47fa9f5e9dc12156cd7a75ae3f95b4f8f2e8ba55a3c853e8da2da3fad427f084346f2b39)
(pk 9 28 0x3762812367f8cd5b6a0b8898be5ff34d1c9f23cb360bd12b98fa1a47d8a47b9cdbed581b7e45699d08ecb1c9d9a73ae824b32e80bd71298b048ad1c6e451353ba5bf48456599747fc6f4c38d1d826ad5af130e9163c60f891e130a3ec52e95f27c7a72dd034d7187de6452b0efca691eeb3c982ba06dd59987ff7f23ead0376bec7e27691c9ecc422c37323c2bff0d052cec51ca14c3b1e455d73569ccfdfc1adf8ba22c31bcd41ea3e25e7354f6fd76b991f3777816e11fffe35fe14b3768dd6fa72d560905d16d23f7d90a2477084eb93bac2ba563d190b94b3117feba1113a3e6b72c3f9aa8c251f139b8cb04b77ade18f379d4c4519b0245127b71bd1eb5403f642e4b1ed0abb8f43c23e38be2b650e355bb44ef5057338e2baa6ade23e914446f2bca42b0051beb7de1ece8ad9d271294dbf4d4ba02d7))))
(br 166
(br 127
(pk 9 26 0x1c6857b34a3a40dcc1e1ba18ef0d935e47181b9d3e57c7790c1e47b545f07c2ccd2bed6c7032189723de2ef975cffc7f88bc41f5291e2f90d875a1e9a2ff6bd16e441e28ebd21cf5528be1b6fd88c5ce9c24d6845ad72019cfbc03fd4185f27dcdbf07e99d03cd2e2cb4422312f95607788d1e7391432354edf95f3246f5824f1eb697906eda49b59e4861b571b46fb66936d283735cb326caf95daf3cb8def47d92b22e888365dc86df9dc1de9465c69d05224d5336efac84aaf24b91709b483270a7d41e469ec9b2ac6f9a257bc27db03f3a3fdb64fbf27c734dc96a39449198be510dc933c78c5f14dd544c797756e9349c9c79413b4aea9668c7be6bf78564dc7538ba0e4a699d3be5d5383e366928ed8b85c9ec9b679aa3727c3777deb92232af8f45ce3eaba7901febf3a7548a89d6aeb4569743f8f03eadf115f23f5a4b9c65f0ac8b5d6ca8872defbc79619393693fe2ef88f5d75f0887706e306bfe217fd4e0b7f498bd74747c4e68922177895f18a0a5c965f27b2bed3feda7896f9e42e489895f55784ea22acdfbbc621f0d76d530aafe130669c78e673ffd35a6923ffe36f7cd3f)
(br 152
(pk 8 23 0x2e934dc776bc36f1719e8ac2edd5b1c936efad931730217a7225b396c9b30a01e7ac39325bf9586e5cab90bd4c79287e3714e6393d6c9ab4d5d4dfce75dde1c88f35de30a2571a69eaac3753035249758e3b8ba7e173566ebf1a2571bc4567a9a1a7381486b9c4a2b03bf16ff4697f2dbab64af9e40464ebccde0d7ebb6b41fa2eb2cdcdfa00cdcf428ac0ce7f6ad75f78395b457181be592df6ebe2f8fd19972f92ba0add6d7a1455e82afd1926dbf07c09a7353f4f4494c9a1e3d718c8b6f8014474d4b36cbf75e2b9d)
(br 112
(pk 8 24 0x7f0af9cea0e0d3937f3ca4127d0a722dfab64723ef477e9e2b67555bde3cb1e5913924daca5d511dc1cadeb174f17945cf15c566e53811e257ba13e59573dede623fd681cb7fd9a3c4e49a6a8de5bd70a67fbc23e17a90aa239fc7644859b71bca2127f651de5cab808af050577f8bac7f073be8b2da2eedb45a49b6694f9cb13972365bfe917750e22dbbce8a377bceae5b6cb73a3a9b5c6d25d1275c362b2e4c4fce329cb7e68973f94c36349fb754e537b2456e00cd06a6ad4e5722f1893480a0ad32456e80a68bcb77dc6ad371edc64a1c9560d2991e1b12b1d449a515389436d27b5d6d86ec42b1fa7c719762bfc8bce49299c64a4886d6e4fb6cc75e0ada2de326d4272dc093e8281da47786d16ad23e6966db1fcebd)
(pk 9 26 0x73174e78a370ddc69133d34567a2217447b5fab675b71e8fc22599ab21c4ada9ae8b1bb6ddbba2d8f60f5d45988fc1a90ef13d1667b8fdf877a14fa2e46f3a2cc4e3f036eb9d34c79755ae775dc68a3e8ff1bf91ce9a59c5378cb7edabd0f7e49f7b0c8af69212990fd4f5ae18c58b1d47d636e1fcd4291ef5b232e77d922b72288b99bc7b9edb719aeed2e9b93635c1cb5c9f017b3ba4757fa6bc4d733cfa511de1ead1c90e459d1ef7f5ef78ea7e2f8954a2e8122cd3abc95c3f06229bdbb5e2e888d752e5137be06db75f786e4e77d6e3f13ce84e77d27edbf1d7e514b6064dadcaed78fa35e74d63f8b0e79b6c23e2d9e7f3d13b7ff675111647d36c87513722c7f8a2396c0de59a2271de6d9bd28397f07efef4515326d67a4b71d5210462fc9a5cd0526c4730e57ddf4d03539ac0c59149c8a6448aeb9cb37ea26bc77a02b1c65b52d8beefb2bd1fd663ae7e3d6bff89))))
(pk 9 34 0x3c7fad407ef5af5b7368fa17769d487c34f82243811455a2a11de016a96e7bc473e026337a529cb191026793d35ddf60bdefb03ca1ea7c3c4ab44f8d96e0f0db3d0cd24fb1017ea9f3219df89f3f1dc7a4283ee543b3c7204c6e9d31d3af44fc52df3e2ef33ec05ae21f7e2dde8889311f80999228cabeb0135b0b71b48a92ea2efb28917fc49fe7f19936ea873fca686df86f921b0b26fa4ae0d4a813312df0c7fac772d8193865153a512db5effdd0dd397ef58f86cee990269a9eb241f4507a69fd9e5b5c80f7f4d4de484cf9a755b3d33c137bd3a4ea2b3dd4ea3a817f1384fbaf78781ff63fab87f8a378263e89fea598feb97bc5ccf754e8138f992d9eb7ac3d171763e5b7bdfa1a05cf5fd5a1107d425bc1349354d9d3fbbe2509f7af60262245d91f5ef01e9fea1fcb9657bcf62e07c136b570d79b9e1fc5f047ab6e72a0e2296fef7690cd77d915d444471ee7c4f833e79886fe5befcea7e255a3d197eb3c567fc7288fa5b026dda7)))
(br 87
(br 162
(br 133
(pk 7 19 0x7bdfe29b89f1734aac3f5d031ff756e2e85cd702625537a1f811feb4f7f6bc47d05c7f3e8137bc5d1f5ef35f84c569f6684d6f3e9b85fe9d78ff14b653852ebfdf26ad77268e5335c5348937b516147730a4b847356c2eb763fa8f7bd7886f1764e66f078d55319139bf9e88c5dc6a17e8b66ed92b)
(br 127
(pk 8 24 0x1edcef135def2bed317dc647bec5d1ef5d7fbc48f466bb8c9ddcba8a2a792eb4d883df73de2c8fc53f7b4bd174fef16c9aa79850dab47964ed27f1284b5a9ab4d05719b9a7d45cadcff3bde5be57c0efa2a32275d8f196cbf50535c36ea6acb312ebc374d7986ef79c65d2bedb33fa4d2e3fb2989425ed0d83de9ae7bcfdf7157d45583cafbb5e2854d2f87a2e251be9864ffd3e1ac9deb9b6c1e3f2988fd96bde25b0935d1fc29cffa0795ab44aeb4e35e3f46f7bee4fb98955a6bfa8dc189aebed378b99e49fe717d9f33fc60abdf707818cb4bb4ead79d)
(pk 9 41 0xde453c392115e4b0fbb7c257f1614b7df6ad12e269f47fcc85fd2283b49632254b9d5be4d0286c4a68e599bbb212ef5820139e689740b94935bceb922ea85be7d9d0fa9dc7bc5fc172766a3c8536fbdf780970b354c72def75456479adef3db4b0c4af4b61ae321403b79fd0aca586d7a2bdf348f5d02156ffdfbcfe42e924668ff5a5981c9bfad92b5d7190dbb44af160b8d566b8379344a3f0a0d7f1565d355ba3f1de0d4598b25a3fac6f599ae322273aed971b1e3454455e7b12add35e91f5b197696e408abfe0ff809ff1f8dce5c563de33511f0d6511c90bde12d16125b64d39d329581c9d049be9aaee5ce894b643570cac1258964eedf00ad8c8375b85fd2dc47341a12ba1aa1e8fb2adf592cd237128cfe9f8d11a42ef9fa8512c699bba35f34259d586ee313aeadcfd428111c85322076caac9a2b47ffca71f28612a127d4e90a159515cd1f03e08853968c7e32dbeed3e674665be084b50a9eb4242c7b96ed4ecd46ef1aa566ef6e8ef829afe8e5896ed7c99225d19a9d0aa66cbf5dc8ef656df015be99b63dac25fe8fa2c1727dba6e8105c97429fb1485ff376df5c6fb2e94f8fc14d42b12ca773428ef45cd37486217e51cebff5)))
(br 166
(br 127
(pk 8 33 0x4f4a17d225dd1df66b9a21b529177289e55a250f24fd5df7bceb3a39c5f7da6bbfa5daf7a7c6931d7945c6f7bec157e973489d5aef8c9ec25a5dd53b9473a9597489436ea37d28bdefbdb35a15ce5d35d35df7fb4bab5944eab39ce76c8cb217195c9c9f755c8124e8657cfb6d988335975353a432beff03829a798d1175884ab2f790c699a92060abcf2739382e5f35cafb9825d35a6bea3d5c9a76cdc0619170f85dff76853277a9a82945ef129afea13b177c4d49414aeefb6bf4563b83e4ad6d386951678bef2e3193ff9c6e6906f791e73b10bbce2afde2e7f9fe276d1bb1edde47bde0734f7a99fe360bab6744397456063764b67a74a6e73ff534902a1cf46bf7cd4eb8fbe71975fe530aca7d50a759d33e3e65321f3f)
(br 133
(pk 7 18 0xb7d096bb7d355eae125bf887d9035cb31f1f2d9142e02f45df78f7743f6ac3ff17687e62069e8ba2d5a5b35dba35d4ddaf79d63e3d3725c42f50171895ba376cbb5a4126f439ef7a0d5560486df415794c4baaff23dc270a2b092cf7ad86f143960247eec7c7b7bdecd)
(br 109
(pk 8 24 0x5705daa0f1511d6c57b71df9a645da45e9cf0379d926783966d93e4aca60394ed21efe0bedf0ffa6749d7cb0d153456a2af30eb41f16fbedbe7ffd0cd9bcab19733541f11d0aaedbe485faed29e4b214776b2ccfe537682f3afd03b666a4d50e24b496909fc64475653fd2ebfc471cc47653370aed29cd4b67e80b964286a2dce9ac87d9215fb861fc90c29cb11db29d6f1ab064d55cd9013f7e46ef7db8bab3091322fd6ca6a95768de23aee78910a6f2b7f66b5ec96068d51917fc2ae9fb3a7f87a28b6cf0f86d3f02017e8ee6fdd33c36434827e35af5beb258c8a148e05d776f90a0d9a8323facf6df0786cab6bd860623a6a0ff696642ec81f096b2ea987eff1f)
(pk 8 31 0x29615fd35128b13ede59b640e0d1fcac1f77dfa8a0efa50f087ff3bfb5027d02e027da7164ba3fa6ebc8d0dadde8de7f85c3dda06327ae6c4b90a5177f733798ee8dd7f2cdb29abf45cb561b6bda4c49c4d7a46b9975ac9b298c92255baa47a029bcb93f07d64975df2ac1f754c5b6479bc5cdc1a48d9a5990db2d7bd5297262b78a0632e6696f53d68047f3f6b7d98b9b65358f81e5777259b96269f44a484fe0f47db27b9e6b86256c7c1e5d2b957349a27de7c9723f35ef413ef0d9341ab4e78fbd723dc6d26bce83220d7af78d15cf6df5b))))
(pk 9 38 0x7b58dc872890c771f802ed1beb3d67def4ea291a6bb6c6606321fa533ea29cbca04b07b4f53eee59664d853f976dcd5217596f824ebd2ead0a64324326d14644e588e8b35cb3609eff90a28fea6b584b4eb0443bd3f1ee7a7c26edcb79d7bc43a186fa402ab269991487ff7d818c938cf3395120103144a659b64de0612c47193962472c2af4fbbe374e85cfa3b8cd5a10efe4e626b28b8cfc563fe083e09957bd7e13e19db89fd29abecfe246f320f5703d9e573a80c7efb9f4bafb7bd14d26e33619662b0683f12fec11be5412aed6cf07d3ead31e63589d95cc4ab5b66b9d70de2ed0d8940cba9d2982e1a2b07d9e62099d47a09bfd723a87ee8063e3d5b009b54eb2aeab64051586c1069d47b60a7c1ed97f257997212ae7171be9dd3a9fe6a73bab5c09609ad803d51ffd1fdbc4dea7a04cd73a9166c7f3c1702e9f04c178a4a1bd3e03c67373d69ba9567fbc6f13eddea254d47e8a7d071d43db76099f576d93e53174144b981a147edd15944b604c327da7)))
(br 162
(br 127
(pk 7 25 0x69044dc1dcdcc36d8971dc5dfe6275076fc1eca07cea7c5b09270dc5d4f8b422d97306a9a9c12df86b64f666db625d35faf13d01b7e25ce4e25718689dfa41bfb730ef63def111450a6e2f9bf1bb54075a6939d74074d25568ba304bc4af8b53ae679036199)
(br 133
(pk 7 23 0xba5b85f78720c467d67dbf12b8c2e12ba9b88da2a2dacc7b6ed904a6fe8b65a16db28cde561b975c78229d1a84edd6c1719ebc4064a25dfbba6b2dbb425b2f13d60b7efb690b977fc1247d1827fe28ca5ffbbd4ba4f9e1c0c5f2984ebfc1093ff29ab77d355a3731eff3e91e1590bb2ea3bccd8dcd5a6a33fc4967f86d5a272ebd7f)
(br 109
(pk 8 27 0xc7a3f4c635a02ee4477c84b22db9a3b258d5489216bce7fe242ff5bbe58703534ac9b427fd39da2dedf1231fcf8263dfeba193b95b6b60be1d92cd1daf24674242e59421a46ff1ff0a077edbeb5f3507dfd4e84b23dbbdc6ff2ad3542b5fb27ea6abbb649164b429754ea63045bbad78c85d357c9bdac43a76ef1fa06b46ce0db8fa138927c562d86823cd090db92f923ef6d65745c2823b2b7568ad18470456a10b5e47b98b456a672577016988fe3c062b9a06b36120baeff98fd914c56d58e6ba079a8d9c7ce8568524436aeed960b6c2e273474ed680f3bd92dfa66c24c39753501c37f)
(pk 8 27 0x2fcfe68ead7ae7d033d6db64b61b71b7ecf98f628fb48040da639bfe90890c5a59ab467fc01ffea8d62d3457fcc7d771a4fa25bf1b9e96d747f87de77f478249ce74efea6a739ce8c175bbbeff7327c4f34220e5e25ab3e2bd92eb290a00c475ef47aba2469078223c8c1cd98f805ce5d0db4b29272be60894c12723cd5bec22e63e87d0ba305fbfba0bcd09c68e67deb1e2ef2d055091e4377c0e741b5bd68d5a6b150028976573bbead2eb9e18f5c66eff1400bd37cd6b83bc25e9df370311c504cb5f1f5cc7b3a61c7a22175e97ed151ce6f47e14d61a62c939048085c36b70689623378789fca2d95ab45bef))))
(br 166
(br 127
(pk 7 25 0xdb4f94e4e13e971c6c029a227d723ce4895df0193e6e6d17c9227f49ce4dac88627627582855939649f1b29eb45c8dc82d6a9de243f30e307a44a2207b489c9f369886fecf789df6256fc249f6de50a771a4e79336b1ead415c63b89668f2754f965d1c6e25d4e5d4d17)
(pk 9 34 0x19e73a6852fb375ec22adff1f46ee71439ffe28444bdf26eef3fe6ad2078680556531a6283c828ac0f15abbaab70ad255adfec8191574065b8bbec911294cae00c50322a7f489c179a1395c4417efb7e245693e2e6e3d83824baad2cc6e7fdbef37f049fff2ef9660715989f206ae738b1bb7802276c6ebf82e290956c7cefb4b5c1ba2e71c52ebd9a68e489371e397cc17ca37dba6adffbc0b315fcb63b817966891eed35c1a5312b5e1b05de4ab2be079f40c7bba1ba1b4b8077ead4d175ba3723def270fa270b8df6c0bbfb109e9d44730d3741a2c29662b37434d1cd56db7ed2d96fdccf6726a8ddef3ae10b4d8601aded03e1aad8fae36bc9a2b6f0d68feddbe3be644908eacd1d94842598ada725935df653792167a899ed59a41ffa15a6b0e06cd473a6adbdeba4387d242e701b8d0fad29319111cb68a0f28b3c259a695d1204e9530909a58f8a7fcd12599741a6ac0ed90014ba61cad5afe0904ae90fbbca701d6e47cd2ac6e24e3d4a4a71129c4856f27f87892c463a48a2b2ad3e6eed8b8ae1b6fda44a63da5bfed71be4c7836bc5b03315d1bbcf249aed7ed773f806b9219bac51e42b0e0b99fbaadff0b70b14edd98ff5))
(pk 9 37 0x22ba80b8d8f7fb24b28b2dba41649ffbf0b4fa4d9d3050dda6b8f5ef1f5c6ea91e6b90d3a6e01efb6c3e831912620d2df0c1f3a855ba9aedc6fa4d21e5b8b84a8a026d3d966d5e14b25ad6afb1eb54482e6417a71dc36c0dfc6443f545892cdda6b835827bfe61efd3e093f89f17113e4f5b2ea517f89f57031fe2e6f28b649704bf9ec1e0d07d5a3ba2f3c21fa96ed6325fb29f4329d5710ede4d83e21e69883e89a76781fef0c9bab799728f861f68738247b24567f21d354ecfebba03e2a3e5d77d353789735def2993a3f879bdfa0d3659e7f5be8af0c038f3b444d6afd40f47f289167a76688a2e8f9aaf7a6a3eafc35ec17f8ae727cab6fc4af7b3de934f4dc1c3766b29741a0e7aff288e56c75073abfbc4874eb8cb6ff1cb9c1a8b5382ecadf89c1e2413))))))
(br 192
(br 73
(br 116
(br 162
(pk 8 30 0x56a75fc8d7694c1a699af2cab699149dbadb05c44ad062ea2fd93a11ea935bceaf19ae05dae6fbc3fc52e85d88fe7d1c6929f4c389711d3ac169b0c68f14bb037541169170ad74d611bab67c596b7a6b2ea749c8b352743ebb74be535ad044ba197174a74bb2be69efb4dbf27537745d067788cb2d6dfb6c4e4d3ebb5bae32eb135c29ee992f02e45117a4d75baaad618ac65823ec28815759484fa603ed358bf748b5a478e5b05ab05db6cd73cb9df268abbe5e56c72ea3ec13af8b8c6b71fd455b581731159370d75ef6db8d4a5fa0915b5de865e1c59875a61f304cc13071e13f691e9a27c49b53563982f4e68b46a13061447f770b59bad2c76b6b8f41351)
(pk 9 28 0x7577cf4d730889b5f261323badc4af36104ccfb9809f6ba809b5cc841809b5a1986efadae4a234978fa2f9b47721d1632c35a752dc1317b3e51568d71152938c3a4c904cb6cfa1044ea3ebbe5d96d9f6eead37a75c60fb4e11dd43b634a1798eedd4e8fa8a2fbf4de21eb3b56cd6a2327f4f8d708835f3e09aebded31662ba9e43efd8eedf8a64e24690ac1345e121cfe5dbde511f5d4cf2e5d563c2909751f5165e6189c56c853a6d45ee9e5db99fdb568b985acba04df71f2284a8a8b77c09adc0fb3d0a5bc31380fb4fe027cc82eb47fa9e80d16691f77d14fa9d3a9df1e83316b04c7d07da6ba228889c480993e63bf13404fafa6ab23bdc67f1f45ed69d13b7ef56027b62f947486ef59d2ed08bcb13849bbe3eea066ea02edb4c75dd5c9a6c5bffb164bb1def49b28bb5e5e92dd88fac26b8132be796993a4ef79cc2b04c8f07ddaeab1cafb4ddf47c949b0575529cc197243ad1bbb113565cef2c4a7974ba50149bba6ee9bbe18e91107c597934a97597227e0a69db22fd8ba3))
(br 112
(br 146
(pk 8 25 0x1be9d4d204daa71e99cf14e72fb0e18ea8a6f2b39d759e55bc66a1987c12a20eeb7bd3a5b8098eb0cf2d8544f2f7bd079c3357a83ed66f3d323e8b91ef4cd7f916b21b2df396611cb6ab1568f1d74d1f7778ebfab6cc29748d8e4d648d19bc81b69a5d6459a6948b80512ee722f66d5e73b6b543bcd3af6a39d676c9a528d83e7a2252d3a029e5a94b23328a8cb59ae0a9aa7626bf79b2b946619751535fe517bf3e27749e4794d3c6b4b9aa1164bf47b4673b478a6f173c671fbcf7b8d8934fa355acb2db0d9d7d89a74dc6efbde0ff5304c38b1b5e9ec1e6b6f30c1340530589acfa3facc7bef1d07186c21dea9d3d7bcb6ffdd)
(br 126
(pk 7 21 0x115c63693a74d3a72eca74653275e93a360ee3877fdbbe52cd1e5bbe46a689da6283cf20fb21196b5c82b464a0974ef5529ebc5dfdb67c2ce776a22d3b583d9ecf9ad65b64563b3fa8cfcd2511a2a759fe319f79a4ab22f962df7aefbde4525de29ad67dceb213cb3f16179e28d8f3d0d8cbcbff)
(pk 9 35 0xc96ff6ef6424790e123ee918eb538f9e711a7d7d8bba02bbe25c0fba45dc755ada9c6d2877d38b20820265f34a3cf2c0eea25cba7acf07544640983b4e03f7d23d89e2d928ba39565bed991e04d3a322da93966159a58b1d35d50d87da7367141d3175cf4e304c63dd74d459d1ff050dbec10452c525c69a527188895a82bbeeabfc226963b5791744e0e86cab6ccdca541e72c778b7fcb2d83a635ba43bc454e9d414644b380511e4d1d1e4453a27f78511e5fee34d3e8dabd966828cc957bee5af8c4ef1e4b3ac4a46e93e1fcb22e41139a6950148b1b7bd0e450395613a35f6efb6a25095283afeea8136537b8dd465bb88ea5f914a907e4726366252e0f40509354b60e96725b505f3bdf625d20f967c88a779d0503fdea72cdb436a9c6d728c39f486de247845017e5c62539d8a94b97bf6cf7e7c7bc75df0776c7383d9e33276976cc8f21fe5b5648e736b6a07fc86f9aea55b67deff2763db3a711e43b6518fa59a2cf97389dc6db60966a512bcbd21f5a4f1c713bde25d9f2e9ef6f04bf5c1196253bab0422f7a75df22f3e7ab6264874362752b3fa4278af36e5691b29fd3a1f)))
(br 110
(pk 9 34 0x52f578b666ef9a9a8bdb56380f4b8f5c948be2c98ffa3369b30357db6d311fd8fb06a55cb3e2740371a1d4eb1c499abbbcc5ac13085f6d346dddb6cfd393b5a690188c6ac1cd756b40547dbf67cdb1b04da623ad609fec5f7ce1f3d477b6680a7b73b6adb11e368cb37d98a3e03d25aab4129af2027ada6cfb0544179bfa5ea52e969b3e623fc8f5d69b3edb517dbf94a2941f54d608889ad28f8cd2320262212cac152a3e751d6390fe58ead28c46224a368223a8fb1c7fb4a3ad3c92a4b14dde1c9eab5a6fb21de20331c96684bb68cdfcea2a3ed636e7c36f2fde71b05e236bff5e7fae5faddecf0769534db126bb6af79efc704bd1b7d4ba9b3ad229d2afd7acf21d86c20f093ff65618ac4790d753aad0da3296029ff9f1e5ff88837a46b8af14bf199e14a6afd3d198bbb4bbe5b32c90c23a36561b6cc2333a6d5c85d4da9d660efbc13b72754e112e6845101a748f63a841d7f06b0c1d814067273c530e3e1592e2541990bd6fa9db9e17bd147c4dfb5c9d739640d4a5b2451f71a2cd39d349bc62f37895da0d19ffdd)
(br 127
(pk 8 33 0x18ad8c84b9b0daf369aa0f9641ecf53984d949568c7763a0ab729c635a3212c36cc0f1d18929459e2ee7b796981ea70defdfe01efd75c64154e4997437df1441ecf310d5952c8ef0ef120ed08ee0d878cc4ff31ae03ad2cc1e1b461cdae8d840cc7fc7fa96ebf38f45695f27fec888c5e4314664529628709436adb7d208b7fac23ed158650ee3f796e4294f3ad2c315e6f7190ef123cbb84649b3d17d9e074d0db5ae59f)
(br 91
(pk 6 24 0x4688f2b0d9e3107378104c2872b4567b7f62fb19926c3179fc47739531f7403a308a7cca1e3156856fe5103c7c8fbe4b2c308a554b1b14684fba54ecf972066bbde9d)
(br 109
(br 172
(pk 6 17 0xd38643b08bc2257cfa088335cd7823ceccd3b62eb073c9df78f2f4b5b0544d63bd82e7fb34efc7c833be47addda22597bdbf6ba7)
(br 146
(pk 8 29 0x1fd9e8a6ad3a67cd58f462b75f6b618070f2beebed50bbff4ec14e8ad4f352967295045661b3ff0406c4ffd57b779afd981f949df2766aab26a6facad784df87c9d43b4ca21da8ced07d2e33e9847dc7274cbde15a7453d2d6c721c296fcd7dd00d8784da59b28c9ffba65945fa7f21c721490cd71f5efb72158472c10da29744a6d1f4d36273856d5837825d34e749aed9b74b1e4e8c5a704e3c79ae5286da466f237eb12e12fdac7375566d9f7af9ac221b7bfbe60a8843c1ff1d)
(br 126
(pk 8 24 0x52d42658341d28e3c1c8e97958c8bc1a72cde331914ba841ef78ef31471dac3bd86fe63d6cca4c9d2d7a2b5b1cd7a3294a547b1c74d61d6bce82f2b08caf0b583dafff00da5ccd78b07be4b97bf3c7f2db0c1ed633bf074649dc28a679596c1f28873ff0a63bb51447b569d25c0eb5f3a35996171f6b4dbf33d871af8659649fe3e30c8f396659ae567f7e8e4c35291e0f9aedbc781d854898f6d36fecc7ad81a4b8a5e3d0bfe3571f620f65f84b919a051cb2135c86c701b79b61f192899614bf4fee687)
(pk 9 32 0x44af053519966cac33107c618d92bcef075aa32259a2cadef34cebb4771c9bc66779962f69975c6efa0296486f2d4ef7a949134ceb1c1fc129def07d15a41ac921a6a6d288bcff5d1f58669ca9d32c5e1b7428fea7cf21c9d0883994ca5ecf327d83d5b2a1c81e56ffbdea577ca36e1f74ead1d9d07cda0690ddf7e9f50a4383a0ea167a57993a2f5b3be6152c45ce73c2a2db6f9079dff781f53efc078ed37d83b3a65730eac93ac2612f31ea23720c645faed2170cade6952db3ced0f6d994fe9d2d8ef6783d0a366d5b748f2efabe2dc36d995f1288b9df280aed45a953aba01d691e167088857ccfe15c296d0518f111260685ad16de4957f6efd26bdda1e16fbe4b8e656e73f8fa0f6db8daf42ff9dbef2eb12940d6eca6f43a32745683c2cf089ec4aa536a858223ca34ceb3dfcca8739b4e1887f78c80f19e1219ae8b3d83eca5d0e62b99191e3261cf32cda08ff9fd86fd21edd722e83bda0fba6745da1d9e5ceb0faad7bcb90386675831f))))
(pk 8 40 0x1d1786be95ab3aecf0af63d9f5bb04d1c6ad4a0c2fad6ba58f614cf076283cc381c72ca58f09429f5daf12e7480fb667e3a3e056e72b2f67a853526dac25846d9542e9089f41125cd31f77cb96db3e1ced28d84fab7179df68edb0db3fba5582b429e9643645d32dbaa498951b9fec62dd57c42a34f81bc78335e63823230c2b782514564d852ad0bf2a1ddbfe47c356e71121cb927cd382cfbbf14ab0681b4df7c6030197263eb6960f9e50573aec1ca7c1df4b1286c1291afb8cafbe43ff3f15b662ebb6aef888cb04de38d08f3a3e5c976badf9ae0627d308e96c699f5e4ab46234f9cfb67a078ae5543a4d36ff66f56dde6bbbe23ad74712e5da9657d4ecf81bedbaa2f785ec7719ae6f3d9d)))))))
(br 87
(br 116
(pk 9 28 0x1a51d6b5b762a15da4fb6a6f034e84becd269c53dff634819e5aa596d9f41f0fe950ea4d425b67a0a24e75b6cf81d69153f35c66b8bb09fecc5744ab5bee681a85df53537a9496ebaea91e55bf4b6256d9aee35c87b94d483a34cff821fc770c772db3d2a2deb21f746490f0ae40af4d2acf2d8bbeea307418488ef337430f769593a69f08d87743acf0969a257c3ed88c9f0f8c28a4e475bd42331596eadddaf7a75d56d9166a052ac86066b972e31f5f65f1cf75d50335c7d7d8fec4db1d1183856b5cd46dbd236d3ee6fb21a0ad9a2baaea24adcf95af544db76e939c9c860682bcb2acd7322bf6f53505c4fb3274f69af32be0ee7cd7bbbbe34ac9891ee32bea933e57d753e13877aa3669fd32883bd4257bddacf6425b47cf2a12181a95d6b454ac85c4e5f05fa923d344a2711e33d542e70bae45c87c13)
(br 112
(br 146
(pk 9 37 0x1dd7b8cc592db6e9cb32da65d8fe09e1a14537ad661987829d330ac3e3d7b2fc9b074c83dc1db6f1ee11ff3cb60ea8bfc7f6b2d857820f6167bfca21a33fcb0545582632d716459fd850e61944fe617a04e5475c330d163b343dc29b4e3d86efc32dd28da6f6ca7456fe1b3abc8cfd906dfc5664b3fecccf792cbd88d9a0265fd281469727ad4e53c14b9269e7578f26669529e45f07ca25ced90507fbca7074da3319e73cbfd358a307d2acc13f50e7ad53c97fa5b625c47cd1c99fe9a474825b69acbbe3314ba5b633b7126b533d8705538727a44705d63d2d4b212cd28f2fd4ed6efbf8929437e090e52cd7bd02b54fe2fa2bbe2eb16d82b3febc4b3060ae30fe3ad6f4d7a66ccf21f33cd6fec140aead2edb3c6b248c1f950701335877e0a95fcde7a9d317bca2a76db8dff9f)
(br 126
(pk 7 23 0x2566bc50a6bf04a7c79b41a0f9e8f73c6f5b3ae183f0976fd289fc13e09ebbee326b866d8e4daf7abb3aaac5dbace897097ff788f5ae6944741d8b3a88af4ab63d34eb9e6cb7877a6bf945d70ef52587b7a3d95874a2e343dd9853243e1eb93d62cb48b38fff1ece9ffe28cb73247b45b936b46c84b6c14384e7fcd3f9579f)
(pk 9 26 0xc9597ff3d683c7f8b2b54d5b1636b16cdf6d39a2ea34a52ee52aad4a5e584e9a45ac8fe5d61b13d8df846562d96a8d50f0ef791cb52bc4b3428529d123a3695b163cb9d895ab31b36277956fb74734e983a8d77c597c9452a6d1de8509c9efa26b1f79376c10f16332cc3a2b3253af49b84dc8d50fd2f7a559e5b904793f86aa17661f4e22db7347934fca9465b63a1f5b6da5292ea717ddf1b0c50a1b4e9755ac3038ec151b059f14ebf7be69383c64d6441b68e09de5bbb4d56e8ea51aaa721d5a47e5900b0514aa779d98add2125a92682b4d015ef1e5652b922cb68beef8b7d5aa771ed91427a70794db65dcf93588c4e8e53a361292c9d163223ca4d9526e194e5bed5ec96d8cca2242736875aa0265f0ef67cc534a255b21698b2d564b6f49d4f245d23e8cb6c09bde9d4ad6f3db94e31366d28532cd1d77c7a7f8a03a1c793beb1ddcb601c746c8b9d367ef06c4e95a70749b4f05460f09f2167d83ac7fe911eb53ae4461f)))
(br 109
(br 100
(pk 7 17 0x1aa057f586a584b3f66a4396d9ed653379596dda619d34e9a966ea1c09b3d185643ff87d3f58774ab1573a6112c09869acddc106bbe0304cb36796c248703a3efe0af75159ec15090ecad6e632795c80cd3dd6dbb4fe077f813096973191bd0e3fe0ca8cfdd51)
(br 154
(pk 7 25 0x184dfbaa931e7f1be83f822cd44ba296323873cddd61fc9c49af37b3fde3ce3c9512d92d420deeb070adf5b7d94b5e1d4d32c0312fe6d35dae749a7f4ead9522704c0279e643ef7c469519730db04099fc1b5bad19e67eeaa709fdcc644624099b4f6d69f)
(br 102
(pk 8 29 0x6efb703d1b09bc0e56325b678561a5137696797a66eaac6e9195bf8563633f5e32d99cb2ac1ad328bfd6fb619ed2dcdbe3f42ad545adf746fa5b61b3c240e338230eed09142be73db3c4e7976b24da9dad08caf30d4ced0d0384a741ea10770466149d5d3087f6796dcc798bad0d8bb87d4ee9734bae88f72db68ccf616ddbcd268cc0c6590b66e60d60a84b604d0e34b8ea94870788f983bd7db3d636b2160b3cd3dd09195b81b9ca87d01512f28b3a90faa621dfdacc3ba76b5ca5c30fa0e0ef7f67b0b0d2ad6ca8aff2d9b4ffa907a334d3a099ba097f514f9bacf61a6ac956bf5ccc304d1f2d90ed6b9)
(pk 8 23 0x138fa0fa0d83847febcc1c2cf3fc27c28c9a031d07f0cb76cf9f7452f0b0cffc133d83528a0fc2984271b5d01f6e88c9f09aee37ea2fbda69ae10d834cb3fb5e27c3b6efd35c1f9d0a7825d4d307088f3d426ebf83ecb1f1188c464f9e9507ccb7e944fe82b0d6c2710f74fe873fc15dba3d3a618db4c4a439441f04c9a2e564b6451b4141293eccf2129e76eb48f9bac31d07ca24988ffc8756a84b695e62e4f204c4e6446a9307de6d718fa5107d1f454155a9a0e0ea752a850a2ebe3bd0ed99747fcf508ba3a739ac14e8341449cc7928a7fbe10fba9d60a0ae64feb))))
(br 124
(pk 7 31 0x186e74d7f06a2c9b378f50e72d0a613f8f64f9427f79761390f3ce78151a9cd2b616ed29323db2c36517c36d9a304c61b75c9876c1f00e4604c9e541d57c04de4d3df2573e7f88f08323e7fe66799173829d)
(br 123
(pk 6 22 0x4d06836f5bbd8f0bb065f464391e57da623ef836ba23fb11eb4d67c2bc4e64e73d1d04c6fc2650f9a7747d)
(pk 9 30 0x53809a68349cd50eb3d4e4352dc6d912e0ee3c7fe7fe1ffef0d187d0707c378ea893e06847db7a51b6486c37de7b5874a6e70fa0e5b72c3495a30ea9c4e12e30fade0f93e53c203584dffe643ef68234dd26f01b6ccb2be3303a7cd36efd539f4b2c32d8578740ec323db2530960d04c1f1bba321875f25303bbeb767cb953bec1f6ebf5865b45d3147999e6614321acfaff7f396d9196cd0567c498bbec30dea384b68712a29c75209ae43718ee6d6546cf9ffac5dddcdb26f66098d7fb013d30131b2e41641bfe098ce79f69baf50895e82183a620d3537a353b5a293b3e5cb7439c9fef4c1f5b9449f7371b1fef35f825d8b906f48c806376e9a9e5af2be232734e49a758ffccd2da17f3e1d07c1e3d0193b5874079f1ea7ccf72d94b5f4e2e4db3d693f8be35cc983f4b33eaf8d22eae419ff55e27ca5a7652c25c95f67c5f0492ef2d660ee83a0ee08ca55e22b6127165ba82b986cba4fb696c29dd75d091d59cb078be4f84e4b86d84567b1ff49e3ba69ca47bb206f6b8d1826d3e0cfe3eb3ed62743ff8e61d21ccfc217d3e1227f2ff9bbb7c3e83dbbf48676caf8f75e5345c783607df07a0e9c56c790e7fe7a9))))))
(br 146
(br 112
(pk 8 26 0x3d298f5bf053552e6d059368b4d45a5b26a4d5eeb357b087dfa079a7a88e9af782c1af96ee78f50e0387413074c8597a243cbea5932cd542856098eb3cc1123550e05e7c1b9a03ae9fbba0eb8d3043e3feb365ee19b6a23da70fe0f071afd2d33149837abc4bbaa06f49e6281b7f0380e78d0f092c8cb58e8d5fac2c1d9a03ba874e323aac22bafa4baefa6988fa71a321225d4e5c83eeab68ba590efad92c1e0fad9a6077510e47128ac4b857142b3e836e35d54d087d29af2a72e5edb68c2e9e8ad260f8977547d4ea2db85d21d343a239ea37556edd67cb5ff)
(br 123
(pk 6 26 0xc09bc5921b07cba65936397e9ae7f608c8fa1282b5bbe0fb8582124db7436d633a5c69acf9e8dc5f)
(br 109
(pk 9 31 0xedc7bde6bbcb1c8ea85820f81fcc450159446eda706c1c34bffefd75ada60e837af3b545a6ff6223315c9feb20c33fe3cac1a238e956ed7367b583ec12e4b65969ecc3ffb4bb06611d3f8c3bf0eae9bfc78a2cfc101b1730fa5be0e1263a46072d89592df8accf096d5b1e0f88983ef11e0d595ef2d945fe0fb29efed88a3a5b3716c1d77c16cb84fe3707544d78380e36c36983e79736b9a04526df83a0cc982ca7ee181f9e39193fb6659158faf7db8437fa686c8f1d619878542cf30d3b5adf7477f5add0e0441b0d428b184f3c1de62ec55b983f2d32db2b5890d50f45396c22ae6a4d4fa4d5b4cb007db358531e07f6a3ced5b359aa6d9f48ccb1581d174c3e8961e1c73da628a3eb28d719c1ff3290960a884622796b2ada63bbfcb6fe733fb0cb6870150a70456c2d659b3cc13243adf7446e7458c9fc3a1587b041ddd2cb590fbf18b3c8f288ad7748e75d189da0c2c256e6bf981c0767fbc28aee3c566115ca41d5bb56030dadd0e6183a0763f22194ef277699eaca26bd8a85b67f0373038af4964465d5b8948707c56e6d31774ae446c96ff07c5607ef8b907cdc13)
(pk 8 34 0x239fd147d6ef06b2973b0897496c24ab42809aecf20fbfc3422a09f68971af823222ef95f013089560f8fa6e695d67c6913a608efcd2f0287da71cc476fdbb81c565b07b7422c79748f2eda7a4b921944b553ed8baff9af79824d424a6d306a477c8341f096658e437834d9856a8b32d0bf4f91a5188c491c1f69b5e432ef3c035a8e9841e5990ca6222329de5bde5d834ba6b8334ae5014c2b507d16fdddc03377c22486a17eb28759e5a2884bf6299fcc5d174d704cdefd3766b99869cffc15b145a515cf58236bcd6bd1583861bd19144a1c769745aa1c4875fa0f990b))))
(br 126
(br 162
(pk 9 29 0x2347b3d4715029566f3efde9a234dc7d6da3eed35c3706228b8faedd3316fc8a9aed2ac0d524e7bc6fcc38d45fb0b0f7ecaeda4a91e8e4a7b26ce0ebc1b7935c43d6854d1ae16036f1fcfa4d4d7b4442739a2bd7db7e0b40a3ce3c0b68e059ae7245174d4c3818acdbefb0691c6b89e6934fa60b79530af1ff0f5f714d71aebb54ce85a218540ad38a7fc89497831ae911aa68faf3b5ff92cfbca443d3c161992c52eb504615ed7d98f6989c8c91ff39b567372dc69b67dd3bcadcc150e16af14fcc5b35349c6b0586f60e7989d8f7d84b65263ef3041ec38ffc161a85ad8495796a12e14a580f9cd3696e392363c1ef917834c96fe347530a4c9786591478074eca44ad21b13a6bc8d5a6c290573fbcac7fcd172967f058e486ff11b347f8fa14c1a131e17a76b8a24480ba53515acc18fb9c2e47b0cef505c6e4142e177db29bb47f17bcb068ff53a8582e0b25cea0b1b05faa35edc8b4642eb51)
(br 167
(pk 8 26 0x5b36cc4b678e4b0dad1823df1af274886c98b18993d4df1f36dac4eeaa74b56972e45c2b530443e6b64d09d45ac167db9a44308734bcd55155083e6f4b5f34553a170f33cf452e6a8af1c86dac436cd6c224ead43ef55140d1621d0b4bfd863fab6e6a35b454d4f48d22ec914fa5989c5a3dc3768515b8fadcb5046853aea96f160fb68865bcf9c6ea5b22dbc5cb6f9c9ffbb8ca745ac10e684f223c96230623753bc6d9c8d5468610d1acc461f1d5cf60db856a6237ba7)
(pk 9 33 0x65f37fb6c4b8b44713b0dd56ee7331c13a833d5b8867721d927f4d2896c1e7ab6da2c163cb178a9a649d707f6605d64366e5da43a2fa94477b4b9df3d6237ba9e8428b61baa518f98720993ac0c6796fab6cfec3159ec6e7bcc7f13b66172e4a2db4821e1965b07987cf619fdfa2571a280e68aceaa905b0cfa439eb7e7549c6ed9a1a31b52745bf96c360bd4a14170b4612ed8fa7911eb07c476e6b94d9f6fc0df275432897eed16b0542e69da716dfe0b31fd4f23e94da40f4de639a38b39ba96aa7d667f6b048728915ea853bf610cea21e3ffc7d1eeb6183e9a9ab311ef5f6d87aebe3eb72c90d8b6f7a445177575e7ff6a32fcc54361ec1508889a21eb5b05dcc0b437eb64ddd3511cd52d8b286e6f6450b95e0345c4203d2e6b61d19cd7e6b439d5c37c817a7482537c9e59f21b9b581c58158ba3db1f445276af2e4f66b8190dcdd674175133e7b088ac5ddb69040cbf6af45e939f685b8bc110cf58831c78448f1a3f6b7e3e9cc2d9fff0ba74624ec329a6a61cc1d21e07d082e2bb72f)))
(br 166
(br 134
(pk 8 26 0xa7737383613683c936972c98a286c8b95b37bc079ab4f841b77174acfe15adb2901ff8940715a5cca4dd926d65ea7477dbd06e86eada974a7ff3db4b964ebe5be63fcb20e0a7f8db24dad7b2a2d4b4c09830b03baa5bf6bc73c9b179fda6c9129abe2b9cb67b3686d94f6b42c8cb28dd92e34dadb270c9abf9b4b98965a6c936ab44f1f32aa437acddc5ddb301b13d01f199e646ed2e596b1d7c1c82483b6c93d9b444596b17)
(br 118
(pk 8 26 0x297af6ee7f07ccdf561b3cdad9b6df63ff18130b9ec47e91df02687ccaf8ea1e33f9a18bde58fa1c8eb48471b39f0c7569ff0db1edb5b10cdcbdef91f4c395f73a6ad7eb0bfaa4d41c6185190ff69ad641d3714b35fccac1f0db48579e590b849366cbf9ce09b5b5631e0c0985c45063654efca60de92be0deb34ac825cc3ac335dbf6be722fbcff34ebc95e80ce61de3a07ea0d87c06033bcfa0ebc80fedf27af785de282520eb10193817b310c161b04db61de2e372c9cc87ae681af83ead93cb31e67a037fc53c86c4839e796af26cf709bcb23263c1301305bb49df27bad)
(br 110
(pk 8 27 0x25753d17df61b836982d149330ed373bc4f69c5b35e47df900ba5cd7a6959aa3bb58c9a2ff9bf80a3b476b4ad8f9feda6fc6c23fa8cb102c123ba417dd1d37fd649aad6b452d84b4ecc3663a7b539d46e69d748baa233e69b8f3522e1d41b9e9cc31d655b8b3b33af96c87657d874f66d126fe0294fd5175346c1ba916c2c43327d9b8c95b03d238d53a68183c0f904776529c75c99bf3106c74cfa7499d7d014366ac4b9642ef135c6e57c73a8cd5480dbf1b9bcc4be0ead04c02734f2d992085b2886905db6efb69db)
(pk 9 30 0x735d3d8b08f8413f2eaa2b4c7262e5b3a85db28ae30f39bd8ff8a5617419f42b80b1fd62973f87d6e415369ec5d0fe645e4914ef02c6c15f3ac8b6e6099b323cea7d0d96526078faf152963c5f1641369936cf070fa373a6a2026d6e7788b2e35bb9ce47324da80b8f03d74e75b17711a16b724c5cfb3c4b23a04c8f7ab1c9b9858be7a4383d2d2e01d38f9a73727b47c0eef85c776caf85734037578d734156ec90a535a67b0da1915f65124cb604c4a43f780c04de77e7fd69af2880e2e739286dd52c9a6070db99f55a56c5095ef2142c0b4384a0b173de0b5105fda5b7beb4c7a2eef0d5a3cb6d20b47cd78260f768875116ce41d1583d1f3c8fb8f0630ebdbb926d311c0eedfbc0bef8dea27f06e3ed2179456c5116c2c1336c5d745bd68947d05bb51f6b6dabfd4128bbde1cfefeaba25c79514547de2bb10e05f6bc42ffe174137bde9eac53830b2ca3ed628c1409bafbfcd98b9ce5bad20bc62fcd06def1f4e73d21fcbfb0fa5ddfb13243ae647b6a0b05e29747d37))))
(br 156
(pk 9 34 0x51545b2582a149667f3d186eac5f29de4f604da6591941e9ac1bab6d9e45f3abc6bfcd30b271d05c9d756cf6387609c982a5f9ee9dabc7c90c9fd58bb827f9d2ed984eb267f6db5482ef8902d3a8ba47f81a4304d169c1e5315bde759d02e2cf59409a715b1e8b05b645d86d518224daa6a1484b1c8bd3ac7976d33d4577f0eee5388b4eeab6addc2f858963d3a5db8dd5b6ef98b69a54e9dc902f825384ef448cfe085c4f845acf653087b773b82e67c7c875e24d8241ff93a2c773e76c2f4eefb2b48a71d618782eea5db2b8d9eefb6b2516a41f22da4156d4dc9ecdac307da6d5e62ddddf4d30c3f98ff754050dbbe03d259ebe46b3da5cafb4d345f730743c9b867d2147d4d370569a2396a7a9d73649aa063a192f97604d9e79ad18535c67b4e94c1f379fc3c862f648cb4c07cca97a679bae4611782a7b69bdedab24d76af1dd15df2d3d3fab5bbb299f0f06f485c6ecf51)
(pk 9 34 0xf9088ad94bc53f32a43dbf3579381e77399f409a74089de7ba4625493b4813f9305f22b5111a9dca3a1f63e695c85eb6cf21c179720cb3539ec72c3c393e8e9b59f2cf98f7bba69459e23ab44e4981a395694d34133e45c3fc77d383288bd928bc20cd387614a10c5a4cf3458ee0f8f90a0f8a03732e56cc13a8e85f0cddd9f947c8eb57b7761a68905e19c15097212fe58fa49b3c59896194f5a76e5263dabe60ec50bfe48560e90be685c320996c9b8444cf24d144312c3ac6195a538559300aa16b2b63e172e705abd3503da4b323dabc09a3e3ea6ad7cdbb83a1a7b36b287cacf044b29169ce696d9efe4526a21e7a4106c39cc12fe870b0bb2e8af2ac09be4a659068eb6da65c8d7d22f9d4ea4ed29a0eac8d90d851676c6d8ec15165c8b8c7aeacbc65842e6f1def2cf208eb428bed33e8b94d8227343cf02e0be96d47422ea3eb3c5f736d285862f369aa3ba74658245170265dbe6b40b753fbbe6d1f5d52db3d841aa269df9b81ea72cca62e8e53ac12da8534560ab3ca2ff2cf09b4f55a2dbf9ac5c8703a3eca1f)))))))
(br 87
(br 199
(br 162
(br 127
(pk 7 30 0x1ce8508c5e77494d5a25caf9a4ddd1de22dfe330cf4250b6ed37682e3654b8deb55ed3752ac4fce924a68547c5dd1caf8977686d7609fb93af169bb5d1dc6373d56832dc6f9f38da40cbe4eab4246e174790a2756a859f7dc6e122b61b5c718b9f9dac4c305d89287ab68507a88173da3a70c5e93a2e646235fa45c0e8567c9f2d9440dd50dbeea7138fcd5cd)
(br 109
(pk 9 35 0x34dce815f62d51a33218d5dbb8c4fba1b1be8fe37d3551640b1f1b8b9bb14e377c97031a6b76d8ccc261bdd4f8fc7398f3bf744b812282f6f5b82478fa6d16ed5982c7bf9a38015c6b7d18fb73e9cfaaf355ff0e07b758f25c1258d8f6cd8bb5499b72cd579299622f74346ca3ed586c0ae3c7d530d1c496f9345182a6d58091801418dddc17f22e3c347c16e952d953b7d355fc6092c9714d960d1f72903df26b96ac93d8cdb70c29897dded288cb851b49f44a4afa155a3703288365166c6d25c056c34b54c6e338c32c95a5ab2058fb9f744bbbe06271f9a6360b9bebb417376dcdc17ad18c0e09b4a247918faab04fe08b877b7120bb8b199ec7742e0a3ead549ae372be6f032189f1b3564791b9a8424da0264182f22e6584b5096cc6d356e932590d1f0356f747f27c48d77dc9f6d1567e02233e8057290d563f13a851f35d824f990cf6ce994fe5b071ab30fe45d88d5b64b3d8af37b9a85cb068b96431afb0d92c7560051912be063f6e91eb62bcfe538f88cfa8b094fe3f509b81cc3125298ae9013f9768b1bc2cd)
(pk 8 30 0x116dd353da2c0cb335df6dbe2fd6c9f1583c8c5b0d0dbb44ac371b0465524d31e0b92e27c333e46e8d945c3732ddee79d07a2915ab0c837dc8b6e62608c56eb43601ed0dfec559296ea2f5762bcc10936a9c1e06fb8fd4c67d145c8f3cbb56efb8940d3a62fb569ae2bd344faf1f463c3bd0a12c1a9d2ef99ffb8f24a6c99487a14dbdd4512faf7dcd1c4eeae0811af17b731031b38f3e9b245bdad03c7d6523c8d3142adcd58bb8bccab176f71f88d1a22ef5c0d8f23cdcd791eca023efd8230352468fdf713a052ac8f3dc0df73a1abc96c7834b7c24b15ec544a15ec32b0fb3a12afc5da2ad86ce6a734d2590d8fcfb9640f1bc45b22e504bd517f056853e96dc6c178bb436531935ca2076f)))
(br 166
(br 127
(pk 8 25 0xc905edcea0c1f04f6f4e73ae5df2b7295f1af06d3cc57c3617656d348ef34a912ac96d86238b2c30d356e7719afa4a53df16f97d0521ba8191e0f9726e1b85c4ff6165e95f3ca95ef1b91e2a72b5c4df1924ab53b3d34d50345c1f7da7c491afcba50527c36e76218f063631f57bc6ee723c65ef85f1b3cb48b80dca644d81938f7f19763729a155257cd71381897322e9c2bcf09b5db9d89b31cbd21b3ccd3f)
(pk 9 28 0xb247cfcd13ae5ca95d1c6ef48706a4786cc5147a73e547c8f21c36036a4a7baef925f642c51fadc4b988baec4e4295e1eb0d1f5dd68fa6f6bf5f95ba2ea77304db94fc64322cfc8b7b8e38b9d2a76a11eb26e6e8d9520c175393989a44ae31b89dcc86061bfb16f3c1dd0e9d092db2c96e86c7e7d1ab1768712e816b421d4c7de2fe1a53e372be496981b6a5c80bd73cb1ead3de75daf1139aecf55890bec8f4293643b9bb4259ead45f78069ba94c5e82fef298af191137f24301ab6047bd6dab34c584ecf0f1abc310b3a2bd861fc51231b8a994976533162a47bf914fe00a2dd92ddbef6f03f3dad85df2437dce819e4a65c89c3662dd4583d86cf3f9a79e3e32fbc24940eb8dd90e921b4cafc500628923ca6fb05f74c40dcde9bd0e2b5fc874e9ec8f0bbed949b7bdda62a8fe7adc367d9a1dc1b3f399356cfec92cd4a6b8cd17a47f26e916c1996177ca2c7d9d1290e39a42647f5302e87070b70a2dcd1ed0e06a7cb945be72887c30d59a1712b0d92532491f9d21f74c3d91ec2e634e8cdee895b7c1f0da6ad7b0db25306dfc0e1e694d6520565219fc3c3f1b31e0ee63b958243e996786cc6ad07dba40a565cdbf5))
(pk 9 32 0x7c6ebfb4c1b9e9d60b7745b912d4dd158fad94eb0486ad402f31b96f953da6927377243f5f805e91f2529adc037a42e07ead3429367a271f96e7d3068775c88621e1f032d4b60d1be1862b6510313b3ccc87026ca3230dd4a60fab4658c86371dc0c0fca4381301330c3edccf073af3013e301fde9d176bf18cea1ea145026e6b6b9091a6870250e53c303cace742fb33c1cc3ca3d90d140e54958eea1198344b06d1745b77350b287c079b62efb8be1b6e98a28dc77b7c103e879368b2436e8a6b81c7eed1dd9e04033e72b6516433c83d15fd9ea2026df8c7e9aa903bdef473a1db7daf14e745f2ec9b0b82ef457835e2c16c9901efe32694e9aea126cf42e87548340ec15f9867f5b4f80acd7ca6a7b2cddf378c819ae25b77182e09a2def548053e3e804fd822466a103f3c36ad7d945ba5ba7)))
(br 127
(br 116
(pk 8 26 0x7b2e9b9cf2197282bab8ccf061d6ee8c7b925a8d26a81c5f4f8ee67a38b09d889b67f318a2c469f6490dcdfc7acf3fecc62d24f8528b415c896ac91ec3b865cb66e67e67c7c3489669aea9719b5e85ca282b24071652f312030f864cba3498ae8bbaa6baa45d21b66e3271e43ae632682947a84e7e139e7242757da66938c5cc4bfac24eba100eb9033ab1894031ddb5d2252e5187e25678ac0c2ec4d93267f30995)
(br 146
(pk 8 24 0x3587e1746469f8bb06d79266b173fdaf6daada7a5cc46c3ea38f4ae88d1e479ed61d2bed794db6e70783e479741d343da9769862ff722c3669c3a511fbccf23657dcd62eb902efec37ddd552cf7683c49ef7dc3f1b24d4adb768952436f1894bafbb49aea1654d73698181db6ed626903e7e57c0c9b7324ca9caea43a854ad30905e6bef3a22f5d380dc315e0f9ecde3329b9d35ac24929db7)
(br 156
(pk 8 31 0xefcf7fb8cbf3793623f1096b298c9562f9ab73bb48dfed7b3cb9a97307df7368105dc8972891e4301d3b8c5f172af956e724895e97433ef33eb534cf11869c6121ed6095fa546d4d81ab30770c0ebd6195937be812e37ac36b4d4333f2126a9dafed38c7fbda9d9348cf881e1259b2b5ed915b669a7dc5dd6749c0946230d69b24868b2fc57b64cfff33eb4c65cb0dccd206ec8f34eff158364e06b4e78af7885dcf5261a6e14d6c309037554a2c4ac93249a2fa52ae687)
(pk 9 25 0xd20f0fc0e542cb683d866a86c1723c3bdfcd2365136ab47406862e9ce4ec4ea4dd2caf81d2721b28947bad26c5d0054eb0c0ea5cd1eae459752e73ce33ff483eca4a95e6aa3e3fc5a681f26decd20eea03b78cd81891a5e94cdb861dc868b6507e1431ba48fb684b2e79fa30ff094d63cfdef4eb8dd44a269f8b89b5c83606c4298eefe72c12f40eea256f462e43ea13a848970cb5438073d21cd56cb284ecf37a2c2fa49b3a37c15862507e7bc5cdef587c61fe9719eff521fd2ca97f9b44aa5988d9a7a84e11e4f3436afa3d61366b0fd2520b217ae1252f3dea336875ce738bbee21faa74c9a545b61fd6a748f32a6cbb3f8cae936f788abdb61b171294b65ea7fd48f232291fcacca4d9bcb9299aa0f9e8305217c30be2757c24bdcf0f64e620fa2cd536f2b3c9b04fffa4d2622eed7bd86259a6c9aa1e8d42fb86864243a4d159b459ca972332fcf60f9ad2a6d19b4d9e7e0ea1bd0796aa17de9c321d53f3))))
(br 162
(br 133
(pk 7 19 0x478fc020bb7b8d16fe3f8397e3fd69ec450bbf9b8377a17f78120f7ae58fa8a259246d78cc2e0f35b54f66f76a7c7a7fdd0fe894adf615fe33092cf6484e5b2f5359fc0e2bc1eea5f9cb27c7ff1d903cac7fe6191b7)
(br 181
(pk 9 24 0x4d6e83d944e797de746ba53ae4592704855be371ec7c6d2b2a4977dc8536956db7558a8366989524a2e05f74c10efd2016ceb3680154e59d491e25c27fb9ba4659ce80669881ebcc36090cb5070e229dc8677996a76522e4275cb7c0eb415e92fccdb5bee18d7ec39a59a2835e27d009655a8507bc4f2277ddaf0174fe912ea7a9129891e9107d9a27f49162463c1158d7c522cd3ca3e6b3e84ecb23fa48a7e044fd481ae9520bc51b0d30a2e4309f041b60b6c7ead4d5a835cc09853e8181a31eb60a014b7d4e8d119adef723675b05221d78a726da069226f60b9b740f770368cab316eb6c4ead1f40d35e2634946d2bff3744a691f5ba2e469ab03359b956479ee62ad0bfad9a3f7880552ba6927530ad161b14d2725b1e2bc25f152df4fc3fff32f048b9a44a465a9a3215b431b9e1758048ac6d6ad1f5341cc36b4594dc607739a8c783c8baf1df82d66b853f1a634da3f23d90d98052b0c7ba2b32f05ab07d2b691dd4e6f336332e81c4b1b4439a36c5891824e5a88f5a2e744d0363d5a8633458af293ad2277f8d6c696a12ccd91e0055d0d894c32b6086f5)
(pk 8 34 0x17bc86a7369966ac666ec58cb073078d4b197da5d03e742bb7d37759acdc7deade9a12460375303b7b5a6f556a9d6e46130a15896e642e1b284315a15bd86e6ad03b96599d764bf05df74d0160bfc29549ec6623c373078ac7d0cce936b447e50d3fd6eca32c965f99152edad94916cc03bb92e9a82aee4f6ddec3093fe2a68dc8a6ac5d8cc1e2394e4b86805747b9a232e8c98b8ccb12b05b60d37119f91e2e1f809ffba6acd723c365d4d311bd2c5d01ed6ed5d8100a6e926c0a27037dcd79d0d6bad29abb55817e30546ec363cd1c4bbd776b778943647bfc47cd7b9d1d35ccb32ac4a9d7febc46374ebb43606a70dd35876edbad36d82a76e9b6048d1f81bb54c621b12924f2271ba2ab40df77319f7bd)))
(br 152
(pk 8 29 0x8de26c29785cf0058deeb3d812e7eeab49b8b3a9383e01a5bfac0852d9d08177b92679ee187a1771bab244fadfc271b0dd85696313b9ae40701dcca2257bf3f6c073ff887d1140a0a6edb0dae82ea93fbde5d2d4a6272b0043763369475bfcb977d15ab5421b6da18da7705fd67e331b4de4dbf8eacdc9aa6d772534590ce5b0f58439af41f136f61fec9ce5673ed87a7b3f3b86e75852ddcfec93d9ad0c9334ed9b8cc1e8c2f94466a16e9abf9831ac5d81639d3598f2816fb6a3054387336274e88e498183ba35309f7710d6ac93da841e5fb0c66e6ca243e94c3ef507cdb1741f6cb0d20a6bd4a97a07e749b461b6511831999)
(br 124
(pk 6 27 0x697f07d42c14ab2c50d9e5a5cd719bfdf73113a8d6e0d60a849d865a85be6e6257d050d9e4d73f6d8dfef2187f4ef40dcc7d75)
(br 172
(pk 8 29 0x2ed25480e7a3364e870791ad97f00e0eb5ba9c07dbe7952ca0f768fadb1fff867d393ca81e437f83618cc647f1af7f87e59642022ed63564e9dca49bd3fdbc7b2a010f45b24860eea23bde9aa3ea1c02a6c91967877b78f2861f75e4d9d0c9f532a4c4e1de6f174583c3871b5ae9c139f9bc69017a6f2be499e5abc793305c9d92872187f4e0f66c653f11b9e53bd1ea887fbb8333c177b6ec3465296e5d4ad3bde9d009b82afbb494586ca33e6014597ec11ef177a1f50ec3194fafe1fd1b14377bd3a179a3de871f5142e6b97e12db2ed67a881ed74e6514a8604f790ccda8bab24d5e43a94f6de336183db6068b469f)
(pk 9 33 0x7f0059e3bb6b241761809aec167e90dc77db311ff2817967e7ebaa233244a64787e0bb6f493669959d3cbb44a6bb3c9dd79c7fe3f866563f35502a0b521fb8c6cb936fde19b6dfec518a20c23618bdb90c6b03cc17c2f3a51769ae256d9539e4ee53105ffc86330a5ef7ddcd42c14f8479fb5a95534e17714b96bc9f6db75f73b6a41c3df344a8a24acd0ac371bfd52718dadc5c7e435081b740e4ef5d460b740b24ba7927c368ab713e5133f740d35649adfd427adb0d972337f86b3e811bab9db0d9ba8d23ca2c66526816cb6d1e93fc7dfb847fec4d203ee938d56d9958cc35c8ee5ab58cbacc3dd1396a049f1711b3fde35dcdb375239d275c74e1e1fc739b9ec7754a056cb6c36068c36ee9982f6e6b89a6e7b6d9e47719ae82e9f3106efe4fa6b6d4486011994db6815b2e3549f8ffcc2911545cc360b2a26e1b656ef6ecd0327c4e7b8384fef05d72f4956f75438a5d4974291959e3f23c4bbd3dc7b6e2bdce3761a545ca9814def7ba99)))))))
(br 127
(pk 9 32 0x1bf7bcdb1705a84772d89d76a17a82c171b56b4dccf435c2cb26aab66934dcc3cf84ef94583dd472a209144d703d2caebc63a02c9e9cea4a1b82ea469ca21893227dcc0c0edf813861e3b42ddf61c283e19a71130dd4369d12aa4770389c65950e0896c6ec6751d56c2def07c4a9a27c1c8719626199394c4da9d53b98ee070eeb6b903c65dadf8ac63ea27039ef9a318896f4e6925cf1e749ae8535e68bc49c723a05c74867769726c8f6780df6b206c5f8ce3a701edbbe57cb905d880e8bf1a7cca1f3aa4bde09fabdf6e03ad05dd41f37189fc9b67a9de2fb3d00cf43c64d39ee3a93d98c6fcc13fbc2f34d3bf1e3524385cc56eead7ab411df9da6e039a4a139ceb931b49a46cde67d6863edea2db49fc3cd29b21448c7af39936641e4e14770c4b8fe6207b9632d22585a3)
(br 152
(pk 9 28 0x167a23d21b60b0c771188c7540aeea59f35c4a0662739f7740bca05beda47f174d3d9aaea91e2535cc474f7efc7385bde4e1e8bbdc16cd67c0dcdbf1f5bca9618382e5bf5d819d398d5022401230be78eee72a78cc4def78fa674c860627010db5ea1648ee6f0160402391d3d89d422529cd01a68ed92d73cb6635cb2937796c4ed59b3162d874b4031dca0ebf868eea843deeecb4c7764b282a012db9b2beddf31a186c6ad89da4e03596b931efe18f990f3c31bba1fc11fc8d941f6fc6ce096f74648fc31ba5a395773fb658726b749ac463a413ad8ca85959eca51e2d8c8b5721ed6f0411859ee5d98b9df3a535ef5485cd3df1240b186d3b7751e7d3f9bbaf850c6b73a0e748901e1ddd6bd9e9ae30907ea734596aa1168cb05860f93647b3cf23b9721b0b98d680368e5b719d463705fc4aca2b1d7c83ef781cf47d0951)
(br 112
(pk 9 28 0x43811e9e47b2dac834163b808fadb6ca31b84436724ef81070e3bae4271b79638d5907a1f9259689e7745b0d982f24f3ba05eda15af4d0f1f70cd2c40703cee9f119721b27ddf129887c1ee9ca4f808f4eead8b18c03b4748dc041f21cb2adcf992c36796c8736b298ad4c909f6db04f5d5010f368fb868a75272c83e3ba41568db945e9db703c0ecabf11991646d64e945b64db4f96a5be7d3a3b8fa111203c9c7d059b4770686c0f094607c596c8d569ee9c55dbb3e754f8b7144fc28470cde1a3e096d8f7f02d871c9ce46a6959164f97e3937891f40b0251157e229c2f6c7735e09024e3fd48b6354074ce84e879bd3e0e1aaf2c48241c4e6e718b3c78d12b64b28b5e39428974d38d2fde2068396d3a6af2719dd06cb462bf8c8d7c5b722cdc8a45b76dcd2acc7d4834791b0975327ca2f43ae6f298cb661b459a22564bca635a4588b8a59bd2d8e38a598ac2956e19d5ecc786988e47ff138d871ec29143647b8ce4e6856d27d0ac8f4d22bd25116fe6da17abcb30ead3476c85a31d)
(br 162
(br 77
(pk 8 26 0x9c3e96d44f73773545e79268fa532b0ef3945829c5adcbd94b6a107b2c0f21b364d12d78c7e196c00a125316b5fb23c857a5ec72c1c3dcd736545a8437a935761c928f9c78e6287d10cac1a59bf9d4432d324d7303089ae11b0c1fdaee4721276ad8ddd3627f26a0c1bebe5177fa9ce2d772b71ca841e5f9fceb867d01d6987af0192e7b9768b0aa13103cd3dcbb529796a7755af3444a1b6fd9489767dce7f69457db678c7f699b56edf8fa19125da6a9d9f718de74e71b9e4649f7caddb6d313ab44a6b9565306bb5bf4d28bd)
(br 82
(pk 7 22 0x2d976d26bb3e6f138e5bf1b8442f6bc2d0a2ad0a7d176d1c9d9aad3134a89ee7180dab28ebcc56e377c99e44ed30bbb7e5dee868fda04c6356a27de53821efb5c67d3660b9a1a385c2822635a7c83cfe5b9d30463ba51d3d4eaed24c56077d98a6aa47d25274c794c1a27088976fcf7026898894a2374d56bd)
(pk 9 25 0x13c468f83b2370351176a1534021156abb9f4a1ddce4fd59d4376e05d3836a14f9ae6caec8a3eb2cebaf0fbda7b3471e088495f085b3538cb4c6e390e4d7027b5bafc5d86c1cd6cd3f8ad0a316ac0ff1117d5f19c663da375b2298927ec1f5af02377d8d5f5a902f3e789a3bb47d3569a5b513b5af7a2a582325bc5033a73a29b93686cc44a0b509ec0b1f4b68b34d7aecf71b8b7c7dfb3448aa3ba152bb30685fd209aa6b83468f382c75fc432d0bfe9bb40b1a21b08c5159e27d31fda270075ef4033a4573ac8f615b546af3054f2c97c96517ba17f4cc4bc6b8bb0b1f5bc3b5e1f7476b5ca1064679c781e3663d24699dec40d29b29248d159607304c7ee98919fd6cee4a67f3d96c72560c8e3db47f07b99aaaee12ca72c5aa119069f43960706e3d8716c6268fdb0a1e4393ee3c1e6a8fe0ec973bd439fab4727cbf1b9da1635fc42f3e9ea8e9)))
(pk 9 25 0x4f90e75eaca5e03ad6498cda2e524366cdb94406b74f8580b06cfb17d8b93703617ba3ae4d0781ca67be66d0b7743b8d98c56257d90e220880b744a6cebfb4e6377a31ce8bb0196c0b4d95f6eb5228ab41bcad10f78301f54345a0a7267bbaa5164a9c2fa912a2925f67b36a7586ca7d19572636bcf552a71f44d6e82f98889fb7195f8fb00e3f5e5d9ae17b3cc10b09111af3edb81ebf1b8d7ee9e582a1655bbd6fcd93d1671f523741ec7b0425da2203f77ec0e32b76d96ebb35dbf7b8120f6a8d50b14cfa075bb287a3921c1a59964c46e9c3b5519fc7b43cc4e6bc39c785e06e73475bb0cd70b1289cf71bae4734f915ee981e1725e042674738d5bfc578b8d941a55bb5a6df89c0f6e972d367c7263c0b3dda07a90e4d70b5b0eee611318acd7b6485e7058ee8c1b06db2ca845b07191b5ccb68ac7890ee8b390253f6e1c9ccde8c4fbfb7e8704b991adc1a6a82d0acf2db04080c9c304ef3cb621e02db0da840d072c8294f856c38c8e487dd2dc9058d9253139b5426e91faf30e07e5428e487195c8035c8793f3bd4ca0f030d8acdaa1319ae071b96dbf139ea8e9))))))))))))
(br 133
(br 111
(br 115
(br 127
(pk 9 31 0x9f5f4250934b98f50bbee5d31ebb32a7c9b462fad131e5f18974d1234b52be2f976eb80f4c573ab9a37d9d58b4c2387bc87f9f1a5d1a1466d311c43572359f07eb0fd8c21a300fee9f7d8856bdac47cbd42535ef17df50fd760a83e499a2cfb4dbc576b1ddb3529888fabed9f3d887a69af3843dedfd4743be622acbb064895d4b9efb9cdd4ba4a8dfa9a751d3ab4730e7d6cfda752b3c196ac7b4d8ed93db9975050e60faa30d8f6f78e8c28d6c5f67cbf26d4e9adfbbe27d77da5339c7c6e43ff7b103f10ffeeef86d35650969a531b595a3857fde773af854ca1e09dfbecf1d3529fa9aa6894a6d6236d2ec7435fdcfc3a5f184fde43f29b188dd447cc5f7b3de6b3fcf8789fb10eb091a7b3cbedab071d474c6cf0323539b9a6cf08c1e257667eb04d3be4cab6c8dc9cca465b81c796f275f63b5e492195dcd8a3126168e63d1aed7e987ed1f3ec9c18bae5b071d1ba9fd7)
(br 110
(pk 0 0 0x0)
(br 154
(pk 7 20 0x1fa0371992d195cf7fe9560aece1093d8c4dc4f2397d730294a8321bf4d11fec97d03b83d447731cc77060f36b3eb769b753ccc6e2f09183bafbb1cbe8fc9e1ba6c1ef7df022e9f7df6a10143719df064fc20184a2dfb860a3701f50cf1e5f5ce6a077b48d4dbf)
(br 152
(pk 9 26 0xc13317be41f67e3c09cf469a1288ca5020db54d00f8807057901efc770679e1fea0cd1b8c0e19e08d85dea9300b043a794d7186f6660867cc862f07ca6f9079ec936cc24079e3b905010eb0463b27ac1d0732b474c67a3c717d3999b3f3efb1a26e6560866cf6cc294d34427981c773cf7c1b173cbab1648946e69bd9b53518b1e0d4916fc4b9e128100f1915c6417c41cbb0c7a8d80437eacea291e1f1cd900ae3d8e0982bf3db994c639e3471c4ae32eccc31f82d3689ec046ec771e7c33f4db362699e4378f67c936d40ec70a75e1b988bdc65fb5f34a130514c29333014d1b83e2f298668ccf0771f7c68b3e2e0be91f05b29ad783e2f36b2ef923638429ac0bba67dc657c4a1d698c15f4c63c396a5f9663a6d4d59732f8594d3073af1b13277e26a3acf377d833ef83184dc0f8e35e3a2e730e8109fd)
(br 112
(pk 7 26 0x16da7a6f127a2894ce5d311975dbae11ba69304c0a7e1b463de8b3f14b8ccb67cf79f771e577de27967d4a46b4db253021fe099474121d6883bfafb025a9446be8af0559f36a6ac11761e6589b531969e7b4a890d83e7bc0f9fb4463c663077f453fb071bd9ed32b83a67ba37)
(br 92
(pk 9 27 0x3281f6e3f02b7121b0cc241ee34f24fa3077a7d5c7313da27da2a103bef3c734304838265413b26886d9f5bbeccb508dd0a9b1c94ccabf367f45e189a2c92da54f206028b1ddcc496e09467ed300141c0f198051a2cbeb4c0ff715cdc36a14f1e3424cdbd81eedc103c8f74328ee055f754d07c4fd5eca7e2f9251b04caf56d3195d73f528eba48be1f8cf645db043e796c53e1dd95ab18ab8926d7cb1d72fb4df63bbee829265debc234fc92d7b2534ae68e0ae0ccd3ed9bede43f1b3447dc18ff3e249950e8466f742dc4b66d345231dd3e33d0f7407b4ca0e3ded137375d7d420f32d9486f7843f63328fc1f3344b61b7d8b35f486678231075b94c55bd8be1fbc983ba4d8c3ba50b283e98076f0fcf2b6e65326db269eea30d10ae7c75cf25f9a25b03f18f66e26c6c9a29f2fb827b2d89374edc12f1e433c1633a9d72811d)
(pk 8 25 0x254f626f29e4a6235f9940b7745a84199fad4679f9dd970e890470b9e9ab24de4d80b4ba697e53e623e30c6b3e2c46dee364bde952fcc64deb19f31cf396cb9ecbf719360f571ccd50a4ae493d9bdb23bb25c619e77e50f29a7cbf31b2e4dfe9af1dcae024973430ccf64f7dc36fd07adb74d363dd46bd8a308dac49bdd48d7dcfd2a398ebeeea1e75024d5fa9e3441bdde308cff3cd7ab839da4897625719a26d65074794ab6a1d6e9259224e54f99e8cd33f7bfa803d41c7dc087fa6e37d95f5290c6503d4f12f9f73ee8d246b63af01b2bed1a26a31fbc8d782a9f2ec5f3281ed0c728fda217e8c1c3aed34657c937571bec5ff787e2ed3ea56bf3e24fb93518740edd129bbf6f783af24310e95c6f7847bc74c59e630a5cca6cf93c245f2337)))))))
(br 171
(br 120
(pk 8 23 0xf478dcb6e712bd70a4da23ea2bd8219891196af631ca0a5826d7d9e5ba27d98689cf26253998939f0249cfc8d369859245ea66f29876c3f61d3049b94ef609cf04acc5393966cf9b48d6d9ec1f751b9e59eae5b1d7ccd9e0f65528d3a77b1962dc0acf036970961eccd84fd208c59d4e243f652b27ce1fb6fa89a89651f814636d94809b5269ab3ca7d363cae1b75ddff3584a3af8fd4e6646ba9eceb4a79049bffa31b68c3535fbbe0a3da6a0e53)
(br 175
(pk 8 22 0x8b7d81cbe9cc5f42fc9647a485ff2d45cdb8780fac314623572d542956bd91b8fc3da311878096a45d69523ddf508f6be891a53e3f1700eb9db2dcff214196ae62f34eefca5c8081c0fd669999ece5bbe83e5a8b5fabe8e4dca2c1ad91b8be842f9f3648c5ce90bbe52a3fad0f2f485d6e2f52e297d06b6df69506a372cc46b7ba092e5ba95348bc0e6bd30a48c1a1e093f0127)
(br 100
(pk 7 23 0x5cbee1b796db1665fad40ab779980f4c09ed47b56cf8197e1a990d08344783ded3eb2660cae121798daa11b4cd02a2b777ddcc955c8f624feb6095080fab9c929569a2b59fd9c4f8b5fd35d0b99ff662e45f9965985f5bd2f2c360662690213fdbb65e64849fc1cd2ae6cc9f29945c60ed97ddd15dadccdbd3a7)
(br 55
(pk 8 24 0xca0946236257daf5933045c5cb3bb54b3e408180d420d56dce9bdf316bd644ef896381ddbd42da968c522e404eba9df2a5d689e2877c483c0c4ed98aa5834e58fa5d9a91edb529af5b91a7b0d8f27b23516b6a750b04a512dd336a57ae6d07f5f7687b479433d669a4449d79a6ce33f3939af0dab823cfdaf270db1db6c7830f20fa98204dd33b2b1e024fb9b1f3e53d695a2ffe37)
(pk 9 35 0x1e4153fbc57eeb96cfd5a4699b3396a575298e98520d33f3db4733b5eeaad4666caea55b9dddab26f91e4c41a84a19530ae4ebba18767abb45afd699fd42f9a711b49a6dc3cc2659663ab07b7427043734efd3d97e13ccebe04f5fff56e5c1f9728c5cad3fedf3e2c9b103ec2173f4a8fe578f617458cfe40cc2043366d8261e8ee6345f717fcc2e5b6496a2bcf6c11687b3efd509d4d2ea3f2dbb4d2cd855dc81043363e7d1676babd94b42953f5a704c71dde2f56ebd1c0a84b3e5e76f34f98476e91fbbe4607d47b60a95af1767cc7b1c4acf97e175081007be5f3c433d2fd769834ae67b9a0bbfae72997013d7db36523901462f6c87fb6cbafc46aefd16a852a0d08c5efbb6cf7943c3fdd02387b4c24ae66be83f6b46fd16a852a0d2fadda971421f82344da9a81b212d934cd723043debd39af09a3febe660d67c6da13ca94af827665935295c1a23bfd1eb0c654cd9225f48f5296acb91ee809a48f6dfa2d5a64657032fad66d4d48f7ddce12021e7e9349a7e5a81922da91e6657c044a46b91d7e54b9650323599f735fff4e6d800a8c1afd5084b49d7d7e0f7bc23727)))))
(br 164
(pk 8 29 0x2fa0390a333781dfcf10d0743c5e5b01e3e462dd3efc139f0259f9b80fc68a3fee809cd0fd4e198246627c45e392da3118ff4f7e1d26bba6eb5564c2394e6619a181c3a6e5bc3937b963587cdf9f3b4dc090499a30cf4d64cd51b938dd1b89e281c24af1b9e44370cdbc721a69d681f319a07514cfec0f91fdf874b3e34ae1733a80e3350b113b4c6e72dfa1d71b647d178c4662d8b5422343078346f0f8d5ca9d60a0e8356cd25566c7c21fb866b4dcc1e46d604c5f1f0345d1d53a3e46e37eb1c1f350fdad8e330ef88e5a3e3960e95232faf117b65fac233120e8bfbc3f9bc9b16a2d426b0f1dcb51c7bbcc865d83b7e31277f847cc4eeaff15ed906a6f7eb74fc5de7c7d63)
(br 101
(br 179
(br 160
(pk 7 21 0x1fc532d993af74d794be8b61501baf3cd6b518efc0a829377248e1756ff8be835faad7221707cfef9330cdacfc276b1fca8e472f7c8fa18cb3fba852ed2edfafbbe486536556beddfe7d466fb2ac366590c72ad47cdd21ab436d3b607e7cdb273744e8fc0a219fbf4fd1bbfa591ade6b63b7f4c7be73ebcf95698f7fff23e27298fc727ebf897d91d)
(pk 9 31 0x4e6791d84f61e8a0fee9156d92f90f31592cb60557d2eba917f5f23a19c59156667972fbe67c8935f4e5b0966e6eac78ddf7149cc271d0669453f27c1d47df27f07f580ae1950fdfa1d433b59ed2e65f4b91ab457d875d5af2ec7fbe3aa189cb969e311474ae2381914fdd58f6b1ddcd05a704e1ef903d3e5e0e96682b1e2f77c578dc2971a2b593e433f89074cf3d82afb0a542a73fbe4b30fc0c74d627fc5e21f1bf77e171cd9e665c83a7e735b458e63a5f59e0d599cdedfe1727d2a2fad298239bcfe1e3960d42c2d6c97c96695091f8741c22beda5ccbdaaf4a8cdbf138347e07c7ffe175b117497590a056d97d7c94c53c79223f0b893fe271d17d573fc3b1f1a4745e27d789f47f3c5b0e83b58fb67819f7d25a96d3e8f9a755e485d1c19a7f9101f5e0fa544fc508fadbf17d271fe11fe570d1336ee15694f9f68621eccd51dcfbfcb7e8a2d938fca61747dac4e5))
(br 120
(pk 6 17 0x3fff6bc3afba70ebecd5b3e06790df68bbfd0dc34e7393ff4c376983b8cf11f875c7d4623f3e91f5d)
(br 119
(pk 5 14 0x7e3d23a73cf0930efb2b9c69f11c13fa528690b854e3f)
(br 175
(pk 9 26 0x4e11e93b58cede6728afb375df5cc9fd3013c7df673e23f49293562bc3536ca1d31b8332aecd334b18b9a61e24c7ed2241cb77efa8de23396b40aa13f9b7ba5d8495a7e23ba98f1e3f7489c27c8f4b1c43c3b625dfe63e0515fd5beda676b083c4ed921ab6843f170ff5ce931eae2e4ddac666bc21739a7c7e34f689c8eebd7c2ed190c0ae7c5d9fbabf448fd07aed42336116c9fad287a9d7ec46d64e63f4d84cb71a4e5b361e5705cbc66c9709f640fa118b56139765a90dd47e8bc209d9f56a2b366c9dac689d6444b85d76815a6fb11895bdde611fa2bfcc5ada4ff7dae4c28c3f27070a63c2e391fd140c86ad1f8c6bb03c9e14e62721c7c126e03f50c487dae64f8fcc3fffc89152e78c1eca1b47cae3478f481ff72d56e0d542d6432be0675ef8c799a44b3e3f1c60c1aa853e1e76d1f23fcc86654f8184e7ebb18f5e27f4c6dc7c9f175d)
(pk 8 23 0x18cb9070bba80ff65f44ffa116bb13ff7875e3bf96050b60e5a05729096610931e3cfe39a541f47dada67f0bad9c87ef691a549d8ea9767c4bb4c7e3d868e2e4d9f1aa5f884c50e71eea663c72a7c3aa76e91a3e31b8f139da72ea5f46f84cab339661239fd871cb169fcf61261d2ac7fc8694662951fb5b1849a48e73abeefb5e17699f3d4fecf95d7434747b0bf4b623b1db211dcb7ff18fe3e5a58d8d13bf5847ee561df6390d)))))
(br 87
(pk 9 35 0x57c212064661090d94c2921ba8a584e7c503adc40b151b6c6f3ac51d04b3102734ed005027decb05f5739ef7b2fd9d5f6f10913fa61d6934cd062e5145cfdbdebb135634e177dae66a9ed92599b5ef01678382a3b90d3875b2422bc099a5723743a4d83f22b2603afa1fb743a7bc230e56eb981332b1db93448d209ed2e7281ab5ce3730b7a2dcc9b026f797d4f83a4fbec0d4261cf2197d47c4ffbc8fee98dcc5f413333f8c3ef0d0b6c6b7097394a3aca5fb259dbef1996e9b4d4fe2bcb443a7fd08c6ee6d6c40e9a9eda59ea10759eb7fd35d38fcfe633e80e27c4b2a3efd017f83ba49b0ca9b0737a33fa288cdc8b5cc04c7e5c83915ef5d88a8f6446cabe91e0dd72436e8fc04ee6c97d6e90db66f1bab88cfb9f80fa51f2faa10112079ff30ae3)
(br 199
(pk 9 31 0xddce5d89f8a27df27fd2173e2cd9765fe53cb0645ad017c94cfe8b33c49eb9f58713e2e6171c7c0d1f7e29f5b826217c7de789431f29afa3c57d273c69c0206533f8bc37bf35e5f4b51b8af71a84df938e8b90adc26643b7459367f30869c805f6f7b7ee313a2a9ca65a0096f943671a7cf2cf8de4e8a3713ef627c6e3b84fe19969ef3ecd2dc3a8a0d1973d6fe23919b189a2d8e97d67e13be9248457a293ef907d169c3a9d6e4d2bbec3a7bce4cdb3d16484c3144e86598522f3f94c5a63dd3242d8785c47298b4b523fba07cee2713fa5b221b1979955c8fc59bf5f5422fa244f89f13ed1e29663b9cb0e56ca66927365fc6e2cd7d6fc745ae7843ca10c3f9e238dc727b0d1ca432d874b53d9d6b472174f83bba6eefc0090dbaa15c87d921239f7e11140fad99d3e09ef3758d356903728b4fe2e73c03c625ca137172399a3c8907)
(br 179
(pk 7 25 0xddc966f2fa5a9960d1ca2c2e6a997de9f6b7c94c4e6e97dc919eb90730efcfe079785e862990dec5f564d7567f718904ee8fbaf7b3e5d0309d7d23fbf7193e7bf6d5a4322e51b94cd20e3a56a296cb321b75160d07daca6122fa7)
(br 203
(pk 8 24 0xc24d88dbc72a12983c1f01d720d5b81f2d118341f067fbc83b9f14577447a4f7a7c7ba730eb014e16f1b9ec6f12090e9688e2cd4433d84be4a6658359f6ea9dbf2f0dc3706ddfb28472b7096658136ee7b07c2d0f03f9406de1213a2b2a3e0feb7c94c12bf11ccc4fa2a410cda58809a19a7ec0cdb62a27f5e4312188729f8a0d09232fa3bec7de5d03b6dbfea34a7c6ebbcf)
(pk 9 36 0x9efd4eb70e83436d2376cab5d58514ed16c47a47bcf15e5326cde2397e6610c9c52659a74e6bf7e1354643508751f036cdb2108b5bf652a78a53027d4fe678699eba31071849ddf75039a10f3cbce412bb1df6fda51bc4d1cbf6c8b56eff6ea9d15843bc62e9ba6612532fa3703fd863bf3e98403ed075edb2a1084865f936728b1ec3c5781df25316d7d1ec3439f1090741a2d5d09b12068fb65e2536ea9c660d3ab17467ac8a2d0841e432fc57be4a6125f58f06bc40e9bfc685a5e7509d745f7f8d6ee783a39234ffbd946d19a6ba48c2932b12ecb57c88e6d5b8cf3c212fca64d995ec7b2bd9f3f9d57d1740cc5fe9a7f2eda4137db7e3d938f74e679b9bc39118bead7bcbeadcf1079fb26522f089c6ef92d174b6108ddf27f1697e27d7d6c94c480cc29f53bec473e8bf068b54e5e31757bc6f695c8dcf62e76c65e7c63bf073090c29198cd9968c2edb30ad9fc5aa710edccf5f4bbdd0e45a71b7ef789cdf9c838bc07ad6c9747587)))))))))
(br 126
(br 97
(pk 0 0 0x0)
(br 115
(br 122
(br 109
(pk 8 23 0x18202598ee4888a3a3bc7764c7c5ea75bb2e4f197d9002895163b158f655428fc1e2dafa8b1e4d880173d19b2a67cb1ed707fb2364ff3dfa8f8771c638a3b1f27e0a14924f8eea75b83cda9a8acde14b2ec765833d9078b35b29b99b535119d83b4e2995b1d6ecba19da7684af60fe08eea765c9f5b87b5b11cae8b6ef463256db45f5662ce78df3517d76959d7c569f843368d0e1a395a28fc365be3913ff5cc1b6fd6c866cb9be5924f1dc86c382cb90e9a9160fcf07)
(pk 9 31 0x10cf4728f8878f47dbf3335eeb8874e19f0bd0cc3363fa3f19c5ca6071aff63ed64c1e5d964d4dcd1f4985dd531faf3f457847ef635c94743be3b4b591ae8f9780e35f99dbc88c7e5920f8ccbeb180e090e07a363b2e32e2ca301e65309607615bbedfaa74f0662fa67fd6483e570a7048d5b90e6f07b2e467619c6cc4c68056145165177e255b95cda2b1d91b1d6c6f0d98c66cb918bcb65d89425c2cfb5e672b938245aeea89c92cf9765984b3b4958f1f85c33620398c7caa1cb9ad80e560eb5edde62533c39226bb1e2b03afb82029a9af3b192277b52c5e17e083e5703ccd35731d9669e3de38674f311597d3549b179e9bc0518394303c9c0f7a344f53c1da711b7eb60791838f41bc79a88e3f8487d30cc07f31f86caac24f0ce66276fcd53d58fded1e98522bc528a81e3357761c10134fec0f2d40142b731574c05f62fbae07b1c4a1b278014d7fd11b1e3f7da3e1b63be4d16f0be99ac9cd8c3dc3cc6dab7cf))
(br 152
(br 159
(pk 7 24 0x336efad9cf3d9b5f2435930f1b5d560ba99be69a1ce12684e2ba12dbde6319be6730f7c8e829753bef6a6678745c02c2eae37cb989d9f7e85d8e0f83cdb92319dc5b31e5faa9f3718eecf89c0d15425f80b258e7b90d16c27a59337cd4eb9e37ba9eec3df4c16fe050ba6eb)
(br 167
(pk 8 30 0x2b01138e704cd857bf11c7717b5ba9aceac909424b82bc10ace56c6fcc9d78f3042afd1380993d5dfd93076a3a9cb68dcd9287be238bc05d50d971bdd66a1cb58b9d40fde0df590c4aefba9bf3c5719e38861f0cd1611d165731a2717ddf06c915c74d6d90051be699fef1dc271bfdeda33f4e6a21958ef89d5cdc025bdf886cd935ea319e64b7a31788e5fa6a2b5933d4d32dfac177d43c63d60a8466cae1befb8c462e5519f3e23277b)
(pk 9 32 0x6331e109cb00b59051cadb9bdfd40a8a4c7ecc4e2348462d167ce636b3eb6c618ad80f7f3daf32c3a5f99211c3378717c909a25157ca02b66cf80e78bcc699e29a1054b34598ceaaec9733696cc685211d820a998ee19d934d4a65f9b7dbf1e2b9af3164b6648477b6a722f12852531b9edc602271d057b262ce9998cdb3da267f18094fbe6bc1e6d7ca149094c3360f7cc69dec9ac331d23171af0a5d5f99bc1748400a12dae054d10503097bed982b5dca60bb1b7e73570776a730f38faa0744a5d8182a6ab7e0faee575b39e786617c14da1f16bf23b8768624343fa338dc338ebf5341f298ef04e6cf62022733c5c47c6f4d633336ef8525a886aefd345f267f99ee383325cf4bf32c765b0e94d34ac7c3b998f109d734f666d39ac8539ef9648ee34706a3a609b9ccce8c3dd8ebcd7c0a1713808c7cf0ef55f597)))
(br 186
(pk 7 31 0x531ae1aac8fc366278d77d64852f7adf47653036f7649080b8c7b0728418ea559f15daf29b3e550da852ae31597e09b4062f5081d3d9e0b39e5dc0e326498bd35da1b33653466087f7c876b)
(br 112
(pk 8 24 0xe31ec8c3a59315fc666377aea9241e5b1f874564f45148463f1d97e5b1c97d336f164e314bbe8fc924f55b3e0f7e3148130b8d9635f04e3551188cb22eed2e4f9b4d567ccccb2ac6ef0e1f9aed11ae6bf07ecc711af7f438d754d7697d30778c7bb8c0b66011484a9269bc3805d73abf67e919b849b3b441b592709c43ebc29379a2fb2c8dd4c59014535ceabdda64d94ddf1595463efa670539e718e8296f075ecf1719ae8a9a8acbe93d9e6d63fd88b1d371ee3df8d181ffd07)
(br 110
(pk 0 0 0x0)
(br 89
(pk 4 9 0x7af41c6e4679751db2ee36b)
(br 201
(pk 5 17 0xcf82fd3dc1c76254140cb21597baa3f0152d97756b)
(br 95
(pk 5 15 0x1af1cc4291560ef95b98c5e1d3be439e8cd180ec9ea9a0d40767b3897)
(pk 9 30 0x12a5b08693415bbe69a257d8f0bf4b7969a90ecf3df0ac8ecae09ed1d64caf874c1a27bda574523c212ad954cfa5b116c3533faf0c46e3337a96558959f2495dafc25bfb0d914fc950ddedaf1d8cc3ace0756409adf6021bc6e8cd5752fab6439d46e1d6d5ebb24787a50cc4fed03b100929b7c75c1ca1f7fd85546cf344b352c869ab2714039f7e27978711e1157b3b40392de0ddef6255753780ac8d38af7ac99ee55bec9a076793da2255b96faf26810df7c432abec04be2c955df3c9e5b13f3ec8a2fa0ecf129b86cdeb2602f70e3833924562bbf59e2b8b841bb260783f6808940715afa4f30e5bc105952c53695ccb03b3e1b0dd0ddf65c1edfe108c0ef1c717cf4c6cfa9554de022be0b6a22e9b382d70a9d84cc71b89472b2661dbf2b17867ad82cb98dbbfec29468331d07533d977f1dfa15d096c336abc5344a07011df17e54d35b038bdadbc62f4ebf67bdd4dc9501c1009ef77d8bc47f050962b7f842c98fc37b25f4deeaa777cc71d0178b7f84bb459a9df3b3be3f67c0515eac6efb509e852397eb045e0727e7875317bc0f8f85bf0a45e7ac10f06cc3af2303b383)))))))))
(br 171
(pk 6 29 0x453a8cf458820278afc173f220f7cc72f98a31ba540c4e0ba38a8824d377899b4d44a63bec3456576ee59bf4460c4e9516e13ab5d82870794c309383d9334bd2db7e67)
(br 179
(pk 6 23 0x1ef7547c7ef10ff1e72e6b6a5a55af07de2cf6cb18c6cf736b8fbec021d1734f7d859c239582e872b8cdfa8823b)
(pk 9 32 0x33c2ff1ddf1fc52fa9517b5b2e235729819871bb7e277bccb9fbef1b7d4e73f95dfa36999ec7ecfbe457276ef6793f1427954391597851d51c41298b9975b1fc56d6eae647b48dc4ec78f807cba85cc9b2faefbf45ea5bc50a8820fb261d063c521c8c1cfd1d12ac99cb6315a547e2f77c66f795e68b26c672114dc6e599644a622bfdcaa296a9bd423f78bb7e2bdb934459ac90691ed78cdc663a695d92d28bd5bf46754364bd615faf89c64e3acd3de6d3aa1b2f8e59b24671632f34b32f2540683fb67bf1d1659f577da49f64add14b4cb85ccbebb2687007176d80f64c3bc6256fcb60f7bd0ac380e7215c2bfbd19662703bc564d0ecf2b01e2084395fe9363f8422a208bb3d19d8d734871597d17a54003caa176faa1d9f71bbe8fb4bf5420f7dcd12b349cbee16fd10443e78efb4450d16bd30acbbb44787ba9acfd2acf6c9cb630ba20b0b7ece65caa37102fbe2bc5a67f0aff447ccf7bd9bc7ed24565df22f015bbf446fe63aa8e3b264e3ff7c4676436d9971d955b72a23614abd92ade1385dfbef1978a173f0df9a1c073fac98ccf657610dbec7637df9ce20887cf1b617e301788758eb26882689ae3f3fb3bd)))))
(br 120
(br 127
(br 116
(pk 8 30 0x55751b5fcba1cdcbaad2e4797665c77092d8969059e23ea8b4fcdc8d5e947ffdc6a12b843a329b49fedb1db4976d32494cd76acdbe327155a5971f592a12b97662d2ee369e3c75694828fb43eacb3e3f96df2b7236929b095c741d1b68c9cfec7b3ec921d9f4a2abfc461ded310fc8d8f2481fcbba8af5b94dab1f47a4a86348faea7cf68752088e8d6e630fd0e5652fe9d7666b231f83e7b38e8425b31f4463fcb894721395b1e0b72ea1415926e43a27299ae0312d6e37cf5a701c1dbdd643b0924d1da5d4a0d44a55158d74eb6eab3e2673b59fd9ffb)
(br 156
(pk 7 23 0x176a73ef132c8b5fa329f893e78c47a4fe630fa898e8a712ba69cf23f4a1c1f3195f76ff8d9954adf243f510cb4a65d8dbeb6ba39d1bd35cc3130fd7d01ef975f2cc1af52d4dce78d25f54b3f2d5d4771e87b288e491216fad3b3e11f552ceb97ee35d66209f2e344cb22af50fc4eb)
(br 161
(pk 8 32 0x3212d44724955d51dc917f8352ed9f73bcb096d13226247203a36c9d4ebdba6209b6e73e9d696fb8471347ca60d16b2965b2277fb4b1118ba245a073f03f3b2bb2ec84dac2a535d1347e27891047fd513169ae1f8931b1ecfbeefb50965a6af8ba377127e7b220e92b8bb4a4416d7e84eaa1fecc7b5583f46af81fcf8de276236d1fbc69aec4c474b04acbedf77a0ef131dbf4aea5739558f699659f69067e84b2bc45f11caf976db67c077eb2912e4e5d0496e2619c4116df2531dc5a7e7b8272e16bf8b23c81ae85bfe5b3695f693db6dfa35fec5bf7b65e8a6571dcf6db1de2d3aec79dbb2d36cc1ea13fbdeea3dca31fd1f4473b1d019ffce5b39d54726adb352d8f04ac81a13adf509f3e627c9ed973f1f47b14a660cb413896bbf4ea6313a7)
(br 71
(pk 6 18 0x62fb8f2882441ea7535d10626db1e554f5bc2594cf711cd71f5d425eb96fbb79c07c6227d69d1965a6fb)
(br 66
(pk 7 27 0x7425107a976ddd20b9107ceaae6bdae3eb2436cb84e0c68f1bd584ec54e2ecfc2ecefaf8e3631317c3f0796d105b535da59436a771ed87e1d57c2734835398aa94a75556935c7d3abc6cb9c643b18571fe738da4afb6cd27e8826dfba3)
(br 104
(pk 5 16 0x1fa1ceb9ec22b3d1c8354e6df18c47ee32ee9465936b3efd441)
(pk 9 34 0x4ba8d7cb3678ad8f21ca55b7691ef9459aecf482cb1045517455eab67391c1a85b5d1b35caf938aa49eee2a8f788ef25b65c87ea6539d6d9ef647e94970b6532ecd7271209d75562ef54750e8adad972ad74d59760e038759e5bc792469739c49bd9e1252c8aa18bbb6deac936422563c1a30498fea6d9b63ae2eb5cb60d4bb7384b754bf79405882ebea973ab9dee7fa48211b36cdb75f7b8346fd0f519ab21c0ec2f16d4cb10554fc0ae20f56b069565d0cb9fbd747ce7d03a14dbc1d84ab6795f64b29b4882b6750681ccf08fceba4e2ef540cf4928c25ac7d0f1d5b2cb8fc4af935cd7fff394cab090cd660915b68fad62e8acf5fef13ba70fc5b0ace59e0ee9729f524a9cf626cf8122b13415da7a689748f2426b8eb8b5f36bed2e78d29957627739fc49cffe06aa98db68d883a2a5d014d596ce77bbb51f2729faaa50ea31f4e765cd1372c455c4d9fe30c27e5b369254ed6ca0796c6bc41e746e33167c3e751fac8ba43b5efd12b8c5deba6528c40eebb2bbb58f791ead74ab06af135fa9d494a5ebe627897e2082b8822740536b275e1596dc6c22eaadfe099043f7a3a311feb1e8fc187fb66d8fc7d5546fdd2fb)))))))
(br 119
(br 122
(pk 9 31 0x19fcadc49d4ac81435924d8ec1f049699b13decd27e6143354df947b2f2be792ccc34e6917d12652f63d4cc617d7f974276f2e07b2ec7bf90e19c865a95f3c879263f2cdb259cf03c5e7f1d09efe5f58f32cbf091693614b7700e51c99ed5299bc1a278370a6a2d72402865965cc60e613099c7c03cad3cd53797d1fe9ec79aa6f8b1792121c9b07ffefe1f9ff48f794d32bb5ec78014be80bb51f75f0de79a405883a8f8fd74e7174ffee7380b3cea93e8e3dd563173ecc7f1d73f0fc070eee097ac4c4fa58d2fe55b661b0e95c4a7976bc51347d4b35516fb8cdb20f0ac34be8efaa3d9cf94764db087448752b68e3ce970ad4d4a0261eaabe39ffd9c2ae91bfa97e3f617dc7b6722d3ceb1334dd728ff9e339e5162412d2ca1b6af32d4b75571940ed8ceaf83a3)
(pk 9 37 0x32a783c66f7a2c5ef2c49aad9235da79313783e37069575a9c5634a78be8623dff9fa7842d78ba0cde03a526c48dacaaa67ecc2b0d00d387e02c967465389e0f14b9aa337d91aea6f396d936b25a5cb2373153eb76b6c565afd10f9704b2fbb887430fc00c0a7a30966e5d53563f02a66c7b772191667068b4433307a872ffe55862d7b6caaca5353966f26d180834beb3dd571b1fa465faf69d51f91c0f13ffc47977199c467f4efdc21a5af3ca79880ba38c8b8d1baa4d90cb533d9ddaddc4765dfa2d599ac762b21d4c691fbf4fe332d4565f72c14122aa2eeb6973c964d103f4c0224bab239d72fa063706aeabec4a3ced824fcbfd2cb805888d0c1d130afed9d553ffa96672266ed9ab8cba262f788cb81693dcba8f582aca32fac56c97f6cc7f590348e0f82dd6070f2fadb34abbf4cf23671dcd2671f047a511808fd9c37cb8bc6f1f9c997e76fd0ecac1ce91f9dacefb19d9702e3c26965fc4cb131d))
(br 154
(pk 6 27 0x14cced36ccbf2c984863929812fa2f2d9b2563b3fc4117ed72beb266f738dc27c4f044e060d16b8db6ff)
(br 115
(br 190
(pk 7 28 0xcf6712ddc290c51aac13f23387c2aa30f07e272995aa616f1264f3ce08f5ae6524ff42b26d0ca601e8f0b771d94cd7cb8fba3157a8ac5595e393b74c8d6ee67a18520f94d82fdd933c8d978f9d4561490c1f5908f2e4347c912fcb2c1d798e2088cce76bef04bacf8fcd7097c94c75acc1b26164d89e99d1f18c59ec106b7)
(pk 9 29 0x26af31056e31c22f1da859514ce3d1ddf77b1da6aa59fabe824f79e0a467afa0f8f01f0b77077f394ca1f1fa9ea613de84b29dbc4104f12c13ddf614baafb956a5b6fb772983f1045fb203b3d84b6de1e4333c528bb176ba67b39d731790ff08cf9718e982fb3fde20a0a24925546441590d703c1c6ba79b917d03b380eafb4b9f79264ec96663ce5b7737b3c8b576487424a50f6530d2cd93641c3afbb0aac2b5f4c2b68c6f6083e3b9662f5b8ed95af6ca999e078f81e61cf03ff4b6697528396e1f09653372fb24b050e2098567a88c199fac00753c165bf476c98128f8ccf0e9b88fe53c9549b6cb24772d8ac03894f218dc1f5ba859717827e515b4d4207d5d52ce1718a7ac870ac07ca2f096ea94c52faa79b4872fdac9b1b9e888384530736b8c87128c763aa3e49a369b04b52c8b7c63750825d759107be994f717ccd90e5bee44722f1dfd58b6ea9e2dfe85d8796b6f9e27b4c3a59fb1f81))
(br 190
(pk 0 0 0x0)
(br 99
(br 110
(pk 7 28 0x13ab3e5d9e6a96cf62fade573d6bcaa0791c79d26ae2089f9211effaccbb5ac83a7e0e2fac1279683aaf8ee07b3d0c1de30b3ac9e2f6795f1dc865b0d04ff83a1d7345fcaa6701f3c9b1d9b7cce6ad924d8796cbb35cf62086bc741c49b6af81bfee347d1803fe1d0623e7)
(pk 9 34 0x1ea78f6fe4d8fe1a575096cc6cb95f0305604ce3a0f80426a3a24aa4f882cbafa0e012051f59365da43cc60f83ed89e9a9bc566b72c9b5095f07c872b96db64303cf049dc6cc48abf28b234d73cb5849e8fc5d8fcc67ace6bc90eac9e92198b6caecb839e4d4b40ae745025e95c7b9921587b2e4f67f51bb815b34bd0d81ac9652dab9e5b772d875ec7f07bb5b64f67b440224db0acb61d67f53dd94fc1c6973dd6e8b738ffac53a8ad14eb9d50e7a3f73aa96e550da954b750d4bb8828fa30f203eb158eefe0f3d97d07c6b023fcf5935b8ec9e5a2209cb5776d8ae2472a1649e90c67b26438cec60e3b2a9973c5e0f93c3b27eb03d6c570d1df047546110434d73ae8cfcc6cb91055ffc1581e4571048d415ef0724c368f12e0d51a963bbfdceb72ca3ed61d2be8afb6981f559367f5e6901cfd104eb8b4dcbed9f016096cd21e59fb8658f91f5523d972c9e08101f3edb312b83b141f5bbee3be3))
(pk 7 24 0x22936d21270d9316afe692427f2befb1d7a02235523f9732fb63d2ab2e5bc2155ef69a50e0e09f58ee4d8bd848da79132e19d64debde6ac1cb4d21d2b01f97338c63e1a311fc745e5b6147dff8221c3e06defe88edcff3b0cfa4560d61cf)))))))
(br 114
(br 127
(br 115
(br 109
(pk 6 24 0x72908434b35c765b8900db93b91a5a94b5b04eb13f2a23cb9ea733d8c39cb88c9c3a033784b071222de3c289ffd328379e335bafa1b59e8cc61d2db29588c0ea678e1)
(br 110
(pk 6 26 0x64935d7cba492edf246eb6cbee2bc48afa8c2441a6bd5bf5565a896eedab3e1b14cc3ac751054e550751074c9a0dacbd8235928f59ec365579)
(pk 9 32 0x1eeddcdea9624799565c5f2becf52c91592cd8e1cf1a2ee19bae73d5ed9adc3633e14a614b24772fd352a6f4984abd62da031363be786d2a150ef299e0abda31bc251d35e5f4cc633e7ab06e63691f72d9892eaf77219ce545156f33ce46be99366b4ae5ccf6343bf4069ab71d8752a5663d2a1183596d5b28b2fc1f3d9bc8d5398c56cbb4c8bb77ead80625a61d6b36e11e82595cc9aba8c47b21b3db3e18c935d15b666891ac22fb3d9f0dbcb4c1c0946a5b3c47b3638b3f23d330b29125c3d53d31c9e47a6d6ccd134d1a57cd9a480ef23d19dbae82991adf29f66baa5bc5eb97679ef86dfa36e15f446e64d21cbe99b2d443f31b6544b6a491cd4de5fa3698f0c39dafa66c9b03679e4498f6b8ee3afcd3e6cb1e10e251db8f29a361b799bcbf45bf5952ab75b04a20e98bf21c72373abd9f07d9516f937887d34aeb34cdb4e6c90efd0d97d2d9aed363f2e33f9b18cf2ca32b2684b831769a9115b4f0846da4d98c566f67cd726e53d99b63ce6a61b69a2083fdc1aebee9aa86cd8beec2ef88caf2dc4af224120e36875eda6e8e556517)))
(br 125
(pk 8 29 0x6b0918e512264cd13c8d7cb26f06a98b46e4273cebb6639c4b6b5ae9350e40ad71225f025193eca95250ba271e69b9c5c2f9b81d096b65326f101e0521fa89f53b1e63c3369f0335e3b2f57dd52e3e895d7c399a32b17b9b6e6d59f7757b0ac7261dbcbf467a01cae98253693657d188d353e5ab652ac545ae6243dd658f6c9ecc39bdd4be88cac723a35c4a060d59f1697d17d9a6e76c21b3ea6ad3518cda6a70eb64f62d31934dc9c15e38c762fb8ee2713fa2fa568ecba1bfc96f81a3119385c2b03ea12ec9d5134379f0bf5549a0aa4e6e077dcdc93487cc8d6c80fa85f5848313773d61272cb6128380fd46d06ae992760cc8e4d813f4579b57b6657c6e957226f05d9b054b32dbd189bd8746093986afa2fa3b97)
(br 110
(pk 8 33 0x1ab21cda738c6bebafaeb5aa5ccaf767cc5349bf77ab26b6e549aab7470d687cbabe23536986c75fff2da9c3a5f45a0c13b30461dd2597b89a1cb6f481a31698ccb8eb3e23692bef22ae9cb95d037645f74d52e2fa2d6cdb225df76521da7104ec01ae97b9d89509772cf3c90d4e5ab297276ba6f699a5fdce1b16bd8e7ff39c1aa8f214d184b66be96a2d6539c19cfacd5b08d58abf28732e06151ae4701959971d3497d8825cf51fff41ab0baf97eddcdc88c48d7cb3319766136c9e4c865b7ae2d2a9ade8269c21f2f351ebdb3ffc46564dd23d5c8f4746ae0535ecdfa5337)
(br 109
(pk 0 0 0x0)
(br 175
(pk 7 23 0x17663fc8496ad63b6c83567fc094fb111f31e74825f73cecc7f891dcb9054fed79f2e9ee0711044afa0ba8d2a3bb590d4b7935cbeb1867c4b6cb90397dc76975f7315926f12eb665d830d65d9b44b8edb07ddf16b49fcc6432db097d1c8affcdc17d1b0aa8beaddac0e15e872389ffd)
(pk 9 33 0x6b3b32ec968dfe52e2081dfa1b8c71ac57a2d2a6f6c8eee78ffff227ced34931236ecc6d5532e7d26d5adb0941c95c235d8cd66dff35cc694d8f3c996f9fe4a8286cbe479d77dc377ff1237d4b9fdc88dbcc623e9b5f7c7042379777c4156e3b736dff984d52eefa689554622e01a97cd1ffdead8f6ef54b9561ae0c94c71f4a6076ef129a39566bf39e7483eff835235e21b2cb1e57c2efff1ddf0bc0a369d7d886db6933fc36d2b731d761daabbe176acfbb2e063152531ba3b1d9a30d7c75c8764704fe8d2240e6365cbb1a4bb12238ac1ddfcaa2b316f26d851b4dce20a1c9a04a7c1b31a0730e2bdc899b0be3e81dbdb2dddcec21052f9dddf1d891fedc47462ed8b997265c393b2ddfdfeb2268ec223eb4397d096b47f093c9b489594bc4ab5bb987456c7bf40ee715e5f45a9ad70bb15e7f0a4955a5f45fd700eb67a7f9ae240caac39f22087f2bd160d3d094aaf6499bc6f313af105029962681fc8b76135d85c48767fd32dc9a8f99f2ff31039511051bee432e4de5d839a58ca5835b7849a63976882e725220ffb0fae27d6f9f43866632389f1d90dccb61d2e4bbfd2ee5))))))
(br 119
(br 125
(pk 7 30 0x18e797d0b8f9c76f26c0797234af8bc48345601a2cfdd18af1cf6da98e2911f0809078ec78ac4bce614304ec99724c7036d58f0544765c6e1b52dce850731e0aa705c7431b9fe24d478c7fbed9b6044d2d3b035fc99326c49f39e2b068ed97c740a4798c936cd74b7012fc5eca060a8ac1adb4d6984b8436d98ddce238b43bdf32fe88c9f55)
(pk 9 36 0xe8e077e9bc9b1de598bcffa594cc4768b0029f6b7ddbbcb394f263cd55b2e951dc8146ae6bfce718ffb2963fcb2a8b22cc59886f1c9affd30493c36d9b2e01c7a584a1fe96175fa342340fcea5a20b661b2add746093fe20bf534aa073fc0a18afb2896d4bf415104b7d3dfa2b6cc36627918b0b6a82923e25513fbe6f0f7c79a32d5634cb21b344c4d3f2c8dc7245b531e0a23172abbe8730b28acf686312511b3846e12ee3c2326c4a55b1e17c74a87b3c894c518adb5415ee3dfbe8826707898c2d7167f1ed564f936fd1d91ad9955ce6e03b28bc03894fe6738667f882c60d3fcab2785d972d15646b66550380827f2896c9b930adddf4416cc124a5501731b56eba8c24d951b0b9eb345fb13220b0e918e24dc2b63cf0cdf288266e9ccad6fd1db98ac74d23763d9724de2cf23dfefd1a6d613cbe235e1faa0726e916895cf8e8298e8f2be498f8dff226ff732bea59e1c212ebc73c4887557ab04d3a05048eb666777c191040d34fb8b3a48d6cc053cf203a582655b51b85cb5db))
(br 97
(pk 7 29 0xd63b7a19d6809721b8edb225c68bd52cb934cf6dcbf0bb9c4fc28e28f510555e814122309fafafc5ad1c869515b259cb26cf4df8427cf8ec461ae65ccd35db60639d5a3b4857609cf405166b9762b6d98e0c4f3b26c022e6f2197209d3d165c90d6f925a4665c34d2aa1388db74b74701030b834bb2ae798d750e5b0e9ee67)
(br 115
(br 122
(pk 8 27 0x33e2310e03f5357b0b1d1b3eea89f15824a2f85c4f6af19b4cb5622367b1bc9e4c0ab25ea12bdc46a668b3e7a238a2f85de45f5558f7dd6f84a9104a12f25da9dd53dde2430eb3e03ae922fb938a6c109d9800a4a1b07c9b1d9dc8b4f2d9965a8bdbb976fd14f999b60982c66ce5cc1a70c107e65f4763a08c492e1673058486fd2999fcc247794f918ccd844ea72cb694b048c7aef9e7925d5096536d45f36b776497d39a1c8b55398f627e44623cfca2ec5662f2f08f7f446ca8635c9b1dd39a5c76dcd91a7f22455ea2504fea8c262ccbb511b2afc462343b7887087ca8de60ee8d6eca8631d1d3856cf39ec979cd9e27db98ffa5fb5cc704e78ad4eb729919544feabe8fdca330944e087446b7c29f)
(br 110
(pk 0 0 0x0)
(br 112
(pk 8 22 0x1199e99b2c24a8393cb56396459f2cda248d19f662df2441f2fa61c790e92826dddf4cb05f46cac841f6970702689a613c09e4c44f6d7cc394baa36fcb658e11e561319367c491a28426779402bbe8ead92dbba54a66a852ca6630e987c3e44a3b7d60e8d60f9704333111a2db34f13dae0a5bc333904afa592961671e5ec3a2fb8200896cc567b37a99a29f03b824f5b9972fa953d9b9609adbc9b72c460e8b3c98cd9f038ee7b27a32d56e5f448495ebaa235b65cf01d6e490d4671d1206b8e0906a0763874f734502bc8d78f27d963d03baeab0537a9ffd)
(br 89
(pk 7 25 0xd63c838f69eca5ab9a54cd9b42f815b8c7b596f9e9e558ab7a6f4399f5f71d4e3e427eb3699b01245189f6e63d0e015f71c3de7f53b0efd58e5b214982beb7d6f8e9ad98189e05ad9f41493149666a77ab17dd71af6a525bcb3d966791997e2fbd5926eaa9e9609ff967f1caf9aa82a965fbaa2f8ee0712fe98e5f4744b4c56c1)
(br 92
(pk 8 30 0x642f44a797f941f3c99b15936592df653e6f1ee780e2c067609953094d0c4fe97332d80cee5532e99ecc6070c5ef27a2c33054da4f45d2c4a683b1657d30998b24569a435b17a548745f5149633149627096e292fae52639853c5e9a3da5bae3099f64623bcf2faa594cf4ba81534f6de093cf5b2997e4f15e16dc6bd9b287459859ea4b13dd7057259b24d71a0e21ddc9ec4d85729b21986676c22f13f9516c54a645a7f530b780ebf367246f19bd0f8a67bedda68b01057d12b66f22fa334d63460d1ced6cf2ca7a3b94cebb6a9afd1b4ca792db2126c4a41332ab24bf0388b1d97e8dfabe8bcc695158b69ea7e67309c117d17d11bc8beb392a963ca9b1c074d4488cbc9a5f728770260a7cca076e3b1d)
(pk 9 26 0x2686f6b2a9e48c19b43783199e60516c1cd37b6513f17080633d92fad9a694de1c19e9e3c020924aa8a7bb26f2fa02d994ec88dfe59a23efa68d2ac020a34a8ee496d4f267b594c9eba34f2b113c68b4c57d1fdedc34d1b479a231375b4ccdfdc1c43ca33218c985fb767b67ad9f2d4bea546131b5f2f9d72353e3b96f997ee57c18b2070be8c0fc4ebe9ac795f1e4afa34c479078a13e46c4ab3c99a395f69929acdacaf911b2fddd7cdac14862304133e927dc0ed91dc4a726cfbcb2ce98be79023db58e890f60ab7717c3b36a31dc469b120f9aa8b2dbde4d33158769c790d86be0c029afd07d2a0e2b24452d052c9a28a43292da69a66326ca3474d2531fefc211f8b698fa85f46d43b25974d6980d3c0446838744a9caa177679886dad4e334d2791a21edcf2d5e8c0a827de5315f5319ec5b8cd9e9f230396c363b9572f3))))))
(br 122
(pk 7 29 0xaf955fa3b068f73ca66d1693ceb94ea2e23632ac790765c6be19e7da652fee75256da056d4c41e44bd157285d8bd0fce6245a589f6e479db65c4e6ba2cc66782579070698c9f45a31e56c8acea7118eae8aae727fd713e5f118eed340adab6d9f1683456c54fe11194d7d)
(br 160
(pk 5 24 0x10d1b244ec842acbb3a55a6ea659cb7bc1caa170bb11c2eceefaeb6443afc56fd2e59e3b)
(br 177
(pk 5 18 0x9e75d198bf40d9090c47ca5c8383a9521972c2fd6793b5b2ef78ac663b)
(pk 9 35 0x1ac7b358448755acf976d3268119dfd824311f33126d2cefb9f89a5f2c3ce739507dd1f28b22e2b8a72caa47b6c471a51b5b083512966f12fc4f8a33e0819bc139e4369baa6a2b2a93827f4061ded3c470360b5bd2307cde2fb3d9f0be55c8f61d15834dcb0405dff78072e0e0f43d0ec181cb49e3ce7bab9cb335f1c4e24b913d26db04825342f8e0711c9352c9e8c5eba26aecf2a598aabbef5c5f6c97e3d8f23297f3cadde80eca4475bb28ce6b9954b927f4b04baeaa5864216eb1d95f789e466e7f2d911f1c16e3c14b2fc82af242ef83511acb4d0963f97e31d7e8bd661d820e2ffc42d75eca789c48bc0f68f1cc7f531c5cf4487b8e57daaf6adbbc72a589fdf2ecab9f144f09bac6eea2b1a3a2c64c1d5a46a545a2711ae5b263c5d3c864d8bd9e7b14e581977841d7123b4d642689e44fe9048bb644f140e2f23cf7f4118cfe5ac4a54564d8340ba9ff9031bbf71ddf011c835e82df99ac1269e9bc6efdc22ff78247dcc4ea0449166bf4f24d3c9fc5f2d4cd02b6c0c30cd6dba94d18b5909145db23107ef01f3e67c0c6646f7835771f2e87))))))))
(br 154
(pk 7 25 0x2dc6efea1b8ea33d50e167c278dedf4cb2d6067ef316fdacf98518913ee6733d1d3be06aed6d7e08b7121d6b96ed7796497721ba359f4d0dbc4f78ed97365c861d033b89ab5ef13bfc5ae3)
(br 105
(br 155
(br 122
(pk 8 28 0x12ae504db8f4234905776e8dfe49593082e3db8b4098fdafba596e20b8e332edf679a59af98e5bfcf8b5e2e8ec5524e5219dcf66abe4da57657e8b4b56bdf6f2cf224b2666636cd2994668286ddabf067d48eb4e73c9ce790146405ed11d6e916e8d8803943ae8d4ba41cc71741d5b9f092cf73cb821dba85547cd64c5f1997e654939e7cb280a6231e088d1995cf2d94f88c041e2627)
(br 186
(pk 6 19 0x46073fa513755f72e91ad78d71ba7c0dc6237dfbe718afa6c996e4fb281bc5af4d71ff8654fc4c8981ea2269ff5624375cbde55)
(br 146
(pk 8 24 0x5c15e541bd36cc5c46923645c66bf0933d37546b752d92d83137deb16fcd34ffddf5933a96e00e3eb12e73bf82fb16b8c3655ca0935f3e1b3718b80b0a559477593466bb25bedd5fba4375b8bd051d97255642f96b0aecbdf46d20c15c19823dd2f2a2c9b899fc722d0bac98273eff0d9b3d2b300d41c4d8e6b86dc6864d0ef8fb4f90bfbc4f7e954171bb64fe478f5a0ee26177686c0def5d)
(pk 9 36 0x18e06ed1db311de22fbecffedc26b8cf61476e52e5608d7e3754ba46817dd64c0c066103df2c99986c0716b3d16a1179ed64c72d2e6ef5b30db9113f7733c5b6e63b1257081966ca336bde2fd75d2f78fe4f65ad048241be1d2b21b016c9e96a62fd65c0cba4e638ad1becf4b2135ffab8aec7414bb52daf78989740d9707def44cb27ff9f059ca24f6eae36c803e5c3bf911c25b652a39608b25d4f6788e2c8bf564d8baf702d78bfb260967936d9899959f0feb09e899ed659f356ad7ebecd1756bf084ecfbc96a570d80e32891597e3b1e9bbab5eb7085a68deace356ba9a2fbb5fb318de47fd2e396ef593612bb3e1d93bf7498e272e998b98200f1bf79c177934999749ead0d95f52ddad781a6b3e3b95c471313aa8ae2789f8e376b06f9f5713e12a8f7fcb7f91d83d01c76083e49d6b261b2b8b9858975721d9862663b13beaa6157719fce32eff89cf6c143))))
(br 97
(pk 0 0 0x0)
(br 115
(br 122
(pk 8 19 0xcfe6f4e60e33efba49ae07164f0b1e072b879855728a5252ec993f82c26d1d055ed4fac84ae64fe09a25b65c5e6b8e8d75be3ae8d30e0fbc99e1ae3b82360b21d1270f6b21ca0f9e4aad91db2e046527b9a70e347fb90cb31970a7c29128b15954c61db70cecacf01e612558f83612733d21dba330808c28c7b598ee23026b93e2a8a446f22df3296876e1cb0474e71f03f5)
(pk 9 32 0xc70bfb27a66c1e66d99eec726f3cda6727924a5baad9acdcc36e75ca1d46688678261658f7077a83becc3fa35e0c3aa583af2d980d24ca1e6cec98ddf26d7cc7b72c983baa95608962094da8d64d9e9530eb701a780e6e7926aa8be17c9e5d4a9b56eeabe5ead1f3c893290d6e179b87491503b65cdf7ac6175cacf2a9ae923a8499d6e5abbebf5f63be79d8578204608671f1d2ab3f3e3675ac99b56e1afac566e01c7413d65abc0eca0472b266377dd68c2302f28f83b9f0d95cf6331719525f6027967cb5730e83a5f83158490e88e0a9669507a6a2b0346b767c12c84ea7683eb255c7ca6a9426e7bc26b0eb5c12797dcb2d98eeefa7b158d70e8a45c33f1c769b8e8041e13565d755af2ab3e77edcd7731da1994d76bd9e4f6b033beaf825b85cc39424f65e9f))
(pk 8 29 0xc73cbb5df1d268560ecd0960b0b3f9462c639b26c1459b4c53561b26d91c9e4e5b3e5feb3672a0f86093a2f4a78c6efa18609edfa4f67ec9e52189e5621f7c8c0be5c75c8e31eae4c51fca2d3cb5f365c63ef05d54b26fd65c9ead024d0e89faa20805c4b8df6ea02956d6090cd1295d46d1f4d16e504e7cb26b97bc7a8821b753d95f3c9824efb0111b684679572b169cc4bdecba68e9ef2e44e0c657a4f042ce2d3fbab2e5b31eb5d220b9b4dd4af9e488236d2065cb5bdeadcf075adf215e78195cc44ef7b2e4f3707))))
(br 155
(br 146
(pk 9 31 0x4cd6298278efb8961718593e3372ab059ec7a545ef404db62e29b5c3d7f59327ff827c41249b9b1db3158b5829517cd2c9811e8a6d7158f48eb26cf179547750baa4973768faba09ea1756c7593b26ac9a4224120f6dda7268050840f09362b6423e565fdbb8c7ee76ab9923608d12efa578423b14b99b36936ed2bd0804fe73cfd3b8c45f096e36ee17d5d85da4d8eecfd6279f2fd12e763cb3314d0efb7a8db12ee4f64db770dbefcd167d3097eaac132476de9504841ab1ebf733e9bdd5158ee5e7b942adbbb6a36aa8ebeaf7f9d4136cf2ac98aa2f827b4122f3bc559ee7b66688135932efe47b826a983f78823ab8c9094f1c0c572f8f48eed6bde29a027105f70133c1b6994545f1dd0a6e592531d965f77f0ee921ddbb94db4aac263c41769213e88834a5dbb5f74d24ae8c39580791178f615b5c1595017572c954046f4a4911c0c154d611da78726241dfbbab976069a2fb0834f47cb931772aa2cae064904ce31b91c37255b52645f5d60124c571c9921127b178769b0ec6ca555378099bf771b74a7734c5f882136099589e48256ddc939237c59f49a279593659bc41a04c0dc65711f085ffb9767b9461c2e1bbd26e1768bec9a3)
(br 134
(pk 5 15 0x18f1a6a956e67d3de2551d9ae252dc1306e09b19f3fe3d5d73)
(br 199
(pk 4 9 0xe6e69ed9b08bcc67f3eac9813)
(br 116
(pk 7 24 0x171882a027da63aecaa791dcf62bed8f7f27ae3eb085cd7177feb22ec951dd209d82ef4546e5ab3244255630fadbc84d135457d65beefe381c0cf69047719152dcfb8e5dbb40c0eb2d2e552f824080caec2d6e6174f165ce4f35c0cbb71954af4a8db33fcae4e0fbadf6a56cc4edb279648ecf8b24584a367c05da23b665db99ed93)
(br 96
(pk 6 19 0x2fb5b6d871dc623d98248e09577d9f431c35a7bb04ea939ae56baf89fa81d81d74a7356aa809bd)
(br 166
(pk 9 26 0x3f55bbd72fcbb31c41792ab2b5b8cda4051c7ce2a826b225013a522ee2e2e82771b105c7fe2b8133a2ac5588098c49eb48b76976e3498ae4f3cf54270ded9c63d1d893fa5413ac13163dd545dff6db65845f2fd5a05f701371b1e68364f366639aa6f597185f3b9a38fe55c6d73ed409f866b4cab2fbe476c4c731b70ec4dc9f90df370f69b51671c0e2e459d7d8bc9b3009e4ac98d287b07458ccde726ddcaedb7189e573afb1198bbaa5c926f01f8f9c7c98b6e6966d59daf26dd28914a64a6c9e109b9e776b779c98ea557f077ab6cd8463c293d8425e51792652e78ee2088d26c7249354dae36b0b8bc634729ecf18d3b6d8bf9a6efd43bd932b78d95f95a54131635a7e1027d007b5165f87d04c66e6b59e9aefbb8f980f104f2c84da0d5ac5e95459e834c49eba2ef5e36bfeb80717e313f6cff0b97c4f3d021f7b427899a7195a4f52a20ab9389fcc8b3dfbd93)
(pk 7 28 0x4410240839966e5f72fd8534ca013ceb528b5bb94cf68b2cdaf122b4f0b8734f6bcb3127b3728b7f31989f4667301c073e89318bdaf7dc2e5f835b2c29ae3b26951c6254d4e1c52e951de6a9662b313e9ed16f9751985cbb6e4411dadd8535f719bd048edae576d8571b34f59294e1cbb35c4aff755d449e89f2af11deb27569ac13)))))))
(br 127
(pk 9 28 0x2ac6b035eb0e7856c62fc6ff2fa9a2697d52b1f695bc542e6db5bbedda1d2fa9a615cab8c6660b7ff3e09fd01ea34fa84b3c79ecf97d551eb66555b97d5d0ba2ea663f39fa0e2edf69a0ca51fd1954b92facfbef283a31f8c3a71f36ef73b281a68e5184997ec476e09fd3ed7d0748e12e10eacbac7b99cb1e73c0c6e9a5f5b63942bb55c15b0b3db538d42b5e5032faaa2faa667839f46398e7d2db9add1bf5840e5f4b93c81b3ff701af2fd6b39c5c679f4c6d7f607d43b021126ba0ebd7e7648cdcd945f46d3630fa9f3d7dcbb67e2087d0b8bea13f8741db3d8cdd2af90dd76ca234af39e8cfe3ae4ae06c255ad0b61d095d757885bed6d8edea5d79068d2ad94c76d58bf498ae92628c1231b9e2d6b8158ebe4e35d5614734ff9516d7226a3d62e85dcd73a3093a96b3dd5056ba67e6ab9f787663c8359e2ebee569afe11bc8ae569af5cc60e122acf3db3e7f3b125768826beae7048eb772696b0baaa55583a0e9d83118fe77c64d1e8eb08b5ce7f2e47bf19b878b3cc6bef507a209e8ddd5299abfd27)
(br 190
(pk 5 23 0x7f6bf8dceb262e96bf4aa674d1ca14c3f623a209f55a5c976cf9eb044e4f)
(br 119
(pk 8 29 0x57158ae0ea1722b71788f9917ac46c381ee676c2fd11cfb068511f68e4be89f4f03e20e7a694d5a4f459bcc397e4d8eccec72427d96a7ccf88232faa0d04db9acf12797d2551057e9f458bd9e67c250b3cf66f2ccbeb6c15339fd2a0e62068bfe412fd1d9dc0399d8d614d4609f1b4f26d428503adcc5f23b2333f32208ee7083f240fcf354777c9197e566106b3c614f95babf5421223d67f1d8b4be8bc9e85441570095d0a238ec9e2f94e63e48c0eb1ca15104bebf534778f80c2b31eba2397d6bd358542852c9a6a17f4763f8ec7f2dd794e7104c29a67732f01b96391d0b26d7da8fab5b6598ea2de25515876fcaea3e5f83b0a61f2a8417e3b8e7b30e174d51045afe23adcbe8ed2a23e3ca3ed6d8345f21729fcdcb8c776bcf7e85a5efb63)
(pk 8 33 0x460778c63d6ce2b67cf2fd2fa60975e23de3034a919cb42b6a62396bcc38364cd702abaf1674d450d93796564e2548cfe8fb5f19cb29a14be9e71c16c8d1f689aece6e2ebc41e0d69b6cb92cb3e79768e4a65f5f22b9381d2838da3359f987ac109610bb5b3964c5e29a8adfbf719f63550a127611d45b24ae2b7dc1de67b7e954c2b9ad0374606d9835827967dfaa16484cd4a83c13acca4a61d79ae1778966239aa7992790ba95b6d7964f8cd712bc59f31955cfec273cc4122088824e5b46e6c762a2ee49956fb0ed632795d75e4b34a9cd9dac67ad03ea3385bece5b5d35c4ad57bc49e3b5662084b67dfa9a71aeaad0218a2093bedccbb012ac675cb3ee304ebbac7ad66ead03cf07)))))))))))
(br 127
(br 94
(pk 8 29 0x3bfc6478e4a68fa9d42c32cb4c774aa0acf1954ecc870d9742ea5138e79f6d9199f951cf4cd72cfbc334a2f865ab29509b29effb99fc790e6db4fa93e0c035971cd19f322777c2ea521c926d519b8b223d0e2ca9da79e53abb29c7cc065d7df3e3ee874f84f3467939b99e67ab9ccb5da4397e726c2534ab2b77336e0dd7d656cccfd2cff642ca5d129fcdabb26bce4fbec1bca4fb0f33ff713faf328b82fc67db8cbb9ad31e39f5a03ea5b9af61cd43e905f4cb650a2bbd6ccb60f81c84df352fd5393e01e5465d2a7ee3b0c9badc6533d436ff5ca7f2dbeda46e4da1c538367da6d79360794debe53515d865446f668b210ad855f5080cee233715dfc067667c1c87254c89adaf940aad2d90c2b951b73e5be2f8c9af0794cfa13279d)
(br 87
(br 206
(br 114
(pk 8 26 0x1364aeb3d0be23d6955bb4974b719334292a84c72c2c77cf09bd6158bafcb7e617cb46918eee3ded9a5dd723d3af5d42e2bca6e727c860bca33c2e65ad94f53a0bf5ca5e4a6884c3395359e1937894af9eeb1bea74defd2be3b4db3db67b354dc865945c9d0b157d51b4c427354386e21c5dbd329a5d756973176f63318e483e95c311864bf1f34cbabe8e7e311f5730d8ca6137a645f63e9a92ba64a97c1615db88e688d96140b4386f46d35bebf793569378dda67ddec1c4d85f57eea6a9ee5030de6b644681b77951be87ae45fa76438b4b51dc66b7196e459c336d346cc47a1bba88ffdb4b7d62d1ee1156ef7966a8df5973c32d66798ca8df480cd61b78b0c0e42680ac84b5369ed92e8e5f8f80cd76e377ea3ecfd327)
(pk 9 33 0x1944e68b4b8bef156924d77385c13a1362c30676639996b62873d884fee655f4e60e6b631ad3ea73713e2fa9dfa0f4ab58b4be925cef1196977dedc1ba1dce683737bf4787cf2745a84660d09edc1beb67989aad2e3307b77058dbb31e7286fb667afa6b6ddbb19d59e5343887e67367974db736d0eec60da1cc46d21f599328198c1a965c60584fb6e6d354ba88d17b26654386ab457d359ba131d50ed69fd2175f7db059e5a6371dcd31beb36d0c63d99c687414db06654fb986e46fb8f72bf4dea527dcc87b7538275f52a43718191e23c2dfa438dc56eaa7333a1b8c8c6872567bde2d61b297d3c39bdad64cf72adaf31069a492e86bcbb3058b994c79884f4c760705d8ca5ff5681ae68701b8d5bd42b13fc7f73ee63ed0439645fd334fafa751f061769727525f73db6c9dca593e3367d406af94e164e1ddb6a70b98c07ccdc57c2706fb847e7f1937de8530c8d0e6d9b88f59c6d111d68afbafbbe90e9aa569756b211bb1b243319177ded6c931e984e2fb4edb27d92ad1297ede35))
(br 192
(pk 8 30 0x1b43bb265464c97339db93e9aefbdd20f9a6851f09b9fa43ccf27ddf51f03648eccfe70a17c64ba2719e190bef539d5f68c13e9079d51ac9f896fc63142b3c1fd62fdb90c770d9889b32d6d29a23272fca623177bcd395ce0dd1868cf46de1bbd7eb8d423b2da1c32464a0afcf2b328ddac9f07c0c1e46d92c9f31acdd950ed332f3935ee478d327a90dc94e7ef070192a645f47883d30ee649c33cdac2746190b0c9a64e8709f259407edf533e679924d689454afa0bf780dd44793ac9f181607df1b3368eec8466530797d64a9c9db6d37bd9f5d1eb4c339f63cb27c6439741f27dcd88d7c627191709cc4db5d63ddf0b82c4aa53db9bdeca0f1a86db286d4ed99394e655a8c47d459d23d09f2afa0f942d6879d)
(br 185
(pk 9 27 0x2159e6efb6572d3a7a33037dafa2fa84c2fbf6ffe63ecdc1c1f21c64fb3664e8c46862c8da9cc4d35a4e89fee318df8c591bad49d4f895ef00c8c3464a627d7d0a74e6e1beb4d2740cbe8ca9c771bb6c9c03fbb18d45f4632fa6d67909a94648df6c85741f129ad3e6927d89ad6aa71714c8c1baec5a1397c5d838d7d9e6943cd11c0a11eb1dc189a6ed34efae791b4066fc618cdf3e11b699269562fb4a6ad3170dd9e1f33d09863ce03cf33cdd341fe6034d73b0e3e3d07d0a6d75738da56e636e78ee2d03fbcb52694dd45a0f9099c61a77c18ee433279b481d86035b47f28b675e74d7f94d86d22d7301f287b0d4a8b5a477736cb0d9fcf69909a7c46ca952d8cc377ad24d6314cbe7bc6c95199684e4684c16cab2b646f9f1e9912bb3035d707e757d3f)
(pk 8 29 0x2f4afa4331631395f032cb651a894b7d333e69d4ac2be73781cb74f99e5b509b8378d5a7983fb7e31a41fec26b9ebe99e1e2ba719e76dbafaa731a3d6318f2895c62bf78864fb2b8cdee72fc7706b9a84dc81d0e69b260b8dc7ecf53b9cbe82cc8d2b607db9659f29818dd64c9f45a848f4d5390ee73a3ee0662d929926fb7a0fccd949cfb0b7bcb2e653e3dd46e42b789f5ba1c6547c4e0a9cb15f0a0f372e36c93621dcedf3c7a4f8ddcc879a0796d9e658d4ace338e7535f653e716dcd7d01b3ca6d798add208525f516efaa76426ab917347db26e486e7058ad5a647bf994df60f39c2c6e0e01dbbae1a3))))
(br 80
(br 154
(pk 6 27 0x4e856af859e377c8948c10ce7abde1bcf7f89da62502e859f73ab98d286c9873521130e373d15992136185dc63b)
(br 199
(pk 8 30 0x1e8a8c8478307f53d9bcfe2d03b0c1bd217ca0d555fdb4e780f6639a33216652b3d6988dae1b9a5b58c26ccdb8656dd2d36972721c4b9923087a193ee73a193189c6ee777cf723defcf995d4ded781b3e23326369159a49c6343844635d9e8976273a745a7a2b1dc22591b89cf7e131adc37cfb0c7643b4e683353c6751683ec331b4bb494270be9906cf8cf3216756b83d34b2a930ceb4c064a7323e3197ab8d3e371245c9ab5e6f3d1696cf63b19b3c65cc275f5423769e901b958c3203cf3664ed24fb8ede35)
(pk 8 28 0xcfea8def3f89c0f21c4fa58632111b87f9bdb85dcff4f8307b8cff71a35db7527c1894567a076163c5f4d36b8d93ef33d75a6111af07f66d9385c35ff6ad030b17d942e2727c6cb72352771a3e0ce7bde4389c19fc22a17d85d644610fd427c2c185c49327a2bca070c90e8ff32cb4cbb01f1bec32361123527626164addc637508c8657d0e34cb279b4c5f43cb2607f67359d2ae7302c0550e0c07c6252e84b4661a1649c6f4624e0ba668534a79405f54f9f60e7f73b4ccf0789747d426d2d47703a6b29d91a9b88c65941f6e659d11a134319fa5340ec921ddf1afe68fb9caf8306ec9bde2571816c40b5d38c6674225b939099a416270fcf8f23763)))
(br 111
(pk 0 0 0x0)
(br 100
(pk 0 0 0x0)
(br 73
(br 185
(pk 8 28 0x19e7b2a497ea147b1631d09370c864a9947d4e0f2131357d319663b8b61ac79e44a0f90dfac319ca655a84e327aae4d1967eb33c4e8d5868521321b5b64f2060e174c81d359798324e4dd6257583652b85cbb2f9359484c678c5f46337732131903718440fda04e7e6e13afafd6f31a62fbba9366a9edb25f73c46aeadbb33c84fce71f31fe7e0c3fe448d5098e37b94375738c9473938391a8dbb5185de33f73844b573568ddb4ae0d436fd29a147225d4e1fafa0761bb44a8d53e2313b3e4265a96c8d41c650e2e8fc1f0d8cb0a5ab649b631ad1937f767dfa09df746060e1bb8d6c84c461e79109a1dcc374f81fd43d27198348cde5aba909b283db64fb9c272f84e063fcfb9afa333a399edf7719cf5cd21338fab649abe8c81ddbef)
(pk 8 23 0x3732699a2693bc63539faa964f9e4d364c37ef894a7751b8bece93ee6ad6d834d1b8949b50e1be4dd1c1f23d3a32612743995d41f10f0acf27f59a4038d430fe364cba4ee6c435534331ab9c6fa43b3db6ad2748e4e7977c4a8c46b9e0fb25df235593ca46e6ad738941c539921c529b264fb177d9f6799e6e13cd17dad1283ebb33c9d6bb2b4bbc5b6c901b17397c61272ddb4c59e69320f895d54fc617d348396dac6e4e2f8cbbee30ca35393e251709c0ee6c3ef0932711))
(pk 9 33 0x17d2726c1f31b4ddf63c56f5c361773bee6b6ba68321baed74b2d607a49a4a621bf6b99cd94320fde4d0f1b96b4353864be06ec67e8f90c1f7307a9f8c374382e3d3f4267bc6dd69f19e6f9f00c9dac956b159b90dfa32ea4fb990990f3a02e3dbd55bee1b4e9bdb20badf1e868f2640c15219c63243ef81fe631c7c6e487ac9a4e19db3f0bf3726515b790e2732b10bed57dc1c385fd91b9e6354c9d7df79d0c8bbce4a1385e949cf1f3f0ffab68ea0d5c33af56a31a46bc19a66d4bb2936d74c64d559373d02939ad94f7ef1df0ff4d5ad6cffbd95a7988daf2bbbe172adb27b2f9349407d5eb88c462e497dc565d6ca75cc84c4eea5b5395fe319ebef680d2a646d67ccf270bb49b962af7ecd43717ddacf9b5a42e9a8725594f0e9a95dd5b25a8eeed4eb58ddcda586cf81cbea7e35)))))))
(br 123
(br 152
(br 121
(pk 8 28 0x6eb049e1b06c3cf60adb7493bed1623d607b3b99aa9a884c087a141f609f6362fa2884d9083ebe9a564e361ca629999b6772b8678421302c23307db46d07d247c83d617fc6fb29a352cb0bf4bc022ca49260fbe5b792077f91b02c193e518e2f809efc65a8ac7729b59b4f6ad2b9fa0d01fb6e91a184261fb321477d6d2857d751de853ed19cc6c5e4269e2fa6f673597c863d4d9942a568be06a136b093c46d6b22765570bed49424e430123db019c2f321918da87f4028aebe6adb30551646f93be9c7fa68ba9e5a69e012486cf2d360e1178050c7502ce6bd2e2ed4a03b619f6c9f74c8d67560909ee811dc5dcd2b2fb63)
(pk 9 31 0xbe884d3c5f45e9a8ccc6d6cf8c63607b39361633cd35e6319c731f14f72c8ecde038c65b0526726fbd9759bb52f4d7827bf99ace535058ceca5e7cb28bccb089a5e329e52b482cc632532326ddf6d9b5e583df1f373ff6319f67da307cb6f416e6c2324fc713d7d076c633e1a52b3e0be64f38d7d8c6be99fe8e4d0671d48da5fca2d7740b0bf74c994ed3b6e8cfbc0f4684c2f0bc4f3b9a47b999e28146a0f7598c1afb05bf5b66bc11597d61192d884c0cb6c232d79403e451a2812b8bc7746a3f692726a4f6991ef91249c008790ccea146b9582331ddb2573b2ecb6612799d823b3227b0b64bb7bcb6c16584f5f6147205fe8d284e6934bc5f4fcd2193f6303d18c7063b23732b93cce1f1bc8f4d4726dd6d647bc516599b4bb2d9193c640847a996a5b27c14ae57c929a9ec66235b660994d768bc84f49ad3569193d926332bbb5374c02273f0cf09e4c20f21323054660c063f4313d83ccfd10994a5ec20a89c19aed2e3ff7ee8ca5903e053cd93b2d90c63c18bd427e907c664660f3ad))
(br 117
(br 185
(pk 6 25 0x8f6d8db7d356e86c3472598b34f37764ced613fa84f349f1b99f25eb8be3256714635b67def10cc9d50e5f81c857ae3)
(br 121
(pk 9 31 0x3ee0345b5e2cbd652d2ead4a84f71a96d7b5ac9b728aee67a79363cd16bc5ddc6436970733bb47bf78a57db50efb6034d19f6c4fe67181b64dee6d667b736d098acbe9ccbc427dba413fdf7df081f514b1574e7a6371c619c4b9b946fa33b566a90c5e78d281f3519c87a633d381b78fafb6590a7bf4ca8c660f122d5a9c86560ce9d6e952fa426d23b81c1a7ad6ca67064e1effac7ba3b7797d032966e507a55df4cb11cf62bd3c50680ff776909974566700f2b5a554e03272fc56c3c652dc65f9f34b3fb30921b32db89e7a76a13e31675a6b5e76ecc9cba0fab5dfc71cdac5eb7218f4874a4fc56d8ac1a1ef15fa0ddd22a3229174ab46e46da1bb4ae9ead0bf73be07d46589ef57d1ee0d953ae385e650d639c9b74dca849e06eb4aa0567142c84e4d3e9cd335bd426642fe941f7dd02ba9ee5d0190c210cdd689df767c0f2974eb3529e109f94acd61a89e32a7c521839fbcc69dd0d1875b9ecc84cdd751ce9629783df0c5a14380d086a123a2c430f7a67c1c4372cbe8af90981e540f9ee5197cb390e2b63)
(pk 9 36 0xa5886a1fd139faa619adb9b59963906a7bea2f0490313b9bb4ba6b9544bf50adc2b2064f837cdae6c51fb6f2984fd2fcf95617866f5dad9955a78f32b397d7ea848665b73da55cc56462fea2fbb4cb0d8af2fa485f2cf99c725f9e9929469dd2ea69397d17c1f339e868fd0f0dadf592d67b8bea4a42598d1fb3e3915a6a642f58c9a8a17d283e330bc3c5dc93197d2fca57acf9575e736eb5996cfb245f7ae7a5fa05339d5fac684c07ddb97afe9966e58f4ab6da6e613e4b58afaf15c34ba6b8517c364ad384eaa2bafa7ead98d9f2fcce7ab37bca12962487f298dda1153ff5425e397304bd6532fcb62a8694b2f8350d90988f5d4394b40a32309399cbf552bb58be0fbdede1149c7e834ae660c5545438068a5b7dd0f4b34a97bfd552cf9ba5b633d33bdfb26129c1924f6a106bb5b36b3183edd0d84ebeb286f27f59a52b758f3196c84d0e7df3ef5c5f338cbde7b8e0cf9d71777c8db4e54ab66f5d357a0ee3)))
(br 167
(br 163
(pk 6 20 0x50806edc772207f471e3a3649920f031b51a497dca079780797be0afa82fde1ba4427017971c6c650f936a7c13280f6e540f7bf6614ff4bb27cbea5748873f6b)
(br 171
(pk 9 29 0xa55ba55addf4513527c9135270f34fec6fa32fe813f594660cdb4611e3a1c1a80c3e13f1406b45d031945a72a5d4ab67dadf67bb4d5a75d23362b34656b1c687a0507c9aadda62a6f57ae2fb3ee3478fbbd1373ed2e67c874dc92add749a43c372f818cb9f3dd35d4ddc9dd7df0f8e21c1fb30cfbe864df43207345aaf3cbbfa62c8dc3e3250ab7d35a6b3d657d94c36275482cba377dc0c1e8c32b7348f2c960ffeb59a73e5342babecfb5f4c92722818be672867740fd98a5fd22f48c687c259dfa14d41a5d4381348169a9b5920295344f3942b0ddb8fbafaba07b243e07ceb9e5d51e158f41f5681e59a17d3317cc6b8de27afd3236684d333038be07a323d359f45a54d13ae7907c0ddfdd11817950fb666570cc028ef738425f83592da86c061e377dcddcf97534275331d1e3b96695256b4f2c7a0a0fa2d3d93)
(br 192
(pk 9 25 0xfbca4fb74565f5ef5288cbc6e43974de176f7cd549382cd599f5bb74646ef79d721d8f7ba0a7df7c1f09c16a515e6ad357eb9d02b1e82a9cbec523c47892aafb138be8f78a0c32fec5d20593e1e452f11e8a866936fdf3427f4eb538557dbb76c4e01a1a9c9f6b73d2a6a290fba07cf782593b58c9b66a9a6dfe9ef75c8150ced07d0569d377cd34f9950e13d6e3f50bc59276eb48ca84334ee321cf5ad9fd982fecb5849db1934ba77734bef3e13e99a4c99f62133eeb9935a6db4fbe0f9ba870a5a9db21cd52eba91b4ddf44eebe6ac192ad66e01d3f146395b172ac81ed7b32849a90dfb94ea65c64ac56cc8a9f03eda654383e1b07a0b1492dd5bb581c0ddf464da436cc07db28bfd43b6d92cdfdf31d2a6ef703d425e0cce1304bc8777c73aed99748d2ac7a0a4783e2f4545d3d93)
(pk 9 29 0x5fbcea14f1c792c99e49b06162bdc89198e9211e3e49daf702c6ccfaa8053ffb94de02c18348cbc2bd98db3de043c16374582987f55531cab823dc782b0da2d9f0f50922c7fd96cf7978f32bbaeaca05d524b9c36ad548ddf713b4c8d167a00fa9bda6550043cc1e32ab665b4d7bc9c02f59237fd56e38572a0d97b1e5db70b3ef74726ca6d9b9cf727d16462f815386c664aaab4c6eaddb5938296e1e9acf936793344f72496fbb5f7fa66c1a97d0dbeead2ebabaa94837960726da6a1249545f232fafb3d16f4bba1b67cbafbb1fde37ef85bfbd35ea7e36b247e5935b8f53e02ad2fb94fda109e681e5e2ac5a5749a42c982c661b219a2cf9e9b7f5f74a5f48c1c99dcda96be0590e92df27296add3a9e9197d7dfbca5d989e284d8c106377d80beed23d8bb26f780764e291e3f756efe9bc0da14a992281b006dc9f2a89fd2fb72247172b1d166f29837f4b63f26dba876b))))
(br 102
(br 177
(pk 6 28 0x1fdd4bf36954560d3d9aa636cb1cca8bfa39699bc7eb1bd22ab96637724da7a6727017950e7318d775a2dd3d1e31eb35838ceea393b31cce4f3dcaa4f8fc6c3b4d97d)
(br 182
(pk 9 27 0x2fc90cebb6cb937f37fcbf58dd7d420aadcd6a67197a6a040c554ac5084f2954fed67eeefd95c31b2bafa848d02d9a2b6c9f10981df72ab77dcec06f52995d7d2282dfa426a14f0a942606e3ca7da797ed97dd827f452b3668a4264f82cbf718181dae19d6e2ac55955df67796c6d780f14ca5e1566fe8bb2139a8cb2a5617a2a57ec7ec567d3cc75f46d656b6cd48135df77a059d58dec6bcf4bb60b282c0ed98bcc69ab767f6c9c109a7b05522faa68a14ee8c7f231b3884fbe9540caeb73304fdd270ccbebbeac883582564dbb405adc9fe427fb3385227ab8ee4f81b98094c0ed62f38ce303db014d7538c2d352fa3af14426bb19f3e7db8d1e8bfb41aa7bc684d92ff4038e1b5af4d4d5393957e938c853edcc859f5709e0759ad3f946cced0201cace46b1d93)
(pk 9 25 0xaddcc56ebe5d4297d1141c0107ebea97158cc7ec5b731cd25704e313bafab515766b31eccb74ab5b998cbc9b2b41a3745a847727d6ee6d6aed1cbb6bda6db1d94c5d869564f8cd8f7dcba5f44e640db372466764f569365f50986b21302bb2b93cbebee338e2545e8526d8e17b1d68cc64ca84dada655b8dbace1b78c767e1f6ebf34ce4e3654ba29342e8167429ec776352b5e337e884c9c8a64d72555c8abe8ce9e8f09b2fa2fca7b369ae17b19a24265738e55b6654fbee337daa8bb15cc855582d97f32fe8cd8e638d7c7e55733fbec9eca4f82a334262a8d8058e9b13d4833670ca13358342177c77b9a79b78e027b0cdb884cac27fd0cbecbc0627a10389e6592c1a9763bfeb252a648ee8b2eddac142838fe3259b242919bec9bd623edcba17cd6d834368659e2937f7213549f68abe8b207190699cda2dfdb570093c84ddf26f1c952fab77ab036424f946b676cd82b765179fc6702fb633985f4ce54fd93)))
(pk 7 28 0xbb757185832a95cd76397729b59f69a798dac2f7bc34633b0669e726f22dc6f4012fdd0082d8e6f318ecbb4389e05c52ecf4aeed67dac1e8f114bcdccf8ce041c0bc3f14ae48b6cb2553ddda6f3d369d518ecc60d63d68046e9b118d9ef5f42f753f)))))
(br 125
(br 114
(pk 7 27 0x1ee39342c6484c5c043d739ec7745d9c7c64074f9ab199b96cb5b04908d5adb24ec3b3d7bb082f8d4b18465948b4c6c12dfebe4c5c62b69808e484fa9d7c44260b21d92c2ba11b2b2509c6a2f)
(br 185
(pk 5 22 0x1e8340484c645ab78ac925b35d9f63bb44a06628a27dd73018cb6655b6fb27aab4cf11)
(br 94
(pk 7 33 0x972b8d4c6e705ea4d7233dcbb2352f50bb45a01c1e338d56925f6fb845fa271dc0cae252db1c1746a7b95dce426c2c17307398cb05df0bbf5ba7bb9e288d0e11f36cca695609b4772b96d8e6ee177fa843c28d5521737909e5)
(br 99
(pk 6 25 0x1f6c775f2ecb675f620c4472d5b5354da495385b1d94e169d2ab9163e2731f502ea4c73d13ecdf70880909a35)
(br 87
(pk 8 33 0x53db4a8ca693ff629ceb351bebb4871907d5a82b661659c230a331827c216ed8a67b5cfdd313fac659efb07b9d561b05f6c1aa84e74310e75d949da68aed35cb22b56976c43785babb5536e5b8cbafddccfb22b3d2b5a9abb4565969e7cdd251166b993e5dbee0bfdbd2dcbb6be330817e38ad7ab44e6785bee25730709477d256e6bb58bb46637689da62beab633c644d21d0faaa4db325275b26e33173b4c4e5903e1788adf73d0606de2ebe8a0616ad6e89dda039a6f3d8f8c4c1cf7e83dce9a9bcd72c89c4a7ad371aa44fa9fa9d6b40ee6b703f905e35)
(pk 9 39 0x1d4dd1746a0332b58bb048f7376b3edb062ef91c4e2f6b0da3e5de11959e866aa6a1dc0922a5976daf53b4cbec873af85ac9a4d433b704f1a297efbc48fa1323f9f27c19dfe708fd5ac9a3e688bec113b3e6b9769225c8f8cc5039ec21326d1ed92fc0ec7807be2ba36cdba6bf3e4d2d6be66132835b9ae213e6e7ad1098ea0cf24607e46b31b5e2f1927d560745347235a5dba6bd9ab51f35db60781538b8584d170b2505d82f4d305c6a00f2a131791b3df63b860909a195d9246160581cfdefeee13be0649b702e9cc4221b6167a62a70f1718eb08c2d3e07919d73da61b7d9eb5f30c3ab8eb94659e1736b24921b3191b5c7c2262c15bfc8b27bb9f1286ea131707d4b50bbe57da64367c9f6b5b81b9a2c6bc63a8bc4a6bb8d9f035bb2938c2febe2e7329b5ce2567c0c666ab8f09df00979ae3bec1016cfc7ab290738fc24798fe730b563127d4e6ba3ed917fd0dbea0387b4dd60968e8ab085d0e568385a353d5ba5))))))
(br 117
(br 111
(br 171
(pk 9 29 0x62979978b42f9aa55d7cd2f16a113f192a579098a5eb1f3db29cf6917aeac66a119b6db2dac579353bc4fc636db8578964d736497e1f09ded0a5f4361705f48921ddcccb6b0da159b6df0966d39cd4ea579ce3eed509eda73f284e5f05fd4f6829d6dce34262bc5f2ad64c4418d286cb26227b64834d5f190999c4aef85ce3d26797f655ad784dcbc656b5e9a4dd39e2fe7c67c5f9fb84e742db76b3e2f9d45f1cb0d1b123faf6c92ad684ce6cf8b73e6a2c98dd68bf6113afa38f9ee99e2bec5d4bca1a711a844b0abea13e23e6499b423352ed299c4a6b893da5f43624e9093d50a5e63e9ce327398cc25b216e8be4953ebc2f2954f64f3e538a4b625f59f8e2d58e71b55ea706cfed8a7d7ac9d6ab89227f58b990ca73d4ec25f909b259f17c4fc6213ad3705c06c71c6c978b1e6aab7688c5c7b9a3de79cdacbc3317ad8730f96af915f9ec9ca1796dba5a8ee6d11f31684b19a85266ee53d5eb89d9f0ccc935f3ea50ed96fa6376442d29c9d7081bc9ca44ecf8662f323db2b99ccbd7e6db29b4cb3599e9b2659301f5ad2c98cb3e39135e3499ac458e5b15ead1bb3cbe87)
(br 101
(pk 6 18 0x7fd6d3ff9870383eae57c7fe3d6c55bfe3e1affae5297ccf9b865af27cf0c8b9ab71974dd11f49d24995f6bc0ce3e635c9c1732fd01e63d62273ad1ba13)
(br 87
(pk 7 24 0x6194e60d5d0eefbee272be7532a767c2f9e6acc684b7e9bc0a5dba46a9f8c4e13991b95f6da3ffe31e66bfbbbe6d8339d6b3e84c7186d4eddea176b9a131973f911cd5a962d27d4ef16db12be71fdd6e2503569feaecfe3c76f53e71e27d79941c3e728b584cbd52a2fc4facf684dcd866b42992bd9306f9e33657c90e037eb6facd)
(pk 9 33 0xebe03f2bb5ba1b35d098beff1cb5e851b9356e918b56ee5032e9c682ad9b598d2131bef30961c97e79fabe9dbfe2b9b9cf3e5f81b0647d09d93323b55c426ebcc4421f516adddcd8b3edb438cfeadb0bc4b7eb3e3707b4397c0a6895f378bec7844ff5d33cb56cea62ff354f6372fc1e4266f11b085f4261b77cf66ccc50eff18e976db3e7337e33a90ee65f484c4668752f4397d33f0b48cd8f109984c7296ff45f67daf33c84c44e7fe471bb918c5b4776cdbaaea16b109e910c44cbcc482d284c3cd9c7fe46f2130db5b9b3e8f97e5b618df425a6a57cf6d2d7b3c1c335bb2895af0db48dc720721b184a324dff213ad05707b17471996a3718f740e71adad2e1b6b172c9b0c0cf6ed1bb48ff6de1b2b0bf66aa12d974fdd78b63272195f9856e5a6f1785e1ec7909a7c65248474635f55bb286dc62fc2872fa07c1d9f187fd3198574e3c79c6ded78f9ca1742792314d0df6cd3fa1127))))
(br 155
(br 99
(pk 8 28 0x3982faccf372ab0cf63d8d9aa7f896531581d9518a50d657184b6db2145bb4a6b77f8cec9994b55c46d345b98fc2e1b67da469c9199d7989c579cf3f596ef65baa827ea8a2239e4e54f187ac5b8cb2beb371594d196eaa3d8a4662dd5c47e6d2ca7abe308bd2c98dcc36557a1034a57ac72842beb0d9a966551d993248d9564d9e653b42626a67eb043cf6dfea2b466919bd298c89ad332f5a526e9205e36cec988d6eaaae3afd28ad42112ab6c923f15ec7755ebc0acfb486e6a9a6b55a28dd16caed4f26a13c21fe6eb77a1171ac9877d58ccf0ec57a146e6ab9b2486c3b76b5b)
(br 95
(pk 9 28 0x35bf42f5ba28be0fb3eef8cbd4186cafb746e6cc5da61c986eb0cdfbcc393573a85f0b9969d56c24abb6f88dccaf12ed21703e785ec608f3fabf4ee946485f2b0bfdad098c59e756d9099b8c27ed30d9f70fd2c4fbfc5c0cd6cf11ab8ec909e96f771ccb4af5a64fba9d4bd426315eb72fc57b260be119e2f14d53a9b9855f004573eeabfc3afe85a1757a52beff67dd50397e7ac47a7e27699a5296dfeb26a111eb110b7576131f527d42ca7afba2b3e1b692134d33cc6ca2e77dcc45545702d07f49672da6ed78892498ff24c784b168ead5c56fd9a81acb454d34e2c23b5978d3c94d17f350f52fc6b2d20a0c0d9ad237159edfa31199b62cd92f22b77a1127b626ebcf902f3325160f64c32fa8ae1f1d45d2105c0140e0d168ed8728622735ecb740c07111ef6df767c6f64d358e552f846e7d73c5bb25f55b4f)
(pk 9 27 0xfc579d72c8c83ffeef8949f73310efee8a7c9ff9f4b7e93c4f3693e296ae6d6b191d93ec24f06dbb25b6492967e278dc9c84fa9146e2e1567e99f6e9e07c94d709c196c5b63ea4262f9eb3eef98ee82ea62798cc45793ea5230330c9ea1319098bcbf1ecb50299f69d2d93035ff0474ab2223c748b89e7e0be38f7c26e97c6a9382eaa0f83ada576b75a63f6933c6ae532df23fb730ce4d2f66e4c78b01f315e85fe6134d3d90bfc1f508971fa2c25c7c93f4c36e5a03f9ec22dd634e955a24c666a95a8cf6e6395bb21573474144b9e4d94b4bb6c98cbfa84cad39b1205dd10c185da5b32df09aa3b55d542b271f978a5a7c5681d2c1f24b4d644b9e4dda1585f1c57d99fe7e69e6112ac519e0f9aa7b002b4adc2115b6fa8425b28b55dfac32133b29676e3b1f5229df03496e9262501ff9af3e6397c179ff9fd64e03db09dfecf613f09d8c27e2894c63579f7b8c75a31b9b5e92dd9f035519e8c4f8c9598bac5c2713f3e3b7eb4bb6caa499af4d09bcd)))
(br 159
(pk 9 31 0x328d221369109819a28f9aace2139534a7e513f778cfd1ab970b0c427aec99af3b1badb09d0cb2795098ec6ec630fe9fa9ed6631bb4cf0f148a4f98dee13d87280146eddee6d331819652ad6c33dccf9f00764d178dcc7e22650eccbdd0326b2af932ad147203a59af6a9af7b3dcbe91799c7a58e37cf19fba5f4224f95c8657da6271b81b9b3eaaad052eb67c9e55201415dd69e32b5a59fe79eb2656832695167936cd8716b41a8f97e3b12f37198975523f03f69ebfc6d649a955a622e1da94cede122a7edbef92183cd565262e6495481955a59f56a13ca33d056eb4b3fc6498df55212daf37b293caadd549aa4fb4b3fc6e8e497eb1ef40c7565d428e484dcc3bd6aac1df197c0573f4c67c53738da49513f8cc40622f42172bd67c866aa1332a28f78ec99a4df4697b6798f64f4c38f2d932f886466e551f9387e1ad19d9098ad9edecf995aec981e578b2684d9e658acbf37b54d3f2023c68ff4dd55638dc3bd6b1cd06f338ba2e57cb99ee156738a5b033797d27f2bd74d5b2d6f5a6695567c2fa65465b47c5c1ea595f0311eeb5be486cf9979e79c6cf90cb6d6f923630c6cebac7f1)
(br 163
(pk 9 34 0xddded28df58ac76195936dbfd3729fe0d9e1112b348646b264f9ac1f535e7c17755519c9ecfc7c16bd3ff3d34222383f99ac9e3249ba97d0bb3cfc4f2d5ac4f07c8cb3ca63d9327c6ee792c21b6379a8bd3d0524464862bcc534c7d4334aeaaa4ceefb4ee9a46c9f16b9f349eb65920f7ef30c8306dcfff4ab245efd2791e6263e985a6e4f81836639a15ebf61693f19dcc9e9a0f81f2219b3ccff919278193fac07b3ee6cee45d4d69e4a8af4d4de65966e7923386e3ec2fdca6b18e5538db0f6798f75d7c7e4f8df660bb8b72b4b77318c8acb2db7c9a9d8e57c8f316cc9e39b3b1c6e62678afab488de97e07a7b0ee94e9f15f9a2755056279262ddb5289f92c71f86667743f64b4b389a2b7c99554a2f4d58e23b2137bd1347e15793c57ba897c96107e50fcebb33d8c9656a624ad38b56ccdc469f0c93edd319889f9acf1beb170d9f3cf1263ea73569503c9dc89f2c65527c44330bf45a78b52a43539967cd9b983e2dc70bc8e735a8674b09ed4a7eb6da5c2b9ae6cf8c5ffa4d34a0f9740783ea7f95afedfdcdb172970e537486c61169e659263219f2ce56bfcc5f9982e47d66b4fd93e3)
(pk 8 22 0x75062b2637eac70df4d34d62e75f550886e1115b29554ffe1b67cf6299e27e281aca6d27ffdb6651722e421147dda297fd14a6171ca6aeaaa6433a437124a706edea173d1efa49d5c14964dafea57db3652a763847f56bd5611e314b42066255f57686da6fb89ccc563f156a7cf89f552c9918af2ae52293ea7718b9d7290c89f49acdc0fcd0663bd36c98df5924923079541f76a9c4ef53c1914bfe46535b9392bac3bccd92ae3f6f)))))
(br 111
(br 171
(pk 8 22 0x1139925ed9509fc073536909925860708ba765d7c5f31da44fc66d9a7be8711b4a49d4df4a7ad3481033ad012eb4b2cfd5f4a6fb1bee0d0e3b6925df472e771a280e9d1650816e8df4cfca80758e7619980f298d0cd965994ccbfaa745b13207c252812c5f8217eda02672ab4010dbeebf7db0d167f07d928c19bf71c8d2ad38411cb5d7b2016dee81f0700c501db6fb61b74a6466d6ca6a1e19d38b9b62ff28af9082e1ea750addecc96427ccc900832cd3536be46bff43284d5a7f07f98ee754580a36c9971684cb4b86c2eefa034c8963923c492f0883d35927f60eb1cff45681a53f844154dd9846a13683eebeade6f6016b271ec640fe09fd42c96c9a6948dbbb71f)
(br 87
(pk 8 25 0x1bccd4e2d61b65425ac289d92c6fa6a83ee304b5083ea71f2c3573378adcbeb49662a956fc10ce3e319d581ec68770adb70790d1f0350e1c12b6df04c69e4bea84a64dbe41a5fa3e64da19cd4f62fbcce59184fe113e1f03f6e8f9b46d32ce4c9f67dc64d97e0fa686be468e491f0f2373ca192dfd197da730063ed26aba9a203d1ff6ca534a12f86c46e8e794281b9b9ffd5a1380b19c61b1718993cb568ce7f2806eb16a54c98d7e4a98f750988ffeb24863ba68d5e6465f52ad60a7046347cc4ae47f247c9c6ae118f6ad9f26c5a68e4789cdf3507)
(pk 8 29 0x616cc05b6855bbbe18c7cc9bf2b7433a42e06a848e218656b9f05fec726652d7779a992be80da46493ef9a26d64a0a790b91ef9ca6e44eed6cc51d5351592536091ef976e55b83e4db644f86690732bd81777f2a330433434e7f1683783eb19890729793e5f4da6b6c8cbf5ba0643462d16bb6270ce856e451963f923bb579155a9f32a335ad42f833240edc336e48526dac8d0cca0e2d4a107b7849adb08e7c168323a702e8ded5c32c90b649bc10123cf61b038df41f7ca697d569fd86d68aff4d48f98d20239e98a23c0421299cb2fd0a336197d8f9a49f29873e0096a17c7f8f6c3d7ca84cae635348c5e47187280a6b69b73519509adcbe91bd89f03732d5adbbf61897ff9740f8086dba2e1e63)))
(br 126
(pk 8 25 0xa1426c14aa6a7b5b9eed62f52f1847d09fc9e58cc59f1efd89e635f88fa7990cf7c2b03301427c6a92ad6ec13dbab4d354f52cc60381b9ba80a2b39c7af01e974811f33426464e3247f983e2f3f9ef8d4e9aadff40727e12b82e6b0dbac045c4e7ebfb04862de37c984afa4e3ea0bed8ae4f22a3b735d2c57ed7331a1c757d8b819f207a7a28fd3f8b5824fa1d8e8f83d2a6cc64872b53956db17e309f01e367d6e4db9cde2d3fb05f662a750b983fbe9a8fef60c8bb3e065d95682922e6c7d48659c31d1f19168ac926284f8d9f63f10c8c62b27ff)
(br 101
(pk 7 27 0x3dbedfb94c967d2a7f1693609bc942695caa16180f2bf22e8138d1de77d4aeb619fca6c543cd7fe95c638a2e991c7953e03d1f751b80ab50a6284d1537990a4d7a7701d7d1788bcc5eea57638ca79940979427254a4a53c90834c39bf8d825d642577ad90709e3e3bc722f27c7739997b38c2e393133d2b707ee9e30706f1)
(br 160
(pk 5 14 0x6cd098175248cd3407626effe038d9acee5ab2121a0ab7)
(br 102
(pk 8 31 0x3087727c5619b937311cc997e44f00e18f82e0e9aba1bbed92039f31c9c27fd04f7a13abe56b69c533f6e5f80e62e6d9bbecfbeeeaa954b9f7158f52cab17a940535198786393dac9f3563754bd2ac041d6ec352a6aa1178cc67b43d3249d4a48beac04fddb01d7d753fe537a8552eb717a6aa531cc8ccbbd78f90f2b80f2a50998f1f317dd147a2e6b9afca6bec84c05f68b5d59212e85ce6c96420612c1a1ed623b258ee9a8ef16bd4f3fc5214553dcd2afea13797f94d6e66426f299807ca427843d369bcf96a884f981f82f870e4c370a6ad7a2a6bee4f97f9464caaffa732f5bf18da27c51c94c15e2b0bee4ff1a2cbb7f9217a455f94b85228d85fa7bfcba7a367ad5c593327c5c03da7ef33f6dc7a314f1aa4f5be132b68f7e5cc5e426ff9a87)
(pk 8 24 0x34d74ebe43833688d2bcc68afb21b3293c1c5680e5c72693877db405749f2d4772354ead139904e3636b4c053cf727f5a1cd78e0f13de2d377cd591ac706c056574439ad5c2ee55be1b77d568bda63292184f5b53cc2c1179fc1e57cbb300f925f8bc1e023243b961b6542aa7170d1dda7f3283f19ed1e38db28b169eeb15f660233f90f4fe0e3341464cac5b30790c15017c8bc8c194f609fdf3ae3e2b5f5d158957aae68a9c37ef8ba8717e7c2367c223da1cc26ee347db26206a707abff8ba27f8c8e031c6873d05ccb3ec1caed53fe866c1daf7c82af12fd9f11db22d7eb1c67cc310f808be71a2f3d1b9a2c85adfe23c711df247ab5da27b7)))))))))))),
(br 162
(br 118
(br 157
(pk 9 23 0x4d032692bd7085421b9ebde5d876d598c7e5e693101752ef58246f0a17ff83d14696cbfc4af4ddc8d15ed58973fe1485ea6f44a48500cdf4e5eacd5bb90968a247a2efe09358bdcd98703e2751b3d2f319966d1ec254c363f56a2b1ef11dc660f03b5b961b9fcf6333960312a16b61858ef819b8a60182fab1af9ed8f736f11f86dff130ec333d8dea65707e19feea721ee6bfd92f932b8fcc38cd0a8ac7969b74277d3758760e1b8cdc526f51d873b26f7f01f8ee804d24a05e910d7c9877c2b5f5009ec49cdeef0bd37d71d777de0089e3ed0766a9ede8d9d23775c3348ecb42503f5c667691adddd43c254d3362bc72fe26a268571e18346606470ec910a5acfe3342bde5d85beb9ee0b120325c3bea825d5a628f7fc13e261a0ad35b6e15e7360c49489ee89b15754cb769cdd6ba80d880cbf755305fd62d86179eb582cf225c8d031ecd44c0466ea9b8d3c67934ff86c0f66cfff10df9b3dc517e129792233457367b3dc48f44a3775074f)
(br 143
(pk 9 34 0x3dd2db7339aef9c61b25f394df68d9739c4be4c16658046b4d298117fd4d67efb9cbe708cac2ce73d3b35968d65baf6f0f5e1c910bf03f3bb47e2fb99dbec16f8734732d3c3d23e7508482dbbc1a61c72e6857c39cb32d972fff45d8ec5c6f61bf403f39a21b77249278ef747e5594fbe3765c25af3c85db6f4cb7dbdcd7d534b58fd422d65cf77efae11bd1ca6fbcc314d3d1e16f88c3c7ae88f8a0d82d36dcfa436d66ab64d7c64457834cb5b9ba8b94825e43f55bd0585b95c4b9b75420d0848f355b20f7a462b0685010bd32c474f092cd00aeacd21bc4e6de5d097fe1ae145ac36bca6def1323bfd447ff1339b5780c6e3f59b580c2c367f80cef4873d443ddc43234ab27993ed16d97894fccdefd31a52c4cba2beaf1bcc9cb15de89efb3d7369e45188f6c97e5d77239236b73079e81ae686291e86e320b5df693513455318d2edcf8629847df0b642570d9cd17aa26fb85df623327323d232cdce6b539c8e69738f69d133f0fc9abaf78bb7afbbc49ed7a27da697dccb4575c37b399ad0c693d9fa302e2b0cff327fc4c8bd4b5632f)
(br 115
(pk 9 32 0x5ef22efb6a41b75cda85ac1e07279e535e204761b36aba4923fbe2a576028d7c5481a50c9d777c934d013c86c0fec75c17832e86cf20727d77f74505ff63ecbc4b956ad0393dad37be027ed22c3b2ef5c0c0514dc7dd4a28bdebb2f847365ef11bbecba8a4fa582ec1bec4b8ac923f52d348f1df7df7038766ead7ae8abf0bb5bd481df71566f079250503ae8df846ea58e5f26f5df661c51de3c0ab0eef72ec1537032512e12e5593cbf3cebd8f548bb1b06e965ba3cd781ef88f9aed6ea2f5092ea0cbb3c807d4249f453cd286c1d9af83f32ea2bc8f4f0c9de1afeebec924abd26033dee4c38f52c913d9176ed6750bd25ccf465d52e9d62bec327e17f7215f8f52d18394f5980c9fcdff8ef9762b184954bb227582979daf77c99225a9df3d244f7e625d8f03b6677c6cff3f0dd75d57ae7fd6a2b1)
(br 164
(br 126
(pk 8 24 0x2a76c17ed8295d8bba9db7c6757aa4f1a0a9aa0fa9e8fd149adb3dd74ea1b0325310928f3d1f82d1552661ea9b5b0cd575f32cf74d2e8165d55a2e3ce32f9af296284a8b345cfcdd44b88d6dbab6ae71918fd5e8b07d2857bc68f4fe15548301f88dbe31b36c750a832bb5b0d42c4e8996ea3b45a28be3f82d1a665d0970bb8317e6e922bd17bc425f93d2daa05313c86c920b2ebaa035d8bb559d1c301b4baa2f9ecd1151a3b6bd22733fe3c45769786d8fd99a5eff624d4aea19736ea7a613f86f1e6df3342a6975e25d830cfd94a91295effe6907)
(br 116
(pk 7 23 0x184fe33278f1acb7ae124bbb6e69abf981c2f1241c50dbd7bf854a5557e97bca526836dba39c6927ce7912224e948f5615d2a3c6415278335ed545ea03455d8178bbfaeea9760dc64f13e28585dcf20b752ed89b3695d176612f0bcbb3d9a2adee2ad22f2c0ff64502a9a7a6248a99967b974fb3df4e3c1da4b5e5712eea9d41cdb2f17)
(pk 9 28 0x2efa22f1dbc4d3348d6eea926f502525609e8e756949270e5ded974ee5cc738f39998f8abe28bcaf093b3849af1295e977fc2ff4815d2bf197e85f1672dc673cd1d996dab08fdd55495bd419cdc8a4406a5bee33452cd1e22cae0c65a5b6ad1d76d4cdc6eae7fe2283c5ddb50bcaf0bccb6c0fa90bfaab5341a01694738bdd539c506f56e8ec53c4783cbd028c84b6d4eb83534d5754d3fe29f32e85fc6c7814ffd4976f78304a19ee07fb09e5e17bf94c5fa9c1e72631c57982f5db49cc949111f86c7accdb11ff66fa450354854660352864f99158472ee5b512b1ff617b154b54d22fb6d342f5db1e489379eb42782b4ac78cc2ff22529942977fc2c4536c5fd5cd84b1906a91f975f7064bfec29966fbaa515cda965e7ba682a9e7d9be8737f1783192cc7efbff3edfe0f6a8fe0fdf40b179ebfc5c3fb9b75062fea435f8a2ed74db4339b738587f5993f0c47fdb8c7fa79ebedc67532599d7a34a3aedf6893759a079cc2f1e279e8b8ff2b8ac1ec233067786106f13d2f3a3b7cbafb3dc66c785997e2a52d48a2a7605a99bbf30cc1e3b1cbc4a6c7974f47affb605a1816fbed1ebfe6868ffdb620779)))
(br 171
(br 139
(pk 7 26 0xb0197eb22fb85ef51ec248afd841e7b0d807b33df8cd117d05294482cf280b144606ab2951a1702da76cf102c375402458335e012478c1b8a25cee41b0f49af77db33dc36798296e2e45e1a91ee038b5a064f6f74a9425a5b6fab4ef82d376aaee47b985ce5b6f9c7a108f79b6af931e97bbe530bbe1c05d539ccb111ed2337e94c045aeab8d355a8adb3df9b18a2f5)
(br 169
(pk 8 25 0xf20ce63b0dda5660859b090e4f770d1e4c85c688b57261b4f81772652f4a03c84768c56a596668efb94c5dc246e0282b494a1bbddd4a7b615e5f36c123f3b9a3fdeafc52f57dc04163df49141044997717eb43ddb538ec49a3d78bf0cad5427ab71695c8b5317e2152c0b2b04f5f311dcea6e2975eea10baf95e7f868931264b341eaf1a55214bfc24a62d6b49f365282407a48d1a2bf5994c8052b310942e6e7f919901f366bc4bdbf60f1fe52b2d1835348d769cb6df39acd4b1697ea117e0f1a34aa7295185b14041bd25a69fae38b7a1cdead4dc7b91ee7a4a45ff57b)
(pk 9 28 0x8f163d848b47b1ecd7e2d34db796c7fc239922f0c8ba91b56bcb464cb298ece8ea5a93b954bed15df6525364b75d7ee6c15e32deffcbf123525499021ffe6c1a3b1e4c1a9ee8a4761acc7ff38c84769a53dd920d77cd1736e3253ee3f73b4935ee8a8f05da408352e12ecc7b9b9ce3723d4afb2cccb1df68bf095cd15eabb8fc2fd344f3916b43218a3da9d795e45c2659341c96a6be1fed9b96ee598ed928529c9712f16527b9a4368c53d287e8f98134a0f0fe2f8c5fb366db1349a629dfe36d45deb7fc9aa139eb5ac04dc1f7d7e9612bcaddb30b69964781537d9bf9ce2b5ee4515efb16aa43612a76b39d522e3f7f3d93556457877a12a6922ad736328a5f22811af548347623b9b3dbd19755f0e787247be00f5edb245ce55bd478ab72c7bb2d02b5623cc960210a94f5e2d368ac37c37f197367b76a057c3bd7c9997fa56b2932946529028301a3251248e1cc55495a4baa5c39a38b7bb2968928ad144b91ee6ce40d645822a68a95a477c3aa4a6cb0473dce5d7c65cd834d7c6dd98fea916a348b6ac48f6873ffbf8ec92d98df5427b91ed85aebc5fb09fd16b4dc3b0a5dee0e15f86237b7ef5)))
(br 185
(pk 9 26 0x1a2a8dccd7b789b5a8b78bec3f12b4bcb1ab7af5db7c368c4985d88be5e11a257a2425530ff9a47a3569a3b64a68b0a4d3dc7831252f30e8529ed88a5e531b98742a6e187f45959262fea18becbd37b463e68380d5b2f5fe0d756abdb2173d3454bf709b9c1aa6bf959aa236f1d5825cb04f69ec0686c5a2b037be69a38259a12a48b4957ac88b9cfda12b8fec16f38104b1ef6e901d689f1245fc51437256d93c4e42e0d5fcbc6f0e5fd12929937f5da4885cf4f6c386b9afe53652ed7e9ecd53d56c287a0d2b3acd298dee6fe37768f58742a25386095e9fc1c0d4299a50c4e7f2cbd8f23405b61ba3cdab6ffd140eba11e9afe5f9cb769ee3a9593524d3cc5f7dcc49bf60bb8d3ee023775063d8a3deb4bc46c386ce52ff0a26eb0726baab71e39bf9e9560d29b6fbb47561ecd61ccb18f3d2b478ff0a23d8f37c33498bb42fad2981dcdf89140ab9b7d8b347bdf35745d33b3)
(br 192
(br 80
(pk 9 32 0x379b6f429890c56cbaa65b156adf26f5cdee7757f30e0dd57ae2b3dbbedb0689752dcd866f18f3976a91fc2dd7a21fcbb31499e416ea8b825e285dc60d3cb9cca5560b3d8ddd4d5391e89f126e82c270c3fe1a107b597c8a6ee1093c8f4dc2edb1fd3e23ba956e60d2d3ec36e7315495661aa4f773e91762e6bc2ce8b96033ff5152f5873a27a5f228d7c517cab060d2d1eb4ed8de7a738f08fa2fb508d22585f6a6ead625c1aa9323d1fdab0715612baf444bbaa07059cea7b4e31b835da7b988c23fa32b19eb5a11f44730b739abf4872d52b3a2578f67ae89881b297ea986acac341b88f49588d886e16ca5f7df14cc8d68c5c6e5d17f14ef649f6978f5ba7b0bba83dac317a0f37824cbab2944a44a8c16db17ff8065a2b737e84aff06bf45612cc3b9c5f7f05bb55ad66cc72559cb6af1dd94bfd02bf425d12f349903f88fb0b82d76390641943bad6c3237555a49f44d3daff850931735e0c5f3d31058c20c477309169eb75affc1c832f1bd6627dece325cf701fdcd)
(pk 8 19 0x6943e68b37bf88d17acbb5087e279db67912ec7976dd1efd9770c0f617345a7cd224f6cf2c4c323668c33f1ecded30addccc49f6a856d2239b7cc4bbaa509bebcb18c53711b09a46c8a6e23baae6a177db75a3f95a7f1b9e4ab6addae8f50acfb232ae967f1bb6a3ecdd1a45f79df1ff69a4fdeaff2eed9ef0f6fb2b372ee234be1bd69b6e76ccf2dd4d3545f625e1fdeab542d6c307))
(pk 8 24 0x4d31846d5e6361bd14e696afec543d238b598369f18f99b2bf1967f6f31e6342f889048786ad1de65ab5b90a54e3bcda61a1aa7b92d47f53648ee3927cd5732b3a98737809b5ec373ded1fc12f434ea3ec4bd42990da248a8fa114ce7c32d1ce048d0db6c468b82c9a72620ac1f5126075273c50177a72c8d76b567b0682d52e71cba97fa45991656eaca42e357860f3dbec166595635f2fc72d1c4792ef12f))))))))
(br 146
(br 171
(br 117
(pk 9 31 0x1eaa4422b1983471bd0848e34ff835d1dee2bc64ff3b059a45db30e62c8f14b8ef092df2e136df77d2fc248f4b66a5030f7fc67b7347f9d97e2bd5232d7aace8efb32524216fd3a1715e5f007d2e354b99357e59918ac1a9d0df45dbf0310bb9168cb1a652ea7bbd5ba3a153a6ac8f12e677882db30a5bdd4ae34ebd9a7f8b9520d9634ff99db3fb835f69ff76a7553ce3aaa56399de3fe331d8be174028df44b86bfdc8cb13fe2810bdfd0e54c03fec24568b2349b8de5ac88d5e52e73fc8f16625736f952fda48973fdc7149a5a6915efceae6c19f6ff7e9908e689eaddc6ee5922d50b5b13a8b269f9fb032877e0f344fb2d456efcc723f616ff859b67bf8825ebf70a5db4998965645ace345f23191702bfb257182df702089745031efff525e125f61cb12f26aead8e537aee53a2d12624e68ba14fb116ea465e2bc65f26e325096051eed157729d42b1d9623118bbaa1467faf5ceb14dc178d8930db8c8dd25258b30663d480ec8bd59d7cf762fba2936a5dda6acff6778823ffc0afd3f)
(br 159
(pk 5 9 0xed3a1db2d0a509d54ce4bf19c4209442ea8afe11c02217542bb929a2f3913a9)
(br 166
(pk 9 32 0x1640dce255482cce78d6ee1b23c6689837a62c86fec322bcae33170af8adf859515241ffea6219a41378b15d4b84ea1e08515ed9258067fe3a104dac27b597eaa48b8a45336fde59883dc982e6214cdc62ea24f6c5ddca2671d49fa17bb80b7ed23d0afa975472909d17e9e95c4207978531263f54d44c6e620275db0af29e13086831a408fffe47848dcff33745138a7788ab27261bc828544c4a63a8892c704c82841ea0612a14c98b24b3b08b3d2be4123c291dd9262c233068ecd12b1a61717d362c8b5719a2662bfe3d916eb8850a2a74a6a15131effc7f3380a627f992148ba90d1ecec3b0841ae3456fcdd84fc6590a6fad796678d198ac1adbe7a1fd67a2374d1d8c8fcd19d0ee1cc4c66fa261ee45351034bc2bca609511dd0a2b229b84215f34f5dbf2f22ce96fa3931afb0b91e3b57776f58b0cc56293abfeb)
(br 96
(pk 8 28 0x3b19b9ccb1451e6711ed59b7c25eba871c03050c6b56fe54c4d84ff0376c257fb7dfae340a7df5e2f24aa5db37d9646263fa899c59a5508653b166df478bfd29a091656a693f1ff1c8f0ff4d138288ba93ae81476d7895ab05ff651377a1ee980a26c71db9b77456204ffa75ccc74d3ae917dd713748585f47917f66df2ced91307fdc3320a24d58ad0a3b867b7c1a9d22fa8b5e60f1b40f7bcdd2cbab7c8b41e2d5ab482796169d02f9d287b16db0915d0805cd8ec45216a36e43a41229097b9754ce19f9376a5bb8e6bf3b86614a9fd1c7cccd420e7ec2f87fa4494266697e7167ae9a6d979b9af024d7ffd138a4d7f868c7e8ce87bd144c25c7016fd521bfda6f36b3)
(pk 9 30 0xbbc23e85d12fdecfee6c76698918e148af05989e592d5edd15ad5fa7b11dbb85464239dcdbe3b15ba20f333a208524b47d894cfa4046637311db9cff339eedd5495cf2dab7e6fc7fbaefbd2a173a4cfbb8d52988b2a10204979bed8477323c36fb9eefb3992cd095d1dce597dd35fa670d8b84afb8eca902333a694d3f1fe7f02a16b3a23635fb7e59b6f200edb7ef0e17fb6d1459b6c46654b9dda5333ba29d12fdc55fd8fce88b9b734533723f1c1d92aa404c626638a612e9db3ae63f09952cb1a395e33aa58fcee61b325db2f44c3b9a6906bfe4d1b1fef77336cbd52672ac369bf66db15104219d447711c03b5f903fecf9e3169fceb9cf3a7199c23b6aa5248422d0cc3cf7fe9d0778ea207e1ee4f5f4b5e14b9ad54a5d1dc6d9b4cf2dd0dbcb2cb6adf82ece33255089d3fd2fee0b32fe91f944a52f0794dced10927e3a3eaf4beedbeed6d53a8f3ec1e51017f8fc2ec711d3a04104869fd86a43f73b6daf548b44aed4d54ba7449fb98e2fe93fdbf5bb914ef5f1e35756e776a6b753ad36fdae940f02bf101575678d6ee336d54a6d6975a96477796a13ed8e9202249ce04aed3d63ddaf531a3ba3f3746bd45)))))
(br 115
(pk 8 30 0xfcec76fd8fcbb757dcbc2f7b8e6f41c32c2ab01c5f147db7efbb099399f835dc97e598645f52ddf55dcc3b6465a42a933be1c1a59b25dc91e515606760f01afb793ef75d449fb96534f648b08f73f2f30c5ff3cb234146efd977b4dcd375620212fd84a31f975f70ec1988df84c6b25ba247944cb1e799e1c6f6881fff8af32530cf54d130aec048f197d46fed744a394ffa13b40d86a5eb9ae68559bbdcd6561ee737bb8dda60a891f5dbd523b77229bd9a2e60e8a3ef53fa0eede627ac2e61f8e0387e63fe515ba0a7b9fe763cb3aa447b3174bc1e2517)
(br 101
(pk 9 25 0x3f88d4c7345c4b81b29340b647bbd7244e588e6f7e8ed44fea67afb67dd4bb932cc76f73311fdce69b66be238de3f9f88ec754b998a882e62762e810bfa8b1d52489bdcc2f948a951063dc771a9b6c754994ad55dddc8b4bb37a357303d7bd3587aab46a5bfe4d3dcde47da396d903ce8cb7e88e72ca212d7bfca6244e5dbd404bf5fc8cf50d0142111a28fe0c537a82aa4210bc5bfc4704f367b0fdadbcfbed11b1e89fe1bc481becfbe98098d3139ff7a27df66170c717d48be67f94c753c8fc5f1265331ddbdba6bd18f4ddb34318c4252dfe6890c2137bedd79b275fe0bb495fa245f508467acff39b6f2d3a9d9751a99144a50308677a37d8cdb565237a228f68a6edea0afa58cd01919fc651ab78a63ddb62d038a7d51ab154a2b9631455488eba7573ce8ed63ac7b88e532ed42eadd24b5a29be1)
(br 87
(br 184
(pk 5 14 0xd6768a37cd85309588e31e88ee615d31a6172cc2f5fa7b)
(br 91
(pk 7 21 0x7ae72451a894eb9ee3ab15e7fb9fa8962976bda67a7db5e2bcafadeb8ae9101c090aa2ff08fe43424156f15dfeb70d96665b5baa908d6deff7342944ca5238a8de7fc21bb9609e89f22ecae1b3dcf518aff447)
(pk 9 28 0x149fe241248596d7bede9a2eac5454893e62ce59ac5dbd0d19b9b28dcd13e4976bc7ca2fa261cd1e70525763d20855bc4ef532de2e8fe8357a7a2744085daf06bb402bb1298975e234fa3cdf66d8377adee8bc4ba913454c299bcfbed8bbca47bd095b6ed2ea75d57891ea9199e1f4dcca9378cd97fc6f68fae63cc7bd3b0765f895e877faff12e5d754c68bf53450bfe72eb772cc2965225c1a43754a70a2144b7ef89fa5ff441ea98ed1bedd5fe238515c3514bae8c59fe173dc6444b98d097063d7877544a429affa228aae8bfddce8b5a198714dcc828bb4c0dbf0db663b9c9b77db093ce14b773ad49bc3469128bfd7897d96666dccf706a29bdd4ba6be3ee766cd4cefc8ea06d4a3745f68affc55fcd96506944bf1ff1514e2aa47adf840fd1bf9966b3d5929709a2beefb64adc865a9d9cb48215e1510ff443db458cb15efb457e834dee6cf7951a887d11fc76a6e6561191d494d8a9de8ae8a14f99d378ac8d737f0570aa3431fd6a904d51bda23b7ddac12e352fddaca1e1965f9211dbd15eed617e94c56379ce246ffd34456ed7df44ff1dba8bbd746a8a7b9441e470ebad9515cd922edffe47f75171dbc44707)))
(br 185
(pk 9 24 0x144dcbc4775417289224a11ce53a851f8fb10945747aef48e68564863510a210c9ed5cc476bffc7f63d1abdeff4ef535bb973378a210ba893175b821336d9390acf75e5e0848e15c2b11754c35f2346e8d62863ac2ef7839fe691fd45bf69bd3fe14c46ce5179961204f18d48d5b62e0bf541746bfa122724d7f30e53ea10faa35e61c91c179d03df5fb2326feea108ffce17cd39f9a74fd6a96ef63d8694cac78fd9fe041b8531fd40275672c033a15a1a358a73757c3a28083d283538731efed7b9de256c967dacc2b72cc394c3ff5129cb7392106becd5987467ef68ea7dc6a566551398688e61e68a2ba1ff4a353db9b73b4de8ea8b2ccdab72bb5974f41c39873107baa532b1711ce9a4d39614d335bd7bc8f64b6c7bca531ebf8be8a0e3d0b9668d5144aed30e9d42974a60737d98a52f28a83cbf7f80c485e0394a6332d1bc0d788b4bd0a6ad3a658cdfa4ef52999)
(pk 8 27 0xd937d2cc1bea3a511ccb428437f11d8a8520f298684b2fcd7831fe6a3504b11da62b6f34ccc0d8b10db7421bfa9ac15d35083b98ff945486893a2e6643f8ddee1271d488e0b990a6fea9d2ed1fc1cc31ab9b2a840de9c66224cdc84e914affb62ec1b98212ecfd440bcd092d05d1221e13f85cc5ad1ad28a57312d610b7584c43ca4d740c66a97a45744f519841a7e3ff8ff87a8cea7508c3f497615f301cd0e5fcbcc3ba29d4285e0b01451211e5ebf32a2cfede1565ff3312fea854e95de29a29e52edd51fd94f6eaa37c9eda842f22cacc397e854ea69a7d12d02d348f828862e15bab9cab30e854eb6a6dcd2697c7732a37ae8aa18d401e9e8a356bd3afb320f734bd5dc648f32ca6e8a8434510bb482f1aa75d17b4a23a9fd))))))
(br 126
(br 139
(br 97
(pk 8 29 0x19c3dbd3dcdef682baaefb9d5def42b7e712ff6cc42be5a50bc5a1616b4b280f963de2cca1a69650f0bd0ccae7d5ac4f651fe11ee49bae5c0828a899bf4575535ce16b7e6be73adf1bf4a1436492c4af1295349e2f71071ab37119bec8664420b8e534bed35e203af2957650864b49ece199e8f5bc57b6a338418f14f7726f13f7f8e3d07ef466f63dc733653f33548669d63dd91e8789ec77175068252f12ca5b9c4c7acef11942a3)
(br 102
(pk 8 21 0xf72533bc516e7d318f4aab09661b1a963fb0dbc529d3658b7d1eecbc3f939d897fd42af9c10a74ef57714ce4b32fdbf3ddb3cb7397cc2e7d784a5e2458f2fca6c373952ee7c7718ce939a06ca5f2d9777de22fe72ca94955e7873d597daf6ef39d8f341813d1e4eb2ef4bd94068c947fc77e8ebf22fb5ec2390962ddc97ef1577532745e4f030d92af109a693fb18f05b1e95af155fe27a63f1a96db245f69a7691956db4d672ccbf27810717a46fe2f65c52b8b2e57c211a253cbd11ba633344f7754f3ec180c034ad37dc59ac0d8c5)
(pk 9 28 0x7218b3f3863ead33d7315f9ebb2db377cf97ae33a9b9c9223811b5673f1f2de5711f0c6f38b9ff5f7b605a95df2f14b48c4c465744e282dea8a78719d15229e0dbb22d6c2a77c9fae275f9c081bec4715130bbef9782f899bdce4a11c503194eb99e1df26a5bb4ab1f8099d3def7a008bddae21b6982ddf020aa5dd7c7efb4544f1e177f6558bec7b09e996dfe5cfb22e2bdef93bec5346249eadfbdcdbe615362a2b7ae62db389f6ce1ad9d3afe2b026cfc8f72e2991cee7f47abf14d22ed033097ee6f92181b7869abbfbe5977eb2cfb017c9c7ceef9cec40cea8dc30ffa66103bf30c5592c4c7b916625fc54fc705a35b3084ce48be4d16a5b6a03465979655bb5b6c33cb9def1154b0663ea45235ee1b033c5e9c52adaf7bcbbefbd73ef7e2341655bb586f7b6adb339f916268f)))
(br 115
(pk 9 26 0x8f91477a848ce20d3797e2c83abb8e4a6371dbac5986f14789fdf1c5473d178c40e319aea47bec51c7ba3d9c67ef85b86e3928659e96f9473742808e3d53c479788df6e6c05d42f37e19b5072b30c9e2f0a4662533bad484be26d4fc68ef2d1f8a1785ec378b5fe59965a81cce75ed0dd567cbbede1980edf1f0371e0bf4ea47f02eb3be06a4448eb279e8bcc8661599c65c5d637bd00edf420a8a18fb25b5eed4d037da788f37fc99c4da834249ba471c1e1bf4fd7377a281a69786fccf4ea4a91b9bf1e06e50dcb7ec5757bed8e54b7baa6af82953b7cdfb3bd72a57e3f2a482b38123e29c5c7bd98e531c84738b791e2f13e296ff529cde37a44ce10f7c31d43494c75d99cf2e28c30d62ad647a84720f1bd1c7cab23feb86fea9a676123c8c720e1197f300d491f32c619ebee3057d8ccc21ea16fcbb0d835b9bf0d03c5269edf336179db588b7a1b50a6baa7b246f1bf4fe6b331067842f0d1c4c8de2f7b0ca1a685e6f3d65e61be0a9c614c21e0525e2b4f0bc4f12e727a9a76179e8978a116de3bccaac19ca25a30f3f655f3632da23d9eba8cb32337339959847206e6de27efcf937e51bd183e3e0374dd547ff)
(br 109
(br 123
(pk 8 29 0x124db63038942d4d17121bfa9c6597278e2075b93c572fc221c598e294518c64fec73c99d144b0501eef40a1da3cc31f11fac2f7e8ad7cef7128ecb93c633265d6aee638a46f071bf663923d14073bd26da96fb0b38e437ab24c5b1e47a3e31fe9a28f6a6752c9e2d0845e0d1d8104f26946964d3f263c7cd9afc92e73ef6cd2f0eed36d8e0cdaa8e1de46b71976a854e8feee690745147829b57398d151e43d3)
(br 171
(pk 7 18 0xf6576197e0d73458c8a656336ef1d8ae19e48af22b1a6125388b5cdfc53fd00b0d4847b52f39b718d7d4b2aca3922ed0d9e5b69a250acbc2c54a99ef8e23f923b15b99b68f9def2c33233883191fd8d7360d18834165ab24bf6d9fd522d2f63947ff)
(br 91
(pk 8 25 0x1cec33ae5d9ab1fcc3fe4af7b5e2ec4b94bce257fadf3ded7b0fb419226db4471acaff24c0f01471630a38347dfe55c0a038ff1fa97205793fcd5817b5d336debbd5bafa3e7a2ad3676cc75f1c5d8d8a6488778603c5bf449a4962d01c8e11fb5ce3ff31e8ad4b9fe1b2371c47833fcc3ebb9dda75d87a67f8589748e2f919db3f5c0b51ca977f36b8e388e30179cc3fd05aa3b1d4e489d8925849a497b65e6b7bcfe0b7aeeb8d3ebb9d8fa68144911c16e70328ffe04497312e49b5a0523c8d63c17b9d1ef5c2137b5ed31283152f05ed295198c63073dfc68f892636739c91c737)
(pk 9 28 0x11245a51d861d9785bc607db0bf4dac43814f781607fb47839fb8b1285e0ce2d79897e33529459c924ae38e3d97355a6631c7de03c144961d02aa4162195cbf0985972bbf4638632631bc1e3e0581b073914a17cce7f0e12fa661c2f498940f4f699734716926529f6cbed71e8b02d1a05126c66bfded614f6f08a1cae26198bedc6251697eae34d9773809266f6cd4b23d527b816c65be49db71a249d8160bdc44691a94897f4727be940a3b7bd978a36a7be96992e0c6e154b88ef90968b52c4bb9b11fef2f354a702357af08e726f31ffa7bceda60c6abc4a12c6adfc054c9089715ea5aa5028ec72dbdfa38b1fc38e76924c92a736a0d171e3b35f0e2a571858971d9fc0bd2815b5036980d1e63f598f6382914a60e5611d0515f241663fe7bc31996c7815a97f3dc0e725268a9bd848f53958ffa66181dacde766172c7ba8effc7))))
(br 106
(br 157
(pk 7 15 0xea9cf8e98bb9adb078c68ba467711d5717b34a79b606a7218f53ffc69c7bb4396f2f3fc2cdfb5fbdebeddf031cb6c71ff35fbc160d1780d3d15fbcd8f5cbcbf509bdac76f13cb1681bf9e3a4efb38778e4f9d)
(br 169
(pk 7 41 0x2aa6d9772c54765f8b4654b40aefed9ef36bd3a6f7c9bec0d34df26b5e5fb152ed56e3134df7bfbc56f5cfe0ef5f394a5dfe8235765597e9bb6c32d5fa1605e902e288e02bb67bd9623a75167b8b5ad14fec371275ebe1399a7f417526b4f176c63d1fc320d3de590ccae21d5a337e258ba9ade27d48ba7396b593c64df18d2ac393ede8c9bf8fff)
(pk 9 30 0x6ca9c439bace70b7887bafde0a8e594692fe698bbea9c1ac740289761b89efaee619c7aa38fae3d7bc8e37b1f0987dc81e69bea582cbf15a8594e2ee4e582ab75daa5d5dc471cb0b2ce738b1debebc6453b89186fbd16bacd78ffe015db6cc5de3bb9713dc72cbf32cdf195302bff124b23e76f298e4ecd6ffa9187fc6fc50429a32559963b549a4b569a74662cfffb3fe9cffa16b29a7995fef56698b7da9daf731c5f2e646c611ced31b6e6aa5147a763d07e31ee18a7a64ec0ae6c43639da4b98b4ddcb5e8ad9d6e71905df94eeb054db9abb1ce6a740fd5670b42ef0dcdaf055ebc4bf45278ec67f4e6c731c71e761b7abb987b2736594ab7a931cdface71c97e2d4ef7c5ae136481453f3a876a82b8d76f5dd5611ecd6727446db2340e6b0ca6e373789d8c35da3f146729a2a78e2f2d14bf47c5ad2a104b7d4a48ac7eb05b0c03d7a7a848fe113ca979acfa4389bf6df265aa5cb2d6d94526f7fde6b38b77078528f90cf41a37fc8b4579d5694f57708d3e2adc6b3d509dec89f844f67ff7f)))
(br 97
(br 152
(pk 7 23 0x7373e91fce5a6ddcf66ab9b34ae83594de691acf7d2aeca4f3de132f5f13fbe3d651bdfcfc4f239972d04265b59be52b9d0287ede647f75584647099fdd54fca4de71b4cd73b382917cba0972f82a5d248fddf65dfc0dd7e289eebeef9aaf5d0b)
(pk 9 27 0x691f9df4d28ea554bd339b473bf92e4926859cdcd2f27b1c5fe136a6fa6561cae71196936a94ef88f4936ae837f2997be162eefc5d1af9c58594db52529c7c43dd75a6e328e1ff893dcdb1d4a3d670fc6fa3ed8d249b1f6d3464e35d5249b66f8eba199fec5d06bec2f58e853190cde65d74d2fef7a9421d28585a4f7337c7f67db28ed1c61cf17fc78492f490cce49965d1df6c514e61fc5e3b6dfd27a3f0df1fb6f99c9aa1ff3675fa931f8e36cfda5bc3f32ca5d8a97931296f8c93748653c59e531d76f10cae9ce298fcdb889e4790da597098e4d37d84ba324f78976e6fec7de922a78c9471be8520be28154e12cd2ef5e12ece0c0ace3a43b855390dfc3fe938bd05995bfd48e2d53d8dbd3f621f318cd0c5fce27b6df4820a87276a5b99f9b65d0b1c4c8166f992c2851d9cd4ef6ef834163f194f13c9a0b02d74f5af4537ca52b1bc6ffd86ffae13c367e4524a686f4c4af73cb17c3639b47a52adb69ba4251be194f61063afe92186c0dbbefcdb451ef8f37bec169ac47b8f7ebf5231731fb897935645d5316909fd57f73b3a3))
(pk 9 33 0x1cbde78731097084a8f06aa593dda790d9a759878cc6498d2699d2fb22d58ab6d7cf76abc2129b08a9d150323cdec2fe4a18dfa4b52e0d418de8524325d99c69261b495243669edd78bff111e16058921c68cb068f35675da6625dea72f2acd57ce92bbe245bcf703cd1ee37c65840f8f0fe27bb5ee46ac89223dd8c95bf63c0ef1c709e9a7f3aed3250c6d61492bc5dacb3a4782c2f4924cf93060751c1fe694726e19bbb40c2903b28bec7bbfd51c5976db5856a970b03126d58afdf10e7462a5e6fbaa3fe39acc85e9d36dab036576a8e0711e0b0d8940ce26303baac79af15d83d1df50ed5eefedfbb40e1aaf7ea81a2dad8e378c4a39abac6fa10a94b6d1691059b8c737631eebb670f2c3d2eabbe796d7c0a754c6bb08df7b4b8beca75dcdb4df26fd3df1c2f82da661815ef7571e13d4772cd7902bd39092fe6271ad323ddf755fa8149f0a2055db48398eba3bed3d6cbbf5845e24a33898daf9d1fcd28d278b585fad791b9bf1349ef51c1c5))))))
(br 114
(br 133
(br 166
(pk 9 28 0xa5cda6f7692444f6537c7fff1ecdca58954f7c7f6213d4cefbd63bfcfe52e3df9398f6767a29c2b584e4543c99e9d8766fb360aced8a94c296a9162f6b3f95e17a2cf4ceff639c553ce1593c0c25ad94bb199fd8e626722ea453853d6347a7b00f72170ad22711ef1c3bdcb39ffbae0af9a15f2631998d05a69aa391b9ec0c8b3d37cff674322c61c12a6393fa14c53ce266dbf6b3546fbb8f437dd115baaf73899d0a3b23c4219c76577f092cd4b1bbaa0b31b6dac867b18d1c9e9be2b2ef641de39ecf5bc31f7c8f898e27b9ef2b0ffe3164f1ff5aa4ce3f9ed8c1c631595caefd16b0b9c4e8e39529118c567ad96f3a29e32c7be3a998f0dfd90b0f79d1e31978f7899f267786198acc38e4f72786e212c9962bd48bdb7d208df131ecf2ddc77372108c998b88c4ce7f633546ae50ac639586dbe72c0417b26b01653df7e1)
(pk 9 25 0x31d2ef99b7e1206618106786f736f1d8f788db82b88ce76ef8123cbf3d7338b8e3fe6190d5cc4d2692cc4a0a6267066c8589a0cce2d2485f2e316926b398cddfc2d18eb016a80c6e1b858be6a9bda42fa604ebe6c0a9fc56e898d9552f12e8ecd32ee5d132f3def61d9e97e436536dce0b7f01d887459f6dd563f0c738dd9ddf63aecc730d9ea45d14d9cc4cb1de5cd3a6169eb0cdf0738b42d16c6b0cf40b066f97853dabdef1745d5698c7daf71fc7f713dea92ec567a5e15f7dd51ff0cc7e89bf3f8585dee25a744edc316b3810ecf43b677367bff8dec389f319c1602379b98d97c23fb99374ff8bca6ed33bd372eabc5ac2be6c7f8536ced851637efe8b69b591a6e65c2c7e358836090b69311bb98df34b9b19baa3dff9a51de273a9872766dbfea4ff45ba24d53c70d7c8be8b386f91a71026386719890bff2798b1586cbf1bb9bddc53899a70830bc0b3d7223b45b1d4dfef631fa2746a463f479cf5d544c7a7651d8417867363fb9c099cb33db151b81b9bd71aaf7f78d498b0a05074f))
(br 139
(pk 9 28 0x1eb297306924916177c0b3bc43632d866b4c8f311ce0416b8a6b7e797f060b9cfccbf317bc8f0932d85a69b8e3782de6e2478fe24cb54b0fae30c5a73b7bde5fed990690617717f5710ace732d15b1eebec2d7fe7fc4c3881737e9edcd922330d95c24f3147f7b98646a290c776b62a2b73199fc61e381b84f48f39bdd14fee23165914e29d1c9ed4e65b8d34d3c273995714d1f7ae6dd491e627bb39162619ff4622b48f7fd34f66581a3012f19c2dff0b0efc5a6916245af1060954a31cd184c050cd1a1c4ce2d6d7fc2e1a093fe96174d71bc4d5b1ddced8cb3d17aa5cfff163917d51688ef63de100d13121080b15769edcd35e2c754bafc4714043dca96332cd35858e8c7fa378bb5345aa954bb9e9097368982dd73981b10042e89b1d8abc4bf4d6482c477b11bf55316127cf9b08e1a2d6b11b9b73712a5a6ff1f057813db15158bc46f764835e23de119966659ce2e0b0082cf73cc50b6698ec48abf44d4c109cef63dd49af9b754dfa3dcce363a691e2fb2d13c30b40352c7692fe740a45e7a5a89918a7e29d61994f)
(br 115
(pk 8 26 0x100e57ebaa6472f938b090af129a785c13867360e736d71f39b51cd6ff19b9b754c4ba1775c6fc70253d1e73714c70d191598d84723b27bc534086cf2688cc02f73b7f4ed06d2cc40cffe8e47ac80d4b3d17bbed67b91ef1310bbee5303b0c04bbd302fead14bac7538a625d85ee814723bc782f9ee4784eb73178acbb19d8da61df8f63a694c628be22ec19a7846f314d164192255a9629de4e2643c99451237b3ffa3)
(br 112
(pk 8 24 0x1842c7f3d5d8fffe12216a38ec2b2f0e2673c8a6a3aeda451c6f9c5eb893d279127df347f7bcec45bdc2adff2922238df32a8ffe1fd082e38437cf4c9cef5ca3979b637c2c09fe124d3fc08dafbdbd5bd7e804bcff51c5dcc409677fbc98616e8e3d329e37c6aaec32edb7f0cfe796c4c61b47f9c2ccd6dbde623797dc47f15d8b1de421ffb4d2c61b89a71c8604719049a5772c4ebdc04ce6a84b28ee4de65aa5d86ffa47a6f717e9efe48b3b1cf355ddb7ddcb15639cb32c760e1c584c629af26479963d3ffae2badf0d807f4e73b39e356920573b3840bcf37e4dab0c41cce72de2a5a41691cbe47615b28e502bc66a4438f8bde3961bf47667531fc2c1e99dbffcc60b084a6c37e993fcdf0421eef685788be37ffd3c3db57ff976fd0df3b313c79cc60b2797a3)
(br 97
(br 181
(pk 8 19 0x65cca06e23900a35849ace2d0b424294f1246facd829651c9eec85a63b7b67153156da8e178a389aee04818a7395f990ade598355dc6f42ec87605bb99c6ef169ef71174b7e6bdddeb8081a696f86ccf8e37b1f8a9166fe141a1b13d9c6766c5dd9eab0a322b2e6f2788deaa69871547c56c20d15d0cc6cacbf3baaf715c0f645a0351c46b09ad470213c976722b1de28517e9e1c830354719cb4cbbb9d5df892bc9a8fb9c2c7a3de708b128d3c63a33898d6115ae8ba0c12d158fd915609065aa913f1513c12bbd51562e9cb362e9193c16ca413d5db049ef351f0081b47ce0606e2a6c9c9472b8e384162d33b7f5f)
(pk 9 28 0xf475c5e3b15b0ac891a923ab19127095673e4457a2c37d19696115e51c1a2bd0d7f243cc5ca4c53cde16aebc446e3c4f0b02c7a9a12c928e333da7b0b59c42f3d6cf301058f00a3640bdc2353c76c27b3dd1e235a21a52c0c2457a6a2ca3b09882dc6ce1685e16cbb1c66d651cc516c2863e435c895c567b8df178b437c2ca3e502463bdc5aa97a4292e73dbe16a6a0552c6f8378935cd9edccc4bc238b46fa15e22bf9c2fc94f63e351adf0edb0690c8f3444fca40ce2f5e227cd6563cca6fc20b8f8f46f9dc8aeef6f53de23495cbdbf6115868f48b4f78b4542f730bcdf0bded866857697b93c361bea2ad6d93889ec4ec7bd49a44b037e9cbdbc023b02cdf7555dd74716b1c5bf1c134acbdeedbe6a84b6c89e6f974c6c27163f7d09af72fca0599597b5bddb7cc6d9651bcdf096c71481af163cc83dbcbd08464cc6173a798f12cc3947aba805218f4ec1abc46fd915b0e0ddde94bbb93738e0d4f71d82d92f14d120671df2de378df15b6f8ed74211962b40a108ec9ee7711c8e24f7ba2c29ce6f54b2b151906a37c76d942b3a3))
(pk 9 27 0x1183416f10337e6b8cfe5d8c3b6cfce33f720be6e2a5587f6719f0bc5f705a998f658c612c2611ddcdb8b7e323feb1782cca37cc2ce8c735de2fe923e711cb1e9be31b38e2cb17b2b1531fd7e697ed96111dfa7f0d6f1859faa47cd6c2ceeabc54b0ce82f6bf4fe75de25dcd3b4df348ba6f97bdc134dfd3ce4dfb9d8f72681ed92552e76a697e0745922e73d16a056b033dcdff780a8ec2f1dd86d66fcd0df7dccffac21dbfbaa6ac32c27f6b5d902b585f7c67178df8a3ae65b0c0cf719c5337fddd53962ef3db898ddf5d88e3dcdf16ffe8bbc2379767bf686e63d223323dcede28b8e035bc9af737e63299c59cd5736d66b03244e24dc7fbc829c7ef372699c677a9d3df1cd66abcb1be5fbde37737df1fced53d22ecbc7b142f0b51c7b9ccf65de2bc93b51edd52ef677c39a39cf8edf9b6f5dcda8e17c0af1058f78a9e3b40d8ee6df27ceb22feef4c72b788e2677f244164f69a9))))))
(br 106
(br 166
(br 102
(br 124
(pk 7 17 0x47df21e337df73196cd923b89ec3591cd1ad980ff2e275094b0817f1c929d05d45641294533b9ba83e2c29bdc5ee77f9c76a6d45deb219ff07bf4d5b8d15df0622bbe2f63371ab78bfc9e71116ff34dab3678ce9aa32e60f3b)
(br 174
(pk 7 17 0x1a9ea5ea149141bf69a364ed94defe1daa6746e4d529565c4a572c28e38c735f66e36b3a6f45670eec265791945ce1c8b12e2f9b4dc8dc6d3937ded4df22c726dc99b6fcfe14c7c8b0efca0e1ca147f0d45b64fb324eefce3ca2cc1c32750745630976ca2e1934726dc9582f31b16293ecf5d8d14dfe406839b5379d8c89)
(pk 9 27 0x3abfc7fd99de3fe3a411fc3cb37d9f6ea167537cc7fff2c76ed52af3fd86942bc7bea336760d4f06fffbc4162d7c15f57c93cff0823c83d167f149b21c5fc167785ff6f1fd09fe5890dfdb114ef3c6bbb0974de7ae712e49b7787783a410ef51085cc561593de2dfb6df7fef702c297c2ff9a616730bcb19297ed145edb3f92af27f446739f1cc3d4240ea2a3f9eeff76b6606e8852fd24b6c24fbe79ea27ba9ef523a3d694e8b39d5456949e27aff26bfc3456e89ecd536a5e09a51ff6fb99f38636b98cc7c0e36a948f959fc0e9d1dd95178445b565de7b1ec7dfef5ce1361db7d3c7b24c3bb5586cd8a2a6e7f944d51fed52f37c7c8df1c8d454e8df3d8bd8cff3fd3c1a62afe5335f527f93dcdedfa7f9fe298d0a0761acc78c5857fe722e2b73c5c9916f40722e1b18e4c9f84716a86eda30f9a70ec747c5231b36389bc648b3bca6561fc9fe264159)))
(br 87
(pk 9 29 0x13ea513378d9a2dbdc40f4339c9dc2c54e733b5e0af58bf8abedeb974e76dcd39dee73efc6efce73830781c56e607fae773d5527139b3b0a9bf8a6653ddddcdeb8ece261a44d60ec27b51309447713d7c8ec9c8c29b592e63b9c4dc8e385b652833efcb7e9ad9b12224d7941e731db5bb4913d2cc269cf6de5b8cdecc5f77c0ccb15ed9610cbb37f5b9eac8a9ddf45959df7bb1e5bcebb491adda93465197acf68b1ff084913d95d9b30644f7e039db78776e4f3bf52618d6defe38e1539ee734f31e3fe1be4ced443f9da759c2ef9dbf42956a97ae4f4d5bbb41a6732ff7aa2a7e46f8ee4306b080e89b78a276fb7ef8819dfceae21df09cb3d30ff47b4fe77da9f4444d3ade33bd7ae7b21852db1ef4453fd78aa4c8e706b2a2dccfe0f10c0e21eb12ee63e759877e8ee65bfb283f66c244d015ebefc33624d9567662fbbef2c1ec2335adea95bbc5d163057f23b82ae67b5b9d728b5eea9a1dbd3392237ce2158ec2465bd835cc7bf1a78f43b0d33aa5d48537c9e64498edaf1beea4f4d0627f47fc8535bf9d54d5237c48c7cf2fc4ea76746b448e18764975093a29ec318fbed3b737783c5)
(br 97
(pk 7 16 0xbaca4ca14df2883cfe3ff546b2f0b744f437e288503b76b22c2c7b2b29f987664321a3dbd4f14a4f1454c833db5b88d6e763c4fb778c50ef9876b7cc39c5ee1479c763263d39ced94a506211de73b540616d6ddc7feaefcb76fc862f3d656b355b26fc267)
(pk 9 26 0x2c8ef242dddc89b5f38d1aa0b7c8cabbb65fa3b27f543bcca7bc6faa47765596cc1ea5db06b76fc0f214245dba3fa14fde6f9ce913ab9d3c645d15bddb1ff0a274e67079fd9212067651565482c32eca74f1eeb229cbcdf31b099d015261de4f1d9bd34a2a2ce10701637df2127f3d1d816f7976513d06ea8bb5d0ba6f81f3866cbdd1757c9eb7e91548a5dfbdcdf83eda2667614326b67ac00cbcec64e6c6a754b28acd9bf93c7f677542fe8b08b2e3b66ab5ce8a7d9924ff14635a1be07b78d6fe7672c23628525e6cc76a61df542b3dc31da33714ab29944dff2c6732190b1ff083b33b6ae8b374a35bac505b99169c9dad76b5e512df4f09578593c766713e75af19fd126e8a3f1322a26ad192df769653b9431ee8bc597143b4d278df7ad919059cee581784ab3f7b513b70ec4abf9c9ea9610c85fd42477131773a75059be52c13e2e78a0fbe1c5ee388c67b9d0398ecc5f3c8485faf3ab4a6cc76a203a48c66f852396c2327f0b31e3679d0a32167bfa1d82d3cc2323b17c4ceab39dfa917))))
(br 156
(br 124
(pk 7 23 0xe633baa5d9eeb36ee6a9b53bf290def3685f733b8dc712fd862f6ee43630dae21e621c43dfe0797c92732fa50df0b1c1517ca61e170bfa45f94b8a7b530de34e4d8ab9131c2eff15e5361b57b68ec296496632591bb9b314f)
(br 96
(pk 7 17 0x3bee773190938a29ce2cf7cbe17dc612c76d4b351c0f3b0bedff363dea528ef932d4e26aeaf393055bf2f249cc7a249e14965cdb6a71ff3f4a38a38961179c4ff945152fcbebab5283dfd94eb2082508277a6bd5b0ce8acc126fb082f4892a7d3)
(pk 9 25 0x1eb2d2947278dfff20bf7366059751b3446bfd9ccba6453d5989e671493ad60b170d5ff4d3dcb352f1cdc8fbbca263b8b1ebe3b7ee724cb515b9b7745530c63bc6ae3bcb718b3cd3a4688d297ca6e4b5d26210f28c9aa80aa72d4e28b7dc46ac88d79275a58e531596a49b22a3bf6a626e4be1ebfdf721bde8de6c744936b44cf26d6ee2b0ef9dca8a36b94be6211bad0cd3cd94a17df10c1de9facdaa8e5d1d825edcce2fd3b98e75d209a902fbe2e985ebdd756178cf363ddef2f851e74a6df97516863b0dac2a6ca108bdc63d9d13f9b372631693a87ac4ef7f1531faa1ee1bbd2d749769238849df2f1db5842eab1502d473b82f3b1be4f28b9b692d79fb4ca3d84f4682a7b9d09e8dc23b3368b651be6a9dae2e6cc5b2f5cc3df733526352877b5699671c5f3eed577c29bdd52ea63d60edea443b2ed24a78eef9e1deacc6eaa050a4d57554b154de76fc3d3af399f1cc789b8cbb31c915d62aa955828e39da8e6ee38aea6aa5d4426fd1a2f3bee66594727aa42cefc50ef3eeb3e6c7f0c9e382da6e33387f05ed54739cf71db8e6952676334fa9ce2e9c3)))
(br 171
(br 102
(pk 9 23 0xc73f6a54d4b1be3973a3e3210b5e3d33944fe9d1b8ce1144ec489780e28d7c551c288bdaff11beb124fe15ea29333a95428fb7fcc5125c7fea50a8e39bad8a15e6f89312e5e07bd9c446890c70abcb07b29292d42f7ec7f28a845e51c771beebec76fc937d8f6b36484977c5942714594bcc24f137df65dafcd063ede8499ff51a9d6499fcb5144adcc37c9719d24d9d2952ea4d51e70fe468e4569dd67656bec9b1fff19093d6a1529147f2d1fd31448faa5ce9d6fdebbf94bfb7f94719c714451652a632ff28fe26b0dbacb2a111cf6a6323b372245777f3d2894711d42c5464cb76ab7f47f7fb9ba96a5e15e8b4e8c8f44b0dcc7fa107b50bc9aa5509a3833ac7cadff28e7aea273bff6cf16da69bed673e1aa42c5922e754265bc5348b8e3fe12442fff64bb49a457f7f946b49d2863fd4758fa84b2ed299778358a966c966c7f1fe3e25f59d51f71116b319cf95a854078a9e351f73a85bf2b4cebbf99f60f388b477b5baf36127b6692cf4e2e71f648f4bdecf1739901f8e1220417b5387d1)
(br 158
(pk 6 15 0xb7ddccb23bce6920f31d2663eb147be24eb40bff1e9c5ae3e7dd5ae64983c19f747d8e51c15df9bf37)
(br 174
(pk 6 21 0x18efe1266daf2ac7659b8c72e88bc0751cefa3482c7c815e9da071e95e3b33610aa48d3ac7dd11c8bcc751f6a618587bdf1260f3a3d323d528c8498e0e2e09ff)
(br 182
(pk 7 14 0x30f8eff1ecbbc2c8ada4154ca1fb17ce647e9d42532881f7e14bffbf476a9c7158fbefde4a973838fead76bdc82c51050b768977dad7a816bb57feae62d754ebd1451effa4f9f9d68ef2d5daaee8a750b611c4aca66d50830ec7a210a5528f8dbd1568765a3fbabdc7a5e3dd471df48c59d)
(pk 9 30 0x9d31dda71f2c16e67dc19349c716bb62d058c9d103f6812b57123463f3aa515d419b6f62d47f07e67dc5c3b3d05a2b6ce2a9c3042e4456171d9c69c745f78e2d7dc333a0b3eee7df8934a4c75de6fd4459713ee9d171e8482e9de4128b0241ba85225d25927b3cff8c95305b66df9dff2166d9a4bb459ce8adeade5b6a53054da3738d6a84fd249cdebed766fdc726fab31fb406298eeb62cdb2f8c851c748986262997a052262ef9bf7126c7e8935cfe206749eded4b540af1755f77ab2ef377ed2340f4c39f1c1f960351c63a48b91606c7e301baae771ab42c0b1e9917947054e22d092346132a1459fc84112094d36945665de0b297a85ff2ca3b1c19effcff03091b9ecced36ccf4a6078a6385a857e8328b99ec169d145473ffcb76bc4f71bb4dead137533b8f7e39b7e8b7a8a1703bc9dcff298be38b68c8dcf6eadfa271f1b556a75eade5b6c5e120b737f95a5dea1638bef2c61eaa20cf2771e62a0a63df)))))
(br 181
(br 157
(pk 7 22 0x6924e2a0ad2eadfb1e75fa2d3aa7bba9acb5fa0d469155b0a559e3b6fb82c0c8b866d97688a94e685dbd039bc39061726b3fae77cf5b7ef35babfe14de27629a8629d56f6ee0b7f98e8601f280f3bac3de6e189)
(br 178
(pk 8 25 0x11f5dd6470e032f8ff613d6ee67da969f282ac9ab3ae8b6f2ef7db1e793f2c09d7c629b1fa91fd3454e856e3b281ed5145f6decc123b99290c7f91defbbfd14c397ca5cda98825fe8a2bf90b1ab6cd1f3dcce5aba97452e8aadf56369eadb91defb96a2970f29f98c6fb091dcb5370ef2957e7aff178ac5934f598df637ffba2739df8e31f9ccee8d690ae8bec57d49a63b1becdd3a6bdd115bd7638ddd4f705bfe289d1dc2eb5757da015abc5aca3bca5c147d756fcb9ca55578eefb179b9168ad00a8f8a5dabf99ce2b299e87e90e4dc88dec67da0a27e4f2c0e77914b4633b9962cbbc1e03ce8a5c53e616fdcdba779)
(pk 9 28 0x711ff914c157acead6d867f9ca0a4ac33c7ddf8a7c8f97af1c7a93e7a9f28ae79d03731e9aca657f206d2df8358a9873476df16abb8427ac20be71bfa239cad1643068b5bf05b5be4dd1084cb61ea3aa56fb9afa2060ba91758f170c6390d167a4eafc1a6ba95771cf6ac3d3f20b16a289179162ce183c0fef8f50d4275ad14db2ce3d0698fc3ca3d8f836ebf9c2efb857f2679319ee8578baadfa754ef5d14770a625eb15c71a58fce2d0843da58addd8aafff40933b0e392355a06d924263e2aaee8a2d61058bffc8514cd7af7a69ff45a84e4c0c9ad6436fc7bfcb1e61dd506974498f14428929f89afea34896fe7409d6f93937e4903451ee962a5e21b0c79653d79877544fe8d386357e51bea8592d259c98e53af9d6de3d750730cc932996395a9b9d650b694c8656367e40e2fe630e6b9d6c9dc79669ad7dddf755c68adf9e98e19b3acbf35d0bde6f0f3b)))
(br 191
(br 116
(pk 7 25 0x18edfb56135b8cd27478dc7fb1eea4b30fc3893b62ed29091d937de20ac2ad38ce97e5e797029ef17efc2af1c2ef2cfb8fc4c71fd31f6a46b6ddaa13381c2111dbc72e6fd388ec5a122f7bd02f531dbf234e28ff3633b0bde2d7e8cbcb6cdbf01dcea115b08c8b577d5125470ad9ae77d9e76a24f1e9)
(br 207
(pk 8 32 0x1eea62bc0c16f7895385223ba97e44ca7869d1598d8aa847b8845a72cea761ce17096bc3f9035db9b15ddef871e97605755ef789d674162d0dfff3fcecfb98c6fb985cbaf10361c4c6ad0913a909189b963fdef3bca2e91dbc37df27dbd159cb53bfc3c656f7f82c56c54216df299cb3a99168f789e4b0878663c4c47718b4210305bc5fea3889b68ace4df821191235dd8a8f6a5cdf71857d5ce1c9e95e244642c37f0c59a9ab4a38bb13549788f9971317e100e27d1)
(br 194
(pk 7 27 0x9249e9beea3ef6e745782d5a06e72f0381786ea9b6ceca1deb35bc7bea90c8ac8e18c5e263dc633d39632497bcf6e6a10375447656f8f82d37c64da2b6b6532cf5bf33ff9bfe8992c33d18cca3e3bfd0c88f8df396dfad421214bc4923dff078af1c36f98b391ca6322f37a3f84ca2f0788e670ec1bfd47)
(pk 9 36 0xe71265fb64ec7dbf127fa0583695499c67e882f1336fa93bdf1f260da416a39b68f8be673cbbedf80fa7086f8cff8fba8ee61bc4a2dfa149ddfe69ca3269c31585f89987d11e5e9c27544dd17fb09c5e43a386108ac52e13951f05994b8b98efcd86352b8d69bfa707784bf74a2d131dbde37cc5bb8be6ad0985f7396a97f8b4777ca9ccb1de6e42918d47736e666dfa3b650f36c7161a6852ad45b9dfa3b0331f36124d5273ffa75d10ba265e3eedfa9de84b1e3194733cd191be266fc27a8c65d7b9b5e6c10e922656091903f7807f7a926857d42c7a19caebfe38f44533dee59e9fa6513744aee56632f1bbb782ca66d6fc5799b168ad95ccd50f08fb7a2dc5970e92c1049d058ac7bdcb17e6f96bf8d5288ea5bc4ba03c797e55bc5ef4596b8d02aa5c477f1a12a556b28ef9c24b3a993decb14deeea85ace0df9a7bbde533960e2470c2f757e1c06d25f99f082fe761b28c81dd562a5311ccb7c3b0d771c7a2179d7a352032e8cb099c060be8ff8c7978e4474ea15e23b754f733b0ff4e77f849637cbf7f1a3223ab396ed54bc5d4578e05e0fde56ffb2b0d471875255bbe3917ba21747d84f728eea975bf33c4c97))))
(pk 9 29 0x1b5226249879cf7169877ed3b50bb0759eb0c22d48eba5203bafae03891afecc9acbcd6863b56b6c5dfbd15fa6529427f4762d4d1e9dc722b05bcd8f63b8afa2623739b7a3cafd16753b02d07fed9a02ba34aad3fcf472e8a6e91ee3ee252b1dfe1239649ed34567a9217e39196ca2cb4f22fde9eccb0a4866f8e2d2a27b83c062d00e69bed977cfbb6ff4f736da6b4ad693b39b6ca2c1e3b5d0b4165f922e733632dfbcb3d9e5cdbc41e7bff82fdb53cf882c2badd25abee6a817feddc1ed9ca319f769cb3a078df458a45296817fae44c63966317543b26a9963b2fcc79abd25153a5ab7e72fd45b9137c3bef82e927b66fa75f6fd6545bbe2bf2dcda18bfe89b6284b4a66fbeeff1915ba2e6de978fdca7a627445bcd8ee492184945b20f670bb31ea4ce641ee8a3e8ac915c4cfba3e28c59ec659d92437d7e0f07e61e8fbf9e7429778cb2a25259f440ede32faa238cba931e2c7a6f82d7bb3ccefb9f585785130df855dc4765078527aeabdc899e94448c7fbb484b289da286f9c584bcc63785bf70c1ea684eb69073db25fa2d17a291a4356b6d47))))))
(br 102
(br 156
(br 124
(pk 8 20 0x2f0efff73bfbd594cff9a323ff44a38bc4f7f99d8e53730da58cdfa738bcca53d8e15f524c4ff5c9bfe079c41aca3d461099fcb086666c64e2c85f238968932f319471c728cb4d2994b8a0413b9f9c718f98b505594fe1ebf0f10d07a79370c2531bfdfc1b6d4fecec2f7184c29fd131b1ccb0b584fec35311f315cbcf107a8e27fdcca2799994bd87fc2f320559584ce63ea73239a3fb0dc5887b93d89472ace7b35296d44f673f587f736ab33ef3a7c8cf9b3c4ce9a9d2f9fe64ecf5dce31e6b182dc6a52251478a3b37)
(br 109
(pk 8 25 0x6161a38df3ddb363e3cac24dad858ed9a3668469eab11ad3fb8c54cfb8ac9ea56ff0cf2c9e27a3328330e9ad589e1695e46c37eb0b982cd5b1f1a8c34655b1ccb39632c23565e51d1a99d8c7dc5ec394762ad9c0cfbc6aa59d0769e249c81a74f7ed06bd84b3551296455b7d209cb7311c25fa33054c6712fc5161ca38b0f727f9922cd3a5037fcbf452d60280d463215a9fc99410d2bb4b4e6698363d1)
(pk 9 31 0xc79c760bf2f3f9ab1be6d71ca388d4f3d773bd15f09858c0d44c669a6ba6b2fd1a23b9b9cf1f5cf669a2b2209496a6259033477964a2028df28e3b2d4c61b6bdaf6949603a523dc5af443bf5dce06525b38ab39a37458e697e728e627a2c83dde52b2893ce1636ae88d82ea4c723629345ffba350579bf1b2d1c568acb1984bd9aa572c842f278738b9a3c923447e581821516fe8c66321e71ef4a22d3b3ae3d36ff3b894a0c2936fb4c930340509303f2c1f943bf255ec884f46819a30501b4c5f1756abc9236961d83bc70ef4f7346d366c2bf448a069e23332eb4b85877b5b10f53d9285068f729789746594df0fe337af151c15e49bd13d4765261cab4285fe24609e673b99be060b8d425c4f192303e88df326353128ece249931ab9a0a2b1be469938e25c59066337fc6898fac252087615a985262062f9a357996a15b1aa70c677885e31ffe934e847638d468d290b58d7f4fff2c49a98a78e3d4dc263b1e9de894b46bf719d1aba2d1ca22429d7f18e2f63c3058f7345163dc6dead35d7c931ba48ac6398dfc722b0c7fcbcce7fa7b0c7f31e10bff4490b1fc5e712794c6ec3091d95649bc5451aa317)))
(br 166
(br 139
(pk 8 25 0x18667389aaa63b91ea9eaaee72cf4d635424cee67b87a6733d0d1faf76588f2f2958ed67528834e5996d93d2b17b99649333ab8c4e7c7737533cd15cf7fb05ee7e673832992473bdf1c61bdc92c7d3ad135cf6fa658355dc572f31d25b2911fcf79d188af1f364ce85482f9388c5e8483876b8b0a4567b758a057ce5983cf27af7ff1217fb583c913ddce7ff0985eea7f18d681bee2915e41ddaa0d7114c5f34e70372c8b17ce9270890ba87b7ac2531dcaf018680ccc242d10f0c7595152b0af0c51a521df014e263a2bd58f6293560b02f6f9873cb624566c6c68e49629a28cb0a62c1bac590a5d58e9a679d0a62b1cb1616df7f9b41a7161987ad034c51fe645a411dea9733691759ec4a78e716f17f8a786e1332c8b2f4e99)
(br 133
(pk 9 27 0xf71db225c6dc76f6c8438472a52ed2e9b5a51fc48bd2eff863a4225ea58a8e4a69e6530dfc9fac05df1e6bd7da9b80f4f491bc1ee13651e93db25d6cc6e109bdfd262b8714876a5e0e13727b562a6f2ebf8ffe134f179d98e243fe6f8d5a68df4284ba7b386f8ff48585244aed125c9aa4e256b3b666ad8f2eeef1bcc7085fc662f2983c7637fc437c67c2337cb186faa45e6727922e73db0c2c61b5476ff279fc0a98de35a7b3de63895be2639455fc4f08faeed90be1eb3d19337fc35fce49996ea909b6578c893cc308594f49e2f1ddc6db1919a49c2458fffe6f3d9dcf88dcecea791fffcd131d8de2dba50765e6ff0ceaf245b0d4ab7c7f7a0f22f09d6949a23ceef30b9a7b6f661966de17fb893dcc25eb42c2cf1c9a6ccbc6663f3d6aa4e7ff059eae9463cd6a830e4c6bd72e84b084dec79e8ed94df2b1c5846e1b2dfb5084f4ba63e9987c79c73cddde4d67095961ae68bea5339eb784ab49b85222df62c1ec29e345e2ea14843f261bf083f6c3de7318b8678b084c732eb4e26a86cf68515ccf8465eb7b9b5613c419162eea67a907)
(br 109
(pk 8 27 0x563f98fc7c30adfc5bf351ab4ce5b78ff5237e10ae94798ac632570b7d8cbc76529f23b528c8dfc7ff0f71bffe72613bf8fa527303b395a52ff9ab12e8533bf4c41824cd2358a3d95837fcce7f83190e41dccc6bf53c5698d6fcebb40df45e52f902a645fec54c6a50dbc98b664e93c1c9dfd7301c1be3bbceb7e8c46de58d580a1abd7b1c721bd339f669d2b29407e7ed1bdda62e61b7fb38efaadda468c9b4ba014150d8df05df4c8d4788d76b4668ed1b06528d1f5d64d63ce3ddafd27924363542520cbcce93ad14052cfd856c32cbbe1b248ff4b3d73b031278e4f7f8fef7adda95a6a85e07dad61b193f924d7bf53c2f06baaf1d7a9713cdf7f9fac330c0dc41a9cb30eff54b8df19c78453fa7c2b0d87290da9f347f6184b5e8d55dc72d97f8c92e670b)
(br 97
(pk 8 20 0x853dc739c56851660d3cd53d8c77f1cb9d8a8682b3fe3b78c791a7a5d02bc724cc99af9af739d3c217f3b1bc56c28adfc85c547567a905bc15279ab8ee21e2f7235fcf60d3c819abcc019936bc4ad625de2856de39902bd3c25bf91e7a27e5212925745d323447f2bc7b9d294a195d0b1e8acdf05629134ad88c4653cf66d84a791bee77b9fc6aa2e94f7cc2b27b083cf66ab9efcbc7342a7b39dc8e77f3d4f09fced15129ce6f84b0bcff9483d7bf3e3cc79ee38d7f884b62a658e5f212fc262b2b8df8505c5)
(pk 9 34 0x3b1c6f17d6ac8924f1e656a92c68863e15bee6f11dbf463e7ad39f964a149e26612129371dbcba038858c92479496f87298bc2f5714d3c17c5fc4c2364d3b52bf8c73f98ec7ce4847f4f4ea947607d6a5211ec79bb51e2c79a2f8cb9c5e4f528df2bbe4cbadad2c68a7535e42cb1ed8f19ba6568653660e71f1ad23c36178a4c38dcd11eef46f5bf354b2b58cf1d637d4b1a8c6d6e32ca948f6df796df8edccc76d86331f5b0bddf0e73488bc299a2cc82f2c94f2f1fb1e2c334f466d369717c59fb6d830c383b2f368ceb464174f055b256bff8987ec06f4f2a58e26ea521e83b9b7ef5c0d1aed47f30ef5d8c2fa50c62e3b6975290dbc55b8e4d053ce8f5584d064d25cba5e37cfe1602fed846cf332dadfdb7cc4f54a58f141da74bc16053e22efb235632e82f4a7ec50efd78daa2b1bd196135a681a74b2fe73e38dfc79f62f2ebe4cf76fdb53d3cb985f3ac702ce2c62c86f6c2fd339aac0ea43cb091e9d61bf4299a569ff1dce3b549240d15a5db6a524de60b67)))))
(br 171
(br 116
(pk 6 19 0xbdda1fcec065e6bedfb01885eb81d1f0eeb449db08d5681ed79c9bac667175f697344c40debb9dfbb58d5c63d24416ce3c8b9ce56bed8ee79aa52db0594709f65117a8e7dc5)
(br 96
(pk 9 28 0x1789733acc671610b6cda7f958e667ff12e3bb66fe75ff12946ffab14b8fe7a10a95057dbc5b3073fe7ac3d33fde2ab7ab3395e45fd769e2d588ac57fd470b3ff28fcd988a38bdc6677aea976a68587f2f9d05ea51bec733b9105beffcc8f4e72985f8afe3b3fcbc9bb517edace8fef5625456d5cda8e39ebd88cd685579e98b8d86f56578cbeca6a9c205816da19a8eda8bd52733b3661ab8a161511e246f91552e7737a6699242123c47c5bed4a37c168fff8a3a28be74fba2c2f0b32457fe1ea23c4b8bcdaf339fc4eac4f1a973e4d4cf137cfba520aff73625da4d3aa9858f70a89148ae6f43f95f42fd388773ee2890f48ea23d0933095146de7e6c56c59b6f542fd3fb8d9652b66bab7363bb4c59ed4e2a9705b8d342d8a5156bc47ac4bcff084e2d3ea61c3144f5847f3d8aeaa63d3891ef169ab5b552cab6db1d34cf3a6cc7874699c46ff9cdc4daf369d23fd586a46584a2d1dcffd32f085cdab47bce12f72fd29b08a7d4925bc53ac333d1)
(br 86
(pk 8 29 0x51145f7fea52df0851af56652a2a7ab1752964b8c49e13efb5e935c44ba751478a889745531ee9a717d9663df1ca5ff1ea4c679d45e88d2ffe5151c745c534e8e9bee51d1417d422a354a62c9737aed62a61d48f54ddf4245151dd5e20b149f6ff39a89c8fb54b0b89ce1afd4b594751145e8423b457dc1cc31eed3e89474d30c5df77ae8a0b78fe8fe24de91e25ca3a698ea2f5c513b4ea28a385bc4d2fffaf3fdda5e38feca5753562f4d315495ef1738f552ff513a33a070ef2a545ce33c20bdb)
(br 111
(pk 6 15 0x3fd34857f745e2c328e52f4d1fafea2fbecd1ceb1f744ebffe131456f3b0d4af5d45da73c6a24a3515b982a5ea9)
(pk 9 25 0x2296ad30f9d32b7aa4deb8edce3478beac7fc70be33237fcf56ff3c6b0a48d368e5588d1d956dafb8d8f3a8d4499253bb645fb8720e6d4f76d927c3d9292ac5a851dba9fd8e46b17fe71294d6924b1f7ada972b514648f2addcaa7f45de2efffd30c7fdb5513aab491458df4a2efa351db2feaf99d1198e77a2d289c58e24ffa94ff3fd292b62d922efd7f2fb81c5cea23556fcbbebb5d5869d03b6bedb4551c1142a2eef729aa43bb441ed6a138f45cd8c9ece8f53a98f5bb53a2ebf714d472b4ef660d9267b198a3fab2350423b179894c8b8d4a3fcb6d1ff10fef564988e7b517a36af746a6d4efec3ffabea2895be212bf99cc58e78fae7cf5f871edc8e486671fb8a78478fc9262f8c98f63efb9655a2eedb5be46ada95a5e6723c2f513eff263362fea24944ec8ff367ddd45ef624b8c075114f1f9c2df28d6b097c4ebfb0fdeccc3084512b0bbf66f9e7094e8bdd4bf23fa2568abe324c5f1c63e7b5f37247feffc11aa3fe7ae7bd6924b54b8f7edfa32dcefe44a4e29d6d4bc627617e5ee88df69bf4fe7870a48f7dbffc4ad8b1efdcc7ed16afb9edd1c31963b3dab491788380adea4ffbb5f66ad52efd758d79cd)))))
(br 116
(pk 8 21 0x19cc67f24b2eb7c7624aa5ca976312709fa9258c71624d29ad09057b1eb13ac69aa384e925965ec3039e40d8e852e92819c48d3c91c39643b5f80f1df217737c7be9731d8e68cb9245e5fcd1fc5e6f2447653242f5c6068551fec6373e3c722e23228497ec2798e2c3b6298bc2eed12e33b785ff651c2c7dbfc573bb4ce1617fca949314fedc6257ae51d8e073d3dc3de69ab1c70a9456ed542a52db7de398606db6c97ffafe356071c4a68fbb40e5bef94141297ae6334b50afd5b0eb056a62512e23bb5cc0cec0b63c5ce71c57e51cf6c2c36351)
(br 157
(pk 6 17 0x6f03076f9a1756a29e4f714d9dfce5a14d97aed0499e748a0b944c69ecdc33fc17ac0f2f)
(br 111
(pk 8 25 0x197c3125d5d173bfc717b1cb6fab4c65e72cff37c2b24ba237cce5a17fe806378b4bc71c3ea1caaddf719da5dfa63781e65c5a1c3b8c24bfec2fe89aff12e9d4f2fb0bbf3b8cbadb510f65e16a8925ce85078e38734d785aa261f459c510565e0d6cfdd48e22f339451595866f8e2355f4a5d1597fff31bcd584845e8ad4e8a8aa48a36f115d7416a0e2924ab2891ff6a130f59b7ebd282f53248b9a65138987fb1f01cd3675a8bd123ff655818a68f0afb97ae0d096054e6565e69bac282fea2e3575ae339d873651292fc25a14e41717f89742f9b971c4725dc217697fc3c39a71765d5ebb0bfd9dfc7fc29741a12ccb0dffabab56fae732f7899)
(br 97
(pk 6 21 0x8b719b9778b2a292116abb99b6b0934c56b799dc55dc922d6b0961c2bd932f849b0a4d7afe3237f44f71be5d)
(pk 9 33 0x16a8a2d6facb9cb6ca85fa3799093a27156fdc75c3a902586fbaef28e98dee8ce97463b7cd1d4c9447532dec68a19619d81c479d53ba6559e1cc7f1718be31c8f5086fafdab42fc278b1fd7295e2122fb6d879c73bd71c8bfb585450398a47f884b1ed312e3af3a618573b1dd75e6d5e85e28fd8e2b26f73baf86cfb6ac1bd32a4a52f23f14e238f536e5c7db566665cd7bc3bf4ab28b6a6f23eb4d36bf1cc73bf4432f5b3af17445f2a71fee7d98fea12e109675e21dbd773a3ccbeef1f797e8944a9739d453afb75c79a2b4cb4d14da3b29c7a22d70985bcc2e7491eeb03816b56f5af1bcf79aa239fa28f1f3d1122eac8f6af1dc1ac707bbeb2b09c424de097365fe7a29a07db36aa552901cabd37918ec2242a4b5297c38b5b323fa22e737445f6daa4c3140ff73988b1be944dfd12d6b4da65e70e6cfbe9e594cbeb24b84fa26d3932d4ab30e397c39b74a4cb7ae10aa5bbcb7cdecbf23dfd36c49a65ab9bd7da8ecc724b0ab4c476f5c5d8607d91e9bdb2c55ce8ac618a2c5f6d49352f44d38a6daacd2ff77ae3b06229ef5ada91aa52ac0c0e639d295eb9a39ee73e16bcc69dea1c5ebb19cfb55d677f))))))))
(br 158
(pk 0 0 0x0)
(br 98
(br 166
(br 117
(pk 8 24 0x6ccad5a05eccc7ccbc0b856ee37c2b0358ff5e2ff0df1acbcedfe1c86a154b490af0bf9bf5c67178a78fd493713cde71c235a79930dbbb982c6fa949fd53adb9b3248ec1ecaf2d4b78b8dcd6e324fc71fe7bdfe76c2e73437e305fcb278cadde8761eec23b38cd6f27bc5e5838d9f39fec26acc6fdea1ba4c51bc494503f51b01ba4dea9dae68dfb37ea286c659c33fdefc2f05ab5ef7883)
(br 112
(pk 8 23 0x37cbb79671e71d6976ffe73ecc4fc2159b3f2e051ce92c7791b34dc7f78f2d8c1ce7f11cef2dbfaa73b3873a6ecc66b5fe88ae9829f3fea2637da66727bac7c4d393fa14a2fd3d6c89744d8f2cbc42b066b4d121a9c4a73fbf1c0e89892b2eaded33260eaab9c7cb1df3bc492898bcceba7c3b1cba25c9fc6248ffef0d14992becba3199347cdce73cb27a267a33702be1dbbf66f78bdfe3256db96ef79b86ef27fb0a053de6efd75525d52105eaecad3245c6ea33b629c5643355b2e44fe92cafd242c257339c46aecceb1f190b)
(pk 9 29 0x28873d40b30dcdfb0a39789fdf6373a979d451c29e03713abe4cce814c6ea976fba5db0bc07cfd113c6e715bb66eabc5c6d34d33b7ef706c0d74257a75033b018ae6f141fc5ec2a2165971b66a53d279ee3b3546517af9b3ad3d7898ea8fa898de228929dbef3f9767527e11d46e5ef152d349f13095e8e7d5ee0373d69ef3b754e7e88f705fd8feea73859ee89b39130bd76f7baa24525f63b3dcf52109ea2d7a699df6e8e9893033af39cec6f7baa27858bed30ed9c75d993c0c93d139ede28ce746260b326994514fee76dae85db5ea5f512bc5d53dcba6bc2dd7cd139cc9859cad4884989f68f731ed9e8df7cea28baf38cf1437899cff272ce277dd4ec8a6f65be4cebeb84a89a2bdc1c1e1cddbc0c9124cd0d9aa2ca8ab6626148a75afd3454e7f1a2ce3aaa2a729f31459644ccb8db60ed2689a9dbf0d9e7edce56c522fbce7e88e714d12eb6fc71c06a790bd173388e885db81664dec78d57a037144bcf5a2b7cbe8e0dfd8b2216ce89825ea89cd30e389e05f3df9e2127aa2baa9e0dbdc8b1313f9b1cebedb638be4a44f7e6779ff)))
(br 156
(pk 7 23 0x7abe719059858e716ccceda86eb5a675279c436667558ef271f68f20c17227d49ec738ab5471ce0fbe8a076534f568c99b4b9c45e0379619b8eaf93769ee71c334f1cce9a769ba2eb03b3266f9078bdeaf980b4f6119788bc1be9eb17e353aa78cf3a94f7648528a51c927f21b0b28bc7a5f6c99c498982c4f9ad679ff)
(br 171
(pk 8 24 0x7dc165144c5737c2e9c8bcccd00a17725c7f6130c26661514c1503b9bfd9c77d4769d42cccc98ad06fd649c5b46d7cecc02085a3fac35b0b6aef82cda9247e0a25fa9b30a817c6178ed5a8d5f73d44ce20d8f343ac6a5e7a899446673ff3dc7667fb19f7e7fb9ddcbc584ff755e2492995e7f8db7ec739c6a176b7da2a4c3b3efcc5e8a7ac744dfef239c798a6605ff9ccbc8d758f2763c81b5cdd301bfdb60cc1b660a95f99227101bd5922ee585af639a21b7df6ad3235e36fc49fb450bac8fb12b157e9e5ebed4e73ff51e4c975d62135b9c5cd71428ef745ea8663d76eb7562663a89add51ab8db676288f5ff988a66517d9470b02dac0ce649c6a5e6e2f8e8b6ff3a266da35569c5b7cf3fe299ae35569799)
(br 116
(pk 8 25 0x1f644ca78516cecefe5d79673e388efd058df65c05b0f3bf58e37cbaa6618a6a29130c4cc351cad24d08ad7f8a6622e1987bf6305d8e7a39733f9ab6977ab64821299eed9ce0e288320b15e48beb801bd0699bf9d8cb01763e5c2128e66fe857698cbbef1bd13323dcdb3df1afdb9d15df4140c156fcba51d136131aeacbc33b09651abd5bde0b2ea28cb832ea2d8e8a2385e0a666338d7db88a27a6ad132e8a65d14debac7c5aa35e44c7a26721ec6b348d593f247d213be7dc6a82f6937aa768ede5b4c2e63289477551ae38171463ccb9f7163e109bc76666317be4a3bd5bf87f7dc7cf2ea51cb50b9c8c6ae23df8e63b8a2b9c498b9f7e5ba8db053d5efd1a83eb)
(pk 8 23 0x1f76dbbe6abedfe8d5130b8e89e436fb7fa6beedabfe9bd7618972e857470b917c9471db66f2c25793dd14ef95bfbfd1aa26edea752f32e1fce3057fbc9d52f9973ffab0acd5efcefa3547f6661c523fc891a9b7eba28300dfcba0697a48e2cb8951a8cccb3542b2f45fd30c5e6f9865136dd5dac32e8adf265e352f19b4dfe1bf94f2c0dc41c60a0bd4c97754c619e1edb29eb837da2925b379e639fb4787e8b38c385e72a38587442fa9eae26c22f17cc825c0d49037aa46bd1cf2f5dfe8a0bba3b23fc7c64a385eb)))))
(br 96
(pk 8 29 0xce23dd5131471e51c7fa794ca385b1615057cf6453c34a3ed8f6daa5ff4ad37f0526a82ad307b5788f59db8fe66295fde827ff9d1532ccd5a554b94719bc5f744d7fa6db0785feb956eaaa44af103f08bba9714dab30b38b3e8865e9b7ce3b41469acd522cc43fe05a8eb73affdc51e27b502beac7bfd3a7a7f9d8dfd139991fd4761a544c05fff05979fc1f4b6e3343047f52ee94a5ff3a99db37c39bcd1de25d197db6584259ff53b51ffa2737a54fe9d5538f36a7689a2a311a9d63dc659753afc142544cbe6bf9ce76af1c2cd5c24eb16ff0ccbb9778bfdf1ceff38f5276a4db5f817167af15b8b22a9db7f54b9d5ab754fb8a05f7ceb8e75fb9145f131d54f5ba8f4b0725e05a7bc4f45dff763a2651cdf)
(pk 8 32 0x3d13c8c6ff57bcbb54b97bc4ab1d9ee35e8f1d3449b39db13755f71275276a340b51dfe63bd02d7412ff23e2fd9ceea0b828ba6b8a469eea93aa2682ecdcedb33894ea17df1d4fe236282ddf3fc167b9fd3ab7d9702c8f7f8cc1ef2d9752a1fd8c73f8bdf7fb5598f5aa68757b4efd83cbf528ef65cb51dd3d054922bbe02f6c8d24a2ecc8aa623674eb9c4a55847ed39151c8f093fedaf8935aa0ba613de8a42b3edeb4c16ff7dc28f8e7f77c4ad3db1a6591fe56d377fa92131fed1a0afd7dd24fb24cd11b3837d3d6a12b8df6fb8f59d5652c8e1249e16c733f5430a4b8d1bef3a2e31ffc165be599ed052345f33b8ca6ef975141524db5b7))))))))))
(br 152
(br 126
(br 115
(br 174
(pk 9 20 0x2c9647a9ce2b9b2e8949a25cce43ff39b10ddf59c76fc6f0694dccdc07451ce2e9b0b7637b4ffcd30154993be590af2bf15af3be05bfe6c61d30af32737d52820e45d7bb59cd300e399dbf37e37d431e98c6ce815d4aa6e067bfc89b5f31955bf0d98ba9abf4cdf69482eeca32815fe3fefa6a9d4ad2edf99dd51e01610e7fc43551170f7c894b686f0737c33208dec45961a10ca79b3cc3c4fccd3864cc070ce13afbf22b9e5e2c4f13fbecb81cc661f3677de94ea38afe3987768b20a64c76ec9e51c65520267208aa9cf516a677f6a2a86c047e29e39cdf7cce29ed4c3bb3675277ccc02853f7dcccec2f5dbf6d0df328f39926636fc8645550ff4c3662ea6fb52e6388f5d4d472dd92ea594c374f17d4ed9c518d4bb518b3aa439736effc6732548659d87b463b78db7e699a6e693177391ef8e5b1954fce44d3590261985371d9fd518b51416f5d8acf586d33dddf0aea585d5186ba8f315034cb9ff80ee6dce28a6c3af01dd569bbe5d234c27a2bff00d49859f14c264a5ba976a919754abc33abfd5237c677657952c5515bb0adbdd4a3915e9854cea0e738f)
(pk 9 27 0x3f1880b1810b1b9b164ac59ca2ad0b4dda32d86efc5f3399d58c3cef9b81ee661c632b456df1ca9c5dbaf361becad3ffc781a6c91e0a52d8e8db7c724854eff069cb0844732d43cd5c8b4797e03cee48e67736aeec6736a2a46732b5047b9b8aa66c321891a730d5d16f467678090de2a388663844823bdc8be55dc2109665bf70c66a1539e94778a98a39dc6f122ce0341f18bd37666c3945dda5dd5056df5386f9bd9ffcf1fd5491efd52f162aee5af7ab1298897378abb7cce7fb18194f84c3417e9ffd4ff7555e78efa3df266f12b9e187ec2a66440bccd3c39229d9e3f339731e76f323c1a6307a84a9c365d147b61531dc433215b7e33cd838043f7697e65b7e02677eaa52096a49f3079cc0cff3f6499204cfcd9cfaa84737fea39d45ff311ccb8b18e5c2a8fc0cce48ffb2e034e26a47ac8b2a85dac3108956fa45e797efd3d3269baa9832ea025365c156fc7adb4e3f3165c261374f))
(br 136
(br 114
(pk 7 25 0xfe56db63a35daa4ce6be7177d56188f9a6a9a61f3d06f6a39e6e134e9c232b61e339cb48a9e4dcb9053273231b7586447c597ddf4556a8f7920cbd14b2585a2588cde7227b5cd41f06c35f23e6d6677f1ed850c46150ce64569a93cf62d649a27f21e50ce5ffc3267a3fd19f9432c2673671cd347eb26c7735f332ed9affc7fa329bf984b433b5dd878c52ef4d47)
(br 106
(pk 8 23 0x3df9ea729fa86dff6f33cba2d3380f094dd53278aec321667eedfa29f0bf87be661cf7336736d1932a4c82a5369b21038beca8b4f29c9e0751ceafd379fc0e66ce4dc89ed7d014957a0a6dc90ce188d415fe4f0579b0cfc8837091a7addb3dbc07ea2d74c6f7264d8b52d2970cd5efe378ffd5473ac50aaa38bb73839a7148aebc7946d4f3be9a27905eb4a2cbe51ac73394abb3ab64c9b5e4db7621852feff16b0f99ce03b77da5d3274763f9bd627a15cdb9daddf730f)
(pk 9 36 0x7a7b4fa72fc1a8b1983cdee7058572df3366881aac546d312bb5b60327f7cd78590abb01f37ccff45efa17db454b6dff24ff07c64d426d2ec6649456b5d07f7b6b768d6ffdf069368c363f85a850cd621e9ecce605b5f365a6d9570c2ec1e973b4ba8ace294d7ffcdfa0a9b4360b3559f973fc8c9e5db6da6c44f35e178455ca699ad7653070a7a9ff6edb302d740e6731324504f8bdfe6cdea38415858a9ce3493234afa78187f4f6b369c692e27b565d9a38ff6138d0968b7eaa99cbb36b5e8f189ef4c4170bdee73fb582f4b892076b65ebe1553f1cc769ed468e485dd8e626f618c9ab039af88c6cd7e3c855398a1f535e27aadfe627f9af8aaed67b5b9ce44bb1eebeb27373816a6d33548cc3bb718ad9e616f3082f0c9b30839cdedcdb5bbe673dc5f3d2ecd)))
(br 109
(br 123
(pk 6 16 0x2798e07099da5fa632314a0759ac6403a4f783d31ef6d218d9a72e12c0a9e3239722f97e81d9723737bc1e7b6498dad5f)
(pk 9 27 0xcafe6ac53d6390a6ffa4d6c7828c757dc78a8cecb3c3837d691329478af9b5d64788446d60d651931b840611f0b992271eb5be6b3f92e010b40a9eddb9cdf9ff25a57085cd83c07d667a320a9e30f3ed4c2ce1b649767bcaff1894d36213ca9cb91e1db06f48a953c7048b7b9f5aa594658625814c629f09183dcd81d866318c325a3e37081cdb61495515c64365ded453cb85aa39853c03b5e5a93e2ca39b48f5b4b1c73e1a98539c73536217da35aa819a7a451cd6af810b29ec75391f9234a7c590a0e13f591b3c66431c8d7f0bde638a067cf097b22c92342b6fbe1c75659b0884856797e0d16a8eb7d1222d634cfc5485658aeea136a2c9721592cb11cbf62a16bae590c551f0a2d0d4e406a4731575e6a24c1b25d9f5245147c548b0a63d48935dc0d2534e991492c44d6160534ebc2d3394a79bffc499cd949efd57762a47807ef14f9b48420b736c54c65acff5c62066775fff34bfc9451cebe91037eb3c97067854ee6e6c8d52e7f1dc8f7e86da6372ab2e06920bb928a39bc6e910efac8fc718d958efd18c8cff8563bff38de75cc60e1f2de91187c386147c26f2bb9b29c07581f6b07e19ace4c3e62ba3ddcd))
(br 106
(br 157
(pk 7 20 0x19674fefd6edf2613f83c1cbb37b0c32c7bc5185be6e3ca53a5bb339349a7aa68a4e9c98eceda2ec63f4e299fa39a6a5c17ac6b63f4ff8a1d6509edfcebb24b20fa78c6f721eb169ec1aff63db607a78f70cc7cd3c5247bef058bbfd13def31a0ac73794c2a03dff3616b9163873936fc5ae9924166d30ce90dfa0d07c9e0a8b57ba7)
(br 145
(pk 7 21 0x45ece1ebe615edabb83dbf3196a4d94c5a72d946b7a63e6c1511cbf3be851be2390b4a1effb6d74d5b666b3f156a5d532b5bfd9c5dce9911856643f3adfc6c98d743fb1a9ca656ca2386fdc69255ddcff20f94c8f9b1ef68c36373734e6dcb054c3fd4ee38cf23b2e1)
(pk 9 28 0x553d1e86f88665b6bd5db0c1c5da6c43e6f58f519afbebd5987b632f298f394d5fa31968cb4d4bf50b658edb6572daf538d6c6643215279cd918cbaad2e71c974f763994a866aefaf163c1ecadb13e682d7a6f98ffc731be0b6eee772233bff4a350866d1eb1ccdf6f358af64d7866b2f8d6e75d838d6df93d351c839877f82da49bf90f50bacd7ec83ea169529360777d14b9ed1669fd35b382d8c4f3db0cb46b63ca29d3c5781c2afe236b3790d9708de33e1239acbb78b5e1a3bdd3c47379af37db513fd700eab35fa3d3befde6cbace3bfcc7b4f467e99f6cdf922f153b5bb906919f2aa37c472799f1c1619deed378b1db51eede54bcd05e9295148c2111c6fb48e49e31b3e2a3ae5518fd6edd3244d65563c557e3b6f49cdaecc7b689e1607527c8f78afd1bfef19f08dbe5d06aec16f793cc8393dd945a737b3c99d737fcdfc82db67721af8eb92fcd00a0b05595160f4f6939b9a27b38c64d9edfce6c59a56383e0f21954ba6f3fb1ed28c4f0fcc8334aba062d33a69b7a4df61ffcf)))
(br 116
(pk 2 1 0x47f3)
(br 199
(pk 4 7 0x318fcd54667e619d8cc95f)
(br 97
(br 114
(pk 8 25 0x5773739227333ccaa865aa1ee9e64c552d39fc8abac930f55728f932de6ec727f13d192690708de45e7b091c4d95c8c5a32ddc916ecdfcd8cf39b4f499360513f589e64ebefe3dc27197cbb73b3832d79e3dace7b5926726068b6af69a36ee6718f7b7f0c95cffbb31ef4d7ce1593cbe27b4c2a6af2d10f29be65230f636e69f8e2e8b58c73bf82cae3b91baf82a2fb086c49e78675e5c6ecf5958f2aeb1b55ce6daa5fb24e6d0ccf49059ae9c857f35e165d47)
(pk 9 29 0x1569c663d95cfef1369a249937cc9fdf73925841512a317d94f9631fc9e23e5c77f9b55cd8e73444bb163c7707b6dcc5a2384fe664e7f23fb18394f193d16f363d18d7f73a941a6d17f2e2942ee4bb6d4a5977aed3e6aa3699752b6f9ae9a66891b9b788bf174812eda3fc5d2a52be63d26617b35b7b4c86eab25df24ba39dfa751ce6cd7b9f1c4bb2e1b08f1f6c5f71cd0fecf193d652957446d173622c974fe632f645894732954ae51c6886ae6c5fc71a5cabcfe77e639169e2781a8dac1a8df11cc597e63d32e75916704b99f8f4de6c21bed537b290a644627996175f53f88daa398fcd8feba65d0c4f67060ce78211edcd8abcd19266925c4784cbf47194f142647f46ba19492c36ed954ba2795e7fca65d4f1634465cd9fd8ec219cbb2e3c773cf59cde4d48c29e238cc1e43529177338af8f31355a5d94a5e30d98d9728e3f9471fcdf32967368564be91854e9f0a33f3631fcdf5f13cc9a5c6f90c92cbae9c7bf0b))
(pk 6 18 0x87ac7ee6ae169933e8453ca0f0af237f310b42ad20fd9d8c576bc3359be1e9942b66905df51486a716b3c7ec3f91195265848672c1511e6f924c7c48a57da547))))))))
(br 114
(br 154
(pk 9 30 0x120c4729bf4d578bde6f08416cfdfba25fa820267868c9892dbcc4677054ddcbe2346d8b0bbe4aaef98a2637ce3576fc85e6722fe9d125a6246f2dd61fafe2b11ce61657415b52eec85f2126abd817c25bb9b907dbcfe57c23b9aa0b6782a9d737c9edc4097d61e2f78f3d5b39266d033fd1b1da7cc179e3db894c151dc2d120f95f9b055df96a2aae98eda8b0b8b4f66ffde49b4db610fc98f23bf46ed9d5c8b06c2cb9842eeb78ffd04a0b3ccf133fc2c1f326b309417265f2142a6d3e434ffcbb7e0f82dcda7547047ce6d6af52c1adb00b3b8cd36588f0b031e9ec92db71a4ce6c2a624e8b97fd1154c40ce3f99a0ba8e738d4698c9f4493a92a4ed6745312f8abbf1ee8ad3898f92d0188d465dc5f311e99679c4092feb3be3216642041317360fb9817abf4c092f854736f6e44c5b516b59b6325ed1bbed66267e6060a9abf2e0312232497d263f85c8d33b08930a9c7a38c6810f3bd4d4cb3ae3d957a23fe138d47309944d9e3dd267363bfff4f)
(br 158
(br 139
(pk 8 27 0x16b9b596ac63b82a6d248182ed579e52324d9c36f119e69f2a6e735e3b8cae1ef9b588e33b698c157e892e7955386238985ad2d61b3695ca64714012ae791ff86e246754858b522605f1a680b4cc98168f1961b450119ffda61223dfa1608668ce0f28ff0304334c3a2794079119d4c8a29e5c713665197eb9c47726dcc65abed955e73aa997d5aa5d1429154481f6e406da75f68a0544da387b6585210a269a5323cdac7c302c7b82e69520d4a49aaa8999408dcbb99e12069a4db580bffca32ccffa239a91626934f)
(pk 9 29 0x63f6bf2e62eea96924dc6570d80d02898df492a9556999669c514da19deb3ff5131c918123c2ea27cd1a965ee1b69b8d1403ce019a453719cdae23de18e20f968c78df5c4295481bbbd6c601c08ca9986376b51c25dbf63b7796fb98e42924c6e479c4dad2e367aa53c2b54a2651cefb3a3523d14ddf3924364fea84157604a6d647a2aa5c65d2b93ca3f88ca514258ac9111c659c6293ae0f90cd7c1a5d63cc6f44f32010c8b3a53c9a36efb4c9be22ce39765d63cdde6715aae79cccfce0cb5f32bb1e2ddd8673d4f13c08eee71946118dc4c24c04d106a6a78eac25835009689f0a01f144cde4363cc6a387789ff049ffe500cd722a9703b7e6fd1b762a99ccbf4ff89b0c241863657e925ceed6fca607090251c714657638cfbc36d477ae67c0a68e1247a7b0c56ed78b1ea97356d9bf4a6e7450b))
(br 166
(br 165
(pk 6 20 0x6ecdaba67548bbf1cf4e8a086b3e26688dbb632de8552f80e26a0936240226ffc2a3766fb18c68b44deccf44ff48b376c66b89e194ccf09f781316d63729b9d417e9ea7885ff0b)
(br 171
(pk 8 29 0x452a86db662d21733aa40c1655b9cf90293bcf41f4283456cf26dec25cc16be17348dacb58104e726db5a416f63ffc9e35927260d6b0336b7e04134bd1ff9c1f19eda0b649ff994b86496f652e59d309bd22ce7b4cbe46a326c4d33b90a4e28b07dbb9b5cdef57ff81cef715bd8af3686dacc58417dc8f97b53fe7f9d58593926c4bb2905edf2a71531a0d61f191a80629b98ffa78a987ce9c506a4dff71813ff416af0331058f66e3d868f67106b8cf70c77db649bddfe12c703671a46edff38107b9d5bdbc798f614b57bbe7e85a82e761017304a42408353d1164a0bd8ce262626b7e04f746a179d)
(pk 9 23 0x34c37d8c6ff672e37e90a1805bf370ae6fd1029373a46ee4cff052c6cd8e8fc8906c0d4d0de9377b390c25b2090b31cde7266eefb57826821bdc9e98c47172286d90a58f3c0d7440d61d5dc6d8512142996e345b7d3768f3ab1a9d17a30e7bb20b85e19411fe5dc6cb237b8b49a588dddf283a63681009b42f8beecd5ecba4c3114b837abcbed9bbe67336436ca741637571c5a6a0bbe6af49f444d1b1baa9bbdfe13fc9300890c98bef561b012acd6fccf1337e136df91a079e03d5e0463ddb4c57ff0ceaefd6ccaaf6ec9b069fec69377c6feaf6cd8e553931bb7e4688605bb06937ac3df1f13113dfe181f1bed324dbf2cb494cfe577b34c8b7b2a81838731a086b026f95c05f7c0ccffe67b1a67b58688dfd39163227bf037f3fbe468ddcedfbf77633f44ff688f69b50437d7ada158d2c7bb3d37f75631a6dfa0d07cda89e5ce44f62bb916d39344c0da6e233d136d2abc4f3)))
(br 136
(pk 9 28 0x18f54a6926d37f82d14e351f28dd9933dbdc62b3891307d5e2eb4ca3ac9fe64c9a33cfcf95bca6a92fc867126d9e673f82d145a24a8e2ee8b122d42ab1f4c32e32a865496d5e7f17782867fc5539d2424f7338b892c27940864a3a78daf57971beb7963f8479912e7f31eed01dd9ee2b038dc2b5d8567a591c9362d27b3c936ee68da031306e28640edda269ba66989ffef16ef36a699cf1090209ebec319d763d1713cdab2378da8facc5d12f9abca5d7568b3c69abf4ddf486d9389b59269a8e39c92325f0217f3ce39a3fdce5f0be36cf24ac82128eaa02ee4c8d2fb4caa266b76554293c1a47bd73fd9609a908d122e672185aa6108cfb235757b3cd31bca338bb964aa6e377944dcaf513379c574f56097596c81096422ee4995c6e430dc92297388495cbe64c17af0859496524f982a7b)
(br 174
(pk 9 27 0x7bb8d8e62efb982c0be8e5352de26fd55b33ff1e09354aa694f739a3fb7837528a3d3f8db97e71fcde32e6bb32b9eecc2321227849225373988c9b081d3a6abb66bd597ccb82c6f9cb389aa9d190ab05e6596339851dd1dcffccb4529aa451f3c2ce77af562fb666f6ecaba639998998f3f8ef2d5df17d942ffff49fe9e6e47b1645b544f9d22c909bfe62d121bd47d31ff02b7664cadf9b513d91160e4f4554852dd9e8fea3e183f89158f789aede2eabde40ae79a37d9eff3ff764f0d2685832e6869b942a6a4d9a6592ec0d716954b64cf9e0b79afcff4533954bb69eec552105c5b352933b65fcc79916a71c310cb551c710b631bb6794725c5f9e936a91938f7215a1852d9c2042ecfeeff2266cc26431930bfef06b98bb7333b185f5a8c6291efbf01e0511bce2e9e936efb4c5a7bb3c4934095371c228e9e147632ecbad38a3d326e0a6e3848f6ecf4cb0ddee1484b9a26577c82cffd1)
(pk 7 19 0x4e97f0a2c7f070025b85bc3772f83e1829e14f2458f3f8dc48d5eaa37d7b3280594da572fb5403cdfa3f8eee66d6339e5c0264c1735fe657b354cade65c7989d13704fc801c25ac3dd8c3bf89e8b37d32859873c2b633fcd5e07999ffa0bbe451fc552e7031ba94839bbcbe9))))))
(br 154
(br 120
(pk 9 31 0x26acfff7e9bcb53f926ea8958e9d0674f63cc5551bc5b612cd519d445675f147e30b19dd75e5db667a63d48aaba38d9fec5f3fe263a9cdaf0faab3d4a4259aae6dbb2eca22fbc467ff199bc1a736f4c7ae9cfeca389f1309ffe1264553fb8cbb63cde109e8be0f736eabc5fe5d2d1582c18aab227b91745ef1583e07cf5f6626a954b246cdb644f7f64968056ccdec790dbb9fec73f9dcb8dd4b2397ea2631f9dfdd14f0ff55e6d136af744ff8f3fc2ce7f78ffcf7bdd16af7383d4a7f07cb51be676f2984f301099c6134fcf232ff9b77097ea265305991ec312cb15719fecb4f197bf99ce82bafb363df964313dcc258917c6fed9cc2b23772f2cbf298b41517c1ff96cb579e9aa436ecdef7b776d0489efea38670861d9dfeaee67bb944cce7ad93206958e4e4518ff852cdb7cdaddb9b1ca41122d429737bd4c9a9682c1e7f39c42c14ce0d6df123e259989cfaf62a33fe0b76964a606b99ee3a753c7b845337c2d7369d51f581)
(br 96
(pk 8 30 0x1fce2278913f3c726922b3365bffe5ad7b7706bb554566a8eed2ea52496cd13154929fcc3b84ac8e65a66d1ab3dda0d3799c9ff62a89fcf91154ebd1dbb336e44dec559e2b69b66593937da75d5719aa49c25049e2ab57e12c925f66a991526777d412e8aa6695f6e7159245fdb03d6a28a4c161172e5f9aa6750f337b212c842cf01082cb55f082dcbfc98547218e21ae447f8b07998c71fc3dce0d4f17f16e44d52981049c8984c162eeefa66c932196b9e57e6c1fd53f6ff6df305989165f1dc1f1fc3ba1894f5208cb777cb22a51518f557fb7724cf4d563bbeaedb07e9432661dc64662b4e85457c28c2ee120f96aa12fce28b196d)
(pk 9 28 0xdaa56c81174c9fc8a71bd44cdeed4d2ca8e5295282d3c67251b5cd5f46a22f09eb3d132eba8e4409b4f43425d3c082479fccf8e1584ba7b11f7d4ce62d9ba395f2df22a34e974622e3267dcd36be5a9b4a086d5d1b767e45a51cf6be3362fa454a5613d50947fb5f1cc3871de6e4cdb9109159e361041e31c974f01f4abab4e1ccd8ef7220d372fec7278cfca104779472fd3a8a12c20f1b68517f63f922a7b5f36b91c70e7d8bec450fdf360440a57fec2fb18d473bf8eef9169f2daa0a2c659e8ac2e6c8b51cce161b945fb2d42b0b414da5dd24a0b08c5248df69d15564cce8e44d88ce66ae7315e820b7969a12e6cb22aa78c98bbaa4cd91a942efb1f2b505b9d15b5414cd954e2af7962eed5e074c00f30693e0a04c52ecb2d344d34658e0d54a70ef565f13de4c4a2960a2bb930b0290278d2abaa9c38ef50ecc82bf9057b5f0beda36adf230b99b7df7c0bbeda689a6b57a79bcaed938abca381a6693)))
(br 158
(br 106
(br 166
(pk 6 30 0x5666db27a6f389edbf2ef220b75514e4c1a7a2cb367e87925abf3d1337f866e5f2c907ca2a3bcd539a19ef060a8be21fd84b77)
(br 136
(pk 5 16 0x1bb93828ad8e1c293c6b665977d4246bec86d32eeb)
(br 120
(pk 8 27 0x3761ff0a65ce190d3dbdff23728ba8e4f71584778b1cd65d15eecc7c0a2ecddac91a24b395e7cb1fbe9ccce72f5633fd90bd73c32a62a87b247af78e4a62bfd0b4480d512a99c646feaf7b283c1c0d32991c8b463670a8dde3b5e677d81bc6266b51c718f7c7087fd1340a3b9ffd7b66ed7881bf4b209e729a79ccdec5477842d2e44b531eb16b3fe4598983ca6ea6587b8e6e0a93ca39edfaca13860b)
(pk 9 32 0x187cc7ae3d7baa514bac612fe2237fc7f9748e1e2dfc7cf0382ca39d105bfd3c0f48c3e64f5316a92fb0b511cf41e51197dba251f4925d544caf81def6482ca7b22f90c1f3a2dba12bcf5cfccff4963bbefb3e7f43d55249928a8ef18d6ba5d507cff19067f8cb9d341f6cdda63f13c6260728e192d30d4c710b3a399e927f8aca68281cd5dc892f4a39c4e8fe8a2bf60b4f0c8560d067f8594c0e63430cfbf299448ad7396ac327f3371a5c4f91bc65fcb250ae8ec3631c75795f26c0e324b94c5f77c9a72663371c8f30b1e9f267e57fbbeb9b24af7505a7825952476a78dd8e65731ba4fd83d533742b0cf96f2d49b941ea105922aa3833f992e0b038b7e5abc9e0cdf36394e0bdc984ddf28e377dc0282d0a60aef8482c7f20b7de79474318ff253650a417b289eb3e4a381c723729b0dfa2d7a232904cdb770598c5af226e4293884ab4f615))))
(br 202
(pk 0 0 0x0)
(br 120
(pk 7 29 0x2abfd137ab7d81d8ece6ccdd7560f78b28aa0c93234d9ed5d52be31bc5c680f0c4338dd623f78635513ffdfa1ba89bb898c981ff66d6949b4d9f4769724c8d414ff688aaf432ee3ffab4bbc5adf6674934bad79964360b)
(pk 9 26 0x560ee6eff3ed3dc89f23ba1041e0fb0ce8fe8afcaa09130bbaa5f629e53d7d983e6543e8bc51a99fef3de0eff19c9e6798311afdeb0f9d2ece371dd958c19ee251cf41296dcd54ba98e0ca90b02fd705616558a36be3dfa3e2ad4f14a53c4a0719509acf5db4c26326a1568f76ed17edc4dc654fff0ac0371e8a7a105208c984b26bd69b76512aab9bc3776d4f4d92638fd8e3e2123367a313bad94b52363154ad17545bb35eb7d42d365078df35d5ce591c75b195ccf4f01294fff1b49e3193eb5fa07f395c6ec346198ae4f671b9056d2d54223ff6986fabc71ca631a66beb4a5aab6a4547bfd9f3c5727ac8abac3451f519d2083dfe5a389195dfa4f396c7719bdceff16cd118a2aaa1fbe886727b28eeaaf38d6ccb7db52d49332ac83cda7f9c466c369b6be581c64fb460cff3fd3dce7f9698dbb692c64a2076cf8885e889e4571cf7e9d12d1919c0fa8a1dbff0be7a46afd24534b3e513dec65b5754af8dc670b7d837db177037db2848be5923482da7888dcd43d17541633b332a188fde692c8d849f3d66951c71b4149))))
(br 166
(br 102
(br 174
(pk 9 24 0x18f976e5fc666cf2212dff339b2e292147a61f3f36fc778beae3b8c4b2331bf163a27bcd15972cc729d1df6f81a574d8739a8a3bd5d97cf0df05c823ff9b961e8fe1ac465e7a759cdf80d57fb338be17373fdbb7532321fb0a4ce8b39e970ba68f76655bfcb2531dc5f4f7c8e453cfb37c7784b3c2f945f6ef9b89eff149d1757fc823b8366605f9cca94ce6217df79705b682b2c9242e67333d1b93c5f6fcdb8411ff7cc2f92ee752c14dcfb59a7de131c726966556cdeadd5cd6f85f1739b1d8c25e94570beb7d9c5752a78c2e7ee46c6348515b1bf8ae5be1b7d9fe28c6e70b0ad14dc679d710be1c5b2dca34f1a45fb4588ddfbab4ddf0b2e4e9432e458c72624633727266e36917f2c314867c2b4c57f29d3931b434f1acd8e2726fe3ddf66cc2954ced3529fc6e5c994b16636ff981)
(pk 9 28 0xcf2b8634ac7b07b912cbc457e8c515e498c9240c24eb3a30ff238eee66d2089b2b7a20f0cff82dbb8e256cb9884b68db17d14592eeb7c822ada842e451790816079e03317dbab914599db316faaefc6d029e1d5b4e29e659266f6ed149b3ab3ca29a164931826ce29eda63904070c55154fe0586789be6bcf6b268b2e19e95c49305a69976d1fd20b7ea27235a36935aa2af227b65d8c8a241e8b3b4cc33f859d10265fc422f46415919d860f6a8ce376182eb4020bf5c0b746689b1c5fd44f1339cb63a35245bc853ddfa48a3533e2aa59706ac6d586f9173cab549364d6aa9626d37f47f3703339e29e12c33f4c42fbe77c7b5be3b9bfdaa41355972b9af4f6181945d17a3d6eccbfc5536c725dc0fdfa6a71a6d695fe7fb7a6838755317f1a22df3defd4a345c698f44162456b402dc6b6a5dc0dfe63c8975652bc40cc26e4554c5feb23f4f5feee5529edd849bdb4a56c9c4165946aff56c58c3dfa2e413f520a2cc98babc33330cc86dc3744f5fed50ad2977fbfaeacf5bf42083cc4da1495acbb3672d209aac7ce0f137d5424293398c710df636ae7bf4cf3705ba24d8217a530c3b2c655dce3fdd110936fb4ea79d1c3197976c86f3))
(br 198
(pk 0 0 0x0)
(br 106
(pk 9 37 0x3451c9220fa6a14b9101c5bb416f2c64db36498f999ff267ec81a12d95322df256db26ccf63ff4f6058782a67c4c61cdae27ca281aa5ce536da2671055faf485734820abf5b307d5a7b44f773578e471d17ace664c72f9ecc60b6d9360abf70c3098be336727f27931cf4a1692ad6d9366b557e98cf60a9c5fc7a739b59e2b7c9220fb8c64f41e0dff1774ebb4a6d99cf91054ff2faa4f6db4f0fee6327a9e39d3cacbb317d82cbaed6cce3415755131f713cf1efe8b7d9c2152106eb7e9bbe666c56d983c2b7f3682a2175a7e38ff73f32953cda0c27eb9d3f489869fd8f078efddc36a7b773ff9639a9427f49e0aed82ea02fc9fd4a4f76cc0cc5cc15c72a89f137e99cc77a10996f2f0f7e756fccb21b761083e7b6db66ff054decf3f9c7089edd954ce2e07c65bb93c2ee12dbdf)
(pk 8 25 0x1b72ea0965b33fec849d9a5129d17ada9cb034cc6799cf1c5f0d85ce71a8a69e7b922ff0a3d4f4362b1b5f3706d26e36997464a78b89fb32b9d5d127936cf1b8cb9bfdbfe2997457f99ceac34537c2c26a9e7a92376cdb26f339216ee24e395dcb0eb354f2e9e85cca2671d609093fac0a0fa2c9b718ebad8e37d3054ba19bd39f6671354de7fc214dd10db6d8f78b66ddfdb8ccf0b289747bb3e2607bf))))
(br 120
(pk 8 27 0x1a33f3aad778ef5673c0a10996f799718ddc4fa9cfec122659ede37cdc7beb986f71c8b4166ecf5fc2edfcba8b5282dd472899bb86bc489fd85db1bed88abc6138f27513067828cb28ba86b1e2bd220ceefd57c98e40d3262fcf5d519f5c7bedf0c884c55fdbce5839131bd9def3ed453aea18f1341486f7b7990dfdd9d79c162d533c59ed78659cc72ab1b8cedeae8e91b942a2cbf2983ce625863bd945a19e705c82739ee9e064341955e64f237e5d7dd5338b7fc7a3737e1013fff21fdea26124f536eddaea82d47)
(br 102
(pk 8 31 0x7372214a6a5a82c9b1de171bb4c658df66ac5f338f4320fe62f8b7e419ed58cf31b9458d057bff38212d17e1485123ff7c374f0978b1c70ca661e53a2c30ddc4a2ddbaa959e6f05e104b8dcdca2f1cefab5078af6ee32c6fcd3ac849212e6471124f0d14bf27f0593c4fc23777ca6fb33742399af7f67ba82d8ce6e598ea6f1482125174587643dcfea2e66d77deac7b8366becc6e327537a81a4de7f10f5fdc6efbeea49aea9e0df633d27c502544dc7b9bf0838ff4f612fcc5615b227e18dcc79ec526eeca21b53fa8f58ce3f113c2d47)
(br 123
(pk 5 8 0x3398f0d16b9c5d37f1efb33838b38594c74f)
(br 159
(pk 8 25 0x294a54899d15d4afb4ce3268bb4beb94a64de5ae9fd356af2a8cbaf394bf263cb6d758a22c297c8a5a9ce71856997722525d63829c7520dfc724b4c2133688aa949768abc73aefde3b60a5d22d2bbe48abd59e4c4fead32cbdc0a46e0a71dc9b6a3263699422a1b9b2c67f7ab52aa5a6efb36414c6957a8477ecc17e827f0693de231f331f8d34f77698f5210ba8c8928d13d35da108e79cbbc89e2c734dc5209cb44c21191c705084436f756d4641b4120ae706b6a46a4463894f77c6fa9ca7578fd813a6e3722c37344c3dcff8ef15d8dea29aed1768a32108e79c32dc513094d1be5352893411055db098c6fa26e728aabedb55d05f4945373c5ce51f7bae3c5d17)
(pk 9 26 0x7369b1ccea96edd5c6e731d21174377175738bbb6a2eaca42d332c213d619c6a9682f563884aa9419047384f2c6d6823721e38c7c2b57333637df3bb8e7b52d1b2579c5fc61e10b0bb5d7321be50a15f9e0d1759c2eeedaf17cdf18fcc4bffbde37377d416646f3d19d4c90897244cb6ede272c2144c72a38e3c7197375548e42132cfe9e428b385f621585bca106e7945745dc90cb65ef28a69c9b2bb97a2eb0e18b2f73e58554325f31d859cc26e2d0ca794a160dc25d47237da63dd4e824f32ca0885ebb764351c4f085bb3d7f490bbcc37dfc7fe36454d51b82ca6357b78dd9516c8486d977d1cd048b712795817e0aef9b8fed32ef187fd91473715b0c29084ba8171ee77f99e618985df4c6f97448a0e3fedcc0a52d7d1296df48272ccee8b77cd0826d169c51328e2fb0d8c63d8c249e51fac5))))))))))
(br 157
(br 154
(br 156
(pk 8 23 0x78bff19edba25308345eddfda1146a69c53382c2e25c12bde5e534556b760bc6a72089ff843cc70b8f7151a99c4705b561bba7da8d40e6985f7853eed6ddb3d162644dfe52d6b24aeef845da8d53ccf0bf0f4f2989e1f6fcda5989e29178861660cbe2c18e1066627bdc5522c3e350669efe4a9d9b3ac89eefa84b8340dc43df840a2df23b954ae3338804bdba30c15ba6d3f966392b9c482a7957a8f5eb71c791746ad646aea1764eee7402088ee0f10afefd38a1829f9044df0690a7652a963bbbe4306a26b33ae0897b6a67022b338bbe497f9ffee0c3fba396b5bfc5fc28ff5f9dc86571d835bf769171cce2143626c9dd81a713fb3d2a430b2269d173ef1a89)
(br 124
(pk 5 16 0x7927847a9e9aa3b679c48b590bdbc2dd30be744f953ab136b9b)
(br 174
(pk 8 25 0x2cf1fb65c61fe399def1c83e9afbbbe552491626369f905a0f36772dda2b678c1778ea66c9f99ddc9cdc53681365ba29b3bfd34ddee44adef44512a55ebf99e6e9cf534c3f2f88b3fa08aada33ecca0c57d8abcd964b58d4790122eeb8c665fa947e629e0fc0890fb9ee4f7ae05eba894dd93c5d1ace9bb1bb8e0425c69d3b7ab77248ce7e6edfd1a85263bf0932a8b77cafbc41f0b)
(br 171
(pk 8 28 0xfce6c2c1a712bbd711efec225ea05a885f0511e7e39bb23df7558e671d712b4d85b5529c427fc19fee6ce202e54e2a153dd0da10f36f1613f96411757ae6589338ae675363bb5bf3aeea3433eebdb8c7fb1f9b0ccaeaee0ca6513f97ea50fdbba6f4dd7dd927f1f84bbf9d36cffdd488366fe05d42ea6148bcdfffbaaf108bdc7367ec2c9058e3ff75e350fe4794bea9d6169b8ce6e0aefb741b1d1a9ec6be80ac91fc522b1)
(pk 8 32 0x7fa1c6f62a3b3b88e0c4aa1c72f153368194d9e3b07a840b914a83e1fe9b8ca23fe5cf601eb34290fde997a0825bb4ac53fd0c613f8d4951b53f12ce1dbfc9402a0f3639145baa95f66f3dd04bc6f03376779d2827f06852613f1c88ea971280d4bf930bc45e228a982629b54898a350b376ff3d07bb51a8ec5e0685efc097cbfbc44a0f8520f3d90d977d98427abb51ab9b0b8fece0d1d915e26775505342e8d6548b2f10e08c51f80cbc9146a162a9eefcc30a1fa2ceab80454c1809ffd72bbb964bec29e12f7882c7e4ec50bdffcd985977a089d8ff096d5e3f3d4e9fcabbbbc422956495c66fd6f77c9517ac8af8bc16617ba60bc76ef9ed0c43e6f3ceaff148a5ea3f6c976a14578b24f4fe6f7e8cd3bbbdd)))))
(br 126
(br 174
(br 145
(pk 8 21 0x70a6f764a5b0fa81a9c9ee379ea269ace753acd25cda9f7351354bb1e8148f218456a0972d749a713ff0b3a4da670121a2671758a1be27d5176ff6d4ce9a6d3f0bf8a25ce59363b388b4699c96a5503bb552e55b553486ea97689f88a5e4e18e4a6649fef702619d588f6c896011090de8973e4fcde4d889fd8ef1cbfc4bb157575cd93b269df8a6d4fcb4f94df17579b3ecd931db54d2442176a5486f48a0e045ac791e2bb886c47e91d82ddaf50ffb53f9d)
(br 97
(pk 4 9 0x16bcd9fac8b4c4ba26257549e2f)
(br 159
(pk 7 23 0x2aa3fd7ea9d6929409fc22eabe4db4f276fd9d49f8e44c429a34b1dbf1ef10911670c1ede9d23cfeeabed76a97177ef34cce1cf53b67422753aa9e913457bc4f54c2af057a9d4b9efeabdc7c9b4d1a372ed416abc7a9e89b7790bd4468fe0674d262ea9d296bb1551e69711bf963be6e7dce9ab67349d46eaf98ccf8e227a677e746e08e9327145da290bd46e754f4ef47)
(br 123
(pk 6 18 0xea4def977da2ef1cfe65ea047bac9d405c46e176677b9f9daeada99fe4cd3eb837fb00bdd567db4978c6ea9b98a3d149da8f)
(br 173
(pk 8 18 0x1c46702611da2e398e48aac7e10f1c9e558451337ed109b8b5b2df845923f2ac168f34d884fea8ab205a2b1f1e3a8949acef7136148727a44168a4512c453715f131563f63e3d4c674531d225931ef8ab3aa2810edc7f95b94d849e6d5eee2592a96f844eac7484fea3edc404a5a1989a74cd337e29c26590898954dc59013138f547a212267ade31fa82cf5131a6c628ddcdbaae4fcb36671013177d923f26f68b56f18e92f)
(br 201
(pk 6 17 0x1a7a6e6c6ff7d15bf3c86ceffd9543f622df1fb3894fb3715407cb32f53a9ee6289bd721df26432ac7e3d8a44fc45957c6f8e3d7533e9)
(pk 9 35 0x115cdc51baa5dbf0d8c7a4c4357159cfb2544d35eba8ed7ce8a9bdda33a2ba955df39b3f1b895e5a448a10d1319a821146b498bd753788d1fa443fed48a8244ffb51431c54d0846f672a88ffb697a2578d39b1bbab491e253ab228090d347565531084d2ce0b34f6917a8f495c68deca479368a4b8211bfbe455042133bed137a452fd1e3ab0bbed22891677af11be26454fe13228fcde37d0acb3ec9455697512beccb77cc421f2ec8867e6c4a3bcaa37c479b8eacc463d2ebbbc10dbd6a439fc9ea9724265b291e698a3712fc995dc5fc51ffae20a45d2737df242456584bf56fc161b2451aed378f5da671b9f8b522e5f2cdbe10fc99f671251418afb753b4972ac48b78f4947a908df9245efd911ebeccb6484255314d6933bab7e0b0ffb47a4ae348a379ffaf3870254d46bb421e6c7e7d82cb5d332f53ecdc4d93d962d74bd7598c47e3716ba4520f76f7d8dde8fe37433ee2676f5c71bc4f457bf558a9d4ea21d0fb5df10f64fef2cab3dfcd8ce7e8a089b9d749d915d5f69a37a6ad46e45d2218abcb52e05e2a252f)))))))
(br 158
(pk 8 24 0x2c9ef34bbe6910bae542bb51325444779e3ffde3d065e21d13c310cf79bc760d44d14e395df619f86df7b6da5864a88e5cff6ec1a6745c923baaff77d9206431d95f1fb2e2f296222697bfd8fef0442bcbd6a52c5f142d18f2e77376ca9b59914de6d5f395ef0b086cac9f907ccec71eff93af79c8fc0f8bdc5e2651e97b193677843969ef089ca14150be74909e8da7164ca9ef65ceef126c215336def277665933bfc2d956423f3893689bc55c3f1b323bed34756f5d3a088303589a14cbe2127fcf7257691a213399665216533fcceea0bc961a2a78221793c2c7bc865a0d8ed267318c643dd843114da263f37)
(br 178
(pk 8 24 0x10537b1c0b6723dfe6ed2a532ab3c6a97b2ec322bfd869e3d37d0fe638a0e616f00b3846b185e4a872285e918d85ff137b9bc7690437e10736a4b8afc53fd544f5f80e0d4b310de0ec6f79149a6d065a12eca161781b0d0e03311d8bd920231e9456395c3ab36e508439f7997fced0b21dabd465d29b30dfe0b3d085efb73768a7bd140adfaa6eccbfe7e18dc8b1fed02a0a4d1fabe25c4de45541fc54f1ecdec3573ed0e1fb08848bd530f248bef3ed36b700e2c4cb70b3765ea3bdf259b912a9367a073e5fc6e3f75461066aa967b64c53ed8ece78aec068a4791557de03a2b18068280f4c5cb80784c7676f32e762fc3ff7979e2ebbb9d)
(br 182
(pk 9 26 0x31df69e39429e91a78eec22b729b0c0e6ad8f3ee287bfec7bc4d52340e78818df8a3b3be5e1de19e2c3bb3781768492d9e68f62d4525057ac8b1f94ff2d45137fc9e2f65d427f2d5e95ca6255bb0dda070362128dbb68f0445e094bf288fc342b1e6a8ecdedd90fe49e6215f95ebbb93797e61d0ac319f763b13c06284b2d3d710c6384bc76179d58f3bb30e851cbd79bbc30bc4ac324a785eaf34d2620bb704311176dec7bb4091eca12c1c85c71341f530a58f1d9bc86077f18f2d02102d7e2dcafb3fa15b7c644dca2b154f3475bff8c45a0f9fc056e8a0763229bb0341c44c66f1dc5eca6ccc2071ccbfe42abc4c32feb98742bed9ef9324476ff2d31a281fdfd4fb1fc9a5d8384b30e857ea6a48bb4767a04c63de06dcae2d18cb535729ef285ef0384d2f978976d98df52cc68a5f8ed543303936ca5d894dafd7db48e4fe37cbf7c8ecaede4d033d72fdd48d2a8a70562a57c727b8131a2987493cbc3181dd8ab979d)
(pk 9 28 0x42fe9a2994b149bd6756fef1ce110f86651f8e55d131fe0542bf4950d0f5c08a7d41bfef7dcd453ad2c3f4798d44f28e41a5e17b0cfbea37d8f7e834c3936390b30b64817aeecc2457ae47852c33a0b12f89ef7a1fc1dd73c76274470681c4a6775ca2442c728544cf50578936c2de178df34b31becf1d9fc72853d3dff8caea78eec43b7adf080674297e8771f9ef1dfaa282cbca4a4da7237bd42b3cb40761a262203a294c22ff1dbf4f47a5a3b8f79697995bd9e6e4db5705a1684fb44da6eab5e25754d1fedcdef5d8ef79ee3b6782cb72f4e9547e85370aff60b1056cfb4061dcbcd5234773487453083b0fabc5131fa772e0b7abfdb2dd8752bf0cff6abde533d2fc7ff505bfe31f1d20b3ac4defc26da7e51872a53355b3a5c4780fff2e34edce9fe3aedbfc579aacfcaef9b908a192af61efd344cf4cf8586cb93cfc761fd966d50b64ae655362a4d88e856f3bedd93c8665fd71f9ee658ec21379bba13710cc463bbb733)))))
(br 158
(br 171
(pk 9 29 0xcbdccd7ae010661caec551306a46be2012d3ff7ec76ccaf88d46bacdfa3d3ac3299f66b53084ae6dea0117a888d2be8d40c2c699b927fb4c36df95f7dc6d0689929940fbee217aeeac54cb32a98e25ec914f582386653d5134bef1a9ae82388aa24c667efbff3fd64ff02ad3aa98af86fd00f55f714fd700ed9acaecb3ffc409dfe49fe02223fc1e2a030946adb5697fc85a23c0d1affbc4717b089960f3b9108958617b5453fc19ff9b5e27fe561e9754af9a4f41fd67f9ffa55a931a75e971975bc766069a4089bd66d0b3be8480bff7ae2ef951abbe2ce923cd7b319a4806050a796cdda552be0b17a758fb66b11021ffc1a29ea69574b2b1d02926d9baa57de2d66d88a755cd6fb842113c8afbbef715cbc6c854a842697feb2b9a7e58675444031724237fcff06c32c91e2546a6ddfd2c5546a11af51aeb3447ead37)
(pk 8 24 0x8ad3b9367b2cdf60f8f9633b5bb44d173cde3bca1f8d2c794a657c16da0439f909c6542d676492a6e678df6a1f8898607c6eca8544cfc21642c9218bca6ae551c98440682451fbfdbb08bbe556d45f009b9bb1be4894556d14dc46d4ea18a08c948179646852250977cda433cfd87e2ad046ca0c6a46a29a35e584bb5d5feddbc423f762d2351a8ec37438fcb56d669c471851eb3b3f48eb1486f126d9e8d4deff0b0527c9f68736ca99c76cf77221f6a431de55cbacc36cf7e1694d8746a250d9b66b482d92123b817e2899366ec6f2a1de5d9e017bb7e655703e5e31bd0d))
(br 118
(pk 8 26 0x77cbb029a03014176c9b8f0774aed8a463d99dbbb2b626349dc5bf6ea5ff44eb4f5b36181ca65d9d776eabde2d471d68bca6c37da840849d20d4144caf9e4aa5dc52bc3dd1425d2695abfc676e6365c5e62d530a6c3b22b6f48bdfe1489077ea7f9edb8d878c51784a267aed05813c4adff64a789e5a8df1de5564ed89436f61bb069ab7456ccaf3a97872d536f213da26ae44c5e169dd0c00834a98d927a2396a0a1b05b0cc4fede3a8cd36dceadaea8f6291a216df0c866f3ee0bb7bad042f964ff9a12d05aa754f1df070c9b123592171eec9d26e2c9f67b149bfe354f7ddbde5dbaa6f76bbe04f13c7498734c6536ec03cd7fb79a4df3c8f7de62ed2795f3f07f41129153c80a6e37c036e2f1dbfc8f198930cc33ac543b3c9ef17f8485eb)
(br 114
(br 178
(pk 8 33 0x10bbb4e82a610ee2586048d58c858a510240c77021762a10a7654767c87c81534e9f27bbb451d97d9e2f31969778a63757049983c98edfd15bb4e94c9176944498cc45ecf6af19b91ca013c45ac29a9362f1db768546aed1989d66b3f8583e2a9773acee31797cc6239ad36ea8ee369691a2d76dda0436d30ce5f061bb113ae32fb4c9bfb9348740a9d07da6f5c5c132a3faef22c9aed6b516edc6f1d20b4dccc037696baa7a7b88e372bfbc071a9b6060d46bfe7541ad6533979437cc475f8da46e3933bde16de0b5bbe4595f737203c5997fc3689953deb51452aae45a6c072ab192aff45a0af92d4ce575de6ecccca1619eb6a81bed4f4ebbdc377ae5ed37180672c7338f335b7c16e3ff19e758a82e2131454f254534f45312ab591e0f8cdbb33b1f13)
(pk 9 25 0x26965b21257c9e2ed2ac3136f59de2ab08433bfb4a345365123fa7824bc489d54693d0a43458dfff027890e9d31a72d0a393d63fbcd9479f26995f9506a37db58d4c77f84b470d7da5b537937dfda2566b4d89fe814fe1237338e49ec30b05a4397e33ca09378ec46ffb3d0afe010723c9e3fb39b5c31949e9d9a658483e078b34709bff26a442c4f62690b33502cab64245f8d45c039eb0d167b8f7de04c51a8de293426a9e1b2bee0faac07dd54a9b8bd95bcc7a34d28726f8a0522c6e2f4f2692ba502954cfda278589ffe2989513fd34ebf1abae0d4aac303b09cb64977c63fd560b2aa299c8a04de72cbbd93fd87268b8e38d7c40263c2e46bc7fc51ed32fdd644d8b1216a6b0b3c9a0e3fbd34712ebf01cd582fabc03da6d61c2916ff4f05dfec73d0586c8d04e3cf2c346a5533ed48148f289766d6d4aa559359c166f4134c042963c8f453390a9f131e8c7f6bfc8b038cbc2c367cd027fd157f4126bb4ce170d98ffbbbe1f0731609f9010960d5866f2ed174c45d337c9ba45fce98a27bb))
(br 120
(pk 6 15 0xa22d3b615861ca0bdc8974f7b9866efb3782cc37f38c16871d41f1e21ffcc76bdda4dbaaf7b4cbb9d0cefe5d9bdfef42a9ef6e9d2d58e5baedffbb)
(br 102
(pk 8 21 0x2944931eb57da976a237fc77faebccb143f8ce8dca463545f68acf7a69947c44ec54d3ddabd16c3357b39446efbe32293a32e2b57b3c1eb7cac3338dd8cca6726cf44fe33fb15c74eafc771c8ecde85639c631bfbd45956b7156a6156fef5f6ad311be229a8f961d72bd73d31bec87dabc7b44eb18f7da897768fe7645e30c9a97e24d370ed862114d44513d756f072bb8bf8a4d9bcceea7fadccf35b27a4a9fe758587bb0b4de45c317dc650e9b25df63de2511c9562f0b)
(br 100
(pk 5 16 0x21dfd167a1d95f09373107a269d76b8c074f03e54c93ddb921bc4ea9560bff)
(br 75
(pk 6 19 0x6cbd16a9a6a5f8edd56bc4b996f17189367189bc9d4ab0a83bb2759cea4b9441276f1217aa43e38ce9524fae4d2f1c93c4f0b)
(pk 9 23 0x417a9bd1378a68f5b3bb19d14491455cda09f72af1e187ddff812f177655f180fe1a7915bb9b882f19eec33ffa8771be247af1091df1ed33c9a343d339b537c74a95f7ddef2149e7bf519f8c17d33c99bdea26f16507c9e7ba54761bf14a093f8c85ea6ef4c218292ac60e13fcb63de289ac8bde512ed34f2dbcab0b905ff0df05dd8ee10f54758a2424f4d1dd92da85c210eedf9443978e42cdd9e24901d3c6fc54d3a8485a14f4d3639b88993f1c5cff298e45a851be9523586dd9e8dcb22f5590a7addbc47246ec8f73fc8d1be2f12ddbde7ff51bf976e71b768527a298c6eea9a31baa26f137a829a2f80ec3e322a79d4f737a822fd912ac07378298e9326f54ea127bb7df285ce4c17d301cbe371eeab372920b22bde7b8df2bea57dcce75cb23737a6926eab6a4946ecc2496f8bb4c5ef5cafb8dd51dbee4df799d8f459d1ee6cc6f913c33dc89a349301e147f7a5bfbe284238fc48bb289baa6eec27e54209788be24f4dea9136f19649965d517c24f2d5e57c7f219223b754f7c717a6ce890a1c82858bb6ef5096476ab377ffdf))))))))))
(br 117
(br 146
(br 145
(br 159
(pk 8 24 0x36da4760f17ceb8f3967b99cf4248ef59b938877a4c58f6cb6f90d414d75e52db6498d0a428adbf4638e112535b6cff619e69c934ce8525c9a6757268f74284b45488f71e63d24b268029858d8a97ea95517ec2c7719d752d1695314554937e27c9956a0b55eca54b1bdf7319183e712be399c4ba55d4c81a3b03758cbc41f26d926acf4f71fbeea91bb8d1674462317ea937246aa59eb639368b1f98b243f0f82a2ce556e5b91c7ace6317)
(pk 9 34 0x31a9436ca533dddae6daf7ae74d12e49033f7c51554bcce03f5d049ab0e852b8d36e7365e673efda0ab6c2d1717ff6ea9a7ba82242af369b63806f5e29a633126dd516fd06b88712d504c3a2c9206570926dae54128414d396da88e3b9b436a77ddb32c8fc92db7ea55cdce861c4a55bc1557e7b9798d95b26f7eb254a95755042e0d07b1cae4d958c633cd1ba15e2a09240dbf6b2be130b29b5bf2955d3a4d99cdefd461e8a78ee352ea473edf2d1cc0f4bfdf73aee345988b5b7d8ea5f8830e817c57e7a17549e341317195f6bc5e95fd3ff29750bffd094298caf9fa6386f52cca963ebc0d7efdc5a54bd1f87aab7e8b45c6e01ab9ef19c60d78bf5cc8d2a065781b4b9d3384d4b552eaaa759d3ae6dd2d4adf98bc5ab3ee2af5428b5cee33d1ba82a5aa40d59c7e63da11ea5bb5ea05154df8ed7b292a7fcbf396ea25f6452b99897e8b219c4d5127b5eb5b4babfc12f1cc7dffd9412481b7e3f1eab99bc264168fde278e92f2bb29cc660f0db5b9b38ba395f36a2eddf72dd89cdcaa821eee62d2f4298a83fe0ba75174ac739b6775233b))
(br 109
(br 169
(pk 9 29 0x62069e924dd21bb4e49cdb4486370685dad6ed58c5a669a419283b9adea086eaa3595e1309bc77dc81a2b12c1f276a145a7b770964a9a98d7726fca427e91c92e3ae47fa35e9edfb48eac4bbb906bf585ace76e6b12cc66f5f95dcc93ae578f1926d51e56fdf7031dc6fa6e4d5736121738adc239353cf722524d4f3dc944f3b32a3d217e92642b0af996a3b90c1f12e65a284bd63ddfe12e6a17e0cf7551c70a1c1deb157282d4b298347384aab07d0e0b31b8daf53a965306f3325bc55e520692e1d9929e83b2e7a40827b8edeadb307df7077a68413e59a77e0b0d84f3152c1fca6cf9a490d2a24d39bcd215e5466339f3613d7e647baa85c71c3b635d39ee1b696cbf5847713f298dcdb1e1e11d94d586a2dd263df4baf965c655249ce4b9dcbae7eb7b0835ed)
(pk 8 28 0x348c918adc69ac745738d94df233656b079141b9c1091cfdb7228e57e3b09e7273714489f4e32e24e8768712c6b711be1398cb13f4347ba68ac1e396b03616a8f5c4fa09bebf524fd0f8929d616483c25af12ec7a6a9dcd8e456de32cbf64bb91bdaaca156de4dc22b464ee2a4e994a93cddf141c7369ed606deed6c5615dc9bcc24773a82095f84fd36ec710eb75513d8d10e25877b21c86b2b1e33fe30b2b78cb185fbb9c2ed21d8f7e8043cfb7d0e07ce4ecc6d7b8cc2d6de29b9cc90bfe75f7f81d142e0b3ff5e47811e953a541acbfe2385ca6d9bdc851ba5bee655fa74b73722915cf3ae65339c4707b99d81dfeaa0defce722d2c182139e28dc16ebe3b492c9d75dc69f35))
(br 169
(pk 9 28 0x24bd5f31ba9427836be324223876be5688a835bbc597ba960b5487b928bf15eb7363983554454f263dfb4e20b39148cd32b295be1183dbbe54999466dc89fb953c47388e3cc80ae6aa2ced8c74a06d9139d489fc627b5edb21c2ce621cc830653c77b1e18d43f349e91c7948d8aa194957c736508a4484cb736557f33897e0f31b0e91cdcd32dc61b2ef10e7794a160f35d395f2fd85256a032a502a7c514f3514646ec4dde5081996d988cdd92625f9b3e34f0598f1bdf875dcd0e1cc424d438ee2d6ddaf7b83e8ae33e7c464e2fb9d88e2d0a77bf62fcee46b764b7ee704a6a84e2a52b7457d8478b04a1cc939b7af732427991e9116f7169f9cd9187887347ee1f66472bf64b14f1e239d27ae8ee30193ea43f57c4f3de7377621776b0310f97ee11e2aa81b87fc04a4cd5378b41f219548e319f94bacc28c55327107812e24ec7b166f07c8624d7e317116b0a9db61b158fcc60f5a8b9cdb980f1ef37ac4717cb2db1272fdaa4a78a25c931e867e516e33545a0d21a8449e6ce227b9b650f06ebe732ac146e53bee53aa9f80b737f656036e463c72d7fe9a240f2be8c279f87f4e2e23c341)
(br 105
(pk 0 0 0x0)
(br 201
(pk 0 0 0x0)
(br 199
(pk 4 7 0x3f10b28b541091dbd)
(br 113
(pk 6 19 0x499ee2fa978e9e670ff292a9bc6dd2d2a252a97fa5c67d864fe2c55e3de98e1a19098504e112e19f1)
(br 100
(pk 8 28 0xc9465f9ee6a926c773606ed6bcc6950953937093798c85392ff9269ef56c79cd83987611b89e6457f8c5a73067fb8e94e36736ae301f99b96f1cc0ffc8e0955490ca442da96f9872fc5a49bfe68caf7238189f4ba44f32cd2a9c58f6213c4265887e66fdb09107652392fcd50953b1c876bdb237a42653223819d8e6c9373199aaa59a125f90e7fe38f77119d975e27ed818f709e926771ffb24e249d3b09cd81dbcc663c9e64ff622c9b526ffce26331691b5abd043e399de85a9ed3bf0876bc49ca50a326f7ac782c1a98836cedfbab35)
(br 111
(pk 2 1 0x4dff)
(br 217
(pk 6 28 0x2e6271071ee9e6773650317dcd98cd29f34af9c54aa0819558e3b19378f73f7ddc612c729ab641a238352693c32578e53506c299c4bb1ef1ff)
(pk 9 32 0xd6a563989adc5af1726d4e7bb7a852a0b968498dcd90e0ba7b9b2adc92060474f37e09b724c8dcd8e6d94a78b424e3553f194a791e920516b5e460c4f235dfdc9cd87e5ae30691fc38e6cb71e1262e474a0313f9b2352b2d04d62d27b889f2a06a64c60ab299396dfb8d420f4a98a95a412e25740a3b11c578e5cd98d4e7bb7bd0a71998d389aa239bfb97aa0e162a25c32932dbf0a3b1698c73e213614adcbf2be3afc6e6a73137b09c54134832ef50bd31876876da966ff86f1248ffd4ba58e57cffdb6fdf70326b111fab05f152a86fffe3505844b8de6e16cd44fe730f68ca759c52cd308cffe235b88cce3f2aa2cbf718b5854a6fe9d6e625b8bffa753de9343e7f8961f9374a1cff16b19949bd2a0f31838c6ff2698d46a977113c3883a9d6ed78e49e2e761379b3fe9d6e554e9fe877a279db992a0e63c960a5df466a75083cb55bb9b6fdcd94927f9fb6c0daf16e3c119fff9859d8f05c1c67d7d04a0b241f19a84f90f6517f2a6267388ecc643fdc07eafcd9ec9b6519a2c1e950696aa12ef388182ab706a853790cc6f4870fd18ed866a3221)))))))))))
(br 114
(br 116
(pk 5 25 0x1ad85d7db6e76cdb507ce24f5511c5169ac1c8719718e2c464c931c58ddf30e96381b9b)
(br 158
(pk 6 17 0x12a4144da05daa553c1a28faf9f3ce3d6712ef121c67d935e3a2d2c24657a2f096b169cef7f792a579aa526d388ec877bc659716a2b8c1abd599c66755ff)
(br 136
(pk 8 25 0x7ad667767b93d844886cbf1683bd18b7584f716b32c923889664322ddd9186b6c66c926cae485948af1c8b585bd0a6df121a58e4eb8ac5a796325ec9f1ff0b25e2d755fa6f788bec3164bf357848f9a0ad976c8ec67fc32de6f9ac3896471e07fe63fc5fa2797993fdedb64991eed3dd376a7df3c71fdc1cf1168d3465e6ef3c4fe352c0f14174d671199de20208083fe1b16795160295f3578b5f21b99ec5dd97198f4ce6f9cfb555358d5e9e732f13cb49a911165fe3fe2ef732bbb48b2dc7937f469c5cf1acbe556d9edb503c843b159ccb5350b7f46617ca9c4f74288f3d93f273364b72e1689f52e37899a7)
(br 96
(pk 6 19 0xcb3c363b1be0d4de2ba7a0a49b6ae79fe21bf8f4d33d7e4d2f234d2429943917849bbb13c669ccf37b763906a69684b8df67ff)
(pk 9 33 0x1a54e6b9523cb2e3299bdfa0d21b29c4876198c0e310bc7a31f5b7cd2ad4b21c7ae77ae629e09cb866cc4926d7bf3185bcefbd551e8bcc8633777fefd34cc4d61b597bc8f78bb5879e639ee557aef1db5485527ff8cf329597caa44d4f656231e7fea525bedb7bbb5eb91e7c9648f7aeab77d52e6af49fe7adb7cb2efd24c9ed354bb1f8c7a6fa326ecdf70871ea7ff98def618aa2f30ec303a75bdd56ecd5bd71b32f2799f00a3b3fda247b0dee52d6f8c41c4fe31eeda78b5607ff4ff7106c93abc31cfea9fe71f79abd8c63974623431685b4e3dcf798cf7665f9c6632f24bfd9715eddb3c249fadb51e22f22d22dda0bc6aa3138a9e059a02ff3b095d3526ccb67955eba32df0db76e3ffc77dc5c7f9c63671eee2cd9d382799c6fba3d8edb349fe8e9661da8ff9aefb17687a9ec761bf4de47bb4c852f493dd5460f9379b6c334e6ad8eed85010bd196df64b298ecf71c84b4d7e40ec2005336a906ac342baa637e9bddbce9d671ac2ee49309bbea5a311fbdeb8aa5f16b6a37ffd52275e9ee0761926956793d354b677dd5f)))))
(br 154
(pk 8 23 0x1b5067b90580adafdcae7b8f7fc8bac1e7f893ff0db86abe02dbacc7fb3dcea5196eed4eb396e2cb7fb5414ce9d454f37734b720b3a2e4e8ad340c667fb7e439ec2585f29ab74f2320bad17d4504cea9068b455916b1affd8ef85e82672781a49d4e6129d054af882db99a7bf4de673d80d6e5a177d8cfbf1197fbb01b3f2e6f87d97b9b21c658fadfefb9c425facf07d14af95c9b05f780f030b70b67a9e9bce26a84ff2ccb2e2f019b533e60cdb97c13edde599c16326278bc15bb31cc8bf580a9ee33ea8a7a32676ece7fe032fb91377176b460649e2fe72be8b6e9a6f2315aa9840f4eccf5a31ffd46584e6f4f77eab53cf1a2f24d241717f661ea78abf7df81667168769e322f754aa2fdb1)
(br 197
(pk 0 0 0x0)
(br 172
(pk 6 21 0x1b67fa548d6e373e3cd91e0ff90336c2c7bfd9d5ab13d9cc96d9be1a3ffccd62e551cce759ff039e818ef07d2812913d9e9a172df03bf4f48e1d662c2f373b945e1d26543)
(br 156
(pk 8 31 0x4ef31550e69cf7ab3fe051fe2f8b59edfbbe063bce2432f7dc6ef7f367f8b9cf598d1998f84278effca2aa9619a45c0c1713ffdc4e6d6c6866864dd78cb2f134d2fcd8ffe5990f9b0bd5bb329749a237cc447ff31ac741436efb4d52dfb6606370b96fac886c98b13b37095f0cfee6914bd0bc63cdd5037bcab6bff47f9adc79b0ba14e6dec2bf3720bbeb217e8f5b52a437228b328ffe6c2e5f92ea95f7df7609a17cfd26d3db8d3ae6c37d551b2463f22a86a1360e5a8ee5319bf476e27fa790c5a31c29539bc36b0f3241db18a252abf41a0664f36737ccb7c6216737da0af3d95dcdbb9356c7bf4a6437361a36cdad161e6195f05cd15f6481ec986c664fdc63858e7373bd541)
(br 158
(pk 8 27 0x13dce27b384f65c5a23574d5ce649dffed9b65f70331810eb29a549a398f7f99a6771a790e71451dffbee3fd19de2799c1827e48b47781cd1dbeed997bd02cf3fff91de6addaf17ddcede6ccfbe6d90a472db75f1999d9e1638878637dcd17aefaf107b9d57485e0f26ce35d7debbc5b6320767fbc2ee36bf7ef358dd04678e2127b571f3039cd2748552f07f671a019b4925afdedbd773a2b4cdcda87a7cf3ff36bed9b9cf963789188cc6778b50b1bc73c92a96a5ed2ed96ccdf483defad34b5fcbb929a14de4d8ed0565678b4d2ce815d511f8cd0cefbf9dfbbe1b19c199277864e26e6d682fb9b61fbb02dfe253dcd5bbe7f832a80d641e7ae6d7fcc646b8ddf7dcc9e707ed9925995d2a0b037fb8e6a823721f5)
(br 98
(pk 9 30 0x3b2b6f49c9ea9aa96cb9c41dd563893f66b6d1245f863fcedfa07058e4e2876793635a4b0d5a714f32af0393637dac9ecf61f33fc5edc89ecbe13771ffd79d5c730b2789f35e217e318dfe49baf9aafd6edcde27117d5b1403f5456eddac767b8df66fd3016366d7d15df6d95cb20f24d5f03e6e06ff6d3719c6eb02e6f07d16e3496d7caf8fb736998c66d9d7c89c62f0559e636c93d5ad3d9926135bd25b394ae8af44f3899ef5cce75707927e59f6d36ed9c7893cbcff3fd3e6a142bd9199b44f438cb39f3bd15d37a8de17ff859fa9b0af5a0e73c32681f3cffdd9fece26b762fca676309e169ae7772c55fa53378ecff2f0bccbcdf119d8c1a8c7bb26cea0e1598c5e2e355c5861e1d41d5cca9f8417d4acbb664b8422bec8df2698f98e35e93524a5dd8c67acf17c1cff67296029d5dae32bb763605f7f58e6f5bb12e52ac996fd2abdeacd3eaef926d99a2cf8a15c5cdf489e6de90bc9ed2f56eab283dee78eed8e076ccff6715d8f63b8d5587bf0da75c20b19ab94a76dd7c5f3ae99b5d275ca7addb1cceeabde4df126dbf0617b993caa57d5a1b19f3c0e496cbc42edd99)
(pk 9 28 0x5565c6fa95a6ad1ee069565ceb4a3bc6d37c1e8b45ff22f4bb0cdd8388f45e122c439d5b6b2c7ff81dfadd9bbf1e73fd9c1bf942c6d3fd5cc8a5ca676327475c9e752d846feb0c3340eea7db8fe7c5f27b17d2a0f2cb2a2c937af4b345fa78d69e3bb31e494bdb3774a75319be6dab59c8b2427c83c874d61459593632a97aecf0b3a83d98084df359ea556838bd860392e4d0569b920fd4d7149b3aa780ece26eb9d15bfe0c459d40f9f293cce07c2159bc3cca7b0793637c9e163affb217c8bcc398dadbb4e99710b2e26d55c9303191dc67b881cbba94b4b98776db30d68642cdcff2abec0e631945b599f7e058767127e481eae1965b6d973fd54fffb02c19ae68767f82d7565df167b64245879786fbb9fd0c84b2fdea6f37eb40f2740f976332a69b30bcf0bd4ad926c0e32cf1982ddff10df7a1effb24c66acde9d76bf5dca683561b39970dcab99b0a4e37598c5771458c7a5db6a52c84dc7220c33cdf0f55194ebec6e674dddf3)))))))))
(br 112
(br 114
(br 146
(br 145
(pk 7 28 0x322ffe4f267719665f648cc570d0cd0c739d72fb4e2cf90a832dacd8aad3ddc93538917b9122cee7f6af158ece8832aae899cbe8b24cf722e82504ccba9aa704b898e457cf158aea0e122cec5a17cbf588c463ab28a2caa184ccb6a9c93127f1786c563b7b05ad2553cb77338bc4b6a1b71a6b579fc765dc2f90abb338bb85f3d71eaf44cf62382a0e63)
(pk 9 30 0x2f1bf8c04f7027e58eeb8e4567f168dc9410bd0a48aa5dce5d068911d1332e8e33084f7a58874d99c9e21e548b13c6425c9b15084de67bd99b3e516652a7f6e5167f71f72c54ff6131d84232627a35ec85d634713ae4e96e32fab8ae0d3da5422109ff578c390e048cffcc73b755b3177c7ac16fdf79ce2b9d83e6342117ccdb579aa434a9bc87e44ee42b896f62a9513c423b048b7e96d266c37ac64db4123c5bc2144f5bae1a3eaf192f460939d3c5fb5061c52eaf179252d8e04c0510f4b69176eb8d29ea22f4633e48768630fb57bc5aa61134f573f99b4a9bd885d9bc3bcf57054471772a42a98a66fc92793a3267279bc77ce2cc4c1c61c323346428f45995dbc66ee4c8422f3dc565310ea34b3fd9c15eb0a421cf1fa67de7f39cec3261f6a0bffcb4462d9515d89acaf160764ec8bb7966f6b67bfc5ea7168ce129c2ef588e33324d8adb34ea54ff4f28bc446bef130582255cd11a5da98b41dff88ea0945845e3326c169a4f438dac4957c90caa66cb50598b4cf22f2ac77f2cd6ae6b8b5f92acf7f8bdfa2d63))
(br 154
(pk 7 21 0x71a97d1e77bd8f44c290b7fcbb37833bfd3de86807589e87071ffa7bd2f1c5779c4567b90e7f3db3d345ecbbd3164d05162784a699d970899b36dadb6540111a9e8b08bd7198f967bc2c16b8a55ad9744cae9a3d4f3dc16674598e10cf7bf97220af9e64cd2a15fdefe3c958931934f0f2d3f9126b75c6724c104f7be724572ee45e11be628c7b2311b58935bf8bbb2fbb)
(br 166
(br 160
(pk 5 16 0x7f656f3d86da471671c5447bfedd8bc2b37cd7b269c4c163265fd)
(br 167
(pk 7 20 0x3594175cc464c8bd98bb2ec5f62d2e363bc79c1c45eb0942b29d7396d3bb033d33d0978a775e5cf2d36719bcd7ffef013affd1a282573266ef2f34e765d342c45bdcf2dfc09abcddb167282024dff33c4c69094d5e246ff826269a9e65db)
(br 172
(pk 7 14 0x24dfc770961d73d998b219ce0e45999166f1de6d110cfbc726f79def2439d737214964578b21eb0c99adef61b24cc0e49b362b8ae0b327b913536ecdaf99ecdbded63bfc8162bbda2632d3d208ae3de3fbcb2ddbdee705a34936b02d4c53ddb3fe43ae29639a2cf77f24b02e70e7c93f272833ef3dfc667693b)
(pk 9 26 0x24432f1f493d131de5429bffca637844c81c7b8df02934664f65e2c2f75cc694b7f22c1ce752586da5a3433f0ea524d4e8cadf09fff410c992623acc7504dec317955977e8ec7b8144c4da794566044fee31993d4163be1d4a4c9a2da5eb812ccffb916250534df048bd9258f940e62ff045fa67de6913ccb3a8b9d02842f2ddf2ec0b3372ffbaac375ccab333d9c75d6f82ff3bffc415795b734cec34d8e733bd8d7d3a9e3ae672ccc84f7b113af96fa0296464c8d156365d6dd045dc73e56d0ab17e2cd1cba6777c5dcf246b6c2c6f33145fe796aadb3e6821b39d9c5dd34d3590cb76ef9bd86db4d79135e4aa9e3d3fb766f61b6ca6e71978e917674234b174b22eef2cda7b6d9e4aad2e32cce311070cb6cd35d618ecf59edd90d8e3d32e97934b388b33133fdee349bc4f33fe899ab12ed9975647577734f1074e9be37a755dca6ca5ebb3c9b6390eea9ce64710b03fbcf2c6b69b24c9a2f28328b7bfcb7e9fdc6d2d3059e452e5f1abe0299bbe7969332cd33b157))))
(pk 9 28 0xc7b8de9c7a5a69d45b0cab37afccb9e6ec347cb7642aef5fa359737242b38ecddaef719fe9ebf45b77372cb8ec29125054b2fc6fee405925976655e322e378d7a216820d283d1177e2a69d3a244d8ee76739d3d8f2ecbb8624a185dafe54c8d9f13d6524317786a748f4a97812097ae363b0c0b2e8731c71b9de94d8ef11c8b4ff411590e4300e19eeeb867de6265c5ea0cd39c0d12e792eba22b1cb6feecae2be536ace957bd34e593a9e4398e10772a65248ef23d8e24bae2ec6cf23262f99502aa88f73ed47f30dbe97410bb7de82b304a753c618b3dcaecb8f409973bd9e67bf99e9ece4a8decec5ef070ff1780925a67913d7fd1317bde25d90c87326ad92c22be5c2c076ed8c956550477355bb966f94e9566b1ce7dffdfd0e3ba55d51237e1816a0a985acecf384dacd51dca62d379782d129b07cdb0bfe8a2cde532ed0461cb5840fe7989950c3bca8a6c26582cbb863e79dfe3b3167996f4484f626649535b7b18caff26d8cd518f58687f9932c2106ac94d3fd1b95133ff08df3129b0ca27ba753c6f2df455bd3fbcb31a54218b0c99fd88c6b31be157345fee4534f1ee78de131322f150bb7b9893da5963b39dc7ef0771))))
(br 156
(br 146
(pk 8 28 0x7a3d0f4598ce265b58c2fe9e0441ecd83e76548427a71391903b7be91b8cbae78d11b9ef13393055c6d5ee76eed25fabbe5352d486a716b24fefd319a4bd130fef4c61f0dcec959d3e45a29731a6a99d134eeb08e672d5d526d3a3b6b44c5afd7c8785f9e9545a64cc3d42099198e50ad9289b4d5b583c0abd362d58e767b99d1301144b42a95e6d238d2932f0345bd50071df2792a8e5e25d428b4bbcf13bb)
(br 154
(pk 8 25 0x255e7abf53ccf32676d45e71ead3ead379094c99d4bb95cce63a4db5124c8f77709675188ce3613cb32eac45e12b8d6d4ab1c677578f2d26153093c64088d6f8d312a311dc69dd9814a36d0f21e712194a67c26d17927050934a2512190df026d4eae81518e49891782f8b9d17ec69407a34ab5999b7767f86f93d4a6a9a3a30df2bc1536408ae64c2ab36848594a124e9e3524aecf3686b77ca4b78d2b7749718c9d67518924711e38fee88422b278bd4a2d2fdf7079c4a5c2572ee5be61d993b0503c2aaa119d95c9e553c82c1511)
(br 118
(pk 6 21 0xa5aeeb7e8df2fcae0f24c0fd271a551b588daa4b3098ee1936ec1e32660929347abc591981ebba5cdd81c2a03b76c2c62c98977)
(br 174
(pk 8 27 0x713542919a2dd5b2efac8476372241d9b915626952a6cc5b083c5db38d1c09cba53c7aeb824ab085522f17c64e266e4499d1307b4db2ebe5d925ce2b19375696f79a4927471c5a6e458d1d18760e5d9b3719d14c3b0701ea5fe7117afc123b38cbaaba09c6c26afd38667918598c09888c373fd0d0280f208f79d7a45f511f7d64213dee1e3bea3899aaa08bb2cd417bc480ed2a0afc2198e071204c4c65fa9466eac371f2c0707bba2ea81d978bfd348f3b2cd4b2fc1d811671dbbd3a75d4b06a24c322cc48d34edd1670ba2626ea1bdd868e9d7b852a0a6ba9b5bbf9)
(pk 9 29 0x3d15842635b51b9a20f3f8fff9164dcb0d5b8e0fc906e727c5d41c65b76eaefa079776cb181abfeae633661f92f1a2ca498e24393591be1329fccc0fc841603f211cfe58423b6ca89a22f4d751bbe4ffe934e420fd69c4ea376d15a6fd530b64dabc535d74baae3347662029a3a40dd9a8a8ddef1d212909bf3a4dac2c851671590dbe5aa83773c02965c62973d6496d331f66861e90ffdef3207913815cec7244f5b5755e2c79643d177ffd2d98ca4b7661319e59b8cbc574432b8df192785b10fee238b1ce9bb2b4eca609daa262f174c632e332d8ef47f10864c93e27897544dad499e4f19ff1642f81f4bd7c2cffa4c37f77b914e9a6c60795b0f48aa2772936c66a8abf11ff649271f543b8147f433f4fe3b3c698b0ccbc90a5bb198b7bcfd090b048dc162a959e1d02a6b8d5a43355b2674e977081)))))
(br 102
(br 146
(pk 9 28 0x3b05e13adfa4d9c44ba74c39bdd4f68d077936e730e3773262bc77b678be22cac7915fdb099c459de753f86b6594bec24c6d28779f2e4cdecabccdaef3a8ee746e49d726e2090496e4c53ac7b0ec90bd8ed3ceb8449b7a2be1358a457ddc7ab315ce4c7716d97e9dc7eab8af3a1dde8ac6e758526263b36726da27bfd3acf73a6a2b958426f6ecc48053b61e442b9ef1c259d6d84bef2427bd3d97a31f3acaebf13e54470eb91cb7c5f26daf54bafb3cce6ed9e2fc6f7b6782435e9a2fb21c5721c8e6d9d98e38129b11c764b8dd9bbc7126f21d85af9d08d67bd4f0bff93b8f7f4db7eb3df69d7139dbbea6ec22d72a3e4499e7afd5bb4a988455d18db5ab5b76d9978259e4ef5088bdf71664fd4d4c766c9b3acf310f11b9d8447126f731cbe23e94e26714c719d3159a23b9ccfd415d565504a50517e8d6b9a5ab0a95c62f94c947a21dbcc9bb22e6b1e24fabec6775a51b8c8877c542fafc6d10e79165d24caadd99c2facdcee3612fea4a90aee23b1be97efb7b17c1e027ae315e10877349a5f9eceb9c6e9e0e15dea7456532d308dd993b8bcddc3d2a465563)
(br 204
(pk 5 20 0xadbbc08e2fec913d65c8bd582c51376ecc45e77d64b195f590ecb8cd5adb)
(br 98
(pk 8 25 0x9a0ee445eff19318c60f17b082c9e37088d13ff8c71ffb0bca9794da4abc9b2b17c4389717b0b18deb417debb6bea536b1e5d244f479c732b1eb04fff573441e2fa9416d6933fd9c498f225ad17dce28f18f8da5147cb294441c03e5dd822632ced877d15be4c7c961cac8457338cc9b3936d5b6b5af911b78e64f5eb8ad3573b08bdfaf56cf28bab667fad6b1ba94cecb82dbb494631afc47)
(br 118
(pk 6 14 0xe77ae3759327ec5f5290dcbb9ac3c071bb9c5fdb08dae6bfc5a6319499af4b84f6d8df6977c958b41e498c99877239b36b0b)
(br 183
(pk 2 2 0x9ec251)
(br 82
(pk 6 17 0x1def1167e47671ca4f06c2c37d5cd13c49e2437c1b0f345972794b570598e24554900ceadf31c25662b82e02804ca946e1be1)
(pk 9 27 0x926848ec1cdc8e2c6148c786319443c07670bf54bf94d209cb7f94492cf092aeeccadd83ce212c3249784f07c21adf25def13da2d523fd6bc9276a6d79c8b2ef1773d9b5970a029a23fde3f249b3cc925c9b0ebcdc7458e78b5777098c89365524f098524f5d4b7915de2dab3c1cf14d37ceac33ab2617e87af9c91befd59c84f94581cf94924cf52a4d9b5599e46f8930b3849ed4dc648dcce6b9bf29d7e8bb81cca6fbc5df58c1e7fbdbca946f98d9154e1c9b4ab217cb2e1dcc60c26f26332dc7ff94a6d9e389e46f8935e2ad3d17d4b31ce98edc838eb72b916b356958b7726f368ee4595e1035fcaa5e3ba8f74a37fc8afbb8e353f9c652eea561be5ad9c615739d4a6dd66e1770f0c3bfba8eccb3d3a9be2ac8d9a59877652bd2c9a0fcf30b39c6fb3707711e22affbcb0a55af73e5e1c6fbf47a074e9e1c297ed4859ff9a73e130b387f7a62b846efd377da8bc2bcad9e33b0838ff3a9e389540e9d17bf4931be676333c0e4f610931878244d87eec9a7f24ce2513d7e718c5f06b09bdb3fe17cecaaf1fe95e2149e1cf91da2da625bbd60434471a4f71420b212483cac049b13ffcce12168c2ca78ceea0217a4b768c460e319b82c471999)))))))
(br 82
(pk 5 17 0x4aac20f8ee7b71a7424aec84e2c93ca10520965b3)
(br 204
(pk 8 33 0x27c0e5d7dda66d6ed94931be394e9e3ee309d2849263765259b4d4bf56da86fe59e5b8ae83be403d047a2ec1776d7b0cf9e891a7f9d8bb1316fb8993281d3cc32941de40bec073669c94dd924bc430083381c707278ddfe332ef6561b4b82530564b4df77d91a2f2c97cff1795c86a70b0081e747bd3e2f9263761a1cfb3098cc6ca55380e37591107f82886649ea702039b95ce3376def9388cc9e374f80e873765e039284416c47107cce0764a26c60de5f58218878e7f0781d9261317b08be0b025de33d61165cc62ee7127ceead)
(br 174
(br 72
(pk 9 32 0x15204bff22ea50a59745af23cbb323293169bb907ddae8398a69d763c9369be71c2cdf27ade7bc4c073b2a42ed041f3c5a17682fe04ff0a20e051a03b8c940707e18e24f91a87750ba910961370041d8633751e51a9e135883bfc8d6ec4417d2af1234e2899749ec3369921d3595a6ea361744b8c46917bb242076d54a47bd5bdee332039bc6c5d7f01d0e3d17c0fa603cd10f867bdfec44fb38253cc7b8d34c942203f5550afbb12132ddcc45a25dd4247663a1cce31953f93c03d5088969c529c6a34bc6ed1665f21255367290c762d21c3386195bb7ac3c7158b77700bf8baf1289cb69865e4bb175c45d574d097bc1c2fb0c8d528ccdc370dc1d4e9eea5397879071961bfc949a4f235bb754a5a0889bb08ba99c871be728206866262e8ba0f4117ca0d2b2495a7020394f4144da66755329780efe094f03f0cd953a1ca0bc9ba864dc911294111491f29a4f3fe50b39c63f1dbcce5f9aa328981c7f711282dd58d97)
(pk 9 26 0x336c27260f2fde4f53ad5e6d11e4b0db327dead2a61329724a547c6fb974ced5e5144c1c43cb8e36f7bc5e5fb89bb7ab4f9369519b33610a49df2c1290c9499b4aecc4ff7d7905b0c33433699699417521c64664f49845a7cc72fbca7486c936b0da649b8d1ffce55a96fb887ea79278c93ed32ea758e613590c80e22149b40bc93aec77504564a093cade59269dfb09bd4e3dd91a752b7aba538f1ce3e4417e2ccc22279c40f756671353ec707b2e570a5e5fd9c6b0d54cbb19417c8c7193a3bb7a393c217d4a0e4d788bf13126c25e04c963e986e872782c4a1b30f506de463bd2ecbf9d0b7c08dc9b3aaa193ede8cb1e3344cb202efa8cf26194f247cb64987763de44ddafdd416c41d98f4add8865f058100838957aa8945dce98ef2247bdeb9cce1effbc809794a93f1fecebb6aa5255bb023d4988c44ddb11c8bce48898b7e82674611316ef0855462ef19bc844945071c9e2552988099b5f82e9c07279c9a260b0950584361e3118b6bf9749192ea09241068ef578f62d3a094f0ca2fe4079504a19f39263976ff194d3143865bb03bde5da26bf2341e0ca82c27b90f8e9d03bdf949135048faa7f93c2c0b0d24ae6338e5))
(pk 6 20 0x1233a5d75408c766ff617d99c7a4a6efea3fb24484fea2f482d9b24242c6cc17d4bad13de643692c84ae71)))))))
(br 167
(br 102
(br 116
(pk 8 24 0x3a21907ba747b48a291c408059c02633f1ba5a320211db39c1c10831f38393cfd44d79ead0f6722c6e22b4a95c2422cb81a64f7dd8e25e7383955af52996e20ab7638fd8e39e2ae5d4a45532fa238c505adc7937966b471db0f66d576b6ec44c338b5810aa03d13a335bf369648f7d8940215ac889d1791e8ab12285805ce1134597569676a452a8950a48a747e6580c9291c6029453c38a97597a3024c887d67f39d4cce479aedc722e2c68a22f44562532df6114d37a322e78ce0e2b9c48c572d24beca27beecd65e9f)
(br 188
(br 166
(pk 9 35 0x2cf51ec5e0bca6ee416e2a2a2c95ed9ca2cc208567137b12b98763bee6a074d62a6f6ee6e472670542bc84f614b6592d5077b2d528412b86ca7c889a3cbdf29f8cbdf4ea2f28bfc9ab17132e42532945296be9d338cc25b3acca3f4d8457177d1fe50902bd47106fbe89f6224a8a6298bcfe63f5ddf31f662f8c78c0c9207ca8a3db782eb43fdf8d66ab114bba80eff7117b24272e324c9caae5de0689484457a558abdc262f26c56c55accb642cb9dc165c47e5331a2bf2b4b86be3d59074057ab091984407cb85fc8479679042c80e0cced580eb4d7976fc776e825284126d547d9a7942b3fd281d2ae2388a5c294822bc247782d92a66506d926d5aef80cfcca7724dbf04a40862ae0232cd12a9eddc8bf2879feead308955e59d5ab6e0ead8aff9e231e8a99d1ea7f868ac2907b390315f5851ff0c3ab61f38f75e1895ed7b0d447ac686594f26a4a94d915feefa790a3df4f1ac4efac68072138aa7b90573f596eed6df894f)
(pk 8 26 0x3289fac1fb88df341c4f0b1b413ad921a653302d8c9b169d1320fc1c64dac92acce0b5707a053ce2570f3580db8770ab2e08e75070f33f0cc35701dfc7f4f0d5f54aeb3f95ccb828e49e3262f8d3026257158bd966b3daf18fa26bc6c0732e238a68bcc5e88a0e6b2f37fd8046e4c98bec5e0c71ad66223fa24f54999d4a5369aa63378bd895c44530d90ade7b8dfd14550844f4662f2ba94e48b703fe3b40ed9b7e2fb4d3870317813b8aeff19acee997ad))
(br 98
(pk 9 27 0x2d714a9266f17b241e636b03b67d4f71c729e806076198cdeefa6d648cee8ae1a7f1103edc07ebc11e8a6b590eca496481c11db6524a97ce2f5d3ce7745af4c9a7e6de38cbeeff8dd321103b5927766d935976d35e0da6d6490581d6ece0303a8997ad09f971b429d66735a89949f5a65cad4fea3726d56ab8aed50cd97089f89e27db81cb23f372c70e773ac33ea2b354ad57c937633e5953580f2b8915d41e636fcf58ead289bb7105457b714d3c4fff179dcb77941fa795d9e062bc526c57d69a75aeecadf944ca5e9514c1ccbeecaf3221fc1eaead7fb7825b0cca0c2906ad665712dd9632ca60e69ab5b3972b4dfabb36085a6c9043d4a67fa6cf5909d13f1eeb38a78efac965dbb3933695e1082bd3d97058fccface5974153335ab5d5bc571b75889de8c0621d44ff3253752853c0372a153ce2654d94cdca54d5378ad19da38a3d606ffd422b4d3288e2b29ed88fa8c81fbf1b5f065d5715edc46322275389bc1157452e924d599d8e0e9f)
(br 197
(pk 8 23 0x1fe119505b76069d706037952b911c47965dfc724d8e8b8b2e9e7f94d5c32713d950cac8bd42656332fac7152becb54208af482d657dd994b2a16b29b7695c903ee87bac64153592e438873cb76537f0684408a22b642ea33b700a99389fde8069f6e13758eec93fa78a5425bab84f0c99931dc7fcffa93af69fe212985ab8978a5557833fca62fc94509e6133236f9471c5448c8ac1a63a745792238e471e8936cf179955552a14a8526f10ef76ca14d37838bab1267eb649e9c537760a4f46f3db88aa658d3ead)
(br 224
(pk 9 29 0x1f6a6f16b28c8717f27b2e24c24f253c0eca8d9e7459c5fd98f26ec5fbd98972adebaa5ce6775f5bef11b5d9d2901b79fb5578488df6f73755447bb3aa887b47fe3ef588d8e9d159eb88d5aa9bac96d234710f3241c55dd944dd05b27fcbb8ae7f0948c6796659c586dd9bce4d974609490e07ad53a3c9f7ba0e32041db1c44f38a3508b7c1c71a5227ed5bb1909062b88f2444ea1ee8c561efb5f03b242b33c56499365dc0c5ad5087d7b5202ad408238bc82d4211023880e03bbabc27a37961b6b344af6e6503088bcfe6f15bec8732b69dac63bb6d423dc5edbee250eec43eb195c518a63216657509359fd4c65ff084de8d8a867762b508a622ae3775707b57845badfa84b55d59aa3b86f47ac29156ddf6cd9fedb05f4da37dba8ebcea637746f71cfd50e4285806cb0cb47b6c5544fb2abdd628a67bf6a78caae17f6fb9d8a98cbae378895fc69e9ab26cce110715c7b4f01dbb7118cb4256f929f)
(pk 7 23 0x4462365ca3b60b15444dbefa68b661b3543db53cb58e705e5f2402d615de43dc4d614db91c9fc9e2b719c38716e4c66a96ac91c7589eae23ac8da026338eaf0083c47059a2eb6e4d9fcdecf6af088b4d521d5dac0eb7092c1481cd57513794b7cf3787856c69948e42e490ab51ad185a87196571359c48c574f37b8c48e26f6316a5e9f))))))
(br 97
(br 125
(pk 7 30 0xae4d99615dbd5cde595298bcbaeb24c2255a8257d35f60225462349414c61b08f2a8249438eaae710924d050d85455238e25a21c18c42dddcb9411416fdb389962bcc80eb4ef988086dbf2eab40df7b7)
(br 188
(pk 8 30 0x2104013237f38af4d1c835bf1dc167f15add9437b2ee95d6fb208b77a8483089997162a12ee53c7f4d96f9203538780699f6e65bb8cc86df9364f653720c522c9c759886f15ec7f2d9417d5caaa5292cc3bec7ac4167b64ee809ac9338cdf413d86cca16c915e41313f2253bf31fcbd6689ed92ef96535b249a82904f21137e860264c1ff96920df8ab84d153758d1cbe263d673598ee25755914562bc9253f9608e4b7e17b101b73ab4f2e0ffcb07fa6e368e0a80a6c02ca0c388fd145668ef654a6d133d64b58abc0ddca79ac13dc99ec16d1de59fa55922553894644c628d2a673d81808b43d9691cd61f1928dc457a09b39711a9c48a7678efbad609113d67e0663412272a71323651848ee596e81b240415354f6723dbfeec6206a7ad)
(br 98
(pk 7 25 0x9b194f98f29e844339710e9c44cd6e7059ffb90d9a792cb22647cb1aa9212774b232f28ad3c757cbdf87f4f2973d4631e66261ae883c2213533d12d6abcc795b58e34ecb9d519d1e3102a821a7ad7b8c56d57a42738118e4365ce267c4cb9c9d59ca5759a7fdd8d957278ef0ae267ac701756dc8982d0524a82672fcb511c7e4316b78a7095e534f6dc64e267ad)
(br 197
(br 124
(pk 4 8 0x16e5777d143b88b282c3655)
(br 145
(pk 7 19 0xe89c5423d63429d4ad94d671354af130b594d661d3ee7d91560d0547711d0adfa689294194e577f1c8ebcaa82d94f90ada0692e36854345b48e08830f53e7716a84d6097a90d336d81a6eeba73aa274a3d02433884712fce642b08a9d34ff97)
(pk 9 30 0x6689b8cc9a54823b804a0f73ac862f2b865c41b592dea5df00fdc0227e0286c8649550557a7f1dcf214a413f3597d76eb9fb6a505e52089edaa8554b524dd5f6a50c85a2a7c3f10e9e04c63cb2a6b9c16ef89f036e1fb28091c6b41682ea9a238d941430ca55a95f664ca4a9a8a434fa9e266b18e26a1df8cb6e150fc655ca7cb83665023b864a0890690c1f3f82cfc3f574abedc51a638672a825554a0a1b757d90c4aa505833ca550c8f6d92a8cd3d058e12d2bec16ea63dd13c869b328cab886a7011fefc9a2912405ba5a8524982cae4352bec4fdfa829fdb1d1d974a9e5e2c7a269a7e25d4a8a55adc4a0b2b997dd11059119a74f21dc8bd156ddb25707c4fcb9bc53bfa19aaa08539dde90c1f021fe9e84165bca832e2664d8873fe50af36a6d7a2cf1f9b92b925130cdd73219d93786376a7145121990c52372221ddaa2bd3887a10c93e54091105a2ba91efbb4cb2d9354f265a5b707b6eddde2c54234a6f699aaa15396e663f554f80a91e63d0c22a0bd7539926c33421fd0f2e5395e168c8bd9e4d8af63834fedaecee83)))
(pk 9 29 0x554f13c4a350422edf5044adb5519d52548f3d4dedf9b5bb9d7dbe0d3dd4ba48b1cd537b64565ab59ae82dd99c08aedf8053db6174eca66c652a8aa650693d4f45f22714096b4f0227b389119dd9bf5b854f2d132ad363aeff6cbb09ea225cbac7b3c5e6f2185a821cf1418c9bc916b3dd5d3e118100ede48d64f65169ea2a7cafa6a825a91a6e424f2db2be99bb03ef8caea6ab25c665469f2344902db2bb4de5fd9bb93c773691b29d7017103c24d395db5b731b2ea177c4fca7137b4eb4755048c18ae16221691857d09567f3d3db6c9b2488d3d94476e15e0c196f49bdbe2d27b5b299324864faddad9b0bdb6194f0b064e286d65a8ac1e63059fdbf7431e5d0b0cb8d64b76113d4f91a22bcb8ab46c030b53eae6a9eab5a6ef975f613f944714fe652d11eecf77423d96dd480fb70218fa70f239b31313e46c653e5c2d7110d948bde2fb0db24b202a093e633d15dd758893c021e836ba703d366bdd94edc89fa090c21832c8b59ed9368b25204ee57336372454342aa8b29b69bbec929f7e01d76e03c8e9f6ca080d3c444892149eb7e120f372636d9fd1321ab5bfb9)))))
(br 92
(br 126
(pk 8 26 0x1f3b6dc3245a310d8b387342319519e470f154cc8a2499fb00adf1dacf147172a54af8cfa22751fda845a178dd0e0f22db8d7d1299fd9ef7adc7f4e157de8d35aace8975f73447b62cebc5fd48182d5c0799f760e6d8aa7ea90301058889d8a237d9b98894bf54a9c225593b34653c23070dc0f14594f01cbbbb92fc8bf60627b118e5376066431d6d9b2b4c9445071b5623332cf0367228cec6dcf163a2becc4ab376ce9a0427c51259cfc2b22d199cf4dd99a707c4c0aea574d616da9dace2181005ae2df6da95c9b3799f0c61cb4028d036d9529e037d82d7e071b533eb3ae4781a84660f7d9ecae2d44f7639c2c1ec4a70300eb3341)
(br 84
(pk 6 19 0x294160588eb278ca827907b6c278fd183282435f8467edb07ba9dc5fd098c67738ee432fcf2d623b8d3729f705b1cabef067628daedcf69d)
(pk 9 31 0x899ce017ae8b3c3325b733a7459323f06e655c09750705a8466fb67c51162652d041657378cd48bc654f43b77adb60f74f254eb1d141679338957b1653ddcb91d6072eb4c5ecf4a8938b01d5e3dbc88a433ae0b0a4b211576784a464c4f330ae0ec4d61166cd5e598998cfc7b6bd98370236f96551787b9b8bdd588c416674e849ed155cebb300d49e6dc3f02d5cc590ba9b44f904eb3a27a4b22a72c24f2dbca6ccb739d3d8816ae9d642cadbda821c50259345f6ad2a845e59d55db74a45753a3afde188bd536f414601db2294a2f6a8a52eecf227e5312ae382c073f1555c529282c9efb808fc072ee194995caa2231e046e8aed6995492571297cbbf59cea95b998afef15d0e638282a54824c4229e08c4ceb1492330e58173a825719846dcf23f229b803d4bca5ca019d282de2beec431fb38b4641806048e4a8ae72f581a823d3aa6894054f229c6ae89965b36ec92672aa834a6b62396314f2ba30fc8fde2b8c80a185e110d1ca7ce04116d6a5132e8c5ee2ad16325f81b8c5f19e39c7146292237931d1554daa3403efb73775a39d8808fdb3dba7)))
(br 87
(br 126
(pk 9 30 0x15e59461fd481a852a3762303f7716db6ad2a6ca267ae136ef2443b3664b6ce2c7946a8a6899560f8b4d67a6c4f54ce87538a68fc058d52a093d3a57298cf2afc710fc9ec938a32a674bfee48a6ecb8a97ba71f60289e5626f057b2c33366f648e3a7fb1b3bb37b25e5d28af4e90c5365c365d619f989b51f9c4dd94899b3155274534e72bea754555154e7626e32c59f916e8cea33646eea8707eb282fb31e536f3fbaa673acd73bed4ada8af3cac8c4cab1f8b205eb9e9fcba3d677729a0eafae52ea91e8a2ef38f435227e231edec7761ee2ba989d76d5b631fb4d7b9d4f49f1593cc5e3c60e1d54f281cf41aed6fc533771894c4eafe11f468245c55359e756f037ae5df788af71edda053a15f4dbbcaff53abc9d1e300cd0bfea8ae8a6bd722f9de278d04ba78c4c1eaa2efbc3612a2b1b7)
(br 146
(pk 9 33 0x3bd2682711dd05dd8360cba57278944fdf9aea4f2a7319c49e89936596b2a46cea569ac937691195420c0ed4dbfb953050d7f73c8cf765527a48366ed24ddfab7ec9354776d95c4b0140248d2994ddebfb5f95224d0404aa27ed4fc80a6b036e377d59dbbc0abcdd992a4e27952eb24dc65732f5245b300867f749152ab6edf8a228ebdd14f282ba6ec02decfce698ce92a084a6addb6576cc64362534c533f956d9892279975c3f8286c49db35aa9db6ff76fc0c5f04bd49b2a2d7a26493ded53a03b79bb47855129d7936b4a7692249bee06b79a26fdc957ee3f5cf71e404aef2c23eed0501d9407899c49ebf377c7143faec89eb2883c5103fbbece702db0f4bbbb4d2ba27945defc064a11e5671a7add18a4f0cdbb10f71974103a482a3b88e12b9d3d9233abb6673c14cabf3cfea139dc4c629db87e078a73efcea0c63db37)
(br 154
(pk 8 28 0x2a62613589d2b4d1a82591d144ccda0a0d2aa119a782c8f735205e8aceaaefb37e4056d45dc26dddaaa017bb1511b147a37e8eddf762afbd645626f17e95dd85fa26ed7da999c5dd2826dc0dcf37ede03621df766ef5992416fc640ddd9fcce626f7388ecb851029aeafbb7efb2a9ee5fa796e8d490540508259193d9b5169519b4cab6e3ad2a0a5d4d35f3dc568a52a32496fbf7d989bdbb430c466dd16ea6fad1ce03a94fdb03e29a2a78075863ac2519f83f4624d056fef)
(br 125
(pk 3 4 0xd7ce6f193f)
(br 178
(pk 8 28 0x36aca7b2781c85a09937a6ba9b94e90c246d0d1de5f811b654fe4e81c6e4091a5be4f3da307e5f61ba975348f234b23dd88cd5a466e250d3a0b3ca257d1513339fa6ab88ced1b813b87e9a36fb0e8993327b5ead15a6a7404770a66776505bc6f577dba81c6e2506190c9bed9b5231b9fdb6354ee57a517e3546e5f82be34d2eeb3f8afa34a8ee043f621b1295db32a76daf7556bec0de48b09f16cb98cfccafe1e4fd189ec47700944c4ab44c8f7dba9b894366eccbeeaa0f)
(pk 9 32 0x327b8fc0b769af5d6e416a597899bb3aeda813d78992e8076603ac8a5c1ec944c5969cd0fd0d973cbb700a96a44a1a7b5788bb9b4096f90c1eea57d54405039f8262cbbc49f2c1e34cfcef32aafdcdaa3c33f63b40e04bac9414da8cd93ce6e1ba091374514e7074d28a79bb18f6ab85da099d1bac0c5da2628893135058ab4376ffec777537ed63dcb2d9bd71fc4ccb0782a044f2b9ec4533809cbd93f4e84e52266ff9c1863a68a02dfa2612c30087ec758c5bc3f7b75dd8ea4f6ed155a43097670540aefc0d283fd9452445f07924af9e4f74d3da953a59756b1b059a0c59e513a92948a6771a798bcb0262c4c43df86c0c1de9e89b8fd713c1313a90af57506dce8bed14dd98b5e6f35f44c80a241edaa75d4e72dea514c5bb02035b95ce3595641bb16d682aa8c3fdb))))))
(br 126
(pk 9 27 0x1843838ee0f1ef6f33ce8df2a21c4203d498fca657ae561bdc4c60f61b28425a18838da0edee2955090ea92fc2119a9ce42d6afa8e79a9d01cf7ce92649ea4dbf8e3f6190cd48dc56d796a4d994b41e46f5c1625dd51f8e55d94e59fb5862b6bcfe439d442f13a99f8d52252a55cba3f1b936f718cae2202dd92d44717c7e722b535498d15e4dbece25719cb9eb8c43bdee619b80f523880b5ee34a9062995fd5029d66a74d7997729e3dc109bcf72b955523733f3bd14e0b33bedec0e6594e9533b78cd041dea600b1e76fc673700bd24421f9debaa986c60f2314c53712ae500d66bd72e32a9b2cca9b32e224e81a7849eaf732843f63dcffa2158bfa9cf0d599d9494d0a2d2495c72388ae9fa86771159b9d553cd154447146f118ae86e7e19ccd49ee01a08c5d535f6111f8e2052a31a097e0fbb1c59e7bd5c5a2bdce62315f9948def50b6a5fec852e6e4f9b21ea9318e34e6f2f)
(br 118
(pk 4 9 0x7d694046e314f5040f2d192fcf7)
(br 114
(pk 6 20 0x6af6f4e8775f848bf32e2059b8e2ae332486554f765c9b3f80925a679719b8c6aa4da54477aecaa93dcbf0700d1bc416514f1b5059dc8cf733b2e55a71ab5d05767465f96acb41)
(pk 9 34 0x9e0bb8a7474a2f0682f53dc63341183ebdc9d72e65a08ea0dbf3df4cbaad06fec4f29c27faaecce59573d15698dd8bca34bbf745340bad3dd417d975e403eada07d4941fb86ee1774f98d280d5f2a5b7a80e0a074d504ce80a25dce231b2e8cdf75508c18111926a1319b52ac93ca825ab2e0237eae9e7ba0a6e1bf1969becef6ec6f4a4f549b45ecbb9cf75043655d9875466e52a5aa416ec5e020f378dd888e124365c4fa74909d79a76eccea93ddce9a5d01aa96a23936322971981d94923a99c193cba2f24b9d527ba7df70d9dc15c27ab66a73ae2b9985519a7cdcba0f7dd5202091914b8dc8d94667713c6f3a6d06e2528958f15e0f9bc9b6796a2d3d090e2a119f54f0a4de0d679e8cc1f508af63cc9274e095156a6b8c06c416179886c72388593ca6871541c4ffd8aac6828534f491543bb7e9f5d596bf72b654a70e2a7ea7b3b98d756ad71b24da27f7efb4aa02ecc04a7834e1d2b970ae0c0e6e1976a7738b213683e634aa849b03b248609f4ae724c482cc6a14a936ca072faead05248115682bf282cbef))))))))
(br 172
(br 102
(br 146
(br 155
(br 166
(pk 7 23 0x214b27bbed929b947e904514f145c263908a6fae6e5351208dd6464ecc7fd0fe9fb7ccad113e2c2cabf515daa428ecae1e991f922f1aeaf58ae9d45076e4f589e0c7ffd1fe8acb772531de5177fab3e59b5507aaefddddc26de95)
(pk 9 23 0x18e0962f2515fa2a58082d527cb4df7509540b75326994d3cea90a6bfca12ba3cff2d229da54d3e6c198e7e197fa55b5ac24247b5e5517a35b6379688d17bf40c5a3baeea971b7c778c8b5e2da5991bce8a44c7ff178446f2b8be7b55251458ea628a6b1fb468ffec7a2af1be14fe238dea26bd4d2afd3fdaf3b0ecbd35ebbb4db022ef79e71f38e63aad4bd1fc70994d4b85738dc64477b6cb7529cdb6bbdf628ab69dbabcfff23fbd98ee7497a4f754abdcff296fe31dc4472d5fad6f4fda12945759a7993c60b3ee5c799fe5a64978a6841414cda014f4ec644e716a193f99bc736a76f5ffc46c51fcbdfa7ed484fa55495d4bea2bbd76493d42eb847ad457a15d4fe4f36dcbe132949ee13396c38fe7a5a639ebd72b8b45efd530ff523f978ed923fa9f3f90ebf017fca6510eca29e639576a1d9feaa8f0abff29b2c7a2d196f1bc9e5975c6d653acc966359091ed7a85acb565211f6dccbd1475217fc9173ac8dd595c4f3fd5464152bfc82d1a648bcde57450967a9314bc74579105f91b5ec77809fe82b8877b44aa3a2bada6019d0ef7262d684f9420ab8f6a1c902a727ce957f94571ffccbf2880844729d0603c77514c653cf78b))
(br 158
(pk 8 24 0x66d35cafd64a140c5ed69e03594996eaf6afd718bc772470d5bd53ff28b3cf629fe91ef5dd76a7f969ffc68a0a5ebb5ba97b253ccb4216b7fc85a1875a8b5ebafbee6f50847cfdb26a3da981a69ff0a27be5abc294d0d11d14de956ed5c4f4d99e7696ecf0629b3ba9bdf63d5ab727689e5316e5ca450aa8f62d67b7267369249b32857760bdcef145298f747bb52a9eddb0999e27fca541eea7173aa51592535099e1a6fc7197295701b1e7ca4a84ca9b13cf73d5a85a5e9ddba583d4fbab1fb76d350b58b5cabd925726ca62d3b05a8f0b4186d4f3765ea1214b49b12bd1ee225336c4fc7fb3e49edb0a8f574dc06b3fe47781aa65d09ff254accdca15e9f2761d9bb252a0f6c8a58353c769b37a3)
(br 156
(br 118
(pk 4 9 0x357c6063bdf72ccd57ae63701f5f)
(pk 9 26 0xe8b1e7bb5ed32eb8cb35499dce092f68d2d7e5fa2fcb333fe45ee6a211ad54985f6994cae0d389ffb7cf682966a52f1a02aed513d9e8abd5a96559a27596dde04f93bcc718f29524bfff38bf4f717b9d15547faab21cf3fdc27af126682c18abd55a234544f93897ea92b8b5af7e9f2a6f2d353f9445e8a499de03d54082ff90169a29367caff593594b8d4a8a52817ddcc46aaace511a1da89b8a5fd3ef75623f59d72eacef54bb93a3b224cbc550f1979fd48a0bebf155f4bfe294ffbc394535d4047a1e1557f94a53267ea95260694a9aeaa94523d55b55939be4e2529924a694559579d9fe0540ad45975c55370bfa62cca8ca0ad2fee0c710fef4c886473cf63f9d954c71ea17e6eacf91a2aa71033bc59994fcbdc37d1d8510df93f95cc7717454cf3a2ace03d7e59f30f6f41a4d81efe15eae309b99d90a2aa4974ce71322e9fdd17c3b5ee8ad289252f32d399f38e28b88b492eb8da9664982b52e6d5442ffcb723d012aa6f1934056a5d0825726d545f95e8a6eaa3bd92950688e0d4bf78aa454aeb9c0df1c71edb90197c326f771a29cfda459d155663dd78c7ff16922534552d52e73dcf216b8967d13a3d4ff639eeeb9ce7bcd1ecdf1fbb))
(br 165
(pk 9 25 0x1ef389e5f8bfd92ea541a27968cb05c28a52954f75c55a93ecdb17fe3d54b5626ea4768b2fc8b63405eb9b6eb8dde953af2179ddc91f8e7b6b73389b7cec4ba57fce38b3a30a7f858762386bd754a75bce64db290bf73ca5e6f3c79d3a6ae6a63c16f13c975ebb2bec04aa47b1fb40d3fc85659bc8f7aed7bd4e9354f463997fe832623834635eb6f844eb8b5af37b991a54e717ff9e6df17a94926797aefb23c04baa604b322a774a6bd7e1234adeff0371e34fd739d3c913d7a97f8abc7ed46f4eaa9afa584eb7bcb1dfea963db3f0e54979dce78de3f51e4549ecf6d82af2ffa2030bd5447a8559d16f124bd17fed79ab1d9b2cfea753595cb538ffbc86bdcf2aac8d17fb6eaddef56aa3cf399e7458e75d7e3b4a8344fea0ce8ce9ceba3713cf5d1202ed919746e224a1963beaa59364eb7b5e635b22d67876f4ea1bd544a910b455d7f38b5db0edb64691818b7ffa26bcdbff023b7a26e5d4ab38bf3fcffc7ba9b55c92fb1d17afb5a85b0a46338b5168bdbbedf711eb29d62be517ede429c4ae2d7391ef131cc75584175e61feaabf152aae36d828aa67f562a9b93a72cc77aeae73fde50a370d0aebf06a6d2bbb)
(pk 8 31 0x1b552c76ae9c3b2115cdcdcb246f6ecb31dfc87afe3b30ecabdec27472c9405345fc0c9b1f9db3877161dc8252b963e5eccb3d298eff47e8ee7fd0a7794422eadb420945429571d86d484a6e1352aca946ee31d5966149de8414e1cdcbe404c267a8b2abc5f642aa5defb070e1210d42bb9294edfb94ddc7e556899579955d9b0fcdb2090a191f9167161fe79f3c637335295fc485b46fad3c592a89f94f5c26bab15d16f93f32954cd8de743bdc9b21328524daeac258e5b266d3876426e64107e7b655e904cda79b95d5eee1ded132b69aa15034764849b649955d3a75c6e114599e7e6d5d33cde6ec3476c926cba1e95)))))
(br 158
(pk 9 30 0x713d4d45e6f7ddbb0370c0e0605e5cd6226bcf00e480db4ae6b1e871e8fc9c49b78bee0f42bf5976d6fdabda60cf26b191029e12c710b0075847242c9550a9e536b1353a2a69eff0799100e55e6f02ff5f7097947cf445e0602c92c22c9b726be47a0a8ee239ed0a0f378ec0b2936062d65ccecf1f9b7762ccff0f6b34f378bdbb03b88d7f2043f0b089de16ae387b52dc7f2a0103db36a6d6dd957a105971dedb0378b7e4d87794ca7e79339f2168cc93affdc226ac7b9f9d7c09f7c7378da46aadd80d7165c17aca1017dc57db369b616096771eb8b7e0967eca0689e0d6e42964994d08bcae3f3cb29bc17afe42f6793ccfc737f8994652ee2cd264917df60b02f9c66f3cff12b9c9b060f4f21c4f2d0f53c876b429bc9b6d13c5f6e23c911e1f4401b736a8466fb9366f29b2e3f0582bca7d126d9246b73e592ae09b46f69aa2b2e853720a8ccfd3c22c33be962339dac7aa264a326fa2b761934b5bf12bed14045aa29544401d6fb67a2b6c1dbb37)
(br 166
(br 114
(pk 7 26 0xe7745ad347a42f4473ff3da91e4cec32a81dee0949f279d669a99adbc852eeecb2634b7d9e744aa679a7ff88e7ff15dfa58f2b22f83535733ddce6f1d9e4a4fe674d23ffcaacf789b931aefc58d5376aa6e27be4cef161b1e6f0b39c16793a2db3777cff59177322a7669a2cf23bf1510c9f29a6e4f2534b458ddcddf3fdbf7e99b737961893591db7604f939d1a023b2a965df11)
(br 106
(pk 8 22 0x1e3b0eff13c8dce421dc823dcabcf13d06f30ecdd2a1dbc4f1dd8ca29be3fb387664bed14dfdde6526b6e592a948225bf9e99d0a6e59e0f4aa4135e49ed14766ff90ee0ee94bbfe273efcf5bb8c9ccb3acb34a8b392470f166c81f8c85379cfcc8b3b995ec9b068dc8fe6f8969506fbfe48da8dfd7835947189778c5a53b3e4fe3b67b38d78deeba427c82bbb8df1d9bb8a1a3eb498a559e617fcb2ae3916ca65e6320ffc3fd3c7632905cd676ce7861dc7b956e420f336b924d99d8632904d526e798f17f437c3fa7eb0b0b222b36efa2e9590eb7e8b3cd6e0f0311)
(br 111
(pk 5 15 0x1164f1ab8643b3ce34ae7fe66973775f03528ef2a72ef9)
(br 202
(pk 7 22 0x7ffb7447fcbe5f9d17cd947f6f33873bb26dd1ff3a3861e641b72967df33389fa64deb123346e3bce6c36a89e68b0d925b7ed34eb7712637c14efc6e1be8b1bbbe80a5957e666c59b7d2e1d5e44a6e50a0f1be4fe6b726dd7cfb9ae74537b6c5f0701c4b01fccf21cd266fbafb5a2c6ef95936e94e8b5b3b771dea20a2a90acb6c598a3bd976ee0711)
(br 58
(pk 6 22 0x52efa38d571b9fccdb22a322ae34bbc5d37c84cbbfc1a1516fce1c28b1be232c0c3c5dfdf3ec445def16b37c59ba267ccf6f91de03235bf344cbed520bbe6a89ee6b277f583db4336fedc5f)
(br 188
(pk 2 1 0x1f655)
(br 224
(pk 4 12 0x668990aa9d72481d925a4104a41e7cd28dd97)
(br 118
(pk 5 20 0x52922b9eb1dc9b2b9ed2ab23fd666b6ada0d6db7724c950703078f9db06e5c33b7)
(br 143
(pk 6 21 0x3a97719107835fbcdd7c5f6d9e9b64f05df5f34aff9cdaa1283a6a3e75a89adb6258b320b0c0d328afb)
(pk 9 25 0x59014acddcf31ddb96454afac2ef1de1072e1df24b6d9ec1e3390839707b28d1b73dd2901ba259f1059aefd60d6ef6577cd178b6de42105dce5db57fb283f99640fc92cd66ab295c151978b22a0f78d39f7d1860fe8c829c39910ec4f7b515018ddaca4b6199dcef165ccdd770dabdac99c4b4a859e8b5a55925b2ff221cef91afb6d0ce7bcf5b6c4f1675b4dd71455a26bc92c32eda8ad7736ad66712cdab54dbcb8066edb36da659a5be56f4a459f1c85954a6f19796d7fe6b1bb6f99fed11cf5b5403f6ffc6e8e1ce884a4dbc92c483b75dc593fc6e7f4de6644357a2cad607dd9ce9480359ff81cd13cbf4cecb8ddf6259b603dab5955e9d03837d79641acadb7fbbea5e68a0f5507965f98df462af04a48e1d4a4ceb33ff6fa8592aed52086eeb83cf2cbb6ccb89359a58591bb7e676d65d4b12ce6ffa5154d1ea32159be52a7bfb71a2ccaef9241db1b5c84f60f7c9feb2aa7fcd4177c84bbc25a54f6573683df2ab35f5fefa01cd7303ba99caedb511b7c46d32fccda838b35dc259f2572ab9e53547b2082efcf59d139eb3729455db35520b581b9b2e770edd132751e5cffca34a4fb0c75973dbff26b45d4a2551b8c85ac77054ae51e7b571bdcadf))))))))))
(br 118
(pk 8 22 0xe69a6a8dc29cd2a9d53c739af72b8dc1c55968db53d79d4b36e4d01cdd351db5e0b5beb36cb2660339c6edb7bd10676e065936a9414edff9cd97598dcde5f85257d5e951d8b5166daef7d9ecb2d65e65c5e7b9f8cba546e03cc760b1f954ff4f3a839cedd0e5281c9eb7c91b64990e659973552a37c5efb060f6d7981c5dce7593d93607db96e04e6da01d28fcf7015bbf46f8cd6b866181916ea4d964769ed6e8894ea6661db94d2a36ba26e6b3f0399)
(pk 9 39 0x116643b02fe557ab7d9bdaf190697579e7bbee511e7a21fcd35b388d6130fe87063ffe89e6794199fe48873fe4b1c8fb8ce5e6374a8e621c0e553077d5f6e2dc32c64daa1642048f46eb3d80239fc8ec7e5ab1d1ae895f58cd0e37c3f1937458645f06951c7eef4548fc8f7899c63bd1becf23c4a676bda6a2bab71966010bd606fb867a3da5bf50c8bf00ffbef8cdca2df70595c6faeacdac91bb98a43b279fc3c0e2cf1d8b2f4b3b72a5d966d7d8af023c6dc1e65b3de437ce57565bf31c4bc1aa85f20f737c00a658bc57be40bec664786ba257d67b4abefbb0c8bdf73f9470c3395493b564b1ee377da67bbc49ea93c81a55159e36a5f768a6ea43b4c772fcaa8b482cf655e37cde371bba8bc798a29e6ef11bf0ece7c3b4ea406f53214cde67515bee70df54f7f58a3c66528b8a0361361810709e8b6efff2e10ea23ddfd9719954f227f440b37db)))))
(br 97
(br 114
(br 166
(pk 8 27 0x6b01675d5dc26d6336fd130d7d2ae136fdeb65358b2a50a64dadbe6b1edd733633368ee4db78e6fb9ca65196b39c7950575675ccab924eb82c149973a79b9137b79153cb3b89b8b3581369548b067f15c9b13ccb0b3a26463eb2b9eb78ebf3864f7e1bdd78b1367f6ffb91bd2211a0d4923bc0cc989ed6eba1f771e9fcb275c26dd74f0cd910d7c8d3c9f549133fc38ce1259cb2932ec497b95f21caa89f7c6b549969e22057adf4f2a865a1f5c5a581c3875db508259653cd2f988b3ae65b6fb590ce5b1cb34d9fdd1454ddd80d32fc8e4dc82aef9ecfe9545b7e060b1dcdb4b65c157844d714ce26f9b3be02d14bb03ebe6713cd677a27df08d2c5135f3aad3cbb6d26e79e5772a8decb451c8aef0a6fcf4d069ee7729b035f2fe19e6cbfbc068a6bf79ef0530a80a6732513b)
(br 145
(pk 7 22 0x69cd99f947b0b615948ae1a54e384bb1eeb84ba4242b3994f821a7d1667984f997a28573219f2e2659e3bb1c66c913ecf16eb1dafc4f9c85b342f2ee5c7a73cbbf8d312c667a433c91e198af8539c59a7ad3e5577ccb2e711c99d341a8ecf773713)
(br 96
(pk 8 21 0x43b2f385a16a788d3b1c62c29218e59e6763f5405d3b99e99643cb82f98f4fd55be14f529e4714eaeca43978e29b3c4de0b3f94a835bcb42d492c76236a40d168ecbf0b42cd7c7a2353eeb9f2378bf778b1b4162d1d9542d2ac5a6ddfa0bd71dbe48be62fbbeeabc4898a47721b2e3cd3955b6226d516ce644d816ce432ccebb2e11014a96fa265563f3626ce2cf168345e3b84457b9b4d1c9e4c04fecbfbc3facdd11d97e06f37bf)
(pk 9 32 0x31cb7cf63b4582809ecb7c9333627d6a44d5c9b1dcd68997fcc663bcc83c954cb9cb7c93468ee2d73a7389ee377d621d5cb51dc66fb89f3b772433d8e4e266c9ba085b2a673e43289eb1c936688cc150cbd84f99fb9c52a9e6b1963e5ce824d8eede6715e64720d278bfa777d2a11c9e5a8a6dbae6de8a6857399933695015de7b05534bc22bcd38af4135814d339e4c4fb5d7726dfc71b9abb84b244bb6da34eb82a9aa74a94ff7cb80d432024fda94e01c7936dba5a34496db1e5da265777dd711a77a6888469e52a5a27f599b01e6c2ddf864c7aa9ee2f16a29fc9b38a5535cdb2fef7a24cae6f166f9a09f2f67c9d9f3756e33ae0b0fe7725bf2fbb5955c431aa9428ed1a2f4f6fcf9064de53e31ef2492f892e3739b53da60afc7aa9b56a94b023c8589e771e7be379686f17a35d714b6fddc32c9b5f93c5e3bf2c85744b5354663baa4eb9bd0e52d9c01f971bd8aa75d1377c76866b02c8774682e26427a1c665513dfcd30bdb0ef11a9e239367c9694b010b0b5d700efc7a873e4ef9b09f7dcde6405a6db77d1476ee5bf17b2798688f50a2f16a290e5d73aab4c053e7b9c535b7efca8b))))
(br 96
(br 146
(br 156
(pk 7 24 0xddb7754e3c5dc553bc9e3252513e1f1cc7bc990e0ba59974dd455593afbe4778ecba9203f2bc94b652cb4ce35cd8ed7b770a9b5639e476557964c9868e5f6519375c456bc5aea2fb77552d416898eccc111e57e0244fe5ccb23b498f267baaabaa3262fb6a7502899360b00bae015a85ff2cb257c93a536a2eea524d9c03ef)
(pk 9 27 0x3d5481aa088a2c2d59509b42575554f11c26c4406eecde27bdddc7654a96a55d36d9c5a05ebcc89e06be69655e6c1b115369fc9e491d832aac26904daad45efba8446a1a2864daf36a5a871555c1ee6cea8ad78be49965a64a2eca54d2cf5017dd53b60c9fc99e86e6c0b4f3f85a877720a4bdf0e75d783c326597360f468a21dd1236cb1c9b1690c1e745f1a0d7c39ebc534969610cca8271128b4760f7c39fcddd3c8993cce3b01467c979f24dafd15e4f282543b9b2b8bb52fb8f626c70ae655a9bfe477913fba55166a991242ca9a70f5429e22eb9b910e2fd3c43bd4d50aea8edbb3389ef26378bc76b36780b4f238b373a822f2d26c30ede44df71bd245a59469cf0a21150c8fdaf9e47a46a16966582d7d9d2a339d9957e2ab89363794a5faf0bcce4daa59724b136ddccc2aafc8f4a8b77664ca432423912ec7bc4ba7acf42b649b078b32f229699dfc24834eb844c8bf438b4291669e0f6cc5f30945a33ef))
(br 180
(pk 5 16 0x55462d3ca2643339c42db75049e0b155fdcc6f97e2f)
(br 178
(pk 6 21 0x1542a96a1535d55f836dc8a9e9513cfeb31e494bbdf64a8342c7a1e059552a25b9ba73a2e6d5c8a578b02cf53521c6632a0a55b68b26d0def)
(br 118
(pk 8 28 0x23a565c8d11b686fb5543cc957baaebefb816b52a8bbe9744c87128ee67975dc8bd3472953f9360f1d93c4343bafbee5a813ef6e256dcd5e7716ee8e05f54df12a4c49ba3ad47b75624cc96fcc1be932b9572e8b087ea21c2d14de2312cf51642935e8b5fcea88d6bf981a51abd193cd5e152484b2bbab90cda5f9669545c4e9c36f33c69c6a82898bce4d6e64c3a3db876fe951260b19738f6dd3e9c9b2190ebab3725f2941fdd721def0209c6eee4d808cf31694e936bca737fece66600a7a829a7af102d741afa4ea457ebefb954325dc5f3de6639d48087ed89eb75079b)
(pk 9 30 0x2162f8b6535209cb3d21d193c47bf2fc77877f911c460b4da82045efb894666df4542012d65cb53c964482dba54cda262ecc88e3bc19e6b33be2d6bc778bcde5d63c2c7f7dcdf2dcfe9505896278ddb5e3b7fe711cce32f12ea265b89fbb90cc69d59c43d49bbc4c8daf37f44b712ba3147ac7974ce89a29beaa05ab7f5e32226659cda61312c59d70b437f5eeab55eebe6bf1c7f27db8b34696fbb2a48e7544b228df169d8b33211c5dfce2c08f26ec86795770963c97e948735f97357e99b5f63b355e4a27990bfb6e89af05b3b9b152f38e57cc7dfa26b5a70f922aabf977a15341adfbedb533b7719fa289aa42f0b155bb91c47df1e56e5f19d6e89997361f28dfd3c0b2ed9edaaa4f4aae6d0a5d78a6ba2dded9d7a7097578cd5c1937c476c8bdd1c872ab98b4b5128cd8ecb9e4afef)))))
(br 82
(pk 6 34 0x1212ebc5f76ee2384b50b248604a705beee8f3197bc66d326cc7fb8082c9b3dcce436bceb9bddc8ec67e6c5a7dc77ccdadfa4b241e7f00a302cbdef528dfca2577cf2cb9c4ae11)
(br 120
(pk 7 30 0xdddced7b9d394fd79d2ce7209cb055df476ebe7ba266717d909b48c8675d4a7fb7dd96fe596663fbc9e8b7db2594358eda3a9d1b1ef1414baea98d197098b4678e53d56655a90c63eecfe3b1569e6be6635aff91953d9c6735a7b931ee55f2c33a31eeec724383c5e2d0c91ba390ec7b8ce79554a7f2dcd936b7ddc5d27b248e042f0b)
(br 156
(pk 8 27 0x14f9cef90894b949f2c9ce05e9d72ecb2f938a2616805ec47a77443b739e53e7cf371552757cb3382252d55cff729cdf1efef469f71f74fb27290cce325227fab8cb275c5f17e04931bef7a95538e27c8d24f4c8ae6fbe055a96daaa5af45554fe5755df08928cb730b06ee1a3b3691bacd51368645552ec7f5d1968aaf86fb384409a20145ef8fe1d93c1a63b2c498a05d11282d9233dccdf1119a7049ee4ab128be71a3274a77fcb3be2246ac8018a9363fbc7b29c44ce0bf900f3653e9aa5194e7f00cd1fc034ecf00a7cae951d936c7aeb4c55f9025fdcf5d1323fa3127cd804ab5201673a3d463a7c5f4ab990c6f9c50a4d91a96261697bbe7c975e24d95cf738d77cb7c933d5046f8552da71ebf9c4e89785fcd8aa8d138bbb)
(br 192
(pk 5 13 0xc7452e956e6c5e736ca9eef82d35d52d597376cb41)
(br 118
(pk 5 17 0x45d7a43b1e5d2ac3bea64c4de5be47268d504efaa8046fa265dfb4621cbc49e5c02b549)
(br 198
(pk 5 20 0x2ad399c1646f9657549b21b9b6ed41d67932d4ca64ce63aaca085b771be23b981)
(br 194
(pk 7 19 0xc90b136784b4d157a23b4500a1c5ec9058df079f2dde38131d0a1df73144bbb4150a790691aa9efe6d521e54b45234d2cd3e8b898dbe43a7c724da6baae6d16e2673285a8236bec9319714fe2f37c6ecaa8a0b4fe9eb39befb2ea7)
(pk 9 30 0x43a9ca51ea1c3b322f9979b37643e39bb37c46a782a97a824f638cbde604591c7236a4a78991494ce21c2af1c0b9b2ef178be8aa773fb9cd8588b974d9708a8f58aa558fb9903c5f485af69b24d7a311b147dd2db5791564685f1557281955ca4543b4b9a2da9e40cd3f2a2623fdb9b17eee17d35179f746b9b64ad45f8ca669679369b6aa53cf961130d12d92ccb17e54d52a59a14c9e4cda3933b9b1d9fc339fbb22954b45290e9e16128894a35bb32eee64ce27858b515dcb25a5f981b4e034c8ecb34d27825a5fddccfbafcd7dc9fcfb2f6973765157723b6be9c5d2d296873ed199de90513d26a78b4f9ac3d7f438d7f28b32671ea6d9e3fbb921d169e058c96846eb2f029d61dc59b46fb9309bd7922a91c4d9ecd53699c6fad41da327b1cce8b4e1364597e9facd642bd504a28716b1e79322f77329788e5ab471b5abcaa2f504bf0cfcb2f30ee53cd6768c55991696a2f4887a9e2f0f1e8f4c923bb2964f64a82952305f3605240219b474fdf))))))))))
(br 92
(br 114
(pk 8 20 0xf74f37b0c0d2a288384447a5ac808cc0caaf5d5a0a7266d19dee2cda82c9e511945f3226bf3216d4ecd67bb1fde233cb899545a0b7bc8713fa314e8b58936b039fe2c5a72c472fc47cc77bb1acc9780d3f6a671da543d49d2c779aa2eccb99546aeec7bc58f22bbdb773366d4a8ed1bde0123d600818ee32e6d6f5b6bbe9ced0aa5dc64dac168a8ca26e2a5353c16076980a26747ee117886faf9b)
(br 82
(pk 6 23 0x1d55212cee57a729cc89ea2a0bde330444fd7a33d5838bb4d8b3e6d3a73ddba2676506489ee55)
(br 158
(pk 5 10 0x373ee0c3379652a90fee5f3dbc408ba222975d583edc59a9c1606c949)
(br 154
(pk 8 30 0x746265de44cdf2b9ee57c5dfd489c14f6d34d7bca5077068a71a6731d3deac2eeda9dc8e95bb453dc6f9ec5bed526b7c7a5ac8a9faddc2afe3207fdc5b838288c1048a5f244e7da27adc5d97b9c913f54d05218581637de5ef02294a5a91c91aebea58bfb739d5cbafb8ab17d35af52d8f67c4cea8f0bcdf1afea468bb86fdb8945f44cba760c7307bbc278df06c791a0ae70b0ab1294d162d6bc470671a47bde9a27f3bcb2e9bc76035739cdf7a24d2252f545d7b88bece8b1d547968c788144cafbb549e48b2fe28c73bea91a111282df72ef7deb06feb079eca58dfdd823b53ae6b8b019dc7dc52a91b5ee34d339d76d44a3aeba8b7a4302cce46b7a549)
(pk 9 34 0x2cb6b4adde498440894bafb8bc23058dff2ca52f2779ac16ca86c34a9b90ffe5bdef66b6a877e49d51132ac8132c146dfb8dccbcc3692993119b44549a192af0b5f2cd2dbaeac5d5defb398ef7daf8b40ee8a556edda2c31d6e867bf299d4144cafba29546326ddb69bbd08bd756045efe6bab6571afb9e4181157e0d21b28441c652a7b82b25eac082792abcbbcddd18ef022f4e9ccf763a26dd8bd15eacf2726cadaaa5d1414cefb805411befb8dcb2e604106133bd274bacf6babb71297707f5ba2dcd19c6a84de489ee2f184c22489ee2f33a1b2bee1278e37d141685d67902bab649dc1d55d9e99cb78a24e75d7cb3adef7dcd616a10881164185e238a771297ce6732ceb038ee0692732c8c7aea975bed5ce6462eacb0c4733176114a9ef08a31dc4a2d358ed922fa266712974162362aa489eeccaf23fa1a95861ffcb2182d148f33975528c1be051476333dbde613656ef218356181c16dcd15082f8324489f968a67fb925f62f0f0415b586597dafb24b14bbbe95f730bbd65dc861b7590dfedc6e8b3597d4a8af797781248ccae5d55)))))
(br 114
(pk 9 31 0x1bf296516fc9ff74aa0295c5daa575d123cda9d9f736ce3cdeefee82a9c0ed48c8d27c57d54517911a17ccbaaeda59b5489ee478325d819d05d81326da1d975f86efefdb358d31e6be31ace3e1d9c6daec91027b9b892792be296a2b23cd49746e674e9ee64c3268b1b9f7a5b7e03a634fee5917cf2da8cea0ed9ee9a7aebbce3aaddaecf23b27955e24fba235fe302353b529f26cd51ddcd9c76a7c3efc2893f5264ca9f1145bf1e5ffee2efa26d5bf199f0e778b1651e3b339a64ff38a26e35f0627cdda96fb924f2e6c3fbd63f9c091a7b91e2ee82f11e9f7db37e049b61bb45f3dd449e507a231ff74ecd1ef130d2edbeaae8181c8d17779652feee6c5f2aba3a66d8bb744c81a6b7e7f76b386be6ec0f18a22303817445d9937ddc5d9745db7eed4ea9cfff77364f2825d7e95f46373765d7dd86488c9f75d89e92e6c5dd6045df44ed6b27c91232495f7544fe8cd01a076f52de24fba2fd7c9b0c9eddc4c4f00bfbdc4d69c4dfae8b9b7690e4f23177479cee89bb2ac089727f1bae0f522d7cef5ddacf1d9eee8fbc2ef1e4f9d7297cdb8dce3afd1184f4cce3709157c9f02f7c5)
(br 146
(br 192
(pk 7 27 0x3c9133d75544c6635f736952d4a243a9ddc89c58bbd9d9e5f8326f2f5e9443fbc54a8bae3ae6e0c326b25497c76165bb7ae5da260f5e1be4542ad491ee73dc76e6cfe43ba2514d17cce37828abacddc5)
(pk 9 31 0x33ba25133a98f50ee33f974e752d569a793eeaadaa959e736fb9d9ef9524930870875be67194944572b3cdde5df699eca9114cddf5b2ce6c873b0273893eb9ee3b468069c6f2990e1554f2a82cf1ac09d8769b461e8c893afee7bb3c9e49a9f99f2193b52d35053ddbbcbacf0ee9c4ff5dcdc4c248f40bec75e269d2e9959c49e88039467d433a4acd2a24e2cd79e6423f3675e6249d9ff763b4c974ce7f2790e46d4952e739a54a932638c4c6716be75cc88717665961de46904daf8750b772d5169507eec439524afe6788ba9dd96addef5df6020f4d3fbee9b226fb9d77c83e9c6ede94f9b0cb1311f57368ba92add14d4f1d9ef017df5e0c2387110f4bf8727926059e29f447f9ad314dbb797e8a9dd93fe459a9653898e6aa9a478b5f11edaa49ee7dc079c7c38123c9373895f71deed80a2a5cff73261f0ec7aaeed0a43925fa4f2ac937448f1280545346374dce35f5f952055ff7d781e4f736cf5481926019a5d12b8dd71e5f20152cef673ee673b19e658ec0c0d28ddc18edf244f7675cf701b4b55eaf7db9bb13d1bf4fe5f8ff4e6543bee65b732ad4cbce285517c5102fb530cb7b9b176dc02fb2d40c64dccd7aa9d867d705234fbdb4537))
(br 125
(pk 2 1 0x355)
(br 105
(pk 5 14 0xb23bb1d90e68e04075501fecf2d1b0c64ca7469053724dd1)
(br 106
(br 202
(pk 7 19 0x1f3940d218edccd512565528d1606eedf77365773c4f17f534588e8526cbf29923ac4726c829be5aa2c772fdbd94899fdeba4cb7a9738388d1786038df7c8eceb9fc8d868b0f32adcdae2db)
(pk 9 29 0x37553776ddca6438679c9e6d249228281dfcd8f70d42fd1be5fa2cda6f6d99e1aa0896379979643b9fdc4f7b9f73b0e68dc74e4339a6cb2a12d41a6ec1cfd164df3d0390dd527996a08b2776e1db9e185f73ed96e3bb9fdc0f1dbe4aa4f82837cf94628a78b20fb56bc6fc6ff3abe37f554114d966d7a9f73b06655e7960c92e795fc3765306996797fb727922ed619360765710928bddb76ba489ea14ce4910ebb8ee3d429be5f839366993a6f5dbaa2ec159e25d8f76a2679323f9bb231be9ae136fa700e529dd86937cd90e4f1f0ea24dbaa9db701cdd9fd351328b7b2a9d6e9d2262477edd90cc90e4f533aa5da756eca7374144deba4c5d93bbb6793c872475e01c89eed95dae36f2df2be9d21adcbf679bbd790e4f3ff51b55d95f52dd43739b5054f777b865942ebf8cbcb26f54ed7cd7a1caf93f9c2efdcafa2637c9eed7521c8645bd76ec86b746eabae11fcb2bb56e593bd602087cd38b76ed13278369f98777150bb41b0c0fb5719e45f1e4ed82eb20baf0bb9227b551daddc1fdcd62ff36037e50a5fbf4f6c321c860f24c151ddcc8ce6cda46fbdb84bca03b9bdba9019ebb76fd38bee797056d81aa5167369e6ee9d44921d77f03f380dbb323bf1))
(pk 8 27 0xd7aa4770657ea2f9a27b95f4d7d82587f744197516f2d0169cae07737d8df755535e596d586a54d21b8c8cceea923efef959201dd5546623fb37975413ed9c5f54b4d4a49eb0f554fb9e4fe0c5589926d321b8cba3fd48be677db2a95928bddc6bfa827fdcba0d554169bed93b67dcfe3b298c90cbbbb44cae4db0d940efb3a29e795509e433fb9d54bf6efadb63abfba2e346a564a2ccfbf3ae37)))))))))
(br 102
(br 182
(br 158
(pk 7 20 0x678e36e148ee7a4845789f6e8eead0a40e15508cd9265464d94cc3575a8ee6d73f459ed580147b95915fe3380a27dd1002a6c4786f114966da7fee3fdeba2eacd9fe1611ffba81c679238d695a61e38193555b3029e23631e99602110581ab586a1379548cae636c97806a9f949b917b0dd5909b5bb08b25426f6c98f5827eeed81d9397)
(br 166
(br 156
(pk 8 37 0x30cdc986f668b9d546faef8edbb85ddfc68b8d3722a86aa52493c81926c8a82d86039aa15e7a029dcf9667c8229761b5eea3260b7ab155a34a3735a6d4d50a8aa0ab0f4bba231834479831814d61a41e6297055d4d108936e8eccd93d9de3d9555cdab7e060b65429360d7e8ad3c667898dd133ff45632d9ec3e68aa92b92088bfce69b05c580402d99be4fc84568ffad37d4a4228a8b4986af57fab5a23bc90d9df47f6793dd13776718ded68bbbb768181c688c6362277d32af619454a207756eddf6cf246888a1059b4d18f9b12b5d1289bbff2795a117fb3647a6a74f6904aa6afc89a2b0aa2cdc8e4214d59e57744a5ea45b24d132dd5fe52e7a1b29988ec9e7f71)
(br 159
(pk 8 17 0x11c6b46e55412cd157767f9aa53c955459091604ca48ac72f89340515ce6738b6cd165f24e767becddc51c76cde6731dd2944f31dbb37b9d8f37df645aac77e2cbf30079ab465b8f51a26586caafb5284b6eb762215544cfa9731966f99f971fd37a8ffce75f6c89165b6f936250db7ede32cdeddee8da62e2736ec458c7536b776ab6c36ca26d8c67aa8e52a3bd34ba67024f3f9c4c4229f06f85deb40595f23bd16fb1969f9a38c522d49f7bf28bd)
(br 171
(pk 9 23 0x9086c7a77a15957e5299362b0ef3f72b6856ddc930265649be63b8a105ec635a1fbd4ddcda7798767bbe2f7b3157022f2c6547b7554f4f2c08e26fa104d164bd98ab6284795c82009ed4880a90ba22bff154c5dcee8cb8e8b2a8449f688cb26d524b82b7aa62f3e4423367faa86d24347663d558a202b258d695e34414a7df2622f288095c02abbf13e4d4076668e10bfcca6fb74e2ad311ab7a0c017f2a5e59c7a2caf5d014e8978fef47927f7ead3c4df9d366405627a8a6d72123c16111be8b4eb255b973a8aa52a2a92ffcead5bd58fe9b05bf4fffb0046fd2835df1104334daa89ce2f28a68a5cfc6936635fa0b90476e5f2417ecc1155018b073f73fed2e7905405868b76b1cdf0df1165ad02a1d88ab4a26d08516d9b6a06c3420bbedfb2b126a5105e2132ffea94526df1a25c0d5fd8e52aac51d9bf48f76f88059706bf5b7d351d849672dfe7aade8f3)
(pk 9 32 0xc38f637d0b14f92b13e0dbb9211ea98c5bc8a2b739bca67a85068946ffe9b437f253a4d3b0227ffd23d0a7b9a26f6399d9eff1abfbb332fd130e1094dfec742a104a26f15809fb9f1632becfd68b2e6cd941a962da5dfe66cf55455c8a8c9cbedf154fe1ffae5c05fe672ee116aae7fd40519f16dec933653429ec827eb3c7ac6e58117a9058e25d4b0133b3d0a0b62af1245083b63d069d1fd458f7e8a9b656853a83796c777d94de513ff3d89fad94e9aa30e02512b3b1882f627f0a8ec8d3dd69d11da14f70c0a8a6fd7f03878b0bdbc8b726ed034ec17aeec9e33a8526af4c38d5c31fdfaff3d2b0e5959bdfa6776a14f534227faef295a39e1e9c98edfe0d6ec8d4281884c416c965dfa6ab68a555368a46d422c730ecf7fb362a95b0c8d05a2d9249bd872cf297f4e4db315a14cbbf935e8f2dafa2c047bb652c8224fbe46893149ec67234ede71a3340e1d228aad77d558cd967834f729bfcc621fe116d37c936fc7ffb22c23208567fa520176c49b11872b7f72e2b62c34626cfed4bd1e62aa7c8b33d89de15fcab8011566a37d15c59eb76ff2898b2834d548272f98ed3671))))
(br 159
(pk 9 28 0x33cc7f53ae7a2c091e63fd88b026f806dc03a5cafac5f128ea55672eb8dceefb0d421bf8f03ad160a88e3dc2e810deee7b187f37cebcab2e756ecfe31e1a55c6e21b685cd440c33877d4a69dd66891e2538a78e7da9449e80aa586fee9c4dd7399c9b03389eb262cd5e92fb32edaa3c4b34558e763914df39e681156a44a47eb0df63caa47fd804ecae64b88d79e47a7b2fe252df6c7baa69d5d74051bfb622b1b1568762ae79da6f95c0ce3ad39f2e6db2e06950ab8f8af431fd5ef8678975561ffaa79d47a563f8849b14f150547a76631ce04aa5745b7b0c7f65abbbed9f34245e334de4a223284a910daa46371545f917ebffbf954a2eedd7ca52a81005eece3d72cca635ccabcfd612bae4d26eecde6ed9eebe3bb72db73d2c73f96ec0394770a805171e2a99c9a048e0ee0447ebea4d0e362a058f0db6fe595d71c9b3bc297ab7e040c36688d5a107ed0526e2ce32add55d92622eb1eea0222117ecee543bc77299367f6ee5a98a2dc4cf3f9ea55b323c7b710af2f98935cc453c3e5bcce8a5f8ef2ad8f78988473dcc5b7f1ce5a847bd49c73d8d3e1575b2e4f38a2c13f9ec6e70692516067961b58ed972799faab4a3f7)
(br 178
(pk 4 10 0x33c2b63b76a81b2e7f5695cf64f)
(br 156
(pk 8 21 0x27810080445e5955f2fb9454a0bc300ca8c3365fce58af67a2cd52981186fecf4fd67538ffde2f5d9e8b5a618f41b4f1db7416d999b113ff7649639bb3588c61d5fcaa986ef9bec93f9bb56a4ccf571133e2ca661efc37cbb86fd298bf7985f7313c0833a24f1db3d3a2ee2ab3c4fd66a814a81ab5cf28954ccbd58a92229c51fea4069b1efb45a086682bd3cfffe2a88dc77ea29ed756f655a699b62a6e5925a79f29afd2b3f419ab9e2d40dcc471118d4f1ef2a75b2e6f58aa2babb40c46a99abbb8a6ae3d653b13af4fe5aeb6ed3e1ea5445bb653332721)
(br 202
(pk 6 17 0x32e4fe67916b28bb8a6c58e67618c76327eb174b5da4d9960b6ea875a558efd08f86db0231ad0bd3e3b)
(br 126
(pk 8 40 0x318a57caa85e0df4bc15db1698babff2e3f94c1a2cdbca671ebe534fefb7ea2da5cc73c479eb57985e737ca2f2a84d53fa7c313d6303c704536730445ac72a7f8bd2a8b08937908db0bc257f6afe63bdeb6af105a2dda9d4f0f6941acbb1b7eefa0a3baa9a25fb4b89f2d28a9d7199aa3bcc422950da849b3f93cb529818a4624ff7d0f955ca5fa28cda5cc47750844b5159ccb4fe7454c9e06da2a8aa5e0417f4bcc77808af1af873fada8cc550d0dbbe9d731429bcfe6d508ac9b33eecc842be6ae22f99be0a4534f3b0bbf2cabcd523cf5429070c78d0aae7f2cf23455ca2d17b193fac39300bbee565cf2d8b18c65a319c9972f0bd3e3b11afe31ce94d9095c7a9fb3)
(pk 8 42 0x22aa9a28b77d29556c737a84dc9aa7b3ee6a8a4ee7cb31fb5b7d2a9f31f7e0d1ce7a75bb8df65d8dbb26cca5e7f0631befe65eecd5178a5dda9050a6f45a859e0b3dd6ad1d8194cb52b80b0f4adda0ab76e71dc470697798c5aad1ecae5c9f3dc459eca214560dca7a5f9367f4eb2e0a4b4a6ad2ba6a028df5533f1cf27cbee8ae726cd5316ecfece7fa55df021be66c5e9500eec5aefa6a9b92982d165a95f59fa77cc0545f6dbf8cc29c843b80c5ea952f317798d68cdad5ac294f0238f7997e80519177d6cb7e5d6df0698a54567b1c9ff3c7773936cbb18b46f844a4ddbfbede2ef813ef1d97630da95209cb508073d16ca63ac035a01db2d4ca165729818ec9eda06f9bdfcac294282cd5509ec66794582afd11c9b6531c3))))))))
(br 146
(br 165
(pk 9 32 0x15227a4bdeef577d78aa90b2596aa57183476621b23deb9e4a9498c7ced31f88e025d2f046a7b641a5a97b1c471af996dcc66d6df11a76460623c78b22762d5498c9b737f6344aade63eb39d0ffe13c446fcf570e7dbff713fd9c21d8f088af0d44f2532c298fcf7c980a74de5333b2c0f663f932f1e0d3783565249a598f38fd8472bc6e2ab1deadb67b7726f6bcbaab4288f9d35e9089d38e3a994bda3ffe54a710201a96bd5b6f1e5de739df675c6e62ca4ab52996069d03547b8f664140daf7ab6d54a62d37f966ce1688eec6c91e7173a145a7cb399663bb2ef279bb11fd09fcc4f2f21c5f1dbf4e77f9083bb21c76178ec875f8d10115ca6a9fa047eeecf65fbb936cecde43b89ce1db3fab19642ffa30cee3f97feb1961dfec59fe4ffb1b6912a81989e54a52ffcf9c736dbc237edda473d5aac68f399cae71250bc8d1627f3b7623d1)
(br 166
(pk 9 29 0x3f9de87528f0e3fbdd5cde15d52537f18ef6769047f108a67f6588d61cfbf5615ec5cd9bf28fe65b447f951955dd962bcf1f0ecb329d8426261d2a3af9e6f9a744e73563df4535fcde6effece0859e21d4ce59a29afb4a9bd8d1ecc39fc2b6a94c6ee2158fd94f6484ffdf989cb29978a6a930e6267fd0aa6b2bd0ed9736fb6df3548f31acfc73b9671fd4c672af198c77f90a2a9354f6dbe10a1e152a77212d0addccecf158549bfa736e23710ede9b01c3c588b3f7771bb3c5602cb6bcfe45cd73916459f97856212bcddf6c4d9ee533ff6f9bb928bc52f6fd489b2b0ff3c549f9cfffbf7b1ee242c71592aa7ecff54857a883196964db2595795cc39b5fa4d3dc93248af6a7fefdf637e6c7b73894909afeced3c37f5267e8ce8064a739fb9b36fd4888e79adbec75916ef6fdebb1e635b6d37c99fc9a8f29808bb526707)
(br 159
(pk 7 19 0x6ec0c5f38da8f699bbe671b79c48732df6085ce3b251576c25ca42475d498c9aa96391e5fbd71d935562a554951dfdeeca9671ee073cfb6ed52b22fe377cf8f2558f37a144738984c778ddb6629d0153)
(br 160
(pk 6 25 0x36fcf3e6d425f8c3bda551630e7731dc4a93391fda30e567fa4c67dfabb9fe49808ac65e3db9ccb4ed3fcf7eb9dbb0babe6e6d54bc2d439f2fe9d)
(br 82
(pk 7 27 0x59a78214f1d761dceddb653b95082904cfe630eb5378a2a667f90a29efd574287110a141a593d9b994bcfe950f9cfa58dcf706921655e534e9269058efd2d4ae9527d08ecaee3b5f98a95bf)
(pk 9 27 0x2be2dcce6f65e9e3bb766ab44153fd265a9533a27fe8b32346e65d78e11a9efe7c99595796a3bcdc80a2d92f65611dda46b3a145abe5208eefd4d6488eca4f3b09a8dd63dbf534a5bdc3bdf989bf296fcd0e3dab9362353ae2278fe4f26a1cdadde5339c49b063ff29744a27a89779366d6b2fcce27a995c37716edccde852d0edcc9e065738e79acd677f64593c44064ea79c4ceddbee54354edcca74218fff1eeab54ba2511645558ff661c563dd9cdff22ccfb2494433a4c93fef5d1a7454c778a3da32fda97522ccad3c75fcb126fb0674414a89c44f9a061c5eff66e0ddf394b8d42713b3fcff6773969f2084710c8fcb2d1aed549b53b73a1c4f950926e4e4cb50dcef5bcb2ac7e236960a88eddcf6067df364a54bc2f0ee75edf16b4267a3c153099ccbd97e5c6fe34678412c89366e7c9d994e2e62f828a97d6b364a54afbb2965a9c4771d8ace67137284ef6eec921c5e27cab442d3dcdef5dfe468dd4a58f6ec7790e3b5089e5e95111b51b4ddeb818bc2259bed3daf4d39cb5bb21d0a3b50a57f79b))))))
(br 158
(br 116
(pk 8 25 0x324e8fc7beef99c6926c72348f77db3fb75f3c924e35dadf9267de48fc512f8ced7811b7d705ff6c67d8a7587177cf22f84246b1d8f9c46b7714c7db399b45a66db6a52c73ddb538d6992e3095ee3335e0cba17f391876da61e3cca58f45cf13fbe7ae7b956684989f92041db77caa5dce72781110210abcf778677ce7e34f21ce7c71c5bc28ab76c8761b767631d09cf3cdd9795a53279225a319c5bac91c55c062fd6a876628fd867e6538a2d5df3cab4aadd810099c49f36cedc63fdeb046ae084cce23b85dc199b18cb554b501009936b00a4d14fc8a062f6b38d50926fb2a9c7bb67b6aa5bbe23d1)
(br 206
(br 53
(pk 8 25 0x6e81d863ff3d34a29571088e28c290c92ffc8d5ae2d9846dc0451bc6cf24c43ffbec4a03d111b9dacc651068c805bd525331e7473c779b4a2e7dd9370cb773ed4b71b377bff74ddba2cf65298c91fd81f1cb73a38ffa198e3bb08b25fdc7f95831eeff738042ad9ab4d6a208a9a29fa46cf288cd6e19ffb4c8bf7d101553c71458e19cdfbb99ab038cb67f6253fd24a526fa6b29723d52e15fce4d3f7e877b6a8cff7139d694c031401d62fa8849d4a964795ce27b8ccc74686d6edde893492b7fbf729e2781cb9d212f7ff3096c91dc4fad6d5f703b0c9bbb169fee7d64a9f9ba77b3c03dd711c7a23b9334797)
(br 62
(pk 8 24 0x34bf3372fd19618cc8d5a2cf45bb6d318ce63d67d8bfba13d644431b3d2934bbc8557acdb8e6d69e78d5bb75fea521b1993564d9a356e485af30315422a173593c88e1eddba6cf4dc696ee66d6e845974386d35ee8ccd2e22b71c6dd5b2493e64652e54b82a991d6c350b3d458f3ef5a5a9feda15a77a27b3f49e66697e667b18dd97f7432ecf59ffa5c0cc7f66b7dbfd0e3dd6efb46e219313ffdd124c22793f3646ee53723b28ab24fba1d67b33c65ecb18a1e6082650a8aa5efd39991cdebaa776072b3ecd6f74f3750e3dccb35198eed7fb9cf0e717e9190fd1398881)
(pk 8 29 0xd7bb278b2f70ce42ff38bdcf0ef874140c3612cdd03fb698b4ffd7e788f66233f18cccc72aadc8cd59f69e0761959bb3efff6d923dd6ed64f356d9954bcdd75f6d86da66db3b9c0caab70413ec9e3313c77aa5cd5b66212a99d6e7fe48548a06c91ee9ed6d32a94cff3df76e71f7fed373bb4b7ea4db673fcbc088c04ff2f8d6ca2d03fffb02adaf5c7be3d52eed2a9f68f9a0098cef126aaf36b6d52eed0d8bf5a4d6d96fbbfb8337da34ab9dadb7dbf65ca619b6c4ae7e6dd4388d7d98f9a43bb49b9723c36556d8da0cb7467d811267e6eb1888aa15ff81b1ea97549e4e67949b9cdb149daa9763c9259ad12604cba1ce64a12888f2dd377ffecdb36fedf26dd91e6754bbb5cf8fd1)))
(pk 9 28 0x110eedf0d9098c46e2037762fd63f30c0807fc57ca38968ab157fe64d62f39065c44719a85fa108e476dd845adba2f16936dc7151d5788c792fcb9522acebef3fe06177cb8cdb7eb7032f3fcfc230a8111faca9c32eac4a9d3b3fc4d7b6195a89da5483fba784872a68ca6d109d146334f11a98077410ba20b7ff75c46eb7e66c5e07298ac66211f8cb727472e1c5ecf1acb81f2471a12c948089ee3ac9bf700b9dac5a6f4517b7627eee199711065854ae21648ac677b0a4e8ecc46d11c7ee6bc308db864e2c674410871bccda212ad22fba7be1ce8ab8f76f037ae68e36beea495a5c2571367976d8fcfb5d10f8e36ae2fbaa422e8b2e3924bd70301968ceec71026bdbb369c47ec73dc0628574aa32a534d165c712511cc9df88d9b375b46d490441a7a1423aa4354213defac5ab9b5978f87c73237e66dad644de43a17b954811b4b4cb93d57fd674b)))
(br 166
(br 139
(pk 9 26 0xfd7b4f7f99d8e22d3cf6a6cb8089f9e6425e1b9dcc9345758cd8f3b36884f4eaa4877b428eed69b13ca67b95647b9db651339d86e8b3f15af7b70af6215b89fb862cf98a667245fe643bb99872b9b50a734db3db54587e761d9b8775ad90ac42b76521c3b326fd926d6d516ad2c8a2c50a4daddb232e6a62aa2c646ee6c339fdeb33dd731faa40cf2370fdfece2a99f0c870139ed9fe64675333cf0ec3c71e46e03f615eb7689ac532fcbbf41fb1d9c5eb715a74ec020de31ee678a3fd227b1db6514a64d85fbbce462a9193ff2118b687e8f0fd22a618f2f7c262cf99b63de29b8a5d48129665f1c1aa29b66e47ce9fe15f8ea29ecb0ec2b6c94d3b8edbe7d9b8422bc5ea936dac373fdf8f7548958e0854c52e3d9dce3c522d874f2a42bc8452ec94298733b5a6cd30beb588cd989962b032adb8f631dec214f15b887deccabacd35756b74e39704a5e51084e2fd1dc9b1670a6199114604547b65d4c59ce89ba9e6fe739b48d38d0376b6cab249ce7e1fd2ca9024d96e6d1fbd96e8f1ed0a0d1f80b9f99c6db321e66e01929911)
(br 118
(pk 9 29 0xbe9514de85548df65da5db5768d1f9dc6d9f326c2fb709589ce1b76a964dbc38e6e355645026db4bbd59886db36ebbe0255a4c21cd579fc76c848d296f5d1e1b73bd580b5617d4936f77c38d7cac0cda9c6b27337df28b0af1588d7c778b331b706ff3c904bcdb6491deef9cfec8a1a81922cbb4bbd77191589b9c6a9022a7995c7602c96db8ddf2acde48e3c2f1beda989e1d52c7f3824aceef54f6ebcc85c6559b41a499906c1c7968f7392464a58380ae994b3cfc27b0e12b6c9b6ccde37deba14a69047ea5f30b3e7973d7b70a66e73f3035bc1c35648f3658cbf3b24ecef8bd015acb2db6cc936217b99ef9f34fb2440d73a2c61dcc1a484cb17bdaa53c76d937a548b9e2bb2eba3fa2e3ce60c9b19397438f6e664590355009de278c6686419a27e1b933ded640cc63bcaa1772c81b7ff)
(br 160
(pk 8 24 0x2f18e56c8f62f65f9b8c1df24d2b52a149326d8665b8c095638da90086703cf5e32358bc56048fcf2a71c2f9d22ccf39c0a413bb75bf26d2a33eb31f0c59db1973548bdbc4d17adc66c7d68ff53f0e09ae24af7649cd1e732f3964d6ffe471027ebc953971ee6ffd8ce7e04265fb900d28dfd794b659cc6f979af9d648fc6662d38a5482f7f8a37c3614be9bd5b2ec91f989a25b929c466dba5222b2fac336b084aca59f9acdf39869373c37ccbca32dbcd98b0bdecc973b70acf9c73dae8f6e206d36ce2e99ff)
(br 97
(br 181
(pk 8 25 0x19397df8fdadb564b65c43958872f30e6e7e4e754a179997950844686a2c12525717955cdb5458420abd8dd7b80ec8e7977c834c3818ee484f6d9dbe09296cb4bb6cc4211f81a29d8f64d8efb732e0af9bdb8857819b4e28a3d914fd4af870976ce3dcb9c39e30fea44d9af9521a8f6210427645966d665989871d81a881a8daf63baa47b4df34f1ec7b4f06a54768b6c81b9d9ce6739afb2e1afd777c39f1a0abc56ca5645b26f9dc8be37db28a596e915a38d1c094bfb5771c44b032ad35538f)
(pk 8 28 0x9e0188477ab4c9ca6f1df8e9b45b2ea52a89e76d2e671979a915150dead2799c76a2ae21c5457588713cde37c76cffb0238964c38420d1be71ebb22279f8c3f398e647bb3d889e43c51376ee62789b3f17dce5d428342115d0eb7057f267732784394d72a65736ea6ae74a9af2e0d33ec9978b0fdacec3b324d324569e6f998cac54a556fc0597732f29637c043f9afb6421f9789ed10fcecd6da22f2a14c88dcb11aa0d71378ab116f6676b4fe33914281a2cc82b7b06f322c6c991f917866ae37cc3b6f8e2567b0ca79b442c58fd8887cb90bcc4f0dddce7b631f14ca53522b22f8709619325549bc65cd0a0d6c8d7db65dcf06c455e39cd45b771d8bc947e3dd4b8ad926e3c8b4a5d1173ec89b28700aa857ba128313ccfe6ce6527a6c42cb))
(pk 8 28 0x18656f7310380e5487b7b9af8df15ed3c72a7e1c5df1c5f31336d303aa5cc3b2ed598fb2015d1ee01c7c7804ba9231d47d701de1c716524a73834ebf9bc10f8ea64f33bf4020137354ecd7867ae211ebd686c5555bd87f634d515e65842491581bb62c2bbf80e4895eed627ae6d6f65e69929d12b2e4914bab4c9625e3b4366b61d45fadfaa53ad7b2feac6e4f62f6569819774d26d52edfbb555b32c9663d93c7b61aa4b272d8d7e8ac1565023721a1b9d666624d6a908392f566b5decbf32dda6ca1efcf5a03b39253a420b0f9974e7d7aa54adfb2ed11963723f3c09bc77137aa45e4a1b032c9afdbe38f96df8376e8cb72c84a64d0d2eb1cbbd0a1bbd9bf99afc784a8b65c5f9e3f81697fb)))))
(br 126
(br 174
(pk 8 24 0x16eff3ef9b5e5be257190e012f13dfe651463a3c5f8afee4e6fe61bef645be6e6391f20806549a2f439658cfb417768aa567bfd0a149fc635bafdf60721fe49e571d8df45b215514bcd9e03bee2894329e019a179be19ff30d5c44e68a6354bfd9f970bcba43bb5af3898c4a6763b1033bb16b98bfe432bf1994d3a390695cfe8b39df6871d863f91ddb8ab4f3fdcf2e095bbe6225b90ecbbfcda8b8bd1)
(pk 8 29 0x773aa161b9d9e7c8306867fe64389996fa6a2a789efe3dd0e50b293e544eb8aa4ae4db213579c4aff7972dd9721cfe951eee721f2164888bc744e22d3725706b0c29323f9ff6c65fd88e85338cdfa0de89c4e8b5e7bb9f6a17f6a5586629a1c997b0d35b52ef3fd26fb110bdcea11976b9169738b0ca552c1ac73cb0def5397194c811d1cbbb085921fd966f085927b06b760abd164aeac95ce625911111fbb32eba69ffa68b4bc234aae8b4c045afb2f4ded0b22aa5ea1ca2a72e872a597498cd91b142bd9ccb9ce5f2ac7631ec19368b54a717b50fc8c88dcdca1456950895d879e4d37c7d8b37f198ac9b1f7d165bb72e6722bfd8d0c68cd95b5795c77cbadf36ea5867b06bbe65d24b22fe964ffda809b421649c5953f99ce2558cffbb279bbc228b4dcf07))
(br 118
(pk 8 34 0x6483a411b86f970ecbc3b1999b6c956dc64bbcc61c684a490aaffbd7aa537663373e5c71a55b736a9ab777d8c2dcbc8d18abc66c32b92555643262d7c336231ec6cbb66c377c0c0714df063977398f6659a516e4a6f428b5860d63cc59ea97f99268c7fe048a229272fb37f8358610aa5ce59013da553ce745678394acb89fcebbf99af373f8c99263542aa901d98df6af6780237f9d63bc1a2f9ec6665caba5ddf39f385af9425dc3665d884759458cb98f3015a80ceec92690ea92a86c041f2102cb19b8ec0702904e591e4fd62558f3dfa496195c95439fe65d154b7606da52921dfa6f6ed8f03a69254b54b3ccf552ebfc9a6f8d5f973dc6e32a5a95529e1be076c6302a6326e55facf23c5ec319b2e43955523265d3ccb83453f)
(pk 8 29 0x3a20d15974a29a7f22cb5158c99dce0e8a1fcf99a06eedc89e477acc262b1b9192ef3db3d979b0cd1037e8e2fd347a2298081ba2870ce9a29f86ab899b1d90ed91c70c6e799e3520a2a94db80f42731db2594a27f1deef8dc6fa68a20e8bbbc747993ccc067d9ff5ff86e673648703a94cd96a1499c08dfe6321be1a48a81048f26bfcf9e67cb9eed6e297391714ebf88d24d4a79639bc1afb52923d14dcc758021b9e7f99ab4735bebe888efd6319c65fa334567b4d3a5d76b0dbb63dd131fdc8a6e47343fca41652ef1de297642c9458edd13feddf64f0ecc9895df72f13c5483b6c5e7e1b4df2421b2ef5d5b4df738a2cc5fac6332bab65426b38df7797)))))))
(br 158
(pk 8 26 0x10fde1685ef4da4f198301c14488a44f2513c2dbb13c058edd834f9ee3b2bb773190caacb8bc1ae6dddf89edfa355a03951ba9e73ab9744fe882ce584b37b3c760d42b64568c3d6ec2fb8b776e844014f46c93bc76ef90d2ae76e751b13516974e584b2ec162b3bdbb44db2853798c19b55156b4ef33a265d86d052d416ddcf1d90c9b06a55cf29bb6544ce5b24aed2e5069d97731deb)
(br 109
(pk 9 30 0x1a5c1b214592592dd98e5c3393c1b2b77ba32eea7ce211e6952ef19ab5dc96f984c86dddbf3f8ad9489f34e2c78b5b52a95a4f13c52fbbecdfa3534afb6a6fd2505cb86bead6ff6c2fdd98d3803089244bd39567f6428b36b753c9aa553e68e716edcc7243b71cdbfa713e69226d6507574ecac96c9fcd1d2a716eedc86043cbca1b3898a9c8649cf27f443c8eac1954c5ba8a485bb9f8d30e68e15c4c4d7f57375c403012ddfd9f3491591450df084c8be1cc57290ad644971f1afc684ac38fed1db25b9b25f13e63de8be7bf0bc0597504ce89aac02a96ef443636ba2571be1b6493edb0599c9084b35ce3bca32c4ce7d15776ee485cf0a0598b740f9dec9568df3f1a77c033bc56aeca7c8116e932b9be096dc44360ffe5db83ecba1464db6571799d88cbb154a281eeb3632ec4059af89419edbfe67115ae637c220d39833ab3f9c62c53c28724a37c46adc4411e638eeaa5569e044ab6eb7f8f54897652e8a283542a6a3b73856c79bbb460ad8d9717eb)
(pk 9 32 0x73ba7f3cb1d525d7bc925115dbd35d1648346f89102df915ea37dca9cb88eb437f283f95a3744bf56b2834de1606b754facca9f2dcb44fb2ab41a95c8649035391c2d950df0dfcf74513245341a23beed62d4a93eddb29d94e898166f8b5d11ff2e745ef3fbd3758d5a6eb16502ab1a35eb7758c6247582d3e5e18efee8954ad4537ff77a8b0d8bd3cae6ab65bb0bf28159bf53a7b29870a4a7ddb24def66fcbcd5e86044a57055ca577b4f86c0255dd31089aa8ca7067165c6342fcb94e9e6136d9eca26d2441662631289e0b4610c2c054e7afe05c142fca05b388c9e237af92bbbe8a7022902cb403baca636ecf2cb9a3bf29dbffb8764d4f4f8761c9be72cbf0e614f4477ca821be5d5527cce0d745f765b7e60114f2ef6af3699f9bd398b45e676365c17af9ce616e5d2aca39e5e827b88d5cce6e9d9c456c726d4e65f58f42b6b17a699c17cdfc1ec5460d0599d34ab6ece2d62d746dc46804ce45efd6e2ad482cd1461b0b75952022d11c578ccb531a2f7ddaf283cdbbd6b5f88d888f2e5b8b50511caee89c5162f73ad4fe3))))))))))),
(br 115
(br 109
(br 156
(pk 8 20 0xc5cc93128c10b6b91addab5351a8494704af39e5d18c522924451b4632cf09648bbbee46ab51a888b96edac763251c24ab35cce1155074a3b0b659486498318b05c462492e938332708f2a5687a6834c2a38ece26ceb23cd701b8a81f9ee132e894211db25ad1813cd704da609199a2c76c94a9c50c0883609ec4ad65c9244e2be164bee55121ec3c2132c56d6128ef32961123c364360b4ca3bee623b08eaa9b14463bdda35a7)
(pk 9 30 0x19e62b80c3f125ae1f832af042c741f35e5c625e9518c6a1200b328fa3511c56630f9fa9f085e46a65720342c0c132b348fa9f3c06b20bc1ab4366d03f5956468c9660ec6a4ab04492b85bb678887eaa2710a02e2e08af2be679a84987369828d5b2572e40dd1dbc4a1091ab79266e4f72ad825de1b15e67c212a75771291fac622b07b644d475b27e238971522d35e601cd5b26f0d1cb9a07edf1f11d3538d452495c0c4a3b8ad84109b4c41ae66fca52e353287e78e65591e5c85b84d1a9350591d2a2e48fcad60ee3acae606de6d0876f807877607e3b4e3bdc88ee57304196610b080dbdd1caf9c41d8a0fa681abbd2a059bc7f94cb9e61d65e338746b6f0b3e43ecad933d2aca4733c19ac420322f3e3533d1e36edf11e9260eecca245e6518558755dc7717bbe1f9ae47cd075359e47075241e8c67a30617a448f87c562af295dc09a72f2d45623b286a3501993b04e56114519162a3b9bc76cbb04712323cc87f4e6e433cc462432a78d682024744e5c86a9c8d758423b1580bca1f42b3d47))
(br 88
(br 111
(pk 9 28 0x304eaa84751ab08428a4156c68b7987be89c5e20a3b3468e6ba481a82cf9755a0bf1d4a834cdacb609f59cc7515963152dbc689df0f979970ecd118cb5b12ced5c38189d9723c7879c103e64b6cb1f3f08dd9177b7a8e125349fec1d0c919472d9bcfccb77c9206b5ac152b6a102ada5456a594760b08353f790ff3e5d0d8bc5c35f044a2f83ae262a52d584470841f67d1a8d93308534565707d8541236df5b139842b65dba845b950745fac2fcb84b2545e069a9c5856ea3d39e5954b23ce3d56523fb772efa2bb4752a09dda793177c8f1d2f67c68a29daa13aa4e8acffd95f07f08bbd9682611a24ecb4d30465eba70cb0434727c28b454ab3eefdb9d5218fd3416bfdaa5ae87e76b1338d94fccef99d5afa84bf5384b64b32ca395f3152cbb4d23d6c0749cbc6456c1614583e95652dbcb5bbbe4657dcd9f3132c7e64c1d53a546617a8e6588e9a8ac1d09ccf0431c16bb732918bea51789c65bc39f1a0f835f257504bb2be65ae0ccedea9aea0b13d875df3bf1446ca7e9a611fd39478f8f2ccd1f0da68bee9f646c2d68fa2cc12d8bd84ae46b738938bbf2a0ae65d67ddf0b8c89)
(br 101
(pk 7 21 0x47bb5b0ba3e03540ac774dd5a922491b1380d7069c25921bbdd04db86a5de7c8f8496c8de4a46eb14144f9467f74248cb7a7e65bd285cbaac38455a5dbb0b905a72ef364a76132d4bbce27b1b2df2825a4c4927126959f8d46ebc9b3d6e2ee5de6eaa9ba36ad0645b0a54f4b57cb24a392a0dd68d54e57c259701a659fccc742076be65ac36fbeee829e59f295471d)
(br 91
(pk 7 19 0xe6b6b7bb5285ce7f4547b75d184b2fd422515f0995473191bec2e8298ee96c368a7947ced35cfd9f6b1d16c3a2425062d45e490b9759ee6126ee130d04dd24b98629146ed5b11c2f2e8fcd6b6238186d9f1d31b794e277dd5a62e76e308a89651ddac228ebf6ece2e6a165ce74e122595)
(br 71
(pk 8 26 0x1b576a821d2e947679ee1290a54c976874aa66cc56c8d568ad2279358cdb585f927e4687e4843fdd974b92df6976ad0c98d766cc61251e57aa283da235731947508486a178f47b2f3ca36cb3cc6cb8c54709aee679ba3a12cfb51d2a170961c73dd35b1cf8c119ee94767a554e57c560ef32d97223793184b3e47118c1ddabb874c644563e0d46f0e9c9727b3aa5be66b554aab48d1baae913f092ec14d61fbcb3c2ead2ab3edd650ea492a3c941ebe6130e8be12cf7d9220d5da8cbb16c1aa3e75c49ed23e659930edddb1a1165aef916dc466cc518923f3dc74ddfd9760ff762e7d8e22e32cfc6bb58ea2da3eeab4c8ba23177dd5b6e11f555a57c56592d925f71fc6a17dbb2ab2e51c245dd6e710e9f74ecf97783)
(pk 8 23 0xb7eabcfd97227311fa3178ead381ee9f7df45b5d85e173ec4251c076e5d928bacb35cdd311b0c94e46b7410f2eb974cb56beca4365b5048fc22a042645e5b1f9ed821b5043507453b47067b2e48fed46a5383a324efbadd22245410d8bf6e83317872dd9e5b194a97248bb51a8b34123c2e243f1d7dd0eabe60b296cae6ef337bb5970c791320edb98c241fee9d757c0beee785b17a83bb53b2e1f20a29faa49b3c6774dd0b9c41a996cb9e8bd4ecf733f4a9d5b723e1f0c9adbc5e43f16f744a34527df0de5e3f0951c9579e2ed129746e99795bb3e2707115)))))
(br 74
(br 136
(pk 8 27 0x230af4a81b991991592a558ab6f23c3637a308542dbf0a6352a12df0e0d5d59a19658ad6cc2dd1caef0ca68e49c2ef46e65e3788d0528c6f33399197abbada6a39509c5922532c34d9069d8226b5b0ce50308cc86cfc32395723e0d659c4cf97985778c693e09cce7d1c0c2236cab3e2d97895ade94b32835791b43f4a993c9e90f74c5344e38e7cca9a4313b74bf3d2d59f2f1739b5b095625368cc762b3da6a73474e0d7327a7e5dee71a80c2f814e348d1c9871290532736eb586c72c26fa1715e5c2d938bc495de321705f289)
(br 126
(pk 9 31 0x62adee633616f084b964b651382a6a85c117b60822290330593bb5775b4d4728cd1508b60fe0522a37c9c689dda25c12be06895a2062dbdc3940a7b81f3655771d30b98ee06550b7822b6b0841a8c5f67c4f4e30556391284b116723a9a9e9d83f13a3310deb61af94a8de2ecf9cce4d1cf1562dca835470b6cfb9b2b7874722d868def661cc23957172767a28e953af9e171186aa75774512cd0edc1344ebecd8ebb96167cb91dd2aa71da91084b967caa68a554e11e645d77137578b55de273548f1bf659f53a2eb229287ab7bb019474dca6ed345cbced4a81bbe918f2d88d7cbacf81d2c624e7b07e17adeb03dde40baaf1a38b8cac4bb248199eb62111f5f9b2b6c142a5776122ed2ed2c92061713b2c8287e952d8180455425d2fddf55dc34bb1dccb3dc76484afc592a5b1d782aaca5a3e2741708dd9563174746efa84bb2ead8e4bf76889922c8145f1796cc91bb94a8b62ea72ac222b35bd28ec29b97)
(pk 8 27 0x1bc6ed9f5b4d4de2b369ec72489c44a5ca3560b3f998c654ed6e6552e422fb794296c1d8b95b1c8bd85e594d63ae8eba138755cda13f685cc45389cc73e693423151a88fe7988bdb28d5842e7e4880d791c8d8b9324444e5711dd1cda7df680c11ed1e9f90bd533d873ed5c3f62bdccd1d51b138b9220dc6a62de1bb11d6952ed5a7176972019bc56d95b3f39e522e08de3a1f8b922553b58a35a582d8d8ed75612dbb179e89d14fc3a252e5ec06678b8f2cf14955f6110913874da62651833d6d19a27e6328e8f8487447159f312444a659779555f)))
(br 60
(br 172
(pk 7 26 0xe6f22280af9376bc4ce6b91c3d3a351771912b29356e610e83788bb939ac22920756e23df09cc996e5f99d97128c8e464c3af2c8fcf9ac7a3acffd99f57c275b87592c232ca8ae6e2138b8a74973415a209f583caecae62f192377c0c2f4116ef2497395)
(br 91
(pk 0 0 0x0)
(br 165
(pk 9 26 0x6970e8d9c4866d7dd1caf8edcd4b460e4de3a710859f6e5b93894ba5bd6956171ccb62f38a30b10291f2dc298d2427bb9b77d7c3365ba390aaf9963511e78b6e26bf9040a8f77b3ba3956a595f3c38e9f8628d9f0df0a1622398367e8ce21d06735f90b8423cf950249fa3c5ddd1c6dd552de206fb52bbe797313d04233f4a8e350c46c56ef90eed68b15e10f31055b45918cd6ef98532a54c4e2e6f95f886c2778ca7e71231710ab75dc7d806474b3f1561662b6ed255ae17814853b17e1fb88523b35d6e46e6d672376466a8d5e6d2e3f3a3b9889cf2e3b5b336f9508687228fedcdabc259161b3545215f6b9990577cfcef9dac5f7ac0d1c9c8f6b442451bb4f6233952adcf2223edae712707b939ce11d0cc14eb6df15e55b04211cd168dad97760b32c559d9cd83420a4867b4d45f7cb578426b5f8ec62decb874e4344d67e7221833796d95179e50a8233c31fdd)
(br 162
(pk 8 23 0x458e4c62b2ad9f198441bcb76956b873af93bec1b5bbd73111508cf8d8477796f4b2fc6207cc32e9d740dbc9283652ede280d7794b173be22edde5f6272ada25ba296e4eaf83946c7bcb2fcae7e70988ec55165b5771595dcc696ceb8ae9db7d8471d67d86dadc26a17377d9c61dae9630e4886c57956d118867ace411fbe7b177b4a52709c5c33ca7a57edc398a615b824b1b344ba0dbd3cb988eee0947)
(br 157
(pk 0 0 0x0)
(br 160
(pk 6 27 0xa4c204a1b6ec94637ebc13895f33a3e6b392d4567a8b65c12fdb27b9ecde478359eda8ee49198445e57cbbcfcc19546a3117)
(pk 9 31 0x5b79066b7bacf88e060692add1a9b34e485923f11cb65fe135c7c115a985e8ed422d5c4dd33e785bd2f09dc4a3d5bcabe41ae65284e1b5b36514c3a146e5e914e759cc3c3be119c9083457b3d14e23b3d731dedcd6b7254611785f20d1da54b5b7388be08c48c0f2e01978c4cb08b3ea096af94a83472c9388c4bc2345adf3c17d8665b27508b7972dc5cbf46a60c7ce646956df31a1b2ef084e2f92d4bf65d84661764b4284b1ca6a7e0cb395be0eb0b0d646628f9c709aedd85df23f06b984367b99877da31de66c772d51f67cc6a844a65b587b24bf08f76b782cb8e4f4765665c0d23a719a6a2b283828a8d50a1fe785c471f14e8f59414840d60ec86ca7c260db982725b9399d5c05b75d5030d88b56e09e9f9acbe528ba821affd89d1a3e4338e51196e3d1ed3e130e5fb3df2a14a8bc0d9fe53152b0fd9f4a8af999f252b9c705ecdd1acb6c4dd16c459e7e317aa087e2e8c1567c626b9d750ab47eca4e5705c3fdd5083c0caecb1f16cbc5de0f08adc76634f45665b3fcc04f1f24a5417842382d1305c46eadb3e57fb6f)))))))
(br 101
(pk 0 0 0x0)
(br 67
(br 172
(pk 6 24 0x19396a3b88e06f93d8597e3b3d1ef323a77dc5b552543d840bca3253814d3e0db8b7a719652fdcd72018ea548f67d5f19f3ee27062ef6e5bd2c43325b65cf02c3a272e45d41)
(br 165
(pk 9 25 0xa4a43228fa5ec96fa1ab497bb679cb31a710e99e5e12d8a9ba2fcb6060f95e32223a6a1d3916be61af4bcf319c596364afb70af109bc768fee87f9f23cbaf91286cdd9506a6e8bb778ec430fde519c8b0bec192aa0b8871dd271562201ee8f7c2116ef5d5a6a713697e3b1d1cc1ae1c2f1a9856a6167b9db8d1c5fb78efaa720779e51adb64bf4a8322b6cf37a6a12c912fcc68e43e7b67c5b2c8eef0b7bbdbb3f377aaf16e9608bd99faee77cee733914ab6ba06ae34920fcc6ad83377a22a4e21fdee8ea88425b912fd70e559762ef3e63171bbdda6ba96d92b99b7ca847fbab919e8e351197edbed5e12caf9bcc60bd23ad95423b0e79b3e3a07d9e11b70d1a22dae492462f975d577c1f56837b04cb1c8bbe4e2779b5d1c9aca95f73052d67123ecb0f81fc27e23a08631ab991aefb087f1f56e7c0c738d45b0fb0819d71105c6237f6271e595bba0a4923ce2e617232bbbe62d923f02bec68becb649731d304b6fc691f12588fb2d561a3e0f688cb62217c7eeabb44708b2e1dd0b)
(br 179
(pk 9 23 0x1e1b73155b8ea3e230da3e7e0ef339651594e30d2edc37d2c75ccd71f222a360ea2d92d6c2ab2bcb70db67aa538a0c7d4e23b64bf6dfa5abb9eb98a5eb3d8ed8a8ad5dcba8c336366456c0ed2d5dcbdda3c7ed6e0ed392a2cbebb8eb241b3f6b2fd4115a3e5b8307799cd1f7108f4b650756cab05672cb78aabb8bcdec932137eb3152546538ac2905595bb2da82ae53b9a3f9e18eb15b9818956e57950d16e2275588f486dd85f3e2ad720e9fbb52ac676b2b79413ba31895b3e12b1a61392b97ea1388ee7aa089494eebbe3457785cc45fdc3e2a253915b1d1574e4d54949943c564d58d3897e57e6077151cc7c06ad97e571cb9ca9843a5fa3ecae6c609c8c1f2d988496e62bc5457a9d1f5c3b2b6758d1c2b9a86a1f0ed14454b87e65d956fb0520c74790758b59567ae4f4e344b7dd5042e64c29d70f115c555af887ac472949c44270f91a308a7be07e960d1cadf63a735b07ccd95dac478f83ae6c607d6b2ced07b3e172fcd1709abb91aad02b70e2711e111c7af4ee67b05c1a5f8af1d5b03a29ca796ed7db130d04e6c62dd2c24b2f0b)
(pk 8 29 0x29d9fc55417f1a7b1d5b28597e66cdd1df7a7e76e7d2a791ba1a5e38831f9e4b9312ef4a9b69dbaca14b58cc225f9cb0b1778fdbc07d05bb1f006bc55ec692233649bcbbcbf0b1d5b1ba2d9fb3ead312f0028b6e59bc235b53bd1ec7d1a8f5ae823d59ab83a6eb2f8a9c9ba1d31652a928460d5b0e8948e3dc7e38eb2495f1cbee8d45dea706cfa54d1cf188f28d8cdd0695811467b6e0ff3c0d2f3b))))
(pk 8 37 0x1352bef9096ddcbf509bc291ec9c7774dd716784993772e236302d77a9cc1e60f86f071a982cf3883e068ee7b0590e9ca7e66364b5db82e2107fba19f7c3f170fc3e06717da9e3e0f048679b4b9c4c6460b9fb75920f6b9508657edd8a82d4705c95dd6b07a9c76cb80d47dd9adcde822a72dc76291f3775b2e460971248182f6e1146a7a5de8a0f53d04679382dce68d69505990302f15375bcbb08977847cf450799fb7232de9d34f43b8437434fc3a250797237a35bb24cf7107799ba763cb18ae8f848c881859662559e670a69e83f41776d6aee2711cde06e67a0f6789416c9c128e8b94034d113bedbbdd22c3ea0849915f3cbbc1ea745375841ed6472a9a5e2b)))))))
(br 99
(br 111
(br 133
(pk 8 25 0x1e41aca694fed2e057ae95da04a5430d9e59fd1e3891f94dd24b9d3a3754e74b1d7d336ae60d23cfe794a9b693ef8ea3a2e652d34e7c43fb3be0cd37d91922ddcb88c4d6dbc8eb91fdf52da452c4948eb04b87cfad9f812ccb653f893785a3a4454af98d67d95e592661f05a49c02a752c24e9c64da61d2c883791fc5224f75daca0195755df67c2e23d76e52874e347e4352df62d63)
(br 169
(pk 8 28 0x3a9dd9f08a6a6983437391a3f38f37d9ed8d29c522705990e9c22c6b9c7e73793722d37c89c75a40f5718d1b0f68672c21674e1f1a609e979deb8eb2e13e9dd04e93d66b0ebd763da5352d91f70e4d1f86d9f69b4b187e27ca0e4d724ccb76b2b3fba643f1703c0f196c391e1bce76410bff32cd85c886c4707c2e3b9ccca55ad94b68c3b570f4e13ae1f1ed24686c64c911d8ab9119390c87cb871765b280d7f747755e6583ea71ce9c1f7af70e7ae2eca168cb1d63463d8d5b222b4ba4a473395c38459231a2ea5a4245893f83b841763c1)
(br 181
(pk 8 25 0x5394e4eb8709c5a9ac696f2a5b1f94e0fcb886394a98d0a56fba5b83d5c65d1ea152da4054a716ea3e5c9ce5b89a70a7987e5b5c3eb07f0ae7df06cc6a3f826b5c3b0b186fd2edb31e50861e0fe2a7112bbea142f30d852956cb2ba96c4e7b32d826f0badcac32e15df693695cf873911e565283d87743f3304845a4de3fd66312664c06e346b39f99cb08955de69cd7653fd872cb8fd824e6ca176f80c6c57171ebc28876faef8ebf0a5da9675dbc2589c24122e36b4cd5b1bdba17ca6b09f74cb36b2b642e5b10a3)
(br 217
(pk 7 24 0x4d62a5b4606b735c2356cc696b82172dc912d890e4ee60918fc326b7a412c39afa81f2398dbc38adf33150dcd45b15a6a0d6b07ab91eb873063e296c7ad8ddf650bccd3484d3dd1911d58455e5661c31adf82139c98622a47891eaf95b8e89446608b8c6adb983dada6a8c5be60fb55ed32ee148f9cdbd56231cb0ee8ed50b5ee895824e24dae4799)
(pk 9 27 0x158e4916d8350a3247f9ceba695663592deb8242e48a3f8a8738212cc139814cd7ae61daaf5bb25185dcb6c95d94949495adf4c68e4e6436084b30e0f12139376dc2e35f4d35b29356c24da1b15b042e5a6c987463a096c14d16ca88d947e5dec6068f395df35c560612c4ef9035a56fab22eab9cd1cd57bc9825e9a352dd56e631cc28bbc09d61ae65750b74d9730d90a7e3b88e573e34b9ca951683ba40a425c2a8246277c949ec5a953e356c43214e5da75dcb0723a02cf8b89545d2538f10d2a0d63dd4b3168e43e6463cfc6be5a8b4472496d24a5da3471e4e4ab6d96a39f749ca56b095ba5429234361732738cad9bbc4213968b6f5ddac7f7f2931e2396aa707c1e5dbb56e2d2496dcb31e0c397c69d563dd4ab7aecfa9cbb608abae754923f0e96d92dbbda5a623ea73aadb734d627d5e14baa545aa138b6cb794b779213e3592c0d24a50a5dbd72b00f150e8ac471696f054bc2de0919b8705391cb43f338f42bd764b6abc25976ed67cb69a8f)))))
(br 118
(br 125
(pk 8 29 0x7e1037388e108ecde07bf94e77a02bcb2a90dda9564a317832fa9bf089d6e109aeb87068ecfee7ac33f595dcd19ed6c95cf86ceb97399681b11e7868e56e6462bacfeaeedb2bb652a3ba821274edb35f33d9b46603f2edc470081adb3e012f39e5c5a377f4711aef3224232d8b5e5a841e930d819e48f77c66c79aea77d95d9773dd08dbacb8183e8aed4d42b649adec29515ad8ed82e71ca6aea36bf893a739969f9ad6ec605fd476f12da315c34b72d11f335ced738330a3c392ac1b8217dc386c7b0ff9cda1b7d92259a2ee88f768cd8f73a85acb6c136becd742991d)
(pk 9 30 0xea549331922573a3e3cbbc8f0d970ee6d619e0a143a109b4aec962be70684b52d6c5bcf24475f083aefbecbbc921b7b46739a732303dd2283e82178b72e67b7655a6b252a0de3dcec36e736b11f9731bf9ce64093b72ca0b9e238b7a77dcaa791388e1d6a5938d6b7f33d6ee1c5bcba96cf9ccbcbbc473584cf2d33cc847ad24452f1d50449df52c4e2ed26f308bc2412296b6487534b34a965141d0d71475e49acfef98c553f0fc3ed25de0e8b8060d97b0474aa697d295648796eef8bd840827b85c57067b0746cbbcaa491f8c26dad74e22b0bc85cd63655691931aca31ad6e2efe60f46074114e936b2ef021646dd1a5714f6ef2176d4599a431b91d3447bb1ee7491d7598ffeb84947925baa93849db9bb796828fd828519690da31d7691903026d07d2aa5977edf5))
(br 114
(br 152
(pk 7 25 0x1ccb65578adce2d4981b754e24da784b2d2ed30b5c56082466b4b75b6ed07d19168275c127093cbb042a369156cde737f1385d4eed16bd8375497ef3ce7a0a6eeb324519cf8931fded82d21767ccf3370e07f28cf7933cc85cd6ed9ac61ac5ae67175237de6367d82de175c3a28e9ef4d693c9496ed0eb754e63f3e6b8181)
(pk 9 31 0x1ba0d158cdb2d92064ae78e535f793628de2b3691e61cf6d92b88e10b76853c3b6c86716f60b766b3cdc3bb4dd8322d2c15ede956ee699ed93d959bb48ad8ed350aede9a842c96cb9d8261c725e6e9cb328c1ed19ae9d6cda53dc3b3e7ba6adda281229175d040870a7b5b2451bf833ba5a3984ec6852b6b873ca2b245b57505372e23c5c1b4ca7b44e57d974606026bdd374aa061be156fa8a59b640dc781a34af3399ef3c6daee7333ded0a12d5c432d329c15b5103bde44e8b7ca8e922b184d46c73dcbbd4eefa548b4b1bf9c8f1bcbc8b95c2669238184eddb6c64c2e8aca5a65631e4092a710b990b5ff0835cfa8a22f377599f28f69c42d144083177ab9f20ef2d03f7b5938a39459e989a4f146fc2ea072ca8b5153b4f59560d1d81a68c1a76e978c604c79446440c47692dcccb52c760d1be68bc8f69f6a6a288968c270a28e6e90dfbae8e5a95cd76506be5cc0c04167baca06ed73b6f835d7de8567f6c667ba6a8285cc8e75106915ee6ba7b871d))
(br 103
(pk 6 21 0x5beb2f02a0b2e4e0745cca54175ba33a3f55df16d55f729e0a5c8b24998d6ef2c67486d15a6e606e7)
(br 104
(pk 5 18 0x450eb3d24253597193899e0ca24ed2149aedda55ccb9)
(br 134
(pk 3 3 0xae1b6917)
(br 176
(pk 4 13 0x1bad2b68cc632e655bb5b6066b9e5adef)
(br 85
(pk 4 7 0x8c34c632a70e956b7)
(br 125
(pk 9 27 0x9202755e2b08d8b4a35f4ada528788e041462d0b59e1245c2e8e4abce2a72463e2306044575f30d383c6bfacab38b6d545de1d322aa3da63cf7cae1b6516c3ac20f982397698d15f6395f9c5e2d8a77597147a87f6fcf2dc48a72d5357691a4b2e12e78c865843aa0a6a0f7691ce75b8ce394e3feead9647a9acc11d51dbe146c895c1ed79ba65ebadc18947644c39b5da256ee23924539bd8adbb5f84c3b211d4e0212c767d496618f9ad5cb72d65c6ea33253ad8ed4612a2192d4473069c5a9a96c46a23a2befb88a886020d9b35e347e78a118934503b766ca73b069c4d79767874f62df5b17cd0cbda07c93ace2023b30cd1683c5ede16cd4ea72122c1398a1c84a8d446b2da37f282c1cf80d1ca68ea82245bcbe4846a237475840d6146de06cd456379c924d612fe0f85b1407d43932b327)
(pk 7 24 0x2369119ce0f039c176bc79d14769a3a06a96b6a21bd6d662693b76599788cddf3e1dd0bc48c9d2178eb4b8add1ddf07fa85b10bbac96bd4e9a2e0f097ae397da36160b3efe23cb85adbe7b8429ab76c22f2cd9e55a6834fe5b65c19d43d34776e9ecf2cad30969389d725a5db68c171d09c7feb85ce06d76e690163349973))))))))))
(br 91
(br 109
(br 171
(pk 8 23 0xadb702ecd82cf6e723d843a2fa72dd5c5788d6f148f8d12cb4ba2cd76dab4fe8dbb80befa4272dd5a478af288be9dce6b82dbb015a84e56b1ca2b71c05426bb6df70953b88b5451fc0eb05234407a4eb48bd68cdba734e567b76fbf32b459d23605bee6bb9c8f139fc188d9e7f65cae2f0208af731644817ac49e90b85e063a09e7228352708cecb335ccb67847cf8aa3c442d1ae13b484ed70b99d8f8a95657d4b88a83271f653d86e290a8a162329c8ec97841d6147d7e638353ae15593c86c33c7819ae558f7ebb6d4b2be1278a89cafa96db8052fd855c8a13c7d8ec6833c7cd76522cbae15f029e4afa96c788a97e636bb9bb3093f38e6ab478ad40a2f652ad844f1157f3f)
(br 219
(pk 9 30 0x283a47e9521869a61465db8b54a67a8e0846581fcc210d772c26ecb4a387465afca09791ce335c2c0f09612acbf1694705a9cdb270d88c740c942ad8e1d231579e476f0741ae3a5e57def47c5a12d05c6b76d92435222b8e0951deb9d8059bb18e3e7e25c5436a531546c45422f5d4b2ad8493acc2630e91a5a85ed70745aa383fc31f078ab5c89ce6ca8c2416b5c51d863e1d232344fac499286f28e93b70b4db51cdb632356e71a31d68f8dc24635c8cd10d13e918c7ea715784cb1c83f4330c7c3f27d647f9919ad943f461113a3e48ab08ea48a0b1551e144656b5d4a3ab1296a2d651383c2eb7090894761cf10b0972a7234af9f1a61375f011d89cb56497e6316be4a0a8e1f97a94244a952822eb7dd87e274a8de3badc74884e11096798c27b71640b9a541d5e78d79e12173b4608bee270924fef064280a82b74ab1f771407cdaa394584c60f730a384f87760b7bc3af93dde61558ab6fe7)
(br 227
(pk 8 24 0x319f8e63e9111d6e12231715662ae6d7538496e1364b4a86a51f3c23e5c5fd771cf1505d223f2f09109236b47f3f28cf462104207b5e7928d7cc212d5c2649577013786c6bc55225765242a097f0a0b377ce655992acf5b8183507cda88a95c157895bb2548e85c25b8f7e7b9afc17140b172c36e2e4196f4e2f08f85812e44fac2496da9ae0dac5e2cdc55ed22218c26dd971791c48b38de13b0db9722f47d5c615c82ce394a7699666765d1fe6036b1b3ab0591ead6d9640cb92ace228fce0d514657383e712ae820d4f663038f941171470d2b857e5ca2738859e28e5e67f33f2d)
(pk 9 32 0x28e65c2dd612d2c735c1a109963b378a3b0a423765a0dc55220906652381fd04b477147fcf19f1f65f984e3a5771cf151dcc4abcf1b47723b766bc20b0ea307ea39720f2bb76d21165d9491732898dbbcaeeb7d46ad308588c74de23dad57ce11f0093b9dbb51cd2ffac5e5c85e0d84c5424425fdbb1260b0d54bcc48b69c686b64b7707cfc3f6d8f82d24cf65c3c06a44bc35a45fc5ea5bb5f0fe167702c198ab5c522e135f385d181493a8ecd9aa6f65cab35cc4cbb89adfcc22e0d1272aa1308335e795c49121f9783c955c8b9147d622e65a6ec5ded70791f460b7391aad036d9ec6c46d64a0d7d6a39ec47f5a541b9e28eda0fe3eb502a5c836ecbfaee232bb913681eb54530980894b91385c363b9bc5ca8e5f8ec8e17286717319b358444816b96937956c93110c8e08b5d188c9c622e03ce7e6c28cbfad11eeedc5ba1a0a25690345262171f99c3b034f6cd86c7b8addc52e7135416062bc77428476f368cc2518bf168ec7e51429778cf987f1f1d39))))
(br 111
(br 133
(pk 9 24 0x5ad227233f94708f84ede73ae11f8cf5cebe4b09c9eb731b2e53f31cf77491a1d015a9a40dacd193d94a3b2ee60b5ada2ef97ecbb8d9407b43a322b67313b6c054e73cfb2e63ad03ad2e6479a58b44cfbae738d9ccaf71a697191c5030b68d973193c271d06ef6f460d7490dcc475ad11a7290d470e727c96797323dd71e46c0cfc109da77f1ebf2d9fc720357c1a76a3c579df75d4a2d8dd6be53f391ae62556be492cd2e91414e35028356898b6c0c7eed16651c72c27873259687eeb9fc4a8f1d586f4c0774ce42dacd1f37f37aedb1bd89c6c3b9faa2b43b014360fc36ef8d7d92c9fdbce73d305b4663d2d35b9bbd2515f0e6ef7316922ae8e79192969baf9af834e6fe2cd3ced8146ef5b0db3ea16ea9d6e7ae3a0d3f9bbd3dec464f40a5dea177dce7f37a4ce7a51eb9af9d5b4459f5457c28dbd20759f4f32cde51d84e5a15b6ed283a4689d59dbbbc5f8778c9ddf011230e9b8d6e0749c7ecbb2949075956eef9c448f3a4059f312b602924b31fbbc68a34e382848b46940db61cdb5dde5b68ab5df5284e25a6eaf6849568fca3bae82b778199f12d22df6d6bef8d)
(br 177
(pk 8 28 0x32dccd52d42fa76b11c3434802a33110a2cbf043976df3f810a7e521a3eb7d074e617bf98a410939e5cd54aa321b59425adbea3e15e7fa71bdae3fedf692d660453c0c8d388151d079778ccda7b32c86ca8fb5b1a484644078ee120d748c79c06b7eb6df11a44579dd51d0774d1f56be73478d72bc38bfb1a4f8508cab6f739d763cafb2e238425f9cb71825fccb62a3319131a538df0a278e8ded7599963e7e344b03a9f92c12a381228fac66aee10b967b0ea3e322eaab45e31bccb46f0ff8c040cdadefe34925b77b4b49671bc388abcebab44756be478428c72cfec68af1cbd319108ded3c5e1669fd538f25e1)
(br 203
(pk 5 13 0xf93147c7c90abb85da4916132c57848f5c0cd67f84920d6573699876f)
(br 157
(pk 8 23 0x1a427690774cc65a3afce4aa18bf21eb35c7c5f9f8749cd50d80f96b4b5cd35a9ec4a0e8903ebb86d2748447141e38a0e83048746bebb7141d71f391ce1259b7a2bb917864a5af9475da43f389778422397fc6b70311e2476eefca7fc25b9c41f6e8342132205ad38a9ca556e23a2bb9084bf650bc34d70d9d5807f8c9225d6cb9add7690b63e47adc309f91e256d88e5a95ca77c4e025f845ec430d09c4819adbac962bd970691edbe06aeed7085cb)
(pk 9 33 0x32e468f9fadd941e124956be3ab73037546be33b963035b848248cb7c2d606c55bc2adfcaeb76598ae4b05ade1b6df7385aab75cc572e7237b1512c2daee3e3494558b51e0fdbc7b3540dcdac64475612d92e9d9770980c49215771c4fe5a81a845a4f39808965d5dce437e16346f6359832fc7bafe1edcc770d8c8b6f98dc569cb911f7fd65589fdc8ead94cb3195e6e9aa46a856e2ad211215a8184b98e8242d52a2db7232b98dc24701ecb88c8de6b36513b6c0ce64a6e41e7c6adc14e14f1d72bcdefee71ef25874c29088eaee3455cb3d765bb442328ea54ae12c384fcb8492a12e44f23ab3164b279684727e107c2e2acffba6ec7c128f1fd84fc258c2fe2384b2c431d5f8f64796e1d538428f857e5cb501b9623b9ab5f2d27868908fd5a790311cd25ae7bbc1d078196a3f24c14d3b4caefe35ae8a018eb9da68a1087e0695dba5a8ee0f1d2709cb36f07ccb0e29e5cafcdd07a1ab4a7170fcae8c1d63088abd8698c390f4573bb911c2d108156f15ac61d5f94e27987b2d354c6bb55a06478af18c3e5fa829509c2157cc212cd4e5f8347ec2fe354396f169fdcc9e257395c254fac16b1e52f)))))
(br 186
(pk 8 35 0x82bd4056ee7b5b78a94c714d70e8b3af244b93fab4d264ce51c7d9442c55b119dd2a0115168c563e3d8addb18b2dac0a16f4f3882e9ed1da45488cdce3ba3654a837741ce92382d636f32e46ad7d8aa0527b1dd57f1ec8ab6a25c844694655b098b6cbd39bb5f8ed23f49ae8052b9daa231c7c6f61d95ce3a2d978ec0c3b4e257466343a72c5a2f6785a1a83b9f1dad9870745134e15c6b6953fe2a65c5a7131aca3b3188cc6fe95e71972d3945f79146313c8f760d379fc6be7c7c672381bdec776baa38fb4de7f5b115198d445bc787b5b34b3baa3a1ead979ef2284a48f0ebb5e26ba54912ac0ccead814465b179d9c74eb7cfc2f693abce7f0f08c0e28900ebd0365d2a6df79fbaa488d7d2ca5109452e55bf708d7b6e25)
(br 125
(pk 9 43 0x119da55f7d4b11f6d4b7ae49178ee11458cce20fb6a57cc6f90e97ef617a3de2145bc92cf65c5e5b2d32f9f3c8d3ed068a7e389ee9c7b6b9dac2c5af5042414735adb2987079c5bcd32d222a5ecb9ba3b927f156358b63a5a95f75a6e8ed7e49a68c3fc724b2fce0b46f5b0348ecb877b4feb33b41be1ced0d4598a6b15e2f03230e891aed7a9cfe3f525984c27e0d178ed9e0f652db771c8739f35daf3b524fec49c3f167ad943a12491bfe4c8bba37b5c3f829496d7adf0fc71616f1781b2e631b073bd987467f5a09dad9f2ccc58ec79afbbf603fb8ca6351c1e06ad65c8c24396bd39508c397fe711d9e7b18e380f4ced3da8e5dafb5d1436fbdb8b5769f7061ef3ad9f77b1afbf1f24849d7adf3b49ce70321a2b3edc6fc787e5b37447da111b4c649ebe70fd6fa28b69206f5ced122db1119fedd9eb267851cffb7e1c591f98b5ce7ad02166dd2a4613b7956689a7ba8fbee37d68fcb71b173748cd67f6e98518df8aa9d5dd97179f9145c4735b748d977dc2e0d45a7f5b39c2f46cf835289472d8e8df6e0eadd95b66bbeeed13c6236b09edd975698d4e1b7dcc4b71d25)
(br 105
(pk 9 30 0x75f349de23a316bbe4307d41167ba6ea8e11e9092197a9c0146a7dd9bbcf88d722334a799f51c2d1793c794623efb77eec507761f1ec46cacf278b4326ca4f8f947ddee89ff7789fadc69504756fb52cf22cd65e972eab3ca3addf252f17dccfa92c1f355ce226eb2efb87e42a373874c62f65cc98d5d32894708adf2424c7b3f460b21d7a8ce35015f728ecf16b4b87ae9e1d2d9cf0a2f788ed8ecf467e0f2e74886c91269abee8e34d8ee778a02e92fc5e2516b5efba841e4328e123dd3d0412a09edd1f3e2bb3e222d8bdaa2d2fc7aa388fc5f765cfce343fd2e1fd387f00aa5093d2b26ec253c463a432839f283d1d9e57f583296daa7e2d6972bfc651d42cb83c22710f9af0881329975b329787e9e51c3a14564b47b493685ad112846d17895c2eca0f388a3bc88cbc59e5c66c5949bafb5be4c75a65ce91225c926d7b7796fd29a48c9e5b525b3f74292c4b5875a659693dbee492c8edc9c69dd88d460f67cdd8927adc43112de9ce223408f758fe5417d65d55b8083)
(pk 8 28 0xea8f767c5f7c9a9647811c9faa2d16ba41abe4c1d6be9eea0a11ba46c4980d4b5054ab1c37ba9263ebc1d34eeb5e496df1862dbd2eaf68c4572708f945aa7318a723db9a7b4e3ea85dc6c7cd3ad505ad074ea938908c5d726913fdc63973a409eba2d9496cc55185a62adedbebb5f7099ece42d61cdeca8cfe634f45b951ddf2392d49098716a3e47c372087b5a28d16f9376c54104048f3fa54d72efd606cae4930e8dec24547f872e74847f583e7a91236328208592851ddc65c89548b2b19c41098e2f4a9c86237baee7dcd131837af1ced0b58749471d33c057a33c386ba4ddf6ad922a2d4aa9d3c6b8c2b60d073a53d18b72a633e8ae790c5a6ef74b95391c790d9bdda61faa2b8b4151ea443b973f))))))
(br 83
(br 117
(br 171
(pk 7 18 0x445f044393f17f3c118a176b2499e55670e8084cb3b1122a0a93b9e78af45190915a5422b750592c2d61dd208a9ddf17c2e7b69849880f4a2822d36ed657c934b738cf6d9c5180e9cd3acd1348894fcce6a086dcf971185cc864d3cd422d158ec22a763bb)
(pk 9 38 0x391d8429ab2b096cf61272c0e82713397273d3874053ce1599a324b6c2272cb62d8332c2e120ccb99532096248bbc8f59cd0440b869c712db1a0a72872a3872762820f392d282156f06518352fc2e2d5586f1d38b6c8edc6ef2dccb4cb7a58ce7e950c968ace4ab539bf3ccf0e58a96a55855ce65b58b43a055bc462b688a3d05b25b0d1ad6e03e6519c8bbc48454e28f14169f8b8dec683f51c8d4f41432dc62a1a3b73b599b871a76c9096a2b3880ce25c83e57cc56c0f3de534446d76e5580d9d70e1ca1a9f76231a4cb3c0dd1cd12183e2e6e1d14e4ab172af9ce195cb3867b106a0672956497e8a7e235de378e86682a76cb2e5be635aef07d9c1577272db2c92b9b9653d8ec5795f52c908665477b785c1ecb98c0f348bdb97e692f04554ea4a41a8bf73dda28ac1123c223658cec207b28420c7ea731a612bcab30ca95f6b32cde6935b38195f6545b0891698411e6b73207f2e7363398f7d2272bec21263658fe78e8ee704939726207d4fa663018e825af6e7b229afa4ca92653f15a8e699bcd73da2cbf2bae1db69a83594241ee36edcc5de64e2466ef0d0587))
(br 118
(pk 9 26 0x33c3a797cdb612320cb25beb35d045b03d26b3a3f68112606f227ae1cd207e58bdd1c860d43649a8233d3dac3a43169722f12797c62fc2346da4bf16b58197837415bf38a08c2705b8706a2d031d71b307764891a73f1bc84f11eb6921b5ecf2f4d4915ba825c3b9c081b76f70b6e309e751c3ca4c9e28ebeb2122f0eb4b3df76bc73814abc366906a0a4846061202e74e03b7558632e1c096464cb692ef2f29f3c2f31a558f2cb3d849179504fe1e6e1cf60d492498b5a4ab17283b6505ae51c51c194e51eb4de7e0b759dd81504f2d7a6ad91f81b9b3c3ae32b1fa331b2e2d19733c95ca71d6bc241eb75c3bedd7c4ea50d85d4145f782d9ff3beed2c24889c1a96492175500c5ae93afaf7c99472d82fd2b2797f60d41197947695062a48b3ce1d37662d10745df71e5ce7e55b6dda6bab58f2ad2c6107a94e70b7bb73596c8ed1c565cab3f875b606326f1248c1aa9c916b65d9ea5a2a824f613f34a8eed34964ded6f2d4ec21d196debc3652dae55dd)
(br 114
(br 125
(pk 7 21 0x3743916eb65318084ca55ec71d9c4dea765f3d140e4bbcca55e242cb4d4563a30e5e379ed6c47c8d35d175922060d6535b896dc62f67a8e3d8ddd351e5437a30bcdf8a8b55dc9145192d996dbdd145ee1cafc6b478f0366a28b1a1af4fcc74c6cf3fe0872c119774c86c5a6e874b67165018f9834e71bdc196f41696ad17)
(br 103
(pk 8 20 0x36c238f9b51d31a9c09828faac5b5505caf0755f0758aa3e5f808f75b60a36b0e96da54e2f0bdee9e47956f238b2b04aae136c8ed97a09410ed82cbada889e10b3c1ad931a5ca9cc660eb7f2c885f694abcaf955bbc930bbc74186cab390e34f3fcd4364d7040d4ed65b1196f3ca2c7670c77915e6d24c367b4f255e3dc0c506be7b23404bc1f2ab1d2a67504667f11fa75fb48bf13e9d973963212d6cb9e707547)
(pk 9 37 0x16b78c834326b2323c1ae164b99c9ae9cc273b298fa7b38461c91a9d8e9a835c21bdb55c39b7d670b45d974960e5bc9e258ecca4311e12b818ecde7f23e325c9fdb657d247cb446b236d967f2cf353b4f3cd22bb156c8427f73983acdedbc2e6a26b6eb64e275cb2d371b99472e33d9cf7796db168ceda3b83e5961010c8b8cf94679500b0ed9649458c24c49a7b0b641f739e4d972ef6b673aee30306ad32c9cb1d84212cfe2d195b282a75f869cf3c3a6a8cc29ee77313e3e67d3a822d65cac6341b39dee72a591ac7650c8d2de72230173e0994f1994969ce61d55e608b799354f0356d9cd2258e81a4bddecdc7dbcc20c1a93c67196083e7233aef6c8ffcd97384c746e9ff05963b2fc613db78b5971d97e10b656c8f2c89e2fc2365835671d98f04fea230b38c8963fa2cd43de4b2b13cc9edb63b99b2abdc8a2d94a2a634660d42598d9d97032bab52aa728864df84fe5f954058f9e28905673f9560d99171edd739f4e050d2f74f30e43100a9e5bc116c4b1697e60e116f3cd204bc4af3819727bb6c1acadd539d72cb4c69674597e3b068350365c5ea72cb4e82e337474d2565b51d8f)))
(pk 9 28 0xb2b70135d1437f38eb6ce7ca5babe2c984c180d5603d79a6e71828c66b2d939d4716f826446132db4ce3a54eb56bd9e7931969b772db2ed20602c7673496cc11d6cac899d95dab765c659e7f28f7566933984da66f190e434fec4c7249475d5818dafe96b83292c769db0e45aa138addb6c1191ec656c1e035bc652de510965be735c51c7988c8e88f5ecbfbf7451379fc678c63e91695f53b1e6d2880bcb29d24b75a3df6e4f69b8701aa8a71fd1ee8cae44abcd78ca52682ee954491b1823667923a475672d70eb6ce692e43a4971a11647a59cb65593d4f6442c8b0491dd492dfbc122abdd414b7c64c8d47c655a6231b872b409ba4e52cb3a4c16eae45b55c731c7fc12511e5bd2c27a028e89dbadd8129686cb9a21384b489ef7652f27d8d8e2270dd04a59669cddb1c9306bc66ec8da5c8d0eb2eb8734427a385acab969c51afc117651d26efa39bbe22a022d0f6a5c52df05d1f3db22da8e63b0434ddd05c6237f3156f2b171a4ce4eb872a914b74e62db31c081b5973f773))))
(br 67
(br 171
(br 117
(pk 8 29 0x3b08452fd5973960d2d9a5e8af17c247b4e5de1c993476bf49612ca52a815270c8d9f7a73489fa84f9f0617dd1c362d190e8edae7386c0d83a57aea5b25ad115558659384bf774744554a62af94ef6e33ee096b2775311bbc0cd7f9c1b3ae625935c45c6317dd4ad317e9619172b40f4db87a5de3d63cff260fd4b2c81d387ff7e671aa5078ae4e1b7dbd15c4b35888bbf483fe68ce6721f9eccda94258e4e2110fbe4a51f29edc245f119c4f6a7170447fd41ee9c5a5b2c954d73f6965ca766d4a121147d6ff26236b33410923ab77d81e8da61d6951bec8d0e8cda632466e7ea7212e3d25de0dd39cfb90317c75f3ead754b6270b)
(br 111
(br 133
(pk 8 24 0xe94e7f824783ac48d0ff99ebc147b4939875873e24b743ddf01304e6b6a550830746c14f509f485c036fcf9e7c25be44e1b5bb6f8af73b4d925f992b6688cc7ea10bb4d699f6eba83f2e32c1bdd755b7ce2cba2da615eb1fb9ceafec543336f339869cd5c2b06ad982e602002bd73cbd3730bbe09f9dfa57b3049c52f522da24d5d76bd28c52833c88eb72fc8d7332dada42952cd68f0b80c0bbe243f6084e5)
(br 169
(pk 7 25 0x4f21e6239235f2716e853cc2e3987bda8268bedd5a431e63f1ec39c14d775f206a77222b808b8153b9668cdd65c9c6465afdac3f53b8dd4641515e00531a4d55dd16c5400aee4c68afc11c89ae0866bb8a4b518db7d0fd7e2d0d17b5b0e8aa3fb03570ee63dd3a2c5ab339831d0923bd380b5b3ecb8cb485c48b6c12bb24579c45a5fb584e5)
(pk 9 26 0x796f6c946a13441f0dab59655e084a0c3f0ff05854a1b29edce6577c11d2b48fd3ad40f2c8d38306d661963a0f01e228c07f04ef0d11d2371b8711834679703e548fd0cd41d47d4e5a3e35644a5a70d9891e2c8d3832ccac4629fa83d42dd9a862723f2b67c4ae7699d4f60d16a2dc7a4a12bc471978f9ed423f07cdaad0769d9f2ef6ef339f6baa75062103ce21d719184775d225755ce509912c315a70e8ccdadbea169cd4b71717cbbda4d16b67c48c5ba71247285f272d98705a662e3739e47b277c983d4ddf2f4e53dc38e22e13ad8a70624f913811c749cc2444c26647da7587541b596e9c3c1708a348f8a40f0932da59f01344e25c38ddb96f94aee62573a96a55c39b4bbdec573bc0c1e621266c13970f1ab35bb2109a706dcd4e771e34cc6eeaeaee3b86e6a3aa211996ccd98b2ea712ce673a72b22c7726bcc658dce2a561bc10af5a37f)))
(br 126
(pk 0 0 0x0)
(br 103
(pk 8 31 0x1a43887465a647b8de54e2e7b38c0bb5d52be3df9dadcc0c6895c2ef88a91bc8ccc94475bbcb7d927f53b59b54108286ce39e621d5920acb07e3e559e836b631c5cc493718be4797787748613a7232ef0d8ca6acf17b491e1ded03a3dcc8ee23a9e22aaee57719e865a40810996b23c93b22ad7cab76fc8363dccb4ddaa09548f67abe60982f2cf8c83004cbd8bbc47836b3d957d53ee7b07da4c4bbc0fa3c679cfc538b9e82e8c64c11d6b739ec0edc7931f4a823247894ab755f71267c5dfccc41f349f8742e7b1e45dc57cfb59ac099fdda0a3f0e85cf74e0779c6c020dd3874b2636e3c9d5b7538aeb66ef07820b83ee701679911)
(pk 9 31 0x187ac882d4799b32d6e1e23f2169065b8d9ec662208b6b240f3488b12c9b56908be4cc500a493f8139dc4463a18875cc44eb96585644aafb7195f0d4e7ca0db9c8f58a70f0e93857b042fe729d885a4739c3a3615d19a2ddf98f61f679f8d70cdb77ce0891c717b0193878af0f26d73f2fcb3aee03c8e1b62ae6492a837a4d16b3f8a23b8e733484582149c6ddacafbbea0b9d941b688c773d6938752209c3e1111c04e71d321276e591777dddf414c264973138f3a40c940a5acdd9bbc569d16730f86cd782737135e53bef67e538e95f0fc083c9112c7c233271edc1a2f28f484971bc8e83a466d719554e082138891e32a353a3e0db6836f61d7ae0d4fcb22b712a4c169f8942247f471700e6a8b344fe3900d0622c70e808a417dbe35cecb32c8b1c9d1f2df762f289eb92b2b595f7389)))))
(br 179
(br 125
(pk 8 26 0x6b2d88ec55df7394e5787ec4c7957d893b8701a8fb5cc27fb94e04b73220e9c85e1793e7c0d1c8b872cf73977b0b1cc94ee62b7f1c4feae15b1d5a551924b3eca5bf3b995f252dc02cd9ad19d4c95c4446b71ee7c6682074227f67df7b70bb28fcf46c2318f6b3e173f2b846d7a7124083c4a3448c48918685d9f2481a4a4e13a9f084f6e2daacd6b7a09affb0d706acf3f7332cb623b71111bf85e3f2d99dd)
(br 111
(br 103
(pk 7 27 0x1b23ae662ad7c5798aafc7718f22c9074e54118d7706c8ea77ae4d41531b483e5e0ea9c1f8f85efe20a7e2e574a80c493511f298abd75b8759758111d2b89cc4c85e0a51a545781fa72fd4119b5844e5b6f98d5b3e4c6be2553945d7)
(br 211
(pk 7 19 0xc231463cb271dc290f1ff9984b5925f8255c7e733d95e3e315e62d6b630fda3f56ea252ea9222d4d5c2613f3944fc69897e3a6e972061b388fc77612b827377f8d68e3a125e232e4690887a979d683ab72be465fd7705c2f1d61311399)
(br 235
(pk 7 19 0x18c43031dcb52fc13eef6e2d4523abc2ca08ea31f7321bd7c555dc75646bb95bbab28fc0c578b7494935e63a32538a2562394107cb69aad4578941aaeef9197301a8d753158f8956e3a2889658cb1cc766a2d8c4741d9af22077a70ab74af391239ba6594bf0758cbcd661b77f)
(pk 9 31 0x2bbecb25ccbc47096b5bb08c8deb60b6df8a80f2f092d6e63238c27e4e1f831bc243ac2322900508e11d6fb929cde578ca57868464715eb76b62a3206c2ee5a2a1f9ecc42e06cac90795c5ac22398dcb1a39586406c3cbdcc3a53d7719ed9a9ccb6ca332b848c8acc6d6b7615c8ad7d8be8a81848c4644525383f9b081c389c295b3afd50195c4e139f8ac6663692ef0bb28456ec2335a0b556fe35ac01d3ff1ae31d190c887cd6bbcc597a8de2deb1bf241d631d5abbb6465876f8ed1cbb7236f0156f15a4424b123d512800bc263ab577119848e3ab577ee41a8cbf1a4d4c2e58b4bf1d5abbb64578c8b99b23a68aa8812b60791d5dc5783519925216b158f9d4e133b56c76e2ade0e8ba347c1d251d5abb8b6471208e88e0f2b3777f1a8f89447631bedc461f2b8de5112c2321957eee66d4290486a0abbbe4241f6457640d3d9e5baee400ac556cd9322394e1d570c993979d42d91c56baa32b3195d6e27b22f5c5168e15922e58deab123da2fc472526b5dc65f8d658e130d818015ceea85d1291fb916df1dd1857a4b2acaec223ee45efef87))))
(pk 9 25 0x57994cb4a317bec341f31c9c7249bcb9c272307b48c90c360cca08dbca82e2ba083a715a8e72bd61acca9e8219159a5c223a8ca0968318eb2a3173f3761d729e96f2efba39568df64996a272e494c5456250331b251f2b8bd85fc8f819779441e47e9d41e60a41d46af9a4d708adcc44a7478f89c0873a58ee8c64c2e25f90c1925245b7cbf15e2d027964e615a86c2215dd1b910d123869c467e30e916e48e68e3e0bf9b1cb515b763b1f97e9519e701abd681d46b7016516f48466b9bbc0a82d61b8e012da825117ad4cfa820217391564a63845fc5ded2a73f919e79807b40df47ea80eb5b9b761e57692ef1107ccf8919179479ccfabe67c0ff380db49eed1dc624dae75d191f0eb49442fbbc32ab7908f5b9dfdd50c91fd74105e1bda573f23ea7692ef0784a9404111d3bf6e510770edd)))
(br 165
(pk 0 0 0x0)
(br 187
(pk 9 30 0x1977336a2cf665c341ab2917c1f5295c362d5b29c5c1e2e73c7b09ca17783f972e41ecf951bb9afb1718e2e63796db88dcc5a721c9d8b753eb51c69462d630b4767b31b8ca3b98fc741700868afe9804fcd906e32dc048c48774105fce32c26bbbf812cb8345e7257c3aa08d25fcfcca7011cee7ac59e5c5e1d3d84b3da4e7516efca4462e73a823676abe008be38d3cec76567c2f5a53831ce578bc76dbecb8740da2a504fe4e6531aaddc3b74461d379af09b4255dc358ccd54665f3ed93f093643a49273dad9cce76e9fb0b1fb4cf8a7713d977a54dbcc59e5d6dda51cc6c26b1d3f0febb8d60764d3270aa044a443b77404fc1e1227319e5848e158bdcc52c4e62797f465be6ef688e1f8a55dc2729ce570fc0d69afec73cfdc388d945ed74129cda273c84b2fdc63eeb3e495045c461d250bcddd9611c67e2f7d85dbcc63665c1e714ab28c51c6bef)
(br 103
(pk 0 0 0x0)
(br 169
(pk 0 0 0x0)
(br 172
(pk 0 0 0x0)
(br 61
(pk 0 0 0x0)
(br 195
(br 111
(pk 9 35 0xe2a78f9a3baa70e5991a430d81852d9cbbf849290f125abbb651ab4a21739ca81e4711e53648d6cb22598ccfe5c86ddcb656d20a494a6a239cb7f1aea8c5ba7035684963931af945b98b5bc4d7151c518e8712d4d4423186abd98b641556972904667116d0c1e251c887cdd5168c474d5963cb3477f13ab6dcea4a82af709f1b49a39ecea53accbf7225b6eb3e4347c74578ead9446569c41ea119a5447f61fa34b73f1bd5bcc8ab2e955095ce22d0896f5a7214e7e0f463a08da38724edfd50c569db28caaf14e8c52b6234329e3ecb9482139fa8b56f5096facb6717d85a756379cb2e0547451dd47d8d0d258e51ee8d18fa70e14a0a1b67c04ea7e14759d5994a3e5b5984e8d3aa18c6831889edd96821c78ad911d59912dd5a34ad8e4f2630a46e4cc5b4345a31aa5b9c399223bbfc8872b7634a0c7c235b56a6ab7d315e4d43ea1066c52ded92e5d45788edc1f1a5189c8f07ddf71d911290f5b2f08390d1be5471468fb2f1a85b7f11b78962d9412df18b4271fe90451a1b03389ec2703fac213721b7ca2c1e7f2db7ba83fcbd69abdac666f6e9fd16712be620314db94f1a83fc2a0e5235632dc741d349ed6c3547)
(pk 9 30 0xcad25bcf8d4f24d4b5ce1731ab78ec6f7551c51ca7a0bf94111c6a2e219c4c59592d937a30f69459ae962511d412bee73d97e3b4a8b6dc3f56810a3ab5c263ab67844d7bb11caf2cd6444a17c21299ee7465fa54a39b4b5147d6a165d4107ce223695bf30f61f3f35aef11c6a2dd473b1477f08f097e5cb3e3b3f80b2e2e8f9c8721bd1eb1d85cfee62d51046b222562a273937a35ea0d508eca396c75ba3fd079daa95085f21490db3ac37b3fadb44a1b5b84a7f171fc2af2dc3c37a36b47c8f9f9fce4c73b35acc6e8528b234bf084b31dbeed95b90c22e301d61b52d4714b46d70e6b4e73f83f2984c885b46cf0d2839716e1bf5b4732d350a486750f244645438436cae32ccd71d96c4a3a0ea2c1a510858a9bc765dac89c592625fb2ab41ecfa554112add9775e628f1afbc5b842952cc2912b2b5b647ec92b57e1a616f46a8f96ea396e47ce23dd88d4446fe3963))
(pk 0 0 0x0))))))))))
(br 75
(br 179
(br 175
(pk 5 17 0x61231798d16f872addf7d9df02a5945f7184fdba025dbe1cbf2b83c5e46a5e907c25a611)
(br 111
(pk 8 24 0x2d994741d6227d305eb74e0a7583a9e0eb386596a6f2df5b5139cd4d35f9cec673374bc3c5b08ab4d106ae6a5ddf0287e630ee1375cf6e40ad718d8f8b60eb1a8fbcb611afbe34739799ccb4d6e1c27081545189c365de8b3f0cf596a6335e5047745b7327c7c1147d7e1ecbd5ccad7846132cb52fc3dcce24f2b81faedd2635d3b094e5e1173972240881e1d62272ef1fdc39bd5a2ef4699c6f2d52cd7d22423912da42de3364b39627cd44747f8cdd2d99)
(pk 9 34 0x8812be46eab1d4106c1a6a37425468b73191e703addd6e460f93ae1caa1b0d1666a24eb4c62ef3201e3f785aa2fb1c89bb848d26d6b872d848cb38360657655ba2c4ac735c92c2d6fb6e81d67514f0bbc44b61b5296ed16c77d9ae6f6e80cb6a249d273ae1c1ba603736933fdd4b19c650aca6f64b3d8c844ddd3a357731a557bcb4593d6c5a3b11cb87d91bf4a544784626f19a09ce5e2d99c086fc3ba11a7b996a43194283e7932cb4da44e3330e523ec647dbd2a2f6ccd402bf170e644fa74a988bd5c6ef6f73bbea588c64d8ecfbbe63697dcb205e597e4f08b999f2f35c0c747388e3397c1a9baaaf5910369314e1c363ad6572d98dbb2fde83abbc32dce278bee75b329d2017a23dd9cfacddec60efc9f1a0edc3b39a5aeea8c565a6a23497028cb5b2ace2dbec240a6341f034a91acf8bd845ade00b74bce2c26446f2db64bf7c69a4b9a95c46077cb35810d7bef3f)))
(br 171
(br 117
(pk 8 26 0xd9fb9cd7da79b1d92cddeb63b11cdb0e88ed2cb7471ad9c4b09cf0455f26f4677d89c24927934d46785814697ac684e3f57ca72f873a37ac4d39e09c67628ce22d092ef2bec25f8ec221d3271a5516ca57336ef9f711697db25851f1391a145f07848cd045de1b13965f633890eb484585f26dd8ce5f3beb11967e7cf93429aafa085b71be51f6916f2e9564b09d259213e350b949bb3b4d464bf0ce7dc399ea70889c46c5cf6e090b)
(pk 9 31 0x7367dac4ac72486ce23586d9e67b87a71947d843ad352caf8b6dd9ae2563b3df6a5925eca21cd6fb8aa96108b50298ddd8f6b2288e80f3d8433c42a0a6a2d1db28ee1d8f9c4220fb09779916f4c4d6e1f8c3db5a2f9cb26598b4977b3deb8c979f970e1d09b7e70e81a95b7d92de5beea132df26e8e9a8bdc65ded60f336cf088be626b9646424086bcf65caa855083e333e34ae1d32d3ba1784e53895bb0b1afa2a315c3e909165e522fd6ed324c5fdbea145a0e8b605197480970f9f12a21796c1a8fb08d7ce596ebf096df42f388f2fc625e6432cbd92c2b225f985265bc9632f8c2c1d177f364b2c8495f47ca2c22d67b775e04443ce8c1e9529e8230f9739a8b258ed352548ed639ded9b042af8f7a61206538ceee5b7dbb38b5a54a23be708b4540f9697e23ce7065e3da9ce711ad0f6ce19d6e9ccd8be1262060584e7b72447b244b64e73dd12bd))
(br 203
(br 111
(pk 7 28 0x2fcd22b812523d9a624a60569d25b79a6e1c5f468f9a58d34f2e138d15112b6b7318722a2b708447037548f63708ca70e4b0decea52be060fba3b3ee6378ea9dceea9721113addbe8bef95bb2e478b424d7c634ca8c34ca45b351ec65262d6b60ec5b3ecb98c666b0d06d76b71895cb66be52e749665dd23d4b2355f902b8a3ec22829a83ea5842aeee764b6e8bf6fa479af8c6893929169918d3ab)
(br 117
(pk 8 30 0x36b5ece62a58445f6f1bd8d64b508483ca0b5e6346708de768159718d3225f832dec5434a09bd96731ed4119b295f467337b655cd9d6d31189244bf3b90f3293b5777a034ccd467507e4505e968f5a5f20d39f1532c765fdc39ac7ea381fd043a1fa36ef9ce7d3147f9a7032dedd9ed6d422d078f7083f47953536d471efe752bee6236c7754d692d79f1a1f1188f488c3d9f169e98d2e54e51d841f09cf1a5c694bc71558ec449f38c4af93baa0e83a49f361639b5d567b7)
(pk 8 28 0x504cfbd8035bb460fb9ccb256cbf538b43acba6a510ce128e7edd19c3d3fe7012d5d57ae6b9258e11032714728b59cfba4963996069aae1fde14161233df7b7708955d52739f5e0fbeead359c54b3960dd25874860ab28cd8a98c762054665845ad04e2245cbe701f635213157933e34dd692d64fc0dcf6f08f58b59e8f9e83fe419616bf78b59edd9e944c35aa5bee2d43edc6f0cc7ce70a3cea72ef35df739c223a65989f87e658eb633e78b61fcc64b5b915b2bb082164b588f0eef45be1c5a3d633291d034bbc0916a0b6d55ecb8f776f9282a3ae1cb90db3f6763be54ab735c9246bee2373d68d16d7c0df64e24cc4460c474970ecfb480c9cce51639244970e32c2cb944b8730afca39f8755a120edb88f76507eefb690350a96cfd3)))
(pk 9 28 0x11b4c3acb80f98bc6d9fac9ce6f17ee83bc6c2138946a52f4bec738113fdc28e4e1916db995d4eca3b6520fc6ae329cb4045ec341023ce093a58e7167e82231685aca43c2cbb767e23fb39c3cb9296c635319ef1d6e81d3f0fd470234bef417c91e57df62428fce2d271778304afcbb67edf08fdee30113d694b0c697cd41739165a55db87ea2e365c1a2395d956e632308e3ac31a8933091f7564427c706be92c7fb819cf761881b4abe9cb9138e3749ac3a272d0354963c6a064ab9a4d6c46a2478e6daa0a9dba5de499ad471bdbbc2615578695b4d79e5c10fc8a23a7e2e446b62428977988eacaeefa345847b2ef83e3b95e8261d5dc472e45ba77dd42508e83cd625ba635bb2c148cdaf65cc684b3e5c9475ba9cd24edd50e780d5041f4ab3c51f5be4f9467e6b972fbaddaf39eb4c61204bb670e6221deef0bdeca38f64e1ad37aee3398115be71d59875771d8b6f62dd6b1da62de913819a2a63dbe178911c4af781ed6da4bbcd7ccb0eb9edf07be4cd1506c6a0197d6be015d994c88cf9e30ed9b7b87))))
(br 171
(br 35
(br 111
(br 211
(pk 8 24 0x3d85e0ebd9b43fd20f95dcc9ac82d6238ad188f2588d661dcf6460f8cdada45685336c24eb70bc49c62f0d868f3d397119909c7e0c388459f0f010bb2e5de335a8d436c27b458485c1e3b95ce2db0c7290db04fe1723c46b6c35d28ca583bd1b9f2923c74c111c568a5adb9b60d4f5d885d6e4791f1dc5403af2c44ad33fa483a8d46c476eb225591b0283611c44181e5e11f8aba388ec17373a2b095f65219d2c47f9b11e59c1b06db3f0951b3fad29652d886ceb95f5291e7946a1faaf8cd2d63f0303d46093a845a0fbaa9ab152ccfe238ebe58ad949ec9a9fcc5a203e8b8262479fc567e346b519144a5996aa156b9cfe2397fcd9751)
(pk 8 26 0x2df09b2587ff5c37d511559152d1a956d37541a3c2abb9884962f7f64be764b344cd8b56fac574967b16d4efe1b4d47347d4bf1ceea8c21069ed644ab1d135609fc0f005085199f60939e4cbc73cf80844f627399f97f5a7323739a6b797042e67f4d729822afadb9d44911cb528a291eeadbb29ecab65cf262e196d1cacf6cab7dd258b5129085165f94f0a52c8f0df565c3a1fb3edd12aaceb92cb67938f8c6358142cedf440a3a0d2f46ac2643aed74ecf84e2f3aecf8e85e228d5944b8c659ab259d45e1112097f2ccea2e0917bc9994e91567542152e6bc615659ab9966450bd8428b42b2ec9456b6511c3a0d198f8cb2b0745eb6318d44b))
(br 117
(pk 9 29 0x14b79303452979a313adc47d1c8a1b1d698d7adf489c37d43211cf954ea11732aa834e3f154124e3f814e6a7751fb10be5de62ee54e3f24eef3a8fd5622902add9f6df772c74bed4e3f0cd9ce4a5bb06a045585eabb9cd6c23e4b228917c7b5de0eafcea65afa59d7138ef9ce7034442f59d1422d7b6e9669e794bb739f7780861518ec912a86db57afd48d02116d2d649152ad413af949cc5be91d01d39c4d24e55310bbd4e0ff721731108aa01535679a22fb0b4cfc1d52ccfdce6cf11d6e8a5f9ce7675d9f032d996d1ce709de94e3a733f1d7cf0d894cf991bbc9fa9154b4b0c91b1c70488cfd6e1735f4ec765c67e6625b19c493f2dbec8c8af93d2458914b73957412b966672ff2e03e83845f348b824d19f8d9a463a37bb73112255b249ce673ac8a31eedc5f74764b097e5986cc475e94b0eb1fa8ab67c76e70b99e3)
(br 109
(pk 8 31 0x4a91444e21d79663ebf48cdc7dd1d644c4aad61f9935d388edc8a6efc727296916d98fc66ec7e2247f9bc9e5b76333361248b6d8e32b73da95954a4a2277477d8351245d262498e7e1fd2daf6738daf088d8221f9ec65cc5e5146747716bc241f9641ae9747638b84e1e5b9edaf7313d3d040cb1a594b7925296ab22a9dccae0f52bec3f316bc1efb52a3288bc243ab2267128a38e6ef270d957ce0eabe34d2c953f2dc4fc6c7025391e492a80984c66e96d2516794b8a5b9386ccf321fca9af59894196e0c496dcae7b31f286c7e62bc68c5ecb87e3d9284acdb5e041709b9d1f39c6e9ca506aca6d1f831a58808ff98e347cfdcc040cc80d4b11ad)
(pk 9 28 0x71916283a5ed2a2dfdd747348b72e57cd384e71d33e6d6923428ef585a5e1b118cbc22d692be5b0ee0984f662cfb289da6d2608ea89f9ad82d2fb31da45ea507b9f7648894081ab3669d78f76e123764782270d87fa48f1e4aa3f2cba38086de8f404dd016d67c4ee8e1ce096cdd9ebc86f8c1dcb813bbb709c02b71f8ea89bbd317348319fd2e63f64b1da3169e40564502a9cddeb67c3a52cbc64f9c366934a36e85fac360135d3eec0d709ce83c611daf1786d9f68e2bb483376a0b3e5fdb8dd9c8b4aecfb5adc3b823d2b96dbbc91036b2733e01965afe71cf4be1300d043a2f7dc5993bd75592c1126ecf2dbb17f39aafea86dd71109c7bc734ebc6ee0f55ce56e7dac7f1b34a2c49c7972b4cbee06e63f8e72dd38ae7b1d458e28b7728ca7aeed6f42df3dbe83ad2a23d12c12fe4a423ca54f8216f84df1a1cb5b74c832347d7cf029f82e138b7d53471c65ac3a12fb81b9e9b3813c7cc86774254ee63fcf))))
(br 111
(pk 9 27 0x39ce4e60ff511b8b0adcea6400573570497162ccb41da13900f9aab5f653d99cb3591247abe34424d6bb8481a99deb8b5b7cc684b069a397f8a9566d848cde9f540772e8d7aa5585160d04afca5f398a9595792c6553f52add52bcea75192cd7bbf524555a3f470a52f4c1cf32b26ac696e578b3e32c8d381ae13aaac1ca3fd4213e3492a171a2cc83a9a844560f13b75ac256ebf06b2d9f18f725b08515d663915a37b0d17551fcb808fcb667e84e265f311e523e59996caeaeb11938f6578e78fa0a75c7beaa96c965581aacdeb89dc61f8966ebae12156d70f4e7538809ae9c494e128b06a53a316a6614b298b4b59c47bddb77f1d43d95a4b6c9668e599dfb8716caf39afc3f23321a3bd9ba64c68af3c98abeae31d15c1e713fb591b2ead6519272e1c344749c4978fe1ff152df3b25a6a6ef6587ee76df56beca75fa84ee67546ca2d122fec97eb88e96ea9a4c68d132c9cfb7c685c1aa96ef80890fe5ab2ed661c00a5def90ef38496c967c696665a6a2bfb951)
(br 103
(pk 8 26 0x40a46b7799f5ed36d5c6f5d052dfa38ce645cf2675c175582fd546a311b119443aaf825a4056c1de673d647915bbcb21b6da0ad2815d546a5b23c44c73d763e97192657c646abde5e4cf93b2223d8e392be46aacf67aece8d41bea9f9d1d14114981317d70fd6c3fe61faac46813069c576b195ba29a3bbeddb4b77c6a60b984b4926b731529f1ad78932c8be385de7eaf8a3d5a095a2a956ea84a306a1410ad9fc5e796091efb8b6a0a9c5b16f4a2a3166dc67e2977c5889a4088dd1dcce34145dd971b5910bc746d08877585ebbcfc2f09323151d51e7)
(br 95
(pk 9 33 0x3748ce2e645113746ce6393f9a9c9483f465950a2c22c2572296add5df05ce0bb99d96ca70e9af505183c2a811705c3ae649791ef76b77472be6715f459b4ec6af8a241d0051a16c7ce224bd9b4fc7b2774703f7657cce0e9db08f76e282228289391bb8a4500adf3f3c9b287e1d078ec21d60be38236e0895d9157767e7970d9d7245af11f3817a0964e75de6272c96fb1971695228919df2648cd4bf1d915cfa38cb5a941c71871c86d56735055f021f93c220acb3d7d2598b25b252a8b6ed8597725273691a7b91985c1e6d096c968d3532d9f0eba3958698a8caf99db62767dd1cc6de350f67e1ff96fb2489db7dbb1d844ab0d967748a3da35b7a07c3fdd0213fa72dbf94e2d9fc767ba318f35bb2ec1ad114fc3a17077d75bb6dbb0443507ef2365917f2deb4a78d41b479ad6e8d5e580abb8353c9874ff4b0e5561967ed7b38634d258ecd4578fd40ffa91a8e8c7580b491af33906f759f2ef3775e643f64b3d0923c36ca176e916965b03c174675a7092deec5913cbee552cb2c2087f054ab2ee8e3ce7c3648becb6d28d074cb6cab5695f2f)
(br 71
(pk 8 30 0x8c42087597fcecf691f3bb32593f2ef090794ec71707fd596ee45e0bad9a7ee16d9c2e3a0af75e75105fa41e51a54bbcaafbe967c469687addf3c7cfc23d2cd805ec0e8f75b2b4a54fcf6cbb1daf52a4c46898a57c68e55ac8baa2d2880b495e2f6d4920257cf4f6e65567c5bf4e79323fad2ab22696255b4cb232c2fbb6cfe823aa2a353db84639adf38b4e623d28d5b81e5b23c1679ceb76b7961d2fdabfa9af2364beea0898a23db2c956ad111d79cb665a6a5be23d253e7c2232edcd2715bc50b88cc97787e5be9e78ce24a75b977ac89211fb8ceaf8f2fee65c46831a8b631de5a367f49ae3e0279357728956db754b2d319dd)
(pk 9 25 0x8e28bbbeb22db755ac2208f39163511aa4f4719c2236504e652bc889d73dab69c0beef8286b46f2ee56ad2594964848a2273aef12777324add52705e2eb305e3e62e8e46bb6ef86c6751414741d33a0ae716ef444091a98b6d1f23d5adde172891af47cf8cecf9655f011a5145e4f73d749c5013eec888f9baa75c64afa0a493c9b6ddf0d967742441d2db3e91e8fdedcc1be8e5595f34e35010b67e1feefe718b9d643f2acdbf1a9bbc7e0d5afdd96fabf1d80b9fa88d5e98b5b49eeeaa8246bce3d3478ac1ad7c1b23584f6fbb3e5904c6aeb847a595ce693f036dd828515f3b3496eb97f5a338eb99dd52aa0a3c8dba3b2b6d9f3f52808d2cf5a6257cb2a269312abaae65906f763fdd1ec4299d1b5e92cb275cb6dd1cecf82122b7f19c47bb732ef1db59d7323ede4d29ab39a74e12e13214c9d7cfc7))))))
(br 109
(pk 8 25 0x3481e1d2974a321b6c643601ad3aef5cfbab435338d2e45d34b172dd226b6547db6d57b15568c9fd05e339c9c24f3fbc3aa0eeda51ab4e762d371d2cd72a11c52fd2b5dcd21a47d6f8d1fd723eae504356d8e359cdd990d9fd8a9227e08cfd1f1da1585f681492655611777beca2a756be27d7915a385def1fba396faab069cecf64435e2a0d2adcd195d856e6b7f52c6f11eb0eb4f383a6edac6cc95aa0aef296b7d8a5ba281c7)
(br 114
(pk 8 25 0x74cbdd94bd26ed9d197e9529c34dd87cbbc0ebd2c8ada62e315d6ca5fe783a557b79a5fc5b5122808ffbbdd19ce3d29108f8c6c6f289692a1b2f35808bfde378bd5c6ed19bcfe512abc04b223e32fc5b410cfebe65a15b2ce177ca6a712c977844bf0e8bcc8ead04326308875adbbca3ce5f8f40b3cddb3c5946625be67c716e543ca34d5cccb42a54c6324985cbbd9e62da80e93abeb8bbd9efe6ba71e43a5e0eabdc394e1945eeadf41ab2b3cc69528874c713b2b4a3092c5e33bd3fe1)
(pk 8 27 0x11fbcc41af3be1d6447f489eef5d15d506956e31ebee5907d4e1273b776e5b17a82ddd2e722ebc5e2b34ad9cf766b5cbaa1c8d89cb28daaf33efe0d2acdddb05e17b7636cf4d51b99fc059f2dc4a55410b7cfa412af70e14b46b7505eb9f7ddf14dd91996fb6ef1964464edb4455aaf069fcab0d86a3dc2505ef32222df084b64b7aee61c551f375351d7551405a465c78e6eb8d44b714a4e8d86b46f6ed42fbb259e0f7189239c219a083e0d3f84a9cad46cfae1d9c5705e2dc754e024977cb6556bdd524d185e5a69469bb57a5b4e286cd78f21b70e2baacb872da826479d578dd0d096783a5b465770961b7318df8a879c731ea8c7b23af3748cc88d5afbb5eeae49d5b876717))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2.result
