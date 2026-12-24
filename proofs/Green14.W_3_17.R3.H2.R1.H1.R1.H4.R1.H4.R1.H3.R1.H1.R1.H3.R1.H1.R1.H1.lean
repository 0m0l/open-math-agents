import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1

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

private def cellTable : Nat := 0x40030a001530003c80075c000ccefbbd0002d8000a1dc76e0005e769d93baec1e075cf0bac789d58002e400148e9ba5000bd3a2e81d473e001130005139ae640021a0006900028392e41ca71ce5b8d000a28001c9c470e000ee709c138ae04002ee001746f9bd37ede1ce6ee0006500043372dc400130dbb6d000c936ada400392001ec6c9b1800794000b8d7b5c6c1ad80011400032002290001b352d41aa69e0003a699a5800779a468e00058689a1356d0400388cfb3c6b19d8005a19c66cd9b35000c480022c001e0cbb2c6619580033400214c9b25000b3322c819463cccb1c6e98d80069400300c5b15000bc8002d18861cc4b0d0005980012400374c1b0500035302c0400370bfafd0004d2fabe1845ee0013b000a42f2bc17a5dcc2aed000638004c9745ce000b1000402e2b8400138b7add000488001516c5ae0018c5a9692dab417259e000bb000b92cab24002da00162589612c6b016657cbaabc6315d80056400284adab5000d48000e4003d0abaad000fd8000fc00440a9aa4551518001195053caaa9d0003d29aa615852e0015a529498003294851caca8d000b88004b94450e000db0008d80018c0004a001ff0001827a9e13e4ec9fa75000fa2729c4000ec9ba6c501352829a1424cca2a65000bf8006cc000fe002150010025a964003c6000564a9292569440006600208499258008112448c93a444b92125e9013047e000dd0007923a8e11e46e000e90006a2328c4001d6000964591522e8a11a44c98a25000d18002491043e000a04390d800674001f60008c429092168410c41e00195000e38007290440e00070409018006a9003fc829fd000c7800528fc3ec7e9f4418f980034400112001be3d8f5800680f43cc7b9e5000b58001b40041e000163b8ed800808ec3ae0002c3a8e9800130e839e0003c398e51de7240035c719c43c0e11e2704001be000bf000d8800698dc36c6e9b4378d91be6c0f835c889ac570d580067c00158699a5000761a26840018a000a8338cd19e664002ae0009f000e8800108c831e001dc318c5800738c430e001b6308c1192604001c45f97c328bd1965e40026e001c02e8b98005f0b82de0013d0005316a5a0b62ce000c10000680089c004345795d0010c800828ac2ac569542c0a9800870a829e0020d000fb14a520a628e001fd000f8142500a227e001e02789d8001b89c26e00198268998002f09825c5892c2c8951764a400156001bd0003e1224809223e001c30001380039c00044459150000f8000688821c4490d000098000408420e0000f00004102400821fc428fc2307d8007b87c1ee001e7000270f23c07a1dc468ed000ec0ea3a400368398e5000c10e23808e1be0014d0007b8003fc0011c358d41b0690da3406e19e0015d0004a8001d400210318c4190610ca304001f20015e1785d8005905c16c2f8b4198591262c40027e0018b000e98000540000e00002148518000b85013e002161384d8008404c12c29895000f98007a84811e0001c118450922205410e001db00029082200420fe001cc0f83d0aa1e0560ee000c3000c30721c03a0de000850007e06a1a4001901986500069800644002dc1785c0c02d062160360ae0014f000308000d40009600041000008008b02408c12845000fc8000802007c1083c0981d04e0e02806e0019a068198006581805c1482d000b08003381404c0a8250005b8005181003e00083000d601a064003a8058150007a0120440015c0380c038050220202a00c2b80435001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x31400100000000000000000000000000000000, 0x48000e00000000000000000000000000000000) :=
(br 115
(br 162
(br 165
(br 161
(pk 9 31 0xb1cf86327d35cd066048d31aea2bd96da893bd263b08d31c31d73405123b5390f1c4f0f24ddc6d18c7693071750f34ebdd12073825a8b195e6e38e7e0643bd0daee9f49039b540d72477d163758b9ddb2c9ac6a069336a40d6a35340de6190716afa383d237a3ae51207bbc7d5d49cf8039bdb1a90c7e75e2bd72b33b91d3ff640ce732275d6e35af1f8bab6becef6fcab98bc6b382b5e5a962319cdee891fbb42e3e8da0e36a3ac66dccd0cbaaa8a66d4c453dd90ef46a7759ad869c167d07379a98d4d1ceae6dad5ee35e6dbbcb116374bbdd936665d861724c63776ee7591c4e8915eaab3188d4720f40da955655b983c23ddcd73975cb4326cd8b51ba1be801be919f556eb639d5c9ab51cbd40b37436ff14592d4c686c4f27e246d7a47d4fbbf88776d4d123726cfa87d6715b528c80b737d83d0eaf6d5ab34f87c6d50221efb63fd5235c68fa9f174b)
(br 105
(pk 6 21 0x1950df6eefb0b72029f40d6629845b481c993f5a5cff4c558ee84e1fff9945aa06dfa9e730e42e31776318fd8b77886439ddb5eda243781fffa2b7fa2c15ae8e07)
(br 177
(pk 5 23 0x6a02d74588a2a7573b606fb2c6731b85d946201dac8d6da7c1eebbd)
(pk 9 32 0x1b6e934283ccaaa3549b8bacb6634f98a9aca705ddaac630b5e2e716a1fb64235f2c6edb2580cf8deb918bbb352ed98cb97fe36cd41f649ffb05cdf1607d52eb28c65cb7b8ca736cf431771b96cf7868b3b56665fb072318cd507f59753eff49b28b6db1bc2864d5265dc72673e43594f34cebfd2c628b24ceccbeb1f5083d1ef456004c79464b65d0ac54fa2c0a77aab32ce665d62a654f8cffab43dfbd9a53d67daa84e7736b1566ba5ee3a3977889fe6bbb2edd4de539ccef4f9b55bb6891376c8d29c64eec536b1d129f259b962f5d736a8d657c76cb5ad26db454f31aa7ca7592e71c76f14ccb2eb3cc6ae2b65da72550ab316cc9566e472b974acaa3298ee8748e469bc9a5637776e2890f0652c6e6f7112eea7d279565588fee13d52aaaea536b1caa1771a7766d0bbfd6c5b16d6dbb14582a3b729d782bef7fdd55a890ee1e0b665eacde9d3ba2555de2c64d5b468eb115d651acd0cc982a2d6fcd381f0cac719ab33b08d1bdb57669772ba5c5fe9f07ab4eedb44be98a4d776de5ebb55a89638ca7cdc5d5ebac8e37299a4dff569ddb689539549e333f))))
(br 195
(br 171
(pk 9 32 0x4798ddaad41cd7bb69b53bc969369a0646ba45717a7361e2118be2b91e071b9569b7b07ed9efb2a6d4f2ae8eb3328500b9e7cf7c5d6e6d8f8faee3d9b659f3a3c8e0be47765aa32b9f8cc25ab24b39d1ecb0fc3ce37396ca7258f5bd062b9dc5f2b36f14d302c9bce2b3d8f77e6fe7c5adb12ae776ed30a342eb300befbf597198a6eb31edb9b6fa4d3b5f7bdc531bb14fab36d1cea87c02f4d8b6c456cb656461f55770729ab37b9f46fe6de8feb2b6e68beaf986a8ae71bca6958cc771de7d66cb25b14a7ad92553df5aca72aaceec512e6c0f2a25896ab9375bb1b8119ba0cad8a62beac85a718ccda96a3d03f6c1687e3f85bc4b35a53fac023fce85eacdf8ad7a7d3bd664b921efc96205efd66175cab5a6490a770fb231f90bac626d7be2b594d67d4ab295c3f3b934287eac30dc03c65292d482a23e1bdf00cd93efa5b39f2d5506b24f)
(br 177
(pk 7 17 0x176be236f58c60588aa3f9ea9978a1996b2b88f399e96b92659f9b6029313a175b9b5ec1c897fe4f269b8631624c573f4189e3700d26549da8deb18169acdaf63dd3913c5527969166a2d474276556c65a5517159f)
(pk 9 34 0x96cb1a9cef63f36ab2f65a828061aadc321c496458f3c9db1eedcabf11d615a602898a9c47c68bede1b9590c9214b6ab59017be285693660f72d5ecda82edf126d3962adcab8ad66270dca5123e495ebbbfcda7b9cede6d51277569da2b7face7cbd274ebca3ba117a15127b9dfc9ec7f54aa3df949acca4565b0f816849e18d8aab5b96c1d052ded806b31587cef2a4fbc83bd6c54d8c67d29dfe4b559ec865c9279492900ef49a6e9529cfa775592cf64227a3837ccdc36f5611b9b5ec1f6d9cd6e6d557f526e22d65a0d1e11fcf4f593c955ec9e739549e53810b4f6db54ce755bd0624ed5817295479db6f650149baffc278c46f47bb4e70eaad6416ee3dad633156f673cd7faa82a054c4f409d9a4b5687dd67b791b813f1665634fe4a47abd11fe086f331d3a621bcd66123d26dea7bfc37f7c270dab636bd966ee782de15ff8df4f7be3df5d59ef9edf402bd7a9de370541d90f7562b7768aaf48f0549d5861f9bf86bd3ba0d578a5515a5c4f3531aad61f3bca8789ae2ba8c43a23b78ac37cdeb17d24b5cf876f9b327e5429dc637f9ed562e0fd6de456865386342279f5567b8b)))
(br 185
(br 171
(pk 9 32 0x1e46dce84ff90bb53f5bc77d18a6cabd3c72587ca5f6426d13ace8dbb9f2d3edb66d0f9bd36924bdf8c5558b5271c84b129d1891eced3cbd493d0b55f496fc3e422bf908c16a79ded72f5578a018c7092493e7fa33b3e53aa70b4b74b55a6c08792dde8fc8f13fe5ecc324f3738e1f2acd3b62ad4b16ffa61026eaa23cc29f03943d2b0db5b0fe39b44e91efb5521189bcfee7594b13b758b63dc46da9f3b55a5a8dbfd189562b4f82facf25a7bb0a3485543e7593a02b39a1ec62bd4931b347e1f0075c3e922b758ae2324d52dfc87ab7c638dec3b7234b659af94c8e6c4b7d3c9d9b6b6aa4f2061fad956fa5595ca729d16edfd1bb156eca7f649de278ac77641997335a653b7e023d29d7be2b15cdbb1baa8ed64c3c64dca27c18a7294f81de2a07a69f7f572d72c4568337496589e2ad274d2d545aa7f29866ca8cb9f216dbecda1f0ecf45b2d0124e56fd54c5b227b8c2d13ca7014b006565f)
(pk 9 34 0x3d8b1db92c15362b90bfcc71729d0f8be2b75aa96ed37f94e58c0f7b15aa80307ccc55e39b8b7571d46b1d8acf61f259f4163729dd4e76a53a3d98f543e53a2b1b812aa6c988d7703f152746205eb213f0fa9fc740ca7456fb75807b60f96d3eeb17c07fa550513af741bec16f0ccdd62bab0e5361fdb81e967bc0e5479c71a9dc4e9626d00cb70aff18a4d3e53a1740dfd0fc7cf354c755f7058add6427a02bdf1c96ab3b40ffb14d3329d4f8acfb7b17d54fea3c62eb216f15f3e84e6d7da67c636c7a819db8c96834dacaa8ae2f91e4f17a370a539f49601b2cf629a55b6b2fec9109ecf2771655ca09b3582e3b0796fcb148d11b648fe0b34c098b6eb94cd3e2771dec1187c8d44ba9b1546b7f4a74f21e8abfc03226a9f84ef587e5cbdc581fd34cc034d75ca855c9d3136cf6138279f45403591ee2c3f3d18aa93c79078ec4ea7c2764c11ced5d6799a298c5ec31e31ed4ea664d8aa9e8b6f32cde40eae5126f66f2c6cb594bae4537f47eb598ebd59aaca018c64954aa1edfa9e9b1ba492d567b4d68f18eb663d58307))
(br 190
(br 171
(pk 9 32 0x223e3bb738fdf445c60e72cd08bd5ddd95c3e8724360719b1a1f0c75a2b9af5ef713c8d6fd96d7845d7844af04eb1c2bcb34ee2ba9c13bc692bb4eb163ad9f1bf3cc7683611694ee721f1b5790392a9594e67d9a08c56b5e15d28723d23c89d7934af371c6bca7d4f8b8fa37b72944963cd118ae4dd74f857919d7ab4a987c1fd30dd3e4f5b9af00fad3eb9c86c46eb27c5c236e158e476daf27cfbee73988aeef03d64579d787d067317deed316be6d69dab76fcfbc819d41c9cddeb5e1f3724ad7a9f14ca7dfc6f5ed35b8af124f6c9e68f4397bb1dcec54fadd037d290d79bdd4116b9945caceb3103972ab87ef66b95cdf8ae1baa6b5ee7b70dd35f42b1672c8d8a073dcabd723f3d8aeef02fc6b9f6f14e66b5c3924ac6731891e3f699370b16cc499a53b27654369add66779dafbdbf14b7e2ba7cef69d2e587f5f526768aff591e6b9e8b507345602950c5ee06b38d0667e4d1ea0d6326ca903468af0cd38290f0c735038766431c68a767a60f6cce6073ebaf1ccaf0e6fa81a550c0457cb0f7ef2ca6a5694073bb54c7d9ac50b9b8ce862863f57c9f3d9a52fbd4a37e3ab)
(pk 8 35 0x393931f4f9339a03fb50f15e81a2c76dc934ef1e8e476fd83d13c1edcb1776311abda2a770bacc144e90e5456fe8059f4464d86d338d0f936ea3d1ed0cc66992a35abb30f455fd7f81e621707c28ab89b6471a5313d4e4439a230f44964af3bc0f770ebc46315c808b912d39665c3d0583863d3157448fbfcffb305c2bfab60060f26db3f0fc0e43cb5c8c566ff0fcadf6e75b85c152e028f00eb63e34d4d0c7ede01c1e6a61603deda7433570b89d4abfa0bd6266eed46b3ab953699bcfc6ab715efebfd0365acd156dbafdcff14e4fcee1ee70466f44a95663e1cadd034fb2d0842df94ca95923d96c2394fa5f))
(br 174
(pk 6 25 0x1ccc14b6d83d6e7759279c66f29a509fd6e91f466831eb7e9a159bac421f16f1bb5d66f47dc729cba99caa2cbb2e07)
(br 200
(pk 9 34 0xd3a4e3725956331ce714b31ad655baceb7bd3033c743294556b353e98ea723469c3ff37fb65d4dc86e358f9a6290ff9772196cc45b948d5c69ddb6ff188536a65aac9f4aa3e4f2667b710cc351fdb9b760ff8ae56bf2de3b5561f94e7d19ff5260f9567f2a1e0acf24f3c91ef56fd35badc47ede19b1d261e12f0ca92bfd41cf9966a6953ccef2d5efac87eb657458972409fc5a68f00d65c6b90aba655769fadbac7fe98672e1c71d1e1f8ccd53e13c19b09ed1677a065592e323c2c6f260cf6c55cfa31b6c7c370cd85fe8b29ca556d3896699157d1f6136ed33716584e2d5bc4b1c8175659499a6b61fff185ce27f14cdae52ad566aa4e0faa954fc6a7a63d968edb71ef7e559ac1f314ccedd9b893b4e291b8cdfde938c1838be093f38bef283c265c93bac85fc7158dc553117d8ee9199da8b4314a3c290c866fc2377387c4f421cded331896f6c373f495ba1896efe249ff18d93b7e6f5ca7c3336a2bd03293bb5dc67d458ad6642aa97f7)
(pk 8 24 0x25edc32d47a9f3b41fad08d96984e5db35286fc4e91ae5af90efda0d652eb3b71c5ed2575a6836465d3d59732e9a6818f84e3771e33edd65bff3eea83eba843f0e8ec8f659cc3fe311e3d8fb6c53719b86f4f12771a69dd53f8fea3d3fa58f637768797b4fdbb8aca1a6b7fb4c08f7552a1e528dd25d25d81aa8cc34f5ee8a6e26b8149097272307354923316e943fba81ffe559f24ca98a2c0f2ddec0503cd5b6b9588dfc6185c18c3ea85a87e29ab86b22b0ffb1ce1e0aaafb3b95708d0673c567c0f03e1ff4c7f1ef8e385771c59c4be973883e566607)))))))
(br 106
(br 180
(br 153
(pk 9 35 0x6bc37bae9ccba21b59570c87ef967f6675bc45d739fa99741cf6ade7c3167f1c25d11458eccde8613e7948fe889e133892683657122bddce7cd8eed433dfd7c21187d735463b3a2d6b9cc152c466eb7e09bc8eadf9c17fcd3796b5114cb19dab74f8ca6963c4d742739215bfbef5229cea223b3f1cc7b919aa71552a6ff499888e930582a733783c84abc4fc3df9b9d3a9eb8625b0c53993e3bcb7e733b31c8a311f845a226f77ab7e7339ea99d865dfb2938add0c8e4249dff2606f402dfa958eb3193ab955bf016b91a454fad60e7dc31db0c10bb309e654a43749f2109a4d1cb3c8c275bbfc6084e85d11456fc53e3f229d5c45aa7688d6ffca01511d32aaacd8f8492b2786398753e477b58e53976940ea2aa3f240b09aa9632b1c42ce3ce3b2aa482dceb327b09b63e6f6461d2f85aedf0875a2ab5c9b53b456211f3771495ef9e735aca4e091a3f53cb9fb6999f85ce63813de4c69f1325cb6a1397bb6354f93f6e5287839837c963b97ab08ec6211add0603664538c31590ffc3c85e38f972aad76fca5ceb3038c915ebd3f44e72f9351cde8f)
(br 167
(br 137
(pk 8 25 0x53d56091a8909dbf291b90457bb4aa971cc48c45af6a9fd6b64ea78dc05fd0e7dcda88b456e37ff9559457ad6ff7b46ed33f2ea4ad67b9f94e375bbfe9c81c454f89b6cba5d39d08869f84a980a4cb123c3a9700b29f92a5739fb10fedc8a072f44fac056681fca9bb100f9a5a23939a9a7f0af366107a5d55340b9c07cd55a4b27ce92ffd1aba91bc33da42134b83cde3f29254edce924f04eff5b995099)
(br 113
(pk 7 25 0xd202ce82a3f5be895b987b14fe2bcec7271be881c6132e4e75794ff8e29d28cd2d3dcd28f14b54c2e622f29a0d925523c7c6bda81d6b7b457a890b1a304dec74fadf18c4c9a2d7a808dd91ec7a78df85b1d9394adc3ad13b0cb2adf6d9b9eeb706948673a01a52572700d3c326e15f436f81c27d61be558eb6611db2a9e837aa7f295296d4593adcde5f)
(pk 9 28 0xb5ca8ae539e6375eb3a220d6f52b6c6f9ae72132e816ab30de841bd538dd9d2be53caede13c7049d57c129d918ae9ade64a7263a4da6135ba8bccfccf1df911a5bf2a5888908c8ae3153fda808649e21451a426b73b544cf14ffe3bda5ad6c0b31289f8dea72f3846f26d6c0bc7aa49ad68a0e00bccbe6db3dfef7758be05d519514bb2a3c2bb3b0cca132dbdc2176207f1bbc20fdc6adc453b57f4b129c8d1903f820595cdf9bb7865146f2f80e8f1bc87da832de07b585f410365c6f278661fa8a505a9ec2f5735102cbe5be571d862aa3b2d148cab6f8b544571d82ae9d08427697aa089fe9ea37a3dc4f2abd86ab1a550f3aaa59328fb4f7fb4b87e8488c7aa52690990a5d7a3b31c2c9b6f7a9a66fa237ccaba634d36e2aaabd6b09c26272f561f2371c36a5f642c2a7b3a61f2f5867badfc8cdf8dea7d11d9bf8607f5be73646fb79ff3dd54a46a57f9bcbd291a95fe9f64edfb0b98de6863b639dcc57e680b0a2591a4a39a956c58ebd6569d514b558d04d4fa2528ab93d3c6f9313ca46417bdd2f61955eec20a9040feff08c6286a9956df1be7c9)))
(br 111
(pk 9 36 0x79184ea53cb4f7b3b34f04ae78248c5ecdc70ea37c55e0aec3ddade83c1bb5d77826abdabc3b50ae55e0583602c7515c644e5fd4df1bb44f4d3c35cae326fbdedd9ef37f9d4992535ef46a973de0a88d6836380cdcfe53c674fcafea1a8b45e95d254bbc13531682ac3ae7485f0d9dbb4dfcf2aa4af051e1bf9fd2e929866ae43fae15fd48f1949a286a7bcdf570d584d7b5f6235ded65dfb1c269b214df7ab48fb792283f7e478858d53d2e934de4603aac7ae0f9acd54cdfa247ef6ab4f7915e49b57d06a786b8ff32a9cfe49bce90857f53ca08b5852e835d09e4e10ab52eb5eb9b8fbf2495ae5b7964f74a98dc26cf7b52e56797b4b6ad4ba0c1e133491485ae4f26937e095af28f418b585485ada7edbadb07a256e22b94a8c87c5658a4c6aa265452f7fa3f2ea3cfe97b721f5144962353e67e0f69d53ecdc479f3cf7f4bb547f5a5ea4cf9bed96e962220f13f7cd74d1bbec07ff2f5701725bd5693492daff697b4f4b8f25ba1c9c6e497c16a60549e2cd37eebd4647e6ba29bf9af5753cc9ef4a7cbcfe6fdaf844befd4c9)
(br 174
(pk 8 23 0x2edbeb9cf10bdc4c7e9533ab7d247e8a21a51144e15e231bc535d1e343cb9db04660b823197a730621f55723fd334db631a3884ab7486ca715e30472471910e784eed04d44135b1f7382d3ec4951f342d2c258c233045f63a49bc65ed57275a28ac8ffe5bea29adb2383ca5f62bce0b4cdc45b71d4d0887ac5622fdadd6f96b5d56f90d975f723adda6fbba5be2b9bfb437d129f746fc216e7a6c56379709b77dc76b931c4f3dbce02cf29a5ceb3f0fd8f99c83d6e71a538b7fac8ece82c1e0e65d4b2aa23275)
(pk 9 27 0x24c8f3ca296679470e9ef2473ff5bc832b9ce93aef7d09e6e449c32e21a22d8d20eb6f8509139e10e1f9985e7da47a4885e514256df43ea2e875ae75971a574b95bf5e4fe73f5d59a7b65d3b668391396b96d6c54855c57db879a6bb44dcf6bc92e11eebd5356c5d7e4dd36704277f839246f1f510dedf646f5e76af41e4559bfc2703a69936d12b5e76bd78ad9e9aa20b3821c963ad550ed720a884aba6793274e93a922b34d6c9345ed02eb445348389207372315b83f4d30d9d7a9cab4972b0b614d23dd1a4a41a219b4f0d327535248af6b49b81d022fa8a4d36b1847a0d74bb274c434a5b0fcae5d0d7b45f03d14f54921320e4dc272420ad69a61953a927974165bf926b4ca8732a95f27f93534bbda3114c94aa8fcc448836ef9aaf95ca7c05b60a8ac13f4d6d6631afaded2dd152a219704f5edb891b3a95496daacf6dbeb3ba2bf37dc73eaea755b5d12dfbfd6e679af2efcc1aa51bb1b875ed22a9e973ce112fa6b3524bd156a6e396857497391307c39fb)))))
(br 166
(br 195
(pk 9 27 0x2d04cd2955c87a9c88f16de60e1f37b9c31f1a7f227880ee6379562774eb0087c301f280313af5eff0f83dc62d1ebdd8b728037f8e42d6571319c71223cdf0c0f0e91c0eb61e6169fc3f862754f15d57278407f64679907c6647ea0b20fa4e60d492798fe0068e63328bbe66709ae46a7b4f96c270c69fe26d5feb349a27dc951e6de1d35318bdd0d4f38bd84d7477774631f27f2b8634981d1de4b6eb078d54b2f13783535847500d5adf80fd6657afa216a3bdc8f0f85af9b8dd02cbe23a4cb192015ef186b0c891338bd99de66c8919f2c536fae54f15d959e299ec169def565b299c63247c1e357591e8a13fe99a9c14fbd7a06255c74d4badee313af3c7e3183fca39a3dd0fd3ffe24dd7f8f90c5ec9ca35512989b45d21fad063ca4f1ee24e231431fbdeacbd183ea8a3bbba7b94dea47dfa1)
(br 165
(pk 7 20 0xf6a29f40c84cafb60a2be63f2aea3fe5193149244e60c324c7eca60e79466c24c343123193e2b188fcde81beccf75dc99ee9449fbb6633ee9fdcaff49a396fa25ea0e7b8ae86fb7ff93e671d103ae9a56c6b8b53eca42b1af4e6ab21b22bfc34e55254cf30f)
(br 175
(pk 8 24 0x71c326f713c5299cae87c49cd75c307d8d658dc626ffe519dcc1e26a91db884e7167eec4d86523b2becaad171264debd944ebcaabc86c86b6f50ce1cff81b758cf8e194729321ace34abb9838041ff78e2b529827f2ba7b99c7d5655b0bb761f2f7ae199d7ab285cfef15c91c3e9a33b8d2995d8b0fcce72aef700c724d8724bd3b534ebc3beb2abc532db8a97180e1f14ffe7ae57af3393fecff3889e8807932db8e243ccfc9aceb9433d8893f9249792b81f3feb7be5ca0627bfa670fbe7743f67a3a8a1)
(pk 9 30 0x2c67e58ae44e5c4decf3d7839481e86c2b295b33cd41fc3eb01e8d60796c7c6dd9bfd40738b7bd7bcc0f33f4cb637ffbac6a2f8ffa980ee26f51ad24c23f3e3da10d2b6cf9b00e9f5af7fbfa1c87c1ac21607f12c6f9955e87260f8b7122d9ebf6557983c409cc6897f9a40e1f3cda61e24aabd2a49f22f856edbcb684c7520d4c69b0e5037cdf7ebc715b6383d3f264f16ee9747e8185ba76607b8d120debd9c35d966f997d47dfaff8d5d652e358725db3279f6b62d63b0af5bff74d01f676903bec6167293bc5713e549fca04ecf66675e4f2b367c700de759e4781d8e9f7bb09ed5a6ffccd00ecf26295982c5227e5794d0f0e62c47d9f75fd13932878cf660793ccbea932f7c9ec8408eef2f5994ce5f3c9e536e83c0ea56ff8c00d2acc0317d3ecf13af77cc9ff375ea7da124e69bd464815cff8cd2dfa55aec7614d17d7aff515b47))))
(br 158
(pk 8 24 0xba322bbe619d304e6a5c6a5d49169da3123e7c1fcf33f0aad8e3e7751cf28e33b6feae8fc62f9a5c6a7695740dd60e5d4355fb4539d3890db0f7b1384f2fbfcfafab5608270dfd1f9568209ac636a0d609fccc1ab6171ac0d61181dfd1f9055340d6bce9cf29c86cebff6598422f331cef2063fe06a993cff8653fe6cb09ee6fa0a9bea493d084f433cbd83c8f7be643239bea1cd1f14ad744b4ea909e75bbcdfc313a28a716a6e0389ca5662e1f369925819a754f27b3c0722b0a7dcef5372f8d9a3e1e5b508d143ac253121309d57c60a99bba4ca1912db0ca3c06bcfab03c886556435a9f9120e168dd2ae34304e8ddc6cd1f1ec8a2d1396b65b3c4cdfa696b1315e9b3ea6fb1debca49fe7eea4d53d1)
(br 164
(br 103
(pk 7 17 0x1cf60d4d23f1c7b4fae96dc68aa215f282604c4e8a1f838fbfe2b69a893f8badfee67ff81c56a396482645eb38f19fedc479affb4f98d31d3406cf6986f93e85c67de718f3fd58bb24dea2eb2a6c73d84cdc1f95e543ca2af596dcc68c642b6ba02972167adde4ff453ec46d3599f4633f5155c3)
(pk 9 26 0x6b84e6524e138dca702ffd065dd76396c6ecba38d1dbfce99e4b64e87e69497955acfda33c4749ddd32d8d566ebcb31bcd24c67a3b2e9fb8f6e98d619ee1967c7e659ef23765b5b9d79578e86f7d33de6f11cfec264506a8a86b77f5c4d4c633790a7de47b348af19435e8d2867b499634fa297bf6b97f44c3f679140e43ed0039a8e372ac8d7af3af1bb6b8fd6e9f2c48fa6ba238642e54b7b33fdc5a6b7f71f645158be32422335f2d727fde8dd6e9f69e5eb17b44cb2ffc37ab34d627b3821913817918dd8a2abff1304f5c9f03a3827f5e51c738bb43575eb711c13eb7b7ec30689444f66715bfb9fe7b54ac73def45abb4639a2b0474411e467b4e66ec522606e59ff6e675d657c1613d7ca04e267fa388fa6119625b7af1edf5661ffba18cf91e5ae7989c86d3b536a70413a3bed95d61f1a1303847fe638cb2bac6e79cfb704e7cb74fbd86b45141b))
(br 176
(pk 9 25 0x10997110924d4d38fe26db4f827d6cf1a624b63f17c8fff04e9321fb3fc4659dd3fe5c134bae9ed147b4719cdcbd1ec3e64dfdd3ed0b3cdfa3875373fdbf1ee7d1452b314fd788a35491f9ffb6424738d1d5ddb3cf6b3291325dc5fe32132109d9f9668499f33bfa4e8dcb100d748f23a5d8e38394b68613e98f63f5d1ec7e261be78cec9654723c9fc47bad21bf9fffd1497099573d914b62d0399fd845b0c37dc67d219a491eee909c60506671a44cb64553ae23c55e7f35c390381fc3a972c6275f337a4eb7699ec9fee9d260d984eb4d7449d08df6e3e2195e55f68671a35e635273f91e2f8fdd269d69a5c5a7defae306845890fb4f276789cdb5987c8669ed0f914dcbd0be8729127f1ec4537bfb8e0d33f9c67478165704c0a54f693a2d139274319c0364729867acc2271d668752b9c51e7b01bcb27f5291f4c54cc207b126b8868fa4795316a1af48984cf2bd2057d2983346f09a7c574979f8c74e9bfc6433ce954d1fbac8f22a91bcdc3375ab)
(br 200
(pk 0 0 0x0)
(br 172
(br 155
(pk 8 29 0xe6b307b5debdced0138efe69947c53c4d5326a976207f1877ece4fe7aebc317b0caefbceb374a89e4dc701c625eddab64602a03750c8649d60c6d649cb5edbe65db324d4e893b7399b54d24eb36ddc9da0709deaff925b212249115e89ee2675584e7c5887c76b7bad8fe42c5729309c1ef51a88c863e420723bfcfffe81f5aae7caacff5b45187b12d94e022797c921be57facc26e94337e572a6278dda0c6aeb0791d56d72b)
(br 165
(pk 8 23 0xe3f37981c451fbfbd601ffcde86f77be671a8dc637222cf9c683fb97623739bfa456fdcf743533a13aecc7bbebac4f168dcce8e6d8729b243a2187fe56a4d13c0b730e475edb6f55e7dc63191269a83042d6be4dafb87e188ebb77bf558933056a1ca19b78fe3515e93f10f575aeddd2ea5316bd62c66ae0b558a68693188d5d6f9a28eec3f21acc15a89e29b6c4e19c9cce350d8af4397045d18badce02f9ad4b6e343b33ac1c67477b0c66d8e46a6d4757ff0384f94b93d8d4de13bfdd65b2b)
(pk 9 33 0x7f8dd87e31a7cce27a382a22c73d5e19d5c031f35b8b1eec9ee701b86baacc732388cd7c719e6bd85b93d6223addec1508cfa6ae46221cebe6de2d5e5fd5ba6a54ed18b0af487ac07c7edb235ceb924e471df90e4a45753ddd91d73ee4f7fbfa018c526b13ca109f757ac2df8b4fa5f1751c8f2cfc878f2f737a1a9ca5574f71ca0ccedfa6ac45f2b00158ad67edfa0d361db72c6e716a183d8535fd5eb5d8e7d2deead81667ab16c1c0f2d89c09e2c64a9eaba4c6200ffa29a18fedd7279424691ca79cee9f353e68161e11b7487bb16fe5aeb7d8e5207f61ff0537b111c83509c23b707ae48e3f7f5ce317f81d6305bf9f77b213c8fbfdcece04ef60791ab0e7497b1aa1a4dfd1fbffddda02dec7bbbd62add89e7396385f92c5355605913c88c7b299ab8be08ffa53d0c5ff997374624775ada28f60b11b834e7ee3c9102ba94e2d63bd96c9eab382eb7fa6f11741f8fa29bd0e5)))
(pk 9 25 0x9f1177e6fe21bed2424d1f3af1581d13eb07c1c9ccebeec3e0f691594c77734dc45348dc6a32ed698260e66ed83aa94e23918ca5363356f9da0f69dd19c84cf3e1c9c1228d48f9ab7d962b3da07378c8c6030cdd3dbb6495883f9c69a0df17fa413219be5d3c6b6c1a23cdf2318203ee8d2bbc4dfdc9fe3189a6c48f9a2122bb5a66ec7b574391d8dc7e2b899eddb4724977893c02ba27914776de34c0ca5060286e99a69a115b2e5cb9004edd80def761c88bfee6370391bb052e09fbae8583ff78eec8f1587572531d54a76872ea7d6777918ed27b4d6fe78fa5d436e61758eb18e7c29914763775e78fd6f898ac2289dd21b3dbccf2100dadd8758e2b1884e9f1f81cce2313e6f5cb86c56212b8856201914d3ed1f10b3cd42b09ed96b21b71bd751c37fb59e424fdd21ac46744662cb039740a0c8e2b97d727c5f2dee9bc3a0f4a8b7d7b3e433f0e56edb00c7313c45798be6358f74799581c1e0fe6f9d5c4febf6892b99f5ea9e9a8638cfdd2f7ac42390381cbcdd631ed96b45078986fe4a11bf430c27f58ec030383db7d4c954f8f7bafa5b93c3a0f038ae5c0ed52fed3da84266e4791))))))))
(br 122
(br 126
(br 163
(pk 7 20 0xdfc95d7385b89bc4f7a9533b3ab8de2be6e6ec2d490df1d26b9b6467aa6dc5ffb18e66ae9b1681fdb1868db643763d34c2dfec8f3c9216721a279b54d96f641be375e3478d5af36a9b59a721bc369b637534f8f80fb2b716b63b32f3fc7955cdaff2c6e21cbacbc93918f7b1a282fb25b40cde599bedc3e3b4fa48eab93d89e673bcda138b)
(br 164
(pk 6 17 0x43a7c19f2cf09ae5161d7e5edf7bd6b8518c134fdd3dc65e514160d1b81be42914eb9f7760546a94e0a4c6355c9b1389ffaffc02c9f2cf3baebfc636bac8cc5bb78edf36d)
(pk 9 26 0xf98a676dad858fe2bd6e22a4de6eb36f4c06dd13c7a79874bd8664079bf23ca28cc5849ba8b32f99a60d675bb3c3b3e2ebdac4b96ba2cf38912725858e44874de76b631e8ecbd46adfc89392b102d17888a79e2c738e15d590f003378f4ed6789e07f944f1ff26c86652eb72cdae3b5e83d85d6872ae46adcba61b740cb63523a283226f304c1d37e419f3a62dd906a3983ed7e4f3b649ba44c981f4f24bcc9fbd038f437c95d3ab89a1b1c76cf592df110369c56c70eb9c76bd3ba4c37ffc284f03decc65d29ede2289ac8c6674954a9b7b516da16f0f745afca2aea11a2c537b4636d9b4deff1f3ad0c153e1da4b1c62f6a6c14371be4358d919364ff9d75912616c8cc86fb186e267393ee8b3ee1a75bcc134b9e44f16b7f240b3724c1db605f58e63a5cd9e2098eef6dd4563808ec1e738ea7cb16460b594ba4f125d6322839f6a319b42786fb1b4d651646a54bb2e9be92c8fe62b29f0c673c0f5d1f02de48ee723b0e41a0f6189d989b32e207b72f)))
(br 151
(pk 9 29 0x4fe1de2285865890ccf923f9e69e025e9de3be244ca704f9c87ed1ce6427c43b95ef63c8dcaf55bfce34652e46b8a4c7e15f7463e90ef1bf9d0e141c8e6fc6e8a888c66d73ed8275ec8e7b4018bbaa1cda87e6eb769bac1e4722bfc230a973890f0cc95622e7ba299c54f9e0c856db9cff137b4ee8923d99c4e356f26d952288b4d03776c7f7b508d91b6fc81cda9575d58a31bfcde952c5124736bda3e42278b7176ddb575bbc146bca991c22dabd4383b7dcfc3975adc46a29b50e139b56fcaf1b51b51303a548e2bf5c6d5f46fe215e6312a57ff9c674c3ab38cf37a2fa1c8e95b32cc71a8a6d42713cda070681b56e3e70b56d116f68ab36b908d8db5f57463117da8723bfc7fec5eb8c30deae62ccbda15c4630da26440bfe1fdb8f215fea99f4273b94e45916b5de9b5ceff450da44266ba2dd0dc8d29c2718dfe6d437b773fd916321a35c8ca8951ecc80e7d580dbafb4717)
(br 121
(pk 8 21 0x37f240b4b81fe437ad1e55ff693e8e4f8ed49226d71bf9366e83ef275acfb5fe0f6badc8ff61bbefa4f6bc9e9e47b08dd0573bd5847a0b92d8dfed7171764a2426d73b5598a0a3d899c7256e2b9e4f4b7172488fb40a671f02a1732ff03eadc6646ae71fa4b14f63199dbf0fbedfe0bb9fcba61c0b130fec396b91dfeb70cd1209bedaeb76d59e0f4b8c66d55ab4f68759ed8ba3e61e90556e73879d2a719dbc7a64e760f852ed97ab9d226971bd0d5355accbcfb058b)
(br 111
(br 161
(pk 8 28 0xda6efa13bac23c60fefce38b628a9d5a2bd4870f3ec6f87589561f013f3ec636983d0854c69d14af1d593a4af5e7d0af3d0cdd785787edc372356eda8f2f518cd39bfec9e5d8196b0fa4e78e387b3117890ef54962b883cc9f6326a66d574abb8888fc232c5a6ba8c6b3bd02e328a0f713efc899f336a6a6f50105adc390cd7acf558f46a0f09b4d03712aecc676cc50dc9fc3ef50f55b686edf991149d1b4fc6d13863875d5b66dc59d4c65b6b31fbac1ed318d37e43277bcb6c6aee2adc68b6d0131a3f5d4daea7713ad)
(br 171
(pk 8 20 0x8c5688d1411fb4aaf7af4d6b306faefa15db46fc2a1cde676b9b404c6e286d22c5ba81f6d3ebcba4c61fac9bcfb4543ded937b0a9ed8db6177189ebd67404162f455f2423598eaeb612bb9cdaf7cc8de67e283c7a451bc5c9bad132f43df21b8fa6b4a83f3f9eff8215d852b37ce7326f064dc26c219bd7a4a9ae4807d5c9fec99f4f6d81efabb1a0df9b116b9dad5efb1afb33271b866f26d03f8887d91b3a27b15b18aea99794f35f8de46432f6914750be13dfe74fe022233e395b0359ab)
(pk 8 37 0x1c6f2b945866fb19457f9d6ee6bb6a62bdb24ffb70df09d356c9c0f3d3c90f4efc6aa784e29db8c815ad7ccdaea6d37b435e755cbec7c1beda8da4f494337ab9535584cbc02a236b8d5a6b91f5b84f6c42fbbd115d6330e0bd0cb82635e2190d7c83ee7ad59098538c2f5b8caeb7a0aab594943d98d72f0bda6320f1f63af5b60af69ae263d3dfe26743a5dbc1b8fc8d09de41fe3338c9dd6e13454bbfd7ae2ab5caccdf0338af457611eb8c8a8b116acad118c6ff5b9c61c32c9d7ad7491af2f4a85ee95e9dee342206847c5ee4e179e9a73bd6e1f71b390e4559b6c938466d5751ea9e2ba48c68b3bdfeb70f93c29baccebd235c54f09bee786309aad2a92b7378cf457707abd457d438ed75997917)))
(br 161
(br 101
(pk 8 33 0x3e53f222f9963234ebd2eb58063f7583c4f0afbaab378c618e23455eb7e79373c87ad6ab1b5319bfed036780fa6f5e131f3315161c3d8b75891a06daf521c8f6622a1c877d0fed81f1ab9fcb152eb2ab115886dc52f88a37499f59eab2342bdd4b8a7b599e0e1ae997556da3bfd78331eaae6f8edb2f51703ff60fa288a6d8aab07a114e496d55b7ee9639dc49f95d4dc7d130ef7ddb22c1766b40709f1)
(pk 9 25 0x6371c0e4685c265389e1f2f75cda0222889f7afc6113e9a72101369b962791e99ca70171bcc647df1fa8da87f7e1abbe89f5a098e9d8b7b7e459e472f41a161196300c7b5730f9bc5ad991d0eb127da98263a19114deb4e33cc5d2512763af40e19bc135367445f42284076d10d9bf873eacd5a6a611370bb3a6ff1ed8823765c23593e8af3ae0ba5e2e48229a733fd88dc464266a67990d90bd4592e94fb5cde3f338be79bac23741ee2191d37fb6132b41ee27a43868db1645d921c52eb4cf222acc2e6d67927ab6c6fa4d996b8ab371d39ec80ee7bd39c34457780b7e628e6ad37054addfac90b5e4807bd114f5a61f4da48362c370afab05b7eb2b3fb17be402b2161d4daea319b5258ad71de7a1f0ddce1a3bf7edbb71f79145d0efb6c6ab1bf186fcf3af36a818fd75e78e1))
(pk 9 28 0x1f8f58526272cf17c8b6e73a2d6a17fbb7f8212fb723a1c444f3b9bfc9f766308fc4f17dc64543d633d93afe60dfd340c79fb7d6d98a2fad1141c426f595988afadb03a543c7cd1429ce0eb29ac623242f7d36eb1530d31f8b995703046ad7d2cd98a72d53c3e9ce6e35ee72401ffcc93eb885d65d36e710f5f4b3ce2d1bb0a965ce1e1b98d2be62854fa3d169bdde1eeb9efbef4dac8aef68ddb6326b6d0f6af8c81bddd88b47ae9179cedbbf2482a029375ab52ef99b464f7eadb1837f29ac65ef8dd82a2bbacb53617efccfe277ca80ec54da6c405c422e3fb457594b909d7ef8cb5ef410f265ece0a9dd66b701e5c7e6d7592e8a63d694f421bb8c7c45472d62e19db6074ba2b5cdfe445588f20d2c4bd0e73d695a150bb885f2e23b798ada713789c9093e2ad795b9785fee3695e58b7e69d033bcd3b336d1daee99531c8ac8da8749b3df35b914233ca1da6119bd6237fd99c3d2dc341e9756979e45a79671ecdf3ef6c7be7bad256fc4fb13279ddd))))))
(br 98
(br 126
(br 117
(pk 9 29 0x353abb0ccc93b920c0601e6bb5995f50c8423450cd980d78fe06db85eb7769442a0ffe6baad665072bfd634e8265e833eb1fced49cf9448a8e29c87fd64cd1ceb2dd89ac2a9434237ad5f02bad0d80e768a76b1fd662e3bd0dbc5903a2b3c0b45660ab1fced9710d85159dbcfcd545037397cc3fb91099499f4cb3e77b6c030543add3321d9c2f473c19703933c72986feb3ae0c7e0d8aa2bdee921894c6a46a2a7c15378cb9caea1198d11618081b1facdec3b0bcfc2f474195fd32cd9e0190da6f5ea522b5cafa0754d7db491ddd57b3ac5c2f133e88ace550a68a0fe44dca6787e070a2d68b9493b3173e6b7650e689948ec79704dee0a0302b24531d794bc17f27be998509959c13862beca3f1e7440333a4b5c1a476ff6875997f4ee53a8a7681b5d4c253379641c6359bc9f50c4597115ec99db8174c7b99793cc62c74b86a07793da295f8708baeb11bc0a27ed1176c8419ff59ba98ead349bda8d7ae50eeb052cdd7e4267fccc42de37fb40e972f5b)
(br 61
(br 180
(pk 9 34 0x5226d38d7d3c8e47f61fdd29b669eb6836743d2f965143b3508c4eabe49c299d5bf15d3e1c42dcdeaa7013299ef6358ae09abf358a7cd5929cfc7572db8e1ade09748a5b5be382118c4d6ec6b49b4c57929c48a9a9f7ccbb55bf15f094f4688a352149595369b124e7bd3315fda109a706b3a5d522bd0ea29336ec392282966aab39639edca16cff8a660439ff8c66ddacd0e3f056af1d52523594048d8813a7a67ae5504d59cb4d6e0e01f882a3517ce36e05a4e09a115c3723cd60d4cc8f6f34d6e92b1dea2b8f5bf4fe1abb48f0698d15f9980a0ca51d4f7d3c13d7e710acc0eba478e75446c4abebc264981f8a6dafe42d1087b669ef04de47c30e68487c5ed7a91e79d71be1c8a21ca5d598c62671999a6a24749b3ea87885a643ca1cbe6b92ca28b76b21b7a7c426a5df2474cc69dd0797)
(pk 9 31 0xdc23f974ea19e69e47f39b2729c64ee6670ea6f34caf2632ad93fdee04ecbcb8ae851a9c67c1e3da16dc5906cfb0e7ba6c56c49a8f9429d702ed3c9362f28e03f7a7f19d558e31bfc9fe18be7cca75b26b4243dd4b83c139f3e95789c50f6e1b9ed2ee25344b3f6837a7b3aff3981f28ce379a2b80a2a9c4cce7b17c1eba977113fd5f55e42b626d49b1bef6aea931567f319bd34073b1141fce1d67c48df788a6e47cd894c538dc0e22f923f88af2c29f7121554d6d5e020b3cfa91e939fc377a9de2d65430391e02c71570ffbc4579970dc395bb8b281dcccbed0e61335e3d053fe0642f69a4655dabd4ac6c5938eaf76d8c7377e0c754bb44f68788f9e1fed9465c734fe275ce377aa1433cdbbfcb215c4f6e5d300e6dbdace7b24e09efdeee71d6691a038103cc67704f5ca7bda178609a905e5c4d4d604dea515e9b18c1e3cca5644c13e77a9c42c6f2fa1d52a81614631baddfd07a1c05aeb733))
(br 89
(pk 9 29 0x5378b6134325eecfe18e7c7ba3f927ccb2e8a43b2bda455d47e170543fa0c1a05f2765adcf37498fe5b797b4f765319167f02a1fca9c94d322badf422a0f28cecfc394e1dab1fc04bb0c875b20d8d1761c8745f24b9bc26830a43914af1bcb67b7919c96c5333e94eeec57dd4db0529ceed2f94466e0284c13ba6e3cd5751b15165229e415966aaac90e34f940e631a7ff0dd0fe27fcaf2d3339dcfaaa1b84d3335eb77b4aba8bdc720da7994150e21b7d0f14f452d9940f2e0a7b5d16d7569a481ea8face4cded675bcba0f55057b427e54955e41e6f21fb48e3df296de669494f84c5ed13a468a68769b9c0a13ba83674053e371db2507a49550e0e2db4c396f01f54467b6cd445bff1444d140730e9d91a9bad332d975165c5daa611cbffc8161a7bad309f97b4b3546373a6f2ebdaa88c4deb20bc2ca7690e6f0c0b23bd564de0d5165b72f)
(br 75
(br 180
(pk 8 23 0x2ec96c8ede4f795f37a18af9af3d67d458e999344c93234d3909ef678884b3748f63967c110a3a667165130166d511fe18067f328a742ba9a13554fe1e0791fc8df6fc47046b69ec9e66f63a91ea53814b454e1a9f2e5953dcc8e3b21898e755261af526f15f9adfc906b089787711ceab091c5bb727c35aa4211adf4c2de9a7dce1330c387875eb6141379ff1de888fd629ef592de59c92426a2a721c88f457910e4dd34c1eee5118e149892ed69b7846a4dbc5f2d8b48a71f2f307e87c46f1399846f1eb114840be4d41cacd45d6976990a4aea3869d4e874ecff2535891857cdca493bacde434f1a248c789159525db)
(br 125
(pk 7 21 0x50cd57f85fa207b3cfe026384dccaa1a7d55ca76d869ccc391a63a7f1cd9d0ccf137de3191ae349a133380e504c9187b5b0996b0b82b29cf34aa5793fcd9f78fb93469c0aca7f03fd50c6f944abaea717318c8d5bb29ffb677238e40f6175b9d35a184cb66e97)
(pk 9 26 0xab741e27e1ceece33d137a68dc430328be946c91a7bedadc2e1883d3ea29ac281e2a97eee50ce3fdf897dfe533f9cdfbd96f754453aee46a28fa46bfdceb7714faea865d05f3d638a3c876db28296c1eba31aa8aec9f7e55a7a6ce77686f80d9efbff521b7e76d9248d3c9e235e7bcf30b4bfbf53c6f3d614dbd4e26f3fcd7acc1ece59169bd854f39db10b9bfe71a70218eecfe71371ccf506c9fc9fe4efc9bc9c0668f6473fbcfd663f91e39d761d035518f7e427391775a6fc88d0d79a759f76cf3bb6cdaaea319b7fe0555cb639879fea443d57b03fd4844fa971a26b76cf513bb6c63b229ca3fecbd5ce8655f73d7c9bc6f89f8737d33264e15ff5078e79d3bc5b34ff538a73b17557e9e1d9edea450799c14e346555ef0d4aec70f64706ec94f14e679a653194982ebc7f829bd0c63238366d95cf7c914e6e036055362ed3dfd48b3e18cff18f0d60f24fde3736dcf7e05207bf0bf913)))
(br 97
(pk 0 0 0x0)
(br 92
(pk 6 22 0x32c38bd265aa069ace79fc399af24639e3a8994c63994e7a0e41b1348c9fc7babc4cd8547fc63a50eed5f87370bc286bceadb7bb27)
(pk 9 26 0xe1307b3a422c617d59394ee26714cf6e980aa9ea5eb6201861ef868f0eb4a211095fa4e91797c87e083dee61dab4d6e2f64e2b9ba1b3af574b9d8b6860f833d5cec9c75714375cd85d7bd4f41bac8e9f039c5ea29cdcef131ebcc09bcca71edac06c7647c98f7ca859d610929ebdec2f567535cd8f7bcb86d358d4f654de0a6c7a73239269e49b626549c3a9da8be9ce0983ccc9fc3d7bcdb13516733a123731b9de47a661da8e74f27f094f938e6a51af178ef3ae390699bd5240e79d337b5826bc99c948492d57af1f5a464cdde436679c68b99f663cc3b9c27b61e6ef0a1af557bacc152555dcc1705657686755c6535ee26764e49d3faccb5edbbb3eb98ca6bf6727abd2312774e9ebabc2177bcb672ce8f56c5abc752a6c7f706c55c5b447b535e99b57a4a54cfa3bf6c1755c8d4fea2318eac729c6f8778de2996dc36eb7995349545f56b1531aff516e9e99a0cf279bd73a3eb1a539eb84f74221a537294d78e7fed5e3d79a6b4182af043995f9d3de9b616d91a538c6b32cfdcb33a8f321514194ea51d5332a66e266e639829b8c6538df2f57c11f08d4a7bcf29ecce3d499450b1c0cd)))))))
(br 111
(br 155
(pk 9 24 0xb6a29b5cdaeea2f667229e7dd38267ff977ac2f3506a5e2ea49f5c454e4de1e84026e0679eeb38221ff768223fa1e357597bfd16b923fdad9f6e10978062d6e9f801ff9dbc4b59afd63f613b46a1f8d65cdee3ee355e6d8fe8c928b3cb5dd2d4938068a1825b889c6fb9d65f7493bfc846a75f119c03d21e379b826e0801dd4506d6d6db75ffae8d59d1bbfb47ec17bdfac76e7b6d0336ce08757be7a48d6cc0324e7db788aee5d5a9774cb3b765a3418258cbc1f6b454de588fc2f45099666be45d599bedc35454b87ffe3bb04a3a62e3ec2e2335c4cee5269ccf59891a5cb66a6e2131fa497a6b35c7a77a4d904cb2d7ba3f2224e2c62716455d6b5982c3e4287be425e0af79a22b24cc08848a0a0f69ad6019bd454f4feb7d71f47e76948be486d6dfec22ee1b9375dee2f7ded9939d3349aed517de0f2935ddf960bcfd2e137d94c582999d9b4f0d5f5c7b3f88d653cb4ceb79ee84031b889840853f994f5e5)
(br 165
(br 179
(pk 6 20 0x653fd9cd3e7ac8919af4f2f2d4026e6549d3f85fb6eb00bb5ebb799f262cd83efb8cd70a18dff54dff93df32197b)
(pk 9 25 0x11a33fdfd5c3f3dbb87ece00bbbac668945823efbbb308beae7be7791a172d57559bb955ee7e19fd5f28c35c5b046723dcffc8cbd23afdfd5dbf1eed9d7fe7ab80b277fb7f649a025e3bb3dd548535a7f7123eaeca9b2459eda8b2a4b8dbf2da6eb8d719c89a7e0ce68fdb3cff2f0fc5eed3ed1a21ce80d8f7d5c51e38e1f8c406493275ed87ea3151ed6c77f2de7935c15797be9324a6f11a96d156f31ec850b56bd7c9cf7808d7f7c5d44baf586efe66ae29a6b638c9af2434e6375cb5817cc7677b86cf7a6b58883b97fbad46b674762d7cdc3684e970dad67bc04886300a1350bc06c66246325277866a888d38c8127fab63d92d6015b2d6a59d249390b4cbad066f6385f5635e267404f7b9e68aa0b6bc9036831bb1d40443f9abafcd3cdb1727e35178c9afd6436f275fdb6c77172d83392138344fb7b6f013dec9b8d578067042fd718db68b5524e436ab155570bc1ad94fa77ff8c6beb7765a885754e5dd8ba8c645d759a2bd655771140655990bd6c2fe200f6ce245599634542fb855c7ecf3bffcd719aa96a1d6ad9499b55e4d85a25c8bd33597155a89b8925e0be4f725))
(br 125
(pk 8 20 0x1a66a36c096cde6a671eb1db65b9a33b2b1c9b5688aa6b4f11e2178ff5c67993d52f19d5414fd14ff770d4359ae1b1b89d29d3bb5c5c4383c45035bbec140322b6f8a3446fcc38aa9a893c5b7e9a47f82c27836b1b993da85e6a371234d6db7f5ee46ad6f98cb8f588b2e67eda6c6a53446318a2c8aeb33fdc674698d1bfed6e3383cb7e2ddc2c788c9f85ce2ab188643d8efb3badc53458d4328a6356cf043f2b917b)
(br 175
(pk 9 24 0x1de1af2adf515297d99d030cd12467f9e90b075d155adb6f9a5c649fde5a71a9efc99e5f4588a6aabafebe6609ddb6b63fe0601bad359f5848d195d4ba92ad1103aaab88d7fbdffb0c954d7893fa067fb53043faa83597e78c1a2ce09cad7fef98c944d50f497476996baaadcee3f035bac5c2f2d62be0f5d00e1c648793e4623533bf89e5b540c0bd624c38b9ddfd8578296a705f667a2426e2cb88eafb2f295d23c03103522faa23c29545c0be782ec10571adb046cf97ca559733486cf37464ab2346652a274d511bf67488dec5b05c6a32eb6dadd6b6bbfcd775a12ab3b3cf2fab1b882be1d55f6937b19d199ef35e7f1d4fb3ae1da716df6eb0baa67dbd5dda6bc1acb8d96524385d5595fecf33b34f7acb5f1c5592b2beced2a6cb295bee32ae0ceac09eaed730d79d22495577e072f66fdd8a56c66a82f96599adb61acd3efc9f76b0b6b5b6c67ae5949019266c4ff4217c94f279bacb7fb8b4e49931350e796beb33d0efa14dd3efbf4f35714f5c46b454032d909a99ff6b7101782930a662f99ebfdf4d66bb39c40de38f664b76d9dc7eff6b85e8d6783337b3842f3ffdf2ed92cbeb3c859487927b97f7)
(br 180
(br 159
(pk 7 23 0xd70b1ba73f1cf382aa6ae0b5b8fd3fb3f485b1d7a7ec55e9351906ab6aa1f8d56fd22d4d8ae93195d4274ff9542893ba8308dfe9705214d6d9773d6e61e3ee0e47bdacb11aaabed2507a6ebf58bae39ea7adc577fbacb60afb24633db7752e355b8c9b8ceb58cacd846e16dd30e7b9fe606ed5ee464160adb7f96bd37890c9)
(pk 9 30 0x35c75ae4c26fe235078afaa54c0cf3db63f355e6346a3ab3cd0f7c9492f4b6d4f2a67a5987243ad692b26f0e5abc6a5796775304156eff29eeb37fba8cfe0675575235b6777f9b5598d5d7f6749d3c414c1595d4ab723f7f8d4d333bfd661e1d7acebcaa2a4e969cba0df3ef8bad15237dd4486ceeb7191f9c74dfe3507983938ce33cd0634626f298edf7eb03d9cb67b9feb8debb36234cff31fe7e656d5f323545eee2bb64b22d9eb55e7f9da59ca646345b32cd234653b56d4d4f7654d7f8fd9ee2ab2509eb392cb7e18df04f509c60def816c2cec719cb414919356524b703e8bad6b1dad88ae32c23532fda1053710d92521bb269c9bd724eaf33ca9acc48dd2a2ffbaaf30f3918deb1f9d66abccf0afd6c6a117327e91977e66af6f2bc646eba91afebadee0a704392c5b6d37fadd66baaf3790da7f0aed57888ffdf1560b6ba69db74eb0a75fb9efb7bfc7e934e49bc4a79a71d93fcd674de52d5eb33898d928f1aaf31ab6213597))
(pk 7 25 0x5588f877b4bb8c3d16b76b581b6fc7eb77b4b95c971718d946fff3c9a9c5941586a9562a5b1242cf62d4ba2af276b7e551bf365b8fced794234e198d4ef05453010365d74ead8b2700ced418efdf86f8dec8f6a2350fd09da8ac582eabd64bb2b7e777f88feb1aa4c156e55dce8aa2fdf0339a5955ab4bbfd4f37b9ce7f255fbe370f))))))
(br 117
(br 151
(pk 8 24 0xb5b0a06fe85db7e47e8a229dfec9b7551550ff8cf667a888a15541cde423ffed44750133eaacc07b2110cc280fb65953898173f288981c07b2875506ccf5529cf77b4b962b337bfc84a6610584ce706d361edd43bf09da13e930cd88ef9a1ef82421e9a86621a780a35782ef0d0f78c7b02833276103909da09bbc29a9c7b64c90fce42b755cbadfd03d171a9c8062dd8fc760a177b8f72eb76dbc962c7d30d4352eb6ecf438280ae5ed19b2f20a81df6c737a6a5c265e1f9d4e1dfeb76d9e6d7052c5721a9dded3a9993da2bfa3db78bcd735f14e66f1bb117ccf6749af00caa64afa0c0b644c098534efe8bdf6a7aa89c8aeb705ac8cbc12be7700bddd43d6b9d253058c95f41f59af2f33)
(br 161
(pk 7 29 0x19f231806b7cdaa07eeba94eb5e608af01188466f054448d67add336d84cf23c9deef546a553b3bb55cdaad796a9a4ddb5b8654a69cfa53b6cc1015be78e3f3f64d33a343b17076eedb13450b57701110a7540d8466f5d47f4449a3d984cc535aca585828a1375a7d75070f75ad6edb47f27751d3)
(pk 9 26 0x6511499dc2feb190118dc292b93bd081c3eba9a4e6898761a7b5845c7709a29ed613f3da67610191cff36cee52261422ff84c7e213b777f619099dc49dbc1504cfc034b887ec933b49b319b58f526f9962973dedb5cb1d94de07117f46a9f339862a0a0a80693a6228ee1c999e485eebab39152abf288f6433cd651a52d499ff935fb81765e514451e7e55f33c3fff18da617a15d4f5e67f72be74f93adbd27028067483aea2727957c166f22aca8e9b590fc8aca8445b7cc8f25a0b586d56f7cde679158751672910d9014cecc239159c7b99426fe37c8ef3581cebc2399538a73af76ee9449c62457dd4f4d8fdbe7f01b00a288aa70b6cf1c3380c7e7fa666736ec261f978dbb8719f3c06b93450bd44648e2233bbc0509453fce432136385d44b967ba88a42cf4f91c9fffd564d88662a22998ddaafdcb4ff071de023d26784c72d7b51e74f0bc8ac394a3754d851de49c446ec3b56382bd9fa503f238231bfc330bc6fa9cb343bbb514db9caba9405eaef55e222d1ef1cd137fde4aaf1f85d44436f28e0cc15792d05698d4b10360b9132c54f76991c2bd09788ae5216672babfa6f79058bface933d9885d6baa4c7353a4acde58a2653c4e6c9dd5)))
(br 105
(br 116
(pk 8 20 0x57c7bdf8a7c508eb9efe49fec993e741379027a9959dc4e204a9ac9af4f37f9382725aa15f634fab2db52b3ac9fd5c676b9f42eb2539154f017abb3aa4ca3bb0bdfa9e77ad88a54ec9f1d36ff22acb3cf654fd4f7170df477ea7a4af575993fe292314a041da82dc567285ced14db10363224653a4e7a92fbf3df3a49ca9a4a0cc5ca7066ced3e68049ab0d9ef6e2bf938cd4a64f8e5233efc49d1557294c76537dade5c449caf12333b34247267aa6927321e693a1b38addbf55cd79b0a14eef34ec9d6c4ed14dbf0cc37c9fc5deaece888440993aae5249fef)
(br 87
(pk 0 0 0x0)
(br 101
(pk 8 23 0x24c0e04e9e52f5aaeec673bd35b29ddfee6652fb6d6e174b80624e246f505f54a7e577735b67d7ab8dd6e55c54bbca28abc5b67d796f2ab28ce1615fca3944cf66557be07d75bc9b3db67718c622999dc4b17da8acda63f37845f354456dacd544cc5d74b90bd8a48728dba2a4cce7b02a26170cf0f5417b59cf9087f3fd1fb5defb1a79470bdef84cf3ce955e58a5f16b6d8f795f9a9737a8b7e5e4d3f3eadf89e4b13784d94e9d3e9de730666bd362376fd9d2bdd)
(pk 9 23 0x6f0deaf859f6b191564536fc73220cbde7e5d25066ed41b11871cb4c60d290acdee46e28b11129de5bf297aeb9e48a1b916dacb15bf510394ee2265a737a81b11b9da17b9c21fa462c7ec8fa3c449d97da472a8bc6e7788cce80dbabb1a5117cd61945ff6b59f5d5d147bfd8ddb660828eaf6b18c47cf3e8cc452abedbdef073f72351419be98d378c60310e37d53abf12380664ea28a17fb46f261b9cc01bde1b90855ed1e9aaf7a91388cf905fc53e93238c9d089fbe217762f288bc4414c6b88988557146e556f55bb4bbda139f3bf19de264efbf04fb45216382ff04fa731b88cd7f68b763c1cecd6716ae1b99fc8d5de67949457c26a5ce9f4f364e5a717782d4d99d362e33e8dc48f2793388dd4f058547bc7d2cd084cabc4f7f2246f6b1d6b091fab9ae16304c6af9f6a71ef931998a9292579925691829eee618e95939de304637b8cf7e7b431899098d17b2753ccafa7aafce8939e91ba7b83909be853931de7d49dbf15f426fcb41324ece1f91288c1877ab7e1946bed4bc47bc8d53813fb51499bbdcd))))
(br 99
(br 151
(pk 8 26 0x1e4f20737213797476a17d97aa9eaeb130760f2f3fcd4376f08c35f73bc042ff518ef3f686ab106bfe8a4d7afcc2f03d511e2557918d2f0de5e0ff6f8263885a742ba01b1cdfae7b7ec2e34fc59382a34e79373b0ae48cf396aa03bbcd72217bfc4c0542dcc079a7a8df37e74f04c45f27dfb5eef9826defa0ddbf14db68ab75118c1eb3699bd55ec06ff589f19bf18d2f0faf3f6adceef3363cc0b8aa9e9a15e0d9566c4c20ef04af8c62f069c66c0758c7b37a16fc7d2999)
(br 116
(pk 8 26 0x3272344dae4503f8d45aab73d83c6f4211f69ddcf96fe67f068cb3ff487f7d5330b3237bddeae907a9ec2ce8d7a4b347b86f8e41a69c636db3d3e9a777d292a1ac6149d54eedfee2b7f74365d49fdedf77907b8d027d2aab35bbda7b1da141b46c4ba55132129d7933cc9da5d5ecee3122bdeac3201da7ab38d1a7ca1d493a0dae7d4cd3ea20761ad4a37ccb34ca8a2e13fa66e201f48abd5688285d93aea64e3afb9efabcbabe835570d79aeef538e2cef2eb7be7bd5877fa927054d1be4fe441a7b24627c169c83dee4369283934e220aa6dabca7019dd9d5e77e3bb2948cc106a4a7691a176790d9c6acd3eb76d86f83cb755dd287f)
(br 161
(pk 7 20 0xf27a858d5e6991d864f3358fe58b4c1b6b8620599dfb1d35ced46ec230eed67da35447a02eb17c85c58e19ba530af2ae79dd6e23eeb6c85442ede07911c59cb5a6d447a57c633e995bb6c454685c6723537ec466667a8aa839b62bc33660f5113)
(br 166
(pk 8 22 0x64f36f02d4af98ddb3bdf1154a3ccc94e530dd811e0ccc64929a86bc73eed9c9fcea4cdde69d015fe31e538994cca7a79ef8cc184797a1d9e65ff43f8e9e2a56b8f4ce75f573432ab0d19c2fa7bdcef559da6c8ccd06f9b5def80a7c7643349a8a19fe9dcf991e9b01339dee9d292d583562190cfebdeef99eaef9a2b85f8e713b3adbc87d7f23fc8a9fc223cc6698cba4ceb5e457fa0d962afeb57bec4d453b30869755a877560e1ff941e55cca220f35ef8b53a82a3ade6f55982fb935de4ff4455d3f8bd938ea92a1fc35f561d5e6b38344cc7294de036ef6b9af255d4291e5670e395ce6632979959c653358c6fb0d8750f9a538af83fa446b5be1d4762bd4a4fffe775d4a769f763999d3f9ded30115c755be151bee3)
(pk 8 24 0x73bb29949fe6c65a60a55bee1cef0c8b9e62bbd78b1c172f9ea2f3bc5f427b75cd70a806b7e7a1daeeb039d91e197d85c03056bbfa33a1451bc5e1de79a740a6e4dab26eb85e8a77899e091013679a4200f11e69a8403f7c0e21cc8b8281709abe0729c7ac9cf782e7c32c3e41d4bcdd84df7c0e0283b58be6f5b82bed157ef95c010981d0f34dbf2017bda669f5c57def8ae6bcfbbc3b8c82bdc23719dfe433351e53cce0743b0937c8cbe68a0cf3e5e073c17315cfa173bc6f0bc732f5adc1566db2f3bc1e3cfcaac6f7bcfa3ce6c4d3d733827ef9a60e8704c5bb1b6be2378b9d92521dee22fb486688f4da23c97a69d8ce1a0ecddde5ac848a9f13df88dd)))))
(br 96
(br 171
(br 210
(pk 8 30 0x3e8ca5a731b88d3c7bcf419f826f29e64f7d1e0cf898bbf3d9256fc37c6e32a7e747bcf6ceb0b7ee2f7e6c3b3da4a6f214d882cfa7bd2ec23bca7e750e9f6105fbe3218dcea3de09eae1bf36e91be4e0cf8c834db3d72eba7a5d254d633f3628e6de399889cbc16fd843b1b8598eef31f3a4205b573acb4cea3c47bd9253bcf4f078c18e9ecf7d84658c033534bb8bc130a3cd67205d5bb4fa6b4d9c4efdf57ccea4a58ca9b14d234ba9ef6a0ce3f25bd71d2f984fdf0eaf34f9edc444e28f3de150357c34ff7c153e1be2bdae7bff653e4c933d3db8ce36542c76281)
(pk 9 35 0x19f2acc7e133acaf023b1efa78159b24c8a77bec5784d4b8e7dbda7dfbe3f2d8f7b2899d62e659f19c8ef046258b8c7e323d7591a31b2a7defc38f7cd88065cf20e14dec13650e4aba6d856ad579947d91484b501cae905b0727015371235585db6130beea19b48c5d4c765c9cde64f66c118ea56091c86d75194f8ffe623cd93fef9efa4e3d09aadd63995feae5cba5ed190ba06b5e474fb6c3333c5eca5adbcca0d601bec631fa7c86c8eb5edb23433875982bd9ddbb37b15569f3ee78de8d7f48eb9876da06237ec1987263598650865ec2f234646ef5e1c8642cc7e25885fc9dd8cad9570851d3e231973d14871dea51e94c392aeb5329140e172d5b6a247f6b042d728091a073dbcacfacdb11f458e28e57cc65d69f212f1829f9740c0e7b3ac5c5afd96eea178c61c8ca6dd6929de474f806b2becc2beac86d6bc336d89abe3d96a4791329d492864b5873146677a0655f7e29c87e9650cc753bdc68191d9f5409b7b5ce2ca9f75fcc19f1a1c6f038dc5a64d702df8ca397cc8d1b8091ed7db0cd985))
(br 151
(pk 8 25 0x1962fa8c7ab3331fda49c832f2c5efc4658d0fcecc28a9706b33177d9083df1e66a2f04767e8e63bdccc0e6f2be427b2c61c8b48e9ac4e9de371906cfb3dbdc2e32fa714cc66aca271ffa502c8e97553d8ccd8163546af529e66374b909f9ec2fae0aba4a3fe27bcf40c00f8ff98bee45127f680f2e1d6ac3f17213bc077d3d07df4a2c39feab2d4d2331a6085ccb6c17c9ee117a54f3719f98763e7c476aabc9a8c62f7d9e5ab83dc70bcb40b733a40ccc84323b49de63795f9b039fdedb3c15037cfdd44f775e7bc0bea3b470c6c7d7133f98ec6fc71bf890bab8712f0cdf677ff85d4e378bb50a3bcc838ef399bca7faa958ad729d44dce97b8c63d6b85c6efa2d5aef62626626011bfb9ebe4a71232670e9be3)
(br 161
(pk 7 21 0x32ebc45bf71f23d7da880ed4c33dd84537193bc530de7f1ead47af16b8ec45f6b5ec74cdbc633e64d9911758c69992774fb8c1588e3ee7f0e3ed9ecc3e7e5330546207515d48ff62d7883ce0bac64a767898f9f91909aeaa2b3173dd0813f726dc63d18d6bd8e1340d9fe484ce0f03aeaa253d5)
(br 116
(pk 7 24 0xcc3913238162e33a104c1adabca7ff02e796a704e3554e9ab0ebc4ecc028cc4c08e23226f7cdef98268e24697f70c6b57a5c2eab3f8eaf7c71eeba8994eeb1fa5d8e09e2ed893816c174875f71be7b8cf4ff25164e51b37d27c6fc4c678ab271e79d5293fcdb5d8ede67d519ca763fcc8a80f486f13173df081418e9f9e09f5b1a7f85df40cc73446f51970790e5)
(pk 9 26 0xaf2f29be635ca8711e8a7fa1b2ae0b3fc06fb13a05bed3e874d622eb23db658b78ca4c8e3d7d59bc8a47438b832c1eec229ebcbf8b820bd986372915082806b1f9ea641ef5ffe4205eeaf5e2bcb519cf2adc17765d43921bb302baf3bb435b8c81a9d940f67be91839c53797915079bc0322a4cfa4267558bc0ef57d9b87e8e26719702145455d17ffa4929ea94e35bf819ccbab6ec5e0d7f490d88a9af0d7ccc055693a94af0df01c72d5e3a8e6ef718578c6e20f4f9bc640771a3f3fd9c833bdc13fe885ddd90d794a50e53faacab90d9c177631baf02a1d9e186d6655d6a7be7f9ffc5853e54d267e4551c1bfc66798cffb30ace4c6b18d77247768725e454278a7d9f6842eff3abbc16153c71bc5bc02130a87206ff2118c2ee28761228d4c83324cc84c81b88538e781514c72ff3ee1e358a8737ec57be67730cd3ea20723a067fa1b3bc2ecf53d5)))))
(br 116
(pk 7 17 0x7de91977e0e1616c1f5d48e953330af8a317a7ef00fd3561d2b7336fc0bca045274d5fb4ab29dd28d38f9155b64fe8aa759adc45ca4ff74ab8b7a6f6aac72291c6872ff5967aad66260d55ba8a7656fcd3aeae9c9c01ca8abfa9333bda5b793cf13ef0a6efaa6b837fa76caaf22eabf7)
(br 151
(pk 9 28 0x1839eaa2bc48f88d48e5e31a23d5d33d86354eab64fa3cc099a66097807c5f6c297239c6dc1cd37b1841d542764fb7d1bf2f99859d2d3555ba5c6a451c41ee85303a387e608a6f65517982278a4fe01b17b8bd4162b9154aff7d83a6617acc7efb6d89873198bd3353a1e9d7a566ac51070af8a28c98a6febda2bc6a6f238fcbc8afb0985cdcab3eb4d263522adc15b6973d9dcef6285e376ff6d82b8898ece91bfee19e0e7fb4cfdf65e174cc030dc4dfd3dae46a6fba87e17a89141c2faafb0ba66135d5efaecf05753382eedfe453e8c6937f45307b6c0b0e2f59a382fd30716e2ba29a82ede0fe1decb7fb1ee5ebaaaea8f645df974ef3db6c6edd207819f627e45d2dd44b5fe3f228d426fb1394cc41ccea9ed3a9336981d8b5bb5266f7d220c4e4d5dfd6348a0d1a9da3dfbbef885f7528d93efdf81)
(pk 9 23 0x15f47f25a0f3dd14f25f1032fbecd3aaf6a377be3f9a629eb9e40719944de3f299b6a72344640ca7df88aab3311427c46a6238791cddaacdbb508ccfe20a010bcb48e0e59fdf96519c2cc50337afb9de0705a967f3d4998bc08ea52a94d669b99dfd271ba8ef2954e51330bc9ea85e3af23bcd501e66de2281c0ceea4d154cd1cf48c5c0397cb80e93559deca0f5991c048a97f6807e299b3a4534e6ae06c9fc6f56456ccf065c79fb4ef2b98a1bb635ed0b8570b3880d5d93da0b4b9c5275606b792e8e99becf68b86983f495327fbad5154a68a058162f9aaf31a5e474985db6f6a9cef389171689567d91c11a2a3447a24fe5764e075511c6ae4562abee946ed5f62bb8f938dd4c9c0f4722aebc8102c578ae77b14d357d654ef78469b39dd66cab74399467b5bc14391e11d111f542e356b91cba7483a28f78af9d2ea5f2ab162a03cb85e93553e7eed719cd46edb08df63b7fcfa0f22a456cd1c471709cbe7c4de13f2229c52e0709b6cbc748cd4826ef239ae2e8d045a72ea7e40e0be98be22f104e888b55ec0b1141c97edbca2aaaa73b)))))))))
(br 90
(br 226
(br 159
(pk 9 30 0xf77b4e0a6fd96e8a3afeddd2ee2936782a639f72f16e24453217c545aff98f72fb90af2620c5f74c8ea6ed7047f41b018af807c432de3f0bc766a45cf7b9dcf63f1aa4cf9f53190cf10e8066f29864acf981b15c5c7cd146a5b97ad9124945970ac6729ba9a4c3e6f6b96d2e172e97e3f946b292de4d6f9ec2ff57f58a5d3f0b811ec7bd6dea9a86c54b82c030ead62b378fc863b9322192d4030b8d5efd621a28747eb98a88a1a9bfdfee1c453edec6a3b348bdfd11406468a6eb224648d5b1165c563bb378070f74ab846f6962ba878798e9d73111ce68ae07fb58e3bba891a935143a438b9a43b610d56d74161ad7115483e5b6bc55f614d71583d0c87f653898d72f0ba110ec2d7ba7b739149a8f6765a90e78d234ab90e5643db806819bdd61721d6cee178fa2a34a1d3)
(br 124
(pk 8 28 0x21b6b3cc1069c17f45e77a2f71a90cf6178cdd872185010537b15c76ba9c17b96a263df49250f8433d63db0bac563b05b3c048d190f218f3e214dec3a3b5b04e2a3db3c766f74a4c1a35189c107bdd9c0a56fe8096a2bc959714b9c17b8741a22357594ed330d15596dd20ff6892fbf4c625a9c17b879f1872185951445e674aa1c652f2492a287c5d334127a29a436315d5c9debaaf1ef635b9ccdea723f7b9dadae28443af1aa553975944cbd8f76bcc7998d462cf37bdd2a2f4d051f)
(br 180
(pk 8 21 0xa293edd9b73e681b856e77290f91a35db1b4e99749e21298925d44ac5bfba5074a6d324ba1e951bcac6f5b7a83a65349253c65c1dfe9a6a2ce4ccb726339f9745306875fd6573a57ac6afb0fc389ada2b37ea20d678e41512ba91a705ee7683c4c6f06bcac69e1cb987da896c6769ae8f219f933704f6fd90fee0e868d4e2ce432353fd927f38d3c8d1f8ac4cd351426b81ab)
(br 201
(pk 8 27 0x49348b7bf55bdc5769add0e24c3bd90eb77f595846ae32e29e449e71891378ae5d655cda8191a890e9dd6edf9cef6643deb79715dae0f44ca934f7b38abd7420ca11f0ef1f84cae227577107b09a46d9aabf689aba95755b3393b9531fa491ada539937535ac87fe976dcd3f7d2e357114e6b95fda15c2857111321173282adf3db4d12772689bc4daf553d122b05654b998719df69a8fe7da344dfb05439dd8e7b1730a9c9b7504e49d699aeb35b58e35382f7338ae32973d96dc512d33b94a141e235b8847c0aeb297ec4395d2f755957ed29c86ab74dbe490fc39d7331ec3d122d89eb9950e1f3b8f7faaf88975ebb08284dc50f15)
(pk 8 24 0x563d1822b5b8fceaee37b3e9a99753e91e92c77ac310dec7a2b0990efc2bf7c0d13cefb27de3de2309a54ec3bb1c96b94c15d4ab99cca84f6bb5b405ae9154695c46d67cf254ce65cf99995c1218dac20f679edeed33ca3e25f2997494acff5e23235ee139a870e27b6a669d9e5b7f533298e95d7b21ae61c4e9c17b99ccbda08d08e34654327e43914e7b22e1edcee2652a0b958ece0bdd36ea135b68d3c1d8ae17304e6da264d4697575368ac8744081335ec706a9e0f43a548d74fd945b5ab)))))
(br 218
(br 159
(br 158
(pk 7 22 0xcf5bff3452ea1c383ce090e6a5d5888a4781b4cc33e6b850e8773b0707e24451da11140626dc8fbae2e1df599fb621f1a244f2b0ac4cc21a84f33ddbac3a6d8781e8d11a75e768d59e69c7ac713cef0fc38fa81b3d1da61903bb83f121924dee0f7d7cc47cf137b)
(pk 9 28 0x5c5d758fe279f4d36ed7115096ef6eec0aee1ed148d4d1affb1ec30fd8ae0d2abdc76e8a3e0351445ed159dd0d34faeecf62787f6c695d1f888ecf617e20aee915b6774d0f846645b6787cd3121127523851a6ddc7bf16f85aefb4981cfa279ec848fd60eb5df605b723b1cde60a244f629dc843a8b9f4f6ed0173ccf473b90db89c681606dfb144f44b6ce2d3a63b8c6b23feee445ab115f3b7c357d87432563b13c8a2e8579a2a472d6b61f039f484f61e4996277039bded15baced3491d9e891971704058faeed74bbeec711608f7323d38d110d7b269e34ee3dbaf27c5d6bc4f31ceef743b95b957ae5d1f1a42a2afb0f6fa6ddbfa3d9a9dc3e15e4c29dac7db7c643eb1acdbb5ac7d937f5da195bad89b13b3e70d34052e44931962efc4d1f8a8c586778d3356b7db7e2ba2b728a114c84556fae2071abdd21b1a8aad79fd53a9f7db4c3ce334b1534396bbdc44eb7b2b8705614777b67045771ae5d677fb13))
(br 124
(pk 7 22 0x638da0c8fd0eda99c34d4908d841b445393265ba23175a7c4e9bdc4867727e4957559b53228b69f8eece145141e9f03b6e38ee85ec436e6c6b62477b1dfef52a0c441a21a16080a5424ef7245b3f43d16d8f99fed0db3fb3c8e872c5fd15732f6a54623f49d321bda6d503158c9165c1ff703d86921e95898ae973cc138abac0e87610f85)
(br 187
(pk 9 28 0x35e4b7e671905b8d5630b3ab4e9d651a8c9de1199c0ef6171ec089efe88b28eb7e2b88a8f0ae2661ba3dbd7ef87b3bdfe37631af3a748fe22abf507648818fbada7afce830da917d87cce8182a88b464168371aad533e66f38f5c3a0f4cccedb0fc0e990b3788a66f603b0edfaac45ec5323dd6bbc414e715fba2e228cf741c9ac0e4734e82bddd61f21ca7f5c6173df8b28a622dfa8c932fb40f08f2416e9c11880e928a0546994148b0305f3dd627344cc871d4182f0b7e2b95310785c6adae223be48f44f951824ad138c5d1247651b65c141e3dfd99c67f69f626119213da72b00f9ea26c63e278f7c4e9d0d5e7f67549c65445d77f47d22df8a62a9283c7288ad6edb056526626174b9f5ea3d87ded04f280e2e831142f0e97d72eb1e54b5bd48fece80a4c7a49c169a92b272a6830d31c2bccf8908ba8a76833903244fefa1706a674a09934163af38fccee1b41a55ae4d023ed29a738e3b3a0986936480d9f5358082dd6953bbb16989ec7c9c74e73820fc384ca20b340b94a28507bf69)
(br 201
(pk 9 36 0x3dcd215ca1d2e952c6da7040d8d5ed1fbfa070542e0b2d83357c443d5834abb8d635188c85c8457d1c7a2beef382137115d12777685b4775e3d879b500e5381adc67757e50f6479a7d96dfd05a66674bbda327df16358abfb5d75e36e515cdaa256ecff72f8d5123cf5ef78736a469de895b9dfac8716f44930775b687b94daa060fd0ef7343df7c7b4794508f724888e9533a66e258a1cdabda468ca067791e3f5b8da2eca93a616c7533190799ca394073b0761c562b9ef1f07a2611e2d375a5c570a1637b0e723cd79ab91ded266b8a5c26f769a25035b9272935851e8afbf0f3529fc8f15a483d3339f08752bfea54c1a7bdbf3bd9d52b48a33524d27d8fb747af18fd083cd3c317443f70c0d91c1e174ccf5135da81c9a178708d5aeea5c6a7da14abdbd675851a4877d6fdc3654c1f3dcd148690f564215f1ad8391e8da99caac4f15a6643694a8f699ad816248f75721d2453aa2897b85d563689bd87a15ef91e7d9591d716cce6d6fd3587c8e2b9ce858e3b098f50f15)
(br 215
(pk 9 27 0xcf3048ee24267038ecee59738d41ef7c21ba7d9dbd86a0eca99975a447951b4b923b041ee2ce0b9f933e3016f656051eedb235075a3e172903a2ae28f15f52815e39334ab717bb1ceecf6505491d995a4740ab6c3e0aca354abacd2348e91e0f15a2a3d15cce6445972adf6171eb2a5c84ab055a63b01ba67bb89af6173bcd381b2a669639dc7af7dc6831d8ae0e05649942f2b84bacf060d5dd33b681a457d8fa25a6b72d6fb0a692b45d2a7708af60e0be54beb8bae39a32c2eb4cc8e2b0e8f7aea503a54d2d37622b89e7763ad90e690d691d2a3b638c3a69a0e3bb82677f4c27e4518f564d867af7d0f55713acf6d0fb7e521715616c70d218502b49340e8907d63ae2ed7286649347e54df33de58c6afe8a6076ba499c8a3d2682c3e31147b6d389911b1490fb284eb4935d7a25aec1a200f5aa20a8ab7115d6ad7701ceefb5b8287b285c1ff68f7c59e426795ab2fea5d6b4181d56df80a681547b6bda43e331d44b191a07f0167a6a29bf3ec9ba034f5bf95057c67b55834a52ac759493e9f91)
(pk 9 40 0x1ed336ae99cf32101038ae13e72ae7715ad885b9d7deec455e73a6cfec8d4a54da9b1c77289b1cd6a62af63e781363edb6a613d1f7ec7bab54ac71d708d4cf4da96c26635f61a219248f369f55a09d99aab1e934aeea4302835291007d15d4a2e30e5b28cb98d02d084e4a6d5f7565686b28f5278c4f078da2d382bb53758ad2a3f776d334e0f6d4c7efe9e34ef44446d5b2347d8936a0c17baddb6783445f721710badd9416064d2670df78adc6478fb7e4d0d4e6d6a2a426d56e5b0f725339573b8fd4f63a540f447a69c1afb0b82aca40d6e07657d8f8288a8f49d714649e6070eb5cb6a409d10a2ee3dc269d2654c9ff1c874695b2a51ba9456c447a835b3aa7a94abcd28aebf7945efab0f860b6fdadc5b0ab287a2e1e8531d4babc40c6619dc263d53dbf7b52ac271f3a487c5713cac33fda130fdd48a3255c2eda9af2ea28b3c1a170565ba99c41b6f39b5239141c7b86368f8e3861501a0db5c759a1eb0d3c2a775952aedf5ba49d9de69))))))
(br 210
(br 126
(pk 8 31 0x13975a923b1fd8e4358273d7ce53c2bd56b14db10bc2f133dc48b9bb64533e290e66811a66a70801c4ac9910c0c1ce783367f761790bb995345e3e0f59d6bb1ded2f4fb9c16dc4d17daf6c0af2455d75add859e4db5e77170bb530b7aea197a7d9e770f8c82c99d4d8de58e923b353e2f6eb2c4da79471ee5c73171bf0b719a1f3b82eba1444f9496726bcdaf38ae854f372295b2d69f239b4ee89fe871dfbd8f8d5af3af02c1b23506e723b3b85c1575a29e6dc9b3336cfa6f117c9a69b7276a25335b88a14ee2917d73acd37af069da5b5bb8dd7f526350f9b48e772f3ac53a5f9477b30e029e7e4ef0df02a94313cfa309f50c1ab9f21d494ce1d97ef)
(br 186
(pk 8 31 0x5b8ae936791a3514c47e6770be24627cd1d8a42b72da290d615f8cf3f78b5eea68ab2fe9b48e1d50aea773e8bcdaa4fecf22f671dd9dc031aadc5e6f1fb4de9df30e43bcdc87b45eb3ed342bbc9deb7da7d9579f3ca4ceec575957325afdb10d8a8a5b5b850b6f6561796edfaea118c5d66d444be37ef4d3bd267db5e17a7e1cd73e6cfb593e8d3b936064753c7b699867c56cff24fe3f899cc9927ed30bbbba93597d68c8d6bad0a26d68e6fa75e315f1a776ee55cb6f691c8d5d5f66717b690f8adbba211da1cced715e5)
(br 96
(pk 9 27 0x5d75333e977bb2e8c9f5b4cf1c85eb3b7560aca14b68343974b28cb15e41d1ecef6cb273aebb572470cd94bc929eeac328f32e7826bae779267f66f65172e9530a23c15f64978d656751ec391967ae42e0ab282892ec6d716a7f17876a4a99b637d8a0a05e1559d618e384c22eeed953e1bfeec2e7517dd02f84065ddb5c8ed478727bbc6a48f3b69336e7ded65f6b93e65e311ed625cad87d97d70bbfa7393eded1c472da19b5db75151c6b5c92714fcb7e221aa3a5d8a5d193b403188a73e99acbacf25efe85d14147763785a5cc85d7c68ec54d6cf2d4cf25e2dff5647b45e2059e5f34523b8c2f4bccd8a49b530becbaf25f2c396bc051ccfe54d24f6cf76ed5605173be0624d15c5ddb5786f872b59f4a5f692ca0ada88a6b9097bbb0b8ac624723ced4f8140a3340ddd833098baac6d59f3e0c36fae70e4d70697dd0f7e79de1d0efba8626dfacc905623c235cbceceb0cb6aea3b74bc8bdcd3338d632cf7b1a9bbb077a358d62c6daf4e82a4ce36e8f6031ed1c93bfa9511a2f3ab8062b1a9c13da4dfde91edd785d3387ad)
(pk 8 25 0x5b17de7dbd8ea05ad32958461c6584072adbae2896dc0d0efb21dbc87eb3ecac0e7edb51485f202f033ec88cb6fef13c4587029d4fab6206ad29ba36af73e795bf1aea2f0565ad5a87ba7b212db6df7d3562d8ea5e9f56bd4f784c65a710a29ece7928ac69c2e030ce93d1c4bd6b05591149213cb1fc445e67ba778b6457572556f994f984f6757594ccd3bd7bd48a1717d68685f1536887e48614da22ab4f875e7e307247099141a8a9e42ed9c794ca775d4c1712db6c43ad32fa158752f27e79750ff7853ea4c7e7736b6cebcb6b2eb40cf2875bb0a2a7d2d8e40b2e673d8eae35ad7aac842b2fc5))))
(br 178
(br 124
(pk 6 20 0x4de40f9ff7a1fb415714fba4445ea2229d84c9266e83a752ed2bac32f2797b6ea1d84572b125e695ed1f8ed0c755d48d43cd2e8eb2e1dc54451f)
(br 96
(pk 8 21 0xb91701f9e228bdb6181cd219a2e36bc37381df32aea22b44703bafb0da159d5f6b62a30c0f6bc0cc2d039f39f88ba61cf1cb78f9f91773de5bdc5f6a2b30e3c8b86d6f7b5aeb374c2b645a50bced7a747e071a8ca069f759bdc4cf1734e50726f2ee55b12350eaddb15b0c76f121fcc2e470bcaccfb620f00dc6496f5107edf03190afc96bda44c46893134b81c1f9e9f3496dc5157d9bd94a4db750e74586a25b2aefb651f)
(pk 9 30 0xd3b631bfcbed95743d7299b5dd68675e195b5263587fc62aef4e8f8263af535a569df91991915d7cf2d7bcf5a7c56e9614d60abd46a7723adca99de86cda326a6c8e0609d9f15c7df395856b68311ced6525ae3cf1b0befd452f38e56bbb292ef2de23219470b6a38de46f9de79f55e396d81f16bd4b4a1cf5158f58e69e19c7248ae796b73f283fbc52058ef7ef7c563de530c05eadb4fb27592273974b6a59591b7e36b0866471f959843acf11158595328f48b6ef6bacd293e7def20af9eb4f3278c0ab5cecfbd6c17696ddd4b5876badf6754bbcae8d7957304da90c99e1ad6b9b4eecad352ba8aca9872cf2f33c5b7be1d22afb3be75971a4bef3bd91a1c92443bd73d578e4470fb5d530bcb693238d5726f0b80f12157b73b8746a6f5c83c8e99b28f976b45b8759c725e7c9f11a230b48ce31cdd4f26f510badcee55c2681aeacab22f690d)))
(br 186
(br 158
(pk 8 21 0xf23b11dbe9bf340c7dd74539db447b93c878474c470468a2ba13cbe7b65dba835458710c6be5b68913cc8abbe65af616fc1e8a3f18a1d1246979dd9576b8664aead33ba1e888a22d15391a89ed79f21ccc0d2696bc7522befa078e83a847a4de31de49e49e182ef40c1602e3d75914e5dedfac9105719452eb68a65dcf591a936890c301fe4b1ba88e4511625656b511a9b484edecb96d6177643658ac9575ac8eba9deea7c6d27b4c6adb1783d332b)
(pk 9 36 0x2dd147ebc6b0adf7de23079a7238ae89679a4b5e8670469c8eb20b34e8d714b5f750a7aecf047a611d250f8b6e43db3ef67046190e1d7515d725b6a619a72115d6ba069999d6ecf013b9141c6209d6388fec31eb1a6077b5069148e3f1913b44ce1868f760734e9572356575c5188789ef63edecdaa289078ca499d2a8ab7807d33e774bb034ccba64875d6767bfa3114e7c14d9e6d34ea89f4466d5f79bd154fe51156e5e3d978d22d130db96ce7cf269f89e0f745deca62e1922ebed44ea81b2aea831162a49d9747640decb63fb7c4d13f5c8aa28935eeac57de3bc9863999ceeb96c66a6ba9bddda7c2f511d430bcedf7a4b4a10d514f6bc6a9582ea63f00c4526c7f24fda9a75756bde9d0d45e8d1edb52ae119bd72eb3ec5e7dc99a7759bd72eeedcf9dd45b97ac42fd340c523830e643ff683fa8b0fce4032c58fe930f70ef4eaea81962d3a55da71217846357188adf3c33c1c4ebbb15be70e7cd156e8e2dcedd4d3e77bef15d0d85256b678f1a23dbe777766f4d5ca16df9))
(br 126
(pk 7 26 0x51d8cdafeb3ddd89e433db79da1191c9f320b18dd0be55ed36a3da0d6694cf0be8aea481f890dcec26d20e1d6c4fd1671af0ee2473b4f68938e7a97c9ed3da4ceef2c2797db70b3935c86dbce2892f09f3e77db25cbbae21e5cbcda9da67ca39c3bba952f432c6b97905e77ea928575)
(pk 9 34 0x21b558bae4a984fad2b5b56be061cbbb27db5ba3be19778a2489db32878ebedcbad7871b50eb644e28f631eaceb7b4b8c42f74231162837ac6274e35757af4b99cd3b747289f54f91e376d8cb13bd652477e29b55d4ce3f79111db1cebc23e229cdd55c03c399e665d770460f49158edae2201163173bcdabad1d135a03fb44ff1239e6195774efb60bbda892db8a1a121edd94f2424f03d962b9e0f48f493cd840d66153fa4561af750ead155cc3977156fe7addbf65292f05f74cf21d6f8976b417919233f8e2956ce4338ed7ed21e7cb7c17cf4962a380bb7d5a1ca58a679f42e8a9b526977182a52c575e77495be4fe55be10a6fea9e0b1937b5c2f272b7112cdd5c99d9524d3a7798556d8df5bf2921b422ec95587ad58b5c70dc4dee93252499f24eb9c54e2cc36b99c86ee045d29b896c76cf29d7482d12442df3927741193a0e590466f1a82d3e9329d2476da3badb3dc4cf8e492d80a3bdd1)))))))
(br 118
(br 50
(pk 7 30 0x43a2d495e176536adbd32d94e6359a40d3962c3aa5e9638896cda175bab5b6fbff2a6ff1133b63654f8c9d3a229a50e223b3dc58af52186c8fe74a4e23fc36284ebad114ad59e639a427197bb094e63e533b6362bc96ab76de5a6cc792292d64e0b32f194a4f38e4af5)
(br 74
(pk 8 42 0x1e4ef0e93de1d71f7ab82dd622376f69d7ab58e0753d4a5dc4274493919536ce59e13827198271714ff83d8fa95b045291f2da24277b5982cde13719fc3d88b44e9e7304b541ace1ab088e960b0845871d4aca0cb61cb3cc7ab6ce45b1be1e8cd91dd28bfedc0f9ebe8e1db3fc276daadcc0fb0a9762130584ebac9d24ebfec7f87d4e535c8b73e1646c511590f7fd060fad86f916e6fb0a8a23d2da0de70b15aecf4fe1bea70291a4ea78fa93059ef2d9cbb1558660fd69444eb764ec8df61329d978c24f258e892dacc27191ad87ffdd60fe74c72f8a688a2a5ec49cff1f449b4ef09de70b3dea54c3364e53addb7960f47c2767b4db6ca732784f69)
(br 66
(br 194
(pk 8 27 0x8a33a2ab91cef3efdc5f116a5a455c1c9a8fe511ef114944662f9a46f9f6074d9fc75e534e78cf69732891c3f42436322b9f6eecf17c7a7d8f9a56c526965538a2472340ea65ce36e514b9161cfb03e86c1ffb45f217dee7322b3c52ab9dc3f421f795be5b6c4365aae198c6cf40c69d9ab343b6eb451f6a2cee471d90cc8273b8fc4d2e34e47f2cb21f6c84f2fb59fb87b5a43e78d75b608fbeec84da8f566cf33a9e7756b6dceac21f88d226f7521f21d6c495a71695b8eca721c763e4f)
(pk 9 31 0x2062ebdbc9e50ad7bda3226d69decf33c3133eb48fddfb9ef8a77451cf270a51584459fd72c9c578622926632d7e79e975a6f68396bc8af6a4b17395c8ca66e35bda5b64e7788e7bb3678f62c55c7e0b45476861e228c6fb64e07398ec9e3e07d583fb667e529d6f9da30a29cc8fea792759866f6b3db64213895b9a4319e5efcf83c0e97657107e6c454fb6d6ef5e7765717315e58a664d321d0c6f769b2729d33e70a7c8c644331a4523e4f07bce63d9d5833e5570c7b7ccce998c6d327fecf7866993c6433559a4b14bb2a2b167129cd2199cc4516d76389e14dd471d9a60e9a79fb6f08af69f7189871dc26a29081eb45f1d4ef31debce3e76acc3334b3d6f84edb55a259394eb7cb0cf19ab2adec5f0fe9ad78ef22c9d94a70c95e3b21fd961be6930816a705f49bd96c8a863f0eb8e8705885ae838b36a19ba3e11071bfda03cbb88af10deeac8ba7887ec97ca0fa2cb39aab03d6a909d1))
(pk 9 34 0x1ee1a46cf9b3ef4ebb14d98d7315cef2d8741e071f099379c77867bdb89b0d6e332b4f6d734994ad39dd458c6079aba9bc9fccad79a9f23acc0e73ff43addb4651f71db1b1ff953086e06778cdeaeec593adcdbb18d79ebc69dd6606b382eecebc939a68916e7490cc5c3d490396dd8b27792391516469dd6e60ab456a6aa61f2469fcd2f72eb9aae34887b1cfec51d47790dcf3f83ca9ac9ec759a3fdee876d1d0741f9fe4845982696d7b9230baaed75a90e0b668abe88da3ea721fc398f9ee637143098ea19b6c2ea237c3dee81c1eeb5bed5eba91aeec636d64e55cde6afa28b2dbb143bcb5c46a1fca7e310c1f833d2795b123d57fa8b4c3449ae669dd88af5632dd513d86fb6c1529ce68b4489e5b348731f67c3b89445d57a614e210bdd5ee609bc4945511f04d47883e6d0f21bd892e655ca7ba51db9a438364e895b8ae773bda669cb))))
(br 178
(br 126
(br 58
(pk 7 29 0x3455cda4cecd0633351207b9873b625a59c92cef1a44b3f886720345babe1c291a1d03019b43f8c8c3525e7b13631ea1c1ab538bc8d3c9fbc07e781c5f331dbc456db4387d45e9d2354f0bc6f8660e84e4e68b4b540cd3bef3ba24ead313349597386a4c5e35e773ccdb6e2d45e3abefca3d40df5956668b15d65a61986720e9d4e7831af49a4bb121fc86b34efbd12ef43)
(br 66
(pk 8 27 0xb5ade665b4bbda451fae81c2602c74191dabc1d85b4ef56befc6347539cdb280d1da66f541efd365e7823b458adae1dd9a7c757fb274fe732d0bd4f45aaacc5af576233057bf49c30df1cdaec8c87f0df4fe198f5de27fdfaabccc2388a754eeca3f5d4ba7d16de131bfc80871b12772ae8191aff17b2bda134b90fc8c124655717909abe6a32a66df358276600ccc8a40f2a38f6a3a55e60cca65477b5c4d391aba97790732aaeba9)
(br 62
(pk 8 24 0x4d81f0f229644d480474764df9b4c0b53cb417f6a5cb3740bf24d6584ed30159e2292d72819d537c30051601b2d705ecc26866b82cb446cd52398ebbc772248d06da65e05b2e4e0e9507ae91ef984ccb164df922cedb6f526f2c47bbd93899adbd56edbc731e7c4d9eb1caaf09c764d73eb5edb930f497c76fdea3b64e1f53ed60b3cc337e2de38dda9e79b6d6b64e0b791d87716f56f15877ef)
(pk 9 28 0x1241b7bb1c3ace8ddb631eefc0b3bfbd3e8b6bacacc8fc5bc2635190ce505b37161d490b5a73896af7933cbbd331532d67fef2676659d91dfce1a9fc325e24ffacd16da65bcc3bcb699ff837cceaaea46bdc5b03a487c37ef04ecc130f04fda7df2e0cd0304640ea83c4597ff17e51e09abda2f41c33efba0463efcb86332db5fc82fffb29bcb52abcfb8b68d17f1066aaba9c68fc5f2d4aaf3691a1f79b5e2a87bcb8aee99126581efcba8460717d2e02776b55941ee2862f7abaed9524cc97ca077b48af2bae24599de2e74d8c899948abae364b51496cd1f7bbca432c68f5648e63aacce1c37c860d34e87598af7b9f7cd9b4fbf2dceb29fc19807fcee6f675ce44bfceec8c8d15ef70ffdedf933875b15905a90df2ccbccecdd5e1de6ba482c5f4d52b70e9ef64ec70ef7e2f2dcb5ebfe40cf4fbc7babcdf8f6182765a919af))))
(br 66
(br 80
(pk 6 21 0x13353c555b68b67ab42be6956cdd8d2becb7ee96fe522c7eb35d56a0d9e47e993584ac779698714cbb74d8ec33)
(br 70
(pk 6 20 0x2b35ae69c163a2d95cd7baec46a60b67a4cf322069e8a77e2fb2b4d6e2d21d2a8b5bef544b3cb6277b3d5437dfe135b31e891a9aad699d9372c5641c3)
(pk 9 38 0x4553da61f039a71eccc1661e2f688b967b4be970cf97d986b48f5d0cd152cfa551b115b1423a930991ab8eb277a809a705b1457f79976e9b1d9f79847a77113550e643e31d1eb4d382d96a4c3ed4b937cbed74762af6e0c426db17b535bbef15713f12253319014aa6b9c5e9bcf0d10ff7aab7eb7c3f6297809de22c9c56a503669684a8f54ccd2531a71a2d14cd628ad6e9b1dece42291dd6e2bc68eab907bda9717bec76ba1f53944d18668e8ed6e69d069544a2d35b2ce2572288a1c8715c8ea42fca1a06e4e35c35f7efc224765bd4162d6b81bbf6791e1d5d628ac5276db64e9acaef17d0fe1359d52957bed70e8b49a8f7a8095315b16946f8239bdeae2b581ded4bbed07847b3323d457594563ca9cb14548e8a48adc5a11d4acc0d6b71916a0d948f116a595820b0f4890feef0755326e28a77e9b43cfe047ef089aa55cc9544c0b4cddd75f6a4f7cb4fb9a5696d78d5becf16aeb9de4bc4dfdf6eca1a30a909b1d377e0692bc5f69aba521317b9d66ad699da4a1de2b6729fc37c57ee44c3)))
(br 116
(br 111
(pk 4 12 0x70da4e6fc2deae24606c49ddece8ed06f56bb27)
(br 72
(pk 5 13 0x9fe6b3dd79ed5eba87dcd95a6897deb73bbdcef)
(br 92
(pk 6 25 0x1fe131989bb77c53591f35d8b1d55ce7189436269d5b848e5caa3e763e4a2a69546c4a5b7c29626abfdde0ce5dbb7de4d791d8cd8a753b5753eff7)
(pk 9 32 0x9599b2b986facb57a7f0771dae105c8b952e36dd32fb5c5e43bb2e19539c16e2ca3f17c8f735249590ebc88b5c4c619a29939d7a8750e91defa9e06f082359d4aea2376c511076941d7bea4733f6ba4ec6c4524d1d41b3af56ba9e9312799b1b130923116af9503bced39350fe5233ca3db19530d18437ef06f9de1339d4adf036545f490204cc2cd3a9527586dabcae1efd53d6979d4f01c205fde39d91f8e7ae22c56c61a52f0d95317c8f49ec4b30a426ab653ef20d6af378de0384cdf037a9cc11eda7d541b94b2ee61d3308af2b4a32881cdb34ad5ed3b62611e6aa9f5d15d9d797a9dc274a7535c021aef049f2a929fae3b674e6f5419ef649571609d7816efb7c03f788e52d736be6d36af0df39a4bfdb1acf6200855c4e1ca54c103b0d2bd59d9aec4ee7792aa50733198998fbcb8b6326b99bc264d609a7297b138c482777935b5757b8a59e473b4dab623ab6dfe4ff3728f2a534f34d9a717f578a4d79d8dbed3c73153e236e4da4cda54c7e2f81d0bc219b5da6b7c0db2833b773fa6b26d3ceeb74aa49df25))))
(br 94
(br 151
(pk 8 30 0x161beacab236c6ef718b41e477aa6734a9816331279ac1d5d972aeaf254fcbbed26cde9a1ad94ccf544e726a94511533d72ca4a99b8d6e97274955173810f4887eb3160fd48a654761d2543a13b79379c445c22470e8442de0fde55594cded73bb85ee3f649445fbdc7e495017873c0b45a51488b35ea9b53c5ae24d9ea4a7af1876b3cefbc3a26114ec261accd362f73b274d29475ae7dd9c7)
(pk 9 32 0x185bd978b7ef7dae8353c5a22e359011ce48f6e16fd062d012a622b22a73e2b8cce715d1493f7b1c26f6ab7d5a875d73c054f6b953490cc871d64a2d2d566e34555f99b0a4c5a0b73115cf1980b1cf11da43fa4ab31722b954f1cd251692312787076c36e32d668e356cd81b1c92950eb8fef193a67660722b8d95c5eab5e2702c3ae577aa24b9d031e0f3b86db1b1c5adfb5eeb1b1586dc626a3c66474ba0f0b57bbc3f092f05ebcedfadc5a834995331ae619875c784c25781d19c55f7d28195e35cd8f5a3c6ad7a065abef71acacc07b731fdaca3e09bda5a9dd6e61b3fb1c602f8c26f59a1d1122a04e3ec47a4dc73b83a48c66e70fa6e8895496fc0593bb1123bac77de19a66830ea2da71343b994d6ba9f544e46ecba5a2b8753b836a57be9385abda99a4e3e05dc43e87639e5dcded8eafde0f8deef4404eeaeb49deeba75e5d1f1bb63bec5eec6cc2fd5ee3055483bc7317b3d157aa9e377ce956f16b8ea849c13f1aaaf895f2332a811c40e1f07b8eafde7ba29462c45773b1c77b52f120ea95aa972385c2f2d495bead3c1fbd8e8b43acc3e1edb917648b22d128c4974443eaaec41f8be33b))
(br 92
(pk 7 29 0x175c5448aa2b1cde49130358f2071a83dd6aa2775e3be6b1de8e369fb233fdd7943e08eb4732bc4749becda8f27f5acd00e8cdce390fab66bef2b67f512abedded344adc659a0b34e77d941bb1c204f354555e5a6895b87c05ce1e8578ce319c903646c751534a76a1a1dee3b)
(br 74
(pk 9 28 0x31c15f1d14621d267aef5115cdde2f9452ac7398f9079e47f058b8bc577b55a4531e89dc8bfb05b892ac7718383e8bf21eb98a2a6e88a83ac9141e9717dc5ed67e538e489ae2e0c4949c77084e612b16fb164e6103641ec75d7b5d6f25577b8b8c3d6397d6b7a893d1494d388a8b0eb1daef517b4d6ee2b63ce49c68f1ddc6f6e567bb164e138af9cb2a9b147381ce7d551235823e7659d610c96b1ca2abc45b3d1398ea2b9368c4b761b11a2f59e462888cb3ab037587524b06e85a221d07becac450b4c9cc7cc3060e84f5c11aa6d238ad451e555d0c17332de2295f18a7d2e32075687c16fb5522d553e6f05bec0e3fd6d489874c7c237f380ee2fb478132bc59999e05ea95ef6823ba5d6d406f6caadb5a87cbbf60ce2a2387273194bbdae2b9759b766d5e9d7d9b5483f2813e1793dea28b6461330c911738dac39d1b76727dabe266338364e022d0ff1cd)
(pk 8 30 0x6b8f49577b5c9fdabbad4f16c2c8e69fdd64aa8794950a8ef435917b5c16767be951dd86d4b2721893fdec9e481ee11dd52b18d558b323c72483a16c345b5d27296deac712335e10cb52721c9598ec5ec7f572a6093842d86d741a967a2d8fef6c41da4ee63cc34f8bcdec749458ace6635bd4a9aaeaf32392a888649e349deae54cef30e4e228b19e93a4eb9767f21ca955b1810c30d9e2f0149d6d0671bdcee074ab2b3c273162f4d67a737ab1d826bbaf)))))))
(br 218
(br 194
(pk 9 41 0x10d87251653d2ce59576334e7e340d6eb525b09c86c5574df64e2b388e56ef5e3d03620f76ed3326fe524b6b6db19dfbf6b81e3ac741891ac9dc2ed254d9e369954b6c1ecead89a46cb6ce5b19570c36c9e69036576206b9285269517af7dedb21b1ca394df3bb4d6eec46f834efd571f1a6243d14c0df7574a4d2682b3f86f93666e359537deab1da194a77e5935a749a2744bb126e4e873b56fabc157eddbd7a484c37cef12367865b5946bd115b4c1f55ca9982a7a16adb7eb764e24a6b6b4865246daaad70f86ff6234c4d2a7f35eba9f6659a72b3db6ad44aa8a47ca59be34aae874daad0dabf23145123eab439b575c5196739dc163d148fbb134d6c55aec5de6d0eb887153ce1efbd37de4ad71ab09cb785722265c962808ac150168f49379b5b19aea4058e50d8bac8d0fa0613bd7b6d5aabc2267567a0fe28aac1778c13bd33247341be6d69a54311f250056e66846660f4dfa5494b669431d9da5a039628d7a6fcfed9c90fe7787d0e6e4e9390e53ee2927adf)
(br 110
(pk 4 12 0x47d18311592c5ce99a2574a4b6c765d5)
(br 134
(pk 6 25 0x2abb8c7958e22c8c60bbc8d52b76d9cff61c8aafb5d1f715b88aae0f8df449a74b654d9ef22b45835c6f7)
(br 120
(pk 6 24 0x650f72bec8a0f2dadcf6b265f9a24fbcb6452e43cc8197783dceb2223baa5b71a4edb2de1c77bedb6cbf2ba868a76332dd78b7ed1c7f63d09e94a5ad1f6bb23)
(br 210
(pk 7 29 0x23bdb3bad728665b71114ccfef2661a4aa38ad03432aff79a76baebcb9c856593ad8f7b6b300d474cccff7b2724eb90e9bd6eb36d9ef2d5a10367a665b459ed5a7768ab737874b7870d433bfdeb2e759b6cc8b6ca2b64e87ed0ce2925e314c48759fc37cda348da9ff2cd)
(pk 9 40 0xc67ad8d343d550f455d5aca4d55654cdf79dcf4a3abcf4ebbcad0f68b4e8abb2e58abada97d87a3391f2a6cf34d293fe283e275d4056edbc0d6457d8f9c69822d715bab41fa275e86f5eabb6d0ecbbf187ef73a6f18271c82ae6087ad2352e3762fbc0d6cf3bbd785db6ad21b02ecb691983942734d2b143949c3c69574df6af7971bef7b4eeb37dab5b687c8c1f60f40dec7c0ee31ed159e2b04e8c6fb1fba4ddb206ee7b4f6b6cb4b9a5ebe9437e6919e34394df09e95f649dc676983950e09c5d756d14a4bd8b760ab288ac81b15b9530ce4f5965b2abbdb69bee37d82ce5a7631f8d6fc61b3b169d666fc376a4e3565c6751c6fab863870ea536c4cb29d5e2aa667795771fdef6bed66db43ab7231a695cec9d34ec4ca9532e94caf6cd0885a1d495334ec9c3b3d2894a1ddd257956a4e011eb5d35ce0b24fb390d0982aefc2cde671b46ff4e95734ed119f1cebc09d45ab4e42d9b606b59bd5a0e2a92753336d8a61adc7dc4271222555e4760b2b64953225a706953b1bd56ef20b186c53969be55d0fef22524a50dcec7df8a757b276bb15c69fd34da87f0d72abbc7d06f54a8084e6af299aec456fbc266965a521b34ec9c39628df))))))
(br 186
(br 74
(br 158
(pk 6 18 0x9a6d26978276aa91141ac277c853f3ba59421de653322a48af3d0eeef16b1e898469d77d31df8a1eeaf02db1f624d1decc0c9bbf1270a6f19bf2b148ac1a4f)
(br 166
(pk 8 26 0x1359c296721b3bf7e0d11ddd9037778e7b5cbac637d8352a0f999bda61bfbb3221b776fb21ac56696786371b946f1f8dca4359c6a066d56211596e72474952497790d6b90145916b62b14bda559e6962b4d78d771240e2668adfe389d3783c670d1596c4945379962f6ec30f3b9b4833906d90af34e8b606a48f0e83c2fd911014919dbc1565b14d2d5eec52714e98df9f122663f65522292e915b2dbf34d95bf63d90145953b7c4cd48b44565248f6af158af67bb1035a4da9789a0aff8c90d671ad318cee2f3d1bc892283d3365fbcefe3)
(pk 8 31 0x7f4138c92714898b4fb4c5f1dc8bdbfcde1ec8ac82c8e671ee2c538427eb9dbbdfbfc3daeb3cd31dc63dadccfec6f692e9d788add4f7f9bf2c37bda6b8c64ce9f7f8781183dd6071fb3c065d45454de8b4fbfd472974b6b72f3094da525feb9eec73f4e9ed81ad6399b4fc52da9a746dcf32ddc86c521a45ca3d0d25f6e19eed989e5d7796ff637added12591e91c1e773bd030beeb4d6c7b65e332c49dd8bbd063b836c8b5d622b7698be01df8a5d79878ca98ffe725b629e9c68180ae8b4ebc5e45b391669272a3381b65a45af6dcb44e724eca023d2a62d1f85f2b6fa11c613dde2bb71924ec5679758ace3d22549c6bb342d690bd8e27eda06d365f9)))
(br 104
(pk 7 29 0x8712753a9e1a22c8d9d10e54df14e1613cb604eecadea29f7e059df6f90ea9b2709e7a45b68b7252aff7804db5a6462796dd8adf569145764ed8fdc3b0ef0d67476d8dae4f3aacc0d9a123e76143)
(br 66
(br 80
(pk 7 39 0xf6f3858ef7d4a7f0ed52a024d8376ec4e5abd75d896c9af7b5c52c7df8dd934ed918be29a7bd59d10efb15edb5d3ba254ecaec5a654c5717cb736612b269e8ced3a4a2d26e28a72d6e1d1113cef)
(pk 9 30 0x44c5bcab5bf054b6954cd3ff78fb99916bacdce9a335499bd9335b7b48575e4e78337e1d6722f5c33bbe68570a82c833d2661dc72890e519d456c4f61ecd56acced48c21da66ce7b3dec72a9ea2cb66c73549346f8a6b41ee1d48eaad7b485f6bae349b720df14912648d14ccdf70e81b2bef14a4e091e397d9e4ccf5de0696e6daea7133f7111237faccb49a3aff2ec5ed5121568b4439d54421baf36644a890a1fc2999935c4d53e75a791eae9926648c343f195b39cacbc834d6d953568f6a956a69536786b5d2a22fbbc86fe59966ff0984aeca2b1db1c37c3bfbc87954df6d96dead72ab2c859ed7834d8b74c31e668b5269d95254df6dbd5aeec456778b67f39c5acb6bb6d3622077d8bc9e162f2048e1cec0ffbd152ae717966473bae83c5997f3a130fb4b3a21aff15b2d96dc792151b71140df6ad550e9ed330247333bc379c37d3fb2dbe7bc310821b7168681c43453f96bc9ee35948cbcf629fb14cccb5f5452fbc44762d63efdfe14cceb4b7f2c5614d9cd69a1aae4d117f8aaad0d8969a6c37d3f81b3343c5))
(br 94
(pk 9 33 0x8b228f473676d8ce0e8321c75748525442d84b60ab2c1e6d56fbbb6d8ec036bc675d2af44df9ebedd61ee4d692475067633645944ecea2927e566603656ccf1c779ec8fde228e0b38c6077d9f7332390bdab32aea36e3bcfbedc769ae72de896fed3efad21fc779a476e7ec499e38ebfbd455ac74ce2414fef5d5b90a8bed34299db9d66cf4f1766d44c9e9e5192215b19e6ab4a24e978c5a22758ef756bbb1235be6382deead03a6d2a9ae733a2666b759b6e060ec67892965a6d031d487477b4b61dea43acb3223f796f6facd5a0c753f7bda6e6649c672f0f66eaf08a42baf6a5554b60aab4049b33f7845c3cdbc8edb6a2f69092759b7ed22f4d2d106844375b6aa819156702bed5121fceeec596adb21e975332dd16d79750d99c93a8a1f282d0ae6f7783c634491dea32695d6dc1524e9f40db634e5659f7fb5ae2f0ef896b8dd8bdce22cb1dbd56bd03aa65d695a0f1932ceacb65664f)
(pk 8 35 0xc75354aab69f05bd48949f93bd0321cc899b9cd8a72bda6fd0fde7536ab76d91744871d6b8bdfe83490a22bf167b21e4b1c55771d9de7a07a91b2d48ad364aad916da0b0b63b996fd4a0d748b3d0b66c76b77905b1cdad2db7a9bf9be56e2fde2f53ac88b9d661a6a8e7872296e666d5feb32c8ea89b484425af6bcab4379d53f957673fe493fc0c697787b875250be62b03647553af4cdbf18c37fbb5143e59a0a77e7534ec9cef2919b55b9bf877b5b6a249d66ff6b9b45f0c14da6a53699b633ce382d6c5abd6ed75945b9c5edfdbe3bd160b6d87524871ee56387b0df675ead698bdeae7116bacd656ec9ce64f)))))
(br 94
(pk 0 0 0x0)
(br 126
(br 58
(pk 0 0 0x0)
(br 50
(pk 7 36 0xe7948426cf2ae8929c1e27b88763cd0eca0722cca916bd54b57a407a96a873440560c56f54bb8b1c2bcd83cca76877913cf4639bf868b1af4df11dde23fba4cf329d939cc5f4dbd59f5439999442ce9cb0e8e631aabbb13be4995b4cb6e75e52283dddd54ba2c530e0b79711af29c8d67a4d1227b2c84433629ec5ea1d37e763d5134ed5e9be6d0cf631dfb617ff)
(br 120
(pk 6 23 0x554d9bd167709d9e1df55d8867fe0397ad885e938743d178ad93c36ba4bd58e2d5936addb6ca73)
(br 164
(pk 6 15 0x26bbdd642e76772ac8fc57e48933514046336af7af63ae5662d9b4459610cc19c939b579ded8c7b371fc454729ceeb7)
(br 42
(pk 8 34 0x133caaa06c55e54db19a7714df7628b53cef3fcae6b9d46753c46b8735c2a2915c770384aa879b1b1cccbe3c1612b8acf33d83c150e8a453975c539d36f3994ce760d40c36466bc900b5cb6454d6e70dfb2c9c325502272a789184e49b27594ef0ebe3402aab622f53d365235d3db4e9335b3d796f5d669a178e9ae7692b217e79b591b98b47f9ff85cd93a7f0097c5b9b008cdc6b0985bffd77100c30543a186ab5d4a1aae923b5908b947243588ecae34ffb321e24cada2d608a20e72d28ddb634fbcad8873cbae2ba24ee77948cc366c8c75cb28b9f6c8b612abfc1613998134a8fded67b4d0e9779ffd735d9c5a71659b10d8e8061a494f3b0bec8efc8ce71c839cb00dd0d7b6accaf0be9b009de1c5ea78de9be229e73bc539613168726d6db5d2476b2a7)
(br 62
(pk 8 32 0xf3bf3bb320f5af00d7277238feabad2abaf6ad66f1471e5cab8516014255037bf1eecc03f8115ca7614fedf89181cc264c72face7cc28b214d80f913595cca7673793d527af1dfbf1795352accb687ae6fe6ff48741ed48c6656619bad72ac314ff4ee075b858daf17e567b6cd39856c0bb586bed0d66d160bd485e3a8474d51d23ab715cde9be2071eacc854f7b7c83a65a5cbe7d359)
(br 54
(pk 7 29 0x5283b2c0db1b274df3bb7307bfc690feec4ef44bdca52f0df3b9a76af43a6c01dd7945e6f2db9a06ec483036ef793cc169b10c97cf7ad8b2c0701df8073a4a96f5d498f0c29aa6f7ab5d8e8723fa7f36aca6a19e85f6ffe52d9b6ca7)
(br 18
(pk 9 31 0x1dd0d16fd336b8af5d7909c0e4509b89dacf5baa9b53452cedb0e564ab96294dfca35e02a6f614ba9762a78ecaec75ca97a5ea6d02a34e29010fdf8334b7252cccee16b316c264ff4a87ae29cb5b826aa0b459b52e42f563bb76c6c4a3254f0e9bf3b7621beb2330a32788ed33439be54c0aedfa0c339d4d6246f72da95b17aa97a49fcb34e6d0cf630165eaad5ed8d16ce80bd7b9d8f342f4321effc8a4aa2fd314c334f1d6e29ca9b35e137e4acefdee77458c69b79dbff1a73376247a97ab1c334fecb21ace354bd2f70e84e46b3d256537cdab76d872b34d7790c768b05bb16c69b598a45e74f96c6b7557b82d4f6db672a461c9b56534f440c5ebe34ebc8d3bb3d78d0bee734ea7b1d37e88663380a9548d96f56b94f3b1e8a46e34df89fa4ff9b5ba4aca6934726d6da9cff12387)
(br 74
(pk 8 26 0x2a84c7402c365d671e732f57954b41c9e7331e87aef25c670334e9b57af179afcec9db186f837c6bc78d7af64e6f238069fdcde9d067dd8ce270018cdb4a74c6aa2c8eb27c216381b2718db1a1bcb3537ce7539a744ff86f653885b1c57254ac9fec9edd74d79e7418020b4abc9be6b1c6638b09b43326fe5858a216c6955cccab3342ff2557b10dbb5e4833108e35ff9648db64776161345225cc0bba4d0f24bd9bcceeb8e3fe6fb71ebe89bf6c0b2bc0b376d8c93e506ceaae237601f0cdfe7011fbd4d3a558e832dac99ded268ccf35b91db6973da4e661552426eb392c58e436f20f7aaf011bb6c7feb74df44ba5dfbf)
(pk 8 27 0x1268655319950cf27647338b4e7999ae998b526679fce7c70efd42f799df0e17a101c5e4dc4d52346307a9e589bd3e4fa3c7b4726b2f1566b3b1ee5cf2ef01fc8e2fb1c0f2f4b81e66079daf6af72c48e8918d335ca89eed63cb3c58075e1c1a91d16d78775bdb94ee5db30bc2fb3795542a49f59e584cc9feae144816d39ef03b84d39bb2dde643ce930cc71aa955129d94ec130ef2eb88ef685e03c4e2ce33cf8a745f161aad6eb972aa9c8a15cfc9f03ea898ce161a99d1a4d7e4719989799b7a6d0cf78080516ce011be44859903c3beac3bc893e25e13215b155339f2da9e2f22da72ac3bda519738f90725ccb6b2396f5c2fb35229ca20b5229d779cbff))))))))))
(br 120
(pk 5 23 0x38ad88a482d66e76567405ae24d2e5a4a29c77aadc5ab2862b39bdcf6e3)
(br 210
(pk 8 34 0xe76588ae26d4450df2cc02b6a4451991f545614c0d9eb7d667acb3d85f5a3b6e85e2b3db2e7ce342da2990bd1a3bca8999cc998cbdbac6a6b61969cbbfd16d1c953b0b5cdd75464ebd6b5c9756dc6b71f218caf4cc6b599dc8d22c3f49b4522d80d755362accfa45a55479730c7babcda09d9b5cdecf658db5a1ccd39d34b5c0c5ce9db38d6b355fb763c74c57bcbda9738bd84cd382c87a47bad34ced6c4abeae6d4a98ad74bb9ecb3685db6fbfbead6edf82795939de92e3)
(br 134
(pk 7 31 0xf4bc7ecf75a0d367b59715d7df857509c3fca73ad80a486132cfa523bda6d5d4275680a4e5b6d0fa6c9c51abe945869d508bceb6136d8eafb53c5b5665e38af4194e5265dd65054aaf60fffd548f5d3d9d794ecbabccb9274c5bef3bdcc8b2b0bd25df8ed6e2a87e7ab70e4eefb17b276529ff86e3)
(br 194
(br 50
(pk 8 29 0x8d14da0db6875529fa4c255e54c39368ecef5b9eb230548d653984ceaa6b4a9270107a9de45a133ab16f2ce8bec708b334a866d8c1ef7caa7a2bb7f4a5574ad8b60708a7c8ce9220b7164d8199a9e2d5cd58677e35358cab5ef90c31943ced48e906bcf11a5634e3b138a64a4a63b7e1fa556e4799c643a36c9614b80927edd9554e929bf4254ced0cd5652f91494e92022edb4356b3f2d75)
(br 124
(pk 7 32 0x1102657245296ced09cbdfe359ec243674c0cef19f447247073b615b68575b349b363b431791d2e13a7f1caa130f586cee6d6da9e671975ab545abc845631433a48a0d2559ab17c61aa1304e45d27755956b6eb1da1a287a49268383c0d62f4bb6c264d5b10bbcc3d2ad3da77ab45f4ba54aca73bd2a4a938db3781d847ee99a3062556ad36adcee879649ba9bf87)
(br 96
(br 116
(pk 7 25 0x445c86d358d53323a2aeb27fc26d4950cceab2d8368be79272dac99d44cbd20bd5a1a28a98789394ce45434395d64722aea4684e57c1e1c9ddf103a9e6f28adba4a71bd9ca240d159453b6b3c87f248e44d0c6633b9e6f1daad8ee94cd0e5c1314f4bb6f232faf3046a474f83c7e06b4309ea925ad)
(br 166
(pk 8 23 0x19a28fc6867abc7493a270cdd640c1ad150d8845e92381cc9036f0eb45138c6261175cf4eedcc40c4e48cc7f15e9b599bfa5fd8183c637dacbb4d77d989c73d0e14b33c6c40f9be0df92acdae13291e9cd67d7d58229bcc91e0603cc91d663167b881cf5e40c049d4337ccc7a40f5eac6af3edbc7a56ed9ee610e45d5f56cf7d90d94ac5827d948df035177827c8c819dea73d78ce5b14c4532588ad45826f098e409826632063341bade9d38fd8ad4478d77647b3c14a28384c734a9292a8e2976e5)
(pk 9 26 0x2e1a1c22754e4ab1328a3d5adb0d5eac84abeb11f336deaf1a98df0d7b57cfe035b991fa59449cab9a75e9d5936b2bcab5b631a185dae7a5123de6cce2ad6d90cbc5129fa457e1eaf23ac8b39539651981cd4f331d89c99d0caddb7a483f137b52ead0ba88779524ac437be1d56b6df33382a999cc8e0d62b4942e6d0dfcf0e9ab3a52626b34b85d24868ab5bf0559453866db03048e4b5ca46ef33d0317db10e4137b485e4cec2ab1bc2a49736af1de710558729f99e3f0ff8a2a0729d16edb6f242ad23c0cca29a27a04e1545329c594bcef21793982b17e5cf59b6ca3f6ad0f2881f97ac177b45ead31072c2e75909c3f2b496d99c8afb16ab5e75c3d0ba5e667d8bc1391472a26081ac7945f98e232426d229de53abca76bb0be6469f8c1cf115332381db66d81844b56c6d22a2ae7196da9c89d599bdd6fb56b1de42e8fa5)))
(br 111
(pk 6 17 0x23b63a0dce3dfe91abd43d17d2cb7a95f0cd9fb186b331727bf33df69c07b6d97d257d9c69cce2704cacc773eb8ad522b953639aba1dae49d9ecbc8d6575)
(br 70
(pk 7 35 0xc224f162d8d5796eab3c6fe21316cec64c72d7a82c61e9028312b55ae5b1d2b7333d03c26575620756e3918aac8c57563a15a948adc24ea6c803b052ab6ad5144badde24f9593a49277e148c226cab0dbb7616d5fbf0b9dcf79273cd9d15ce602222b7959b3cde1177c953d5649f510b6c0e45b2ec6955ac9f2d7522d4533658b45bc716cbd37db6f567b5c56a714f25)
(br 76
(pk 7 24 0x11490e5b6a2ca6d13ff6ed871c648d6c74a33f93a5948f4395feb291839d5e4d616267d2b6020fe95972a749f6b6a22d9af656af8b10e5f4a91eec4a4635f6c5d6e96b8f4afb3bce37645ada556c4a71691e870580a4e2d88b45b4d711924a84d253eb3016af75a1d6c51791a92d6893b494732b)
(br 78
(pk 6 21 0x73aa47aaa51facccd97848b59169871d6c74cccbe2962c2a614783534d75666ca5b871a754f3b10fd25140c15658ca556c5ab28bd5e63a66ed5244c94cb922b2a6cf)
(pk 9 38 0x952067a021d194da0e666396f4b9d4f17d6eb216fa4d7169dab3078edd8abe966657c9fdcf641af4ff953359e36279730aea55b0abc0a9091a0e6f86bc4e4a91fc65e5368373a2a74c5adc3d6753d6561b016569f087a10e98aff1732352a2b9d8739e59dc55aa47bced6e2de923cd382b9c54f49b4535a9fd2ab70bbed45fe3561b34e6bc5f1e9a46246cab20af622a96c8f6bd5a2c8b9982ab7655952303b6bf4808a66756cab21a77338a6b1abc56a90b8bc83c22d5e7a5599c5656c6ae5f16955cca7f62a4af87b9e1d0f4ec07a932f48586bc4e45a6737c5274ccc8f0e84ecab2048b9bc20aa4e1da2dd8bac6564b635ea99161c71d487536833a55716aae71d95317d6cceb76559d5e55b57a1c2ea7927595ba06ab91845ab24e961df8ce22832b309156b34e91ed5f6c59388f155bfca1949312a8983c8f1f9d6074539c1ac3f18ca956ac1765ec5120bb6823d4b0689bf1f8dcbd234eaac2eb269d2aa2ca27019cd530d5b9a9eb20460e7953a5145cf9427b76db2756e5813df873e598443f3b058fe93aad5e37654eac5e0a8ac5ab76541a4b7ee72501fcf75))))))))
(br 58
(pk 5 17 0x714cd679dc60aa4b2aea539277e771dc0a54ef14f8a86cb)
(br 174
(pk 6 19 0x2161550a75518a923c64daa786faae5c935eca0cabc6cf12aa404e6376d8dbf14f39e853ed37edaaacf1e911ccba51cb538e518ba53a4bc52760df8743)
(br 222
(pk 0 0 0x0)
(br 70
(pk 8 33 0xf7cae73014a8f7334df6db3c0be2f51698fae5be90778e5249cf78ea5b3a4c9d32a2d85e661694810ef5cf4aa563d99d7ac3169b4b64486d72915c8f3578331d06d71ddb1ab0f5de1831695246093e153646fe364e1e91785b647f2a62b921f8d535485c574f6db63621be9be225b0587be9c715906d38045c0fec4a9b6371d58ed61b64e77a49cfef31c1fe3a54f3e905a1d078a71efc4944b3d5a6d07b6d8275e13b7e87962670ee35af1a6d42717b3d445ab76d9dc99d686fb5d8aa7)
(br 74
(pk 8 37 0x3d0b4939d4ce6d59ab42e2d3040f17ccd4b3dd886bdccd38abf211bae2c8b832255af685cdaf23f8a8c73a8aeb6154ebd23ac9c041cf9c5ad8eab1e6fe10be15182abb22245c9048f0f18e9ab54c1e46722f459ed243195675d63f71527483623a81aca2d234dfc251890baddb66d6ce5f7b5786fb3ca9d86c05a7b33b8b6c1649c04f4672af14f9bea99c67f1ef632af1a0f0d58abc9115930b4e691b5786f89c24e3d116c13275e07ccce9f696224f12a4b61eb695367addb613bbc3b8bc7eeed8e1734eae8f7440b1eca9b55aa5abd37cd3a4b5ca9b3c37d4e38cf52a92561b78cd3bbf044f6b35696c8eb2cf455067a091e1c73bc93a2f14304522fae83c8f1fa26a85d9e93b27762cebd404dab70359d7b6d8e3afe905c4edf953cb)
(br 124
(pk 5 13 0x3d2f511138f84f64acd8cd5adc5f45b273bdbf)
(br 188
(pk 0 0 0x0)
(br 76
(pk 4 8 0x1cea5552a793b45b3daedb)
(pk 9 32 0x891e9af43234de975d51ab11dddce119620d5ca643562b7aa7cb673149ae5a473cc3a2b73f9234aa89015c839781d869c1d6cbd727b08c2f5891b56860295e226cfec3ab45843dd52a3ef9c56c3df50e8be2983054562d32c9dbf21e58423d993a91d2669cf316d7455061d5e51653a8b89ef3b012a9554a8ca88ffd0be19842a5886bcad93b7ecb17d9ece21146af3fda738e2cf5432f785fd0391d49a71a75b0d794a9e7bcf3511d7a8b43cd8f567a6c6150d7eb954a66c8644532e45c1b2739f7e2b65bdb330335545e4a46a5ae9b6396c76d2307652e2a3569fca991e58a66f68c8f7960b054a30c672f17d938df047197b398c12f0edc5d6aaf54788eed776890e75503776ba7f564fdaf4182a2b17c4596cb101114a85b2bcf4a48d38d10be66289e99ab05469cae1d93b7e09dabcbd5e1e90de486f6a43a2d34e3983a6c2fc1889a46d5e239d82a2b21e59168429ab1bedfd6975ce589bcc7a211bda89569dd0c5e69188b7fb62e618fd4f33927238d3eb8abdd655435add766769627b2145b6ddd87ae286589082d1622276885f3311d56542f123210df17d4f3db6ccfce1ed69ce8665ed44b6364edfcdf))))))))))))))))))))))))
(br 175
(br 127
(br 111
(br 122
(pk 7 20 0x35d5a5e0f5c8ef6e7383c262301f5b8e216707d5a06c26450e09b5fec7be1fc442cfeec843ec71697e7bdd38d7ba4ef0cdd6213b37c507a76c549426320b24bcfe459ad7da8fda5adafc607bda42eb17bfd9ee2132fd25bd1ddfb45cf6e1)
(br 164
(pk 7 23 0xcb53c1499c9d2c1653bbcbbb17e6d768bf1196557d58431ddd8888cfdfd14d17ed08eb8a453ea08fdf6badf1e036f7e6b3dac7de9ee86c0bf5e2936982a37d1fe65c62206dcebd67846f22629e326b33029fb5d7eb)
(pk 9 31 0x1fc9dad46ce7bdfd63f8d58f07d521b6513a4ddaab452f7cc95aa7f76a4cdefabeb23c135130df6cf3ae6ba136fda31e52aaf6bb826ce533da939be2fd8ff50d48ddacc7d507c7f65d640c122996bf6d683d7207cd44ab720794b5aacd618bae6bf494a36bd07a1d72f9d5999678837e73a4d53313044a44dae0956bdbef9e088f522b9d4c4dd39b4ab64ab3314c5997e6f7cb3feeb5cb8b14c80453efb9d8ec511036d70ad55f7d335eb883d4b1d16225eebb146e0ff9b58afcd2f7096bf68576bfae1fcf209af5c4ddebb60fd4dd79996bf2e363c11899e0f131ff37bf37c28a4fd15c93f7c1ef5776e9cb26ef57495c64f2cab42986e7a7acd658abceebd0f54b9c89c95f11ff8cd3a111ffbb501fe49d1c669cddef1083dc50e0a19887cb2dfead55c51167bd0d3cc7a9e7bdb693052358a55a07f97cc1b15743b8aaab4572d1486d4b7684067760f1e9b435d8c237109aa88a2d964f1b41e6a61189e1b9789d63cfed68c7df2b43756b2ba77da8a10555037ae01f9e819b5d6b5a8d45fd1f6b594dd4f46de0a2dc5feaa13e73b)))
(br 116
(br 102
(pk 6 19 0x552ef555a6d39bdec907d6f690addd204c28ec2e2bca72346a07e2f25baca2c1ee74f8af2d485e63616b06199c146dd2b76db2bdace0bd19eea2fa64e04ecfba6de9eeb5e4f)
(pk 9 30 0x1fef79336a06469d276c2518c9f43bad3ccceb7c099af68fadc13db22f285aa91554a66bf5b9f4939549eb7cfd6dbb8c7aaca199b40d89ef5a5008eeca4a0eea90a0caa1af5712359e8da6a8bdab76d9e77a31cc70b21522fe2d7a999463b5109c9b4b85ed4945c3b17cbb3cd856449c76e5aa74c1849d4de933a229ad38fb59e22503523ef2b709c280e04f3374bad6ee2ca15fd1330761ff31e0ce73457a617b7e60e78f4a77adf53c1603b230d24ee95e9d60dcb16593da7e03ee63806a8ecbb3ba682d64faca423e31ec84bc93e838d9ed7a87734043e43ef87d551d83a9e9a74ebd4fd15c04bf31a7781fca8d9760f7b485d24e41ff0545c57af752068f352fcc1e524f0285d551bd7225299463a9aaa33be1a55bef2ad36838c29385817d7f6a29f5267d204bc95c77d5e03c95ee1302835d6f70f9a8783841fe6292f8fd0f9dc0a1ab7c5f03e154bdcfb647307c359c9ade65ac7767833a5ef7a7aa0de585ae761dc349fce13c4f9853e778b14eb08581b4daa0fa104a8bda6d2675a63f931df4ada31b49e5187a90622f1b47))
(br 117
(pk 9 33 0x2905c1756fcc7756a3b8c26420fb382e151a8a56f9dd12b5cde461521f5af029d45eb7d72799c36329cc9d2fc1c7fc3627277c22b863ae7cfddd88f3c72bef0429a3ccc32e10b95f2fdef33399e74f1855f7824741933896b80e150348d60385a9e025fb38d467006bd055be7995f6be1238d5ef19f1e28b9d4a94a4654cef05a0c8fe0d11b20eaa5ae733b148ed6f9574491c3940c441673421d8cb35fd792fdd8bdaa4c16c7bc11d912d0ce70dbe6298295f9985d48fd86b5be4cecbc11aae4f3321d9cf33339082d94ee2663c0d9bc754e904a5e945121f0d08d9c77be9672966e4b2154862b2095c90a8d6fbd3f82de08b46452e62eb72941bc608d0726052a9680b8df61f07dcc120e2f548a5cc8883b27d095ceb779169d873aa65c2175b8b51c520394b12c9d8abd09ddd45950eb91f91cc22e33fbba71eea48e5308fd95f0c9e8a424fa23f18b66611799120a29020a91fcf78f79dae58f5b8b4d6361d99d94643b6533bda1356b3c47bb5914fc66d4948dbe8bfa573b1e4f)
(pk 9 36 0x7c11ea97d64840d9dc2f1b3890bd4dce61f3568f93c25711549f1b09c2e83653b81cecc7d1748fd46c298fc27b9798f2a8ca7c5ef2351d9ce377a46c839f99bfc13cf20740dc59e6e7613c0ebf09f4a16ccc0143d679ad0957ac7829fac2a217222913d3320e36d7038ec1a37e74d089dcbf09c12320b3cd9edb43a4cf7ad1f11762c733d0e1e47f3707df7fe1986ed78d9d91b43a8d483e473ba106f1bbd1917c163d28d1be706e76e75391909ca4a60f81d4ad8d7a1bd1ad63d05b5d370f96575946fbc7a7cffa2e3066a31724d8fc4e2cefa109d8ad1f21e364f0ec1c1232796719f8af403a363d17dd6cf36bd5fe2f713be71cee276fd61050b9cd043fc5c3e2fd1f68730273ba2fae363c118885de55ab50efdc27ccc118d8b64d54042986904144c1bb1c371355013bc5))))
(br 133
(br 119
(pk 8 23 0x27ca5571e25968f5c6f5054ef1d8aace0a171aac9ef9c1f128119abc9eccf0c19867b31f2dff3306ddafe7d650c870f9dc5fe4b52385c760b7412d4cfb8a4c142e870d8f5ca5d8ecb1a85c17c8460bff8f6e69bedb21fa8a4ed9eaa470b1ed335d220d619e6e32ae3c96b2569783fb6290faa9b564ec77ff7aa5c23f9d853e74f8cfcc568f8be947b931ed74893e2abeaa393c3b73a4df6e2970b9f3f2bb)
(br 111
(br 159
(pk 8 25 0x186b07d7e7692bda8fda3009d3c90f807a40393248a6f05d237d949ddec64533bbdc958f5baa8bc29ed84614e4c0307d62a31fdd0572681b3debf17e1ac87928bf0244e3c92bbcfb4b297ab38a47b2fc624b5bdda78f6753298784de72987dea01a8ca52526c7fcc921397ab9c161c957f5e4b1b8b82e2746255c1e9335066e94a696341806db7a83df32ec9b91557e1435e52cce546b7a9ef97)
(pk 9 40 0x4de72b76ddd2ac1726ad5f6e315e46b69baace354f096ea8c1eb7517b046961962e97515bb6eec91a9b820bde8765f936f61c6790da66a2f6db7da1c2411ab5f6da9358937668505d46588b4e0a241eeb5ba8b6c150e55ae6b7df09e3bd589ca326a8d275ab71f6502ddcdba5d0bfbe06cbbb60f7d9f83b7bf9956ad0165079dc7e6a0482a5c7eabf52b4eec763e69cee87656ddfdc4b29a288c66a8c7eeb67a256e13bdcee230ef8b2b387e0fc062ee76d8c52600c24ce26e6729303584b45f6eb0fff9fe33e5c6a021f05ad3da8cc99e312f4eae3a7c3fa6fdc90eb175adee96fd267ff9752c32d20f0c83f899e87ca3503d5a705f31a9b4ef44015fb38aff38cb7416fe4cc760f1f3fb46fb2f077f626d5bef17013b85bd27495e19925a70fa6b28e0cf5e4f2ea687d7e34ee7f507865a3ba7b320bccc0f63defae8fc29dfc2d5))
(pk 8 36 0x126ad062f3b87c12798c99d4617f6ea3f23ab28f404257d8b5c63736c38d7ef991007270e7cd486653a94cef673d5b1e27dec3ecf44a5f95fcf32e7ceb5031ecc9f6fd09ce325d50bda596ca3df116e96ce8fdf367a24bb5c8a6475fd55269723fb2dc47724ab7bd18693b0f83d46f7dae7708e5bad7f23a5e0c4b2dc8877cecb0cd8fead657591ffc9e3db685fae815b48d932d9565745a377192e680f33)))
(br 137
(br 111
(br 166
(pk 7 25 0x6146c025a440346d7f494c7d92596fe1008366143601cb05460879031f03c9e49bab9272618309f359358b8b2a4bb9d61ad8f4957a025dc218aed584b06e49c43cb20f3b0ec8cd0b222e211b0ff25f796f81496d6e92fc1e7bd9d26b830a4913a8db3a9ac4b9a0fdd5fc5d4dc3064d170983c7627cdf)
(br 180
(pk 8 24 0x3f584a3db30e78f793ebce92466daea5987ac6107a8c77ebd4e9ed6790d9112e3b0520a9d38d51a7f24dd6dcdf2acba965f96344ad208f925d6a42d33974c5c4c2bf45bfab924a907bace2eb225db236ab96d8fce0a250eff09daddb1c6a22ad468b9bbf65bdfc3e76f80bda82c835a3e5113b5d97ccab9470ba755af595fe4b09ccbf60f49877c44446bdc277fa88998426a750659116192bf873976dd09c444e90e120f1fa89b46e2fcf5ae06c5b1bfdd72f341cb8afe0adb7d8cb643e364d69745afee261310499)
(pk 9 32 0xee71c5a5c6e7d5d491938d8d0524a7a7bc3e9a22fda9765050bab7081b0670d3c967b54496b77143afead31e5c3e22ca1705ce97482bd5fc271f82594ee3531353d1b0f8092c2e0a9711d761fdd270426ca2e1be78ed64040bcd0909c6a4b3b975465235259dfda05f3d24a48827d6890446a3117e220c5edcca4b49b8a0f6c37411b6ac1355b8b39747c1fbf99e227bdfd5d304825aa256eeb55cb86d14ea0d2557ee3515ef5e417cf3dfd3de3125a2446ed8823e3ddb4824b33a3eb9ba1ff599eba26618bad26879ed41a4ae84c239e1446678ceca0bc4490141e78b8044cc3963107697a249048bb899ced018cfbf1dc823b054bf58173f0982a34c2930b8298213d6964c9030bab5126d292b5d3afdc44f026ac1ea359620ba34a7433263b3b90453f620b3d182e52ce8dda0dd6fb1692c13220badf08a43cebab8d893ad1fff)))
(pk 9 35 0xcb1784e092edf6ad4b8b47e17099fa05d0a5df68916cb5f8c9edca4de30b7223523bd4a745e6765658f9d87b46518f6ff8cd1ab32f1e1060d4956b1503653b1f32e8fdc10e5cf75aaef40ba8e580f271c03c91845ded75b6d472c6789ee09f8aad03339ff8a213b0f91c83e351d5195447724dc3b0b8044534d70d63dd3af4b7cb0998f497d07f146eab1cc3e29025e857f107161faa478d925064bdebda51370f835462f62aa94846acab3b07844b48e323eb2f0877c7644be58cbe252dfbfa2d33b6df6ad51a69ff44265d8c90a0c3f2422f6a361f1bb6ba8d8536c82f545e1571f2eac71227663869ed4719726f52cab6281b5c866b75e85ced07f2dbf6517a1d553f744b05db5d2c8e495dc4b55fbc975afe25cb8878957fe7de7606f4c197ecb3cdea3722d493c3db258f3b94bac12a21f32c5986ee5826768355168c8ddc61402f73ba0aff43bed2e177b503b8cbb53913ab76be145c97f412677589e25811db89084c651b41))
(br 125
(br 155
(pk 8 21 0xe32db9d24fa2faacdaf73485bfb628bddd9493e2069df2c77ff1d601839dd8ace8b5c62fa88a602cf7b824287e07a30299d8ad75fe186a007d4cf9cf8517a4925730d7f0fed61385f2659fe8da0e1fd1a95ff5a459ff441c80f9eff1789d7f40723941251ad51cb90ccb73a1afe23249fe7eb5afe442d72e7c5e88dfd1bbfddccb00d65fea30726afe9f5903f1e3a1afea7a4a89ef7a23582705d67f89dce274a74533b83fbdcb2683d586a5f3631ee11ad8a67e0908bfc1ccb257f438b17)
(br 151
(pk 9 30 0x579a9b5f38b0f806370da27c6f7a69a98462f1f8258e1a8f611acd5c6a5f39f3e87746d491fc625f629ddaefb0fc58a63d1fbc15964e9a7cc258a7d7392f5ec256587a04893daff8e3771c209e7e1e1173ebf611794424f362b9c98ef7cb5ebfc6e0a1289d46c553de637f1dd7f278fcc7d717cbf94e85f3f00c1209bdac81b0946ff32a87912a984fd1c773d8dc14b4aa57d8e9f07825b65ca7cda2989d458c8c73f45afe74fcf085a01abe1233d27c64dcf798e8b748998e445c2d6105dedae6d7cc4f45b8afe7bd5079fadb608c212314717a27b3eaa2c8d3f5fe3736a1d856a7b97d5984ff0517846fe61f995f11acbfd5824038b32c1b22f8c6e0f168be27cb82e0be11dc34c4a1dee64b114ddd9ec5ebb8d45ce9b92fe459e3b89d251fd5088787eadf1ebba0d7f07be6e34d1f1b87e1711916332e2fe298bbec26b58c41e026d1f96a35ab052b98914dee11984520d98a680ba99b4297863fe46d842fae3de2c3)
(br 179
(pk 6 26 0x18ad6299dcc865ed1b7f48d1488c44771f17b2bfcc5d73d4fcbfb5d722617b143eff67860533a5d7fe30fde6735904e0aaa32e3628bc7e97498692efa47)
(br 119
(pk 8 26 0xc23de15ce77cb6fdc6a352af4e6eb657d85f1b0ef163523991c909f770232f513bfe63aae63c9bdd491fcc7e74947e852fc2748e59278c7357c1fabf524f295ccc16fc4f49648cba74df2fdeae3498f3c245b3ab5b38d473c52f41b8d91c7d9cf7b3a279d3af04af97e272a4fd0123f8b46ae77ab15bfe9aa03e12306dce5f30546c6a2d2cf3a9091a4a4f93992494732e9537ea98fea29b48779222ef4329f33ac31604aabcfd0c94d30d8f8e78b5f93feaa4fa2f5dc8b2991a46ffa019100f183d938af60dd9ec67ab847b322d41be692c500dcf0ce706bce7b8b0892332fd791cbd3a7b5c90dd88b6364e57dd38f51bf53fd240374c30057eabc62fccec5a4b8d2574ea74df39d25f45c45a95ec69ca30c58484e569789ee330c397)
(br 185
(pk 0 0 0x0)
(br 157
(pk 6 15 0x7be285fc5e1097aaddb6220188d9422c2f9979d622cf14c12c5510a04eb927fe18c53e07)
(pk 9 30 0x223d7a69e6a6ff321767afdfe370f917da8cda1102298f786b05f5cce92c326e28c500852180d16454a69c65472400cdb26c5ecc57f1a814c99e1b1e4dce2232eed535b6deae72353272e9c3324bd01946af8a7cd21b6dbd4a799036370fdfc5ff9f0d60500c9c524e4b0dae67ce800bdead3122b59a751877e745bbb4990def11a770fbbbbfa92af1c2fc8a3fb5c22abeb960b956aac7651f9962e45ccf75e8dd26190a6a62f62b8d24348600c33fd0eac03e090cfdea376a3aa1f8ffcb0738993d8253b50268c073762e0a6438d9cdedfeb58cb2828358e07f6a62f21837147b353f987e335a04e853dea72c7aa7708c0feea6730681c12e30afabbf97f156f62e3f16ad7162a9ab8d5f8a94f790f2d8fe3204939dab140fe558b24fa586b70dbd57f29eca1ace0ae17490baf84c2cb7981ad5a4b8debce04c8855fcf73e55bbb113057a5a8ddee3f1795f718f58b6401c3ed731222d19590354bcebfab4f32786b85c57518270c30137ff992412eec7098b53e43e704dcc878a0733809e6b2278360cff11189e69f2d524c146ce7c2a37b9eccec57d)))))))
(br 119
(br 155
(pk 8 27 0x6385347e5fe57cbb00d9e796710fcf388fc618e7e6ab6ba63a195c0552a79798e87d39e4888ee7003bd10e5b39044f7196e2c8b33b9cd4c2317ae91a0a96c6a9f0132a9095e5467e88a1e3cc7e283ef2e74b1bfc705c1585ce776504a8d44a73992ffca58f03f0c864f2d94a894e05c78b71f4b2f0bc3e4165713e91d9dc663e590cee5b107ec8e0aca178b07cadcb02b8d0fd6d762345fc33b96aff2094ef5c5b20a729b44e4cef74b2082dc36020195f7bb3ae329ddf744b1f4fbd4bb1956f74160ff92edc4cf9605bcb48eae8fe79059dbfe655ba6f976272a25e3d497e68c77174fce6fb0520909e6e77f97646c8daadc53140b41798641acc5c9)
(br 120
(pk 8 24 0x3a72fb2023d46c642f86b939a1d04fd31fef4182f2ec46cf38334f5221a0b8fd423965d4b8fba78061d752ea537ce655459cfa725d65fadb1a43e5e0fb8cbb16c8a0afc658f83efd2d5ef241de82025fbdb28be940ed9355d622ee53a95f3124bd046a2ca0f1248d4cf26554732eb7fc45bd888ec5a837f91cceb739b2c83d22aad45f8f1dab93effcabd623836221391ab73c97833648ee9c272d99dea822ede4a62ecbfeec5bfded8ba71a088d975a591e7e555ec415cad7846cb0bec946f6b78927df36d82dd64728eb4f72e0ca13d99d978884891fd51bb2fca50c82021f6d91b47568d4f6979308de9d9d2edc36db2d9956e06c7bd0bcc7305c93c8132cb9242a51b2e59975a5d7b0cf76c96489ce47f53b4b)
(br 105
(br 124
(pk 6 14 0x106363b29def1b304c690867f73bbd0831b1d8f8337be5882cb6d2070cbd56be97b8f2a954cadcee864111794b85)
(br 103
(pk 7 22 0x1790b6f2a5b1de43e6470f744ba2ad2dcc77d7b1739461b0fe2404e961fca7baa1ff1104285707ded480b74174bb28dffbdd4b12c9cab5e47ebde3c1faebbb40deadbca3cedc6dcf33e4ce7f9a8945f4aaca855a25bd994fa7e8f87fc47df39620b2e2ca573cacb25a0615edc258be3c5317956e81fcb198d7b50f89fb77b3682ee32625aea7cc6963f243a8be84b1b)
(br 118
(pk 7 26 0xd2f216d257a7d0d1276b3ca70ce1c67decd8817d88a734c942763ccf5d4b12f2302db47eb3f6cf23ea51085baee3f8667b63de6a300d0c87c9dfecc7f31fc3e16f5ec784e77a21e52d264751710df29fb3685dd799e6712f8ff77283b414baca259d494bb63cc7a5d68e653)
(pk 9 32 0x148532339a4e58cd5d8edf84ea5093d9c8d031eff9b9d3e46f8964b50c697785b2616a817c8fd35765bdc4e4150b37e52a91ebdd0c77ea528d38f8b029fa3b4302fde77f4e52f191b65a9cf63f4d2a32ed14d88331706fc3908df9fa86730170d8bbce85817eaa33de0d92f9419c59976457ca284a634a1b01b39a7f6380acba722e9e05fab7f5479732ecbb3aa7a95b6f551b3cbc69c7de92ea56dab50e0abed44fd5d4351a24dac8c56b8d7a65750c290ffe4a3d9bfcb34860bd9cd91bbb46d0ca5cb14c49cbcda658b1fad2a4670b5b8f9742ae3b67836ba5d1d9791cbbf3aadb4b93f6e1196331e847ddb8bcbb57c8f7aa792da30a354bcec7c98d08d659c49d50bc30bc13d567a8c8728afa18c6bf2a2a54fb28f85e31fc5e16f300f620bd18b1e460ba14b8bd2f863ce4d67fc1705cc8659c5e7b8f90a5d46bb09331aaf2476d947f6a27b11cb403436469f31e844f97cb8e697cab2791ef6eca5ea2dbbbbf14ca302e1d6a586721430bab4b1bbb4b37f91a5c0bce817eaba7b3ee7d466d718f457e2d8e7741))))
(br 111
(pk 8 31 0x3165c45814210d9b5a4c588525fe62bbedc48b17555cbc85b0bfcb2c6c27704af4c8a6e2423d5ef5964e40549cc58b72f641908db181f55c9161f7a96c5ae75d4bbd8c3ea9705f2036ce7d527ac6cc217a5eb9bb646ae73db6deae33e9fac5c70968b52bd4b82e1fd37d0ae496836591fd86b4940db1e7bd2637621ceaf5bf15c8b19897d380dfcd8e2d615d33ace297d4bb17a4ba5e88d602f2436f5e0aa14b885ed9d6d96d8a47f7ab9cec3b674e9f535773915c03169ebd3a4cfa09615d33b152e1641)
(br 100
(br 161
(pk 7 15 0x154fae246bed0e3d18e3fc67b8949f693d5748d04ab5f6963b91157dcf2adc725e3c53884b6bf52af4b5a3be6613b0ddf1ab4452f16011deaa5c76bb647bd538e1cbbf63bc0c44fa6d17)
(pk 9 30 0x32d8f0944fad9030bc71a5e4edc412a132cca7d842317888eabc57235fd3f2d8c27611b2dd4fcae4976900c621d9e9ef1698e35f509de21da12e64c1233f30f4351280ae5062f7cb2d57087616096b4031e6cb3201f6a43165ea948daa90a954411f1c5947d4bde727e848da40baae504ab5f35290bce598e8365dc8252d1769f4b1c78e695b177ca36e331f2df48b46c96610b8f470cb550a12b8df6a31e730dab485c4d479b2c455bce496bbce02f5390aa824047b7a1dafe2c732ff1e63c1b2a9688b76846a2ff61659f594a76afe71a58fa338c5fe58f97a5521a79fa3da50bcc316ab8e528e7172d99e21d80df3a580532875294ec7aa4b11c7c8d510952f744b7f9f4251d976aaf71eb1c06e96b6c819ab7a0fbce58a65165a10362d738f232ca83bd0fa4d967e97fd263f395d71b1e34a5865179d10956e8253bb2776a1db55763b5d024581fcb19aa299fa45afd9d71876966d63d749c885e404465d7d24c8d17f10aa3e6096a7d094fd1e9b5f62f08ddd8f5d25b8d29fecb63d12eb08c9601baa3e2d5d234b5439f4da0fd1654767))
(pk 8 27 0x5da2e2ce6fe92cbf10b3aa9740e3cdf894193bbe3ec84ae9bd164096897d38cecb5d7fb7ee9cc8efe312cbb34bfc2e8b7184812e10b4f839d3cef71a5a2d7a2d00c13e4bd0cb6f8f7f8469fd7af04a744a584a2f19e2c05c6cb8d8bf45b3ca99da7ebef7fba4ef0f8aee9cb3c6bd3d009b375e517723bc3b5ea7f0f94eb939d9c51e71e1cfca59fa12ae57ae315d3e3d62be804762f097d4e95e8c54bba705ba778e0ef21673f53fa5ab52552af58e028b74ef57b5052d9dc2fce09516c704a7de584168d91))))))
(br 117
(br 155
(pk 9 31 0x2e516dd98f510a4302bff5cfca251170a63149be6476294e468881ccfd67dbcc1b7a0cfd6793fc2376f9889f567dca2023a94e27889decf497f9854b8ced5bc48d71d75b2f0c8d0ff3dfd6dbede4ce0765019f799dd2867d71ac90c09e63e2fe16df5c9cc59515ac62b94f9df0949574b91d8f5591a538af51eb0a6cedb02afcebbdbf81618164c5fc2aec059e6d003435be3f1f36a4d0bdc7bac914929d8f558d794a887f0c5c0a1ff221b1ec2d709ec82c86390240a0653d6e587581053fe0d4548f3b70952401be8b5e52e8643017fd497f0b76234e1c8ccf25ae700724d74335df4462f24e78231f3ff6321b5cea6bd29942ea5733aca5450cce1f7928c4e5e1690899f6504fea18296e3e025fe5c2e7d1651aa2db1787c53094fcbf9645fe60b848ee2e401bbefe052ddb8edcc1094fa70482051f105b5fe3f01075b)
(br 151
(br 120
(pk 6 17 0xe7fb430c4ed8e0a862043be3674e381a0cb72f0afdb858b50f90564f664ab7f38e7cfa97)
(pk 9 26 0xd128fa2fde554043dbd8629f8cda794b910250a265e88b63719576b8b9853fee17f090b8885b0d92f4059697ff1841c262f29cb17bbc1593b83034b2f77faf445d6e33e8bc4f9cbf817e69f3eb2dae32623586177489d039cc1a35732ce97679b5d8e639af7b063be7c837d1f4f33d911f566943fef6c9afe476ac9ff57e65edfc1eb995f054e93b6fe0779321e7e44a5fe183b43debde10bf094f6e6c2c7834b23485428ef7a465a94b9615e180a23e90fb12fbaabc12f590e0dae0bbef39ce0a9ce24fee150c7635e53f18977cfdcc7af4d435ff3ff5d6435a521c243769722165dc6b7a5321d0c64bc7984c2eda448ec1c175143dfcf74381ceeff5e8ed6a32d4401de994fae4c8f8c769a964465961011a95e5965a5cbdbfa0e18110b118c8941ab8df271af4bfd70af7a92f457f71f9b45e4bffc31d8069f3ccc27de74190e0e7bbfd2e2535c25023fc5e95547be9d7f1fe5d8d462c7174304a0c040e5e899572f65cf7a9497198bd7fb214d2efb438cad44bfb825bd0d17e17e3ab08971bedec5fa89d9e6737fa1daea47e018bc1423e56e3e05df4dae9c76b20d3df8d7f0cceedb1af0e1c6bcd277adc3ebd051141))
(br 159
(pk 9 28 0x768763b5dc76a4b54391e36692377adb659059c3be31554f4e06fcce7b701548941ec6df43b39edcd202cb40dc67d1f19c89678fd6e843ead5adf30380c524108386b29bd8189dbe612b1e3277b8c035686a68082a8d9eced2d1ec2e52f5714a15e82905257cd06b5c30864be667038d56b099ec629fc50a476f6c7ba9af4fa27477f8244a37241f798fa263d84e691b6282ee73e17e4faa49e58a6188ddba127e0c252200c7635d480681b3b3df3148390ef6ad33f2c473d8f83e7b2227226c942eb73d828083e823d99c3596692378f9229f8f104ce2d29669a596c7c911088957a46c82fb86b0ec8deb98f20c95bec7798ee33e59eced20c66f493ce41e3c673a8669e1dd9d96338685c8e7bb5b5cc7af56f8b5e6c711aa05862f7ecaa5500ffcf7c36b5bfc8d00d127b2edb7ee4d9b109cff81bb12d47744bedb613bfc5a19afc5ad2b38dabfdf40963681a95573d5a171559caaee01a06cf3da485cc8e1bd78646d250374e0d1dbe673c3413dd8f1d85f2eaf09240313d8f71aacf321a997)
(br 187
(pk 0 0 0x0)
(br 111
(pk 8 24 0xcb3b71af6c9d876f662d8c5effa79d2151d257c79d3eaec70ae040acb805ab817e869ec73b71abe09cdee13d5c059c0a617eb0a2fc059af082c3f7f099f58a5fe5d6404b2858e672df3b831eacb3a9a841f7bd37db6592fcca4a110af997a6a1ebe8bfc50c4ce32c5114df7cc0631e851fd8ed7f04ce99d11215beb75eafdd3b0a4a676bac8ecfbce4b9f4b48200d91b67678264af891afd358f00f48c17bbe966fe17ef72e09824534d63a0c643b42030d39f4ecd5dae9ac5774b1d35c68fe31e77d38537af999dc6bfa0ca7f484ec774ec7fde0590c946b9d9697a674ef9c2b8f77a02ff7cc5ebfac99f08bf6b8bf975fcce0337ce73e8f51b71a7f0117f6506ac324105febb9fa74b8eecb8c19d58b4fa4f)
(pk 9 25 0x184770b9b48e60a93dc3e32b94ba4ab7ce8dbba2ab6592e6551b255475695a3e9301881ff9f5254b91d8f8905f56cbb7cb3c62377a460cf303ea57af61d3d28531f7344ab545ae15f8dde85c2d3f28a388dbb87c6bc5ec2cead79da3faa5e87de65ba9d19d672cc32e5e87d9d494094af724670d294d6513d25c6ad08be8f8ea5a9e6b2d75e8a5c6f613d275584c7e761cd8f5555b8c04735b9d8ee5e615b9d61a095cdaf05e8db3b2d7ab7d36201a8c99573f95b2e7b5170ec8c191b34a5c7e550193cf679afc6a75aaa89b59e589defe8d5c6b7650fba73dc6449672f7760903f94b94abb2b70d098d5dee4f3fa32f6aff56baca5aeb5c18ce5a7b857978ed305ff54d208e89b4f75a985d6539473651efac7c0d7489e2f5559225b8edbd79994a51fcb771577a5f8edd8c23418f77b6dd8bf3956e3193997b855a691f824263393cef41))))))
(br 122
(pk 7 21 0x24f92adecc35e75c47b42f505df7fe3510b382f7f1727e9df0edfaddf76492b5d2c7fafc37fb132ac9e2ad9de484264b0f0fd172a6e33bcce42eb12340c275bb6df6da1ef7d4914cdaf55fc96eb1f1b41f87e9c9284f03cdc929674f56850e1381eeb498b1a1131b76c5ec9f2496fe5e7fa48519f0eb599c7b32793b16bc7d0b6cb6e2131d7b3dea14b96d503c5)
(br 164
(pk 8 19 0x4be7f7c2f6923f5b92729861c641493fe759a948748cd69e6130d589c9ef7382909856353d063dcd6f5024cd91ebee523a9ec11e5addd3b2308973566e4d5a82a0c3792da17e232961bf822bf4d652acdd7f08a58c82e3c423be1112f54a6b2afd59572325ec90d4642774ed70a8c32429260c195ebbbecb1a884e4b2d5ed7faa057354d14c15f6a4768363a4b0d6f576b81b3d4317b222ed70f9)
(pk 9 30 0xdb6b6bb9cae5d226f6a225fb0fe1431930099764d493842907855b00d81f8a17885bad97dfc13fb08c5b4975300dceb211ae4350f5fdae056106c649754cb6bd586d2982587f357738b546c29315d8e15fa5f6524b7983269ebddd084dc3265ac9c83d9cab1b83caa8462f63145fc8c9339ab8ddbbb56bb3a7bc9616293bb1524dab77db1eca1f42010f4d65932295b7397f5adc45751bede4ce52e97392d2643067d523155d2f28777117195315d255637259ec9e1163cc7e174ea78aee3258f7563d82afc4b279f66f97f552ac26422b82a07e5810d4462192d733af64bf517ecb4d13cf785e6d0d43560ff8bf3aef506ea6298468965fb8f79697b95495786b08d53d38b26d2f3def536a7b03c462d7937148f964ff6d26b0f490a0502ef7d5c4398b8adcf62fca659ea63f797abbeca7a12a93a29f675c8934ce1bdfd86b19db49a6a9255cdf5adb726e71f613aae77369566e7ffb8f63eb73ff2afedb17ee729837ab871ef7ab86cb11af97d0b5b2377ba6e3c1affa48426e3e6083ef6db4390fe4ff13108847fdce955bc84cf6bf98925e42964060fd5c53b)))))))))
(br 125
(br 155
(br 164
(br 126
(pk 8 28 0x51cf2d24cb0d1e86f9ce86b54f84d6b0cd13792eb11bf2a9eeec13933fd7e3190eff161d4bf9a5ec952294df522c06e1b9ca46b36549495b40d1d0349f9a6af494dff198ff523900e3b4a30cd370a7fd4a1d17d9649372fdf4e70682dc45b5f806588d786b93b8be6d97498d4a39213f72694412074ab2b631472bd2c20b4d73b3c3bfe3a9357bee7bb68bf05be807ef4916fef2502c1182395495e81c26bacd74851cc366c4ff39df26c92b)
(br 151
(pk 8 25 0x22ce377c3f11d704916bd19b27fcd9871c9b9527cd46e5d4ac3a15fd29d378cf36d58351529c04f71fa2b0c03364dfccbd7f808fca4c9569a523d4da6b29ec857cde7f6b3e8768c45b2d2ac2322b04b1d4aff4fba7430a1d138ff22b179e22bf495037af3af74b2d7a3bf4f3f0ff08dcf9b5c3f358627cfd4ebbb33dc102866ff1382705090fe55a744f714888a6f4fc222708e7b4c569b0e9f41d3718dfd0feacde08854ff102ca846ddda0685fb69f8dddc2ddbc8d3684e0295f709fd83fc737beca316951597c337f)
(br 121
(pk 7 18 0x939f5b82913bbace7092addf2ad4e9357e8a9570c37e9c3e9ea8d26d604aada67d74eb58654ab5852b9df059aff0e84eb2e7117d81394ee131eadfdc6784c3b87f4df34e94e8c622ab69824c29a0ae7491b87a261396ab2cbee455e7c64d2ff2c925f)
(pk 9 28 0x3fabbd2aceb966ef4bf4fe8aa2cbd23346d0a9356a7794434e94d055215eed0240557ee45aaf8cb2330da3fe2f0b9c5ee1ab0ce89da60be852ab8bd314756d701739564486cc12ac27295f96ad314851ab8ced7baff8e1a785ef56526e4d63986adae022d1145c926c44f7ff951846f4d373bbfa954584f45abdd2520d34e9da0af7098c27dff27c15fd75ac9b88a55a67efbc749ac976ba8ef52a3be5a454f46e0258b1dce351af8668cfd722617480a5fd5d395f308e8cf01a30eaf5d3962fb2be35ab08c935e6c8aba438d3fa352bfc310c877ade53ad60ab2925f197fd7a05952fe9403bac8a6c3a527d55b4ca712764e17c0f75519d7ee059aca6153de8d755de82b9dee1d03aff8e63a6a6dce7d69af434f7ab0d88d5817b129f3c023ef392770d9531fa6874ab9b454bfe9026457f5181ca43a330bf2a6baadf345a6f8fc05351573949ae45364d9a8bf2f8757f8634e199de7324e959e92aac276465efb97b3653c9cb))))
(br 165
(pk 9 25 0x74ee318d403594f85ee7bac2f0ead81398037bb65ae7c861ebfd98a2044e24ffdb52402221da5125ccac77ad12457bb9b98e17c5afe198c5b6e74db8c4f0ea49faad0d0c35e38ad16df8ddce1d2ce1a4979dfee5e9dc6a860973afeb9758c512e29f0384e6d52e5843bfbbbff297f32bdca5ddfe935169269ccc522a472d7f17e92564d629b97bbf0686aa422119bee26cd98a5292bfc32f21a49f823e311fdc40e77d7f1aa6c622b1d4f96b0e8e61d2c6c7cb04a7c576b81c6292e72f6ff160bcb5cd9b659e68b49a7c0324efed2bd92be6353be9ac334f982118b0f53fc626faba917e0fe21a7db40fe2d6fcfd74bdab5c6a7e45916b186a6e7b6d3fba7068b4eeb3449df6fc5322d48cb98471c226e2eada29a6d8e58ce7964d8a6d2658d4ef9a41a32931bb8d15a79c6692b0ead8526a4a5973638ddc6ab2340ee70104a1a3dc2d3cfaca7387377220d01924debfb)
(br 189
(pk 5 15 0x1864ca3940e357aac9656cdab307a1bfc3e7705)
(br 158
(pk 4 9 0xc46f440f6b09dd22b6597e1f)
(br 167
(pk 8 33 0xb7ee5e0ca8c1d95112f1a827bfbee4cce070485f94d3cb43269257f7396277d646aeb218756d1532a3147fe0ee333c889bff03962e37b511658486a5f275126a6ce963539234eaed37a8dd7af6af70114ca43aeb2181e8d268ab1c7aa6b059df274679d64445f24e4824bc51028651c9068745fc50267c285e4adfca22986b76db8c05ce4af89e2212b27d12ad23a049890cbe4319189bc4f348142c6f9f0bf6cab139f56eb2bd0117d8a220e80e492aab117f5644f4937e5843c2239eb2cb2de886f699f0c812184e597)
(pk 9 30 0xbff0d72768c43a02b5be60ac25febd5ac3a1e2f48c91a422620e00b4ff4cf07ca8b212957ccde09dfe0e1bb82db36a48d2933f44a26104b78acbe348ac0e031bc92ceaf58668dd9c7b183ab95177cff4a81007fc1df3268789334c4926f9f0bcbf465e97aeeeed6e9aa2ff0347cc21594fd5180ae565ed5fd1f4319a8b2cd6e4ce4a7618bea212430f02654a2ce0513cf307a19dcac2b7ba8c5f7b55e8280a55fd33ae53686b324b58c41fec2f824d473fd93e62a34a8c99cef9f6561f039f7447ad365bdd9e69eb24cce86fca8913c8d63912fdfd49acf2c310c4316f1197eeb7f4ac322756c2f16e6ca84bd9a2427698dd6e608d4315b3a5dcc9bc2f0f02e50bd4ea55fd3392fb6fb87169f2c5129353959bfa0d759e6226f646e97af3af29cbd611be1a7dddce4b9b89b2728a57e11492c65f8ca25fd073384e95a21f148349a2977069785f7a378c62f2d57b94b35b0a74d959d4952cb97b0c9713d0cdc73cda1afc650e9c370cc8ae2b4d4d8d4f37ab1c4d5b4d6872a0ec990e48dfc33be749a8b7a8ad259d6561d704695070ad37f))))))
(br 151
(br 164
(br 123
(pk 7 29 0x3e7ee3f3ef8b690cc5709c530cee3dd709d3e32f56c69ad55c3654d845a2b86686cf05a6f4ba70e8875292935368b3de3d5295708d45f6bfe136ba715f56538a356d74d373dc698b2befb4d8f56e13934ae19916a51d3baac34f9ec9cabafe11a8adcb53b829b8688fa632c3ab4c274f82c64feadc4146e861d5fd37af8dea55fc3f799122d365f)
(br 195
(pk 9 27 0xae97ab2384a6b59054f79561657dc57f15829841aa2ab9b23706558c6ff3de6f0a60918da44c04a966a953ca33f1ff362b06aad8546f55937e58a3349567ffe0498cc26e7bc0934263a08f570ee36784ed33bb2d360aa3545f5152975fc12b718dafa8c4d5fef70875b1e78f7dd0ea4c17109c6da2131f8a46a0195f095fc575651aaadc3a2d6927fd31ef28f09a76462d6c602bfaa874297a52c8dd2d30ef4e5161fc06e69b8d3a9fea158d4be74ec20a1452708c577aafed8f09b8f6e3af8fc5f5ef185ac216fa858bd04b3cda5ecd7aafc090b016c6e3357552f4b66c9abf8dd7aab067faf5562b0c048121e0c46b169ef1a8be1d9f0bfc30ae9cf35ac05d6ff3eb4ceee31ec12ffa25582e7814d2da3d9a67c430a3a2ff076e3ccfc77c9f0a04d92c9a9e63f0ec390d3599ef7b0c54b25f0bf872eb7a3f4f9e6830e84e0a31a2aa57fd58b)
(pk 8 36 0x6bcd2fd0cded729c8d08c9d3df3d6ef9b1fc5a2229bfcdfeecf3ab9365c6db2f6a6341a5389d2c9f808da535b8484e89cd7770e99659d7c53e204aaeaa368da27fb0ab37fbaeab594fd4c63550108d2e1d9328cdafb7b047447b37f5afe11ae7213fb9dc1596aa2fa3e17f4267ba36ba8467bc0b0a158746e0497b440b1137859a7bc5e858d85a8d130d4cdea2130e1be1cbafe1f9343a5af61ff8e9b4dfab1ba2ae353cee6f6589b0b83472197c86d202c254e2980c091f9b444f30eaaceeb708df6bfa8c58bd0cd062d14c6a3d3dbfc4c6d5f52e77551f7894e095102cef958eda31b9f66d40d96aad35151d58b5cf22d4474098717c132d45f158dda40a8f3e00c7eb5aa9ed9ef7378be8da1afee2a302546d2ea6b1)))
(br 157
(br 194
(pk 6 41 0x43a561d6b382f72c5a613b7b3aa37a90c9adea782cf3c237e785f56cb629f4b9223be0506292f83a035e95662b7e271db33c3c69febe62b6bac9af9a90f453eeb239dc128b)
(pk 9 48 0xe2899b5d46e75ea721503776f98c4eefe806705669326d5888d4123189ed365caa9e2fe352918d72093bc3912e213aea1cb8d3445f31ab0acc12870a2d8621978066f18bc15fc462fe6e220dc8978c5620742d1a7dd6051790f0c4fb72545d6545f7fdb02887349995117f5d69f5a8349bf10f2fe71d3a24d47136278c6c5111d058f564092a5f0d233a65abd85f5fcf669a50467f4126f24e0d7534fbc13cc6a5eb229b3c32efa88c4fa2f91cf77a01286a1852254aacb571a6a0dd67bbfaf42314dfd03acb433ddfd2a31addb60b55b8cef80a0d0e645aac45f67a4cbfd11aa7e2cbab68c237857b551a9ece80aac330e5c972932f2c46363f91346274037b551ac270177cf6293513c1d9f1ef6d962fadcfa1e82c8f16ba0d6516d338de8b4daeb239dc13ee2276cab9dc035c87546b7397cc6a9a3753913c233680fdb07334b2da771100dec7b5889d117b6de62dac6d2997a572197a9a3d8b0a07bb4ebf710cc9a74a74ed2f62ddf012bd0a0b9f0f61f467b97dfd2aca6549508d1f5f))
(br 162
(pk 9 31 0x3fab0ea6d0dd4cab2740ccfed6d711ab7ff7f51b62a2c9ff7658cb1ed3e4516589fbdddc8b019672a7d81ef68da253612a187f46dfa6a54c4095193e7e5726d0c861f7a1567b6d41ac8ad7b667d378467a1fed8627bbf81fff846830e8dcdeb5b143d1b4d4aa2cc827836eece7c1207ec4c9f17a65fe1f94d72eb4fa951b37bdd16bfd987e298994e9a95aa7531c6fb3e9b4dec57f89e3d3b9627e1e168987e641abeeac25b607d18f77f0caca7d7f6fcacc78305b7aaac55fd47362ac7eb975806fea7c12df89ff72a8e2368652228bfb2fb886be109914542d5265dfc8e77c03361287f1679a0c3fb24d3d0a41b09535ea2d41825c27310e07558e02b2618b22e7cfb3badd651646f444a3677c260f41a9166648f7a2d011ed297f51b891d36861fcd951e609a262f8c1995856c2220909a248eb2799cd3e6e74bdd0c744d70d362d52a0d8ee306b0ea8ad646f228b2f85)
(br 161
(pk 8 30 0xc8049fc735308e28b59a44c300d3e34ee641517e2c323f11805623bb685a2609407440fa1e2efe1f84ca2051c0fc5b98a2635a1cebc579b504da98c68b1b53afa52aeb508ce6e9598ee3e21a6c0ac44fd9a69837bf626b15753f433058fe04c7ff6db9344b3c6aeb5b9ef1b555c1f8764c8f3e0984b667db784e29b4c935991c7c1318806c22991dd7d4c3bfdd190c9d1904fb87e2902c29b59b4d643a653e0d19d021d1fa7c462c3fc7379121f991f00c19935387f34b379c3957528771fbf8a62d60d15ac875362fa9c9e6b33277a20ae4c45661e6388c1d3b88a7ce69b17cde0d5898e27b2cee322fa3944ee19bd09e03758ef3e516093f255289d5)
(br 165
(pk 9 28 0x8e7f446e059349b86e32b86f2b9113aea601b1c2b71cf975528314969ef0e855fc864fe790c0356df858af7532f16662324d14c30365fb7eea62758e7bcff8b14f18dc2814dacf8e3ff4a26c2dfc2b4d817dc633689eea7b67a4d0c4aea2fffb0585116bacafe091366fec7ec529c5e313b834a4f78080206c8aea538ca6aae2c0a2f2d02d3632c9c0564a759834ee52abcb05aa4f7e389bf7c6179b86e777d003ff4d558c6cf1fba7115511633ffd2e1b7cddd9dc123bf722f1bd3662d75fe1893934b561b13aeb0580d7d253bfcab9294f7bcebccf003b5d9a9e53b04abc5178de8de9642d5fec9c639b17a696a2dc57f0757106c5eb945b5d8edfa6f8ae1877e18b41a2b3eac875ef1ef4dbcc169973fb5c316f46d4f0a9a034b4bcda2b6fc6ec73ea2c2c5219090e9f49d20e7c9b00cde6d18cf7a2d3e051ddb69)
(br 183
(pk 0 0 0x0)
(br 192
(pk 6 15 0x291e5416225fc2f6967bdc358a19bd2f50f0cef936530faf6fe21eff4572ff67bdcd22b0ec6c69438113c7e9f)
(br 167
(pk 9 35 0x639df0243869a8b9950521786cdb4d8e0dd869bcab141e3dcfc64b15513969c6cc7bd1ac99364f67515719f45f65bd4450dbc77f86caf92a9a0bc34ffe9528af1bc3cf796ad37f4632657c4f430ca36a34aa94b1111a81035a4742d78f50fd274e5700d97a4deb35bf439b1a44639c486f877c37ef0cdd21df9b523752ca986367bac646e2ade0226809df34a2af55cb3a644de9863a01b857201a6d3e3bce41be1e13bee1b3abae54629bd5ee6fda417ed4308ec3830ae538e26c31e910330c8fe01a94f7a7c1613b78897c1900dea733cfc16398eefa7c1a037a0ee590cbf678f4275d537c6f06c5f3cd3e02cb069a97bc61430b48df7a469e62366889bf0d2ae58deebc167267da90e9cbd50614998d90cd23ae30a705fd0d28d855af3ebfa198ae27a955622433d2d44ec72c40d87bf81d117d82a1c0a620b4d86ba9806c2fed9)
(pk 8 34 0xc70c7c3ee9b079bd9d18d597862b521b305fe46cca2a0a353178748695c4d6bfab53c333bfdc9b1395604e93dc34fc9fdd38e19dfb4d4b2a63d9470ffd789d03d3e4f41937c604f9b056bb7e9a6152d340df307b1506b2c71fa38f84f7197c23c6dbf4d95814d37f829fe581a44c71d17ba64d84efbf7304c7a57faeb66051fa9c8bd35806d62b08c3f8909cd25adaf85725e9a56208811f0cb7c345881aced68d97eeec6309c2740a5ab4baca75d566a3121a4c87936863e5cbb40fc5c3926b109e8f7f)))))))))
(br 127
(br 164
(pk 9 34 0x39fbae95ce873b9f403a567d6746683169cdf6079a264da20e86bdccb7bde934f4028e65b9d483a0709e39c6511353dd277039df7fb1d7e2f89af73b9926898139b44eb9306b630548e2b0362d9b32cca1d7bcd639ce562f8a7544dcb1f91c0e932917ce717d7ec78d9857a0b4d26b0a1c04532b7f43b0c7ba36bd9ae705a6d0f5cbd0261d9aa7949f9971b036f74d67bc577391e2fa1cb155614322614d69dab5d64ebd94260e7bc9f2988b1c6aa47ab346c16588b4dacf738aee3034740e9973e586618be67fbba9c5886ef831c3d705ac91cbd0738d7a64bd4378202524703b6341b8c9b45ae2d9b39d4ea528c353e517d01c89fe59c2527394a4b7a14ace13f5130a1a3c453e07cb197ce472f90c33162943c2112fc6c9a9f7bbfc5a43227d593be61e7013987f96e9d361fe157f0e2f95848e739964af962f4b1f3d532c89f4331e9ef4673c6caaa365af548fce72fb8c0759c23bf3e1fb5f51b1c7473afdd3a68761f1)
(br 158
(pk 7 31 0x70509df314d6b62a7c8e64330c62d8e779c71b1dc8875fd078ac87930cb9dfd46cb174a4c0727e588fa2cf0a404ca8b3d8ae374f0c19867a550cf3fb8860d613265c6d8ac717a8b3c567d2b81596a303849e6738f41a9f1789d079f4a71b89812aa5f)
(br 162
(pk 9 31 0x22bf72c46a6d1bb6ddcebfb5b87d9512011fa3a5206dc62b3e9bc6e27878c7436da6d0315ca3aacae745a36043e336b218acf4190946e73379df63a361ef301d027eb2e33e94e373cd3627b9c092b9467a609573783eaa5305a2c778da2594c4aa1d379cc6e9a55c534483d1e0718f9604c7ea45a1f8b1b89e3d23c1223c33566c9b45bcce3a315a38aae7cb2fb881daa6f639ae44b7aaaddc4262200def82291d866bcf95694475ba262c6d40e6f955cc1371194f9cd1229a58d9365f26de60597bd2458108cd38d951916ef98efd149ae4464da9a8b8671799348f1d08cd9165f17d4a9e8363bd59d4df1bb3be69d05b5db1a4aec5d244bf4b1099da6d2f66bdf9c075184d35ee47af6ae5845d2473b56e7313fcddee290dd2090384c8eeb194f9644409e67337046cd6d84d545f3bbe6095b9fbdc8e892b004745f11a56e745f185)
(br 183
(pk 6 31 0x3a47e19e93fff4fb6cdae309ec106b3f1a75efd38edf3e94e510d0364a15d28fb1b33cdc8d9c429f467dc8b718cf0dee8d9f5ddde91b0f4adcccf53a7bf5947ec4d845f23c628765)
(br 165
(pk 8 28 0xe60323acc272fcf313cfa31ad61e1487b8cfa8b4d9e90def26c3a86164de702b045f864295e1efb8a2ff3deb03b54fa27bedc74a10c291cfaca52ff3257014c8060714dfd75b6dcefb17a4c8e278f4e60d3e9b8445e0f8d80a1bfddda24e346329cde77cf3653b89e1e15cd45323a4c47f77f40beb6d8179c0f96033b340c6a5a8515729d21b3681db6f77da0d27fe1f8895d1215fac2f8d9ffce479f04d992ba7c5e3771e78747a7d13ce987c479a1acdfd7190c08351b1102d3e3ce880e59ee9b43eb09b33990b179480b1d3e2d45a388e8bc506b0c3396fb0c80c1a8d8178b262906c06a680c4e9ef5c8c817a5feeb02c6ca45efb4fb8cf31ff11df7394878f37d1d69a22c707d573bd)
(pk 9 32 0x2886b2c1279f124496ad347a1c1d7a11e7fc3b3cb56fc77bd0775317d3ee315874533201e4e6975e743be6640b9a22e30e9d65e93518de2764662af43334ef8ac5fe916a3e1937cf912cf17dd79124499a7201cac70a1974d9814eef6a1d49fb83a2246462b93bc98a6ff050722c5e6feb590bef48be326fb8ac5f38c9e7e26a2cbf74e16b81b3f4efbdc8fe0b13c07b22d628de9adaef5628a606c5acb9b17c568e3096b51ad46357aa96ba0d35ac838adee8715d8ee717e367994a44f38e70709ad1d26d6edef846b16a42f92916bf07bfa53581b65b1c5a77d480deb14cb2783a7bc5f188b477985e56292f81a1942e691e8e23cd62f80cd9359766ce0105734c2a4e79b71af4c81b8605605ce6506b22219011d719e6ca110d639260e6993ca981d0a8f26a197866f444c3178363671af51c3ce71879c0b738ae89324d2f0a53a4c448ee39359c4d8bc37d8e67e74983cef59611129bd075357a7e3fcc96a2bb4ca75e85bb9bc571893cb2781b1b0cb1596e34d678745e892fc27861cf2cbe65bcf8d5))))))
(br 123
(br 167
(pk 9 31 0x46c5586d534a4e16989f3e2f962867583458809a40ef54d62f8d45acdf263526cfe1d44e4983ba71bd48519c0ffe7f8bf28174eacd805c2cae99fcb126610b3f4a46d36e61bc3a6186c71a85657aa7cce3d02c3dfc7386a89b85264750aec356c7418be29928da1815d39602cf8ccb5f4e5386a9f0d309b8d37f171a62d7d2e70e8becb1bbc27bd36b7056da7c27f71bc1d4a5fba72c45f8343aa53f47eab18da62797d195617cd0cdee3d493bd4a278be05cb17f1b430bc0bfce6372209ac22ffddbd251336fbc9b03697aa7c5f2d5a602dfba42965b78ddb0a069b0c9b1d26bd694866e27a0c1967b2c2bd405d3ba46e635034f96a318bf5227a0c34cfab0f36f17911ff0e539577f4fd67a0c5fcd748be1184eca4d6914bfc3a9ab12685069872cb5a24ddca890dad653ae9dd2a54f8be3755a484e31776de55fb513cff1d02868afa6c46b70276c34bbe1d4989224d4ff1765a1e8e5c051d03afe052f95648ff5f)
(br 179
(pk 7 30 0x645e1885aa18839dc31a9f78231aaa26954f00c8ecee13f3cd062207d7cab9e2ac3ac4ab447f8387c8e332635c2876180717c3dfc1fa95fcd421e5c222d7ca65caa053ffb3381ae717354c71bceab37f824eeca6d6af74e59cd48dcced22a8eb5f4f95367b9d568d88b2c9e55a5c9fad3d)
(br 111
(pk 5 14 0xd7c042e6bea43a3346053f35fad328d65d8e6b914910e970ad7d26fe67)
(br 183
(pk 8 32 0x1360bea54fa974e2edf8bd7f32c8834cb24a07495a5464ce65cfd01f9d4ab918bfe6a1c179f178176fbf97f20e5e2c8b3f22cbe45afcc31b6fc17224dafecb17bfd3e3f17eb4286943adc62db568ae8316bd5bf51cb8d3b180b1c16d717b3dd69b73a37a614a2c39323f4bb3c5796222891797ed3a2067fc7f46a2bf9fa0d6d8bcbfab3dcdc3e3e784ee7e97e588c59415161f23a5c6a2f88a6c0faf99e4f11bf7fb)
(br 191
(pk 9 31 0x1b36ee936128c1d0bf081034b1178540a1dbf984fd238094ea52fd4806d1cd9dcef054de0bf7269482cf314c539d9f1ef3466291efce2b8128cd17e1abfd58b526d5bdf3c770697e0a3ef0aa52fd4e583aab3faa03a04c3565fcde8e026714cde9b2d54f1797f563b8ea903aa4077e65cb1a4ae4dcf074fcc2ab6fdd207738ffa7aa55059bf3590ee6613d02829472347ffeb95af15e2ad4e9dc3f65abeefe81c5552d594ee9debce6b76565e9d1815b41d3732a6cd46f9301e7c337f170c396ceafea5520bcd058ae3d832ad364f0ab0d30cd0cc8ee9ccb6916a3bc48a6b349a684eb5c0e9337a38bcef80bdd485e57aa3d1e6b10c8b8d47f16029271201afe9a27b29ccde87073cc6e8d8f4daf72201cc7ec777b97f01477d85c0314c527e9b05a7d0665912c46a1f46c89239b4531aa6c1c4fd7c2395f523f7d88a7dce5f)
(pk 9 32 0x4d327177d9ef10693aa170d30efc83d7c04786ad198e2e55794e8e95f05a4cf7962798ddb5c6a830241b9fd48e0681b248e79b38e9676695f059dcdf2e2d7fa33b84ae3d0160b84afb2bfa470bbfd8e02e969bdc1dd7c03e17f79c610ad35fdafcb8ae3d8b2a93cbf28c6740df7aa1700e999dd7c07f33a232abc6e2dc726cb9bf0934f4c324877fb5f6d8bc7aa2d33de79bed8d07a97c2d3e9c0399f08f7d46fbfbfb5641afefea492534afb5de61731c1fbfc58d27a1ce2d7e370fd06feb2c23e91cc1a1f7b8dccf9469051b97f2e05fb28dfdd7c06a2d970b1cf32bece8d50e3d41b5ccefb022af481d757b8bdf674b396a5f92fafaff562fc057f0b8ddf6d7dfd4b8b50fea552791b2a8e35ef930bbfa7f45f7f07e150733af71fb3925ef2ef51d520074582c4a8e103f982eec076f6bb3c4f3cc1f935407d7c7a9a6d6532cb92f0efb2c5ee172232910b801e9ca1bf2c14a4658d87f0bba6a8f50e2f4588a3632eaebea5ce77df65f))))))
(br 119
(pk 9 34 0x2fd7ee95287c15f319188f7cf4601e313c3dbd2be71bbe0b2ac3a0ce32b04bd38a51c159ef6fea85d7b246f73a3c65d1e282efa24d10b89e45b61fa52ee129df23a8dc61705f9c140b1f8114fecce978690b2e7192549579ce38d85d7a528599644977d0afec53ca513cc151b178f6cb8423545ac71aa0c23ce11fb0893c57d251c77f19df8b0d237c31bef57e598b21cbba713dbf18c8b4de528c8be79f15936fa26fa2d3e2ef9ac91d978c15baca646910c47c2b118d8196f1759738bf52b5e8b04eb115e23e982e443e89a21bcf4e8b8529d40d661f18b3c7ae9cfaa251a9d0e279fb5a12f17a62d52aca1af5af9ce1659474d9cc6336bdc45ec878a432f22d1b158bc63f6120126cbf0a79b77deb7a27a24fa3dea5bf41b1c09c2e705d547e89a31366786ce602ddf57c1ab7bfa73658fd1b2c5c36036b4f82ef326e482e49cb638df1244aa7f99b23de7c4781b3ccc88d605cf39b0146daddb6ded4b14fbdf261a435593234cfa362e892987eb2c7c50e3c27e22f63da4cb834c9aa9b7f41286c23237f380b1493bf3beff5914cbf880cc38640f10bd54da62fb00c3e2b16c99dce94767)
(br 185
(pk 0 0 0x0)
(br 167
(br 111
(pk 9 32 0x332b71789b58a4e4b1caa5aebeb7112c5a6cafb178644e935c9a4c58edb43dfc120ae679a7c19b6dbda8bd8eb904898aadee72ef92408531404d23a2fdfece0c48bd9542f42d57fb6d37c637180669ce7aba4b7ae1b2a627a68364ce5ddcd874c7c5559a9afaffea01b30c94484eca09efed7ea875f65222093ecf6a3268f1bc449d28f1a9946ea88bfaca091f84c5e673d8787ecf7f96246806097383daf9afb7bfb4600423c3463257c4d9b4984ecb21c120a65d3aac3a46f5f32d1ac067391326c5da9908f5349865ef016be3f589478fe1342cef82acebd5d380b2dc7366a0eb9c9d077da877c2d1e5e94b5f19922c432d37f1701f1202babfc16a2b76da8c4ebacafae5265fc0611b1535fd5ac89352feb10ea49ef03dd6a326fb795f4ed56b05afe5e05a6b15eae1b2be5ae4af5365f8249ac5212eb4ed5ea0b5add3b15bc9b357b511f7f0bc522f36ed9526138abffbdab1fdb647bbe1d49690af34b3d35ec499ef3d8ae9dfe695fca4ef879997)
(br 157
(pk 3 2 0x7da3967b)
(br 99
(pk 9 36 0x21c7a9f49658bc6e1fe0e2f0152bd48940d4e44ebdc577a99aacf4d30c92fc26d2e9c351189d04ffc456edfbaca57f2c50e1b76d2bf8759e55d6edd6b58a562ff32552f00ebf875a50e0335892a7fab242b84cd88917d59f248a5a75065fa6b1aba75f1b985afc6cbfad637a4898de885e7afb0a43912de372359e3d7b8268c61032e6f7aa1bb1365a8cda7c1a021be2f7d8dc2deb8cbd2fd1b04d59366dfb87596ce1a97ef67d134bf8e77aaa65a6d7e6cd7c749ad7f9214d9eeb2c6c7bab8c6e197d2dcc6678661eac0acf0c84b1d6f641d6c67784e2f5a66b5f1df5fbd556318155796e30bf69520592377da36b7f71545fb794cfa58d8e1d1bead1b0284b5f7a81ffcf767add6b1aa1d55240e1da318474a3092740504b79a59524c23ad7d8e11a8e7c5546d5655cbf6f595fc8debe07221bc2dd9a80c9bb587408da6ca4bed1b4f898b8ef80f364f)
(pk 8 28 0x1881c5e2ae50383b3636fe80bc903d53f0487e075900d4402cfe593e3a17599226049e58c62724a4bf74b1e36b2070485c087e5597a24052f06c904e1612913ae97b8933f7a2bc037197e1556478fc0e097fb6c93575f0fcbf5e9bc5bb23fb5f04a7d1b5fdc7d62f5b725afbac9ac2b975add87f17048b165bdd6fb232fd573580cd8ffaa0a1e616be7a28a6e4c4a6be439622e6e268b1cb438bbe9ee92cb1b93c7b9cd547af9f13cde9ac032c61dfd5b82744870f9304b5f7b))))
(pk 9 35 0x610d302168cc88d52343e091b9b40746e6fc2d762d18f6443f05719d232b18ebe3d82557ecb59a57afb297a97af6af95b7208ebe748d84aa63b4b8c2813d56fd565fd11bae62411947540d824a55a8936a3c05aa326d3edec035c8b59947824a634ea8559ae32b326f0491f2611e3a77d5ac536b5d85267ba720fe8956fb5eb175ffe8a31febe0a6be562fd1ea7201fb5cbb91b19553be52e4a4458ac276bda962196943a3609bf8093ab9a98d4b10dffa89235b5a6139df012634dab4c3636dd44ebd87b6152837738d368c7bb700f5f026883bbdebe35bd0c850273c2231af46a1dca0499f97fdaec50c6cb0e0ddeca6699701d526d2346349b084e76a241287598caad5a5fbae5d543e6f2f3383a053a77b00aac755e7ac517eee77dae2fc9e013707a177e1be7806017bd062fee4d2e71af71959a75fd7a5cbfcda670e9df1fa913))))))))
(br 155
(br 119
(br 164
(pk 9 25 0x27f0bd3209e75686648deab86649c7995b42c4b2dff49fca6493f1071c634dd8e355a6d539c60469a8865df1a90c4605b71df0959ab42d47feba2f7dcfaba946da14e6c6de3659da65bfcefa6c0b4b3b575b71b71e7fbb96a2f7fe8946e328edcc65d47288c9da4b18c8e4680d69444e5188df75d4a701fb1a544e3ad7fcf8e9e1af58f71855f906ba63dfa3d4d8deefb0b9d64a7adbfcda2b053a794afc77fa4ba5b4685314cfe3f0902504cb17f4f4974b2924a78e490a7d9d37594da198f4a4832a738e9131e1d1088f9483970ea94544536e9d660ec32494ec794d902c94cb0fe1afc869f3790ad8cbbd434da06e9d8f2d9b48e139dc1253a7fb716f8c86825cfdc590c12430487496b9e2d361599dc7e6f02cf86a71cffd8b39f67ae47e0ae3228aa19a477e5507ea0a9b20d1c023a43ec4f592493d34ddd8e63a4e3c8225f18436e7d38e652fa0e8cc0a3bf848e929bcb1fae3218cc9604c1a4ba72b31c5715a31268c564aa38feef9)
(br 172
(pk 9 29 0xff0f98fba8a44f6fe542794c939f516507c2d2dce07c2e4b63117908bb82844ed6112746773ed9bbb0bcc6a21f369f3b708cb5f9172a34d9ccda76bbe67588a34d8a66d66720a5e5fe742217f17f4056648152d73616094f211ac82b246335753caf94e1127a6b14cbf5183ece119528d78ece80c92ef23984f75cb29136b7dd147ea9b3b89e2ed7414af9ddd3b63b25d2226c2df4923a25f189b7ee38a725dea08de0b160b767bace96336cdbd412c22f378825d3b9782bddcd5ca5d4ffcff0a2092cdec7f2c67eb3b66051d3fedd2419a4906bb37c4bf503627949f7cd181688bf428b860e7752cb55d179c1591bc066705ec1930f84e966d718f35a8dfa5acbd7dd4724ba1f129776317eaf896122ec3ea70facae7fe53c2325bf4fbfc271d4ef0f851e66f31f6fe4037745fb78d619744496635e5fd3de354f966f32edffce0bdfaee12dcdea33b7ee351c95c9dcf25fc31cc967521f4e363e7674afa6d8564eeb953a09591609422a78743eb2c7c5a4d7201b3a119531f46ee73b8c168b410a61493e22b10619b6b2095dcb517e11bdb729f4646a9544a2da9505f6428de825385e311fba17f746f1f475b)
(br 158
(pk 9 28 0x961f369f58f2d5eed32185e965fb143a8b2d5a67539cd4218fd9a117e51aecb12d5eed31a9b4ef1217cf91cf563cba75494f91cac2083eda75179c1304578d5a65d59b1fee421213871aec1f4b3ae78565d974ee52751aa2a229ff217ff83fb2259d48fb64b9dd8f6465aa2db18f4335d2ca8c1687a6cf6287efb445d866699050f1d160b7a8bb92ff4f9452508376050c6526db09d3eff67a8b0fe0b4abd52492de962cbe775df176769a92e565df2152cc7eb1f645286e9c55f24ba821d1a91d3e2cdddf98f14dc622ff1a91d3e092b2d6ea6357a97e7eb7e3ab8d16228aa7fc8c78fd8a5d888c4ee77b8ee97e20b1e152ee7bb428b2c785114f9bcb23e2fed79637de05ce9f24e2784e091fa4a54dea206e8c22b46170fe1768c2cdf14a2a8b4f88a6c5d9d457d23dc3f47e452a717e477d11c1fbacf594b092146adb49aed3e53b0451816caecaf18e934622319bd2a27a7d1658dd26094e2bcfb2e1dff33cbea2c6a9f6dad4221fd32c9be18963bdbd2a867d4b91a091fa1cb)
(br 174
(pk 9 32 0x1ee2312e8ca336e5ba47eb72c853fab587d64aca3323158fd296e0bbd36cda1f13d8e528292d7a5279c91779d04a54b27e440a692c91d8c5963b1fc456b5dba9e10892cd8e8dbee8146ed2c168c696d02995ba95b6319c12e71fc0ac1048fc0a532de9c84e51b7bfaea6d351239632f7fa2c678af420fe59f793c86c52da36ad5b6ff3fe8c73c788516e7276bff4c5888b4d24b55bb08505f8f2b05e562794b3a5a87c2cbd58c5bdd2c464d2bd51519bdfe03109abffcfca347773fab918da65d1fadd6286697f948bcb180909bf88062a519df3785346019bdcc77021d05b1dfd0492c56479f0d38e5d12dbc5d0bce816f782f0b9b02f3cbb4724bb8453b18de9f09249742c12d8c09c64b31f45b181fc8e3f4d85f918c6ff49b2176e63a02aec4f49295bc96bdcb12dfeb75ca7d84ff24be98d1d5c61d0942c0b092b0bc3a932a4aaf44b32cabc6352a9c89c9a60a563cc573e957f8a756edb368fe884f243dcf1978f59517fe398f84957b5093a72797a250e9106eeca496e3b0ca211adc4f41bc14911d24d396029b34ecbdd25050eb3c9245c65ec38b97)
(br 176
(pk 9 30 0x26ef4fae37a92ccf9223a60195f2c4ceaec69db8252d2a112ecb1ba81991db046cc86c659e698cf2ca5d8c00edc12178259edfdea550f14bfba69ad4b77047767a4c0926db1f07c7fcbbba94480880d2aceaea0aa4ba77467b7ad5b492976785fdd6d3f09cc787f6e2c4b59faec93d334b9c047732952ce2a184e0945bfd1214bad18d4779f2ea19620a4a874c83b99c9df24d1ac0a6a6784be610ddd048d43aba8c9df6f02ad425cbb826718d1f1a7e0ca480bfa67115fc69766f1fa4e240be4edc7e89138c7aed3e5286be236f4d2a704da891fb634fa2cbf09c3e5a82a388bd32dc53e5b7ee34948b3be53acf2d5c5c622706f453cef315ef5048ee67458f8c13ce4c15196f395314898b9217a58e9475f9244564ef44a57fd0d6bc2322d6645e5af4e95d9b1c954a63d979185dbd4dda5926cb5f8bfc502049177a79ad6f9a9e7043a7e97ebabfcb795116115e5a85ef56f41916532f50e48b2129201a5cb8eecb34dbd0d8f0fb6a1)
(br 185
(pk 6 27 0x4b9b499b53ed6ea612af4f7d1825db31cd526fea2a2d774aca7b1d8d4f94fb912c57649526ec9bdea4de39760b0951252ff1fad8b64ad1cb8258b12cbba6ce0a5e7d0af8d966d)
(br 121
(pk 8 31 0x3bf967a7f3823192dfd094ceeecb6539626973b6c3e6f499b449c5112fdd20b1e967a731fbf31a4977bc904d29b02e196fc62974c52f4852a641596787c833574b1ab92fef14b8f25a6cc3d8a0cc6a1aeab252abf66598d5d2cc7f4bef0f828dbb41b626fc6dde3f633f4059fb8f02f9cb7635f8f3f5abced2becf74bdccec18b7ce3f497647e9eb7e1f628450449dbb4b0a6ce7635cc86c7894bc73f9433abbb3ef1b46fad6e8152f12739a92ffe9f)
(br 206
(pk 8 28 0x593dc97732ec2a534eddb65baec4b31749729326599b176ab5b38963e6d21a0dd0bb12874efbd585a4b1bc8c8ee4d86364d8dbc4b5d8cfe56b49ba6c65d3989ed8d9dea5213977237f87cef75126f71411c4d18ef9ee53b2e298c94a5462892c6f9bc9a425151fa7c925db9d2a934f8a612a2c1212c7dbd7a3be3a54c58098474f9cda4b4864040d9e6732ed4a09b24321a5e78f6a6f44bba6c3e4b43595b12d9d09e4c7127292d7aed4f0fd931f25d263b498d2f619ce7521e29de4121859f3f229f8f23753e350e8518a5ac8a6d46937416f23545a184e9fcb)
(br 178
(pk 8 26 0x1ddc63f3be1bb65b630598f14eba7927ee296c3fc72c46165d977cb292cb31b36930d336867517b8aef33d278c5df91e69b493be44f982fc7d91cf9cef1a44648ea5986066bb49e325c2de6dc5eb1e44a4235add04a7c31efd32c8a8d3f25eac7612d8bad24db8f3ce74ab6ca4535ce5a7c274c8baefbc80c77d6fe625cefb9cb7758464d3ed451c962c3046dd11c7b1427493158f0dff64ff44bda8c84f17a9763115dd39e7e45db4846c553d9d4bacbfc01993b8bd3e5b4a9c79dc63f3516f74f28bcb1f0bceecf4351a55e47e1f1d)
(br 163
(pk 7 24 0x14a9f16236ee2a314ca8d797aa9ac9b53f4129237a59d5c45b4cb8355b29946826728c82930c4b25e8cbd865b3be78b5d19043a925d8c516608c86ec97a65eaae6714d2604c794905b425dbac8f1a60a7dd4c5343449464f1f)
(pk 9 39 0x5eace9a195e5e92d6c693192664ba12113f4544b9f3fb753abb6c1cf4f8a61b7af2357c6b2318ba9aeac5a301dd32ec9ba98c4eaef9f1e934d750d8b6b5b6a4358f1a5dbc69764d742318bd4b1b0957296f33974b6e74599cebcdaacdac95864b98c5b3f3ab825150969b590eb3af99a74d2a5211a4ba9d18dacfaeadbb5e5f9820eac8d25ba58ed5bba3b44e5198824d33f4553edb2f4a466f931ea967516fc6f1bee4bb821674d2f74084e9a4ed77146271397a88a2ac27053e7af3f3b8ca08d4ba1389597492e4d3c7a8ca75d6ea59c5d780b4b6d4ba9b6931413cba2dea228ab0fcc69dd0269993b8a747afbbee5189c2433adc650cdf74921da309d15312e76c6f7046a3914b683be2fc9e39b9189a58a69c7a5b382d8cda13e7985c5ea353821388f9059baa8e9ef2cf12d64d235678112d6f249712fb9c52ee0aecfd28cbb2d8f895a33be7044b5b25fa49702608a67ce4c76e78974b0e4c15d82af2527e9dc3f12519bd244565d277c658412e71abc312c085b971172e326d695d84b4349a311194121a9d1bc2a674546af24bbb8461fff)))))))))))
(br 137
(br 105
(br 171
(pk 8 25 0xc2c54d937193054e9d3ab99dfd0981d722b88c9beed4839daa6b26cb40fe3f37a549a55e1659972a17904cb0b8a2096d1984c25fce4d0b02a17b2bed72966096a518fb0fefbda603756bd01006820b0c74f46011f515589ec53a7a54aaf5ce2c70608def051b94eeb8c29b3389e11bc1a305bfa29947c45a55c9815666b2af2dce4d6de6149b5cde137f4178a6b99d65fd13c7e477d946d3b5bb4ed45a29b86c632905814adac4d254bd2c6e3ecd6bd2557a46b163b73298934b45986cb3184f0b0c5041405cbc597)
(pk 8 34 0x20d340471acb970e53632ff4d21a5d9da34b0cc8725294f7b5ba733c72e7bd35c0845dc4f27d0c2d179451ffb68bb5b318a86ab21a359979ae1638734453e42c5370b50fe8f2acf6c4b015584e772c6875a3de8e4ce21a0bb2b6d66fea3896ca3e0bb3dc41ca3214128d96328b49b143e141fd1a4d9d05a6cce7703a0dfd23888173db6421f0180dcea0d367714c148e0255c9b89093e440e0b45fd99414844c2f5b9bc0a72785ea63e7c5e5390ac9f5566f4321aad2ed66bcd82a05cfccad34de32e5ac7d1fb7f6e17055affe04df7a5a2ca5ab629567ab7719f73c0aff4d25809c6ad8b2514e96f9e0a1d370976e953f5349b66c50d0fd1))
(br 98
(pk 8 25 0x73a7f0362df7b8ca47ac7bfdf6c71f50775562f2ea08fac7d19178a37591366e2a4d197155b6c5e609575ac9b150dff7663794c17615adb62f759f9f60314bb8a31737e59b7641eb58cbeda60f5c8fd7503ddc6bf4e500a91806dc839b2fc022e55e1fc02168c177463811336c02159e4453d5674eb1c53676e8885efe05987f2f02e681795b675771b093577a4532c82c6a64a782cfa5f8891fd8d308c8127f170dd80b08a6229a01995f466658073c030b8fb4674ddfbc9a22c3f9b9fe175226e7d585b7f973eccf4d8668a97a8c26bf92736c085c534588a0c3)
(br 91
(pk 9 29 0x535dd168c98d518563a0ef108d61d71f6a63e9eb24b499964515028bf3a94fd729d16ade3794cb347f7f88feb34128c5ceb221bcd1466408172e18414b5d23a9e0e38d1178c6ff2086e9aff0754904e6aba32b7ac44a2ba158a63a1e5944ab0ed18294ec791c1e53adb054440628919328d960315039660a079f3f1f6ca75a13149b1506e2cb455459c32fac7e622f21fd81c0349ab415012127e8a0e2c3bfd84508bc150100d268a8b76bdd864fed90cf41e5d0a0707f0d175aa2c77aa0d7f1f02e75eab17982db7af33bac1f0cee3795656e36290d048fe02cb38d2c79859366c1756bba4c6f56e3dd05dc115641ba7e834966707d9837170739cee849a43fe0385cee32411380e6f8b0bc7c0151a5d5a5f87dd78bc93e2141ba94af6c6fbc0d6b5e776ba7c14223ed318c331f7fc4ba59782f17973c518155ebf12f41bfc17b75588adf65b6c15d70c179305f9ce33e4735eb487360b95864067fd9a2cee23a8fecca8b1f3ed9c9a69be87d64c682ae267738085f9920c174f02c6f34d7b2518f8ce05669b864d558b4f339a5937963b8507586820165c988e2f209633cd65ce5fe398fc5ba2588a1f7)
(br 172
(pk 0 0 0x0)
(br 84
(pk 8 27 0x21cf17e5f8b936af3ffc52436ef599fe8e27944ac7dca2fe4a0ba4d66f765238ad6a77069ccca17159b85e4de7b8d56bf81ca763f4c22522b62bd53693239e60d39fde43291155b158f4941aef8177159aff0c9b36cac7b8c4f32959cdfa13e943f73c874653a54e60f0390afead4105d3ec503b884dc61453cac052ae9c1adb62a6d342ba2caa5105fa3ba917f8f05ba210b82e56075fe2c398bee90a2aff4fa2c441e609bc560aca3e09e9b368ab152a5be7fafc7eba4299e6e17a09156f14d592a444ddd1f860fc59c60bd3d645a20bea6ccecd29c9b7349888631f2193c872a09d5a5d152b31)
(pk 9 29 0x1660ba697f961d29c6e65e3c0a1a0ba9629c49e05e310c5c1efa05566db4138f591507559945e0aeb638981786227d62b1edb2fd56e237a23dcfb475a3de194acb4c152774cb1664e26eef3b633bc674be6a7c7eb8d59466e1314696b31712f5d8e55a6d3e1a3af28b488284b11b3a251519dec725be84fb2c571a2a2b66c6e59199362e0b4542625b79ae9a199b19b82e5c31fcbd468eace20ab33505cfd3bd94fae3258287d6f9186430f82c3306a95646e7d13c153ec5456dc8716255567787c23baf50b9fab257c77f8c939f4dea78622ef4e535c5c170a87c97b72ad368827ddb33b9650619766d1505c8a2d120a5610f88284c2365038c489473a31e4597ac860a2d3eb1fee99e322d5db21f218a46efa7317e4f74e77d8f208d5ecb8d569acce2d06b1446ba304f959328bcc862e527eb4e8c16a2c7719ccf33b83482c56d8bc140e27aad261f354f80be7b2b6c2677058bd25759bc6f0c04a3413be956289e730fc5487167e57))))))
(br 127
(br 98
(pk 9 35 0xa2d7160ce68722fa205f73acdde0a0cc364de79b1dea0bbe8c4e60502c5a0deac77f4641e6f592cb9a4cf328be94e4703ad81ec2e26f1be78834d79f196bb315c14bd163133b2bac6ecf21cd4fb1c87f6c20723a4cbb719c62ef2f5419cc08c78ca6bc163b88522eb5b6df7e61b8c0e677a9bd26473edcd07463bef21701bb22c6c33fb1c6ecbf30859bcf38f297a91d06799cdfa2ccef81db6cf5bacbdd6c34759a94ac99d8e798359e0723bd4e6f2a39b0ce8e7706b5c04ef1bacb09462f14137106bcac8a2fa2e03cd9cc8964522e0d016740bcfe03ae53a0c77e6916f31ef1652679b26d97d40bcdf1309bdef8e099e605f7db0bb3df28ccb3c5466f31e899f1e05239dc0e5d834a516db079bc27e72c9fd3649c0445e40e539cdeae341)
(br 91
(pk 8 30 0x2b20d1893059a32c791ca7c8576b67baca3069765222e3305d4cabadcf37599cde29907881a7301cb07887c72863f2f8bec1cfb65a1c58073efd91d6b59104cad9c4fcd30773ddda68c61f929c273af14dd6f5e2277657fa4aa532c59e67c8e7fa2d0c083ab3c4a523b28f48f2f1c01c7b8cfac723b88756c47fb05f851c69fe596aff07208b93e32db09cee2f37a2cc78383eb44fbfc232fc15173cdae0207651d7e98accad343b591cee069b8bcce5d87cdead7dd1)
(br 84
(pk 8 26 0x1f49b642ad81c1e6f2d4445ecac53f4176bac8c60f17b6dee6f33c31bb4c7de20bca8b6175942434102904d728afd2a074f8ba4c1a73a3089047c864f17e4319bdcbb656d809cd598671c5a6c290fef02e28dcee71813990495436baca0d162b7de22a27769904bc0a2dc5868e65b7193c223f9e1af0c2f9b05a7f07a4aa59a29f9e8be313cfadf834a482158fb1e0737f919409ae0b170861c58ad2a459945c166cdee226d0b3885760ba1f916d0ceee305368f8176c0a0e62210985ccf0a77379dfad)
(pk 8 29 0x5c4d0bc33cffca745b7ecb3e8facb5163d7e9323b8c4d1751a5289b834b3343a2621fceea0ee394434b3c78b7ec858b7e19e68b322d35d0f8c87d6d33fedcc77fbd3a75ed3a322e7c3b6c9656d764d0707654cf4375e51b90cbca304e18bc6e0763cbbf2470a3f49e05e05cd783361284cef9e6f17ea4f53a72ff5c0aef9ea77fe63beee29d5ef04ce6f8617f0f1c77e0ccfb22dd29648828e6c34588a7d4a2e8359379cca73b95946058611e9d06a5c56fc47146bf23becc129c93b8c5df429459fba75ac621394e957bb1c1a9bfbc52e7e99c72538d8a526e7d8ac9e5733cb22b97a558e9f238c546f2e2072ece9c5c862f9acfa211d07835f6734d8ad0441568ac1536a2f2fb1f))))
(br 123
(br 126
(br 164
(pk 8 31 0x1739546ff37b1cb9a5290cc8d513f4f73f429b44b92013726eea83168766811d1a4afebaa9f660b4ea6328d3692fea0c7e1d2381c9b0ae2e721e9bdd24b76897724989fc85ab319655c8f404abc25896c68b524339af2bf9b41185158dc2a01c169642bf8ac04da7e8f6dc4d94b9a0c3aa58b22d4bb1815e52517ae3ca986794117f525bada4c852e6096a92aea1d49368c66f43cb)
(br 174
(pk 7 24 0x2fe12ffd2cfd528b46f34fe95936123761d1ccef81157cbb630065c12eb8b25c4bf76ff733fcbcda5cdfcce958ffcf0a025312c5ea28b75b9d7f3787cea3fd09fa2d6381d061d51afe1f528dc56ee20efe02eb04a3896054eedcc750eb365336e8370d0bd2edc2b12c5f2e210b369dc143c1d1580eb9fe6c6e9011d54aeb5d37e19a6424585cb)
(pk 9 29 0x719a52d7738354f3bd0692cebd46ebfa19c464334dbf85a6a1068ae2d3997f377386eca6960252e0c020d1b8b5498e0694a6c42c0b0e9fab3219712cb4e204c74115c123d933fa8e430a69acee8bf20b9c73c7769fa0973902c464b15f89c4ef9689392c12f0416f9d99c57f0a8afb1fd4530e6c6f04e1a4726d7f1ebaf4bae83873218952d3657c8e2d5181d7497c71bc92ea1eb978820af5e398ea192cb11a824de04ed1a4bd43f360e0183fc89a4da33cc3e69db1dd21afc7ae924858de3ad74dbfcaca7a4b5d06897f948284a671b9bc1e2b0f8a61bb9e72c0a1d4d639bdee9b168fc12f2cf7f9dc0a3f161e61d5ad16069bb739ee6e770112cd41443eaeb159781c42b625d1ae84b59bac7a1f2f2c6eedd23190aebd5ff3605c310625dd2f0366dcebf0375c35f2cbb70ed2cd497a943acb7fb6821a1418b46e5e4726dd4b6c65f8964283431f8f9b4b5e420d1bba548866c1d6081ab50758e862b4b88c4b85c900ae847c414423885cbb1dce719a2fedc86ee2179828affc5283cb01b6e53163aefe41c5ebd1)))
(br 105
(br 121
(pk 8 25 0x2382c65d1e543055e4fb24eeea5568ab058c7c94665721184eca357862af055962e08df74444de3718d4f1952f7e44648ea336866538466ba74943f52c9e11ab0220fefeba76752d729b34e6d4bc30dddcab1b9e956af8db11bec5e2d69add46e76fcebd26f2777b8ddd38520c6e0b8b74ba69c98466cd3a942e9798b6d5657c2e7723829a7b35151a0ca58bbf935ee27896cf3ab9bc63e5fd6582cfb4728f2a2d457f1f)
(pk 8 26 0x13c15bf639bd2e3178bca0c15675169b5d9ad32096e412205fbcab0eb86c573de42a37aba762834dcab0f857651235ba9cbecbf957749eb581e8c27213d9196cd974a4f31906a6b2affc43deee55bcb8e76fcdfe7b131d7f65f52fe162fe937999527f61f09ca798c3b53dd9e2dde39c7cbfcca7e0b03912e947e446b45cb3c7cffca847965a31117086dc8ebace86f1bf2db9de8924c461f0b81df6370ed48a6d46058f322fb5ff1c55eaba296058da92cd2908b3ab7d36961091199f33702c8255e25d58b9236e15dea19aac6e06dc4b9ce9bc7e2231f21beb89b4b791e52eeaad34330529e9c0aff0378b0d6eca171e7b6074b7b9dc8e6d328f9e428875c3345aaca74d34e3255d18dfb2322328b4d3f496a40b8a0ce18164a4d67cb))
(br 172
(pk 0 0 0x0)
(br 84
(pk 8 30 0xe22986ca538ef5f87dee928dcefd596d060a9cd4a7e92ffe2b3bc3e1b93c58f95b90f8b29d22e075fc8823573655bfc2fce07f3c3408dcca42856d7089ba6f15bf0731cdfa1f015cc48dc4ea866d14fae1b7fd9e6cef16a0d6f906bf25c66433991cf5596a9fc7352a59a3f4ab0d41329948bcafee9d8a0f86904a62c2b03ab9b2bb10a05b9cbf92875339596a86d77de2d9b29dd2e9c2b19934575627996946791d3135e4466c0ea52fd0cde6d058f85eab4341088acdc9bbf0cae2873615d2f27fcb89ea52fd56d31b9dea788a92ad94ef298b31)
(br 178
(pk 6 31 0x5bf9e5fa6dc5e52553cb7d82030cf30391c9aef9dcae9ad4acb0ff5d8e83738c9dc49b31a118b5af358e691ba73d12f51cf9c82fbd45069ac346ee9cd7524de28578b28c757f)
(pk 9 34 0xff28dfa11cb1fa82295b32e69a63a17e295716658690c70da5e39ccf312c450d6fd5816ba4f34e4325e500d18c880a5aad0b3a43011a904fd1b9b4d382de5460d55fa8bab68e6716d375c025149916befc5b01afd69d59059382a5385ffbcd1b9de518dcac2b4d9357ed30f90619350e0c2af8ade389b37945b0fbc8ddae8622c7418ac9e06905758e47039e6c9d26319948aac76acd6e376119ebe44473baf04e92b2d4161ba0cabaae18b8563e51eda24224f12eef90d098d3cd9d015adea49b391c6a43239bde44f29c167ebd47322972b039792e2b793bd6ef70f9040e179bc4f5bb6def757e06b1c8e1185d5a6f09dc5956f4477c0909f74348ef05ea758381344a70ebce39ed8124e5fe04e980d17e90fadd5a0696fcdca7ac339cb4092af9b4bcf17eab08b7ee30f142fe883f42b716572ac4b33b9cd96cee6f43136ff4b27a249bab6b9b4b521d69afa6569b4163e36d2936bf01ace826b8cc9a7e15c5b14d7e9c06eb9bb7e5735d48cf07cbdc4de8b2bb7ee700c6a53e40bcda5c1cd3cb25c757f31))))))
(br 117
(br 126
(pk 9 34 0x1fd4366818065b055ce6f7cd72eb0f88353c3908debcde27a945fb9af4cdfdae29cb30b9edc050d1d05bc25abaeff8f2feb7094ea6b83a5ecd6c70a1f3680ae6188424421f9f034eebab1fce084e818c66f7f43e97071dc5e5da5d3e319a73698d1d4f30484a56148539c350c4c18dfe6cce39ce99bc0eeb448fd7509cdab5e5f96a4d8f825e7261b090545bdfde66c69b5e8107c12933680aecd8ffc61421d9720c4c75aff2f0c09a9e1f05b3d8e1d86929a6d2ec8e3f0104a7d2614d72ba2430034742fa39987a4f3268682a86021f3e8ac830a072d20cffc23b87c41b09e6a5963be3d0f593e6ecc28e7d02959d67714c8347490fbdcdacf7f9f66c7e4190b082aec9b2d0537aee4d85034b43284251300ddfd6f0cb587408237f4863ad70c4b4b191e5cd326ffcbb23bac143e1394e7430e9ce268204c2bada6432bf23e8fc75e55d452cb46f4b6933efcf1495e0d21ac275b9c6afe03a8afc0b1c9feda659298f4dfb90c4397093d9dfd488f6e9a1d1486a496ee601299b034b477ade4c97299f149b5379428da06ded290df78839b95b186fa7f02dfd454a56194117)
(br 151
(pk 9 25 0x2f436c625698250d64656e27feeea6b9af208fab22e975ff0812bfbfa32baed873909c20281bfa12b8d7613448066990c2365ae5ff0a4c130271cf8efeb2d43e6218fd9857615440f5c615fe26299eebb4fadc84de1e9788709c632872e06bb8840a26b505cefa653c2e821fcf134044d56cb2d58464fad35b87d441c558b9f33e626c78d5e1ad6140517d70145d756bbfa65819da822e76e104284b14630ee09179f1342aec0bb6066265e6f0f8253a7d363d3503193e9decb71a184c82840e7e5ad4440c087e75e586d86ea2514c646bc3bfdfcecc18c4df7b604a8964fc5c5ad5f6ba694e227ddd4efb3c7e5ab787cde686eeb937825d26595f0d39825678a67e9a9320a5c091719f72d6399fa8d6299bd26415cbad3ef9a5db7a65c96b1bc6375739b375b6c52b52084efe3afecbb3ee7d2e3f19018862f39ae59677866cdb77f3becf6380907ee5d5ddae9f2ec77fb0fdf30939c040918bfd723f6b905d30cef131af0e68519ebf8bca465feb90a35edb017f4de319c10ce981b45f63f07bd)
(br 121
(pk 8 27 0x398291d5659a943300cbb6508f347323fefbf085efb2d57f5f9852f65c66580d873cad3629a72d48e0b63cbfbee116b8c4f3eeadfd09986198f58bf0582a4a77a06d33bec56b94ea53a71ef04bf8cc17862d13cc35611e32b8abc2e7413ecbb0cd8acb495f7b28bbc7c18624d3efd89ee3568f815763ab5d7232eb4fa4dce2ee6de426398b96a1f23cd3285f8c173ff287d5a2f0b6287a8205cb13cc22fabcf0ab3bab4a715c5a137f7fd2e63cfb0725110060985112ce7e94e319171c37372817ef1f5040b7f0bdb6675ade59fa6225fda520b788e9320b2afe3f243b850980b35aeab29c7505e5d96b765cf0cc30fd1)
(br 116
(pk 8 26 0x16bd6132ed66862febf4d29e8bddd233d0d3601b9c2705b1f855af2132c41fe1a29301efe1469e7aa62dc2aace6f74d921fb3d569a0d6dab4265dafe31437b99d2573ba5bc056b9df864341bbc5ad4d9338e952ed1bf2944ab91ae34a2ca393a73ce90284c0b7f79211c814b9b5aae163a3663f199459e02179217ecfa35686471d4a71c99d3e932fc1a9b5934e77adcb51442cfef2704bb1f90db4f6c30f59d5d3fa06b3491725cfcde4d8992f3e7708a7ced5da4de7def41dc37282962db03ab57f1f)
(pk 9 41 0x67fe1d05591d4018fc12473cc0548f355d3f9fe64ce57c156dde8f535643a6d1d4bdb763d12290a0fc16f4ce07f0eb635908c123a82a332f45705569f4da3d0b846d8d12538ea0aace78eb679bc2291965d8f3f215fcf7a6cbdcf0575dc62f7082969aebdf0405cfe725c019751fa4ffef4ff04e78cfce5f78eb5659996f56e190a02d77f6493445ae0a9df05cfd36e37826781293bd7e7f9560270abe00ffd246342a6177cff53a17bd30ac85e95b180863f0b8cef990a0577a260c29eea2f7ae5d3e67a392e129333de655d68082a24b58281c6594041555c9d300b459eab975c8061f95ce9b58036542db7935c6412b7d72b5b6dee6f65134942159ca0b82e7f44cf78264b204436b2df6c0a267bad7366779bd0083a14c4cf1d2e09b462b2d325c1d599b9ec7a16d966260ab94dbc9783b98f5fd8188b43a1564cae4257f52e468a62f25dbeff0c55f5962019dee3796d84c170afb4109e3f0541b3c0e5da7c03793cc8e7306a4d7f491f)))))
(br 126
(pk 9 28 0x1fe1966e0ee9ee0bc1afdf7b4c8337194bb834de3c0be3fa4048bfa9840b9bd724bb924754f82ab97fa9e778531fd380a77c1efc0de0d364a9e1f7f84cbf04ba5ae5e1f46edfc1a6cbf75825ae5a05c130aa369cf8c6bde4d57cf336a22d7f4d7775fc3ea79bcce3a055b32996497ef24f06f25045d2f24c2e094c68b544e62bbbe0182d9a37921baec2fba827124f85fcc19959c13a79052c7320dd4fba9bfc1ed35d4a52f0f8f7d15985e82894b26851e9fa753799b16eca96b344b63fe8ca77bfae69f418b46ea24db3095a62dd8abc1507add5f3cefcee1ce9ed8c274495f36a7cee0b8f18f0a3a83cee4102899764ff91462e0b13a29b4cdab709ceea2ca07f19b5827bf06e83fd1d24ae975af949e3cc37d72ed56ec30d957291a6f81b7532fc277bb4de5fe1f1bffae959bef38c3361bc92089edf9752dfd0ecb9952e837483ec796bd2c973707dfa770676627978d7258b57e2e0cd07fe5d5ca5d46375fc3e19a6d04bfaea88661314c6e49c3e28d857fdfc185c296b00c2ec3245d2341e350aea605cf7fa24270542fb70f96b410d44fcc3)
(br 105
(br 111
(pk 7 22 0x9972fb6ae1f5fd2ea220ae41622c282d5cb5088f85f9437190a0ff7625889898bb6a37441173ecc78544866a30b535cb8ddff6e12ccb6c262f9a12d46313ba5d7fb316e960a458aff20aac6ae2e1306c9aab115fc6e412e98e1fc4b16b7eb1efb178534e5d92a0dbf3bb8d5637b7cbf9045fd04576f51b0fe970a8656ee721f12c82ce6f111ba9c85c1509f9)
(br 103
(pk 8 26 0x18f7df71b9e44ef6a27453368bd4f16ae4b3135940d9e3ed68ee2516506fed31bc262e3b15dae48217973fc5d8dc2e135282eb57fae5f609bbb4c97bfb7bda8264ee525c1377a23289850633ebf8f8571a615ed6dab73a46a29758c7db2fb057b5dc972d305f9875343663b6675f64f3be1b56317858e5dbd7217517dfd231bc2fb930cbdfc6d1d5782d85f677cf31bbc135703f9ef595da9362311e82cbb57537b5166e6d6135fdb62ddaa6f8d7a8a6d84bb379630180580d37ee47c2aff60a976987d96cf32be9df2e4c6db1f556c7cd976c2a7412ed6b3b731e625ac6d76979f74412e7bd79f601ed8c11f3ec0bad0fbb8963763cfa9765fb8251319f9d63c7a35e4f931f7cdd)
(pk 9 28 0x5974172c8588d6feb0fe29965ccce49e6a6f816fdf044626f85c47c627258cf34981b5ce74cee28f7b1ed5ce34b855bf64639aeb3a3d2bf5605308776ff083fb98c8037bc261724de61f55f06c8ee3309efcb1cedc5d8f82ace8ee2782cdef71bcc43ead6d8bcb313678e6ce472c73e5d1cddedf8ddc7d4cfbfef915c93629694a2dcfa67694ed7324a55e528544ff8fa152edbe052bc7dfbcb52974dd3b7ee36587e85c794a77e28b38f2b5f7dc7f6e976b5f6f20a3e2dfff5d7b94a55f561dacb34bafa652bf6f8aff95bb4c13c502bb9919e9e71e172dfab02d137832e8b1f94f8a6b596453094d5c0a87989a95657f16b99e72f3a674dc06ed63ecbde4faff09c6e5ac4cb1ac8c9f73e01b3c3e4fe54bab57fb7c9314c5ca25684d36bb5fe260cfb51b2cc52c39d5bedc6df87e9f5fe0abfa9f733b47ed58aece92c37df8fb7db371f924efe79133c8b9265ab941)))
(br 196
(br 77
(pk 8 26 0x29f9d089c79d3e9de186c969a37fa9de196534f455f1ec6675765390d5f0d79b0c284434e8cd3dd866d1ebef3e9e6975591ce6775929edf4486359d628bd2e2c68d849a1231169dc82b30cf3399b87d8653bcb15257dece8b473f53daf19049629a2557365d2dfba2f9a0aadca74275c816643e773282ae848d5fcc311ac9be5a22795d9754e732addf3ce0c4197ef73f43ed3269b9370acb8c83759c568834b112f7deceacdd0cdea733b894373eae50ca75bb8cfd24e2d1153c3e4f)
(pk 8 30 0x3fe684d970a8302b9937a9b1596ab17efd4d890eca9462cd1e7c622a7adce69b1593702caff394fd3093c341329076b5947fba4355a94b53bb4c82220a5ba9e6e3fecf3964bbcf6b238b84b85b2cd39ce60b498efcb905a677190939ec82a8333bde39c267c971657eb5e9b3ea4c126f14dddba98b76ec4fd55a94bb55aee99cee415d812b24dba3e27cc89e9b2edfe591f0538d058a21d3eace726cbd6fb8c477d1c706bf2df1f52aae69e8269720866373293d5acb539841bb4e88bd96e9dc3a252adda7c5e33a7c8e0a733bb2c123d55a6ed60a0a9fa1d058c5b62f2ecceb707a1b4c6783016d7c6f5e093babe12e105def13c3e09ef7aafa982e0a45fdf24b))
(pk 9 28 0x9f9be5f40aafda6b71926e505c74820adf8ad3285c787f2c5d9a171bf194fb263cbf0ba8c5e3ef91397de41558a6b77624de316cd875398bd66fbc3ee920acaacfa373d269043d7d4d80fee6b2c78172f9c59dd39b8d96ce56bfc17b73ff2956751d2752fdff34d7b2758f96e5e4d1d5feabb328d74dff659aad8aff116fc5e822dcae32ca096987cabbfdd4c0b66019dd66df864b9dc4a6563dc647f1c6466bc9c6051f7f4eedb5ca5ca99dee9398ae6e79d73297a9e3eadacbef0ccdb5fc9e0cc4a71b3aac17e5704ec9057f0a371369eab1702ed8a361fc29df28821994cab15fa425028f89e5df217adf057fb0c58d3e0bba3ef49e6410bafea37bc05bdee6538e3f26e53d76a11ea63dee367058dd4defbaa333afe2f3b8956b1d614ab1751afeca417a4635e68e82e9f559ccbb553911519a75fc6595d4dd5c4123afecb8fe0502c167d5a671902546322e39f5363cee7bb4f2c5e75e51efba20aedff9c0ef3d90df46b241106e82d6b2d7e57f867388efbf286539762d39e8c123994cbace058fcd8a796f910b5903f91fd35aacafcbe13151)))))))))
(br 165
(br 127
(br 98
(pk 9 33 0xeefb05652ed3e3277616735243792ed55d5c86b3cca7084e6f98ecb19bd4a7cf316c59bf07b2cf323fe3b3dea39e3d34cbc50b7f6cf3b863ca7e3486b46d0db6fae7314e63ee78a62c6f86e72205067970618e7e078c12815ce6caa8db6c5a42f55165b2b8cfa863921b27c67aac52f0de35cf4f976799c1238bdd63b82a7cf323a4b95dd9cdc6c53726b9c44c71c79c28c70b47cb17811fb4d7d339dee77308a68941a2cb9d6d0677b2cce65a3c598f59110940877c94f7b1e018b88b731f5162fe73b155371e5b11712d20f8d0c8b3299013ae19f62f1290e360680a6d951b427d206767765a17109f4cee2322d1146c2e6a6e6a4eb052d9b517ae48ee3629766fee137c41ee38d9de7d4fb14bb1d809fa3f6d88bacb65385ce9628dd888dfd504c70a4bf0f2afbe6f388599e1a7dce1db9a4a43199b418bf4188e3c8b11c571853942ed7c51378d8b6e6db437d0a40b0a6787bf0fb1b1f4edc60adf8bd57d47b8b8280a4c8e8b338356476768066511422ae1e46fef3299d48c7c19926efc520fc702c1f0c9b46cde3b432129e586f0a836b)
(br 189
(pk 9 29 0xef8cc300d4a00c28666b0ef99a22154d9e148cc35b1088e58761d95ec9963b1d56b7cd4a01b8d648f16c716c9d6283316c716b2dcc5245d5193ab8062d0958f7185ab73e3df0a5890a7cda2f52b3d8adf9eff1834f3239cc3c028622560ecf50c041a2de2a69b8847e8ede4a7719e834e6228238cac7642cf658bca7433fea9c697ef241235f64f0e9540bb277c842153ee670bf520247f217ba7cf3cb398fd65b8d7ea77ce6679a779e6e9dbf591d29e521d1e911d23b8e590d26997ff4a53994154a3b0296a7e2c1685128326705a1cd458ec5a56016aaf8d7f5953475d65b2cbdf2c9be1d2b29c630b62d6c48578dc7937c1a8b078c7b27094938545a68e90f1816e2c7e28ba8b9d3f6cae363df4a51797e4f014750c1a02538b4b3c7a242513d1663ce69b4b2533c87c6eb2e4db440bf6775becac78358a473e89e89372c85605aacafb8677a94a771218ed8fe33d71c2b1286406238256c0f278050c563b22c51d7c59f40a3bf59b8b632e7af814321ee277beca73e834e68185ce38e8233)
(pk 7 19 0x7e8253ebd57ef29371328fabf9f22ccb8ccb0d4a1793c174106a6997dea5719041511036024dc56384a8b0a3e89e5a1db9c0d834a74f8bce6190a9b93ea3720771614b917e307b6d5a2f15e2bafc5a93ca73f48bff089ee56737d02a09178a02c4f41458ac2b9a41e290655f3603f8c1fe0b9cbe62d49bacefbdf3b38ee5fe1bbf5342eb33573ec33d)))
(br 137
(pk 8 32 0x55935ce32ca77d96f736ba73b60c96cf20f2aab14de41c6c832f1f4b51641d13fc2a55812ce590648dd85bea84f310b6c5e3df26c716324859f02f3e0d759df28ca84ec217d3d0dafa6ee30082f252c772d550be2c42219344cab30397a142ef98b46ee31ef390488439e14e59f45a33eeba27848ca46fe653e87862b2112af3cfa676536879265713d0632ba176f5f62f656589e8d9049622637f05edb04f1f724e4c3003832e40b3e3bc5a2f937f8dc8884093e2e411d8c877450c742ae01863114d53bacc0feb227e2ebdc44d7c23567a01372585e82fb0c850bc341bd4e69f2b)
(br 141
(br 111
(pk 8 25 0x172b627828ed26315b17888acee4d9b3ee7afefb6516c5bcf09758763de17c9fd5ad66a28415e78792c3110d94d82b8b6cb6bf87a2efb41176ab20495a8d6ea62d498b2ea67a6ae21adad961d0202544157364fa0f10b79652c37d70ec89d23b9b2cc19367f9d88ba4de9379b5886fe41bd01b9b74e52c7bec5bc556b93fde45cfa4b1b85e823b368b356bdeeeceed7d55f6e72b588b2daeb94221a219db7a80dd924cad7f92717b)
(br 77
(pk 0 0 0x0)
(br 179
(pk 4 10 0xcb2828ed26bfaeb8a7cfabd)
(br 161
(pk 6 26 0x36c271d5d7587d93758775f44acdc6299dd7a45ea311967ab40eb2172ed1368d48e0955)
(br 121
(pk 7 29 0x2da7c74329634dd13d5667f1888123498df764512d9ebe8b26f940a3e350606c6258c7dcf6ddd3684625c9ac97425ad36f5f2e68a25fe057722651716ec157191c8224c29dcfa9f0b999202e559a060a8ea5b027f4cafa7980a4d448eff19cb)
(pk 9 29 0x5f2601a3fbfa830b8777d42412be65691dc4ae31bc0ec518b86cc88fea5e24e976716f7cc6239f38efe72fe9f483326959b5c313bec76bad8844a38cff0dbde26fb14d38c94a8d6110d18f884ae33ecd63fb0622199f6a616c179dae7d1896263f23b234ed771b14fa06cd2b232e90b9042c218305a7db1b8b86d8a74e0d65036e71f5dc142ed72229c9153a49cd79d0ec142e73f127cc566d710912d1cc73a12d70d94e96308c634982cd4a2cbd624f89dc659edb56bac6a5d85ce21297f9031b9631e2fe9b566f2e7245c62589408cbe238856d8bc0ef244a9ba57f1abac84938a49cf2fc96090b43ef5f15d4905048d5e48e2f62de92548c542e7831667711feef5542edb178282af565a0ca56c71cb0391c6aeb0490bc96c08962fdd2e2ba7a4f0e8b602b6d245fcfc4da03beae5ae71c723908244f71a08830481c8e1d23b918f32b20e58dfd5d7918c12057f97968b21425048bceab6eb1feb6d7172c42d47341ff866246216dc81c28bc0b75dd9c17582788f7c98d42fbf9d62d789bdffb62da12e57ab3446f195103bac636daf5722d36aa9dc8ebfb5c6b94e77d699b))))))
(br 167
(pk 0 0 0x0)
(br 117
(br 151
(pk 9 35 0x1a4091a5cc296a9ad7f3db5f075d7e62782d5641e729c6277c3329d23476ceaf4095e8117ae47e048699b1cd48501b2b81564efbde059f2ced8173ac7aac89cf0e76474b5ebe31012abd8fc7782afe83a264fb1da697a3b779762f42014181d7a442feac0dbd1139f5f00a0c153cd48063b212f59e7b31077032c619be647f3f35f278a741e328bedafaf47e092f64ceeb33ed3fe4648d3eefe738399e694982c17ab798447773f733d05f42c851fa95ae075fc6a58c65afbbb4953f7a3d6d9f5440277c421a9b546ccfd34153ded72d706513d528175f5210a934e7d52b3a3d932f47fc6399d82f42cdae6440534b34232a23d52b8c313b4fb6cfb9e2cc0ac86a6f7cd7f7f81cf7a8ba98063d1977c7756058bd4a42d27b1280ea570a1d157b2d4b5cf605fd91fc525e1fd11ed479c9a3d01b6d9e18f0a645e03067ab8142eff5c8c40a127bcc8670d60191fc32db17b782f8f73de82e0eaa428acf61b5498bec6ae036d8a4bc3ac79339c1619834d88cdf014c4ec67c186356fb5fcd2b9422fc9e55a0c3)
(pk 8 30 0x75b2c194e8062d2ae355fc62b9449b4b51fb5f3281049e6477dab45d806b5b2cd27571bb111f8ea2d33975ca2faa26d56f11c1a67bb9a688d2bd3b10754697336809e6311db5f0cab5af80e58fd7e32b2ddc0324cbbd6be493b2379c5bebf6596aa2bf8a206f4ab928075f650f49e69861884195f38b8fdb6aa2f036739d9091ce60d2a90e6c56053e05798149afa890e907c6cb13c1abd295577906865af98767b1d7062d2edb6073cc76d2252cc2756b6c125d8bcb17f82a0c763e95b2d0c85248f910fc9ec56730541))
(br 151
(pk 8 24 0xfaf60a1ec085c14c82d7d059f05bf60e4666228c3ba55874769b719f4b53045781504a70678f25b5f8186e4105cf1affd82894091f7edd6897fb6c862505f3c14bb17fb93e09e70257b1173b98ba7e2f27a0c4d7d6fd4f3bdea37739ff0c4f4d82e62db5fcba5e3b2889486830a33e6f9eaf32e68a9566feac8ec636bfc673aad041db6bd9eb9d726f7bb1e1391c7e0ab3aa7bd4627719171694f1af4d9679c2897743ab5e184adb1760cbc86324f69)
(br 126
(pk 6 21 0x7282f2b32d5fe473cce6819e4878f01ff9d3657d64daba144f4d1d95476473ccef1ba06962ec1a48b4865e253c8b926e79f339f4aae91b42e551)
(pk 9 32 0xcc5d93596198e6da14631abebea2eb07b5f29249e9309fc62066ef671cd87bd2ab1725e3f23566db0fd8d2c60f04bad2696494126b9d7e268b96a927735f2d728efee368e47bfb031f5ad4bb678ff6c5a86ef6934463cde95d2b32cd955aa2964924d6a08819fa35f4558dc7b16afc37cf7aac8d4ecc9667418bdfe0f5633f650f42811af34e7d31f7263d06011e85cc115e7bdfd592d4dd664df26dbe3f3eaac2e2af71c913c2d4900a4910b8e3425065cb57d7c3bee72cfb96d8c8fc6edfa588d67ab4eea25facc96e3169b481ba48893db3b41cfdab45fd1009ae44a325c69ab2b35ca76ac56dab2d6016d71b7e06dd2cf498abdbfb5698c929fcbf14c0f32ad27bddd2e87a35771c933dca06eec120205b33eb9c92647bfd42feb448eef617ff9eaabdb1a81f7f0063ffb2ac7e2e830c5be5a474b6fdc6833683c756ba6b7dead1c724290c665cc94375fa941193af86f87f748ec2204b33eb9dd7a9edfef71294e078930d069f3b88392c7a6bd5961d2be9f18990ca1dac1e49e733d7e499b0a0509218ddec41aedf4b593e7f97629b7eeed4f15ef7897d6aa37a7235718082417ec0e4f4bc22831293e7f44a094081fc64af9ff9))))))))
(br 120
(br 180
(br 163
(br 119
(pk 8 30 0x1fe64410d2efff4636dd0b7acff471776bc440912cedce93c47e883eb238c8e7ee965fb389247518c8af3bb9d50ee19d6ba97ca34ba708f4e988235ef2eb737394e321d4345b630ccbb74e6d6576ba5156997e753dc4b12fcaaa7dce1d646928b4544486b5af304b625afccee71208ff7a24727ee3c7e9e9e092d6bce9ff4fa91a4b276ba82a595d982b5e2bc417043b6712facda25bf4519d8e6d246ff896b67abff288cba7136a8908dce9411ae815ab5a739df0e8d4de3d2974a7dd6b5e931691cabaea1ab47c4b08e9549a59bb2c677cde5ac7cce2eee9b4679ac644b5b19c744b20e461df38765b0ccef9111cab9dcdb4a646a5591192291a971e3a7c8b1a5c33fd9387cd3907dbb5f81f9b3d0336916fa4a9a7d2ea58b31f15b7)
(pk 8 21 0x35c6e5af412cffab5a61fedaf48473d4a4d90f5defd59550e2c375b01a824363c6a95d252753fc3c55a2d54af3f3fcdb5a7a568f8860fa95fea99eaeb9d361047db541b1e1db70ff236633643411b94aacf54a5f8758f7e92c1752c3ee7ef873ba0b952dc88e63a39c59560225c19d9efa2ea8768d92f5cd71dc303555a6f71d9492a935d434b33cc58f0ac9ff591cd054a3e706fd652cd3c8e37a372439c59d877c4b72af22c82750ee19a78f7a94906151b96e960f69))
(br 174
(pk 7 25 0x1ef7404be220d5b897e2099518b9c0d3225cf96fd671bf823eea8c6a317531cd52aa38759284b19769763d23c62475b15e35eec12ec392b6bc977733cda138c6aa1e17cd2b5ee718d7fa569bfd15)
(br 166
(pk 9 27 0x1923c495736ad72261c71acf5f0e2ad82523910febdda23873ea43b9afcab39972563b43d5e4d88ac87456522fa4b9c751da4ec78391cead8f7591d6c76c94a3adf70ea86c3de1c0d76b1e38a7ccfef7234b9976c862b2b63b6ea0e5c4ce76e79eeab81a27035650e257e2bdea3bb5e5687acc0fecc5f717de1f96dc4ec47a59e49c39ea754905bd3b49370c871108c37be9517c8f717de8aa8d8e927a34a1d490e520f53ac873a679893382d5a32e7211966678314d1e676e4fd3491c2b8d8fcd5c2bb234ad8d27bc0dbd4447e7eb9d2477c45999d1e9323ab5723f3a864933e3f11fcb9dea599fa58d939dbcf2b1a9e222ed19d9475a7935066ea9e3f9305a3cf4d1c44deeb738ed26b64180ddd3f4750118d123b7af12f975c41feb5ca24baa619e4ce87ae792ef12da36861e01047c4f363dea471fa7ce60ff7c9f5d5fccf495fc05ea3af117c8e5cace181cc9a33dd0d8c8deb916808235cac6abd30b47c49b974ec9c047647168abc5f5b10b7c5fad355a190eb5820f954b)
(br 159
(br 167
(pk 7 23 0x10f36f05f319933ac8625c9ba8f218788f1d0ed4b9f1251ed25da30be82e70188e512b77fa5c943957aa8d2db6319629323c7e894f975a530d8979e326a676be60f43bae5c1d25bdaa94bf069ef7cdea49b3a5d3e377e9a6db33e8cd20d0723715)
(pk 9 38 0xd30fb06e512ad5b96e64ba874ce4ed15b7445d61f4110eb9baeb239a6b6f50cf767c45152efcc58cac58edecc19925fb4e5cba97d71745f673f4e0ab4b68b4571e5d2b1eb1e094faac6a3f4923ae4b75ca0d1e895d4e0a1deace7e9a48dad85f5ba1d30d9919df74a23caf2dc7c444bf99f6828b455cc3a75be74f0823eeb46ffc3badd5bee7bdc8ed63590d92a439b7d8097ee9c76798fd1517d04b71f11e3aeb44aea4a9ef26773a7411fa37fe5bacf4ce711f747e1d15e3c7baaca618ca6b7ccf35acc69a65c4a97d263fa7d1858f4d5a875b823ff071a43e3ab1c0ef51cc0e520d6b87d068f168d53e5b1153d1b1fb1511e3ab70f21c3b55ad3479fa0e73cd35b8edf333c381e8e15a192c8f11d7088ccadc7856d374438fd0cac8e69188c81b53c1e2d20bd58e0d291dc6c478ea2a6e12cdc1f208eac6aadd8358e52418ebd44b2fa49cf36069fa41438f54bc7f671a71e0c6a4904fdb33b8ee8e9e1efcf46fb3f5d4c4e8d462329b304372b20ac64daeaed4a7c988f33e745d438ec3b06920d291a8c63673c59072e7fa2e2a33cca5c3cb76783c89747eb6bb))
(br 172
(pk 5 13 0x734b4973a7d0c04be07c389b873ba9444da4bba2b23dd61f)
(br 186
(pk 4 13 0xb96c6f99cdae3523bad16228a8fc0e0f)
(pk 9 31 0x9620bf6549234cfd6c316d54613857dd0932d85bd564bf114b20809497c0d4d8ed4b14c1ca087525ef8bf9e1939a3ccf2597e22520d23c9320bad4647fba4c490c9f74eed8717636e700fb8346e86d24d93774bf7ef10c92b254b66d710d05a6cf7591e71ba2b259a4443c027bdd5d9c1219be547a5d83d6e17ec8ae5794bdd669b17c1b0e436912c5d95add64c85622634f337be63723ff496453a469b9e68f0de94690cc305aca085f43a9c870712d56b25da1c76a56bc917e372ad26558f1769647fbf74379f5d54f382138964343dd2090f2a15addfc372af3d4a4917ca4959b12b0c2d2c3acf85f139250d1e09c7e64870eeb12d363f054ef8ed0c6e32d25ac3ccf24d196ca474bf877a4119b7ee874a9eeed4f99e950f09d30d99fd673f7c31a822fba701419497e697ef19703920dd5b9b182c44be5b494532af77cc6959a4a5475d30afa54fa9e076d236256ea58ad0c44413721878a34b437e81eb4412dadc1eb3433f46ed715a2c462a16d5703b314acd948d546ce91e2b11930ec8315083c79c2dbaf8990764a8c56c65278889491e351f9056456865326da4f3388116ee5ae0919e76933487acc8e77ff)))))))
(br 205
(br 158
(pk 8 34 0x1dd181659df2ebd8f6a72347b477fa48ef9192e1605c497ca3a7974fc2fc6cfa376be2b11ceef76ba4d0638d1ebb3d44790aed4aa4e70d0bf741f38e8e6c3b97dec1aaabddffce51c92b0bea38d8ba8f37176fa5d3ff223c8df187258d647ed3448beff2cd52213ebb2f8484686e3e9f4922837f905f31923a8c52aed96ff2fb69fe0891a3e8f0f1bc4e3e83df31f8c9ed676c06ee323741a3e41872a8c7df084f63f114383ea8e9ce2b1fa368765c590e1f5ace77b552ec8e0f09db6a3197be8bbf817d2c62f76b8350e4395d1a5d7f21cdc1991089e8db77c921e6c2192d32ea5954beab1888a6c120f6df915774475f95176478be93059df43a7c12cb194aa3715)
(br 162
(br 133
(pk 8 23 0x49b8a5c0fa491554f83db63f39ca6a336ddd8c4ed0115cc9bc4322f601558cb4d578dd2adc69e8303d4671ad3448c6fb7cd4f4da4c7c1ea3191a9dad33ba4bfd728904c31f606dce75180a6d26cbfe974929f93e205476432b07c18bb07cbf90447cbf00d1c5403fc866eaaa8f9d3692199df59651fbcca308dd41bfc2354da3f08b4dbcbb94a369ac9b4271f874efb2a4dc43c6f0939cc9e4e7a35d59653636d1f82408062ae647)
(pk 9 31 0xf2ab3b6597e872a274955b9ff9489567a2ed4065d9f1dfe20efcbe9664a9dc548aa1192ccbafd6592dea3d5215cfb8f2e8062a43c621a2a1f4d6470f217119b24a85d9b61ea38a92cab227632bf989ef12a254af4f3bd56113d6ba1813c67d21295921c55c4fc2c55ca8e8122c6c8dd4c96736db2bec533ba4c8ea311acfcefbdd3f8a52f2abfb89766f21f7cf3ce02bd73655067f6474bafe5dc5a0c8377a1a7cf7bd4334dcaa5dc63f1db1eb2e7449e6dc06d7643659105422e73be0ab1ee341d2877c5ae259dee6793bf1629f2a778882a199f5c6c79fa97591e9890dc5ae3b523f4745d2b027f4de1f431fa5fdf921dda1eddd1f84e897cc22b1a9efe8064c4e8d4e7b75c96c02863f5d0f39d64c866a82376fe2ae1ade5cb73e83e7c0107be601adc887bc8a0657c0fe8949f913a1d2daa8c8a7ed4b21187248ea37b))
(br 166
(br 106
(pk 8 30 0x239efd92ff448d4561ff4ef528eccbf29956b89b2bbcb1e04a347398952bc1ac8ef438d8bb279c933e0ef291d46f5421fb8b483f7f2ec475d5b1e4adec470f9f6ebff11f3c1f5d9f6b69f3ff88bb05acdce5b111aa7dda0fe9a064fb889c0fa3c483e3b73cbab57fe52f92a86e23ff7c86690f0b1fdb29767db3d722d5661c98eea9e6700c1dfdf141834e3361da268c4901bae72baa24b5f174b9d070ce75f87e8e8f)
(pk 9 29 0x1d3c9417e48cf3617ecbf403c6293a9e4ec65fbc3442578c1ba790f00548ec577a924ac6366ccf2a257fc5f1d4f35af0796a01b35d71f3925251f7ad50e1ad20c9ec1fc6b6e226d65d3a065228dfb12494765bff03e1d723ed7646b37ac300d1d43b2c7fdc3a7ff92e989f92332cd59948b1e35eacf28f13963cb6338f4be4d8e8a69e218b0e6ce5629159a6189bab34a1c56750769a48ffe13b8a4d758fa307a1fa70e75686ba3d43a5457ee17fa341a06cf3fdb57eb4c7c1d9ef8910a5a5de0de92e4e7fe22eee2cf5909c531d41e33a39ef74ff714a8af499370652633acc1679ec67472cd18e4930fdaf01f779c36730e1ff7e3087d7f709d26e34ebba8393bd6bcf660b3c1febc0fddffc8ee23aafee35d55c24c3ffdb5009763f31acde019cd6bcc143aeaea13a7c1ee2f983931bb4f23bc1fa30e5de24abc79369f33acb9c8f717907bd7aea55cda90b3ced09d121ffbe8b2d86801870785677dce0d23cadd7abe67999c56ecaaf7af33cc92aba33264394cd2bab1e0789c931918c5355cf9cf863f87dd3af378a622a791c7c0fff24e256abf))
(br 172
(br 161
(pk 8 28 0x770c9bab3be0a81195f3a7ee84eba99cde5382bba064c7e77068096300cdeb716e44fb3e0e4b1ba46b939cde6a1f94ce75b518e7188fae9f4030e547d64ffa9462287242b0fcd867e46da58af51adc27e2710f208b63a420fa191cee2c7ae6b93a0f0e50e138066759bcaec6ce75d33a8d0ca7794da49cfeaba9d387deec7bd5cc8e79059d93e0564e2410138aeabe4f9fa6d65751d83e84c65f)
(pk 9 29 0x4323d46c7f4f9ee97ce7bd59f58f113a9bacec3329d39fa54ab58d7d9ae42597c1fa315caf912be64cf28d86893e4457cf39b42733a0801958d43be247803139b400edc7cefbac127582655942ca30f0f3493e6b6ca0ecae932b518672a12f8cf8244e9e43c8aa1b39f91c5aacd7292b25cb391c1eca6dba11e3f5d1a98be0d6b87cb19f6ccb71f976ba9b71921fc54b319856b7e48ea3312588a4cee7d3af21b528fa367f8654b54c7ceee60fdd5af02fdd73b912717e6b08e1d1f5b3fdb45d5b91d1b7be967d292dc345b5fa6b3af558ddd3ee11860f896bae9cbee1b4d64187e36ab08c33f5d2d5c595f973e4ea16e76933e8f8a9f5846ba5b0a877fb92f5c77bfdaeca8d8ddd25bc375c3620fcb63e4b5d7bed77598924fd7f8cc1e842b10cadfce215dd87))
(pk 9 32 0x46cf6d300d2ede3f34808ef8864e75ccaa6d2422ab5cacd1e5ca082a3b78a36088cbd97ee8ab193494e13b5346c3c4bfb904417ba2476921d59bd9a47be717e5f3191b431a9ca84fae158635d15c34db9cd22fa36125d1f0631f34cf93693ff1974a8d93e963b0107bad0dce37dfccfba975dc2fc944b3187dfe06acdd715b9dc757f94e025f1d8f5253f4770b46d361186236447493ef9fe332366e0ea541d593f25a5f5cd2848f942f8efae92a7c331ff0e863be218c3db6b3238ae2a03eff3eb2d9e76872b5e85c6c7e51dba4b506bdcabacc8e9304b6cbf20c597f5d4236990ede4b4543e17ffcbabf2ffb6b70483dc68c1da2c3b4b1a896d2d74d917243a0d4b91e5bdfc43c41395b63fe1cdab323835eaa30ea7d9c6e0f7be7fc54972b25d05765b79)))))
(br 195
(br 158
(pk 9 28 0x9b10f76a8de5526357aa5d64bb176ba5afdf188ef7f4206f2b74ae5fd752c95559f0c424950f00f241e3a2ae572ce70165a0deeeb6be3749bfd2e52db478ab6be430dec86ab4659f39ec6a60957718a63769a194a4d0e8f10d3f250e25bdbac1e317cee9048ef50497526bb21a16df925c5fd0c1c583e8704a2d8f2a83b4cfaa51bb5f3bc1e198737ea2cf48482149eb8d4a37659cd8f8d9561c54aa0c70eea1c8e076db1e5da2c0b0d3f3fc3ea501549aab2b583f96045316bb2eb235f37937a96e8bb2ef9d7c1f3bb2d1c27176da4d874335d58f2d5d3b8d12138af435529def9190d365283719978f52ec609dfe77529b5267189765afbdcef5db5700848bb410dacb05bdcef5d91a4169a1a242725bb49b35f36a4d128f7a84e415904bd844d57b870b62db65f)
(br 162
(pk 9 31 0x925551955a764bef7c2fa3cef32fa45df9158dc2fbdbbb6c45457e43c92963b9ec24735b0f6b77f710aca5563f95431553ebb1fbac12b59e4acf65b0667b3bb1e52b5a4cbb71a0d358c43c87ef9562c5d83d17942fc92ce543ff2ced7744addd65b258247e85c49207bbed8122a5b070393b97ced2aeeed12b7591fa2c2591354a5266f7975a8cbe3d5d825b649072d926fe457df20cac3f0f0bef6014947a3877777cd76eed6e297598db65f5ac2fc992694923315cfa370bfc40035dd95cbac5ab597ca31f368aee2db5f9d39de7d1b9ef6f1c56e5f863beaab64d97602933de799f564842c435663cdae9cfa522ba496315e5aacda6b5b6c235196d54fd7f01f0d54ac5cc94dadc1ec9ce6e7748097e376c618cbf2a058ef55b197eab159727e370cc7ae27d9f0c7bb4f7ba75ac1539ae5c6492c331f96c6e2d432902fcd8c99b16d0cae2131f2559b53e2fbd87be72963c7b6df91ecb4ef9cebb55219b5b679b4ec93e17f6f888764f3ab02d593bf0f9cace255dcc947dd0fcab0e815836e915c7af2bfd5a3d24376f29868b0fc1cf3069f24aecba848794932a3197)
(br 184
(pk 6 29 0x4183e18be3dcda9482b2b9068257508c634f8752a8a807a0bdc9b7b87759ef6e1381fa6b95d42318f8a2c7b07007fe6d58f40d961f5fc965b)
(br 169
(pk 5 17 0x8b42aa2efbb5592b12b37497e198ae41ad9da7b23cab0c6e41)
(br 166
(pk 9 30 0x149120f79213d96c347a7a77a7304aba0629ff1f39d6407f8365aecdaae526a34396c860b7387925b6205b04b20b0e8ac1e5b7310e8e77f23e7f8f6ee37cff1e982cbb18efe46fd1ed0fee4974c27cb647fde0f158752565cee9c7da49286333b107d981f56c78b952e708ce7732aeab36a08ca655878a37ed98a35253ead1cb3c781e8a86f48721c6529b49646f5eba84ee9f1fd3f8dfbce9192529a7d56c7a06e2f759b4c0ecab5077c537de0a8c50eb575bf4a5035cba711e1a539cda67763d561cacee9364497d9e299523c5623c585fb265ff81e7b02227ddcc2b86e707d9603f3ddf63ee996ff43bb81a4daea8f1fcaf3d787c39188af71b1e3f5d47cddc270f877e8ffcab8ffdd9eba0fad4f60f43ae7ac0f7388f8a97634a12d90f0d2a32c23cfba5322d153f51b09d9e9bee97a91e95158a3029be06c1f0dc66f39ba763c66bf3ac53011976b07aea0abfb9e23bda7d724a89c9be25db4c0ea305f15a388f65ce924780e15ff1ed66b97114c6aa7bac0e3903c8eeb36aff14f288e0f4f91e1f15b992617d668db3c7e47a39ec0b4a91f25ceb22b2ae299e43c695b256193fc46f07894b)
(pk 8 41 0x23dfa7d1b94ad6b97cc71e7bd91c6a4d8bba4fc87493ff7a8a4fc5d869df20bdf0bf1b45565961d2e17e4a558f6592c9f6c69b4a92cfbd4bfe4acba2a847949a0c0305536f54a8bf97698bfa31b6e483b3208d56515878627d1517dce862b75323e5793dc592ef2b320b9dff567965090f3ce14e0c04da7dba932953c8e0d25ddf46defbd56596c792c6a6d57508c3a31a2a43aedfe1e2fc6e8abdcd3695ca256679417f9ce1e3f4ab396c9523c07f9758070d1546c07b3bd5646bce44d97c868f7b3d5153dcf86f5f8b395ac034f90dbdedce72f75db290e2752b2c0b4b18c26da64ffc84b7c4ff3d91e5da2d1507))))))
(br 185
(br 161
(pk 6 23 0x2feea4accce1caabafed0324d1b5d56ad43954f5a349835b6315bf926e36091b9f40ebf83c2d2b)
(br 123
(pk 8 23 0x108be25bcb299676a7b3a960faad701fc368ca7dfc6be74047662799714ad8b65fa4d54a5ae7e27e4bc97ed7519595a7a49ab679563a946ef870fe2a5185ff206fb96a55796cf3af904a34b7cc87ab67ade6c9b4936fc8ed7f6b954f492561edb834128a9741cb6698acfcd7cf3fca3aa0d298712d57287a1e5a59876ab3d435969292cb32f89726ab6d4ace55a0c7a8737)
(br 127
(pk 7 17 0x479bc3c0e837b976b62fa2c0fad3d68c77cac2fc6cce876781af99e5c63ecb10d90aece591dff8568b9f698ef0359fa469f911e0efbc79a6a30faa2a8383c12538dd468d834ce078fe5)
(br 137
(pk 3 2 0xbb92e6498b)
(br 179
(pk 3 3 0x16cd2566be33)
(br 89
(pk 4 13 0x27e1cfacb295bb1e6753c0e9269f28b)
(br 121
(pk 6 22 0x6761d6e9f448dc5b06ff59378fd16091d5729700df6bf8c59418ac92d8f34a7cdef2a7ad976fb6551d5)
(pk 9 36 0x17f7946cefbfa53ab3758259e975192d74b6e1b8315d3e0ab3707e485a47e478849214755cda6819b4633fb6f746a63ad88426c96412d3519be9e2deef19afc59ef38c2dd6556bf3e1eaddd382d8e092efc8aa1f59dd758b7e42ab9a580acb1dc6139b56ed7cab268d16092d2ebed4ffb4d46c746cdefe98eef7a81b2ecd8dda2c572d8d526eb04bc9ef7484e9f05e58fbaad37f824daa55b976ce4fed954e70e6be38f5f43b6c631aaec122d4abd4a670fe507c29daa05d6468a6e34999c128f176f2db43cb954b376b4be169afaac5a1c67ba1984e2b8fc8f6ae1eabb28c0bad9d3be06ccefea4df6db0496d0eca8d9e4ab252c92cbf792cd1b9804a51e597bb69ee63077e4536fba7db2cb68da1dd3b2acbde46d94276beba77c8f9f14a1da6f5fba97338a7ce38862c014b2d2ea7de48504beab1b834ea3a7175fd51a6c5304d9338d316924bf90b67c7a3f7237312d7ee32900556e977c9ef058252e059ef14cde6747954b4cb169f3a86faab62118f7e9b1d9ba5f813161396d3ef3965f154b65f069f46e674903b2d6ecb1b31))))))))
(br 190
(br 162
(pk 8 25 0x10cd31c6d9a9ca4df36d87cfcdeeb07cbe40d76479641f960fb5d169f3796c7e29bd95604c54ef4616e2a0e9f0f11499084e29be62bd036587dd60915d6e317b9cc0f2a23dd65b3cd2a07830a79465cb1dc900619fadb1885612f7d466f03c46f57b8ae834917c5b9540c9f07e510aec8f9705308dce76bdcef910fe7c02bb61fc22c78dd560715ee7168447d667ea3c1f5b2107e8fd92f863078bf2a2ac662b9f5c61f21b4d9a981fdf089eceee1908c431a5f054ef65aec5dae526a5f7cab952550f5cb20b929568f1ecfd658d7e3c112b7d9211eb5c916ede0884c4427e1147f4fef7759ec4794c5f7b50596dbcf7d8f17ca4fa2ba94bf1bc1dd)
(pk 9 30 0xee21bafb3b56eb31da250c9fad07996d79512a6f565d7db9d2a824bed885740f1f5282546f6568381fca07e31739f47eed691e096dadc1ecb1d95a822b4baecab4f965764bcabee1c5795b4d361d4df494581d1b7ab6d033a795210facc6f743e8b18d37d3eb34aa0dea928715ef9b6c370fad1e6977d206890e4574959b3df35bb6d0e975d8bec785615e98247a8b20977edf3104be2365c478781d2adb5bb3e941595ef710a06b50f8be523646c7e5659101f42db15cc4763767becca7e4781d0e2b65c5471a08dcfa8305ae8725dadd6c868a9274c7b41438bedb03976ce217dacffc1f31f7b5bbac39038241ef7d2a2b91e8707e4fec5b2b4bb3c1ee195e5381d1b33cbe9f4a90e5c877e8447c632ddd07f6cbb4617da442bb1ef2e1f15f063f7fd96bf))
(br 158
(pk 7 29 0x1578c3bf91e6fd74bb94ec783495eb1d2ee7e749d92ea8c45da6c1a4787d159352a5cf28213d18d7a3499562ab94b905641c73d1a2a02951f9deb222972b01deee338213872608af2d56b599637b164ef5f27cbb4b87258da642a3371fe77a3591b93ebb8708be8b37ec30bfb61df2f84896423b038aeeb550483ef77f)
(br 162
(pk 8 22 0x32c1e4f824033bacafeb31b9f5b60f1fa3f3e8dc7dcc93198e6b60795a19c4ee7ea4bd5646abfba456b343552d8bef61fa7cb64780ee2b701d1e92422b07c98f6272ab6fddfe597197cff038481987a7cbb770207a0d1f54f2bb45add0c3f933d833db2aca8f65df58aa7e0745adafe439207a10d554a5a65b435924a12f8d38ea1bdb1748f8d307897c51eeb03d562a8b2d8965d97ce32a17d0afe21929383f934a9b515e81b4cb6aa14d0accefee763fa18d3e7e310f0380f1601bd52a07a3d06925dbdc5f24a197)
(pk 9 36 0xb4cc7cff93f50c0306a5d196c53590892d668abda9bd750f20655ca56a0389ca32bc075184ffe59c3896bbaa0a7fef73ebd5648f15e2faccb54553e5db39824396abf10cfd3ea342372087e864b21f4cf6552f8a61ff5b3c4b073048aad46e4f81c45753045f3eff80eb60f212091b267bdb8c17fb4d2a9fdb176129706a3f18d4780eb6760cd0a2a928f6bf1a4f62fa48d3fe4af926d9d35c98ab88f075d8af10fb9267cced187ed19767d7de529f11b412bc41ab035a56bc67f93a9aae8d3e693719c9b41ff083e4d267069cd7e7a8579bbd8228aa6dc7260d3d9fb561f88a73f4e61c83bcfd65d1dacaaf3788b1ef5e555d947640e6921b5f9f56614e2f84623d3a63717eb692608241e9720adcb5770678d8ac3ca75d4f6924b0386e41112581c3719a5dd609952db6c86fea5023298b67642731bbac129f1ff568c4273d3776609a6873053ef56796cbb213b9ec3c03a7ed65b1a43c6e09304864d4a7d59905b6b71f))))))))
(br 110
(br 185
(br 133
(pk 0 0 0x0)
(br 97
(pk 5 24 0x1902312d5a64b20891a1d067b45a9e159d89d762671ba4a6def81caf84ac7)
(br 123
(br 132
(pk 7 24 0x20f08fcfd4d18cda01824b14d83497742f1df4cda845aafc6213afefb16c7faf8bb072456a1cf4de927ea697e0d25bec4eb1e8c09ff12c3b10d425f9cc29f4a270b4c2730ff8b66292671d9dcdadb1ea5d5a87f7)
(br 153
(pk 7 31 0x3df2ff51dc3833ef46bf5c9cc2336a76b2309d0359b4d24622141528dc5529d30ed7e0d08d727335dfaa51b907a48739fd9566842abeefb3adbc235ca58a3029ae362fc639655259f83c614dd50736967b643d1)
(br 181
(pk 9 28 0x1063b06bd537a4ad0bfb8ca6bd5739e81a24dadb6b87a5e7e82f4419cf15b15aef518a5db6875fbed7f079b873d357cf561498c4175b75846975fdd38abcba5b56b99083df68220bdc4e209864834574d292fe94f73ddf66eec57f2be1bc94b21c2feabc809052e7339c8bfb8c65b09d9e2f07ff93624e3721759df41a6e1013dc6fd20f65ebe14bfd8fd20d64637184bfaa819cd7456cb05f3c6e2f7dfb8bf929a74a1da09852cba1bc1a5d4e5fe9320d084f24f7d2efeae57f4980a6f9871ce7af93581fdbc92620c7087d3cd7d345e34d2ddd8c9b5af9affd98606cb4484e26a5bb118cbf74bec5fbbbc85d12c718f8466d3abee0b869d173af119efaeb965adf17534bf5be2a68573ee3934f8d63118ced44886ccda0f09f3d44f255d31946cb32b2aa1b7d91a5b6784e974d51870c6fe75)
(pk 8 26 0x1e1a079ccec968307ba6ab9e0bb4c7ed5c318187a830b1ce4907722e42f73cf25a4e39fe69e784924e676acfdc3aae496d7d8e0934c5cb33103be6fb492b8c72ccf5ee7495e9a89fa69c1a6835f62af292aafe1c69c7a57d275c3269e79a6cf3f55ae90e685dd2e5ddb36e12f69ba762b3a977aa362b1941b6cb5369fa7a0b590b9a68253e83639b6ee78b8ec56fdd922dfba327ec396f9dd26fe31ad068736bf60874c2e933cd062b2fd6c4d5c1aad25e7a498287a269a8b5f0f28b5f81893a6c72d8ea5f906e4c5d737))))
(pk 8 43 0x2ab0824bdcf3ad2602e9dd89267a6152c7f2c6a35ad7540e776be0953dc67d8b6d976ba973f4b125bd46a37519c639cd4196fff8f6b7c2759d290eb528ea984ae49ce82f165f83aa2708fcf65f82517af816830204a5958c3a6bd4203897c819e2fce1511aafea337a68dd74374d2b00cecf202f095e59ee34cc15cba72f6755a5ab5f04b6ce97b0b962354b9762b5d11257c60215e5f9094173729c78c2ce129bc16f52597637718ec6aa35d493ee397a45dbfef867236a78b6e824bb3e96a4207f38a10f06ff1d4333e92cac67c18096aff2be4b63e686f8aa326e10078e7b316f42537b2d6ce338c5e011febfe5064b0f0053e8b0385fc8dcfd74b3c96c75cafefb0790bdf41))))
(br 195
(br 123
(br 105
(pk 6 14 0x57fb17f5cc0e9a634413d096d5e0c2d0b12c7f44a36f98487977aafe427e82f88d7ee85c1b54e9cb7dab90c333a5d03b3a77c26743cb)
(br 91
(pk 8 23 0x1260799d2f0e2d42307a8c341eafc39c39bb4dd774974121dda37d685eb7d096fbb8e62e12330544daa57f8962721c5cef662143cb12f0e1736a0cba0fad0b6cc2bedf2df86439a69ba52cad2dfe2b52cda6272cc9754970bb140e6f079b463179a6850c96aa75057a5e5e7afe5285c16735395d6db3aa7ebe7132c5c24a3048e77f2fe16cd8fc3a2e862f338db73e2a785f6fa2cbfd52aa5c121e51e597f2b3102e75ffd98a6b5b8be6427692ea3b7c57aac3be67769ad63f4fa362b2175dd0342e2326b69460ed9ebe46eb4cf0aeee5836b78ac058aefbc1699dd169f05adf438de8424e265ebfb64356fbe4fb2dc4ab7484ed1b9ccdadb67f7)
(pk 8 29 0x8d95ab33d46d5aab36014b237161d11b2ba5e9e2d8944b7ee7b150c56513dcea3d4966ba710d2c1ac50e9f8732b03afe54d44ee9ad5a5d6d06b143a6e10434664bc183a9e9579a6eed1273d9a2c3a86a243118965625c182e0e25dbedb01ea93466259fafed5c74c18621a1e748f5e941a6cf40f5f9cc5fdbe515a92d48330754a7dc416893981d16db628dc8697af90c2eba9b0687f16411b92d07722da6dea86432b628bc0e49ff83d5be271730af4c2ba2158bacce933b74bab67304a7d36071684a67218bb23715203ffc3d4d8b9daba3aba705c34372bcb559cd25c5ae753d46f774ba71ba1acc2e830e084eb9e8b15a1949afcdcb)))
(br 151
(pk 8 28 0x2edb67bfd6643846149de9a6fb44b25e0bd57bb8e2cc2f77483c5ea371094e6e7c78dc3f43a5d55af81cf6e91a7444af71e83c3fc7b8d46e2c50237b1ef701ddf7383496371d0bc2fe402177b969e48717512a60f1e9bee86e04b8c5ebf34c5d35cebd28a9610af645987ffa8c8bbf8bfc1a10dc17e91d710f61ee2a35fd775f0ae9603eeafea37bb0af5fe87710bcbc331e175fcc7affd4c20773bdd9e028705e890884bde554c21ae37151ae8b43b3611a175fcac0e8229a4d463a6d6da8af50609059f5eab2c7aeb2c7a2b81aab16213f2cefe2b1ce4bba2b7b969747e2b73ebe8667a1c7ac23f059e6835adf3759df715110ecf63dcc7574872b3ae2ca337a1c257f1705ce21e86831b)
(br 111
(br 171
(pk 9 25 0x5fcb287739c2e20b8b1a6bd7c31871b83c0f7b25811a48fc075f749b5305dd8c41fb6bf88717a22fcbc0f33a62d7fc9593590ed5dee3f59496da89ecdae2ad12c5dce5310e6be1e5621cac633682c04eec7b5bb16b570b57e1b9794ac85e96ad970a64fe5e0b739d37fbd1c6b55eb1e526d5a67992f7c5652b30ead63cda8365ecd40d9649037664b92fa6a465eb3d463faa127148ef83615f4f775d5e4de3076c2531acdaa687b8aaebe0eac8cbcfd2fd549b9e9630566dbf70f4971a9c38c667bd857d690ed3afef71dfaa3f2ad1e11efcebf269589fcbca52c60ed9fa599a9b6c9669c7eabaff497f33f4d7afe9a9bdf15aca48bdc68856e3d7ee97b8ae875567b6c5e73e99aff4e36c3e694f4d74b23739fa5fa595a514b69f1897266fa3c1e87ab572d6ed3b5739189c7e45a9adc4f617749b696e75fc754121)
(pk 8 27 0x3d4a5857f1744bac7e1d6745349924bcf677dafa11179ead759b525ff450edb2ffc42f71b246c1b2b43c090eb231a84e417bb5f6da1c085396aed7e8ceed54ee83438c43c311f9b7fc9b6f8f74414c3d2cd7cffc2875be310903f6caa5e415cafe561577b59bfd033b824de2b85dee8767bd52596bd1aab45ee2432e5fc13afe566bf5a6d463cda1fb66be12bd7b92cebcb7f8fd9e2f24c5eeb3df140c0337a3c1472e8d9f878c4f7bddb69ac574935f47824536781ef7870be4cee6bf7f73a8ab7df))
(pk 9 30 0x35f5fc2eaa9f2d65e99d31713f4ef9c72f9c31bf879bb834da970e9cd9d0124f24eb4110425918bbd7c8dfb9737496490ed18020911bfa519f7b9b4963120badc57546f63f4220c45c1c6d8a3f4b80a15dc79d66e478ac499b1cc82c7a48dd27462ba7cbb39c0d20979771677c9602cea5ce74796f99cace7cb21cb7cac2447bd8d7cad8f1b96f9796f8118af4f647b14822d37dd1f8e78d8af6c23e48026e06c62eb5502c87379a3d8df1e3d96637a3a53fcbc3a8e6313f5670ebb00afc1797602319282518235debe561291be705d1b1555f9293058ea7fc3857c5cdc82012f094741fafabb0596a311f92c87ba3a84e2f5e8b425970ce5d97e4109e1c7e1f97a6c23759ec2565b5f8bff51a247ecb068ae97011bb1e0b25806f74f91355d6177cd74de845d85f1647aaae946f6035a0ac2bcf5d9082f1b56a2da6121cd063120958bf6f084dbd846bdc2cb2ec5e2d05369baf08bc0daa8f73824c7e285a82f50b808d52fc7c825f0976ff7a8fcf6e3189361d9eaa564d0d09477e7f273ac4479aaf4c282935fd643c209cf45c5084ed7c83bd32cde416d2efb9afc98637f4b926b40e7384b6c7e870788316478afdf))))
(br 190
(br 151
(pk 8 23 0x8320bd85d35f4850301f4c9bc62fc4a3d8240faf9440efb62a7c2ee302013707a8c5a510bb5fba3d91037a2ff1a824d7c3dee417d966624bc3812f656c237a1095470c398945d9841df4050369a8806e316ae90a8e6c872121c24379f6db2d9e819af89417b586f2e351af8efe1174d9e658b6e8c160adf3758d546c54f82cddfe5ad113546f9ae5447a7e875d0795071dda2015921a90490572e75d3be4acd92b97462c6bb17716138b886413f67a1c761edb03c6c8d823074383d252167976411d1636983dee12a8d6b0e81cbb15a1c2b69dd2f)
(br 123
(pk 8 28 0x93872a342735c9bacd120e4bfad16aed04937dc0f0f6b5d3a0944377bd18b886822f7b96ab365bad3e0b310830d96330ae1ea084b25b625c2f0c1e9b1aa7c0b9bbad468cbbeeb3870b5a3031d7462b5beb58c50e3f5104acc7eafcb56db2fe617f5a0e2e82be8c5cdd960f6dab5030397f4a21c56a518a8d8a9b3b47e521bc0ee909cd97a60fd0bdc120ffa707d1a061281d91ff87ef76709c2b308ad265aa7ca5362d59bdee97e6751fb0d7bafe8ac43bab349a7d2efd3f65bdc3907ec769b1fd5a0446975c6a366a70c46ff95f3098823fe82e2b0903d629f41ae68c1715bdc7e58c4416931b84b24314ffcc4ddcc0c557bfa11a4d3e097cc16f7425ddb025ba1716a6c6aff4fbe7f65d073dfaf5f)
(br 187
(pk 6 21 0x5995b3c2e022f7ccce1281d461d458d3ba8ba2b1ddd37cc2540def9ee5e7b4599d46f50390636338782bbb0621cb31f34930e40c248f)
(br 194
(pk 6 27 0xfc84fc3c6bf0e8d5a9333a2d731b1165fd679a6ce6cb3ad76218317644a3a27bcb85e67091591edb4390fec2e07)
(br 164
(pk 8 29 0xdd275ecf0fe59d9017aa6fb2cf746932ed13e87ea8eea0a5e187e95eb3014920fd82088fd7d96a346299ed0e60b1e978643fd90f26138e46a0469a2af3ab9abbbb569775d9606cef9ef0e3586b30afec2b59b2daf9a9b9ec84967f3057474c4df716b4dcefe90544e6b965accfab5bd46a977cd4613b5feb26909da945146c8f3763d91b2c277bacc09d7df32204cda2c3e95aeca31d)
(br 163
(pk 7 27 0x147efa243acb115cbb88b5f69be66bc18a601962469bc736bf263abfa8637907acce352b424f7f2c9bbab98d8bab5a233e361e51fb03cad866f04bd81e33fa82c12cb3d9e69273378aeb949ae9768b3f)
(pk 9 37 0x2f124de89c6aeacb0dfefd37bbac124698fad7d9a7af95b1cbf4db8c2507e1f813bd1826a3e8c44122c6469dd4e4392b49d7d9e5a81f0e4bc942bdaf95a8d5d4755fadf11e51d6e5934ebd25049bd0e3ab3c4a08d2bd752d463494ebd5363d0fa681823047ef808aecc0472e6e47b1689afa1f6c67934af372fba23d757b84edb048ae777cc6a926ffb10eb569b6cadf76be7b5312c4a463d26a3d37d66f51d8d5f6138bd47d604bafaccbae9b6d0e6096a9300d25178a6cf51568e8b30344c13ba06b2e3048c6ad4d1e0813723ca337ce357223ecc61fd632d43c01374d872cc94b34bfb8074cdb69ab51b754623535af83fecfb6be62017afa9e2995a88e86f240f3b7b863e8dd76071768b157518cde5dbd525598d476f7c3a9b51858ce91959cbdf53c5a0b2c596a72b93defe806930f2edd607bdebe2f03c6c4d1e95bec8f1db39032b4fb1b6a9becfd598c70e53ddc7b56849767f3386e3d3f409589374be192f8e0e6ea1baebd6352b68d1b4d9761d0384e822b47bd7ca48d3bed31ba3d64827d65a3623cec6a5d81cf339a491b9b0e99d4a03ce8b)))))))
(br 123
(br 105
(pk 7 20 0x4b7db1cee8746313381d0ebf8e6b9411582b9a6836b107899febc969ad75fc11adf3f76c87113a786d3b338d290dd25cfc850eff1dafe2b18b9b5d6f9da9acd786077d84ede105722b094969aa543bb5a10e9bfdc52f44d73bd5)
(br 91
(pk 9 26 0x33dbeb63fffe276b5ceeb3e2a54d21fcce7769bda8ed0835f6babf9c128eb554712db0425698b54686699fbd4843fdcf884aa343586f3cd5d2c2fd278700b3f5dbaab449f3d0ed3411d410ffec365d7d7aabe79ed36391a773dab8a89f8358c1698f4ee06b3b431412c367e7044bad5155438af75e4d219896fb3b5c1eb33b81c578f57f073a6415544ab42be89da20c389c4b2fe0cb62448fd2ca982bf9c83cce2b46df70e44b6a39cd33c1ebf8fc57d10af769120fad370e60756c5b0d7911bdfe2672ea0facd5c897cc3930d6967733823a30aff5435d41a6a12df87042e6969aed12c0e497d624f1276b63b7ca4eb9a4fe87f76287495a75475a5bc1094ce83188b50eab661baed687aad43a1a0c5a0d586d3f927494252905acda69bae17e41e2d753c5a67046b7ca997e9fcd5d9d53d0c25599499d2ceefbffc877f9a73b56671aa7fa1fbf7)
(pk 9 34 0x3f788352716833fb8cc82b311b410d0d7a903bed44f74fe967e1d50c2d49e68bf2589c25a694a89fe461fbb14fec8ce0a1a6bfe4a6474a5be9ae7276acdae89208b5b1a95823888d72d7038c5f6a2e9d465695834dc374d8326a95ae9ad44579cc1e07568f078ffbed746ebf948941b9f8ad7482aaa53ffa75fd441e5213e983bef7f3dae3515a8d7ec57ccce393b4e62bd2e3f21d681b116fb8a9fab9fa0f0c6cc0e9aa20e3d8e79c4ed4677219f9057e2a7f7ab4ce7345b2309c5bfe304634a7b834ce3a83c0e41189fa7ba1370ef9b905f7948ac7fa606dfcf44d6677dafe4da095ef5e15cd7f81d1b2dab49b2dbddd62afe23a8cfae110ae6ec7f18d3676ad796d250381ffead09c756be797fa2aa19c0be23b7a8d46ebf794fbe69afb5fd2567dbe21f9b30ad2546cce49d159aaa6ca433d3126b62587)))
(br 151
(pk 8 28 0x5524c93026cd3eeb02b9439750d7d966bb0398526e710c3074a6433b03aab4fcc5825bf9a77496433716a8dc4b277c5a3773887a68373b084a07f93b03c7572eb4f8c23bc4126f0b41c3b220966cf743984dd54b17a82565663f15c7a0b1688bcaf58ae6290eaec189ddfc11fbf175ae5ae352ae2d591f84e07512ed7f55048ae3d599177af21a590e7c475cf46699598b76360dec7acdd15c5a569a4b7f8fd7ac2128740e5da8dc57f97)
(br 159
(pk 9 31 0xdbc231f756fbd512f9acce6a51fa2cac054a77d72352c4767be2cf3117a9871f54eba33f4975d9a3afed47fe3f46ea34163887ba86f54bb5dfeb91f90a8d557a1d92072699d4f5bef52c416970e83c92446a42078c58ee9ca4459ffebd5d869e14d1da14b962119d441c5cd879a6cb1b4d259e879ce741bc11aa6dfe414bbed34b4cf2fc4ae275a8c24bb8c58fe57f092623639ef550eeb1a8e8830c094748a0cf721c508649467995f4d8e8246a874fb5721dc986f4cf4da1d247ee9cf6b8572097cd0e2c428b115d8c23a1e2cd0fa81e1baecac414906feed32095b1d7b76361c5063a0f215d53c9a5b1b13a09108acdc255e856c2b9036970aff6e2bb0dce0b7082506bd15cd94a58e346095c7ac5faf4ee2baa7d83876965adc4236d83cb12590fad9e92129ef38d189772518ad26b9d34fb5c0e33f3bfb744912cade0dd29094f37f47e1d04be6eb6b8d53e8303cb9465195aec2be961a8f)
(br 163
(pk 8 29 0xa5844ff644fe04a49ca6b00cd7a97bd39ae970cb248c12869e6730efc3594d2587584ec9390f231af0c88ff5fe28f34345a94e7245ec6c3b3643c798469bff0c6d7a3b11008ee48250d8f25f38931d07af4dce9732fcee2ba6b437f413ced7675d6a5698dd8a0d1d9531f9c5a61e39a5866e9c450446d44bd0186411697716f5069366d2441a37cc87c58a5bf4a4322373d106e877e7595d04ba7338f4bf258718d824fd4969f391bb2675d1e8edae0f53dd3a2d041d5d15cdd8f4d22e0c938a1146ef7df)
(pk 9 31 0x6985c9589392eaab6483c479fb8f2fdceeb224b849efdebfce2829a12936cea374dcab5ae7be1ef998565729ac8e1c0f892ad17a977ec273dfeb6d86fab464992efe3f1a9eea37116b9ca75750952534ec12610128fa27bfd66f6bacc53d8d166eb18d75524b613dd7fef9bcf7e690ef7c2cb3129a6b1063015adb77ac326e9faa356cb85d48f7f530dab50f2e69896e9fae718bed55dc1292e963a12f9f74ee5d3df93265897e469c11d8095b461d511aafed37d9b95414d1e929a4b3573f6e9ddd6b21d011aa8d9c12ea9af5a0f6da4dd2e51a67adff9a244d2be1ce084e5db312e89eeee7bfd9559c3701518c4bb55248dd32b0f7e8adfe24dcf15825ae35739dd66a3ff19e5f8dc7a25c96daff74cefb23f8ea1d0171410c42b0f7fb9ceead2084187bf825d71b8611e5faab9c2518c12075adf35691297d84baa3a0f51882cf3e8b))))))))
(br 105
(br 180
(br 159
(br 111
(pk 8 25 0x32cf614db4c042b3143dd2c43312013f7dbfc026eb90cacd732e12e6f81b17d6eaa524afab3ac20376f92a3a0233c4519a65cb7bab5be69a6ae1f1ba16b8b33f0c858d9547ee3ddc9b0fd9fcdfe4e8db3a4ae3a596f84a98663d1bb14b32b237ae823dee9d8f058aef9b5d34459d1bde895373b28d756e8744aa96b51a9ca0d56cc55dfeb33203fbde353588bdba0aff7b87d6e1d539310ddddf312ee41afba634561d41b0cb8fb027e74e768f)
(br 153
(pk 7 22 0x4d85f0b14f4e37175fa1a07f1da68762fa5a9e0dd073a3897c07145595f50360c95c2194b13a931da8cb18dd8ac2bb0f43f34953f0ed4eeaa56554d0ad2e7c07e7c2c8295068dc7452d52ec56418b0be17de69362a7d359d3dc4b2f95b8ae5ea370ee3c1f25ba989d7a9071caa8f)
(pk 9 28 0x12e960734e0d62b6d6b2949becfd67aa85f32342bd7ab15ae17cec1513a0da3674053e9ac28d87b0657cb1846a334e02272ec4c68c65197c0bb4b57fdcefcf74373139c2a1bb1ef5e647badd9e63404a982b8a11c7a6b7eb7f08bbfb2e8bf6617ea82cac46cdceec74f8e8aa42f557d8a77ceec23d18888dc0e36f1c61c71bab5d39492e5f62d194f7b8460718ae4aaf4d76e1bac53f744b1e959464e82d36553613754becf18adc9f4d948296356a1c8e3173dd19dba770ccf3412a8e9ea979a259db141d11e7e3612cbff30b74b2f87c2fde954f4820b1db5c2fe2a10774627d8dba42e9ceec7e11e67ebd42fcdb3ac20a690be829a934b990be9f0ea4d3554884bba4128ea9a41c1d213703296695b8ea3cb417cb118f2b465d9338d2df139c1617fa5814ebdebdfa7a82c5f3b2e92ea32fa4d9d6928c5f2c5ea9f1cc8c6c28ee58d53e6844966e17f148d934d22326a359865deac78e92a0a5cdd2ebb49fb7c2fdeb1e871dd51da1cc2c0dc74384ebb5ebe54274be4b9f32dbd034f4bdc50bf4f5be0e9be78c354eaea34b8f575fd1baf58ec7817068fe218a843e8d96a68281cbb20834a5f62b8b)))
(br 117
(pk 7 23 0x12a34879d911bd62948efcd0131f8437dea6894690d49508859c957572542a17d8a7620f08c47e890d1db5ca76999c5a1da925e9dfeaa9a847cffad2f504ff176253f223257d09a415738d7a4cdf7a1f2f64a7fd68859d34764123c6c560385)
(br 163
(pk 9 39 0x5b8545bb221da95f14c65fe8971338fcb3a32f8712faec09cc9f1ccbf548e963d3fd485f12dbc7c25adf239b12e96d2c51d82d251b98b841a258882d040d015710b76202c2b2ef5e51ca298ec12dd3d7b1a474b12e4a771e8d2ba8238834e34f7ab7acc1f3b67bd7b29dd918f575cc735d7dea49367518cec8ea9378a259bca80b1131a51ca377f91cee411ecaa8c0b6959015959b2ecc33581a41e20dc3a44f334acd65d3b1e37caaba41c516808de25dd59a0deae9ca43b529728f4ee25a097dab8732082c7a5d91328be2baaac95f18977752529c6e9b7be021d519a477ce3fc732bee2ad4b04a3e3d951d994dd8f9a1b897953b4452cee5269551d8c4a38a5502c7c31547a228657d95ea325f174bea2fd29d0617d2dce0d1b9a534837a035043a834d238ed2ebd25882075c290fa18ebdda621859bd2d8abd2ff36ba67a9c93176ff1397626345a35e3f2bee216d22cd2fdf1b9ae41e29d98ac259dfaccd27e81696732a60d02d76831b)
(br 89
(pk 5 23 0x41cd9052a1f2598d12d574384aa2fb1b9633388962bfc334976c57391e1d)
(br 167
(pk 9 29 0x58aa9cd6eff5b10ed4af80ad13b462f725f3c2d2caa3a05496a58a09d5415fef6b34973b0a7a5934dee72e4d52550a3f4734b9b5bb483d0966b14aba6a20ee6ffaddd8d18764b2af1bf0b412e9fa1bea8fd08bed2c65b774c792c7eef896897dd2a1dcc875b9578dffe11410889cae976a46742ced8a5f2681475eeb24db49f60e6e948ca8d369ab2690ebd52c11e1367344050ed5c0aaa41255553404452d84630c434b014d8ec9f0a412edb925a21de2fbe0553c4b2ff382597ca467ea94a9a0d35cc0a150bf8a92aca1a8a1c771b1348a19a4dc1fa67aedb7747eaaf537eef80a1a365f1da82324ff38ec2fe292f657f0ee8c8735fe1e65f432ecc6a8d65a422aa4b4ffbe0dbd175cd0c822ec622d038fc659d7b5054b180bdfbd06b08744b9f7391bb726e8ae5ea46efe3b672e81a2e59e963936a768fd06a6c2a1ce7558f1baf5ff6f827f2344edea4a13bdd8f3ab8750631b0cb8c59e5bebdaa5bf9192f35fe3b0ecde1a7d468f)
(br 103
(pk 8 33 0x328b51b556fdcc77eaa69fa12ac91e056d18cc795788fa26357f6132b7e319b5f369bdc62199dc7b2a53d65ab8966e1aba5c324edf4386bd2ac8ce6f70f4dc93936df528be4d12d692a7ea93275ba9eb24b4318a8a1ca56f8dcb3bfa6de95a12be61a1b86f6ef73575eab4da0dc52a85f2d613de02c5434a92e1a5ee9bddfd23e6c12aa8f86e864356a5af504c552ab637745d97072ca943ff63f)
(pk 9 35 0x4b20c313564644b0b17a690afe92c4ad37be3726d64d3b3a528731a9a29b1da6a2375ec3255df06869cc60a07f36b234946e4b4790d63ba0be7e976fbd6e029b41bdf74e92b4c0fe0d64695ba37158cf2bc8e43652f76d9c109da69617cba2b4d7be478b42d2a02835fc1cd185fcf1f8c91c2769850c63affca0caec1e15b91e52870680bdf3697658c2fd1a56e85f31f6f7a43a217e9463d7a0d51a6d99b4271299dd32dcee13a1c825ddfc5e859da248e05e11f88e646eff939703f7f070170cc45b9cce09b5ee0a5d9b8f3bd7abbfc829b2a602dd9a070ebdf0fa36c20d18e282d11f0c6e97219d9dda8105a4b9a4780a361506b1455ea50adee5f31504524b628ad7774377303d690fec51d6977ce2907efde1515a1a4a59ca972ba13acd29736f96f8134b9c7e890a433b328691cce4a8862fa7d5ab29b676e4cea394aad17f3cf77af13a74ef3b333c0be6e7ba8912b67918fcca1a5be76962cc43bb72f5610369b7cd2d443a770515ee7448463b46c8f43acdfc25b3838a423738be02d2eb58a4ac4ba74d068f964b12c88f8f6fcac9f527bc679b0fa1d123f7ab15cc74f9d02e6ca4967bd0c3b47a0dea9a075173ded5)))))))
(br 167
(pk 0 0 0x0)
(br 190
(br 163
(pk 8 26 0x18d0e9962e76bed4597fe471da4c16c58b3b8f4ba9baf997a641d91253f669ed9736027f4d23139dec04fd3b548f7c6f71ef1e07e8bfdafbe87e8fbfe198a226e05c3f2a8263d345dbb85ca734b15969b2cdf5a605dec9f02cf2c7446e7f504326ba0c33150e8c2e4c4faee86a2691fa6b3dee43373ccd7d635b8a7ff287e76419af91bb1b1f45dd7c3a73e594a3ebb35f970ee47ef4a8a5cb9e17177fe30dd62a54dc9f7388a952a31fb2ea08c51d269dafa6f20a544ae772c0463464d62a2cec972dcde8fbe1887f962a63d63c332265bb47ee7997460cf4ccbfe65c9544a2d2f7458a5baf65298fcbc535f3b1948fd98f8662a08822e5f)
(br 153
(pk 1 0 0x5f)
(br 122
(pk 7 25 0x2e4bbf4be374340db60aad598f58b743e691dc8705e1bec6356b6c272b4b91cbacd8cbd95b4605c6c223af7c0e63a1acc5a3b3491c7a32a37aa6e5497ff1f5bfd70be2b738ddefa8c0eb2c3c68b)
(br 171
(br 162
(pk 9 32 0x3bb59ae46e563129055848eb708efd0602c508e398b3e3b14acc878b2a7308eb374e56313b4e6df94b148f9b718e6a7b0a6d61b6ce4ee2466f15a7f34ec9cef296fd6c4a9bdd8afbf2ccb5392a87ae3eaec2b31df6363be2b89bf0dfacb157a7c6e15aec76730549b06e326be8b5ae15c6f1e3ecdf3eb3a69d918f5b391237deeedbf18add96b2832986c2023b39b5dc6c50ae3b6fca469ad72ece6272cab22af5b14fa0c65c62d03e3c65bf636538587a7d65a4a53b5c8f2bfce0cab706c88dcc7cbb9cad845ac3fa6f9cc041541b5c6265a3dc74a379d39579afea4d648f3e98d012ed8ae7f7c22059ecee22737e8d78466dbf206ca17524ba6c01995f4efa9488542b3b431671ead3b4f763476acaea03dbb43cb016a71f5fad5e928fa3359a1a955304ab765a7c57460d79ec567be58efcfe3cc69f4a9e2844bb3af62ad794e3e5f)
(pk 8 30 0x194885caf4d73168ae2d52b3e4d63cafa94573de1fcff1a05bf568edc6561f47a69d642a4b836b7cc7db9ee18479cd26e1bc6d36cb17c164b9e0a6a1955e56523b16a7d1b7be29568c8d5abb2c91c79abad8b7e5f21866e9dbf7be9729b7c4961e11255695a6e0c2b935facac71dba75d53e2d418beb76fd25952199ebb690ef94654686dfa5495929a72dce054e32b10de5b3ccb35efa364796349b9e94224bc37bee7349b850dc875b8a318adc54b85c25cdc831715de0ab5bf18cad661b90de3ca4154a9942f9652c6c7b56bbef73b488461def8cb4a8f4d98b0cd292e9996e329419f534bb2c53e69629ed1b7394b2bae5287b0b2ec2517665463b628f78e75eb93997cd2951f7dc226e1b8572562c321fbe65a3db6fb651f))
(pk 8 35 0x6bebb43b2cc17fa956b614d323eb8c5a748d85f35accb5c3aa514c5f29951c5dd118b3c659a4bec784a02e316b5d8534fdef91e228b37bfa5a864df82c442b658297cff47f0133e0ca384ef9bcaafca770fadfaf8aaf873fb46d7499772e4d28d7669f70fdfd28e5add06936bab42eb351b150fa66585fd7c7c11ca0e05e5daf9b8b365aed6e2ed8d1f5cdc68745b145b1b1768dbfa070bee603ce1de898b4af6295b9f544251bb291ec29a07fb)))))
(br 133
(pk 0 0 0x0)
(br 159
(pk 9 30 0x4b996bb0f962e363d3624e2d06653496cb03f8c5bf378ae1be3d6fb8d769f18429dc623d308b9ccc5ec4c2ec59d69a7c161de61933df56e61176992cc35adb0fba9962fe8ae9f30ebea78583b8b3ba8d3eb185de15be0a3d3de0b0220f9c98d6b76118ecb18c40d9cc06a95906ce03fbd8145ac5c574bcd9f4b41f4235f1e8ad3743e13147a6fec43b35e3f5be5657c2b0b38ea87f4ad3580905a658e8c163f5c9bd3f9d338c45a4374a3c726ce3799ce4b58e0b39cac417973e8659c2b316d8560535e315d88d854babe05a5cfcb73b0ad123b7b2dd9e1f4c367763bdca4c69623b2bf741f0b876ee6dd8f56e379f82eaf806b49b0ef142eadba71c5a12f984937b4b839a69b1affbbfdbf12f0948f4ee0d4da1c17414484f4621ee9b95a4b2b35f32c57da535de379bb4c7a9b0a057dded6b93defe94be6897fd1bd54e44e9bd269b1f10f47b60bae8385f6140c7a8b4d3234b74e79834a39b5be2baa029a6dc2c87518827aa525addb6076795)
(br 87
(pk 7 22 0x2cebe0a8d8ad8a17719af9699c7e87ed9cb1cc171e63d2dc692d5323554f83f93e1662d69ea42b24143ae81656f62144b1482ff03f82b2e6cc551a7ef45dcb87a3f0505b2c597c6ed761)
(br 119
(pk 8 26 0xc196bebbc8c7363dc7540b552c6315c8a4b636659f7148233b477a298f7b78fb5a7b87c2ee7d9e1653ce60303fd198d0c6a5a60b3232d2ccd9eeef33b3ee3aa0f82eb4cb1cf7f8a4126c2e5898fb23f1d95fbd3dd9edb69b15661f27f2a8bec33b7ba057af92d963b20839175dae57a1f75f05059deb38a00e6cad319578aa7db9ab42744b4c89a2058ba1c82bb3e07f594d8a6f662ca8ce8f97b8a07f529059caac78ec63cafd5bd1ff543ef50df519f477b7e59eed24b3232af27dec5d98cc7a34e3cf699758b5a411ec5c39ebe4b4487d3fb4d736e3cc77c79ad7142ed3a212d9fed08139cade62bdb3d46db44ab48d09d0e951d9052627d77af828fe5c210baecf61399d4512ad6752e21d30b75f1dfe30f5487c3bf7b96412dceccb956da1c15951b8b)
(pk 8 24 0xa57d916b5d1448ec9a6e22e8e283ed37fd198f4b09bc5ba79ebe5522e88b76fb1b91a4b1dc9b2c93670c3963706a4c849f7315786e579d6299d5fc0d81fdfd8b0acb7633b34d5d6e0b554596b5c3b8be1069f684cf3e57c42d7c14c6ac6fe817ca0a7727eff9d0363b1fd52ab59e42cb9f14e958c6c5038ede6258ca3efb43b3daf54aaebccead213bb16e86742079307c9a567a1123b4bbfe3c18177f4849f771fb5f7303a88abca3c533edf31a4dcb9704a2eb3e766e5434a15d25a099407f53eab14ceb715782c828b6ba4cc51b))))))))
(br 122
(pk 0 0 0x0)
(br 100
(br 90
(pk 9 34 0x3c8157f21782310787405641a1d62ae712a06c6c0dbd40f9a0b434b8ea89a407090cd30e3ba2b6f9851b2b9154a911461f5c7e9e81515bd37f7463b4aeb9c95c21d1e76f9faad18982e9596ba592e6f5d6b81cf2ce43ad27fb29a9f2eaffce437725d2d153cc041a8f23979f42e7921d123cd196cdeca3a21e2a243ad5fd2e6705816109fc3512df07a8c3ca8154d69b747e874bb948584892af2d2046f5954b02a0f0507fca8ab4575fd74d31b046377a0368e5e6be9afa3c87cceba0b17809768d8f4d247a3eb9d8a32ead72eb24af15eb9cce799797f4ab8b09dbd53e25f88e9eff60ea15285daf976d721910be2a0cdf7df21c7f0c3a705a60d23a7d46e7448240e8da8976671887d7f2ef12556c0d420b655b1b4af4875d25f92181be62a5e173e990150ea955a5eb7dae6d30bf4b63d40d44d28de3cf6e3)
(br 180
(br 119
(br 98
(pk 8 30 0x28a10362d651a8cb89fa478b696f54d9760b2c8ca6ea95636783d215f87e4939ccf32394e1c636ca837cd46353de091692fe4b1cd9e7d457d09969e4dbcc306ee1d90256658d262d435d7946c0b491b673e65d868d8ec2751ccf8e1d45b3e1e6160931af22d23df30958e6712ec94f84971d5c76eb4986618e66a59b4cfc4728b3d50d5d66bd0a2a2ca15b30c6c1d9da85660a8fcd212a196cbb4d829865dbca2238d50aacf8b343f60942e2c1291)
(br 197
(pk 6 15 0x5d656916f88b78e11cdf371b02cf8fd2263c741259556716cee1f11c288fe423e3dd11953a5c58f53d954a22b2673d45975c6184b6f29e79ec66348f591aa18748e34aef997)
(br 215
(pk 8 27 0x55028e5d8757514c2eecbc14587508158d177122146801a34b9fcc13292fe65389f478d9656c44d5322ece942252aae95e09455a30a74a58cae982052bce0f92d79b46bc05d27e8af4497632ce5965a234825a274dd1d912b29651fbcaa3b672e852d7e5d310a894e3d7382d8e0a59dd7cc6a44d97d816a8f8b5acd1669655291cb32e5b42f20a12ff8128fbdd54c364c7a583e3affad00976a91e3f7ab28752e0ef90eab6fb2ab3c3)
(pk 9 33 0x9746853e6096c21ff73a55a63171acebfdc578f32fc4e2e08bb6d38c3a94144fd1e512c74b5b383a778d885c7ec3494615ee3b7ac4a1cb643f1aa25dd27c1fa102d549bee8d745faeb2bed8e8745516fe82d92eca35b17e161d9dd743a0b656f1081774c90c6a32ba12f923737ee769f3826d291a1da52ef576af24ef50543f36bf47e911af29d848705e92ab04f264976579ff1a5093e331663c745b4a8cac92a8de563cebbae74b3a484e297ff12b98fd3ca59d78ea87369822bd75eeaa7763d9ddaa21cd2c735282d8ef3459a51b1dba44b23a2cea5b2363afb09d04ba5742896a5749a6c10358ecfdaa216f39d8f638741bb4bb23d0cfdc45d146cd2014b7d82ff8e6fb5183f69427e8ed1b29416e8941d2580ae8256416189fd2c3a4fe55e8d9a76c6198c7e10a77011d9d202bab24b7e81407231d40a60bcbaf5d5ee47adb30b566398e9552c451621128d4b3b24392d759c44acd55fd5d43897f3e72d30955bee25c31f))))
(br 113
(pk 7 23 0x13425790fc939a37b2855fc059b15512d8ef08175792bf781fe98721ca574e146cb78e06656e1e9862970aaac96d0d0f167952a3c51ffcb91b054ba18ed0e39d0e8bc3574caa1fc6d1b4d0d45ae46ad4dfd05bec856425654bb8b579874c8f437ffb87919976ca42e27e55a507a8b9cfd2de3c4bca9ef063b6396d4f63cbfc34b)
(br 117
(pk 9 28 0x17a398962a3241bde1ac3422fdfeb37da7cbb7bf9d3cc514287363be0d24e79e13fd0f9d2a21a510bc19309569428e43598f9ce57a76bfc6a119eeeb2a98c6df63b51d724542a3b4304976ce0f838516f782850def81c88bb2189462475c8af438241f67bf90c6a954381cbb6b88aff2e1762ec43aee737a1ff7305123bf4a2efec57bfd72a2322ec7a891fbfc57a943e32b92c66a872f6a90f7f03ad807fd94a2c11d5a6c253b3a49db1b5d34b32eced5512840e2aa14716c57ae412671d493a1efe598249381cc37f7cc8e3f659716c7d8f2af397a3f23d2d92f4b943bf850ce3b14e3f5afd3aa43b334d6b3b535a256bdf36bb4864af0d56d7243bafed34eb7d8516c8474a167ff22a2d77a875b10b4888cfce06df315e32c2bb0c464bb437f8f83ed37f58f1f9a41fc80e46c4a86a295ad)
(br 74
(pk 1 0 0x3f)
(br 102
(pk 6 19 0x15c8f09487a5e534394545aad5be59bec6a5b6555714557f59348520dbf5cb234b22afd028ae158649ce6d7)
(br 111
(pk 9 25 0x3f26bbd2d8cb9c317a878b76b00e12f51e0896cc58446b90eecc0d966ef8df7477d765cadb7c77c47b3884d52c7f8d6f45ea14d669db1a69ef053b738c91e4b26dd438bf25ace5ec8762fc77bd7dbfcab8575ea10f954291e6a55e21d81542ad23d85df0ed8535445a1a86b540c9ae42adeb7d98bd3b73ae45bf30d4765ea17dab43ee705b0b8dbe02ea8dfc4b5f906c65087d91a6b282b0a881b73a1df60b5cacc12ad0ef8d91b59e2a34eea1dfd7a9c13b512b359655be323b713f554b64223cc4e216fe4e57af73ab9bd46b336ae5fe18b9d45ffd632772a85304c72f6a82c64e9478a6d8cfd1ef557ea275a589736e8bf23c1e4bc8ceb51b380faa4b8d8bbc414657f46dce317d849c62a6983c647c5cdd11f6f9dd067e8ed0e25cb90e1520ecd446a091fd6fbe0ea109e983557f6460f510fa6b5d5f8bf2d008ecbf7eae49b2ec2b36996fa590f072a03d7ea24b16a0c8f75b2a8c0b543e1aad86be4aaf2230ecbff0421bf92ee819426aa35d7971022fecacc9702dd3794ff5ef056566790231bd13f84b7f7825ff8a0c62e7e969)
(pk 9 41 0xa78abcef8d7b3a9fc0b53b636af07d7e2d67658bfdcc5a471acd9377526fd4dfb8aebe689f231f8b8216d99eeda0edea4707a5d512cc6bf8c68b4a46ba476fcda777de3aa9caa423e1cffcc8169ff2853d3f0b4863aaefbdee893056f8fd2d66ff4fe69c28dc595a54f18d793b33a5b1dcc7ad8f4c5f975a61f59ab56f99d966f9c1fe2516afd5496a336b7d5ab365c8cfbc3571682c8ed23b7a87d557eb3569df6fd6f850fbd7ea263416ca49da4340ea7623a81ad6fbe6aa938525bef9b304a70b47cef8fd4f0f7284a677befd1e6023b3f52e04a9d8f060ea095b18eabf0fb4ab566b7dbf9ac51afccfaf2abd74ac82d4b0553c012ca88bf0d49aea15ccd9074f3df1ce384e394bb26d73549b4738bfc28043daed2075699b61593b38fbe7dece2cf09f9ae4741f912eb636718a888662b83b78fba0c8e7ea88c9358facb2b5da6e95beb315d7af7e1c0a8f)))))))
(br 119
(br 117
(pk 8 30 0x2cd996a7bbd52a5cda1182401b00f08ec7f7aad2f6abad9197f45fe5e97e118dda5c2ed379049edcc762ce12a7c13f62aaec13af95476f2147b1de852f455f1d554bb058ae353a744e5d397ece80bc141985ce59c678a8ce769be92ae516709ec532353e1282b2a5465da30aec12350141bc13a66cce7b8d90677dc936b38f2892f955464b342216726ee4519b4b9cdec21a2aa0b65a451c2024180d563d8e0b1ee7cda0be532a7cf7af93e65090a33827e61933caa9e01234bf9717f5a3df9cb)
(br 123
(pk 7 20 0xa553afeb6e87c120a172113f8e0255ea83f872c7ed99ea4fe3b981204e5f04615b4b8598fe45380968f47e92d55f337b2a88abc05fe57c4e66c2169128aa651b670ce7531a27274ebc15995f53db184a5181638250b2ae53b)
(pk 9 32 0x3246e8d54a3029b1d9fa5b7d91a53ebe4b2974ccb319afacc7c2dd50bba19eac5475ebe121966d3f4761f771891b466749a2a6592c8d4499049ef16b8d7e552dde98f9718f16bb9f4cee36998e6a9744975766998824147999f263974a3c731d6cc7f354b2f7bd41297b930a36311905936e6e93f4767a1e92cbb96b923412f2e942197946c0412baf631e2af2795b1d8f42ef1df4a32749663a3ce3338ae4b0fcd8c4f78c90bd5bc16de72c150ea2795d7b0c378e3ecfe3e95cef653c94cfd24e52f191e7dead304bf3f50ea738c151b4ba2a2d2fce77a31f96cb065e9e8cb5e9ef1cfd71810b52c47999f0b77414ba8daecdafb651d8f336a5d7cbd5f87a4daec7c1f0ea05fa797d3bc4a3c99f1d2ea37daaa4dd65b2f4f53e32424bff029474f1ea15de097ccee57d8e7d3693625698769bcab2097ee5a9b45ee92e0969d105d46538f476095963d8eba6d7cc251b68afc3e17f44da1f7b10b3832045e81e97620a4d82858bb57cba5a32ddec93ee72018ed4f051fe516a2d57f8f172bf055e9e83e0ae97a8d526019bc71dd0344bfde58eb7547926b67590947e9ec0acc5b5db285b2f36c29f8769)))
(br 133
(pk 3 3 0x31cce9a5917)
(br 161
(pk 3 3 0x69838ce1)
(br 104
(pk 5 16 0xb3f438b58e09057be9b3bec25b07ae92de48bbd)
(br 123
(pk 9 30 0xf5b91725a88a7aad33639e39461e74e4639b4ec231b9d0ea1439a5dbe03f1d8415729ad0eb7c06c2ca7df833f77d3ae2d829a4340b6b9e936bf90b0b7e1df91283b07b496cc77312f7e34894fb9a6346932bf19c0b9449cf4671a4ea9f5be6233afc1e12b0bf4ca7e02ee4bf398c99e9e17f0f69791df0b2fe0c5cb2c1a5c2eef0cc34a5dcd7281acdf6a242ad0fbcaa99c21730cdfc53c54b5dca5e0caa348bbc8bf6730a1d78b0259b79418ec1e1d80cd625d99ff3477f5cc79f329f8f4332d117851b419e677dea2d63d2851a4e24f942814bf8b9aee959bbb3bcfbc9b574a31f02ad90b49474a55c8ba24d28d579213f0ab94ed52aff83c1fa2ce0ec9fa3692ae734bba4daf98cf455abf27d2f2c6587716f20f1fa231f934b4794b1294baf85729b2ff5f)
(pk 9 29 0x314b84a19d691d2d2aa0305fdc69778d3b1a260c779f94e809bc62862cb6552d51b28bde929ced23512d736a955ad7df6970f9cde51b7d63867691f7c9d83c556be5b3f1885718858b546eb4f944c98f1b2959c3bad18efbe4250c31b49bec146a12aec0b175919784c85de101e7d72c7d50cf9329d86edaef78377559d462cfbe0c8b5f81661063554431bfdef3e35cafb1da7f1762502f935f7d30d932bec8d0175a8b3c58b5e5878b6f4658599d442eb2a32d9fa3b790eaf78b4efcd944d3cb7907824fd63ccb9a191f2cada0d36a3438f52af5ea9b3995a250360277cc2ce3ac0dc58f8bb054f9bc0fe473b2553f169087f44fd109d9378ea32d83cf62a1153cb3bad263196201a9f546a0a128ed65f6ca591704c580f2e2d5fd465b8732d8eaa2d518ae3d46c768745fbe3496d2c2db4dd))))))))
(br 119
(pk 9 30 0x2945fc36929565c473184844407a566cd2ee3a6067a686a315ff7817dcfbdda5af055f966769b4d3a2ab26769b0bec844aca357a234e9459dd177097e2bce7e4c284d247f4817294bc4c9e8db86961357d34b9822bccef71ce3c0bd398f7dea73cb9ffce74da18f8c9ce63dc7bef7e96e2bf4f4f91c426ddd2d7af191a55729c5ab8460eb27b9498b9f7b31cc454f23c2caae7715b08fe4242bee695239ce16ce8872825c51b49ae59c02a7cb8136467554496cbb1104847b99ef1ef673fa675d967545dfdefb11f216cb842a30ea5edf8b0b233f42d5faca8884e3747616fc85774f25a47f73296c9e65d44fdc9c3ceaf671194e713380d8cfde7eadc231e6a7616465facbb433dd5923a5ca7b9c78e216ed2b2eba1cb1e59bf42b81fd3fa8b897e55e74ea463a6d7a7f3f5ffbf65b7550accf730d2cc7ac96bed46091dfba53b2e4ed5ec534e54dd38efbf53f98d17e7a8d9e44a16f0cd8093f8e0851e6d65a5ce02c8da3abe186d26974b0840aaba4ab160b7986112ed93272be8abd405263d2fddf2d9090e5d8a0be231a63ecb1f3a2e9fb8f74e5d86e74548ac6cc2964df167bd3a433ad)
(br 113
(pk 8 23 0x5be5b432b7f9faa50ed2c950d30e521bdc2b1c9f2ca3697ee320d13a85ce51aa9ef5ca7d6544ac795d850a79495bf9e6181d8ed20ef0fbe14b2b8534872b9702bb9542533ab57f19d0aca55fe8697698d34b163f49b862a73a183d65c4841b8f2b4abc413b9e4d0b3edabacc3e2b2ece9e729e2daa6186738b4ec0d3570f3de5caaff69bb81e0d69fc86729362a8f0eef767a19b83516c774e54dfea5c5)
(br 111
(pk 9 33 0x17e45f1657d9ef5173afe45adaa99c8b43d2515f9c6eb7adf83c7e958c37a8b43dbe1efd2566e4ba919d3a5d7a377be7904c58360372a21c12e20f211ebfedf2fe6f8b7f2bd712f56c1e5ea10adefc7819958ddbf3bea32163c0937d442094bb883c6e2b7be26b33b0fbf743edfd917476cbdeab5e4b66ba10797654569614754aabf2b36b0a9e77dea9b59255faff1bacd8e093baf484550b16e2d23b1a992c19aa276feb580bfa05517f594ac33ef8154764dae703d9d5a8f06e9a1f0559dd5fd1b5545b1f8a212f496c7f0fa4d66e99391b4bde9a7438bf3d2dd91754c2fd6c645dbe8912f7be446d2d859cf7cdc2b8b3efde9df34e5b211dfc3c4b21ef512ef7d8ffc4da675513ae74787ea5ca80cedf096575f9fad3ba06c8f2e9e9768b28d74b9734e772b2df3b184dcfdc524a4b69cf)
(br 133
(pk 5 23 0x1ae77db6c222f6afb4fbe6bd51b4c3e675535734ea78b415c7ca2a07)
(br 102
(pk 6 31 0x11f4d0adc567e9b4f32ed45f6bf916423b5b16c1d94058e7bcbb9c9a442bd5e2de283cf78a9859d46ba3cc4af7d5ae237)
(br 90
(pk 5 11 0x2d93a7f16bc2da43212c71b76fe798f5b2a5d96cfd)
(br 92
(pk 6 28 0x2fe1647f777ccec9cc8fd4132a96e929c050e4dfc756a5c0f2b2d86964ed5ec8d4f494959bee2b7494e028763f94d6b20a7b917be8a8f47ee2866e7)
(pk 9 33 0x7269a585d20d1d9a6e754cf12a5becbb026b4f9d3cd3e9ca7dfd358663d1762e8966d5433ee8ed26b74ba6bfbee0b9574e771eb1c058ecb696934b83cee09638f414b40efb53fc9e6f46165f732b48cfeaea69749bdaca9949d254241653d1c953dd1c4a65bfba52dc36d74d6198f57a2d42144ed1dffd091cda0aa783cef81c76d364128172a7e89784c34f5fc0ec74d619ba7595e911a4690f8b58e074bf98702d9a06dae9b4b73a9e3b64653ba4ee0b6388866e9d647a87f7c2ab3accd8ac5b88ed2cf551e81ab65eeaf7f8b66d6b01b37260239bbe8406b3f38d2675503ae526e7238b6fe0967cda10c6eb4b242f32e5e92e440728219b2d84bdcafa5c147a92be6219f73b1c5acaa59a26896546919d1df6a25dbfdf374ed34384a072c55a97254ad7f2dac9d8228412694aacd3e2c0afca90a37ee2ecae51a42c95933de5d2c4be912fa70cc0d0a7837a870bff729d4e44e88ae866733f5d3ba4120a875e81c4a11c71e97b678875825f65dba48e078d88f352a9f11b67e70cc153be2b1767619ad2ae18b74e7eb8c5406986c82b165b1d9fa9ae2f7c054f33e55462bc5))))))))))))))))))

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · exact close_prescribed hq (not_goal ha) closedAll

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1.result
