import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1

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

private def cellTable : Nat := 0x1000b68001ec000e200211000163d2f4400412001ea799e5800129e478cf3bc47a9e13d6f0400118efbbc7b1dd8004c4002a4edbb5000613b2ec1dc75e000ed000d23aaea40037a00142749d13a6e840030a0019d0002a8007ec003e0e5b95000fa392e41cc71e00082719c539ae21ce70ce7b84759c180064400154dfb7d000ab37ade400392001b26e9b9800171b86de000670002f80006c00030d9b6500011362d840005cd7b5d001018000d9ac6acd6b546d1a936ad44000ca001d9000218000d40006600014689a1346d01a467cd2b3c6999d34ece1b666e0016866999376cc4002c2000e2659958005f40010e0009e64991326c819463ccbb1c7018d80052c0038a0006a629898004d400272001d06198530ec218860cc5b050005a8004f1805fcc0afd000ad8003117c5ee0017f000642f2bc17a5dcbeaed000e580011c000e4b9ae45d171800461705be001105b96d8003016c5ae000ef000878003c16859cb4acc5a9658002b4001bcb1ac5000a28002016057e000f65795d8006315c56cb0ab4591592eaac18c55e000d1001008000e95454e0004c549518001015053e001dc5394d800114000e8a5a94531498002214851caaa8d000b328aa24001420009850941800299404fe000a5000d780070c003fe000244e9398000f1384de001e64d9352769a40036899a644f13127a9813e4bca1a5d000728006b40010895a544b129800594001f2000fd000db24a9212648c93a444a1218005540015c8fa3d000588002e11c46c8ea344811925a8c4001aa0017b0004d22a8a11644e001d3000f68007791043c88a1d0002b8001610c42c86a150005d212844001d483a0d000cb8001dc0038081a05000d3202801043fc829fc448fd8004fc000f20007c3e8f91f67c400312001bf0000780086400008799e43d0f18008a0f03be002203b8ed800810ec3ae00029001078008b40042c739cd00009800030e438c729c43a0e11d2700ea37e00048378dd800144003e60021500005800018d835e00226358d580088c00020699a4350d11b2680da33c6d99c370cd1ea66400374659943d8c91ee644002de00096318c580048c003560004f000ed18260400062000522f8bd17e5e0c22ee0012e2e8b91865c0c42dc6396c3f0b522e5a1562ce000cf000a0800600b02bc5895d000ca800380ac2ae0015e2a8a915a54400362001e1000eb800168a428c52944298a1800678a027e000d62789d8003a4003044d935000c98005889825c4c92c2709514e4a400316001e50003080078c0043a002122388d80082c0002c459142308980081c0004c4390c2208511e4209020c48905000d4102400921fe00179000c30fa3e07e1ee001770005e800518781dc3c8ec1e87580073c003fa001f61c8718007a0701bc398dd000cd0da364002b8358d5000c78001fc0038e0020d0000480000400454318c50000f0c23006417e0002a1785d0ca2e4003de00038168590b62c06615c338ad000450aa2a06814c348a5000d08002a05013e001581384d0a22607412c49895000478007304811e000e6118458003cc000de0006c10841086200440fe000fb000998001a4003701d8740f03907a1c4002d41b86c0f8358002dc0017c1986500069800244001381785c0c02d062160340ae00199000b8052144001b41384d000d18004282408e00095000fc80018c0007e0001d001128000801c06c0e8340781903e0c02005e001d4058158002481404c108240881104a0840019a001490009201a0600e02e000b30009b8002880801c0480c0280501e0202a00c248042c801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x2010200300000000000000000000000000000000, 0x69421c04000000000000000000000000000000) ∧
    ClosedState 279 (0x2010100300000000000000000000000000000000, 0x69621c04000000000000000000000000000000) ∧
    ClosedState 279 (0x2010004300000000000000000000000000000000, 0x69721c04000000000000000000000000000000) ∧
    ClosedState 279 (0x42010010300000000000000000000000000000000, 0x69725c04000000000000000000000000000000) :=
⟨(br 119
(br 126
(br 146
(br 121
(pk 7 25 0x9706dfa6c2bc92f2fdf9094c4e25db4b82207a09e70662e8a01fef5457fac715c8bdf22ef45ba4d31b954237185cff16bc349de9078c7a6d7be78664b5ac4cd26e9cbb65f90f92e1c1449c1846372d497669a5f082e2d18ddad60a07a2ddb6934d12334da458e3743)
(br 118
(pk 8 35 0x2d8faed54ff9e1fe5d6330c8bff8ccff7935663a8dd8e9f1e85bc23d49aa85fdc5f70e3312cef35899ba7119a6c7aff6f2fc860a33bbc89eb20d55db58c664b269db363c6f3b05699f4bc5ee1d24f02b3d847644b1f3d1e320bee2f9878730cef230fe7fc990ce91e679d4b3237bb1cbcc4dbf7d3bc0be7ad985bc5e09de8757e2f5bdea8782826f7339233d8e4b92aa1757)
(br 103
(pk 9 24 0xf52ee670949b4363bde0be872a089a65b3ff497bd632efc7bf8cca2dfbc190609dbdd66e17775a2dbc79f0c29569b45b7ecf1d41057bc5f7780889cef572aa4cf709d9caed2699566eb436e24748b078df8e089a6e309c6e778dece44ad95e489f79cdfc297e3d8d657679b45f63a2da45d879e9318dbf70e61c1994147a24fab7ee1c146f3df717c0affc49c18f72e0be7baa2ee8db4af9d2e4982aa8f8c62f9d1bda4a1b1ea57bfd06932d80f318232fe3832629d6f4f0ca0cdcfce264af5a9caf5558ea36ea4d81a340ec35affc08d694a6f71b458b04d26f55f5cf3ffc411a5d7e7fad7c38ff4567b89e2c3370dee22e1d62a3524b65f9c5eed10af39246ae03da42527954fcd2bdac34b8c3ad693ce1acf612b8c753704d3898ff4f194baab7e5a3e7044259301e7e66d9c078b86ed32b8de659113e1)
(br 113
(pk 0 0 0x0)
(br 114
(pk 4 6 0x7527241477bf5569)
(br 98
(pk 2 2 0x12ad24b)
(br 116
(pk 6 19 0x11cfc7bb42beafd52e027dbc3859056e875050cd9f14f5e95f79567b595ba74ce361de2209d710cb0f2d4b8bebe74789c878156e0cabbd1762637)
(pk 9 34 0x7f67bb65552adea4c655ee930a263b2f38ccb5642bc6466df9945e5b55f74d925869b19b496c28ed770e5c249b95ea4d878ee72b6b316c4a8f3dd0cf7c8c79f8731585c6de2afdea9db0bf9eebf387b11040cbcc24c45045b54deb11f73318e0fc59852c7627007dc7873d566d2690f4b61f2fc75218c68f4db870ccbef404e8f4b2d8be1e6feb4ceb112092d0c17a3c86dfe1e8b16e7999273110f79f7739046937aa945edf240579c878a46b6aea61d5f6e8d652a28bc139e2d894c38e331d5369f16e4c870622ce2455ee17bc5b619be9536a2d4a4d598edbccb9e613197e3ab8720c2a3d3e4317e9154f65f170ce822d1392c5d86ba72e38ea807d07a5bf84e925fbb62f8b6bba6c6f4947a5c96b3d5e67c3d3e43171b84467e16906ff5c23391a2f7be1ad219874b44c2da4b30b4d52fc4b9726d567c5f1716e4446dbc26469144e615537bfc396af6fc5e9736d74d89a2496438b1b83c55904173c5ee1c7131a6dee65173b1d53e1c51e9f3b17554bc9b13022862ef91861f52ee2e9717c754f83d74ce8bd4da5cca1390e0a3cce8d178ea9f6982eef))))))))
(br 118
(pk 9 32 0xaa39426173bd5f38c79efc38e391b8c14710b7647e19be0b8ed0f70eb187ff733f0c93a3239261e7b0a35f7de6187719efaeb04c14d33e67d7e70e4fb97fd3621e1776f72f23c8fcf758c63305a6c5ee1dbc762b8bcb83b258f566e54482d360ac1dd4a979f1fd266f198ea23cae2f04cec8fb334cf7faca6f7bea9253c9f717fefcc319526fa605787eeff1d0cf352e0a2f6e99a0a1370e12657dc6325a1ecd20e10ed9b8ccedd2497bbb58767d75b0ce20a8d8f6263f96c7b33b2325b7e259797f25365f3080c197dc77f0e6d82415d9bdabd2e3be6c9620b0a6ce20a2f606ec966f1e9b0ce9f23a8223b7053d8981117937fdf467cc3b27c5e712696e49bfdd2c97eb304c03370cf4984fa6e4b1eaede117def1bb1e486fcc742fff85dc3de8b18ce4a1e6fe5704466af617f59bef79c52f2a47e10cf91aaf79dec33e4e22f4bb1d369f759fc65673df34894d82dbab34b8f5842b185d9b925845c371dcff30ddbf36a95c6e62f32de87632abeee6eb4d8cdbf37f7a716eace4c71cf99465374d9b54ae62ffa3373c4b2f38e4d2e9bff19b3e749f096826afc2090b391934675b766fef5898cd26f7a5d9a1383)
(br 160
(pk 8 28 0x3e98ea105e6c75a417e33ce2227171bd5c448a3aa273c5f564dff827b582fd5fbc1c42ea4b86612f79f060c756834d19e4dc2f74af6508b23f8493ea4f2dcf05cbe2fab32ca837906caddd3785eff4b4272fc749b2271b0f85ce3a148dc83ec8bb6df654aefc71935bbaa9bdba8fc20324e0da54a69914c39b688be41c884f84664f2596b15bf2681b219de2f00cdc65256ac5fcd1ee6f29281d665fd08eb8d552acf48b74891bc59eaca8326c03dffd34caab467d62082301d0acdba5f9ff162fcddee16f19b64376cef7ba452a8b19528eb28caaade1b8065e83e65af87)
(br 174
(pk 8 26 0x1de0ec98b8e6730f6862e3e7f710ceb34e78477c48db08d2c3de934dd817c24bc775b131982f9e4f24c14a1173dd84ae0b3ddb60befe21eb7720bae4bc3fbb75d444b2af77bb0bc11559bea1498b6e7e31d70f45bb66fb095cc3572a05db6c2740b25f3920b8de3bee0b17acc17e8de1e54fbe9fba2c9edd269ee57762f6cd24bef58933e5b379de5795529f70da77e1955b14b92f59826d2739b8affe0222fe6ab39fb9dee350b1c2e039d2baa9c6931290f16f31b82ac449e6995dd9cc0faab44f908c9a4f19b1c6fa476919c9f63c772a272a85db6c31d5bab90b82cbb81f5757e4b60bb3916ae4f894c373778b79ed2318b785d8579539f7e1d5bf19f585e01f4121a369f62696d233044f9e66efa4f9d83)
(br 181
(pk 9 32 0xe841e9fa8d827c634d16ab056099b5eac36dfa3c963aeb3bd065733b0b4ae469a851ecf038ebdcda87b8d77767d6f1d9568ff7259b479fc4271bc1dbf46a0e4c71e89bcfbd97739d341d7b8062f5581e77a4f237d26cb8499d9340f466d4b83b92756d1647ee4f6904c67cff19c7ef1879f55bab31c542e339f87107c676141ec1ff9ee5e3b6f2e47724f7739b98415ee41cf3bc2f724ab173ecb916c2090bbb26d2c9507cc3db38755aa957fe97678ec2b8c1792b4174104c0f4e58ec3677a4b871adc74261aaa44da4d3b49058dc5b13d637a7bce6fc06b6df1ba4d8a4fd19b51a06c0783bb6950ba2c83057aa5cdf7dab2af45e21b82d989f0bef0289c0a132846fbce8d68bd5368359a4dc477ba05a53440e50cbf1814aedddf95655d0c78b6031794ef4aa8a3377bdbf55b79ee01dd853adb106aa03c9bb52526bd5669778a35f4ab1b529c56337c7414f70187555f23deace20b861e87b43db0e9e7e31bfba7bfbc8db79cddb61b3c787136849e01942e1d0606cdf00ceb34affe5505379786f822dfa2f7b8e9d8ed2cd33bc3787b1c9e5700d542e273df7e63)
(pk 7 28 0xa9f63979e7719bc0fe1ce702e2cb93582f360bbbcd34899e9f67692ccf3b0d3ff46fcb8de45abff8b379d3c9f45f58918fc2557f9dd5878d58cd494130a2e5dcfbfe0c83cd13f24ef6966a4d2eaa5ae3df8edc39860cdc03))))))
(br 162
(br 140
(br 146
(pk 8 28 0x17e6f6176f1bb75660bbee588bfe65dad1b851e3d4f445ff04c968d2390d66aa8f3a0a38d96ffc2ecef0dfff598bf8d1adba0705488638f58e2cc2471ed040eff1d4392263d056f2a4848599ef04d304b1ca41105468ea595adf544b5f6c2f855ef14e348b0e479482937f5c6d3f61362e3302ad718487269b48f69158d049e92fa895ac6eff9f0ec960a2e528b4105e6d8e8d34d26e4fa5e1ecc2c7179f6ab8c9a378919824ecb7ad2207b559bde3d9347f1eb863e309efad8e71afc8f8e4f92c76b458dc8d9bcbf49ff30fb8edf18ca2c2ea559a5ceabefb0bb969a66d05d97eff76c7b19cf876347dd55e94bc72c14b37fabe372f07b9157b45bafef3)
(br 114
(pk 8 29 0x2db798f1ded47b0da76bd79428ab58dc15c64334fe9de2720a77dae930bb0b6fba58e9734c0f3bf74122d0b290251ec5ee304b25052682577948dccf31db49d30ad556fa736f46ae85bcc07fa52e730c9067cdee735dc8a5b646b58725aaafa319a60b6398eba39e3c4317b15f51a6e63e1fb2ab8cef43cd20a63fb95708df9914e7f60dd76bf9eee7156ed4a398efdedbbb2debc9a0ad6606c75628fef1478eb753eab7b56bbd)
(pk 9 29 0x7f1d8668be34da3432b486b3090654ff8764c2945848ccb80977a245813eecb17d510f778e4fda8664418d2da29129f11420fba04c918e09287fccabd935a2915ad26c67fde9ee6932a55a9557e0a50b9bb106aa89ef6e894730bd5398e51c05d31a0513c3a8e925bcd2e9331d6d54177f81f510cfd01dfeaafa8f91f45b55e97abfe316d42fca0af737b8f45ed5cb052f4d601fe3128ecea366cd5e473eb8f4af52eaac4d77094a6cda4d7ba440e03b9c3b52bcd69cae42e3f8e67f39d729c85d3efca39de92699696a719ce9b27d74d30597eb5b88bb5da7f8efe34d9ce0b34eba8a71346b14489cea5197196a2f9bfd258a0baa9c956e424d3128f2ae396c8afbf67d90432917df1e11f7855f05b2c8f81d8eecd32db151314624e67b30e28a2c0f1edfefb4549218b67b99025b59121bfc8a61df7f4237e269a3e8f5da7dc4da96a8a3f93486af8f5c289aa3aabbd6f3140ac96b1b45ba92319f2a17d6146f337)))
(br 160
(pk 8 25 0x550ba96369f75bbea4af685d9ab31c6a9d3fe6cb4e3326d26877dc61d30421ffcbc4bad5b50520fb3417aa26979ff4a6d5f82b2590e82232ab485d664337771195a9df2f0565b2d26fa8238f18524c22eef875fa4baa94786b3ef58d3efe2daa3e3ade0cb15264326acd547f47dbf44439a2b310e75ef1eb275415fd0a70a78cceb156cde2717fbe9ad5bbb44ebf99bdea8647aaad5fef51d117deb9c5075fb464e33b4da8747bde8ef3e13fdfdf11bc2c54fc1272aa07c860ffce7c8efd6197787f1bf0a901d54e817aae219ff0183ab3fac5b588622077fbac396fe65493afe68f77d84a465348f1f2e1689a6e6c4d72ebaa926fcdcb)
(br 165
(br 146
(pk 8 22 0x7e42976e7c8a21fdbacc0d26c8c5cae0be11f4d04aec2379b517625c5d05681e496f4587a6128e2bd4756b2fc143b2e190ac52da97e0a0ac86c3d9da5a8f43cef4ffd1eaefae58a2d8ba7c1751479691f5fbb7d2f3b6754a4f23b448675eb598766bed8a07a7233610d6de0a8f26a9438f7e130fd2d4ed4d8c906be8f499ccf29050d724f0f66503d22c712d276310d268a3e7027346b7d0c6cb4f1ef879f4f2e11720f59f63b8ede3bd42eae23b98e6bba3b96d2dd635beb1c8f8b44a6d72c3f67d43d5)
(pk 9 27 0x2085c87494af2d19becda4d259de9f820b079cfdb22638a8a7291629256d1e455c96b35f4475ce13be5fcd93e6483d64af626ae25896aec3f60b8170733259359a92574e4a2822eff5df54c54bbd51eb58297e4d3895c5ea441c2611713f579985149f5557051079b89deeb15fec44d26a48f9780c2ba880e49995ab151e195715dcd967c63611de9fb5986e45c9854716720b95d3b56c975f8ae2b8b5d2cfc124afd36c3df10c8fa5fb55a2cef85c0bc3f0b9ae4864e7ec5df7f1dffb20f31d7798186f7cc5dd73e61046b6a2455e77975cd6228793cc3696517ac98833e11ad603eef32945858e92f53d506e9abd516c2e88c175a846b9fbef9cdd6c78f89677e4a78578fa911313ed63c53a20bb1ca54ad1458232deb47cae9f653995d44bdd8762ef590ffa0af1412a1865b49a3b97730ecf9269ffb309485d0e4fa396d080bef93ea503def2ff994aa58556fa194b93cc582de4d2d37))
(br 170
(pk 9 27 0xbc8abeabb2da722efdffb35eb1a1e1a60b76a13e4ae939766a352bccdc4c472ba1e4d1ac0e32b52d9a69c9440669146afd063e68709db579bbe662f805f310a34f943c6643aee9328beb340f9f6ae2f9d06fcddf2b8eaac13be64568a4cd339a793ed3f61288eef03c68fdfd1a7adf609cc849b9c835cdb9ac6fa87dc89f3a6626d1dd6fa16cd104856afb2393464b65f81ee601e11db496d6a0903c47ddcfb683717c48245f9dcd8cc3f85b34103c24dbbd0e7586e211937dfec4d6bcc8e9cb081efb2ea43083dd6e6612147a6d66fb5ca73f466de5afb0926acc9ff78c63ca3291509c407f15a8ed94dfcbcf7d8c477d8cabd4829cec604e6ab93f042d9b328caa708ab372bc9b416f0a799866d3c49e116c64fbd82a72a4ca43fa028279b0beabfb37be2c69b178a4246361e601a3d8a6f34c35fd3bcb687149f40e36be70994aa9a437d82955d8ecbc845c3bf546b0397e91758c9deec8384fb3903ca44246d55bcfa21b91f67d5f05f31df93268de344fc3d04b62f9b51ceffd8aeb4373bd55221727ee4660bad3beda07be97c9)
(br 158
(pk 5 22 0x1792c53cdf68b69059ce5c669b0485fd6cd2d2e9f2c26fbdefa0190e8d)
(br 164
(pk 7 29 0x1453e13194782b03da51d3927b1536319a64539fd8e78b6688f84ba11e7c64aeb265fa5d1e1953e7f2ff153927fec5c733fa57b3526fb492ba3ca2c25d45f59ea3273937d9a65717dd6978d21ed253f4294343cd37e766b15846317d16c73b19a1ce96b756a5b)
(br 175
(pk 9 31 0x74e2c651949eb36065e27ae9e460b8d6d2a42e0b6460ad1b47e3e69c81332cd05d26082f89516287d37fa3f39b34c49f1e105c25498cbbc71e13180af99a651498ca63aa24f3629448acd75b134d97c4f5d1a687a72897fa0b989efca72c4d1a4534f0893c2b19b443ee3055ac037f84417eabbd37df0e651526982cbaeb1c69f65937677b0a4aa98e95fdf379f2c4d5cef9cddf606cd2ebad549ec2ed16ba6c4d1a939713ef78bc89d2aa2590fbff3278aeef024be69914f95ac178f39ff8ee49cfac17c72457401f7d87eceffd19865cc525734d051609acc670a7c5e5177c930be25d8c6272ed3efb34c9e078d66f7d9b3985292f6268dacc652e0bfa7c8a8f628f6ed987411ac0f4dbbe3a6964b90ccc8782c69c79a2971be8cdde0ad544fbed8e96735231a4487a4f34090a2392c15791123e8a9134c9efb9b2af7df487aae121e43be7157de0ade4993eed66da2e2fc089efc22e334dad6fa0ba4fa0cf9bad9b3e8721)
(pk 8 28 0x7fa5cc7aa2f8420a4d4bc7b348749806458ef822b8ae9b4121dc8be0b8b99b0454fd9051305747b9ff12fb65ac2fa4ef18d0f248588fcf8ae4dff9bda462472c95a5635244aa9cedfd0f690be3887a5a7eba8dedfe82d108d36891ec5f128529774c0883e2251d0e31865523ffd8aeefe6492aa6f9b14d33bd6b4d237112bad53fd60b8f68f75ad089573bd1c2e6996a892425f305ad6edad62d1e510b8c68d81f7114d23692db14d37da7978863da5bb6e6e34e50f0cc192d2778c60b2fc3df5859c96897baf40c8e6bcbbb35f601a6fbe0d7df63aebb093c6aa5d05a6c0322aacbdbe2afee1))))))))
(br 146
(br 171
(br 133
(pk 8 28 0xc7c26732b2da4d32b93df62d09ecff75f382269b498b7af501f82357b29dc22d1d34d631acbcae30b2fc4751e0a430ccbc8afb9b0f6122e7deb13c767f1d9cb3cf19bc261c114789b672f19df466f138b48228fd033ea55af32c8b631e386a8457af89ac1bcabdc1136df5be178519e2cdd41475910f71c2f1daccb59cdb3882b1d17f6459a59df6ab47a5930e6d8bddb071699da45fcc1beceb43919feb9828d607432a8ddf633e28480e78b2feb3c5c6bd1f294dd960acbf38accd2f7762d4d24429f7ec6df3255a48666479a70d8fade7)
(br 118
(pk 7 20 0xeb3ea556332d22b18f51648c6edb982489670bc5d9a0977e715abac6f7a5f914335f2b8edc1229a6098f6f7b7cc53a65b399eeb0565fb9ee7a3b76affe337f7dbfd74d9e3daa0479e10e37acb17bac6fa4f79b)
(br 106
(pk 9 28 0xa72c65a52fdba61bd4b9ca3d1af79cb4ca25c2a5622139e71af69dfcfa5324ed81ee245e4a7b84e6e395ee0f8f7bdfe8dd96b181f821d3aaf19ddb3cebe72fce504cdfdaf5a5adec6c7ce07f998de1449db1295cced3f4c63fc0fabf8dd7a2f7dc6f0636c966c32bafebdd250cc3090b986ca55afa6555b2d9a4f0b93426c5a1996bdf7309d04389d0749e7049770b90e769ea3083e894f7d3354f70a225363bf58e6503eb18a44e3a6570b897f1ef4a2cc304c4e48242200fe1bd1333e8cc573b0a6fa09e70fb57543beb0c25891d279e741d21994e59a4c675a55a568670bee448dc9e6475c487daf6f1897d89d96b5279be31a09e70895fc2783b395effd5f1b84a8233dacd96310c2789bd13c13a18b81182af269d78cce2bca3324bc339efc3feeb2698411ab3942f173aca4649af7b25448fe951790c6f89ef419890bc924c11091caca61369ca9b554ed30993acde3)
(br 103
(br 102
(pk 8 26 0x39263883fbda4bf01c467fd530e9b1c6f43d4ba94da3b1f01fadf9f51eb146b63a6c5f4b99cc395cdbe2dd24efc419c97e61c6b458cbac3d076eb3cdcd23b56190222495a516af6f5e93ff294e57af7e71ea5cce93557148a6cdabd38eac4e5ea6d4af15549bda3d35e3dec39b44e19c4ee26922fdfbf046bdab01f3ed4138228703588c87ff2d6f4394887f451f27445afa54459cbfe7bdb33ccf57ff3850df3a397de03cc83b6ad550479f3f2ccb2977f679e763864e2b52298feacf1dbd3c554271ed9c822f51dbd459174828b8231b8d65b67b1da56a170501f2d94b5038e5cf33e5c97561dbf194277bc8a951fc645c65f12d487d869b04e32c5bd196a904e555cb344295f2bfe213d5817fa6bff7)
(pk 8 28 0x1ac451390c2536995eaaabdeb5a95c2712b7a2f67bb645328f9e3cf73f9ee7a328475647ee8279b177fb26d0e478fe6521c1e2418c5765894ac892bfe3f3123190eed95f457fe3832ca8631cb0486afa48be6bfad37126e2b87feb3ce6f850d30966c5f2b937db4937c7b8545b2bac7b2249e932a558ddd657318d31385336876724937ee3aad5261648fde90e6f913963298dfe2913efcff39554274896cf9051ba3c0efbf781578b8ce078ce7f095969119e6cca7587a6e27040d0e21fec69f6c2e09d5c57f7ad))
(pk 8 30 0x650b7efeddf8e9e70f77add58debcf7f887b639ca9252933b3cee20ed491e58ca5b693cef7b2debde269253ac76ee2a0af05679556632c727b0ce20acf34b2d8ecb04df9efdd499e76797e65b52f5141ae096d9af105fd5d4bf22b1d48c4e4111fd3b4e57bfc5ebd2e76df8e39e4532f1e13dc7ba969458f65dd0d23269a1b16c2af49499a64f3cf84073a558f0244ec7673dd24bcc74355795cc28208a3d565b21828bc4367049166c3332c4ff623c15547ce5986f524cd1b19c6733d232e78278232f191e8a09b9785e77d8cecf228c65e22abad)))))
(br 72
(br 159
(pk 9 33 0x1e729fac2c364b17bad7ab504bfc0e7d36d6becc2b617894135503e338320ced260730e09985f4eea93563dfc3f209f6beb1d6aa33db5574cb6aaf83491a5781cdb58d945aad9dce4d5efaaa110bc8317fd58ded36e90bd262724c9223179a6a4aaa5dd7e01c5ad5e1f79b15da44f15df7b58c20607cfa860919c9bed2412a904cf6bb3e97a36473a7db1c124745b4bbd9a0795d89d0f6103906a44d0ed43d495225e4f7d4980e4f28cbc667417a6a7ced263afa4f29d0f9bb8bfde1819d3e595ef468be7685ef7baf106ca2f2d13557ff86970a07a5557e618bc76f42f26cd87aa6b299197341d2f558252eda6fe25d543df487bbc8e924f065da24aa4477833287691d0f430cbaff7e62e9a9198c383d261879a6fa41ad3680e6d3261d116de8b6345a088ce487bdd9f2eda356b84ca41d59333e5cd2bf26d068632e6dc8aa3aafb75f65e17afc3b939e2beedb41258fb63b0ac132f7082f77fe2fd35a59bdf)
(br 175
(pk 8 30 0x286f0abf949a55d0f493f2d327f95ebfc679f69293089d1a3d2b9ef4a2f14bee2f61a7dfeca5aa1ccf7f8565af2c4f65d2501c5ea597053490e5f0bd55eebf10caef5295dc0721f5415ef07e8bda53ea297eb33b2d417093d9b36697d17dde45aab2347721caefb09238c3072363b8343d553b594b59d4931acd254fbfff7956cb6d32cc9d6f519bd1daa9e87a7c906ca138ea97614fa1e3252defb8871eaad986bd06aa270457a674ac593eb5551e99f24f19711199b5ee41a1cbc675ebfd97361d366ad596ff43d4a0addb17ca4edee1798769f6193fddfe0991f262fb2c75668ec2b4af7be7333a4d54938eefa3b79d5632ff82b4bbd45f1972c29762fbe724f136af0ed484c79e342f0abd51)
(br 183
(pk 9 33 0xccef6fe0bf9af78ae47b46a553e8fb981f04ffe7fd530c14930f7c13b34da9f9b0f3c6cdc13d58ca0c20f3def4b8caabedcc1cabe2094abbe5fa7ccf3733fadbf14a0ecf4b92dea82a4a8362aa9153e5704a3ef6dafb9d603afc27b3156b54ffbbdeed84eecab8f1dfcf27dceadfece47b99cd725b497ab1323c6d4a1196a4cf5fa1d9481f065b01fe969de1dc18ebcdca32516504e5aab492f8b5bdaefac64d76fdcf38efc41305667d2bf3aaa7dd6d28f195ab1566ff6fcf4789960c237bbd4f38504e1e7f74163906a9a6778dda7ea9281f5c9dbbd77cf7517faccbdcf10f067a8524506ca046e687417d95ca25b5ca1e0aa52465057bd2427098a5f65b76c8e699de5a5cbee491fee2fde7399b972670a28e79ee273983bbeec62bb51acdfeab04e5c765f2f)
(br 179
(pk 9 36 0x43fda2ca452231bde7927ac0ee6e61b7b4f40ac1f14a8608b4c99b4aa43bad176629412ca03eb55c52d2f7c234e58dc2521d1696c709d631f3b578f6ed86fa407d4a48a72510da64cd2aff56b512c9a5ad2238314c3ced9a4be7cc74fbeca66ceda4b2cfb139ca8b1ed36472908f32d8ce107eff609cdddb3de2f3d992e3807e5d45dd2d4f3027e71655cf66a4bbcd32cd91c123b8bcce3755bfd857e7f92ab31ea3c5e36c3d6b060471409cf41023bf4f851bfc92591df647c997ee63fac69b1b83b8f70eedfe5997ba65e11e997db7f829d6c2b1bb6f78f45e3db1d3e375ad9f7c2597892a5f6432494f366b28e726ad8415d6e0f2316c5abbbed3641c2c742bfdc572977d873c52e63721bbefb63a6cf7adb4823262ac775f87a47fda3bacc11451945ed3b905e67610458e524b36df677ae9a2da4b61381e0cbf79c453ce3bdf655a9f7658157c114eaf218c3efbf0a5956b48aabb695e8b34c6f9a026a5bf1f3aad550526ae026f399d68a4f38ef3ce452fb31f796f762827d6a20bc4e5f)
(pk 8 29 0x20c5e43a56cfacb69b22944d377df5072c232457e2f85e0752a7d8eef8be4d5597fef34b695c07758bd06fb13957e2477ed8838ee2f7db3ca2efa953ef12fd22ce09f348330d9de72b35229f278ea33cd72fa4765177272668d5abe9a60addb6797e21b17d7a6d21c8f845117ae5e723d0679d9e7a1eacbccb67ac7bde3d5a84fcb1ead67261d7a7ad59e7236a220d947adfbde93b93691e08cf3c18f4bdf9c46f2c2b1f7ea3da92a36df8a2664f3ce8eebd0be3ef7a4e94f552aae6c1d6d4c5cb613691d7e47a95073e0385e79c9e3d349bf3b3589d7cb66d4772fc158f3dac1249877611d5bf1ea7e5cfb2fc5eb1a951edfb0987b6bd1ea7fbe61b4b93ccfbd5)))))
(br 63
(pk 9 27 0xfa654db7e83294f96cf709cef259c40e129a6ff32a4948d65e1ba0facdfe69b465b30bcdaf7fa9ef9e0a2f906139f6118bcef863f1452374a36afc16cbd1475f51e85e863ee3ba3827df996129ff76881fc249f95f759b136395df62f1ad1dc9efab59a6ca4d91e5e5f1bfcbeb1973ea85af119af88e0f5431dac750bcf462eada094fb44bf24f7ecff717e5f04c6e520ab316f5cb84be61792c57832ae6bed8a21ad39c91391d3e32b7f48a0abe2f4595f7e5b34c9b452cc8ae72aef98e08bbeedac6292d41e6319de4512c4e69bec8f1dc05e64aa18224722b1cae69beca4ef77facf51afeb1684a8bb2552409d95695c09fb1ac5a8a4f34cf7b91a7f48bff77c2d13dac921393cafbf22c098ee69bde0e2deb3ddb4efa5516e6916e8b6363fd6e78aa5f86c0e7797389906b67bb69cc17539c3d2cf76790f5fa90635f90f76dfbbe1304e7bb2e692a13a0d8eef81e6f8c33758becf3b03eb196ca46b22a6c315db22c19b64b7d950517c653612af40eb4273efd93c8e87)
(br 54
(br 207
(pk 8 27 0xc2677387bb677c114721e9e6994a48285a96b57270f17a36a4acd76ca5960a74c287df38a70b3d6696dfd3e79d166da360f60d36edcab1c95fb124bc2518cbf5730e69dfbe734c8e43d4487f30284987add879cbf3238320d49448eec9e698cc0f626f69be0717d7a1319aecc4eac771f648bca29555a6c937a3333c5ef38ec2b2c098f549bfb914c775b3e8ed96a43b7a376fd545f67bb687186a90e096382676617d52834919b7e27)
(br 180
(pk 8 28 0x254ed0f21d8eff77c3383553ce3f8667fa99b19e6074796c6e28fd906cbef989f6d8e43c972ace6990c33d54f1fe960290e3a95038be96cb0cfdf99f7df5e833e69122829a657319f69eedc77009a3b3efc3bc14cc131b93df6699495cefac451992e4924a5cdf7721e7abf4dfa0949d90f7d4781e31b7e82863591487c934c6e4f1383f9eb2bee4db989d1e57488be653df2d9e373ea1c7bcabb10e71b38c63fbadf64b48b132bbf384e7b79aabe0c3ceebe6cfb188b7203e4ad)
(pk 9 34 0x438aa8b1d47b652791def5e9e749e6779cf445f411e98726199d7550d2e30c1bb60f70bce4376df8a5443b36452a90e52271068720ea9ce6d2e93898a5f6092bb34a2eb5b2a8f48675c1f7c47b2c0f1ace537d4aca9355b907aec0aaa76742766c770b594bb69717d056a11bfcb4bf377a5c320d8e6719e30cd5c241b6d681f3b7bcddeac74647527a7c13a936c8e4304e12197da2f97eaaf43ced9c766719c93ce7b427cb24427bd3da3a8f477ac5a52c793e610fdb0cb39a6923729219b78a55529dbc72d21c767261638225b219b6edb0e2afdd3e735f8be4b34c8e4376dbf16acf96091bcd813ff8dc7f3db36c2cffb10ee34f81ebd0cd4bead6f7025f70fa444b318a1b3d2d9a612e4df59ddb8ee12df68213f34d8f4158d6698cb541ba1c96ce0de6c972626d9def5eb1c86fa698dcc65b4975b7eef2d71e499273d7afb488971dccb69926bded9ee87df1bf76e334d541bbeddbc2ddc660796bea4d566d9066cbb4d612d053607aaf0a98321f8e41f332fbe61aade96c8625b2df71dd1e79ee43bf71d553ce6da3cef7d9eeab3af61b9a9536ce558ee4da1997d6bd5107)))
(br 45
(br 180
(pk 8 26 0x4119a547b1e707a3b90eedb0d56b4ef2393c5a2e14b86b46983438dcecefe61ba97d67017319947fe621cdc4e33e38ec2721f578f58376dba8f7f8224f5e949af0b96cef63ae4ff8ef632e50f69044ef294596d8e43895247789576f785c5f1bb7522b5141699e567c9e523192a669158c87df94a047577e9237ef95f1e8c6eb057bd5c7dd51d9481f2ba2f7e6b0175ea5527d79aa9d)
(pk 9 27 0x4eb412b48b8bebdc32fcd2ef38d0c79d44079deff17d7ac365a1c129d0479bdced06cefb1ecc39b65b168b82277d7517ea58e694f0745d1c73651d58e5b7d9de2fb3cbf147dd7a733add2971f59eeabf4eb7185f7e2d9d96c900fe647044b6914127bec335251491bbe9d9f39d6333588eedf84dc9863a7683df0bf11dd8c8ea4c9e6fd4fb9556b40c763a528d19494984ed5e1e5cb41beb28eca2bd3cfa4cb24ea8c9e77bc6e6d17cbff9471329a4eb7e2f97e33a38b72409e4d497a2fad05c27765579c2dcf76c271d19236ec7ab52fd55bf294c7b562beef46fef867d67b2d55393b191f2937bb2d9f06c56fcb68708376caaa825b37e8e8d2fcf3af4da2f84708ce34b3bb6199679def1b97ec562627478282f7a55024dad036182e1345deefc192634ab3e21d5483333aaaf16c4361af0d1dc12452bb3525d6f9474113be8e4f823b0ed968db44669303c87c23a8ef07abc675105c24e5e1b5e84f877e5510fa4ab1b1b8bf4a05eaa188daf526472fca70b2c33df9e74921dcd9807e6facb218e996fb06452916dde5732df661b3051716f18ee543bc2aada412db997))
(br 36
(br 103
(pk 4 11 0x874abac2edf9a6b5df1ac7cec71d)
(br 216
(pk 7 35 0x18e67e6ef8bedfae51dcd3497d85dd6dfd59c413269b5266fdcafce8d7bd8a3b3a8ee6f84e79d1e2ddea946567996f39de8ee8f09c76a887c4c869f194ea2f185945eab3b371546e9361a4824df3cfcd1eef9e83ace8d62a7c5e3a826c39705cbe5519afecc6773490bbae1e20cf51dc8e92fb0bbaf8c7bcaad077)
(pk 9 30 0x65148eb57a5c9743419d3b1bbde79d26974f8becb066ce152c9f19613071dc4b99a3f32d914435112ca48e8da5cb65117cecf62bdc8b90899d8621a881e37459de25ca8d6452dc102f7cab9a0ea8a7b7e1d2d8ea3d37cda4533a340e8d8dd4abd2fd4945f6fd26c3921deb12a038de369728dd986aaa58293835e954efbe6af51255db8b39a5504df92416fe2714487c4c49e5efc837bd558e0ac7a6fa4ee7093e1bb38e99ee4394a5cb6761524d339abababed8e2d92c116394aa93df65ad5eaea5747734ca32a2d4502f7c39c1b3d692e74b652c50ca958319c2feaf69619aaf4e51e089cd44654777cd339a78b6480f8e3be8aaea078ee73573d1dbbe6b0c7654bf9ff2c8c67175b0f9ee6e2724bacae4fdf9cddfb92f32cf3af51a6f8cc8aaa61678be977890d6c751e35a7c61cb3ce2fa3c759c073a9abc29bf138bdeee301e1e4aad17)))
(pk 8 25 0x4721c794efd4d3065fbe9078641853bd24435a26f19480a7f6581ca49576e3e2226dde2817be52539bb3730ced964f238bea52d6794a1c3bdd94b4a3cab1b4b8be6521ce93643e3955255d9c5a3d60c865277b88a5dabc253df8d2798b714ef6762a99a89ebdf11f7e21fe99eae3bd652538d6ac6aa43a6cb1e1f0dda60bf7c8e0719cd62cdd995ee92439d14e3d7502e0cd946e765a32a591b85e2c0e2ff37d9cdba5b43c0f22cf671ad8e6991dd457276ca42eae55731baf7be4f1dc94b1d63ed2ca4c393cb66fdc171d2f98ebf3dd8f5f6595f19b29f673653731f745f8e994affe21f7e27)))))))
(br 158
(br 151
(pk 7 22 0x156cf7bdfe5b17be982766613c7acce59fd84ede8d2ad3549413bb04e1451b74666d7bc12c28dfb194fe58ec463780f96a555935fe65bb7bc33bf47a345d77a7f442f61470ecbafa8d36fdb75ef47b082b49cb9f45e7a17f7cbf)
(br 171
(pk 9 32 0x59a5493dfcb758f4a2759ed2258d97cc671b7cde719c21f332fee362755879d9cffe7365d067ad7acb6e8f9cf7b8664925eeca4d97e6db0bfd49a27da72454102eb66c3478d69739ff89c8f65997be4a9ebaf2e8cc9960e0b5252e90df4cda72967260a03cfec72f66de249b7def6ebbe118be9725f3c331effc506b891ed1645558abbdeb32cbe431577b3665fd9f7cc896d996fb1952b39871c83f918cb4ba7b5e72f7bf5ffa7d891fb459f72a8f7b4fb3913bdd8e6f9122539deaad965e9dcd9d6b637c273246cedef1ebfd2e7da2745e73ae49d61633dc869c579d74324ddea2d22ab1441f451cabdef9797a416dbbef7b344e4a527e8c607d9aa309429fab78413a19df0b30ccc13ad0cb45149316299b2ace551a448a8b339be5a330581f292f049df1954dc8ca0973975bbbf)
(br 179
(br 180
(pk 8 23 0x2b88a091403fc45453e4fca8a1bf68cbfb2d2ea092c7947fc5145979e09cbe2ee381fec4e5253dac6824380ece25bee2c4bf7e6699348d74e7d641945fe0b29e222ee293c4d7584eb19a6cf4e4a2c55a05472564b28ef1472df921c8e3f96a09a68b2941a545f9b18a47598f2bda3f90c1348a7d44cab632dc83db396d5ed74c9e69825c1d2a6ce565fd9d6c5338d6cb7fb7f24fb964f7e7df)
(pk 9 28 0x61113ed2893586c6df31e557cf6efc65df37e03cf9453955a3d36c203d182b3c4b33f8abe451494527ac95732242b6e915df26c2c96c3a6cc6fe55d6e69b43c8b92e58c325b42c98a7ac301daa70b9aac3f9d796ab778f1eb9f1cc653f96ca0272f25f71cce725b4a2d2a5d19fed1e0983914b9b300fce84f769459762483929e336ab23c2c852fce7ba50e1bce19544965a273ace52da945bc2ef9971e714f825f305a57ecba450270b79504ebefa7dff6659bbedaab0175438e7ba6647396382209b496d0f2ea2d3eff4783aac9aa53230e5e78a1e691346ad3e21fad9e11a95df3d3ec0bcb71125aad8aa1690449add6796c5939a54fbf10a65bbe6de4a3fca13de60a27007610bf6efbadedc32ad96d28b04cb5e22ad97129aff309eb1cef4fb75462584e30d4a49475fe244b1189687059690417928162522566d11da30a1c11255eba65a4bd3cc61accfec3673c8cb772044bb584feb184e65fd8e5ddcce06cef1ea8d22c70eb56b904c7259f7c44e1b0ebfeeb62b0e94095d6583))
(pk 8 23 0x18455e7c1906cacd239840f45aad4940e8dc91132407778cc0fa2d2a0994f58ca75b0b751e208cfbc1a34e725735df6fcefb2c991e1ee67d1d613a56f5ef7dbbc1320ae5f6e6a5366701fa4a0520f5bce329cd3f12cf0ed236666d55c1e95eb7ea167a3dee75c1c99145b6d21f49566c4d1b4b9748efbc9437e0fa365283d25e17be97c8928cbdfeab678297e1c96c7d83e10cca9eee517fba02f36530cd91213de809229b6fb34dee27c945f2e64ad2361943b40f1b0e59ea50536c191c49b379bbc472f2f4e6272dbece74a88c6fef4b62f23beda548be87c3))))
(br 118
(br 161
(pk 4 5 0x2495f0a3be5925bc573d69)
(br 170
(pk 9 30 0x61599964c9324c4a4d0f05a6d05f28b73f064520f08df9f3979ebf49fee32cf68985069a3dd95267bdaf0d9eeda8d24fde0bcf280c19833c0fecb68287be91caea4bee49c97a82b27b3d7add7f995a31dc2d85c24cf9a19cbd5bc205e55139a32fa90c8aeb5d31deda35fef2563b8becea8caf6a5c070592cfbf6915db12b12cacd0b904674f7de13ee6ecceb12e4e4a135952f8a412393c07172f040c89fb195f6ceb3669f65acd5ecb9f84c2da67e4a2f3ed149f499eeefeb8313cff2f30c1bed3e09f79cc674a806912ba596eb9e698c6eb2240305fd955fe9159a79f65e27858eeec39e15e90c964d4d91512b59b51ddd76644a0a1eef1de1443dd978bf1d01e9194652698a653e72191e97077fbefe99ba5e279f4f9c2d3632bfcec0197efcf7308bdf3bacfadfde97a6fdcb6600d66f766d533c222f1fb85f649efc13ef6f)
(pk 9 37 0x2255da066bc8a3e7038ef0828761e1e8be7c66bd926f8dfba47efc4fb0bae488e76e4ac6e2eac5fc3397b8f34da45dfec44c9e622616cd398bc6b1d56347775b48fe0b9111324d78463a8ea4d22cd697dbad5ce375e13ed75d86ff717dda479cd9d845c59a3b3c9e07c1dc230ed417d9deaf8f621f1ada066bc12670be1eed86d9a1733f08ce4aeddd248dfeedf2441fd66e337d5e485c5ec0735923866f2485d22d26f552f2445e7b3b62f49055acde9e7b9be7babf59bb8af9a75df8cf24e7fdd9a69826d2c31d055f83b6891ef088e44aa21f9fd7ee617584cc3b58df9a8ee3ae77a2e4bd7a5704b0accdebb4df6e9de0a17efffd95361cc17cfbda5d68d8da060935e5dce6fbeb16c2c5b64a0975fb80bb1f6c094f8bb098e2f8790f2e82cb3b19d49f0bb773ddb2af44882d84df76d6a49df886ba10fcf92a77f5886cf8261e64f912577eeca32baef4d1c4c7676a82b2d7266d7bd9b0697)))
(br 114
(br 170
(br 133
(pk 6 11 0xd2b5059bc07f73ec4e37dea551dc79d2a6f5a84e572f7dada681e8d893eccdf584759aca5e9de48fdbe8069566b0bdcae7f)
(br 136
(pk 7 16 0x677d94a4bdcaefa7799e66320cd9a4fe6f2904a48385e02c4c195255be693bf7e26ecc5ea4e9cdb74158e8c633071dc96fc12aa574710eb47d3bc8e23f389678cd5476529659a699de932db7f24d3f623706764f37b7e6339ad651d8725a97c77)
(pk 9 28 0xbd1970a5d04ef05669b657293ce077654dbedbf9de57f716dbe9115cef319efba913a4933e71d2adadbf6e89b2924cd6456f46a0c32756b6af19e52dba53b4922912fbe12a96c33eed5e076c9e964bebcdfd5569853669a7dee6722a0c3b1e09eaa5491653bcb50e4d865e74f94a5d1dc65b5b256eaf6082faa5b0e4bf47723bfbb25878870a0caad5fce5678bd1ec8d494754827319b65fa5d3e1ffec2da9f746912ef43d1dc07f46d96bb2385229fb5e812de0b36c270edacdad6650deb536a909489329d18c8354073ca32905bef4279a1b9da165ee11b49af382519425c22711c2749a568ca2199ca74ca922434d8778451d2a82ec47d4a7c5e6118de701ddeafaf59afb36c26bceb48255f7094770247f3bd952a0e9bc0fa91dece4f4a968be2479cdb58cca9b0b1551e4990e85eed2e143310c19d9e9fb095f5247603cea93ed696af79b10eaadf195a4243212c10586566929b29c232ca8ca6107bd3ec743a171dcf7668ee45637d6dc1f3)))
(br 178
(pk 8 30 0x618bc78949d0991e8287aa1b51d17b878c7cc697b3e33ef5be2f63d0c89dd053064d54148737cda5c925e5eefc0717dbf139ba4d85fc7bd4884e576d8537a2fa6cae97951def7319125eefc5eca09c7b7bad37e9783014673d2e2f68ad4bd6f5579fe89f65291d1944eec8e09c3f84aec32c198c775fc657c9c77a094ec591a6f58e959f2f5ee5a8e09f4413a4829d8e97d2e09cc7762fda831e12841c8eb34ab7cd23ade2d0229b37abeed6af38875e97f32f4b50a7d8b3e98f9fee0cbceb4cf2180c779e7471e76995d857457dde7189c8e09ea82954ecabf5e711e5c658d2f4be2f6151)
(br 152
(pk 7 29 0x1637a9ca9f2fc651aa56f65e129be698c69104974b5423bd9d8a0b612b83e5bc653e6fa48f9c63f743c2faa5d5096b0c87fa29f6956cc57d22ea2ef44e5342f76c25daa416671750e7ae1954c6577d0960c03f7f33b484acd3b04af46627)
(pk 9 35 0x92aa51896199cae43b49843fa3b252bb7f3bdf60c6271fd1b59aa99cfb08c1198d9291303706dfcb1a183b608751c9e3a974fdcdbe633ad8e78f08eef30c121a88525e8231b79a608dce3aad4cabe2c8ec504b357ce3e757522db6e64189c8982fb2da44ae69905df25d955a586f918a5e328f6eacd49555a4929ce1fa7b8098b63bdc4597a4f364a6d9de33e28cf2a1382751767bfd30c1c3c4191dbf9a68292b52db3dc44ef6295dd858dedf028ced28ef73bb5a97e0796ca25efaaacd3e4df9f2084e712fc649a9320a0e3dc641fb8865e496f2b82d6ac3690943dad9a66f81e517d5a1165e43becef7385feee3693382d84cc2cd490c670525548705886b6f44e48f64a18df65e419f8315f3c2f4734ddaf43b4deba2e8756613a347696d0f04c7610edfd3e07c6ecd86d81a34e521a1ef704c2326c1969f64827c32cef441bb7dc94c957a13f18d252dd1d59e47278f692ed6682ddc837395cb65a930367c8bb8aafa347ccfb0cf7510efd30ef48309dee5a57414e4b6926d8efc8d165127ef4c2ba49fde389a1))))
(br 170
(br 102
(br 174
(pk 8 21 0x21d6b268651eaaec3a339c8dfc5f49a60c1dbf64ae79f4d06ab722e49f541e2d8ee0c96bd18df63b699314a382e870f4c9e748327f327227b31cdabcfb77071255377dfb997edfc47f761b1d4681ea221c5ad6675465bdb03d9e5b7cbf459e951aa8dfd3fe9a34d5f06097981e7341a1df7448f5a8b96ddb6fe0964c9e3343b48e5767313808e2d18ceb369199a7727ba89a6f443d51dc91442e5cd55ab9e69660ba93ec9b4ae4ef7e1981ea34967b756a8f05b98229afb6f)
(pk 9 26 0x79c3ceedcca2dfa3be9f5bf17a0e4f626775412510f4c87287cf3b3d1ecc5ea4c66a8be6d68b758a8796b7c3b3e5bf4767a4df5ba3b2e449bf07129559e82930195f5504a27691d5eda835e599564d9cbddf8ba8df91ad9e7c83a243ce0ed5ff4aba56c3f827df86b05c5b526fe3a9e1ad471b3e4f39967fd0d7efc5ed9e71f683238c9de9bfab7fa4b3ee45279c337ad3ccdf8f3c19b4b8278b98cf3b388981d89bdefa8f518d6c5193ceb967d524c2451fd510d7f4cfe23a4d55b3546b93edeb98729101e3ce5bfa07519f6f63646ecc62a0f8bdaaf9eef95193c89af49abd37104f5416cfb516d56e6ec245f26d59fd26825334918c171ac5b675528a7a4d9fbade20839175522424df2cc76995eae5f4760c03d58d07680e61b0492ca6560c6f138a36a47fb))
(br 156
(pk 8 23 0x20f36bf2a51dac2728c492adf021e56be13ef3de655ae59254c64f8519774775609f54ebdbba496bde9fb5bdd9b6a66ff8958357d3fe22d4da6583058d2d6652fd3e0ab5fa298251aab230517dee5f8c866369f3ee54da5e2e9bb3fccb5790d6add1da384a3b2e290ca5d565416ff41374bc0614c9b7495dd52e4f5e8873181629779574fd8e7fce75e5a93c169282094ba44227b8effb3ee0d26c4d72824f5e974d49f71a96556941a4cccf9432bb738bd933275f0f106ec28874bc1ad57a32921dd15e474120d2dba82cb505c6c7794b9d0f469d791214aa9e74b5a7dba5fa5ced1aaa2f0728e3bd0d057a3389c060e1d01cce338ed4f9551c5e827dff8153ddb756abdb3)
(pk 9 33 0x57c9b474b20b41190b9356b3784abd303bfee24de1dd36af62f4143c2e0871c97fed470550838dfba23b7c953ce47198725fad621c830ee21ebff6196fa84fb7105318473b2fff0438c83d5b501e8305b75f4a5361cad64d5082b6c4fb231b72754e52fc83a36ebfc9aa1050910f1ace3a01cfb57ea9f4e4d9c83929feb59d0bec6290b82dbcaa834a822d2024d2a1f529f28e1e6f11cbdfe9311ec651763b19687ca2b543df51aaa933a01c4b221da4cdfeeb6243bfb2d0bd560c0f7d20cea0883aa0897e71269985c176f3dd3cc6cd6513ecaff6ebaf6eaf54978a09d056fceaf982463f39941c9a0b83024cf2a00ece87318cff4f58d1e3f72621dbe10e2368367076efb4e279d25ff54172914fdbef6024ceafbb556d8127b6ad8c952559464bdef0cb6843095101c283a4f58dbaff772e329db7b36cc7d809b59da396adb024c866559c06045a52a4b2245b5594d233b292d1266198940af38ca0b04654da90c60523e950732bdeff02a8ad7ec1280cbc328cd0e01c68ed3692afbfd1a820a6932b537be9a466551d4b03cef43b34fa890d65ea6cc4e12c25492d37b4949f48789139b5ef66ac609f747f05a0a7dfe83bd)))
(pk 9 29 0x611d5ee9f7faac1ceaf59a5a32c947385d3ecdc318655ee9ce325dc9e673bdef1207a92a697a6961c3c460e7c305076ffaad7aa4a0ef94a06c0c13468739d057b8e5ba3d08c9a328707567414188e149e937d9ca4db33dc7bf6e4c231d5f6d23e982674397b51dc12a5ba3df8caae5139849e521dab93bda555e9236feafac635992848b8f705cef29abbb443eaf82f1b222fb6e84ece7b84e64ac27b2938c6b4770499c113dcc829ce9247491ac63904f5f8230aa84f1bb302408e27b6fb1f712f72b948cce1c91364a923da2d04b44e69c2013f712c295e3ab255263825c94fbb36117832241d67179f3ddbc7db4a090f1dc050768ae54a1e4f8b896674719c475a7b1f71dca55c9ff702e482e529e07574daf5207d15edfcb4ae432588621a38f6916fe5a738e56a2962da53c5ca99f5753bdee0460a8b57b6ea5c181654dd31c495522d143dee68f4368b139d45a955d5622950e522b1a3b9defb2bb7f39d069f41259fe45d55572f70b94a8ef244358dbf9de87c70a5431fe0ddb0360b6921d047b27ae97bb))))))))
(br 107
(br 123
(br 161
(pk 7 29 0x30d875ce4153713aad9e47717a196ec32fc4a00c9fd0d442c43b4aac28f36d397e4c41f32307845fc35f2b3ccf9daa155b2ef4aaeb1086a6e0ace28f5597e0704d26e51b613aad125316fddbfa5b3e9baa8ce720797e2925178f4c072f6723a8cc1349ad555a28b052fcfb57919a2e704fcd7ce1da07dbcc317ae82ac34730dd85e2e7d399bd81a2cba099da4edf87)
(br 112
(pk 7 27 0xc537a340e32ed835267cb231a97e0a3d0486454cf1ce0c6a49cfbb03cb7fa010ddbc9f0adb9f28b19aab3c6b46b537c899796fbf47b0d941bb2a799e41eff4423fba284b76c3a130c7c8dc8eb5ebbd3d44bbd1ea84eeac068377ca3550bb650547b7e5fb359f6e4537d26aa0791cdeab61ff9d71dc3ba5550a91c899be2f7ff0e17)
(br 182
(br 146
(pk 8 26 0x26d4ac948d853366ff4bf4edbd1a1fa699754cb3237998ea9f0fc4f6e477bd3e8d37c123519a5536b93700212b0d9151a3d1a90c97f51dc13bb930672eac6fff47e1a49a36f79da55560d1a87e8b864db107ede33499be8b66ae52a4a9e835a28ef1e1da97d7a8514802fcfd071935517b7e4a4d18868f4c0f194eaf54f8dc4fb292aa4b669aa8fdd81a3f81e6fbeb2d2c12b4bcd8ade9300a8deab59346eab1f92d96667d0b0620cbc8345cf3ecaa29fa6397c39862f70f7a554f)
(pk 8 31 0x2543947e1db3c1a55c39baf4cbf46a8d3e1f26e1397b0beb7767db81fedc4f56064fe3f13c998a2c37b87499bcd93d7ad1551560d120f58d42ddc6a8f70efca4c6ffa0a8d1bcc934bf06bec96152791c957646ec44c70e5abf829cb6f558297e430fe2a8d4f8b9520bd55ecaf955fd96072dc3526fb051a9bd5706ec49872aa11e59d790cbf069ce3d3055285574c15fd14ade7a9fcce4341906ed6228b468339754750bd49f4ca520934cce8d418d40f52d7f5589c2afa9d784ae1c2a3aa7df60993c869306a963665a9330cc6ecb70efce8d4f8cbf684178a82b0694a851a9f1ba951c3d694e74d8cd3e6e09dd91d6aab8661def320c7a4767872c942aaa0161a3b84e2f45))
(pk 9 34 0x5b9b9bda25b629c41a334681f459cec952a3db7fd6cf2199d6a174187f6884e07f2ceb04d4ac95da3b997546d8e412fc92c09c7ff466760d2a8de0cebcf65827521c8ee3b81f258cb13dc87e123b62423797a21fa1739dd67e4e7c32d872675525e10e77343c120d19317e526fa8f134545bb7e1cb52b0d1abd186e65e32476460ad6b7bce28f6e9d66564a32719346854dc9365cf8ed9940f976a7ad08bf65efccb43194df0601e65a6edd85db5e81d2666fadfa958754e6b7314f02f06a85e2fb47736c39527eaa4303eed92d16b91e99785d86632e12fc65f94598bea942aa1618fe762702476cb8f388cb9b3cfb2a0d0ed2bee0d7da51c7085ef564a7a25838dc3d65106ec666a3d73cec640f8625b1211ebf4ebcb47733a348ef062f09c47e19998997cc9e3bd11da3d5d1b87))))
(br 159
(br 146
(br 145
(pk 7 25 0x55e1935581e5dc966996d36fa1731690726a5ce2f533a54de1cfacc41d2aab67978f7ebbd3ad6b3af7ab096df46fca85c757b8ed8a4b3d943b8918def1ead5856b37c92f949b74e29718c7755af475229e7138c5f52e8d60607678c926edea01292dad64d5ea57fc616f7b56b4f99dd68ee6295cd)
(br 105
(pk 6 15 0x87c5e913b87039e7678a408d7fa466c94207725c9934cb602466576fe2e8e4f17a19f7173cec4c172f697faacbf0785f2aeb)
(br 140
(pk 7 23 0x3c5ebc7a6116b6bfac646bf41267178c3d6c4fa8b1789c1392ec62b1c5368e360f7a8f4a3320570f2592f19f98d49a7d728f1b5bd3eefe19aa7d16e4f0c678b3452e9304b0c7ab545b0cd87f13fb85243ff2373dee3317afce63d3dffe8ad1b4ed4f8cad6728bf870de5e73e1d9e8add97a5ea78258676293be1c5c671df347)
(br 120
(pk 7 21 0x42bffdf62fc326ec0f1d59a3324f0d9ccde9a5ac2eebc1935268ebea1bcd42edf65192b7b13948abd194c267158c0c9a93d28ac869b3957b898c2a4c3726728bdeafb5ea76ad7f4aa974775e8c32672a36dd47d86c35653122a3b9137b6d45243ff34bec56fb17afc37a2d88febd19aa85d3cfad1178aeed163324f99ed3d618ae65ef4d9151dd7a5c996ac93627abaff7)
(pk 9 37 0xa59419cf2798935bf4bb0d1f1da91da3e172f64af684ba7ae6e981f6fe6db7e761766935368f98c57ee5cc9a92887c1dce53af4581b6fc9a32aa766252f1f76ea3fef24d9e0e1795ccb1dcf74566605c656343c8e49a8df6653bb9f7669885ea42f8ee9b9f15c93f73d189de933cb96521bad9a6245b51dff81268b493d2644b08f53b586ff333959798a4b745633556181fee4f3d4ca5def353891b3be1c0bfb914aedfa5584c36a4d5ac4ff79eec39739e9da3b6224cd591b7eebcd14705f35a5fe97ab007cf47726c2f56aa5b618bfdc07c6c6ab1115726a4af5e119ca8dad6e1cca7145fcbb8cc93cd3af23b4bfd7e27a2b18ff95dbc67c56ab08612cab7f4118cd325807e8af8bd15cadb8a63e073ac2df629c2257c562e75f3187accd9a2fffc34dab7f0e4716e175591453a7090cd31dd3ecd311917b87b9bd1473e49a5cc40ec2a466ff16e668e4579a7105f870bef4318acbd4561746da6e4cee1c0f477239957e456dfdb)))))
(br 126
(pk 9 31 0x1cc4fbd1a81c7611a8df54a4df737e662eb9d5176485d932f4142aa3b77a8cb7ce219b864f553bb7cf1daa8c98b3df4d5ca167927f5ea761566829ced263d65b8ea35269cb26b5b4828eaecc4d5cc4e3e1a98c35713ac1c3dad96e9e1346ad326ddef406d1f9261c69ef540eaefdd7a642f9e4d3414e24f03d726624d6b7581b4922b351b7a760b9f560b8caedbf39df4140eeb37ec77449de8ca492c4f7bbb2bfbc49cf558cfb722bb67161aa81b47cb6bdf72684eafa6c1466dfbde5e194d2ec0f351916e9a62fab5a55ba118bcbfbd2dcefde5be78ba2edec92dff87fd09b62797000caf1776164df4b9f20a1742576311752aad2e5e7b52f4252fbc2f2ae87442d8bc0f3e466f152a35866f8d595a22a495f817b705311ef6e5f9e045fdbf0ef6e5bd1b43fee92767bd5b23557a993ad9fbaff9f0bf872841adb85552fdba5702827374e981d0af5521e660925934026ff1bff4ed219caf72fc0a77d7cc76e7dd65e7ba5dfeb6286ddce4996fff2a1916ffc865f8bc0ec44b853b6d86feb31e1c73322e347dcc40276f6b08bd8c617cf286f5e7)
(br 182
(pk 7 25 0x83344d415a4f9a6c5762fa05c33ce9717bde30df0e138aaa985bc4fc184ba4938790c65623cdbf96c2ca6c8e7d9749aaa1296d0f30a3b15e723fef39b166bb027d119a15e5dd92b0d269b37a5def5edca4a54bf6fd9eab)
(pk 9 36 0x50bdc7a3551a44aebacd23bb650a0e7c2bc49b6b71382744c8375e49b7cd23fa9278ce1e89ccc83170c927137a49c7770fcd2a58dee4f09ca42e5e5ea0df6cd279cab52bbdf0b291524071ced473bb4994e12867ce7f4e6c4bf1795cbaf38d2273b310393d063196c8e9566974c3bd1d53ef7915245f56dfb3c5262430c93f9fee469a9145bd0ab8e7c2039945d46ccc18abd25ee7a780ddfdfd6846b6ecabd22da8fb23dda5b4f8e67daebdd3f061658695b724cd50f3122bb30d9eab1a60d2644d3ec2472db75dc906531c1c7c1eb9dcc037eaba7c99f3e326975e5b310e46318b7cb5de9f53cbdb52f3ce2f48d8f5851f5af379c8a69574596bf43db58f3ae8ee7d24bf38aacca2fe1c66b2863ed22a4b0b77bd47c8e76a3df8931dfd946776fa43936c8a92319e713f58ec8e728e517f59be19a131669757247d2b56dfbdd9f2e284f9542bd1d40f3e4df5d36d26e1d9403e432861e5fac68b0af379ca38f88b79ca51c79e6c79c5c11d7bc3f3c23bf7914839267399955c5d2dddfba3b8ec6607a49beb7139ee13b107f5dcf076bbcdd662cfcd387b92f65463bf09))))
(br 163
(br 126
(pk 9 24 0xf719c4b325172e97b985feeaaec4b4f05f44a549079ccd121fbcb9ee328465e3fe1c2f08d391953feec4cfca7a5ce3db0fdef361d97ff91ef704754e261978293c4e30cbd553613bfdcd91b87320b76192cbdd8359526728860f4d8cecf97027973b1f9946b74dceb36dbf9cad133c2b09749e433bd8724b1f87e271cbfe30dca8fdd31fa09c5e5f1b637fb64b995fe07cc47e573dd9c4e928f55294bd7247e885cd431fac34b9d8c89a7b25cdc664f0bb3dd69f62d09cb2ef749aa9343903e7bfb42737b0c96037da6e4bb6cd1a11bac3b975a3e6d9866ef71e96c97d137787760020f3f8f2870986cfc9fb117cfa5beea79462b9f9d662b9646dd2f10f2fb7269ff4a619336c712faab0c9ff7509261a6a0d589c3be5f7117f376467bb39bd46549292e132dc73ce5cd3d4951a7d9355026ec969207c17aef8665e7)
(br 158
(pk 9 27 0x19ce6ec8a62c20bd2ee479f0c8993669cd1c27bfd9c8ecd2ecb88365c94f7197db7412656f003fe6f24d95ed17b62a3479cbd62220c0f8bf9e937c79f2c8a271845d9f79d9a7147a726f8f3a7bfc8ad3c383f32f31996c6a7b9beba471dbff8711d3c8a864dbecba5f254099f927d19df45ef3b992eba8b1ccbc2ffa0d61b83127f694164641e1fa4ccd9e0cbce77ee6529648ed270c7167834ec35c32f8333f36cb6d24f4da2c5f7347eb28f87734f37d74c3530cf3cbae8cbe68e179f8bb9e738447adb63ce2f14beeba7393dba6625fad9c0f9d67336ccff64cc3a124c66ca1e7fb84cb39cbae1f34178392ea3b74653e3cfc3ae99b6a149cb946cac3607ee4320d076979be4f36dba8f32b344e04fcc8dee9be6522975c3a8d9e9fff2723509f48dd65c1435ff6792f72d25d66be525a36dd3c4360c0114673ff65834bb236693c65e2dd0fc4e673ff0d8401eb70ecb1c3fb4fb7cb72178e38a8b70e8e4986bfc9a4f6122c4e4fee92a476ee19819979c9f1799eba6ec1a29968327e976419725ec2952ea3617bef63370e82078d4de4f46c90fa1ac317a5466eb3566b2d9e76d25d1e747496e9ce5fb7)
(br 161
(pk 5 13 0x31555efff2e85d25228b2f3b06a3b8f54ac3)
(br 176
(pk 6 20 0x5b805f5959a0ac28b37fdd46cd4582d8654479217fb41a3d5289a76bac331eb11c5d1dd06ff)
(pk 9 39 0x418ff41a3f253ed4696fc91dd9cdf5a46aff931d8b85e93927b5eed19f1993cdeca04f848ee6f682ccee28930eb596d426da4415f6f7abffd1f98b256947d3e1e7d1646a36903e8d93cc53e717ba44bc3341a2a3c45094688ef713e36ca1bf455cc95ef46cf7b7bdee43c7ee195136834f804126709c1e97cd491ee8e65765a8e66dad5bc327f79d123c68cae09b72be273efb51a68828d4fce632a5e37e4a254bdd8dfa44482edd063d9d846fb6523e4165471dc9eb1842e62ca7d1bde7eb09ff4c7f2837bc9a7618adfee6531269d9a7de37a228d13b3591c99f613a4b2513c4d337d65448ca5e735cab927919ee65471958634179c9ce552f2ceb15d74cb66c996edf7d1d9745c0791d2e577d66e106fd57bd5f7dbc4022fcb6298a7ffc61fa0cfd4f97457097d8fc1921b75f6b5fd1af5d31eb5cc7c1a75825b67d75eee2bbe988fdf65d619b13ef782c7dce3b0f72efb5fcb59b76e4fb48fd6e44d86cdf2b987c5166d91f78e591faf8ecea6f6e93fef1db94c2fb78da988ba0f8c6349f0a0de625bde3d629cdbc1a62474fff875a7d6ba24bfb8a52b9fc024b76c0fa4bb8f98ae49e0b737f9f601b72f79f87)))))
(br 171
(br 103
(br 158
(pk 8 24 0x115e29ca35eef65e61b97bce749b751e0acbd290d1e89ffe47ffb95bb8f596eb617d83b85f91a2dbad210deb989cc328a2b314f5b632ef588512f5e98642351ea3fdcdd17850e5646892d7c7af718e1ae4151e13d5809cbc97417b9e727b0c85ba32351da3bdde9b6f535eb7eb67a5c1a357bdbf610c9e9b61e89dba28c7915ae85b89dcbfe8a323292f7be5c6ac321068c82746df7f4d9ef708dba7a84e8ad877a931beba3959e5ffc89ee71f7ccf7eedc86591bda6d98b741a8f5c82f0f4a11b1390dd642e1cbab967a8c72ee8f413fb5ee355eafc272e5736fd4a312f27ffb3d2aeb04fa4b7f733c8afd5bb7a2f6ddcd74a3ab2af232f41f89c13a9456629575fae1944f5cb65)
(br 165
(pk 8 26 0x177ac8aedce283654be7bda3519550d77ef79076a9b1d6b705c3c391b1f2a24b46f51c4d52eb5eb23fc389f54a36251c78f381c4e2b9493c7947b41b2531651952773963acd17d9941ae5eb96572fd54b5a55e9844e65052ea2be67d3658f415b3f09b667cabde5ade99e0e1945fde72f58a3c8f3873d8ac8f5a851e72f236d145baf0459549a784adfc7e8b7dad5cc0392996e1d7a0ac8652b2d3d15b3d44f56fd6a1c85cc4a5db65b28b7eb557bc0f5f8afa937fb72de2b1af90303c8b5be8bb6170060c655e7e2dfafd5ef5724c658ac37b1783bce17fd31e78324ef43d4797fef139096a07a3e0a3dbf382b3167b7e975c974e25fe188f789a3eaa32e9276ab90575f03a24a138bdc3994bf55ab)
(pk 9 31 0xf12de2b3de16a21ebc210c158c2eab96df986dccbff076c563f11808f3f09e80fdb34b28f7aab0ce28f55b7f32a8ca22fb4e14e4dbbd0529ed2574e70aad15c883cef5071e9951e524316272ab8ac52298d949862d57de38c0af0fe89a6ccffefb4787f653fd15223de9f159067242eb194a55cf797c2057fbca485158a62dd66feadf9caec51f9a89c01296785ce2ab6e80f2203e5b151f05802ae9c915ca978eb9330fbd9e69c188f14aba45ed519b6cb558c6274aa1915915a549e2e3da8cf7a5e3ca3cb6919ffca5d675a2b1b62767b0c53ba8be43ab13fb64af6162669eb830a557d6aec47fe1045fbffd56f396b92a24d30c9fa443ffd89c13b38276526fac11bbda8c79d44db072ae8acf797cb7456866941aad864329519b6322f32a2bbde60a56a7cb3fdf8433cd1679ee48ad748ac79edc5f4795cca7faa94515b74bf06aad2261da4c4e26576cae2fa3f08e7e27f9c4652fa2857aa9972d3975f0e3d54a7a81c15b154a959738bede722bf78e25f6e8f39c63dc391f6a62e108589c3aaee44ac56625dff22b6289c8af7e25c860cdfb285)))
(br 183
(pk 9 28 0x1ca9217192fc66c8cdf3cef738b3c79d2e09ffd46cf64632b52b9c5ba10c78578f6528dfe133acef7f22b5dc501379f98b7c53cef73d86690ff8de6c2147fbd7a127481f1a6dee439229ba3cf5572dd44a529516f790bce07f73ea21ff23dff6a14bd6fff5cf147d665621957bea4d7bdba62f70b86e428f3cf158c995cc8981cf3b4a5de3ea198d82bdec5312bad42eff5d3897e2944913a8cfcae8b28eea1643fcf02736738426595248b8658aee445fcf3d8ceb7345644b2ae8a5884210a27ee17594a46e35ef3c7bb2f19446c2cbb00a2d8413293138b3b3dee08e957b2619527d4f39e37af6b759182671ab0bcbe137159bea3138c6f452164983e47e54eb925714c58653fcd04e665aaeb09ce3b1701e93f717c09c855637094b6655a82caea561459ce952effefc456ca2f4784e1ca275e90843eedfd5)
(br 95
(pk 8 30 0x6709af38ffcc6651a29cffd245bb39dedf6332b84a1384f2f62fce09d202507b4979ecfe91bed1657c95843110f5ca85f04398ff9193d242065e6dc3c3ce9e2e5b8cf8b267f95da63ce92aaf614da0bfd2b391d939cb4b81e0af79471e625736dfe377389351a4bff14c4aee6373f0fdccc42ebd49cd28cd3d638a8d6a971abdc7a4abcd2277be4cce69b77d313d34d3348b9d6ae3ae49149eff2bb9d877e1ceed9a335ae460149eb4790f9336cce625737f4a37d96ca41d21895c7e337bf5b481f1b7bc4d0fde79734b370be99a6170f38cfaf9b3dff0639f873de65ab92af4e50f22a94436073ced292f547b3dfe9302f768391a4d2292d2c26ee1dbfb9)
(br 96
(pk 8 31 0xe54e5e776d6c73c19d785c1713cb95c33e666b280fb9255e9209a1ed2f9401e5b553f3360e5c2e1395dcc95782687b4ae74479c975b328ddfe5709cabcd7209a1ebb9eec4aafa64d09de55ef950ba95e6919d8bed0fa4cf561b49b9be99e746d0692255f9a8f39546aab97fd292eeb7da4dea2f9e75c90d0baa1ed2098f52f1e7a52b825851585c751ec1597e2f83c2f7105f3c21aa396adbaff4932a88eb20c84e7456aaf42eacb136acb944ae6bd0f04c0fa4b4b9b4c9b55a781b9f87f06b90b988f389e5c7397d4a01e074af5a8a4c9e5b8cc5665ab9846fcc17707bce8ad1b3b34cc479e723717cb6cd499449e4252b289f2723)
(br 191
(pk 9 29 0x1885eb955b2cbacd0bcf4ab15957acc7256fc1bdc975264d34c174f6175b40c337bbf25734d85a06a24562e9a3d6b9557a97b0bce620bbaf7eaaf98889e0ba9f95cb983752aada2fc81f253108bfe4a82b9279342fb143c8cc96abc0baaabdd7ce271773518bacf7d2b340ba9ff55f4c9afb2db0ae4bb06278bcc26583f5b759ab905d441475678e7418285de32a65c7974eb2f9571589ffe7fd291587e174a82b0bce2fbfcb6cd4162617a7905444fcf0bd8908f3879d4b5597ee3df0e789decc42f13829b6f6aad9e0adba6e10bfcb608e0cf137df8232e8be51456bf0796ea2373edaf6af5520e6f5bb6df9d716431e914cb831a6a3138be04f9bfe09ff262b6c83625be10db669bfd6f71b915ebd9eff7d87f472a03a3dce09c7a6295178b82f0bf2edee40566eba04e6e1b978342f8f55aa8f6ff626cf0bd72f3c563ce5ce5f0f39)
(pk 9 30 0x4919735a25d09def1ce1770e451b84e9e1e722bad3cba8adfe498b67d513cb612e104ec492f74565d459e76167e87c17a78dc677f05d16eb3165886d04e66e86389d67b9ca9e5ea232b2dfe37df8f3c19a282fffa65f99e3ac2af0ba2d24a23da0a7ad50af2ee575c8818cb99784a37e3dc53cabca063519737d364657095f675bde7295d042ee613be997ec8c85bf2f1940ef795c128fb58d86586c07fba699e3ad725ea33933c5dbd09dbf22b175a9e74db9e888f4f05dea4257aa6fc272b885d9a275a6c18865bae804bf51b44e71460ae59a6213b7eaae65741ff97a833109da61084fb5aa0d38bfc79e3c7b7d8dc9a699df0e554942bc140383f141acf3b1ba7262ff34c272f8425d115ae88ac8cdcc8f99ce175c9786fbf687c22bb72f0df996e2e6d9882fbf22b13a7837df97c0a3d4dc0fa3dbacf5abfcf527908bb15b985def1ea6ef7be4bc2fb917cdb66a89ef289e717bd7bfea9fe1dad45f688cc8607c17dae42e0a896e95c02638bc38f53738a3cf3becdb555a9d88470e21766da8a2c9562093d4ecc7984e575cfb946ff3cf0792d284238efd46571c62b17a72efd4692ca41cf20ffd85c388ac6f92bce494d0f63cffe65193))))))
(br 140
(pk 8 26 0x139410feaa24e720aea3c5dd269ab6196fac211871776cdb691f8f610dff3e72876bdd42f1e64fc4aac054344a958a1778a72827284a4b6939aabf212b4e4a92ba5c85d1425f33d0288a6de28f68f09493049e52d25beb23eafc3924a217c38a6f6afae56b47deaa36eea561b4f8c81769190561071fa272c073d2de40c5f5ab3d8605ff2ba3cb7659080f56ce6294ae1cb585375eb1a9b9dedba28c7cb90507259a55cff73b3c5f144e75c95d1f1e5cb00e86671774be63adaf8f2f)
(pk 9 30 0xb6ee1cb73874939a7a9109a44ae1d5c42eda1e9cb0c6ed2673f085ce8c4b2befe5e5bb87091247fff0433c9df946baaa07f465d13c7ea25b3d74b7e1795d865b69056c56fc2c97336face1dfe4f9b2494704db24a18f6577bf3ce1c9e1a492e527fd7e36c8fe1ce217b8727852fc21077cacf048b93f566fe849f0dfaca3e6570fd2484215b2785dc396e9b1958b3e3d93ce1e5d425d67c84a53d3393dd63551ad63670edb38b3c652befc08714bccae1c9f5d759d6211f99d0d1675b6dccdce742a25b946ac5d1775127d5f711eab2bbf2eb25a0fbae451e1dfee7841364a0a6d9aff76dc39f96ceb372ee492eec0ee5847fa9e613fcd2fe857b3d3922b0a7947ee37f6e2173492b8aee1d48e1f9a19bff78f6936492db95cca73ed9795f4db9b082caefb67b45bf93dee27ad9a47e37e86cbb84bd61e9d5a898486e6529c92d0f696fcceab1445eb72117cb3ac2e5f))))))
(br 161
(br 123
(pk 9 37 0x1551f8703d2207df900a4cec6aed9bc9e0b0a9151f04b1cbac325a3b8f5d665b9d2a084eacc2a1c3b9f2d3b5e2ff34de9d856a9e31dc430236e15958f7983ad12fd1675ea138b0dfe76fc804b6cf62aac1d9c95b16fceb3de23e59ce8b3b70e556187b15ff08fcc46013ac0f689db4df92d8ff3a959596b5d346f6dcc59e5e1cecbb78f3ad8ee1dfebe732dc3bad1f479151dc7a06b0cd31ab156abd2fe6ce98f85569108e354aded5a9d628f42ce1d748eec4cbfc838b44c485d6cbc4d9e952f0aaafd1becb00dae8968de6178a91cdf6fce7b70bd0c65f6d8b871e9d9b8fa6e613f3f6b59a6b326cfcdb826b59f6d30d519367402091bf49d9086fd61d4f1f7f4ed2cc2ff8b30c1f668438e1f92f6fdf586c6accb0090c96bd19d3e55546606b8642109d7d1861d33a42333b6ced13b00e2601fc337053ee593b555f546f69c946d8d516d22a1a642cb1b85e96d2c7989c4716ce1d3c743b26fb67e5b1ccb039795655bf7d1e84ec317)
(br 111
(br 163
(pk 7 28 0x5f666e59f59be05fb4755aa84e50ddf23f816dd74cae5e05f78251e05c277e1ecd16d8ad43997bec126747cef37c2a8cc59bff9678e29972b52aa991bdaed9e77d9ee635528ea57c33acf41a1f66fccba6fb1ce504a3c2f2e8298b0d9e0d3b37fac2fdd19696620ad425d06f898714ae95aabce17c770c4bcf3b14daf6bc5d6742f17)
(br 191
(pk 7 20 0x76573a3cf84aab63b350cd7e4afac3b422db685e79ec613dd8516b3b3a6d052dd58ec1d765eab6261606f11e8d734626e553b411bf30bccde1ffc30bbb71ab1c25199de21311bb57f7c8d477313394f3d5cb2722fc3)
(pk 9 31 0x530f0e387219592bab278511786b8751aacdcc304e1c5de76fc574b2de6c5704443672a3c6ac0d86ab6fd36515d2362f056ee9598a57aad3689e6efbfce1c2dafc95b23e1d392bffe4c369e572f0de3d04a1b3873abfc95d2b0d42cf3876292cae820ad9f548fab9262617f89b6a6d4a17189d5e1c82d035b9b44362a957fd1efa675e72f0e46ef5a0670e1a70eff693d67e265ac6abbe13df74d348c39885b74955a433e9330f7f606c13fd3d3695b3f086dd21599fdf52d2515cbd70ecb77c4109527edacefcad9e9bc3abcc3f931338777da466fc944ef734d81b2bc203bf2e1d9e9b698d399785e1e0f5795348d495fe10b872f0d5de170a3fd966aeb0d6929f5a709f63665cadc3df39348caa3d1790bad9687a1936cb3951ab51a8ea0dc4eaa3bae98f4425b85989b3a2dd6572dd7487de906f9cef0b8614d9985caef95f3eaf63b3f34184720d2ee575f39de171adf6436975948cd7eb2dc3b0d89a6ac732f70e5177cd272a78958d7be7d32128ff9c39d43ab878f084e5ab248bb3dd9d)))
(br 171
(br 105
(pk 9 25 0x77d6e57aaf75c1215aaccaafbd36d161bc9a76a7275ad867e29ba363cadf8bd545b9dbdf2cde29cb9902bfaff38f18d82aad5512561ad47405f11df7e26529471b891814c4ef5c3a1e2dc5ad44f21313fce69bbeda77c157e1b84eef9dfbd5a86f0f2fff21df70f8e5708bb66748a2c274aa94ef85fd88c657121b9897ebd458586ee61bf5b8706f23df2f58ae90f18c5b88aa6aa4a789231584e37bd13f744f5e9098a95aa82f7c65de96d79438de84e3e77e57e3162be531ce8206da7957a78e55e50d786cb56997abf116057916fbd9e217f1a7a59579e2aa2e62c1023f143dea5fe183716f23bd5ad987ce5b1a6aa937ab770dacc36acdbe17f6fe831b0dff10595cfce38ead46383c99eaf38b754aa36be508b1c97f7aa790f5e9d76abf22b69170e29f16311bd9a86c13bbee6eb457abecf43cb7376e8437a3963c8df0e3105fd6e08fe738795aad2e1)
(br 175
(pk 6 14 0x76fc51efb179842721f78435646db43cfef36f0e3b789afc959597aba45f589e8f7fb2c277e74acc7be3148470e913ff7cc51644dcdd6f14785)
(pk 9 27 0x3ac2a3617adcdc0a2c96fdb6fc75a94def45b828397ed16d0e9fbc59a94e20f8a3def39b6a82caf615e0b26d5297eaac3df2dc5e6b0be56ff32c5e7152885fe5bb1336a4ddf7bd6a1652221df98ac8f43e1bb13498f9e15e25e0e89ef1bfd989d5138f38bc14257f86e8ac4e95c5879fd574bd625bb873385e148de91e7f796e2f5d7f9a6951121403637677a7a8356a712fd2ea625eabd655efc2365e2786b3cbf6fd4a971e9bbfdc382f8ad771ceb570ba76e626e19ce769b79b737f884d32bbde95cb39b87eda561fe9eab37732b86e14c4c58ac8baa758dd2a91df817b6271e71e7377fa54ae95b2c2cbd09e1e86046b317b87de6d1ea7aabcbaab10d15aac2b872d8b86e69c8d0f5eb2d567e77e5f905dfc4cdd6a270dd6dc383713c561b9d4c23779ccbcf638728dc4ec4fec3743348db5b229a661c116fd43559e1047545b3fb7e13f59363b66e278b04e9b5584db944e5dd55e8b2fd1edd6462155db9d6865b70ec3614c279e56227b65b7db106f6eefbc5c3bfd15b1574cb1ed16fb30adb873ce5dc5b0a2f39)))
(pk 8 28 0x141383a15cd3d9ec30b804dd79e2b3be5e0be89df27e5a3b85e17e58347a8f477f79041af78bfda3fc7546a4d4a6d63a3ea3556eb3d1ec3068f6be6597da8b50aba456c41ef7db665cacefad48db8aaadc74bacf4771eb0d4a0d0be0b1fac17f7c17e5bbe17ec3501b85ed5092da2625d8f7bc2eb57db98ec582709e2faebec74aa35ba8297a941a1d63dcc32c2d9b6ce2598bd2c8f65c3ccb0b034af85c21a85e278ac09cd413b15364b0a7a75834276227b2f74b75d0d5ef46d2671923997b75168fe18e6c227140d2c7a9b0e58bfecf37))))
(br 113
(br 123
(br 120
(pk 5 15 0x10b1dbf7fa852a373b64a52891fd6ec23355)
(br 160
(pk 7 26 0x9f8f9d37f3697e49b11d6e524ed3a710ffe3cdbb8e508ce33ec5cb0e1c87fd3f6a8f12c7595161fc432a4dcac0303c7950f059f66308da2a35ad8a95cb5aa3fac8a009945c958bd8b3dbf08f962167bfc75cf09d7425d1bc6fb737)
(pk 9 39 0x65d23bff2281e1954bb0e59a3a6915889b6319a5943bd2166980607874f7f43c47331d85ffe6f0a9b66fcd842658f8b591b676570ff9c03ede56abe619c87143f9ff2ba1113d6e712b338cf9ca9d1d8ec77c3e934cbba841a25dafd955e7754195481e699d19917b629cf14e10c2d2ef999c5c4775804d312b0747700a3f3610cabf20192b01195bfc6b3282cfe95528781eed84d8fe6721a5db814ccb7010eefe6fed310c6611b442a768e1fc0d67d2b3f9d5287f30cc527496fc806ba68781ec3ea37fe106665b70ba725b13b4fe42448bd9e8ee4b3282ddb47c42632c4463681a3b9ef6a1ff3994cab17491423f5a4cde0d43dbab55505872eda3bbec631ccffc3bfc66296573e58ca95efc3b38728c64ca0b108460d18cbc97a5fe87f30e5bf9d7bed858a4537def6fc030a9b84d9fdbf529beb5678bb2519bfc5e3710a563cc437f763275360181e3da566f9ca957bda2357e53918d9edfa3c6eba28fb6399b8cd428f55b3c42471ed1dd85bf39b39ce960189676e360f257962360feb0e974cf2a61625ba285c62b64f9d6ed166f82cdea103d1e95195ce176167b2c6edfa9f7)))
(br 151
(br 120
(pk 7 26 0xe8d3f646e564cd7a3edd34c772ab7fe82926edbfef8bca2a30e4fb872d8e8b0bda61b637e1199a796d20f0ff421d228bceff5a5d8ea3719dfdf81eafea16237f1ee337deebd50c56186dcc53917e592ccec736ced49168d8fa3d37c37481aab879c49a32078a2a52e0992ced426e6117)
(br 100
(pk 6 18 0x4d8515b5ec9a6ca4d1bd23e29d8cce1c75ee3552bc6ab8f08bc47e677c6b478bccec722e9349e8b7e1e84efe79df5d1dbbfbf)
(br 90
(br 160
(pk 7 22 0x77d9a6da8f2c5b8ad9e8ee9f17bad2b695afac965128fc403f89d34da9877e714fb8c5e44b2c960b5abfc5e8ef56f70362b23bf0ff4ff6999ff64fb875d1f5c5fe4b518df9e62979e2075adfed138fa85f5651e58969a9f373c465fd4de93877171a941bbae6c16afe33d13ff08bc55e98ac9f5d32d2f98fb56cb22bc271f32ea5637a1)
(pk 9 35 0x1c3bfcdf75a8c6918def646ef945f6c2951a9c3bc7fdd81efa2f06a3d6a74955b6fc629bb78cc378cad4ed84e8df3ce1c6bee3b2859c96b1134d1e9503e52f7055ebe703cb68ee14bb39d52ab7c7f4e4ebcb6f7c94ef9983be7fe69bec634f8bc457303cd361f4ed7b81ea82a728fe1c00fdeb1df1ff98c65237facd3478cf2afb23ce22f06b7f489be013acc632a1fa29471fff6f9ce6536a44ce497a4eb17a366e2281ca4676c3eb1119bbecfc27d00f551d0407765269674ace1c77a4c897919a6d4aa1a3bf1ddd6aa6a3d4f6075a9c4fb2b058cd55bce8ce691848fe27f33b7ff46e22ff82c03cd8ddbe1ba3f0d92c077f97948d62275fb9da3b8ce8c2925c4c45d476a0579ca9ca5d26088720b5f3bf219a39369c81f5b1d137d7bf86b040f0ffee1b957e9c56a2f47f0e47c771ed9a958ebd217fdcab7e1ba59c3837476ee9cb45bf06b151eed48d2509c3f8cd85914e88cc97cd9aa32dff954961a9e2b67ab7fd3b37efa0a971d0569130e3325ad61a7d84461ef9c78a97d9526f9e151cb08fc4c68a4cde328da5d566ab68b73f76977dbaff551792cee2b1ffdf199a6013781efa7bd0b7e375d))
(pk 8 38 0x2f5fe768f37c3958c8a5b1b8d627c729d5ea579aacd300826f7378d51e372296c7dd38e4504ce5629354a2db89db3d2b4133b7a5d3ea1052f63dba3f926745b1bd7516f8c0d472f4b7ee1916f48b7f787eb520ee57d73908e6fcb16dcef45efd7333aa9a826373b33c1ac3544cb6ffdcec8e6fe7200f5996ce379d39dcce1f8d48f745af56dccc41f00151cb0e70f8e3bdb1108f7a665dc22afdcf421f7b96f74e4b65eabfa5fad9f1dc6267023eb0e55d41aab4baa97ac53933d191d2b638eb87258cca229ff5a8ed96ab37c64752e6f551981fe670fee5d2f19c95ed8dd7adb1f48f965ef333b4a6cbac73b1b98df61e276f41445ff1ac131ea3cba671bf7c9f50bfcd31ada5c392c74de97488dcedce2b))))
(br 111
(br 159
(pk 8 28 0x219d24927982d6eca31915f976d04ebc24b0b29b4acebb3ddbe32fd02677a279c3a2df99cd49cc770995d96ff65dc15fa95b37870ea84ca2e3b646dd08c8af6be9c58eab4fb4ad7de458965229d2ca071cd94a21cf59fe9cb8745e381e333ae6ce1d777d0baacbc8d8d4a2c77fcb9579e399135d35297abfa6cebc8ae1c17811619262696ed7ceba60b7d0b85465d2752fdf0bca165bd114f75ef7f7e458b7ee7bbd4d53b4c4e92bdedfaf453feaa0ace2cf0871b7fa2df9293a5be68553f97b773af77ce2171a82b97558778721)
(br 163
(pk 8 29 0x88dcbca350dfddabcca0b448d5f97f43a665b83c08c9011926d36c6e9b76da070f072827a19e5d0f3290f3f88c767a610ddd2532eabc837ce8efcc67058dd6e1b9981e5bfd4df5815a85390b2f78ebfce73efb57d8a9bd226fae3c41927bdbe39a49cb352cd3bf9877334c3c7ce31a6cf7fa1a998fb6e164b88fbe3b33fbe2e3cecb737bdf4c1aa4a3ce233882997fe3b8f2afe767a84cbaf8d467eb3e9b87fbbabdf3fcee11db3df99133719b3df95ab34373df877e46784ed4225fad6f1eaa9b3281cb9b16dd42ba67d1e9b496ea1b449da0bce2199942e7cb05ef3c58cf2b638b3fad287b0f7ca14d996434fa85e717d1)
(br 179
(pk 9 32 0xab9634c5b7f62a7d966594cac17f22cf66d82c3fbce4ae72964958ff0f228771c6331d2b47a1e3fb2d3ea21e795a3eac65acd4cd92bdf91787accbed9d7f670ffe4b1f67bb39e743d458467923385617a193742296d8f1c2eb6fe922f051e9b6650a5462d6bdf92c43ab37f058e6e288fe00e118dcda8589b2ce2ab70e0a320e0adea4d9d33bda8749126265f5f0cf89aee05fe5665d88916635516f89c13fc3a7a52c18f4df39a75783ff4b578c8dd492d056231b0b2ae1148edb2aad9652cad1f05674ce31aa8dcf73f935a0645ff92d861e02e9509b672b0efe691cedfc65a42c1cf125f163a61eedc89674acc4c5e43ed85216db2c44db3725a08ce159db4152add8e0a53854324cb0bbdbaac7f4139d425143d0c82a5a5631e99637c221f5bcfcc1972dbf4945e11eb1c5be1c6fd6d4a61d16c78f229bfb764a9f178e90da45c19c223722b1df9056af2598736e4b48ce86113274f32ee698219c22d3bf39cda5918c528453667736ff08d5e62785a45f2463dfccb4136c5ed2dfa260b0bda45cd24b40af6fcb69645b857bf2227bfa56434db1c170f19d8596370590c9b83efdf)
(pk 8 29 0x69e6ab0e1ed76e44c169b5acba9557ee657f87adb9a8508de3fbde8831b9212f994548f5fbf9236537ce0bc281d7ac77d29d26946c5c8d94b6843a4a9b45aac3c84eb7b8e695b2a947be982b5ad16ab70f4255cf399cd4a56e1ccafa68daae588db490aabe9a5dfec4df976d6e6525f2fbe4adee497fc6ccaedb877d363bd42ebe7cd32c111b74db35dbcb1abc47aab7f994bdf73fdcf54aa1301f2542cf7d37abf252175f3e1))))
(br 159
(br 103
(pk 9 34 0x16a6567a9496913120919c4dac2aac0cf7e93a0acebd2f265a979bc0b1170a3b9774da2642378d5a5545e157e44610c133c3797cbc560a190eb2d086f31bd5093fefbf0f3af5397e5245eb5bde4249e79f4ce8548ae843544c13efc6417fddb19fee9708642b718ceb4985bcb7ed92e6a3889c13ff8c828bfbe6ea4c21509d19e1c358ca5b5e8def732dba4d227beac565eda803cca5c38f3cb88bf79c4276af5f3a5c6a93679885c8b4324d2c5f39db58dbbf058cf930565bf725cb66f1970ecfaa5bb57bfcded2ca4224d95fee1dba0ac3532972dd08422f1d3ce6af8acebd4ad26f1952522b0ae1c65627b89c219724cdedf914f3a5d4915cdf59abc6fbd7b81b3fd15b28df36e67bf59eea432aa7449909e842ff7116f746de1c70ede14657b89cffa1c3ea042dee6cf18c35456fcea14ed5ad81a7dfefa77a67981dab0a09bce9bf5b0d65e4cd5e97aa0a322f70f560df2f5e9097515a7c65ccbddfbb61777cab395ac4e4a446cae1c2a5ed086f1385428fff570eb52902f58a4a5354e57cec4dbaa35ad5484ff70e64e7db79c9b4b8282b196fc5e15f7d1)
(pk 9 27 0xef85d1b499d621654f8034249d58b5bde1c2a50bde74458b995dfcf145cc28afecae1c1dc2cbb6747f6e876b47984682354aa2b3989a5a935ea33564a55bfb794237d83ba0f7c6551303ab0b897ef00bb37e21734a82d88ce626ff39bac9ac5ba15053180e74ddb076bb086087f25a6c9fff412f62b36cb69cf0e0049662fc9b62141e1fec18d2ce2bd4da856b314a9159e0144bac16bfa48422e70ea25d79c3ce31c2211c2d2430565224af382d5669bbb73fe5f9866f4ce17312e9ada720cbcda5364519589e776aaf4b25b9e70b4b9cf874103d7ac3d6335363a82c52283cbb8752e2e951e71e79764a45328edd3357b1336720bad82fa4fa6cd378d5a235a8bab5781f45a5d37265afe4845e9b65137d94c2d23fabfa09beff28dba728b4b275b14d9142e1955a73c3a5c7376f3d083a216217cf126c48dfb9dbd584a3bf16e4ad0c22092829871905fdabc4562c4d85394a8135b4b525ea24672124d58dfb2f5821c75233db9397d81e9777e54534210bce33348b8c6c227))
(br 103
(br 171
(br 215
(br 102
(pk 8 26 0x1e7c51b46b63accca2d909965b9b9b47210bbd8b7abc08b2e0842cb171da6799407b7f1b59e11c36b392554582af32c47b6bfc23658ed5b1e71750d9a2376fc4261bcb7881fef33cd5f9679fd4c48262736c36273870f3b9cd9472ccbefa2b2a8c9092617f3135dc0abc1e3767b0d8a0632925e51a847dc078ca5cf79e731417b8e242f51c73ca3321579efff64674044c3c9249fc74f38d5e7f68abda593f2f3909898e9cef576c11e64913a90f3da9951ea30de2b0f9f3d540885fc8bf95a061a82be67bae81103b57bb6c77bbac2205d412555491a2d36b6621709c45525d7cae63b4a2679d076eff7a18c9242933147aba9481ef7a5)
(br 112
(pk 6 20 0x5119b73759aa99f1e0adf6621bb3ccbdf33cd6057cc927a5bcb9efc3ad437ff1226bd5415acde2b567dbbce3a17)
(pk 9 27 0xd165876557aa53dfc3b3c218ad633286fe2b65b28e9f7c39246516ddcd5ef5a53dba242518e876979fb99ecb0ac6d8f0caa5886593678bd2eaa62457bf32ec649e93af1def8a5cc27036dd70ecb2d99df66577ffcb732d98ca29498251c7b75c3b983b905a72c09e083bde97a13a48565b9a22770edd0d3fc4603b3dfe93159158c4f7dca31f704cbce67b483b9e7178cbfe6fee51e7e1dccd5fee458a80dd1d285ed2c4cb6ff510bcb707f3590ffb2351b99479668deb873873d248e5cbb33454a3d1aa2b65147dfc4dcef81ca589b7efcd7f4122bc4db5282b1e9bb875506ad4a3623cea3713de4c21909d3c4f7974582b5509d26f508c756aa2626cb688cbf75abce0898bd478bce6e2defd461f3a8b68cb289bbd5556b662899cd7b1c65ba44c15accc515b8709ddf557365ff92a4577a3384f16e1c6bfac7b0dedcb1e586ebd3f8746fccf559d281daff375141086aa474cd83cfccaa21bce49d5e44ce52282b19197132128996e295f7697fbbe2441daca5e73fb70e456ef885141a03e59a32a32d9996a26e14e8a558eefa2b16ce1dc443eeda4a8bccaf78b2ddc3de99e6d3a2933b10b)))
(br 209
(pk 9 28 0x157159e73148fbd5056a5e95cb8efbafd5e5bd9813b6c980f8797497175ea9284dbce6e65e13ff7ef79eadec755e9172b5532f1479c05ea7decf3a0b23b75256260abc2a32cdce32e12e8bfb1ebedfad8f3c3c378b26c9b3d519c5669713a56aa26e5d8a5ee50b70f6af17b4955b4ca2e3ae5c270a3b413b2d8abd62076b6b23c361b8347e4dd15ced5a8f9577f798ec8d2af690dd17f1796e16878279331379cb55b04e79c0d9b0bdbe95aaad65c79c28c45c8ac5ee6ba8626df2b7ef69bee55ea8d9e5e5047265d0b9efe1c115c3ad65d0de71e7c374a6598a6eff5a915567f88ce1c843f91694070b36d5fd92b4991a95feca679e86ece622ad4a6e2ccdf2c7f4edeb0fe3ce6f2e10b87172c61438bce933136db4559a589a09bb3edc8a9650f5aaf4f6a8e255d58e29416dd5d52eadd65ad7fcd2ca624a8cbd6b65e62bfd56a301de76113966ff4a96fef95a906eabb722b216fccf711e98b46cb24d1589ca33cabedcdf2f1851422d19bf6c5d6fc5c51f5a908b132b3d52eeb1ebdebd4988bfd7ce2b5027b5c2070532f3cdd6ac165af0e7332cccac2f47ec662a5d2715975e7f7)
(br 191
(pk 8 25 0x6385536b851e07068a25ea32ad58c5c3fe7b90e2b1cbba65f7ccb8af30937962935eaaff216ebb617af85eed9b89bf70aceb52e78b59b315cb661b8c58b84421647a2f7b9a94a05611aa3f1556aacb05638fb8356674cb32c15e46295032cc4e7fd50f3bd485df73288e97877131e70abccb351e75b892dcb68b056aac2f78bbbceedb2c2f3759967abc6a10bd40e35f70b1e73d7ddfef7cacff2dde75d0a2424dad40ef56ea4dfe62a3599cc34ff95e5bbe8acff1489cdc1433f58847be5a2e258e8fad47298c89e6397be7d3f545695979df3aaa5df1)
(br 203
(pk 8 25 0x28fe552946c519696d46464beef561ab32c2b1e70b0796be5eda911040f2c0e79c16ab0579e3ce459cafb6ea5d4648613a8fe555ff8ca7566456c53c72c898ea2bca5cf05aafde7bcf1cb31712d6255796bd47dea8b3ce109d08695babd79130560d678f4e2b37f98cac57ce664754796dd37d1eef98bc3a568b3c62bcfa7ee0c9c72c2b3c7de138f51582d9eda19515e7ae9ef1c595461ca4307bd14d997b4a8579862c17296261eb06af7f8b6864bbefbf)
(pk 9 32 0x11304b7399e73699c8a75e611bca9f381d3f136cf1a3f951efe918097a89a92abe94358ed3dcc644995497250dd747352676176c3b4bb917514bb65dcebd554a5e51977c75f631a55e190e5a4a6aaa1b6a4ff47d2531651b4a66918ca7b3086ecb5670ea4bef195eef79134acf39d1796961e1d0dc87a91031b42af197081753e5f7fa606a6e44cda17f52be98329a82be99b42ff4959eaba45dc497bdd30edaaf055f1251ff4942b052a5d51e6ea4aedaa828f9c1e553a1da03e4a7698a24ad2c96e982bb312af394a4bfea35a8f51e958bc4363e54abd8aaa7699e1493eea514acd1254ed455efa6b775a6d4a2060ad0cfa638753e55fabca4a328dcd5fe51448d15e11bdee50492a1ea41e43c8ba925048c3a0bafca5250abc0bfced0caac75b429f9477e99368632ae9ee51456bca61cf3e54edb30865657c6ba432ab47b3d67125174dfe62b3f94c28a0abd8e5d3e5d20edef90d16f7457bf12ea92ff057b90dbbe2525e53af7d32e979fe1da72bdc7a8f0ac79c651e1d32f5e821f5f16b36ea15e8af7bb3d2b44a048da5bf3afa5146207abff263bbe8ad96f75b)))))
(pk 9 29 0xca1a978deea8cbde4aadd2c6549e19211a5ce1fc45e0a6149ffcb1166c653a88f934a0d1ee9f9249a5cf1241ce136c152e4bcbb306f961bc6da068780748b77d306bed6b12a4a1180415a2efb874d8c687bfd6693afe190cfb7492de2cdc6b4daab9a4d6bee77b7fae996c4e1cca62f73a788db26844b46c4b41598bcceb703f2cb7a1197dfc27bcd89c1a92e3d13a4c52c99f552dc5ffe4bb6e3662e1d1e0aa11d227158b7afe350cf582cbc27376116f84df4f82dd6e2f7a94c35465db85072b7e61bb6cf7255d60b2e97aa99617ec1a9783bb9acd4a7a65aa82ee91f415ad16f108e84ebcf1d167376a4a84e3e70ad7266ea3d45aaace3c735b9b967e213ff85bf76eb3c1475429f529ff6e6dc5662a720ad3e95ad68f61b7bd24d1b3395ba4b853de4c3d17addefaa617bda9a56b4a17ff996778779c23f0a3efb69639b63bc384e3d068bcca1198bde9f459759ea117))
(pk 0 0 0x0))))))
(br 179
(br 126
(pk 6 26 0x87b125b162f39caf7b44ca3f884a23a9525c484e0ec9efadd36173255d05ae78dcd9a698c73a7ef7)
(br 95
(br 151
(pk 9 36 0x25b49361d7364ab53f3bcbb9132da39ed6235ad65ed1008f59f92cd3824dadd8192c163f68b1df64d313796dce5991f488ff285ea223f668f5abeee49b317b4dc8d9f70424b327cefbc07930828e7657c388ece0599fcd0bc2f21944b6074fa3d2b61a3b35a2dd33ffa54ebc27f9a8a2270d4e71fca295ae5859aa12befc510960dff7ca44c19ffe1f98ffe1f34ff8f04b3cc5371139f49972de2dcbf498514e1c7f97a3abb7e37b38a22701b9b2a7f8bd887e17a8a7d2b6eb7739c64122889def313c7fcaf4611f9ae4ce3f4f9151ec55184f1dce64ad04ce0e13b09d1c3b3cafb79f8f60d0fe5e77872950e7d28e47711435c39bd5f624f9d0eb399b849f27cef311e5610f871acce958345e7d3894a8eabf5e59423761669bca2b94124f2c578eed15abdee1c8f560fe8f8c8f2940ceb756ab90bffd859e6f55a8da2951a84fc6399ad1e0949b35848a1de36fc936755a542717)
(br 123
(br 84
(pk 7 23 0x6592beb2d8bd74d16b741b1c4269804db4a837a32f41a3c136923b0ad412dfb1d9e7a9bcdcbf0de849c90c1304cac093a21eb7f9f8fb2f36c96f500824bf50986cd8e671e9bee4a37da54db3bd16ab2599c4e17)
(br 91
(pk 8 33 0x4be9849d3619bc155607d6e1f86ad60c8e2170e3bcb5c19d32fde351463a74c168eec7329793716613590c4bfb3f330e387167c3fa99c43cd165fb88a851dc74e1d947e8f61fb6284204bf608fa8468db151e7788e1da9f57f4d9ed1d70e1d6519179868e35f526ed49579062f119861a7e1d37a828ee11c50bad096e7a97893c5129abe846a0d00e888b1bf36716e6506f465fcd842fc720ce752994fe8f07fac508759452e8835bab52f7bc12a1f33e990a3c22706a170e5faaf2dc458a67ff03313ea4185834bf36d8a9b950eb8761338b9feb74db1412950baad844e7d87fa32fcce652df082556c70bdc80ba92651acc1b96ba6ab2397ea13144e2397f58d68b1abfdef4799d7207c2fbf)
(br 120
(pk 5 17 0x75996bff3325779ff665f992e5a3c129331d9d16cd4aaac6eb961)
(br 70
(pk 9 30 0xe63f30da0fad39cb46cce371a9ca77e465da131971483af65bdc9cf343a696f79d71e0b1d79ae784cd3bc099fa55e10a3cf4892a36fa6b968829bc07c261a65834bc097da722e50809c6cbf87191e58263f3946a8f4702f0e9cfb358e8f053feb20ccb32849376e1ec7705aadc39c3979074a3d9128d82d0c6be60956f84049f8b87e177dce410339b0a367e8e3949175fd36705d2a17f19c2ed320d057b875ad566563b151ec20b255eaf66d82fe731707c4d8bcf583e66da72ab32a3d8ac295ba601fe6652582d2a0bfb871f391d9b2b024257785bf3257c3c48d670ee763a54ceab479947bf30b0ba72c2bb9d04fadd94241af7b8720c852be69c96ece17767470e9ab7e295129be621194e9abda720d2fd96e1cef11e5676c6f8a5e1fc79963706feae1e6c42e22a162bf26561139cb26cbccb725f38587a9d3e67ff632825969c99cfb3762b1dbf5cb9c3b161941b062f68b1486732195ff)
(pk 8 26 0x7d99a2abfd59645fe0c838d88fbb99664afe860a8f2579a7e73907f7d6699de5dc0f9d11ba570ea111dcaff6eca9b3dccd65211ac9f164b722cbf870fc129b1ac7bed8e70ca3f08977afe32838d874c7e162548421afe4777906179f97734c74c1677df38edb29ffc3adcd7cac2f70fef20eace8832ee9b05a5644d7f2393695f0e75a2f717e5f30bdf291cdcb7df9cd6e896718e0905f0e2eb961)))))
(br 111
(br 146
(br 175
(pk 8 24 0x2f97303d5e3bf23224655101128d2eb72fff68188712bb88724effa645b9467c20f9e7e6c65679f8a2fa6514375b3584434d872d0366b398844878ba563e71ca7e09757b234910305ea3c1231de12b2af12e7e8f517571a6220bfabaaac2e624b6af4ada1f6110f234abc606869f71df38a221b22deec36e34ad77c4c5dce63f4ac6b43c17f0ba498a1b57e4a62bdd1ecd7db43ea54fa6c8939e26112ee677192cef19a7ecf7d325cad8608ce0460e9)
(br 140
(pk 7 16 0xce3fc531eb1ac128f7f8ce9625c4814cef755b4db9d6e69598e582ee3c24adcc7e8b3bdd6c95a609f68f65872c2ae46c5e7fe298b8fc45be292c11691f85cc4c5eb3af1cd3c64bac48c42e6bd2c825cd6b5732302297058787)
(pk 9 33 0x18eff9bad8e08a6d4a22c223f5cab8a3a48a5c9fc103370dccb8a32365d108a206c4bc3ef766e64d528ff1b014bccecabcc59587ff28e65eeb2b825868c45b2a7cef3118f375b1c0e372292d7723fde63afc8db98f2a3cae21b05118aeb87724da1e8910ee49b4a5ccf887d0d8b65735becb931655e39d295c0e8b46d7729465d2099e991b28e8916e66e455f2e02ab9152c9761a95a51dc8a8b1952e725ffeab02be9823c70d03775b768cbc173c05d18c41192679fc8a9be30511df372b4bab9b1da428dc972b64bfab87f059a1b5dc2bc5e4a0e411aea2bb122663936ae8aeb295f6eb9c8ae6b2fe1c63f0e2e59a2af0be8c570892c9267c52da6c3fcac32979142fe1d2e8f61512dcb9574ac8a77badcc576fc72628492c571715d885f368f2569cb3fd307a69c97a1ef949ccac96972efff96730a24ddcab8dcbcef4ac2f59e28bbb128f8c1da2e08c116992c25f9a81fc597b231a81c6b4e496778af725dd84c395a4c101330a5d866d1a9dec0da29c994e505b35f6a2249770abc16fb7caeb33e464bc50271e8b42ea34716946261176d91b45c612a2dfd2305fd5c57e66130e2e6882fe9ca1e77a6d14288a30f5dc9695b9a6d247f2ea02ff2589abc1122c1f7)))
(br 114
(pk 9 30 0x32d0f059a47e1034dbe98261cb23192b49fce4d216179b8c94bc0ec733a6d8b092ea119394cfceccd2879a98a5767e19669a22d895d6c04ccbe1ece56651fd16cf890592fe82a11e8119b32d04d57ce97285144be284997bf2578424970c2f1c9bf5732c6abf086f8e8c0885ec39261b99bb87f72cd2b416fd2e59e4ae361d59ee46ecd919a77e62659a95c93f4d86e3f946719636f958665d1bdc9f419241c2ab8f32c5e31c2f459fa1b49de7ab9cf56722c9578f9c74d2ecb0bccf89f323ccb56110fe56d0f87f919a4ef0947fd5e690fd92a49957b234ad0e1e64610f8708989de63cac7522b4aae6cb70b27d35595c1347ce23d575e1f8c21fa85b09d0578b2f3161256ef55b988beebb87f31c1ef1cbd3ecf269436e3ef686e61fd5c12f73f2ee730b02c72026728967cac41639df2b257abda7087f7321b38116931e315d856c0b860f71c7e3f8deade7)
(br 159
(pk 7 30 0x31144e83fbe568a5dff1217972fa61146d81844133bc15a51f51bc4e91b728c9126ad1650ba08750f4b22f0c0768b1d469a1df7874a2957f3224163af3912bb912b6df879ca2b58a32468265e1c3bee9595d72c31ab3f08a23b36491d046722ed65ab)
(br 158
(pk 7 31 0x514d8a385eed1059774b2afe5faad2ea618212b2519d8649852d42c736c5ddde45459467e1df85073465ff2e5baab1fb0bce19edca28b3bc7e12914c3bf41739567a0bd06dc7ec7459379bc39880b62317da5d5a4957a37122ee4d4b023053631255f86493512fdc7b82589e7323e1d6e8da0e4a389948da0c96d8db21a8a84c4f0f3)
(br 152
(pk 5 10 0x11578b3f1fa6dde1e45626177fb488cf6b2887844ef0be68118267)
(br 178
(pk 5 12 0x2dbfcc3c39e733b0c15a47a73650b91dcfe8f)
(br 183
(pk 2 2 0xf16b9)
(br 83
(pk 4 10 0x45848662b73282cef1ec08cad0f)
(pk 9 29 0xc94a22f20e385ffe17b292cc9577571c3abfd3038f66732d4b2b34e0628db8218fc4ba1eea6c6587870c91b2fc4c2f8ee5ad3ffeae3d99c9b95844658792b12ffa55fc86c76f1fc4ef1ad0f2195c8ee963f897720b188e945ba28846561ed736e3d2f12b3a5139c3d1d2f312b8d7ee0ecac242b8bfdc9f17a5fc894abd6623713a4894d25b387e1fbdc22d3042e491dc2519727bd2935a4a5d11e913052f0bb08114baf9a4b7022ce5dcfe072caa29b257841e9845861e1ed2b4de4a3299ce8d785eaf9fe3b96e655ca0a568ee077ca193a976106acffc074484e58f69d6910da4f11ed949664755eb52f18a95a41df286b44c8790d448f81dbba368b195ab4591b2502287989dfeeb79b0e90f89092689a2f79cfa617a893443650bce96bef658cff8c958a6df4ca2259442252b9408a18a3ee25bcf2b18984496d2c8e0811528ee1e1f980d0d84deaf5e5e6d04be502372f72d694647587872ee397251e85ecaae6743d46c0e3c15e6c3745917bddfec2ae41c732541d13f1ac0e9c808abdc973f677821b572897e9bd3c380fd0cf3a4f0e11b720aee044f6176682cce32c22ff528eb23197037bd66be71777793656144225ddc3b48f51f0fc5)))))))))
(pk 9 40 0x89045569fc0edcded7a7cd4644dba72804b72f03b3c96f73399b258a738fedf82d2b657bcf3a0c12712ca95b872197734c1100dba3ec709cce778b706c7f09d5d4a1b4a82489c701e7c2f911e8175617f0fcc8a44cf3817f0fce6dbf61eb01d885c12a7585228267009de627b89d819a6cbd6df98513229d7f69b3ce4b0b945ff391ee7fc1b88b1526cd09d942e62454e6e414787b94ad9ac2176fd5ed569b75ab805b125a6c2e5eff3ade755a0d6c692dceb757b913378045e17ff99ccd176fcf74b1ace6ae44fd82c7f41b2b3c0e9c8943de49456ee1c16a31fce702caa56edbed06174e5a595ef3cedfa6db622c0b92627d3be72f9ebf817a5a2932ee83d64b76c2cbde4922defd71dceb45399fd36576eb096e3fe68cbbf0bdbc9f7118bde4ae1ab256b54b9355f68a4b09841defe1c2f314ade7227ec0715cbdef70e32b705ecd03b13a35b0a5505a279da7fc4afac979e7330dfba0df4d819f6834ed319331489ce46549e90bffc65cd1cbc3dc827f873a83cd1703bbba3fee9dac768bfc6b45b5790c08e2864e54b93546c5098ff330f117cf49c4fb61c659c9de17b11977edd0c7fe6c449fec62dbcc22e2721))))
(br 120
(pk 4 7 0xefae5161285d36e64921)
(br 158
(pk 9 25 0x668ef10edce722825a4db43ddf66b0984023736e5fb5e15659ce4b2862d2c9b649efb3886c46f644d6662ab5cbfc7a4317a4927addfdf87b827f60acdb508f5bf70eeda8a2ddf7f92eb90abbe8b59bfd9e6c5d617a8c8ea738bb1635558e737fe1d3e4f98b1edfa2677cbc615d96516496755fb82f93cc4babd4965bb3226ab249ce8a5dcb76292c22c212e5843b7b97f8b338747fac936d423fd20be696213bce6db5dc2f92d2179faace6d2dfc3f6df59cdea4bd032de85a78775ae43b5563f8fd12319143917bbd9a47af35cbbd8ba3936d42216bc67493bda4db0e71d160e4ef3bd8d48a9647a6da4b4974450aa8cd7bc416672ee5b52befac978a315ce3f73c2f3c14730b4c18472e47f6e9551733149bbe030dab6de6122bddd69577dcca25d3cea5490a9b41f)
(br 145
(pk 5 11 0x8c64b65768bfe0904848732c2e79d252eb92b8558b35df)
(br 123
(pk 4 9 0x25acc42b9626452ae7e5a3b0cebf7)
(br 171
(pk 5 12 0x519270ef3a6d56f7bf3c65d52b0f499afbcb)
(br 87
(pk 9 29 0x118750eaff3d9764a57a2ccecf7d92473adb3d36ae04798c326c91dc4c9295bedcd02bd7ce9c8e90811430e96eba95884a1b61b094db57f4e48a87a2df95dcf7174f763f3399770a48fe0bff0ec4c08fe51eb1136d722bb0c5a1ef39ee2dcac651e5bd56fead1c2cc84032ee21bce6724e15f3aad39415b23f35cd265d1d1743d6d46c201aabc47cd11ff29b64a4fb87157f877e4ae4aeb6ba6c942a2311f99ccdb5cbce36c257e4aeefaee73fb086b692119134dbecbbb35cc5c5b19ee4957ae9bf2c95cd81857131e70942e7527969577de7e61292af611e732bbe1149b0d92a1e5b46e082b55e11cf3bbe9382954af46ddbfc88e867b88c83ea00f13313217d81dcd5c91cbac3018ba49f9a632e569b64a9c855df620863cf24e77aa0ad8b689a73c39fecac4c5bf7136b7463a5d5c84208f34a82e3af7ef9ee395e71d2ebbe955cfe4f7ab499a7c67781f69)
(br 65
(pk 5 19 0x186cc4cbd6ef95df976d6e7785d36ab7bc3175e5bbe03528e855ee5d)
(br 71
(pk 8 30 0x16b69f77d1c3be0bab084aa3c8f2c23b12132304516c4f35db08e3cea1b4599ce777d9a71ffb0d46afe82b6935d31d54b0f166b7360864b2df69100a3c8a8b513bf731ecb3ce5faad46286c8542128ea9b49925451628fb8effb36caec4d4aba62da1ae6dcefae9929f816c8d229b7da2cce79cbab7687df4d850f5d328a4ce92b38c9c9de7df1840c7b639b68b823aa3c86afa7c9f3f31e1cce49611f87657df077bf1dcd16d0fc5bef97b48c306e4552a698b603)
(br 67
(pk 7 35 0xf59275be9e5b09e768987048fe0b0519619b61972b6fd8e090b17b11e78b4d9c67deccbf5d2618f18a2dbf8fe15f733cf38ea357fa6d96e7085c397e2e7f87f2f4b2d105b1d9edfc2ef7efa38b7efdc9267249699eb0526b63f4a877b0ad80c338cea22161f6fd7ceb957f22855c38f3f19b69b1dec47f64a9cad88f8985d2aef9a6bb9d686e6a51d)
(br 97
(pk 7 28 0x1d6be70b75bdf1336c6a6598e65ebb1839a3b72c6efbbcf7aaf1dfabc1ef2ddec0af5a181a75978f5e719e045e73a570e40ee1c61c11b77d3210223ce65f58ae8183fbcf1665e900c555995c54129e9b035bb3d89a6f0a3ae9945266698ae5df5b3682147c349)
(br 93
(pk 1 0 0x69)
(br 111
(br 83
(pk 8 26 0x1a64b7ea34f97e31aac420965807d6450c71cce01855bf994e731f48242d04495135e8ee01a7c12ab32b2c8921806dfb16feae558a324fe458c5242c7f6fc132b0750bed8e1d5ee43bda573240b570f71639d2b6979c51dfdb83dadf871708596076782d8e3a85e2e0199a44e58d4bb807fe3198bdc89f7cb728917d63e736c642ad273a56622eeae0185fec5a829f7a4e2f3b3c93d66523f42f517e511fd12b76970efbcb30dc787ba26b73bc47df2ddd6efa3d55fee71ee0ec4cb0cef382601bd4e1d13312dfff0d96f465137b45b1d572b0ef79c79ffd46b30447b4ad9705bfc20bb08212f6130f0ea273ae48655b3988efd269ed997df05d5c759b)
(pk 8 26 0x1dba3f71757209697fa1b2536c5088d46f76136ca15de622bdd845e210e58ec4d6ece7bab8effb974ca2ff710aad3e655fccf18b39d8d361ef40cb1e5b1310cff5d05f6d9a3bc06313e7bf875d5e4dce5a41565a9708155d573a4f97ce64b124317b1adde77f7f7f99b9644efc153e722c2d56d2048463aa3d8ecbb182aefaac12ff7dcac5db72b8842f58c650b40af7bb7f557840f987a6cfc2c4e4842650af262566ab613bf1e12a6d7386224fe090199f557af336d96c4c63448bbaba4f0e8b023569c8ae07b9f738717a3d3ecb1e85691a7873145407aa29787f69c3df394b2b0ce262ec7add81acf08f6f58f586c6344e515222077d35ab256e99c6a2f63a7d6ec0d72ab05ff0c34a08f3690958a046e589908f7a57fae70de7))
(pk 5 17 0xb6511d3ce577316c85a3a5365dd1e1765a56f7669dfb9)))))))))))))))
(br 95
(br 191
(br 171
(pk 8 34 0x7a8de94bb9be3d558d4232f61b74dd2107e5e08fba3c570d3ddc41b97834e2ab6388608d7da842c52ba3dbb9e01f3c1add51a3c6a83022011af2ce2abc2108f3ab85fa053a03b9cf51d1eaadba4d44828dd7cfcc79c16ccc52b8e396b303efc37478858f59c7fe6580f851e3ce6e178b87b6662613a0a719c566dd5a8858e8f03b0d5862f8bed1f41459091e11a6ce27ecb5f3996ae44c8a623aabff06add3710b0efc4e71bac2c7f9099863bdd1eab31b5658fe0d38acc77ac12ff058dc6617e1c104dd97f63f47c89a56711aaafe8397f9b65709d13cd1eb5387c7048af848a176fd9e6233b93ac27cd)
(pk 8 28 0x3dc743a5759a3b8bf2ccb21b3ce04484068dc029f10d95d679645fd04422f512ac5fc605213f05f713e426aab5081e73b3d9674d326842cb6265c9a0c2e11ffe561ab9bfc661704df72a7bb3c14db0b81347e31a21afb8d6c76780cf3a92b982dfff40d10dc85e6e28406cb1782b7e071d3ceff1089d0c17b3d8557c67b72ca275bce8f598dc2e835cad9d65b18a385c8979d72375a877fc09d253dfe871ebcb612362f37d56b97bf8c077e9b232d9a6c0c9a8635b085da29c81eb55ca4c2643c3821e306e5e1741ade1878fbe5a3b82671f585c0265f0e09f0c1390acc743a8e83cd))
(br 151
(pk 8 29 0x24e8da7eb36acafd675c599ce72898bed7247734ad1b7185c120aa4aff3ac7a95bfc273a15dbc6f3aff55a3d6b50a7dee7100ec364d31f170efa61937b981c9b5f0ccf9576b4adfe71931782f7d30d6bec0c9a0a712563bf89e3c3ad4ae8f04832dfa2a15ad3effd230becce076f3c79988251eb5a853e0a2f3896ee41d357ba3e5823f0e742604ecb3791516729966ee0f7a9f059a3eb288cd72f747bff7e2ccb39feb3ec7771a56b9238bdff9e3ed5966271e9caf79434652978270a62a363d025fba4c52a5e98efd3e237a4bdbe6884d721785fccccbd3f8e61545fe1785f668e20bedeb75566761cf66878d1b79d6dfcb1bf8737)
(br 159
(pk 8 26 0x1c70c744309a4c934d6e9ccf506173ad072b0d4c986f7269cfbf2f654925e09d4441c4ab8aedfb11885986322fcf05fd60a8d8d526b50ba56f5e3a576f04e961ef0eca1bc23077af6066f8f5abc7f78b751f21a7c75ef5ac5e472be9af381427419cde7179bdbf67827fa95ff03979c3c6acaf7a0dee952bb7f9a22c7bc9b872ee6f6fc1fe4c3fe97a07a8c2c8726f8d5897a17d64b4da542f333ae56450b94506ff5b)
(br 162
(pk 7 35 0x4ccb669f9b323d55b7745a1d9a04ffd0f32dce6f5c9891421c79414e295e5bad0f3122fd27f1c6962a1cdf84a25091c5ca1924d3e8868fee3fd0ee57bc37fd8f0df96ae659b892df041921f2d1ecd1e991326926cdef55d7c3b7a7f81464dd6b5098a7cff09bce39f590e2be382515e651e9a3cc59b6a3ac65fef7a3ce51d6f494ed52504c14e2653166a7c8f4a2f)
(br 123
(br 111
(pk 6 20 0x1fcac7a8ee6d843d3cd164af3dfe5dce99c67739cccb728442e75c79865e1796e9b7bc6a7ec26ea53ad56177fefc65b9)
(br 114
(pk 8 29 0x6fcbdbc6ee436118251dc7b46b5b2306e7c82c2762a567de946c23c37d6128c9b96ca098d28dbe9ba24151dc9a3d6eb0d2a4ce507ecbd2931e9ce958bcd465711bce74ace2dffb9a27133812ca64327b68dbd56320b449af2d8d66e73b7437c74acce17fdb0824a3a541ad671452963cab26a95bafb388ca8e7c479f9ced29590c673c61cb32ecd6b04f8ea31bf6ff764aa540af394658f4fa0ed4b59960b3069da6d01797ba9f7859a671965665b7b16cc6a2251f5ab3c0f960b4f913322cc2d9ec2e23a9075632c7b0c7a36c77528bdee0a747332b4be90cd361b1c0f459d7b9143b566195875079a479e87566ab35339776fc3537a1)
(pk 8 30 0x6f6585c7f7bb3c0b06394ea57840ebe747717abfb2514695e5a0deea14f8efdb1c255bcff070b8d56b1b57c3926876cc12b59c40eea33edca71372180f2b11bcb33e11e96b8ee2d5679706294dcdf598505ecba35afb947ba3f3705abe1185c9a7d846de09a95ee3d47709c05ff91358cdf6e85d66698e8fe8ee5e1d4b1bef793187e8e4658efd35177077ef2d9c17430ccde2fb52bdabfcad946f32cbd2b41d58f132e5bfe7c656d81d51b4465161257ffaf684e4d7b874d47505fdba01650ebe805bad2c2cb6704e7a37a1e637ec73745)))
(br 116
(pk 0 0 0x0)
(br 211
(pk 3 3 0x4fd5be9b23eb)
(br 183
(pk 7 30 0xab69c2b77da8d8e0b4d9ce3f3da138f514dcfbe6369fcd37252aaeccae3ade194139bacdbd859c09f4fbcbdc517bd6b31dcf124dfdcebb5156dffe558bd6b38a9282b14c5bab57fae5e7418df2b4f8d4eba1)
(pk 9 35 0xf3ffaf4ebcb4ed3fcf4ebcf0bad47fbaceb65c223125a486dcce5086c4eff05ad42e576e8465e7d368b6872bfdccdd9e148da6d0f0bad4eb1182c786a16b074ad251a9972ce279c7a46ffc5e837bd266589ce81781cdaf79babe81236f28cf41409cdffccbdfa3d268ee22d7ae6a337237268eeaf8bc0ed3751bfc1121b236d34195d94e2cf50a7d9199268272ca071d6fb51d416bd4772269b1b9d65e6d051ebd946e6a21e5fe21b9e846d9488a1751d6f36e7a0c2fdfad6a1269c53ea4bee1aaf42337d8e3a85d84aedd518c9ced49b44d2adf8dfcfafbfd1e0709c689bd98eb7a3b86ebd08d6b26bdd46fce8af0ba3caeb550b28689bb2cbca9da812310db784e0b6eaf4e2b332b7e5ec8ceb32cfa0eac7b8eb7b77269c45e3279c21f852a4d5ace2c0dbb24616f19eb17a3be59ef574f8dffe834da8656613de48b5cb6d47a6d6659b44caafe9b370082ae5feb630a6cdce757c892f03675efc0bd152464dc74e7b73ad7af3a0ca2174accfb50cd5dba077ff5cb9a7d496941bbbf0550b3d3e8f0dd272c3a75679c95572eea4a6d890cbbfa53578e9e7509aaabc459b1f38fc17d6097fb9b1)))))))))
(br 93
(pk 6 20 0x1f707898273720e72627369586fd60b34575bc6faa4e7876af50fd04ecfe31745c83be72d90c13)
(br 146
(pk 7 26 0x1a9d088262d6770367fbbfd66218fc28a53b167bfd36195c6e0c4d1cae8add6fbf7aa44dba0d56cf658dd8676cae378ad8536911a9c489becaef7139c38dfacf7e5916eb3a44a882dbc55e3be711d16eb959c3b137783ade8328af9d967785fa387b73bf34be7170fe7bf1a2c146eb764aa359bad96514ad9a3f5b313b9)
(br 126
(pk 7 29 0xcb63d85fdddf25a2c02b9faaac22f2973dbaab1f967a4d073e2f33b7584dfc62eff9bf13b9b870d417c5267f8691586a31917aad6b38a7d7ceebfaf767975c3a841333bb6779b9f4e8b79a43)
(pk 9 42 0x1818dd26917bd2b5ca2a3e2289dbac74ab981ccb38a8accae346dd7406e59777e7b86e270104e7a8b1160d1dc3708d6a09d5c3fc181c378f191eb3cbac7c204e9c914ba5b4186e7b67acd7295b1f0a3ba2c5ffeb59fe512b8347aa4a0ad1e8eee6f765854ffd3bd420992c7f827f70e547d1cdf2285967ae54651fb97893571d23acf0e5997428b2cf3451fbb3c5e8ef1e75bc4cb73106393af6592fea54bc5d6f0cc984e04e45fadd617bdd6328f96c6a3bc27cb2eb34de33b311ee417fd617d366ff9b8a8cb7591ddd674756fd9e098551914ba12eccdc3a7e7dad8bbab996159f7ef45a187175b7a4c754a8d78a7c1a3d4772e81cf74f96f9a07476fd1683aa15fddef7d13e7f88ce6fbf6b1a4d22430088a6e8da56b924ddbf7cb0bd745475dbb7f0e01dc3f7c271728c2cdbcdcff2f195a96c37cf06a851ea32b944ba9f525056931abdc8ff42f86005dfd9b786f8657612e9d6234ac8982b38bde5b5f3a7d6b509dff5c3a0c9643ab3870b617b5784366db3ca460164ab6a2e1c0f3eaba73d62da5bb6228b9df0b81ecf3a70f9a5bb87b93beeb4319e5811b87558eac750befeb579759ffe069b80cdfb87e3)))))))))),
(br 126
(br 162
(br 115
(br 114
(pk 8 22 0x9f2842815bc2a39a609b490568aefb3f391d37620bb2f8099ca4e020b253624ff1876425e7d4f9665eab24a394cdc2d763755a351f17c0f30e570b20a7c5fea718fc4b1d1fa9cb82cf36b81610abb9aace32bec969ba2a9381c90f2fe65ff665cd31f9c6de312faf4cc6bc45af91d8e61bb37349035c69700a7dbca2dab926091dcc260b2b4879baedaef1469bd05f293fed49a3e165341c97cacb9d0847bb09accae3ae6c36b854de079eaf44747d5d5)
(br 160
(pk 6 23 0xed4e3bf16181e8d7a84e1e537d49c74da622e222bf3178c7a8b9158a9398a34bf7194e3e78fb48f6f0efc48489ad691)
(br 120
(pk 6 18 0x823d0fdf5da9d24de97199b6ff278be26b795dc923f748b07737fde36cf47e1d258ccd32fcdec39f53ddb71866c46288917fe4247d0815687bcc530d)
(br 106
(pk 7 27 0x7a165dc9ea76fe4117014d7b22f6afe45d8c936b04bb6226636ee53e91db641a87824de3d5ca4c88961ac2a2db6239c7b26f1511fc44727e09d313f59a1208940a1547d2e25a193dea69028a9b78d04de2fa9ccc0ab8e2da474ec9e879a6acb101305a4966d81ef7ae5baab34c66dfc5eb40aa3fd)
(br 98
(pk 9 24 0x1aee359aa8f99f1e89f2c6147b6bd923daef54faed718d621f4723d2fe5acc60a071f1d326acc7a14b1b647b1e5ae45241adb1871e547b7b18b2223d6b76b329b0c8f1c8525fcbf7190810b0eefc41092d241b22d9719b48e8f97b0be20c7ad6ec9a478686b9f1874776c768a06b69798655b1d580db1e1a137caab2ee3d21be9af0b2de54bbb238a1f29a3526f56b940c9a9f1acd0fc916f8df28590a0bdda3c8458df522ecbfba16c74c3ac850136bc015eab6ea3cdd0d61c095a9737bb105d8ee5c669c93527379f93ed94bf8ec8f35fb221f25fc1aab0928ecdd09b051bae11ec813ac9d7b0d8ecbeb99230fa46f15508e083b9bedd718bc5ad871c9086ceeb0e8f55a3fbcdd170845fb5a092289766f2fe4a5c76b592484de5faa90c5f5f35c344b97f1882425b3b44c30fae2f9df8912630cd14d73b0b835f94b37586a6124a7ae828ef59f115b63b35e25c7591f9448942a452192d24b67e61a4e6f37415da3c39ab8b0bd251f5d663d55a3d1f5085be39f49a4e3665c54747cefc85eb433215645b5310cbe16f8daeec5b6bb6563069fb1)
(pk 9 35 0x8edee7c8fb5b8d56dd11c546bd6887b2319871fc5a412aeed2f2855daabc090a6d02534e33317700a18b75ec6312dc7420d61af8ddfb44b1c9db004cf5c3376c3301471c7e25b4fb104347f18b1ed8f209fc3fee8121556ff1e8c6162e198431692b18ed6d4e6bec8c6b5a849e0878d68dcc748c393e16090e5a61af1ea5d55bda3dbb8db6b18cb6b1aac8bdd009c7b23f925a61fd3e244fc91ed9f18f74bc05805baedaab0d3e43171ba2c0d98a98420582079b695e965b1e9341225a18c625858b81ff7f760af978c82253bc4bd28935d4d6302683163ba122d88d71776c9a62a10aaaace3429c7b24aa15adbbff8167182ca6893bc86fca0eca38ee3e416993eb225b8e4478b0e490b05c6ed2828e62a1c71870b82a7253257817f210ba58b44a9263f89bb631872d36c7ce53010853e6e29d0916419323f46eeb897e3d912e08960906d538d40ca68b12dff5923c8ff7fb44b1aca73e00858bcd9fa47d8c2980e92b2d31ba45144137f04da486ec436d269bc2a93a5d2bc5c828e415dd6310c04d9530fe5e9122fe9a42ea141c7313f))))))
(br 135
(br 119
(pk 8 34 0x73f1564973f23e1559d304b1d5ec5d049aaf81e3d90d86b18bd0f6e9b47ad70941277aacd323a28390b7b9cde2e3259a6ff2d9f1162eff926bb0e4fa5dbca5a4442916c2f7559a6c778b4916d66112ea97e9f55a4bdc051722ad58d6b3be844d9f9bc8677987229a65a270fc0baeacaf40f2d9a68f911a65cde32af8260796c8a8f55a4937421f852396b1fac3a2697aac9604e5d4ac30e4827b11c7eef34c3f8b39c911d0cc3dd6b9b8d9e6323f4d87e2e45a596cd33c569158e1ff5bdd42e7)
(pk 8 30 0xdf16e755a35f513ef1b82b0f683849a0a8e0b8abf22085f34d92c430abeb9a6c96174ed056c4d3d74984e323f2ac5eaa3fb7f1ed048e3df36e3411773d90f99cfe9fee6ab1eda5bf8fea104987417d551726c8384282ee309db6490b2ac134d9af646f6b750f34a686429c7591ed048e0beb1cd1df4c4276141499bad0c83e0e71ac557fdf937baded04c66f4689f65d6bdeedbfd858ebd03cd33bd1692175b2ad56e6b437eb57f9b48a1e4d8a85f55f90dc8bbf93eb63dbb6097187e938239ab89c62964718b9d244bb1fa1eaad2efb8e3df369257449cfae6916d26330a92d6b36cfdf42723a4853ea6d26c4daed2aa690a82925b43c5ceb691f858e35ad25b1790d047eaaa15ac5bcc27ffd9))
(br 119
(br 106
(pk 9 33 0x284c16bbc5ef0cff87eef718127b17d8c0a7cefa96477bdc2cd20f80b7780a1277a6c253f03f928b45ddb1de718bddbde3bcdc66eda585e25bbdd06e966b12e2c192d12bf2336ebb62705e75552e119346e9031e50cffbde6f8287e3b488807c74cd0bdc3ddd5ad5ef089f553f5c82c0967fdc74cef61cb2527fb61703edd1ac2761aea0ddedefe2f67e091ee490caa240e2d2c7fc584322f8ddbb6ff9f55aba924f445bb0a71cb9770b2a81eed85d055ff73790416b4e3d245f89206f137348eda5c593415ee173a676cfcff7892c7ed21776def84eda09c6f1493d9de76d2d57423dcbb8596b8c3702cef0aa117b57f1fd0c963f045a7ad1c3e50ed04fb4de4d5c8cda20af7b1867b68b1ec0f87fba1fc90c6277190e448f8effc6d04942392cebddefeff0442a50a682bc67cf73d38f08667884f5c3a153f3fd3ee86c9f0a059da1eeb9343b40f57f4d641ac43690b24a39696375a5fd56ed0af46843d70a20d5a1169d32465c55d3f41391d5f0b8252e93ee7ba44cceb2d5dc3b550903d562f058cd2e1382bdc0948a4f59f81234cfb7414252db18f93f26cbc2721bea49bec922ebbd)
(br 100
(pk 8 30 0x3f85bc605d5879deab6b81ec721e7e058257536475057a5faae1f36fa3c463472b27eaf61c82a6e2c1fadc0c8b3587ffd4fad23b8fc566aaed5ecef4af0e46b04a5dae3e736886099b63b0319a283ff5cc3872c359abec52918fddb8d1c141fc396ea3a867ce363a2a0a6c0fa5936d300f828fb149677914ff23a5d7a3274f107ddb27f64b487d0a992066b8b693478857af6bb2df11111cb1ca460a3d50c90c0cc849d9de332d8ea0be9bd160ab355aed298765b07726b0e7ebe05c930fee03e229d236f501e453a8af0bde281f1dd0a37c43961aa87a1eeba5d05ba7ded2cdd3763e482125be81e9729a2a918ddd7e97459bbdef187a14a1f705e1)
(br 121
(pk 4 9 0x4b3efa7e5b24a392c5b433ec8b445b59)
(br 111
(pk 6 22 0x114f9ddbf10bc8b16af661dee9f5579f82483d675bbc379fa99af20d58c3d7c0b61078af71639249ec8b431ded2ed9145fc6c7)
(br 78
(pk 6 23 0x9b0f72f647ebce4ed8cb46736878163395e1b9354c7f3f03e433bc838e3b6987f0a3df5937ef35eeda2dfe21c9)
(br 87
(pk 5 22 0xeb37f878ff84e730e5b8245b7cebaaf34da4ef0e47b7181f2194c6b1982d4a4f2d)
(br 113
(pk 6 16 0x27014cc10864abe10e06fcfd0c6837a05e94d9ceb6f534af4c611a5d39108e997719937addb564d3)
(br 159
(pk 5 14 0x185dec886c1dcbf01f214e48b191388b7bf455378bddb0bfcbf5ec926ebe25fef593413)
(pk 9 36 0x1242726af0267416c704c0dbe95e4abc3b0f35def1dac361bcbbf8b25081bf2aead5ea637e59c21d9da46fe508af544e1f734d87db2af89cbb3786f73fb82c73eba5949198721e43cfeab508dc456f2ddfcd3116245317caf0e94d0417b2124a55a11d7be391f49a7c7af95bca6f56555662a6c85224aff3957b059b23a689bbe516fbb252f4c2d8cf71bd5cd8a1451b829bd2e150efd6209d6cbdca69f57fb60c7bfa082c3b36f54bbbcc32434d0e1139f83b67527c536778298748abe9f5582cfe2c86117ddd0daf9d860a911d03d1305634bb5dea0ee6afc2649b26e08fe87a34149cb03c2fc9f939106728a7be17e53b7e52bf91bc32bcf7be5dd2d6ab1dd2553afdf0d834d15ef55f88647f6e9b82bdc4e4f7b4af45491abfa5934cfc768b596f0aac0f07c9b10a0b76be1db40e083782b6c4c2a9734c1dc7eef084b661c7f1937a6c3fc13ad56f7bfcd331bf38e0e4328a5b5d38b18e42863b7e48b32196faadbaafe10c3cc3c9309abdae6d598fd8781864e90cb61621842b5aaddaa85460704fd4209569bc4e3b4957f07757de243d90ef08850f37dfe3af723ccb7487d5defd)))))))))
(br 111
(br 159
(pk 8 22 0xae3bc255b16e48ef6236ccdd6d922d86a546efe7dbd03c4b8c82a175d89f30efe935cc87041dcb8a82a7819bff988bfb0dbad8eb8c76589b1c8b8205078c56c2663a2dbcc2fa3b923ac72b8ee0b64f7c3c0161c898efaea9f49a412f0cf0bfc9e62bd73d231ffcc51b4225d879bfc8a5dc69e6ed68ff5a5ebb4baabc4d9e617b8b377d737b1fdbaf68b814edd8bdd724ef4bf36976cae95e4500bc42b99a69e2962bc48ece7735a73ff22df53c545e50782a69e64b627d06c3a1785310ba1fef9f)
(br 163
(pk 8 23 0x169d63f612d4f9b9b275a18fd8566fa554b448cd2091e937c4fbf287bc37f9be5c61977fae4c446789853e6fbfa7cf62eb9731ce4fba5ea8e9ca0a8f7e4251862ce919dec724f36c979fe3d8684317af8866ffb2ae04df4d66c51fcb6afa3d8fd66213e4957c55f16facaff3557825fc95c63b3f47eec4ba1c689f098c63c7b18c7aff1f97222e11873f7d3eab87f396e9250ff2aa0c85915f9614f10cae2e7ca6f78b0becb9395dc977b4651ad2176395da2743f0cf0dd579f7ac05c97d31d9d7)
(br 171
(pk 7 22 0x931643c2d8bf48d9f8cc1f3e2d176c65871d357369ef4504c58ddfe1e859a3d7ae249bad09fd68b732df73c6a9e20d057fa98438f17c14ec5c3f7e706b9be913551f20d0fef5f63c12836f701b92226396382e1)
(pk 9 27 0x734f12e2c860a7dd2c72b957641bf378b65a20a892bb09140da5c9661d6814dad7037dc5c5361169bbddf52e7e61730b90dd60a5f311698b645f279dec77d61fc8566e53e2f0b1fcff92af80412778e4963a6edbc44fa18be95422599e621e92ba8db5761c5da7f69c50641497f1d357f17c7fe683d60dfd772f62ddaa149691ef08da6feac9564b4f91569df540d0b61b08b9853e5b120b82c5f8e0e75dc160aaca2cc395cab84e5309de9ad30486ab10e1e013f3090d892493f978914dfcc55c4b9c8fe39fe708c6abcc4d7ce433f31301690ae7e1f8967f76cd78f7843fe646ebe39e4c10ffac6386cd24331d903976cae0b3168ecb08b9ccc3e3faad8516169fae9385fe3db5c7fe136c7b8b2ee3fb1587d3e78a28045beb34749d663e18217d0cc30f259d930a7916c2c70b24abea15597700a3687af55586d031fd8aff178b7d6c382549173d5169717c158feaf8ea85040257789b7ccaa1161fb292373bcc4024fa792708b7d661f4af4e4967acab573bc0bd90b97c45a7f317782962730589829870090d160b2ba5cffebb))))
(br 107
(pk 9 29 0x7ba098b48fcf5cc5f7892e378d87eecfb420d2f4eeac3a76143faf9f54dba1bc1e214af6ea7c8263cc54deb19ae4537d16b479b67694df735c8249aae297997944bfca4bc78bc5b2fbd497d6732f2fbc370b19935731a4b96b1b867dc14ec97d60d9f0de226845f6237059d06b755629476886c2337c1aab198be5c2f73ae49aff06c0d13937eb19935eeaf92781b6412b94b9da4e18647e2f559da3da065dce71bd3c237bd254a4b5c936a8eda6d0f295873a4526ae4c55f491389f1155cbcaab5da431faf588c47e1a09509bc9ff7410ed513ec5d935245c023257e496098fe7d3037f372fa164dd7c5f384cfc3f736feae1926cf6fa2e5649a33fe73139cd36c4d17f90d263a09028bc7412aac0ce79f023eb3d9bdf4969221ab93e2ea509c1e2a0bd140b86bc5775dac33b3c45497dd036f4171c97a961d3e62ee89874436b177a149c204297fa5eedb0c2c93474c660b1df317ebd733089c16d94930ffe4125cbdce0caa804bfff0a9db75a22e21be85dce840b2c4ecbb85da206859fe3)
(pk 8 30 0x35c41761087b00822779921a1ed29e10ab8276d9af8e11f12b683d7f443ac888de9f54ce33b7e50f2dbacc49fb20f7592b2c475f4ddb04def59824db61415ef3399c6f57f8dc82edef736cbdfea1efc84a0d0495c1375acc2cd30a7c62e3f16d8185ee5562f85b2eeec7b34dea573140dbf397b5f46c135e210f75d2fd6fc9d65f557bd1627e10c8585cbdb907b21a5c5f6978aaf5f313ffc3f139ffc7f5bc21379987359bacc84a0a21612b8825732d28d920aabf89def29b64c45ffaac8c3de97a2e5aee47eab4b0be30ad8df2157f4176c5f0c84ede78b9d3936d5f606eb38cdeff4fa4f334d3c12129ff7aac9c65363baf64e357f491ac74ddb2ba7212825595eb65052c1517198fd720f))))))
(br 158
(br 165
(br 135
(pk 6 20 0x11ce2ab733f0ffda43a711d6addea23c087ec44773beb0c2a0d52a1e0909a2ce2731396cc30153be508c5b826fff48e73ec9d6c5bd)
(br 119
(pk 9 36 0xfe6d12533deb42d81d9cc648c18b48487fca10d7c67331ed928d60de87f59fa280f9de5a3d9c466db3e5fc86d9bcefeb2d40b0c0fc11be9ff68ce4136fe8bc0dabe0948466f95edc707e7d679bc20ca2a449157e6ca682c7389110365b3bcfe0ab251dc0c5aeb4303191f767e3a83b8ce5d264d7e505f2b032d52bde75abee36308333d6d11d30ef7963711fc24329e0b4fcd7b3825d72445178fa8b8413160fc84123250ad616389c12914cef946b35e6f1fd56530490d24079b65b7d31ec866bd6bf24f45b08587d448bd228b3f3ae6dd9346745a4df28a8cca6a5219f586b43277643b1da303a2c9a71bd2081253f1dd7c4dc1d907eec2a199035ad22076707a660c5a08c54277bce559934da5e619dd28edb3f90c8bce8b4162d196709d1633055df2e81218ebd16f20ef799d6107ac865e091d55f19b0aad43cd394713e640d9bea524e180fc5b234498a8e931dd097ec70ca4eac86812adbc837a21b90ce6542e7)
(pk 9 41 0x5ede0b19db36e0857ad94f433886703a79773a07c251fa4c1b6ab22a44bf4ba94da61c86dfd6671d76dfc02c709c178caac75ed5ead6a14f9c41183b9bf2edfdb3f457e1ff4754af5eb1b782b7b4df5ac0e0d4ba84f5f3f260b01e35c0c19fa2f05e81934021c65d261eec94a5e43378a8741532ab2ac5ede9cb0306a7ad3033034fc94193a154fa247b7a9141697489d8df058f861bfe8e8fd43842d3d509c55697169d62b08765bd9b3b0361388353c4f82bd6382ff2833ac7352ad499d81f09d85a22aa138af5569163b10c4bcbf55a0834ccef05ade389afd64a49e1bf2edb1c0cd59567ea527af53e0beb76627dc21fbbcebd90483506b627d9ce3161bfe81ec2138fe486fa7b9c5a16fb464c65c1aa103d56bd7aa4ee462e65cd5a8592c0874329b1d6f2886d5fd3ddb6c8460906a0d72623f4140a99024f57db24563b140bb92d8224b21d0b39b6c3946d42c5559ccc8e62ac504aac041149208227e5b22ad0bc7e660aa05de0d7f39f5b82231abe458b0fe242f73939e110d89ce3796eec4171e60590984bc77560596e1e6af57cfdb3f43f5347)))
(br 171
(br 160
(pk 5 18 0x34475eb2cd140d85961b771ada1f19937ad1a44a3a9cb7533cae7c51678baf1947def)
(br 146
(pk 7 28 0xce5a4f2da08a6f2ed8256eddc8930e7e474948abd85fd60ff447aab0ea28598a2f6f6559d30c929e8bfada24f2397b0fcd72deb06b0d4a4f49330dec2daf048d3b3fd9b2dfde359562265f160770fc89bc4276399f7707114d5e3c69c4a4f09c166749fa810ead0ff494e660be6f771ac3d4bf843e392fcaf717846f299c1fe1f122205b0ff4f2922f647ff)
(br 111
(pk 7 28 0x4f32be35b79c82cf241b722219fce1646b0481c3f0a44c1587fe207a94d78f6048079d0b36c7e528bf5c6dbbe62ef66c70fc17ef58e6d79e2b9b736cebfa44ddb63c94588b3a64f3b39ebbe887d8a6fb7763ff83d49e3f2f3a6dfd2063d6ba08afffb9c11e64505629bf840b76d046b5c9e47e5a44d4c5ac239)
(br 181
(pk 7 26 0x5e0bfef37f9148dd5a3469eb8fe5589c55bb3f1dc5fd279a6763ca91229b4167d3f76d8e096109c1a8b2de4a6bb9cfa8b55e916e18f5fad139cd31fb483c27e8a980f96603e7bd63582c0e759d2ac4e7584a2c9ec217f3448c5a61917fc939b9e9c73a72db92cc3d5998ddb15)
(pk 9 34 0x2fc51d4990debd60d0bd8b2e00fd74eeddb5b9f87e2740a2c16476cef94da3ab368a9525161382f938ec13997c2a3ceb9d7026a6b9a79a7805d16ba0587d64f531cdea2f8356676b7d140a4968f49f84a773ae4f109d5ff11fc0f3c97e8fbde2c82d847559a8d1673855a1f628ea945e34f591b75ebb5ae55d7cc39132acea8fbde3a738558aa37af52867ab1cb5f7bd1f0a904e835ebc501b0b52979d6dbd13ac36cf5ef599a8e8fd851f44402bab1ff58507a3f13edc5feb4819e4271ed72af678ad617e516a705f30f644350360e09deaa31dabef5e6a0716956a35b2fddc23ea76eaddc5f227a25ef9059059e2f78f5eba21382b03b158522a53e4f12f6fb0fe827f8db8e984a3f30d3ae4e6b475ea562ae46b3389c445e439ff1d8c5350366fa365c5f0d53c5b4a3cc596f023ceb94cb72993cf905617ce84e52ad0f483a2db62803eec23459aa36d717e72c33acdf6ee0e17c674f1a969132ffa3c968fc54fa3b4f73883f6e723)))))
(br 177
(pk 9 29 0xe7d64d93f560b7f828b2743bf2a72739d8ccd724c110a35a2778be73623169688fcb4e733558c4e9cf641d820b199cebd62a78b65c394727c749f15c307798fd2e6bd56c32fced9cf10397ea561b0b75109be76dd1989c5a73a982a3f5b418b405a385968af5d94d050697b90d4eda22f39b751c0daac2502cfb7f4111ce8133f3ad4c3f0abac5b87b26b855b30641de986154913bc84f8bd1d66d701bd1e61acd92c975cd5b1cc3814e67ab337de22a5be286bc6827ccb775064b91c43e0eec8c7525858956c2b611f9a2dce3118d598429086ae502dd6c273b98c4d5257e23b9bc986f604fc9aa5599c40e3d96d6e6726ccdfe1fcfb1def17a2d85ae4718c9059de468e246fac2ad7d94901ef445ecc882cd747e639e921e7e103612d91c17a23479c0816589b2fe620709d682d221c8b4f6c718f6c5e77a2dae1d472db465c9140b5d3692e712e7e82f327)
(br 155
(pk 8 28 0x15f792149222b59afd68d2d0386a3a8d4bbac29d616b30a88e0d9ce10dc8765e156b8cda2b302a2244c7f6176d16f7a8f98357b5ae4d51abea541914c572d134d2220c2c8421671d0ecd9787b673e23ee9358a238aa6c07d3c359d33a8d1661d22457896cbcd36e84e832982a763a4530eb584e7b71ae15b60d65c42bb4899275d46444df7884274db1681b1d4df30e4578a363aa341a4886dced66ddab5ea84bf)
(br 180
(br 163
(pk 9 27 0x359736e4f31d6fa268990471f7d5ac89a3692fc886c0fa479d39a56a7202d1ce76e6601773ccc3b1cb69b3f01b27c8e17bca6896e4f8b47ba3e674cf6858be493261d8fba9cc0f17c9e61c8afa19db96d2711cd4c4f2c7af61f968cb75139cd4efb5fc3c709cc2cb51df43362452df232db1d22891a6c5a6a7284f4a09cb54eb19e48e9245d939866a33ded25a47eb97357f3b3ca45f9244f3db9f670c86b8f9a4d781e328d96c7e16675b8c79b5b93c673965fc472f8f9fa97074b6973f3b3e8e9dec390574e1fc8828f62f87e03d279b675b91c3f0b27a94a733a444363508cbbb1319877679e89baadeb27db23887bda3cf88e7b366dd5ed06674d8c63526d7213a9fe91f939ba99e6315b99d6c7d477902cfd23164e5168fbfc5f468b47e6661db9a32eb32dc168e2d1f991b3d64f2d49239e56b05a599f22cd64d922cf72df)
(pk 9 28 0x14e3cc129e8c2fe5854e9ca375c1112d8a39f764795339cd904914109d25ba91f654e799394a1e41642d153eb81f47d1a7dd9128ce1dc5fd5b0846b660d68ea36ca79b2760e3381dcd68ddc77d6210af694f2797364d9d7ab3ac0a42dd4133940d9beab16e28229b2f88b0a9cad6d2c52db727d5664058b38a8c35d147cc5a70d56c09839ae9a7db34688b68d3cb80eb4df558c9f94e58c46e094d0607fadc44966710e97d340e4e36798fcce9394f394af27ade6c410b279a895ed20e7af111d35a01b10b8e1310ce3f8dbc94e532798be90f244a7eb1ad84ce9bddd4ba06b72d0a02c8f82b24ae255a98fe13adcc4ce9113df66f44b40b4550fa2c0ed1faf98a777819a6416708e9ec363bb607daed934ca62fd2530fd0d783be8e9b0ad294139b35e4e01c29cf45e77f01b1699e7ffc377477ff3316dc35f5aac4baad7a51aab5beea1aad3cf89d24e4b9f9b297e62f885a2a55b9982123bb52a352e0981b37c769be6138be625a32abb9))
(pk 7 26 0x5e97e3a1da9f04a72eba31ac024539cef007998736b1c1233c95becb082c67139f54704eb8788b03a842763915123349d9a729d1cbd5b236f22d91e5c3a2a28ef5ba7391d3911ccc8d519a9e48b97d7))))))
(br 146
(br 159
(br 160
(pk 8 25 0x623a3363ca91d1402a358d1211f5ced54ffc3069be6dc23106aaafc950b91fc44f2d4ddb9b2a67f8ed39ebcdf79197fd705ddfb5d6314e838edbd22f70dff504c888e2dffa0cb7d88ffef0c3b1a53b1ffea09d7c7d6fd53fc59628328389a318abfba09126571c0d8891c8c5151ca74883912c36e533755513d64a9698bc8c52bed063ed71412d30e3ca4446fca888bb17cf)
(br 176
(pk 9 34 0xb408c175ae9be998737585d987155fd6e2d3188b2ca942d4530ef54f8b9f52c75fb8dedd47b2d81b51a4f09b5224b693bd4ca530ec55bfe45af0ff984a71b1ff4fb261330d7865876bf75504ad41537f826337e4966f46c8677b4ac687a4402f53b37b0b115224b3bda4e282eb3b5722e488b7f8fe2e0b219bd2e0bd2a48ed6ac6f762bac5bd2a718ff54a97c23b2f68e22483845e33286ce241ff4fabfa2c974e572d689388bd1632ec020b95249142e5319a2fd4ed3115b92a8a7ab7d63068b62ec3e1dfd5dc1128e44b1a5bf381b7d329e360be3a94772e7a999df84636c81e010595e0c4ba4a09b28e6eabbb298cc4a8f29c62d8bef19c04714a8045c955ac02b495ff79127875c2623ee0d823489d79e5260982b06abe0722271a3022bb90c1255384b8b61cf57b9e5b448a7dbab5abffd7b71489eb16b39ee8e3662e7262bdd05b20b013dfa51b4f3489e9538bc97efa33a55684b3183c16d698d255c17ffd188e7fa7c1dcf6c5948e56590a35bbaec7951a98bb8e2ecd3ae1ee8f0b1)
(pk 9 27 0x3dc31760ac6b46a730b7529be9bae3e0796eb47f257de518681b0e32a74fa3b0635cefeb78fa676d2dd7aa6c976ffa4d06d50fb1fc23b5ad9758eb7413008cca64706b5c9ae5013d735d5411ec94feafc7d7792cfb16a3388de741ab71bf48c7adba0e06b5fa2d6e51fd9b23b767c97254de9e779efb2d20d30eb9da6dd6dd2fc024d0b0d49ec4d040da7ce536b64b62da0e953969d79bac7d86975503916d2de15f4a3e5aecddf79a4ea0de71e553c160929a3e3198ff4fb4e5dca7118c7b63c70988b8ce27b4b1794b83af3b208c118bc2cb446af97ea94121ec86791a92ca62e33ef04e69c2533cc105c743aa7fa7d62ec18fa8bf5d06b74b94d8505b2078096c8d03107fc57f84c3602973c8d5864d19179dbe5136aad0f22e67495bb0beb7c1751abe4530f8bde3c979e3b24f2da9d2e0796aaa38ce078389e3df16ab4e5553039f72305c1e0ba3a5d067905a1ed7315dac6de316c96cec63ae6f0dff)))
(br 171
(br 115
(pk 8 29 0x1a2f7ac65f81eeea3581716ec9a964bd6617b885c8f8bbe28d5661ea98bbc191eda177dd5ef2f23e2ebf1abe559b442c8eaf7a4d206898b3ad1eb345d3906d78a77af44d8a3aacdefb19a217afdf268b7561c76dd512814693cb46b2557e330b22fb15ef1d5a35f19c670b23a8f6be8d7bdea3debf2f21e6a17d8eacb3256bf768518a3541a35ea164750ad71d599c5ef4440ed2512389291bf38f63cbcad12fcf917cab1477d671cf23c0b2f06cf78f58a879b4cf714b935aeaa2f6052f6f8973687a5eaaf7c7b79459cabadbcb9e7c911688d6444ac79c5d77a75a48d6fcec757c91671d094ebcf2220ee895984eab38bde171d57a0e04a8b4bb44c5cbf8cc16091abf39ef5f9ef4447537cfa7a45d9ca8277158ffc2f2d257e84ec7298cc9ebd2385fd6712b85c75f1)
(br 155
(pk 4 11 0x22fbd58293d1e8b09d22eb37c7a2f)
(br 103
(pk 8 25 0x25c294ac5cfeb557aa1fa2c3557e4b6ce9124db467c28b2454aaa3d52e143d978f9d9c8b6be9c8b8f29cf76736d5af402d3b394c2741238e990517fcc3ef029a3fef79136468f23697ab5ebf25b13e2cd40aaa29d5bad868f5e97c350385f3d09cdaa7710e522c1ebd0bd3923d621c3c8e13b23388fc89aacae0b1c4bf246f89f85075c1705a4a6d8445dd52295499247e4309d229b2295f17a70fc072288c8995cabc729e48be1743d9ca743c255a17a3d068ff58afc7aaef5d810ccffeab955517d3a5c7940d88f8544c6a226a6052f82ec38ab44c4e178940bd69138afc138924ace7fc533f1fd540e06d8e6d23e12ba449e7fb7549185937b556f985377a8f04f56ebf1)
(pk 8 39 0xc386fb3a3c298514e235068cfe233c905a5c2acd9e072da4c1aafaf556113d7ef2a8d4930e9147bc4e22ddfc08c6c65ef0bbfc338fe3abd38d38bd252ca4c1b843a474305c12fbcd9f98478e1558ca3cfc1a3575d50bfeb8791b0fd9c53c6d566bd0f21c103e35494ae904be7e11fa2888857e43938937e2912d92fd6a6052f82e3feb98a23cd20e0b4e61fcaddfe9727336570b8cf24867b9207635a7e58f5c3f1799cdb4da572323ef447ab0fe1eec4715c350f36a9586fc82c740f8246a69a488e6bab8e81f49efe57e6d2e3d9050c0f2d8729124ca8bf16490bd689c9e83))))
(br 153
(pk 8 25 0x7a8d5d935ef5394cc35ac226c6b3c8d6d30fda1e73cf4834a6f8ee3c0e308cca6ebd77bc0e3537dc5663ca78c88e3f20b0cbf53b5c7af23df8ab4c541a7ce9fe476b9c5a23d0fe7deb1a0b9667f84d7533651a1eebb11fe3b6cb6bc9a9feeb538eecc12175c989d68e5346dda6ba0c2edf1db0e9438acde53c2874b65c315dd38cdea37c5c2727988ee0d729b01ea635f72340e3d61d5)
(br 165
(pk 9 32 0x2485dca1e894da0c64120d3120e11d8b96b6f82ea63514c62b6ac11f3ee4a606d36a31d55f1a9888ea3ab9f18b392e4733498abc323d50c6c29b17b1c16d034481f459de74238d7ea24a69b33ec93e2da7c5e61aac5e5f85dc9345b623ac2673bc9f8b11e4b6526fa14811dd589d221126d9d5a1785488248ac33bd06c76c82c6681eb1046aab0558c1a77a2ceaaa7843518feab3eb0e8207aa877acdf61b7f5b2a4119d04472f03c436c2fa139d199b47791a4934b67e1d1d7f54abb73c12c0d254942064333e0cc39750cefe338efa51f40e9fafba1b7d319c5edfe0c5b9b606230485e83eb30cba886b49f32ec0cb3bde9b764d59865b4071e83bb0393146238b218bca64f3ee1d58da329351bdec953ec321ac617eff548789767cf04a48ecbd049ff907e64c199dd96a5c679b1904bad4a3ab140d9be8f94d8990d57e50df674b8246317025d68e1b2f5c31fc998a7dc35a17cf8502dc82e9b6162a8c170a4d1eaa8be069c957b572f5e326f81d8190c8ab191dd63aaa8f94e63298ea9bbd)
(br 180
(br 155
(pk 8 27 0xeee7de76ae9b59a95e2052fa8d550f6797e698154d22138e9de4d3392c9e13d0c435a4dc6cd36394c578b12b572e2fcbe924baa598ed2273f24b339a73c5f5cb44578b1be274bab23d705fab5b14d1d88bf2d55eb23d5f12e486beb0da95d79f7e70093c953b625da5f0383347d15523e5c33c702c7a7427a581d9c3a17ddad344dd4aebd58b6a614c631fd2ab9d7f167acc079242cb4757ef20d46ef883c458b51a448fa26c49153038feab84793ba7)
(pk 9 38 0x7e14b915c50feeebaddfe1d9f35cd4355b51aed35ebe05ec8ae8a30fe21deb766fe76b51c662d4f346540e759f47f493bcd35b99d85bf84e9b4abb04cbe610efd08d3613a54dda333b113e4fc7c5f07fa2e2af91359b742bc53b447377fa41926eefa4657599bb466880aeb44ce2f14736c78135b0fda4158ba93ea3629d1af5a5998f1ef12f85f34df4b6c363541ae586b32d8f87e925a25f8ffbb096ecc0cefbc3af5d1de29533969b46a8d2781e9a23b118776a3edd63a8d2dd8bda34a65c9fbf380ada4751a35ea1587cee208ec37616929351b7887ec36399cc36ba5c1311af5a36e893def03c462e67c768ed718c7a06de2ff17c9e3b2e22e7c15a3611ae4b65a71268bef16890d8cc8b07790d77e7c37a8edb44363af206c799f695f8f2c37bd0516c2473ec7a0c65a6a84f90f5d368f47dd81e1d7292eb64f4a97e335503d28143a5fab3c5be17ec8d46791ca695fb688786dd945d4e8ec87afdef5284c3b66558d1937c8e7582367971ac3f3303895792d03aa91caacf8605ab5cd38fc8be08cfc11696c8cc9e5b2d7faad551c34c31dd381b37c0e8f314b9aeeb3b41239dcf))
(pk 7 23 0x39769f0366f81d46cf5585eb5d8a597a8e3d68f8935ef03aa82c9e5b59a09ae5fab2af232d3af0d2e1e9b428e8c5463acf46c2e5b3f02188cccf5a13bac9e3145a5672c951b029257c5d554ac378af57e2982b89affe1d8ee0a39be075597e5b3f))))))
(br 178
(br 165
(pk 8 26 0x2c47a13aef4c8c26a32818c9867ad100983ad3a1d4f1a94e368da7a8d9bafca03872a1473261d15e0ebe9fea7d4635afa6c65ef2391f681b3d3a8d9e0b5772d994e59e7a3ed3e4a4961d630090df93f3ea6d110d4e9253e1311d3ec5d95461e7a8c6a8ffd6f8659ea37e48e8b3441a754c938af904d41105eb0563af781f1ddc81cdf7a9377afc80e174709c1ecda7bf3fd5529b79362380a8f726f519a94d0f4ed30e9c9de8b14c5d2a14d36673562209afca23e4a2868f0cd0fbdf541aa9e4619c9cb9a78116ceb3ac891e99a77329c2cae170d6e487b6804865cdb94f7a5cfe586ecdf03c74a662338316b4f9134e4a64559a498731472f)
(br 171
(pk 9 28 0xd52e75a54d5468f18dff5f6ea9223d6d9c17fad2af79a3378e58edc9b27f326ee4355cab87e270fcff350731cb64f759efd0bb0cd107e75f5f35e071ef5b985d1c878b9fa165ea8af47cae977e4d42c58e26054e0d5e3f5ae226be6db43e3ca0727bb34c2726d9c79813c48fcce6113e9051cfd2a17d028276971a915f525fe9b731720a064e102ebdfe971ffbdaed0f82e817e4bf388fdb4f11f99dd9cc9f366de465b82c2e01dd9f8235b26b994e0c238bd388a92f781d12298be4f6bb751a6631ddba27c4fb2b7a7892a75036477f84e0b2b93489c7c583a97a71af8f43fa30f547a2073465c2ff586a723ad0f4b49ed775a9d166f87704272d7f8d30fd724716e0c8d2304f74dd6c73af5deaec774ff47584f91bd47a60f87a471aced1af4eda5301f4ff106bae9a789788a0f61a4e6476394ebc2c81c88a4e099b502fcef79bef5351ea342d4bd7d168303e3325d6c5f2787ea66d25e04432d6f284455d4dbabfd1ceba706e88da53af93c166f8ea8f6ea13bdecffaff1e9b49060d028d3456bd4fa8ec349e1e75a057e204c647fd505bca47c8997dba9a3ef5daa711c2b1f978ecc85)
(br 179
(pk 0 0 0x0)
(br 187
(pk 5 23 0x1022f937c42fd9abef94e211be96a34654e8fbd56b1ea5c792f4fbfd9ea1)
(pk 9 36 0x2d6e859767a09871b01de5dea8b67b74f243094795b43d4f6b30ce986da09edc7e332727b443119351fa5cdf055beb8576eadc74bd1c31a1931efc34babe0b36822d14dadc6414be021b97fce939b5f94fad9a8ebf23416eabb5f4d81a4b0d87a0a5f0bf6edd7a8132be0a05f51e86ada8e688954e93eb9a34647d47e25e03d7ecf1d0b9b6a18111702c8d468d36d04654e9f49bfd423f1ab3cbfb30042d65a925dd76adc0be985036dd48ba330edd1f4146bd4812fb64bf1f8c88c40eb8bd9157691137c35d10d1d74a97bc56e13469ae7a7115f81b5a3e177f92e2f5f93e0e2fecc7e9367a8534cf50de88ebd23c7a15c2cbaccfccf88f424b0bfae78a5fde5f93409dec0817643c75cbf81a33de934f97eff51c69f9c9f478f58662bb5e2bd46c9ff79340d97ea3815a0965f812d51a361e112a14fa3e5c8ec31429f53fce2be237be3687c0b1c972f419ef824d2868dfe3468f5cd7bd16c6b64d47e1360b2ea349b5c46cd68588ce5ac72b89cd7d1365af0f5b81382ecc58c604b6345b6f20b866ae8e7fb5ef446b662e0c9cbd509911e62972f97bfe5eb45429f2d4ba397ab781419d0d)))))
(br 182
(br 106
(br 179
(pk 8 25 0x5dd1f8c95151eb0cfade61bac83447d26167049a44a0a987b7244f7d414b2b22f039bde29376d6ea14da550cfa1c83e6996eac89c4762410c51e8ee402daf041286a343ca10995962970685c2af250de8150b519862f1c9c474d2aa1788161a05dda193184e63b2156c66f0090c2e8e1d3ed9f80e3ccb97a43c2704f84c78cbfa311d4ade0092d05770e39b0090edfe80e7a565c7862b31bb90e3bb50d47ef04cd90d2dcbb4e98725e23854873e051d1798a54d9013f5a0a8163c52cf2979af591b25e14f7992b22f071afe2e3318e3f14f8bce95918d7e71033e21f3ecf1d09467bcf2b03374267e6e4f48ce744471838f50b33bb69b695568b74bd723a671aea338bcef05a7d2aa13f01d3ed73d0becc324bd65f447ddc7e92debda7)
(br 172
(pk 8 25 0x7a9bf6b27abe4d4b8e981c433c8d404f8ff25dc2a970ead9f0570c0b171bee249952f3396be93cc3820e5111acc31c63e65e7ec6239ac07eba81c35038bfd4cf31859ebcb43918d2a359d017637109c9f1719e848d4b85d04746b6180474da66f649b03a7f7403979c52a6ce1c9c1538b3c0e38a182b2a04e851ad738e08b44e0132f678ae949d86b9b70b69cc8b4b1a394e65bc5ad125b64bf314f8ead6a13f1becc37c6add1d4e516f3e749a5facca74ae1c688ff1d0927739422a4f11bebdbaaf93ea70726accc3a10ae791a37f5cbf0abd566e27188f2732389cedf59)
(br 109
(pk 8 20 0x1277af5ff18269768e9d336920145b3f650627eb883aca586769e31eb455933285b26a34a4edd035373c6ad7151270795971fd33c8c6a104ce9b293fbca113c23688abdebd16ecb5d466467047db3f598ce2d93bde3aaf6e319de4630e5ae4b2f3b6b1a48fcd36787b37de2ed87ebf1a8e87bd10f631979db93acd9c5a938d5baf161acd062fc2b945dacd24b18cbbbf2c2bd35c5589a4e77a84747e973b6174347)
(pk 9 27 0xf78bf5df909f8d265a718cd3a5c47d1dc62a950ad394fc645cb81f1370c0e3d055c6f23a67109c150d1afc7f427d1da5ea6709e2ccc9b38add9055ef5da07598f41a3a6138b52c86fa8c455ed2ab9b71ae8e323a69509d2ee32d4dc9c319d0d34fb2792d49d663d5f826f1d8ef400afc5a2b590cb78f219d392c2f470685ebba4e238cb796f899f42269f85a470e4bc13d6465868227d0bdef52fca31d30a875aee2411d3d112ce22516b5a4d4d97e0d6b8e5264d9685ccf42ac9f65476d056a486b54ce951ad167792c66271df2fc6564d7471a8ca540dc9c0365b89f0f83523ad152e9aee08d795364ad642530f8575c2fa36f1c6f47e7b6fa333f3030c8f5c56b2bad64e39735e54ac9f8df665670cf7de9f56ba13034d38c3cb590b0afc6f193df47ef1495f8f1156bb8d665fa95468c455d5bb822f5e4d5ad5ec8f8e4bc52f88bf7103eed3e1))))
(br 90
(pk 9 27 0xbf5eeeeb5b759e9f03671d1a78deb64a808ee8cde8b38f134f5537cb6924106c16d384dd879c7861787111bb1941b3cdf46cde87acd862a33a9b1fe8fc53b95641a9385f7fd16f1ecbf06b0c9637853c3c64ba599c71c3ff4dde4c861aec8c38de27618345edd78abd9161e5e9c78405a4dde8c30e14fc1bf77fa2a17beaa92d860d71bb0297b1bd866f80f2fc5e16e43ab906cfa54614da5c3b46357fe322b490c024b0058738dbc7a674f06a93a87eab23a2f068bd8361f8f7b6bcbf5eb64edba87a34022f61b4a4eac8345eec6b403d273bcd3528cd05aec33b7189c9e174d08650bb37a5c141a2ed7044ef11b378e8bb138b638dfcbb52c66c7e3d9169fe10492c11218f6017d326a3672af5460d3bd163f6ba9bb62f1dfe49e82b58a34f1a8f64b1eacd1635ede2f63a7cc3b67e9f4766bf8d275649a5a010b86a7104a7c667e3b0d0bdbc9f21f0b47)
(br 214
(pk 0 0 0x0)
(br 50
(pk 7 23 0x3f0a76b4ed82eb6b34e057a4605aea196bcaa5f9a70f1a871d3b0c2ec8df4d02817e8678d4c0b01028acd3cfdc9843f26d755a460d4a82d72d92ba89c1b05e06feb482aec024d53a789a631869ef66ce392792380aa12fd7ac337c2a0981983cbf6763a357a06c1517029941ec9856c16406ce9be3518c64a35b0bcfc165cbd4feb87eed7336473cb1)
(br 82
(pk 9 27 0x4a93c15a7d92f6ee5f8d47e3d59bb09c4f0d16d6402a102ab6e4fa0d1749d7a01fb202667e31b2b64e69b4afc652c946ecb6339f88a271de38672ffec585f8576542325b1ea68743d154196daee309d664f97b1f775eb138d4c9f37417620169d918d663d254bc824fadac8fc6cb19385e272daf58fef12efb3e76dfda51a6eafc2fcbe9c647e3382cb6179385ee50becd86140bdae728d4e71519054340ff146acd863ca4d7bc8a9397eac94f7a0b84de538d7fa190a71e1c582efae5015c786328d7aad364a772c9c17b5e9cfc08f465cd96bd5308939fd39c65aedb2332f5028b8bbdc9593de7fae53cb8950a93c3c350a9773954eaca7b79161a38ccec3c8ce506d08d7459af1a8ff1a84e35aab7adf07568155aa16e835271d2ff08b405164aab34eb922f1c7e37a2c5c379688c1a171fb757ab9821af0a84e832da2d88fc955afa5353ec82c1b)
(pk 7 20 0x4138911172da9d8e923bf13c62c769e789ec237c5efdd6eea30f60b4590f8969068c96cd9932a4ab5d054e4793817ddebacf9c73ebca6cb15c94c6274c3acd864f649444cabe99ca4b47d66c3155da140b4a83623ab27382a9cbf5e94f08ddc0dabaa721296ddb30ec778c924ec584bc9389cde6b))))))
(br 194
(br 164
(pk 9 25 0x3313c67915f3c5675ebe5f8b47f0d18f30d9e30d15dc4e3f5e077d478c852b23d78fd88297e09ad9b0134d298670af2471725ce6e34e3c5881c0a1a09b0c7e742feb2323a0a7a53d980ee3aa2d91e05895c33078fe3dad60976c9b91367e9f51d24eb4b34df94159a04b6a73acc4fcacbc8d92d5f9ca7903b7f481be8d4b6d119551fd242e3f5399e9269be81d26d15543c9682792dab2a71f83d66cf2705033fa493ce36efcc2a4407fa5f814c82b54175359803863a1a91e049385525f4f41e851fdac83736e0745d1ce3193955587f45b270b57e72aaf58a663021949c7503462bbbc1d05eb61f3394c86818207f0ecdad26d6cafd6350b98acc9a92533f17e76d04b60bb2007faffbd64d76caa2e65ea4338883b8f5c6afbd42376e4c97ac93d246b7e48e81a7377193777188e7586a32b34eb43d1738d5c0162412bbbc6cad068e8263540b38b4fc55a70cf1926146ac323a59fa11e064f31366522ac95d6e3505b9f7)
(br 172
(br 159
(pk 9 25 0xb63527a498a6df91dfd19b64098051a281cb882463b07357b8f39e17be5a4d0f8bf7497d12699e0eecabeeeb22784fcf79687deeddaaf375a1f2eec0c9a93646d16bbf26ca78681746cbab24d7e5ea925675ccdb436fd1da7db8c4f2acc9ccf1bee2b464d7197b8ebd7a441d79dacbb22e48ed34aceeb44226665c325e7ba2d2205c1369de9b10fe9d6df16a992c2f3b1dfd9273338becd384d6b94eef981e73797d3109b635737f259ac779e3cb49d81c2e878166b2b968d4c5ee320d9257c0ef70682635681e1f0bedc5b96a1b3cdf1906ad8f5eae5a6f8c83624629d7f4a6333bd794c47f04adcb42ebba385eafbd7cb9ce710471f0be940fb1409eb8db9e89d949981a682b00f978260ad1f26b754993c6df7d10e25fba4451a1642f3a2275c233b2799c340cf5f3ce72d53a3591a3e4d4aa4ccfd16fab217b43e713515)
(br 153
(pk 7 21 0x1d625ae40fcdd66da739d1f193ace80e3b86c3b1eec3df70e9364e8d0f493d7f5c323774e8da523ed77581d1e4d196794dee8d209d471267adf2cd1a598ea951ad13d151e4da71479ceb303d72a57e704c2a8d35)
(br 165
(pk 8 25 0x3af65eafc940cf92b94c2f62b98b36d273bd0f02a9aeb0b39512534139fe7303b90bbd51c5a1a01aaef53d581e7a385c9e934ab69b24727fd1b32ef53f1021543f982bb2759fd3acceb0bf65167790c12fca0a3ef53e4e815a4c132399181ad14e3ac0e5c9a6c84c545e24fb2f924e1ab95981343cb665ea53c140b38d93f38774ba9ca745aa66d57d022d3f16998057239426119132d8345a656682f5351039e174a82b38acd26fa3f1a8cc9)
(br 189
(pk 5 15 0x98cb7776fa076eafa68d498cd2768bd54ecf)
(br 180
(pk 9 31 0x334bdc8d415b750685a396c45ab857e6af66b34cc5d94c7e3d1fc979101fe8f95a5ccd82a359525cec15a5796d234e1ce2dea3f1ec7f47538d5ce1ac3cb2e73b75eb1a1f09be96d2f5d4238d5d81f2b823f50f72b6e1e91bb7bf74f575834e8c0c6a35ec8f52e5aaea7c9918f774dd7f7b12ed0f85b7519a48cb673abfabe7337f578b03d1cbf8f847ddd16924d62607d2afa5a8fa9d040ed98d364ddc747ae22afa6c663f975382ab43f8247fa82a1a4dd10e72e5bb2151abd5ba23eeb270e78b5babf8d64b64683278fce3ddb940d251f4b20e47b3b22635a5d1f4b235281b44255ca4f17cc1ad1c02eb411d4bbc85bd70f1e54ce67f2de445bad9b0ce9cd311f4b23d7a82af27789b2e8d1f3720d29924d51ce7a4b75a49177795b6e97e160e40f3bdd64b2da6cd362312dcf72b020694e0e2b8ee894e154bf91f3b6ebc8e7811022ad0f9a9fbd8f4cc79b92047e9031ed6e07ad9af272051315e2d9c3f539699)
(pk 7 21 0x1ce4e1feb835578168a948d6bb773d919ce5b571eda29749db28e7e53c6d11d91cbbb25c7e0e237f39dc10ce7e15529dad19eec478102e25271e489cbd7524ccf1524e77ae53311af79054ed91846971a9ec9bf792f06813d0fcc8956c839d))))))
(br 212
(pk 0 0 0x0)
(br 180
(br 92
(pk 9 31 0xf9974781d3682f52994a15b5887f88b7759bd4e6ebc537133dca0ac7cb79b4187e9756ea8f81f29a093d4a645a03d1c26a3f70575cd79133daea7d249b90dbb2f226a3697551b4a54f26d1f4dd56e792d36d2eb3cecbd591b5f0ce35f89647f9fba2d7b86b3ded37de19fdd4eeb6193c96922d0d5bb75ead73d1a87ec32393d0671fd4a834e9818f22af509a04f5c5764d9697117a9b78c751b0365d721d6bca81abf12e2bee1341a57368aa55257253128268ae79911c47973f015f18552536b6711358b364cf51ee9680f93d24ae732ba3825fa9733c262a04c153dca88fef1bbaf4a9b599360a9ad6ce6eb009a69271c5c182a0abf326e41188fba9547c79566f7a24a09e4611d4e2a4b8696a6cfceddb9ae0d759e81c9b295cd4e2aa303e72a0fdc7975b8ce8f26cd3afc6aec7604d1cae9f31de922ee454a68e459a822a54d936795b2de0c79879667a917bc0e41aa36ea8e9bf71d3dd7e9581)
(pk 9 30 0x1275db2159662def3b03c0277be9a68235e2c6b76cd9115dec18c57a2a8e59dd571fc3315f3c6b2a71afc9508eae93a2d4fba7e3a4a8ffdce65795e6cb98cf155b27bb7226781fa6eea5d46e22b48cf903cb2c3ef74a87be7d61fb3cc9d677b1c6fa8fa346a322a3f7ba5d5c3beb03cabde4b39e3ab412bfda8b2c9bb5ecebcbf9d68987235f5fc5b3fa482a5acfd223f81c45d11ab2fe44d69182af96bbdc640257950c7ad4e5dd691872aeaaf63fa5fc332596c6a5a6f6afb755d523ebc95ed876cef2b91c6454bf6b8055fdf5223f9a63f3b965ebf98ae957be1f3995fde7a7b87a3b87edc758af2cf18eadc9e8134c795f89a7f1fa9d4c7b4bf196bb9bb6b7344ef7ee44cf56314f2ac3e5b71103dee3fadcd7b9c88ddd951a3c7f25f0fd7c1ab75d872451ecd795c62665a97f16d4c3fc59ae9ace1d8fdd65af72bef968872571db12e4d454d10a9d3dfd42d3f51b2306b0ccd043dfc76ea74a94e7e1fa6eb8a776bf1eeb5babd505bb2714fa4e69e624d1ac1a0122dcc1103c027792c6a825b22e9c131fc9c660087697ea743d68632a4bfd4b25749c7cf5b752ffdc3f53d91695ca6f71cfd6953149d4e3ad7819b))
(br 165
(pk 8 30 0x2393d6b01ab5047417e349c9a9295e163595c3edacf7ad16758166bd63aea011fc794d146df2acf58347e570b82569c6fa088fc88825051c777223c90553799cdbd9b2175b8fe5449e65aeb37b4a8f9c473f4185c3db93ae4e97f24bac16664a8e6ef67b620fd4664d91fbf2831561934ebac83f76830773bd16c4d0f71c9924cce62e4f2182eb61ea39cc75e18541e5b19825c6f7a4ada73e8d92385817f464c566834a804120de6450f55e590eb8d16964dec9a0d5311c04d2ca2f9aba8d6eb5ba8c55045a57e3298f2a0ebe16ca81dfa6cf191d6f58d69138d5f06a980eff608fbb25b23a79d61fd7c1de9caf8fcc51677a0c9c67b94187f11ee49e95e93a9d22951add6171202c2e62534781)
(pk 9 31 0x75e182a7a0b45573860a9ea3d86ce5af8ed1b8182adf186f2da0aa382b542b9afb28de192c7a3f412d939ae2349b59a7095f56e92d119912089f59f7823b5e2d2a62c349a364b418aa5d0257cf68cea8afae3cb3ee8ae673193a094c675a3d1ae8346c559292d265333a0586a30360ac9d2a7941878ce23eb9f879f6c88a07a2321a49c0d791ea9d7e07033f3497112eef5e0122eeaeb19ebda24b61644e1f0f6ebb59f2d1117cc66f5e82d17d7bcb6eb0b916be00b0fa35c44d946cb717ba45917bae65aeb570ef74ded5f5501ed66fa8ce7ebc87f5b88a38d96bbd52ea11a59dd4c9ed37417136e7b4e60b0f2abbb02fde012d66ebcd5ff5e7bdbeebb18dd237ed1b5f6bd8c91d87d6f16eb4a948cce3d7c59be7c81c9e677b56e95e8fbd5d7125a1dc4f39bb3756dd692f5e459900c881a09b88a1e6779565f9458f2b496e5443e6f612be833955702aa336a1e4f6b8f75f1accfba0e91b7d5d2a4f3b03bdb5ec4595e56644afb4f302b2ceea6cc90b8af6aedd690cf5c2eeb473752ae6658f1862073a46f7a2c75b103bde1deb230cc362074b21dc076d5b867753651b3698bbe33a1db3))))))
(br 114
(pk 9 32 0x1be4743dba8505717c2e8b3d5457c3f0a23069052ca7d91d1e51c6a04f5c9b2f96bb2364781192f01426f6b3d2e128d5da3465662f8b4151c916f834bc7d538c81f21aab67475c2f83c6bbcc0aee0535d6615557759028f4df178fe3ca07aa8c935bc3b6f55566946f1cf23e258c1abc81ce5599bc2ab23bcf7115eded1a979be8c0fcbcb51f1a8f4282b4e0ac3df285903acd26f5678a1f3aaa6ea0fc232796a2bcbfda17a3ee9185fae052f87b22aea6dbb1d9d40767c480b2f71b5835791fa5df64e07e2a3bfaf25f3ad498cbd479d70be4e55738af06810115976d77b4de327ca5c5f63a8d570c6f1dc127a04d32464969f2f5254beb581b1de7de8d7539be0736936cec317b4b81f6c9af03c6647e348a012797ceb4a75914dde3cc89ce69a48f5f68411ccd27573b1915c2a8917d9e0593ec96c9e1e59d692e2f83d36195316fd1e6054259a4e777a6c8155d8e19055a5b298ea948e4facb1)
(br 98
(pk 8 29 0xa8f93d36d2e3276aa57cce71528f77471924689c6a1d87e2a95495acf24309f5d366703d063b6d4b851ae8ea6369bfebc3d3a57b03fc43cd66cc05a118c9c649a8b3e5ef35c169b3958aedba97408beab864ba351b0aa0ca7bb8dffa38b3ceccfacacde232de59a84de6d8365ad1bd16c9c5e28e0a97cd16d33ff2fa23b940f47c68a06bf2eb308e2a06df4d4067bf8f9d1d2fae6cfd3f7a8079f8beb40a0d598540af272a8d05f47ed95b07975c15bb4a368f2b94d8f489a54271f96a5c56a815bb8602be2791e9cedd4158fb0cb4140a3c8aa6dae5aafb8a9774dd6556b226226dd6eac26745889f8ad60d55b48d46ecd736588fe4e2a97dae643e7772bd9f29519788ff4516aa0d3a1fbc4df6f2f)
(pk 8 32 0x13d39e4160765fd6b2265e37e5cdd81113c6919b6323a82b5949c740ade254343ab7de87bef1d8bd6bcf19e7957a6740ab2623d1d4270c3e78a913c7344c38e4ddea23222ab38fd2702d3bc47992fa4b217c9ce19b5536b751659850374495cf3c6d6df0f71c2f89c17d364d76da496c25b539131f8aa94f17617e34b47702a31d379bb9eaea472fdd48168b3dea977bd5f7af05038f488a9489ab2c35ebe46ec89e56b51a5d8e3202a795ed52a077546474b9bcbc77770bef13c4563e0537cf9711882d7165fc79475270565f36937abdea55659e4db7acd6b06cbd556e8b9ae5ca9c16b2473ca05559e3a76c7a1)))))))))
(br 162
(br 146
(br 159
(br 182
(pk 9 25 0x13b1c35ec79bfab737b18c8e74cd3b4b1df607d1b294819113bd768e98fb3639c27d4bf9365ec9b00b6486d27e7b731239cabd5d445de5291b1d7691130e2e416385d6ec27f1d82e8e8958df9cc58ed261cc74311f640f67f3ecee6cc38b8bd8bd63a726cdecd9fce2f76fe20268e0bd3cf92629e37094c020b6c93d2ea3b476ba5c474696b137c6bd8fe26bfe716a1a7ed609d6b34df402520b35e17791e4c74518efb23b48c8f512929b5278e1a758c4d8b808a5f1444472bd9e5d8f51b3e52a19f6790e4d7a9536d261c47456165fc88b1d131678db8c5170b0913e5e1788ba7f5fef5a8122306427c43b9f0becaed22f1d844f1e9d7a9cedb2dded6072437d84bc987f388b436202639556b9bcecf2a7694d9f6ebc1a97259beddc656a2f13827066c6c34e74f99363b4329bebf393cf2632b)
(br 180
(pk 7 23 0x3ba761be847d6ef08f4ebd162955ef73c7ded1cfbb986946473cb934c406c3409cacdd791def2abe1f6a9e5ba81e6226f326d7e8b19d7c7bd4b5fbd31ca79de5c73de8da95ebd3b4da3d619f2de55e98c989d309cde4e53b1ad2e8b0da4d7d3b1af1f747a6f8fe6f7ae9f)
(pk 9 38 0x9f30fde6d68816a3896c53ca24b4efc8b65210341d275e120b3373e5729f093e219b73e0bbca45841df97ca8b10fb7509222af9d7a6fe9aed02ca3e9f3deb3af1c738fa47770fe2730e26e372b3941cf4e5e5219b576859557bc11ced3af3d0f5e4e55e957c4fa69fc501e5661d176b767bc5b3e0223e739f765a534ad8e079f264329e26a3e06d4a6f9ca7c81efa63e7deaa32de01de7c1d540db770bb1cded5f3e46f72a947537c665c4af3a4d4fb10257e1f284dd91f7ca11a4d2e1e84d16794acc398b0daf475b5a95ea8d789be6f632848dd0d8f281e7cabe07dd2d61d615da8af37be56ee099cadd76693297198e98d68b37bd71498568274f23f4e013de539ce5d3911bd6a9f714c50254bc8daa72999225a268e1303ddd3e62c7c098596495ef6ee8db44230711fc3365e8b799923ee51e44eece6f15e9a453e4f75b794dedf57e57d8a6dbd4275b95d165e564948a910e53e3a81b26f1ce54d1cceb077606cda533c97e4f9580ed2a4a9348a56530e4d7a2c9ee69b4ba354af537b47cb49a5711f0b11bb98af42edd4f18d867d61648b8e72a7cdfd7b510c077593c52bd625f8a4c9ca615330abe32b4071c9353e619b05c26d4437c9cc9e7f39d2b0d)))
(br 119
(br 171
(pk 8 26 0x14c17738d8178b44b7f1fb0a6cdffdca41707d8e7f94cf60b91d8e3f01fc31a1c9e451825a84dabe23d05223cc24193b7fe1fa7d2378649f6951ad17ca3276b3067e8568af04c9a0a5209c20ba99feb561a3c15127652d2794583ebb4f5af9871cf08e7579ccf565987ffc409373d71c255daafa3524f28b479870e6c63a1a55f170906ea641144fe077d1077f17238aaa2fa82c37a5f67d5384098f15425873c8fb77b3c96beac607d050fc44f697d8fcb586df474f2d3208eac6fb8e1ec90e71473fa27058c8b8608fb5fc7b52d426699720a1a34f7532be9a5ab98eaae59cdf61445619b87efb1e732bf04137658d1acb3dea8e753b31ead159bc554faecf4f6417d7379eb)
(br 175
(pk 7 23 0x1fff644c41d2c3194696aaacc13258248d5139c862227faac6f3279e4092ce6fef031819f944f2fa25f30951ad11923ec32e4712c2761c68bb913ee3cbd3e30359847579448e17a7eb27e20c4a903d8669a35264f1156954c3a4ecb45a0ffa0efee3a198e5ae70bde4fa3de0cf90c432f259485f8e39eaf30871b448fcb587ecf6def59848a2ed4baa9f17)
(br 179
(br 180
(pk 8 21 0x51f6bfc110e5f55edf60971d2067384e6472587cbf3c95f0e9f8887f6c3e9f49e62894ac5f16e9226b23ebf1462c9692739221c9358effe6afa7f579255478eef55ba78c7c6b11acc52aa8d92c26fca5c09d7b459818e40b270abe73c739cf3630f3f71e7d0a58e3748c78c7966bef747c148f739fa498ebf225e43f64609a948e5f9e7ecc74790d4ac8c3934d24f2374b1af5a63f30113f2934cb64b6382b4e1eb04b37e645b9)
(pk 9 33 0x25a1e2d84bdddb57b1745a594af116965ec4b22bdec09b3399f3a188babc8225399effb114f9c454b34e6c452d3c8f4d323a40cfc3cfd85d2c8fe487f9105b4d9ef6afe12b4ef294b23e74948b5e1af83d612d4a48fcf782bd34def47bfc8b6305d366b9f18d8e69258dd963a68da49a7af0809b93cbb635a2cd7c4873f6807095ca3d7a5b493c9cff63d16a28d68934ddb9f1c846f0bfc393bf157275e38d68b2285d25127b1d67e5a914d987138dfc242ee966bc5d1eb584325c81a246e22c0d7ce6bd87c6359aed8b024fc027dea2ea3e7fb0b8b5af124b363d488969b35e9da516e94923cd6b0e709f78e05fecd62925c487e271a52dcde441e652c56e8f42745abd92073e1ca456b22936f751209ac3d739871cd28641b923f967947d8c0930eb322ae42e8b39c276064308b6b6f281c967ac3e9f3d845bdfe98bbe4611b652d8e3f44839c2828e1ec65bfa9473dd32d0f609a5f98b544861fe939fd9f6f3d754c2c51ec92397330e43137f9191393787c13fd98ac7eb39cf89261c0c6636fb75ae62413889c7eb3af985d72935f349a4671eafd))
(pk 8 27 0x6062953448bcd35fa484eeb6386f84d9faf51257ef727e4c53f951b4a16bacebdbabf97479f493ef6b1eeb6081ca50bdcc285624c3707fb991f28b7035fbad052426b320bc9ea61cb57c476397e123745091acc136191fb557facc7c3e5cb991d15e8d04da7c4cbfb2941c7d83dacb5c585c62b0a35a4dad110fa6f2c253e5aa7fde759e861f7b9afdf604a682b239e33ec3e2f09d6bff3ee3c4b93d6afb7d61a4c099ff76963bd51eff45826c0cc80383e3603f26f50f288d1649e19847b2f3c7e99e27ce03dac1339d7cc3ef0bdf78e8f7fa5d5))))
(br 115
(br 171
(pk 7 25 0x3ebadd93df9c1648f331af5c4d8d0feccfb5a26f6c8f8b0ec86972936c7be85875eb38227730b8e8da5efbea96aeb9588f75acc167583b9bb1d55cb1d9d7f4296aeb17cb5ae0b1b85f0aa65991f299bd82bedaafc17bc51fd8eaad72bf1e3a82fec17f44849a6fa92eda2c7a6bda5630245dcc27ff)
(br 175
(pk 7 17 0x3984e5eaa964f12d6becc0c5e07a4d2e253112cd3ccc75c13fd3e545a385c7dffa3e6b23cb3fb05ffc7a55dfcda0a6066e6071231f7fe0b76b9a34241710c257e95a7c3ca03cf84f4a1b1c3f61cc76bd1a05cf9a07f9cdb1e1eb0d2e8d4f85377554ba24a52b17998a5f4ae05e60f2fc53664af62bdeb)
(br 189
(pk 7 24 0x7e978ab5aac116b8a472f9af48a5d5dbb80247294b8bfd62b850ebd8a37822da18a42c821252085fb7318f045cc4eb02c285d81b0d2ef13129448fe7c0930e41eb95bb0bc3b23c11be2a353e95b2d1e6207a369336a5fd4665316d7e4f)
(pk 9 30 0x24e3c795cda9f2fdcdbabb4ebd1f03ad49a73ff178b96d0a17107acc7c78ffad263c1eb34c5ec6314ab9f7221bc91b6074f894eb1fd0f1fd8ddb31e2cc6f9c58c27cc027f68b8244ab8c38e5ccc44e959d69145b9a18fa36e0f592dcceb50d916f7b00a49a44e1bdda48839cc7f411b91d0d2b116ae4b73311cbfcf9ceb2bad05213e391d632d896917913789b60ac54f98a56e63ca8b10d5daf003c2bd1d048386014b94f58af16b91fdfe7598f17cc2c2eec04fecae17314acded2063e735e8fa440ecb4f829acfc91d2526d5e3167c0eaab53ca8f17d2e5773690481c7fd912ae62c7dd907771f6ec166e1fb1ffcc575e15dde923d1f0a05fe34577d9aea58e8b0580fa5ff541ba7caf8b2b237984ce60b9631ddb0e5161ffdb2df9e3d1a9f34f34acbfaf87ce07cda9f170481ec91df65703e5b4109907f2416c9f3807bb70c83ccb4eb30f2b1b71ddefe1bb0c8eff6594872afa1e4189198b57ef1734adaf03c0aa612083f65e1711f2f572af30bd6814128f7f81c8ffb312385c3f9af14c741920a6255febb468bf5323d6b1bbfc6b199481b3693db2fa2f4497f3fef))))
(br 111
(br 171
(pk 8 23 0x6b85c094330fae35cfd4c09c3e06837e26bc5b0bbdbd5f92794ae9a24f2b1c537fa221f914b661d16f5af6788c2aec3e7e39d156e5b0410fa3fe37682e1635d555f174582c1505123761fb1dec15ae982c838798ff22afd7184f6aa08dfc4160a7b2a9d1aeabccb5f691faea51148d1176c7a89035140d763d98703d8a531c85b762f8e90c395dbf437314ae83851662a905d3cc2e6392d39858efed6724ff1ba3e3d6284a7f87fcc168b39da84cac3d209dfd04d7a8f934752ada87a03bb37b57d6a523c511f629e986d55f03837c45b1a154f70eb876a23f8f10443f1e6e55b32943df7009f9c223f02f146f2b3ea3e47d7d7685eb)
(br 179
(br 97
(pk 7 31 0x4781c23094ef05823182457d2ff6818ddea410b628a6dc869f43ddb2dc6e574fad107b6c705e60123e2cc4523faabcc4aec3e5dd89b1d6e2e1e2b5f5bde1706a492cc4eb37528b3d8252937fd2ed977458eb2292ceeeb71e58339148543cc42f84c261ebfa314e6e7f14f82cc3a3cc7f201109ddc1aff0495124e6dc1661d172b)
(br 207
(pk 7 25 0x6fe0d5b0b62631a7287bf25768bd4254917c21c597b65cce6c76ceb8e7eb3ad885143d23c45c01e67b0fe495b2819d7b7f095ae72b45ead976c12ab897cc02fcfd035d645c94faa9f765bf839d71b8247b8916c4b0be8af575fd743649d70480e1a6ff540753845bfd149fd16fb1afe72b)
(br 240
(pk 8 22 0x41aadfc0aef39caed2d761f02ee4e6c44b27387e816c78b31fb6173ec5e3fabdf89d75f0131674c6583b1c447fc151657cbcfffb4161c17013ccb65739ddb0ba2c0286d2c2b45117a3e0b7dae5ae090fffe0a759b9ff7ac28b893ec0930f6ee637959ee9608e75aafa72572d9ce2d7a2bdc9d6167feee610a22fef5cb961c57758eb5cef51041095b724b61c51e2860a2e610e42ffb1ec96eb8935d8896731c84aaf61fd89b0f5b67e831db817cc1a62fb1bcad77)
(pk 8 27 0x531ef5e0ad76c9ce512b8f4ef69449a7acc43ffd0feebb727c2f7f7fe5add66e7d85cae3dbb6faf5fcc1bdb86fd63f978b70dfedcd2c376289959cd24391d17a56c5fd8aeb2b804c4ef6bbe8f9da5af39824eb8f0b95c3f8942c6baa9e835f6731ca2ceb812305e2bcc92fbdfeaf9ef3df1f7a0fe7b8a21b9da8e557dfe5e6100584bdebfa7dbbe271c2db94ad5ecae9644bfa44c584b4375804ebc7b0545bea5969e63e718d84c2e724b90b6fe6177c109755bab530e1ec5cfb097e96aae5ae145798f8a04cacbd62bfc2c144d49312732b3d249ef0d7fcf9cc3dc705a7d2b30e7b72c14c4071e9b9af87ac375b86bd175fc737757ffd84bd7942f7d85d84c57ae6b5f1))))
(pk 7 21 0x69314b5e92294826968d39978b74b5a736be896b7fcad3e52b453efc82bfa63d95fded0f9b41461aaff4f6c89f077fe464acbe6273d24fe18685a860593db23d92cef63b2df5af0f0dc7fa43fc261d03186cf53f5421969fb1d4ae63da56a429ab7a63d622bde07bd4a5f4cbd0568621b1292ef5b3)))
(br 121
(pk 0 0 0x0)
(br 171
(pk 9 33 0x9e822fa3c2ec736addf7e20ae6138414f228eb4e163bd586692f91a155f14a9864dc289bc7806e085601e246f6e29878ba6a4fcf15ff59fe27eaff787bf596b562a3c57aa452901c04b55f9f9c464d39fad36ff7bc0ffd6f5ff5ccb54326a3dfe37f1013ebfb0dd365739dfe820b58d870179868c39d66e8f7fb0b9e90dca55afd13a2c4557dfe12aed7dbf3a3c14c38b803cffd6b757c6e26f8a6dfe7eb411178bec93c317c5d4da51a7361b4b0f9871d826fe7e8b0911a0b57fea363ee13697eafa3dfe0d4f1fc91d6aad2d5e53c2ff47a72afeb86397e32165a2f534dae3f2bfd65828f58a097d98a5ad7d6317b051ec6f6e8f8d7f302e1743609f58628dd1fd60a8fbde35f5f736bfd34ca5db257e3bedfeb1834122dc97e5a50d163af14db2f2abe39624fab675ebb4ac60930e0d45a4bf243820b0ba6dd87629577b98765ad449ee16b1834a68b7dadd243d0f71d5a86927ba2a456e0e2f2a69397353d668fe70feda3700b03c256306b45e2fa3f80504a4d357d6839e661d164527adffe56b3)
(pk 8 24 0x690d62a789ee6962790ed6d5e128fc5f839e673ff69313edac0ddfc454b139f61bbdedd630585d87097f9c0e6fea4a8682892818fd15e975468ccf87f47ab8af2b0effc57293d093e525d3d26aa2f6c97e9f0786ed2f70e4860eddd1f045f63f34c96452ddb7f4ef673887cc1785915cc96698fe564f8171fb19056e4335e125ad2b3e83caf0fc820f39ca31e695222b116bf7bd61eb)))))))
(br 106
(br 136
(br 119
(pk 9 37 0x38c459bbfc14a52cba3dbe96a08fb4b7f8f42c3ff6d369147c411bbdcef36948291d2c5e9b2e8f6fae33202d1e4940c377c84718d63358dc1587d5d4b5228f9242f640bb5966d9c731ca1374eeff095b27e6b841471f38c7a40fb1ea803fc52277a4dd3107fe777bb7f00faaf7a13f1428e868b0dff5e44de77bc48eff5d2a8e47cb66be14d5fb0d354de1c8f7fcd929766d508f1ff377b4ef7bcd943966465acf4292e9be323415193b03b9f2b5d523947fdc67f83927af81c9efb437cb3770a57e4a5849ae3effcedea6fa3e97f947566bb5547dffaad7df43d23f18120e9f013547e132abb7e77ca8d59846971b8188bd4a25bfec76ee6fa3e12b7f7d71a2bd5f03a7cda4d7bf891fcb17e889f687c147a3f4b5086e0ec717ee85ec77a9348985907bdd4f477ae3a8ef7542137dae349095f5a2dd378ea32f10f67a0e1ee7c0747caebf66f7b8bd25ba141ea363eafa85bacb0fcbd3f630f6fb91eb)
(br 111
(pk 8 29 0x3650c0ef57b9ef54636fe4b49e0a5dc6878fd24ef02a6f259debb48bbb204d5490578c0ac1d03367dc3338f655d4ee1e3b3fb702bfe2cd91727c0f7420ef12867d48d5d51f1fcaebfe7fa5cfd3bf6c3d5712c9f370b0a17fabec3aa6f7bc7a0a9212129578cafa5a7c16a49e218fec34976c1dc8186859b86ed355e7fde98f1376f604dfea473e21f4918255433af82f5d4279d49df9416c886ec168d073d78e433509ec82a1bb477c67fae9ac9f25887c6b483f429aa8d692d4b8dbaeed882bcffb5eb8a942143b6078233f10b9f8bb24678f182f15f84c2413fdd93db245c95579170f7d30a9258133f2d2e90c88b48fe90357f5ba7cafe2fb57cbc766eb8e843f3d4682a7c5aba2f7d2a87e15b72905e14a47578b753efcff70483ae4f3161eb)
(pk 8 36 0xcb8f8fd273bd221981e77a465c9658d27615d086155bc61feb8be718f50c614ed841c7537de2f7a7d6345ad17b5c2b6e8d151959b0d0f7a9de3a014ee0737a768461efb9b516f79a64d21a5d277e466a1c70fcf7ad5adf6d7ff12745a1e647e3371c93081e6d218fedd69494f92f594f13c5d7dad68bc527371c63df587bb7163eb6f34c863afb25a484a759bdc6b725ad1bbfd485f27bed88d60dd8e2a7d5a87a44c301293171ec9b229e309)))
(br 161
(pk 8 28 0x36b1c020755eb03d376f5d05a1ebe7612eeb93089d81fd2787687a6b8a5eb4b8cf45052b03c1a4f01ed5bc3b54fb72866381d7ce1da3a8d8bd81834124fd277986498b7403f8954eacc1637aaad72c8b051bd596aaa6d95c86ab1d008282cc4f4c2d10ed5646b330cadf90ac0ad54bc49a5c36e80ee382cc709a2bafb2be261c93cbb9a60a56779a2c3878370584950cab056f176d5d886373b5a8e31c9e24a3a1bf221aee6ec6c0faabc3b05bfa6dda589295aab5cded8181cef2f2bb4981f61b7f3223803e28d88e6e92fbb21786fba170e8bcb3768e3b61ec8d9775447ddda904768e0e2be07f7828ddbcf7966aab55e56ec69f605b56cfd79)
(br 171
(br 158
(pk 7 17 0x52f5a341ee89deba3745ee75e8db2347d4a072d3ab2c47ff4bb236efae3a52fd236cca546a36fceb347cf40e2df449a53eb96d5f89963efad4e6d835ef03b2f44f29322345063428cb23cb97e4d61bdefbf683d921d30f41da8fc6f443df70590bd675dda0d24c1d96ff321dba5f13c66cff151905bdb2b)
(br 182
(pk 7 18 0x1f617f5f6ba938e2c47164fb6ae22138f4a7b196a1a41925751eedd6afb2ac04c34e646bff7874ff388f5f2e9be9f8f5f79ca798d4bf882a643efd9e416b1a4eb9e3c613bb1f67e472e937f6093eeb9a204f5f23f13d7e52c6478b17f5f2dc4e927af0bf7a5c66a87e49761527bec7514a1ac72b)
(br 102
(pk 8 25 0x6d31954b4c3fa6e37d4d9b52638e9ca5db0bbaed406a3a786744b513be43db8cb5eb26838f13d711222071d09dea44e3e35cf4f5e376239d82e572b5a85cbaed825a524663ab33b292784ea70caccda9b0b20734ca42705f58a5b5aa75ad473960f56b4e00e64769d2e4f059a6938cd2b31c885247551ca8de8be4f5fa1397e6bc68661e9edf65ccb5d2341ccb553942b2ad99f5d9eacb7d959270d1d3f0ca3e047e24f0b2de55e9bdc119b5d60eb323a3e95da8e87219f6bd79dde8e33a6b54acba13b1edc1eac69b244394d97e3a07a7058f6f964671aeb44ed6e78de84fef1236af5e139d67e4f5b80e72addd85)
(pk 9 25 0x78fb8eb4e45bb7bc3edad29ca3252bc566dd489b4bd4fa46326daa36d5864335672bb0700f165b1a7d9dbdfae2c7aeaa5a6f9d7b4bc47a039fc3f4442a329dd221395f8d4d38c91b5277af8500f872776336c2cbda5d7bd7336375f70b6093ed49a69be9b47bda91fc4f911ad5675e9de565711cdb03e1393c2c82607b519e30538e09c65d57caeec0757cfc1ebb44cb1dea770c878be4aebb49fc6aea13bf38fdd76a3ac359977ec5aa69b47bed42b1e343bb57d58df9c2a6d2796b2e3a3596a0f2b1d82a57ea4ac8d995ebf39d76a0af7a346b49ab02401b55a0b7d69538a49a8e138e5eb3ee2e5c7b9ca5b2f1b1903ebd2d5ef5ebac2c9f20ace51d7d09f448abe08fb09e9f1cb54f4955bd6ac7c3e89476afa57d676ed46b2447226baf690b8384eb1a480e1204b7ceb4ae6d1ad7cb))))
(br 121
(pk 9 28 0x9b051ec0ba5896824f85bed431f34c62bb9fef26b10f093223f05740a7eec917dd752099b1c172084876124b41527dcd8641f027033de6604c920dac02c306905e6a8a47f2b2aa0c683f0fd0cd37607ca57a92058d2d6ffabae02a1db812a77caacb0c25472b82d05bb80414c465768fc8dcd835d9967d85dca2dfcae4b09045fe8e789fbb61836aa34aaf22f5a248fcae5262eda21f95d6b63bde9dd241424aab4774a12e9f0c3a65036ee2f6b95d242548da9b6bd30e340269adec653fd0289c8f9e28e46cf247681a76fe586c1323fee1907c04c7ffc1a1e75d3b586d1f03f1ac4c1e7ee5ccda21f6db31431777d30fd6ec954b1b6ee3abde25cdcbd86049defe0ab5f704b8dc7c724ed8d37707c47d1345540262f7b0dff9597925c4e0d5a0c6375df6487f1f82546bdea504c395ac15ba8b7fab296258b9e43f921febbec19c9477da715)
(br 191
(br 61
(br 119
(pk 8 37 0x16bbfb431dd64bf7e5db0ed49c9e77a770ab4b0c64d78c6ab63c5b5c25fd9e4ddb2258cd3b9de7e27e3eb503917630a0fdb2c8dbb9358632edad42443e0ac712c1d6bf7033099de2e5d690522cdc2a12968fd1c3a04dd32c7a409129375963a2cf67b86ff65e3ecdd1627009bb191e84aed550cb7cf91784e7905e30153ee3b5a0579a5dec70e47f1b9e4e3171793d37220968e259bb65226b0b0fed2079e56b638093fb19a50dae6bfca9dcfb1daa17b2d1b7bc888647057ca9dd55590b10cedbbaac7e9dc65860e03f1f58ba759f82d16b1fd345271981d26aa76c07d23b493ee8756927b50b5e25eb5fb93cf70943b7e893ebbac128e6bf1e1)
(pk 9 34 0x218fc9d3aced3c257186e028e2a99b0c1136b4e263be5627b95f44711c47e3152c7d612e10ccfa9eba7fcd8177fc9d3b2ba3e077f8051d2ceb3f13da6f73add754251d260d61b774ee9b5095df5a2b5f73acf7090a173adaf38d54637e75f38f6322f46aad86728362c371da03fb676ceb479587e1bdbd8c46dd8dd5586728cff87621aee8ec37e707117c6128caab0dee728fd635d16e863beb394653c4706bac6d8dec6170480beb1770d9f3e58d3dea8d31a7639585e14e85b868251ddb7d58c2ee34da6224f75e15a3ac2f0ed55dc2f016580e230aabb8bd37ee20623becdc371fac72b08e6ffe5be15a9136c9cafeff36bde8b0ff08b454068c90d165fa8569b8bb8395d2227010fef2feaa96d26612be9de6991fb5059bb83866d79d785d3b8d64f58de433c7002571edef76c2503d1a1c829d76e2f09d6835c60b3bc2e5bbdc14ec3f8595d1c1524e7eaae32782c3f433af4ee0a7781f633ffe92713bd502656b466778b41eff2785d86fae30748b1cff4ee0afb0495df5e4ff04968cc913f3691cae76a13cb0d8e48b1cee9d9))
(br 182
(pk 8 21 0x9f62d1646f537009caacf8959290388d867ef69a45835bb83b8040e8f8f4bfe34eeaa1e956b278a3934c43d1385fc76b0729b4acbf71834d1d384372d55a777d935c66447346d6ab1899658465aea9c69a26b7ce55658679a12b21b9d4db44c4272786ff49f7908c9f153a88d4d2775d313c84efa95da94e1391c2534808c563150570c2f0d7d26ce9e45ff1ec88dcacfdeea80f97f094b558ebecb5ad8645cf92b0d01f8cb1a7d2b57cf26460e054f2963321e552afb088f4a01aa30f991d2fd4a7934c0245fcc5966b0578c32a5056793109956d672f889580e74cebc421fd155ad67a1b3fbddac8b303a5364d7e268cacd111b772bf6a37bcbf82a7a2d9f0697bb)
(br 39
(br 226
(pk 7 18 0x75abe6065bfb8d915472936d396e8e1d3c2aaf767ba19794eeb4b0543b84cc37611362a76343748a9298426d9938c2b76c8cf89ac31e9c8ff7e5067dc672b1ee8dbb23674641c763a5a1246def1d9e8cdf69117ad6c3e430bf1c760e03d097fc67d0557c65c657c2677)
(pk 9 25 0x3bdabc54bf1903aac2f3aea8cc9c93e18d12f10ed68d4eea137c0e17cfe927c86aa1255bdc3a83caccb0ab0da2a519f949e30978dd3e07619ca95bb1a7e529aaf34ad6a55abe530cad3b83c293b096563746b1d4e8e14968860f276109d863327a843406ad7de7bf1c0d6f9160adacbf8c3277f66f846d2152d2f3ad5fac91f3d1ca1955f71986e5f3e0ac68ed7ea1068b3a73d7deaca940f5ba4e7415aaf31035f45ec7d929cb77d5ad4bee3be4e47ff28d1697b13598cc09910262ca76bc9e49f0ae9168e054125fbe542dd2dceb2c66622d53d643a9e55070aaa48612b76e98cf874c63400aebe8cc5fb27b0a52ce55acc5ea9f1ea84bf2a83f188e4f3118cba31d90a8866635b0812c269ad95f888e9dda48612b0c96fc85c77c6079c6d304bf4ba04b4ad6071aca1128250b87209e11ec12a39a4bfe32d427435669c557dd2938bc7e7d321771ec8ec53a4d37e77e5c74a2957712d6aacb0d3a784ba709c3929f08cd2b03c86b731f644b69e3136088fc13a7091502a04cd8c85cfda439064fda495fca6e1fd889ee668b0dd3c8e69e33481f84d2d35b1b))
(br 193
(pk 8 22 0x1273f07d21727e772a8ab0cc4655678e382ad45e58dc6161d67b7ca84b5e5e11551d3bb8c86159589391cbd2b49aac64d38607927aaf46854f1d72afe511d3cfb79370b54e4f71e19b339755560d05968dcc4660a9787e5dc72a8e4c71b8349384b5c67366b8b4241e2d17e188e53841510f484e629b6b9caec3bc1a8e9e2180fb2f211d1686b1b5cc7b52d44e6b9926eb2049f8bcd7c2049bd398476a417d3999a66231d73a1b0787f614f3944304ad31de78d9578ab5647c2ad655cb3aed4799f0b70caca79130a7d560d3ca787b2f16ab8ec913b49caeab2f039e56e5dcd30098e396a9f37d3b8bf5c5a23d39f2c69432b3c75c3f333c9b996f7adc7b2ed7b5ee55a7619be0e8d92b129e31a47ec60a89c179b10cbdafb2125)
(br 204
(pk 9 27 0x94d846c729697d10cb4d33b03c5aba2d153118c1533eb1acebc27dfcb5c572d34998fcc46b6108d1c4494ea79a4d93ad69f84a3e77a9d727069a67798ec45b1afc8663fd7127eb5fbe8d2939fb0a2df58eba5acb7c29e7b24e615a3f8ae0f23adcef7d958333e0723b2d6a4dbb09491fa4d8ea4587acacd7d1a75b097b5cfa0961b587e6f4e17ed2337bc8fe103987b74e0134cc458cfe575a63ec9a4dc5db717ed2a70092d6aac9a65d4f308b8d61acba8f55a563394669398804ef6e90d592fdb2b761f279a65d00eb58ec3d6539acf6178dc4f53cd88c3f03b095e5612511677a4632d394a4d95f988bc6edd25846f223f1b01d1f655efceddc0262aa0940fef529875c776b2d5ca5a92732c748ad6d95b94989798e0d5fa2f8c372de7d54cba15a9a1b4adc6f78c9decc47ffb)
(pk 8 20 0x1547bd3bb0aa4e1bad06e33d61786b4db887abcb71c88e48d3a35aefb8e2ac37de3fa7626eda560d7e4b75a5d279d7a5ef2bd8c06a39ac095d66eaa9b2b963c7068d61bc9cd20e77b2c6862734c218bbad3719aa8729dc2e08cfe7b8aa44f975c04cdf49af8e967585e096956a17a73eeb9bb6b1a75927adc1a6bbad1cfa47e6d2c0b9594ebfc2488ddb2f21cac77611b2fef78ccf29dd3e07e3))))))
(br 158
(pk 7 21 0xeb46d669b7f846e9dff3eec76f6fca6e81eed1d8fc8dd3bf3a35fe857a2fe87a9f920ecf8f5241694a525a371c4addb68c0e7c473d55b775c9fa75ad2959f2dd6b9b4a1f35cf576b1deaab5981d270c3d52978c0c5f3e9b27dbd8ea9136887d1a10fc9b5c2f0bcf7444d0771e57cb749f0f2fb443eddcb03bb465617eeeff1500fb2150d)
(br 182
(pk 8 22 0xaad1374863ae9f1fc9cc34e71d282b04a7779a2099d3c5c609d938d4952b2eea5f44afd4f15a9d30564d29c95a9ce99e9a3421eeeeb3377fa58cea52a3e0b49af4c755e82b1d7aace2ce30eba23907ea75daaeab347fc5f44795ad4591e34e0e1f8e985516c0d7b3e6b96b4e624f57b05968f297bf566ddc1595b1c0e1ce12847a2701ee9cd3493129e352f8af56605b035ecfa84d6ec5a9f6bba7f036269253ecbeadcfad92d4711b0ac54150778f8d115012bde3a57e24fde9439613bb469be93d5)
(br 102
(pk 8 25 0x38e3e7bd52ec7d665a9365fc8ffb49a2f27bae3e93a449a1788fc51a95da91b50fa2bc78d39549ac349c397d71ad04d1a95be44f0d0f5131d7a86f71f279569e84034476a4d1fa4e0ac1336a3566a4a9352a56f561b7cd2b537dea46c2b310594d74360a84c44c8d9bdf8af4cbc15958a476843d7693d700adf27a4d29c7c8adaa568fbd566a149922ef7411e4b771d769594eb495a6af495aaf88eb1d7643ec349df9c1a937aa2bd1a0e34455f489aa8720acacd126b5cbc473d9e26df524f6e52d9af4cd1073c4aa0eeca7a101cee584d488ef49f2d7a71f80e9e525fce53c9969771785)
(pk 9 28 0x1374e6b02e5bf3be97734cb45dc05863f143543d29e9cb6a97967dd94eda559255fce4ff19f653cf969a70f27f0c9f012862cc34d1c6ec28bb1a4f8ecac240a4d84c9c0ee0988dd53035db96128d7d1dcacda4f3c61e9204f8dbb8ef7444e2c5e2a5393b83df7aa1657a8d1e54594e14249e69b745e35aacc63b4d9771c0253b6ad3934a435a3a4e04f1acd1a7b6560aab7d1793ed4c452aaab4fad5270a9c6238f5c69215aa59e587e159f7d76268590a0b30af310f40acf81594d3a4a1f043f6d92c53f653cd8ea4e2c78ff45fee2d58fee0ab3314adc63aab9dcaa17d67596bc693bd475f5660a8d17b2c4e3dc25cf9567af3f53a392bfa7af21bf1013e274a72d1c8a5a53421bddd24e86d795dbf3954f15bbad546b052f28437768bb8e5d98af4829b962eaab4a954e3addd249a09c9c4f2aeca9dea3ada7af8d0c78627cbaec7f5e98934165a0de329d04e3c36759d1dfb98a92aaca7937aa2bdf9c9a8dc729c75244e0ed7)))))))))
(br 114
(br 136
(br 161
(pk 2 1 0xdefb)
(br 164
(pk 8 24 0x27d96f755598e9db763e0687f395046588d2e09b7946347c05d74d5349d20d998bb3753c4d38cfaefd781e3b5d3bdb7414d7d3904a64e059f3232ee513953be183821f0706b774dacdba323c30ad7af93e06dbb9bab452e6347d596e9f253c9d1a5357d365fb5c67c422d7b04c86d1009f9ded25d36cb4aeed27489ae321c94cb433f9f08a41e620a239d07eedcac38f1d81cba9392c669161abe9b612fc1a3a55e3c7)
(br 173
(pk 7 23 0x24e9a610fe528e2198cdb1a71edc760f8ea7a348251d24a4ccd2fa26c10a115ba7a0782d3b2d3e3b14d384d6fa704b7f00bb49a5d8e533f619b603ff439575af3083c473a7d32ec9cd10aacc798e148fd5936c9b6b8faf9847e1ea99b0fd88de154f)
(br 86
(pk 7 28 0xb19c62ea4ad9671f48b794898ea7a17faaf4d1ec4c028253a59f96e8f2e991d564fac4c740e436903ee323d756e929bfb295c785d9c6f5499f2afa3c02ae37f4b8aaee17afc1a2ea0b230367ca355f03c869b6971855f6d16f3123e572fe4e33)
(pk 9 27 0x2904d772b94e10f4a93fabf87f31936231a708ead06b7405f70fe360e9111ba72eb091c3de30908ede3b1e1d6201c2872624d2fd233e1f8ae149faed117e9cb0452da61cbb53d1c47615a34a36779af457da7168fcfb4ec3f6239498b09d0867f177ed233e2aa7d1edc2e8e827053efa4ff893eded6edd3945421ed5f4eac90ed6c4c028a1fd494eb603ad36dbb975226f3f7d316e9ecc28d9a548ebecb5f55ed86cc3989cbc63756f2825a41cc2a22ec7cc4bf1fa3c285d1f9bb563ef10fe7d6efb3603ffdacca5ed8f9bd8f6dd473123ff40f9f5a53c52c7c9ef16f2935bb986aad215e8f9675475598f23e1fd153621f6eedd6f29bda57d396b47c88d18f17708f6d3baa7d6e5eec831f58e9ca1b3dec6641225da9c8209d2a4d1534680f2f05e64757142c94d27eeb30683d81eb3c8c1214825b104269cae2f321c9883fa9539d0127e7607accd300cd8ed25af0fe3a9e7b48ab76935e534d814bcc56b75f44d07ce8e3a3dacdd954bc2f938b66c2f62630eca68d2badcfe7d6bd36b36f02f8fbb4da9cb56e92fadd15cb)))))
(br 161
(pk 9 25 0x8e6eb5b2fb68181483f6056d059a61be92fc0f289edb708c375a36d1eabb530be95c137daaf5cfb531b656de364dd863d3e8536dacd1144fb2ba368e612de903e2ffa44efe23c13eeb82c515a68cd8a54717aae564ac5911c236b6fbfa0b2d5aa56824357d371f6b97957495969d762d823c4b5fe8bdbf97e3305804f1fb289b8768e77e1175a63ef73668d8db38e7d986d6444324b5c741669a2bc0ef6b08bd366bdd97ec40123ac682698c8e8bd36fb61bdaa52dddfd196bad65f8bc0f289b8ec8e078bcd34f6ca561751e48cca64b2dafe365d9394746989865e1f3865b009ca8fa34cd661d3d587c8c76f150b2d66ab31071d97eabb51f56ad776b36f11e770dbafa35ae2f0361bec8511b6bbb69059a69ddea3303eebc8457aea76b7f197677a6c477913ebf9b6615131c012df49e536efe8c78f9105eecf3918eec669c37a9f41daf51d59a3b4b7d5)
(br 111
(br 171
(pk 8 21 0x554116b1e634b8721ffd2903623e09f5d9f6dd5f4690d2b372dc291e2937fb24a1e47a923fecfb6d5bad75c06c8ff6829fc01572560b29c2144bbae1182c7e6921904ddd9057743c76f253b694fee009f7b9715d856c3a1ca9c70db8f6881d54a5ee4d1f91f6a36d48c369763d2eaab526bdebfa56b3cb61b47ad486ecef647e114cbaac03e2e595748ed4426a97916b04ee9c4d8d1a4f36bc63b4bb6853c614a73b2ae566e55886d15b7afd2081efac29f1f)
(br 191
(pk 8 24 0x27231d919a9c5a1ed4a91a3c2d8fa595582207a25744acb5c65dd1296709fc6bdc7a401ec63e95bbc7185bc8dfd0ca4437957026dc5dfb3dd2b18cf6db8dc5dd2a71ec0f22d7f2d67b5adba9f57f468c6a755b4c7d1e1996abfa564d2f05149b87bb716a195c167e294f15fcfb37332bf90c7ea54e9dc9e57d7315f657fb730a2a24a964c30578d7e26790ffa49df5cae3ffa7cae34eed1228f6d2aaf75b8fe2dcac4bfa259eff69e7b848fcaa1ebde56079af1d71b482ad6d87a8fb655662317918ebb489ae33bccc793738c5e77a92ae10c467ae0f154f2d70aaee7e29a7c7)
(pk 9 28 0x1f41ba2976b5e2db6df636d873bda44fd74fbb2563f1fd6e2a06e7adb0b3664e5735df708ae256db76fad2c435e6dbb49ea8c3271d47e18071b84bdd15e1cbec1416623f877095d74f70fe08838415eed79df4e550a9b26e0de0e15381bd7b42ea4d6e91e2aedae61c7f1ec027e1bc3c1ef658904c54837828d78ad40f2ea9527618bcc5b27cfa97a3f2903c7f2db650f31d38e4fad40f46c5e7ca8415afc6550560822a75aa345e0161a1e152d9de0796e1148b70a287f8e4157523191aab0da7d66ec632d30e452b82c6e87aac0f296bc5a527785eafb21f95d0f3bdb60fc2b2b63bd58907ec891f9de87a7c1261cdb31077291ff488dae98eb61d6cd25ebf4faab3e8a9482d3c1f9bbebd50f6c96df601279f631a3d1a6da1eb4fba49c9788b2b2a96bed4d7f011310981fc71f)))
(pk 9 36 0x35e69a29135fc8f47d96afa1e078cc79011f36a123b6d01fe8daa48f57059edb70327897b57fdaab0ceef5fc9e4dfd2d0f6dc32d782cdc2acdebfadcbf55fb01e099e356b748b5cd79fc53ae97e769b6bb8c6bd45f708f6abec578beaad271e3a81d6b7a0596bd1e3af54bbed3bb44287e765faa8257ce07b8c04dabc9448fbd115e6f6edb2f447c15e9b4afea8f84631934f7970dcdaf2fb3eb456ca236ed586dd57a72a5ded0b24de2a3d0f5bb4928b722559b98a0ea5112b6d78f62d9e87f2bc6bfd47ded3704d3aff5d82c3b03cd7fd1e55f3b48263de10b77de2b5d1eed74831a4115249987d3edebef67d61c12699e441fa5b523f3089d576a18cf9468fc7b6b997da44139b96aa510714836309dd867ae03c64dc3b553bc78767e20eeeab09ed4d1d7491b9ed3835f6b243bb5fad7197d95f5d2ba771ff8f1d2b))))
(br 102
(br 124
(pk 8 26 0xc50abb7a8257750bfd86096098f8d6bbbfe5c52da25fc40935eb91ffce8d1ca5fa17f92dabdf4c51ad725ded1517d6e77a1e52aa296d3a16cd77a66ba5c5f2589417d6c133e496a16e81d1af519949fe2b245282f543cb62fa492e2a0d876076f6a10d065d9f87ca3f6a760b658f443ebd36eeb722c6b417f96c929249fb78fa692f53bc0f8f8cc5daa65dafc601cf13b8faa82c2c893e2b7c550e5915ed8af47)
(br 120
(pk 1 0 0xc7)
(br 136
(pk 9 30 0x25edd4c5a5f6bb0cec32da58d3c988ee85b18ccadc54530d049f64989ef25f8fec53ac85f3756e93e8ce38911571a582a82333143df4b62ee69d106a4d6c9c4f2dd774882496926d565f6c75229142a727493b25855ba0d19989f8d757b5d30960bec3920af29052d4a972d8a5290b98bb03c96879b44b2b3048aa10442e6212ad8b72e6fff946aee209f998a47ed21fefe1daa53bd3b5ee87bf2c37f2882bbfe70dfccca75d047f2701a4b29d7c31ee0afc4fc0f82b304d246a505369bbb79795f9c968d43d2ec3f508b25f8a08253f7b8ef444394b2ed2769fa4135dbd4c22b7f41290bb5dda78418f03bfeabd5abd0f47d1a41fa2ee2506a5cfa9e6f2929b49d03b16dfc34ed864b3781e5212ad0fc3949d311292d1deff240fe75684a5b368293c92de4b7d06c3a5a779481be308ff181b05f566aa1e8260da52cc2e929e7d50d8fbc506b7b76095c65e5619bc74125737f4b97344ccfb0a8d1ed08d1a325e0b2eebd3068e9bd9e2c8c65f416529eff89bf641aa3c7754f4b89a175c71872012787684a5e923b82b462f8accdf7bd1f4696b743f3d371547)
(br 171
(pk 8 23 0x16ed786ffae2e8278a982e831f3f3f191edddea3f9770947ef68ab2516d10975d2ff51cf138d6c0d8fc0fa0a4deaa29b07b6bc5b41314e3298b97b0748f68a22c58121dc73f31e5796a5b9b1057eaf71a6c25fa0ef1d7b0c7177d45922f7eb8ca2391149b1c8cd20609691d3fcd380d65a3e09415ab5ec700ff122683253623916ddf297c1734a6d1f17ed57af7a2dfeaf6c705358c701cf9bd18c9b3f0fc24ddf8cdec7fa7914b83f4eaa9b1f86bd5eb73a623a22492fbe549df412af6913d475361294e2fadd188bd4256bf895c390368f91123bff1c5755b0945f417ca765f8257a3f7db18036cb298ffda8e150d11d05f404b56bbff8d742f9bbf188f5d49dc7ae530fc047f292dfb124f6925141a52d78d68e49bd38d25f97d8b48bed365d4f)
(pk 9 24 0xa70bbd514a65b71bea48c4b23da2942d7fae30be48f1c174f14d422cddb5fe9578cfb8e7d14fdad2a7481a48e2c5383c4a2963849edddc45bd6bd6ca5db3c4f621f47b77258fc5e92341459133a61aed782b1ff45ec7f31d2c720d1c71f1ed6eb47b51fe21dd0c7c44c724b284ff23f42ed8604c9c77242aa4657bdddc60d5d1ffe2dd055a9de44da5f92daf45e826b38c9cebb115575273bcaad771a9cdadfd66ec1a524f2dfb07b0bd38a7aa35ebb1c9ee331327a9d7ce12bf2ba7390fea4e35a006abf278ada998e5a1296dc60f272c755d7565861296d8e8b177d8bcb41ae329d27191f171d7bad62a395c6157db49a6d7bb8a14f368bdde13c4f6bd74cae0aaaad94d27f12ed1c89fc6d212fd053e2789d32995c66a18fb5df425069f82a768f94cef71b19731c8f866824ff6d52aa8184addcaa1a411775c8a1afc51fda52c92fe9f48a5e369d32cd882506a8bb1d81b422f2d7570ca1369acc7fb31c9249c725bb1d9ac770476bb8e45504e260dfce0b957e836415a2eea65f47)))))
(br 100
(pk 9 36 0x1a494f5edfc147a21872c725a2c7b740973bdc5b160494a3e38cbb55e3ef5e393137c0db75560aaf8133ebd39dc055abc57a6c73145c7b75c60b6bc7b57f4ee6db658abd195cb88915c6820b29a85ebe3edd5fbd9af4f82b2ce735845c7c3935e73e3b7955d4d0d9dedebdee6d828f65ecfdec094ee9f27dd2357b0d7f67df88f6bd5758f9fc47c9f3f8351d722f829ce63eb8c3b6df20d7daa4a1232ebe9bdc795f6b939e3eab2d4d6bd36ea2cc55f6f637b8c16fa82d92d2e94da4c77db939dc45768fe18e631fef43deee2277b5da3ab767717debcded3ecb053e62bc570af1fae5b5393cb47b15e0be9a653718ae123f829f2630c78af45910d7bb85d21c7a08f6f745af4df5427cb75f680d7ad1d03c255db2e3317d1697e3e4f53bdaaeb3655db98e4f298be6229853ca0a9dc611e5e7cb7b92ab8cc8871e17ed41c45e3ae48f9ce3aab45fbcde77b7afff)
(br 124
(pk 6 17 0x1c7464deab4d8bf3b809b91595a84ad7d49dc6631f5c9e98bda526f57d16cb17ad48eab1cbfdf6afe37)
(br 182
(pk 5 18 0x639949bd49e5ab5a6d1f4b9efb91b8fe7673ac6ba524ee27)
(br 98
(br 206
(pk 9 29 0x6f31cfa1c97415ee45b7abe010953f122e9ad1c2f92e2fb153ed9056fe8ef25a08eed5946b4854d300b0d272d192f0c78b47fac0d3ec47ca78b11d558f5daaf88f253652157382931938e23a5dc873ae4168a2082d151daf31e08be3582cd7bb37c637ab45596ca94c4b5a53601191d249e5bd272ed8c625139c6ea771d4779e30d7f892db252a620af474b8be6f49ca536fa5fb4ac6294f872a46004e7cb49be88e5f37be44ba3bedc86774415dd96062eb4cb937a2de4b96bc476d8252774b291d49da26f1978975b26b3e8d7f61ce6f14be9bc65da4c79d98952876e75112d69a6b1f185f5c9bd4cfe448c855272e5bde2925a1f9bd0c47e30fc878e1f80816be0db9749bd596f14149dc676df365ca881fa982e335e93a4a4d36e718b0464d35c9e4a635eb574152e96af36314c97b91926acc6b36b1ce78d23c7ab5468c969b692e34d949de3f3cec88e29d8c025f0e8c85486e358d373e125646475b2923f7d935eee3290087ede27)
(pk 9 29 0x12ec3ab4ee0735f05e3921bdc1a8e7cde98d2f3bf8c32fc12aea9ba8bb518a5c127445eec2469b005b32711c25ed68f56f74da0c5781ca3bea9c731c8e6252939dbe98eba5305b5e0bd915f69ddbab506a871f8c8af6f0768e7af14daf4df4229eb1c540d9be7c83475f6dd178132734b137a845f65a7dce5a323cac61e4a49729768e4b25ec6fb11c04153c81eb18fd88f3b245916f2b1804960797d378e12de28e74472e47be251c038efdede2de06f33c7d7192d92fb20b25a6e4e555a0de4b64962c2576cda628ec7488431cc929188ff65ce37b1ca42a7787279457b48e7b911db69b6bc1a5206dd17d0c25457b7f12c05f68ec74d88ff5638911c145473ec96336d59792c6d32e4726bcfe7ca473100a4ee91b9c7a6397c7c9e5695c9e42a6f5a98fe263c578b5a60e72d37a2bdd231e55a948c7387c0c450578ecde857fd849cdf8e0962d63892d7af48de99af5d2d46fb1a988e412b3ae76fb06b0cd79deb9196fe2fb6475ce7958d251a154fa6ca65a91091e4de2f89e3c0f43f8f6ebb17aac6d3a45c69bb7a68e325a93553c855c66f0163df247d7c092f83962b57bb7b))
(pk 9 31 0x540d9f1559b65a586e73948b4b468bcbf55be8150543425cfa4b9d1c03c5568e9987508ef1da5169155ae92e9211805660984ad22f689f4ca35af22c39fecb556ba1ce1ad784ac0de25134c7e743daeca25aab472f88ea47d5a5d530e7fb55b7857b5a61d247f7ab2d5d5ce5b2905269bdb282ab365df272bfa7863cba9d1dea9137a84fa6f1937cded7a68af39cda9f57f5c3f620df16d5e3d5aa952e1292cbb834751db2325a625f1698a7ee4167718e6f17d6b7da85273dce94dae62cb053b17a3d7777054de92b5a4f633ecaea0ecfaea4eaf9bde22f1e9f67f18c9ee76ee8fa3dc669824a54e3f319b055a72d3728b25a3972a4d3496eec73bd6327945c76e8f989ac2d9f3956b658fe778efd94d8be2f37aac9e0163b484a8a6d83725b7727db8b4be79718d662928fa3d3627)))))))))
(br 114
(br 146
(br 159
(br 160
(pk 7 23 0x455b934db6a3a9872181b4f8dab53137b1d068c93ef92d7dc0d4d629c44ea37bdae32a33e256b461bf2a5aabedac36e6fb0360b6294d6e5f8e9bc75bb4453edab3f2feaf872923c2fb5ba0cb7959e5ccc2124d4fb641c1d41d8ad70eb3e834acfe0697e61cfdd33cb5527de14ab5f1cb18c81b7b48a79f5e2aca9c4afe3bb)
(br 193
(pk 6 27 0x14a1235ba44c48add41a4afb8bd82c6f07115af01c7bcc95de5226d451ebcfb74f75f863ae538e5e9335c0ee22d7607a5e0e9f6eb09fc12b588f1f)
(br 154
(pk 6 27 0x1db594c6ad2d13d468461399e3afb52e1d03bfbb750584e06cc8d7b1c34f6ee9ed955187ab1b7c5ad8fa99e07012fcded71bdc5ebccf7c92b5f089b58c97e3506968ea965ee07527f)
(br 194
(pk 6 23 0x2d411ec2304c02e76b1915624b59ebb0f434cf5f8892f2da9d8a32368bcf7dc4322b11488ac4ec2c3bb5a9d5fbd302deedec451eb8ca83d3f83b0f8958938bda62078fb7475)
(br 180
(br 206
(pk 7 24 0x14eaa7609e17d3239d1da181e5a8094cb6331bfc1ad528c36a23046f916a582330a576a9e34bb52faf11f6427e8cb92ac2c44bf312b2ee60708ea9de37b557641e461ae8c976c84c7af36239be96d635a09b641e19f095516d4faa57a96c477381c3daf6613f81e329704db2b1bec1713ee08c02d2a72db7946ad946d7e61dd)
(pk 9 28 0x6f6f7f533d68dee8f08c3858ef72b0e59550d98676b794f7b5254c673f539db252d15a8b5874ac4651cba9563af8455a5b529bd9ee63f5e67e91cbba2d9cf09ce1a3a5257d5fb1ca363977d73c853850f00bdc0d9137327a9ca7f50df86d4d7d96d0957921eb81f5295f5f8c949434c20d9a53cd95b1d16fdcd7353dc86a330eb589846bdcf3dd8296d01389f757f4b32a3d9875b895c263255892bae730b6f2abd9bf97b1ead563488e435b3c7a7f07af5369f206da3bb82636b0ca318779026e7310f60be6ec62bb9728da264623d5d337d5fd26579e314b9b6941aeeea344b7b0ca59257bacbf91337b1e536aab9da872bb68ad52eaa7137b0d149f5cd12ec772b3d65c6dafea52d1b53dbc62bb1caa3ddca79da7c81b226738d8899fc09e89881e3b958ee92a949e73d91939a8e5c72da8f5fa15946c2e6b730e62b43b5baa3b0bf707))
(pk 9 31 0x8d912af667058d630be47383bbdc87120b2d95254c61cf12c235b15bb8bdb74166261c630792a8a0c7cec673913de5656411e1f5e19e56f4d6edf7b4ecf6e38dfcf46269527b60b1cbf16c1e44a1ca8db923238bd83d76614fe661c08b48f2b1559a71a4f5ba57494496ccc44cab0805ebc97afa4c8e3331e9d86d5918daee71bfadd1b2a18cf4d7bda625fb9ad1af7d5304b31e38b7de5600b255ba4bd4ae31a09a7091d12532d30e176b2d637c5af2557d8cab0f9bca62d6ec8f1244b0ef239bda4ab9cc2d7985de959f4ebe727930e1b70e922586ce5dd38b16d67f0a5cc7bc24517b36c16959875b848a422a56c90cd90be64b23a7205b12d8c360b6c9ed23bf8795de63b65ef65a3bd2b71d96bd56f1235ef229a299c89afe1e5db6c6b148235a1cabfa9cba6ec7b315b9b6e6e73773df9a4585125b04cde57f7677b1c5ae53098a3b48dfd3db4afec36f26314cb41662e22527d7961cc71cb15e3d81ec514c6cef34b39a4089ce32a33de6629d7bc9fc3fadcb4613df305849ccc38f669be914a5ba3f94a6bc16dd0094988fe8d9e8b405791114a7adfdf71c52336fef7b1acde932b07))))))
(br 171
(br 115
(pk 9 24 0xf238fd6657c61f2cf105c79ae7acf31c1d49030f11f4ed75ac898f8638c7c4eea4bf788eabd3892e7a1d63c0e3a626b15ae71b531daecf5e8e9d8cc707c5dc7e8fb494c74c6f9c55cbf4ee8dc087ba735e1e2398cd28ff56d1a223e57c72d8e1783816bb4cee2247c4e78166fefa7ef147f75315061dc0733f754b9e8165ecc51b47f1efdec1dd676a4183bb88449fd8e5f633999f1e95c88535fbd7630e976dc3571b7f43f3daee61b0d8588faee8e4a9ada447e0cdb0fe6dabf1b6332fe752542fd2a4830137547b5e1f4f6bf3b9bca47e0f991ff624e55045e03ebd8ec5f1e1fd12afb3d6addcdfb18ea52e60b6720c5efb291ad4ce215e6be3e52305cae28ce8f5993be1a991e38a5cd7c7cedbd91b22141de881f15bb9ca3b05c78167948f3a82f09b0e314bc7f5f15f3d9dc1f7b3d05a4b997a773d88f0bb32fc8f3abd15f0367a16474af81b2cdbf8a0e94daf8f8ea8f4578537)
(br 119
(br 103
(pk 7 24 0xe3de7811e785a06416bca5fa603b75f13d4237bc7cbf33dc5264152394a203b16beec35e8f8c7847ee66736ce36a6fe03f84658a71044b65b2a293fb5e677db99b79636ef4d5e31e3807f79dc629b6d27aafb0c3d326bcbf5e9b80e9dcea1cb2acf35e3f97e35fcda5f61403f08ea0a89114dc6363c88a2bd5557c9533a98f11f35e432d0799e7b1140fc2fb53)
(pk 9 33 0xb42f34df3b2d7a7157bc2288507f51b18a2a632f09774682a0b4c5adb1db49bb1c2ffb1451c5decd2496445767396d137ce096784d3b8892f61c5ec832a6d99e2f3f902c54d1b653b3348ed0ff86c41b3f70bd66748241b3aaf308fe3a2f094db4ee32d2ce658bc4e2ee339b92b04534a948ccf84c398a27245871c1e62974e55f66d8253f8ea14b3167633757d3bc691b1d6781cf1f759986be9dd1f5524fc20cb2c71d20d57a771fcfc5ed66139874a8cd24397d99d48ce19053fb7736ce730e63ceecf57c618252cf30a09ce5e359b6612796d9eced032771ba8ca9ec3b515eaa94c9e471ed66fb4314cd0f81df661c1103cbd7acb26bdd3ba3c6e0a1cac68d219ce6db1c8e3da494b5e01ec2ce6bd8e767382508becaadb31e591d4142f8d0bf2527815bfa34b51c71090f7240471b84740f297baf4e71be14330f68e07288fcce857a44e72973c651b389791b0dc2cee2394a36d11ea7738b3c9b548f99c5e9dc271b86ed7ad1351b96044c27b049b6320ab3770417ad33e3555229327a4beca58e86209af04f09d8ea33c7c1467370bc4afb63abe950490f4f3))
(br 155
(pk 9 33 0x733885bed6e452b86e67ce6540da34f761d3b8e65e151e7b829f80e25e542b9c9c828fc0b9e0d07f5dc3f9f81e5cb7768f02b9d9c37732881ded3a3b049be9dc0e3a857af60c61c146e8f43c044c47981bc239d84af9054a8f979dacd6a95f32555c5dd2b9c8aec39042f571ec9de567e6123d5f1c17f3139cce874ae1f808cc3f9dc1dc373aad57acf0543d249efb2d39f146fa3e079ac0ff3ba0f9b3a907f395d3368ea1e51478a5ce2ee0f6b8a6772556da635cfc5ebd6818d6a51bb0945bfa99b8ebd5f9ca47537b06ad412dfce29cb15ed05fd8e75e3f9ce68b9838e3e2b31c43f0b3b8e2e518a7e0b2bb1c173c5dc5f1e611beb87f5bb1d875e8af69dcfe561f98a57c95ae95b0cb6ed1ca51d089829adfc2bb6eba364788c1e29763083e3e61b09c6f9c52515a8e804e209036b1af6dcd79dc8f80f8f7357d6e094a852f9c07c124d2835863a9dc07ca94a3a3a8594efcc2f03d2a3afce93068ea8f61a7737c298a1dd7a6e2781b5eb1d1b054e52e3ac52b8cc3a8e61c82b40b520eed7882a4ecb40b2e6bb997a36369d8333c5ebf1b57ce3735e8361a9e9)
(br 107
(br 158
(pk 7 25 0x6d2b468d40e4d2bee72e6d92b3a0d694c44653baed1d4ec09c3917b19978e887d91a770771d4db4aa195f193b3f17c21bb1d9f8ee12357ce50bc2f61df9a349dd4cf4761d3f28a57263485804669dcaff88252a9648985936c7561cfb7a4695fc50ccbca614bf)
(pk 9 28 0x62abe3233bd1316aa94f48d9252bf76979872185eaac37a8d201bb5db8ba838ea3b21887d54f44a802bbc4fd2999d5ed63c2e6b736d2b2fcc390d76da879506fa6b53b7100f967e01f093957d1aaab703978eb0c75344f4cb4adaeea1fadc243983b488cdb58c02bd3658bfaf8c6095baed30e52a18ff3c7e717707826b76936d7688c863f0377a4a85f859e730728a569330e3a8f495faad430e0dd7c2180a09f87e9576c34d30feaa8f2859629cf09a3f9c1ce72a2941e724ab9b7ccb1e82d12226d47addcbcf9255beb1cacc558cfc03d2991975f0b2c38975ae8a4cec7f03c180e3fde98ce7635499132944807ebec56ea0e1646f8367cac62ef85bd8ea0fe0b39cab092ff9c43e431da88fcbcc5b1a4c758f96af55f98aa5193e47f03b8c71f03617e132ff3b0c44914cf2a8fda8ea3df115f074ab08eb0ca23a94c7a1ecac246105907b5bdf71ed04c862f394e23fb3c7a51771e01cc9c443cf478bf3b81f8fe0f21875af2d609346586938f92a5f3ede98259e52b7b01b8f30c2f07b88af805af8d0d7fd5325cdf8304ce66897bb3755f8838fbd6772774bdb85))
(br 83
(pk 7 25 0xcf1234915f66d2b97d6e17c291f3b80f265b94fdc1c8dc7f52d38555ec3e4347a4463229b60ad058a672b8158deddd853128f1b81e3de38a587c74d040d80fe3c3fe8ecfc3b3f17cc390d6e6be54890982c66b3)
(pk 9 24 0x23c33516382c6b809d7b7643114fe1fedd481edfcc71ba3ccd665d30acce3a25ccfd4379dcfc218df5e345f0667f0cccb7e78201022ceb5c217e34cbd70f76e045a4243b538e6105de9ea3d2783452743b1b294be76b35e9b904cee732c8fb8b3e7711f7ae8b0d669dc3a6ec2fb7d9e3a9c56a090a0582fdf306e9e3e9a90563a319f87feacb1fdae078ecbf2b236934afbde3b0a729230ed7309c3fa0cfd25d913a461ba7898c213bba4a1f8523ff386e0f03612ab5010041f09c76240f04e8ae644e38270e5cd223ac78273449126bc04013f8226af911a1f07c704fa48b84bd5a9d47614964018939cc3b4b1d5d487a44a94b92a03e17abf04865f82c4b137657b71b52e61d6e451ba9852afb77498eaf523f5e258e3ffb00e5e57f098eed7a626e2cb1af8f30ab95f05fb105552f5f5b80989a997c5dc078bbc1c213abfaed1484e8a4ab6d87df6911b4c661c8600a98db6769031bd50694647562fb82db85f9dc57cbc0b84dc44a91bc7a7fd))))))
(br 153
(br 210
(pk 5 15 0x67dcb4da57954891ce7851f8607528d52e62cb)
(pk 9 32 0x3dce80b17824bf3ab49a3ab755f309ef84fee6964163098acb075dcc603ee9b4c380ec51ccb092362ff6904da3541e92cc9aa379146f32a57e7c795f8dd5bac20997b7f03e62704b6bd37b5069569c73da4af3ccb5ad235419f6f23ccaa3e5f88f8e44cf92bb555b5bb06a8d8ebcc79b2c31dc7d1e07713dc1295638ea7136996f33b91ebb5f9c6a06c66c2cb0a65882d94704c795a6d0260f1dd2839966a3cd7cf6cee1ab88b4cd1a5da148352a688da3d98167cc4c23cad68f66d7b46a8329cbaae888f6397eb59b52ac303bb498d52eaa8d8cfd40af73483a7847a3b888eb757ca3f4f9c5858635bb5ad2e3cc68a5b554533b91e149e33d704723d5d22457d9af2d5b9ae1295cb5532dc53e4ada913ee23e397eecdd9dc75f13dc3a57f2de53ba952e270dfcbf23a3cceb51ec3fe78c8262f67e25a45ee09b1d9e3209e603b3db69f1065e30fb8271f1947ca8d20ec3797667c98e6179f82f9520f9e15abb2fc51dd47a7c7546cb996e29dc4abb0a41b156a09b0d1a8f4f9c45e1f85626d246bc85ebf1d4e9ee3cb99cfdca219dea9717e5935460914d99c58e098f67e03daa7dd9bb3b8ebe253a7))
(br 165
(br 155
(pk 8 27 0x29a561c85962af4cf90365717b10f81dcfe52abdb9eee26eea47c72aaf070c7e2c3550276606c5ec7f10f97807a547cc38fc0d9d7b15eadec073126b16d614b1ffce015ac750bcf54ec33942f47c753956bbf48c09d5047e2e86d272a1f8c507087ea826b18fe5e17e131395d92b2982dcc24292f0bd6afc6f868d79883b8f5260d788ea475a8058b3e4aa5d8ac36f280526535e99bd97eb71a8ea4acfad600da8a6124ae79843428b53b073133cc6f50bdcd12138ea0d7a8f52de2aa5753a571c0762cee1f8a52954b5e2d61c3d3f612f4ee02c7a9a9f5ac6a4f3e5a50e526c43f499de95a7c9a0b19a25853bb981cbcaa5b306966a64af0c75394bf37)
(br 81
(pk 3 3 0x315b25b2d)
(br 117
(pk 5 17 0x2b35e359b6a3415ac8957f2d3ebd05678dd84b4206436af)
(br 172
(pk 5 11 0x13f54bb0b64a41225c8f1f37b1b5bf4eafacc6ab7)
(br 119
(pk 8 21 0x79f203d1baa3a3d30978f6d10bd6ac7192d43ba940ef863aa7c7a5f896765c3d4baf4dc4fe1ad63e7368f67d5bcf2d6cf47cce73b940e3abe99131ead66fd52be52decf8f6f5398f4dc19c35ab456b30e3a97ea5970f6774188c6cd536a192f6661b2df941fb9b09789e757acf2da3877e598b66788f624a3aa9f60673b0ca21c92ef946d33f411a2200f96670d87e8e62a973c4b907919f98e43418b682c321eaffab33147ea551238d792f987f03b9cbc5983a0d46c54fad6f9466d4b5debb)
(pk 8 30 0x7a0ad3e1388e33a0a18870f6818625ed034b44be8c82b11c9f95ec54f0b51d4839b46aaa2387e4accb521111d8711ed452e736c0b7796c2398fea0cc4641c208450f61b1dee6bb8dd7ead9896a388f6a6dc2eccf01ed555e37a2381262b1b752b9b4c73b87dc531626e6047647f2d9443d4aed6bd76354ef8e47cfbbfb0ad56b7ca0d1a987194eebd9512dba83d0885e7e21b4ac779185f120ead514730a7851470d0260f1db696c472f30e5dd89b7f5bb4586cbca97521be503e6d4b96ca5dfd27c2b1a9cabd2697e5199499b9047629430881e3bd3d3ba94aa6a55332898934b76604c0731cbce737d1f5e8dc137a8cdb20796a3a5506329dd546fe1393c3))))))
(br 180
(br 155
(br 161
(pk 6 18 0x47c0db1c4768ee9bb1b61e1b056f53b4a9873e58ef5e74df3443462c2d20e323e64f28a48268f2992db479f14ac958da76aaccc2bf)
(pk 9 32 0x308c7440e4f64697529458a8f4f9e4d169478ccdecd34a35948589ac3294448dc63e6606c132567d5f06a5c7e6e3a012d1b415fa9819fc236ea6eee86df4dd93fbca4d375af9bedd30304a3f978f2084c6da511e746f1a2881e8f3539b230dd123e619a31f336e9355fc3620cc65443ea54b9ce517d9ac3d4c0cef978f8264454a7635234f49a58ebe36ee92f2ade57437a247f0cdf1be1b84768d1e743ec2a51a8fd2edec29c44227631e40acfcdb1edd46b0a7111a973a575ba947fc5315f2f6b08160e23c2b773d7881b035bec75ae5fd9e687d9e11a341591c9f7133e3de27608c11826f51b536be711aa348d8f4c9a3546c795f95528ea7f4436e13b47a893e0aa5389da3ca2962becf95359a4133c5a23a377d16d6192c6b528dac5fc27ea68c578f5c0c1a0ac6a3d336b0d4a23e4604de46b44c64ba5444b8d08c1a8f7443f8f08d1aa5259eaa2e6afc6c8f6ee1ef32892d3eecdf5c14cf25b066bb130e3d0ddbe0d0b1fd3957c0ecf6ecad542b94a525a0af0b14f50a631f6b9356a7d376cf254eca737f73c267b131cc54805ebf7414ddf75af9a4ed1a7423f55ffbdb3d6a5ab1bda0d388e816f96eb2ff3ebf))
(br 119
(pk 8 24 0x1b57ec360acc5cb4a8dba4da57fc0d86ddad63e30dbb098d16d7c99695cf1557ecb21a688f9fc14ef04d1cc36626b7d1a32029351ba2cbf9bdb3d66552d81b7db771ec66cf08cdfafcb9ea778667b0e7c76cb910970addc5b1aa359a7c7a04dda3635aaad63e742cf451a972d3a058919254751bba9bad1bc4df32ff3e61694557c7a05c31acdc6efba97ef53e71c1fd9c3b2a1fe440a0f6ea955f599eae51902e1a8c8ac75567c786eeef0abd8464d55788feafa7ce2c3478f5bacf07)
(br 115
(pk 8 28 0x7aa9d104cd1d71ab794dec06e7c2805393e40790cb5225762b518e78dadf638460702868858252d92d1d3254cce9a38615e8bec02c77d37cbe5244db25a729b4cfbaa48e27a5b376e85fb357de23682afc5fa6aab2c33a2486d0f92dba6d254d61ac4bdd4b4d7ab850ff2fe47c886b0bef6e8a0fdb98359b86b0a164acf8918f57c02689d34b9bd92dba9fd73dad92582dbae586e3d8d6013d2333b9b8898a0d5f37b1fc7add070d31af5c131ec35ee86e163475e15e5b59a738e20e3e4726ad5e2dd488d0fe5839b56361b63a3c7b54955505a7c7f5f80e5fe7bb)
(pk 9 40 0x1cdd0f311a940ca5c447a951984382a537fcbf853440e1a01dc636b523e7c73767546620aaf9f2f15a8d6dd0366fa3e09a7f03104626b769c98e86a4dd5ca218ef4b69a30f469ae3a8d51a7d4a358564d0cc17640521a56a6cc3757c518f1a3ae6fa7c15d29f2330d017a53c622be3761d121bb02f64826b0d6964f1997c1f9bb755f478ec2673a564d5a1d16f3518d79acd0344a8c7a95a7cccc3ba3f9f63cd41bb9fa56e66e61291ed6e61ce797546989d344263b369e846afb756a9f49789341c2f98198974c282258d458477bfbe8153ce85faf91fb24feb9a27b2e8e21b1d468792dbf9cefa62b60ebb61baa038d7e17305988f9c7e570fff6d7272a5b203ad0ff66b7cb11b071ac66c72dad53e97556be184d611ea3a5c794d781e09acd8e9555619f2afa7f3cbf))))
(pk 8 24 0x989f5a2f9d3778a8c3b7a1db535f74df27ebe4fafc14a65e8ecfca75d8673a55671e06c748d9f104e8386f844f932b9ae5f01c4b8f9dc3acb8e2bf1498b5cbf1eb09dda8373d23d4cda37c67cc43299b5b633b7b14dde38b9dbac2623f97e160461e11dc79f2072d17c6546a52fd2e3a9f1ed523c8f2d654d78d8daaec735f093ef901d691eee054a972bebfcf1555f0c45b4b760e36eba3956d42737d2a4d05cb))))))
(br 154
(br 165
(br 136
(pk 7 33 0x3b81d8f4e4737b890a8d4127a4644c2c81b6ef6a5d0fe755e9b15ea628de5d6bf2c3a99ebe38a3f020bad783d0997768de67dd4fa8896a3aafd8c6765faf1128fda9c56350b7c9b0ded79be9b891d68c8d8d526afa05ebca703b757af2b8d55f40d53d24c09b55646a62455ba9807cbb5857323a0de3)
(br 214
(pk 6 21 0x1ccf40204de999c5bbba4c2a5f935c65b37ed4735ac8cdab3056936c8551b0e5ce309a046eab)
(pk 9 30 0x5327aaa72580e14430ad660509ab2c3028b50aa307388fea12ae5ad01641351b2c1ab5860e3d351f2076f8dc3a2a24e03e5ad43c741416572ac15093cabc64ad49961af95b52d47a12559fc5a148f81dc4a7a104f992ed929e1f8e03bc47ac7509a92a93954c6e35b0aaba848c134bace3e2a0aa565365948e9b990ca769c614755625ed40d8eaab37d863a710871f0959bd7d504c2796c7db282959f25ba125d968ff8812ab71b2e8c61b1e99dec32d69c137ef755bab4483438e71a3e5b974756281aa2cb599b40d95c7e18e56b19be632ec725dc69292e32a73723e7d3a6a2ab7c6e098fe0d1e8aa3814370dcf51dea5700acce25fc0805070ddccae9b4a82e5a0df5c6151564eb77102e1aed113968a65d9a8e5cbf56435abaf83fa3e138d53665064d57cafe2dd416aac51ad2e5d36f2cc50905a9731b8893d46aa09f14d94b7536d5f2382f98ea3d3460403a3aa94d365b25cd465c471c71a27a8f823ecf1b7d35bb751d402dfa318d9651cac2d07fc42732c1c3dc34b8eb14dc32f45bbd59be073773aa9d028af47cf951b152ec355f50b65d4e93ac92e1d8fab2325d20f9856f)))
(br 158
(br 125
(pk 2 2 0x64a68d)
(br 97
(pk 8 26 0x2ae5c7a8e681aac64a43a8eb5a27962a34a644cb6315688d9a84e3aa345a7a4d29d59ed3a697b63c79b30f5ed4694cc98a026953e3902c553acd1c9b62a92ac753d59631f8cadbc671e94d1a5bab65be8e875681c15bf89af914d187a643ac529a37486de8acd8a3a8e24cf7da1926d394e51992959a041b1edea1820d464f25d05b1c6fd1d5ad6f69e32ec50e9752a2ee382e3d420bae36c63aec78f43b1f36805cd2759a05422a71)
(pk 9 29 0x11cab1e829751e69a54a5361dcb0d79a0e5ca61e9d95e297e7282a3e8f972e92bab1d435fa8d2988f04734703cba69a5525f52b2996aacbe2ae5d35bc1d5f34616d592763a3d9c96e6039d29932047d3e49a8d278be3ab7d5a8474290d39a3be98ab5bc4ecbdb957ea08e6a5346c7b9bd474519aa4c89b1d2a62e69717c969b7d2ebd427ab5082eb9574e1e63c547b5bc7d473d5b9565acf51e49e6df5072e23853c75ce726f5c306a1ae217c2fd58e93c7aa13d42854e2a323f8651c6d991b62b7b3a56058143d128329a6c82ba69a54c43d59db82f9dfaa30751a9582c6644ca6decb3c93c6f1e8d46f8d40a1e5d31227ea384f5639a927a8d2b3cfa96f42d711dcd3452fa81938741a2a23c79574e71d10416f97703be5fd09d8e5394cf4d736d3cd3248e0b6f1d41803fcc75eadeba37947ed388f5423a5d7a91d68a60e625581e5629d991e71344f4552ef5e2f99)))
(br 109
(pk 7 25 0x21b387a0e4751b3c472fc6c67c547c0d532b96ccb058f6565217cbf47f1c81836bbe86386a0ca60e9567bc95f47c556b0db1995169ab743d05ec81a8e4bd7c27067983f180ae1e3864b72b660f697c4649c556667b688f963a0a8cfaf39d061a07ad71e16bd79d37d867146b5c8e7396ce35f927a101c298ef23ca8cbf6c8f64d606d125f5d1ab34aca79f59)
(br 161
(pk 4 8 0x1d1c6ade00ca8e96b5d6b)
(br 172
(pk 8 29 0x12e0fe4d388ff024d279114487b9f1f1c44ea52123b77ae891f356f2fdae4b9d0d5c61a24e016ba24279523ecb749737ed40eb7c7cdf6f604c5b0653559747e3a656637cde324a9b4f5af861d19f5e026d542c56e97ea5598d474889bd8fe6f5daf5e6765b5eb241adc47c5a6fc4ff382b68a9431d3b656637868ecbb794b50ef87f37aa2be549706c8fad586010d10d47e5e12324f79604b56ee970911fe35ab156ea40d46e58128fd083986c546b65ba3a9756556b357cce19d6df5bbb98384f6b)
(pk 9 26 0xb586ab19b44dac74681d024f6b959351e87f1f9961fe56c35a40c79a5a68332d4c73474f0b7038e32d1f5dbcf6b46cc8f97fc69533f647b1f6c95cac836dd1aaacd7f130ed62be5fa6b9cf6d18c871565860b6f9729ed4257371f5af2ccbf5e7b4ea846e8f21d470fee70ed530e8cf4f5c363526dacdecf933ebe9530f5c64dfc639d7c3403d591aad67399d6ac355a6b2d42fb1e143cd343f5bb15c6896f138b48c95c7dbc1a9651e896ea8d6b5ab0c95e31eaacc3a17af6799dbe31dbc6fcb47dbad91f86fcb77b38ab2f5e738cad5c63a0e678c8aeacb65060d191b27bccd771e32d7eaccb52bb5f0c6ce78fcaef22b31f470caac1cacc78af86a3c772c5fc08895ba0ca69672c6639cfc160967b9816f253d64f5e307fcb472551e9e4ae048157d5cf533d5f1c73cb63b3ce24705ebb7b6a9))))))
(br 159
(pk 0 0 0x0)
(br 158
(br 171
(br 111
(br 204
(pk 7 21 0x67d31b6193591bdabd3e4ba6c24b877cb32fecc347cc3d0b2a235f999c2b0387aabfa7d9c87ef216d58fe563e9e8a8def14c50ea763c3382a9753de128a24d787f1e1fb4d1875ea6a3e5cc795fbd9afe222e98ae46ab30fd1bbb3996d7948fc3bcd572b00f1ef0e2956ef6792f)
(pk 9 28 0x5182c9e85dd44bd91b9a56f703617b1d57cea070e8cd9a057a3a5ea2c3036a2eafa6891934756bace94338f05632359e42c81d7a3f1afa991a3ea70a19bdd1e164e91887c146b2e7b51eaf8a357fda732e9ebba81cbc9a03d98bb1e6dd2816df10fe5806c135eb33d23e7d0a4d518cf30f43d469957c6a445bd8dedbe0bf67bb81da675d2b19c2f67b0a74b5c749715793ee8c5f7d0be3cc16fe3ca3dac663e15d3146b4499ebe2ed28f2d718d2e8127be902ba2fcac2f76e4e52bc16675bb24a5da5ec0a5f2045f119f4d40bd233bc93c1ecb19c6bc2c3f8902fec67fab72256ebb0c44fa088bd8d603d9cafdb80e7b14bea089bb9d57daf28dea7a1d29e8c54b7293210d91f070a5d351a1e0781c4daf857ccbf4432028fd5f293d2eb5c7417deba4641489fa226ba7ac9c83bca2e8e4fdeddeca33a1e8682b2f05e166705791bf9651cac698275e32a729278d6792ea2bc16c7731d3ae896a3eacdfc69c504c88b8881c752e8bd95f3da54ba94adb294299185605795e8db3f0e407197b63c413bd90cfdbf966db0fd742fe61c88982b722b08ffed7b0015fa4bdae68d2af414db1947c2ea5285f8a5d058247b0e4db598c8eabd958ebd1e8dd5bb))
(br 106
(pk 9 27 0x1b6eca306b5f22206c0f59f881d87e9367e3cfe71e56ee1501c349ac306be275ed104459fd8d4275ba8d7a3ab778dd59f614f11f4d41569574ea30aa940e19183cbacce87af912f270d3ee043d688efb44dbd2f70e347d59a95f9d867a857a4c47e374eddc2a358b5f72ca7073278a9c64f7443d4d10fb75222977daf4e504ded5280ae9c0f7d0447b33bda6d9ca1ed2d7c19cba33c4d6330c89c9bddc17b3d3a9e43d1561eb9f43f2df10aa0488bdb2b0cc6a19b0b2332ff3603f4e15f17b82a271eb5c077a84eec9b0ac64c4cab4baa768e8d5f748a7318505fcfad7a8c21b2917b75e53844446948dc9c3b2b0e834235282b278cc548f84e0134deab71eb049ff41a64f226be8c822a52914cd855ed17b057c56e29538e8bda349a97192ed594aafeb717ba323e17ef44711095ba8f6a50b30dae2f9dbd50269cd9f614a7c24df884e6b2f)
(br 91
(br 66
(pk 5 15 0x9cfd996f2c94146a3a69b0ca69503ca479924f19)
(br 209
(pk 8 25 0x174e9c7da727887bf8e82ca756938cc3aa43549d6ca30995f2681ceef45d3ab09d8a320d01ce9d9fc9c0f9a63a31a5d96930390ca7fb528d57a9527bd6f9c5d13ca4ecce8578251b9b638c62f6331fdb8a75d04c9bab031118d5f039ba9e9bfa7904a46343c9ec7031195059565d9652719af5af3e853c449eaced4e5e5d3af03e3a1dc507736cc7bd23e6f948e851e9af5281d2b0227b5c649a3d06828a87e13a4eb71a81f7a88946cfe04149329a4e746b9f8c62a6d83b0486b74af6735e952783cdfc18fee9c7482a493a98b6ecabbd03d2af21f7f68d5f338f52a099476ea55e8cc2a0b612981e5f)
(pk 8 34 0x17a3d44292db88d5d7d56d7297b4cec77628d29afa1f068e8bc973314e042a6a2726a2f5032de15e17eea658a26a0e294147aab639f20961afbe9cb27ddf3876a28fdfc28db8ce545ba88561a84c2f0be6a5a0ac746615408f2ae83b85e3d66d1e099db5c74675be26b8aa9d8e074b26d974fcfa1ed287efbae139be0a6703a34a62f0a9906aa2272a33f33b5c5f2d6393e6cafb0e0723e15e6bd2aa5618c946ba0acdb078a4db413386667fb7911a3b3d17c3d0a3abda6a5306a36dd47586bf0355619bc415c78affae394c78c7eea3163c1c9cb6cbfbd)))
(br 172
(pk 6 20 0x68ac6b721a4e5fbd4fc9e4bfa3c0e17b44d59c64a46523ecb687e880e654a529645dc5f0793917cd4bf37523e0ea283f42fd9c2a62d9a5958cc39481e91298ce6d8582466f27dae8a26b)
(br 161
(pk 7 29 0x17a5a9c8eaaf97ac75181f56469a93cc72f1ea49f70aaf1cbf1eb7f3eae944114bb2503c128d93d248ac2b60b1bafd950f4bbae53051cd9b61390fea40fec0f2fd563d672ccba2a23fed7a1536de452fd0b29da3d05b1cba2afe80856dc2f3331c011ac13691ab63afa304c8274fad31e454fb531b60f1982c4d8235fc2303cdf0682c6682cec2a5d13da5b959f66b)
(br 160
(pk 5 18 0xd73b9b6ee5b4ac0d8a6046692a70773c9d7a95bab15840ea3f1)
(br 66
(pk 2 1 0x12bab79)
(br 86
(pk 8 29 0xa76d9267431ad97752b2534455861acb8dbf530e1e07a04b1be8050f519740ef58d218db9586312936161ab3957918822fa74da8c16c8d84bb85f2b3146af6a940f90d47eb2707e5dcb7ed063a74ba9547a23343d2b03e437aa0b4c832436f45edd735c7b40bd5f52b29d8704d7aacab6749791026310dd944c3fa55bc8bafa7905c78d3046f9c795dc5dd6c2f204b6f391fd8c517a5657bab068fbd9d3eda46d709d5d4fd491b7d1d83e87977498bbadaac5ef54aca7d7493ebd5499076d78930ff40e5db7)
(pk 9 27 0x1025e3d47bec6a4bd9a4dead75287eec3fb73dcc86678e28bcecebdeea7478160f0a8cb0d4ab426c5ee9fda07d89a1e937ab5d02fb1a96b0f083dce46ac3528c82fefb045a65b96665271aa054a2f49194df60e3b16f8a04750d4bdaef6cac9e5b83f9cad16cda4c45d49cd39e2056c27cb0c752ef5a317fb85e97f1dc880e9e14736f51a85464112f039b6b32fc7ff635ea503df71e26c848cf4d464df17d5b5fe8ab17a3e247a10578ed1d2d40affafb9b17b411982d48d7acc5edd596ab57cebc2a079494c15fb2fc17f05bc8b72b4eb71d29a45f6527dddcc52f6ab29c23226de55192fe8d87edf255d8ea966c761105816319779387f0f0685ec5b95150ec7ff4db49e560fe9f5cab1eade04f6bed569158c111ec9a698bd9b63182d2a3ff53770a90c17f35e6d82dae3a078d40f9492fef2139320b09c0f90c17f35e2fa749c115294a57044af152681d6653e5822f5559994636e561dab538cc1a81414fd1)))))))))
(br 161
(pk 9 31 0x2371a69531ca2a76959b451413ec1acb6bbd5e2332441a6275e40d1281e6d0ec76c360e7476f6eea3d01c340daad9636eb9be8d0efa8a3772461733a959e51eabf14711c1ab6a3c36b9d9be3ca5d03d391d9e834a36d46c1339597f3da5d8f11cf5eb68d9a8e9984c51ad94aa6fc4763d468d49ca363eb43dfd1535c0bea4dbbb706b03a3992f01c621b40e8f97f2d944df2f5580f863d33c51ae21d0acdb3b7ca332e29a343df68b25f9ae218ecf304a4a66315b03c1984ab73a5bc36729aeda952f4ac5b36fd5e8a34ad1e74c81a131c634fa0d075e973a5e7c82b4709c3306b104c97af82ffb69659bda36099ca794aa3fc4db08e5e64e76e2a3cfaa4c470ddddadd5f054b8ccb582abeba69754ac7747769b40d9e4bba391eddc974731154a9788ee60781cded1f9606a5d6cdf351468e25d1cdb7d35b8abe53682693559e8fa741f0f6fb33a4cb695a57643b366994f44d7469b51ecb37ca295d280d63e44c74da28268872bca9c84e1aa5a5d2ab73686213d7ffa2a1accaac1a099783592fa28e0d46c6556ec754dbe552af4a607b3)
(br 111
(br 177
(pk 7 21 0x1e6979bb47a4e6f81b0fcbb966bb99993c76a249eacd7c30869e52765c46c5f2e08a953ec3285dbc4a5ed38cac818d22607799ccfdee32d255fca03bb022f6ae92b2e8fc59975a68ec9a304d915)
(br 165
(pk 9 26 0x6466f65b7afc55281cfac471dddd969f24d0f64e0be94f91d2791ffa609b033751db3a51d606926d5996df584c57a6d9710bd681b268a94a3162adc0de467c8ec549b5f294622a95a870c899f55af4ddcd462bd5d368a9c897c8c684a5f51d04b14077fbf7e2628ba15314fca25b7d3a46005df30c633627306caf9d339e5816c295ad1d802b56efa6205c0beca41506daf16c665a894495494c2c5d4d14d08978ea23e61e606cbcc56227fd1d477c401d9f77a10be7c713501c9f17940cdede38a0abe5eab3529ea0d968d4f415c3970f52b50a7c95adc134635945f4976204eccdb1aaadbe05744b5f2a769342d2f9704d66268c58fcb9e93e0ed92f03cba21b4ed2d04ccefce95bd7a7cdb5ea847503eee4ad3e6a17934754f8d40f494cba52de3639d3a36878d5f70c6ee2a76d93a0d5dd599)
(pk 9 32 0x8f51a9c15a05b3ae0a690d63127b6411646753e82b3763a66c9983dbb7920c9cb623e0eb49a0f616079857567961b27574b42346cebd6e93b5cd4646edb2791ad7c76353d11e8af62fe7ce494a52e9902252d8baec8ac727abf866a54ba31f3467c21e494158bfa2bd8e68cfe5fc0a3b1dd1646a763a8ded37b57d2b358d15b8565fc1b37ccbf9d8b5bbd122bdbd93f2cbb5a229730a7cbdb2c81512959d327cf4353c5e75e5c9747c8a5b5bb48e83ba26326a343b04b566cbab146f25b2d11b6bd1f33b55a56fa3ca3565fc0f8605146ed74834e2f6053da043a3f67029ac31d598656453c95ff2fe1fa68b5e8e5814a7cb938fb76afe87c673d32ff861ad2c8bdeeb39046e0a8db3a4c35a503399aceaccb63d55b2cc97906f48f259ab05a103de11d9cf43e16b71d32d8f512972eb64d91afba99b1364d47e3b687db28127ce6099d0f4baa5dccf91d8565383c02d23521b643a665d3813bd8a063928d896c8118c6afa6dd52c82c89a0b665653a0acd6ecb8d002c3cc669fa23b051ebec3bcf2fe25cce66b4cb47c77aee09acd49489adc9da2349314aca74f1a8bbb2972d32689af2e8760fd03f8119e8966353e60b65e4bdf285915)))
(pk 9 32 0x5113f02a71ea3e53fd857d57f14e745d8176c32e998b2fe762a1d47d4e4d7d08d875634777a5027d1288cf2cfb3ef2e4ed72f7ca6916453bb5282b7d8269327a8496f549c3f811a96eb4110d58fb8e20ac7c757881b29147d42f9f3690366a30572ccb76689eb5cbf50be503fb4339eb14e22dc31dd0b49bef6af415ae099cc0acd1e638ad2f14fee974b25da3bf92e0241c94a36d3ebb6ba3423fccbf0c04f4748a82b263dcbe94959a8e22d015e88569ca5d94b81c61ada4af534548d5bca21b2f499d9d2adcfe50f459320643ab3154982641c9799469cc46a0112e4e95a057a5b3581da20f0cec0ed2d1ecb607b169d56d942464504c6a7a1e808cf6e6295991d40a4feef6a35a5b61cc54665fb0cf486932da85f6f155b641302b33a2c32581da52b2e98a4a946b4e5f64303e336c9a600fd3f303b234e7eadc155b2f5e8d418cbe042ff51ef02bb94f27c70a719efe4b7d0494b4db0490c6bf61531291ebc87e4984d812900f424d37b3e41352abe06c1640f966581e4e3d559ed78b2cbca1f94b7f75ac33daec18d3f44812d7919975e8ef5cc9767989704b6150d))))
(br 170
(br 171
(br 165
(br 198
(pk 8 24 0x1a2711c50bdcac8c6a44cc5761647d37746b5555587f0cdcec38b60c76c8d4e643aff551acd6a55c99266482534e36b157a61fe2bf2fe29834bf885e728cb456adec5b2cd4d28a54e62fac880ff12dd5af4896e0f2bf4e33a98cc3f8e52cd29482c3f88ea70833a52d8041644b9e544761d3c679339d3903c5e8329bf38956be9e241138ba9fb751ce6692520949dcc2d91e94e695994e5078461fb2c883cd546ac52d91c2c73a723ae87e68b9c1624fe99565ddd3)
(pk 8 26 0x769b1961094b62dcab3b7f41fa23ecf5fc77063308f9fd6e43199be4f0d4a557c2b6a324f357d665416ce558be2bc6fbe80ad2556ad16f63092a179fd56b76752357d2c92fe95e61d360b3f1855f55281ab26f6826fad59cd0303e439505d38ce76087f456f5f38a94c382d579e1fd442d789352b5536acc6aafabfadcfea75d2566b3e89c95de983e5c56a3fc2b70bb51f037a20aa78ed1f9a36a5e2783e1beb64e9302251a94bc6a3ff50e386cc128669eb71f8c8869b2bf1f23adc7eb42a01f375907f5abbe26103e7d957d90d234e0ff1f48add6a0bbd300f51ad12eb4bd2567064a9596471f7607723adc2fafb7b11fc227e637c8ff88496ac503644c7f389d9115e9a8c8edb1136a72addea44c15a4c7e1af27979ded6ba209598d4ba76e7))
(br 179
(pk 9 27 0x47882ba43196fec363f559cab3a741a564f36d250f325b4d9c59c7efb6b9a93cab8f1a31fb1a9d0443d9d368fdd40747e8cafa8f7f03baad461ca0b888be44b319c27b4c53fcf3db7a01e0d1b62abe7148a596ea1ac78fc919b09db65dfa2468cda5b288ff250635a6bd3bc9842edaffdd2d764a3dadd065d05b231f99eb4048916cd9af5b82d852a01156673fa54f27b6f467c23ffa95a919d057a79229b68795d249e52013594630d18654bed3390d9e0e7b5c4d71391f0768fd24c2a506a55db04075a0133adc1ef0ca90fc40b79149a1fc2a4a6b2be2d8309e620fd33b4b7f19ebeb7059b67d3f5596ea233bea3ebd804a4d2f21b61100825ebcc4385d4e6e22bb0e2e9cdedc28951987114cedec072eeea0385adcbcaf8a41c45c2b3296dc162905accc8fcc3aae5652a3d6e0b559bdeba39f6418bc1ca536e7)
(br 189
(pk 2 2 0x2ae1a7)
(br 193
(pk 8 26 0x3c8fd6aab37d6e4515cc6b18d79fc3f4728ebed3f10771f2e2aea2935a0d54322caf4163e77942fa3c2b5e673afe257845ea329cfd06b7559e59cd2789f48c2c80555465abb5f7cc2468e110f8feb76ea5dcf36ca514dc5eaa723a3422b8d524d1162b3e3e1f99c42bc2ac4cdb6fadf99e44e2939d3834a29031ee442bf2e5e35e1fe12e93c4f29958035649e44a724945aa61fbc8175ed07a21bfdd3d100adc2322bfd47b219e4b512ab16a993d1f18b2e332b41f8aa8664f0d072240e01738ce936b93ca25d039c4c2278f)
(pk 9 29 0x1a2fa0bd079b15060d8a7d48a57182472b0ce54f58da4dae5b24cbb97cba23e1f01d068fb14fc62fe7418cb5d049e19a923b39ccd61abeb0da48be8d931147197ab5cce9541e90fe550e597b18cad4e203df636358047686b2bc5b9516ce4827e4b9f56e925d74e62716c18a8d35f2389e0ebd1f8cfe28fc78473d8fd8ab56469314fd34aa3c665b692e87b6703c2ad79387f5296c67e9770a622611033af29e72330fcb68e30a38a7ee29cebf94ee7bf88e526b30e831490c2f01c95b55204ae986c661bd01c667409cf01faa03d5d3956e68e7d0ac03e1912acab73af8d5266f6b77141e936c1281dce3e9d3a4c33718f01e293ef7f4528e7ac6c86728477dba6e26961c531e8336c8f7382b9701e01fae8e077da3e07d229b2d8c68f05c3c671501efa5d2f88e6dadc862f19ca7eb4a56738553c7355d7d89824b6879a63f5f382cafcac7b3e97c529e079ce08e0c1587e2ab72e809a506aac5479c54ed7796d)))))
(br 153
(br 111
(pk 8 26 0x1d9f81eb559a945bcc14b603c5a7b3bcbbbf969499d4e296fe61cfcd21fdd7f30531767316d44b40f051c986ccbc622f323b6d0fef218d4f1a0c38599c32da681d1acdd9e4d96fbc56e3f19cac7618d1b0cd2a769e4c39e0ac1c51bb198f8edc56a3cd9a36083cb3bc4652e51766207a94ba8d8f0ecf31b310bb85049e8fe28c6348d0a747b9785abb9ce9cba704f74fc2615b2bfe23ed4e7f5d3c82988a78d8f1507e14f6ee91f6bc972f3c81de8ca50aabe9737cd7e1f28989132b05cf9852e3591ea3760bae6896614e283a25859eecf17b8a9be46eca4ed72885346157936abe3b9709)
(pk 9 26 0x1061776f2ad5270596c5e156baccfd366bd4a35d39492702b2724eb3a729c5ef2ce61ca25d0b4baa70701eabd5fc8d8d8f67119ccacce81fdd34b96ef712abe15286d9db633b09ac3193949273f5e944ba950129c61a735eb703c0fb459c66014bb64ae4fdfc5a153ccac072d3ca98a6dfcf064e947270a8e4c21d3f4ba4e6f849a51a93854df1da4e5e0bcfeb734f48ea0ca2a534cdf3bc21d072c7b2d7279de53a452cda4ab107fa752010bbad1ed36a72946c6b27970f7150ea4e1597a709d6e07db287804ef1069c1e6149cee8c82a77934eb9a6054fdfd7a29dd9c474c5270081dec6d748b77c42d29619709c3b1a9f3c5be2e838d45b273db04150f3c8480e93bdd666d0e8d2fb2e82c1d36b1a1eecf9a716c692a8f8a93e9e46d1a3adec49fc6564689cc3ae4ba9c11c9ca4bc820aad36927959bda0dae0727b7ccf3))
(br 165
(br 135
(pk 7 23 0x538d1ab4ac7eb49575efb050731156b66d227792c0f26c65f6a35221d392b6bcc07788486709a30f0e60ea55a09448bf3c6608e0855ad325f81ed95b0ce64540279b5e292b844075d14f54fcda05b0e75e0a01d68a70993d5569294be2196c8a8ef5b317d470860e2f4a9bf8fdf6a8cc8e4a8a804234121feae7)
(br 163
(pk 8 23 0x239cc119863e8e67da88eb65ebd319e9eda4bd992e6a30a3fd8c20467f8f978d4dabd30becd269e5aa722a4cb6bd344804dadf3b339908f979fd111cde31ff5e0471f5ac8e0a6fb7b1342d3147f47009888e9623ab9788e9f2e44586c966cc6b5f05e975aa3192edb92edb0ce7d2197655247e572f368056e4a9da590f931ab9c53cab99b76437edc8888f6605b68e7cf09184cabe27)
(pk 9 28 0x3038f81dcc55d28182c97493273b30fec38f182129f175b2f1b5845ffa1b5b97cf0baa4946955618d8838aac546c3b84a6f69f5acebcc7d78f1a34446478a75f5f314c53eabb3cfe4b8bbf65384c41fd75ceb332318eddb25e598b6879b63f765152555b9828baec1c3b0731a6cdec3901f08f4d1b37d494a67c9345e640a5d430255f6103ad2abc5f9db23d352546cdf2d3e45f2a5519518248dd7ca6a4a6f96af2846d1d75f4ce6d7a9d8ee0d5f29acde34a3b2c65d473233b3f05389beb51dca88e5fad88676125d31deb65136d251de128ecc6d03accc88fb2051779a0d1232b432a72e239ceb319f94c5196ce7d3954e7613694c6d6881b2f2917f599f23d352529a362f37d4a59cb934c80f9ef942b06d6ff2f55b2430561036af68913e244586c4fbbb32d7e567c98a3c2f54b9bda3e1fead5f389ce9f35)))
(br 180
(br 135
(pk 7 17 0x14a5c15974732d6165ce61a1aa694c57b758a5b9125c4d5ac4631f075183f29739b4154e191aec96a864b999a2b72a16cbbc8da290708cb4bf7ab6400a6da54cad50a6952e639e4a8a9ba69470fe7e23a91aa5447539681f31e64b8d54e5a64e7367ac1344541ecccba3594a9dcc15ad55f4beb835a3fde1)
(pk 9 28 0x1b63ef55ab7f3748e3f11f9a0f0b64c5afa965c968794a6dcd06cf4f92ef2b33236799c8fb3cfe6f6678cf12e70733c9b5df699e1f89a0e7fdd0284667a5db8cefb1fa3ee6a7d908eba912961f33b4a6dbb4667a3eaf81c6310f877a3a9414c5a4a5072e0fd4e6d52a8cc4d7e7ee92b67ad4de17641936343b1ed767f0d1768f865c4bbdb76a0cbca230c70e78f7bb751a356a39294c9ed34b09d8e7a52ccc82d3ade5439c63732260b6ea5d2c8ba6b076f298425ae9fcced252fa3a69b6ec7c35d7d2a6a2f8ed9e3336a6cfa9ee6738be3546d0f0e75ddae2d8092c5f695a99ef203f643bcf87ca80f4d0fe4ab642d39f4c87962fa9c9ae96b1a9ce723be5223bc8d95f687dba92dba6d52da8efcf12aa83512ce442bfe92cb46a32c94bab6538ed2fccfc3f87f8f99ff497f2e995daf12b3f887d6b26ce46be487fd20b0ef0b5a8e98fc024658d9c3d924a789fc0b0e7da4be64af750b71f6235ee6a729d115d4739a9c4782923278fe96506de52d9752b4aad5369c9acfa7d4709cc45b5d1f8c9f5de83017de115))
(pk 8 26 0x69314633e958c63505476b98a3a7de25ab71e798ee441da19fd487654123cc1a6dae539718be4056eabe8e62e7364163414a0f466d1993cf925d06be5a06d1d368329a4d1b847323ad320a4297da8f4623ad46c1c61ebeb1bb3e522952bf9e53468cd503e751a3cb41ce76146d5f4127f3dae51a7a3a55343cf3139be0fece31a543d98a6c162d0bcd6343ce7220507c5b84673313415850f314712eceb64b8634ad8a6c33cae94794c10f983a3c29279e47d51484ec9a293820134661c151a8fae1758bda9b58d54126d48b5dcf271b48d0a5f)))))
(br 171
(br 94
(pk 8 24 0x187a0e92d46c9a3a939a9ef647cb80ddb89ef95383fe65b1d478d6419b416f952693bbd1e2ef5c5b57638f58f689f207269926c740f49d4e5208b1c8f995e81b2b82fb8bdd26737d1ec72ebf7b23e173cd20ef8883ffbd9749a9757a95cdec271eb492b1c2f2d98e573c9872796b4a9d1a6d47c07ce231ff1518cfcebe13b5e17e7af509cae44d6614764d8f0bdf36a44a093d7a8105b0cbe2d16a0ab432efe934bdc36b8898fcb95f16bf9e3ef567a5daebda723e0d8340b1e7d61a0c65f2539ac4f6ba0a0404fb8e2ddaf3bda92b8fa151b61b982d024f5e97d77)
(pk 9 35 0x136394ebcfe0acded9185269d9f6751db88cad63e6da8c1134726c7df632bd389dad546d78633cacf15c591a2f5761dc9b26fc44e78eee478363b910c77a678acdea35f7058766aa32f2b3ca077687f444015bd7c4a064d8f86b573f91f0abb51a6dadd7ab5af8647675679e86d57e3e0b5da44522f93dc9a1af4d64611cb89761adca60dbb91f894882cba474ac39761d7b48ff451a1ce787d76637a8e86c2b49c0863cf0a73bd08f1f489bbbb519b57a5f08f2b323b1db682c783803ea6c630e0465653fd0e54633c1d7b769e23c777552699d1f51b3d067cb5f6a7abecc3cd9f79a345a8268f03da66cfc44b0ef7045a49587d069592feae67b6ebe5230d26d8c9e555af41c4a35cc3b9f4edce5925607f7a8ffad7d551a3a751d93614936b60addb5fea3ce7a40f26b0c53273c8ed1c5f2bd7c76da55324907539e87a9fc101dd86a7a1ef317bdd1a3a2fad644414d0051c8fa7330fd36e62f03a45f6b7138113b194da0c08fb8be8f6b8589a76bb8e01dea68e7935ae63194bad4e252df))
(pk 9 36 0x2d65301c0d0536991e88fe5e952fd6efb4130d4d6b30ece042f0b6da089c7c8e3f2f8fd15ace72a038bf2febd31eaed6ead429a38e05f942fc30b27127d8f430206d987abf9714ef41791db4a6b7d701ada8fa550413498d57abb6342fa37d02f0709cdf1eb1ce2f965da203d0a4c6247c2e192f66950f57ebd9385ac504a4149da7f1ee78b5accbf9399efb25d1f0e9c26cbd511d7a4f3897e8d50a7c7aaa931aa1eb353b5d9e01cbe17f453933a7d1f2fd0f55b59ae97939d0351e2f927bd17b5cc9d81e81c22ec1580b0761c9e67ad5391f93054f94c63b17894d3f869b4184eaa599f407e65536c1662a358d1dd8724d3e9a8052b5b94d3e3437863bcf5a87f03c9cf91b5867a64bd196f8bc4487507679951be52223d37cf957d862f3464e3504d6b9500e1127c7aa35aad09de2aa9b41bea9c5e7461d263fa0a7d6a4f8581f7)))))))
(br 146
(br 120
(br 159
(pk 8 26 0x5ac7d0516fc8ee130fd987228d67948adcd9c730a2dbaa8f5ce61a0f6915bf351b7516df01cb7d137d9e4c41aafb1e5ca472d26718eb9d9cfc4df149acd7319ce9c538e19bc9f6963b7be243598a98a4ec6b37c88b1d2ede459e4fe5b92ede124bab235d112f193b1e91534b716afcdf448fe328337a2c345f8e996fcd8e6b8e452ef1686a2d064b697de10c59b1fcbc975fa5bf304b0839b5be5468c9bceff8f94c29c94b797ffe47c6fff3314b86a8d647e2c763d970cda9cc6dfa8bd70363fcc3f5bdbe379d868126f797b5c47935c25f362bd7dacdedfd246b3c834ce09268e8c4f7fc7f2ba467716a3c70fd44826931ac7d6bf7)
(br 155
(pk 8 37 0x735cb4989ea5dbb9dec0d8597bd2c8ce0e895539eb8b54eaded18cdecb913b9bf33b6380fe244ded00a35552ea57bebec50f4e86ee201eacbe38a2dbe5739cd9cc7b1f0f7af915163addcdcdf4b2c71c41ca65744aaa6df61255ee8418386e11e253ab6bafc8fd19a5362fc769cc52261c5ed56451ac450ffec5f225bb5607c70de2c6722cfe4872613194edf2987f8f8c3f692f75718a18c506b45a2d0db7189270a2d49369e689c54a3525b0317d5546dd3a46c3eb719ce9ee7f22237b7cbf14eb80e2f9dbdd6bbddbd897fab123bbbde0d286d16b755b0fb5ded036965ba9b81b3629c6aa57b8e63efb0c6fb5bd7f980e371e9bd1f2bbc81a3f7da481eaf9e4bf559bed7311ded126e2ff74c753725e55dacc245226b59bb838e80ede03c7c1271b5)
(br 109
(pk 6 20 0x7e95ff5c53b9877d9b6610929142f18e6cff4b3dcf41ba5ab392ad36acd1e3585f8e916819d)
(br 119
(pk 9 31 0x5313930cd8ea61d072edfc2332cc8fe3beef79567745a3d8e1de5ff9c4df0aaaffba6cdf479872dff2e92359271cf7dfc3f5f954abce1e32d6992f2a8e9bea55a9c5bf97f663997a18aa5f1a5ac756a9b4eeb31a7f97caf163a4c15ab28d192290d1e717f8fcf4038965fa35f9e65e32179d39d530e09499ef593fe7738a3f0c3f3cca62ff759b7f0dd8e325b868d01cea5d1ecb7fd5849e6f1552f098e64b23afbc25e658494cab868f63a2d634eeab258dc7ba4c70bc6fcde43380f56f79bfcc91cb63bfcc39fee27be2b251acd3228ce71fb4493c8d1fc9197cd6af7a2c7b1f29fffe11a3ccbf37c3da534d1e61c8a448cfce2897f97871c2a61fcc2cb1bc896a777f9f2b89fea61fd367e8930e457d8c68ffa52912f0e9ffaac7f57f58c6efce670fe77479abc24e6864d99a24675330e29fd87f1bb2d1e913b4ee52ab698d67d2992233672781f34d12fb1ac87a4678af0dd149b33e385e1f84bc8fffb18c7a6f64446707036ddd228f17b37c6b639874ef8a6104bfea87e26b442caabd60914d317b30e9b219e46b8df16f)
(br 115
(pk 8 24 0xf2d6938a3cddef2fc389b97d6b49e18de9a1796bb1f8fb1ad222f6f6b93bf35247bed2c6ffa4f0ed68b7fcfffb488c66be19ae5f57dba892594cbf7d27cb992948be4b27ad66d3b7daa7f8ce6e1b979b56b3a291bddad66d2bebf2692c9f6606368aa8e8feb32f388beb1825ef8f5700e61fc73fcf48f571b87a5ede7f9ac073add57eac2bb78dfff9645934a52241bb1db38b72c77ae26a9b1c5a573f35db49f59)
(pk 9 40 0x39ba6d6aa53dc2ff30f4fc6e1b9a978251e61c35ac1d4dc7a2fcee3394a5ffe7a8be8d69c367f9ef1f5f93b9bca5f590ff83364dc599c0e3f067316dc8a839dcf516091f424d3218eab1f3377bc8a964d798701f8a011f4060c378d19e2cdfff553de3bff7120d34558fcdc0fee5ba2cd78eaf69bef72695639b53fdcc63389140206dabc9af77111e978fbe2729c45e8b1fac63dffe0200be4019dc3ffb85fed19dbd835bb81b26cdad0043f37d70dc7e93448ce12398e7e9ff55ae35a901cfa6ed5eb19b64d1ad051f04a9867f76af29038ce6e9e61f910672f5abc4e2b55c7f848dc1a911abf393c676d8f35786ea6af3a7e2b74da2c1b369e2ced73bfa38ff9e3f2a40cf1b1a4439e1f1ed12b7fab1a2cdcd5e7fc1226374819f86e120d7de11362f52b0ce7f56a087eec7d3fab99d224339adccefa57524d298f1fa9b3b5a46fce0933bfd63c2fb368dbae5ba7e96f1d8e6637b87147d87d6bf5fe071e53b1fbed6f8455f70958c761a1fa686dc23fd2ab47b7b755f599de4bcb07d71ed94a25630e522fbc2331ac13258eb9))))))
(br 180
(br 102
(br 119
(br 133
(pk 8 26 0x7b80fbd47e69c56f3de55bab31138d2c61301c2b25deba21165566f53485609b0c8bfce69b193639af8de8b1fa39bf92b8a40e97ac48cd2f723c2bcc32c6c36f599b41346afc159eff6184a712688cda5e50e4114e3babfb18dc14772e3d74e59031ab32c613086eb2690ac5347c0c3a601ff144a7281d2cf7b822523bdb8abda2d5f23472910ff2a6b02a58ff768d36846fb4abde35e97f737804d7f63f1aa11d2e5284f0304aecbf43d54de743c6092f7f7dbb6094e2ed9be2d5ec0bcc7f87c6e8dfa5bbaf4c96cf03a2a45fe1166cdc9b3a0566faf9232464df30bfd32a4d8e48104ecc8fabedd0a05fb67)
(br 106
(pk 9 27 0x2bae918ddb1935ec941991d5e49710561f4b21ef8c1102292323fb2d2cb8ddb0561f82cef68fefce971f3822c31d71a0c1302207ad022ec67814b235781e1da9642afd24b29306543a648fb46320fb63f8222512a7b12654f2a59518e46ed519872f70f66e965feaf811e37e7564055e7b3a7363380918f77cad5ea48bb67137dc61dadd692fd06ac9d301f37074f035e9aed7f9bc29db47d23963033cb9e1c4ddfe7437c7d247b7f8e420fc49e819b64a1da0a6767ab25208bb75fb1805d4aeba7774946c3fefe32f1044911c9a66dfe954b3032fc07cbf6708fb7d2acdff24ed36d2fc92c953aa303bb658dc46ea75256aafbfd065d395e317fba01f9537111cf3dbef161041dea9758c633d8cd9eb545b74bf76c8981b57dff8e4a8ba61152aab03829231f3a1e71fd1f78e6c3b71128de58e2d2ac744566079123836262fd260440c1a6d9ceddda1cd7b)
(pk 9 29 0x40a4c1095bacf43d2a7ac925a76828de0b027bc18c896520726b759f544b3f9f98ec30786ef73a1fd023aaa10329a6d7e1fe06008f8a6f7f1d0ea29c50f056258ec08c829fa48c0f618b4ffabcaa58ce292951fcfc9edd2fe2c8912a7b4de2897aa763f412a88d0209c1a48c9b1bf4b1657b3237c284b3f0cd5fcec315ee6c75bc1fd14048c9b65b749b9105b1b1d9ccb6bc3a249591f1896114d8ccda92b51b92605964b33e34810a058b17fee40c1a5c64b67e5d341b7d86e322d69af52fe4cf25fdd966b1da05bba38c365d33757f0297658ce148d856c0c81832919ce8ecdf5904b46055e967e6bc0fb8f487e44c8a6d5516378225303de25fb7f45292448a4d9fcec459c8f6831a6b4159c1bd9e2433c6765b1cadfe367b5af19e15e0a7b94a234582afc2fe94651724a568a48446f9de78158237746628659cd794a3537565492077181b1bb15540f9e3ba674d96c39c719dbf8769a682089c746c74b2557aa0c15a2a2c1748de3f2de5adfd1acf4589bfca2a0c15ca088c9f9a32474894d23dea572aab79be3bcb1b82b8fd)))
(br 97
(pk 8 35 0x12c2683ad4ec136f7382c08f62bb6b1c12e2b2cf10692d8ee6cf1feedce08a2f5d0f0fe62eb9986f59c1628257657b62dd31be1e7d36d04d24148381fa86638c0b1e5c835439c114b2afb032582c1521ea6e6f6bb89d2bdb39e2a68e050cf029648aacd7b6395c758a520f08bae975529b9a2cce0bf48183192066c6e94cbf814195d36c422bb68125fd54ce08a394b1d169b44c4578b9a0cc0cea6d8e524b33a497efce91bc9b53222065d6d2afb)
(br 111
(br 20
(pk 6 20 0x695503cded73f9ca5728817cc633ee24e6ce29b6abd8089fcd7adc63fa71c586744caea345bed88f6c73ef77)
(br 53
(pk 8 28 0xd786a0547cebf2520791f8102bbc77f8b899cd7e3813bdf903d0f04cb554de350946329b8ca5f4aeb733a2516e7117c65333fd9db3db3918c6b0599d63639cf8a7dbea04fb738441a9ebe20d222c7491f3094ce9c8d63f87544a6e30edae2ff6c169cbde8b223f5f75ec3db8ccef157b5d37362087dbae731638339fdce6218b7bb192f23374d796a89ba51ddca46273bbc52a89deb763b777d35e6bb9c228a294763a14b6aa2c75f6f399aa267dc571abd9960441d1f25b8dc5f638cfee6c5389bee71036352ae9a1ea371bb65b6239)
(pk 8 25 0x1e408e799db87b132d554e5fe531c6814af39869bbaee38e259c4d71bbaee38e4ffa78a95fede20af3176c5b07998ff47f36aa8361c439c7c511f1b96b2daf47a4f15139a04ae011ac7f5b989ded24b462244516e71ce76fe95cb5a59e389132b86944fac4718b01dfebb4e9d3188fe5af162b4acca4ef5b92d96ddd12c72899fec5b5f3a0b131994a04ce3d8dda514146d1f746e7148db03cc76898da5f1633db107be78e34a88cd0240b9ca59608a09de8a5b6282c6ad17a95c5f0531045d872c7081b1333a4815c574fe9ccb5814f0a1b0968f8c8b735a388df74c390dd74c9674f1d102c7b129436415206a98e3f43b664584ad3c6553bdc7f60e97d8837311)))
(pk 9 29 0x5faf6f682c8aa525d48c8222eed15a2bda47f41a1ae04ef26cb1915166fe955afa29670b79b57b7f7d078a5de6d0b798d69138a5467fafcb7f9b22cb672bb96cf107302451fdba9cabd82a470fa789e61f3392d6fd881c3f24278d56e0135e3a6e683f42506a2c53813f2dfdfe67379d16a7232c57e4b607be8e4f11dbb45b24fb22fb988875e5aa2fc834293bcd24a7462dc1802a5c09ca4d197e4bf4f1beb44f2fbd45a746a14a29cfc5f6778385fdd1c75c811d7d98aa627ad6bcb8fadffe3dc4b529e5f8ebec6fff03b76ab9c44874e0416456060d06d054ad7488a2dba42fcbed71b81dfec0c6abb5baa33bf0c2dfa27a9395f916f31fd3df609abdfb9f5dedd7f88b9e5f96a7452d19b4ef4e65476fe81f739ee9661b678b4e934d37b9de9cfa8b434b733169bffd33805f939c1b050f3dc955ab63f383c955277a1e5b8d8b507a46f29eb9f64f186aa37d61f68bd481d757b1d7364640a6ddb2b8cc3b4d7abd96c741e0090f0ed0083df53976c5fb5e6741ad6276c7))))
(br 90
(br 98
(pk 0 0 0x0)
(br 86
(pk 5 12 0x4a5022fbdcf78465625ffec95b5e25696b194b0e39b5e167de947)
(br 158
(pk 8 31 0x11d474a879486f9b3a61c024dc13af20428220782dae5d3092bdce8220768a7e051b688f5ee8e07c1a9d4dfaa1e40eb9ed6f13fc4646795e641778476f6ea52b669a0c1b5bda2d74121987c0e6a9e12fd2045a47e695419f9fba423fabfd87c4f5afb245dc1786734968ac67355944294bc6e416cab7acce702c30591407713183a319f26f78a579f6c953c5bcbe1affe8e3d0562bda8b13e450e58a8f5f39b79722ed47e6457d695a9b30e95761f30292fa3af7378cb15228b30e529b4a9f85d3fa4bfb1fb4ae54c0ea3f3d9)
(pk 8 27 0xff31b140f47286df4fb3653409e3bb9bc1403f50f19a6dae779fef5e317c0a52ec29474b11e040c7fe9f167f39c4ad1dbba6cfca33fd1683058cb8d36713194364622179912ff0fcce73be82cc521f766efc69155a6f79407f764f95bec77cca7fef73fdf27ff1140aacda0b056f606f073b17cbf62a6c9ae39598d3e0a61c47fb29d7c737dffb648a7130e9139bed634f57f48296919ff9c69a6d1bfdce60d2314929ce53470ff47e3afa6c77f4250520afb19af87d02d781cbb92059af458f478f36588edffe7337d7cfb4f85224158a9261dd9170203c19ce3f5a15f811cd2cbb49f515abb8bbf19c7a47daf8f68c5df2c0a7bdbda7fc71fd61cb69f2a068d4256960dff559f28e9bb9))))
(br 96
(br 117
(pk 6 23 0xc3976f599b8295c7e5396b75fb57b9b09f366f39c7eaf61bcadf71f3108a6e40c7d2b3103cb744ffaa23e35a092c0f3bda587d2b1b9fcc51127f8c8191239e4d0d86e6f8f37d9e07)
(br 119
(pk 9 29 0x3ec6ea1b03cef45a3c26fecddba329f1d874dffc14afc798ee74918f0fa40c7b93f5619e88de0f3bd66aab19f62c37c79b18b36645a46b1b1cfca2cdbfc7b57b2398c9f47dce1cb365b43c1340a4aaaae0c7209ea54466c541529f7a55ecef194818f6834903c8e6b0dc47cd8e59ecb78b756ea491171aab48d7227dbcaed55b03288d66d687c7237a78fcedfd0d6fbbd30df750cc8fc3d43692f17197ecb556798a3e57a7c44d0d943631b2c15bb9bdb75f7015f27afff4d23d3f1647c8fb5788c73afc1337aad8acf47bfc7a0e66cf227824a14b48fec50d955e6b3da393db3e08f3d8e8f7e61e553bcb3dba6be2220b232a2544f9e5ff1c9168981489935ee32748da536ddcdec7f6eab198d6a4dfb596dd0fe95fb7888bc3e9b3757b4886ec3e9567a86f98396570c9578b788db7ff8916faa156bf2a9f47bfd9f2e55cb3df8ca5badf1da7c7f22ffd9edd449dece66ecb07)
(br 115
(pk 8 25 0xfc817dbec46f71a68d0dbb9522231c3e76ebda7cafff633dbf224ac1c48a58e49509ec7fcd625a54b4fe83afa7cebd9257e737cda57f1c953d4918bd8f9912acd6419fc0eb1b762489524ac8f910b3fc3957c7ed118858172205839396f2d370860e8b07387c7f0e9b897f523bcf2f29069a12d8b6962357989e4313e3d57dbad90778a3e6fa549543e7a41ac3fd16e949448eed3e6f8db023a1febdb0fb0d769a26d1cbed2468b0a11347ad5126f8e52b48bc55f57)
(pk 9 42 0x18aff0691100a346a3d6e9beb5658cd54f11bcab3cc3f3e5fa3e521bb17192ee30701cfe1f32ae3411aaabfc6fa25b01d35245f6b8748637ad01c26d0319aaa721d7d5f9573e223e24ad2936fbc621ad8f6b34f254529b804c49eab5ad76596c5f054b6903fb7fd2d8dd1ec338c1db414b78760c5bc692b3bb4daec6b00e69e34f61f47b0cee440be7e78f9b4f26c8d8ea7861cf9da346a9726a958b36b4889126b4786b0b0d67f26cf43dd72ed47b7829b9be4e44b4305459d804d3269889e6e2ee83fca3ddb7db0e547e74f912953e3ab51e8d5a262955561b759e2f8d6d72683c4acdd6c4da54532b0c6b69123ed47f3146dbfa7b685f218ffa469251fe569f0e5228b0f4dc5f6e8392b93027d1881c63c6c32957c02835a8f05269ba9b9b4b671bb256446b69d92be0b01cddb38e068f13b57d6a3ecb2fdae1d6f1dff863070efd95a496c14da8f488fec7693f2be25fc6f0aff5dc863f57b4ac25fe561ed7d16088bde394a1cc4913e26f889959ac628a01d2fe73b4b774f9be8f8f78cef64586be3b1415e59e818c77722cd657bc5958bd9ce1f3c622a547a40c8a639fc7b690537cc68e189cecb3bc724557b37d029b71a4b9a4587d2b57))))
(pk 8 39 0xc73181395bfb0ce728a1e5277b48fcef68efa58cc75f61f6c96abd8bd87ede358ddfe3f8974e1b85a3e532787f0e49e0b1f9f5ced26229b5ed916dc94e6b14cc7361dff9882d0673f19aedf0d45f3b4089e964d3bc02079af692d948ccd329d68fcc481b9496c8ed1cd0d9be891b5f9c75ba8131c586bffcdedef26a055f37c6b7ba4a2c8e379594e316fe012aa781e5b2ae917f7a7c64441a33258c41cc5956d0d8dd9628fb8be17fc6ab4f357b8dbc6243e9f4819fe69d0d68355f9ac76f74580462a604e31287639dfe373b1e8e69dbf88389359492c6a816905c929ca7938e2d496fe7e71ab87bc02bd43682bc0d935fe37198bb8e516b4af2b953ea9cc49b374ae44fa44fd81e4b6907ffbb907))))
(br 102
(br 204
(br 119
(pk 8 26 0x32d8a8257c0e4e52586ca45107ffaf4fa48e2da807f14ff5efdd237f079af3246d9722331ec91091af1536c77a9a304fa5eeaf638c8241f1703de9c51fdea5abf3f58e471dec5cfcdfcf707944957fda8263d8f497f670729d33d996ce1704c9a7158c67cdbc049c52edf54518fc2e119ed970c856ee0c7ff31f826aa5572af9d249a9db1a19c74c6735bde4d8b23399aab991257d33b397d4daf72694dbb81b6f65b7546bf0658a2fcfa67fd1a19f517f2e4d4ed276d5395bcb5fb8f507c6557baf5bab58660d463d389ff8b660bc083a6f7b78ccdf4ab9acc3a6ed8e4d6ead66d518cbdcff0738a0dedc309b3f9d9151a1fc105641512d145a41fff6ee48f37ba05ba4d519a70d7a71371c632a37d8f7252ccdd0251045a4e2ff4b)
(pk 8 30 0x23fc62fffc6e71bea37bfa0402977bd54535fad174fe8f4f2df932d2ee340fb8b5cefb495ace3623eff9c4dc5b2ad7fce0b5c3f96d75adbac31baa95c7a63f453816d2056aaaff056c53159a09f97a623f197fb2cb5c69141d22547cb881d1a831fc1a3f1edef192fd663d71b78e302b5aa83635f8dea8d4b8c8f40e2facc6ecb7bd18e2e333bfd76a8f99ee96c73b3fc1ad2c95ed2981cb65a4f4bacc7aa5c465727b5cec9ade6ba89fe777681b369de2f9cc7f3b3e51f7f9c56b51aedcb074f14a6fab5a0b777321f5ec6faa7e3147ee6f551bb19bf3948265a4d59b0ca66706aa8f5c7ee1decfc0db7496b33bd46c37b91bcdbbaf4e26e6bb116a2f0231fb0f4823b7aa5cfc6abb49662f7b756b51ffaab8d02e747))
(br 198
(br 119
(pk 8 30 0xcf32d9cfea3491fa8ca396c7aca5957b1e99f819f5af315975f5abb04c19f75a0b844bb41e5aeaa044b4b38655bd09776896eedfd1b1d5e8a64cdfd6826323cb9fc63b0b529a08f285fee7f1e90d7dace356645557a32903240cf29966357b04a8cacbdc89abd85d1176cb5922ce3db5e61f6f515c4c339bde7597fe388e3e64d3947e33a8e7aa888bfe94fa64794451157a22b3048f6f68f280f7bde78b9c6cbfb5e0f73d6bbb88a67b9b8c90c8e4e302fc68b7a71bfef4cde5af845cf33cb98aafa260e48b96de20c72bd55197f84e78f4a4abd99dee1fd1cf7fc8df7a644bff0302fc6673a7b9be5d144557b5aed4faaa6751730ea2622eec5889b034951af474e24b73370ce7f388dd5f6ee4b4937b5ebddbac335ee3fb)
(pk 8 31 0x5a6f6e96c9a1eeb5b9837f3da9ef76802e6f526acd57fef4fb970366d0a637b38fd6f37a4cdaa34bfd1cf6a444e2228ba3637faa4f19de719bc2eaff338e45664886e78a65f017ff3fd036df9605a11e7c6c53bc5f59ab2cb39d2c51add20de0fa9c082788b9eb78d962fb10b6828de79bc5f206f70c827ec71f6dec3389cc34dcec3f820af1a911bb4daefded64d2367add4c5c702355f9c1ac357b113bd17ccb2d7e9f4f5f9cd7af5140d8d409ee6e59ff8e7fb0dd7ae21886ad6a6688347b491778217fe88a6a0680d9a8e422e48e42e67e603514fc45af9a7edbc22ed641fb9e524f1ce06df4c7768a679c5bccf6955379df3068fce9ec544b4a8ef40d44ccf62fbe347))
(pk 9 27 0x36151b6bb7834ef1fdba3e855314e04c4e5177e64ad5155ee294c4efe35305cf696ba349af51a8beb3b599e6fc31aec538aadace8a668b7ff9a44f5a7bc0bd5db389ee7489a3e2fd19ff87c6f3ffe9c4dc6f2e995d597fa93f639d8e701139f3dea451dd649e35691fdac68b7b8904e99cd68de535937b0db98e9b1376078dff931278cc079aaaeb8e21a7325dce6f36b7cd12d694691126acc1a6f06c57f8f74f963e2f8b6710a810a7aef737a8d8a0a6e0699d866bcf937dbb86fbafce3aaae35aabe3bb5a268e736905053e32d606f6a35676b03d4a4d1f926160c8981b33ccaaa051f1ee46eb2ab6b3a9b19f593b26b141349ff29464dce21b8ce46dfe0a8dfa5195145a2335a83ba28e72a1225fc766eaf69231fdcd1b468224acd8e9815133ec169298e9fb8d5471aa8281b95cf1fe47fa6e2916fa7)))
(br 96
(br 198
(br 158
(pk 7 24 0x256c769226d9409e5224f2283902515231e9f7b863b712bf1226f6adf983d73697d6f5b8c97c78b79e54af151dbd24e748beadca6624f539b68f81a5f23fda8b0f79bdc653f3b9ffbbad6dd)
(br 161
(pk 2 2 0x8b6d3b)
(br 165
(pk 8 24 0x31c3a85c76a725ad6923cb31b14e716ee74ee810b0167f1d624453d13db63b9f0cc581711e2e777d25fd22d927b88b7557c756ef6a1d53e0b1ea89067d47458d692911bd3c2f9e6cb13e8b7814ee975598bd486631ff3cabb2ed9169e87a394863533bd88e31ab0b2774893e253efb492d08f9e8b1d512686d22fb091de5cac25c8bed3e0b0fe7a973c7da53da8a7b52d2ae5a7c6a52e220b9dcb51d47940f06b0dbabececa5b29f1e84897c665b11573bc08dfcea76a54ba7d3bbc5ed07716dab8c0f2904cac7655ab1e83586416f375c3ef5e012931408ea8b5aa7df75f0649a0acdba49474ebc4727bbda95ebc11dd7b8f8ba9b54a39296d68b17729830b8b588a6443fd3e7f3)
(pk 8 26 0x95a69d805792fe9f408f5c6cf6ee2569a32de6f6f6aa913598591d5e2fb4f8dffe7f31188fa95e591dd8dbc64ad22630f31a77e618a44c76a8f38c1617bb59e5106b0fa561d4329da1b0fe5177b0e9fbb377b533f24a378082ecb6d33e443371a447e3af302f971e3cbfe7709095eeab357d2416896ebb3754d3fd2233629dce30d47e387f0fee611ffabe3ab751e5acef1612b3b695b94d131b1ded11237bfbd48a18f772da7f3d25e23a8d49a256857f8b3c88b14772d1f6b08376c9294cb5a4da05dbe7beccf6ef3788169a3211bb5e79d4f83477fe8fc308a9103e335d37da48720ba7969b618c4dc7959dec1d5342320dd875f16786395f31354dbd6b31ab))))
(br 159
(pk 7 22 0x1cffd8b59009ca32ddd553e3b6bdb93909257dca63c94cb73db69ee627bcaa6d8aaca7d546587c12bd32984c53caa4c09ff6f864ff1db5ceedd2547f04aa804ec64db1f068e7fede4d)
(br 153
(pk 7 21 0xb4eb0d634895cef294da4c6a537337b74c42ef8616e19dd38ed9e7c9bce9866ffceb72b8df1a5aa791ca6916ea7c28c75c3a2d766f78a778f35f1c6ca5d3f8a8f394649e3335cea7767acc9aa7ff35d3bd5)
(pk 9 39 0x14e226a7d1238595593c2bc402b74ac8ac718f56a5298a70a8fe8ac6014798e2cd7c1f853302c895f63b5cdf06b0ca69591de2528fbe5bc471e4393c56826a534644095359adc9ee62d330728ede9f372bf548f12e8f6f1fd81b64df00caaf4dba4acad3f9e29a56c7292bef58d9e47f14d114a91d1a6ef5e0959a5ded528c966df26a3e27c895c2cb1446a56be6fb0d661bcb95dea3f94f1f0a0555a4c35bb86e8fc794f8ede9f25d1f9eb5559dc3163e4453e830ab55baaced66741bc0b15ac52a7d86cab9dd774943c53b142c7cc36ec83cf1b7646ffb4abb363966836298a746aaa6d4ee0b6b2d63a6fbe956df2b256525b37d02d94fac6f5e9105b70093baad6640c7c5dd5f6f48adc95b592ff9d31161f2191d3cfa9562055ad4c25d47e4b1d5227ca7d874e77a4d5a541c995bbd49a0987e8e19a5096ee0c95b30df4e83488056fcc52bbb583937d5f03ca5f4ef40e29562d814f3da1a55ec8a6c4dfdc29d3cf28abd2eb7298f2254dca6b57729058fd258e449bacd91e9ec7255e4df5b8392d530b3f41ca38a6bd9f52aa723a296ee645b186e5a334a808872b6f1d3167ad64dff))))
(pk 8 30 0x1dbca6ff2d16b5ca7c638ce85affe303d2412d28949935039e53257863f59aac5592bfff7b79c6da5adaf595228d592d01abbb7a7ca8be06cad2e3fa554b02932aec9f29f679ce32c54188fc623fd2d92b929b2ad2b6290d3b80fccb66f2568eb1a786bd02f50952412aac539c1c079dcde1671a9fb8fa9f223d54a8e73a0d8ad21ce8fc62fb5ce20df8b2b1d6c837fd36ecfa143b4710f934e5519c464470a78fe71ee8e73b48be71198d9f70d36239bf5d8a39b7a7dee5b498be25bb48a1ec33b616896296c941b64a66e0e747448fd364ae77491941b17ddfeac8288e5f2aea94df4b6d3721af4757)))))
(br 154
(br 120
(br 125
(pk 7 27 0x21b8dabc15224bcd92eaeab068a5de2d832b34e374a805899c62a62d26949e35ae820685486957d41b5dfe7e87f327a499281a6e939e3fe71d8ccba73fcd65724e02454492ca6924f314799)
(pk 9 38 0x297b84a3f02552ceab3e4df08c021538bde4d0d7fcf6ae435860f59c0e646faa5cd64ff7dddc0adb0052e4b7a9360c6f09b8d46b55f6bad65119e56dc5b829a9556b0ca6092597c0923ea13d57c6b5701cb761a5ee51f555ad362fc08ae61dc8bef2029fd38d2deb91fc9254b3254b5f921855c687a3ea7478cdbd596717d020d493ca792771b10fcf6ad3126a6c14f215410a7e9342a83237020a7949b2c630cf6e4bc1bdacb295526ad0e2ff45848feb79b6f3db4e49d960a790ad7c29c77da7e3551a54371543d0447cfc7a920a831bb78a1056781f70fd4e3a6d8cd02af9beb5ae4f3ae01afab4f32e2da76ba0a8c81831296e24d3b49342aaa054bb258151804fc253c98ae5671a07a4dffb7e307badb700aaa351f2bacd047e6a961ef1b0acba0cf23aaad771e18b4be1f5c6624b607ef28e4eeda5d4e4dff0516fb8161e6be18aa12bd3a12aa35ae9b7fe59fe2a37bda8d6b81cdd662d20c1d361a2f9914ede320c57eb7fc8d0a71eb9962a5babe6d598f5863aa3506f69be077bb5ed60569e845a0b7279acf30fdf437b9dd))
(br 96
(br 198
(br 106
(pk 8 28 0x11b7fa346a0ee9f1d5655556033ee9398c3ba456b368b4e8dca5c440da3cb3a916592d591aa2d66012936b487aa732ff618261ebfdce8d51ae6d40b7de5ced087a5f1ef425c9b87ade7c96f6a2f8d6040fc8eef66bc2ce5bd7913408bec331268dcd15547cf5469f1bd463dff566be053ad33ee933ddce09a3546b5da9378c3f719fe8d61acd26835bb78b7e9730f24d026aac8e35a643253faf5b94e7e7794a046ab3f52b221ad4f06a6493d655f55a48dc1a7bcabfc818d59867c73e2d27b111d025a628d5c8a061ac349c33594b07634be14e3069fe8e3737bc82c91ae338d4edffe4b8692eb5226d5acc40a6e37c6c0bee5c9a81604c32f92f96aa1ed591b6598acdee4b991fedf5649c3493bfea9e5022fb8e8c6f2ae8d130b)
(pk 9 30 0x79523b2e9f5aa8466055b65a440b062ded43d46b59b524a41d3f374f86e9f57d1b7afba3c8edd550296aaa36d497ab2ac651e87ad5273c8e8df2cacad6e43b434e1447e32b9970d0df1eaa8d51a4e9f509354e017b8d41fd1c2e3fb924c898e12b5052d36e040446efa87a39ff16dd1f8cad6aca4526f59594c329e01ded43f37a77f804b5a5667bc9ca50226868d5baaca856b2991dce30cf555ba815a9680415ebd6b2993c64be3dc7a22cc85a71353d3e9591dba0b29f18ab6f0ca8c49ad1aab2de51a6ad6a61bd6a5cfc6f431bfd58e6d126977ab7a7d6a93a5587cdacb468e850d7a2e856a520b116069f83b82cef7d975c81e329f519b9bc1bc74de5ffc7fb7e581d378155bfe08a30f3ded6115e1af749e5df596140acb1daca3864e74aa458e6d37f19db5aa0bd7a1e0148a4deb2b2e4ab6f51a2d2aff718cc90bbfd3135a22dbc5c02911bd4d6b08ede9a7d4b1f7fd49f748dea212eed951bded3707adeffa311d6a37814f0dcb97d0a5a3d02d0b2d8e015acbf6e143023586a7d6a51fba35fed2937aab21bdc9ce91658293cdb2d1971b1))
(br 90
(pk 8 30 0x1a27ff6cfaa5bd1a738cb753ea141372fdeeaab58b52ef7152360bc605b52b812ffc316be3f53dc6e73c992e4f37cac4b7d50aab3d56c3278cad5ba95ad65f1fef68c8375beade9da9f11c34da119a25f4897e0aa167ab2b5ad4af7216a856343ca695e8d17c63052ba442a93bedace86f477b5ba152fd43a293a3687bdd864b55948238fd774ab0cde5c2e92931775351934345355b742a6d4997e010bd98de73caf4888e9ef52b8beaa3acf5aa57025cbfd6b49d0f7d4880526f5c7)
(pk 9 33 0x640502b4ea33236f3c9b2a7917e3e19748c2fd589e738be3f2d014ad72536eeb591ca4ac94ae42a812b2a65cfb8af2428ab94b78ae5f1f85c5b4e1939e1e4f9b91f9b5083425ba04abae4f29f27bd54e3f1aa5d87d367e70a1cad2317ccf93bdaaeb1f558dc1b5f16a564727a6dee02cad7e578d7a54a6323f2393d87d4e6d6e92ae91aad631b94366325644f549b45bab9564a6471d50a4e40a98f1bc9eacb8c1a3acfff0c651aad3d87c0f1ba44e729a563f5c91d36812917d88ab7ba392e742a77bf3a3506aa5171a6ce749a55ea0265c47817918a694361bcdc39294aa469c62479593637c08b8a7f73c98b0dacd271fbd4de447e8379ba397f1c1df7518becf36935270692ab917c29bccf95ec3e32077b539e0a88bdd0205471f8be5e9e1f5a9af57b18c4711c0af741d3d64b96f14808036637bca562f8488e6185afc7c19d3c88f2b5621fd5888abec3048d52b2b36a3f5c8352723a9cdffe0ff448d8dbc3ea1313decc16fa9f25a387ea1b1bcc87e027937e62d428152b9e629717c47a158c0a6e51d58a795939871e0d4dc649ae37b94a56b92991c34357b9346f5f5adbadf)))
(pk 8 25 0x68c676d6ab07fabb96ca4280a0e5f8089fe3cf04681dd4e3d240c6b79471b4f332a311ce6de50751caf16a055d222d546c3558e20e8e9381b038e39b8ebe32a348ca9ee2d7ee8e81739b20761a4ce740a98a30739d9f72364058e815a9c4741af71517cf738c1cf7e395dbc6cf19cccf4f4929a554b1d5fd7a6c346a8ce72eb9509346f1506ff9cc4f91b72dd7d34981278c86b1df546f517c5a324f058d41a810e5bd8a4b92e9b813fc649e2fa36de23e282a814fb9c838eba37a7f0c4ff3d91bd4c37dca911e4e8337)))
(br 159
(pk 0 0 0x0)
(br 98
(pk 8 33 0x1ae8252cf49ca2229fa3bd452640249e565a1f31236f0891b7b3fe719c4e4ad742396c54da4b7da6cef6909ca23594cc4ba5fc2748d2a5e0924e475a82b2fd3eab04a0c344737b5e964b45b2b25736a149835aefb37c0c446b34a89de62b5a56dd508abd5266f94d4ab33bdf635989441a5f11d747f84b5090a44f2a738d5c9b673d7c290908e7e9352a6d06fa379917cd1150665e5293b5ce32b3458b2fe29fca238b2314afdc6bc4e17ae8476fb50c8beccd7378682f8f8ce628e47d747941add7623974d6179c47e7ca0ca65293695a9422a13a568d6eb5ed7852ab9f1136276f6343ed1197cb46aacf5663c5230357447cf1ac271e2a7270e5065a778ba13fd4aedc1382bc88f5acef09d)
(br 158
(br 102
(br 171
(br 124
(pk 7 17 0x238cf32980e6d39a38fc3217a3bec6b466f8b66c5afb2d8c8a91fb3cb7bc2fa39d9be9c97a6c640e69af40fa04d6518fdaefb2db142a95e2f68b298bffc08e38e69b2f63ae867cb91)
(pk 9 34 0xa729c23e88bcd306e2e5bffc44e66cf40e95eed8d1a70383505ff2729ce8b7f4fd9c6b11cbe06d2c84d17e5a0d18f51eff06889993b7a9fa3efa409a87e91452fc6b28ef435a3851cb23fde93ee2c3590232ce023b23c90cbed68a2472918d7a9e1900ecffc45e3b4df5287232ce95e5103f4f96599a9f725025265ad0083425036bd17e5435963d36e4a945f44e2dccea2c3e0906a49693df619feca8a2272dff2698f9a4b7fa5a02a46195be38223ae07c753b51f17ca5bb9d7bd49a09ecd8677e229f452e2f9da36f51a84e9533949e8ce11039130ec88414734ca402c7646ed8d56e0e98d6e9eb8bfe253baf3b7a99c155b92b4e2719e44899ff365e23ad06af3f3d47e24faef68be08f2a2cd3b181f11e49044a3bdad3a60bce9effe22c68f6efa9b4b20b3385f23a41383f952f0a0269c67911d03e12bd5241a5a47320a8777f03a054e44cb4ce3295163b75981c112957b7fa5926e2dabc898c82cce18e54d1affd2542a792b7bcc53731fa545b14a3ff88e5a64ff73a33b004ffd1c6a4d39591f8a6ce9181f10f8cbda44f5df6ddd1ee724435fa5b47d5f238df1cbfd960d049cc1ce74e955d))
(br 165
(pk 8 31 0x1f855bb9b5269ba72d14eecbf528341593cb438b454a5e6883e3b83290498a56652635e625cbd661c98a78d99ccbccb5d5b9bdbb0692b412943df5ea76fb1a94d8aa34499ce981bc5126d26872f7b14ba072d94d39a731470bf0c0af39387148a551f1f9caa52fd8635e70247c2f4b28fa3be93ca5c4472df10e32e6aa7414197798bb3665b387244c8a5b7dd7c53978bd8d60ac0fb15069b3111c6656912e9130e48afb2d99f1ce67332f549d029522bc4737178a3eb35297e0d974180ece5b62b1cc5225d29a4c6a7a12c975229510f81f2f1d2fc1ac347dba8d798c84c888b31549def7aa4d0265f8b7c3b3394d1d0229b7dce19bd1ce61994b91137e841d0a8647a444131abb2949d0219198265268c0a1e8f81f2225a5fcdf627)
(br 119
(pk 6 28 0x1751c5a3192e751c646301e273a6af6cb25b1d2c9741667324a3322238c9e528c1c38a3c59e3ba9110fd163395e64db7cd15b19fecbdbabd)
(pk 9 36 0x4b9465ec5f338d40f6ee24e115281f2b7e736addf52ca572ccb0ac3e3f3778d32d3c6412cc4ecef1fbfcbd87e7f3465c0d85ed6a5957b7d4747a5472a7a2c54473ac712b1dbb6c40ed16264f04c9593c0f2e0882a3117a90749eb5ecd1ba68e05521443d9e3ba8a82641d244c831888168893d1c3a6964ba90ed1dbfa3e1506674acc4e9661545bebd41368a94c8972a0551c199588ee20893d188a54a274c596b4154bb44152b27e649e4445ad312dbeda58e49d9e6c47d1d22d2fb4a81547e6ba01dbaa3abe0aff4b8d70c28c740add475c5251dae95e6445225b7d88ebb022568ef6a8c65be5e7d739e26ff6e9b412daf42a5f81f742f30facd7a5fee8ea983eb44be76975293c55023f47c5aa58e1ca4e5e6f92767488cff6dd138fb01ccaf5696c4f150564da2d73b1ada4da3f63974763d0d4b4dbcdfe070e4a6299de3f311accf271d0be0d85f9583ac95665f5ba947e5e17776a517d04b66d49f2d1e1d17da26493b7d1c9392e6525a2fb2993dae76c73389c5bb9c71e645ebb1d2b2e8bc278100547e63b2e9509d22829b27a050623a9a90d))))
(br 90
(br 120
(pk 7 18 0xfb0ccb92e77475966d8556a4ed7295664bfb2e2d533efdc06bdadd61aacdf5a2f32053ff193155ad7e62d318a4d67d6f9b63b32c7298162bded01f2dbc091b6b493fd8905bcd72fb15558cce63d6f1d4faa6c72f8ce5a1519a25023583432db4f)
(br 135
(pk 6 16 0xa23b7b388f56710cf02fac0c6a9b25d9875feab1fec87afb24970597dd52b2c77fd83b657aab0f79a3902de934d8689fe7ae95)
(br 117
(pk 7 19 0x174788f4bb56456f16cf8d60118175ec503605afe0bee4d61f990ce1b4a39ce5180ff6deab03d22ce5f9153e778fda4bab59c72cb91f65e3d6f1f97432c54739db206fdc5afbdd19cdedf)
(br 180
(br 94
(pk 6 16 0x1a536dd4a333a0cdf1618c1c7f1ef98a25d2fa1eb473195a81f70b4bfb217c042db7e88d63f29)
(br 111
(pk 8 23 0x8b5ced564d3172c7a3edda7e8c1625a8c7413469bec71ad28ed96af6f52e874b99fe63a682d90a281a3664c51b5da62232c7b19113755c82934b63d51b893f863fe5cebd73e21d46cb66faacbe057fbed6357b6385030b12ffc4b3182b6ca0ae41a325d32f93798dfc5028e490307f4b9f20f6cdf6387246a22ba2a4fbc5ed2bef7b763bc53e46443e3d37c6b460a5f3c681b0d78365f39cc447ec755c90ba77277b48a81127c5415b95d055ee794b99da7de28fc74cfb710ba69bcc29f7e23898e043d52e0751ff8fd5f33f310faacfb55c4956147a68ae94a3939bb37dbc8b45)
(pk 8 25 0x734f85f0ac548aadbcd515e095574658fc412c48cb896743c37f30b22e34dd52c8bd9174cfd1981fe1bccecba0bd5867687944df558f10d37dea6bccef69450f7d619d97c878084dfd82ac607949eb4a9e9cbdcc38c915bc02b3a676568de34563339da474a729ef53bd045ad32da350600b4bf2a2526fc09cc3934aea06492ed103a723345911489f8fa150cc339b677e4d326d482fd8cfa55ec1106bda0441a910abf2078592f8185ace6bdcced8aa3453c44e614e2387c7a07c09f6c67b4fc6bdfe2fc934b9bb661d22b181eafed15d248dff66432977209fe6c544e919dcc169207dc9bf026b175f556b192c65b26729c7)))
(pk 9 32 0x3786f733bc97f6d92d8226dabe07b4a247efaf1cb1cf42b587796325185a2c43fee910347604df208b3477e60587db2932927b2c16322fbff7421f5c9ca2f8c83bad6dd7d519bf0c69ff950471d9f2db75768be6f2e714340d4f3ef0d061ca452afab5852943547194bb45e2453441c5d19977308c1349bd4da19086cda2aeca20ad29cb3e455acc544507ee22a07482793e8e64e757df9c1a5b22281f70562a0dc40c8a99f75629bf46ff25eac3b4f9be71f711ead26dd3ea7dceff05b309f0d1512e2ad2ec170c2368e10e5db2b5265b2e9da49ca514186bed093ef75f8f6a391522956ca5f5c689e33ef7a369b816908c6a46e5c4792fa6932fc73dd52e4b7fa4d5621bd74aa9465b31a38a34ba9537d565f1e295fa9c85466076ea21f1ed8a2ee8a04446346451faa385f6f8720b1ae514f7367168fee48ade112afbb4739cdbf38df8a23eb98a6f8139d2a836ca93d)))))
(br 112
(pk 0 0 0x0)
(br 82
(pk 7 21 0xc4af89ede2f97a2c6b166def157df2948be9ca2d863781ec345adfa37c9fdb5f6f1f3a0c0f48acd1617ca9b65b32c724aec832de836fd3837dbe9dce4a8484b2f0a56ffbaf8c66d9f7029104dc95ff1dbace53)
(br 194
(pk 7 24 0xa1284ea5e99e8f2d9238bca46016eeff0a197ef60efee27b0c073227a4ee74ac323d2f3ccab741a0edd46ac304ce70c9ea851e0597b01cea686de2ddf694c2f0bfdaa1037c4a463a9ee327addb9234ec951e56ee8fa3dba3fbdaa148b9c0f55a22068bc2a3911d7217bdfed1a8c452baf802bdab4641f9872890594c2432cb17b7d9c3dafb0b194ab679a44d0d8726f913a3)
(br 84
(pk 4 11 0x3d6f0c97d7acb4af697f81c127f9ace7)
(br 111
(pk 7 34 0xbb6563207eeaed9fe1dd5f01ddbdefbb81ec3069e91838f61ae40c47e57ed3ef2fe65ef2863058c8be18d2c0e77b3ca528772d1305e2fb5c75bacaed619a56125ac072f21f12c175605c62217a2278e1f509667528774049bfec29ee1da7acec9402af63a671)
(br 202
(pk 5 25 0x49ce2a5499da0b0d249ed95e92c641c132222f9ce1a3cd99432b24e2a017d53b25)
(br 136
(pk 6 28 0x24f8a6f57d120a3d1e524d117fad63524f861ede6deb4430d47865f35ae369e1df107edef7095094f020e2f69113dbe37eee051cae4a6c7)
(br 106
(br 160
(pk 0 0 0x0)
(br 60
(pk 5 18 0x7faafc56b33abe8338acc4e38b2c13ee9117a567ed9024c82c6b)
(pk 9 33 0xa77dfb6eeafb792d0293989e41a3528cfd97f1e5619ae5dbfeb3196586b2f4cc887d9602263a20eff0b4a80e4bbb3f2f02d1123488997fafbf7b0cdda14444afb7bdadb06746ac529782a2602b2b2f0777fbdb6b3753a8de7d97bfc752228d51aafc43cb482be978ea950942a5f1ed195a21d398aac75050be04faf27b415b6078fc9772179bc2fa3788ea711f6c88090fc1e541a1fad2ac4a627b604b9b5a4ef13c9e9ee0507a167093f7a704ab47aab044d9d1a095da445aef7bd7e4605c954efaf13e5ed7b85ea7af9ef0247dfe4455f049afd9028d1e9f65f72191985e5f7be194fa27d8768be3252d77d2d46b256d82e605f429e5fed5e3d2f0111a52f8ad48b4a540f3c855254e3a8cbdacb7d6b8f5bc606672f65a84120ee3abdaf101cf407b301b55acd1b0d19c54710fff7a45ac4fa052f50d875f70bc7add55615831bf5c38ad0be05a21919c25d10c65f4e2d6387c33d3949685f91bda7102366d205d77b98a0d1112efb2f7f835e25fb2d05aefa3b178aa36be7e7d1ff2e3516fdfb00eb59c5adb2370f0a4bf446717c119c5e82d18d11b3fa70375e4e2701cce08c67325e0149c6bd9)))
(pk 7 30 0x32c8906f89c3be5b7b0c17f2cbce20b7f8df014bcdb2584a3a89eac0ef4600af3568d5e98be0b5387f128fb79e83ace76011af657a48e8bd50f4927b646a972db4a940776958df4b61b38e80ff625712c31d17b2d854720b310bd68ce5f1ac1a52646965b78360396f3d17df6619bc7502fb4b25ed2789ad2b05e399632d9dbc5f09)))))))))))
(br 120
(br 161
(pk 5 23 0x8d9782b7536acd4a4bc2aafb4927988d6b93c8a9b6d947d1e3a310d)
(pk 9 36 0x3b785ec1e92357c7b0a9fb39895f2bf4eaa9b6ba34074ab794a8c12927aad7254bccea1ed97e7e022641f009de37c934c6a62d2195387e676f04a761035183e5f9ae6ad293fd0fd48de6650ad13693b8854fcd7d2065a193190472a15ad22333d9f4cee11bc5e351ec0efa37c9cb54271103a557a66f64b2d32ab964151d97851bee46f59ad61c52a9bc25a623353934156b57d56b3049fa87fc0d6d6b1a45baa6cc60aa346b5db668ae40fba5ad4271690cede0890d0f1959abed34e37c691a5a74079105009de37b4cf76225d5f1d51b4ad30d38fe4e21f4e5aa1388e98fd2aa418dbccc37b6ad60a6249cceb8eee4f359e64d90d05f5ae07178032a9119ec914aa78e943c4bd65dae46a7f9ff4ede788a9e4fa7f4ff198e4b419a72896807092a4bfba34b42a3a49d6664076f6961f493ca37d5817aaf362b5c96952194c09be712fe94f66350cde5572e33c6b0fd7fec03d2ecefb1e3dcc4155f4aa6c96b361168fddf330bfcea3d721a168d792c04d3529b5ae5201eb49784150356bb691983db8bee6cef1d0bc2faf85509ee07198164f6b05412b777b415ba0d57c96b5bbb9e64fb7))
(br 135
(pk 9 29 0x11e7c1a44c2dba5acc66f14e6bc1fec832225ffd2c47f14a8b5266f05a3ef17f8221557cfcd2a709008b5e4ff291ad89fe2ad6bd4da9143c5aebcc47e0e154acac01fee470736adc0209f6b38f72d07295b82bd431b1347c5be059b2e826f9ad95af5a5f4ccf3f5b8f9c0f59a48cc5ba0f34adf93bc7e0058a7b00374e569230fd4d04089de395992f59508a538b452b2f7bacd6b0550a3fd4674bb578241cf506b15425335a961f2ab136d03df51c2a0bd4cb52b5b1ee2f67555f3937059e4da88a359348385f2c936d78de4d83dbf92df95f38f9d7aaca09af951ac3912c3f0fc1e4767044a58238a45059e8db1905e25b36bde61fd36b336ad60aa11d24d45ee9646b35ea74e4ad885e67d8d66f7258a68ebb845317a8d2e6261fb0684a6dadcf27d51bec8a32c4cbd4e5d199ebd8aae11f2da015b98548ce1237a955434afa8e5d1ce617999537b3ec66a72582b3c84a31ad52295b58a7c3591363c175c0c62d693155a39f4cefa70f67e920e4aebe4bf8add9c632a1498a45252a0e6b43d36b1824bbb227ca7f71783a596eadd637fa44026205a96ba6cbae7)
(br 102
(br 175
(pk 7 25 0x2089db819da1e3b73891d38f65648ed5ea4aca98a7e54ac5f78aa8d41c1afa34b793c9367388d68ccea12fd6b38b771ad9f8ae63346a5652fa606d53451bac92b76d729e0db477666205c833be6bd34b11de1f7d959b733d8a8f8552a85e22f83835696a4f15)
(br 180
(br 163
(pk 8 22 0x1ed419af36a95bafafb191aadcacb03492584676d729d4a53dacb8be29fc4c9593502cedd8edf996eef19cacb78d4ef195b39b1344aea0f671af9cb256fe3ca92327d0141ad259dbed6e3f6bcac4880a9d747bf33594e33ad79ee64b17d6e1907cef49368d4c748667881193ccb1cac95a29ccfe565efdb0f62f67e686c3b7cec6959af518ff2bc95a57a0ce44f39c12298bbc1a9fa496f48011c4f7cfe9cddb51a563fdb88274c0b9599c8239538048cd647c69623fa24d650f82cce4528d9e88fb41ffccc5f7c4e985f5b28d11539682ced9e675af75106dc62cff64adae6bc15d47)
(pk 9 32 0x1a4b1cba8d243d4436aca934c153b233696d1d2a238f65aba607c39009de954ad4495b496fd34a56ba71a333adc8a917d96cb4f556656514a88ff59e25eeb0f99eda3503f4aecd223f2b23e7e06c95d1be81e5d472dc524c68779f0616fccce5b28a54026d2d76acbecba9e377471acce14919b39bd5a4bad13233a98b4f12a8fd049ace7635822712884d3f2887f5fd233d643b51fb39c90fdcccd38193af67493b5aacadc7e6d959f9cd448d3a557495868637d96d4e9e2ee1abededa3256492ac6196d2561a1d3a71dce407a887cd1e292b1923e67c5069f843e27f3fa29c1e01198225b3d5443f451dfd33bed59d2415d476f3141c535ebf7727236e8a4b2fed0f82b38bd7be5069da8d37557c4653c48cafad6f4cf5760d18b47fede7d3c798dfa5ed61f7f94e774646e35ba0aa4b4a345bcfb5f65fd1a4b4ed056e8c9a8daa797346d7ae3696a8df61b7c52b38a397ca36bb1))
(br 198
(pk 8 27 0x2392b33a3e4bf8d44ac6b3fd19f648d664aed60a3be3c32da678b92b3f19c474ad64298335e3ca6574c11297e8cf552c9469dd86448c18919768ca8466d6064f1f38f6652608a87dd6eeca35557e1e050d0ccac326bccc41dc14ad1e8e3327a0ce7595d024cfafb148a62ddac0c9651528ce8eb71a98bee91e3ee6d5ac14c5a5ba8f0119d4d1a478c94a8f62aa9e3a4c532bd26d3adcbd3d96bf62d69d591947bd784676fb628f6b75a36c695f01067c431b3caca38307ea75eab3cd2aba14d38659ef123d6d6afb29cfc9a35b39ef66a623d4787c4473ccf511af9233d5117487f8f98a1a0e6080adea0d491e5164d7fb4ba789aca56e33bd7bdad3cdf60fd496cad1dbc36d29111e54a82b7dbd4ba977af23fc5665f)
(pk 9 30 0x82290db2b47caffd5098a3bb3e4291be52b295999166660cf6da8c435fe57f5ca68d17c9505d3b7faf947ce992f1b7fa0c2e8d1eff75c9a82a50b23fa8cf7d12beec3f1703e8fbfdf6455e65674e4f04bcd9c449f8cbfd66355eadcb5f68fa37d433a5d36457aad3b1f9c0fbdd6ac63e76bae9bd4da3f59a4ce656468a295094ad7a97f19ca66981b1fb2336b5cedea33a78085ae2ace9dfe8f81f4691bf91eca28300998323f3a669add2068319a452b5d174b4da4f1997c197fd39ac6707ece00a94155d3d676b5d7a7043fa2a49494467177d77b19f770cc92519e5791f2e9da57bea8fda4ac2a510b9acc53fdafb700f823f06822b776c2e677bf329ca4a73f229c468ebde99f9fa0d5996d2e08c1a97164718f82bfe1a8d657ca7ee9f74c3f0b31e8ede07b38be81b22bec6b4711dce09392928df2455f05cdfe36de99ed9dafb4e0d6a36d410d73b45f7af7fa99ae51e283e5394d68a71f28e342a736bbea4bf387eba238a81f118b60dbc4ad38cca51a2f92bcc6afa152fc02ceb598e9))))
(pk 9 25 0x257dc8d0ab47b43d720b0696b054702d4b7525634d82a3796b5c8a90c1a925ade3465af77287cf1dd765ac2a37fc063afc7cfe44dc456337d6edd44df8ff8958fae5bafb0a4fbda44cde4d3100b8baabd9beb70b48829afc7c9af14f9ff6e6fb7522f71ae5667addfef68d47f2dcbe475ca8ce7291edb776686d567f9fa468f9436dd5e9dac18dd89e25bc8539f4e144b21b12a14cc3b0f20ff38b95030b2b20691cec6c4d06acd919ca44df6f155bdb5f12f069ff708e778359eedee336957c0f59d28f211e36ecd4ff058d156fa68357ddcac5030b540e9fdcdfc240d95f69b54223da8d5a524f252ff26d508d8efd8ee568d4fa85a4fb7f8d42a3a56dc830114ab45f36a9c8991b765283b934d3f129e542e8d41923a447ff0091b59bfdf9d4e44cdacf5aa0d22f157d4816f2de059ed3b6794ad5e27bd7c02ff6f3fd0f0448e7e4b3c8e82fd2a8c86bcf17d1a5665ccf0a017ddd00dd15594bc5bc41d7d468fb3ddb88b7476e700263ff1e58976852f0767)))))))))))),
(br 156
(br 170
(br 135
(pk 9 29 0xff67196a82a0825f662a58055f449a67c5b3f518a4f3046ac0d5f44a7cce9b018a54c21beac454abe7faeeeda34f354f7b9b79dfb19df3cfb802534633d4d98a4a63f91348244369da8959b446a647def90d361aebe9f3e5918c8654c29df24799bd6362aa9d34b10c3a91ff365c5f93bd527ecc8afb5183e691e4e814c59aa61dc52de771e52af7628c848f354e636ca76ff4b74ffa9f50f7abf2f745024fc53675a411fbb6f722becb69f2fd660b4d803df330ce0bcd1adf973317d92294dffe0d5e7bee6fce52b2bd4165347dffe916fca3c64dbe6d029d1e68c66ff8ebecc648cef94f8793b2e0d588ea4c6d2de65303d466469794d8c66d90cce5377c74f951becdb545bf75cfa7fa4d4948a43f134579be24fbfcd6e09493ec162b3c333e3153a46bb14967c81c6fcfbeabf846c49f1d3965053b8a5f611abe9f4133a87cd4a4a5f999f6829f21b233ed264df4fc01530a7a56c025beffd2679d3ec28c69133ccc7f4ee92455bbdd26b76420f34b49199b6914af34ddf62602f3430b53e33f7670fc87d7c8214d3cf10cceda3790da4b66982466c51fb3548f28a53a7)
(br 151
(br 103
(pk 8 24 0x2dd2e01eaa7911069d914f115459ddf689fdb2dd6c3a0d552da55b43bd9c871a96c7f61f1ec5b3cb6adc9fd915514461afd86634d982513fc342cefa09267e53edddb219de0b11548ee7c4ffb10f99f6b70684a9f34c8652d392954fe0db1b4fa4ea9d8296fac1a8ed2d5d792af445d93afed87d5fc7f218726b0d3d2c4036ebb70382dcddb21a89fe871ddccd84f324397e4b3b7fa0808932d9abd4f7c953659e9df6512dd4fd633872b706ae5553eeb6d0878d55ff1d96c04fc9577df9737d82b7590d0fb71fc875c82e3603474231fdea331b6eb4a2bd48876a44c8dfe7539e5559e8d6f)
(pk 9 29 0x448eecadcfd22ed835c10b27fd5fe7387ee642be0f7c0b079a53e077b8463db3c1f3788dfb5b08a0deb5229cd14c6c518d5ee0d520736d533c970552a278b64965b0ec6998a4024514bcca92ed313e5b478cc8aa325cd8ea1cfb37dc896b71df54de43955fe0a08a4cef009a687aed0368d9bda79bbe794f0aa873bca52e863fa71b2ff6682c1a69a551b76c8da32937cdb13be55d24fdc9d798bfcf23aa7764f8d28d3f209d06906a87eecd3eb5c9454e4fc524dd6a30681d8a973bcc431d2738cf65126d14974dde5de9cfb29cc97e0d379a6b94386fe6eb82951891b19b648a1c80496a4ec534fdf22467ee1bc6f07524d21ea866b6733fee5a51295b71d8939119888fd9d96f6554efc15644bb75c9f816f7293b51b1496354d96d6e55b9ed94f9a198ac9dd2823100a0fe757dabd3e5be7834bb9df4b7f896ed54de228efa337b0fca8c7b6878daefad818f49f71b43ddb069776d7ff37b8bbb4a91fee6ef29a74f67))
(br 123
(pk 9 30 0xb34cf94ace4f82c2407924f0642e9c0baf66ca59afe318653f120a0389a693f31a3ca546925283bbec8616891cee73e7d0770a228b6bfb34f5e6ed96c9f365c92da47e12799314ad953fd6682c1fee6b2539fa27fc759138a8a924d52868e7b249ad76c0f943e3d33e54e76c5199493c3fcf3ec7b351223ce220f12dd48dff519959c24c3bc48be6a47868dac50e789d2073cb65ff6a5230cf3f76df59dccff31b750516b9cd89e666297c2fb485b35d633fdb251da1f9b31b593a22ad7afd5f3b0fac455fc8de4a7d3e716cee3299b48c687a2469670b19e2bcfb4e5b17d9a694f7ba54fab944c93dd8872b3c69e49ade0e417ff283a8ce6664366fa9edd14681f3d7dc96bd0e712a57a74f58d83b7b6779a7ac05b2bdc7eeb0692c75d8ef5b115bfbfc0f96d7ad103ccec534da4ece696edb36e416f35e935ef66846cfd10cbeb72de1d5cb69725a22e4adfd2a2deb76cde924bfa6916a259c96358ca7cd37a0b04914d32da483b7e89f95e332d29693f1bfacd11fe4acda73ac7d83fcc665f3e5276de8462f9b5db4a86a77b4bacc8e76566a72452dbed253c8f7d734ed24e2a771f94bcd5)
(br 119
(pk 9 27 0xe5f70ea7bfd6b3cc6cddb56df377ded76d7a6991624f737c918dfe3997767229a609415e859e6a95527140b37efe2af339b7e69049fe6891d6293d76b0378a5fde1ff2e5b4abac5f6ff5524f2c566b254fb4ab296339e6346d19d126d7bd9294d53f0e8db05a54dea54c6f5c927348a3a556748ad23526530a2f9ea9e51af151bfd6a915652e3a7c93ca6d962643d702d94740d0f7f8292e86a5abc159e42d92bdeafa4bc4536f678fc532a4f18cb422a98c65bd7f4d252ad27d2a77b35df759e4890548c934e578f38a2d1c92e528db8967053ca902c075231bade2b337abff4671cd0e25df0519feb35d79e2d77d9aeb091558a43e4bea3d59696777d9a64aac97748ebbac63050590f527e39c73673957adfd467921c3c153e6997e9775bea7bb)
(br 115
(pk 8 25 0x87ffa9cbfd6fe416db578bed27493af90c128d02eef1073b2e46a9a3d66ff57c296602059f1dc90da9f76a35aa5ca7ae12df6efa9491ad51ae87bb468a6a807987475e023dacd04bb94facaa0ad345325cdbae52c497f71ebffc15ef3b311f934aa88a3d5f05a7c7766017b52f9add25ca34beb948935262d743df97e732a992f919d7f28a6cd6d14ce8b469e6beea8dd6286735994fb8764852a6735bf47fc7bbe09693126a4bb6f)
(pk 8 38 0xca4f144fca9bd465a5d6a4e7733afe8ebfacf04b35d9d6534319b86cf95a91129eb9d6cd4b886a6e614c36cf222ac81df71a564128d6b9a2a6c48d03b991ad7ac9f54f64523bd702cec7667b917d9e19d481e9e319e3ba4dd7c52efb4ccf010dd9b4f5ceb857e6ddf5fd25ff390d1b2266f81df9c1a6ebaeb51fdc440f35db5cc745f59cd83bb74fa1651002b6e506f43b4feda246607ffa07af5a2be7588ae5a54a986b1a0365dcca119d9afcd2a61f34eb468865f03c12e6d7339ce7719b114a6b79a40e947f3b4e69d64b339b64d30e5339c53d2a4f7adfe8de8675bb19ade4dbd19ee56887df76c976d1fd539ae4f151f7003d9defb9469449a11bddbc0b3f0517d124f16ca8a7992db2efaccc649de9f))))))
(br 176
(br 135
(pk 9 28 0x35fe9125734c030052dee07cf700df5bef23ed4cdf7325a92edb3718297ef726b1d12d7973c9dfe6ddc88acfe5104bf6bf7d9c2941d22df5fff344338e27d4417db1fd5f929c3c227bf9a5f81e77a2df65722415e4dd6065354b66759bec914dccce879be9217b790a9f8cd6390da4b6157b804bf68acfbe3f35feccc091fea65cf2afe07d0f1fbd58e6b99922e62f6c70ae6be93f2588df6ba3ecd3a3be4b71a93ccee19ac5d77d7922d5c576231ab2f5191fc566969d2cbcc668ac751e73dd38d4e695cc38ae8600b490d89c6db18c896f04b5fd1c68b5758c79937fa98f28a005e5eef9474db02fe5ccc7ec432b848cb24792bcee14d8b38f27eb50dae338abec7b498fec706fb167e6bb45fb5dbf8f7f291e748a87a08ae7efab73befad2a63ddbea532b0fa4c96b44b8ac5f98cee3388b578ad3ba4d6e836306fcaf5703b7f1ec75269dd6e82122d21b994f18ca8b0082bdc9a0985515ad81596e4ec80b2f7af52d24146d5710f67999a92d3044bf712d9a55525b053e7248cd294be7df02b6c57093bed31e59aaa5b34c1287a2d68f28a38daeb3410a81cb798b7dcde5b7fa3d259ace2af3493f31d160a6653a7)
(br 160
(br 72
(pk 8 30 0x36bb7bd7dba329ccc8606ddd3cdb6a9f71e5397c438d1a77ca86015b81c1a2fd2892ef644ad3ad4146853f6a56f0da79ab15954ebdf4ec74a824024506bfd54fb29f48048a874565b413c97276aa7948995eab5b229da50eb9322db70d34e5f88732f761f3af06867f39df32d229cedcbb9cf1cca9e9c9a572c39ff4bc64fe285f5338c4ffb512494e87456d93c9b2c5212d2a9d458f36e8d299f8036219377195506fbcc47e313a4dd734bec42f78fcde76aa8d6b934c4a7df)
(pk 9 26 0x29f9944dd3af03acd1ef2c72294ddf5b8df2a7326a970f87b734336fa703add1b246d9f14a9fe959378d35a37c9438a5957ba3e073de6daac3e4acf8cadd723bd96a7cebc0ef55b9b7cc53df257378c211def758812f4f3dd7d0194e01b75d621f0faddb27e4aad4397362badbbadd660f72a215aca68b73073a668d6e6c3e730183524caa7303b300759169f8e31d6cc5c5653915caa199aa65b96e965310f7c01a9c3bda92145364b424d73cacc049f621fa688a4d00956b287ff1951e01f8c215aceacd7680665ff30fa28873f0063ad7ddc216f006ff296eea531dd38c1ac3ea600fafec490dbf53e42eb17ebe8fb9bb3178cdb6e6517b1ac867fbcad566b5bdc7e0399bccda2f6359d2689e870eb221d2fbacb78f0eaec4f5b80cffd91574b15f4e6872dffd1eb539c8b3479531fa59dd3d54a8d3df990eaa4d638fcdad93ebb29917ae4263))
(br 125
(pk 9 26 0xfa8791ac0cda03fd981a914fdde43ca5bbe52f597fa4fa5aebb1887ebf335c252436a3dff4ef767159d76236a3d3b9e47ec5758256aac97e873a4d4f8e50fce5496900b3bde62b73c8346dfa2d53838ce7b909d07f1e319f5e59452a18fe2b12cbeec1b55d4df900a08daca4bfb8ae0f52a1e4f16b16af09ff59cfbdf22c15ee07a5cb4c4028ada4fc64ac5df090ebdbb2e4be4bd636998da2f87ff5ee873adf4e8ce53a71506fb13c82b2690e82dd43f45199f3b0771d4a7070ff74a70a47e919ce877ebfc0610e4f44456dcca964252596dad3bc7f14d394f058fcc12452596e6d00b38cea612dfff55c761e996dcda0ada80515bec15ff39838f7c6dcc8dad977915df6765bf375a9c8700d40ca725937428f53b806f236d49d8c804b745632b479ff5281dea31916ce43a1e4f5b0f56e07922c453c2b9bf2e768f9946653da914533bbfcb74f039fff60a9d02804f43a2cbc90f9253b380cb7e2cb407b3886ef00986ffc2afbe658cbd8c64504a1e2452b763804ce2b80d12f72dd3c8992151912dd9fff6e7dfe3)
(br 165
(pk 8 23 0x39bbe4d04db99d1e0eb34928a9d2c95f771d44abbeb559a3c1c19e65159b3b34e3791c67b24c40ee7e719d4ae0a4eb1e6f536f8a649e3444c3e3d49eb3458a32146715d4d25c68dd7cc503c7c51006f6c993ca067c9d787f15accf6d387eec53593ed0e7dc90038f3954ec526854a2b352a590f5f36a33a59dd46af411bfc6a52dbacb69cc5721529999f2d4df3be92763ab5896ea71b14636b2d9d42279f19e50e33d99343ccb33e113cd4a5bc6259df7cc473e32798cfabe3b1d9738de4f4339d479af90f1e22b79318748739a5e9cfc970a52826662d296f1891ee3795321)
(br 115
(pk 9 31 0xfb0ea448eacaec4ffd0a57f140b1a4992a14dade3311548150a93824d00b2e4d59995bd4c765f1d94d88df9a0b777ea245fe6c3e8aded59adc6b46bf3ad677e776281d3f2e0ae88cc0f01aa6a48baa3795d3e62122b90fefd38530ac8897e4d63b44a4daa77d1993d66aa4237be94fbb246206c5ad68ad0f290095634420a4d1e81d6696086a85753375bc0e8ae5c4ee431a63915db868962d55ddfa924b92e42d14f0c7f6378f40e0a2146ffa1e1093dba9f7f8081a0a3dd727725cbf216efb59bc636be8297e827e03b8381b3eefde163e6cd4f17d0e47927ba0d7f9efb337c9a6f5a80c2d55048066d36f458a3cafaddc7a76b33033bfc76a25e776237d5c9de3e49855ae767e4ee3d59a3f768074be8fd905792e3c76871fe469e8571ad4ecc5052fdf549c61277c1c8ad89c68702c7908e57f96a877bd660a557724378c6828f2d217db0f88fd10a77e3eb35af59d)
(pk 8 30 0x3399b4f7266f7d6b2690e9f3e53f258290f17fcdaebb4554f692fc969e760a8af99af0466f38795c37c967aaa577f9de6dd39df539914e8f18c637da5c68abcb56f2baf4ccc29e3eb01fecd771a34de8aced4e0733ad2ddd6054ee0741a73f0c7072efcc86a7628fdd6fb0183fc98f80bdf8f22471c4bdeac9b51b818cc6ff592cbf1fa3d0e295319ca6e3513a168292cecef21d1ad73a2fb10df5a2a1f9243d039bc2907be2780c8db68b5d84b806fcb7f4f6265763a4a1e3fb74137969de8fa59b52dc151f7fd8c5f539d21c02622d7aa952e62760d599b5d62d6f5c8064396df6c7539caef814fded32a96efd))))))
(br 146
(br 159
(br 160
(pk 7 27 0x870ee74f7b05bd799b5eec51966a551f5ad8e3aa7c83b24d39bb0b5e89b58197fa4ed1add26a4a2b6c9d7bc834c36223cc0253ef8b56b36b643aec9fa7457f43a1d0b19009db756ed18efeca336bec89bbe929366a2b1d06eb874b7ddd4a21ccb6555ea119340276efae4d23b9a0d3ea98a505f59a95a73362bff)
(pk 9 30 0x5a94935547a6d2dbc90e77a4b1c6f8d4d16f009ebf5dba3d1bea9b45aeba6a79f27f88ddb0575ae89d08dbb4ef712798e95d6e5a3d31d5fea36bb747f76c6a640876aa36ba7f31bd68694ed75f8df7280d8e76a079bd3ddb3bc13469ef691fcde3346bacb69daef76e97e09f6aa5e61a4d3e5472616eff9377cf274bb9de07df93fdbc52bf3ac347f2da09caeda9c231900fd0b79a76a958aeb2996cae796b9ca3553bfe5c3fc165a764bbed7553ebaedc2346a8dabc65db009352fea1ff27cd6e574a8f4d1f1ab1cb4f2eb7d96ddf08c7bdfe0bb51e9d7bbe11dadae0d37bb0e643993a0d394daefa4c6a432d875d87ff36382cf92583b0d95c1a6d456b751bac865b098878d39cb94cf746bc80e0d5f804c7d7d90349376d77fdc89bb51d59253bdbd7ac6dd1fc6d6f8597d9f2f7cf87afff3a0d555b9e53e36da9166a62a68f3ae05a4c43e8ad5f44b17f21d4eecb53b5394dca067650e357cae43c9da4f4a949e3267cd65))
(br 123
(pk 7 24 0x1f512011e8597bdf636de8cb3e0714a48f6ff6f11e957db15d851fe65670b2f792f9a8cb5eb8db3453f646ef433c6d8a6c7d6766c78cf2a3f053a0be3d59f64e846cd3fef5d6fb2d969f50c3b4a6cbbc9ab54fc691f7205f77f4a5e48f379729b1fb237ca75e3a7937bbf71dbdcd2ff3a1aaf4be7d6f2f4f6193bd9ce6bdedbd4a71fcf9eb723cbeb2d5)
(br 119
(pk 7 23 0x5268bcbb672acd2613eacb8f25776225dbf747ae4c96a7e37c927f64798d518be5aafc21d546b9a7d943b9f1e9ec6f278ca945f1ed257a973bff0dacbf4824b6264f1f8cc7b197e77ba34291f2fee3209b4a8d9a23db595ef3ddbc24fb9d4daedeea4597c3d76e22668772ade8ca7b22b5affcc0c939b1a25cfd1bf4fab30a746f53)
(pk 9 32 0xebc7d37d7bc6b1ef197553af1e64cb75fb1c798d10d9cf7c8c6645368bd8ffa924bbefa8a24349a5b516b9bbed11a8f4c8b4f2edbc35a323e7c6fb36c837dbd256eaaa5394676bae7da7d2c3b3cc797c18fbc9e769704d1e47e49433fce9f6cbca956b268ca8c7ebd25ff83cc78d262f26a52ecbf598ca34fa6f6897e328d5a672991f54099f7a8f20f52b28a662358cd9a324d415577dcd668d68a4dae92ed868f1368f51f491f81b03bfbcca087def1fb658bacf80aedd15e6f1fd662fb498ba835bcafca4c7bb1d4664f25d4c5b1a079f6085710d9a689258256692eca6a54a9b7b8519dd60abd0867e6f46c6f2776f907df6a7bfa84ff73d3b697f8ebb75fa8c67652ade88bf7fd3357a657dc699bae5b915c69db5dee14c522b436235d3c66c506914168d029951fd6fbb2b5db3bccd3b0fd9c0ef793c5f6cb998c917fdf11581ddf59b9bee09bdb28da4c124b24ef5fe8d2097c4ff5e49f59b4d2ecff3d95594b72591eedd66dfa622cd45db37bac7a3f086d15b0d9bfea3cca933b4579b428ec358324ff09efb35b5bbe8af3e4da44d3bb14938faaa5d46c75aebbc9d))))
(br 161
(pk 9 25 0xdfaedcd24c5d66f81e3519a770092f651a071e8f7829bef5499b4534dbec163d1a4b1a81c7bf59a627406a4c4fff758d55f01ddecbd46415c36f68058a5b4397e3656fffae0ee9ced5014a63576d665b63846013b3121dedfaa76f04fa74d8c9de15629b4a31e976badcfaa64b2fd47ba01bd6efa556b7afd2580d8dff00a4c641bc1b1d5668ad6eb952a1e9553aa82dbbbfc03f512ed8a5fb5ef4d71bfebf7d2e3b77fe84f627f63cf923f44fbed043fff7ee81677c6687b44234e7fc0e3196d46eb7d2bc13ea2db60f7f764ff23dda35d7f625b1188c7ed4c1ab651eb3469bffd2e0257c530f615317be5df60ac7b66347a2773a72a3e8af478064c97b32cca7919f4464f19a9c4ee775cdd03e29cdaeec2806cdf4568f59ff94c8faaeb316281d1f6ea4c037a47b998b153b8f40d0a8779)
(br 173
(br 160
(pk 8 26 0x1c673a7229354afadf2ac99f13dbce722f94e3511f9c7f68ac3555930cb752aef83ba3fe24f9f5447e93011e27952d7d360b760dbc6939fb58f1764d2969d271a9bd2346528dfdd7ca8ad898a1a3a5b8df51a1e431ef9a48e8fdf43ac4e331fb1bf161eed61f96a69ef2efba9262e777e3dd0d5279f1f993456b97d557989bbd8d5952bb3bf4e7186aaff8ff2ddebf34f6990777899af2a3e6c53ffbe73912886b7247cf951b788ba76d334fdf44f456ff4fb75888902e9df4c52ca967df2a45bca0ee6effedd43ff5a2b47dd89a52bb0d65)
(br 135
(pk 8 27 0x26894ffb737a94da0a32177bb4da15cd1ff9b265ba996ef90c98cdb24cd5ea156a6f26a94ffd249a2287a495d368b1936fd83a7fe8ac64df36a446bfa345f6532b2c466cdff489f24fb36d4b58b0467bba3c96a8acf936ddb05631f14d9a74a51a8f4da3d35ba44ff0a933e524747bd927e5c9f36bfea864156b4e1ae4c050f5adbaa3e6d24d34ff32b1adcdf228c4f63d3fccd9a2bc902d3926752e08ea96af948f7cfc825fff3cd488cb64d91bffec4a612f9d3926aebb4f91a6da5bda8c4aaae6666823ff24995a9a7df16fd2dfed946551a9d15a4d1f1fcf7e6bb66edda970b23a9bc7)
(br 125
(pk 8 22 0x16a3a3d92d4e4fe38b59f76d2496fac5268d3743ac43a1467a37aa953e05a71e634f786ff8320f4d3fc044f3d1cc9f7915d2be9ffcfb4fdacffddc79357b4b701368347cbf4b54e017b4da2a7d4fc7dd6c77600adca69da72a2b3b3e592864df6d0052d4eca00cfa79a8552a8d227ca7a32c713ed4ce2deb7b4da7fcd9f40af2a7763b6511af209a580ab54c323500bed8ee70d4ecf3dfe300126a3f3bdaa2b1ea4c71a8fde1a45674df97)
(br 182
(pk 8 26 0xae4d0e853b5386786ca6f24f0d77536054d51ad2c373e2bb78042222dd3cea2b0ec1378974ef23b5392dba3f564de2ca6c6f9a601269ecb79fe622b5719735df27a6c0cedc75e49bef9a6fcae54e4134c0f539ec1193d979a4ca633c66727c75889f81b4416f21180411dab753eb9311166a9b6f8d21ac998bc804960adab74359ff78e3344ea7dbb6eb94af3f8d29dde5bb24155aa99c6de0e9fd38c5cd94c3665595a02ad5549a8d1e56ee6571110d814d5df79491e70d986d892602ac9bfeca71f93bc913cea6d2a73ae4ce2dcd5f97bd72d267e61d53009ef6f0eb119567b63bf6f4a196e9ea147b551e5254a65767e404234f96e22e2b7977cd48ae08a63549ed8edbd4e63f461b1ef0ac46b902693518f4ea343d6f2982a021d6fbc8969ae5)
(pk 8 30 0xdd3d39dc4b29edf31d048cb1c7c4f5a076770ee0b29bda0d8abc8baf9250c15fb0352ede9bf7996d43a0ee656eaaf93bf19636f48835f2934f9162bceef221b7b5f43b8eafbedd69f3d230ea3efbc4559b51959a1a5bc883a6d456f2c436b2b79269a5ae5d3637f74d4f78ea95ea4d77cf7eeb4a9d1f0a13e1a345e4d5ea4d4953a3e14df51a44027f0b214c348b6551a9d54deacf6c0167def4b83bad475e546eb350b2a74dbb1909bc6aa0d3177d8a933b0b272a8c7559193d)))))
(br 182
(br 175
(br 159
(pk 8 34 0xeffd49dbe0a533b7d97aaba767133c5d9de4343d546fca8268d68a360334de99dfc0c95f7ad633ad149fd120b299f61466922d02fdbc80351b7006765a06db253058ad4e4d969d94cd9697914a88cd5c871e5a4b7efe686453efb44876c9a5e6770bd52296cc48f4d0e82bc895afca08d93383a4a78ce1ca5913df13f34fa0a4dec8cc1600d2cef90c9fea27ad022fa64a1da9e0b325fb13e490f3fbb0a50c2a33efb71bbc9828cbbe692baa902c0f2624b4bd4ba70f2aaa3367d4c4d49441664aec83df529df87dba9c8750f8354f00d91940c65a2a732bbe29439df673d7ec4f796f02b364e2aa4d3da2650952bdb2923d9e44f5a0b1961e7715f3)
(pk 8 32 0x16eac8cad47e1506af453ef5ad4d2710db980ffd14fbe9249ec926033657a65287c7a65df137d30fce0d9ce951f9882497570a8d95e89507efe4436879b2036901b47bde447bee693f63442998c47b731ac669dc033c886c2a939a7be92bd4bd00fcf650e49855634f07b497bc01a4c9c690ebd4af2794d3821dbe349e0194b39d97a565df3ede9da24f5fb23b8ac43af5b23d4beebcc67153c82df15efd1edb8457f5dab8f129196ee15fa53d29dfbc6713feceecd168f6fb279e609ef53be8f6d927a99f52ebd2dd9dea8d1edac4f226f4acadd9c071b2d4f1f546af473438d53bb35819e27527e8a4ce6ca5ebb3d63d2eb5d5))
(br 160
(pk 7 22 0xd57ddb3449fbf55f9d1a53113cf4b294a4e698ac5ae76eb596f36531d7bc9452a2dc37be19fa2da5335ebf77e3399e5f572ddd6b00d9a93aaee8ca32f1ec8698af9beacc89bd78cb74d329d39590d5db8d9a4561b44a553687)
(br 135
(pk 8 27 0xd76e66a580594b7efa8f9805a97bd46fca379c94565b048cdf6413f01c92edd919956692358546c66d103eaaf24538e544fcbbbe87a54a581b8da2afa36aa8677e6c52ae7e54ea667035fb20f7c6429152aedb0d9ca8f33a2b37c9fb37bcae8daafd23def29b133466a9f50a734fb26fb5a8d95cd1627ef313bece7d2ba99c6663985a714a9ea8ddef80dbc6253719ca43479beedbe9f6968ad244f8d4294d34124502a49347e5afb4fdba36571999f64626c8515)
(pk 9 27 0x5a0a324d1a92c1afa331fbecc55d3eb727c352cc153561b057447bf23773eef90e45627dda5edc35077dbbe06f8c15a723e341af1a68513d918d54e9721cc63671da89edf236a67bea8ec0252cd37f8c4bbbfab4d10ad4e5bbed3d2c954f9c5bad318b6347d2bad15ebedd932af7caae508881b37cae8f1c85807dc6b61e2b94a9ccc5a57054eeedf110eedddf4b81b6e8b6773d8f7aba5d4cc5bc1fd354630e15ba0d498ed0ce382fce37ebe438167d1a27d538ccd4fed98b2bc8c8d2e21c073e25c975790aa52592ea54e0190fc64d46c356709b0390c2a8c12f7cf86b1b09e6aa304d4e07e338fbe76d9c3ef8c6c8f977bc4478c55d92e0195c159c7eaa553934e52228f564ce8dc10c4546adf0e57bc64299d4c7a2dc5453f79efe32594a5c870d04368f7a96cb989115654e0761b14fde4d3951b199be0d8dd9))))
(br 194
(pk 9 29 0x1d60d490345775b2b65ed00bcb352a45606c78f2d9fa528da8c87c1dedf42a4c79fcc92abf6a34bcd53e8f22196cb59b15a4ca566d221b04a48552ad6dc53fd3ea4cebd66a74bb4804c5d591abf8240bb579152cc0190d85779b51e4554b1205402b35bc7b381ca866f614afb2e228d8ea21d4a6af6a8d556609338b229d671e7908ad0e3caf72e7ee035431659a95069b56e15ee0b5546cf71559a8cce7b00ab954e09d921f7db236949a8d1b2d7b4656a08d6a6bc62d068048881dcd0f6cbca4a2b5294b349e43a4ca06a7196fe15c6aaf7f787e157b90e45518ae8adeecd5bc7ace6c068870d40609847b2140b36aa677b51b51bdd7e218aebb3ef33aaa367a1946a8712512ca69d396d9a4f228a49e7b54b2402ebf738da4028f668f69cb652a4f4b086b9a704a4ad29cfca3629640311555a4e362eaf251895a70b229d72cad7e8b66c65b3bd)
(pk 9 25 0x365b40e164a406cd4bf1acddcb56ee458a8decf1f1b06d3b6e3a8464539c56c75381527ef3793547c6519bd664d2fcdd436bc40e4f7d8f2bdbf416be3b1e8881d93f78ea8f57cfaae5f9e92613c2887df662a51d4eb7557d46ed9f57e8fb58f7f1fb821c1b360da2b59de937a549de937a4b2b402b7fa3f2cde47a1654e36c2855a2d9058ebdfac2d5e51580643a8cfa7569539bab381e3c7a7bfbc8f92e303ba8d91b457add4e97f547b843a9539ced9492782ac4f7ef875793751d7ef5bde0a8e8363d8f1ecbf6ee0ae3c51ee7baaad5b3d68da940db773eb7c797ebd4482abee38f915e1d3a946889b35f7b40e03eee3acce7714de1d4394eeb72843e5773790e9aa3e33f6c0d8af8a56804763d1f62a446b6495c440eaa1d43a8afeb036b3069caf6a3e07dd41dc2ee5776db2aaf2166c8f31eede2fe01bbb5e3ccb551a3ddb78a3ec57590f9f6036ae445ba8762bd228f81dcc2fd1f7c4ebd15a491595edbba59fa06cebcea78fb443e4d5982c889bbd19f715128fde8143a0eea7e68ac21f0770719e44eda87cbdc5314cefb789d488aaa8c1d7140df589e3ab36d51f3af75399357a748df6aaa35a97bd6dd51f0b12db27dad57e365))))))))
(br 126
(br 135
(br 119
(br 115
(pk 7 26 0xe64fb3d397c93bada3d6b36bb609375b6547b8d56cf2fc251d5550bfdaee7248ac734c2da3ca067cb234fbfdae15cc5c370dc17acdaed97ea17f9fa5402f9ecb16ae3282ae337c5a1eb58ddffa206edfbbef1bc8b27c5d973461bdbabc11efe68cba54b66ff70fcd337914ebd71b89ab5ee44f30c6e6f7173ae85c61fefd2affbd)
(br 106
(pk 8 23 0xd304b4ef059632b86e16cae30dc1285c90cbaeb33781dee0b7184a9b4eef7c882ace6933bde45c9039deb371abaa085def9e328b70d6614d32e6ba6c7b4fa2cceed9b6f7bdc677781724c85b9e6da57bb6154d81f59123aed5e0b338f9c65ac88187685f4bd52e9501f8b40abdababb61bf5ccaf52c70267f1a5ddb822083d16edc9c20dc371567493f2f5c66db137bd56aa811b82acce2168577f7a8f4254941acc0e810c63faa8207c753ee305654b19e58ef5bac4d2bde26f32bb667a590f9243cff09ef43ff)
(pk 8 37 0xc24eed103ab21656b74651e9f48956eb48b75665b0ae7b3af5558e7b8ea352caaaf4bf8b4186f9ba57aaab2328b5ecd82c9fdf84d8b38612aed3e4d30a0fec7550ac5b3c9695ecaf799e7bf7eae19950ce6e975752fdba82ac92fef85db1564cc39e419ba84bf339b4764865c20b4f89759ff3f40b5d9a6f05fcfbda6d5990da28fa3d55b2071f828557a6b9af87ba056f26bdcc20d9ba96819b09b26330dbcd638ebffc4973aa7c939e19694bbc59ada27f344a49f7816ed1bfdcd281219771d53e5a976b84a1dcdc0c66e94bab08349c356cd0499d2e6f81d3f161fab8dea19dc5c650a8aec73217626437fa052efcb4b352aef2f45fb5c64ef6949328ded91981dbaaaff4f93e648b3ad58bdc39e55fb8b9aeae35a7748b7eebe3)))
(br 125
(br 159
(pk 6 27 0x7f8596ca1b3e45d3f8cd2bcdf5181595db63af5555605428b93bc8a1e7f80c06cdfa15b99cae95177dc0c855f9738b19ae85dee57cf41)
(br 89
(pk 5 25 0x459f92c66a55ba6c151e9750a4bdc3fd5e6d8f66762647ad87e1a816bac61f8595d59)
(br 114
(pk 8 25 0x2b40148adf98288bbf37eba9b4f82d3290f9e97bb7e092281e0f90f39e9c4cbd8b116bb24d2878dcbf1d3390d1eab40b5d2ecfc731c14ce1635d9c146a1530e6da725bcd8248ac74581e7b07f546a6fc093752e19bf8b1ecdfb3a043f55cf05a499955de1fa58cf590cc092dcf48af46737638677e63b299fccf78126cce8b328d643d72c67b2046a3da1f25886f1ab555a2c7193bd6e1551a5d25168f678f6d726c251903e8b3bd9d02495d626e61a69328064d36c9697228c8cb8eab4080dbd3723d9d8987fcf34d8d595b82c7b5b11f3e44a578359d42b75557)
(pk 9 31 0x5e82c94ba85fecf35ec758cc306cf9af562474bef334ca85c0a333f3eaee452ac0625cd854655a734fc4922121975c6b05bb6a104b3d3baac6645458069c81efc96d8e7792d2a1730cfc04a12059c34740d7fc6b7c0d8cfba3da7c3d99d7abf0cf427a4dfd050375d9e06b5cbdb1d2440968d47a3ac7674fb5d259f567d3581aa130d9e443ca16d0b38d612a4b5d02ab1fecff55cc70bbeb7eff67b74aeca7fb5cdb1d46b64a129de07b3c2a9dd7a910543ccbcc574d91e65d71e9af87cd7d5eaaf63855021e9ec3567cf9bbbf35c4a45a587f0f01626bbdecf229de0d1958a9a150485c7e5aff50d5136edfe524117bc67d2d71f384acf1ac33890cddec940f0b2bd04a1e4b7d63a2cca6e1893edab7d755433486feb8ea4439257b0e6c694ac6de97b1e2fdb49f07147ffe21d6850f04c5f9a8f69dce6ca4f8ab119d346baeefc8bab591860d9f46c752e32c5035c57a6519cdcc3edfd09579e2578cf56c412bd4a8282ce26543036a9bf0ba296387942b6b7f7))))
(br 155
(pk 8 30 0x2e9578eed9a6a303a6ef4650be690c32f3824feea2cab950ddb657338618af46cbaeaf86af18f32a8ef4750d744abdd127ae1a04faf03c0e4dd7dbc2a5f82a84ab6735c2e7a17fae67c523f662ae3f3e3780c65142ce1a130d7658f4fa19572ec45d175958e77806b31bb449a0d379a6156e95d852a2ecd99d9ab6376aa8c0e9f33a84ef1ad394ee334595cd34ab46dc6531f7)
(br 107
(br 116
(pk 8 25 0x3fc1b2fdba0aab6fe2ee34af338bfd775b4a7d9e2ee191fc1261fddcf27eb25e84416eb05d87e6cb66d99f420ce4c1bfce5ebde0da313e2e51deca85d3d2c4b60b1ed2acf61c4133e7c11626afe9336cef661d2bc63508ea0a6eff8b9a60b44872ca1ee44ac804660947b0fa7cb665679565ec8f915d3fb0fbf289195b641a11e996dc62f7fcbd9f23a86b2e2df5f74b73152d2c9a6257a61c7bcf0e4b795e1fd74d33fe546567c89fe125b83d177e475313e4df479af2eb2a5957f036a34af4487209059f05bc9ae6be1aac1a164de5b46bdd84ce31bd37)
(br 115
(pk 8 28 0x12ee6dd4fffa7233076f5a77558f52a14f7c3cdb5546c0a7af1eb81603817ba16445b25eded66bfb46f02f1aaad605c32be78679ece29f4dd112d2a5762002653193c32fcfc3135c0535c649fbc7462de32efce3c4cb733bd122b19942aace77aff316886835c337d1f1945c1aaae33e546cf7b57ad1229756ba133c939f277df9c414bf5599e7483866fef426c9a5ea92fc66fdbfdc46c14c36518c742c5ecb7d7375b6ab15f0bcc0b32bde7c0b092dd14c569bd37)
(pk 9 26 0x9ad719429d3136020e8578fc9b9c8e7ef05cf5507f9fdf8d7998b72bce7225e85fdc1706ccf051fcee0766ef4025f8665c979f3de19a4709b936146f4305d3606cc3ac60d615ea57dc57068ccba891faadcd9495edb1466f34ef415fe9cb3cae4999096d3842e5d34d9465433746731e18cb3e32afc653d0c8dfa34791ec3bd46dba61afc61d1e6a9c93f2f59d73fcffbd37834647e0a6558f7ec449e199467f74918fc7f2a8b93b995056336d22148ac23133aab8c1a3f85d04b64505cf26cdf0bbe46737a15b81cc48665cf490cdb8ccb657049872282cbdb59b69b398527d740abddf8ca0b8f03b2fee35016164d1b43deaaa67a57b299ec4d19b23dbb7a46d7e7e4f81d55a2f536d1e65339bb9ebd2b917e845417b5bb9e00a69ae16ac1fd53398b4a3415bf718646abd22fd194f60ff9fa247ebd089ba169558ea7c14bf37994894df33ed8ccf1efca198e9c586cfd72dc0735528232e1fce46db10c3dea6c6fab2acd47adf82c158a9f1643ff737eb)))
(br 181
(pk 0 0 0x0)
(br 71
(pk 8 24 0x5bb0d46bd55a2dcc2ac4ba736f06b8c62ca1b9579a9592453350f36df2b44636fc114da55176e43cf202066f25d92d145a54ae6d8042c6f4a994aed17ca4345b98c66db254d822acc1d72591fc6e9b50a77558aedb7318cef0592d9ccf5b1892c63a48a674581e0b76d365eee963ac81b1955cef1765463cc2acd5b96f08c52aac8dc633edd0599cae9ddccdb19adc132db4cf73f)
(pk 9 33 0x6d8c5cf6393415a51e6f5b71b1c74ced2d7199aa57af40f95f62acf5bfcabc247af5f48a69418b7bc7f3bc7fbaed8862e1a5beeb626d8feed85555124d21a2d9412a4dea079de1736c0f92d84f73f5716c7e87db86e16cd0cdf56e572dfae482bab16195ccd594fa5c156efbaf2a26c175f98ac8c748c675de8259b03e6d82ed20ace522855ef0525a2d861e975573d73bc1b64dad8069207cd52bd7a573698a47afe803b3fec1b705b37132ad2585542e9f7582d74d76996e1ef66e19bc176ee33147c0dab13512570052c1766a7c57eb248ed05adcccdd42fbf8666292ab75934ba57737d21c68c49abb90f78a4a36da19a662fa5952e0c7499adc2065d6fe878c4052f898c3b70bae2b92eaab33171a49a97684cf25ad810735945dc62ba6bac1762957dd759835ccbba21a265b7d74944b34329bd1f175acba666bce4175b05eacc4d5cc7fc69314100beb9b283e2dc6317b378b914868b36b130c6c5db03e35a452ca55bf1be246deb3ad34bafae77a44fb8ae7bd09a42bfcfc258538aad9ea1195860ad297d702e6989f4fcfab6f73779)))))))
(br 159
(br 115
(br 125
(pk 9 32 0x892dd2cdf552da5955d7debc1337ccac56fe154b33e6bd5d8995fd5e7d9576c631062d7425c59773d90799db18c2a3dadcec047632bfc77b766d9f0b0ae15125d7395e1df34a95daf22059f4470f3fc8b5705404cc4a93eaf9ea143cca8d51af555f2488968b57c725504c38858a0b6fced3bfb8ff8b58c4b76437ca3abd736fc6609addee25e77016fe5bc4a78ebcaa2a37fb705977678768afef2e96fcc57afe3a147305850bf9ebc16d79141d88c86bb886c120d37cd7af5572a0519914d786fcb9d7a3e6522aad3f9fee053de97abcdfe1e67cee0b633eb73b75592af2ea775e92d5fcd780ad0dbcd2a570d684df3e474fa9e735d63bdd7a0316e4be785143f3edd109dedef5518c18fdc24837bffc3316c6a5d5c017bca9561eedb1cff0b368ab6782a856c2a09b98653ddb9dedfe5762632e38ebb6ec330056e2c5a0bd5e1980c01bdd428a4eeba2db3d6e3aa70949dd16083d82c04ed165bae43cecd7b578063e703e82c745977e9e29f61a5c1a8d198cb63343faebd01576d8f3cddf5eaa053bff19eefda3b5da656b909573b89776aaff32b5d3b97b1bfe7a283957f7d8b4b17)
(br 160
(pk 8 22 0x1b3cab4d55539d9441245d23ab1d8aa361cdb55a2c8a6f88542076ba9cbae626c1eb0d2efad8b3935cb58b9a2d7395076905751a3310add6b04a1e3a8bb9a9530e693afcf00c8bfe11587fa3b02b3283b88d5f2affcc7aa13586b442751d9693684a11b67be63b7fb5fd49500c01a2c460e7bb451a6180aa956aaec76da17bcdcf3e45c8253e7adcb6cd00badf4a65d83)
(br 146
(pk 7 28 0x112925a9f12fef0def75d8ec4ba72d35eab62a8df55c019129baf3c3a6a2d7fafc831bd9ffe679eb775b753b61f43d247b0b81c6631a3e9f25c3b97e3a35552694c17ee08f7e7f9feb4357bcf88302c5d6c754eec779e41fd651174e05ad9dc334fa458afa576267cb3d8e6d4b9deb8b4957dff4f)
(pk 9 26 0x142b49e152fd543fd5cff9f03f89bdbbe2834ba84163c4b4d439418ba7c1aa7ab0deaeddaf81466a1f5e7c822fbebf9e67c89baabeb5b017dd5b6f80e0bee2856fda059dceb0d67cf937d55ee6f2fd3bbda0ddf8e8a35dacd27e789e6a4d0377eaa7bdbe2785a75bb846b59355f00e895c09bb0d774176eb7c0a5f95c7407fe27dfec56ebb66f36da25707bffb9519be5f9ab1cf9973fcdd76072819f2c8d3e629ac18cfd1f73448d679cab4f946c7f33e5e84dd41fb43a0b3bdb8ff0a78fbc9f45fd5655b79571f37b2adbe55b0e4faddca7cb1cffcf2ada289a8c354fe29bbebca347fda150367727ccfff3e5ebd3b9d1dd0eb9fea12bb14355be6bda3a9aeda913ff17f0b45bbb8ea4d35edd04ffd560d0a378235a2de395c11c6c3d8ba7c1af6826ecff34bba73451b2d8232d01b6f76e50349aff6f85b5ba4976abb9834baed04df830e62eec9bee0d68586f91ae6aa73b27efc2baed732ebbcf65))))
(br 125
(pk 9 33 0x1aecf8b4c44206aafca9a0b5780676c4d63189c120a59169b5b2987ca5853fd361616d2f0fa44976ba0916772c62a4ee5b95eba2ee393645a9bdac758d42656276e639be0b414ee2e58c2aa37e52e77cc3dc3c8b03d3b92d42ff6eb7e258505be5045f95b85d2a87c9fa0f6cf8b278c637e6cdb2289ff2b1c0348824ed0f5ba0a550d2dae9526dda45622dfc114e5abc86a50a94d120b6fcca72a0ce71981e82cf0ba4b3bdcab5087f5b93bc89ee16dd176c632f30a558b8b1a4575bfadd1292097bb9ac440f90df2bb1db38661eb42afdff56e6550bb66fbdd5c5b051d4155678cc2a892d619d826172a88d8e320e85c237aa8e4cb4b60bd539c0469632c7dfdd8673961867e8116d21ff9922d3b5dc653ec9910b73c93fe120aff42e43768a2c6b464df4dbf282ab7fa0c664b671550464465b4e45bf921be57aa5fdc45b3bde0925bf20aef10c7fcdb1361b4b9f216464f1765b397eb7e3b0af75e824062ba54fa154e9c678550af52267b39158e8b3b3bcda5b258065741f5872bdd756ea31a93c4f2e83d12451120b1d5ba9b10b5dbf5096de2b11518d4e55aff671bfb3d12b7de55de8670f4e40ae763a2d2a83413bcae5301)
(br 145
(pk 8 28 0xb9fa1ece6eb0594d956b368cb859a6e8508182b2e13e15dbdaaa2c89fff329d197131cccfbcdf3e40a3b267afb841e6cac7bd0cb84cd3b83e6d92d15e0ee44de216414aec4def287c158f4c773e9351a0a34752e3337eac925ebff982f592da34146417247755d5390cd5956b695e43c2f24f7abe11ef24692d84af722dea57a72974ae10b925de4b199bae759374e53bc864b1fd3ec3656f8abc2a60be6e78ec2e331bb0f3b2591326a5de3849577a8d3b927fc76ca5705d256c7e73d1abd49915fe973bc7f18cda9f1dfa7dc4c3a86209045f3d4657638cd129736995898fe43258768253e4dd21dcd29bac869c27dd8cfd5d)
(br 160
(br 119
(pk 8 24 0x1db7e77cc0349ff10b14e7365b639143a5fb5c256e9bccacf4973fa32533fd69cc5099108764cec5ce517ee6fadd687d3b5366f249900c33d3544b1091466fca5917b1ad16897395c27d32c88032ad59df58ab1701ccfb9567fcde6892c2dd24f3108b8febe71df2bc657c9cfdc4b3abacd29e9a00dfe9277bdd2258cca5b4881dbf10c59db4a24a6cd4a917b6308f677cc42eb3d7bc62c87e966d180b90fbc7b5578bdac76fcb6f504385cd9b9e5503d099e7f335945b4675c89a42eed6b314e54d02f0f3b7abb7ef8622e490d8e61c8ad22ab0c0f9bf09db5c5ecaadaf71722cd67b80cc791b9)
(pk 9 32 0x1ffcc430131f3d5ed5fc1a52a2a72c71191556d7044029b2de131cb60f89a7f06b84b66526d36dcc2a273eb2de54fb6b309352c5d28b1321d0a79b426da53c46c5377ad2a3bceb518928d0cc5afe758498a1a32c3c5b694b76459cc029117b7e5ba212dad661ab46c7f44a7934d7eb4d92c8687c10103e7252a01ed8d3562e41b90c626eb99bdcb90c85d86ab51bb10d74f74d0baec9a4f5dc3b176bc7365eb2c65d9275dac82437b934329e76dfb481b51a4fbcb79124a0a95465b257b986a2f6eb5a6c66f79361e01f0b8d49ea54da84f79d269f6d76e5bfb82e5ec07f49724250c89a648bbd5e11f73c0da3e9b26a1e171fd572ab401e9b08c5ec11289de95b704d55164d46cded23edbade1559f23aa08fe6d7bbaddb5313cb705ead1f2deed6798717b7af4aa4487bd52642eb036a35a495134a9e68ef3e9565da16fdccab7673ed8fe216e9fe1a9e7fcabdcdeb926d0c2e03))
(br 202
(pk 0 0 0x0)
(br 80
(pk 6 24 0x627a5253ce621f7a0b14e736e4d2ed7519f25b0ed08ca2305cea32e38cda52a4fa72e94dbf5ca77)
(pk 9 31 0x956867a4aad3e89f790c7f369954642915ac14ffac9b605a16b9fed25a15334e4da490d8496e62d19d10eb592ae782eba3528bb0edfe2f6c20a9dd3653eb8062e0782165378c4d262ffea327c2ad6382f4249cf28e694e217d29ccab235612ebbc9c887f2eb298de5a0a76f7a786fcaff7e1369d90dd69e911d53e758522d949b31a1e279da58ed9d3b9d655ff46d0fd12f1c16570439b58cb56b25826aaa34f3096b289ef90ca09a7bdf3e2d415190cca89613d8ff5ad3dbe25e78ee1e9dc17cc0a824b39ceca2c304d1aa1d73e87bffde291058295f0e88b75cca6d25a09de5146d4c5296f336bacae916143c0976c7d23ee2687a258e5a760b92170426f9b4033b176394c9f9b6e4d8022e3233412da54173deed247686825fb08b79e3af95f90b79e73a6cf97336c2ac8d55ed3bc3a733e947599d10eb3b9a21407a10169d349326854b63368a54b9ba66a2e594b77ef51da853b8865ca125c8466d17aa7c2a652696dbf4a83c4ba7d4e32d08bbd516150ef1776109abf39a03d423321ae4caba36d6e214f174a1a7018b7cf53f7)))))))
(br 153
(br 151
(pk 5 17 0xc97ab726f78ea326fa3c865b1aaaaf7fcde4b23659d576dd13c844f9f)
(pk 9 40 0xcf4f8cf43d9328218fc0e839edfa7750fbc6c65f136442d77fb94670aa7dae2e37f86ebbd17bee9b613b6696ea6d7fc99fef0f9d7c8c6a4b26d2bc1d66c9fd7039feed55045c173d82f3b45107c258be7a3cba01e4c2c9c4df5ba3c7a67c8ea3db3d57645773552e85506d601f9fd69112ac70865767f1bcc59a21f71454c76674f188266543cde07d052bc206fca44a64f4330cca3107bd35c6fe7cee74e60ee6dcc67657bcda0aa6c7b3baf4e9345ccf6185443e911acb657222ddd6b7bce2c50366fa3e1959c853b8ee857adffb87e4b891d8fe17411d4fa582d36ed81e3303a771ef99b52ad77bd26c4cc312fba7149a8d66dfa7c55db1fcda6176f7e92d82e19f3488fe7e20e1f71da08ffc4cf7fe68dd095dbdd2a0778dec180f20fb61f8b81f1fc6772a8de2bd8f05ace2e0bdeb78675a6d43cb6f780ff741d90f7c22ed91ef377a49d0bb60b1aca1574531da6788878bb65f96912e0dee8f26d0772ec0b6f626c7199ee0f2d93f041d175ea47de69a1874ff50ad4ee3595dbab96ca4506121fa998ef76b8ea947b05a09352eb18ef64d39e678aa84b6cd379a657eb19d3e9cef))
(br 165
(br 119
(br 114
(pk 8 29 0xcf0aaaa09f9916dda5d4abf29559e1fbb1d77840c3f5a2f47f33bf37f32d8c1036d37e0a9db394d0f1dd5e01f3d16aa67bb6fc6f2e4f01e0f9564956e61629ab87e4132bd2f4dcaf066fe861de7e3bf7e030cf3f2bc496a08f46305a6c860187f42dfaab7c11aac088f859abe2c82ae3d90c0f20f98caef2d87e0337f92cf5ebc9bc651eaa82a2c77efd9e432ba6dcc578340b9c4f99678eb0d4a61c570a619dc198b7a2b80c9e6f21)
(pk 9 27 0x20442a11bb3c5705aad146b0b6b537122be388b160efb6c5c0f09ce3b0b8293466a50f684bce1aa8e82d56651983155bf5a41655ea0ce74333c15bf4176e5441c0d7a32aa3fe615d0c164577883823fcd20a78df559bf37e64bf38a44df4eef7d52af3c79559f7a80983119cab360612b0dbf1032aa7be9bd40fb65d91f1f88bf996781fb9016ece709542d932987bffc9863b9fa5061857268dbe98cc234f83f772eb061299542d92d03ec502f7e6e3e5833b7a92bbf30dc9091f2adb354420acf2d93d0c82619defce75581209d0c885be481fd5e132a2da2156fc6e766f409ceb948a7cdb21b64fc8ca081e764a87fcf50aaa44fc9fed8ef64de379ce5f9d935861500e07985b4097e67c3d89a5d3ba7c5d2ad93bdbf21a3c849b57142336799ec2422db57b28bac6434895c40b281e3b3f05f324d9f2a1ba84cad031946fcce79e67ca981d587f390cb5e6784a318f72e574890f64810873ce2af8ddbf6f5a1f811bb68f03e82df90e19de4b2175b05e7722ee986ee72b942cf21eef990ca54ba9cff930d344e4333b9f90c3fab2bad3655676ba612c0926745b10a54e76f39a7739c86124a642537a06e6486df34aa7b383fc24f53))
(br 115
(pk 9 31 0x761a95c2ee66fa7703c4293059726b649e4ee2ab30360871df9157adecf5599e0553bb15bba181e1197f2e920d1aa0423e5dc77e04cdc423b6537e7a6dfc7706ab9f05738b798cba041a36fe4ca2bec8fcbaa63293c6abd3baa13d3ff90160a3def388439e2dd9278433e379707aa7bf80b535e8852ae6173bd265d4dfea82eecf37c6f8b2ed964a9f49bad249fea37f7e50dd86ede759e7e0521558dfe7389815cf6fe7cd9931160d9a2baac42c79502740c5d638082c7b20cdc83cd7a1743c10a1e53820f3137f33c5dc432e879d6019322b40c1aa662e667ab85c35826fef4fca09fad03435833108d56e6176cbb1d9f93bdfc9364bd6ca7ce20ddf9bcb606bae728333168df4faacc5cc2fb26cdb8048321364cc5b939294247ce4a1abaa7ca7ca7e74aa921d825bea6fdb24529825423781c32086ad94af4a8f614ba6f988167d666f069bf8120d5b9af49e03)
(pk 8 27 0x64153e573887ea1478353682b181f5b99c860beb5587ec4559ebb6b1aed7af37ded6150abf0227b790372086fccfe7b251caca4d190699f869b1a8df1967cdc8fdf828776ecf7bc151eab61b256f3d608b98d97587249766bac857a2ddbd4c21aaa10cd2e9f0d5861a766f0eff2ca7e5864368804deaaf94a75613eba97d95bae42566a572500bb2d298cf9731b4b90c0865cd2de857a373b0df645d33f58ba8619d360f324bb653c152c76ebd7aa5c16c2574a85cec434fe60b6261036af6fe8db255532a44db5e96e4e440c6537839a4537fd9049061e924ba1974fce6cf6f09bb73f7322af5b25dfc87b0441250aac75170855cde65615eb12dd4cead)))
(br 171
(br 115
(br 146
(pk 8 30 0x9726cbb0c0f1d2eeaa418b4957419b5ae95e67bb1a56b143c29b5e24da61cc4b6357895e54db1b7bf76c9520c3cf6126250f788d40f955b9b65776da6538caae915e9c40e69a77315518f1c20c2a0b5e4969c42cb733c7b0a8b11724df61f0b7af1de3fd1880c3de683a85b3c2578b5c5ca712654575bbf0b9157c194f26d11972311f655eaadead138b3db48f4337e93f9187d66db45ea178792354939a6fcbe3d64b350555e5bae38b110c0635330ffdfc94f)
(br 160
(pk 7 23 0xab53999ccdaddf74b7fca3667ae2ad9e91e7ef0ddd7c387a54e673635d4ddcd35d3c177bcc4be6b90ccd82b444eb96c2e4f4ed765f863ccdcaa74b75300cab7375fd0efe815a0cdf71173c32bae681ef50b8e806ba1c46e8f8d6f7a8c0e07c97d35d2b07bf)
(pk 9 29 0x15ffc7a14e28d9ab34c49a3133368063ead9b96f6637e5fc3257c796e9e3edbd506e16952badd4c6217cdddfbd51f618547b6c14cdd1a625719b1c9eaa6d00cd6ac577da70ae6a4f6381c6e3adcdf9352ba9c5d4f0a1ad591b8f69317661bfcc4ae9ddef479c58e41df81f3e467066e9f7fc9a3734a3ead2ea7d702a8d619b46e4d4595faad72dcccf7b7d9a053b8325d892e5bfbc124d3103cdac341a98f65b83906632e9f3ddcf0291adf9da0c2e77b7bcdb30cccaec701d246f56e7ba20eaeccaba347b5e040f7fe8919f31a8f55a1efceaacd1b93d1b36b3c0353a04c4e8a3763b6d3eeba35549acd31478fcebc1b0cdfc09034e02a1b1c2326a075786a74237f4d475bf376790657678dc33d755790d059a4f37ed7a737eba15e0e7247d535c9e6a2e956570bfa317d5520c1f33fcec909a626a8f4167a98ecda0adf96c0f2340f539f26f96e7ab38116cd48bcf37e76c4fa6e1b9deb65)))
(br 163
(pk 5 12 0x168c907fec8d55bf4b8cddb2db75ae0bf1a8335)
(br 155
(pk 8 25 0x233f23236efaf866e10326bde61851954cdd9dc9c8692e33b5cdc2f568f2e4c4cc3755a772198af4ab9757def25c283c1975f0c0f06a3d57928ca329b9d174c546f78f77e4bab0c670b90d368233638c4ae07d242ee6c375c1d5abea516cdc46f0edd92a3477bf3f2c347eb8c4e9f91db159bd435db7c70cab06cc3072ac1e3aa36fef48f34dcc5bab2891e0f05557a08cf9aeb35f2519ce8d7931a19c1f721b8ea9b7e1db30c4ea31c2313719f34cd820a492df59d6ba6eefceda9b9e1b2e91bfd203399d5e210366a8c0f0451e9257011e634ee44a9cb2956cd6da7710842d29dc9af18d2aff389a14123282f584336afb7e53a7)
(br 80
(pk 5 16 0x2f5ccff3a6d884b626e9f34d7494f24cee5d1a988e3bf298dd06b7)
(br 145
(pk 6 24 0x3e119ce8d5b2ee0881f84163a914aeab03d7a456fcdf4de14a82c75109b643fc9a6b7338c6e4f973309bb7a3fa77731089dd745de70416b7d737fd653)
(br 160
(br 151
(pk 5 21 0x2dddbad840f1e6fa3e3da0d7cc3bf66ae4dfb13ec3dcd125d19bf38dc21aa8d)
(pk 9 32 0x1b8bb242d8c64d5b759e46f597701fb75cb999e36fad2677b2ebf3a3474c568bb225baaff21770c1066dc8a3faacba6e16c5c7b7e5223fa49150487e9242f9a16c3f38e5fab1d32b3d225a36b89365ad305e1e38db9372bf5cd0447adb944b4a198572d22133f36a91a55cf3308b76d147c8aab37c5f7af03bde21489941167aa8f5ea5219b6eccaaa2f884326f6e5596b134aac3c355dfa78aab352ac232a338834ca74d31f45f1baf9c86cdb78233c6eab1d10fd929e758eceb8f55bde71679d6c78b22e4fd4e4fb051249c34a8a332a2d8e8d8229e12e1208b886c710cdee437332082fa4ba69e69342e85d637af519beeb31e549ff5885dfcb6eb8459df5b296f85ef268ba5ac24d7bd8a8c8a03caae77e0dd686ed736d0f34d169e622d97c436d254feb918ae89fa4c3049acd535d30e4c3bd7abeb19052bccaf90e136da492745b57c75563663cb23aa6c92ab07c216b9ac9331aed3eb5da62ad37e28a4903e2173332ac48edcd0cfa5ae67f1db9bd59efc96c0f692fc42954d1f799b9366d6383ba0846335526a27aceb49df86ea6cda7))
(pk 9 23 0x1885f1286575988cfd5b35c8476469916f745ecb41e512b375c662dcee39facb99122c852b4e108cd7c65295dd19ea4f3adfed72bbb4ee2f8b484d4ff6e9f4d9465af545b03c9a87b35162db92bdb9265385d3642c8ca7d1553294e6e354b96ee6175a0dc377f8d5378512672882dba794ecf05e4d8e4f1b8bf9a32ae8b43dcd8bec42f9c51e95414ee27ff95d9ea6745c9ae11fab29eb9a6bcee5b7bcdd2faacea8af4981c42f7a8c6aaf9c5d99b2edf9f475ba3d940ccbfe0ba0b6ffe8f6f59214557d32bacb59ab744a55cc07ee407c3cfabb24a79e46e463df6eaba2689eaca6ee52dc4221cd1ed8eb916d88b5749e19e3edc6edfc928189e5a07992dc423ad76fc6e09f78a602feb5cce3d81f246edf9a8da374985f44097f2861bb3d393384a5b2e3353e914c5ac59a376d846da41a3a8251b36c25705974c487fe03)))))))
(br 174
(br 155
(br 146
(pk 8 36 0xf6b3a0cbf1d1fcdfa72a9d41ab362a8c6a8f1174e19b3c91ea25f921b7e4982695b00944c55a6966eb94eec0ab99f0b6e51683611d638ccce1185866935727dde2dd91dea61d48d8b8294cd345a95db12f3546572fcb6c8c335a07b10ae145b9a8beb23c08e3ec555826d11ed3e62a3e9f930a075194c7ad759aa84b23ff324e52c6ae778aed3646aaa77605a4e68a79f5a6065a4b479de89599a63d2fdd60205d2d66fcb1209d79)
(br 211
(pk 9 29 0x9f763d9157eba359a62671a9ae6749335440f6c975cce546a4ff28355a097e69aa36ecd91834152e87b555a83598155b3e02b1fa589d127a566aac8ca23aa64947a0a4cd331068dd06768d94d396bbc8254190c7f3f3db6fe9162e608b7f610974af4e76e19d885d7703e19b4ce61636c682f7cccfd605572bdc16680ea65d05d6ec20146b340e0a03bb4fad0ce8b66af45edded85db1fd6e31172b8b42ef33927cd776b36fe493e4fbb1bec9b25a533097b66a0b7f469b2eea815620881f288d6cd2e99b546325043dbc8baa62996a0b653e6e62663393a960bd88de239a1d252a9e9aed05cf43dfc8ec236bc79af4a35db7d47973912afca1b6abe4d71e8473b408f9faf0b5a6089d526731513eec7a1436d55f8db1a469d981b69d1db034e6ccc252d98f4ce6e491dec5f369c7ab6b08dc144b6246eacfccf8c4540d5a12e0d3e3d336bb3f37259bd507a46d05d59181e36d55b)
(br 172
(pk 6 26 0xf547b9b888f4c6b04e536b746ec8d4a158d315f2d1104367c8646ae5f28dc66eb68b754a35479e97e10fbb0344641bb43d5dac2618f2fcf92e98a985be1c6a7f7eab)
(br 201
(pk 8 22 0x618c6f11ea3d269c377b9370aad0df648fb747a9feb3ad7e2ab6af5769d185686926cc3761512e53ea67e4ab4eef186b5a56cbd29c741a3559a3d04b6c7c22e05ea9556bac518b1ac5aa63753e68b68f8b41aa8978649de69b1c5b9f0764c124d7b00ae4a65aaea6298d9a175d3d5551e5f9ca156b80fe6aabc025341334ab06dfd1e5d414af1735d6906cd0aaed789a6825a5f83c9ffc916743d5779)
(br 196
(pk 8 22 0x8d7416e6b79249d93396cae45ae40e9cd38ba022f60d1e430f55c02674af59faf41298bab92bb996c1eef4ce12d380504a784fca3c1ef34b12c1e5d1df84f22ec927d6c672b9e54c8f1eb9be412f09775c758a6994d8eb3bd1bf9ac443669cf08ead348969f1d589cde4ae2582f34b75a2d5d27d6e572d2ea196e1d67f140b5ba3c1a3b55d843e1ef9deeeec745b35e2e220ee3ab753b6ce33b9b36dca6c52de7c9f5d39be4247745dc0f0c257111aaed1d78a57a7dbe733d2edab37)
(pk 9 36 0x258ab4f96d885c7f2afc404310ba7d2fb62942ec51e672c4a25f96d16ed81e3feaf1e94ab355b14bf7a8f4f207dda3a5da5da2fbf879777237d562f63d6eb99bb769b8a5395ed62e1be417736b81e3a5ac56fd05737a1bbf2ae5d6a577543b20fc5426aed81c7ab31d03d246dfd7282aa676fca7845535989c88f42eebcd0fe7c9be0776cbf29b7ed70ba9555ea097f28f4cf54bb5d88c6de182f3e1dcfb0d663aaa5c845b59b4e4baaddc7503a361552804bf33b0fa72c36caed37ce66b094db2abe435faf2bbacaa2f722236151d5ebcbf3552b16297ad97a98b458aa54e4253a1d5cc62c7bd62d98df9f18accce5ded82e7a1edba55eee75ea50ebcc7ac54f95c3d359ddaeb18b3bb145cd7a73173f9cd846a0b33bb6077a8ea94f978b0cab6fbad8a9f1e9b8dd9175e6e9))))))
(br 119
(br 175
(pk 7 17 0x779b35280db895c2e8f1e828dee7c3d05213497a6f848d7afff235069f7af3cb5793c865a508502fffa89f171f74c1acd5fd8aa352bb1439a4368b7f2782eed3e3bffaa41885423c9ba7d1a1ba4f0c171be6981822c727d529954ec6f84bd49b37fcfcb65b426629ba2cd306ce0a607846703e82839275f1134a98f493bb483f10d74249c68ec54375a0aff99)
(br 163
(pk 7 22 0x67c57d58c6b7364a8b25d472c37115095cf90dfe3f5df5e43e799be8f12d5c1bb3fd837f87f0a6c9666ea619ddf6d9a0c6df2b96cf91fe10ae333c8fe6da850fe60a419ecb5f59a8f17)
(br 183
(pk 8 22 0x2584784da1ff330d7557f02f7b0417cd37e43241ee4a7c16576f87e49175a4585cd772b3dfef224ef4dacd2dd294a6baf45dd8bdb924d7503e6f8c66d9ca17f0ae173b794129b0be99f4924bd1737732191fe699adf05fcbdd2531da6fcdce71bf6ebd7baca726170a0dfdd05af62dfe8f50896ec6eeef5cd3bf2d0d7f4a637dd66fef4dce68d0bb21173f1b5295c2e1be786fbf61051f2df99d84d39fea6fc7ee6cfaa05ff0e2da72bd5fe8f0df77d721e0adf8c635a24b6917d10d8dd8e67e105c2cae63f5843ece52c7bb83)
(pk 9 25 0x16cd941279a65a17617d5c8c8dd5596c670c959de89606ccef567b481dbf8f1caf2430fa7ba3d3032105c59ce04dca14cbd99caed221c28d17b27bf1e67c9342da0393907f7adb16c21fb94ce458ea218f19c768cf494d9738678b6c8b88b8d0ed529ce08e3d49475b1b7c6b8cc976c6b52bfc428d2f45f34494d606571374b99e461ddcf789a7acc23f212267c693c8fdd7ae92079de328d6d35c328d68b6baf2530985377e2f79b77fc9f431d60c11809a8df9695705d9a0a09b0d590c7d939e7ac89eb4a34db6ed87a424fbe9bfbcf587911bbc43625a45d675a19bbafb23745ef1d9eed90d84eb21b2b887144995fbf3ad3e3c55a4ac6a5c76e95cda95ef176c49579f15c420a6719cfc5c1fcff305c0fbc5dbc21faed5298ff4ae07ce536b98f7d661b6eb095dcf3c5db5ed3e8fb330d9bc1c91fa4cf24f6065a325b30e934cd2866efd59a3c33c440d984523c74af7af678b9ebffc35e6947d61a6af34196ce6328f7f84a77b0376df45cd3639f4fd9a75375138adfdebb))))
(br 173
(pk 9 28 0x2dc016d1b4db4591eae3f00b9988daa2d92d0beea2cbae6571ed066391b160118d888fb91acae1745bb083b7fc85d1acffa009dec939822eadcdf0c0d491288bfa2a31530bd33c341916019c8d555e12a098b4ccd0471efa530ad507b336c9caab479d8f46aaaf4155eb793e9da191666dea3c7a2e70dd9875493abc66ce486c930612987d661ec99c86288cc6ada36a1ec748d905fd6399d6eed85d9aebf9419a49f9c500854a2f25a8785c5a37bd1b4ba371ec49a6671e7aca627386833b339a6fac4331a8ff343bfcc98db5483824f21e4663e12688b0594dd64d00ec9b629db85d1aed8ce94198a3c36ede82fb261cfaac75bb8f28eed0771663461a51b888f76424141e788bfce68d97666e95cd52366d1518b351e15395e2bb556ff8d1e88bb91ec1330cdc6645b11b45411c69727a047769091bf421aa6a1794d4236fe72af4bb8041327b2334db23d3414d797caa54b)
(br 115
(pk 9 30 0xd47fe1eca3e3f91b1e15a26890a444d8b0aa57b1c9fcf3fe0ccf2d8d904a13aae48d11b1c130ec9a36aaf2fd67ea16faddb1e8f61df534dcd24166e68a4d726fa3611af42a011be4668851ead48a3ded518852ead29c8d6b92db3cbf5980516f950cd946c968785df949b231d627591b4d1bbb675c581f310ffd504d31acafbf142ff35419bebd68942ff3a1dab2fc1a8f7b47a05d1843bf05c433e5be7b1c3a378b59fd03abd497053e41268f4c7b4f8350fff3f3262d367af7e6cc6c83cf16b1d160b3734c37922b85d0f491a4b1c3218b57e2378791b45666619fce7d3c7f884d78723d2ead05bb635b1d164d59b3f3403f65ea1fdb2969cb449e23717062dc8d0f64a8f27cebed5029b26e4304c02d26c8a93e4233236a944128ba0c83f56fdb4b910fb9008cf1773059a6eb25ad02f1f7a08cb7f22d67a887efcaf4ebc2b1f1d0558a9ff42d8752d249fbf897735425be81f311fb0c022e6911ec89f6e85c14ebd91a769ca355daf1fac523f640d8261a15d68230b758d77e040c5c0269be5035e257c375b9a490d55e897d30f1312d76dc876897a5f93ad74618bb3c1aa2ea3d32f28461290df2badf572930f3eb6c1bb)
(pk 8 28 0x46edd3eff67a3d3c14d95d3b1b55c67fc9880572eb468171a81dcdf45bbb05b442e0a212bb9fca0fc9ffa8f82dd8dc07e64f9091bd10ff37ac9f5d27d884b76074944a3e09bfcba627d4366de9a54ce843391bbfd56e6ce070b97414aeb72982c355b084df3e423479dcf91f9e03ccc7f94cae0a5d0785c16769f4d3440409a1ec84205107933a72a953e143a6ebd5c8cc2326b3e349f03b86da3bf8fcb669834e5195cbb7f8d49e3367a95b211936a9b2bd059a601615c974c49aff0b83121fd90ea6eab6e9ba6a7ca3c16b96166b3a4aa99a427786dfad0bbb25383)))))
(br 115
(br 125
(pk 8 27 0x26221605fe7f97d05bf1dde84b63f92bc0aadbf4eec548bea8dae8f7b47a8dbfcdf27cb82fefee240afc82fa4f7fa77a12845f3522d7a77546d150bebd0aa5c6d0a62a13a1ea04dc832bbadfe9dcdfe7cdf46b5df9298ecdd073cdd47a7ddb05aad429125d9e0afa4b84cfc778e1ffe5abc9a48efe3fe0ccc336bcff6ba7d430405eb370dd6b9815aec46fa7f7e63988ddccbe26a7d1e2a22917ae1535e7117e7a917b556a1a3c3)
(br 160
(pk 7 21 0x41e1b5e3d03d6953741b6464aa05b495f78d7eb6e9bf462c787c5c711b7cd1aca3e67bcdd420b9170506d77dab0bedf9daed51ff9cc5f4985c9562837d6893c1c0b8ccf97597c9e3735edd40b9a25391f9880c17c5d02a136a8d8a531b9d)
(pk 9 35 0xfa3b61e7d7c0e3d04d46019be8d93d1aaaff12d1e4f316097f74390be15530165bf5b69dc9f27ede04c4f232dcf615c2efc8f0f6dfda02a5f7b47bba3361a4cdd4f18c762536d55bf646e21d85469e32e3d7fc18f797eacdf8540197dd65d27a4989b8b684815f8ec159a67b68dd2ea4d0ef744647c495468d6467be5c6d81d730c7d10315e0d495f2854a067103bfd46ecdf08bcf31c268d7d681ba1b38a36a34eeff08c83624ddd25dd99f5476dbae6799e157d36a0ebbdfed646ab375ef3716afc03509f9fe6207cae4f6bb1d225f8fcd7a37b4ffa1029b9f798a3b7eb3fe7ca37d4f8a89aa625b5e35563b834104c0af78f4889be9f55bdaff07ff93ba134dabd0f03e2d97c2f999395a17c264792b3bbad3fbf287f393b9d98a3e8c07d7e7d1505d565587f1a153e03ebf23cbe388ab6f0cd75181f6af25f44bf19a082625c6894493bfe96b43e9dcc506534f84a3f4680f465f9f7b0c5df1b2781f0be668355e27a8dbf6bb680adf9d47b3e9bb1c833e4d39a78fcbf559880c71aa6a3888d62cee140d8e2df5191b561ac78f42fff9ff3e25d5409d)))
(br 145
(pk 6 21 0x1b82a4a042aad7a7152bfd46cf498268d625185442bd2b9c59eecfc9faa893022137d7a931f9c557d68235fedc8d9813a32cd)
(br 107
(pk 8 29 0x10203e19ae30e847b1b6699a04cd721034af108f40daaf23192865cc38f2df44abf79c5fe3672346d86ff9f18e266eb657acd044c4ba323f3727c1e9b82c094c9ccb92ba29dc2e05e0735727f05d84aeb73381cd7b94ac913bc0af5ef689c48111d518e793d26688cdb7976c9d7021bae93c374f99286aa8c427bffcb70be11454cd927c152c3f3703e4f29b13a3e551b7f151097ebd5cb5d569440a581b6fd5546717faf442cf7bd4a3f760dc0a35191e839d02efd46dd10aac3bfe5d19d892e2e7b75d9e8f5caa9dfd)
(pk 8 32 0x1b2bb027fa066c77877f52a897f92c1269ad8e3db5582b19d5a36b5a2d84b6c5224b7a5e80d2e371db4b9f50bacaf023ad6e34df9bf2192c41a66fd5bb69f489d9ae6e572fd8526059c3700c430400e07982e9b14b81cd0d94950806dfd2cef2f77e9f1982d1702eb4128b9a95f61e6131375d6ed563fb9826829e14702bd4b2067d1ad125cba6a4f3a4092ee462a639de85c7aa3269db7e7149a7d3b97ed766a845d92536792766a9540baef27a958b7aaa6a670565f054fbb697327598a5cfc1f8beafb7429a65fa4dae76175ca84eb92aadfa777f84b3fceb7fbb417bc7bfa7d3743d02cd019a63aa8526175c8fdaf7a536cb3edc7f8be3394c5551a9e793e918f7e471e60b50bff644fd731dfeba05eb469d98fd5c9cc5c63db15))))))))))
(br 114
(br 174
(br 136
(br 145
(pk 8 23 0x3e4ece8354ab4ddc5fc7f6e693d5463d3a331a826ed16a26518eced52c63b0439a6a856b7c053a0137fe87b1e3bc31daeb7e51e599606d16b5049b669913411081edf8465ab7d86c71d496f5987e00e903df504f937d84ef29acd8e2a2d0a9775c08c769be3fac691268f4ca477948fc3f76d752b0d04523b8b92553a3b43047ee58d8e2a1fae91e7691218ead891754c1b62c479289f3f85a7)
(pk 9 35 0x24ddbed1acb29a0b1cde75666d269a63f1b482aa6d34dea5d1fb49359ac2c3177ec78247b1bdf48677768f9e33e8eb7c09cb0b5da0db98c93e8e5aaa106934c58a9f619d92cb7cb11812712b4a614ea8c7ab336934d31fe88747a9f168537d1ecf57cd36ea2da50e0879822a34977e9c7e095be58f63277dca65c1258263b5a49351e82b0b0dc64496eec5daed3e7a1b4f46755e3383cc3425da141031127fd207a84df51be54329e08df6f77c76c46fcb3a29d8efb5bbd7a8d86a90ee3cf196754cb31ed163f5b829cacf5394cdecbfa3789a4394df72c463780a90d276a4c950e7427dce9dda08d4bb96acadca611a3402ef6fc926703dbf9de11b0fac45a2c23f57f39a499a0944ba22c5b50c49c51f36a95ccef92071d629cd4b3cecce3be337f4b2ac7954fc89cb2e83f325d378ed0fd48e9cc407b9bbec5339d9261e0a778c643288d474c5f6c24b04d3c4f5300fb876faa3cb415993c67a745a59052eb0904b64ff71506f8b52bbe097d7dadcda356fda64b8d84d22a625dd7))
(br 146
(br 170
(pk 6 25 0x5181ded62abfb0fbec12923123ce59538fc96625f49659d6e077319871afdd4db259af8f262cb31e3999e0791c2a77d9e587cdb4780af1af359ef60d7e2bc4e2a30ee7f)
(br 190
(pk 9 30 0x1da4cf2cf069f9555cf54a7a9a8ec294d6a9f6182bc4a2d25e55fd9a0133c8192063d6f089a779516b93cd7fb033b69d4ed26527d236ea24c1b75792bc81876ce57413d1129652368563bdd1a6f0096c3f7781ea553a1b5c524baaab751e9be516d5314ccf9b0222cce4499edd467a6bcc3bec15687e6705ed66811d33f3d4380b20603cf2a33d620fe9dae4f2596fd36c669f87ace698bdbeb1cc4c39af36cc60f3637b93c125496fec3e0b2062c6517b49eb749d2dfd5fe2cc4b46fe813cab91351989175fc8b01299e912afff6cd0fd9cb1e38b7890561c61cc6fa6d90f5f1564dea92419554deba59ab56b9b63ce390e82fb22e7cce166b9560c6729412d378dec451d7038a2a61a2da8d669fd530dcb0227e0d24db21bd799e9c44c1b1c01676ba094ea6acec851817aa4b498a0db2320161b565de40aa94eec01510050c9f9312c0f1a934dea658ed4c3d7793643f817d9e54652870c3a924f134fb5d25f683f659)
(br 90
(pk 8 21 0x6fb7ea30e9ec125491abaa24e218ec637efb925afe1d512ce8b0023ae2a8a8d9f206788e83b3f06b324dc4c92baf27e943a991bf8a287cec29bae2fecf51966a337eed7bd9fc5ab30fc63d234bca2d5c026961c7b279bfa2fecdfdee3a3da0c907eb1a0f4bed047b52694387562f1a8cdfa26bf97b059b634a87ca30b0771905e624ca25a4d59a8cdfa446faa7ce874c828ef17f10e9cfb81df8c08e05a2c5fca6d76ca8ce6b60cbb414a4de6d3e554b1f18e824a5702f15e4c3eafe4383b82a8c97f1fd3ef103b1648c73bb59a67059d8188a48c97f2ed67abfab824aa3ddce66745fd3d)
(pk 9 34 0x1b29252c94027ab796da46adf9a5e5ae1d0793d765af11e4d546cdbb477266fe344d82533d4df544d6682e186aa237eb8f97318d263c9ef18f97be787adfcf9fc3ac4731bf49aeded551245b340ee3d38f33f9a2cd3bf7737ef20eb9b8a1fd87317dc3b066fd8835f20759c08564e9bdf2f69ce04e6cf5ab1415ed4090f9593f27e8c0eb30eb1438f25db065300376a921fe847f0f8cec60691a3112c697f3a963af9efebc33cd30f9d319e2cf1d492913691923c44287ceb2bc9150dabf8756d871287ceb5ec7131f36ea0ee7bdb7e731ccef336babed939a9670ebc4587ccd0ebce24389d4f6dd41dc1d46657cf93e161d5132467af58e458aa39646d87118b0087137b19077674f9d657a0a48d22a362cb250d80af248cd6091f59d5c4bf95d8703bdc4f32ba8ce2010ee932afa846dd5ae3cefcdfa68246790facc6aa51d519c4dee2c8145a89cf34d257e32050e3dede2c548198cdffd3f81fc0a93d60c9edfb3dae1bbc7e04967d54695ed76795c1f14da466b9a604b64b2d9257b61cd7517dc2df))))
(br 116
(pk 8 26 0x107254487f0fe0c08df3d8d4c249e6cfcb2afb905bc3da06c6419c8960f925a6dc7b3f36ab20134d1b4e49e5b6903ef71aacd067cb3439968153b3e81b2521cda4b12e2deac2ac9a6b75ea4b578d5a44b339b41604024f7787e59ab28137c1522ac687f1276d23361278ceb467521f990ef8359235bce724e8b466a359a485588bd8165acd429f47d464b468d61564a290ff02bd059f82b9e67fbb5c81b703e4f531a6ddeecb34968f6699b7029f204dfcc1bc5b3904b46640853f0fe9c3fc21d4f3b30d19073cef5102512e9cdb7a8266f491aabd663a9205a94cfac84a6d984556e61924b8245808287b3263cca77796caaa58a3316a9c9c510c7a57a6b8593dba8ea0a23fcce87af7a139b4c34f33bdbea1c267e3)
(br 171
(br 106
(pk 8 26 0x6d7904706b75394e864d05205d9027f2060aa85d5a793506aef8c8735d07f49e18c19f2a4826d817d4d7b51fdf6a31d5665d5da5263e193903ee6bbdcc4b367cf24e1eebb3de2bb4ce95e21f297baccc40ea330fd37176b27ac81e1ab373af52b17f03603ea1f1b6a8ea523d5f7a4ebd4b9e2acdf7f35f8c61fae376240fd46ea36382df26d8a556b23740f56acb8d46d78ec75ef90604c4d737d027cc18db2baae80afbd0523fb7af147c8d8137cc50636da8fe0a4f7bb8d54e9ba93a441dd8475f4d3292eaba84afb0581e6d8cf820b5533948760c67fb02d0e04aa54ff49e6b067056a7bad48992808e216575a32d548cafae86712772c8e2a3b7cb)
(br 91
(pk 9 36 0x17a2d9395c770631977e916b6078ef7f1f64fae61459b6fb6597609a62d530b549d21a047ac0969022dd7095229cb8cec1f419f2879854c9198ce4eb1a34b56acf1bfc3529da35478eb2cda49d7aa64af6d8c62d831496bb106b7252050cd320eb27a93909569b693f440945d54d4adb11a1f04cbf61b419db0dea676596d8aabd0524da41f1a68ab810a18d160b6e20d6a458e3a82cf053f8b454f54389a6d21c14ec5dbd18c74f9564db3398ebd534e7d29076db8f41466929e34c44e3c97d3decf1fb2f4fe8f8f52cb2cceb7346a9b6ac95d1e5a9d056ffdf0c35afb6393c6f253b4ec14d781369278c665336c8286ac95cce412050e9d443337c4df547912bd2056b06c5968d0576267ae011bb7f67907f6aa05823be3225c72433938e9a64302d052734c769c83719a6bd15dd9064b7e3acb008dc1574fb21cc62da98d782503d4d9676095ba8d06fb53b7f215e0faabcdf94cdc67a9b6c53aa0262e089bea3b29e31d23c2ad79)
(pk 8 35 0x47abc4a946aaa8cf5e36103c1131d7bf56e3cefe2bf7c5202afe719fc6343ca6316fccc41b38dce9f574faf7821524a04ae8f518e9e4bacf938efefc751d05935663751a0855c6cf6fb2cb3416d8ba0ce4ec41165adc790164a371e7be3ca19a65330fd3b37f5c30e3d9be3f9882bec6b5bb2cdb008c7f53cfa8718702936b9db3d963f96f46438dd68764d925d279f23bfa459ac5d811764e3a52372d11f24749a090aa0708f2db21dee45b7d960b4e33de4faecce87bdcd7c26d94dc66ea35849aaab427c7808f2c3822cb0551)))
(br 155
(pk 0 0 0x0)
(br 176
(br 106
(pk 8 25 0xbb487c449fdbe1af1d62474d5d5f66c98d5fc7b3d78c6246f5f38fdc6cc4c5c819c614b7c7b939de1074cfe89395791f9235d1f2611d4c375e7bddb1f3cb49440facc8b20fbacdbe247772c896d98d8c0724e4f6fb8dbb9976332cc587c028fb7751a0ac65dd91fce3f73b20eb9166ca927bec9ac3e449e54151b7758e7cd67af366c61af2cdb339bb9d4057986aa5d6e9dd08a7c302235c9d6608ea986ebca3554fbb31f8d2586d9103094c3ae3f4687ee318d5fd8e5d9392729fb35d6e91a4c3e389377ecdbaaf0dfd7791dbefe9ed6182696fc59deaf631f19a6fa832061af081f20af91639c4db37686c6458d66da1c90337fbe44d75163d231922e55e7135e92352a7d5fddf639b6a1f31bd3e51fcf44389a825a337a1ec9dee3cd9a8c6ecbb7)
(pk 9 33 0x20adcb4afb3272eb5ddf3af59944ef49126154d36bed665ea3fd486f267d26e8cdbbac6923557a499dbfa0bbedf3772c1fa0e96582275e8f59bbe5a371951a4a954927c26babf8c65d4f81f3bd247a92358d96f527f6555e67624f34bb17ba5270ec76f31e091fdbaef9455c5752148d5cba091271f38bde95579ded73cb68dcecfc3fcb490bb3958c0f9452709272e9be4358d7a5134d26bf8f74e3ca4e22e4ec30aadc97043f529f31218a7aa1510fb08cb0db46bcdc795ebb0ff1f1ef1c2bb1c7f2eaccda632730a93b127d22a9279fa458a59c12b763b0d0e53813b257290abe99c9e763c9fc870ff966b06333e92f4ae1374c7bbe51897dbe94f8e77add87c49e24dc9e765ea1c51cb6d9df459b42064f03cecb54aa32bbeb0944a4137287abc9347f6ee18f4654ac26d2197ecb1b327618a86dd2ae1166fa8f64c5ea8267d2791ec7883271badcda779e7e87efaa49eb33b0cd0e513958e0216c2a7e6f82657528c6c201369498947dcd25d3b1fcef5b8f5df2f548daf25121ce56c9dff7e3))
(pk 9 34 0x2d00b5fe86a779f93c7d5a37b7411deb60fea603f096cef60b44ac454934a73bca7dc658dd622b761822013f6943845fb5df61ba710d81f3bd6e6d0440f0ea1c8b0710e02a52971ec9f476755c3f86dd96f94eef8cda07a0a95ae06c1337c028d146ef4bed26538eb5477e21d70ce37a5da6a29d6927a4db63bec9c938a829e2930f5dfb94e0b4381cc30a9dd987af71b5d90e5a51d652703a4d0414e82a6e9769de341038b7dc871faabea4e1d49e4d46b3b707693a0c496f47a878ea0d0a9be075561a36fa35297b828e90f3e45a7da2011abdce28f94e740e15286dc7a6e6cadcc25a5593bee9169ec5b5fcd95d04dd327d77b927b32de4a084fd203876bbd92b5d25f4075659283d042a6ca1cb527a7cbe60abeaf9d87d622857a48cd94393d66c77b887afe3d94dae574949cba5b5eb10fc6afbbf)))))))
(br 210
(br 153
(pk 8 28 0x9f278fc6f4f94cd9669d4b98b5cda334a79a8ce728f18b7dc2a0e9bd2e152d19e362a34a2d71f94e9cbd1d0ed57aa8c8af71f9c566628716ae94e5acd14eb3891d57f36dbf8f6077afe6625d93e799b364fc19cce6a4a40eb5193a66d18c4514d6f3d4fd6b229754e1dd95a1d5398ad65d36eb8a70897ee37809de7302079a6277ade7c7b1f97466e952c4c2a5b199164e0cc9c2a017ad999a5ae79e18ad66b4934836d7ab5de2a51abddb2b33bc8400e7ecf36dee51c534dcd4e5b279760b6453cd87ea546633e6f018032d296ca1f2c3f291d4166993cb4bad92b9bc3aa67bcfb0cbdaa31d74da0e3c148d41349d166995e08f60327ad42a536cb980f868324fae192d2ba3ecd61f1944f77390f42042e2e322a9cbadfbf)
(br 159
(br 164
(pk 7 25 0x66af9a4c865ac5492f73c2ad77aadc7a4b8064d418b6d265ebf746dd90caf50e7319f725c3501bc853ccbdab468ced497190d079aba76ce196aa27bb9cb51e87a033a1b756cf6cc7c31b88b0a8d274e524b667cd)
(br 152
(pk 5 18 0xaef5ae8f90e4f6e884ceefb7ad6c31eb642af739c03)
(br 192
(pk 7 29 0x1b5b3cdaeb594d9a77656a72a5da2572996a9fdc6d3210ce41d4398c3af7af66c9cfdc1cb614d9d5fc9313df3bebb8213b4603c7c0196ae833ceaca25addf18fe92464b48b01ee83df36b8cc898b2d00be8c6c200d74898f87fab66c9c2177dbf96805e73c6a83)
(pk 9 35 0x49c3cd595d3e9a10e10353e648729d4a0c21d90370c33eeaa0de42bb5eeafe6da6cbaabbd0773a459d43ab0b741c89c547cf6cb8a460d1d55d1802c84db45a6ef6d47562a3e9735e7f34037af39c2a5a96a9e5b5b96a0b095d86c2e6d1219b4dddbd4675ea5048feaf63583489337aaa619c986032da92df5d2e5e9b4c2ba6129e66f36c6182037af93874dd5acdb7af5f24b54baadca49fbe44c7c04467cca46d5eafedfd2e61c7518c6b47d56ef974db2d94cb496092295f64b50a80e67dc77d4b9ce6aaa561957652e728253930e57628cbdcddef8f7bb715dce7331a8cefa28b7e8f5498773a1e516efb74878915f0f8c67514a9c7b22fe91439d4b0e97c242295a624572e80ca60121c929e699eeb497fa73527b99174ae2a2973a8e7c18eaf373c7b8ef33be3af522b358add5ae5a64dd5710ff4ddc3269633e40eb595e7ccfa324f6a53e124e75059472ca6cdd227656aafefaa3614e5ba8ea3fa6cb7163539d065167))))
(br 165
(pk 9 34 0x23c0e939df377aa7c86338320eb74bbe56282488886d666d3a530a73f1d7304d66ce3a91bc273625398a98c55cbb27cf0ea4b9a4f9a19e4ee6a76f19ab4dee7062d2ea1e6252b35594c661196cde924562864de4f2d419de1187e8acd316728e58cf77dce4cc4de4f25944ba02379a84d997cac51fcc486cd7a9d379150f272dad51f61b10d8d4dac3478ea2cafb09b48aa518f3c86b73650e09a5c9e67f30cd895c0253b9ad37a0cba2a19dcdbc6e9252d92e8fddf50826c54f836040acfbc8a75b21a049e520fe9c968f77d5f65949cd3cc565a2b0b387eae40b13c8cea25d07a97d103b99259130b2e2eacd26a6c8933e2927e2219e51aa047532dc51f3e498a67ef40600e056669c49b9d380cde3308d24e6bab33c9472c7578a3e8f04c7abdaa7111cd376a06d096692e26396c92996ba8f32e0cc30aa9913e203877207091b3a8f45700dcd2487cf2863ee719f7e2d19c065287e3353945df6741312ba493e1587a9f0775a73c3e8f3c95fc507fc521cc600c7bba94a7519f09bc3c8f2deae62a79e5381c7f59a9403aa55812a8683a61cf82b50cd5299bc01e899f260d21ef4cb61bd60dbf21)
(br 177
(pk 9 35 0x66f2a365817b26f52aa8eabf9b4fa2a3f8ce86b741156f2ae925f19d3c2fefe8796855b7588fd46452dad4ef67439f64ec29f0a35adb1fd1eaa152790e7925c5f28cff65857a5d49cf24e9a50887faa424edaef9469a3bcdc3a87056ccc4d95710e5f67492e99189ae96797d2f5bd06525a37c9c7ea577c5a646f49f3c33598a8624d36cb92e231913764b3cf1897c6f4f2ccde2fbea1f2ccb1d409c5267f989888c5bd6874c60496318fc8110324efe37a1c97325b1887f97b307526aa78c4be1d51cd026936fd4657196793ca2d17d3107181056072d96acc7a8f67a364b7e5721ca2de40ec955bf2f86287a516a35027d713a28acc74ae2f8eaa31ea3dbf9723ddf39a1f0c5ac377d6a8f27b3c87ae9f210872e95c745d629302f11968a8d4a6f17474de50a8d0eb44b2f8b7e9ba6d71618f410c0efc81152df3c929e8f73827a58fcc72c2fada3d4af10bfa2098ea5ba1d0f0bf0216cdd0c09a046ea42f956aecc7a2f6cdc4bddf84f3a1d979f3be17ef73c3712cbef20ee5b7e8d81f735e9894c9c3ea7e8b78e75d16ee6bd55a3da265e104d9e6d4f43cde6999d44ae03)
(br 163
(pk 6 19 0x7c84637d29b1d05adc9e4336be862f25f612d4cf06438745a0f77d86fa4353a4e8ff319f7ede319f32c9adf95cb6a72790d85cea1)
(br 171
(br 158
(pk 7 19 0x1d618594686be235b2c0ea31e367a229059b63d1275b676bd5879efb2c03cf35cdb23dea6d23f5c6d3523c1c0d93746efb2f49569a493c56a04878d29ca4063bf9f5fbd24eb7cd29c7da300d1ad72265d388d5e59f649b6cd32b3d7354b82cb4a6ac9a09974c54a6747de2a357b03bbfbf)
(br 160
(pk 8 23 0x52294d34a95271dcb46c7ca4d393c5f076dd0e4308aa7e8c47ca6efc4d2951bc566fce628da35bff51a49f4fae1089f56afbbe8f417e7659a4bb06ddc06f344de68d906340efa2f90e4c24fae459db9e7d3ead40bd5ae8d8b5df9bbaf4e6b85632ed5bb2702baa552f9e386056056431e14d5ad54f9a23dba15bd5573ce673a777cf269fa61cf2497c2fa1c924933692ee4f6278bbe0755efdc447bf55226b5388a745966fe6d1a295357f149996e5f269bf6253b6cdf80b34dfa1d06294900f625ddf91592a34db4ba94d4ef51d61a3cf95282b81103a4d352b3d4ec2facdd76d01d9e4dd528885df1d471df9e4e712555d24e051a03)
(pk 9 35 0xb5c53b5ba846438fe2518d4e0ee01945ccbb02ab633940af630590de28d90efc5f00de4dd14beb395e579160e18848fe61e48d46163338100c5f6d9562951c19ec833a6fe4e053535607811fca295e2139df40847f71dfa4e437d37e034136c8717de49223555b278c282740347d565ad729974237b5ba5bcf1b5540272a9d9e9380640a6f7c3a6d7d29bda11b75df16ada73be9b6e6938e90e0193dc59b6e493c9686d7911b0913599dfd72819368700ccd93bc49a83408f28d4ab6b1e1ecc893f31565c52c182b817a94fae534d24d028714c892adba1d3c81268a58a9c8a92b4a72aa949f091a33513c4b421a7fa0850eb73edaa4f9e2694adc16f6b3df5e4ba0be55a7e6810096ddf13da640d2a350629626ea43226451d7914c913c2b0a59f3c62a63454a4c1dd5f2ab889b532cb3c6321fe974fa4519b496d1a2fb5c634e4a6625d4da048183c2da30e672ac1b3466c8ce522944ba39fd9241c090633ad3f8c3e05c0e6db9ce4e16f0a4f9e2d4ca35ea517b40ecf4b82bbb40594abef16796d8bc9e2b52265e57ab753429d2fa870bebb88cfa38bd4bba9d481cef96e0f54714d2aa19ceac079392702cf469e4ba03cb)))
(pk 8 27 0x366b751a81c373a0b57cbadd0a6854af6ad6dd1fc5a8a33d2007ba7e08e9d6e793e98ddf1d5ebc8b36d669c8c8054a9262798914d76f59b9e338feefb363e509e8ddbd71003d98f0a73c039f3759a3a8e8f4ba9f47d1f6a2ef319b3e669b448caf1d2e81ea3491a49e47b624899cf788cf3d371c63e8f0cd0eb8531e46eacb5ebce2c2e6679bb74ef8d51e71b5a7d6a4d14e6cb8a52fbf1edab3181)))))))
(br 216
(br 153
(pk 8 30 0x49d3e8d3af3bc9efb1f8d930e4f748d9f3f98b09b2f9cf599da0cc20e6f34d183d39b67c77c2bc36cf98d579df25c6c9fb516b9fb310843d9e78ce8a3b339f8c34e3919f7f0fcc4b4f614a4c0693c116a9e3451947273e8dd929803e9c96011edf6d90af31db39151a21415abbf0649f5c29d2a76f20c2ad733cb0c906ed9ee3379cec747d7441d089ee66b678ea2d858d3e28d77906a7b332f64a72139ce547dba077133d465d59a0cde73c787ecd3b1da9c068d6cb74a6836b93dc667986abba53eb8b322672b746a5a8dcbf12781b1d4e2c713b73e84cda333d960e1d7e799f335ce3075d07e038f05a1db265d557e943da25b268728f6794d66763bd9621922a3d66cf438cd938a69b52bf38c83a36fbd2877e51)
(br 159
(pk 8 27 0x519ce9ce6bbb26ba882ccf8a77e07286dcf533f66484994e9f3954e7b69053482030cefc1fdf2de679cb2bcb70733f364e51aad635a834973d2adf2c324b7ad6cd2ea7c43060390e0e654ab593eec665af50082cf957492e643a9c670c6d6f655a2603a68033501f7e730d2fd1a67eba2bd3e534697fbae22dd41dcda49bbf54756281b33c1dbf2682c6a6f6d722642006ed4436c0feeaabd5bce7466ba49de0ee83068eac55ad42cfcdbd)
(br 171
(br 170
(br 112
(pk 6 16 0x51d5f339bb36914b6119679e00fc5df4792e3ceb94d5584938149c7707a47969492f925ce0596cd3626961b5)
(br 102
(pk 6 16 0x816d518db27990e295dc0349c2a61cbd9b1279b5b14a7203d12336730e31954e242810582527a73e97cd2faa229493eb0e8303e8afb)
(br 72
(pk 8 20 0x78833a4a529fc4b7987b5100c4b8b2ecd755791bd7c15937044f7d9eb263397d24a4092b12a998eecd04dbdd1a6d5ea791aa5c66a517d57440aeee789b622fa9d550524f229e6fb3e51f5629ccea4a6fb3cadc6e928320dd80382037220e31b529bd4ec6a82077e74579d7accf3a436e98301d6a119b6a8db245f1e5443b893a56e514126cdd146f66bd5566371897c01a880eecc3a3ce7df0b)
(br 62
(pk 6 16 0x1f41ee65139c2b6e53c08fb6e6721d4eb43757de4af90e662d62691688e4e2dfe90ca767019f45b6e790587710f54479b8e7afa99263383)
(pk 9 26 0x936759a9fed0653844db6e8660f39ad0a924c8125d22f9463d8be9249db65b62b19bac39c440fdf0b3e76a911ac91a3457924f6711b946d7842c3b75bd8d7a0dbaaaa70394e0336c87222899df1ad151e1614b3b9c0594b15316e790b43c0351001aba8e4f7b47b756e85a5fc77f4092c6cf5f34bd56dcddf007ecf90e4a6a437939f61621d27332f589a527d7127d24f2900ce70d6d76735ccca7262934c9c08fb4e6d21cec326ed740bd23349f702a236c6da8db94e5149baf204813721d6e01c696a715181f414ed3ebb831d80fa929bbe73b34c56e4ed8355b329d025f399a6f4a714a1fd14b9d9a3354451b18a2f94bab44e36e1514a050e7d2f9894f271d8a1fe673a4ef549946cc971e51937348eece0ebe599cd3ca35a332f69c1a976b91b194ed762197c2d4106d193dae76128bea736dce3b0ac075ea8a045a0ac23830a4cb100650f94a8dbb02415992ddb63b62118dee5f740949acc5f1babf9b7df3eca5762f5481b46b5dccca4eb70db26afacc5977ca1f14aed110ab77c4ef82df607c7b5193cdb313757af7b24ecdc7759b)))))
(br 160
(pk 8 29 0x3f9c4631d5220936c88a0c71b76ee45415e1c82c9039b3e40dbbe5d788024d538c73487368a74f7606ccd52269f5dacfd4fadb2040614d11469b6d737240cea481915fba431e38bc79b1c6b0797153949ac1c51165bf0dbae8d94cf946b448af3314d49366eaa46c781c0b3a8519b05b6cd726d3d4e0ed8116707a1f03a34d0fd522e391a52aa0318a4be97c43cf38ea729a0c932716e04b451696d9242c871d80c9329a982bcc2377d2794969d809a4b47f5527a08be92c39a1db5c6f367c9b6a7554903f318757f34c02c23b457ae948fe6101b340e6d915cf3ce646b0fd3c80681418e3ae76438e41d589746a3a6358595524c1d84393e44d557d7957f68efeac4d943e3773619032227bd8d6165a2dd5264dee935bfa3)
(pk 8 29 0x1bab5dd77c89bed86f159a5d2702b59a9534a486a38f4185282bddcf7d5189b0606cfe478f4d5ba99ea76d23cbe47dc436da96b1e1fc3fb6fd8d67de8b742fed56611bc5ba2c8626d532890d8e824d66adc092bc1c77e4efa6db721c355501879fb5394a0cdb2c72515e358a4831acea7f0d42cee924c86744fab649cf7a96b5f038f32bd6e7176297be8facd7681b37b7d887dbba8c2ebc98949f7f4a55bb0ca54e6d92939b63d19fbe10f9d43517d4e3cc3e2073ef443b8f3e5c447afb24e347dfbd768d59ea7664dcfa093530293da887ce56e8795b7c902158a4cd58660d2bc0eb777f7e3ee3d25c44dedae44c5f4981b47c6a8321)))
(pk 9 33 0xa5376f4f9d26d3133c46671ec6a66d7f78a34130e39b461b9e99f2edfa05426e80d6a5083a17500f429f40d992e01afc57b59a06f5749775e188c974a5bf5ad029c81c677a89966812d518cd250f539753ee63210de7d597b1e5982661a5a5cec8734d5fd899c5eb1371fc97cb415b97cb3417db9c9e1de978497521e4c4bf9e65af506c8d9ec2622fe68964ba921d7bcc6fe216fd56372fd7a0fe35b4b62f9de62798167b234e417dbf47a7cebde48dcd3be42c5419cf8724619fa4cf2e6675a25ddb1536497341509b66762a6ce5c31fb34b773b094a0e8ce69c9cecf0ef9ad5d528e717cc90410f1e3db7eab3af0454a629b2fe3bed425fb5d1a4f29192d1099c43e59ce3b83fa3eadcbe76a31ecf25ee6b9bec3767b15ce099eba672af7e974f83f5d3e97c393ea358902871f4bf7a087eb98fcf36f963ca8d7e5b9f47dcb7790e625f6fd3c47a2a90192e0079632a126a2cf2b763a2af59a62d70cc92e9aecf33be4e7b26699c9c0ff2ce25d764b17d1edfd9a8b0599785ccd33ca4ca6672fd4233496bb0d443438868c90679735ab4d08f2d29f3afcf5391f668faed0b2cb15))))
(br 204
(br 153
(pk 9 36 0xe6ed8e6f0d783ab466d749cdf9ab5bbe4480cb3afa9c931d0c9359b4e7291ba543c8734b78763433ae19119120322633e6379076644dafba3524bccfb4f9f2336766ad60183bd18afb3c78ed44f716bb37ae8b24495df314fccfbbec19f7b347a8dba11804e7a4a72080d4a4f9c94d1a22b7927a2689bd1a5362043737cca587c8a3e53ece07731a94167e526e72fb00af479393f3a3b510efecc4d3629ef6531ed740b2a70cc9df70afd71bccf24a6dad469a703e9108cb6821561f18ca63351915f66983bccd03a72280c4df341b7b5cba51358018cf469f763328e3cba825307459d71be35ee6da87c0fdd80d3e83668f653411bed41dd66d74472c4ba927aa864540e14e43a949f300fcca1f05d4b6c7278eaafa3c7ae9539f9158aeca79392741b11d94d551a01e187fae0527e83cb3262d749c6363b0f3466571da880ebb42144af94d1aa1f458c64f736b95dbba4d6afb7bd89e6b1d4f903a3dc43293b5d9a01c7c711c5bf7e0a9c5ce32d066346abe534163beca51edd44ad466296f2895d46aad761a7c7521)
(br 165
(pk 9 38 0x7e19508efd3e59cd66de73b722c6d161962571bd459c765d31dade6098ee1e431abe9934f23b6f0ab0ca737388ce0c1ee9cb46e512921c7433cd2732dbc3f623349cd20c8a512af9809df19c723c3a21cc92e93e58279a075acba796ef8a0d47e3349cd10e64285355c9ad4e53c9b66da700a92bd466975457913598d42321ced272ca2c31d63b7704d1f408ecde7c23d04c94c13a149c742a797aa7d02715b9bea86fbf1da7cdf7a478f90d465b31f42338372ccbef9df4f7d99646eaf9996ba50bc989630a327960d2e8ecf956164f4ab20992eb0cc47566c214cb711040f55cef40bbf01843a9051981465a34e47d7ca13b810060247c7c920d94cdeb5bed6a711e855ce3b0cc1abe33288290e8139da9f20d25f0c61855332e3cb5222c37a4b9d4c53d23eaa3e59a5d8e4543cb4ce8d81cdab555619d94c1a899f2cd4e77e495c7bbf21)
(br 171
(br 170
(pk 8 32 0x5bad291ecd3236cced0f278be2d1957f222dd71116a1cd8d6458d92e5b27064ec034578d7ba98cdd0ee087d1edd5a9c4e503e6c0fd7c295bc2a7004be21fa0aa34ccdd51157f5b6296246c5ba7a0948756a8d4e46c8f30486b4534c3cb75129f089eb749db636d896f15e7d212dccef4524db44ce153b295aa727c484f292225b199155fc02dd457cd99cec1dc67a744f7cfa2fae8675b021ecda371fddf2690cc4eca59b2401bebc9cc9e2d011b9a54e5aec8f2f9769084f9bcd3eb11df93b38b5cda46d791e58bbe5d3304abd1760467875cc20de8cb42a9398cd8c53463022911abd8847f1af7977c4f49db64e4a734a35d533e8696dad1ac42676193369cd4924f6693312589682b8103e4bd992734c5bf574315b9a369d83)
(pk 9 30 0xa6fb6e8ea41bb36c1a5599c0aec352fc788f776e5baacf447bba3207d481478d65d542fb44e98f273eefc0a47c18d6c733913457a3ef5059df89edb46d55460e46a3c6a3def7e35a3eab7111b83559906445fe4f566d957ba815b93f5c8d2eddff7ce68f8f4c4dd6be457c79dfddc46d8ca6d131ab0c3f5fb7fb02b6cdc35408be791d4246ddd9191f6efb10faa8c81b0395c7f41b4546dd7c849cb91e5f1eda24bbf3ee976bb539060d903eadf856b8037c814d63cd50390834bbfbd9d237339c7a7cb1f687d7a6848dbba5dea35b4555ae4788c5d4449eaf81b6ebec4295e7c81ed429c436a925d61291d40a222f9bbd7f15f21e6710396a6b136e20d91e03638592045d3134f5cec3b2f8465aeba1e53adfa6bc124e8134c8a5b3b2d4da9d1b5529805f683c221a9d3c7649c1a92050e2180eac6bc98d67cd18efa220acbaf56b8be7601a2d15ec9285951efc29d591f1ac255eb875e655ef29f21a836dd55f6fc0ea337bd))
(pk 8 38 0x5586fb28f01b753e87b5cb54e4159a8d2fccd741538feaadd5be686f4a5582c09436a150cefc665b9d36a949ac359857d419482639dd924be7957f457b1c6b3383581ab1131b9ea4c49dbeb91b4239ed42fd18e700c7a3599d8e06cdaa359ad5432e29ec9423bcc4797c0da8d56e247c9c071e91e6e52938765ce201a7df21f342640a711befc05814f9456ab329908cda11ef6648719b278d25e5d44388d24c2ba7d359449399864be25f990ef24ba8c877633a7c43db9e482863f1de9f768d13d485f811daea4e03cb30bec4bfae621f0dae82a51d27b1ca42197d6ecb2cdda043b8a8d6fc066fc072fbc8030efd3221c7568039385f53bd0d))))
(br 163
(pk 0 0 0x0)
(br 192
(br 190
(pk 7 36 0x5615a4ebe6d52e7ee8ea53be5ea352263747d548730a9cf2534d9de5f5ac790199ece2af7ce8159ef5b33bf86cd518de6433061920ddb5eada266aac66db858133dae7e077e94f3d06c31947da206bb556b99c84cf17c43b23b0d64c0365fdbb8eaf546d5f03abf99dae93b44e7638cb8b141d4c9b203a133d4a351d3b2080cde53d5317d4c58114c84e7f7)
(br 220
(pk 9 34 0x669cfc7ae5a9ca11a946525551a12e4f5cbf3af288f69f5ac87109cb875dea444b6cdb5a240266c9c234bb45ba00393eec98dd68c9be9e6be219b5d79bc79a324eba51e3cf27cd50639b788605661d004b73e99d0856ad1934966804e7c63e984ed621df22d49ae8ef51224e615e67cda4fa4cb54f3c6a29c0b1506aa6ff727c0362b75020d99e7199d1b418067cdaa303625eeb0d8aaad71d50235761ccc9f3ee3ad28d4d87f9a24f9e439e56b234e99e03692d735bab337bb18668c29f8f3ccf2e2d78cd4cf011d9e37d46945eacd16ed566c8c6abf418c4f793c09a2408feb68309383b1b8dd8caab7864e7b283409454e3a3fd7ab17c37f366adcb19939caf40a347d6f01a8d9e67bdf645f3709eafbb1ba04d782340a48dce9f6386fee675188556938381bbadc0b4506faaa728d55fb1a8c0e2177d6e2d9a64b454e525a01be95c0eef885e5bdee95fbf)
(br 230
(pk 9 33 0xa4e3aa30ee1bd7934e307cf49a0c6a1d398686a9390e018660d265f944e3ba1dc30cc7cb7cda126dceacb781035c7ae40a4cdc07739020197c81679cee662ef874cdc3740838c87f831d47dbc0eddc7529e7aa8d5a29337b7ca44d5f00b340d9c4cf92df9454e6f409756b388c7c6fab39c6fee0abcda5f2ece7a34033cb2339e896c93eea4c6a7bc09270d006e2cd0edb8f3bf24f424fb9ccf2f82fad9bf81731d67b5d6ede71b7fdf1c556efb45eecf6c86a5f334c9bd8c0eabdad4e5be91906abe44ca2a303a482b1b4028d51b149ac303a2de4de06dbad7499ae4393555863f7aa7d6b8118c7c6a832d65f6690893adc88aacf26e43aa81c0363b34ab5bc0b753ed9034312bee8c8d5df6f7b8fd46a7df82c6f2df02d92135f8d063a1638e7d4ef7288b756df8d526498eb7a0d022486d09ce07b5)
(pk 8 30 0xbe371924fb237ee9ce84dd4d937388beb539e3606dac77c9346dbd6b93acc64ebc5fcf029bf771f5ce4e83052bb7e51e333cae3a90eaa0197e8138ad6b37ab640edfa849e762fe1b1bc0194527193795ce751a5d261ad1555ab77389a94614625add42a793939d78fca39e49c34ec5f40b146a83dd38d132af7e66b89fcab3d7b75cf1a9d2dd2e03e7806cd1aac65aeace76efee0de2fb45678bf9c5baaa3201b4ad437c0bdc2943c6053a570368d5feddbf1cdbeac5bd09bce2aa3ab56fd630555a86dbb86fdd738363dc158a8311b675bf1bea3452bbdbea34f672af05cf57d8a3540dda7bd7f71119d14bb75c89a8ed6ddce2dfa4c5f37b748419939be3e9f))))
(br 160
(br 72
(pk 8 34 0x425594b080d548342b51b801d5678696b1a5391a039b187dc42a72ea4b9e18757af2f94e0fe9cc8bfbf175bf013dd4c2106c1b4987ce621e675869287aad381ec500bd45da1006966d825364533fecb65a0b41468436e108048a6d9ef6c70b2a14da0ec9cda443165396ab52403794189ae7df28b7fc61ac01d0803d965a6d1a83556feb227bbecb3af59a4ca25d5587921dee1cdaaad665d77d864dcf468593117c4317e6c4398c095649e5c19368f370b381c729fbfbf6f)
(pk 9 32 0x2590661ae66b2223abd5bbfaf565c6f70476a6ea596f2e82ccb6d9bfc70eacb2e8be641996584bb1e164f5e2918c4bfce84e336ead3e3092cb11bacdeaf7e229f1d527565c613ca47553f113ecf9e5df3ea89593f222036192cc790261059456e436a0be965b6c3ebc35c8198eba3881a7146ab2c371859029f19b52d27adc637af481b1f9817c2cd64325bdc9e376e8c63ab2c1bc45540f8c6c2e36fca22f9e5f522dfc9e037af0db976a48b0e964423f5bbdec49856711aa4e4d5ad66c34fb8def5665968d655b6ebf985c445fa1aea1ba4090efa01d9dda515231917d3e7ab8809592056a5db96715597ee322e845f5234f887489a36d5d487c1dcef6c2c691987c7236d0d5f1b612557f458395d28445d3b64866b1d32bf98d6ac3eb70494a463ab755720630fde28128b296ebecdb17d4d3f9e33e4e00ccfd267a91b95fdbb96c52595684508dfd70cc393fd058a5a663b3e48bb5913fecd3b259a9c872f8ab018688737a4ee32690f01a9d06d96d8ace7bea0d369f558c8dd965f90cf2438d5bf069b2027e069be041fe39bf67a9f70b5815500c53f4fa8730f1d7ce30b3be0b9f3777e420df3c6f4d7aabfad55502dfa7c423f14d65420d1b7ee43ad45))
(br 170
(pk 9 24 0x5badb0b9974745b3b503028dd84038113e034d6c9032400e8c859e1140692a4018179a8d9e76f239b9cc47e5230fc859e327af01a95f4a50e2d5aa1dce45628cb082c6b6c8e7a1412d8965f39bc93ec5018ef3c0a061253a93cd487486245aa4f324d1c9c613308514a46e22e7966ec3a0316f42a32f9274d670ee360ee7d08d4c66828d17c4d0854de415fcf45781b3ef6a4a8db6d3da8cf2eaa733390ced365b550567d551ec66534d9d83e22d18c6fb36d3cbb512913b47abeef9dfcf6edb96a7626ad8306f74c239388393812768465a2f82b269ba031b906ed5f408b25a9ba159d83b9ca1649a32abeade7327a9e25560190e93954cadc0277269f3af59853ccc47e7939ddfcf0039f2e8533ce75323621d036a423bc7e372ea04f2760a0d5bb3f147396b3ca700cb52cf2732121a8902cf3320648ce795541806dfee12be9db252330ecf93f4875692bed45a9b59a947617516c6c675b16cd401a7d6a29325b268ef3f438c577dcccf8db398b5f19cf65d28bb234f5b56f348cbdcda119352e6f52acdea281d3a7e0c3aa629c074359)
(br 90
(pk 8 31 0x77c6e22dce8f1b944f7b890591e634d9bd8590b661fe75d4e7e706371cf3e43ebb51e6f653628c8bf121cf87f0c65fe2576a918def7714f3c1113a1a8171754786776b4b6c8316439dd96d049ed9025111ceebcdecdfdb291834b9478ce3011be4e33d1137b0b3ee40b3da4fbe62fb17f05bdec284973c48052267a228b036dd53e9bafe2042acd8e2fefc49d1e889ce165bf6733e8c248ec081e520128acda5f403564dee771225ee2fbd7b14a23a0eea300af4f85905a6dbf77d14977b914d37ca0eb9d6934b621cbefa00d068f2d00bc8f273a89cdef2468fba4e7b48ebdf5ccb59e97269478c920d00d9f6618da4b537272cd2728d6445b9c035dad959a4edd47927ac8becfa3a1)
(pk 8 24 0xb62dab2fdec79c376007c683d92fd6681284d5f6b52ebd7b9c03552983bfb91331cced2dd1778f7e40cf87634acd18dc14dceefb656add2ea35a547424086867f7449cf9e364f793d0a6d07598f087dbb82b795bac5fc89a3546aca7c6fc44457f1ad54add2269f51acd590dc8746bea4b4aaa8d6a93c799108873c97c0a05becba5db9ea3338de3dc68355225df6e9e547bf0d6adc44e2de1df21ff76eedd17c6e1d0a79feedd5a9bade7b992d5ce33dbcbe509873dc46f2864f5910c792fc45c6dfa7df23ebd7a8c6a16464763c422f8dd027d39c34cfb50592e8dfdc2fd5418ef8c898633d83ba7dbf45))))))))))
(br 174
(br 102
(br 119
(br 146
(pk 8 27 0x43aab49bfd5056a49be85d486f0bfae39fe9e628528d8aec3c42fdb519af18c11e61379c16294f2c0a5ab7b2d5bf162959653fa8d04c235ca72c505728e6643e5b5ebd6a68e5bfc6bf753a0a4d02877d59ee50df65b1ce8293586515ccb2118ce3aef7719c6d3a09719bdabd9ca0a11afc32df807f328b7b3c33b7da8bb3d0f6066d3956651268f5e24b21c7ecb49ddce6aaec95e6fd4b3d8f72290b9ca5fb178ca7ee15476bdbeeb325aed619d82be9c581a35bf64ae349ab1166feb9171eefd8e48d589646a8bc47e3d6757d2c90566b51ea8c17f69050458e53cc1725927661ca25a6a8dedbbb7cab961fa9c083dd51d31e05963303caeac765a0af7fa2643d76a91135b31eac0a3d7673d2693f0a5d872ab29811bb172456fd83)
(br 121
(pk 8 22 0x20bb68d199bd8eab171b9966f52499deb91fdfb0c82378138e671732da65ad26907c6e37a92734702557b89641f1d7095bfbd0ec52de3fbd598298fa4b54aaa9c99c2bf4aac37b8174617b6f2b8f56a8de3449afbd469bdbf8cd9e33a445cb476c36398f9e251a6fa17f24f7e3e4a43f678104a523328196b151a816fc225e9b82a94c71b94b231fbea1e092d9c8cfee43cb5578e4c4b1c2e35b8dd854250b27684897db4582a6636e06a522621e20754128ce04aa0f2ac13498ccf65a0b5d4a32766e19912a3207251d996781ef56724038957a8d64bf4890c6ec31c085445d645c16b458ddb761517b03cbb3983)
(br 116
(pk 8 23 0xab7ad5957023a4e5be19c7a85fe286af1317246591d9edabbd245f2a323ca6a319cb0df676b94dc6aea8963a4e3d97acb49ca7ba65aee78ab1ec5daf126460af76c76c565af2231e91725a8c3dcb21fc932da633e38cb676b9af5ea4f9e37c7269e329caf1b87ecb52639ac0b1d9d20969d9bc8709433c60ed49f4de8de9398c318cfd717491bc68960aaac150f6c823b3d9f88d821b8dfebaf0243c93d569520592cc8948d79671fbf3)
(br 171
(pk 8 27 0x91025db2725bcb078eab32247fbb3abd8bd825c74ed31ef4c70b1732e5931c1b2468d272fc33c946b8d54926663fd7111ecb60e42f75d487bd20549be3af73db27518172ca26ac6f8d7e59ac37ed7291b253b175a82289096ac3a5ee2c1765af5592981f05f8d5f551d7b8d68b5112cc9fc97a9340a34743d8587b9382ed3899c78e045f90519b8c0f924903d06bd97b5907b63b8d27ddcf0c6bf35cdc4131a78d27b41522901cc863bd5281f690a82a37e959f7046d7aa7f9479ed735c6f2740bdcfb9603c2a4f52a459d592d2b2f1094bde37d0a828ea0467f7835d798cf22e73f47502f7571577a58e4e3a48c091eae5f82596375d)
(pk 9 26 0x1dbcb0ba0d123dabd8468b7b997222d3ee90edc188ddb1361854743b262bf26f72d0aa08a6ae58dbafcc2ce0c5c0e536917b488d60b44b7ed761d59f4f919ce854dccb73209d0a8dce7f4d34f00fa15da48bb6ece251ff823073fcef2cc3559bde8ddf9a0dc6abccb669943ed24f17b2f70348bb2aee9c6871ad8615234e8df1c1765b4a4d042a44d863a8b41997ba6fc78a516aeadd7a81f03c7ec7938eca5835d3497bba3699c2afafca4f96f745833c6835a8f49ab352a34ce44a0f48df21c7e82675a8f5464d6e9c6a9072c5d3ec5bb20d597d5751510e7615f71bedd25a2e4fcc111bb45f9ebdbcca4696516197b7dd12e226eef96ea674894975478e1ba07c3eb1bf2896ef22496f97527639af57b17b45c7e786d49cbfcf1752759a95866d0505fc165aed9dc1945ee3aae81)))))
(br 113
(pk 8 30 0xfa0cb34b7fc7aab5a88721e3638e3fabd6f6fca6d735f2cb6190ef337b1c424b7daa3bfdc3a1de37661b2901478b487738b7662a8cb778dc667edb9c62066996f0457552879de82d79bb13cc151e087e3b7171f4e908876738d7a8f44a1e82fc948ece5f60cf55c621175b33df7148fdf9bae724410db83cd78cf0f30ed5e7673822b43a69c9ce8f3eeaeb9c697243a37e5af49652d105c26f73b009de66f1a8821438420f34cef1bb7421fa6ef6cb6359271c6f8f39b75ce017e49716490e8b76fe2ee37fb790ea35a77a725bfe58e1d738754473f6cfca5804cc765ac439b7deae866dd7d15)
(br 155
(pk 9 32 0x3bc84ceb7cd7a8d608b7e5aa40f37b7f50b1df914caa4269a4a36d76398e0f842b46edf925bf48f503fa4ef16fa41e67038d6218d45926ae83199a4671bb7e017e416698fd2466682533685d261be6b1376c49619dc1a726f5a8bf06a09d8b5bf7e53084fcab9a670ba9348a60c66dfcce838f72296947b1c1ab3493385372de8d34e4a293f3bfec29c941ec8407948846b5cbdc164805bfa8489599ae69a7f22dc3e296f124a7344a0d1f992129999f98ce0ff4a9a36823763becae5a6f17b6fc66837e516b61cca4df9a7b335ce09cf5df6735aa145b7e5793972c36fc7b63a4cb64e64eb1bb6173f32566e6216220887494cd2ce0bb7955451666ad2b8cdf662833a6fcd763bdc668249eac95c97306695724ea6ba338c4bd7db40dbfa95877255a2dcdf63f4690c94e407e4a47a92f56b34cd175ba1c2096e7bd77be686eb482370d7ae66e396a2c0f1a0f7558ef7009740e77a2c726967026a4ae337db7e83314b)
(br 117
(pk 6 20 0x35d9b6eabbd19b6e75062f74b5f2524d6d66678252460110a0ab9262af71ab10495c16fb5b81f2dacc759281e8306a08fe4e5d76cef)
(br 112
(pk 6 26 0x73bd0ba4d867cb8d96a183f52776d8aacbecfca59890666cd39d723fd7107aefaae49fd4ab5b1d)
(br 103
(pk 7 29 0x7601e3b55ed66d106993af39c15c69163b48492151a72abf58f6af1fb0cf5bd0699d0402a5a2e3b93d5de71c1b0f95c2e58c8741a3c43a0dbc147b1bad1bf5cd2831500954fa8b6dc96ed9de3d345aaf339bb62b7f46b132ee74cb5120d8a4e5b)
(br 109
(pk 4 10 0x2e506b37b9deeda48f63a5b3b)
(br 104
(pk 5 17 0x77065764a3db5c438a9445b7a83b73e56a7399dea2155f18fcb64b1d49cef)
(br 121
(pk 7 20 0x248c3993c607bf28d6fe3bdfb252ba0c661509266f7e32937417fecb344727f8a997a492cee3aa76f692d2559009c4acb7835ee371ac1883b756476dec369573dd046f92bdf523545681c5ff076e6f03ced59619077a4ede32b94569b5dbd710e8376d66fc92c57458a9b457f719dae3f6925bf325bf8f)
(pk 9 34 0x71f30b9d65ad4e4e51ab7efc92d66c74799c17ffe1d0ef3934af3b108aaff93d702e660b8e9ef2cb71da32b26f510059c34c9c5d5eccea338dffcf3c939b87596964020b449caa38f0a22ee3f75a0cd68dd9ec7491b74b6e7cd0877fad71b4c2aca2fca84ec8771a5912f9817d21135dc6f721c1f9a39c9cd3c6760103ffa8c17193a4137448737fe97b542438dd96091d20a8abae6926e6cf71dba8d12660bc5ad6fd8f7a11aab508220962b5c16dfc87258d7f19c6ec5cdac759a241e2e7b35e964c3ae982ed3044965fa24120b63b1303e5b1bb2e4f9adf8d66bfe421d1ec31d63b79da597e4dab344b388f6b8bb9d27658d45d568f491a57b7f4499c96e36060b6267643b1c6e6b8f54493fe4423a73b7fa45a8f8b9273ed8873f419de1c67b8badc96728d5db2c129ef9a7207839330dfc6f765893cdef546bea8f1562e1ec67bd79b4df7a92a35581b44bc47a215a9df1acc4390f76327c8dcef339add1e92339c2271814cd929874e411478e48276728d4e77b5f900bdd668f6eb2c42ef0eb1ddb67cd071c9f52585df964a0a37e608accef2d8ce4e6590f8a669dbf20139c74427e67a8b7e835257))))))))))
(br 78
(br 146
(br 70
(pk 9 23 0xd9c57b972df075c53b237768f4bf790f4dfa3135c47614f54f98bfbb3a7bbedc63ade7bb654c059456805f6ce3c9ced20ab9439ea1719e9c151676d7cd0f2f77c9b59a533382e1a33a1dae1ecf8dbdb598cedf3b8120440c9b685a87f50770f62cf5408cfb82ef5f3e1f275c6e22dd4a54efdef3457ed927ae07776ff1af8af6bf7b3e6ed388bdb961e82bc0be42dbab2d3effa386222d38fd7bdbf6f17671eba7c793d87ba7004ea7fc59e289f707552ae0eb87caf029646d1b4ae534e0b71efccd3c9f2144fbb1e7df64812cde54c05176fcaeff67a48d16de2d3ec2d0e4921ca728bc5695df65339d9dbd89f0a0bff8ef74e6f1d76d166f8ef7c63c7fd96812263d9c7354629f69fece7fa48f7502a1c1ae40c1473e683da3a7ebe40ce71dfb6eacdb75647b02ef243bdc76c6670b02f64b908dcf8b9bd6adf7e1ca15ee6d05948dc6acb5db24b21a8da54ecd533365921f)
(pk 9 29 0x2d37b8c0f1d6398ef2762bb136d0c44e741b6416c66ee48be50c4457bb47b4f8ae791fe1fed92487d1676d9ca1b1b2ce3f39dc6b925b49e6578b5964db19f372c2d6fd11111f6ac6f133a40c43e1bdaf0c60af2aeacd33f6c4478c38eeeff2bb0fc7cdfb498b9c5c14f6de4152bc43ea76696a98b53e3a82e337b4af61f0529fd81fb7b3bcd7b25af69234fb8d6351aab1da572797da1c2d2955395b2df9074e3a26a311498ef19cec3e2e0bbb72bc53ad296c9dabffb843eed9e512b353b1d0c4587d47028218d13965321cbd9020b1ed04dee3556fded38ad58bfa8cb95da8320de5b20ff1717f23e1641d75388cf82fed5197b448a46a32d5728d4c8705f347a0bd9ed17b1d51b02f71d4fab22e3d41668f2a61dfb05dbd4e43b8d1231eee17b05eed7b59a31bfd123d51c58afa7ce22eedbda3d66caf0a7ac9b45c14de3182cff00a9ca293793b7024382ec4a68957f518e90f99cdfc9281730fa25e4875182f24a50f8f5dbb7))
(br 136
(pk 7 33 0x2eed846c3ec4d260a4302e48dd9253bcdec3fef8f6dd4afa76963a2d9ab734dbf3678c77e48f6d953a0d246431fb7ea40b5c9da24ef4190c6ac31d412924fbee36945b39256e43b497b2985372ef977ec0b62539752215359ba5d03d861566a2c0253317d8d56e6fd7)
(br 121
(br 170
(pk 7 22 0x4b21d9f8db9a0ab3b768c377ab3dfe0d598d6345bf603607253341e669748367aa3bf720588ce92a725adcc5fe3f52088d3e7b345c8167f7c05a0c2b4e6af5a5d415b98beca635321af670a8cb48fcc42e9ca346707b2505f7f25a1d59295a510df5cb6c8d6a2f68d36b250b8ce66aa3b7977c2a339df92177f8c6825da702ddf6efd86603e4bed0e69536f)
(pk 9 29 0x19ab72059d8e3718ecf668b95995e82bccdaf6825ba9a8d5f6fcc45bbb70252ce28d6b6d2cee8967745316ff0b16a2c2ff637c936e4b1df1f7c66de82fbf6bc3bb7f73becf5d37ed73585d3745d9a6eb3c89af3e576d387de1a3eaa3d812daf5c61701f7677b7e496ef829c0dbe6817b7439ba7c9136fd1f6266a1bfb867dd1fa25bf3bd85d4a9cba95e7f0f20517b77fa3ea31ad4e62f72e97b05d86e33b41abf8ed7546ff0b68d04c337050d78c815233bbb71de7acccf3e503ee3585d3121f0b8ef8c8733bdfb640813c34246628971122fe6f675e512d7bacc871746b44bb0bde1f0bdd18c7341795e1bdb8f2bb03cd31f94ddf6398b34da5b4168bd4a252d7598baf2a3cf7fde8a3226b4a566ff28e0d4ac37aa4cc8176d33edc81438dddf669899c2f7db3b7ee35acc5421d9ae367c97f9e42a678b902153c85ddfaf6833255d316f87b8b9743f7ba8dfe392f60e5dab20705598dd9a6737e9e7c6bdbf8ed681e4b53a347f4129879c31fcdea51d9ebdbd699f4e3b1181f063b151e717f4f9badfbfd9edf0df025a08f77679ca9100a0b5c2aa77c99eb3557199f6a41bb058f99f191bf7fee36d1f4f9db7e358557))
(br 116
(pk 8 30 0x3349c16e344ebbb66905ad458720bb38e81781718de490f5246b1a7ab782ed336d16f2512ee0781f408ca8f5cce0f61ff5d6a3a811b82c683d177be78922eff19af61fdb66fe1ca7c7589a88162c1767b387a3215a31ec5d167cab2078723a3f9d7a25c60b0a8c828f5bc50eba053e0f7fd135ec17775b6e25b7f3c8224af079bb1677b4a050e339ba2f4e3fc0b8d2767bdc75bbaf4df6ba95db190454e6769639a661d160cf5d4ed29fefc12f54cefa9c16ba77ccec444c17c3ed79a5165333bbea4c70594c92ce37d758bfaed358db4499fdf339db172d65905c2c088662ea22babcd182ed749cc83a6d6719ddb11699d4c826f1bda6321549d4ed267f7cc95ae2e03cd649d88d3535dcb)
(pk 9 34 0x1594919e914d36a482ac637311a8ee940af41e73f0d9b52703abfbda21f0bb7f5ebf3b2357889a7cf5987eda3529408eb3e58ce6b244cf5659fbe05ec78e1ffb624433bacf162f775965ec5acb311addb63a0516020efbb6b99f3c7993a1e44a9458df4b7e318294475036e196b505db49a75b9a7beafefc82f8e0a6d8d631d9e3f9db5de522677ba4b7eae6fccf166bbbe5fb7e8962371c7a526ff28a0b7e3595d8e023398c496787b78cb17408feb364a3371bb69f3bd16b76fca43b4888dd3e8b5a2dcf7b51f415e6bcc486edb7e812919b2592afe65fe46f0136c638e2f63592c4b7943829f1dffba2e2dd69bd9c5ec6b2b859b2296749dc62bc0b25598e9de2ba88ce02af60b17b77c3f32318b53a99db0927e53cb1aca5025719ec7645a7f3bd9ccf1ebc85acf6e5bc58ce92a2c717ba31badb8fe698fd3e4b19296c9694d9643fd817196020bc88d6efbd78f73c9390d9ec4cb3f6395c3df6c3173cbd9ba2c67c8a7dbe0ba55ec7f5d)))))
(br 96
(br 155
(br 146
(pk 7 28 0x17ccfc8ed18c7f6fe498d629cd6a3c02874196ce7a5861ff34b3171682dbc3da887f89017cd3fa45487cc492ceddb38bc4deaf60928fd3955b151ef7668ee48336f1721e9c8311f16d9058056225fb1c710e6b05ca4a21bc22d324cd9c9f9d936d076e6900adc665aae17ec54c4396fccaed251fb)
(pk 9 31 0xb5ba4b20f8d058b745f94e7340b8f9af5676358cdcc529b82f9a1edd9a692ef9de3f02f9b974e0e71c0228fb831f3219de017e4db39ad0569dbf4e50e4939ad008ebd0ea536c2a834e68c6385f35394af1ac66efa8d6c69ab8630bb4b5cb4d39ac72bb118867cd8a5144aaa9d4a7ce60144aac86836b95cb6510cd4fdb6437c5977412d03e088c6834fb2d1f6ca9d1a379fd6e7df7cb6778fd4c922d5ba0cd783cb71727d5c93f6c4c5be1a3e8d06b51f6fc6b18d8e8900bdcecda62b19a6edbbecd0bce48653257a451a35beca39cb34635ba1edf8fddf2986e3b3f8228b3118d96b42fa47dad257e69a4dd444b2c5228b73348c0dbe533b6ea8ddb570e522db57528b358e37e49131ecb34859136e6ffbe51fd85c62175bb99e8ded1e47d185ca2ef63f8666f43a920ddf30d6bb62d7676d06efc10a91f3f0de722d573bed30ffa40b37a916e68de37b35b45e9ee4b73745d8e9cbdc6b4b))
(br 119
(br 145
(pk 8 24 0x1dbbfdf3c54133b488960f3136d0ef76a43bddc92bf9f26fcc3b2cc579b1ca6e5048b3b77cef5b35dee3733ce776861deece3151da1b9d9be15658ca918eca477967cd64224559eaac4f98eeb28d04c7716c72d9f9120756d6fbdcec4b7bddad9e65b570c71cb3d4aedbf291ae40f6263b5b219482af71a37e9ed22ed43b4ae3aaad460ed321e51557f6796aed04071e9b976d986e7e8f43d73a426854eeb2c4c39496fd8e48c3cf73b1dafa2e245d82ee968b2dbea4bb37d1aa51da6b5dfeab9e31912ae557c9549b898e9fe3fb2d24acfba1eab4785dae1da3f5c8e9989a07375a5250a8263f08d55ee4d53)
(br 125
(pk 8 25 0xe5db07e6358b7bf8daef3984c1033f9f62dbf0e60e5b739987e01e877d413bd16e70726f1a31cfc7fcf1cc73df21816efe90cbe63b568ee440f368cd1a48a1c1ce7839269a8277948438e3fbbefa2e1f817216fce7508dcd7838fecf7fb2ddf5232b92c0856373c59af659de358698b1fc74d389b7cba6d5e5dd4874dd96f721843ebb5df322cefe3399df7cd2efabc48a1e616b43ccaf86c54170abb647b3f4b1cb63e74118c960bac8edb9c647b268dd166f9de3f4b2c74faac96571fe8c55fd36b3c96a571aa884ae09bdc7e4d53)
(br 165
(pk 8 23 0xd5e7eed4a5c996e78938fbe1fe0671a69ea872ccce492c3d52327c77c6ef8e710d51b4ab266439c72fca1f9865f910e7eaab91b41e825b1da67a3c66b239bb23687258678d56aa749f37d962a39c8d96e248d8585c3331945bc7e79854cb32ddb9d54a21737a793e3b7ab8c855924b7efc0b2eeac945390a9b65b3bd16523b4b570659e76b1b2c97223a3fbf2f9486152ad5464ec21df8551ecb1b945bcae0b15e2568ef53)
(pk 9 25 0x5510e7a0df99d493feab2b8c6fa4f9b5a243ab28207557aaacaeb50b2268492ec6af5207886c2aa137cfba51a6f1ce8777d04a3db21e96629f86734b41bdb4b5ebdbb8c981c8bbee6438436a1c9d41dc7a2d3352dda845c1bb9f223a747f7aa08e711b3cb42ea537909bf4d50b5e48659e9f57c7f0ed9b7416b90fe243ae72918b5bc96ec3d10913220b35ed2964a39a3798cfa52ae1511325bf28a7ab2efc786e4f530ec65e2dd9f46ca3aa0cb4a8dd8e884669e73910b82eff3f398a817775914dca3473524d6f0fbd9de076eadd78b68a4f9c2e8d57d9e9c88587c157fd1defaa63b25ad0e7e632fa3f0b948d9eac968b5bd0e3bc74def6a7d46cf3e46e525305a246b48e68ef999f29f9f29b7354a3a396246fb1111ae5588a68de6e0ddbf5c124afca8db416dfcedeaf21ca5b93785dd912ef8dd0cff05ae56c9cb))))
(br 123
(br 125
(pk 8 32 0x32ddb1f97e9162b72b2fcb3c889b4922d3ac41cfb49217f2d6dc33a33fc5403cc8b9caac0596f32d9de91008b62cc8669663c3d99b3d96445ed293100a4798d68fa354692df8630b291aac3f329651e4b0ed65f748cfb747fd8013210dad7b9111ad16aca3d39237a45b4663fdabd92cfe0078cda3e7557a3cb6d29c989c919296fc969e16c96919b5e2de45ebd160b726dc756874c65277b49a40496dfab22e2dd630e5db1ac7ce21b4b2ffe68f249fc0731925b53907f079d8c64376dfe7e91638b7ecb60e998fced89fe5a9dac8c5de0ebfd687fe62e1499988083b559006c69c8d6b70e98c07350efd96f1b1bf16739651edf85d2431a727fa41fd4666d29631fa36b49bfaabccc33fcb7e9ee7)
(pk 8 32 0xcd9ea316e0f33f56af1a840cfbd26d86f3a130e90867622324b5201e67db4c00568c9ffe9fe33afe1cfeb243af765b463d9a24e59fe3d54c9b7459b62de632eafd8a7dc8daad98b7eabfb4b8c2ac3b91965a0d4592d8eb766bdd4b0f80bb792afe49df87f31bb32c73ff5ab36947fe40b03f85a721ca925faabfa3d87c0f8c687b35bfed877cdde622a8fe963acd378c98a236ef4b4faa9bc7ae72bda92d3df8c5b999cc7325bf4f067729105a5918d8eedb8c964f36cef7dad819079b676432dceab29332dce08ad317dbe804dab325b49de7e4892c7e6faac5a7afff36cecd300e1f16ee849ff81c9e77b00b9a455fd6e584f3f98c3fcf1cc6e95fe4e1fb7459223aef66efb4db18d5900adf53df7eedb1d66d26180ff71f38c6b365bfc964f5b16a917))
(br 159
(pk 7 20 0x3b7d3a7285bccb64bf767804ae8d37a0ce710602fdd4a7d8e432dffce7db15d2c5a2eecdfb93dc962ed52ae928957fef86f3aefe683b9a5b7d93cef2b9ce837f998a644dca35461719a09bd9aa210daa7db5bf50bda279951a7689ea68d39d9e119baabb900a096f48a4b534ffd7)
(br 87
(pk 6 25 0xcfcb10947aeb4e72b9af060736bdd665116fd34c6bbdda455054c7eed9defb39b17a8e7d91ce52e697508dabc02ed9decf4f276bd5db059b47efb737d6ca0cecc70ddf)
(pk 9 30 0x528ecead6fd5fc0f0db5ac4163f3bc32189aa8d8621b46adc64e8b73a1cb1c6b00b3d563fb0d96cdc1661b3c88a5d542ac9d96ce711bbfb232db3a4d90771bd3da2a11ead5fe75554cd91d3b1fd54ef5bb3ddf571bc659d6ca9b7e896d04f3a6f76d8e212db0ddf76df8b8e73794c7ec8ce78629d53b36bbe9a13c8db782c0275ecf5a5339ddf2dfb8a6cc7b8832165add46373a8d37aaad3305c078acad174b247dbc173d55a244366d2982ce82fae1d58b1c6b59bb677bbf9a1bca64f558dda24339dcdee6d3b3acf76cef6bb4a88210744a346e4448f19b75fecb4ed05fdc6e7697541b78a2a4e74b2df9de7af3f6c9b5660b638d657733177e49960fe29931b6fcdf8ed6c1a342ade5f834d3663b118fadfae8f1e96c16ff59bb69da7c9bef55ab7e6d6f6ba34a611ab9442952b034ed4697e0d5a664184c83c31dfb8ff41b7c12492549b42a45fc2368945ae49d2081efc778635dbcb6eda9a08fc5267262db4a49f21532fd4774609a3e03f34d76233411fbdd1a11b0cd437fd3694505ee2e0a9dd5b9))))))
(br 90
(br 116
(br 117
(pk 5 14 0x52d128a059e7fdc9b412b797bc62df734b4d660b3bd27)
(br 159
(pk 8 25 0x751a329339c193ae75579bc021c8f9d464b523c908760f30ca37be0aebb3c5dbcdedbd12548cc2c9c8edcee51dad9af7227201059ca1539ccced728796d0e295c9445266153cfb851af7481f529cefc948cf321da614f7df969938660d75de4e53b49c7414330b7b90e2e7f85fff8cc9d120aa13fce9d91ae50eb7a49fda1d85ce8c9097a3d394ff57f9e783d1d3bd3461bccf3b1ecfef6a2c5d12a510840c3dd2a305d2fefc8cc9159ff69b90ca8c5476e70efbad)
(pk 9 25 0x1df73291ec08a29e40d2a72321f8a8214b658c9bdfe331727697f270795c445c71e63bf133fda3d11a757b516523d811bb17126dad017cb5ae72a935a2490568a4e3f2d04440d2703d0f2d056fe2e9cbde048146b0d27f5272023c88c79a3204b5df49c02a40b927251e891fadcf39c51e1bfd96fcb2567b1deea5598f2a6e464ff565a221b7b566938a874e6960119529a69252c953c495a8238d1bad3753c7ce89408b428b44a1985b7c13c524556388545ba8a26e62d183993810597a660dea2b5597e609253dfe3fda72c7b41478fc9e0d368a99e10b15f927ff9fedea30f63344aabc7aa30ed37e916c088d81108d4decb0363ced4425d1897fe2af23491b6ec697eaa1543ded408b87e7fd2cd2b798110b0f48f4979a301f2d6f3fed4d2198bb4cdb24a8cd37ca6fc588d61804fe198ba1e6d8229ca942aaaf9492de07c93a5020b0e7be693327d7)))
(br 106
(br 123
(pk 8 24 0x14ec8de9eaaf57f050b9b2e71913cfe364ccc6b914b4c6599fa1bcebda3749826e35082b9e458dc768ccb03c6e65720b8def433eeb45229007ead27bb02a8d68cec8b7d5f90dc2fe01658547fb3deab45c3b62208ae411de9de798d0663fa927d9987cb502fd4b1ecaabc6ff5e8b068443a6f3c93dee142f2405fce35e9985c32739d1b95f0ab433ee37f05337d04649de79878334364a1bee73a962925bf28d2aecb8cec2e878ce933c3d321904dee373aaa678a9b2e7690e9985cfc2181)
(pk 9 27 0x1899bc2d05aed21bd5fcbf6cf18de45ab26f3ad937d6874347746029d212c79620d8fdcd2c0f3c67885eed937f19f3a786e522503526885ee0a329ed9681a0bef1c91bdf61e7fa264e49ecc327e169d5122ce35a377bb0d0612a4a34e7331a5df05e30aa59fe6ead4db6f1dd516fd02e6f35d730cdf1a55bd1d94835c6923d395dfcf02b8d427cec84d053797a1357b1be08ed4a87fdba6f60d368a73e0f48ea72834e2dd65a85df0b804a131b3d0f05bfdbe0537a8801cf939c7ee3b27d3d2746d98d113fd42a2d42cb02bb290689fc6ef9d09a76cb394f9cf2ee0b36dee0a1cacc7454c3e33e0ffc742add0f5bcdb05a1f4635d479efa3a9f05289bbc8afbc8f2ed0f052d7b897547e1dd91a917ae3c9b8510a9349c2359b4b5d547e356ca8c6f1a0d21c0812823218299b7f008d46343d2651811f907ae28ad0ffe8f253fe1982a58ffc35551c132558ca233416bbe9e4178c41998a821511967bd7dc3ca9b3b9))
(br 118
(pk 6 18 0xd779149e61e3327a4c8bdc6e017f85df4a73c6f53149f86e794b24bddce1b9ce74694d8d0afaf2730f9ce890582bfc7453c7b23b05059b6f7298e9eeb95749c7e4b81)
(br 104
(pk 8 26 0x171bdd690e83448d61acef46b49fca402423180d3fa4e792ca4647b0e05ddcd28782c634697b09e422f6870b4ec85ee77be90d1ad70090ff91a1bc721ecfdd7915d02a604a5318c970208b49defa8d7ab7546d735dd8de9ee3511bcaeaf26e4f884a672af6e8cbf90858b1f53ca6648b2985ca46d70456677b4945ce4094c668b21969f969a51e46f055481c947f8682bbcad1282fe8b7dc8324c4b75fe523678d504f27390df548b4f2f740954cd25a50e2b2bd3c87257288d416ec178c513c8d5c6ff05c04218b41d7b9)
(br 136
(pk 5 16 0x1eb921be80522826d288cc9ae341bdd66151d)
(br 196
(pk 4 9 0x6eb0fbb57f1ebb66d0ce447616c7)
(br 81
(pk 7 24 0x40948de6fc7af232b971b2c6e72bdd2740a094c9bca0db2a5718f29a8d04c642a10dcb3dbabd49ca7fc4f7fa35b2cf195ca04a46edf0bd8fd4c570b0ede5f54a15468c9494ecc3c909bca63f5121c6b13d7276939a6d92921c7e0bc7)
(pk 9 32 0xfe528f337b846921cb7f598143f87bf93555a8d935061afd453a2ff218e9a3c68223d375c1488e4dd90a57a7c119be52f75a92d818f55ec1a82ffcf16c89210f5bdae2f63f46b0f8cf1c0a63b8ccd24b4a60b7f9228b29cf06a0eebc80a8b8f058f41ae30a8ea4e92ddd055ed636eb4fd030dd7c1b8f3ca23510bb1e843fe1dc197fee37b742a35852d60495f1a40998fccf820b08495f02a63bd7b93fc7e2d5332076bc8a4531acef0c8de31d57f63be8c90a4ec861f6dad1d45bdc1d0a6d26b2d0f6b9d908a302169098c4ff68b4f542156c8d2b4df7fbdf3c21df8fd1a0b49c6f1d8b94b7bd9bc2502a22e31116fe9a2f642199639113d22423e718da064325843723fd20bdd8d20647858b1b25b37b8c9eedff9e36fc4768b36dbfae7da0878c74222424b67881bc5ed45fb8dfc889d67bc572f6c3cd26d3b3d1ef7342f27ca6e8847e3a810593f206ec41b7e82159fbb83f8bd90bc5bb16085db3def63cb3fda279e2824f214d104b487dc3bb25cd0c9084de7bd82cc9728712c6ba581ee3791bd45277d6c8c8ea1e21c717))))))))
(br 117
(pk 7 29 0xaf260a514587f93973eea11bae55d2677812ae55de48b47d89f6960d7b4798d8118c6f9ac81bd658ae0bfe0574ec8c7b615ee42cfbb31d0fb06bc92e046a3a93989f8deb93209b9eb97dab9c64237d719eb97d8d6ae3fb2d74aacf18dc8dd663af77d807be3b6ba831f8eaf5965dcd781e879def71b9b60ba7278c5ce05816f75394569a47f5dcd)
(br 105
(br 107
(pk 6 21 0x573e55c97f286d2bc9e2f62bdcbdaaea425c95cdef68f6522f616cb257b2e45b248aeaf4b921ef243044647e4b6c977ec45e6c9ce3739a6bfbf207)
(br 135
(pk 7 20 0xde6994fae63b13bc96333c996edbd4a779cd0c9af9a1629f9c1b7e77e08e74eae41ad8de14831378d49aed9fb149f922c4db23fbec14cf8b555d16a823db7acc13552b94a7c15bf81)
(br 115
(pk 7 20 0x5e68798bdc07b8f34e3ef8e886836fdd8de5ffe4efa59df05a731e726b9f883e620f998c591f9acbcf102c3ad475db35f9ab9c66bb78583fa71d7ad8cd8aed825e6d20a2eb5e0b43cd39b726902dcfd8e091c5b1f0c6fc09dc18e59f20608ae83f720dcc24a3bc520daf2074a1e6b87b8bcd27ce9ae9e412bf18ae8b9c817960d70ffb21)
(pk 9 30 0xcd2acd7e673b3d1e408f79a2e9acb93f20e599a74e3213985a73a49e33084ebcdf62accde278cb350635e313ce843a43a250779b9d396fd04aaa23f52696fd8866c5c081e3f317e53903bdc66b967948c9ce4f05ad804604770662078cd1ef567b7f59b5ee55c050478ddf2e96ce769d9014c36ecde10c08cceff6c0f4890ee505f916d02ef9fbda77cd63743cd78423fcd3bc1677dce04c3b12f6cf91d45902df38d024d61b3c64e373c98eecc7e040cf754216f6b87ed7ef98e269d9b62df9468ec2c7e45eba07679832089937dfeb326d51dc1b7f04babc663ff3d0c7502556f20cdc0b50b7719d715ed03e55e96eff32d816ef0cfe4d33be73329c8ea2cfd06f4d7293b4137e580b7fc9943556a37148fdd96d026f0df95e3a9097b56698edf3558852bd167ce390796dfa0a3c1e9c3f8ed6a8fb3deaa5df6393db2694bfb))))
(br 81
(pk 8 25 0x116823670de4820f20c9ced8d3862130ffd9e696d3b4e5e481a51b4738cbfc57645b5fc694b55793c866981e82fb3f8659e82aecd5acf081a72fca09b635bb6efbecd3b23374b6496cf57f7e555e1cb1116c4cd8e2e98ab9b237f3db4cf37938f2a3ae2ba915cb939da575b2567fc5ade5c9bec710843cde4e6250def2ff07902ff37dee32738fd8ea4199a6c6bb2735db281293b64273a9572c7d5e37d03666cf7e0c40ad3ca4fbf0b4d702ad797e79bb6c777db257364af065daec9395d062139c16edae5b27794b94e6ef843a55fdf29b6cf63a7906796c94a09f20bf634c9ca49eb9109cf262bae4a7dc27a9510baa14d7a9af3e0b6fdb2efb0ce652ec32cfff6389aa2f7bde3)
(br 136
(pk 6 26 0x6d1ba9486ef816ec0ef743e0d2d8e6da2e9d9a352796d1eb9410edc1b7e828f48a1e1da9c9b60b4596d39f81dd3bb6cb21094b59a9231ef9ae47ea5b2626f)
(br 87
(pk 9 32 0x831b4ec5b598319abdc94f1a3acb1df6c57938ff834d0fe6b1ec7ca3ddb46e3a1e059b816db3bc49ddb3cd39f893ae8ec6eab47a341bf312bb63f28b2c6336e9c74e6f23be1e0bd2468504fc9f8c6f1a73cf7ba3cecef658f66b9fe685af26db2d7ae321a4eb676e086ecb36c166690fe35c94e6e0a37fdcd32b816ed1d65f341ef88b576ea1e3db1d27557b2ddf1bec86f8ee0e9d928295c251a969de51398bdbcb2df96fc7b416697a7e53c9c75b2a40891b8320f4a35bf817fd7398dfde5727f1a8dbb28d7e43fad8e81e330a5e51a93564bba440f45823c658f4837cfea557f288ee1b53ad167729c81edfcbb945b243c4ce3d7570ff043ceba9ca5f93bddb698b952797e5ea5dd22d7aea2b8f3c63a3da08594f966ca2d04fc82539a423b2d6697572c40290f334d8e761534e5a3c79bd08ddf6cb7e3da09cd74c5db4f27d966993854ba7cb492a34939bb1cef60a571d47fd9631fda47ed0357543d220881e6d96b351677b136e974cd057da7c1251fa4ca2088ea948646981c19dd3855ee5de6371b76483df3181)
(pk 8 30 0x572e5745dcd3af24e64572124ffe40d98f29e51c376d06aa87a9522fc81e28ad4117e5497e0b3bd16bd658f2c352f3144a6045d9382e9ab7b118ae7be0d79b5f34d75399174dce6aa9e1490aa9de8303df92d18d7acb7b5164f692eb34698103d97cd1a3381d8c5ed3e791e9398b1df920f481e75e5b20d394ae4ece662b97da0e0481510768f575cbcefc4a3cb3c6ab31093d4a321a77cd3cd06c73b2e8c86de6537a9389f9e3bb9181b7f34534e05fb15fb651e3))))))))))
(br 102
(br 204
(br 159
(pk 9 26 0xde527d1e9db994695d568f99ce9ea0214e68ec9d6a5d189c9c32769df637dc8b7194168bd5a4e875480c07c87fc17f719bfefb177f73de9ca1f004a2232d9fede0d20d9ac4df67390e14a75d003320a0d47cb66f00a78754ed2fb497d37e39062aec6f1f7fe165ccd21cb6825737c932e68c875a19532ea4e37e5ce649eac17b5a72ac1dfcc2ac73a4500a5edd3c3a0d5abe684732d8b74f0635626330abec509914dbcd2a77641c9ff1f21433ea7fdab7700ca3738848727b1f7453d5b752e73ae442531bedd27dbeb893ad84a2113edf7e4925a9dee765328975f693144774e2483fae6f974ba69a47e4cb94b3f3c6927558756086d434ddc53e4745dd4e00db4a68d49d6f422ae4cde119d7b154a5dcdaddda24d618c8391f2d4deec67de10b77d44a90efcaac519a3bd)
(br 165
(pk 9 33 0xaa6ea031ea5d9a326fd08031039a0ba7b9a48cd531313c5cebdef37c64b633298daf48dd083e8f2234e19dbc7b27becaeb023ab446e76bb1be212307df7570300d5842a1af801c7a5ce221c505b295ad364b2d3b01cfd2f1b236d0dbedcd819393bc965a9e46e2402ce51cb32c299649b38a942558bc9c40d754b9ce6f49055d0545aa75cb3af4dcc42ad96a58a673f2051f5a9c5566706a88c974110854f0f5e81eaa6f45857b90446526a714e6a55693cef1d0a98a4e73a989766aaa92d3b0c9376688a92c6a5594f96928f8dd7ab4021dd38dee5f665b795c66299d94f56cb00bec845ac4153b5d39e0c1f87f02717d9db0324e59564248e2b38ed4f3650ad7252f6dc46e76af414757a606c2ade3726dce8716b0a53036aa0d03466e4ecde0118b9ccec7388429e371ea84df478e737d5cbbbf)
(br 171
(br 160
(pk 8 24 0x172212294bf2b1164a7d92d20adf65cb11987a81fa331b97e54a215a10977697d914b6171da949a050e4931c705fe6744380c6b805a417f1c5fe9f68cabccdf418f4c538119bed741b845d75f1cfbcd6a76cb3e9095f5dca65a43a784de38ddf504b4bbebc9d560f9f2a30b2ed82fcc777255a6c1c776a479b9af9603e8880f9ac07ff208c7a67ca08dd74c06223021ec1db267643847a408e7292cb22ae98cc6b40a25630e3f7b642139fa0f8cc6b5c846a4d763948f64453b40f8de4e1b82f967493a9d3862a74490a0c5ed165d5ca8c6fbf)
(br 146
(pk 7 28 0x10e53a494445d4da9e5399c6c0da357a6b77e7669b46644da45f4b866b4a743c9becc449d3c08a2a60bb375f2cae2b8af270646bec8727adcda145701fcd20d4c7da729b69cd3cfa872360319a95518a0f7ec7)
(pk 9 32 0xb9093f40f94e3e6346d924d31b5127275c53db3e88c529287cb17c6766943e7a81c6af7989759a5747989da8a60a5e4c01336bff823539db5cf61dc71f25246c9c0894b55327aa8dc8f0463366a94a201a55020dee40f408052e3366b0f807eaba6920af2d72f57306a5d919bb44e2f78cad5fe3d34997374cf9d7087fada21c6eb519949d14972b4e75310eff0dfea4ca60ac558e6babe35a08cd1617293ec921ca69e47d52bdb8cd47dbbf9cb78d479b42aab53856fc335540e8f40b5d96dfa2d2526b4e7b77d028d396dfbe46ae220aee4cbab2e98c19a4935aa734df556828b552de72dd249999aa5bf1b98a04af270b427d3b34a2d24397592804a71ee343393cb459cec71714efb1b527a90e17b71f54e891ad5ec1f17b4883367cb39d6f248d03e539bc1175f64e538cf26e9893f5891baa31df8c4b60ccd49c5f296953a9883932949d8e49e9d5d6c33b0ca2a5556fe2d9745dca5443b11ce75f92ad758e418a8ce739745f532a80c699201c9c674ffb)))
(pk 9 32 0x24e1993e1d51b9ce837d00b4b7eb48737e5f3ee581a3af69b58edf8beaafb2eb3b73b09e5b6ecb150eb35a54c0d625d539564393c6b65b381401a2f27cd29d0b7e37289893df554e721d962f9dad8ef49ce7fb2dc4a53b9b34fc0d60df6512984a976194ad49b93e9095624a556955481f4b8b55c295753334e8be36b12498d983fcd2910bed16332d2ba5c752ccd39d75270d53c09f5556aa162b4bd4eca493aaa367155d18dd1f4ba09cedfa0ca67d21050caac0d805a51f2e684e725c85bf2e42ad10e9388555ea2fb4ae6ccba4bd38382e8232c54da4e836fdae24f3fa495cb10dce9444f5ca85bbbe5197a8ea36cc2fa99751f63805a54f7a00763fdc53da15a24da9e3f733104d1a41cd2949cfb7249c5f3a936931d0e49eac77b4804a45f671963f29356947dfe937a9d850bf66315cc08b72f9e8ed6a0bbf1036a7606d1f7aa5ca1f49b347aff6feaa854e03))))
(br 163
(pk 0 0 0x0)
(br 192
(br 135
(pk 8 32 0xacf32effb7ed76e99c19eb6b4bbaa9a6d7cd245fe6771d64cf526d63b7e2e66c099e06c26e948a2d0fcfacb1376d8e53cccf8f2b33935dc5eedfaaa05426f05375368b38a856d2441195997ef568ada3d2586f6be56eb0373aba71c652b6a62dab8dce6011982d69e651c9cd0b8b5774e467fe036e2a1053fe3dbf24e39ccdc6f812295c0e8bb71362d5b4895d4c0fb7f497aa0b1dcfe80a49fba84ae81a73f334066bb1)
(br 165
(pk 8 32 0x2d433cdefcf12f8c32ce62b9763af561d594ef698ce738c065cab9c6134d8030369b2ddb8bba9b14e25ad094f1e5590601a5ded50c98267e00defaa1571bcf5ba0d551ede1f8df6a0b02508df73cf19e0e653603e29c40d99e32e355ab2ae050e206ace74baab8ca66a19ca79f5905a8bf3cf76d55ef7a9d8cfe688a54e7bb93d8a4dc799eb62f650ab9cc28140306c76aae6e250cb816063e01e858e03b3b7739f7e0c81b76826f2ae046a41ad14edd8adf9b9723dea5169500abe5b763bcd7a8fca75a3b0b69cec039e098d60ccf532794ede2db7313bc4afe3314dadd0e1a90e9b1f98a9c06aa558120429071f207b65af15bf21)
(br 145
(pk 8 24 0x14a9711935ef6f33ea927bf3df720af512edeecdda7599ff86172bbb7a8d55bf36bd4252d8fd86a4ddc7125bcd2b9ab6fdaef51f8ea9e043a53eed08dc5c88525860a3acf76965641ab962679bd7452535982b498b0c6f49ae8de758e37508ffe99aa11a85c451dd192e5d87c4c45de904550dba57fc87e933fde5cd8c2e6924d59cfcd34b365780eff558864ad285b445c71bccc9214cf299d284339fea4bae80e10b1c2fccb5fbc5ece722729ce8d1f7f972a6b26ece421fb9e0cd0cd90fab375b43b54936953284c634a982f592eb256682d12b62db985a7e3)
(pk 9 31 0xefeb7ed72ac08c1a516f76cf6ead6c56fc4aaaa138c21feda8d70f8853cc352c0cbba8cbbc62d8d62ad637a980dafc6f97ff3d71c53d7085f22f82a3c1157fff18f4d0f4f47c1a9717d1e7cb0d66642101b53ff8f4c14baec312121d665faa94f1a10adc25042330886d6fd8f98110bf96eb4ae5ad58119c8294e53fdd2739aea651669778c19078f85b8def9f1b75281989751a0eab55598ba3f3c49b7aad8aaaf53b6bacd860ae20dec5f989e6921c645cc44f6729f3daef7ad649bb298e33be6a48d5dc4f3b6bd1ff8df9119c4fff2e9894d05de5710e1d93f98ccb59ac552f7bb6513138909af2e33c7d645bb9ad51e6761b38d1167ff80307a13a2aced5f6f7fb3ce717d5586c550addbf5b2345a821ab539ae59c67b31ae6f8621e846762042c5bcb49677a3daea15befca4cdaa37f6e3776c42a65d0a4869e041dcd39c64d3ae2135f3c0d8f0dc060afa25c93f))))
(br 119
(br 153
(pk 8 29 0x21f2c33059cb5cb4b7746b1cddc4479e781b6e849e5dabdab946b1e6c7b1738c3a2fdb05911b67ad5c66f62ece51f6c7b61be44691b43ceacc06b596c1399cc9a2efcae5be02f9ecfee46b8d128fbda7ca5c0dae56a46e5bf23594fbc323ab3499d8b945ee0b45a252cb0d9d46fc803edb77036c737e3c27e5d08ce23235c46e99e89e6a122934678ce39b65de83f52a6df9426ea849adf05fcb546ff6fc2ca9566eda3d96257e599fcc0fbde7bfb68f6fcddff52bb0cb2df27138ef44bbb52a2460bfa1ebd38fb98689867031679e41327697389d8316b08f991ee657f2ce6ce8b1af3ce7eec76fd4327)
(br 159
(pk 8 26 0x49caf00ca6848ccffe0ba6ed52e7fc196cf96292bcfad31669b1c8b2bc841282512ea550f1297e8b394034e487697af2918e99c5c21533e85dbc213583399835b086d73c4d96ebaa25ebc295d48907795fba7f88423ed99e67eec9cabdf92737e84ff7bcd386b93254396c89af4d8eaa67aad5f63a853b506b962c7cabf731534ab33f9bd5554957244d5d4c84fff5e9b0d6ac79b3fce79f460b28d5774b95f957bf28c65bbb75cdbcbb42af7f17450e5f91acfaa5a4d3ebc1ec5f98b555a2d2088cdc86b531cc22d31237fa835aad6b7be7c1927db21bd)
(pk 9 27 0x6eaad9e331ba5443f1b26a8ca51e1db381f3ded2c9477452da84207d6c6d8918b69e10c68dc87fa00ded51990f921aa49f6c6753cb1262f270cb3321c5c57d9df51e7129b7f26128f6c70508c6e636f508877151843ef1b82a4ede50304acbb56465182bde3704a4d0744fbebd1210cd9123aa5362acd768fce9862f90eed9da3dea07d6aaf8e8de1596b350aa8de040b0637e1090e8918dc9e57da5482e743dd563fd40845908d60b1ec8bf52a2afe8dd9e8bc72d77f24216963a2d2a5d4128ad502aea179b49dbcdfc494d8a835db7ac0c966060245f2d87d1eedaadabd7694324146ecf094bf65824966792f664267da8b9af05dd7957368947b4412806a421c51d949932fb6ce02f9f1b05478f6d162954c9f2377e568b556f4c0c6079e652e44c5593cb05508ecdc32aa6d629bef7a3ce2a5051b88cafaaa86f60c6ef722cd9c07022362dd564a0b258b8cca502edb458e49211ac257e57a8707f9e971baaa057b27156ac6e0be7ae4ba61d1e0a32de37c6f21df84e5db3f67409bd7a5d53f7)))
(br 135
(pk 5 23 0x187cf37af56ac44c4bb81f7e592becba3f531ad028252363a4bd40373)
(br 123
(pk 9 26 0x1206dd1abfc43f55f198b95a8acf1ed8e734919fb4b7890470265bfc6ecf51a3c2e2fb38e25bc6fd82e73ad9fe1875b1b2da05f6a4cb3ed6606c23738dbb2cce6e354cb5e94a7833c0b8ad4b47b5b94bd415fe763727efdf9478c6d15abfc738baf4b945fa89279259c673319fec25b3ad8fcb71699a44b6624f09e332faf592f6d8e671fcd842ef3eaa89f1b5261a4c92c77e3ee58fcc5cce71082a85bf17dd8ed97cef1bb25598e87ece236da950ba356e3f2d1b8ec919fecb952e7021a5c8ce5b63988864b3c9e3339c40d996cd833abcc456fc06338cb147e06dbf9df73fc764fcb3157a1fe59d05e346762dfb4d6413d48c166d7af337806c70336ac750b3cdf52a1e7382f98a4689529b3a64b2a6734c9b28d87defcd69245c73a28640faf7ebec61aa8cb9de9dbebb669dc8e75b02eec8a87825f92de9e3)
(br 161
(pk 7 19 0x2f41ad8e73aad3dcc74e3559e8d6fcb301b960bae842cb92299d248363412b389fbf6f55de83425695f397752a5df910dc8cb36bd4bade5fa856693aa2e992abbfe80333917f61b1949c32e5dbec5381)
(br 121
(pk 8 27 0x127dcbbab2ecfb49d207b446bc65f85d96e63f5eb2559a3c5ffa945497aff3bab499bca3779e04b8926146f351dd09266faca940784cbf16be3aa5550fb87ba5bfd5415a84ee4d8181f926f10aac641a5f8d536a17338829cffcee4c0fe18837fa25898229b095cdbf9bd1b0bf197f2e3b511dc797a6e036fcfea689de5ad189cb80c499bcbf5098b146f8305557aad1ba3d96edacc033307376d5f0649a5d427672a956a32c32fc6af705495a01f18cc22a860f48f777db59b2cba828ffc9065ae4ccb55a3d860a057161f37da2f91b4a68c676fc1452a62324d08ddf914943068d4b94d1b4d230d0d442bd0acc40381)
(br 155
(pk 3 3 0xcb051d51)
(pk 9 35 0x77e80566ac81f76cb68b4abd451ad33aa9b5ea77b9d7a3f639d85c664b730ef2c06621478d8e17313b25acc66e7ee5e8a2b5db4599f98c9d43c6a8f3100bdcd303cef357a94e466fb08a1adbf9d114d5578cce33c3ce29719f2c6fd6fb92f4633a88b4cb7fdb99c6b7b94434ef11477f1a72fc94834a3abcc4856619dc6b6b20d4ce0d3bc666d64aa32131295b14be96d96ec1de3598dd1e0d50a5c66ac9dbdf1ce65a9671ae93676e70a216aeedc3519c4cda57577bf3bd78c6c7fa8f65b151b6068943ce8a22dce9de765bfae339cc434662dae9c6aa33628bab2df9c67d3bf1dfe95312e871b44d50f03ec97efe4fbdb02e8a3a5106a912662de0206a42dea11d43d96abf501bf70338eb263f33d52ef4c761f2dbfd46dfb383599f2c97cf33f8c3b4265e292633bf16d96bbee034f00356a8515ce21599dea6f53e46efb33ce7598f63737e4a171f92d8e3373313b8319e71a937f2904c1b130deb72ded16b3a09dea6293759b1c66173b00c7e07dcdf663a42f799263a3682f6eab1b82fe3249f18e3c7bd2f6ab7e61c15bc8f46c421bf4515a2df7085ce28fda792da4c648512d41531f81f0bb1d25cc03313bc3))))))))))
(br 163
(pk 0 0 0x0)
(br 96
(br 192
(br 165
(br 158
(pk 6 16 0x12721f9a043f6fb6481b722902a28f6693b8c914a2b4a7830fc649e37c0bbed939bb47c925f14329749f7e199f)
(br 164
(pk 7 23 0x155272d49864e95c2d97b72e57ee32ed76689dc78e36f94f3c978134734930ea1da25159a5c9a5f95d5f2db358671191aa055406036790eaa717b5f2804b611b45249ac306ae46a812fd6b1fd9a32f9)
(br 176
(pk 8 26 0x175ad927807c6d13177dbe0eb7c7eefc18a797626d146c02d900c098ca95a3c671b17f5da7c9e5e65f8df6190c430fd0ec71fd9a22462cd643fbe44befa5ce96d2750349c86ac9b5265fa4a54f952a25df3b6ef4f3e1d8066fadf992c136194e652731024a7c83d7c10fcce94a21ceb4402df57c930693be553a3f6b13ca73bf273b378bf4394e9fcecc9127a99ed451234eb9334b98932439869325806938e9f82fb218d3c198db11d239f3d43901dd80493938063304c9a6f1d044d962439b26327f318a9d588653b1ed5249e5305eb2a229f9913df38e498ec46fc7cdeb7570643ab4870ff2a6fa727b8c0358cae106b4ec9a49f7e9c02af94e0329dbc08a1f98b5075621edc0453d4451532cc334943b12103fd3a956e52625337bbe72c182f278f)
(pk 8 30 0x713d4e369d77d26016f8756b6185a765c592fc165546a83008cb0d76963b514e88e81ccff19bf56b92dd26de00fabcdf56015ca5d8652092fce75bb1506afb8fd5db2d45c5532975647eef8d466c749ae4bf8f956e22d4c834029304db2977a93bdc988e3026fdf9b4b673e3278d4de93289c77243bd4963b565704ce74b87f38bacf90ad6c5fc12afa3eedaddd8ed063bdfbd63cb593902113cd666f2b96ead6a62bb5db1c89e8715ce2df0a74fbf3aed718cf331ab06ad4748a0e73b95ac12afa3d6e9777c06108dedfcd))))
(br 153
(pk 8 31 0xd739d3bbe731c7ccb7324abf1641667738eed488ea57059213beb5048fd3bdaca649b14b82fae1fe693be2fe0bb7e7bb64380e4c89a7b03469cf648d5a7389194d9a13dbdce512b9b2c56b1f9819cccbb3153f2e16dbebf34eec3606c56ea8d411f92d6ed221d699ac4dd7646512338dd8ef5cdde5c5ffc524f6790e631f064df1b2ba3e31d77c85fcfb89d0b5ebb153eed9de8f9497e3b51b1cda8f8ed4b6443c6439c4f9553a6a519579d08aade00e854f1e71a9c2c872afa3ea5e6c363522b65bbb1c42ec33b755379b42137e6acca79dc7e7f884dad94ee97379d29cefbe8f2e58875c632c31fa9d4c4bb7b8c19fe6fdf99eef99e5272bd5baa11aafc647e29a735f3447d3c88a3ff59a851e576cdb9babfc9fd77129c9b3bb7f27)
(br 159
(pk 9 31 0xc864894385f3c570199eefa199f1f29c8761b1e7c21dbe4f06a8c6fa991127c7207aa00c01a1ffdbf10e5319b0eac6a5390e73afcec77ae00c7d3521be8733c665792c1c077cf31bc5cae0869c96d2b5ab410bbecb1d4643086aea9c92d9e0e510ba94f1a837d495c2fffdf01dfd6d63785d9e931a872833bb5e9ce7194ee692992aea9c8c607a6cef1a84a39e54ae513d7be019b3f44f1776dae1977ddb684f77df546920f42379da8c766512738d542b49f5594734a31169e96498d56b7a9dd8cbb95ca39137b1c8607a1e5228c063aa7c423313ff3cd89f241619edaaa6f194f9dc6269e627240f7a8e79563a1e0b7d4885d0e00e08cfd95ac429f1aad5a53b4bb5dad1f9fff34cf0d56a9e6efdf196695e84cf66ebdb9df39d42d7533a7316a84e55583512ff04cb68dbd5254e3533f9a90b9345aff2ae9cb7928fa854691cd2d5fe9ddbc0ef7ffccdcf448cdbf5580e4e29ddf1d42c83402ec5b969da9cf14c88779e425be694f27334ec75277f8041b56638eee5df1d6f172a54cdd379db6874b4db3b942cd4d83)
(br 171
(pk 9 34 0x368522fb2351c6c6662870baaa5d9b264f7aa76a3d56175c9893421522d7c85ff6abe455f9efa10bb646d75516eec9688b78d46d9a5bdcb2326b5d2e6a37d56e62136934a4c60c4b9d7f9d8756da8c4748720c9e172698e90954e63168ea76a0b5c9a2fa982141aa93c5f4ee738cbe91ffe71929729974d579ab55b04d535bbf083ab38bd7a578c6954d8464d2d5b10817911fc74bb9794b734b9c716b34c50e2490d384990c6f98a76f023166aa9ca118d4b64d47906efbe19875493c8738b44b632dd3b1aae477e36c43b1aaf99f54065b90e926b94e9355bd5ae19c38f4b94dc9afcdbf3754c5b4f00cb9fa5b98da262ef9b96e678cd3601038ea3cafdf7f8a5899b6a7133dfedd6ea373173ab3fcca05bf2d506cd53946654c5a1ba6fbff419f7c0727)
(pk 8 29 0xdc970d52a4a0d261bd3a3cb3aadfaad865a9daff04d24c54e172692734c3b349b9c9c2ca3d4b9e4f19a321a74323bea06a3428f496e1aaa3c7e3b9e67990976f859191ae1cfb7e46b8aac939a7be326e37d349fae1d739d8857249c3b42b304c868db452687aa90eb93b5393c06730e7b73ad100355aa9d839094405f3fa21c5cd3413bc253e81cca5d9a5b5c872efacca65f0ec872b8e943b2cd59a3ca1319dd3eb50bf566680c9c9890ecd6c9bb5d272985f21c7403269d94ad59ae6421aa781)))))
(br 153
(pk 9 31 0x4a82fbb9d47c8aa722249eea5928e79b33ea3063cf4b2f54f82c87711a8742e7c8852c82fdc2cbb605600c64de29c5c8443ea338c5a87193792c0b80cb4974e53a5db21dcd92fe94d983cce6a23f13d4a1f8bf7c439cf492cef1fbbff621db2c4f19dca674019bcd4232685adf07fe05f3d54eff1c9c62b0c8755f71d6c9c52705a6dbb1e193fdbf7e49b0cc5a5c6aa353b7f82ee33947e828796c6a9129aa969f2f738ade0c838f49cf79de84621d112773d0e4d7b86549150646cc5bc8d946b547b7f76d1a6207a1ee4d99777c76248747bd46d324feea4d379d86762244c16afb0fb748a51ff96cc51718c6c43d7f18c6ae40619d9887087ff478ca35be773fc3bdf67a1e325a5b938b4fc529f05abeb96feff39c6c15a55b25cfb8aea4f8dbdc06279a64b19b3c5c8d9f8a7143b1a3b4d0e8c9db8d04b150e3b5b07f2669ad504f919b64434b9d5a37f4f14c9bdc9a3276fcecf6f3dcb64f4e2d2e9b153cb)
(br 159
(pk 9 29 0x17e5cfbd58a2db1f67dfed24237d2d8a41dabd4f95bbb60b202c06c32ed349096f468fb99bcfa8abcca24b4869e00d2644d38ea10faf0eaed0e2d29feb9cf84543fd89f33250600d44afe76a725a2527bffe533a7fcb8e70ee2c98ce57af46c6a5377d2cb1cf94fa494b88a248409e422fc44211658a355ccd82d466fbb64d6ecee1eebf39cb93201beda82f5676ed9bf7e006de3af793874ff1977dbe3a8dfb929944fffa0edb94d86ab77cb6f74b91504a2c731bec5353ae5256889f74914ceaff83169bee520f7495e5ab74fa9c66ff938652eb54fadce503ca2e6c749c028b7f82af1f39496a0336b7496ef8b874b472ee917125151bbcf364762ab75b71dec90cea79feb74b8359e17ef94eb4d943a48ab019d473efc97dd3be5a6c9bee783157b23a00e8d1b26b0d1f4196a49ce6a33dbeff5314bfd547553a35867ca09be290d679ee6aab00c8719dc8a727a1)
(br 165
(br 119
(pk 9 28 0x156643fcb2186b7787f2c8e7d936c630df1c9f39e5566191dc96cb0f3c899b33f45db15647c96fcfcdf0ce5bb6428f9132e031adab4eeafb2c5b199b39c964efbf1c8845cd94e467884eadfb2c5c896bdf921a5905a05723b455e7b2e4e55b2ddb3b1ed8e7c9c52a0be78dd120b29688c9cedfb799e46dbd44030ea00eac8daa8634dd583b8ba4e6f20f3c219648367c48cf1732193888ba5d4add67c210bcee4ef6a37fb67157c6e3b55224b3e57d127e24ea98c6d90dbe99ed4b8dd0201e464d21cafa0ec86443d507cde2d6a9089321e24b1b2aa7d7f962aac44df968d8c6dd47b08c6e763ab0fa773885f333c3b6bbb3cdfcc9a93cb2db155f47b7e7137f4257c5fbe108e710f5497216eb96118779cf96ef80dbf1bf1db1e00dbf7350f6cb5679da885b9b10b57a4a090cd5e662e0b8cb7ea465546dbd3caa5a6f53)
(pk 8 24 0x126215aab4fe7bb6b72ad0942cf2dec8b70df6cb0592f723782db3246edf8c4e7109245cdee629fb1b8cc970200ca4746512716fd9fdf19fdf4bd9853df0870c74025cd59c452de738de667724d023a409bd45b24f3bddb1f9b54c3f14d8bd40359948cccb31efa04d9e6179389750dcad46442cf65a4dbf7e49e493aefbb2d4422dccd5fcf3bcb373b2dbf0273b93bc08b4466fdbc37cee2e4eeafb14c93bad99e4ffb0cc3abba9236aa437616c5cdb6cb3c86c74a8840ee7efb0582f668a2d0b6779376d91806b117d8dfcd677249aab2dea5a21199fb99ceaa72e1f2ae4644d282eb6964a50467f027e42cde45e39397603c5a750c3a9e61efc07a92dcb60b21b7e32fbb99287))
(br 119
(pk 7 31 0x2e72c3a7559b0d055f55e69708c9a7648c79273c1198ca2420853f441708cdf388dc25fa24df465a95997e434f1d4e2cf8da49975f24c692624233bb51f5491b24e211993e8c671688e853976a16678ee48879308c6486c4c7b1bad6fc6d9caf5e0908c9a5b5316ad416af90e4d2777124557bf76ca46e53810754abe9dce2dfa48d30b2ee81ef8b7276f1fb6506a1)
(br 171
(pk 9 35 0xcf6d4f8da5c6efb1577545cb1d4bbaa8067167a97f916631371b57dfe5de1e5bf6d5fd8ec3e9ff4fa1624c743698c233882edfe96df6edbfddf5314d34fa2d00d3d8ec446d4998b45aa60a3472b3ca3cb5538aad6aff00dcc66294363c9c63bf32cbf04756455a9ceb721b981e5b00c9a8d2d1d46f0216a98a5a4a3b562435b81f76d8eafe4bfdb99ccccb6830640bfd44fa65a997c8dbbe83761d56a00cb72d76934ed9e00ebefce8d7fb7e8340a4e2e2949c163a2fe0648faec52f5ab3ec95ba946edfd54bf3d41e1f3bd555072e29c5b99df1705fe952efa7734cbbb12896a66177fb861694d4bd555e46c1ec746b7eb723fbe6fd86f94ed14af9b5034dfb8a5fd799651378120608c59e92df97c8101dc8fb9b174f2c5bad1bb3d6acb489d2dfb6698b56f0f8430d2328d8875f532c5c8da78e64f0b9a627c98d87634c4b7fa0b6d28da21736cc44988bd493691a91a274957979423588b137e54951eb336a8c8bfa76bb62797ca5772363151c92f29b6174c45ea5ddd8ec2162954d85f1dbf22c42b739e58ea1734cdb32fec337db132fb6479b8c40649530287)
(pk 9 32 0x1429f5abfd565fa5c8a9dd25550f2da0b7e8177c5c9b84510a8f656e6ca93a325b115b49a077134f6896d02030753ea9441f7c72cbca9ef6a8d494c566d163b7eff1d4e209a05b2fb2f9cca1b926a0f0ce72465916056adf8853e937f945d89fab3756eaae8554427631287677e08d26df9da7c6bfe12685bf3bc9702ff6c93b8858edfa2d6ac4b64f4faac7e531b2052bf7f13b2a362c55c9de698e73f399085cb646d3c64df80d4aaa9f296f89dcc4eb7e457e543f5f62070c75681da6eae6ddc5ed2779f62febb54a351684c9e76b33440632453f3b74be6f949b855ec8d5db3aa951aaa019c4e73bc8a9dd6e3f5c85d5f292d5a9db763c23cbea36217f649e1fdb85f1713ea96c8169866cc01dca942fae7e94866b48d46c754a32b99dce62780ffcec3a6c884bef68465b2d0ba723f3b7d2952ae4664832b4e77e4ef4082e9e2f884034aa2e5a1c76cef279622a72dfec36fd06a13b6ca49c7be4bb64da4d292d93c65722fa98032d317324e4b0c1340a2c2e711b32ebf6fc66a1938683143b0c34bf2d99772a14b9142fffacd0600fbe5330d6944efe91dcf)))))))
(br 159
(br 164
(pk 7 20 0x1cf9dac8a330bc19b414e529934870bbc1b3f35ee1980c0a6ebb353dd5cff37c1a32cf494f067fca68d95c2e92a3335496a358e3ab3cf93ad716b67f37b407a30ea8d36d77b85c64df49ddc4bfa4ee914a657d9)
(pk 9 34 0x7bdd8ef99442a3403108e71f29096b4fb57e4bba54aeefb5c0337706d1a533af681b9a6eb797e93a8c731bde5df4bc9ca35fbde17fcc43b27609e0719a772964ddfc3e5aeee8b21f31d4ae21d489f6b01b19761949be95c33ea1d5d8074619219bc5c00c8621ceeddf9ab29389ede32576694fde28f375c0bfaaee75723794df5b2795c81b46efc1ff8fce97369ce4500bda535c9440d806efb342f6a57f72d69fc70ee97fa1e9cb1d06efbea0bcaabd3ba4c790a9748bf23eecadbdcd336648f2ec25bca93e57fad6d75502bc875d9a6432289234f9d170745e44b600f65f491ef80477ee5a46a53c23693469d9de66cb1c8666fc9a6912d92a33527387ab2f77d0ba1c6d3af31e0c877ba542e4f0c9f293a09d9254b756ee6f5652a5a8b9dcd066ff1727aee7d39c9dcd900a09bdaecd3da0f99168c790ee910896a5f94939c02ae066e6f3ef49bbe76cd7fa48ed8e07ddf837d43ee4efb6442577bb3479b95305c4382a4e76f77e50c64bb93bc18863ae720cedef720ba28f7dcab842a62eeddd3f9a92248fdfa419b07cd24f257ff6c81c427c9ca6fb748a953b48d1adcf1d9fedfbf))
(br 153
(pk 7 24 0xec2daa2d43a3d439e50b893642c512f3ed9ff1690ea18d012b56b58db2fcffe2121a44e9b58e73b751ea177f5ccd556f13f7e4ef720ecaa98cd6f1d3890d8e526d26b7e9dc7e4b50bdc73a984aefb660c5357)
(br 165
(pk 8 26 0x268167804dacd619c46e9728f30859a5b4a85c86dfc8a7101bbe13d9a8d914641a0347a771bc133684cf76924b9d886a803df84213c28e9c60a4a84ec21aa8f1bb7ef26fdbc62bc8ddbf22a064e0567a7d726f5500ab82e39bccee3343cb637c91d830f242a6084a50a971ee7d9aa1479c497370ee79023aa67629c199b2719aa6717ab0f9d8ddbc1d1921409d81b5c91524df5445f3010f286aedfad)
(br 171
(pk 8 27 0x20cff01e0ae0cf92682b753b93c6e957bd6bbe893d5cfe93ffcf9693d7be7d6bb8b756a7d0a6bdd3679ae6bfbc8666051cbfe8f5ab5dbac76793b857066fe431dc1c4aabc8b4669dc166c2e60d9e43ff7bd8e9dcda0a3707c5aa6148cd5486b57fb5d7a6ddc5eced228b57f4af0d68d8ef23cf7c02ae3ca1c6f81c2e4f1977dbaf68dc5f1c71def5a9ce4381fdf85bae3538872433e4a42e831f206c863720c721483b52995c37d5c6a9b7bd2bbf2d50f026fddf03e571982536cd27b3d5487019db1fed15ab759e375b9a9b0d75a7bd2aa2dfa0e5499a3329557dba605430738e06fafcdea0fb7e5331d46ff5700d0327043c9bdeef9490cf20193ffca66d63a5c210a77f3cf1b533ea8359721a8d8eb54ed0ba36fa6d77e0c43c09d)
(br 155
(pk 6 22 0x144fcee21d3e14a3058302e68cda11ba77c519b067992a146a8c9a35dd1d5a9ce01bde6fa7c429547d51ce8d51a842e2fa4a5f64795731f5c2fefc21530d)
(pk 9 31 0x8324e6e6d975546a48dda31aeb5ed051ba3dbaaa1ad11f80d7feba34353a3f2d9497e0ad1790d7d40d324fcd3350e1d3ff0c3a9e071bb4464be168bfccb652f56b8ca3da49ff4973e97c9e8f760b893dd518f6f6a9434dd02c9e63a432d7e96bea7306990ea968a54873b27a3c792fe78fa75ce2aa7ca4b4e908cf21c14bf50e1a9449791e7fca22f94bb30d068f688be5f9d90ddc82f82b753e510d03414a26fa37cca5363f49bd4ff2fd8ed2f5499db3d1a755542030faed468daa9f4be2150bca3536dfa0c75eb660d403518f31e93868cb77009ced221572e4795aa6c3cdcf508281b2ee4d791f804bf4db7e5324ff4ae4bc68c948cf1f86b342e9f5abfdbf192fcff529b7aa85260335d9f898d793a1927aa5535e4e9279ef63abfb347997344d5d81acf298fc6477ae5749bd49e01296950b778f02b34df194eeb34fbd5bb9db3daed2757273f7c06bfd425ff345a8c01d519f273a67b9c938b8142cec3b977910e7309527e97c92794f0e99094ce60210df536c52d92c2eef94c34033cca9863aa1284cb5c6e7621bc805a568e757d9))))))))))))),
(br 135
(br 158
(br 118
(pk 8 22 0xa48aa42538a40d9a89f15b8346f10c35a407f99a7035b80687c1285abc2504aa56c7db7c2bc6387cff0ac5b31294b01b0454fa6f0a9d1f748a5bc15854b63f1d457631eac57b4751ae51bd8a3a4dc8c96a138a7c416f933e5b5896b5e92fc7e5b92287fd1a3d37829947586132d63f4491235f334cd7948473fa252470433926bafce79a7e4d269ebd8e9c152481bcf4907ec021191f4e0aa9815b1054cc0d1fce5314b006a4fb314943c032fdea7e0091445535bb347a621330c035bd9)
(pk 9 31 0x16a3a5d26b721bed1d1f5c0f995a25b7d7f826618215499de1a69a44824b8ea4d6bfc0f3bcd37d16d04effb01c6b48b453e717d81e778f5954c034cb9a715b5f0e9be251abf0a91e2b7d4b734cdf7a8dd937aa5d919b6b4a2ffc0c32e6a094be8b70a5985fefb4790ce261972d8488fb74687235cdb168e5b6294be9df247db4a98541651492d3f334efd935f1d4e11cf7ebff8b79f932c70461054351d86b1aed6067429f1a735c89a7297ab34416bb7f618d60748e9d934ca73f0901774c15699f388770c920b5d2584a75a917d83e288134e5a89009a652b18fc0fa187435fd92faef7069a6923f4b05415fde630f98763eb8750d888216af8f607914977af304b0cef2bf4e53c5a4c9653b289b4761d736c47410a90cef7b801d3ae3fd934c6b968551c7f246562fa3086adb1e2b))
(br 164
(br 107
(pk 6 18 0x35f86dd1ea729b646406d949f098d2a76b311afff4ee5ac8eae31618acfb0e47ed28addb22ad69ddfeaa575d0b8afe6f976dc2f9a75a7ddb659bec538aabfc2e7b)
(br 187
(pk 8 26 0x65b7fd71afa5091be9827262363a4b9b9724a2cf629698da7e6067debdac654b8e5c68ac07bad4c7ff7fe823c2f147dd6226539b26879c52e8aca29ddfe5ac1cefd7f468269b01c34927608ff7d0ba943236ff789c584a617668ae640f8cc8ec328a2b018789d0ba2af287d9a570ec7ae9bd4bf19456119c65d0f32fb985241a6d4992d969f34d746517720f7caea4332b8ffdcf7c70fd4cebcd76c22ab8b883d7633ef8c6d05f36499aba8ae9c14fbe6d81ed2123f1fff68a165db58d12294723ddb44ac691fa7fbec91fe039f3bf9a007f644c759a82d208ab292d77d7c8ef9db708e8a2e08e2b05e77d9)
(pk 9 26 0xcb5b7b9b40e0d05468150cbf3fc8601ec9f63c1592fae71b2837ebe5292b63ca5f8356ee37124ce815a4f0cc32d999f389be19cb456ff629951eb592e8619e31d7b926431d4ba9b5e9c098e221ff828b6158cb5c82765d0f365278622e7d8eff32b156b47a08e9fe866d25f8cbf6bd38ca19934b97e3ad7f54691809f7dd6cd2e8cb0cd95b24c5b717bd3801ada38b6fb8f493124fe804e2bd1b972fd492faf0ba8a671a5c07c37b97e652193ffebb52497537d5b23435046d3a6cc3c199304dc6977d7b97e3bead75e5014b72e7106b0cd95314f1371a4be8018265d1e9ae99b5ee3397491961c9b5cc438826c371829956d49c6c387926f74105697312fc75afea436658642b151e513956b497b994865f8175ce20d6ca1e27e5ca6fad70ac5b6c80c933a4bf1ced01b2e2953c9a4b65ea2dff926d70ad0f24f0c5b5329c6552925fb45ae0deba4a38e4f08578b618a77d294ed1d8fd7659c40a7e66a892e1dcb5ff853821a0e84d1b5f8df0275d8875860325c753e06e1ec99a6bafd168205a738be8bf9b2996b4be135c6b9fd8ec2eb2fe5da2a40d0726cbf6c8760fa8bf2df5d44f16c80e92e9)))
(br 173
(br 163
(pk 7 24 0x24b48fe66c14f997349f47d905f1303e194b15ccc8a4906a7c76dda06249267f9847630259abb84749e70f2ddcc281751c67e501fb016162b1272493f68ac64475d3bf9ae61199b8e9bc22ea2b9124b09562b7e62caa4711ddf7344c9aaaf2ee9b194565deb3fd854c9f78ac68799466cf99597ccef9e8cb223322fadf62f135cc289f4d8ae9cff24f0fd)
(br 171
(pk 7 27 0x30a3b0abe8d2f294d4ffe0d61a4516229e87adb23f3477e3fda47bc774efb0becc91e07b13d42cb154bfe78d7fdea7489dfcd3341e3fa2b45b09b6dd068ce885d4571e30f85a2fb31f5e14fcb3b4c7539b6fb66f58eb933dea36e3dadd7aa731e9a47957be48f375e5b8cf5e478a4bb25637caeb2d66bbe6d88d6e47a689b96227867fb165)
(br 107
(pk 7 24 0x15c01734723fe57347aba95c11094db2924f491e634d37b24a26fa32b11deb0398b7353fbc58ffe6cff1f2b29bfd3aed7fb4a6923394af19ae83fb994adda5bbd614650ba441695ef79ef69b5be69ef0a51d4524752e3249fb737d14a98cb266228f5e13982e0b26ec8cb740b6536c7523bac3dd3816e61462663de67862b)
(br 91
(pk 9 28 0x249fe6553f347c98fe2eaba4ec84695e0a6694e920a659f229265793ebf3361fdf244ea3364d0596368f178597bcc3a7235a2b2295f1c53d58b2495fac828e6994cd9fa45975d7f60161ae3e6c43ef9bfcae2bd3ec91ce71648f5b8c26eca193e3dbee09f6474564d47add9a5d0a6683e6cfe4d9c734ca6fa25a5c1273c4d26eb03e8f52a2c0f62158b7655648efbc222d1d840f48bed6e5d75bbe49e6b1c153b4d353998ebaafb0b9d7cceb5714f0c147b08e86e61ee253653050909436e4def47beddf92187606e6effbd6f85c653995c66d88eaea208e127392eb669b6acd522fe6f65161056d17a911c869736d591d34d26fa0bb662b5b8c3ae8699d3ef89a8a2e8c72230f2461ddfcd24b348b8e531756f84c2615dfb0f2a4c0fbea4adcba51299364353d624e3cba8ad160d61789f29f24de39a4d46d1a7ac7cf1ff36b0c927fd297b2d25)
(pk 8 31 0xc28e7d91d360ac8a5d7595ddf410969d3b4d0fbd692a44d300883f617532afd25d265323a76eaf126a94caa02fbb27d8d29c2802d975a4974151a0f8c23aebc2fb557a4a08f69b047fe30fbc2fabceda1b2c44e7d1c47cd499d6efbee9eaa44177d808c28e61ccac705ac6ba69166a9d7436c94b4ed4692ed305333114ff22992c4d04608807fc151ec0d1607bda12d958c25718119736b1c8a4bf58ae07b773684697cd07b6af05b092d2607b1df6ac93111d0447d9199a653668ebab5d43e61f242e9da552b92dc6eb103095f6b1103e9c63f95222d95ea8fb2dc4444f3515975abccb931d478ea2f4f98bfc149afc99)))))
(br 118
(pk 8 24 0xf77cbf74e01b34027d8ff991d4e23e934c11aacd12d4caeb72098b54afd6298945ea4fb5d1bd88020198c68d7926a7e92635f8196def3af484a5d1d0acf8ab4ec546bf29f3ee96694cb6452ddf4cdb43d1231a35899945e75e07c3df3eb198dec474bb6307cf54de1a5adef052d83474de890a872dfd1acd2fcc45f24016901b27f662f5007982b00c758997e327d4f8051232904ad8bd250f09601b03fb58c83cca75241fa7da08461a3a06ab904a73425dd39354047a4db19936abecae128e90df4a62f0515d9)
(pk 8 32 0x37db26d1ad4b57b03448bea96a349b5d3fc4a29aa89190b2f6a4d22dfd1b6060a710e474240f83f9b17b4d3bf223ad0585d692d477fb4b34f984300c8e0a7f9f11c34477ffd3e92e5ec4292b9751c5d5b6e224630a872ae3376c3f3d82cca452d9a6fa00fecb522c0d26b187e96b7820cba53e1c82d4e4b34d0799691eb11b7036639a3f0b257226fcedd25b7f068c8ea95ef36872156269f2e9bc145fcc834e5b19becc4b5f6494ce86cf53781e8f4be923cc95c9f3d835f4c62740d5b168daa55f328f607a6c8efa6207c53485028cb9aa27d15d4baf105f64c3931920f67f5d23e1faac79f60e038e51acd2351f0a053a2998c5d651494c2a6f1d468ca7c631fd364db6fb69cf526b452e51552feb)))))
(br 125
(br 151
(br 158
(pk 7 22 0x30f994b1c960a3d47988ef9dfa823fe6efa7df4dea735f948fd9a625d619a6be5b6585ff94c3c0e4c5b098c404c9ff826863ec99c51ec346d42d5e3a648f412eaed7ca5bfd314f412c37639fd61b347a5f96c964f3ee3b14c4b7fb4790c1287)
(br 123
(pk 6 15 0x7fd23f9b0e355ff96f72fd421fccb092adacbf053d8b731fd2878f993e5e4b1cdf4bef70092c7f8e8f)
(br 146
(pk 8 31 0x26c2f4e3da08bf990c024b2babe8f91315ca5143fcf987489889bff359ced62bc794ff49b398be3812623f9f82e9f6388fc61671b9be92c721e355c62f63abe44d3eb5f3b19cd3c2ab89b522e330e12c0c254493c9662571fa7d5f1ed6b0e51f9a66b988fa6dcff1fe2e2fe96068d1ea3c1672981d5488cb0c5e4f7d04dee0a4353022f6d2c2504aae25d7c39fa1de335e0b3e9ec13009e211b113ec6cd048ef989ea7df)
(br 161
(pk 7 26 0x259d5f6170595c0e8dbb056337e402afa340f18efbefe9357d3b341277d4c1304b7fa261fdf2b940d1b6696e2ea7aa24fe94d55a50c576397e01219dea7690941319b3416175b14caabbe229c256e695d0e41603fde62e8461dacd7d82da412e60edefb1)
(br 164
(pk 7 25 0xa7ab36c5692ac109094d24301f953e44d7c1d07c0caa8a19ad8131e4da583b56dcaa070ef8bb2a9ec475bfd2980a7f25b748a712d8278c437d53b34ba57731166c4b1c9cedc4bc3e198efec7b310912da42529531d90cb6972e8cf1f7c78b8c15ba6fbeb4f34fabe5b315b94c8a29a7d8c3a9c6fa3f21cf8c8cc14ec06d3e2b)
(pk 9 28 0x24ce84508a97df17626d6b193ccbf856910ba6ea828c88ae26065e66bbf6e2bafc7b6acf8fa960e2fc4a606072269f027beff3037121e5ebb5f79a2466689ba7606e3025779a258a452584561fbd1cdd03e5989fecb0381b22b1e7c3ac7b711dca8f15c9b6ea0a581fe8baa77f9793c3f10ffa9f1785ff652629614bef8894f17d432b90fa73de3b44b3c53e76dc8252021747e1c98b15cfdefb2ba9d1236587761822fbe4c7f04c02fb04a756ecd0ef33af312b977033ec8b5fcff4130362fd8494e1d8782df6d161b07708c13668ea52628db98240263b978fbe1d442bc2e9691410584a27a3fd1742e0176c74eed175dfb19ef4d82d120108c2e7e1fb13135702c2e1195e9c470fd050f98aaba125393e9609009891c14ae0b31f0c9f71e38add872fafe3ef97b2c2f3d1c715fb4e2ff47934ef85ce3577dc367d9b04b74ff7b6a8e38ad40c4fd1039c671e381d76940e9c2e8b9881f6681c9f597677edcdf15cba47f7c14e51df776e78a69be6d46a5e4c64f15fbdd6c4491245b5d52260ac14d132f77b4da7dc7c438f26f031edf4bf29a7cd3633fc4a47db8bc0f5f))))))
(br 159
(pk 9 27 0x8e5a52f785e74c70d16990e84b0cca2afd2da362f08c13009ca553bc16a487a381fd1e7d2677a0b1df55ecba0748948b9dffb1773477fedb802456231d7caddc652e8f915f6520881d6e87ad3100f24a70b0473fbde833e8fa458e7177df4e912ae0116f361222604d3ae96eb48fbde4147313ead8af9bb37c3aca6d48fa81cf908dba8d4ba7d6b2d9cc0e5d1d4f944c0277caf9a4346c09baf37c070ac2e855a3b8ac3a8ad8d08879f62d52752610e862463e6011c5ca5bfbd36c72d8ef0b3127d42c77e4dffa3bc31d0e68129b63be96cbf03d0f009745cfa5e870528e457da74927ccc0f11d2cc4e6164dad298164492e9fbe73b70bd5f5705e456b08fcca6e518b7c76aa8d7abc4b61723abe971d4476fa6c3d78a5d369f8fbdeb595f345701034ec169b06547e6a7196fe746ffd194bc935a628721)
(br 123
(br 180
(pk 6 20 0x638840dabf123b653dec52d787e39086ddba6f632b7c3af93ffde23e4233368723f61b752fd6b0acf9fff6697d61804df1096becb64b2f96e2e7353b2317d13968f)
(pk 9 24 0x1ca3b3da0d1d1903fe97e1fcbf9b5d0b8f76eff1756e715396d50de849bcd05847dfe9258cf796099fe5f32d1ca17fc4b1c1a26e24e96b21dbd50cb42ff5af0c4d8e53fed4ee49650e913a138936ab77287c47a4dff875360d8d94f8e8ee0e49955969ba70feba8d9d78be0d757fc7fa90b9de7131646d788eaae53fc3dbfccb54e8754e6329c74ca72e38a7dd86ec6e8e85976154946de2c71e9caf7b0cdc3a2dd435fc009fe6ea9551d8e21ff9866e658a942430ecd82e37f9c6596eca8fd547763956242f5f3443e4f53ef58d8cae2b582b74e527f0c728e53a1a1d1508f3ef547717fde7bebe4f82f2c0c687f69f294d8671dfe4dc7c7fe3c49f68f54aa2fb0dbff7983343d3b90c3f5d1d11397362b24304c654ff839658ed08022ec332d9a0f10d4eedbfc661c81f9261bc7e64b07b49e6332f82c24aa2c6745f194900bfcfb126f90d961df757c1269194240e9f10ffc9e5a01059e3120ec8e381a0944d7526c721d03ca5376e5ba24125f0befffb579988d6c521))
(br 119
(br 163
(pk 7 18 0x35fbe3ad212cd329c5f53e2fe6570763ac34f9e8bfdf227bcdcdf0518aedf48fee3ef5c8efa3ac52be59ae49a6c8b96efd7c931278a5532ecc537057d95c3b9a4ba9f29dd548e571d9f9253)
(br 179
(pk 8 21 0x91fb291ec165a0f69baa822e9f228894b7d9f82ec7b18132b90f2f1d487eb90f9f3bcd5f636696c9f8289194f7cd7370fc8ed28277bbec7048dd6b8acb189321b2b85d15f7f4075ffd974a1f58c251e8ea6067b63a2477a09d08dee8adf515e374f8bf98fb3bd1df99758a2f4f9f695edd62bdd6b478bd3eae26f9f7d1599a8796c23478bcca5a5d456417dcfa381289c71697eb5bbefb26cfcb68a052958d12294b4777b96a19cc2e910543ce76333484b45b1599a8fbf86af3f452efd23c794dfc422fa73430ba096c1263f7c8a292117c6e77f34c707df66fe0b570fe43eab5c3feaf21ae9a5816bf1abc5cae21b07704ae9bd52ea077d7b96d542335c7b55327e10f0be68e0b9156c9)
(pk 8 27 0x2843fd77d2fc119be210594d81a1e430fec71723a2b737da93294f3cb39eba77456450587eaec7040fec831e6bb99c464df329f6e633cb4ee11a2b03d1c61d746d0e4a64326a774563dd0849cc3df7bc51e9b7d44914a68ae44e65e6397ea936f79b9ef2fc5fabc1ffbcdf17b2df58e2fb578844766ad8de487d96f2cca17414c444bc4d0f12c40d86524b992368e239972e4224d6fd4c0c42e6230ce2b084bd8f57dc2f7d490a052bb990d0f5a1a55f353ba2b77c6e668be588aa81e5381981ac448f0f26cdcf7c569f1782f9882e7a48eba25fdbe955a514a66baa8654c924850ddcd690ff73a5ac0eeb4a52ca768093acbe692056b661e4687bdc8625)))
(br 97
(pk 5 20 0x1c4dc92ec9a9737d3bbfd965b29897fa76fbefb732495e277d5d74cdb00b3412d2c3)
(br 163
(pk 8 19 0x35cefd22b0c64ef92fcd159ca7d9f1fdd865bf96846099de7d9f370dd6c8ac6b92eff34ba4574c8a4883c7fd212eb3e65f68296c7f08c64130d1272e2b3ca728bcefa6fde4ddbbb2dfa07846c3aa218dd341d76aa9708def2695ffcfafb7f9df03cdd4c3701668248ac457eee67d97816bb8348ffbc12b95d87409fb228293f2c2bdac74cc096b8edba771745d1d9de6b59be8acdc0480b14660b0b2729f6ae9f3c4e9be37ebe04e586f252ffe2ba77cd47)
(pk 8 25 0x69bae92d1582d542e329874482237769dd0f2910896ae1bc912d894c5f9cca165aa5714ff9f2aee1fd687f39b28515e3c0d4910da92be9de824b03d919b887f38ac524f47bd52fee6930eaa1587b04b13a94be8f9cc40e879de7f8b968ae164f027ecca0088736cb3bc9efb0ba082c44f6e4bde1d4248eeb798891de69b7d914f621e5b240e47abdb8cddfd54aaff3af1727887f6728af2c98a581aff10c24c381b0bd94d7857019f0860336cd31495d3987f0f79ae8767c5d44ce72cbfd9a5f9b90f1d7cabb4234787f00aa8b96b57394ef0fe1504879defa574108c9f01e606fb8d2fb24ef788bd361fd2c0d97722a793e0af15d08fd73a849cd89ccde2b76afa3bbec7)))))))
(br 165
(br 179
(br 180
(pk 8 25 0x13fb2818f61d4b8fa380a9fecded3d311ed61fe3cf127bea39d7836fb52b2fbe0be3a24662c0c1ab910ff50cb54bb7d47a8abdbfbf27453963d314d9a3d8eb91fc911e9b475adbfa4bf223acf0b1cebd72870fc8e43455e43ae8cb472921d6c0f4ecca1f552ee87a940f967040463e3d43d1eddd8185cc5df613aa4b6c77d211d6a5f4531e6229c2e625dc88eba23f7d5c1723c56479de92e6efa1e5245ad617619c5f973293da2b6391f15554b8fc9e232e4476fe7ac7dcc4668dac3dae9f7ec47c37bcb5d99d6e2aa287ce87ffc8fb50f846aa430bcb847efa0a3ec72ebedf917446fa174f087e3c4f8ae9ce623a7adcba49759ec1a8f51)
(br 187
(pk 8 25 0x12596290f4c9e8fd99254411ab81127966ae11c11cd47da1ec564925976a8995eac36b65993e84f78684f9249ef943ef5f1023613697e09ae47e175bc928885cc1cf52eec25b41fb16df6ba8e7b5dbc700465332665823517bdc4238a53c1303eb949b36149b7f7d2da1c32bc566f561b3680f2e8eef953dabca1f38b1c131e9b7f4981f3a1484d2ef54750fa2af1e9b0beae99135fc2ea52090f725d24ada2b28a4c7e11b1dbfc798e921737f4758895c474f24ce4474337f510ca0fd24d2411bd7b67e08c8461bdfddf7d11c84c3667ec278bcb8b611dc972ba61ed6d92be91dfaceda6c16e61763a79f29908f97787a39d143e43b3025448749a9a7)
(pk 8 27 0x1efb33afc8d158354eba69343c3f21bbc11b9477b2592395847eb6022a55c1fe464344954a9348b0a6c758e72ae995d74c8c6593f623b0bed964b7bd8e5739454a22da7208a1e72b7857156fe6f5d3394b6c0d159454f724562e23ee67a0390f87bbb83bbb61e81d952c924fd9652dac0772972a2c32dd6b1fb09496b50f8ea8ac729b8cb88518263aef7c16d14566e49a181cbbbde1b8a9c4753bc2e49b90fcf4c3f2e9ded96f790c2e1ba895d1c77d6fec5d32a3efc8bbf69110877fdabb0a2b28b1d276b0ebd94eb2eb956b47747d2ea32ef83e623a1f90c0f8dca2ed837dfc75934e75a1c59a9c6e7e650fe494e870592694a23a17315223a5d1f190abac497285df6f132b7a7e2fd)))
(br 146
(pk 8 28 0x2381317c166ae49e44d36b5a7682b7d0036fbc56b08df6b97593eacba1e5b3af1bd4476e09de0996fd4cb199200c96a61d6a6a803323ab306c98f565370bdea876182ec510fbbecd479951212eb37f415acca0793c2347197abc44484f6ea8f675fd06547c25ef22a92da0be92fd6cd53114f4650a29bacbceb219d0a47e1724d9415acc47b908de20bfa8f476a82a58a6ef024fa0925befd4faa50e5ad54a78623d868fad6f17bfe90e4326acc645f24e68f37a7)
(br 158
(pk 7 20 0x59b28ca79069cf1af8cc32b65bced606710692cef0974f78a49269fe934faa7a2f78468ac66a537bc4533ae66553a383455494a70c8a8567dc31847acb4ba3dbc6f32c352538a9398542624f3315c91cba3287)
(pk 9 29 0x21d503d5036b31d591846f57e757d9a628d9542ea60368ab23f2696c8fc30da11c7954a42e29a0d3a48f6e86d6ecd2f2c9934c4ecda28d8e9924cedd55f8a729df355c41a23e44c7e437d974bca5ac1e4c9ab3669f28c935666f90e36535cbd5abdf9652a84c12e1b542271b65394a7c30badc1c654d19196cc7cb89be1674f54a423f129e3df475065c5038595acbaf161acd1e834e539d1d7d43ba20a8e14e29477d27f35bb3572c23354070182a3cb6d143865820b2badc120c9c55c9e9b1d7268f4522675e513d6cd492e251444f93c0c3f0d09eba55527128a5853df2f10f0185675a4d667d3bf24236285d269e2a37aa8aa0f36490bfd23e2a1f9999449b29be8ee165ef1bf3655820acaa2a4bb8acda232556f05e67326c960af5288071f2f097cc630b9c46f652ebea3d3c4910d4a4c9f54452f7d13c031ff587eba7d5739befd8f97ded10569300c0e320a157e72e9d78a2f09581cd9ed77f7e9c00ca2cd05a97d27855db239dfb70ba99cdf69b087f28716519b33ae4c479244c4711ae6a8cbf40b5d4796d6e87cb))))
(br 170
(br 90
(br 151
(pk 7 22 0x1580371bfac0c5706b0377f14827eec09cd3681bf9c835ff6a9070563f57c8d81e4ca26fb34bafce9736fa8c0ddfe476533e2388f05266f9a6d23a3b238d6faa50cfb1a2f2aa99f29bccff394cae0b0b975ef5acbf5284a0934c1a119c45e0ad9a3306ff47f7317fd97c730719478bc2e87)
(br 123
(pk 8 23 0x7d3e97c7f19799663af792d1ea4ab362e969b91229ebc5aa767781f1f97402b969369beb39f6ee17d258a8f2e8dc462d0ca7b074902e3c847102baa46c17feea9cd7eb437891767ca4aa9b4fe959b7726a185f4fa3ca4123fb349a924708c0389853d63f492e8247f1ec55f6f3626375980e37f79db78f95d8bff904be6474881ea54d94a4d51120e1d3dacc17ac3b1e7590f146e6611eaad93eaa2a2f)
(pk 9 28 0x59c14f975baca71334ba9f8f2ba5c02afad1756c5df78bada4b2691a145a0aa6b5806ad002de0e5324eb80f5f0eacfde03c59037449cb456d745dc0cfb4b35ccdba0a71669b8c53703f7c374f8e23aca8f2595ddf523580d97229c51eefdc8bc2e9943b65cd5a6d2993572b5bbf541237d6629cd28bf25b42bc1596b0f882a64874343edbe5cdcaa963d5bdf282b36a3c641a4b0e5bfa346e9b8793e146f537d008bc9fd7082c8d378a6bfbd67f297ee6dd3894944654b81dba51389745287a58475462707e8bc6506cf83735ae5f50af2fdd79f652371464ad8a48389b49df2f68bea1e5d2d08cebd0af2db5c0751eb768e0085d9f555a25fd8b7ac37efad62afb6495c5732a4848cba4373033bae25cdda4ecebc46239beb6490bbd6b415f9106a8b24d59a5c6b04c98e754daf7828bcaeb304bbe7ca6fabe6d236cc7eaa2f5c81ed2c0c2558cb691973315)))
(br 163
(pk 7 23 0x14c8afbdb370b0b2732f6296c8ffbc8794e7f4536e4896bb9af5f08b0feb1ae6e12737591e6cfa92048778ef47337cb4e431ac2f76d77de66d9d6b6140914fd70f1b82c45d235fd8961ee4baf3466d3ab8fa9c82f5c88042c689e635b3416377d62bbdf60943843843b2bed3d9a9b417bd1fe6498496c8afa2e6690e4f7dad63775ad)
(br 105
(pk 8 32 0x225db03cef13c7244b7a3c6f371ec7fcc6e079de61d8a1cb7f09468d74ff33133224bceb2136c3f45348dd1e12abf98703cef311f9b62122fd1d8b96c0b828e3793d7463f6b902734eb9301fa282accd7988244b520fd17b6ec3f6f0de0896d4998a692a3866ba194de091b9366befbe07ed7765b47669bf88df693570dcbe12fbe76d484212f3334a4cd7266bbc45699cc5cefa0be9af572e4efece652163b6fe5758c2e0b7319b131de6a34cd6f2f9d6cfc027e9bb37a70861cbf2dfd2655f51b8ec24476f095f443cd9a5d2dbec5f4383ff59742ecd21dfe3732ad)
(br 95
(br 158
(pk 5 15 0x87448cc4b4a2979f0873e8f389d04be9bd5f30301b14a645)
(br 118
(pk 7 26 0x1ccfa63e66c8ad23d312ecc230947027ed15e024651b7b51dcee9c7714ae4ff94046fbf94e2657b52bc9ecdaa3b5d4095ca0e060f4d66ec7576a4f5794a32d2c5228861363314d7acc16de2f2c73e3b1be9c5efb0cd5dae2691cf9cb3930874f1dfac45284c3915f66f27d558caaa7eb2ac5788b3e759780c3a9f53897d6253e50fc06a6228b36feb47729fd)
(pk 9 36 0x874d90c2e6d96c7e4b0d7ac6ff9be7125b6babd987489952c948c47174e425379b60b00c0b5a3d9fc1d478262b90fe894f66825fb4791436ca18937a3bbed1c0f6067a95d55fda4e2b5a44ca0781f62647f5e9d0f29d0c4d9cabeab490f69331fa380ec0c0641964825d3aa01d8cd78911dc43fb4e233ea434bb5c0f9ec3a25e67791f12d95668f7f85923ce3ef508876323f145c0ba3a6d147fcd9b6e4698973cd31058494c477148ecc5e22bedcc9b3fa72d87e6444d3b287e0f3f802d79661fd1cb68f1988baa72ef26cb6935ac8a7b09b17accca8e3f57b3f937f611966de8f43989f6ae194988aafe0143ce2431ce9d1d1e4af5766887819cfecdf541443257a3a263d9d7904e84a5b14ff6ca53b49bd6b3288e8619b347a1c19d392e8d9bcfc0f311edf7ae1208b4e7efb53074873fadeb0716575a5c97cd36572284d8f81d2bcb6ff157ae25db05963177d82e2f9c94ea66d9d78ab91ac35ab9fc1fd5e3c7b56303cdb4482c65174d9d68a573dae20be286547b9aa17fef00c74da4d3fd6c166f4990e3f759b67789bcc17ecc455f943da4defc0d665b29cd35dab323915bd9a1ff58282cc4caa6127feb908ae75bec1635b2fd)))
(pk 9 26 0x14e03007cc123f1f6e78180705f69cb343f3d8db5b0ff445169c508fadf286e27ae94496cd0d0fc243d909125d626cd1935bb0d3d668fd8e8067d76be51ac1a219307401acfac5f4ea4a212596e340bd4f3e11bfd2633ccb601824428720821d1ddf0950c9a1fc065d66a0ac66d8873f0096c8b3e161d7369801a782d1ac4a72466c6b31179a60166a0ab9045e5f0c64d4c23a7b3447212288eae8f8b6ca23fca732bff67f91445af8d6b181c7f2132a4491d7026246821bc062535dd8bd3e4fa727ca674499d8bd6341692595497cc9fcd1155e9c73503d71ddc9a4be012e988034fc0c457300b343923ad00b436526c2433632d1fbfd0e2e7f93d1e6521ceb1adfe5d382af9dfd2d5e0d25994021d80c028e6275a1c0190e826e4dbbeb600d2bd5c0d17bfd6632a5094965f77ae4b457aa06b7fd)))))
(br 175
(br 105
(br 146
(pk 8 19 0x53ae7d6bc16385ceb21e0acd6f4f03e27a1c53268d1d6c277f5f6d72fcbe1b51d26c4c5f333b8b63bb62fbebbe058277d141245abbec2ef7b34cd43d38047f245a953a3c1ab3619449e8e934b240c07efefb293e49e377bc2ecd21c7682d7b75a34bb7bd9a3b22f98d6f7d395c53c9849eb849f822d3a8ae838e39b2be489ef988ec7a45990cb3e452bbf20938bbe6f613940eebc0f52bdea4521fe3e36e1d7e3)
(br 161
(pk 6 19 0xa72af5c59da082d840db1d2ea8db14ef3699312ebe8db55438438940fcc699bc77c1613119f7cefe9)
(br 173
(pk 8 23 0x3227d0c09bb6fe173be2afba71862d685bfff281e1f73ea52db5df47d84c42efa65d03c96f78cc8693469e8b5b62d77edc3d39415e35bfd174ff87e1a3c5b54c2152dd243e7fdb165a4f8ac66fb27dbd9d68eea48ae774af323576698adc9f19370bf772dc7f2279bb68d618295c67be1e848ec5e50346a9586cd4ee77c9f15bec646ffe0a987c255618cc793e09bdaf150a94145e8dbf261cfc8a82ab4f7c68db494ab1e32373c7fc332962f947)
(pk 9 28 0x5521ed2c3ea3ac2ad2abbff65d2aa7be954b51ced84a6db7f66bed2632f18cb0a1c8b498e2150cc4f942e7317a7fb48a0980e8fa3fadf65d01d1eb40b09377ff615995d1c1707c8ad89bf21281f04b0b1f49bfdb8a472a3ace08eb8b3121ca42ec70595db63dbf63d59a081d6f1dcff2ba2b4f81cdb63adcf2915bad05f959940d6e57fa11d48a411281bf2fb41a77d6911df7088eba04da5819e511d7fdf11ec25d226ff47c2e7b7991f3e7b7be9e0a88e9e4331fb499cf1c0f9cc125a6d82d6ec577c5ba58efa23e1526468b0775524d6b77395dbe32dcc2a50e02d1e8eeb23ba9668242ec0d26c77dbbedddf69c3d359a3cd2292d10323d5539f4c0ef13967ccbfbed554a512f0bc43cfb7562bf2ebca71709b2821d491675077e33be8acca0993e7d4a93606224b3f66036e24fff9054e43b0a9581a4c9e0e4129c54799767d3ebb03ea7228a77625199894b491b1536d2623fd8258e2fcf583df66878b7854963349976364fbb7a8ffcc76fea1c41776e415bad0b6090d1e32b32e9b6fb6176d6ed2f58d37))))
(br 90
(br 161
(pk 7 18 0xf6b0926034114d2c2e3a95c647da99166e1bbb02a47ad680e7b0dccc823a9f206cdad22f34c7b19909d7cc5d17e39f6120dc1b2ee6d63e688fc72ec785dccdf036c29b7bc7cb35c6ab0ca13d8e6e26e0a3ae3dccbcfaaa7a628bcca1ca71e3d0505b3585ccef34c7f056a52fc5e3a8cce3df)
(br 173
(pk 7 23 0xdd5da42efb2ef8a1752818b487d61291f8182e52aa1247b4c197dc7bbe524785fa4faf28a78c557ca4dd6da3c67cae2a6eaa677c50fbb1b9795769b45ee38d8b46f9a479d6b7771ea2d2f0557555f22d30f1ecdc26129c7)
(pk 9 25 0x8e1343ad4dbea34ae823c6351efa092990e14da13e1569c4cb1cd2abdf00e0929856146ca06ef9c58a32f69bec755971945b1e4390c124983bebbe2d7185639b5f27d01da45743524380c4bb79759a46d3e22d0c9719aeb0c076538a3c340df110df4bba99e2177ee5c4a2ed8d69f7be417a80c2d53169968bbf81832b50e6e3281d858e372936905d79a3d92e826543ca5d61743048aab5bc9b699de25bd749864c5ac237fa290199a53819f6934db08dda063db1437fafd049ded28710ef53d7de019b412c7e32102cc9b0b0d66d138bbe62a7da24552532a2d1c8715398228e57369941dc5772bec039ff98ae473588e8621afd487f15272ba516fe617785c08bac77c0661d8e00fac9f650a8d603c7731375a3c12194ba48339fa25fda50e23a6f343977f1971826892a3bb15a45d759fc6521d2fe8579d6a24fc78bc39574a2d28e75afc9ce166ad0fe6fe6ffd64717a3cbbad0495c43e11bbf24fe69df163ed1cba7cad141dfc636697e8ee287c2483df0a50c063ec078ec2394975a7a6287deba48269ef81cbf477de51480382a2ea5e54ba975f487477933be457a934b299a42570b9a7ed84c78f2e9eddfc8747707eabb)))
(br 95
(br 146
(pk 8 26 0x8a5d38afd6fc8c82d84eb472244a6225bae09d682effca2388e5fa064af5a34f59e9bb0069e29c1337c2ec24f498ef57989685f4a71c0c2fb32cd1cabf2cb8966e448cab67c47c7ad03228873e5dbfe8ec7d73ded73dee23880d12128cbd69fcd0838e57eb6ba7cca373177dfef7a6c1675adfa75b78ef279db0ff13cd9a733d885d6955584c5d4dec505d8cc27d5a6f19b37ac436f9ba8117612870caefaa9ca7aed85da26f89b95e75c48ead79f61b7752896ebcd04955878476e2314e2ec75618cb45bbaa8380e04e7fde6fe3)
(br 158
(pk 6 23 0x35d4e434f88fcc268f611afcd58c7be7c06932d36c4bfb03ccbe253d579df6f26d070311cf66bb096a9803c714c45c3f4c5299efa70929c86d223cdb1cdb2fc12cd629ca87)
(br 171
(pk 0 0 0x0)
(br 164
(pk 8 23 0x21fd5a2c73b63cba4c59a610195ca4bfe30e1b01f8caec33684c14eb04d84e5051e98eaecff711f50e717fbc4a69b2bb0826649fd7499f2cb809aaa7d1ecc3273049a6456162b5cae63c11dbe6b1a1963eb3fd884ca6fa1ff2bc592b9e5ef83e6ab096988c9b42643813606037d55794ca31e2d77c57cd63a776d864b44fc2c74da4d2e0195c1e77c0307fc2ec873110df4ef6943dd6be734c2521e9c95e96532d1e5fb)
(pk 9 28 0x5662516176d6af7af4ed525053bf9a7fcee5358c9e627dc988eff66f30ae7f77d055920fdf59f61ef7f8ceb66e39552784f117e7bf285e7de9fc95997197d0c3be5feb42afbc151cc5f581bad591f7d716c703c663c09334ca9336e130c781c3d3438479b4f3342ce30b8cb153e2f6b81c16455390f8e5a46fb432258f16aaf1ec43fd11d3e1c51ffd6322595f43fa24864d90ffdf4128712f34ace39c78417565a29111d94165ab1b1d9a3d303ec293aa44a454e32c2d729d2d8e23b2a0bea787f1ff4e12fa7796fd847650492d8f17cc04a3b1065c2fad70952e9b2bdda0afb7b4ca8b0947a66f71f6f288f855fcd03fb340f752b8cb2bd4a5e599d4e21fc431656697319f05f59c705962a7cc5f4c80716489849a21677727d2ea01a1e62fa5ac31e6132e6f59b612c2ffbff2798808cda3897a0611f40fac3bc9f368265cd11caf2bc4573ed85e5838415d2c26cd6135e33c678803c3f4329d3606623db9beb0858aa8e0b8fefbb)))))
(pk 9 29 0x456687fcf968251d9afb13e7b28b1c113bd3e116bb7749b7f1ec4bd24f9d7998f044732bed6865e79aeccd36cef4e23beccc2d8bfa0c995daea44d30cd15b11a51cc4a7fa0322d4c1c8cb7f3bd6331f8d898bd0e12e5a8afde62766987207d9afa8233ae4dbe854da01a5e4ca7847643be9c587df6c74f88e864536d3b94cd34f168b48704a578f68d5754b4bb352269914ba624f29be9f4b708879dc32fa8af1c5a095722b2bb494c8736da2074792d840611cca12d3ac6c25a6611e3dbbbda7ceb8ca3b3194df706844b0248b4ba73ed0e7d9dca62782784c2fb095687715b6d9a6f692f84f4503496cd37b8daf846b3bcda01b49895d1e19849a626cda9f48969899435c64b4795fe9f71c209ff8cae7c824f79c7fc8b65379f69f32ad0264471cd0263c8f02596eda721))))
(br 210
(pk 6 26 0xff4eca7ac917c849e9b4b88e032bad65d77d15a9c5f36911279c42fb953ba94a2f55ad55ed281c929a3ed14fa5c4f019963c1b8be4f92154215)
(br 180
(br 105
(pk 9 28 0x8ac8fb0dffa3f5cbf268c8059f1527b0d915869c51e32054667d1b4d45fc458ab4b68b446457ea6be1944a775e53a935d88cae343acd5478d397c5d17f84fb71ce4c54e0bab88bd67ff30d6a77375908b4a5471d1f479f7fef7acc2e4f15e3bbdae68adea9755bb09d62afa027c7a4210273eb58d6b77db0bde7dff913cc5b1dcdd7dab915a3bacdea5747aed8f9cc96edadc3f9ed4a39f4a5a5858ec62c2122f0842ebcba8732fe217bc7d21dd4beef8233fd4af10271f6066d6523f15e5ba1cb5ef186ffc9e47c8cc8cbe6462fee823513bfed71d529d1dc137d18fb5851f22b22bc8c9f8f1e512dedefadceb06c62a061712d5dba7f8570a389e5b43955e37bf6b74875a21efa79190e72addccbf28a3cb484f698ae84b08f2346c7a6c336b088f159ff8996ca7f6b7447b339a9288574721dcddf36a1be9f9fe212f8b21154ac66244ab994a5c723e2ab3288ae2e22fd9f5f9c25d2dd8568fa2e12b4b097457fc96c562f985f486f51ec2e9f2d43dcbb)
(br 100
(pk 8 28 0x22bf7f193efb1537b3680de35b9b25a38ca0fb037facddb9f0c6e36ea2b00cd78fe11aba44fb8e16d2d8915c11691580d749fe63fd15ab2c4c035cbe974c58e966b76456458a98a451efb63973fea7330e39c9981f417f9c6b5f20caee7d4ef79f2319de6d12f98cd1eff34c8bfa456030cd894d8e91b1853ffbda6b195c96c7efa625a8f8063bb194d1ec75231c54a447ff12d8ee3765300f091e47b701ab1bb6397464a581a9cac80d3c00e9d1597ca708a9158dcd87c58e714f988f6ec01a7b0c4dacc63764f489f262e60134d870313eec34ff3fe9d875f1163cbb75c21d8d8594aaa62db71955f6122b1f8c84610d194ac8cb848e1cffadd229f6e813b338bda6e97d4efb7687)
(br 107
(pk 4 13 0x2763ffe6b947b88b0a45f662ed6eeb)
(pk 9 31 0x3af3fa39365651c06e37d32c7c3288ed632b0a79d73e3afbd33176af9ea329149edd5f5ed311ad72edba094dd406e343ca64f52e1196f6b7047eb8fa2cca4348b795babea95db5b91f9f5ca1c6130f18f6c0d16faa776655babeb192d3e53511447bd87ad38a3671f3f9346b45bb711312bf30ed666519f5b0be87f43b0cc2a2538f16609806acbb5b94e8743c2371ae4c49ec38e2948e733c486d7734da38f6b1a246c0d4a2c82cb9c3cb3b9297e96b2bb0807c61ff4472d57633ef90443517c853bc7be53e388ff1acf0bb3e48757fde009b08f4f0d95ca2891886da3e21188f591e94e07d40c397c53c3f3234ff332a2d0ec30974e8961c0cc40191fec098064389401a24c4967b10ff5dabffe1d6557d9a39ffdf5c96b5678c23d65df4b1d74ff459d640647fdaed565c478277995866d2188fccebfb6380dbadcdf6f7aabd0f4df7d6309512331dfec2876ea75b234bbfe2c4726e2dd79fe8975bbe7b1ffdf35801ff3af75a3dbca87bbe82452be0677d05f772599af6215fc545d8a3f4a64f0fe1f9d612c4b9bebb76d5d46b23e8a3e5af57def3ad7e22bb7633ad5f27e398afb6539a1c7ccfd38ec774e4d2190e65554ff18f1ffd721))))
(pk 9 31 0x2d8b108133bfef2eadf5cc92adaabceb77c1566172e95d84c3b5fe93e233e947f24f93c86c51879235bc119734c46e21843a4c572477ef94586b75227c75d722d72a44daaf3da231377f19395f5666d7a81d54fc72aa8b7374cccb166bcbaef81e15ccd495ea76113655b841fa3fe5630739a1fc98ed3c7c95d0c4f4d1ca6e0cd051d48aab4a7483726a18fc5dfca0b499544c75d8e6d1ba47c227f7d3b9df8ac3f3230eca2927be4322e9bff8842578ebf4dd8fd66079f25deb16ca46dc2aefce7bebe29aa0a63f4185f2cafad3aec7219449a0a5b4ba9ea6e6d558d6f31cc20bd621dca2b7e4bacd311f6ae92c6abdf2f88afde4f4fa3a72c52bbb0265b423b323efde7dbb1758c8b12a4caab64166f7caa43e082caea4e277c6425f7ddff88eef2088fae0f1dbdada8d3ecabae5f05d8a50eff86194af6b0a2b9b415df668cdbc44b28cbbef79bc17e845a58ee259aedb1cae8db581e3209199bc847bd8e65357cee5a5777c7249aaefe481fd9af899b4aaf4d2d828c349ebaa8268ee07b353b8ce1e52213f3be766f4e5b864cb841287))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1.result
