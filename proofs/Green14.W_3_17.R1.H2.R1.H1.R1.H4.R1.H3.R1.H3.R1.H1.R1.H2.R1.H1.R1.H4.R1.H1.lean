import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1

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

private def cellTable : Nat := 0x4001a2001b10003a800794003a0ebbac761d53b2ea1da74e0019d0007f3a2e81d273e000c10005139ae61ce72e00139000cc392e44002a4e3b8d000b980018c000a0e1b85001008008140041cdfb7d0000e37ade1c06ee0004a6e9b98006a1b86dce0b6d000cb36ada1c46cce2b64729b18005940029cd7b5d00062800319ac6acd6b550005d8001a40006a00038699a58000c4003b8d1b44691a134ed04000ca000426799d8006319c66ccfb346a1998004ec0007a002070000d32aca4003fcc9b25000fa322c819663e001f3000f831ac64003b4c5b14639898006ec00384c3b0c621858006298460ccbb0466181352c01b05fe00131000482fabe4000f20006c5e9792f6bc400162001a5000392eaba1765ccbbae500066800619705be00183000168000a96c5ae001e85a9698003516859e001cc599658005c16458cb6ac45b9612e2b04002ba00067000302baae4000ecadab4579598005340034e0019a559552aeaa15854e000ad000502a2a840033e001c7000e729aa640035ca5a94539498002994851ca7a8c549452bea217e50e0008f000fb80005c00026000ec4f93d8008993c4ec9fa7500110800019384de002164d9352729a400452000204c9312669840003e000004b92d8008212c4ac97a54501298001792849e001c8499252829240012491a45000748005692047c90a3d000ba8002a11c46e000a5000d08000fc00082001ef000f522a8a11644c8ba25000e52228840037887a1c4610d2328611a42c8ea150005a8002790841e000c90004b20a8210640e001b300041202804001387f9fd0006d1fa7e1023ec849f50007d8003d8f83de0014b000f680084400416000143c8f1800088f03bc799dc3d0ed800748ec3ae00029000198008540043a0000e398e580003400004719c4390e11ce700e837c749bd000e21ba6e0ea36e001a2368d91ea6c0f635e00117000bc1aa6a40031e001d50002d8000d8d033c6899d000db19a6640036a001be328c9196640d231c6998c358c58002dc001c2000be308c1186604000fa0013c2f8bd8004b8bc2ee001662e8b917e5c0c42dc7c96c508b580033c0023200055000f1800760b02bc5895c2c8ad800388ac2ac59955000c9800448a829e0007b000d614a5240013451944298a1152504002c6000f9000a013a4e09e26e000b9000781324c40023e001350003512a4a09624c4b9242689113e48400216002230000211a4640007445915000178008088821c4490d0002710a42400098419050002c102404003703f8fc2387d800264002d83d8f41f079800604001183b8ed000690ea3a0781ce000cb000b480075c0041a001fc1b86d0de364003c0358d5000d50d23407019c388cd000458003706418e000b2188610ca3007217c478bd00043800704000b82d8b4170598003ac001082b8ac1605580037c002fa00148148510a62805413e001950002b8007ec0044a0022d0010d092244000102388c128458000984410c25885000fc082204000901f87c1303d09a1e4002fc1d875000b50721c400322001580d835800558340cc1b86413831800254003081785d000b7800114001f815855000388001f82809c1484c0b02505a1240027e000800882180011c00032001df0001203a0e01e06e001e60681903e0c4000a40b82d0009202a0a4001120006e048110260802003c1181d0005780039400154058140300980039c002ec0380c0200501a0203000c2e8042d001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x40030008100000000000000000000000000000000, 0x249601e00800002000000000000000000000000) :=
(br 118
(br 126
(br 112
(pk 9 30 0xd71e91c776b6d034ba8759d6696c575d660606b3a1b96d2eda6ba1b4c43699fb1a7c42462fd0944081cbbb2cf35419daa11608c3a04bca605a3aacd3cf0322d9a5e11cf9b565767b29e3053476355af9517d77367c8bcf49329150f57d545a7ec0b2b8e3c163d121dc5e04d5324b4d2120cec63b3543114b96dae1d1781df2b30ee6e3469d59427b238e2195b469272ac5230b678063c0fe664a6e9925b5462cfac85809eeda0b11c0d1b5f03809514c8e9623a8a6542e255a7d6c00a39dcc9f0d28b315096d1711cf7360aea8053e436af64d42513dc67675ba9ce5947cd12f48ba6c0c8c2d9e7a5e75c14c5bd9788e08d1b6681c3a7b1ec9b5d9881a9b5b15f54045451f317bf623a99c5cef94c0d8ab6b31e26494d4ab2ec5c263d8d72f45f6d160721aed9a023d122c8bd7c0e7b0843bebb1958da71acb60316c4be443da210840a6e1e8b53fce0c9f9ec1ddadedf62d499e9d77ec7e55424635c86ac6d9f0ca4d8e3f1d88e545aab03e314cbca18d05c780232f48d45a6f5393ac70308d0db5ba04c1f3d84a168d47f987ae7cdd1)
(br 102
(br 113
(pk 8 29 0x6ce6f10859b9dac6424bb90e6950e0c41f1568bd8ec139209daef86e6f0a63b349bc5592bfaaf22108ab4562639675b4f7748ea040553b5a4dce0c426278f88e19f908cd5210cf2c15020612270d9d7f565c0e08e9c6f94fce996d6d891f9ce0e0b8d12bb58c8573c76bf1ac8548deda523911c0fe4bffd9268982bbf126de72ff3c5812531fa9d874cb68e46a014721be1b034302c6419535d81b86cd2f)
(br 109
(pk 8 24 0x4da3df226cc86cccdb5f17379667619cef7ee7538e4667651c7be32ea2397f36f8bb4cbab1fec24f338176d95e79a612475b68868703c496661f3a5dac76da23b17478c5c62e8ec7c4e926c5f4cbf1527d5c63fb39136d5f3445ba72f9a7b5fb4323cb47bb9c32bf2d8771850d47e2105c5649d3b9c39d9d7702cd96c49fa7b443aea8167c599d6fcd1fda6419365e5386bdd599bcba97fa7a9dce8e09ce4fde8bc3c390adec26ee1450dcec7c9f4e93e7627d1d7c3da184f3234cefc8e1a7776c2bbb97c55b5a23234cefc763f3d81a59afa7d37538e5ce1ad1d321d05c325754192fc78d33990a35999bf69903415ce1b8afdf2daf)
(pk 9 27 0x3749b191d8181d8c6773a64630a05218f358763a90c332aacd37aa1d4ac0a49c64199bdb17cd9f1c68a2bcd38a224d9df293cae674268dbf036b035ce0c81b6ee911c84ba9c37c7c01bfd1156071817072374e3b4798f816fcb2486d09ac84c78ab8d1a62e0616b585aab39f1afafce747a38067cc60d03850c5d4a9d3fca2551c8fc5f88a34bab8f8ec472113e04297e0e11c8c717215f82e8afb03a072a8a485ad62da12f223b49c7c858f0854f920b4288437578d6257c516f17e227394b4f0391157d388fa20698b8ec8c61c5530e8e053711d4383e2fc6909b793e2717c193f1153b58241dc7cc3fc81a8fbf3b85f1451d32068c3551564c47213170abf03abc1911b86dce3587d26ba40e5d4a2390370e5fabdec84d5ebcd3e99502847dd69e64d381a3b16ed159ad6c2153a6c8d3b2f)))
(br 77
(br 111
(pk 8 28 0x258ec61417766eabd6cea16d35a6e6ea3832145b5e09cd0e467039accb5898acbc2ff3b6c6a61955f2210b0dd8d9d318907c0e659bdb609ba090ac6e4a4e884aa5f6c3a08ac0e21d9d30d9288c7aac0b824c8b6bcc369e932cf3c3bfc8338c5b2f86ed3c5a217c89c7e888bf362fe682d1c839d0b4be4661d48ae991a94986c98f2a856ced5813852a893b392a4e8f2be0c69e919ebd45b3a3126f6a716792c8ed3c476b28f8fcbec4252d330d42f92aa222303aaca9922beecafb5822188d1cbb2a67d5be45f210b4be638243358bc2a188b02886345f21858b5429b444fcdb2ec4a9a7)
(br 82
(pk 7 26 0x257dbaa738824ce3b32cda1f1ade6f63de9be4197c8cec94dca7d52f1c47b2f391626465266999d4e08be419433f2fe3c1f8b08e2d7c6750b156266b1ce336a4d1ebf2123cb44d238bcf614a1020746b34aacf)
(br 92
(pk 6 19 0x16729eab5dd8fb65b21977daf362b247e4b2fb5115a34676292d8c09e0fc9ad56a13daee3f2f02b0c7cc10923b279acf72d954439d5f88d11)
(br 105
(pk 8 29 0x5a16d50931f16a77259b94b0e7b69ef0f64f5debcbf211f87234fbf99b5077fdb9c721ba0a38d6c30af82727b3ba97ebe3f69885e1eaf593d4edb295dd87ab77c1debc3bedbbe2fbdc5db5df9fb9399108f7ea73c1cb0c5a4eaeebf10ac3652e4aba47ec3996167bb6c775f602aff5a9ce486bbf5517ed6525fb4d1a428f0b77cf788956bf070d77ecf738fc14761688aed749b39a77e8ef9230ab1781c46eea272871cbbe2888e9d2cda6799c6f89028347db92b0edb3ba86702af8b5749ec0b4ca43b2f1efccaa050b69a4c12d62f61aee8681cbf3fc72eec7a1)
(br 95
(pk 6 21 0x2bc48ac16be65b4c420a07bf011782e7fac4c4d390577e9f589829961bbbe394b6297f42048263b17f9285726d329d0df26b038b40556b650c69559e3f)
(br 81
(pk 6 22 0x8eaeda0f9638d3e24f938312fbf77e2385029c819c7233621346532da76a72f10d8e4bba45f8f16479687204c5ab03a34aacf)
(br 109
(pk 8 24 0x5dc6ce5e772ee56b65389798b74207aec140af7359775a9acce15e30ac822b2f09c74442b1ad7ccb7cb69ec2f5b108281433e38d6791096d346b3dcdeff3a5f6d55883135a4c321263e88bccf715b181ebb57a49e0a15e39c86596a7ccc57db51117d0d925fdac782bc74fb18674fdf82a3d2c63a71fb3bb4d8c7915b860af870d02e47cc3c98271dcec5bc713456f935e4fbf29e7f8e43747)
(pk 9 37 0x18e068b5a754cd98acd63765e0898eda9ae1966b61e64cd8781ba65d96d589b1e01abb2b848220c5fb15d598f8c083c95aab673dcc74b2cd1c29ac0aa56a70af8fe285663e2f4b12f6cc56b0ac378f7ed8cf756c7cf039dd577290ecbb0a6b53b4d268f7eca48e426d186930ca34f6b1236cc18b67108ac4d67adb191d98954289b1e6b32c3329f90befc4b109dcbfa1076b316a2f359be570a6dd3e79765626a396c2fdafd80dd9c5ad9908a34215ddc0f04d9f4c04acc282d0a76e761d8ebb77cdf05749074f2381c15c12d90b8f9accb50fc8163ca4bbe333efebc2f559348ec53dc24b65f604d748ac250620705e6da9c825563094aee356efaf84389cf5f9ac0562528600d82e72f378ed26d31dcd6d9ca5c7ccb2f86e49e0c5773dc564135b4d26a73dca4b64217df977a1478481c8f9d0725f11))))))))
(br 92
(pk 9 34 0xcf69edac5c1acf7667bed9ee0babd1dd3e064332c12752b2ff3c2be79ec17c962e1debcbf3179b944af5b25a843b0377ca16dd9b457e5e579bab53d98abd1e5df6ab6d8e4b6999ac42c9bb056b52bdb422af40d0626d659574ccb62aa5b1d425790b19ee645090f87865dfb3ac61b97543496a1c9e2cd32511d5a2f92b2a91ccb4359d5f9acf7bbc104e2837092305edb0e2d6f9bb8b7b4189ee0764f2ac111a6cdb4762a2204b5826c8315f04aca938662fa221d0829c10321aff3c80b04114d9ec71da7508f9aa9db60ba6e9929446fc2dc131777d115921166865fb6cf703b2791cab05ceb2520aa79bf2135ea9e98c472169a6414a26b50a7c5e7e02d92ea3f64f6aa641110c8216bd0d5dc82bfbb3dc7857851df2f63ec70624b034b6f0f2395f7e555dc06ff2158bc11faed8a5d8a1b2c5cb66b2ab45773dafc071842463178f8d19e93d1e6a8dc2421f0c772b95470cf20ba1a4b0dc86ad6bd2a9ac18e7b6c102bd896de2c99c8659f9039ac4bc66748c3f2f578098bb44f65594f23e22bbd593e53b6b9d8a13acca4bf62aee431c8a87aadb4f72b82afb4df21fc781b172848496bb67957aa3b944b646df25e4790f44473df3)
(br 100
(pk 0 0 0x0)
(br 84
(pk 7 27 0x2c64f72a8fc670f4bc428f9b05e47110bdec6bc617a1b70c9b0a6d47b0f64059eb258a8f9b4b8fd8cdd442e1a227b052b288b5ce388be0bd3cd62d6298a6768bce6daabf0150d7803e6cbec0dba11e8a9cf62f5f8b444159ee18ce02559f08c431ac705a65b58a17a712ab2442c7040e47)
(br 82
(pk 9 36 0x21b3c21bf6065e2f8ab1ad3233dc8dd3c2fcf02c791c134fd8d26f93e73db51a494df16edac36516ce47af02a3c565f648f4722123a9eeec846f69f0163c8e27cad9e4b11c2e466d91f54dd1251253c4b05eee328d8c5c32421697cf73581884db5dd757c5d3e24f3f0b73c16eceaf577571ee14bb9eed538d98dfda6daeeef8b4e2e5d69ebc2b1c819eecc59e09066ee9907d7916d99b428dd19af43fd9d8f1c0a5dc8e846d9f10c9a324b1ea84bc58c5cf633b278fc32088662f066bc4255168563d4727c0d432e8d47e895e88e86042b05647b306624671d46744ff27c84b4c0dbc06c5c6b15cf963fb16020881c47c60f499af192f093dd89c3f430f5ec2f666c5698d78d98b3c37a3822bea12a80eaa3d1a21bf5385a5c17057b5d2c604d1e0c5620f82212b69bcbf1905d991ff2d3629448f0cd082ff60c9082cbc0c7b072871cbf4dcb13af7c828e34e8f5082203aa31be4f66e8162e13818eeaf61c5f210c9451f1a0bd7e327a13e3f158858bb882b1a3c32d51e944e43dcf1662c0fd894b687506c50547b18b51a02cfbbf3)
(pk 7 25 0x20d790665988fcbe2d26855dc792fb0ae89a256553d88496cea22c931f998ec30adf95ec5c0782b688debd760b456c6724d649c4288457cf0282d0bb4ea869aa2b1db3efc08a0cc8b))))))))
(br 154
(br 156
(br 157
(pk 7 23 0x2b924616e739c041e45c078588c9d3505a907ce7975884a150988f9a587287036159b84f5dc93ea827df9be4fa266ec10287cb916971bfce31752922c572822b28737d7c05f4c99f5f8d4a58753)
(br 143
(pk 7 24 0x839ac6e7275e95fa7c1f03c43a3669076c4a723159632edb1930446ffabcaa0c8a0a8b5929d199a04129f7c81eb159738fdcb759549d298ac0e0fb6d2e037201005be9205a762b6fe875835c851593)
(pk 9 28 0xbea7598bcfbe66eace1370d7e3332981e2d5a3ad7c1f6ddc9ab5e4df9c4d350331736e7d7d4e06c251783e51a49f714ae4b076fcf362e79fcb9cc55195496e19ee62e2f5f934181dfa8a299a592062b698b3357e7a0ebf60654c90eb787a50e494df09d3751be566db3f824fd4bcf9bc8a0afd8f4553727f25a1df20f85b9ee49f2b73d9ae72b7e49d5ca4cc5c0d809abd8afb96ebe4f70351b9c6b621921403d7e7c1f49327f67b04f6a8f5651b6665702d38b903d2496bfd1b0bd3177fcae3ee4957a43dd5020df84d279c0107a904e0783a04d40a2abb83e6f291a8e5a79f59a2cc5cf6f70d68c16b90d4fbaf01e097e4de55151d55a4268abf06247ed92922ee5e1dfe98bbfec9e553fe9a46c7a8a0c0686949b31d045c2d998e0c8a35639f151673f726a8d5ff5cbe454d2536f27c0f9c2f164b792fde68ad5ab97878ea9b9348a2ca72fc7a2a8da3fc4d69493791b06571a9722c49b653151d44395c47de907cdec3b9c6a6d8ad6572c7057394c581d7c1)))
(br 166
(br 143
(pk 7 18 0xbe632af3379ee2f8bf8c9f1395c1d61f6c356da998e5d371666afc23ede9b8ac86c09a4c060946bbed2879cda138bd2457dfbe8a83008155a87242d9a7b7cbcda795c7522884d67e1be082d0412352876f255621c8abe41069079c2304da7925f2db643f127173e6f594bdc99263bbafd3755b17)
(br 115
(pk 9 27 0x22aac66925acbebb9b7c8b86578c885b92ff06c6bfd82da6fc24c9c7bd9be542cf05b8b8e89fe2d42f227ec85f2470522b155617b58f47f15c91fb57dc887008eaff6488f9a40d818918e1d163fb783af9093c8ed369537972272fd90437764a6eab62e66884f7058e8feb32daee37086bc4399606bfefd8a0a4fb69fc927b87496a1354bc47c718fe4815728a33c9a7b91d9d35926fc8b772fd9a7a0e952eeb90e91c9a5b2f9b55e0a64a68f40ecc5b3922fd324592fe6b1f0759e8ef0f2ff27925269149fb91e8e4595e0771c58bc9a063771efecf2177db7921b2b8481349808fe2fa9887c64982bb629ee96761e6ea870f7f62ff744a6906da717047f6c1b6a82764ac9a86e558c3cb47dce94dc1f6a97e7ab255b4b780d1ab0e436fdb541301927bb3e0eafa09c4a2a0dc4cddd522e0321d26a1e7a67d3717e0c3ab959b303e499aa7d7fed939426daf1a84a3d64a7cfe3d83e094d53ec9c615e71a4dbc911f6a94c6a1e89c438d33e3eb4f0d9b3a587238c07fb0876f12793b97388eab6ab1d95f5d)
(br 171
(pk 7 28 0x6ad69f3781b680d9c8ad4609ec8b03aac462fe7a4cccc667a628c06a3666dabef931c2fd014d4929f6d2904ccd35b3df41feda5f3d0f414bfa785fc93ecf83ee7249bd9d6db93246667abfc09aa7baff052291eb4c95fb173246ae7290cdb40a7537e30d2da5f810a0f8d20cde574f94a8c8701725cb379aa920616c663b903f591ddbaf05d698b95)
(br 106
(pk 6 15 0x3140d665f4dc1f5d15b6809347a0b0e4392a637b5d6d010579a849a2f9f11c9b113346e6f)
(br 177
(pk 5 14 0x2364de3645d3724aac7d8eb26ad716db9cde569aaff)
(br 185
(pk 8 22 0x7eb95fb54aebe5c81019fcd29b8870fe143ff37c97e45ad00c8a7f2f0fcbaf951a917d722faee300b1da9e54bf2f89c0e978541975722b56be4598c16b7f22b631a9aabe6677e63230395a69570923a1430f2fc2507c09999fd3f12c7e6adfa2896fb4659924140d92a302ab6286728c18583aae1bb1950f75df1fcc11f066b3f83a15afa6a38ae0792d52fc0a4c3700d195c17e664bdd7c3581c1ffa0980452ab5f14e36db4f2a2ed6a6e7d4d2b4532606750a98d748f8ba0ad7d7970de64b039f858d5baad07ee4fa24ea42c0dad2406a31495015c89c01fa7f39)
(pk 8 22 0x388bca4a84ae970502ad07c6923e56a9b2415e4b0e23e4d799bd79632284ebe3264dbad0e576983e6909cd406c2cae590613d5c0e06c6d307d2e3fed80e5e846c64384606d50221b24d758734dbc0d8d613ae1e2bd18aeb0f08fcbd355b605488d88f92c6679ebe0f81309e1eb7e8705fd5747c1fe45c04d445c0f6f898c9d517cfc0ccee334808946b09e6e2914810959e2b4dd92925f81ffb6d32d8192629afe492ecc0b6f6983ec96d85df99324d246f129bb2f5f452098feb33a8ba29e1c7f4dc8abbacc150341c1f15808fef9127538d67aa2dabd46b51c530deae8ea1e7)))))))
(br 171
(br 117
(pk 7 29 0x4a07832331d455376e95efc079f98ec5b40a1709c1f412895e84c8ad87a6e939171d47d82ef484f3e23e6f15d8cd43f17c8f2464e3fd8b38343dce426436b115b6b2407cf82ef4b9c59d1f18c4f05c5eb9c47c079bf3ed5799b6d92927d0507c7e55e481459bec80b92498f36c92fa3ec0f7a59255018d)
(pk 9 23 0x1b1f603f240ac70f41446d5eb3ae85115792cb63f11df4b64b5dc46c7c600f8d9d452173781bad3711b35d5bfcd2fc5fb1d65cb7ca5efd0f74cde8f28718550a4b7ed5e5b59827d2d91e68a90e593671637236fa9f2cd98925464af8b15c1e889f5a65f4367ec07dfa85ff0388dd6ab4f96599e74e76d8d5b4542dfb5de08aa078ce6f698355f8f3f0fc16237c854dd3e56028b5f9495d5edb4fe32c85f4f85171a1aafd56af598176c8f6662305e998ebf6db4cde19aad3e561a91711fefb0d62215079489c08c65fb479bca91711f64b3ac636c8df48f492907cdf64fb6615888ac0adb5dd7fbf704871d125098f5255e84efde905d8c079f9b77f866d516c336e88d563f66e4892c962e076fc7f3e6f3f64b444566ddf9667e571919a4ddb35124dd6ab6efcae9b9bc6ac92a8f021f44fc700dfeaf11fccdce35133a31d1f0bd35a4a8c1585160b8d04fc331d7e17ae4ae770c6a266bfd7d5e63a1e64814117faac92085dcf6609c186a7a62e8a3acefb46c3fd5354df342f4322ab3ad))
(br 112
(pk 4 10 0x6959a6e3aa5daa8d01dfe266d3c27)
(br 111
(br 181
(pk 6 20 0xd31d2fc758d8a16ba3f0dc7a2e87f8c9ee8f23d8b81f5f893c7b17dae7065bc16c6fabe07c0faea2893c9a5eb4dce1383e8f3797f34190380f1e6fad075cd639871383)
(pk 9 30 0xbe438fa32ba35127b4ea277345fe592792d301f196989c5d9707c8ec9c642d2e6774c71cd64d98575f2884ed3639ac18d606354b8ba3f1789caec96d3f88e5997d8c472eacdac0efd925f9ce9e2eb0e2b62e0e83a4706bd614c5d7eba49e1cfbf2177e829517f3cdd7d7c8843a1bb0e658d5a62a0d1755c0c45c112709e4d061ba5c9282e2cd4d246bb1036033501f53da31763e4c6c1d3358733768fe494a262e8f5a3ad4449c10b49f682e5720a48d59297b917cc7f2160f818fcc5cc3e495e34026aadb05cc6c5cae16031380eb46a0b00f67f58d7c6aafe4b9c027b5a1d8724f0a3b6d9c2a8456d5fa62e4b55b157e7deb637ed75748188b16679cf24c1c7f04904c2834fbf3043f0742975936220af970f6d1b811d7c1f1d4129d9bd213b3c2f8593a8249c1f11f61dbaf4ed814be271d490fe1704e3704ff2352b8f46426f9a2c43937fa4b835f2458d00d49648476264fc8be2c21c272bae91336fd05d68573717609042e09cd63da4bf4172c7f738847e3d0fe32687da976f))
(pk 9 29 0x1515c740eb5b4d8cb1160f8137fcaacf08717d77e8be8a3224bdc2ad3498bff5f2557b1ec19777dcd1ec543aa127c3ecf7fc6b572ee2d37ad04e193d319ba061d01fd9f00d99f0e03037672b53ec395d0d83a61d752e0e91ac5b39b4ccfe8d7f3c36315771cfac61f00ca9ee574dd6219389359e0e7c876acf9451e8d561cdf35aac0997d375d09c1f678f4aec7228764c19d34733a2efd8f09ba49c4278bd6d874943a85a7a3d43dc31e9ee064df5409c323c4969cd649076ccd8d3365c64c79f883b76646b1918e45f8ff6ccd5288a85ce3925a6e2b7fc46c716759d77e148a4d0597e578b2cf9af0f059cb9c96230dde64d63a38a815d6cd1c851a82ec52268d80d031a70e49bf34f458222659fd9f378c539527d233ed887ba39f80649d882b1ed82e4937b4f2a27d4cdc69051b8926ea94dc6a2ab18f27ceb69e70581e7ae82a8d377cd62c1508a9e8bd8b8feb9))))))
(br 182
(br 146
(br 115
(pk 8 28 0xc35f186be0f89d798d8929f64e8b966c99da4e6ad9287a7517e7cdd091f67199172be0fa4e5a090b99e2f66afc56e4a4ea7cbe4b6e8112624045ba21f372a22b43c5f66ae5a2bf17e4e862e407cf1e83d1fe16715e45e531084dab3891c542c298be495e2fcfcb8562a516f05fdf4b90c476f872436cea2d50e970d9d68aee6f5fe385fcd17b4404766f5ddee0ed39df65f578bf8e0c6de79dfcd4b98bbfe2a7bafc7a530357e1cd50140bf38e9a435f9cb49496bb9ec56c386e3d53a7cde7f)
(br 171
(pk 9 27 0x7eda2a529f49c0889cda3a992a80bbe618d67dac4d925f5b198e38d0e3aab0aa384f0ab90cc0bba2181144b6c75899ee2b64fd1ba87b413889b5d925b475ccdbabe3eb3303cc349c140433dca642e7dbe538a7431d1f65f4cb24b9025caea13cb901d127fbe5111f46c92ff75043d56d94d56752ab7404be01c90365d447d1b159253914cb67a053325436d30c7d97ccd3d5b156d93f9223e8de9e17c14e1e026397331629cf8d889cc992b999500f495327a2e671bb926e2b6487f8139cf13327be32537ffe11ffaa531faacbeb6c96d88d367d6fa8c56d73e6e4c5d29e5d40bbf66b18fd465cbeb1b35479e2a7135d4c5c62f5e392686fb4947a06f62d875d530ddf6498b97db613d1b00496dd6d155ce4ffec945f858fb649cab7d961ee191bfdb8983fc7577daa9f033fe9f5f538c95b513fe47d322d99c666068ff6f943c16752f88781b251b03d4dc5c35c137250940ecf69afddc3ca43a2afbdf69f3bec193f920217)
(pk 9 31 0xb653876883fd9e49452dd30ce2df30f64a6b8185c035b4316c13a5dcb10af24ba964abb1809e981d5b2b588e20c0671430ec0c869bb7c9d30e06170582eeb6f7d8155592ab31751b44efb6b146e5620195b450c16420252144df06a764887b6fd144b60252d10b5dc966dbf05a698bb1e38a2348ae6907da6b2afda1394ad93a0af6aea1f908cccd4da8dae2d91cb972258ebd8e59b64eb67b98e9abf17d89c2ddca26648137d7c5b1ac74a97e7d5b3dc2d8b7dcd4d85a3a317032b2191335cfb9a9b0ee985b3f04536cd0733a88a6d752fc0e1c5c3d27592b443a032ab90b8466b0ad4e5b0a2d90948df06a37c5cc88720b8e51b2417444fcd7c39ec3a7f9302b26ce856ba9d8aa253176480992bedb30c86669f8d3b54e92a3bfe29c8ec62870a5d42784a34b7dae44c4d022abed13cd4847ceaef98764ea86f9f57eccd7daad177d6cc911e9f862fb546fb0df4753a6769bafaef88f9ba5e76319d9a532dd1f6da4353a5c3bd511faf2bdb7fe23887e6efb24ce2a98709e12af9ec2e11f74045cafb75be0f9f)))
(br 156
(br 171
(pk 8 23 0x7a6fb1d6cdf5929257fdcb3eae63c19c9e494a09099252b8fa3d02df4f97528b149682b2863556c07b7c7eed4a856e95902dcb0c029a2993e12a6e65262c9909c045743af08e3424e13450630f9c01e87261f60ea1cc88bc9c5b521e8a9195e079254507b85433a9860aceaffa08f41b9c3abbec089b5cfff241b14d26a1ee5bbed046fb0c931672c1b9cf929a92084e06035e9f469d88d6481b054fad9355e495098fb11fa726c3f4fac95fb0cd0c3fa1e61899d3c1e4fea8562a13dba453d83ad)
(pk 9 32 0x358ed6c2130f5e3faf09e1d7ec0ec66afd15ad2bf8601d6850a4548a61a5d3edb70f55f4f90798827532b4c3fd37d0c496e4af511698b8d2babd95a974e824c1d684e56a7cef540998b9269d29b899badf4c8b4ba9444a07ffe29e72e5874b810360ce5fb7947d2734926bcd39be37e64862c43c7a3f809ff179f37e7b83dcd0c5749349916af317060e950099a0f6c6683e72e5ff49d9a3ed92bf61cd223e1dde5aa1581c9a6486ad73b0c0b6d9dcfc103fd5a3f813317169aa275c90c15e7eb69fcc0f58876b2dd03de6b97d13a50f4bd7d3b02c6939ba2cc7cb4c87602a47d98c057f2e4b839af5a07e13412f2dd1f73e6921c782a158aaea971333b35f741f49cd2066de38df84c0d8dfc397362674067c7ea71871682797075ac5ac88a145413e498755155a497359bc548484f182ec4fa569f5c80c422a04c38753e33bacaa457d159a4060962938f5b1ac37f74fb362a6ed188419932e0382b958a7d1e4127d8e04c9d2b88bc9a5f75b6236b884167e49c792f409d8273e9d9be078662dcb9551e82b9b2a21da7c5397e78d))
(br 166
(br 124
(pk 8 23 0x26f266f034b808fcd53ab3c9b97eb22e8595c7f1f7aacf47c380af7faa3b870163592e4f16d44669589047c272b4bdc82c470fb4c0c05658d72125412c5cc39875b4502bcd8d7929accc99a62eaf3888f96823e122defb1fad58d64a7b5dc8a62e994b426630b2b9ad376e8841587679b4de57b68459edd2fdf8f71d27fabd7e06b60452cb92a97335750122c101dbf4dd1d79787a6577327e79672fd2c548a0ccd3fcea8e239331173f03accdecdb0a61e645dbca6e5e5144597d51f755ba02c6450b125c95f9e093ccccf4454d3aa7d91162f3e0af9f1e40496129ff7ef662ec65377d97516a13d7)
(br 64
(pk 8 24 0x316beef875928ab45b45df2489a1b7406ae21f7d80854bc836a6d70fbdb00cdc5dccb5d23fbc92c869b85abd9eab2cb8b5db65a64a4a32753ed47edabee5a641f7ed2e2f90937258a8b0a89db657092afa5db613a98bed666da85e46c181d2d392be3964da7e0987e975c96a0db6c92b818d17771579ee4324ad723e592ce9b4385b598d6d92557a59c9a7b977e9792ea456b9c4fe0559392ee8d7b2ca187e5efdbcf4f05b65276db3a1fe882b7938b6c25158fb2caee2b8e49a4afda3979432e85bbca5e93a49288f9673dc9a0fb6d3271738ed3a81f726e2e990943a8366914d5c9d29b8061309c48042b2ba18c9432f8383e26bccbc5be19af5e1cf7d847df2b9578ea6b6d84e970b8d05899f)
(br 240
(pk 0 0 0x0)
(br 84
(br 185
(pk 7 24 0x3f91b8c12bf92059f63f8bd9b8e23e1c46e495ca5c3339345faf3257913823579f9347fb50bf92e8fb61edd07c270a1eeb07e848084e19853c72204d9e573dd6a2f77d83eaf43187bc999936fc470b5feb8251c7265cc957ae8c8b1a357e5f8b5a8ea4d57a94ccd2efb57cdc2fe1c87c4d09824256d2999)
(pk 9 26 0x10c05b4e2e57a7fa34b42ed9281c111a5bc4c068d3a8ba9b8583e712bda1e022b1181a9725cfccf7b0ebae499f70992eae4de646dd9d3922babd7332291cd20f8fb4c84e9bb25b3a4484377d83532da64a21ac94f6d11d51a3ed32c9d50e216b76f213c988d2e5d38bb3412023da3054ff1fcf72eb35f52e09c7262bb8b8ce5ccf740b5ee491b9915c2705e48275f3fbacb8ae8621e8ea8ba67af9922c635d12b4493b495c173221b195da22f679fd9a21a980875219741992feeb2e68713c10750e98309837053d8fc7d87634122bea81b07f9c4533a9aa3a1d575b47df13c717cc92f84a971db44a442af1d45fd5299ad1c5e476970951b47138aed304caf592d1a66f34a5ce2e268e8980987c1390cbc10ef25a3ab24082cbf238df9dcd3dc1656fa3d1536afcd53a94c0db24dabf9b884bf2aba16e8808427f820b687578a914252eb5ef2325010aef7509d1ce2e1f7c4d0980d3ab45fb08e27bf1c55d6a9906009f84ac71792cae65a5c4b9788c8ed9df22cc71385e370fc03ae16452a46efc64afeab681b8a8b831b87))
(pk 8 26 0x940a5f85638af64743ec199f189a1cf4fb049a033fae59a8e67bde6262e412aa319e59cd4623f91b1f7468eb99807c751ce2eab4cdf9460c9b87633340ab9473174b97546062b64a3797da6b2529178fd46c657f3129e93666bcb247da5cba08fdfa182cbc047e62ec64a7a260b5fb2c0c5367c82b96e9346fd505f058a2b874f8f79b8a43ac6cfbaf08ac6c71d60af29b8fb2ffce1309b8b4981917311f6662bea3331b297253f245f04ccc4b4cc4098ba0b19099f905f6e6344f81809e6efb433ecaf7b8749471a1d57332b84aa359c93259685b0999bfb2685ec5d75)))))
(br 151
(br 226
(pk 9 26 0x345b6d0eb936f963fc99323246d7492874330b736b926eba1d6db44336484f7f7506c8d91384dbac395a07dc941d1252e836ad12d319067fe2f3bec8e0cdbf330f7935c0f441fa8cdd482e96c3b262493dd61ec4089a9462067ba2b96e9ff9bb24cb58d180db0f6db482453a33e090482e2826b5bad53e6fcefb15e898f2711e8c5d68b5562fd996bc828fecf49de60e5cb3418c128c3a92827c26694fc78d1825a592cb8c39c3c0f5e4a611fefb0a70424b3ae5ab9264a4a2c975a798ba6d72cd5ccdb62700de4ffc8ad75e636288a6d56d8cf59df684eb46381a70f30fba516495a8ab2536d251931bb918be2a38c761efcbfdd27497faabc9ba9d2fffe274a885772b25076132fd2545d3ebe568b4121644d6326d50eb252ec39254fab8190641b42625374caf25706745baad4f9a45a973257cc94ee3)
(br 186
(pk 8 27 0x79a2e135e66613c1f24a0361fe079f74c713ec716f88bee972a6226d301b12a452074641b179be711e9d5a23fe5f131b13ff572b12751b5697dff07dbb8c0eeea4c0d82637926b82b75262f64833b91fc7a04ad07774d57117f193a04ebe32fa64e9b44698d8eb043edae1d2b7eac53edd1eed3558e5c129f7994d272747a9758b25aaae596e8f56259dae41c6fa5a1760a6daebf79b4c47ca6d5292f84bfe020c3d04bacaf093de6aadae3fbfed5411e9b5a43215cf745ba41b9930fce5e78b5ba5758ae409f47add67b9621e5704a99260c139a49ed7fc5aa4678cf99bb3e325c432daab49a0a7dff27efc9d0e45a63a64c6cba77dac83646f5cc9b9396a642606d2746eb57c31)
(pk 9 29 0x2bc92b35ae2f1c40f9f0b661e5df75365ddee25e8730f9e3ec898c5ec42b67a4ec7265964bad2f4d2928a1e7d5ee38c3837b391e05ac91bff8efa2ddaae45e0774392ca2eb24ac38aca6efb038f53731d7573040a3d61d623f11b442daeb9fd8c5c68e3b7c72d711f9f1c45f5fb4136df7d191c92788aaec515f44197b03f3e13cc5f1d373451fb489a90103f914c5c2d5fd1f7fd5eb867bbea222b68b340536a3c76b8319b5ad74da8cba1d4a7b24ad16b24faea3d662b9426510c96c49d66389bc26eb132641758333163b7c8332022dc78f23ff58ac93abc80b5d252cd6889b17498fe69226d758ad42b188c99120231775c791f9d1e2e3a3f17827e8d79ef301db259391307c5e06499ee226b2e8f704588f4193b2caccf23f1d09ab5485711f934cbe8bca6afc380bb5322f3882e53367be809481ef357cf89b2e83a5d5cb3f961998e53dd01aa44b0ebc80461d93890994f7489ab85394cec51e1d5d1f5ce889384e4e374e293e8fcfbccd23277d81c5d82063a3f1b6e892c492b171784960e1c30f75cf85dfa3d79a0d5884c1b72236271fb6ae59e44dba8abf7ed5)))
(br 171
(br 106
(pk 7 18 0x236534dc7500f47017d5246d7d5e9311404f77d09e3c0a3dff98e9f9b02f9d1a171ff7b9593ebf30f34fa9f2ed698e03cdf3a8afce0c02495ffc907b9613a0b4cae06d2729b25268d80ac49ab209d3e56c7db)
(br 96
(pk 8 25 0x453566ed58223e026df24ae8fabc0311866c63f6b069d1f550bb046407c45d6027f64c37e65ae5637f6c03759efe454d66f24c14740a92ae43ad0f127ae6091bdb1380eb0981f26578204daedb37df40c279384ddb0507fa08c35b3ee39b7ff298f4087eb2165dad01f3e6d83a0d2e8d78e7fdba3d7d0c8267dceb34053ead5209c5206df51b09dd6060a8d84d32029f0b85624aad4cae80b5dd60b85c782737c13b0c520daa4fd695fba0ba34a65d015f)
(pk 9 29 0x6399e2a75b89d956bffb628f1d6c04e50e494aedb2678e51747cdf05f2415d76c84fce0c907ad827194d9bf8e63ace05fd8759931e3fcc70663f380ba3ec316df59e4cd7702aebfe6f96766a6f1c92abc2998eba494998fd36a3468a79cdf579db4572ad747c582fac808fdbeffedab5ee16cf5b66d9bec54147976cba3e36d752cc71675dc82e027d7b933ff36f3cbbd7954ac56aea6edb2bae4748678be56c76f9a233b6d5053dc3a56a5b32499ab430f570ae6e8d4c82e2fb1f9f18eb1d747c7a4557a3dff36c8d43c0c6df597c3aadae98eb38995d4b31f198e63db57bfe3d9b1749bb0f9d4663bde3138986457dd6882eb94d2b5b75c3764c99b44045cccfb226ff9342746d676d1a5531c279157d1e0ba6f09864fddb5931e36153245ddd0ac6c8d9d827a31f9074c568f9320f382b92be2feb91a17027197fd1a0bcd8b227026536da939cb61516c1b03b2b56367505b3856eed7097e93302edb26eb6ff9440be4992271ddc8b983a255236fab902720520fc64ccc96665f019f)))
(br 111
(br 181
(pk 7 25 0x6da266f388265f61dba1bed1febcab7d94d1b4c899884dbbb6165fbee1c0fa4a07e36389189cc385d68db84cd29924bae45194b8ae42649ab8ca5ea6e9916b4c5fb4d733329a3fdb6d33783e7659282682e3ee4c5b0a660fb6f0e7156af754b97506006234bc9f47c5ecd6665d4b6d770dfb2982e3b426ad11c99ca661d80f578f0ed8e4958b8fa328fe7)
(pk 9 29 0x3b1a5e031936481c322f228df8d30e09bb62be01c5d83b6bf1505fe8fe6dab4172d8a9bebf5186718db6b8598ba5d2627d34dd323ab4383e5726e349688206abcba969be5f8ae6e5b3895a1993ac761cdf289d48269d351c985dbf17cc98eae6db3a0f8e1e97a04d43d1b6e8c82fb49346b694398e5a41575a84f44446c7d89d06cb471e2616e4904a88f9be37d4c9b1fc5427e9ed9924daacd28d714ca5c64a46b8b8545bc4c1794cc4ded8aa654743c828d4501b36e4dc4c751526622b0e5b41ad2136d8ea57bf20f383065bc69410b2b138aafc5eb2524a06a13638d2320f9b7625b4dc752ba8dce6f4ca5c17d515d37518cec503ab509944db044cc89864ba13c78c917e3606c7146ec43311f6994c59d06b76d375f9b6bf9700e34a6270b42e61e64ae2bf38bedb6d190fe1383beeb64e3684f69d45f4bb7819db61dce6fd504e998f939874b83e1d3b))
(br 112
(pk 0 0 0x0)
(br 115
(pk 4 11 0x1eebf5d6301a2661e6ecf15378edce2f)
(pk 9 31 0x8f7de8f9bdce2666185847addb15c0eba1751d1ecf3da879b734766fc61a67f5c00b7d9e13c99502bdb1e154fedb1c766f73ee8f65e3d25db61da7d5d8b9a41f49c2a0e2bed69a39278ff02793079bcad22edd47f82e06d79353e3604c045e32287b6c67cc49e4cb63b5316daecf56b6cd72a0c6e8c98bd7a032bea9b613fbbd1f01190384c0695c0ca38741fc38270cd7a09d5b3e038aaf8321d2f31726630ef9150afb606add52a9d6be150262f7e0c83e470169cbd1fc5b01179efec05c26d777d98bdf8fb4b97db4778c036037e30f2bb184f22ab7d81fe8fa36da6f1f69b8ec09c89df89980b4d8d372f88e77260ceaaf25d5250ae027876e8cb68ec07caf872aa38773e4f8bd7d2e38bfec7b602e27060c81093d73ddb6494754762e3f392895becbbce1b65d678c97c1fe991ad1efc05a62ff6fe4a2ff9aa5346c762d1d4a2d12663ed2e11f547f0117b3dff066783e0c47e02072297ff49ad3629aa7af3084bc7d9466c6f8be32078fed11f6977980cf8b6d57b97f9ac6e7c713e8f2999f2bf33367be8e70f96cd284d6b8d8e34653346ce25d939135680813d8bbcd5a532663f864ade8fc7a9058bd360b9e6fa0be1cd66d1dcfb1cd7e78d)))))))))
(br 112
(br 217
(br 151
(pk 8 23 0x5d8323d4909eaf0a464bea107f55926889403bac19339e9eeaf0e832be6964c260cc9acd4e6e88e63d389530c547d5f31be38a9513e8599ea77d21b6bbacf47f79809f5962f06048b118cb63674ceeb6891a4e120fbfefbc7cd149e631d0483e078a0e44a6facc321d2908d8d4eae12022b8dfe4f9034b1c7fcc1ca710e5b0380eb9f4bcf333c19fc19a19f019aac92983e0245c5eb39f639714e24d2710b32cf763258747f57818d9508bf685f7edf47a24e29734b1b5421b128f720b0cf9e4f9193ff5fb29b447f095914f688f72978f)
(br 146
(pk 8 23 0x1238d11547559545ecf4b8c7d54e833789dda13cdd4b8a82f681c425f637fd24c3cc942d36381a915f9f5e99d84c395f6ba5c04f78c55988ee512a84e2f830185a90b7f27f3d3ff31d09b5a22aaf6b9aef6ffa841c157b037fc0e6910eaf2f284256895c0cc66fbe819a59d5f17ca99e7cc511c37eef151b68b6abfe99b4229b8984ed750b355e9bb54d3e6458fa3a041185ad9e932ceffc02ffa84540fc6240b0613c0572d72d)
(br 116
(pk 8 32 0x7bfb9e12ab57864f79e37d5ecd5596706097be3957ac72872b9a58dfb5f6ced11452d1e238965ef319cfe17cb833b427117144f769f9e7d090dc46ab57a196ae398a4210ecef977d8c67e2a588a5e54d11fc8d2fce8045425e60a978648e6963bcd1537d6253cdd51d09a6d1125bad8c64fcf9f1baf3b4f6a7abf5cda8f292d00cfa8e3b07635d6be7c89d2e2db2628fe214984b5d362d013d1be9b33d2c2fb2af45fd9c2f938272a27d7f199dd129f68be06a439f557c0c5f934b9bd1a8f6d4f93aae31e34a65217d398e3cb48d15e7d8d1e4ef7c0cafb9c48b)
(pk 9 25 0xc3918aa659e02d550aeeb392b9426f3357b9c4967752e010f57231c6950ad931ebcb2b39f3423bb145e4663a84b6f611b23fa242315291e4253e2d9eae45ebb89e9c0af09d3d973a5d325fe0497af2ff554f917d73e827c514f8a63d0919ee592f29cee53eb873ff37d77491b4252717996e703da6d77ca652ed5b2f32ad98ce8f44853c7633cccbcd38bcc3c68e22f724df284df49413ce53ea94e8b8a7124948b7f909ddcd55231b3e9cbec13722f1d9bf3ebe2c03dae731d1d3a17929932a7c922eb38eb313aeed7634b9332640b0231a46908fe3da73d83234092529e1337c756d09e8f2973969aa496393a3b6993ff24f810eca726478ee5c3b4fc69bc7edf6353e0c8d4b95ec80cbe427aec617a9901120905c6a7d722f5dc7367df0be26617a8e992ea5331fed5e8ff6b80acdd1f19))))
(br 231
(br 171
(pk 8 25 0x2f8c96b14d0c5a9c4b0ff0a7f4084953033eaf992a78ff77c299fa198fb5af1b27cee4f99a2c864563e4f0581dfb44c0cec9eda9f3581d4d46e43d97ca4078353bbeb30b37d76e7c73d2ac079e83fc099e83ea749b6b19bcd32f59d126e489b240ff026bb1622836985f7b8f07246aa31cf54e8f431ec73b5946efe82e361318ff58aef91536bb75a9db4a721dcd7805768d7ecd23d46c4e34489ad9a2542c16a2cd1d8a601d4509adbf69fb927d8d2416c5af16c898ed668da6d5e06c938e019f8a8597d8e846af13508be0c438f5568daed5f4e7a7fe91345b4d50257eba6c898272bb5d768ff3d1d9149f0bbc72a266af6bea8edb45de8a99c85f5324d9849ab07f94d43d66168dba3e4fe9e19b4d9d7999579c21933b919)
(br 143
(pk 7 18 0x1a5e94b8361c1ebe4e84f1d5929707261b81dbb53ed047b7182e7c5f17c2e9caeb3271658e7627058183e4e866b37a5261d03b181e9fef9f4215f4f8aa4e6b13a2ddf03490bf8d3f1eb9)
(br 157
(pk 6 14 0xe71d8765f495cb24aedf1509eda2953738ae5b8cdd29938e72a432d8ed925ded5cb5542ff81)
(br 164
(pk 7 26 0x7397ceb6fa134da4d647207bd23edaf761da9a36f332db67038a64cc266572297d115096caaf33d55229d98a427099a19a49d5997cbbfa3b35c581d725b9f2c9764fa1e349c9b072cb48f71cbb17c7f4e95c0e5529ed35cc394ecb5427b9db4d26f1de983b95672711d9152721a6eecd21cd7957188429619f1c05ea4112b76fbd6ffb4cbb157ff1ae54229ad81)
(br 185
(pk 8 19 0x2a16c5058ea4e0b3f6d0a40fd03c44c1c7b295536b487f727d2e92af30ce2c6471c2ad55db5d9aeb3484669576392d1d7c1ad220e7f0a8181c07be0ceb6071fde68c5767babcfbd64b431607ae47e4e80f0b4446e1d3dcb38d7d6ef8d761b113c56babdff50e316c5c91a265e40f1a413164e80fff5992c4eeb8bec0fab1dc489c6bdd649d8cf357011fd0c16f303abc0573df3cc542eec7a54e03f40792d7cf61f8b00a26af0672228a936af163a8be912eed6579fc45ef8f227e5f4b81d8a59d0caf22e375aac3bae957a2e1fd132f)
(pk 8 28 0x5f05f2f524907cdd062fc2609d22d3274eeaf58c48ad89253950229ec9684b3e705e387746c8984f29fa3d5b5dcae3f80203fa3d5b2260791b355e19c592c3fb931fac077663a48d0e67b2113a70a94dd8f4da7f218e403c1d97585abf5c16ee9c70f8a62a2665971d300b1f18e7c635b0ecd1c8a7ad647644c16af7629266739f9772aca8e2a5a2d759ad804bec3acaeda58a1c6ec1b4c6995d49872910deeae427b454c230b97009c4460c6bc69130ea701e0d0cd9c45cab1566490303c86bb7587e16c5b2064a7202b37173bacb697cc55f8faa244e217a5122864e1cde430637ce2a4a2db1b1be7122ad1f3553a434922244fe4da1c8ac68b85152899735e389175785e94572453a95fce0e8e17cb67709c053701a74558ec7df))))))
(br 203
(pk 9 28 0x26fa9c8e7ee73b021f87f8ae09933e66266bfc0f1172455e266bfd4c2a0d63aa34a4ec80e13013e989102eb47c72c484c0e318d4e052e1c97804aacc062c488380c3b68a444e7d038ab3f2ac6ebc70ce488bda4070315559f04e27c1b9ded6204fbe53b1542576349a878131ea5caa079bc760b37f9db4dae225ecf813495203ca635a9d42490dd48743fc6d0e9314ee566c92e53e285220f2e4ceceb747a52c7f5b448e22bdecc68ef4aff09f3e9d2c82c18076884c4e24faab1a0591bf5b71d721ac595566ced91af0e24eb93a023201b6a5c5b74a47e49509bbee72d0080ec6976d6485dcbec78d635bdac93fd6632bdd6d6324f9edb47ba79568e75c986352ab53a35acba45ff4a9f42383c1d65944323b955785ec67f31f9811ac547afa210bc59ce7be9e75e742b646b19d504e0e71c65d6c6da2452eb49b55ce9f344eea709086bc2fc688a6f5cc3abd34a64278fec6523b6d73968a4338134a6d9aaf675af1f763e9f95d8a0719d261998e7ad0e066ddebc392d1e24e30dd66a75080efdb1abc964524a84533d538916c74af5588e2d772892f5c193f8067e1f8cd92c49372039743)
(br 210
(pk 9 24 0x24e02143d4ced6607ea88ed29930ede61f7461d24e248a3979c3877a72b887809cb9c754712d7fd485b75a3e314847b4df3494d0cbb33d2362ef85205775e806131c545ce24a5e81e0143258fe2441c68fd44d5e0ab5be891072aae936cbd7b3455ec51ad1f18866b163e8122a6da2138974e5e258ab17be7395e05273754ca70bdf49b40724bfd3a49d89e9129a3aa6794f8d243b539501e430700a9caea403a9fe8fe430b138ae2bdf399f192168e5124886ff6993ebd2c93e8124a9972c9e16faefa4d4e13c2653a28df5feefbad2613a9c5199af15f09f384bd2a0784edf258e55eb15b5a78df4373baeec35b279ef09a6da6552184e0775884ffe16fb5e9148e7a245b28a5d87388e2bcd3abc6fcc89d3885e64d1d5f4e7224854b6a49d58a67543984cafe7b203be72d4278d3e13944aa2edb3b5d4409641c52923147fb50c427761380f4364898f29c04a7175c634811baa4ddacc32c5b7977625d85c7a4e64f1792427acd329fef9b54f0982d8c27120af5af1bd2da512affa6d56af34a5de6555c81cbb2f458d)
(br 143
(pk 7 19 0x31cabac5e0bb2c51a1cec742b6217b49623b01f67193e0e2fa4806df3d8a90871f5f691a71ac53e534cb3addda635dc792715570434ecd57bfea12b3a4df2cece845ca919243af934811f77543e60a9d99d930aa489203f5e60b8f10acf7c57b9)
(br 157
(pk 7 22 0x14bbe4557b3c5fb23f9ce9f64dc97607da1a6ed924e865b5ff629b50d42b3f4e74d8b0fefaa11145b24ecc7317be9216b1c338ecd57a6ca6b92485ea1899a31155d8b696ef88a6ff3852b79d39f5c29f7ffe0263d0e3)
(br 164
(pk 7 24 0x925f0cf454b0be8bd684d366dd71fc47228ea496d09e69d13453afb7615cfb654a2236afb49652d438e2f9af32d55094f4f0e5544fb7cddd515f4427ae50cb214d0f1d6c2383dc9e9b21b3f5d5e9674266ae3abeeccf4b5c9765e5dc620fe978c35a92493a13d5e13e8ac46b5f0459d6d108ed3776513d9a7ada6a12d81)
(br 185
(pk 8 19 0x19e5f290a99cbbfd33cfe692ee2c0941d38a7e7c60717d1314daac95dca73381d6dae68a96d430940654d249df34e2183843ab82a058d8a6714ff5130ee6344cfe151fd8ca6eb2f087b457d212cbe2f03c19495c062fbb0be4e690ae878c45ef8b3929c0133b1ddb148998c589981c3fa5892776ba2e1aca6c52f9cbe9d65e238b2ffc6efa65426fb1ebcaf31ca8587f74b6807e433be43a07679fc50a2f8c2f67bcc671d8cbfa32f18070e5d35e28ab84b2f44c1d16c5025d3fe41ddb7657bea75eca729da269c6af5993a57b9)
(pk 9 25 0x2997c9d2da642716c0aff05e91f91765f5e84eddcb65f69ecd2a877390be315ff9e5da22cd152db469cf9c633af90284d188193b42016311aec571ca1578eeebe71a238a7f8ee5c8b45bada0da456c5bd72593a4e94624949229dd82ab921b10b355e3fa46ee2749c43ba4ac72193aa209c0cfb0fb115be4e84f2b96de923fc9d2d1d21922c279494c072710d811228b98e89b44538dad92516f1406dad7578380d9a492874a4edd22e44ca427a8924f480b69b4b6c761f243309e7dd383b1984f599330cb218057dac423fb346395fa21f99ae46bb207630864cd6c10dd97793f5da621aec598718702c9687226691ac197686c5338212bf25d9f977e6615d9c0ed339f196eeeaf1e1e0ccdd03873bb1d9d125b91ee6d8a66016eacca6c6e26f481b7ce2911777b1f8f4b6b32fb243d22e542e9f551cd700d6b5d84f33c199101d9ddcbbc7fa9df253a4a6ea4b1427274558fdf)))))))))
(br 203
(br 98
(br 228
(br 174
(pk 7 19 0x7449534b5db58c12564e8b51b01b02d15c8999f6d0125f546906c5b4e150aaf2473489d7f9042e5e5c52e4e8d31a2d6ad935d2e1599ef82e8c9c413075a49755812aeee3752d0771c7f16ee4b34e8d3b5a2df13e6969b69c52e034ed5799aff24a528f2d465d7420dc8f7b80b447949ddf66b17)
(pk 9 25 0x315f49312a131250e2e93faa22ae465872a4e98ede8f4b8d512ef922c5275ba0cdd77cd2048f2d3176d1f44976cd592efec121309d4a6c21ee4fa9136a74dd2d3681055aea1e9361cde8c6eca4b75a04b76d22ea6d8b85c9901836dd16a3c334b9a4a1c04a50c9901b06434b8bb636600ea94d080c138916a3d26da62e1903643d11a783095696c7516bbebfd1b4b9a4a1d09b4405b69c8718894c8c8248fac4c0cc5ddf00d352204954bb75040ec92684d32dd4b8bda20221c2932df2674cd20fe0cd29f4cd58253e43c1d7fc110361982e8b80d731a2448bd988bacc0bb1746d5a48ed053c0566c708fa742b6f8feb12451b6a84385c23e0d1c9388bd083fd1b63ae666b55bbe11fd54274e6d47f853d32b12922e472ddb0fe06d51aa0ffba970f4ba3d62efb2ecccf68a41310f0e21b49b6cc5241bfc09a136ad397668b49b69dbc6f88776db426d0ef333485e84a97479174dcc5d1a13af2b361d040c1b71))
(br 243
(br 137
(pk 8 36 0x31b6fd317173f58fe2e1483d93780ed61e484c664f6b7d1098ee9168b025488ff6c4c5a8b51d2ea73d959cefb1e2c8c9bc62e12890763ca93e0c2a8f6abe84ead38ae4868a2296474565d4feb13dcfb6b1db38658a971fc1738aec8621053eea9f554fb1e3b3795ce5b672b84e62e6b160cd905b18901cadc7721e527358a9f17fa6f1fc2712b9d5635a3c169f58a1958174e8a58c168615b221894c5d1e152b4862c48d6bf55048b87d6dc853f4fe6da77c8853cfe3317049590da45a726cf660e34e97db6ab9c976b39ec864e76f27d4c6f0b8771e431e9396d9723ab36ab1d3e45113a73494fb4e5b78178f1db9c494e03a9a6e4e84e577a5877d38a5d99c1)
(pk 9 28 0x410532c3a02489ac020737ac5ce97ef966da09e7c176372573fd628bc7dda0ae750f4ba6c8421d34780a727f20a74fb873e830fffb0fe0b8e47a92eec5c0ec2b15a767642ceda87ab4f602bf10a7cbf3574f0e4984e91144b51fae824eae55ead4c5d8e5453eaa7c27151fd8ca51fe6064fe1d1fc29bbb4de1ba5c9149cf736e7cbf6db35d20c4bffb058a6df3009ae34faa4eb1275c787f569af5cd7589f76805bd04767d8f23c493e0ca9f66c9359ac40c067f378669704a9b37606e25643338a5c7f5394824af62509dca1806c9312524333304e0f27587698ea5c23b27b594b0e3dcb93a8d1b806c25669f631d28f80d0f966d9a4a6986c61e9705c0f0ef0e03626087531a3ed16d7e2f0776a28fab2c666621e2a84d1a712752e0d92f0562dad505c83ce9fb90a3f7e4f97b172090e3c1388ded915ba9f12b3689b6171ae9cd209b127f9d2e7ec2769063cbb91c8a2ae762e73a740add0ca1c9c828f2d01824a8579665b6b54d511f9724fa62d4698bb78b))
(br 63
(pk 9 34 0x7a7fc88922e2ed98a657a7388dfd502713a1c171a0ebae6de87191bf8de659c114e546e3f8bafab282c501150609d10a96536ac198674c2a7db201cd5da0865b5a09dd5562b1f8e88ad321a3d0687964fe8d39c84b3f31ee3fbcf1f5809cc84ead07fa6ea52682bfc8b9224c8301292a891f075a41d712360ff5e4b623e9b9a5bb098120c330dce2489a5ba5609d100e376638a380e342a04dd3f87511f0924527b48d9320c8e034e2e84b7c434cc797e0ad1668ac0ea186e1f90d746b2ad17d47890ae391e7f048aaa8ba0c53b443026d21809b448ac1532ed6641a70908b058d74a47f04f1fce0d8e234f3dc851ad0eb68193a149f922057205138d6136448aa8f6da55590e4fff60729c93b20792217a66991ca7cc5a038d0582e0bdb09038207ed7aed3011b4753e07f5057254db4fb55ce6d4e81a09fcbb410b15ae63c190547accd29f411fc054ef35ca1c9c2a020669f65ce4ff9b4c428d01c110e3d73df35c6b1605b5ae8bae6817128846bd50ae9bcd1a021d2741766b9084fe2d6f)
(br 213
(pk 9 31 0x176125dcc9130a5b6aaeec5174ab75df3bf1f05ae31aedc83b663ac297b4c7e35913478fbac9a6e2d37daa2dba049d37c27389132dbd23f6b9b6db4e6d933745b322985c3f8327c7f6347208fefd818fde671eb688270305d26d11f9a4916349c2f540bc7907be358c8ba5b26999955df156b98b84e3f19cd65de347891cb822ec9c9d2089d8707409222b19c7e65bbef3b3355074dec015369b5c82171f80d660bea9723b3f817196f0bab9689a4e2d533316c6864fa4c2f2a3fd893e6d82711358ba64d7030223a4f4e415c3c47d320ece0fe4f66339b42ddb4cacdb38ceccc1fe4faa4fe329da49fd177c9901499d802ab06d361d664f9f8ce1d6b36a7ec416aea1876936d8c8d2998f00fbfd659a9c7b1fa19be0b81b689fa00fd0b415ca4cd253ed5894e243485c5ec5cdd8f8d)
(pk 9 30 0x14f1b6ab6e09c4bb192915058dc522482d529091e472da47389d452d593148a44974e5c16ab4c5a150215665aa125389c042824bb2616a4f6adbecf490757be1ad49065cdb13b9693209fc9d5ccf9771e0fcba54dec6822f6395a42ef877cd3695b4536d5064fe498fe43b90a8bfcc996d90d4e060c8e914cf8377b827121c91723b58b6e249ea8b3bebb21c7dd20fdacba29da17122148c8363a98b90c0d4e23e1e79cdb3e9b80e645a53ea88b94b4c0d9ab3052eabd68b5905cfdf18b99990e3c06170fc15b40c9f33bbe27e803b52e41065e6cc6b0b80c4e29dac49b72673c7c680d6743c2701f66065531728fb9db0f07664de1b9999744b6b7449e6499db73cf8fa8b826ca85e6451cae4aedd389a50c358921b6d58b4150cc435d747c2a2712a45d4f9fc5e218105e9884522a0aa9db10f0667f7393a9f6eb69542403c49beccb37209295d1555eaef566d8a8136c3f6ea96a9c47f2753e86321175202e8b8910b19b5a413df558d3e63fae469438f099128b8adcedaf22ab77cd28f8db1)))))
(br 105
(br 137
(pk 8 26 0x29fec172c3727d041d8c4261d6c9f9b8ce02ae9038fe4e0bc7ba990185c59db539c4ec6ddb72c64495380f6c17d57395c0ca4f6dced54f84a50e2149c4e24c788edd03b0ee7b107b05bc53c1094835a499d947c83270ee3d42b11e8b955b74ccd7f054e061d509458e0e47966ed56eb2db9c7a07033334f99c61a7d099170e818f4d64563aa8fc495a072134503b6c7e84c0f0cf7901e733f8c6b93638737e1380e9ffa35830ce390ca220796ca6d71609af435ebb155a075f608a8bcf84e3f29a3fd8ea15f819c5f526c5cbf63993eb48b98ba64e2f7033ae7b9080e6be38f11f8cb4ad238e9cb01d5a327911b98eccc076f50bfe23eb95c29e322afc3a249381e3c7ba7a9)
(br 117
(pk 6 12 0x21b58886e0aadf4d78ca7930ee0904910702c4ee877df9f29cfb3e0449098f0174f8cc3e70098ddf82d756b6c47fbd67eddf51)
(br 102
(pk 8 20 0xc9fdf0483aa6c9df618e700eeb584b4f1691756dd853768d4781f0e29bf319df0a28bbec7f5876888e8f01bf16f0d9cec5c5fa9d30215f992a136346f27d390998747a91af198b8b5a62cfa61e3fd8c16151b6893a618a5df69ee9ce5a5da2e5d84bbea26ad68a6fcc5dba8058753ab5df4c9c3651618a3d607633ff92d3cc5c5a8ffdb08e93e1b4898feb4f6ea9c3707318b3c88e8ce29ba58730fcb2fe7f9f5446b7b3698b82f583ffac60a1dab3198b986489ac5d5beaa28fbbe3aee96352a702127bebb8f9f)
(pk 8 30 0x1df1f98f7638b17375ce04efdf8146181f220b8d148f223384409339bdac58d7260b53b9cba82b6e989f6d89d3a5555bacfa0e53e1c178e2fc8b591496473438505f2d42ba5ff1173f04b7ca7ab3f6aaeb274b1d31db6a48a484175a49968a5b6216a97e3f5d28eef97ef68d021f80825545aad8f028bbd3a8565ff0575a4c1264174fac57e0941138b47e3c5e075d27751f9b75af369b7405860c9ad1a167b04ffb23869e3227124b00c79fb211af673be8d47f58054e5a7db2099331ddf5dc9164f25884c7a73dcde3bbae08435a638670cb5849399af7527e9d564b2fc855a72593168063d4825baa71ad4a08a6b46ff357bb1d03))))
(br 91
(br 185
(pk 8 33 0x870b4d9a47eb177da4daf274b949270902d3fd0535bf506f28f148105bfedb6be493a32db682c7229b574a3c8a2d8b99212171a6ba0a35a23b239155621c046e074ba45aeb58ad50915b77e53eb93a9730dff3f94e298b2744398b979f435895330c8a53d588747a2297b936d9223b7cb6c70393affa2291142b9496d092a4597eba0a8d2b448bb05ce0f1aed68601ff1758b55ae9924a9c777e123a538452e4301589a3d1a7b00852298baac192f18bf397f8a052e90d56b13478ce889fc6a84c9cc5d5b045dc58dc2fc935d75bb3e86e3fae7acb93177d029254e7edb14a9b9caebb25cbd1a4bef88a24c9cbb023175223d68feb9244174e6b77c532e47bd91eeb43f3)
(br 174
(pk 7 18 0x25eee0a4fb476efac51e2ee0ab9867fd740ba74712edeb168b691a43c16aeefb493247ae866249b9431ec5c6f8255f548f53ae5710ae47d9867b69b964e975f51e02da5955191e662f76d71af771a1958963df2ea3cf352411209b921cbb1136912fdf8f2d)
(br 75
(pk 8 27 0x359745a62e488289228fcef8583dfb16a4ce2865891c13577210c582f1e10f3f8b18f090cc5a536905b78bd048217857b177e91fa224810fe3405b1f3033bacb0c95d0e9bd4c7f3880d38932e5d9badb539bb371d4256acc83fc723f012ecdd0af616c0a39549120f7c165a62e4cc99760a62ea7128f12443ec4ecdb595da9d052730cf347124ea469c87ef605dd20804fc742412822c16837249eb8bf30dd66f7fe0ac9fc825a2384ae57e9746d6a798b8f058ec3a5d58aad16ae93dae59a128fed77fdf574dd2ed27db2e82e8f379a4644748ed)
(pk 9 29 0xb123a8f4db447f55827e808bc5db941175ecbb015e592b924a297243829535d05dbc7fc59159a070eae5a203cb08dc7f887bea982e576da65923320fec3f8d11e53ba19ab5725b77db7e6558a6aa82d54a66696d8923203d149ba0a3c2e57127bec9010a970a542a602db24d39792647ed324a3e3fd62520221c5eb1308bc1970fc66fd9d85de5b24051ed1179b6993b0cd2ef305d860921a0a444dc315cab5ba64b495bf40a0e33843a1887a204385c4ab8ea6eb88eb0bc78af76b45b72e4781374438ea2f01349c48a13d37108871ea4dd1b704490ddf2ed4bd82d1e6d028982b9fd893e6358084bbf1a10f15c2e03aa6d96891090654bbe8d6f17938ed2909a784c8e0c84a090c8a17854448eab0bce461ffddf2ad2cb610c29fc410eb2d1f9a1bd92b6ba2e90dec2e9feec5beb369ff8ff3c7))))
(br 151
(pk 8 22 0x3e9fae9756684a930b7ec56d541053d9f4fb042d3e1594d4e7a754b32eba0b7b80a6c13f5cfba24cffc18b1fa07a4c4384afdb54560a82023a7d8f3ffe6b9598a2b102b152663dd2a610f992ac1c16372adec29bfebb040a1d9f145d68f559337e4cc9c0a1989c9fa701e0d9a7b6385fd3e85974aea10ca91217754c73fa9ca3e992fb0dcd20353015ca6dae19599e8d72ea6c8a21d485bcddf38b242515b55056787)
(br 146
(pk 6 15 0xf1206d6523b03163d138cd7b9381227b209fccb2cd649bc5609ab6db93557207973eae46f04de63d3f88fa62fb03bf76bf6659f7cd2ebb8f4082cb406475921)
(pk 9 37 0xea084aeb35b58ae1a851e6933428745633b0e07558f6fc427bb4c7f7985d09d87bf051f6c9fa4fdc80a5c5a05a64577eb942766eb1789f161fcf4a4438187b451b3a60d5ae4bf6b108fdce52ba7ec0e3a0b8d509ee9b009925dda418d0902cc8c50bce599770e27d74872cd4c9f5211cac58ba0c17a3f482bf468191f34167b4682d7f047f032fa724c3d129b1962b168d055c91a84d92238b3dd38bca2e7d72fc9921c0dcec33e99a091ea0fd4dbf6f229737809ada77e3fbcc42aa17a35e909c2e85b4bd216e6afd561fcab2d4710e571fb5caa38d6ed70dfb36a99cfc4cbf991d413dce320780b97348f5cb49c7f55d3b5c7e3a865bc1734cbdd5ae32a4c734a36c4ce660c41e7d52b41383a17eb1d925385c13342d7437d75ac62b59e9f743890ad1326c3b26680e1661a66fc82bf0a4ce4aac422f0116b5ffe1d936cd027d932b92d774fbccde27cbc077f049fb120cb80f4c61f380d48bf067f03d1f89bf1ddc8a4bb84b67fad3258ffae3eebc797eb91e91504396192fffdf))))))
(br 105
(br 217
(br 137
(pk 7 26 0x11e1dc127432bb531d8fb6abe40e13d09d68afce199143cb9c993b648a6ae93ee9c45a3260b9c2e13b0e499647a096dbe4ede1ead7396e08c5f3c8a0c3b6f018ec840b133e27c5eb9424fb19c43a13884ed8701839aa7a938b5493e3b1edc82d50a7e4d270263d039bda7d3926028382e1b095ce0362ea714cf88eaa196347fd)
(br 117
(pk 7 18 0xaf4480f3e2bc4fd01ff62d04827e8127cc64fbdbe8920a1b5f04604ecdb0b5105a0c68765f4fa4e30f0efe42d1a4e887b6f389f46abd0b120bb9c9d28ab9f24fb0dce5127476d70bd114f24493a82dd77c928b453a70bf3e99539bbb7260b4366d618077d21b12dd4904faa53e88ed2224ea629af986da193890d9279f8f)
(br 102
(pk 8 25 0x52bf09aa8164f0d807f61998904c022f47bc66a93327452275d2bfc550a6bfc36079bc76910deb6a1a7157be0ec0bf4c368890cbe54411c4a8bac9621636a81d258854466ecb2bf0c8e425df11eec140ec7a787210a8955a7bfe889ee4b538296ddf5903b1d68a25a0278930d275161da219248a6a58c76bf03c791ed362e5e424db298bff492d54c9bdb527b2c60bd5524c2701ef94f760b62e0747c68c89a7ab4beaf2abac913172950bfe30d6c96240a0c51a1d29d222cdb04e0c97a2932e95701e45da2af32d30d87409be5a1c92da193c5cae9318bc9c1c0a53919f20e05167b5de30647ec9f0e1dc7cf95e018d77caf47fa6e24173e2f84c7847af550a57cb6ef872ab098aa5d81125efb682ec3236ab62e2bc0634b47dbb19e7)
(pk 9 32 0x29739ce5d8e55a16254c29533b14b898604664dd8d14cf97e2f50b670a4a73c274efdb386eeb4972534f3ec52b65173b74bf210425fd529cccc3775e7ed96b9224a7ca3df3be49fd821bfad169fb0ce38471a014e8ef898f3be0949827c9b624db82217d2f9bd1b6482638110afd893e4ec3277e7d1e2382c988f8703bcd861fb3388a5e235f7c824ecc7246e91657d3a2d2c81214ed748313dc10e712455f0c8ed3e8f6d32209d4b92a4e4eb0ff437f7eb409fa0bafce24953a4ec39bcf64eb6e98b033f421c64fd4f99c16f6be5ffc8bf876ce938fdafd69f29d00a84c48657ff5aafd9fbad6ce0433a3cadf921047aafa9f0b2f0497dbc28e3828ce2130d6a5f57aeb3ad275a69eeb093b9e45d68e17b2cc74b2442beb5df64afab95ade7dab8217c1608ec8e5a31ddffa3ba2277efc46eb8dbb1d03))))
(br 186
(pk 0 0 0x0)
(br 210
(br 137
(pk 7 21 0x9919ca3e0bb5457520cf26cf09c256879f14d89541da98f2bc2dd7b1fa4f4b753d28ac92fe1324e2c5b28f93f044a358594cce14d5b5e8ed629964a0c791fce255e131e496876d49c8f0706210d8ed4f3a4ccc2561c21b1378221db588bd3824f4fc936d618a4b19f1d84e33b54a68f73fd)
(br 117
(pk 7 28 0x5924c9da6f49da20b94edaaf4bd68afe7d626b98f279c7cfcfa460267a608b10d9ec2e87ab43f77c4e0105a35ad1450fefd78927400df8958b25b4ae03f19c586240f50f7256875788c4396c27a640994c3364b195c9d38b45264c9da9c16deda2d489df2d82d155eab274c6c36b9c63c473d)
(br 102
(pk 8 25 0x249870fb3e658ef27a493f1e4edf8f642072343ce51e3ed65f49dc6c93e892993e92e71db76fb37b24140845c4b263c47b7d3ec3b255ce73d0776bab1bd1a4273e3095594b314ff49d92d65775b68858d1e0aad84c932dbb1adf1704e304f9113ec3df9fb245a2c6480fbf1247d311a53649174a665df3e4f2662fd5b5e5b4268d8b492c9a70e4021223ed51da878851f76ad1335fec9592ab4d8649824d3492986e4a7c98ed55920489c0f69ac4d0e7669e1cc3b7b58b74e2d48872688ed2213c924e89f489dd5aa773b17)
(pk 8 21 0xef93e4f81591d8e2752747edf61c71c9038e2922de327efc12ad6193eb175b692634710164b1711fe48a4c2f698b588534e3f58cf87231f876ea343b01c912304b27ff254e555f808924c053253df30ed3725413bedf01e70b6ac72a607e9a39a792b11d9cf8769e7d3e82819f0483804bc9336e9bd88e4264f8d025ac580713c78727ffbf052412ef88e76fd96364b31e716d56b0cda7b1c67c42fdb7448c14680a3ca247ff3a746eaac2bbe52393dcd3cd77e052136710c443bad17edf5afd3e8063cde392ba2945170dc42d5444f7115ad057fb753fc72b549c58df16a0a4475b7c76bf10429aeaddfaf12e9c2ba91adecc9e168e5f9ee02251eefad402961ad229d3694d684504dfab54a37acaf2d14dd7044b02d7d5f91bb1d))))
(br 137
(pk 7 22 0xb2dd295383b1e7ce44271da0b9cda3f9e7911283374e3e53b40e4e09dbc49ca4e440ff9f2b3a5325509f54423e41afc83767a29e4c0f05cdd52d56b84acf1d8cee7c61d9f548c87ba1c9fb101776e7595f885aea47a82ae248de9f0352c920ccaff16b7c570e276a592498f)
(br 117
(pk 6 17 0x67c768277d240277e0df9aa4968782e24f3806c453abc8e8f7391702a1fae24ac543c0f68b69bc1c73f914e904769139dd1f6d1de872131bd1d5c473d1fb020a1923b6b451ec3)
(br 77
(pk 9 28 0x13f27378c35720a454e8d20a7d33a1c24c9c576aaf877df7d588438ea2faba905c3f0e13c61ea4beb12bcf8af1e14817d9f4cac5926f1db6a9c966ceaebf05bb468586b63dd88c15f51a49c58a6c4b65e5dc794e16fa3eeb48d070a55ec8b2760bb696e087649ef97e9923a3d864148fc5ce44521b99e49a7376c4a75b0934e143a9bb3757f54d674a364c013e4b7661b24de3b468855c49b554943a34b661b5ddf6166aabf9123417a96a8b045d67e539ec1cbbb209c6764c799eb263adc10a67c4564ea927be1db6ac5228b9aa4a66be0dcbd5a07a97c8ed1e267765dd968727d860ec0cdda7d154f3a3505923e6ed1f27021c0bf6ff81e8f5292148c987e7bfcdd016f15c1c21c92248120b0c7da133794f7cbb64b0e6f47ac976afb4822947488a685be2c7543ec5f918df491909e48987930655d3249b8a9638322c47c936a745f82618a7dfd3)
(pk 8 26 0x37c8b80c5a575f1098724c192428a7c0ddbfe0717ef6799a3d785d9bcce17af481ea16ce3902321d43adfc26a43dd682845d4a13bfc629239e83dc9e57ddb1993099bdd1fa711c570ca9426bfd4e0c83b1d924e6cec776b21d94ab84f8f08f4e1908b8eaa45584c27a22060ba66fc2529d44174ca714f7604428f6872bba3f1a4fa35a9ec5c889e94722ec31aadf14cbf098a31fe6191e8b8031a0d01abd5bf17354a67246b7830f84e9c7ad3ef813b5a9c1703b8581e3f22f8764884140e8f2605c6fea8e74d42ff96cc95d45b84d8d227d1be07e41fe4b6d57a640d4b89b438597dd1f14c78b40e1f6bfec81718a67d1a5b1399a4e5737571369ee8f8e4a66f5884f46fbe23d3964327bd3e7)))))))
(br 210
(br 98
(br 177
(pk 9 32 0x2991b8f0121c7b4a5de9531f63ab8993a2d6337c34a99063c9d169ee45eec434d808b48e12b43ee93f4e635237ca6dde704a5dc7b43a7cb0f53b89c26414c84a0f9394e47c49da53e436dd1d4332091f2b80c994e7605be84a435722f48fb4269f71349c9c76692648fa9c4894f50f128f04cf85c68ddb890634ad09d395d8bd0cd0fcef37d118fc38c1bf0094c8376f35ccf904a241bf63b273da8bb53121fd6afab927566234fac85c39524720c6977afd62982e2982e13e445cc9d1c9fa71d8b5222458b81276a74f8081c170449cd3053e4b8b01093170342905ec43594d23d2e45ca6f33096bad82c8c7b1c978a702b4c1118bca48e7f058a3f64aa3f9ec311a484161f71e725013f9f8c5cae4705daaff0117d88c5d1fe601418d1eca716911b9277fd8c7f37c0f1cac4c5c539729dc5e901cfb07f91dce2d05ca491275ae8d6f)
(br 159
(pk 7 17 0x72d1e9305ea65dd1f0525c8f525d51b7609023ec9d091976e9a42e2e4fc1e29b170edc42272edd1f6c3a4ca5d63f8260bcc5e033e2961c7d94579a70f7bb193f34582f5c559bf3e8f3f98ee4aa5d969870b232744d62fce2ad4c539f43)
(br 69
(pk 8 27 0x6325d3304ed628d5c80b5ae72aae5756248cc86662e2497a72089cb209e72458753bacfc6909232097965ac6921798f612eb5c9878ffa4fa34d569b312e5d5cbbec39da7e4ce70a6155a4eb0e19af3328d6aa7c915cbcd62934b83c4fb48afceb1713e9a49a75e36788c13657fae49d61d2ef3179c4915885cef8fd2fa6414bd28887b0e9372ca79f2752e6938a1932598f1c9f50d7f9ec5e9f10a9)
(br 96
(pk 8 23 0x4f8a1d3f276c3c7123e71703612a0a351eff81e6fbaca60b8436a67b7913ac5782ba2ebada46b3f05e0b89a4dff6b9488cdf3d80f16a1e84c0567271a1c4727219a4ccc4380a9e7c9f3acfc4388f866690fdafe8ba4353a4d1e1633a87b92b35f4ccc06da6e4482441488df23e09536b6e9a4bb1cf58ac2b7161c3c5cb914700c69771e410b1ad7471a79f0ac23f33ae1e455cc3943a2eb338857a6494df5dbadac16b32eae5f47ebfd62b28f469252a9bee2e69d5267fe7639662e84c4a5c7b04cc91d2209dd35c3fbb3898bbcdba04cb1c4d3d5a71a78b61cc5d4907fe09b12c635bc4c8d7aa7749c56bfca1e1747806cdff5698b90d3a292096d29e17a48d86c5b84cf71be77299361de8fb3407fdda3fef24c96c25bc6a8938bd3827ffdf)
(pk 8 24 0x20979e705b7612a69b05f76a5725ca0ac9aa91b0db5d051fe8d3910624794891be251aaa5747d93a379e93b22ef228d058952607dd802a697b317604d1ed56f97443da6e5a4e52934bb4ece5d9cfb3923e657a79c7d88e76aa5eedbab93584cf8d2379b3896f934d9ec8df624db172d6cca53e17187d5747cb21703ca49dbfc5a9ae24bb3de3cb63ed1ad50491f04dfe37cf706c13df1bea4128291589d6d72696daa29f7d2eb103c4a73e1f674fcc8764c96c9d49f74a482de3eca1c252eecc9ad54982ee2014ca4de94fb550cad1079f6724509876e243a7)))))
(br 185
(pk 8 24 0x16a125b3f16ee910e33b9ccb628f237f9e1fc2887a3f49395c8a1bb24bab9d56ef8878b762da588ad632c3773874a777d6c4532da2bf0df3cc5cc57bb355b042feb4b605d1298ceeb07577e83b9e1bb24d65708d2cbaeb8fac347a4d2e5d2747149048e75c64890bb9c17a8a056900ee80fefaf2ad53dc8915f82907347f0e8739e30f45afff0151ff634526936a45ce44ddf2d69cba5625743f3089843fd77c29a3ae45d749f54c9ff7662e6b3becf22625e6c11a3f4fcdbe68d2f0bb9e65b5d9a5b5e472ffa09aedaffa9972466b92ddf11886b66b410a16f6a3bcca710c4a3cdae22ea91d827fe569adee09ef8bab77e411263c26341d8dcf75d91d1a11b5e88b)
(br 174
(pk 7 21 0x3e8589590feba199061304c7826ff3349d24f7c0cd1b128f61ac412838a62cb82461bdf898dd820ab2098f4ba5855c103c92b101bb711796f1dd3972eb34b4d8a30cbc46ffbeb5f69099af93df43a25810efbe12325479c48b1a38a3d8b8d116972e83fce245178fea70266931735a9)
(br 75
(pk 8 18 0x58b49224d8742c3fb972d0482ba8d1229867df024fcbadd7eddf6822e90e099938b44d28677c5b489a4872e4105cfd8130cddb14693a9738c78dd827b86b82c5715fe29c7b44c5c698d77c0befffcdd6489197aa2cf7d922b6761d876e34e2d808ba0a2ead877651b047162e412ee2905f5624193d6d380925aedd5881eeb05d27299cb4dff20a181527418f14cd2bb2e90d9bd749ec7616d7fa9a9f24991db0c0283098c5d5b651a247132c2cdeb117bfe7b48ed)
(pk 9 23 0x4b855e43b160788fbcc16a62980f5b5d357243fa71aa82df5fdd94e5d50c4785c0f4902cb6fa27fe010953aee3405f24c305023d97608ba2c48df975e4e270dd39040bd7a5dfd46a5c5bdd3269c16b2bb7110786e3c7b48ed77c02a41875eb3c2c4ffc2bd5d828d048177c12a40b94b273ade092a62e85c49065d767146bbea70597548c3eb6b05da7da5a29825754384c8f0170a24ae97b120993d72eb3db6a5c3b82b15391412c332785cd35ed691cda4912405ff174661609608878a7ba2482e2991bc0a2754093905cd27137a92381704adb34c5eb77d89998baeddf5fc78b68da73fe9953b54efdf9d91a2dbdafc0272a71dbfed3c9d77d8b4c5d1fae37c39da1b974db7953a585d21ea82d765cae8fb4bd4d894b8ffaec16ba1304b0ce2dd05eb41f8ba86d31202d13d80f61996c9388a42dbd1a6a95e5c199c64c5d05e0816247f1e10f4da4cc3649c52e5d0a11d79520a8d41a724c5d5223cba340504531291fa24b90f3b0090d724eab52eeb445261db0c29f3a52e392483c21c7e482cc5ff647a9dc46ebff18bb791ebf7ecded77fcfe098d17ed4360d)))))
(br 156
(pk 8 23 0x291d91315ae4057f8497e4273e50f495662133252ceb44ea8beba94484ffe29a87b0edf4b85f6fa34d2218928bfe0793492fa4c6536e84a5de6b9128f91652bb593dd43c5bcdd545c8a976b8e5099345b4e37c25aede5385a0809bcebcd06411be533e1b81eff9bd1e8d5c8bdd6095cde69295d819c4c535a6f8b33d738c0a5de7fe9771b9f504878a6bd91332049c4d7c149aa6a720b7b0e8d4b9a462e6f8875d9d818363dc79e6cc9345e53e2f5c3a5d816282daff48a6bdcf38be3a847cdf298ea970301eb3e85be40f298bd65482d75713269afff1233237d9a5a8ddb)
(br 167
(pk 7 21 0xc6ba6edd82504535f6d6ba84b6274d864bb3b37c8a712fdf8b209fccb05bef740c89acdc4dae3a90bcc138497c19da065d4ba9318eb669a60dd885b5e6d1e705a38242c9a2317a6d8b82b82da6597ca6c8263456cca135e4be2f108fe472cb880873e6e7a700f0556a76d238be4291)
(br 90
(br 151
(pk 8 30 0x5719c274b8eb3e7bb759a3f88d657e2f087a7c37678758a2333ecb5c2914c68e228c80fe80fcd725c80e95f088745f05273ce7c0ff1c3c29ef491721d64b971176842bc99d492a5f6cfa5d62a91499faa044260c3fb8e8871749d5e3c5fa99275a6dfa5bac75d9ce9d509cad0609684a404333467c464502fd59125c97f048aa1629c4251fdf543ccb2e7ccb93a80a5ecc06d509492832069f6b88d8efadd5912c3a3e6437429a4e3058ccb062230940aad12c523a3cb91dda01851c6651eb9012d)
(pk 8 33 0x2eaf97615c74375dd95daf9b79a1bbe4bb574f8ddbb938f7c71ec3c9d8906ebbd4f1a6e51a145c896d629a41c06bb452ef441742fc8273439b519d777e5cb3eef04338bf738c0519f775eb1bf61b9b4ad8728ae608310ac1d2f5ad72fd764610446f62b6d0edd8d4f34acc16b8742ae4aa7f2b48ad1634791f72063fdd249906c84afd8ea07119771e8d63092c14c91f6cb42d42a315facc0c7750c117c2bc1123b16866c39c40f6d776311b5c573f9965b28812cb3caddbd335d7e65b19ee8f638fec397447f450d9521bada8690a9f16a4e2b6d3fb6732d1a7db2196296abbae91dc56bf7c9968d591d63292f07b3f8ad1a8f632eb14a5af76421799e8a3fa859ab9f3))
(br 211
(br 35
(pk 8 24 0x5fbcefeb45e2ecff9e5527d223dbe5ee79dd27d5f2ed9f3669ecf290e864abae7d931699e349f42ddc12398e34cf62e20afb1b6b5ca5f6c8163c4526daedb651e248f3bee7c61ed1226575388780b0e07acc666249fd5388649f6d5f0948e8653a4d320b9c432d503c7b126bc794b9c45738e451ea1592ca3af8ccc6e4d97f3c6d7feb7e49f8d0eac5cd797166db454e419f058bea603ecc56d71ed0d8c480ed2e71a65c171e8db902df4cfd506c6b902c1d92b80c820a666b9070b0e473c6f917128929c8b8b45f18f835328acd1c2fcf85a6464131e2b9145a389144a1705cb9325f69295d)
(br 46
(pk 9 30 0x6280acf244a11262eaa22e8e2ad90efb6a6e72ffab538bc2f2842b9c06e759aa8ab9ed74d1f65fe0cafe36d3d5a475b093069ff33290129b6c32bfc91538c97543a81e50eddc8fdd5be2a96cdb118157535aebb36d0c8ba9fd25d24facd552e09d31fba8cb545e3f85c82e72e67daae214d92c89031a4fe09da62e7a6ed4e8a1bf0464a2b53a1373968be550c818fdd7ccc5ce31a228f77e2c26ae9b645cfe2eeaae5561175f36dc8fe1731718baef5a6f87f452e4171fdc43ff38e9bf468fb24ceac3935f5ba2f83de909a2429b6d297688087505ae91c188bb8b8a7561d5be34b6c64473f8867b55a9c8e8d4fb451e197110981b8a28c5d9e161733d64b41612fa06970ca3caa02569fc5aa45710f1173c9f3fa3c2516a37cc4faf9a45aa1e5d4b82f720e25b7616b9317e73dd420b331201431fc330b47922d759996c38b52e09a7066a457da6d94b4972df39d243f485c3f6b159e66605070283c5a6db379804a79c9f01a704dc9cf2e72229894430e467c256bb3cc5c5afa9734acd7525)
(pk 9 28 0x10d7661c3b7e2f13ff40a35749558d1eb205e681cf6bb3e4febb8658a8f820be70a705a2a70121a5ce26971fb92ec861d4796872bf0b178b4328f63f318a867dbf30e8ba085aee5fa3aac0b658c6bd3acc69aeabbb2c368d2eea3e020659230c41d5ca344a412d2fe3d7cc54780b9c158b85e10ff446a44997f722d2b50ce21c8d3a3c1d763f8580db7f40717f147f4787333eea1d0b01987b3300fe90e092317e49e551fc5a0c86c55c95d8cc5c4a9701ee8254bb49f461ea57401ee44b1ac88711aeca4522cd2435923ae404240ebef9632efae3f82504754c9998b20e1c1202a42ba9c7824a6db4945dd7c15a421c12876634acc6f855cf3875087631180af8263c172906c8f333d1cf344865249e67895085862052c8b058947ae6340e8968f3a48245daa4888fb6d3e0b94e5c6fb6e26d714eec8e4886623b7d8714c58fb095663ab9cc5da1d264c886a6c398bb9e7c8ff35385e41532d02195dfa9b0ef4a133171c8a7b629de54ee78d82c2e1050c4652470e83ac9ec6fcb922a701c482e370a6866db49ec8ed10923e3e85acdba72211894ccc0efdad5e66c7738c814c5d775d996231c8b2175c7f7991c1ed)))
(br 222
(br 35
(pk 8 29 0x8203cd25b16cfb12f9388ecdf0bb1d1f6b30b32d120acc0904fe8f17d0c595f5d8ec898082e6970d1ec3a98bb825912f723e5c12b3e719e9b134e73f999e1d628878872bac9ee11af8fea420e790cfe12b0dbccbe0c7d89275b6c6071a4e52e02570370c257d17a84f77993478b9fc322b0751dce095d8e63cb367b49b0eaca0c69e910c040f09d67b6da8d37d651e6d5fa3d6664b33485d2e6d712c849d966dba70485f3dc8865b5967accdf2b8575f36ec9be22e172ccc8a36624c5cdb34e1c828e10c4958279cd87a916449a4b6bba863c4729348874caf2c384e97a75d)
(pk 8 27 0x1171d4a6b24d34ed82e6da75426f832c7713370e09c5f6634c688604dbd100449a5229918b9c432c7ce33c2dd88648b2c298979a3d49a32e46d7f94b6d8aa14bd3832538b2fac8263cec21a9b0e48a9c3323b4404256623348ed1af32ec67685314cbfe4d1b30f123ed870ea8d90f695e86708d99252b8fe61ec3b74b47d56b9228c9648b89c53972744943ed17d20c848fb5f82fb60490edb274272fb74c5cec59db05c67698bd1abba13010cacc4667b6a1a6843bd22198baca6a90b929db2ea6a5d1acd5d848220f21322fa2048c3dba0464c434d57aa60ba348ad1066f861e5219174eac3a5c520cc5d7f87da1acc45f6c696e9d8c5f45c47d0553274df13685222e42c4a347db3c5eb2ab1c886b64d38bd385349433ce79))
(pk 9 24 0x8cd1bb11abe2d65665526d8b9ce5a73c6cdadf23cb3d5530097c646d6929a7c075f2ecad5ab950f822fb0ed122eb36d37dae173541748855ed0a11f98648ab368ae5c948980a19ae121550c839a03dfb12a719e7f9f04dc82465ce8f0a198d5fd849c57662ec73f63a2b0fe02470950c3bb947865870fe123b4ba3c2e7c2f19977ce16bcd4bda754e3207dc8875a29c6cb9f49be4fb893eabcd7ec932d10d149fc393e530209e724ced43c0c591d528f5f0ed4e12235962beae41261e29a2e2f8ccd5079b6e21da08c80e5d1e096cc13ce11bea95d14db65726acc76bb10864195259a374e488a62482b90cca54e3b2b9680a863fcf891f318bf3ed0bea45f4303d662094ab9be16c559cf80fb5ae219fc55a1dc8330ce88065c15ddb1f9d1e53bf71a15b439d8436aeb309c8994866da6f8df48a65aac75db9c48534338b551e8d1dd91bb33)))))))))))))
(br 106
(br 152
(br 154
(br 166
(br 174
(pk 5 15 0x2fe8bafeb36299ece5febfe1cf1fa52dc8af2019b80cd29d14c92ace299ef6e4d25cfb)
(pk 9 37 0x396526f09c0ef361dc4ae3a84ab53794830eb944d94cde641570268dee8473aa371a12198559d5cb2c3ca4184a23c68487c094d0211c43b96f52944482de936551b8ed208bd3689a0c6fb31f8984d32506cc3791277f91f09b7fa4a0e705463ed9527da19ad57f9489add427015baf2e18f723e8b91b2e46cda9a2b89036bcb48a3dac2ca13a5c04820ecc78b86af09470fdb2ce6f1e28ee24e92ceff2ca2e02a624ea6521f675799b53aa151af33e135cbd31cbdbb2699f9eccf3d2ca9824e24e84ae5ad51ac641f5026bfd94a7ba698cc535d0249a3dd3029701affb37982526b0e8d8130cc92825975970c8b9a4ae53036de0929cfe4824cf9f53a8e1e3f6511831e855ccba41b34b89ad2038d20cfab405e652e2a103612aa13ade2349887a8788fb9601571bf74270cd8af305d92ff49cbad44e95fb4a7cbab370e6e012b93a165d61cd28d83e4e94b9c4c3eeb8981b095669bdfcd3034514cf738b91704e7bf2c899c4d34d0194c8a5d10f22fba237a7b44eb24e6ae69a59b40efcdadd2298b923f10f11a6d7f61652bfa9a67304c0974d79026da4df5795fce24eb0ebf652e94c7519a5c06932eafd8d2e02fa715fd7927443da5e69f0ae7538a935))
(br 126
(pk 8 25 0x36b1b9b6d275909d629350b263594d6499645e0d4942f529629adbc71160b79894064d2bcfaccc91bab3472aa980d353722e04c04da0b6406df0446ed0149b7cb25224b2537f228474e961c39c9efcd2529f287afc49b40ded89bbfb32ff3422b7ce2cd1c3d8f8df840d923ec2e3092e8a73090b6f8e5111bf6a37c4e0e937d62db1b2ce78bdc455a97f7b8f4b382bd554bfa5d348dbfc6f853d1b5d221ec511f825fe5e6366fcdd9a61d1b5fc6f6faff713532dccdf11f617e7)
(pk 9 33 0x34d2c1a3602eb5894cdf29a09c5c898c3cae9389d7e712747daf2026faacd53e0b94bbc1491f6905c46a3b7c6ab146f9c23e532879f7437cd5de75187e79b86906cb13539d3acf0d775e6ad39cf406cea50cfa6ef1553bc495266a3ec1737f243564a683563a87acafd56dadb1d4a6716549a926a36bfc4d77aff46c47c438369bb249d58a2e1255fe47c3514f384edf58a6e8d935928a1cd1429e750a4a3a8fb22e31a979ab5ee294d46ca629353ecdc1aa9b2c91f72543b6bf4138dfc30a584e0ba7d92717d46da475030946ded930cc0bf9ac6cc534dcdf46c1702f7eb2c9269c496e268d1d5bc576e8eb736907c0f4f9497f831f68d87b92393e55bb622ebfb266d424d36dee5ffccc29bf8eab9993a5791f66f8f5851b50e3a8c3a9be0bb259c93eb9a360a2331ab8af04ef05c1856a3588467a67b98e604966904e7ec215572683efe7743a847922c3aedd3350ccc4ecacf3daccae19828e7f447c1f6e8ae1700b48df9f315ee1ff786a0c2ca1ea310e025753ce3ad64ae0393739a80aad662beda847b9bae395537295fe689)))
(br 133
(br 151
(pk 7 27 0x499a60f4bb159efa2f49cd6b40c8b9c4f656ab9671b8f8578a12bc51db653017d0097ed36c2fdad3ca226b126a7d65f45e6b8d7281b52a92ec7aad3130bc9fca65da6d523d591b89b07f26d8ae530cde73e30f61db69c9336e5c205c2c1756c27b632c7e536f34faec8af11799ba329ef35d3edb58858bd64bca9651f6ad0f5ee4c49a4b713389bf7f)
(br 166
(pk 8 22 0xbf11f6bcd6fb5e47546cda6f82ad0e5c5b6535fc36f1a4a53ef0fb3b63e45cf673b1b89adc46d75680c580dc48db1bd809cb9f1cef756b24e2d7531c66d1c59d051b0b27d254e91c5e2a3bfc23569472e829b63550f5042cf341f1bf15a71bf93e2c388b3abbd79595db6d48c55205e58ee12b3c9f38bdbcd649f162fc5828082cee08e394bf6f4d1c5c9702b3cf495f9e75e55a4e91ab1b86b70579d6e12b86dd633ed761694f4d9357ec945)
(br 167
(pk 4 9 0xf146825169b528cec298ab4efbb)
(br 126
(pk 8 20 0x18e0ac8229b1c40f262cc9a5c11b101e2926069f3524e94b343c93c21360b5d3666d29ed852fb629e526fcc9730c6f398a59933b019142a5e9719db63f1e85ac93f8c9f1d729976be5480c113db2b0a940bed894529dcdf127574b8a4d79c97f90cb2e76a673b0c574e96a93c924d04c3da1c9f0792f62db26ee37f39ca41dc1f903022f71e59a234d9368a17d18f49ff314e34981)
(pk 9 32 0x2e0182eab52b0a5c336498bb4eff3336c9de76c31dd5e37d4a77d832b9a94a06caf482eef55a776cbb7982e961ad895431f6d3a9f5e416bb6f935e25351eb817451ae3bfade6f64b37c17bb1141a369311be859c49d298d4aa4759ad2c40a177f9c49f6f82fce0e7bc75649be1dedb5cc9d336e7cefad34cd4a60752aca4d4671bf87aeb1af5a974fb74d48af95bb14bc9797916f35d80ec935621df88fa2f1ccf8fc0d9ee164d3cc8f866b23d2fe275886a43d2f407ba8df3dd8fd85d6cf5926a87a5c9f3b18791372510f68ac4c2ae4fcbd10e45c0da4c7556fa4164d5fafed107d62576149b889f061700ed8a3226bcb4cb879bfce97ab14bbcc4d1606c6f9d543c7a619329b6ce2b20bd280367f8b5c9bcebc8ee0bb1aec751eacab41e569c46aca5373ed018eabc88f92e571d579bb11eb51fe535f8d4776df7a9)))))
(br 126
(br 151
(pk 8 30 0xfc2413857f0b6b9ea7d62c6314497eb503a2a914e8d4202f9e210b730f40d42c61645a71be6284814f42c5c3d4825ad1d988173b9b66e630946db6bc94c77a7028fd14bcdfd43641e891d4e2daa70158a8d6a4578a84db3ebfaa9653462896d78b5c9aa15889a2c4ab20f1537268132262b635fe5378a8587930b34ac52ecf01f09cc25015fca69405c48a74abfd3ea1b335d64770dc56cf51a9c727b26a84e6b129eccb4299f53978c5cf039edbafd9148ef166a843dd5cb04bd97e7901f3407a529c371a82e5ab303c2816c8f6423089c62d40e14a66ee33dc7ab2a326ed1668e61b54fac8b8205d620b7bf3)
(br 115
(pk 9 25 0x29ac856780f4205c5518a7944d285ee5a093d1c7cf4d26173a4dbcd0a62c9c0abfc4e9f2dd4794e3e54bf35b09ee734365ab3494f5962c9a8c2af7e588e5e039eebf17b0e6249ade8426c6d9be21af359e679ef2508853038ecd6b5f9610a54f0283d3e6ea8f81484c27aca591ee1c59089ac99bdce2a4cc0adab3738a8f594de12171e259c840ecd159ad3eceb14732aca450539c2526b2c567afd878c24a2d42a68fb37c8a0b83a51e3651aab86bf2379a6f316dc353479c61e6f49c5424998e62a3d7caddee61e7c26856d84b0e5b9e9cd94c30c8fcd98d39e05b593007b319c1b30dce092a5bd095561b33cf7730b7928af3dfe4e4c5b53168c04f9150539b29788eaf2842b19157ecff1294e74737954f7cde5bd847c64d24f59b08273c2baf5a914710a1395e54a573934bc0a4717914de2aaf33deff2631379e4e37c0b9c5bd6e49d16fc7b96e56c8b)
(br 111
(pk 6 18 0x8c2476bf84e0ad76ce2a06b3c05d1dad9a25cb6788d8c5a4552b6b0ea45e11d085329e428d)
(br 109
(pk 8 26 0x5781a5ec612c1b59a44506d9273c2f972d663ab6967589c3538a514497e739f2a44c9c17a9d71140397045a796758b688ef7e750abc9671ca2ff4a8d8eaa7388d66c3893a6f9d54a4503cd2c973b78e75ab9619acdb5954b3ef968764b5cde710b9846f985c4171da95bd7f128126483b502e8a3aa6eb353af2daa52754271932fe37cf74711b9d9e23eb8cb26e7788aedc098de935fdf22732a92ddec9b2f2261ab29eee7c21bf2659c172ea1f35e224d1cd7f17da9694ee76df3)
(pk 8 28 0x7385e42bfb6c0e93b3c089519e35cce725c55b66182e8dc79446f8a292f3e6337a9c0d669f6b08db40b3c567b32c0f1a9bc6f938ce9f17e35fd67e63589c250d1f1c6b59324cf424ca51b2974830fc07ba7ab139f3c353a8cbce2b7f02fb665710c395a32f6b0ae339fcc5194dae4954b3e12ce9c52e44d62db6788527e2a43d6e8915a6eb3588f2936b72d9ec67304845b4254b92f1a3f3d87bcbf98e78d2ff90227b49b754a2d17abc7a1851562198bd4ad76b69edace9ec459f4bbcd49dc656b0919c461e7e5b4f6f1630a87dcb0ac9cca9b1d4425e128253f2644d3715acce6f3c50f4282d7381c55c6066fca16b9d8a0719cf6e62ac691bf239d7e0aa366c6f9994f56613421c7283e2949908eef14d)))))
(br 112
(br 181
(pk 8 26 0xdae7229b5ce3a45ead78a9d7f8872fee21bec2a2ff71caf35917bc48e5a07ce2694bb7461e93853cc26a933ec353b8bfe5a11c7ac5e46f933274861b02607fa8707c29e119a81f97e75390ce33e5fc8a356ba36ebdc88df758fb7998998df8ff5bbc57f116ed4e5feff50b5c4827ca8f4aa8b7f91d9eb165596388a96b99ab4e775acb7c496848ba4fd216449ed84d595be2f4faf2bf8b4f6d332a7b72288ebbc3d5eb7562f122bd239509d473aedd68a5550b14cd1feb7238ee351682dbfadc8fafde2ffb911aa99948885bf75d9e3ecd73d758d46b968ea3575b7ccf16a58392d3eb2d8f865e52f32ab4968a6bab58af4914451a9c9c5de4b5083cd775b4cee0fc4d939cdf5ffcd67328bfe1c3987535937b680f9725c3da1f26af1cf7f3b80db890c4fdfd79efa5)
(br 151
(pk 7 26 0x9397c29f1e5c4bab1c8a0fce479472c909be652f3291bade23b8b39f73087e811317ae083c4e4df9329ed589b774b3057f67b1f1827015fcada76eb961fe78067de9117c4488209393552bd25363afeb3539e837f69aa7d4e2eaa68d888d69e435eb23aceb93631f898d3a72eb65192f7833287067ae126bd39c5042fdd4fbac71e5a37424f92dd6a5598f51bf3)
(pk 9 31 0x77a84a505a8d21678159cc67e10f58ea12a7cc77f237311956793a357f0ccd2354f8ed6e06b31dc7e50cda4f4eeb0899e2404e16b873d645f18241ea51dca8e64cceb1189c1d71c6c690a71a968e4975a0881acd62cf4f9956342052752afe5709930975a259f839971434e3539c5c96470e4ab344cc750957f46d4ab309d3e23f314f8c461c896b967048ab99d65e639732cd9c97cc4cc7725e36a509dac7a5694d92a5639146a6f95af123a23ae4e83919b88e238d3b3cdf52b1fd229e36c6c71e5956ecf6bf39d62d2f309eca72acb4216926eb03b1c6a78ebb9cfd424d89d964e2ce349cdd9d7e7f447151abad8dae3cb9ec8f649896d6e88494f2f314aa9c45c6679e42fa53ad670af89d65e5ec2684b3b211e53c8a3bb3cdf28474c6c395be582154fdf2f132c9b231bf1413b4c5cf0fc3f12d77332f2cdad77384e5f6bfb0e07b96cffac267c10fd8cabcc9b3dd3)))
(br 105
(br 181
(pk 8 25 0x531a97f4f93ee34e0793eae059a9d93fb60b9434a6f377682c7a8e1f40e2394f0bc27bb5dcb1a88a7a3dce207948fce635da9db6e585b688a0cde93b5da64779fcafd64066e91f07f93a4dd2b9beff2fe0406ad535e5b45773d28a71fe2fedda12ff8e325db5f8d7bc36c3e5defb108562b2bf0b238d5f7343383eee15fe3a9bc5ffce0f062f243ae8220eabb8ce5d39cfde1d6c40ba99ce0406f62988bcff4bf8d7aeb12beda7c236b809babb5a739ce72ab72cf9c57d66b1cf72c76daea71d5df7622b09ee472ab5fc4b2569d4a1d790453ebb27d14586a47fde5f5de3f53aacaaf16bdf9b65d6bd089)
(pk 9 24 0x498e619bdce37ccf61ddc16bac44b05ce5f598d8514c661b2774c61f529c5b6d73bd8edb5291c76828d37909aea64e8f7bf8dc8f39864558b0da8b1c7e60412c25d66b3d4a7bb5c582db6ca5373a08f208bd2c27b9c54a6eac43e06ab66813f2074c15da6fa3907c0f7784ee682b134cee629e86f85f9c48245a95e66a1cb9b6c8edd39eac42c6da06d7024dfd26f03b155a4b7987a8aa10b8d8f72fb61c1f5284e06da77aade9259eea5166babc46a509c0ce44277b9cf961c1468c3cd3bfe82637644177af2cc5e38e6e479c8d4b36ca63250954adaca4b47fabce28229e5ff372a8e28d9a9b77f378ecb4121b63a74f5dce9f17fa5a84d71d2699dd98ad4081ba58445350d912da79e258c7f5f72255b34e232eb4d69f2eb09567a55d93904b1b5cefd3fa3e58408962daec6f62ff1cdb6b2c91d976361f67af2350e7185c10e76bacb3d848e0da64149f68b7d18fbee3655fc7b648936cec82ae46e6e72c8ec6352baff1d58a071cb5caafb3e799b6117d578eed769ad40bdc3ba09a7e21645bfa7))
(br 98
(pk 9 31 0x3e46917ce938490db6472a9b3d38d6ef633531ed33fc5ee73874bc45e147101cd6fc5f9aa9d1b358586ec6426788a347efd76db0e90b99a5f9a91653ce3e1b82a870df7e52afded1b66de6094e178de5a934684a7d3723b4d6af755949143e2365ee5a958e07292a97e6a4523ae95696179fa6c8d114066a1720f3936e70a1aa907e0a171aa9c4817228f7af4b3a42e82f385affbc415ff2f3c0b6681deecf1ee7e6685294d956257e45258f72096aac3a48adabf8d3bd901d234b379c2bf67b9567796b742746d757902838738c5353df8f6de63213bf4e08fd36232594e105fce1efcecf37db7769b0b1569617638d7285da706a34831db74dea58253a1aec469f29849dc7e210d728f2f12932fd30a292e713ab7d34f3dd1b7b2ca93e9085fa7ce38cda68ef45ad)
(br 91
(br 203
(pk 9 30 0x30d9217ed2e309f9df4ee7b40297227b0f1b4cbef228eb2f4fd9878b3b634cb7d5949cd2d1187f25133469790d8e797a1ebf9b67cfa864fa4d7f7ed2e761faca9165768ded66ab4bb8d2285a4775915ec3f46b99de867dc54b804a67c6636c8ee71592d7e2f55a5d3fb428bf59da3ed2ee762a362b3ae357f00854f913e58b2199edd6c257298af6896e8a10502d9cd5d9ef047d3f3e94ed159adc7c8a73b5db4e21542bb084a709b72e05218136c136fec3f6ec683cdb538adae61bb1d90ca5ba4536d94684989842b272d67bc7bc17591baec50bc5b84efd30fe7c1233a91d95af63711b2e024bc158a4edd29096f1ee472084ac8dc821384089f8252d26299f05f05de66f891c7bb98fcdd53fd1115adc7bcd94376cb11c47f1bf12d0428cb59d71cb696e9df621237d3a4d063419f09968a2cbf50839eda713bb66df78f7e78d2359a72fad323562166f62b49633ebf9de6f5da9143de867bf3029b412f7297398fde71b29f39f082eec12962588eabb28a22bd871827beb20bc5d77e03eb8722ffa25b5eb4db0939da5cb5fd3e44cd6c5735d)
(br 114
(pk 0 0 0x0)
(br 210
(pk 9 29 0x9732408ece216c25d01bb6870b64d270cc1747f95c0e531aa94163f736997fd903d628d9cebb24cb414335935c5a36571cce3a6619fdad212fb5a53ebff9984ebbb057885afd6608276ede7ded308ad304753892d651b32dbc228331173d95b5cc0b140e39e9829276504eb5d02e2c0173b4dcb7362829cf042d64175fb27bc48045d3dd261673a5b4f69b55c8d1e2de02939142cae2d79ed67cb806fe6dad075453dc7baaaf2e73751cfebcce7b2168b5df782db55a076987dd5955651fe0bbfeb80779f88d6fc738136abcf9a6932b8750235134e49af259087ac1317e6be66499f845cd636fa594fa0b8bcc3ec0996827c49305c53c1a96b48e60f115e6040bfa423e9d29b5965c169a9c52e57d111725cba9a4d54c7149a7de3620b41613db45cb34a7d2e5352dfc4eafde67baf2fabfacb5d76ebef43)
(pk 8 32 0x7589b22365315cc5ec21622f1b2cfd46b6d7f1d43ab88ae9d1c4af4e36e4c1e9711325e0cf8aed236ecd8819b7f44b1f3012220bf788ef37d77a904b6cec5a2c9d43a89054bb753e45d84cbd6cf2a825b69c7675a28589cc48ed1de2e58f79d6043dcba02693ca5db66ea4b22b763fc5d75cdd7b79d68055d4e616fa2f22b2ed1680bce944b9bee6f359168ed1b6d29e7))))
(pk 7 25 0x1375337c2ee5a36a51d57f1367b792ea19e7d0c0b8776fc11bf94da8219b88af4e29cdf05d0d3a13b05345582e61c1e7073051477a1f98d7219a3ea53dc9d229357f539cf1bfa3158636571d4cdbc94cbf0ba3fc8a5d5de9f27fcd483ddaef0926e30f55c10eea4a637c067a172af9c3aa28e69a73fd0e7cf4c0cc9fa76d2e9ae9d2e60a539099e7733d2c19a5e3652f3ad))))))))
(br 174
(br 137
(br 154
(pk 7 26 0xae495fea157bbda5627b50ac91361cae43b740d3e3509e348f57c14a637dba071f60f9b41ec38134dd66350acfc105c29ef82e5883ec3b4a7ca621591382fc3948273d1627eff2e34beacdb5c4da1cde532f91d6473c61634c1a70f6220d443a94f86b063cbfbbf1b)
(br 105
(pk 8 25 0xa429065324dda84a1c6a65e58875900d420f72c4552ab82a9cc30ed4d959e0bf7853dea7730e65a3e0c098d5371df3594ee639f7a972c43cae530fb2cf83e732b8d47a214449fa752a8549c4a60ba36b2e278715d1bd0e03e77d97960cef574f8d41703e08f901ee6bfd4233b2f781305178ec0ce25305d1b6871aa7ec445da53827ef6f0ec2edbaa103cfa9a746dde295730c6ab12fb2c83c17298761448c2576ea93141eb2228b30c6a71528cdf785f4edfb6d299bc1718760b2df1a28b445e74a7c6a9b9df13cc63be3e0714e947cb1a2bf6537315cf75392e509c03dccc676a1c0b42124e216087375cdc1fef9595782fd8f)
(br 98
(pk 7 23 0x5d9117f60a22e310fe5acdb5ba4b8b05bdc1db4b6b16c8c3c4e366870b29acc0c13dfd3e04e9e09cb1a4bd62da9f5f308905c78aa4552239185e0b45cf17d1e7e31f2db427291f927a9d628d8581c259a7ba3d8728cf617b11acb74caa48edae26129f1ee3d344ddcb65057fc0e21f8566da5f1aa3d1b58acfd)
(pk 9 29 0x32a3cf661fa694f97ca6a505412094e2ed14bfcbcdc928d82e36c121c0f2987c30a909e0794eed65130e1fa1cc2a46edd03b5c7e716281e5375887656d9f27c0f1241a50d2eb7fdb54a08439c43c6ec7e0b8481b6932c520f46c69719b8974a1ac3e86d0515cc2314cbaca0b6ab8b21f2f207b9b751b0b0e7c45276a538987110c23f0f88c768add7fcc22df2535952c780fa9e6e2d529ec439c4cb3c5ca619c7b47b687ca776b2cf65fa06e46ec88cb22e5d940efa3f5e42428d204d903df53ea4d4be7782e6977d94c47c6abca95bf193e2708aa42705d112ff1b0eb5b92dcc25a2b34f77594f281c0fd9c53fec7529a56f9e43633b64ef184b6b94d6ee6cef89056428f6214129ac4c07f1c797c0cc58c576338e7e2123b1dc178f85ed9c5acc1be5e41b2598f2ca9c633a2d9e5f63b84f05c207d249a3ddd0d2e6b221e5d8b3797d9e5305a71551ff543cb))))
(br 112
(br 154
(pk 8 26 0x6392c98b09495efe6facb357335fe8d8f0fa71e9bf049fefb2a8498b1d173ea0b68ae0d949709da45765799be1f3e81e64a46cf321d61e20b4d99bc4bb7c54464c4fb8717ecc0d067d1434a3637c4a2aff4b93a391929c3c031e33cbf87fa28c949d6d29bbea11c93159ef14c8da2ea11928e1e2794e798f5959effacd7f98505951b4b7d24a2bf6396694e6e093e80f4509d628d8488a0dde975e6fe5dfbe22e391b38788abf94d66bbc11163c9b99297767d7b1f0df3bfcc2660f1928fb0366f5fe8f1be25140c9d1c94fac08d147db7c9d3507b1267d154e128d81b4fbf8d54239657ec491ca39ef11)
(br 181
(br 157
(pk 7 18 0x6bf301f8a639f13303fce28a38a2e7d8b4ae1f80f2bc943fc2dae66e8b537c39e3de01e048add2b8fb38d288bb19d9df2f25a47350d5e3ae1dc0f01f62af591d88b87caef31acb8719b8e20787c0fb7d621292016e8df575b866070ee948a971cce20fd8871bca4927b224891be6b7f)
(br 160
(pk 6 15 0xdf25e6ec3b7c43c07ba22f2e9384f29da4ae03611f6898038455de1984f3497d8fe82a7d9aabc30cddf2b3f41e650f5a4e34b7f)
(br 171
(pk 8 26 0x153d7f1a89c1e01e557f3d67c86ddf78827c6cb0f04f35061a90f1d93fba50f21cbfb7d6ecd63bc51107f961e3b5cccf777c45355953835711c094e5e74477fb019be014777d223e9f6f15fdfb53cdcb35e61117c44b1dd77c50101fd63bf151c6fa46ece58df316ecc2e6b20f07f97948b28df351daffe4a10f00c6dd6a712276b2d3d709bfa5e248b367c8d8272fbe80bf6230873d114c9492bd54379592ff8e5e522d10784f49)
(br 182
(pk 4 10 0xb0e3b9f0303fe8784e97a2661134963697)
(br 178
(pk 7 18 0x37d5e0c5effb1d429b8df396496ff06f54dc98889a5dcc9707a28efb6f81bf88e55d71ee9b8df62ef7fdd826613c89ac83348ecbba4a9bb5fac586f92b5caf3b45c5522e13c9283fd8a66d7586d6ef111773ef8d297a51bef31be07f14b1bfa2221e0f0379981b34961e97125f48044f586dbad149)
(pk 9 24 0xdf7134925cb49d171c8578da4ab11a6ff03f871878ddc2c622b7de66902ce81f30f2c76438c5456e808f5573b79bd82732e22078c5c223787a2221e2ab7c9898525ae7b98fcdccf12557806ec0d34b0f84e7f4bcbc40c92a763abd94af5ffe80f01248f7c3bad544deecc635e1737a9797ab2c731fa26af30b0ec794af5f2febb37d7967add8eaf03badeacbf4bf81f25ebfe0cd37901fea922f27271f34511163961eaaeb1beca72bce6046ede68a79e74afd12eff4c2bec233983c94f17bcfacf34bb4f5fe3583daeaaca8bcf861bf9855da6b106ac892bcf9857f6ca59d71c65e9445c92bfd4aaf63bd39a03f7f2ee8da2ecd03c6fcdc7d81fec7cfff588bd92b4f156f29101e7d65b19376b1cc8aaa7b0445f7945879afccd724a912f21eb2bd44607d779f7d6fac8e49d213b5d373961bedee58d2857c5019d8f753990d8871143fc7d94a0d93327c86c054e9282752ac476020ff2bfa6fe22bed789b83f7926f4a7309ef363bc4ae24ece91be4cd5e10f494a7f48e291ef824b844e0f81e972955c43c6c9b925cd47))))))
(br 172
(pk 8 26 0x1f5171a67d3f672f4e67c9dcb389fec0f02204074be8c11a52511d3fd6b11e7b595a2bfe327c697a4e2a1ec77f58b89d293e4bdfdcb713799a1ee668dee93e024966e389a6c8df0567d1b07c2780c14ddff10bc48bf7c07afebe035fc073ef375ac97c0f58fa97f1f57f13ac4f665a3b1962be72f451b022ff81b67b2810089e5ffd5fb1227d2509e97013dde24fb7d3752b77bc7122f1e0be25de8f5fd0595116b1791732b4882d2bfb34738a759145fe1e22b2234f98f7a7114eb5d479669efdf05e8ed7fa59eec12ef0364e95fd1e9f38af2b2dd75a6e3deed4c3895518fd77cb3b89afe8d94d94069f4dd6223d39d624776d29bdc78b4cc772cecd5bfd3eebbad2511c92c454222e02496ee91)
(br 91
(pk 8 21 0x8f759b3eba0bccda200951160804b40fe8927c5798da55e7de22857451695415f0b57f22d39376579a9dd8088b5e6b77585faeff8150b29771e13f4131ef8f2666bc6cd77dd333d3e32c21c1e8f3cc0922542d098893e725efa73ec6d84dac242097dd10b58b04da12839d3454a2d6177a9cf4a29b73ad346cfdcc4752b8b9621c6fc234f5843f7c46379799f04efab821dc695142ff761bec64a587bccde977d14998b0f5fd8f91e5a529a92224a82a6398df943568c78d3de1a517e749df49cd2a652d393e9108bf2d777f1136112d14715da2ea51a97f53758e4a56783c0d0e7cdc5c8f528e64cd84ff3a653c5a3063653a0d997)
(pk 9 26 0x39a9c13438325f29b7e884913d4fc57124b92fdf25fbce2e77f9284ea364cef2af131bf82712489a4e229d39de37b44769f3f7847a713b99b43a965cc5938e654effa528a79dfea7aed8201c15fc277afa4e2612d0ebe04ed25a01fd49dba4f9bd7cbfaf203ef8bf3e035314ecfbc53fae517dde13d4e8884e0f95cb44ff7a4ed18f09fc55f317ea089ba9abfc51e24039f348c34ea6911310917cb40cd5a57f2624703612bb75fb038bdf22178b44b3488f54e8888de72fcb7b2974cafef17a4e125704c6c220457613ea5f35b4c37d96670f236bb37b0f371a43befa5d2f47bbfbbdba1252f7da9d7704465fc5feee5fe85ec8dcdc7befb5c6ba848ef6252200e36c39dbbd66b752bbec468a411e8ab3d9d652d0ab2b3c46cd9f1cb7abdf99f5ea7ee084f597fffa3c08f480fbc1dfe89d1b3971123d14eff51a53a097170ecc512237ecd23f6757cd6f603b088de95b93aa54fbeb34c2e5b44de128209cc53e2727e5e90d813236b35b95d3eef939cb213bed209348847e3d415f1960beb5d39de47eceeb61d76b1348d45a0eed7ef16acbd563f49f3cbd24881e4cccb2ed351f)))))
(br 87
(br 126
(br 51
(pk 8 21 0x3d2b6e8d5782c281cb78f0f7d59a16eb82e472a690d825a9198726978a1e2caf8c0adac3058112d45852c4f8623178fc08859ef943bd32090e698382c14b486a094b347e658eddf093d3eca5789bcab425092e8a3dc58482c282cf40516c305eb96a2f379182e0a4f328725e10c11154a6f1681cf4efb1305b356a2324f019f31b2cb543429c880895178287a0ec6d77b)
(pk 9 25 0x2727cbfa7f465ce6570bfd584f2e5705cf88419041c978f36a5ca1caeca358da344defeca8d4f9cc464683478123c1acba3dc5c4be8b59560435ca451945e9e659a2ae41a714e2dcc3d41ef9569f066dd33c45f1a06e16e2efd9cddf658de1c9725c5b181e35528082e69653336f778482c3f1edfc129a470457db199d33b140d11996cf013d9278ab340f3e66d080fbd1e11a940d0f786cd3b8253e97736573637cbc45e21da60fd1f1419c5ee99470cfc5be5a60c0f11b6996118776e542369b180cab6996c5478342b8b03c46730544665de67c491e0e3985bd87bb7137c46a39cf2fe2ac5679ea28546b1261d2781acf7cb45b4f6658f1088dea63eef34b36bd481eb9a9d4b6b3a6663ecc3a0b2a9d2eef9f093793a2b0a48fbbe4e8346c14a70d))
(br 133
(pk 8 29 0xe2528e037f5d6bb93ac387ac311e94de488a69737f7ca12bbdc03dae249d5394da26f61d2e273acd7a1b73be5246099f636787a52ddc462ceb2f6557a34578f13e24f5891269c2c48b892ede68b3f0ea505876c324f7cb7af3be9b8d54a023b6d57bc7ec109226ac61ce4a2b1acb8a40a08a696fe0367c83df3bfa1d1a05ca492245212cbd677dbcefc790d0fd484b92b282587f4a7da9a010929e7c4b9bbc41fa6827cb92cd10bb6bbc593edd1f88c544da77b0f7d16d1dab997e82c239f61ce2976d34409378269f8a659afe20be4a09efa3412ae656f471d676d12667d153eb44ce233445bad9542cea933a63efac5508abaf18240bba0b949c3b73179d28d630a81abbb)
(br 154
(pk 8 33 0x2625146a536995cde4e88a0cf0f0224f1634d9c119cbbd7a5c7e7b82d2e9a22e78f642c605898f0f59983537d9e7a0bb6a3caec6af4fa91184fc7a6885a6c61794bb950072e3d1490ec66f0f7ad1e0275ed4559b989a11feba1124241709e365993ea4da0fbbe9f4790e3ec9d14d0b194cc3c146c0348705cf61de7c86d1b20d9948934203edc1f47896986909e8d8090e0acf9a54acc18d2e635fa5fe2991f71327c0d9a4a69700e50e4f4968210ee62589c038caf7f17f834ba74538d80769df1ea5d7fa3737236dade8da7)
(br 105
(pk 8 32 0x6e10bbe5bad4b5473db596b427a6f7597f076871ad221acfbd6fd8ce04d4e3b2b9bc0e0b94dcb3d1f4f7c4c33d822243acf52428a4bc03953e528b558c7f1a34131f777d0163084c7c65a4905ca65fc49422ae5ddbedad0e15eeec6240508b70f0159ac732c23a660473104c68a67cab5dd8e47057d6b087282c6b08a53cc4c5ff77dd3bc4516bbd5ec731f2eaaf422534dcfa658ff4f5bb748fdf26e29faf70eed12ef4eca0bbbe910674530ca67168725a7dcb6546a8414a1c7d62ac1542eff59d7f2c6fa7bc7804cfc6de5d2069ee3bb967b10beaac929bdadd9772ed2449eb2445efdaacab157ac3d7d2aceeee6e96b3c296f4224a9d7648bf6f71234a02a4a9fbe33dce90aa716c7043d91c116b00c10b4788d8cd46ec16d097dd3)
(pk 9 29 0x19df46bca26e731b93733a6732c0d3f759425535a95c7ce79425f47d0f9aca1caeb7fc574b8a40b99ffe5cf9fb589e380ffd33b95a2c710e2806fd017b17fb9958a5f4d719f473caccc0ef968f2bbedd9540e06125d9156ec381c0c9aa4276990f0ce466748a731ab4cc71ae297acc6546a5ea878a77d317285cdcaed235c616f130879f6986b1e39a449bb41793aa1e7115dda9c57972ed49ed1b24915777597848874fa36524903599869fefabbadd9e071fe55283c4852f7616109582d14266df8c65bb0b5995c924509e59f7fe1fb59ff8d81cbb7b0f84e53e9aac474ddd19ea16292e2ccfd13dbaf1c11ec113d2fe45468c573369a5b0f5dcd7954a6195c8f9f329a9ec5fee79e3590fc667a447b1a8901be5c6b71ddffdd3acaa61a9684339197f3d88d94113d8c43d657d0a007df7910a6b269eef15bbd949de010a8dbe5660508a353e123687cfd6e05cbf4cb1e65d302aef3c62dd8fcfa563967e32ee7ecd304247e8f4fb19a9ba0fb963561d6eca1252c75623af)))))
(br 110
(pk 0 0 0x0)
(br 102
(br 133
(pk 7 21 0x2aa9448dbbc5f25095029791e425d20e17a967977fa46f1d562951e3907b2659b91a9f65151081df5b3bc51dd60f6ae525ed124e039416ded33bfd624fd0ed4e21da77e3d3417d9652458c55f48c049c855baac57d16d048b04b1e847bca699251b55919e84d21678ab1aadd623bb)
(pk 9 26 0xe7f40ed152a7dcb6d65050b445eec78c681fca16c7732ee2239a85df2ffd043a39e27335dd2210919e2a155086ac13a610a841cef3981c46fbd646d9328245663e2d9e7b698ce6a1584b4c722317a22b71a954f6ab35bac6766859f85a7db2a124a36550b5585c63daac14f587d6149178a94079b8183e091e5767b52fd01d91378f6a721176d65a03ea74c313c65d94923422fe5a0729b4f2814917d19742079f0bfdda93d9241752a7cc32982bbe1205eb5bc78278b06bc67b24a9eec7746c24be171a297d04e99a93efad33786b52912faac4255f7b197769f8859a74e644d1073be9475e8a963c078d3c488a92d65730243947b729bf65d415371a8a5439de3346c131a52aff4e77c144fb2542dcab3d9d118fc1247593d4ba93db68d612be1578c796453f1c6778529d64bc61e1cd163018d085a79415079f017862add1f8845eb27b91d876783b472af446ceccc28ac0bdf6e158ec66651691d9e7a6f29595a1d8778e985b1b148927eccef5e4dec3848a664a8d85ea5e9c5a623457f4f8b46c04becf2bb1d7607118daa74c54aada6eb1efe9cc92a14d))
(br 92
(br 143
(pk 7 20 0x19e868b095db2be8adb5df39822f4e12bbbbbe81d6a2d2ace4a937154c4159cd3111b4c66ecf1ca1a31f17ae1ad45be2158558c79262075ac15db1d65e1e39d3cbb345cc2d651c117bbbe8efe2aa0989f8591dcdac35eb21bff1e3a7badc3a1)
(br 157
(pk 7 18 0x7b2978addba0a3f0b5d86b6492593c6eeceabc15778d7baadf44bbfa889e3df2c85317cc0bba77c2577822cdb8b3c409dfeb31f2952cc346e85b147f76b3b40fa1aa5a10660e1e55711db877f873a55e55ef3599b8998335e7d21331aa740bb0c68e29c87647c71508543531)
(pk 9 23 0x59502a6252834dc5a0a85eec0aaa2bd3a5d64abda12255ccd9ccae6b2bb2b0a9ec2bdf13cefa4856bb67718af5a39e0b0e407b70a3bb45e246e4e2f85c16a57ecf6de5403026a7d1279e8b91578de09893c3e354b8e44b3a870ab47180cb243be8b421eeebb1e594b3ed0153130ddf036bb2483e352b1313c4a82ff6c6e7c4c1c47334b857e1f4a2da101e13cd2ef9efac55a62cf3d85d98f6af1c91df26b1dcbe237d67955d68249d77539488ee630de3e1ec731dec82f7318291c3c9c8b209dca5a10e5567e4472957ba54bb88f8edba7bb3d4adaeb2a9a82b043bb9a5c3bdd854d473e196775ace6e02c11cded8ace94f4201da1336b4c67c09ca82e06c6a692ce67aeeae46dee1af5a223f1591b02f304e7aca52236288bd0c341f8302f0d3ad8b645761acc9277eecc51ef76060b6181c72b20bc72caa80f4d11077f95967873fb03d59a7d62c8f576eb444e54e3b9048ef95da9eee023b0a30d312a26f763decb3a59c56593f2638c2faabeb1877035580b44ba907f67d472d7aca99e2c53813f31acee67a4869318dd089)))
(pk 7 19 0x650fdd8ac46b2c38f69a7d8258838a64912938793dab816dfcccd1a12bb3b268b0a1f74a4ae16af149c93114db976e209351310b49e3745baf3bb0967a6e3bad4aaefbfe2d41578d49893408a5a2034a6ea84fa9a130d)))))))
(br 207
(br 157
(pk 9 36 0x14d43e383623ebf89993a5709c50f2ed229fa40f00e49dc3e4e34cbd30c534333310f0874b3ebb1e2ee21c67da1c899998878ad650433f226ba9507be1e9dbdc3c0e93861b014bad40f34a7de65950e5298817b41686efa4fcb0e257da026193173a44cca486bfa7c3e3894d07d482ba33d4a4e6d532a38c3443013994dcb07d0d150b904bc9d9c5ea4e9ec337d79acb242751a94ca04026951b3d666c4cd268681c86ef86b87c29fb549af27227ba2ff5c76feeab24c4c36c3d2f4ccc43ce62664ea5d3e7121bbed0e44d7f49cbaa5b11c53eab59410b2b85a0bf34c457da03c4a77e4e01dd5d986417cb2446ffbd4e244d3eb575aadcb3b10e5c49d1931b12ac2d76d772c2e58c34e5a1a414c5a437da77a262a52abe4f9a543dbab21bea4a3d75dcc286df83a57737c876a29dd1f697a9b14f964d49ed17fd452175fc4f3e9e6a16150f35a4e2acf0728f28580ff227efe2a13db4d1537a40db24e2e611352b7a0e45b2529a5274e852a1275376875f9addf0779a4ecf7a5bd6ce33ad5952f49a162995acee8d2a33983eeb77f5c8694c0f49c2d7f5282e9f32d94548a04e08a352a170d6a69bb30c83ea4107cffb9b280da9bd2f33dbe4f32b0b4349)
(br 143
(br 109
(pk 8 23 0xde97f6453cd0e3eb364bcdcbf24edb3a6f82ebfc97640994e1a1dab9421f836882f86afb5d3749b7a494fd394e0220eca4e54339f2a12b830cc55c9584573b045bc57453e4db354f82e4b3e4180f459a17909156657378af994e492fbf6ba4de9b9e6b52b7609dea9724ac526b30bcefbe17be45f9a9e696f48a937b7653e6f9642ed126eeebc4937acc0c3e7cafc33d92fff67b6747be399fdf50bfecb04b129ca8182e69018abd20ba7c5abed773)
(br 156
(pk 6 25 0xbde2f359262350dd634e13c89b240f10f32d859ecae5a7dba53045e6fa07435269383e03ea6f05f2edd7ac1)
(pk 9 35 0x231f846f6d7d2e4b24acda23ff37589ad22fdf92707378b66cf549e65898bd9784c50d61249566cf6f701e9d261313c8979bc7e50e2d5f05ebf2e9b83ee6084923f34a9cbc075cdb2a26e50bc5446ceb74df2624900cdf6d2ff529d4c21974341175b280bce8ca310ffc135279b6e94e7daff5fbcd666f032982e6914e42af40d271daff3d52caebf0c36069e2ff21f9373cdf0afdb07cd2d72bcdbdcbc7fe6d4f463c8fc89c6db88eabfc335fc9d05c355f1daccde5337ca7a3559a5ff131e1b2bcb8e1f253390d658229315b278a6ca7a3bb3c5f2026f8d4aa3febe1fed63a9e6c6726f3c3f9f675841c90bc68ca37b30bd514cb3c584ab285e5190b3ab2b3118a997e616a8de777f4f121aeb68aecbd3edd67915ea7ff2931822745f2d60a62f3249e22799f0d36ebc6ff503b0beb28f3f1a31ef7641c731ecb5c6b9a1f8f74e2d09d2eaf518954e62335cde5549f28a604b2cb4659518fe4cb2f566c343d8b75d6a08ac9533596c4facd610fd7d2602f17fd4623398bfe42cede49be6f4b9c4a6de9cc05953128db6b2652af98229a9d8e577c8ab5eec4c5466f57da4db0c77139bc8cd809b60e7b2875f68afd623f044a62acdf3a1)))
(br 115
(br 137
(pk 8 31 0x1434ee18f729ce454aeb2ff859a7e6adc970fbac072ace49d78afe59d6acd75bfeb37e3c9dc9bd98f62d6bd66fd843701ce47b8c56e960b55afb1df1cac93566b772dd69f259dc220bc55d67752ce8c5667778e394e2782faf7fc6ab3f4c330a297e03aad26cd1ad4cee1dd5de97d2bfc4af453c4d61701ffea15525d26a7ce86aa713b2455d66f5fe12a7cdf0c944f24efe648d636e588750f53325c4a74522e0780da5376d1bd7c0e469cbe0f64da0983e77c0cd2ae1a85e1a13b2e868192627a4e1edfde90dc93649acd2ca9383f4e07c76357fcdf2d134aebe047e99514690d4eae26dfbd)
(br 112
(pk 8 25 0x1e99affabc5ea18d8f79e6dbb1a67a0d64a7298ebba6d1efa80f7f31cb4e58d38a423988576b775ac8f2f4bd547c2d2ca6f1b2a68b3d0ccb3e539e45a43bfdb6716af8bb037b3776be4cea8f98bdf57806077abde1285960780d9e0335939d6ca42652a6eaf8beb3d9cf5b22f93e48831eacde2daca108ed315d99e8ad13c8ca1167a1c98efd289894b1b066f689a486bb2662441d9d1e8134b99205b566395952d398fd66f81e1a41f444940f5319a9152b53c965395f10e4b3a15dd65d6cffa6381e7baeebfa94cdfd955e2bb299dc53030113c210dcc73d6884fff995ff37c868a53ac923df491274994cae2107d37a7599be1e97ca7df00fac087b9d193ba540245da03151a7697d2422b897ca602989bb3f0d)
(pk 9 26 0x5f8046b109b77735de9eec7651242db6cbea1aebd0b528edffef9b6cf69d782787a6a35886fdeaaa21bff69f5891733d50d2fc4f59d08aa6b6d95ed0bbec31ba1dd905c3775ed986555081da6ca542af1bb0575e860e6bc0e2b674b293a5df4d62b5ba7f7a3d0dcba9ed9437a2d7630de7832c59ef3da2477edf40ebff533cbe7b10924053edb6d28707df4cf6b0dfc45f825a506532a78b567426985f7b9ef3d563d1ec775ba1a08b1df7c40e69acd0b295084186f3dea592a39651efbeaa2999e55ce9cf50447a86b2b3c15a7087697f4c86f894ede78bd9433e509d91bd13c4d6a1b50574ead311be1b43c5bac099cd2669da12bebbe3b21af6bb578ddda0e46eddfdbeb4476a1fea70d9bcdbeacb17da190db313121acb05bde79ba43031daccbb7abdf9115ef57b32c1a375ff2457dbd4ae6590dd73e558b71b996a1f8a7edec1c6d324de1c8309fba07efe9324f6767a84254fd3bac1cdabac113b33d2203b3f44a8ae488cf16de07629cb868de27759e96e9f64ba2637931ef9d65fe5cec68f2deb43c166fd9c488106ed13dc76a54b922ef90d4563ffc5504f0d67898cbb7ad65fecc35badffdd59c9898a19ee1)))
(br 101
(br 185
(pk 7 23 0x3329b5806b41752b5118ac524b07674070e786b5244333d977e9f534a31bea4d5d622ffc0251fdde99db1087479a5a8e4a8c2a7426f49a2c357302c1a8d9ab14b9ed663b0ddb49d38a8404334c4a128eb44651831db3afa2b32c042f4505d76678bed4adcd58861ac6840e4324bbe3522b5c5fd61979acf11a6c89b0abc17488176155b69c56a9a66948bf5)
(br 220
(pk 8 22 0x248a94aba9afea09e2d2efdb7adf01aab86156194a6daea52989bc074e01b129bafd40ec50ac0ef6297bbf610aaa317d37476074651e48916185a10e6a6229984b33f07a6648668619607f5245fba73d45f7aed358950c3eb4d93518b145b7742009df065d407266bed7ec866f6fa9c5a97299a8df5dd7806bb21eb81b27427bbe35e869c2fe0c7619b68a7ed80ebd038974767bad14d36195ebbe6a2a90df5aeeb03b6c429b34f4cdcc3daab6d5e8f7f22473aeed189588bbd308b0d4066f450bafad)
(br 213
(pk 7 20 0x5ab542bb51818444cd3ed22dba1679149aa30af0fa82d2ed64bae9ccf5679ec76b3268fc19d1867af24b7bf401d777c863395566cf3d0bfcbbd5b4589b17270b5963d1ce4d46cd07d8a029885e542a2a0d6203a325b5d271b02a0f36d443afe15ab36d1dc3578594e3326e5c6fb361d3)
(pk 9 28 0x5194838ac93ffc9a51d08a3eaf4b8a914ad52a115b86dad0e672620fdbab14ba98ab4390927f526c594fa6150d54dccad2d5adc32288fb24766191362bd5a1c2b9385dd942735d5510aec9a3b57a8c8a9b36fe9bb859e4955822ce95e2af626a8dafb4a1244a109eb75aabc8ebb559149bbbea6db336cf4db8a77cdaabff1ff3d6b375eada2caf5d07a270b57a5e97454a1c533910b5cc9a3b1efd59ea4180c7aeb92342b5629af5a34eb4d42a5a69a74a79b8924eef46fa86ccad08684a5c916a6e8c566af4dfe194207712eebc522a19a5c6a37cecf72981c5a4ea62ff8ff8b6e912d9648abc5f78a2a17a87d4025251f1ea5f4e8c50a91db3c3d024bd9804a5f4d7ba7314831a8a105332ead73f314d332d392cd3a1fa5ca3b3d314914a806a4467330c86db6b9a4f71aa6c2c032e2bad0fd5616d11da5ccb7efff842f2a41acc86bb7f))))
(br 185
(br 66
(pk 9 29 0x35cebcf3c41ca8edac1bcd92f66e79a26b55785734a36586b2af6a44c40bab4540289a95a889d3b6d5ecd3f054ff86ca71ad6edb57b35df529715a6c5ebb32f67131ba4731550d1557a8f3c225d87222ff3693cdb7ba17d8ce8b8429c2f31aabc0f6d83e8601a23f34d17c965530de23f569159abbce81ae280e55d6f356d1b6cf162dd9e7c3651b0e74a3430bcac1860e457105de2236b846ba846771ee5e9367957936f732d37d415568ed49a5cb6f50d26b3a435d0a803b2f0b3d2f455f32fe0f3cc8b5e38bd7be61ff9e67d62f9a5df13e8c735d2fea74eb6c0bdd8c37fd73d7866187351af82e3b539a94f0d08f0d1a9ec86f98eebb3dde230fc888c6735bfed757a314dfa49de25d5ba1affafc4621bc32eb7a5e21b86b47bf33e58447ea0cde65638dd8e2e6611fac4a9c31ae695b5e23eb8b)
(br 87
(pk 8 32 0x1babb7c94cfd8ab35fedb349226441f13356a1ae5805ec65d08f657ebfe573e8fadf045794355a6ba328d5d8a6f685ff055f75facd7317d7be37cd54a5c02c54301f3417d1a627fca4374516643517eb96431ab152e575d158faa58a973d9e2e2b2b991039ac86696773c38b85f6a37131cf6bacc5635943ea9177dff1611c2f7ab31d81d26e5a5c179d14e282fd43fda4300c1b5e7aabdec1bc622d45a620bab3be6b551979e5d4d0a85bfec570db3a69230efd182e21ea4864d6b8ad18b3451a1e78d5b446528b73)
(pk 9 25 0x3fa328cbde6232feb4e5b99ae2abf568bce6be0a80fd75f81aceb145ea5f56ad635dcf6c4c5f6bc249fbd50c17dd1978a822db398e6d6314bc55b7e679da8bf9aceb223cdb40486fab12f3cd0d09caac7645cb0ea33674469339a69f4e64d21ae8c53adae8caaad5787e5e2b5f935ea49dd73608b342aba1fb9b2c03baf5bbf3362b6890d765eab0ad316741b919e77eda4db2c547ecd3992c39a475c58fa1f846aff36b6d0ddf2c5218be98a6bd40c332b8ec2507c49dbea6b01678ce6588cbc6888fcc5ec72eaf70a7e9313d4be84cfad3d6ec2f17dc34566b046374c4a67cfab69369104459764d11a8574f36d03a317d1313f0679ef92eb98087cf4c5cc7e5f8b43542077dcd1f5d67c8ffcd6ef53b8475e2c363357e788983b34cf6580dba68c9b9d624f073acee0681bd498add460201ad70d85eb822c55aabc290b5a9755788fe5e65f61be7957b)))
(br 87
(br 167
(pk 0 0 0x0)
(br 199
(pk 9 38 0x644518f41b68ed4a8498b86299760db6c4e6d9d46ba528cb4fb4252b330603da31302616e885a7675f25dd0d66e6b88a7d999a841d8a07bb387b7483045420762b92bd8219bab8ad7d044e26ba44ccc2572d8b47a635c76d10207143a9548a55cbb43cd3053fb4ee5bac91060782ea1f66109586b06d34d16aff8223d06c568999b9632242e4a5769accba0770de7a5c7d0726b3c7a2b688ec07d43d4f55e4c54a3dd5a6e5999a8798671678d52e0e89891123ba4d2ea6e151acf69883635a4b92a5da2dab37a91315b4c59792ce39228d50d1ea6e7d077ab6c9aa1e44c56cfc926c215fe2a49dd0ff4cf64d1ba76da7b1657377d40f17687b3d2e44da2b3d0e00faa9df244c2da6b3268ac8c3ff46f52ede2ecd3f3599119d1899632f965d2a8bbbd6788d2e4c73a1eb4404a40e86174d191cdf29935b62b5d8099981ed3108bbcb7afd0958a4355ef5cf1195c98a5fbe0c36294bd67a878309af17da07698a1c6acf02e5817b4a62b014373)
(pk 8 28 0x146244d3a510ef48b4e58ab24a7a2e7490d9370889343d56042c3d21a53568f55bec6bbf2c3d7faf3ba9b8a6a337c279a8db1eb96160c4954606dcb72522e27a6f2f4ded299ed2a5e45ba2a48aac2ca1c6a2d13334b9671275920f8321e24a185244d4c93ea21aa4d6d321b9992cccd11284cc1cd487d24e24e9a41e628b454066ab522e619a40fcdd43c4388789a73e5bfea50399984a7103d924eae8ba9bab9a22980a4cb821e07e5d48a715f40fb6d9e3d519a774f514d31b52e8f72d6ff1f6a52a52958a6ad2754a0cc52be4947ff08780b74babb38b25e94b969d843c4890cf407a6078ec374b88c5a5d0bb3)))
(pk 9 31 0x1ac0766693ef49882e733db1d764d0868a5bed6e1b3d18b9dd30d42e75a29a6c97a81ac7644f5433d5311cdecb7f107aa7c570d82ed7462553d88d8e435adb3a4edefd0bff535773659af3c5bd592ff1496594d0bef17d4f717db5a3157aec8430d7eb4f13f0c8a6234efd967a9e97ef7093d31232d5ec8a4b2dcfcd773131af46fe3966bcbfad1112b398cbb278af8e6f64b3c4fd5a7babd63f0c5998859a66d64e97502dbe76f1262a71aeed8e5426278ebb9a1aa7675ba159390cd3155fa4e551e6c9a7bd316bc49f14796efa8e7df3d42a4633a9d92efabc58af5c36a7986432aa9ec9ceb44345fb2a1c060f39ab5f265b595e9ac988a3feaad2b05f57a15faca7b7a55314dbad2a03db7df5a8559605d2257a1e4a8b3e90faec9ede26b5f66bdde685452389ce29f4475a6f9ebdf599f49880f6291adc07f58dba653248ed4e8b87e2a963bf9aaf64f52b9cc548402eb3aec9cd66efa5dac1ce6931f13e5a24b4b8c50719eca2677dec07acd2f4df2267a7a8df2a3f1eb4cd8fae4dd7d19b61762b7549752280e95c95a1c9d588edb5663f7887abe9b94e5f93bbe1575d68a6ecefbd93477dcc8ca556cb886bda2610b6ab80c580d66bc35435d)))))))
(br 185
(br 137
(br 104
(pk 7 35 0x20cdc899172751130d8e13cdf6482edb038d486cebad529ee2adcc76da3720dfb3a1cfd6ee31180f1620dfc438bd66076392f7a39b7ab35888c76a617e785316522317a689b5298635416381d11c67bad5b6d4f0b25b7a4dca0b0619e968888d622c177e7b9540eeb7d1f8bc1290ecb0d14d7e3f1da9506841ac1af)
(pk 9 33 0xe61be32f7d154a5df79266ee58d26a0dd917305c39cdc92e221b088dfddc62ab1c96350e4bebc76a57e53c159ac4cbbd0cedfc18680f231cf5d9e32a3c0d6695cefe3523b822bf32c158b3ca8dee2a698d7688a4e6bb59dd5b38c3ccb374bdf27b4bb6d626bf2681a1aaf162ecfce68c493d626bf2a818df1ad7b7bf4c516786d095a23eeca716cf2abf1148c889788bf4bbe18cd17bd11d9abfc111554bfd093a6eac5df67abd0dc720b0c231535beb3c5e6a1c88d6fa3558b3d5682a72a53a9b99bd37aa4a69b6a6db14632b41ebc81a9585cdbd52cf14cb8bcdbca6ec34fabe430ab087538df90c61ab8d7f4cb43042fbbd6282db64aac5edaa773529a9bd4d29424edd55a1a29e1304df05d623f11b3d945ead53af073e9cc22833bcedb5561255b682c70aa74cbbd268a68437ca95cee77cd2530d08a8e331be9b87792bb67934e7c326ec7ae6f4550d553d24d6db24aade8a50d6f5c54292509ed8d0595de56a38279ddbd1d935764b530a91d86654784e972f93a7103b245e827335eb))
(br 87
(br 146
(pk 8 30 0x142542bf4c7c8600a87e9f822bf4d9136362bfe24f7d5e6b8537aef84b960f90caa9b35abdffb3159f73c2921bfe0762abdf68dea1ae9eef947da36bb2e6aac2a4665648b3282c13d2fd5188cf0a542ac935fd3acc7cee59d183f7a82fd158a88cf1bbbac969b559756550ebabeec2a0df5cdee4ace940aca355585a69f405ea711dd928c49d2481afd4a55578d42e3bed61606af26829ec6fe7bd542b331f3183446072bcb9bd6e8cd49275df49fa986c5359cbcf348d409f5348b1254ea568a4cc8952be5c2b4bbd718179e8652d9c126e09ef80dcf668594c0c4399fcb136316573)
(br 104
(pk 7 21 0x570d03a5c1f1a8a5add69a824963bbe6d9a99e77fa0d1d948a419b6ae351dddeef849ee2c4635e521907186a05ef5f514cb119ee437aeb4eb1a8fc92695fd4aab17f249ca29378d731142d2c06915df3484b672c4fc8be473cf35b18f7ca1f9792d1a834650a0b2b0c4349adea3c7e1446c6ab29569dfa3af)
(br 181
(br 62
(pk 8 23 0x8732d6b9b74ca0c6b86b5db649269b66df1f6369ed719c8649fa71f1a85c733b8e6cf24b5dbd6682e4c7c433abcc61f87dcbca3bdd98fd4536da62356f52e2ad314366e71ff51439d99c0bd2afc3bace0dd946ae67a424ae5f635a19cc0cd2bfad12d5bae39e694a9a39b1af753f166b995368449e03ab43fd9fe93132d0b5c07cf1afe4f126fa86ecb02cf757d57a3105c359443f5508e6bb32c43e73314f942dac65c5e59780cc703a69cc98b1aeccb10e0bf57b)
(pk 8 23 0xbb2a0633a4965a3fa3bbe42abbf5262152abae842f7a9312a90d345dfa9183fef8f19caae912d7d95db6ad63178d4869726b340d6b2ecf9fa976d90d4e4c4bbf5508442a8326afdae4c5b6a14b92c461b90debe21ad8cfdcc6b5d8727322abf181d424d0303c0d7c81fa9c0d39a27df69ede9778c6a4312557e8db5d87c0c27a5cd2433988772df26b2f2b88c65a844621a6fae2bc40f46ab259546adeb5c06f91669311e346544621c2339dd88b5e5dfa856847d7af7d35ecc62623543117e898af24b1a822ad5bb7a86b344665834bbaf3e837a9acf62a039e162ad5a2a23668b6380f280a3c0e0b431373c432f026b5f24301f5248ca541ba5dd9de6df7c6a437ab1fe9d74226216a773b5))
(br 123
(pk 5 12 0x1848f10717a19a4c7d663038c86b36d0135fac5e0794c5823173cd435b50b)
(br 188
(pk 8 28 0xf5a7c51ca4c878af159b34d672d1f9f0455e29782e4186b67176a32eb8a8682e6b17e317d82a6ee1b1cfcc5a125b7454eb2fd4f8c043dd64c070d13cbbd71198e4367b25376f556128f75a94567b9bef0f2a92dae0bb864c48fa1ca3168c4bbbad314177abc5429a49a8486db6da0bb35cb09c13b3a0543824d118abd42415dd6d81eda92287ed68eb71ab24f2a3c1c2c7a404c17dd539ee2cbb44c7be5845f764c7be7ab49bfd2a8f1a7492b61a5de51bbbda159907be37eac17aa71ad3177d7e9a24e0a84864debb5)
(pk 8 29 0x6e94e644a89c98a6c248946bac4cce2a5778efd48207264dbd4bc82d69701c5dfd32fd50c0fc79f5a4a169e4326a6dbd669ad1e4c51a973f0a91854437d50839b63c9b12b535e509a0eca8f46d5886ef82e04a30beedaecac750a0e308608c1cf0b06e860206b671d967509347bdd187eb0409830d4d8f5437ca348de5872d9c117cbbee59151a673588726de817868b00a2c490d36ab35a4c057480bea5786d2e6e8862e3c47c173a5cb0878b0133b2680a5cddeb644820687614bc12da555780927a8d626ab49887a3c3715039183b23e0b962d5ea36908704f52acb127ba0382899eaadc6435df0ec59f89a4b95e868f55913269eec665c1669ac7f8a75a3d8c175c370f434791fba3b2680a8d5a234d9ecd2f501b76166b63cf57))))))
(br 112
(br 197
(pk 8 29 0x5fec968a950d275ba711a854a6d6af2c5ae8e29bfe7711d5affabdb7e89752ef22e09351dfbe1c873aefff88970aaf839df9317e1a3be9e0e2dd49522bafc7847c6f9bb3bc25311d672553194d9613aec67834d7535dabfe9e28e1ba180e6788b8c555ee3e724735844eb23a3cda0f9d1631e4c68424a900d26bfd48a4e5c46f9a88606ae56ffda2c901cd152b12bb2473431ab6ace94d11204f735357e28066e83aecae56341a8dc45249552ea4493dd7f9929371146a86b103ef98b8e7cc6918c79f28c4f7bb33d3123e8463cf21acd2c233bf1931599f8a54aa6dbe61a8eecf509acaa912b45254923b8a52a02b12cecf7591fa893c526267a45ff509f4ac1)
(br 98
(pk 6 20 0x79cd98dad8e07cf78bfe869e64665a099b8a17e53cddf353d547ccbb5f467a97d6d3f2ef1e93)
(br 219
(pk 7 19 0x72f51cfcd0d5f04467ffc391f87e04f91277fa67c691d8a068e7e51178b43872bec8e678ffcd9af67c9cc1c7cf985fea47091b9ea3f3ddd23cc097c910395bf22f2e9ffb43a858b8c1781d8f9f042f03bebfe4b096299f0542cb14c0df4d17d397aac7280739a96488eae82f55d97673eb4697673f3658f)
(br 230
(pk 8 24 0x9b25aecb7228bd1f9e75ee99f8e0dfc59a79c6bfed9ddf3d5e6cffa47d88ebbb798a1d4c11178a4aa9c3c7cdec08f7f249ed3ce35cc2a2f7a87c77fac0451f14f6f53148d9e11537d621b9a9c91bb2ef28537fff81c555093122d86c7b23c0b3d27262daf5069df3501ddf8d6591e7d2a35a3f3d0d2299e0ec6ffc106eacbeb1a97db1d425578ac36648382f51d954bae77a1a292de2532757f6684978a292caf76219a9e74e3b10f6886a766bc60b282f430aed072ed7f11fcd1e828d656901a5323fcffe1db2aff6386b9eda13dbab14888fe58ed311247613ca62ebd6ef52854eeadd7ba4f33e4eeb0d8bc039eff887951a836624f9a9cd2f53ceb41149dae7707c67f9b9b181cefbcca8e37f9d691508bc4982f49d68ecaffe87)
(pk 8 23 0xd67d5221be94899f9b960d7ac8688849cd775a11f88bc4dfdff85f62906122a3f1a83e61e6bc508c7352ce9930d8f14fe7b47b0cfd43afeafe6b7b66bfe7cdd8bdb52215823c75dd64b053d14d775b695c969d1161a5fe84988be4507da1dba12da279d75a5d9229bd38a75de2ab7bc43a512253ca2444953ff8e59ec4cddf247ad0d24848e5a6e0f98792443c254b5c98827aff295da1aefaf34ea5149a8916fb24c3de669b8fb49c09be5bab31c866f4a95637f3ae3c37c184a0a3fff2f456835b54abc91da1c1c0124b69553a0822f17a94d431acb)))))
(br 92
(br 123
(pk 7 24 0x1ac6b0dccb70cba85ab4a5a12375dff03e33cc0fcf3181f16b3629c47775b3f1c16cf6187c97627968d016da7559755682e56bbe79e79a98d3a0b03eb956f1b104b0cadca5479e2a6e51f235acc508a4d8cc6542a0eda8f50b2a0a62c7df70c1f274239b872546726c584c7c43cf9c443954f75afc5d5e362253f1d7aa129cac2b0b9e1fff0d4c3ad653c73c4c4eec73f)
(pk 9 31 0xc60b79a9d6a88accf7426eb5cc67eab72c8ec51cacd371af4257e4f350afc796291dffad1922d867cf7cd770f2bad9efa2b7963b9dffa3955ac4dd629ee29cee4e9ef9e395598614f31fafd40dca8084967226a159ae950e3f3af5cfaa9e35c24aabd6331f0ce3372ad42d77587eeceb445227b34bac250d11b5d1a3bad684be632ef2ed98cfd1e63ffb45373cd4a0ad7deafd9efa565d82d8fcebcdd11fe656989aecf6b1e6f653c6a3c56b3072a8e1e377dae48b3c2bf9fc849a861d08aa03faacc376cea11ed576a38958f5075082e9b955d60313d4c12063534813262b78683cc9bbe94f435b3aef5e36c4ef428cf2983a1a925ae51250dff97e7753de3186497a54e6330d311dd37639ee7b2a2aed7c4ff8aabd4ea138a950d656330ca753167589d539ad8eee759ac56fddf638e2ef84f357fc30c2b2b96162b420130c2eb348c1))
(br 102
(pk 8 26 0x2f39b0d17734dd8d9d1d8ad3688b863875b94c65e17a6854ee269a8571c6bfa1aaaf58bb23987d69b8d4562f2ce4d4de621fd09958e2c02474c4ebde9ea4c5bdf13e47346e303ff4723391d9d2b5ac57354dc07a1dbd6d2684df4854b98f280fbbd4c78aa860ee535d54e7c835c35981a34bed9d056f73c29a3511a1569baaeab759489a0f47b3c4639f50a16e81331f09d2e5f05d9d7d2915f43b3fd4d69a4b55b44e65e6306ed68f6747e78fab741531070a89d214f2fd56845e655d40d4dcd6150a65178aef4a145d7485594d6122c490782d1c0aab7591303c92ca14f07c045e78e350dd845c45db66ebbb87764e92981e1617016858ea765275341dc174d0bdbe6a91)
(br 82
(br 125
(pk 9 31 0x2c8d5aeb67bfec501d8f822118517b3a3d82fd396db1f8330b3d8cedd38fb4bc88fe1a6d95d926ad133d0cef5539fc8055edd63bbe0aeb33c56287434ae2f99c0be5341b97846f1701ba94c5cc07e44faaf0f8a6b4abbb1ece62dac47178863bb6c96149a7b5685fa9f4233d81a9a9bb4486148ea0531005ac56c57fc0ef924beb98d7e444c796ad3e4588e0106fa8c5473de9ebec472aabdeb6221bf40ec50ac5837735598b7e0f21ae185b4477628575f0b0284bea5e4b30c4d0b3581e2b1fbea28d7c7c35eb05df9eb9fcb38b94b140e4b5a8081e4971f01f9e13db67bbac4686aea2f2494d21c6226afd54c51316b7d730a73eeccfad3effce41c9ec670267afcbfe2c3da62d6fa7c9ac281c96eb67ab77a7c94e034462d5b2705c04e63f057dda759c7f681eb10bc2991368fcce25e78727311d1757810d7d603778c1ecad31628fca5ba0fb7adaf575804bdff0531f6358d080cf6c5604d9e13f96f91f9314c369bbe88705cae7af7dba6db48c3cdd0267e336cd435d15899d72f6c682cda9a15a6202a17d0392455732fe52ef87e71fc56def1b4594a621c45af942da14efdd81758d7e38f)
(pk 9 30 0x3e9438d5e7d7b23a340d1197db697df2078ee04de2572690d03293de286e38ed3aceedd2b91d0e9a0226e78eb7b29230adbe06e8d2fa1096314e7447229be33b2caf29ca6783c4d8ff514b59f4f5c50456a650f8ad8e61918d095c477617f5e2f46b1d95b58fea84464c4fc72c93ab809170264309f518781eda8f119ad7650b6aec4d13feb18506fa97e934fcf77881a9baacbfdf8ee351c9ad6e4b119140e2f14a13d9684724337ddf2595c2986afff8c7d6dab55fc0cf71fb7aa52a81dff35accc36dabc53435a678bc4c5a2258332f571f67bda88ed60cd1edf2d6841b88f1f8c32c6eb5119adb6bce229ebdea3b9ac72716d3dc1f31d0dd96abfad1598c8bff162bd34f1debfe237ab2a447d079754691c5fffe23789eee5b1c1f6299621c658a487ca03c1c6553767fe34ca9123e3196522ffc3ca2c0bbfe7ba95e2290fa9ddf2459e0711fa48d7b1c36fa84e20b9ad1edb1cbbf838720f6d01ed51abf1191d3173))
(pk 6 18 0x19549aa955a7129935b55e578b36f98a4eca157dd886eff518f8cf55d51a920b26a847dc34bf94986351c9521aadef95e2b78a84d10736b88a4ed31)))))))
(br 86
(br 229
(br 154
(pk 9 26 0x1e6cae6c2e3e33b6cae160a2a57c114aeddd64bf819ede49175fe24aa97937563928f5ff773e917055ff1ba137942ef9cd4c21dbd149796ea07343fe7a472ee142709773b8dd7340311eb30986085bcd65df10e6f2fac424c98d94a580a52ca49151f8f70b35e68f26c599b64de055d71285f536710efd647a300cbf92bfcae5dd67748ef32eea5113cdc4531e5dc4892aaf71b657c204cbe717d15fdfa60138b2afe5f2bbdcfbc95e638b7924fb64331c469fb1e34c44efb13be8f24bcd1b9a3ee99f6868d3a2ffbf85293065f4da3dc43ef6ac4066f58e49e6ef03a36ffafe9222eb513364ac5c4ddebf9dd64254628c7db8a5a29a6f30cb73c277d748d6f284f4ddda471e4636c986cc05596d06f22731eb2974d236b894dc4cd2023d6f82669b7057cbf893be45a3a7)
(br 140
(pk 8 23 0x23df574558d6262f3d91d1aca468b0bc5608bb77789ffcd1351fe67fc495284a5922a769d198d65e964829c5c2c8f4d2cb7d4a47a75b62f2ca3b2eb8770fffed7657d3c456ee7ffaf0978adeaf30cd8c2cdd9b290289093efbf87e5dc2da6fb32ce8ce18bd8c563bb2519504d8985675cb201839a0558e502d4daf1a24afe29a4a4d4d8b57f9be055d1da94051b1e0b2e9e9614936f34cb4630edc6cefc66ec9cb3ae9d14c92912ee7b244bacd269b79403051a58acc4918a98bb1e44442c6d3c9b64fa7b0fcaa3505958d868c1ba1)
(br 133
(pk 8 26 0x8e6dbb2f5dcdddc0e3d1146eabf11674937d9e268f9b653af5649b231f130edabd53b2a685db8d7a9661eb1299aed53f5c77e126a744d5570d5e1eed7f12abae8c25b7c5ed751de4eb1e866b15fcb12acf69bbc613d9b35cf7b26b9796535e63ccac79e28f3be2e090424f669e1a3229dc5357a8f4b80bbe0efdf47aadc454ff15187aaadb75e6849bbaed6e218dfaf4b1ca7d133619cd1f35d53cf64d0eb1a823eda826ef09863c1fddc7d83bddd84928ecde3eef2d724953d6734ca63c922e71413db0a44490483479635a986efac6fb0c620360361243af4f326d389bae4e95edfcc26eacaee6f0ddaeb1ef63e21c6248bdcd7596130aef18ed80efdaca3cf6619b4109a328d2e21cd9374e0a78e132a6833a4d931ab89a7b8355a1)
(br 112
(pk 9 30 0x7d3e8773d15088fa5508d0875dd0eba2044aa8a0473a2ce08e78b1a1d30cd3fa19b26dd61d22a63e4769e9ffae0ea773fe83fb155fda791c49a1462a9e5087ff442ca8d822cf35dae224177dae216557b3dec2a4b3dbaf18f4d6339cc11668ab5f0aed9d0dd5e7d12d3238ef2a42158d24d4226612dd03e088e828d01fffb215c6150dfcc8d033591d5e3dca2c41e123b10d2fba3d21e174957d4b81ce6676546acacc4cd1b0919984b38d04827ade61109e6ef95399065c65e51eeeb3d7b28412bb2af33bdcd063c3e04e98cf3bbfece83656ba9dc7cd70195a134fcc15d77b285ffb35d8558592732284954b3acd07c4f13f7aebb57acf68b38f7048ecacf3d2ddaebb287f641f146abc8e43cb0de7e2a590785635a66b893adec8d8d8d68e153db3af1821dde27a598f5fb2386e8f539ac967dd775914a1ce87b058ce784674a7084a0b1bbe8dff98543948ff330d7a87)
(pk 9 28 0x675f511095dbc5e7ba50e503e6bf78ec246650f591c8acb35dec25d0aed05f48af1c38d9e0a6786e210b798bd649a771f97c7ada03ec24161ffaed56bbb3c8e614d65af09e5f688b3a4578ae8e66faf25f1e8fc9a0a4509edaa167b0bc555988bf93af4a368c47d924b7c95a94eba452a91ce23a44448e3a6c59a1d922cd2de9c8f4a67975af7714a37142a75d921dd4ce2488fb6f8e25de1ef8cc51e02bb0efd6a169eb8eb3bddcd77b9ba06eb5d35d4b9a326f2c2a1f33009d8243bdb2968723a36c91ec23b71174f76bb4d9bdf00277d71782b4d56452af36c43e10ac4abd70b4abdf245a6f31f6a53dcc318a0f886b8386fe2028f16b09e305764505331b52d506ee66f98dfb26bf58f1cdd31ee21229cd1a7b7582f5c0e02d361177e8157de66bbacaf5ef9a46aeda6f3415af89dcc25e77b5ca4d3c25f46a0a3c37f5fc3c24d7bb8bb189568796545291f7fb2bb615e5771bd85e673590dd0fe55923848dc0f82acc791af3479c5e250ebc8ccbacf2fb6e304a6b319b)))))
(br 251
(br 154
(pk 9 22 0x36c99132f926925df34aeb2b115d74078bee2b321c713530a914fbdb6b14697d048baccfb1a97f531c40f2bacd3a45303c6aa34693a576f893b57fee80f1254e3cde6d7781b35464929810be6f92555cda8c2bc22748e35fa47faf2bfd1b1a95c27295d2c457ce66ab0a58b7a21d1b5878a71e0147962a57f8a7b63514ce6710650d1dfc09f74bfd64a4a6730121d9e571af7b4813b880947ba3ec92b33aeca283aed967597594accbf90e5fd2413f74bff791b1a833beff1cdbc4861e14f357fadf74463ec8a52f31ea8d645dcae6c799f644caea373308a656f3491cd4651d979d98a5769c37515e68ea14ca4e7f42f0843ae99b110ea6a57177d37fcaa0794cbe495885bcd1eb2145e5c66c2ac10b0ccd2525f592eeba594701f98092d9a3da71368f4616746a0b2b886a338df49c253cd82789975de8bdf)
(br 114
(br 140
(pk 8 20 0x23a394ad8408fd13cbe615d328537459a2031e047bcfa5d21c7d058f24e34cee561d702cdf79a3d845ecb7f1928b66ccd5dcec32ed8ba925f03bfd29dec253044495246fb13acba9a236ff1e1370a92ffe667d5fde683462ed9125cd3e8ab28875d53c01e53490b13d3619a957f23d7d6414766fc6599b726ef1a4ba04d2417aef0cc37d8c94b0f47fafe575881ea547af9bd3a519252267617ab29de24278a99574be2ec120d94794b4646d775336f19ff491059694c2a6b2dd4457f8eba796691235e6b2cb9a237365df34ba2c1b)
(pk 9 26 0xbcc6822492935e9c6f77996fdeb8da5af736e695718551e928fb1eef249be61e5e4fb39689853a9c61d45a072ac7b4f748f2b0f9ae240dcaf5857048f5d1747bcdc6237936fa1ba3ce62bc74a0a85bb58ab57d4447a3f050375974aa1f13605e192d18be956eeeb7fda1cdeb54459a8d2e81d8e5328acc62d8a3d1f829135ae11ae0350c9d4163a5652dc18c5eff33f60602926513d1a79acf58547ecaf36146aa843b16d08d183fcada4990bcecc9a29976b5c25d9bc22165723e6cc2c7cdd6f91e61e0ad949a3d06fa7a3df66cb3aff244a6ebbb8cea6c331dd345ff7606535b93777c3cc253c69f66d9c4a7622bbac92a3688a6c926546a0967759d4bbbdcd3cfb1a3e2cea9e63edbcd335f6c97714cce37cbba9de5760a1583ca7347d7f6da3d1ac3ae7c90d366f02832c49ae257236caa9d675a4b356ed765a3f5))
(br 104
(pk 7 26 0x6a47d783debc0e457d75ae884ebc6163d823ebdd9a2ef5858f48a0a9b61ca1ef5f1a248348ace996bce17c8a5ccdde5866da5f1aa3c421bac58d659ef30b6343fcb46410b4b02c15959e3f1df0bebcd8dd6412a7d180df0d5624cd997bd9bbd30955364929154bb8c2f4f)
(br 74
(pk 8 23 0x3dc2cd11d19e6670b63ca3614502bce359e1211e5a13c92b1a35d8f42c25e14541092a2eb5c710ae3cbbd72743e2ecab147b843766ddc5e6f3dc2b17771ea08a8f78f1146e3ec22f9d89774b187df123aef9668d1f51fa854f33a6d9af9ab30a3d3459be86f84d78d29e8c3f692920892089e2763cd7469d48a41290e90b22aefa7947e67a7bf7a630dd9a15731e556234dbe91a4df31cfe47aa355)
(br 91
(pk 0 0 0x0)
(br 70
(pk 0 0 0x0)
(br 54
(pk 9 24 0xa336a91571370cde61148cfea412a113bec22c6f1270ef42a735971f269c449a38d37a3de8efe0bd718b468d19ae255bd5fca4f23d60a35bdab1677aba5dc9b36529ee2aab26c6217d649afa52d3d760ff518a946a6e25d6f54a3dcc37726bbe162d835e0914926b8afedb4625ccd4c544e9494825a0b5c4d4531366d475ede9929469b1683e523b0b2e9ea9224953177b1e17527bc2564b3beb089a5f36ef1e9cdd64513694c553518a94651cd984ab5937a793a826998a946d7eb34914ba927d594126ef42ef09cc7b7720fa9deba52a68ba733502c69772a888b3d18d62a839a1133c2d2a821d7be0f86e2b59258544e3edae5df7a59c13db4ba714170ca45aaf51e9a38aeca75e4517793bca45954f1eeb8110238459fae8dc32943dc33617b0d7946790a87b855e4516528e784145eb555859476577799a8675d147aebb93adb0b2eb0ef4f536d18935d67addb5475e432f8f9cf7a8acd60ad13c947de1667f0cb751ef4f549822cb7ad135b080ebaed471adf)
(pk 7 24 0x11e677592c27879450f2054e32e28f4222283c93d17d586e8c658ab6e1011a36b231ab2e8d62bd70aaadae4b445f2e185184a9786fd1b166cc23dd1d9a4df7d79274b3aacba450aebacc59112cec277e0b2a7f84e9a1675cf20108bac2d36ab79ef47ba8f4f))))))))
(br 240
(br 154
(pk 8 26 0x187cd8567f6365d0dc274b967479bdb4128fb1759a7de6991bc2cd759bcacc296348d379ede4aff2cd4cf337cc3c6951e795cdeeb36ec4cf0cd46f33794d2e0657349a810299201ef1d59b4200d8f59bc5e9de138872bbd461e6f75a4e13c7daf23ab24df4e8a66f51b14fb360621e5f5995de66bfc2f47546db7df33c588137bcd27c9598ea6490e64f7d7f85e9751434a9937df490ba6dfc91d1e2a7b99aa67582edfa2ea29bca335b25fc0c065321d484bc6cd5b60277d84cffa03b26ea59a3798aedf9236cd4ea28c184f6d8f5425f3c585ee19a9948ae3d094b91709e5f0cd5652db59bfc3ec6bb4db396a60652efa49b4b3b66f5da7)
(br 114
(pk 8 22 0x1ae6bb2994fc1365d68d0cda2f3a30fef24b958f4ba6b85345f4be828f79a34a31202bb052a07c5254a31362151e68da35aac952ceb50533f7925f252e50905a6d8f8a9f772c859ed9577c6825d6115d38c30ef1289a5f249135d4c2995a2e49290abcc2c5e8da35952e1982d896258892442794f59d746249f614fdec7d7f9be528d46d1f64bf94c0a0d8554518fb29a7c5f508997c92d237eb84f1f6199f54b0892547db15d0bc3337a368d66848d3af645f65b317d4a13d2277a3584cdb2d759b453a61275275fc2ef45346a9d04aa0129c28f2ea697705f9b8d328900f79f5740b045d26e120b2e689aa7bd12fde5721924a40cbe6be31f6b2823ad2a9cc3db)
(br 91
(pk 6 28 0x7d0b15a3169745e166bdda34f6ab05229dd4b3add622b7985615f7a34de15d8856256e1f30aa88d9b616b957d4d7de9eb05fff11ccd46ea15c1eb316c9a379)
(br 104
(pk 6 16 0x11e62c134fc2ca3d39b346116bdca613cefc90b745bda328d168d4ad109e0a6f94ddf46a3c7bb4f9b66aa8c2a308f58eb829622a6d5f5625b45ded3d367b8b)
(br 70
(pk 4 8 0x1ea0934ba737c94d9aa3)
(br 74
(pk 7 22 0x8f0984a9afdf259df1215d3c4b4505916346bbbe524909f299b3d845ea75fe13cc394cdb64959c9645cf63a93a7d4d7de8f751c114f46619228d1e51b235e6efdea74d7234ad5864f994f764e9244c33be5553c9d3dd7f0dc54fd72e91ae667c120e6ddcde8ba9d4d)
(pk 9 25 0xbf457f09eb75dad5b60336ab151c3cb5eb70ccf16bae2241074d184f6d8aad5571b386147bd902a58551462ac9248b46534a6292eccd714e8fbe058ad1d56f34448a83bd124c2668bcf187ac437590a8efb28f163d24eb87e5df3d7f3ba88437590882baef57b3adbd59c2b4b0a924137f0d69d744575a223a9d76254f69e8d77b087b59c93af465d9cd654659d1a2d1d57f9b04975340bc924f7c3a8bbdf5e528d36284d19ee6b955d9a4deed82d06bc976f4ac7bfadfc2a8a35dde557682452ebd4efa32489e35f6d84fb05b462a48b6c9213dd677ef4fbea128db2ef8a5bff131178d9d6a33bcf79228c08bfd42c6f2b22e15ab77c035e01de9468a1c3e9564b58d9ab7ca361013b277b7cc3a630f29dbd1b33dea2a1ef4b64b36f7599ef6ab2cef4dea9cac9b04436d81e92528eb1e77f986646c92a751c6966518f409bd1b3ad4a110b5dc9bdf0a793c2b120a4a453a77)))))))
(br 262
(br 154
(pk 9 29 0x1644f5247798668d14afa3ca76f0a5ee37aea228fef8932e1c53b627d17a0a9b1c4ee025bb89e09fd693a3fde66e2645d733bc9baa63ddb77f177bfd65368a6d8908bdf09e5f6d09353be499ff731074f08e6a665016f064924d7c7bf781283451a4dd02db5fe24738f0f7dd53d1805df47b76c4eff31b705d6bf9252e6f58aff77a3c8a6db8d9c9175d6b1591dd36a31ab35df4e902b12128dbbbd3e49d7ff4b8bff6cd3024e830998bd7997fa96d249f607a04e66912389776db46f655217adf3cc7d9d6bbeda5cde8f2e66d2da77d89b6df29274b29255a1328f442166f588934620d1af9742bb277ca6145f9b3ccbfc1a280448a65ffb650e1650f409644866daf3a70137fc9325173791546b10cca7df660cca7bfc9252f37d37c8a532ce8c75de871ef8fb16a2781e889eeb159bfcdb6f8930669f7a74ef199dfe677c797fafe24bfdff77ed1beef5fd171f7cc7ba5ec856e20206924bb7813f080b348b9eea637c7d877b2a4149bfbe8d2fb69a5c5e6b147aca6d7f09519e696c9452c91d4636f27bef31e8ba8a00e1bb8a5a6f309733284d98a52452129d2389bd663edb7b469bcf26869c87)
(br 80
(pk 0 0 0x0)
(br 114
(pk 9 22 0xda316ee7bf79b4491b9a16e53cdfba5413bc432d8f235ec1784cd7ec1da648b24075da602b5bcb34bb8f468dc5d413ec66ad592ef09bcf879cb0553d7ac27b953cc54bacdeb1eeb15e4dbef297c91bae77cd9b669128fb2478ab28f4140d037c8a576313190d647e230324be4baaab318e0b35ae592320fd3441ef222a6eb5f08d224b31e59e523dfb01e0ec4b3034bffec0f6179159cef52b47cc5889e131b464d29cbb8337cdd7b80fac71da1d9f615922927da330aa90426c8eb5dceaa47bd888bb376c2f46a0b282a68e31e53bd26f887ac565b6526f51917d72ee552edbe37ef21bed4e49296d992bbf593a7bfd45d02fa528cecce0207f7828ba1704839a097b2cd6b848882aefae17a09b62534fa0aa5018f0b729e901a0d2a444476c7dac9349109e8db47cccd46cc2756b8b4ef13d66b26f9bcef131bbd)
(br 104
(pk 8 27 0x36b09154a8d79b3d8a1ba834a48a0cdae63dfe53fc6db7de946cdd6bc3d03f11e3077226146e6ad4a33dd555638f9aa68b31a82cd26e3caca31a9e7b66ea6184f22bac069279d2c621dd68f28ba75977bde2efbc3dc4c21d54c7c148aa54ff3756e45578cb5b720b2975e616e3eb50515a59f42df21b98422dc8947945f8d1670b8f778bb8c5dab17553d6a52cdb377a34422787e3799740d578d74f)
(br 101
(pk 0 0 0x0)
(br 74
(pk 8 23 0x2aeca5733e9c4dcc36dcf5cbb6781da67be1589554f2eec6d30392d142b1e158c47787fcc612b0409e1ee12586e5d4158ca66cd066b9cc7a7b46a3d058af30b4a9af6230a3455a798fbdfbe45308cbd74b66d1936d716b0b345e562f2bc2ef1f677a286f7723ec459c8a5363e192f7c12b44279be716d58e497706ab7cb34246efae4b1e679245347cc929f5e8fd4f34d11af7168285bd504ba9b66aac562f67ad49b6e5fea52cec244d6682db678c304a5345d2f137cddfbd106eeab229758d36debebbe26f9855cdf2a355)
(pk 9 28 0x62ace4513d92bfa374652c45a7ad4cfbb94e8d5ab09eca8916b9756428f60a5664a94a5d79b35d365e77c4e93a977a507c8a50e2d1596734b5c594a8d47aca6dae073da8edca37a9678c48d8d6bc234d7d5345d20a6b35aec2a3de8f7c91a84f249a4dc8dfd764b44459d168c7ba2eb5558c922ef7b71ee1bae85bf277d7984c25427915d64e93ba94383f7730959765fe8e6c451af7c3ecc9bf8eaa56db898aca35ba2fafc7daefe4503613d188fb412263514e78bc14ba6b8b044412b648667b4827f7c2daf3bf361695de4fa8216016f0cca4be4979ac8bd6e33977368d029263cd75fc18a746759efde24a2fa9b6479af4625845e8d0b1a7cd0536bbef5be397041f105ee0fc9abc5650ef0f22a6c7bc6aac8fbbb341bb3c6a17846fb4faccf045270cc5e5213c8aab759bebb9dd404373da34531eb12a25a08571e15a575967bc859e08af3ab09691ba7bc3c8aeb64f7c9b4d02c7a75648eba38203cd2cc78df455fc9beae2699223d3999eeb3f74a2b1777b04ef6f45883ea5d0a6d9b70562bb95269471e51bf6333f6f66f5bccdf31beecc230a2fb71a66974146fc24d47addde49d2f7c26a2f5e9d)))))))
(br 154
(pk 9 31 0x6ea51a9f7a24a28d5565529b29c4ffad7aca18d4788b93bde47186ff51b53c8e63ea705e534e9613abfef524d3dc411749de9dc15dfe751a8cfc225d1b68ea471dd1464ed9e6a1a71a9c5d61988b1a7dace0fb492bb6d1e51b891723fadc32ff3a98f8e3565feab5ffbc6a5fea7b9100727341f693360acf19c5e234b86e5d651f8a9a708e7665f1cc5ad433589854ede3d2fe3acd87dbae851e15a9c9d39a6150a901af2921ce9c154cef1f7e7773e9240c439ba6aff995c49d799bc47693edfe11769552ff525301c415df4d7f5a833354de669f657f8551d465d37977525feab4e51bbd7f7fcaa04c5277adee1171addc9217abfc041397c9293c91b78424552e3f0cd665f24a6ca69c34ebd15a70cdff5894aff24bbdcc735314c7a8d710d33dc92ca3fc20d625f0ccdeff9c4c2e69d0df929639c791e3de094d1a12efb22eee2b2dd713778082924a613dff5529ce68ff31ba8e1c1bbbcf340a7d1240c12eac8c7dee889c5e68feb29df68c45cc2ca1de8cba5f47b8b89925de8bdf)
(br 114
(br 140
(pk 7 19 0x1051edd5ba8adf76c5e970bb2ba47d8acc82dd7b6b9b7843b47877f5e677f94a2985ca09ebbaffeb34f3a82d643b61829a1504f8f29517045b65e45bdecaa43cbeb0987c8a8dc4c370efd652ca32e6a313a9f60ed777d6e9beff0e977a8d36dc8936344e900dfe51a9934ba26d91d8a7de2a245dd4d4a91)
(br 133
(pk 8 28 0x5d9d7ac5c8858fc7978ac3654f1278630f324fb445629b7cb5d6e6ba367dc91d4bcf798ebd46b14499b329f615c175ddc6be4aee3a407906fad375e9493a3edb6bf86ed77b8ebcd4da34e3642ffa703792b52eefef8b8bd1a94cca9e9b444b2f7347c8d328941234bd1138a6de6b2db4d10534866f595881add778c47124866bf9aea6b31e3788206ee6659c3a562d709edb1f7927163e20acf5a9e8c4d5aa8d11135119b308e91ef773ad5cb1bfcde4d8355)
(pk 9 26 0x3cd910525b255e81c21fdb149b32b225635c5774be82adcb3b2c47adf5c16a366f29ee971b8af4b5ec16ca8d79e682d05ffc2c7772eb2a0be8ee491e4113dae665e51ecda53dc7d03ebaa79ae7d8bbafb68beac49bede2c53d8fb2a7f879628f7d538c3c243a4f7af41be12a5dcba57af72cfd60ef9a2b0ddc37ca2252d74d85448e2efaf4db8d0af5a3ec8c5bb8b40c8ff31e82b4ccc7cc3d6bcbe452bb1882b7bb09dd4cea6c6eb25def213d6a88be4b15d5559847d9a535dec06e139937d8fb23c842b0424f2394076625afffb01b0964b5672ff8d23d651be6462f3eb00d8f65035ccc3a4a5f303d1b31f1f652c109e75a484a37722633158ec88407951e8d23fcd85ee1509412264e920d28fb612ceceaccf23942d8d0ae2bacf3156b90f2c2ab20363ce629c1092084d99fb59c19acf2966348ff350f464d)))
(br 104
(pk 7 26 0xc23dfac5092e884564b529cd1af3051791f64a5ca3ad654a4690d1c10d54a4978b2a6d14b22d56186bfa8deeb766b89aacc7c8a0a6eaf103f3ff18f73acf7185ef7f65a32e829f6bca5e26ab8c41abdca6a557aac758455ef3590109e45526eaaa23cd584a64975a68e1c10b1fb1b3c6fb20468dd6f330fd66bbf7a28d1f4ac96124a374f)
(br 74
(pk 8 24 0x3080faa7857f6068d73168c3776e84ca667b55a3c372a7bad5af7616a9592b394a965dc7ac56981c377c92d1406c6238a3ccf2be66eaccc256717826b8a8563da7b0a3504f639b5cf4d3d2cd71ee54b48ff320ee448f16f7c3ba2d18278eee26dd30b0d8a66347d7f2ee8b93ab11786e3ec96f0f0f4bfe8c5fae6107b77d70dd9efa2f79a08fb0e977c969d2618c48bea4624631e9a33e08bcbbf98dd5369a4169478dd449491a0adb1694bcfe9467520f79177a559e6c641c2044f492ab169153641de936eea355)
(pk 9 29 0x65238540788a3b8f1ef85a3467cb086e2b22ac967035eb188f78d9771408857ac796b296acc5619b1eecea6c5659df518bcdec498d0738f612a2c3d0a46b0a691a5e07beb842a12a49215823ccab17342af62916c787dae992a79b325040eb2535bb345a7530a295bec353af589209e7da087cb562d7a61de8f5bbc624daeebcef924baaf5fdbd035ccd93de6ba3166b4fa33247575bbc4b71377f7c927135317ae6645462b3bae8c0da9d6e1d2450b561eadf64b46dc4c8fc955aee24c697477e36bca74695e5af71ef18984531e5457bdcb3bd5477f149cc70f2fa36ab649ea92bf9f6e2519cd047ad30b07df4147ed74622f327bd5655d795f773dc8f7795a523c53de97712da59799d49bd11c634e67b9253437c1398f263e5d5ccd4659c41355cccb39a43a5e1ebcb7a496be4892def79bd7b10497465d6b97f2e95a515d4a62b4c79771f7d66ba6835c28f2ca48dd52ce6db3ce947ba691b0ff7c3577a96ac5d268063d86bca32ca4abcefe6c6a74ee5563)))))))))
(br 75
(br 240
(br 87
(pk 9 31 0x6eacd71f1a9ee21d1bb5aec52587545c649e3754d3fecb1dc71f17bd00d1bece0b6666d552b6bc2381c0d8202cad7367c6bf807be4336d6923ea528090d06354c4c552996e3eb30ba103716f55791825058a65acce6a103bb1cd5a064937bbe4884afda2455da847735b8fa0f581246737b12e2622d4da6551677c81bea262f5431312d1eb5aa1ca7aa4406f58531376219ea0d55aed5a45af3c40d25bf66947ad4aaeb6b839ea468d3d8515bea64574bc5c7fe8736452e166dca7881b8dbd262f536abd7f19f8f9ff8d3d908e3e155a237ab180f957616695a976de96922ff9bdf4f79e04fa8a62d2605d9c927b044c8976d26cfbd3d7ac86e53d684e1a0b7a5a416b37a533585a2c556f5dbd48469096d09ddf21a6af5fa6f4de2a9a807f64364eb2a8522034130cf613cf512035fc27b6e5c1204ebef35d24d7dafa50ef4f14533557d210a5dc7cd9c5987ff3d)
(br 82
(pk 9 27 0x7c87e350224b3a57a825663ab78cc35078192456bd2a7168359be4a76f03d65e67a9e62da67ab7942cfa71cd0c47079e639285bf19e6ca5e59b1445d1ec9a66f031dcdd4cccb35e477881effab46fdf2e35e62fa12ae1e11c1ddc021f3bd0d9bdb300bd87e21138ef072e3cfe45807a637186bec12de09d10e604d66f3dd42d77dca1abbc61895500a4847debbe94c55087e07ed86a43c3304b2e09ef923ea1eceaca12350134a627a538de064c4256d80d246b2eb3093d9fffb1a2b55ede8d30d2622d1acb8671e6d8d5e247087869955486bd85fbd2586bae5681a198de6c334cea1ad788ed7f50e2eb3df4e4d32dd8e6ca910ea7abbcd4f5c91a524c36349cb2865781137c595766dd68924e4d0939ab63cf1434d2bc9ed26435ff45655da3c26376839ac81ff5df7a931ef46cef353c48ebca1b4e7790c4a592cb2c46de9ec69324d46b7fe1af53d9227a5916c603e85e92ca621fd889142f3ef7fcef4746c6e11f04f696f33c7ab4f6c913d2626f108b4922f798121a7aedb7b5a2446a6f2634a229cdae619be093504a490d4aef9310d4b63c137635afcf3a73cfc4de435142378b994f791688a3fff8b3b698aecffac898d5f)
(pk 9 26 0xa17fc2fd885a875c262be438be3513c34f7b78989e8f5ef6624c42d42b1062341931de843c34b1b32842c481ee057e3d6621cde13c66591aa3c0d84bfe86ed0d24c4f5956448d0853d5f4a1ef23bc473ab590bdb017e235933d9cd94cc5312a9f4ee37d0b1c6c6d94f5dbd1ee7730cca91036f3435242d888bc46556f58c91789bc0e6f56e6f31a448742fa8f1ebde4b63b249bc5de8f2628e478eee632a4f37b18bcd75dff41a5228de2d13116f89356542d3662472f3bd245969c37531f0c1496bf67986f171f11be955a60731d947acf5dbd2291eb43509af126d721d0bbec535cf7bd4dc7ee7e23d935a81d1e5f799bda2b2988734c5d62d6d6ba3df51a77024f16ea98853c828e13c5a5d2dbdea6eaf6362877a22fb64357a9bbbe9259619bd0970eb4f1ab0a742474a79ac149d52ac826b5e68f0b608a1e1a49b6c3c6022a6495956b89af2ab633d986aa6504b0c2793a9129566bc9b8e5666f2f8193a59cf75290ddf245d63ba37ff1b7e80a3d9505ff03699bc13cfadbb6a6ad77d5f0d02237c357e7def87fff0491922ca097db25fa18cf83a21e71986d70fdcc6f4c43be07051b6d86677636523d2905ec8ff335cd)))
(br 229
(br 102
(pk 8 30 0x42f665bc41476b16682e07a4c24a1ca039eb3d87d4ca04f56f56a3c1dfbc7af50f5bcb22f54f61651603b347a263e4537599425e51f788e556b24706f84129a65add334c7a6b16877b2f1552846d0b5a4c5e202fda351ec237e5c6262d303817cae659084142fd4059ec6c273e3e6304d0b09cc9a3d34b3cf62dfa287d6ecb22858c2c0e6f82e54daac19dd827d9f52cf1f066cc47af617a3a447ad69ed9e0ad11bf2b09347a73eb30a849a66e5478a624db2354d4b64de1be8ea12844b097f4c1647d9ad23d956585312355b4e238efd7bd)
(br 82
(pk 9 31 0x2375e5955699ecffcce612477ec0e5f6c2e59e7f4371434e2c738c461afca4dd4e12b2279372288bbaaf2be9ca7b2cc4ad05d42cc6bd0a1079bfcc678c4a1ca56bdb2c4d18d1416cb4e1337247694e771ede6ca13cafda96539157c7a0b589de3301699b69ddf59b09b4931e2cc66d31279807e991cf42c968d09613d837b2976d3bd7c1806db69c2566ef6f869de3f094bb0c5f62fd7d837067a76b4c76eff7942bec2488dbda2407a8445da4bb13bd76a719964c3713ac65e9942370665ecf0cf842f1794b31a21bcc3377e3cc929fbce2dfea0b07b4ec66fbffdea117a35f51e6145657592c4d121c5a5b75bbd09705cb6a66d36877981734b79de0f0104b2ed827c584f3651bdec7e3bece78a858405969cf330ff4cdf0d1999e94a8f11f287bc5af171324ef26f8494bdf3bdbc93c93269cea589eade21ba66fa94175ff28cb07334f48632b2c7a73933dacc6f5f236ca3dc531)
(br 87
(pk 8 25 0x10cbfe983a890890db30ad137b18c7ea0a07b4f5931a63c5996eb2aabc5da84eb2985f5662ad229a75eff974c34c6cb12f4ebfa4cd243736f4160b8b5310ce1608ad4913eeb7710dac0b1f945a84ab33bf6a3c59145affb7add67abcaaeb32f8f8cae60e057b0ab63e3eff8b0591dff5ab3a21dd63728f898e9a84aacd03abc97659a79e539310903bbd5eefb4f3580eaa0b4d156d416278d30d10ffe6f522eb5d92eddf53d8506e7b218206f51dbbccb35a951b70e9cf6496d84f4994e911237f0115369022e196811eb7fc394501a32816e1fbd32839e90d035a6cf57b7a24b2c3d24a2947c65e33dfd)
(pk 8 28 0x77e329abc61d2ac40b2d4c4df940bea198ee5f598fd5a1fb19bec8f6aa02c165598ff7aeb017d4df9e01fa11fd40f1ddb649558b5d6fb766f7ccca619d704f44158943b67b6882ead23fab7af1798ee551b8d113e6e1befd9f5e30d05e63b34b7a5505d4aaf8f1bdcd640e55358859d679b87b1bbe7b3d5be091de2731e31a7e2fb3d3182239980af1558eed132e08847a3f1b92ecc4d63d3dabdb60a73ca52c7805e35cfcd3123da60212aeef1678123dd36cec60bb6cb307598215fa77747e5285b683d6fa508e7fef356c37343c449a7f502b4ca70d0d30b677a413d10e3d94a1619650d4dd660adeb1bc6b43dfa36c0f05d7e50d97de19eead5a8ee5541eb1877659af29dcf345e17b49645))))
(br 262
(br 87
(pk 9 29 0x3c4f54916ad5a608976e6644aaaf97758cead7fcd67aa1a352981b755e55e9ab4c5c6ff9af295e46d0b3333d8f8f99ef60dc8c97699315db1bc5ff77d8c4c1110f6f45808fa84add3481b4c98a4c1b8b4d2357fce5891646ebcffe7807f67a83d56de9a64d869bdb332be63c031b85a121db48077491299dc3bfec044ee923d4224516a3ccb35abfc4eb16d0bfe0477a778094e1a57b9d2554b926ce09ea262248cf614c67b0b39909950dfa395aa5cff8b02c34aace9bc07f537aef57a398704869bdbd4520d08248c86b2c47c649d68c31194eec0af6eb03983fb1aa1aaf4790b5caffa2ce86bfe6452623039968c51e55733ec69660bad50bf68d29a1a7effe1c852b75f28e6bb04c348ad7462debac0eaf322659764d399140ff58a0a0dda038b39220a161df169cf61def23521b7f0ee9d1676f86f3b922e21dc2224468fda94e7bc62539bc9d37d29ebb9df86f87877eb14eff1d61554a56bb7b4278a842c1159b44d2c3228bbfaa9c3ee84f5d73dddf75917d237ad282976eb2968de7b1be1a37cd8de3a8b1a427153137bff3d)
(br 102
(pk 8 31 0x285671aed29ee3e6f24922f10fbe8f5a6659469dc8e1e83b4da648b18ec4bea9de929817c4c88840e7b1cb3cb35aa516a349a47179bc2c24a451a5323e5de89a73135247acaef551df8da6c309b13d6e50e982895692795a7250e3678148c9a0916052f3bdec791a1051c866da4d3785e5193431a598f1228e1deefd4137d41ce63d4f74cd30a2f6512c5aecbfd92ce33d4964eb2b19cd2337117eb)
(br 92
(pk 8 26 0x209eb655ec67b8d6557fefd772fb1cbe9bda612ffb15368f249dd7f9e2abbf0d3bfe2ca46f9bc3c03c0ca6658fcf6efbcc8e8d3524b6de2e623849ceb40daed4217faefea23a1286946a2d4dd56de9bd317d73c1cef64cb23937e32385ddba87dcdd0e503fdbb35e4172efc4946b9d38d18236e08f477ea245ed6206fa5082e53244848faf886ae62ad6929e48a394376b36180473068771e8f2c663f33daad4cc629b98f425056a07db1babbf6441f137bccf74a78d79e2c3164df04d434e96855e356de51ce3d31)
(pk 9 28 0x7932bfeaa436b542490d58650fa879f1318b2853117f06568065aafca6af4816d69aaf8451abd51dba6d6fbccc65a0b72dfdc494f2bf29552278a6232c9bd498a6ef4b6fbe2ef29a7423bbc4ec5fe1a509db694267497c0d788ef4e6490d3d2627df56781cfdf59b764bbbf6df29dfb21c0394f6262eb53a1abc914d2434d5ff2ab7a0c35509bfa9e1af7cf17fd225956b2d7aec480f51fd74c910cde916bf6ff873cb8cf5a16f4773d52d4e654c47306bce9412994e66a4b6d3d8842c352d00d294be92948e4b8ba732c9ccaaf4c471b32fb78df1a4d443a51337a47536815fd273c5312c9d85bdf098f04c7740d7ed17d1f84f4bb69c5777303598ea9b91c8a077d6788a5eaf5fd3f9b2bacf3179a85f6a434f5a1b213725bd1e7998c05bfbe07c6a06d7f09ee3e8c595794dcefaab7a5affc697f1eb424c58d9695e97132388ec939aec1ffe25fd1461ffd5a869926a13d5e5e7be1879235528330f9930d57acc13bd2edbc35ef8b498b7cc93be436faed4a22f884f2fe9d5b37ef9b))))
(br 82
(br 169
(pk 8 24 0x16221f684f69161fb66f82e4c3ac6d7f087cc423f9ddcef12accef433bcce3e8f76cda6a1cddc86791b11201fdf4a23848e42e01f640e73529c476211b813bd598ed4ac62167aeef502798e74a79a48ecc367bd4122c063cf30d768671b9789882db63c7a2f2d04f6f04d063ec43ac407ccd6d77d22acd9e731cf19e68dfa8f36f5a524b27e399ba5ecf1f9e7f56b7729d65bd761a898d)
(pk 9 29 0x15aa10dd56b2018d5daccef0907962e659f31dfe7f26742c7e49ec867fa0b217a8c4c50e51b8bbe9f2cf30357f4705acf1f11fe4cf3929bd64fe3422979ea2d7efa9bbe44e650b09dae48aedea61925d6ff81d64d3cc449748fdf32630cf3498fdd3484a4c59de865e7b879c5d624f1b999998c6e553221c86a24fc2d8f0380f8a2108c875d8084516d35d81c46357a92d4e5566923e604fa80c68351605d268f46d922aeebcf377ef4352348606f79c4bc7af5bfe2f0b229cc73352ce1a0b6f6f55f97691e433740f4c27011180fea7aacdbc169162b3c93fb84eb2312ff4eb26d45869bd6b03eaa434aab23f6981abb54cc27fa09e12ef923771a7ccdb69eb986799bc0eb212c29883706e19f5afe509899b60eb2489b7cc0f009c498a398ad33904fc8910bc2096ff53d))
(br 102
(pk 8 24 0xfc72c8e074c584b31e8d11850105e517879daad39aed4236cdf72fbda2736102ac46a4445ed378ecd3f15b994bd1b8c039ffd073642de22631e59234691c9abb50af82d167a32a4524da6db21842c9a3c591e16c277017d23d7c165e0b34cf2ca7a34cf6af7a7a07758c4d643d0a12522075b8dca105c42eb079a672f93ae3ca1c232c79fa5591a359e4c4a14d2851a5e309edd9bc6f17ace32858c9bddd683dd301e06156e31328522d156ac8bf5)
(br 87
(pk 8 28 0x78c34926b1a7e51e618d31248986fda341f68fa86aaf43498909e6661281e7134a3da2b36f40d267fc3ea1168b04a3b7590cc307dea168d59d59ea17761442730291e2d949b917bc0a8625a4ebc0b560bb314da70d1a5bc83d675b2dd91e16e605fab0f682dea46411961b9d986d15ba3c868d2ac1cd31d54a71f5396040b2603e28172815eb0d11884de734c4087851277a191ed66902dd843c8cdecebf673023973c86fd022b56570ddf236ef968f516de398382d22eb32c21ff91b6b023f46f0b1d40e1201b7c17d7fc8a37a62eb7ac34f48f32a18fba81245a623c5c105fa9a6ddf136b79ac838afa44ddf67e3)
(pk 9 29 0x589aaf83e9b848edcb1c7686bba1e694daf32fb0c43531a50d79a4892557a8d7e6ca48fc1f127d5a63b9056556d3eb0a7c908d2838c6dc1f10f1701f2deb073d6e5dda6ded996562eb07dcb7a80b459e12a187a461eabd9e1eaabd4a3ff423ebfd7921aa742285df1d9bdd7040eb7097d118d39eb31fc6850efa6a9b9661add6f4a1f511bbeb767c787a496f556af2ef0d21e520816c837a120e3126221ef878b2147a1b9eebbaa965ac461efd5599d7ae79bade69b15e21bb3d4208aac84b3248f72d38fa8f2ad91ab3c7be66d81c1f022866ea2165637d67abcb35579d68012489ecff52ef8d5776509ea3b82410f8bf83df11cfd9e237d24cf4ca037d76c63b35a143d6bbfa91eecdb12c33685f8f4126f955ac5c6cf1eb988605f5013d64c332c9091a7e5fe788c03945f3d0fc6268d4341cb3036f1a2e23ba958c8e8d11885958b561f8f5cc358f00634dea56e8f477437cd31cd)))))))
(br 229
(br 42
(br 137
(pk 9 26 0x616529517fe6b1ee09979626ffea53d9c3077d6db2852c8b387765fbac8a550e5cdffad26eb2129c4d2c914d2bbdcb036bb8d31e5f0b8779e11c2ede38a946f3484afe2f52b34e5d91e9bd920afd84bc7e5de53084b292c8a1482b29a22d687e2585072ff6a4dd4bff7daf0494a76c3169b8ec5eb207655fc3bb88b20e095a0f0ed5d9e6f94e53a91201dc7183b715501c3b89eb577c7817e926c30185c45ce2af7d036da4e61ed3ad14a94f426d5692cad552ff6d822cb8a28820d133d904a4af1e03cf20a3d7c24a96bb955b55a7203ee6579b8be2992f6c13ddf86cc411c3828ba6d94a47a7313c0b5a17df2d40e829bb3d66b25fa71a406db4e536f8680eff5dd274fb6b55281e6ddfe0896ae451fb2965bc06a44dbaff6b525b4871397b20b29ec898933a6b418f3fe8fcf5994eb29a4d8fdd6cab52582203fdd690684ca05827b599673d2ead1eaa889af8a1dd56ac8ab2a0b3c1537fbbd)
(br 112
(pk 8 27 0x2234bff469ed944902533fe765fc4aec8ed1569ff23ab59aaa1be92ba8cae3df1ba9dc1df36ee1973d2c5ec6472eba9e1dd7f489375e3e9d68f2a29bf9be8d52abdc45e82f51e96e43ca35a495e5d49617b3cd6cab7cc41c38a9398e3df46b7893e6258e465417981d2e97fe7fc4a28ca960097ffc2b8433f878f2faf72b424f580f4d666f34fbeb745799eeb212ff94e1a105265a03cae2b239d684b6893ada50e3778d805644f1c724925fc1cca07868b3bba45e74e0eeaaeb17ab42faf32fffbc555929f2bff42669940e3df316f80d625229a52ffbfa351e0ff4e4ca62cebe529a7927647d979b8852e34e1d48ab1169171c7251fed153afe13c4c036d414797d4ee2f329b8fc342f41b33294cb134c0e37a5169568407798077fca47437bd31)
(br 92
(pk 9 37 0x5943d648607f53994292128ee1d61aef97d66a629ed8e1c35d6d217a0669e486903e1c11a48621fab88a14defc5a70d2577e3fc56c34e3bd1ba965c4a9941750a441dec8bfdf434371e96bea3f5d90d7b80e86b31391c42dec93717318e3040e3a84a489bcd6a5e26f331b99843767904aac9a4c93b37bd212bcce65f2929a974c735d9ad6a3d222f7ca2ffcb5a610ac159d09bd23a6e4977d7723fe1aa15589a731a8449869c45455738f0185a3d5a3d2b955267363039b68f5981ac5426977ec94277db7ea4368a3cd2da0fad4b21759c13584b0cf55381627c346ea5445cd1f2cf878a6792caa8dd78994fe9358242eaf8d0116ea0ab5038ca7bad586878670dad64970386986610a13bbe8697c040e0ac4257ecb3b4f1dd9d0afaaee69bdd9e593f294da226f26f28548e82e67b32a09e807858f028f5651ed6e204a085db2c9eeb53db2b457e9baf0c957590a736885c35c69cfcd31318dd6fd7f9ee3b90d3dc7745d4bff)
(br 87
(pk 9 23 0x59775a827326fff33dea7ba6d96b30384b7341039ef0d2b40eaa637b3fe77019eb0576070a7a966ab427fdea7a38704675085bd2ad653883d3f55de82cc6d1bb1db2be81c7aa12a5dd34b35db286f5e4dc7605ce682de56b870d1c73109e635b9cfac7a0a5dca815542a0eb302abc542427b1e98cb1c92ffe2964adf7a1dc24fb0d635d8a954f483a4a287a12304fd96716437a9bdc5c35a81c09dc49ba7bb5fb51ae5a5d4a6f7781c08e52494aec7e5e6993576494532a6cab427314d42efabd9e6b151cf4c91c61bc5bd56a06716d90c165a15d339d695e3db30a5cdb5ea822a3b828f4bfd09eb5a41b304f120b4986d38fd9c3391670d34cb41398f454e1e789a5a0efba0ddbe73388a9347ad6154bb87df02e3a850fcf52f07058167214aafd87254f703abc2a0a5e1565814fc039703b6d9e2a3fca77c89b9e98aa77b6e5ebd23785c77679ee07b52d68531)
(pk 9 29 0x8ee2072a965ace1ffc3b53528e337268a7ea7dbb3ff5aaf15e8a01bfadd772f754923d5422e35fce6b22f0f849c60bab4f205349bc76064d56a844a94776d896f62cb8d38db12c314ee64deed426b3d8bc7e4bca1785f3757be81caaf32f96429ed98a38f35381e50dfca7bc88b89e8f37e33acf75f8e5667309f188ee5f6d3db3cbfcdfbc7a0db5b47c1d3acc715f326c94f333878ee4b11f58853dc4c1d514e2eeb22e8db683653cdc696f8ad716513c0603e5dfc17b8b3caef303c96bfa91548a6f92c49b2245522b263c6915e352622890b871a75ff6ddf0d14aef61858bcbbcabfb898bbdd26ac4f6011342869d68aaf1dc97297bdb74e657105e399c683746a584b0a3f46859ec4bfd94e5ecabecf302fd56c7962b212911c5bfd43f0933cf542caad759de5e4bde9a6291dd952887e63d179df69e54688ea5713f330c95d42fa9e22a3c2c2733386995922d7998999c5dc4de91c9ed1a45479bceaa70776fa1ad9dc4c1721a47de67de77b53e847302e8ff35902a3e8594ef64fa46f896196414071a35b9b299fea52591602650b6f234a56f2f033050972acdba65bf81eda3ba8565e65fd323534b73d714c66ca1ec921c1)))))
(br 133
(pk 8 30 0xcda17ec074d0d5092caafd90d2abebdc98809bd7e7e69a84de1b9251ecb334549899ba6d9d775bbac96fde324eacb2420ddec8ff126abcd763bb31acf9826afb6347b4f5c280b9a8d2fb6ce06b529ff67b9ec5914c6da79dda5cae7d1cbbe5769931026f228586e1fd6bf67b9b0ceef829df473d00dc4f649310603c4a94034e50b79267650c7e692e09427b229356504bcd7086ddde8d416694336fd91a831b578becbc59ba46e011225e8f1ebd936df4604f5304f24927b40fd72e1e44c7d9b535df027bbd4e434354c2749b6d93ba36abd28dd121715db65cd3376ed0409c43b5fc16251a0ba0a94869609416f208ce7a02891f9ec98c7e1)
(br 140
(pk 9 26 0x1b49886e826f1312f679360f131bf935d66d45058be84a179bec7883b6cf56acc9111d4a9c4f2090437a72a2089eef1546cdf29afe452cd38924c34b6c27e937526f263bafd99eba4f421e6933bba2c59f184da7479051498bd8bc3dda7eca8d3478ec43ceada697fc6ea7a7134c416a4db5a699041dc4cf6f759c80c0ef2244c5e3b056d0141143b49bc7e678963478dc338bc9a21e6f6d0384d9e118efde6cf3781db5d652d92ef051eaa70ca5fb3d262cc4f62ada67468dfeb593797c0b1e939648d0b8cc35a59d336cb39afda6de26f612389178a1dacf37839848e6f5fc249d47bad429bae1af0afe6959ac4de494b8497d1a8f70c456eaa999854bcd36eb4b1773d1f8a84a3b80e3d151df0bcc5e820f709bdb69ca779acbec68f3f1277bcb2fb5e41149547ac56675fd453e8f50523460a839f442e749ed663d374ce3b0f564d25a3e3b1689c832e1af0a91a54e16250aacfbc1827a4d2e49eb94ab89750eee1e3b2f0278b59da17af8cf698f24e8f0b36b4a6d776124f5ad72fe3007bb059e4d596f14a8536c2a7789b65353c104af65f56895d)
(br 154
(br 126
(pk 7 23 0x5ec22de64da3b9bf6074b99e9aa111b388bbf415926e549b3d26ccf2f5bd180d625f378de9bb8ace4985de3d590a4105f340ff085532fdee1bcbc7ef166208a3404fdf99cc7ab50966c44da4137b4ca52e9b6d06134e69b36cc30a6dfc03de69c1596ddb)
(br 166
(pk 6 18 0xfdc163071eacc54c9b5c21984a0ac1d318788fa1db4696d89469b4c95db26129a32357de60e22c7a4d82216986610aba6ec669296d6f)
(pk 9 28 0x1ae9be38edab429ef0903d1b611f57584ef52120ce27fc8f26fff592eaaa497e9bdb26d345dc9bf97fa305c3491da576feda029b9360f0e4a67fefeb53db4f09f4962f4dd2abaddf46c9a4b4dc0fbcf5ab40b059e1985ad5a610f6453ef8a614e6e96d33ff9928b561e182ac8f278b953f242851bc361c6cb3865d10b3c1622375143f0cee1f86e16973db3cabe6615971177f64d9e69a732ea0ac848387fd497fdb77d92b2a1cf469648574df0cf6fda858719c47745c1656fd5092d1e573867dff858ee0b4b737ece19d75acfc62eb4f25b3d1e0e38784becf0969f04077133fcc07b3c7c2e811c23dfa6eafd95d8cbf16b71cc255b9e633c89a5e3b829c30730e985fe649b0a58d3068f2f8481e0f88c35b46279042da65f5895b46bf7d2a3be520d1b46a0a6e8f0aab44ac49a5e769f5a68f0cd620b9b711c5df9229f30e3367b7fc147a2abf4126bbebe779c6cc0ba362ac6b137c750ea0de69b8d392714923df6c82ba6eb4ba6e78b7d9259f9925ffa3450aabb9babc5113dbcc37648ff1b3d85d62a47b88f542a3cd)))
(br 126
(pk 9 25 0x3c4482e8f7793a71468c2dd608db1baeee8729824172fb7b693a333ab38982f1e02e4a05d48d3c2e3dc3cdf1e2dae64a7916cb09bb04d9d7e4b17a6c2936d716a1c61cf3c7a820227b85563988768c2e67eb25ab8688a6c7e142da1e3e6bbc413a6a302fde16bdc52d7c25961852248a2ca80b848e2ea40546a624f1a3b710edb7243885e3cdb4e589be9402a538dfc0bc2ab1d4ccc2f47607a8ca57f4df78045536454781ec601a56497f713bdbc71823789c5e8d2fe7514c2edf9b8e1b43809556ad3d8d5e4737f782e148b8f0284e685d71c691f4266844ef368b051796f8c0cefa105893ce34034f36479e60621056985cdb88266142e09e94682e0c6c0a0efc347fbf6451bdbe2c0a1126f6735dcce207253f4c160442950aafe8d2f26e846fc786f223c6f838c0a2c1102bce6cf70f33ef163d269cc036eb040686028f29cb42d9b03e1089d95a81de71a6ddb55930d81e5f11f29985c5dc4d42c67b20b798635660b57af2f1da77b7cf38f3a9bb2e43259cc9d50acb671f83153da343309d27187accbedb1b1848225d359469bde6e21de7722b7d2ea166bc4e20ba91be21ed701ee66baf82eb31b42a6985bccd19a844a87)
(br 158
(pk 3 5 0x34d1cd712027141)
(br 210
(pk 9 32 0x5d02ad63c2c866669702c114a3aed978bf623ecb5957ae18ecb5d6608aac5a148a0e7b759de82421fbdcc79e1af8d6459ee027b77d6aec829a57a0978293ded4137d759ad767fd15ff66cef1263fcc7a28f88a7e0936a95d058dc5d50e09a7731a6e616bb123e2cd00bc524170a75ddebfbe925623b3bc084e098d52a0bbea60b06c48a74ddc9369afdf4e1551dc4168a54c6731541298484953291ebe9de542720c998e5c5273a51170b91ee2b35d244a5a78c4d753a094c4ba535fbc978c4eff31eb794ec6ce98c84e659a28ba2ca4eb674cb398e4f705bb1ecee39eb82d2f5a3f174760bf40dceb2173245ba65943a3146a3c930440e8f69a348613f4573793aa7245aebb699facc17694e3f01eb58df48a496b9f522d32a293d26e100f0e46fa93dd7bcefbbfbbe7b8673b9934a2290d5e3a84a48afea1ca5b3122f60fd9f26efac492e22289c7172fee34e33ce554d339acbcd2c77fd532c63478f7b78a56f826870a86ed32440b6ac9bceccf6d66282b2f38fa3)
(pk 9 24 0x150e5cc7bae051b52bb2186612cc360ac9f7c3b9878bfc983cbe1ef081ecceb5524e090454c27a49630aa0a469c44c3dc22f2facc7b8237091a76f09def53a3677db8ed3697dff614bc69ff8f04f6ba9ec84530eec9913599bdff5917e35051e9622d791fe653a4c1624ef9238456e1525a812f8a74cc38cb57b2d7adf4b5bf444410aad551481caa0221412fb4df4bedd6bf4473cb2095dd7e613bd3a941775a8445e34a73dcd117b12c9651c53a688bac6eb5ac656dd9420e75c682491d4fd73ada798fbed358aca297752ffc8e7b0391bd68258953240c1fe7b248f4dfef0e4eef34519ee61795414b0cff356a28b4df7648858a2c98663b798bd1a5f1e9bd051fdf12c7f6425a495d5a02266c6ef4e926a639a080e54331eac91bb69c77d6a9cf64911c3bc37f3bcae9d0bcee47fc68e71fae156d444f63f6166d0d1de5c3))))))))
(br 133
(pk 9 30 0x5f893b537015fe1a019aa264e86a86726192c6fa70280a9c6e308930c0a04bfdf179041486893ba9873a59d11595fa6209e64d399abf4c4aa4b49937539be08bfc49b9864c5645e8886ef704d8bcc30f36b4820b1a10f147b892f8280c794ebbbe8a7be61bacf758a3eecc2090a7752aafe1b9df8db6c27a22ad52b7cb2f15dd9217a88a36fa02a55fcc33dc9882a9cab42452fd4e0a4ebc534078af6a7dd3087851fb15d629d2ec9ef9e81442fd88c7a0c4d1a8392219963e664ab5764d6f18f0a849a21038dcef58859782f4c542a70977cdf1a79c7839ef61cd962065256c99df649682187ac47ba866974981e28a5bc292f539269d56ed184bc98c6883644c5646bdeef9bd1adf10e3cbfd0d18eb0ff4fbc47a1e70efef917a4e29262028d924f6a72cf4649a6b18a6ec2926c9838736407a11651c0ec4b25f25e4e07a4d62eb77c4380c69ded3318b6f3bc0ebb2ee4d65367bad00407e15993489df8fd7)
(br 105
(pk 9 28 0x9178fdd76db7a3c7ea38c2a719ae2c3bb5de203ada714aa9bd77d89aedab18d368a7bdbc4b4dc48379ed3c34bb4504bbcc27239975094448aad474374c6302c309352bf923377b9a63d5daf8071252938858cde8d3dd115f97d3111b12c92bb1ac5b4deab778b54ad3d115f97cc25d48a73931be70f03661a70eef71ce350d3519e25b621ea57ecfdf7e083f5facbccf62339965dffa52166a01d72442f48690e88bc4bf435114c4d74911d06954250b0c9bd6e690d6fb0a9274278f26ea552b52c333befe77cd473571266e6b914ee1abbec4efda77d935c6b111153137b2493bb28634cf6b9df2d62aca6eda7794b78d69ccf29ecc114d4ec26f1aa468c52398e75bde070e6cb154201fe84a67613bcbc93d0e125896448bc7ba8b14a2c531b57379260289c1c15d)
(br 49
(br 112
(pk 7 22 0xbedf2358f29a6ea77d378ce477cae90e443b5cc738d9decf07abc1fa9d5bb6c8d33f10e8dabccb9733df634c6eb23e6c89ab48a39a38775f18fad9636f7bbeb3f51b0057f3ccfaff32bc55457d8229dae5207fa8d47acd2ec511bbecfc262bfe616b35fe90dd3c395f3cd8a8e7b087b3e09ae350cdd6970951b52819f54d4fdf17c7343417db30094cf1a76f3d)
(br 140
(pk 7 24 0x3bc25aec235c720f19cf629097dc234927813d3be5cc31a039fab43df305b79deeb628fc0e06028d09da52c788f0b643d82239cace2948cef104b5a851158badae9b2c9e98458859d31857d2cd99f4fc17b4b3ad5d)
(br 103
(pk 7 24 0x73ff10e8daee7fd74357b9254aa738b8f77b0d5be3393a1ac10e55ecf1ee13ff29ecc42eedad5084d5fcd49baff691c3c2f405661986a69db46cdf17d84bb92b27994a48439deaaa6324d5ee2f8f4332e94de6b34e248255d830d04ec330eb90d79a856566d78d)
(pk 9 29 0x77510cdadc93cbed0564d6239f95556030b6d231cd642c47f21fb69ecd6ef811074f770f10f1dc7ef3375967f2230a01dcc9ab75080acc8e49fae3ac9a070525c3435d78d09aa58f3781ef956a6eb2824dcbe78cf0d4e54e830d50acd65ae7a156c934213d4455a4de785addee1a833cdb68287ad639e32981d5b0d41590d5e2b56d8ee04aeb67609b7643fef10ab61a59164d508d67aba63d711e978605017e58c8a52ad0d58a45b27b88a7e9b5d1180d781a61a12ba59dd64311718849acf21a43e092ea47e4a7ed11ee6462b477da6ea3d3d82a945986d7c23be3d3bcd87a07d7ef2f398984672ea24eea59d665b9c88ac3c4da787e8e10e02c959a36538687af721a437bfcccc26bf7d66dd46d33d4cc4b8b0fdbd3a3089f133d7f4d1cc73a58f4687b971e99d6f5997e091e8db259d0a622e9be078f4a683765902373ef038f41ee7accb3813e51c331438e3c9bb4f69def66316af9bf3))))
(br 231
(br 140
(pk 8 33 0xba13b3a9703a6c333597cde21e10e9a52268f7ebad1e6bb6d9ccc09ae82427588781e8db4ef47a34fc5d51e86918ba3d479c38342244be0750942aa4d7fcded334fbd1a97b330a588272989f4bb8c4161a76da6c7e02a124498866daa32f3ea3fcc4c4feea059bc126bcdae37308d33982077d25985313e9f8725e4da6a29f6b4451787b84922ed2985bdde2ecdc30f5278ed0e63c44eb458d3c55f9156619a3c4247eb8378d79b355a04cdac891bf4247692e0d1a53fd0a6b9ed9)
(br 154
(pk 7 26 0xbff79b6c8fb37c53b32b46e25e49497e9884c76df48ba6eda13e363494a4898b6fbe2492fdf590b7994866387a366fa28bf56f7b788ded9a4ae452977db4d46d9a6364947b864c534c9822f274098eabfc334b95fbe4dc6afe39d98de0457126da48fb1bd345ff36987537a917c4f14cdcb3da2959b6d9a7)
(pk 9 24 0x1df2e236a76bcd9dd2f4ccdf54e2fef594685bcc9a79a29a8e643ab455a5578e784c621f04218093504d5df2484887618f3751af7a3de65f621d1b0951a7b57b0914058d2703592394dae39d387c76a35e66fa857f47fd1ff8f5391cf61bacd1b3ae3496be114a4be573781bbe97ef0dd1a5e010dd1ec2e67d821dcdf3d9df8a35e10ef4e4991d6eef62822d31e4aa45f13ad6e5510ffcfb04f68c9b8a5b28f094dcd435ef9b63bebacc835e276342f443b3126fe2a156e68a7c28d1a97d4a26c13cf34f1a377a3c3b858b409a4ef49750442f58c054f7905b6ac94be67790e6da710f2c8525db414a603563ce6d4e7a1dca5bfb6c43dc4c9981fe137d1be2d0e07bcdb5646b1b3a847c6f9a94db64d5953bcde2a43da6ecd1f422161052945a2c37ef6623ed1b3be243d472cef159934171ef35946986083726c28ff19361743b3a6215f647aba80a26af84f352ad27b3a2ffd10f37c8adb24c100ebc9be303c27b6cae6ff78a729cdc485e98c13048714a9c9d13adfe2a114c27a5caa13a36bf90eb5668f5d)))
(br 91
(pk 9 25 0x16253b3d262d1a6d097fc6dcd8fb26f40814bcda8ff337a9b01259befa2f473d898a28f19b4358a3f7fc4386e7b057d35e8567bc868bf1364458f2624db7df4f66a4dde6deb356426b417765685fa75686bff54cc86e9f36cd479912b46e7b23cdbac8a62ddc9688afc86d393aa510e94f37df2d726f5a644d77be18988e921b42e600af9ff6f54fb4db2e6d8d3ad424b3d97ddf58f9965e7f24b9171456acd3b78de039e468dc02737d3cd15ff8fa308abecf821754695dfb37bada62f08be2ffa6cba9c8cfb4370b226c577d9e0de0e13694d7f03d4a0fdcd4abc83bd678a5b4d4c50a971ccbc2dae433694ea5efb26b821d9a3aa97ed7f2bb3c43c2573c221905a52629a4c79054ade1cd4b6c6a02607820b56aea39c453602764de855b95b4e24a7bb5d)
(br 35
(pk 9 25 0x22cd936728dff8223c9268d84bca621626215e22629a51d93dacc3d29238668f469ef5c5fa15699264893494c43c9b3a8870194ab824a55a4c63c14d334d982ca708be19ed852befb6251d9868a44c50d128f59ac493371a4371bcfd4a21c04c885ef6610a04b2f4f48f43184f64c35d713149a356546ad78aa91f065cb0d89afa162fc79486f3637a3e5c97b237eb80428a564f43dc2820bf924909e533d4113bd024fd05f4c214f60dc5d784c5e6235f39ab68cbe47a6c6fcf551554779262a1788935ffa7e33e6d7eabe187efb5e7d644ab322cf095957fc8de5e2f99ee62f1b91fae03c05f51b39a3c9212cb1bd9b0a51c1285ae35578b12e7b67c109599cd463f297dc215424e4dee13586af728cceef82352cf38bb899ee8da627fd3a1df5d64f682473dfeea3fe0d4e2c91fe92e13051fbd68723d5c5f2f2084f89ff70dcc522c82f12c8b7d5dd782eb4538b4d48a577a4065f3790d1e9ba5ca56270db995f67058f448ff9a9cd42b364ae1e8885f352977a6e8f2bc4826b4def48a795f4a5910d5e06db82b167a3cb34abb14b9ab52cc36b8d20bb2a125a3cde4112d704a915cf44dd6609369c97addef70f5d)
(pk 8 31 0xefb2935192899a8dc4d7f85e88752808438ff0d4ef7949c556f01e4aec554882ba97fe6aa310e02f14788792c37f3c474877b71e429fff0c1aa8cee8d410451b55859752e573dd84e2f4e5e4a4916147859c5f5c8d8034e6f479aaec4cca74909e9d3ffb6044c3e2ab2ae34251e1def252b6e6cf10b6ea2ba94c451d3b8655ad28d674200b879afd899afe7d5d5f9555abfd272985e8872480b13363941a74b825483512de3244f78251470efe34574ba6eef09e530922f86c9417ef099221e3cc91cb6a6eb358acbae8c53649b6ef1e89594166a351e98c343550ab44c6f2c3))))))))))))))
(br 126
(br 139
(br 112
(br 110
(pk 9 21 0x970e2460c8a83527b1cb6b72df18da02d51d837d20a8c9792e5f7b0d72a9b6d11b1c674cc78a9788b55b3c0e8883d2f4aa733d8ef09ea61d6254ce0c9e428950f52a5f52ef648342ade691d8e625662eb2e4392e25afade0b2816efd76319c325433faa5c2671b1a99ee2b31f7ce6a82ceca2c704d88e234a915e369bac79c251c6952649ed0b7922a17ae75ffbfd219e73e90e79cbe3a5b90d66070e8bdb5e304f4a5c3a6f6998070ac42f65b258a12acc512b94712947b3baf464a6a9961dbdb7c5c8821c14d8773d7dc4cb6f117caa1a7aed1e3aa6f96db486868c8bea56a8ce3c9a8f155e745d1c8204bbdea677c81a235f038599eca7ca581ad578adc2c46b133dcc65ab84b2e2fbd75c17b4da5b8925a65de0cf6f95f22339ca2b7d7309e2ed9c1a77b3c5950610f1bbc3bd7dcc32c1e1066320c9e4196ea5acc2531864c895cf30ddc5ff10bf3)
(br 82
(pk 8 20 0x90bb76ea3b094447c701a0e1fe6861f641647616587f8cfd9187ee61c5cd6202e3e4b611fe78878fdbe59e7ef081ac76baade20723ee8305b9650e38888bc2034bcb3020b6f08f95ec6585b98ef06a25fd85fb39ac4de27b63859f994a1258dec8df87970534b2e02190783255bc7d4465591dccc5079644b1af98e84c5b0e8d8491809c4135611e30c9fb7b669aee6c5038fcb2d331e5e946ce2a52f35c7e0f6861cfc7bb9aeec9e46c52d91c86c97c24b11cc24607cf1cebd3bf1ccfdd2af3423c651f3)
(br 173
(pk 8 36 0x362583119a4ae9329cb9cef630f0e408f7f232c37f9e5f9665674ca397b31ffd8c7dd06846e7da348e9f2da1defb088a3822dabbaac5b344606b194cfc47111972ffcb34864657acb93ab37a542daf129b37779c965e0c91c0d1983f143e74670e84a13843333c5ece95c3309fd9959d5f672c878311ef195613b402daa686c521f8a32e7ed2f53303423a92f888331d14a982cd3b525048273a190bd5cbaa61b6287e61e199620d0e80d6ecd7784ed2652eef677f653b211ec8657c167aa97eca62d01045327bc261ab7797cd3ce6636e2be28f62538a4c2432551b79c33647ab5f9fc40e9481bc55665e1436a1258c3ceb6064bd441d2fb74871eebd11d84aad711e788e11f797cf6021d0c88faf8e6a8bc25cd3b96e67d9c1)
(pk 8 26 0x25cd506b33782c1e37c96b1bc8e616f5930bd6447b40e97c105b2b5efe3365fccca6d2f63589bca422179de46bfaae759b960f84ab125b1d6ed7090d6e6b0db1c0a7af8925e78e63a11c9bbc3f2ffa9e7ba6acb942096fe533cef97c2329f87e73918b65d329306388325fb45f7983ccf0e993c72f10fd4eb8bd6e79e688cbf87fe6f6239e42311e37942339d1c49537423f3030a847f37f3bd0cd265b12de311ceccbfacce73f0cd2eca51ab1df2f51b1ed4af87e2a9619f69fb79103c3906949fbdb64d50f77f3b8f28ff64f0bd1a8ea12b2944b6c94705a8f274b11))))
(br 102
(br 120
(pk 7 16 0xfd1c66e59865c5bc9ed01312288576e140fc4e8e0be20caeeb746caebf09c7353c0a27450fd62b36d0c81e861588ef10ee13bbc8905d4ee75b867b10a6a97814568a61bff512614b4581cd623)
(br 109
(br 201
(pk 8 28 0xc72bdb09094536f5f8859e0c5658df2644ae3da2213840baea37c196e67193d8f846ff17786594fc6f5debcc71f81947cbedb61ba5d87f60e7473f05de25129f0e5d42457855e45390f785871879bd5e0d03c50e6fb08c20d327554cc6139fd875db1083ac98627dee705cf59704d4cd327a89c6dfa834bbe74f12d348576e7ca2a8833b6eef6631fbf0a04b771f95d26e71bc66c45dc4ea3bbec8bde717324deefb03299d4536123ad909de4177898c147ec7af01809a18e4c7ea7b127798f66320ce7f8702e970361d33cfb4c2a74ff1082e07ac4bab3c19ca28eb10a447c4477babcf629c510a75f90cc5be1453bc643381b8cc3df95)
(br 166
(pk 7 22 0x8eaf77da427151253522bbed6653de9916f55b673a98212a0c73dbbd41f09c2527453872fb168af9614fd7c40ede4af4e96daa5f66d472bdeca6c3c98bca38fca7840879c891451c1c90fc21c9a46e04abb54a9a1c0d67de7a989827f6068e63b5fe1283ecc59d19295d6e77a75b6e26095b7edcfb4515bafc84282de596c5b19e5)
(pk 9 23 0xf50a3484a33acc12471d532efacef2bfabc0fbcccc7b5203e59ea88cb867c203db50cd4f4b866273bcc91a926271d32d52bcafb66662b0fefe6de724c9973ac4b48ab709ddbde140a937797e333789da59244d62986cde49e1bb3c0cccd84915fc273689069dc3cccde665715fe40d289bdb4d32e1f984df2ea4ecd530bde1c93296d83eefafe30f61c7b2fcfecc0d0eff60cda4862934b781e2228e52bfdb64e8725e50ca66f8d29d05db7dec3ed187681acabf832c8adf2690d47f85aa1cf7c62684dce187dfc97f510ecd8cdbde4ff5b9a5b794212b83428473f03c16c694596d2294d288a3a5334cefd5e11e4cb1ef6d090a528bd0c8eab79de32544b814e5c944e190cde9296d078d59e0f9a4ccca663cc84e1984ad561c56b3117a50ca181cb6fa50f962643324f6a1abc6263b035ec452a06e2a2526ae44cccbec1f1fa5c2a39067b2906e76bf11c27692e318ce7b12975fb2856d452fe5e6ab28cfd43a84a30f6103cae3b8aac5b4696dafec958acca6352d8ee393dabd964c9d147c40d01b6e1dce5b1b)))
(pk 8 26 0x3de59b4b831788e5f25f2a9cc57a5eee658db5473572bedf198d5ed647177f539dd22279ebf2df6807af632a288e4177ab9dc7de2644becc62a0e5b078f67718cae10512a0d2396f940c7788855ea7b6523328aa640bde0785425869b21abc641ed36cf03c0c5e19c9ca4c881d626050c918ce888328e97736149876ac5291337c5b450ac6c578cc6d649e49a388e9315992779ca88a20d7ec3b82853db5e670ae31b4ff4fb716e57288eb1109acbe523b72d3205fd4251b13b4fb61ab4e8e231d82e511c36a703c768f265b63914338e474575611cba96c0c3fcbeac6e1b63839452a91dfb650a3d544845112ab9b0be4e8ec93f68ab28cd9)))
(br 77
(br 105
(pk 8 27 0xb0a826f61c674158d797edca45e027b652aa94b78890708173c0e14f6f67344604c16195fe65b97d84a9377afe0796575258bd62caafa12bdacabc702429bd95b3b9814a998599caaa537b0eda436c9ac07a4c257f38bc41f610446a1965038bc46a101a7da902a8f8164e28af88ef617edd9532efaf79a291105d3a0a84e64214bbd9eeea213595405b4be50eca3f09bf)
(br 169
(pk 8 30 0x76320ce7d594dfb639569a55d7b35b56e739a42729333026cd0622b58b6b6c499e1455e7864436764251a4471f7b66f53d5e7b677ec51af187642981edb1a8af3cd2866d857348537d59ac05ab2f77dceb29d0c3c4eda156c30adab735ad9df679bdb66bc719eb356457cfa806cf635d590f6cb6a74d0288794d4a07b6896579a30c570d5a58e55dfc255dd1447cd6d57b6cab5f787006ac133ab017c510f452ad3b9e94f7edb3877776d0494a8a3b6d01f57894a8655d382fdb22b1db39eef6cdc900814484f660be36f513359218206457567e2c9788781449457725b14423f66bc5b43edaa21ef11f8c84b8cc6b77a90fbc452cb0f564d6daee6b5b84acd090348c822f58bbd36c67ba1096cea2acc19436d6db34422326f9845f3bf)
(br 177
(pk 8 27 0x57809c4aa5799d26cd34a184a4eaccf6127b30dc249d590a28a1966b605c7676081486c67b0ccaab166aceddce5be1c0e3f75ea759213d563427a9f9eb846dc11911526c3add9a12070956267b615091873acd14a4a6a11097a4c2562e655df8327149cd2a55386e3959617396c862385e7bef11a28b4fdc10653484c84efc480f595893506dc6dd9ac4d2c2124d50add0472b2c6514272622909abd26df81a14410ab1295910d041e59121da98dbf5192cbe4feac9b97f26f482857a7ef10d14050ca757e712296c86b161da4190efbc722252c96493c2c13bdbc5b59bd8ef3b9168449e0a26bc59de73266cc169adb649872310b3584b3a1f3)
(pk 8 35 0x679630f01236687370f6118780bf66675f04ecd9d85ec57c12b986025531305a43d64c3674312cd0c3383be59b64b64acc4b090e0e785ab7674aa02392acaf6d836efc120f899ec31f90c02cce5e984b721f7e067ab4136ebc498630ff69307c12af02ce90c7fea416b0fd6718ce8b5bbd4055e4606872f555d89fb159ac429b288d5cec7588f79e19e08fdcc187cb82025af83679a0c3ec4867b6101f310cbc29bca5954265964af5671d6eae44ccc09a4c421be87119641aa10fd45df611a281ffdb96760ba4e430ec497ea66933d487b7a864d6a4af871583252d9bbd43620fc9d0fefc2fc38e4461e349587f66121b8b6782c8c17925fa6b7853ea0452b721ca5091a514462f1a94b0e0b34b78ac778bb10110b35cc0f28567e633))))
(br 82
(br 109
(pk 9 23 0x269d94bdac443ca3ebf30e7ef90fdbc43c25b9561448ca336382b2c378cf4f5d258e746f2d019b78bfd409acc1705ade27090310f23add7490c0faf1ec460cf2d083b3f58add7e7b199b78197d94b081fde0e6a2149a5b7ca84becabc2068bc56b12961cde8a095eab15fcc3b6c1772c640d2bd877b2bfbceff3329c8bed34a1f114893cc76ef09635ba859456cfc23d9e6de8a779df7e0f02daf778bd976c51fbf22aacaec28e1677496a22cc4aff5268bc72c217a2a847babf9072abc73d4fdbde532ca277e7bc4f955a3956db068dfe607b18dcc75596cabc261654525b19f35e17743dd469d9df20695ca261057ea0545ca4d7c8fcc37e0d5e6af985af61dd996649e107ac42d6aadc76de615fc1bac8fc1829ba2ff302d29420f12593f792787971df7ed3dea1f82e386705ebcc74731d5e82b1e10fcf65e6eac4767bb670916ebc1a0ea26acb71370b898d424505513bc6ef7ed8c819f5c383faf0511a9c0d92d1b52bc584b6a15596ed)
(pk 9 37 0x2bd5606ec3e7abc640d9d0dde45de0791c39997db199115bf7f22f5f6ce0701978a8e072e19afe8a197ed5f95e263b2bbcfc658afea9a0bc6ef903d26575797dbac7770fc5ba28662f35b1bf6021957e550e128cb61d8dfb72c5e972af284ed85f2591d29eceb1c7f6497ca460cb7721faaca2bc4036e17d588c0f7c81adb0bd3428c3d5b2908140a2594469363108fdb3e686381b97ea21d662309cb4231847ea2ac851c159a77db84626c84aa1589ed0191d9e0681eaf0910b6934caab21be5e206b68859e4dddc211cbc24bedf26f59b6d2eb732f0de27a91bf6af6d1f8859ac726b0bd85ec3adc0f11bf77e144f60119625262355b2a64b77b2dc2e7ad5426303fd4a9c86127bc28a21b050694203cf3df1db5fb3088b94bd9abf1f885cc0339e7b63a852ea74523abd4a50ec21984ad54337987c4f52f162356aa291dfb07d2e5f61b9ccf6021281d7f6152b0db66a8310ecdb47e4d10b357e23f3))
(br 87
(br 115
(pk 8 30 0xcf7b25d560c0dd6cf672712aad58ee750f2bbf67335d5bc496bf2fcb6c707c8ef15abbe9a559d852fdfbb700c2476c8b1c0a72fde68398eeadfb26afcdd5b38578adcde04f71df6e833db6de2096b1d8cb6f55adebc163b03addf2f167b0e0265826bc16dfea62d08c90a5e32c84cd0500f356e24ba8147494f18b1c5163b0eb7af6cea12a1e906430a3f7e9093d21464a2d7e66909ee559529ebc1beded)
(pk 9 36 0x55b1887118bd7f21809ac228b119512cca290885867d9cc3116958c72512ac517db9eccaa63be7b45e1875fd8d6149517e64b9bc57d411e3853a788c88d0fb73f78c1ba5a4cb6c505e506fc306fe74237bd42339d8730d8e8a5456431db2c00f030392edca88ccccf6e190d147bab1237848ec0d8ee3eca177e0bcc6868af53f623b73dbcd7e7b82c56876886ab117688c6fc63bd17288b1b3bc0c878ac537ea7013584b9810c526da539473d5bca563f9afead9d69e1cdbbbc96e1a845bc416b7ca5bb98088c0d35bbec67e0190ce356499dbbe6451c7eda55e622c97fd9265a655b7cbbd9d1cdac730205b7f01675de0fccab233d4a8e2f67bbc4037e03aa8bcdd5b38736a4b0a10f1bd53fc77284aaaca23f0515d780865f686a39225b70eade3ba06bbc54f62ddf6367b3a2b11abd7e420adbb68ec255f96c2597346f115ec7e4464c56a7218370621e02da638c94e24cb1ea76da062379b3aefbc4059e14aa6d210f62efcd6af4d))
(pk 9 33 0x32a4daab52bdba841261950aed28f8560f11d0cab6b0ef5e29f3c57f255d9815f23b219965f598ad8ecf6332d5a8486c84a027b3d4f65ebf0af1df2d9d0342f03f75df12954f7bb85e96140ad601bc5ca1d6aceb9cae43cde4bacc0c25855f65bb7e5096140f7c92e579e0712d8737b2c2bc2bc54a7924f0ecde65b290c172f0af4f1bf0e6586b1c65aadf83b3482e3509649864373f2c0d6740f61cae0c4d66fd9c1ddf9080c078561ec897b303c0d1dd9d5931f5bad443cca43422eeab77c43d7ff2b26b61c0d0103cdeb31bd7f9ef0f33ee91099342be2bc23bd9e4dc3cb3d337cb86c7be724f032aadce5a5855581d87639bcaf21da05559ee6b15b3d42d5109772dccb5d29661e51b8a72899117de1dce5be799409860cf5f170db673d96556be78a9c046a5105d9542da7b738907706dec733efcac132bd45621148ef551150b3abf013d9bd8c159e129acfc129311cab2956a3ece956562397911c66b015f9ec8c67a9c51ca047c1bc57e2f1c92dc56a8d9ed4ea51aa4df214062a040a3df8bf6c76532c172f94448e70e6621e1566bfda3dd099486099ed623291fa22c6e6f3))))))
(br 133
(br 112
(br 99
(pk 9 29 0x380e5fc8d07063c5daa990eb6e2c6cb0dd5a853fccf9b258f647389177dc9667e54fbc54805672c372f4f9b72096e52f925b34a29b3d9878d68875b714cdcc4292319c0c3add0765ecf91ad5644c511f799f927715ceca67152d9d05fb6509455deda4bcf8771a6d4e9040fa2c92d80804a53e1d80ea70ecace8a40e1f7ce1f14e88cef908b770961b6d61d714b540ebfa7d0cef6d194ec0de28221c1bc6bef2e0de7df26d5115315ec14e4e0e644333e6d32828d9131d9871f834bd6ad3ac4535f3081ba443274b69b13a0e991916daa61bf864553edacf1624f3bcfd1a1fd7a25f15621d1f8ddba4688d6e4349c7e53b4b72896cd6fd875b459b40710dd2088e4766bca28a599b4282369d90c66c8a7063b156897f97a0bda4b2fe8b87b8477cd9df475594c966a611de097cefb115dba9941f12d3963b11d37aadaca2d0ee641919f9b3c5c42d9d423d65020b238362f8a8f532daca4380db73a65b0d82d17fb0eea673804ee367ec1f07e768e536484a65da43c211c0cecdae71e8114a98b4bfba038291)
(br 187
(pk 7 26 0x9b1f9b39ea356dae464891c5bcd06293335e784a9e455baac4dd67ca4b30e78c257cf78b5d4455e17c950f177cab3a1d0dc18ddb3c8a7b6d5bbe4b65b9e87f2e4307a8983088515b9522b5db4be3d21967123799fe6c897648842b3bc56f04caf3a1)
(br 115
(pk 7 20 0x12abc523b594556c72a5de52440e144addc4890891cd0977648e13ef64b20d00d44cfc5f919acac72a514ba4e84bb559227baeec2b72298714ec4b597cb08f5439d1ce9b991ca1903c427b23875658ec2cd678eef95b177cec38c4d92fd9914dca207f1)
(br 171
(pk 7 18 0x39dba5dead42f16104408cf81da24562878e28228a17925546c8edaa1a734774cf644abd7309d9852268feca7b2546ed9430a79d8e3b244f69b0b7ecf416ee932c32bb454d94c911d93e68dde11bc9b48bf64b228b054eec8b6bb0b325469cc903a1ca28aeceff8adc86a1cd)
(br 83
(pk 8 27 0x8e376b44de089491347b1cf69f2591b561e9f7da9b33b648d8dcde9f3dc7e5d29b45d5e92f287e4d9eb441e5953bee9b6387f775111c2dd86c4706ba72b140f2b92d14da3db716d9611b28c9ae6291e130f880d1b420ca34376a8e4cb47a7ca29b53b74f73da8496c23d9f83e45f30967e8f3ce7daf9e0332cf63d27d6d439a13f2627d154a65de0c4f83658cb28bc5afcb7c926ef49cca8bb4d78f01eef6f23ca7444511c1efbe486d2364a2a2e46c8bb5c8ecaefa735c46d0ea1c2238c95)
(pk 9 21 0x1b4bec7e46d7149222d322c572ca9cecf6876b39c660b1d39743cd56f0b4871e1d8a3f26d53581a678fe3d9a668e886c9bf8a6ecbba736a99dedefbd9022234507bae2385d930e7987758e11b8846c2767888e465477e7a2854cc4f6dc1dcae6887a26bfdfe4367dbf26b49c553ec272d1e9322607a5e87c6ab9b3c9ebd9367d57ec3be2a39af1a6bcf92cfd8ee5b753e1b884473d7b7dad8468a49cd68d22a7cdf945b08849ece8e03e342d96dcfdb5cd7f922b14d9d1a466b4fbc8b2cef62a26468ae7967355625eb296915e665cf669e6460fd1f54f30a9da451ac519177b164cfd8ab690c18a9c2212d2707b0e5b32d941149b6b167ee90a8542a3b162122665f79aa7e688b74ede2fc6c4890dbb2672f29cb158d3cc2c2391c9ed14bce7cef653d3383))))))
(br 82
(br 113
(pk 8 32 0xefb0bbd7fcaa150f6eb6cbb2d2fb690c18bf666aec49480514cb6eb57c8b50246f308d5c2b07789343c9bc2448958842bef11c1984b7e609ca6a926560f7e2696c7e21c531c37379348a392381ef92bb14cbb6c82c2843c2ca652d3541bc4c76122b45957eb72da9d322449fde328d5bef16abbc56395fb683893eceb80ba135831db0e2234394c5711f7cb9a1288e721d8a514257b01bbd0c078e779dca137d3761d9265f491e1a1a1d5ddfaa668350af94245daf108a8629f3190338e6dc54d25d9471192bb374429caef6aad99447c5095b491b731d4384190afbcf306c0e488a72832b6c37e368ff7b691149e39010e70bc491d72f)
(br 109
(br 125
(pk 7 29 0x7cf78fd9d2f6ce2b3dc96f124e323e55c1f5881ae91592d14ef659ab30d8320987e8619cc8cf83111ff6578ae5e7b8644cbaf51da2d635ad87edadb4d0a219efbb0191dded12318e46143f064bc0d064acd5c72596c729f05c61aa5f560b847cb47bcbec342159625edd2db670bec4c8983e5757819ef7e17cacaff97b)
(pk 9 27 0x725f6063383b2393327e3288f65e2df7dde6a8efba7ed4b56a83354ea5e69cb5db2ed8e723bf6ab61dc3fb5930cf840f8cec34a19f28b39be70e1a6b1211f6db29c32f517880d857f42a4dd11f184bbe04d2621a8e127b42633bee0ce7d9407b59970e7c8756b0dc1a91ecd618bf6c8a644ce48fd2e58826672995ecc95f7dc33b7c2b4b95c27543f4be177dbc644c79449e8e25f297994c4c645ecb5ab1eecb988a2b38a27228abdf75b2f206f9636781ec96db1cf647e1add849a5e596eca7f13282d09680ca1d57124e2198cd42fdb0fb3df207c45dd37d4224bec13aa23378ad32711903bb4daaf33be4cb6369e2b0327eeaccec383307ed9b48caf179bd11ca39033569628ad9b6dcab1efb448323a91fee0c8ecaf7bce2d501f65dd1695c254e71db31fdeecda192f95c72868bd6fb38575f1f827688d341de380cdb2b7cafed5af32fdc472f632d84eb863b2f2d0d90fcaf2b25a7cb6d56795cc6cfc21d00eac968dbbe2d23956baa53daa5b63b1944e4daaf5fcaed523b0eb9955e57d2a4e8d828e4be23d9ccb7e2fbd819b7fc8d9d7f7333753e7573a4e749d943927b6055bb695d7c48f6571f8a769b50cbe5e91))
(br 96
(pk 6 27 0x7995df3bac63f31f32e847771f62ad42ee572fa152b8fac4ec593caa9b9ad84cade5b23922d755b3c464d)
(br 102
(pk 7 28 0x9330fa57dec9f3bac61dc78480aeedf18f67574f9ec65a283fcade36ec919672caee0e592cece0732a2aee3591964fcb2deba9b6142f655b2ec5d99c0d94ba86fb6d26a2750bd8f8b71e3b992e271a5b891471da78e4ef2dd1d958717a9cb1fb9bb1a1379b3b435dd8946fe7bc42fd1331c2034d)
(br 111
(pk 9 28 0x6ebe5f14676eb3dde1fa887e322be37340e32e513f0ce346730c324772cbc6f5787e32b76f82f3b6287ea52ecd0372f6c1d9fc78483a7e61aece2934ba944217d5add9ac38e31b8a2349a5fb617a595ef98f0bc64ef5da3d1a211fb3544dd1ad1448672bc87469bc4b196498686e312edb38d7a3c8fab5298e53a8a94a58f17bbc328a3d3b6a58d2370e315c4a2739ebe628978d37fe4862fdda4c724bc78bfc7c3261ece5d9b6289d94bbc3286a3cde339fb8fb670384987942b7cac4c671c9be477795d8e437ddb39184615fcaddf7218fd6c1931edbf69761c0d1149d92072191dde2130c37eaf1c46e2a4ec66fdb91b9a649bac955b1b6e359a6f91cc3244a527125435b9b6325e2b90e3c2dccadd9adb12586ca2b726b0ebb6681e7224f778648c93abc329319c256e470398797682b3f00c8acb4aef5a83759c3fbf87eb12bea97b8f87ecb293794abe6d8c9de868f03c2576b7a1)
(br 160
(pk 6 29 0x1baa7630e866523b0a99635e52ebb32fbcdef3226f9a147bc5df2dadd3767aacae0791c72c2bf8d4464d)
(br 69
(pk 6 27 0x1fc9869f07e25b55b19963f1878661fb19972e06e5ec60e1d3bf69f2cf4b9863b0a930ca291b9a15a18a40dded56ce5b1fd7a3d856e6f33eec2491)
(br 120
(pk 5 21 0x57051ccf96df2bb1f8aeda023b5dc68ada24691a4d1e190937a2adc42db61)
(br 83
(pk 6 28 0x50b7419ac724b2b86677ed0e864bc188af9e03e3e78d781b8297a1bbe1e99f244deab1b959ee0ade7ba19b8f95f6c0ca85b5df24594bc1456f6034b90816dc2fc2f96311996cd)
(pk 9 31 0xc1bc1bbc33761202dac2c665ddae970d3fc56198859e253eeddf38d78def72aa9544711c7e2eefb539170c866f4953f6c64b5ad8d667b8b558615ace369f97e50fc1af927d0c975778819cbc325f32cdf3d86e0cb3cf6141901fca59aaef6182f6f87e253e55df75b191bb3e4310965ee3ebf96cf665abcdebb2b12d0c259be7e77b0d1e52bb21e30bd5fb48dd1457edb62161f313eef5fde94b90d925e8695f4e3bbbe7b9deb64fd583f2fd50621fb440d57ad9daa659bd56c656f17ec42db61b51ac299f45378ad85e24615c5aa34bc8fe60c4766b3d8e425e219654537b688446cf6dbbe7bb0b8648abf1c23b7b3d56db245e20afdbe456232bdb86f7167b25aae1ad5e39a10b68ce8d2ba7c52afb68eb285e2bcd17752f601ff377be486b54ba7d94bec5c7ccb011f30a0be0792f4b286df780f9b35943a2bbb9b73e46d867b4b9790c1105064131b8db652f64a6492a94df0dd2c46e4fecf706229798b3ed652f9961baed9a2b0627be32a98c25bc178df087eb6b7a1))))))))))
(br 102
(br 109
(pk 9 28 0x3b1afbd2e52d897db4de07bee35e7913052225b57fc83102e5b78abcc7df7c6167ef2fb6c9adcb4cb276a84a7d8457564711ceec62b22a9c17578c2c73e3ab2bbeee4b8ef44c2520b9a9a25719c2876a7fb89d05f6839575883e0a5f2388a2456d10792727f68cd922197db4d119e9ddef49755722f117c2ea67795da25b930943b1ec7f84170940f32a4f69970e19c3125d8cacd67dc16c4da865fce7ef05d4815a2b12fb61fe4be5a657c876566d12453333bc1e61fbb55bc4e85bf777ded8a585e2d9c258eff861ce73a2bfc6bbbb675fa7fb6ce1b684a49dbf2815f22f7399c01e45ef6b387f2bf7896f310ad0c6f12779de5b7f0256704afb6d946730e7e35955211c725b261797ccb21b3d276e14b6f87aa6d9f06289b6bdaa5b3e7673e5f752953beaccb6e1cb3b8c2a26c8543a15a5651794a3cc45f265d9c1e44814a8662f8d856ca93c8d814aea95c8a937855f22f630ab7b29d847a53e7d3b47a728e1e4ea36d52f91b13b678bd2c75b9bc8e6a82a7511c20cd8d6f7e91)
(pk 9 32 0xf0f2a3b991674dec9e2b0e955112896c22618abc0e6fa225139e36379595e5eba728795bb25aa49e47094172bafcb9117707390a854f398893eac33ddb6ca60cf8d98be472910ae1235940585f212927b3a1d4bb697c7e0a2f231543a394ff03c7eab239adf249ebf59cc65a144b491298d60a993c9beab11908be210dd94f8d264d9d1b5157d394f943912b10eeaf8f3bc256f260bc1b4a1aa9da03bfc90b2a3d4527444a5749552693c636cec751238ee636ceb6670c6db10a897cec460736cbeacd9dac3f1454ec70395c72dd2356c862d05ca56e93b2edfb9320613bd239238b4be5719ca40ebfb54a59324f7c8d7de1dc78482e5f654b7127b2ed9586eadc68742437578aba9e2b0fcd9d46dc1dcc451ab369c91a5e6dca8b6468a2661ebcd6bb0957e5746c77558a9c30a533196815222476c2a46c265217b29d7ecc414772a884b3b862f5b945873c4441c8ec2cc53fc5a73f0fc43445fc35fb6d3259d3fcaa5305ca2d4d329ecc901f5405d4e50a51f9635c98473ce9984a0a5af9c67648ad8e48893671ae4c280eca5a1adedbc0aa395c676d52126d5bb2650999b700f780636f13d))
(br 77
(br 115
(pk 9 30 0xdb2bb76d23b3472213dd84dbb25b32d421dcbe64408adc288dedb2d3e5b8342b9336dec2bab33cd6c7c2bc60aeca2d78b299cd43442c72f17c5eda3b0af346cf5f6ec6126ff17382fa406958ce59cbecd0959e4b04ed99f6a63570ed4cdb1f65a2f8497d8efc9448aae4c12cdd1378cdc3b42b6797fe46f67a29bb871a256422ac8abe55ed36d3b3a6dfbd9bb02522535dcd63ba36216177cf72dad40e6f01745b22ad15ecd1da4ff4d2efe45ef150942f1cd32f243df692d9e25cf91eb610e74562f50e51578cd9d148fceac9a1c4383f26659ecc524e5fb473affecabd1337be168ff3ac97db6fd815229f68a859a246d0f84e53441d862d5265a891bbb4b43b63a46ad64cb3874255978155cab5f0f65eca4b32845146895b9d84f73ef6542b5b71147bd0e33f66e958c8add278f65e1b9fb12313286d42bafb6d92cfdc53d1af32b45aaa5095654e0fbbe53892b84ec23b15b78b)
(br 109
(pk 9 24 0x65452b12eac672af6da2da2dab9e68ec71d82aacac670fd655c088e4ae961fe5028dc33ed856cba27ced3e74faf27caf424f9aedc4b65094ded139f6996045a79f873e21fda8978e50e75115b994147e5615918672392cbed0ec72ba22a11cd9c67cbd8aec7842b16b77192595c72294454b561590d2758f786babc22acfca4aee58ac25d131c5794467dcb6d17b17c7e573db0a2251a1368a4ce1bb966d9f0ec5bef15f54533e23865aa99c75d3ba6dd3cd3f286777daf95ef623452f3746f2b0524ebe63dab75a95c9387f8cae30d6cf9cc4a509b1d57de70d9898c65f190ac9d6d269868fe44c6579331cf8c62b195becec217d1c2b2397dbf67e70decf3ab14cfb0978de472da446bcb7e07de90299c33a92d6b912d47dd79842225aff198d6736ff62b06edd30df22b2fb196adf50f39bada61e5ab7a4c364986ed6ef92f96d9d6da226e958c3d4249a7c7621f7e0fb2b1877b5225798cb6911ee49e2bbf7ec48ed65128c95ff256f14fb6c89)
(br 111
(pk 8 33 0x1b4314fc5e8a619275b039de86a515d598aaaf931bbc8f5e62eab359e17b6c722b30c675f31db8afdaa537d989dd4baad4776ce3396c76078f0db775eb730e84d635be44bab8f17935a7a7f9eea131da955f249e5f65b6395f6ecd44445cf3f54cc28aacaa88a4c0ea1dd2fb35927b22db2be9df7572bc28e37cee98db65ecf72cde939275f24f8d3e49397918d9d278d69eef2acce52390c9af8f87e1be511421a297f92956a7c92ae363ecc31dd9d315acab2b186765b50b6d9ae3eca24bb7cb6771f1dc466b134765ea1210c5af50a2986232596d94d6cb)
(pk 9 37 0x1e6016afccf6cf03add1e3b04526c353afe12ca656f295795e9d2cbec93c569fed16d8b4915dd8ac751662390627b8976e25b14575e65e3e3b9ac2b0ad9eeccf5babdf731f1dcae2b0358e7b05c257e68d6558509159350d1dcb62fbf04cd7f94afe8ac903d5ec2db2681fb7c3862bbfcd92b103a3c257ec39ad17e43cd8a2bab7cadc1149a947612c3550915da94c362b743f29eefcdaae732e39a3929fe2d5be32bd95c34447ebf453cc1ccb84589efcc5a8f22a7f84b0b310ac396cab4231cbc15ddb1f291cb65ddf9972415e3ab03adc9a421bc8ac9c66191117e7a4d1e5b5f85ed6550926adfc429f1aade94515e0a6f8eecc4b6cf45ef6d16922c526b3424428637586433597db639379ab76ef9ee03f7561f7b55f753afe72c710f3157b0e8686aa5e230dac0e8a212f2ef359ec24d095bda814b54523))))
(br 87
(br 115
(pk 8 21 0x2adf2f42cbc6ef97d987fd877261381e31da813bfcb03efdb86ddeef851a2159abf6332c43cdf9d3bd4aa1c1da9ed8cd5fb6d6ec92d97d96a9b4eceed15fb41c10f3b63015fa443b77da25596c780e034f78e7ccd052dd9e0a5f8b04cb5db344c4ccdbb2443d930ed2e9f57220f9edb47aae7ec1f75ce5f6cc5df7647789342c2bf49761db9d47cb666651ab0916a9deaedb56c32b91cf1877e3d176efa44c3434b6bfcd335564d2dabd8acf67456bf32db5bce7553d20e18756bb7c859bd4ee1bc59e1578e69967a41c073dc90ad089)
(pk 9 31 0x176a10dd94869716976a1571790b1db389112178a3e2d4c9ed0bbe2f7dcefe691cefd7a4cf186976a254bb3914f0c43787942b576ebf2bd567b5a849587acab613e672a1405ab5fabcf6f1108af3c044a9ed3e9715856bc915282b1c12b503c962d4b9bca6acb6bf17b59df5db9c562d57aac8c4457eca54f434debb3d14a8b279559e0aaf0b6ad8e9a2fdaaa1218ea12a35b432ef4f9acbd26510567aecde2b0955e28444d6ce94d5ddbe5426f158f7cc6e98e5acd6ab1f189885df244313888ce9675948e50f0c7215cf559435e3da23e65b629437f8c122887eb52933d5b673dc7a5a91824c4de203414677dd4e4b0cfe23f18988d96eca51fdd2bf1bd7eb652bd2338fca22a4b1cfc9563899d7e7c9f8a1eed6a0ce263fda286bef8e6cef95d96d94b422356d12dafd5fccab38663a6b55f27655ed0234a68f89ec960e29b7f095ab6e7a56c2687f3a4bfdc57a73ef3e55a188e9f489b5ab7e5e1569173850ec873eb71e81cd585cf1ef7ea5168772e6f7988cac1d448cefdbc4ae8692c5ab705178fd6af0f156486f4270c7eca5d5423abbe31379a1a39178acb6bfc62c1f62fa1268292d9ef307))
(br 92
(br 115
(pk 8 30 0x284868a272c925809ec79a16392ccb70db182dba6e54a1972c9bcac0a08e7857be596b14554070ef66accfe19672dd436a5924eaeefb0c089e8de6bca021aff49b76e0b8d53e33b1a3c776d6741c07f93755c2a6f55a98f4d659ddf30d96ee30d6ccf2ddb76a61a654ad1035772f14475648091de95ddc32582aacca565ae88e34e5dd4eece1ad4b3f88cf5f32d5e3d294ae72cabdddb00c988788f8506e079c5cb1dcf6359f004af1ac8a27a53203bb1e4aa14d6618917c069f31f5e54a0788f94cca7569e03d52bc8794b64ad93e844b17b3c5606887a5c0f3dacaec7af9ce81e428f7e4553e1df0e4b8110f3b008ecae2aa56f488d62bc1cf23d34fca6f34fbbbf)
(pk 9 31 0xbcb5c523d970c1172d2665b3a0a8aecabf1828e1db80ebd6a88b1d93c6a0e1df7cafbbbc63417eabd98ea12101c5f9e109a1c8e93bee7ebba35264b68829ec058cb25728f6250afc649f1abb84a7b67846c9cf76e48bbe52fdb2aee12957896dbc2a53e2aa87912caf1a88a4e4337b55b61bb2d59b65f6b186632acb3e284c896770cf7ba3396c1f30d940ed1050ae280bc4cbdf21b3e3c1f86faf3d94b6b268718bd5643f32cb182ed12d8ac866b2cd7aac498d643bfddf2ce8721450c68ce569f389651cb31e5b9426dab48ac9eea76ab6dc32872451c9e4731b2c0aa7943f635267456c905ca63397db5f72bbe54eb562bd824b5c7e218fd7b1b58472aab03f307742b7662393580d8ec98cabc4ca677cbcc849957be4f6abcfbb06f7c9278aedd56469fbbe88e298a42f1013d9ac5eca4621baa88b27b24f746d32a16396ea17b7896eaa0c42f233564d371584717eaa4ec96c12b59b46397dbe53d11b8c46b565038bcaa3d91cf4259e6bbf))
(br 100
(pk 0 0 0x0)
(br 152
(br 84
(pk 7 25 0x6a97818b05038ce390b063b64a958e1e6fc04f67ced3780f6e53e785ec31aefeb304462dc0ebc7e2f64b3d7f1a2288a2cc33da0e300ebd7e4222f98bf16026190caabfadc726d1bb24d6b223109e933269f05e5)
(br 120
(pk 7 27 0x2f23979fbccf762ac98ffc944f617e7a34bf210385e371c9e293b86bb948bc863faf33e4d3e2fe0ad6ecc70bca2be5c7aca4b99630f49aecf607a7d959e2cded65fb3c2ca5269f653c98e0f24ba88f60b283018158a7c323b0a5f919541945)
(pk 9 31 0x15e08b3171f1dcbb512abc4159e2b358152781c2503093d7e75820448446cab3c864b290c9c842465d43ca0c34177f11d6a1990d7f6d29258fc46bf63022af12aa948644dbada020c664563badf8e4251f89994b1ac49686b3c46bfdb95ebf8d1275ad7adcd6c63f368d67e2c52f65f86eb75fc9655110591837c7016497bccdd1d90db4a4056e338bd92f0f7386e6b151cac9e8a58c5f8bd50395f658e28852a99eb36e5fdfc16467b209e8dfe66a85819ac0b6e5482196abd2bf8ecf619afd64a4ae4b02b1a39796ec62a3c88c86bfe4a2851788e418ec057f46a7cae23656a86707798934ca76c82efcdade379e9750a88e51af650aefc577b05bccd4ca047759f20ed127af238d4de3f2a8dcb70cf04ab9e316fcf5beb105a90ec6abf294cd3851af296aafc6a3d3c57553b8b876523219c7e8d014fb3c6a52393d91cb39860b411691cc3c75fbccb71694c8e356a8e4ab29571882df0d2ed643231fc6594715f673cbb02fa56e7a51e081404a2cf11adf292e5a59cc7e65b9e986555ff9cf49ed04b3b2955e642f7)))
(pk 6 17 0x4159e76535b1b45112a57da9325a432ce48d4cab29a287441c82ca565dacb173cc7e6bf)))))))))
(br 115
(br 112
(br 105
(pk 7 22 0x4faecf1dd1e2bbe73bb3c5a6539b730e96dd7ec4bc249b221deac1d259ef343bd0976239dc0d7ecd613aaccb66d9a7633c56f8e035da4462d5867c6b701a4597440780f060e01e6594990662a3a9407bac900f9d423ecb4c7b201c65281e6e01cf31d6f77f7)
(pk 9 38 0x7ce8c7e7314735608a380a4cde8c43a37e3b998d2c1bfc8350951658c537dd8f2f65dee9ce976e8f212d98df43314f43da4c7963c5b7353d6e06d1ac9e1d238f2b35b45314e66f5d81b1bdae9cb74f98a7add2ce5bfb89fb763b27aac96035b2196e3d556e947093e43399bd767b5312f4e5b9e0dec8a39adaa178b444203acb26443e34e67bda134f88ff712d4421d11456f858c2d5b33f3a2fbab3c7f62fe690d9fe33d1de21e2d36e8da659acf3d11cb4dacb6349dba323fb0f65ab659c39b216a4f674cf1d55f388e11df7679ee287a111af35275928aac96c6ceb443adea108e5bcf57a8c4a1cd665a4ec6dd6ced15dc96da4378b0a2978473b81cf7509558e78e6a44ce9cf1b46abd33a8e296e9515fcdb3e3d3c5c1e907586c24762d4bd4f9239dbb9bd9e0c50d994bcb6684b8f9e2e30f68732d1e6efa564911ea2612cdf289ddd8e36e46c0b1c2cd5449eccdf9d3ba8abe9169accb5bad9278b642c65baccbcb7cf14211cd2cec87376c7fb82576551e58ecf23edd668a2360706b7d1079fbb44bb4559638ce5))
(br 77
(br 105
(pk 9 31 0x1b9f7af39eac96c72ad860385bc66e1297caa24422f0626b752d783225b5e5bb1c96c27b2ae8a1ac7ce1b2fbab03ee85bd7fdf6718f5e21fd8bb5f794489917ec256a4b03abd968409b704b6db4775e554797df261aaec8e5fdf3c2845aa5b250d3a1b6e55789651c53ddea80b08a1a71bbf61d9f752886e9381e0898fb4d65fb27b0136c4dbaee09f17edf25b84b76c35e73e8851af644c729d8ed15dde35e7330d266451e0e592131d76729b8beafcf3b8fbea8a7e7593bbf6ca510a36ef12ef9ce6f71e3aaab31f530befef7f94e0e1863b846ee591dd283bbeec3db8e5fb73aee59bb127b2278acb1f65dd3670eec81d1e67144123b49d4e775081c5123e5db1f32c3556a56f0f2911ce73ddc4a95949149e89aa5f9a24f05b70f5eeacd49cbbcf03e23ced5d0d538b53703c1752b44053e48ec3c61ac8347ec3b51af1e4aac549986cd434e4bb0b04e7adfe4247745312c716bf6d52a986b76dd58c3014f8edb46a5fe70497c1f1b99e6ae6b98dbdd2becbf6ab8d0a30abc9f09014c94eed1a8685529ccdfdf)
(br 89
(br 100
(pk 8 18 0x49c1ae74986e0f96d7ba9ec2c862cd6d45b08955c3218864d73a9b6cbbc524cd0e769139d23490f269ac4381e1b8f61f21b0f080d1dacc867b6636e315275718986ee26cd359edceb383bbb16808d24d5f1376ce7ce96c370a3fb93893dd87c5fb30b50cbc3b2ec4b752602e261c87291186aa2aa2887c35710c489a8ed268f018d86943530ecbe5a2696c8b6e54cecc2d244a659ce2cc433b79e090d4ed9ed129891160b57ecd84074a9e2922861dacc3e71349f9c4885b98a1a0fb376c2d1b958168e9244c52f06b61eb56d3d90c37c602366e78d)
(br 70
(pk 3 3 0x3990d664b)
(br 58
(pk 7 23 0x1c8db510477a5103da25615fec08ddcfd8dc06dabe4420eeec72b5599790c73a8ad5ecbb6d8f0b4761bbc56e94f70c116281b5b358f786bc06c2f4c835c3739b76a2d36f7ac930e842cd9d7c692ce647)
(pk 9 39 0x2bb3447cb0f03647629de0fa28ed665f62b4ccbaabdb528fbe2e3ca94c7dc3167474627222a4f0e71cc506b6d324b0795d9dd9298c35db253eb313305c77612196b32d139a4473868b5259e442c7a12d97822b70e1d98e6625c9b6db4b6c21237729add37528347b431471406da94a1f05f6a8a0490fb227566e77cb34a6a5266ee0684a59db5b966d4e5e2965b4ae48c9a4f025dbde85124cf2fdb0848c3c49fcb06d3e21da27910f93e043efbe6f48b6a6d8f36fbcdb5dab82d663ed1b66f39dd78b30a65ef6c515eed841be8825db1ac3e1d84b1e04b662ccbd8fa3c2d87681f431440d144ed2ebcb3886b30451ec95bad91ce65a15d272fa75df53899a4c29c6dce1bacb140d07d8e6b0977eccb70f3e2b2bb147e4511b9a1c1a6bdb31f248e61a1a16b54d03bb2c56d2fa4cb34a47b32bbd259c93354d0d63335cc5bb9ecca6b564a681b1a218b49124eedce01aa25b6f4c7c8ec95b8b3cb2fa2e29ac63add458657915ecaf4d2bf345fb318fad4a6f13d9399b242f2d2bf7a17a691d6fb60dd5e244f2963d82384cd73c342f73cf))))
(br 169
(pk 8 26 0x2d894b7117154adbcfcf22b14c346cc8943a979d266616da5b662b6d279e619d8914b6ce2da1bf67b82f6290d668a50e35edb676db2592ee1783515c36dbf6536dc733c77e282e12a7d6a8a50edb0ef4eda1ef3d5f6e55b5dd94ec555b1d34b71bd1476043b0b42d14522f49542d2584f2eade286e7b9c8a6f7ed65b38df7701ab36e5b0dcac062b6b70bcef4267aecde7bb55de535bb9ddf590dc4b30c21f14251bf5e57a1b9c7d2cd67b15abedc93430356a8a94f6ce0deeeda1dd0e3284a7af5bb18c32b21aec189095e59d5977ce6f5ba8634434bd56679596d29ed9c113daeec6daa1cd)
(br 177
(pk 8 30 0x55e1ebcc895e1164ada4c04864d2981b33a5ab2db399ee57d0aecaf39e32bd2786745bee5e0bb293630450d22955561145f1fc70860dcf7562df75080b1a4d5f84af8f23df75ab1dbb140e18777187561243627fa694327f731e4e284b408178e724685d38c3d11eebbd7aec26afbb72ec2e3c17f3b9859c43aec5ede1a5bf86b259b762a3c59d7838b7261d8145ca6382d21af3dc110becb156a4505a2cdee72ce6fb2185a2528fb0b1c672ce395ab24c326ada3caa479bdcec2c5b7039dc05b6f44e6b37ec03f76754e16a1a4e5e6f49a1a63b0887b2526b34530d58312a98e2d4b5b9ce112bc18aaec810e32f06208f89eec563e1965b30c051e9359c42f96898c22b778abcaa63e3bad40eabcd)
(pk 9 31 0xde3b4cbbca6259dca3e3382ebbaccb6cd084bd425089777ca01bcf65b76d99b9d30e63e75221bfef6ad114d6e2471c8ab510beea157877615b0c89da5e90da4e616f599796ac25793162cda4910f7512867dd9d636691556c25b072d6bd7f23a1aa7779a1e4da2379784b25aa0b96a8a68a6aecba41f5aa4f8ce78f163783caf35db85eae5561039779e04d7e682d0db6cb0975673d7b0a1ab733e3c39890951a57275b6af68a4c764359f1f0a2e745435959621b57b1d8f86539c509d9d6d9cd6ea616d17c493b454e1380a4c3759b589a5b2af3d85e2432581af601388edcb09d267b5b81ac5358eecea4439def3c27612d9795eabb51225b5b96a0d0d69112a50762772f9c2fc61c8490d9615923944bb306e112ed5ee71590d277dd4e452dac3c68f3c78b32a4cb68c5856e535aa3e8448942d1578adb7956a86aac3bc607cd9f)))))
(br 87
(br 105
(pk 7 16 0x31eacf1b72ef74aaa51bcf1b55282767cd0221bd080f89af2acab0b679f75045914dcb417b36d7f61876a3d39c225f7a22bdb3a3dfb4348ec70b0abbef8aa3d397a2499da44cdcd55ab0356a436f10a6f6399ba278afb346dd8704bef428f07335fb5ae3)
(br 113
(pk 8 28 0x49e475fcff05f0d3593c775dbc4bb21c7b5b3dc7b212dd4ef95dfa4d6391a5140eb501121b75fb77d6fe957a488dbec64a22d2a7f98ebf4d109ef9bec48c982f03015772c43c3749b69356e2b03b9d8634886111c80e8a6b0232605d2aa780e788a5f915a52653869ce3a99e9a24e75f934b6c7529ad0d678518fb3cb7f48c7ded54bf7ec7d809968da65267b3596caa2105039ee4551f2d5df3779cde5bc34aa5b038488526cfcd)
(br 109
(pk 8 26 0x6d3694f77e925868a8b0e4b5d9c4d62b37fa47d92253b37d9e92b28f93f4a30f68deacb70aead14ccbb7b8840d11b9ac760c57dd59224d7dc5612ce92d8e8e93cab5dbf6f22a77dcbaa1a4b5b8bbf490c1a2117bd8771ec77cff107538b3d4f56d9c866b3dbf6fbbc4f710adc775b01b8c6b37dfa8410fab5aadc18bc4f61edbd1f9ed9c862d6ac5e43068df7e8a176a39e454ff01a033aabd1db3c771f6535dbf62d2edba489aaee5b6d5fe0b94c5addd111e36a70234a2db331444bf66eb223ab86721da289171436acf75085)
(br 114
(pk 3 5 0x18e512dafcde45)
(br 167
(pk 4 8 0x6e914b6c602513581aa5)
(br 93
(pk 8 31 0xfb52bd2c395c6b56e188b765569e4b0a33ed3edc0eef935a4f735734cd97ac710c7d934f766ad9ade200922a24b6688637091699f322f14bd35d796ef9659577e2451e6b3dd6af125b1d7ecd3975e2af8fcf89061b72e878841553f5614ab431224d4bd478ed87972ef34b6c714efccbce8261a0dc21d5852fb5f8af0abf5addadc8a05868bb0ac899acb327c77461a945b65e32ac6957857b)
(pk 9 34 0x3bc3725c34e2a45b71fbe2b478136d0df9dbad9c9fffb315ee77c9bc37883b62b9eadc34711b06a59e229d587c036adccab5b2ac3bafcd3749baaddf2dbbd0c4cd4e54f66228aae7f94c1c0e5fbe76eb87560a32e93cfddeebcb1cf3473f11e2f3228bdce75b145349677c1d5c0377b86c7ee3fead924d0e49995fb6a27edcb31f6622664b23b76ec43993e767147c4af3f686d9c1f16d47de2bb25979ccb44d3e4ef244e4b6c923b1db657a69863b511473443d9c961dddbc4e726123569fe5b6cebb3dcdd4979d33a04c2507ce6d600d26b0c86af561b6680dbbd581ce6993dc32bb78bbe6ea4b2da4db3da80e51551084212224f2f1dd781a732310715b3a5b136dc06e3a8986392ab2c0770d266b2dbc496af5aa286283a41aceb34088dc48cff3981eacf7788abaf6b01d14dd429576a4caae4da79ceaa65b221693f8e531b50ebdb3861d5e742fdd358862d011d9ac9ab628893dda7954aff139d9657bfb258756d94caa6b39b0ebb78f0c57a88395e07cd1459ac57dd93c770bf55e4496fdbc58e4d2d8ac0eefda8732f1cc87568a1dbbec939a456e1bbd80e4d27f15e2735a8bc8b7e0d2ae71ab26b351eb78695e2b5fe3)))))))
(br 92
(br 105
(pk 9 27 0x78863e33e8b28965e117edb624ced2709539dc1be65f3aa0b8e41deac6ccb5fe93633dda8e7a7b25ae78f75aaff511320c39cc8e66f9559e2111a9cfb56a39c4b74911091f2ecdb6f1e4ccf891d11874a4f9225510be59e06945ceca619d8a2bfc51991234abbaaf6cdab213d39ba29ed57f8181b656d9d81048230d2c8ce5110ad53f26142882202b50ece4a5af4342a3d8e6fef837591cfe2397b06ec88c7d96ca3de7884a3e78e32d437354bca3e94f10b2443db63b6511cf22ae3e591b59d4f31d657d851f3d8461a2ff17aef3271096ab254a471333bec2e21ec686b79320e67ceb27baee390a648c3b343f70910be076a08f8bbaa1b7edb0b8dd4e7750448a6639c98c4c0d73a5fb5dc6e9c41a9ce6270a72d7d9cb09e94e5adc0f0dea66c380603e5856d61fe4a7210171293d104ede0973bf60506c33d9b6f0f64b1cbbd09e1edba7265cd8cc3fb8e661c7879bf07)
(br 101
(pk 8 28 0x73ede1979ee50e0c58c43f72d8b661e7465958b6250ace465d86cdb1b2cc0895b3a0697a9f3dc4222ec30628dd09ac65a585565a86c88d8f576b7e763d11429f68818853749ac959ac96ab47b685f6f5e01acf3966dd1b2dacc0d967426184a930f296cf398502250b44246ece8313db3d66dd25d4e73b2da286a4f86398103670cf42519696898af992adf80a5e1de8815cd9d062b2cf1c52cbbb5816fc1dcbb7ae93867b944dec7258df8c06c3a10bcf5225fea504f0cbfc159892d3a05d4a040bea896e1bdd7e28ddd93c7b096b3561a57a9b1cc380f9602bfde929b692d8c48b0e876c2997519c42932b238294564b66ea28e3aad93cd6593dc8e0bed8b36f12214cb4b2e6611f975092d922da984e0b80a4db6bf1cc0d6654f2eb4e50d964f55f0d67)
(br 91
(pk 7 17 0x14edb77c730bed5cc8ff39b55f64b28611f489b64c7312649d8502aec8665986c939c79641c17a5cd5db49854fb6b74b62446e1dfdc5f1f6a53995daadaddab07607ad5ba152fce042b17a1a5b2adf85edaba4cb3d81e8f0903aff3a6f)
(br 85
(pk 5 26 0x50a8ad5f202e770cfbad0b45b3b96b56a97cd6797ecac3cdf8e6bd9e7b96d0d64ac9cddf)
(br 63
(pk 4 14 0xd61b81d5651af592d8f4e6d125bf6a16d)
(br 100
(pk 7 22 0x530ace1857364f578156aaa06c761285a84f2ce5c78ec39851d957e73d5c70f9cb3e8a53cdb73a53d7659c7257bb84a1b83ee19672b64f2b91c671441b0532aa95ce790a7294f5aa44b5da2d42b6bf672e61b8ed4a5564f5dd29e33922077b1cdbc7bce8739225615ad8e19d2ce5d9)
(br 70
(pk 2 1 0x1667b)
(br 154
(pk 5 12 0xbf47b76492cdb6457bb887a4db673b59cf420764f)
(pk 9 28 0x68a24ca45cf2e3de34f659e18e4b2b6689d92c9928a35e25b70cf64b666143aa564b3dd37b515c97df2d447512ed27be5ce5bcf2bd6f061b28772570c3ca459e532b9cc11b136796c965ba8fafb0ad17dce7689580ad2439f1456ecbe59ba1da3699689cf1a28b9847d672e0454c2fc9cb32f0e28f8cf4cac4c175f6f97dc0acbe5d9011e583e3f76532a3b40f8bea99a341f5dd422b68b6847d47d2e33dba0cbef9b253787ae9e599e7302cb8e5a2da055ab2cdb64b6d3d74c6c6e17da299ee1e0d030dabd4c81a153e36c569f5f1d94f961bb45877dc1bd389150e59b44a1d32ba52e1b8ef9c1f2d76bd9cb39b797817ea8f6b3acc6a9b8ac9105ed4a3e06cb66fbf019dec96b50a975394db58e5b73bbe5e1b9bc3cfc9674f27caf3a14499b257a44f6287e723aeee1b3c4cc2b59c33c4e777d4e51f1bd3ca44371337b1dcdecc96ce1b58697b5d2de2d4b31c6edbc91011af6dec7770d81ee861e6ce115dcd65b70c697b28fb3bf22bd47430ee0afbb445639b72f36d7e3b8e5c33ddb4b68de39e80f6516eaccf29177cae141f3599f66bc7ada5f6cec980a679bdb564f239436e055d4773cbbe6f3e5ac0ab6678ad45a7ae97878de8a27706e4bbb82e158738edd7b3a3d07)))))))))
(br 100
(pk 0 0 0x0)
(br 152
(br 72
(pk 8 27 0x2fdbcd6c938bf6bfd93ca2f10ddcebbb32ec37094aac9e6b4dd7e472a3914d6a5659c425dc541c4982df9e9ce47570579c565a379b72476930973a7f9ac429bb27ad48e99b257a3d0095654340e2d73e782d6ccf350cacc4590d76f9017881a3931fc74d02dad8c49f9ec52dca3ef6bf1581c4f8dda4cb1e92751b63e749a6432db167484a7a4db4d0956a151ca3404759388d51bb9ce16c7cb36eafca657094064d4e0c51123b0a36c6e57b657e12b15c967f84ff0a1dec98fb4afcde2bb462935bcaf5ac37397b526b50ae890c1106e173e4fcff339e904b9e156b022f67ee4e5bd38a20e1563c501c6751f18fa4f3e6781da53fc17b753c45c93968111bcb4582f27d08bb51638c4df1723b4f0b6796d8cfd81358a77e395be5af)
(pk 8 27 0x25c2c9312dd2ce0729ad5b64d0a605432d9ea4e1928b25dac3d21c2b97b7e5f90a8428fafca2e70a73a683101dac49f9e33c0e79062ae4bb7857420a20e142685095ba9947cda077b1581527e70626f35b8fe29ce0c4063721af24efd86ef665ae90380e752d5278b604c7c1881a2dd0add8e284560c46e42030df3c0ad63b315bebc8e3d2d01ba1a30dbc5c3c5e5c592e639eafe435db6d4293967052e9b53d87b7e508a77ee605b7368f714b739e78deae0b6bc8f29e345cc8437dd99e8aa1c9e59acbcdacf0dec87b6f0a216ed424c83191024c9e403d9cf2d45bf657b596484bb50e894e938065a15b71b33efc3aadd1d0d02aa95))
(pk 8 24 0x2cd790e5c24114349717d4215a20c4251615e1cb2960247649ccc92a59bb328b4240f036b5094865f64b546a169a3f6c55ad78cb2e149ac9635b16a1565c94051b4ba84b673238221516869fbc6ae05210b475090169e551e58d0d0456e2ba6e795e10db934b7cafd89b9e0568c682cce92bd53cca65bb51f2dcf25d8133c2c8e5b65089778caf8d96f4264f88afb778959d843daef73b1a359e08b0ec96388463afd16539a1a0ece8afcfbf)))))))
(br 109
(br 112
(br 146
(pk 7 18 0x4fe56fbbee2d5074bcd56f17e36648930e5a2dc4cc9278ccbb39cc73b31497c2fc26317fe64dfb30e575314f28c3a395c53c2992df5419f206c65f17994b6849f266dd3712763e53e76732937c5e938485a865f1d4a7b4ca4fcb8564c06ae7b24dcdf24994a362aa13484e49e48937e882453470b733aa4bdfd56296b2ad7d27e7)
(br 125
(pk 8 30 0x7ced31ca884e7bfab9de0d773dc07424b228d55dd3fc189f94418ce5204ca74372cf678bd5bbe5d206546f3d6dc215117e4f6dab31298ec31e1c7d0c4be1c706da1d479ecbe2b9ed498513348d7279f3bcbeb6153bd14454daf93aa70945ac29721e33e49709ca5870266f3581b858cf79d27d84554e1533a3cf60f92c8bb386f2aef19c72445a7be59d0a79967e7b7ecbecd59b3bc06d643c219e9c5a3d1bfc4c72159875427bb9845f911a85b3b3a73151908c862dfb8210f84a7b0c98ee68fd1)
(br 111
(pk 8 24 0x5d8ef035fca2ae55adc5ec3b6b8a66bd2bdfd9b6361d1192c2383ca2fece65a10da0c1f93631794d09b9d4207c475293ca01cbfec8895c1a65d567d2926ef2a0be4b6d473395efecccc0f035b3b2a5d278f0af5eb68904926cf097792d1dde125bfef1c3263a899cb6294be304dd85f88ae92fb223aeb37ecb64b65884cf2f8b4befe4da4b9b17c324ebd2991686ee5a5ddeda5e0ab18a41b1155884b69b54cccb4b918dddb9d08c2a67a116c256e2ffece7236317a840d15d4c741394ec2b99c23f783652db18bcbc8935d565b17a5d953623d503165d9c33d09945e2a9611c4a4c5eef7c88f379e2984bbc8ba131693a06b9dab774e0ca9c19f692d6e23930a9fb28bc5ff29684ff7)
(br 160
(pk 9 24 0x308eb2284c4bbb4db44cc7ee07c996701ab6fd88c2d894bc9b5b95c5e23a10ebf26bf89364b17f27bd27dfc4c3d7a43606b1d1c7a5e2c94265d54e19df29b4757ad111b1c99c9c941fa3abbdb9c59832e9088bcb399623386d8f94f97b1999af4ea158b68df5243338526731fe54e2f4da38d1e7bb03c644531e875b46a6984cf9a17381ebbdd0a709b1c1f03e94275ce03f26f2bbc7de3220896ebb2399da242794cbb3aae3c3b0ef8ec396d944bb34266559c935f03de1b2fa5c558eef33ebd6446474cc1e97ef22a973130df52e397d2e43653cc4180f8983b3b90d9757a509a74cf31f310ee72b347b67651784411ade3222996397ca68f7a5988c4c3b08add9d5988fc40f9e38fee2943908a5e221cd7a663aefb89df11eeb39f707accbecebd3cf7f0746f874bab9c22f123c47c2ef55a9d09b22a173)
(pk 9 23 0xa1eef457c9ee1d23a7fbc5cb599d96f270cb6e767bbc44e196ddcb39ac65c9722e787a58e509035fb13876e93e54a13a658f1c1911f294ed33e3c0ce2f3b9f7128fb74ddf2fd8a78ca8ba5cc1ae74196c24fd951148e5ef9ab01b1b3d625f69759a3dafbd329b8742712e7f566188986dcbbbdc03c2b6277698fee61d178a85b38480c27115ad9e3947a6e54d3fe4878d6026138aa4ed10edb864251ecacf0e56c3eead42ef14f25c36dd28e9fe53dbbee5ea129fc4f7259871c4514f6d585ea13592d56332e9c61a65f3c7dc8a4b14f2a6a854d229f4a239a5df290cb29fb12da7629994c73f631ed6fbc3b22cb873e2346e96b31eec9607932326d3586624d16d38b54a55f258ed42a45f0ce03ef219ef653334b8f4241fe7b9b1ac252ff7064e6d50675c3d2f0bf298eab122d918bf422759dbc8693)))))
(br 102
(br 146
(br 159
(pk 7 21 0xd62b6ce068a831218986e5c86ccc18d2e6031e9784a938758cd3fe46539da39d4bd93e70f1c9995269f63274ec976f01739652e615b8ba2293a18172947fb74de2734887263d2a6dbb77389)
(pk 9 26 0x1edb6a94d11559a57f16a5c733d8c4c7e2acc5572629b6ecd94d5095993a88b2df85fa989049a825c917f6daa2fa4f97c3ac3c1f1a82e13b259ccc313ca06927c9412890609390ce49e524dfcbd9aa35274332f82eb2ae61cb38e545fba2131252973e64d8717ed30e10c2a8a5ccc76867528896d7e6ea74bfd3cefb1e9585115855d49717a032f331b7c2050662a257e936d59cf8a609db397c30281c9a5d9d0264fa4f69b466662a511374e1834fabefc6fb86516dd3303f64dd09b3016369d43617f2faade09e739c9add791c3c17178e5834fe51bf7f3962f61d2e9b877e2e09f9c9304cf8b97912afb180bab9c8935f7b27da407aa0a7a905b26035fda0ad664ca45f2f6339af2030bb54e2e866d6486fb06fc9ac3d3e5b150678a987b6f99c5d74f5fc727176afa49f65169497dcf9881f399443133225b4315b18bcd2387a5ea5d6e49826527c5f9f089b0cf55be945709c1f019f233bf20d1d94bb95c980d4833ab826612f0be7c47170ff917af8ae0fe33782773893b))
(br 111
(pk 8 20 0x11e9c5edd5881e1d8c94df70300d470ad3c2f07f2876c71e3e473a3e3ab8bdaa078b735945f2771f752baf3bd98a377f222725674d6432f190fc5ff707456142388e7fb60a9b5e45177b278adcf114b8308fbab73569cd3d5cdd41473270fd117dc566dd8829beceadc188ec6263935e52c63d279111459606bfbee25c1e522256d524eb11daf87632656d6d943b61eb13187acc72de864215731f0bb38ef3b12386c7ec6a2b73dc23f38182a4c6b510eb27c459887e170cf11a5379485bdd252ae768d87f5e1d55944427ec49dc79113270efe41fd79b42be442c74e08e7e0665a7f99dfb10875f2becc609b7fb956fb8c95)
(br 62
(br 160
(pk 8 24 0x3455decb61a8dccb346dc7fde39c796ec7d8c1dd1c3be397c7e94f69e7b9c96e7a47f893729a3ebc1b99651219a27a5f2b086a23f6e6431d96e0d8f44b74d2dd1c7eb3788511d7f0329abc156f947323c1773d2bbcf22dd1e0be50521814f265738a7817ab0f2a753c03ef056d8ee3aafed12746d05ef39888b613a6abcf798faac72c3b9de34e5987730d3b6cdf06ab5b874289dd5c062b78e74511f853095d345761e222def2bb935947e88bd25bc715d131a7440ea88af18a230f5bb08f5951137dce4c733310661b713a5e49ac4a6473aafe0ff7c9a9ec7cc9f8de3f7)
(br 167
(pk 7 16 0x5739b698edcc609f094bb4efd114ee8a7dadd6a84f271a4177a5a29d11432be29e69f7735bbcd229127a4e94fb434e8c9ca729658670b9846953aa6e8c977399be53eaafdd217dcc07b4b0cbafc05daae7b71674e99fdec236a91efbcce7382e517dde267464fc976a849bdbcbc69c8f81395c33ef53a5d30d9dfc9594562fe32f21f7dcd5521e893b)
(br 174
(pk 9 24 0x9dcd9e49e69031ea5c30ead8ce672d3c331afee3998bd62b3137d1da213a75737cc334acd62d16d7dc1be321efd8bce76e688f4b39758ee94e10fd14e893f79494e5baad4b1a22391144accfdd9f3455e79115a27a30dbfdcfb9142e0674e3d7c9de8afbf2c07ce6b1539d18e7f68726b03dcb4c36b121b630267a58c741385d66fb853453e5310b68fdfb158f214f274d1af4474f23e0733d18f0f2ef3469e946f94a731ccd7cce95e479ca7faafbc3a1b91eab52a70ce9a9986eadaafbcf7cc59452efb71be6662b61d625c3d7d9eb323f69d8efc26595c52c6cae5a3dfb445ccc3e9eda22f1f1ac4e3090b3dec3dce4cbf6fb0d785f2938f2da3a22827c39d0bcf4c21eb458ccba5429991d772288b5e662c32c4db753edc6f8ec57a56d5f06594658d2f629da939ac7bde0329d536afa3d278be136667594b60684b08f5fb03f1e779091ed6095fd9ee9)
(pk 8 16 0x1c864247def269cc43fda7df674804c273ce886738780c673494db67f9a9e0b93fc99ace630caf93eca8fa5186e949a22c6222bff2761a8773d01edb2f34bb4be6d91774c2b637e5cdd4b9f2e2e0c21b58e5b0f6eafc0d0cc6feda5e7cdd630cee612f98f25d793befef52b1be5b53fd7f96cbc9aa6e5e51daafbbc5b74e689f20c868f6aa94cccca761daf90a66d9d29e0fa5d772394c77de37ab6bcd386fa2bc5ccc25e7bd1ed5345cca603e94da1f53a4f1c369385de2512f8ed4ec7c2ba956effe9))))
(pk 9 25 0xc38793066ef783aaf494b317e514453d3c3aab2d9eca524f44befe49bcaf10ee4df8b53d94b711c734497efe708f26147e409a5c1d93ef1f3de5755abf9cc330d8abc3872bf67653b111c2e64b936377bed443906b670624d665b37c195cecbe1d398afceca143b6e8ea8ff33303c3324f57af75056f595a21d87e3c49bbd1da9e494c3b29a257496bc9bc2cc4c3b2e4f32b9847f9de34e08fb66fb441926e62f0e9ec2fbf8afdc1d05612dbee17e5c6639a20f222c703cc7bffeda9e07f29b419a20ba998e7a086a38c6b06f9598502fb63dd5688b989bc70f3ceab7c9368f21b6df38747192aec7e26872bb0e0fb290d9f20c19b98e7a277a9c98792ff94a2e764f78fdc06531ddf71d472325051366a8e23835cef1a71acb67b4d9a74476f92999d1dde29b4a7ad9df4a23a29df4e31fbd5c19fb9798ee65586217ea94f9e3f6e66bbf1a20f7dd29e3f26cf2d55f91719748b347bf288d6bb9cc6b19c717f3c068acafbb18be9a676f59cef04fba04d8db44a7c56b7))))
(br 82
(br 125
(br 100
(pk 7 22 0x1dea4beb136827ef0ce6b5f2f72caf48f27396861ff1f1de521f06c2889f9cb2f63a4ebf370f6d0bef752f96c2f3220d0bc8dc7e7c07c18508e9f2f617ec15c7e5caf584145749e1bacc97da4b0cb4418fc893eeb964761d3e972181ada2508df2f617d629f22661593dafcbe450dfbcce93b44d22d8f06ed517984724371cfc395f71f0fc86d10a77a7ec49fb32cefc434b73)
(pk 9 26 0x5382f475f05f856267a4fcddc7ccb07a8a7e614b30eceb25d97c472f37959856cc3f2da162be5e2b9e8727e1e56c2fda17e11090c6417afacb252ea752b1c0db41f0cff34227e5c6ea2af83e9b85ea469fb5f3270f5aca14366e8300d1427d10ce4250d3867b21acbdb52e392d8af09a37643ef30864fb99c7a14689488ed6060dd7d149f1288f6658acf6b988a9388abe07be5b4cb05219df778c2f2e9ef52a9daa129b67d6260ac65a8ddef193f17dee237c9b65636cae5c58d91fb676b17c0c7e0ff4f81b50f4dc3f570543162656da0ba22bb4f4b34f5baf0336def32dfb4b92e8e3d0511b1d797887ea7a12f96c724d2d13fde2d2fb48c4c67af4b9497d9f23f6f0e87eae59c7259d093f8efd8569a15ad8858414e6f65915d7ca5b45aa53be23d91581a0c41fc64df4469f98f084431efbc74fd8cb6896be39826f8b89ad6158653f663d9196cda6d5f72c7a19ea6613a9c96cc4efce87f3e972f3bc185e472f9eeda33e361bf))
(br 146
(pk 9 31 0x65e8eb2f91a3e078857efdd580c8d8e7174c998874484607845d653ccc75407afe07e266394137917565788f5aa19874bbde5b407afac85c3d5dd93cd334717b0884ee49b2b3117968119c97565cc4c7e1998f891edccf65610a5115c0f0361630527c480d95795b85c7701d036fec9e07bf60b566a65053cac945aab601e50672e52d980abf4cb58925f6966128604ccbc45ac3bd2d12bb6d2ea50273a831f9a6362595626c85a973b3284db8592b4719d8c242dda3f3d85bf25923dbc993eb270c48e2e1737af8246abf88f9bddf4ca7cdf16da8862f1ec1566db6b1fadf56bc09bc8c912c9e88adb862ac8da783e7b0cc7a1d0b8bc97a38f92ff13083ca22f8bc772c8ef6eab2de79a79ecdaf14724eccce2e38b7b081b2d886fd342b2e910f3c0bd5abd95df37d7e2b03e2724ecc50e626d9c180cec07f2655fcb43bc615cf73ebe14ea82e592e4a1302fcb499a4c36d926991397c48645c4d2dac23132dc4b6dc306c3891b2817c216ed994fd8d5ebfd1bb)
(br 111
(pk 9 25 0x2b10bf603af293df6c07f25581d6593a4f2f0bcc3c6d58bbd8e65bd3b6fb918288f7908f8e0ad555a680c060fa4fbb478bc83e2353ed12578ce86874b396c738c84d762126a9c462f0bcde1397d26f949cbf8ce9b14bb0e8f0949eae3e40c2432c65117ed3b08e1b975657dcbca2bb0644d470905288dfca77d2a3da7ed3bce2727bb196e2377628e4b8dd4e04c3f0f824ae760783128b27beefd996c6196762b07d620fccf32ca127b7e5c3b9b632929ba5b5e11dbec9e0665be562c7b419389b6df5d8e50d5bbdc97ef863a3b697aed340c42d7a69e30e5f4355d6ec6fb83246672ec494aa257aacaca5653932cb8bd2c338c3ca2372c43daf90621211815bbdecb2f818d898a52f970497d4a2d63e0ce347d08af16d7a5b509f7939272f0b4e497888469a11863b39b62f2b9bd8df23744be4c8a1ab717d7a0dc2aac3f3e534255e0dc24322bf79bba1c523339616bd3969607baf78657c25bcce039712ce421a47af49a12678fcf)
(br 160
(pk 8 28 0xbd772f63053f0a20b9fe5329898ddafd103ccab3bfbc45d3c305035b32b456716fbdfb598aebcb3bc415267335b1dec12f1b862f95d787f8efd9770a15ad9ccb3c7997316788c7b57828758e198aff27317d587baf19d95ee32d576e052bc56a7031ebee7f6a0ffbd1e72377451c3917adc47840330c9a6e1747a6476a722657274925662ef77c2dbeebd44646857f7888d9f761acf633926da8ea725d78df7b877ddc8f5f792bf1c1472c22ea2f05d8f5659d98a856f5e8e18758f57112ec720f8bcb3aacab5b4d)
(br 167
(pk 8 25 0x2f91c231b8f4c88fc3fc7386c3e0f4ad42338fc9bfb02603733e48e5e23bd8f65e48c4856ef33a394451cda24f6338fc5e0ae5e8cf7904a685f436a07c39061e97d1cb67b5e49a3d89ba44b08d7eec59c475716722f788e09849915d92f3ce4aa1e451f6bb4be331827d3ca999dbe54ed1af01a4ba8fa857ecf63c2589b47a0f28646fc13a6b1b44ef3f25b2848ccdec7ad6b724e1e897780cea526e8c8275f9a8174b9ec26bc29ef1485c6fb0a74427bc9de973b325774e6666eaad2e4d5fb442707852b3ef2bd2804cf5f23744fde3db5b199637c3aa950cb83393ea909a9592a1e7c9cd794455e45d55592cbf77d39aa9abfc30669b8322f296ac9dba33c66258c098adf76ecb26e7a649c47a1fe5b9ae9cb702e2796dbf7)
(br 114
(pk 6 22 0x612f2c4da860637674be63e736f418b0afcef179156752655b1dd72786fd97ecb598ac156e23)
(br 181
(pk 9 25 0x2c7196708a325fd5fde9f2f359cc188f6a56de799ecb33cbbd7e4f0f3aa47b28bedc6aaef5f763587b4578b3b9e51c21cedf7a6d50f529864c276742f6d431dbee6b53a4ef968886e7db831472bc677c83167b3abb6d77b676a9cc7e5dc4433d151c7e51c33708ebb9aa9c0f5d9c8ecbc0dde5f2b8f28f6d03c075e036c4d6e0c4c224f4e312d5f9e10f7ca3d9ecb07485bd5b0bdf2c38e24f29f0b6ca5b70bc33cb08767114740f49a3c49e25760c5b534193d8674b2f96c5f0603d117fe445cf27f8f8bfb437c33bab99b3c764943bd568a9cbfd2c445b63a68d51aa2b454ae7567cabda7be59d03e1b57aab0ee7cbc23128f08c1e2cf8e3bd15cc45473dc5777e79a7b3ada9a2d91b68b740cbd0c1bfdc45bb04533a18f4f72688cb6cfc2074fcf92f0358406e796c478ed419f6a7c760c52e3d32cf6cf1eda790cd21799c99fba5d3f6a2f90c67c3818673d8310eafb10e3c93847df9899f84d149fe4239f267e1b1b088cf7ce93e079c3d573134cb77db926138199633a42527ca6bbf)
(pk 7 18 0x3a8a04cbc7ebf109eec630d8eec9306178fcce5f917e4d521b730bd1b1dfaac2393b0ec8433ee8b3e8c44d3fbe0257c8c5eefb4534453448c86c2fbf0753fba46c310bfbe61bb0bff6037188ae6558567a19de03e2621855dd3962625d88239f5b03ffbed11ecfd9ef9af))))))))
(br 87
(br 100
(br 195
(pk 8 25 0x27ccf0666678b849499db4f639c290ca49d0289390359e4899ce7d10861f094666270341a5dc33db583f33f8780933853da7f8edc7d2eda9a218d667212ecf23c7c489f9eedc12de1fa9c390abf52b3cde7a5ece7da21730e6a1da1dce90e84a8f050a20d7f5d94b9cde676896847a5c29cd9ed6211db96e3e7b6df90ea143a7484e9ca40a322769417399c80c4e4f6211d1865df0edd0d2d40b864e5143a8748ba2bf386153db6dd28f23ca5ad261ca180f533316d88c76bf21da872a57c9682a0c8527f797f3928e40d19c97ba6ea954e549fe9a77ec3c3d9c8943f322098d6327a67dcb0e41953b47b432f27cbec77036d055b)
(pk 9 24 0x374310d2273092ecbb53b57ed947639f39def38f0767f8876e244b41b8cfe1a954a9c11158f76a3984ec77ecc8ad49d7cf1f37837c48ddf3b4bf9ecb40644c32dbe66d2f0431c837ed1edbe6cae3e0cb78b43ab53f06e445aca8f48dc5e12da3b90d6d2c13adc6fdd02617a959491799a65c53b51e5ac99e7f22fe1f0951e973d80c6e5a0943021f2613b6a3cce1d44915ce1421e0dc87b43a8b42b98f332329ec723e94fe878252740abf4c87476349581334cc489d7197aa7529cea753018927ae997a43f325ebcfbcd56f0e54a5a52b992e5116a1301e1dce6b65398ac84d331efcd142a9437348748a2f72c2dcad5399171964daa769f3579ca43b0ff0b4a41313ade8f093ec0ca1bbc1ba98a726244ec9f8f01a9d98bc3d9d2453fdb57e3b1bfdea40f8ab6b793f9e2459d24f2b14f39ce28c99482e1d2d339a83b0f8645fdac9d6a83498d6a603488a4f73fd1e398266925f6843ca5b4328624446e77990825c9a89485edf7396d7f0e484b42a150fb68e8671f603d225224a7244152eda2b093a809893c72d1d4a53fd61bf48f6678571f3279fb691d5ebd28b1b))
(br 114
(pk 7 21 0x27ff98917990efca9e088b69fe15dfe537a14bf63e3789765e632a22842b6961511968e711e398e7ac6bb78b24545a45538292d8f85ecaa20a9bc257e3ec7725845fb39d7e46044b40f47846b76ec74ff0bcee53649525b443a4f72d82afdb6c9edeb3a9323cac862db5)
(br 116
(pk 8 24 0x452ff867b837359cfde4e9c71ccf39057315108a33a9cbd7fe269e8678f8e7f0c46ef453754532046fc3a4f70cee19dce1f879e3df3c4cbc31fa6825c3c919fc34b386721c95db854a2289bcf7c3053131eccc4de9368e3afcc36446aa7c7e9a6a8cefd8b91034a88a464764f3bcd63bddc97a57af4dd2dcece46b0a0dd2caf719c3259adee092b67da8d136ad5de8a5e2315a3c1486a736dff9853b77a5de0a937ca3cf9cf19d8c5617fdd4ec9ee198e461ce52d04cc2663b2741afd8c67b70ee962b0ad7eceb2781b991c7d20a91)
(pk 9 29 0xa56a77ad9ea7cf63f1de25bc6dcd6ce9c31b9913de7b68fc06950ee4b77c0f2bdb954b90d262b1e97d96de1f6a8afd9df738e99e06fbb3a13afdb69327486e1e385428c70672a12834520f01b3e77cbb69ec1215f7451f7d3e1a37e744573dbb3c564636761c4ad87b7442a51d4f6da3f32257299fe35b3c750eadcb65fc852208f1e0ddc7f4f358fd144b6449177dfb298ac720a15cffca127df82886f1747948133595c7edaf0f73bbe1b8e574be4543fc7e614991191218fda7a7d7ba8759d24f1192c3fdb6a70dec068d3ed58cd63f6d525457af1d3c0d8e4b56b63674f669ff701a181a63e18dc4353be5aace92c475fc32725d2bbb5afd8fa2884914ff5b978c7cf224f9781afdda847f73225b845e65a9aa7bc33dc0f6dcbd1e937dd9d2da38bfe9e1949848ffe4b57caddac21e5b2b1c3b76d66233bee7b94d26ce8487e91478ac626647294a7149b3a07a3c56a74e8de4443bc322b694c6fb7244b6ce86f6778608a3f28329d1b70d2dda9b38fd6265371f2299a4c62663e2b7917cf89e2d77e358515c7bbf0ea24173c431b6d6436d2f67893efce2378c829c3cb8e9a5a96f9e2f2d1ac243f2f679ec626f92bad5e62b51))))
(br 77
(br 123
(pk 8 25 0xef3bf6a4da36a7e8af128a7fcf8a6243777c962b10826dc099f6d37549e85e90977e3546da27755086ea70935bbeb75236a2f39b5bc6f6d21a4e574dcd62f2cfcde1e521bbbee77b1c8f30abf5b885749bce70895196a726fa21fe74f71dd78f87e56538dc24d60ab7c65abe58c0db6a367168bd2e78f04eb75fa4c3f37a993b94ca1221e30f1a82e522b37b6bd2c6d10dc7e3ed3777dce2f151c91d222d)
(br 171
(pk 9 25 0x39cab1c5f5b3dd7e37d9b68312a11ece93044d3d9d5ffc9ee02623432ac3e2d8a9b693dac0a7cbd9279bb7ebe638ad09f2a13794ec4f91c9a56657bbab686e4d47b517ee9b55ba4ca24773b1ca6e5a7db44dfd8e41542ab3392d941ef4f2fe38dd5f5b2fd96431eedc47578629f2adf214ce8dcaf6b2872f0cf92d8288e461b9fbca6e97c1556d67b9578e391bd2d671637e236525b9de1eef8e411379e2e6586f8c725e75b8297cac0a77a64a8e433cdcfb9196e33b4f187b4cb3b02e34459d029588edb434754dc874e1de4f2d95f4231cc7a146df72b9215e52f96e9a57d5d924e479e1f5e9f2bdeddf7a47203418927919b3e491c77d14a9276f2bf1c2b762dd58cec26bf7dd8ff215a1b565631589403609aac252cdb77e23631cebe0d36fd2062566e87d749cb264db2a2b23866f4a7c4e7604bbac90b87dbd2db521ec29a7eea1876431510c8ce409ebcd261b1d9221d595776219a877b6a173aff443d89cd62bca91)
(br 99
(br 211
(pk 7 25 0xe723236d90da223f6395ec7471ef454efb8e6d58d9497b748f75386d7496af69296a196741f68bee099f20d0e56b989633e1f8e4451148e47cd762ba54e35fdcf7c317c55a22b445f7095b623e193ee46a75f996c669eba4fcba73be633af6861568a440f942fbd8d9)
(pk 9 34 0x5f02615f7466aff248ace870675c882797a2b9b7d8f7521b1a79650e761d8acb553303bdd24f596de87187943a299b3a37b584547c6ba44eb24a6bfb6d5c8b331a7687eb286067ab662b8aebf3e523bed2f4563534af90db75cb6745ada2b8b5650ca70e34f2b92d4ec3884d249fba3f72c2b12bbedb4ef34a1e88d224f7ec5f69576757f0dd66da9f6368987526b2e977a19c88760aff2ef6eaf9ac47c0db6d422af35925e8721b1bc4e38bed169dea6c43251447c86ec486521994cb55fbd8f65a77db44a5661990c130d25b4a7382530f5d2b3a739c25e59ce2a5339d5db4ed67928c76d8fb52349c954f0dacc2b622c7bf193ed6c39bc9bed0f829bf2fae9dd738130c745447e4ef535592c1f5d27795dbd3fc37afa741fdaa7e64538db4ecc604ea6631d163614afb880feeb59625f5d204fcce76379958b38a5eccb1c883ef30268d82ec6da9fd117ecbee07c5f07c4f9d14d647b522b11ae9431907e73f784bc959d14b3a2b2d1dfb6c8d7a1ce1b296dd137e5))
(br 101
(pk 5 16 0x4fb7d0f3afd26b2d9da32734f593f1379f8f6d0fcce52636d2d116dcf66b)
(pk 9 25 0x6c633bd0e6b2c835a21fdd277e7c5892f198ecc9c189278ee5baf04a24f1ac4b564d121d5a7c3eb2c75d915c95fb4b37b545f196745f232ac865993e253335f938d12c6ef5e49d2daa6f66223b72bcde671e68e062be23d881f3b268b76c45d3cac391b693915ceb5af475daacc7a2d3c670b7fdd4dd26b7630ad966b6aac88f661fece52b12acfd9fad4de9f1293fd8d6ef708f775b69e1f15f8f6f7816d7e33bc671195966de84c6dd3cc6b5207fbd4a35e872f87ede49f624d2dacc188f3658fc06e3055b9591e7648df8a9ec2a2197e7e9fea75a9ee47029a7dfd7a1ab7fd89149e5277e4c6f5f60a7e37e9a2ce965fd083c9220895028113b3b81684bec9aab036c8c321a2861d27b1dde84dcecc42df71e3952af8724723198dfbd2af11a2803562b232be0347e5445ef1179c3b88d6ca217cef1f4f2ec8a33a847e1dd79aacc537bfa714598966bdce5b4448e5fc345f57a28bf5f2ac92fcb661a222ae7d3f7410e9e69fbba21148c280c57ccb588aacb595655ad8aabee9014ef19d7aacb7e42a6ea6cf8067695e8697c29458f626f32278bbbabc3ddf739c7c8c45390ed11b26d0f9659625895749749fe357)))))
(pk 9 26 0x766b028ace27782f7c93a18f7a781f63e16b5833ab822990cfcca4b7779c4a4afa21da4ed1135e055f6211a256a1ca2844c44129a3babcefcce8856a275788cb60a56b71cf4e252637a908c132dc26e90d68e3d05246271209cfc9333885b4b50a0887ef7f23244a198e47f308c23431f99dca6b5bd904686977b712094507fafc9d2a2bd264d5d8aadc196fdc479fb3b73a4728ff59b6d0d1e54e1aebd1ece97d4e248f0ed354eb503b71aefcde5b7b827c89173c43274de126b47bd25729289436eef28728e437739e68a488b5cc16e0dc23f723c72575e5d3e68899ef8b9c6fcbff925dbc046dca88d0d6749923edce6fdb3a2364f37b26846bca1aa64a5b45446a72bf29bc79675112d15e5ad12febf5b84986c93b5da23de7dd6dee45c611c55ac5a5eab))))))
(br 100
(br 111
(br 102
(pk 6 20 0x8e728f03c4476290680e371191e425f65b0eca39d3e4646b9b145143f2b00c36beae8f6748a2bf92183e3a47c684846ed539adb729f8cc38322110ce40d1ded2371893c6e6b2f)
(br 112
(pk 7 19 0xe8ecfc3b88a38c9ffcb3a290f877778326c9b3faf4433bc3a62eaafd394e0e77e300fe63403430bc676743baf407c6911c6195f64452f798e378f98a976875898dc0e9472bd77d38bc327cc68ef694e25940881ce7c6da3b5da4e131e1dd1b03ca7bb0c95)
(pk 9 31 0x19ebf368d288a4d22ba3c77fca1a2f9b2875f0314372c1f7ec242284dfb5d22f54cc328d1cbbc18b9cdece81bcf11b8f81f1430ecd33b9dfb52b154e7e25833ccbc1f090340ed6668df63a4f28706267b5b8ff0c3f04a3f3c6e2b1f38777a9529e0c476291d9f83e2b03c3fb130383797077874b07e35e7eaa949292c579a2ff1f289f2276c335748cebe551691fde4dc9dc9432e3ed0e0723d0cfc3770c1f09118bf6888c79aa24a84b8d6d848ac54cea3e312791e47c50c8c4dde2b07d8c0e4691bcb2907c0e5e6d628ad8d1e3701f8f9ac8d2a4b2108c864b15ad8193b5463f18433cf6aecc331f2fb638f37807a2e2ab87e5edb019c7e291eb6ce86e079b01f966da710c762723c843f0cb6d362ba196d87674423b523bd0c3749a6dcb09d7f6aa34425b0f8f988950915962109cbcf7910e66434fca3ea99ab86e77f1f0441cce4e12c768b8c195b0a2ae618863c49fb44547b8fa4f8a2c527b143122293c685e213e63476934796c3771f0466cdb444a821a2b6c573c32436e3eb12da6db58e243fce87656be23dc7d4e52ae5b06261acc5e2167437630341f0390dac7421368935e5)))
(br 102
(pk 6 23 0x29c73ce358c81cb3a2afd379e1ad140ec28db6d36a72f29b45b54630bdb78a4a80e4673852ec19efec9fce236381dc32ecbc8f5105cb4644740705488bb644fcb64d)
(br 112
(br 125
(pk 8 21 0x8aa297610e52d74b27a7fb145a4bb7b1cbe354fec43f77a953e28a97b0de7e9f06576a4aa1ba9d2c5147359930d529557c39b5a5cee297c8301d984b5229739b01eef1ad1c32c5431ad8f08be513590e78c39d6a799116b27a7f88a7316b27b1e225f0652e3c7c8306e867b1fad8028afd81df2c564f4ff4458e58dd94e965b2ed7c5bb43b98a7e8d444c54767a36d51adcc02321dc425f7b10d27b091842070e83146be5cb6d616283743d123c4b22273392ece78ed6ba43fcd1cc1c2dc9032e78ca553e295)
(pk 9 27 0x1b45a3f11e309c15675f27796acc088c3598c22725f633a95ccc67925ebd1ed153ff9c63e3488df16a9d3fc8b26611fe28113ba6c3f0322ad9546745a4239b581954ca073e16fcb7462822676566950ce9f4dbc8aeedd675b45f9899d1cf3caa2d0359c16834898a0f35ac40d03d4a4766922552a15733096b3a1223f0c81ad7ba0c5cb114bdf2bec6b1d02173c563232d835e2918bc0d2896df32ea417a365cd69b65070327e22d2acc054e12da860397f1ac1cefc5317448889c861473c642404e72d6d730eb2a34123980848112bce43648b6ecb71e0ee6ad3e28494476024532244d8d3629ce262f385a53a50b63cfda880b9e78c3885f2d514e362ada028d732f3f62a236e8094c1e1c4fca663c51503259ac2ba6667989b310fd911cd1c5ade292ce324898a3a5b5f))
(br 116
(br 125
(pk 8 25 0x4d919343a2f87443f958b8f93e5f21a917e5c6f7ce68a5cb063d8c360c90e789f0ce05f2a5bacea5c30d83eda2d2887414fc689082b9693afefdac4c116a83bf23f4b84a9f469797e0a06d11f952bc33858f14464622451696a672183af60eeaafc9fe3267f1f1535b141f8e8502cb81d4b62b1dceaf70df22b1f8da2211dce61f8dd492797dbf66937915cb5fb3a970bf699d1fe34d8a5ec77a92d055ae3ca7c51450cf9479cc2e1)
(pk 9 34 0x6b022b517de6fc8bd7e541dfc9a52706253e3e0f985ec2f211adbc2f7ca44b38ef16fca9cd2fd9ada2452260f88714120c4457d7e59c8a0eb58ee696681aa453c34dabd1125be54e29cfc2dd3eea1b9229358afc8f3090e57ecd12454ee3e49ef9679157e3a156f2220abf22be5913f672fe57cb3b86157b0df6b9b0cdf92a7bc5234be5e6714e74259bca2a773b0a92fb0ddcb1dbf6da688a5a242f4b358a66d3bf6f9222be29489eca8e7c22d3b9159dba46b4fcb936054895911611533b9a017750ec5744f4c7962671872e78a3c7da9e9fec71458f8f60ecfa299ac22ad630a890afc5e3f057c97f18122b48b19190cb5668e4772199a144eace029caf9871d3fc73e69c7d8dac5fc3033f3e7b2c786b1c75446a71fe7b2b6a53d7e05c2cd9cecc47964f6547b1b53d1153a7f91496e1a88db84547e4dafb792e0a9b2d73))
(pk 8 30 0x73185ccaf9ed639bd98a7ea4241896715b24c2cf3d8391e3a73b0caf510fcbd661110dcbc272a96dc7d9d28b68754f98cf3f47fc87b2d8fd26191584b86ceaa6649e2fcf33d9147866da8601f2be4f3733d8bc298a2ccf97358a5c112f30cf7e6af316dcf34326ce614257e3f47b9c56be032b32f9b21985acb6068adce8f28da8322bfe612adc39e7bdb286424560759b0b78c926e860bfd2e621cc5af15e154cc3f0ca8b8fadc1dca3140487e6936517a5da9ec3186c55f0b7c530f28dcb61785c68a02cd8748c42cd)))))
(br 151
(pk 9 29 0x3ee7dce463efb212a4cb232c9e552dc988f6509b0eb10152adc47d53c8b6f7508a3fe20f45a8e2301fb4cb0958d27364b6398ec23aaccfb9378e0e3cadd645759232cb097b1eb9852209def6a864f56612b6ac58cb62125844a50fd1d449b01d1c96d7cf00fde295896acc2fda1f9e4a2295f01e4c2fc648b983a88c8e3ca9d5ebc43cb5fee7ab2241aa90c9c411064bcf4f781a67a8b1a288b1e1687e2f25d92f914ef0947cdb3dcb628223a32dae6784b6acc3a1992251f5b94d8a6b0c8bc1e7c11e6f5566516324565b46b63930ea251f9a1cce2f16b0c8aea223864fd1b26f54421373e46c6f9598f44206436c39456d8a0cd0b744d918d6c39ebc709845b194b3bcb6cb0ee228c94c45ef036abc442a13156d7c5bb21cd44a64dd931e10471c539a8ff3)
(br 157
(pk 8 24 0x295b32ce20681e4e80945762eccbcb8acd2c8935e7cbe7ec2d02b76681e7e01e5a0702619b3cf69f2fb358a4509c95098d5de239f5db51aef7eccdbb2f80e5a5dafb30893bf24c604527716eef4dd924bbb091681dfb0898ec8b723e322e3b80848b58746daea13b2a650875b62855cb6e1297c539a013f0351a03aba840f78cb9cecd31a5864455f52b0e07f301c93e28497c047b4b1457baa3a4ce7b725b684e5f457eda229cd0a4be8a35120a7911cd5b812a5b92ca59ef326734fccf5b9080f9d3dc7b9b1484b9da3ae6496a8449a9096be173)
(br 169
(br 160
(pk 2 2 0x18eb25b)
(br 125
(pk 7 22 0x637312dac188c5eff945539ef9f1aef22e3bb1dc3afd9774e67e28d77718e9fe1d3b927ac4bec8c0df25411c978caf8839a288f3c654271f01e7ad99e1195399e8f72d908a1c72956f3a033676b6328b154a72de2a12273e3df1c2362b75775df794242da28791ad8f6963e40b1aec64cf629ecd98cf9236796c7a2135e691a9b0cd9)
(pk 9 34 0x8a63f7a35421d11464b62fb0e4a8b913469a527a71f94ed76e35bdc961d1c3c2f51b08b5ebd84a36cc46ac9e9303dcdfb178f4f70e94e979e67ad84673c736b0e0d80635f395226b33496d9efd90e119af3415dad4a3619e4c0f0351afd81d285e76116dc2542553dc9657aa3e079ac328d95ec347916ef623cf148e846b61e8edf752dd9e5b9dd1a1d24f2dc9c436dc96193f10d23c711cf6139bf2398530d64a5db4966f4549dfb0f4bc233f1db353f9d0a7e42ad62f5111c3db98640d452db351a65bf61d9b12d92731974efda34a69b6d0ee3c5235abae1aa7d2211cf4c5f9354bd8d9d29dccc71a46bbd670ca6cc880b5c845108e223b847525e8692f8c75084a56691cbe34472aa843b9d0218d37c7646bb239ae6c47298c99d01d3a229719cfd91cfd8c32633bd7057258d8ed709d6607ac59d1d44d9)))
(br 181
(br 79
(pk 9 30 0xdf9e03c8cf443c3ac6dd01e03c07a28ced701126ad388e8b977f72a21a54336ef7804bc07cb9f27e11b3c09a4dde029729cf85b9e671bc496dba154886e159f79987b4a4fe3114916e945365b0acfb192d8fe92a81163f13d994fcc78a06be52e62b994a9ba5ebe5e2d8787442974f8112a731913f2596cbd9a6629b0027a7b17b3d91632d4f856c4c645cc7ef4a9f5f08a3e61c63d22a9df2338849611c6c514454e9b30dd92c7e5bcf01f2ecd33defcc2b642d091c21217e282259cf4bb35cb399c310099eea85719363a230ad881a61c1c6f7b35d4ebb0ff3290893c0f9e81e6f2ce06b55275888caec67e094bd39c3fe7c228303d9d32cdac4b3a97bc6f03ce74344657c3cb936d7b203fcd966784723731f88598b1cb60fbcf455b92c5b95c2398e6cf2a9b25b57149bc98b6c7f916f8a24cf7888cb4452db220926f458eb7616ea447377b1567048d532a539efea7779bdaa9fd730ec75dd903a52a3e29a29122897a66612d08c8564bc09613dcd3b8468698d2ccfbb6396717847361f6b615b21f8ce59f28457dc1de66471fac80eb85c8bc4ef73befae08acaa8bbd16125914c395dd19)
(pk 8 21 0x62bc6ec04a8bb025e473c41c2aa65bfdce739968a364739b3773a118cb2f97113094bd07c05de4711cbc4b510388ea6a10ca3794226056e0746caec2530340f11bc4e6cf15d734f0cb559a5b4db3a23aed4e9b19fbfcc119dc23476111d6e5daa7e50979591038db641a61c64d83c2f615b80c8d96119cc04642f11c65842fbb7b0085b2e23fb98df257026c50380ee79a118ce72def3c23e2aed84041f3981a488227a0ee573891bfbbd26c64b28bbecfc249b9ac88ec20f038116281ce6f1b0db1c73192a0161631688787e3777a5cefdacff3006e1644e7488bf83652d9d56eb239aefbc2baa070bc64b24739bee5551d721))
(pk 8 24 0x44914dcbbe711e530b22b739fc47714248e5288579cbc08fc81e30967233bf68aa35cc471938f833b51a7b58f985f9e244b1ba45448b9eb84891d1b1aac5ceefca51435aa930cbe59ef3dd0b4512da6c2d23ca6d6117e2a36079973c5ba1317c4cd3f314b16392da26fcb6e03c2f4746d91dededbe63f156d25b74a29f0cf9b086eb70a844c8b3c5e738a3e659c5a934d88eecca28acfae044fdacebb79995911f98f9bc0f488488a792d3fd8e1678887e4774974844fbd0a4c5aef0bf3ab70be6c488b75dcc0e30870fcf139bbca9ed2ec22f1d815bb3a5b6b88c1ec0996df94f3071ce4d14197946fc515c6019309c2d064da4d220712e65e349d4ec2cd09da207e677d959848067dac2df9b1c766df1599ecc2910cadc111af2b3408953d))))))))))
(br 146
(br 115
(br 114
(br 133
(pk 8 27 0x1286e09415c9e7f35626c6d87b9c99c53290f0878900e247449913637395b257c10f3bc227c75d65ffa63b297e8c5f39cb52baf674c7d952e079d3895c0496d54bb6d84425175b8613d8e1263e50ee5f050360794e9d63b08b048286f339a1c3cb9ab72abc8df8125f06b2bad7e06b7fa1d8370653afd1802159d614f95f8e0778afcb3874e7e4a17959ff74cae76ab78d3cd3356acbbad9d842518adcc38e63fd632a5b996f903630bc858a3eaf8937b282ccda72a2fbef1f0dc07093781e658342ffc9595f2e0af3586ce8df7e3fd9)
(br 140
(pk 8 27 0x4be1dd7b19540ee71dd4aac8567587049e61da1c74f276bf84f163882cd27642738481cd2c3fd17c5724248510ffd7e0ac4937082dce03a20ad7c6e079990abf5fc0db9d644249b9c0b8ec9dd258c7cd25b9ca97caa0c3b15e062d4a03ba5f6f016645ac383e93016ce5763349ff126f10b995e1273a494f2842d12981d855e1bb9d9d084aa5f57fd3da7d8ce6cb4617e752fc4f73e69ecaa4b3dd7f1272b165c01cac24cd7be8aafe0ee676d7e0ea5d922a49d5006bd750aa92a1ca366b29d43b075879c58244fb9)
(br 112
(pk 7 22 0x7d2a0c7ed96764301a873eaf859fa55fbe5965f448722d27db33f6fa2af6093797f6700f1e310627f5ff0217cef2e53e50dccafb3e156514c1df53ecdb926718cd659558e0698ef79d18ca9965ce73bd1)
(pk 9 42 0x173d61d87605e7e5e68b91bf88de422f8eeee7b8bcb505acf9c37034fb0f325f16bd2db4994d4a6ea7ed44a563e599dd7f0ec55545af3b0e514b3793796154a3cbb27bd78761503a542bf655e5db80ef9ff6db0a0c409cfa23781d39cb4f9670ec92020597e753e32cc556e7bacc62348ab34f22bb935c30a85462b5539eeff9d8163ba263e51632ae3b3a2b0af61db661a31038e8f7c77fc5ee1f2d927328885d606cefd084df7e1ee512a8758ce616b737a7da2fab50ae3b3abf06e9a59f97845f62b6757efa167b944aac6161f3ec93894c27a9dbae732d8a0c43a6f039cc92c62bb9396c3ca0573417721de1ebc279c4a507b24e661b8f85448dd3bdb348de04af26e11dd5245bcb80e30aa98735370d2649d7cf854e72b1b8cd9f43334097b1d3dc03cbb34793221d0bb93eae42bcd498485e5b3164ee63afebd94aa652b462cebe830f81e5d69a1653eaac86e31c1b25851ba0de8814c4c1652e8f38e7587cf82b3b37dcd781a7f))))
(br 98
(br 169
(pk 8 22 0x30eaa0374e4e83906fa7ba5c960ef77b93eae4d2976ebad9a861ee5d6eec57fc8764a2a52cf934d453f129c4335a305a36a5012b83b8751aec9d294d416bb7d5292dbe3d65d5402c385a5cd225dca9ecf9ca71aaecf73353affadefc5c8df4f4a4df48e71385e90d809345a21d4a0b6f825b92b92de90b81ddbe7b1e4861684d3cc6c76029d4f92cd5c4de2713f4b7a0bed94a2c9ab736c2caddf679ffeb1bff17299556652a18e84ea946a77b0d82a77a7b863d26f8e8adee0722c756ea5e70698da8cee530559aff7a69c2ad9dd6e7fabfc7)
(br 105
(pk 8 22 0x6e9ba7639cc3d382fc884f6b5fa3b02fecebc24b06687efb2e68aa5ccd1b1d4c276ffcca9c48cf593bb776d8e6524e9ddf06f86944cd39be2d596381e0bb96de0f39ae70e69d18b1d97443dd9a776568954a3e078b44cf2c4bd21db4c0f72da2de0ee76d1a5347fe1d877cea52af8814771a85c39fa0929b0e078d52609d1db1d27f954554b5a8abe37e6a8d4cde725afca6a1edb4c8768ff7753f6a727467529cedeeb1bbbe5565b9)
(br 89
(br 217
(pk 8 24 0x37405f27bb6717b1ac9aac24b7894dcec7d4a31f16efae4c26163e245878e9cf6e26ed92e860e9f58fb094ecce7092ee9f2debd3dc963cbbe59f3cc82d775f92dce6b9a1e45112b457e9f3b0aabf009ab9f347fca7fc037911e5453eaf4d429e5e46b7f053c4b8601e725fc4170d470f7fc174b13be93939c13e9043f3586ccba9f4763a34811297199a1a9429d992f65df9305ffcffb36dd57322ff99db39c43b44ae063f8c94e2e434bb6d4a697a5267923fcea7a78980cbcc9a6e6fb89bd2db4eafe4c818f27fca239c77134bb9db61da74d49fee784c1b)
(pk 8 21 0x1ce765334afe4fa87a5e64f14b03cbb27da5a616127d92f4a55984cdbf99628252cc7cbf162d19bee7e4cca0299f47e94079a64f660b8bb12c5f384e894e9f43077269749b76ee138598f2e50e2f060324f75be0b774082d6e887c7fbe8bc3bff335842e4baee57747d8c79689bf4a05ee891ab64a2769cfa24a7495df6866e848874f3e01e2d4e9bfb610f6e89d17ce6a668ec18d406561dd381ec7dd3754aa71d82e359f73b1585b3b183eeec0db62407ce901a8724db643c02123ab706a0d4eb74cb670eb095d8dce5fea50f14fba0da249812a9332e4b12e0df38052e373743c9dd29ce47c4b83bf82db73e25dba533c755f5ce0e4e617383c21edb120bcbbd))
(br 185
(pk 7 20 0x7bcf0fad59e2c99db05cb9e31884bb95383adc7bbb0e7eb1c177e3479cc53b7d52966a1dc366712f72350bc61fdcb70d8336cbf15831dbefa8db938bc7f0149b0e9777c7ac9dba16e58312785ac13b3837d165825f40ef9e9da75fa199e34e13e9a54ab3219dda263ee5ad5266383b193493b090d66fa07bf19dff33c5f1f39ccf36e658dcb0bcd0e6e5c7d463fe5)
(pk 9 24 0x144d621cd26b443b39015d87710b1d6b9e070fe562c8e5df163a7badc1dca5ffd0ef6ca743147cde7ed47087767d18a37205cc83a6a06e739e9d6e02242b08744cd10df97e0e68a68bf066b05d8e070eb4587c25dfd058ed9af152b8982fb60841a182f21268ad7efb6661120eafcaa53d98ce437a56a0bb44644ade473c2f5fb45461d1e42d6f943c6ce65957f538d42b1684c1721dcbd9eacd0b00d1ece71b14fbab6c93ee45f99f3c06ae7e439f1dcf9107f26bdb3d7e066b7a8878f8eb7b0bfd98c56c5b267bdc63216d81aedeacfc27887f7b346e5b6b7070e403c2c74ab2678b3f610b3efd643bd34262b2eea39a5fdb81104a7f4d3d4a208bdc3a97fe372cb0ee1ddc9eecf5dbacb9991a877c70ef643bdbd183753b0e9bb6d4aff82ea307d0cbb5c8df7ec55ba8f2984511ddcb54935ca870ef8a53e78e26f7b6668b0eefc25b397)))))
(br 86
(br 112
(pk 7 17 0x688f64766b08533c8340f044ab1acc04b36e9561491a984196e24d9da4f15be88928615b273fa33feb458a73ce87a2a6f8f2b2437caceac393eb2f286bc23d155b9cd8d8affb2f7c390ecee350121adce6c7fb)
(br 127
(pk 8 24 0x25b0833dc045e1456071bdb27659e3e056539e5595532dba3102a871782d945fba7102808e99f4e9a297752f5605eb052b74762e7fb3c05955605cc4aaffef4e37e3ad56b22f35690ddde9d87ca732addb6c395c6a760749c0c2fcf0346b5339d4380c3e699f0877ed65e2188d5bf2fcec7705aaf0bc3cbf2b77d9ecae75932fd40a658750c33d3557bade55955e2e767bfe7a3990d4e4b61379ed9e4f97e3)
(pk 9 31 0xf97a9cde23c8ef5a2066f09e2d6a2f32c0a7707df5d61ddce542b776abbe55a7fbff7e0c4f53d599eb9e1aa2e7f839167b7ff7a0e4ae9e7fc315a944793f63535967676ad9eca1e4f4fdbe9bccc6fc7d91367bbed527f82277f5cd3feb71e4a2f91e2ffdf834f2356cf6505550542b3cbf16437ece6bb996eb1dd1cc21e8affd6ef702986af1872555e5f2d56f4f71dda7f0c7ff7a2f2aa68a626b9c96de9242c29ce542b645f60e2683c18817d5c7c7af2cb3b7a4b1671fb0daef56ceb545643598eef177cdf84e61501bebf4abca2fe79eb6e3c6aface700d930168bbe666c9528b40342af9a9256672cec0e1cccde04ab30bfbff9bd3f7ff0765f53b9cd5775bb7ad538808bdf4ffe49864324acc294d9e1af5b2bd6f27fc2bfbcd10cf12a1f134559eeb0a35615ec7367b29bc17ee90c927bbcb0adc0e0fbebd4559acb17cab6f42e31d)))
(br 90
(br 133
(pk 8 23 0x3292eec6a06530e4960f26e044ea2613ff6d866f4e66091b974b6cea78dad580ea76af861afd0229ff7e27fccac8bd9e2b5b8f2e1944f61b9dc0af117b3df52eb71e4a3f201a4f35945efa6f5bb19444f2bd651e5e297288ce2b2a9bcbf3d266ac711dd861ddd2b27f1563a07f38a603c1aed6e44d2f46133f79ca2bf7b809ab06bf6bbb677cbc4de316fdb39e92d8cbf2f02953ed1e1)
(pk 9 30 0x55b0aa884074e5aac66a94fe1bc3cdd4963b83e2afd2fdee66d95b9448e03a158af8bb6c97579ef165019c293596ad6a05bf6d9ccd40e21d7908703dba1f32d923bc455cd7db913486c64707d947abf2f5cb0c42f94623ed92a999eec2db02510b0c86ba40e3ab3399f2372488703062ca109e83e055c9ee4b37577578adffe01e08df8aaabb96e957f574b44765f97e0f5d20955dcbe8ed240308aac93b61dded8c4930c55f93752eae70eda8551d7badc5563c254591256494cd4960f269130776d6a3342b2dcccb5f12e544b9c6132d12a51ab17a13474bc770b3e6fd3dcf2186d13379ccd991ee4916a4cec1f187849913c0bdf95bb18428313783e475dafc3b3d4fbc40507ff1793edd21ac8e93e1ba49fc39ce79707dc884c53d00cd527a27d67a5c7a2ac989e10be8127e641d113ab3b27cbcf64b955569fc259668bc676ce8c427893729fe2d2e664de2fa2ed1309d952f757c9f3fb4ba7d9e7b2999e5e4cc620ed9674375d853e71fd9e2a7a498ffa277a3))
(br 116
(pk 7 24 0xcd6796e54789a52eb5595f60e93bd388594678977eddfb4dc42b54faee5456e3e510a1dacad4d621289cd5653e10c43dd58ab2e3074bec20437fab8f90c2d06b3062619fce93fd56cbc30297956c60b80a5ca2216517e887724f0b17b0854bc9df34a22115a5c059df929c29ef7187d414fe17f27abd0623d4fe8eabbf2c8be31)
(pk 9 25 0x759461e297c1d51077c6e71873c3030751c679aed8138c3e15fa997f6b318decbd6a3459d4bad59734599e176e0af341b831b967595376f6c85f1d5fd720c52e1b9ad6afd91c2fe467973b73eb746d6a2f0b3f9952eb30717f1d127bd33e28e310e0bcd0bff6d301ad6b503e1331092e4de12c3fb37c3a56a77563653f60e61cf592a0623b85be6395c7c2d66efcfa312e4a9721f1ccb903caa1b00cde542e37b34ac2ab342f8c054f85f9ae205d86389596edd4556f856c87b71f927f86216cfea0ae685532bffec7b5f666f0c67558577ac50a85e532c4765553d7c8a3137f0e388e36566f72ac5fe37e656d8553e6a0b965e2dba507525666f2acaabe5c8fe498c4151d0c52ed9c5f61863a547f24ad532cbce048d45e4359be56e3a153b5fb674bfec0af38eff61f06e9f0539959a20780856ff0e00d16154405cd21c66e88ad9d62bd20a7bbc8955c7d18afe213751fd2e510627f9573ac8ad9d2e57d6e55288852eca019fca3e55739339ac2091d1276701abe24838d4767750bbd334ba81ad115aa66c537510828fe515c8742d97ff))))))
(br 171
(br 133
(br 113
(pk 8 27 0x2defd8e24bd29256c71da9c49266e580d8d84f296128f9b6618ecdef605ce75ca1b52ddaeebbb3e856b6c79b35d3794d705c29ecabfa9c84d6cc3378ed9a06c6a996d9b656d614c6baee1ad5b6ca9bab2dcfaa115b6c793ba4a2ac76ba9eeb547f9564daad11d73781175b22a5de51a9f44f639fb5d94d6aeb05daeb27b92415577e55bda85be2fe84b72d7ee4f32cb7bb909b1f349fedf1841b366abbe3b2dcaeec729baac84c2e2c0153fd5580768a8eca75214c589e2dcd956d75719a56ab2d8acc9f5569fe995ba847935bac2c5477b63785cb72666c2c1737aac9b7bbff101e53a9aee8c6f8a6926b82e03561dab86a7db284f2ad8699133d7767da126577558be7)
(br 111
(pk 8 23 0xfc0d95d8cec9213d926ea98d4df159bc0f076df24a495e456519b0ffe9323b49aaec41762b6d7e26fd25088f8a6b613d929b0ec86dbe6537cae0e64570f83ec5b5d76b75fe0eb0c0627a1307ca321d932629a4803436c777d88fcc8c95c4dae491a887078933529a39361d1ded94e3b9c816c9dd3ee685f68c7fada03d8e922fb8db438c4ca1990dcdad71ad383bd3b78cf49f905ca76eabdf20706909df94257a0b8b2dfe9f525759cba3117c755e69504f5fc3b9d4c7db5f92522e618d4fabf06cae1d5931b24f4e3269cc93524b6c3adf82fa79c4cfadf05d7f563bedbe0ea4d8abf532895c92b13242e8ee75f)
(br 116
(pk 9 27 0x35d171d46719d2cf6a7a6e6b64b278a94f115b91ca11bed56db25e94ce62b5144df50bdc173877e30edc993cfd0f27215f7723e37cb315ab759e615f6bf4b4ff0e4e7c2bbafd953251222969ff5611d771da65aa6561aac0d9ae13dadbee19334e3927efe6c5fa67e96f4235d7e3cb68aa23f542df70dce9b8e4173d89b50ccadc727b67d7aee9fe4b3b82a47fac2a126ced771c82ee7559bc978a26fae1599055b9afdf2dec4d6a28ace7b5f91d562af5ce5772eec9a10ee97e20adb5775f9ed8d975d6a4b29edcc335479289ecc7c7757be5bab56bd097f379a652ce470dd3625d5be83b91f54dd49613efc0bb08ef370c4c9b6b37beb373c99ef8e44fa8427ee979127dfccbd2065f1cb6d86648a3365fd397faf7136da841b17f9aa12a28557855fce2c32d4e4de55babf0a64ae4fe2aacf6cd1f97c163953abf3c392b462fe6542c613c561d6bb3d369fe4d85eb)
(pk 9 28 0x35c318374394c069e4c733992e1839ae439bd06d4ffa5d42dadc5b1d5a8e915b1aee14077e319e57ec528c9c0be45fb3e8f2c233d795ef66f0e7fa0b87ac3f6303663da2b9402dac2d7578181ef92fb1dd1b31f33337b7a88ad5d6bf6ee69ba30e7cbce496db5b615aee63ecd6b9d877e1e264ced0ff4cd15c9e4c94f920cc949d5e0f287b797e5ba135b6683635eee15ccb26364c96f879c58b7c736e50eb353e3583a6ce1d4765d7675b53223ddd8a23a880eb6d4f11d750afc98e5ba1175cda726592b7679241db2684be2ff603ab1869ca1d1b1d9ad6ec76287447cf1be0e2de69fbab78cd81e4c9362d8aa1af7581c957a4f724f37c117884cfad9a33a387536cf654fabd2abd2532490cce2e4518b2b67039456ef91fbc4f731d6c133f8bf5e13af14da5e70b2d783f6dafa1fa3253e434727f4381ed4f509aebaabcf66d1ffc9bc4364fede2a1e068c17))))
(br 139
(br 112
(pk 7 24 0x88fecd6b21b8ee1dab88d8a24ed03994749b73632f8bbebb146fb981d9aca63ffde2eb3d1246a6747ab76d3b162a8ebe7251f61588fc3a3b34acc2c271a40b680daa29e3b34ea73b1c3a21d5ea20eb1d8ac39e0aa3b6866af5d66949bd2d542606e6ec90eac92d8a9cdff1cf9da9e09c5a6e6a13caf9939619e51efd)
(pk 9 31 0x2dcb709febfeb507fb3d566597c08a6443e78f4d7e728f90d82206c3bcb3dad42c3d57859be9c5fd5a9e3632d9ba40eb9ce7d7b2436553d88cde077cad74f2ad439925bfd2df35d65565a12a2b1860ea49441d162b59b24f7376740a3f3d83bf5950c3d137b3f5ac06f6fae4326e3a888accf3b087cea36326caf9aca1d9718fad76339e9cf735bacab98afa1c236c2a689a218b337acaa7b87a396577d8542eceb932a74b029d7f5ccd77fc778c16431340db74f6161443a765af31e1351256386db6fd2bd92ceeb09ec179ec604e2dccdd6d3b05e511b6effc171da9dae5b031c73d352ca1b02f6e5984e6c1eb5cf76ce1d5790cd426ffc17db37c96bf6d5ba84359b9cc08935e59e49d746ca5325f0116efc2adf0e7fe9b3d87764a9df49a995fbfe35e6f6da7924b74de69e9b63dca1379dcceb4c857ae2a4b63f13fea2156d97fdbaacdecb5e1ac27a737dff6da659a6ba48df55674f6525f014d9cf1c31ebbac9629e266bf4ca7fbe59a319fb747aab4210f6eb35b55e6b11b1aadff1565c3bd))
(br 109
(br 151
(pk 8 24 0x13725abcd4b9cf516e9725624af67ff193763128563bdf94e2ff5e0bcdd0d93725dda134f83b8e2eebcb6889c5d92c7f1343a9dcb49c2dabcfdf4f684d7f722677417bb4fb24b3943fc61f01fbb12cd709ff2fe6dccb939a7d7f0557818f29b638b639e3a7cb92b615ba3884c3e436c70313a67eee2dd5eb87e9a1ab09871cf44f8f43372c3eb96da10ee0d71d6ce6b2530a78d5266f4aff4265dcea13f5c35a9cdcab649cc752929a6f7f0b7339cd5eb188d1fe8a7c724a494269bbe8361d45e69f1d56b28898ee2e9fe3c9799b0363540de394d7f31cee9bbc47909eb6ff9c8ae1ae8a9ca61e91ca6fb8566361475ee4f129d4ebc9f29a1a3)
(br 169
(pk 8 21 0x3d88cae3f638a9b49bb92f34e2b78a391701a9b0a5191f1adc0e8adc83111947f58cc7a7cd7fc9bbf39c139ab6759b3d2d3ea71ab9c8f72b5638ac157e77e6ce7d3d6e6baf0bfc71551b9ca251aba381728ebeacfbb49764e73bf5ea31d456fa53cddd8af7b026495ce2b31f0a7bed087dc70d58f3746577883537e8df2575c82950e7fe7a76cc74b05c1d2b18f4f4231ca7cb9f286ef24da12a9c47dce09636db26c928629f4d28cf238e7cebafca3ea13d)
(br 205
(pk 9 28 0x199b320bb6ec81a129ece5b92fecb2674b447b5b1e965fbba41d730ab87f4b330d9a20f1585451f0fbf6dd118ec0f9ae9b3970c57f59a125ae0ba9c2b8df7547a1ca736fb59b61e1597a670a8cc4bb2c9ebb9357ee749cc93c399ac4ca3efaf225b15d0ea37ec0f3f075ba07e7c0d30dbd91b53a6efadd78b5df27ad6267965b8cc132d677792b84f094d2e5ee8b67ac91be8e739a81e72c18d6176f03aaf037d68b6d3ed65bd182e51e468ce5cf92781e3f07c563d127df8ce26ed80f9bbc59ab25fa591b68b9a873a4f93266cfb6dadff1ece45bf171f1588c541d398511cb696bb50abee40b9aeaf051c3d8fce3a977a12695ea25b5c81f4364de8d92157fc07c75cb6386f5e06074eeec0f0cff49a57f0c73a796db7fd7eb30aeedc97ee60a854235ebff9166bd42a29b074d43f15a3147733f320321b2e67d245b3d07a6a563447461ee5b280f0a0531310dbd817b91e88e4f4f)
(pk 8 21 0x3ad75fdcada7f8cbf93f67e4df0c0ec9c289335390c3c1f0768c0f1c7a27e8c986cf57629aede904cf636fb050eae708fddc94a653fc7ba9503e9fd0e7ecbc87f95d76de02cf97ea7183ac206f937856e49abb05f1343875b668704d775e19d5e97a3b0cd2639f5da7ad4a26a630b8e44653fa4a39fe6f38733373086e9301363b92d9275e960781d9f0754db5b6030babc0f174be82e6ef2c47c0e5e8ad3ea76599265bc37d09347a57ad8cc4cf4650edb0ea4d0ff2befce5ece7329f18bccc8361d81309e0faba91795257026537a49a0baad5ec907f4434fd1db44460fb19ecc73f2bc1f07f964eda3b4713a3a73c883453d1e103ea24bd2b0190d94f460aaf6303456b672db60f93b7))))
(br 103
(br 151
(pk 8 23 0x31ae44c83f747e3ba997c993250c967ccb76db7130742f5e4db99364d13c9f03f96859e5fd4e517881b5da868cc6b967b0eaca4920ba133c55e0dc3146ecbb67e32e5ec35dde115b6d7e51d927dcc3f4d28e875caf1856c0da868cf6f17fce78e518eb3f6cedb3af6b08ac1dd735ee59a8e55f0cb37e5c9453f5e610b93fff27dccf66a017af0ef7eff97d98c87426dd78dc93486d3e7363aed420d0d59e5b6bbfec24cd09cc28c2157f10e530d75ddf69b82ef150aec6ba33d)
(br 169
(pk 8 22 0x5f811977e3cb3967a03d6f5c936198e0d5e549a1e46f8a7b31db08fb736170f9b5c9555e6de3b5c43cdb4d1b79364a64a9cdf6bed35cab9c033e6a1be2a065b47f84fd739f1c7d8d4f1c911323d3abd3681cd88f6639d1f141fd981d7d1993d7606b864d3964daf75d098d7fae9206cd2868cd67395788fb649170366bd3bad3650b9d4e45f1c46ee47ba328828a87e7a72d263d46c54f23ed8ca536c96f80d1f9a8a6bf1aa69ae135113cad57e4766abd6ee269b14f036517fd8fb7bd)
(br 205
(pk 9 29 0x3ad3e0781e8d1d6a61956d945ff11b159d70cd70a2360f3d2c8fe6cf61ee51580795731cdc302050fdccb6060fb96cad14d0a8079a9e815cc1a6b9ceec0a592a1cccf6a311b28cf5e152aeec9a269455e9beb36d8d4565b462bfaf6f56a5fcd86b8a73d9674b3d65d80f2a7e5db9b1c2abb35d1cf6c7579468fe4d716fae0bcb03d9d014cbac56c50a893bd2876d9483e991588c0e7ecb4268772d9aab5fb5d7657cdc3316d1cf92a399a8b6c54dacd42235dd185774284fc6664403ba019f1a41e3912879693b877487262601ed364352b0a95ebb6d8e45cb4f9ad2705c661f28c541cb20a3b59924c307cd219b9d252a358856ed3e7dd404ce2bd76472d9acaa4e6459d7b1773ec74d9cc6ab2ffa8f28e86f6fc477f07c35078f6542ba797fcaa31ce5527675ba1ff5a38e6143a3a482eb14ca84ca43b973e35caa6eecd3d3e2a55afb9)
(br 187
(pk 8 25 0x345868c61a696d1c2da3f59ae0d5fbfe49c2833db2e5a4d6db19c9b66d0e287d8788d7947fb928d4332936c2d78f19f7315f74ed1eca3239fb2996ff82946afdb8c3f0233f3dd19af5c0e9fd796a0d2bd91318fd965f62bf699cba492af19178f2c9bc9c7dd5ecc39f134d794af5885bb0becfd859e73c706907b0ca6a311b6c92b310ebb73bbec17789af099e821cbecd366b10cca58db67330c92c91e8fe84249ed93ae1ecd8d73dbf127358c26851d01a1ed0ed8cd068cc199ed276a79add6497fc4388cb301bc7dcb3db90771c06876167c9f32c3333a9a70cfdcc50856ea66bc9f1ee516cf6c76e82a386732c3aca354c8f59347bd)
(pk 8 22 0x1460d560b95f764db70bb2a32c3f85acb73981c7ba8e8722bc83c8ffda359cf28cb309fb1b343adb9d16f425dd1a4892b73d2dd43b64c81f519ad0d9338d0994b6c437e2290685379de9cb51b8b83f4363d5b0e7fe0a791721b0b8572cb29a529b135cd76c5369e94292b3aa33691cfc3aacc27a6ce198606dbb1f095e81b726387aa4d43fc16c7a1fb75c9596433510553f154adcadc43d8ee58c3ce58870a6f5460705c1f3d375cb0cc8b889d389a278a7aa97a6183f098c3da519675e0f892ef4146a1edcb49b5482602dbb082eb915e5930af43f72d0e29737b)))))
(br 100
(br 105
(pk 6 18 0x17273af92d4cae9949c6dd639ee5a20f2e6d56e358330c5ce28280dd7bb27fa658fb65dd785f6d688e159)
(br 203
(pk 6 17 0x4325bad7ee5b1ae40e97ad702693590534fadb75ff05d0da1cde330fcf79d71f06aa3433d6d)
(br 151
(pk 7 26 0x28c4943303dbe02d71c8b3dff6e9a8df494d95ed1896250d492d8dc8f6d73d4f985671c534cd786fa7fdc9ff3d4ced9329bbb386af2ff47e25c85c0ba69371a95c921acc8876d034faec9aafa7)
(pk 9 34 0x5187ade9ce14739c9aabc8eff896db3fe92e705cc336ca7c93536d7482250eb2ce9ac157f661aacde92a82d7dc91b72c0ca45cb9f7affac8ad5e720b8d4d667a39bd07dd5f1463d6d8ad7d8d7ecc565c4c17050a791eedc361cff23d8d6960ee3118727b725cd1897ff26ecb1c356dd7af83d7b6350ed73d8eadac54982250e8c5361c9eb1a8c0d5ec7038fd648ebe5c8f4131db46e90f59e5cb5b18fc173a0e68eeec4c1a9b7aea3579ae2d9aa9dce08d2d5f6661dc97f05cb63d444c30377e678339eed7cce5de5610f66e36aff5c96b505c0ba8b35e212fd33737a0f2fc8737accc6f75cf4e1992460ab578986b37a5375b31b6c3533ad4920ba6537eb14c92a46db9ff94e357395543d66db463d9ad1cdb84231f82a8f285346dbc72e4db5f53b9c1705af1ac1eca33772c0f6db68ad84253d2beeb58e323817ca39b91e9466fbd2990a78fc7ad14d8ad87e57ecc416ec089b7fc1773afa6ec263e578a69c4dce517fc8eca0b87576c24db7))))
(pk 9 26 0x2ec7a35b9a8489abc64cf91b6b33cf43deb2dabde2a1598163731ab1c0c8ee4a01436551d875cb3da4eaf97a57ed195b54c9892af03dd0e74d9ea921b78b3a476ea4e5b50b96ffa4c3adaaf04c03c6591bc5d6b3649ff7314f1dac0c8eaf3f01d83379244c368e09e10eb581ea12a287b9cb6a11a8a3927319aa66ce95fb6e4c91136395e9c35ebc6cdea93ad24ba544c5b766972eb03d8b9e5cb147a53b5bc59b11192d7b9a108ebb2a8fcb607776d57ac563cd8536faeebce7248f7febe7c9b6e55e8aa86c80797d42ff96c0fcbd499cc795d2c92482254354f84b72291d8d4c9c77fcf4b103d1317997a07db8be2b9a73d7936b9b246f289c6d24b72af58a37c07db94e624bf67a9b94e0eb8ea69bb557f03e132e7744926dbe08b1944e6cd2387ab637f7565ac23f135c0c2729017881dba4961639cc7aaf7acfd81d0875a9dcb35b4e686c9b3269de2a103da2eb6ecf993c46b2eb67ae464af33426bfcdf2a8877a57fff8a229d91ab2bfe529faf43))))))
(br 101
(br 133
(br 114
(pk 8 24 0x6ebb051581c97c655579ecaf5f84a53857af76e749f680f0e6352b536cf95e07a32efeac474843ec381bf64b218fcc6aa34c747efd8b0585343bdce276a8883b6468ce71d83b8c2c16fe35d638c09b60ab50b12819aa780b1fdd87b085e30d39638c56a617b18ad845993ff666d798c053207612a855fbac668bb503a2b3f2a90d8dd60a6dd8b0fd35c06ba828f2189874acd7b17ec849f4b31f39322dbb2fe53d194caf1d5fbc898c28bfa5afd113deec1db534cfc2f1659c38c63a552d81c0c7ae7054f90feb222f4012d737f607616364a7cbf6128b9d872181932eb5a96a0f36ecc606144b1e6fe7c5ccc5475cbffd6186471b081c05fb10abdb0f6f)
(br 116
(pk 7 19 0xc338e11860d62ef8f259c5139594ff0f80b3d6ecc47b832cdfd9a15b598428c8e34b11f866637e4e85613ca414c337b86fad50b82712e7f9c4b2a4d944888ef27afc51a70df499b8f214727d18142ee700885c7c15ce44d1c13c9d05cb75c9f334ad8556e7eb)
(pk 9 31 0xac89b8f997664d4e02073d884d6759fc5ebfb1ad4f70b1a7642c0652944ac0f264705b5949ec47b702e3d888a6054e1edf8ce8ed4ebfb207013f82c97cec7ae1be37cf75d4ee76791f54e1afc2f083fa8fd1af642ce2ceb35f43abc808df533e859aefdaae761c70a7ae2515765aabf8fe17fb19624f6835fd5e86eb766aac934b11c7efd81c5e516ab886a7a1585607870eb0967680fe8e2ab166be394405865ff0c3381c7aeb70ca26d2f633f9bb9f360f75caa7c712a96c2fcf1ee6a494a1cda6d5b02f697b4ca1cd60729c65a3e1d711c1b0b6071cc703fa2a85e17839b0bdb58f9d30fd359f4e2a7e44616bcff38cb4d956fe1473c762f1246ad509e1dae947d72ceaf57f610bd2988ff447638ab36af4d7bbb3d6c3b9bb7cd701a9e2254a72dfee8cbb8d666d585d4fcdddb3603435b8995bfa7d0bb549b0df670eadf64da054e039aefc511dcf857ce7b15af05)))
(br 139
(pk 8 31 0x1bec724c083fb11d818df65876c865a5ffcd7d53d8aad729ddcb3f56a28d6c6adeadc587e1b9278f841a9fedafcbf5392c0d26e64b8594d4e2b58bee301a8ca87ecd3098f46a6e1b194764afd833588ef7a61e4c544468df5bd07d8f43b542d8b61d0bea8c676b88caa6452ec342fd92dd69b55b19367f5f82f3a154700e853a0bb70fd0c298cd2ebfadc8eb563b10aa6e4b5f82ebcb78acb37370c4a1ce766ffdb6cbf9a9fb2b39deec3b1c3b530d73453a337b4207f95219e81d9f8b4860bafd62336e8f60d858ca4056e32cfe4dcb95e8a13f62fda30fc56de2b5e6f55eb35a9acdedb962aa431555b180b085)
(br 127
(br 140
(pk 7 24 0x6bb12f28d4d8c0e33eb9ee679e9c4a3396294f7e512d8ceb9a693614c7fa39adcba91faca3ab175052dd792c39cdfd79f70d9aeb655f587f5eb6762896a2059b0175ebc5a2eae7725ca7d8d749bab1c5e1eb985ffce73785fb496bfd9)
(br 123
(pk 5 15 0x25bfe2f1738c284efa258b3ea691c317187c270b9b3876e4dbfe3a3f031bf00e39ff3d)
(br 112
(pk 8 22 0x19e0b6cfc7f223dec3c5d70adc54f3f1558e16c88cf5b31d911ccc1b1a6e77c61636297db456db3ace38d6f703a397f2dea7854fa76a9effb33f9c6cf748c8e1f4e4c45792226acf06b133a924df9cd137fc88d6c2a63440afb00f0a26019385a0e67b6a9c8f367fc0f72327fef1eb879198a3bf623f0db4ccb3b19911473f5d3fc075573ddc47019a8764d8fd1c5b64afe529bd38b75ccea98d75e94f3270dcff73979847e2d1451d36af472ab5ba7fa65ce71bb05155b6a5c5a16df4cac66d5eb1d4e397daf)
(pk 9 33 0x15ec24358b45ba3f6de8761cb90fc28144dd3ea37205eaf18155e5e716626d57f385e4dd4b5e556d8fee9176a23a6ba36af616b0fdae235b61c09a2b14d8079ca4de89815725cabc14e2c5253eac3b372dc9caf4d986231f874211fb16ef67014ce0d6e5cdf8145e1fdca695e0e32cb70a3f6d55d9027515bfd2acb1d76d9b675aae75fcb99f274515535c3fcbbab172bb8107fd79966b968056c4943c65db9f146b5dee8b9af3f1ac18d67bb72efe9ae0e3141ec8b62d83df9ce389fd2aee56cd6d74d0cedd8b5b65305ca768fd1b38a949ad16e927afd365e1f015aeba48f5e57978b0bed114dadecbe95fcec6cf01c702c1ffc07648ec86166f7fd8e7a192abc425c9bd7e9f4b82ee725efe673682833740a9b4bbe99d7f64e757a7a36726afc8e020dae3d7fd74b9d3ecfc735cd79f291eaee44c553f6d8b43f6b830f48c4bd89676b457f294fa18386759356bc594e430b59378e80c15ae0e8fecabcbc28eba7d5e9305d32c937b693f9d35f6c5a53a188c7de335))))
(br 109
(pk 9 28 0x2d86fdeb6c6ac23d4dc96bb72c3fcb71af1e8d8d43ae6b17ac828311eaed324d55afd6a9fee1b4f4ddbd134157656a1287198dbdb74e93755aee3970c1725a848e17a6aed49b4a5b759819bca496e66b82abd5f9776e5b25a86bcdea8c51faf258bef5c72d3e0ee91bd7307e4e2fb930d45ed16f5acb2bb57a8da2a137ae6de6b9375e0a0c4acce9a33e3b379ac744e15e563d26a85b38ce1f01bd9af29509349772c9747a3060958dbd26a64962f41d43fb0f0d4d7de8adcc9b379260c2e23b19cc4dd1b4cc5d6bc1dfcc6399b43ebb5590db0e56e59bca509a8e6e07d5ed129b96c3b6c17292bdcb06dea8c4e03fba3d8f4df39b6c4e0b822a126ebdbd6d630ccbcb4e59ec2519db4e5d79b79284e51e8768a6ec38741a95c9c9244c7b2f075488e52d529885cc0fa95c95a2522f2266d73c6579367b61350a5394e5e3336d985e9b3d43)
(br 103
(pk 8 25 0x31f083a330a3b862b5b9860b9873ccfc54ddbd0f734bf3168cb7646d5b5b949ed3ec2025bacf3d785b4327476520441986ddb60b8d5342a9aac8f4b7d60050ebdce6d35689244657d18b3219ed7f2499f961589d7e01d9c930388c2b6584edb24a6dc7d7f2701f149b619aee45b615ca6cc32a99175996e1e31342853a6cdf9957b5ee70adba829cfdf64f2bcf259d7e3909ec661dd89ae602d961095cebfa6ecd0e9cd723d6a7b1b7a4dff80c490f43372d276aa7ecd53cd9f8609d91630a9fbd732cb8686036034fb23845170eec14033f932fec3a1)
(pk 9 27 0x53814faec4fb7c14f14fd2de8b74e10aab4cc21cc40807fe25f1a756e2dd73198c0d08b0da8afeb168757a12b552e78bb0e9f1382d53264b884f63f4ff1e40e6dc68e4448e02ceb6a84e2d15ca653e9ffce610a153f2223c6138871cbb358a242a1af0fc356b93eaa3222558b14ce24e326c66b31e85ba72ab44a635da38a9c8b838bed362da3e38c33e3d298b53fccb2f369b71dc8a7714facd8ca5aab1015cd08a75e862362158b6b190cfdd38aabf5d5ea7f9ae72674bb8891d3acd7fce29929f9caf0715f8ee66e12c19eec46052c9db9295be36f423355f828181d4657e398e424d31ffc30f18281d29fd62aadcc305d720b3626cacf4af758517b72d67721acd86a7ebf29ddf6da6456c51a31479e2b75833f7ff16f1c0fa9d3449f6b0a7c9206c77fc29460e2267a865d9506e1999aed1ed9ab))))))
(br 87
(br 206
(br 114
(pk 7 18 0x2bc2a2c1d978a9c5c0dedcb6af036bf53ea5fda81f4d16e550326c45ff0ef5ff421e9fc603c90af22c9035e6b917bfeaf118a92d3fc370bde855e6c917b188dbd0159a5d5fa6634fb98233f4b96cf12d957ebd5e66b8b0fca9f77ac61ddc87edeae59d63e7a3)
(br 102
(pk 8 26 0x5a9b5dd9376bc81c462f1aaddbd2d874aa03b4f3e8ed9d8c5acc040e551192ee621978ce8b3dfd00b3d9621fa846cf46c9f160ce2df5e9dd2f34e017353461fc2ffe1fc6ade851a791da6ce8edeb46a54d85f1101d755f9a76e518bf18c7c429f1623054bbfe7e1ccaad24987dea1da1359afc15ff64b0ea528f8b449de8a56c7f39cd408141c73b0ea45a160a937a57eae1abf6563754a19e81f8ee8cb6ffb4381e3570d82b6c1f9328f181caad37ecf1358133e7d5e92d81da6b77fd8d48767aa52a1925644cf4ae2f4fb9d6e4df1875ff03578a85e889ccc97ce9ed8d76f0f37c1798bf653954a92cbb9b70c0e4dad88c16ac4737a6f45abde3a79f66c01e72eab32a826789688cff979bd730b4f43a4337b6eab4d)
(pk 9 33 0x3cdce3da723937f5ff26f5e2d29925923d397fdf4eecfa35a88e9944437648756a59c5b761e3474e476aa95cda62ea2c4d80a7c924ead43a9bccf7c67abe8d6b77087478c0e4f4153ef35cb9ceeb63989206ff9775e733bdf8f72ece586ea767d1cd9677fcbbdc94e7a1dcafefdf99e0d89d396373fc5c2dd1aee3d5d89e5fa8cff86fcfa224e91cb661f743b4968d6a1ddfa94a73d39936567728f9cd477c5d56e6fbf75eaf5e235ddcf729d36b97dcf674b63da35faa8e257adb9cbab3c46169bbfebb4d0e57257b5936ac9b2a82d5f32bb63738553b9df993bfce1dddc0d86fbc59d3bbfe84d773627ffeb62a9eb1d19e211ad81dfb23b898d5bd389478d4b4e57a69ce9b31f0340db257616ff96eafc3c4ddd9ccbab7a5b0b1e9ee2dabd34bf579c84f26cd4af5baa89ab9ab00dfde73ea77862acec0577649a4e6a52aae5a2b303637fd862921bd40fdd82d259eb75981954b95b26f19ea5e17d7bbe03736f5a6964455e5dfaa7fbc5f4b73bae4b6d32abfe3d5195)))
(br 185
(br 133
(pk 7 22 0xae01a21b2c0b6b14f632c3e1b8255779857dd2a2bbcc5843575fee77d094df64a649249eef8a97d1828ac438a82e386e5b57b5d9a4b2b947cf6053f85bcd6e2fa101e2af323b8f82c2b3c469bb505df82df4a12b8c3380d6d2a2b15d0c77d438fe828af9e73919ba3bc394665ad57e575592d9ac6ef9edd6f30dc7664d081bb)
(br 127
(pk 8 23 0x5dadc1598b4f39859bd6b3ee74aa799ad92736d2b9a876ce81ffc29bb43369a20c065797d38cfb744ce65b81b3cb7f4478eb74c8a2f76bbacf4ab9cf9e1d558bc9b352dbfe0479918e439cf2494c6755155e63f6b374ee8cf30582ac3c7f421a8a7356d0178f995c96eb2a9960718e0cfbe635a9bac77460bfcd6cf3a107ff4f17528ed36bf6d90c3735874b69715936bc438d3e8d42eb30dae4bbb7fc3e0115fa79bd3f1ed544703bff9d0bda5fe89aee429abde63b6bade8c5bbcca3fb52e4dd49ec7679b58c7f9776551443a972bdecd65bb933de686ffe3)
(br 109
(pk 8 32 0x29ce70f8bd4aed2e359cc152fae5be31ce724be3ae4e238ae592da27a640ffa72dd33bda3076c93892409a9e8d32b55c8bd8d7654c388f9a8a4e737148f7ae61b379663032eedc5e44f3a1aca8288dae357fce6f34b14a56840fb498ef3675ba2f6f4f36be30becfd8d0db96694e8574744446f14db4f6a8fc184f4994b3a35d5f6714e3a34dc6a032f3da959a2b0514f46e6ffafcd74b0ad3776034d3cca7069ec56bb05a143)
(pk 9 28 0xa3e3f3ebcdf2e58efcfeb592409d181c8996d8aa42a49fd1d1f41e78d69d3cc0dec1f98f675d2daf31a7e37b0fc745607d47c67fa5b020fd76518e9466728dacb6eb6ce14d1822552bf4ae0714602511a877ed78af8f80133c6ac6d3d4b6b5d6747f5cc2ef5dbd35bcfe947cb629aeb623aaadd364bce803ae07c1aac96b305cabda351f73c96efb2b96db40de74ea5433e9335f7e14d198623aaf5dbd72c86356392ce65e3999f8e5cfa399a40ef968b3ac6431ab143a970688717abc55111db5ffe15e7e1d24cd4af538edcea49bcf36f2c3f4326d6fea68ce662a0680dceaed988c7d0dcb5bfd4bd0849e59ec8c1ae9bbd023572c8644cae73118aa5c280ce7e7b03c0976cdcee36622bfe8999274f679e37e19fbecbb0110ed265829f4f60ad67da10fecc0fee88dff15b9))))
(br 199
(br 177
(pk 8 22 0x151ee49490d8c0fdd855aee2e21dc887bab32e403ae4d9b80f03238294b777a59936bca1287249bb75af77ea57b74dd2a210d50cc96efaae5998c743a610eac4da6fd5087f3d0f7d43a4ddd976542b2bd374c2bc67db3eb059ff0a7d3d284a85b725c8135d1cb901ab21857ea01bb35f1c4424830ea0cd4b4439485ad27d10e1f5fe29cfbc905b8a64265f20d07c3a2c556cd76883cd703c04439c427a654f3701e2b8c4701e0c2cc890c439976675dc966b9af1e8c6dd491eae454aeaf0b388e6ee8c34f69a3218faa31c90bc8942c891d8f8da6631650df87a9a1a6f26a0bff82c198e43289ec0e57322b35fe97a0255698fe14350b3f73)
(pk 9 38 0xe9e8cfc56732c4f7a1d16bb62abc0ace8a4fcfe1a8fdff03d4a5b2b9e8aee1934755b91e9d7e9905d4a491ef7abb16ff81332c7f05348ac3a9babc8981f74dd0527573a4e6990959207822b7067e05e591324a6e5b1377a03a50e9baf62b1e83ff46a9bab60794adc1fef910a841aed370fa7d6b03e8c427b5d830529eacaae1b04f0feb98e572af7c2da5375420e07cf4a850e4d8d49a7e5d4a4d75b09e51db83e3def418741681b4654550a6f5cc09e986e991674a4ba68c420c0ab60fca4eac39864d2e1e186c92b92917529c40f66603deb2443fd0269b83e730a3a73f3d0e81087e3029cdba3d430fc97adb2d8757621018b4dc9aa557ee96aa33d07c97aaf432be5ecc1afd64a5d561ed287b763587d4216c62315d11a486d2edd0b28d25b6c62a84c17b901fd735cf4e3ea047268b01835a1cfc4d0a289fd6e658741643ba059ab9621d42af7acb8a30945a1b31c19f74f60683fd6ee5986f96ceb510832a28dd9760a92805a0d91333a30eb7a9b8b02697297ae1c518b44c97a1f374ac0add3d3eb3a52f561d5e6662302288aee407cae33b))
(br 133
(pk 7 18 0x25ced8cec899c5498e5e809d928bcc3e998cbb970940f4361e85cd3294914c76bb03f9637a5c08167e149761cdf05c0f5d90dac940774dd012b02ade71530983bbb05cb9482b960787603c6a16fda654e1c6f03ce43)
(pk 9 29 0x3fde88881dd21937921d57baddf4dc526a1a86a862b162ddb9cc2cc3e491dfd1adcaed8c4d50cb97663fd2a087e5b39365e040e7a3508418747b1ae6fccfb9a0bf76bc3b7d4e9f47a4903a8f804a46a5753a19f4a6218390f007edc8b34373678861df2dceceb0e064610d48fc22218a56fbae58b63284a1d7738472876b59bac478e072a809aee6f301a1ae4b310ee6be5c1debadd3204cad1805a78d44316144dafcf46a4e9ad8c1f13a0157de41f30c6a04d32a7dd00a954eb91e85b0ec650e9b9ac1f9707bc750eeaeddf64940309a6e0ab91eb0ea7431587ade84a0d0755b3754e6a6be497e439af4a0a6e8eb194e2741887af0041ef497069af37d117204339e92e0c07ba4b8359d3976e030f92e560b2f633b3f87efa137e82e2f6f46a73a4a64f324d9a9c77ba5fbce5cde518aa649d6f5371a8b0fc73b346a7e1f95dd1ac1ac6cf119ba5e0b8082cfe26c5cb855bc57ae0b730095dcb152185d3)))))
(br 80
(br 185
(br 112
(pk 9 29 0x2fe496d663abc44dfd4b93a2663fa4d924927fad9362679edf06bd63250bd0a7bc4e56ecd1ce3b5ca6fac04863facc929bea9cebb24bc475648fcbde95fc17bdc496ef4e6aa53d7f37de27316ab39c5e13ba2bbb1475397137a536b9af04cfac266df530277aa4cbedf6a95e75662f49d7e1ebfa6fbe738267ce3a90cf23fa4c2d92da06a77a49d13caf7d35bc554cf150cb6b3d99ddf4dabc5bfa0df19e6cf020aadf58b63cbad664977cf3d9d446bc53e80996de8d55ecf7995c33a89f9f42cd6ab11b194f5e9fc0ead8fd57f20d42f47db8b899be4903c9d29bad5ee77b9d60bfaef9eee78e39b316b2aab1ced6abcf1cc08d7f21c9e4d27b57b6ae536bba53cfb9d33d562a3c9bef95baea058e95dcf5f9346ad29ea2033f7898e3f5b16cf61d39ae4627b383fe62f5370f0ef723f3315b23144c716735ba6f4cc10d44b6266b95bbd7e9cc3a2a7ab5a6facba46b5b99672eb7ab674d96cbc152f83c7f5c9ec8ba6dea7367855aca7658383f947ceef33095e934b3aeb7c85ecb5581e44ccf398bd447e5ccd89df1bbd7)
(pk 8 28 0x3993a431f6f48feab2afd56e050362fa9ec899ae1ffaf319feb7e3f5b92c7c95164de33197805cc4b6cefada93b1afc5e7fbb1b4be2a3ff321b3ac66a7d8c41278e85a6f5c795aa314d02dac7928b74278093ae716fb5d2d3deab71535c073a3f1caac96c7bd2d872da5b39afd54520b7392ce729d3957cd26b76355d786f53a34936bf357337bc7de929ebd5e867712ffd41bd597eab075254e5f5b9505e9a3f8e1e08b4f157aabd56435b167bb1e381ab9fe8bc4eef57eb521add5e9fe1d4d15eb1a25f039cdf3ae1f57c064e3f2ddf8d654d9c9d0dc672b8acd7dbaf00ee8af2e57e331a58bf762fa4ece8d4278aa6e2bd7cac1f0aecdb5a2731649d623b138affab5634daec270b1d9fc2fb3bf470f044fac7c92bf4db192d2ebb4ffebb9))
(br 192
(br 86
(pk 8 29 0x6bd70676b4454a3f1099da36e7b67b672abb9ee0456d272cfc81912a4337d6746db07f45b021ae8db6bb8759e7f159f4a3e77310f1b140b636290c9244d277cd19cb06977d1fc0456662e67b4dad5b6461dd9d68be4058d11388e1eb539b153ffacdd2f0192e5b0ef4e557a6cb45f5f22b17b180d799e7d5b05950e5cc5e68f580f983b8b4ff39809ee2f0ef377e1cd7e2c5443fab7758bc058dea14522f3db96ceb3daee71f88486555b877af4d)
(br 102
(pk 9 22 0x2e42fe70acd1fba79a2c7cdf4d83fb9d9c42550ec43d2f465cab8a4a90c2b51be9cf9d178290c7f731bff6e5808ff9da693050f29a72f3a0bb94d90c7f494a3151dc15269b094176d8fe73b70ec6ab15ca954e492dbeb9c54de3fd92c80cafaafc7d29a305c152e73fa90d263fbd29ba6eec32500dfc51b7c5fc677928c70f9b9e264a86cf1b2577d9658613c68d1b4f5b8f25468de4569cf510dcb80c7655a250e690cc49db37a9c3f814e8aebf6d9269a2a5221bbb5c9bfba150bdba0253ea171a61dc9a4a519514f47ea0b937ba973528d6454a45ebf599ed6c7d52169705a6ae5640223490ab9f3834593f3db4f9f4cc1a954ee1b34d48affb05df82dbca80c332183fa20fcabf6db32d7ef111966dd37b382d95a3070f916cf6b973c408371fbd5b6d9cfe1fdba1feda6cbc018b2a6f4d809472ee626d6ef52d9ec59582c5e39e7add3409e542af51d90c053746199ea7f72d2e3c8fc2be37787)
(pk 8 23 0x3f0119a9c89ac8878e4cb0feb99703c7b16178d774658b67ff45bf3f8d19f5864df0ceb3e9aa68138f37bf56f66d8ca73f9cc1de6d35e21adc8fcb77e68b1924e666927e986b95d9516fbaaa02d66934b81808342aaa770dfb256158aa5c86c05a7dc9725ca1b5b29fc41734f336c82ff533fcd658df68d64ab9e703fd39fb74a41707e6fd1a9417e736cacb3e6f4954b37e5acd8b2aed35fb6c256880bce5c066f7a5a2b13dcaa52570e0153949752d82ee71095c7f4bb6d36bcb726d0d85)))
(br 207
(pk 9 29 0x18faeef88d6ff21535d5adcfbd6cd5784af92b80fda77f14f59b1448e8dcb16d7fc360cdb0bce80af7d87e0d2e6716d0e33a562c51f4a2e1b34f72a96dbd0341b58c4c153b6e8e2beb72f2666356dfa31fb10ae870c3619877cb4ba6ff2e4a0393bd6c9a1d0c2c831c8b9290ca5ba93ed3f8a346ccb57be4115bb963b52b6d7e7ad906b54d8752e431ff670dffa1537cae0bd7aad1125a6cb2e2288ad2b6da2b501b7e0351b5ab6c8c1c199ab9111a8715ff592b7a72ff142505d62db6e967e43f3fed3e8395c06c7ea523651f05db7bab505f764fc1170c25035e2af16714d87f4ebf189be47f066e94d487edb667acbe987e5dbaca90c55d328f3aaf0ecfe0752b4536b525afc3bf57b12d7768b6d7ee5acc2c76bb44c14e7d93edae443fd0e6b62d90394e939be6b5b36d287e67248be89b45663b07f5eb72fb35f86ab5dc9bbf57a5b3ee681cb38af93d5ee21e8c419ebbd16ed3b23b3f82c8cf65607e7f2fb19cd665d1810580f5ddf2abad6223148d40d37460219a5c0ee61362efc8602f15b97d640e7daf1ec8dd6bb4d)
(br 229
(pk 8 26 0x37ad701d19465a1390d3725df4d0f8f966e8a1cf7b417d4898f63f0f82af503056dd909562d1291439d9ed5c5727694ce2bf57d96357ac70a828367ab0c2b4e0eecf2c07b2c0b366d7bd31a27130c1ee592c175fb34d751ad829441c2a976b1a7b46bfab1cfc14acde82c27d74d05a8dcc05b26584a733c8d180be46c405d35f658b6fa98dedba1f74eb912a5d9cd46b1298e7666724fa25722a42db1ed1582b755ed27d29f5d3415b215731587c743b7d5d998acbe87db8d196cb75d8505ad5777e59c66d92d76bfab027160ff5b8fd4e4371305d343d831d936bcd104a763a7f0fc3309346deb6d5fb43f4d0553812bdb492a7154dd626d079b41b3af242ae272d462a7105bf82e05c4fb9)
(br 86
(pk 8 24 0x1bd0771d70df255adbbe0eb7c057ab8bbee6cf93f5f8b0577c422a556d81a6ec943ba4a0523b27b9643bc6c766ec94a4cdbe39a6fb0ae9e39d9ac954e1e56c5b24f7cd5be2e391ff5c0303c9decb44d75c3bdfa9d9213c92555e5e94e813bae6a55add97a446bbb7aa202c601d277d7b36e154ff631fbe4e3d61dc3f2dfd01f64cb1cc58772d95144162ab6029bab367159fe0069f8a85adfdaf43bdb8cb4ff359ec3a2bd632f189d77c2d64a13ca6e26f48eda29b538e6f700adebd189b0ee6a1fc3a7d3f53b27d0b4e937b61a90b183c9dcad78516bef5f20f9ece6e3eda3f3896c05189eeeb2aabc1475c9d16eb1d4d)
(br 75
(pk 8 28 0x4d2ea2dbd1dca2eb323361440db3b404fd366b3acb6b7011d71f37cb2cb2cef4251beabbf5dda20711eb82dec163f996961f96f6518afd3fcf6b52dbd5564b66853af1bc45b17c3a2c863ad270365fdaefd92b6729e5c9abf68aeec52588cf75e6d2582b1b985faf2beac14975b2bd378a57a2655b58055e1f02b5d0d772586f42ebabc59bd7302ebc7e6441f7d669254db867b3596c171dc89b92d44d74d85c3fe1846770ffd67abafc44ba7bb)
(pk 8 33 0x4d4ea6ceeab2a9a92f4e6bb5c946be2f90e2f90f12769462fdc816886d736fd2eb8351be2f6d78ae34cd5794dda2f484f4eb68cc5f052a892c94eaec558e9c77ee468eb8aaad9b46a539b18557eefaab864d6d829fd613fc449caedf01039cd8cdd4a59aeb5dadc13fc54e961df11f59a98616a7529e92e4b2f5dd1331d9488feeceab1fde90f39213c35536f86ba20ed1746d5ca3a7368b13bb6019a9ebb56e231cb447f53bd2f1a50d42fae24b64a11816e6ee5b8d3b2ef8b7c88cf6bb81dd696b501e24bea9b5dd73762cd2baf1823d77309d4977a0e9668d7207528fe7105d8df556b66d8ea13c64a9bb1536da572981d92de86b654a0b9c564a7378aecb69a0e92577cc696645e2eb0df354e9ecb60b9344297af51)))))))
(br 73
(br 192
(br 133
(pk 8 28 0x358578721b961d3794afc42f917e3973dd86a7f528ecdee18741f6683be657eb8a99f8e2ca3c5038e20cfcf4ca31dad9ae293beb08c085718158a6b884719b51e99aeb62a05d0e1d8087cbf050b08975028580dd8a41c867a3d3bb759aceb24c36dafdc305c2c92d74454a9387abfa7034262b09414579f01cfe2a432f077ba13a4e0cd0d267ca928d7e076bad59a0e8fc59782c7f3d0fd5e061d6b81dbc026f030ea8c86420b296481caaeb0151f98923bc6538ec88e695a1)
(br 127
(pk 8 22 0x4266eafcbf7367d194d26de810613b1817b905f3918959ba145b4fa6987087ddfa5fa5e9cfa13d281f01d1d09f2353d27ca3dd4933c334fb6c2ef469d5fab96e4ea68d38c07f4b75d8528e84576f4f4163d0f81f1386b974984e160fdc8afbb2d934423d61cbbd19372bda3cf4b947424dd8604ec72c18d4330d56d723d24a180cd7b9739f22d8e5ce7adc55730e9cfbd05b79bd2d9e80cec0bb9f18d74d2f03e579db9c3ac66181b426bbcccfe70317be84ef9a3d1)
(pk 9 28 0x638af72134d5cdf22dcdcd76f4f4cdcfb9108fc5e5b29b8fabd0629bb0e6f5fc3be25c955a88d6ef31ac1388c5e07fb58b67adc3b08fe409af8c53eb01ee417e603fdd6a57213884a94e2135f1a4c2d1b66cde8cb2530d3715639bd4e885f2b72ddf8d70a8f4eea5541563d75c85dd8d7354305ebb16a54d82b675c83e1ae8d722aeb339725602073cc5442430651db954b9c64daf2dc4ed1b4395c1f2d8ae1bc854a5dba93afc56071789c76fb012df181fec321d0987187039f0cdcc76033387a1d2f3477a0199c5fcb2bcad8c6949c3e59909c98eee42b1ffc93701b9f449a108f45f7e6796f34cc7e4c77c8e85505de8fc1f75a4e8c59d30c3fa3a133c3d0cd7fd730f6c17d79429b766f5ba9f1ddc918a4db6d12934466e650ae476bb1782b3b8c095ebb05c2d723d0cd669b94eb905cd4a49287f449c08bcc33dd9e737393a974dc6a3d5082de206b9cae2ad0b3c5e5b39eb88637378b76ef91f48c3bf99373d39cecf9af0ba3059875201b31d0ef180d4ea13795d3)))
(br 112
(pk 8 23 0x31c3a9b5b8bc9bcf63c99748359ed4f5c8ed3603235b8b26e524385f188231607bf8113f039c72ce6d6e0d31c74ee6bae5a45745c629182fe846557263d081d57e65381d2f9b5b81d56551573aea151fae536f322ef51df58d7299dc72a70fd442de22f29edcb97aadca6a7445f42f9d9aabbb35da2bf996fb8c1d97ee44661c76a607c5b140de65df3c551280572cf1df7c532ff99a72e49d5709de7498fb5fefa73d3e89e24cb7fd20178cd8df6885ae4d402064ebac0e2ff5af)
(pk 9 31 0x6bd7886da39153894b740c1f0efa8fc3388d74d5b34aff30ade60ab51e593d92cf0ae3fa3ef2c1f358e27f9b0d7de9763f873af5e051d6280768be862b00fd69b3f0773fe8fbe657178fe469a009443a2fc08af7a338a64919c7db24c364fc65b629ac7e07c1c024dc87d0e1d81cfe0ffafa3f457fd4d97eecc6179f1fc9356663a99b14565f6662af0a3386e3f6ea6e5500dd25d39d17d27cf17db58bedb5700e88055e9387eac5798fad92bf99996ead274d9ad76f332c34d5855981e5c577d2a0149c4f721505b7638d2c6632a3f758fece95c2a1f08719865afd8fa2219b25d65b0509c0d15b902a1814d70ccffea2bfd4becaa5b5fb1c3b6e15230ffe636cbf3684da3f298bcc60566f33e8309d2e26a95d2430ff7607edc3f2ae61878567f11be976f52f3d57618856b657aec0dbd3332687cd739285f4b63a6f45b1d7ab582f5fd7cdcbb2a7d10d275d26b4dbe9796cbef343f8ad9a2ea1f5d22a1b87f33877cc150cd26a45629c38dd072724f2f433927f564464eea74bbba4bb2f348fcf30e8bdb574a6c7f1cef438cda6b47e40a7c84657e66a2bb4383ecd676e435edd7f8e2f7997f9a9b829a4526aa121b98b)))
(br 112
(pk 8 25 0x3e83cda03caf913c897a5e854ee24ffcebcd3e855ea0e2322602574db3f1ca77ae28cd1181c1b15cc0763e3089bffa9e4dbefa9fc3b10ca5ea5f07afe55538e98ee583eb74ebfecd73830a78bcb69fe08cab3d29fe44b62f06648eaeed54dd9b4ebf98ecd6bcd8ec7916538097ee46a3d25f6d0780f2a2f037a80e7f1ffd716ba9f42d72bf9cc11dfc742397a1de221fe69afff17c1cde9ccfa2a92163524fb4fb66287437a83cfa143b5dcff41e2f22603dcd9d1fc2cffe7830462cbf9abfe75cdd66f13d487658341d113230d7e8ce19d438cf57c50d44a490932f76b671f48dcc0e11e300ffa54ba5df39facb6b90a7f887ec65b398b06f7ff307c5f253baed50a7bd2bfb356e710b3d42cf3764dcd1e753954a526ab28b68717e75377dffaf)
(pk 9 28 0x6dd7079d70a5b11a9ebd349bfaa7f87fff814a2f355044d77a96c6b3dcd5775fbcd8a1d047ac1aa6da9f524afcf6692dbd26e54f53d4fe436b98a1d1fc15e63ffa6b87c5e7df92aa9c3f356f45f5b7feacfa5b2aadd9abf25986cf6bbd66ca75db9b1804ab2d82e3edb75e758741f6740f57b96c50500c9ca7fad3db6bfc66bb589dbb2bffe15718e7bfd4a1d6482e3ecc36dd581c036a2affcafd3c0ad65ff3a79abc3e32c7ff5767f0bff9ead5ea57fce693b68fb36e4acf7bf2af78b6cf9dea6df4961bb14039e63ba446e1b00e74d61a84a7ebb0d7fed9c4b094ac0ebe1fdb607ad4be9b00ffd76037ea48ae49fe950936273e88ec4f72c7344a45e5707ca63989cb76935c188c4db9e6827ce9ff5f1cefc6926ee4ce5b01829fc33b1fcc3f259754db24a21aa747f3c80c6b2f2f89b5f570aa74f9d715adeac51648e73705dba715281b3d565b430fcd72f71f062065b0d71c2bdd21f1e4da673fee66be9e63f88e7cb37b6e1ac753a1fd0d374d1c57e1fd9a97ea64ae5364e8aeeca55cb5509b6d3fc777fc1701a94f33ff3b1c6b4e9e275345726a94cc2b11acd6ecd2181948bd9986ba59b97fbb297be2febd78b))))))))
(br 114
(br 151
(br 133
(br 101
(pk 8 25 0xdac9538bc7e076da95b0f388372b1d4c7933375c9bb41bf780a667ed3016a9b58672cc3cb20380753f1dc367a0cd11860ff606e687d878301bf80c362506d50107d7f52bbec4094184e0f80ac524bb10f1e1e809ae2641d9da66ea9441f47ac449aa36b2256ef595f84be9141f10f0cebc644020d49e90bb9b52c633190ebcd22fa58ed747837b1010a26ac5aa4952a9c2d46d7136feb50333443d49d614c39f)
(pk 9 29 0xcb4ced5dabcc68a13d910e59f971f015fc1f7ec65f2d8a7d3d14cf8291415762d294b9752a8f75cdad7b701909b46677e3086bcd79f31f59ae179a3adb7e81338fd9f80c1c2d4a21a31f54645d3637c95dfb0507a0a25a2eb58a95b6574b9a604b6a30dc7e674982e7f25e60501d93f884da1c8b88faccdbe986c602166ecfac41bde4c952809484ad74fdfcc919bf6da0baf06e7a57d1979c46ea9258faa4293d69fc353a685eae5fad84265e689aeb1b8ac0be1eb9b40b3f5e3f62c7e97d314b5cb407f3368fd3f8f09aa01334197ab4d5163f9142907ae699087f933bc66da15cbecf9d75683648900eae533e27dfb2fc21360ca7548a6acf96b6ec72dab5ae639fd2612439d77666858858ac212d3af2d40e629e85325b6a5669c4b42b27fbdf203e1f32bc56d16d36e6b5d26c709c6f6758996381a7ae1ad4fb764b26d140690f5221c0762cf96afb5e75850fe9f75e32c4a4920749d37e63d8bd270561d5e2b4f8b0bc7b647daf0b17d18c89f0704ac41f0ddcb4ba7c1e0a07cb4dae2a52b8fe59bf31abfccf37a44384ee5a4ce2d503b09633e938c9af9a7b8f))
(br 112
(pk 9 23 0x4f47bbd849dbcac87e32cd01f1eff821636ade40fe849f70813643e733ff04da61fb861b3483e3f579d1f0612d50c8bc735c53c822f0b25db4dd0faf2a559f787e2534754fa04da330589a70194e4eeebfe2f13a790cc1f73ffa1f91e38bc4f29453c1ba5825de8fd714a462f7d53e293319697039a566b1090c984aa1f3bc24928ea025214f0c9c4662952e2a08a1ccb07d6465c121bf82953b4f3ffa57258bc0753e32ce17844c7ff8a715067c82af11a7c5e52ef0b0931c657c6ab747eb34be10cd624631eb25fc648f5ff30974a77f9ac5f49211ac7685bfed72fdc9ff2911fde331c40566c9636acb855fba4fccc039f14f3ee4cc0666cb866c9bfc9f659ab4e4f8916d4e4b5984f22e29cb7eeb129c79bfca7199484853d3effed0097f53d78b4336387cda97fde50fded2d7d6a822071c72bfeeb02f680dc6c85e4cc7dc1cbfe088ddeaf7c9f7c665fdb54c7c28f972cb5427c6232df41e3be5efe59819251e124b84fb26dfd8657f6a81f8a03bee0795d66eb9f05af9ff57acc27a9c377ec0719c8c178433e7cb)
(br 139
(pk 6 20 0xb217ba1083de60f7d1899cc61eb2cd52cad0ec3807c5ee825cae3fcb2dcf406d2199df6677d89aa9212da5f)
(br 203
(br 98
(pk 8 27 0x239576cb18656ac54ba7c0eeb3adec03d28b70e7dc095c0516f7c79fbcd27cd20784b4f0175b18135ff84593fff8d716426da64511096af6528b16b54b71d664180d1465a5b3348ba173e4fe3064996916c78256eb0e5710b6d67c96099be65abfeeb7db93085b281243d8aba128663f5ca3c064c2efd0fecadd9a1bbf6c561798852659c6a4146cbcde4574badff7ed2e69ef2a95d6a0701bd806c2ad5c9527758842522e30f5fe2d34b5457040b1e04da277a9011df3e04d84cb0ddf738a0e33bee405b2b901193f94a652d5a8668f5880e2412a46d89191872ea807415dc5294a47f0b226dd0906d7203f3598961245ebad)
(pk 9 27 0xf59164ad74d7073dc041567f5fb0dc8d99ccd4e1018ac0f2d02ab88ae198ea4abff0f5ff592b8ce7dc090867116c5fb6b9edffb73bc2d4e123301fe7bfa2d389481f1e0901e1cd0afccebb92952e57348fb836c7069f7fd6a668b3befc77ccc7817df72656a7badcb70dfb1686532ef59f25825380e03ec95d6abfa7c5afb8347866b9015885b665ff996bd75a7fc1e41b6a865871fad553ca22b0cd6ed158856c7d75c81347a7cb2bf16c9759fc02108042ac9edf7dd02884256294405f73dcbd189b34e64790f2c9fc4b5384ac8ccfff983caed17a43231349b96b2db0ea254e1fa93bc66cd39a9459f7ad921ff0b29b704a54c8081e49026514992d4e7b2bbac733fab4a59a19aec07f9985f4fb1eca2e7c1ff5bcee43bf5c5a8f65167b5cbad055a3735da2b2ca8277cfcbe3))
(pk 8 27 0xb54b897068f7917ecbe1204d7babeae816e497571a40c0566c20549e2b1c59980d753e230c84a7f0222f591fee905fe96688fa315fb8663e2bf6233aeddec2abf6c702dfb45f722c13697822fa5111838b582c70ff640b8a2361289ec6e2eb352e3aa87b5c5e03a3daefbd959a7c072805b4b5b919877c120e3b489d7120832ab5c335396932032d143abaddaa25dfcbe03a732a29975d660109198f64675fdad174374bbe45e3f8276a900cacbe9f0261ecb4285a5e1217a97d02d9118b0acb76a5c4388fb6da265b54335fc0f0b69c3202123daf82d496a7f7fdf4db64cb3e3ffdeca1b85328feb2516383e3046ef5c9fcbe972ab356584ad4fe3f3)))))
(br 166
(br 133
(br 171
(pk 9 23 0x5f6e84a13d36b52dd3585b405a1c2714c533a877ae1d9854d34b0f1345e843cc83e639aa578a4cb6d9db26527bc8ae3d6d0942735eeede36c2791f07d8e12aff6e82a364ca9c7f995337f2a855144534cde2c055adb1db156a6b9bc2d76c505b702cd97cca9b6b9e9860d0f05d19a606d7e522675cf238e9bca04b3e929144cde62222da8a5bb64ca9a921e9f4f90737aec63e7e9fd70364cd1899a37ed76b52a82378f5bb941ffc94d34f90a1d48a1599054fd7809f7f88f8294d04898550dcca7dbb9a10dc9cae59db4f970f24935bbb4180dfba653334f41d8234f77099534fb6e0a699bf18be5310f07c226e97c1f3354f54d31ebe47e0a0bc74551892e2994140d636683b6c4db18fcc7cd99779fdd54db65fb23354e7cae20e6b2beaee4505637cbc3c053e23edb612a2b97f04e760fb1cc80979533ecfa8cde4faea15c682aec9f29ac82e527c0c7e2b2cd1b2aede2a223edbd7c9)
(br 67
(pk 9 26 0xd12b857ab8b055ff796b3efd8ada781310e2907010ac0496bf91492fd81cbec94da8d8ed1f30fc147ec9ef325dfa24d6b99c898b58a3f784156ed721c5dd92ae765f6d31597d7e5e02e131efc8a162b66be9e87e1d9e996da6fc397f29d9058bcafb25125d969f1e830afce69add98eb915fb27f345717e1c0ccda32dac9549c5ac9dba5221d877ec3dd3689aebf0637d68af84049b0735485465adb83fd362ac944207051580bf79ac616ad42bc6fd80dd3612f02b37cc37e161cc7aecd2a579e79a052f6298a55aea30440e3fcfbd95e62b0df8be5631c1afcc7af019592edeb7b22fa4a0315bc4921d615bf392edb5ff1f377e843ca35f0697e6f2fa8c3ab566bd82c6e0440e59c372f80b3457c55a8501c587afe4ecd9f334ac1014bc63d7159aeb52f0acae3a5a0208b085b9a26caa9964a94bec6bbdd6122b5404eebe617aed36456b95c0d673eb1e298d841c535adf81dfa5722b5cc78b6e0667eda02b7038adbd4639d478f04716aafe5332ce5b92831d82fc3cb861edd0b77b9c3ae3e999388b9f92704c388ed4abe439271980d276f1ae32c672f90f976ee309c3f0bc7fb4dea303877af5fabd98d)
(br 223
(pk 7 26 0x3673d3672ac39ace87414c8abcb3e34d87f46456bbf6290701c051327e4e2beecfe0c7f1a6c7ea31ff0aba5de603e760238a9094c9a525f68e2f3e1dd1a4e61db57cd5d72f309bc7a5b97df9aba65b91592a30ebeb8f86e2a8da1b04495324d36c16bb24b5649d877a6921da0a4ea55d83e61d7c7f2924d9)
(br 54
(pk 9 28 0xc719132cf66735e87a4ef331cd9f09e9f5df5efd87b9a7752680e2f35534d5d37dbf35c5ab52a4dd90b38bc5ac9b524a3f112415856e65859599b3e5fbd96a56082f611fc55ec142df5645a7e159fb15d924e0e9701ab8082d660936f30529be859ec163fbba8cdb058454ae5e6d0117a0df9276ecfc68ebf6492ce8882f353fd772895e42071e964a98f6a15f885a140bf47e9b6b88b806676d37a4e02517ef24f6af5ffbc2b76411edbda237afb6bbd4ab5bf36ce2d525e642f19992f3da5defc042b356c805bdaf4b1a5db257f3e35cd33b24ea8d3c959cc9c9e4177968df76a51beff0d92964e2af29b1d04a33ec681d38f6416a20a211177b0f7efaf412cb8968b3da91a822a52faaf22f7f26eec63e7ecb709aeb2aa9f20e4f0855e9a2f4fac53d83afba63bd11294cadd77c76ce02c569978c7ef3f85f189a7fb167b55f8a49376af47794cce5f2937a4ebf1bc7e0c4364022fc38b39242d59162aaf2d4282c22c50ae99be098e1ffce7c03608ce6f1fb5c835e9bb0f)
(br 41
(br 236
(pk 8 21 0x9b65b2af0942266f530b48f91532572f2cb93ae592279a6d591d0ad92c75b01b6cfb1aef607f2cf8a60ecf8f6ae7137f39cb095a23ec334c84f2fa5c76573bd33a1efe19c760de7caeb549c97d13698780ec8fb379fc7abf999b4386603da3b38a5c8988a7d87d895ce6f4fe5035fbc38f6fa169a7893e3a579fdb4aa78fd1551b2c10a25eca158bdf414b6c6a5649153fae1171b14117ec0ef3152bb785a9f2a8e8f71bf5cae7dc7bb26cab6a0b82592a94ab6f1a38d)
(pk 9 24 0xda73a7c1b85bb5cf943e494022439419b45e9f7b06265fa24ae732cf6a54c9c57e4ba7d4a491fa64e38cfe1b75cce2a93b347f0bc755cbfad4c57bc383a15c397db74c1d4f8947bfd833e34dafc2a0cbb3d8ff2b358769b780b8efdb2abcb62a4fe68b77e738332d182ecc130e976d4f8ce44d8ae76bac83706033b0be8c52e36f0bd275702c18d1492ed7035fc3abc94915b64bcf92f4a2993f793e754c8df87389872d69934d0f64f76d34cb62dc95fd6a0dde61d7f972fed349c923ad512e0f4499e73bce24beab78e2064cdfdb5dea403bfd283acd5dcf8a5bfa7ca476d11f9bc330e80fed1e50cb067b3c76897cd2d8dcd12a1d39e7c06d35f2cd1c105e75f1c197cf7578757e93bcc0657e9c5aa973dcb22c674afdc366481c9d5e07d277381a1af35fe9e9fe7b26ed53e5e07d3f8c9b44cc90315be91373b5daac7a24b96d5e651debafdbc5797b153ef37ede217d9a33282b1c18db25))
(br 192
(pk 0 0 0x0)
(br 236
(pk 9 23 0x1155e2c96f33bc2cf65f2f24f3e615b64f05a69542497909ae7a59ad35d8d64a9aeb22fa31480b1fd0b3e396c7603da37ac3dc4cd7c392423e3bbf82ebd01a6b9c2b3e6bdde50ea4febe68f66dc663ec2cd30d182d5c0416c6c29f2bc1ce2c72cec55aad98d14d72f8d32843767347f02d7be96a8ad3caa77551c131dfc47c27a7c33a98f7b64bb1f2d92f4a17c9c33b5cb35e6f2de301d5e2f2a1555ef2485e63eb82abc7ea1f842cfaf76615dabc7e9a39cfd77f4a5cd0ec18ecea93b445593c8a34c89f2e95de07e5c9713c19ad4a76876b56d4b93409ae032d1280ee26b9756f01c28b0f9f116ef280e8b7396b279548a78ad82d349fcaa38211f39c1fd997031bfc57611fd72d2ff4501d6cd73754d9bd5e454fd28d7ca63fa08bcc556a1d41558d54f)
(pk 8 22 0x185e679f78b4bc3ff39ba059a73952d977ae004efbf4c52d363fa29d93cc4a1ae5eb2a329affbc19e447614f5c255fd2e1f24987bb0a830bc3f06bbb21ded31c257114cfe51afde09f65cec395d32716f161b84e13d274fb2a654af22710134c3e77e8b69e20cd31551b1b6a498f1406de1501d7f3856cc1104eddea520ab985cf2e9b1be64579f25dcfb43a810eda2021983e714fed82e8c1ba8c18e76f02a9a94ae06029fd78d))))))))
(br 154
(br 171
(pk 8 24 0x6749cbd7c84ab3b6574fae5b429e5264ea84f0957c3382651e105b7b2b4f1cf6abfcdebf11b6c097f9f755b6b309f5a32533f406a4ea5fbeacb280bee9a012dc1ab49f034950f63399bd54036c9ed6a5272dbc7a5be12280ca9cc46c54981c2ab2166fad65011380c0884f9f1bf699ab39b76c2a099b77e6d24acec9dc3da4b201d907f6c998c3adabe0440c10bf12db81d64ccdf5b452d56d950ab76090729f71bedc096427aea119b4a9bcfab27e0d0184b5e09c2b2f446076107fa7fac944335a8f5363f8d966c904cb737e3d3)
(br 143
(pk 7 19 0xa3693985b245be827b2b51fb0a6dcb3253a64db90514fa04fbce7d55374af2e0c5b738752aa9afe7ca322ec61634aee53db05cfb9caa455f31d7eb95963799bd94e6234b9589fc922b9c4395c272aadca9e7d04d4699d5)
(br 115
(pk 8 22 0x696f348324fce34eaa4c04e4bb629cf8a99bba021bb9e53fcf72aa8c55910701727c739b242549b7518b6f6700bd22fce86fc7b2518e6f64455e7016abe425fd87364719666f61c755fce79f11f29b241300d4dce02c6925780efac27b9086e1d374ae99ce6d03b301b78de536ab6cb0f66b9d744373e032e9501e4c07289fc9356648b82accbf532a86e4d3b8b35b8309dcea30e926c60f84edb73b480d241dc96a8cd5d5307f5539c758c42a30dc1a6df903eb316026ae4cb24aecb3684e54035304fa1dbc0c4fd8eb35ce6f0b51afd9)
(pk 8 26 0x1b6af01837d0253849f970133ab34fb365730e30027e9ffb6e0133fed0fada09e1118aa5e8e6064c3d1190992579cff4b3a3c20f95f54c22731b1cd206a32bbcc9a6ab6cd553c95baf9f263e1fd853fa4e84eb70277e09c612d83334fc33159f5d217fe754e7573547ffb5bb1afc585f3f11b69ccae0229b57e43fc27cb693a17e6b3308a88c193f7f5a1f71c2d8c07b55ebfc269d35905e9642eb442c5637382f49a9d0ead524b9d669b09d9bed54d59313ba62481ca034c993d4caaaf1670af49577bfa9b3101e98b3b1f64f5a857325fb1d25ecbfa68523f59bdb4d172676ac9dca304cc875217a29992f91746db40ca6c96f))))
(br 203
(br 105
(pk 8 25 0x3bc5eb514b1aefebdbf66bd18bd27cea2d89453ba062098c6a59104f6e3d9dc57a9b23d90dc9867d5396da9350f2e9bc49b58731810dd9a1d7ecae6f1784c6824b53becb9c5f1a043c4d94fc99f45ea41df33f6f617aa79651afa7ddd2d96824f75a77a348ab9c62c6f00a4ca46475cc75d1916b85ddf7ac908bb0fdeecd46adc24a3d57ec536bce5d649bc2dad1756de639c4e7394f7974e3568b31c98d3cb4a2b701d7c218c05655ed6a7dce12455394b23b17884b23a05d96f298de5ac6b90755c3b9f31e11f7b257da631dc6e1c44e49d17e761c73ed37811325549aee5827dcfbb27bcfb836680cfb6609058d67298c04a532716f0080fbf9ce766f992609987d5d3)
(br 112
(pk 8 22 0xb2e40631cb5671608acc2d6b9f8b5114dbe8b62acc4367bcc7732cdb972b3e6798efaa46be884130a6c89318a75c6333acd87fafdacbcc1c03bd8494bcc773996e2d1b3e633ef8eaf6281d3ef35cbf78409c93ad1bedc5964132b5cc52c6969720734314ceb35b8229bef034fa22c263cd59462ce95e0e59fd98e34bc62e38496d3e1bacc11de7e4b9de53ba25c5d99247ed564486c972cd77dd6d24945aa4b818082f7964bed6a9269553c21d731d5e8d313161f3e00f8eb572fa0233018a733ce5dc27124109fde5)
(br 98
(br 171
(pk 6 21 0x1054dce38783fd2f4a2e592f734332644e49f78b32709d263a8b3ea092d7f77da977520cd14454cb1f2cc29c9e094aa8334d1484ede5ba0a4df7196e4cad8ac7522b092766d7ad)
(br 223
(pk 6 21 0xd3cea55fe53109458c055af30ddb410a5b3323744216f1bc7fd53ea969a7c53168eaa529ef1b52f04ba510cc9d5fce2d129ab5a60c4a5df27)
(br 54
(pk 7 26 0x1371d9a0705df80ab5a63fbf65571f01c2dede616683de2b26e3b348453b9076fb52c15d208846e0dcd7ef3f07ef7291085ab59a2f417c680ab47f698ac4207510fed37d72c047e0954ca70e0b6647538a4edaef2694afd7fb251bc76ef59a4faa3e944aa0e164d0dde73e22f767d15e1)
(pk 9 27 0x1ee41b2bf20dab1483f402fa7e2883a1169e1280885763f2906c1682de59d3007eb4da2162f34efc17282c27014bc6967182cb67256382fb8dc3fb1dc9058cc59f1fdbb5a5965d7058dd60ad55b9a7d2da0bc5af8413e16396553c7e19ae8b4041d2e8fe7929106cf4c655b2134f69eb8f763e2956fc4cb3fdfb11b276541c60afc4caba65b212a35fb510fb26dd8fa211f82a94c7cb48a822c41bfcf72e96d93c5b6a6335c59fba92d74b4f32908094ad7343ec1a3e5554f2981b5ab3475bfeb45ea4daa24d04fbf79698fa4ed522927b327c5a19b0e1bb69d43abbd27bf85b3206ce3e970cdf57f499c52f4f4ed83fdcb69b44a636137ebbcb6b50b2d4b60222c1b175ee4bac3de215e34fc10fe0661fdef1b2acacd8e7d5bef1489c2163e128338d511b47ff74c128ea9f63cd1af29eb32a94d9a3aad4b75a2f4d3168188372f59228ea9f05ab96cba129ae452de9f79944e17d9806fe831ed2e16fb9ce1d3fb0e2dcfb1bc5a704970b6881b1c69ae26dd977080d8ccbaed359a0d6ec3c0fc582e0ab58c57de71296640cc58ac4a05c1038d10b55bd91))))
(br 54
(pk 0 0 0x0)
(br 84
(pk 8 21 0xbf2cfd2094c6710afd755a6be32081b29ca31dfdb9974cad3f4f972fd975687637ddaa93468ccb47e2ea9b4c7a450b0bd6a79f7d731f29261380c6986879f71fe5c32836ba9b6ba357ec2615ffdc182f185ad3410263faea5929a4da23f032b808b40ec6970aa9e56b4c5378b5d7964f7dd53c177256859d592bb8f7340cc7bfbfd46ae57efd884145ff281dca0d80ddcbf60a2e8d1f7bbc53f04d70360993e725cb5a34deda28d2a8acfc378b0af28137d5ca0e30a6b3045ad156b694a7c7a06d7cd136059fe2c347fe9f41cfdda9974f0b224c9cb0b534d95cb305e547f9ee5d50f1983352ad36748505ab7340895efe33724cdbbe30eabf84fae3ea2e52996bbc5549a56a289)
(pk 9 31 0x19da606c54f216d10f614feb915e6b91f85b6a2f4d77d036d3dd1aea9e370fe96619b34f288a56cd5b9de0b75d53d7f2fe962b5aadeb44bf7aec14b0f7136874fafe9397fd379ad45859fbd6adaa53774c56254982f42cdec58d16a1fd53d36fbdeb766a4ec822eead532a524a7ca608b14b566f381d53c93b2b78279b4ccb66b27a9411628fc1766fdaa32c2f595a874a644cde1790c13cf0985675c73d32feb4658fc17e9a31a09839cbc61e45efc731f292cbb9b66afcfb9deaafdaec157f592a7f5c2f79b2be82a5cc2ca4b31f094145b34b40a3f27594aca508baecaa53dfbcd7cd3346e4f91779b6ce29952b37439a6ef3a84a6bdfc9649efeb4d3b24bb97aa590dd856a1d37ae46f16ca5382038b57230f59652cc16ac98521de12759297ef0bdbc1527036cd0925f0473411b8f3dba617bea897764131a2db16a54fa4c97db1ac8992326cc99495c86cdd994f8de56e72e413249f554939676b08132297ec7e089))))))
(br 217
(br 112
(pk 8 23 0x7318ae2df45416c881f78c7cecd499134babc2203ea98c54b73e6702d03e383323ef01fe8a98e243e9083c980f3e8c45ecebd8d7ef09b90b46f16e338b553e66621d7f0303e105719de7f7d59e29f416bbcaf8ed55984a7d6e2e36970831d94bb4421263024959b5416b23ce554f807e9c94422749893fa0e05a5c2202a52488dae66b78b54936c78a292b94155cbf604cb9120e63c517b3a1662e9e639682f5557cc600f6621630622ac6e3abdf70263df39185aaf32d188081dfb4b31c377ed364b33ae41b95f301829e4f2bb1c1ff1adaad15fbc5927955ea515ddea4124a895281d36c5650dc5eceabc4e6331e756ec557cb82f970398ca97cdbf773949698c5feff33eaa80c5e42033fd9)
(br 82
(pk 0 0 0x0)
(br 101
(pk 7 20 0xa51d06babffa2f06ea4c7024b05e3109b70a5dae6ee99a60b5a95968ad782f34778b0189c0e97291080b4d9a55635b674ba42304a1dd7d32e427e9cc5657b4f18de1de9811919702266da8bad)
(br 98
(pk 8 29 0x2ed8d8bf56606cd6b88db6076d2b94975844b545a974f88413a579c56b324c28b3fa425731dc8b52e14ce44c2232d094ffde0afd5caf816fec5645076d7bc58076362ad404ce370e45853e7134f98a64e0744e982ecf36a55fa7dad30ae714d7c7069fb76075d16d495bfb5b88c5ded48aad6b96c75528b07f69014caccae53292f88458783118bce25a03b34332a94ab3ad2962df96a5df3a4d84460701fe96ca9b45e06d3c9d617d2f9555a3f8874c1b81d84ad2a2363367b3f37b17f8a623ebfcb40c71afc8bde77aa934c74a8da6584e2d36f3e82c17de673eafa4e291bb347f79a5cbb64b22b854fb9788cc70a5b2d094ff04dbb278de2d991615071582f1df3075177e27c755f77b68acdf8cd7450aaab097f7263818d)
(pk 8 27 0x1f26f1dc6ae97cbf693ab47aef52916cb14cd2f4f809ccf658724a3117a7d8a460b52550380819df746d938bc4fb83b4518dbb0e9f011788fe82cb556e6bd8b20a5bfa1b9bcae087fabe09162f24f1a7dde60718f6d72108d836a96ea655016ce6f12b510b0e8c74c39fe8b58ddec9379ef765df9a4c0ed32de12dc06b293facd68b15e67dd716926ae2fbd9d3e3dbea9024af27b47b7d5f3eed70e8381dfa03ed16c9c06423685892be324ed52f2ee19eca654a5b274fb89d8c422d2a9c5e7a61773c5fe9ee065b118879c776bbf6db668b5e604d724f1a992f885a79554a02de1dbe9f70ae8a2b72d8776ac69f10b54be0c47a07462550102637c7)))))
(br 96
(pk 0 0 0x0)
(br 224
(br 105
(pk 8 24 0x9912138b54a7129b564d7230f2e93f8710fd0c3df7c656b785a066f1ddfb499736a1b8f6efad08775e6d702638fa113eb1c1ad58cdfce2d568046e9331f5de784c212da0b7e8104932c6059ab77b21b8d15e09c3b8ec66f4ffe76692d27115ecbce714bce116ea4c7b5b6b824ba6f61ec966e90e20cb493f9867c616bbd5ad7c22c57d680e501149dde1283091096a2d3b05e88dea3e64ed04cf9279493095294bb53e0b5b73984182ce4664c70263bd99ab773a8d871946e8fb3526080695fde1be13bc843f8c564c2afdaf95683fc39a82b539c75e601fb905c4c97dce3aa4110e504e3148b4056a554cab4af5a96c4b2a3663c101356e36fd3)
(pk 8 20 0x3170bbfe897727efd858ecd70b70bbd9249c67331c18a433124998ef71a05f254c3621e230381233fa0bc61684c995f8b943b62b7477a94684e0e3701c0fcce4a32c663b99988d85989927ef357811133cc11633fa35725cace4c2493ca0344e3b833798b058f7e79a018bcfcb619b25ae2365033e1f827e819876f24e348d1b80eccc7fb20b72a7cdec739996b759822c8a5c219aca4e5b26ef3bcfe52c3926e2f34684224e5824989e4149e7cb977bcc24a4e2ca044ccf948b4f4f7f3ed))
(pk 8 21 0x15e237b77dcabd6e4939e331dfc2d2f1de33add8f1c2d1bafe2c7b5c89404cf7aa3190af8be11e3c6972c59f31e085745d8a1696e8be34f8080e6470a310a51b24e3f38ee542aaf04657eaa95e57d2b24b701f5cb3af7d150222fbd1b17f7788cabcedd6b855b30705ebdf08676baee8d9c57f4f822772e47f0b0455ede39d6784f6b255fc5b6fd53f27c63827aa032f80d9b75720278c1b95f3018588566d53784eaf2365de63f1fc45d485a82fa3f10afd91926a79ffd412f89)))))))
(br 171
(br 133
(br 101
(pk 8 29 0xe19bfeafc0eb206d2406fc882ff610e968d36d7a87afe5961828f4cd3f1279cd337b9db6b528a7d9a61abccb6375e13753f62412a4130dc38f2fd148f61117acf68883a2c7e61a7fafd9b760af34de8f30eb4638eb082aa9b4de1fd69860a0c0773b3562612887ac584cb1f829622cdb64de3de98567a2a03cfeb9ce6dc76bb0abc079f463460074cad642b659bd622fe02c2d3dd3f2928b1dae6c3c7e0cb31a1863fb2026f5d2d746bf6cd426514796ca769e99f059b)
(br 111
(pk 9 28 0x16cf28abb63b8fb1f7dd91b92527e1f8396c3f6187e0fe827b53e8b412edaace858196d6e4b2681e6d46fd8c9e7f9a5bd69e2e3e9f9f6dd464b71f7ec7693c3feb23cc8a87915fb37875c7ebdb6c55f992531f74f5d86ba37a7e39a7a29549b7fbac16dd087c97ecce1141b343b5e3e838c46695dfcc80c5333a48fa0edf8ec67034dcc9a7aff5cdf03613cdd5d6c3133a7bbc766fa4c1f6f407d607ccec9db24c33abc2669e495226955d66fab5ba4546c2d463380da9190cbcd5b95f47041d8ec7ed176a67d4de9e61b5543dd663baf6cfa0d055e7da366858b1fa536da0e48756499a7e1d2a81f5cbf30c0d46c96b858fd5c70d1175b35aec6b11fa4986a1e078f73af8bbbf2aa1a452dadd117ca131147ee19eecea7fa132aadc7663faecd03bf6e737bacfa327a3e9555e7cdb8ee57bdc8ded98c8a7663b79f6228f56ebb15189113deedd603a316e6f569f8b5a8f406b54a65f6db7cb140e84ca2c701d8e771ee6947043bfd95)
(br 116
(pk 7 22 0x2bfeb148a5f0f273c467db4fa14b559caf4d3d9ce966163cd9ceae739e8e1ac47aa4c7d6e9fe639b045110ac1b30c8a0b7e368b6aa87b7932e4b1e77e48b39c3b1056115b256b9a222f725828eac937b34a9c3639158c22dbf3f5822dfe4d6a94cf75f851efc7662f227d3c95cdfc34ff25b259a0a9b15d7)
(pk 9 27 0x104a47e08b4c0a556ab71bec4d7a31845ace05150462269a09599a3deb8382b04088f2aaa6ead4aa3f011d81d3405d73d0af587a3f05619b0a87a568bc30359d32c7a3f6995e673240eb11de870b6dc3d6b842a2c7bb0cb50f8ddd321c17a9e19c1984cb3de2204f538f34c7a288ea7c09a22163f9b067d715708aac4d79381b2da901b5d371a03c499f29a6470d26e668c47693abc0d1bce3dfac4106d324d19d60e9e7478aa3a9b0bf4639a64683d1584075d6a8f29874562fec729d7236dc9f5b01b847bb5f9cd761fd01eb48d03e6cfa8d034d3d779121cd735f1dbc03fd0b63b1518822b53e986571d15a6c2bf66d1f97d5ac20a1bcf2b56395cd0aa6fac61b0c135d8ad3038acaaeb462bfa0ad4176edd37915cf5f8c59c2d5e62fd1596d5ab73143aaa0b08b5c3d05fecef531e59ad705f91579ef4c2a8ebf6af66b0da8a5859ab54fb5d5a7b071242cb69b3da7d9a076be32296a16ae0b610358e879c33863d99035864db343ac7228fd6e61f596a3c98a43c786bfddb8d125035099f22b16eb10ead4f97d81efa4c85736ad10e9f7d57934ae455ae9e0c1d0a31d4d3e6195c2c8a4d824d85b540562c62b416fbf))))
(br 140
(br 124
(pk 6 19 0x4378d7efa6337aceb964ac3f2323c2b861e55504d7732bc55253e906c832cd7a63512cd98e68a57ae89f5547b1a87816bd34f6cc7fb28e5)
(br 115
(pk 7 21 0xb8fcec522afcb392c73ff8ac51afd9a92da7385ca1cf2f25197572415bb9cc9673acef17b97efdfc8bbe51dbc5f57e9a02fd06af195359a575cb4c576c2ab6156315afd95b477641ed7fca3be7499bc57851dd9611bcf9b2b54f95efc3b7781e3ccac2cd491cd9408aca2ae476bfff96476b92a6748a73dca897e455f5d)
(pk 9 28 0x15194ee8da214f243f10e7b83525662331f662932ccd3f4f5f1dd601e3da80e311a7e3b084f4cb4d26ce80d18d3ebf2fd0b137c9f937ecd9a663819256a07b159d70c0ff3f57a31fafd994be451c8a4ecc5fa1e659b13831fbd4cd221c27491557c787d19b3a51afa36339ee4b66ad5a2c67eda4559b5dcc5a96d855effb3a06d71d2076575a3d3614ba0f38dc35782bfe535fcc95f1332eaccc69270e4d368f09cc718dc82ad762bfe657b1dea67e0f38e4665b51ffc70a09fd663cd93e01d765c7f4c7725725ed8f43bf741d2aeb6bfd159ae1446da3d6687e8dc65d054bada4d15a3692a1f1f64732bf2849e188d9fd788d267b462734698ec2c60e9530175bfe17e8e73fbfc70fea91ae7eb33da8dd1f7edc957faf98eb2caaf71f6d2fda8a35fcd2993f658f1f72dc9a6a35937b6bf6b517dcc1873a31dc8ab5055ca3d3743c7a5d550ef3d6387abe3f00d487fabdae03d331fac5f8d3fe3d01a3a1fe11548c06eb9dfa9e61c7156bdb66106018d662a6b257e5fa9fe45bf)))
(br 154
(br 86
(pk 8 24 0xbe889663a7dfbd1a24e130f58bf463dc6c3aa65defba7c1317d6f93f4e759b99f766b0b18f73a292fb6d37e50575f4fb359d3d293ba77f390da648ded5b9653e53f73c3f08b074ffd19488c8ab5669f4a8f4ffa35fb6688dc39b28ca5ecffdb89ffa391056325a87a657ff395cde047c96f64ae0a9b23646bf08bf7523a8b10e930113cfbd2577fccb2f81a73ddc7dedca9f57f49075cc7739f3a052b0745805bcdd59da66df9b41514bf2c8efc8170a8e083afd50f12609cd471e324dec2614903ce6b3ef46d9d01e199cc0807960afdd7e456756a9b0cc4e0b3d2c8439e97fa7abd9a7baff0bb702cac112769d65de6d321d03d842b62b3dbd3)
(pk 9 25 0x615cafe77839a63a9f3780f9c49521397f0eabc9fb924c13087459c361ffb3400e99f54bd213bf60b7f28bccd3ecd56cd9057f9556ad34b08985959f6c419d99355bb60ce3c749201c932c673ae34b97dca8545bf6249cf29f51e73650a24ed05d0f0f30482c94b327345b954936bff17fccd78d3c9055c85919b4e637d8bbeb4e4ad58c47750144ffa77e9ede3265ce5ffd684c751de8c1d1ea6456ca9329414d828b7821613b92866a329699bacb097f72bcb03bf505540afabe7d51d68fc65b1698afef1dd1a196afd2fe0c1d524dd6a8cc3caf3ee49e1ed2dc147a06ca3f01a96d2357c77856d82ad452096a2dbcaf3876ae769e69df1f64e1bfe826f2b94909ed2cfbcfa820c06b1478095a7c138a595ff55492bcfaaaebb713eaa178c5995964b09964067a19dfc2baf3741edba65983998b3783ba62bcfa3d651402b12b948a567aa8ff4f832513c1fdc297fc330f4875ca7da784efbf0cb3051b2655cfbe9ed9666f159ee15dfd6536cdadbf))
(br 203
(br 115
(pk 8 19 0x3bc1b934cd7b6caa49bee5cadb6efc5101b01b5b993bd5527642cf7837b45b9f638e64c8b4f986da6df7e317e2d8fe201975de676d57f99348ecb3db36f696e3acfe7330c7db9346cb36db7cba516dd902f39340ec6593cbdd5fe64bfd536cafb53eb0f335729264bfe932bb6d3ec7c5b036272febfd2663f460b17f51f30cb3c7cb917327d7b18fcb0549f282ca1fcf77145aafa3b5cc99f7c461b6db53eef0ec2e31a9ff4f175ca49511414993b16a762c276d3498663abd5c2eb0c937e738f)
(br 109
(pk 8 25 0x6b8ae4ed9ebc6744584ae5a927b2c25bc4456270acb36ec2b649cb25d6d4bd6621db7ba434f97b3233b0b68933edbc65e55eb996728152ebf6dd3764f6edacb6724e581db52e93366dc331eb6b78a56724d64a78649e3cb14cb54f69324a0ae739d4c59af73ad74cc8a2ea92b95e9315866b2c93789c9929c7f78576494a7c2745c13ec993ae6187f96592529f3c889d6b9d18c923a6f73866dacc59d5dd7fa7e8c992645d53de290ff09ece98663e934784e453a8bb636f4998db6bf15520a82ccd90a6d67c538f51d68274d)
(pk 8 25 0x24a8c76a1e5d4d95d3e99290c90ff6aa5eb6b6d3e3265ecc947cb2d1f23d25b0f013b331b991fd6e7fa03ffea7c3ac66f31b9a878872b9754db9f403ff4ffa97afd81c14deb966a3edcbb2731bdb291e49b6c067530c43acda1c2add10f10eb3c28d02e50cd7214953d2cf2452b31572dec5364ed0c3d72a357a35a1d276d04c21d2f48b8135fef4866e594abc3f3ac79ced559b6b9fdef0a9f4c35b16f198c1daad7378b3a4a6db21d5b661a64ac47fd0537ac90f1455c0b665ff461f9b654ae93b55bab33db34ba0bf74fd698aa3ebb5a8759d71f01cfc1fe1ec98eeaf6153135fb2ae43d72c29736219e7c57837662b24d64a4667a4338f39fd0a3f57e933795ca59aceab5b73627)))
(br 217
(br 112
(pk 7 20 0xb92aca790b7fefe1d6bc92acd64cb5e80ea2264f3ce4f9f73cb1b9e130d1f27cf23bb9c99897e26492f2797225bee63eb9bf8eeffb9f53cc9eb0ae692fe07253edaf330a793c1b2900ca83bb253167dd169f2bc872ff8db4cb3578104eb203db86727cc91114fef380fac65d355478aac975a660816e709ff4057f1c27ecceab725badba4cf3b19ce31)
(br 82
(pk 0 0 0x0)
(br 98
(pk 9 23 0x3cb14531d01c9dd67b34fca7787f8132a83a13d996604c2c78f2cd7c69f8e466d816ecaa7b59b0b1fe4b35ddf8ef1d51b4fb5566db45d26b20afd5b9f6e92e92b3d8291a110951b4fcc8152c73ddd7c6f036c7cbf16f868a2c1338e3a2d8afd92caa0715828ba550779ca98f9275f9540e2b8f0adbc13e6baed4fabf6539d147732aab5c97720b3beeeb525b34015f8ef9b32455fd6e5a8ea7cbe8f3f607b92dd8e540617e277964b734fc73b992b94c69b92fffb91b37926a77e055f2fdde63eebee0e4ccfae8140d73f406c45ccce64761294c969f3ef66d1012b9376e09ce597382fc3cf6ca9f9905a59b6158bd7287a282dbdd655c6155981c562dcf283f4aac2ca027d5f63d31330572175677269ebb0e5153346fd7164ced9ae961f4ac2e65de570af55b6d34792ca41d2a2929c322d7a14f5fee7d6ba87e3ad)
(pk 8 21 0x3bc0d3e022ef394b0a3c922335461cc9dfb4bf8135d484381d4d3e0b4169e49f524fac31b8eddf56c8a0daa5f0535e3543d9afd845f9e088de701fd164c916d40ea87f3aa8c38f209edf4aad311e10ed771c02e3e10ea8797d1eb9657ec4b825d56c625dc0afa3aa7498f85adc29efdbfe9964ed878b859f7c3d18cc9f5de8a2bb78eac975ab6ec31c75fb6331c2cc866573c3caa7503877d60a39b335a7d64f4442e132b475fb888bafeb18a7ee8a3efdf4c07ca3edb9e82cfb331a16b5e9d815aff41d5f46cae5b11b1d4535f1b4c17f76de4d9))))
(br 96
(pk 0 0 0x0)
(br 186
(pk 0 0 0x0)
(br 252
(pk 7 23 0x9268bbe71d9d1f94de475015caeea32a1d57986b339b2fd4d99419de432a2809250bd5ff792eb5ca8ba8ba6d5434d140d865ce45d7746ef29b29c625182c79cf765f2312a9a56a5deaa7c565146d375a3bc3a8b68a2b6baccb3e3de5c3594ff4db28b03a917d2ef39eec2bf7b0cc9f64a8759fe9b2a9cd5f8c29e4d)
(br 115
(pk 7 21 0x329e3f4098ef9d92ca63b0df28c4e75d2645953ba9132e59b6659c564d00d1d81ab546cd991dea31dab4ab364cadb5599f52456ca1615c669b21556ae4560a30f2974bffb00e0eca8e97415cee196aa37384e9f011d51fe17ab339aab36f2f11e5949a4514f)
(pk 9 28 0x59ef5794c0c929961e730d9261d56ea4e2ce9fa65dbe62277e308aa7ee0eb43d8987afe8c6b6bb1dc96dab27bba4b2fb8c75a9c4d66ed5e3a8d2670bad8fe9a6f69ffe1e22bc3febee61f3a87bd2c934d6d3fc7739ebc966f3ef5bfe047ed84f692aa30eb45300e3b966974fa16377f7bc0effabc96553db1a4ecd50f2e8bbfac32dc7899b25796ed3cf7f51e07c73240a7f954b35ad57ecadbb37bffae635da3f28543ef278e2989ff496e73e81b6a7e644ffd739e4bf8a9b728c36779f7ad32dd4fab4999793ecc8756e49548b669e5ce833fd87e066d32f4c63fd11a879556d90f27d6771ca55a8c5cf8c65fa926bc78fabff3b9964b7287bfb1924e629e04e49fa8fb9a32310df287d3c775a3e6cc75fc7573b3a529f27cd3cb56692d3e8888cb3937628c995d66bee49b0ecb0db9e1eb651b37188ba659d72aca29264b3e1e543a5b04593c3bbb83b1d36833491711fd0ac6c09caa7feed11596ac28a49bbcd75999259673c3eff2d98515944b231f751e4917278af3128f1a6f1cd54caeda659139155ed4f29aeee19d4ddcede45dacb5ef24547b28eae1d693458af03c75f))))))))))
(br 116
(br 133
(br 201
(pk 9 28 0xd9c0f86c9fa3d969159a7d16fd984a807cc023d950e9155d7e4f8fd1aef0ca3c42c2022ab739c1db50532259fe87bae3bc58ae54b7e45ba7c32f3055897c0818931e8d0e915363ff59849b61e52347acaeb00c5b95f66c14db5ab719b376a49c59d67f0cfe607d95f2d716a5df47644f0959ae16fadb61c92cae71976b343ed9cca76d51515d7c89949360c068197d8fe04c89a3caf260fd5daeca93226d9c1f158d35d95f47a2a29c7864cf64450845aa2e7dafd80953c86cda5656daaa6795f25f27f9fb1c2bcfd6e3bf46d3bae59f1a39a541d0a59bf05abe973eed36d6afc07e88095e7639cb72876a413c291b92659fd718e4b68b245ace96766afc8db23a0a2b3755898564bca2a571673b86ad668b4c7c158e169585baef95fbd994289ffd21b57a31f034add69f7ecc70a57669fbbf9b39c55f536d75f9ec5784339de15fb3d9fc322da3faf051585a3584279258e1e735364c8be8a7b05bf17d860f35e510b67585d7ce66e4f9e3)
(pk 8 26 0x75ac99a0c3fc981e570ec08a73ef3089e5d13ad7c991632a74ddc99fa29a489d3b4f3033ecd530ca98eefb12675c6ba74853ce25a11f0cb2853c8bb69321906d771452d6a5331cb4be03bf83bc1e071acb65a2ad051fc04ae214fb09eca7af5e650a795e2d992fd86d74d2c94c5a5f8b665d69f1d6c6069f61e531d78b22d22e7b01ca5f5ba596e563112ed75737945f526630f88b6263939b64b24a84f284bca0d8ef9903efec398e7c2b4a8ddf4c795b4cb6204157b06614d00ccf6401baaeb3781b49565b56eefb31abd3f8e3d18f8c3ec22aca84d87268ca90ec58cc8cafe639f6ab0e01d127d5c9988997f607cec9))
(br 105
(pk 8 21 0x3dfcac52724e320654ac87d8d26b911709725a6303d701a4e347cee83fce216107627c764dab6c29779df27b54ff3969dd527f3407646f49ca6dc8d22e33cc3ab24764513dd203e5768aca9468a664dec90880c0ee3f79680d8c8a9f619314813a674f2d53fd6e61f78c93a0ced8b40cfbc6b36c4599afa93596346af98cc7ef49c63ef4509cf9b7318458a3278bb2d775c785730c76329f7d758b4d5c622f78cdb3ae16b55aef97d49e165053baaed56549df5b3ac81fb11dc78f6d75fad1df857219b796d853d26ef1bf96cc40f74eb2147bed68b4111f43ebc81b1b9cfbfcb29ab8429ecd527d3751475648b5e64949a876b81)
(br 203
(br 157
(pk 6 17 0xb38455ce35f82dc615aa4daf2e70a6cc79a30f2b5cdd05ecc94c5abf6b806ff6a82f788ac327718c369444ccfe9f6b4b173)
(br 91
(pk 9 31 0xe716948e3e0e9fa4c6415922d19c09866f39c5afd6293595d2f0f62b288aa23f1499d3fc74996f0ec6e63e97177fb3659d724ee5920b4d96bafbc191ce322c75649bc5aeb66a5ca6dc1d24eb9d75fb14f730c7ef6259f5156456974d85dee4cfae368dee67bebbd852f67661804cc3e1dfb35aa14d4476197590d9c532bf9bb3e3225661b6dab96b421e33b44de5c9ae49dbda97161faa2484f1bd72e1bdafed158acad774c934c9864416e43b2bbad6276b3e0cbf6a436f399d7e12afe61ac456d5f3033329b228ea05b2c916bade6976e85eb74d986eb629cfe6b2673877e16915929f5feb963aa7e7f345b40ea7c58fd49bc3afece6b9056dbac1e39fbccb16b242dae1b9cc0dc5996d71f9eeeb5bafcbd94ef738d7ef454cb242d53fa2645779a2eeb6cd72d14a266b9898eeb473cce699bab8437cba4cf6da73818d)
(pk 8 22 0x15bae13ac5485fce0cd96ce739583a8d2dfab90a732b20add31f64f16b68ea2646496da2d4fb2ab548ac8ab903c599a99779748a0a03cadaeb961971ed6a73fed6eb245055cab853ef66975859572eb0263b299306702252cb65facd50f4624b37bade60ab90225a9e1f7b9c2102179898f6aef22778336c28317ec457dba74f08a0a2cf749c96695af9bad722b2e90ac77175a31f055c8acf65175e118e5f6e0b3d9bdd65dd325e93934b42f19c99162db27f)))
(pk 9 26 0x6f2ba7cb92ba5c89a4c25ef2346f7d23ed137aced7bdaa932b734933b03dd1deaf1e31fcca649477b66e9d422d6be58e787fd522285d908d73d64d02f18288d66f33ee5e4a7d92ce4c4bca938082d493584b53fc4b9495c0ce702ad6da7e646f38a743bb6a7c960b52ad2b477596f45ce72c9df8f7566d5014539c63e7178f61ba4fef49a5cfa051ecad23bf74efe765615c929f65272d3869ba781416f6b359668858e2d46be8f496a74a6db759357c0a48475e27bfab9668286e6f2ef94525a7d8fd7085720a6e818b029d407d99ce3a818dc770eedead2ced9345ac575db814efda5702836871d4ef93134573e77a7d131f5376c17f0cbbae6bd98d36459edea82d1de38f3ac274185bcc06ae936882569ef1a6c869572271e47b88f63b31f6f39ed4b7d5dd3f82bf305a97d6bb146ef7d959893ca60c79c34b758fbd7cd527df4a51533e91a53a032ffef1d8840db476ce1cff18bceb329b1c771d48db36e7d73acb2a680cd7535b7f))))
(br 111
(br 181
(br 157
(pk 5 10 0xcac693abc33924fe2a2ddde1d03d5c58ae3385e1c9bf9067f4af5d)
(br 197
(pk 5 15 0x5719a58709d260a84ff433b131e97c9bf52c4eb44661d5cf95d075f22d27)
(br 164
(pk 8 23 0x24adc270ffd51b1887034c38bcbfae5b9c89bd5a231ea3751a2605fde97a13b287d742f162c4c3e5d039fcf515bf553cd3c2d46c64cec3cb47c46c39bf86cd32705b8eae859873eae924e27e1f1748710f2fb54d2589c88b87c9c7a2e1fb41300e0985b0e236ce21e21d279324c17a7bd4076f30fbd15f934f6d7ddba5d30f5a4501cfe3d570662a6d03f8735dea7f0735d872f35dbc4607c5eba7c8b175bd568eeeb229547aae67)
(pk 9 30 0x462db09ebf874b6eb5fb3a15c652f0d6ab70a92f4aaa6b81d6849c68a1bcfdaf362bae857e95ed711afde621d4afa3d034d2426921d6d0bd746f2a37fdc57831fda62a6fb1ed8662ed8fc9f45eeb26f86553eeb914a33f8df2eaf2496fe7eec417f70ffa6698bc8cb16d915eaa3af2bc0e455a95c437cb7d3967a2344c3dbf3b95afa3ea98ed53c1dd30bfee589182f5ea0c4111e81c1a5e9f72a7b78a9e7d06bb943ee07f38ebf11b6c3a198a8f4ba986c3f87c3f83e11177e8a2fb827de7cb4809e301e99f71d7699cef10ed71e57e391187afe6f1f20b6f1fd46c66728d4df71c2a99da40f81a8df2a1e6ffbaa780db5b68d9bedd1fd8c8982dbc7515436939c570f0533afa9ebae2d2aab4ba97b8707f0f4bad2ca2d0cf4bde5746c198ab2874ba5758b0e763495c5bf70d37f6d00e5f74033499dbe8d80c4f3bfee93b0eb878f9628aa8f1dd65b6692d6ab71092f8da6651d4c36dac3cbd38f38530fe92db21b4c3607fee3b187975272b86707de7161e4c07f0615e59742c0999cd2c6b10cdbd2ff23e08752bd21384f3381ab1496df7a3fc44d173e8131fc42c657fb9954da67149d7fd5))))
(br 186
(br 143
(pk 8 20 0x766d20d9b3ac6231f98c58e95d368681fb126c187e16bad11118ff1d7c86cb87e49d8d662cd2971d8ad36da5fd7077b715a7fabc1105a8a22b54d856314352eceb7a960b6f5329737b4ab16d1ae77b70ce82b52a3b0ef190d9bcd03b3897bad7f8efa15e53e83c0e2aaf0be2d2edbcb0bdf4c62d4a823b2b996068e926152e1e0ca5530be4e4dd8877943bc9d709b367135efc0d9a27fa81dcbef461c5cdb687e668edd6b72f076097e3bc60a7d29041ce20358eef0363759eee3e65fd31c76bfd7fa8deabf352749add0d7fc469679fdc889b77aef16a5c3fb764a6c274988f5dea0c59930d7d6757cf364ed19643b43add8d2605b257f6757de6697de4e6d970cc9381d9b8f8d7f51d8dcafcbf9)
(br 169
(pk 5 14 0xf509fea213d4563a5fe1a975681dc7fa57850ef18fb8e547df564b0e098f36d7)
(br 115
(pk 8 24 0x145b61ef93e57fdd5b98ff42df1d5af72a3b061364c7fa53e8ec140f2ff87177bcad16dd9937a3a09c658c0fa48993b24fbd7c8840f09ec61dfd0c81dc7c3724b481f639701b0c07ea2b65e1be99beac6b7150e8c3bf7515fd90d0a09fb3a461fdc5a4ca7407fbc757ed3293264182bee7dcb48c6df1cc75b9c3f928b37d25bbd594fa3a3fb1b34c70a4c8baf01d515aae9862a3bff8142bf5435bd648b432f91dab52c6903d2424f131d54c15fb8fdd6bd7fa7b40a22eb55d3ef0d269f713c993b03492060b2d4b986d3b3)
(pk 8 21 0x10d7596ed757a643e16a98b17584f72fee55ea4ce48bfe1b7f1c363156b87c333b0bb4a84d262d29b96c95705bbaeb5b88da6f91e9f72a09d741926062d1db5dcb2bd4ecc2e818b6d4bb4dea49e356ef4af35df7d5264b4ff0ec9632ebc1df5144ad262c163b2ecb876fba5f4c668bdb51505d6870d91f5168755afbcde503c073617943a77ed46d2703c21e5c775b71fc3bc6f324c4381ec3a4e97698cc16ae6932d88ef0358734b27ac4cf5ab3618c357ad4550d1862a30c0c9d22e07ec44eb490db329bee0ee769903de80f25afde673e4c366b5c2d8c43c335cc3bf9240fd503a9903ec49b24d35bdda6f75c49c5a4ce2bf5d36a65a5f73d3873bd0d3f853fa92318bc3e2af93b066deb75131bd49d26bfc42ebef5719))))
(br 140
(pk 8 35 0xaf3bc771f03e0a4e6f6683ebf6d01bfb7581ccb9d0cd623f598188c415d0efbc188c8adb3a0ae0b3aef5796e6427afe7131fe99a939f98f7e2c6582aa2089d271b8412ee38bbceaf167109ebf98f7eeb259140e55970bbf48fceeb815cb8b499682f65674277d0dc0f051f8a1f9945d695a56c7f991e4345f048470d2738a08b06e464b6b9548a0cfeab7191ebf8a7f526061ba34adbfd95068cda82cba63d)
(br 154
(pk 9 30 0x1fc2d8cbabf69b3546ad065cb7a4275894c5f24dfda697209138f124c74ed92832b54cf79f5f724f38278b54f0655c51c9265f41fdae793a5eb743372c7ab11f9044e7d5f36c7a5cfb3641c969b19df5a235ba2a4daa3245c6829bbc33b45de71763e0ac482ae0736e32ccfd5aa311b4c1977a08b3bd1e165173acc170653cefc90fed30cacc552eb2608baa20b8fd3c21dceb3971149245c2785a8d93c9ac94cb9ec4cb3f31e82d7cc98d04c1f9e504060d30ebf16cd05e9a8cc90bfa6485935f7ee0e8315d233ac4838a8f0336fd3bcf47e972f85ae83acaa320d9a5cbe8f23feb1c625f85d6b220c80f05d6af5fcef492674f3adbabe9057cdb93cda9a19c837eaa7d016de09df6aad11a296606d46f309c332ba64ba5bc0e0689209a5c7b62614fbdaba658b68852e5d7d0609ec74c8647ec39f63db48b1a7731804cfe9b062078f5988add5898c88b5a47af88bce060cd1b4c47aec126d0634036be19b1907681d626d3f264651ec5fa3df9)
(pk 9 29 0x2daf941bbc46f90261d6300dd6053cad5aac7040c7bd94ec6a839392fc7c168b17e2e0ad40c7bf688f5d3e835be29052ede6d5700f6b850736f987d66955670497ef3b4d8224125ebdf51164a4d36b35d1778f88276421984f175f05271fca6f48a517de77eb9dec315f059b6e9b1c7e090819f7daed208dc9201c4f627799a3f85d7b78baafd52cc2cb3da32169b6bc09b75663b49954affa71f073be5d9d10b34fc0a30cbf17057f589907140bf40b366dcd327546266f2bc6e198fdae0b212646419b179e30f87f3d017bec0c89a4e57168130385bcd7c725dadd09cdb2e6d1d817ea6f96b12f85a0c07e661cfc0f7cc698d3229d29df624bb7906ccaac3d69de0b823f7c81e061b97f4c63c14dbeecd397f44663a5c7f5fc42553bfe97daa7e3bf1dae4b6a97c422c14383c1ada3395aa628d7a3149cbe831e6397f19f302f18be342f06fa60771f47a0e5a3)))))
(br 101
(br 186
(br 124
(pk 6 20 0xf7de80cb4deddd3fc9d213c28184f016a79757ed3fcc3ddfd4a269c449b01cac0da7c331528a221f2fe313ee51cd18cb43a5a7828fd85fb189afc0f5e08b14fddaa1aeb)
(br 158
(pk 4 6 0xd37d0109c0c2c70c9b069715d3f5)
(br 41
(pk 8 24 0x1c94853628b5c1718a73e109f95fa64d83044ce8627a9a67ae0eb914ae90dc2588a38fe93304f56ba69bdb33438775c1537ea69045f418837338438714c1c9b3f226cd022da0cf54d01ae8badb05849bb33d43a2ba78e1693562d321a2d8dae2bf70deb4d938fde5d40d9d72c5d820364afebf4b8753e3b2bd4a082ed5d6cd24fa80d7f10a582c76b9249cf1904a8c72969a0eeae61a6bae5274f81dd6dafac21482d3168aa9417aff7b251e966a6f1dead71274cda5a0b413d75c19ae638b58afe9964bc3dff6f4f5d3045d60ec109fde05faa920952fda70d0188e97584e7f42ec16315fb8bd)
(pk 8 24 0x8259b4c3faf610bc70623bafa85b0997759c32c5e30098f746e46d669f0a79438310dd368275c34b1f552b751758e9a698f701cd82faa224d7ff5c1d6b9749288a6c2f0e2ced7268a62d16072e8bb0407b335f4f7a3161a4d16b1fdcd72a3985b1a09052cc7a62a63699a22c1175bea0fa8b1fa821bae61a7d415a8f29a21b05a6d7fb8a42c2dd72264be99d70d0ee6453493d464794c96a314457eb543489badbd57a7ff79bb042d6bbacd3ded988269dedfc63ef4579471cb50d5d259c1153bed4d7f564ff8b8d78d4129bee9b0313cdeabd3413a5ca62ad37dcbaabfc3cc9e2d3dd9affb7427934c7d6c56eaa9e4682acce6d763417dc08bd))))
(br 236
(pk 8 20 0x4346c6659af5e089465eb50a65edeab5f7168b35c310190dfbabf080ec66b9e55407f4fa7dad5d05a2d34d70b26a48a6c6e693ae750cb2795b8c2dd6af4ce9d60f1c960b9f01866734f877e9ea9a7254573806ad55fb9ae5b1085b1ab4faa5f5177adbd0597545176c7bcef1c5df8e992d3e9d75b1f9bec5b58b9cf64b4bb5c0ce9e2c03fbd683f0793853d737b0e4bd312e7c2b75d4d6a3debd1892f182c37ebe351a6df7d477e3ad55afab101f3a64965a0fc3ead8f0b5cd91)
(pk 9 24 0xef437ee6b83c73d492325d4fb875fb5e6bcf98e1d8356a6e64f57d059cd2f5de9f0366b5cbb8e88a6cc7fbf0c58e3bee9f7798f8d54009d47303efbfd629f2bfd51406a32c576311cc2d345d22da92756aff018f1c3f5086b58d6a1eea69252fd18719a7d1e2ceffb8a6f558cb9626e63981827faba17a8d8e3100607e84e88b3afba5ccb2ea6dfc7a83038751edac621a2feefad335c0eb4a30bc7e0e312fed552b4f0e1d524af2b67d4a215d0bfa7cf25fd3f5a70d2587d708407ad3f0fe6c6bb75de9fa33da6d9a0df473ac5fffaba3d47e792583126cbcde8f61167dcb4ef2ff0f20c188bc4ccef6932cf7cb588af3c88432490bc39ebb4defa25aeea781f0754c535d39ebc0c54d303f526cb59a7d8fb53d4f59b6dcebee557912a79ba9bc1774e33d8313ee0e03b08322abc3f0b6dfa7dd771cd33d41935624d978061d5dfac718ec3c07f61e58a1bc316b9b22569f4fa2d8339b220bf86323a62c17ae32273ad0fc08fab3a6d851e2319d5402f54d3efdf61e7ab4d16fdfb)))
(br 133
(pk 7 18 0xd50193d556ddfc5e1607cd56f6d99064f42c19dbd5036cd2497f9701bf407933b86ebcf0f33622aad82f9b1bf0a4c02f6d3038fe30acff52eb1c701f1909f3e2d8bcaaaf1e81b24a84daa63d8f785b1d4518459b7f75c038b39ef0cf75babdc940d96caa450ff5d5a937983)
(pk 9 37 0xbc40d87036eb5a821ad075677ca6cce813c5c7effb09361a032ead95e2703bb5c1cfdd6b562be6dc45ce189ebe6989a0d8e49034be5d7c8eeae624ffc3391aa8db2a9f933aebc9cf189aef033c5cdd59d18832b6109cf0b142ee733d51971e57e37ca7f97f48a3bc3a754455e21e063f2ba7d9afa5fd7d9d5b88d5b0d2df5ce606eee6be3162eea1137ad4339676d2c574f644d9a2cfaa7ccfadc69d7ebcc9f2b60e879d72e88d6e2f451aab3add5a5bc207d6207f1d28139be1a2363975345701b6ec34471e2cc663d70bc5b0b540fa696702c32bab61091b14fe2d8b39ec8a5b2fa3f1865aa2326f9984d53797c32733fe056ed386807be4ae7756a8b60d06da7324b6fbc193f9e86747e7935c674f20d0cd32f6ef7254d819d74c90d5dcc4ced89de27fd22aa660e7f2061d6d5f074e6324d9cfbc46c67799cc7d31670f09a63d1ed7e7f8075d0b167c2cd0326f70f5dccd7af1bd6c73b1ad15df2ef6631e0e95adb326ea3c88d8e8f0397c04db8fccad0baf61d392e14791f87fa01a5dfadaa1efd8cbcc8aabbd))))))))
(br 110
(br 151
(br 133
(br 112
(pk 7 30 0x127864f56267752ce44c758c9f8f28c407ba8f3ac484659ec44d9ea3a9c23bf82268f98e2bfb4eacbb88ccb758e9d76e1cd7873761b83916fbcef6f85b39af58e658657ff36988f3cf49f71eb4f1c89e3c8df352374e37c7b7f0ff1ecf5deb956191fa59dece8ee6f84a4b3bfac325e04ed1612cba67c320ed1344f4253efb4056265e5)
(br 127
(pk 9 29 0x358afde77e317afc1d274b9546e1e1398e0fe958865abafc0fde3503f4a6467c6f8e807ca7e2bee861eef0a15fbcf4395d85f8c7abf4701d2e2f1aafccb3e3d55844f4872460a1d4d8fd94aa3db505e9d76ad137d769225d1c1308d8da2ca0f97f84a78b83ef49c46abf02dd1b4bc1d2e65b108c1a638e9de976eb1f8f997ee779f847da7a2b9c6ec664f80d8c46ae02b1bf85e2cfb9241b846ca7edd0607e7c2cca039fad41724978bf9fa51768fb548072bed24c783d0b119354808c8292ff0707266cfde6dc6bf95eb598d7f6cf1e1d24ab4d9cbc47bf148cd91acca21f3e44c7e19ac80fb4929907d791a995c4b37e27c1d9566fe2be896b5a1280d38072790ff7b4cc93d4a52d9c43df865e44bec672bd6da24b539344d0607066c8bfef5fc252581cb9a2bf3df3)
(br 102
(pk 7 21 0xca4fed2946cc337f297f8cd7f1ad69b5769a36fdcf4da1ce51aafe7defd3026b4a446934fbbc9abbd9c4df88dffa19a7db40ab65124f5de393e995fc3307c251ad3807c755b0eae05c9ac6ab37cbc96bf0d492e3ea76572c3377b672fcf43901e8e3553b4d7e3d26d6cc3178c3ca57c7edb21e97fab57ec6a7e18b)
(pk 9 34 0xfa28eee39cd5ed146dcdf16ccee3ebf80fef369dcfacb5ab67b2bbbade26b1d0fc64145206774332d9ad6ab265a9cddfa3a07e67d3cc767cc6bb23368720e520f8b624cb01095a2c66bca1a8b39404ae4b03cb28ffbb43206135a0a2af03add923fdaba55a3abb9ac091c9bebf8eef10cae95a8ebbdb3b45773ef5bba21e659f2d8dcf3160cbbcbc9f3acb7b25206d3388bf682d5d346eb67258eb2b693446162f030932c78fdecf3973e9e802b12ba9c0c0e8f59f33adde8f00d3f9e53abb1a3fcc4be1b4c0fbab532c9f27c1a4c3747cb97612b546c335e5dfd0b1cff325a53ccfaf58eaf55bc8ad5a612c614a557a3c256b5a7d05d9cb24679977ef248cea76391c25762c67867cdf54ab5758e446074baca68b32e0a5b0955b94b2572f00da93cfbd764d478cc15c9984a12710163ddd64f44d026c825369c960ad36ed5a2ec5ef594fe217795f7acaed303aac7e2f2d8f5be23d371f68bbeb1ba0c05f54a3d25a3fccef973bc661c83b6892bbb52ed343da5f3f1cf12d9c5969c63f7864bf466cf301f64ff349c89a5caeda061247da615a6a4d6eeb1af296c43c678ec622334cbc8fb23dbf))))
(br 112
(br 139
(pk 8 21 0x19f33bdffef0958b9b0e6b7d5f6b8c75703272ffa95cc7ff1d5ef594ab6fabb9ed7ac673599a5621e839c496af7d1980f970ae63b9e7abd624b59c984de5d8c921909fcd5612a4c24e7840f7bcbec2496ee462967873de5e1cf3c1be325b08b01a3a0d4487bde3bf1c5eed0a263af9253759bbf3c06313935b84739ab7fd5e2bd7cbd84c7db044b8878c3c184a12b358b0eaf0ee5)
(br 125
(pk 8 20 0x1ff074fd0dd8d9ff29b99e9256e17880cbeb601fc7f183fc065f358fd2c5f59bed58d4c34e019270875b3bd2e3ec62c52e7b0be858d7ff3e01bfefa9b92566723f3dc20ff31e315dcc233fcde4e49f3f33cd43d144d15bcf1fe6e1caee5b1ff18c6b7c4c6f9a2b75637cab5b630dc7eb91ffc4f48b01e729bfa5188ee6f967759173d229e39f7c8a6635ff8a2ffe998bcfc9859e475d85abaac4fe11273de23555b999f772ac1d278723f5585d3f782f81acdc4f4d2cfbe86bde3b9e9eb0b3bee6bc2b84fbf83a7bce26f80a7c2f4526fac572efbb33c73d677aeecceb67a225578a6dff55aecdf49192ac92ba5d675d792ec6e61fa598d7c03f4c273072e78f87316378f)
(br 104
(pk 8 21 0xbf8d4aee60746c1f09049f62f49e0ef6f81c5eefa949e0d8c6f90e087077f893c0995cef21cbfb251b77dfe39c7843e3a500d63b3a5d59e1dc25569e21f4cc3f318b11b5dd75a31cf40d821aa97293e6cefb7f2fa6e82b967ac5ae5fce66f8e44c21feda9bf787264a0bdca31c1a8bbccfd2568fb10e323be0d1b2319b8c9592c60373d66034872ea7a75c52f49c8c9f85b3a36f968b1d6255d29beb73d3d6510999dc033f4b01f2db4fb49)
(br 109
(pk 0 0 0x0)
(br 90
(pk 8 24 0xdf37cffbd847f2f92db4c23fab87b922bb99df49b888f05e93bc64427de09ea40ce23bc7e2f427899fa41f15cd71c1abbc99bbf72610e7bc39fba3c791df9f06ff0fc4673638fe3a0b79dc777c3ab94dd7feb9e219093736d1d24b5dc45dbe463e2c96177c7a8e0f54831b41918467f27e08757292209ebe43a4b6d2f0a465720f9a52ec92c4a58e02e2064fa4b75843701a463fb6a0bc6ec7998e3048e123ec33e91a8bebcef3bebd66127364be81d3e11b257f9aff7259f976321ff1c5e33)
(pk 8 24 0x1f74dadc3d5b6bab45f0780d04fdd627dfbdb56ed7f4bbe1c88c5b3dc761c75597db47e06a7ca23cb67674c20f18795624960c1f9cb1fd01b1e5dc392eac606abb3a730d52d85b5e2b77d8230f7864926901d89c7285899d176ce394dcfada5703d8cdf32a5996735b9957f32d3b0e78cfca3d9b32d8fa4cbae353cff4cc3d63efa394ebfaadae3f75ca1d638aed71cac7ee333d2068d866e4ac64dc480cbdba725da07d172f81e0cab867ad85b193952fdd3742603f5d8716ebd07d361c978bab895ef89e98c1a2b45ec20352de1f9eb7558978ee6589b0b28e5b7e8395b6781aaf4794dab4a2c62f7d25b2c7a728fce2efb74be6583e0787ff4e63aa4ca4fac4969b03c79f48f4e5711a95ca715d7c6a121977b6ace0bc433a48cc3f4fbdfaf))))))
(br 182
(br 139
(pk 8 24 0x7d02e10f7670f5acaef907336ca972f828aeacca96037b32978c2aa2b17bad5ae62dc136984b7362c82b35e61568510aaf6c81729ef19b45b0a4443356ad65374ac73cf1cd9458ad0b8c395136d7eb802e5e105f798c662d9e9df625ff30f40252f9064ae8d94f2c576f890f7bc5fc0eea94d2970af0419bb621c944dfd2c0784933cce08aec9462e581edd2a9be3abbd26d713b4ad1dfb56c974e799acd7fdce274eb24199da051bb0932266d8783c84c2ebf864b3de139657cdb5a41c39f4d39e03fcc1f36d8948085eda33651d)
(br 125
(pk 8 25 0xbf059465e936c356b175f795606b6099cbd2dac4dbec0297a322adf4e278fdeeb5a9e41626d6c928df3b88fa53cfaab19ef7fc977f2ff5ef331edfdd1f4dd1e4b2fe3203f33039cdff75b1c5acdde668f008c9cfe87b7ea49ba7c19993ec1947b67159960ab1b2038aae616be6797cdf067a2c2b20fdc95e063d00cf5727129008cd5bac3d0cffc0206bf8132b81c32b57c853467cfe03f88f8519ef2ea5b389dfff7592cfffd2f9f66ca2778b3bf08ef6f8ff8e2895cb69bf33c623e6c069427dbe3f8eaaf0e7fe69ef5884e971f68f3bef2b9649c54bdf03991f711ccfb5aabc1f77d4b3eefa711c3fc65f47973319ad)
(br 181
(pk 8 32 0x16c390c70822da33afcba3cb0efb996c7118b3ee5e55d7a2eb3b649b8c4ce96a2c74cea899e238ce7a1d7fd87e47370f8f81885a6e06b86e3e4ddcc46cf7b1f75b23b287584f67328aa8caaa16f9759f7b21ee12ad7433de57e1d6b0aeb616eb6d27ed58ebf5e718188722b6eb2af5ce61cd2537dae5b61ca33767ac80fda07e7fe85b123a81c5eca47012b9cd874f9c567be2136fb5c0781f7c6f899fdcfbd90e864a2c3b6d68b52dd695bdf6d1cbbc5e4957eabaf069bfb7cbfab9afde0365b28f4fb0e16efec6af35c7a7e11393389cac8c8af8ff1f73702cf4b50f3ae63e5535bacfcbab37e010badfefef9322377fc28f4fee95add57ed3f8c7bf5fd36c6c38bc96ad7d35dccad9f6d5f)
(br 111
(pk 8 26 0x410fc4ab426c4e255a962ed4cc127aa50f7682e0623d07c4b07d47c0e5eb8f9b57f37c5e079d2e5065c49d5d89040f2875fcab03d5d4b1e02a58c8c7f70c826e5a7a3d6261f3cd61dbf17e24ab1eac5d7b52e2fca2aeffbc4b2be9cd66f87ab9bf4dafe235681af88eb977955c7c07e369e1947826fe06658f55e258565d7065076724c5712d7e2757b1dd6b515f1aa6624df71f654ca3c5f972b51e3d03c5eb1da2df7b67198034777b96c3a3d5c8b81c133335881aae440a8e06659758729cfc5eef2d71f680fee2c7bdc5c971980efe2c5047e97a65ed06239107c0d2e717ca2267ad9c3a193f826d6f6cc97c175a865ded73ade6693d1e07899bbebf91309c1f5881fd)
(pk 9 28 0x172033fafca5174b65fc67721fed5aecf0e4f43fe3afcbf638ad4a2dda8b0bc1ffcdd1e9e423c1b5d049747fb507c043f8300d7767159b7d9b38ff5e1e859f7dac206d9d3ec3b1c5e671623fda92cb69f15b5c4cd8ecf17e36515dccbb9782977b946ed45b6f97747398ae9637f091716c999ffc7528df97aaf15439b5bf15b2b3e085f86ffcb08eac3adc15720cdc61e396ae3a05b11575cbf6b156aee61e8cc3fcd8573fe3650703d0c414df41650cad5189179320cc82e099f3480a5cf33dac66d3f819f63bc8e45d94fe735ca7cffc10127ea661cfbc7a335787f07799905c4753ff4ac3f7c17b2f99873051885e417570f2cb4bd03fbc96c23ec999c4df20df95e19b598ffe1fc75ef87912192ff58c21cb98bab7ff239e67f715aeecf6b9dfdf0381abfe8af3f87ab5825139ae42e9ccf0b11b297f23bef8cefb5b33ebc0ce5eb7dad)))))
(br 203
(br 84
(pk 9 27 0x1b7cc3d2e44dba9b84f61ce23c5c8780c07e94bb4d8d647a173ccfcdd2967d5c3334871612eeebcc3aca49818d77e7e1ff58e3df24c163d7dc641b6352a9018595e9cf3295fff482e939a52e9353ad40307caeb0cd8f444f838add6d9c14ae290366b5795c1859874c07a20bf3631bae49f1ec7fe60ba4dd6ca1969ae43363348941f8c94b3f62386615d01b03850b698723704b94fb64560c325878757269827991c7e7b65297ee79cf932e2c97586427867662bc784ce5ad0cc7efa57149e82c15ff6319590f6ac3ee3a7304998f0e4cb3f4e15e0ab4a58eeb5d2ca08aee449e64f8eb5c187e50ea0b1cfe291e829f7cc1c41b55d3ce6c060d824070ebcd36af61573ea900e99a63263b1fb9e6bf612b072ba9b651ebcd8e21c9f93598fffe657d05eb3ccd382a2145aecac216436efaff7753beeffafee46985b234c5a0add7e638e9f7b2c651158fb18f99f66f673eefa19fcca275dcb1b86c571679ffcf303becf87f2bd1ef)
(pk 9 31 0x7dc48591b9fc0f6eafc5bd98259575a8fc1808649f0951edd3480ac57ffd5986626d4e96e1865a29f7d1dcf60abbd59074c75c10ff65f483a6d1558ffbc1baad85b3b74245dfad352bbcaea432f08295c96bf0dc7e3ff982bbf2fd5da62c8f2ac4acce2021653d2dc83f9f15eee9cce43cebaeef35d9af7e52d89ffefcf9c5249fe580f1438fc973eba6e887afc1b1edba3314a0d892e621ed26e9d6d76569ac9a5249f990cd05be3973ea5588949f7fc278663bf3e19afef4a6427ac54a4a4c8aa3ca481039ff8f26f92d7e92eb5c9ecf33f0dc49025d0cd64acdd57067443ffdd2e1fcf3eb39ac47eb9050b20d8987f02e173e82b90cdf9d63ff7c15f99ed85babb68977e9f5d61657abddc9b03cbad9c3aebd71e7d6fa6117f732ae4baefad56217266bbad7eb577c0f49a083839fa4f9fdae44d624fb5dcc19fb9964d48a25acf975a252c2ffb5c5756398774c5729b3de3984a3fa09ffc26ed9688cb0ca9028dcfa2cebcb8e05e115dccc7ff957643fbf01b598205ef8e6c394399ff58af727dc89beac5ae520724fac56b3de243cfc4e6f494acb5a999f64925a6b271a7c63d))
(br 86
(pk 0 0 0x0)
(br 210
(br 98
(pk 8 30 0x187dd2ad3221cf6247be59177dcd25db505c2cf623e395891c25951e06de665219917da094d2f335b2949178c5098af2e023d3b4d0e0e165755955626b058a6644bce7c23e2d8926cd80f087198d80292dfcb269ed5fd2e02f334d99e659da534a29ef8990ffe73f4e0c87f412d7eed3c19bc8fcb5177efa5d4535655ad4c7c0f4a7b5eed361ca880cf8da91d847503c7f31feb3c572f31fdf4ba945795903c2f4755fc8e5af5a6d569297e7729d7f4a38ba6fbe0b5ca0beed3d94b50775ac82d07682f4c9bfa69f84f3ab5bef29c8297ca5244c05e66998cb4c71706d27297beeb71)
(br 152
(pk 7 20 0x1e969acac518aec2e9930c0f5fde66ce3facd8df857f39f7d2feecdaba17fa57f15f096ae7de77889d5b4e5dcb7254991303d2e0ba5e975ae16b1ef69b4873b57d021c95f445702ec9010b12963ebcd723f8ead7ef415d96adf5682576289334c85cd3bfeb34d7eb1a50833e1d2bf22ebc96cbad7ef0089569130b46d32d359a7)
(br 185
(pk 8 28 0x1cca59e97026391589dfa1d4a495f99448a43910f9ff40952ba804e7561cfac1a28c13285f05742c41ef369fc24e2ae2332838839ead1cc1c1e2d51dd64b5f8ce996ba6d56233f15a82ae3faed4a496b8505d5709447ce7deef92c7db255aa5588df4938dfc1797e972b957dee65fe9775b5f2bbedd292e817e90e6b83b3c7e399248b95daf7f1cc58baba96b5a120348c820f61ff82d90e4b7580ad4fe07bea6c2cabc226d24fb56f98c2bff341648fe2303af2617115d6cbad7a7)
(pk 9 25 0x21ccb5a23839b5042492bbe9708753646903ffeeb15557c30491910e86fcc17a5937d6ab3ddda641d6a5e499866712ea17a5ac62eb0ffc31371897f9183c1ced6e86617ae18ea3fc3bd5d0d80f98648513cdf529240d9c4498c51fe7783ec94bfe64da1249f3336b284d38d25e7bdff4cab430ce7ac39193adbe929a2a703c332964f758720780a3da252c9e19badc35d75cd703ce2e185e9ae134eeb84cdd0cd2e658a76dda88e224814ca9efe4b9920532b11195458f9125ec83cadbf91b3860a07dfe6f9ff19ab5a4b117f622464e26d39acd29e92c8949538f65972c25678e84e991e69f32b17f4912c4873b4da174c926c33ef5893df14a5c0562da6d61b8982cdae6bb079e3e1e0b992df0e474984a263e6fbbe5594f1ff2d48739d1ef3c40f588ac0eeb591fdffbf1664dc40ba5d4b041279e15c9756c10ee6b2b911a5d9e67c11fc3915d59258f3683afa7ead5d887374079b0a1876247c3f05b93465c7f04a4d7497820910f7f1f41cbaa40a4ded79b88e34e86c3bd49fa36712488708fafe715ca3c0f297795c0e21f74495a40cd4e88d15c8cdd6fa1295d9ebb7cb0927becf6320d))))
(pk 8 20 0x560a2b80c2667bd1b01175489906032ed115c051b192ab594269c129e7df3e79d997ebec38d32ec2a7cd32b99426fb87fb2b929da5e4f4f986963f3bfa657e2083b259ca595201dfd8c0bae8c42c5e5c3c9aca52b377d7f3f4a2655c52bfee97c6408ff7ed03c3233077980f36b279a97d0952e3fb2b0b4532051ecfef37d593af29485830181029495f4cb3724fd992e1789b941df5d6d0e12904130cc04eb575c94b4c2f68571fd4a36cab3094057f1971)))))))
(br 156
(br 154
(br 112
(pk 9 25 0x535e21cb3926ef096a83d1a024c835fc9977a5c9906296357a080b880f672138c587570fc45d720eb39f11c0f4912e4939a6e99c7e658e9bfe38a3bcc7a2f52577788e928a48d1aa1eaf61cde1279d987d8324d6733d64f94bad1885eb3a6f6991bf37fd2d2d84548e9b358fb0af5b8991a8badd8c5bfa2fb7cd31222e5213818c956ea746daabf8aa48ae6f166ac264caffde78927ff8e47bbc0c6f8af479f89dcb61c0527bfa7c069969e4746e5c45d245fc1a6e9f2498cb68b97799417febd31affebe73ac967981e57c6a1e79e1ceb79e3963663afcc873ac8c3f2f12da7bac462f77b5419e71a1f71fad8d5ae8f858a8bd1fecc5a7a3918baffe7d7388d9eb90b4135b4f05a5d7de4359f81ffd609cae19a7c7dde455cec7259be19c464b7315e4b3f2f7fcfa1d4fcdf637392d6c069e67e9f73b4dff166a0f74cd63f97cc731cdfebfa03d67259d63a1ec15c821e677d610a79ac462d1a39fed788e5e67b315bbc4baa3483d6ad03639fd17abc43ae714737cb0a351e13ab55e169b98fdfe677096a486c33699a6fbcec66137c96bfb4d6c62e14269f29d6d43c8b99f2f6e5ddf4d607af0bd84596e3fc731ecc8c7fe2346e5)
(br 127
(pk 8 24 0xef09dce97bfacec509bac040271f9223e588cc752fe6e2fe924363ec754dd1b61d0988faff0ce4cef5725ddfaa6f8b1ef99798bcb56c47dab4058764bccd4e2a71e7aae76f11c6b368fafd1dd78e5f8b426239acbccbff11c6f84c1b109b7bacdd77e38fc5e87a3fc380ee3e0d0bcd87bac7b87ccb76503600e9da9cd647ff416f28bd32dddd64b1f95c17b656e4cdaa4dab7f93254fe7119f40b6a5ff4c75095d6738e4664e26e95f54ef73c9c3ddf8be8792cc7933773a7d59d915fccb304162f6f3b8efbf2ff0ad4b5ff8164c0c4f7047e5f97fc83)
(br 139
(pk 7 27 0x4e638501b51e537f4370cd2eaf11bfe2ae798fd615930ceb60b3d1cd840728e6cea583a169a33c54332ea97733798fce716ab28f40d5ec36e65798f433e187a2f678aabfe413986defcef03ffcc97b10915578cf8c738e948663d1563b21a46a161bbbd9d1eb29c40c270add5fc1)
(br 96
(pk 5 21 0xa75d1792dbc7a6a935b81359a7c046f5f0b7fdde8f248af646f521987457b5)
(br 117
(pk 5 15 0xaf0524bbd3ec503a6dff0d7287fceb5118b655e662d9)
(br 120
(pk 6 14 0x15daf0b2abc8e1d3f07bf4538b6e3e8bc560edb8bb51240d6eaa0e384585f1a523aa4caa8f7301fd7f38ceffe138810fd1e06d7cfa613f578df944a2fd9)
(br 124
(pk 8 27 0x23b525e13da9cdf77b54111f8b1852ca874b54715c28c50e95af70ce2cf318a8399e2ade0b3b85aaeb08b5b3ff042e95eb16fc3588a9ac151fe1b5386cb30bd9c43fce8bb9f8ae36288c062d9e309a9c5322362b3db91eb0fe3dff057cfd162de06b577a3c0e7d5a9ec33588fcd6022eada8788d9e2a072bd2667c195eb98e63a77c795e2d481fe41a74dd268f58bbd3e3f2b7fd7f05ca0ff3c4bff8abe874c6de8f31aff999eb711d9)
(pk 9 27 0x61f9aa3bb9932df07a0c49372a37e7d48e6630ff4dd1bc52ee07fcdd71e61a70749cc6a145acdcbb91f758038443d62991293937bfa351e5f1a98f3fce10e2b262d70a4e93478fc3a2364acd8d6c3dff853e1094f5669f58b14aa8f07fa6e930e82e504e1963f2f055798ca8efe6ca5782a3615b5833e14b1e814ee23b508e2ab1031f84b773992c11095f055ce3c7d1d662af4b3822c24b5b186d6dcb55d1f2274dcaec38d51a1e8949c05123a63cf96d2e21e23588243ade7cc797f9c4bff8b3adceef1a949671776703b272d66065f0a4b02e56cf6577014f8bcb7cf0b1679f1c552498f81a16cf17e74c503128dee6592eab85e5f67ace31745d59e737fc89201e78f174140c9d244c96c602d9af65eb328399e7de7c231d2d6465b75bffc1))))))))
(br 112
(br 116
(pk 9 27 0x18b9edd2f86652632a3fbe8551c67b78b29d3394e7b91670978b5e5e0fb5ecacea08a8448fce6f64f6ee115ee2b53c2be237dab5e59cdec8a13119e2f8be38088593a51fed50c36f0f5fd73e2c9eaf42650eaf54f6e2ce124a79d8a4cc823fbe97d2e1995d09abd78d399faa5e71f31109a7d8c5e2ac753e29e4e7ef0bbe7ae5f7166c657d579ec27b74547fcecf2ffe2d50a798b5a2338b1c6f9b396b893cf612491e12a46b7cb15e2e5b3fbc527137b9c0d41317e52f8c99af23147b3ee4524635978920af3b1c256aab7bc9682af1dde2715f17c8b9bd099488c9279027b54c29254e27b7392d5e2f6750543851f528f6755a972589705333701b365c9ffac37955c97caf2953b551a539f64923ac4de24d7a59f182a0fe95b3615730ae38266dd579cd8e9b50f72ef270db48bf5a3f2b4d78d329725d8b37cff3)
(br 91
(pk 8 20 0xb75686faf2bd3fce6521c250583caf4b05e3a0821f7f10e8f2e41571675cafaf20b8d1ce4fac7bcbe5b679be5fcc4783424f603f5ddf64bcf88770db1d1abc919ff1c91d5af32a4262f28fc7d2ecf32d63e64dc1a4397f09589c5c45ef2d333b5c45d7f932589622e4b934dde7f170138d2f28d3b00b88266452f3a71e7d6794934cb39751751241b3610e3f1f7ff2355edb9ce8e29a703e5ffbd3737ac41fe63acfe67391cc7f34b73)
(br 210
(pk 7 24 0x11d5e520e33a6c76695fe19b0e0211b98bdf25759bfe57bfe2cde37f998a11ffdf5d6d6789fc1506ad9f8493bbc593cb397569858a8776b69e655b1c995bd07670faa424ba9f92d5e977c87e23b9a6e3c4dc78ccaf5711cfe82d315fcc976f0fece31)
(br 101
(pk 8 26 0x16657e18c5a9e61a706493ba99e96045915c966492f2bd874f33d670b33c8cc271b73092ca80ccc74f5c4d81eb553c3319b4f9eca9e4392c4b071f99edead0442d6c54f2de38aa5b52a6497ff12dce259a79e59c0ecc4e7a75883628c53f59b2225b9c660367a6b81a870241917322198943f2be4469812483fd05de6f38ab44baf17a5dcdf5395472351c5176d1f6385bbcd3d71f499a7c04e261a72dd579c9f61eb4bbb5d6d1c16825b8d)
(pk 9 26 0x2ab7a9ecea08573d189e445896b396e8e3e836bb7cc8893d738a6ccc70add32233e48fce4bd311cb66b1fd3623c51171e58a2308fde5b6a78fb6b8779cee69be43383a310458ab725a7ce2c3e223bc4f6d4f2ce5b1e7ac628f7c88a92d325541ff8427f2bfd627795fccf93374a979d502cce6a1ccd8d3e4fe2e3dd0f01cc954993c92cc503addaf4e0d02d3607ffa0bec68e65e631ef1afc81c2c8e5f2ce47f87fb4f7c5c2485b3fbec6b98954f921e7fe8787b8a7fca9e2f0f59ad9a79f62a9e419f081df2e5a4e5f67d39d6969bf3007fd4bb5d1fe4b010601918f592c72a54ab10902675a3a7cd424a945c0fdfc131e1aa3df2bfcbfd32b324be4251ff7fe019332a88f4e0ffe723c0f151997c239c92d8ed72a8475a19ebd4d84d9c96cab2f464a1a92cb612b96b8ac7ffc17a96bb1c77739f63e93e727167b747aa1e7b2f833bdae8e4bebbc8a706de14b7d6e21e8d88d43d66972f86606c25678bd364b3795ebc67bfe0ce6b34ba9d5eba59d2381d1fe63bf3c545ed763a647949853cba979ffa6c6b6f7896d5a5f5b8b3f)))))
(br 182
(br 124
(pk 8 26 0x6cebafa8f9f1f6d703a878081950cd2ecf1863dccde2132be657cdb4c23759fc9f0a05825a9758536089bdff06226cbaae1282339bc77af6bb3c58176afa0ac26175f9b4daecf2b058f66195b14c2ba0705975488c53d7eb8fdff7582cba97419f057a6125d4f858fefe30ddd7f03b4d3e1988dcc9f2a5885ca297d410b2d8772e77de4f798a87923a5fac5d07893bbc04ae3fc84c258614cd95d4aa74266f73c66516c1b679052c543b6433f2e16cea4184a0875f2068ac062c84f1b4c143ff32598d5c55637301b0dff25ec9ff379505574e60a0792dff75cf84df9e7974e60a39fd27ca82c3fc3a4667047f479e6bd)
(br 127
(pk 8 24 0x38b88fa3fdbaba571eb96a1e3ab76f284d871f69bb55926f88364ae2ea5efdf4d70cf296a2c0fa5ffe63233b2ff321d80a92c82b9dc452ffa5d26991f6d537ce202d209d269b34a64069497f3149c405c30957f79d38bff3416f00d83b6fb754f8fdec9529c44bd031c70a4c9e9492f4e25b653f31cf25d31ec9f5ecb55957138b2ae1ea93be9d4a71069ba522d8f2eb3de995dab5e8575aa5c9294a9f1d64aaf4553ba384bd19c7de9a94750df1d923f4b811a605d6717fdf24b09564ae2ec9e1c3891d623edba23ea54cb24928317fdaa1795bc0aeb6130c5ecb04a54bf383)
(pk 9 28 0x4c07ac8961d620a9f02627649543d5d2d5cc0732151ee9933e659d70ee3c06ce3ce26c1d28a64ff4019175dc72f306dae6ae38e1ed3398e44c24db7dd7fffa9fef0722a418ed63f48b8667782607a6e6f2ba653ee72670ea1ec91a5743a8fdd16d3ea1e06c39250949af32b80dccbad39cf2e1dc3b9e63ac937453ed4e2991bef33c9e74e26c9a5cf373c798eef9b699e663b9d756c326d41431650e8effe37d27538a5ccb6e7091f950fce7ae2903fffe7d9e6ef1e718479baf166ea7d2e2a2f31c292d7e02ffd35ae5d47fdbfd639b896c5267478665737b9d5e04b2c2c38130139a5cdd6f0df4e06122dbe84add619375926b277375be24ecf797eb561e65742f058ee9853b7ae9e9ba9703a954ee59c67c171e168fcbf38149906c217ff82091bd2e499d92e3b16e59ce0ac53e19b9c171e02f3b9)))
(br 203
(br 91
(pk 8 29 0xb32e41e595c27b2492078745fbad1b07fe7fe4ea746c5cf7c99c4209d8e813bcf26f1bd2e9f990df05ce9764f0dc0f53a6406942eaba653e73d38662a3f3be4c485fe217d88f639ae8aa9177f4c30a84a3384b15756266b01498fdd6b74b95c96ff9bf09675c0af39b3bc97e723a64047e087abd89dea50104c1fde5497e3323fcce1c263997447e1b78d757ba79c504df5bafdd69bbb3f8bfdd29154b9bc8ff04f4c9f0278fb1751c0f57849be34cc8bb4b3ee4a8ff32b7acbcd494e564fd88258629975fc29155d410125a6c3330caed775aec7f37aca367652ac457aa158ed36d87ba3ebfc7d95ed8a5cc3712bd37bcdd67781f3ebb095ae77b7ca713c568dafed5594130c1613ad)
(br 82
(pk 6 22 0x5ca57b7770c0f5787f49ed5b38c34b0676e8d1773f9f96449655cfb1e2b5b699a7d5eb20612076be557a59c968f7581e47052bbfef3398aeb576c7)
(br 172
(pk 5 14 0x14b4c3de74a7a3ce7735dac8e36ebf16577f75c3d5da3decba987feb9)
(br 105
(pk 7 18 0x1ae57a1d67584dde735207ad024a527852769b5c6be9e8d49abd75d939ca4746106045db139cefe805ce84e3c121754d7ab5779675d620602791751e061fdd977eb5c0ef3301bbfccfae6ff85fce39bda3cada55261b267c01909daa91f81c14efd349ac9edd6b7fa1b8795bebbff8eb9)
(pk 9 27 0x309e8c3a629fb9414d3d71e4fac50774ecb1c96067a6252b8a564bd7e4b9952ef6571e47b2f59add645dbf1764dff46b8627c7664c27b0465ad6b9f8ae831e3dab443c337fc7ac92a8fd2e8f59f32cb2986bb93f7f7234fe8ba06f4ca43737c19dd7295dd67d2f1ff5dbf0bb7e790aeba2eb58f57364037dc7d733be23c7eb5f86c6b3f0d60dcebf349bca461d8a3ed44b97effaef05f4536ae4a0e131e385776557aba86b477d4795965f48e8f77baca74c99654fcabf1f9975c79e18ba7b49bbd05d6bf828660778b5d647e1de295c975a58a0b55d6d75a9ecb1ca026d62b478676e7d5a8bdfff33f81ce175dd91c0e8d934b65539cfc9fbf3bc2acc94aed92efccb22ef3dc8b947c1155f5747f6a594193264252bbbc052619b96534e0cf4c69d9d70c31884b94336ba940e2b37a9c7e34f09ed1eb50eb5c1fea7097e95c96410a61f3adaf)))))
(br 105
(pk 9 28 0x2d42cb20bf32b809556d4aa724976b216e22de312d252ea25ffc0b068a5099d7a86c5def522aad408d552f3a700e4cc33083d1b2bb86d8c335fd4b09813aec6619c57c125d8f148a575ff2ffd722e730e8663ecaaa51542dc47161b5407b43986f94797d6293b1f9cfd69f47323cb63b176a5529c52babf94eef9f1f6073998675b8892ad52c533247948ea96b51a7d30dd9cc09be6e1f2a4e68fb50df762cd3e64be3f2aacb29778cc7afce69e498b2486e8d8bae234fe7c679aaac9675dffc702dd60f649c4068e2e663eb9ecd3cb62ef277af8c314f5f96a377c96b8d94296311de5ae03f86c3a995fce35a6fd31e56e5d2b255d7fa8c473393d9f59608afc47b51783a2c16370b7f63c47f92eaca59c67d8d3eb181e7cb7af798fbce714695d65d66f03633d80dd8b530daeb7e72da3caac61634f17e6ffb4cdeca93c2399f42293ac9559409a3d8c258a19bfe5737ae93e5a8b7981cc65dfa1d498bb95a66baf8263cdeb35bcb0761cf3da9bc79b9)
(br 86
(pk 0 0 0x0)
(br 70
(pk 7 26 0x389856a7fbf657d2b6ff64f70cd347f988f368d3ea6e2b32e982a4e57118ee4b5939c5db2cf0382f12b7cc393f32a69cf72631cb5c7e4d258a7d785d4e55bff17f03eff3c50d8fcf68d79b3c3fe98172bead87107770cd4aef1dcaee77c9756bcb26bfe23398fcef619056d7230cfe1cbfe9257f983b478fec381e6911acca4331fcdcc6f65f63bb316baef7e57986d7b379)
(br 139
(pk 6 21 0x37b984acc9706b10260213b5d7efa3d9861bbe4afba5f3eb19bd63e64d3e6cadd047f2bdcb163d)
(br 210
(pk 9 29 0x3f590df5db5094ef8f3bc1b01bfa20b9d948e5b1181f4fc20e8bb1682ba3f79809ad5c5d5d80bacdf78b877e7d0567aec5b8247f9afc25ccae03609bca4ba91c0f79872d66f94f7e4b4cb27da883857ea72d9cc5ac85af39bf05defa5a9cd7804bb5f8e40e3fc1af43ff587f0b5ab862f37d5eff807c4f1faeb05fc9ff758efc5c77da91d7e23f587f3f12c5b1f2ff27d4abc0e5775aecc3186bc0da714a5ac93f5e8afe60b7854cc8079f267ade7f1710d9fceb53c262badc6411c532de630e55f6bce5fb1f2bfade6ffdc8bab2b27abc77da9e63beeebeb4141887f56ba3e4959d3e12b6bd26bfe309a79ff18fc61d6abd29fea87b0e53e4accc732b60ef5efaaf5959e6f31f26bfe2c1cdd935279f5cc41ef249c5ff7598f8fe5accdfaa795ae1beac8cb5afa8d34a9526025c3d93c78b9fcad5c81c1a1ce28a5cc961fd65d7324f927cc5621b8fc63cf1b78b62726cdb31)
(pk 7 23 0x55a96c5b7de70362bc78deeb0ddf2178c16a40e4b96d7e8ff3137765bc261d739c0aee081d7e932fbbd4ef1238f2eb46252f31ce78a482df942dc7db85ff34d3cc663a5f1d9bc04256a5d49a87acc0e065b27f5d8747976b70347bbc07c304f30a7782fd2d4a58d36cf175a2d60dc9cefa4cc6cbfc673a596e0ca54ed74dd9))))))))))
(br 171
(br 116
(br 133
(pk 8 34 0x1ac0f7bf9f480b695c07cb197ce4b44403daedca3d33479467e51e3abd037ac3aab32a89e3f4eb59c9abf03a30fcf478ecf60fb2526dac77595d7ec6abc53ae6ceb2b055a86babd2c9a6a7ace4dd7a6d193bce49b06d446b5d4da773965782fb714636b2a67d68cfadeb3e58b7f64da57631369659d5e8e6caee6d2b9b6cebad402fb6ce2afd5aeb2fdd73ef1e199e1d33e8c58d72640f2b026f90745abd638aed35b540bcf77b555edad77590d875968c2bcede57bacb39e9f7383efa59ca16266ca7d967585075bcca0c5fb55fc1)
(br 112
(pk 8 26 0x6339cec310c92cf60dc53dad4837e5f5a9caaacb3abcc66f1519c3aca99ccb074fd498dd75a69cf3ad8c8c1d6f604571996b7b90e42c4bc7942a17f4dd0e7ad3e19be4fab72ceab5cb5c6bca232ff6f2880f39ce9f72c3ae60b1b89c525bf5ed008e7f7933299475b59531fd0a8fc66a4ca96da6f5ce29e24949b7427012679db4d2ad64c789f27f29cddfcead78b6bae093e73a7cb9c519ca244d5e12de5627b2b85207950639b4972b38922f44db57ac645e7ae0854e7f4a7bf9e9c90b5f)
(br 105
(pk 8 25 0x1f708978c65db873f708287372ca29af6395a7726719beb72dca5958e56e305ea798602372f851b97d8f0594a66c6d414b27b0ddd375d36a1bb29aabb9ed32f0f0e957a3bb0d792d6e3a1ad481a128fd2709d26392fa3c33eb2bdd79e7a53e9b95e31c6f8c536ef0fb5147c73274984a63eb23cfd743d38d5ecf160b93b1c25319f95b6e02de17eee5206eb96a0cab42b2b3c46af7586eb725be451c7641d1af3cfa141bdb8a57c92c7759ed8d738abf)
(pk 8 29 0x35cba1bc0b0b16e55e8e580a3cae962b6e996c77882b3e0a4ccaa44b232e6dc837e67afd26522c415fe2b3c14cb5c8fec82ce7cf63b5d657f7926f365929fa5f30872d7ef3597f045d5f9963bb3df5c9467291c8fec9c39b0276b4114d97d14ddeac027ce82b2da3a9a4178f23c1d09d9ef96db269f723f612930fd6b934fa837705cdafef237d736a0e6ac9ad75fae4097c5dc1f1d5178819bdf3045f1667b1f1e44bb933d484e237d26b5d84ab0b25cd906fcb277a0e784e4d3e6e446fad720e14de9e1bf66d455f3a9c469b37be81e58111dc2edebc631971ddcaffae588c8e4b62add4b3c14be378b415a81f67d9ad03a39c51fe5d7a6e4947aebe59f04cbae659b13e3b03cde1b92f1beea564c67e63bf1757cc646b9eb))))
(br 111
(br 133
(pk 8 21 0xf258eeaf37d7f58b1cfcd64703c93f68725b53a584cdbe64dfc23987b5f4ce6b2d5b7155e3a1cb15bc6d5ab1f24c32ea8d5781f2c492bc97aecb186d7bf124c775a37eafd5e07f202e24a5b1724bf7783bb586af8f15c0f37a1372ccba1e2ddadf246e31a9f8fa798eaf25b2d1e8898e8e5feb42ae33901ade9cd3bf652a2dd6dce493e5acf49929588f4b684cf33daa726b5459c84c86ebd0eaac7ac6eb5736eb9b5862d886d5ce44dc79b)
(br 139
(pk 7 21 0x630738b9e2307769d693c5f4b0cb86df81593bd57813bd255f91c947cbe3d2a8d9507714c8b74beaf70c93c0cb3996490ab69cbac7bf4062a5f05ad2dcdac9c6475898fe8472362fdb8e9afe8d78df203ec57496e7a232a0ed2e6d57ae0e9865f822c4753712f5df21997ecc02e2cde5)
(br 105
(pk 7 26 0x6e5a363b82b1c09b6ab51ff4fbdb955323bc8dbfb96d0e1d6d63fd47eb8a61a0e818440a470361861ebe33ee8fa1e1441be47e51f5d2555ab1b92a87822e7022c35f1183223829475c39eb5aa358a921475c6e7dd2d7e5d)
(pk 9 27 0x162068d639a8651a064905d7f95c3a0d80f249440ba38878f23ebc579b8355ddeb5c3521abf7e0d4358f6f45f86a6714359337d36ba4376bf780746afed07c291fb26fe4783cbeda1cd7b5df746e3074649240ca41b37d363b7dd376b9f83ee589c4757e500cd5ce576b9e8a7b704e7e436ce98ab35f368332e6fb16d48c7f20a59db4a4c8997f72ff6d8f31b688eb606fb98abeb76180d342f9540f6acd0d6f4df5ba4f1b429dca762a4937d61a69f5fe86306de923ad5ae8681caeaf0bae1a65ce070df1496496ab5c3a25aba930c3dfb562587418b1bad7edf01b10e575781beb1853d795f32c15ac2899e96c62b12d557eeb1cb3ae1abc3cd986e7750a24fc97277c3418a879257c30f684edd59abf297ecb1ba3a3b03dded557bad7eb32b8d4c37c8340c25e2b4f24c74c98f0771c6f9592786e57834af0c4ccc7712eddd6579beef03dd61b8531baefc62c98a3f7e6181ed6018ae905c141be5e51e66f487dde572d82f2739d204d8c7dd4ec57b4bebb046d4c84e936eabda1ee581b24a2b7d30d8a287c7b18559a09aebe47e5ad))))
(br 101
(br 133
(pk 7 19 0x72f5eff3d1fb9c3135de8d7f5ab7c03a26b588b69f1fb86a4417b1f8e8b7d14d20a7dd6960fc43d6d624d67a355e1d259cb12b79af7e2ebae0e4906208bac8b9860a23d6adccb57ad40406d65429d6b5a0c07a3630e9864929148b46ed0ecc38f)
(br 124
(pk 8 26 0x31ae98166e13a4c054e29dbd675eda2d8fcba35e18af6f14f7d8b02ebc7e9b10d85b251bd2534f1469ad8ada806a42d26d75ab4c54271f82e10d6fe05070afe8c61f398581b3c0e13be80b682cf855d76f56a6fa65f50d1affc514d96a2bc6c25d57bd603e3739c11ccc357a10fff8f17fa888d8a1ae98a366195fc2e8c399ae87a4d6a8c46b0a21e01dd34e6e6b919bb84d56e86e5785589a41a7ca1fb4067e0161817e86b05662df5c9f5b16358a796bbf7)
(br 115
(pk 8 23 0x44d3759976fe17fea705d6a16476f40cf4d1ad80f543ef37f4b98d55e1bf5e4c830b1d84e03d99cdbc1281bcffa73c6f022e84cc3e9b953c96cc4afba58e2eda861ad8e9b6ddff1af58ba659d6155e3551c796a6a82e723b0e50da6443dc94de8f036063496c1f5d2d4e7d60ee3b449fa304f4e77d81e71bd6f578d6fc03a34981d9eff80bee0b8ac6ade9cdd67a6ebee9905c6a61859cdd6bf70d5e2d8305d3)
(pk 9 34 0x1ac51e128c58ad0d21aab0ac0e654e5ff2653eb80d8aa56c35e13f3ef5afcf48696ca2555bb4535621e8cc165f6f63d98bf474198f4aae6261bfb83e21c8ee19cda1d6239987873cb9f3ac16b6c21d588fcaa699a8ddbd23628879394448ec50e8d633a64930d6a733d9528cc2e71e1ac68e6350362ab169bad6e8f6b852d4a451957a4d343c898221bad4cbfbbe9862b37d661d6128aff4c6be9b9835599ef0cc3d6437fe617fc7a3575a689a1ab9c79842a340833033d3fb8876d34d84ded336741f7fd56167a69b587bce1aeb8a7d26d5102ef4545b01679ba19e98871fb5cc255b4c70b6f087ff89306a76d73a946d19b403f41784ac23b9b9e3fbc69d18144e69ebbad7eb54785d78522d74fb85abd8cdff150215d30cfba26fee49bf8562a5b2aa39473e01e19a61496eb00b5abcbb8c63395192d5eb32e935ae57b7a6dff03a4d7eebb9))))
(br 91
(br 123
(pk 9 25 0x1f47dba41ab76985887846d6034a81c9b476d6746f821ff1cc9c5b4ca4ef07a3cdb0d3ad7304ef4fdfc03e6e04eb5cafaf3a6bdd4469f07ca4f6eb7d4626f014791d6a54659ade26440f4673833d32c404a8052cd3538b3acc39f00c1fbfa45181086e7c8da9cd207d71d5d6027b1fb6ad403f73ef566f07fd21fe18d5f851f264a9bdcb397cfa6b16135a7ca30a3479e4b610dd36b53588ce70a04d3ce83aa4fbdf9f7680f8f03775bff3edb042b7200f3b4d1ea36d7fd847537afca6ac871bd35cae9a7cde6aa92c63cd79b2d6e41632f4d1acee78c797b462bb551fe8d30cd5de8d4d3b105d3ebe6f457356b33c15728dab31c78d1dfeab70d4ebf5fc6ab505025fa7e09e439029f72a16ffebad54e4947e007ee5562da3f7fdf59d0b2ffca09368e5b8fc86c2f57f94bfeebaf44700bbc47f76ad1936eb7d5191df76a85a0ac4bf3e27df7d7e18f6cf29c35a293be6e21c4628c7bee0a75afe0b3c52dee75d)
(br 103
(pk 6 19 0x4fa3924db1be90147b4c2ca70177f39a659da7b14b6d711bbd4ab68c5f1d035c357ad414d3618b7ff)
(pk 9 34 0x2b4f2bf8996f02fff14cf9ff5711d5efbd190de7161cb16670e9960a0762b9c569cad23013c92a82b46c97dc8ea7578741409d6bfc17bc5fe84f2496e70b70c144375aa757af807392fec56b84a21c1175b6afa4c0404e9c0d70dff492fb251fe21c1303c256d7dd841f0626f7fdcb5d23b3264ca40e7b0175da85fe61e18ec3e6901e438ce1ca3bac155e2305a9cd2f970c155e934dfee2b2fd69bd9e7b73ae816f4f5d615c95348cea1e1d7391c4659cdee182abc05d71882d6ac573a3fc79462eb10e02fbb0c5d35a87b9dc35bb5c7501e926f57bef567394a5e9672d4efe74bd47f887b912cac0439eb2d6adff4631e05e4875ff0397cb3e38068bbf0bec333ca74dc147525f732c1f2d99f856ada1673d7afc16deff80df0ffdaa2b2596c1896af6055c92c59e452716704efc61ffd584395d276f1a443af9ff0575a9c965fe75d092c57df3dc332d5ab705578399eb7a38231c46163c9ed9d5bab68cc34627cdaa9c0b58d1813258646ad7094d2231d9eefe287eb834d70aaf70d361d5fe98c31bf5ceb2a49f52879ff167b28f9a4b3b140e151240a7cd2355f8d)))
(br 98
(pk 5 17 0xfcba416f2a94536f480ab5eae7559734661fa0b51b14bab55259f59874cfa394d)
(br 96
(pk 8 26 0xeb98f5aec701b78ad3e1efdcd56e07f85f726a91f3a7ffcdf0d35ca8b6281c437e4a3ece8ad370f4598fbd35e3adc170303a6ee588df731cb7fb9537bb42b6a6b02d591b7dcf5cc4dc3a60a8b5434afdcce8a8f77a2b4df4d85ff07c87287948ec670cd3e5b6ead59efb8a4a9863f59b08d5ff021e85bfe699562ad50d5f1bcbe37b56a57407457fe6f16dba8ea2d8a0701b90eaab009a6abae63dd61e96a7fc3e7b348f7676781c750e7842cba6b039a5bc072ed4cc06c20b986692fe99bd2494ebad36ea2ceb9eb820f42f4c3d6f67a7de21df5)
(br 117
(pk 4 12 0xb0a5f1d8ac0fce356130b7b3d260223)
(br 86
(br 123
(pk 9 28 0x8699f6ff709de252b53583a96fa0f99e7d55b54d69f25851eb6e10d3fc3c3737b16ee5dcb10129d36d3ddb81ca897660effc04a4cb24bc53ed51f83e073d8e822c50dd56ff94f84e42a0d455ff7cb6e9b547955ad42a377a5f1185b95d6202394447773aee5446f102dea640cd288bc49352ce9edb42d87ee99f4d4fab39a6ded583e0abd22dbd61063ff6a9bd6fd70742db5863c69c351e4711b4cd6e0728822b50ebe9f77acc4deebbff362fa0ae8b50a1ed44aa3c7ede8f4ba1deb26492a70d60d2c07ae69a74acc9fe735cd365b14160696ff80fac3904e0d04be0fbfc6a7df099e752087bcefb9ce050d8d96e323eee777b697c18bf66e26133191a806fedf3eb4cef7d061ec137ca75f0d465328f59c0239e70deb986acc88c8b5fe9f5a61f6d6f9eb1d28e239860bebe5266b0381d28fd602a7d505808d532a709d56576d1180ec5044f654dec31b46050b4d)
(br 120
(pk 5 18 0x1bcaeda6b5b97c59ea1168ad5841f0388d188312abadbd)
(br 115
(pk 7 24 0x79135a8cc27a32c67419ebacbeb5238d3868528cbf6667b0dbdf915c8fea61da8f0c35f69e51688edf170a35cf616ea7ccf6583e07087576d1d375bcc22c05855b2a944921dff80db702996b5359ec2d2c02e1359dd5f5e2c50624b50f7cadacd6e4903818f459add18960dab37aff9ce6fc2b769eeb5d)
(pk 9 29 0x378d6f220e0caa1bc1c8ca875f2c2023599606246dac2f94db3a6440b06c2f61d349574c0ae99a7ea3ca6d4e691feba3851d78d598f5473d88e7e1669e10fe31538bec1c07b4ce8270616463a6b1fb8ebf58d06767f4698b6d3efa9540562b387e5891e29f48dc20724f0dc46c5ab04677fd5b16ca40bc55e9a6188fab65a862d67787c7e5ddce3c950d4e58a32d87acd31b806a425349673ba8f211c7393f492f9628926b2334ff15985d1946b51535a878130124986aa3db4d771f85ad6acd334fecd8566b2fb0530cae1b8fc35d1f5aac0dddf7460e5528c0ff275e2ad4d19bf53d34cd32385954b353c30c9a1a7a2c9bfada04cb50a51e99479d05c6954068102e8eac3bff054f66b7fcf55d20f2ab12260d674602ab0e9afa651a38ac3df93240d567d39226b169ee76986eff8acc359d7a03bb92c7b0682ad4a3169b5f1e20ef97fc774d9450d0e828ad8a08ad55623b70fa4db09e9ae541b3a04d1a46812580fd4b13614683d18fa551c4bb7308e9841a0b9e16f9e3c6b0b7fdd69b062b7155d))))
(pk 7 20 0x28caa5ea4c723d78b3c14098096abe2e996da1d61c56bb86387afea5ad68be1d5ab09cd560e0b6139b6a680e4604e6bc2691aa4ef52f866512d80835a3d1094e7055bb99840f5a03a7c330b3982ed46fd)))))))))
(br 166
(br 84
(br 111
(pk 8 31 0x15a875d04f06693897fcba09df66158d4c85d06357a5ce5209fdfb0f1adb0f5ba352c50e15066908ea1dbe94ef6aa5d042a765f6c3cd2b3558fe9bc90ad065534a95cff25f055c8fe26fbca55a579fcfc3ac389d28deb9eb0404edc9b8d5720bbca4565155b9c46fbbd592d5528fd36ad7dca4118f26bbf56a04d7f8eaa509e99389960720cbf251042aa85ea48de33bcfcae2eafb4c1fc281d663d1fa6c198c8cafd700fde556e15ad2095fdfea3bebc57b51d51b3bf2bd55a330ce3f2ea228daccaab738b0e06ad0684b6bb2be9c7d5f7035b98e4cbe0a632a82b98d32a6ed)
(br 101
(pk 8 33 0x26e5556f570c5d16fa37e303f045d3856ee1a6c14d23b3bcfe1682c9d30ab4f145669a0905bd92961e8fb7f06c3b156ebfc9ac6ad6a7addaeb570d54278d5370cd9270f5497af1540fbcd264fdc353b23fc43a976749471ade2ee101b08534ca89406d3499ab5ab9070fe072eb0b559212cf841e4ac910e551f975ae4d88c190634336f61498dfde7dd48a4ef6f70df70523d68251a7bc6a9f6871a60d28a4a80adf689b076615fde990ec09c53ed72be36388cc021454d207b5b47d1abf92e8e63d552adca3cfe7294c6a5de02c9148309cc6332bdec073e0a6bcb85e027e234581a8c8ed76af383c838c4036f7d4fb545619b1b5e6d261cb25ae06c282c66b071dead3f67e28a48d6e637a95d1)
(br 81
(pk 8 20 0x22ab2ef6a63c570c6a1fda57936e742ab91ab6fdcbab32af259392727f1173d5b9acc92a22e64a262b7270e5e8ab3db53d3f45fa27ae17b18a828b0ceba0310697af15c7f2ed6acfbc03e8b6b24250136abca55c53b0f444f9063e593f70a55daf7f599755fde559e9fa5d1495e7c0f9e8598a542546c5e8be97632aee47f0b2eb5f9d9e51ae4199fd5616de19dadecf48bdf47883a2eaf26ae42ce26167170dbc3b70d8afada51d29755fce1ebe85ace03abca99f5a8e8d)
(pk 9 24 0xe3e8b179672a79bc8e0b063a6b506e0e028b7b3f82e34f5cf0f79e1d0bc5974e4a5d6f50d03d586be44db1a25850739f4655b59a6b549a650d6ce07725fab3823d22c5e0bd36ce698e811644bab562b3d1a0d0bd3e7b4d2ad9e4111beaad9ff70e66d4f1af1462ea7e89ded21992662f78347dc0ddd12816fa12fdf54b50a6b9751c3f9dfae23d305e72cfce9e9ea027e17ddbcf19f0168b4f3741c11bd7cbfd84be6952e988d6614aea68793d8e998eb98a378b411eb865ae108c1da65a853f8d76e77a220a6b0eacc56b7678bc0e5d068140e01f765d3eb32edcdf80deae76aa34de5f2bb159e17460a470117e3ad56e5d5cb4d5a54a1e971df2e177232fd464d19570cb951c120dbab42f1fc8739c54d2b920b7ae8cbd7173e26b83ad4fbae948abd4fbdbbd83fb8616f517cba08c4d43d6e9b64975ae0341d5a2e950a4105cb8a5747f0079dc31d4df7270f5f080506343fe9e3))))
(br 154
(br 120
(pk 7 23 0x5fe929a492bf39dcd36c91abcc3305abdfc02b3931f413da79894c3a64d89dea0ea7f6f2f85715dbc5bcd8a378945607398087ff40fd9ae49201d311cffaa15c5beb681cd5f5354661280f921784e53e73e6d2fbd5aa73abd9)
(br 60
(pk 9 23 0xdfba3f4ba4e73b4ad566198aed4999ebebf9ce5f4bcf87b57348af32c22baa1f7e779ea97fb78112508fa5f9d663a9b7ee8da3857f3c90ea8db56fce4a9f17e34f967b59f7649a3e9339dbb0417fc9899b388f8c31b6b7dd04d87daa748d6677087f3f519ec3f93bfccf5abd5e6162a7c1069f2c72a389cefcf32bbee387a3fc4cc7511f7137999ad9d6eb9d1c182739e091b2e39dfd8c821f67afd92678952604c3fb6e99e64722e44c92b1afd9205aa6134de605c94276d31e09ed27669233c5b197c2b1bfcc0d1539ea9aad215c1dfc065f34c137769e60407264109cae0206cfd305cf9a87e6f37404cbdf52fe62362ab451f395097bf8bd2505ab856c94c2b8785f18a652f59d5fe3ae780dcbfced5b4c2e66a98b9f2667dfa90df9e0add6a9cc05266924a7ca339f38174ca4330ac6fc22f291fae57eb3da637ab4cae5)
(pk 8 26 0xe769388ea574b84a9301157c36ce97fb4efd6483f711bbf352fed47e34a08bd2091f1519f7fac8b33fdfe5065697f04af592cdfccfdc7e590bdca34cdcc223fc334ecde7c94b37b2cb1f15c1a198a9f23708ff3ed105bcae69594980b1e48f50b027160cf5da93015ca8d057e963abea371a6d0e22b7fa6f492501f3b25e6920d6c906fc57c973af8573a961e691335febfa644381abcbee9bacea873e10ccbe5d1cd1361d2606f87752c0273d526eca912406755a91ffaa1fefe9b9495cb23a6afdd6633f255ee711f6124dcec2ad59d94e296036d0cde66f2bb9c6af4967648147172da2a648b33f0edd2749ceba0e95fd24c9b55fa5892bf2b2fcb397d3267e4bd5f45504188ee7b300f9eb32fbee3512d4b9f1ce7ca039d457d59f)))
(br 124
(pk 9 23 0xefaf15f0c0e65ceb08f107153f0532e995ecbaa798fb8c293c7cf1d7b7ad3c2618217709598d9ff267b2a4e820651051f8b1f7c63eed5667d6ab99e650f570331b780b15a60731e78dee654638886bca70c0f8cbfa8732e784a4fb99a795bfc6588abf5414cba7ae72052d458a574ae30a83054fc1d874b83fc297af175dd4dd7a82b4de6b39f4acc6179e026af235980e77a91aa65aa2b528b3d81f8639e782cbbf45f0a2a227a7ae4bc101c525d037a8668e61632ea5c250baf2bca829ae03af35cae98e1eab693a57f954562224b662320acf14073f02b98472b6b96ee34d873df2ce85a095dc30388ecf3999f8b8ccf6bbd44657a541300f85059d37bd42c74856d46f2b59db846c6cfb20b14b5c2db4765715c67a8384a6f35f4c2ac36a67e747f0ac8d64b3052c6b99fea82b38c667a59577f9984e7c311b1429bb96711bbe8c315e79e4b6d1f70cc367770e93eebd78bcabf54463f2269bacc56c36a41b2b7bb)
(br 174
(br 120
(pk 5 9 0x7afaa3e3cf846fbea96f5ec53555e3f1ffe8f6e67baf66263e975aaec7fc2d3)
(br 60
(pk 9 27 0x2ec5d99fbed496547bcf6740ec70a9cb865daeb5c23ec67f0759e5d6ba38bb4bf786e8885b54e6ce976d7841ff97a61cfe9fadcc35655beb3ad309c2cd6b7689cd9f945f13e7eb34bb492f270a90e5b9f66ab1e893f7f827ca5b812bdbcf3493ccdff70fc3ffa186d2ee585830226302b73ee297ddefba38888458a571539b5eec2873f652f94a66374630f2e34fa7dbb1e7840a88954673db61eaf2640bccfe05ca65d70fb2901349356eda219b5fee3175b51c2769984921ba36af6baecfbaa8d652a630ff7f9247d98fb2a36a56aaacce8a9cd9116b7318ae674fc5edad7472bc49c68db5d9761eb731826044d747bb3091c542735adf168c3e1438e7b71aacae166dcafa0c40ea32aaddb0f678a5c67b055191d9f85f304167dc927f798187a67cfe82d522e71c734fcf0af9e16823ed79bb12554fb9f8f35afc9c41f03a22f12a8e58e8d652ab700e23153f5b9ba955e2d76d25a0d1fa8af713863985151ac5bd56e24d185f5f3e4ff78e60c9f3befec7cf0282c7f5195c0e7ddff21cc7f30e3dfc2d326fa506fbfd74926b5fc5616c7032a9873df224fd51c10bcbfe8ce6139ad6e83951bbd)
(br 102
(pk 8 18 0x68dd8f51bfa7d6a9f4eec8bed27d44cbbc21eb1e996e68fae516533ea068da345e47616f637ab0b7a071c82f0c7e2ab7655ccf99411f4471accd606f56895fbcca6d296895d8718fd8f3e5dea8f7bd3f98ce65f5babd857f6a91c55a63d6f4587368a64ae4908f9267f1b0b4d654a8db548e1dab00e0c73fba36d4f6a9ec4385f5ebc8b3e62472e9ca1ccd763ba33180fd4054a5f6a81a638d2aeec15f43fd7b097fd323)
(br 78
(pk 8 22 0x2fcdd7fd783a77b047e7b2bf2b89847c2cca55e1af5bb7b29e4bb74332f9a7965b88c7ecff518f0414a2f126f76160efa866b380d1cab208e9490d37f1f97e940e92cf0463837fa95cb2928954beb70b5d1500c8e5734a94221dc105e398fcd957746519270460843abcbb8ca50e95ccb893c33d2b398cbae58a8fc8f9057c2aa31651fa85ec60ff11a2217d59670b417ab1cfe65175c76a11f6309e5f7aa5cbfe3f9806cf6b63444a2b717487208502c4ec3e61ac5952f98fd482c779ae4e6b311813180bd4554794c6398e9156f4b3954bef5b5bfc11f2bcdcb90f9575e2aa3bb9f0184e6f69894f2aa5ba287378189eda2ceae5fdeadb2e5ff320fe5d667302b723fdcc61c533a1d7f2bc12d4fd94bfd2c6cb900e1418d)
(pk 9 28 0xb38b3c1308b0bc0566164df6e1ae47439fdf7227dc8da62e8fbfa308d73ee6c381b74d12997c6b302e531c1033ec69e3df7f9de825fda598e8f1bfc7d8b06f73c6dd11ffbd5863bfc0c3a5f4273edf7bc87cd5974be6588c2d9bef1b3f5447fca7aa93726edee5b0d88d3f5aae5b5cb698597d05a78612e4fc5ecf970bbfcd1d52f88f1897bfd794bd178084e5f46943a8d79b52e3f0309f1b08d3ee13444a3bfb7a82578097cde232ee3a50167da61663e184e21d4601f30331c69b6098dbdca68925a549028fc2752a8d9e49f5308fc0277e36d2fa0811cafb8ee8cc2ba35a0af2e584eca5fb918e8f672ce6361b517f14dbea8e5185abcb92ee32a074f7a5ce2bf8bb042752893ab64b546c8eaf24ade9e2affba6e17a84dc9441163597dcd3e47cb2a30607f57e2e262668d81d2ab82bf4d57a9fc3a4f8b41558493fef484d051b38b557f2ce3083f11e37f2a6567b190e3bc1b78c34ad567bbd61b558ffccdc8967fbd183a55679e9ed30562a08ac1d39e2f2377a51a8acbd4c6512a7d9115dc7)))))
(br 194
(br 120
(pk 6 18 0x3d5f58e49f33d5485e1f6111cd97f7f14c99f72929e1fa95faffaf08e7f6f35596c97fa669b295ff77a6a9a6b2cbeb6e2ecfed3595d44ffa88d9ec2deaed7eb7698b)
(br 60
(pk 8 21 0xe6d66302b909cf35f0fdbcc65463f31646e39e6563149d38cc7071fa4cf7f42f81f9858acde52bfc543bea37b1d266d076284f61d1cf3d30567d81a9f63c100c2b6f82162a414dfa805ea3324d3ea4c3a794375ebe92b91f325bc560fab7dddb7e39f03bd58a934107c6a2b0aaf8de767ae50de6a9f128a577a201e7d43d5c46b7b470e39e98571f547355bd5a7bcc6f82c37e5ca8dbdb3)
(br 66
(pk 9 27 0x161fc4c279c4c7171644d18a53d53c82d3bc8a9f371a667f63e61c77edc89755ccc94fab18d29f4623d7b7a8d9567501f49e99b27c574ff9b0e2260e0fbd565a62eb7a08ec50f94f1f68c58ea3239aacc3b25ea49bc8981d51e90bd94f635947fb6df6572a7ac36c70e6ded355bcd54da9ff103a6d3a4f484ede8ab4cf3d559c9253f4f79a0e309d95a60a3cac36411639afb4f2e9555925bc4cb01e38f1a3747d67312749a7aaefcabde98fea2397cdec109c2cd3fd4d3f3123eb387179f6546b084ebc925569b31f0156fb649754a789ba333f1c57357883e476dbec7172a6888c57d754bf06518e98880e98d8b3a2635bd51b1d5262cc9027d97d44c282af46e30b4bd050372cc63b0372d753cc097dbd698ba97ecd59560fe796101deabcab57aa9f20c888bbf03e064be32fea53e88c622bf68197cda7936f9949379f23678d7838d693650b7d4625f039faa782ca9e2af25877d42edf8abd5f2237d78e9e59359874cde1d4f94bc4be162afb9898d942d651aa21d8b39f3f21b61cde8d036d1bf29940d181611aaa228df508f18a467c6a0b7418fd846f02293b6d59d19771eff)
(pk 8 30 0x13711f6f483e35e3f94f0ed580c1a0af332e99bab4f462cc4ca3f5951468f3c7858e698e91a786237f9926a72523b25722300a09fc336f4468197eff1f6bf91ead98ace2a118feb3ea595b96f05967132394b1d98bd518905e2cc40c1fe8c5a7bd4bf7f946365feb72cec6b331f46c59a6cc56e9235ac88fe61fd48d7a6931e2e0984e5f0afda35b2bb0323bc5ba0344cb381dea571eacd9ed38265845d24deb32e9ccafca3a799bdaacab311ec9aee41d06af53cb7acda64b16226b90276e41598d13e78c163adc878567f179e683663d0bc37e1455e1b9f6caf14a793eaf5b9677881bbed98b0e62e3dfe8d99f67462e81329698e2f375b9679b))))
(br 74
(br 234
(pk 7 16 0xa56f57f05bd0997fa7fd4029fc61bc1fdca5931b3d2a4efbb1dfcc2f5d35d977b51752faa1bd274ad32fe0d1b6d5aaf88f85423edee5b4cbff7af53b636f4995c2b4fc260fc8f8308f9d58e4dcbbf73d20566d3043bd2fbe3d53eef491703a334f7a3cdbda6b3a5ef)
(pk 9 27 0x96af3997513118281cd6bb3252d1b22e97b56638d0b1679b11ae6aa14e30130737aec2f8d2ad18bf8e14fd31b7b140e447bc2f08491de362be9ec2d2f45bed533662ceda80b6b526f2fb3c0caabbb5ca82d362eeee3a59cd7cc42a9626d725d49e35a98f858662df62b370c6bfe637e3d18ba77d7a4c140e2df606c7519fc3fa4d3e5353302d278cdeef63ad73a5c9ae7f51ad5579601cfe930aade6bb3d76a55e0e6d4f613d323a9254ad68d996578b9b97c3c952bf09571b7e39828f566065f63e984bab9d84f49ca30221b9f67a9492b32f81aeec703c133c9b3ccfed9d46ae11f6bddafeaf47a6b849393fdf9462276a19e6f14bf374fea50ec133cbb978dc094081943a4e3b4f81cacd72a6791b8d2c9b3794afefbb15ae3f8ed7e2aa3259ffa85f21cc92b9a40e97a56398cba972bb0ebf3b49924af52b30ae47d32c933eee2a52a54a785e83167de8214292bf79bc2524a6419e4b5c967e03598fa0d5ea4cb0b4146cf89f2ffbc0b8ce43720c6d64aaf2371a494cb1d676bbd))
(pk 8 18 0x3456f4a5189d95a2bfde93289e731cc69d102698b9379b9f0f5c0eb50665f44c69b494cdc69b23b57aeca55d369aacfbca36d992944793594d344e673a3318b57f9adca3c50e76ae4dea69b4af179fc1c3d97fa8f3f52f99ff42c7eb52a226f4889ddccb04fbb2ef6bde1fdea688115ca346bf5e7c6b98fd769e7a2022a33f1dae2f65a30a8b1b7cdcd731bde9f3cf3c551b5793446b7631de024d46d33e68dda688cdae1fce7261fd98af0673ca3480a64ecbe25)))))))
(br 181
(br 116
(br 133
(pk 8 26 0x33c67d6937e78ccffa33e6de2fa3f83e32679c851ba4befa19230baf5ed629a29a63573cefc7b35951360c3a2c991fb55deeb6b8aae9b2a3318feda0fb14d7fa779c5ab64ef239aca9b446f6779df8dbccf03fc318fefd6b26b95ca2b8a8b1a35a569197de61631b7e7beb156416ae8989bc6ab12f3d8a6b118fe3ba8c2df4722a3267f39bef68bc57f6a8ab3a644cf3f075adc35a88d8a0ab5f593f6e4d239f7bf6b93e7f368ad908cd63962b68fc8ff4473d8cb5a81e3f5fdabe6b23f93e2f195e9b26b15e215fa28d18fe166b19f9)
(br 112
(pk 9 25 0x33e7db526b147b7475314c5996d2f8e43712d677256eabd61c6493818555c075425e7859dc19ef2acadfa5f359baa1c04aef907c7f7889b3fbe9f858a92eee7cb08fe237d179a3aa922c45714230ae3b09c83297136e2be61c66f12dac7f9ee6150df55f79bdf726f5532492b58c643959c4635af79e77e398fc44caef9e77033d581e11661331cf356b4853319578ee99fbe613a4aff3d8744628d7bc3d11633085f895f5e956178e62952bd8ec6cf026963d35edb8bbf7b56c94138227712fe2e33d2cbbb558b5f3239af84b5ddab9e0fbc42cf1f0f09cab3f12ca84cde1f8c8c667cc05e3be594467205fa52d32f159f9c190eb58e5a2bbb15cb2ef8c468fcf317c3c3959c6b1bb683ef106ec528f833f23cbd20f818f17c649bd8fde1e067e4e43380ff91da4c46b173b1af8f907aff63ef2a08dcc9bc7a260ced6c7845f610c97819c6e06b5b145e9347b3a7b31e78fc7259d96119fcf3462c50456e2f3dd7f59e211ca9be231aeeec76147b3a99636d13393df3e29b178fc7feb657dd7)
(pk 9 31 0x2bd5eeab59ba311192c7e06f36b52388d8ef125995ac733f0fcbaf0f57a9bb54790ff5dd65e3741f25e573f2cfe1d7966ef612c1123abd3f0eb9677e5ab35c8f4bb21bb774bb6a3c18ac87c17814b32d36d53dab4e7e65977df97e787e5b70640f4db866f5fa3df2c2d7cf1de93f14d9c369e73d73c73da2ca1fe29cf5eadfe8bfbb9ad5a2cbe778f61d68b5b5d8aca3ee379d68736a32d6f59b4f26ba89966cef01f91aefccb6e778194b6b5bd92b48cd3f3c7d0fab40d36b70bcfd9e2c0cf9ed62bd91ddaaf97d0b78b15a2af5b56e06bbd597cc67b1dc96f1037c84e392e81d19f4f1dcbbe3fa619b26d356ec52ef56bf2f97f64465f8b1de9bf3628ee4d5fbac72232fbeeb2cad70317e78cfc6171fcbaf24e87b1ccb6d19cd3c79e9fcf774dc3a4d3c6e6f2be12f95e7e7d3b9a79ad4594576123309ad2cf90bcf08cf233c37bbe30cf7d33b1e1379cc475a5adb8b5af11b2b961d2af58ec64b679bc77318bc07de78bb5477678b5bfdcca23d2de1e08a6f87acfaad238fb6b856e2bc7b29cc33f581bdabadf719dedeba08d9e0ffd2dd6ae6c67bc53ed931a64f9b26bd75f95)))
(br 111
(br 157
(pk 6 15 0x70eb5d362324afcd607e7697f95db14b88c4381ed717475b52f59f8c47ad36e501c93e66b957d)
(br 164
(pk 8 20 0x3ed77a85c6a714cb54dadf0f6fe5fc73b389a39c507fae9617edcb7fbb5efc63d7e71f75d5a1d2a6b9ae5bfd267d4adc64c9fefe50fda61c545e9aad7bf31918e90a8bf2bf72597ccb2dcfde64717a6c724cc69d69a76e9935be83e3f8fc1d7d2260f99c5f6a7a98bf56e9b269be0f7156ad511cadfd562df0f7e03fea7f0cfe6920e9a6d71795d1dbd0f4fe353146a3f0f9998ab634915c1df20f11c1f3b1679b1f75fee30ff723c7)
(pk 9 24 0x7f267f35d7d7e5fbcdac3db73e4a819f5c1a6d8ae4ae58fedbf45f5b8fe8983e0dc574c57cf3acd3b71d06715349a9132db6a6ea50a88722ee5a6ea573874272ad7f541f5d17cf9f50ea4efad3434bc15d7f56ba2b8c9304941b5fab969b874d70ee9b1855c4c75158a1a6936afcdb8e6be987dce9207ff95b7257a81df767ad457e2beb3d7e55ed396983a55e2e339d9e06c7736fab54df4352417b7d7ebfcafd61c977692493c0ef573d5bad7e86bcc7acf699bf2e4b9194a5b24b54df9b17fed2b8d40c476ceba5fcae7a23dfbffae3e4af17fac197d80c1d9ec50e80f4fe9bc46575f9518da656dc7706cf397f29b34b156223174bd8c17aeed379af2e4bab8df6b95c8bd59af7e6dd331b4d8abf3f855f5361f9febc6295d8de7cb1f92530dbacbe6f6ba2667ef0ce477d2dc188eb4358bc0c6b4b09cd7bf36b67062c55d1deba3ade924fe35b680d449b2f32fd40603b7fa036cf32c3ba67a950fcb5075a178191e5)))
(br 96
(pk 9 28 0x630388de659cc3a6c57fcc65e01b3d69a7d1e6b5b69e16f4fee6bfa85f39b0e352d9ed6a3ff31d34cd79435fefa64b17a369f588e51e6b03c8ef32e95579a69a03e07bd5b97cb65d295ac0646269786a6730867d3cf40c4b7c25b35eb85b4d39ea793e1d2db1d1c0f818d58eef11b79bd0ee989f1788c1f5e40d98add35de6bf53e56e558cd317b181be4ba9f135c5ded4f19c436b3b759f0d16e6707e3cf505feaca0f9ad85343d5b77aad6e69eb9a4ba338ab1fdc1e874d41f2f873ea2a5bf3578b1adea9f5a8f7d4ae35662ce846aa039c934d68f0fde62f9f69e79018bdf2d3dd07e6e9e97f235b35a9413ea991399256216673ccf3972488f688e33b281cd6235887b7f26bc4925b9b87af521cc38afea3a2d5546bf517a6ef10e45a3107cef730e996c4d9d25b52785e1e88c8b8ea5707cd2c5026da6f350bc6b3701ccae8e66b1af281c4655d703e3d19c4606875f24db7161e19017aac433358e4e19f8b7de9701cf82e3db5977a3d6d43ac271fd3c3cae846aad73e6debc21bf357b14ba7324874af39c67f)
(br 152
(pk 8 26 0x3ab543ab574d4abfa7ce5a2693619758809275fe931a88d6afbb4396aafea52a56bd404fc75b519d322605e6c19c9833ba0c9faadb4f50263aff6e694f89fa3faa5064d29fe73e9d93e19b5562dd23b4dd67f1aebcd302ede9f97c39ea021af7b9612e8f4c97af3be1a2adac65e1fd342dd6b09ac6fbd8bc171f86a7f1e93458998c472350f4738e5b3ac722f4a39f27f9c1709987beabff54bfeac2a3db502e35932590d4d1de0bfa9be9772dce353f8ef3aa4d0d37c6ae705c1b061ba7f7d2260deb56e1784c5938755ee58a92db4ddc6b15d)
(br 98
(pk 8 20 0x1b5778dad830cac5ce6454a689bee1ab537177f3442e5ab4d4607629ce4bc22f42f2fe0dce568bd588aa96ba2a0feb6c36e1fe793e0117bd64f9367b632eed1ad0b61155b9b38ae9dfc1737b6baf5c5bb867f17f07f5344b80d54fca3d7698add77b28da6961fb4eac07c60c8ff6e2dcffd60cb9da66b4dc5f6a1ec575c7ec570cb79e01fd4d1968d8e8b5ad3dbeadd562e96b1fc1935742f3d9adf58d5a2eff097d65b17b15a6ab0e85e2d465df3c54b5074d879b751)
(br 179
(pk 8 24 0xb626c355ebd426d6c43d18ad6ee166cec3ae4d54f153d5eb9ce4350754bfa8bd37cf513e8984c2a9ed19f3ac1fc5398d65d118d1aa79507ff54b49b5438fa81b186b4aa64ba9b4346a17375a6022a21e5a3e97a6b5b80e9d3a3c2fa5dda215d7610e754e1bbfd69a9f3ee19cc9b9e65823466efaa1ac52d92c659528c878cbad1130dc7f26db8d6c2aa6bace1fda5561d7e875611615731342f3d10f0dcfc67fa8a9ce7c16a1e4b7a9cc9ab53744e21c57440c454abba4e6ba7aafeef05c43dce5d3561a23e359747)
(pk 9 28 0x77e32a802496bffcdf1faefde7f678667ce713b4cc2f2ed7a2e9ed5e8fcd62ccf868f5d64342d356e4624fcddd75a318ce632f62dfc7e6b231ad26adf86c02e7c395e88758a87a5c671779d871e5a24d1e8fc39d76fe5e070126ed125eb9b0f86addb59eb610e3f843a139b8aa39af43f9e43f9335b9b6b5798ff05a7ce6492eb68ed9981f9fefeb76d6bfa943c93cbb92a1a4d1e975a61702ebfc739ba885a8b2f39b67062fa69db8372d9259f8c54c70b628bd77a30d5a6c669bbc64e723e720fcfe4b35a8c2fd77d1537add8db3fa9772ee3f390b27ed587ad3d4bbe3155bb740f9f9ae6a10f1fe5b56810fef52885f74b671aac7ea92557d05d182dba13e98d63db716b8eb4f54d0fe167107c2675a07edde92a99e1bc34162f42a964d732dd5a55155196bea7e0bd15519bba66b1f96d5a0bd3ec09466b70f5ef20621ffab18a87f466b5b96dae0e038e4f0f3d1fc372ce4d4dc01a3d7688d4d7f55592ca36bbd4bcfa7e6ba8ca3d355ad85e34b7da22c9f5b85e321a9bb143ecd455cc3f9cd74dd0670f5b7f47)))))))
(br 191
(br 111
(br 177
(pk 8 28 0x9b8be09b960c45f3bd27434925dc64dfade8f45de30f9de62a3cb8ebfa8fb71ae17670151e868f7e97c1c1f43e3b934878664c86c78ac7a572f99c10e173ae7490dacc37da5ddf68f1fb96deb928264987c5ba396f1e35127bef22882d78c726ba0c9e91eeff33bc32671df8eecfe35c157633b4f675ff62bcd378c3f570dcbf1a72c5fab69ede98a1b8fcfe4b87c9ba1adee747a576872f0fe23b27e83035c63bf7bccc0d5ebfcbe498ce9976779fdf74680f1e4d46c0f28c6d303932381ee597d2e6f8c5c65b6995fbd4a99656f46b5a4990d97d2effb9ce2bc88761d929bb7a86b86af1f71d7fafc5e5eea359721b24cec0f8620797d74de832e407aeb143a4365fb33e443428bd8d74fe5cc68920a618ca3c5f18fae8370b6e4c87fe738ab4776386492f902f5ddc1)
(br 96
(pk 7 25 0x18c5577abc3a8f31c5614b777e30f566325af1f3f815d89fc3ba6434babe26eba0d8640f5ab1c28bb9527248d4de57af8b6bed1a0c40e1fe1a23fcbbd9f045f21306dc98c0cc6baa521bdeab1abe4de19fdd112daea4e2f5aaac671cb8fbadaa6f1181eb16bacc6a06ef69865951bbd)
(br 195
(pk 6 17 0xa523ec4479dee819058bde05825d6aac44ec643c83ce949c83a62e8ffcb08376b167aeb79ba323be3c663bc19e91eef2e9de830d69b5c323d1dac57c06d75fd76c380d7eb4f98d)
(br 240
(pk 7 24 0x1958a39974b99af3b28749c27c169a343219b54924dfbc07f197f4bb1127836625830ed6abfac40d9e3f656aa34e725d58655ad3de98a39fa6f58c969b8663cbf8a1c18666f1e5625fd34329347b55df0d314f44b5f18713a3432c650e03deb553747932bfa3e94deef35)
(br 42
(pk 7 21 0xeff4dc8e50e0bac50d2f9bc0fa4b9c06cd425c787361b1dd378e2de0a3febc2ea59bcbeb1248bd24d34b30ccd3c397cc31a8c86f8ee0924be8f2ce4d49dd966391e482b7cac68d9044f17cd4327a64d32c9033629909cfbbd4909bceb14c92592762aec63efe5ca3c9250e35036312e6e34c5d5)
(br 33
(pk 7 30 0x29ec755b674697d1e59cd3b702367271a855581dae237c91d626f1bc6ab11da957f1b8febc1899ecbbd5ba34498f02e98df5f4b6a85a8760a58f3d62debcbf364df796a835a37a36976996f62ef47b561a03f8a5f75fd2bce7fa8f4d)
(pk 9 36 0x151a1bbff043320b7818174c415d2bdbc7628706b12d4e51a1d8ca3c0582d7c63f0eb2986b9035bd2398fadd0d1335fc7719c0ec7820ee7be4461fc3bff1f83647cd8b9972bdbd5d4dd361391f0d2ad586876382de88de6d77c991514d8659eab1f979623bd34b7781758af98cbf5a2efd1e9344b1be0c76198fd36c66f589063c6fe98df5f12eb5defa23e5cb90a41af4264d61c0a199bd1eef868724bfb83fc34ee72c330ff668f378e84d5ff0d5f09776bfc6f0f91c9acaef5d6390526026bfd5e19c78651aef56beb4f7a0d8deb7c3bc6397d2fac5deb39bd3dc518d7472c5d97778fd2f4270cd5a638f4341b23f8f82e9387ede1bf0d5f0fe5d7d4697ec40365f3f4b8be141cfa5f6ab1d05bd0672cafb70352ec3be5c7f4f1413c5f19da9562eb24be761dcc816c40b945db301608339cbe278bec88bade8883282c3a23a605ad4b1a60d90d066f2f9ead819bf88d06d7d26d501c128717e3dde6f35)))))))
(br 112
(pk 8 26 0x184c70665e7e9b0e48c3feeb3c4b04718ae3fcf811313ef6a95da2b3614f84e3bdbc5b3a4903e3eeb5b92ecac63749a3df433dbdede2288dd8608ebefda0a785fd69b5f08c2fb991cde9b58bbd266f9a337118fc2d1f9ec2facb5a33c46da6f5f09d260f98d722f3f87407946d5ffa31b9d7d5cc71e6547bbcae069cb5f788744fddc969917f9d2ef1c66797be95e17f9604c274b94383e9bfa5e237616d838a2899e1cf9e96c72bbec15ce2ab45edd32ed0b17dbf311ec193ac978cc7f55ead39dbe50ebe7d3fb69623f9f9571e611b8f1ef17e61cfc59e28bc5d6e584e5f6f610fcbd959886e8f7dd7)
(pk 9 30 0xda5d63b7abd499a1d6b059d03b833778dc9cc3a1beb8a395112ac328eb11f8058fad7864108828ba44db56a7368e2806ced3edab1bba3c9936f2d1e21d2723c2eae3beefe65dcf220a3d3e3b5898f8fe6e572edf937174da5ec263e06b3e0f597e2eb9cc319c1586ac3ff5db93779cd8f4a6e59dba1f0456abb81a26fb466c541588295c7ef30ef3c4667a5d682f824b1197793b3d7e3ca6d5ab749a3de62cc667b0897178c2ecde0bccef3f3bf69def1ab6f0778f14162e85e159f04835669fe617b5d858acfef34f0b1f9e6724d63fce05b79e40e72932b193978f2f312dbcc69911f787f3f31d5a6ed5260b8f33daf5a5fa0db89bd6837159b43b6a93821fee92b75c83f2bf6115edc3f9f88d9e77dcbcfac0c1633cdeef390771c101e539ee412811dc73b3df2b58296d7269a7df85617e6417789cd3c8c8269edf8406020cf7cd96b1e20829e4822702f1e022316b072ae5e6bfeb0ac0a9b6e1bf295c2bf5945aaf4c13ae3d6eb51185d6f2ebc39779ec2d3693b28ac07f9f18ee6d73a6b3cc3ae6bc698dae7e2bfbd056ebbf44dbd39e50e478268d7d6d5f)))
(br 133
(pk 8 27 0x1dcf639672ce54b33d34250568aeebf014f9ec3fb44cfb24b39d5ac6b394821df90ffe265bfeb57aaf0a7b2a081a5d2de934ce6d7e3b80a7cf6bbbc416ac2df4543b0ae33d818ac7b825f9fc82b3aad361602f5b18ae5fb9d65697eee4773966bd8ebf69e0dd3e7b2faef365959c1447cf0ffe80ff155eb95ed70371f63addd63f98dcef4819248be57c9ae54d763fd26d34573b9afe2bf06f042f686dc7d60f219eb22607dfe6ba8aadaaf92696ff4ebd13ac9704cf570963aaf6bbac514d6ad93e8fb5de6c1d162bdaaff86589c94575fef469c5aa990dd1eb54b8fe6358d93679b36749367258333e7cc6143fd17d1f535d6bf56ed07fbf030f38df29b162be61ecbf9e7c8672bd659d9d417d0b65a3)
(br 112
(pk 8 25 0x5f059d2cf171eeee3be781ec778b6996c258c62934f92592044cc29e3c947c270326f1e54bbcdf59858c58c2f91c812fa6c2b774b945562f3bc5819f89226613967499cf1e514db3a970355a085a870571a0ab58ece9453697558587c7b25a31af1735e16ab41259fdf473d897fab4df0c963c97bdf27dd13ed99639e47a4857ef5f0b3e33c7e858aed3bd77010a997f4beeb6783f320e51e377238bede2fb584e9747b0b31031798dd67f7dd7)
(br 105
(pk 7 21 0x3b8f4ca4f796d36f783e7784e0cfa04f3493e96b5b8c663e7373bd8dbc319d8b036d3780b3167b29252c176e479bc77d62d40d9eef634dd5df64c93d70d613ebd905ae4fb657c39bf)
(pk 9 26 0x27493a42cbd84bacafa0bde3f8fd1e033708b9fdbda9ef8bb1f5c1679f8df9e2792fde3188df043b14f3cef261209aa053e3dc9d93e277e9e19266f26a7b58a9e79b52fec9a25aacc1265bde6b107f8b59b92408dee76d5924ad74f11f05399a58570dcedb595e66bb7ac41fe2ff4b021f617249c3eff49957e6fb7157ce9f64864e2f30a7925aa4e66f8bafd8eb702e4cebd0feb503e4b6772adfaccab103c320282d3d18bc4a2b75a85beaee6f7992eb49b8929670dbccbd6f39b2f80f26e3d2e935fce26f1c3c29e2ac774d85be98fb7da7aff05c251652f69b584de9b327a4df05ed47d51ef1cec2d1bfd9e711f67238a0df92e778358a651e37cec99bc8ee030b9dfb432067bdbc45dc437d0d88f9df2f4b1e4a127f792c76832e7250b96b1e5c8be70f89b3fdb8fa1f37d680f9fc68cdcc7dc3462c2cf28f953e0a3c0d7e630267920dbf597c0f88fb546f07afef3338947c3ff3a4c29e8f1d8777911f33e93d20ba643cb891be637c0ed0081e3bfa79832de17363bf0817cacf0b062341e4149dc4de3b035f0e44bcf5abcd6e41fa9b09cf3bf36c797c94fabb3cbaf))))))))))
(br 102
(br 111
(br 105
(br 171
(br 152
(pk 7 19 0xb1ad4b96f9149aa8d4e2702e531ff78281709e0794ddea751a88d7a635e3027ef71305f240f9a78d5c2788f9be0baed459a5d57f5fa22a7258ee31f168dde43b827b7c327536cdc759175237e6e1965ad)
(br 174
(pk 7 17 0x22ef53758fcc94be459ab565f62ab7d1ec6a337a490790e03d4c63bb63a2e6f6bc071b0c8d48d847c4e2c0fb0d4ff4fb3728ca1e2cba8f295597dab821c1e13865bd50f1a9869b86e5d72cbecaf748272b85db7992dc19aa6a5be304f624ca982719a34eca323)
(pk 9 29 0x1dbe83253bc954bce98335a09cd4353902716ca198e5d63a87c6fcdc9216fbc5e7bd447953a5945f4b67b81d95fbad1457d9d73fc3b5d2bc1d37f36d3db9f5a7bd058fa0db71d1f41aa73e832eb8faa83a24e872eb5993d5aaf077e87cfa171e04fef5bbf655770f1c3c0b8f9686cfa10fdf6ad1aa9caec95f05be96e3a5d7eefca70d43ab751ab0312ff157beeb4dc17bb419db04f1c9e449858f26f77f47d392dd3814331101bbd074bf9f4ff740ad66dd38a31b1af194e2f4cc6fa2a835fb1e81efc03472bbfb56cb09995d65de31181d6f4607e7772c3a068d7fb165d20ddae9dc7d8dd66981a0c51e3d758516e154fbd2f2be58afb06fa89ee671c8f71665b4f1f93232ba40ec60503a22c6b7f4d3c49b72db34beff9f553efccc4a25b1dd4e351cd5e396e8f038a20d3dbec51036dd1e237793905df27711ff786c07c63350d81cd75a7d04f5b569457d8078358e226398c2cd686d1f7e56e5f505867568ec9293292a97dbb7db4deab751117c661816fe1d99d269ea7814a3112d82cee07e130ed7d83551a301b56ba9c3617ccff40e7dc67d21c04fbec1385d598cc7f4fa0ecaefbf52ad8cb77e72c099d97fff8d)))
(br 156
(pk 8 23 0xfab737c1418661d2ea0279d5ce0d6207a97bceb88a641a83c372d87476a75d24253821e6793162c4297caa2103d6ee58f5320f81d5c33be7d428963ce8e0628c6c0aba927a1c2786657af8dfe5e98fa5b4451d09975d5343e3055cc4a68f7e69bd728a23e831af7a4c09be5fb2fb4f5fdaa6181a07d694e03cade029eb8c5fad5749d5ebf03bec7926faba4aab7518844383e13c3352ac5ce07c1e1d2bb197f1e1dfa98d276f8d)
(br 157
(pk 5 14 0xed8751bf676a503b74a6a46eddd6957a1dea8d057d)
(br 166
(pk 8 30 0x577130677a9dde94eaf213c920714d4877ce2bb7876da1f08406b4c59e997aaf2d831476c29a300f9c6f6d49df29d1603bc813c1b9ca4bea56a875b7e9ce069328e9946e5a6eda52938d52f4420bf95fd58e7fa0e04f0619d756fbc29d2aeeb4392b41c14be274e9e352daef18da6f0603938bbc6372bb0e63237ec3a02f5cff4186e1d6d9bd8c1c73fd3b1ce39fa0a0f963b24a8c674bee9fe0c42dfb558870cdc36138130dd8d749bdc94ae1d218d0ced30187643ea0ab757e5)
(br 143
(pk 5 14 0x3197f1a9493830e8edb419c1fddb2a98f461dd581cb66f)
(pk 9 24 0xe5a8d3709deaad4c9f745d8c1f1dabcd317f2881a0db4c364c982e01fd0ced649397262b7ac4621f5133f70731f181fd3018e9a4c7a4e8ec0e21d6e5f7aed11cb70613d276f8a9e5fe9d25fb1ef0a507262fb7df71d9a95fffdb0f4bea677bb6138b1dbef1ab9cdb5f36d5cdb3b2a8c84ff7aedadd27579964906ba40e3b2aa8f298dbc39c0f6388f4db4bf3ee43837a406de5147356b45f153c8efa0caeda753295ec41d6b43e3783e53a53e4ab06216d94c47f55d2f4beac4a2ffab5326f07cec6397917c43dbf8703cba8e417067c975b41728aba9406213d6ff4dff06b47c3b1c1d09ab64d8c2875e532352f27613ce7fb835281b1fe8877dd46f555aec7603ab8766a1f6300d5e670858fe8ee7b80c773915e954406391441e6f5fb8b85f0337df707e995f945701e0c2d6c16a5ff8da67ad31c27a4d62ff99575b40f2381afbedf782c038cfba1d06265fd12532f4c6cf4853e8c03fdc62f987fb1100d9926545111aa1375bbc735a0e43eb14caef9c1cd6bf6af24e49fa5134f9d1b2e95a0eaa55be88fa65fe351aeca2e7f92dd8cd316217d3eb4ec4c6a39239aabf1ca23564c853e8fee61cbaca4937be9d8ca9))))))
(br 96
(br 133
(pk 7 18 0xe4480d210751c213d37d56c67b7d9568eb60feaf5b63e518e65887b3ae3e84d7c56fb81acad6475696d87dad3cd663d89826fe6eeabee1cb1b34d61d3220d0acd6e3eddca2cca3d78b8423db70eead2aaac175b936423d0ee4442d1d5ba62fb5a4f19136f1f8f126b665add5331978c9d8d)
(br 140
(pk 7 17 0x18d740c5bae8b019e996034bb5832145ba715635948f051232b1c2e98770309699b6154fa660d7a66946a9c2edcac653b34c1a3447551eadcde238f5a51e9d329ac2ffe65051ac48163d87ad)
(pk 9 29 0x3e8b2e828eda7a358c9b0738c3b93c140e8ecd697c9f5a7fe9459e4f5b2974cd1a2d874d677d6fd9b88c166b470693fa9cb66f32e6ead092961d6eaa0355ab7638adc7c8e0a0e49cba0c4310c4adf2814c61684df5f79bb3a5b52b296f93c8fa656a9c862efbc4f7dd1a972115443190ac4b27937bb7d66bf66305958e98c92cc81c6596fee2b4e4934a6d8d3e8ada7a38cb2ee1c23b279553656971da135ba340e3f94e50651a9b655c936938e4b665b77fc9919468b26d1da796eab5e66add365569fa667dcb70a2161f4c9fe2eb5bf63f8d607fad3055b8871c3e7d294d3d1cae0a2d7c550ad8e3599d365572c770353fdfb444728f5d2fd58a69b23b182a7fab55e779ba72658ec255a4761ca4adcaaa7d7fe953201d961cbecd82d9d3f6d6ba07c84577da57fcfbe32a91e84eb4475f19d1614741627427219ad8c6724ebe3a359dd2f561595ddf2705c7509d9a6b2903ede23835ca9c6fd297c473b4784b1d574b828b0ac841d4dd4a8f23ece0fe420e2eabcaa158eae51ff416af0c87729792a82bcb27033289ea547d6a4f17d94d3cc75f160b1a6a01ad8472103996ce8436e63ecd09050f8e45bff87fca493d)))
(br 51
(br 204
(pk 8 26 0x27adc97161d056980d0ce5af95e438baae2cf7257ed144b3a225b2e892142bb710e13f1cafb3378d4f37f3d11b1db62f08544dedb9df5f3e81a694bb568c10af8e87f1b9f6bc216db566cfbf73bdb7b46b51dc9f56eaf5d0d5bd24adc2a39eaa3579ebb64ff88dfe2387546063d10849e8feafb8ecd376759ba495264f358b149fc4e8ec3552ef57ed81fb34dd46bb07aa576b94302c9cef6f2fed31e828ed7fb6d7c6419ddf63a4f4626cceb90516ad02fd17c37f93e5a1c87c362e82a383b72f439583beb1e1ee52512a8eddff5144fe4db581f35db9a414e4a199a42b6b164d8d67f05d331df7528cbad17ae4d6efd18d623348741443768fca7d318b05afa3cae28da4be5a77dd954934b8ed9cccae5b479bcbfea46d73df8d)
(br 177
(pk 9 28 0x23ab8a2c7ff944eebde0bab694faf518febde17adea8d5fa60e8cba5c663978af15e969c1a878164e02ccb51144ce94fbc893ce071782ead49d481f147df4a062f39f1ab5276f5eba1c1d2a36f4fb02f7bc1ac985d3f13077a19df1d43c93a72ea93ab4ea16233a8b898a723e49e752f7851a7639e449525d47dc3158d695fff7b972ad2894e6722e3ecba82eb394e0eabcaa078f2ad6756efa6910f7847068531cf42d9ab64b893d7b488c420e53b8ccb4bd29bd49752b3213c914ffc1731ad98629a187945eff3bc14bfcbd5b762e71893042171ab5a4ccc588e7f7d2b41cafbb2efd4a63c07229f5a13c5e57bd53a0a785c8fdec92bffe06274d5bddb28c69293227265abc5e5d49c2c7a0a51a395bbd12f5e9de82e9b7797c8fb60563ad9b66a320d57d2e2bdf74381b6cbe04c0f58a4c3bea026ae36c85794d864ae1dbb50f17da4fa676ebfe0a058f5cc684228996ef3f9de0e178c9c94b7a1d1a377d64ca3ff87f3383951f19db60bbd2619547a560a158189fcaa692903b8f866ef5b865748568dc9c16b449ef5674188ed6257ed8ce95d24ffc717adc039321290bcfe191632c439a03c7e5)
(pk 9 30 0x3bca525f029ecab3ff81f8d6f4430d42df55f2965c3f8cc5fb137b662fdca74fa14e32fb352771316355d03e2ffab242fb6030efbcbebca6e35652d853bc1702feac907f5488b29e80adebbf6cdb35348ec7a3f9bcb65f2aa6e322131b8acde355e40dbd65196b149867ea5f4dcaa5bad0640a9703dde1dfaabc0cbeb3db187e98fe939a5ba53bd0dccb05d952e4369884510c4be6f429bdf937ac7c6f47f4e874bbe4310948312eaf20b944bf6e57cda6e1d73843ea552da3821060ca3b9d968ca349e3c08cbecc886fea16be77e8756bee1796c16ad4dbd4e4f170bec4d962f91ccbb90976582d7c8632c1adc5f6b589eadfded361cce778722d5edea4e5f0a518bf2e4dfa9498c84163c5b88e7ff52dbf62317ae415bd07d327a2194955a60b5f6f4de3d1fc64659261446555ba4e07379a4978f10c680ec5e357bf663fdeb74781c7afbae56265f7588caa475d57)))
(br 78
(br 177
(pk 8 19 0x35289be0b82d6dbd2aadd462890cdd4dbb7031526de39f77fc1cad666569d86a075f125b0916c3999a5d36550398f46de948bd6f94bc88bd1dd9266936c495aa492165b518d58ebb2f8c827bee19c9caef9631d0bd63824ec1d2dd38b76e05e54da9ce4c7a6e71975a0794e8e2ff502164eda8aad36192d9944346b734932db24bd22417aaab97fc16340a5b638328def42b357a83376af8f)
(br 231
(pk 7 22 0x49b4f75ce971da93f0bd740e2b0fd260b5d060ba71a726ca141dc98647e7f02a8c0e5d2dd99f7c63eea5bc19c181c5e6b69b186b360abe5d8765dc45378c570a19d0d273338f1494a8e8f05cb66f53fa83f2f8b7dc3bf50fc181cbec5603e50bcfb8dc85ff2dacc16345f1aa3c2c0db60c85ad013249f73b33337aedb6a70643e93acc0eca8db9)
(pk 9 23 0xac8e23a88482169e1f190b77a274de8c976ac1219b705c1957b7a4ee3a335b7ace9465a553ee4205b702e311d7c193f83a05a8a3ae81c3b970d43309e532182e5f49dcec3856263c289f91dc366a7a6e2221c435611e4cd31d0ce941da38862412be6f199c7957777205698333f196566f10c48bf8b69cb833b728e3c0a0e327a6c3ebb95be37d4a1d2a8034662b6eed9bab97bd519254ba3eb41be7e13ba195bf1ff2e038cc278cbbbf71752f2d826b54fea0c848860b350675e2163031fcfc3b096e8516e7ea44303378ce21895d074177a1fc15f2078878ccc74db0f94b0fa602891483f2cbc992257c236310a64375ba6db6e709e2dd3ab7d43f7acb87606936a228dcb74c606a1b075756e0b0a28a8eb4068384f2e4a79c16a355a6d5a242305c78f1f75221cc97cbd5c17b8fb28b1ea7ff702e22a3c6552221756215b94edb3d68dff5f655884ac0bff96c275b97c56ab630ccd82ee433858d)))
(br 177
(br 24
(br 116
(pk 7 27 0x1ee71f219b953c994df3421c916a223e99c4dd5e59c37518d4ff1fc51a316a3c1dad0ce304b291773f5842a3471ba8fe14faaf2b7d445e8c7f5382cd8af1a6c7afd8751eca1b91c4639758ef238bd4485989750e4ee84dce191be47a331994ac5efd8e47eebaf051475ef54d9fc1fcfb445de47a7bc8a21951d599ac3)
(pk 9 25 0x9d0ff9c8f29a5d279bd7dfe9d6959f79670691924ca52781a36ff14f3923cfb0b56c64a46c0ff7a2e47b7cefc924fd4194785c3edde88adca5364755a367babc5fec917ab7569e449ead4f275243388703cae06d0e3aa4d720aad70d1ab147927699914c64a09ad0c974cc8fe1b5e470f64b89a3fd3724ac3a1322e52e70c9277a46c04dfe8ff549a8cf20780d3a4923a1986351ea67213396a78e589995893264a1ca74f509ca1cd9b245bec522d7a4cd7a45aff8a7ef4ad618d43b37d920653213ad30c2d353a80a7a89335e355b8333bf56f52e9b7fe34931be5a21292490c177d2fbbcc346a380a49de93a6197c6a33b602cd592995b248ef7ba74c66910e8db8981a5d252bd5c4e9dd5a13a6a234d725bd237323a9deae275335e6546a364c8329bfc4ebbf6c245fe25df5bb47c1ac6d5e2d00d0c97d44b0f323490d6ef4a387516a74922388ea3b628a3424995bca2896f9556e265d51af56f4e449de549335a4696eb72e7d86a2d64925bd0d4eaf54c86aafef0153b948d2f0b5bd4cf1314493bcdfe5ff5a93caf25e353257e7193ce4424943bc45deab2a84e9dd1c47328b5b0eedb4b96e3567a7))
(pk 8 23 0x2bd4eeb0621aaa8856e0b83e26c422f56d2ac5bab749cb3e50aeff37229b510842ee7086b4a7cd29d556f95a6577cfa86f29ab72be5a6575215c0d5a93b4cdf5ff2617a0717d18ab0b476911cb998ee6a0788f5ecc492f54c82effab461dfe3a4212b90c46a729c86f549c2bfa6dbfe938fcff5e08feab7a575bfe59d1155979ff0711c67d302ebceb662abc710bf6075bdfe074b4faf11b281cdf445ff10aad54d329d5c862fa31f724ef34e6bde7388ed2dbde98e2ad5f7aa364986351dbe86beb1e293ef46ad1a66e356d8a77a3218f47f22b57a6c140d945f760be8c5ffa037cd1fbad4451571466c2776dce92abf5085545f69052ee3dff8d))
(pk 8 29 0x3a2b035d0bb272faf1ca5d360c497f90d4ce0189d566b91cb264e192baf83503062a79b2b163d05852bdf3c7c53760566b1dc7d93e220cffc1d0cd582d56420d4ce945f5d68e994e95e322fa6dbe57b582e217fc1dcaef3f007ba3d588ecbeab0eb61e977fcd5decba61ac7e3b0baf3f83f16d3653eeab97c8297edc0c44f066b4920e8a35e274abc56d3f1c46211e9299d58a9ebb28b0eb10f4d1f18754f975b87f5f9461884d4210e88d95c7cbaac5c4d1132c658b69e9b19e37d461c0f4b924d22715ac419ff8d33b4e893261dd6ae4534aa732b4c4993d994e5a027c9a756e0c1e5625b1a0c9f36e7f222ab7d5b8e4a55bebbd))))))
(br 116
(br 90
(br 133
(pk 8 35 0x1999c259a8f0509e39ad2a1dd2463adcf3e4f256cff55874e7135612bbd5e6883d26c3a3d3ed9c5189c2ad2f819d4b1c7e3cb44ab2c33834ab1e851f73ddb06757ae923eee78264e6ec69e237d6e30e95bf2d61f20ff0e371fad0573b1c92472a1d31e78f29feab02ce87af9013d8cea3c1777c58d5acf46908135656445e2af0551b348ece8ee2bef872027b6d619b2ad36c3b69f706860ce3d52c688b68748ec2f96ce039b2b4282aa47fb6e7674862b230f642645e6cbab866ded074735ed1151f82d695a18857a6622edbcc49be3e054dcff0ac842bc2e7ca36b295c42ef589639e3f77dba11f524f9d8cb6451170c1f37d688ec27a030b80c04ce61651d8773621558f42984179c5d456c2c773b3f18c7444148e7be27f)
(br 89
(pk 5 26 0x1b79f56993dd1128fa7f8f21977cab67614b91cf6ca2b119b50c213d398bcad3fb3a9b)
(br 101
(pk 6 15 0x7bad9f15a3c5415318aebeb4f2cc42b216d1d678e47eefb3129613df8f8540be63f7161f9d4d8b3a7fbee88a6c9fe559891e6ee7)
(br 112
(pk 8 25 0x392e6b5b5fb0ea7dcc7b6b1779fb90903c32d9c9f390ffa2da8dc9e27f3da6665a38f7ce1c9f8ba5777c9756740fb9f10d606dc973e27b9ed876ea10ee7ee048f2be492b7be3f08fa2ad52662ba95af97ef187706998fdc52c68f699b9cc7c76f73f6f13dd5950f6551e2b6ef8f09fb1e2e78574985ad9e7ed13674763997d8cbbe433dd36658fe421ede2fddcb0e3bb9d1a3f4ff1c88cd6210c94cf77dd86bc0ed1cab3c7f3df1caf7dd9e5e7ec77b08bd4e89962fdc8ec425c81b53c5e3b39cefe25cdfe1fc5e2169331ef80cf734bbe5fc70a7c448d6c755a7fb8f885de6fb3af113a72867386487f73d)
(pk 8 32 0x1f564dfc5110c9c8adcf0ce32b41a5407d2e069a3e9b8fd9ecc6e452c779218563cd154f15819e7eb5f7bb8aab4c6c7db598974c787cb95d3ee423f2b598e782afd8cde47b873ad199b91326979658adec053ccf8d870d655cdc35e42acb675fb3312114f4cc5606b7531972d71a0a719ecf12135b9cc364f639515b3a5d4b90f08b96b3d17c29e88998b1c6b998f274ee3c4f935b1ddcad889ee547a2b218622f2547b63e6b230db9f7399cfe2ac53c32635dd9a338fe2b0c88eb4f222e6b44456618f43aab2a7cff19ef65e24dedcb29218cf1507c9f0e86ee3e65b4cd3fc547223b97eeb45e533f642c77deee6b738acf7af2233647)))))
(br 62
(br 98
(pk 8 25 0x19b5adb0f3a24b589a7fbc3c5f943abb935f205c4a796d69497535aee2f738f2423b87763ec75f97cef874f68d6893544cb1e484eea3bafde21e57ef563e93b1c3c978439a616cee3e7b6b3dc1697b6715b9cdb6b4dd77e95a7e46b28fbb382ea2397ec7936bd493deccbcb1dd8e358840b88bd68e57f6887febf4ad193eeda903bc9cef35934a74e53f7c793d547ef38771cfde4d1e45a3394c43f5fb65639fcae4b5f995bf4f0fe2b5fe79770af3496bf268de7ecfb9)
(br 77
(pk 7 36 0x15a16f784a06bbec95dd6269f2a7fd6392d1124e12b4645de758848431e64f3f30e785b1a5d40f99cf1ab14b79e3729fe64fbc972d63cb297c38fe164be456a22f99cf1ad49d113451c5168b6bd2db8d5f9567263ca636f3d985acda7936e7f95fd419d5619589f88fcbebb8ad11652f)
(br 217
(pk 7 20 0x13fd53c54ffbe210e506f5a6565937d8afd4f6fac23b8bc8ec7328acadc619cbce6fd95abeccb210857428fabc5c9bec25faf911eae47b7ab3a3fbeb697d92786e6a79ed58ba8621f32bc51a88beae58fc7cfacf39c8556739e8b4ae6d3d8fe6597595115f9e37232c427364a225d15fd3bdeb93c7a82ec9378e62f3ff8b2ae432c9e515fed5444baaff4f0baa9adc737)
(pk 9 35 0x1b6642fc6927968e4c6a53e662cb14728a2de568dcad7b328cef90ffe995bc51659fc792f2cd9fe2a7d595c7d393d26fb08436a8b222fb3ffa1b85ecb2b9bdfb0fee63697ae9847f23e50bc32791dcf5653ddfb32c9659bdd6817aea7fafc9688bd719ccadca5f6fd99610bd9348ea464fca3f0c45d6e49bec7a3686e5d215c831084f6ac3e78b1c8ef91f9ea61339e24206831639967b2efd31e52ef7269e7a4df7c7c1eedbde7790aac2544527fa9fecd3d843957e656f1b3f7a3fc4216d37cfd626cffa93b2437674569fe6f0c92d564df67bafd117ec2d6149864251eba78f1f187e86e3f5f937d99cef64a226f5586e7b4fff5309cc335a3dd5b93c3ef3f892dfb3dd11378cebf179be198d09ff56e65d5d4c9e1933a7f4458728baab6e71cdcdd2b9569b9ea65e5c6db39ccb2e97c0cb4ab471ea7f3f3d54839e7c73297994cb1f8845ac35a55bd73c0fa34be65b9984c27a031297c0bedfd6b))))
(br 160
(br 48
(pk 8 26 0x1cef5f1a31cef53997d8d3fe8ddf7f28e3d720a5107b63e88af29fed4fc68f1c9e249511f56db24a31782a1b1dd8731a2e7f1e2e6b96532faa3eb4c79a519dfea3b8751f8e2ff09d71fda3f0502bda8cdc39e11094d635a93aeec932553fc4f16ea23fc71da9e5fc63b8e40cb3f09ef5f1c26de71cc45f681e065ff9253ef2fd198f3461f17a9ef31fa28f9ccd45d9253ab01a3804bbac94471b6cd6a3fa1bb967b4b946e6cab98d)
(br 120
(pk 4 9 0x46fd36fa8a2251dcf59b444175581f8f)
(br 157
(pk 5 12 0x7dddef0bce04c9da51f1f143b673b3e9a9f8d93566315cf3d728a37229d698cfe6d73)
(pk 9 26 0x36d44e7a302113e8c1536db57b442a43bc99c23e1fd1ae44dd4b3c51c736cfe2b39b47e85622ab4d9c97f85c5dc5f462a0a2b39b3a519082e2bfbc2bdf1783107fe26b68a23464369e040f77d3613db653499c5ce6a4d3c2ff59a64fabc23bedb58983ec2d9caecf17d97f79cd72cd1d0bfddf15ef598febd461c8fca6929f25151b53d93e227d1d0aa59cd36b966d682f7d1b7f4792a4e9f7a34dc57de930eea6cd3a97c07c5546445e22b8563f41708784f75ae59b756972f894a372cd6733ef5a374fc27a6db697bf82e2acd559bcfb985f7bfc339577c3abca6d720b9edf66f29a5eb451ed00d7b6739b6d274dc86d11558fdefc60ff19bc898fe2b03679f456d14d956ae6d9fce40a7a4d8e9efd4060f533d6ddccf0507f0242a35e086bf8f95b843a0c428d6953d622939cc5e19dce1d7dca3e2f0e944719ceafa30bdcfa9e6338fcd92c3a546e76144727936af445467e2fffbab73728c6557f84eefabdf2cf6d9f7214d9ed2e2f655c97c5e4ecaf4c8303cf65f09e5df6cdb4e8034edd2ff38bfec69f41172aa3262f616515afedb71328decbf9ef9c2117f2c213c9df3673d580cf1a33f9261747))))
(pk 8 28 0x25ee45eca3fb3d9abf1ea23770a7af22e44f1393c7d454f9fe662463d8e63b5c9ebb664f51b9747e293d064ff93cca735c86e5d1e8f2289ffc3cef7a86fb1dd1a29d192563e7a8fe78b2d1ea7845df71087b84474661f561c2477c90851c9a021f1ba5ea191dcdd68c01c67f66264fce8c251c9e5190975acf11ff4f2691e6e0c91751b0874a27317d587aab2ac6b2119deacf11d18745f8e31dcb54774693432bf5f))))
(br 120
(br 133
(pk 8 29 0xacd38d66247bffb270748f1117fa7796119c371087e5f6885b587e5e6da882835510eea69cda69fd1da7d3a13e17521f64f0fa61e7ee1fa886e5f8559c0a8d2329cb4fb9278afdc3178ee69a74c2bfbc8e2eae230fd75ef9b4537e433f8a552387854728d5bf656f027682bee9f2f8f3d62911b79517a4571fdbc13f229347cfba35c32398795b62bf7c5614f0e9afdc4de21df7b8e048281a4e0ff0a5cbe5b8515e7d776a7b3a689e7868d17dbc47d7fbc4c3df2ee5a2c0eda2375f38ae4737bac5ff9f0b3a6ab1f440726da1ac5fcf94c753e6223df839e1b738ad842e05f6cbf0a49f8997be3c40bdfb2613378574eeb2f3df2f2e1bad5671761c76507f6e63e17d55f3893d)
(pk 8 27 0xefb0b1cffe50c4d2972969e233997da6120d6a6fc99c75fd98b6c378ed393a652d328531f9c8f65ef97e1c8ea65a797ebeca3dd7e992ea5fcc4288629dff85ace98e3ba62c2d650cb9d1e67a939bad85a612aa6d9483fc0997c1739a6404a79b69978378bbf61dceef879ca6381179e9a69f5fb316d8640eefbadcff5fb161d4448e8f01679540217945e7ff4f5c9ed4e53f0cff9e8f20b7ff9cbfd334daa55118bc254680ae5bdd6123899c37c9ac640e177e4eb4f7a5d6e7fbbd1b4bf667a6f4ae41437169e3df0effda7e70ee5ecf37945d6fdb1dff65af0d3537ca9c073932c422d2975fd24ee2ec2ef8cebc8bc373e5adfb63b3d95ff72d0c24c5afc734e120f4642c9d31f9f4c69dfd79ceba82e7db9059fca25ca191ade7d2d75bbeab65b7))
(br 117
(br 151
(pk 8 26 0xab03f5aa3eb5e537298d5c36558bf46d33529d66a5ffc36bf8a35e4b0d4ac5129ed39072ffd1a94494d451e1abcfa57df2bc121a8f75b5eb37fc142b1d2485305ebcdfdbd663ab70d85eda9c02f96d219f79be0b84e5b1e8bc9a84f5fe0be5f7d39968d86a732382ed0eef5be522e578bd0d76c5b499d4a7b486cbfe3ddf0d55edb2e63bf86aef2da95dfb129e8cda0f14f3751d99687fbf)
(br 100
(pk 6 18 0x515fe2305c6351332d9d66f3cb6d26bfbe83e13858a97e23a264e91ac647370f6998c4cb4e7e19e9f16da374e8f)
(br 156
(pk 8 24 0x758df9728dde3bd4dcfd675a753652fa4ad2d397f251a134fb9d91649263cad65299af3101dbc2ef2f8c93ca3c305a1346b337b995e4f8ba71abd2f46c9238ac7eb1f4b9c25ebc665183d92497394c8fd60cf863db795a5abe0ab58fd362b2d8492a932dafffc73024aa8d5fff1622f3e23e61a9d09a5c6b8d66b1674d6165323a35941f70c72c5fff6cffa3ca77e652871966a039116f84af651a3994f4075b3f6ca1f00dbb9256eff927b9c29667e034df7e63db3f9271d78c7895070683e17d76bc0235db0a8b51c29f5b6e343395e0fcb17756e3e180e93cd3efce1b98b798fd)
(br 104
(pk 5 16 0x175a1d7588c481caa970128a8c7f5bb9c565f)
(br 90
(pk 7 24 0x3e81dc34b875fb57e336943d95322bc7bd59a6c665707f6cca2f44cc0ef91abeecd09c48a35f5993a3577b6a6d3213a5d273e08f197cfeb477b8661acc92b11fa8adc0e353f98c51398f0af39513bfee2271e578e94443a992d957c407874bed63d85)
(br 127
(pk 7 22 0xe64f89ddaa51a9ac67299df6657b78df79071673eb632c08074cc051a35e44e7c1dfb1f99623ad166925b5693fb40fb330143624a84f86ce1adeb4c89cd376624751fa4a66f864172d9a404b3e5369cd2e66657788fd5ea235b198db65c924fa5acc2ce611fde718c49e6aa24362bf3a3cb42ded632b)
(pk 9 32 0x1c789bdfb2dd6b311dccb4ff2a8ac7e6b4db9cbb954d65132e8cfa2a93f8d9e2a6b7d27d6721b32d675a51be9677c9ccae2bdfd2e0d158dff7052b7f65131f38de04ad2d7b0b3f8b31322e1add7e4b8a6a5de8a9aca3fa4bcdd5e97157dd6e559f6d6998eefd9962b227cbad1af9c49f0c08b396a36494d85aa20bfcb4dc5a6583e6b070a721eca3c62fcfa366584e9924b3be9fac91587ffb07014d98cb56ebf02bc6bb96fe999a5c99bf5b9254cde70d441ce30a56b5873e3fa5f4d9ad2f567d3cbf73c69bd7c97ee1e30b428be63e728d78e1e33132fdcd6262a2d95856c73e19f312fc55cb49a7d91162fdec675b874a22d378adb3a5c05fb4d95d466b470a25a56cf9acb396d1b1bd13738ae5a747836cdb2b3edd46dc95df684d66c93555dfb1a8adce0e492885af859fbd6ede17e2c2bc62393b8f955bd56b6c55ac39b241e8c1adfb9db65fab89c1fb78115a2a735364a6e994d95cadb7518284e2b9331b9c2d471e59ab7289)))))))
(br 113
(br 151
(br 133
(pk 8 24 0xb601e19f536ab2fc701effe8588536ef0cd6eab791239be2f61f4cdad30343630e0e7234f86d7531fc42dddc280ef11bec76ab2927e9b0ec270d8584c7b3587737f1d84db874e8d61e20c8fa20a01122f30fd1e5971facef6d4dbc46a0a6549832d00e1305aac6ba617177c702f7e227942c5e339953fd6fb677a745bc217b542f77a380f844e99cee037797e559330b8a72a6ce4cadb4d8e5750b6a6fe2384a35369d54a35c9b098fafe19b7c0616c34ff7)
(pk 9 25 0x310fc596de25d45e55b7d56da393ee93d3fd267d7b17fab55778b63f166acabfd3127816cf35d3e3e2adf27b7ed7e9321b4dcaab61a8623965072fc0cb282ec7d32d84f34c7ff45e6af4cd82cc77796f4cc8a6e5561c0c44f06a0de263e9b6fd03975599080e03e0eb684db4f6169b82a6caab33f8e60622c35ade3ffca711da60b8e0cfdd7e0cffca57dda62caac38bf4ccd131cab3961c5e991efbe6a5531f4cc55c2ca9bf5805fee777fc6116faefb559a68eb6ca35aacbca79b98e9284761c7436b32d2946fafff775db977222014d9dff71fc8bc5870c8b6ab444a61ced674d6d9d77118b5d7fb00e73037784aaf1c5e33e880b55a6df25b8eca94f0c98fa60c9cbc40e8e7898e0e174e1caff2f81b095db5de5303baddf53aea29879d9da29759a940db584ab099832d14eff18ea7bc3b9de32721cf58d1a51ccd82d36531ca374ff7a3))
(br 156
(pk 9 21 0x5a3c9dc92a6c27877dd4261624b4a7fcad4e6f058961dce6a1a8583e6fea87fcab711da780f7e5731f4cd9ff6c2387a6cc78886b3fc353f1aedce7639526d6e2ac7ca34cbc5ad87e3e8eca4b532ce87fd67c89e39ef31f54990b1246c7f1bf9d5dcaec20e1537f2877ff0d47e84e6cce985ff9b7d22e3b75a4d182d77137a663ffc0e29f5d1807a3a71588e149b1ffd66a2270efc1de8f4f153281a2b4458e0107f674d84936ba5a798e639a9681f08a5c3a726d7c29d3d29e88b3abbfd3fe0fdf8c3f4aadde46f8772ea84de245d4a654a29b8b82b89847f15b8df068926d4688be8f2b726f31eb1322b137f12fde5a7896edf050731f866485986c3a5c6f529b086fc3ff0c538452eb3b32968258fde075b07951f58b43bf10fdde0d70c49c2b75f9941d3a028a57fbca6290f8d44ffef03df4be49e188bbac5346253215efe5a6fe7f5)
(br 166
(br 101
(pk 6 15 0x1632e22cc46f9bc2378915add6cb72a9465a991673f9c3dadef39c3bf398aa3624a1091ba309d16d159cd7e9b5b839eba6db)
(br 66
(pk 7 17 0x39c1c25be8d6e9b1378dd580e7f31f6c062c378d6245eb382b4cd4f115cc4075d412b74da8c12de03a6fbd8fea163ab6d98faa95e2931fdc7d92fd97555f0c59ca67171aaf37e46da6aa5e5c35185a4c6bbd)
(pk 9 27 0x32277178585f8b5b34847574e97f794cb9cbf023517e98f8badcd3473ba362f6f0f1d3bfd5093472d150bd6fa66cfe22ce93ce7749461cdbc5e94f7d5fd26b3b2c49e23dff0c8db9cae2cd5623c715896756e2f275dee191b3b8291c1cf111de3a6f48b424a76c4ff11df42d67465acd6f454fa0e04f59fd4425505957862f5be11aa1587b3f8391dc316770d53c3fd98f2b67d0a9fe215ba6c5ef16d88e2a9dc7093d660a470751b86c0de260c3de68de2239ff1d85c31093ab717b79b6bf46d79d3d3c29e98a7b6e1996161e7311a99cbab541fa8feb38ce0a51f7b348e77908cb5b5baacbe61fa6109778ce198b26c4458f868caabc8d4b6d4f4ffbf8142f6826fd1b6d9f42f344df2f47ff516cf6c22c6adbe1873e1bfef46df79519d1efc68cf1fa15f7be4f916feb0e4f66adcef9fe0e03e2ab6b7108fe6b70c2db624f35614d85a2b2cee1f8c986a7fa8b0b4a9eaae5f69e0668e0f846f69fe9b3e2f7e2f24f8d92f42c5e6ade9aaef1aed89d55d33f)))
(br 171
(pk 9 30 0x143b4ce755fa83230dbe4f5e58ce2fd53c28a3c75f2fda7b9c33f4f17ab7c173bc53d8e02990570c0d73987f40fb5be4a3e0ceacbe519f4a3e0ae713c2babf503f665d56c7d07c02236b599e44e40d70dec5637d771f61b84acc4674a48ce51f05bc80ffe16f4cdefbbadcea37fedcf551be947b3adc5b0709ce1afbe5ff699f70afcc7db3f0abeb6b2f9cd7e33b088e23f5fd1f433c70716c03a76e63f0d8d3c088c6709e396128f81c29757c8ebfa011faf219d3099c6cd30bfdcd306947ff2a7d9b806946df7dc320affe3cd9f719cf67311a6585362b70c1f550e4327d027d990f215ea6f947caa3ee074caff1caaeb2dcd872bfab05c387f3974677fcd4688a812e99a4be3f67b6715611dd1acf1c64fffb86bbaffe42a0d3ff6e1d87caa9b8aff61eb8efbb7b6dd6e196e8dbd45288a6e937a956de9afc57945bfa84f2ea84c2d9d8e41881ae715b787635ffa6c14739eb8fc349bfefde88e7f5778bd2dd67f46139e3b671d5375591df68c327fae38ac754dc9cccc7f0f3d58f9eba6663f3aadf5467e14e38acbebf327adc6c1d57ef90aedcba83119fd53751e98d6b7778b7c3fb8b0490095b6f4ca4889dcabf139b2df9966d466b2bb9c0d7fdd7bd)
(pk 8 22 0x19bd16f5758bcf50bd36d3ff6e7b1a6debd219a22035d56edf1cbf6cf23cd82d6e1737a326995598f8b839e7efdd367d2dc44e2efd81c7f01edc5f730aff7ef03e420ce38172d8b1aa55dede85e99e98de8af0dbd7c4f53db0b7bc337a7b1bf0864541a059be0bf0c0e6a2d95449e43ff05998bee0f3f7531ca6c13f468cd3353f6e1bde82d17a0b3fed018b4f1ca3fba22bf668e5b6444ab7a8e1a8a85c9b3d954b66b5181c5e2a399b850fcedfc07ded5e701ca53f9136128cbc17a60203db82e0bdb05df9b617a0fb69bc6a9baf2c2c75f9f7cc66fd72a9)))))
(br 112
(br 156
(br 139
(pk 7 20 0x426a57881e1fde41f833781f5a289501b7f1ec0f0e019512ea3944bfd81e7317812992e920fc1d98f67fcfce677386c51cac23fce8974dbd8a99d3fc7739de356a86a0cc38aa988fcb349cd8d771be87f401e57bceb3f2595aaf621f8a7bdfb57bd57c1f9a9243f15674978e5fd7dce035314d370989)
(pk 9 33 0x18d85d6c72d4f8fbd7ea759fc644ba9f9848ce7ca31d6dce3f4b1d6217ab3c46fde125825ca9f56be4257d83a6308cdc894f1facb61dfa5d5fb0248d8c720faff5aca548d1d47e2f63674242baade61cfda8abc8e4b035ce9f570a82c73beb22545e15ca6f926be3f96ab73102c29c596d9158980b3acc4cb7ae1095f25f2d568eb128bca43f6f94387443dcb2ffd119dc0ae38bec0a3545773752a9ade2af037c9ec33908871cab7ac2a23c7f45f7fb11c333f8c88e8c20c587e6f9794e523fa1370d945ce9f633d48d5ceb6f17de525ece4bb9994a5ce8555ef5ad32979fb73328ae3984df2b856b4e6f63c5ccdfc6674ae6161eb4df3f9e22a5535ab56e568e939d47d988fe15c62aad9ea2aa75287472213c98eeff41c219fcbe4911bd5f4ad071f9c3794259ef296c2c251f95e7cfdb980f8e7ed466c3f9fbcad4f31f309dcae39852e1c9f3e2c7357d68e63a2f329093e3e72794acb49c2458bca673d9c974f9fbad7c849cc2d9b17a584246610b2b9f8127232dcd7c9f01c26bc84f37c248b98cb594a99496734697c7e2aaf5513fd378473d7ff))
(br 151
(pk 9 27 0x14e37f744537946ffa5b3865e2539786268fc227cbd5ccba227efea7fa652127dcdd6fd88efd8fd5e63073eeeb1fd57e2ca57b2beefd81e21236a6fb5a193907efd8310e83beef95ba229b258ba979ccadfa03b58efa66e1b136af1fce5441080e7e9bfa1295c96730fe07da75ad86e75b3c794988c963f95d114da9d4a5b6587e3a08c42cf57b0bee5b2bf5a9c97ea52e5c7194da0e4471d299d45d3652b1f2ab67196e65f369f8c794bedd578e936422f7598fa3ff2b465b0d294ae6035f2fe25a22c16caab6372c672ce5cfbbf6a4c3b1dd652ffd7ac412f86fe4ee38329eff01d8f53c3f3c92e61d8eefdd3bc665fc07de1984f58b2b453a52d69c86aef1d594b613c8b8877a5ff05a99be32b48748f29b8eac38bd7ec0cfbdfe07ed32abc1f03c531663fd31f53d2e735fe3cc780bc7dd4bafea777d90d85f87191daca32216fab65fc1d1cb40e936fa7f843f23aeffb6a78c27e37369e5f26b2ad770701f1b287ec79706a72bfb53daa192f31c6a976dc387e3ef965c792b919cc72d8cd6b109729cc92dd7d0c8485e798e1ffd5fd3)
(br 166
(pk 9 28 0x32e887f85ce06b53daac72bbc404fc75763164b05ed025cbf7067657b6d7ac68cb6d2becef925ccb222d4fca5e1caeebe274a5e927b9daace8c91602572aa6e12a22cf3931daa89b0975568bc3ae6006c8e506bca3cb23f75b3efe23c4596cd4f647193a4f1368b068fdd468fa1b1ba644626972fe3c9e179dc1ced7d5fcccdcb358665f2749cc8c8991a1cf88f616b67b9e3de3f87899c5be94ce2e7895c42238d0fc0af2b3b3c64728b7f38e1ef8fa66616577bf6e26734ddf22f6793a7deb4465fcc4fa5bfb1b8e94f5992dfb7ddb419ee570e94b89b677c8fe61fc594c25ebba38f1568bf4f0e9eefda34c62df75dd96bccc413fee1910ab1a5c0e13997efe5ff2878b2b22b7179cefe237dc19de3f476a794abfd795d33ce5a24e63b08fc4e2caa04dcead32817a894f95e2f46d85fb358744256987af7dc9d2889b636124e70a6f281fcfc8d4387ec22117ab823abcfcfe06bee9b7c9adfb10f88b6c6b77dd367b0e884d6fdb2cbe14a26e66316f2b27b31499278d48daf8cbad10bf65432cfc0d7ddb3ac4c8e8d611965e738eaee57908ce78956626bfa6104ae9074d59f70993cf2b76625489a6c3f3f8572be42fc6f18bee6469ee422db2d5ecfc707)
(br 171
(pk 9 33 0x2ccf1d5fda62aad27c1c7901c07ee2fff7fa7febc1c8bfeeb2a67a67dfeab4a875fb57918db840e5dc59962a3bc7ff70a7ee5439511bf3aaf1ec3ffbd6e997fff804a67f2875a913dce24f9ca4f6491ec87ebfa129f72326616c4f55fa4538cefcf30ace24c79a9f9d2ba224b37b287e3d724fa0c927ab9cfc51f4956740ea96f1af19674fb3c9363cab7d104f5f07552936497d1ef5259bd96ff14c0d67325d22c09c7e5772db58c46f559cc21d2acf49a3d956e760edced1eb598d594099e9911df7fa16072fb98fb956795d115592d94e77f3bda9e1f8afdd3fc79012bfd2490fcbfcabbf9c02370ce15fb8b0ff3a7df688e88e52bc0664645b532eb11995ecec15bf84f5fe1d7ec96bfa636e89e94c95ff8e632c5b4cda20cef473bf9a356fa34c5b3dea7366265a7dffc2479bc7)
(pk 8 20 0x5a6f813b2b4f244d5e5d5aa9f1bfde5691dbcbf9c8ad7dc42c60f83b6addde02321adf72de731d44528323aa96fe93fb8b736ce97fad4b8ad9712decec35efd330b18fcded14fb68b309cedf4f85ba265b697897c77ec7688858a78cfde98bd37ff08f8e2aa514f45b4baa7cc7070679ccb493fead2d9be3254c9eb8e2d31c5bce1c9a9a607470b52cd5006229b6f913579863699039c375a29bd55e479fbf83)))))
(br 124
(br 104
(pk 7 18 0x1962b1ca9219b3e4f36dbd19074846af0fc61ad0ebcc6540df257845f27b28d57f9b89318a8d56639c26e9cbc6691ab281a64c3a2645d270ab98ac2413fc3fbe26e86631261992fcdf2aefb7ac7c4377e3c356570ca69b83e435781acdbd2d)
(pk 9 30 0x2fc740f035dc3cafce794321a892645df19175f9cc93c279773532f8798fa924e7b7db29f545f761523559893ccd4ebfcfc07cf29fef4874e686dad1258fd7e128d5aaf9a7498eda1cccc0f1bdcc0c874bc30bad79cd7f370df338df12d17a585a9ea539a7fdfc03433185178d784f4c94c75f206cf66913a72598dcca7c28f2d26e0794e2d1ac48fc172985b37e18ac1596b495ec8997340b5c3a7ef47ac40f46cc30ca7c17096ae4f329953eef6aafd263bb3e9da66645f25f959874a0799fc6a767a6d6ebf669450ce4c60743ff7034391fd7be40f1ab0e2bdb0e785947b656d53b78651e3f1a55f3ef915ef42916c4b0a6f285390efd95f7529966af51d1c994adb6329ce9cb4cacdde8861df1cc402e7ab220c6b94ca27be43a2ce4339e35fc93068fd1e143e546bce7df1487e0fb1a4a54042673fe1986fc06189c3516dbe4de218906abf52c2de95e7e73669bcb6f96d848afec9f378a612a2d3c32bc81e27d4dfb6c1943c621853c55fdf57))
(pk 8 25 0xffdfb1c0c5bd927fe7d32573582b9c27087b74c43a52f26fa723633053e3edd3fb81dcf23aff82e5a53afa5ce1dddcebf9a7445a64ed9b50c86d32313699910eb3e650547afe94266bf6572c12157fa357f9b994665fc1f9704af80a5a4bf393ea56e6d431a8156ebfb2e997e9c8d698146413ce6f4ba7fef8ca761cdf4fb9fbe29f4d6e77bfe25a2fb9bc29e2974d1e6f35a7da2fb8a64e5b8953aaefc6b77cdc02895fde1e6f29ff9e37f8c52be4796950e79725dbc25156d4994839e7632758475076367d9da70b7291cf1638ee14c6baa3605d33294ed9b40d3e2b689adce2d056f8a464da53ff17d4ee761fbbd))))))))
(br 98
(br 166
(br 115
(br 154
(pk 9 23 0x39c49c7ee4eba1bb35463fa9836e8137a42870479d66a339f097526dbc704a93ca1af0bbe24ca0423e4cc6f685d67b542573ce038cf52fb29a895b59ed534a64ae49ca80c4edd5c884da2ce71503fb728cbb7d4069a0a89db5ce996a81a666bf46813679b7d4c75f089b4bae7c6087830fbdd1202de30e5d5f2fc4dfb9bcaec73a3ebe0d32638e2dfb42beef39726394dcebb43cfdbef89cebf2fa4c55b409db8ba03ddb304eb32fd7d8e6f6901bc56e697d6eb9cdea1eb312195f2b7536adfcf97e532e9bf183869120159109dd349eddf7ed27014c816cc216f3ee1254196df9b94198eefb34d415123a24f3269134f238aff267ef1b5bb6c6af49663ae711fdba65b9bc0efa8d39bb4e71f7076e353496eab178ac96371381db75f36e567a8c7f17ee45f6583aee86bcd060c41f03e4fff54bd2f88faaf69b57e2b6e0e83e246bcf3685160e84e6f050699e6d7d678536dc8fec381a13663331aacca3e2f62a5e9a497bf472204c1f3e81f07062f48d4b7b42cbfefe348af3b54933337d6d73afaed9)
(br 124
(br 127
(pk 7 18 0x165d16bc456cf7c897075c8e50c5bfd8eebb02201b537ac390ce439970e574a52d8adb6350476df897cf5dd1acc6938bbc769f01598eebb5fcdc69432d1dacdaa5767828ae772d9557ed14ba7cd65da9e1)
(br 109
(pk 7 15 0x74bf5304adccaddf89d2faaef8b612afcadbcef874b69617a3597e6bf25ab861587fd2090759b6af49dfbb2a1577cee16e4cef950d50d2eb370cb4b5378e52eb3cf24d6ad50977a7cc88b7c35fcdc352d874add2711f5fe13a7d66d529a6e2bf7)
(pk 9 27 0xda6f6ab44e2e9f5984b87c978ee4c6ae1cacd4c2e717181accab461c91f289639076993235b52ee971d4739e5980adc3506d3edab61bc3ebc81952f24f87eec5b03885b53e2ad3679dc15ceab7993bf6abfc5437ccae8e56672550e1de9df804436efb3c2d2b1a80877f761c2ade2ed98a73f32a316f697ce74a871c84453072bab72652e138ec04e3c95a209c50ee87dc8224eb6caec3b08a96c0cc79e5fe9834dce32dde8da2bcf8ad32af7180897661c80955678499bb0b4ee2abf32e9cdcc20392f1885956ac393e553727d5cc277175ba0602c3b4f219ca9b35aa356107d37bf356bd0860f7701c079fef8a6bca5c0d8fb07d957f4dceffa4ca56d55b12faadb1f6991dd77fb8077ef4b1b0e976db090c5f122197d131f6d501e8c2e83e4b537a4a8af3701fbf7f9f229a181b0a8c429ba5f3ccab5b314eecf1218ec0cbebb30b197fbe61436cf2bd3b88787152e7299e1ca6f73f710c56fbad9681e6fc6a145476ef2ffbe66e5d393)))
(br 174
(br 109
(pk 8 28 0x2dd5ad52c6710b3c99c71516e53d8d761e4f9ab470b6965d9df34bff6716d53c94f63e12c74a4a14d7f4ba503faa25f7c347c347c292dee0ac9c0db6b4cd2e19eea5598fe972d8ac5a87c92a959e5f770a81f996a94c7f55a5cd2a59fe04e1f169a5729752b8607e4f6e3543e1223ea503187843f4d276d5732aef440a5fe23fb41d6d3de8b3c38ed29a96c964a8bf951383ba646e5de93ee18b556696d4b95d7c1796cf2cf3dc1d0a6d52cff0cff70f254db6e03d1f5)
(pk 8 23 0x2345a21e5df26f09d4a3da984b549295cbe63fa92f376e99658794cde1229ddb14a597386041b25f54f5060549406cb9976aae9eb3e6f579032e937b30f31b4bb4f6cc86f24fb65c424b814f8488ebe2ee15196fea4bdcb3f18629842dd81cc93343cc7da62f37746cb6f959168e48e9b84fdc9d00e657572ef2a63023777ce881d2a6db303f2e3b9679a4b6881543994197763c259f92f97346cf4deaca35cb869fe5561c0d66b733dee4ded407c229b81d3eb502613ae97214b7055ca8d6b325cadca1caa077ed6b56fa3b956b52a5bf1097bb057797977e25da873c414e421b3b1d01a5c09ebaa15cec699703a4ecb3eb92ef68d3f096d6a50e4fed5d12d8ecadb667f))
(br 194
(br 139
(pk 6 15 0x3b3da53c3a03ef856c877659df05b70111bbbaf896ba83b948607dbb665959b0addb643da5990d2737bf27bbc8b6cd61df1)
(br 111
(pk 8 26 0x4399063fede1b1bc4e6db32fc597f2e238b57cc38c3ed5b1c8b7f7af46d3c97e0d5cbf01adb54d1f24d4cf911efc7229724f679d87284d6ec3e998b71e6fd9e86ccab9db072795c8345b1532d46530317cbb874b011b74d1ad8c86d463fae554163fe397ec7c23ca7b285a64cb36c1acd376d2b36acc9a696ab4f01fdb372bb6c6a2aa197d76c70b5bb3c285627fa8f8ff29e04555b64d51bdc10fb4ba5509ddf2fa357f1d4d2d878ec0c89a65ba5736dfe7b876da690a63e536aaea05ed51aed6e5d4bb740c0622fb7ee6d3fafe7dc8ded51a6f262f936ac9b9c89a4de91f77c3537ea82daa8d6d81aed6e639d45f699abd391348a65623e6df7d46761d546150661cedf717f6c2b569b968db0f8b5476677)
(pk 8 27 0x1df1e412ad8e43ced8acc35635b1b0bbf9e1e744f72ad34ca54c3f46382bdb34a9eca63fd77d947c0d1fd8f4f3190ee4bb9eec7c2fa315c865d0b287151e5e2ca02db63fb82d06a36f53704a2d1535630afa85ade256f5371f6f483e8d29aff2e03bf22634a4eae1549e4cc66f0215d53d76c16895e96a95c76db50f78b7a695f0255fde997d1218badbb3089ea3a87f3489412cba376a7c99218bbfb143d595daa21c98ec53d9db6de80db6dee53481f51e34dc5f4b9a86ac27b8e406351e587beca65b904a861ae30d4773267d18ca970621eb363fb9691b2e42597db8a10da4c9babbd49bcbed5fc6fd51510e7c6b5ced9e9d1087a25f2d2e546a6b330932cfbf3750c5dcab75199b560452c5bc72ea7c90cfe69469b76625f88307)))
(br 84
(pk 9 26 0x1a837535b90f21808259759b34534be1c1acb80d297fcc97f81ffe9da0361d9a5d2a07e133d23aaff3d3bd28fbe8fb5281d9b3e158d4de9fd501fe6ad5d11b4fed13bc193e9fee4ac39a21b1d69efab7f505a7daabfcefb2572526add32ab49fdc7c99ab95a8b05afdf82cac16544363751d458ab67638513fc5e1c699f1871756055abdc2b2c851d2ff080a6a37d29875435530adb415ab640a54354ffbf4fad5745594ad2b529aeb4cdefa53ed54cfd072140bb57e038197c0da5cac86c254f93f9af4a180c8d8fb9317a34de029f7a42577aff0d754549bf71bd3e650603fbbeb0fa8c3bd57ab90dc5d6f7dc56fdbd2d516aafc4fbacd9b8b8bfae8b7ee7ded48ffbbb1c5d5f01976feef977a52d44e3a97f84c12b7809aaff34f1174265d8da98bf9a8e5771622f3e69fe931cdeb5d510c12ae831ef05b4a069f29d98f4f9165137dab5433ee37299bcd61669eb92a03cf8ae647ce39c943a4ac2ce1b1d874c2b3e6516fdcf9dc887d839bc3ecd76462d91caee5ae5b918add46ea15a2cd1ff53c531bab78f784ba3fb86b26b5a81efc16ddc7253593bcff07716027b4ca7c566afdc3702efdac5d213b9cb6f79)
(br 74
(pk 7 22 0x67859bd567b8736ae2efdb0eaf77a6f76c6f3ec6f0f82eb8b9cafec380cdd32bb18d4ade7aa6fde37992b6cabbb039c36b04a1f2b03fa758414e4f767aec3964464a075abe8a8ee5a1bd172c3cef2aafe2a93a953ee2faab33d46e5d972734607d9efd8bd72bf0b6d4a68666a6efb8c95b6de83e7baccbe1dd3)
(pk 9 27 0x25cd43a15ed287095796125a8c1f5996856cd6a87490d462b92ed5842f1b98b775b856f725f3f185e5295e1c679cb18385ecfd316df606d2ebfcae5cbeeaa337b54f70d64e15ae6137abd3646924c0ecfb29a025b8d251f558ec0cefbfc1726f4accada6602d53774f28962183acd77268ae7cd5bb0fb1ad1d6ed54fbbc5bb4f1fc22a613423662dec8b4ca3124f34db460238e16c22acf4625503ddcc77b1478e961722b9265bc08d93a3ff766964fe177e46d4a10cbcc326facd46cd635d19fbab5b99e43165dee45d2a5a0b73dc37ed6eb9558a8382da54d67833797db476d9d6e21c27011d4aedebd5461bacf68f8ab2a9aaeebc97da6b323e37b4c7f1dacc053751eaa7c46f548dcf4f8081add8ae18fbe99ae4d84ba379fc72b3bf1ba9b675518ec47d1b1ee6a52add8fa793fdf56e8e5bf0cbc82fd4cd351ef1b6dbed4655390a9669756031ee6b7f1a4b77bf794a3a4690521859757f2967f817bd6e036e447fbdf857354d1bc9fe2db6435987357ab653a6e884cb71d7e46dbccdb2a328d7dde9f016ab87df1c39922e26db93a3ca8c2abe4c8b3d76933374b979bfaad3e5703fb77677)))))))
(br 117
(br 127
(pk 8 22 0x1e69759f9a8d66d5697dcf37136b6cd401fc4fc2278a98ef2dfd953315bf6235d85369662da3431675b7e044ec5d33efb6a2990cad3f347191301c3e1dbbdab7794bb26fe8b5f710cd42d3b29a1a3b944db07e198c396d77acead954a05d57d2689777ce368fd37debb57a3b8ac9abf25b782d43599a20ec22184a9fda3b14efcde235b0fd76b321d90f61f8b57eb53923ed2b45adeb368b67218b)
(br 109
(pk 8 28 0x6f6786d24f47bcbf8c5dda64e5dd6aba467559588dfb33dbcef0f8baa18dfaa5fe516f53fcc7d562aa577d46cd9badce45bf3d92d87e5715eec86b716bd8b5ef386a69921a956e77b7df9ce961cb54ba5aaa3f94dd3215ddc99d9c7bd331de56b3533189ab5a243498b4ee2f85abff96373bbe4b21acaccb6c8843531d4c7d46868ba536d6f06a8737166ac97ce16ffb29bdb1ac90e644824a15ea84dddbdceb25a9741ae3eb57d24f1f83132edc06e68ab3c3a230acb7d96a6266d9dc313338dd55bf237b22725685bef68ab441f189ad8b54369fbf2b52c52e32f9680f84d914c960fe3688b50d1c2b909fc9fa7c6f0e6cb453e13dd2a99aecb7efafcf94b8d)
(br 103
(pk 8 24 0xad6ea1a6ffcd94464e804a2b74ddd8b36d02392fa196a64545f286bc56e72d1152b4fd7679dfc9c15a4d0d6d288e57dc7c6ea5a2aafc72f8bbde30ef5fc613b69b65336a1c9ce590fbe3b5de284fb4afb693f6638dd9e47987c045a28e54d0be72bf31aa838b3531a8edb5aa4956e5694eedf70d4b403b66321b2aed6e3f7dd3a4dd76566d83934a3c30b4b3ad1e73ebe039587e9fda515d8ecee2f2a6432b6fcbbc342726890481db42df4a13118f2d1154f80f7eb6599c407ecc4eed9ca1a6d55354b6775d9b7df0d4c55f03a69276eb2c71435bab3bfb228b0a65aa33b445406eecb6b2c64ff7f9c4f93ebbafb68d4b3fb85ba1e4c1c96b48dabe566873b03fce65435d)
(pk 9 37 0x97cac23db2aeb6cc53979e12d3d878623c6629f98add566168519702d14ef789dbf91c3737a1a7127f549f17f555ec9f19b6670924f04ae98caaf13f15c5ab21286c98928d159014e8ffbc250d38a353fb584044c4a9def2e95bcfe3789dfbd27e1a7787cc89e3371f2be0f9912b4691c51c27389c51772d5966ccdd4e42315c064e33b741f33339c4acc7e9316ac81d84de8d650bb3ebf927714623f016cefd8bf76b533337b281d1b2e0a964366c26e722d2ee0fc79c50380e8efd87edbe6234dc5fd9c373c544e65d9f8cc764259429a5b16ec4bb33f6ab461c826c9bc46273141bc4ac32e044084a87ace8d67be0a25a7b3956afe5f7892e5f3d9dd585b5f707f15c31455a62afb6db46a71af4532ff4eda8a6355983e712fea96ada563ee3cf7dd85bdf12746961a5371a9c4b493f7bd29b5ba8c1f57b94bcb2bbc1fb200fe5ad535912860b7bc7da6d375e4efd53e486bb5f28cbf6e0e50ec9a21f21a245fef8a75a073b9766e92d76235bfc9510d12c228e54d2136321bbf0ef51651f90d8c941f01a250dab42655aea7c439b32b68db95ed84ac21d5db8db56fbac9650d16afcb8279cde07155b))))
(br 111
(br 143
(pk 8 18 0x3510ebe66d9bbecabf02b2db84e0e950a8d2bf8717cb7e9b58caeb749d188c77e39725c2dcd9fa4e138a8496ff70ab6fbc93fd074285b665bdf97e22e2ddb01d2913147198e242d84c6f2a25f3a8d7c580d665b8ec6707f0e32cbdf2c67d5baec46fd91c7eb54e97573a1a4b4be9e7c87ff5df19daabf651505552646e9a9c76daa139367197047e6d2e5f86b35baa57b8b42706066f777d5c7b9521a3b91d6a556eb2b3c56fc4ded11cbc8ca53341bee1d5a8aad8db1b896be49c75c7cae36d173f2679c5fef374484bddfb99a54583a2acdb18491c5bf90ddcb1c882d8f9b73472bfb7354dae257a3f5)
(br 101
(pk 8 23 0x3d4b716bd7ebee3345954ad9a13f59e1b8a3ea2ed34fea349e052f2de6ddf2dd6cd7f4671d9bd2e0889d6594a7f6d3eaabbdea63dbaeefc13be8b7eaa3033a76dc4a2da7933f8693096396e1fe5fedb5d5df5e835835d1745948eccb0dcdebb24c2f68b7de5faa9f68d6fb387eb3274275d81b0e6f4b8bc37052e8af14f4a5d7e5b28e4e44d874dc33779b587226139c4d4511277b0e13978330fafed5598b6a68635a4c8649a742467c9b8929f46d3c8e5536fa9f74d99633858ac254aa29659893c967eef2184b156fa67ab4db4dad25338b579c1cd595)
(br 171
(pk 7 26 0x3ef2cbe13866f72ad2c464d238e5de0b355fbee2fe666c16ba8f906b75b1eb328ded0582f6aada6d21b41664be0c69b749aff8682f542d9dcd6bf69a6db433052fb1ab87e16ab055fec6b77dcd669db2fccb7780daf9a47d0b8ad51a76ecc3e8eb3d8cba8186f7928bd47e49435dad52395d564b6da18f71cbeeef2980db779cefdd90dab4639d1d7eab5d)
(pk 9 29 0x2924e698ab33573490c1f36ecc1d8310362cfbe28a9960724e6664d07d74fd2a87fa78720b3cdb855ee0bc66366b5b3e4c6660fc5a5caafab79367bd4dd6bd0e17cd597165ffa9cb498ec1f1afd36ca81b9fbe1dc170d07d2efb8fb6294aac56de5281f2b9a98752b3bf82c5f3bbcc65fa819bdb47d9aabaa957926adca3362d85ad58d36d55d2cf5fc3cab8cbf22a51d81b69ed9cdebf35bd4fe0e49a976b15b158cf715cfe43558dc576a9443bc35e9274c7c9614e4fe8e3f70ddcf464983e2f8bff6fc9aaf45f06d66a51d877bc94417b5b392c1e7556c0c7e24c1c0df763950e715ceba1f698194daa28edaed8abf36adb862d9e4d0eae63e03552fed43bdb9a6098f70e79f19cebc99c0e0bcf3e8acaa3b976acfbfa8d9d5db66de9e2f35b1ac4c0b7e339ab7915f9cfe3d56cbfb0dbfbaaedb73667aed36975fed506fa5691aaff6aa5d3a2fa3109a75f455df38bb53cc7c7f2d857ee2b4d8b65fbf24ef201a4e6f2a2fd5ae8bf534bd98fbfa9a76ce44534b8d5a6571515df74e94abfcab531d22bea80ad3da7f03fb613a2ca6fcbf518a9c5d27df4da4fef))))
(br 109
(br 139
(pk 4 10 0x6d1def5981be5367b92d9a43)
(br 62
(pk 7 33 0x73bbd6a0ffe58ea532877d1f83ef333fc537773e4b9134449cecf2e8fe9feb998ea5d6bd3edfe25de53726e53cbbd2adcf35109bbbdd944ee1d239d37bb1fc147eb77b9ab0d12c5672ad0b56c3de6e13945a8ad4a52f8bbccb63fadeb5e20ea3fa4d953ebfbcca6b5e2295a93aca3537cddb6b7393cecc77bcc6a72129feb74db6d322f5d826cd9761e3baa6cee2dc68261acfbf)
(br 125
(pk 8 25 0x1e4fec72f81ad432f1b447d9131fc0cdebf8fce5669b7d49ca47d9753d9bc74774352eb35fca27bb348981f7dce4dc0ad8d7fad1187f6eaf8bb1d377e5d50d2fceeba51cf773ea9371a1b9dff913627d4a3b1a1515d7c0d33eada4bb781df5e7c7074b4f5cd076ec390e9f17476b03ad573e39ad29eefa6de25d42b3fef354ef511c9751fabd0e7c6d432c3e692b9bd3e3f2588f378c1d1acee33bd411159ee9fe234d8d6de3faf37e5ea3)
(pk 9 26 0xe4cabacd638fec62f033bb86bfa574729379e5f7177bc1f11f18ce5fe689391fe5661bbbdf7152dea8bacd59bbef8b96d371c8965ad0b63f3e4ab7a99ad43566e710b670bd2a7b2848e9f256e68758c569b8fdba8dd4965e28e3da85b3673aee517b95a770662f1cbe4beef92e8c2a17a7c54d573fddb6f65f498cf3bf790d8c157bfa33d27da99ebb2d6882dcf0a3bcfd9ed10ebf621051eeee7f1bcf52f16addf2c6ef82744861d49bea38dba2721695977bf1bae52d9df3e58cde043ed566eea3b8311d650915df8dfb4daba334bede9377b4456c61dd773c63cf15b6ad46e1587433abb6bbe5b3f3be3f778ce1d2a1fcde963e7bc5b3fb2b1968ba7cda9763fcf668752763fb927475a110180ce297fb97cd29f77b6cae1fb37442a2dfaef9ba08b2b55f68cb517a5d4ad54fb6d0d9b33ce4157e5b8d))))
(br 116
(br 125
(pk 8 21 0x146a4863fb67051510fe8d2fbcb06973bea60173cc977d5147ceae4d1492c9b578471019b8a48d1507272b52f08fcf721a6c42d51fd66034d5187cfa12b6d560a294bc62baac96064d0947f6f3095825bd8b796bc8abe9357c3c6b6ee63ec9e1dd345604d9e9bbd47f379f636fc78ba35aac6938f2b52f80d9fcbcf5da788a9278758a2b1fafd9e1cbfabcb3eee5e146ee3a5365d5461515a5caedb6a98fb2794d46b51fb3eb537ef)
(pk 9 32 0x975a184d75a3bf5a965422c72ff86431cff7086ee5df3d5ed5855ea9715e295a2d55af87956b541718d6f546b34ee65b70b557362e824758c56cd4d9acbabc537b532b9dee28add3428a4eeeb71ef8e2eef17c29b558acb3159913b9ce7bb6daafb85a774d18e62e151631fbc5aaab7177c5cc53c9944d6b2910974efbd8fd7f63a6daac9e33abd77b36f2bbb19cef1c5559ef85b7c30b4bbe10ee9a9d1c477bf05a78b848aca784795b8a727bee2e9566d69773e5dd6d7e98afabcaad370e97a9bdf170458e3b8a29657a30ab149aab612302b77358eedb1ce1170db486c5c21dcafe8fb77635ba6f5e98f8a29a97316fd9e036a316b3c9d6d2b9bc4a39d46bcbee8b9f6bd15acdaa3ab3cc7d375ff79323f8d25b29785dd2f2837259e2e29cf09708cf2d933eb2994bcba8ee9a28f9c9a3abdc788b4bed4de196eec23a817aab53735b279ce9baa0b58595363f3dd46cf1e6ee56ea85b93cfa3a5569bf789ab315b3df6fc467f))
(br 105
(pk 0 0 0x0)
(br 76
(pk 0 0 0x0)
(br 95
(pk 6 26 0xa9b8af30116b4e1ac568b670ee0e5ff9b6cba0aefbc5cfaa16d0ccff4aaef3458a525f3da6f3cc5c73cc3ba18cff397015ddf7c261ad4684359b6d5a7e243c97bf64b63)
(br 137
(pk 0 0 0x0)
(br 91
(pk 5 16 0x43974b1d97ca6b5cf9ef13750b729ee3de6c3f9782d6d2fb75fa3df1c3f0978b9c9db7)
(pk 9 24 0x1942f3f253f141fe55be13dcca7f4d9377ef3144d3d94d64310d45365f5be19c7eacf9011c53daee51798857e3a73f0cbf9b1fc644cb8a33be4f6435f9456e35c2aa32885440d9af6cf973949cf663f819eb366d4e9a6a2f36d9e43f02265513de110cc2e2f9045543f5f4dafc79ef9771fa4d6e511e484d3a12e73b93e3aa4c255b849a43a9a9b475db0fd6faa61df2f66d4e8ab1b007a67e7b65b311d7de70d006fbe077e8973b845b4fc7be7884bc3a41f83558a27b14fd4343bfedbd2f2bdcf0feb4e47c9faa9bc1f927b0b173fcc7d2f3eaaa6c1cfd80c03c571f097c87439f1fa073f1a3e6f2abcccf01cfeb6ee178a2f12fb684a1a595a628c5adbb819f14e55a7e6fc25dc1cc3362f05b3628e7acca6d173a952c03e78b5dd4ad25d7a0385a5ec53c808b1708ce6b21a64f69bb73e90d6ef7ca2a98f9f8b4554737bbcf63083e5ad6d0ffe9976710cce23d7a7d6eaf127cdd4bc559b0b4aaf733ff63ccb30e70969bc2f97499f9dc5132fdd26869f7f12384a6f798d6039fd68eefda59fc43147e4571fdfb3d94b2a1ae714447f9cfca350d598309074fdf3c7eb7c7a31663fe532bdc13f27af7cbe6b0e8a3b6619b5b85)))))))))))
(br 174
(br 156
(br 117
(pk 7 17 0x3965d822d39177e97d941f2a46e5c2adf18a99828f3d8598bfb462393b8df41a3630118cec5d8286a64de1223c20366fdd8d4f8217a7eccb1e78e31f92f43c556adf31dd88df59eb1eb0768f015d8fd0d5897c1b4d)
(br 103
(pk 8 27 0x1f9bfba494bb3ec5283c5392fa887812dda3eb0bcdd3f46f0e30b2e096d9a47f9985438df108c33e0dcb79bd98a4d0b71c7eb15ba3d271e56ac614e5d95d94bd55eb75e68c66429ef4a6e5b23bad4a8daca1a41b5309f93266d9b720aa9523c8c65870e64fb16dd8bbc383fceeef434bbb2231c96c9a8d8e91ebb036be1cb996106354dc5af4a1ac65903607525d8fe3c8fb12fae8592b32f307fbd4be3b84e4c8bc7f77234b4131ea5518b)
(pk 9 32 0x26e2ff2c66b5974ec1f152a0d77968d968a8ed3722f9a86a3c9912778b54abf042a38d9938b7b2aa5de7c28ba420184ad476e74a343a150d61d6fd61d91a8c14609ad792cb8bac28d4aa19a1a7b0e88419d1e78156e7e3752e695d21af75bac4423fca25a0abdc605a0c2e1033b20fadd482d873da653edd10816081d8d9ec2ca2bea01615eab12d593b38adde1ec9e45c0bd6e4a38cc94a8d8eecbb05a3b77a5eec1695068c4064203b501ffcd6f10ac38fd468694b188c08ae5961386c223ca4e8d8763a6102b120af8fd94d62167bfe150d2911a681d012ea5e0b09329a4ccfad47e03b28d588cf37c968d7fd3e50e7ad1f2c4b3f316c904a934829ff1b3b3083e8d4f8fd2726ac80ac533e901c34f54fa9177180f2978c71e2aef61f33080bcc42c6235897c3ba603b1e8d65b202ff8bec392e50eb537cbe86a7c5e725715bae8bb770106f4b5ddd1bed6036723af677b85deb6ec7843cb250eca86bf6bab50b41adc105f1d839e0ebd7cc52b3e0947d1e33955e26e8324ac511bcf08f7a6014f2cf10c16562ad5e79a11e1d615d83610f494f74360b4d34bb3f2b)))
(br 171
(br 120
(pk 5 13 0x41bb59beeff80774abb93edbac866232f9cb2faed74bbd1)
(br 116
(pk 8 26 0x137013e5b9d20f8ee09e95229a33ee3c8b137037239615731e1cbd5eb45c8f15bdcab5f00dc97d3ea415967e998ce4e663f2b850a27654465223cec0a3a2c820a8d7a88d67e56ac605ab005be410a563ace5d98252ba150ec582ebc874aad8f95655ade081754838a5254f69e63e23c21dcbfc5dc8b93b81b2ceed1cc8dd452334a9c362e199264563dee2870b856bd5c9399b1d565f334f261d9fe892876dd7d678fccfab1183b8278fd2a417d6e95966fba9e7dc603746b53eb1f9900da4efb32caa3165f7deee47bd269637dd272f965f72b29012ff299bec531fe4a5597709320c5ff55195624fbb8e4476693d81a8d84bb8e6ccc3c32ffd2ff2ff39b9ef14c0daa6fa8c1f006adeaa35e5f4f763348321453c167e55cf8794fd92816c652bfdff37d1)
(pk 9 27 0x3ef95ea688b7582cbf725d2dbfe2a638794f8e59a573b17fc35bab337c3bf707458c2cd0655e263db813d981a8efe658f31c990b4dc0e352981e5746d853fcb7dd74694cdc8ba172f805ce4ef3b0b799a36bfd747d8ba153e9902afa4ec77ab3f18ffb49bc082ddfa214767c7d8a8f32cbeb91578be7ec12dc96cf2cee6317a4a1cdf0268d9be0a4eb3770f4bd7dc1fe0a1e08af2d27ef2e4544e37cacb95f2920813efa6f52cfeb44fb83b51f4a72a3dd6b90b052fbd4b62a5d3f2e48c13a3c8ff23cfb0eedc0d9b793dc82b47c0b4b9388c58c7fc8778c0b4be3e3dcbaef2abe56e2e9cbac463712d96526285fdc0ed9addf7657ce9aad463ee2d325703052e8acfc8ff50759aa37c867f4fabe02ccbbc8f1331e157417237277c81627fa86886832efdc3ecb7065d2aa93e82fef565f3ebe74cfbb4c8dea54051a94c171c95e0afe8f5bbbcbe2be2bedcd9)))
(br 116
(br 201
(br 178
(pk 8 26 0x1be1fdd8e3cddd7f0df67177a4b0f51a643217a0b856e67d6b50b69e1e4bc7e1d206d9ec267b1eeefa6ea15f0cba1d950140d87c6fb014febbea7a8cf73d203f727cd3337f89f75b964e961f32d16f9d7859e192ebc3c547e16eb518dd4e6e664eab7d93a4170e4eb35b1b4585ba8fe537f8f70a3751ef6b322c5baaa78dd474806defa788bd58e4a0fedd6e66cf7baccba853327482e2d7dc3a49d63f37079c62b6ce3f81b2897cae2afa177239645ca5e90df67a40fd7ee99d5)
(br 202
(pk 7 24 0x13e82714269711f292fadc38dfe23fcb2fffaa347afe196d1f2b8329ba5d43c270653a065f6f8df37534f4b4e9066ac29e581a5f547b9998acbe0ba5c7bd1a870e2077f97ff2d46da3e7d50e572d2ac23e5f5fe2de5b1c176aa684bda5f1d8589b62725573ef43d2e4101c39272652eaea1ec3b589a0c0b89aaeb12df5)
(pk 9 27 0x26a0a8d7f8ae04478ed3e714d6d2c3df701258831a97ab729589ac0984e01f57d5c92758adcbb3ea3bfc61bc8cb566445c0d7d74779654bd4794a7dc946b8d3ac0a5cd24115fd4defa690644e03371ba8657f897795dc8bda9ea0c81f399036f8aebe2f2d207bd4ae23e5a4c81624f822bbafd6645bf72f807810a55f987ebb974d6b22dfa2bdc81951ea051a8fd11341df537d951acd4f957464b16a87009a4a5e663d415663b3d92d8d97ac568d47b1d775c85946f2df14d34521702f5beb9b53efab325fe993df34393dd87e9aa268d20530db3409c14bb45271fa5eb784bbc9351a197d1f8aac5ea06520bb6aff64019929f32ff2d0f88b843c765772c1f0ef89936645a5f3ad794c9ac0dbee171be0bc786f8762f66556717274aff588ca133acdf23e1174c8ef79d505e8ccd2efe2342e02f3f7fbad09b53c32570fee5ea9d746397abf7036758bfa2f56df0ee64f29d)))
(br 181
(pk 8 25 0x4c978c88fa3c5abf97cb72f0ff0b6aff996531d905daa0360d7f2ff3d4bada07b1566653e9b85eb57bc02725f0e6acbb9173c9de5a32e14dfa1be0d1fd63dcb215194dcbeabfa3926b55d62d5fd95c4160cd94b2f29b8bd5c3ef7956d0af564d05d794de7d2fa20777edaa0562541f033d5f5ac9a15230a90a8cfa7f3d73d64fb8c2cfa16a310e3926a7cbc5a0bfe808a1f55e93e6ad8cae9708fb1fef308bda2b149c796a867cf5d22a10bef2d8c17cbf7)
(pk 9 25 0x2e4f75302414d15ae4826fa8cee2123405f787375de643f85cbfcb89d50e4dcd53ff782f0c7d4786eb7b9deeb4a7874bc3d8b320b8f7a35df19059577389477f2d533ded12d1de2d68a64d16f9c4af371dd72bb8b264a3050b9f3d275da8ae09477f4685aa2bba5819991dc0223ebffa5ded5ab2ac5b8e0b2e7aedc2f169e40a3acae14efc2e4a052f264860a8da21992f7209ec9727ef334493edfa1e78f9d22f9f25cdecaba7793e2714e5c17688b42bd95d2c92e8c4bb9163888ff993b16a4e0bbe866b11f80806fed532cfb685682fbb1963f5abde1592ee4fe1f0b57c1d9bc939c4cdf48b4a7b5decf6ac12092d9e2c0dd6609b6eed555bacb38aef67e30ef4631c177a35a788d4784fb81ab9043a41210cd2e0fbf623d10ac0a2fcc02ef69f720365fc3acad5053b378643325e7c9ffb9fc7b2ee148d392dee47b4dfa2ff2e2875fdaa76ba46ae423ff476bfcb)))
(br 91
(pk 7 25 0x5f1a65f05a2ec7bc7f4c9be523ed43c3983b4ef2e472bbd6d514dfc4a79722d4ad26871fc0ecf1f865747bf47c6ce16feae0ec6a3ec8bfd1ad2dd3dca68db554abf9be3fbcc69b151b3df7970037665d43d1a9f2eb4b54df34deecf7dc5208222c0d1fcf6191f97c05a6d27bbcdf717d62db1af955a8c469f78a5b458577)
(br 76
(pk 8 32 0x3c997ad667b8bd30faa2ab75d678fd0d50f2753709dba6d15d31187f56f5598fe37c5fdcda1fb2fdd1a8f93806556c5d0aa4f11bd5d1f2daad5c2b7f0a56ff7145b41174aecab311adc7f396ab6703956e40b4ae230cb54e6e4dba66f9ee62ecec704e77affdb99841da1bdc97d7f6ab34d9dee2fae9590482bacd2fb4dc4cd60bd5fe327ba3dea963e8ca3c994b8d99505f47f2f9b4b4dab39396c49e0f5865aa035be16caeed1)
(pk 8 25 0x3f30e38c3e2b6fd7596c5ea1e2a17a9b82e0ffeec50edf51e7e939bed34172c3732df7c5c38ad7262852df671cbb97ca3cd6f51a78a7f2e4cb55576621ae591ca5a4bed37a9ac328f4b0adeafb82ae48c082147ed315b2cbdff6e41fac387d8d6941f90b9837fb1d1894c7e3f97ecc460bd197aa3f6823def87c76577afecd2b6475cca5eb160968fa311c82eda4c8ae7fef343a38afaa7de1a69e7e526b00e546fea8fe2b17b4391341fa63b68645672f151891d36c9057d1e7b10ae8ef208142b7bed3bfea94bed241b93bc8e7724f17f8765ab3ef393bcab545f8d033a9f782e710ca35aaa5291557478df1a4572e9df7ae4394ea1a2bbf824ea21b9bdb57f2760b2948fda4835646afa8dea5fe32869ad1e9765a2bb8b))))))
(br 182
(br 156
(br 171
(pk 7 23 0xa6bf24a0d866571d4277a8fcff8b377e9327d857ef3b0ea3f062ea9b9baae8d434751fbd4ddd34d854f97249d5d3e198174dff1fbd4a88c4cf7bd57e3f6349d26b257d434996f27cada75a569bbf548760e9520aea8ce5a1afcbfb975d92f2bf4d3e81)
(pk 9 28 0xbf01b01bad1732e7716c7179be2ea5ec909952f28ff37d5b4621a4a6e9472f3e2b5ba977134dcdf8f822ba5c08cb5aeb7fcb206fe9c44ba3b86f220a2942875bf335c593c47f96f91028afd213ad61fe471b2502e78d27cf2d8704e5637377bcdd6fc11f6b4e2a4168d529ec42c503b74b250e129ec46938222f10beb75de5affcd8fb1a7cac8bc46cf7d053dcd8abfe43f32ca0e981594a652d36ea3534d329948113fc16971cd6d36688439550101547f663fd25efc3b876fba55fffc7ef4e1a10ab85b5b04532a234d94bcd947f847dc2169fa0bf61f8b1ef94ff9c9369614fd2f0e54c23eb59a3063bc562c3f97119478d7e5b05377e9f574572a29db30fff05a2d1febbbac1f0165ad1462e7c2b157e85dc926b254b9ba12bccdc97bcbfa4a2bcf9babfe1c13cbd31944f6bbaa9940b6e08e1fd1e4063cc14d3b05a4bd69a458d609b965524e2f138331b9ab64d5f505e98bf8dc656bcc8c55ca0222d74b25585ff0599bba2ac6690e8713ab542d4344a49cc3c6fd7a036bf38de455094e4574dd09e94973b8246a8d64d5f5652ebfe2a7e1c5754a1988c7e52d36ea6834cb88e278372414c9bea1eefb0cc558ef551816f))
(br 186
(br 111
(pk 9 33 0x3c3cee08f7e3a8e43908e73f172d3b8bf93c69340d863c19ffd69d631ee2767f8e5abc30b51abf4b14a474eabd5fc964d37eac069fee18ed9a3f529bf94a41dca23aa4eeb0cd1abf1d9be9d29b5429f64a3ded47ba7f9d67705c694aea1bec721b69451711e945a3f7a81b2952c2dcab514a96baafeab26b8736295b47df56293b4c47daa772b818ea1c96aaca64d5af130beeb6f8904a7f0c4e4357a3b9eebf2374cc8eda3acd94c6504bebf5fda1e940d9ad6aeb49c2734bcd6223ed546ce59db28be93ac5eaf346c7f9708b9bee364a053d7d4c5f7df4c5f26a359af3062755c1dc53c1f26afe57521c4eef555ad49638e59b096df12295ca6c43dea092e97c75053c1b58ae44e2beeb6ac94647dc93a509c1d0799b2e5724ed223af9b6e5d6714e9737f5880e3428a6d9294a6cb4f252bacd3c67fe2fe3622ee2dd24d5d7249ed01e517c64c3a92364d292b893aec9409e36529291b37fef0d)
(pk 9 40 0x2c392d1eaa27dd4cbb5d608a4e3aa74cb5af332d22e67b881f44cbed50eb7e6f8645f13808ee08c25a7e9b4f8d506ae15c53c2d3638780a369f09cdf1220a9a5c053e45cbedb0d01cb3cb43a125f0c872a686b90250c7f0cb6a7d2f7f04d6412fae9f3ea4fc347eb14d88c5e0e209772951747f1fa1a2d0115277e86d010cb751b68ac470f4fa940f949d435363fbe52e3b1185dc97d7e4ff4354caecf15178cc0b72c12f997ea6882a511ad4426b1fb864ffb97d67a1ffc26f866f9c45a3ffd1dc961bad556ff8ab3c86a4576d03a7d4a8d94cbe1d4af052e21969d7c3610336f9c3c9397d3a6b01143bf11886572f0f3f536091615c494e1a67a97ff1806cd2da5f118be5ef520fd7fd8c7e6b4da182f2e98869301275a63eceb2d10cbc5713a5b9e4d3e2ff47d130d15ca866529bc705707c0cdf56dfa6d4b1a35850d4b808b5d6ab7fd4adab9f3))
(br 206
(pk 8 23 0xc97165f4fbbc76c63ed463752ea596ef4b8ee6cfa6faf91e4661d2c2317c5df98a575f8346f9585a1416ee92511b56362f95d622b051f632a5b2318bad0748fb2545f52c117ee426e0d84e44c07c3b54c3ab9bb1b236d22d0515e0ac4bf5fb272e95729f56ae96572778ecc704d1e1397d0d1f6d3824df745ff57d18f361d0eabacaf55dcbe34bbd796997e08b31cbf4603d1010a6bb5a0b11f9f12158ee25c6d3a6384ba3356e66d870666e9f26f047173a8051bb2536749685f26c184b55438a78a1c034a9d4c985374c8b53eddef2955a2c478134ac58e5d0642774a40d5a9f52b0eae2b8669b8ae24a55aa5d143)
(br 246
(br 86
(pk 8 29 0x49a3704276997d0d630ca3dea3f387bbacc9540ab6f5651f9474ac6cf147eac53e46c48a6be2f8c8337e2db7433de19d1b2a81304645d2f0b5c4be3f3769453bf14fe9e42119a6d0c5f8bc5b392ea6d0c371fac59fff10c8c5d2a5dcbe09696d27f9ca1a2a9b1fafc594607e651947aaeb5f96d485b532367916cbf3c9d4996e8c827d53eed5388ed5c0e9bfb0d815f4e25a36bcd0cd25d650f38a7a91858792dd9c2d9e51fe69a5314da995712064f21d2387bfe11aab184a8d6a5116972246ceb99297d592927bee8686ea34db54fb174a9ff28bee5b75a7fa9556ef70ce4da4260b8ab50641b1c4b5deeb0b9155154ac2416555e8e37ef7b22f83ac11e43a8c96d75e6bb8b3567e230ffea214d)
(pk 9 28 0xae13bd5a6f911b3c0c1f6b6bba362f3de3c9254268d97ee50cef2fb34325e06636ba904790c9fc2ba1b445a7e0caa886f743463e1ffcd10346fcca43c89b3c9ee4757161b7baa85a7dd90bf722535447c760ff434a4fbd91f69920de537eb2ee15fac16f0d6cbe8609520b68e787d895ffad0515d4f8914fd028b1f6232a54cc49f5432ef1fcd5ad1255dc18f5163f11bbfe9b7eeeb2cab4a8fad6f54d61478bf3e77ffd48bf04177223fc462aa47f56a0aeeaa4107548a9f4d2711dac59ea52d8b7dd362fdcac367b478ad5a9f26aeec2ba2e94a7d72bb8fdeaadca0c97e4eda9f6310943c13345b09eeb0d965c56a030ba6c6a7beea3bfd0322c3ad93752aab466106b5563fc1e56a2d64743c954e20b9c83c95932322ce91dc775eb1dd54867b239e183c866c81deab55dc7f2f2e432a522e19e518f80daaaca94d6ebff8073c88d6a529b0e8bd65729bbfeb6877ea3))
(br 120
(pk 5 20 0x499a51e191daee9f0dc14bef35c9ec06244603fa01fd3f0d65f05bff537485a629ab)
(pk 9 32 0x524b0ac778a29fdd6269e145a4b93a530557018b69453f6c84abbb44fb8c3da2dd46d4aca6effca53ec04bbd8a7c4b5dc6425d2afa6cddfa62b470e861de2d4da19046774466fe13e9a63ac2546ef78ecbe6f03b8bdd127555d02f78aabe23b20b05dccff1f48ff7d3c69fa66c9e86809554a6905a910b197dd6962fb77d47a925276c953ac75892df0d3719b64b6dd4277866ea5b5d5291cd333baee2e6c8a6ff8438a5675fdc2b6b0af29673d77551ba863bd566e86b3c54f3a96c2d7784e08a5041f2b9941a6e9701688ecde3f9a70e1585b74043a3b8135295c557252c3d6886274ba233333888f8abd52eaec39be6b2f8ed62ad2952b2cf84352d932da230f4f97c466934cc76ff9bca57716fa3f0594e79ff5b07435a1851f844577b7a8a885378e1ed37de19151fc439f0fe0c2b3f08fac2b52ddc2bad61376e7cefc42649448ad3e5d698b49d61d2ea51fc7dac5e61542cc3d8dcb4db351e21edd77a5d48fe0b7e6395177145234e3ab869165d94f132a4be9677867d4bf34beeb94d919f4bf7d6969bd5563a4494e4494ba2b426243a9f62d02d2d901d38e5b527e09ad0ef4679))))))
(br 190
(br 54
(br 116
(br 217
(pk 8 23 0x165ea03f321bee129ab9a7ddf6087612f50a2adf4121bc137826cf15ba33349d7925aac129a2585ec80d925c38267c43f31bcd2273eaef46a64f94815898e8ce7b178fe8217db9e78e017d66601b96120e78fbb7bf752dc2db8782b7badc6e0c86f56478642504256138facb49e77217e783733f91e18e21bcce7afd79866dfef99e67dfbbebbbee29dc8ad6836e26027bba3e17a3c8fb2755a712c3c12751a4ae17026cd99b7cdf7234ad12f37ab7a8c13df04eaa2e1a4ecf5da06430cf26d54fb6c6f19bbeb20ca92c9759fc9451f5b8ce243799e3482131e0ae0ae4a3e9f1512823e9d2ac2ebcab57ea377f3405abf3eb3be274b20d8546bf9c471efab4deb71dc131f0cc831e8d1a42e2a03db292d)
(pk 9 31 0xb243635a900d2af6065975895fcd28f1fc3394d8546b74d8feebc728f1434f5819d6a67c1feb536d563828bd7e17e62cdffd70c5643268d3f8670c86d3c49274d275e6599fc7d520414cece2fbbdde2fa4b5f82b4f826283b534bab0ed068c34c158876d6034490daa594d2ae7f8176ae68d6a4837fd620f585a6de75a15c83b5358454b44102658784e3ec756a88f90c4ab7be1acedb51a6f412590544f0f1625929f04b47bd1bbe1dea99aa3eb20952f9b8c51dab819d610e595153639b7862b4f892caea1d8a845b66d75beec3a5c0d3e6dc27b5203f32f255f99f6b40c46a3374fe0a2bc10230e09bbed3e06bcb68fc682534f3da8c1156bac55f7614109daa099f0ceae710481bcafef346a2e295f9793b7dce2028d6f0ec9a52db678acde3320aee4d03379693fdff500d925ac4c3719c145546c5613797bbed9c5637fabccc226a906179ea2f19eb01895260ffd7aa45c5a0cd98583add0ec2be84ebf9adea2a9394c5def82e2bed80a7e080cd58202dd0e866b159a193f1a418f144c7e18f676c27d63e28a67cba843c761128d3fd61d4a75a592b17ea427568cede6e94c8766159bee4eb8d121f))
(br 111
(br 156
(pk 7 21 0x172126f94cd2ba868baae59f79263a03396a626081e66a08b7061f1750cd63ec09b6e5c5d4bbeb5587258fb38a963c176247a91f8a466411f796274c12b9588668d294bb792f464bfa8e337)
(pk 9 25 0x25acc4955ea2a8c417529bccd06c397f190feab5d2dcd3efed22d4b8c709598aad962f7ef12c2eacd7fc775a8cde1b96727693e9505e09ea1e60bbf693612494d234a68ac7d8bfc1208935badf70aea9792d1a7a3ef537223cf78ae338e0c9757f297abbc5425f717ccceb3dc9a2df63f3795c83270cbbd3a2941941ef59b6afe129b396a58f3bfccebfb8e24a29e9ba191e121d119553608d745efd8b69907e9f5960581b86e1b0a6704a9208c88fc70c833d1f430ba32838702904f3f73e4aa9b61d62d535a4e6f5fca65c6957a4361df75e537da0f3b7d48206fb8a574a8cb4b8b6866934f32f8f99115ef10c2ccb70d6e47aeb54658c9df7f7a8aa76fc068f0fd274dbe82b67167781ac6feb3118ac68efeb3877e7ae999e6cd17787a799b565fa94df31f4d93aab4b1e7a79f27bb34a9ed34ff4d99dba8bf1d4ced537c1745c0a87c5d069d37c174347be980d0c324340c32d31d891a60f34afe94cddc3c29eda3e0b8640d0db3820b7d1dbbcdf15b86f328ae446cf153be6cfa7ea525aadd6b7ff8b71e556ef161ea55182ff82eb1297596869ff517169f74d8b0fdb4146e97076080737e64177ab8b7d94a795c8677deb3ac969bcd8ddb))
(br 151
(pk 8 29 0x281b27447feee4b7edb05d370c80df7af25d0351e77cf8ba245a7dc757f8261fe8157e2c268961558bc7f77819f9b6128eabf0ccae2d462bc8567e0bbef721ec2df7bf77aad85b6a44117535b621bf0b036e44c3adbc3ceeab1209586fb43396606caf4a24f06db4fb4d6215ed5b8660252934bca4242f20a5cc7d3effe786602253582cbb562302fd4d8ff1c5ff781ab59ec2195cf997e16570dc420acf11bf67b16a3dd6c23faade6eff5)
(pk 9 29 0x6d35b5a6eb67bfe6f19dde2adb616a95a5c80ebac21bb3c3a67e28ab7f31ff616598756fff820b8f20e99495bea1dd182c0ca562ad6293573f4bf2969aac7da8c160c9a5d7a9f883669b2e55c2da66fe8f8bf0351fd232fc0cba54cf69ab4375894ed834bee9af29f2eade094cac48b4ef03f3086b36ce0b6c4677c78a60d5aa50cc7b6f6999f8702978fba909c37fd1ed34d3fed3161e4bafa2170cf702be81c422f70cf708b08dfa788c1d1641e266b7fc0612b137bbd440abfb71c4a70d27e3c83a69bc71bfd48f521445afcf6ad5cf99f59e16c525bae8d43e341a1ac5147bdba7b3799a4212ad25dacb39b80a67724dc1a2bedc14da8de2cf118de05061286b4daa2dea4bc782ec4bf53fb062e1fa06d9ab1528669711b3dea6f097997f9ba30b6e5c326a3406ffc171e7fdf))))
(br 62
(br 115
(br 151
(pk 7 20 0xfa06d742d72690fa3c1277de6a3c28d23a191781243eccef09dd1f7bf5fefa5da755e95be667ded51fb42b7dc1a7a43aed5fe06beedb039f169706bc83677dc7b548f23e13accd8787ca57783d7f6d80f9282b060356a4c9a254ddaab96dae8babf5cb3cefbfa7b5fc498e329f2b4b667df9b6cd6a28a7daa25b6efe6825b4bfda5f57f52eef2c5da981e6977db6bf83f87)
(br 156
(pk 5 12 0x5d12a500dae83176b4ad23e2d1f971a60dee8a65d6f153d0d4d3d2539f2e4bb1ef5)
(br 171
(pk 8 22 0x2e4ef2ce6fb43566023bf37de3bf66e46d4b3f4e1e56dd8bad66389518b1dfb6ebc4797ab67eb5ab3c2cb2b6594db998baa3e2ee53ad54bbc259815757275db85818158f097fa8f97fad8098ff5fb10ddb05cdf2dbccdba1daf37f9b6c749e557db215af219bb17479ad06cdd2cd7584b6cf0ad96053312531333f1c158e9035c7ceb4b7abf614587cf987edf870f2cdfaee3cad2cc1ad3ca9eb72ea86aee7b96ca21bb5a3ecf73a8596c174356fb40bed83b3cb6ebd2b479639f079bf5e6d4adf33cd)
(pk 8 23 0x16f2fee3b0cafc54f2e8504d6ebf6781a28fb3cb64b5b83361e0f8135e52ee5b0f662b25c0c1e5f98717371759acb17fb63b67935d6ef2dfc9f729865ba0f85cdb67beebcbbc69bf2dd6cdbb32fe6e463eb4b64c50eb1da7934ae070cb8fbeeda93b3dbcdb027dd4995d8e1bf796dfddf4ecbaa4e144bcfdcedf5a4372f23ab5447d9e659be0c3e90e5132daa19e585cddf5010cbf74d590b66edc8b6ca66fbac2bf15dc9672efc17db76028edad518ed05d7ed25307c3277afcdbfbd9806dcb51159d97e0db203721b7677e4b0dc313cabb4b9acb77f2ccbf9b83e07c2eef5fc0eb45f82b3c371596de20f9be8680b0e2d0c82ed31e3ad26695fdf5660fddbbdff039f))))
(br 117
(pk 8 26 0x550cd4ada2b038fe09ad05aeaac178c579705ac848fe5def16926379fc0e59fd1d93e24ef5d2a87657095980ebabf89cb30eeec17970f87f599e7f5ff6d81176799a8cdd2e4de7e3cb33bccbb57e17373db551e5d8c80d0c8904dfd0d852705b2c0ea1f261b84e5dcf8298dec5a552ec0817972ecfe0ff6f9412ba7d0b0aeec5af32aa5c176d0fe06cc31fbb15a7e3c2ee5a52cc24fffdad36c2cae3fb19a51ebf7d0cc0b85ba7b4b9f7da87cb13e2d1e2ded59868120214e7fbd1ff447d43d8cfb76db5937a5c87df17fde123fab4a3bd)
(br 111
(pk 9 22 0x61c8fa505dfbbc8dda0c9ba56869d02613bbc16251a5f8cb4f06c4d5fdb94bc7c165fa366d9626f4a7e12e6d44c7c66e8a7b4245bbf37467d4d3db41794560ba50dc4397e193f8ddbb8f329f8b7a50b57a21d7ec66713697564d9971a86cefbfe928bf63035567bb28ffbba6154965609efda60bdac56789b5136ad867d45b2a9ad8ec525bad5e9f87f6e2e857b6acec2abdc4b6b01ac71fefcefb33bed0c778b51156dd3652ad935d6ef850cb46ed34f479ac0db5746597729b534eff332f7dd623fad8e1fd34282b49e7bbacfc6561cc399d1e5bc6ed5b32b6a3f141175106d79237febfa6c3223f6df9b50df536ce440bdf52a4bf403c1f6a9bc3f1903f509795ac1955947bcef358507fde778569064a36e5a9446461a35e567977371adbef72ec960c99d940d0cbf3bf69be6b55a6c322b25996b7f7)
(br 156
(pk 5 17 0x15b3ef1bf7592d37268beed0d3ebbfccad6f0521ba6cf2dbfea5)
(pk 9 33 0x1d78dfadcd62f6986e49c1f3481d43cfd4a6f6d03525f99cae8d36c7a5ccb7f9f77b819fa7f2e821bd82df465de55bff30db5fea51e3bfaca72c19f67cf6bf84f9fa1b597fe6b3329fc536ed34b97437378b7de1018ec5edd0a29b57ec43032dd6996acf3c70655a3b288adf7639ee8f4686ecb8d9e569a40b6f16856c5bf26fe60bcf05d59e7ea6517f5f78bff752c9adb3ee7cb56fc9a0647229af11928339496bfbbdaaf938b9be5e0b07849fcb5fe78bbe7afd623f79963f49b361789b7f37521f92707caeeb0dd9ead7c5d8cd5fb9f7ca2bc7a94ba7c56b30b83afdca4df10f55621d584ace5ed9f6fe03eb4fb66653543e040f9f89ad28d0675b756a2d235bde606db26e15d6aad1afa8ff22e530337da42f5255ab82dfa535b8adbc9fcebf55581da137c40980af2179ac058a3dfbc65856e6283ff40f89aa25aeb135d75601fd0bf53ac0fbd447d9aa76cca16ba8cdf67f0b16e7994537f5a77762e8bf62b4f58a6ca56eb34dc2cab5a6bca3f0ac1a66daaac0e37f3c16f76989fc52ed490db6db5e903b4cbbf0ffa29af4cab67aa887eca0737b4d56572eb3d34034d2eb3ffe01f197dbbc7334289)))))
(br 70
(br 111
(pk 8 25 0x1ae0e299a430959c13c8fef546a8c7e8f0ca5814577f1770e63e61ed437e09bddef551adc258af721a1dbfd9b04df268fed37998ea21b7f8946bbd1e09f5519efb4410b8e5216606e2d37782f7d795fcc71905dff2adbf360502a5865ff0f2a2c72d7675ba8c1a40f3794cae14f5181abca6e0bad60dfe3fbff72d52912fbe5ab1feb1d62b62bffb4f763ad57f77cb9d9cbbf403fa1d3e9e5ea0ce1c9d55be4465461dac11275b52e4319d72f320e57ed9e1d15887a635874fe20bbc25bd1506875a63df1c2845ccb3ccd85652ef0932df5a6338238c460ebe536b9b70188ccbf5bf)
(br 181
(pk 6 20 0xb777cfd7e19a6e61f744dda21f9944df28fbff58e7d47ffcfa466567865377888de75a5dff63ea69fd6a5d6315)
(br 105
(pk 5 26 0x93dfbead017cafc139a0c0d5c8edb5796ec147b3dea9bbc5f7588fde62361c9d)
(br 125
(pk 3 3 0x3e8650cefa3)
(pk 9 36 0x257e199dfb969a8793acf4bab40ea9df81e0686ebfb15c368c4df5b8377bee0384cf813a78e09577a52ea52751e03c38ec3b4bb96c561dbe08b727d87b37dd8f94cb7581af9a301877c2a882594acdef97dd8782c7fd832f34deb7bf6151bd5f587f10492f726b7d10da9f75c934156e4b0cd2e77fd4978f10986b4a3cf559f84d77fead4ae97258bfb30382cfff98768697a4bf77d0d34bee30dfd682e59d2a98efdfab8edb60a6c83562b9c71c5a7a40ff4c72fd72b16ceef75bc7beabff8fd9eba185df6aa5c375d10c105d4a098f3dc137e0effdb562cf7cbe80b4dea3f50f27718fe6d0e396e4db4a6d9b9b7f66ada9ee4b6796bff09a044d120882b3efc0ba6ea57dc675afd7fef3eeae7fcfe7fc6472fe8336e9b1c2b0188c4aefc079a347c9d3abc4ba80d445d70e0fbbec6bf811c75abfe7fcda0775ad4255fd954ecc9bacc74dacd9f1b40c1b7dc56bfb1caeb57fd3f6e0696b1e036d7dd7278dfb4cbf5c81addb314e7fbc9f598c81d69cdc9a12b3daabb95d6e190b9b57ec27ecc615666dca03de56f5a5f834bfc72fdee0efd268560f82ebfb913049f0cfb40fd50cbf6328e6ede92d0d699eec728fbef523)))))
(br 78
(br 115
(pk 9 27 0x436c88476ba2f153c769a7e2ad53e12ffb4c11177ac5d8f0fe043c94ab6b375bc44ec3734cd5aef4db0d3641806b3ecfbedd4dcb5da49f18b5ef8147864eb5db18856abf9dd4d6c25b3b7a98e0dcf75177da6cdca0dc7b7b99f84b5cd1ed64758c48022a2f4f2c5e23e0b8369b853c42b50c81a12cd4336b6c86891d82ffec73e0959176f3bd0a5962b3c2454cb52807bedeab34bac5e0a029f6d35a315fb6c0eec5daedaa3c06861e4b343a52d728eb3b6532d6a6b3d8370abcb3d7e24bb5a99c2f5dc159e12055b4341703b6d6b9a66874e2f54dd4bdf06e375ef83ac61b989964ce2ea19ada9ed9d945e5b75a315aa3d444337e12b00f6de5a4e593b299ffb50341dde8a96b372d6f21ddfc71bf36f897f1e591905cde028697e1e6cd7f011a76cdb0f8bbbd1744a59e54790c3ca1a5bcd15122980cfdc8268c6d0e8576686cf6eb6c1f2ff6dd2afe1925dbc76ef8ba05b30dde966996dadd120ebfee5961f3e4b811c38ac0dfd93eda3b4dcdf733166c3f5b4db62d7fcdea5031c7be0f810044b6d3e1dee953be4be7d18d9ecc1380db312bf1bd3a165ddfcbf8e886dff8ff2ecad4a5bbc8db12bf869b7bdad)
(br 117
(pk 7 16 0x2bc85a6e0facc7f05de376bf0c8bc822163f4fafcec1749c0e271a78cb79566f03b156abf2d88cbab32d45ac89056247f0fede976d05dfb0a94b6ffd687b128f5882e0f86466897a4d22d160ba51f8567f0cdf743)
(br 111
(pk 8 22 0x5221895d21be4d3d44e2e09dacc78f23ee904ed3c38670619cac8f4e89da502c68a4d643fb87606b32194b6db4565a37818bc151a86ae969ed309ca2dbd234c53f5fc371e52e2f10c487bb7634258ff25fd6c4bb2df76d14449f7d3c59a7b1f3be4d959c734db1e6286697bf1767ecd31f28afc561ba3c243b97036b3ee57d46d865b419bb9b479b6fc5b067278ba99dbd436d4190a47f5829fb8cb6818448f2b34f26f29bdd62b63693f8163f122d219f72d9ada794a246fc8fe63c795e8c8375d1531fab1b7eeef81a5c699347893d36764bd284b4fa3)
(pk 8 25 0x16d5a07758bc256380b08addf0599f94ba0db4de519d887261d9527d9429e69f6d1d808ac6a3cbf4d97486c28f6281dd61d46bd404498e5bfb94756057596a5e1fc64abf35f8775a5695368bc56a35f8b1482d47f705dfb182d741914f55a5c199fc56dade5fe024fa4e089fc9d67a1851ab178862d4766db77c04f6a2d46ab6175891483ca6f4b90c0cf69346a3c24a2cd4dbccf316a3610dc6ed6953ef5651f7c3e1782f520ba4d1adb0515aff3c3fe52b57e2c1624b3cd3eec2542d8f328322de612861585b0894fbffef564dab5ba8f630109eff2c2a2d04b7aacabc52afac02134679958a7be75e5f5bb02afc175bff))))
(br 154
(pk 8 26 0x10e5bb4aad87389bdd65d011221c3ef6b758d6e531b476cb4f6a7afc2bc2710255e5777a57419f4e2060abf3df2825df6f0299e082d56c52da9028dcef090cc788fb3e63d57e5ffdb262db8f7ffaeef0f5580b0cd8691a7bc659c41a3cdb8dd92d8fde69f01615dcfe0c7c5855747e49ec569e0b0e975f6fcbfeac371ee7f0adbd92d66c64fda6f2955aef8d87ee4da0825dfeba3)
(br 217
(pk 9 28 0x679eafabbc2dc8886b337cf176cff782de88ccfcab7309f7d53e587a3c8feb0cc46b77b9df7d5d3aeac78bb1f0dcfbe69b328286eab5e43a9b24fb277c03431d829a5b7f7294f84add1e77f09772ba743779977ab2ccdb4d344dd979874a7cbaca0a7b5e425046dfdc173c587f03a87b4df4b9ee4787d825b31d3e5f4cf7d0a867de5c43047098aab1e53edab28d37acdeaca16120c7bea78f6b33fc10f68f823f8742efcdaa4460b05fd3df9994f7594d3be375b369b62d1a4d6296c7dbac045eb0da7c2ed597e2c18ad4cb633dc6eaa2d3c1dfa21826d599340fcc2998bf304766f17bada7afc7f31f0dd3652c6cfc2b7ff8e21b92784adbdef0f759bd959e9f16808de94c76a56f9c59e6f821bb4cddf52dd485ac7cf6f757ad523d6de62daef09ffbf2a1d9bca493ee9775d27d0dea34d58db69121fc4a2ef3ca82c67ca77d98d2b60b9b04aecde074d3d3f482fba63e895bffc647abdc2d36d567b14bb0b3b5282ded2eaf5f7a3)
(pk 9 30 0x2c85d12fa8f1fcf758b0ebfa4c25b40c7bb49f74cfbe1e97db5fd92fd4aaf7afba6cbf26f981db516bcd8ab2b7bb2ec374d8fef3597fdbe41eb056126b014baff7a1fd4ad8a5c486799360b5b015453584130456f27b9676fd4fa129b5db2d1bbe05b57a3b67e9751e7b617fc9a269096edeb55957761c67fcac7f3ff7e02ad8de14c1b0ad4f51134b69f29c7ac8151e6f09597ff4f0754a0612b2ff977e8babb7fca83c8ef59de289a3ed501bcaf55b8f6b0f014f8163c54fb8314449bc565b7bafc59ef1d9fcffe3820e96c863f7fd641b9aa3aca7b417b9bc5b2b47bcc5dc76fc7f165585814bc53faaf57e5b6290c0ed3657fc0eb4c24def72e8de1b81e5d7d163dfd41ffd5b269f7ac1d2dd5814ba7fb27dc26d8fe6f087b48de258404ce673e531ef8c868f82322fc9a3fbd52f654af33d6351eab3d88db3f47be52ffdf5dd866c28bee1364b3c3461f)))))))
(br 86
(br 214
(br 154
(pk 6 24 0x38b6c0617dc76d2e09ec7557ed0fb6c386e4361d2bf83ed5051fde96e8c9bd4b0bbde54238f36dde38dffb4bfcd2df1ac8f1b36b79b68c13a366f9bde96dfbd9)
(br 151
(pk 8 31 0xfba882def2ba3c96a2f4f2c51eb01ae8759f3ef4704057e19b4c0f9dd51b5fb18fc07fe5982fd1479e2c16373442fcc3bc1c103df71f8fe8f68866f4af29f012b0ea320bae583db2ba8d1e1977d914a1f0cbcec48d86607a7d7ef48eabc96566174bb4297ef047747acca5bf69af2b16d4d14433ea0cdd81d6c9cb825a49ed68ac42dbb478130ccdaae9f117a324c84f6aee9f2bb8b879d30123fcc51eb0fb0b45eaec07d219710a306ae45c098668f5dac4e2b352ad5e9d51467baacee3f759740a324d05df81ffff3bc9aeb7a4efd5bc8ea28c0d9dc331b5f)
(br 111
(pk 9 33 0x1f65a1a64e4c93d8af4f78728eca8d36c79cb571f75dd022be6f588d32e0fe93cfe9475315f77a36d1a93747d7fb7a45caf4b1b197671dd19f71dd57ea396ffed954ae8d7cac4bed323bd51eb736cac774d37224d02bdfac1d9c95476c15f72bb7c82eb0b2fbd246cba8c9fe77127b67b96857e5c78eaf57108bedbadbd7c9ee8f7aa8d6aab71323b2927f715a583b9f86724ddf05a65f08aac377a95199869a51b672060ff6f579ffbd7bc961ddbe71479c5d95477f0d34a0b3b8d2795bbd5f7388eabfd7fbf36dde36d98d2777fa87afe2a6deeb0e6dab86f76fbdea7126d89540f8efd22875f37a36a35e51e322c48b9a4dd7aed2b884ddeb126aff0f9689b7e033a9f230d8df03deed9c4072e7ddbc50ebe8f03f466dbcc9c1bec753d5cb4d1b632be139d7de9736cb51f760bfb6775febf87f061fe5c49f6eccde6d864bf625fd28d293c7beea3d5)
(pk 7 27 0x212f358a97c4db70ffe68f0899a6ef3f966517a0ff3ba994329a3a87169bc8ee6f8c2b5bb2b02d9833ab045dbcde1e6f8ac7e1d21f72c0eeb3dc77fad36f4612a3f86f2b83a5af91feec77822f2efefa867b9677bb69df9063615aac3758b4cfbfa8fe3911bcc171a8c1bc7533ce25a93ddc33d5dda8d7ed316348b6fe6793695ff))))
(br 206
(br 112
(pk 6 19 0x9bffbddbd55be2e9fed3c3a4796ebd21931f1c9547bfd434716a9490cf74bbbd1fe231fd059432bbc20f79b434738b9e4b)
(br 115
(pk 8 26 0x29b28ecbbdd90ddf4b9a40c7a57d1b34c081e69034b92522f64ab34f95c0f935dfff8a65a77dcba5086efa99dfffafc54ae2d7170eadf49f6cae120607a5d3e02129ebba2d27dcb7a9251fd8432df02b1f2cb0977fe7d2e9ee5419d1117bf10cd2efd28ab129be02b52b98fafc54f75bb44c568a7c557e6fffd76e2fde36c197c29f78952ef412ffafcba2aefbd5855452afcb73bb440425ffef3bedf0e59e5be1bd2c2d3caa2e447daeef216c07e98d95caa46c0b6d3e77e957937c5bbf1df545312e0cd29f31f5baafd2570187deabb016d8ee23d980c1fa569955c459db02835fb083ba65314ecc5f833f8331e317bf3e2e818747f69b0b89b6b3030d)
(pk 9 25 0x4d9df17cacb12f5db458c9ff7eff8bb3f87549760ce197fe7363b2e8b10d34fa2a17b159e4d1fc14e22a5b15acda6073a8c9c32697e2c4955947a6f29fe9b72c1db70fe1a2ed361f25a1a2a61e09de8bc7456ba56a06de8b443ade4e9726dcb43067162b1f94abe6b0dd76431781a5c2272cfbbd4b97f8609c06b1ef32877de195223c99941c93b30b65c0fbea188efa195f0a9f84ae93439553749b0cb54256abf2a9ee86afbe8c4c1ba1b2e4b2d8afa83b169b048ab582a94ba077d8f01917b3b3c86a5b1718fa4d7a87e2c2ab63aca396325e982f1d01847e5df94abf16ed8b2ce5cbbbc9b79e6f55c178c391bb4c9a09a33368f5ab1962562383298aa765b17fe937b7ea4b2fc8e86866f36f54a5dc5135bd7d7fc8eef1cb1a95ba7bdb8564d25b7aa57d3ff916c39d9d7e6d99c93711a61a5fb6f290d8f10ca46429193f21a967f0ac3b4b87dea576a9c4aa62b6e6c2b5b3bdbedea1a7a476961ffe8ad5d9)))
(br 140
(pk 6 16 0x389866cfa5792a9bec21e44bcc134626e89ffbf2d8ee2994aeb2984bcd8557b6e8f9bfde9b)
(br 133
(pk 8 23 0x3ecee3cbcdf47baa8aa322984c10f35fd92cff758676c3cc6c711383dd56bbed8c8af7937c6fd1f78e2196dcd9772878b218fbf48dbb212ef9c5e68f2a75afd6ed3cbb8ad58ab33a8be8a3e675ab97e7924a5dd172ef7919e3337761f60646d0c46bb86e5946f9be4f9030e82b15771184f587dbdc52541defb0ad8599b38bbacde0243195fe82532ecb305867fb296f6dbabb09c86ca7b2384a8f6168a5c040c140b056257f48a554b31b0eca5951b7a5b7df4d)
(br 217
(br 84
(pk 7 21 0x7d3e8a94415e6d364fefaacef52053f8082f7ebccc530b056652f35e5a27a593fbe19747d1b017fd0cb2820ba782f454df0cba3e8d9c4ee05a0b0f7a96fc7a6080b59d2d11f68d86486247b4d1c47fc7585a9e3ffa4df699054cef9788ca43cbd25347fb6996c505b2412a77f9cff)
(pk 9 28 0x10f8ff1f6f33747ceb29839ef01688ab76ada78fb46a37b7ff1776edfef33747c7da37791d453296fafc3b9e4f96da8b68aeeee8f8fb5feff88556b7119746f168d9be52bf1fc54640c84a3aa8aff7110cd2c28d4794b44dd48ee262115afc773d2329a0516fff5e6c9e9713db8621ae9ff5e6fc3714d1b5fe6fc237a697fb7c32c7405b6c3942b5fb08d394f92f11826dd8c7f1c86e3226908bf43f30b22c74b2ba547dfbdb63a9c5958c32d1615265a39fe28a36b349c04df6e8ea59ca8d0977b6c333610926b321996121380a5cdf032e92ed16f14cee2afaf6e099e3f94af26f9c7188c4d1dec904a255465dd562cbbfd3bfccfb37767a48229c6ef24d5b8c277e2677dd9ffdb3d252e23c9be5d93505b6a338bb89a3fc70f779d7be0fe9b3dcbac5b22b10b3cdf1d7f4ab45857ebb828f7cab3dd6f912781975b3d9159774d10fee7ff457f045989778c9dfe610d4595df59a355))
(br 82
(pk 6 14 0x14ac2f7194ddb1a69546dd0921bbe8d87c3bdf9c5cefa8ffe10c3f79065b6d1274861b6179aed7ebcaad77ef)
(br 70
(pk 7 19 0x19fa07cd3057bb3dd7058d56a31efff2cd47f72ca8c7eab7de95a2612b28cfe59f37587d5621bbff4daa4f621631fda259a314fcc2ea8ba3fde5184fdc56191660db9c8430fe06972ed97987efc411968b083252e2bbbbef34d)
(pk 9 33 0x52a366f8d37f9eeca65c2123df7c96d10fb7a577175e96324bdf177bca31f7d652a1de428be951d43eeaeec9adb0fabf5300ff53e921957ded3c8e3ecef3a8c828f5f7ffcf4c6c7a61311bffe274b651e021a1fbf6c0f07694ae77a9b74e1cbb4f033de063aa36a54bfdcfba180876db1e319b67764ff8337b4f013fc110c53f4a1346ef20e1e12a5ef6f9df11d4b45f7031750dc42185586c74d6dadd4b996c516c2d9178e2a5775b90486529a02098f3ac84b3a60ff64b2b62c591dd3c2bc6d12085adda7df904bf5def8ab1d10add8da6972919d2d4f1ecfe02db24f6882e536ceb128f5f8fca47f191342c6e5952b2afddf2b3fcbb91e05efae8baf6d3c5594a47f842394d93bf6cdf46d5602716377c253dd1fe677add4a51689ed2ec682c221067293fc587da582cf21df7e8c53290497eeeb6e82ed90ca60275df9de7951b44f4b88c8253b8f49c608327f17a8c2cde13a5fccc5270c5818089a5e7e0cb6bbca69359b488f5329094983253dedf0ceb20bf437d47cc515186fb24a710280acd1ef309d36f3761f))))))))
(br 78
(br 206
(br 194
(pk 8 26 0x13e499ea12c9cd2a346ac4f5e4ad0e575f1507c2b9b85a05a66dac5e9396a602d31556a8cae7665525dac8593ecaba47153dccb4615068fe520cb3bd0194a52d93d96aac1a8c0d829b25f080fcc2d21fa89306045f41635f875731a52cf8e5d2a2e5682ae57e9b610728f2985466fafc3ba659dea3cdea924e6e51a08ad37559547f290ad375da5ca48ef4a6d1f659453a64ebd42fd9db4f9da1b174efaf866c503a5c83b6d37a48f07c8701a98a82bdb034da3c1f01153b977a201f7db6ae55cf88bd889dbf386e6ede8dbb2c29f7a546ad68afdbaf315478fe69a520acd0f0e2f883bd070d3a3ebfc53bd19)
(pk 9 29 0x3c83e61d4bcd562a16a301104f2a3ef966c55a61d0cadf483b2b6f57c3bb96885f43079e5a6ef4bbea308857367eef2f56880cfc5729a6cdf07c0cef816e81ed115c394643c63beaa47cd90c3301691670ea449d9479480bc5737e05686b6ef94a8f2d2843d6614f03a56793960fd94dc83a62abd20f9ed96ac542b1652a3122995da2ab432ab081afd94e5895e4df8277ffe233d22ca3f318fce6c067f01a8d495654d2b99f1ac0406d197d3a0329157bf0d0b92f8eef5a57994a6e86191d8aafc195894d937a241d346411fb283ec6b5518eeb29b91fbebc851a9865eadeae4f2dfaf4ab5deec82bf03e3f5fab452f2d0cb3e61d877d4f206c1901cac204ac8fd273ca7ee40ff7cbf5232d5b7af316a35851b03fc666c7aa53e6c5abfd5aef8337729dd987fe01c9d4a432b7d5ba4e876cccb9ca20d6f7c33e92b4a61fd929238be2cdefabbf0ddb))
(pk 9 29 0x50e6d24eaefb865bdbfc693ee17dd2fb18e3b562159d97fd1ae6342d7dde902c7f41dd0645cfbed1d97c4a6d4b8ecbe3a45881eec98dd0baef1e558cdd9251177b8de5dd8a1a931db7a38edbf28cbedb666d00fdccc2e04adad23b9adeade3b5f9253ddd776a324d549717ae8fcdc1905c0e360d28bddb7c04b370bb74ae2f84408dabf598f304deca3f209fc8e498fe5ea3e94da1f60bac5ba7bf591307df73cc8fb866f9b64e073e0feb9bb865d61d29baced43f031f77a4197cdf11f4fbac1bec64bba89d6ae07ec4b908fda9ddd9042cf241b301c357eff80cd28d9ac82e246af9b64c7e5febff520c3446fab6fdc5f03b1368c81f0ca34eec8d668b881ffb808fe33e4c16831ac3ea12a7caeffbce94196791303ad20904edff5ca95e6ad1fb44056212a4c32b34f97f7bb6208114365749a8c7e9b8687e585efb7124a49e1c0f177947149c0f2bd95cfdc93f52085c12e89e65dfa48bcf97204bb699a7ba30f51ad5ff59bee2d177370b89371b3b4ca06a54fd888b8b5267120a7dbbcb23e0115982e2695d88fac4b55fcf82ebe38a6f1e1943))
(pk 9 35 0x7def937b9529ae0e2885a2a60750f2752e10ffc0c073b9667e02572a1eb353051fe2e109dfa467ff0e2d4d82db935885047972cae62ffe8cbf7b97fa620dfe783b5677fd4137dfc24e8f3469768afc560a77ee4b30947ac4f75d0ce51fc07e601a6d6e5d59e9b8a705ea3c9a70d2bbcdffef8feab6aa695a56b3c05c20ea37d28f2bf705ea519fc334d80d2d70c2d095e6e45cfd415881a7f67172ae3fb28645b6a1de57074cc21dfbc32c7e620dcffc9bbffa26130d1bdcfa1f95ae53ef31fc0d7abf6cf654d28d4afb874317465062e893588543d1ef11fac404bef56988de67bef9531403d5bf55bf6ca017134cfea52ba87a5ccafa9b3ceee6fd187246b52eb18aa92e49d048edea47eaa5c84d4834b91d22fd497f0e5cfa4b9432fd6ef52fa3fc1b0ec0da8714b7c03c3b88c3ab9a5660ccf4af80d426ba0d9bf4a10f140a523bacc24badd068fcdf4df78771484dfbe96a7edd2198ac63f857b81d2eb4f0ef54105034a81d24ebaf321b4c08d19f66f1406953ea1b7e5fe3ef89711865669384bbdaaffa31c55a9377e061ddfb2ad3536faba5f9fc1b8fef71f95d9)))))))
(br 154
(br 86
(br 112
(br 166
(pk 9 30 0x233997dee7d2a12884d63dd1c7ec664e783a727b6a3415d53573d05b5bcf3521cfcd173e8af7c1516cf5b8fca26112da826fe71eec20e2b8abeacc252973b685ad81792074b0551c2aa26dfa23db84e7d6bb211846474bdc941274ac8ae73675368b99dc6c38a11c256d258fe731cfebdd04d6efe998931f672d56d1f09536c51dc1696fdbcda679a3684447c522e82026107ca1b917bdb9b91632357a51358771d2cd651acb36e731fd8c09f7c2b9e1ac8d671eff4b320f89acca255b314279b13fcef301c6b684a09c4f27b4cc3bb592c8dca06643d7d653095592998d6c2e9f32f96cba422ca8d09094efb6f3911a6c587916b593f034a202237d2d874371eb1885670356bc2fac621651e97f3a79b9f681c63c2b22b8a1dd86081ad67c22c8e0762a4c54b6ca1deca0a5846f145eacc902caee441ef3de2c25412f115232238d36f73142ebd0a8e916f2f5852c128d108fe4759510ab5861160762a5c37592b89b6a4d665f0910ace2ab20e983566785e69647be2e50a947e80653bfe37bd)
(pk 9 29 0x1171dff66454f66b3cc603b72ffd39a900d4b193a825739967ab2ae221956c0c775282c659c928ea3ecc7de24eadfee1f665ee4942f59d7dd56295b277279f6362388983027d1501094aec53996746f7a17d5f2432a9fb8d62d2cdafb8af586a09e648e60659f4ca4d475fb86adf7a47302197f761bfc6f7ac7deff07ce7dc642a39a3ea9f7b71f5deb62cbfcf9efd35972c272950f650b55fdcc9471f60cb7d1b4fbd22f40282ff85b4cbefdb16cc0723d68e4cc3eefe920557fe8596e3478dfec51a96df70b6bff4f2449e0f113ee497a469e8ebfd2575b252c7dbf964ee8d85b27badee39a356624df3a9e0e64fdb54f71eed573597dcdf6d62cd9f71cfac2daa7b892696d0b237751b1afd0fb5b4cf99890f7735909e24872278be4722a9e9b07f853eb2381e12e5c9e16e44ebcd24d7cb323ad80dcf11adc3f24927d65b415bb312a03b246ca62c23d33048532a3f4773fa0a2736ffd1d6490959b4c1146a6d98fd2654d626933df0b4f3675b18fdb9f518a388cfba66b2cd3b875571cf27b1497df))
(br 100
(br 111
(pk 9 28 0x17ea40769b1b145d087dad2b51d287124ca177f4ec93e5debfc2b15efdbfa9c75acbe9934bc8adc42537abbc5377ed031aa5c7b7e779f94e77db0d2be5d036a9bcdb35361e5fc3a8c8d76c59f69bcd25fc262e8bd1f67200cde2c437eda5d654cb25c4db3f9b0d37f1e3266cd553afbbd051eda13a06a9d1a2c4697032edfab8bfa39251e81a0c47d865ce4ebbd95b43abfc6e6d94fab9a05af8db4e21dce721ab7c1ce981affbe4f4bf5b26e3ccd0333458fc0d46fd120872e8c84a3d32f36546a0b9fac359c8fcba5b5aae903a0b1818ee7dcd75950d66e1f8a2e8bf7e3a8d2df2bd45f212fcabcc7ecd3354e371241da71dd1e068d12965b88c770e4f417ed9b6095d8c77151481c77c50b5d14f98aeda1d69858749f8d6c5798fb24f65108a858dcc90ca588255b4dbde4b369f6b636edfa9b6bf2ecd905eb9bf7)
(pk 9 31 0xb69dfa7c0b629f890878f937e21fc69a62b33872373bf0944b51eb4d3edd1097dacdd0702e6cb3b09197ec25103887e94e12b61ad74bbce6a575ea04b995d625d2d87bce14ef0e22dcd6ae3e020728b14d6295bca5397e1977b4c373d19d1a0a217a9798424a4be9665eb7fc09d5cd2fc24aa3c3ac60170b6bbcbeffa49bc1be9f08abfe2ceea0553f880384c22cf7f75b9b5cc0649eb02b0d980c0fa345ad830fa4e6273ef2d6e16cebf6143a3ada5f5eda9e0e9553ad7c0e3392cc25ff2739bcd62b67416f79a051270fa9b62a6fb14b6ef399e8171806de492fafe44d66696ab6c6a9f5d16d6e7dd742ce7943d37975b5a6492fbbdd630ab89bf1cd7e031f0404e3d6b4f8dd13b9cde47062d66da4fa357cd57b025378b2a2169b185f1e9cfd0260255f3))
(br 96
(br 115
(pk 9 28 0xda5b8cf759fc840db2ce81449acb3f219ca9f2cb1eff41784bfb0aa9a6f67c9e87f2bcf8d2daa1e73388d46761c2dbcbe0a9b62cb3ca6bb209d337e696421c25263c0395c6f0fd947a7c09ae8d3ffe018d3b4fe127b4ae9b7e9ac69f9175962a2eaf9b79b653e77b7b0a7407b5b6755fcdb3204cb2dd0b5fc09b3eff09348d66f5705b6c4a138de10f167a6d81236695e59e1284e3d010266ad5399b52471fb3662cfdc29261e87b8ab2616f063781531a79ad3ce6d5379500d4d967c3a81d7cda6d6f3496703009ccdfe46eccda92db4fae8bb6f4e3971b2bb7406d2930ba5506c203d3d250cb2b8ae7f062bccb54ea0f5757c099cd6e45d1e0316031203cfbbc04bfa7ca645cbfb61fc37837d3b871dbb204c355309612af5809a493fc9299ff83dcd5fd6e13a7df)
(br 79
(pk 6 24 0x2e8774f2ea6d27a313ba8cb3c814310ce0d02c9818fc81d9419550cf6e0ebe7eb14f917c581adfd4dd02af8917e3c59f341d2a5be9d961)
(pk 9 28 0xb7cace932ceb6891ef0e9bbcbe0516e7f08b2791c59cd242f938ffa9487f8f669c7fe8479b17be9de42be7af7cf5659ea6f74ca8cb2d8297d1e466297c32ba36c5d69d3cbe2f9ee0a1d49cea238e8afe5c7c5414f223cd9379e6d11e6cbab393677fc91b34f92ce25afe999df53338f8755ff53e40c56991567b4c84cc41e51d7debf477cea9fe1bec3a9e4ef9c3c13cc9c5d8f9def5ca19ccd3c9a443bd26ce22f7dc565f53db8bb22f82cbee3e692a875de3fbbedd3e56e5d7c5dfb05908bcda7f586e6c523364a73f613bef6f1699ba3f3d954b6c51271f21e2e950ff18b783fae82b4da7813b67377c59339d34f2bff087ac043f64f23fc9bc4397db68098f8fc1178b140eff9942e666c6e94e9f77137336e0b2104b298fe69df17865948ec53175417ba22f6e0a6d7c81e930cc049bd35baff05e196c525b53fdcdd0726443b37e9948412b3442a7ea1333fc5aee7b62be81f088eca972488da7899f9f526736c8a4b221d7d6eba090103d99e2d31082add64baffaa9de472d9b6a74b8e1e13c8ba674d66493bf6add776514ede2dff2caa93784023a8c9fc78fd4ff3ee5eb3d)))
(pk 8 24 0x1c8f47f359c8bd27a35dffa8f09404aec24b3e585441f1eb7a5b0a5546cddb236d74510a2b47874b6af587e9974f231eb6db15641f0a5b586ceeacacd1304c25b66b3c4267fce9907c41d3f154fb66dc1cef5e1ec9ecd78be532ce88584f775b3c05df65c613fd675a97d6e1d21cccb7659d6177d74b27bc3c7a2c21db66758c580f9832775ee3dd54d64c90eb762d99b0e721dbd6984e4b2bd91ea90e461758d448fee7478acef9e97cefaec1264597f4ccd94b98e6095df5bb08196d1e5d82c6d31e95))))
(br 156
(pk 9 28 0x9b2988ffd64af29a6126c12895511e19f73c4ff0dbaad58c3db964f3e9f76d93d8acf178fe3d2ba0afc21c645ffe231c3c2db5fb4d8d049dca32a6ae5c41fffec7e62a0908ff4a6b2524ac393a45d5e8e1a9df8a6df2fe3fc871c3c2f454e3643d086e0b553f324fa691c3af367ae44d230e37f6499cd2e525288acee11efd2c5722e6541097fcb923e0aaa3bffe2a06ca3f1194e108fa380c5ead593c714b1c76cc60f3bcdfe2593b8968ff31f786b92f94c7f80313d62e23b848c95de52ffa3fef35a047f40daa6f2b8dd66c24558d5b334620dfbe9a64607b6c1d6fc835a4d1534fe9bbde0cc3cb8571e15dc8df61db60ff1f67795b2408deb2a4971181b6d250ea23e41c9125ccf9a849c6394b8191c6a1dc23fa47632870215dd3e9e59e61ff8bc5651e69fb82b5653ed93085444991aa68aa2f4960557e7)
(br 171
(pk 9 30 0xffaaaac6f2a9e8adf945e1e7eec9052cb578aacc94b24706c55fb9e3ce5fe55cdb8fc727bbeec29fe52cd36eac4d9b1f7fa9fe52abbf2fc7e0bf25f87b05ec3d6b1263c7db96e9be573edfb357cc21d6696f36abd332acaafd4fb957738c01b7e8b87bf74f81bfe49551ccbef5032498e0b347a3cacf39ff4b1ffb9056792cbfab374f473e7f1e18ffdb8ffe5fa7b359666c2f5fb32da87df281dfeaa7d2364f1dc0bea2a4b66b1bc5ba9f5ff6d1503c820ca5ea21bc65fe64a510e1b981525b92099280ec8e6a227b6c96259b78793c63b99f10465dec6dbfbd68c3b61d66af255253306735a88f85e94592cf6311b9cbf2a63ff8abe66156657ed30cd924b7ff289996b7fbef1fe648ffdf9be080ca5ad6a7fd7d1e0ee99cfeaf33119f74d20e327eb482c6bf47b3a9b7d2fb7456b9651e829f7649b7751e7ee7b264934175e53213c09a80c64ac65ffce8ffa3)
(br 74
(pk 5 22 0xf7541ac7f4322339ac5de8f1ca7df735aadf27b87455ff0f6dd5a4b)
(br 111
(pk 9 24 0x699abe5f5322163519c594f25ff0d6e2fd1c3af964f37570d323ecee655d0d63c474b30e5bd5bd5a6a35691c4de1c8c64fbf380ca692132797dcae5d031782b251feffaadce4edfe2ada85fe8ba3fc8e4938ed4da68d9dc4e44b569a8b37cc119d6e475a88c193d1ab2bee415dbf691365124ee4aed313ca4faba5fc7f847dff06cd066ac190335a2fdc8660ba3fca264adea591fe10975947a0a414705c870bd03fc2f41737dabba1c3d3aad69fa9388707c275cb4c337a41719295d62b347fb5526efc9079e1bfea60337e27944d652f33798fcba813c17e1ee456acd55b27bbd5a8fffb8bf11f86492f94d1705f8ca959b681a366653d92d5387047277070fbf55b89ba1775419f2a5a67cab9a6477fc7f3f0648c13b48ad5fb12fca728515f8d11e5c45c1fe4ea092537df701b8ed35db)
(pk 7 30 0xba4cdca6d85e66266347c3d7eae533c3415baccde234d47fb279b6355981955722aacfeeb999bcf2b53885e8ab341a8369f10e716e808bc1abee29747e499b52211fcdeb730fa67a23fd4d586ae60e74d568ff589674faa8aa54d609ad552b33d64f478fe6b990514e0833b9bf05b87fb941dbe1e5ff8bfc8bf0de938a744dffca5ba8ab20fff2a596bce0fbeddbcb8c835aa3))))))
(br 133
(pk 9 34 0x33e56d28bc4172f9ec0f1795dde00830cc0f0c92db50c35e18daef71f03c92866d6dd90578df9971ccb7fa7c03dbef335fb34b6241384fbe7b1964f335f94579632b86ecf65592d8982058f20fcb9c1790f08260aca69de433d84a0255e8a3d3fe67dd65048e6de5479259ec69f7d739fc9b1347efdbbc250dc42974db34f7845f66a5c762f2d86ee7249e8fec6cf65ef86985e867a3f7d6282bc57fa3c9b7ef973a7d8eef85784d651631fc8c26b2fd6796d647f7ddb66fb19966d9af70e365958acf444774d9b79a04d5c9da2bfcfba191cd3bf6e8db64bcd10a26f7cbf231fde63a6daace71254092a3b010ee155eb862b02b853b36f4406ace3040c7b3d0cd7f986fd3fc88fc83b646b7dc3af720a7d5e9967b6d7c8a8ee3d3ee1d1e91c775babddd3c9650c712af74837e139a0eec88e0ccd129f059b0bf05a28f0321b7536659ba8fc8e59f33dd9b27318f3dd50f49db68fab09158260ace7805648c559b78bde05823b93fce6eac27b239bb1edabfcfe0310aad1e01e70941ca653e6fccd2bdfbb)
(br 105
(pk 8 24 0x13eb51db4796bf12c6217dcbad304b4c3ebc9a6023d9b973ff18c4e12fdba91cbb11f4f28ae63f38e5ab81d07eac993bbee24f67a476c3a7c17653ba81338c9ddb4c72f6cfbd5d936ffe017381a49f7388eeba267ee6de6df837c665b982042618fbb287638198fcb2edec0b2663f36d98ebe552db299b647a59d31ad5ee882db9305c133272e3cbe21389dff73ff6e889cf72ddbfc28855c954cb03dba711e56a7feffbe2fee5ceef9b6ef96ec82fd)
(pk 9 36 0x5eb3567bef239cce7ca659f662b70c8abbb933584e8f092ed0cbabf01de9dbbabe739848f37dd96ad0de25b28a6f19777ebfe6e309cc8eca7b97536038c3139cba8fcc7dcb4db3ef2550523ffecd0bd34be1ef1d94e20eb6cc7c7fd74495c865fc635b1aed5649e4b2f86f65a259bf04bfebfc2f931f34f4b9d7face7c1036f86438182ae9ffc139eecbecd26f7c4618f6d966b15df415ddb6c2735ffd0272bfe9b1e492db0abe37ecf11b35761ac24bbdb5ba311e57e6e8c9863c7215bcc6b06a19b704a25b10d2f1be95471f4df15e933325955ba516de566bfe0b5616eff6dafec97ee4b2c6bfd31e99a5fffca29b0cc21ada3dff20e6b090574bf58aad59579e09639f856c7dd208193dabdb119565e7d69e5329551e212da6b9c060c7ccffe30ae24e2fb935a663af9cd36c6211f88dba19afdcef31d0860dde3b798fc5edd3488cb5035b2abeb19fc2134a096cbf4d1342b4cf333f98e9bb27fe4984ed8c9db31fead5ce695faf92e995f9dd9066f32bac843bf0cceff3029eacb35ffab2febd31959cb9f02e9aca3f945ce5bb920ae4761fec89a337d03de672f9cffe692fa6c7df35))))))))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · exact close_prescribed hq (not_goal ha) closedAll

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1.result
