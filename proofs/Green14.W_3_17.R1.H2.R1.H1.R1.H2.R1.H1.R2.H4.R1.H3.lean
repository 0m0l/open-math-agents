import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H4_R1_H3

-- The lane checker follows the Green14.W_3_15 certificates by Michael Siebert.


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
def two15At (_M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let d16 := 16 * d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let u2 := Nat.lor (Nat.land u (Nat.shiftRight b d)) (Nat.land b (Nat.shiftRight u d))
  let t2 := Nat.land u (Nat.shiftRight u d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let u4 := Nat.lor (Nat.land u2 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight u2 d2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight t2 d2))) (Nat.land u2 (Nat.shiftRight u2 d2))
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let u8 := Nat.lor (Nat.land u4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight u4 d4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight t4 d4))) (Nat.land u4 (Nat.shiftRight u4 d4))
  let u16 := Nat.lor (Nat.land u8 (Nat.shiftRight b8 d8)) (Nat.land b8 (Nat.shiftRight u8 d8))
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (Nat.shiftRight b8 d8)) (Nat.land b8 (Nat.shiftRight t8 d8))) (Nat.land u8 (Nat.shiftRight u8 d8))
  let r := Nat.lor (Nat.land t16 (Nat.shiftRight b d16)) (Nat.land u16 (Nat.shiftRight u d16))
  let m1 := Nat.lor r (Nat.shiftLeft r d)
  let m2 := Nat.lor m1 (Nat.shiftLeft m1 d2)
  let m4 := Nat.lor m2 (Nat.shiftLeft m2 d4)
  let m8 := Nat.lor m4 (Nat.shiftLeft m4 d8)
  Nat.land u (Nat.lor m8 (Nat.shiftLeft r d16))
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
def force3Fast (d r : Nat) : Nat :=
  let r1 := Nat.shiftRight r d
  let r2 := Nat.shiftRight r (2 * d)
  Nat.lor (Nat.lor (Nat.land r1 r2) (Nat.shiftLeft (Nat.land r r2) d))
    (Nat.shiftLeft (Nat.land r r1) (2 * d))

lemma force3Fast_to_force3 {N g j x d r : Nat}
    (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hd : 2 * d ≤ 281)
    (hr : Masked N g r) (h : AtBit j (force3Fast d r) x) :
    AtBit j (force3 (tiles g (low N)) d r) x := by
  let M := tiles g (low N)
  have hMask (y : Nat) (hy : y < N) : AtBit j M y :=
    (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
  have start (k : Nat) (hk : k ≤ 281) (hle : k ≤ 560 * j + x)
      (hbit : Bit r (560 * j + x - k)) : k ≤ x := by
    by_contra! h
    cases j with
    | zero => simp at hle; omega
    | succ j' =>
      have heq : 560 * (j'+1) + x - k = 560*j' + (560 + x - k) := by omega
      rw [heq] at hbit
      exact hr j' (560 + x - k) (by omega) (by omega) (by omega) hbit
  change Bit (force3Fast d r) (560 * j + x) at h
  change Bit (force3 M d r) (560 * j + x)
  simp only [force3Fast, force3] at h ⊢
  apply bit_or.mpr
  rcases bit_or.mp h with h | h
  · left
    apply bit_or.mpr
    rcases bit_or.mp h with h | h
    · apply Or.inl
      obtain ⟨h1, h2⟩ := bit_and.mp h
      exact bit_and.mpr ⟨bit_and.mpr ⟨h1, hMask x hx⟩, bit_and.mpr ⟨h2, hMask x hx⟩⟩
    · apply Or.inr
      obtain ⟨hk, hs⟩ := bit_up.mp h
      obtain ⟨ht, hf⟩ := bit_and.mp hs
      have hd' := start d (by omega) hk ht
      have hm : Bit M (560 * j + x - d) := by
        rw [show 560*j + x - d = 560*j + (x-d) by omega]
        exact hMask (x-d) (by omega)
      exact bit_and.mpr ⟨bit_up.mpr ⟨hk, bit_and.mpr ⟨ht, bit_and.mpr ⟨hf, hm⟩⟩⟩, hMask x hx⟩
  · right
    obtain ⟨hk, hs⟩ := bit_up.mp h
    obtain ⟨ht, hf⟩ := bit_and.mp hs
    have hd' := start (2*d) hd hk ht
    have hm : Bit M (560 * j + x - 2*d) := by
      rw [show 560*j + x - 2*d = 560*j + (x-2*d) by omega]
      exact hMask (x-2*d) (by omega)
    exact bit_and.mpr ⟨bit_up.mpr ⟨hk, bit_and.mpr ⟨ht, bit_and.mpr ⟨hf, hm⟩⟩⟩, hMask x hx⟩

lemma force3Fast_sound {N g j d r : Nat} (hN : N ≤ 279) {c : Nat → Bool}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3Fast d r) :=
  fun x hx h => force3_sound hN hj hn hd hd' hmr fr x hx
    (force3Fast_to_force3 hN hj hx hd' hmr h)

def within (M a : Nat) : Prop := Nat.land a M = a

lemma within_left {M a : Nat} (ha : within M a) (b : Nat) :
    within M (Nat.land a b) := by
  unfold within at *
  calc
    (a &&& b) &&& M = (a &&& M) &&& b := by ac_rfl
    _ = a &&& b := by rw [show a &&& M = a from ha]

lemma within_mask (M a : Nat) : within M (Nat.land a M) := by
  change (a &&& M) &&& M = a &&& M
  rw [Nat.land_assoc]
  change Nat.land a (Nat.land M M) = Nat.land a M
  have h : Nat.land M M = M := by
    apply Nat.eq_of_testBit_eq
    intro i
    change (M &&& M).testBit i = M.testBit i
    rw [Nat.testBit_land, Bool.and_self]
  rw [h]

lemma within_union {M a b : Nat} (ha : within M a) (hb : within M b) :
    within M (Nat.lor a b) := by
  unfold within at *
  change (a ||| b) &&& M = (a ||| b)
  rw [Nat.and_or_distrib_right, show a &&& M = a from ha, show b &&& M = b from hb]

lemma stripRight {M a : Nat} (ha : within M a) (k b : Nat) :
    Nat.land a (shR1 M k b) = Nat.land a (Nat.shiftRight b k) := by
  change a &&& ((b >>> k) &&& M) = a &&& (b >>> k)
  calc
    _ = (a &&& M) &&& (b >>> k) := by ac_rfl
    _ = _ := by rw [show a &&& M = a from ha]

def forceBlueFast (M d b : Nat) : Nat :=
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 (2*d))
  let b8 := Nat.land b4 (Nat.shiftRight b4 (4*d))
  let b16 := Nat.land b8 (Nat.shiftRight b8 (8*d))
  let st17 := shR1 M (16*d) M
  let f1 := shL1 M (16*d) (Nat.land st17 b16)
  let st16 := Nat.land st17 (Nat.shiftRight b (16*d))
  let st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 (8*d))) (shL1 M (8*d) (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 (4*d))) (shL1 M (4*d) (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 (2*d))) (shL1 M (2*d) (Nat.land st4 b2))
  Nat.lor f1 (Nat.lor (Nat.land st2 (Nat.shiftRight b d)) (shL1 M d (Nat.land st2 b)))

lemma forceBlueFast_eq {M d b : Nat} (hb : within M b) :
    force15 M d b = forceBlueFast M d b := by
  unfold force15 forceBlueFast
  dsimp only
  simp only [stripRight hb]
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 (2*d))
  let b8 := Nat.land b4 (Nat.shiftRight b4 (4*d))
  let st17 := shR1 M (16*d) M
  let st16 := Nat.land st17 (Nat.shiftRight b (16*d))
  let st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 (8*d))) (shL1 M (8*d) (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 (4*d))) (shL1 M (4*d) (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 (2*d))) (shL1 M (2*d) (Nat.land st4 b2))
  have hb2 : within M b2 := within_left hb _
  have hb4 : within M b4 := within_left hb2 _
  have hb8 : within M b8 := within_left hb4 _
  have hs17 : within M st17 := within_mask _ _
  have hs16 : within M st16 := within_left hs17 _
  have hs8 : within M st8 := within_union (within_left hs16 _) (within_mask _ _)
  have hs4 : within M st4 := within_union (within_left hs8 _) (within_mask _ _)
  have hs2 : within M st2 := within_union (within_left hs4 _) (within_mask _ _)
  dsimp only [b2, b4, b8, st17, st16, st8, st4, st2] at hb2 hb4 hb8 hs17 hs16 hs8 hs4 hs2
  simp only [stripRight hb2, stripRight hb4, stripRight hb8, stripRight hs17,
    stripRight hs16, stripRight hs8, stripRight hs4, stripRight hs2]

lemma forceBlueFast_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17)
    (hmb : Masked N g b) (fb : Fact N c false j b) (hwide : within (tiles g (low N)) b) :
    Fact N c true j (forceBlueFast (tiles g (low N)) d b) := by
  rw [← forceBlueFast_eq hwide]
  exact force15_sound hN hj hn hd hd' hmb fb

def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3Fast d s.1) 139 s.2) M
  let r := Nat.land (gatherAcc (fun d => forceBlueFast M d b) 17 s.1) M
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
  let b := Nat.land (gatherAcc (fun d => force3Fast d s.1) 139 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 139 s.2
    (fun d hd1 hd108 => force3Fast_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => forceBlueFast M d b) 17 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 17 s.1
    (fun d hd1 hd15 => forceBlueFast_sound hN hj hn hd1 hd15 hmb' fb' (within_mask _ _)) fr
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


def surviving (active : Nat) (s : Nat × Nat) : Nat :=
  active &&& (active ^^^ diffuse 9 (s.1 &&& s.2))

lemma surviving_bit {N g active j : Nat} {c : Nat → Bool} {s : Nat × Nat}
    (hj : j < 2 ^ g) (ha : Bit active (560 * j)) (hs : StateOk N g j c s) :
    Bit (surviving active s) (560 * j) := by
  have hn : ¬ Bit (diffuse 9 (s.1 &&& s.2)) (560 * j) := by
    intro h
    obtain ⟨x, hx, hpair⟩ := (diffuse_bit 9 _ _).mp h
    obtain ⟨hr, hb⟩ := bit_and.mp hpair
    have hvalid : x < N := by
      by_contra! hlarge
      exact hs.2.2.1 j x hj hlarge (by omega) hr
    exact Bool.false_ne_true ((hs.2.1 x hvalid hb).symm.trans (hs.1 x hvalid hr))
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  have hnot : (diffuse 9 (s.1 &&& s.2)).testBit (560 * j) = false :=
    Bool.eq_false_iff.mpr hn
  change (Nat.xor active (diffuse 9 (s.1 &&& s.2))).testBit (560 * j) = true
  simp only [testBit_xor', show active.testBit (560 * j) = true from ha, hnot]
  decide

def prune (alive : Nat) (s : Nat × Nat) : Nat × Nat :=
  let span := Nat.sub (Nat.shiftLeft alive 279) alive
  (s.1 &&& span, s.2 &&& span)

lemma prune_sound {N g alive j : Nat} (hN : N ≤ 279) {c : Nat → Bool} {s : Nat × Nat}
    (ha : Bit alive (560 * j)) (hs : StateOk N g j c s) :
    StateOk N g j c (prune alive s) := by
  obtain ⟨hr, hb, hmr, hmb, hrl, hbl⟩ := hs
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_left hmr, masked_and_left hmb,
    lt_of_le_of_lt Nat.and_le_left hrl, lt_of_le_of_lt Nat.and_le_left hbl⟩

def runLive (N g : Nat) : Nat → Nat → (Nat × Nat) → Nat × (Nat × Nat)
  | 0, active, s =>
    let alive := surviving active s
    (alive, prune alive s)
  | k + 1, active, s =>
    let alive := surviving active s
    if alive == 0 then (0, (0, 0))
    else runLive N g k alive (step (tiles g (low N)) (prune alive s))

lemma runLive_sound {N g j : Nat} (hN : N ≤ 279) {c : Nat → Bool} (hn : ¬ Goal N c)
    (hj : j < 2 ^ g) :
    ∀ (r active : Nat) (s : Nat × Nat),
      Bit active (560 * j) → StateOk N g j c s →
      Bit (runLive N g r active s).1 (560 * j) ∧ StateOk N g j c (runLive N g r active s).2 := by
  intro r
  induction r with
  | zero =>
    intro active s ha hs
    exact ⟨surviving_bit hj ha hs, prune_sound hN (surviving_bit hj ha hs) hs⟩
  | succ k ih =>
    intro active s ha hs
    have ha' := surviving_bit hj ha hs
    have hnonzero : surviving active s ≠ 0 := by
      intro hz
      simp [Bit, hz] at ha'
    unfold runLive
    simp [hnonzero]
    exact ih _ _ ha' (step_sound hN hj hn (prune_sound hN ha' hs))

def finishLive (N : Nat) : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | r :: rs, g, active, s =>
    let out := runLive N g r active s
    if out.1 == 0 then true
    else
      let M := tiles g (low N)
      let next := Nat.lor out.1 (Nat.shiftLeft out.1 (Nat.shiftLeft 560 g))
      finishLive N rs (g + 1) next (splitLanes g M out.2)

lemma finishLive_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} (hn : ¬ Goal N c) :
    ∀ (rounds : List Nat) (g active : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → Bit active (560 * j) → StateOk N g j c s →
      finishLive N rounds g active s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g active s j hj ha hs hc
    cases hc
  | cons r rs ih =>
    intro g active s j hj ha hs hc
    let out := runLive N g r active s
    obtain ⟨ha', hstate⟩ := runLive_sound hN hn hj r active s ha hs
    change (if out.1 == 0 then true else _) = true at hc
    split at hc
    · rename_i hclosed
      have hz : out.1 = 0 := by simpa using hclosed
      change Bit out.1 (560 * j) at ha'
      simp [Bit, hz] at ha'
    · obtain ⟨hr, hb, hmr, hmb, hlr, hlb⟩ := hstate
      obtain ⟨j', hj'_eq, hj', hs'⟩ :=
        splitLanes_sound hN hj ⟨hr, hb, hmr, hmb, hlr, hlb⟩ hmr hmb hlr hlb
      refine ih _ _ _ j' hj' ?_ hs' hc
      rw [tiles_shift_eq]
      exact active_step hj'_eq ha'

def rejectLive (N g height code : Nat) (rounds : List Nat) (s : Nat × Nat) : Bool :=
  let z := collect (height + 1) code s
  let M := tiles g (low N)
  if Nat.ble z.size (Nat.shiftLeft 1 g) then
    finishLive N rounds g (Nat.land (tiles g 1) (low (560 * z.size)))
      (Nat.land z.red M, Nat.land z.blue M)
  else false

lemma rejectLive_sound {N g height code : Nat} {rounds : List Nat} {s : Nat × Nat}
    (hN : N ≤ 279) (hcheck : rejectLive N g height code rounds s = true) : ClosedState N s := by
  intro c hn fr fb
  let z := collect (height + 1) code s
  let M := tiles g (low N)
  change (if Nat.ble z.size (Nat.shiftLeft 1 g) then _ else false) = true at hcheck
  split at hcheck
  · rename_i hsize
    have hcap : z.size ≤ 2 ^ g := by
      simpa [Nat.shiftLeft_eq] using Nat.ble_eq.mp hsize
    obtain ⟨_, j, hj, hr, hb⟩ := collect_cover hN (height + 1) code s fr fb
    have hjg : j < 2 ^ g := lt_of_lt_of_le hj hcap
    have hbound : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
    apply finishLive_sound hN hn rounds g _ _ j hjg _ _ hcheck
    · apply bit_and.mpr
      refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hjg (by decide : 0 < 560)).mpr
        (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
      omega
    · exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M hN, masked_and_M hN,
        land_lt_of_lt hbound, land_lt_of_lt hbound⟩
  · cases hcheck

lemma ke (g h code : Nat) {s : Nat × Nat}
    (hc : rejectLive 279 g h code [3, 2, 2, 5] s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectLive_sound (by decide) hc


lemma not_goal {c : Nat → Bool}
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal 279 c := by
  rintro ⟨b, a, d, hd, hbd, hap⟩
  refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
  cases b <;> simp at ht <;> omega




private theorem factMask {c : Nat → Bool} {b : Bool} {m : Nat}
    (h : ∀ x < 279, m.testBit x = true → c x = b) :
    Fact 279 c b 0 m := by
  intro x hx hbit
  exact h x hx (by simpa [AtBit, Bit] using hbit)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube0_ : ClosedState 279 (0x30009900000000000000000000000000000000, 0x84e002601404000000000000000000000000000) :=
(br 154
(br 112
(br 169
(br 174
(br 106
(ke 0 0 0x0)
(br 100
(ke 4 5 0xd694217f2dac097328c618ab5e4ad)
(ke 5 9 0x18ab98950c72f21793421f53912a5e861b0633cbc9462dc5e8c597334cad0a31a9594b9983314a1)))
(br 182
(ke 4 3 0x266604d5354bd5bc35557)
(br 188
(br 126
(ke 5 8 0xb71731265e8ab2b4d318e36c16f0fcb99ab284499861b65bc9b)
(br 86
(ke 5 6 0x16f0c0a66156b7b5a1522ac8b17a152499a61ee5a859cb528d8d)
(ke 4 7 0xfab1a59d8d2d53910a5e8c68bd2742f4d5)))
(br 172
(ke 5 6 0x284b397355cc3284c0b222de6495a3222de1429cb1a604bd)
(br 194
(ke 5 7 0x27615a1427eae6a296f2ce5ccfd1672b46c4dc97a9c8618509912f581)
(ke 5 8 0x2fe55cc0b520bd254b51aa6c4c1b9ac68fd2ae508bd2de634d88d564565))))))
(br 162
(br 179
(br 199
(ke 4 5 0x5cc5095a2d4a30d534ccf)
(br 109
(ke 5 5 0x2e65f8be98a2f25759164565322b2af27e9423265cca5)
(br 97
(ke 5 8 0x15a33a33a2bcad6ac62afabb85e4c89fa2ee569421735dcb519705aa722b4ae9265bd9b)
(ke 4 4 0x2bcb518a18a5185cca32b4cf))))
(br 171
(ke 5 10 0x23d7d0478ad30d91191173336cc995342ae98d3225694232230cb515d2da5ccc5)
(br 172
(ke 5 6 0xbf9772dec896f34c5186f8a330ca12b40f2618cb0519422fe644c32b49d)
(ke 5 7 0x7e86daba1465faba5b4c8aee16518a6d8b2aee63d6f15d17336d6b))))
(br 174
(br 106
(ke 2 1 0x4a9a5)
(br 157
(br 185
(ke 5 10 0x1c11b65dccb17a3145b8db0a117934ace9860f630cc928c15a61ca312a2ee6297e19d2b4cf)
(br 98
(ke 3 3 0x1830ee33ccbaee60ca3)
(ke 5 7 0x619775e47e8a302eaf2508bc9925e8678678c95e419e30ebcaee5185e4a35f4ad)))
(ke 5 7 0x34cf766c6195f2ee6486dafa1b633a352b5986b385cdcd1926941ec37c9f08b30c558c92b559)))
(br 178
(ke 5 7 0xc78c7ade214bd0931b6284bd16a518588cf34c6445a8bd16b59cc355c37d5f)
(br 171
(br 182
(ke 5 6 0xdb13e17abb85e96730c30c5198a1a630cd516716730cb5)
(br 200
(ke 5 7 0x664a11732eeea95a192186de9d52f59d0a36ecb78df13a64d9d0c33558d)
(ke 5 7 0xdb2e630cdc97f2e60bd30c2f5732859d56433630d9d19b5f567)))
(ke 5 9 0x2be5ccbd08539a615d533c6d17f63442b3a12231d9d30a5fcb39465e85cd8533a4e9429c8d5))))))
(br 117
(br 94
(br 100
(br 186
(br 169
(ke 5 7 0x4d87d2144bb5e13e2dd8b0a30971364298a32625cb796609710ad48598c528d5d)
(ke 4 4 0x32298abe10acd9b65dd57))
(br 169
(ke 4 6 0x995b42b2bc88512ae2b02ae8c11813225e56f)
(br 174
(ke 5 7 0x66c6a4acaca5dc2caab973124bd9774ec24c36c8557d9d05fa7656499)
(ke 4 6 0x10a62d6536cbb8ab8b75bc4f55f))))
(br 169
(ke 4 5 0xc55e4438b305caf26d8b5)
(ke 5 8 0x1771b69d86744c5752ba4e4db57c21cbe936c890e3365f49d36cc786d966ab84e8b31b65e559)))
(br 100
(br 171
(br 78
(ke 0 0 0x0)
(br 174
(ke 3 2 0x16528cc35cd75)
(ke 5 6 0xc35d45f442a7ab297116f2be316a9aea5a9325998267454c6290a05aaa662aea2356d)))
(br 172
(ke 0 0 0x0)
(br 175
(ke 3 4 0x13d1654f4b55d454d5d)
(ke 5 7 0xc39730bd91a306bb860d870b75cd875d5535745756f0a318f18a61c5d55d54d65))))
(ke 5 9 0xb78272beaba5bcc32be0c32baba98b2ca6d9735f44685ccdb2c55705d4d3b726d95d54cc5)))
(br 119
(br 109
(br 98
(ke 5 7 0x2be1454ecafaca18634cb98a355d572e66e45e851862d87574a10bd0df574c90c927553)
(br 78
(ke 5 6 0x55c4f44e5595b48f5f46485cd59285572f417924cbd1425cd53)
(br 94
(br 171
(ke 3 3 0x9d9422a6648a3)
(br 169
(ke 5 5 0x970d324c6c57f17924ca10933258732269b02508c30a15e56f)
(ke 4 6 0x17f0d366cc1ab2b796b0219821865d89e8b134d5f)))
(br 88
(ke 4 4 0x157604af93623d571575bcc9)
(ke 5 8 0x3044f55f0bab021f4ab16f2145bcc13245baa613e18264aae192326ab8648c354ca5)))))
(br 100
(br 105
(br 171
(ke 4 6 0xb78a712a568a12b55d17a31460426d5321493)
(ke 5 6 0xbaabe2beae9365591e162508c53223dd812e65684a89b2eeba95d08f5bc872f553))
(ke 5 7 0x2ed774ed812de2f461855aeaa9865aba569810bd5bcbaab20f66f98626ca986593e24d57))
(br 111
(ke 5 6 0x1532ae6286285caae4e854cab9725289d8cb2b4284c1)
(br 101
(ke 0 0 0x0)
(br 104
(ke 4 6 0xad4ec0ca5695e2fc9113a272578a99462ecbd)
(ke 5 7 0x509571572ba6283148d2c4314ad182187314bc9775bd530bcaea5649eabe55cbd))))))
(br 123
(br 106
(br 169
(ke 4 5 0xbd5d4ab853ade30eae834c9313b2acad)
(br 162
(ke 5 7 0x16b2de15eae8b58cb59d132de34cbb8c8aceb28b59592ba9d957)
(ke 4 5 0x1931b6ab8bdaf2d297689b169d89d9833255d)))
(br 94
(br 169
(ke 5 8 0xca2ded998127662d89187574a1062d7525c61d5d32421cb3)
(ke 5 5 0xb359ccdaceae96b08719259ab2b790e34c26ca31a64d89d94650821ca12cd57))
(ke 5 5 0xb596f594648c164c698b355ca12ce62c605791570a15d42cd5d32553)))
(br 111
(br 106
(br 157
(ke 4 6 0x5e48991a55d65322bf9570792cd591595ec57d5d)
(ke 5 6 0x16b0b354c9d16627c14e439a613e6e41664eb226daae2d654c8d51414e698b355c5aca995757485))
(br 98
(br 171
(br 97
(ke 4 6 0x4e9751e432d6d36d7d04e996b388d0baaba59ca1)
(ke 5 7 0x16221ccf2a63c89d2ba0b35fd7d0b365cdb05190e33d67))
(ke 5 8 0x36c61ace4ec6dafe2d6b396f1673723265bd7d33d65514af85e4aeb0215d306bc97f4ec5fc6496d59553))
(br 100
(br 86
(ke 5 6 0x13eab8ab1592ba32cc30d32ae3f9462ae618c7956a98ac8bc9835753b)
(ke 5 7 0x13a322b5986ab86995715719661abe19155c4b95d186c09b328553061aae28d3b))
(br 97
(ke 5 8 0x29460d3b0a123415c4e9962ce2b20ac8d6508d25ed3d16219eb397555c22ccb304ad)
(ke 5 7 0x6cccb2be11a11a68ab257427c558bc95f4ed530a355ccf)))))
(br 100
(br 171
(br 78
(ke 0 0 0x0)
(br 105
(ke 3 2 0x2cc5893624ca1)
(ke 5 10 0x30ccb66cb285989b54c66d7d09b5c42855f1532e24f8a98c0aba2e6b88b9b22548b298118126cc1)))
(ke 5 8 0x60c1a725d7330e9d84b865587574ae9425e55d26cbf96760407326c61b02b7aa627a2ba54c54d752855f))
(br 106
(ke 5 9 0x2ce2cd65196b796b16f2caa9a8a57c6e45c4b3097021c7925cb313ac8aae0792cd5d)
(br 88
(ke 4 5 0x509664789d3055728a17530a1665e5912f553)
(br 169
(br 80
(br 84
(ke 3 4 0x634bd5e4c095d)
(ke 5 8 0x5d42cec2a725bc59aea2dec28d9af22549718b57419324d7509b186b79823661670c35bd81304c7))
(ke 2 2 0x17926cbd))
(br 175
(ke 3 3 0x2ae2ae21d5730cbd)
(br 171
(ke 5 5 0x30259465d6b2842944eafa13a1865984997f21c274224b35f4bd)
(ke 4 6 0xa1196b38b2ae6176b58509655bc5ccbd))))))))))))
(br 126
(br 112
(br 162
(br 95
(br 109
(ke 5 5 0x6d173294c799528242952614d312a32a21573173294a1)
(ke 4 5 0x28d772d6498a32ac4992a2a424d6b30c28d2f))
(br 101
(br 109
(ke 5 6 0x2ba58ac64eb0a59463cb2af21852c430ca959c284a5)
(ke 5 5 0xbb9792fe548bbaf2c88548b128420430c30cb15ad67))
(br 97
(br 83
(ke 2 1 0xb192f)
(br 80
(ke 5 8 0x1624bc6d985614b99571b9255951c530ac884a96f5a42765ccdb57464565)
(ke 5 6 0x2549d1520d656a7617721c58a3e2ce5745195e16225493)))
(ke 5 6 0x254db574952ca50aa65ac8512a6d84a96e588d50ce94216259d1f0a9aa6594db0935aca15ccc7))))
(br 169
(br 77
(ke 5 5 0x2ba1866f9396b5655a46195d272c285bc28cdb5952f)
(ke 5 9 0x664c899514a2545a98d15a5b41beb495d1cd0bd6e41266196a9c82853925585))
(br 160
(br 174
(ke 5 6 0x5a4bd0db4ec951a93524284294260d9d59415e32d6b0f72dcd5)
(br 178
(ke 5 6 0x2d26bccc9b6c596719d2844e43696f30c2c6c589c94259cbd)
(ke 5 7 0x5b59d32a754a534a0bd3556d16d655632be27632d61)))
(br 159
(br 109
(br 174
(ke 4 3 0x1570f650ae65f8bd18732565)
(ke 5 7 0x17ab4ab624cc70e6639422e658ccd0bd2ce51aca3265cd610cb17a2fd6d))
(ke 5 8 0x31c9989b0f717e498b284ed5d2ca5b94626660caf33e58d6b066aca28d3b16357ccb))
(br 157
(br 174
(ke 5 7 0x1922b45e8648952841b6614b49426192ad28ce8bd19219a60ca159432cd5)
(ke 4 7 0x32d855a4b085099a6d8a30a337c618c895732d65))
(ke 5 7 0x24c36c30d6566cbb85596531c69aee34a2ba508d2aca6dab60509b6b28d31862d55f))))))
(br 109
(br 94
(br 160
(br 178
(br 177
(ke 4 6 0x6188534c638b69461872ccb68c564c6a55d)
(ke 5 7 0x18a6746a5671932ba4b9392baceab627e5d5910b315f34c51b1627e5bd6d))
(br 186
(ke 5 9 0x62c10e488c758c6ac16269abe18ea9ade28c54d9157c57d6d0c35fc57d6f15359c971912ec57d5d)
(br 174
(ke 5 7 0x1a50c565c6a86ab1660d672e257cda85a495112d28448b33559d)
(ke 5 11 0x14664cd2a725bc6aada1393155f2a62da18b5b4c4971694314b6952b186297d5a41462a4b7ac657d8d))))
(br 159
(br 180
(ke 4 4 0x2b6c195d2caae95b5cc69563)
(br 174
(ke 4 5 0xc517f624c50b1b52b2942187594c9)
(ke 5 10 0xc50a135630664ca1184932e62ccbf89d94631a694c98a358d6515b0c95b464d6519358d85)))
(br 157
(br 174
(ke 5 7 0x5f4152be98a619531a959454cb2b0a508d2ad22cc614c9)
(ke 5 8 0x302325652b630e18aad86058f191254a109717662ab6c28c2abeb4831625d9118a322ce8b359557))
(ke 5 9 0xa1284ad9a559434a32ada31e36664d655f45b4b2abe18b2855d18b0bc942b295d54d39))))
(br 106
(br 101
(br 174
(ke 3 4 0x9f67c9d8892ac224b3)
(br 157
(ke 4 5 0x15b1225944b85cc9d12ea2971)
(ke 5 8 0xb8ac63984e9265bc7951427ccd09d0b4a8ac290a2c6322a29220528e663891504584a09712ae51497)))
(br 89
(br 157
(ke 5 7 0x30aa99712fea9973514595570c293a3346fac619a32e4b8cb9262ed5d)
(ke 5 8 0x126a295d2a62ba0c792e3ca8aab8b18da66458c931a5322b895d514ab825c934fd65))
(br 98
(br 157
(ke 5 9 0x2e6b495325caf8b4a7e585852ae58c2d2bf9711712d2b9854c97615450b99762dd5d)
(ke 5 9 0x14516919d7b571183575412ae12658d3f59459553024c734fc2d63983989369c5a56551573))
(ke 5 6 0x2bac887307924c10a4ead2a2b3abc9265b459c58c9350458d3f5942d6a28b1b1e27d57))))
(br 98
(br 157
(br 194
(br 174
(ke 4 6 0x2be30cb49892a62d2b297d)
(ke 5 9 0x1651465cc5cd2f5a4625632722c65a56556c0e632d635141be508b9a8a35664cc3ad21656d4c098958d53))
(br 162
(ke 5 8 0x31ea098731659461cc5ad217d58cb2afe2a65fc5fdc135265d7115318f5a4b88285ad59573)
(br 174
(ke 5 7 0xb98b2b0e61cafb7ec586259f30ead8b59732ec62c61c4bab6c1897282ca85ccc328cc48c1aca27d97)
(ke 5 8 0x2caad9570736957f2cab198115715b58d710505632aebe8abae26b56117317f6b455d7d17d56d69))))
(br 160
(br 178
(ke 5 9 0x5c4c1b8e10ed98d69360da5c4c315b061aced9b321425c4ccb1618b6b4b68b6ae2b1859c5d0d22655d)
(br 101
(ke 5 7 0x3cafa136b68b2b6adaca9611452c6be95212228d750f24b8a92de136b18a290ab881a4451836555d)
(ke 2 1 0x1ad27d75)))
(br 156
(br 60
(ke 4 6 0x54d855142e6a9aba372b28b2ada15d55d7d)
(br 50
(ke 4 7 0x5cca5285852da142ae8c2aca2ae5757d)
(br 210
(ke 2 1 0x15d5955b)
(ke 5 10 0x15305d6157956caf97d0a2942b982857357432aae854afaab8574c289b2856515306faa6b295f17d55db9))))
(br 159
(br 180
(ke 4 5 0xcb69432d730a334ab285c5653345cd5d)
(ke 5 6 0x4f992ca9855cd5d654a10cb0735cd7f18f0c18e6b994625c669426ac35a614a15fc58c58ca128d65))
(br 162
(br 101
(ke 5 7 0x50aca58c498d22944f8488ab9261522843c92e6185f4a92d2284b1)
(br 171
(ke 4 5 0x27cae94209f5e5b91bf186126cdafa19928565)
(br 178
(ke 5 8 0xcc8a11792ce5bca16e4be8d6ad2368285672d2ae971)
(br 199
(ke 5 9 0x1a709b2c4b39465ccb184d88769ca115b2e649824c972e6a989f)
(ke 5 6 0xa98e654db3336126b5858d7117f5ac5e55369c4bd7d)))))
(ke 0 0 0x0))))))
(br 102
(br 157
(br 178
(ke 5 9 0xc588f20cb158c618a9b1656c9b0b10853259d0204554f4ae8ccb3a508b31b50b1b0e9e816599674a5)
(ke 5 7 0x64952ca9a5605632d22aebe85085092a3060a1204956955d))
(br 159
(br 178
(ke 5 6 0x8571cd98cb1931664d82dc9b14611e294b358cca9b32c6cc8b1902574a1)
(ke 4 5 0x294599732146582555d28595))
(br 158
(br 178
(ke 5 6 0x15d1122c6295991960b4881214c92cc0a31692045516440889081154a5664a1)
(ke 5 6 0x2c6c78af9960a5255812ea50b2a31e1922c650b2a182294618b15d557))
(ke 5 11 0x5196226b3221432942162beaca2540a16656529539))))
(br 100
(br 82
(br 158
(ke 5 9 0xa9b4e4fd995945096761430ad3aca04d942d3ade56c58d57604674c0ac21963666146155f69d75)
(ke 5 6 0x4ec23c59ccb2eaa08ca61c518ce9ed5c456d8515754d65))
(br 186
(ke 2 2 0x754f4a1)
(br 194
(br 66
(br 157
(ke 5 7 0x169162ad95f2c21872beb4aca0b32c5630b31a754d5d)
(ke 5 5 0x2bab2865abe4fad25896328d654fc2be9ea5e1652ba4d9661362859560553))
(ke 0 0 0x0))
(br 178
(br 80
(ke 4 5 0xae8aac3953604bcaba0e636a7aea90a2f264475)
(br 62
(ke 4 6 0xa99564b90a31c37cb10b3304574bb)
(ke 5 8 0x136136588cb0b1136b19570a34fca989eaba5984389f8a326c21cbb23c2ccb99632fc85)))
(ke 5 7 0x1346b56d4fc58cae8cea76a08b193f2c654ac22a6b789d9571a16055d1575b53d)))))
(br 162
(br 84
(ke 3 2 0x6517432d7d)
(br 93
(ke 2 2 0x56c9d965)
(br 80
(ke 4 5 0x2a64face9784baa6595930a57046d35a2556f)
(ke 5 7 0xc312ab497d34a24c659655a412eb48ca2ae56d7d64c5c45c4cb17155d6f))))
(br 157
(ke 4 5 0x62c5d5a4584a56141d41af6056329565)
(ke 5 6 0xa5142c28658ba9429e89f850ab6b282953d12a5d55718118559553))))))))
(br 119
(br 100
(br 105
(ke 5 8 0x9e96b59423d3d13d57cab16b2be61861aae31e2ca9eaa62da50533)
(ke 5 8 0x9e89b1cca98a093b2ac4f4cb26624c5045953b08f4f4c3))
(br 111
(ke 5 5 0x28a3343356b0cb0cd284a557d455aca98c1a7655cc5)
(ke 5 7 0x4a9262f2ab97212655c51424d535d4c5043965504bd0b2a722ae9e8b49572ba9d99a1025e4cb)))
(br 105
(ke 4 5 0x23e102508ba9653245ac932d6a28df0df54cd5)
(br 111
(br 106
(ke 3 2 0x619869daa64ecb3)
(br 100
(br 157
(ke 5 6 0x9e94630d6330627d8518ab485089f59418728c4fb0630261427c854f55d)
(ke 5 7 0xb298615f27d8313e4098628d6530d75204b189f32d412ae0a14f42ea5096530c4f4ba9652ad53))
(br 98
(br 181
(ke 4 6 0x15722c55c8751411665a8219a9d89f)
(ke 5 6 0xa154ca52ea8f8a551460c3066594aa08294b2b069d8af825d834ed7d))
(ke 5 7 0x172be89d8b299a4089d8cd614b12845151f54c32c0ae204cd2855f294142a28c89834ed6b))))
(br 169
(ke 1 0 0x95)
(ke 5 8 0x1732829993b2aca295714125e4ec8313b22c2ec2ec4ec5dad6ae95724c2bab58ae8b5a8a5b84595d4eccb)))))))
(br 158
(br 90
(ke 5 8 0x58c698c104daca17aaf95326d7518130455c2eab6aa65982da549661862cd7b15715ec595f584c9)
(br 94
(br 117
(br 100
(br 96
(ke 4 5 0x6510ab28950a129427d75)
(br 206
(ke 5 7 0x8515f2b2574950afad256c254afabac297b34a57d690da10aaeaca2be57575)
(br 89
(ke 5 9 0x57449081282126bbac65bcb72ae4bc9d86156d54c85)
(ke 4 5 0x852ea4298b1f457cb2842842abebaa6212e2eca1))))
(br 101
(ke 1 0 0xa1)
(br 80
(br 109
(br 84
(ke 1 0 0x181)
(br 105
(ke 4 4 0x3025749c8305655bc57d75)
(ke 5 7 0x1766055d2ae16521d5307f57cc485534ab282495f5d49726cb1997312ae95911357c14a5958954cb7)))
(ke 1 0 0x93))
(br 109
(br 89
(ke 3 3 0x2de42aeab196f59541)
(br 152
(ke 4 6 0x1570970caaf8c157d752ba4d8bf5945a495)
(ke 5 8 0x2825b8409891a64d85d4a325c55cbf05c84b95d26d7512a15f694b1a820c16246515362c9b5947d)))
(ke 2 1 0xa996f)))))
(br 123
(br 105
(ke 5 8 0x2ca2ccc5aa6c78a1594c58ae63c5957526d570d9aa663d671410955d4614508aeaeaa9ac66d977)
(br 109
(br 89
(ke 4 4 0xb18b19364b9592ba54cb7)
(ke 5 9 0x594a32dc304505752845d56d58c2eac4aae054ac647854942498b6ace0ba9425958918b5b553))
(ke 0 0 0x0)))
(br 109
(br 152
(ke 5 6 0xbf95d60c4989d30c30d835bc30cbb57c31eb297509d30d57)
(ke 5 8 0x20ca984ec931463259d1653666993b146ad85d90a6197627454926af8c0aa617634cc99535bc8f))
(ke 5 7 0x18261861aea0856755b23c6185bc870b292610e6191eaf86bc8754cd3))))
(br 123
(ke 5 6 0x19655c5b5530cb2baba8699752842042ccc914234a429a62dd5d594db)
(br 111
(br 97
(ke 5 6 0xaf89c89b57ca52845ed3b0b79362a4cb05094a57575)
(br 178
(br 109
(ke 5 5 0x22569304b1112cc8609212943042a93957d992843255d)
(ke 4 5 0x699622cca111a215591992be5286649b1a628cc9))
(ke 5 5 0x57c19250aa61b62c4648ef65553214b332d5f0a936c5ed3b15f54ca5)))
(br 178
(ke 5 7 0xa996e0ea608909622625183294a19d484439862c20da608d32a6214c9)
(ke 5 6 0xb12c4cb13e0c960d3b16e2ea2949daa627614a2ea57aae32cc3))))))
(br 162
(br 98
(br 119
(br 169
(ke 4 5 0xb9969574db1755b45d4c3)
(br 109
(ke 5 5 0x13b30d572da5bdad2dab289d13b17d5ccb585096b5955d)
(ke 5 8 0x5cd6b0b697555d5715a5d4b9ad60bb2eab597d594c30bf4ec384b7)))
(br 117
(br 109
(br 182
(ke 4 4 0x18661a3e272ab842899594274e1)
(br 178
(ke 4 4 0x305970528fa68941264708cd9a52855d)
(ke 5 8 0x5a45ccceb0a49936cd95b15b4ec2c4abae65a45cc9dac6be8675a50c365d5d)))
(ke 4 6 0x25e4849312f5f45f57530c2fa6194a2a6574b7))
(br 112
(br 109
(ke 5 8 0xb12da37ca31865cc9d0a30baaeb3a2da2825955d0a35f5390a09655b46f85cc9527485)
(br 174
(ke 4 4 0x4996b0af5acc30ad5f567)
(br 74
(ke 2 2 0x13930d9d)
(br 179
(ke 5 5 0xdf5b4be8ad33c65849845ad6146bb8d14e57d1a15bcc3)
(ke 4 6 0xad5b4618b69266b4bf0c716d58c235654bc2fd7d)))))
(br 109
(br 80
(ke 3 4 0x4caba186ce89957597)
(br 182
(ke 5 8 0xcd82645d5046194121d9b59c5f4c30c754cada3e09930c4e46555c5f565)
(br 174
(ke 5 5 0x6a941165264b4851acacd96b65c2ca2ae47d972657d)
(br 206
(ke 4 5 0x9725c7d15226455c50461ace4e82c44f8da27569)
(ke 5 10 0x59c12ec796f2d634d671865a4b7a3e58c6cc27d97186ab8ada761626b41f4d15957d)))))
(br 103
(br 190
(ke 4 6 0x2ce698b308b30c4696244c32cb18baaae4eca3)
(br 82
(ke 3 3 0xb3acace975)
(br 181
(ke 4 5 0x8d2ae4ec34d6515d2ca58ccb574b68ad0da2a4c3)
(ke 5 6 0x5fc58d6747c66d57276264ad1aa5945b45d0ad19d17459d6d2358f))))
(ke 5 7 0x13e294baa3e284b28ce8e6cb996468a127d570cbabab2ad6618b585f9aa2c53b))))))
(br 112
(br 101
(ke 4 6 0x2c4af15613e3c93a13aae8ad)
(br 105
(ke 4 4 0xb695d29c29c9505743d254ad)
(ke 5 10 0x2fc1a26788f98e2ba5f8ad15337cab07111a5bc12a6759d5cd692b42fc4a91a578ac8932755d16a37cc3)))
(br 182
(br 109
(ke 3 4 0x9d58ccb1a61722ccdf)
(ke 5 8 0x11667aca54cc786895d32c196639565b863cb5ae62ce5ac932ec2ec4c8a71562b4d315716b594df))
(br 111
(ke 3 4 0x2b655cb5b3a19e47cad)
(br 105
(ke 5 6 0x2ac4c92a574ad0b921459cae9762ce12a6755d1975bc8d08d08d5ada5)
(br 86
(ke 3 4 0xb5344cb0b5aba45893)
(ke 5 7 0x16f11a2c64e8b18bfa262d2b9aba2ba2d64cc8d15d2ba458bb235730972bab18ac95d275a5)))))))
(br 111
(ke 5 7 0x5f8b323e306594af9b622cc536d132c608d1a4c31669d89d89da3e55d53)
(br 109
(ke 4 5 0x9d9632744a96e12a34cb9)
(br 112
(br 157
(ke 5 6 0x1690cb2f6b49590932fcc32bc12a6186796e2ac2b62fd695accd)
(ke 5 10 0xb72ce658bf19725432c34cbf2f56b063ad660c7b9675945ad3f0b75cca9957))
(br 105
(ke 3 2 0x2c654c6756b)
(br 91
(br 169
(ke 1 0 0x141)
(br 157
(ke 5 10 0xc2b466242ed8b1a564c695830b58bd2ac45b2e61c61ccb8835ec24c45865b2eb9963)
(ke 4 4 0x57996b596304e98358d3f)))
(ke 3 3 0x8b12633c49a824ecbb))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube1_ : ClosedState 279 (0x30001900000000000000000000000000000000, 0x84e00a601004000000000000000000000000000) :=
(br 160
(br 122
(br 105
(br 94
(br 156
(br 194
(ke 3 4 0x326284ef19ea996f)
(br 109
(ke 5 8 0x16f0c88fd2256d58c47cb3ab6c78122d69755b461cba8baac6c8abe2c65b4afb1231e61cb39732de5d565)
(ke 4 5 0xc78b75bcb39632beba8112b199e57d6d)))
(br 183
(br 109
(br 75
(ke 5 9 0x16d2fab197527a1fab389eaca5a58f16d2ca5d55f08f1675f547)
(br 179
(ke 4 5 0x594a112a5090e4899f18eba899)
(ke 5 10 0x2c6ba8995b4c89892e22be54d7573c5d5852fa0c7abe31ebab9e5ad6516d2ea5959b)))
(br 123
(ke 4 6 0xcbace5acbbac651d912ce5b49e98554c54cab)
(ke 5 7 0xb69653221742642eafa6244f5672a6ba985175594c49b159cad9755f48702859139aba9851754f495)))
(br 177
(br 75
(ke 5 8 0x16e16d57c57d651695f46245192ab491e2258f5d4189132b6b1e2bebab3e6d8c3)
(ke 5 7 0x63c63cdb23cbb31eb69711695945d57d049aee5ac112b4834922c7976678255750994f55f))
(ke 5 7 0x47d470b3ab6c78cfabe6d95328e23e4b85699ec9810e6d96b56c59c2245a96561d5f2ed69))))
(br 106
(br 74
(ke 5 6 0x5145158733e4ccaf2be2e2a28ba9955bc225693f4514ad)
(br 86
(ke 4 4 0x33d6d1451931b51316744cafb0a5c575)
(br 126
(ke 5 8 0x1924286d912b682446448936cb3aca0daba95336d63176a2ace4c88d2d21cd2ca6dade5d571)
(br 182
(br 184
(ke 4 6 0x36c1b44484491a644df34a2d6c9932a28c7)
(br 70
(ke 2 1 0x64545)
(br 54
(br 194
(ke 4 5 0xc9b26c8a8a5d463c36d75192b78ad9532de3dd69)
(ke 5 6 0x7b9672e41672cda726428a5c91233e5bcb19662bc1e4b951591))
(ke 4 3 0x215675d51f24448a3e59d45))))
(ke 2 1 0x66545)))))
(br 100
(br 183
(br 186
(ke 5 7 0x1935b4725671b4568da4096a9eb3206f4f49530a5c42b57d)
(br 158
(ke 5 8 0x7d5936b4e296532a644b485dc50cab30e255656647157d)
(ke 5 6 0x644db5942ac4c8fd64cdb5b419eb187e9b6be858dc11a732ab69850fd59567)))
(br 153
(ke 4 4 0x17d2c65a459cb5ada10a2ed75)
(br 177
(ke 5 9 0x5b48516a25cb71469e85d9fa5f4db63c6191e1754f4b6abe0cca7a5c5750ad2ea5c56d0bb5f4cf)
(br 93
(ke 4 5 0x63c8530e42abe2d446895)
(ke 5 7 0x15f2ee56dab33e2540da2554744c5093d12aad8cf8cf90ab3b6e0db47ccf8af16533d93)))))
(br 98
(br 109
(ke 5 6 0x5949cada142508991cc9c83689959459459499244fd)
(ke 5 8 0x2b451c8d33c146264b2ada2debe91a6789359c44cab044c8d22c59cb78da5d4c3))
(br 109
(ke 5 8 0x5a43bd7507045908f2cec29711741745bd891675d4514993122e8a29325945a4c8aeac98dab697d)
(br 86
(br 121
(ke 3 4 0x204ba97d1461535d495)
(br 74
(ke 3 4 0xd6ade40aea11a1d545)
(br 91
(ke 2 1 0x4e481)
(ke 5 9 0x5f4adb1e679472be3264c966272408b6902d697d1e4c28df2de4086d30d6708119e5186792615f44cab))))
(br 103
(br 90
(ke 5 5 0x2ce2ec205674e5632de5d46d5b4214215692ea2fac795ea3b5a17d205995bd3d)
(ke 3 3 0x8510210ab393d2646d))
(br 97
(ke 5 6 0x23c9913927a408da28cbe84ca7a5c82653d09c8b3ade4096a5084f44f48d2d495)
(ke 5 5 0xba84397d59c5a4baa7a15e408a35b42fab79754f4b5)))))))))
(br 100
(br 183
(br 117
(br 186
(ke 5 8 0x142614b998628450c972e6b18a1aca34e6455f13d204b50fa2842844b97a214b70e496e6456d)
(br 178
(ke 4 5 0x5ea8657cb68c712e978d6b0e1ad50c6458b5c4fd)
(br 194
(ke 2 1 0xad95f)
(br 184
(ke 1 0 0x15b)
(br 182
(ke 5 6 0x1b4a9b92b197d32ad29c92d2d6836c811325e9fa2be705c5)
(ke 5 6 0x5b8bf9fa17aadb8a6942f57d35ab487eb2217d3f595))))))
(br 109
(br 93
(ke 4 8 0x60d6331e5acfd18a5b4595430fd27a5b55f)
(ke 5 11 0xb35b42ca7e8cc9fa508bd16359d751635f43266556550c2f56d31c42850c970fd58cf7))
(ke 5 5 0x58caf92e7698e7e8b8aca30a30a63ada6a82acc71632eccf)))
(br 177
(br 93
(ke 5 8 0xfd2dcc7afa5d44f55f15f5b409557d753b4314b68fd27e2ea5c4b696557c45c5d55f1fcdb0b8abe5b4cf)
(br 75
(br 117
(ke 5 7 0x695835fc990bd3157d02f52f6957517550c3569eabe1c1316978bab1e57d6d)
(ke 4 6 0x5ab5aafa7a2beb285185eaeab697d36c5b4d5))
(br 99
(ke 5 8 0x3f476823c6a926102479fa26cdb0931b6b687596e33d93)
(ke 5 8 0x19e1870a75cd9305d19311e7e8b6a7a429b65182da6d9751875b48f16d1fcba9662ea5b4b7214eb))))
(br 186
(ke 5 8 0x4b93315e17f54caf98e1935b4b8a8e0fa5ead25946ad5f3ac1ab342ed87597ac3abe5cd690db59cbb)
(br 153
(ke 4 4 0x3aceb64c2ecd55b456d7d)
(br 201
(ke 5 7 0x5b41fa28c3f4c756cdb0c76143acd69fa9e8cea8675aca35430aadada33d69)
(br 159
(ke 5 8 0x16906db6e2f59d1b6d2ab62ec306d296957d6d0468bd2ec56cbf8674bd35a097644fd60c6456d69565)
(br 123
(ke 2 2 0x2fe50c97)
(br 117
(ke 5 8 0x2beccaca5b4cf98517d33eb889e97a27a17ab68adaca615b718731e5dc30e13ecf8b54f4b298557cbb)
(ke 4 5 0x17657c5e9761652ecfd0bb28cdb)))))))))
(br 75
(br 109
(br 106
(br 162
(ke 5 8 0xda628b693a2c4ba8c359cb68c3aca5c4fd03f495224b7)
(br 182
(ke 5 7 0x4c8b18da5bcb4856d696157f6954317f4fcc997504e88931d6315b5a4bd)
(ke 5 6 0x5b8fd16357c2549158cbd2c65bc912f4b88d4ade7eaca34a2beba8fd05eaeacead219d5a585)))
(br 94
(br 177
(br 190
(ke 5 6 0x33e5fc5fcb7afe9eb5e62da52dc25e594a109d264c50c489d2656d)
(br 158
(ke 4 5 0x2dd9157cc18b75a45b4a363d750d296e5b499)
(br 182
(ke 5 7 0x7f18a4e8912ce4cb225a465b124c88134a2242beea9671b44ea7228662c70cc8ace57d75)
(br 186
(br 214
(ke 4 10 0xf74bccf96732e5bd430fe2de4bcbf96e2feaf8c5)
(ke 5 8 0x890b72bec8850a5e142c7a863144bcbb204eb146c79832dc5cccb898b22af863c3dd891af5c52f64dcd))
(ke 3 3 0x32250da56c46a539)))))
(br 159
(ke 4 5 0x18aad96717357d6d1b330664d65)
(br 156
(ke 5 8 0xc530e59d6d2dead861c2dd6f5b55f30a0eb33e33e63abe5bd75)
(br 180
(ke 5 7 0x57cc72ca5bd5f2ed8f56d7f3f4b2abe6245d2cab79d618757d751ee2b651d93)
(ke 4 5 0x31e50cb71656a55f2ce18659d5b)))))
(br 98
(br 190
(ke 4 5 0xb79fa5887d0fd2846147905d13258c9d)
(br 178
(ke 4 6 0xb12da664fd0aa5149916d1742946d)
(br 182
(ke 4 4 0x5d59c1149128c4e82ea724c8b1)
(ke 5 7 0x28d632fe7696757d7506d0f227545175692e202659d515670ed56d85))))
(ke 5 7 0xe64e895186514955a45295f58c954f4b68b4945274bb17d1432beba92a9e96d04e89556c5bd5f3f4c7))))
(br 111
(br 118
(ke 3 4 0x15b59d472be5d44ed63)
(br 97
(ke 5 6 0x4c8d521c6d1e4c510230a44ca514628a2de528c1afa2ce40ade5d42054551cb1)
(ke 4 9 0xc71472cc3f44096251cb305d28c658a50b12ad17)))
(br 106
(br 123
(ke 3 5 0x2863f5652ecb68cb)
(br 177
(ke 3 2 0xb1254ed5c52f2f56d)
(br 99
(ke 4 6 0x16eb3a8a186ba9690bd16eb289f8ba96d5bd5f)
(ke 5 7 0x95255674ccc30f328e594b316e1fa57c5e9961672be4383b47930cbb))))
(br 118
(ke 5 8 0x13b31ec4b06b68ba98a97ac616d58d3f060c61ac697ade18a5b4b3ab60bd58c5b56f27a6155f)
(ke 3 3 0xaf8bd0bd314c3)))))
(br 85
(br 153
(ke 3 4 0xf75b454d7519f2ecd5)
(br 183
(br 111
(br 88
(ke 5 7 0x8b30cef15336c30cc716550c234a39661fa2a632d6d2ca5f481)
(ke 4 7 0xa39662bec18b693d26cb954c2cc5ca862b44f4c3))
(br 109
(br 93
(ke 3 4 0x19eafae650c2c59f)
(ke 5 9 0x1650b717a5b44eaa628a1127e96d2fa594b69392864d97a0254a13f4b68e65882849b314c7))
(ke 5 11 0x5d8ed0730b133cc70731624489b1220e64a98e21431c9d16d22c1faa996d3dc5942c55f2ecd5)))
(br 156
(ke 5 8 0x678ad9532dab6abe594c715b28d8736c2f4f715b17557cdf)
(br 180
(br 111
(ke 5 9 0x7e9624f436cfd2141746d1420b130c8d13a0452c4ad0b12ca332ba96d15f614d5)
(ke 5 8 0x3dcaf1b62141dead8bd61c76cc58b6b3eaf9b615b2be6d98e33cbb))
(br 93
(ke 3 3 0x11a3f4c51dead96d)
(ke 5 8 0x16b2a656cc730e58b26b897516b5942eaa9ada1622dac2ab66f86783f5712b65d454d6d37c85))))))
(br 70
(ke 5 13 0xbb1450b5986b280fd58c3f4c3acee0a8a589025a467afa6f8b196a2f42ca6f86fafa628d5)
(br 90
(br 117
(ke 4 7 0x6bced5cc988b31022f43145b9861862f55f)
(ke 5 7 0xbb0b32ceb6ac60792ec43ade16e314a30a99631fc59d2f31c59d3f2dcaf838831cb797561479314cb))
(br 109
(br 94
(br 156
(ke 5 11 0x15f31c57d6f15f2e6b1b720c5ac61fac9b52b29a132269456c5955f6742bee69632cec483ddb318e59585)
(br 93
(br 177
(ke 5 7 0x2de264b71873f43fafa0619fad2aca07e8b76455f1065cd75)
(ke 4 6 0xef5a47eab65bcba86956519f5d459467d755bd5f))
(ke 5 9 0xeb08f3122ea3acfd5bccf9635d4de8b1aca5f450c5b89f9752de2debe9fa3098e07bb12b793a2c64fca3)))
(br 98
(br 178
(ke 2 2 0x3326a4fd)
(br 156
(ke 1 0 0x185)
(br 194
(ke 4 3 0x851da28d675d44e96f56d7d)
(ke 5 6 0x1631cc5d9993f44f87e82e8ed5d418e2ecfd27d45059cbb146cc86f8732757d))))
(br 118
(ke 3 4 0x322b1aea514624a3)
(br 190
(ke 4 4 0x28c7d2c47e8ad8a2ac62e49d)
(ke 5 9 0x12ab497619958cc710a28c5bc1fca55d5732ec3f92a0fe28d6510a7e871545274c28c49452ca5d4b9)))))
(br 111
(br 118
(ke 3 2 0x14558cc559d75)
(ke 5 8 0x18e3f5170c757cb118a0c516430ab58a51b41455d4c3ac630ea281a9995d45bd653f4b1204c3))
(ke 4 7 0x17d17a6188b1ee2bd6f05d5632f4bb)))))))))
(br 118
(br 101
(br 174
(br 98
(br 75
(br 137
(ke 3 3 0x48abe2e55f67c58d67)
(ke 5 7 0x4ec58c75142214a30c71e583342af8a32ce2becf9635d40a2134910a105d28c790910f2428488851c4db))
(br 81
(ke 5 9 0x10e214791830df33eb9a7e1beb389fac66d830ab3a7654c8b0912f4a102ce4f8e2428650ea1e4c9)
(ke 4 9 0x1d61e444c489865d467d832c644cdf1d6508ab)))
(br 162
(ke 5 6 0x2ceb69aa2725c8a33f47096d2ee778fd19f2ceb697e44cad)
(br 106
(ke 4 4 0x59cdb2dc2fc9b31c59cfd)
(br 194
(br 66
(ke 5 7 0xdf0b74f45f99275834a4b97a4891f19259d6d14226ca30df1423ace1)
(ke 4 6 0xbb93f2846489137c5d44f589059b124b9d631c75))
(ke 5 7 0x28c2cecf95a2c65e8b695f3ac971925b45196705692e8f8ea0754f4a1)))))
(br 177
(br 94
(br 90
(ke 4 4 0x16d36a4f422459d6d5d43f4a1)
(ke 5 9 0x25cc50a30bb3142dcc7b4ad784898a18aaf92e0b725c7eace12e314a11672fd75))
(br 98
(ke 5 6 0x9110a4b859d6d2d436abab320db1e45a8c95c412e5cd891735d4a1)
(br 186
(ke 5 7 0x12e568fd14a12e5bace0b690a649660fd16eb382dd675c4b51991a5644a1)
(ke 5 7 0x5f436abe93d17113934a40ada5a8b55b44098d0ad6642b459cb696ab8a8a34a18e2d56d171634d5))))
(br 175
(br 159
(ke 4 5 0x5ccc51d6c1ada1be5bc5b5a56142858d)
(br 183
(ke 5 7 0xd28c517a614c68b9942615af0c747c5ccb68bd30a62aea05ab0663d851752853d)
(br 186
(br 141
(ke 5 8 0x64833ca12ec5a8649be18337c5c9423145cc61b564b86297623e3145e96a4385b8314df284db)
(ke 3 3 0xbf18a758b5))
(ke 1 0 0xc5))))
(br 169
(ke 5 8 0x6fb1e6d9132ce23e6acd999363cbba36ba8c9a6618a5153902844b93612e619b631e30ab69754f56f)
(br 162
(br 179
(ke 5 7 0xc72de5d4b895a7e8c285cae262837d8538425c5d8df18625dc33362fd6f09764d6d)
(ke 3 3 0x332146708ef2fd85))
(br 176
(br 194
(ke 4 7 0xb36ac64d1f5b56f19d4cc9f967)
(br 184
(ke 3 3 0xbbaea4fc63d6f)
(ke 5 6 0x2d539315ad694c9a7e63431e17a60d1f5b56f18f18f23ebb82dcc9aded683f5ad59d75)))
(ke 5 7 0xc98629710ff3159309760cc56956d4fc2f53917d11f2cec28614a14f56f)))))))
(br 143
(br 174
(br 95
(ke 5 5 0x1832be6395f214629d63061aac49be3acb699231c183314c337ca3)
(br 109
(ke 5 7 0x95284a90519565d4b91aa1d62ce51854946c49d6508e61469c85498e27cc5)
(ke 5 7 0x3146a8cf5d426ccf98e21cc530c558a3aea6f8cf28c276a296d0a1314c337c70ccf0c931d67)))
(br 162
(br 169
(ke 4 3 0x37ca318e8d8a10a137cdb)
(ke 5 6 0x5195630a1c2b98d3ada5f864c28c5f952b6b220bf31c4597e2de638b692e61836d9728d67))
(br 182
(br 159
(ke 3 4 0x33e60cbf0d518a6d967)
(br 186
(ke 4 5 0x1532b462b5a35a5a85bd5f0b52dea9b0a1b631cbd)
(br 195
(ke 4 8 0x1864e52f31c5f8979d636c6f8a3)
(ke 5 8 0xb556c5496169431c75b0a18e25e7596a34a6aade2de1465ab260d55bd8d))))
(br 190
(ke 2 2 0x2d49c96f)
(br 198
(ke 4 5 0x5d45d55f12a3557530a2d561)
(ke 5 9 0xdb5c4b38584bf2ce2c26dade1b6a996f31c5f8af92e0db54cdf067a365a8a99463ad75))))))
(br 157
(br 159
(br 176
(ke 3 3 0x1b63146a985)
(br 174
(br 106
(ke 3 2 0x37cdf2cc57cbb)
(ke 5 7 0x314708df0df1662ed67051985384314b19be5f85e8674a961425cc533a3844bb069c98a18a5e9462e4db))
(ke 5 9 0xdb0db694c530ab894506aae22ecdb1bea299d59c6155f19358c3558d)))
(br 177
(br 106
(ke 3 3 0x31ab886da8a17625d5d)
(br 162
(ke 5 9 0x5dc6f8bf1c2e08e69b66a57d31a5c4384694cb99e36d91)
(ke 5 10 0x1865a9fa36cc937cfd16a4e4c51a55846945f4385a52d53d2e216ac686d46955b32e59c695613155d)))
(br 156
(ke 4 4 0xb528a2ee57d872ec60c60d6737d5d)
(br 174
(br 195
(ke 5 6 0x1b60a33f58517e314e10c357cdf2fa5ccc51736749e8af93d614eb)
(ke 5 7 0x2fa614af9be5ddab0bf0db314c2abe44cc19be17e2fa6f946cf993))
(ke 4 7 0xb99713acb383156718a64cb398756d7d1935c4df)))))
(br 185
(br 80
(br 103
(ke 5 6 0xb5176ba854975574574ba9461852a4a28ba96ab78ae8cc9cd5d563)
(br 112
(ke 5 6 0xc282fdc51a728dc53143ad9d574b38db5f4c69911d961545)
(br 109
(br 162
(ke 4 7 0xb1aea6298d0c5574c28be97530a54991)
(br 186
(ke 5 7 0x2ba172b1b3e2ec57c9746c5bceb15d2c651ba602e9891fab192a21591)
(ke 4 7 0x16331a0e22146747596b714ce8e633ec29633155d)))
(ke 3 3 0xae98a2fd5f15f31575))))
(br 73
(br 103
(ke 5 7 0x19231c2268d96a0c52b65751b28c5d4ae97617518a518bb5b49c87f1520ca2b4bb2d42d4b68c531d63)
(br 109
(ke 5 8 0x2622fca18c55b4c2b0eaf9aa6155d16d18aa2b5207eb5e17ec7ac6be863c9725ec98cb9892be2fd67)
(br 112
(ke 5 5 0x13f5758315d44c6156714513f2c64284a98e62885574bf)
(ke 4 4 0xc516622cb325cc33544a8e65faea5b52f354c7))))
(br 94
(br 186
(br 109
(ke 5 8 0x529d62159d31659cb18b302dc914e4c51124b8548bb14631cab)
(ke 5 8 0xb317e2fceb5b4a19461665a8bb3246185f88719e628c7))
(ke 5 8 0x2c65a8bf2ad9d0e16d44e4970cf1d664aba15d384352428914e56d3141b633a7089557585))
(br 103
(ke 5 7 0x5a8a95b4574a32acba8898629465aa360bf166b197616a2be0b52cd6d2ed6f)
(br 106
(ke 2 2 0x12e6d8bb)
(br 100
(ke 4 4 0x1752cd5d152629d65b8bf17e549d62cd85)
(br 98
(ke 5 5 0x5487317e5b4971569c84bac62da2c6ae8518b56142da5195d2ace1)
(ke 5 7 0x1c25c54515d2ce9f9c24cc2ccb3adec285b4eb5d4bf))))))))
(br 94
(br 199
(br 109
(br 80
(ke 4 8 0x4a9fa2a4758c894631458cbab4a63454d85)
(ke 5 8 0x4395228c2044897651cafaea166b78e6a726457558c1464d8c9967314a91124b80b95d5633acbf))
(br 117
(ke 5 9 0x2da05498ab684b96eb19532be27d7515361415f5d4852fcc9)
(ke 5 8 0x236ba96f0a32842845b96a678272694812722d56d58ca326625cbf)))
(br 103
(ke 5 8 0x509630ba942142d296d2fd6328c58c509765bc638af9850b35b4b5)
(br 206
(br 100
(ke 3 4 0x2ea314eb5743153f)
(br 174
(ke 5 7 0x2ac284ab1425d8a304398a18ac2a7e6d8af86d87098a5f8a13ac126384518c3254c7)
(ke 4 4 0x6d8b3a72afaeaba891142384c5)))
(br 112
(ke 4 4 0x1676953d2d4b52fd6d30a625853ac6398a2855d)
(br 99
(ke 3 3 0x4bc9b17e18a2fcdb)
(br 186
(br 117
(ke 5 6 0x598a118a4b8b78bb4bcbf96f2dcc916f042a5eb18429925f95f)
(ke 5 6 0x438b325c51a362be5d8c88508a918a4b83152f28d63))
(ke 5 6 0x13618b5b58516d0bf5744298aae92ac289e94a27e14a7597e16d4e4c5185284db)))))))
(br 186
(br 111
(ke 5 10 0x5fcc898b19e57cb78a9ad618aa18a30c510e33c314ff58c36c5d86794631567)
(br 100
(ke 3 3 0x1468dac65fabe758bb)
(ke 5 7 0xaf854842946b1abe5bc25d631856355f2ecdb1d609758c5d82ed6333cbf11b04b9d62ec5196336cc5)))
(br 196
(ke 3 2 0x27e5bc69563)
(ke 5 8 0xa99673aa7141b6b19fabeb4ab1ac65696f2a4cc8fd59cc2a8a67461416333c6f95a615456446158d))))))))
(br 126
(br 112
(br 178
(br 94
(ke 5 8 0x4294a4fc5b59330e9c82dac590a2da9cac61b5215690dab526755d0de9a95b56f)
(br 174
(ke 4 5 0x27a0856659d0751b4a110ad48d5)
(br 204
(br 183
(ke 1 0 0x1a9)
(br 111
(ke 4 9 0x8d10a154b1674528598b397eda8a1085324284c3)
(br 201
(ke 4 7 0xc71ee558c918f34d9d0d3192da93f)
(ke 5 7 0x11b2e658cbf10a2959d35ace9e52845a8294bf6d53918b187675a5))))
(ke 5 7 0x186755915b4b50b52343e8b799d28437c30c7505f9424285f963142429b631c1d4c32c46d))))
(br 162
(br 190
(br 174
(ke 1 0 0x1cd)
(br 179
(ke 5 7 0x15ab99e530c37c61b3a508c70368ad284d305f95234ccb)
(ke 5 8 0x14206fb322a4a108f152d599317f664152ccb1e50b22ad82b4d305095a5f8284bf2a563)))
(br 174
(ke 5 5 0x6994716e5ac5bae67b865b32654ce92a6d8b584296732d9d16e24c254db5ccbf)
(br 200
(ke 2 2 0x15e368a9)
(br 202
(ke 2 1 0xda99d)
(ke 5 9 0xa99676b45483261426f9623264ab3a694316cf8ad63c58d7f37c255a516764d990698bf1422558f6b569)))))
(br 174
(br 202
(ke 5 7 0x21436d672fc5985699238250ae61963244a8a12e63559d)
(br 210
(ke 5 8 0xb30d562cbd1421429d8bd60cbf17abb9a64ec5a4a12559d0951d44ec2fd9d30628485)
(ke 4 5 0x4d86992a60d470b35ac5b97e17e2dd67)))
(br 74
(ke 4 4 0xb4b1a675692deca8695691955bd3d)
(br 106
(ke 4 8 0xce85885f91e4d9a632c852f56d32a0c2c6999)
(br 90
(ke 5 7 0x595cc2dab995217327a2c95b2bc30d3b0650a915b16428c851225fb162cd6d0656d4bd)
(ke 5 9 0x1a517a4e5612b65bc2a4d2ac6be82bc65952ca832465ada5a485)))))))
(br 106
(br 123
(br 101
(ke 4 5 0xb187d5c49d8bd1b6b395d)
(br 95
(ke 4 6 0xa3b065cc5e9652ac24c5e96e1a62f567)
(br 74
(ke 4 4 0x15d5cc26cbd16f34c25caf)
(ke 5 7 0x5142c66dae6136d7adea19675c56509d94eae85595e12e28628e2c5690d358c6755d26cbd))))
(br 109
(br 101
(ke 5 7 0x931620e644822844aba1125e8c9122ae85b4855c42ccbd4fc971450972f49d)
(br 157
(br 111
(ke 4 6 0x25d712d258d6528a192ae82e2574852ccab)
(ke 5 9 0x1925d864aba27e0b319d60d3f5943069fad22ce598a716e9f89f2beae92e17657563))
(br 94
(br 75
(ke 5 7 0x2cac886289b24412c64c9b2c44fc6755d5a49f95d26c59d7509b24416f34c9fb1e28654c8717c89)
(ke 5 7 0xb313a3095d04daba0c25f92205f162b497e122479a64281848931c2acbb))
(br 178
(br 73
(ke 4 4 0x64c699735c4bb13f25c62d5d)
(br 59
(ke 5 6 0xc361c8dad66cc6349b64c71d6f0c71762e269ac633a59d5d)
(ke 5 7 0x62da90699872de25858ad2cc95d6cd3f25c3069f9be1a6b7869ac62ed71)))
(ke 5 7 0x34cc98be224ae89f8e664c9702f97e5d8ce8e097151429c59aba2e2c88599715b485)))))
(ke 5 7 0xb32c49f15629459cc35c4ae98f58461adaad9832d636aca116a38b289f574af0b30b32ad3b)))
(br 100
(br 117
(br 178
(br 175
(ke 5 10 0x14212e5e8b10b1176175675a92159d1692ed99284284cb2041b627c852fc2845b8bd314528b5)
(br 151
(ke 5 9 0x18330e64c64c31587176e589e90220cbb1bc5e966da8c36bc1365e8a12fd631630b35fcc3a7e18a25d6f)
(br 157
(ke 5 7 0x60cb9a7e64c27ead9735744fd630cea7a645871a52d258d7f)
(br 97
(ke 4 3 0xb495d0df58cb8b065dd6f)
(br 187
(ke 2 2 0x2fe4f563)
(ke 5 7 0xa160d5d5cd3f2c66d83069f9b658d871710b72e2c1ade2c62865d97158cdb33a2c6c38b196956d8f))))))
(br 98
(br 101
(ke 5 7 0x2bed097ab085bafe674b9aea2ea518af85e8bfae26757515d15d674a315d56d83)
(br 90
(ke 2 1 0x2a53b)
(br 186
(ke 4 3 0x34ee98935cc54b4e284bd)
(ke 5 8 0x4ec2f57d13b5745a4b98bb93b57473173276674a32e2146be96d60c5cc10a1fcb72f4bf1634bda7))))
(br 186
(br 206
(ke 0 0 0x0)
(br 94
(ke 5 6 0x102598e69421a50bb644a1194db25e12ec79730652fd8b08128662d6d)
(ke 5 7 0xc88a517731e1fcb318f6bd532be6585858f2bd7f0fe6cc285471c957c285870a157573)))
(br 202
(br 90
(ke 3 2 0x59aa66593d)
(br 58
(ke 4 5 0x1635b4b495d13b4f44f4a1)
(ke 5 6 0x574b35b44fa8e578b7a7a5b9962d233aae8bb91e9d90a17f0bbbb2ceaba5a4a1)))
(ke 5 7 0x658b32e6b689da7a5a85ccd2ac65bc25e5996abe95d)))))
(br 109
(br 178
(br 174
(br 98
(ke 4 5 0x36b3a18b61d694fcb797f2be5ada9)
(ke 5 8 0xda85598b18b61d3d2142144198721462d690851b4a16742ceda8ca0bb2147d))
(br 177
(br 94
(ke 4 6 0x3143148528c63862976da96d)
(br 184
(ke 3 3 0x2e61f58731eda96d)
(ke 5 9 0xb31366a4850852843eb5a1f4bb14625eb793f31e1a92055f0c556c644da8a361d99)))
(br 180
(ke 5 8 0x284c98a1136d9861cdf4ecc590a30e5c4c508110a6d4bd)
(br 186
(ke 3 2 0x2be5bc5bd8b)
(br 195
(ke 3 4 0x1b3332cea762bec591b)
(br 201
(ke 5 6 0x17f62d6f25cb7ae2276518c598e5b451a7e5e89d98b5cc5bd1b)
(ke 5 9 0x73356c18a32e60c8bb6a19831565c44d90a3165e9a65cc5c4c35bc08771c6198b5bd1b)))))))
(br 98
(br 101
(ke 5 8 0x30c5197137d69054ada5f56f0b3ada9f8508ca9522fe59c276c1a7e51aba0ae9463797317557d63)
(br 185
(ke 4 5 0x2ea5a4ae92e65427e4b8498852fc73)
(ke 5 6 0x56cb1afa13eba96b574b897f1ccaeafa284b1afa27e61d5d5a53b0b1afa5d4bd)))
(br 66
(ke 5 11 0x574196b39732d2ae9612e2cab3a6d45bcbf8ae8caafe61cb7ac25a53d0b496332d6d)
(br 82
(ke 5 8 0x1ec610bb194bd05d897284c9ae61962c62ecbd59d7512f6d46d5a558c5e99d30e17336a63d635d57d)
(ke 4 4 0x51ace5497a2a4bd16328d8f05e97628d73)))))
(br 111
(br 157
(ke 5 6 0x59cc55f5631832c6b28a330ec18c3a7a2fa61c59462b06b3aba306162628628ad10251861d5d65569)
(br 178
(ke 5 6 0xc396f30d6b61cb196f0c327d830aead65598327c1dcc31421865d48108158d5f)
(br 101
(ke 5 6 0x2ba54c61b2a5288718627d7514661861ace1751dc8715327cc50a9aea1836555d2fa58ca1)
(ke 5 5 0x1b55d27e428a52ea17d58c34c51aea1465d4644d32bd8f))))
(ke 5 5 0xab5bd695b56f2145955d05e8ea17a50aea0b121cc5))))
(br 94
(br 109
(br 178
(br 75
(br 199
(ke 4 6 0xc9b52b798717f5d4356d9a7e2dec5969)
(br 67
(ke 5 8 0x18346ccb99327e0b34fcafafe326ad89face2fe5b56f)
(br 183
(ke 4 4 0x62c529d11864d84b1d630cb3)
(ke 5 11 0x27661cc58c8b3a352c198b175314b6abe322ad82855f50da51a536619d18a9d89b64d3f12f09b4fcb3))))
(br 81
(ke 4 7 0x3159d0c20aa9c8bb0ca508b390610a3bcd3)
(br 93
(ke 5 8 0xb1a5e142af98f16d5bc5585981dc65284610c316658d7f1b518a2ad69)
(br 105
(ke 5 7 0x5f88563c6ad6f2cc214b79363225085983b83b90a588214772641fc478c78ee5098a19d21569)
(ke 5 7 0x5289b106428b33ac5584e59d28416e598c89423dc91)))))
(br 186
(br 177
(br 95
(ke 3 2 0xae8836aca9)
(br 65
(ke 2 2 0x16f28591)
(br 80
(ke 5 10 0x6acbb14631c7b92a1a6308bb18e0c25192ac884a8f7322b9825eb99760f74bca90a31fc6506f314314cb)
(ke 2 1 0xc78c5))))
(br 174
(ke 5 8 0x15f28e5ac51cc5ba6b795f1d359c284599673dc314cb6ac2cd73)
(br 169
(ke 5 8 0x2fec7b22508598c52dcb399325c5b56f0c89425bca9)
(br 183
(ke 3 4 0x599312855f18b59dab)
(ke 5 8 0x316a386195216e4bb56af97315f5fcb584497d17659c63c97b2612e3ac7b95f28569)))))
(br 98
(br 101
(ke 4 5 0x3f8ab2a41fc5d0d2ae94215242891)
(br 156
(ke 5 8 0x306674b98cf96732656d9315b58cb3b1e2cec1ada6945ccb696f2c259d7d)
(ke 4 7 0xdd9632ce5857d08f64cc393f)))
(ke 4 7 0x34d9d11e449631ab62c9d9661395fca117d295a5))))
(br 117
(br 98
(ke 4 5 0x2ea589752849786592e28e214bf)
(ke 5 8 0x2142cc28452b4a19d2856532c25cbfabe54cce942122b78ae8ae98615331e51c7525cd30a131d75))
(ke 5 8 0x2bacf98a31450ade2beea8bb0ceb425ad5d15d5f57518f2de5ad65)))
(br 109
(br 80
(br 178
(br 174
(ke 4 8 0x59cb7afa2ceb989b2d65fc34899)
(ke 5 7 0x8d94a19963c162cc93f2d26f8c1a7e58cb14e5992de32658dd56a46d))
(br 101
(br 177
(ke 4 5 0xc33125743f8de575af18f5cc5d55f)
(ke 5 7 0x2e6d69950d2b4810ec996f56d7d16f193186b385199d5fc17434ae6ae85188dae65bd75))
(br 186
(ke 5 8 0x712c65bc9714614654b1e2de57cb1b560de2fd5d0b196962cc7ac61dea995f2bab9b9ae999d)
(br 174
(ke 5 6 0x2d6312b389fb162cec38b3afa30e64dc567cbea723896313965573)
(br 196
(ke 4 6 0x27c56d8f2e6b189f2debe939)
(br 202
(ke 3 4 0x6e4cc854afa27e4f939)
(ke 5 9 0xc9ae6d689f0b1ace56d5b2de58cb38b1a72c78ad8e0ac6b9afa2fad289c8b989f5a59d)))))))
(br 105
(ke 5 7 0x5c4b1199132be8a312e5888709912247b26b28ca8c386fb2657462d6f59567)
(br 95
(ke 5 5 0xb189b1632ccb99632dc176b9ace398588639695f493)
(br 75
(br 157
(br 174
(ke 4 5 0x1952a4439526f8ba24459c67d870a34fc99)
(ke 5 6 0xafaca2b62e6b286facea284288e97d2ca3cad2b29691655cc2cd672be5853f))
(br 101
(ke 5 6 0x28c1cca92a4b38b2a7e28ab794a14a3885d45496f29491)
(ke 5 8 0x28a574c9897afa1954e4850979d630c772640b24c90a2de24ca50b7ae21d624c3b97d07759c6d2c565)))
(ke 5 8 0x2ca3993f24c4d98e2741469f90a1935cca90a92ec2e25a55b2c218328c2a5955745cd650a92ed3b)))))
(br 97
(br 111
(br 157
(ke 4 5 0xb2ace61c5885894a2fa56c97)
(ke 5 6 0xa125cb883697e528aead614a5ac5ac4e58315d51caf6742857d2d658d83054942b383c8875bccb))
(ke 4 5 0x5895f32c549a667c595871734cc2ca5f8875bcef))
(ke 4 6 0x1beba9a614626cdf34d650d332c5b8eb)))))))
(br 142
(br 112
(br 174
(br 157
(br 106
(ke 3 3 0x5fad62dcaf)
(ke 5 6 0xe286492a156c4b0a17e312c295a12a36c37cb197e18736ceb1c55dcc39676246256128cc5))
(br 185
(ke 5 8 0xbe8c2b0659c254315ad0ad0eb36cc52159b34e5acaf92acfb8a18716328c7598ab08254af19f34cd5)
(ke 5 7 0x2cc314584bd3245197a2546a8b38c5214314af2fc624a1)))
(br 183
(br 185
(ke 5 8 0xc7ac24a999152ca8cab1a3621aa6c5532be59d85059d856b545)
(br 143
(ke 5 7 0xb599538ab59930c359d850d363c3dcb396e2b6be8b088518312a54d8508551437c624c7314db)
(ke 5 6 0x625a52cc618ab18b34d856b4be8bd08538ac28c7b125082cd8f18f50c63ca28c359caf)))
(br 162
(br 84
(ke 3 3 0x2b4ceab659d85)
(br 179
(ke 4 4 0x5f4c294637c8518564c37d9d)
(ke 5 9 0x2b412add8ce8382ce95a3689567c5cdad5a434acf99363cbe834c8536d5b2d637d85)))
(br 84
(ke 4 8 0xcb17e6955b614b190a254584b5)
(br 159
(ke 5 8 0x1be0da2f4c9ada37a17e57da515664cd28519921e628c7597ead90a37d85)
(br 111
(ke 4 5 0x428b390ac28ab51c2cd3b35410a2fd8531569)
(br 180
(br 210
(ke 4 5 0x10a0c25eab6c28b696a10a3dcd5)
(br 194
(ke 4 6 0x3ac638d356c61d532ce19f0bd3acc9ab659db7)
(ke 5 7 0x5b4ce8ccb3ac198a1eeb98628b559dd51732b62145ab8a2f593)))
(ke 4 6 0x19ec9ada5f4da85b485654625a5))))))))
(br 106
(br 123
(br 105
(ke 4 7 0x63ca995d2ea574b092abba3e2c2ce963)
(br 196
(ke 5 6 0x3697228e4896309b2ba58cbf16f11f574a39560bd2dcb5)
(ke 5 6 0x47d5d2c667464c5b55316f16765d7359cc68b9a8a31d5d0c72ce2ceb689558cb7)))
(br 109
(ke 5 8 0xd304898a50c912fc9b0e64d9562a65bcd31432251f143145314574a2a3e3b84f94314315d34d1f214df)
(br 179
(ke 4 7 0x6186f8912c66f8975146398a2dea18b7)
(ke 5 5 0x5bcd318e4996b15b4fcb795e17547c22c5751f2fc3142fd5f4ecdf))))
(br 98
(br 117
(br 109
(br 233
(ke 5 10 0x14730e5bc574c4ae615b5a5852ba508c2a7650c50c58d895cc2d22e29fab6ce8ba2e658c32ab9ade2f561)
(ke 4 6 0x1694ed7f2e62e6a985157351c5cd6f))
(br 193
(ke 5 8 0xa113b2fc5e8f313b58c61d5d69c2849d8e632cc90b496f614284cb2c42a4b5)
(br 95
(ke 5 8 0x5b8f35ccad9452c230d1f2e64ed5d05b97a4ed6369c47c5093b1cc30cb5)
(ke 4 6 0x5a58518f5c55b16f57cb18bd))))
(br 119
(br 183
(ke 4 7 0x19f34c2c4d367cc18a287336ca115e19f34cbd)
(br 159
(ke 4 4 0x7367439ae66d85cc4ed8336ccb)
(ke 5 6 0x60c6d95b2be69b3e2ba3065753b37c17e698b985cd5d284db61c2d618f34d5b67c1a637c8536d45)))
(br 111
(br 101
(ke 5 6 0x2946184b9b62c56932410aae8a98aeb0628ab392e518d3)
(br 87
(ke 2 1 0x9f27ca3)
(br 157
(ke 5 6 0x14ac397e514c31621b35846255d16158cdb0a309f5a4c9)
(ke 5 7 0xa98b59865f8db574b4851464b4eb385194516736c73))))
(ke 4 5 0x508c71462d26993b2e66d8c75742bd6f))))
(br 94
(br 119
(br 174
(ke 3 3 0x254a15d4db1d69d973)
(br 180
(ke 4 4 0x28e69457cbb5d42ecb7827c8f21585)
(ke 5 8 0xc5b0a1d6286324b75bcc5aa62be2ec614afade508a18c7adeb0aea18536d3f)))
(br 117
(br 105
(ke 5 9 0x16621c6d9362dc204b32144f4a115332c5dca98428cb57d8516f0b7214b5)
(br 100
(ke 5 6 0x10a10aaf9616145a4b52ba42b166756d1420856755f02149b2dc644a150d75)
(ke 5 8 0xb690a2dd7514a2c62ccbf25ca995d16eba98528458ca995f25c50b0a2a6142afaea658af8b72d42dcc7)))
(br 82
(ke 2 2 0x28c42961)
(br 66
(ke 4 5 0xae96f6142ad751751465996e26c9719f2ba58cd3)
(ke 5 6 0x32e6990e2ba51c9b05096e34d635d43125d56118957585)))))
(br 117
(ke 5 9 0x584b495d2145ccb78ad95d13eb496f30eaf961275850a12beba82a4cb1632ccb5)
(br 90
(ke 0 0 0x0)
(br 82
(ke 4 5 0x548fe31cdb0c72ea6f8a3)
(br 111
(ke 5 6 0xa999615d1fcb19855b4a3196b699d1a656953615691675d485)
(ke 5 6 0x1631851735d597254b6834c850a15ccf71612ba5dad2b4ae6142ae85a4a15d4d3254ef)))))))))
(br 158
(br 94
(br 117
(br 178
(br 174
(ke 3 2 0xc921457da9)
(br 177
(ke 5 7 0x1872fe6c46c56f1434bc5bd5f36c10ad299214316ec8b6634d75)
(ke 5 6 0x584d8b165fc6955f2deb48d296961c5dcb785d96f57d75)))
(br 186
(br 101
(ke 3 3 0x2c654caf99d)
(br 109
(ke 4 6 0x2d25bc6255d2a625eb199d0989425bd5f)
(ke 5 9 0x2a5612da2daaea8e1dea98a395d2de25eb19532dc6455f15d674c9)))
(br 82
(ke 3 2 0x584c297e21563)
(ke 5 8 0x136648a958450cb4992b097616eb7851d6f62415f276d2ac2428429530a156c0c957d9d57585))))
(br 119
(br 183
(ke 5 5 0xba9532863562a698b0a31e5d44c4beb0a698618d30d350d65)
(br 180
(ke 5 7 0x30e698c757c67469ab61ee12a6994369425c5d8af9a6ba850d1b15d61d65)
(ke 5 6 0x708449a636cab192095674d36145ad6519d0ea15346c6396e5f575)))
(br 112
(ke 5 8 0x1851a55bc244309610d40bad4b0a4aaba594312ae9b10b0b4a58cb5163294a9)
(br 177
(ke 5 8 0x63c5292e1af2864baca979af19259ccb8b68a963d750c7b4a286b294216f254d3)
(ke 4 4 0x2764a95d26cb69655bc6cd75)))))
(br 117
(ke 5 6 0x54854a765bd610a95d41022cc8512f1a62dd75594c9)
(ke 5 8 0x58c1fed6861ac22545096534c254b363d6f16f2a4e1)))
(br 162
(br 98
(br 112
(br 174
(ke 5 7 0x6742fa36b329c9b633a5684e4c72ac3ccd18b3ac62ceb28705672fa34e675ad5ccbf)
(br 182
(ke 4 5 0x61435585704d69d64e46f9936746d)
(ke 5 7 0x32a2d25593a32637c8d2ca2fe1beb389d30a2ce56b5a0b215a2765f95a6f86fb3a2c659d391b57d)))
(br 119
(br 109
(ke 5 5 0x21d5b04b996b68b1332be8b7942b28654bea7265d650875cd732ca5ad9d1755d)
(ke 5 7 0x5d565276618cb28e61861b3e2b4b6962ba8ba9561655d4be99f3ccd316f1521755bc56d9f34ccf))
(br 121
(br 105
(ke 4 5 0x5759f1cc9c95e5bc59ccb06daba5b565)
(ke 5 7 0x1731653acbf1a50cb274c71466d8cf16517e5741562bd5d31cd5))
(br 111
(br 105
(br 109
(ke 5 5 0x13265c4e56d0850dab28ae8a91651b57d05d1651b4a1)
(br 103
(ke 5 5 0x8f91628d472d633a272be96d63c5acb78be99359d65)
(ke 4 6 0xcf96511f2a4c32da58cb12fa2deb28a396530d17)))
(br 95
(ke 5 6 0xdb15b30d692d6d38c359db30ccafab288b8c31b6b685b56517f4ed63)
(br 75
(ke 5 7 0x2bd6d06f14a51cc30b696630cd516315e4ecb29fe2fa368a12bab281755d13a658bf95b4ecdb)
(br 186
(ke 4 4 0x2b4ce8ce8a36b45ad995f597)
(ke 5 6 0x146bfa26226be8ff0b38de226c398615a0da30d7d2c45744c8c2a72b295d0de61c574a3674db)))))
(br 109
(ke 5 7 0x2fac397f4ecb28b795d34c4e45c5655b42a49d88513b274bf0ba9391995946d165574a1)
(ke 3 3 0xb6aea30c5bcd3))))))
(br 112
(br 174
(ke 4 6 0x4586d0df2b44697e15e59c9505b92a59cf7)
(br 74
(ke 3 3 0x193234c68ad)
(ke 5 9 0xad2cac989310a2bcb498d3320ad34c5b4df6746d0bf1a633a34d670b72d659cc7ada0af0c31ccb527585)))
(br 91
(ke 5 6 0x2ce5dae211ace8951532c60bb47d736346144a93a12a6742fc26c951e45cc699632e55d)
(br 105
(br 123
(ke 4 5 0x16759da72d6b68b6b3a16b2e55d)
(br 111
(ke 5 10 0x8f809136d1f17459c54c5f9932e4488c89326da3e36ada19d2d6b291a31e51cad0c78de5acaf)
(ke 4 4 0x18732d9f19eb3aceae9472bc32d6f)))
(ke 5 8 0x16f2e28f96537c37d852ba055a3e6f9b62d6594b19ee15e166b9858cbf2266f85c45f9162ec2bd5d3dc8d)))))
(br 123
(br 99
(ke 4 5 0x1362749b2ac9513223e559a613a5b8c9)
(br 180
(ke 5 8 0x5eada0952e46489d8cb5dc898936749d0892da5e96e0af2545e9c233a59cd3)
(br 54
(ke 5 7 0x559362f447cb95ac6985c9b613634c26c708d32fc34ca38429b65c82e4d33259f)
(ke 4 6 0x13a2acaf17a7084e8b92dc2dc971a12342f4d3))))
(br 109
(ke 5 9 0x18962cc28ab33aaf84d84d92212267cd347c1a6488afa764286a4b4abeb28b29e611f37cc7)
(br 121
(ke 5 6 0x2fc2fcc567c679750cface5f9a60c732cb2ade2ca59c638b38c72fd3f)
(br 99
(ke 5 9 0x17e5e8931960932fd9f5ac5ac5fb06709750b59a632567)
(br 112
(ke 5 6 0xc189328e5f95e28e12ab586599f5acbd0912dd130ad0ad67c2dd6959cd3)
(ke 5 10 0x2d6634b695a3146489912218a4f8b5acace84881b4c315634d9f1668f85f8c90bf57d3b))))))))))))
(br 105
(br 180
(br 158
(br 122
(br 100
(br 94
(ke 3 3 0x5d0da368cd23428575)
(br 70
(ke 4 5 0xb22cb3a4286b4851b430c599fa0da33495)
(br 97
(ke 4 6 0xa11461c46d16a25425575)
(ke 5 10 0x66cb5ade33cc795f06d19abb94218f594d28368e25d4950711775d4b50228956b485))))
(br 90
(ke 5 8 0x5bc4291a594c485eabe6698117617ab79862dc2ee595750bb624176c48ba214cf)
(br 102
(ke 5 9 0x36d655d4594a108930cbd1595dd4716e2143cb3a16ed899e30c8d)
(br 97
(ke 4 6 0x2ed752f42f46d2842ec6f96f14246895)
(ke 5 7 0xba5d8c492e15f31eb28af8b2b12312ad99e50857cc7aca5dc892cab29b62dc5d11a0da234cf1752f4b9)))))
(br 102
(br 178
(br 94
(ke 4 7 0x10a61c60b5e12ace8bba86142286ba8c116e7b8e1)
(br 174
(ke 5 7 0x1973321fac08ab95f1a55ad8b05b90a79aee17e3cd8b30e57d9d)
(br 144
(ke 4 6 0x2ae2b66098f18633c79aaece95f)
(br 64
(ke 4 6 0x33caf8ef6643bd8f36c7b8e1)
(ke 5 7 0xea234649e638458ab21de64abeacb6a3bccf04a982618652c4452ac592141548912a6db3212a57cb7)))))
(br 186
(ke 5 9 0xbe9e631e162abb36cc821cb12f43dcbd51caf9570df2aecc86d94232d1d0bd0bd55cc3)
(br 66
(ke 3 2 0x5a89569577)
(ke 5 9 0x3b8709612bc5e82349508d584f31c22d45843cd5b079b3abb91d63caf1962c23845a8c12f5a5))))
(br 126
(br 100
(ke 5 7 0xb50eaba86195f6143bcc35dc5b8378c0abab5833a37b7eaf88d8ef63d65)
(br 112
(ke 5 6 0x1962c4694b5181255a50cb0df63d45284284568b561463c408afb0a57565)
(ke 4 5 0x31e51c604a1182b29862dc2cc5bcc30952c4db)))
(br 142
(br 94
(br 90
(ke 2 1 0x51c85)
(br 194
(ke 4 5 0xc791e6d8ef6756b142ad811e77ade3ad5f)
(ke 5 8 0x19151c192ce9de3dc5daea10ac099d55cb18c4860ab2b78ceab62de2ec5b8e157d65)))
(br 80
(ke 5 11 0x758b7174db1860ba7992a1e63685d4951d44687990a16e5a98212a59412aafb0a2d4e1)
(ke 5 7 0x7092a2ea648648ad214614c92b4254c104a9c25a91e2ca3245ac64c5aaae57c9362c28e33cb50af254b3)))
(br 94
(br 119
(br 178
(ke 5 7 0x6fcc984a992b59772eed9b1e13625d5f186478214c94c45dcb595f2de60543)
(ke 4 6 0x23461863c8561466c58a8e625931865f575))
(br 117
(ke 5 7 0x1655bcbf2ae51cdb05a97e6198b594d592ed28c28c5acab78b516516e42abe0c369457c61aca5d577)
(ke 4 6 0x2deb28c4b1e625a56244a8c2189185653845a885)))
(br 93
(ke 0 0 0x0)
(br 112
(ke 5 6 0x2354730a15e4ab023025082b4c995eab8399891ad5bd65)
(ke 5 7 0xaf8c328e648604932ae5946d2145086595e56d8f2ae594c93cc3ccf7))))))))
(br 162
(br 142
(br 106
(ke 5 7 0x1c2382ce9591be0e1215a52fc384644db5bc57ae62d62fccb)
(br 112
(br 86
(ke 4 6 0x15328e30ab78950b12de4285889564c32d5d)
(ke 5 5 0x5bcce8b31b4b116f64c59962574956955d5acb78952c4479fa6db2610a30ab79a5674a1))
(br 90
(ke 3 2 0xb790a5bceb)
(br 98
(br 172
(ke 4 5 0x18564cdb5bcef67467b26674df19d3cc63d6b)
(ke 5 5 0xa3962cf8b7942b292ac798f5bcada3e33a2c6c999f5ccdb))
(ke 5 10 0xc88b72c45cc5091f30c8f96f16f1d45bcc30db2c40a13ad6f2dc7992a1596748d0f72b4c1)))))
(br 126
(br 112
(br 88
(ke 5 8 0x2dc214af18f0a159c6d51c67d6b05090a6d9be0852bc9516d15a2545aca9b0a1862e66d8b76b56f)
(br 106
(ke 1 0 0xaf)
(br 66
(ke 3 5 0x17e2dc4085b9b650895)
(ke 5 6 0x1b44a973254c98e60ea25412a46b3aae8ce8750751b4df0ab3dd6f08f9866f8b792a574ad))))
(br 106
(ke 5 6 0xb28b39ea31e5885d54708963c950b71260b75cc953dc3d4951662fc7918218f214675652c4db)
(br 109
(ke 5 6 0x4a8b131e54ca10df2c42de58ae61872846758f594c5)
(ke 5 8 0x31e2cec790251c2856b37c608779be6f9622e4bf1db2caba9910c50b93d56730c3d4b7))))
(br 106
(br 174
(ke 5 9 0x5e4b58cbab236d6f2b60f2384af674595ab1672ca498b78488792b4cb0b31b669573)
(br 182
(br 54
(ke 5 8 0xa39ea1ea24d931472bc5bc59cdb2e4568b363c5785d4f551cdf)
(ke 5 8 0xba36d8f2ee1762e6b78a99be2debb8b218f5d4658e163c5b8db64c25c6fb36c280915bdad67547))
(br 111
(ke 3 2 0x3dcf53d5ad5948d)
(br 70
(ke 5 8 0x3c92a0972543d44a8e164c12a7a97615eb994714759c3d4b72b2d69c15bd9d)
(ke 5 8 0xce8b883989712ee097118f17b51dad3d46d07ab3a4aade0953d4bb)))))
(br 98
(br 121
(ke 5 7 0xbe85d64c67cb391a2b42fa3697e59c618b12b4254b284a95e46ade0851d432cb28ba2ca468579732b55d)
(br 109
(ke 5 5 0x19d5955d1622a65bcb7aca5ad5d0df23e16f63d655f46d)
(br 85
(ke 3 3 0x7791a1b43d4cf)
(br 88
(ke 5 8 0x19b28e54d1f18f594df1655bc6d08d16d11f2cabeade2b4c3)
(br 73
(ke 3 3 0x2bacf986778eb)
(br 67
(ke 3 3 0x428df05d3bc5d4c3)
(ke 5 7 0x46ade1591a4ef0ad159234df19d2ea0ea56851d9d674ac95d5ac37cad234c30df10a5745d)))))))
(ke 5 8 0x1932ee254b28ba0ea568b5033c4512a5691a19d234d1)))))
(br 163
(br 142
(br 106
(br 94
(ke 4 6 0x1c223cf718a488950f72c43dcdb)
(ke 5 8 0x3843842b5c133acf9592ea6f82b44ab3a23cf755c2cc12ac88b3384af))
(br 98
(br 94
(ke 3 5 0x8556cbc88532e5eceb)
(br 119
(ke 5 8 0x5cc6d8ab55cc09733265bd736b45bd5974c19aab9ab2de35a565816f430d7b19d2421622344889530caf)
(br 117
(ke 5 8 0x12a23ebc9972e6509b62de4685a92612a36cc909509536cb1)
(ke 4 9 0xcf22c5099f63c284bf2de2ae6f97336c5a97b))))
(br 186
(br 94
(ke 5 6 0x3dcc996e64c4b85a97e2f2509d60c219a50847979214ef)
(ke 5 8 0x1b64a9821725684a84ab2637c2dc8532436cbd91f5eccb9be2f64a815e64895665911ee668b5))
(br 202
(br 102
(ke 5 6 0xcc90abc8778f70aeb3e70ac22549096b7d4254a364410a778e119d3dd73)
(ke 5 6 0xb092a5759f0a118f215910952e4c98b70852848f92a2d4c9))
(ke 4 6 0xbd34a2da2fcbd322d29c234a7b895)))))
(br 126
(br 174
(ke 5 7 0x1770950c915736ccd181167674e16549095ebd96730c5e8605d336cc50c52f20e12f59d2ce2bcd5)
(br 182
(br 94
(ke 5 9 0x1aa5f89b11e3a8b736c354f70d51eab3836c856943d47099a34a3dc63ccb99a5ed75)
(br 214
(ke 5 8 0x2141b64284299216e448b2bd8af1de172324f51b61267b8da1165a85a8ca90a36c81)
(ke 5 7 0x21557312ca85cc8b1b66a8c79ee6a967332368b390232a35575)))
(br 186
(br 111
(ke 5 6 0x314db1722ac314578ab9aa588c959cce839b2e37aab851b3e5ecc3)
(br 102
(ke 5 6 0x30c7b8558bd9867a8508cfb5a6d9710c3186479b62f654cef09b3dc2845f8ef5dcbd)
(ke 5 6 0x1862be648db1aa1711aac98bd184619d61aac98db99336c75ab6cfb6e63dbd0bf3dc97)))
(ke 5 7 0xa11d62f59f17a35a5882f59f36cb398a1675c5950cd192177334312509b65e8908b52b65c4334bd30cf5))))
(br 122
(br 182
(br 94
(ke 4 7 0x2346685d08d0ba4484baea62465c669aa0f75bcad)
(br 104
(ke 4 5 0x19d19a33a429892ea192334b5)
(br 54
(br 214
(ke 5 7 0xce9753241beba9725ed75091624ce98a11a354cb8bd9975d4cd1be2bcd508b30c678c92b4324b5)
(ke 4 5 0x5ec648b39722d433c644d519256989))
(ke 5 7 0x2142dc598af354354ce99217b324850af2259d2ea668b5))))
(br 190
(br 173
(ke 4 5 0x46986242568df97a34acd989)
(br 179
(ke 4 6 0x3622eabd9862f42f4ad0cd2345ed9b67466d89)
(ke 5 7 0x2be17a17a5698965c57dad0895ecb899a344284bd8892f59d)))
(br 102
(br 94
(ke 4 5 0x448691aa34ad69531cd19d69577)
(ke 5 9 0x5dc7f3245086a8f25582846198a348891a5255ad06a912b882aca99b630cd1))
(ke 5 7 0x8f1a4224c3091354354bb8bbb9a25d930df354c9a42326b8825c2acdf354214c9992d6864c972f4ad))))
(ke 5 7 0x7989519f5eccf9be5e55709b3dc55c2bcb30af254e10f724c19d694e12ce5e4bd))))
(br 161
(br 126
(br 181
(ke 3 4 0x3dd77594af96f)
(br 178
(ke 5 7 0x32610e3225d4c323e5bc66aee558588cd57cc91971ad19aaf8afb7e5bcdb)
(br 175
(ke 5 8 0xba8ab1c2ba8a71422ac19aba97a6485092605e912ba9b62ea24d8d)
(br 109
(ke 4 5 0x7a8c514237e7784b89b5bd53)
(ke 5 7 0x6487f32466ade5586498624d5316745c30c1ea618d568464c2acdf54c24c6f8c945d75)))))
(br 175
(ke 5 7 0x16a31aac8db5b4b385a99a1922f5ad1ad3347358d0bd35aceba60b71862accd59575)
(br 181
(ke 3 3 0x2eebb99f33575)
(br 182
(ke 5 7 0xc4864842956bb8b39b62dc7f09b15ab78bb8b52ad531872ee67c1b6a99775bcf3)
(ke 5 8 0x5bc459aa668bd0a995321ccd36c594a99862dc336669e605599a15e6aab20c32a62accd3242bcb75dd75)))))
(br 122
(ke 4 6 0xa136c3356531a59d6f30215a669894cc30d75)
(ke 5 7 0x37c6a8b731449862942185644bd36c604fd17a6d86a9eeae86f8f759531))))))
(br 185
(br 162
(br 142
(br 112
(ke 5 7 0x4697e34a34ac290a2a6c28d1644cfade17d2b4a905699f5e55d)
(br 121
(ke 5 6 0x19e629dec98beaba187315a50adb4a25c33d9363d5333e5d4c897d0cf5656f)
(br 119
(ke 5 8 0xbc8ae9b651cb5a4234e30d9f0a909110e6d99e33a6946756f564c502b4c3314d1)
(br 117
(ke 5 6 0x16f16f6954704a982ab98f23e2b2b798a6d82849516f2d4b7)
(ke 5 6 0x12a0f22dec89aa0fe1425f98a0db574c7947354a9ade33cf7)))))
(br 126
(br 109
(br 95
(ke 4 5 0xb190a2fa628c109310a6a8690e630cc5085384a1)
(br 119
(ke 4 5 0x2c4508f2bc9425f45e4b1175594c5)
(ke 5 9 0xb354cc7850afa35ab298a07f2846449538454c1ccb3097314594a73541651fca13056f)))
(br 112
(ke 5 8 0x2ee0ae96e5f96f3dc5f4a9966508c30b115a30a50af230a2858f59c30cb5b3e3265bd91)
(br 91
(ke 4 5 0x1723d43dd91254f747c578bb96b2fcd5)
(ke 5 8 0x5592a1567b85d9475bd7532259c51cbe96b0952e4bf1aa2ce12a5c8a33d4c3))))
(br 106
(br 174
(ke 5 9 0x1327bab22dcd296b11f36c791c219e1eeb58b396b3cc8d)
(br 182
(br 70
(ke 3 3 0xa39ee5f913)
(br 86
(ke 3 2 0x16f3dc3dc79)
(br 90
(ke 3 4 0x1167b8f30c7ade368b3)
(ke 5 9 0x1b63dc971b4b7962368cf29cc79471b6b797e2622de6d9722ec12e6d966c89a5))))
(br 86
(br 93
(ke 3 3 0x2ccf55dc3dd6b)
(ke 5 9 0x4b8f71e43dc798f554c4a84a9ee19e9a8368953cc1e69ab0a3cade1ee3ccb50798955bc8d))
(ke 5 8 0xb785b96b3dc25c59cbb2de7a8538598af254b7aca1b4c89322de44ab27a85384a95e79b3a0b3254e1))))
(br 122
(br 86
(br 121
(ke 4 4 0x2a4b79590cf30c5b8975bd67)
(br 85
(ke 3 3 0xac96f33c4e553)
(br 70
(ke 5 6 0xa92bc7785f4811761ee564b333cbb96733ca99590c35bcb7)
(ke 5 7 0x272bb9522bc778cf0bea8e5656f2726185bc5a93930d53))))
(br 182
(ke 5 7 0x4285d33c618d116a174992725d4b90f31b662862833d914e43159d0c53cc8d)
(ke 5 7 0x2ce79877ad61de2ceb78314993cd7d1ad362b39392e46299e2ee5ac548f30b30851b4cf6748d)))
(br 112
(ke 5 8 0x1792a6b78e60c32fca92b42fa56430cbf2b5390b325415928579166ae81792eec8b3a17eb695a57485)
(br 121
(br 98
(br 174
(ke 4 5 0xb29b6564b38b28cfaf2be9a5)
(ke 5 6 0x24ccf9532cac7ada15e2a430d7d0b5214ad15b2fa9c96f15eb38b79a56b48d))
(ke 4 3 0xc795a2156d30cad0bf234c1))
(br 98
(br 119
(br 109
(ke 4 3 0x139285792c57d16b0a154d5d)
(br 97
(ke 5 6 0x574ad092468ad6744e56d16f35a67d7d17d0752b575)
(ke 5 6 0x5088d2b4b68458bf574574b690e10e2c463d650875dd7d)))
(ke 5 5 0x58a3eb68a12b246857aba2eab79862b22fc5656f11f2ae1422656f36d7d))
(ke 2 2 0xbf284ad))))))))
(br 154
(br 171
(br 122
(br 190
(ke 3 2 0xf328c644db)
(br 182
(ke 4 6 0xd5186468c90b31b614e648bd10a354b333d91)
(ke 5 8 0x1710c8ab21593ccc8939564c32b4193754ccab246b3a3f46458d)))
(br 100
(br 119
(ke 4 4 0xac8a11fa58b220fd644db)
(ke 5 8 0x1622beac95a59c30d593cd5d5f4b515a2f5750af3547e8214a30855644a9c21fa384db))
(br 89
(ke 4 5 0x16f15ab695d15d564e10fd10e2f4eb)
(br 67
(ke 5 9 0x16a142ae8b53142d48d05a91abe9e606d98abe97a2da674e116d1c2574d5)
(ke 5 6 0xad33c8d1aa5088d574f3046a2e33cbd1c21423f4db)))))
(br 156
(br 172
(ke 5 7 0xc518f1c23d4ad16d30cd29cd284674d2b225e87a8bd067b26ce91a18a2b55d)
(br 179
(ke 3 4 0xce977594c0953)
(br 174
(ke 3 2 0x898a154d75)
(br 169
(ke 3 4 0xcf1b663c7596f2f575)
(ke 5 7 0x1655d46ad9118f2ee2eab68ad1751915b5b36cca12ee5e87a99e5b5912359d0db3f55b)))))
(br 174
(ke 4 4 0x3246556f1755e45acc93bd87)
(br 186
(ke 5 7 0x65451cf307e986a98b51fa10e5eaa60bd54d470bd57ceb16528e2b2594bd0a154cef)
(br 172
(ke 4 6 0x11763d770eb5bd9919d604c997b)
(br 183
(br 173
(ke 0 0 0x0)
(br 178
(ke 3 4 0x14319d6354364450d99)
(ke 5 7 0x302ce9620bd2c56d0fd35acc99116ab6a8e33abe8ce99559c1d6b683d45eada3f4db0c359d53)))
(ke 2 1 0x5ed47)))))))
(br 122
(br 156
(br 182
(ke 5 8 0x19163c5cb126dab619ebb96519b322af86daae2de11a112c89852f45b88d186448bd334614c50cf2b559)
(br 178
(ke 5 11 0x1130adaea284d4aeaa998522634aac85d4b3aa66158d2f4186688bd67450c5d4b52f6332c699a0db59cfd)
(ke 5 9 0x1632ae3366255f191316614c796f2f4d98cf1b330cbd32a62d8d5d55305097a33559)))
(br 161
(br 182
(br 100
(ke 4 5 0xb199f12eb79b62de54cf717b56430d75)
(br 109
(ke 4 4 0x2e4c51723c857cd569458d65)
(br 121
(ke 3 2 0xb555c5d56f)
(ke 5 9 0x22c63aee57cb59471475bc2d57530c30ccf98f2be2ac930ab19f2422f6ac91a2d4bd11f2be5bcb7))))
(br 198
(ke 3 4 0x156d68b7aceb2971)
(br 172
(ke 4 5 0x58c5e42f5cd0d52caceaca30c649a533575)
(br 184
(ke 0 0 0x0)
(br 188
(ke 2 2 0x15f67575)
(ke 5 10 0x6c4bd96f51cb298f16533aaf9535d457c5bcb1acacc8b796b1750d8adeceacaca85ed9d62430d81))))))
(br 163
(br 182
(br 171
(ke 5 7 0x19ebd91372433cf71136043dc1aa59b226d85484597aba86d87791f30c538870a733ccd)
(ke 4 6 0xd398a538d118ace85a966b797b))
(br 184
(ke 2 1 0x23557)
(ke 5 7 0xcf2f4ca986624618cf564b3b5a54c1e46499135434a2b4c9baa132d297a1862b44699a19e30d755657d)))
(ke 1 0 0x165))))
(br 142
(br 161
(br 172
(ke 5 6 0x3ad9d17b6946a9650951924a8d299a2f4ef5d455cf3)
(br 182
(ke 5 6 0xc31e63bcc931e5ad9f604bd85eaea1c2b1b221aa34a628b7aca6d8af8af17a2d521)
(br 184
(ke 3 4 0xb535ab2963644c09a5)
(br 186
(ke 5 7 0x16f0b2986322594db02556f595533aca38bd2be63d91064adeb29de18f594f3)
(br 188
(ke 3 4 0x192d68649b648561)
(br 200
(ke 5 9 0x654798e119216ec78d88fd33a6dacab797b16531eb18648648b32d581)
(ke 5 7 0xab2cc2aca7384798ab3bc3bd951e62d5210c5152214b7b2a6496536d61)))))))
(br 172
(ke 5 6 0x10a335572de4a8f762cbc9de326bdaea2de2fcd50d52de5eda5)
(br 186
(ke 4 5 0xc78b6ade7b8b69de6d4b51912546485bd8b5b4eb)
(ke 5 7 0x33a316c896d6459d5bc314b7b5664d612f60d53dd57))))
(br 126
(br 161
(br 182
(br 109
(ke 4 5 0xba97a6490a668af9aa539263349c9653141fcb3)
(ke 5 8 0x2ca2f58f2d62acb12a6594c90ef0c51de908cd30c6a8324408c329ce1))
(br 198
(ke 3 3 0x2be54d8f2d636d65)
(ke 5 6 0xb28e292a758c896530d75165324ef19d2de70855cef3a64ab225957557c19d595955bcdb)))
(br 163
(br 182
(ke 4 6 0xc9664648bd5d42ea64ade0c55bd8f036cc35bda5)
(ke 5 9 0xb516f205613acc31312f46482f58916254c69cc336c17e7b9aaba971))
(ke 5 9 0xeb2723dd5d31e0c34c56f2ea34a2dac8ab613930c18a2cebea725d4db55c55d33)))
(ke 1 0 0xf7))))))
(br 190
(br 158
(br 122
(br 97
(br 186
(ke 5 7 0x28c615ec81061224bd172102548c90cdade2a428455c8f0a391eb797a57cb5)
(ke 5 8 0x59ca115f2de12e4797a2e5216346faae09e2ecb50bd5bc5bd4505a93657ca92642342848115232471))
(br 70
(br 100
(ke 3 3 0x58d5b5bd9d69467599)
(br 94
(ke 4 4 0xaab1850aae2f6d2b3a2656f)
(ke 5 9 0xb92de17b59455d7766428e44a4266899312678b78205b1081624cf1892dcb5)))
(br 178
(br 102
(ke 3 4 0x15f20444aea0cf22599)
(ke 5 7 0x264d885bccf19b204b50b52ae648a1284cf56c25d571575bc2ec25c50b4aaf82655f2d4bd))
(br 43
(br 94
(ke 5 7 0x1122646356b0d09421948f196548adb4a2257515f15f28589)
(ke 5 7 0x5496f5d4b50a910266867aae192ce803d33c812d589))
(ke 5 7 0x408c92d433c990c92ac2d4f3054aea668c69890a95d4bd)))))
(br 102
(br 90
(ke 5 5 0x50840aea1027087085eabe9c857d652f4e10813dd61)
(br 202
(ke 3 3 0x81199284648db55ca9)
(br 178
(br 144
(ke 4 6 0x162ce889162b595f0c1284df18b2ce284f3)
(ke 5 7 0x2cc2c91a2046441b4468f3154a16643249b5ec23c64aae28c1b6ab8a13dc2f655d610478ca28539384bd))
(ke 5 5 0x186cc8cb20440b321965496215e3a8192bb8c33bcbd))))
(br 94
(br 90
(ke 5 6 0x2be51cc29a562462cb3ac222e2856557c55a72708bb)
(br 154
(ke 5 9 0x5bc548a115c5889711a30d571771b15bc63d8d34a5d55f)
(br 194
(ke 3 4 0x362b195f2722ca6956f)
(br 178
(ke 5 10 0x12e6185f96f272af9572b62fca136c2857718f15733cb79ee3121421422aa7270855caf91e4c4ef)
(ke 4 5 0x5dd475bc5bcc313157ceb055c8f194ef)))))
(br 90
(br 112
(ke 5 8 0x931b116757d392de15f4e4c49422725bc1e6b7ab6578adb0210215a6795f24c599520a94e4a10c34d557)
(ke 5 6 0x1262dc57c8f2e4509860af1cc9c91d1865082048f3256f3cc324f7))
(ke 5 7 0xe11be3cc5091a1425d5753dcef1e6ab9922ae142369be618b1385350ab9c228545)))))
(br 162
(br 122
(br 97
(br 70
(ke 5 6 0x18a3c8b92648b5acbb2de5685d8d69715bcb51a215a59ca9)
(ke 5 9 0x6d93228c5c828e3cace409595bc22cdf05b8df15eb395228cad))
(br 109
(ke 2 1 0x99594fd)
(br 91
(ke 3 3 0x19eb285495a1525bc8d)
(br 70
(br 84
(ke 1 0 0xad)
(ke 5 9 0x59c5c89e519be5ac5d95a0ad2ec4096a2de798b38cf24c2bc2b25799ea3828c6791356c24267ad6564ab))
(ke 4 4 0xb786299e132549352eccf5dcad)))))
(br 126
(br 112
(ke 5 7 0x5e436af2684195c1061a6ac89425b430c51c1b5172fc5891a17e59c22cc311a28c28e5ac8b2c4ad)
(br 98
(br 85
(ke 2 2 0x16f594db)
(br 109
(ke 5 5 0x4b93905912ec78da574a10cc942df8992deae825d992c565)
(ke 5 7 0x5f8b3a8e8f96b59cbaaae162b29be1652c45d5573bcc3)))
(ke 5 7 0x36ca1156234234c30c32e41466195a1be2b4369722ae7798636cb1)))
(br 98
(br 121
(ke 5 7 0x5b4bcaae10e595672f2ab99f16559cc792615211a388ad2725783c8990a92c4cb)
(br 119
(ke 5 6 0x1572ca56aaeceab22ae5957530c23aab825cb130eb596f2856536c5942856f1392ba2a5570a121ccf)
(br 111
(br 109
(ke 5 7 0x28e8f8da5888f8872a45b41751f1355949908f15730c678751b42eaca0ee4c83b87f2c4a1)
(br 103
(br 171
(ke 5 6 0x5ecb2aea5196315e33643843986b3866ca11652c559)
(ke 5 7 0x56d590c359cb18b11424588715b2ce46b1e2d6146b3836adeb28af))
(ke 5 10 0x1572ae1b4348ab91a509162a45d4ac8ab8b2ad6b38ee11a57812c4c8a322c588a947cc3)))
(ke 5 6 0x564ba8b7ade2651f28e23e5bd571632ae2deb293963cdb))))
(br 70
(ke 4 6 0xc58f70c359d572ca15a6883ccad0f73851d)
(br 112
(ke 5 11 0x19119e2cc5dcf7146ab8b10509462c55b0ce98f5dc618ab962b395a5941ee568b79622a51d)
(ke 4 4 0x18615e7995733c798798df474ad))))))
(br 171
(br 154
(br 179
(br 121
(ke 5 5 0x16d2bc8730cc5057986568569ea31e21c5784b8cf3d48d)
(br 109
(ke 4 5 0x2847a90e5bccf90e5f8cf2f42d60dad999f37cc5)
(ke 5 7 0xad8c537c5f8628b29c20ad1acaf17e37ce130d170618af3147099e16531267821c549860cf30cdf5acf5)))
(br 173
(br 109
(ke 4 5 0x8f2de284bd2f4df1b4ae96f1655d4c5)
(ke 5 9 0x1fa2b43f47a85b5d52f59d199284116b599b37c314ef30c5e87799e3cd75))
(br 182
(br 98
(ke 4 4 0x2d4b11521e437cb16f4db)
(br 197
(ke 5 8 0x2b5810c36446797a9c85eb120c8a725e91a1ee4e4b50c4b92604f5)
(ke 5 7 0x7b9922c59d2b45987b833cf71625691a0deadee08645d51c91b59d2f4704b5)))
(br 197
(br 122
(ke 1 0 0x181)
(br 199
(ke 3 3 0xeb25c79939)
(ke 5 9 0x36d171861b6af8b299e3821ee2ea6d97a648708549925a8708c92b41927799f15d165324db31433cb3)))
(br 89
(ke 4 6 0xcf284bd36c2345bc4b97a7a8b50cf1625dcad)
(br 80
(ke 5 8 0x6492ec7a726d8c33f46dade4e4f71c25ea72384648c31e637cad0e12d43f4f5)
(ke 5 6 0x3d4cf1c230c1ea21c6197a6d912234478c3162ba95a3d42349b2f4588ad3f59d)))))))
(br 156
(ke 5 7 0x19917a0e119930ccd0cd574db33a5b47b86dace5eaca0db2ceae8d59672f4c5)
(br 142
(ke 5 5 0x3aada9615d4574c505496ab6aea674314c117b2342ba628f72b559)
(br 174
(ke 3 5 0x2f662cc35d4708db)
(br 98
(ke 4 5 0x6f9626d8f52265d45ed59)
(br 186
(ke 3 2 0x6d96a618f5)
(br 122
(br 184
(ke 3 3 0x16b3565ecc3)
(ke 5 8 0xb68152c48b95b4db1e617a11aac98933c19ace84497a344674cd6442e4669136f45a97b5b4c3))
(ke 2 1 0x5b4cd))))))))
(br 163
(br 154
(br 122
(ke 3 4 0x7eade4cc7eadeb397b)
(br 199
(ke 3 5 0x1fa66d672dab795b)
(ke 5 8 0x16d0d3adad599f2ce3acbd1face818679b029983f4674af17ab395b5d43145698b1670c9166c59792f55d)))
(br 142
(ke 5 8 0xb78b7ab25ec585750bd9be3acd699f314b08c5b6a655815745bcb5)
(br 122
(br 186
(ke 4 6 0x334bdb16618bdaeeac989)
(ke 5 7 0xc31869996f2f60ad9325eb4a0c3604b7933335590bd98633a605330e4ab233a625675bd6d))
(br 90
(ke 3 3 0x17b3027096f)
(br 98
(ke 5 7 0x2f57530c5886055d3bc56dab1425bcc31626f82f56f181574db)
(ke 4 7 0xdb19231e608b9189186c5aba5dc30cbbac25e8b1))))))
(ke 0 0 0x0)))))
(br 158
(br 122
(br 178
(br 102
(ke 4 6 0x908b5224c315640b323244e455d751b15ecbd)
(br 100
(ke 4 4 0xce97528625c50d6f76d99)
(br 92
(ke 4 7 0x2f6d296f6a459db1157644c4975)
(ke 5 7 0x4c91a2dc62d396cc5b85bcb730cb518759c0c34e4810d2b120db5bd75175187695392f4a1))))
(br 172
(ke 5 5 0x4689c96e2648d2f4508611325e98634a56d912f6b78674cd55cc9)
(br 186
(br 94
(ke 5 7 0x18661b52409773345b82dccf51c408da2d48f30ca10a112ac485096e324c3ade2a42accd54c6e567)
(ke 5 6 0xbaea8b72e43246196a081664cd0a997218654854999325c5))
(ke 5 8 0x3f58b1770b70b50b52f48f30d3913916a62d8919a264c31872f45585596a325430c3a7262567))))
(br 112
(br 178
(br 174
(ke 3 4 0x35234a50b125e8cd)
(ke 5 7 0x2ae669a5254c38a119a589364685f96a3525097a9c87e89c97a1fa9a9855bc2f589))
(ke 5 8 0x574bd2ba5bc2858d5645756d2b40ceaba5092a32da5050abac284e56d2ae614b5))
(br 117
(br 94
(br 90
(ke 3 4 0x2a48726c508bf)
(br 80
(ke 5 6 0x2ca5b9755bc112ba82dd6f594971851a95955d17518959539)
(ke 5 8 0x7f17e25c6189890e24c136b291a12e5b82ba644db15d24c9b0b92dcc9)))
(ke 5 8 0xfd16aba824cb91826d8b91622dc649421262dc6496ab28cb))
(br 119
(br 101
(ke 0 0 0x0)
(br 94
(ke 5 8 0x18d5bd3508d574bd9850449572f666aea18718f5bc8d18f5ed65157157594644ab9655bc1764a9655ecc9)
(ke 5 6 0xd298217b2424099a2ba6485c8b10b112a6486d99910a58aea668618498cf23c324cd2b557)))
(br 94
(ke 0 0 0x0)
(br 90
(ke 0 0 0x0)
(br 111
(ke 5 7 0xab5b4ba83a986ab95a0c3564ad2ea9a94219130c64aca1621422143aaae112cc94221464aca32ccd)
(ke 4 5 0x508b1594c49a55945ad57304284c9))))))))
(br 154
(br 156
(br 90
(ke 3 3 0xb6b0eb3975)
(br 122
(ke 5 8 0x16d6356f2f6ac818e5eab2c88ab90e2f659c95062d572f6ac99e0fd5e461d650bd604c6830d915b4db)
(br 126
(ke 5 7 0xb136cbd6745caca644c086444697a08536c1915bcdb2f4a10e12b579)
(br 94
(ke 5 7 0x644c7aae32255d8d1912eac38c70db0c32dac88b73ac2f2634a12da17b2855915b694e1)
(ke 5 6 0x55cc316e33c30d752b4316ababa628ae9d60b1284e1)))))
(br 171
(br 182
(br 90
(ke 3 2 0x873242b4e1)
(br 98
(ke 2 2 0x2ea6588b)
(ke 5 10 0x5d4384d50975d4ceb025bc6a822cb937d910bd3246446a91a0b11aa322618cf37c7095a322564f5)))
(br 200
(br 206
(ke 5 7 0x98ae2588cc8b8b1ab7856833d8d5bd593921923825eb023aa28575)
(ke 5 8 0x2f5590b7b1a1fac0aca0c925da92f45a8d51beba85c4df0ef5d4ad))
(ke 5 6 0x3461bed4aea1425f96b57462d812ea18b6056536c6059d2856f15d6645758162c2343d58b63559)))
(br 183
(br 161
(ke 4 6 0x10e284c59713d4db3020b6b32634b159428575)
(ke 5 9 0x1ad17a568bd674c885e9815b5bf16e2f232216eb69b617abaaa65646b4ba99d07eb02a998d2ba564a1))
(ke 4 4 0x1925e45d55333e5ecc317554d81))))
(br 156
(br 174
(ke 2 2 0x153314db)
(br 122
(br 178
(br 102
(ke 5 7 0x813f4ab9422ae26c5399e0a136cab16e2ae1fa55cbd9022dcc3)
(ke 5 9 0x5a8db0bc9fa604a12ce634d29b65e86b4e698d6a575))
(br 182
(ke 5 8 0xc51523355733c4382f4cf15aac8930cf2ac5b85e8b785eaaeac9750fd59c55ccd1672d4c3)
(ke 5 10 0x6b46445e4db18d6444aaa61b6564c32846a4c8ace08730cb52f42046d8bb97b16a5e82dcb530ccd)))
(ke 5 9 0x17a71428599156408c78b759c3346a4b397a6d8ceb5ab286d86dacad298d)))
(br 161
(br 142
(br 112
(ke 4 3 0xe2b68b69aac88ab0cd25565)
(br 111
(ke 3 2 0xba962b28ab)
(ke 5 6 0x6a575142186ab8bd17531e32466aca2a62842842555930c30d7559421cb52f4165284952dceb)))
(br 126
(br 182
(br 92
(ke 4 5 0x1712c4c916a908588d5334484588cd2f43d567)
(br 213
(ke 3 3 0xb1314b50c32b448493)
(br 90
(ke 3 2 0x14e7091e324f5)
(ke 5 7 0x6a85e9862ca192629622ed63162354b294eab844aeaeb8ba8f52b45d447d810ab5bd53))))
(br 178
(ke 5 6 0xce96263cd490e64aea10215630cc9334b3979322b197928453aae0bb58d751535bcdb)
(ke 4 7 0x1ea618d51b62f42e45885c8a12f5910db2243d4b5)))
(br 182
(br 186
(ke 3 3 0x694c3324ab2d4664d5)
(br 179
(ke 1 0 0x121)
(ke 5 8 0x1571aa0892b4c30d298169c31cab98d594db2b46a8c9156186354db16acf85a856b8a2642d5891b690959)))
(br 198
(ke 2 2 0x2ca2d575)
(br 172
(ke 3 2 0x1922f4224cd)
(ke 5 9 0x6a56f2c660419212a5099d6a45baca1762a4b52f5751b10b50b70bd36c618ab5942dc895d4cd))))))
(br 163
(br 174
(ke 5 9 0x15717a605cd16f1ab604bc9425ec3846f9aa2ce354c919b1425ec59cc95d42ea3559d0eb47da5)
(br 142
(ke 5 5 0xba9570bd5bc55d6f34eba97b5646046297a6956f0b55d56d)
(br 126
(ke 5 8 0xb965c63d611ad3322de61989162d5aea19a724baaaeb697b0c335634a324708b55b581)
(ke 5 8 0x16717a186192ab861b222d4cd35a16ac4b36669915d4d28ba99d5bc2aec88da3ac5bcb530d815b430d7b))))
(ke 4 5 0x16a3546d8c09ea17ab28284669853f55d)))))))))
(br 100
(br 185
(br 154
(br 171
(br 186
(br 106
(ke 4 4 0x2da574f32cc6384998632ced)
(br 169
(ke 4 5 0x758759de1fa6d9e63b4778eb32c62ccf)
(ke 5 8 0x6743cd6f2be1465a9d61fa3acdb2f61d65bccb66c5f95f2ba758fd0953bc12e7e9b62d666ca395f3b4c3)))
(br 172
(br 174
(ke 5 7 0x19e518c132c778578659667583025195a6547d59d3846557b)
(br 182
(ke 4 7 0xaf17733c3acceb7e5190a3924e89717b3046fd6f)
(br 230
(ke 2 1 0x1c96756f)
(br 206
(ke 5 8 0x7085e99632632232c1d6e0ba6c08dfb924e8df96230cbb8778eb74d8112e1e6c9828c8533dd5)
(ke 3 3 0x63bda28db5)))))
(br 200
(ke 5 9 0x674cf859cfd1da2b46ab9266466c6195371421467b3a518db0bd0850852f59d15a5f831cbf3556d)
(br 207
(ke 3 3 0x5b4be977574e1)
(ke 5 7 0xc33845f8cf2e26044b8731c2b685face2ce33a3f4e11aaae9b61b60e11966d9777257d)))))
(br 153
(ke 3 5 0x1752bcac8eb1dea195b)
(br 183
(br 161
(ke 5 5 0x6555336ceb54d6d32ac8875abeba8baace3325b565)
(br 169
(br 126
(ke 2 1 0x181604db)
(ke 5 9 0x254f51422f45b4872ba5985989736c274cb0b35d43b43155d1752f4b73ac12e2cc314b73acb5))
(ke 3 4 0x5e89716e30ceb)))
(ke 5 7 0x2ce2ec234b297e9d8565a733abb8d585fb3eaf9d62ea61cc7))))
(br 118
(br 159
(br 174
(ke 5 10 0x95385a517e2a4778b32147087092aca86151d32c0b71cc3ace1196c196731432cd5)
(ke 5 7 0x2be8e947584afb5a33a57d831aa5a8c71e62cc31460ccb28c56d854bd6d))
(br 161
(br 93
(ke 4 6 0x17ab09812f25c4354b592f186ba84bd7518e5b559)
(ke 5 6 0x34a1832cd953ad6115919a28c28ceb5b4cd254eb18e2a43acbd0eb28d75))
(br 157
(ke 5 8 0x19328c30da71830e167da52fcaf9d61593ad7b18709518aaf8d52ed5d)
(br 163
(br 153
(ke 4 5 0x3ac142ba98617e2f4b708d2cceb0f530d6d)
(ke 5 6 0x18a2cc5f867946598a317e33d7555c5bc5e97e2cc2fd6f5b4a99664a92a5098625c851425f8a35d4eb))
(ke 4 4 0x2f59132aab8758cd5745b585)))))
(br 122
(br 190
(ke 5 6 0x7255751ca3baa759d6a3b4a33aaba8e669750eb4cd59)
(br 182
(br 161
(br 104
(ke 5 6 0x2a46a8f71b4d48dae292eab96f2d22a59d08528c68575)
(br 86
(ke 3 3 0x1e67799a1a7354c7)
(br 89
(ke 5 9 0x85036932469592ca2ca36b3a7583dcb29b663cfd0eb5d421ccd0b28733345d8b295e31cd5)
(ke 4 5 0xa912e28ceb1aa2de59410a518992e4db))))
(br 163
(br 180
(ke 4 4 0x12e2cdc133c7585e99ace91f)
(ke 5 10 0x33c5799a618db1eeab8d38628b355c322abb3a7587b8abb222d53f0b34cc6746aaf617a6b575))
(ke 5 10 0x19336cab85dad61b6af8b70758d61b6ab862acace91f16b2cc1763ad5f62d3f)))
(br 178
(br 161
(br 102
(ke 4 5 0x1692549710eb783fac623eb49b6142254ef)
(ke 5 7 0xeb362518eb2de146bd9696742c6688eb19d5bd750eb0a131c7785d8ba96925c6756f36cfd))
(ke 5 8 0x16315f0a325c639b67e875abe3f4639b65e877820cdb57ccd4fcac953))
(br 194
(ke 4 6 0x2765093b36ca99fab4959)
(br 161
(ke 5 5 0xb798e25c51ab23bdad5a4cd0ef0ef6b4fd3bc5a97b2a64bcbd)
(ke 4 7 0x951de5b8ef335ad1fa1b65e825cbd3ad47))))))
(br 142
(br 159
(br 178
(br 112
(ke 4 4 0x953ac644af64d43214ae94612a28ccd)
(br 123
(ke 1 0 0xeb)
(br 119
(ke 5 6 0x33a34a9784b9962eceb60c50c9095e0eb2ecd89763f5432f2c884a8284bb674cd)
(br 104
(ke 2 1 0x6959d)
(ke 5 11 0x1432de694ae95f1b12be9086755f286c884a96e0c54ec9716612f37e3f94629cdb15e2dc1b67597e7e8cd)))))
(br 174
(ke 5 7 0xfd3bc7eb2a1763f4c536c254af9572fe758c18a3315c50c512aca85fd832d6c29c20b33f4d5)
(br 182
(ke 5 8 0x17eca8cb3ac778ab94736c2be758af9961466d8e13143ac658d12d43dcd5)
(br 112
(ke 4 4 0x6544a9ad36c5f85f9d62bd85)
(br 106
(ke 3 4 0x274499b67e8c5)
(br 109
(ke 5 6 0x13b1ccbb10a4e8bb314669de08519ae29953f451c24232d5b315a5)
(ke 4 5 0x27660cab8b70c132a1ad3159d51ceb)))))))
(br 157
(br 174
(ke 5 8 0x15e708cf8bf67c60d1f28c4a9d633e6d870ace1c22542144a9d6156254ef0b7354f7)
(ke 5 7 0x1c4ef67595314eb3223dd476942c6ad8a99d6c2ad22b61c23dc384a1b22b1aca07b8d5674d2ad25957b))
(br 163
(br 180
(br 186
(ke 3 2 0xdb2d4b7254eb)
(br 106
(ke 1 0 0xf7)
(br 98
(ke 5 9 0x6d8428a16742fd951cc21450b4a2d45657b3ac3ace1)
(ke 4 7 0x5b8a31864a9c236c33a508b30ce96e4a8b53ad95))))
(br 171
(ke 5 6 0x1ee6dac2508bf1ee1d6778db5d43bc3acf71b635559)
(br 189
(ke 2 1 0x7b975)
(br 183
(ke 5 6 0x5b46546a95e16ece95eb0b2a564eb0ef1b612e294508953ad75)
(ke 4 7 0x36c604315a533a2557536a302ca993584eb)))))
(br 119
(br 186
(ke 4 4 0xacaf6d596f2dac884a8ce9955bd65)
(ke 5 7 0x34a2de4aade90b2a5ed6115955c214b79575b412a1d6c18cd5bd65))
(br 109
(ke 5 8 0x14a1c262ac655cb7b2a564d28e9aea0bb5bcabada1763acc982ec508973ac664fd5bd65)
(br 106
(ke 0 0 0x0)
(br 117
(ke 5 6 0x5bd9128c2dd210c533aac8ff1862dcc55b460c5bc66583254186b1ab2b28578c784a96e59863d6528575)
(ke 2 1 0x5bd65))))))))
(br 126
(br 106
(br 99
(ke 4 5 0x36cb4aca1b65c56d29d43)
(ke 5 10 0xa397e334428a7294cb4fca989f98515f5753b28e55c9715b2da4e817d432ecdb))
(br 117
(br 157
(ke 5 6 0x31e5a4734fd91306b297d13f15f36c36d9f1653dd5d)
(br 169
(ke 4 5 0x14218ab697518ab68a116f59543)
(br 159
(ke 4 5 0x1262c45fabe162a381fca31652cc073285652fcdb)
(ke 5 11 0x628b797ed996d1752fd6951c36d630db31e5dd651651b62daa3abe2d2ad95d07ba8e36d570a3ada30d33))))
(br 112
(br 174
(ke 3 3 0x6db0a5953f)
(br 180
(ke 4 4 0x30c4284bd3f61433aad9422bc2f4a750d65)
(ke 5 11 0x2144e8a194618ed296d4fc28697b2661cbd8a1ade54c3229fa76b28a3afa27e5b585)))
(br 123
(ke 5 9 0x9784ed3f6456d64c9f96f58c27e9dabab289daa651cdb)
(br 109
(br 163
(ke 0 0 0x0)
(br 157
(ke 4 8 0x1a56459319a0de518a75953f13f57459563)
(br 169
(ke 2 2 0x5b4b7965)
(br 171
(ke 1 0 0x191)
(br 173
(ke 4 5 0x4b8c72ca628a11cc33e508c528c59563)
(ke 5 8 0xb08655915b5431b30735843156314629c7f28c63ac627ec996f50d6516530a3155d))))))
(ke 3 2 0x32a5d42ed65))))))
(ke 4 5 0x16e7baf657d3b316b48f32da57d3f))))))
(br 175
(br 117
(br 154
(br 183
(br 91
(ke 5 6 0x32d9135e31553062aea254bd19d0c55d4c30ba97a3d543)
(br 190
(ke 3 2 0x6199d4f583)
(ke 5 9 0xbd0de21c2148f1be31c5f8bb18e5e95309b18e7a85faaedf84798627a0c121c3f89754ccb)))
(br 189
(ke 2 1 0x61983)
(br 186
(ke 4 6 0x27a18a5f49330ca1aae1a930261d791af55d53)
(br 192
(ke 4 5 0x2e55728660c574c898354c60dab)
(br 207
(ke 3 3 0x5dd571262763d4c3)
(br 213
(ke 5 6 0x5f4ab979316ae97d4f45b5910ae97d4f454c619b6c3983)
(ke 4 6 0x126674c19a9332b69711a9332ae8645975f557)))))))
(br 158
(br 122
(br 186
(ke 5 8 0x37234e19d69d6f2fab78a116e2caa1bb6cc8c886bda71af5f59916e548b78249762a4bd)
(br 180
(ke 5 8 0x5fdad214ce8fd0955bc27cce8215c533a4ab4a13e5a8bd)
(ke 5 7 0x8556410aac99d5bc684204b7214ceab2d2833ab78c392e2ed995946757d)))
(br 178
(br 174
(ke 3 4 0x12a675a92f467599)
(br 90
(ke 4 5 0x933f4b713e2553124cb796e1265d97a4d8cb)
(br 94
(ke 5 8 0xb18ce98b5a42dd6f214ba8c5b52286b489fb3a428d499d286ba8898b7a86b0877961305a5)
(br 74
(ke 2 1 0x852156f)
(br 82
(ke 4 7 0xc5a4217625c639427e8c10a15d599)
(ke 5 7 0x9717211e25cbb0479025b85f93e42b72694ce862d21644d482dc5d8bf21599163614a1))))))
(br 186
(br 171
(ke 5 8 0x37d9917a66ca9b225ec58d7d19654854cbd332b795d)
(ke 5 7 0x1a12f6152c88cd92f4c4bd0b51912ec4fa86d58528bd0bd5759d))
(br 210
(ke 5 6 0x1435a4c118b58569286d599758d3b0bd1fa50898996196585915a460d5d254bd16f2959d)
(ke 4 6 0xce9da33a7e84299d18367485574bd16a276714a5)))))
(br 142
(br 186
(ke 4 4 0xbf95730c28450acaa985b9532f543)
(br 157
(ke 5 8 0x42b22186cfb0a5f4d285f93f2c61a5095605634bd650c297eb095d)
(br 169
(ke 3 3 0x2ae285915bd65)
(br 163
(ke 4 4 0xb7126d2aba55c6949315d284c3)
(br 171
(ke 1 0 0x165)
(br 172
(ke 4 4 0x674c5674b18cb674936153f)
(br 174
(ke 1 0 0x183)
(br 178
(br 159
(ke 5 11 0xbb1b309f12a284736ada90bb24c6bcbcb02c1850ac618e2ed430bb2c650cb7)
(ke 4 6 0x2ed2f1862dc50ade1a528563))
(ke 4 6 0xbd12624d8f302c299d28616a16a1692dcc54fd6d)))))))))
(br 126
(br 159
(br 174
(ke 2 1 0x59583)
(br 73
(ke 4 5 0x6d8b4a5eb198ac18c71b6b28a9)
(ke 5 5 0x1432de16227d6d6a5655b4df2dabcb4a5bc5956d675831692ca58d85)))
(br 157
(ke 4 6 0xb086052f33aab963645650adad2c295d)
(br 174
(ke 2 2 0x33a50983)
(br 161
(br 182
(ke 4 5 0x12e2ecf52a65a48f09f1865c8bd)
(ke 5 7 0xbd0b91421be4f89793e30c589426385bd532d26d85082f46d942b79632ed65))
(ke 4 3 0xba8b69eabc96116f5b583)))))
(br 122
(br 182
(ke 5 10 0x199162e28d2b3a9f82e543604b1827d435a45bd57042899605530c08b4b4acea8e1692d4a38a196e54d75)
(br 190
(ke 3 3 0x30d694ecba957)
(br 194
(ke 3 4 0x9f8bb2ea5e93b)
(ke 5 8 0x4c8a19760bd51c16a18ecb98f25c5daca5ea86ba85d42d2a193f69460ca193b17a5daca6059d))))
(ke 5 6 0x2545493f714b52d53f5749db4a3025bc4ed5d6142d57d0c315350d75))))))
(br 111
(br 157
(br 177
(ke 4 4 0x15d4f48eb0a1b630e9eaca1b6574d5)
(br 174
(ke 5 6 0xfd17967cceace9a86d8ceace2f6ac98a30e5ecd50c38768fd2ecc30bb35585)
(br 159
(ke 0 0 0x0)
(br 189
(ke 4 4 0x13d594b4a7a5a5470c52ecc3)
(ke 5 7 0xc293d05c5ab3f5651534742e29ab0e44cc8aca30e9e88e9352cabeaae30a4749a86acfd59581)))))
(br 101
(br 159
(ke 3 3 0x628ed1fa2e23b563)
(br 154
(ke 5 8 0x16f5bca996d3221869e8508c516d322a9aea142acaae2b255d7b)
(ke 4 7 0x27c549fa509310c359c3f45d5672953d)))
(br 80
(br 154
(ke 5 9 0xc35ec67c1b6a986da867e97b6042a67e8b2afa644ce86095a3b57507692e9e85fcc0b3a5d55930d57)
(br 178
(ke 5 9 0x664ae99d0c3304d998662c30d631632ec9f840a860c74f461d532acfd0a19b62ecc5)
(ke 5 6 0x28e4f5750acaae4f55d2ea61abaa393f30a156908a930cae9854f4fd)))
(br 171
(ke 5 6 0x165644b6a6a7e93d13d3354307eacab185d53d44c5946457b15abeb5635a6a2ca644be97b5bcc3)
(ke 5 7 0x16f4d459c9095d69ccd1532c6172619fa9e821466ade58d430ab0908fd36db31fe42b0658d3f)))))
(br 112
(br 159
(ke 5 6 0x1a52da659832a46dac631d851a50c76155d07e8e61361423996331d65)
(br 63
(ke 3 3 0x1632a64d4c7)
(br 171
(ke 4 4 0x1b6cea7ab28714f450cdb4d4c7)
(ke 5 8 0xa19650a1ad213550cbd28627a61aca0fd595535bcc709a98eae85b5431874f563))))
(br 118
(br 101
(ke 5 7 0x17554cb525d631631312ba25eb7a7a5d84b8a9a6a2744f4ba96aab82ec7e8b524c4bc4f4bd58d3f)
(br 103
(ke 3 4 0x11b13b23a5753b58cbb)
(br 93
(ke 4 7 0xbd6953d2545753b13b2d44f4619753d44ecd5)
(br 97
(br 141
(ke 4 4 0x28eae975674be97555c5d543)
(ke 5 7 0xf505f89527cd52b22deba9ea2de2daa1a3e27abd89331c157354971435d563))
(ke 4 6 0x2ea24d3d3d5531eab7a8624cab31c44cbf)))))
(br 119
(br 93
(br 157
(ke 3 3 0xcf98650d69)
(br 154
(ke 1 0 0xc7)
(br 161
(ke 5 6 0x2d26696d066ade7e84fd654744fc169594cd5bd3d04f9ea236668c8ade59575)
(ke 5 11 0x13f0b797b33e2ea6397a0c710a66810a66aca5b51d2f631cb496d334cfa7a18eaea7e17b4f55960c334c3))))
(br 141
(ke 5 6 0x59462c9736cfd23aa1836d65066acac19850c75753f)
(br 159
(ke 4 7 0xc11ab60cb29b632c97165306668c7)
(ke 5 8 0x1652944f49533450ca10b28c08e6a193d2f67a87a9561650bd5953d0c14d55309f50cdb09331c97))))
(br 122
(br 109
(br 99
(br 158
(ke 5 6 0x61c26d6f2ae2de25c98aea0cd55c34e35eb28e2b79861424c5911915957516561d63)
(br 154
(ke 3 2 0x605655bc55d53)
(ke 5 10 0x284fd2da60ccc96f3066056517213e1635d5655a45a45cadaa18b28cb96f50cbeaae1fa5b553)))
(br 93
(ke 5 6 0x9f67d4313b143595690b6ad29f838842b5a30d3d13e5945a56d50c9a8ba9654f4fd)
(br 159
(ke 4 4 0x2865bc549fa50d651435b41fc3549758ccd)
(ke 5 9 0x548b493d2da14e669865f430d6509f50d570be99a5b45a53d58c97))))
(ke 5 7 0x2c6668594cd46c1faa19761766584d8953342b56d50c19a5da7e4d4c7))
(br 101
(ke 4 6 0x305634fc629a325c2f5532c6ab91b)
(br 98
(ke 5 8 0x30a2ba4fca913eab8b29861cc30cabaa62ca9d8b4a7e4b85753b143594bb)
(br 95
(ke 4 5 0x1632156528e17a2bab2a7e2c630d57)
(br 80
(br 154
(ke 4 5 0x1535bcbe8d4aba2a6c0aae1435bcbb)
(br 178
(ke 5 9 0xce9572764b84bade09760d3f2c62c62c6a18575a94f4c716308134e9e97627a4fd85)
(ke 4 4 0x755d53d27aba88557458ca5)))
(ke 5 6 0x934fd435945955712f2ca5e825d574ec3022ec2c47f50d63)))))))))))
(br 158
(br 112
(ke 5 8 0x13b334ab95a604b084ab4a36a5e96a0b396a568fd2bac2816ad69fa67565)
(br 111
(br 186
(ke 3 3 0x2ae4d99a5941d4fd)
(ke 5 7 0x4d81d4c10bf242428bdaba6684d95a306d995b30e619852bab5827d872fe9d98f594fd))
(br 117
(br 126
(br 157
(ke 4 6 0xc395728e33aad98538219d5955d)
(br 163
(ke 3 3 0x50b3a7a8b5)
(ke 5 6 0xb72b65bd572babb8ad98115b3d4db1572b62ca6db366fc652842fd5b0edb26d69855952f)))
(br 94
(br 186
(ke 5 7 0xad9832ae36ea3a8e64c5dcb725e60cb290a30656cbb)
(br 96
(ke 3 4 0x13eaeb0a142ad8b5)
(br 176
(ke 4 4 0x24a860e428e4da8e66c21577255a5)
(br 90
(ke 1 0 0x143)
(ke 5 10 0xcdb4a4a8a18cba8662c5717b61c2ccbf2b6b284682dc95165165a516550d9d1592c64ecce95b61485)))))
(br 142
(ke 3 5 0xceaf6b292a2d455d75)
(br 78
(ke 1 0 0x185)
(br 90
(ke 5 7 0x1470a39365856d1825d5650f52ec7a91abb83056560c2553b50c1824a8a3aea584b7)
(ke 5 8 0x5d0adaca0f495674589e660c60cb709f3369d84689f0b7255470ef12a27d7721466575))))))
(br 109
(br 126
(br 122
(ke 4 5 0x61b8ac7aca6b46d2841f4b1)
(ke 5 8 0x19b5741d42ec850ab56cc78ab96f20c6759330658cd9b5e2ba28d8b61d650a118f1d575))
(br 119
(ke 5 6 0x4ecbb254304a192a4b89d9765e82f5750972144ab5e61d653342ecba8ba99a214f5)
(ke 5 6 0x2ea51cf72ea2ea2f56550c4d8854fcb789f96f1c4ba8ba8bd5b4f5)))
(br 103
(ke 3 4 0x5d88518e3cc2ec93)
(br 97
(ke 3 3 0xc15944a8f5)
(ke 5 6 0x42aae2dc23410a47aca5787a88131c17a4a8baa863062eea192f4fc305596bd651433d4bb)))))))
(br 142
(br 157
(br 119
(br 194
(ke 4 7 0x60c758f763d532f667c18a24d5b4fc30d7f)
(ke 5 8 0xeb254d285f8c598336d5d3144fccd1762b6584eb25455ca9b3218aaeb2a3626442f57915767565))
(br 112
(br 178
(ke 4 5 0xbcb3210ac2842aba10a4a99d)
(br 90
(ke 1 0 0xbd)
(br 194
(ke 5 7 0x30215ac9aa658c62946518db1864e8628bf3ac4aab630e59d5d)
(ke 4 5 0xeb15e6946f9b66fb062c2b39a5574c5))))
(br 189
(ke 4 5 0x33ec98c2ac22ce6454715d3dc574d5)
(br 98
(br 117
(ke 5 5 0x4bb0a5b8bb254614b318712aae885614ce9a51a5574bd)
(ke 4 6 0x6d8df1766d98736c51aba10a5e8ae985354fd))
(br 126
(br 117
(ke 5 6 0x4289d0fa2d4614b28b52ba598428db17aad95d614a1)
(ke 5 5 0xce88559ca9b0a30a575650559aa7bb3a654355a50ae90ac285e985594db))
(ke 1 0 0xeb))))))
(br 169
(ke 4 7 0x1d655c284f711f37d951575b437cd50eb1de37d75)
(br 151
(br 163
(ke 5 10 0x3886cc49b2617ac1936758509de2f65e895166758e1075b266d98a1b615e2f4c99d6ba8d5)
(ke 5 6 0xd2b02c198f0214eb2cd590eb306b287098534a3542dc5d9813ad63))
(br 106
(ke 4 3 0x32cdb2da6da8e28e619572bcdf)
(br 163
(br 186
(ke 5 5 0x33a3bcab8db0fd1de5e8be90a254b70bd2842f42f49564ceb)
(br 98
(br 111
(ke 3 3 0x47c469866ccaf)
(ke 5 7 0x4a8498c363c9f95728cdb19e1b61426184bb265197a2fa2dcb30c197b654953ac3ac61830ceb2bcef))
(br 202
(ke 5 6 0x199214c89913847792a5b4851de38447c7792a5b5610853ac5784299a25d930850855ec5ed9328d9d)
(ke 2 1 0x3dceb))))
(br 91
(ke 1 0 0x18f)
(br 127
(ke 4 5 0x6c46f99d2da2ce306284eb314314ef)
(br 193
(br 109
(ke 5 6 0xbc9a52ba5b4ca855aba428428bd56c5747792ac28518574851653f4a10fd59cc5)
(ke 3 3 0xb29563bc66aca314df))
(ke 4 6 0x2d63044a9662cab19b60b35acab)))))))))
(br 126
(br 157
(br 174
(ke 5 8 0x1651c23ac1d4f70df15b594cd18b32a10ac29b659c1be5184f8c32a66d98a09f1834fc6f9b63dcd5)
(br 178
(br 194
(ke 3 4 0xef25e61c61953)
(ke 5 8 0xc58c5875af61d6bb8da8bd6459d2fe62d577741bea186f8a9946c58e21de3265c464d876755b))
(br 194
(br 169
(ke 4 4 0x4bb264bceb61c63cf7314c38d536c658c359cdf)
(ke 5 8 0x4f983214df2c467cdb0eb30e618a12f4708ef0c336d2f56c37c618b335430c36d2f15b35563))
(ke 5 9 0x37cc325e704c3ab612f56d9d3161b637d672c22ce6d4cc8bd0f570557))))
(br 159
(br 174
(ke 3 3 0x59ad623ec1965)
(br 178
(ke 4 5 0xa1ad650cdb6cc645630c8ac6978b7)
(ke 5 5 0x3d4c19a560d474bcdf60c36d6b61430a7a8c29966a96363cc196b18351d95)))
(br 163
(br 182
(br 111
(ke 4 5 0x32a8f9462ac6195e5d4214d5)
(ke 5 8 0x708ef0f736cbf16e2d42dc5fb321724095d3ac2fc6d8e128c18a5d4eb1ee36cbd))
(br 174
(ke 5 8 0x5eceb1b619d1d642b0213e8fac21b6b3b2a1ee2bcd5)
(br 186
(ke 5 8 0x13e62b3a6f8758df55c55c931532f20eb5e58f0df674a10cd12e7a84bcdb0a13acbd)
(ke 5 7 0x1626d8c33bd8136c3acf5694bb86d8f50af37db51f5171315950bd1ea3dcb5))))
(br 182
(ke 5 7 0x3ad773846d8ef1d61566faa60c51d68f8f560c09754ceb1b65dcbd)
(br 178
(br 94
(ke 4 6 0x50b5e3064b9773ac668759632de55cdb)
(br 109
(ke 4 5 0x6457119366d8b32e5ac6bd634bc6456f)
(ke 5 9 0x41976166d7a5e27cbb8c89bf142619d61ee6a87585098e25e618ab384146618ab16f5acdf)))
(ke 4 6 0xa9aeea999a59cf533a1b63bcdbaae0c355cdf))))))
(br 122
(br 182
(br 163
(ke 5 8 0xda6a8d12bc50cb3136ce86d2ea2f4cd16a1a22f4eb)
(ke 5 8 0xc385bb3ac79830ad2a65d4334d54ccef1a236c6a86cd9f5d45659d30e0cd5ecc396f2ad43))
(br 190
(ke 5 7 0xad9d63bc5d4eb1a2578b505e9973ac9751c3bc15a5d59751d57)
(br 194
(ke 2 1 0x1536753f)
(br 186
(br 102
(ke 5 10 0xd68bd3bd470b8ab2594cd9956749f1653bc56477b5a35acf82ecef2f543)
(ke 4 7 0xc70c9aca5d9de2ca6d97aa186a8970972f547))
(ke 5 6 0x9f9565c5431b63bccd0c513f5641de9d97b56c27e2dccd50d9d)))))
(ke 5 7 0xc5136bdaf6629e657a8e1b6306314f34fc314618f34ec51c5ad3b13b5ecf7)))))))
(br 175
(br 90
(br 118
(br 101
(br 158
(ke 5 9 0x5d45f4bd1632eac29891a517a694812fecc84fda55b4c889f8bb2f637230d6f6145bd894c44fd67)
(br 159
(ke 4 7 0xc28668934c4b18c0b062c6bca5e59d6d)
(br 169
(ke 5 8 0x605c512f6156f0ccadaab85b4cd16d615632724d46645e96718a4d575)
(ke 5 9 0x6285097e2f259c628c530c638815b426cbd26a0c3335574e455d3b))))
(br 103
(ke 5 10 0x30d532ae4f417eb689aaea4f55715758c55d3930c8b05d5473349ca360f51269c93b0f558cbb)
(br 102
(br 97
(br 80
(ke 2 2 0x2f4548fd)
(br 122
(ke 4 9 0x3326e462aea644c69794e4be85489c9122056d)
(ke 5 7 0x16d5d4b093946d1f04d58c11e8f85d4c51dd570baaae2c227a19d7526cbd)))
(ke 4 8 0x5b85bd531ea605534e49f9564f4c707a8f2284bb))
(br 106
(ke 3 4 0x55c972de618bb)
(ke 5 8 0x5b49a97d27aab96330c5849b14e6156d26a2ae9e89a98a758694c6a7217a9f93527a55cc7)))))
(br 112
(br 154
(ke 5 6 0x5badea993d0eb2fc67843aca5b42a53d55cc305e95628654d392ae1852c49e89530cc7)
(br 158
(ke 5 6 0x9d9d655c694c74fc669632ae0bf3ac50b665e9675f4c34e45b97d3ac558c35bd65)
(br 142
(br 117
(ke 5 7 0x16f3565fdc52fac08c184aade2de97aca2deb485a53f15b51da5)
(ke 4 6 0x5945bc5b54746c9f93f2ac618932ae54cc7))
(ke 4 6 0x1651472ca8d8c704998e5593f28e5f98514e254eb))))
(br 117
(br 101
(ke 5 8 0x16f0fd2c49a8bf2f422cc530c2a4f51570b12ca5a53f0b74bc595534741622dc304bd4c53d)
(ke 4 6 0x9711a5e93b1268e85e9430855bd35))
(ke 0 0 0x0))))
(br 158
(br 112
(br 154
(ke 3 2 0x63aba6f8b137d57)
(ke 5 8 0xbd19a1653ac594b198e4a828489b4a2ca498b2ac652830ca1254254bd14a7585298e37d85))
(br 118
(br 177
(ke 5 6 0xbb86d850996c286506199a4a869585182d2957272be8284bd5d4a5)
(br 171
(ke 4 5 0xcc9a1352ae96d0548cd30c1966198937d75)
(ke 5 9 0x284eb18e26a575832de528853aca127e2f6b39964ec32c32c509866f98f)))
(br 102
(ke 3 3 0x152348a55d4df)
(br 111
(ke 2 2 0x196618c1)
(br 117
(ke 5 10 0x4c4508a15d4a90fe2746509c9424a8c590a5e85e97d0bd5949d85e85eac65094a0c32f4cb)
(ke 3 5 0xcb2ae142b29b6608bd))))))
(br 154
(br 171
(br 97
(br 117
(ke 3 3 0x3b4872f46288d)
(ke 5 8 0x6797512e76821ca10d522cfd0ed2745fc8b1476445fd7d1a4658a39912845f4c88a15bcdf))
(ke 4 5 0x8b0ed21c399b63857319117d36ceb))
(br 156
(ke 5 9 0x1da0e161cc70e15ec3b4e08b90bcae6328911166197d2f44684698a758ac85eccb15b15b3153b30cdf)
(ke 5 6 0x8d1be33a34eb69752f41732ed7b0c35ed3b2ca6f86753b3ad5d)))
(br 118
(br 156
(ke 5 8 0x4a8bf9575f46e47911ab69a50cf17b2ae3ac8d06917a2357d574c50c71d62fac18c31be58d75)
(br 157
(ke 5 10 0x6744c57d5cc898c32ae3acc35f5c530a628950468eb3144a8254bb1862359d69469422d7b3555d)
(br 171
(ke 4 7 0x30c7593e4b8ba9be6198a11a5d51327e2da574d5)
(br 186
(ke 3 2 0x3565bc30cdf)
(br 174
(ke 5 6 0xb9a7e614eb6ad3f13f7142f48fafa694c513f13132cd5)
(ke 4 6 0xb0a7e5f411a9fab21d61d6d58b911a6a8c54fd6d))))))
(br 142
(br 157
(ke 5 5 0x3349f85d9de55cc32c62e66155d3ac14a314c3163354df)
(ke 5 7 0x17a66a7e17a15730c5bc314972f4d13ac4fc62a8e758a916331c4fd573844fcdf))
(br 126
(br 159
(br 109
(br 180
(ke 2 1 0x163614a1)
(br 213
(ke 5 7 0x2dcd518918ad4ae62e6b686296360c352d2b66b281aab9b4a58c594314932855d)
(ke 4 3 0x6152f5ccb1aca30658cd5)))
(ke 3 5 0x2e62ac658931cce1))
(br 112
(ke 3 4 0x95574d551cc2965)
(br 106
(ke 2 1 0xab8df)
(ke 5 7 0x142294df2ca618314ae98a508ab37c75a8e09730cbd0bd24cb9a8e126b6ae65fc6ad633153955cdb))))
(ke 5 6 0x2ac619be2d26d8b197618e5a46f8db4fc55c2d2234c337d47)))))))
(br 158
(br 102
(ke 5 8 0x28c2045b8cf1862f53101e56117a59b4a284952ca708df)
(br 111
(ke 4 5 0x2d61b4e10c7a8a469c27e885)
(br 112
(br 94
(ke 1 0 0x61)
(br 174
(ke 3 3 0x2b58534a4a965)
(br 183
(ke 5 6 0xc79025a985051d672bc950619fa31e594ab96a5082bd451852d4ad)
(ke 5 8 0x15e6b4b2830d65254b51fa2b42545acd898f2d58504a84ab02284b50953f5a5))))
(ke 4 6 0x7e9b61fa4a8b53042845b563166759b65e8cf))))
(br 162
(br 126
(br 112
(br 174
(ke 3 3 0xcb0ad5ccb592a214a1)
(ke 5 6 0x16707590a2bc8d10a6f96228e45b1e5ac6d37c4295a16b6146946156f254c78da36c6194737ca1))
(br 106
(ke 4 6 0x1165585f0e6429b6b9859cdb32c2bcdf)
(ke 5 9 0x8516f2c4c50951632d639ae630c2ba34aca62842962509b60da33e8f8b2ad61868b8ab0a136cdf)))
(br 106
(br 91
(ke 4 6 0x13ad28b3a7632cf7574b7897)
(br 112
(br 111
(ke 4 5 0x28e489592ca19d5656b1594ecc3)
(br 174
(ke 4 6 0x1592765659d51c498704bdb3ab595e2765ccf7)
(ke 5 8 0x8e84a8de31eb38254ad5646746889551caf18eb781bc4995e5b485)))
(br 98
(ke 5 8 0x2bca3af663cb9ace31cb286196537c9f8df2c625da517b5745d85fd6336d3b)
(br 182
(ke 4 7 0x37cb31be11a7ba8e578db07bae6498cb)
(ke 5 7 0x234059adece91a7984ecc3166ce91a2b4df19d27628e598f71bece8ad2355d)))))
(br 98
(br 112
(br 86
(ke 4 4 0x871866f85ad3b33a5cc8d2bd5d)
(br 216
(ke 4 6 0x2de63c8512ac2a3a10a12a5791a1b651cdf)
(br 206
(br 174
(ke 4 6 0x368850f32e630caf4eca39be166b98924685d)
(ke 5 5 0xa3254468df1366d9426fa665bc6f90a368368df0c72545d))
(ke 1 0 0x185))))
(br 111
(br 88
(ke 4 8 0x5096d0ce95e47c9dafa2faba8ad1b4c3)
(ke 5 7 0x23e2b4a15ac8d08d15a3491f30c2fa0d2569861753b16b06936d65))
(br 103
(ke 1 0 0xef)
(br 109
(ke 5 6 0x735cc850c14744f9769d92f1745d0e68e89f28412a8e95d59412e758c72de5b4b1)
(ke 4 4 0xb996f5f5653cc4ec46abab281c56f30cef)))))
(br 91
(ke 3 5 0xeb1464a95d0b52b4e1)
(br 112
(ke 5 10 0x332328798a32c618659986b1a760af5fd470b35acdf16b57428cb50af31eb795a08533a508b7ace57495)
(ke 0 0 0x0))))))
(br 126
(br 163
(br 106
(ke 4 4 0x6dae63986f87095e61893)
(br 112
(ke 4 4 0x4a942d28a12ce4a8b38a157595)
(br 111
(ke 4 7 0xb10508da458459711e4b106b4a122c690a136cc5)
(ke 5 7 0x4b97ac18c103acc51cd7336c12e3aca136cc516a61832a5092a1d630c5198a5d4ef))))
(br 91
(ke 4 4 0x214eb60c594b99b612e5ad61)
(br 151
(ke 3 5 0x1a55ccdb0e13ac668d5)
(ke 5 7 0x3846f84a8df2842ac2cce1334594aeae6b59632ce34a142ae8b1acac186289563cdb))))
(br 142
(br 157
(br 119
(ke 5 6 0xeb214bd0c0985384950b71762b655cf31866697318675866aae17130cdf0732ecc5)
(br 112
(br 174
(ke 5 6 0x5849515a694b286a895614146c48b09d6e099f2ce5855718737cc5)
(ke 5 8 0x1852ca5eb0a62b4a2d466ab634a12a75a8e0599aaa398537c5e451cd50cd314354df18959557))
(br 196
(ke 5 7 0xb1b0e619be2ec6798a27e34a7b8bb0c537cd50244574a136c5b98a2f4eb)
(ke 4 8 0x6d821c589b630cdf28e30cb99652ba6d8bd3acc5))))
(br 163
(br 112
(br 106
(ke 3 4 0xdf1b5992ba2ba4a8bd)
(br 98
(ke 5 7 0x51895214b78df19a17a215a51891892cec086189555d5d)
(ke 5 5 0x695a52f44a97d2d44a96a12a42ada2d44ab3257595)))
(br 106
(ke 2 2 0x18626cdf)
(ke 5 8 0x10a6d97a1de6689516a0d28e6b984e87330ceb36c2ae6199a0af30c23e619221a4608b137cc5)))
(br 91
(ke 3 3 0x1b63ac708d5)
(br 109
(ke 5 10 0x852ba708ef25447cab973187182c196b1cc4390a624638d298279942142b198a1d65e8d5)
(br 121
(ke 5 7 0x214cd16761495142c295d2b4284b396a7085accd1b359cd51851c5312ae8d9ace2e6574d50ef334c5)
(ke 4 10 0xd504ab4218a254ab13e398b32c62ba49ad663ce1))))))
(br 159
(br 91
(ke 3 4 0x17a32d8313b5ccf7)
(ke 5 7 0x1e62ccc58ac93b5e4b38b351c27624cb35ace10598b58af3cd3b0e159cc51831733cd6d))
(br 152
(ke 1 0 0x17b)
(br 171
(ke 4 5 0x2ee624ac8db66cca8ca9c25e4136908b362547)
(br 157
(ke 5 6 0x1471473cd7b0b7694b39795ec2b44a8af384f70db16b61c2bc67d793061675ecb351cdf)
(ke 5 9 0x2bc7bab267c2ccdf2da3cc3cc9b0c31e63843cd9f5ec5ec8d97a3dd9d)))))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube2_ : ClosedState 279 (0x34008900200000000000000000000000000000, 0x4a003600000000000000000000000000000000) :=
(br 115
(br 169
(br 98
(br 151
(ke 3 3 0x17f2f25b545)
(br 186
(ke 5 9 0x3056d2e6c7878b16316c38d5aee14208124c204795b44ea8a0975b46d8bd5045fd39)
(ke 4 8 0xf264d6d2e62dabf979514534b6ad230e60d5d)))
(br 94
(ke 4 6 0xc39a6574b52ae16d2756917530456539)
(br 90
(ke 5 8 0x29cd14d4b68934d4c916e13a5b4d35d42ee6485d4c92aeb68c39a69e92f)
(ke 5 7 0x538b90b314e284c10599826495929c5a4b91b65a4b93242e4b702156d5143c5353049d0c913a30495))))
(br 159
(br 193
(ke 5 6 0x2d224cb71c230e4997662862b02ad8c48628629b6b6862b023855d)
(br 185
(ke 5 6 0x6296163d7517525436c62d8f72424c6db3e0db2f591)
(br 105
(ke 4 7 0x16d654c0b3668c6ccc789cb12ad98b13d5ec56d5d)
(ke 5 8 0x16d2f614e595b30b716e2ec5c8c168d6d1c21814bc55db331493))))
(br 173
(br 193
(ke 4 5 0x5349c91a16e498e109c926504c5)
(br 98
(ke 4 6 0x4e45d8c124c24c5149b34cdb0bb92634d75)
(ke 5 9 0xcb16e3c4c91822d47086889c97a304830db29a5157319b16a1425e8274db63cd3)))
(br 171
(br 109
(ke 5 8 0x608d30b30b697a4d85e8c14d49d2723c89c9762724285d9822fa4d49d29a594c5)
(br 158
(ke 5 7 0xb53044d4699862f465da30c316632d770b50b530c598b513a6490218634c950c32f5b3)
(br 172
(ke 3 3 0xd11da4689d304254bd)
(ke 5 7 0x1a366c2ed770811860c36acca90ed98ca8871956cd731953562edb33146985ccc525545))))
(ke 0 0 0x0)))))
(br 151
(br 162
(ke 4 7 0x6294232c628709b6c78385ab30d6303146b38553)
(br 180
(br 102
(ke 4 7 0x56d63564c78bd58cc1a7e0c958d4d0b1a9a61953)
(br 94
(br 169
(ke 3 2 0xc5b16c496d)
(br 172
(ke 3 3 0xb7316b18c3)
(ke 5 7 0x15b60d6d2ee30c69467c4b9935b56327418ab6992ad8b6a9a18115b5b43154d58cdb16330ca9)))
(ke 5 10 0x16304fd812a44e9b66286d9a2054ac66585498a64cc1ab63069f8d9a9a0cb315632a6b68c7972564c9)))
(br 186
(ke 5 9 0x312508c49832c231ec198f334c0ac65953f0c90b716d3145eac6595411a55645b553)
(br 177
(br 120
(ke 3 2 0x6597b53579324c5)
(ke 5 7 0x17a9f83b5a56053f2b254cc15ecc694d2da2222f4acb4a34aac92e4fc36d4d604302ac94d30ccd))
(ke 5 7 0xcd2c20c9b32acade3462da9f8f1306708c113f3346db02ad953)))))
(br 109
(br 169
(br 171
(br 213
(ke 5 5 0x126b68c59395a47799a5b417eb6a8ac88668c8a8a4d575)
(ke 5 6 0x2f2c99351691451e56d0c55e4b69522da609750c957493))
(br 199
(br 156
(ke 4 6 0xb2936314a1306668931593265a4bd)
(br 186
(ke 3 3 0x16d26e33428545)
(br 180
(ke 5 7 0x1955358b2a4bd1bd24cad93ab69451820d656cc196d334654669832ca5b4c5)
(ke 4 5 0x614bc99956c49ae65b545))))
(br 155
(ke 5 8 0x31661c609730c1284b9a722e6b4b5632a5d4c3ab62ea5e89c95924c6ad63)
(ke 5 8 0x3044e575332192ae9452c61353057519ac5850850b6624d452ba58d87))))
(br 193
(br 185
(ke 4 5 0x16d4fc4fd6916d5749a82f2ada7e56539)
(br 159
(ke 5 7 0x625632da6042f4aead25946045eb0e25462ad25754d09f2ca31ecf817a499522224e8c56255b)
(ke 5 8 0x56c58d5d18916654986186628c3aca2ca2bac0ab6a6816e2c65b4a92f56950467d39)))
(br 205
(br 171
(br 197
(ke 3 3 0x1a33dc439a61463dd73)
(br 98
(ke 4 5 0x66a8a9ab026cd7d30dbd0d5afa9c965)
(br 105
(ke 4 5 0x30c5f89b0cd0cd30c8f08f2cc15cbd)
(br 89
(ke 2 2 0xf723d35)
(br 185
(ke 4 5 0x17e518933bc2845f9524d59d)
(br 97
(ke 4 5 0xcd65c5723c508284a912e27493)
(ke 5 7 0x499822da5c91ec986085a4608bd1a4a317224c3249b23c5084327da3)))))))
(br 173
(br 185
(ke 4 7 0x1cf33e62937142518314cf8ae4989f)
(br 105
(ke 4 6 0x3694d2ba4442d2c09792f45046055d28457565)
(ke 5 7 0x9d0f25c89d2a46484e97a3040aec78a2b0e30e5146258115d4dc4e58f68ca3)))
(ke 5 9 0xd989c8cbaea5195d1265a4b289f15d5353f15d51573)))
(br 177
(br 196
(ke 3 3 0x972f55d282534a9)
(br 160
(ke 4 3 0x28462952634a10bd5d49d)
(ke 5 10 0x14502cd4d14266aca2f54d2cc9e8b7182b293f059acaae850a8a27a19aa694530da7)))
(br 199
(br 171
(ke 5 7 0x4e4778c54dcb68aca7214613621cd3335651652da51593)
(br 173
(ke 5 8 0xb98bc9a505ea82628b29732853913918934ca91825e8a093a2ca66ad213e5cd45)
(ke 4 6 0x5a56556427cc48f7585731735953f)))
(ke 4 5 0x36669595664c0ab257573))))))
(br 169
(br 97
(br 171
(br 200
(ke 5 7 0x382668648a529ccd3bc3245345349d3bca90a7126b68166788bd5d5350498a1514e1)
(br 158
(ke 4 6 0x1771de5bcbf8d31c15b434d8b)
(ke 5 10 0x2da0ef1a66cd75384ba89c97a34c634b0888b7266b162ea3857f29cd589aade19238493)))
(br 94
(ke 4 6 0xef5d57f2ee58c2ea9a9390bba7266ade3065bd69)
(br 136
(ke 4 5 0x2eabb8cd16aae9755dcac8ceadab7969)
(ke 5 9 0xa712627224c58d5d2eabf96f159159142cc98d14a66a722eea295d2ea5bd73))))
(br 112
(br 102
(br 79
(ke 4 5 0x1995ccc395d0ccb1e9c957)
(br 91
(ke 4 7 0x16f30e66573272574574cc9395941f4bd)
(ke 5 7 0x152478a11116645bcc1ac65f89b87929c284b69792de698538508a734ca3)))
(ke 5 8 0x284ed2ba2f42fc284bd565390bf6342c6c195235a306ae96d3225a8644a51722dc126c896a31545))
(br 118
(ke 4 7 0xcd4445157317ab683257317a9a868b1216d3c493)
(br 100
(br 73
(ke 5 7 0x5045dd952ee43a6a1355d4a304a966c185a96d16d574548f14f430559)
(br 91
(ke 5 8 0x60cac95d16d58cb793a2da17a6095d5d43145d56d2d45d4574b19754dcb68306c79775a4c3963534cd)
(br 79
(ke 4 5 0x30e5dcae8aeada63c5eaea2eac3a6a1824d557)
(br 154
(ke 4 5 0x5cc9d574645572224e84a96a0fa6084e8c12f575)
(ke 5 7 0x2ae2ae2ca55d6d6645f8d36446acc1ada565690d32da58d5d09eada34d75)))))
(ke 4 6 0x2d20935d4b49a658cba99a1a6ae866ad25b8d1)))))
(br 97
(br 187
(br 171
(br 186
(ke 5 7 0x78ba6649269a8324ef18a5d85da8a0649822d465a6a5b56f)
(br 158
(ke 5 7 0x5d91acc97b152574575353243c4ae84e99a2f474cc13bc5bccb)
(br 172
(ke 4 6 0x3165ed3928a19a4e4a69de1267083b45ea7257535)
(ke 5 5 0x2de1de314bb13a778cd3bd450d10a33253514538591))))
(br 162
(ke 3 3 0x668bf0cd5cd63)
(br 177
(ke 5 8 0x1810c93c460ccb9423154d3343356f0cd0a94f46954d5743c541)
(ke 5 9 0x648cca22b785e9c232c91345390aea6e4e8ba9813045cc222605e3196b799aac94105495d2bd4d))))
(ke 5 9 0x17ac5865935564334ae9e22f44a83798d2a4594b318aa6ac62c6a0973))
(br 187
(br 100
(ke 5 6 0x15d2c6664cd2b6b1965152c1b3aaea7a1835a54104eac61832755d19733a352c39693354d)
(ke 5 7 0x1393dcc195d14558cbf0e132c608ad8b99462b61469e94d60c4dcb3062a9a2ba306a69664dc3854558ccd))
(br 112
(ke 5 8 0x1a532e5fcb192a5946058715d574b2b022f266ab69f8b2ab21635743358153456d41)
(br 102
(ke 5 7 0xceab6b996562cb6aba9f9592722ba32e5b56953414ea689e94d59563)
(ke 5 9 0xac91a2a4a693f2742a45ea82595693249c858cc92d44fcc1)))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube3_ : ClosedState 279 (0x40034008900010000000000000000000000000000, 0x4a003600200000000000000000000000000000) :=
(br 80
(br 174
(br 181
(ke 5 8 0x67986ccb16332c68705e11996959d19d30a658e698531a67419aac99f695730e08c371581)
(br 169
(ke 3 3 0x564d0aae2b266573)
(ke 5 7 0x19316e2e6618d2851ae62c661ab22b23422de568cd55d5933d9b0698af564e71791736042ce5cd9b564db)))
(br 194
(br 118
(ke 5 8 0x33ca32fc97851ace3020e65f8cf36ca90bf0a333cdf1811632a4c3)
(br 126
(ke 5 7 0x58cbcb1e2c630d772de5ac28c698c79b63565bcc30b7b1ec8ace2e617e6e437d9163d53)
(br 90
(ke 2 2 0x35a4096b)
(br 86
(br 84
(ke 4 6 0x3926459505d634705b331e54cb1b226054d)
(ke 5 8 0x6f88a0a531e36b5a6356706d56ca9a720390de08a6d88112485))
(ke 3 3 0x2722a59d0a50af6054d)))))
(br 172
(br 204
(br 118
(ke 4 4 0xbb9812ae66986186b98a3)
(br 102
(ke 5 6 0x2eec797f3023e2b9b5a17754da514a31d7317358dcd1731a62ee51863d7354c5dcb397330d9d)
(ke 2 2 0x45244ad)))
(br 214
(br 102
(ke 5 8 0x64cc89a55dc30cc3372645672fec08978589b654c34a69986b996f18f1915cd63)
(ke 4 8 0x32a2490a15ec08912b4214ce91a254604ed))
(ke 5 9 0x10aa684e4812b476830d732de15630c67aee19d6e4d29910a333c705332b68d8d36046d195204cd)))
(br 166
(br 188
(ke 4 5 0x3823a270466aae6ad912a42a581)
(br 198
(ke 4 4 0xb59915fd630d6b22b3973)
(br 84
(ke 5 6 0x1912eec8aaec8b56bf8b1981695c11811633025ddc16546059d)
(ke 5 6 0x66aee36ca99773357f01e481334d2ae62ee19f5dd5b0d35ad81))))
(br 192
(br 171
(ke 4 6 0xe718631e6d9fa1fabb98d0c31915dced)
(br 179
(ke 5 8 0x1da0dad69a66d8d6b1a39c326ca8c34bc35a6358f0c33b577052b1a3f56b)
(ke 5 7 0x6d8698dd9b61b62c47699d7049f67d6b0cf99abb8678e71b65cdad)))
(br 102
(br 199
(ke 4 4 0x54b82ce8b2ee98d66477481)
(ke 5 7 0x2e62a66d9675cc658bbaaeb5b323ba408a9834d9536c32c6e5572e6b58b58ed5dca9))
(br 126
(ke 5 6 0x4e5c51b44d9b62dd5732232ab99862e6638b38db32ca9)
(br 118
(ke 5 6 0x1722e65f8b3986548236678ab986549460db59cd5986548790a928d99)
(ke 4 6 0x635772a66d96763c7158d11a5499d)))))))))
(br 98
(br 87
(br 151
(ke 3 3 0x2f2b1ada2ce5ad81)
(br 102
(ke 3 3 0xb58cf1561625dcc3)
(br 174
(ke 3 2 0x16730d7d59d77)
(ke 5 9 0x15b05b4c35dcbf04e57d30c6cd7d17d5b53917964cc0aee0a30678da55a72c7ace16d2156b))))
(br 102
(ke 4 4 0xb50f24695d294469026586586598636d57)
(br 99
(ke 5 4 0x3c8b5204a683caba65af25f4b52faae8b597760493)
(br 192
(ke 4 4 0xbe85f4a32544995d30cb5)
(ke 5 8 0xbc9265b4c797d15d30d6739cb508b0b5849afa6196a36d5719617d55c2dcab98f2d4a3)))))
(br 71
(br 171
(ke 5 7 0x2549334c51b362c464449aa66dade29c498b50a72bcc30d3061ace5a9ce19130d77)
(ke 5 7 0x18634d9759cad8186b595e5bd9d0619ced585ac93063926c98d30b592661834d6739d81))
(br 53
(br 185
(br 210
(ke 5 5 0x25e548b519a579910af564739a21862ee4987b28c498db214bf)
(br 231
(br 109
(ke 3 2 0x5697e24c85)
(ke 5 7 0x97b2a146bb861b361daa98ce9630bf186bcab20cf08d2a466946c78d38b38e763ca983358f564d3))
(ke 4 5 0xae97e2face8e76641532a59d6456d)))
(br 115
(ke 4 5 0xbbab216a15e54c8b1772bcc32b567)
(br 87
(br 151
(ke 2 1 0x61963)
(br 97
(ke 3 4 0x181604e1afeb5963)
(ke 5 9 0xc764cb1859c698c98c599ab1b1e6782dc5599a2fc9b4cc64c2b4d524cb185b8cf34d6b)))
(ke 4 4 0xc731d931a62ee6181b4bf1ab30d67))))
(br 44
(br 197
(ke 5 6 0x2dcd30b936c69aa627c30cdb55c2dc55912254334a730c30d2f2bc172698b518626ce7)
(br 179
(br 104
(ke 4 8 0x528cd32c428af0cd1dac885796a15ebe8e7)
(br 101
(ke 5 7 0x4f8af1462c437c9789993e2bca50c71222ba579aa14a4f89791a10255b722c65dd910af30ccd)
(ke 4 6 0x574c09261262fa6dae60b524cc315e15d34ce7)))
(br 90
(ke 4 5 0xb99a630c9b19a5744bcb9)
(ke 5 6 0x12f3f45395d244d50fd2c44bc3b4db11a54830d5709b10257b725ac97b2a2342a56b69463d9132ccd))))
(br 35
(br 188
(br 86
(br 174
(ke 3 2 0x2b22d45cd7d)
(br 84
(ke 5 8 0xc319ab195715754d910af196b38ab8cb0cb30ca3191282234518c34bc30c51926126504db)
(ke 5 9 0x655e10cd6e5c13aa08520466b6217d1b440a7224432236c6d16ac08c08812fa75599)))
(br 95
(ke 5 7 0x498769522ba0be4996ab993624c4f84998636d570a911a26cb718627ccd1aa658af)
(ke 5 8 0x2ae618cd2a45786d9223c93e204cd12f0a32a48d1aa6582ae54996588cf8c31ee4bcb5)))
(br 90
(ke 4 6 0xd30af1a65f8c3126678df0cf34c73821c9330cad)
(br 101
(br 82
(ke 4 4 0x36cd563c4cd6b0cf5dc33d2f)
(br 106
(ke 2 2 0x31e2c491)
(ke 5 8 0x58cc789f37c578a306f90a2ee5190211a102c892225e2c66d96b31e5dca92b428c5ac58d2f234cd)))
(br 87
(ke 4 5 0xd11a61a261851844a722a4cf30c21421ca924cad)
(br 115
(ke 2 2 0x186344b1)
(br 86
(ke 5 7 0x10e5489313e21cdb19b16f54cc355c3b86f828ccf17e6d86789334c85)
(ke 5 6 0x36c4f97e1265286daae5f8932a4678c712a4289328c24cc3)))))))
(br 115
(ke 3 3 0x2d45c92a2d4d3)
(br 90
(ke 4 5 0x2ba9c9811815b45ccc0aba49877)
(br 101
(ke 5 7 0x2825342a57d1466d9771867e85dcfd234244d50b116b2a4528688a9234cd)
(ke 5 7 0x5186a9261b32daa9ac6428c355c55cd10a90c71524988517d604b9))))))))))

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H4_R1_H3

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H4_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H4_R1.H3 := by
  intro c hex hav
  obtain ⟨s, hm, hr, hb⟩ := hex
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact cube0_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube1_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube2_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube3_ c (not_goal hav) (factMask hr) (factMask hb)
