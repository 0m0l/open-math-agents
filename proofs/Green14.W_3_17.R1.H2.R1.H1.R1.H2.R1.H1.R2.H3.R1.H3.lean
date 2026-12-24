import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H3_R1_H3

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
private theorem cube0_ : ClosedState 279 (0x100000002c000500000000000000000000000000000000, 0x40004052003a00280000000000000000000000000000) :=
(br 119
(br 102
(br 157
(br 169
(br 105
(ke 4 3 0x4998f089324479922ecc1)
(br 95
(ke 2 1 0x608c5)
(br 93
(ke 5 6 0x32a5e9851e47a8ac93a10264b3218ab18c58cc992314c1)
(ke 4 6 0x18320cb18b7b32c984bac6658788b7996608a7))))
(br 171
(br 183
(ke 5 6 0x196c9b4232468861ad66986997618627ce29a10c959543)
(ke 5 6 0x658d31aa498634d52c253824cf118d354c311d1a1584bb))
(br 172
(ke 5 6 0x79847ada1e6ce9832ec27da31e67f879879ade4e8c184d95e5bcd5)
(br 178
(ke 5 6 0xca8d52bc5d88f08f3240c134d8b3545bc498cb3fd43)
(ke 5 11 0xbb1a6c58d095e634538d3504c18c33ec6841a541314614ccaf21b31af2eebc98f5045058358c5dd43)))))
(br 159
(br 127
(ke 5 9 0x15e65d9d2e62eeb0828c21cfb6fcaf0a360c60c930a319253a862ed65)
(ke 5 7 0xbd2e6b9ac2499772e2799830d50d533c3ccc75940c7634799ea674286674d55956b))
(br 161
(br 206
(br 169
(br 197
(ke 2 2 0x55c7a965)
(br 93
(ke 4 3 0x648c513e6290230e5dd75)
(ke 5 10 0x6ec4e8504a9102bc80fe419965643488120ca31861926986fc8330e49bf219e30c699e219633d75)))
(br 127
(ke 5 7 0x57afe5cd751163045ddbf3ed6f5acaf17733d651651c35bccb1330bb98632dbf1af33d63)
(ke 5 8 0xb88e1a2e3ccaf0af5ac99849867ad6c59aa14133c344a09865acf1067ad63cd6f)))
(br 185
(br 127
(ke 4 6 0x5bcb188328ccf16529c28cb19332de618cb)
(br 106
(ke 4 7 0x3065945398d764e18e1aa61992ee485bd1996356b)
(ke 5 9 0x16b19ec68634932740c55c49d294648192314bb27c67902a98699531412a661853ad62e2679e215360d6f)))
(br 122
(ke 5 8 0x1fe0af2ee679462ee659feb28688594833fd531920cf34ca98bd126354cc8cc98233dbd5956b)
(br 101
(ke 3 3 0x5947f8b7aee2f259553)
(br 178
(br 198
(ke 4 4 0xb59711bb3fc2edb307fb665ad63)
(ke 5 7 0x1b3654ccad65e464aa62de5dc648b13ec5c4f32bc28cbd96330cff1b30812bc664579825c4d5))
(ke 4 7 0xa35dcc58d514ac68931955e4648649a6a9959))))))
(br 160
(br 82
(br 206
(ke 5 8 0x2bc469fe5dd632a611e6585ccf10cb11e7f862aa6cb9a10bd1992a579)
(br 185
(ke 4 4 0x634cb2da0933fcfb152204cb1535ad79)
(ke 5 7 0x2c62a6bc87f86923cc327ca788928c5842057932c3155363c11e5bc5b56163cbd)))
(br 103
(br 181
(ke 4 5 0xbcb3a315733559d2c25e8ce9ea18a62d65)
(ke 5 7 0x7f8419633d462cc79832a6498d08b096f17554d8f2f4354b2b3a5e47d1e631573))
(br 61
(ke 5 8 0x2de61ab224c3d42ea3c996a9902b9ac270c53d8b2a62b2b79e62e61ea17665aa67f8b299d19954d6b)
(br 68
(br 125
(ke 4 5 0x2ca589fe1712f4d50bd20458493)
(br 71
(ke 4 6 0x30d630ff62cb08ce8f352cb786751d0d362d53)
(ke 5 6 0x354d30ff2ec618699e6618a32fe0ff2ed8b2da2d62c67f9536747d)))
(ke 4 5 0x204ac8ff12613e31e5eaa62b254cf3)))))
(br 156
(br 169
(br 206
(ke 5 7 0xff09d126349521765d4bb33c658f320416523d855642662ec27597564274ba90262cbd)
(br 198
(ke 4 5 0xb118f6e4deaae63c9d1a636659587)
(br 222
(ke 5 8 0x1b363cabb5ec291e19531ecbb161af3526558b2eab28102c5aca628b28b29952c579)
(ke 4 5 0xc28f11794cc63d750bcaeab281ed6b07b204c5))))
(br 187
(ke 3 3 0x5bd75564c5961)
(br 172
(ke 5 6 0x7d8b2ac6614d52ca675b50f32d63fcc70df9976756f)
(ke 5 9 0x6798f62c63cc59b31650d32ca6785185e99ec59a63ecd516524c61463d6f31a322314cf0f15e4c35ad57))))
(br 167
(ke 4 5 0x2aeac902a996b31454cc5b1e1e635565)
(br 153
(br 169
(br 171
(br 79
(ke 5 7 0x564c11b309763d791eacd83dade65c18254b1ece84e8d318262832a449a63058b)
(ke 5 7 0x498648c315c33a6bcd99a61a61a66147f52daf0a5b5e51986c78408c8aea3047b))
(br 122
(ke 4 5 0x31e2c4bd152ca99d2ed8b2246bc7b6e42ecc9)
(br 101
(br 206
(ke 4 7 0x1a6478c119731ed989714a32e63d4b06293a5d47b)
(ke 5 6 0x3058f0a363c34c8723daf1b931461c6e58f18f714295b30a565579))
(ke 5 6 0x614112c296d34c34d7927c6086927dbd5acc98f32246f4ba8f62d59d))))
(ke 0 0 0x0))
(br 169
(br 172
(ke 3 2 0xba91ecb99d5ccc5)
(br 178
(ke 4 7 0x63c324bb5e57533a518c11a633a648bb62c204c5)
(br 100
(ke 4 4 0x2f22f2abada30c69b2e7159d)
(ke 5 6 0x1625d8bc93e31ade98d5d463462d976758f0c11732145d4bd0bb32ca50cf0c1332528810bb32dc5))))
(br 178
(ke 5 9 0xccb3aac8c586797ac5b3a2bd8f34215e609aa0c73ccc9)
(ke 5 8 0x78b42192cc8af30c6aab262d770f31595dd9b07898b5dc798ac986c7983))))))))))
(br 105
(br 103
(br 161
(br 169
(ke 5 7 0x17655c7a91e19f62cbb5f4ac8cf96f5ac0fabe8ad16f5b4c9)
(ke 5 7 0x2ae889592fa478ccae6cd8488bb1e28b85597d222316316c697d59462cb797a5cd6b))
(br 159
(ke 4 4 0x3362f5656354f1815856b)
(br 156
(br 172
(ke 3 4 0x11e5eb3a2b42f57d)
(br 169
(ke 5 5 0x33a569265f47a90ac5b3a5f45e5752f424c5685a8ad3d58d)
(ke 5 7 0x11ec695aab87aa8218e354a09612f45bc638d52f455d9d31ac5aca11718b1bd6156b55d7d)))
(br 160
(br 181
(ke 4 5 0xc688d62d9d2d4234a90488a9674bd)
(ke 5 7 0x18b18b11e5aaa6c787a96553cb2b1e62c146c7b2e445631595bc1aa314548f128d73))
(br 169
(ke 5 8 0xde82d4f567c56b7a5f42156d32465d5955c32e3ccc95cc6f4428be9ea32ec68bc86086ab3a5f5972f58f)
(ke 5 7 0x5e8abafa2fac798f2b46a8b98d52f46759931a19b55c5e46a847b162ad8f5f565))))))
(br 157
(br 183
(br 172
(ke 4 7 0xc5684628ad3cc3ccbd2fa5b42f4c1)
(br 169
(ke 5 5 0x11d0c14443c48f23c97474c90f15f42dac78ab17d304c5)
(br 178
(ke 3 3 0x286608ab5ac55cc9)
(br 190
(ke 1 0 0x19b)
(br 199
(ke 5 7 0xb6833ac6b8a4f8c32c4ceb2a30a2d51d0c35b5c309f64d57)
(ke 5 7 0x2751719f27ccd8caa220c945cbd23a3049f162d0aae18d70c2bd5733e64d6b))))))
(br 93
(br 169
(ke 4 6 0xe7aca6499f37ec581bd7924d8d55ca1b16d7973)
(ke 5 9 0x17f04744fb4224cf919227d950c12c55762c55c5fccfa86be8c596b2fe2d627c8f17d5e561))
(br 123
(ke 4 5 0x1595ccc5ae65acdfad6c59795845ad43)
(br 83
(br 159
(ke 2 1 0x17f6fd6b)
(ke 5 8 0xc699f11ea98beab20d52fab299f50c684c51823246193a3365957d17918f635530c691e30462d6b35557))
(br 169
(ke 3 4 0xd5634790c52866888f)
(ke 5 10 0x654d0aaec5855d8d1126a8b68ad3c4be8c799f1a155d610f11aac999f336ab8ab0d562cbf92e17f58d3f))))))
(br 139
(br 161
(br 198
(ke 4 4 0x13a2ac6a84b8d154c58d6b)
(ke 5 7 0x564b5855c9d16b3557d17f3545eb3a5f4b5aca33a568c117abe8bb2d6bc96d))
(br 156
(br 172
(ke 3 3 0xb53a49d09d304674bd)
(br 94
(ke 4 6 0x2a6ceb025044ead6ab8cbaa629e55d7d62c30579)
(ke 5 6 0x153234f12c4be93a2acb507cafa274d507d2b42b4c1)))
(ke 5 7 0x1aa2acc0b2614eabafa09d5f55964cce9732ca31a176bcaae32d5306596a1aa2ad7f0933c541)))
(br 121
(br 159
(ke 4 5 0xcb965354444b5ade2cacc961)
(br 68
(br 161
(ke 5 6 0xb58beab25fdbf0b53546756f17f316beaca0bd5bcc68a70c962d53)
(br 160
(ke 4 7 0xb53d58b17354cb78ad05a91ac696d)
(br 167
(ke 3 3 0x62ccbb16a9965)
(ke 5 8 0xcb8d518b5f44ea965e97567429cdf82f4f54cd8b1d2a982f5335641d22f4c799d2faa98564bd5bd39))))
(br 169
(br 75
(ke 4 4 0x1961525e8c9564c78c91754449d)
(br 178
(ke 3 4 0x4dafa488cb91e5e91d)
(br 94
(ke 5 7 0x314bc8cb93623c4e58f0a337ac791e26c2d57909d0b52559d4cc23d6f)
(ke 4 6 0xc91bcb799714e12a156b591a324f5))))
(br 161
(ke 4 6 0xf52fabfaca14eb989716b0a737eb2b160f56fd6f)
(ke 5 8 0x1d262c9d3d4c78bd0bd56453d7d12e9c85f5970c7b1632ebeacaa585854f2e625c37a5ead65bd41)))))
(br 169
(br 96
(br 67
(ke 5 6 0x63d7d17d44450d65062a2232c8d065b3a2fa7a8cc9434449d18b2de11e5ad3308f65cbd)
(br 97
(ke 5 6 0xf12344e8bc97a2caba847823d5967427463d590d2c7af2deafaab8bc8bd5b533)
(br 182
(ke 4 6 0x65b7e63c23db92fabc8c918a50c9f)
(br 122
(ke 5 5 0x11127c64837b3a11e5d41929993e5e8a1850da327d7d)
(ke 5 6 0x9108f088b3a50c6d17abeb524f84ccbe8ba97a4f84f8e926d59)))))
(br 124
(br 67
(ke 5 6 0x11e5959364d6565c2f4a19262f4cb95211e2fa5196a7a97303153964d8f)
(br 97
(ke 5 7 0x16b2864796a4a89127218a6bd3332e4993aab81f4b523ab285482663491e26665c6f274bd)
(br 73
(br 161
(ke 3 3 0x17a6fcbc89d)
(br 156
(ke 5 9 0x19d1e45ac9131a2fc3d4a909d2ec634b118a1ea244bd)
(ke 5 5 0x16d3d4b517a16a4796ab59ea2745aad6c78ce8fa5a99155d33)))
(ke 5 8 0x214214a1ad613965c176378c79927a96b2a4628c916a296c7aca478c789cb2e5bca3))))
(br 75
(br 67
(ke 4 4 0xc7926314a32863259717a344cb)
(br 73
(ke 4 4 0x13332ca193a65d936449caae50c91)
(ke 5 9 0xc79570d2be98f1964f862a2219713e5489d2f416f50c30e65a664f99231e32217a998bb27c6f)))
(br 161
(ke 5 9 0xc5a22df8d78b5b7eb28ab1bc468bd16224c4f9762fa21cb5ade0f15bcc9)
(br 116
(ke 3 3 0x1865ab1a10e4e97d)
(br 206
(ke 5 7 0x20c2d423c9d52c8f65cbd62c1b323cbd0872d4bd0b532cd54cc2ae618cb3c423cc9)
(ke 5 9 0x6f4bd1929991e274498ab10e32e4cd6b2f463c13e6f59755c6a5655f42ad6d058aae5cc2d4f56358b)))))))
(br 181
(br 85
(br 159
(ke 4 7 0x111634b98a1aca2f48e8b1b3a2ca6756f)
(br 160
(ke 5 9 0x5a8f928c6a8850da6a88522421cc7ade584bd1992b4c691d)
(ke 5 9 0x6f58f0c1604634a79a22f4cc8be9f218d62d6f16f3056550cb086dccca865bd59)))
(ke 5 7 0x55cc7a7218eac8b785fd435656f224d518e3c54119718d5ccc7aaee594f))
(ke 5 7 0x12678b32ac96552c2caaba722969987886a98aa7839e9cab255d6f)))))))
(br 116
(br 198
(br 120
(ke 5 7 0x619892c6a0865aa613aabb2a1635044e996c39732c5530c355d1d14310a52981)
(ke 5 7 0x14a13a5bc9f1aa16a2748eaa65885894b3cc254c30a933cc7))
(br 142
(ke 5 8 0x17e2ae6795329e5498131c65d5329e78854a666586393a18e53c4ed572bc4fcbb)
(br 206
(br 78
(ke 5 10 0x63831ca31332ec25d3331c528c132d532ae2a616f564c14ec9f82bcf30cb45d4b)
(br 96
(ke 4 4 0x112ac90a1c4a515931c32c528659535648d)
(ke 5 6 0x9d94b0cb2bcb532cf12342a4bd1761595040cf58cbd54cc7)))
(br 190
(br 192
(ke 2 2 0x13a31d4f)
(br 157
(ke 3 4 0x5e4b79533042ed83)
(ke 5 7 0x2c630455d432b228614a65aa619732c65ccf2dea79963c4618c719e2ec54c54ccb15715332d593054b)))
(ke 4 5 0xac9823fcc58d52aeb594113916aac85dd59304c7)))))
(br 106
(br 96
(br 182
(ke 5 8 0x33250c9d857b0665c6d3421869985598aac8558f106197a9994308d31553)
(br 190
(br 122
(ke 3 3 0xd289113a28652cab)
(br 94
(ke 5 7 0xab1b430c9993aa599ec58ab2b223dc10e2316448da2bc0b5564c34cc91)
(ke 5 6 0xa191115e2869d95626c3ec89099aae4e8d25ad5715e06d665112764889d93313b2865784889d31559)))
(br 78
(ke 5 5 0x6f1a4c3156a598aa993f276a98ff2e20c32f5594cd9d)
(br 70
(ke 4 5 0x2863142ab2e5bcd48d224430d33)
(ke 5 8 0x28630c7d92a1c41b4d0855ab24482ac890f52559d06d1626746916526668491)))))
(br 120
(br 101
(br 98
(ke 4 4 0x81674695c47d5f41b4b8b1a11e65d6d)
(ke 5 7 0xab91e52c65d5328c5a8369622b42ac9716b2bc2249d95327543))
(br 97
(ke 4 7 0x1571412d65184996aabac627455caf022cd12253b)
(br 81
(ke 4 6 0x5899e7a8678d23fd6316354cab867a86498af)
(ke 5 6 0x2a6b193f28613aa9a761921166389713a7a8649430f624caf))))
(br 123
(br 85
(ke 5 7 0x1633065dcb593f0ac847ac65aa820b298ab1a9e2ee2d54b)
(br 101
(ke 4 8 0x50c628b12fa2f433d2108919e5a89302051750c9d)
(ke 5 8 0x22e2c69d89c84897a678b595a2fc8e99e2865a93b24c45caf)))
(br 99
(br 103
(ke 3 3 0x22cb50b558c24539)
(br 169
(ke 4 5 0xf52961e4f52ae9993a0cb4cd63)
(ke 5 7 0x29630c30d395bca794b33aa594f274f30b29e69f85853f3fc58c2ac6193f4e458d411594cd6b)))
(ke 4 4 0xc1b166756b1ed6b205172ee25c9d)))))
(br 103
(br 120
(br 142
(ke 4 6 0x55b1e51ac61ea2c65aaa632ca7957)
(br 182
(br 171
(ke 2 2 0x54cbe8c1)
(ke 5 9 0x163504c19932a6528c952c2ee558c150cf514118352c182a1aa6b985bc3059754c58d8f1415dccb))
(br 190
(ke 4 4 0x6584a9eaa587a8ab0a354c7d32d43)
(ke 5 9 0x18a196a5852cf52f2a096a2ee50463d4b6356314318acc93f0693048d))))
(br 123
(br 176
(ke 4 6 0x504cb5dcc1865ad624cc0973)
(ke 5 10 0xa530462cf552c32c32d77595432d6296b18b1ab24e43154f5f45ac50d4f1395656f))
(br 96
(br 94
(br 99
(ke 4 6 0x15752ca994f0915f4aca720915954b16b53ca3)
(br 71
(br 159
(ke 1 0 0xa3)
(br 156
(ke 4 5 0x33aa99221a4a1afa286ac961)
(ke 5 8 0xab8c31461a15f4cb32ece97531e674bcb6e6857d0be98f54d8b15905db6e146c5afa3256517d5854b)))
(ke 4 4 0x1464fcac8ba9364194ac5832d433fd53)))
(br 86
(br 98
(ke 3 3 0xa3152888cb)
(br 182
(ke 3 3 0xc92864454b5dc50d59)
(br 222
(ke 5 8 0x2ad4b1965ac1a5652b25f54b16355c1a42faa59eaa991e2b215762d7d06959543)
(ke 4 4 0xc5a965e434a7aa861433d575))))
(ke 5 7 0x850cb0852948f1fe19919950d1108f29654ca55e462996be85f55306299660d5927e047a22bb95950d6d)))
(br 99
(br 159
(ke 5 6 0x18b17a58cb29730bd2cace81465497a2d658c93173594c5)
(br 69
(ke 3 2 0x5aad6a0939)
(br 177
(ke 5 8 0xc3282bb85ea721af4e45ab2e55cbd05ea72b28ab8ab1467aaa618b70d6b)
(ke 4 5 0xb2aa65aad69cae655c2d655a9e10a2d54b))))
(ke 3 4 0xa59592ae2d69c943)))))
(br 182
(br 161
(ke 5 7 0x13b2ad773c49db32156c58bbade3fc3c5531111116842accc953564c1)
(br 98
(ke 5 7 0xc71e22a5412d45686091e9d9561561827f9760f106d2a4a530c294f3)
(br 71
(ke 5 7 0x2c258d3b2962c20ff32eceac6a08cb1fe63c60c55a226086189318263aa60af2d42b4468bd30559)
(br 53
(ke 5 8 0x5294a789462766086096a22e4285bca99825e8f313b1532acab8bb9463cd8b)
(ke 4 10 0x2ee444cd8a9b1268428d8352c9f8558c75049d8f3)))))
(br 94
(ke 5 7 0x16f23cb58ab2a6a18bb953055ad6b2b160ab50c7faca5d976b2aa6c58b29532b2b7b3a584c1)
(br 86
(br 161
(ke 3 5 0xa53fca99592cade995)
(ke 5 6 0xc353c3154b0a55044842acc15643c460aa6489814fc578d23e41b44b98a2958d))
(br 206
(ke 5 8 0xc31763045a8348609962ec8f10216f304244bb16a182a9956133564ff0c32ae52ca9852c8932cf1)
(ke 5 6 0x2864fcc595215255a1e0ab32c518cb58cc33c45a8f7))))))))))
(br 121
(br 105
(br 159
(br 178
(br 204
(ke 3 2 0x5cd8f6745ad43)
(br 161
(ke 3 3 0x2fe5fd9d5ac5bcb9)
(br 206
(ke 4 5 0xdab8e5fccb8c546c6bd6f)
(ke 5 11 0x16a2e4569971928d8cd35e2e6236bf98a15a15a628cd6d40c953cc8b365ac62ade31a334fb))))
(br 203
(ke 4 7 0xce97319b6d4ce9996cc93222a098f)
(br 183
(br 184
(ke 2 1 0x11d66d9d)
(ke 5 7 0x445a368d8153d6b0d79e36748f68d5f0f508f57d9b19130a31ab0847b0e9d8b58578b757d8f))
(br 198
(br 123
(ke 3 2 0xa5b1e5ad61)
(br 103
(ke 5 7 0x314c299157c8f0955846045858f53c53cc79735c457d67)
(br 73
(br 204
(ke 3 4 0x17f30e63cb5971)
(br 141
(ke 5 8 0x1eaafb0e5fdb32e618557cb3b363a6c78a78b996ab88478af19d31d6b)
(ke 5 7 0x17318a4aabe15e3ed410af5ac23c5689506d314d50345a1312b09720b95c4c7)))
(ke 3 3 0x59cb73d42dd11))))
(ke 5 8 0x16b2ce5fd413349d95f14b47457d6d2e22e623612a578bd57d9d)))))
(br 103
(br 160
(br 184
(ke 2 1 0x7a965)
(br 206
(ke 5 7 0x3c459cd50d565c63b46b2b16564a194b23ca9817aa9b2e57d6b)
(ke 4 6 0x2145a97a1b42b58d23a0da19a548950692f5c9)))
(br 156
(ke 5 8 0x9565cb797a5f453ccd5ac5ad6503497a0856f5972f58f19d334beaa619d18a5bc254b92f559)
(br 167
(br 184
(ke 2 2 0x11e5a965)
(br 192
(ke 3 3 0x6855f18d59463d7d)
(br 122
(ke 4 7 0x2fa705652fad998f23d8b17d17d25543)
(ke 5 7 0x5ac21c9362cbe8c684aafaa18c58953256508f32e0cd6f48d97d5958f))))
(br 172
(ke 5 7 0x17329d8f16b50c15aa19bd16a5eaa60b950ccd2facb96f)
(br 165
(br 178
(br 71
(ke 5 7 0xc59b36bc6ccce9af0875e46cd9d79c6dddb0a773d8b63c63c6cc3359d62d5f)
(br 199
(ke 4 5 0xbc85399d62cd092a568cd5e462b2e31646d81)
(ke 5 8 0x15a2e4d9b1650c6295306388c845b665cb1654daf05f495366c595318157ca7)))
(br 203
(ke 4 5 0x33a5f55322218b0cd67473c8f3d5bd54d8f)
(ke 5 7 0x15adeb1e4458d2fa18f33a13e2d49557c3d463d8b16a7a8d95e55323c17d16ac69a157d81)))
(ke 5 8 0x5bc67416a7a9655f55316f08f54dcf62cbe99911933ab7b2eb28e397367d6b))))))
(br 124
(br 91
(br 160
(ke 4 5 0x2e49d316a79612f42e55f16d2e66356f)
(ke 5 7 0x5bc2fea196f594b08ceabe2cec785eb16998af8c5ad6c68b5ade5954f))
(br 79
(br 172
(ke 5 7 0x2bc5bd6d0b54740d2618e90612bc474be98a4e8d2ade5c48f09b3541c57d0d150cbd)
(br 46
(ke 5 8 0x2825a96524ca79652765ab1e0912d57d18f1655f4a90af91d364c314b29e366a097113357cbd)
(ke 5 7 0x3d54129629e5bd651614ec0bd62cb2a9ec78c596504ea9ebe85f51d52c4ed6124c1eabe86294e5bd5f)))
(br 123
(ke 5 8 0x17f26cbd18a2e55917f2de5f5430c796523d4b05e96b2fac784eb0223a31e2d57d5954f)
(br 87
(br 160
(ke 4 5 0x5cd3b2e64e8acb3a16ab68684acb2e5acbd)
(br 167
(ke 4 5 0x47afa63d7d56423d650bea66af8c08bd31e5f56b)
(ke 5 8 0x18b2fa4759763cac96b04eb3ab785aa66296af8748c516f2f539)))
(br 167
(ke 4 6 0xc53642d4f51265b462d1d09309d3d57d)
(br 175
(ke 4 6 0x1392ca17246ad6a086aab213a6497d)
(br 183
(ke 5 9 0x3145aa66324f510a266474d954c314315594e4276b596d5045f543)
(ke 5 6 0x504276ac8cb96550d7f19754c156324f54cd531534ed8f))))))))
(br 75
(br 161
(ke 5 6 0xc3820c9f67d9754c5f464827c831e2a9ade2b25957f)
(br 165
(br 175
(ke 4 4 0x2758113363ca9344a717ace8635d318b59495)
(ke 5 8 0x29c4faa6cf85649f5fc47b165648d9611972c262d1d1972ca4757d08e98b29c27d3354d8f))
(br 160
(ke 5 6 0x5bc16d5656f4ec29c8f14e62c8308324d5f0cf95f44553)
(br 175
(ke 4 5 0xbd09563d33192a98b78b25bc47aa624d3b)
(br 169
(ke 5 9 0x19f2660cb4cc9f0cd4446c8cb2fa3242ce658e911ec7a6606d1e2b39794ed6f)
(ke 4 6 0x5e93913a334c7ade2721b24e466ade4cd67))))))
(br 79
(br 161
(ke 5 6 0x5945649d19932e5eafa55865d592fa6a85647aafacf91165d530bd1656842f4b2a222dd6f)
(br 116
(ke 1 0 0x8d)
(br 125
(ke 3 2 0xa750429d4b)
(br 179
(br 122
(ke 4 3 0x17d62d4153cad2f5111bf63d53)
(ke 5 8 0x334659712a45686697a1526891a2a6c885686a99aac83546892204793a6c91130ca7))
(ke 5 8 0x29616f4cccbaa62fe2a6c8abe2be1eaa796f23c23d5f5043354b05eb1e32e3791154d8b)))))
(br 87
(br 94
(ke 5 8 0x3ec65c62d6b50c13450d6b5bc65c8d2be998692822b25056f2ca30c8f)
(br 102
(ke 3 3 0x65c4991a5486d)
(ke 5 9 0x4684e84e943234b90f12c58d2fa4a84a878a86568b953c4e94b2825b41bc5b8932b43a4b12a43a46d)))
(br 123
(ke 5 7 0x29eacad65c45f4bd50ca596753cbf86cade675410684d53325bd5963c5653b)
(br 83
(br 71
(ke 5 7 0xda30c6d0f52d48d3443d4ad07a95a1ea468872a422c9d)
(br 55
(ke 4 5 0x2d46c84e9924a84e8f51725485a85a88d5b4d1)
(ke 5 8 0x5948731e57c21c591f60da0b76749d11a5bc4a8d159c162b38da238a7a863ec5f)))
(br 153
(ke 2 1 0xa194f)
(ke 5 6 0x2fa8231e5954f159172a0abe2faa18468a0b1a286b2a9e498b293b16d09517d411652765ad4314157d6f))))))))))
(br 108
(br 102
(br 195
(ke 5 10 0x2ee3065ed5f1832de634b68692ccbbac2a094307aa82a78b794f59422237ec7b3259553)
(br 159
(br 165
(ke 5 9 0x7a99d15ecb8ceb1a6d455aee30aaf8c68ab60c35431ecc95631d65)
(br 81
(ke 2 1 0xc56fd61)
(br 189
(ke 4 6 0x6a9b53660d55bd9d156342b08664ab1aa31d65)
(ke 5 5 0xab332b296116b16550c13aa0ac231ab396d60c63d9d57dc3))))
(br 123
(br 167
(ke 3 2 0x16550c63d91)
(br 172
(ke 4 6 0x1962f49731e664b914b2cc664ab0ab33a4e56f)
(ke 5 6 0xbfb06366a098f2cac5b3acc956408a55dc156b593b5842bcb28cf16e5ad43)))
(br 87
(br 84
(ke 4 5 0x316b598f16f1432e56518b282af84f8c78692e54b)
(br 94
(ke 4 7 0x126388b90b3204528599122864d89d96f2862e48f)
(br 194
(ke 4 5 0x9c8da3d444a8253c3d54b)
(ke 5 6 0x15614acc8388bb98acc9565c85298a3089d9412be7d90231a6642ee4098a0f22ac2ac812e445))))
(br 60
(ke 4 5 0x16e27c8133aacade27d4307f54c27c2cc7f52d99)
(br 78
(br 99
(ke 4 5 0x16f565333156f2bea98b588f5043d54f)
(br 79
(ke 5 9 0xa6b794a2d9962dc57c0a6de854cacb3acc8b6598528cb1992cc7f1431722cc97062b2e564ab)
(ke 3 4 0xcc9a5564af94f)))
(ke 4 6 0xf55cc9f09f5bc2a4cf5042de33cb31562dd43)))))))
(br 142
(br 165
(br 204
(br 206
(ke 4 6 0x2b262922122c78851521592eecb832d77634a5)
(ke 5 7 0x1ead7b06bf85c99ed28cb9836144645ccc5b66c686cda50c4b1a8cb1e0cf62d65))
(br 141
(br 178
(ke 4 4 0x614c5849b2e5c98b18ac799d)
(br 198
(ke 5 9 0x14e23c9d31c618b50812e40f65798a2be14e409a12a61eebb87bb1e598bb8c316633cf9)
(ke 5 8 0x63cc5b4a6246957707f63c10a40b3ad09850478ab694cd84e96d60583)))
(br 169
(ke 1 0 0x9f)
(ke 5 8 0xa53dc4e8af0f711ed2857b3a5e8c18c19975658535423c9f98e0529660a533c478ab2e463ca73dd8b))))
(br 172
(ke 5 6 0xb799960c2f59d062b86cb8b6adea0855829d9767553)
(br 167
(ke 5 10 0x4089313a2de5b8d29a113a538c29eaa09532d663c6cc628ab30e5bd65)
(br 160
(ke 5 8 0xb7849b2a6151b2f2c6859b16d98bf9791fc2bc30ac6a36ce85b8af61d5f)
(br 157
(ke 4 6 0x5385bcc6b32c786bd6f2bd3f30eaf965)
(ke 5 8 0x5ac27c1f2cc986c799b366366c18ceb865942cdc918d675850d7966c8ade9f85bd3f61d5f))))))
(br 182
(br 169
(ke 4 5 0xc9adecf899b1e33c5bcbc98f46c46d97)
(br 54
(br 172
(ke 4 7 0xaf2ac598bd18a578ab5bc31e55b3214b2ad1b)
(ke 5 11 0x3129fb8aaf9410d12cc57a8234a2cc4fd5f2f44fca53322e657d77276d08c58a5b328887242bd5f4fd8f))
(br 94
(br 159
(ke 3 2 0x1616fc2d4d5)
(ke 5 10 0x1a5276ac94f5bc23c408d52d45bcf715f0bbb4a60ccba828d86945051b57d8b1a558453d87))
(ke 5 9 0x60d3f30e19d38a8da96af865972689225997916a3d5410f72be9d9990a510a2d559))))
(br 94
(br 206
(br 161
(ke 4 5 0x5acaf5642ac4eb1608f1aa57ade2de61d53)
(br 159
(ke 3 2 0x165354d559d5f)
(br 165
(ke 5 8 0xaf5dc6055f2cac5814ee1ab26a9531973023425296546c564f7)
(ke 5 8 0x63853b1e33d531595bc54d652be9c8348af89d15f62d951c32be31c8d95356541))))
(br 167
(ke 5 8 0xc71aa5bda13165bc685815ac2d66a98b63c65c5c85b197274b7a8216f50d6518f30a61d53)
(ke 5 7 0x27c7bb86a18e2579aa2ce8d8d2ade0952bc9f9aa0b32e56f50d650c5ade63c63c9f6549d19e61d53)))
(br 206
(br 165
(ke 5 9 0x1994457718f37e4f94a6a553099b8a316d0abe18b312af9a1604196294c73d4684314a197765d59)
(br 169
(ke 5 7 0x19909c94a538254b35bd3363caf94e6184f8c789f664cb09f14a0de3dade23d332be638c9)
(ke 5 8 0x31c6a98b0d51661916fcc70579aab7a7e4ccb395f504cb9992665bd5917f19965d43)))
(br 91
(ke 4 5 0xa79025ad3f276cc8a91410c54fcf9)
(br 169
(ke 5 8 0xf535431461c9f2946586595612a10c5194b63c2a51129c4b98614a444c7)
(br 175
(ke 5 8 0xc49a10af18ea78f4b8a31ec4a968d93b16b32aa09870a50c72cc5dcb916132259caf0f53553f)
(ke 5 7 0xcc8b93e4c494131ea78c098a64463ac29f8b5a86282684c798917760d4b)))))))))
(br 116
(br 120
(br 190
(ke 4 6 0x4751d32cc0a9654ca193b)
(br 206
(ke 5 6 0xcf54c528a99aa16632c9d2ccaf2a44e8c90af2954b0cb19e09f19e65aa613e2bc2bccb52c8d)
(br 101
(ke 5 7 0x2bc4e8b88b593a5c8cbaa6a094f18552d1d11d6f452d81)
(ke 5 9 0xb999e604638548b114a2e467b0657a96504a993b2cc294c313f31d1d))))
(br 99
(br 78
(br 159
(ke 4 4 0xcca22a597116f3026355f)
(ke 5 9 0x1559d18114112ecb96f266ac8bb9894cc598c0b7e33aaf95e3025ca960916746597354c6454f))
(ke 5 6 0x7f12a474c6a9e52c2f53f15f635810a916a10aac8a09530b352d1d674444ce82f54b6057d))
(ke 4 5 0x6488d18a5782b26495e5e8c3)))
(br 106
(br 102
(br 89
(br 159
(ke 5 9 0x31a31ab096d57c5ed9d2e663d6f15f52c5fcc796f16f57d650c795e5942ad4b60c23cb3834ac252ccf)
(br 165
(ke 4 3 0x3324991e33c4787924caf)
(br 161
(ke 4 6 0x7fb064b8c191e27c22c57ade15e67987)
(br 169
(ke 3 6 0x37a664c3ade60c6796b)
(ke 5 7 0x2ca60c6449cade19d204de8f2b8912274468ac902cc8408ff0791025796561d41)))))
(br 101
(br 161
(ke 5 6 0x9315a274ff2de3326849989727c564bb96f1fe5acaf)
(ke 5 9 0x116274664931ee2bc1e4970b893e0b67f9125bcbb89d31eac8a0abe266a994f1770afb3ac298f52c8f))
(br 86
(ke 5 8 0x1b43c88f0d211e50c812bc558408af33c15e4fd650793d4c7)
(br 92
(ke 4 6 0x1ea2f4348468812bc15ec69655c4518ab)
(ke 5 7 0x47916204c92bc5589f04fcbd674cf09b162192638ab0c92bcf5)))))
(br 120
(br 157
(ke 4 7 0x8f13e13e25c550d211643ade598c30b789557caf)
(br 185
(ke 4 5 0xb5adea993f28627e27d4b08ea9650caf)
(br 101
(ke 5 7 0x143225531b4c7ada16a25c5791a2b454c54c6a54b6749d0b1166171224b514b2751d)
(ke 3 4 0x14b2be9f94b63c52cc9))))
(br 123
(br 101
(ke 5 7 0x6d53d8f59c2e54b15950c34434440a864396a0b515aaca425cc5588f12eac94f0af52c9d)
(br 87
(ke 5 7 0x1af2ce1e59d33ab7a762fa9cab209d6742d5652e6a185ac67b1ea780b923cb563d4b)
(ke 3 3 0x2869097a2ca2f4b5)))
(br 78
(ke 5 11 0x2d63588f14e24c0aa7a9663143d4bd0bd1eace83c996638ac86743c96631a674c531caf)
(br 144
(ke 3 3 0xbd2b256a960f52b53f)
(br 90
(br 94
(ke 3 3 0xb315e0e263891)
(ke 5 11 0x8e81b4c3afab285c91a53a964e4a18b6a7e5985b4b32b44d88f2bc9d857829caf2cccb))
(ke 1 0 0xbd)))))))
(br 104
(br 102
(br 159
(br 99
(ke 5 10 0x24c52caf9ea1265959d31aaf9712f6594bf83faee296cb8c699d5bd1117714158573)
(br 85
(ke 4 3 0x4454f2825b966a1b325bd65)
(br 81
(ke 1 0 0x161)
(ke 5 7 0xc39711e2222a093e5dd6125cc397307f57cc19fe2ca57d6f08f29e32259d5f0c6b66222c3977584b7))))
(br 89
(br 165
(ke 4 6 0x2fe3f8c79ee57d5f0fe674a996507f2ac9f)
(br 161
(ke 5 8 0x2fe1eeb28f725c25c8b08b21c54c665651fcff16507f8b6c196f1264785fd652a65bc9f)
(ke 5 9 0x59413eccaa63324496d16b6356119954cc18bf97557cb28cc9655bd41)))
(br 99
(ke 4 4 0x52c45aa6564b28ce87f52c97)
(br 91
(ke 5 7 0x18659422462d5f2de112b0a820976bcbfaca7f98b055b7a6656f50c3d4b09651565bd4f)
(br 85
(ke 1 0 0x9f)
(br 101
(br 75
(ke 4 5 0x199504a994b16f50c52c8f)
(ke 5 9 0x664998a9a962944cd7108961c1127f95350c9f19728606922466571165266c393e47853ca528652cf7))
(ke 4 4 0x25c6933211e4b9160ff2f575)))))))
(br 120
(br 157
(ke 4 6 0x4b8c3abece8c38b7b32b6966166c68c3)
(ke 5 7 0x6586498f214cb54c2feb9a8227e2a62cc166a5926b9a96654b68f71431666758732c8d15312632cad))
(br 123
(br 182
(ke 3 3 0x2d4cb17aac93b)
(br 206
(ke 4 4 0x2d565276594b796a52cbd)
(ke 5 8 0x5045e8ff1965bcb55649d890819e3495212632cb52b565049a9614b62c7f82a54329665aca4ed8d)))
(br 141
(ke 4 7 0x65d9d14b0932e2c6966a0ae631a5b4a79533d4b5)
(ke 5 7 0x1965fd7552c5d55917553c3d53f17527ea0845845a222be16a88a7e32cad)))))
(br 101
(ke 5 6 0x8b54d412be15ea78ce96d50c648b922c2e4850499721a4a90812bd4b)
(br 87
(ke 5 8 0x63da130659a964e419ac585ab0218f2cd3f57c5ac3159d50411a62a9e1a152d43)
(ke 5 5 0xbbb3a25495335990c95c429d7554c5c93f16aaf853b06a59435cc93))))))))
(br 123
(br 106
(br 157
(br 173
(br 105
(ke 4 5 0xcf90eb78bf5ac17a2551d2dc6bd7d)
(ke 5 7 0xff35ec18d7ae65d82ec2acc51ccbf062ae611e5f996694cf91e4fc67c9f16f2dc564314b72fca3))
(br 161
(ke 4 6 0x6357d6bccf8ff2de35e3fc16e675bb5bd65)
(br 178
(ke 3 2 0x7f95e5bd59)
(br 172
(ke 4 6 0xc52ce346c88b5b0a5f4b699d)
(br 176
(ke 5 8 0x3ec62b1a09d17ec182fcfb18ac6a3a0c52d6628955acb1b66ca836b12c6a7e0d231e2dcab182b697d)
(ke 3 3 0xb72da63463d9d))))))
(br 161
(br 103
(br 101
(ke 4 5 0x1211e22d42fa5aa9616766cbb92e16a3c571)
(br 77
(ke 5 7 0x17752cb18af0af565972c6b98cb9ea29e15eac8711ea2b2b19b218232665d631ea2e2674cd16336565)
(br 105
(ke 4 5 0x12611eb295966cc133a364bd31a316569ea5cd6b)
(br 185
(ke 4 5 0x2d4bb18d28c24c5195a35e2ee5196f1ac17c8b)
(br 73
(ke 4 5 0x60c4b83d56562ca366c60d4b)
(ke 5 8 0x15a163594a305b92e488da608f128ca58519167a8d90102518d6254458de52caf))))))
(br 127
(ke 4 4 0x1265e85b28c126b292e0b65cccb)
(br 91
(br 181
(ke 4 9 0xb2ab2699b25cc7a869acabf96f0d353c658af)
(ke 5 7 0xbb8bfb3aac8bb8bd5dcd93162bd772d42bccd17717a3d466982b286bcaf0af53d17))
(ke 4 6 0x6f2d6b29761ea4f84095e2ca366a796b32d17))))
(br 160
(br 177
(br 127
(ke 4 5 0x1bd23a5b4b2862b1a1a232d9d)
(br 181
(ke 3 2 0xb28c52fcab2bd9d)
(br 91
(ke 5 5 0xb999a5fd6d19ade96d2bd8317767423c2551d09d3158d)
(ke 5 8 0x1768b8698c528d9d18a8d8ce91e33a5584099667b1e33a2ad59))))
(br 105
(ke 5 8 0xbd53c62b1e1712f56716718ab7859d8f5cc23c5b87c8c553c6346299e5856b0cb14f2dd17)
(br 81
(ke 5 8 0xab16d53c4a96f53d1d0c5634ce8558cbb3ab98ceaca3525b45e84e97347561)
(br 73
(ke 5 6 0x5854b6757319353c64cc1ace678b39fe33a332c791d29e5856b)
(ke 5 7 0x9b33c27459ccf32d8f09d3ec7a85584d85acab2fd73173274bd2ca3d4bb16f32c73)))))
(br 165
(br 103
(ke 5 7 0x5c89b11e55863d8b0d606d5948f24c1cf63d8b23d652b2698578931e2364cb)
(ke 4 5 0xc7a2e60cac9652ec45ccb))
(br 156
(br 178
(ke 4 7 0x5c8ad3fc47ab615b2f4c56f458cbbafa18ac698b)
(br 190
(ke 3 4 0x56467bb2bb8c15658f)
(br 187
(ke 1 0 0x159)
(br 172
(ke 5 6 0x1732bc314cb0c29026689d17a3aa6f458ccd18a17a32c60caf6150d)
(br 167
(ke 5 8 0x28c698ab13a6c86f5b918b654bd0dc9b2c68559ea3166843146ecab6358f)
(ke 5 6 0x65468c6cb1a1fe17e33d7319e5189d1a513a559b23d55b))))))
(br 172
(ke 0 0 0x0)
(br 159
(br 187
(ke 1 0 0xbd)
(br 184
(ke 4 4 0xc799d08f5acd33d467565)
(br 142
(ke 4 5 0x3fc69b3a5cc674b9956b598f)
(br 181
(br 85
(ke 5 7 0xd0ac26f4916346d18d315650488b934c655633644344355b5cc3159d)
(br 206
(ke 3 3 0x17e5b9a619e3d4a3)
(br 91
(ke 4 6 0xbd28c6c98f4343d58b34c634adae617a5ccc5)
(ke 5 8 0xc597a3d428c932f46c8cd2e63049b0bd1265f99e2ca3d4bb))))
(ke 3 5 0x2de58cb99832dc5ccff)))))
(ke 0 0 0x0))))))))
(br 120
(br 103
(br 160
(br 102
(ke 4 4 0x1b21b25989306d1b4529025acb33648f)
(br 101
(ke 5 7 0x16a22c2ac8d1a2b18a92e666c6f54b5cc2a4c6ac6c792631a4096b)
(br 108
(ke 4 6 0xb5858cb5156bb94ac183eb1e5acb323c474a3)
(ke 5 7 0x49b1e29e474b69465782cc6d30a2acb512a156588a58b12cc614a5474f503d95e24c31e5a8d158d9d))))
(br 181
(ke 4 6 0x32c7a93f1396255b069b1a4354f0598b134d43)
(br 184
(ke 3 3 0xf533aa195b)
(br 165
(br 142
(ke 5 6 0x22c2ac9507a91e5c92646c23cc10f64d8bb98d23d8f18f60c3d96616a24ccb)
(ke 4 5 0x16d20da115e6348f63cb31a126c3d57d))
(ke 2 2 0x2faa191d)))))
(br 101
(ke 5 8 0x5f96b5dc8158d4129e0b363d4b2ac63c9d943296498ff)
(br 105
(ke 5 6 0x51ab69d94f5ac9f83793f4ec31e47a825589d837ab652c9f)
(br 108
(ke 5 7 0x1461635046758f23c4fa965acb30bb93b20449831ea5aee2ee52c3da82598868b0a8256c28d4f5acab)
(ke 4 5 0x14b13e5b4f5504b31432825793b)))))
(br 108
(br 157
(br 197
(ke 2 1 0x5b943)
(br 176
(ke 5 6 0x55aee282d0946559a632c5b8cd6343145b85b8cb63d6d)
(ke 5 7 0x12eac95627cad8caa3a2b6b68a1b1a0ab5b42dc2ad9356c1bcac8d0b1a17a5b9a650d6f)))
(br 103
(br 160
(br 176
(ke 3 2 0x2da6345b4bd)
(br 141
(ke 5 6 0x6d1f4478ceac65e51d2c6478bf1462ee23ca19365e8b78c7a9611e156d7aee5acb3)
(ke 5 11 0x4a9a6478a31662ac3342045b88f244cd1522545288e8da5585c8ab63599)))
(br 161
(br 181
(ke 3 3 0x136c69726996f)
(ke 5 7 0x66ccd97ac599b434c6aca31a66cd99596242b2518830af10d5ccb316d0b5434cb5dc2ca5982cda156583))
(br 159
(ke 5 8 0x21a5185e98f26d0d34cb18474ab60c2ad770cd16b30663cb1a1a5bd6511d1655acb3)
(br 167
(ke 4 5 0x6995931ab59f231ac491d11b18b23d65)
(br 165
(br 172
(ke 4 4 0x18519ab99852cc2cd6d0b9aee2ad9d)
(br 101
(ke 3 2 0x31a52b326358f)
(ke 5 6 0x17213632eb284daee8d8c1a3a498668c1a3a558d323c2ee3d82d8c1a3a342b28ce98d11b4758f23cb3)))
(ke 4 6 0x565594346698d2c233abb965))))))
(br 91
(br 160
(br 176
(ke 4 5 0x18d694b330a66866b2a0bd3156d)
(ke 5 7 0x30e26ccd2de67458d8d66427466866ac66345dd6f2ac33aa198d02bd776bd6311d16b6954f1a55b51b))
(br 159
(br 187
(ke 2 2 0x28cb0963)
(ke 5 10 0xb921a2ac1bcb98bf1661668e91e0fa868c697269853d0d2ac3148e9bf66458c53cd362c62c634f95856b))
(br 161
(ke 5 6 0x2fe136ac92e2bc695af5dc5ad4f2de1360c54358d1af5dc6bcc196b5bd65)
(ke 5 9 0x5bc7c8499631a6a7a72b59650cab1e68c4d977434434b7b3a3342f5a54e559))))
(br 139
(br 160
(ke 5 9 0x14b684bd46cb096f2cc2cc58cb791e558584bb85eac64797e0d353c5f8af08f29e664b7961294cb)
(br 156
(ke 5 7 0xbf0a3564bf2ee5bd592ccbd15931233abb9652ac2fc5dcb327c564a5)
(br 167
(ke 2 2 0x2945e8ab)
(br 82
(ke 4 5 0x6598b0b335e3d8cb5dc196c699d63d4b)
(br 85
(ke 4 6 0x19ad096662c8f63c204af)
(ke 5 6 0x2cc5f85985dcb3564a593e688af2d62ca478d3081126d7b1646c24c7f63cb352cbd))))))
(br 85
(br 181
(br 160
(ke 4 6 0x478bf2de33458c8e8bf9596759916363463561)
(ke 5 8 0x2ca3891e2c2598a30c59a6b18bb97e9f95905996f316de8a795b6344fc1f269a9e37eac97743539))
(br 159
(ke 4 5 0x14a2fc7b18d2cad9966478a3)
(br 156
(ke 2 1 0xac90d)
(br 153
(ke 2 2 0x23c65959)
(br 95
(ke 2 1 0x5bc8f)
(ke 5 7 0xb995e4085fd6331e23d631fc4f966326b78608578aca1a6589f07b182bf819a2f286b1e6bcb323d4b))))))
(ke 0 0 0x0))))))
(br 157
(ke 5 5 0xde47a862865b8378ab11d6856f2dd5b0bc96756c9f)
(br 199
(ke 4 7 0x14b0609cf62c8f52c9faca5ac66541)
(br 181
(ke 5 7 0x28650423ccf11d53cb902b4b933d7d0b291e11d4fcb708f16e31ac4a8616ea0ade29e504ab)
(ke 4 5 0xbe8ab0a091e5b8b7594a194114b5f4b9)))))))
(br 125
(br 108
(br 97
(br 161
(br 183
(ke 2 1 0x5dd65)
(br 134
(ke 4 4 0x2b22bd831766486495ebb96b)
(ke 5 8 0xc69992da36afe478b68bd13a4f8af0ac96560c325770bbafe60c8f09d2da2ca60cbd2bd1b)))
(br 160
(br 102
(ke 4 3 0x4e97ab0844b320a3664a9)
(ke 5 8 0x4a8c695f654de93a2c65796b07b274c717f46cb08d2ade5e88d96f036a36bc96116658d6d))
(br 156
(ke 5 8 0x18f18f57cd09650c707c93ac6ad614e46d8f15e16a33a578e22be5bc579832cc60d6343559)
(br 165
(br 178
(ke 4 4 0x9b2e62bec2a1a2c6664cd)
(br 187
(ke 4 5 0x2be5650d236d0b3a14ac696d)
(ke 5 6 0x63db33466355f63cbf886abe635a116d2bec48868afada2da434af0af63583)))
(ke 5 5 0x635990d52daac8b6ac2b69651a170c5b55916b6356f)))))
(br 157
(br 95
(ke 5 6 0x16f1aaaf93e2ad8d2745dca3166558c91aa66855cacade342d197a6156106d6656d)
(ke 5 6 0x2449f0932b2b789335413eb7992b6813eb68af5bcbd))
(br 85
(br 159
(ke 4 5 0xb09bf5858d0cd594c78b198d58cb9aee63d41)
(ke 5 12 0x434b18de8bb2bc5f9bd31eb18598af18f17eb199a2c6c68b1ada2c64ea824cc177304af17727d43))
(br 139
(br 161
(ke 4 5 0x1725d93e0bb27ca711e2d62ecaf)
(br 160
(br 182
(ke 3 4 0x1765295e2fc69963)
(ke 5 7 0x1662fd9504e9021665299a5996313a2a4698acb7a5e831ca50a51ecc70b927c5f8932758d))
(br 165
(ke 5 6 0x5787b2bd7708f60cc785996329d8d2ec27c9334cc1abe0ceaf232659b4263d65)
(ke 4 7 0x18f29c5d9aa5945282550d5642cc9f))))
(br 175
(br 99
(ke 2 1 0x16f30533)
(br 79
(br 105
(ke 5 8 0xd096f674b291e3526558d06491eb68d09a162d9d1a963423d6d16d5fd4b06ab3a5b54111b2de43559)
(ke 4 4 0x2dac189f97e2f4bb30659933))
(ke 4 4 0x6258934c2f5651824fd0d29c4fc2554113f2f4bf)))
(ke 0 0 0x0))))))
(br 105
(br 142
(ke 4 5 0x17d45ca095f0bf55c5b89f5bd3b)
(ke 5 8 0x28252d812d61825bd59286be8579570b709f16e578932755f057c9f1572865b8932758d16f16f5f53b))
(br 99
(ke 5 7 0x5ccaf65d1715f0c12f4c352c2968b95f2d6ab8274af054b3a5ea821fe57d3f)
(ke 5 5 0x13f2fc5ccab9762965296e5e8c352d1d30455c4e8bd2d4c9))))
(br 127
(br 120
(br 103
(br 160
(br 122
(ke 4 4 0x59a3a2bece868ada23ab8b2e34563)
(br 101
(br 142
(ke 5 5 0x2a65495265d631632bc11e236cb9525a857c8f15365c8b)
(ke 4 5 0x692acd1675951992e48d2bee09851a22bd6d))
(ke 5 8 0x64cb3146c78b39af31e1a2cbac615631a598de98f634cb96a4fc9309319710ac6ac60d118d2cd632bd73)))
(br 161
(ke 5 6 0x2cc6884598d5c4ab045aa6599ea051b36a999631231a3343456d54d73)
(ke 5 7 0xd996f2c6598c0b06af86599d54ccd31a0dabe8ceabe9c859816ac09263d53f18d32d5b)))
(br 106
(br 101
(br 160
(ke 5 7 0x16d2058d2de2d623cb119919758c7b32ecc9852de63424c2cca7674694c696f5c489)
(ke 5 10 0x153061cb354d8d16f5f45bcadabe06d2c4568b322c23ccd09f2d623cca93aad8a98a35bd3b1972c65bd43))
(br 97
(ke 3 2 0xa1a824e4af)
(ke 5 8 0x2fd630f519d18a5faa650ca31432bc2a6b984e8d233423d6d4ec4ed412fc0934fcc72bcb3)))
(br 101
(br 104
(ke 5 7 0xb1a8257d6709f2c6c696f504af9662b632ab798d09f09f504b354c65c1fc5b4c954d43)
(ke 5 10 0x5c830cc6ae2b1b2e5bd4114157c9d82742a458afa9dab617263543))
(ke 5 7 0x2e66189d97e5cc63a820d26695e61856a7e15ea185b4b34ecd1))))
(br 104
(ke 4 5 0x3693f2ec6381b56d30467491)
(br 103
(br 161
(ke 4 6 0x2a4b98bd17d30423c5999a11e609ea2d4d5)
(br 160
(ke 4 4 0x17311a54858c8d6345c4d5)
(br 156
(ke 5 6 0x32d53304c36755f5d465aa6ad851aa6244bb0bd2e5590c1ab258caf0cb0c718d334f51822bcd5)
(ke 3 3 0x57cbb5ccc13a42cd65))))
(br 116
(br 99
(br 160
(ke 4 6 0x17958d9731a32e634cb0b3163635732746751d)
(ke 5 8 0x658ceabe0b56746093ac993e30c274bd6055919d54d390b32be58d3f))
(br 97
(ke 5 6 0xad8bd2b232ea195f21a2f45f54332cc10c696a2a541)
(br 101
(br 96
(ke 5 6 0xbaaa6ad95f286286ac8cc89d0a52b25e8acb0a33630a604b15f53b)
(br 161
(ke 3 3 0x2a45a8fe2fa63571)
(ke 5 7 0x1022959d274a9aa65d9632758d0274bb67458d1d2a54115f19d2fa5a8af95e2a656454d5b2ed39)))
(ke 5 9 0xb5444b993f16a4e4d51733042f53b0afa7e504a998a0bb16aa08c12724ecbf))))
(br 161
(ke 3 3 0x6d2e26696f)
(br 93
(br 169
(br 156
(ke 4 5 0xde95f59d8d1af6142f44e98709d3058b)
(ke 5 7 0x1891af30ec585948f57dbd1660f24e86bc733046bc2759909d1825e9120a361c9f4cc65d41))
(ke 5 9 0xb312e57c13657d83634b295b15f60cb30b35cc57c6356558d3f0b59832ca6245e98556d390cbac65c541))
(ke 5 8 0x9d15f1392bead8c695f54ccd0ad13627265856c790cd2c456d391e4a093f2744e4c12ccc7)))))))
(br 135
(br 122
(br 105
(br 169
(br 190
(ke 4 5 0x15a2f5bd056a66ba98d0b314f2f423cb59433049d)
(br 100
(ke 3 3 0x2da2f4ba96550ccd)
(br 103
(ke 4 4 0x6358f634bc94116f50d6b)
(br 73
(ke 5 9 0x8933423cbd2da2ca27c4ea66ce8ad19d2f423d6d17950cc104499a2e58d)
(br 85
(ke 5 6 0x11118b50d8f2de225114cd9d088b32b6888b1a2dec3b0e47b7a322a7844b1a63d6b)
(ke 5 7 0xd516530411218e6097a6356b0b363c3041466e4c123d330bb182a1a2214344463d332cc9f))))))
(br 175
(ke 4 6 0x2756562c9cb3a282b78ad8c5a9ec697d)
(ke 5 10 0x286b28b1a8219e65d97674ab0cf2cac68b28b299ebe8b296ea195b0c599eab85bd43055b1ac597d53d6b)))
(br 103
(br 161
(ke 5 7 0x55b42d0982c1996b595e35e15e59b166a8b58d954c2a6468c6ad6166668a9ada788608658b33c57d)
(br 160
(ke 3 4 0x16d58cf10d56745b4d9)
(br 89
(ke 5 10 0x6358d326a983355363c1e251b0632caf862cd5594bea962725f55b)
(ke 5 9 0xad86097554cce87894626c64cab5dc5f5830528d128c5daa632c32d5f01a4a7176c58d95954b))))
(br 190
(ke 3 3 0x4493a13aa18f1)
(br 106
(ke 5 7 0x14113316333a49abe2dc282444cd52d9918f16e4e96f45c67431a558b750d6b)
(ke 5 6 0x11ab59562decc9415dcb28635b52deaf8a1858d8d2dc2759d5acd9)))))
(br 116
(br 105
(br 160
(ke 3 3 0x4493a13ac68cf)
(br 156
(ke 5 7 0xcf2be13a4ab424f8b589d3542a55304fa1a354674c797554cbeab211a274b1)
(ke 5 6 0x1812a6cb98d2a6cb91119732d7d19719ecd8889735ad43)))
(br 101
(br 175
(ke 5 7 0xbd1aa172c6858ccf2343e8b924cf10d0a663422954b434b78a5852b4658d7d)
(br 103
(ke 5 7 0x6aa96296be886ad6564c9aaeb99435ac355591595dd390c69e25bd41)
(br 139
(ke 5 7 0x33231c9d65c4eab224d0d0af0a9294624935f46fcbe824d4b29ecb98219b152beab627253d6f)
(ke 3 5 0xa0ab655ca194f5acb7))))
(br 160
(ke 3 3 0x54b3a5e98d)
(br 156
(ke 5 9 0x51aae37eac8ab95966cc788695b60c55d770b357c6745657554c15e55dbd0bd5d57d)
(ke 5 6 0x17621ab597d1bd31a1e217654afaa58789430bd364b30b32e6a19262ec6c85d5432f553)))))
(br 99
(ke 4 6 0xbb94656cb58af99619619a58cd950436553)
(br 95
(ke 4 5 0xb596b5cc335412b655ccf)
(br 103
(br 160
(ke 5 5 0x66866ac66748d18f5b41564099a578674b591a5b4cb)
(br 161
(ke 5 7 0xab8649465d55754c674be9832bc28cb1ad6364634cb)
(ke 5 9 0x33add9932fa2fa51a965ac60cc68d90a50d95ad3954c2eaa59630b95accb0af9862eaa9857a7232d57)))
(br 97
(ke 5 7 0x29658ccea86b58a5b1e5f453d712ee0d12c6c786699d5ad41)
(ke 5 6 0x58458c812de4ccd130261c8f302498a0ac6af8cba8650428c53a9e28250caf2ad6b)))))))
(br 120
(br 157
(ke 4 5 0x13e5fd573021926896b5bc5e4bf)
(br 192
(ke 3 2 0xc133c24d5f)
(br 171
(ke 5 8 0x19e12665539342af89cafa319710cd1aa2c460ad613e324d1)
(br 108
(ke 5 8 0x6a8ab19ea0b1e1aa28654ccf5ac618cb93e2a612a345412d619ea189d24c50cc9)
(br 185
(ke 4 7 0x2a6236cba9619733d412fe49854cc950c50d6b)
(ke 5 6 0x166344cba36b89463454f0cf32e32e3449350424cb897d50c53d6b))))))
(br 116
(br 203
(br 103
(ke 5 5 0x234ce97109b3045495ec0ad6579362b26c92a1724e483)
(ke 5 7 0x15ea184fa8252ca195eac858aa63023645c4cb53c6385648e97d27cc1))
(br 183
(ke 5 7 0x1a15acbe8ceab2cab42ce9592fa9d84753b54c1e5410c116b3425f55718132d4f)
(br 103
(ke 5 7 0x2fa504b930229eb5b1a5489109531a6c84997d11d214c1)
(br 73
(ke 5 6 0x33a304793022a6b58be85cb02be90d23a6088697d23ab5b425898912a474254b8b025ad8d)
(ke 3 3 0x53d810c6578bf)))))
(br 95
(ke 4 6 0x6350d166488b510d2545ac9d)
(br 104
(ke 4 7 0xb710a8693e6349115e2d42bc95)
(br 87
(ke 4 5 0x564c91aa21a4a89329c2ed4b)
(br 74
(ke 5 6 0xafa8250ca765543694b294b4341226797a16630d8d)
(br 65
(ke 4 6 0x30c498b70de5385399e0fa2cc29d0d13a65c9f)
(ke 5 6 0x10a2cc53a1a35433cbd06f31a2cc9d244324146678a71532825856f2cc7d))))))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube1_ : ClosedState 279 (0x1000102c000500000000000000000000000000000000, 0x1040000052003a00000000000000000000000000000000) :=
(br 102
(br 206
(br 121
(br 187
(br 119
(ke 4 6 0xc32845e8792de2745bcaf)
(ke 5 8 0x40999079053364b305290262aa667a6e1e4cb865b3257c579363fd3367c5796f1d96acba902664a1))
(br 183
(ke 5 7 0x6bca1342314599972f4284810a166431cc53ac909de5eb362bccc890acac98704528af20591)
(br 186
(ke 4 5 0x1993bcbd30ab9b3275b0664c6ac52b0aa995f)
(ke 5 7 0x67ca98d5b32332204cf1de2bdab199326cbae61b259ace19ecf99915e57d83))))
(br 117
(br 77
(br 91
(ke 3 4 0x21e3c99b5dc43583)
(br 103
(ke 5 5 0x16554c5d5830930f6a9b2e2a663ae628660c318cd97565d77)
(ke 4 5 0x5e89f5dcc1862ae619b15b5cc9f0bb2f575)))
(br 187
(ke 5 6 0x6142cc811853326590246c664c721ab98d90b797665cbd)
(br 99
(ke 5 6 0x2048b2ea236488c2862ae61762957554c66c2a6479162a68d94214e3fc79)
(br 183
(br 66
(ke 4 7 0x1424f8bd1663365cc2ed8333c5b84fa762422cd53)
(ke 5 9 0x3060c560d7f32213e54c7f94225c25cb714a19e3fca70b719132c9f15319160c8f165cf))
(br 209
(ke 3 4 0x63d7317360cbf953)
(br 66
(ke 5 8 0x8699e2ce7f95364cab833d73664bf85cccf1413fc4359b193306306cc98f54d75)
(br 44
(br 220
(ke 5 6 0xcc97f54cbf99959c61a1acb8c554c27d1b5cc2cac9b062a615b32ca98a11e575)
(ke 5 6 0x19ea997a664ff234528ba91b2a64f8cd9372e6618c189baea55cb7))
(ke 5 6 0xc298319f0c30bb5d50d5ccbf854cc32a6508f22242ec27cb320599))))))))
(br 119
(br 194
(ke 5 6 0xb99630cf31c5eaea0f6998bb0c72c6cbaa6186356a986195358d77)
(br 103
(ke 5 5 0x17663c5e863aea1462c6ab8bd5dc146408305372f573)
(br 183
(ke 4 4 0x30c2eda3304578ccb22bb8c7)
(ke 5 6 0x1fe176a99730ff2a632e618b19462ed3719754cbd08d1c227c3566083057365cc366577))))
(br 123
(br 105
(ke 1 0 0xab)
(ke 5 9 0xb9a2ec999e67c599ab60cb185598517a434cbaee322214d1ade04299e2cc9118536433259aee70933))
(br 108
(ke 3 4 0x2c6c28599867d8cf)
(br 105
(ke 3 4 0x2de7689b43c23cfb)
(br 125
(ke 3 3 0x3b5a10c764c68d85)
(br 112
(ke 5 7 0xcb30a19e306cc8594cf2c6c29652c6c282cb0635eb79660a133c2042ed992cc2ccaf5dcff)
(ke 4 5 0xbb92117e2ee659fe0c129c6588d97533cbd)))))))))
(br 178
(br 222
(br 194
(ke 5 6 0xd78fb59cdbb260ef304af0ef55c2b62adb70eb3059905dd996ccf3)
(br 204
(br 185
(ke 5 8 0x1d656c769212245c836831c49384a17c4304508813142243acad902305a9)
(ke 5 6 0x19b2cee084db52372cb8f360c78ce08e08e09d6b38d78f898acb8ad9436a577))
(br 144
(ke 2 2 0x1a15cd93)
(br 224
(ke 5 7 0x10f1d6bab2e195352b7b1e2b66a5830c70c75bc3059b5fc68557)
(ke 4 8 0x764598e2d4b2663ccb832ec7bb2ca8e9967684bd)))))
(br 230
(br 194
(ke 4 6 0x2f67991b386e08bd8c16bc6acbd9f60ef30557)
(br 94
(ke 5 7 0x2c22c6b996f68475afe2de5ed9b1a9286cb823ccdb52ba83ac5bda12ea4885d4eb28595)
(ke 3 2 0xd49d690a425eda1)))
(br 238
(br 186
(ke 5 7 0x332372bb9debd9731af664665932fe11ec78b993765ceb)
(br 194
(br 87
(ke 4 7 0xb3142364284f71de1fe60860b32326664f3)
(ke 5 9 0xc9b6a6ac7d80b27f9665595b384276c98a12ae2b6cc9d611e778c99993cdb7))
(br 212
(ke 4 6 0x16b7d49b9733ad5b182cc83ad7b0c164cbd)
(ke 5 7 0x784ad8d7921764e08d7840b6e2bd9331e2b6c1856dc15ddf50579e60fe7595b22411a314eb30599))))
(ke 5 7 0x35eb7b6accb422f46bdb91995d456c13648b423325cb822422f595))))
(br 186
(br 185
(br 118
(ke 3 3 0x15335e664734c5)
(br 117
(ke 5 9 0x28666ca08c730a528fe33c8692614a5e8a193ea985d96e0fe27ccb9e618e3ec5e863b32434c3)
(ke 4 7 0x1424094318e18627cc13bc7d8f7)))
(br 199
(br 118
(ke 3 3 0x32ed0a865e999)
(br 119
(ke 5 6 0x619d63665e8a19af1426786cdab2de65d770bd30a2f59b0a14dcc313727cc1)
(ke 5 9 0x86953614c32de86b9a2a6d999914f14a5e87f8bd5fc3469b99b65ceb)))
(br 101
(ke 5 7 0x6e4798bb9fe2b66ad530ddab6cd9d654cb797a30acd89f061b56bb9de2b650ced)
(ke 5 7 0x1af26e176a994119766ceb0c30f65046159b0c15dcef19b35e2a64dc4eb822e4ed))))
(br 194
(br 119
(br 71
(ke 5 8 0x1970c36ac9d864d6b63c5ac1ec67ad64d982585571635fc1cd54dab0c155d77)
(br 215
(ke 4 4 0x54d975dc65cf32842f44dcc117333cbb)
(ke 5 6 0x30c79863af65dcff4ccb199954dd30b98af30c3ec4cd530a13fdd330466467860b261f63057b0c15ddc1)))
(br 117
(br 153
(ke 4 4 0x26e3cc638cf85c982bb973)
(br 230
(ke 5 9 0x17f1fe2fd7b29e54c54d7719b56c2e42fc186cca1aad8a9b565ed731732f65dd57)
(br 187
(ke 3 4 0xadb6e86973684bd957)
(br 189
(ke 3 5 0x1ab3fdbf2763cc4859b)
(ke 5 11 0x8685990d10621ad0ae637e3fccd94137e54d99326dc8d0ac22a66384f8b93cd67)))))
(br 121
(ke 5 7 0x67b56b9857ad615e6ab7a37a55ace36665d770d5166bd8b597b2ce5dd99)
(br 123
(ke 5 7 0x9d9666cb262cecf99f1b26a99b5cc24446ac60b367d770b71fe5dd33)
(ke 5 7 0x27656d5b2c6658af21e1fe2ad671665799e1412cc58c504af364734999aa7d8d3)))))
(br 117
(br 189
(ke 4 5 0x27646cb78c71733368695b)
(ke 5 9 0x1612b621ac8ade315532763cc504cf15327c1e4665a930c2949b886b2e4859b5cc16e0a1434c33157f))
(br 173
(ke 3 4 0x5cc6c9ee3fc3fced)
(br 103
(ke 5 7 0xb09910810d90d92f4f71e63b5831aa3dc58cef2f462850b3243573)
(ke 5 9 0x2aca50a53dc6a8d30b31bd204e11de166798799da046cfb364a087d8d98ab3ccd52cda1))))))))
(br 118
(br 117
(br 96
(br 99
(ke 5 7 0x19e428538b924c65852aa6264bf17217d2945b98a0c521cad39c1acbd)
(br 103
(ke 5 10 0x538a513e54d6f13e60cbb84fafa19617d27ce75d48f0c0a365e84797d3144d4b9)
(br 94
(ke 4 5 0x5d55332c7fa861963fd67)
(ke 5 9 0x11617e39cadb4a114a18b9ace4f8478ff21c31e4797d1fe909961af1995f48f2365bcd3))))
(br 98
(br 54
(ke 5 7 0x7919e489bd0f2b2828d99236d28295991222f57d05e8e724575)
(br 60
(ke 5 10 0x2c9210529ce868c70a713516e638a548431c5da1a22ce718f11e2a6a7996ba85392a18e665a5)
(br 72
(br 105
(ke 3 2 0xad39c39c8f)
(ke 5 7 0x6722cad14a2ec5d439c8b2365b84594e05288b5d4e731c1ce4588d87b39cc0aea2ea5297a254cf))
(ke 1 0 0xe7))))
(br 86
(br 66
(ke 5 10 0x32c7f84493e39c2de6996e2ec34ce104a9c25f8a9886996ba82548f21a67839c790cf34cc7)
(ke 5 7 0x34c30c23ce705dd0d39cc70a1a422ea63d0d32c790ba89b34c47ae686aea22c39cd331c2ce5e89533c91))
(br 112
(ke 3 5 0x9f1962fc5cb3252895)
(br 82
(ke 3 2 0x26c5c8da2e4cb)
(br 76
(ke 4 7 0x34c22c698baa1a428c0a362ea46c6d2f4cb)
(br 74
(ke 3 2 0x83214244d3)
(ke 5 9 0x63d812ca5f448863b4a5d424ccf11b17e34cba93e44822ccf08d99e4882148934c9b14e2e4bd))))))))
(br 96
(br 105
(br 94
(ke 5 7 0x4887117d274ef23c32c5d48f22423c23da52b42fa54c8f0cf50c9b)
(br 144
(ke 4 5 0x64cb9aa632e63aea1ce6657f2a6c99651ce2757d)
(br 154
(ke 5 6 0xb79de27c7391e0c323c45d6727430c4390a2b44e9ce638c797509d5cd53)
(ke 5 7 0x4e89107730c2456515713abaa1e4cc21e4998e2289982c9224285d4b591e12227ce9091314e7))))
(br 103
(br 115
(ke 4 5 0x5dc558e2bea42a994a2ac5da6e15a638b9)
(br 66
(ke 4 5 0x7faee6bc488c719926a484ab)
(ke 5 6 0x24c594ab1812ea7f8518ab32c0d22248f2862ea569227f97a12e6585197a4789095631cef)))
(br 101
(br 127
(ke 5 8 0x5595f30c6bd532c64689f09d24c4d8a33a4186b392123c28ccc89a98ec8839c5597a28d43)
(br 141
(ke 0 0 0x0)
(br 139
(ke 4 6 0x1b55718e59d9909d54cb78a3)
(br 99
(ke 4 6 0x56899126274314a539c39d53)
(br 119
(ke 4 6 0x23c5e9215f45dd6f04dafa5dc3a59927426d53)
(ke 5 6 0xe621c9094a478ba890afa4e89085e89f4ccab0590e94d4b9))))))
(br 115
(ke 5 9 0x1932f65fc485733eca989309f14a5d89f1269b953133175294ab0915f408a1649f2e4c50ad14a274c3)
(ke 2 1 0x8526c93)))))
(br 105
(br 173
(ke 4 5 0xad12215a6389d1ab2f4122569892de694bd2250f)
(ke 5 7 0x17a4287791e11e4d91b2f46945692a488049684bd2442f46909139cc5))
(br 99
(br 103
(br 66
(ke 2 2 0x26c538ad)
(ke 5 8 0xbe9812f42fa5e98a2546d0c50ad97a43cbd1e6b9aea2e624d1b05ccef2f5630418930e930d7539c91))
(br 173
(br 135
(ke 4 5 0x17a86aa65e8a5172738a3)
(br 141
(ke 2 1 0x1652f4cb)
(br 101
(ke 5 6 0x5689913a2e4bd13217a4e8a509b2e42b423cc51e4e7)
(br 78
(ke 4 6 0x17e2ac4984993617223cc339c3a59d)
(ke 5 9 0x17a0ff33e4897b21a488911b4c50972b4264a55d4314b908695a3147939c59563)))))
(ke 5 9 0x22c3c89d39c4ccfb0c53cc65ca317630c604f32f42e4cb0f32ea528998be99d2945fd7539d77)))
(ke 5 7 0x3842648d89714a65afa2141b5752c65e91b244708ba856895244a50932e4cf)))))
(br 158
(br 94
(br 78
(br 106
(ke 5 9 0x1772ae5edc12e61af7848d6142846acb9b0a392715fd3ca735890349661ee7c8b995656d950f71126157d)
(br 105
(ke 4 6 0x22e5acef08f3dc3e4f31660b3604e7)
(br 108
(br 115
(ke 3 3 0x26ece93605f4dcb3)
(ke 5 9 0x5bcb089b19d0af64cc09976945bd9d19d605770b316f3e59518f15e4dd853cc878c7))
(ke 4 4 0x5dc7b11a654cb3dcbe8c70cb304e7))))
(br 54
(br 108
(br 210
(ke 5 7 0x9b8eb156609612c63125dcc29ee326624c28c2b023ad1b)
(ke 5 7 0x64da918f705651816e51b11b70446cab0e70b33dc79a6ec2989))
(br 103
(br 177
(ke 2 1 0xc7304e9)
(br 87
(ke 2 1 0x738f3)
(ke 5 9 0x1e650cb999316f1852fa638eb1cec09822cdf3024cc72de60b9e2c23fcb78c722c34aad8508e95cd1b)))
(ke 5 10 0xc2ab674839ce93043fcc29672dead9776acff3ac2fa749821fe7987f9ee3bc3dc694c139ccb)))
(br 66
(br 206
(ke 5 7 0xff1d646c4933c3dc46c49364304c70e91c13ac739a1204124d3)
(br 210
(ke 5 7 0x2367597230439d612e5673ac6096133c3047398e1822c27c9b2181584d3)
(br 196
(ke 3 3 0x1b2654698e7)
(br 208
(ke 3 3 0x33cc7172758e9)
(ke 5 7 0x3add56a465c50ce0b1ee69b90f31d65799b18e748759ce0d91d6598e956c156698cf3e595)))))
(br 90
(br 117
(ke 4 6 0x13e31c8346c4a8164c730439cd3)
(ke 5 10 0xaf6757730a6c85799e79867985356738658cf1aa6082cce734c17730c559822bc11eb78cf34cef))
(br 108
(ke 5 8 0x7b89b2c61128d823c89182b08c790f2ac39cb090231c614b9)
(ke 5 7 0xb99d60f91e6be9a6698e70cf46c2453708f584558bb8b59de15a738e931cc1))))))
(br 124
(br 108
(br 183
(br 206
(ke 5 6 0x2ee4a9a305792a7986188f32e4e85787993a5287995f39a75485)
(br 196
(ke 4 4 0x1a6de8af08f65cf30b33dc9d)
(br 78
(ke 3 5 0xcb986578b73cc644d3)
(ke 5 6 0xe084abaae285085792a0e49510a60b7ac88af254254b30fad18f32842ac8508529595))))
(br 155
(ke 5 9 0x538e716e2fc3ac8f10a2cce73042fdab32617e33cf70f71ce57963)
(br 106
(ke 4 3 0x244d330c5793a2c6284f7)
(ke 5 6 0xda94a6a47149d1e64a84ab1e095644851d132264c9d69458c58c8513a69595))))
(br 112
(ke 4 5 0x738cf244a52fd6f2fa508489aa7b8d3)
(ke 5 8 0xab16f2ca6791e7589b89d3a42acb09ce6081266986095e778f30cf0a1266b98754a35944ccaf3dcd5)))
(br 194
(br 116
(br 96
(ke 4 5 0x274eb1a633d1b0592e4274c7)
(br 173
(ke 5 7 0x508a51ce27443cd50bb3fc3547396a1ce3fc5ccd50e72d4c7)
(ke 5 10 0x2746c8c70cb5dc678bb43c46c5c9d613a6984e8a5365b30a507994a4eb3a1a61ce6388d9b31b4b5)))
(br 112
(br 54
(br 99
(ke 3 3 0x2bc5987fa360b53fd63)
(ke 5 9 0x5dc5f9461ce15a679d61566c87f9771b26586c9862bc0922bcad15b26446c9b94a5d86c82c97746cb5))
(br 90
(ke 5 7 0x8d99e2ac59b6e1feb180ee598b26985cd1b1a639cc7063977254af)
(ke 4 4 0x6cab66a8f694a2a846850922365a5)))
(br 106
(br 90
(ke 3 3 0x56c9b39c6cc81)
(br 96
(ke 4 5 0xf70b92ee598aa274e70af1ce3ecef)
(br 89
(ke 4 3 0x2a9e615e4eab657af6664e7)
(br 125
(ke 1 0 0xd9)
(ke 5 7 0x8b097275772d62745085089b9eeadb823321deb19571421e64eb5e19e56c55831e5592e0a7244cf3cd67)))))
(br 108
(br 99
(ke 5 5 0x609332b67396616b3ccd392a13a3123688d8af3cca5)
(br 155
(ke 5 8 0x52982738b70e730c39ccf0cf3dc5acfb0bb96767c5c8b70f733cf3)
(ke 5 8 0x999af2ee27cf716a19e4a84e8c496631e5dcf32c6528529d60da14a6bcaf3ed1b)))
(br 119
(ke 3 4 0x33c658c715618e3ece7)
(ke 5 7 0x1961660b5264274a531c66463aee73b36cd93612663863aee284c71722ace715e3dccf))))))
(br 204
(br 116
(ke 5 7 0xd995b1a50eb2148d19e6791a368e73042b6698c72742fa368609a10c11b45799e5280d32757356cd5)
(br 92
(ke 4 9 0x2a9ce13a2544299e234739d61ce698739ee354c1)
(br 96
(ke 5 10 0x2eebb96f23c5dd730831266398333c285370a531c6d15a274599ce19e32cef09f12a6985dcef0b339cd5)
(ke 5 7 0x224ad85cd7339ca12cc9d09d2442edd568427413aad902255bd))))
(br 74
(br 244
(ke 5 9 0x2b631cb538432ab79e66943cd812c6679b21de6083645a98631c678799a62ce2fa58583304eb)
(br 96
(ke 4 5 0x18133cc18618fb364778d5)
(br 106
(ke 1 0 0xd9)
(br 112
(ke 4 6 0x509813ac604d496a2bc3acd30fb1773acd9)
(ke 5 7 0x60c698c197733cb393e34c6385c8b7a3667831d7719e579e61e63acfb)))))
(br 224
(br 96
(ke 5 8 0xef2362accf0cf3a43024f8759866c8c097739c27c1d2c0986177604e731c6a565)
(br 54
(br 90
(ke 4 4 0x1d21566c86c93a5acbbb226251b)
(br 116
(ke 3 2 0x5793a2bca5)
(br 103
(ke 4 4 0xa50a560446caf322529b21ee46cad)
(br 108
(ke 5 6 0x30c5794a46c4e99613e5f9932bc3cd1b0a52ac3cc7393a5987391b1772bcc7)
(ke 4 6 0x1a52b4eb0eb1ee5f8af0eb30c294c7)))))
(br 108
(ke 5 6 0x64cc89ee2bd6f15b5ec294ad93a0e763dbd64429502b3a69577)
(ke 5 7 0x1bd15a244d510a12e2cc9d19d18e354b509d0af294e9))))
(ke 0 0 0x0)))))))
(br 134
(br 116
(br 117
(br 105
(ke 4 4 0x214b924cad96f2d42d575)
(ke 5 7 0x18609f1b4ba8a9975214cb1164daea2e48514217d46c4594a6785e89317733cd9))
(br 127
(ke 5 8 0x4993a25c274b318158cc70b32bc2c64b8b30c71aaad9760c7214cf)
(br 135
(br 105
(ke 4 6 0x10e354a99661665b82ecb327c364cf)
(br 103
(ke 5 10 0xc995e4590a26cbd14a116c297d32a6646bc2ecbd08528575)
(ke 5 5 0x638bb95e5dca52d6c99852757356ccb16a2bccb0af1966c95b2746a97731cb3)))
(br 115
(br 105
(ke 4 5 0xceabeaf95b5fccf31d5b0cf65d732fa2b631d75)
(ke 5 5 0x1162d55b1264e84e9660da6acd92845997b18e2ecaf))
(ke 4 4 0x2cc953e4b79972d42ccb9)))))
(br 115
(br 108
(br 87
(ke 5 7 0x3023e467ae635e6855f1ab13764d771732eeab84e8b330a1f20da598b56d57b)
(br 123
(ke 5 7 0x15b6045f97f31ec9ae65589b19e3265995b5ac64d770bf0932cd9f)
(br 206
(ke 5 6 0x10a10a55d5f0c32be5098634d5b60415650b2655c9d)
(br 194
(ke 5 9 0x1aa488b364cbd8adb0234cab89927434cb50cb9860da2cc5f92634dab)
(ke 5 8 0xd085ab121562cc604605736f49d0bd18a1664e857cb32b6bd93a60c275736ac2b6508c56f595)))))
(br 106
(br 194
(ke 5 5 0x97245d51722a85095ede97e2b4638878c72cc6d1ab19334cb5)
(ke 4 7 0xcf06796a5dc5daee2bc698c76f57d1bd1d52455b))
(br 98
(br 105
(ke 5 6 0x5988d33a4696a2745685a8e20b36844b8ba98156c91)
(br 99
(ke 5 7 0x6055b294368eb19eb98adaea24c910da1e45784993ac984c8b915b244b3)
(br 90
(ke 4 6 0x32e2fa366ba9732fe33dab6746e423d9d56ceb)
(br 87
(ke 3 3 0xbb96633d21)
(br 123
(ke 5 7 0xbb17d176142cc8da1975dcad92e0974845993a1751a15cceb2d65989713ec98ceaee56c91)
(br 78
(ke 1 0 0x177)
(br 117
(br 186
(ke 5 7 0xd0ae635ea18d5afe31e33c2ed7f65c122bfb060f22454f025daf336478cf0975fd5b)
(ke 4 4 0xceb321b43c82ec7917322dbd))
(ke 1 0 0x177))))))))
(br 94
(br 105
(br 173
(ke 5 6 0x8943d7519d274bab2a2eac292210f5d4b510f2fe6fd93)
(ke 5 8 0xb31732bece8be94f5d45fd5f6cc5d59d04895ab9b561b353cb58baae62bd9718132e5d4ab))
(br 99
(ke 4 6 0xde98643cb98cf20c4797756c4e986ba8af)
(br 97
(ke 2 2 0x22cba8af)
(br 87
(ke 2 2 0x33a2d4b3)
(ke 5 7 0x25c2148b1752d45982248515a5d875843aea2eace9d6428ba8ba932ce90a2b64e97607f6ac2cd5b2d4cb)))))
(ke 4 7 0x45942499972b617556cb334c34cbb17e2ea34cc3)))))
(br 117
(br 108
(br 123
(ke 4 6 0x53899336628852dc215770a127c2f4cf)
(br 192
(ke 4 5 0x244c32d44a85a99e21463cb75dc214cf06d27d1b)
(ke 5 7 0x2de2de479971732fe5bd5718309323c2f6e1986b39732ee5bc9f16e8d8bb)))
(br 98
(ke 5 8 0x54c2fcc316f2dc5dcba82a9422facb8a5284cc865ca15d41c422c696046d09317d0f9674a12d4cf)
(br 92
(ke 2 1 0x42891)
(br 90
(ke 5 7 0x20c8d8936acad85eade6980e25e87c99d284cf5d4638ad865c8b264cb)
(br 186
(ke 4 7 0x991764085d9126782244d99ecb8c70cf34c54c91)
(ke 5 7 0xc08cb1a61a6ca99733e55c32cbb674c090a27618c91))))))
(br 108
(br 125
(br 124
(ke 5 9 0x5996332a6749518a28446cb530c5acbb0c30a717e4889f09f214628ce96a698478c09862ecaf)
(ke 4 6 0xd50b530c5bd9327c604c31bd35460c58cd5614b3))
(br 135
(ke 0 0 0x0)
(br 123
(br 206
(ke 5 7 0x51ade26cb70ab2cd771260b35dc9f050b028b858cb990a2bccf)
(br 187
(ke 3 2 0xc293a6f581)
(br 202
(ke 5 7 0x4e97e3156b2de63cb73e42de5bab60b7156c18b9ad65984d8af0af2f4cf)
(ke 5 7 0x66c66d8932655ac66a96b05cac6cb8c98c99f237eb189f274336558bd60585))))
(ke 3 3 0x2de68cb0885))))
(ke 5 6 0xc7b26be95e25d854841465db3e05dab607ac2baa488628678cb6146d)))))
(br 206
(br 70
(br 112
(br 66
(ke 4 4 0x54cd31f2cc99e32c2fc81)
(ke 5 9 0x54cd30af46cb50b55dc0b25ab0a236615a51ed11b34c9508d96a6948103a43a4552849105529599))
(br 116
(br 90
(ke 5 6 0x26a5fac677aa60bd304ff32c9d9f254c5bc9d1ab2c6c29a617a34d1b)
(br 105
(ke 4 5 0x16f2dc6189d0a346c2dec898554cc1)
(br 78
(ke 2 2 0xc1664cb)
(br 96
(ke 5 8 0x3425e8e715e3320ee2cd3515e3ac4d893254cf15439c21e5795f3fc2e675a36d283fd351f22f485)
(ke 2 1 0xaf32c85)))))
(br 115
(br 98
(ke 5 9 0x266275731335dc30475b4ab997f0c12742ec4cc59982bb8908bb9f25aa6e19960c2d43049d5dd53)
(ke 5 8 0x4d4ab1669a9810ab13ab985dcff614cb3041ee2bc428b34dc2e6a99965e8b9844b322f4d3))
(br 117
(br 98
(ke 4 5 0xcf60d1b5dda52a60933026796a16a33d6f)
(ke 5 7 0xf71a146c6588d9a604991e6991b1965a86593e34c3e4cf23c255370cf0896851b0b79962ee5bc993fcc1))
(ke 5 8 0xd309d2f42445bcd331458c559862ac5eade30a5bcb999e2debf855aee2a63fc5dd6f32cc1)))))
(br 78
(br 115
(br 187
(br 108
(ke 5 8 0x2cc4cc6198173cde859b3e508e08f930ad29ab4dc55d53)
(br 98
(ke 5 7 0x3326657d2a6266558b33045f4f7052a6630457cb30b368433ecc97f56cc7)
(ke 5 5 0x18255d992fa8786096a1335f47f97a16630c8f4cc609425e83ccbd3a4c7)))
(br 175
(ke 4 4 0xc12b62faad97531cbd0d91a35f4f9)
(br 190
(ke 5 6 0x17516599175484c298218234d331a6664c518ec98ab8ab97f34cf9)
(br 191
(ke 4 6 0xad8598ad98e34d3718231c5995b31573)
(br 193
(ke 3 4 0x1433e5732b6122608d9)
(br 192
(ke 3 4 0x1af2fc31cef0c767d73)
(br 185
(ke 5 5 0x4ccc519710f56d530d918218ac7a6ecb982c28cfab6336c989995b2ccc7)
(ke 4 7 0x2661fe66cd1999305af1991532f50f56cc7943))))))))
(br 119
(br 105
(ke 5 7 0x518930a32f42f48f0933a41463cd73314f90909574ec2de4f821d332f55313318e54cb786930cc1)
(ke 3 2 0x1fe608c154cc7))
(br 116
(br 127
(ke 3 3 0x9731c4d97a32cc1)
(ke 5 7 0xb784faee2a63e45bb0213ecba2e698664b70d345cc70af16e12a2f4c29b21b2658438b331cf3))
(br 108
(br 135
(ke 0 0 0x0)
(br 121
(br 210
(ke 4 5 0x67ccb8bbb0659cc7818346d813e55f)
(ke 5 7 0x9530c5bcb70b79666385595e0b996650997166314f95bc29431d8567c53))
(ke 5 6 0x2ce8b8f91425b89a966b78528bd156322b7aee0cb8b7885604f945cd3)))
(ke 3 2 0xa72d44ccc5)))))
(br 94
(br 108
(br 141
(ke 5 8 0x3025fb7e694f70b317757cc1b02d296f3cc136695813ac14e19e75b7e528bb)
(br 169
(ke 4 5 0xeb1ce34c5d8b78cbae6ab963)
(br 155
(ke 5 8 0x177694ab8578e9304e71d63cc1ce33d7309f19eb3867ade7b963)
(ke 4 6 0xf71e62ec39cc70cd9ee409172ee31c87ade3ccab))))
(br 115
(br 99
(ke 5 8 0x1731971d6b9a662eead864d332b6a9aea2bc3a430ca115632cc104799e304d3)
(br 169
(br 96
(ke 4 5 0xbb93317756c64d653062ee64d97)
(ke 5 5 0x2d4d31731a6de8c53ac8f56ccb2d4d595b23cd35d434c32c2eccf5d485))
(br 127
(ke 2 2 0x2eead95f)
(br 85
(ke 3 2 0x18534c32cc1)
(ke 5 10 0x1662fa5f8cf244429d61220f6679762d455c5a95e30421e1a61a6ba8af2d4694f71832be5dcc15f48f)))))
(br 116
(br 66
(ke 5 7 0x2a63fc43cba8927599e21e578ba875976408c10f31d6304c7)
(ke 5 7 0x448715d4b1863a360c218e2d47103d1ec6195331c950ff0cb23c890eb294c1))
(br 117
(br 101
(ke 5 6 0x265531fe4496a2361127f8c73042365a902bb97315359c63840a36133342205675bc85)
(br 99
(ke 5 7 0xba8d30c08a52451b0d321433c9f1865dca98a5164c1)
(br 103
(br 64
(ke 4 5 0x314a75d48d8ba8c522c5d44d9a524420cb5)
(br 141
(ke 4 4 0x2fc509362fd75175314214a7)
(ke 5 6 0x244a304922c2ea2490a3041ee5dca15d4911751771a575284c1049214ff)))
(ke 2 1 0xb391b))))
(br 121
(ke 3 3 0x1532ce5bcd3)
(br 96
(ke 5 7 0xb1aea3d98e5189b97326c5d9752c65bc8f15331cd30912ac224cb)
(ke 5 5 0x30cc716a4887b8b52ec54cb790e7c867ac699aeaa996f244d3)))))))
(ke 5 8 0x679c25a8c509b1ce68c7985bcf32bcd3023cf334ccf2d4f9))))
(br 190
(br 94
(br 116
(br 99
(ke 4 4 0x678eb65cb998130430585)
(br 90
(ke 1 0 0xcb)
(br 117
(ke 4 6 0x694a3136734cf1b4ba8c5)
(ke 5 7 0xb33541467f942274529961fe33cc314a274cb16660ce730443cc28615a5304bb))))
(br 115
(br 161
(ke 5 8 0xd79953726a5752ee609a30c13ac65cc7aaede8bb8ef9361a6d1b26183326d1b4a3562ac6a4355b93057b)
(br 96
(ke 5 7 0x9995634a21cd33565d8f7055ae6999832cdaf0c71d633c5d8d29962cca1)
(br 215
(br 85
(ke 4 6 0x2bc4e8bb16a15e638d30a7a6660d75)
(br 105
(ke 2 2 0x11e27469)
(ke 5 7 0x5dc2fceb1761d61ee7999e2e627465d7515e6383ac509d6349162747b99609113ad59830f76ccb3)))
(ke 5 8 0x2fe3521eed28eb1eede87589998eba86395e368d31f231c69b2625c59977274c5))))
(br 117
(br 98
(ke 4 5 0x204529811b43f90217248b2e678d3)
(br 179
(ke 4 6 0x284488999962d4638605b334c266658d32c231cc1)
(br 105
(ke 1 0 0xb3)
(br 161
(ke 4 6 0x1975d45d5731bd366ba8cbb4a3687f9822d4cb)
(ke 5 10 0x5dd7539aba871196368368b999ed28b50692cc3fc284cb30446c4a8c131daf)))))
(br 119
(ke 5 8 0xab0c71eebb8b511e50cd3176314f90d3054c8f34daf3042ec2d4305751532decf8608d355daf06d314cf)
(ke 5 5 0x1f25d8ab5dc485a51a4cf1a51426096a2bc3e4d30d531c2544a9222d4d333cf3)))))
(br 78
(br 115
(br 124
(ke 5 9 0x2cc609734ccbd84ccc12ecab8d33142ec699d20d3314b5)
(br 194
(ke 4 7 0x1d23064ccb3054cb36ad611cd266bb8c76bcc1)
(ke 5 7 0x286284c11665dc266639cd6bca19e519731cc10c11aa18aee8e697f6ac50dbf5dd99)))
(br 116
(ke 5 6 0x5dc7f8ef1853044f9822ae7c98534c798bb832cc165cc7)
(ke 5 8 0x1671433043ccc5143186ab8cb23c508cc8f93143042dd731961829d8bb98a7b8bb8f918a35631cb33ccd5)))
(br 54
(br 106
(br 124
(ke 4 5 0x2ae2bc7b8f311b2d43dcbb)
(br 144
(ke 5 8 0x2ac8f304738f31761562ce50cc13dc32ca196733c2d45d861493304b3)
(br 204
(ke 5 9 0xd99ee5bc739332cc39ccf31c6144a97619e2ccab0892cc538bf1363ec5518a6086acd4aee615a5)
(ke 5 8 0x2ce2cc59cf30ab39c59cf719e4ccef1ce59c5998239a39a609f60b52bce9))))
(br 112
(br 99
(ke 5 8 0x2bd971d6294a10eb59c142b79652cc1a565ce731599)
(br 90
(ke 4 5 0x2ec5f91b2fc678af236c2963)
(br 194
(ke 4 6 0xcb12a176598ab0fb724ad0cf0cf2bca5)
(br 204
(ke 5 7 0x7583cb7a734176cb8deace5fde50f71d6d183dca3314509a5352734bb10f2bd77)
(ke 4 8 0x618cf14a2b41424598a2eceb0bf1427b8af)))))
(br 116
(ke 4 7 0xc366439ccb97f794e69f1664c50c71a530585)
(br 115
(br 96
(ke 5 5 0x5283931452b3211e33c4ccab3e411e658bb96631d85)
(ke 5 10 0x11e618971362fceb1562bc5d84882047f3ac5ccaf1760bbb2e5957331c6f57f664c5))
(br 103
(ke 5 7 0x1750a146ceb14319611e779fe50c758c89813e4a10cb59cc10c7093049284408408a1069604f93acc5)
(ke 4 6 0x30d4334a266b38b318a608b5))))))
(br 90
(br 86
(ke 5 7 0x2ac46ce13ac27cd3254908e706099e182112204e73ac46cd29c2354f9)
(ke 5 10 0xaf3ccd50af12639cda9c560473857acad99c934cf90798931613842acef3e43e4cf2543e577))
(br 186
(ke 4 5 0x67a4260840956a199e609f2568e9)
(br 86
(br 210
(br 124
(ke 4 5 0x3043c98a584e70f73842ecd5)
(ke 5 7 0x615773bc679ee909aa19e60836e6098633ceb0724b0b5ec29ce2ee664e1))
(ke 5 8 0x73982d78fb1c2c282acc51d6069314c13e44a80d26998235521))
(ke 4 6 0x6a8b90e15dc6782dcd509134cf90f93a46f4c5)))))))
(br 222
(br 86
(br 115
(br 194
(br 125
(ke 1 0 0xe1)
(br 215
(ke 5 7 0x43cab8c16e45cda30abaca5ccc70a9b6618e60aee21e3acbb8bba6631cb3)
(br 224
(ke 5 5 0xa10f227414263982336332d98c15dc304305770c131cb3)
(ke 4 5 0xbb9663689d6644e87f96631cc10b32ee2748f))))
(br 94
(br 192
(ke 3 2 0x3fcc131c1f4b9)
(ke 5 7 0x1732fe594850b92150f13710a7585098eba89b8c730432eb597702e5c15d55b1d15cda5))
(br 96
(ke 4 6 0x3e5a51fed1aa631dc15d45dd910288a51b599)
(br 124
(ke 3 4 0x1e55310a758bb)
(ke 5 6 0x56c812ca6ab822e643c6a95eb289986d06d16670ab6cc87046d302604a197f1b469577664c5)))))
(br 117
(br 112
(ke 5 8 0xc0830ca1196bb8da12420cf908156c4a8d309534a5c90a3725dd85)
(br 103
(ke 5 8 0x2f4314810c70c7314a1172142314449421a43e48523c5d4ff17231cc1)
(ke 5 9 0x54c7f8da1a642842aea30c284c717211b21c5985e9a60ca27cff069886618a998e6089d95317730cc5)))
(br 119
(br 112
(ke 2 1 0x578bb)
(ke 5 10 0x4ccc33042c66386398a34c13631c3686f21c6189b5d4a1286314c133c2d67c831cfb0a15dd8506d33cd5))
(br 105
(ke 1 0 0xe1)
(br 123
(br 103
(ke 4 4 0x5786d1c22246d2ca369c2304a3)
(ke 5 9 0x15b27c7c8b32fc33e3697630a142e0b0a624d2a4213a2bd330f90bf0de27d5b0ab13ebb9466a8c1))
(ke 4 6 0x1fe51828ca14dc7f95e2150f))))))
(br 108
(br 194
(br 89
(ke 4 8 0x181356798f71ce3549d04e8d564c6d13367c46d63)
(ke 5 7 0x13a3694a2e45dda50b96bcb18528f711b2a67587b8f32e41e68d95eb384e95b18258ce9))
(br 202
(ke 5 5 0xbfad6236c08c0ab615b6bc59ade2d6d393a26d732c68d9f2254ad8855bdcd)
(br 178
(ke 5 7 0x66d8916f6bcbf8b78957342143cc6d0957358116f31233617242b02e085bcb319363c3dcd78c558da9)
(br 208
(ke 4 3 0x77de559c59a6a1f14d581)
(br 212
(ke 3 4 0xefb5665cb795b)
(br 154
(ke 4 6 0x17215e7bb123ad6f0bb54c5cda5)
(ke 5 6 0x1771ce53cbb98f705672ee705372cecb98135e266e3ace735891ab32e63d73)))))))
(br 96
(br 106
(ke 4 5 0xe093ac286d089684225a5)
(br 115
(ke 5 8 0xcb284cbb0a11e0da508ca2758531c23c50aca1530c365ccb0508a50e4c75d4794b3)
(br 105
(ke 3 3 0x2ccc2aa67796f)
(br 117
(ke 5 8 0x26c685532ca5dcff15331ca1106678604b287f8c75d4a10a19fe30c5cd53194cb)
(ke 4 5 0x10f32cff0ff31c8f55d372e60ff32ce90cf31cef)))))
(br 54
(br 106
(ke 4 4 0x15b205a9312b28ad88915b20585)
(br 103
(br 87
(ke 2 1 0xb36cce9)
(br 117
(br 173
(ke 4 5 0x3fccb22c3fc671af18a8d833645a6e46ca3)
(ke 5 6 0x14a2248126e31ca114e1676049bb2e0beb98c75d5df04dd4f2deba831ca15cdc9))
(ke 5 8 0x2c6748e918a459e6638458c743c31d1b0c728c3bcf7)))
(br 115
(br 87
(ke 1 0 0xc5)
(br 123
(ke 2 1 0x2cccb)
(br 93
(ke 4 4 0x54ccb14222c3a49d56cc7)
(ke 5 7 0x30c528639d62cc1c4ab12e11e3a43fccb15b0c73acc521e45850843d5b5d49d))))
(ke 5 9 0x10f186ad98e2ea1671671a49316630d5b3fc3fcc70c09fe8d8c49850bb5d55332ceb))))
(br 78
(br 105
(ke 4 7 0x2ceb99852ea4ccb79f21ee5995b)
(br 115
(ke 5 8 0x6a85298e18131d770c75cc2b630d5b4cc5298eba90f15e1fe31455cd50a531cbb)
(ke 4 7 0xc73fca11123fc6390f35431cf307b8c7354ef)))
(br 66
(br 105
(ke 3 3 0x9f3ac951561532e55b)
(br 103
(ke 5 7 0x31c3fc931066386394621e579d2116b39772e62eac09d2095205433ac286758f70e72bcb9)
(ke 5 7 0xcb0af39c3a57354d430ff56c624c0ace2cccb0cb2e4eb)))
(ke 5 6 0x694698b9694e7604354e6b121653ac284d565432c638a195b33d75)))))))
(br 186
(br 105
(ke 5 8 0x1612fe73b0a56c1c4c115b3dc7c85fcc13bc8f15b3142ad43)
(br 115
(br 99
(ke 5 8 0xeb6bc6946d2844ccc556c65c54d5b1d2c28998274c356d770a12ac1d62ac61953284c1)
(br 96
(ke 4 7 0xbb9532a674b0a658a995669c9b961)
(ke 5 5 0x971f21333155b50d5331454ca117275854cb90eb4dc1d6ad9ab584cf)))
(br 117
(br 103
(ke 5 7 0x6d3145c95b54c63d852e615b3fd972841fe5098231e65d43)
(ke 5 7 0x604993fcb554ca131e5dd815bc5c8a98a19fe60866cbbb0263850cb78b932d97))
(ke 5 8 0x608d5aa6c297718533cff19723ca184e8cf3a4c11567789b9ee06933cf3))))
(br 210
(br 173
(br 115
(ke 4 4 0x5ecd92753367cb33dc2cc23cc330457cd3)
(ke 5 8 0xb984d8c517213e33cb3364f709d8ff60460b0246c304c72e665d771775eceb))
(br 203
(ke 5 6 0x3e460ad66ada71853fd7b074b0ab189b9736041d22c662a6e69d77)
(br 153
(ke 5 6 0xd19f228458ce917b2c659b0a1f21372cce75cc604eb)
(br 208
(ke 5 7 0xb08749811e10f36ac6051b5ec6cd77615851a61d68d8f70cb304cd874d3760573)
(ke 5 6 0x6bd612eec786bd8f29ec0ac6b19425ec58cb31b32c674b0a1cb35eca99b1a761573)))))
(br 178
(br 54
(ke 5 7 0x382ab9975bc75a36bdb42342b795b7558918958c3cc364af0f346cb1873982c086257b31e58da9)
(br 96
(ke 4 6 0x16a5bda908f6a4b565c2d59b1c16145eda1)
(br 194
(ke 3 3 0x302284b18b3)
(br 208
(ke 3 3 0x2debd96f2cc46d43)
(ke 5 5 0x5bcbd9813acd33e43e4d965466c50b82cb84c8716a4b516f2f6365811f235eb79632d589)))))
(br 194
(br 78
(br 177
(ke 2 1 0xd78ef)
(br 192
(ke 3 4 0x304c71b21fe748d3)
(ke 5 6 0x17b39ca10f333e598bd9733a439c798e90e91aa365776ac28460942738d91a63a557)))
(br 116
(ke 3 4 0x4a96a6395316a60963)
(br 89
(ke 4 6 0x17b356758d91823559f1611aa5a963)
(ke 5 6 0x19f5dcc08c133c738d96bc3dc8d87b9ce58ca10489aa46dab0d5304a118f2ee285af0c158cb5))))
(br 66
(ke 5 5 0x5bcad856ce76859f6ad7b1ce59b025bceb0d90d93ac2de599a63a4f9)
(ke 5 9 0x166738c79612e61cead8748e7605a11362ccc09b23656f2f6604f31d23bc3dce7181063dc923d6f34cf9)))))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube2_ : ClosedState 279 (0x10000102c000500000000000000000000000000000000, 0x1050000052003a00000000000000000000000000000000) :=
(br 158
(br 175
(br 124
(br 108
(br 125
(ke 4 5 0x16b274529861a663d95274b317e31e294c1)
(ke 5 10 0x304d4ad6698c394a598bf13614a5d8c319e17a2dc5286acaf2ccf3))
(ke 3 3 0xd52ae304d3))
(br 112
(ke 4 5 0x73b1a2d4ad9a616634c24cfb365ad)
(br 94
(ke 4 4 0x34a6c8d29b2599ce1e661cd3)
(br 214
(ke 5 7 0x49a7e3c45a8f12cc6bcd91821667d9ce1aa19531a9f9b21b2d585bd3f34cf3)
(ke 4 6 0x12a18f4fcd90d93549513f34cf3)))))
(br 178
(br 197
(ke 2 1 0x33cd3)
(br 89
(br 112
(ke 4 4 0xad8817546c92a7559330e368f9)
(ke 5 8 0x3024cb5e5e9d63556f6543557b0b59b2c98bd8d568439c7cb0e18235599))
(ke 5 9 0x18130e64cc78d98d9b263666995734c678d90d328d8f306172364f36bc186708d30429326c8d516a664fb)))
(br 187
(ke 4 8 0xf732cc08bd9ce63dad2ce195364bd0f762d6b)
(br 193
(ke 0 0 0x0)
(br 199
(ke 4 6 0x698d53dc354f31ce1aa7d97d)
(br 202
(ke 4 7 0x695ad2cc5ccf917a35a1f67c9b25f43658b)
(br 208
(ke 3 5 0x18d355731a52f47397d)
(br 211
(ke 3 4 0x6e4b31ad604c597d)
(ke 5 8 0x5ccd29a932234a2f5b90f95f43227095b182322694d960456c6c8599cec698b5adad)))))))))
(br 134
(br 115
(br 173
(br 202
(br 108
(ke 5 6 0x4487d1322741547d3024e96b2bed297a0fa6a966302244c5)
(br 120
(ke 4 4 0x32c588d22c4c50b127431ca5)
(br 94
(ke 5 9 0x3ac5acd0b4a55cba8b7244759a61752d6186af977244c7)
(ke 5 7 0x17648869b4a57ccb0cb2742cc91061aee326bf92e2be1f231d6b122c098a1aa31cb1))))
(br 232
(ke 5 7 0xb998ac68afb0e18757cbbb4a1a13157524416a588911b25dd81)
(ke 5 8 0x1e2634684c509157d8d30661cccbca35e67ccc9ad0d6ad6dcb022ee5ac1f2b595f605a5)))
(br 169
(br 213
(br 217
(ke 4 6 0x11e5dc8f30c598cb1762ea22ccf)
(ke 5 10 0x18a758bb0bd32c598b998319563ccf2ee2ea5f426ccf0692cd9330a32a5f4c69c92942ed87))
(ke 5 9 0x32ac7aea1af34c678cab1e6ccc55d45d8a56341f2c6b0e13a5d583))
(br 193
(ke 2 1 0x558eb)
(br 167
(ke 5 7 0x62b26685752fe5f418ad5b1e61d3507c9a6af8d98ab1866856b)
(br 171
(ke 4 5 0x15e664c6863d8d2fa698b5276be87cabe5ddab)
(br 175
(ke 4 4 0xb59a66ac6cc931b335633cb3)
(br 187
(ke 2 1 0xb369573)
(br 199
(ke 3 2 0x32a34c34d8d)
(br 181
(ke 5 7 0xb998734a12618e2ed7363433c3646918ed08d09b233db330e598634c39661873549b1952b4d3)
(ke 3 5 0x32a5dae634cc997b))))))))))
(br 117
(br 157
(br 108
(ke 5 7 0x4989f17a3dc4d4bf15b2dc27c5b9813042cc5bd9516e13ec79771955cd3f)
(br 101
(ke 4 4 0x468c31a6ab93e5dc34d53)
(ke 5 7 0xb5604be8d0926608b75dd731824f84f8bf54ccd05bcbf34cbd0d32b66181bc498c334cc5)))
(br 193
(ke 4 4 0x1b230cad86697533d730c136553)
(br 169
(br 198
(ke 4 4 0xcf315b32ae668528c532c5ccd9)
(br 173
(ke 3 2 0x2ea6145d573)
(ke 5 7 0x2fa55c5dcbc869aae32ccf5f4beace1a6c798b64433c5e8e8afabab560cf0cf6545d4bf6ad73)))
(ke 3 4 0x356a78c32b62e655d77))))
(br 120
(ke 5 7 0x29430c9315e2a6ab9772cd95684cd33c638c3364c9985634b79a109d9627b9a61a633ccb)
(br 123
(br 105
(ke 5 6 0xb998f2de5cd8d19ab58c78adb42d094f0d556d6b3649a97d)
(br 103
(ke 4 6 0xcd136caae6b58cd3064d4d9)
(br 101
(ke 2 2 0x1b29d96b)
(br 102
(ke 3 2 0x24d3b4ecb35dcd9)
(br 108
(ke 5 7 0x5cc9b1951a1634b9ad69f9773065f85fc5593f5acb3)
(ke 5 8 0x2d632a56c16ead8a36942ed732d6ca95b6353b0c6a76498af))))))
(ke 5 8 0x6058d2de302558d54ecc785cd6f27c2cc698c0926af8c7aae7d90f)))))
(br 198
(br 102
(br 194
(br 160
(br 188
(ke 3 2 0x1ad6ac7158f)
(br 125
(ke 5 6 0x3168c99f4ec4ec3bd6b17b5fc79a7e332b5aca63db3)
(br 89
(ke 5 6 0xb5b0e67cd7aca35e6c98f6cc664798d30d33ad3b0e6aca4ed8b)
(ke 4 6 0x799e6d59c762c23d651b363c4ec1ee9d91e32dd3))))
(ke 5 9 0x16b30ed995b594c79570c89af6fc644685af6b42cd652b69d83dd4f60c6b4d99653221de3cd8716538553))
(br 144
(br 117
(ke 4 5 0xc78b9aa660c4649fae66bdb31af56d3b)
(ke 5 11 0x3fc57c578578d32c4fb2ce2cd653cc1fe2045cc933bd3b0b31023ecd94fc3fd5b))
(br 214
(br 64
(br 112
(ke 4 6 0xc998315b4ecc795b4ecb33067f8fb57c6bd53)
(ke 5 8 0x27e7789da824ec8d1b354ceb13b1c454cd98d08e26c8ab0595af3ad5b))
(br 44
(ke 5 8 0x54c56c6cabe054ce13fdaf0b31f6afaca166659c235e4fceb1a614e7d8d79ee3bd3b)
(br 54
(br 112
(ke 5 8 0x1669d8ad9932cc9fa827f87faa6282b58d095b0b34fc2ccfb57c356598d915332ca5)
(br 82
(ke 0 0 0x0)
(br 127
(ke 4 6 0x4fc5991aa0856d652a6d789f8f157c464b1)
(ke 5 10 0x3cc6c89f9de1623269bbae644af867b5ed98469562825acafa3256c93))))
(ke 1 0 0x1a1))))
(br 204
(br 160
(br 159
(ke 4 6 0x1d6b989d96634c1e4e10813bc594498bd96b4ecf3)
(ke 5 6 0x16b0c7b5e678a98428cb63c6d70da114a35e40a76594eb))
(ke 5 8 0x1aa7f9876ccd4ad634279aca55c13e3553f1b35953b1831655ac9dab605599ed78594e156d53))
(ke 0 0 0x0)))))
(br 86
(br 112
(br 105
(ke 4 6 0x4587592a1ce5bb0a2bcb30512d476485)
(br 90
(ke 4 4 0x185594cf3fd1b2e6b298a49986458be97346ceb)
(br 54
(ke 5 8 0x4fc7f90f0b9aa66cd3b0cf5cd4135e63c931af3fd651535f4eb067a1e5784fd6531e15b2fc62a765f4f7)
(br 72
(ke 5 7 0xb31fe33c2766655b59481187614f70b2953664505853ac4ec758af1862cc95)
(ke 4 4 0xcb15e2ed3f62d1b15e3dccf)))))
(br 120
(ke 4 4 0x1a6a09d65c84486992aca8a5)
(br 106
(ke 5 9 0x408d23dd3f16b56c6787b9fe39c4fcfb24416b694f72e41e4f9)
(ke 5 8 0x3e4cf276628b93ac32acc8a51953023c8b5314f9172738d3))))
(br 70
(br 112
(br 117
(br 178
(ke 4 4 0x3153b31e2cdaf306d98ff)
(ke 5 11 0xcb1762cc4f8cc9863425f8499a69d8e713b3fc50583095059b5ed98658e73fd53))
(br 135
(ke 4 5 0x5d8af33cc38664bb56c214d3)
(ke 5 7 0x7d97e33c2ca2b6659fe5d89d89f3ed3f2fe7389116b18f3e4b52cc39ccf0b3254d3)))
(br 106
(br 120
(ke 3 3 0x3424a95b1a595)
(ke 5 13 0x1851212a656caf96b2cc484c539c4a859cc53e42cd1704996b62c5ac6798a778c39f669857ca99663bd0f))
(br 98
(br 115
(ke 5 8 0x1951d62ec34d8114a7c854ceb132294bb4fc699870a53e5210d08f965599)
(br 101
(ke 1 0 0x199)
(ke 5 8 0xef1832a6759262bc12aa0834890926ec8ca89316713a24c693e41267995e7c95b19eb583ccb9684d3)))
(br 120
(ke 5 7 0x654b10b1294499730b32bcab99e19634c9d9d615b27c54cb339cb9)
(ke 4 7 0x35a694af5ac39d5f0fb18f23c59b52698a5)))))
(br 112
(ke 3 3 0x54cf946cc38f7)
(br 78
(br 115
(br 124
(br 108
(ke 5 6 0x1f635224d951a56b13216581157294c5057d5b694b3)
(ke 5 8 0x4bb524dad669afa34da91763482ec992b6c08be87924255ca53142d4c3))
(ke 5 8 0xd9504b9342664684c505929418acc9020b91662d61764c98a9f9851ab54d21))
(br 105
(br 124
(br 52
(ke 5 6 0x15e1866c85990e1e4c563cbe86c89b24c0deca97d0c524cd5)
(ke 5 7 0x2fa0852655f2a6684d915b1b25f5811812c4550264d93022a8ad9aa2c595))
(ke 5 7 0x9099906ca82c2863cf32be4ed95354614d94fc3dd5b))
(br 101
(ke 3 3 0x30a3dc6a8ef)
(br 99
(ke 3 3 0x30aa09533ccd9)
(br 119
(ke 1 0 0x13f)
(br 108
(br 125
(ke 3 3 0x2fcab9f214a61541)
(ke 5 10 0x8b8295411f25b8598598498d2578ab314f903898a7c8b34fca096e1f254ca0b0a798a08f92fc6acc3))
(ke 4 8 0x1852ec56cc54ec7d87c95e30c878f3)))))))
(ke 3 2 0x3c4eb3146a4d5))))))
(br 214
(br 190
(ke 5 9 0x60c1e265862dab3accf2f430460d7539c356ba9a6a98d50f73561ce594c096a694e1)
(br 102
(br 157
(br 173
(ke 4 5 0x1d657ceb685990eb385af1a60bf60cf7)
(br 175
(ke 3 3 0x579e634c4fcfb)
(br 160
(br 117
(ke 5 6 0x332bf99365583684c8ade33e5bd850b335ebd8698d0b323c579)
(ke 5 8 0x9fa7e7f9c23c46989f9ee1a67987d849b16614bc9de06d384a5))
(ke 5 8 0xeb1fe3ecbfb42342b78d0af6342c598f179306a9b5e2f61660b12bcfb5bc1a6b7b162f61a6c9b4254d91))))
(br 178
(br 173
(ke 5 8 0x2dd993267f9a16bceb0d7b66685791b22f21fe6acb31af64ce1)
(br 96
(ke 3 3 0x3acd798b3ad53)
(br 169
(ke 4 8 0x1b315634ccf63cc1b5e6146bd93)
(br 160
(ke 5 6 0xb598b13f2ac4fcccace9baf660ceb6ccc28b586cc933ccb396b2de62ce13fd93)
(ke 4 7 0x64c5addf17b1663cd7b31e5fdaf6cc63d5f)))))
(br 199
(br 160
(ke 5 10 0xb798654ceb1a63ec7b832d9930a708ef1850d99262dceb2f43ac7b8e116e204d9)
(ke 5 6 0x6bc57d8b1f61de57d4f18b3acd9ace6bcbc86bd7966553))
(br 213
(br 187
(ke 3 3 0x26e5e865abe14a57cd9)
(ke 5 6 0x1670bd5e4c58ad8bd57c2a67998316e6c8528b759cbd979179614cb0a99d61e67b8ef2f541))
(ke 4 4 0x2d6c19530f357c3dc60db95acd9)))))
(br 94
(br 115
(br 89
(ke 5 9 0xb734c6949f9b22f26593f16b34ca9b662ac850ab2d45aca998216a16b33c910b59ee4fcd90913055b)
(ke 5 7 0x1932a619320c5fcd356c2ea69b4216ac19eea09d62ea638d917534c14a569533041866055b69579))
(br 117
(br 210
(ke 4 4 0x356c78b3a761a6d0afead977)
(br 160
(ke 5 5 0x658d31752dc52834db36843499e2cc53834db32358f)
(ke 5 8 0xb3aeaa98a98c9ab6305655d45946cb065dc4fc2dcd34edaf)))
(br 119
(ke 4 7 0xb2922604b7831dab342698d5b4a4898162c60579)
(br 121
(ke 5 6 0x1a50b79226986996a488b91532944646d059a7ec08a09ab694d9)
(ke 5 8 0x9115b69434a2cda556d6b2ee35e9d85fcbcb4a1832cc5ada51b541364f7)))))
(br 192
(ke 5 7 0xeb0eb34c1f635ead9793045a9ce4fc8534a1f25a89f8da0ff5945e56b56c2cc878d357ce1)
(br 112
(br 54
(ke 5 6 0xab3dcff1ee5f88799e276618bb97e1d6618cf6656503e8d2af22cceb10f2bccb)
(br 66
(ke 5 8 0x41aca679d619e5a862d6528c43caf0cf2ec19e4a8c59d669852854d793accb)
(ke 5 8 0x34c34ce710f0d339d850d32f29d8c989559439c34d3b0b32ccb36ac699ce4eda52ca09530a269652d491)))
(br 202
(ke 4 4 0x17556db93c5a50cb12a428f9)
(ke 5 8 0x39c6a9a509d8e71967887b9aa5c86594a27633c658c7982ba97f3065e4e7091355d1)))))))
(br 190
(br 167
(ke 5 5 0x33cb39af32da130230e17ac18b555c9d3e460cbd314e7)
(br 169
(br 78
(ke 5 9 0xbb3043bcf91af39c2f47cb26d58cab0a698c70f3060b562ece732c2eed49831f2654d5)
(br 90
(br 178
(ke 3 3 0x1c2dc97a7c9c2d89a9)
(ke 5 6 0xd483e47d0cb295b91b12ccc5b52738d31d63e8658cf294bd35664c34cf90c5b62c29876e4e1))
(br 54
(ke 5 6 0x6398e708f31e267832d7517a678c2996196bab56758d5)
(ke 5 6 0x529e26292139c5da4269b565e8908bd18b6a4c10bd3e575))))
(br 213
(br 115
(ke 5 6 0x13ad793a77a6a2042b434c9d3e4c286ccca9a6304bd)
(ke 5 6 0xb917732c788d335e5dcb299e32a9d9de0c3276758bb0eb34ce1))
(ke 5 7 0xc984e9f6172bc9ce33cc12d5653ac609851a5185275a1181342274f934c3bd63))))
(br 102
(br 238
(br 186
(ke 5 5 0x204cc9833acbd50463ceb614654bd54c2043cc63ceb2f565)
(br 178
(br 194
(ke 5 6 0xca8d7b263658f2bdb539ac38ab9870ff07db66fcb26dc8102709b36dd99)
(br 212
(ke 5 8 0x35e489d656cb9112cc8bd31e15b2043bcbd64c2f4c1)
(br 202
(ke 5 8 0x27e66438475ab61dec38bc82bd8f2d6629c2cc9e913f485d90eb1de30e7d8d78fb66489)
(br 204
(ke 5 11 0x314810c38b36dc57846841827cb33148110a15e9f96640b663fcc7892ec9c215b3ac79972102448c1)
(ke 2 2 0x31e909b1)))))
(br 194
(br 169
(ke 4 6 0x5e4b19cd0f155c304836bcb3b5661c38599)
(ke 5 8 0xc79a113b2b655d773062ce5e5bf1931f6d98bbb0e3fdab3321663ec3cc6cb0e665a11935e541))
(br 144
(ke 3 4 0x1772d6c99995e43ad83)
(ke 5 9 0x342b9a820eb2053b0e114aa9957091754204896643bc599d6364799791dec99570f361cbd)))))
(br 204
(ke 5 4 0xf2dc9c51412d6d0b429da822a6709533ac685b91e595)
(br 194
(br 125
(ke 5 7 0x17b30e9f9fe63cab9955bcd08b78b35046fd6316f5953b14134219561d651413656b)
(br 197
(ke 5 7 0x3dc77a762dec7879aee1a15bd6b1575943bc166d59fe5ad53)
(ke 5 7 0xb28d9a8230e6ad5315b15b5dc5ed3b31eb79fe3acd9b56a084fcf31d61873fc61daf385651af54cb3)))
(ke 5 7 0xeb165765951411a13cda13acb3316316baaca1b23cc61c6848f3bc598eb654bd))))
(br 89
(br 52
(ke 5 7 0xe739c7b9b21221ce6ca6a1b2798a09352a6758ca9a55ac3acff)
(br 117
(ke 5 7 0xa095b276594c78d2b429f8b28ff26a1cebbab648953)
(br 72
(ke 5 7 0x2d61a55dcc796b505a132a504a99a9304c3975594654685a51a56046558556ce70a09a5364f3)
(ke 3 2 0x175a5214d9))))
(br 197
(br 208
(ke 4 5 0x594ca8d33bcef1726a8d90c13ada5)
(br 213
(ke 5 8 0x679d62a6504cf3ac33c604ef6147c9a63dc33cff0d29b254cf3)
(ke 5 6 0xd49755d4d4aca3ac5d4c2a7eb799e3ad95244c08798eb2d6594b9)))
(br 92
(ke 4 5 0x7998a638d30c5274e7059685a530a6c8eb)
(br 98
(ke 5 7 0x1a509b1a50d93e595604692741a5751a10d31ce3acc0aea195684c796b69491)
(ke 5 7 0xe71351fe348698e7244b2b1e69922684b79813bc5bcf3)))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube3_ : ClosedState 279 (0x40000102c000500000000000000000000000000000000, 0x1150000052003a00000000000000000000000000000000) :=
(br 173
(br 127
(br 112
(br 99
(ke 5 7 0x8b64c9f97b15f2cc4999a236a9b1a0cd20c6e4d7aa619a598c9b42cc8106658bc926d78a10cd2cd63)
(br 102
(br 194
(ke 3 4 0x1872cdc1163326419a1)
(br 84
(ke 4 5 0x508ad17ecc8cf17e478cc96e199634cb)
(br 214
(ke 5 8 0x31a61cccb0664cb19bd0d49c16346bd992f236870cbd98d2cda1)
(ke 5 7 0x30e2bec1b1a2fcbb20cd09420a11b4ad66454ce096332c5ec6bcd0b322be1b4c3999634b3))))
(br 90
(ke 4 6 0x23c498b71562a658cbb16611630e20cafa3658cbf)
(br 117
(ke 5 7 0xa911ea98c99065f8479762dc2dcb30a11792a4568d79665dccb)
(br 198
(ke 5 7 0x4f92254c5491a0da1225995a0dac197617e1af1ecb305f96609133c832b4f7)
(ke 4 7 0x5990f18317e3545685f90a48b865d97b))))))
(br 115
(br 97
(ke 4 4 0x1826397a608bd3ac5d8b5)
(br 101
(ke 5 5 0x1665d82ccbd3ac6bcccb5e54c59aea6382b4b30b32f454cc998724cc1)
(ke 4 7 0x608b527e664d50b317a418c112654cc7)))
(br 106
(br 123
(ke 1 0 0xcb)
(br 99
(ke 4 4 0xcc9890cd5ec2b450b1a0976bd63)
(ke 5 9 0x5993e24ccb16e668bd844967635b91af6a4c48da57c5ecc398d684bb)))
(br 117
(br 102
(br 208
(ke 3 5 0x17f43cb36cce1993)
(br 220
(ke 5 8 0x6cd77121166c18e6b0a306cc8599cd5ec33287966d98d7aa60b72cd8313730c27c6189330575)
(ke 5 6 0x64ca98831860c13325ecc34dc5d4bdaa660cc6b825e419eba8b7665af)))
(br 99
(ke 3 4 0x32e608bd64c598c3)
(br 97
(ke 3 3 0x182bc8831772fccb)
(ke 5 8 0x2042b47698208520cba95a304ed33c5a8609722ea15a3059317719308b2cdaf32cbd))))
(br 103
(ke 5 9 0x5589121e2ea5e926548b9091305830bd30c484d7ac65d8548c69726682ed532c630cc7)
(ke 5 7 0x2c4484c108f10658cab0ab24cbf18d09f54c61d6332ccd06599a61824c27d531822f2b199630cc7))))))
(br 135
(br 169
(br 115
(ke 3 3 0x5d4c73b4c396b)
(ke 5 9 0x598d361cc698909f64c28ccf0d331ced0cf38423c4f84099e10e27c47b66758336b399e61d6b))
(br 155
(ke 3 4 0x5d4608609462cccf)
(br 204
(br 99
(ke 4 6 0x7a99e1963b5b364cb59ce3343b4e1)
(ke 5 7 0x30664c708d30bb16b34ce709119a304cf0b334cf5033d673d56b18319a34cb58cf384d5))
(ke 3 3 0x5996e7a9a139c34d6b))))
(br 123
(br 181
(br 191
(ke 3 3 0x30e46cd09c161da7)
(ke 5 6 0x1732fc634b30cf1aa664d30b70b331a679b2386704b39aac686698d1aacc8c198d69d3f))
(br 91
(br 141
(ke 1 0 0x183)
(ke 5 7 0x18d3843366793f1a15fcb330e58c39d9917734e67b5e5c8bf98712118ab98c3b0618a6656319928cd5))
(br 217
(ke 5 7 0x2e613e39c18a7396658cab2e4559061065ccbb0c69b2488851b2739666786c8d532c81)
(ke 4 7 0x664558b996634da73267399b0d78cd6653b))))
(br 117
(br 91
(br 141
(ke 1 0 0x173)
(br 155
(ke 2 2 0x6bcbb8cf)
(ke 5 7 0xc1b1a60c62b322eabcb361cf4fd730315bd6645fc69cc1b5ec6b8634e66c498d797f1c333cd30b330cc7)))
(br 118
(br 169
(ke 5 7 0xc323cb38c698a18abc99e2e666c9f0c9af2df85e48f2a42ec4995a15a658a333daf)
(br 155
(ke 2 1 0xcf69d73)
(ke 5 8 0x2fc4f85ccc733c2fc31ccf5e434c5e59330647839cbf0ad18270d8335e5ccbc97267b3217360d1b)))
(br 208
(ke 5 6 0x4dd3d31a2f5a739c634335994ec30c30d37285b31772e6d38408bc91e2e69b9c366ccf)
(br 73
(ke 4 6 0x8dafe34e2ae9b86298d6bd7554c4dd1b0c131ccf)
(ke 5 7 0x16631431cbb1967389f6bcc298d1af5d4419830835cccf)))))
(br 99
(br 105
(ke 4 6 0xc518276bbe3369f8d387689333daf0bd57c69d7f)
(br 204
(ke 4 4 0x1bf304b31262fdaf0d99665cd3f)
(ke 5 8 0xb99af33c3d4b369c57d5315f30c5cd7f5d430ca98cb06d24c5998216b2fed9859b265cd3f)))
(br 90
(ke 5 6 0x69b1a59b5a608da498f90d32f43843e90218d4dcb7)
(br 108
(ke 5 8 0x4c8a10b32e46a9661665c8c31a654cbd0bda6ece98d)
(ke 5 6 0x27e54c5e9561665c92208d634d509f55ccc97b2ac6a9571572e4c1))))))))
(br 169
(br 117
(br 118
(br 215
(br 81
(ke 3 3 0xf53d4cf0cf63c33d79)
(br 93
(ke 4 4 0x670f2568ba93217a2a4c1)
(br 95
(ke 3 3 0x6790a31c2a521)
(ke 5 8 0x25c304c70c10b925c34c6088b2a4429a6c695231d752b422cba97215a6091e6782146395a25ccb))))
(br 201
(ke 4 6 0xc56c4c4b3618a66d7917932ebe98b)
(br 222
(br 186
(ke 4 6 0x21ec599d2e659c62d8f18f1d15cd79)
(br 98
(ke 5 6 0xbeb1e39d8f5cc1e53717955c0a733c8105d90287b3210233d6f)
(ke 5 7 0x63c5cdcd17d2e6df9792a4608daccb6e3824f8cf336cc8bd62c63c65d7d55c7356f)))
(br 197
(ke 5 8 0xd308f5d46099e66d9b5d4be973173304cf08b1fe304c70cf34dd9)
(br 229
(ke 5 7 0x34e5bd730e8b1a6256726ccf5bc4b8e70cf23c5bccc93e6fd97)
(ke 5 7 0x18d1676657d1d132a6a433d8f31463d67665730855e42ce629c12f26a575))))))
(br 127
(br 102
(ke 5 8 0x35ebc9af5e59331a60c6ac8db0a1bd326ceb1610a6e4b79823165e4dc99314333a6cc2f4c16bd75)
(br 186
(ke 5 7 0x1f46397a488609420bb1965e9520678d26095a2d42f4b9)
(br 197
(ke 2 2 0x18e708c1)
(ke 5 10 0x17d11b2f446c4597a658bf04897a63b260b32858d06d0bf3846158d2b43843c870a365a8b90be8da5bcc1))))
(br 190
(br 96
(ke 3 3 0x197352498cf26c2e4c7)
(br 94
(ke 4 5 0xe88ceb5ebab522eade8b9)
(br 92
(ke 1 0 0x7d)
(br 90
(ke 3 3 0x31ad4b168d98e70975)
(br 98
(ke 5 8 0x36ba2cc8cc9c23323e4c5b5205539c67b66408dc9f2332332d99521c24ab7a18b6cd8d)
(ke 4 7 0x19e63469b6662cad18e17e31c95))))))
(br 199
(br 186
(ke 5 6 0x7f6b46698d18249866af2625bd09b6b42324d9ce634ad)
(br 197
(ke 4 5 0x3347799923ccf13ee78f3)
(br 96
(ke 2 2 0x2f4568cd)
(br 94
(ke 3 3 0x2f25bc8d993)
(ke 5 7 0x31ad999a70a36679796cccd1b3634264d318a56818a698699c26648d029c8f1e6629b73359d)))))
(br 73
(br 215
(ke 5 5 0xc69990d343cba97931464d8b08f18eba83d575634cf)
(ke 5 8 0xc58c56f4ad17321e614cd6646e5930d3b0ac683bd731cf59d75))
(ke 5 8 0xbd21c738ba93e66d7932e18a35ebaace6e50f26e66d8b30a2eac68b38535cccf))))))
(br 124
(br 190
(ke 4 7 0xef0de96a5d4c6b52779a6352738e1)
(ke 5 10 0x77867b6211e778e76f4ca8c99636a41ea779260f333c34cef17330a7383cc3e9b2d4ad65e98d))
(br 103
(br 194
(br 198
(ke 4 4 0x334e15acd99a646c6cd99)
(br 190
(ke 3 3 0x39cc58da708f3)
(br 94
(ke 5 9 0x2c624cef18963c182779fe2e5cd0b59573bc3fd9362c64ce70e696b5bcf3)
(br 102
(ke 5 7 0xcca1e6e42c44d8c73bc18ece9af64cccb6663c66455ad6708f3)
(ke 4 7 0x6f4609de384ad1e6c58368c10ad2d5cd)))))
(br 222
(br 118
(br 96
(ke 4 5 0x2f4b92a42a4c51a4428c7)
(br 102
(ke 5 8 0x102698bf1a4a909b2f42ecb905908126c890a93cc2f485)
(ke 5 8 0x4295a4085e9a62e44841a4d30629162ec69a1e10a7995215a146624bd1f4a911b3142a4e10932e4c7)))
(br 190
(ke 4 6 0x21e31ce10c72f42f4f30c739c2f4c1)
(br 127
(ke 5 7 0x316668c76e4588c5b1a2ea639de19a7982ecad16f16f284c1979334e10588c73bcc1)
(br 181
(ke 5 7 0x38455cef0c739c7f1ea176778c12f41a6708f5634384698c58c6a6e5e4b99de6685498d12a2f4f3)
(br 199
(ke 5 6 0x175182182364e70b99dec68cd3543d4c11b20c524ce143c1a4334d305d52134cbd18b364f3)
(ke 4 6 0x5ccc48569c235e5ccef1ce6341ce7a86bcc73bd75))))))
(br 201
(br 188
(ke 5 8 0xce8d98ed17518e76b9ece8769e60f33b4ff6bc304b599d66c3857d)
(ke 5 7 0x35e60cd31ce3b57532e3663fcb5b162d6dc9ea21e708665af312768658f33fd670e11b962d7d))
(br 118
(ke 5 8 0x2b42a50f08b244628b9152ba98e2c65d8bf5d44b84995217e5599a0692a423cad15618e709a61a91a4c1)
(br 127
(ke 5 8 0x639c262d990e1316b18b798d316778634cd5d417528cef196608f3)
(br 121
(ke 3 2 0x31e699a65f575)
(br 199
(ke 3 3 0x778de6a50f0d33bd8d)
(ke 5 8 0x21e1ce2f4d30c72e431c699633843bcc10778ad43ce118a31a7398b6645cc698ef5d5b3))))))))
(br 96
(br 119
(br 201
(ke 3 3 0x26d7918b5ac31cff)
(br 194
(ke 5 8 0x1bd20cd486b34c538bb62c6f4b1083316668c58bd31c3d499)
(ke 4 8 0xbe8de3fc6649134c518b119676832cff33462cc7)))
(br 115
(ke 4 6 0xd4b32614910de5e85eb7231c264ed3d43b4b9)
(ke 5 11 0x33448823d9315631c264932ea2ecbd16b33411e498ab3b4f543cd31a919a19664c639da7f8d9)))
(br 75
(ke 5 8 0xcd2c4bb18e18e1fe669e617d3bcd31b2c28878ff30a738ed)
(br 194
(ke 5 9 0xd51fe18e234569376b5873fc6bd8b2d663ccd3841fe668c79b27986bcc71a6364e7)
(ke 5 7 0xff16b3166386396a7f9c236416a498bcb06738668c718f364f3)))))))
(br 161
(br 190
(br 112
(br 124
(ke 5 7 0x2c4739a63dc6e4bb9d63e85dcb5332568518b50c319e758d99762ac6d)
(br 117
(ke 5 8 0x18d6f5772b44c8629422d46d05a98634c6792a0de33c6658d1995dca9)
(br 187
(ke 3 4 0xb31b58d3dccf)
(ke 5 11 0xc69a63dc21ede8368dc95ac686e4878da28c5d89118a254558dac6b3206d66487836b1a54864dad2d4cf))))
(br 92
(ke 5 7 0x768c69ee1ce2d4c68f334c6089531af485497a6b437a628ad664eb)
(br 212
(br 106
(ke 4 5 0xb190f6f4cc83057b2d46658d)
(br 105
(ke 5 7 0x6786096a3e4f31bd5acc7ade21e3ad7533215233d8d)
(br 103
(ke 5 7 0x10f6f4e19b118f6ac36277ac61dac682044898a2a599)
(ke 4 6 0x629d631e548b50bd304758f93141b4bd1822d4e7))))
(br 72
(br 232
(ke 5 8 0x1d63145d4c134c548c53b4608bd0ba97ad0873b3267819e7b8d3634d5)
(ke 4 6 0xf933262b42f68b51a163466589))
(br 222
(br 106
(ke 3 4 0x31a7b9461ce878c1)
(br 94
(ke 5 6 0x1f133c2f2679521fe3b46088731e758bc9de6783aca934c69)
(ke 5 6 0x699f21ce3698a0f93bc3491e30ceb0349a67695208f1b92b4a90da3e4c1)))
(ke 0 0 0x0))))))
(br 106
(br 198
(br 74
(ke 4 6 0xf7312734bb1e4af1a62e5d90796841b5a9)
(br 54
(ke 5 7 0xccb1e31e9f866b425595e7f8b334219e4fd6b77c8c97735e35ec197333c3fcd790f0d939cb31734fdb3)
(ke 5 6 0xcc85a8f71a923481069704cf6cc6ccaf19b2e6d09022accd)))
(br 102
(br 208
(ke 4 4 0x55956b9a1e55cc10911c11b5cd1770c15edad)
(ke 5 5 0xbb9e655b526645899e3cc6a4d6aeed98489990da2c4c1))
(br 90
(ke 3 3 0x7997a3e43e589)
(br 94
(ke 5 7 0x1226841721f4d09b2de826c915bc7a97b6b41f448b522322ac6086c90f1a5bd0d96246d)
(ke 5 9 0x48b321e855199704c11660ef30428cf70c13126c9f219937ad990235268495087b7a5687b88796b2ec6d)))))
(br 127
(br 103
(br 117
(ke 5 8 0x608a914e25c6bccd214b91af2b48321ec7831eba845aded797a10635eb790e2ee70d79)
(br 119
(ke 4 4 0xb51af28dc31462eecd8b78a325ccd)
(br 121
(ke 0 0 0x0)
(br 118
(ke 4 4 0x9b3050f0a928c29c29c634b92accd)
(br 198
(ke 5 7 0x1722b5af3362d45585acc195e878518428e09992846bcaf2accd)
(ke 5 6 0xaf1af19b20ca31af33666867116142518af334ab08b1992bd0f))))))
(br 101
(ke 5 7 0x3342f477aee64cba8368a36bced3046bcbb9662de64c59d8f0e70b36bcc9aee5eceb)
(br 102
(br 89
(ke 4 6 0x2ee60daf16a54999102348870fe2ea5bb5e304eb)
(ke 5 8 0x618f31773bc5b89f0da2a4a7146142619d6634bd8933ec5b8579e63162b4eb0f32adaf))
(ke 0 0 0x0))))
(br 141
(br 117
(ke 5 6 0x17f31e1ea5058363c5cd6f1735dcb71730bcae6c18eb9735dccf)
(ke 5 7 0x364bb97619e5985cccf3642de6796e7b865ccf34c3eced))
(br 183
(br 118
(br 96
(ke 4 6 0x60cbb9731f6699de32c5ca765cda1)
(ke 5 8 0x478b59a635ebb9de27e33c4fcd33cc31a55a1e0a918a5b88129c2048307a9065c99e2e6618b999634ceb))
(br 91
(br 117
(ke 5 6 0x2f58321583342c68b9b1e38611ed79733cc33c4baee085334c1)
(ke 5 10 0x7b9770f76343dc6356b34c7d86996a699562cc5c97a31465817a5c9a66785599a798334c69ee43ce1))
(br 208
(ke 5 7 0x70b1a332668678878eb1bcbd0ab17a2ee6687b99a2f4eb21e2accf2041a65e8d90cf3356b)
(br 64
(ke 4 7 0x7598d3ad731561d6658fb1c33bc33d6b)
(ke 5 6 0xcf0de758618fb23c1a6c68cd174b93cc9f9a633c7d8ef2ac6646658d38638618b70ccf6a56b)))))
(br 92
(br 118
(ke 5 7 0x1e633ccd1ce0cb2dc7385e8c162c8318b17a378e733ceb)
(br 102
(ke 5 7 0xc596b2ccd93dc7d862d8d3327984089fb32d98cc98262cb704190216e2057333ceb)
(br 198
(ke 5 6 0x36675b321c2332684d30b7744d4b1e2e6d09d6468698d99a13ad8b)
(br 158
(ke 4 6 0x1b234c684eb62c365b13121ce34d99)
(ke 5 6 0x16e6c8f31ce1756cceb0678813ac6095a1c26cceb1ce5e8b5095305ad)))))
(br 102
(ke 3 5 0x6346999943c7d8f3)
(ke 5 8 0xc10c10af18d2a41de48982cc99ec98a34f4c12b59918b43c5a85a8c5a1eba85accf0ad6658d34c34cd9))))))))
(br 171
(br 105
(br 99
(br 117
(ke 4 6 0x7699e3d4618b766c39db3)
(ke 5 7 0x45c3d4489ce2e4c10e762cc69855ac2f4738e15f42a4ed0e71af3b43b4a745ccf))
(br 71
(br 117
(ke 5 6 0xc98ed342b7b366cd672fe64c5fd8d1b363d7d0ed10e63d8b)
(ke 5 9 0x3b41bc4f85fcf930c6bc769a15bcc2b360d2be99e7782dcc11860fa7c95f3ec3e4678c10852e4e7))
(br 106
(ke 5 7 0x1b33322d66098d1995f433433d7d31ad086f57d1a10954f58b17d2f4c69f223230585)
(ke 4 8 0x16e2147d85b98566cbe8c6b025e4cf17e758e7))))
(br 177
(ke 5 9 0xc59af37a60a6e679de19e2e4cd1b20cd3bcd50c59af33cc70ef0ef5f517)
(br 97
(br 217
(ke 5 7 0x19e15a32e6798e7389b9f219ac097d18f5e4cf0d53e45fd773bc18e43873a6e2eebc84ddbb63ceb)
(br 96
(ke 5 8 0x6f4cda7a9bb3663b7a1cebe8ed6044dccd0ef37a334be9aa1d639cb9)
(ke 5 9 0x7c9816f4d089bb3a1813ad671375e466d8538618d4dc66866b3670c70d9d0bb19b3ac638cd3b599)))
(br 201
(br 117
(ke 5 7 0x5bc28c4985cb1e6786649339c23cc131a18263860b326783157939d7d)
(ke 5 6 0x1170d511e31ccf1ea608ed1853bc28c6a86a9266799618e2d63b435493304fb))
(ke 0 0 0x0)))))
(br 175
(br 159
(br 179
(ke 5 10 0x17336634216e24cb715e33da136469861c93354366bd98d302639e619e384384b30669aa798354f331cff)
(br 121
(ke 5 6 0xba97a19a768cd98931a638ed2e6638639a13343345e9b2ce86385cb121b21a6364b56753d)
(ke 4 5 0x2e636418ece9a67d8c76ccc18c71765bae634ce7)))
(br 124
(ke 5 7 0x1b25bd3d31a5f4d319e13d3643165e8c7a7a6997d3cc4dce7)
(br 208
(ke 5 7 0x6185e9e631d753162e6c699e6b4f333a364c5b5a66866b1a5982cd7b4f439cc1)
(br 96
(ke 1 0 0xe7)
(br 187
(ke 5 8 0x674e11ce60cff1c27f8e70e16346753d6cc0cd2ddb33cc3cd7d0c68ff334658b191b33ced)
(ke 4 5 0x458af2ecf52cc799fe172698e7))))))
(br 118
(ke 5 7 0x3143bc4fcff3346599733a62cbc99a316332bb8548b93fcc733c4fcd3)
(br 102
(br 187
(ke 4 5 0x2ccd92f47f82f27f9c2cc8c796b1993fcef)
(br 201
(ke 3 2 0x33cb5af262cff)
(br 204
(ke 3 4 0x3fcc79de1fe6393f)
(ke 5 8 0x356deaf26a4a916b27e5e87d97f1975e4c5b5a1de4fc638ff6743841c27fb563d4b3))))
(ke 5 7 0xff0f72f4678778bd31c33d8b22e5e47b97a6985a8bd6741376745986d3dcd9))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube4_ : ClosedState 279 (0x4000000102c000500000000000000000000000000000000, 0x1550000052003a00000000000000000000000000000000) :=
(br 169
(br 115
(br 99
(br 173
(br 101
(ke 4 6 0x13a1325c98259902d795f29e624f519f0bb57d77)
(ke 5 7 0xed71ca787f94f0d6558679a62fdaf64c33e8794f5ac1f46089d060b26674ed0c12f48f))
(br 153
(br 194
(ke 4 4 0x19d64c7f85c8bb94ad996b)
(ke 5 8 0x19d6bc5f8f319632275b5e29460a6a6ccbea9e19d6bcb364c634e98e917e3469b8798cb6bd77))
(ke 5 6 0x1a73263b4cf2e6d78ceabe2e5850ad3aca530a3ac933b4568769ea2e4cf6342ee658d39775acbb)))
(br 105
(br 93
(ke 4 4 0x1de56c76ae6d7b0e56c43d7369c32d5f)
(br 119
(ke 4 5 0x16a4e97a47a66608c68588be97a999f215a2f4cf)
(br 67
(br 94
(ke 4 5 0x13353d5b19333c43ca7ad60855e44cd8563c4cd7d)
(br 190
(ke 3 4 0x2cc629f2266608cf)
(ke 5 7 0x27456c49a1a0c527448a1a1f4b50cf2e460a6a35e08f3e58d07c9268682c50d33d8f)))
(br 236
(br 173
(ke 3 4 0x57ccd9871351dac996b)
(br 188
(ke 3 3 0x1d1304588b9)
(ke 5 6 0x29e5e87696221a11e5e886a9e6448f2b4cf09d16216ac686450d2b49309d18a2cc614ad14f2f533)))
(ke 5 6 0x12129ed5b5217a7a9791791792f4cf058b7a09b6f4bd0ab3d55b)))))
(br 103
(br 117
(br 217
(ke 5 8 0x304508bd17d126284c505f6344f90223c3055b0815e4ad0811422f4b9)
(br 204
(ke 3 3 0x10a56876982176284b9)
(br 230
(ke 4 5 0x2fa5a84895a2fa608bd08517a27cb9)
(ke 5 7 0x15a23c3f8e09912145a85e982182bc81227695a1225e8b513530447))))
(br 120
(ke 4 4 0x33ed496a428fa5aa1a172768c1)
(ke 5 6 0x598ad2c45a89b214bd16b2b4659764d4c31da5aa1e558bb2b460c55afa2e4c1)))
(br 98
(br 117
(br 95
(ke 3 2 0xad4d453d7d)
(br 93
(ke 0 0 0x0)
(br 101
(ke 4 4 0x264438fe09356d9f484408bd18f5f54f)
(br 77
(ke 1 0 0x8f)
(ke 5 9 0xad56cbb9832cc5e48f2b687830c8f1431fc2b57963c60cada9e1a743c63d4f11e3049308f0b366497)))))
(ke 5 8 0x5f9770b519925d5b0ad2942ccbb85aab6878ad97609d1b533274bb2422425594a6a44d45d9222e4c1))
(br 117
(br 96
(ke 4 6 0x2e49326a568529da1ab5dd7d17717d2f499)
(ke 5 9 0x7a8812b67895a1ea4c8a114a21a5c82146bd792b4ed0b51330fe458448b9214bd))
(br 96
(ke 5 8 0x2b6368bd17a614bb8fe326adb3e0932fad5a420e91b4599212ec3a256856a6a3227685297a5f533)
(ke 4 4 0x2d55b2d49f2e4972b67f89f2ccf1)))))))
(br 101
(br 117
(br 185
(br 82
(ke 4 4 0xcf95b5f42d99e10ee5976de93eb78bf)
(ke 5 7 0x17d5bcca93e186778778cf26a0f27684389f5f4bb0ed1866f5c93326e4ec93e3bd8f))
(br 105
(ke 4 5 0x26a4f86690e16f5f4bd09f3b41793bcbd0ef27c93)
(br 75
(br 199
(ke 4 5 0x66c77079314665af14f2f2645950cf13e6bca5)
(br 118
(ke 3 3 0x3562edaf0bb5bd79)
(ke 5 7 0x59c52ade14a5eb3a10e33dab079b5e315d70a794a498528b507d3145c85295a2f535)))
(br 95
(ke 5 7 0x569792b430ccd0a72f4ff19b0439794359d4d45e49086d1767683499514a53c294871ab59d7d)
(br 205
(ke 5 7 0x3045e8cfb5618231521033d9d6bd791ab0b57456f1b31da33cf50ef07732a7f8ca95b27c5386299533c5b)
(ke 0 0 0x0))))))
(br 119
(ke 5 8 0xbb92e2ecd58bf35e25d7733418621d331ea0f5264106669623f85889f0f5264bb3042d4cf)
(br 105
(ke 2 1 0xc295b)
(br 116
(ke 5 7 0x14630e30a519762fa6a46d67cc115b1d103694a589825a9fe32a1f4c7)
(br 118
(br 103
(ke 2 2 0xd2608f1)
(br 127
(ke 5 7 0x5f85f82ecbf18ed79822de304d5aee67d9b334afb1a654624ce98e61c1b423cbb0bb634294c76bd5b)
(ke 3 2 0xcd5dc25cc7)))
(ke 1 0 0xff))))))
(br 122
(br 103
(br 118
(br 96
(ke 3 3 0x745d123c638ab)
(ke 5 8 0x558408c71a65685697618e5288131c31ca309b3ac316a0976122699892f42ec23c379d631cb9))
(br 127
(ke 4 6 0x518ad16b2cc5d99a30428cbd)
(br 199
(ke 5 6 0xcd18d3bc3bc568bd34c2d45c8f92d46995a15a5e9d60b934cf3)
(br 82
(ke 2 2 0x21e635b3)
(br 73
(ke 5 6 0x34e59c77823c73d9b3ac3345e8ad34dad17659c5396b43db3)
(ke 5 6 0x156dc88121eb599a0633ac31a77ad656843d6b16b3bcbd))))))
(br 105
(br 79
(ke 5 8 0x931da2ecc119b23d3317a1de63db32de09b62ced3ac3b55b)
(ke 5 8 0x6088f10f29c638ef2ac13a608eb24c156608c73b43043bc3bd6b21c30499860a1e3cc8f0eb31cbd))
(ke 5 6 0x1827785cc9f04fb664085ccbb14e76b724f91e2f59f29d3718f43dad08f0793b4bb24ceb)))
(br 94
(br 105
(br 173
(ke 3 3 0x4d4678bb43ced)
(br 213
(ke 5 7 0x3044b9f230487847a667788d9da6e4cd97d6b4eb07699e11ebe8973cc3b4bb)
(ke 5 7 0xb788f3e4244c13bc31eb79d626d0f1793cc6b4eb18f07d31cef33c3bcbb0c11f23ad33)))
(br 103
(br 117
(br 82
(ke 4 6 0x6e5ab1ab6cc6e4d9ae667435ed9af21ab6e57d)
(br 214
(ke 5 8 0x9114e2b47358f4dd372b4c78a717e768d4afa2e466db3)
(ke 5 6 0x244912b5ab2f22e46cd8f0ad0ff2fa508519364dcbb)))
(br 119
(ke 4 6 0x1792e6d5b56c78d6af21da5d96b334244c1)
(ke 5 9 0x1821226098633a5d8a33b45a87498e0852ec6085185198e15a136749761d11a4c13b50f0b99da334f3)))
(br 102
(br 119
(ke 4 5 0x33a6ad7716b186609791b331e304eb)
(ke 5 8 0x2ec5f9265db3a745cd3fc1eca50d5a1ed9863831d7929573087b6618b2945d9fedc864ca763ceb))
(ke 1 0 0x7d))))
(br 185
(br 102
(ke 5 8 0x5ac698c70c73ccf10bf0a5332c7829d0f2f24995b27c294cf6cceb0409765acef0ca9d1664ed)
(br 117
(ke 4 5 0xb51da3058d214ed66454afa5299e13e3b4d3)
(br 121
(ke 3 3 0x17d18e3b4cf)
(br 105
(ke 4 6 0x3565bcc11767685d90a6795b1f21f2304ef)
(ke 5 6 0x21ab58a5085182768812ec5f59930a748ef0be8428a53b42ece933cc7)))))
(ke 5 9 0x14a21eb588784b9860a76cccc94a2b48f32a3342b4be94a679d63a427c5f4cf3cc10f30c6796b334ef))))))
(br 167
(br 181
(br 115
(br 134
(ke 4 4 0xf719e2d4dcb1a65cd30d318633cc7)
(br 161
(ke 2 1 0x3e57d)
(br 116
(ke 4 4 0x2fa798638bd31cc130c3e4d3)
(br 224
(ke 5 6 0x34c9b8f113734e6d471d9731d0f1a618e9b8c69bd3c4605b51b9304c5)
(ke 4 6 0x90b7a9b9a765c9f95b069bbe678c11813e4c5)))))
(br 122
(ke 4 5 0x77879b1a31cef33c33c33d4134c33cf9)
(ke 5 8 0x21e74996334302778c09e667879cb7962608f92b6c09a60f318d4dc634ab33c684c69a632d8f)))
(br 154
(br 115
(ke 5 8 0x69c30464c60b4e63833cf10d398eadabe12633d5f2fe366c998f34c2fe34ad9ab663cc34346857d)
(br 101
(ke 3 4 0x7697d63caf96f)
(ke 5 8 0x23c30c305172bec0831e799f2579a63b51730657c30c57cd36ac508af0519ee3bc798eb63ccf)))
(br 160
(ke 5 7 0x658d31d6d58cd3b4cf1a67995f3d434c7b8eb63c33ce7)
(br 193
(ke 3 2 0x739e65f4cf)
(br 139
(ke 4 7 0x31a7c8d5abe698cd18d33c658e7)
(ke 5 7 0x5f4162749823d4d343c3d4cf0c335a61899afa60834686ab669834d7d3e4356618d333ce7))))))
(br 173
(br 154
(br 115
(br 96
(ke 5 5 0x3fcc724432ca50c513a5c8dc8cdb323727f95a18631cbd)
(br 213
(ke 5 7 0x6785e9a619f3ac5fc6355f34d0d075972cc8d991e598bf986162698af996788cb89316630cff)
(br 187
(ke 5 6 0x19927caf996176679660fa27435e6659d4ccc7075b36694c3)
(br 31
(ke 5 6 0x19e759d63c4cb1332ec33caf9a61fe57c5fcaf9a6638cf97f0c757cc3)
(br 92
(ke 5 5 0xc70fa2cdd166da1312868694d32f44198e315a531a6f4b315f34c9d)
(ke 5 7 0xb1314e098a488a10744693149d16a32a3a24897a3422c44347f89d2f5bd))))))
(br 127
(ke 5 7 0x7487883e98e3dc5ec304c73b46196766c5f8d9b5e34a6bd773accb)
(ke 4 6 0xcc87b97a6784fb366bc679d657ccb)))
(br 181
(br 115
(br 134
(br 135
(ke 4 4 0x625811a6d08b9b2a2ec931a6655b9)
(ke 5 11 0x9f9a637224471c9d122ca84fd736f464d8131c3b2c68cf3c430c5ccc767c5a867c67ae661cbb77c30d77))
(br 94
(ke 4 6 0xc7266998c3166186609fe18e69937)
(br 124
(ke 0 0 0x0)
(br 64
(ke 5 6 0x31c3c4b304e9d25d98e599fe31cb33c43fc7893a2d4cb1a726e664c5)
(ke 5 7 0x35a634735b90c70c73a4332d6982302628da10f09d3047d3b499342624c71b5c103d5b92b585)))))
(br 123
(ke 3 4 0xcf2ce678b33d434ccb)
(br 127
(ke 5 7 0x598b364ccb17a63986748c31822a4ed33d810b33c42ccf5)
(ke 5 7 0x10d33269832cb73a424cb137274866ce95cc624a3162b99e21425e4f516f34ccf))))
(br 127
(br 102
(ke 2 2 0x2fc658f1)
(br 103
(ke 3 5 0x1da2f4c30e960c7a8f1)
(br 97
(ke 4 4 0x17a3b4c11e26587690d19623cc12f4e7)
(br 101
(ke 5 7 0x704869ce35a74874b5a39c635771ea3c4b30b13b5b3)
(ke 5 8 0x31a6748696620db303d460b5a59a667382c46cce72cd81)))))
(br 105
(ke 5 7 0x2dc93434604c485bade7685e9ea1a131c2e45885898eca9da36649a1a7391b)
(br 115
(ke 5 6 0xc1047986638bb0618cb3c4998f65fc5fc9997a63b420bd0bd30cc70cb3c424c3c4639662f63c4c3435b3)
(ke 4 5 0x1d2498b70659e2598bb1966845b9d23b4c7))))))
(br 179
(ke 5 7 0xed32c3a56316310f2c67699e21e3acd31770d30c718d33cc7366634d33cd5f4fc45d43)
(br 175
(br 159
(br 185
(ke 5 7 0x1a14dcbb17a19e869ce16e1cec691b34c6745bcd31da1a65bcbd0bd334f3)
(ke 5 5 0xc73ccc699e1e630274b2218d2bc2de5a9ea69863486b2260ce7))
(br 124
(ke 2 2 0xe7634d3)
(br 105
(ke 2 2 0x26a598bd)
(ke 5 7 0x13531a18e748bd0f11961865d9ce5bcc75dc2f42c6bc9da1dace83c4e75cccf1732ee0f333cbd1c13c4cd))))
(br 160
(br 99
(ke 4 5 0x7f855b4e7a99e19eb581ea678e965d77)
(ke 5 6 0x11b2f46587f99a19a33a3c4cf2d4177334ef5ec3264fcb59463e4d3))
(ke 3 2 0xb5b1e6799e3bd77)))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube5_ : ClosedState 279 (0x10000200102c000500000000000000000000000000000000, 0x41550000052003a00000000000000000000000000000000) :=
(br 117
(br 171
(br 190
(ke 5 8 0x5c8e12d45dc639824d8c10c17a4c28458c12f4614e16f46f470b320ad2a46ac15267b7a868384a16658d)
(br 202
(ke 5 7 0xcf6f5a73466adc53660d318ed98498bf0f133ced6bc384668bd19d795370de9a633591)
(br 198
(ke 4 5 0x1a66f5af3226cd7331eeb91619a22d9119134dd1)
(ke 5 10 0x334de8d79bd19331e266668e1146628990bf0cd31ca56bc102668d9b2eb9ba20cd3aa6f5d16459d))))
(br 183
(br 98
(br 82
(ke 4 6 0x20437b36609965cc5e99e17a638bf)
(ke 5 8 0x19ace836b1a1a6478cf32c5e9da1021b57d18219e05091ebe879205bd0c10a130cbb))
(br 120
(br 118
(ke 2 1 0x658cf)
(br 82
(ke 4 5 0x16630c5f85f9821ea638d9)
(ke 5 7 0x1829d8cd0cd674ff19e1bc65afa31c568d913b334811b2618b319b1bd5cccb18234c3044a8a133d8f)))
(br 153
(ke 4 5 0xcd18237a5e8f519b63c32cd3)
(br 76
(ke 5 9 0xad32c5c8b517a30c6a4c10c131c634d90bd30a3b4d3)
(ke 5 6 0x5f45f51b03cb5ade9bd3846685fb5a142beb320bf6b4c1)))))
(br 201
(br 190
(ke 0 0 0x0)
(br 179
(ke 5 6 0x31a43cce86759b33c5f86cd8531a18f2cc65b66438a1675af)
(ke 5 7 0x35638a4d47cd952d4df8679420c76cc87142eb9f330673b3ad787f822ce733d37)))
(br 204
(br 173
(ke 5 7 0x70c76b2a6b5af0c699669d9b07fa763d4cd0d99a70e16b5af67417ed384d4cf6bd73)
(br 185
(br 215
(ke 5 6 0xf3196738c70bb3bcc11722ec1ec6995a2363cc4994a28ccf)
(br 119
(ke 4 4 0x70b1a1c2568385bd5f4204cd)
(br 95
(ke 2 1 0x1cf335a7)
(br 135
(ke 3 3 0x14650cd38e7)
(br 199
(br 222
(ke 5 7 0xcb1ce4a86d1521ce408e897d65ccf0cf1ce708764509e262c9f)
(ke 4 6 0xe89a9634ca8e88e16741b57d0a519d65ccd))
(ke 4 5 0xcd1676cc9ab3a32c429953b47258d))))))
(ke 5 7 0xde8e16cd8f674cd8ceb5e3a235ebbb56658d78d317e1e62fcc54ec43cf5)))
(br 173
(ke 4 6 0x33c5f9966f421c658d5ace6982fdcf35ed391b)
(br 141
(ke 4 4 0x529feb39af5cd972ee32e59d8f)
(br 179
(ke 5 7 0xb966ce16acc2865aee356e78bbb5e1c21ab6dc3849522c43c6798a1263b4314cf34dbd)
(ke 5 5 0x1b76bdab32e45845b9e29c73b1e13ecb8c79af33cd3))))))))
(br 173
(br 127
(br 115
(ke 3 3 0xcc9870c7634cb)
(br 122
(ke 4 5 0x27d5f31cc399608b6bccf0cb18d31ce1)
(ke 5 9 0x13b1c219d35e5db5e57ccd634304c70bf61ced0d796a65431d8d3a40da31d8d1d132a31ccd384cb)))
(br 115
(br 195
(ke 3 4 0xd335e32ccc993)
(br 198
(ke 5 6 0x19e19e69869a1e57c65abe34c22ccf1d76bdab0c721e34d99)
(ke 4 6 0x33a6390f0ea98eca8c1867b66ceb5e69d93)))
(ke 5 7 0x24cb59ea2d6b98c987ab66156c98a33d4ed2e65accf)))
(br 103
(br 201
(br 171
(ke 5 7 0x674c68bb98d74434c879c36540d2608cb18d16a69afa2e4568b5162699990cb304e7)
(br 115
(ke 2 1 0x7258f)
(br 122
(ke 5 8 0x1af19a30431c609de66c22c6c9e60c13bcd316b43c6441da69b5e6ad8d)
(br 108
(ke 2 1 0xe1334f3)
(br 101
(ke 4 4 0x1da3bc708f31f4ca8769725acf1)
(ke 5 7 0x30477b3a3cc63c799a63048db1e23643ce118f3bc19ac79e650834cbd0d33cdab))))))
(br 222
(br 171
(br 119
(ke 4 6 0x32a6445198ed78d7afab18589a61da5f4c1)
(ke 5 6 0xe10c70ad34c608304d35f4e716b3b460976364204f51af39d0f))
(br 177
(ke 4 6 0xceb5e7a8e10f53c4ff1b233a17a19a568c13d4ef)
(br 183
(ke 5 7 0xf1142384a15ccbe9e2c78c68a318265834de318a3ccbd0ad17a334788c13d45acd9)
(br 213
(ke 3 2 0xc8996be973)
(br 204
(ke 5 7 0x1af21e7a8668cb1822858f18f39c629e233428cd30d30a13cc7798e1422b50f1d130573)
(ke 4 4 0x1ea2d66990d7243cd675cc5cd1b))))))
(br 215
(br 198
(br 105
(ke 4 6 0xd497211a7a84999a316708349856cc3d4ed)
(ke 5 6 0x1ea5c8a96a455d952ae668c71467083cc6558b22dab05a9965cd1b))
(br 171
(ke 4 6 0x17728c5a8639a6e88d98698a3085664ed6543857d)
(br 183
(ke 5 8 0x7a8699de3cd350f53c4608b519ace8bd3fc1ea4287ab3a35a674bd0c132ced0b533a5cd7d)
(br 213
(ke 3 3 0x1776747fb3a5f563)
(br 216
(ke 2 1 0x17d38563)
(ke 5 9 0x78c70c7fb3a10ae88e167466985066ae6ca819ab1bc662dad2facc816ad69993d4c7973163675b7))))))
(br 177
(ke 4 5 0x33a32c7a8ca9ad3bc1c25aafa0f15f585)
(br 187
(ke 5 6 0xc8ade2debe976ab99a304304c6ae631abeb321965cd1b)
(ke 4 6 0x1a6be98d35678869aae19b6358b1a932a62d99))))))
(br 96
(br 119
(br 122
(ke 5 7 0x4cccb17614631ced0c2a669ab3a6b464ced34c27ccd)
(ke 5 6 0xbeb7a4ccab8e71fe5d87f1bd4cccb1a46b46b56b0a33fccd))
(br 127
(ke 5 7 0x1b7674992d476abe30e7a8f132c32c5d8bf33432ce7)
(br 115
(ke 5 6 0x63c31daf21e5e9853322f4a509d3d59d55daf2ee6b4be9bd61c6742e45adbd5f593)
(ke 5 6 0x1575f4e91b243c2c4c99da498ed07727c4c8ab3d4d3))))
(br 89
(br 121
(ke 3 3 0xc71ce63db116f31cd9)
(br 127
(ke 5 9 0x31c2be61daf2be61ccd32c5a8bf0204cd674c73845ace7)
(ke 5 7 0x17d09d57d8d30e64ce7236047aee64ce705e8c9b1e698d93d50f)))
(br 82
(br 127
(ke 5 8 0x58aee3cb1a6686757731ccb1d25dcc693b0cb284cd0f518d276669761523d4c738431ce7)
(ke 5 6 0x19a16f65cd90d911b6341b2ceb266385f98d274d917635e57cc739c17a6c8cd16f31d85))
(br 194
(ke 5 7 0x1e25e9de3a45c9a631e2e4e70b79e639cd918f1fe3cccd)
(ke 5 8 0x639d26ad994cccb15630c664d59872ece7020cc584f98a769de0a32f4ff3343ccd9))))))))

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H3_R1_H3

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H3_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H3_R1.H3 := by
  intro c hex hav
  obtain ⟨s, hm, hr, hb⟩ := hex
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cube0_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube1_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube2_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube3_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube4_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube5_ c (not_goal hav) (factMask hr) (factMask hb)
