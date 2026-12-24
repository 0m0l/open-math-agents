import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H4_R1_H4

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
private theorem cube0_ : ClosedState 279 (0x34008900010000000000000000000000000000, 0x4004a003600200000000000000000000000000000) :=
(br 156
(br 172
(br 210
(ke 5 8 0x6748f2bc7b97a1ee50828cbd2441a65e90a0c315f1ce6997a46895)
(br 190
(ke 4 6 0x2951b1be22c7b8cb9461ce5dc59ccf2bc6d)
(br 220
(br 102
(br 60
(ke 5 7 0xb75ecb12ee3b84dafe2fe6184f8c323433a508c9aca55d53)
(br 87
(ke 3 4 0xcf35a675770ab60ca1)
(br 105
(ke 3 4 0x17b2346749516423485)
(ke 5 8 0x46c5e8cb3323062ac326a9983664ab1460b2618ce2ee64c2b6c0b5a33acc96546ca1))))
(ke 5 8 0x5e85e8569be22d812ca674c72841864695e11a15a6990a0bf5b4658ed12a28479))
(br 80
(br 94
(ke 5 7 0xc28bbb7a3dc35a6387bb3a3698f146c08b7b3a21c7b85889b34ccd)
(br 102
(br 202
(ke 3 4 0x30c9515e2e6cc97b)
(br 178
(ke 4 6 0x19d0c59becc9bd60cc08a31a69b8d68eeb326758f)
(ke 5 7 0x2ee5cd9918f302b99811cf60df5173664236558a3186bbb3a33a31ebb97b06db2634c518c3605ad)))
(ke 4 9 0x4d48b332369be1165186195e1166995a25433d9d)))
(br 70
(br 206
(ke 4 5 0x17f2ee5cc5cd9f0b12eeb7999)
(ke 5 7 0x2ba5bcc7ada2bc21457b2af08559ee17a35ab388f34c5dc65aca668af15a73599))
(ke 3 3 0xaf1962a6588b9))))))
(br 197
(br 87
(ke 2 1 0x30d57)
(br 171
(ke 5 8 0xc32ce2ce698a998f2fa1a66699e1a67b8d581bd9b1425e9ee5186999e30cdb)
(br 169
(ke 5 7 0x1c9284b3ae619e1b6698d336cc78698cc99eb39420b7665835942ca266ae9a622cbd)
(ke 4 5 0x17334c619421865eabe0a336d5d))))
(br 182
(br 171
(ke 5 9 0x6197d39d671eed984f9b61c10c3665671eecd8dd8d357c30d77)
(br 174
(ke 1 0 0x19d)
(br 173
(br 179
(ke 4 6 0x65aee578cb39c678a30dc90e698db)
(ke 5 6 0x16e2fc4782bccd3141a6af862b1e6d86589f9b62bd830cd95f33428d8319f36d79))
(ke 4 6 0x30e34c36d3f196548c519ac1abe1ab34d67))))
(br 187
(br 123
(ke 1 0 0x15d)
(br 87
(ke 4 7 0xd698e15665a665cc0c265b06ad957)
(br 195
(ke 3 3 0x2fc595ad2acc7)
(ke 5 8 0xa995730c59db3306b98bc9ad56c6b565173196ae9576645cc6ed5b15f67c32d830cb59d1b))))
(br 171
(ke 3 3 0x2f2dd97d2c4e76cd67)
(br 173
(ke 5 8 0xd695f2d4738db30616adc8d686b4db5946746cdad57c372de8bcb5a6758328436da5)
(ke 3 4 0x2e6afac260c60d65)))))))
(br 126
(br 160
(br 159
(ke 5 5 0x2455f2a5790d359cc58285a51a532c31c698cb64d63)
(br 177
(ke 5 8 0xaf6943089b30ca95e4c58c35b42a58917731ebe97a0c1b56bc861ace6585e96f19937d65)
(ke 4 6 0xd32a628c3b4c32f465965)))
(br 159
(br 182
(ke 5 7 0xc7abe55c645655e41a6af95759c17a55cdb62c32ce7)
(ke 5 5 0x6dac25e4af96e59cd339c574db62c36caf8b718357565))
(br 169
(ke 5 8 0x2de2aeb0ae62fcc18b99b6ae8c8866abab28665352c2ca81bec1aca5756316717e39d6d)
(ke 5 8 0xb2b1e15d34d6b0b39ce2ce618d3284618f7316302549b65dd35))))
(br 174
(br 159
(br 197
(ke 5 6 0xf7088ad62dcd31925486490a2f42a45185eb12509b60b560ce7)
(ke 5 8 0x2d63dcb399f5ad810b9b02302624a936c68c36d7357c16a1b650b02c1832d8316530657cdb1655ad63))
(br 166
(br 102
(br 100
(ke 4 7 0x17b32e60c28d730c1aee5784d9a6156c3963)
(ke 5 8 0x1a55648d0b9b4ab198119e5ac5197f604d08b98d30d2ad65797756436cac9a558ca1))
(br 84
(ke 5 6 0x17319e30d67156579632fc7baee3065f8b19b6254a10ad5f581)
(br 210
(ke 3 2 0x2bcb18a12f559)
(ke 5 7 0x2c659c604bfab2624a133e604c1850ab2fa82bcc50c52342dd7356460585181306d0989285cd))))
(br 155
(br 187
(ke 4 5 0x146b985795630cce8af33559)
(br 172
(ke 5 6 0x8d3545e8c59a6665531a55aca10ccb16156bcae63dc5fd9915ece8b599b604cd)
(ke 4 6 0xb52d630c6043359b36cbc973334c3aa667c61d63)))
(br 154
(ke 5 8 0x59ca91ee1a6695590a95dc3145cd99564c59420a1564d3192a98bb860d7754cb5)
(ke 4 3 0x5f96f0e75dd773165659d)))))
(br 102
(br 204
(br 182
(ke 3 2 0x97aaeb59b65cd65)
(br 159
(ke 3 2 0x1b62dc2dd63)
(ke 5 9 0x316316ab8dcb3a58d731635fc595830c35bc186b1aeeac8322508594c3704c58639776755960455d79)))
(br 192
(br 159
(br 176
(ke 5 7 0x19636ccd98f0d32d65b82a56b3365582a46dae62ac5cca34bc34d5f)
(br 166
(ke 5 7 0x16336cb992f2be15f34ca531e2e64f8e0abe508b58db5e5910b70a31b64f8b9a5e2ada5)
(ke 5 6 0x9f16b5b44bccb1a65956b2e63c9a5163284db56c1b6b1836d6534d5f)))
(br 166
(br 200
(br 224
(br 71
(ke 4 5 0xb7186b196b0db55c58ca5)
(ke 5 7 0x29457c5dc8d8bd5ac30d575e45dc46d6b136618db58cb286d8cf55c31eb18a557ca1))
(br 188
(ke 3 4 0x5dc578bd0a930c57dad)
(ke 5 6 0x15730cbb9ad58cbbabee9ac6d68af9772a46aca31b634dd32f4a11ad2d655d9d)))
(br 80
(br 210
(ke 5 7 0x618db5fcac95f17f5ac2b2ea9f15cc35a6796b11b11b5dcab25e36d5b)
(ke 5 8 0x2b2294af2be619332b65cc5cca346c33c26cdb1866986bd7f1955cd63))
(ke 4 4 0xb195623daf3d234c95674254c5)))
(ke 5 6 0x594619a61865dcaf09530cc34bc6db5a1b60ca61830dad284bd58d59)))
(br 182
(ke 3 4 0x196af96515315299957)
(br 166
(ke 5 7 0xa134a1522856311b2ae2a4c3836ca159c509116b46bc950b3a22284a958d91)
(ke 4 6 0x2be6db4a58cc7ac25e53f)))))
(ke 5 6 0x34c56aca28c4dc6cd6730d570b3afa0a94fd6d5842da2da69a7e5f417a9f8ad5955b)))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube1_ : ClosedState 279 (0x34008900000000000000000000000000000000, 0x4a003600210000000000000000000000000000) :=
(br 162
(br 115
(br 97
(br 169
(br 90
(ke 3 4 0x1ad3c56d12ad98d3)
(br 105
(ke 3 5 0x18a2b468ace9c95d)
(ke 5 9 0x15a16765411625dab62cbf98a1393bcc11672fe459392ba2fe4b98a304fd067ace5fcdf)))
(br 171
(br 217
(br 74
(ke 2 2 0x1cc628b5)
(br 187
(ke 2 1 0x678bb)
(ke 5 7 0x93176372b3afa36c79344b88ccb726345c49b21d912b57d13a2d459cb898a344b10bb0d134d59)))
(ke 5 6 0xfd2e636d7d565391675f4fd32c1e2568d16443145f4d32d59b))
(br 179
(br 126
(br 187
(ke 4 4 0x5d95e5985792a3044e49d)
(br 205
(ke 0 0 0x0)
(br 217
(ke 5 7 0x58b2ea09b622cad102999ab12abe82c4811b65d8c09ab17673d71)
(ke 5 9 0x17665c2fa6545ca6632eb98d09e25f48b1a62fa4e8628cb25dab0b12eda7))))
(br 98
(br 187
(ke 5 8 0x4090e2545f5ab266438952bc2bc5a9221332bcba8ae96a3c8ae93a366254bb)
(br 88
(ke 4 7 0x2bc4ab2e23cf127237db30812b4a68db)
(ke 5 10 0xaf0d9ad25f46759b3667889d16a4e4be9816acb98de0ba96a2bc8117d15e368c58205b35f599181255b9)))
(ke 5 6 0x2fa344ad1722d44a8568608d15b42b5b96644e5ab3b41be34d7d2d48d)))
(ke 3 6 0x274d365cbbae65fd59))))
(br 92
(br 126
(br 101
(ke 4 4 0x63c9e8b3aee63d672ee56cb1)
(ke 5 7 0x3996716769cd313e2a60de37d672cc2555b2e21bea9aea4bc1cc5f4c79562fa5a4b359cc5))
(br 105
(br 104
(ke 3 4 0x13a5f49d2c45a895)
(ke 5 8 0x5e4c596d0c516636d7327e6299f2ba2b44e8e992aad8ac84a9b6ab82cc4e8ad0ad255b30952bd67))
(br 91
(ke 2 2 0x5cca989d)
(br 77
(ke 3 4 0x2ae5745755b31431553)
(br 70
(ke 5 7 0x1da1bebeb66b38a998f2ac2adb919607970c25d8f2cd671534f56d)
(br 203
(ke 4 5 0x26615e588954cc6d98a18a36d73)
(br 210
(ke 3 2 0x6daae56cc5)
(ke 5 8 0xb39730bb3b40dab38ed2cc4e86885f4b32ba498bb204204af1e5670811769798a093182274c536d6d))))))))
(br 77
(br 98
(br 151
(ke 2 1 0xb32d593)
(br 109
(ke 5 9 0x5e4ba9710ad5a4b695d34c5746faa625c1a454c8114d5749d)
(ke 5 7 0xcc9711626f902d996d54c62ca99972546cca997756d75)))
(ke 2 1 0x658d3))
(br 105
(ke 4 4 0xb3564b392a0952158f09c962564d1)
(br 93
(ke 4 7 0x8106359c978205670f2255675dc97926628cf)
(ke 5 7 0x6a85b9a22da5985dd8f2fab384e4812c5331a12ea4ccc5acec7824d676ccb31674bcc5))))))
(br 118
(br 171
(br 109
(br 84
(ke 5 6 0x4d8c3664c364466d8109b322b89425f430c314c5b3654c30c668bb64479)
(ke 5 7 0x26cb59fa59b165c4b326c62b363543f47e8cd664b89421750f2e698aa98d5850b2e139304930b92ecc3))
(br 104
(ke 5 7 0x163334c316d21c5dc779462ce1866297e2ee598428c8952314cf)
(br 103
(ke 5 7 0x1862cc8d33433481664b397e3c459c8d2a459d715b42cc284c31715d4c5)
(ke 5 10 0x18a3bc0c55ddd52f265427d536646644485d93ebb862ae21533f591284cd30c54cdf))))
(br 185
(br 73
(br 106
(ke 4 4 0xb3ae2628ef2ec4e8c10c53c4c3)
(ke 5 5 0xf134a2a42ce51b2e5b4a92f259c31c28cc33145e4d98f26296d2e4db))
(br 80
(br 109
(ke 5 7 0x18b146548cd0b195261b2e152604b884b986628b59533bc58cad9531791ab54cad963334fd)
(ke 5 8 0x28c5d858c4faa614eb19fa2ee7799a163334c50a933cc3))
(ke 5 6 0x2a60f25b99a14a9798e3f5670ef334598c536c5b4204b898a294cf)))
(br 80
(br 199
(br 119
(ke 4 5 0x322c899aa98c9953564bb96f)
(ke 5 6 0x669562c613654946cb99e1525b858ca909b2c62b6669fa4d8a317954cb3963314db))
(ke 5 7 0x61ace2a467861b22b3aee5645dd5b0fd1de2e2628b38db2a433259cc33356b))
(ke 4 4 0xdb26c6793e33cc556c30c2a45f4c533d67))))
(br 109
(br 171
(br 205
(br 97
(ke 4 5 0x4988734c4e449b567e84e88634cba8c137d97)
(br 126
(ke 5 6 0x32625c9b5d46598b18b27c2724d89f21cc50792cc871621ab54c9b09b34ccd)
(ke 5 6 0x793346093a35421ccd34c21ca9043942628cb96d0a10349be608c534c9b)))
(br 97
(ke 5 7 0x3565ac645bf54ca11ac2a45cb2e1725d8b58a99fa65c93)
(br 169
(ke 5 5 0x2b59133cb68c58d59367782945098a6659130e272645ab334fd)
(ke 5 12 0x68cb58b9b7e14a322669fa37c4b8a31a60955f4c11522ea6293662c136668bcac6b59620cd34cd5))))
(br 101
(br 179
(ke 5 8 0x548b89627e8c7ac62a4cd1630e66287e8b198a52813e25c433f4c3)
(br 173
(ke 4 4 0x2c631ecb8668509627e837d97163284df63cc5)
(ke 5 8 0x16e30c7326c7eb26b58c565c26d8f0cfae69f869cb716b34eb6859b1e2f25ac3358f3f42e6cb98f31563)))
(br 80
(br 199
(br 92
(ke 4 6 0xcb95b1ee669a62dc1dcc5)
(br 98
(ke 5 7 0x17312634c87146ad866866aea0873356954c5d4cc97119ab1824cfd18237ca5)
(br 96
(ke 4 6 0x4e88a6b45284c8a53f46a8d68a50d3354cd)
(ke 5 10 0x5189b1566f85990e356156ad9fa1fad2825cfd13e2b64db2e15337ca91533bccd))))
(br 185
(br 92
(ke 1 0 0xcd)
(br 97
(ke 4 5 0x6b17f314fd24c59cbb15d2c63bd97)
(ke 5 9 0xd516d532cc4bd6308734c529fa2c4cb8fe1fad28a99de18e5499a09f334c5)))
(ke 4 6 0xd359c668c35acfd16b3143353f0d31465ad5b)))
(br 185
(br 97
(ke 2 2 0x314cb8ef)
(ke 5 9 0x1a21531e4c5645793bcb49a50d695a7e8b68588793f4b30b134c1e4b48b1314cd03556724cb9))
(ke 2 1 0xc156cc5)))))
(br 106
(br 119
(br 169
(ke 4 5 0x31e698ab0a71265bcab96f5646accd284c3)
(ke 5 7 0x4f4ac9912de64cb998f09f09f32c126579562ba2baac98619727c2bcab99930c55cd33356b))
(br 111
(ke 4 5 0x5b469aa6336284c30cd33cb31422ad8f)
(br 105
(ke 3 2 0xb99424a8cd)
(br 123
(ke 5 7 0x4cc4ccaeaee5accb2dc1965bac615e62c1f4498a10af22c2bcbb2dd73)
(ke 5 7 0x61aae19e5786699615730c65867a5e58cb996b30c2c4cb2bcc5)))))
(br 103
(br 105
(ke 4 4 0x61aceab98a2aeb1936abb1e2a4cd)
(br 111
(ke 5 7 0xcd58c55cc359c2cd8f17531e51859d5754cc508b1535d46456319130c1865196332d6d)
(br 98
(br 186
(ke 3 3 0x5299a5c46cd7d)
(br 177
(ke 5 5 0x4bccb0cb5ac6cc6cd775cd7135a28c28d6d16732d8f)
(ke 5 8 0x14226c2ce6598633e6ccb314630c162619735ad670a329a196b9a5e5784985297d2a65cc5f48d28cc1)))
(ke 5 7 0x14a58c579522cc294c315e2ae4d85787b9662948d0b32c6b894a2042bc9b3356d))))
(br 119
(br 169
(ke 4 7 0xa72de669732fe5bc284b7b222de19a50b56ab893)
(br 185
(ke 4 9 0xbb195284c5ab25e4baad6668d10b5b3e6b4c5)
(ke 5 7 0x2f266866866aea19ac897617f3345fd9d334af04f99aab899996b58658d299155d6f)))
(ke 4 6 0x2da0cb18a62976bb862ad6579a2788d3)))))))
(br 172
(br 102
(br 119
(br 109
(br 169
(ke 2 2 0x63c3f983)
(br 185
(ke 4 5 0x1373165e41469b94217628ca69621422c539)
(ke 5 8 0x1652f58134c17a69abe63cbf8162d99361a6c58c355c31eabb262be4dd83)))
(br 97
(br 101
(ke 3 3 0x17730627ab7933)
(br 94
(br 80
(ke 4 4 0x5a46099d2753957c8726ca99a62fe28d75)
(ke 5 8 0x15e5d46988d5a5a5305835ecc12346749d09b34c1957523c11a608b4aea3e979))
(br 80
(br 156
(ke 4 5 0x67581316bb9912fe17721d73)
(ke 5 9 0xb4b02574ba97716f60d3715d1694dcbaae61815dd570dc8c76042eac1ae699953))
(ke 5 7 0x1752ea6dccba6eb597f3062ed372ea32e9c97b5dc27ca995f04f45294d2bcbb5dd57))))
(ke 5 9 0xa69372d654c54c9b1460d5284d317aa98a321c176c1953146bb82ed6b17754c9f0ae9395cd5f)))
(br 118
(br 91
(ke 5 7 0x1393044896f1631e426e3caea888b79752c6694bd0645630c31e4951912f581)
(br 70
(ke 3 4 0x26cbdaae28466539)
(ke 5 9 0xc12c6c097505584f4a12c64f44e9425e9863229c936bd80796655717a4d81e5574e56d)))
(br 111
(br 105
(br 104
(ke 2 1 0x438db)
(br 97
(ke 1 0 0x197)
(br 103
(ke 5 5 0x59428c6928c4489b2c415a4d8b48ae8d2b19662ca55c8d)
(ke 5 8 0x11157c1724383993918f59454c9b2accbac6142b48c0aae4e4ba9712c4db))))
(br 175
(ke 4 7 0xcf65cc095727a6198315d302a68605913165e563)
(ke 5 6 0x16458851aae59cdb30616f60cc317509b5a46655754d6d)))
(br 105
(ke 4 8 0x10a9b93d28421c8f0a12ac0ee589366d8b7)
(ke 5 6 0x2f26596e2f62dcab1a52d2a6ae65ac55cb9ada6d863d632fe5b49b)))))
(br 87
(br 123
(ke 4 7 0x2dc4996b5a4ab25e4e8559826a8d1)
(br 156
(ke 5 7 0x18634c5997a7383599734c3590a1b4b10bd2cc569ce33cd1)
(br 96
(ke 4 6 0x6a861aea5dcc32f62b6c185eaea73981)
(br 174
(ke 5 5 0x1925ac9d3446393acbba649aee6a85dcd560c0c92746a4d55dce7)
(ke 4 7 0x1922aebb8ab1866a9de32c62cd10c794d39cd3)))))
(br 92
(br 156
(br 105
(ke 4 6 0xbd2e60db274df57cab8a11b359c5985ccbd274e7)
(ke 5 8 0x9b18636cc10c332c509be2f44d4678304db186ab8bd3b411a0fe26d7537c1fc468beace284598b7304e7))
(br 96
(br 180
(ke 3 3 0x4dcd52e22553d)
(ke 5 7 0x30214236c37a4f4db604ed26ac09a52fa30d3d2ea274a111a6f89a8508619533b5750ed4cce7))
(ke 5 8 0xa984a97a699ce15313644455d6937c768b489b17665d5f2cea695b2a6b495734c4d57539c9d)))
(br 156
(br 115
(br 96
(br 94
(ke 4 4 0x2357334c870b11942ecdb)
(ke 5 8 0x9a8d20a24e84e94213a328329da26a26a598fa1de1da9a8da1422b4274d11852cc8d))
(ke 4 5 0x4e88734c458cb8bb274bd135176274ed))
(br 111
(ke 4 7 0x15f1d49a89d14a2ca4694213a2f69a99955cc1)
(br 109
(ke 4 4 0x13a2ec2ec3c9da136499da60cc1)
(ke 5 7 0x60926056942699de34426a6883045d4a33442e65089123c438a362cd33bcbd))))
(br 96
(br 180
(ke 5 5 0x6f97637d370df4f423cb12ec6f9b606d1772553d13d2f4e7)
(br 192
(ke 5 6 0x5183b4a137c37c69a7a57cbbaae3069e9333bc1764497b3b456aae4cce7)
(ke 5 6 0xcf2fe5bc54c97067aae6f9330295113bc24d7319e508d2a227682ecef2f537)))
(br 174
(br 115
(ke 4 6 0x698bb23c5d92a648ad27434cbd)
(br 119
(ke 5 7 0xcc89a9a654c9a9a64e849845942639aa09d2ec0f425491146142369a65e8b98ce94232cc9)
(ke 4 5 0xaf935284ab84d8ce996648ad)))
(ke 4 6 0x688d515f1cc5d836cbb2f42f4699ce2ae39cdf)))))))
(br 102
(br 177
(br 118
(br 166
(br 192
(ke 5 8 0x1461425995f2ee254a104d9425483ca220a126cbd30c2f426c694c52852f)
(ke 4 6 0x95222c88619425488896ec68bd))
(ke 5 8 0x2be15b4bc6a9b655c5b5531710b75d4b6b3230d110a16042eaaf97755c64430d812f53d))
(br 120
(ke 4 5 0x6a8c9166af942b6aae4d902294b598a678cb)
(br 123
(br 109
(br 80
(ke 3 2 0x63d8f26c5955d)
(br 159
(ke 4 5 0x19134a136ab8c89692f4355a51f4b385b96d2cccb)
(ke 5 6 0xc7acaab865ad265b4a2f4b70b134c4bce09675b54d)))
(ke 2 2 0x2f25b8d3))
(br 126
(br 105
(ke 4 5 0x15f324c796b0359b6a98b7)
(br 109
(br 159
(ke 4 6 0x1ad57cd3bb6b292f30663c5956b)
(ke 5 10 0xab852971372372cc991284704afad20a1664ae992b28a998f55c30c2856532d3d))
(ke 3 3 0x1532ae6198f)))
(br 169
(br 136
(ke 4 4 0x5b4db5bd6f5b4c319931436d5f)
(ke 5 7 0xb4a9a31e6796f34c60c9eabe5b5650d31b61b62e259952664dab1e204cf0cf30d57))
(br 166
(ke 5 8 0x284b35fc2958169cb68fe65d7f31e56c63d8736c16262b06165196c18658c197f2842958157cc3)
(ke 5 5 0x594b3064abe6188734d655955d57c58b2a294a936d3d)))))))
(br 187
(br 123
(ke 4 5 0x6a85ad5d17a5b9aa3bd4d)
(br 118
(br 166
(ke 4 5 0x2be3bd8d1575ec30d570652f4cf18a3bca146d81)
(br 156
(ke 4 6 0x182274c316618267aae0c3194bd)
(br 158
(ke 5 9 0xb330d572a688b325c466430c30d9955cb882ec4d95f30ca1153186644bd5d4b08284bd8ef55d81)
(ke 2 1 0x61937))))
(br 119
(br 97
(ke 5 8 0x2aebd8c90bb5ac2edb330657a9a17a376aba721832ba579650cb06b2bd570812f53d)
(ke 3 3 0x1835344fae654cc9))
(ke 5 8 0x2ae1966a89e9531996cc62d3d5b5570af1695b54d0a557ccf1570cf2bcc9))))
(br 166
(br 120
(ke 3 3 0x1571b4abb8233c81)
(br 118
(ke 2 1 0xc88c3)
(br 180
(ke 5 7 0x6448155dc11110c355c444c1aa6549be186186af9533bc35454c54d8f36cbd)
(ke 4 4 0xa91a6ab9be0c3294ef1730a93bcbd))))
(br 159
(br 109
(br 101
(ke 3 3 0xc8b2628d9d5cc27d83)
(ke 5 7 0x16b2ca32227c62d731653222e664b5ad29691922e6599934bc8517912f2ca648b2b225a4bd))
(ke 4 5 0x2d67b8b735460cef0bd2ae57ced))
(br 158
(br 179
(ke 4 8 0x16532467867ab6c798325e30c5d44458d57c66553)
(br 197
(ke 5 8 0x183575112ca54cd98d363caf8769861a633c30ced54c1a6af856aa619726c56b1e6daae1a63b4bd)
(br 89
(ke 5 8 0x13957cbd9692c25945956f2ba026db333cf10cf37c13ec79533b45a4648c336d57)
(ke 4 4 0x57d6f444b28c6aa61861bea98a995f36d57))))
(br 153
(ke 5 7 0xed19113eb3861b226f86e4df5fd11027d692ea6f8bd63d53)
(ke 5 7 0xf12ae679830528ed30d5f13eab85e986322b983d8ab93e5cd8f0cdad2c1855c79594db)))))))
(br 177
(br 87
(ke 4 8 0x4994d2da628504c53546895d27a55cf1)
(br 97
(br 120
(br 185
(ke 3 5 0x1aa315b319214276957)
(br 171
(ke 5 8 0x18a19eb689eabe54cbea7a2bea69525c45356b09e99ebb8d1)
(br 192
(ke 4 6 0x18a14d33c1f4cf18aa69da508cb)
(ke 5 6 0x59c6284e96228c978b69673f4bc862afa5b5ab50432433d7d1b959d3d))))
(br 126
(ke 5 9 0x19655cdf0649963b5410204df314cb17aa095d30255cdb)
(ke 5 9 0x2ba54ad2d596f54d113021522d2534c532c5a42de88aa6608678152b4a7aafaae2ae604ed)))
(br 118
(ke 4 6 0x27e4f446926448a12f6608fd)
(ke 5 8 0x142136438b115d19e6485a8c1354c9a82548d50a11966fad21be6086faba6d8fd))))
(br 166
(ke 5 7 0x18a6591137c6d8444df0db444649be548e70bb2f49d133181322ab8354931021962bca95a4f1)
(br 160
(br 178
(ke 1 0 0x16f)
(br 183
(ke 2 1 0xef584cb)
(br 156
(ke 5 9 0x1ab36c768d18e1aea102d98ed59c2ce5d89736dab09d1ad5d436cbd60ce707932d5f)
(br 198
(ke 2 2 0x196af975)
(ke 5 7 0x204e717a57c6f86faa6b493a2a42d25e854c812d273836cb4abe659fa15a2d4e730a1ce688cb5d4f1)))))
(br 158
(br 179
(ke 5 8 0x39cc11a6342d598d2ba1b939c5eaeaaf8768654bb0cc8bd39c67b2ed9aae1ce3c433cd5aae5bd53)
(br 197
(br 94
(ke 3 5 0x3026096939ca995d)
(br 87
(ke 2 1 0x6ccf1)
(ke 5 8 0x1753c45a4699ab182af9ce3245c8b50b33043c4ed081274e706d9823c457454ca937c304d51a557)))
(br 224
(br 89
(ke 4 6 0x2d257ccb5bcbd8afaee2ee366cdaae2ae5bd53)
(ke 5 6 0x5bdab5a4ae97b2ee2be36668d9b2eeab82f56f19b57553))
(ke 5 7 0x739b357c5bdab386afb061e2bbb766cc6cd7f2f657c33d7755c5d455cf12ba5bd53))))
(br 169
(br 151
(ke 0 0 0x0)
(br 153
(ke 5 6 0x7796718ab4991444498664ba84e8f15a43f59159ce7)
(ke 5 7 0xd31ceae8ae9be2222f56f15215237cb786f96f664c105faae356498738b392637a2d4c55d4f1)))
(br 154
(br 179
(ke 4 6 0x38665cba9ce2ea789816cc3c56b)
(ke 5 7 0xd996a336608d59e23666f8678baaee5f83b57728c9327228c6983c8479825d8609392741e42ecdf2a4db))
(ke 5 10 0x12668d692ed5f32a5946ac60b366d8c897e05a9ce36db91b31996e57d59c3b577))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube2_ : ClosedState 279 (0x34000900000000000000000000000000000000, 0x4a00b600000000000000000000000000000000) :=
(br 120
(br 162
(br 105
(br 106
(br 163
(br 185
(ke 4 5 0x17115eb89ad171644cd185322a696d)
(ke 5 7 0xad3d4ab99ac58d59571cc55c508f521c59c5c4a117155cc30b3191164334b1191254af))
(br 181
(br 74
(ke 5 6 0x7a98b635671269eae21ea2b5851575745cccf9691675ecaf)
(br 174
(ke 4 5 0x1692bccf22e30c57aae33e2bd73)
(ke 5 10 0x66ae22ac2acf727a2e2b3833cf7614f51711853bccb0cf8c35c5571852ceb984f4b898e2ccaf)))
(br 73
(ke 5 6 0xcf39c9b1e65f9572cea992a4aaa658c7ab1e16754cc30ef167254af)
(br 55
(br 199
(ke 5 9 0x3dd5b2ae32cb126c58c45c9721c29c589221ee3d4ad0b327a578738f51912bc95)
(ke 5 6 0xad59cf50d9ace739ab2f6b395b2de578b6857aba25557))
(ke 4 5 0x55d170a133d711ce588b3956162b88da16926c95)))))
(br 115
(br 88
(br 87
(ke 2 2 0x59ca38c5)
(ke 5 10 0x4a9575b4b497b1712d24a8aba7e13d19e1bc8b56d8f15730c2b64d96712abe85686f98a3bd47))
(br 158
(ke 5 7 0x2ce6195a09b63ca3932569660af2cc6092a0b32b4a1)
(ke 5 7 0xb32346891a344952bc60812657891254ad18609b2541264a95a34575)))
(br 121
(ke 5 8 0x1361366586290a0992b461a9a2b4a91625786291a0c52822c4af2542c4568569962bccd)
(br 139
(br 97
(ke 4 7 0xa3b02654a694711a3359155c18ab38498bf2b57d)
(br 88
(ke 5 8 0xa38c8ac62e24d89310e50b1e1475c424cba849b224daae28e2c6498c52d6334af)
(ke 4 7 0x6911a12a2345999118f5c4b591a322349422bccd)))
(br 103
(br 102
(br 74
(ke 3 4 0x2346910a2bd47)
(br 174
(ke 3 3 0xc0ad6508af)
(br 184
(ke 5 5 0x634690a3aa6428b351c578a3b1e468b19472ae2d25cc2848b5acb1)
(ke 5 6 0xb68b6b2222553045b82588b99472f246b1e1ee5a56b))))
(ke 5 8 0x1571742859f2c4b38da0baae98a1673148d04d98a2c495))
(br 163
(br 171
(ke 4 4 0x6895a3359115a9e8bf2a42a4b1)
(ke 5 8 0xae94d284c50b13342a47516250837d67644ad0a11752de77ae61522f65bd731625782245688f334f5))
(ke 5 7 0x5d4579815ac1265cd6b0d13d457ace1a23143f4569262bd670ad4f44387799a2f62a4bf5ad57)))))))
(br 98
(br 179
(br 182
(br 95
(ke 5 6 0x45986738c38619be58d3b1632a628c61aae2fa409ce5488114d5a4c314a354af)
(br 205
(ke 4 5 0x9d8c337c28ccb18e37268557)
(br 195
(ke 4 4 0xff1e62766f8638f33545c4e7)
(br 160
(ke 5 7 0xaf1463cc5bcc370c32cb79560b34fc204af39c32c28c658cf63d63)
(br 190
(ke 5 8 0x6598228c67b863cc6895e12e33dab0579bd5ecab857861aaed593339c6b563)
(ke 4 5 0x23463c65956d9a9a1021ce68b4231e684d5))))))
(br 217
(br 97
(ke 5 9 0x23c5a4be8b99a25781a2be95eab81025f95e17eba9ce674c09572f6116be9626f85fa662ae5cd63)
(br 101
(ke 4 7 0xff2c46a95e10273863b3617158d731332ac33ca9)
(br 121
(ke 4 7 0x51ca6ad22bc6b5713029f824d7315e63933)
(br 103
(ke 3 2 0x15eab8df63d63)
(br 93
(ke 4 4 0x37cbb8d50b25797739c3fcc7)
(ke 5 7 0x1da0a52acd531c1874ecb137d4751caf1564cc2bc7309f9ab2cc8b0af24ce7))))))
(br 126
(br 115
(ke 5 7 0x3022bca393322c5c5751470812d2bd95e6185795608130cbb)
(ke 5 8 0x3b45d8ab09f32c28c4eca399b196ba8af1464b8ab9812fcdf163334c3))
(br 203
(br 101
(ke 5 7 0x5d43b4668d5afab89ce33c37cff19a16333caf2046b4d097d57433ca9)
(br 87
(ke 5 7 0x5f4ae8951a237c5cc5cc5198e39cab06f8cf5f4e1a5e2ee738b89feb48b7ae658cc3)
(ke 5 7 0x4b9426f94237c8b12611730c7f9461fe6386184a8c7116b985195667822c9989730ce7)))
(br 185
(ke 3 3 0xd1654be9ad)
(br 190
(ke 5 8 0x30cab9a228e4ec588c39fe6f82ccf310240966344af2ea6193339c3fd63)
(ke 5 7 0xbc8798ba8bbabacdb4214d5744a9ce355a10f30d13fc73b2ab4981)))))))
(br 151
(br 169
(ke 4 7 0x658a95e5692e21965cd6f0e761c63963)
(ke 5 8 0x5c4b497324c30caf3445e4cb16935432ccf58c0af2c6b4afe163345733025e54d))
(br 186
(br 104
(ke 5 5 0x438c31ce54ca327ca35ed5708510e739da10a55ccd)
(br 214
(ke 5 7 0xc99ce61c5b46fb1e31eb18738c1163765730e70e21026f9be6cccb97b5f437d871635cd5b)
(br 184
(ke 4 4 0xab99a6058b62cbd9973b455d7d)
(ke 5 7 0x1da3fc2c5472a66f821ced1632ae5297d33ca9173162174294cd19e5f495))))
(br 207
(br 95
(br 177
(ke 4 7 0x1869d9170d13fc5c430cd129458822cc335424ccf)
(br 121
(ke 4 7 0x568cd0932944d89f98e4cc518bd8951aa2a4af)
(ke 5 7 0x39c33c4f9461ce28c932ee5788137d5b26615eb78beaae6182ec689fe15e738cf0af30d73)))
(br 88
(br 177
(ke 4 5 0x6192e2bd7d32cb68a333d73)
(ke 5 7 0x51857986ab86f9022a4cb03699e51851cdf30d5b0e716d6b454879b0e5cd4d))
(ke 5 8 0x30e2bcff2ec678cb05b3cc6185acc313e14a2c6618a33fc7985186391658c58cc333d73)))
(br 214
(br 88
(ke 4 4 0xc386fab661d812e6a6861d6d0cf5cd63)
(br 177
(ke 4 5 0x3fc618c397eb885ccbf5b463d7d)
(br 102
(ke 5 6 0x1ab68433d81075ae6b88b6a9a19e19eb894d5ccff0cb51d5d)
(br 174
(ke 4 5 0xbe9872dac08ff2fa6757f1770e761d73)
(ke 5 10 0xda2042ebc2204a38ad29a1e628c67ada0e7604b6ae60af1bebe97b2de604c356c5b553)))))
(ke 4 7 0xa513e2c45f8f315b3fceb1e632d9b0af30c4fcab))))))
(br 126
(br 115
(br 96
(ke 3 3 0x3ad3f31e59c87)
(br 97
(ke 5 7 0x22cdf08b0a117b2fa66cbeb3ea39162fa51d7537cb1)
(ke 5 8 0x8b2042045f9222f24d8ba93f266b395322c5d851cc7ace55c912c4cb)))
(br 118
(br 111
(ke 4 5 0x26c549634ecab8ba9632a4c30ab97e28ca5)
(br 99
(ke 2 2 0x2e6224cd)
(br 102
(ke 5 7 0x18261b02368b69021764ec11a60996196429912e661861aa658c27c5cd3f10258ccb28571)
(ke 4 5 0x9310e30c54c9f102b793f17e27cad))))
(br 97
(br 111
(ke 5 9 0x16710e15e9e8bf13b58c2a440aea2fa15e5d5672aebe84595766d4705095e55c2a6abaea528ab93b58cb1)
(ke 5 9 0x13d0d6aea284bab223562cd732945dcaf175336a3840ac65accd))
(ke 3 2 0x37c5d8a1294c7))))
(br 119
(br 106
(br 101
(ke 5 8 0x732fc5689f1732663dc9106f1264b89789f956638574a10aeaf22ba5095a2c48b0a3ae630caf)
(ke 5 7 0x3d45acaf2a69da8e5797319155cc315318655ca515315730c9b0f715e2ae618970c3aa61562bd6b31c93))
(br 102
(br 103
(ke 4 5 0xb99825188b1ee0c155cbb)
(ke 5 8 0x13e1874cc5297632c574a316235615eaba8e5ac5c4a55cc55d750ab8d609b204a12fcc3))
(br 86
(ke 5 7 0xbda7e102999ce658c708b1530c151c2fcaf0a3aaeba9be618d1)
(br 96
(ke 3 2 0xcf55c33d73)
(br 82
(ke 3 4 0x1eeab8bb33c5d4c3)
(ke 5 10 0x1692a65895739ccb0ab9ce5d8c708d0535733dca99626782e2ba8a396b2bcb130c5d45d4d118e32ca9))))))
(br 182
(br 77
(br 197
(br 106
(ke 5 6 0x499622c6b88b18cd6b42c59f1871716453d05acaf3ccf7)
(ke 5 6 0xed3344ec6f92eab89330c5795230455ccd2c6678e7))
(br 188
(br 186
(ke 2 1 0xea8ed)
(br 123
(ke 3 3 0x27633d575c46855d)
(br 102
(ke 4 5 0x33e3d481186ab99b30eb895d)
(ke 5 7 0x618ff1962ba6a85f99e32655c9f9ce19633ca305691a2b436962e08d515716233c6a9535c591))))
(br 206
(ke 5 10 0x1be3687d2c46084094a162294cd7040ba99e4099a0da6ab5a0529866f8cf2a41ad33e4996b3555d)
(br 89
(br 242
(ke 4 6 0x30ccd2ae6786196a186568569ce1635c4d5)
(ke 5 10 0x305ad06f8c364467962c398f18e304568c30a9ade6f8cf4f43d4c895715e668f7))
(ke 5 6 0x1e69d9beb795730c45cc756cb196f0f755ccf33c7a98f0c319e9d8af33430ce7)))))
(br 63
(br 103
(br 123
(ke 4 5 0x28c55cb33ccd19e628dc351cae82cd8b19d29573)
(ke 5 7 0x1fe3d42a476aea5d4ab9662fca51753342e6598529a257855cbf2e632cc1))
(br 115
(ke 5 8 0xb38bf17127e46ace588588fa13e6099617932cad055ace2fcd1)
(br 118
(ke 5 7 0x2e67593b3acbf1761d6608b998e2766f86693f1822e2bc89f8c159ccb)
(br 121
(ke 4 4 0x13f23452966b799619ace82cca55ccd1)
(ke 5 9 0xf50cd1823d45799a2c4609760a5344c71671c33265bc335732cccb0b10b11752accb37cff)))))
(br 84
(br 103
(ke 5 6 0x116528b35d5731822e62ce65ac62c62c6304a52fc2ccaf)
(br 111
(ke 5 7 0x27a28c11a2d4ff2c45299b2945f8f50b532c56986182166618294852fced)
(ke 5 7 0x8f2ea0af5042356959c2b4c31fe468429da2fc4f8c328c58c5197e2bca5644d1)))
(br 104
(br 123
(ke 4 4 0x28eb9922196798b99666794a0932ecd5)
(br 179
(br 102
(ke 3 4 0x1ea618ab09f27e658bb)
(ke 5 8 0x5a42ec99b563223cd3f2c62e23b4c7ac6c897d1716342959d28c21c9f84397d305a1))
(ke 5 6 0x22c62d6307f97618258cc3334c7ac64fc7f8f34fc9f0f323c3b422ccf28cb3)))
(br 101
(br 89
(br 123
(ke 2 1 0x574cf)
(br 88
(ke 4 5 0xab96f0ff4fc5186144095a6f8cd)
(ke 5 7 0x27a5a83c89f90e568ab2e69f96315e668678ad28c10eb38a3171334c1)))
(br 179
(br 79
(ke 4 5 0x1fe43a7e568af0af354644cd)
(ke 5 8 0x739e6568b14fc8b0a33fc39c7f8459866f8588588991464599e1aa30c67833cb1204af))
(ke 4 6 0xae99a705c1644810af28c8113e2bcae99a3dd79)))
(br 86
(ke 4 5 0x7f9821ce5d9ea4ec578e730cdf)
(br 83
(ke 5 6 0x1da7b9aa19a618b11ce37c09e5996a334af16328ccf)
(br 89
(br 106
(ke 4 5 0xf319e19eb199a32239c7931eb196933661d3d)
(br 96
(ke 3 2 0x27a3b43fccd)
(br 102
(ke 4 8 0xeb61cb18bb4ec678679471fe7a87f8cf5cc5ccaf)
(ke 5 7 0x1025794657967146b185795d3dc22c489620b9ac62bd91294cf))))
(ke 4 7 0x1171feb19be618e716333c30cd5)))))))))
(br 189
(br 70
(br 106
(br 123
(ke 3 4 0x2ba51caf3cc5acbb)
(br 102
(ke 4 5 0x12e4789f30c28e7995e14e28e578b192e574cb)
(br 74
(ke 3 3 0x12eb395e598bb)
(br 151
(ke 4 5 0x3225e4af2d21732d257a9a1862bd63)
(ke 5 5 0x5995d1693ccb18b49862bcb316b2ec1e45799606f25c1e4af30d67)))))
(br 104
(br 115
(ke 1 0 0x12f)
(br 123
(ke 1 0 0xcb)
(br 179
(ke 4 5 0x4ed6330cab85d9ea37c1667f84b9e630ccb)
(ke 5 9 0x2c611e3b5731da58cb31561667987a96330ccd12a0a758d2f))))
(br 111
(ke 5 7 0x16330d3d09b5f473a7a2fa61982186518cd8c113b30c30cbea8e15e305170c139cb1)
(br 101
(ke 5 9 0xc30bb13f2d427a9face3fc619162ccad0c3304e713d0814bc518b39827684b8f31913b4cd)
(ke 5 6 0x7f92f14e7583b4eb2ccc12c63d4578578a75ccc30aea765ccf3)))))
(br 84
(br 111
(ke 5 6 0xff2c57127615ea38c89635f4ba98617e2c4304b397530d9b)
(ke 5 8 0x5f8ff1e65a8aeac65f43b4c30c32b430c214ed534276be842a9a2bca56441863a8ad5a4d1))
(br 106
(ke 5 7 0x31ab894d4ec7698f58d9116b5742ba798c896625eb1b0e095334a689e8f757569)
(br 115
(ke 4 5 0x14d5e4b137c598bb2b42ccb5)
(ke 5 8 0x4ecc32c42c4ff37c56c8b2ea58c4bd7932c142659827682c66199b09f61ced1562c4cd)))))
(br 103
(ke 5 7 0xb194a518b795715758cc316f2ac6894632c6088b2eab98af)
(br 111
(ke 4 6 0x659fe16a2c4ab2343e8b515a618a5055cc3284ed)
(ke 5 6 0x34499967345631672bcc306196a25e23cd13ac344c7)))))))))
(br 157
(br 159
(br 174
(br 121
(ke 4 5 0x16b6247b85a4c52dab38c527c6a89b0b3234cd)
(br 115
(ke 3 3 0x1665f8c1ae63065cd67)
(ke 5 7 0xc968cbb19ad186f32c598b4ad6324599aa4d82fc7b9361aa669560ab16d27ccd2ce26cff)))
(br 182
(br 179
(ke 5 8 0x2b4df17e0bf58cbb1413065a4cb05dad2d5aae738ab97e1cea3b6658cb319130e5a4f3)
(br 123
(ke 1 0 0x157)
(br 102
(ke 5 7 0xb33ac9f0ab3b411a5589f6b45e4598ef3543bc5d9620bf5a4f3)
(br 95
(ke 5 9 0x3cc3ac7991e3ad831ce3b46a89315b3cd790c91aa60cb30c3b065a4c5)
(ke 4 5 0xc18c92b65a5831832ccdf05a5911b4d5)))))
(br 160
(br 177
(ke 3 2 0x3f4768ad3b5ad)
(ke 5 5 0x33a629da2c4cb3f4df1aa769ad31579173166af8ca9b3654c509357c33a654c93f569))
(ke 5 10 0x1572be0b357dad0b31fa09d17e798d9ae662b3a69419d32c559927eab60c556ccd19d57d69))))
(br 156
(br 174
(br 127
(ke 4 5 0x15f08d3345ed8337c2ec6fb0e58d67)
(br 102
(ke 0 0 0x0)
(br 121
(ke 2 2 0x61cb38f7)
(ke 5 8 0x1633146face5cc2ed5f09d0d25f9860df30c7b95605d26a6285a4c31665cd6739c16730dbd0c533d7d))))
(br 171
(br 103
(ke 5 6 0x31ab49a9304b186295ebe95e59c588bf1eeb68b68c7ad257ccd)
(br 118
(ke 4 5 0x20463c669762cc61b22b68345910c359d7d)
(ke 5 6 0x5d8bf0d15b56d5f56706916d56cbf19514a669860b34d4322d596d37d3530cb1)))
(br 169
(ke 4 5 0x33d5f30e19e30d690bf3ac33d63)
(br 173
(ke 5 7 0x66875b3a57cd298f58c519bec399318f19a75ada1d637c618b699e2ce68b1206fb0ece9a518765569)
(ke 5 6 0xc6b3e619be254b109b2fc3b45f4cf314b69da2d4664c532d6315f062ac63dc61d675b4d1)))))
(br 171
(br 123
(ke 5 8 0x2bcbb2c626c1714d4bb0913bc5792617629415e1dec89374d4bb64c830b508d2da5294658ccf)
(br 179
(br 97
(ke 5 7 0x2f654b025e4b895d0df2fe3325ed9b5b419e6fd6d644316322d599b5b569)
(ke 5 6 0x12619e1bec896933d5328c18a6a8cf1ce5d858ccf05d92233d7d4d4bb17e33caf39cb3))
(br 158
(br 192
(ke 5 7 0x2fa5a8df13533cc309a9bebe986588cd0df19e152619da0cf2cce7)
(br 182
(br 224
(ke 5 10 0x1862c426c9d1ea478ad0eb2cc6599217b3226499a1872cc61d7b3226a857854ac6304cf)
(ke 5 5 0x33ca3274608af30d5d3426a4c8966c58e7336c59866458b16a67861cb335599))
(br 174
(ke 5 8 0x608a30c357c186d08618af684c90cdb3a6ab52bd8d098b5a415e6a8cf5ac39d87)
(br 190
(ke 5 8 0xdf19633c73864a6a4e8d596a65433ad4b3258cc316639c664c32c62d4c919633cf5)
(ke 4 3 0x19212a6a99ebb9de354cd)))))
(br 200
(br 182
(br 95
(ke 5 8 0xd2618d5b5633cc3674bb98f6642a477b56bc86ac9d0a99da1fd992cc2cd8715e15233d63)
(br 102
(ke 4 5 0x1865dabe0bb30cef0ef2bc58ccf)
(ke 5 7 0x324568d137c5e4769965182bca30cd9bed596330c2ccd50af0c358ccf)))
(br 184
(ke 4 5 0x6343c94a634af0af334c6bca5e4ceb321fa33d63)
(ke 5 7 0x3546493ace8778af98633ccd0c90c319a589fab497d)))
(br 207
(br 97
(ke 5 10 0x7686ad5f17e5f55d0ef0c92be4099a24c9d0c930470caf17d58d6909a97e518675711695f4b1)
(ke 4 6 0x6a8cf106b482fccb24c4d4a30cf1463355d))
(ke 4 4 0xbf19e1de1d64f9862fc9b98632caf))))))
(br 177
(br 103
(ke 0 0 0x0)
(br 126
(br 111
(ke 5 8 0x59d6930e5c457c28d875b430d6732430e6498f56c2e256cc32940de518af98611628c5998759ced)
(ke 5 6 0x1da16656d2f27aa0966578579960979d6478af2ecc9))
(ke 1 0 0x9b)))
(br 195
(ke 4 5 0x3142ccc939cb593617e798d13dc354cd)
(br 111
(ke 5 7 0xc18f70c357cb698b2fa116c0b5635666cbeb062cd67)
(ke 5 8 0x2ce7385dceb334ce8c12da758a32ce334c90b98cd136678778b495e1deb989b354f7)))))))
(br 122
(br 171
(br 115
(br 158
(br 88
(ke 4 5 0x325874d433c952cc204c3)
(br 90
(ke 3 4 0xc38812cc4a953)
(ke 5 8 0x254479a65385398627c5d45dc30db33bc4f95e64810ab684d9775f4205753245b49a93a284b3)))
(br 186
(ke 3 3 0x95162ca96d)
(br 74
(ke 3 4 0x162b4b3a2d2c697d)
(ke 5 7 0x2bc67d3f18715e0f25989d4d4408c59665f4d30a9b9e6356d0c30872cc5da6a1712da598812c567))))
(br 97
(br 158
(br 173
(ke 4 4 0xb49356759b19d5f45ad67)
(br 52
(ke 3 3 0x3366ab569a8a9)
(ke 5 7 0x34da51aa0af674b14d4334679021aad7aee6543257d075b66cdb320b1abe54cdf19234ca9)))
(br 186
(ke 1 0 0x147)
(br 179
(ke 5 7 0x19b2da34c5aca95349c866d8d15ea68d364466d6d2e260535)
(br 200
(br 102
(ke 4 6 0x32a5dd390c9534204ccad6192b8947)
(ke 5 7 0x32a66ca697d2ee2da29a9a84e8d25888b8caaa65dc2a45b5352c59d13516251d71))
(ke 5 7 0x2da9c902535812d2664b8ad62e2a38a694719a13a9a9620c9334a3)))))
(br 103
(br 105
(ke 5 7 0x9e9aa2ce664c94f48d1425989e97d2541742cca999251ccd)
(br 177
(ke 4 4 0x354645532cc5d9710b32555f)
(br 87
(ke 5 5 0x1429a89a9461912ce9aae63863457d1aa9a859d355ccb3)
(br 123
(ke 5 6 0x31ca3041a6a588a3645355dc3bd732ec102519363160febb858a6a26cb3)
(ke 4 4 0x1469e96d16d5b451a7a4d599)))))
(br 106
(ke 5 7 0x59a6a0b334c870cb2e234d4756cb88b995e37c63857d732ec26c5c5352cc9f)
(ke 5 9 0xa698e1661a6254599a65d55309a966344cb21c8b8518eb2ea1533accd27cc9)))))
(br 156
(br 97
(br 169
(ke 4 8 0x51af215aba90224c19e4996a34452935)
(ke 5 6 0x8d19a27a60ca32b459cd11771fe57ccd56c2ea4383455b28d41))
(br 127
(ke 5 6 0x51ac6678ad08d15f2b4b199612a59cd108d0cf57ccd)
(ke 5 6 0x33e5b45dace34427e2ed5f2a65a8a98b68b556c2da9eac61666995b63c58d5f334cf)))
(br 153
(br 166
(br 102
(ke 5 10 0xa397f30e778c70519de619fe16d30c810ff2ac588b59aa0ef204c9)
(ke 5 8 0xc7135644b996932c638bf986588618bf9a2518cf8c89692c4c9))
(br 182
(br 163
(ke 4 7 0x34cbe96f644c30e7605671ee2ce669a5)
(ke 5 7 0x5ac166b79ce3558f1ce588c95a462cc69693359d2f25dc15661ace63c59ce764553))
(ke 5 10 0x67430c6ab1a15ac59a618b34d9d59d532fa2a630ccd2c6b4947)))
(br 141
(br 158
(ke 5 8 0x4f86f986192b78b31622d4c332c2de618ef3342eaa98c334c30eb682dae25a4d5)
(br 166
(br 88
(ke 3 5 0x2048b8bb19a32426cd5)
(br 106
(ke 4 5 0x2be65af634c7b851c6d3343dd69)
(ke 5 7 0x34c68846af61fec698130c156bd98127ccd0d1075af634ca3081334c9)))
(ke 4 9 0x15f17530cdf1aa344668d351c35458ad20c35d553)))
(br 126
(br 97
(ke 4 7 0x833253d2a6166c18a5106a0852abe6f8d3)
(ke 5 8 0x9331d2f1a645c15f2c4b39961ceb88d30c724c5c4b6996af8498d356c4bd633253f))
(br 115
(br 166
(ke 4 5 0x36acebd9926041fcb161459cd1)
(br 180
(ke 5 6 0x166afacece83255f2c434c34c254c957d3d0d9ace2c56d)
(ke 5 5 0x16727a5ed5b5d44f5711850d34f44f57557c69ace2cc6944f57557c5e4cb56c6055f2c56d)))
(br 127
(ke 5 6 0x27c674b357c2cd6d2c4534cd37aa69750cd5a432d6d15f2ccd1)
(br 88
(ke 3 4 0x16b26cb485d8b357cd5)
(ke 5 8 0x34c9e926af85785788734c75a8e2c69795e2ec2b4ef18e25e4d856831c932ed5f14734c126af9472ccd5)))))))))
(br 117
(br 115
(br 98
(br 151
(ke 2 1 0x6055b)
(br 95
(br 182
(ke 4 5 0x9b28e13aa689f947574272408b9aeaab953)
(ke 5 7 0x2ea244a68bbad256d3f28e54c186bdaaeca8205770ff15b51c9a922ae851d5d0c355d81))
(ke 5 6 0x15d15d5c53f2a62ba6055d2da302ada7ecab1e9b9470af32a9a95355d75)))
(br 90
(br 182
(ke 5 5 0x13d574ad95313d66cbea6a4f4872cd5708117d2ccbf)
(ke 5 9 0x54c32d3d15d25455c9aaae9aaba2aebe9694f44d49525e3e82eeaba6a234911472ae56d81))
(br 104
(ke 5 8 0x14e2ea2662ae9a97e4e8d61824a8d35d4ad9412d22aea695d23c2fcb3)
(br 74
(ke 2 1 0x2ccc9)
(br 100
(br 78
(ke 4 3 0xfaab8af26c1056d26d79204bf)
(ke 5 8 0x3e89911a5d8af15d10a15721457ababf95d5d4b48aea7e3ea7a598b683f4b3214bf))
(ke 5 5 0x1572ea9a9421f44c9fa15d2cc8d0a3a7e10eae84f4b355c9d))))))
(br 121
(br 169
(ke 3 2 0x334a1284c532d39)
(br 166
(ke 5 7 0x32c6686882fd3f3141029f99ab48c91a29f8a5057a7e62827c4099666ada0cd6055d)
(br 163
(ke 2 1 0x5cd5b)
(br 173
(ke 5 8 0x624ca88d315690af5b45b4cd4fc2d53d05fa7e2fac08af5742fc2fccb0bf3142ee629422bd39)
(ke 4 4 0x624b99a23245b4cd60d3f)))))
(br 127
(br 174
(ke 5 8 0x306604af14d5cc43aea1669e8bf11a13e6689fae6314cb)
(br 163
(ke 3 3 0x1965f51b56c56d73)
(br 166
(ke 5 7 0x18111b30e186bdab61734cd690c096d60cb986b427ccb5b4cd4fc2fd732a4668b998a152314cb0cd60563)
(ke 5 8 0xc7ada2e625e6598a648d117e5cc508cd09d27a336668bf2e66582fd413155b))))
(br 151
(ke 4 5 0x32c6493f324324cb302b18c3)
(br 118
(br 163
(br 80
(ke 4 6 0xaba7a61854982314658a69752e2314cd)
(ke 5 10 0x13e2cc9f996316316334b35b429c6fa6a59aeacd8baae609f2cdaf2f233628c4b9733145b4bc8c52fd57))
(br 169
(ke 5 7 0x15233462996519731954d4b6aae5f8ba94213d5fcba9261965cc5e44f56d1af27aba99755c9f)
(ke 5 7 0xb9865a82266a691e27c9c8bf0a95342decd86297e5cd3555d77)))
(br 97
(br 163
(br 185
(ke 3 4 0x5f4c88c5ada33557)
(br 171
(br 205
(ke 5 6 0x16a9e94d332b698173cd797f5d5b313d1a69eb0227ab68cd3043155b)
(ke 5 7 0x1a69e89d534b685e4ef334c581a49d14269b2218b5f5af))
(ke 4 7 0xb7ada5ec9995d16a3144e9352eeae8508cd4cd81)))
(br 169
(br 171
(br 200
(ke 4 5 0xc91669a96a17e528688b317eb68284ef1fa34ccd)
(ke 5 8 0x2743e98b4d44dcc518b26e2fcb509d19b2d53d1372945d4cd))
(ke 4 8 0x14a9cada28c9e9352ee3345e4bf32c5fc93))
(br 187
(br 102
(ke 4 6 0xbb4f5570bf56c648ab94a17e3bd4d)
(ke 5 7 0x5fab61392fc5cca317e9ab22ab864855cbf31455ca553466c5a85785a96616f1f4cb3253d))
(ke 2 1 0x15d6755b))))
(br 169
(br 171
(ke 5 8 0x9e966166ba84d9be27a2cccb21c2da438cb2fc2cc7792614d6549e8ba89362c6744f4c15b49f)
(ke 4 4 0x5d45f963266b689a93d1f4cb))
(ke 5 7 0x27e56d3d19a2da3dae65b4bc93e1a62cc4fb16518cd27a5d45e5735dd5717716d32d5d))))))))
(br 127
(br 159
(br 115
(br 98
(ke 5 8 0x9356c409562ed670852cc871662acca9695d44bc9b0c1aba5d4950b6abe2daad82ad5b5a4b1)
(br 104
(ke 3 3 0x8d59c97895)
(br 101
(ke 5 8 0x2da57cc997627448b06306b38af96d5cc2dab9af6162598b698316708d116af9262ccb5)
(ke 5 6 0x4684a84a94e57d6915f2d45357b2cc60c2d4b326cc9))))
(br 111
(ke 5 5 0x30221c9e81ccaf2c4c190e234b34f423464ac62bec1ac6af8e618a234b32c4cb)
(br 104
(ke 5 8 0x93314b398e12612662863ace5d87984299a59ae663c2f657cb6ace07f2cc2349f334cb)
(ke 5 9 0x2c42ac598c29812dab98fe14d244c503f99a5b57b16d2be639960c4abe6582c94215f32cc72eced))))
(br 153
(ke 5 9 0x18a5f9ce0d12da5a4e7314344e713a6286290ab98a12fc3bc3bd733354d06897e3355b)
(br 177
(br 156
(ke 3 4 0x162a095d32c32d5f)
(ke 5 6 0xa332cc097e3343125f8518cd33d730cfb1e2da62b3eb98cf196c78768d15cd7550431e658c08cf2a53d))
(br 156
(br 174
(ke 4 5 0x30d5b32cad1a20bf39cb504dd772bccd)
(br 101
(ke 5 8 0xb12cc1be5a98660c66859c614ad2da6f8b6a6a4e9624f44d4bf15f3355b)
(ke 5 8 0x6895ead813527456ab6589866f85ec15a6fb3e2bcc359ce7)))
(br 160
(ke 4 4 0xcb57cbf56d3d2e6b48af84996d5cd75)
(br 158
(ke 4 7 0x2d22bc6796d1923342accd8b3ada658ef)
(br 174
(ke 4 4 0x19a59cc9aeec19a332d47)
(ke 5 8 0x2de604bd8af0bf16728c11ac899ab39692ee67d730d119ac6866b0e1ad3146f81226698a678a36054d))))))))
(br 102
(br 177
(br 103
(ke 5 6 0x644b4a7229ac08bb86295d535732a661ad69b96d0bf1a657d3d0f70b6b66c888153557)
(br 151
(ke 1 0 0xcb)
(br 139
(ke 3 4 0x102324c353455d39)
(ke 5 8 0x18f19632457c2fc5355f32c57d730409da294d12e2af8b895f0628d26897eab8315772bcc3))))
(br 182
(br 171
(br 97
(br 87
(ke 4 4 0x2e62fd774f42054d0b898b64547)
(br 52
(ke 5 8 0x11b46c4090e10e6099146c4b8c12cc315751a62746054d)
(ke 5 7 0x528ed196c896b2ee99854c3b55f1dd3d0bb9a2a68c88b346c5187692e2c8b8962a3811a4d9922c4d3)))
(br 103
(br 87
(ke 3 4 0x14d0fe598c9936418d3)
(ke 5 8 0xbf28c72cae91b2cc3142be8d9663dd47085316a389b2cc589a62362047ba9a05db6628d7731e34d39))
(ke 5 8 0x59a8e1661995ac5e54732c9f35411a354d329a29a5893945c27c18a438b598ab995f2a626c9f32ced)))
(br 87
(ke 5 6 0x1aac195b3cd3f18f14a9c8b993f3025a54d0f32e606a9a6b3a3657547)
(br 101
(br 118
(ke 4 6 0x27d471534cc5cd3911b57c33ab9a7e2664fd4d)
(ke 5 8 0x4f85991a2044fcb594d16a9f93313f2cd47099b3aae9aa18f2e26a8812c428c5dcb59474ccc3))
(ke 4 4 0xd334cc94cc9f9da2cd3f316798cf))))
(br 171
(br 166
(ke 5 8 0xa3574619de26caf86798a31e31a528af8f733c64b822d2644d1)
(ke 5 9 0x19e63c6199d31a3b5395e4b8975051a8e35464aba4cc3f4618a98a30cd91e619de186176648ed57d3d))
(br 87
(ke 4 6 0x5ac8daf6a69372b62b69c947)
(br 101
(ke 4 5 0x4cd4d5e4a9a725a4354a3aba1393b55f)
(ke 5 8 0x1de46cb993d17356ca3899a9a102ae846c769ad53446d470cf57581))))))
(br 177
(br 171
(br 184
(ke 2 1 0x9b96d)
(br 104
(ke 4 5 0x5dc62a9a5b4bf1532fab3975)
(br 84
(ke 5 8 0x274529622fc644beacea686054d5b49b8645530b696a678b6abe5dd3d)
(ke 5 8 0x644b69996446cd7554cbe867aee1624f45fad61810bf5b5910814f55f))))
(br 192
(ke 3 3 0x5354d3b499937)
(br 87
(ke 5 7 0x2e646ace7e8c51775ccb5a820c92fac196b2ee9e94d)
(br 101
(br 166
(ke 1 0 0xa3)
(br 185
(ke 1 0 0x139)
(br 175
(ke 4 5 0x1be7e86f902d98d10d13b539)
(ke 5 8 0x4b8b79692fa3f583152166b6b06b7a826f89c99e2ee59c27ab39525f92f))))
(ke 4 5 0x3b4d115f3f497833d7725ead94d)))))
(br 171
(br 158
(br 179
(ke 4 6 0x2fa6acb339c5f56b1a154c5f569)
(br 197
(ke 5 7 0x2cc579471626f8579027386ccb533c2cc0d2d0aba336cc9aa1362b4d3)
(ke 5 7 0xe18578cf17b37db30c70c125d9b02cc36857902d9b2266c7395f0d51a5a37048f)))
(br 179
(br 166
(ke 2 2 0x13ad98d3)
(br 205
(ke 4 7 0x33217ed58d32fe5d5c30d0aead9a6a1a15d553)
(ke 5 8 0x2d44e98b4d5ab54cdf8df8baa6ad98df8cf5ad911b93329c8a99951536cd69)))
(br 186
(br 154
(br 200
(ke 4 5 0x224d09a23b58b1661be528b5)
(ke 5 7 0x332cab3262c2959d66c33acdb0233a18214662b36d0837c76b36dc8d08768cb67412e6598a2d55f))
(ke 4 6 0x1b35ed9b1da162b998a16213a3b5912eec5979))
(br 200
(br 95
(ke 5 8 0x2946929a3f4294ed0da13a6ab3a15e1a44e8ed2cc37c76857ae234d79)
(br 89
(ke 4 7 0xe737d35274568a56ac8d8cf)
(ke 5 8 0xa567433c6f8af62c70d791a613a1361521b46962c698e711e32c9d674302e0af25c4b1)))
(ke 5 6 0x2a54d2c4cb04da3632c9f2fccd97d1464d4b506fa6aaf946bb979076b32be8af2fd39)))))
(br 87
(ke 4 6 0x5dd4d16956ca0862869b02a3a3615b59d39)
(br 115
(br 153
(ke 5 5 0x2d25faa617ea68c0b2a54cbf0b167c37c644bf59d47)
(ke 5 8 0x28e7697d26a574dc8b126ab3ab65ed3937c5ec51c59d3d574d3))
(br 185
(ke 3 4 0x67ccea6662c4cccb)
(br 101
(br 141
(ke 5 6 0x67cb78b7aa6162302bca8e0b121c354bf57c2bea39535d48714662abeaf92e67c57c9f17e37d67)
(ke 5 8 0x4e9622b45a8c157c26aafade9c85a5530bf3221912fd6751c2d25e4bf5dc18354d9d5bd33))
(ke 3 2 0x33e9995f34d1b)))))))))))))
(br 126
(br 115
(br 162
(br 98
(br 180
(br 179
(br 105
(ke 3 2 0x2eb3ebe98f)
(ke 5 7 0x4fc4b8b91be1b66cc5dae6166e19ab1732ec81156579530791623764aafa654af0af1162745c4b137cc3))
(ke 5 8 0x16234cd363c61ab6186b995336c254b8a5e19354d75))
(br 190
(br 173
(ke 5 7 0x25434c699366f9b612abb86f8af1a6b381166f98612a5796232637d75)
(br 179
(br 97
(ke 5 7 0xaf1a66ac998951b4408951721e5b90af266bb8ab8459be09737caf0df34cb1)
(ke 5 7 0x275331332ec4cc6f8bb9765984a9a6272408ab08734db904a8814cd770d32c4af))
(ke 5 8 0x17f2e62e23566e49d67cd319325c9b0c32c4b99b65d557)))
(br 174
(ke 3 2 0x30e509715cda5)
(br 169
(ke 5 7 0xc9a82282b884fb0e5e4eb30e1d6a08b11362826f826d4164d75)
(br 171
(ke 3 3 0x19f2ce5d46d9675cd71)
(br 179
(ke 5 10 0xaf173173604b894212e34c578c32f25d4b8b3e61cc98b337c5c4dc9772ed41)
(ke 4 6 0x36d932f22eec39730b9942c0975)))))))
(br 112
(br 105
(ke 5 7 0xbc8952c5570bc9812fa58ab615e2b4c28da56916588578871625982c4a385cafac092ab395d)
(br 95
(ke 5 10 0x1532e69c95d1be2e6429422fa569162cc0852c428e5f46d284ae91615a5995e15d10a508b315d59c95)
(ke 5 9 0x2c5670bf8df1472c48b12212a2ae272b988d12ab3afa508beaba1912825f44aace5695e618b9)))
(br 96
(br 101
(ke 5 7 0x169574a98bcae65f8bd9774f46d84f98f17e5a463d7d59c5f4b1)
(ke 5 10 0x55c6985f4db574618d312ab384aae60c32b45cada1a6b49536e4bb8b1))
(br 118
(ke 5 6 0xb9a7e55ccb0c32ec32c36cc3157266438bf37c13f1732756732cb9)
(br 92
(br 97
(ke 3 3 0x17d5d44e8d3)
(br 95
(ke 1 0 0xcb)
(br 111
(ke 4 3 0x1a654c63d871750d359d7d)
(ke 5 7 0x13a4f8b3a7e0b34f410e59ace2c49711eb38931cc5cda705893abd92a698bb))))
(ke 5 11 0x10228e1865c481185274c32ea61d7d37c204af14725c5b813a619be6d8be827ccb1b6b39572ee5c4bb))))))
(br 153
(br 112
(br 179
(ke 5 7 0xb09392fa2fac08a9b2228e54d6d0bf15334d8702bd775f55d)
(ke 5 7 0x3164a8b32a656c584585811395f42f56d55cb116d1792daab8b6aa61664d44aac21830af67d77574bf))
(br 122
(ke 5 6 0xc8a72b386faa65f4c3ace32d472b631ea98bd2c56d)
(br 92
(ke 4 7 0x5089551cc092aab9535d451ca9b06162b6967)
(br 117
(br 74
(ke 4 5 0xbd2fcc197e60d5d32a54cc5)
(br 193
(ke 3 2 0xbf54c57547)
(ke 5 9 0xd5aaec0b2ab69871952aeb995d1472babb82fa629165dd5b2fc61cbaaa618f54c9f85b4c92fd91)))
(ke 4 6 0x2e65f97555cad85f4c8aaebb837d4759c37d53)))))
(br 156
(br 112
(br 95
(ke 5 8 0xc337c8b2f661c9f82eeab986578458458af2f4eb0bbb0e2acb3)
(br 158
(ke 4 5 0x61cb357cc295d34c34cc3)
(ke 5 11 0x15718337c9f8d30ab95e2fa3c8b130c5a8b915e2ac0d6619666f8614c09622bc5b48734d67)))
(br 117
(ke 5 9 0xb30ae93229d7f2e62b6c190232a604ae9426d85f826c509b69f8af2f414c2f55b2d44f4b9)
(br 122
(br 92
(ke 4 5 0x13f1be2ed671860bd59cd3)
(ke 5 9 0x2cc30a6f96d27e659022ec5e8604bd34d670ab850ab64b8c39762ae1672256d34cdb))
(br 157
(br 109
(ke 5 8 0x5986acc30971865eaae18612e2845fc7960c50936628b137c274bb)
(ke 5 10 0x1e4df30c5687913a5f4df1220ab16930c599025798a1865e86289f9962cc5d9721962cc55c9f97a314b1))
(ke 5 8 0x40ab66f8ad837d5b6ad6736c5c8af97a3b4ca9770d315e6657d55c56d7b)))))
(br 159
(br 105
(br 112
(ke 5 8 0x5929c568a118b4f41cc61d3d2ce5984297a2ce4a8c58c594759d5d)
(br 142
(ke 5 8 0x15b2be63ca1192274a112e214bd1652b4594c136c2eab49712ba4a991)
(br 92
(ke 4 4 0xb34f45c4932b6b49ea2ce2c56d)
(br 87
(ke 3 3 0x15b17a7a947)
(br 122
(ke 5 7 0x29c951665a8b716516e508b28adad25e8594db316568648bd14762d67)
(ke 4 4 0x62b2a4286490a6dada3165cd5d))))))
(br 89
(br 193
(ke 5 6 0x2d23168e84b8c59beb68e162d7330e7585aa76ae85a58b064b16ae8af59c57565)
(br 83
(ke 5 9 0x10a5c442b66ab82c55737c1bec586da76af8970b11b64bd7316164c5d55d)
(br 213
(br 174
(ke 2 2 0x66caf93b)
(br 176
(ke 4 8 0x1b6c59953ac488608428df3ad6d13b2bc498e1)
(ke 5 6 0x3169dad25c437cc9aca1ccb2b6663cb8ada0e61ea4b85f9be4ed5f)))
(ke 5 7 0x326b28931934ec5ec6f89312eaf86fb165cceb15e24c70ac22e61929e96712664d5d))))
(br 73
(br 201
(ke 3 4 0x1823d4db055a3a658e1)
(br 75
(ke 4 4 0x6db16c186d9ea2bc314b9)
(br 174
(ke 4 4 0x18a8eb461b6c58578b68db3ad83)
(br 112
(ke 1 0 0x183)
(ke 5 8 0x11d3041ccb495b60cb99d62bcc917315f47457d83040ad22bc60ceb214c50850cb2d4f509e902254b9)))))
(br 65
(br 201
(ke 5 9 0x973243253b1ea5686596206110a6d92e8e850a765e8af11d3042acb9)
(br 185
(ke 4 5 0x192399b60b14eccb15e1b62fceb)
(ke 5 8 0x1929d8870e60fa2849b25c3d49d8af8e6276ae9962bc324df06d8cb1bead8cf96d574eb)))
(br 57
(br 201
(ke 3 3 0x8e98a36c60ccb)
(br 185
(ke 5 7 0xbf162215612bc5c98a558e109f30618a4a9d60d2a3a4e8759920b73ac9d9823d4db)
(ke 5 7 0x1c21b623a55abe5a4b293b3145b4eb16a2d232cb91923855d)))
(ke 4 5 0x19664c9736d3b0db62c314af))))))
(br 171
(br 158
(br 97
(br 192
(ke 3 4 0x2ca2ee499c2c88ed)
(br 180
(ke 4 4 0xb29825dcbbb3216aae992102594b9)
(ke 5 8 0xb912eb096d694594ba9be3423425c8b5574790d2ac25b45dd5d30459599)))
(br 105
(ke 5 7 0xb2ad2648ae9c22ca3d4b90f565410e6fb0ec79627084a8c39c25cb0216a2ba70ada2ea2bceb)
(ke 5 8 0x1722d4608bf17732d531762e4df1c217e758a992e097126574c92bc3d45c8c92be5d8758af304b3)))
(br 157
(br 109
(ke 5 8 0x4e99130e3043acad162ad95f274df097304386af9766186ac9730e305530bf86fb26df9ab09f2ecb3)
(br 89
(ke 4 5 0x2bdab1beb38a70324af6ccbb)
(br 179
(ke 5 8 0x12a2042bc6657120422d5b37c172438952ed7d03b4df22c5d895644c3)
(ke 4 4 0xbb5a4c8ae2b8b226f8274c92ecc3))))
(br 179
(ke 4 4 0x65d8117163cb8afa644f5)
(br 155
(br 112
(ke 1 0 0xbf)
(br 122
(ke 3 2 0x17a2c454d75)
(br 92
(ke 3 3 0x2fc54cc5254eb)
(br 87
(ke 1 0 0x11d)
(br 77
(ke 3 4 0xbe98a759b664463d75)
(ke 5 8 0x63c37c6045991e18a539b61665f85d8df29c63cc113e2ecdb0d99b6598b98b32fd1d))))))
(br 154
(ke 5 8 0x1952a636c608b90db1724a8644b9b0223cbf0cfae22ca5e8b8850b02589ea3022fc62d6116167ce1)
(ke 5 8 0x1995f43025b4bf16134c17ab0ae6ba8be8698c35b4b116109d37cc35b46f48eb1626c2f4f51733acdb))))))
(br 157
(br 111
(ke 4 7 0x36c5998318359c791161660c559cc32bc36d87)
(ke 5 5 0x3246d8af1669e8324bb59d7b0c130e0c961d3d09f36ceb))
(br 158
(br 112
(ke 4 5 0x30e6f8cfb164ab3e316c3abe698c398328e5dcaf)
(ke 5 6 0x15e6496915361c508698af17b1d6609861660d34dc54d873acb9))
(ke 5 8 0x758df62cbb8c936cd32f68e8618d32e42fc699c217e34cc195e3261a936c5f97718b6057d3ad47))))))))
(br 160
(br 112
(br 156
(br 95
(br 94
(br 182
(ke 5 8 0x18331e3064799d56c59869abe59c30e6ad79166356b38c797969563)
(ke 5 6 0xb09796b46b579625a50bcb0eb2ac62fa0a16245cd7958d9f))
(br 54
(ke 5 5 0x1892f2508598b19424994a284cc8beaeeb28b991717d30caf)
(ke 4 6 0x59c52996254b282f2df952b98c48ccafa254a1)))
(br 105
(ke 5 6 0x1652f26242f56d2fab384a84a95a0a157c62d3f2f4db)
(br 99
(ke 5 6 0x14258caf86d86dabecf8bb9ee1b6cf94258c30d771772ad67)
(br 97
(ke 5 7 0xb112a15eb38b75bc5bceb0b19b66f859d732bc58d5f2842bcab)
(ke 5 7 0x5e45cd7958cb29462ac37c549be2bd6706f942588b98a917a15255946658b5)))))
(br 159
(br 178
(ke 5 7 0xdb33206d2fc31d9936d9321461c509426999936c6d37c179215932f418e9782f5632dd6f)
(br 176
(ke 5 5 0xcb2bed693b0d2a762ce6595210a64c5e434d8b69436c698b35b4bd)
(br 182
(br 105
(ke 4 3 0xda30a8e5197a2d66e567)
(ke 5 8 0x1732fc648245793162de146e4ace5e85f996126c7af2192c58568bf59c4ecaf9665cca9))
(br 188
(br 175
(ke 2 1 0x5e8a9)
(ke 5 11 0x97ac65ac36cd30b71a6ad9ea63c2b4c58a15cd991730b334c588b598e3683097a15b2c6d58ccae663ca9))
(ke 0 0 0x0)))))
(br 162
(br 182
(ke 4 4 0x674b997e17eb78bf32ca906d15a244d3)
(br 188
(br 84
(ke 5 7 0x18654ca356cb7b1e58cbf16f0bf3ac2fcdb0b314a63ae60751912b4a1156294cb)
(ke 4 5 0xda6594a368a537cce9dd284850852b599))
(ke 5 7 0xe0b226646b57331612a18e1426f9b6ad8619a61b4df12a66463ace032dc1285630c31be31c2856359ca9)))
(br 177
(br 210
(br 188
(ke 5 6 0x215ad2d4489861b46d9427a8bf6d49b6ac658d69225e8284645bd6aca9)
(ke 5 7 0xc94ec7a8b697a4796a54992152b089517a5986d9832fe508c785b9a61d634cbd15f30d8b))
(br 204
(br 84
(ke 4 7 0x6193659d7d18e634a102357d284cb)
(br 190
(ke 4 7 0x16e30d6f1c15fcc8942196bc9be2de4a967)
(ke 5 8 0x698bf594595950db1a632d932146daf28b93b61cbf98d31e624df0c392f594322b2b1a6256f)))
(br 198
(ke 4 5 0xc318e5a8a10bf19637a5095231664c95)
(br 216
(br 178
(ke 4 4 0x3226bd875bc6d322b797a37dc1)
(br 202
(ke 4 4 0x69952b98cb2fa1d52a4c9)
(ke 5 9 0x5cd6774cc5b5a16232c7a85aa766fb5a1624a8bd1c11ea32c5e9675bc3165e86db1e2ce9d8cb2a57d)))
(br 84
(ke 5 8 0x284bf32ab0b26e0afa2de32d9119f62497b560a116167d7d3129d87b96732265410e5f8a16258f)
(br 111
(ke 4 4 0xbe9b665861aca1429d9ad5f462d6d1ad6258f)
(br 183
(ke 4 4 0x594a117e368bd06d1892f58f)
(ke 5 6 0x16a284c719615e6985a8d32f45e4704d6aca2fc6d3162fc913265eada65485))))))))
(ke 5 8 0xc7977316508a95e4508b3332658548952b630caf059ada5f45858b2f42f565)))))
(br 109
(br 100
(br 141
(ke 5 8 0x54d730c390e6ccc7aeaa9a3a2d2594afb1631e09363ceb58c57cc3)
(br 177
(br 111
(ke 4 5 0x32c28c61acab887f26e57c31e518a761d3b)
(br 93
(ke 5 9 0x61d3b30e57cb28f523c57c7f07f1872be7a9735fc1422be6196d594528b68a52fa9d9734bc594bf)
(br 201
(ke 5 7 0xf531d2f4fc9787f0bca5e6390631e6982a475b1e1ea3ad2f61c14e14a51a5e63d73)
(br 210
(ke 5 6 0x8e92f28c2cceb4ec2a4518758d34758f13b30c214f5)
(ke 5 7 0x1869789d8fe31e1661fd3b0fe598c72943587f23c31e758cc94a5f90a29db7)))))
(br 142
(ke 4 5 0x1932e67256960d9f5e5a532a39217a2a5a55b55b)
(br 122
(ke 5 6 0x214306af8b998356c971b734a5184b88331c31c7f0c728c61c9756d93)
(br 157
(ke 5 6 0x32ab896d1931be28d6505494a65561655935b4b08b69462dab4861d935949b)
(ke 4 5 0xca8a3ada2a4bd32a2e650ab632a37d65))))))
(br 98
(br 157
(br 85
(ke 3 4 0x2b6398a518326d3f)
(br 75
(ke 5 8 0x19919f294664eb06fab659d45026cdf4e58712628cb28b98e6ad95f19f34ab08ad89b5a53f)
(ke 5 7 0x28cb995f4fc1be4db0e3825cd6965426d990736942eca558c5cc5cd6309b61d45)))
(br 117
(br 185
(ke 5 7 0x15b54c9ca8a5b44fd613325c5952722f56913958c63d65)
(ke 5 7 0x5155b63c2b6c7a7250827ecaab6b285f84793956cbfb1e508528cc9022643c8d359563))
(br 142
(ke 5 5 0x2e61cc5cc9f5cc4f8a159c734fc46c25cb4a7e658b987313f32d63)
(br 177
(ke 5 7 0x28c699364e58f284b984e8a317e2ec4e457d6534cc3)
(ke 5 8 0x67d390c7a361026f84da7e28c6989726c9c8c793f2ce6594217109718ecc9390cb2a4a55cd45)))))
(br 94
(br 156
(br 122
(br 178
(ke 3 3 0x5a53b6b58b61c6b563)
(ke 5 7 0x33ece9535a44fd6d5a4b68d317631c2f2d6b0eaf850869abe31656cc1861ca15e5a50895b563))
(ke 5 6 0x27e58c3dcb18b69654fca563c4bb065b4bf1532b6508142b197e529d616334cc3))
(br 159
(br 117
(ke 4 5 0x2da264adaeab1942069284832a45a4d3)
(br 157
(ke 4 4 0x1833262d255aca2a4b494223cb092e2aca3)
(br 177
(ke 3 4 0x136549423d43d4d3)
(ke 5 7 0xcead21673d4af9ea26c9767c1ea4bb162b625c4d8c7184225693d56d04d92e474a5))))
(ke 5 8 0x17f2c25ccb59693162a630c51ceb5b425e2ead7a3a549422142849787aafe1692855f2ec1a53aca92fd63)))
(br 88
(ke 5 7 0x1cc9f8b4ac625d9331c2c65a4a11566f85ad6917158cbb)
(br 84
(ke 5 6 0x11d0c34ed630b69d647461ae613658cb3afa5c53b05e4852fc58cc35cd45)
(ke 4 7 0xc9a3a30c5dae61769d8b6a7258c1e4a1))))))
(br 111
(br 118
(ke 5 6 0x8e8558a360d3f4ec32cc3032d5363c9da8a09b2a4c94ec2ce9d9960a3204598548b394257d3b30d63)
(br 100
(br 180
(ke 5 7 0x2da51a762e24ed832be8e91711d30c1835f5c15b563)
(br 186
(ke 3 3 0x59cb1a3a2e2594c3)
(ke 5 9 0x30657c10261ac60a960d71294a930c51ace5b4afac69d8c1857c8158d65060d634ed8716315f30d6f)))
(br 85
(ke 2 1 0x5c4b1)
(br 97
(br 177
(ke 4 5 0x3c95f0ad90214ab896a9d96ac195f1a62fcc5)
(ke 5 8 0x28eb797f4ecb3832d9f5b42cea395b514ba8b69655bcc517d1ea294b5))
(ke 3 4 0x2ce6995b5143d563)))))
(br 105
(br 122
(ke 5 8 0x30c5a46192a2ac1ee5bade2ed631752ceb49392f457c54d630429669e8b18c759cc9)
(ke 5 10 0x1752de51c2dea99d658cbd0a31de1465e9923dd1d28a04aa8ab78515473acc3))
(br 117
(br 100
(br 159
(ke 5 8 0x25e20c5996f0b6b1e548bf4bd630bf16e25e152204b756c4bcb7acac18b985b58328d47)
(br 177
(br 151
(br 62
(ke 5 7 0x1ea0ba2d57118710a64cbcb3262cc38c32ed650c59662dd8f)
(ke 5 7 0x136314509664298e1546185989b0c32fd6d1242047a8bd6d46d4a5))
(br 97
(ke 4 4 0x1835bd6532ca92e6bb8bb)
(ke 5 10 0x5fcb2a7a6456f2e6bb96e1af0815bcb760c35e43b1e0af67c6657f0e0afe67ca34ec54cbf)))
(ke 5 8 0x2a631ec99952fea9861d535dcb29735d460d951962f4bbaa651c2a4c30b75956f)))
(ke 5 6 0x18a0b35bc67c40aeab798a61ad2a9aea1529f8c32fc9fac62c6b797a12e28428563175314ed))
(ke 5 7 0x60c9717e10e9f84fc8128c5bc5bd6330c2b659d3f1769d821c204a359c59c519422fd45))))))
(br 105
(br 175
(br 122
(br 109
(ke 5 10 0x19a2cc5389958c6e4a113d62c2d2abb02b298909c8a7142ab8aba8e4f43256930c3345e46ad8b4e553)
(ke 5 7 0x17521d755bd3f2725e8b39862541865586196e6685a4b9169324558b196d3853d))
(br 112
(br 177
(ke 4 6 0x635654fc1b65ea725744e5531650a162d3d)
(br 197
(br 158
(ke 3 3 0x5744aaae1a1574a1)
(ke 5 8 0xc08508cd0a136d5d2de2ca11663dab4e424cb11b6508a70a111e4a8c88db2cd5705cac25753f))
(br 182
(ke 5 6 0x2ba6744785a9ad5e432d6730a2f22bab38b3a722ccbd)
(ke 5 6 0x55c5e466aba322b286ad5d0b92855d59d7919a1426d99155c12a2855b4e581))))
(br 109
(ke 5 9 0x2ba4993d17ab68b1a7216235a509571691a4508c90a72c56359423c4a96d2f4272ab947604cd)
(ke 5 9 0x1622ca648bd0ab855ad6b5922334bd4fc5d5473bd1d15d13d5b437d3930c32563))))
(br 180
(br 109
(br 162
(ke 5 7 0x66cb59531671395ccc51733345c459d812c424c54c25d1d1622e229cb11b44a99a50b1e0a1174f5)
(br 159
(br 142
(ke 5 8 0x173214ae8ab8e658c55c9b162b58ab97315d5955b19509719ade96534a2c662c2b4f755d8f)
(ke 5 7 0x668628b299aca863ccb95b63d65335632da2b619a0ad63d63594f5))
(br 158
(ke 3 3 0x5958f334334f5)
(br 169
(ke 5 6 0x37caea3a3d4df32a63c65d8b334b185e85e9ea58d39)
(ke 5 8 0x2c4cd8c7ace0f566c4d9de21c2f4334f763c9cb22c087799ac7aca9b88e96230d57)))))
(ke 5 6 0x12632455aa62720f54f56b30c4f43bd4545c30c26e5f96f54cb7))
(br 155
(br 109
(br 177
(ke 4 5 0x1654fda72fa2ae5756b0479be24d53)
(br 159
(ke 4 5 0x16116b595872ea5e4b5ab62b65ad73)
(br 156
(ke 4 4 0x58b0e5e5531535cc6055b)
(ke 5 8 0x1731be1425951d33e19f1c22d650a8ec08c78ad10a3024b8cd63d651bf1973bc25d8f1bea986f8e12c557))))
(br 112
(ke 5 7 0xabb1e4398b4fca998f2ac15e18b24d9f5754713d16354ca396e18b594b096316354d17)
(ke 5 9 0x648bf16219a474bd1627790e0509ab24d1d2f55d51c0c928eaea3a558302aea8e54cb70a997a58d17)))
(br 190
(br 163
(br 174
(ke 4 4 0x60462c6ad6738464aea17a7b8c33842851d36d57)
(br 162
(ke 5 6 0x19933e7095b070b32cfaae61825d5733e18a17155ca137cdb0df1b61812de619c21b6196708af2c567)
(br 186
(ke 3 3 0x55cc55848e8f5)
(br 183
(ke 3 4 0x2ce33eab8b12f56d)
(ke 5 9 0x67c3d5670bd19f23a30cbf17a6656d2e20bd30d6136c3844d4b89be58aae5ec3ac7a86056738533)))))
(br 173
(ke 5 6 0x302b3ad60b1654bf55dbf23a4b8df0df2c58f514db)
(br 174
(ke 5 5 0xc0a2e6044e4db3848e8b38b196745c59c7b8db5ad45)
(br 162
(br 179
(ke 5 6 0xdf45c8d0509b6588df2d6dc8314df36c3846f96231cc3)
(ke 5 7 0x1de3855745c2c4474b14749763c5c59b55cb99b61c236d6b))
(ke 5 10 0x6d86d97a0db3223acdb172b286f962c098b1ea9a89c89c85f96f385170f55acc3)))))
(br 109
(br 159
(ke 5 7 0x5b4b199a4755b2c2cd9890eb5943ad4728c2c4759922c450895384594f50851712844489533595)
(ke 5 6 0x1ea4e459c77a8a574bf0ef55c51461cef4e5530cd15b4e58f0bf0ef55d47))
(br 112
(ke 5 8 0x27e2ceae8c0956b3a8a67d6b0b3a8a167514bf2de6189c85bcb731ea2aa61812f2b38b3ac25b547)
(ke 5 6 0xa295316d2c22da64a8e28e475170a39ea285530953d56f08b17a5f84e55328a34e5ed473bcc3)))))))
(br 155
(br 109
(br 159
(br 122
(ke 4 7 0x63ad6b99835a4b195f06f9422c628c6499a25d65)
(br 102
(br 94
(ke 3 4 0x1734747596628c20d63)
(ke 5 7 0x2baab966508b496b2beb98adb06142b18c1979284c198d322b18285730a158c56d6965565))
(br 142
(ke 4 5 0x7331e60c5cd5d15d58c28c6f83056357565)
(ke 5 8 0x324508639423256537c5cca931628c284304d99735945ccab95b63ceb))))
(br 171
(br 75
(ke 5 7 0x2fe654933ac65ccd1ab32e8eaa60a524da311d11d54d73)
(br 80
(br 93
(ke 3 2 0x13e57c59563)
(br 117
(ke 4 5 0x2ca66c37d531de2a65f8a996517e2cd8f)
(ke 5 6 0xe118b54ca99ea13e8e98e2a6608a98a99be1625955f58d3b16631c669730df58cf7)))
(br 89
(ke 3 3 0x8f3567597e19257cbb)
(ke 5 7 0xb58bb3242fd5f0bb31e75ad657cbb2c66492616357d730bf32e1ab1acc70c724d53))))
(br 156
(ke 5 8 0x1811656047ab066f8759832fcc7ab61eaaf82858b1ab3ac2fc2fd8358d53)
(br 174
(br 157
(ke 5 6 0x609ab17d5ccf767c67d8719f58c30ed19530c958cdf)
(ke 5 7 0x23aa99630d59bea9b16142609872be64ac6b28c5ae608e8e1285a32e658d81))
(ke 5 7 0x5a4b28498eb14628c4db2e166c19bea985e52f13b37c4bc594df0df3029e942ad8c0837d6554cbf)))))
(br 112
(br 99
(br 89
(ke 4 5 0x27e2baa98bfaa66456558c57d57)
(ke 5 7 0x5cc17761cab54d5327e55cc08bb9815749315325eb1845d5d2a64fc45c5952f58ca3))
(br 117
(ke 5 7 0x21ccd16327e5b87930e16eb1aa60af575471534bcbf1470af1469d8c39631632fd531654bcc9)
(br 95
(ke 4 6 0x51d5d3dc9f855d812ee59857a8e5dd5d2a651963)
(ke 5 7 0x6f8af05756537ca31662ae5841ed61102574ab0aeb02192b293e2c26042a640aca574b337ccd))))
(br 102
(br 118
(ke 4 5 0xb19be9dac213eab858d3b4f42f575)
(br 100
(br 119
(ke 4 5 0x574a9aba399330bb20c2aea998315d4cc9b)
(ke 5 6 0x2762acb185f85fa8e10e9d8a9a5e4cd5328e28eae93b2dceb))
(ke 5 9 0x5b8a394615d2dc4ec5eac65b98f54c2dc2ca5d56354ca528e758df)))
(br 118
(ke 3 3 0xbd2a53b584c9)
(br 100
(br 117
(br 151
(ke 3 2 0x665652cc9364d53)
(ke 5 6 0x575752fd5d1574f57517e37d6354c409571572ccbb9662e55d4f53b13315d5d547))
(ke 3 3 0x23a28c56d3b28d63))
(ke 0 0 0x0))))))
(br 175
(br 100
(br 111
(br 159
(ke 3 2 0x2c632c594ab)
(ke 5 8 0x1b6b2ac632d3d16d51c30cb18bb6ad5d0c35a458d874ec62c9d851d6d3161692753b30c5a46453d58d57))
(br 109
(br 157
(ke 4 6 0xb33164b9863562955355c30eb2ac60fe25d3f)
(br 177
(ke 5 7 0xc71652ec2a4e118ecb8fe9f85297629ccd08f0c11526389d30c57553)
(ke 5 7 0x3569f85a53f19f55cf513d18e31667c7360c3d4b2b66316b9a7e2ed6d)))
(ke 5 7 0xbaa3a33432d630cd2365d4b198613d2c619158d3f31c4fc30c63aba8d9c217530c63aae6691b0cb4fcef)))
(br 90
(br 122
(ke 5 7 0x2726393d2cc559c22ea274df55c37d630529be9c98616258ccb)
(br 97
(br 177
(ke 4 5 0x3066f8a5335b306faca9e93b)
(ke 5 9 0x952f227a6395d2de2da9e9354f56751ccb1422e29d95b6ac55c9d37c55d1b))
(ke 4 7 0xc70b09022fd5727a4fc4bc9eac663966708cb)))
(br 112
(br 89
(ke 4 7 0x4e4bcac64f4ae89caee604a1)
(ke 5 6 0x1426fababb9871426f986ab8508beaf21429eac630216d2a4ae9868d82849318515d28424d7958d3f))
(br 109
(ke 4 5 0x28ea3aea1da4eaae58c2f51b)
(ke 5 8 0x2721165d4c327e668284cb58c5b427e66a3a7782e4659525c55713d58cc305294730ccd147474df)))))
(br 100
(br 180
(br 157
(br 117
(br 171
(ke 5 8 0x18625d7f346c399d2fe9e98f0db186ad8ad8bb33433591)
(br 169
(ke 2 2 0x35eb1987)
(ke 5 9 0x2846299b60cc3ab62cc585730cdab65cc5cd7713d1b633587574c192f2fe63c33ee0b0ead9771865cd63)))
(br 109
(br 159
(br 88
(ke 4 6 0x4fae63f8a32a426c971be33a5c4cd)
(ke 5 8 0x2bab9856d734744b87307356d1d60c63d630d0ab6654c789f28c2b6c19915945cd2f))
(ke 5 7 0x8e8cd61c2ecb99872a62a66fac63bc8306f37c4f86f89f61c62c27d932a64b84b95363d57))
(br 122
(ke 0 0 0x0)
(br 111
(br 177
(ke 3 5 0x56ccb15261c5d8c3)
(br 169
(ke 0 0 0x0)
(ke 5 8 0x4fc5c4bf98360d6d5744e8bb06f152adace61819b2ca40b06ad860dab0c596d60d3f33e23a33587574a3)))
(ke 1 0 0xbb)))))
(br 169
(ke 0 0 0x0)
(br 171
(ke 5 7 0x7796f66c5faee618df4f423a5cd3f0d9a7e2d6b99ea0df63d6316b30cdb)
(br 173
(ke 5 8 0x1d609312f0b7595833ad3f0b68519d61fc4bae68e851863ae67aa7e27a4bc28d8f58cdb)
(ke 4 7 0xdb16b474475834fcb6866aeeae963)))))
(br 117
(br 109
(ke 4 7 0x18f276b0aca4ecabab6574a98598bf4d42fd47)
(ke 5 6 0x9f8abaa633a9d84f9955d46756d2fcc1a8e09f574a9828cb74fc35ab097551ccd))
(br 109
(ke 5 7 0x1864d5572ba57439a3a18ab68ae870ac2c5a7e1a51615b46656504f91d28d5d4fd3b03f95d4ed63)
(br 119
(ke 2 2 0x28e66953)
(br 102
(ke 3 3 0x25e55d4715d4ecc3)
(ke 5 8 0x13f27658c1964287f2365f95228e4fca328e658b95749f861a8e5192f17e578ab93f31ce1))))))
(br 109
(br 97
(ke 4 4 0xb597327449a722c6ab8bd)
(br 94
(ke 4 4 0x136b98b33ad3f0c72a49c9533ad63)
(br 98
(ke 5 6 0x13f654b19423ad651572ccb1860c73162b9a3a04b926c78cf8eb5cd45)
(ke 5 5 0x34843ac660c734743ac284cb07324d4515712a3ac9b))))
(ke 4 3 0x5b8eb13f2f45b99a5157d37cc3))))))))
(br 141
(br 160
(br 156
(br 112
(br 123
(ke 3 2 0xb18a158cbd)
(br 109
(ke 4 5 0x2da5942846f85f4a131d632c6638a115234d5f)
(br 193
(ke 4 5 0x6f8a315e32c5b4bf0bf0bd2dceb)
(ke 5 8 0x851632f41655b4beac631e5e96a2be19e62ada5e4beac630c58c19eb996a12630d5f2c59f))))
(br 117
(ke 5 7 0x628bd60cbb8ff16e14a54c17a3158f58cdb0a318f36ced)
(ke 5 10 0x18a17e196689862c46d97d5945b58f58cc537c2a6a29a62f47b8ef18318636c32cab0c72f4ed)))
(br 162
(br 185
(br 109
(ke 5 7 0x66d8736e724cbad61c934c7b89763c24c2a4d30ef0e16dd8732e5fd530bb0f763d63)
(ke 5 9 0xb5384698674bcaa60b5152708eb58d911425e4549c25b4628645533bcbf0ed5d45acf7))
(br 101
(ke 5 9 0x1971d6b69b35d4df63cbbaa65c41b6a9ad20549423158f2f2b182f25f8d367d5b)
(br 199
(br 87
(ke 4 7 0x1626f8eb17e3dd6315b34c5d593)
(ke 5 8 0x37cdf1a665d752e21b63dd6b19f56c2ea629970df385630b197e2b6698ba98a29a1d6b496336ca9))
(ke 2 1 0x2fd5b))))
(br 180
(br 78
(br 117
(ke 5 6 0xd33245bcbb98627a31ec18c52dc0e662952b98499a26d8bb8c317554c62cb696336cbd)
(ke 5 9 0x7f9b663c2ccff0ad996b18548c530c5b59d37c37cd30d13dc3dcd5))
(br 90
(ke 5 9 0x6297d314b69be2de324bd1a21923acd30b1b1e6a85c96d3e42dcf7)
(br 117
(ke 5 7 0x18634cbd08e94d5cc58c60d3f2f4db0c79b66297709318ac1a3a654c9)
(ke 5 8 0xc91a20af37cc50ce94219256ae61cc7f8bb996628af3bc36c3168e9a65e80fa2e4bd58cf7))))
(br 90
(ke 5 9 0xc918a19221cc537c2dcbd32c54ccf0bd3445b42f51d34c57c7f96d3e458cf7)
(br 177
(ke 5 6 0x2e61fe36ced1be3ac5bae6d986db1217eb69d615e19e488cb37d8f)
(br 169
(ke 5 7 0x17a3b46188e98e142674529de8e86986297a2fd6d3ac3ad77)
(ke 5 8 0xeb2de5dc69b663145e88e96d34d8f17732c3ad730b69fe1da34c638df474bbabe1fe4756b)))))))
(br 105
(br 180
(br 122
(br 109
(br 156
(ke 4 5 0x15959ca995f15a2be54cbd)
(br 84
(ke 5 7 0x31e1f29f861ace1cd1d1f230d5728a167322a6aa632254d5f)
(ke 5 6 0x9f9670df54cb91aa31cd557c55d8f4fc3554518554c9d)))
(br 169
(ke 5 7 0x2be5b4c88c963ca319128a4a86e56d14530ccaace28a4e559)
(ke 5 8 0x27e2cabaa7e4995929a4fca295f29a13aac96eb58b794d2b22ceaf98f2ac152ab89c95957cc3)))
(br 117
(ke 5 9 0x63d5919b2ca157474ae8bd23ab9b365953f0a698a29a4e8bd54cdb1531915bcc3)
(br 119
(br 142
(ke 5 9 0x1b31922ac6d9591b62a55712621c5593aafb022a46449b15e10ecfad6a68c8aa611e9e83158f18f5ad45)
(ke 3 3 0x45c509aa2bd45))
(br 111
(ke 5 7 0xc9514b395626ccf0db54ca111d0d51965cab22b236cc30c30c5475650aca2e30caf)
(ke 5 6 0xbf5ccb698f15730c33e5ca9ab584eaa618a0e6594b94fd1d)))))
(br 175
(br 156
(br 197
(ke 4 4 0x36c5c8b75ed591862da564f5)
(ke 5 7 0x16d3025b99a36c30d673842dab38cd16d36cf5191336244244c30f531d59))
(br 159
(ke 5 6 0x2ca3543246fa3a6058121c5b99ab398b3025599a36d5d38436cb29810cd634f5)
(br 169
(ke 0 0 0x0)
(br 166
(br 198
(ke 4 6 0xef36c558b762cc0895284e10db3d4cd)
(br 84
(ke 4 5 0x30267cb16444ab02708f5)
(br 78
(ke 3 2 0xac9b63e581)
(br 192
(ke 5 9 0xe10e10ef33c142cf96536c618679de5088f1b6142142479c25e870aba08f19133c2aca13846d8f5254cd)
(ke 3 2 0x2448eae667559)))))
(ke 5 6 0x19a19d5642ce70b16ae861942142669be2b2ac97ab695d334e160418619d6cd6d5d4f5)))))
(br 185
(br 162
(br 109
(br 179
(ke 2 1 0x63ce1)
(br 159
(ke 4 4 0xcc97117157466ccfa9a0b924d8f)
(ke 5 8 0x64470aae366bcaa6316ab9de65c384cf033de754cc98d2a9ac78b58cf09363d9f)))
(ke 5 7 0xb35642bd8f38433cccace67ce11f21f21726a9eab58678bf6cc63c873843546784b90e77863ce13ad53))
(br 169
(ke 3 4 0x31a63d591d69c96f)
(br 103
(ke 3 3 0x385570e157456d39)
(ke 5 7 0x2ce5b8604559c266ad6a689f82f58165c5d87594e9f99a1d6cd9651c29faba6d8708c796736d39))))
(br 156
(ke 4 4 0x19eac8bd16a70ace0e15158f)
(br 162
(br 122
(ke 5 6 0x618a90b51869e95270a8e08d59c59d9f0549869ead60f2274db)
(br 112
(ke 5 6 0x5742a55b63cd295d2b60c355d672d4378deab8af1571426189b2a4ad)
(ke 5 8 0x2dacf96b2ce63c18a618cb15e6f8ab8cf3bc30c336c794736ceb0b3b1e3acb5)))
(br 166
(ke 2 1 0x618e1)
(br 90
(ke 4 4 0x28e7a8c94f51d5d44755d)
(ke 5 7 0x7585d461aae5482fceb0df564b09d65b459ce11ea5486183ad5736c30cdf30547))))))))
(br 175
(br 100
(br 163
(ke 3 4 0x19a60cdf574608b5)
(br 180
(ke 4 4 0x659be2a43666fa7e0db2a4f5)
(ke 5 8 0x1fe4743068e98b059aae3bc5d82cccd5cce12c663a9a1832b258d4d37d5d)))
(br 90
(br 112
(ke 5 12 0x50966b69865e85eb4a17ac498d1735846ccadaca5f539173574ab8d695d54c2f547)
(br 111
(br 163
(ke 3 4 0x60d6d2ba658f5)
(ke 5 12 0x6a832d6d19a1652ac43840acab69fe6ccc5a7e0ff4fcf560c152658438cd3d4c32c631e29553))
(ke 0 0 0x0)))
(br 156
(ke 5 9 0x19a5b4cd17b5643359f15233e639c20e160cff16d0df564c30df19a38563)
(br 159
(ke 3 2 0x334cd2cce1)
(br 111
(ke 5 6 0x1c2ae8ba84daba658b18c30b498a50986c085295d0528a930d813354d)
(ke 5 9 0xce8cfb02186ab99a0b9ac677b56598259862e41426199ec099a2c62f21deb99633355d0db2ed4d))))))
(br 100
(br 186
(ke 5 7 0x16b0ef1b6b2a7e1833aca91be3bd3d11d16123a759654fd69)
(br 174
(br 190
(ke 3 3 0x14d3ac778e1)
(br 185
(br 159
(ke 4 5 0x62cef2ce3166d9fe5ac3bd83)
(ke 5 10 0xc18ef0eb5643aca918338461c30ebcb1656438577675cf18369475877b2e1c23ad7b3354d))
(ke 5 6 0xb39831866f8eb306c582ae9e9d659d770c193317f30a4e9de5ed59)))
(br 180
(br 166
(br 84
(br 122
(ke 4 6 0x2a660ceb3fc9f8c19de30e4f8cbb1e6d97b)
(ke 5 9 0xdb3fd950c50fa306a99773ac60c63cdf1b663cbb8c367c6753d18760c674953ad1d))
(ke 5 6 0x8e85d9fec7b1eb984ab060e6bb8a995709f61c973ac196b3855b1e344df))
(ke 5 12 0x7a8474a930630d5b16f564eb1aa36c15e4787d3bc7aa7a0db4fc77aae4cc2f553))
(ke 1 0 0x183))))
(br 117
(ke 5 7 0xc33fc2cd3918f534ff2f42de61aa62dc1a22849d0a12e655cc5062aa6186508b32f4db)
(br 119
(ke 5 7 0x275792445ea3a1aa18e8e94210e6288b95e2d65bcff)
(br 123
(ke 3 4 0x8e96328ab58cf)
(ke 5 10 0x588a98b717613a1865a9be7c8df27e514a9a3a2bc514ff1531b66184399e62851445caf37cd5))))))))
(br 123
(br 155
(br 174
(br 157
(br 121
(ke 4 5 0x5acb997e33c33c5f9a216b384cd)
(br 177
(ke 3 5 0x28c678d117a35467cdb)
(br 209
(br 185
(ke 4 4 0x36cbd2ecef0d52fc674cf)
(ke 5 6 0xd528ce132eb89b6ab8bd1527798936c2d4e128d8b1af2aeb582d4bf17a3557b))
(ke 5 6 0x5586f8ab99e519c216b24cd51de4f8bd0bf0db73ce106d9de6a8db9cf33d73))))
(br 121
(ke 5 7 0x5ac499472d581384384cd0bf96b604604384b2ad6669420eb6041c2bc99d67c33d8b0e156573)
(br 163
(br 87
(ke 3 3 0xbd64cce9c2678d5)
(br 192
(ke 5 6 0xa12fc5f8a9384bd0e11d61d65c9b61461c25a99e0ab5eccd)
(ke 5 6 0x2de5fce11b6c586db3e33436c5f83f96675834aac99a3ad9d)))
(br 181
(br 177
(ke 2 1 0x638cf)
(br 112
(ke 5 6 0x55cac8d197e5097d6042ac2a55762c13e62cb31812acb5)
(ke 5 6 0x1732bcd5062d73354c5a7e68cb99b68e8474b29b62ae6ab1617a33d8134ccd)))
(br 103
(ke 4 5 0xc99c2ab9cf62c62d1d5cc1c2335575659b)
(ke 5 7 0x1d6778e11d6142cf9a31c23ada319a2cd5766c594c499f16563563))))))
(br 156
(br 121
(ke 4 4 0x173564674a15cce1564cd)
(br 193
(ke 3 4 0x172584ac946334e1)
(br 172
(ke 5 9 0x28c326334ef63c0b366d572de19a162ceae6708594be9a617a304a119a778c79a6b98b9afe58cdb)
(ke 5 7 0x1b62fa0ef594db2fa598f51b61ea1c2c585e9d669b1eab963))))
(br 171
(br 157
(ke 5 7 0xbb28ca164c6f9822d231a6d9522d437c1469a8ef36c70b022c636ccd)
(br 109
(br 80
(br 199
(ke 5 7 0x4e8b49523343048733eb497a2c4cd09d0c5a3a60b020bd23c678ef5a51d2a4d3)
(ke 5 6 0xc09351de33cd309b3bccd08709b3bc9d05999acd88e8e131a9f8ef5aca9))
(br 199
(ke 5 11 0x19d31a584b897d34a5d51d1625485685e8b12a4304850f92758105949b2f43468e90e11e29cd50a72c4cd)
(ke 4 4 0x21c334cf1a3335af23c26cef)))
(br 103
(br 205
(ke 3 2 0x5cd81334e1)
(br 199
(ke 5 8 0x11e24c1ac8717a2c46cc83316668a926cd302b4b5604b3)
(ke 5 9 0x588c10b51367a9ea2c45689b172c5823cf558c334e134c334b3)))
(ke 3 4 0x61ccd384688d5))))
(br 177
(ke 3 4 0x54a824ec67959)
(br 180
(ke 5 9 0x3d42e44d9b61a65497a17a668eb06d9527a9614fc35559)
(ke 5 7 0x6047999a14d5349f335813856b1a669b1a5ecd2ad616b0e136d815853f05eb025d559))))))
(br 160
(br 156
(br 177
(br 94
(ke 5 9 0xe15b43f9af18f5cc63c26c9761c6244b9871bcdb0be8b70b763ca31d65f8cf08f2ce33cd3)
(ke 4 6 0x284e10d14eca50a533c6dada0a136c9d))
(ke 5 7 0x1612da5289d03acbf5dcbd0d316d0b934cd10ce94a468cfadaa29c22f567))
(br 162
(br 90
(ke 5 7 0x678bb634b69aa1665acd309db1a5b4b99c2b181be5cd7d38417e67b1eb18709e6b68d996334d67)
(br 177
(ke 5 7 0x63cd52d633c6d86a8791624b9b6344b70df2e4588d536c5e56b34c4ec5ccb59a61a6bc848885284e1)
(br 179
(ke 5 7 0xf31e628c852de70836db30b690a7096e0b925c65d733541eacf86f99f2e4d3)
(ke 5 8 0x5b434d87069ad6bc8bfad236ebb897354b68d10bb34c70ae6a696f))))
(br 90
(ke 4 6 0x1892dab085c97626cd51a638563)
(br 180
(br 78
(ke 5 8 0x1a52f51d32a2e44ed6d1d61894ec60cc49b65ac1726d8d51bec7ac61b62dcf5)
(ke 4 6 0xb9a3a34c9d97a0b717312e6d97ab18d1))
(ke 4 5 0x2e6142c7ac617a34cdb58cb9036d632f4eb)))))
(br 105
(br 180
(br 121
(ke 5 5 0x334a6aba19a9c8b5474a15ad6533463d6d4fc4fcc796b16732d45)
(br 181
(br 162
(ke 5 10 0xb999e35433cb118b2ac5bb1e6685b9872ec3e5810b99b63555d06a9963d56f)
(br 159
(br 122
(ke 4 5 0x438a90a97046049d0d56942a4b7)
(ke 5 8 0xd519a594c49b605eb16a69422c4548b12ba5099a10e26c6697a57458b16614b99826d8b995d2dd1d))
(ke 5 7 0x3bc58c6a99a7a99e3e5570a918f334704cf062d874755d5342dd33)))
(br 109
(br 199
(br 171
(br 156
(ke 3 3 0x2b4cd5947c8b1)
(ke 5 8 0x54972568c088e8df3043e42b49310e5ea3a2c4a94fc0d521d3f1626685e85e99a136588498bd2a54d))
(ke 5 8 0x1ea334b08b3a8a4e5732f46a8b125d450bd4e4514cd1452caac8a28b295a9e8c594553563))
(ke 5 7 0x11d5cd5d2b25343349fa8a61d95316604eb1be3354d0758f54fca905e99a574474a94f4564668eb4e557))
(br 162
(ke 4 4 0xcd3d49cac619ab9b1e19b2856f)
(ke 5 8 0xaea72cdade58d59058ca963c66c63c8d3342ca6685e9ea9caae05e936c78b155cb99633354d)))))
(br 185
(br 163
(br 162
(br 183
(ke 4 4 0x1a521dad565a52dac58eb)
(br 102
(ke 5 8 0x11a3b8b70d521c588ab8c8b4a46a7e17ec78ef0a115721ccf)
(ke 5 6 0x1d6c08b14fc6789762ccf16a2748e8d56946cc68cd9a7e3bc29a9f8bf69473)))
(ke 5 7 0x67aae11d16aab862ccf334644335610cd5b45b4b54fd8104991d62ccf1828e8cd36c588f955d75))
(br 162
(br 109
(ke 5 7 0x852b47a8a11a4588ab334cf1de59c598a12e42ccb38a166c25c66b1e15a1724e8c08a1162664cd6553f)
(br 121
(ke 5 8 0xb597e5f46699ed9ace2cec786685bace5e53f0cf62c5656f)
(br 91
(ke 4 4 0x18b2d62ba9f96f0b918b5bd8f33d67)
(br 85
(ke 3 3 0x1a51de33cb78cd62d8f)
(br 80
(ke 4 7 0x674b396f3160d23356b15715d2deac90e63c4e563)
(ke 5 6 0x564be824cad5acc890a6942c53919ac782ae43b365acb3))))))
(br 171
(ke 4 4 0x5353f3347a8aea9a678b6833d5d5356b)
(br 156
(ke 4 4 0x19a31e5e8c79ea334cf5645655d)
(br 159
(ke 5 8 0x11d1ea0ab2da6695d384ca99a19a5c82e4cd2f46954d1a55741c2cd9426d8585790cfaf2ae9670e1284f3)
(ke 2 2 0x2ce33d5d))))))
(br 162
(br 122
(ke 3 2 0x28e46aae59ccf)
(br 171
(ke 5 7 0x3449d0f90df474589826d88e88d1624d98216a5c99e0f216251c66c932d4e1)
(ke 5 7 0x8e8f92849d06094256b1e2c632c51d5d2d42ce2849d1472ce608385672d581)))
(br 156
(ke 4 4 0x6d9c2ab85689d56455ceb)
(br 171
(br 163
(ke 5 8 0x3842f270aba2c40cf62d5d15d2c28e88e8f55d4a90e08ad704b6a3a3acdb1f22c4c1)
(ke 4 7 0x5eb023853d2d46084d42b44aa3a609b63165ad5d))
(ke 4 9 0xe11d616a2f581384ac85a8cb4755d51cb7963))))))
(br 106
(br 91
(ke 5 8 0x5ccbfa8ad28e65bc28a4756b1455dc30e4da76ae8458b399666963)
(br 119
(ke 3 3 0x6b2acab2b224ca1)
(br 77
(ke 5 6 0xab4ccc792e574f32c61e63cd5724d5d23c58c6b5b457589)
(ke 5 5 0x58c9d87995e5dd450f34ec4ed595b458c58d591595b4cd))))
(br 111
(ke 0 0 0x0)
(ke 5 9 0x5e85e942204bd96d3cc2345dc58d1d2dd3b17a669d61671962d42da9d99a2da499e62f4d10ef136334cf))))))
(br 153
(br 105
(br 115
(br 172
(br 199
(br 156
(ke 5 5 0x85314c52bc8d13730a4e8358ef2d235835ae65797a2ce2bcad)
(br 96
(ke 1 0 0xeb)
(ke 5 10 0x2e6428c292e1912159d2b5992ea67cbd84695e4b89d17d0855cda55145a40af13a62a8a3857d0972f581)))
(br 119
(ke 4 6 0x18651c5755319f5749c98615d30d8b15eab97b)
(br 87
(ke 4 6 0x5ea72b389caaed98d9b3e17b5f46957311a57547)
(ke 5 9 0x166224bd9723846888762c618618cd8c599151d9f2b62fabd91e3166cc61823d4567d67))))
(br 179
(br 162
(br 74
(ke 4 7 0x2fa16a162cfafa4e85a9692fa56b022ec5f55d)
(br 67
(ke 4 4 0xd99bebe8970df67d8f0cf9266ccaf)
(ke 5 5 0x33e6658f5c53f0fe559bed98be8df30cb11722fa628be9a22ccaf)))
(ke 5 7 0xa988716aa998f5a431eb6a727a84e4f528e5785f55d17d30eb682d56d4e4e1))
(br 186
(ke 5 7 0x56ca996d0ada8a5799b2e656d9f27e2ae3d4a28a9adac790e3023d46055d15351495)
(ke 4 6 0x1a2b6a9a5a456cb919f28a37cc30c8a8a2d4e1))))
(br 121
(br 155
(br 122
(ke 5 6 0x1535a56b2de604cd2ea16b0cd2b4ef05599ac78a38d55bd59)
(ke 5 7 0xba99a1c2272ac8b49715a4baab2574cd28415a70851ca133427467c77861ade63ccd56581))
(br 190
(br 156
(ke 3 3 0x9d2ba57959)
(br 162
(br 87
(ke 5 8 0xb791a628ad13a0c52544696a1c2314a9016ac093a2a40f2c096f315673e42a451cb512e274b1)
(ke 5 6 0x61caca8e7a87ab1e32c32c30cf559c2c47c8ac9673d56f))
(ke 4 6 0x2bd612da5aa8e1c2ae959)))
(br 172
(ke 5 7 0x17e32a438b11aa54d9d2d6b785799b04a99a25cd509d1953342756d54d8f)
(br 162
(ke 5 6 0x1aa1965b89315ab386a95e2a6ba8b88b73358f0354af3356b)
(br 179
(ke 3 4 0x11a578c5aa64fcf5)
(ke 5 8 0xa98c896d4fc2f20f55b59154d6f16b05a9ea5b4ce995644cd54c5b55b63c3165b55316d4fd75))))))
(br 163
(br 155
(ke 5 7 0x5858105cc3058b30d81197334c31532f43bcb15d5590b79815655d)
(br 185
(br 117
(ke 4 5 0x19a708c966c2d460ac2ba8b7ab2334c3)
(br 122
(ke 4 4 0x2ea38585355593e46a8c359d45)
(ke 5 6 0x28a10a5795a2da5a9c22b215e5e962c08ef334514514a928ab38bf1615bccd17516f1b9335593bcc3)))
(br 162
(ke 5 7 0x17b314ef0c537d810af31e2b4e10ba98659c549ea0af1eab38589be5bcf9)
(ke 5 7 0x56456475b0260862d6115e708df6047a96a1d60b5385810ab98609b30c9d5655d))))
(br 91
(ke 5 6 0x19217a5f9370bd5bd530ae962354cd1735156b0bf54ce1)
(br 169
(br 195
(ke 4 6 0x16713662c58c9309b3bc758e1)
(br 180
(br 122
(br 97
(ke 4 6 0x3169cab25d46bc3356f1c36fd910a937c37d67)
(ke 5 8 0xa92f42da5eade3122b454b1237c37cad63c3345649b5bcab16f15a1de439922723bc93))
(br 117
(ke 4 6 0x2fc66aae65cc3064ab2b7819a438ef3258f)
(ke 5 6 0x1111592ac334d51632b2648564bd021cd563d453bc4444e55919a645573bcc3)))
(ke 4 5 0xc699a2b2ae8acb1e2f58b31e3ac1be618c93d575)))
(br 181
(br 97
(br 119
(ke 4 6 0xa699a5b46693ac09bf335690c734eaea6eac945)
(ke 5 7 0x2d4564ab85d9eaa2ace2d26695e2ea1c2ac9455bc55c668beace5bcbf))
(ke 5 6 0x2de9f99a59ce11591593858f162334e13122b26a95e13f59cf9))
(ke 0 0 0x0)))))))
(br 117
(br 115
(br 172
(br 96
(ke 5 7 0x1692ba4e85997a2dd7d32e272b68b88d15a42355d073254c517731e32535)
(br 162
(ke 5 8 0x2bc57aeed2ae656cc58c9aee3c9690af5cc4eb1e0811e4b98951771395ccaf65cc5)
(br 156
(ke 5 7 0xbd1c22dc4787096611e5c8a10af2ea15eb98b985cd992347917517a17a5795d5a45cc1e5775f4c5)
(br 78
(ke 5 11 0x16ed2a6e12abe8649b35dcc998f31637aa98c7ab634ab98cb31436656d8f5b569)
(ke 4 4 0xabae65a5990a15d4314af)))))
(br 95
(br 98
(br 180
(ke 4 6 0xa2aee29ac08c9344ae8bd1022d56d)
(ke 5 8 0x56c9c8b9a8a55c1a55dd5717d5148d18911a6b5ab2eabb84699f5f45dd83574ca953))
(br 112
(ke 4 5 0xbb939302bc9455e4a2895574254575452ccb5)
(br 91
(ke 2 2 0x2da648bd)
(br 154
(ke 5 5 0x9d2bcae97aab9732a66095d51cbe91eab9532d454d87)
(br 188
(ke 3 4 0xc11fc6095d32437cb5)
(ke 5 9 0x17a30467c9d3445c8af1822d48f0d11da1825a8bd1925982e613abb9a2ce8ceb0e2f47f))))))
(br 74
(ke 5 10 0xc519518ab482d4a393f2d55d2a65a4654bea8a628ae85a98a1812d45786093eab95b18f54d355d4574e1)
(ke 5 7 0x6093aab8ab8d12d45e9534d456c6cccaaae2d25ccc1a7e54cc5))))
(br 155
(br 102
(br 187
(ke 5 7 0xbd3fc3fc648fe5e96e23c7a85b8bd2fc2b2574e118614a1fe708ba8c73cc5bcc3314a1)
(br 169
(ke 4 5 0xbc98d159575972b2192c7ad25c432575)
(br 121
(ke 3 5 0x29a564ae942302618b7)
(br 199
(ke 3 3 0x2dcb48b4ab619b5d547)
(br 97
(ke 4 5 0xa3a8ea3ae6778164a1314708b7)
(ke 5 7 0x8d16e29c508ac8a12357314d2b25e9fe2b2574c08a3853ae617aae95b3fd9b))))))
(br 172
(br 112
(ke 4 6 0x33a5cc142ccb3abb861ae69c8ae8ae8bd28581)
(ke 5 5 0x51c7f969314c5186469a2535772f5691972aeae992173304b7))
(br 95
(ke 5 6 0x58cbd5dcca981314648b18af0a115e9c84e5792fa12a2855d2d4e1)
(ke 4 5 0xa39e6cdaaea390e619771476243bd53))))
(br 100
(br 186
(ke 5 8 0xc797ab09da1de6695918b5b54719b31eb6aa65dc2da3bd532f5691832d2c38152cd97755d7d)
(br 180
(br 169
(ke 5 6 0xdf0ca99ac89591832b209d335953bc12e2f5792fd910ab93aac862d593056d)
(br 172
(ke 3 3 0x274c793a31577)
(ke 5 7 0x13a61c62862c9d25583534186b996319113ab68a12fcc3aee0ff66c62c62ccda9a58d834fccd)))
(ke 4 6 0x33583534ff18656460cac8c15dd5d)))
(br 91
(ke 4 7 0x3caee888bb97a19661859aa6668c5)
(br 121
(ke 3 3 0x4699ab68c5)
(ke 5 6 0x19ace8b35b56f2b258cc1ada4098a2da5e8b69593357730c3345b43bccd2f42a466986314ff))))))
(br 99
(br 102
(br 155
(br 121
(ke 4 4 0xac94d2b2779ea30c509c25dd81)
(ke 5 7 0x27cbb8bb9590af302578acababb9c2558b18534e15dc2bc5b8509deac98616318acb8e11de2dd53))
(ke 5 5 0x27e564b39753ccc527c6a96d1366f9920f33245ccc33bd69))
(ke 4 7 0x169324ba9625a44dca3284c307aa6e558ff))
(br 102
(br 155
(br 119
(br 172
(br 97
(br 192
(ke 4 7 0x3cca11a4528bd6f460975)
(ke 5 7 0x18b5746f55734a1923d4f52ae5ccdc9422f575191674ab8af2eac58b5ae660d69))
(ke 5 8 0x1fe5895313e2c2b58ba9627f9832ec28cb7136181284f3))
(br 169
(ke 2 1 0x3d4c3)
(br 171
(ke 2 1 0x5d4c3)
(ke 5 8 0x2ba3020c32bd5d51c1ea15ee0986c0ad62d630c51ae62e65acc0aba0a313e7f8b996b3062bcc35a54d))))
(br 121
(ke 5 7 0xba986b498a384234c5584d28d15d5592d25b8f50c50b59392ba564bf384a1)
(br 111
(br 97
(ke 5 8 0x2ea1eca10a158c58c9b15e3022ea07951caf56460ca9ac662860d4d28ebd8e1)
(ke 5 8 0xc093e60d612c657422254ae26b4cdaf62c6468285812ba709667f856ca928e1472bce12ac38553))
(br 122
(ke 2 2 0x1362a4c3)
(br 106
(ke 2 1 0x5ace1)
(br 112
(ke 5 7 0x1590655772bcc3051ca12bca315e5196330c4fc9f2fc61c61956c08578a30ac9473025acaf30d5d)
(ke 4 5 0x5ecb09525088f314c30bd16f30cb705e96e5ecbb)))))))
(br 100
(br 186
(ke 3 3 0x30c6f8f55cd5730cef)
(ke 5 8 0x4fcb59763845e5770c78ab98632a0a94456d54cdf316b98c32b255c13eabaa67782bcef3cd69))
(br 111
(ke 4 5 0x40a2255859cb69025655754cc3)
(ke 5 7 0x2da1866293a3545794d6fcbca8ab5855d6d66c6a855c62adaa98ab87995731e508c5564ef))))
(br 155
(br 172
(br 96
(ke 3 3 0x57b3a604c3)
(br 156
(ke 4 4 0xce9c2315531fe65d572b660ce7)
(ke 5 7 0x204648d50b339c4f854cc33bc39c1a4c30af3846a8ab8e72d22346a986ce8ab2755d)))
(ke 5 8 0x7ab063067f95b2ae9c8c69822fa3fd692c454c16128d472b67faea1971ad2c5530b13fd63073947604bf))
(br 190
(br 115
(br 171
(ke 4 5 0xb3a72304af6649d16d305591ea0af4e4e1)
(br 173
(ke 3 3 0xd9b1e3058f2ac2c4c3)
(br 179
(ke 5 5 0x60986c08c51c29cab22b2ae98a5d4c1234b52bc5b49d2d4af274ba8c12c545)
(ke 3 4 0x175304cc9755645655d))))
(ke 2 2 0x14d60cc3))
(br 200
(br 100
(ke 4 5 0x534578a95b4a695930d69)
(br 115
(br 112
(ke 4 3 0x2bcbf5b4af2bcbf59d45)
(ke 5 8 0x558ab8b109d34411aab9532d4f51530c7ace4e93f3448d5145644695e1622d415a2d5674d4c3))
(ke 0 0 0x0)))
(br 115
(br 98
(ke 5 5 0x59cc333a55cc35643fcc32b2b39572ec2bc2ceac9863fcb3)
(ke 5 7 0xab1662bc62d575656d196a295660c6186185c8c362d530b12ac5f8af345b35b567))
(ke 5 9 0x1560c555cc309d152b38abaea13aac986648f554c534ff)))))))))
(br 156
(br 117
(br 155
(br 169
(br 119
(ke 4 7 0x6284bb566997a6d8499860f25b8c1)
(br 111
(ke 4 5 0x36d8915765c594e12b2629971822d4e7)
(br 203
(ke 4 5 0x2febf95d3155932216e5fccd)
(ke 5 7 0x2dd63384334bb91e628669a65d58f17f624159664e131239ebb8ab9ab58cbf))))
(br 115
(br 172
(br 105
(ke 1 0 0xbd)
(ke 5 8 0xe117f15b66433acfaee5f4bf2fe6757319717aba8b984696660831e49b2617d63c5eae60da235b32bcc5))
(br 174
(ke 3 4 0x13d17e2f4628db)
(ke 5 9 0x2cc6153d1b6c0979050b123157556c56d7b0bd17556d731750798c32fd5b5dc4f46057d0d363d57)))
(br 121
(br 173
(ke 5 8 0xc536c6187697e18a698d115d2d45cc63c5d4c3284529976043158f2eab28b2af235617e5096f5dccd)
(ke 4 5 0x24c5dd5d34a284bf284cb8d35bc65c3856f5dd59))
(br 127
(ke 5 6 0x68b3e66aee0cd5dd5d181366c592a70acab197b6745a8cd17a0bd2fd7905499a19a2fce12855b)
(br 109
(br 205
(ke 4 5 0xb9ab277abac4aea2ba9f8d997355c3bcc1)
(ke 5 7 0x604c3564ae8305635941792858930aad8778ac97eb986055b0c0ab6b28b2ae62e6ac8d18d355d8f))
(ke 5 9 0x5641e4bf3841eacfab25d46085658158d6f0c10cd284ef0b78a158cbf0ad99f0b78da2f559384af30d77))))))
(br 160
(br 109
(br 199
(br 118
(ke 5 5 0x5d4b098ad297e314976256305f84b98ab1ada3125e42fcc516d25d5b)
(ke 5 7 0x366b18688ad9721e4408da126548853156d051ac627e58c54c62d6334c8515b27e34c1a5752a4bd))
(br 94
(ke 5 7 0x5b58309760da51a51832fd3f58c69817ec1ac6ba85ccc1a7e58d9f)
(br 191
(ke 5 8 0x2cc2153b2a4bf3b410a548be96d39cc502e97d31428a6296d3b4970ed16313b2fcb9ada528a1)
(ke 4 7 0x16333ead9633161cec18739da2956d))))
(br 95
(br 118
(ke 5 5 0x6246d0e717a6286d5e4d28408469a2b690a17a54cb18b1870ac218358d6d4eca9)
(br 94
(ke 4 7 0x61ab64fcc7ab69d8adaee2b6b795318f2fa2dd63)
(ke 5 8 0x27652852a762bce11ce3682ca2bdc12f2ad96ab68618ad8c519d294e108508556c2959d3448d)))
(ke 5 8 0x1da2f462861ac616f2f5531a61865498a3b47087085a89730cbd0bf8c31e64b8598c52f4d10bd34ca3)))
(br 115
(br 185
(br 109
(ke 5 6 0x7686997a17a1da599822845f46d10a33a3cafe4fcc5)
(br 172
(ke 5 8 0x2bc6997a2cc17e599da2a653aae2847457f05d97e5985fb1e2bcc5)
(ke 5 7 0x6983c98a9f87099f3857906197a508b30b33b460d9f27e538be93233e22c5e94217a5f575314bf)))
(br 180
(br 98
(ke 5 5 0x5648d05a8ba689224890e27e6d959244a997e5eafa36cbb860b065655d)
(ke 5 6 0x17e3442da689ea55c9f9a61a69e8598c32fc698b32144b8a136cbd))
(br 171
(ke 5 9 0xbf879314314c117aac8d30bd0d32d53d0bd0bd34c1862fc8d1a668b2206cdab31469afa2f4db)
(ke 4 5 0xc55857f54c5e8b554d616449f95b))))
(br 105
(br 190
(ke 3 4 0x574b28c355c3cd6f)
(br 185
(ke 5 7 0xcd31e19a9f9b62dca996e5b4ae8a991a798a9856cdb126c78a996e5e817a77aa65bcc3)
(br 97
(ke 3 3 0x17954cb72a666d6f)
(ke 5 6 0x2de11ac7866b1258d3f54c4b8c4a7e5e8bd316cd8c7aa6ab9b663d651b66245bd5318f2f4b7))))
(br 94
(ke 5 8 0x18618635861aee3356318e508c50c32cca98a98619532a4db)
(ke 5 9 0xff0bb90216630cff16d11a7999a0ac92a4685d0578a130c81314b28a912a2a64596327e668c12dc5b4db))))))
(br 105
(br 122
(br 175
(br 172
(ke 5 9 0x618bd5a430d9d62cb98c7ada0bd66c254669866b56f2ea35ab182f4c8a7a3357b)
(br 177
(ke 5 7 0xc897ab697562c9563ccf18724c2dcc34f42f45b99a19a5d45953d1572ca5e56d030c9d2f4c70c76b4db)
(br 197
(br 158
(ke 5 8 0xb68695693e46acdb55cb797b30c2547c9ad63463c4ab122f65a565)
(ke 5 6 0xbd33ab48b4b1a0cd2dd872f6b396d274bd19ab48668ad634644b28cf55cdb))
(br 97
(ke 3 4 0xb519ab697955c59d7b)
(br 182
(ke 5 6 0xab63c635b34f45ab0e31c43ace17a6698968c5698d1690f9694c8aae31cdb)
(ke 4 4 0xd69912ea4fcbd10eb38cd))))))
(br 169
(br 183
(ke 5 6 0xcaad24385e96926c2dc9a9860870cbb3a61ae6ac963)
(br 199
(br 177
(ke 4 3 0x2ce668bd5a45e9675a4cf)
(ke 5 8 0x1756743357919359c674bc9362f21b959cb4b66c38312b4b26438c38bc936ab83342f59d5a58b))
(br 111
(ke 4 4 0x61aaeb482b4db61c33d63)
(br 195
(ke 2 2 0x1b65e8cd)
(br 171
(ke 5 6 0x674c899e634b4ab259cb2833a5ead277b160db33d79)
(ke 4 6 0xcd159614b99752c6a09692e62c6c5ace175564ef))))))
(br 199
(br 171
(ke 5 7 0xb299e2ca09b2f4cf1f2b48b5274bd4f45785e89b564564870bd36ce7)
(br 172
(ke 4 6 0xf35bd73173514344668b797ab487056958c3cd7b)
(br 162
(ke 5 10 0x27a36c2e67989310e2dc49b0e21c678af1bed98b78f362d670cf2826b563)
(ke 5 7 0x2d24e8254bd16a678668c4ad29e94216ebc8a0843ada6ccaf5a4b1ace2f46696733ab497936d5b))))
(br 205
(ke 5 7 0xdb61cdf56c24c6d9794fc4d56f16916d4d5570738cf55c2ae67ae65ec5a45a4f35bd59)
(br 121
(ke 4 6 0x594cea7e19d56d732de2825a4a2ace2ce5bd59)
(ke 5 7 0x18736cbd8adae6366b38b2aae17ace8bd5cc5b5930dfacebd9a7564e7))))))
(br 112
(br 102
(br 175
(ke 5 7 0x16116359462d7916e5a98d2ae36d6d15d2ae5b45bd9d5642b2e094230c684bd1522547715733d81)
(br 195
(ke 3 2 0x36ca99675cd8f)
(br 185
(ke 5 8 0x63ca99e654c618bd97e3322fd8f17b1e6162c795e0591cf574a133d5908527e1fcdb)
(ke 4 7 0x5bd652ae2b6c7b020abadeacb165e463d7b))))
(br 90
(br 158
(br 190
(ke 5 8 0x2c66198f17b5958b57cb08afade366c396f63c5e863cd9b5a6c5812c6b3859cc59862a557)
(ke 5 5 0x61cc3aca54db31810b697a73b1e2858b16d6cc5b4b2b1e58d5f))
(br 179
(br 182
(ke 4 6 0x57cad9a22f457cb31ac2f4c32ba31e55cad)
(br 197
(ke 4 4 0x5944695e24cad17d2a65e8be88d16f2f58f)
(ke 5 8 0x17ad694531a2ae619630ad6cc2345695e15adc8a15157d0afb5a63581)))
(ke 4 4 0xb1ac6bc95f6055b28a1665e56d)))
(br 86
(br 66
(ke 5 8 0x715158f62d410b6a82b1ace14162ca295736c2fc8d08d1b923d5905888a2a4a1)
(ke 5 8 0x24cdb1422be24455d7d4f4a2a82515bd6e46e57d26a145302beb1a28228a589352456715d17a23559))
(br 66
(ke 4 6 0x1416744694158c4d9591ac6855d)
(br 72
(ke 5 6 0x26d8b059a7a342acb4ac09673161a15753d0c0abe5cd592842c65b98f186deace69541)
(ke 4 4 0x2fab3aae1b654ca30c33125753d))))))
(br 162
(br 115
(br 171
(ke 5 8 0x19163c644ad0aeae6ac8af3e4ae86d9362e4574c109d3457d05793d5f44f58f0f92c4b5)
(ke 5 6 0x15b15ec98ac95ec9ace62b1e5c89b63c4d8ef54d871592ceb983662b2df95e15937cc359d7b))
(br 121
(ke 5 7 0xc7ab619ab98578ac8af5ccbeade63cbe8b519a578cb17b5cd67)
(br 124
(ke 5 6 0x1863789316e4e8578cf186beb1e54cb19672e655cdb)
(br 111
(ke 5 5 0xacad22fa3057d564c3054b1e55ca916abe99e19b55c58cab8cd63cdb)
(ke 4 6 0xbeab22fac78cd30eb496f54c54d730bc9b65f557)))))
(br 177
(br 111
(br 109
(ke 5 5 0x5c8cd2ae6089d19a3b8ab8c50ae93a5c8af969334a1)
(ke 5 6 0x314569722c42deac8a92d2c799e668f915f1592de57d6515f55cc3))
(ke 1 0 0x15f))
(br 172
(br 102
(br 121
(ke 5 10 0x3022de382b2ade2bd8b5a4ad8162b79465a58f18f59c1975bca31975a5731652e62c57b)
(br 109
(ke 3 3 0x588bd55c6055f)
(br 103
(ke 5 8 0x5a5530df15d1972f5695bc5e91650b16302618468c79424d8b11be5cd57)
(br 91
(ke 0 0 0x0)
(ke 5 7 0x15eb79570d12c415e68ad25ccab8c095757cc30c321c5bcab8bd95716962cc35bd171931735bd532f4ef)))))
(br 94
(br 119
(br 97
(ke 5 7 0x674c88b4aba6958b19d6455709118e2deb48a9946608c5ad2316b98cdafa5bd5727418b2ed5709d5bd7b)
(ke 3 3 0x49a2eab96f))
(ke 5 8 0xb995b18f2bd6915ad9ae664caf18126c336af97330c2757d55c13a6198f1912d237eb38b12bd7b))
(br 87
(ke 4 6 0x6184e9ce27446986469690795ece71e62c4c5)
(br 86
(ke 5 6 0x116b3982ab96f1dc55cae8d26293555cbd942778af98a1a460aae2be37d6739cc3)
(br 92
(ke 4 4 0x1ceae837d5d234c31e62ae6d826d5739c9d)
(br 104
(ke 2 1 0x27493)
(ke 5 8 0x1de2d27384c98a2ba4d43a9424e8b1062aae4a8509992ba4889d15d2f66f8bd9ce3325757d3148d)))))))
(br 87
(ke 4 9 0x17d6cd673165ccbd8b3ab65bc6698f)
(br 92
(ke 4 4 0x57c30cb1186ab9be18f334f3)
(br 77
(ke 4 6 0x61ade1b6ad9912fa5e8df0cf17a668c88db39d57)
(br 97
(br 183
(ke 3 3 0x6f8b555d7d)
(ke 5 7 0x18a738adaf62e6594c15e4ad16a17a274cd18119a62abe1bd2b46f45497a27439cb55f557))
(ke 4 6 0x17308755c5e8678db0db62d573bc79b1e18f5ccb7))))))))))
(br 115
(br 169
(ke 5 10 0x5a49d0c8abe574c4abeb49570ab0b39726db0e0c899eabafe0ed1b6c3b069d8c3a8a32265d59)
(br 97
(br 171
(br 96
(ke 4 4 0x5ec36d5f59c9736c59ada19727559)
(br 87
(ke 4 5 0xbe96a1422b4e10f22fc58afa5a4c5)
(br 204
(ke 4 5 0x2d59103c9da11a65d59204c50793857d)
(br 213
(ke 5 6 0x4ed5f57cd9995336b6876b2208b15d4ec5b49d31419e458b53857d)
(ke 4 4 0xad26a384c0ad2575695fc66c6cd355f4c5)))))
(br 189
(br 173
(ke 5 11 0x11a5e59f302304ba856ad2af8182af95adc8ac98a1025a8af8bf6943fd37)
(ke 5 7 0xbe9c26a4b6aba18ab4876b22b39970c1aea30660abeac811a3146b59d45))
(br 207
(br 175
(br 90
(ke 3 2 0x5f49a97556c81)
(br 96
(ke 4 5 0x2e48f2fa284ad4d422c8d)
(ke 5 8 0x12e28422cad1b458826a26cb91b45893a1c215a769222b24d4369b6b68816749a97d6ac6ad5d1355d4c5)))
(br 179
(ke 5 6 0x17d5b4cd97d314314aeb122fa9a8d995e1e57d1222d4e1)
(ke 4 9 0x509724d9351623045a8e119926e1b6565693155b)))
(br 175
(br 157
(ke 4 6 0x2d26d9910e1a6ab38810c15f4244ed)
(ke 5 6 0x26a205351da48ada0b5182b6b1a16ac082bab69822fa204c50b53d569))
(ke 3 3 0x59c625695fd5b)))))
(br 89
(br 171
(ke 4 5 0x19e608790ad2c43c94e33d5909b36db3)
(br 193
(ke 5 8 0x4d98d30eb69c227a2c4ff57c9d8c38c3af65b55d0c899959d59)
(br 179
(ke 4 7 0xc51c22bc4ecb56cc28a46a763d5b315e5d8cf)
(ke 5 7 0x2c29f83853f276bd8e3b56b684f5ab3fcb48f536c9eb6627abd8608bb5655f))))
(br 65
(ke 4 6 0x5642849b3d4b909d344608e1)
(ke 5 7 0xbe8db1fe18ab6aba304689fe3141b64d972af8559c213a182468609da0c157cbd96731559)))))
(br 155
(br 122
(br 81
(ke 4 5 0x54ce1564c32cacd952b19c2c19b6312678ff)
(br 109
(ke 5 6 0x2a65a454d570a156c5d55f15b2d235654d8d60c136384568cd28563)
(ke 5 6 0x19a54cac95615a578b90a52a41e4b54f42a45ec811751de23559334c3)))
(br 171
(br 169
(ke 4 6 0x6d9420e15fd590db1995fccf384af8618a165d63)
(ke 5 5 0x59866460ab2618acafa604bf98619759430d7d58d5f))
(br 178
(br 172
(ke 4 4 0xb1862ac65098e18331569)
(br 127
(ke 5 5 0xb1870ab6166c1b0250b561ad2856357c60c2aca73065999a28d7b)
(ke 5 7 0x17d1812f631651942306578608639c25095f36c4f4306618b49b666b665f563)))
(ke 5 8 0x2b204dab67f862ab26cc1861b670b0618330d6f38419eb79633155907c8e160c304c317d58d5f28581))))
(br 160
(br 177
(br 95
(ke 5 6 0x5b458a8a5694a9db3ec1afa70ada2b42e49d0a1314db0c528a56cc3057d790c7a8ab69614eced)
(br 75
(ke 5 6 0xbe87f9465f4c32944ec28c43996768618cb1a21365143b4c3314db16d0af344b1)
(br 175
(ke 3 2 0x5a9966b4b1)
(br 80
(ke 5 5 0x165385891792a4ad18a16a2d4e126c548c39673157d)
(ke 5 5 0x18621d8f32d7d28ccb28ccf1864186589b2c42cc28cb2a2e3fd87)))))
(br 169
(ke 5 9 0x13aa28b49830e159c2b4e12fc688c561c2fc61d8d3b53b1961da27431cad0812d4f5)
(br 193
(br 157
(ke 5 8 0x6ccb68ed6ac51ada314708519da33e6259906d9c23b4b6b0e30d5b)
(ke 5 8 0x61abed597513a65ada2da5782e49b1861ab21c67cdb57cf5))
(br 97
(br 183
(ke 3 2 0x19657c28cf5)
(br 173
(ke 4 5 0x167674c28d3ada2d5791892755f0bf5fd9f)
(ke 5 8 0x8333ccbace6ac6cc4ec9d35abc9692ea6347686cc7aada634b56ad5f)))
(ke 4 6 0x16d3661422da708b6ad26d9ea0a136d3b57cb3)))))
(br 175
(br 90
(br 97
(br 122
(ke 4 3 0x5595b0cd2047053d1e4a5)
(br 157
(ke 3 3 0x16313a2ce6095b)
(br 101
(ke 5 8 0x9d6cc559750cb9836cd6316756c4d4c10ad99a7f981)
(ke 5 7 0x5295b5b4ba8b6957304322abac62b6c085f5630d6ac6b29812b6304a1))))
(br 89
(br 103
(ke 3 3 0x18f58cc798b58d3d)
(ke 5 7 0x17e142669674ec5095745d870cd27ce10e12ac594509c230e468ab3342bab28cb4f4ff))
(ke 5 8 0x13b1ea20cff27a2c42c5630b127a6799613f2f63e4cb2ac162b183853b2ad53)))
(br 157
(br 97
(ke 4 7 0x6699a274768d2d58d611633a694cf93aad963)
(ke 5 7 0x768db58c2a6708ed0ed15a2c49b13a628b2953294db1cc36c1ec6d8fe2ecb3))
(br 101
(ke 4 5 0x1672ce61ada186ac86dac617958ca1)
(ke 5 7 0x19d30d6d1420b30cd35661942c08284bb27a5745689d284db0ed30d63))))
(br 98
(ke 5 9 0x15e2aecd98f18915b16d6ac6f15b60d6715b306bf9869d859cc354c30cb1)
(ke 5 7 0xb936ca983053b3e42e4ad16a30c1de9d9592da2a4cd))))))))
(br 159
(br 111
(br 115
(br 105
(br 162
(ke 5 6 0x9e9752d2142adb1e2ce2bd570b162cb3b22a384289d12e10a4d84e8c121cdb)
(ke 5 6 0x23a60421cbaada16a36d3d2ce36cf55a455ca398227a4755d))
(br 89
(br 193
(br 174
(ke 5 7 0x17eb489b17eb4848b4a2d436c9b31411a7f89b57c2d4e1)
(ke 5 5 0x1a2b48ba98f4742d4ff5a55f07fa3a51c3fc2d5475b4c1))
(br 217
(br 162
(ke 4 5 0x18f2ed672ea16218ab3ae23221672fd6d51c2ed69)
(ke 5 7 0xab9624f4474bf1b6afad20812d57505f91a23a3143ac7f91a3585894e51cc1))
(br 77
(ke 3 4 0x7097e55d452baa38bb)
(br 112
(ke 3 2 0xb15144f4b5)
(ke 5 8 0x7fb2261d612d2bd8c5abe18251d670eb2fc8d14717e2c41d64756918b514db0cda8eba98a1b62c593)))))
(br 193
(br 174
(ke 5 7 0x16d18a62dc96f4c53023561924d8304db3156d5a43022d4ff57c2d4e1)
(ke 5 7 0x62c7f88d18a2be3123fc7357c399b62049b2745b4a698ab486cc3fcc116d5a43fd8157cb5))
(ke 2 1 0x36d6d))))
(br 160
(br 162
(br 105
(ke 4 5 0x1671b62c54715608736c36cb10db2ad8f)
(ke 5 7 0x59c3661769dace598c984ece159ca31a716d25cdb3222fd8f0e10cb2a425cc53fd63))
(br 180
(br 90
(ke 3 4 0x31eb195f15618a59d3b)
(br 78
(ke 5 7 0x58ccb36c17563d633fc32459d631663122cd6318a6258336c60cc49469d8af84b9b634cf5)
(ke 4 3 0x36c509b662a7656ada474c9)))
(ke 4 7 0x2c628c58ceb1632d58f07fac657c58d8332c7a965)))
(br 155
(br 127
(br 174
(ke 2 2 0xdb58d65)
(br 81
(ke 3 4 0x5497b2c2306b2963)
(br 177
(ke 4 5 0xa91822d4b10c0966594cd0a1097634db)
(ke 5 6 0x605611b35a45ed6532656c16ab282ed5b166b48b4ad2335652ea16636d8157d83))))
(br 85
(ke 3 3 0x9b57c69abe60ce1)
(br 109
(br 193
(ke 4 4 0xb1abe6accd3d4c4ac6b48a3)
(ke 5 9 0x1696cc65d75335693025755f053875b4e66aca142c4ac628c57c15765d5f58cd3))
(ke 1 0 0x183))))
(br 175
(br 105
(br 109
(ke 5 6 0xb2ac6668669c21527a858c4399a385570b28b299ab18568cd3d569)
(ke 5 9 0x366ba870b0214d62cae9c2594cd08899ac0864a3a55963))
(br 177
(ke 5 7 0x19a7f87f9620a5334ff2cdb30ff3043841da5d8b49b61da36cb34ecbf1911965d45a4db0c7574c9)
(br 89
(br 95
(ke 4 5 0x16ac09694ec2da5593b3342ad1d)
(ke 5 7 0x4ecd506a8f25585593d3840ab234ff1ec558c0aca156ae9c22766a8c197127ccd))
(ke 5 7 0xb48e66cc2dab49920e6adab665ada594ab0ab604ff3665a98b))))
(br 105
(ke 5 7 0xc5aae568c128ab192e35466a8a2e55b312c7813a6a9652b4f5)
(br 100
(br 157
(ke 5 5 0x18a5b4519a55748e8cd15a39b4251b4aae9635b583)
(ke 5 7 0xae8304b895b63d6311d5344b98f534ad17b594ff18b2daae82b4db58d83))
(ke 5 7 0x2cc26cb19b608e9666db1e0bb354eb23a2e43ac59d1d31432c42ada6db060aea76334b6b062ccab)))))))
(br 160
(br 180
(br 84
(br 94
(ke 5 6 0x5b4c7ac6de9b65d414664856dbd36d830cf99d5b52f)
(ke 5 8 0xf31b623a30a31ed299533ab699230629ab99b629a798cea76e98b50c932cc5))
(br 183
(ke 2 1 0x79983)
(br 93
(ke 5 8 0x2dcc91656cce706db3e9d98a2f45d4b50b52c69782d4e708e98a19f2e64eada3bcc90c536d83)
(br 66
(br 210
(ke 5 7 0x8116d3242f4b917f316cf983274d118f0812dc6996a2762c656ccb0812d4c5)
(ke 5 7 0x324c588d1a64e9a21a65a8a68ceb3229a6885aada628b69bd16a60cbd))
(ke 3 3 0x3061b65b8bf60d5b)))))
(br 90
(ke 5 7 0x3845b8bd58cb09650b9b16306b187f95b5156d0e718f3858d)
(br 162
(ke 5 7 0x1726945d8a917e0db30eb697956cb786884ecb997e708d30698bf152c783145496d63d7336d63)
(ke 5 7 0x1956cd730c934a6cc69b1e2e616d324a1192314bd0bf32c314d363d63))))
(br 155
(br 121
(br 102
(ke 5 7 0x32eb296118157466ce12ca6454d2c2b996f08ead231e14ac08d2ae6b88ae8574b7604c79735955b)
(ke 5 9 0x14d3126045c856cc49b65484e9a2325691a933e0db28470b02ae8b48c4a7a302b08b9981574b5))
(br 127
(ke 5 7 0x2c25996136cae863d615d5bf315612bacc98d2eab299ab9849ab62baaeaea635a7594b982d5a760563)
(br 199
(br 109
(ke 5 8 0xb28a90d36ccad862ae62f4a905498a13a5eb02165474c15a42e655d690b756cb0869973594cd)
(ke 2 2 0x2c2ba981))
(br 205
(ke 5 7 0x18e5e4604ae8b295d36d7519a57436ce15ccb30a728c2cc574284a936c93)
(ke 5 8 0x604b883045ab02ad85aac22c22feae8d995b15b5940a1305975955d1816256336da7)))))
(br 115
(br 180
(br 174
(ke 5 7 0x6fccd98a62cdeb0634da505e46297ec18c189d36d6d0db05b97a2749356dbd2ca2d4c560d89)
(br 192
(ke 5 6 0x1732f42f4c497a5b9b616e6085e8c1060ab66d9a61892545c59f3062f4c5)
(br 93
(ke 5 6 0x5ccc91822e65e8ab96105eac2b998a13b2fc49b462b64e99232d5b1b65e8c114d31583)
(br 66
(br 193
(ke 3 2 0xb6926628956954d)
(br 210
(ke 5 7 0x2ae5c45ccb8ab62ae56cd367c56d7363c55c2755b65433e6886d9915cd4d)
(ke 4 4 0x598a756c5998a5b4c516d2dd73056cdb63cd3)))
(ke 3 3 0x1572e660c3454d)))))
(br 200
(ke 4 5 0xe12d469aae1c2b08584bd2ae699652d575)
(br 195
(br 174
(ke 5 9 0x9db06d2b42624385832da3065b8709a13146497e1c260d3d0c689b60cdb)
(ke 5 6 0x584b2ae25aac25942ed6d60d5b5d434c6289eaae0d3594594c53058115b2fcf313d55c534ad9a65cd45))
(br 109
(ke 5 7 0x2f4d30c1316b68b0869473514b298a1a5584c494d182664b0b4a1e56d2746955d)
(ke 5 9 0xa29a52ca428b29765b5750d33120c55d4bf60417e60b3e2cac185f82d4c50c55b42d4e160d5d)))))
(br 180
(br 100
(br 151
(br 119
(ke 0 0 0x0)
(br 177
(ke 4 5 0x315835b45d8c194d694cf8cd)
(ke 5 7 0x5998f5ed4d2cad990267c29abc8c516ac7ada16633e5099a798c596d14d67d83)))
(br 178
(ke 4 7 0x18a30432eb9b064ec79af63067799a5bc4ed5d)
(br 142
(br 157
(ke 4 6 0x1632e667c66d5d3226945a95d31430eaeada3bd83)
(ke 5 7 0x1730d9ae62e6c1a9a66c28c5bb1e187534c899f63d6304f991535730ef2e6c18c1973574db))
(br 205
(ke 5 7 0xad866b2a19ab09915cc6d8c39e654b3e146c5a9a1fe4ed5d0a6b2a5ec9f)
(br 79
(ke 4 5 0xa35b4a695d60c5b4db0aeb065cd3b)
(ke 5 7 0x2e6584f32765358f5ccc8b2a29a654ff0b31469d99a4f434ab68b6aba30e3343349553583))))))
(br 105
(br 121
(ke 5 7 0x2348d32d1d2dccd15b2ba4699a5085b83348f234b50bf11e594d119f12611d63cb996536cc5)
(br 178
(ke 3 2 0x2f462b1e5cccd)
(ke 5 8 0xc50c555cb99520c52a4a10a164460a3a2b6474bd0ae83c99a55c5d1732245cc3348eb3e574c4ab66459b)))
(br 109
(br 98
(ke 5 9 0x6913627458ca10a92e65b51d214274691732845d0a11874ec0de8eb065cc730429665e965)
(ke 4 5 0x5097ab998325e66c2e42cca16249d))
(br 91
(ke 4 5 0xb18b31634bcc185cd1d3cccd)
(ke 5 8 0xd6c7823c50ab65485497113b2856d56d8f2046585ccb290a32cd123463c6697a17a33511)))))
(br 105
(br 121
(ke 5 7 0xb08b2aea5145955d1521acb717e2f24384698a284cd)
(ke 5 9 0x23aba92638464b2a29c498a33222a4c8a8a172585812ba3498905399ab29b62b65945e4a696151cb7))
(br 204
(ke 5 6 0x9d57460cb296a15d594c11832dc508ef594b899a0aeb3ad69651cf62d6d)
(ke 5 6 0x19a27cc8b16b6862aca2da594c109f1915b4a962cba96d584db16d2ca798cda762f23cc5c56d60d5d))))))))
(br 111
(br 160
(br 179
(br 182
(br 220
(ke 5 5 0x2cd8719758c6996218466d6919b61cb50cb2c661ca9)
(br 157
(ke 2 1 0x58d87)
(br 115
(ke 5 5 0x10e4284892ec792269962ba9cf0db34c57b260d32c587)
(br 101
(ke 5 7 0xd35d4ff15e30c73cc7b6608734c5184e986cf836c67b1eb1834db30d364d9d)
(br 199
(ke 5 8 0xdb34c58cb116628ed68ff19eb188bb661a655869b262ccaf)
(ke 5 7 0xab1225586893a234b10a316630ca392e1b66987f9b319f51caf))))))
(br 112
(br 190
(ke 3 4 0x34cd1152588c7)
(br 188
(ke 5 7 0x3b46d873b666d9b307f2cd872de19d2a4ccb261a74ecca85a8a96e5630a933a534d3)
(ke 5 8 0xc7b0e0ab0a117e6db0ec9b86519871472cc6191614764caf0488a92b436d4d34d85)))
(br 105
(ke 5 8 0x51c2a44e8b1674578b933c738d509d15a19ea6962c78588738f5214549b618f2c57d)
(ke 5 8 0x5bd8f2fc598a10a365cce8d995e64cb19422fa5a89d0b52a4cb04e9861862745db6616a5999339cc5))))
(br 177
(br 157
(ke 5 5 0x5fc2858716d25cad9b65d95b5fd5b30e5b5a70b363cbf)
(br 199
(ke 5 8 0x14616634cb145c2c4ff0ad1065187a8b134d910c5adaba99e0c51c25085485090a699b62a636cbf)
(ke 4 6 0x1fe25d6d2fa588509b634cf5)))
(br 169
(br 109
(ke 5 6 0x3262a42dac9aea0a92b5792ea5b58f34cba96d64c5b57f32e4e8b883bca75d587)
(ke 5 6 0x32e2fc2fc7aade0bf6458707aade5885f8b107aade77863d930eb63ccb5bc64ce75b575))
(br 173
(br 207
(ke 5 6 0x16d63cdb1626d9ce31e679a632aceaf25bcbf9862f233cb48f534cdb1864eca3)
(ke 4 5 0x16f18713a30cdb2b4d694730e5bcd3))
(ke 0 0 0x0)))))
(br 115
(br 105
(br 195
(br 109
(ke 4 5 0x428429425c8628ad26cb90e626c26d531a756c9d)
(ke 5 7 0x5f42ac6e5b359c2ad5b2a609b2d4b395e45b6626cb3b1e31e2bd5b1b354cb1))
(br 190
(br 90
(ke 5 5 0xea1b5572b646830c8d136588d989b6cc68aae64c87)
(ke 5 7 0x1622345ec26d471590fe5c8af59cb10bd936ad86f21c2eb1a26c26ca136c284b10d11822c48d55c9d))
(br 179
(ke 5 10 0x1966cdbf336bd99756466c275b336c565930af326c78508b10913542b4588cf93a68b2210e51cb5)
(ke 5 7 0x1621221a24e86788d64d592a6cc8b5162344ba85aae2ab827a5895909b36d9f15964d5b63d69))))
(br 169
(ke 5 8 0xbf18f38426cdb0a115ab389b63d6d6646649d2ea61d911671930db59d6d32e61d69)
(br 97
(br 98
(ke 5 8 0x5f8b15ec5edb359cad82fc8115d11a5a44dab22f6b39025d49d1572c57d)
(br 112
(ke 4 4 0x16aa3858ab22044395e2c57d)
(ke 5 7 0x2c5b359c30547136cf8588b90b1305570ad97e4d93a17e5a82757d2d2234b10b12fa0b15f46b3057b)))
(br 65
(ke 5 7 0x304a3b669e8608912fc16660ada468c99c20b936c9b)
(br 163
(ke 5 7 0x5f56d62cd9aae2ce17e4d96a344d516a5f85f9c2c883544693a304b15ec314708db17d2c593)
(br 171
(ke 5 9 0x1acd50bb2fd911bf59c5753d23426cb10d993d1822c48d5b46cc4d860ab22fa6d8b13142d4e1)
(br 179
(ke 5 9 0xc111a7faf65b4c5811abd93a17d30e469821c2204af6cc5b40bf6cc5791abd97618ac98cf)
(ke 3 4 0x1a22744f5695ed59))))))))
(br 105
(br 190
(br 90
(ke 5 7 0x55c8b91a1421526790e2ac2a4b115715745cc315b06596233edcace0af33c4387c8a930c6459b55d47)
(br 78
(br 109
(ke 5 7 0x3e41125c8d228e304873e451c645572c6618b12841a459cab9633e4f5)
(ke 5 9 0xac95b2cea396f14704b19f51c6955c578f530c30cb1))
(br 96
(ke 4 5 0x36c678cb09b36cad28418633d572c430c8d)
(ke 5 6 0x508cf0a130d67284db5d43498662858cc31d4db3d45883854719e3d48d))))
(br 109
(ke 5 8 0x61ace33e30ea99ea1364b99f32258ccd0f9167354f504495a32e50aa613a3d43545899a1bd284ad56d8f)
(br 97
(ke 3 3 0xcd96760466cf5)
(br 103
(br 169
(ke 2 1 0x2a58f)
(br 199
(ke 5 7 0x3e48e8b158c5495a56c38a518a915e19d2dacd8d6b78644b6b665bc56458ab616215a7a8af59d9f)
(ke 3 3 0x7ab3658d59)))
(ke 5 7 0x4b826cef15a334ab63c58ca132d6f63c5d16f2bc3796202cace2bd8f35517)))))
(ke 5 6 0xc7a761666a858aa62a630e9d95615e6041a15ed674ecc30c7ac617d5fd634ecc509d32cdb))))
(br 160
(br 109
(br 98
(ke 5 6 0xbfaa628ead96330e10a709731ce34c853855b2a599152b18b993a5085cdcf25d8f)
(ke 5 6 0x3cada34c9d8b95b4ed16d0a9274152c79a66883456d2942142c6549420855cc214a1294e1))
(br 151
(ke 4 5 0x5496a5bcd1065ada629422a4b78b538563)
(br 95
(br 186
(ke 4 4 0x628e75b439cc554c5cd6f)
(ke 5 7 0x2d45489d1da30ea98b9ac6548bc8c8ac62e651d6d214284b9ade7081b55b2e65c40f242ada5bcc5))
(ke 5 7 0x7785a9a234c2d454dad1e430c5a9a262869952b682d4d116d3142d4e10708c35bc3858f34ca3))))
(br 115
(br 98
(br 185
(br 186
(ke 4 4 0x2fd593fcbf87689763c6e57d)
(br 109
(ke 4 4 0xbf8c3ba6c998739e5fda7)
(ke 5 7 0x56c575530e15dd77274ff11a384af63c384bdafe5989331e2f6bf8af30413abe8d28b4b022ec792fd59)))
(br 180
(ke 5 7 0x30e2b2c796d326979972da40b1e575530aeab6bf977)
(br 186
(ke 4 5 0x2e2c99812ae1865fd5b5f427553)
(br 95
(ke 4 5 0x2da5fc5db66ab987187186ad953)
(ke 5 8 0x302c5ab25dcbf87f84bb1e3266d86dafead86f4bd95eab82cd7f2a6c386097117d5b52f)))))
(br 112
(ke 5 7 0x509732fc4f57d2f215d4f5810619732a65fb224bcb5)
(br 105
(ke 4 5 0xab93a688b70853045a84a8b5159344af)
(br 182
(ke 5 9 0x6d92f08d3446748d2fcc58409661a25c93a1a2768be8ed0b997e46982166344b5)
(ke 5 8 0x1694bc644c117e0d659ab24bcd10d12d44d8274b915d09d214db09d304b7)))))
(br 105
(br 109
(ke 5 6 0xa118b3bc448e1322b9aae2ae19518a5fae6c395747450a3a4b99354cadad21a561cc9ae63358f)
(br 121
(br 185
(ke 5 7 0x314af16e51ccd0c323aac8c52eab783446b085314bf)
(ke 4 5 0xbda8e5a56930cf50c35f4c52bd6f0baab654d87))
(br 163
(br 91
(ke 3 3 0x173615535bc254af)
(ke 5 10 0x16a5cc49862daf2e60a962c518a73344e854d752a4334c55ccef05495e5f8578bc8bcae63146f5bcc3))
(ke 4 7 0x16e284c7850ade5b893065d595bcc35cd53))))
(br 109
(ke 4 4 0xd14ec5093a9daa6c398f1875ccc5)
(br 102
(br 80
(ke 3 3 0x54aee61881)
(ke 5 10 0x68c2a6d59632b65b8274c52f62dcf303c9e64ed1d2a65dcb713eb98205771ab2c6bf98625e5bccb))
(ke 4 6 0x5793a27c2d4f3565732146591a688b7))))))))))))))

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H4_R1_H4

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H4_R1_H4 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H4_R1.H4 := by
  intro c hex hav
  obtain ⟨s, hm, hr, hb⟩ := hex
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact cube0_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube1_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube2_ c (not_goal hav) (factMask hr) (factMask hb)
