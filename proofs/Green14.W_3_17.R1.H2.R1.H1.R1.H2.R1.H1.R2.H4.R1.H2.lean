import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H4_R1_H2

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
private theorem cube0_ : ClosedState 279 (0x800000030001900004000000000000000000000000000, 0x6404e002600000000000000000000000000000000) :=
(br 178
(br 157
(br 171
(ke 5 8 0x32c6f8df3147e867af66186faa6186314709462a6cd991)
(br 159
(ke 4 4 0x32cae8bd976b98675871b75cca3)
(ke 5 6 0x5197b37c325732bc5ecaf9beae8be8cf5ecd88aeb1ab99ee36a6142f6c48a357587)))
(br 156
(br 127
(ke 4 6 0xc38db32628c234c30b550431c1862dcc760d5f)
(br 109
(br 217
(ke 5 7 0xfd13231cb70fd21cc7a1e64c63d870cf55ca10de98e18f43ccd2ae3f4a5)
(br 137
(ke 3 5 0x142624c718934cb68bb)
(ke 5 7 0x142142698c11765f8d316e3045db163163f462d6d28c34c63854d812dac3830a508e287861d5355cc3)))
(br 103
(br 185
(ke 3 3 0x25e574ce9b3)
(ke 5 11 0x15b66cd995f312c785191318e54caf94a878acaba2be618574b731ea086286fb662d4356aea2634d7d))
(br 112
(br 97
(ke 5 7 0x14649aba6295e468ac92a2dc10ed997d2b250857cc396e5f4b5)
(br 105
(ke 5 5 0x2345a90e63c2dcaf25454ca31170872dc4984389363ca1)
(ke 5 7 0x18728cb709794630e6cd5331c31d832e6578bf94224c57d5315328ccb)))
(ke 5 9 0x63cb70c51853f4c195f14a614df5f434c93018ec3aa67a96e1b330abe973564c3)))))
(br 169
(ke 0 0 0x0)
(br 171
(ke 1 0 0xdb)
(br 172
(ke 2 1 0x2bce1)
(br 159
(br 81
(ke 3 3 0x4bcc4973574ff)
(br 185
(ke 4 7 0xaf9261feca87fbb63fcae9965b8bb0ff36c6ddb3)
(ke 5 6 0x32d832bc16e4986598e2dcaf926c19fe2be0c764c1cc9736db3)))
(ke 5 8 0x37a37a37ad69fa0a32ee654fd0d52d6674c765caf85bcd32e664cfd6a55d)))))))
(br 142
(br 160
(br 180
(ke 5 6 0x708d56741c2ca92a2da5a8674851422d4c51930c75bc5d8314c937d85)
(br 159
(ke 4 8 0xa30a3314314997546a8b55b467ceab121466f585)
(ke 5 7 0x1765a86d8c31ee6596d2d419e5a976b18b198e2c23aab68ca8548cc98a255d5624a3)))
(br 157
(ke 5 9 0xbe8c4b2ab18429c2c28c29be0f76145d92a2d4146c28cd09f37c5d98a16ecaad215f5a571)
(br 169
(ke 2 1 0x6f96f)
(br 171
(ke 1 0 0xdb)
(br 172
(ke 3 3 0x1852be28d3f)
(br 176
(ke 3 3 0xc31beb496f)
(ke 5 9 0x33a3898a355692bc2bcdf30c6047b9260c9b3a2f6628df5a4a31830cab06b486dae61966155f15f5c53f)))))))
(br 174
(br 106
(br 157
(br 194
(ke 5 7 0x15f34eb98df0df19eafaf62f6c482bce15a413e4c86d8bb254fd)
(br 196
(ke 4 5 0x30c6f96b16927c95132274db)
(ke 5 7 0xcd95f30e5a4abb2e2d2af85d9fa1bec199657986c191337c5b86f99ebdb3a1a92d2bd8324af3f595)))
(br 171
(ke 1 0 0xdb)
(br 163
(ke 4 5 0x326b49a135244caf37cbd9860992bcd367430d1f)
(br 160
(ke 5 7 0x33e2d22bd9d0b5b3e58cbd0b9ad22bc9523e57c951321a616e70b3a2f4c70b595e32cfd)
(ke 3 3 0x16ec1ad62d6b995f)))))
(br 98
(br 202
(br 157
(ke 5 5 0x34eceaf636ca362436ca16256917d30eab858c9509f3245cc4f98736cfd)
(br 171
(ke 1 0 0x173)
(br 185
(ke 4 5 0x19d3845059719232c6da827e97b)
(ke 5 6 0xcdb56c4b0264d47675690b0b02be814657b06c3b3a64cc3b12e99a71c264cb0b56226ce8d332d41))))
(br 194
(br 160
(ke 4 4 0x254ed0e128cbe8b086990a264bd)
(ke 5 8 0xac97a5f428ccb19e13a61af6186625630c32646493e3fc678619da6fa763122d24999b09f28d3f))
(br 218
(br 157
(ke 5 8 0x12a37c4c98616e27c64976bd833d6330e67467ae661c61d9d336bd94615e186ab96365c30cfd)
(br 159
(ke 4 5 0x28251cb5857b0616eb18ce9811975ccff)
(br 171
(ke 2 2 0xdb66d7d)
(br 94
(ke 3 2 0x10a26450561)
(ke 5 7 0x234be8388639c236c85163254c90d690a4c85cced2a5410bf23e1526f8619a614644c618d32bd47)))))
(br 163
(br 190
(ke 3 4 0x7e98644cb08d3)
(br 105
(ke 3 3 0x30d7b2bc6d8bd)
(ke 5 11 0x1be4b8df2f623e33a6f942282518bd17b33a579861866d8cd8df64c0e15a51b32649913)))
(br 157
(br 206
(ke 5 7 0x19e3847f8b70bb36c1464a8990df2a4ed04a95e2a45d97a1571be619130df2ec8d)
(br 176
(ke 4 6 0xfd2f667c5f58b17d624d48c1)
(ke 5 6 0x1892fa3122c6beb4e9c9891463f5a1226af8d3ae62f6cd86d89561da90c497d30d57)))
(br 190
(ke 2 2 0x31270541)
(br 156
(ke 5 6 0x24c8d19ed08b70509b6684bd0b1ada30cd08af9776a4ed)
(ke 5 7 0x6745a4cdb12306af8d096161dc960ccf9776745b464da911f67cb1b12a0957))))))))
(br 194
(br 159
(ke 5 6 0xc489d8b728d8350460c60d9d1894ec7057366c5cd5f)
(br 157
(ke 5 6 0x1fa578cf0af30d7b504955a4c387eae67b8549be2c262563)
(br 160
(ke 5 6 0x16e60cc98e1254c9b3a1be1d467c8f92a698cbb2e429a6f28cb92a342b6b560e125573)
(ke 3 4 0x61ae666d592e65e97d))))
(br 66
(br 163
(ke 3 4 0x36c498eb946146cd8d3)
(br 105
(ke 2 2 0x33c708db)
(br 157
(ke 4 5 0x28d872e61b633d9706797b28cb70c3973324fd)
(ke 5 6 0x5b8b49fe2e6cdadab69fe32d6d36c1fe5196e33a36c659c20bb3245ccdb3f541))))
(ke 5 7 0x15e19f2bd410cea828f95716336cc71763127f8b996e9f836cb71892fc5d82bcfd30d3b)))))
(br 126
(br 182
(br 163
(ke 4 8 0xd52bc5a48f9865a4b789730c4f8d519236cf5)
(br 169
(ke 3 3 0x16927d930c35bd41)
(ke 5 9 0x1aa9f85a85498a3542dc4094634c6d8b196e4c84f8990a32b4c93d430caf50436d57)))
(br 198
(ke 3 3 0x5a44fd7130d854ed61)
(br 176
(ke 5 5 0x549966d4a94e57116a3153b061b02a3832d3f13f4ed85)
(br 190
(br 156
(ke 2 1 0x31557)
(br 160
(br 180
(ke 3 3 0x33a6d4ca8c5)
(br 153
(ke 3 3 0x15232c5d96f)
(ke 5 8 0x18638234d9536c7a86d9420a14bcb713b30c07f36cccb1e5cd957056f13b37c28436ccb2a563)))
(ke 4 6 0x654c28db0ce9868d9831be34db519d65547)))
(ke 4 6 0xf754c58ccb17637d3b56d69)))))
(br 122
(br 194
(ke 5 9 0x5bcb48b4ab209999e36d395049fab6564af8b493354d6d)
(br 198
(ke 4 4 0x2f65a4af9395644fd5f0d354d6d)
(br 182
(br 156
(ke 5 7 0x1411a6618b70acb3eaf8c898f18f504af99e13218eaf9b60bb36c3b46d9862dd87)
(br 163
(ke 5 7 0x6999d34d6f0b79a65a93f2de37cc31b615e2d4569a6b4869a660d534d7b)
(br 160
(br 183
(ke 3 6 0x4cb92625f532ae09ad)
(ke 5 6 0x64c998c9b562d2cf861b0e618bb4bc6795a13a15a6396e4087f19e34cb558c36c36cb71d557d3f))
(ke 3 3 0x1a6b4a7e61c6055f))))
(br 172
(ke 3 2 0x1c17b457d9d)
(br 175
(ke 2 2 0x6049d9c1)
(br 196
(ke 5 8 0x1d513a5bcb72d56330e28eb48b1869ad2ad9571632f655d3b)
(ke 4 5 0xb536d6965cbdab655c6698134cb7830cd35ed47)))))))
(br 90
(ke 4 6 0x2c6a0865a7e16e624bd30255c6d539)
(br 98
(ke 5 8 0x28c2dc592144c85d8a32f449a72126af93308550428d4718954c1b69c95355ca9)
(ke 4 4 0x15f4fd891852ae42899865a7e55cd5))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube1_ : ClosedState 279 (0x30001900004000000000000000000000000000, 0x80002004e002600000000000000000000000000000000) :=
(br 143
(br 162
(br 200
(br 126
(ke 5 7 0x16e3842ca6aa5e16e31d530bf1a68b8274790a32844bc498a316e4c89717e28d7115361458ca1294c3)
(br 105
(br 106
(ke 5 10 0xdb54cb78991123c49512e22e2dc4c8f20be2fc5d8991592bc254ab1b6428ac8bf242468b5)
(br 76
(ke 5 9 0x6d97e7a9390a337cc316a22e578618db2ac164b708d25436ca9)
(ke 5 8 0x618e10ab05d4e4a10cf05b90a708c32d419e9c91a55c469472ee58ca999e2dca9)))
(br 112
(br 106
(ke 4 4 0xc7126428c72de558274af15931cc3)
(ke 5 10 0x1260ad9525f8af13a31d73186ce85aac62946d8a91265f8b70db33c2fcab11b32c85))
(br 91
(br 169
(ke 4 4 0xf72156d12eb7863b261c55b4a9)
(br 180
(ke 2 1 0xa12148d)
(br 182
(ke 3 4 0x16a4bc9958c4e8a9)
(br 189
(ke 3 2 0x2ed734e435563)
(ke 5 6 0x6a9593dd3958c6a96f5cc63ae628c61a7645cbb98f58d97051b265bc12e6a88569565)))))
(br 84
(ke 5 8 0x28c5b44f9b62eeb98ff14621e6d85ccdb64d6d56c2e6132b6a5eb186584cada36d53)
(ke 5 8 0x5b4ff264688d50b995e678688ac9aa5d82fc518ff26427cd530c18e2c65f8a32a64c9da17d274db5b47f))))))
(br 172
(br 185
(br 112
(br 210
(ke 5 6 0x7059d21497b82675c50d119d18e4a9aa0853444aa721aa67585)
(ke 5 9 0xd117731ee69654e4dab32272c289cafa0d363c1a2578c72759d))
(br 105
(ke 5 8 0xb7b4e4e4c7932272518bb36c558d290f05f21ece9aa2de674b71632ae4e4cf)
(br 98
(ke 5 7 0xaf0c328c25eb198e2ec4ec254ff16f1a54e4db3ad9d2e2654be8cf1b6ab869da53323b2ca97d12f6157b)
(br 91
(ke 5 8 0xc714621e31da50bb1aa0d569442b4a2758b3666d9ee1860a318e9cb4a2ed630344cf28c6ccc711d2ed7b)
(ke 2 1 0x1957657d)))))
(br 180
(ke 5 6 0x2c65b99d65c16eb79a61472c666d7f5ec5bcbf85dcd3674e1)
(br 190
(br 189
(ke 3 2 0xb1b1669985)
(ke 5 7 0x9c9a558d851470c355cb7b2e32e69aee56c569c2b79571a618a2b56370470ccf869ade6959d))
(ke 5 7 0xb79771865bd8b0c35fce11636145dcbf96e1a65ecf1))))
(br 144
(br 106
(ke 4 4 0x34a5ccb7305710bbac657585)
(br 109
(ke 4 4 0x2da5cc54d5d19b2e6b897d)
(br 91
(ke 1 0 0x173)
(br 85
(ke 3 3 0x17d18a2a6698cf)
(br 82
(ke 1 0 0xcf)
(br 79
(ke 2 1 0xb68cf)
(ke 5 8 0x61c678bb8cf17354c8115b63ca382b48116a619a62a42b42da674ad30c8d5f42b46297d11a33c93)))))))
(br 151
(br 169
(ke 3 3 0x163326615695bc5bd73)
(br 177
(br 185
(br 99
(ke 4 6 0x2de5b9650ff5c43fc67afa1764983f5652fa384c3)
(ke 5 6 0x14a5f82dcd52ec4baca392ca87fae25f4c30bb0a32a4cf))
(br 180
(ke 4 7 0x12e2ec5196e33c614c30b71c2c596d)
(ke 5 8 0x9d9d618a5b4c30a131c30cbb0a92da2a4bf196768628fd2941465fcc71765b82a4a318e6784b8c730d7d)))
(ke 5 7 0x17f0c361cd497d30d6f0a35ed652da1871872ec2bc731466385b8d52ed7b1693626a56f59573)))
(br 123
(br 109
(ke 4 5 0x1655ccb695d2e65baa62a670829d5718b54cd3)
(br 169
(ke 4 5 0x3841266a9a65c5412ba2da5757316f5a4b7)
(ke 5 6 0x30ab1aee5cc58c9d9a25b976b985b9a66a8b18b196e2ace1)))
(br 109
(br 207
(ke 4 7 0x5cca0ada54ab628cae969186628ab8c738456cd3)
(br 228
(ke 5 6 0x1731325484c9a6be8b98ceafac28b98c31a63555d0b897366d57)
(ke 5 8 0x2fe61cab8aeade1c2ad8ad97f5942dc70ad221ea997d61c56d6f2e2574b495716954cd3)))
(br 177
(ke 4 5 0x3663558f33c7f83fd7d5dc5ed3b)
(ke 5 8 0x5dc619472de1692fa69d475b43fc7fae65dc9314634c336c297730d5b0b6afa5cd57))))))))
(br 160
(br 174
(br 123
(ke 5 7 0x638bd65c8512a559af614c48d52dc6146d8cf9aa31a67d6b5b436cd3)
(br 109
(ke 5 11 0x62460d6d06392aaf8eb4ecbe89c9423242a4be87594238828ceb264c50c516eca96516534c2dcd5)
(br 95
(ke 5 6 0x3144ab12316316c1abe32a35a628639aab69aa5cc618d316d31418a618d36259f)
(ke 4 5 0x3245b9460c528cc30c537c624eb))))
(br 178
(ke 5 9 0x1b64bcc1b2628c64cb54e416a9cb0e30ec68afad21a65a56f)
(br 190
(ke 3 3 0x97ada5a55b)
(br 142
(br 180
(ke 5 7 0x2da4286f9c260c69ab657d8507097e284518953145b4b5)
(ke 5 8 0xca8cb989614b68709b628d850549b6c49950bf19336d6d4fc2fd5f))
(ke 5 9 0xc682f4f531ab796957c36c6a56f0a364cc3b2667cea8a930a3225aa72306b4ab631a5a553)))))
(br 156
(br 174
(br 175
(ke 4 6 0x6b4668cf59436cc517b18aac983)
(br 178
(ke 4 7 0xc197d1855645b9860bd694db17d3fc314cf)
(br 190
(ke 4 5 0xdb5cc66aee1b6c4861977564c5)
(br 185
(ke 5 5 0x18618a76b3ebb8da8eb314c31a55dd591771a530d83)
(ke 5 5 0x30e30ec1a769db0e306c486187698abbb4a1b630c27630da161d85)))))
(br 190
(ke 5 11 0x16d5b5b72f6694b98b9b3258d6514a61430c6d88b8db5941862f5655dd571a52ca2d55f)
(br 194
(ke 5 9 0xa925e5dc678ff1872b261adaad861887ab61b6564c7ae6b2859461ae661d63)
(br 172
(ke 5 8 0x57ccd264b7664d69ea2f43143d4bd69460cbd9730bdae6d298117b09543d99594674099664f55b58d)
(br 173
(br 192
(ke 3 3 0x2ca2d55f64428d83)
(br 196
(ke 5 6 0x132ea8518db3d57b1b661c75583332b2858d2f09560da5)
(br 210
(ke 5 6 0x173326b2a5e1fe30c2f4e0adac18c32cab997f19f61cdb0e296a2f591)
(br 206
(ke 5 6 0xcc8db0b9aca978bbb3e5ec70aca3f47ab0617a2a591)
(ke 5 8 0x2be5ccc3863d9163c768c30bb1866d830d2f1b65e9ea0ed664c51995956d)))))
(ke 4 6 0x57c3dd650f519ecd95f594db0c35dd57))))))
(br 157
(br 174
(br 185
(br 211
(ke 5 5 0x2eda51fa51abe3f4cb9d63261767e86ab4a7b85f4539d62ed7b)
(br 189
(ke 2 2 0x35ace8d5)
(br 206
(ke 5 7 0x18636c355a50d29d6b298a21e32e354f72dc2ca648d53f45655f)
(ke 4 4 0x30e64cfd352449653262a5972d6648ab3f4f7))))
(br 175
(ke 3 2 0xdb43c564eb)
(br 189
(ke 4 5 0xc997d0ff61ca316960c62563)
(br 195
(ke 5 8 0xb28b2b0a12a6a93e30c4a8cd1b61b6c298a06198a5f8db2cac4997)
(br 203
(ke 3 4 0x6196b2c628d0f)
(br 210
(br 173
(ke 5 5 0xb4b3ec1b3e60ca360ccb67c6da1e6283258309530cfd)
(ke 5 6 0x62d3f6159330a87b0621e61ad606a5a343d855dc62563))
(ke 5 7 0xb71462fc56cdb314315855a42b6629855f4186b49852fa354fd)))))))
(br 178
(br 189
(ke 2 2 0x30a5cd59)
(br 175
(ke 1 0 0x163)
(br 169
(ke 2 1 0x3dd69)
(br 159
(ke 4 8 0x15b30a5fce132e1c2c49730a33f45a4b7)
(ke 5 6 0x58c58da516360410a759635cdb75a4c098731430ec29633f55b)))))
(br 180
(br 126
(ke 4 8 0x56c2fa618c3ab66192627c558b715b32585)
(ke 5 7 0x694ca9711c2d2ab654c3ad5f07aab6be8629892f615e70825cf557d85))
(ke 1 0 0x17f))))
(br 163
(br 174
(br 106
(ke 2 2 0x12130c97)
(br 98
(ke 5 10 0x16d56c9332e312be8d31c533a3045f58969430c758d369c4715727c30cab8eb57c3065f86797d34d7b)
(ke 3 4 0x30cb6aeece8955a595)))
(br 182
(br 159
(ke 3 4 0x9314618a6d9d62fd73)
(br 171
(ke 5 8 0x1692fc618619be34d590d336c1b62a4f516ac885a8c528c36ccd)
(ke 5 7 0x54cbd8578ce9a6186628b55cc2d5833ac314df06d98634c674cd3d569)))
(br 180
(br 202
(ke 4 5 0xbd8d3254951a6625911912d51d)
(ke 5 9 0x5a8bf8608699d6d299d042b4a3059917a0e17549519ace8df3151d1590df5fcf5))
(ke 4 4 0x34d57069abe314c355d7d))))
(br 109
(br 174
(ke 4 5 0xc5595691468796e18ac3b0616e59573)
(ke 5 6 0x152b686a97328d73146b4a3a18a3263ace15955b0a31b35b559))
(br 181
(ke 5 6 0x2bc2c6ae96e658316ae9632dcbb18333ec396956c5b4b28f75cc1c2b4893564ab)
(ke 4 4 0x31665ac6ae8aead216328d65))))))))
(br 98
(br 162
(br 144
(ke 5 8 0x674b75cd1d05ed595cc8d08d33c1592848d30c528d5)
(br 109
(br 185
(br 172
(ke 5 8 0x284658d504c9d6ce9713b46a839afa254c116f0eb674c9aca3826953909d10a28c28cab8c7674e1)
(br 178
(ke 2 2 0x34ab8913)
(br 112
(ke 4 9 0x9d31e58ca9b0a5b4255391395f4ae94617d4e4c7)
(br 156
(ke 4 4 0x16f69c5f59b16d2fac7953)
(br 101
(ke 5 9 0x7eb0a0853f46a92eb897d1e41462c932304264304ed1aaae85055b2ae63c47497ac654ca9)
(br 211
(ke 5 9 0x17d2fa6a90ab8b8232ad499919f16f5f55b0be8b89aab1ada2dea984c99f1da3555d)
(ke 5 8 0x724b792f326c795d19b5bcb59970b897d366b1a5e1b32e2b197d67dd3)))))))
(br 178
(ke 5 9 0xd2afe5bc675871e4609a91422645f559574182285872facc8c98b1b16b8830442b321e56d)
(br 157
(br 190
(ke 5 7 0x1595fceb21e13a47557272264cfa5e382bf84ba3a30d63)
(ke 5 6 0x21e58cbf8bfae2272c2ac62bab58b1ae2c386145d32a2c61e4d519d38569))
(br 171
(ke 5 6 0x31e6991d11327c58c5749d30d7d17f04fafac9ae254ca92ba65427c61afa0cb5fc3049f5c50f)
(br 101
(ke 4 4 0x5bc8d8b5a7e5fcc78deb185195d12f58d0f)
(ke 5 8 0x3847093958d852b630ab589c9532d2b786994712f272b1afa0975f559))))))
(br 137
(br 103
(ke 4 6 0x5085793e142ae9714ec5ed7314a548c7)
(br 91
(ke 4 9 0xfe65afe63c878af13e31c4a95d)
(br 85
(ke 3 2 0x31c658af22cc3)
(br 118
(ke 5 6 0xde27cb98bb63d7d55ca993b37c1aaab97e0a11c4c3)
(br 82
(ke 4 5 0x12f5ccc71422648b12a618a9)
(br 97
(ke 5 9 0x15e2721b44910e469421164e8468a11c42347904b13e4c895)
(ke 4 7 0x4ec2ae6093e5746f2e69dab224ca38792bc4ecbb)))))))
(br 151
(br 84
(ke 4 5 0x32cff5cc67ac607fae6b1ae22a633d6d)
(br 74
(br 194
(ke 4 4 0x2a62b2b98eb3845ccff2f66953b30d63)
(ke 5 6 0xd4b4ad88b9b3ab28acb2ac58d515633a5cce107130d6915331617618e7f8c35cd71))
(br 194
(ke 5 6 0x2da5bcb58a9ad25cc3b46a92e1321ed7305090f32c9331d63)
(ke 5 7 0x17d0995c454d6d27c2feb298e354608388da498a113227573))))
(br 172
(br 185
(br 69
(ke 5 9 0x7f0992fced1863542646653933c3558514731ece86a851b32574cf30a30ca9a7215e31e7589d674e1)
(br 194
(ke 3 3 0x63c7092a1c25ed7f)
(br 184
(ke 1 0 0xd5)
(br 74
(ke 5 6 0x1775744e44e5cd664765950759fe578a318e708c308d6959d)
(ke 4 7 0x1c15dd7d0e12842756b15d15d5acb709933c66553)))))
(br 180
(ke 5 9 0x62c6a98506aa765957f0a118627dc11b45fd5d15b2d6c286192a3859d)
(ke 5 7 0x17f17f704ae97165d7d0c17057d2ca2fad2b1612e6644a95d67463c5f59d09f4ed85)))
(br 157
(ke 4 5 0x17b1c25189f574b889530c28d63)
(ke 5 7 0xd309530c4b99b5b4664beb0e30e5f55d2e2ab80d24999e0f15acc30933fd73)))))))
(br 142
(br 160
(br 90
(ke 3 2 0x4a9322a4bf)
(br 180
(ke 5 6 0x28ce113e518a128c4fb2617ab78bb36c10aea85089561583)
(ke 5 5 0xb6baa33e5bcdb3ac5190a5f455654509465b45b45b5ad21563)))
(br 159
(br 172
(ke 4 6 0x60d5f24c24d690bb64c34ac2ac62da694a3)
(br 180
(br 177
(ke 5 6 0x6d96b1fec49a532a9d8b71c1189654d28c4b5a508cd)
(br 185
(ke 5 11 0x1fe18128ceb0cb10e25cdb28c3fcab1831965789d97ead89d976334b2957)
(ke 5 8 0x28c908cd68c302e298956da518565457d6d0a32daa386955b59583)))
(br 178
(ke 5 5 0x28cc186d8c1b62b98b999a5a98134a3626952f1733355f)
(ke 5 6 0x6d9215cc24d570930ee34a46abe0b75cc2d58958c56c214db56ca3ae658ca3))))
(br 155
(br 172
(ke 5 6 0xce9d6cf9d6cead209f695930cbb3a073675a55bc2f56309f0c36f557)
(br 171
(ke 4 6 0x9098f242ceac25f46689097d19a65571)
(ke 5 10 0x1be5bd4705e8bf3ac28c61af65796f30c2bd930bda42b99d61466f8d351d69054ac26155316916954d71)))
(br 163
(br 180
(br 111
(ke 2 1 0x6a89f)
(br 105
(ke 1 0 0xbd)
(br 102
(ke 2 1 0x584af)
(br 75
(ke 4 6 0x5bc8533ade8b517a7589f)
(br 87
(ke 5 8 0x254236498379d63fd7328c558458632fc852de2de254c3)
(ke 5 7 0x4596a10a518b9b3a28cb690a2de1b6384850852f5a50952d4eb))))))
(ke 5 8 0xeb2c255c55cc19211216b58158424da557c5bc5b5575f45ecb997d17b69559))
(ke 5 9 0xc48beac20db2beb0aae2c62546484b9b61425eab617eaf9d637c2f46d8cd55d69)))))
(br 174
(br 157
(br 109
(br 117
(ke 5 8 0xcb9465190e29cb18b2ae69f825d893fc2c6c497e30a54d5f)
(br 93
(ke 3 3 0x614c293ec393f)
(br 135
(ke 5 9 0x2ca389c2324a313210a0cf10e518ae13e399420c9142cb851ab64b857cc3aa65489d)
(ke 5 10 0xb1860ad27e8bf30ec18b4ae61565a4c3843865d4129d7328c0a3505832d258cb992e9f827c9718728d57))))
(br 102
(ke 5 9 0x9530c2b246942618a927c30cab0679472b2ce8aca72584e1045895384b709515232cff)
(br 137
(br 103
(ke 4 4 0x4f8af09b2be4d9be28ca9)
(br 111
(ke 4 6 0xc595b2346f2be56c8b159354548458af8a95eced)
(ke 5 8 0x22c4b9862ec13e24c9f28cc31762fc22c5189d2dd0f055cbd8a127c43c8b30caf)))
(br 172
(br 81
(ke 4 5 0x62d375ed8b55d7d33a61467573)
(ke 5 5 0x32649a7eb498557d5f32eb99d637d8532e5cd7b061b2e0d61165f89562d57))
(br 95
(br 193
(ke 5 9 0x16369c9c98928c37d6904a986878ce9853127581c44a96328c42812ad290a759c22d26157b)
(br 207
(br 97
(ke 4 5 0x1462491615e4a8759321163c84e48b2f627c9d)
(ke 5 8 0x17b1d6239923d8b99633fc6784687b0ff254e113e3465cc93))
(ke 5 6 0x61cbb9462eeb0af65790f146c59865dd0f27e61c5dae634e5cd63)))
(br 111
(ke 3 3 0x324a3afa4f8ed)
(br 127
(ke 3 3 0x952bc5b8cb)
(br 74
(ke 5 8 0x1c43989f13a25c69429d973ac29d3f10f2ec3ac24ca38b7384af)
(ke 5 6 0x3b5411d6648b70c91852dc61a1e18657843cc30658658e2879873849f)))))))))
(br 159
(br 193
(br 185
(ke 5 7 0x654eb30267c32d6b0a30933ac399b61b62823acb762c594ff)
(br 178
(ke 4 4 0x1952b62b6b19d657cacb0a39a614ff)
(br 192
(ke 4 5 0xc4adac384fb36356af82b6c4b8a32569)
(ke 5 6 0x4986dac628251824d9d1465796928251849b165088d61ca09465659d15f58cbd))))
(br 177
(ke 3 4 0xd39b624c6db12af96b)
(ke 5 9 0xa3926196b58ff0cd96b0b2946a098736cacb2616e3fc654b08853849cb361feb295f36c33e659655ad73)))
(br 155
(br 171
(br 169
(ke 5 6 0x898df44c24ca330c6681464fb2e32e32e61afeac8cf)
(br 175
(ke 4 5 0x11312e5e895226508cd674c30c30c322c9f)
(ke 5 7 0x65cbd98631c1166197b2fc30c931a62f614615e28d5966ccf)))
(br 185
(br 189
(ke 0 0 0x0)
(br 156
(ke 5 6 0x564cd8c2b4a67d595dc56553049b3eaf86d59734a57d7d)
(ke 5 8 0x4845f863863b3a2fc6192a5b9c53ac1566a98eac8cd38432431d531592426186185098e7085f8c33fc73)))
(br 192
(br 112
(ke 4 7 0x2c62b22a62159d564bd3ac6686755931c564af)
(br 189
(ke 4 4 0x4598633430d210af0c32f4a3)
(br 169
(ke 4 7 0x192e29851c544cd68af9263122644f97a19e37d59)
(ke 5 8 0x3247f8d319ebb817abb94624d9b31214232ace8bd132584c498615f5649f))))
(br 94
(br 206
(ke 5 9 0x618579d648456ca39460a314222cc3564146acb265fd4730e5c4af96b0e15bcbda260a1564d3)
(ke 3 4 0x7f9466158944c69953))
(ke 5 6 0x4a92130c5ecc351ccd1d65bdc31a6ac84984f99b28d930b7ab251d13)))))
(br 156
(br 171
(ke 5 7 0x2eed099f30c3355f5f428ced0cd33c57c38a618cf5cc6d57d56436aac95330ee2abe2beb28afafa624db)
(br 185
(br 172
(ke 5 9 0xa995f34a5ec30ccd977705a567c11ad299e33ab28a9b6a2fe54d85)
(ke 5 8 0xcd8cdaca618ed16ebb97d0ed1865bd831c53063aacfabe1771e4e48cd33c62cd499911361553))
(br 178
(ke 5 8 0xc49a55fcb79b6306306c396e0eb36cc1abe5f458d59)
(ke 5 8 0x685412f4af8c19da0bd2de2854136c695872fa05bcdb66c36cc3b0619e30c76aeead8c195957d9d))))
(br 160
(br 109
(br 178
(ke 4 5 0x3f4759921a93f4710fd10a4c8a3)
(ke 5 7 0x23658c4b8a30852c6549962de32c99714c299516318e659422c6146284eb0a131ce15cc284bd))
(br 137
(ke 5 8 0x32c508e25ac7132c384855cc32d8905099617e28e518c73843b4a967428442aca2ca3ac99)
(br 193
(ke 5 8 0x558c35cc5d8b985b95e518b199633ab282bc6f8b293e5190e0a32dcbf)
(ke 5 6 0x851c2b9ac6548850853859f1870e167d7358c9315e2be58d65))))
(br 171
(br 175
(ke 3 5 0x2847089322634c30d7b)
(br 189
(ke 1 0 0x17d)
(br 112
(ke 4 6 0x27ca30a333c5f85f9d62b22fcaf04eb125857d)
(ke 5 6 0x6d97d1a624c2fa5098614613a28c4598630d5917e36c30d135f49f))))
(br 192
(br 189
(ke 5 7 0xb683a99d284c317a34d6918317e34d7d0d30c36755f)
(ke 5 9 0x33e624a337c69cc49d63f57d06919237d690df1d634d5f17d0909426193e18328c624ac8953ace1))
(br 87
(ke 5 10 0xf26189f2ee34cc98668bf5ed9d0458cd2b2ce9c2b497d)
(ke 5 6 0x4c8af90a1424b8be9522fceb2f62c2b48c9b3a518d3)))))))))
(br 126
(br 182
(br 109
(br 163
(ke 3 2 0xafafaab973)
(ke 5 8 0xb194164cb98a097358d3f0cb13eab814642a7e55d650ad9852ae4c86045d1632aebe9529c953))
(ke 5 8 0xc357c855044bca92ae193505530a951cc90c915f0ee116ab9864c84bc2fc792741e4850bf264d5))
(br 178
(br 151
(ke 4 6 0x19330a146b19b69f8ce9ad50413961cb496f61553)
(br 102
(ke 3 3 0x17114a3044fca1)
(br 109
(ke 5 7 0x5cd8556c58caba7630aa98ce9732e22d25cd854fc16f5cd3f6b44fc428bb27212e27d931615bd41)
(ke 3 2 0x13f28d3f27d83))))
(br 176
(br 202
(ke 4 4 0x2a62769f9922824ecdb2a57d)
(br 206
(ke 4 5 0x67cd68f2157324a913f6144fcd5)
(br 210
(ke 4 5 0x58d3f63cc097d06b53f36d3b)
(br 218
(ke 4 5 0x28eaba826495233e60d8524213b615ad)
(ke 5 5 0x6da7e43cdb6b4c1ad29d9810c92c69dae261414728cdb2a57d)))))
(br 190
(br 156
(ke 3 3 0x17336d7333261563)
(br 184
(ke 3 4 0x6d96917358c9d957)
(ke 5 8 0x15b30a6da760cb25eb78a12e6cc86d95217e4bdd558c284b1ad2a0814261827c519426dad22a547)))
(ke 5 7 0x4bc6245d9b6276196af93b56ccaab65096336d3f5a425e10f64cdb5a553)))))
(br 178
(br 160
(br 234
(ke 5 6 0x64c6b5733064e41b42bec290ab49ad6c485176b996d1392d563)
(ke 5 6 0x1ad58cb7b5a674b78519beb48664b19b635a5e9d619925471384b4830d69284b5))
(br 157
(br 93
(ke 4 5 0x4fd0f1b69fae661c6145e9595a45a55f)
(br 171
(ke 3 2 0x6d97a89959)
(br 159
(ke 4 6 0x312c1b6aad92e6256918533ac38b1abe1d636d73)
(br 189
(ke 3 2 0x2d25cc5fceb)
(br 177
(ke 4 8 0x2d2ea8c1272694695893ac6f86099a0ff254b5)
(ke 5 7 0x6142be6fad2bf95f1be2b6d58b495964ceb17f15f3ac56d0f60437c37c37d5b5a587))))))
(br 171
(ke 5 6 0x19336cac91344cc32b2cc830ec5b326d8ea8852f539)
(br 159
(br 175
(ke 5 7 0x173234bb11a60475b060eb2356309316d60cb1b5618560d69)
(br 177
(ke 3 3 0x18531225e87973)
(br 172
(ke 2 1 0x5fdb5)
(br 185
(ke 5 7 0xa30a36b4b58398cb1b69782ada514663a5e1466acd69b660cff)
(ke 4 5 0x2d2c38931855a41cc5d9b6c187f9933065a4a3)))))
(br 172
(ke 3 3 0xb18cd5cc5cda5)
(br 175
(ke 3 2 0x4ab06cc9b633553)
(ke 5 8 0x67b0a978bfaa60bd56d830cf5dcb7830c6faa62a66d8bd61cbe8c38c18c39b630a978cf56d73)))))))
(br 94
(br 76
(ke 4 5 0x5eceb146a38ea8ac89f6953f7545196334a56539)
(br 100
(ke 3 4 0x1594fca090a13f69561)
(ke 5 9 0xac9d67090a08b21e4298907d4e4b997e458eaa1e21cb19852145d0db13621e4288b1a4a9)))
(br 101
(ke 4 6 0x17357d2f4fcac9572a60a34fc9c8b8ac65bd41)
(br 185
(br 66
(ke 5 7 0x19e548a99d6608eb2ae28c9c8a936c1852dceb0eb2fc8b)
(ke 4 6 0x27233cab95305490e272b196a054a72ad95969493))
(ke 5 6 0x19927d1314630c2a4db0c390a30c5aae218915f55d3f2822b22b655ca94e493)))))))))
(br 80
(br 162
(br 126
(br 109
(br 178
(ke 4 6 0x1026446196361c674c8ae625e5cc58d0f62d99)
(br 174
(ke 4 7 0x2e6ca93b0c162c27d7d16c5f4bf90e2fe65563)
(br 180
(ke 5 9 0x4085d322e282e8978aa1b57d063d0f25ee2b265f45d176cc84ab2a2a618667d7d17333a62c254c365585)
(ke 5 6 0xa9b1e6556f16f25c3fab6be82e6a9b0ab585d95319530c5bc7052f5f563))))
(br 112
(ke 5 6 0xf72ca4f4abb36cdb22a9ae614ab298e1654bda532a614c8a7a6181029d95328ccb)
(ke 5 9 0x9eaca2a6332c39776842356915d332295653221772fe5ad3b6153d15305d8a5614beac60da205654bcc3)))
(br 112
(br 156
(br 178
(ke 3 3 0xf725e5dd995659d)
(br 172
(ke 5 8 0xc28bbb165fc31c4ab9a7159934a33aae825eb189d31d855cc6657d)
(ke 5 5 0x58d7d1532ba2fab1b0a2958515d6745758d0db5f573)))
(br 174
(br 86
(ke 4 5 0x15e32c7b8811862c667ab25193d)
(ke 5 7 0x19e2146384299631616f7057327a618b29165199e5cc8532c5dcd318eac8594b73dd9d))
(br 84
(ke 4 4 0x6d9961b6ab8b1865aa64289785f4cf28cad)
(br 206
(br 183
(ke 4 5 0xcf196614638ca97d30a61895)
(ke 5 7 0xc7155a5204368564556144e89517325ecc840946658d3040ad22b2b99652dc326ac97361485))
(br 194
(ke 4 7 0xb191636d7331e678698569466590a0f72b56f)
(ke 5 7 0x6597d204d32b4978c35642046995a398e299134a654857044bc568b499121599))))))
(br 105
(br 103
(br 205
(br 84
(ke 2 1 0xae97d)
(br 144
(ke 3 5 0xdf15937cad33abe977)
(br 109
(ke 0 0 0x0)
(ke 5 7 0x272c283c4c71b56930a6f885564b28614df6648108117b18eab9655742725a89e9021e25bc6f9865748b))))
(br 231
(ke 5 8 0x2ba1915bd852f659461ab2664a98ccaca2a45dd5d5cc38a6758f061ae6a39530f75dd69)
(br 257
(ke 5 7 0x5cd735bc908b9b325ec5cd5d0d2ae65ed651574756350437d6563c5ed470675c144d6f1215dd7d)
(ke 3 3 0xf52de5956f28e5dd73))))
(br 109
(ke 5 7 0x62d5308766c619592d2574a99655bc5f06749cade5b8bb16f3047f)
(br 97
(br 135
(ke 2 2 0x5ccbb96b)
(br 111
(ke 4 6 0x51cac916a3851902beaae08755d6b0ac8da20565)
(ke 5 7 0x2baac93d15a408b730a254228955648b8b796e2de255470f15acaf)))
(ke 3 2 0x16f474474af))))
(br 189
(br 91
(br 178
(ke 3 2 0x30c815cc5cd5d)
(br 180
(ke 4 8 0x38ad297d204c884a8e2902cc87bb3a61430d5d)
(ke 5 10 0x17746c568b19022c6619471855acb7afa2faae8ac858daf28e63cb7afa57573)))
(br 70
(br 103
(ke 5 8 0xaf58c619736642fa9c94633a2fa569022264f45cd59574675210a32e644ca9)
(br 97
(br 185
(ke 3 3 0x44c954bcac921)
(ke 5 10 0x3822d622c6f336aea261824e53d1994bc2bc37d5d28c2b4811992ba5a495055d9d5f521))
(ke 3 2 0x1fe2ac5ccbb)))
(br 103
(ke 5 8 0x51ac644c18e2ec832cabe92f0ac95ecda262423c42aecd98e2ecc30810de20ca326c64573)
(br 127
(ke 1 0 0xc3)
(ke 5 9 0x9f32cf11763366396f25e2d62d2a389d96b61c48451b366f9860c737c658bb29413a618c72ac2aca9)))))
(br 203
(br 84
(ke 5 6 0x3b56358ca32e6678b711313d3b45baba10a05d6646657d304db)
(br 178
(ke 4 5 0x16a1b6aeb166646195d254664d784295d67481)
(br 174
(ke 5 9 0x61ad230cbb8cea820f71549f12aca8204c35f4468ed)
(br 180
(ke 5 6 0xc111a4a8ca8ad204c28c30855cd590bb8ba2359909f2559d)
(ke 5 12 0x5bd7d16b6640977346392e12e7b8be93a12e5186590ae090233a4aae60cab3ab9a42ac85ad592de58d85)))))
(br 178
(ke 4 8 0xd58cf4bd9d5cc58d3d322cc86a59d08162d5d)
(br 174
(ke 3 6 0x14730dc533a2647688d)
(br 172
(ke 5 8 0x18b0c5afa7049910a658f7332ceae640843d6b1af58cb985cc85205851852e64a8474428c15cd21)
(ke 4 6 0x40840afa4c8c298231e5dc61a725a563)))))))))
(br 178
(br 197
(br 156
(br 175
(br 102
(ke 3 3 0x6f94a3fc2acdb)
(br 158
(ke 5 6 0x15d18634e4ab520ff1b644b322bac485a9a52ba624bd)
(ke 5 9 0x25cbd17f2ec618ab18218235269aa6176679b61533ad2f)))
(br 160
(ke 2 1 0x6d963)
(br 171
(ke 4 4 0x1a66dafa2fa678be9860e166587)
(ke 5 7 0x186cbade21ed2ab25dd5d1595ecc38df4ec2f6acac617f17363d0f0db1a637d8710f62553))))
(br 158
(br 96
(ke 5 6 0x1d4c31b457c95199624332b495f312ae8565a52be624bd)
(br 126
(ke 5 7 0x699c215669cc90bb1fca52ec8919a2bad39b62ba6184bd6318754ca3)
(br 196
(ke 5 6 0x2de2de87b565bc6fad234a2ec6faf655c55c6956921e37d5d)
(ke 5 6 0xb70855a4a98b4abe15e2de618cd17aabad287b5257ccc83890a09543cb49876955d))))
(br 171
(ke 3 5 0xbd37c648bd19e30d5d)
(br 160
(ke 4 5 0x2de1fa4bd6f57d9918533ab486d8fd12a28d5d)
(ke 5 7 0x25ea995f0f716961cafaba2b257cc919e1fa6187e9b66255d43c57cdf)))))
(br 215
(br 160
(br 175
(ke 4 5 0x9ca7ecc96918327eae86f95d272b196f)
(ke 5 7 0x678c32725a98d0855743ac3529c84e55d1c4c716a708b984f5992045ccc18cca7aae86f95d30cfd))
(br 158
(br 175
(ke 5 9 0xd69fa55cb196f3f5990fd1beea84ed696242dec89691a76646098969417d6649734a9c8c28d4b126655d)
(br 171
(ke 5 6 0xc497a4d8c31390bd304c49a638a624e10c31a9574fd)
(br 169
(ke 4 5 0x187332b19fa4e461d5d087b3257589)
(br 177
(ke 2 1 0xd295d)
(br 196
(ke 2 1 0x10f5ad87)
(ke 5 7 0x3c260ad243c61cbb8e28c09fab5aba3c2d2ab22ba608aea723f56f093070aba3f43ac9360d3f))))))
(br 157
(br 194
(ke 5 7 0x31a43c30cb75657b0b51592bce11932bac48b495d3f46055f)
(ke 5 7 0xe24b91a608b51733129c8af9765e8a98fd2f65ccafb5a0c112ad497b2be5655d))
(br 171
(ke 3 4 0x18933d5d27e30c62591)
(br 169
(ke 4 5 0x31ab99896ccb99632b261d85)
(br 159
(ke 5 7 0xae860d5f19330658d5d6140fd57c97312c88b58b72ac658bb1b61d560dab05d9ab4bd9957d73)
(ke 2 2 0x5ccb1985)))))))
(br 206
(br 159
(ke 5 10 0x334aeabe32231cfd3243244395631c608c294a7e95f36c26c28c8d3fc1b63124aaba3d434ac18db57cb7)
(br 171
(ke 3 2 0x5e8db2f5135753b)
(br 157
(ke 5 7 0x61587695135dcc395f5745758d30e3f55b1595fcbb95f5a43257b)
(ke 5 11 0x31a9c85ec36da5255b931225ec28668c31873fc6d8cf665390fd5a55b0c91b62555d0cb98f5cd59))))
(br 200
(br 196
(ke 2 1 0x4eda5)
(br 126
(br 54
(ke 4 5 0x6d9922bc5bcab1ea37d3d2764bcc3)
(ke 5 6 0x1863242ed634bc4bd5356ca09530c92c69fb322b6302a993f61459))
(ke 5 5 0x5a42548558d4115f0e12153f15734a4fda52be5a5733844f4d3215c5)))
(br 158
(br 203
(ke 5 9 0x27228d992aec38609391fa87969312505693021fa879a9187624a08df19eae8ea9693126955f)
(br 209
(br 126
(ke 5 9 0x5bd9b33236d0f13ec08cdb122aedc887b4a504614ae8aeb12af824d99372614c089f1b362587)
(br 96
(ke 3 2 0x2f62dc3255f)
(br 156
(ke 4 6 0xc493f312af9874bc61cff21e14a3fcdf)
(ke 5 7 0x15f574505bd30e10a385690d36644fcaf987694694c39812ae2aecc86f98757589))))
(br 196
(ke 4 6 0x15d2becc96930a30eae95f6ec615a9)
(br 126
(ke 5 7 0x61c5a8a52be25e61b32332605692be2d5692be74466d816155b19b2be505a9)
(ke 5 7 0x1851a561c6955f2be63da530e1a6ccb665ec6cd8710a57d85714332614d4af6694c1)))))
(br 194
(br 151
(ke 4 6 0x13f1734e5732de5a4c3aa657c57d41)
(ke 5 10 0xaeb365cd3f13f5a45bd53139504af9890c3a7e30657d416ec5bc9f9416b45cc9d8b499b4fd59))
(br 185
(ke 5 8 0xc68c498d2f4635a9504a9baa6645a49c89fb4a664aeb063523662c697a822d29d9536b44e559)
(ke 5 8 0x15f2fa654d28604c1b8a5eda90c395f605772be5ecc195d6a53909fb32574fd12f3524ed89))))))))
(br 122
(br 194
(ke 4 7 0xc33f53b5a55b2a60bdad29d9335645bd41)
(br 190
(br 158
(br 76
(ke 4 3 0x8128d8d25cbd16316f57cb5)
(br 56
(br 84
(ke 2 2 0x204768c9)
(ke 5 9 0xc68bd93a0c3abe9095f2b2f698d13ab7813aafa42bd84e98d1a6abb8a18e2ec5bcb71a633cb5))
(ke 4 5 0xcc892d298d04b9025a85b93a1b656ca9)))
(br 160
(ke 5 8 0x2f4f2ae6cc96912f754c8b121b67eac60db25e67467589322cc833cdb34d5b)
(br 172
(br 189
(ke 3 3 0x1a51be6446453b)
(ke 5 7 0xe099914719957c5699a18e2d2664c0abe4e89db1a2de4ccb484c9932de5e933242cea6e4eda5))
(ke 5 7 0x156674bf99e30d210d316a5e93733c6d8c599d30c5eaae17a9d84859d0db2f55b))))
(br 172
(br 156
(ke 5 5 0x66d6f0cf5dc32267af62de5b8c89ad17b69414a618db6655f)
(ke 5 8 0x57c634d318634cc8ade5ec18669aae10a10abdad210a6941c4c35bcb48c5aaecc98d57dc5))
(br 180
(br 94
(ke 3 3 0xda5b98e12497)
(br 226
(br 100
(ke 3 2 0xfd55c6655b)
(ke 5 9 0x2ac5d83f58928ec487eabe56c7505502a93e5ec751c4c316f16f1d4429472dc1b65d8ba0ba624cf))
(ke 5 8 0x19931a6946958923464c1b54716a618af9b628e67b1258dad)))
(ke 5 6 0x2d6c484f8b5986c3aaeb1b36b599117f61c6256f54c1a6c497b0df3f55b)))))
(br 194
(br 126
(br 180
(ke 5 7 0x25e30d5b18f57c3047088516a9f8ae92a304db19209556cc34ec4dc2552f12f21553)
(br 158
(br 175
(ke 0 0 0x0)
(br 177
(ke 3 5 0x1be5bc8798f54d81)
(ke 5 8 0xc32febb82a6428324854ed95574c399263c61cdb2b60b554c4a9865756f054c69b0e2a66195d6056b)))
(ke 3 4 0x36d3b27eca97d)))
(br 158
(br 197
(ke 4 5 0x5649c8aeaa6b797b2d65a58915d0d363d5f)
(br 215
(br 175
(ke 4 5 0x13b27e5bded13b7144ed89)
(br 169
(ke 2 1 0x9d98f)
(br 172
(ke 4 8 0x276b593b27e58c4ed7b2dc604e113934c34d8f)
(ke 5 9 0x352e2a7626ec4af658c624b1aee302b78b1ad638a62569))))
(br 224
(br 66
(ke 5 7 0x5756b2dd830eb54c2dd6365c2d6c08575c54ed7b04099e36cd30a9a7663d5f)
(br 82
(ke 4 5 0xe1132276af9c51c2a98bbab216ab1a7237a2d589)
(br 196
(ke 4 5 0xbdb32af96a13b57d692a615e32d5d)
(br 58
(br 175
(ke 2 1 0x6098f)
(br 96
(ke 4 4 0x11d54cc334c63d591a52d234d5d)
(ke 5 6 0xe12bab4837d3b2b6bdaa64e9c25b8c32b454cd31531324bd637b42eeac870ab60bd4dcc3ac657539)))
(ke 4 7 0xb79632d25ac6087fa723022d6b193954c63d5f)))))
(br 156
(ke 3 3 0x1595f5630e156c61d5d)
(br 96
(ke 4 7 0x13f1a6adad25bc61d5d12f58ca986f869b1e6255f)
(br 226
(ke 5 7 0x5f4bdab65ad891a62de708cf93b57d6918d54c4ed5916f1694ed5d)
(br 76
(ke 4 4 0x1a658cae97b0b196a34d5f)
(ke 5 7 0x34c5ab2e30c6d16a7095f02aabe384a51692bea996aaf98f15b34d6f075575890a91a657c85))))))))
(br 160
(ke 5 8 0x16f16f1835a55b0851b6139306624e12545b99717a34c9513b33ac49eeae81b6cfaba5a55f)
(br 174
(br 74
(br 157
(ke 5 8 0x1b665d0f1af5ec4f93f2dc21430c60caf4e4e13120db3ad5f)
(ke 4 6 0x1374e4e12f61d6afab213e3842f5894fc4dd53))
(br 156
(ke 5 7 0x392695835cc28c6da763a97d034c7507f10a5fce15cd59)
(br 159
(ke 4 3 0x1931d58327d631ee28d89)
(ke 5 6 0x2f4d32b4e12beaf8d31c5385730d367559146ca9591da1d6afab23dc7518930e09f3ad5f36d3b))))
(ke 5 8 0x60434c15e70a760d364d535a410a708c1abe312b186055f3ac608bb16ed282b5815ec5eca35653f)))))
(br 202
(br 180
(br 174
(ke 5 5 0x4288d2157b0c36249099230c5044a9b67e82b29b90a504e1)
(ke 5 10 0x3859d2f665c36c5b90a137675893164a82159d48456c675476451d))
(br 158
(br 172
(ke 3 4 0x27666d7b1c225557)
(br 190
(ke 1 0 0x121)
(br 196
(ke 4 5 0xc32ae62c5bcd1aa6b5845174a97055b13757581)
(br 126
(br 171
(ke 4 3 0x3026496361cdb15d15d61cc3)
(ke 5 8 0x1b661c61a764a97f574b786055d5ac2ee9d8c89970df2deb597f6055316f06f8db196428c35755b))
(ke 4 4 0x2f666ca9941070aae5ec95)))))
(br 190
(ke 4 7 0x14ae0ac61635cdc13f4cbadea095d)
(br 174
(br 66
(br 212
(ke 5 6 0xdb1faa0aee5ac2dd531571a6a385b84a973324898b98fd36d3b)
(br 160
(ke 4 7 0x3dd731b67e83dcfd16e51992146678e117336d9d)
(br 206
(ke 5 6 0x14689af634d3718161c4dc384d091ab98a38678fd4ed77)
(ke 5 5 0x173324fd1b666b0e9d8c39734fd9716e708b77145ccab9a6192484324cd3f537))))
(br 196
(ke 3 3 0xbb1b6ce94131c4dcc3)
(ke 5 9 0x5ec3842dc504e15cc4ed7b7140c96a53b2357b15234c70b3a0a3b3a708d482ed73504db14130cfd)))
(ke 0 0 0x0)))))
(br 210
(br 158
(br 74
(br 197
(ke 4 4 0x5ed3b57d892f56918f56456581)
(br 192
(ke 4 6 0x3dade6189f56c4e5591ad2b25adaf16b35e6b563)
(br 215
(ke 4 6 0x1771a957cb18c49c230c304bd5a53b2b217b5658f)
(ke 5 6 0x2d660d3b1c460870b1e5b88d2767ead22d263c4e5915644ec68cc8ad26a589))))
(br 174
(ke 0 0 0x0)
(br 66
(ke 3 4 0xb196b604af959)
(br 172
(ke 2 1 0xe2939)
(br 90
(ke 5 8 0x15b0485891fa4e55b604304c493957c62c812b6485891c22be5e84bcc33f569)
(ke 4 6 0x1c2ad8e09473f4afa425e85562457c992c64e57d))))))
(br 190
(ke 3 4 0x604fd5a4ae959)
(br 172
(ke 4 5 0x2be4ec8d2e65dcb4b3a17a4851d)
(br 156
(ke 2 2 0x30c6d9a1)
(br 163
(ke 5 11 0xe29cd2ba15f17b5a4bb9995759d3220c14fca315f25d9d1a66a4bd0cead29daba121734b562462581)
(br 159
(ke 5 6 0x2d6624624ceb0613e6daba474c899d5a462caeb126055f)
(ke 4 8 0x2d66846a4b71ab27c6a55f15f5a457d890e12bd5d)))))))
(ke 4 6 0xc8abe55c7055b51c7e9391695057d)))))))
(br 197
(br 53
(br 94
(br 178
(br 157
(ke 4 6 0x2ba55c4e553146c38bd8e15dcab9ee2be574bb)
(br 156
(br 177
(ke 5 8 0xb686b5b957cbd9891574bc5a8a3384c497b1fed483055f16a5eda5)
(ke 5 8 0x376ac95363ceb15316d6ecafb1a2bebd8c795f55c2a6c69573d45eda5))
(ke 5 6 0x5a55f5046aa82b1b4a9eabe2bec4aba564584428c1312ab953)))
(br 174
(br 210
(br 157
(ke 4 5 0x13f182b49131467b8898c30ff28d7b)
(ke 5 9 0x1ec4f8c493960c1a64a8bf5dc51cc31aa1d6cd97731235464d594dc9c8c1a7ece857cb5a6e4e573))
(br 106
(ke 5 8 0x4dd4128e6987b8e1635591ee5043dd3b5a41a69baf60af34d570d348450563)
(br 100
(ke 4 6 0xac895674b09c22c2b697b)
(br 155
(ke 5 6 0x1a69c8f715e4a8a990a10a519c21a63ad5f15f2ee5f57b)
(ke 5 7 0x699892f6312b189eabe6ad411834fc4fd3b2a658dbb)))))
(br 142
(br 105
(ke 4 6 0x27aaf85aaae564a989e867ab29b8c28c2ad258d41)
(ke 5 7 0x9951dc55b45b4a3b4a5a85a92a16e384d513d2825845ed5916954d85))
(br 158
(br 122
(ke 5 7 0x3693216e44ab25b557139564b4b8a12e0b75b53957c58cafb6215f2a589)
(br 90
(ke 4 5 0x51cc49d6af8c4aae54c4e4c3)
(ke 5 7 0x5657b3123ac69abe1a6b48b093956430cc78c7a5eb1b4a0855a4b796313954d85)))
(br 122
(br 194
(ke 2 2 0x31aac953)
(ke 5 9 0x5041125a89f93957c36d5718127e898d31b619e45aaea38c993354d6d0b6939695590b6ab254d8d))
(ke 3 3 0x215572c630cb5))))))
(br 122
(br 178
(br 162
(ke 5 6 0x2d42dc16ecc99ecc8df2e25bcc32642d41be6a91a34cd1)
(ke 5 7 0x61aae2ae5a55f3f4c4a7a1870b757cc30d319a2be5d9b69c84e4b79fa2d541))
(br 162
(br 105
(ke 5 6 0x1aa14737cb78a396e6182b42b57d204a09022dcbe93222ccf)
(br 189
(ke 4 4 0xd518614697ae614630cab)
(br 126
(ke 3 3 0xa330c6d8bb)
(ke 5 9 0x2b45a8bb09b354558db0df0ad23455cb791661840835563344a996e067ae65bcb485acd5186b196ed28a9))))
(br 158
(br 196
(ke 3 2 0xab932af8a9)
(br 156
(ke 4 7 0xbd8d32da698bb186334b68a957c54d81)
(br 126
(ke 4 3 0x302d699957c5bb8a32569)
(ke 5 7 0xab95916d5bcbd8acafa2aeb481a661aaed884b96931a2149d14a0bb214c9152e28699b12655f))))
(br 182
(br 163
(ke 4 7 0x27e1166d8c35f4678e4981335570cd5bc30d7b)
(ke 5 9 0x57c4bcc91a236c33d5f16eac9634e419eb18a316336cb4a820ac98636d3955c57d53))
(ke 4 5 0xa995751cd31475ed590fd5057d)))))
(br 157
(br 97
(br 111
(ke 4 5 0x354b29aaacaca3f48b07520415a408ac9363f545)
(br 93
(ke 3 4 0x4a89d574a28af)
(br 135
(ke 5 6 0x528f11452d427cc10fd28a4e87e9a528c5149513aae8648a53f43f57b15d2dcaf)
(ke 4 6 0x5ec459612b25945754538428ebd88b3f4af))))
(br 109
(br 135
(ke 5 7 0x57cc127c5f84b97605b54c89838ad65fcaf93a54c4fd831ccb7)
(ke 5 6 0x5f8bb11d504499735745cd454fc4fc30e9798f54c2a43f4c124cf7))
(br 111
(ke 4 7 0x28a2a4b29560bb19e46a26bd828cab3f433d5f)
(br 103
(br 171
(ke 0 0 0x0)
(br 135
(ke 4 5 0x9f1591c242aba575772feb294614528d53)
(ke 5 6 0xa28b289f2bca30b2ad22f630ad2a8ac99531cf5ccbd937574f7)))
(br 127
(ke 0 0 0x0)
(br 93
(ke 4 4 0x192ac992ae98f15d4fcb7)
(ke 5 7 0x6a9165f95d34a5faca2bc4fc5fa3a06890a254b7324a30a312f1452fc5493f2dcab)))))))
(br 87
(br 162
(br 112
(ke 5 7 0x2ba13ab998f15d27263c4294a354224ad0d11aa4e82290aceab22d65bc5bc34d6b25565)
(br 91
(ke 4 5 0x44cb99eeb585ccd55645bc44c618d35ad65)
(ke 5 8 0x4f9324589530c528ab3f45b45499e0952642a4cf095354d3)))
(br 174
(br 163
(ke 4 5 0x55c898d3354be812a2153767595)
(ke 5 8 0x1812559d5645cd391925acc3a7ab28b796b50422eb28b299eab87fa7e22609534d3716b55cd5))
(br 158
(ke 5 6 0x18f6144aab212ab29470c321461b2a59430ca50a932557)
(ke 5 5 0x5bd390d2a8e7e87eaae5cca0aca2ca3555717351d6d))))
(br 66
(br 185
(br 162
(br 109
(ke 5 6 0xbf5b4708a90bb34c608a39530eb16534d8f0d28e62d85b52f58cb7)
(br 103
(ke 5 6 0x5aab25685d94a18f28cd10d31464585dda52a45b563)
(ke 5 8 0x6889511628e54ceb2dc595a52de58cb7095354d312f2ec16e2ec2dc953dcab)))
(br 142
(ke 4 7 0x5bd472be28eab95315f4fc6c4b18c2ad2a0965)
(br 174
(ke 5 10 0x23458c399652fcc95045056b2ae16b34c564b71fe3dd370f728226e5195733c15733d3754c59539)
(ke 5 7 0x1fa0c7a72b2b3ab79aaab95905fa5e9f95316919258d411395956d))))
(br 171
(ke 5 10 0x24c3b4a2aa6518932be08128a568b534cb299e0a296a699aa1822fcdb)
(br 178
(br 160
(ke 5 7 0x58c649d61d65d8df0eb12a698698458812dc6796a1fe33ca3)
(br 162
(br 103
(ke 3 3 0xf717637c58ca3)
(ke 5 9 0x384b51532fe43cf758cb7887887b1e6996e2d60b5b0e97ac65d845cd30a51a66d8931465f8df))
(ke 5 8 0xaf8bd90f332c189c9a6af8af8c10a51927eac61d6a98759b6324fd2f657c60aba28d3d)))
(ke 4 4 0x2ba57cafa7e51d1d05a99e61553))))
(br 73
(br 178
(br 156
(ke 5 6 0x619b63fcc11a611a194344a52fc3846196a1462d4cf)
(ke 5 10 0x2d22e697b4a64c5b92e63cc9ac6a28a2aba0b761cc7aa612e575410574eb4f55f15f19e2fd57))
(br 185
(br 162
(ke 5 6 0x33c152678b763c19e7ba5e33c619a67b8d516a5b8b195d384182274db3f4bf)
(br 174
(ke 4 6 0x1aa3247f8af9861d63dcaf96e1165f8cf)
(ke 5 8 0x16a34cd28d29c257c548be92f2be7e87ba7e4bcb51aa3fc51c5a93f2725f855cb533d6d)))
(br 171
(ke 5 8 0x8b30c30d6d27e145304db05f49b5b430cfd2fc2a4cf0f119e2d42fcd534c3546786d8cf34d5f)
(ke 4 5 0x15933caf9472d451c2555969456463d5327e57d85))))
(br 97
(ke 5 5 0x2544e93a3046f93617e4596d51445a8a7e83992a5949f)
(ke 4 6 0x204cf34c1535149f304c49b619e699651aa4ccbf))))))))
(br 44
(br 95
(br 157
(br 175
(ke 3 3 0x55ca39866f965)
(br 112
(ke 5 7 0x1810c8b02b28d28619a55155930aceaf66948518534a9c9891473555d)
(ke 5 6 0xe6624f7113574a2864aca518c35ec12a2f642989574a9)))
(br 94
(br 174
(ke 5 8 0x4f9a52549705590a578469aa1d65482dc951aa698a08c4a7a0972dcd35945dc9f8a3b4a594a3)
(br 171
(ke 3 3 0xb68d52fa1634e565)
(br 163
(ke 3 3 0xb697d0d5565a5)
(ke 5 7 0x1a52daac834d392c62d53d0b1a72505650c316ea0861a7a7591b0b712e24cd30934fd5f))))
(br 87
(br 127
(ke 3 3 0xb990aae965)
(br 106
(ke 5 9 0x12a24c24cd3024a8e46aba1475755714728aac868ada28ab286186f16b24c8b)
(ke 5 8 0x992545a822aca61822cfd0b5384930e12942ba709562ba594c9)))
(br 73
(br 190
(ke 5 7 0x1450a28da4c85b93a2e93907f2646984c9fa2727096a2be594c4957139384a5)
(br 91
(br 192
(ke 3 3 0x1852545a965)
(ke 5 7 0x5147e90a2543549f9455755f282282b18b5a8a10a9caca1ee4e80beb6ae62be4b8731654e4b5))
(br 234
(ke 5 7 0x36c7f0a32356516a57c2155d38430c5ccdb3f42be4a9a62e651c1aaab96557c8b)
(ke 4 6 0x282b99395955f27e51c51d450b52ca51557))))
(br 66
(br 185
(br 182
(ke 5 8 0x1a758c4fd5f2b251cab8b28d52ee51c97a8a19959476a721c2334ab)
(br 142
(ke 4 5 0x1a651da528c514a91653845955f)
(ke 5 8 0x34a709691a55954567428cbb96b0cf57d5f57c7b2d62ac505832dc2ad171413fd5d)))
(br 192
(ke 2 1 0x9e947)
(br 178
(ke 5 7 0xb794508b28ab18899634f55f22e354678db34c57cd28cc98558d3916325e3fca3)
(ke 4 5 0x4fabe758cf08b34c518db))))
(ke 5 6 0x1b6548cd93a274c31b64a8b189f5941164e9aa13a2a4a5))))))
(br 83
(br 87
(ke 5 7 0xb289530c9d89ea2e2ca67aae2725cd39186b294508d1a66aab21260c3255c30953544f54109322d5d)
(br 94
(br 84
(ke 3 3 0x16d27ab195d05d54d85)
(br 178
(ke 4 7 0x1892143f89717631251a721769d941)
(ke 5 6 0x24d8528c28cb512e8e851885272ac875abed287096a9e861830d9d3acbd9462147bb0a3555d)))
(br 157
(ke 5 7 0x15733cb4957324db0f72ac6f89f86f8e628cbb0cd17628cc3)
(br 178
(br 100
(ke 0 0 0x0)
(br 45
(ke 4 7 0x8b1ee36cb71d621e33cd30b99b65d957)
(ke 5 7 0x43cbd96f2ae28c878932dc2d4cf5bcdb57cc789319e69834c9330d63)))
(br 192
(ke 4 6 0x5bb0a294af952324529261265a957)
(br 66
(ke 5 8 0x679a630a34c6d96e1aa57cbb19eb682d4cf0b534c66a3a1a619a678bb57573)
(ke 5 7 0x3f54157ca39532b21aa3fc67aba27ea282d4931a636c19a3486d9aa09d5f54530d57)))))))
(br 62
(br 182
(ke 5 6 0x17a5b8cf33c6f8a097636cd519eac9632a655d6505b9aa36d45)
(br 206
(ke 5 7 0x11d564504abaca17a1be33c5588b3dcb73543ac504cf192b2aba1760bb156474f72dc5a4548fd36d45)
(br 230
(ke 5 8 0x57d892ae505650b496a8e8b2b4a099312b28274b73555d0bb514514fd)
(ke 5 8 0xd29eaac9415f47e98d06d96e2b25da8a04e96e1ee559aa2f55d))))
(br 68
(br 126
(ke 5 11 0x15f2ec6a8af07f58caf95328e25cdb1d624c36cd505f21e1ea3f8af34cb7)
(br 156
(br 174
(ke 3 3 0xb71daa2965)
(br 162
(ke 3 3 0x1a6ac8eaafa19930d65)
(br 210
(ke 4 5 0x1865b8acabe9e97d15f2ca2d56d)
(ke 5 7 0x19931aacb3255d996657356458d415b4f518116d16e2d467b32b297d))))
(br 206
(br 174
(ke 4 7 0x1865144aab210a6692165416e7b9aa276b2941)
(ke 5 7 0x1692aeaf9eaa3861aaeb686aa3a594a084b8df02549930caf0f713a2ca564f52dc08d564d32ed45))
(br 106
(ke 5 6 0x384f71765b87b8b7574574d32ca16e1564e85d97a2d56d)
(br 66
(br 216
(ke 3 3 0xbd4f4b8995)
(br 178
(ke 3 4 0x518eb17633c504d3)
(br 236
(ke 4 4 0x668b7575591455a45151d)
(ke 5 9 0xb4a8a2ed5f15f51cab953282176a2ada0e13345056d17aae857cae98f2dc678a91a62f53d))))
(ke 5 7 0x16d2545198615e4b8613d4b716f19e5a85784b9d62d4bd0a30952dc5a84b97a15d2f4af34c99))))))
(br 74
(br 105
(br 73
(ke 4 3 0x64caf28ec796e16e17d5f)
(ke 5 7 0x578368de25ce11aa36c51cc30a312e5e8c20b7a3a5b85e9b62bc7f0c307f36cbb))
(br 97
(br 91
(ke 5 9 0x2362d4931811ea5d8a304f1ea4585bc8125c2746915f21e22c5197b4ec5145754109313a4dd5915d51caf)
(br 75
(ke 3 2 0x7a8f5204fd)
(ke 5 7 0xa38aea6e579262bcb9857a1e7e87e8eb2ae43d5f09311615e668b50af28ce101c4af3846f)))
(br 109
(br 91
(ke 5 8 0x1e43a8be43c43c7b0de27c0b65e8669853d47f04087610211c630594810eca30bd17c97)
(ke 4 4 0x3dcab4f4548fd2ec28cbd))
(br 93
(ke 4 4 0xb28afaf6648bd9893dd5d)
(br 91
(br 81
(ke 4 5 0x594ac85eaba474bdaba4f4b299226e564ff)
(ke 5 5 0x1330af24cab0932264589e89e99218c4997aae8a98c9594eb))
(ke 2 2 0x28c4288d))))))
(br 178
(ke 3 3 0xa296a5b462539)
(ke 5 11 0x67a72ac9572a6354695471572a6c4ada1c25b46a8294f72dd4515947421430d451451aaab86a8854ed5d)))))))
(br 109
(br 162
(br 91
(ke 5 8 0x355632a60d290a44ab254cbe98f3dc264549ea2a6d3ae610244c5bc204bb2ad65)
(ke 4 5 0x2a45589325c4eca91a91fcc1))
(br 122
(ke 3 2 0xbb5942ed41)
(br 178
(ke 5 7 0x1fab18a30bb0a34ed5d0eb0fd2ec9dabe1c25755916954c30557)
(ke 5 8 0x1361822ec975744f9fa2e65745753b2dcd509d88787e85e96e9f9aaae8ae97d51da5))))
(br 117
(ke 5 7 0x574575476945e8bb47425e8e96e5a8a98b711350417aa0a5eb28649ea12f2dd45)
(br 111
(ke 5 7 0x15e1fa9d96560c0d55742a5452ed132ca5149095629c4daa60a52bc2ba9d9763fca3)
(br 123
(br 93
(br 162
(ke 4 7 0x2dcd133c58d7312a5a42c6b5aba5b8b19fa5b4d5)
(ke 5 7 0xb6ab217333d6926c7e97b4ecd55745cc4bd6930e4e565))
(br 91
(ke 5 8 0x47569033d734e5652fa28e4ecd52ca5589b0cf28e4fc9309528d5d0519a225545)
(ke 5 7 0x2da574a294608d28caf24ca98812ba0fe4f9561464d8a9)))
(br 103
(br 137
(ke 4 9 0x13b1264e4a0aca16ea296d2ba518ab1452a451caf)
(ke 5 9 0x4e452ab2514514f528c498234a32ac58c6697617321e5945157b28c1a22a5452ed2f))
(ke 0 0 0x0))))))))
(br 206
(br 62
(br 162
(br 91
(br 182
(ke 3 3 0x608d135434565)
(br 174
(ke 4 9 0x2656511ab98b58f7226b595934e5dc67ae65ecd5)
(br 185
(br 144
(ke 2 1 0x235a5)
(ke 5 9 0x4020d29a2664f70d2a266d85284093211a68a5eb2843d990409ee294f711a68b4a4ccc98e0adeac8a9))
(ke 3 3 0x6896916544c28d59))))
(br 84
(ke 4 4 0x14143cb9adaadadab98a35f4db)
(br 189
(ke 4 6 0x12f276898a3ae66a8b497333c132678679a24857d)
(ke 5 7 0x18231c294cb1766a814a639fa1fa5db365ccbe91d1991fab29826d812628caf264cf))))
(br 122
(ke 5 8 0x57c34ac1abe9faca2ae9c84fd6550428ebd82fa5da26af8fd0a3ab2504565652dd69036d3f57d8d)
(br 106
(br 142
(ke 4 5 0x1412dd610b756464c634b75a42e6ac85bad2d28e1)
(br 174
(br 137
(ke 4 7 0x36c5d8df4ec21e9d96e15e31c6daae132a0947)
(br 185
(ke 5 9 0x5a50f2dd3b19e27e5dc5b8578cf4ecab3dc9089dab20fd33e9f8324fd504db)
(br 193
(ke 4 5 0x1b6e1a7e276ad8649655042bd47)
(ke 5 9 0x28e6249b95730e51c505773dc9304599324d59025c5da76282b68b764cdb))))
(ke 5 10 0x2f62ae6facab59731ee60caf857a5e18e37c5ccf75953f0af51c2d2b2a821c20c9a7eb29692dd59)))
(br 210
(br 178
(br 172
(ke 2 1 0xb493f)
(br 156
(ke 2 1 0x2555b)
(br 157
(ke 4 5 0x254c1ae6ae9872f61714bc61dbb15b60d3f)
(ke 5 6 0xb9a5e2e66cc9526c4a8b70db0eb2555f60c584f709f0ff254cd))))
(ke 5 9 0x9f8c19d6a38c1a7e564bd04697a5787b85b9d69d89d89f36c474a5))
(br 74
(ke 5 9 0x2c219ac497b17357d3f0afa7eae9590db55c5a46348d3120eb2355d0eb16e70a7616e2ec574c750565)
(br 66
(ke 5 9 0x136b69995b4b71993f53f14117ab487e8aca7eae85b8574c93f470a760ac97a708ff1732ae5eccf4e565)
(ke 5 9 0x5644ed2f1ee60caca7e4e4635991730c95c4fd594a5)))))))
(br 162
(br 182
(br 178
(ke 5 5 0x429912bd732fc61ae6264265912359905ccf7664c1)
(br 171
(br 205
(ke 4 5 0x32215e909a6678909861822a4db)
(ke 5 7 0x698698d35ccc3ad66a8b98a35dc5f4db1215f4b99916fc5f5471735dcc3))
(br 87
(ke 5 7 0x7f8c33dc979c2152305dd191264451b4e1274b5aba3c8851822ba1b4993540679328992156d7d)
(br 122
(ke 4 7 0xd119f2de61a2615a33d211aa36d5b)
(ke 5 9 0xb586d8b72743846891a2a4cf15b36d8f09d31e36cd518f3364bc3dd77054b22a39262eebe921)))))
(br 189
(br 180
(br 122
(ke 2 2 0x2266a8c3)
(ke 5 7 0xa319130c8984e869b1eb98608429a2b28428e11e24a8b70f26a84a8d50c33845b95a1aa25e708b7274af))
(br 178
(ke 5 8 0x16ecc8bb05db3268ae619ec9a5e2e62e65ba261995cd7d)
(ke 5 7 0x5dc7a830d771215bc90986cdaae5ad7d11302bda95ad872765cd5d)))
(br 126
(br 178
(ke 3 4 0x995cc5dd91664644a5)
(ke 5 7 0x12f5cd852fa30c6159f13b2eec8ab60db30d571a55cc5fcc35ac5cd950d51b6cd8b98bf5dd5d))
(br 112
(br 178
(ke 4 4 0x2d6528a356d99564bf9a5565732b6d296f644d1)
(br 87
(br 82
(ke 3 4 0x8516428c795645656b)
(ke 5 6 0x2ba4a9aa114ae95a0955a43555d2146447b93a12a17f25430c79354254428d527559))
(br 185
(br 78
(ke 2 1 0x638c3)
(ke 5 7 0x13b382152439b31d65f875ad22d2698bf2725186a9a65bd5963c1aa4a85185197e31ca515d2a5a5))
(ke 2 1 0x758c3))))
(br 105
(br 185
(br 199
(ke 5 5 0xb48ad99e55b665b84099eac868aca4cab24a8a92d2594db)
(ke 5 6 0x1aabb98628e678db55cbb8bbb4a34aa3b3617e152678e095eb584e55733e1856fccf97d5ddb3))
(br 194
(ke 4 4 0x2d61eabb99e5dcb5b1e0b72bd6f)
(br 181
(ke 4 6 0x37c57afa382b78cf0cf5dc6958f)
(ke 5 8 0x55c0be986ab85b95ee0ade2de1b666cd9aae5bccf5f419ebeaeead8c78d9aee5bd65))))
(br 174
(ke 3 4 0x173234898c35ac64d65)
(br 180
(ke 4 5 0x5d8c12344e83dcd525421481)
(br 185
(ke 5 10 0x2652f0ab226688bb9af37e345bf70cf7266c796f5644bd8d04ab7e1a2b2b221bf3dd850b2ab27257d)
(ke 2 2 0x2d6b296f)))))))))
(br 174
(br 178
(br 157
(ke 4 8 0x32660cfd0bbae6d29892ae312c385cd872aebd95f)
(ke 5 5 0x352b99834fc7fab63129f92a5641833f43255f73d41))
(br 194
(br 157
(br 175
(ke 3 4 0xeb67d0f27e61c67d7b)
(br 187
(ke 4 5 0x22633ccfae67b8cfaf621e5ed83)
(ke 5 9 0x1eeb9b6e6acbd83845ba26d78bd9bf64c5cd9f27e2e60f73f56b1d15ed87)))
(ke 5 9 0x17f60c1d670ae634c66d934dcafab20bb90a254e1095306c485e8899832555f50460c7e98918357d3f))
(br 202
(br 157
(ke 4 4 0x2a45b8853244f92a619fa5cc6192a355134dd7b)
(br 160
(ke 4 5 0xa3889ab65dc3858317e7e99f724e11ee25573)
(ke 5 8 0xad8851aa64cbd84a9c273c4aae66191309564cac95e15912a1a64c95e6a8254c355d3708516d5cd3f)))
(br 106
(br 155
(br 137
(ke 4 7 0xc397f2d64d8ac94734caf89daf621e31cb7)
(ke 5 6 0x2ec64c9319f28e2d6ac8ac8b75dcd317b242bd8d31c257d9f1a5564c3))
(br 157
(ke 5 6 0x16e27cdb3f47087b8fd10f30e5bae61733dc30cbf306bd95f)
(ke 5 6 0x5648995e15e37cc3045ad264cd310a5f97f2be384ad10a1ee4c95e1c21a6dd95f2f541)))
(br 87
(ke 3 3 0x3845e93e1322f4c3)
(br 157
(ke 4 5 0x5cd593ac2dcb99ee15b27cdb0af9d643cc3)
(ke 5 9 0x9c89bab2186bf869b125ecc1a8e0b751d770b7b26ac8c19594fcbd)))))))
(br 142
(br 160
(ke 4 5 0x2b5731a6428950db64d69)
(br 163
(ke 5 7 0xd516f2aeb086aab23264a88534c34cdf121102312668c35ec956541e5a55a4584a5)
(br 157
(ke 3 4 0x254e12ae57c57d3f)
(ke 5 7 0x1aab784aad22f634cafaae2b2ad8b490a3fd7b5955b2b20d2b06b2abe2ca1d65cd5f2953f))))
(br 126
(br 163
(ke 5 6 0x1d50c30f557ce13d4f72f6b9ada27ea082146b4f55b569)
(br 171
(ke 3 2 0x294b699964d65)
(br 173
(ke 5 10 0x9fadaca8648cd36d6d1867a83853b2724a8a52fa042992335690214ab36d3f18518536d395944ecd5)
(ke 5 6 0x7a93b30a1aa615611025299a1d64c8c106d8a3214c94fd65))))
(br 122
(br 182
(br 163
(br 105
(ke 4 7 0xad1a2b49812660df30d572de0892f4af)
(ke 5 8 0x2dc678df5a53f2d25bc2a45a4b7324eb11355c2ad7b17b1693ac1366faae61933))
(br 171
(ke 4 6 0x5645199e37eafab2618549b69c933)
(br 175
(ke 4 8 0x186cf9ab0bd3acc38cfa825bc2ec758db4fc50569)
(ke 5 7 0x1465a58f5cd6f2ee9798f0cd61d5b17359463d414e41b64f8b9a5e2dd3f))))
(br 178
(ke 4 7 0x31ebd89db0e5a4ac8afaae1b62be1d6b996e9f941)
(ke 5 8 0x5dd9f57cd2a6e4cd590d30618bd1929bad2ab8605d517b3344e8b4b4aa3941)))
(br 178
(br 160
(ke 3 3 0xaf93f31a17a29539)
(br 171
(ke 4 4 0x27244c33cd31862f626d3b)
(br 172
(ke 4 6 0x1a50ccae6c99832eed2a725bc5b53f)
(br 159
(ke 5 7 0xb995f0bd866abe648ab2343255f60c6d8933264d821c7f86949532435675abeb98214eb60cb7)
(ke 5 9 0xe1186528ff19abd97b19a60d5f31e43d990db1fec3a7236e57d69)))))
(ke 2 1 0x13f55cd5))))))))
(br 176
(br 178
(ke 5 7 0x55c6b45f55964c7e92f1a56b53f5cc6345cdad5046343853960c4e553)
(ke 5 8 0x6d4604daa768eb1a69428e4ecbd2e6276558bb3f42764d9ee49b12384c997b31a9d8b1b06484b73555d))
(br 185
(br 212
(br 162
(ke 4 6 0x19e2fa254689eeb29212dc574fd)
(ke 5 9 0x2766955d196d59b62ec6c5832ba326d6a7e0709aa2658d0f725e7ea8254d65))
(br 218
(br 126
(ke 4 9 0xb74fca91762bd3b574ab9470eb54cc6945)
(br 112
(ke 4 5 0x2824fc9c91d2fa12a3555d)
(br 91
(ke 5 7 0x18d0ccab25c54564c6691d515a5272276bd9895942d2d293f27219ea2865d3b5ed5d)
(ke 3 4 0x11d28a1566791abd989))))
(br 230
(br 162
(ke 5 8 0x4848992f2b25b85a9262a4b70c72ac2dc8b33c2e225eb487a99956463a5e3dcacaca1aa9096ed28fd)
(br 174
(ke 4 4 0x9d959302e28c1ae269d3b1654e5a5)
(ke 5 8 0x505695c5b12deafb1a18d4e4e10c3a72c4aca6947e8565a513f5951d)))
(br 162
(ke 5 6 0x5ec2a4cf34aac8e2aba1535c58d060ab25757d2dc694fd)
(ke 5 8 0x4fd9f2762d28e8e2afa19f2f467a76ae959272266a3851d69475a5)))))
(br 191
(br 153
(ke 0 0 0x0)
(br 137
(ke 5 7 0xa09aa1ea57d7d17b35a2f4ae9c29c8c6a82b28354b717b3b4344bd8a933d45)
(ke 5 8 0xaf965165624bea3a5b8b736d65040aca5dac613f5955d0c495f5955303dc4bcbb58cb751473)))
(ke 4 5 0x99ab2e28b4b122acd50d54ecc0aba0e624d1d)))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube2_ : ClosedState 279 (0x830001900000000000000000000000000000000, 0x4e002600004000000000000000000000000000) :=
(br 154
(br 171
(br 172
(br 97
(br 80
(br 186
(ke 2 2 0x13e678df)
(br 96
(ke 3 3 0xef1e23b42b4df)
(br 118
(ke 2 1 0x5fcad)
(ke 5 8 0x3c431a5e8ad1bf57d731bf5bc3d45ead6ce9a62fe17f2de7ab3a33a629be13a1a60f4ad17a254e1))))
(br 98
(ke 4 5 0x70ae61c2bf84f8e160411aceb7a07922d75)
(br 89
(ke 4 5 0xc89aa7885e9d638466c678b5ade65cdf)
(br 71
(ke 5 8 0x66d970c8b02ce991302c6abe62c322df99b5bc34437c5f91615ec58674c895a69ad631654d75)
(br 197
(ke 5 6 0xceae6192ae82fcf15ac674608ad6041da4faea0cf22d6f)
(ke 5 7 0x3543b4790c11aa4682b48d0ad22d9113e6a9be1822f4644d513a294f104e9bd6fce98dfade27cc9))))))
(br 121
(br 106
(ke 4 5 0x62cbf0bf25c458c7033d9d2b4d3)
(ke 5 8 0x182324ed0ceb361c227d5d31431c2fc68b36569991deb999131a19ec0860afe5d553))
(br 103
(br 105
(ke 5 8 0x60456b1a46ad6ce85c5b363c54c54cad16218d5acd564421d730d52bc674c68b998d2eaa98578852c58b)
(br 106
(ke 3 3 0xaf5ac579e21e237d91)
(ke 5 7 0x17f27ca98608ad18ab98df95363c2a65197a788c995338431ced2cc67415ace8bd2cc675750a3634b1)))
(br 79
(ke 4 3 0x1be9d992b59970c93dcb3)
(ke 5 10 0x1750a34ecf7336b897f2ea5adbd1530d35acceb226482b55338434cd50930d534d5f)))))
(br 186
(br 169
(br 197
(ke 5 7 0xb318f1e669834d0f0d324cc30d527c3c45e9e21e65a8ad1fc4f4c10a93b4cf)
(ke 5 10 0x34c34da91d614261b5e3523ad9b30e6bc6f8cf31ec88d7afe598c5))
(br 121
(ke 5 7 0x1d6648d313e0ad27ccf068b3619e4f98a0d211634ca130c11617ed4b3663cd5)
(br 175
(ke 5 8 0x788cf0f12b45a9a635431c4b8a13b4304768d537c604c530c30ceb)
(br 181
(ke 5 8 0x1e217a6989f05e9a6588d49aa6786397a4f4f104495a3c4d31aa10f33ced0a114a2fc2b4b137cc3)
(ke 3 3 0xc59a668d8f)))))
(br 174
(br 158
(br 196
(ke 2 1 0xbd284ed)
(br 208
(ke 3 3 0xbd8ad30c56986604cf)
(ke 5 8 0x186c09bf1e64f82f58130d9d5ac1e630c51992ce9c2cd810a769922b5950ed0cf57c5fcc099266d99)))
(br 123
(ke 5 7 0x19ec58d13cc5f43259b384ad0cf0c919e9d97a067b3a2fcf33166a82cd8b0cf5fd53)
(ke 5 6 0x17d2849d8e13cc4f827ce128c1467089f30d9b0c31c13855f)))
(br 184
(br 123
(ke 5 9 0xbd09d992ce8366c79a63466246a97a2d4d30d9b3a5691e6782f4cf2cc15a5bcd50ad2ccf3)
(br 200
(br 222
(ke 3 3 0x1da598599aa2de64d9d)
(br 204
(ke 3 4 0x15a30dbf1b333d9d)
(ke 5 6 0x5e8ed19f3b4cf2f59d0df2b59d5acd31e6276599aac69da5f4c6861b3e78b3a14633d930b33cdd5)))
(ke 3 3 0x3544fb3a18a674c3)))
(br 103
(ke 5 6 0x1666f85ecdf30c37d892de3d5b15ac61b3a2d66086fb66674e11825685e8c162581)
(br 192
(ke 5 6 0x2d63cc1bf5bcd316b37cc30c93f477ad62a63ccad16f30ce1)
(ke 5 6 0x2de468c59861e627c3acc33241623256b0c1192af9be33a755911a656830cb56c4e1)))))))
(br 174
(br 185
(br 172
(br 112
(ke 4 4 0x508bd10a7598aceaf2698c92b431cd5)
(br 106
(ke 3 2 0x3cc788f334da7)
(br 117
(ke 4 4 0x1a72f4d109528d6f1ccc5254518bf2f4c9)
(ke 5 7 0x30cbd05d3c4bd0a115a7699e33e1a6b798a05095a3cc629a6648324ad1a7314d1))))
(ke 5 6 0x33c5d8a338513076a26bd8eb0d11aa1d6146579c2cf833c698878bc9a969ceb5d553))
(br 157
(br 123
(br 181
(ke 4 5 0x3850f2f66a8c995621e5d8f3)
(ke 5 8 0x519c2568bf2f6708cf62c70af633c898bdb265e831289af66a98705699e35553))
(br 111
(ke 5 7 0x13d2cc67c604bda7a618674ad15b314a31932a6ac8315791aa34a2357b302af9870c9b7e33d6b67513)
(br 117
(ke 5 7 0x2f2564c53442f6ce993166bb9936a4c0b3a302bda7a564c9)
(br 135
(ke 5 11 0x3c42ee56451b3a1765ec1865faeece9527685f98a2f65e4ad0f1354cf19d0ce9462a4cf384384ef)
(ke 5 6 0x7895e619da5dcbd28c688789aa05f986ce9933857b)))))
(br 192
(br 94
(br 112
(ke 4 8 0x2cceb15e31c192bb9460a1674d31861faa997d)
(br 117
(ke 4 7 0x2eabaa1e499535dcaf87b3246197d)
(ke 5 7 0x87ab218e182bda7a788bd96b2fa7b8789423c4bcaee1423c4c3179316a9821d533dcd3)))
(br 126
(ke 5 6 0xdf0e134cc728cdf1be7baa63161debb9a62be54ceb32434d7d)
(br 80
(br 112
(ke 4 4 0x1a76b5792b41eea385695f5659d)
(ke 5 6 0x798bc99d30c519be43cbd99e0cf3cc19e609be56851cad30ca99be13d2f6568f734cc9))
(ke 5 6 0x2b2758679e26282b4c91e269821e569927082ee709921926f8789590bbab25d4c9314af))))
(br 94
(br 169
(ke 3 3 0xe134d752f2758f7)
(br 206
(br 120
(ke 5 7 0x33cd3186b595f19319333d770c35fc2ee5bc64da933c69864c6bd7b2be5d4cf6853d)
(br 70
(ke 4 4 0x1131de1123dcd32cc6986498a30ceb)
(ke 5 6 0xc331c519c234c564ef3ace134c879d65187b0bb1664f9920cf15930cef159385a5)))
(ke 4 4 0x66d7527a2547bb524f589)))
(br 106
(ke 3 3 0x13e3855916b19351cf7)
(ke 5 8 0x6f830cdf51ccd89f3f44e9923c40e1ab25095a708788ac9be147324eb159384c5))))))
(br 183
(br 163
(ke 4 6 0x2f59d5c46c4d319d37d9f5f4302ceaf217a5cd75)
(br 172
(br 94
(br 206
(br 112
(ke 3 3 0x2fe284e0942698c9)
(br 117
(ke 1 0 0xc9)
(br 97
(ke 5 5 0x78a1ebb98e2bc3c48b33c6344899157cbb98e43cd3)
(ke 5 7 0x6787797619e7b8c90ab2266395a5dc6a8579621aa558b70ef45cd3))))
(ke 5 9 0x31ec69812fe3224f59318d7b46449eb8a734605bd06797373575))
(br 122
(br 99
(ke 5 6 0x1aa142c685095a1621a633cad2c45b864bda274225a53559d)
(ke 4 4 0x1eec68d5644f31aa33cd56359d1771e62dceb))
(br 87
(ke 4 6 0x7330cc5050986708619aa15a15ac699e1c23acb7)
(ke 5 8 0x34cc51da38418a4e85d4ef0d33ccad2be60c619763ac639dab981e6314d30c918a6f8e128581))))
(ke 4 5 0x2eead8af97a5dcaf15b3d41d6ad97abe981)))
(br 169
(br 94
(ke 5 9 0x166c5ae6678c30c3354698ed0d33bc34d8105e421cb324c7b99230ceb)
(ke 4 5 0xf10eb37d9333cad0df3f5810ed1d633d73))
(ke 5 9 0x5d986778df2b4768c98c08f133c69b3ab599b2fe5e861b0619d0bb1aa7699e30d73)))))
(br 142
(br 171
(br 186
(br 121
(ke 4 6 0x31231219ec79a619e34c9f19e31c69942344ef)
(br 169
(ke 5 6 0x28c7b96a324ed1be18657ceb0bc84ab16779a605e9de698649d637cfd)
(ke 5 8 0xc497b2d609f65d6b3bcc48b5af6618699a363c25c5085eccd1a6778619be3ad5f)))
(br 202
(br 158
(ke 4 5 0xcd16a5f42b44a9c262419216670b5e67561)
(br 174
(ke 5 6 0xc31a630cdf0cd3cc6aa420f3314e0b3e2a6284e13cc6a8cf0a99a62cc4ec95324f7)
(br 180
(ke 5 6 0xa3186678c30d53cd210b506992a6a9ee334778b898a798c367c3ca67c953326ece1)
(ke 4 4 0x5f4484c90f31c25a99a2545e4b50e12ccf7))))
(br 106
(br 174
(ke 4 5 0xaf9265ac705595a4684bc9922b2325b5)
(ke 5 9 0x950f7584bc85a9695c434cb4ab2159484b886696f19a799a60d3334f70d337c1a67992eb48618d33259d))
(br 98
(br 174
(br 112
(ke 2 2 0x2be5f59f)
(br 121
(ke 3 2 0xd35645649f)
(ke 5 9 0x30d532be6989f17137c1a6618ea9be648778cd2b267854d593ac7683353b0ef15932466aa65adb5)))
(br 218
(ke 4 5 0xf367c5f4971be64dbd17d33559)
(br 172
(ke 5 6 0x19e778eb1e619e3bccf0d357d9d0c9b3a32663d816f5d5077b3a37c9f)
(ke 4 4 0x19abe971242ce8c3242ce89d8f367d69))))
(br 218
(br 74
(ke 4 6 0x2f6b098963d6154cb5959604b895d)
(br 174
(ke 0 0 0x0)
(br 184
(ke 3 4 0x16a604ef2f634d7d)
(br 90
(ke 4 5 0xbd4f4b5b02624624c08eab367bb1e59ac2be979)
(ke 5 9 0x189604bd86f992192679523045e85e4ef334334d158433433cd117a32559)))))
(ke 3 2 0xbeb8270961))))))
(br 94
(br 119
(br 174
(ke 5 8 0x2b23acc5aa64ec679eec28c28284651ab2e64a99269462d415d430c51ca32b234cc5)
(br 159
(ke 3 3 0x18557c51959)
(br 180
(br 194
(ke 5 6 0x852a6ba9427599210a7091e5045ed5b17556463cc0aa66984f8d32f6384c5)
(ke 5 8 0x24ceb1862ed9d17b34cc50bb12654ceb15e6486698e1ee67851ca99ee2be51d910ab14730d7b34d75))
(ke 4 5 0x2ea614bab3a615611612ea9e8d28678c95d559))))
(br 117
(br 105
(br 97
(ke 3 3 0xb997e5bc25d5f)
(ke 5 10 0x18527a2d4bf12a0fe5083845aabe63c931696acc095d3265d44b0bf2dc2bc9351c57d53))
(br 112
(ke 5 6 0x694855a431561276b48b72fc6289532450b0a09514710a584c52fd5d)
(br 98
(ke 4 6 0x3255d09d2dc24ab2428ae9466488e1925757b)
(br 186
(ke 5 8 0xbc8a164426cb5024d472dd970a99362fca90508ca7e8a395d5ecc9)
(ke 4 6 0x5aaa64ab2eae99157c2ba7e9661664ed7b614c9)))))
(br 112
(br 105
(ke 4 4 0x13d2d4cead215aae9aa10ab4a8257585)
(ke 5 7 0xb1aba18a12a314ab31c574b30c72dea38c72babd8ae94658cc3))
(ke 4 6 0xbb15d26c2c24d89351ccf2d654cd3))))
(br 157
(br 174
(br 123
(ke 5 6 0x1762fc7982fcd5384354cf1fac28bd92a3545ccbd8d52ac3f42157b28cc9)
(br 207
(ke 5 6 0xbb0d518a618f318512a30da769c4f946628d50d10eb2c6708d5624bf)
(ke 5 6 0x1be2ac50961346bb8df30e1aa1c2c4ac65f8334519be3adbb)))
(br 189
(ke 5 8 0xc51de60cc537c1666f9aa1aa7b8628ce9927585dabe30ab1961)
(br 180
(br 117
(ke 5 7 0x6444a8c56142547b8c2b22ca9922d42545f8d296a0af4bc5f8b3314e1)
(ke 5 8 0x2c6192668b135a186b898a2be58c60d5361451c5f8c9354df0d51852a6708254d551cf7))
(br 112
(ke 3 3 0xc29411854f42a5a5)
(ke 5 10 0x6155f0a93157d0fd6543b585324668649a234a6142955f0584a3504c537c37cb09aa0fd324f7)))))
(br 185
(br 80
(br 112
(ke 5 9 0x15b214a9b0a754d68a3b3a695690e0b4e6b46685ad853dd5d)
(br 117
(ke 5 6 0x574186b495d31461462aa618aafaba655472ea54d6932457c62cd32dece95d314d28254c95d559)
(br 118
(ke 2 1 0x33cbb)
(br 121
(ke 4 4 0x564ae99a6985aad269869959574c5)
(br 105
(ke 5 8 0x18b5745659d254c9195334564cf874dad33eb48aca425ecc5126214438ad324678c315333575)
(ke 3 3 0x2ea619465d5592eccd))))))
(br 66
(br 98
(br 172
(ke 3 4 0xb79e6575c530a694eb)
(ke 5 8 0x484ce8e15a45a4e12c65bc3ad2165561147694282709536145acd39211a53355d))
(br 89
(ke 4 7 0x19e769852a632eba9922d4324ba982758d5)
(br 197
(ke 5 5 0x614baaba51c5756f2bac2877aeaa083ccd51da3ad59)
(br 188
(ke 5 9 0x709a61da384cd19a798459aa0a9674eb1c2614bf1693bc614b90649a63b4614ae995384ad)
(ke 4 5 0xb79d6b497527e1c24fd4107b8eb34d59)))))
(br 87
(br 117
(ke 4 5 0x51cc532569254ba8c5584ae959)
(ke 5 7 0x159295793bc5986197b17b344c50c334c674629a551d692ba09533ab495d584e1))
(br 174
(ke 5 6 0x255791eeba8798f73543dcb30730d33bc67b26ac98a1ee67ce1)
(br 159
(ke 2 2 0x1762fd5b)
(br 180
(ke 4 4 0xef3bcc50f7354324629d630264ce1)
(ke 5 6 0x564c986ab4ab195f3b434cef19116a7583bd593dd750649a658d81)))))))
(br 87
(br 174
(ke 4 5 0x2157b314eb18aa38eb34c5ac2ad4737c254e1)
(br 172
(ke 5 7 0x27e1cc679beb78b493e628314eb0eb5bcd31ee3023149f8315690c5325931a55bc5a4688c95d4ef)
(br 176
(br 160
(ke 4 3 0x1c2c198a254d56743156f)
(br 163
(ke 5 8 0xcd1be314529be18634ceb0c53858119d09535acab260cd654624d6b3a32ac7ade19a3f4674c78b534d75)
(ke 0 0 0x0)))
(br 180
(br 206
(br 106
(ke 3 4 0x384618709a6a38f7)
(ke 5 9 0x28c758d31c22cc778589be64cc505190a668e10ef1d64a839a426286299a2c4568628e12543257534d47))
(ke 5 8 0x28d8f12a314e118f3ac4a9a63bc7b8598649a6304eb06bc95655810eb0953846f98a35547))
(ke 4 5 0x688cf0eb30d4715633cd31aa30a4fce1)))))
(br 80
(br 192
(br 112
(ke 3 3 0x3155d1a54f44f585)
(br 117
(br 105
(ke 5 6 0x12a12a5b8c3564ae8b13142b24a8ac98a12a54d753244f4b5)
(ke 5 8 0xc2aba30aba8ba9524a89d1632b228c5980fec296ea990a0a99deac94a2a6564c5))
(br 105
(ke 5 6 0x24262a8eae9852ea648629e62a69e85dd9f2de6149515ac99923996f314ef0ad3dd59)
(ke 4 4 0x14a30c678334c55642ecc9))))
(br 112
(ke 5 7 0xa09531e6428cd0cd3dc2d4c28ca99d254d35a456d3f)
(br 117
(ke 4 5 0x15916e1595d59d5ecc554cc8b0a153255755a4c9)
(ke 5 8 0xba8f3564ac99a799621de679762144b8873245bad2698ed))))
(br 112
(ke 4 7 0x214c291e69ad24a8afac63145753f13d0955a4b5)
(br 105
(ke 5 7 0x3cc3cc993bc5687598a64833cc52a42d2628f712a5885a49530457cb5)
(ke 5 12 0x2cd532144a85994a2d42d2a395b2a6326ae98a57ceb15f58c9f82cceb3dcc9)))))))))
(br 158
(br 89
(br 90
(br 105
(ke 4 5 0xb0a8e55ce10ab99ea98ab)
(br 112
(br 171
(ke 4 6 0x54b021530a95ad8117ada8a91862b4408bd6d57d)
(ke 5 6 0x3665ad8154cb78625473022f56918127e16b4fc93066b4a5e828d634ed61))
(ke 5 6 0x2f6be9632c20c31527589d875aae7e9921e2276619973123c5572a4cf)))
(br 82
(br 112
(ke 5 7 0x2ae67559195272b08b08da9573f5810c0ac2d28d297a18154d85)
(ke 5 8 0x28ebd8ab952668678a933d571762ae6f8c73b479825e54cfd324eb))
(br 94
(br 186
(ke 4 5 0xcf0679e254cd31772f6649d633cb7)
(ke 5 8 0x1a658ccf3c41a65ecc93ad850a31a61a611a66ac2142565390ad33a4ec69b121a656aba1d634d39614e1))
(br 102
(br 186
(ke 3 2 0x3aaae428af)
(ke 5 5 0xb09da3c4574a13b5a509f2bd6111aabb02564a1654e11da5ed9510f2dc2c4a997734c85))
(br 118
(ke 5 6 0x38464850986192ba8bd99eab8b089530a2eccf33cbdb0a37c37ce15753b)
(ke 4 5 0xa993b13b1d49318e614e104a9c2698df))))))
(br 80
(br 111
(br 194
(ke 3 3 0x70b024fa76648ed)
(br 122
(ke 5 9 0x235212c42c49b1a6618234c3334588d651c5183349b11a6182e48b34c1b452b12678619da1893b4a9)
(ke 5 8 0x12119d04e4cd664a51211a11526489f6047690a7eb2a2a62c4306cc8a92a66684f8c33b575)))
(br 112
(br 82
(ke 4 5 0x614b51852a6c29a52f4c71593022b4cd)
(br 202
(ke 5 6 0x16f564ae99a30a7597e518d3604fd2540ad56c30aada721892a557604b5)
(br 194
(ke 5 7 0x2fc5d0eb3b45681749515b34ab1ab20d36ad5d4e44e4699525e8b79692c64e4b5)
(ke 4 6 0x2f5892fc6395d3f433aae9594e462456d392d5a5))))
(br 105
(br 122
(br 103
(br 94
(ke 5 7 0xa99474e4abab22649cab2c6866afa092b48a09535d44e589)
(ke 5 8 0xbe97572c5dcba902102a083357d2345d4b7a8e19a2d4c302e96a60589))
(br 121
(ke 4 5 0x564ad95767c66464ab211aabb826256f)
(ke 5 7 0x56c5b8674baad2a385d57757ca98c0ad65656f16f2ea2bd472a617d264c493919d17a3257557cc3)))
(ke 5 8 0x2ea6484a9396545a8588815d4cd3cc0bf5dcc315f54cbd1950852c4468a98a997728e619852f4f1))
(br 117
(br 126
(ke 5 6 0x18157577654b482dd472beba85753b614afaea644bf98517f60553)
(ke 5 8 0x2a57519d19d61457d753b45285ecba96e2de5d55f25e57ca98c32f6ba97d2a4f5))
(br 118
(ke 5 6 0x1135bd6f2155d43c2b4baac655ccf16f0a943cab8b790f0c155c8b06d0cdaae548c1334c3)
(ke 4 5 0x8528e619ea2a45a8b79630c331d5f))))))
(br 71
(br 206
(br 122
(br 171
(ke 4 5 0x32575226668cf18919230ca31890bd30cd3)
(br 175
(ke 5 6 0x3259f5a444c61af6356ba867869975324731763acbd986b793f)
(br 163
(ke 4 4 0x1691591522148d25569324d3)
(ke 5 7 0xf35bcc093f16f5a41863256f2dc1692f410ab4992bb9a617a186b793f0d331d6b))))
(br 94
(ke 5 7 0x708a51a6d287b9a63c47b99e3b434ce16142ae4286782557734c619de3b575)
(br 102
(ke 5 7 0xc132a1c2b49572aebe961095382c0857957664a5078b2a2c45748d14a42852861aae57575)
(ke 5 10 0xeb1be34c186ab87092a7684ec5b95f3acfd3245f8c10a31da34cdf15733c85))))
(br 215
(br 122
(br 111
(ke 4 5 0x8b9532c4558484990ef18e589861752a4ed)
(br 103
(ke 5 7 0x31caf97630269ade31d5f17734c61ac62b258cf707f0c32ed7b05c8b534d57)
(br 102
(ke 4 6 0x18e7995f5d47988d2a669869869aae54cc3)
(br 99
(ke 4 5 0x55ca99592fa5a9912f634d5f)
(ke 5 8 0xaf95916b23412eaf8afaae6186196e2b2798bb96354c5bd5f2d255c215592a66485d4c930ceb)))))
(br 157
(ke 5 9 0x12a1fac299275854cc91866f83bcab9de6192a2d46f8b194a3cccd05aac655ccf)
(br 171
(ke 5 6 0x1750d357c4f8b596ab597a698ef2f42d4ed57c2d4e130c17a214d30c32d4cf)
(ke 5 7 0x1a62d4618df31e668e108d1866995e1872f65d424ca9b566984991318628e12a709a619e34cf1604bd))))
(br 197
(br 122
(br 111
(ke 3 4 0x2e4cf0cd30c588a9)
(br 105
(ke 5 7 0x2d48d204b533cbe96a264c35bc798b719e5c8a90ab98616ac485dd594e451ca9aea5e8ba861aae3f4c9)
(ke 4 3 0xb49750c33357b1e228ccf)))
(br 157
(ke 4 5 0x6f87690a3f4df1853855d05a9c237d57)
(ke 5 8 0x15915315d2bc384fd6042ea58ccf18612a69b1230a9c8b496a708ed2f466ca995f13e2a61c2b595f30d57)))
(br 122
(br 203
(ke 5 6 0x366beaae2deafaaeab9922f46255f5a45a467ac69c9572d6272bb89cb025a559)
(br 209
(br 172
(ke 3 5 0x644cc9812d2272bb97d)
(ke 5 7 0xc31a65ec34c2655f58c0d35ad572c6c0878afa51cdf0ab9d6648214c911a698ab99a2f569))
(ke 5 6 0x5ecb596f2d6ab9476042dc57d7d0afafa67ac6668da648b117a625690cd04c992368235392f559)))
(br 90
(ke 5 10 0xe1169070aae5f9c2698c319e3c4624eb56d8124c5f41a66255b604b49572f41a618675ab655caf)
(br 194
(ke 5 6 0x694d31530f12f45e992304d32142f456c5e9c25285e89d90a63ced)
(ke 5 9 0x648a5056c77a76ae95732470b2a7e8ae8a50c097b2153b0a50a533c61aae668194cd192384bd)))))))
(br 62
(br 112
(ke 4 4 0x6494a0c7694bd6045e95713b694b5)
(br 111
(ke 4 4 0x1631da69428c9f55d750cf0cd3b4f5)
(br 117
(ke 5 7 0x932762767a87a8b557ca99263ccc707a8ba97a4d85e96a3022beba95d254b717b09b2d4af)
(br 103
(ke 5 8 0x17b28cf12f44697d3342e9de519e25e83bcbb324f50f50f52eced0bb0ef2f451877952528b5)
(ke 4 6 0x3d47787a96e574519ea5645d55b60cef2ec31cf3)))))
(br 53
(br 197
(br 122
(br 74
(ke 3 3 0x57ceb15f34cc9)
(ke 5 7 0x324668679be0b5204324a934c4e4cd146618558f133c1392f4a999e698ac9812d23027e9753249b))
(br 94
(ke 5 8 0x17b12a518a51392d4e10c33343c4cf0c30f11ee07f2b4e16145f8c496a6983b4cf1a63ad75)
(ke 5 6 0xcf1692d61922ee66aba5789f37cf11da6799a24c619a608534cf355c3b57b33c798429be3853b)))
(br 122
(br 172
(ke 5 6 0x9b11a5e8619a6699debb861abe1025886996e6685d8eb1de34c57c234d3254c9)
(br 171
(ke 5 6 0x33428cc90a333c33cc49e610211a2656b30cbd1923ccd3)
(br 173
(ke 5 7 0x588bd1812fa668469a65e8679622ea5a4c91812ea5ecbe99a4d8638d309930c95)
(ke 5 6 0x334678c30beaf6698c18c35d434c12a6484a8bd3356951c678cd1a62be5e8c95a56b))))
(br 74
(br 102
(ke 5 6 0xe131c7b8709861063065194646aae30687986778f3057986234d3)
(ke 4 7 0xd3505413843848d1e25e8c11da1a6384c9))
(br 186
(ke 4 7 0x3266797a37c698ad19a177334a5)
(br 94
(ke 4 6 0xf114134cb495d5ec6999238585)
(br 194
(ke 2 2 0x214698ed)
(br 86
(ke 3 3 0x2ba294698e1)
(ke 5 8 0x46852aae0bf1a6428b79c27e8beab657ca90799deab8abb321771362ba468f1654850a529ccd))))))))
(br 112
(ke 5 6 0x4e4bd694668d2989302528b50fd2762bc15e6997a14a3125e8b52fd85)
(br 105
(ke 5 8 0x3f45a8618a98c33c43c4bf2f457ca0989153204c499e3cc33cc326c2bc5b87f254f5)
(br 111
(ke 5 6 0x549ea619362760a530ccd2fc264c33d47e8ba9853b4b902a4bf15726c850fd2bcc9)
(br 117
(ke 4 6 0x6184a97ab49ea5d49b2dc25e4d8c32bc3f4bf)
(ke 5 6 0x3349b05f96a548678a957c9755cc315d2c630cbb3b426cba8a7042b3a2aeba9da3f4c9))))))))))
(br 126
(br 174
(br 112
(br 106
(ke 4 5 0x14e28ece9a655815ea39a65f8b3)
(br 194
(ke 3 2 0x2a6254254bf)
(ke 5 6 0x204d316e27c15a649ee1732a4bf17332a234bd142698d28ce942638b314434c8d0b75a46a4a133495)))
(br 118
(ke 4 4 0xc517e37c31cd50639662eccd)
(br 106
(ke 5 6 0x9f2bcbd51ca99ee166ab8b5ae60f718b2e6499762cd3b)
(br 100
(br 117
(ke 5 6 0x21d752fe7b8ba96e54d816058156cc519318acea8e2a64845ccbf57c6553b)
(br 105
(ke 5 6 0x21c3a8df654504a98df5d417361462d7554cf715324237cc5)
(ke 4 6 0x45c4f9422bc19b5eca34ec604a993b2acdf)))
(ke 3 4 0x34cd3285535d45b8df)))))
(br 186
(br 171
(ke 4 7 0x509d637c4f9923555306049334d5f)
(br 160
(ke 5 9 0xf71a65bc354bb3d4bd16f18a778a995f1aa648ed0a39535856f58ca997a5cc142c8abe674c93ac3d4df)
(br 169
(ke 5 8 0x17ac98f530264b162a44bd9330275834cef334768698f73543d4df)
(ke 5 6 0x5dcb49d63b4324df0df3542c2bb86f9620af11e7a8df354d3))))
(br 176
(br 198
(ke 1 0 0xed)
(br 206
(ke 4 8 0x1c2334ab9523aa314bd35a484c28d5)
(ke 5 9 0x2cd8f14a28eda97a5cc2bc5e98a0eb1c2a3b0218a2cd3b2ae27e16963c9d85e4c96046bd9154d85)))
(br 190
(br 156
(ke 1 0 0xe1)
(br 171
(ke 2 2 0x3ac708d3)
(br 175
(ke 2 1 0xd3324f5)
(br 160
(ke 5 9 0x979330ad99234c70ad22762f45099225e629d636a708629be12f2de648df3d563)
(ke 4 7 0xef1c25a8f70d33bc758c51bea3963)))))
(br 180
(br 173
(ke 4 6 0x2bec8aa67599234c4ecd50c71a62fce1)
(ke 5 10 0x4bccb9bf0dfa5ec99d60599d6c09ee6484ecc937c37cd554c302214c78df54ce1))
(ke 3 3 0x1a556cb538438563))))))
(br 122
(br 190
(br 160
(ke 5 6 0xb799d34cad8ad99e0b151cdf5a41626f861b120c537ccf16b34d63)
(br 172
(br 206
(br 210
(ke 4 5 0x3265bc224c32f4d31be26611ab49750c35bccd)
(br 105
(ke 5 7 0xcf15615a618bb881284186569922ea334c50c0aee5a4ba97a2d25bc55cb79693348d)
(br 111
(ke 3 3 0xb495715757c3156f)
(ke 5 8 0x5d4ab9814cc4cd6933e4ccb48bb94666b2619e186af9c15bc13e57c6798633651aae778ea9690bd5d4eb))))
(br 186
(ke 5 7 0x3147786299e7358139235aecb2e18a3ac6fabe18b5dcd3)
(br 105
(ke 5 6 0xa33265bcad0c9aae64dbf2ee6791a09711a55c9915733e5bc55d5f2b4c3)
(br 98
(ke 3 4 0x1be4cb4a1a24e8cd)
(ke 5 8 0xc90d1274186274df0bb2f4649322de2be5d96f2ae58d5f15762cdf04b8a13bccd2b40a12b4c71d658cb7)))))
(br 163
(br 206
(ke 5 8 0x30c890df2c4334a113a19a5685ed7131434cc90cd0a134cbd)
(ke 5 7 0x19334c75b2e2842f4624d10df5fc64d713146c45fd897045d55b))
(ke 5 7 0x1830b595f6fc3bc699e619e3445eb12bfa26c584eb3a2becf8909de2f44fb3a6697530d57))))
(br 172
(br 206
(br 175
(ke 4 6 0x6f8678d32e66798eb786f8cd1a6ab8eb)
(br 119
(br 210
(ke 3 4 0xc72f4a11332d2668a5)
(ke 5 8 0xcf1da295831a634d6f33c5e8266ee94266b7214a19a5e8b78cdaae679e22ae64835a27d935dd69))
(ke 5 7 0xd29aa3acf10f23266499e3b46f9420a33c4cd34a6286683dd6918a6a8b79935dc2ee224bd694d3)))
(br 230
(ke 5 9 0x3c4568ed34a15a698769de45865cb79925b863cd52ee479a62ae1e4b112a2b58b3bc34d5f34a314cd)
(br 194
(ke 5 8 0xc915a558cf1922f4272bb9a65082f4ef18d34d8b09993e628ed)
(ke 5 7 0x76b5a648f12d25cc1e2478d6ad2cb8cb969169334324ed3143b5a5))))
(br 160
(ke 5 7 0x6b4b19d658c6997a0a137cd31e23bcbd54c2f59d063ac63ac6f9da1d6322b187598a1be6b4a10eb6755f)
(br 180
(br 169
(ke 5 7 0xad142c497a7886358b64c1a6314ad3166f82dd8b3346455f)
(br 173
(ke 2 1 0x2f589)
(ke 5 7 0xa10a13357f5cdad177334c50df19a6998a668c99bed6b3a0d36bc62866aee698eb674bd18955c6755f)))
(br 177
(ke 2 2 0x18b30d53)
(ke 5 8 0x2b4c30cd54c5b8528a9b425e8c998e3dc6faa62eebd96f33c314a99da0b7176668df0cd34d5f))))))
(br 118
(br 186
(br 171
(br 196
(ke 1 0 0x1a9)
(br 169
(ke 3 3 0xc36a4778cf)
(br 205
(ke 5 7 0x564342ae93e628678508cf3ccef09f564c8986186d4861926af867833da930d7b)
(ke 5 6 0xcf0c306a99ecb8cbaf6b5818a4b98631c4b8cf3222d4c37d55f))))
(br 185
(br 106
(ke 4 6 0xd68c710f5742dda53125ec3155f)
(br 103
(ke 4 5 0x30d5f62d4115f564bb2f60b530cc7)
(ke 5 7 0x51c2ec509de9990f564a98af8a132e2be5055f2a6629d65ecc90758c32f4c7)))
(ke 5 8 0x4cccd19e1862a45b85d9de282b1abe5ec77992356638c6aa656d0f16a5ec30cc715f31254d6333cbd)))
(br 172
(br 171
(ke 4 7 0x19d0ef6fca98cab36cb8cbafa628ceabe13e57cd5)
(br 94
(ke 3 4 0x34a2a6649393acc5)
(ke 5 6 0x1aa2ec64cc70618bb2dd0f0c90c9314eb0afb3e61895166b18d28ef1c2878628e13ad3b)))
(br 137
(br 171
(ke 4 6 0x3346549f2f613ec49e2312be98a0df3c4d5)
(br 94
(ke 4 6 0x1766785099e8788b12e2ecc5)
(ke 5 7 0x1c26297b30a30c354214cf3345acd297d33d7b0c357cdf06f8d55ec5eccf2ed3b)))
(br 102
(ke 5 8 0x67c8517a10a255711713159d19f33abc83150f31a5ed610b312a6aa760d530c2c26198a2cd57)
(br 171
(ke 2 2 0x384c495f)
(ke 5 7 0x57c31c759c21e679952708df67c850c32c637d7b0cf43c5e4cf9d69d8cf8e15ccc50d299f4ecd5))))))
(br 157
(br 91
(ke 0 0 0x0)
(br 100
(ke 2 1 0x15f3dd7b)
(br 172
(ke 5 5 0x27c55d972e6ceb16dfb0ab4855af27086f8bb18558d5f)
(br 181
(ke 4 4 0x21e5ec5999e6fa2664d692ae4db125ecf7)
(ke 5 9 0x2ed133149309357cbd9e228e7085789f1666f83c47094724cf7)))))
(br 171
(br 121
(ke 4 4 0x18b2d669849869ad6c48e1)
(br 112
(ke 4 4 0x1a1655976d56b0d357d69)
(br 123
(ke 3 2 0xcf34cd35ed6b)
(br 111
(ke 5 8 0x2f613e22c59b2e62867af634d6b061b2ea988983b89f30d5f)
(ke 4 5 0xc727caf30cc50c357c224d30b598633d7b)))))
(br 185
(br 121
(ke 3 3 0x18e3844297e5bcd3)
(br 175
(ke 4 8 0xb71267097b18a6984992e2ec384c7)
(ke 5 10 0x64c5f90f0c31661865f95e70843c678af564e15dc3856b2a6698a986999e7b97b)))
(br 94
(br 206
(br 123
(ke 4 3 0x234935ac2acd311316934d47)
(br 160
(ke 3 3 0x2ea5dcc716b34d13)
(ke 5 7 0xbbab22b213e4898a5ec4fcbdabe2f6186788ac9a64682be618e10bf5dca395f384d356569)))
(ke 4 4 0x5b98e2a67098b51cd30d319e54cf7))
(br 123
(ke 3 4 0x5ecb5a264d8e1)
(br 120
(ke 3 5 0x12a44cc527cbd8d3)
(br 189
(ke 4 5 0x314b32423348d06199a708d3)
(ke 5 7 0x1475bd5970c565931592cc564b58ac99a69844cc51c22b2699be18608d37cb30e164c9f))))))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube3_ : ClosedState 279 (0x30001901000000000000000000000000000000, 0x84e002600004000000000000000000000000000) :=
(br 154
(br 106
(br 174
(br 157
(br 179
(ke 4 6 0x2bed497b30ee18bdae660d9d18718725589)
(ke 5 8 0xcfaae60d8b2f62f6b98ab99e5f8c585f8ab61cf707b8cf65d59))
(br 171
(br 179
(ke 5 7 0x5ccc397536a0af5cd8d5ac3ccc68698c36a41a68bb42cd8578cb19324c61ccd98634c66c6a4952cd89)
(br 89
(ke 4 5 0xd489527c678b9b7e2ee87ab217743cbf)
(br 95
(ke 5 6 0xf31a6cd8cf24c66cbd6a430c69abe0d367cbaae62d633d0f)
(ke 5 5 0x13632c5e8538bd5d45d46992a2be33abf8ce8cf64cc55cc3cc43cc362d59))))
(ke 5 7 0xf76ac2b2ce8ceace658878b399e32c2ee33c932fc5eae6336b38b591a1a166d59674a385648d5ccaf)))
(br 186
(br 118
(ke 5 8 0x598a717e19e488b530c6f825cb32fc59cc755c2ae5988b07931ccb0879662ec95)
(br 94
(ke 5 7 0x31c878b354ca38c554caf95b2b250c915dc438d31a926c6183e8d32cc33a6a4d325557)
(br 62
(br 182
(ke 5 6 0xc261cb995f1672a657ccb15343c57c59cf30dcace598678cb43d57)
(ke 4 4 0x2a6e69731fd19e87b9aab8b9879aae32d9d))
(ke 4 4 0xab2626596a2e658832c9f0cb2c557))))
(br 162
(br 182
(br 88
(ke 4 6 0xc88c8966ab9ea6444d9731962e82bc2cd876a47d)
(br 123
(ke 4 4 0x196b39e634d57046aaec8987)
(br 179
(ke 5 7 0x31eab96632c1a6c797e18664465a1e16a2f65985a8af2fc2bccb66c2fc15ecead663d87)
(ke 4 6 0x69b3ed490f0d366d571962b62cd73))))
(br 118
(ke 4 5 0xdeace1cd645590bf32c59887ab21325fcbf5cd85)
(ke 5 7 0x19f2b26a4ce87a957276e697f116c89ea2de678c35dcb5b3a0cf2cc5d8c896f30d735648d)))
(br 172
(br 171
(br 198
(br 175
(ke 3 3 0x19d30c6797ec88cb)
(br 105
(ke 3 4 0xb3162254cd88d)
(br 135
(ke 3 4 0x19ec889f2f6618cb)
(ke 5 7 0xc30c32942bcf375c30c30d5305798646b36322644df15e5fd3b0c319b2a6c8aced782359b19154c97))))
(br 182
(ke 4 5 0x186674cb5cc6659b0cb57c0b333c2fcc375591)
(br 206
(ke 5 9 0x19967cc9973326c897333c2cc61aee17730c5ccb3235d5067ae6f697f0e4ad657cb396f2ee5fc9d)
(ke 3 4 0x171754d09da2ee7b599))))
(ke 4 6 0xc331e43c30cf5635912e6b797b))
(br 171
(br 182
(br 123
(ke 4 5 0x54d9b15e61c274bf3cc2f4d3)
(br 179
(br 195
(ke 4 4 0x1a630c9f5acc3214579e624cbf)
(br 135
(ke 3 2 0x19e59b2266cc3)
(ke 5 8 0x1a232c214b31a62d43cca98cf19b1a6c7baa0bd8df2cc65b36c699f2dec897b0f363c66d8d2fe33cbf)))
(ke 5 11 0x13e2d4d48b102bcc30da2f45a986e08cf2fc4d833cbd0c717a589a632c1931b44289d2c4d490f2cd91)))
(br 198
(ke 4 4 0x166c897e3227ba7632c698cf88d30d67)
(ke 5 7 0x10ab38428598c359cc315e322cf8cdb623dc8d6742ce26c588da1ee34c8d0cf215d5674bd)))
(ke 5 8 0xc999954c51c116a18c88f754c698af64421d5330eb395b5b56f))))))
(br 94
(br 103
(br 171
(br 185
(br 81
(ke 5 9 0xbe89c9665c59118adf9b556433ac8afabb8234f530c564c596754c1a962c61aa6ba8ba8c32ee62d47)
(ke 5 8 0xaf1621625986986992621e3226998632c870618b12eebe90e24cd30d32ccbf))
(br 175
(ke 4 6 0xd314269aee10e5889e97554c16a439861862c4c7)
(br 135
(br 97
(ke 4 6 0x10e5896d54d670915d42cd3d0912fc5dca3)
(ke 5 9 0xbeaee0f6438b12765989b1262ea2d5530b69716249d8d1aee54ca3))
(br 190
(br 105
(ke 5 7 0x6cc8731e32263db321cb108f1422cc62aeebd932c887bb12c593d0a1645771674e42ccb12343d4c3)
(ke 4 5 0x3865799319328c21c418a330c28cbf))
(br 105
(ke 5 8 0x26c589531ad8b0c0936988c7ace12226c5491e1756c4b315316721d7527ad995b061aeace85dd9d604a1)
(ke 5 7 0x3dcb30a994615e10e51986378bbae254ca32ea142639062e230c4987f0a32ccbf))))))
(br 156
(br 172
(br 169
(ke 3 3 0x5bcba8c8b0a2ea5bd73)
(br 187
(ke 4 7 0x694619b343c698c8ade5ec64593)
(ke 5 6 0x33e64d9159c6fc6458f5bc5bc6997b57c2de2c446b3a18630ad28bd94616f674b16fd73)))
(ke 5 6 0xbaaba322b696f0c7ab65f5670b157cb3b56c8b5e34d8f2be2cd0f1a628d735d553))
(br 174
(ke 5 11 0x352d2aee5ed3b67417e61abe5f42eebe821cc357d750a310f4ed892a62a659d73)
(br 189
(ke 4 4 0x5b5472b6e29751865cd59)
(br 169
(ke 4 4 0xa32e60c121cc33dd6d4f50f322ac8698b35d56f)
(ke 5 7 0x618675a519d6359156432269abe1625dc34cc351d6f))))))
(br 105
(br 139
(br 171
(br 186
(ke 4 5 0x4db565dc6197b19b2ee30ca3)
(ke 5 7 0x10a5fb22b68b3624aeb3e5b4b7b3663d67063d396746745bcc36455919b14630cbf15eb38ea98d6457d))
(ke 4 6 0xb7a725d4b7ae62b2af859d6f51c51d5d))
(br 175
(ke 5 6 0x2a632cab90e5d44a84c8bf2ea21cb797b564ba8b14e4c3)
(br 85
(ke 5 8 0x30d595bcae98f5ac2deacaee51c10a5d421cc35bd53)
(br 97
(br 95
(ke 3 3 0xaba8e4e487)
(ke 5 9 0x15328e5d454c5dca3564146478a14f4588264b591eab8aba8e54c5bd756442ee66d6f4e487))
(ke 4 5 0x5f48d17759cba90e0c15bd53)))))
(br 104
(br 169
(ke 5 7 0xd098931a3dc13a60ace6445743058d5643dc558459661de51828cb33ad75)
(br 97
(br 67
(ke 5 9 0x27228651830466ca355c5756f59c13a308810aace848b222353956428c5fd6f09155d75)
(br 186
(ke 3 3 0x33a2cca39572ccbf)
(br 95
(ke 4 4 0x102ae91e4e8c2ae96d205395643081ab125b491)
(ke 5 8 0x16d13b15d56d8303593a2cccdaae2aeaf96f1575fc55cbf97710251a72ac85d8c12662ae0de23c9d28d67))))
(br 81
(ke 4 5 0x28651cce90a5d45b4bea2eab95d)
(br 70
(ke 3 4 0xaca76599d62b25d8f7)
(br 172
(ke 3 3 0x17f5fd5727c5fd77)
(ke 5 10 0x51d6f5c4ab8a395b2aeb685fa76c18f70cb59cab8255775cd5d09f5d42cc2ec951ee32dab15d0cb55d7f))))))
(br 99
(ke 4 5 0x28cd28c957c7f83e93e30ceb)
(br 117
(br 100
(br 95
(ke 3 2 0x3da6628c9f)
(ke 5 9 0x27c28ca3b06575812b65f4a3a7a0b327d7504faaeac8498cb09527d5f13d059b22ac97510f28d53))
(ke 5 8 0xc19772de5cd5d0c52deac862ab6062abe618c8a76ab8ba96d2e607f2cd910b157d53))
(ke 4 8 0xa309f54c970fe2a6af85197eab96f0a32b22fd33))))))
(br 118
(br 101
(br 98
(ke 5 7 0x6791616f5cc8756421c4b99b59c5ccc333d7359c27d5b19b1d64cd530c713eab94618e21d5f)
(br 96
(ke 5 7 0x4c45083e8ba942b98a98c318eb38b990e348c32a6598bb8c32ae54d5f0854f4ba95f55c57ca115759c9f)
(br 90
(ke 5 7 0xc32a64f451ada5b5675d4cdb022cebaa7a1425faae17e1575d4a156c55d5f)
(ke 4 5 0x10e428a32cc19454c8527c27c9d))))
(br 111
(br 157
(ke 5 7 0xc31462cc5faba2a62cc5749c986b3859c2cd9d30457cc52f6ac83159b16630d71)
(br 192
(br 80
(ke 4 4 0x14727a27aab8628c35641d4c355c31430d5728d75)
(ke 5 5 0x19b28c2149f0a354c26c629860cf2a46082746930cb3))
(br 171
(br 81
(ke 4 4 0x638bf59c5f9865491761ca98a98c366cc5)
(ke 5 6 0x9e8c5284b39526184e97e564c328654a7a1425f89eaa64d8cd830d874f451cbf13d644b3))
(ke 2 2 0x2cca98a3))))
(br 99
(ke 4 4 0xcf0b51926195f2ae678244c55cc93)
(br 103
(br 135
(br 171
(ke 5 6 0x1892cd7718926c4f5892e651aa627c4f45dca324c24c2d4624a9284284c117728cc3)
(ke 5 8 0x1532ea565452be574624c0aa650854c54cc359cae850ab2b9827a548c55753b))
(ke 5 7 0x2157318a2cca92d5911022cca10a913630cbf28c5645bd730c357cbb))
(br 186
(ke 4 5 0x31e59aa6498933228784f97e30d57)
(ke 5 6 0x2ec5bd3d64559644ac93eab89d84faae5cd5d2cc05190ac889f55cbf))))))
(br 122
(br 100
(br 171
(br 190
(ke 1 0 0x1d5)
(br 158
(ke 4 5 0x33aac98116d57cc386188533a60591)
(ke 5 6 0x6d15f336e28678c89861d64f8429732159175559079645d50cf2156d2359d)))
(ke 4 8 0x6d34a30d3d564b8ade27abe8e2836ade6756d))
(br 103
(br 98
(ke 4 7 0x1a62da27211a4e48d55d9d564b3ae60b15157d)
(br 82
(ke 3 3 0x564afab2c697d)
(br 88
(br 175
(ke 1 0 0x157)
(br 66
(ke 4 4 0x16d6448b2e62cd6f0a32e62cd57)
(ke 5 6 0x2e62e6a28b68acb1a2cd57146be9730b35f5b11670896459d02ec89675735148d)))
(ke 4 5 0x11a11a7b8558bb564618ab2342e855c8d5cca3))))
(br 97
(br 158
(ke 0 0 0x0)
(br 70
(br 105
(ke 2 1 0xa334559)
(br 172
(ke 4 4 0x644d12da9c96f14a688345393159d)
(ke 5 7 0x3c855c675451245157b2c459d7d2e2a2828567322ab8b6aa6518388514a34e4d1)))
(ke 4 5 0x2dab6aae2da9c9be2ce33aac97d3449d)))
(ke 2 2 0x26c598bb))))
(br 90
(br 103
(br 158
(ke 5 8 0x2b610f605530cb2deaf827ca31261812855317d3cc5f8a143c638a3182618ba854d7543c30d7d2cd57)
(br 182
(br 171
(ke 5 8 0xa98b99262a624c871732bd532fa312c897317e5982cc832e62fcf30c89735dcb39961662fcc3)
(ke 4 6 0x15332d4516f51cad854d7528eb995f))
(br 190
(br 175
(ke 1 0 0xc3)
(ke 5 7 0x1864991a4698a578cb07d2854516f56c624bb8b105891a628625671620b9b9ac4aea3e86288d30d57))
(ke 5 8 0x2e61735d55317510eba9463e8baace5c573322ab95f))))
(br 104
(ke 5 6 0xab9e62741f4a9b1a146499e614655ada09310a7991a1535d4c9)
(br 171
(ke 5 7 0xb6b2216227ca9aea648332b693e57c79aea1993057d32426257ccb30d3d)
(ke 4 5 0x5f9862de438c317557ccb54c3155b))))
(br 174
(br 103
(ke 5 6 0x1672a45f4a31366f8c71a62fa519422ea54cc90792bdaf2be5644e4174a315e9cab2093564c15cc8d)
(br 121
(ke 5 7 0xce8a328c9f17eab827d574ecd11963366ec2bc8d1570af5ccbe90e324d3)
(br 85
(ke 3 4 0x1927fae630c698cb)
(br 127
(ke 4 6 0x18716730e9d9753123489d11a61893)
(br 139
(ke 4 8 0x13e2845f4a31362cd5705f9865784e4ab98669973)
(br 79
(ke 4 7 0x15730c1a4a315b4ecc308728428caf37c324cb)
(br 70
(ke 4 6 0x146284578a34e45145ccafb3aac84eca3624c3)
(br 100
(ke 4 4 0x1861f4549963eb02ba99d)
(ke 5 7 0xa9312548cb1663cb3a122c48d21875d422d9d17534ca1069034834a726f942368ac9391836749d)))))))))
(br 182
(br 171
(ke 5 7 0x11719e9c96233aac97509f43c9c8cb6249c91a618469e6196648bd8cb33d67)
(br 101
(ke 4 6 0x618b119b116758c75d4b9aa60cf17545)
(br 192
(ke 3 2 0x69d5f33d0f5cd53)
(ke 5 8 0x33c5d43cc33cd366cdf6748d59d4517551cac8192758d35bca28acaf60af3cc56ccf4e573))))
(br 206
(br 70
(br 172
(ke 4 6 0x64d9b19e9c9452722cccf55d732de0cf5cd99)
(ke 5 7 0xc328a5c43cc619575c430d4537c162a29a61ac8730cb9a8a5c4cf17162567))
(br 62
(ke 4 6 0x37d75306ad858aae19e09c96267a8ab3959)
(ke 5 7 0x15f1575ccb7861a720b14e5672be162272618bd8b3a7267aaebe866cdf5646d)))
(br 190
(br 173
(ke 3 4 0x8d2c4c1312352ba983)
(br 175
(ke 1 0 0x157)
(br 171
(ke 5 8 0x59cc31a62ce28cdaace9c99e368b98f30f3162e6aea16630c30cdf0af166698b39624689d)
(ke 4 6 0xba91a4e44e5730d32e650861a7632d45))))
(ke 0 0 0x0))))))))))
(br 158
(br 102
(br 105
(br 186
(br 94
(ke 5 10 0x811462723dc65aa6102328c3284558a312a1d433c855dc51cb1)
(ke 5 8 0x33c58aee1ea618af8a354c8108112a64b320c3204678af8af3255d))
(br 97
(ke 2 1 0x28d59)
(br 88
(ke 1 0 0x81)
(br 94
(ke 3 4 0x1395649c91a67953)
(ke 5 8 0x54c4e4324ca8599952048533c12aca9e60812342042bd592d26791a428950f554cab)))))
(br 186
(br 119
(ke 4 5 0xbd2f55730c752f55f0c30c33255d05e986a1953)
(br 94
(ke 4 5 0x31ca316654ca18fe9789f16254c1ea4087530c9b)
(ke 5 8 0x852be08517eab8f52be67810a4099b214af8953b5992ba4d943)))
(br 202
(ke 4 9 0x67aae2b22cc7a9122156d0853bc56b321de4a95d)
(ke 5 8 0x169040a72b683b45e885182d292a08130c42946c8af6272b6969336b697b05990ab491a186af97d33cf5))))
(br 94
(br 103
(br 122
(br 156
(ke 5 6 0x2de5d45d4d31595ec5d4a134c58cbb57c336ab8baabe54d8d18b2be59d6d)
(br 186
(ke 5 6 0x2cd8b1a63f83e8c99227798f55ca995b26c26c69abe13617b0babb95334ca1)
(br 180
(ke 3 4 0x5d174d32be5ed9d)
(br 76
(ke 5 7 0x2de2de57d8d1a517d63456cacac6bd8b1ada2fa5bd8119b1063bc6358131ac897d34c2ccb3ada57d57)
(ke 4 6 0x564174a111a69aae57d9d)))))
(br 90
(ke 5 7 0x54c24d5f166176174cb142498baa825b5632a6518508ba96d2fcc32a42cc8d)
(br 186
(br 66
(ke 5 8 0x14651cb38b3ab658c3bd531572a62a6589a62a6a082a4d314e26d5f)
(ke 5 9 0x1472be146a9b1e15328e66cd294643d810d32a63f8a32846442f95257c28d0f0a959d57))
(ke 5 7 0x11e479a62f6b58b4ace5bc26d6316f10f604b1aa61a65ed5f))))
(br 105
(br 85
(ke 4 7 0x574ad272214a98509ea0c31d4504852a6ba895)
(br 169
(ke 4 5 0x42ade30cc7b0a1861fc10a2547f21d75)
(ke 5 8 0x9504387ba82baa8e2ee57c4e40a11b445932479ea17d5dc48abe5bd39040aeebd86957b51c5ed6b5d4c3)))
(br 99
(ke 4 8 0x26c57ca9b5e4c5752862841fc3049b254eb)
(br 117
(br 97
(ke 3 5 0x1634c4ce952ba8b3)
(br 186
(ke 5 7 0x2c64f9410952fd471432b69787f9960a92c613132c93324a1abe19650d53)
(ke 5 7 0x15f0da7a83db0a649390989536147145b4b31852bece9924295d2cd693020eac284f90a15326cb5324c1)))
(ke 4 4 0x5a8b3aea4297b2ea2d49b)))))
(br 122
(br 88
(ke 5 8 0x362564ba8678ba8a355ccf18e408c36644a81f44299232ca9)
(br 100
(br 186
(ke 5 7 0xb5174957555b50d5315317cb497d07d33a254a1abe59d99)
(br 180
(ke 5 7 0x15ed69562ccc89a533a09f0ce8b25990a0924a91a166255c5)
(br 206
(ke 4 4 0xca957332ab96f5646957d)
(ke 5 6 0xd2b2210a59cd32659905d34cb321454b8ab682aea99a6c082345a9572657d))))
(ke 4 7 0x17d17628e5f47f30c5196d1662da4095f234cf)))
(br 118
(br 101
(br 77
(ke 4 5 0x1d4af8a16142157d2be5b4ad2044c4b5)
(ke 5 10 0x4c422d6318e9897b27e59d852d4614b3aea30a28a304b3859c852cd6d098abe16d54d672d47f))
(br 100
(ke 5 9 0x2a4b68b682557b16aca88554c6187516d2f657d9915f57454c955d5570b515d2553b)
(br 99
(ke 4 7 0x33ca997b2a4b694317557d57)
(br 97
(ke 5 6 0xa1aea2fa9d8bd9755ecc88a157d752a55717533c1829d8a10a1604b5)
(br 103
(br 90
(ke 4 4 0x5ecc09570872cd575b42ed5f)
(ke 5 7 0x17b55c38966304ba8ba94213630a368c885fb3654cb35d4c28a98b317555d812a485))
(ke 4 6 0x468afaa657d5727c234a9956608bb))))))
(br 103
(br 175
(ke 4 5 0x6199654c4ed6309363c30d57)
(br 182
(ke 5 7 0x2ce2ea59ca932c2626593132c6195232a59860afaab86ccb30a72bc8d)
(ke 5 6 0x2fab1af632eab8ab932d8b0235e66d575ed750a32c654c5d13b17b55c8d)))
(ke 5 8 0x1824ec2aebeaea59825ca932cc90508754c4599526594311a618648af97d55cc7))))))
(br 122
(br 182
(br 103
(br 156
(br 102
(ke 4 4 0x2f457cac902b99592ae57d8f)
(ke 5 7 0x28c8d2b22b2c795955c336acab65e84684397aaf828d8f03691aac98a16328cb5))
(br 162
(ke 5 9 0x14710e598c315636833a7b8a3234d108d2d421c5198a0a32040a322481234b1)
(br 163
(br 171
(ke 4 5 0x3dc3f8cd186166334af0ba8cd2ccd3)
(ke 5 7 0x37c59cf73dcc534c578b49862d42fab48b52cd6f1b304695e618baae634d7b))
(ke 5 7 0x14669ac618958cf71632cecf83dcb3ac6c985a8be9623dd690b199d24575))))
(br 106
(br 163
(br 105
(ke 4 6 0x11e5984595a16f1b4ab2e22bc2cc244ad0cd2bcbd)
(br 123
(ke 0 0 0x0)
(br 97
(ke 5 8 0x3355722caca3637d6719ab485eaea37a27d330c8879235450ab32207937c57b365cd7b)
(ke 3 4 0xb115627c6888b))))
(br 161
(br 123
(ke 0 0 0x0)
(br 172
(ke 3 3 0x18f5eccdaf65a4c3)
(ke 5 7 0x15f15619a4382be6499a618a9b0610e5ecc92d66186195f24c30caf59c31c11263b322f4b1)))
(br 159
(ke 3 3 0x2be629962cc9f)
(br 160
(ke 5 8 0x4e8dcaea1662b56730c59cd30c2a26638639ee368488f71625e822458a8a31d71)
(br 171
(ke 3 4 0xb898f66cb89735ad45)
(br 172
(ke 0 0 0x0)
(br 173
(ke 3 3 0x15a344ad1624cd53)
(ke 5 10 0x19b13e31e1a6cdace2ce468c3afe5cd6b2ee08d2cc618b106d2e25682ccd3644b9aa6a295f))))))))
(br 97
(br 156
(ke 5 7 0x19a56c66d675dc59c66abed995f1a65688d022c8d1b4d106d30a5e86886908d2044e8bd33559)
(br 161
(br 175
(ke 3 3 0x59cad3345a975)
(br 111
(ke 4 5 0x5ed5913260d67204ad1522b25aca38a3959234b1)
(ke 5 9 0x2b25e91e5dca395acf9a61465d4d11871625d56f04796f5d45699a2ae564334204bd5d4ef)))
(br 102
(ke 3 3 0x11255d712b547)
(br 163
(ke 5 7 0xb381c46d17ae28689a2549a6b3957162c4844c8f2ce2de5a4a29be56859c8117a34575)
(br 162
(ke 4 5 0x162ce9751321321be4696258afa5d437d67204ad)
(ke 5 8 0x2c4df59d632de17aba8a99674cc167314cea82ad8b7ab232266d57))))))
(br 88
(ke 4 5 0xa098a514a39be08d3acc9)
(br 100
(br 186
(ke 4 4 0xf75dca996934c75a8e32659d41)
(br 102
(ke 2 2 0x10a2acd3)
(ke 5 12 0xf73225cc50d692dea995f2b6286ac8698cb22e27d5716732661cb7856ac6a08b5a7e1a62b547)))
(ke 2 1 0x2ecef))))))
(br 162
(br 106
(br 86
(br 161
(ke 4 5 0xe696b7058d5c45cd790448916b569)
(ke 5 8 0x2b20f2b78f2a39161c44cab2558951266984a91a069ace1e424c478f24bd6b2b2c28911b4c5))
(ke 5 10 0xbb17126c6b47bb2e61a864f8ab34469ab2644565791596342cc951433825e4c89735c48d))
(br 103
(ke 5 6 0x3bc68afa162628fa19d5f4b885646d314f717628cbd97d3448d)
(br 97
(br 54
(ke 5 7 0x2d644c518ea568991522b235a2b23a95a15a549be159674d1)
(br 104
(ke 2 2 0x2b264539)
(br 86
(br 105
(ke 5 8 0xb88be91e56454d852ea3c9021025ad131771592bca30af22628ca9)
(ke 5 7 0x20475071102102a3b5a10228c2a96228cef18abe8204b12265645191a2765ac409470875f4a9))
(ke 3 5 0x28e565ad2e22a45c4d3))))
(ke 1 0 0xc5))))
(br 190
(br 160
(ke 5 6 0x1471be33c2b45e9a6b4834d67062a5eadade2ea17ac485e8c533c5d42f4cf34d63)
(br 172
(ke 5 10 0x694af8678ad55c6d5691d53025bc34c67baac8af66946d56951c336ab9a567432ee6aea19230d33)
(ke 5 9 0xc30eb2ceba9a65e85e8cf2ac6c459d7531268834cad5c4146678b88d351d57061d5f31233d3b56d69)))
(br 102
(br 156
(ke 5 5 0xbd5dcd354cbcbbaaf85520418eaf85eab63363365e973564cf)
(br 169
(ke 3 3 0xa19a661a86b495f)
(br 171
(ke 4 4 0x16a26c69abe5c5910bd66c64434d9b77547)
(ke 5 7 0xbd9862ac518bda8e0c957c6187b97a354d31912f661a8e56c67451dcd56569))))
(br 94
(br 156
(br 175
(ke 3 2 0x439a62eccf)
(ke 5 10 0x1a20a35dcb79a6326518d319b64d532f62a6b794115b1935ccb797b5642b669ace2e650454c9b58ccf))
(br 160
(ke 5 6 0xc5947326a39a6b485a4a99a6b38a186798a0a333cd358c59d5f)
(br 161
(ke 5 9 0x2acd337a25ebd8f735454cc91690d35ec5a98618654ceb08b077b262bc61ad259cd1)
(ke 5 9 0x1a65ec285570c50fe559222548734c2bcef0bb9422ac599eeb48698c93ad47))))
(br 206
(ke 3 4 0x30c6a9390d3504ad)
(br 62
(ke 4 3 0x1a22b44888a5a4c7634d5)
(br 100
(ke 4 4 0x2543ca625042554734dad)
(ke 5 8 0x6295f14655cb39020a32846b56734c204a530c5a4565ad1692624a9472825c4d5)))))))))
(br 118
(br 162
(br 101
(br 98
(br 184
(ke 3 4 0x11621c790fa13e1e485)
(br 194
(br 60
(ke 2 2 0x6c46a975)
(ke 5 9 0x58d734bcb313e4bc21c973365cd6708710aac84289f214568ab12e3886919b2e648a261750c4a3))
(ke 5 6 0xbaada5642feb39795742b4710d21e55d5f410e2cd5d15d31d73)))
(ke 5 12 0x15317d2b42b55716a182b38b691f262388d50b5214608ad142c2858d1f2f2b888f979142ae88992f2049b))
(br 111
(br 157
(ke 5 6 0xac8a92f22faae860ae251946599131523d8d52fca95fd59322c3a261525f986bd8ac8355915c543)
(br 143
(ke 4 4 0x14758cbf11728c58c28cb333c64553)
(br 199
(ke 5 7 0x18259843942314a11572cc2849f2a68986794618a2a4bf)
(br 184
(ke 4 7 0xc12149b1132cc66cbf146146678c3)
(ke 5 5 0xa32da336bdaba2cea98c344c51c6197e66d7d0cf54c284c328ca9)))))
(br 103
(br 98
(br 135
(ke 5 7 0x17947cb989f61459d71043ace2ce51861a5e548b98abae2ba95d)
(br 185
(ke 5 7 0x1462ba48ace4998e146ba9522ac59cab8c72b25985eca31fc12f28d632f65bc8b)
(ke 4 5 0x1b12eab198f1394ec17e1525759b28d57)))
(br 182
(ke 4 5 0x5f9826445faae2aeba9520c8952ba847ca92fd73)
(ke 5 6 0x59cb995728cba92f0a11365f57513b2eca90b331c31c59ca955d7b)))
(ke 5 8 0x12f126b8aae12e9d9862ac27cbb04598a5ecbf13f17e2e2ab8ab853a5ea189b0ab47cc7))))
(br 174
(br 98
(br 157
(br 203
(ke 4 6 0x1862ae658cf1575eccf21e32ca304a8cb28ceb)
(br 175
(ke 5 8 0x2f4cf355792e6ac8bd99a19d22d131132a41be32cad152b3895)
(br 189
(ke 5 10 0xcd98759ce28c10beace9c8b89aa0ad61d9d16733c66c2346ab0ebc822cbf0fe33d73)
(ke 5 6 0xb99862359d06fb069c8879391d6bb83ac8d304244d5))))
(br 156
(br 74
(ke 1 0 0xf3)
(br 101
(ke 5 7 0x15a66da157d5f166b39222ceab90e3341e42fecd953244a3)
(ke 5 8 0x2ae2a647c6686694647cce851aaeac99e468bd15717731257c21c51aea3365ecb69a51a157d5933c91)))
(br 159
(ke 4 4 0xc71be142668eb57c7fb2a5fd5909f334cb)
(br 160
(ke 5 7 0x2be3ad6717e558b331c54cdf1753ad1f0cf2f414eba8ad1530912b51306928c146568c71e4cb)
(br 171
(ke 5 7 0x9f0c33122ea50986d48c32da4f861af6cd99b65cd48d4af66257d51c44ccb)
(ke 5 9 0x11319a18937c30c28d9b284af9bec086191f192758bd51c334cb))))))
(br 106
(br 157
(ke 3 3 0x17eaf95a19e59895)
(ke 5 9 0x9317b55cab2a62a6d58c314127eb988d14119631c9f92613e24c65aaeaf86388f95754c9b))
(ke 5 8 0x2f6075a76bd82fceb57cc90cd31c950a15e4509963045d4c717532419259d5f32d411524fd8517533475)))
(br 182
(br 106
(br 184
(ke 5 9 0x629430214b3334c719e11a618a1936ea8a1b1a13650cb555c1666f8c747c314cb)
(br 171
(ke 4 4 0x13e33457d3f0cb4cc30d47)
(ke 5 7 0x618a099e31c2cd4746c2ccdf0b19665f8314ab15326cc747c58c58cb9a7e4cc59c31575504cb)))
(br 98
(br 102
(ke 4 4 0x2724686590a1963c8608cf3055713f32d71)
(br 101
(ke 5 7 0xa32ceaf97354c12234a5ea72ac89caae4fc4fc6145e845aa6ba96f17558d41)
(br 111
(ke 4 5 0x54c598a309f215712ea2a557)
(br 94
(ke 5 7 0x17e428166a0aea9c9463490a04faeaa095213eba963214bd939244cf)
(ke 5 6 0x469531532ea549735d4a988da8e28eab8489574e4cf)))))
(br 90
(br 102
(ke 4 8 0x2721e65f90232c851fc4d88d1391025d489)
(br 101
(ke 5 8 0xbc97e30cad9672822f2504b3abe2be9f84c8b196f44cc197515f59d53)
(ke 5 8 0x5199e2c610e678a333c89aae598679760fe2a4a097e17a618c7)))
(br 66
(br 194
(ke 4 4 0xc096f26659cdcaeaa093f)
(br 186
(br 84
(ke 3 4 0x22ccf1be50c33d41)
(ke 5 7 0xcb2824d963504cb2f4608879d528e50cc90a397a50ccd0648cf0eb3054714733599))
(ke 4 6 0x54dc52e2e299a2b46586495215733539)))
(ke 0 0 0x0)))))
(br 163
(ke 4 7 0x57c8f8bd314b984faae2ae5f4b9af657d59)
(br 160
(ke 5 9 0x65b16d29971635bcb598a18a47c43d8b2c6c48c49b3152b3943067b3a0cf2dec2ae6022d9f674c532d5f)
(br 169
(ke 4 6 0x25456abe50c664c50cf18a31c28ccb2f539)
(br 171
(ke 1 0 0x17b)
(br 156
(ke 5 9 0x16f3146245cc679225e8953155b17759c56d630314cb664b986297a186332b9ab2af85cd591be57d43)
(ke 2 2 0x31cde97b)))))))))
(br 162
(br 98
(br 174
(br 172
(br 185
(ke 5 7 0x55cb78d6af6354468cf674be99519d6b59713933a355a5)
(ke 5 8 0xbd95713b5a43b2b59772766ab2ece862d3b177675a50c2a3e55d7d))
(br 137
(ke 5 9 0x15728e6a8a39265f41be34c8d2bc5ed3b2e66a86a996b589d8932ae0a12b57d28e0af22c6f8d35acc3)
(br 179
(br 190
(ke 4 4 0x8d5cd9719730c3cc2b4c313933d7b)
(br 181
(ke 4 9 0xcf2340f2468952bc65b3a4ec705733546a595)
(ke 5 9 0x8d2b47991713e186498d6824caf2345dc5d33c6746882cc8d33cff024caf674ab9aa32634d47)))
(ke 4 5 0x30c285952fa6b46933c5ac2e8498712b4d5))))
(br 182
(br 106
(br 101
(ke 3 3 0x3e8b22ceb88b1)
(br 185
(ke 4 5 0x43aea44c5fb4e28e69d71)
(ke 5 7 0xd15c46888d15ac78798d351c45cd30932cd67059acea986f8d351d1f0c796b61c3459b19b5c557)))
(br 46
(ke 5 8 0x37cff0d33cc182be9756a4dc9692e65f46d33c2c4b98cf196d68548b10f330571)
(br 190
(ke 4 6 0xab99e0da468cf55c3e8ab91a608b3a720d32c4ad)
(ke 5 6 0x5d4368ad33a37c6d2e22ce6891a0da2e659c6891a5d4cf))))
(br 86
(br 84
(ke 4 6 0x4ec379161be4389330c75)
(br 104
(br 82
(ke 3 4 0xc3564bc9221bd56471)
(ke 5 7 0x558d69e609a1d4579862ea5e49d8af22c4b89a6a8b49591862ea5a41cd593559d0798ea30d7d))
(br 54
(br 190
(ke 3 3 0xff1a62ae5ed3b37cc3)
(ke 5 7 0x6988b946588799a635a618ea2e252859d7109dad22b2ceb5a5e424c4f97b614d5))
(ke 1 0 0x79))))
(br 190
(br 54
(br 156
(ke 3 3 0x1635cd6733c564d1)
(br 96
(ke 4 5 0x79aae2ae28d571a4cf0eb0a333c79a761463fca1)
(ke 5 7 0x1c12349f22ccf5a467af619e699621a6167704cf0cf2a45d67424c71)))
(br 46
(ke 5 8 0x234ba8a9179157305cd352b887556704599d59ca97041f4bab5a67859)
(br 70
(ke 5 6 0x1bece93b58d732ae27ccf5c44e41fe33c930cf1563cd3b304d1)
(ke 5 7 0x589be1a4979825d4cf2a438234ae20ab0ab2f66789f1a4d1))))
(br 188
(ke 2 1 0xb3959)
(ke 5 7 0x6796f1b4cd8898dcace13e5ecacb5ab48b983555934c952cc618a32265ac9784ed690731664e573564d1))))))
(br 161
(br 182
(ke 4 5 0x17115324c684b3aee1532c4b315e2ed6763c63d6b)
(br 86
(ke 5 7 0x1865c422d2f186b99262ee564a986b5d55c51f0b318615908724cd112a5da762b25c4b48b5959344af)
(ke 5 6 0x1a2e6b824bae2344b98fa39a2b24692a1672cc68857986255592359d)))
(br 105
(br 174
(ke 5 8 0x15a47cb98b396b55c47c9516715a5785f89524c55d470ceb4a0cf674255a55cd59)
(br 70
(ke 5 7 0x16d226564b315929c1662c95e2b22cec692a23e254ad)
(br 74
(ke 3 3 0x47d8524d1f1c42659d)
(br 54
(ke 5 7 0x2cc49adab38b31172b4499590b351d1f05e591037b22598c8ace18f645c15b557)
(ke 5 6 0x91126126d6824449b0ab688f8c10891bd32244adaea8792b571)))))
(br 182
(br 77
(ke 5 9 0x2a623eb895712e2bc459e619eb1865aa6c786798f2a6498568ae9961c16a467d9b55d6b)
(ke 5 6 0xaf30c574af44cb59660935745d8b32b40b33cc6189355cd1))
(br 70
(ke 5 8 0x3c9591a15e55d04d344ad31a0c3564c789d95af2855d7916716b6855d674053966579e62ec95)
(ke 4 5 0x2765c4c283892a56855d6b2765655d))))))
(br 163
(br 171
(ke 5 6 0xbc9e65648d15f314c3062986cd8b4857b362f4d316d1a65ecb3)
(ke 5 7 0xaf19b37c37c66d7b314af82366198a34c2fcc32bc7b8d35ecbd069b3e5ed1f))
(br 157
(br 172
(ke 5 6 0x1571d51692e2daaf61a747c244b498ad28df19ec597315708d19eceaf25ed5f)
(br 181
(ke 5 6 0x19d60c6955f21eaf9be8996712a628655672be5a57b)
(ke 5 9 0xcf85f8bdace628cfabe176cfa1e89865aae2ae4a9832ce6288d24c15e3dc930955ec9b)))
(br 159
(br 121
(ke 4 7 0x17e564675692bc67cacaae62855caf1964d973)
(ke 5 6 0x8717e659892be49865b062cc9f19319a4dada1a5564c518357cab))
(br 171
(ke 3 3 0x18712ad0995)
(br 172
(ke 0 0 0x0)
(br 160
(br 181
(br 94
(ke 4 5 0x19d312174910d325462575)
(ke 5 9 0xcfabe13631479674ba84f92a3dcaf1750bb3dc4a84d98e2cd1f0458c733ece89b0ad34ccb))
(br 94
(ke 4 4 0xd30ba4a98ace85d5d491)
(br 206
(ke 5 6 0x2bd131920d332d8d33e61c87926af95e34c6582bcc524c2bc4992a15f61434d9f32567)
(ke 5 6 0x12aaf8cf1a72fc9360d533dc685752ce09331d5f47c684649670bf56ccb))))
(ke 3 2 0x18e57c5cd69))))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube4_ : ClosedState 279 (0x30009900400000000000000000000000000000, 0x84e002601004000000000000000000000000000) :=
(br 157
(br 162
(br 109
(br 106
(ke 4 5 0xabb229a89a9663f4614a09790bb1e4c5)
(br 160
(ke 3 3 0x18abeac656c6155d)
(br 190
(ke 4 4 0x58c1ccc52d6bf9632ae65cc3)
(br 169
(ke 4 4 0x1870c15e46144b942bcb9a618a11662e591)
(ke 5 5 0x179615a52b230ab58a157460ae6ac87e99758cc315916330d91)))))
(br 111
(ke 5 8 0x1862ae4d8bb56c9aa26186b18c88a11792b57f4d41865f9c2ac93d1852e25f438461af2314a3)
(br 112
(ke 5 7 0x2c6758a31572c6152ae856ab2618bc8518bf2d430c5f95ac8af25195215214661485284cf09c9164bcc5)
(br 97
(ke 4 5 0x2723555d13d55c65c2fcd558c35559)
(ke 5 10 0xb18b32ba322574a325e44d972a428cab95d059976aca6a0b52cc44c979524e4ae98a678ef)))))
(br 154
(br 174
(br 210
(ke 5 6 0x2e65e4cd89511ace85ea726185f89c99d33d7708d0ca254d5)
(br 100
(ke 5 6 0x32eb9ab233a70875b4eb9b0619d5dc675814f42f634e51b0656579)
(br 240
(ke 5 6 0x1770c1b4ebcaf2bd94227abb8b597760d9d06daf2cb8618548a333c2ecd519d36d73)
(ke 4 4 0x4497ece98670b165ccbc9b61a75e4df))))
(ke 5 8 0x598644db5c4bc96b1732ae1734e4b9a723058130c0ad37cb3186bd8619aaac836d912b255d53))
(br 158
(br 174
(ke 5 6 0xcb9872be15f57ccb9d6648619faca877ac266aee2dc951421fa61b4a668df0b333d7b)
(br 189
(ke 4 4 0x2eebbafa57c30a60ab216a69561)
(br 177
(ke 5 7 0x19a47afa604b0b4a1fa65c50b2a19a33cb50db061b0250b0a19aca8df3f4585a516a614b3)
(ke 4 4 0x654db1dec087795f5f465577))))
(br 174
(br 106
(ke 5 6 0x2ad5919a598bd97e33c2ee4ab3a5e4c2abe2ccbb1970c51721725bb4a57cdb)
(br 98
(br 102
(ke 4 4 0xb90f218654b2a66430da50855e4a1)
(br 137
(ke 4 6 0x459462cc6f9422659917608e504d295228238495)
(br 109
(ke 5 9 0x518ca488a91722d65c4c2a821fa674ca94128412e504a95f434ab997d6b461d53)
(ke 5 8 0x8d30c12a709461862cccf056da53ac2a4bf09516e095384a0b3a6149cb4a7594637d83))))
(br 210
(br 194
(ke 4 3 0x619fa6d885674519135dd61)
(br 74
(br 109
(ke 4 4 0x28c329612f4548b9504504a1)
(ke 5 7 0x60ceb0519c25f87087eb16192b098617330d992e2ce8850b997709a5ecc3584cd))
(ke 2 1 0x32465)))
(br 202
(ke 5 5 0x324cd334b99de3c2bd9866499a1526784a9b6cb97d)
(ke 5 8 0x306d398632e57d412fa12a28cbf186504a10c35f4e1070a82678cb8951831de5ecbf153564c9)))))
(ke 4 5 0x6d8ab86da72c89612b6a0afa1415f571)))))
(br 171
(br 154
(br 109
(br 89
(ke 3 5 0x7354c5bcc319e27ca1)
(br 200
(ke 5 8 0x13a4d84f9722ce62ca30b92a46a8cf19b2fc27421ca90a10a12a4df09328cc3)
(br 80
(ke 5 7 0x59cb983149b316a98c599327c10d6f2d63989307365cd59862a662415c21c9330ca3)
(ke 4 7 0xa928c549812e25d4c50932fc79))))
(br 97
(br 73
(ke 4 5 0x5d49e870b22146b38d50b3aa62cccf)
(br 94
(ke 3 4 0x8716a564c090e508b3)
(ke 5 8 0x46b22478e1152354598c50ba8a319156454d3d37c322438c0a7a56437ca333ca10b7aa633d67)))
(ke 5 8 0x324c898f62c62c9b33c1525097317ebb863c62cd9ace4396a09b4f55309b28ccf2cc09754c2cc9f324eb)))
(br 158
(br 175
(ke 3 3 0x33ac899d30d75)
(br 109
(ke 4 6 0x328619de60adabeb362daa98c78a928428589)
(br 103
(br 196
(ke 4 5 0xa92a4cc8a1665952d4ae975)
(br 189
(ke 4 4 0x5dc8d6cc26d9b2cc284c3)
(ke 5 7 0x19b1861b92fab38cd1525982f55328c2a45e986c58498549992cc618bd2d56d)))
(ke 4 5 0xc32ea2845e9866683f4b698954cdf))))
(br 156
(br 162
(ke 5 6 0x564c8afa5b4c89b618b66c2da5999ec78c895954c64577)
(br 190
(ke 5 7 0xdb15d16d36d9b6ec2cc6ccdb186b397731428cb38cd0bd30cb5)
(ke 4 7 0xcd96a5999e0f26d8af9865dd6d0b52b264595)))
(br 162
(br 109
(ke 5 6 0xc56e5b95e4a91e4e12da2da4f87e8c130d7d09f314cb8619fabc8e1284186548549662e591)
(br 103
(ke 5 6 0x70840ada2dab895d16a2b56d36665c28c6196d59ca9)
(ke 5 7 0x5accba262ccc527c5f8d515d0ad2ce5482856b37cc3)))
(ke 3 3 0x18936cb695f)))))
(br 143
(br 162
(br 109
(ke 5 8 0x3665497321cc50bf384182548e130c3555d2b20b694626d8f56c3045ccc50c118a4d8b695238553)
(br 169
(ke 4 6 0x6443c946a099159cc30c3146ba959)
(br 199
(ke 5 7 0xa3326b698a2a4b359ccf0a32dcac82a4cf0cf28cbf)
(br 103
(ke 5 9 0x1862fcc32a4d9993126b38b3ae656418a30d670c516651859ac62ce60832e51ace2ce2fd632a577)
(ke 2 2 0x1c259cc3)))))
(br 156
(br 172
(ke 3 2 0x1e55f5f575)
(br 174
(ke 5 9 0x6186296d505832fa0c560d8936c6782e66299ebb86297518b60d5f)
(ke 5 8 0x1b30db5b55f17559c33ca09892e66d9773145dcaf9895d41756656d6555b)))
(br 174
(br 109
(ke 5 7 0xc509f312508c584a84297ac29751aa16b74cc715262d5f16727c5fc2158b12a67d8331541)
(ke 5 10 0x2ce2dc6156d30cb398a5dc326b399e15616e3142ce628952a4c35ac59d5f27e17528d53))
(br 159
(ke 4 7 0x56cb58c717e564189314db2c6c18ac9632dd6d)
(ke 5 6 0xd298a354b38bf0db18e6dabe59c37c28ccf0629be6daa6ba97d)))))
(br 94
(br 160
(br 206
(br 186
(ke 4 6 0x19e5b47eacec8939112142648c70bb33d5f)
(br 173
(ke 4 5 0x15d5acc198a5f4b6836cb597757585)
(ke 5 7 0x30612a44d7f3155f57434aae9855acb686daba272679712fa628af8e161567)))
(br 174
(ke 0 0 0x0)
(br 194
(ke 3 3 0x2de33d5f5d43155b)
(br 190
(ke 5 5 0x2de7e9faba85498a2ea5aac60fd5d45d4c517559d8f)
(br 186
(br 175
(ke 3 3 0x6449717662967)
(ke 5 11 0x28d8f36c758cf16a31cb71fa315630c8867b1eb18c55bc63c6d863c6d966322c5aa6b696b0fd0fd63d67))
(ke 3 4 0xfd3156d09cadad298d))))))
(br 158
(br 102
(ke 5 7 0x56c33abaabe3bd5b2ce58d811752a6b68305a55646955d)
(br 90
(ke 3 3 0x1812b66795f)
(br 103
(ke 5 9 0x872ec8513626a5189a952648ba8a995f574a10a12942ec65)
(br 99
(ke 1 0 0x9b)
(br 80
(ke 5 7 0x302d2867535574db34eae89aaa62c6af857c973ac36cbb13530d75)
(ke 5 6 0x1752daa995d2cc14aaf8c95f461ac6c59d62c6518bb18659c65))))))
(br 159
(ke 4 5 0xc916a2bec28c28ceb4a2d64a8c536ca157461559)
(br 154
(br 169
(br 109
(ke 5 5 0x302bcade5d45e4972ba12ebab025096f2ba5085093a2cd73)
(ke 5 8 0x9f204a3136ba99230c638899590a35d428cb5181644cf0ac97532495))
(ke 1 0 0x191))
(ke 4 5 0xcf2d4ba95917517530c7353954c1955d)))))
(br 185
(br 73
(br 159
(ke 5 7 0xaf85da5e384bf25e5198a2ccb6ab65844e55f2e4614a10a1574db)
(br 162
(br 103
(br 179
(ke 5 8 0x15acf9391ab69cc885daea2eec9a6a2fa2fa5498a2722d44e48b18e2a4e1)
(br 188
(ke 4 6 0x2a6979753141465dd534d4322bb95938458d97)
(ke 5 9 0xba8c731454d350c52a458ca99666298abe9712da5ac5dd532ba166acb8216631c5d8979532a5af)))
(br 109
(br 179
(ke 5 8 0x2ecd5b6654da7272628548d39421722a5914d42fce1)
(ke 5 8 0xb90a95f52f2d61aaad8c7aa662856d9b1634bc61cc7aa650858d2f31e54cb3))
(ke 5 8 0x65cb38ad59c2d4bf2b27085a966176384c530c314518bf12f59cc7)))
(br 154
(ke 5 7 0xc1b4e0cf645392b4b91e4cf604c1284c316631cb51920c9314eb5d4568c14e4c99812ba5d559)
(ke 4 6 0x19e332a9aea2a4ceada9c8a9aba2725d559))))
(br 80
(br 162
(br 112
(ke 5 6 0x2dc75832a4297e6d85188b1911a4a995a22ca933c2b4a954cb38b3aba564c3)
(br 103
(ke 5 7 0x13528cc12b4a315d314e29a55e4a969c448458b31762dc2cebc9525a8cb85d5674d591)
(ke 5 8 0x1674bc2259b0c554cac8ba8b198a2a6cc831599574ac83fb824d56f2ba18ad28bb5e5a703f5852a591)))
(ke 5 6 0x2d4c136d81604cf28c64aea9a86286542fd9b36d3f0a333d5d))
(br 162
(br 109
(ke 4 6 0x2944e870ace16d644a92fc25ed298a18a304b3)
(br 106
(ke 1 0 0xb3)
(ke 5 10 0x1d60b528c5388b0b50b55b4b30469666288982d4bc88d2b5672ba58cd2897ada5f8c528c2d4b32a4cf)))
(ke 5 10 0xeb2dc314574bc97e25e628b36953f36c36d590b698a5646955d33c26a5d45dcb333c2ea649d636d53))))
(br 192
(br 80
(br 154
(br 169
(ke 5 8 0xfd051972175614c136c12624d8728cb79b6628c905a85ab22ba99e1752e45d4c109f314678519ab30cdf)
(ke 2 1 0xc160d5d))
(br 174
(ke 4 6 0xdb33627cc506d9fa2153d13d61465d75)
(ke 5 8 0x19e36cca9523f4c4ade58cb384a8db1be12aba9fa1b6c2a7aa993f)))
(br 158
(ke 5 6 0x13f2ee27e6d8ceab633c191324b30c961d531892da4d567)
(br 159
(ke 3 2 0x57470ada694db)
(ke 5 9 0xcf644bc861d7516d64461d793253519917733d9154c2a56d2c209526aa9abe9c8bcaba1354e559))))
(br 162
(br 112
(ke 3 4 0x30a33ca91be568c5)
(br 109
(ke 5 5 0x2f2628a33bd751852dc54c615633f430aa996319159ca9)
(ke 5 8 0x9b2a616713e56ab29a9850b730a64454c9b5d422c5198a2f21792b5672a4cf)))
(br 154
(ke 3 5 0x6fade644ac8a333d53)
(ke 5 8 0x6542a6ccaea2eac2a7a4fc2dd6337cc918a0a32c6629b616e2c66295f33d7518563541)))))))))

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H4_R1_H2

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H4_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H4_R1.H2 := by
  intro c hex hav
  obtain ⟨s, hm, hr, hb⟩ := hex
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact cube0_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube1_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube2_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube3_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube4_ c (not_goal hav) (factMask hr) (factMask hb)
