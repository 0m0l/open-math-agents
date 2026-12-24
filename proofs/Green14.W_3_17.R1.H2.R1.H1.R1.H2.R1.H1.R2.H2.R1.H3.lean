import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3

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
private theorem cube0_ : ClosedState 279 (0x4000018001300000000000000000000000000000000, 0x204081020000166002c00000000000000000000000000000000) :=
(br 103
(br 215
(br 156
(br 179
(br 189
(br 175
(ke 1 0 0xbf)
(br 196
(ke 4 6 0x13d66c9d9c622e4ecbf14217e7a8f1)
(ke 5 6 0xed5045f8bf4ecd98f3196b1b361963ccddb7ebe86fcb72fa6cd65)))
(br 157
(ke 5 6 0x1b318d1da63d870b51caa08a510d2d4264e538c31e264e55857d)
(br 101
(ke 5 7 0x2e663c3b4c6aa614a5f414e789dab99892da634be96a14a0a75cced2fd9b)
(ke 5 8 0x2c61165f55731a2ec22cf35cd9b0c6b76a9866c3b5532edab))))
(br 158
(br 177
(ke 5 6 0x2e6c797b32a30e2f6ccaca6c58b32a6445ccb56c46c4e566c234294e56657d)
(ke 5 6 0x66c2dd8b16507197d22d9b55d9931255ce357c55d7d31e66d7b))
(br 137
(ke 5 6 0x2f672afa63c72ac65a9c61c6c6aa60d554cf51c671aba19686aa61aa3d4b70e55f573)
(br 123
(ke 4 4 0x32d733363d5733555f62c43563)
(br 95
(br 157
(ke 5 6 0x19f2c61655e58b30e2362ccb70e323dad322bd87198b3225ed57)
(br 171
(ke 4 5 0x5e4af9632e61da22c31472afacd97b)
(br 205
(ke 4 6 0xcb3b45aaba6a99646d5f11b5f432d73)
(ke 5 8 0xa519658c3951b26ab6865a1a5745e45b58d2f67683488d5f58b014a729565b8cb5cd5f))))
(ke 4 5 0x38ccd9962dc635535cc32d63))))))
(br 157
(br 141
(br 158
(ke 5 7 0x6c56366c6c4d6963755612d4e30f119a394bf1632cd7d)
(br 95
(ke 5 8 0xbe9ca336b8aae61c55d7d19131a61d6338c234c58d50d698962ce55ec5c4334528c55ecef)
(br 89
(ke 4 4 0xc8b12bd8b196a31ab0889)
(ke 5 9 0x1262a45084996a17b29c7b15e1022a48f38c24c47829cc93bd61053af658c89))))
(br 121
(br 179
(ke 5 7 0x17d2cd7b2c2166c485f58d30e1e23257b1b45ec3c4c6b125a8508a70b51ac314669062cd57)
(ke 3 4 0x2f25099aab97b))
(br 171
(br 91
(br 197
(ke 4 4 0x5e4bf17d282bd97e6253d)
(ke 5 6 0x68c575413129eaf617ecf8aeb1ec7b46c498d1b33121c62cd7d5ec63c67cdab463326c5895c567))
(br 179
(ke 5 7 0x2caae8e35f4c799519b3541666aae219a14a6a860b1e5f589)
(ke 4 5 0x14a29ce317d18f3bd3d1aa5f55d62cb89825ecbf)))
(ke 5 11 0xb382fd5f072afa7296516a31ec48d5635670be97ec58c798d58cb71671222d4c10830bf38d7b))))
(br 154
(ke 5 8 0x1aa312312bd8bdae69e8b295f1aa6cc8b62cbf12132d57)
(br 160
(br 141
(br 158
(ke 5 8 0x8f17d395170b91bb2d4294bf66c2fa2fa5487110a5f9ca17b1ec389dacdac62fa5bd47)
(br 114
(ke 5 7 0x5f59b2be14a5f8ab1892a57b3342fd910cd1522d575)
(br 102
(br 205
(ke 5 8 0x2147696a35442ae610a5f82be58c931ec459c617b38c3b45288558c8f0dd9da3543b5630a521489)
(br 62
(ke 4 5 0x1422245a8b89aa2fab0885)
(ke 5 9 0xab90a2ea1c6b08d508d152284549262c2468a11b4584812d44485ccf12142f)))
(ke 5 5 0x5b87894a1262dcd52fc38c57cb538d63065abe16e285535cced))))
(br 121
(br 197
(ke 3 2 0x66952a9957)
(ke 5 8 0x54c5845f5752a6658cd8649de2cc3547a996bd93d116cd8d50be9ae5ecb517b3345d821ced32d73))
(br 106
(br 171
(ke 4 6 0xbf16e2fd7332c2fd7b316316294cd)
(br 186
(ke 5 7 0xf67295323cbd8b88ed32c19a7285f8895ecb70e10bb19a31c8911d265990b913231d5d)
(ke 3 3 0x7297b31a17e3355d)))
(br 101
(ke 5 7 0x1f4bd9ea0ed294e55d4192388e2449da6b4b89da7a8204ed395752d414a2fce50871713127691d2d557)
(ke 5 6 0x1bb2acb19530c6abe54d8b05fabe1c2a9af619a63c2fc6698f62d57)))))
(br 171
(br 158
(br 141
(ke 5 7 0x17b2a4cd182be8e51731ae38d7d66cb51736545ec64462d7b39439438cd12d589)
(ke 5 7 0x29c5f57d2c66557330466c2d4e70b996ec48b29e6c591637e6cccd95f07b1dec785f8b76257b))
(ke 3 4 0x19a574e334665d1b))
(br 141
(ke 5 10 0x8985a8e305a9c63951361c5d41823225d45ccea91317eea96ad8b36b1afa6253d1ad2ba44d5f)
(br 121
(ke 4 6 0x6259b1895ecbd94e35d6317562ca3953)
(br 176
(ke 5 11 0x3760ba99a28e63cab6ed3d5cc57d8b15f5ec38d532dc5ccb187198f16ebd871b16608cb)
(ke 4 4 0x6ece366d5310d66db15cd47)))))))))
(br 157
(br 113
(br 156
(ke 4 5 0xc39ca354634a51eab3979)
(br 141
(ke 4 6 0x19730e5e4c58cb86459766cef99f62cce99761d7b)
(ke 5 10 0x2cec685baf633e51b1663c2d460ace65cbd819ab3982b897955c5ec16eb397b55cd5)))
(br 119
(br 171
(ke 5 5 0x8d8c165c5f97e305613345ed3d2cccd324334c131a2fd67)
(ke 5 9 0x6089e9972fc9ea36236b0879ad62c263cbc982bd81927aac216b3951b6345acbe87aace63539))
(br 179
(br 95
(ke 5 5 0x1465f4628bd97d5843945c4cc9aab586a8b897d39557)
(ke 5 6 0x6ab0e34c538bd99f166b087aa7263cb896a2cc14e5b8b539429c6988f3d557))
(br 171
(ke 4 5 0x354b727a2d6cf85bafa728e7)
(ke 5 6 0x1651aa1265f4e546c1976359919119f5c43347899a51b32c3834cf75756b)))))
(br 163
(br 141
(ke 5 8 0x66cb08b0a3e1aa11e66b0e2ea789ae0d32cc6b9cacb8bea2616d72ccb97d19f5ec5b4ba97b66ce3)
(br 181
(br 119
(ke 3 2 0xbaac26093d)
(ke 5 7 0x1ea1ca334d53d51311335cab664e11ea3943c47aa3edd8cd91f19b35da30ba9aa0c561cab97535d97))
(ke 4 7 0x71b36ddb0e65c33463ce35ec47d5735479961)))
(br 156
(br 171
(ke 5 7 0x6993d1650549cabe9792fc1de698c599f62cc897939465cef2fd6b)
(br 169
(ke 4 5 0x16b2ba21aba9753545ac8d21ac6967)
(br 181
(br 198
(ke 4 6 0x469a22823c47d167235991a66a90d)
(br 190
(ke 3 2 0x5f8bf67ce5)
(br 99
(ke 3 3 0x3d4bc98a18a3d575)
(br 216
(ke 3 5 0xd562c778cc9ca86979)
(br 225
(ke 4 5 0xc5b3217eb697e574868b69ea0f51672fd6d314a3)
(ke 5 7 0xc53bc708e51ea5041ea629e2628e51ea6fc1ca28d8b2dc665671995e4bf))))))
(ke 4 4 0x1d736666c28c89b1e19b3957d))))
(br 160
(br 169
(ke 5 7 0x1de8d99a1965756b224d50d55d431e659c60cd2dc3356b0b53256117b2ea5b45d4215995acf5)
(br 181
(br 122
(ke 5 6 0xb288d132e088d5f41f4529463ccab91ab8855c8d132cc846822571334d5)
(br 114
(ke 4 5 0x2c259c8d14a354a5334334a92fc5953d)
(br 158
(ke 2 2 0x1526695d)
(ke 5 7 0x2e45f90a22465cd50850ab355610d5224f10853bcbf3340ef46c6a99a52842865c5f8da6a833571584b5))))
(br 183
(ke 5 6 0xcf85bac22f662cddafa3243d464b16cd8bd8cb63d57)
(br 171
(ke 5 10 0xf35ec396be99562c37e47d7b0cd3345f8e31eaba992192b88b3872b76be83957562d9b17b17b32d8f)
(ke 4 6 0x31672a3a64af62fa798d55d419f3d472b1635561)))))
(br 181
(br 158
(br 178
(ke 3 3 0x2ce71460b0e69957)
(br 105
(ke 4 6 0x66982898c311a236599670cd152304ef)
(ke 5 7 0x35c4f8ef2a4e52fc46b3617e618336b396a3d83bccd1ea3c5c5)))
(br 203
(ke 4 4 0x33261c558574cb2fc5957d)
(ke 5 7 0x3c4c127cb28d562c44c6b8594b72fc2fca11655f5bb05f86ab3ec586aa263bcf5)))
(ke 5 8 0x18b2ea0cbaca39d7b26a4856559473a7a2de1ce9ab2a1cebe832c8dadecdb16ab953)))))))
(br 118
(br 158
(br 102
(ke 3 2 0x54b1e368a966489)
(br 113
(ke 5 7 0xb397d15763caf97f5ed9917d1476c4afaea19957d3915715728eb996715757d89)
(ke 5 6 0x3325cd9955c665751732be236b3b1216a57d391890b54e4332478bf55ce7)))
(br 95
(br 156
(ke 5 8 0x5ed170cb59d9f2e65ec1b58b0e75e4355750cb59d5f08d1ce3553b)
(ke 5 5 0x57c8ba6639c664b8a76bf88b8e766d350c4a66af99959cbc9714ed57))
(br 137
(br 68
(ke 4 4 0x21a2a49a8ab89baf6b888d839d3355d99)
(ke 5 9 0x11b2445a9330b511eba9c650c62d570af16e46ca195726c5cc2bce35ec54ccb))
(br 102
(br 153
(ke 3 2 0x77b122a4af)
(ke 5 8 0x77853a36718c4864ae2a1850ce34dd7b0a72f638c4ecc355c2dc1863694e2bc4dd7b22455ccb))
(br 185
(ke 4 5 0x4e4afa8ea1aae2be9c8a18ef4cc18e9c93332d75)
(ke 5 7 0x19699ae262463d630e34dca1936cd8a1996136336718af99699aea13938d3b))))))
(br 121
(br 119
(ke 5 8 0x26ebe88709b4ec99af6594c93343354705099a52935)
(br 87
(ke 5 9 0x59866ac21dc4849b3554319611b51cd70b99aab383166b96a3353d)
(br 55
(br 191
(br 102
(ke 3 2 0x4daae5ecb7)
(ke 5 10 0x17511d48416a538be94726ad89892d4d70d131d3d0b30d6474e70688c71361366ba4259cd5))
(ke 5 9 0x4849b9730d51eea18b8aea2e6be97b2dc9b8d72fa51c9999a59c5f43359905aafacd97b16562d3d))
(ke 4 6 0xa1afa32cc70d329c5f4d70d12dc2ad47))))
(br 115
(br 142
(br 95
(ke 3 3 0x16358499957)
(br 157
(ke 3 3 0x5ed3d38c5fd43)
(ke 5 7 0x5cd2151cc597b17b28e66d212ac24c3d92aa1838c1ac9363d435ec50cbf8e32ad3d09e8af254bb)))
(br 106
(br 174
(ke 5 9 0x336bf9c62dc5852118e55c2fe9a98962c0b74dcabae2336c49395ec55d3b)
(br 182
(ke 5 5 0x31e9997b3dc6246d38d130bf9eeb885b822d9b4d4bf)
(ke 5 8 0x2665fcab94316f66c57c38d3726616ea1af617f2fd3b2ea2fe2862fe6b91305bafe5f93a5d5ad)))
(br 158
(br 176
(ke 4 6 0x126d68f60d6c5b1e5f4344b98e32ac3453b)
(ke 5 8 0xb29632de2deca8b99d56c4e0afa59462c9db2aab8d8aea18934539))
(ke 3 3 0xabafa55c8d2fc38d7f))))
(br 119
(ke 5 8 0x55d3b28e147196438a9ac255ccd0b0af655d674ec27666986648ab)
(br 113
(br 106
(br 175
(br 91
(ke 4 8 0xd290e63cbd8aeac64dc9115d55cba8b5)
(ke 5 8 0x23cab8abb1e2aec591b07b66d335ccab23662cb193b5fc2ac1bcbf1262bd7b))
(br 87
(ke 4 5 0x4998f10e1872d47bafe55a8e1564ecb7)
(br 71
(ke 5 6 0x17e9d8b54ecb7336266c785b85bb1ea985d4b519b2ad47)
(ke 5 6 0xb51568b8b386b57f4ec4ed572fc51cbfa765ec559352fcb7))))
(br 100
(ke 5 6 0x4854727659c4eccd0b5584ba92a2c25d50d19aaf855c8d133474bf)
(ke 5 7 0x26c8d15631e5d47b1215f58f2ce58c2553b17551c254bd8c78bda4258cb550d1d11d16a55ca5)))
(br 120
(br 158
(ke 3 5 0x9d92a5ec344b5474b7)
(br 106
(br 102
(ke 4 4 0x5c46d2dc6b8bf55c62533)
(ke 5 8 0x13b2ae5f85f8b733a7b85fa3a2361662dd3b59c5f93957ca388996e3dcb3ada2865ec63cc4ada5c575))
(ke 5 5 0xab89d0d71eccd3241b547266669861a25ba864cc2dc2fcd34ed1d)))
(ke 5 9 0x1865fd392ddc513b75c5fd9b14345c16eaf93b4d44ed8f0a196a4ec23cab51cd5))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube1_ : ClosedState 279 (0x18001300000000000000000000000000000000, 0x4000066002c00000000000000000000000000000000) :=
(br 154
(br 121
(br 155
(br 169
(ke 5 6 0x326312b18635930c53166a8c131676b0aba831a304ef5d573)
(br 171
(br 157
(ke 4 5 0x5c4d08c8966b8859ade5f593)
(ke 5 7 0x302d093d3046bb1215a15a609ce3545ccbe9364f4d71832ea98b3613662d93))
(br 159
(ke 4 4 0xd5675831666a8c564d59)
(br 172
(ke 5 6 0x9e8c98c51ab17364cd52cc27abf89f09b64d9d27ab79821de628ed1aa4ed7f18358d85)
(ke 4 6 0x2f29d982b783056f62cbf973)))))
(br 158
(br 115
(ke 4 5 0x2b2b98d755c568b90b318b35cc1)
(ke 5 6 0x182508f51572c65685646797d304b50ac97332c565635656b2ea6b8658cd98b35d572d4f1))
(ke 4 6 0xab9ae594645531a618a594ba9e228e55ce7)))
(br 156
(br 137
(br 115
(br 173
(br 200
(ke 5 6 0x23c9d67c66d935b419b5b4b55d4728bb91ecd8cdb26b69aa674ad)
(br 185
(ke 5 6 0xc98ad1ecc99aa2f456946678e58c33365f85e90d19b5757f)
(br 195
(ke 5 7 0x11e6185097e17ed786ec8f35ca12fc4db4e19b6a451afecf8478a30ad284c999e2fe69caf)
(ke 3 2 0xb52b59b2fd5d694d5))))
(ke 5 6 0x5f4bc99e5fc67ae6ac9650cda8eae815628ccf5cd53))
(ke 5 6 0xb58fb18f1f6ac95315d15aaeaba568bf394ae96d3224f9aa0af51c4f8c334d5b))
(br 173
(br 115
(br 172
(br 81
(ke 5 7 0x191336b696a274589125aa1a2cc4e9aa21a11e608869aa76861c9b0bf5ccbd)
(ke 5 6 0x2ccb5059887284bd162cf936868bf9ae2fe599aacdb3ec397b19b5fcc88ba97f57c8f))
(br 186
(br 81
(br 205
(ke 5 7 0x2f4a1304ef17e37ed2864dbf30e6dd790fb0bd4345f97967c67d7f)
(ke 5 8 0x6a9c62d45e4ad1722c416c438b3355910e59de34ebf99f0ef54d730ed1933542bd6d1332f587))
(br 95
(ke 5 6 0xad69c5a8ae859ada6a8768ad5fc5fcbd0d797f66c2d42845e98e39666d9f69c8f)
(br 88
(br 86
(ke 3 3 0x34c790c72842f57f)
(ke 5 9 0x21a11e5c8894346b86a46ed915b47d17f2ccae9aa08923c2d45fccf9aa4d97a0e32d4c1))
(br 201
(ke 5 6 0xed2be4798e2da6a86399119d67cad0ed2d423c57d3318e67cbd)
(ke 5 5 0xcd8a1355912b4569decf826c7b2d5a715f15f31c19b31da767c8f)))))
(br 88
(br 200
(ke 5 8 0x19366c69c8f19f57c69cbb9666a864c66c8f2be6a96a2b56d)
(ke 5 8 0x6b88f734c2b4ed4abe66c3c4ccb0a65439ac3b12b6811ee697a3045696d5e42e65fc395797355d))
(br 95
(ke 5 6 0x728b2b4e2f2af8bc8bfb5e1aa7d85e8b5305792ba50b361771a757c55d9b5b591)
(ke 5 5 0x678b93b42bc599aa13a6a8c35b4ad21c6b89d1665e4b5)))))
(br 125
(br 112
(ke 4 5 0x57461b3e56428d830c19422d4ad)
(ke 5 6 0x5186d13a5d4ad13a574e50b533a7884eabe4f8c751c2fcc35b42d660da5574d5))
(br 120
(br 118
(ke 5 6 0x38c67833c71946ba830ca316ac593a6184eabe13e67ada5f84d8c103897e26c33d7331559)
(br 103
(br 182
(ke 5 7 0x5cc312b9aea30e5dd590ddaee146c988f2c4d508917e2c4b51eac895f)
(ke 4 6 0x15919d564bf2d6624bf5cc57d75173614bd))
(br 182
(ke 5 8 0xa30c195f35c5a91a16a28c9d17a1a92fccf9770d73165f8d49ae4f8b35ac1626ba8e061b325d4bf57cd5)
(ke 5 7 0xc513a0c3734ce8afb3a4d86197eac8186ac88f3558518539a142ce8b35d4bd))))
(br 175
(br 90
(ke 5 8 0x2c4e31c2d4b52bc9daba8d2b061da5e5911a556433e60d790658cf1c6224ed6456d067ce52f565)
(br 182
(ke 4 4 0x5d433ccf9aa7a8c89753b4bf)
(ke 5 7 0x19105eb4a1daba98e2ea5e5753b4c89590bc99e5d47291e1daba8cb30d9d2fc2f565)))
(ke 4 5 0x5e98e77ada5aaea564ab99e16b33cbf)))))
(br 185
(br 115
(ke 4 4 0x57c9f8d55d563564518c2aeaa9957)
(ke 5 7 0x2b21da5a959354e30b535d5f06a8bb9daaf96317755cbf03bd7554c35438cb7564d3))
(ke 4 7 0x2fc718c599e16a6a8d71592be7d8af9a60d558ce7))))
(br 171
(br 155
(br 96
(br 115
(br 53
(ke 4 8 0x71ade5d58b17b57ca99932fa17e9d95b)
(br 61
(ke 4 4 0xad27a2f6b989d9c6b7adeba8a30ed6557567d5b)
(br 69
(ke 5 7 0xae3546badecd82ea9897e718af8bf24c10c2ba762e219b32423cb5186ba85a9755f55b)
(ke 3 3 0x1592855d19d5c42fd7d))))
(br 118
(ke 5 9 0xcd97126c698e34843545b8b8abe5f93d17527ac482e6698bf28464aba2e266d59)
(ke 5 8 0x4d97a5c5832ea2fc26c136bab3a5e9aa4f42be2beae9aa7189d89d89f30cef)))
(br 106
(br 173
(ke 5 7 0x4f88f08f2fd9b13b16273b3e3c58933e479ce5f867c644bf674c35c430cba8618bf2eacfb063426255d)
(ke 5 6 0x574ba98f5ec5ed8319d1662dd8d1c6276598b789f0a32959d5c593))
(br 91
(ke 4 6 0xe732663cd09894ed833165985f8d32f660d31)
(br 152
(ke 4 6 0x1a638c67c5f8ae8c928c5aaeacd863d7562ce7)
(br 173
(br 193
(ke 4 6 0x9f1bf1ac5993e7286a4a13bcc3)
(br 157
(ke 4 6 0x33a62db15f59d3bd7d1712fcb7b2257439d89)
(br 184
(ke 4 4 0x3bcc75bd7517e19166d9f)
(ke 5 9 0x18b2bacd8be84f9a63d9910f66399228c5e85bccf91e6185097ecdaea3362f589))))
(ke 2 1 0xc339d71))))))
(br 173
(br 185
(br 115
(br 106
(ke 2 1 0xc4993)
(br 86
(br 186
(ke 5 8 0x1cd3224d8ef17ecd831cc36a438c778b31952fdb9064b2a19ec8b4e1a96bd7d16f0619425f8ef0c32cd89)
(ke 4 6 0x67cccb36cd8c36456d27a5f467d5d))
(ke 5 7 0xb32f4cdaea654c48d3afa9e86853d0619aeba96a1753b4bf)))
(br 105
(ke 4 5 0xc95d57d5dc5f8ad2fc6aad6678116569de2fcc3)
(br 100
(ke 5 6 0x35c778568ed2fc5faea5b4ae9aa1da384c315d1915dccf)
(ke 5 4 0xbb996589771dabab126786b97528ccf754b69752fcd5))))
(br 120
(br 205
(br 106
(ke 5 6 0x23cc48c32fc136cf962b68c1b3a0e726c6a48f0b135c3142f5a92fd75)
(ke 5 6 0x2c4255750e713a9e89e99624c4b13632c5dcc32fc11e7187397e13e658618e735ca3))
(br 200
(ke 5 6 0xed30c3126796d33c648ed2fd6b1cec9962b68b697e186ea8bf5b5650ed5d4d5)
(ke 5 7 0x1865f93d33c33c4f57518b6c53d2d45f8c530430d83)))
(br 115
(br 96
(ke 5 8 0x35ed395a33665cc496a62c2b59d1663bc5698b75434e56aea32a624c5850b425a835d992753d)
(br 86
(br 200
(br 186
(br 97
(ke 4 5 0x17d0d610e508c90a14c42c4b3)
(br 71
(ke 5 7 0x3847b17e0f667b762cc2ccdd9aa336354354638b569c87)
(ke 4 5 0x1925999d2627193e6989897e10e678678932cca9)))
(ke 5 9 0x66417ecebaa1d52c42c4c30479466a9773366a85499230cbf5b45b58905997ebe83857d17d62d3d))
(br 186
(ke 5 9 0xd4b4e23db10e165469d99312d78cc9891d96550d18921acb8324394e16c59d0b30bf3258b)
(ke 4 6 0x16a2f46d69cc59ca3165ab6262420d99)))
(ke 5 6 0x2da33a2ccbf1712dac9975274438b90a312e5988689d045a1aba9622da116cd93b2fc8f)))
(ke 5 8 0x4f4e51213d417e729862c40c33bc67962648e119610d33c0f66795a242162649de30cc1))))
(br 152
(br 185
(br 115
(ke 4 6 0x6b991186568568a9304bf22c2fc9b)
(br 100
(ke 4 6 0x5f86796d3b47196d2fd910bf60c66d75)
(ke 5 7 0x16eba8619961da30c624cf0c316e5fada16e16267ad6b5b125dc38d9b2fc2fccb0bf30cd3)))
(br 115
(ke 3 4 0x17e26cc962d91)
(ke 5 7 0xc335c718c59651365b419e2fce35ecb709e98633c9909d27c174b719218b5b4ed644cb)))
(br 158
(br 103
(br 101
(ke 3 3 0x5956b18b5f45cd5f)
(br 86
(ke 4 4 0x4ece72be644e70e75f58b0738f65ad73)
(br 96
(ke 5 5 0x1de5cc5ccc59e22f62f6be9ce1ce9db16bd9c617eb987396b35d5f)
(ke 4 5 0x1c69dad6c59e268c9d9c6af8d718b2d662573))))
(br 96
(br 115
(br 215
(ke 5 7 0x5cc718af89362c62ce32d4718bf66d735f48b05f8d6bd8778be97e2cd3b)
(ke 5 5 0x316c5b365ece32fe5ed5f0bf5cc316af8bfafa5ccb5))
(ke 4 5 0x7898616aaf8bf09f32cf10b6abe3366257334ced))
(ke 3 3 0x32ce12dcf117339cb3)))
(br 115
(ke 3 3 0x645912e667977)
(ke 5 7 0x18b38d5f05b8ed2d45ece32ea5a99e3261825b86095333c5ac564cb5dcc91770d52ee5accf2fd73))))))
(br 181
(br 106
(br 173
(br 120
(ke 5 9 0x2c4cfada2dab2959159306c28cf876a765f8ac99f5fd593226253b2e25b4bf67467d75)
(ke 5 8 0x35264c5f86a575171674c2817ec29daac8cc8f55b55f19730caea762ba5f8ae8bf6a44fcd732631cfb))
(ke 3 2 0x2be9faa64fd73))
(br 101
(br 169
(ke 5 11 0x4fb36ad8f6a26c69da574708f12ea6793f1deb98d3)
(br 172
(ke 4 6 0x33a9e9852fe56d3d57c1ca3853d3ec60573)
(br 158
(br 175
(ke 5 6 0x558d733c709626356d15b5d4ae93e17364cad9860cf0bd56c60afa0fb384768d7615b1)
(ke 4 7 0x9f8ba97e678ba98617530cfb2e6ad8d3))
(ke 2 1 0xf12c55f))))
(br 120
(ke 5 6 0x35c5eb3aaca7a1814f5732daac97517e2d4d717eb686786bb629e82ccc534d5b)
(ke 5 8 0xa9a1a3b42fc23cc305ab0a6babe08f56c4f4bf0cf116a3859a7a778d717eb9851cef06c55b3bd3d5f4d3))))
(br 101
(br 186
(br 175
(br 158
(ke 5 6 0x1da30cc13364b8c314ac288997b05aba216ab2ae66797b3c433ce509f3b45ece107db623a2bd92130d5b)
(ke 5 5 0x35e324ed09f34c78ab62e63365eccf5cc38d792d513))
(ke 5 9 0x5a99e609923bc7899154cb195905ccf133cbb89f22e0f154c5f8fb30d5b))
(ke 0 0 0x0))
(br 186
(br 163
(br 173
(br 125
(ke 5 5 0xfe28c2d467ca323c57c4798eae96d1872b430d970ad5fc9f)
(br 120
(ke 2 2 0x2da598d7)
(br 115
(ke 5 8 0x30e1ecb530ecf91e57c26c324af16631d7f0b318e2bebd8ceb3ec982ccc399b34a478c3b265cca3)
(ke 4 4 0x64cd316a768b12d4e334c718d73255f))))
(ke 4 8 0x33cbd9535cce711316d38d5f16d5fc788fb))
(br 169
(br 155
(br 79
(ke 5 7 0x62869b3eada1ac89a910d10d39c768c51e2c2835c6999356cc785a8f16158b)
(ke 5 8 0x37264cc4b9aad8c98635b963d85376ea8b735263cc9b22478bd85d847b36c28d4b261aeb9869cd756d5f))
(br 173
(ke 5 7 0xc909091e698d399f172d788b2b5916ec23d9339c35cf1)
(ke 5 5 0x1c6112c88c939d130c11c60f1304d70d30ad2d439d1333d73)))
(br 194
(ke 4 6 0x1367d8b32d47883c4c53b425cad8b30f26e50d)
(ke 5 6 0x5fdcd5dcc98cf90d56c56cc9ae61e2c1aee3063c55b1972e6695932ee38d832e61a660d5b3259d))))
(br 182
(ke 2 1 0x57d47)
(br 155
(br 172
(br 157
(ke 3 3 0xcbb72dcb1a64585)
(br 193
(ke 4 5 0xc35bdbd30a37616e718d59563ece35dd8d)
(ke 5 7 0x1f6d997331e326cd8c298d0e364d5f2ec5f8b337e3ec3ed9319d38d77)))
(ke 2 2 0x33eae963))
(br 173
(br 174
(ke 3 3 0x33e5cda518667cfb)
(br 172
(ke 3 4 0x4ed9118661dbd)
(br 194
(ke 3 3 0x13b39c5fa767d8f1)
(ke 5 7 0x17e44c90983086b7ac88f16645f9832264859d1b10cfa7e5e99d090a7610d4ed9161d65))))
(ke 2 1 0x44d47))))))))))
(br 158
(br 114
(br 103
(br 160
(br 101
(br 90
(br 176
(ke 4 5 0x488992ce62d6517a2b481)
(ke 5 8 0x5f91e0d64c8be9222ca6859b2d60bf23d7b18f2ad7518f2d66849958c61430abdace5955f))
(br 85
(ke 4 6 0x5ac2b55f0a964d8f5d4b0b1665d630baac6594a5)
(br 95
(ke 5 6 0x13110208555ca50ad14a5e9a12c657ca51671634c4ad24457c14a5ad750b390a585a158ca9)
(br 75
(ke 5 7 0x17d1fc5f4912ba57cb08152cdaea244b0ace1da2dc167244bd15abe85f49129557)
(ke 5 5 0x2c65ccafaea2e6be9572ca4c9850992be2e657ca95d4bd)))))
(br 141
(br 107
(ke 5 6 0x4ca8e55c970975ccb5858ca92fc5942f5610b3264b5)
(br 185
(br 89
(ke 4 5 0x2ca5ad2f14a2d6d385584294a5ad8f)
(ke 5 8 0x5a8ab96566d634c458c989565385d53114e568cd95d2c62acbf0ab9c65ac614ae96529d8b))
(br 113
(br 171
(ke 5 6 0x31eb1b5ed196acd85a98f62d752ca0bf0bf24c2fd9b6bd7b)
(br 177
(ke 5 8 0x31e322be8cd9615ec6bcc7897754b56bd7d30e1612ea69daf5ec66cbf68c264c797b19b69d8b)
(ke 3 2 0x5edaf62d61)))
(br 197
(ke 5 6 0xb35d5c527d572f6ae8568b5aeab18ab8bdaeab285e8b2a765ad61)
(ke 4 6 0xb79750b35ec5eda355c2ca599a35ac6bd61)))))
(br 171
(br 91
(br 157
(ke 4 3 0x16517ebd9c66bd7d18b59567)
(ke 5 11 0x17d59cb98574bf1ae16a4797e1c43e88314e2cc8b62cbd8bd96716b5cc7b))
(br 86
(ke 5 7 0x106deb12ae99116b634262b58b5b16ba84edaf16659d7d)
(ke 5 6 0x73af666d672762cebd8c5ae6538548b396a598bd8b316b23d6b342294b283585888122c8f62cbf)))
(br 151
(br 179
(ke 4 7 0x2f6b198b2d6ba856afa5942f6be82d49968561)
(br 185
(ke 5 8 0x17b264ab5d44cb16b18c5ac22d62d64297e2c22fcad1de0be956b1855b165acb3)
(ke 4 7 0x2d62fab197b2ca16eb0b165acbf)))
(ke 5 6 0x63cafb162c65585f5674ec35cb2ad631617eb38b31322f57b)))))
(br 120
(br 156
(br 94
(ke 5 8 0x13e12e16e4785955729c8108363ca396b17d5ecb316523c55ca72642cc23cbf14e134b1)
(br 190
(ke 4 5 0x58aae57daf02d57b55d8b0685572d567)
(ke 5 9 0x35cc595b166332b386d0a72cebd8bdaae5885eda903dabeba959159614b5)))
(br 101
(br 171
(br 190
(ke 5 8 0x3e827d9b17e479520b517497038b3263cbd6745998b0a959c9104bab6336cb8cdae662c25c5ad7359c99)
(ke 5 10 0x2d425cb38bac7952bab363362d44cab216b0b395264d8f1315ed9b594674c09755cc62d5f))
(br 172
(ke 4 4 0x25e5ac674bdb0a978ce8b35acbd)
(ke 5 5 0x16516b5f430c8f2ce978b3acaaf85e96505eb36be98f0fe548b557d75)))
(br 141
(br 173
(ke 3 3 0x5d4be966b5965)
(br 178
(ke 3 4 0x6bae6674cb98b)
(ke 5 8 0x1752f631e71aea2a458b1ec88b1166c78d798b5ed7d19b5cd571973165cd6b0d70d75cc1732f49167559)))
(br 151
(br 119
(ke 4 6 0x2fa1ec9d9731731062fd6b55c26559)
(ke 5 9 0x59cacaf662c2b25f53b57cb19730a95ac23d9b59c5ccb285b96b13124d5762cbf))
(ke 3 4 0x9db5e598d72e659cb1)))))
(br 115
(br 151
(br 185
(ke 5 7 0x5996a4c87796a5aaf662c439662fd7d0b51de2fc8b)
(ke 5 7 0x1915ec376ab9475f466c2b55f17d5ed1317e594be8ad57c59822c8f55d8b))
(br 156
(ke 5 6 0xb1b362aebd975644614b52f634aafab62fa2ae1ae458b31570ab2cd7d26573)
(ke 4 6 0x18b18b4ecbd91ecc8b35f421d8956c5f573)))
(br 105
(br 175
(ke 5 6 0xc595b23d390b296e5f85d4bea725687182dcbf62d57)
(br 190
(br 86
(ke 5 7 0x31623d9b56c55d6f2d62b630d61061ab6b38b5823d5b1ed63)
(ke 5 8 0xb098b1632e662d672d628e35e62cb9aae56d1b16b31638c7b16e6bcc591e408719322ae3896a2f539))
(ke 5 6 0x3d93246c594b364cb3ad631215acd96b186ab82d4625572c4b7)))
(br 90
(br 101
(br 171
(ke 1 0 0x1a3)
(br 94
(ke 5 8 0x56d7d30a35c5958b18b584ba8652644896108159407b624815d4548b287b22567)
(br 178
(ke 3 3 0x16162d7b32663d67)
(ke 5 8 0x1864e423c3e9674bd7d16b615732f62e6b398b0ba3aa6857d312b08be85d05d18910d68d7d1ed75))))
(br 91
(ke 5 8 0xbd4ec5eac22b46bd6562d2f02e9225882f6b0b5e276ab9c617618b584abaca1ecd7)
(br 151
(ke 5 5 0x5d4be95a62d9317e5698b16b2fd7d23c5f423d8d2ea59567)
(ke 5 9 0x18917e0bac49ae59c3888915a4c859cbd16556c5f55723d39))))
(br 101
(ke 4 5 0x17a58c8f2a42a4ad157122528be8be9222a567)
(br 91
(ke 5 8 0x910bd89daaec48d20ad5ecd19735f5670624a515abe8ab62d2f0489165acb1)
(ke 5 8 0x17d62d570c2b162aca91565ac62425d7d62c8f05299ab98bdace17b316be8beace176ba9852b52f))))))))
(br 115
(br 91
(br 171
(ke 3 4 0x17f27659860cb362da1)
(ke 5 9 0x7b1dc3d96a6b858d432ac2d49b17e9f8b085fcc317ebd9661750c796ab2a8657531))
(br 86
(br 159
(ke 1 0 0x5f)
(ke 5 11 0xae98628e2eac198930209f0b33bc479a611ecc97b5f4988b330c0dabe97eab85a8dbafab08c4a86ad985))
(br 76
(br 105
(ke 3 2 0x11e55c5bd43)
(br 161
(ke 3 3 0xfec79592d53f)
(br 151
(ke 3 3 0x16f1265f57b51cb3)
(ke 5 7 0x16a4d8b956c3065cd3f6845a96a2f5470b517aacab6306ab9ae1862febd851d5b55cb3))))
(ke 5 9 0x2cc1475ecb30b566cd3b3e186186d4af61a16a57f56c2cc61a5e15b5ec97859afaab866d5b50c8f))))
(br 112
(br 105
(ke 5 8 0x1416156f27c27caf5ac3065ac9118355cb70c993ea396633eb585a95a5f49f0b52bca385d53957d5b)
(br 155
(ke 4 3 0xc32dc6babe4798330d39)
(br 125
(br 101
(br 72
(ke 5 6 0xb5a7eb08b0ab216b5055d1850b793e9fabe2be30d5b)
(ke 5 6 0x18f25e57c9f95b16c1529f85ad3f2745ac2b4c356c7f))
(br 86
(ke 3 3 0x2d5412b657cc3)
(ke 5 8 0x24c5ac56cbd1ecd716b2de9796664c6151b0b584ea722d48f56cc3013a9796f30cb3165294b7)))
(ke 5 5 0x558d70c792e658ba8976142ec6b96a478ad0a532d5f))))
(br 118
(br 105
(ke 5 5 0x2ba8db0a32c91186ad93e4f9862fc30cad6053155c0f62ce61ab6614b5)
(br 101
(ke 5 7 0x2d6c28ba9852946155b27e294ab97e2b214abe9752d55f16b1592bec28b196b2be9f827d5f56cf1)
(ke 5 7 0x2dc9b14e788478b715a5a9862626154108f04fab6ab82d6c2abe5645ad574bcbf)))
(br 97
(br 152
(br 86
(ke 4 7 0x2aeb5ace282698fb5d45a8af0b397a51cf1)
(br 56
(ke 5 5 0xad9411654bc17ea097355cb59e22945a9672d44e8a5504cb)
(ke 5 7 0xb79410a52826586591e2ae2ce17eb1a829784aa8255c752f6282528b52dd75)))
(br 173
(br 101
(br 125
(ke 4 4 0x112574915ac5642f56b2d457ca5)
(ke 5 8 0x2cecd8bf08f564b297d2d42d57508f2cebd8564b525c56435d753c55f))
(br 141
(br 190
(ke 5 6 0x5d4fb1b4bf13606d59cad16b2cc2fc5bcfb1a645c8f)
(ke 5 5 0x5ac8f0c391ed8ad6cf9833ec9f2cec39e21e2d2ad6294bf))
(br 171
(ke 5 7 0x5f417d60cad4dc24cbf0bf6044f95a09f5f4b3aea594f1)
(br 86
(ke 3 2 0x5a9e25e8a5)
(ke 5 9 0x12e17a788bf0fb2d617523cbfabe3f8644fb1e2bd8bd85997557c8f2f4b38578ea29457c7b16b594b5)))))
(br 89
(br 90
(ke 5 7 0xaf25e27c995646849b8d79672dea0ac2139564b0a8e2824dd57)
(br 171
(ke 4 4 0x7892ed797a5057326e14a23cbf)
(br 160
(ke 5 6 0xb19f65ccb399634259c5f5472ca978b798d30e0eabda5ed0832da12f561)
(ke 5 8 0x13909cab2a383c83ca8e2dd3929559644132ac96b3c4244a3afa7d83c9592fc56537))))
(br 194
(ke 5 9 0x3424dca5236538cb14a4dc5a932ac865aba0b394a5f88f0d296e264569f610d0b53eca532d5f)
(ke 4 6 0x6d163244fb12e19689abe59c7d96a15f4e537)))))
(br 105
(ke 4 6 0x28e14e58aca5b97e2ca4faae5ad31)
(br 160
(br 82
(ke 4 8 0x5ecc995f336ba98d12e2fcbeaae614cb)
(ke 5 7 0x658b7595750b70972ca2045faea5e996ab85ecb71752e665aba16757d85))
(br 85
(ke 2 2 0x11e5f8cb)
(ke 5 8 0x15a5f85a9ae2d69f91e1764b84bab615b59c8717e6585acc5a7e2ca658b98cb14a5f862ccb25cb7)))))))))
(br 122
(br 121
(br 160
(br 102
(ke 5 7 0x989752044c4953321752bc7790a1deb092a332b7ad20d766459cbd999204cf)
(br 88
(ke 2 2 0x1965acd7)
(ke 5 8 0x3bd6906d6b4d318e32c5bc35a6b8b78af34d690d696529c658d759cba8b317532cb0866d6735c8133cb5)))
(br 180
(br 105
(ke 5 8 0x224a38f6594b913e1575ac5ba86312b39724685d8ab0972dcd10af1892e44f9420f633c4f8b3b5a594b5)
(ke 3 5 0x16ec59a231c5d8cd))
(ke 4 5 0x59d570a72e4cf2cab9937)))
(br 118
(br 105
(br 84
(ke 2 1 0xa191b)
(br 94
(ke 5 6 0x17e4ecb5ad2a189b28eb48b5ab68d8ada7216b5a4cb)
(ke 5 8 0x2d232c2d2ab97523c98a8e33c27267abe23632d5b2d40c4ad2254b72d4a1)))
(br 103
(br 180
(ke 4 3 0x16a2945ca765e9965acb7)
(br 160
(ke 5 8 0x55c62cb58e25b4332ab95f6240cb1462ce4796a285d52c6bd8bdace5acc583d8a3316ab8cb2f575)
(ke 5 5 0x1672d53917b16b2ea5aaf65fa5e4bd895b4b52ea2accb)))
(ke 5 6 0xaf8ba8b95044bc205412d418ea0865abe2fce316e32d692fcaf850b12428b48c4a62be832d695d4cd)))
(br 103
(br 156
(br 120
(ke 5 7 0xb591a27cb51ad0cb66cbd18b62cc785aaf66899915f2d656cbd59434457c5ad5b2f575)
(ke 5 9 0xb28e08bdb5a3d96a2940ba4b8bf13e1892d56735a2fd650bb234991a22ea509ae15b624b28c595b57cd3))
(br 151
(br 175
(ke 3 3 0x971565ccb396a2f4cb)
(br 120
(br 171
(ke 5 8 0x1af5ecc597aba817abaad65f85b9915942c4d798b05faf6b99675f41c15f4c69651a25a8c09652f4cb)
(ke 5 7 0x1965eaf63457558c0992f42d4bf18b32d635f45cd65))
(ke 3 2 0x2c2bd99a25d57)))
(br 101
(br 120
(br 181
(ke 5 6 0x992d57d132204a30b105d264b559cce96d19d594912f4594d1)
(br 94
(ke 5 6 0x316c782459d2cecd8cd96a4cafa316af84b8c5aaebeab69884089959d9b09757d75)
(ke 4 4 0x1692157d58d8f2beba868863c815d4b5)))
(ke 5 8 0xb5859cb192ea08ab2be1022f459d7535cababe2c216158caf86baae40a8209115f264bd5acb5))
(br 176
(br 104
(ke 0 0 0x0)
(ke 5 9 0x9090a0ba7188f59c31aaf8fa1642beb3a422d66b96a0d7204cd09904696669857c8d2fc59c6b98b504bd))
(ke 5 9 0x59cc581c6b48664bf5958b0f16bc69afa5a4c4ace9d857d7b5cc5cc14159d8b3465ccbf16735d6b)))))
(ke 5 7 0x32cab82dc2c4a532d5f06585bac262d3f15b32d5f2d4d715f2c255c57cd72fc57cd1))))
(br 90
(br 118
(br 186
(br 173
(br 194
(ke 3 2 0x30d5f3047732d6b)
(br 134
(ke 5 7 0x16f2864e4e70e715e57cd30d330c56aae7391e2bc55ce32be678cb)
(br 144
(ke 5 11 0x19e3365aca382057d33c8f17e2bc4f95a6994311719e658618d30cb33d5f)
(ke 5 8 0x13e33d6b2be47b462fc658c195f75460c33dd519657d7b0cf2d657d67))))
(br 194
(ke 4 7 0x2fcb3a5e6258f2f639217abd94217a6190d32d5f)
(br 96
(br 144
(ke 5 8 0x8b39c23c7b186d7aae19b326d4abe0cf55c32cb3abed08225cd36a68569)
(ke 5 6 0x2aed4912d0abe4dcb48ea699360ba508854dc739a12d24497a1c62d657cd309b2f46d))
(br 180
(br 144
(ke 4 6 0x569a633c798cb17f2ceaf8b5869b1232d43)
(br 179
(ke 5 10 0x18f0cb33c32d2f1862fd9b58c6d41c6cd98b55d7d7548695f)
(br 161
(ke 3 4 0x39c6997aa3963)
(ke 5 11 0xbb322ea8b98c7a2623c718bf58c0ad66d8f55c55d372beeab5e16b55c65a1a10d0cf0bd32d8f55d8b))))
(br 103
(br 175
(ke 5 7 0x899731d532d132e6d0832da14342ec66d7b6bc48567)
(br 163
(ke 2 2 0x58c89973)
(br 171
(ke 5 6 0x1c6a097359c5058b0b72f62e6b398f504a70e7081504e36bc6bd0d)
(ke 4 8 0x46d9333663c538f6d78e31961a132d67))))
(ke 2 1 0x30cbd))))))
(br 202
(br 155
(ke 3 3 0x60aae62456539)
(br 172
(ke 4 7 0x1a69c86993213286a725fcab94339c59cc1)
(br 115
(ke 5 7 0x1390bd91ead8b18c150ce3182302b7ac65bcbdab62f6b99891895b557)
(br 190
(ke 5 7 0x2ceab8c1193484c162d570c29a6ad8ad8ab9823c5676c462d39)
(ke 4 6 0x16b56cab8abb023046795b34cc28ad95762573)))))
(br 218
(br 171
(br 180
(ke 5 7 0x342d8afa62c32cbd26e608c590d2b44dd890db98b196c48c49822b521)
(br 96
(ke 5 8 0x1a6d0acebe85e9ce6242f4605895cc62d372b22e64856d)
(ke 5 10 0x35ebe94159c312b38d797e435735f4c59673025b446d8919b1ce6257b38c2f4a099667931)))
(br 179
(ke 4 7 0x5b461573244bdad26086ed695f49bab22d26c541)
(br 177
(br 156
(ke 3 3 0x10d14a2b26793f)
(ke 5 8 0x18b2361ce9796b1812d2a18788a099333c6093f30a56b165ec9f97f30625e2f57d16b0d09cea1b02615b1))
(br 163
(ke 5 8 0x33d7346c608c4ae631271831ce71a6a18678d30c138c8510e34c60a864349095ab48312b4a8638d6d)
(ke 4 5 0x27e4dcb59421695ad0d1390e730543)))))
(br 194
(br 173
(ke 4 5 0x1825bcc134c5f8678c332d6b)
(br 175
(br 151
(ke 5 8 0x19e2fee991e17a869960c497a6590d5cc22667b5e16332d8b17b30e64d67)
(ke 4 5 0x17e30c5bcc32fec494132c32d67))
(ke 5 7 0x39d2f12f32c61ace1a68d865a5e1c15cd6b30425eb390d76559)))
(br 172
(ke 5 7 0x194c132646c2856b2f4284951374e5c11812d261cb98b98c139d43)
(br 182
(ke 5 7 0xa18a1982284bd102b1832ccf62c60a725fd5f19b1ce30c2f5c13d23055b)
(br 192
(ke 5 6 0x25e6995b3121473056950c56ca1a720cb2f4868c48cb50d6b)
(br 196
(br 173
(ke 4 5 0x32ca1a42e58c15a4a193968c4e57b)
(ke 5 8 0x32cbf2d2c5947052abe4dd7b28628e50d730b9abeb78868fe8698bf99686ad250d6b))
(br 200
(ke 2 2 0x112a395f)
(br 180
(ke 5 8 0xaf97e3ccb591b097abe65866afe1a632d4314706597a0c34356b342ad8b5a422b617ac597f57cc1)
(ke 5 8 0x8689cb5e68433ca117e4bcc108698233d390bfb2665abe25e98860830cbd46d5b)))))))))))
(br 120
(br 115
(br 161
(br 107
(ke 3 3 0x4fc2e93f26d8f)
(br 104
(ke 5 5 0x2b256d6963db1322b297f51cc79655b416666d471a163d75)
(ke 5 9 0x18f2caad9572b2594ba83dafe63c950b79561755a4608b4acabd95b31c284bd)))
(br 156
(br 194
(ke 4 6 0x5097b56456d7315b5b4be965)
(ke 5 9 0x1ad27e3eaada8e16d6955931a068af6ad856d6d58d9515f0d0af6adaea1572bed7afa27e56d65))
(br 151
(ke 4 6 0x316688af97b0cf57c8b62c9d97e1a24c49b)
(ke 5 7 0xac8ac9aebf84c58b1953029d8598d0abe4a8b29a260af62f66843057d56d57))))
(br 103
(br 156
(br 194
(ke 4 4 0x1592fa36962285594bc5930d672f456565)
(br 186
(ke 3 4 0x28e2fcbd2b63455f)
(br 178
(ke 4 5 0x59d931935cc57daf0d2abe372c9b161675ad5b)
(ke 5 8 0x30e6b45eb4a6556d068b2ab984696d35ac898d1af2e60bd57d8b1af59d7d))))
(br 186
(br 194
(ke 3 4 0x65abe196b3abe5e95b)
(br 104
(ke 4 4 0x25e57c55d652b62be59567)
(br 64
(br 173
(ke 2 2 0x2fa57ccb)
(br 175
(ke 3 2 0x59da15cc63cd7)
(br 179
(ke 4 6 0x3366ccc799617d17ad0ad659557)
(ke 5 6 0xca5e98b2f663c65c6557328271898ae6d186558f62d5717311b38d47))))
(br 179
(ke 5 8 0xd08bd0b316932c1759b32c4bc5d17a98ad66bca955c17ab5ab60bd32d5f)
(br 199
(ke 4 5 0x32ca928e0cb65cc59ae54aae1ae6bd5f)
(ke 5 7 0x1a134656d952ca3e98b5f45ed6b55c2cd471a357c17e262658b35cc5ed8b0cb56cbd))))))
(br 96
(br 104
(ke 4 4 0x5d2d22f5695a56d2ca46985)
(ke 5 6 0x1632b2594b5967564ad8a394e5e92f2b2588564cb2f45ad5b61460459cb297a65557))
(br 171
(br 216
(br 202
(ke 5 8 0xb397b2e6704c59af2ce2e832832d311758110a35e56d652a45ecd1)
(ke 4 7 0xb29975958f342644c69690b3aca62d7d))
(ke 3 4 0x5ecb3afaca965))
(br 181
(br 101
(ke 5 7 0x8132a28222b0a654990adb62b28b68ba34a174c698b2f64c5852642b698967594bd)
(ke 4 5 0x15f62cb334a5955b0ac97eb38594a08a9264d7))
(br 121
(ke 4 4 0x13251cb28a759c59c9916335d59)
(br 151
(ke 5 6 0x1471632145f45e932ac8b3abe3665f58b2fc15f594b70995f459cbd973564cb)
(ke 4 5 0x2fa5a5b12d2a39651735646c55b))))))))
(br 107
(br 121
(br 194
(ke 4 5 0xca982ac86559b2d660c9156499)
(br 186
(ke 3 2 0xc7ad24a8d1)
(br 76
(ke 4 5 0x1652557d2ca1bcb327e12a6b559)
(ke 5 7 0xc78b6a7e595390d15a5573025a4a38688b6b5aac97d0469a22d24a9af594c1))))
(br 79
(ke 3 3 0x5ad6b30cab939)
(ke 5 9 0x182b593f0ad9321325fab6b7b0ab586156b304305570b5b0aaf86155b0c2ab6b595f4e4c308d96b2dd47)))
(br 97
(ke 0 0 0x0)
(br 94
(ke 2 1 0x2dcc1)
(br 104
(ke 5 7 0xaf98256427ed89915946588d2f6a1acab482acc716e608474b70ab13632d654fc51cb291d2ccf3)
(ke 2 2 0x182a395f)))))))
(br 112
(br 86
(br 194
(ke 3 3 0x2bcc356c2dd5f)
(br 173
(ke 4 4 0x3025d46556b0812eabe8d1)
(br 159
(ke 4 5 0xc59f6579812d21f6a395f)
(br 103
(ke 5 7 0x345695a5412eab1859941584b38204b596673aea8d93b3167182a47b59d570bdb5e59d5f)
(br 75
(ke 2 2 0x2ea57d69)
(ke 5 8 0x16b1b4106ab90215f204beaea25e2c24f8af2febe9ad12a3456908f13e2bd951d515728e345695d4b3))))))
(br 91
(br 159
(ke 4 4 0x3066b98b39c2c2718b296135d5f)
(br 103
(br 175
(ke 4 6 0x7d2ac8f1894ec1f4b0a2630a5096705d1765acd7)
(ke 5 6 0xa138cc58474a15cc4ec2ae9d94eb385483e94e28541054aea584d7))
(br 82
(ke 4 5 0x57d8531c548bd2b2614245693ec0bd3ed2f57cd1)
(br 180
(ke 5 7 0xa11757512a071255650b292a31c9703d8bac2862cb08c1aea3e9a20810926b8a70979f64b8c2975284bd)
(ke 3 3 0x2c63ecb395f)))))
(br 121
(br 194
(ke 2 2 0x4dcb18d7)
(br 159
(ke 2 1 0x58537)
(br 82
(ke 1 0 0x157)
(br 89
(br 104
(ke 3 3 0xa398313b55ce7)
(ke 5 8 0x17d13931eeaac21c4165752ca4a86d5691695d4be8c5a6e4085044aac2204276c9969565ad))
(ke 4 4 0x26eba8a70ba46c7b35c5d4d1)))))
(br 141
(br 125
(ke 5 7 0x30aad9ae2bc56cd35ac2cc4fcd751c13e2bd5b09f2ccc3)
(br 105
(br 103
(ke 4 5 0xe3346ab9132b64789d9471855acb3)
(ke 5 10 0x2ea5085d8b396b1ecaf07b2ceb7a2e2ac27d3b09f11ea396628e27d5b))
(br 194
(ke 0 0 0x0)
(br 103
(ke 5 6 0x2fa2cad68a11ae16335eab9c6ba96505d5af38c63cd7584a9)
(ke 4 7 0xe31632c25988f17a254624a15a4c707b1472ccd7)))))
(br 81
(br 151
(ke 5 6 0x899411025ec9d8bb39cb31613061832cd47186564fb)
(ke 5 9 0x1370d756d8317a73823c6bab6618cf0c789d97a738a750c5a5410ad9ce4dd57))
(br 156
(br 155
(ke 3 4 0x2b6312adaea5f55f)
(br 125
(ke 4 5 0x13f2ccc32be61ab62ec58448873aca688d3)
(ke 5 7 0x16b33ca38b197d17d2b6bd9ce19ec5b16bd9c668cbf9671d117b694b096556d5f)))
(ke 5 7 0x678e70bb50c33d670ab276b58deb38c494a51d412cc30ca389fab27d8d197f31659d5f)))))))
(br 115
(br 104
(br 171
(br 173
(ke 3 2 0x2f6a3aea68595)
(br 157
(ke 4 4 0xd7af6598cf0b319eca965)
(ke 5 8 0x35cb496e63c305a162c38c5ccd733c63cb49a12cc6bcd08c15ec5ec4985d59b5a49b)))
(br 161
(br 180
(ke 5 7 0x2da3122b2b6b4a276698c48d3594564182bfa8e30451b4a12e5bb1207516ea3aea4ecbd)
(br 173
(ke 2 2 0x5d4a3959)
(br 172
(ke 3 3 0x13b1825ec2dd3f)
(br 159
(ke 4 6 0x63c2bc63dd56556d17ab08644bfb1e2dd65)
(ke 5 7 0x58c585731615b408f2ada1097ae65ec930d6478af2ac9db5eb098231e24d65)))))
(br 121
(ke 4 7 0x1752feba97b2feb68d751c10235d735644fd37)
(br 151
(br 172
(ke 4 4 0x1692f4559827d85588b1874ecb3)
(br 89
(ke 4 6 0x62c5eb661f6b0a8e594b193b)
(br 163
(ke 4 7 0x5ccfb0c796e7dae616ec197b5a426d63)
(ke 5 8 0x4d8b998f3ec44c5d45b91627e4d8694b76845a460af65b4fb18b60c3045ba2649abe0b744d63))))
(br 156
(br 194
(ke 3 3 0x1732f62bc23d5b)
(ke 5 7 0x45afe564c118328c564a32b2ca9752caad97f2b2594cdab62f656d5f23c2ac2caafa7e5ecb7))
(br 81
(ke 3 4 0x1474fcb70c160cad8bd)
(br 96
(ke 5 8 0x8f16611e5cd5f2c65b9f615f24c2acb762c5643ec4996ebd80964689323c2ccbd56c6553b)
(ke 4 6 0x13624c5ccc59566cd8b28e17a9f93b5a44fc97))))))))
(br 96
(br 94
(br 89
(ke 3 5 0x14731eab87b1a637959)
(ke 5 7 0x4b06b2b6898aca6e1a6a1851caca867d8c7b06c191231ea1847ac67d9572be23c5b916c589f98556cd7))
(br 144
(br 175
(ke 3 5 0x316b49573125fc3ed75)
(ke 5 9 0x5a53b5842eac49a15a451d7318b35ebe91611e33d7b17d0b36553b55c0ab51c9dad255c28ed798f58543))
(br 54
(br 186
(ke 3 5 0x63cb285d30a0baa397d)
(ke 5 8 0x752cc8d5a54718b2f6ab9851852b6be8c097d139615591392ae56ca185b5ad56565))
(br 74
(br 46
(ke 4 5 0x1ee2beb2a86654b0b5a2beba985)
(br 70
(ke 5 10 0x5b8931691ecada861d55a5472be38ce363ca393b16ed7983584276a195b34c34d591d508f65557)
(br 76
(br 202
(ke 4 5 0x16528e56c4ed6116156430d57)
(ke 5 11 0x31e6b4c48bda86bd9875856528e624594b095b6041ecb2ab2d291d2ea2b257d85))
(ke 4 10 0x6b46bd652b6564b48d350caf97519555cb1))))
(ke 3 3 0x1ae4bcba95f)))))
(br 156
(br 194
(ke 3 4 0x892245b8be932ac8a1)
(ke 5 7 0x51cac9750a12eab9af6678d08815ec99146a3b4a2f6acab619eb282e63d8b735d3f))
(br 151
(ke 5 6 0x98850a8633c0f65657328e5989d9025644599e2dcbf)
(br 171
(ke 2 1 0x35cb7)
(br 186
(ke 4 6 0xb2a621ae50d692c6b2a62a195f2b64c8a3)
(ke 5 9 0x34c594d72dc2dc504af9476949f9ae448a958422c4d86049faca27e595610ac9476955b50c99)))))))
(br 121
(br 155
(ke 5 9 0x31e4786093e13e608c7ade59cb4b165645bc265592c6cd9ae0b4b162d29daae564d1)
(br 180
(ke 5 9 0x2ce2ce51cc79a2304c586b9ad594c2ade18b55c2de62cc150c9f14328e5bcaf06b33cd3)
(ke 4 7 0x59c6785cd473265f56f12127cc1163614d3)))
(br 125
(ke 4 6 0x58d4717557cb49c630c30cbd)
(br 123
(ke 5 8 0x15f21a345612860c33425b4b58c596b584cf57ccb15f0c35ac0bd32d5f0cb1eccf304d7)
(br 103
(br 160
(ke 4 6 0x5cd7515a584810ad16308155d752a51b)
(br 105
(ke 5 10 0x2fac5aae5cc9d8abab62c2af8adaea6093915b17d55d1b)
(ke 5 9 0xc119646cb093b16d08d1a2d2ac2608595611af0f6bd93b2dc182d796d5d42cab097532c5ec6bd6555d5f)))
(br 139
(br 91
(ke 5 9 0x2e62ceaf86947d26c9084fd732ce5ecc5aca61423455982af85888d5a4d1)
(ke 4 3 0x14155cc14e55f15f071564bf))
(ke 3 5 0x9563d6157c9f969))))))))))
(br 82
(br 155
(ke 5 7 0x1824e4ca9753b47199a34418e9c9c220cb4841ab262cba99a344f3)
(br 125
(ke 5 9 0xbd0714bc56d892be6586595a16e5d85b8ba8b2a5e05d2455f13e658a085515f6343695a5e9c2286384e3)
(br 160
(br 102
(ke 5 8 0x708a13b47097a1c6085284ed66575050cab0bd32d7505f8d29967690ab48cc9751de56965)
(br 118
(ke 5 9 0xc48cb2c61762fcb190ab4832d690429965e825cc592e548ab142cc99eba832c856941966952f18f5d585)
(ke 5 8 0xa11573bcb295f25c48ad22ea285853847b9965e8e3)))
(br 118
(br 180
(ke 5 7 0xad0cd2c6484cf5acc10c15d456c978b5aea1212ceba82f5756955f32c2dc608cb0cb5d557)
(ke 5 7 0xbb1824e45ed5733c66815b624b3a42ba9960c732c9c8ba985305a5))
(ke 4 7 0x5b97521a718d10c32ae2ca7199a3dc55d5f)))))
(br 178
(br 134
(br 115
(ke 5 9 0x26d6927e0bf5cc2fd8b2f45c99e31c2f428c8d3452f0639c214656c28d690a316e4fc8534543)
(br 125
(ke 4 6 0x1a25a4b716932c234a312a7085a4be9de38cc1)
(ke 5 7 0x1a660846afa2fa6198233c65ad61572f4bf5a4ef0af855cd333cc138c32c12a5bad250ce1)))
(br 142
(br 120
(br 96
(br 66
(ke 4 3 0x6d254255570d30cb33cbd)
(br 74
(ke 5 9 0x50cb99ce61c2dcababe16e4f833a4696eb486b9621ae5a4b385bb5e5ccf30af9af34cbd)
(ke 4 5 0x75344d11362cc235690d11d4bd)))
(br 104
(ke 2 2 0x3625d495)
(br 84
(ke 3 3 0xcc90a5d4bd)
(br 88
(ke 5 6 0xcc879ad22d2599a64a9850850991966982655933cbd)
(br 76
(ke 3 3 0xd36152f23655ccf)
(br 94
(br 101
(ke 4 5 0x679852448508520421575)
(ke 5 7 0x56cb48b33342cc2149134c3345994611b2ae4297533c6142d2698c599e614850b35d4b7))
(ke 2 1 0x2dc95)))))))
(br 102
(ke 4 6 0x1c657d695a49f3055715733cad9a61a65a4ab)
(br 96
(ke 5 9 0x55cf335cd31f6b48af96938c95143154abbaa6f4429a50950d72b6abad25f4e7)
(br 104
(ke 3 2 0xbab7a6948d)
(ke 5 9 0x18534c2b67d8778e10911c24f8ab2be658b734d691432d2738368979436945187396e1a639c85234bd)))))
(br 94
(br 120
(br 115
(br 91
(ke 4 5 0x1432ae2a8852cc5f92e31c3a8951432149b)
(ke 5 6 0x12e3d98e17e67a5e5eccf2b66153913915b50ca30ef0b356c5642acd150cc1))
(br 103
(br 50
(ke 5 5 0x1572b647860ace7785491b11b2d6ba97e31e59c63c56d675d4cb)
(br 101
(br 66
(ke 5 6 0x2beb396955d8f047abe5b8b9847b36ac8ad8c2b162eab38489695cd6b)
(ke 4 5 0x972045998513e9c9223326a499))
(br 173
(ke 4 5 0xb6c290a3448f1a52fc214b3)
(br 66
(ke 5 5 0x55c63c66d7b3bc5cd5f2c6c59672fc2b28d8b498b55cb3)
(ke 5 6 0x5385ecb36bc688a70992cd573bc2cc29d1b1065ad73)))))
(ke 4 7 0x11e46cd32724d8a716608f304d10812be5accb)))
(br 115
(br 160
(ke 4 5 0x204c78b713b33d2f0b71b163d43)
(br 50
(ke 5 8 0x9081fcd74e42b66b982be93155c17d204ac99e3052f17350c2fca3)
(br 70
(br 66
(ke 5 5 0x3055b4c49fb661822b297ad21575a58f0a1ad22fcb7)
(ke 5 8 0xc12ae56cc118b31ea18af93f2b69c8d4ac2ea84fca31612b6608d797b2b69c8518c150da51af16955d5d))
(ke 4 4 0x1592ae2dc56458cb750c2c435cc10d71d57d))))
(br 119
(br 105
(ke 5 6 0x19eadad6ab8995f431eab8ca19ea085d51b0c330569)
(ke 5 7 0x1432ae1a232ca3186519694bce12767d87095613219730a4296933cbf))
(br 112
(br 160
(ke 4 5 0x552ea5b8b319633ac7aeab4985)
(ke 5 9 0x2b627e1f6ad91a30a32828caf99650c5988f34c34cb762415763cd35d569))
(ke 2 1 0x608cf)))))
(br 95
(ke 4 8 0x29c5190a2a4484468a93045b99e19e558c3)
(br 120
(ke 5 8 0x1624288d90a4bcb32dd99112ba99e4082dc853444a80d75a48d25431e4d8a30890ea618ab344c1)
(br 105
(br 144
(ke 4 5 0x33d572d6608b704f98233cf3)
(br 180
(ke 5 5 0x18216ea183a9a2204e132ccc92a1aec78478ef34455cb5973574f3)
(ke 5 6 0xcf1732fa608c133c33cef0cb385570b32dc12a9897d0ab5ccf3)))
(ke 1 0 0xcf)))))))
(br 74
(br 210
(br 118
(br 92
(ke 0 0 0x0)
(br 112
(ke 1 0 0x71)
(br 94
(ke 4 5 0xa134c7398e21446cd35a431c97)
(ke 5 7 0x4bd6914112f3bc9b9e6b490a13f2d2ceab227e1e628640ad2c48508c591257575))))
(br 134
(ke 5 11 0x18b584b710a50c50ad27385b9a633417a738b4a5e708468698fb35cc1)
(br 94
(br 120
(ke 4 6 0x25c638c128eb48b4ac64fc31cc11a756d43)
(br 115
(br 151
(ke 4 7 0x5b8b3584b71a2248855a4ac8215694fc5a4c1)
(br 91
(ke 5 10 0x2cc4ba821662d26b9120552353f0855bcc597b2feb49632b21ae9fa8617b51c31d630d7584c1)
(ke 5 8 0x2762765ec8d18e194584b19a659863d2118e6095b15916f15e31d475a5430ad96950ca3)))
(ke 5 6 0x2d21ee6b83d8489393bcd3624b492f1eca092f58431c518479a69c8978c4a822d2b09392dce1)))
(br 121
(ke 5 9 0x2ba585412de2bc6b84f96f3bcc59a61a655ad2169166428519825d4f113f18f5a44fd6316956537)
(ke 4 4 0x1a6609862ac978b7584e1)))))
(br 186
(br 118
(br 180
(ke 5 7 0xb915b18950ce731c154ad224644868f2284d30b718e2f4e10558f11a64dc7b0d3224cd)
(ke 5 11 0xe709f0ad39cf10f11ce18e1e4c739cad1721a6668bf186c88a156c57541))
(br 94
(br 120
(ke 5 9 0xc10c13445692f1825acc71662dc39cd11542aec79830c196663d4715b2d2b586095757cd3)
(br 160
(ke 5 9 0x619de9794325c6b96e16e2f8891692cc58caba62614e7060cb5b6a624d8ad2614e1)
(br 112
(ke 4 6 0x7d989184668309a62b65a4a10c79895a5cd)
(br 115
(br 50
(ke 1 0 0x97)
(br 180
(ke 5 8 0xc4a864bc1ee3d8bb0bb684c107da8e57c624d72dd9931e57c978a315717b51cb714368462c97943624a1)
(ke 2 2 0x182ab95b)))
(ke 4 5 0xb48d32ae6198f0d351cef)))))
(br 142
(br 120
(ke 5 7 0x19b166598e718f2dd6955c699825b8e731c2dccd0b7345630ab96e5a439d8557c51d5b)
(br 180
(ke 5 7 0x166619de16e6b8e355caf95b1b1504504af95618634cfb3840daea8eab8a684a38a21ae2e9822b4e7)
(ke 5 6 0x644ad957147186c8ab67d8ad8c132273860abe19a61541)))
(br 102
(ke 5 8 0x5697e30413ea089f4c4609a67987996e1373ccab0ab16926e504b30d356ce109f1412ccf1)
(ke 3 3 0x2b55b38438569)))))
(br 194
(br 160
(ke 4 5 0xad1de35caf97a1c231c34c71a3657ced)
(br 200
(ke 3 3 0x61a36ad95f)
(br 118
(ke 4 6 0x1a62b4e13cc385895743cc5e90ab48f1)
(ke 5 8 0x2b22725e8798e31c21de25e2b4e115939cbd5a456471982698b59ae1a65e8d15645ad5b474f1))))
(br 160
(ke 1 0 0xcd)
(br 120
(ke 4 5 0x55cad98e7689d31a33a3cccd)
(br 118
(ke 3 3 0xae95a73937)
(ke 5 8 0x1f64dc508468c13cd370f3284cd0799a64dcd1061d61304e71cd1422c2669c227e26e669810cd56591)))))))
(br 186
(br 66
(br 118
(br 103
(br 120
(ke 5 8 0x59ccb17b29cbd14217e56c5eb323042ce285570a156c719522c656d85)
(br 160
(ke 5 7 0x14621ca117a28cc9b324095a1672045e95e14e3bc664bf15666835eccaae0ab2fcd0ac659ca9)
(br 115
(ke 4 4 0x4bca9644b4af6c4ab6ab95a0a15a4c1)
(ke 5 6 0x2ae336b19529096713eb4b4a6084f8ab3355f0b9aae5cca11122f42f4c15a4d3))))
(br 105
(ke 5 8 0x2b45f8bd0da25c13eab9821121566584517a4484f9025684f9420da0b72f48933421a368bd30569)
(br 101
(ke 5 8 0x57c3c55b15f504409e225c5f8ab0f12f42847888933569021d6916927d5f0bd3c4c1)
(ke 4 4 0xa11ceb48609e2718978668f1304bf))))
(br 94
(br 120
(br 115
(ke 4 4 0x4b8b334455ccf0bda8e60d5b)
(br 104
(ke 2 1 0x51d2f)
(br 105
(ke 3 3 0x1692be51cad89f55ccf)
(ke 5 10 0x2cc69c2fc53af62f6658d08bd84b996c7b3632c5f9692e6b5aae2e6a3866d4756c17b5cccb57ccf))))
(br 160
(ke 4 5 0xb38cd16b34c659471571435a4e7)
(br 180
(ke 5 11 0x28ca1936146ad95e22c678b739c558678609ce2dc2dd0d0609de4f8cb34c5f828c579ce34cfb)
(ke 3 2 0xcf39c34da5))))
(br 142
(ke 5 8 0x1decc99a169304e31ceb496e668ad2dccb16261432ca918233cf1)
(ke 5 9 0x34c7788a1d5693cccd1c605b9e2799a22d27382ae46c799a61421662fc450504b3204adb2a788e3334cf))))
(br 58
(br 118
(br 173
(br 101
(ke 2 1 0x7895f)
(br 105
(ke 5 6 0x55c8f15a3049f28547157316285830c115e2d230cad5ac4e55f)
(ke 5 8 0xaf8f11430478f25a50d2b424cc116950cc710d30ce7)))
(br 96
(ke 5 6 0xbea6e38d6916934c549a629c2a4e33c41ec38cae95f2aca105e9e25f42c65ead257ccb)
(ke 5 9 0x26c5384b996224bd13e224d31960cb2f49708931cad089334286638cd1965c8a0866c9757d85)))
(br 94
(br 115
(br 96
(ke 5 7 0x58cad17d56c68a862cc478559a235d6915b1942ac5a54306b5ec7d8be8a31a651d5b15735ca1)
(br 91
(ke 4 8 0x2aea087db0e62cbfa862cc6bad22c698985)
(br 86
(ke 5 8 0x78b32b4b762d259a8e2aec78cc8adad21a65a4b35f45a58518f2825f531)
(ke 4 5 0xa197226cc714657cbeab647898866cc75a52f))))
(br 112
(br 105
(ke 5 7 0x7d96e28ea18b3aaecba8ec7a36b488d8b495aad8af89f32c27cb3)
(ke 5 6 0x1ae12e65ad212ec28afa6e0da979470da4b8a915b28cfb))
(ke 5 8 0x30455c5a5472be4bad232c6198219627d573c4d31572b65a4d1025cc33ec3d88f1962dcd7)))
(br 134
(ke 5 8 0xc483855b6e4be8cd06c469a5e57ca398f6e4e10c31b9344e72b569)
(br 102
(ke 5 6 0x2ae754e127c579e6b49123844f96956cd30449023041862dcc1344f1)
(ke 5 5 0x2bec2966c29ce78ab6614d36f4ea9c2b49a639c614a11e260839c23cc3304d1)))))
(br 102
(br 96
(ke 5 6 0xb59730bd57c9b8ef26e28e7897a4356903dcbd34d7d)
(br 152
(ke 5 9 0x5048146ce30bf3bccf18617d2ba27cd3156798cc8ad3c40c792f33ca13c4bd)
(br 68
(ke 4 4 0xd33cccf1e20a15accb2f569)
(br 103
(br 120
(ke 4 5 0x16717a478ab9428d8f314716b56ca3)
(ke 5 9 0x11e3841ece31422fcad07091e16350455cad9c25084797e8d8509462ba798ab))
(ke 5 8 0x30cf10a12f49b9e627c708cb17a698a19560579a670a1a04f9c22f4d317e3c55b)))))
(br 94
(br 115
(ke 5 7 0x1ae4c58f13151c55d7d097b362ec5f4b1b16679850cf94351c60834c4b8bd982beaae28d5b)
(br 112
(ke 5 6 0x57c1864b8ab94334d690619f611e4f95f2b4a39a6ad8af825c4f976b48af8d356ccb)
(br 105
(ke 5 8 0x2d20a151caf861aae11e679e213913ead96b2e6ab97d33cc198f18f51cef)
(br 119
(ke 5 6 0x3c4a092f1673c4cf156b585ecad99ea38b58d717d32cc3)
(ke 5 6 0x16b5a4b595f23ca085ac8d9e25f99e057d8f1675acf133ccb)))))
(br 96
(ke 2 1 0x718b1)
(br 92
(ke 0 0 0x0)
(ke 5 9 0xad8e31ed572a4a08bf0b590d15270986097185504e132c19e0cf55cc2ab6709310ad8bea1a708b15a4d3)))))))
(br 66
(br 102
(ke 4 6 0x166504c89a619eb9ab2664689e20c13cd37)
(br 194
(br 104
(ke 5 6 0xaca5e78859cf12dc588f30aca5e1692f6ac9392f4e7)
(br 105
(ke 5 8 0x304d88778c12624f84f982768b75a459c2b55d0b4ad659cbd0bd19eada3617a9c8182b4aba564f3)
(br 113
(ke 2 1 0x56939)
(br 118
(br 101
(ke 5 5 0x5eab2b58f10f12f5690f11821673c4bd57c57c244bd0ab28541)
(ke 5 9 0x1e22d2608575412b427c57cc15a4518994bc4bcad2fc3044bcbf284504a9))
(ke 5 10 0x173565672c6978acad61592d665abe3365ad5b3c4bd09c97a738a08e72b4cf)))))
(ke 5 9 0xab86099e15a6999117e59c624a133ca91594dced05ccc15b43046595a788d1)))
(br 118
(br 174
(ke 5 8 0x5ac8d95a2f457cc15a4d30c496b34da51ce2365ad41)
(ke 5 7 0x5e996186ad9e239c264508608ad236ad9a650432c0a132d6b3055f))
(br 94
(br 115
(ke 3 3 0x2dc285a557539)
(br 156
(ke 2 1 0xa156cf1)
(br 120
(ke 3 4 0x564b595f304d3)
(br 112
(ke 5 8 0xca0fb2b56915b0b73eca116b5042fa27cd35a43286990616e16e2e8ad2856b32c5652f)
(ke 3 3 0xd35a4fb5acd7)))))
(ke 4 3 0x18956c9d09d3044e92f3850d)))))))))))
(br 142
(br 161
(br 160
(br 187
(br 210
(ke 1 0 0x16f)
(br 186
(br 204
(ke 3 3 0x891c6322cb99d)
(br 184
(ke 4 4 0x335616d466b5e718c9b2232e38d9d)
(br 234
(ke 5 7 0xc7aa616338c58d976d4ce96d0cb0b5384698e32545e99217b254d50ef33561)
(ke 5 7 0x39d610c9ac2448dc8254b76c4ad36a674cb9a17f43345eac2548e3))))
(ke 4 7 0x66967334b3b2aea9b51952ceb886ab1a16259d6d)))
(br 82
(ke 3 4 0xf11f66aaea0af64ce3)
(ke 5 10 0x64cb18354caac2668708e70e75bc28e7097b2556f64c519ce3cd61079996ab96b5d4584c988b96b5d567)))
(br 125
(br 173
(br 157
(ke 2 2 0x2ca698af)
(ke 5 8 0x18e3bcbfab22bc644a339c33e6b8d79ce4982fe5195939c9f0e70a328eb68acacacd83247093e6956b))
(br 96
(br 115
(br 172
(ke 5 6 0xc92557517b59469411ebdada1c6bbada585612fe358d2b6a0d12ad7364cb5)
(ke 5 7 0xc7861d8735eca851aea35e9796ab085a8951734bd65))
(ke 5 8 0x34a26cb6897b2e5cd590bf847a8eac96338c2bd610b7057aee718d319235d65))
(br 187
(br 82
(ke 3 3 0x1752ca688c938c38cd5)
(br 75
(ke 5 8 0x1912ce604bc9710d2acaba8d798f33e12f63d871915d5612c61de1aa7386a9c61ce3545b9a231559)
(ke 4 6 0xcb0baac2146674f12dd6534432ce115915927cd5)))
(ke 3 3 0xac96e276778e3))))
(br 120
(br 172
(br 185
(br 187
(ke 4 5 0x1661aadaada6d4ec98f67c99b3ad2965)
(ke 5 7 0x16e17b5d435abf91f3543bd932cc342ba9b52d4bd9936946859d1935b4c1))
(br 205
(br 113
(ke 4 5 0xef1dabaa8e053992bf95618256ce7)
(ke 5 7 0xf33049f879956196978e726c22cce89f95b14a6a8bb95b5d469446d9d05796a3556d304d1))
(br 200
(ke 5 7 0x3249519ab284c96a14a6882a9971a6b88bd9a233234577694122274d15b4d5)
(ke 5 7 0xbbb3a56cbcb4a27ee28c697b5d438c24cd115b3556d))))
(br 178
(br 205
(br 102
(ke 4 4 0x3046597a27e798428c117729cc9)
(br 179
(ke 3 3 0x304cb3245e8f3)
(ke 5 7 0x254e31a24a864ab636a674c119d0ab38ca55d43045299f17556ca30738c92d4664b10c929591)))
(br 200
(ke 5 7 0x7384a9ae31c6b92a5894e7546989fb326485b94a14a16e4486492a6683249511a0ba3cca51892d4d1)
(ke 5 7 0x16359d7b4bcbb8d7b3e36aba9820b7196978bc999334665674fc2dc8b8e70e74bd93)))
(br 186
(ke 5 7 0x1736a4c89a530ebb8d12d4588cd946336bb98264c2f46a8e70bd2c55b)
(ke 5 7 0x32259c66c65ace2f4d69992e25889f9771461a2ad967644d5))))
(br 115
(br 200
(br 178
(ke 5 8 0x31e12a2b6518ac98f2d412e5a96e6882b66397531a4c97631e5fca32544283453f2d4c9)
(br 172
(ke 5 8 0x634d287197f17f694da9935ec5fd772cc5dc2ec7192e9f8bf93f56cd5)
(br 186
(ke 4 5 0x63c85214b5326b08a399b2e2ad834cb6b2656d77)
(ke 5 8 0x16e9f99335465428cc69931935bcd51663542acd1146ca9b55dd6116d27e5fd5b))))
(br 185
(br 172
(ke 5 5 0x2f66aa5e5fcb50b5156c985d897b261934bcab3042ed77)
(br 151
(ke 5 6 0x5d8ab0c92cc6096f304598bb0c95956d0d52f616a6081ecc132561)
(ke 5 5 0xab5845858f059ac25bd632bc5aac260a420a330565)))
(br 172
(ke 5 5 0x9fb4a5d44fcd50bdaea12e6aab62da1a65b57516d51cab0d116d38c6b694c1)
(ke 4 5 0x5596a6085ecc15d5611471895b55b))))
(br 90
(ke 5 9 0x594d30ac8558b71fc31a2c5534fc3444a98d5dcb7594c938c5b49f8ac9a6768f3)
(br 105
(ke 4 5 0x28e5ac47cab2ac971e677aee1655bcc1)
(br 113
(ke 5 6 0x28e295615957f1debb8c10cd1672dd3f0b2a7e0b93544292e3056d)
(ke 5 8 0x2ca5d4529655dc97956b298d54d3f0853352f156599de354146709ae18d4fced))))))))
(br 160
(br 179
(br 106
(br 186
(br 75
(br 125
(ke 2 1 0x58cb7)
(ke 5 7 0x718b317eb18bd0b518ea98c79a117ab9996cb8e318f6145f8b4ae655d9b0b70bf1968b8ab99e3cd8b))
(br 100
(ke 3 3 0x199294af2de2fcb3)
(br 125
(ke 3 3 0xb596eb4b1eaf8c3)
(ke 5 7 0xf719e3b4b5b6a2b5d52f66785ead25a8b52d66b86797e132659e21632fc614cb0b538ca515716a2fcb3))))
(br 176
(br 174
(ke 5 10 0x5b97b38c7d8f3684685b50bf5ac6858f3520c192ec2b1210a75595)
(br 206
(ke 4 7 0x15730ede92e17b3edd5097342b48719872fc754c9)
(ke 5 6 0xd0baa30e4eb0a3aa4ab2a07197ec2861d851924bb7a187615b5)))
(ke 5 7 0x754332685b55745c43cd5d6541e263cf1192b48bf55d9d15f16b574dd99d16b64d85)))
(br 121
(br 194
(ke 4 6 0xc76255d0bb1964b9c21e26b8cf)
(ke 5 7 0xb55d44a84a92e1665a9c217528415eba96a6681665ab1666cb59ae15a654b0885032cb53b42d4cd5d4cf))
(br 101
(br 90
(ke 4 6 0xcf0c933d752d67882e2ba96e718b685c5756d4ed)
(br 186
(br 118
(ke 4 5 0x112294678c906490a5f84384299e30c97)
(ke 5 8 0x21ce116230c6784299216e324194d70c93c4bd0bf33418677828ce3324a5))
(ke 4 5 0x1c2b08c930a708ed21455ca5)))
(ke 5 6 0x185254b31ae32a6687099e18f2be33cc938c2b45a82b4cf169385750679de3165ece165557))))
(br 176
(br 103
(br 106
(ke 5 7 0x16635c244c79c628ce31662fc6b9261c6a3828ce317e3dcb7)
(ke 5 6 0x6d6d5d52d428c648b52145d435cf72f42ea384850d72d4cd))
(br 89
(br 106
(ke 5 9 0x23e32a63447d852558328e4789f1472bc8f899ade14763ca35d43847199a12638c574c916e5acbf)
(br 102
(ke 2 2 0x196ba8b5)
(br 94
(ke 4 4 0x7b88517e39c70aea4a8b5)
(ke 5 7 0xba90a1c628c38c7b96e4a823664aea2de4aa3628cb5054aea5682556b614e1))))
(br 75
(br 100
(ke 4 6 0x6aaba5d417ebab1612a71a3632c5d58b0d735569)
(br 106
(ke 5 6 0x35e718cf9f61ee8f84a8f70bd5d5690c587ba3ea98c5abec2847c5ccfb2dcbf)
(ke 5 5 0xcb2b46149d2ea7796e8f996708ba8cb35cbd0538d7384b5)))
(br 68
(br 180
(ke 5 9 0x35c2f4e117a5d87bb0a5d44a87d98e31e17e7d9466a86a96a16a354cd)
(ke 5 10 0x659c219616b1acbf0559968f95628c4e8cb0911465d8cf97e26628c5baea31cfb35447ccd))
(br 102
(ke 3 3 0x2dc9535cba92a3559d)
(br 90
(ke 3 3 0x2be6bb5e5cc32d1f)
(ke 5 8 0x2b45e826cbd1467d8953dc60cd73542e4568738ef1c25e810a7d8d72f435c9532575)))))))
(br 171
(ke 4 4 0xca8b7654cd3062f66d575)
(br 106
(br 181
(ke 5 6 0x2daa98c315a559f63dc65abe2fd850bf27e27e31ac29ee2cd5d)
(ke 5 5 0x326c28c2aba2be61425d935cc5cc2ad8b63ccb25c34dbb61553))
(ke 4 6 0xb4aa6708bd1da5ec3b4a56141753858516957d6b)))))
(br 157
(br 176
(br 175
(ke 5 8 0xd6ad22fa5a8b5604c68b7594e31693ec5fc3555b2fc39d85)
(br 180
(br 106
(br 100
(ke 4 4 0x12acaaba738bf95d38c38d8d)
(ke 5 7 0xc591e56c38cb597e2d462cbf95619533aa38bf39c2f43dc5acbf0c29eeb785face1ee2dd8f574fb))
(br 98
(ke 4 6 0x34e9091b1e63ecd30b38fb574e1)
(br 202
(ke 5 6 0x4a84a96e2ce102738428b538cad0cf67cb52dc648cf38cc10e31923cccd)
(ke 4 6 0xad8d6b1a1a6698e11ce5e8b90e730585))))
(ke 5 7 0x15b1471812de5fcad9aa73867860b021cead8c93bc2d4e72b6b2856b0a066aae3ccd33157d)))
(br 178
(ke 5 11 0x2ae0d116e152beaae678ab966788e10ceabe718fb59c7997f)
(br 180
(br 191
(ke 4 5 0x5faae38cc28ce9ce242615a53555b)
(br 188
(ke 3 3 0x38d5d56cd2985)
(br 194
(ke 4 4 0x46cbf17e6aab639c2fcd3)
(br 200
(ke 3 2 0xceb4aad995)
(br 173
(ke 5 7 0x34c11ece87697e6a8be9de69b7677b3a384c50e733a33a39cbf3546ec255cd65557)
(ke 5 6 0x3762ba6a878aae0ed0ad3c467b2a789daca9aa5f8e155d9d))))))
(ke 3 4 0x17eab9891aa2d63ed67))))
(br 159
(br 173
(br 141
(br 120
(br 180
(ke 5 8 0xaf96b354bf1962f4564cf0bcaca5b4694d532a5886486b8b335495)
(ke 5 8 0xcf3346485499e1665eaca16a5942d57169433d9506aab2c2835c598c4ace32cd50bf33c354ac96b2c56d))
(ke 5 9 0xae8678e102c56d2d4e357c33c51cd7306718cf0953b477992b481aa30664a2e18557ccf38cbf))
(br 106
(ke 5 7 0x162564f105b4f15acbf17139c565a560ce339c30a32cf15ac51cc195d2d6648738768cd5ac5ad892fd69)
(ke 4 6 0x19633a6697eb49da14670835d6916532cf1)))
(br 179
(br 175
(ke 5 9 0x5f8b719d0bf63462d850cb5a467b0a594f11c29781c62d4b746d930ed6245b42fcc6b0a2d56b)
(ke 5 7 0x66c8d8cd865b0acd8c996e8d86d4d130ab59e22d25ad5d))
(br 182
(br 180
(ke 5 8 0x62c778e70bf97e55b7662cd50c586aaa65cd2f32c7991b)
(ke 5 10 0xed2fd8b1c61960cb3b4bf1c61da1da9788b25e7b97f32638cd5325730d7159354f118b17f354e7))
(br 185
(ke 5 8 0x16b0ab2d66aa8e3825fd691ce324d55740e15accb5941ae3543dcbf5ad1f)
(ke 4 6 0xd5196b2b3615a6156917e61d6b)))))
(br 171
(br 185
(br 151
(ke 3 5 0x2ccef1ce33c658bf)
(br 163
(ke 5 12 0x708ef5a45a477b06ca97d077ad233d753245d4f11692425d4d30ef1a63b56d0bfab65ece709b1a15ed59)
(ke 0 0 0x0)))
(br 180
(br 153
(ke 4 7 0x3c42b58b59cb099239c5f95b)
(br 119
(ke 5 8 0x5fc5d4c18951a6c18b119acaab65683c4ad1c134d6b)
(ke 5 7 0x66c2b4599c2136484ad34c34ce156c34c588b51466b8306ca97556cf1027d8356ce7)))
(ke 4 7 0x2ea56415aba9a6ad82d55b39d7d51c51d5f)))
(br 163
(br 176
(br 125
(br 106
(br 174
(ke 4 5 0x60ceab0660ad27b85a58316956ca3)
(br 214
(ke 5 8 0x6445fcbd0da1464299560c5fc765835d569097baa6c416a608edad2ba9815cc3dd63)
(br 209
(ke 4 6 0xbd13a675893259d644c1ad2605d536a19f5a595)
(ke 5 6 0x30c478b713e7b856d9f28c5cc25ed79822eabba5e644c18c19d55d43dd635a58f))))
(br 98
(ke 3 2 0x644b34bce1)
(br 202
(ke 4 4 0xd3214688c135c71886982384b5)
(br 218
(ke 3 3 0xc09870c15d4b5)
(br 186
(br 90
(ke 5 7 0x304166d085ead25dd8f5f4b339cbb873ad234c5ccd115f38dad)
(ke 4 7 0xd334c851322a45c8d1034c6b96eb497a169214c1))
(ke 3 3 0xbe8e3344e75b4c1))))))
(br 115
(ke 5 7 0x5ccd50ae92a5645fd5d60c60559354574b48c15d55b0ef0b538c25e598c10bf8b36ecd55ccab)
(br 105
(ke 5 9 0x8f5d48f88f33e57cd519515b2d2baa36718ad96b5cc384d70d72d67b8ef)
(br 85
(ke 3 4 0x2e647ce105a99e718ef)
(br 90
(ke 5 7 0x28c669752da67ab62b6af816635d6946cad9c20d75acf7)
(ke 4 5 0x15b214e31de12a609c28dad2ca8709693143dcd5))))))
(br 143
(ke 4 5 0xf12d6788789465741e2bf8fb564d5)
(br 106
(br 173
(br 174
(ke 4 3 0x2febaafe4f9f65197f169624e7)
(br 172
(ke 4 5 0x1912f6ba9915b438c7d8e76746757f)
(br 192
(ke 4 6 0x2d65ad6d60c2559124233ebf975)
(br 196
(ke 3 4 0x67da35a4bd975)
(br 180
(ke 5 8 0x18333a5ac70438d215fc685a51a16750d0ce9a6908ce97aba85e886aeab68ea87d8e743595)
(ke 4 5 0xcf9912a6cf9c9352ba867869cfb67d7b))))))
(br 182
(br 125
(ke 5 6 0xbb92e2cc5cc9b32e192244e35a416a4d8bf96938cc1)
(ke 5 5 0xd70c90c95fce31c65cd691732cc7197b5a45a4b35fce7))
(ke 5 9 0x1921ce7b92f3ec4d8d72d6d2816e979f6ca8684d8b3a0c9674674fb754675f15d569)))
(br 173
(br 141
(ke 5 8 0x1751ae78b2ac3aea678d35b45657d0e32f62f6baabe1a512ae08698d719eea83c5752f56917f19a5d55d)
(ke 3 2 0xaf8b55b4f1))
(ke 5 8 0x16a68a5e0cf2da738c10ef1f630d751922d4e71820fb4bd955a573)))))
(br 120
(ke 3 5 0x25e6595b5a4bc96d)
(ke 5 9 0x65ace2daad832d6717556c32d612ce6a825ccb38432d5b1ae1752ceaf9c61615d4ef5a4c9))))))))
(br 134
(br 115
(br 156
(br 106
(br 182
(br 175
(ke 4 6 0xfb4fcbb99302d4ed21d5b14758c3ed8f)
(br 87
(ke 5 5 0x51ca18c8ab616aa39591b4564adb0ab985994714756d7b)
(br 186
(ke 5 6 0x890cad29622e4604565b91e456ca3b2228e1da51d5b15b564b5)
(ke 5 8 0x558a360cac96ab98ac98d0b55ed87195372ad851d6118356da56dc64c2eeab867a8e2c69f95b6dd91))))
(br 186
(br 210
(ke 5 9 0x3eb1251cb98ada86584ae95f5ec5ec58d470bf9c664d5b2be5a860c5d8bd56d9f)
(br 196
(ke 4 6 0x2c654c33e5ed913224c8b130a5aab61af56d43)
(br 90
(br 42
(ke 5 7 0x92ad8970972cc991472e46e4790cf2ee61467d5b31a448bb95b15b33d7b)
(ke 5 9 0xdc95b26e4489956418f5cd5951c564d0ac631e61d6115b17325c67aa62fe56d5f))
(ke 4 5 0x635911465ec550891621e5b9))))
(br 174
(ke 5 7 0x30a584ad85bb426d46859535246ae62c233ead8af98f5cc28c6855b60da5)
(br 176
(br 202
(ke 5 8 0x30656c9dafe17ebbb220ad15ec8b0216a63448b0e3aa122d098d0d193216e48b4a2b2604b518f2bd73)
(ke 5 7 0x13257cc397304bab263d5b33e5996325c2dcad19f63d9161463da5))
(br 198
(ke 2 1 0xbd977)
(br 200
(ke 4 5 0x684bd95b0cf166b98b989a1959f2e65a85526585)
(ke 5 6 0x5ed5b1a1326b989b98707938c5b9930e3264b55cd85)))))))
(br 114
(br 171
(ke 4 3 0x1665f97333c49b222c55b)
(br 189
(ke 5 10 0x61ab25dc588ef2be5fc3d9862bc32a61ab2ad82b42b47b5cc1ed5b33c564bf)
(br 90
(br 190
(ke 3 2 0x132599595cccf)
(br 186
(ke 5 6 0x11e9baa650cac9da2bcbf83a8f6ad8ad8d719e4c8b7)
(ke 5 5 0x2a656c2dc264992e6b1b2aac8c1b2215ec0b2a2fd61)))
(ke 5 8 0x1756458554c132b9ab215ab08234c315aad80da61ab64786b8972dc322694645855845e55b1615f5b1))))
(br 94
(br 190
(ke 3 2 0x2ccbf33c24585)
(br 90
(br 186
(ke 5 10 0x28651c2cd852ee0a11a2b98d733c3299f23c4484797b2bc57c7b08f5fc0d12bc8f214344a356c5dcbf)
(ke 5 7 0x2e633d5f2b6b6823d5b6944bc344a317eb082dd532c2c287349b8518995cd8518563559))
(ke 4 6 0x1591942b625cc712e3f97b1463283295b69575)))
(br 104
(br 90
(br 91
(ke 2 1 0x17757d3f)
(br 81
(ke 5 7 0x2e6d6ada55cad8b69ad2042042055b0812bd9516d2342c575)
(ke 5 8 0x599850cf0baabe2bd6d2c415ecaab2ad85655b6148f043aea614ad)))
(ke 4 8 0x2ea58b2215b0bac2962428ad1943a88d))
(ke 5 6 0x56cad17e42899172ba8ac8bf0bf33c9f84d88f04c936ac8a356cb5)))))
(br 161
(br 178
(br 200
(br 106
(br 173
(ke 2 2 0x2bc9f97f)
(br 159
(ke 3 4 0xb75a4bb136136578b3)
(ke 5 7 0x1c6979931935bcbf84c9896bcb319716915ed7862d695fcc792e16e27c2ccaf2de63d77)))
(br 104
(ke 5 5 0xc79464284296e2d2166428b49464684695b08d5a48f)
(br 114
(ke 0 0 0x0)
(br 100
(br 74
(br 176
(ke 4 4 0x639665b89718d16e5d8a3)
(ke 5 6 0x7703b9af2dc491752e632e518ba38c639662625d89894606d4fc5987b5cc99))
(ke 2 1 0x4c8a3))
(ke 2 1 0x2acc7)))))
(br 185
(br 172
(ke 3 4 0x2d25a5935fcc7977)
(br 186
(ke 4 6 0x17a9882546a99212a5da5e5fcb75a44c58f)
(br 151
(ke 5 6 0x1362ccb72cc5b8c79362acd10b7326638518bb04c9723d85d9661765a4b799726cc9)
(ke 4 5 0x1a25a4bb15e648bf9460b74fcd5))))
(br 180
(br 106
(ke 5 7 0x2e45d8af3242bcdd96e13644c7bb1615e1af62cb718b6cc3457f5d425cce8cb97f6d559)
(ke 5 6 0xb908d34410a6897a519a264c3ed6f16f5ec13664b165fcb7))
(ke 4 5 0x14634a28cd527e518989762bcc90c90c9694c7))))
(br 182
(br 106
(br 180
(br 186
(ke 4 4 0x4bdaf324df8973445c95e1ed5cd7f)
(br 113
(ke 4 4 0x4fc2bc9fab2c58af2bcc596e2ecf7)
(br 104
(ke 5 7 0x6555331251de515e1bf68457b5a14712e5bb2212e2dd59)
(ke 5 8 0x44c51d2f2b2244af14644c6842ccaf4bc44c54d2f3245ccdfab24d851cf71534bcb9))))
(br 173
(ke 3 3 0x2ea564a998964d91)
(br 159
(ke 5 8 0x585951563dcbbae62ee16ac7b2231251828c9b54c61d59)
(ke 5 8 0x5195932225eb185585993e2b25785797f25d7716a49a5e31cb312228c564af18b25d93))))
(br 66
(ke 4 6 0x2b64fc25c5995b694a32bc9709b2ccbb95b5d4d1)
(br 90
(br 176
(ke 5 7 0x40a7e1665e89f84b95e5b9a212f5a43dcb993651a7e1464b85d95b2ccc905d4bd5a48f)
(ke 5 7 0x3459503894609b4c4b771432457868afe63c7d9a21dc5084bd6926cb704bcbfad2688d323d75))
(ke 4 6 0xc75a4b912e34c6396e194136648d128cbd))))
(br 186
(br 152
(br 105
(ke 1 0 0xb7)
(ke 5 7 0x16e5a426cb51462d45e9f62e2cd9712b451ab65bc9798e17a5d83d84bc7b31cad58c2e2ad99b55cc9))
(br 180
(br 106
(br 151
(ke 5 7 0x5b9930bb58ccd99726c65cab0b9b3661cbb3164b8df855b2e2ecb3)
(br 191
(ke 5 7 0x39a68471dad1716cc64cdfab215662d7733608566451851cb70c9684cd8f655ce3)
(ke 4 5 0x37e56c66daf336ad97b51caf)))
(br 104
(ke 5 5 0xcc92e2ac25ca32f4b765d931476bc2b49b12e42b7e57828c2ac972f57f)
(br 105
(ke 2 1 0xed2bcb7)
(br 100
(ke 5 7 0x2549b2d4578bb1ec2ec9705847b4bc5d8fb336b98e35fca305189b25c598778b899b4bc7b0752bcad)
(ke 5 6 0x26db556c892b41d4b90b715a4a9da0b928c26c5d96e16e5682d489284bd)))))
(br 173
(ke 3 4 0x324a395317f56431d9b)
(br 176
(ke 5 4 0xab342d098f5cc4ab2a3266ab224bb5e7daf66996ac3861cb52f577)
(ke 4 5 0x1bb32e2cc34471b3632e64cbbb0e16a64d73)))))
(br 202
(br 176
(br 106
(ke 5 8 0x3262deb48b492e0b327c6958f15ebb95b1732d49b16616651863cb9946564e316e64d3f)
(br 114
(ke 2 1 0x688b7)
(ke 5 9 0xc70698c72b4694c696627e5b969146648abad25bc6ad731ec7142bdaf2ae68851b022ec324b498e34cb5)))
(br 106
(br 173
(ke 3 3 0x13f2feac991)
(br 180
(br 86
(ke 2 1 0x5ecaf)
(ke 5 9 0x1569f96f15cb517b2dc38c4d9761765ecb30468950f25989112e2258b0591471e4478b31a2254af))
(ke 3 3 0x27e5ecc9973)))
(ke 5 8 0x993245ecb50b50d32b56f27e2b4518b5325690c90ad3957104bad22b4d1)))
(br 106
(br 172
(ke 4 5 0x7d97f0af66d692ee16a12ec385ab225a4b3)
(ke 5 8 0x342b08c3b1e2febb8b9b423242ad931c61125bad2a984bd695c45a557))
(ke 5 10 0x2c218f2ccb499218f3253f0b99665eac22c2b48b495a1532ae64932132ac96a2c2564e5))))))
(br 151
(br 157
(ke 5 7 0x2fe18d2fc67abe2cc166c285ab8a594c90bf3553f0c933d910cf1ca6157d)
(br 171
(ke 2 1 0x5ed47)
(br 172
(ke 5 7 0x778b18c39f62ea342b6af65986a8dcb8e65db539aba82ccd55fdc75cca985ab36baadab493f)
(br 159
(br 176
(br 197
(ke 5 6 0x1a26cc9310a6885f9aad087d83ec5f3558f03f8932fcb70d50fb2d4c9)
(ke 5 10 0x17e1561565f8b29950b351c5a9566a8b29923aa5f868b527d86a8b799263c5b976b9953))
(ke 5 6 0x16e6ab2ab98c93ecb18bf1aac5abe54d6d0afae63ed65))
(br 175
(ke 0 0 0x0)
(br 163
(br 180
(br 106
(ke 5 8 0x7d8d08b515e33628c4b96e166e39d53ed755cc2fe7d8558c18b996a5ecfb2cd6d)
(ke 5 7 0x1136545b42b4c93ecb50e12547545cd6d1de18325cb72d5733441d45ecb5324fb07799e31c3ecd166d75))
(ke 4 5 0x63ae6b18679631aab68b18a316a6ecb368561))
(ke 3 3 0x1872d27789b)))))))
(br 106
(br 155
(br 174
(ke 4 5 0x5dcb35d4ad96931214656d57)
(br 171
(ke 4 6 0x57cba8b313656c31e5995b65569)
(ke 5 8 0x36aa9851ab62ee5a460c17a4799356d9f17560c2ad63276da89fb3ebf8b497515b64c56cb35cd59)))
(br 157
(br 176
(ke 5 9 0x1922fc0af64cb35dcb78caafe2fec6a7e1c6678518c956c33eacb0ac88c6825d596155f)
(ke 3 3 0x67d9f594ab95d))
(br 159
(br 173
(ke 4 5 0x5a58357460d651535842d4bfb264b8c097f67d59)
(br 176
(br 95
(ke 4 5 0x519a72ee2dc16e3258b57c69d63)
(ke 5 9 0x1766ac7d8558b75cc38c5b89b62c32462d8f18b64cc397f0870950bce31aec784d9920f659ae651959))
(ke 4 6 0x19f60d695cd5d2c61eeb2959)))
(br 176
(br 125
(ke 5 5 0x61c60ca309713ebb9955cc5cd75654af851aeac1ad22fe28d5b)
(ke 5 8 0x3265cc1c62bce333dbb1660e360d7f0cf5ccab15732614664ccf35e2babf8af17557d5b))
(br 173
(br 186
(br 201
(ke 3 5 0x1737344b99d336b4991)
(ke 5 6 0x33a69428d6d0a334ae685b5592d416a478cd9462e5910e337e0f22559b12e1c6dd8b619e598c928d69))
(ke 4 6 0x518b369457afe6546456d))
(br 180
(br 182
(br 171
(ke 1 0 0x9b)
(br 196
(ke 3 2 0x17a5fc66cb9)
(ke 5 10 0x1c60af69573051966bd82fe5a9c618328d971d55cd750a32d45e851972ba89b0e32ac578ba966675bb)))
(ke 4 7 0x35ecd95e684bd9ad7e46b5cd5fc156c988b33d75))
(ke 5 6 0xbdafe3422f65dd575b433c1922d4b3226cd97b0a35cccf5b575)))))))
(br 171
(br 157
(ke 4 4 0x19e5fac20b5655910bfaee2fcb7)
(br 155
(ke 5 8 0x16915d3245a8d118e2fd696541a630663ab62fa63cb318b0a366d315d416ab48458d34c4b7)
(ke 5 9 0x18b0b98324a315d16a4f97f1deba98e0a35d4cf56cad16d5ed47)))
(br 163
(ke 5 7 0x2e616a558b988532ab48c95a57512e5a9f616a9d8e5)
(ke 5 10 0x2cc6446bcbfb1609b3dd7309b2d4648e562cb997e15f2fcd74fc2cc5fd3f5642e66bc564d74fd53)))))))
(br 155
(br 156
(br 118
(ke 5 7 0x5e4ae92a564c319156cc30b518d30d592ba6a83553f0d55dcbf054cac956bb859d7709f54c64d5f56cd3)
(br 119
(ke 3 3 0x2b6285752b656577)
(br 114
(br 190
(ke 2 1 0x4c99f)
(ke 5 8 0x2be4f8bb95b2345a8af91e3224cab2195564a530c54c2942d55917e6a95632a2a6c285aaea30cb7))
(ke 4 3 0x17554c57d5918509f54cc3))))
(br 161
(br 172
(ke 5 7 0x224d33b4068aee5baea708baab6698ab1764ec1a2638b75dcd5)
(ke 5 10 0x1750e11aa0ba9c22dc27cda93e5cd751952dc2b58d3b4d30ca9762acef54d69))
(br 171
(ke 5 9 0x17e538b715f2fc57c26d5327cad9a616e354e50c5982778e10354b11661aa609a62fd3b)
(br 174
(ke 4 6 0x17727e2a6bb95b324d2aea31eb4989)
(br 172
(br 186
(br 180
(ke 4 5 0xb726c5d8bf0bd0bd2244a9c20fb224f7)
(ke 5 7 0xc28890b1112ad8af9210ad8977359f1e43b5732b61aea992e5dc5996a0af56cc9))
(ke 5 6 0x3ec5b861b2a2c6654ab17707b9f6af96ac6b72644b4b06c2867d850b36353b))
(ke 4 6 0xbb1a6c78ed0ed3165baa60953b55b))))))
(br 105
(br 156
(br 103
(ke 5 6 0x1c6af856ab65a8af98e2b266ce566c5898ab395f55c22c55d5b2d60e32d5590b554d73)
(br 118
(ke 4 6 0x2a62eaaf84a92e225592ea1125faee2be2fcc1)
(br 94
(ke 2 2 0x2b67795f)
(br 91
(ke 4 6 0x9718257c8734a718b33542cce5)
(ke 5 7 0x15911e72ab661848aa60cb2b66a86a982af8be872abe4f819638d5f354ab)))))
(br 161
(br 180
(br 169
(br 119
(ke 4 7 0x9527c5688712a305750c1594c9)
(br 183
(ke 3 2 0xca93e6a8ed)
(ke 5 7 0x6a87096e0ad5d46a93e156242112ba93e31a5b9dacf865d953045d4ad1bb2dced0e13251f)))
(br 91
(ke 5 7 0xb788f2bc9547cd12e6b296f1655ace11c61755dced)
(ke 5 6 0x11f15e15a778ac9da56cad384b29c2b793e3dc324ba9653bd6b)))
(br 185
(ke 4 6 0x4c4778b72acc3956578b29de0ab3bd535dc2ad6b)
(ke 5 7 0x30465c9f2dead9315ac2b470860a7608927c4b9aabb8354c12b2594b7)))
(br 157
(br 171
(ke 5 10 0x6342fc2c2c496559c3345faca6699e2f4314b13bc5a8ed30431419e72ab615b5dd612b57d)
(ke 5 7 0x2baad8ae95f3542d58538cad8355a53ec56c38d5f0a912ac68c695ac88ae8c15f561))
(ke 3 4 0xb75ac7198232c5bd73))))
(br 125
(br 112
(br 161
(br 178
(ke 5 7 0x851aa5d94e2ac4f99632214ab496e2a43bc5384f8a74fc294b72b65183697b13b28caf)
(br 172
(ke 5 5 0x5842dcd55a4b085b9aaca8b08852bc56c192518bb5a575)
(ke 5 6 0x2ee979751950b7355911922dd472d62ea4bcbb0b725e57ad216b5a58d)))
(br 157
(ke 4 4 0x14616e9785196e5f5591854bd61)
(br 163
(br 106
(ke 4 5 0x2fe4bcb75a42ea4fab616930c5a4b70bd2cd61)
(ke 5 5 0x729665a44b96e30cba8b09995d5735a40a35d5735652f))
(ke 5 9 0x15925e13e31e5cc648d293e644b4996b58c28a3595731915acc68b58855a4bb4bd610518bb27cd5))))
(br 106
(br 113
(br 157
(ke 4 4 0x28d3f0b757c478af967185564bf)
(br 161
(ke 4 5 0x564b72fe47a8e28e5598f)
(br 163
(ke 5 7 0x28cbf826cb509328cd71691565a96958c5d57b0b156c8f15f2e6051966b695f5fc5cc3055f584b7)
(ke 3 4 0x2be2b2bf95f2ad3f))))
(br 114
(br 161
(ke 4 4 0x15932cb295b0b29595dcb7)
(br 159
(ke 5 5 0xb293e658bb5844ec57d6b2fcb98b58fe25e4997e2ed67)
(ke 5 6 0x2dd775ccb35d42cd612ba9c93b33eb584fabe588b5166a39330954ed5b)))
(br 161
(br 101
(ke 4 5 0x14a4b8a521c25cb496e97821d3f1692dd6b)
(br 91
(br 180
(ke 5 9 0x2fed29a25cc648bfa6632a448a396b5845fc4a88f0c12e451c9b5d45d4ad)
(ke 4 4 0x2d5652fe4b8b294a0e25aac2594c1))
(ke 4 5 0x2ee2f94614ab4aca5652f)))
(br 157
(ke 4 7 0x1925acbf16eb09590a35742beb58c316e56585)
(br 159
(ke 5 7 0x57c1d4459935845846142ad6164c2edbf5ac32d2f2beea947326b9967)
(br 163
(br 185
(ke 5 7 0xc12dc2da3064d8b52244baea5bad2136558bb89797f5a4c3)
(br 191
(ke 2 2 0x1862dd61)
(br 91
(ke 5 6 0x182468b5192688479952eab4b5eb08b0aee2c225d91)
(ke 5 6 0x16d1ecb517257cd2ac25d4b498209f2be609610755a4c3))))
(ke 2 1 0x64c97)))))))
(br 113
(ke 4 5 0x50d3b2be286a38a396e28e57d75)
(br 100
(ke 4 6 0x584b515d254c104f85aa8e60a7e6b943)
(br 114
(br 156
(ke 5 8 0xb385657b16a5982bd592ce57ca517f4eccd96b67c578cfabe13e2bd830af5ed5b)
(ke 4 5 0x32c2d4a396f2ee5d5475852f))
(ke 4 6 0x60ac20953056928ead84a9822d5391754c4d7))))))
(br 175
(br 100
(br 113
(ke 5 8 0x2fe6a8b69aac5b8a68cd55b53f28e1aa9d89d89f96eb2ac20ed51d75)
(br 123
(ke 5 7 0xb3956b08d74fc5ccb6a8e2ce9d9aa04b9615cc584d74fccb)
(ke 5 7 0xb72266186393633c1733553f2fced0a50b58d54fced32c32cd7)))
(br 112
(ke 0 0 0x0)
(br 90
(br 118
(br 156
(br 182
(ke 5 6 0x19eb3b52354bf5cc17e9f99626cad832d77182354e3)
(ke 5 6 0x4bd535d4acae60cb5d5670cb17e5e4b3afa39a6955b))
(br 101
(ke 3 6 0xc69854bc5f9895b53f)
(ke 5 9 0x11317e59cba84593b4bccf18e38c5b419eb68b697eb58b5ab25fc0e351d6d2b6ba9aa0bf5b557)))
(br 114
(br 103
(ke 5 7 0xbf4e44fd8d1792e631ab0ab21c515b5653f6146bd7b1ed732ce1aaada7255d75)
(ke 5 7 0x112244bf2b22ee56cc309708756c1aad29794e4beab661aea1aa10e0874fc5acbf3542fd3b58585))
(br 113
(br 106
(ke 5 12 0xc59ee24cb38bf4fcacac25d4ab85d4bfada585470b19675d42fda51595b53909f8b38bf6156117f5653b)
(ke 4 8 0xbf304658e2aea28eb69592c45297d4e45b557))
(ke 5 12 0xcb18b1ae26c2e65b996b08c2ace9f9751530bf1aeb5ada2c2ac8585674ec2da5acd751cd5))))
(br 159
(br 118
(ke 4 4 0xb5b729cae6c68c6ada34a59d69)
(br 113
(ke 4 6 0x304346d2ac29d85599658cd5)
(ke 5 7 0x2c232c32d8d394d28b72d6b08b196b5b45ac6344ec5b922b09ca2d616e7b88759cd5)))
(br 113
(ke 4 3 0xab2a4cf18216e2dcd55853b)
(br 118
(ke 4 5 0x61458c4ea72ac99630432d772765a557)
(ke 5 7 0x9d9aa2d618b33cc2ac2cc9af2ae15632d770ab99e4b8a54e4e5)))))))
(br 95
(br 157
(ke 0 0 0x0)
(ke 5 7 0x28cd507bad65b8b58c6a5e0995ac979aab082ad77354c93bc76ad619e324e35dd610325613bd2f5a53f))
(br 190
(ke 5 8 0x5ad69077b365cd571131733bd2f0ed65c6b8ed2e6ba85dc5899e2c2ba9c62d238ca530547)
(br 185
(br 161
(br 119
(ke 5 8 0x529472a630569153585952da25e12a608a996b0c12ac2b465a5eb4aea2a64bd65)
(br 123
(ke 5 7 0x21c5b8952ed5325d3f1462645b44b90e25e5299627e54ce3)
(ke 5 8 0x2424ea5e5b9590b75d4438c703d98e19616e5d8a3594e10558b2a7ebb82c53f54ce3)))
(br 159
(br 151
(ke 4 6 0x9918a715533bc1ee6aada0659deb28b28cb38561)
(br 176
(br 123
(ke 5 6 0x31aa99952d42ec5b45b996264cb15a254ab3542ac2accb19e2dd65)
(ke 4 5 0x658e35dce338d531aa51833ce3334334ef))
(ke 5 7 0x7b982574b682da7bad61ee02fad67b96eae9aa169304ef1c23556b16b2dd65)))
(br 163
(br 182
(ke 4 5 0x5b98a31c9b354ed0af1862acef060ac2354e3)
(br 186
(ke 5 8 0x978a98c33845a4d51ae3dc17b2dcd519e7189784a9822a64bc284718f64a8d69162acc15a4ef)
(ke 5 7 0x6a86b9de33ca98568a366d571aab482b4e1099982778679c635561)))
(ke 4 5 0x16b25e768ca92f6355718aca9da678d7))))
(br 161
(br 119
(ke 5 7 0x45a8e2ac12aba8335472ea6089754d9518a568ba84b8c704fb2a608ab25561)
(br 123
(ke 4 5 0x16e1dc56a5e22c972dccb15328e7196b)
(ke 5 7 0x1aa30418265b2eca97513e2bc6395a1962ea688baac22ea569c21561565dcb70cd18b2dd3f0a754ce3)))
(br 163
(br 106
(ke 3 3 0x16127eb69c617f38d5b)
(ke 5 7 0xcaab65683bd9b5d43bd2f0ad0caad638cb75855b65d7512a58456cb09c62b65acd70b53b4c1))
(br 153
(ke 5 8 0x5844f89b2b66a825ccb3846b86582b575195254c13bc3bce3)
(br 152
(ke 4 6 0xcf38c519da658ef0b29822b52f0ad5ad53)
(ke 5 6 0x16ebf9673545b96b5dc7b8cd655530bb9ee5acd55841aaa9870ac259d2f)))))))))))))
(br 122
(br 182
(br 160
(br 103
(br 176
(br 94
(ke 5 9 0x12f1760a3204724ad5acb5a2625c5f86b96a62c910bf5ec2d4cb1a10c92b575)
(br 194
(ke 3 3 0xbf15a6a8b9)
(br 102
(ke 4 4 0x478ab3aa5c8bdb7ab883688112f5edad)
(ke 5 7 0x35a4bcb896a17e4bcc90853546f4214204b56b4ba95a0ad2ac6498b16a3546d))))
(br 179
(ke 5 9 0x316326176baaa62d22d415abaaa62a65e99664cc4a724bc6bd7518e2eab4ac633eb597b)
(br 175
(ke 4 4 0xce96b2f4b59aa4e43552f)
(br 178
(ke 1 0 0x193)
(ke 5 9 0x2c64bc63d391630d7ac6ea8d7b3eba8a999b6bc5095330a34254cbd5d57b065aeab485d4ab2d65ed47)))))
(br 89
(br 177
(ke 5 8 0xad1964bcba9922ac34cbd05e8b75a45c4c735435cf3)
(br 176
(ke 5 10 0x898f70ad5d5432d62f6978a3196648bd9691ae7983685197215a275850d32f4d5)
(ke 3 5 0x1aabd8bd0d5594b5967)))
(br 159
(ke 5 6 0x5fad613957cb5ace3cc5b9ae2f4324cd0bf23e62cb95c425cbd35561)
(br 180
(br 121
(ke 3 3 0x324b38dae0985)
(br 176
(ke 4 4 0x17a1752f4c928635cbd18525cd5)
(ke 5 7 0xaf83b4afb0a658448d52f415ad68ed16e2ee51cd506a88968575312a985b8cd97b355472f543)))
(br 187
(br 75
(ke 5 5 0x50d612865d84bd8762c30a5d98b5d464c19b59d5f5d4cb)
(ke 5 6 0x16734c57d8519aba9da0b532cbd0cb1a62ea594af91f2acd5))
(ke 3 3 0x2c26a9615d432d67))))))
(br 159
(br 120
(br 180
(ke 3 3 0x59cd546c7158b54d43)
(br 207
(ke 5 8 0x19232c126b5ab65f85f9361ae26c5f96e13e0fe5b9966a89c8b70b1354cf)
(ke 4 7 0xad27227216e659ee2fc5ad6735450c569392d5c3)))
(br 175
(br 90
(ke 4 5 0x9797e25e65859d3938c62d6105bac24e4d7)
(ke 5 7 0xcb19a6a86596e5f83356138c3541365b97e6b88d92f06ab1ab58c959c324a1))
(br 100
(br 180
(ke 5 8 0x35a0c89a2b09aac59773426542ddbb1536b4b3a8619659cf3)
(br 176
(ke 5 6 0xf32d4cd17e316978b29530d54bd8d0e31a268c695a10d5214a3)
(ke 5 8 0xda5696e35ca3176a9a8605c86286d214a354cd51435943555b)))
(ke 1 0 0xb7))))
(br 161
(br 120
(br 106
(ke 5 7 0x2d6698c72ac5b996bb8bb96725c47c578bb966c988b8b711b0b35ec5ecab51ca9ad20d751d5b)
(ke 5 5 0x11e2b66b854d692dc5e8ad2a6b48ce8b4aeabb8ce97556cc9))
(br 105
(br 187
(ke 5 7 0x224b71962b4bd5a409f2ac65ad2648ad5bccb27c5a4b312e1675a4af35451c669de2bcb7ad259cf3)
(br 195
(ke 3 3 0x11b51cad96b)
(br 180
(br 169
(br 100
(ke 3 2 0x8f95a7799a3dc9f)
(ke 5 8 0x28e2de19a4f8569ee6a89086397a0cfaea33e56a424f9da38ca389f1eecf98b23e5bcb7))
(ke 3 2 0x66d9b6b547))
(ke 1 0 0x147))))
(br 195
(ke 3 4 0x2ad693265995b)
(br 173
(ke 2 2 0x13e3bd53)
(br 180
(ke 5 8 0x1de2dccf93e2b477aa619a7986a8ef2cc5d45ecab0d566d470cb0d551c97)
(ke 4 6 0x97b5abda5ea386b56163cb596515716563577))))))
(br 163
(br 105
(br 123
(ke 2 1 0x5b8d5)
(ke 5 9 0x2b616a1aaad86784fab6ab8adad2668569aa324558b75a45a4b596604fa3eabab61aa2dc67d6b33d13))
(br 120
(ke 5 5 0x2d656c8d9395a4ad8ada3e2b66b9aa16e23e6a89c8d55d4cf)
(ke 5 8 0x56cab99e19e978469aa57c72455aee1aa5ed6905698e3363555756cc9)))
(br 171
(ke 5 9 0x16b4e40a359ccf2ce678b76456b4e4f113957cbe969)
(ke 5 11 0x6ed673247887895f017e2f4f127c698cd99370cc8878b3eb383c5670a167d9933d6b0b517e33ced4e55b))))))
(br 186
(br 160
(br 118
(br 161
(ke 5 6 0x2e22ac5e9b52f4ce912b88225b56b432cc498b7356905a996354a5)
(br 143
(ke 4 5 0x59cb399e518d32dd5708933433c2fc224c7614d5)
(br 155
(ke 5 7 0x4b9aa23cd52ac5dcbd96eaf86a8b398ea98225532ce79957)
(br 194
(ke 4 7 0x18b19e3ccb5052996af86797e336196b992e28567)
(br 179
(br 206
(ke 4 4 0x5cdaf34265993342af969)
(br 200
(ke 4 5 0x2b45c8890895dd710bb91228599)
(ke 5 8 0xf314a32c5accd889b42b9aaecd9531532edaf0cd95332d691d516b316b8b7a678a984495332d77)))
(ke 3 2 0x674c5b9a674cf))))))
(br 102
(br 152
(br 121
(ke 4 8 0x2f6d096b665570b8aae648d30cf58cb28ab)
(br 91
(ke 4 5 0x2ce5acc58fa254429922c433c89)
(ke 5 8 0xb28d735a39455c428a3324112204cb1465e8b196717b106cb98b2e62fd6b1c50d35acad55ccf)))
(br 103
(ke 5 6 0x6aa3e2aece83c85e992798ad1464086a956b099b55cce85dac266cafb3a2beb0af63425dc645bd5ad67)
(br 180
(ke 5 5 0x19d1aa4a8649616b4674a1ae2286584224d508932cbd)
(br 89
(ke 5 6 0x28658c4bcb58f359c4bc2b46aa8e32679ac21655c4b3b3aa195705c9aa3bc7b156648bd58577)
(ke 3 3 0xa19a6798d5)))))
(br 94
(br 103
(br 152
(ke 5 7 0x8b11ebeaf6b1a5e18b6245f4588bf58ccb0b71962cebdad61734bd47)
(br 179
(ke 5 8 0xbb0bb6d48937a614cb1575f466d9d0b732c63d8b2646f4810cb325610c90c96757b0abb6a6156b)
(ke 5 6 0x30aaf8afaae8f84bc51b160d72dcbb0b72d45183d92e408c932d61)))
(br 106
(br 89
(ke 4 7 0x12e2ad4363c4994716eb0824c9959c58889)
(ke 5 6 0xc588f96757c6945b99647c9717ebb943156588970da22569))
(ke 5 11 0x34cb350cc9264568a30b49311ae2ccc92dc036932a19a67786998e39413272872a6234ccb)))
(br 206
(br 100
(ke 5 9 0xcc89896913128c6a8599a6369695c44089892a09529457d69664ad)
(br 86
(br 105
(ke 4 6 0xb499ecfabeb496b16b59ca39aa0d566557)
(ke 5 9 0x294cf07162c5b91f25c788bf0b9abe5ac8f86fd5f59d851b123e5849516916709747d5f664d5))
(ke 0 0 0x0)))
(br 86
(br 214
(br 100
(ke 4 4 0x2c2da9615a498840996b0831d634c4cf)
(ke 5 8 0x6585ed612fa63d6162c54cafa3e1536f4b48bdb0ab38b18cb4c4cf1312ce33cf3))
(br 194
(ke 3 3 0x975848f9611b4d5)
(br 204
(ke 2 1 0x98967)
(br 184
(ke 5 6 0x16962d5359ca9acec8b7a62cbd99e64d610bf1a6ab8c96f53119128662dcd)
(ke 4 5 0x2ce679532c23225cd5733c316679bd5857d)))))
(ke 5 7 0xc917135c325af2d5675c42d4bd971584cf05899ecc8584438a533ce5))))))
(br 161
(br 155
(br 187
(ke 5 7 0x169354c9584ab0c92dcad0ab0f6354cd0ad19a798b48639923bcbd1632b65a4ed)
(ke 5 8 0xad976c9ab661cbd8648ed0a52dd8b5a55315366c4c58f))
(br 120
(br 106
(ke 5 7 0x568a512e5cc59863ab6146c3817aa395e3666842f5475fd69)
(ke 5 7 0x2e65a48559495324558599691925899a1c635a1a6989925684d96e3bcd119a32c262b296934cbd))
(br 105
(br 195
(ke 4 6 0x15a3559b2e2a382f48954d69)
(br 118
(ke 5 7 0xcd9bf51c28e4491e15e1125ba3e28e54cef0ad35acda8e54c224cb27d69)
(br 121
(ke 4 6 0xcd94716b2ec9f67c74ca39de0c92b45b89f6fd69)
(ke 5 6 0x59407b254bd3bd715ac1ed531472bcad5a4368ad11e1e59f1992249f5a409f225692f4d5))))
(br 195
(ke 4 5 0xb0ae254cd68bd0bd27d69)
(br 205
(ke 5 7 0x4c45c4e31aa5682b4ef63432cbd0bd1b55c4ed1af15328e7797f6b569)
(br 180
(br 79
(ke 3 3 0x3b46a8a99ae15a35c97)
(ke 5 8 0x2dd71334594a3b5a1ad2ca669de1533bd8d0d69711eced0cc99a0f67695e07b3b4bd))
(ke 3 2 0x25e4c44c565)))))))
(br 163
(br 105
(ke 5 7 0x16905bad23551f2a63251b33cb89532b4628b35a45e9aaad86b5732d219e5dd7d0b89aa5dca9ab6b0931)
(br 120
(ke 4 4 0xb48cd3346aab60d55a4bd02dccd55d31)
(ke 5 8 0x56c6b56106b9aa1ab262d68d55cc11b19ab0b5aad91b1e63546bae20d72dcbd5a4c9)))
(br 171
(ke 4 6 0x1892fa63c988f31aa4c58b2dcaf953)
(br 155
(br 169
(br 180
(ke 5 7 0x6b8d357c57cc713e35c2ec5591e6a8638d30b98892ecc599a08934c669673b4f3)
(ke 3 4 0x354ad8c694a0f276961))
(ke 2 1 0x7689f))
(ke 5 7 0x3b41deb3877ab664ad215356c31aa98a7196d096b56ccf2f4f10a50cb33c6746445e9993b55b57d39))))))
(br 194
(br 160
(ke 5 8 0x59cbe8568d89325699e27417d264bf5f5e51a56b49133cbd1aab08ed)
(ke 5 8 0xbf15315b4e4f105fa7eaf95f4fcb093b2725a97d2f565))
(br 198
(br 176
(ke 5 8 0x6797a5b8f325e9f9920bf55c2e6d79674fd5f0c599ebe969)
(br 180
(ke 5 8 0x59d3b0c4a6255c624789aa32444d7173444c648cd1135c59d50c1aa16b3dcc8b3a648bf4fd65)
(br 178
(br 161
(ke 5 8 0x192d496b3259d0c92d5670d317a6496e45cf725e1561a66a99a14a1923542d669ae6bb8648cd4c4f1)
(ke 5 6 0x8f9bd5f4c895313964464a7e0d546d9d57d6705acc90cd0992f4f154d31))
(ke 0 0 0x0))))
(br 190
(br 160
(br 171
(br 155
(ke 2 2 0xcd4ed69)
(br 179
(br 180
(ke 4 4 0x37a2d53b3164ec5a96e32cbd)
(br 103
(br 222
(ke 5 8 0xb0ac24cb361325684cb8617a15a72b169d8cd99631233634de35ac394518b08992fd7b)
(br 197
(ke 2 2 0x3945e8cd)
(ke 5 7 0x26478a761e2b98659911ca2f53b5842c665932d0868478b5e35eb985a8cd35e5faf63322656b)))
(ke 3 3 0x2d49932435cf3)))
(ke 5 8 0x63cc196638c5c4cb0d79920cf2ccbf5ed610cf0d097b5ccb747c2fc1665e8978de9ca67ac247d8b)))
(br 176
(br 180
(ke 3 5 0x8f96e59cd316b35cbd)
(br 103
(br 177
(ke 5 7 0x1c6d785a9ae2765ab4232d6705a9956c463da562c63862daf1af6857b)
(ke 5 8 0x14617e47c6b96ab58648b50ad33428cbd0bd32cb50b70b7234bf1bd1c54bcad081334e55ec5ed93))
(ke 4 5 0x1a63942d4cb324b197b324b70d73ccb3)))
(br 177
(br 181
(ke 0 0 0x0)
(br 151
(ke 5 8 0x56a6262ccb1ca3c4d08c71af099684b51d52e6d0b12bdace2cec58d88bd8ea96ac48ad4c4cf)
(ke 2 2 0x31262ccd)))
(ke 0 0 0x0))))
(br 163
(br 152
(ke 2 1 0x69969)
(ke 5 9 0x1790b496e1131561de9d99e699131eeb19336b4b31ad5a45dcb599e4bcc95843242d2909a646d5b))
(br 171
(br 157
(br 176
(ke 5 6 0xb399e2b4cf334d317a17738c5dcd33242b4b8b962cab397b33cbf)
(ke 4 5 0xd79e267ace2b6242679a66f4c48b559d69))
(ke 2 1 0x3cd69))
(ke 0 0 0x0))))
(br 102
(br 106
(br 161
(ke 5 7 0xab5046986a444b4a16633ab9b32624f116b12a224f12dc2ccab05cc234b76659d3242e65b8c96b569)
(ke 5 6 0x19f2c26659d2d2b9a8206d0c928d614fc2fc6482fd3b5ad5b))
(br 176
(ke 5 7 0xc98b712f5cc2d451a7e56caf99228216a3cc8f1461ae2ac812e62e5412dccf)
(br 46
(ke 5 6 0x1915c59d4c45dcada764fcb99e2262a09e2699e62ad6909f16e1ae51992a184bccf0814c589)
(ke 5 7 0xb48cf2762764fd1b32457ccf157046992a196ece8f3))))
(br 94
(br 106
(br 180
(ke 4 6 0x9d812e4796e7b9e234d43)
(ke 5 8 0x5846f46f56119634c89166a1a8219d59c132a1b7a788674f156c282368a193f69573))
(br 100
(br 176
(ke 4 4 0x13f34d6b35d4130e28235d5f)
(ke 5 5 0x28612a4bda5154368ee96a28c5d2cc3684aaaeb39572d6678a094335c99))
(br 180
(ke 3 3 0x4c4a1b122864ed9d)
(br 175
(ke 5 6 0x9fa3eb3a5e2ce6595b2ae4ecb52265ba8216a5f8cb584cf)
(br 120
(ke 4 8 0x16732c9caa64ec9f8cea8250c2ce6796b13232d5b)
(ke 5 8 0x1530d4aced8aae674a19390de92f62cb731e678b59ae2d663cd358541))))))
(br 114
(ke 2 1 0x4fd5f)
(br 210
(ke 5 8 0x14627e6aab62c2a086b8d51765ac9d9ee4bcc91a6a1921)
(br 222
(ke 4 5 0x50d7b2866a8d355ccca82143354f1)
(br 246
(ke 5 7 0xd52cc344b70d5314354bf13b2726994115f16950ca08b399955cc9)
(ke 5 6 0x5045c53b07b9aaa19e234c688ad9921a6a18bd8bdb5a19250d71505b1))))))))))))
(br 118
(br 174
(br 155
(br 121
(br 102
(ke 5 6 0x3048302149b3058b1562857309f3044c46093662975)
(ke 5 8 0x12a638c130aac8b998559c2cec295a30a15a62cc15d4d31730abae6b39753143144f96712e23cd5))
(br 156
(ke 5 7 0xceaeabb97333abb97d56425c6097e18b2fcb3a7e34a5d55b)
(br 171
(br 173
(ke 4 4 0x1aa5f8c139c2fc63b362ea304c3)
(ke 5 9 0x1aa5b9a6c586553b18a568675a1050afabd8a131664aea18b324d518a16e2fc738bca76b49822f662d31))
(ke 5 6 0x9f8a0aea47d750b9504b4b0a1775045657f6745a589))))
(br 160
(br 152
(ke 4 6 0xc295a44d851ca3351b1853cc2b557)
(br 179
(br 106
(ke 5 9 0x4a96e2bc146ba85b96b4fc17b224a333cbf169324cdb425b4c498b30a67462d7518b55c97)
(br 186
(ke 4 4 0x2dad090a66d9f0c95ed7731c518f31a15ed85)
(ke 5 6 0x17e2dc851ca38467942312674ad3cc25c6797b4e468557)))
(br 143
(br 185
(ke 5 8 0x254d361467a3634eb58c1a7217e19a679ca30a68575)
(ke 5 6 0x19e5ac6859f13f60cc59a628c34c950cf30617e60cd55ad8512e6a8bd15a0af6856d18562d75))
(ke 5 5 0xc5b0ac29aa67ad655c30a67aea19eb4aea679aa2eac28912ee6a9855ad6d))))
(br 115
(ke 4 6 0x2ae27e1aaab8c7146d2a721aa2f29caeaad931)
(br 100
(br 186
(ke 1 0 0xa1)
(br 159
(ke 5 7 0x2b59525459cc546c6a86297317eb491f2ce6aafe0d52fcb99675ac46d5f)
(ke 5 6 0xa399e56ad251cc5060ad232aa3ab617e59c56d4735425531)))
(br 105
(br 156
(ke 4 6 0x2e655c2fc6398a678ab982b395b)
(br 152
(ke 3 3 0x334bc98a33569)
(ke 5 7 0x60a8e276be8c298a6ed1b19555c2dc719aa08d98a60d6d51d691690c50c55f5570c10c55a455d7551d5b)))
(ke 5 7 0x314a3182578cd19e3143155756c33cb389ca761a54e4c157c0c299611e6a8cd8d53156b5a53f))))))
(br 186
(br 160
(br 103
(br 182
(br 179
(ke 5 7 0x2a62f454dd50cb336ea96a1962d56958c6b57b0898cb63d85)
(br 143
(ke 4 5 0x15f2a657c891ad2b416a28d536158f)
(ke 5 9 0x1532d42d4578e32d4a11922f5d508507196a62c816b42be3aab196a2c6bd9522a662d85)))
(br 194
(ke 5 6 0x35471146658ad0cb17e2b55f47c54c54ccd9960b5b1e5aa265ed67)
(br 179
(br 206
(ke 3 4 0x33663d571572f6649bb)
(br 189
(ke 3 2 0x64b5eb1952394ad)
(br 218
(br 169
(ke 4 5 0x196cd98b38cdd8d0828ccb6b573)
(br 181
(ke 1 0 0xbf)
(br 197
(ke 3 5 0x6499b2c663cc9977)
(ke 5 9 0xd787185f9730d538daf58c89b3635e2e6be99731ed785eaee112c98528b515a2f56958ccb))))
(ke 4 6 0xafb1e31e62c56aae5f8e30fa5cc6c4ad58c214c9))))
(ke 5 10 0x54ce8a3e3a210ada8d5196a995f05d8a96d56344daf1992a639ab19ad62c55d9d))))
(br 180
(br 82
(ke 5 6 0x11f1cd58c354c5a6ece971196735431b516332c6aace23e57c9b86595f59d85)
(br 75
(br 179
(ke 5 6 0x1731b558c649962e65d8df897b6ab1b36336c28df8c931e58d8b)
(ke 5 6 0x16331667462c6aa6e47c31e8f8c5a6ec28c79631922f56d))
(br 68
(br 182
(ke 5 6 0x1b92d416adcbaa698af0cb31c50c32c85334bd1aa19b6e585)
(br 179
(ke 4 4 0x63c62c97ac665b6a2a663d85)
(ke 5 7 0xd31aac58daae66744dd8519661abec299d1575cc54d8b47c62c34dbb35a58c33a6d57169543)))
(br 182
(ke 5 8 0x50cc915a5cd4323e5a9020ad17b5cd431965e86b4ad59c63d85)
(ke 5 7 0xa10d54dc6151f0c695a077aa6daae6a185d98518532cbdace5dcb89ad50cc293718f59d9d)))))
(br 187
(br 194
(ke 5 7 0x2a61aa4b8a332c6995f47c2a68fada1bb2d6a999b3165ed67)
(br 182
(ke 2 2 0x31e225d5)
(br 161
(br 68
(ke 5 9 0xab31e65cdd92ac886ed57674658e89d50cb9aada99d5c455c645537342bc778e719631cbd)
(ke 4 4 0x32265cce871b9a17a394ad))
(ke 5 10 0x16e285532be395911965b9c612a336da97e2a6ddace734354b3b3a65c2b4b3b161aa59d1f))))
(br 82
(br 194
(ke 5 7 0x9b2dd5f35431cd9abe5a8a332d1f08fabe62d3716b2f61bb30c354b754d67)
(ke 5 7 0x354ab2a6a198e5cc31d671672c62be9b98616754ccb))
(ke 5 8 0x15f31cd315f30d1b0c7abe65a3e030d1f354c5aa69b8af91f2dab9835479b3662d67)))))
(br 156
(br 173
(br 204
(ke 5 7 0x191061abe5f8d31ce17e17e13e4a83898a6384aace314cdb761cebc9a528cf1)
(br 189
(ke 4 5 0x2fdd52559d1cece9ca788a518a5f89569439d91)
(br 234
(br 95
(ke 4 4 0x16739cb39e2196bc96aaf97957c30d6716d5dd91)
(ke 5 8 0x578e3137734c88718af9a64a8a9ae62f27396a19630c6784f8812ce15326cbd31cf1))
(ke 5 7 0x5a85a8c32d65f8619ced18739534cc2d42d4bf59ce5))))
(br 169
(ke 5 7 0x3c49714ac88b5255371a15cc0a3314cf067af2af85da6e34d67)
(ke 5 8 0x19357cb98f10bb8c131cbda8659c3c43c54333a2ec62aee17a60a6e19d64d730bd5b559)))
(br 180
(br 161
(br 184
(br 113
(ke 4 6 0x34a6bc5bb4a4dc2dcc90e72ad7f0d31ce324ef)
(ke 5 7 0x3cc1aa449e211224258cad34c22458cad39c196d78ef2fe648cd31c658bf9ce34c39daf0d347d97))
(br 144
(br 115
(ke 5 6 0x558649563bc57982718718c12ec3241425ab3622466cbd8892f49b)
(br 101
(ke 4 5 0x7796a3052f07b2bc3049f13ea98c12d6224d3)
(br 105
(ke 5 7 0x18271860ae61aa3cc9b0cfaa659c8f13e322778af66c1d4c12b436a608ad11f2d489)
(ke 4 4 0x4d8ad1822a67183d936638bb8ef38cc9))))
(br 214
(br 68
(ke 5 6 0x638d558cb699d5ec65cd30d51dedd9ce2c6699a566c58ccb)
(br 96
(ke 4 4 0x13671b366989b1b4214ad)
(br 86
(ke 4 5 0x2a66d4bc8c72f27384a99234d47)
(ke 5 8 0x1af312da93331a2a6bc871d7951d731932fe5cdcd05aafe3342fe4a9922e4e3))))
(br 234
(br 151
(ke 4 7 0x2ec6597b1822a64d9922e673997)
(br 119
(ke 5 7 0x1e63365eb764a8ad182a99a60e315a4a99212a324e7)
(ke 5 7 0x1770dd84ab36698cb54cdf9791ce19a64af659caf08faee54daf)))
(ke 5 7 0xbc9a36e4d88bc93615ab6854c6956d34c8917711254dcd)))))
(br 163
(br 182
(ke 5 7 0x2b6cd9a68d8bd15356dd52f647d9b2365ec6995aee9b930426c569aaad8508d33159908d90247dad)
(br 143
(ke 4 7 0x1e218246cc9af266ccb95a6985b99b1826b573)
(br 173
(br 188
(ke 4 4 0x11b069a42608e346c738b98e330599)
(br 206
(ke 4 4 0x3551b2bcd50a1304c967cb886aa4266cd3)
(ke 5 6 0x2364844a95a12a15e3e9aad786a98a31228430c664a146c46cc507192e0fa4d8c5355cd)))
(ke 5 6 0x11b38d7935e6757316b0c15e5970bcb3662a3650b325c5910618e766d7f))))
(br 155
(br 171
(ke 5 7 0x9f1ce39a23cbf39d5b09f3cc26c7396e12162cd5026d8b39c3324596e30dbb)
(br 106
(ke 5 7 0x1a64fb162b62548f069b16c285bace0d327cc283c98e5ccc50d3064ab62fc3c8c131559)
(ke 5 6 0x6993e3bd8b1d35645cc62c62c9b15ac598535e59dbb54cbb)))
(ke 4 4 0x4855b13e3bd5b16738cc9))))
(br 182
(br 175
(ke 4 6 0x5ccad9131c6678c10cb0c956d33)
(br 161
(ke 5 7 0x1cec8866caf754f10d561d5b2e615a38c31ecab9ac4aa6d785acbd0f899290b42b985e9733c4c1)
(ke 5 8 0xcf35e33d1f2e638c33c618579c6ad9e215b55c56cabae66986655b35e5dc304d539d47)))
(br 194
(ke 5 10 0x8913e2fc478b55fdbf306d596e4da3e6a9790789aa628629429b92f)
(br 155
(br 173
(ke 4 5 0x2959d2ec5786297e2d467d43)
(br 187
(ke 4 4 0x3245f94338c5f99719b6b5ad65dbb50cab)
(ke 5 8 0x1e618a6a84859d19d31444c62899956da93326c638cda4211232e4f95636a5ab262ecc1)))
(br 161
(ke 5 6 0x1de6999b14a1cead93614a304e33c41a56b4698a76b5932f6da8dab42674bd30573)
(ke 4 7 0x8f8719e23245a9aa2bebc8c156d47))))))))
(br 106
(br 184
(br 95
(ke 3 4 0x4fd5f2b2b5957)
(br 160
(ke 4 7 0x50dd534a448cf2ce2cec293f)
(ke 5 7 0x73a3ec3a8e15947d7311357c57d6726611e4fc2b2b991219319ab99822263045cd5939d43)))
(br 44
(br 95
(ke 3 4 0x5a53f2b255c27541)
(ke 5 9 0x1730856142248915e59d3f614f109d324274b51852accb1672e428ead8891416149b))
(br 34
(br 95
(ke 4 7 0x1672d616aaf96959c60d594fcad957)
(br 214
(ke 4 5 0x23e55ad2a3897aa62ce9f943)
(ke 5 10 0x1e29c8568af34c738cf44c978cd51c59d3f0f10d08f159d3f18b0cf15e8f96750585)))
(ke 4 6 0x2be5acbf4fc2d54159c5042fcb547c694c5))))
(br 98
(br 95
(ke 3 4 0x18657ca94e457d2f)
(br 105
(ke 5 9 0x668cd8ad564b495b1573351b1e622609f44cc15ad4705589f3042f5310a98c14856950c56539)
(br 156
(ke 1 0 0x15f)
(br 100
(ke 5 7 0x50ca193154cadb8a38a9f8adb3a15a15aa38b98ad55ccf)
(ke 5 9 0x2f5137153127e50ccb19908538ab899a0cd7144bc9f996af8a182c99a4cd9d)))))
(br 90
(br 156
(ke 5 7 0x5f95f183204c88af9525fab60c12f5590a099e4fd67)
(br 226
(br 173
(ke 4 7 0x54c7395a38c242608bf5ac658a998946c51d57)
(br 175
(ke 5 10 0x30a4bc1962a4a110a8d8c6ad68999ea0957169182a393f)
(br 161
(ke 5 8 0x2a656873ae62e65e842ae231ccd1a632c2a69095a2427182f5692e615a5cc698e354d311ec39d3f)
(br 159
(ke 3 3 0x11f1c625e658bf)
(br 160
(ke 4 7 0x634b48c314626266a3619eb5833d1f26238d47)
(ke 5 8 0x5cd8930646cab9e230ab4a262e2c88b9a5e98834c718c15a444ccf12f4c547))))))
(br 196
(br 194
(ke 4 6 0x2d64cc979412be2be9f95b)
(br 96
(ke 3 3 0xb38bd17e0e750d21)
(br 202
(ke 5 9 0xa397e4bd7316761dd51436b425e2fc4bca199a6b4815a4b89210972b64fca9)
(ke 5 8 0x3926845c53114154ca18b96b44bd535a459c668bf4fc58c284d6ad2a387c56955c55d21))))
(br 96
(br 194
(ke 3 3 0x23654cbf92f)
(ke 5 8 0xa71365e95b1c6a38b596725e2fcafa7e30e2f44bcb8ae6a1838c5ccd30e308f2ace750d21))
(ke 3 2 0xa0aa6504cf)))))
(br 202
(br 66
(br 180
(ke 5 6 0xf13342b4cb0d3204cd2845f8ce99a484569ad50cc912117350cc1)
(br 120
(ke 4 5 0xa995956cbf4c5572661229f939)
(ke 5 7 0x55c38cc11431362b4c915712130455ccea6699aae2a4c1325731392fc5ccd3)))
(ke 0 0 0x0))
(ke 5 6 0xc890a4cc3c56b25e22657c5a444caf90ac4a8207899625e5f90a21c7386597eb48a33053f)))))))
(br 114
(br 178
(br 160
(br 102
(ke 5 6 0x12ab3b2212a6a966a18255754c46b44aac22864c42e85984699eb082ae59a861724fd61355cd)
(br 94
(br 95
(ke 5 6 0x1aa6145accf27e54ac22c233d616144fcc2ad62cd6716b0b75d531)
(br 77
(ke 2 1 0x4c4b1)
(br 32
(ke 5 8 0x598cb0b733d2f58432c59a8612e122276b0b6ab38baa6216205d31a2dd614bd85)
(ke 4 3 0x7d96e32ccb32d850b733d2f))))
(br 194
(ke 3 2 0x2e49933c59d5d)
(br 174
(ke 4 5 0x19eb399f2f655d676a45d531)
(br 198
(ke 5 11 0x4a8c989564429431e65aeee6a860658d79565ecbe96b32ccf1f52f0a92fc4fc9558419e978bf16225531)
(ke 4 5 0x33d2f17eb08bb85a88d584cf6d567))))))
(br 161
(br 102
(ke 4 6 0xb71aa2cc528bd17334c3c4ab)
(br 94
(ke 5 7 0x26cfb19b0b12264d9ce14e3c4c50f132d2f1315d44bd6717756573)
(br 70
(br 185
(ke 4 5 0x2625b96e4bcfb1a62f6738d745c738d50b34bd8d)
(ke 5 6 0x1764f9aa25e5b9f631e1a2cd8b719d564e70d30699327386b8fb059b1a739aa1624bd8d39c634fb2dd91))
(ke 4 4 0x384b18b96442dcd139c354344564d539cb5))))
(br 156
(br 174
(ke 4 5 0x5ac7395f33cd295b5ec5ed7d0bc9a657d57)
(br 94
(br 120
(ke 4 5 0x19d59cbf0bf39aad8ceae60bf56585)
(ke 5 6 0xe70b39362fd6157cb505f82d55363dcd5cc39c67ac22c25f96755d7d))
(ke 5 7 0x1792ceab855d6733c18b34c73aaeb09850afb3e2fd7b44cb3afaab85cd9f2faac85f95956d9d)))
(br 157
(br 173
(ke 3 2 0x7dad6c395f)
(br 106
(ke 4 4 0x38c564fb57cb538c5985b95d3ed67)
(ke 5 9 0xbf2fa39c7d87d85fabe46d67033aab99e2aebe99e38cf105e97eaface0b3584afafe3ecb7)))
(br 151
(ke 5 11 0xc896705e9f6b08628cb17a3543ece716eb08cd4fd732fa0cb59d5f0c6aceac957)
(br 171
(ke 1 0 0xb7)
(br 159
(br 106
(ke 5 5 0x644558b0abe17f56ce716715956c1fccd3c456c2fd6115f59cb5)
(ke 5 5 0x7387895f32c57c3ec7897a15b2fcce8bd56cf133d1b))
(ke 4 4 0x17a78ae631ac88254f12d51b))))))))
(br 171
(br 160
(br 152
(ke 5 5 0x183196b39732dc8538ac6b16c597acc8c5b2a56b323345c8cc95a2f575)
(br 103
(ke 5 11 0x1391329d8cb19762c6f57b5f45ed6b0ad63cd0862cbf47c2f45f84389d97d2fcad0e133561)
(ke 5 7 0x2ea32da12ea342669660bd966bb97eb085acc1966b9967)))
(br 175
(ke 1 0 0x177)
(br 155
(ke 3 2 0x56cb35f42dd31)
(br 115
(ke 3 3 0xbe93b3360cf51d5b)
(ke 5 8 0x15b19e46862d770ad5ad3931667867ab62b619f584166568daa72b399e9dafa19a32d31)))))
(br 189
(br 152
(ke 4 4 0x186684bf33c7d8b38b3ad63eccb)
(br 160
(br 103
(ke 5 7 0x19a16b47c56a7657cbab165cc32c30a9d96e6846156b59cbf)
(ke 5 6 0x1625ccab334614d52dd670c2ace618b09ce16e161254c2967354bf))
(ke 5 7 0x2b639d5b69439d3b15b0d539d470b74dc1ce51cb30b74dd7d13b13b08d4e45cd7d39ccf)))
(br 198
(br 160
(ke 5 7 0xc1b0a335a12fcd099e60c2f5855842fd370c18cb2b531)
(ke 5 6 0x2ce4ecb087393b694988ac89d9535853717716133d7d))
(br 207
(br 72
(br 106
(ke 5 6 0x2b6a385f96b4fc2dd376844a9a562cbf2d630a59d8950451d7f)
(ke 4 5 0xad93117d2fd3b26ebb93f09732c32ccf50561))
(br 106
(br 173
(ke 2 1 0x1a55d547)
(ke 5 8 0x5ba72b98bbaea27ebf8af862d3f4dcb5947276d289f9772ce376c59612dcd39755cc2fccf0cf5ad41))
(br 156
(br 173
(ke 3 3 0x61a8e5acfb)
(ke 5 7 0x39c59c588bf17339d3f0bf2ce2765fc50553614a097d6ac5cd9b276bb92e2be1670bf62cad504cf))
(ke 5 6 0x27e9bac21862ea6793f19e2765fac25b8658cf5ad41))))
(br 106
(ke 5 6 0xa097760c5fac216b16b32d4159c6845ada556c2ce2fd6116e56537)
(br 141
(ke 5 10 0xbe89f30c5ba8e28e33c989a62acb995f1615044fcbf)
(ke 4 5 0x18633d412fa59d3b26e678e112a342614cb50561))))))))
(br 160
(br 179
(br 121
(ke 4 8 0xd716b1769f84b996146bd96f2ca4fcc912e598cf)
(br 123
(ke 5 8 0x31e684ba95f6145cd7718517e9d96b67c25c5aca333c2dc684cf1855ad7b0c909568569)
(br 181
(ke 2 2 0x1572cccf)
(br 125
(ke 3 4 0x2eec596e5d45d55f)
(br 113
(ke 5 8 0x16ee184ecaf3869d8e1b1e5189d98b5a5610648b72fd7b067af6ba833da11a12dd57)
(ke 5 5 0x1ae1ae15a6592e166698598b18b325cb4b3a1a6c29752b4b7))))))
(br 155
(br 89
(ke 4 7 0x1572f6ba862cb719d5d57b15762ce763c9d8f3)
(br 159
(ke 5 7 0x2e6a9b765db3ab999d5ccab67c7d879b361eeb198b)
(br 180
(ke 4 8 0x3dc718da16e38da117e1ee579570e762c5bcf3)
(ke 5 7 0x66cc59a10b71e6b98898cd18b39c2dcfb225750af0af5d4e30972fd77))))
(br 143
(ke 5 6 0x2a62f65d56130a30abaad62a64baee0ab54cb9866ad6196a9ac260c5cd6b2dd3f)
(br 176
(br 125
(br 186
(ke 2 1 0x6397b)
(ke 5 7 0x1693dc5acbf1b45a58b16b2dec2868c3696b3dd3f1ee448971664fc16eb58b19ce60cbf18338da1))
(br 113
(br 159
(ke 4 4 0xce946649563799a2fdbb)
(ke 5 8 0x2fcbd98b23d690abaea4b8b313b2bc44c5ed7517517563d8b33c5a423c5f9761666685599e2bdaf))
(br 107
(ke 5 8 0x17363d9f6a42ccb762ce71923164b8649960cd2fd6b)
(br 95
(ke 4 6 0x9d2dc8962c478479ee3066d4b3)
(br 137
(ke 4 5 0xe10e12d669966c7815a599c267862cb318b33ce7)
(ke 5 6 0x5b8c963cb58cd674675751a15d473ae660cb3032ccd2cd8b))))))
(ke 5 8 0x5d4b58ab82dd575dc5a56b5cd735b5751ae2bece8afb0a1562be718e762c352335731ae2fd6b33c5d4b3)))))
(br 155
(br 100
(br 121
(ke 4 6 0x599825a4d70d74fc1fc9716f31c35cf7)
(ke 5 7 0x3f97b1ae4fc5d55f13b2fc5658b2b6ab8abaf617e24259ac216656d7539c2a6b08bfa7e5d4f7))
(br 180
(br 121
(ke 5 5 0xd09531bb33aabb16c78bf862b76ac8b78598c563d3b)
(br 171
(ke 5 6 0x2be2be56ce30aca767398f2cc931827387396e2fd8b)
(br 196
(ke 4 6 0x31e2bd3b2dcd095b0d09aea998b)
(br 206
(ke 4 5 0xb7a76c798f4ecbdaee6845657f)
(ke 5 8 0x31e13b5dcb70c554c54da11595fd5318a4ec2bcb71536845dd7f2b2dd89d98f0c554cd097f1b5565a7)))))
(br 210
(br 157
(ke 3 3 0xbd9850b75dd61)
(ke 5 10 0xba8738baab23769c8f3565a10afa7e1392ad772dd730799892fec6ac61cec597b0930e75dd5b))
(br 230
(br 70
(br 172
(ke 3 4 0x5fcc09571732aed099d)
(br 234
(ke 5 7 0x9cb1e5ddbb5cd8f5845dc17ebbb42c48b8838cbf5dc799262e6182c0aae0c5aa6d093f0fb5dcb7)
(ke 3 4 0x584c08b0b4216ebf957)))
(br 171
(ke 1 0 0x1a1)
(br 173
(ke 2 2 0x33e5d493)
(br 159
(ke 3 4 0x1735ccbfb8acf891)
(ke 5 9 0x2fe5d47087d99d38c5fcba879aea585531c634e9d8b761454cbbb424b8bf8bbae64ecb3)))))
(ke 0 0 0x0)))))
(br 159
(br 125
(br 179
(ke 2 1 0x13b3dd6b)
(ke 5 7 0x56cbf96b67cb486cc2ad7738c9d96b13b5a5695dcc91469db1618b4ed6b071aee5ad733dd61))
(br 115
(ke 4 4 0x35d7f38d691693258316933eb98fac58bf3dd61)
(br 175
(ke 1 0 0xc9)
(br 100
(br 123
(ke 5 8 0x3425bad60cb62d8b17662ccb2dc16ec59c6b985cc5cd77276c597e2d66bac216e5a567)
(ke 4 4 0x32cb2ae66bace5fd692fccb5cd610b759ce3))
(ke 4 4 0xada762dce359d8b5dd610ddb1635d6b)))))
(br 156
(br 175
(ke 0 0 0x0)
(br 125
(ke 5 8 0x61cb996613b66cc189d51da51a5684b5ab61a13045ac735a156c8d)
(ke 5 7 0x18f2aed78b19735b42ecd7ac2694bfb3e34a6bb3e5197b0bf5cd5b06791f55c6947392231cd3)))
(br 169
(ke 4 5 0x5843255b0b7192b095f38d3b)
(br 163
(br 173
(br 125
(ke 5 6 0x23ca323cd3aea34ab5b3e47c59b9a5a4a318a38da50c90a3695751a931d7f)
(ke 5 5 0xb334c7085d4a31a55fcd7b4abfa26de99f17f6bd835a4e7))
(br 176
(ke 5 7 0x67cd31c61665a46b9ce3425a45a427dad13eb4946c1860d695a4c797f28c18368569304f70c75d4fb)
(ke 5 7 0x57ce70e7336b49a51c6608b30f75fd83336b49f63256d)))
(br 125
(ke 5 6 0x18b6945689762c36982b49ee4f86d18a63c56da528d61)
(br 180
(br 176
(ke 5 10 0xe2b3eb58b73dc64b165f8b32b60c59a65b85b97e324e3)
(ke 4 5 0x2ce698e72cc2bc6495738c15f38d6715b62cbf))
(ke 2 1 0x38d5f))))))))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube2_ : ClosedState 279 (0x3024000d00000000000000000000000000000000, 0x5a003200000000000000000000000000000000) :=
(br 123
(br 112
(br 102
(ke 3 3 0x16e36cc6aba584ab)
(br 92
(ke 5 8 0x6d9569f89f13f2dc5784697eae8468bc95d2a4518ad6345757d)
(ke 5 8 0xda575a523ca31732bc5758d58409f27e369465598a1522ba5e4a318d2b213f634beaba5585197d584bf)))
(br 109
(br 176
(ke 5 9 0x13504f93a5c85a4ab6cc9d34a5f4ae98a3345cc628bd09f334ef)
(br 92
(ke 5 7 0x173334be98d05b3149f15a09917a62aee5cceb2d255c3147f235a516319956c67d5d15d4fd89)
(ke 5 6 0x628cd176559363355d17755d8b0c38c157414abb96555d7d)))
(br 108
(ke 5 7 0xbf316564cd18b2f44fcc5aba5b98b2b65b8cb0b728c9d0af3c41bc16ec68b18b72f42dd5d69561)
(ke 5 5 0x2eeb096e18a18ab097a2e42e58f0bd0b93157d32ceb))))
(br 120
(br 108
(ke 5 8 0x5ec30e4fda1574176658b1986af861c1f4a332e4f893186d0aba294c5)
(br 102
(ke 5 6 0x1a1315951636b4afb2e5ec58d5f1573bd792d22f63bd5d)
(br 101
(br 177
(ke 2 1 0x778ed)
(br 195
(ke 3 5 0xb327c2cd5f2ec518af)
(ke 5 8 0x3264f8c31462bc2f6408ed2ec5c8b517b59c11a5798aae8c9aa618aad84f8af55ceb)))
(ke 5 9 0xc4a6a59ae69ab0e2055d2b61672fc2cd7f3ac5753f0bb8409736845ecc3afa60d5d2bc2ed57))))
(br 117
(br 169
(br 177
(ke 5 6 0xd58c51c219630cef3060936bc5189765c60c6acc1b123bcbf)
(br 96
(ke 5 5 0xa965c36c5f8cb3bd613157d2e6356b385dd935e535)
(br 69
(ke 5 5 0x3fdab2ae15727d9732e658e115b2fd792fa29c6acbf3158f)
(br 60
(ke 5 5 0x63c7798a478db09f30ce10c50fe3b4cb0b32e625ccd)
(ke 5 7 0x36c314cb19a2fe778ed1662543f97e5cce109513e3bd97)))))
(br 127
(br 102
(ke 4 5 0x2f6c197b5645ecc1aba58c3855b)
(br 96
(ke 3 2 0x3069a96359ccb)
(br 109
(ke 4 5 0x2fc518a92fc56ac6152598c48574a958cbd)
(ke 5 7 0x59cad04fab6306172b1ace2bab3b065fc2ceb1ab65f9c216758cbd))))
(br 176
(br 92
(br 154
(ke 3 3 0x1f4c1234768bd)
(br 112
(ke 3 4 0x2d442b1a34aae8ed)
(br 91
(ke 5 6 0x3c88108108114d7b2047688d13f2f4adb4a2fe69585)
(ke 4 7 0x4f99a2cc409da1b66697d17d2545e839caf574c5))))
(br 71
(br 112
(ke 5 10 0x19b30dab0cdaeeae8379dad585a9635f4c50c5234186ae84291a5f82cd9b33456cab8d5aee58ca3)
(ke 4 7 0x1e4e730276ab26d98226a528b51b21633bccd))
(br 64
(ke 5 8 0x779963645a8c51c217e2c67086c8e11ce5793f5740da6285f9c27689f89f076af65f8ae98a3bccd)
(br 159
(ke 4 5 0xb99a5664ae98a1b32cccd)
(ke 5 6 0x18a7783c8ae9c23b43847799acc85f89a8b759d771a4bf2ca39cc509f2ccc1)))))
(br 92
(br 211
(br 173
(ke 5 7 0xc366c22cbf1995ccb18b9b1e3369f82fec68bf5e467d5d15d4fda5)
(ke 5 5 0xb3b0a66afa3357f5645fb56cface58d5d059d855753f))
(br 204
(br 102
(ke 3 3 0x798db13f2dc5ec9f)
(br 174
(ke 4 6 0x15b36c7f2341b64690a1f4e10af27e5ccc5)
(ke 5 7 0x31acbafa61557157594635670b9aca1c308d5cd8d0c115276af2ad85fc2fd673b559)))
(ke 4 6 0x1b3186d5aae2aeb184a84a952ae8c1)))
(ke 4 4 0x5dd632b2b398a163315576acbb9630bf55ce1)))))
(br 169
(ke 4 6 0x12e4fb2e618aeabe1c25f8db0c339d57)
(br 176
(br 177
(ke 1 0 0xe1)
(br 159
(ke 4 5 0x13a5983f9e6ca98d2f6629726b46698d57c28ce1)
(ke 5 6 0x1c21a1574e718639cc50f957c6ace155c15d2bd7b15757cbb)))
(ke 5 8 0x59c57cb30e72ed3f0db58c55c24ccbabe65c6f27457aae61863d593cd8b))))))

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H2_R1.H3 := by
  intro c hex hav
  obtain ⟨s, hm, hr, hb⟩ := hex
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact cube0_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube1_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube2_ c (not_goal hav) (factMask hr) (factMask hb)
