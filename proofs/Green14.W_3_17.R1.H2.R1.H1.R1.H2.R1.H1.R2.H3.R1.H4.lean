import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H3_R1_H4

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
private theorem cube0_ : ClosedState 279 (0x10000000102c000500000000000000000000000000000000, 0x41552000052003a00000000000000000000000000000000) :=
(br 171
(br 175
(ke 5 6 0x4e97ace8769ce34d9d6bc6bd7d0be98634c18eb9b5e678be9863045d9ce33d77)
(br 157
(br 117
(ke 5 6 0xa7645a534c9f0b91e2618c6afa665a5182326be9af5dc2fca18c309f34ce7)
(ke 5 7 0xbe9853c46197d17d2ec5f4609a67382c6bb99a33a3b42757d304ef0588c32fa608d917d39cfb))
(br 181
(br 115
(br 105
(ke 4 5 0x5cb7a68423d7d33cc295b)
(br 96
(ke 4 5 0x3157d6f47a8b91a11995f4ed)
(ke 5 7 0xc52746397e63c2ec694bf19567d5b0588665732ec5a916678de8c9afa33caf)))
(br 187
(ke 4 4 0x77877ae687afa5199e17d3bcc3)
(ke 5 8 0xcf0fb22e32a2fa8799e58833dbd3bc3ec3c43345098e305bd3bccf0334d93ec77b0a56cc3)))
(br 199
(ke 2 2 0x146bb8c3)
(ke 5 7 0x34dbf0f131a31cc307899e18e60863b267387797328cb199e1de33cbb17d30c0bb5f4c339d77)))))
(br 173
(br 157
(br 127
(br 102
(ke 5 6 0x17e17e176c69c212675b3ec2b2658c3ad95193336c69961d62c4b3)
(ke 5 9 0x6346346d166788a91763262cc66d211ce608cd8c99ce5a99635ec99ce2a4cd8b5045b062ccbf17a304eb))
(br 123
(ke 5 6 0xa30a332d9f0e11a531a5c8699e25f98d384385730a31d66983858d09f3accd1ad3656f)
(br 115
(br 134
(ke 4 5 0xb91964fb1abf9d62d43ac5a9a61a661cd9)
(ke 5 7 0xc11a6d68bf8d91a6c69720facc9662fc35a6648132c3324597f30c2fecc98d34cf1))
(br 79
(ke 5 5 0x3365ccb999a5cb4a304cf996cda1a21a698d0b3e624d3926294f1)
(ke 5 5 0xb78c15cc4397f34c2e6b79af66430c699da2dc619723c4bf)))))
(br 154
(br 127
(ke 5 10 0x19d0c13d4708608bd2be678326cdace3326357718935a64cc71ad6647b9061d64c9a16bcc386098757ccb)
(br 123
(ke 4 5 0x6356f1770e12ad9d1ce698cb19e3650d)
(br 105
(ke 4 6 0xc9b4e326bf8af8d5b4ec68bfb327396b)
(ke 5 6 0x1825b98317327c31cc38365ab4342fc60baa67467d7331d9939c33e5dcc11ce1d61773acc1664cf))))
(br 181
(br 185
(ke 5 8 0x116304cf087b320f16f5956659f182738af9a618d2fcf7)
(br 192
(br 214
(ke 5 8 0x6386099e19943c639c2384c72e59916a332609ce1ce7b8869b21ee19ecd95f17f39cd3)
(ke 5 6 0x66c6f473b2a869954347b9bf6f4cc9ce1d9434ed69438a739e90d366d8d))
(ke 3 3 0x31cff19e37a634e7)))
(br 127
(br 115
(ke 3 4 0x35661ccb0ce982618c7)
(ke 5 8 0x18213a2f4c76b58d6ac304c321a634b9604cb3a460c788c132cc08c730ced0cf3d433c638b30b332ce1))
(br 141
(ke 0 0 0x0)
(br 105
(ke 4 5 0xc08c0b5a4357f39c66d6f0ed10d2dd8d)
(ke 5 9 0x18132a86926748e109bb3a6b4d09da659e221a5a8499b2305ab30e73831a788c139ccf)))))))
(br 161
(ke 5 6 0x33d95193624b58c9afa5fcb71963bc3bcb997d33c0cd2ad9d3fd77)
(br 181
(ke 3 2 0x9d9ded695f)
(br 177
(br 187
(ke 4 5 0x19a3bc76baa32a694529fe678ff3b59d31c674d9)
(ke 5 5 0xce8674ff29466b5e326768cd3267fb3a678679830b7364334f533c6751731dbd))
(br 187
(ke 4 5 0xceb3a634cb3fc67c635ab30e738d299d0e7634f3)
(ke 5 6 0x32a61c6688d9876b4d90c719a698675ab2361ab3cc73b1a34ccf)))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube1_ : ClosedState 279 (0x102c000500000000000000000000000000000000, 0x141550000052003a00000000000000000000000000000000) :=
(br 160
(br 169
(br 183
(br 94
(ke 2 2 0x1d6c796b)
(br 120
(ke 4 5 0x5999a6586596763c63c52ae635a334f5)
(ke 5 10 0x6b4c685d8d33846f4f51d65689d1952d61fe3d4b30ef1d6c799a3a5cd0d31d636499)))
(br 179
(ke 5 6 0x34cc39e637a334ff65c19acbb32879e27fb662f4eb09d0cf2f59d0bd3ccd31d63fcbb8f3335ab)
(br 187
(ke 4 7 0x332568b599a1ce4e8b9a36c69831350cf295ab)
(br 185
(ke 5 5 0x19d0cd66473d83366cfb3a73b626a58f634598a567c39cbf0a13bdab)
(ke 4 7 0x19639c678e964c285bd3321b2c5b2e31a61d8f)))))
(br 179
(ke 4 4 0x19a75b5a799ea62cbd61d8b6cccd6f434d8f)
(br 197
(ke 2 2 0x2acc79ab)
(br 189
(ke 2 2 0x372b58e9)
(ke 5 8 0x69cd58f531e6696f0e72b46acbd704306c98669bd5bc6e46596f1b339cc7b1a508b787396f274e9)))))
(br 190
(br 169
(br 198
(br 117
(br 141
(ke 4 7 0x59c27c8696a28412a5298a6786798e2fd73)
(br 105
(ke 5 6 0x5c8c50950d25686792226470ace19e549da15a3b56f)
(br 213
(ke 5 5 0x1573846586f48b33d7318a6bc8b1d10c53b4cb1b138567)
(ke 5 7 0x738c796732c59ccbaae19614a678659ceb9865d6f32214a32c4ab5e50cad5cc5cced15759d99))))
(br 124
(ke 4 6 0xe70931ceaf9732ae48869274d3)
(br 105
(ke 4 6 0x24ca91cedeae6366254244349daab99e0e733c97)
(br 103
(br 141
(ke 1 0 0x173)
(ke 5 7 0x1e2284769763c4798b9b3245811678b32738788b98aba1e2e67391606d22c778e12ec3b4314e731dbd))
(br 187
(ke 5 10 0x7999965c664bb0bb6acc39ce18e77825cc53b439c639d20c76644d49d30e46ccb06596639ce1)
(ke 3 2 0x16646c6f56f))))))
(br 78
(br 115
(br 193
(ke 1 0 0x15f)
(br 153
(ke 3 2 0x7cb22bb96b)
(br 93
(ke 4 3 0x33277aae5dd571af57dab)
(ke 5 8 0x1bd5cc32d9d5cdab67cc987caae07f5dc6990f18e0ceb2e4c982cc8c29930d33e5b5))))
(br 105
(br 89
(ke 0 0 0x0)
(br 96
(ke 4 7 0x618d2ab8cb3bccc8d189b18ed48b9)
(ke 5 7 0x1f21de43dab0cb1227c8b92f56f0b9062aae7cb322ae0bd3bcf92243e593)))
(br 99
(ke 3 3 0xc13b4778e9)
(ke 5 8 0x2e67896630c5d8f903ccb33fc5d866490982769961e225c7c8558cb304ef0bf1571462d4cb0cb2ece9))))
(br 90
(br 112
(ke 5 9 0x14e758b30eb2ec67831ceb46c2ec459ce61cb1824cf91352b4d3)
(br 92
(ke 0 0 0x0)
(br 212
(br 115
(ke 3 3 0x7359d5cdab)
(ke 5 7 0x5dccb33cef1e6c28f90cb3ac2c6659736e4356b98c2ade58d9d18716307d5bcef1d23acbd))
(ke 5 7 0x33a6987cb1233a5e8658cf2940f31d65e9a61d63cc7399e5e8f11e639c264c1166759960a91b4e9295d1))))
(br 222
(br 94
(br 96
(ke 4 6 0x33ceb0ef34c34c77b5235469055daf294e7)
(br 54
(ke 5 6 0x2ee3bc878c708b39c16722ccb08b2ae5bc7d3ac31c142459d6624a5)
(ke 5 7 0x33c62cc70cb8c522c65c693ac7c9a61e634d8b18a679da0679a63ac693bca9)))
(br 80
(br 117
(br 183
(ke 3 2 0x678da708c1)
(ke 5 7 0xe1133356658645ab1ab62ccbaae708c50e7304ab9ab18a369ab06d30465cf133c2fc664cf60d73))
(ke 5 11 0x242458da28c2c4cb15a0da629e214a3c4c706d0d23fc7c8ef304242788c13542cc2cc1b4cf31ce1))
(br 115
(br 181
(ke 4 5 0x6791619e69b2e67cc397618a608b3)
(ke 5 8 0xc287799e43c8b1e234c18a79862b321d6abb2e19632ea198260d73))
(br 157
(ke 5 5 0x18a569e21d6609de77b2eab8eb5bcd31fe788c11de6a82cc538f2628a93ace1)
(br 101
(br 117
(br 183
(ke 5 7 0x50c79a8659d8f0a531415a788629c2438528c52cc294c1)
(ke 4 6 0x19718eab9ab332b385f82b4f127c778cb8c533d73))
(ke 5 9 0x17619e2ccf10f13041f4d53fc9716619e628d314a2a4294c73cc31c699c20fa58c608c50c150cef))
(br 171
(br 117
(ke 5 7 0xb798ecb9a654854854b16314e1045879314a510d30a1c2cc97209333cc1)
(ke 4 5 0x458ed0bb3bc639f22a4768c10cf384d3))
(ke 4 5 0x1d6cb8cb8eb65ccf1decc9ab)))))))
(br 246
(br 54
(br 117
(br 183
(ke 4 6 0x2867087098acc9a90e146c31cc1)
(ke 5 10 0x65d1b065ace6a470b5630aab865819ed78c550c7496735ecb873b06e88d59b918e60ce15cd99))
(ke 5 10 0xd51ce58cf16648d99e19e659ce3b4748c51aa5d8b791b31c32c57ce70c7372d4982d78614c73842ecf9))
(ke 5 7 0xc1304c565c32dab2ce5bceb0e70b31f2314eb1990e12a47cb5e3e985))
(ke 0 0 0x0))))))
(br 167
(br 175
(ke 4 5 0x19e1a61a661ce7684605331ce1e639d8d34cf9)
(br 139
(br 177
(ke 1 0 0x183)
(br 179
(ke 3 5 0x3365bcdc867b1a604d3)
(br 181
(ke 5 9 0x1ce3dda115660c698684e76b46059b1aa608c08dd9a539c634605a566c6058933c34cab839c9d604f9)
(ke 3 3 0xcb28d570cf30c68cd3))))
(br 181
(br 115
(ke 5 8 0x32cf70c52bc5e9223c47b8b533c33d850ab868c9d634d33e41567c8604d298634ce930650cc1)
(br 171
(ke 4 6 0xcd96330a304cf0d33e4ef)
(ke 5 8 0x1821de64c7c8f704e8ab3e4659e6c08c686098e778709ee34d8115e11b604698f72f4cf)))
(ke 5 7 0x659e633d67075ace1d62ce679e6c0861aae1eeb18e7))))
(br 171
(br 117
(br 187
(ke 4 4 0xb993b33acc8739864eccb18133cc1)
(ke 5 7 0x78aced799717e67c6749f39cdd9ab13e6989ab3639d3b0c119363ccf))
(br 119
(br 96
(br 103
(ke 4 6 0x368e734ad097a3549119d286618478c5ad660469)
(ke 5 7 0x6a8b793e1aa0a73545d9228b85acd30bb93a5d9ce1aa9dae6c096b684c28b7aee1851a4a18e96f4c3))
(br 124
(ke 4 7 0x1ce45c634d51d23557330a6446858b5acd3)
(ke 5 6 0x65b5633a50d6f176bb86a9a68b98b34c315995ac3666aac65dccf)))
(br 125
(ke 5 10 0x4e85fad6274b715eaf8af91e16a354e13e4d31ce30a638618638b5ae657ce70479862c4d30c7354c1)
(br 135
(br 115
(ke 5 6 0xd332e6789a95f3045cc654deb2eb5835e5dae630d771771976f585)
(br 112
(ke 4 6 0x18f172458b50d52ec354d306d2bccf)
(br 101
(ke 4 6 0x678932be1b35dd6b1772be5acf11a61771a4d5)
(ke 5 8 0xb59464f8d2679a657c6197706094609f162609a6748cc84f98678828c2bcf133cd5))))
(br 115
(br 105
(ke 5 6 0x3a53533cb5823cf957c4b86796b61433cbf85c981322af86796b6f4c1)
(br 93
(ke 5 7 0x1732fecc9ab5dc6785f86f3149d1aa26a5c9822d65cd85)
(br 99
(ke 4 4 0x57daf4cccb85c9d26084799733cc3)
(ke 5 8 0x30a65ca18c893aaf9162f44cc9f29465cb9b02658b90c132a30cf1))))
(ke 5 7 0x6a9c23542a46913e31acd99e07d38435462b1a7c8ed2749127c618d51f23c4c1))))))
(br 179
(ke 5 8 0x3563e4709771a633c312748d51a6d08cf57c1a6af9c26053d)
(br 177
(br 103
(ke 3 3 0x33a6c5171172d543)
(ke 5 9 0xff1aa9da769daee5b8fb0d53fc0c12acd53bc1debb98613b64c7c96b34c2ee5acef32d43))
(ke 5 8 0xcb6b5ad304e39ce17ab984eb3ad083859d06ad9d31ad69ce5cd770609aa3842bccf0d339cf9))))))
(br 181
(br 177
(ke 1 0 0xcf)
(br 179
(ke 4 3 0xdc95b0ff6b47f91b56da5)
(br 173
(ke 5 6 0xa131c5b9b27b8768f733c748d336e5fccf9663126144ddad31c364608d32f4e7)
(ke 4 4 0xd919e639de5e985185304e70cf0cf62cd3))))
(ke 3 2 0x664c331c68d6f))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube2_ : ClosedState 279 (0x2c000500001000000000000000000000000000, 0x1040001052003a00000000000000000000000000000000) :=
(br 172
(br 144
(br 182
(br 165
(br 121
(ke 2 1 0xd2999)
(br 125
(ke 4 4 0xaf9a730cbb8578ccb3a304e7)
(ke 5 10 0xa9aee64cc2b562ac1773146d34a215990ce8ab684c29a62a62f4c139c34c54d9d153304eb)))
(br 161
(ke 5 8 0x738a563d331e63265dc67b362e6bb9a568466c5dda5182d39722e686953)
(br 167
(ke 0 0 0x0)
(br 169
(ke 3 3 0x73a663cd9b)
(br 121
(ke 3 4 0x6945a9f264d6f)
(br 123
(ke 4 3 0x342b9ade2156f17327d93)
(ke 5 6 0xbfaf664ce7186ccb4a57ade7d8b0861ade608609a62de2decd827d6f694eb)))))))
(br 134
(br 125
(br 194
(ke 4 5 0x584b515639c4f96a9b8578b513227d4b)
(br 117
(ke 3 5 0x2fe5bc605954eca194b)
(ke 5 7 0x4dd812f6306a5857b3aa584fa8658d372bd9d19950cc31372ad77039d3b2cd93)))
(br 123
(ke 5 10 0x1ceb596e27c5e93a2ac5ab0a56d3b0c9ace58cb596f33c2decd8b7ae62dec9a8e2f664d4f0cf50c51d77)
(br 117
(br 105
(ke 3 2 0x2964a8e752c9d)
(br 78
(ke 5 11 0x14b29d973022f430cbf0c3264498478b317e7383693e2fe177605851475bcb719b1425cd95)
(ke 4 4 0x73ab66043147924c4c8c325599)))
(br 103
(ke 0 0 0x0)
(br 89
(br 189
(ke 3 4 0xc187928e332a5943)
(ke 5 8 0xb98c0a960a5b02ceaee67c585a13026bd732d65fd9909916a60452c9d61421e27c791bf27593))
(ke 4 5 0x2845a94b2edbd3324d89709730d77))))))
(br 102
(br 117
(ke 4 5 0x2e4ceaee126a985098627c9d)
(br 135
(ke 0 0 0x0)
(br 103
(ke 2 1 0x284af)
(br 121
(ke 5 8 0x19d5bc142638a595f2cc0a624cb327c9d059af65dcc2b4a664b28c2b3a172bba965bcaf)
(ke 4 4 0x2ca15e50d7711e9b85795631cc3)))))
(br 94
(br 206
(br 165
(ke 5 7 0x598d339c608609773ec26e609d617739c6786a9e657963)
(br 161
(ke 2 2 0x2eeab963)
(br 155
(br 177
(ke 2 1 0xfb5acf7)
(ke 5 10 0x2acc79832ee619821824f9f611233c598c1326738f307393a758302b59ce3027996f09b33cf7))
(ke 4 5 0x75aa63ccb78bf166b79ee3ad47))))
(br 222
(br 178
(ke 4 6 0x2aea39a60fa7b8d098228ec989daf61373dd63)
(br 192
(ke 4 5 0x799ee2553716315e6389d)
(ke 5 7 0x73aae58c79aa60b35ecb195727413a5298e2f21564f8bf3dc60b260952bc608b95eda5)))
(br 173
(ke 4 4 0x585a5604f7060561694eb)
(ke 5 8 0xf70a1b5e5ccf73e4528b09d64e84c8851610ab5bcf70af25460b4a1a1214604558da30565))))
(br 117
(ke 5 6 0x13e0c5181285475bc2eec09bf5dc79ade17e126c0861ade50a6e0bb986538314e72854b)
(br 135
(ke 2 1 0x14b2bcb3)
(br 121
(ke 5 7 0x142d78af4cc5bafe664c98a14dc5dc2bcbb9aa30a224a152c147284f91af2cc30c4cca14dd6f)
(br 105
(ke 3 2 0x39cf751c6154b)
(ke 5 9 0xb7966a38cf8a595ea58a10933557f1812ace70999ce1cea397e2662a64a87ca6e26e59986186638cb)))))))))
(br 210
(br 142
(br 123
(br 94
(br 155
(ke 5 6 0x19e598ab5bc738b7ad630a16667ac61ce1562ccadad608f10a5989b33d81)
(br 192
(ke 4 4 0x10a9e87d19d2cd3d5bc33d4b)
(br 183
(ke 4 7 0x28e6289a23dc31415e45dca3b3a1e6cb96b)
(ke 5 6 0x4794b39cb59660cf52c519aa0bf17b53cd52ac5ac2d69eac630a31ebb97352d1b))))
(br 124
(br 155
(ke 5 6 0x738ab04d9565f85cce727c02d1f4b307d10a5a88511e2ac2d284cf)
(br 163
(ke 4 4 0x4eb0264c2cd7b28c5b8629a647ae65b9772cd6f)
(ke 5 7 0x10a11e304a10ab2cc850b71564eade18a08f2ac23cb333d4b)))
(br 64
(br 183
(ke 2 1 0x5dd9d)
(br 85
(ke 4 4 0x6656b58cbf0b197ebb94f)
(ke 5 9 0x17b322bd9731d635e59c5cc7f5dd9917b5e439c3557714b3ad9d02dc9d172d98d50b71aaceb0a33e53d5b)))
(br 79
(br 54
(ke 4 5 0x2eee091eb9966cc9790c11aabd96f)
(ke 5 7 0x6a8b919ac89a113a59b0a3acad8c0997185705771472cca596f2cecc93730445))
(br 89
(br 183
(ke 3 2 0x30233c4dd6b)
(ke 5 9 0x9b83cc9d07393a9b8ab172c281b4428892ac3a893274214369325f84dc739262dd8f06d33d99))
(ke 3 3 0x1852ac658bf6646d))))))
(br 121
(br 85
(ke 5 8 0x1930c56659d5dc46c3149e93a7c8d35bc2665bd771f25794f)
(br 206
(br 165
(ke 4 5 0x19330a5dc2bc46d736bcc795f)
(ke 5 8 0x5ea6e2ee3e4a118a2045ea6eb786786ab1e04f98a335375bd991816142d49b8af2d64cd93))
(br 63
(br 183
(ke 5 10 0x1f25b8b314e33d1b0cd137315990c7a6e14e32259b324e8af0b31a23567c84eb329e94f)
(ke 5 7 0x27a53c6154b46c166bd98e14b63cd7b322969b9975dc6455f2f231eb58d396b4f581))
(br 217
(br 103
(ke 3 4 0x2369bb0259cbb979)
(ke 5 7 0x5b8af6acd08c7b3215e27d932cc3062f6539ab2cd850a73ac31e2dc2dcbcb0257c6049f4dcf9))
(ke 5 7 0x2f58f5bcaf0a715e8d8738b795e29c9d1663e57b17b61463d6b07cada6656f1855e5c9)))))
(br 117
(br 155
(ke 5 6 0xb78c7b1e66d6f3025b8ccaee5f98f2e6738214c111b2f4cf)
(ke 5 7 0x31e1831bcc30c093e2fd4706d1476045e99e09d3e4a09912f26758151c332a390228e27a8d8d32f56f))
(br 124
(br 103
(ke 3 4 0x851ce23cb7937)
(ke 5 10 0x28e8d855a962960730fe4e9cf2eec094b2cc2965995e1832bcab18f10a2b65b99326d3739c4f56f))
(br 115
(br 204
(br 103
(ke 2 1 0x244d5)
(br 199
(ke 4 7 0x17223ca5ae65dc3057b35432247ad6598c3)
(ke 5 6 0x42a6e5986a95e225771570ab5ac57982df8608891732fc6acbd9732cdaf)))
(br 155
(ke 5 6 0xc28c798909d6154b0c116b0c8aee57966c986093a4e9825e8d156cc53445e83695b274b30a161581)
(br 211
(br 85
(ke 3 2 0x5fb26a7881)
(ke 5 7 0x1812f25ecc294b2ccc28b99a617334c9b3545e4c28b31825c8c28348a198256cb30b326c2be53cc730c9d))
(br 218
(ke 5 7 0x57b82bb9910cb97ab98c8af62f65dcbc98e13a13a60823d4b35585)
(ke 4 5 0x16b5b58f31260c2cca1af60be65d73)))))
(ke 3 3 0x2de3698209330585))))))
(br 158
(br 94
(br 183
(br 117
(ke 5 7 0x4e9e6d58f71a60da4e91b20c20c9560460cbb0b914ecb933)
(br 125
(ke 5 7 0x47993224a73042259d0c125463cab5dc3dc5dcc1079aee578ce9c32d6c9858d7730cb316308f2bcf9)
(br 121
(ke 5 6 0x19d1d28d8f733abb95e5985984bb02bb95ed796b3265791b1a66782745594e13a2bc8f0af2ccf9)
(ke 5 10 0x16615e23c3db2656c675770bf5acb30c12b6698578b906d2ccab3dc878e9))))
(br 141
(br 117
(ke 3 3 0x17e1b4bf17733d81)
(br 103
(ke 2 1 0xf3604f7)
(ke 5 8 0xc29f66193e23c27c8909b3dc79aee64c614bbb0a5dc798c29eec087bac664cb307b97e27d5b)))
(br 155
(br 177
(ke 3 3 0x302614bb90f)
(ke 5 8 0x2e60f759cb59ee35673ab61ee1eeb5b0a11e7d8e71d660aee1f63057719e614e71ee57b021d63dd93))
(br 176
(br 192
(ke 5 8 0x1822ac6d1867d98233c738f35dc1b459cc13ac2cd5b)
(ke 5 7 0x6acc9966326b38c99f6bd82cc7daf6c785dd930b70b75dc618cf63d63))
(ke 5 5 0x9b304798c28852e4614639812743dc1f639cc131db5)))))
(br 62
(br 74
(br 103
(ke 3 5 0xd3604579e63e434ce7)
(br 121
(ke 5 7 0x4dcb08b3161324645d52f65989f1f2bb813ecc9663e593)
(ke 5 6 0x2c21661b59939c2cc619f218ecca365bd772cc27c619373e4fb)))
(br 204
(br 173
(ke 3 3 0x738b743c6dccf)
(br 206
(ke 5 6 0x1124087989b9ce598f91e3205770b316e7c8c35bc204cf)
(br 228
(ke 4 4 0x5b4c48e72cc67ae61e63e57b)
(ke 5 8 0x9f0bb16630c6d0a1166324f90f933c3ed812cc5d85c9ce0af29c599f2166c98408f933db3))))
(br 224
(br 183
(ke 5 9 0x20413a6495e15f29cb73cc2dcd33e434c3e4fb1ee13e2047c9e65982bd5f33c3e55b)
(ke 4 6 0xefaee5988d99e16633c8117b302ad8f9))
(br 124
(br 78
(ke 5 9 0x16f34c0b5b3ab79e62de7b96e14e5accb88f16679ade16f3cd6130c2cce7)
(ke 4 5 0x33a3eca710a698f35845085187396e30d37))
(ke 0 0 0x0)))))
(br 78
(br 117
(br 115
(ke 4 4 0x5f9814dd770955ec2cd61)
(br 91
(ke 4 4 0x1f2b78ae3e4adade99881)
(br 97
(ke 5 6 0x1f2b791e16f23c9f09f14ecb8228598bf1b58102fd3323c5f87b1b46907b11495)
(ke 5 9 0x1f20e92fc538b999f17ec0bc6598b51b423c1e447ade65cc09064cc9f))))
(br 121
(br 124
(ke 5 5 0x30cbd8af0af23cb70950a123cc35bc58457c70cc35bcb3)
(ke 5 7 0xceb82b7839e36baac08d598f0e933ab7b3263c578b5966c08d7af657d850b918e18f5dc264b32bd93))
(br 123
(br 92
(ke 1 0 0x185)
(ke 5 8 0x1123e4264b32fc3e46595e558579ce1332de264b30a12bc2bc4d8b3204b709997e2f6604998af2cc9f))
(br 124
(ke 4 5 0x117051664afaf6b09ce5bcc3)
(br 105
(ke 3 3 0xb996b39c39d5b)
(br 115
(ke 5 8 0x1730c71af132cc9615ec26c5ac4c95ec085795618e15656c11436b0231cb09436bcadaf65983488f254c3)
(ke 1 0 0x9f)))))))
(br 90
(br 54
(br 141
(ke 4 6 0x26c558699861a6708479d61772bcf31571c258ccf)
(br 155
(ke 4 5 0xfb1d65dcfb1d661815ebbb02738f3)
(ke 5 7 0xeb27c55861932156708798eb2cc558c99f6c798131247a6a3456115b0e11e63ad610af2ac81)))
(br 64
(ke 3 4 0x236758b90cf2bc46d85)
(br 104
(ke 3 2 0x2bc932e451)
(br 38
(ke 5 5 0x9b8ab26a799351e64aa6e46dd10b392a26a3844d4992cd61)
(ke 5 5 0x2e48d85c986584950b90714d48f2362bc604e7254b3)))))
(br 66
(br 124
(ke 5 8 0xb196e0d329c8f1d6284b70d32ec34c998eb2cd6f18f0bb182b78cf0698c163c369365582ee478ab30561)
(br 117
(ke 5 7 0x46c738cf16e13327cc90bb91e5849f1b4c10b32e427c5f8cf0d3324324c10cf2e495)
(br 96
(ke 5 6 0x1ee1a6cd84f9f627cfb1563689f1a27b8b95dc254e7)
(br 92
(ke 4 4 0x224ab5dc2247bab60d13dccf)
(br 72
(ke 5 10 0x15611e44b12369567b97e102798bb0f72dc638ad9a606d3dccf)
(ke 5 9 0x15609f2cd9313e5f92a7d8b719e2ac664e70ab3dd770e719f3dd5b))))))
(br 54
(br 99
(ke 4 5 0x558559e61f62cc993325989915e738e1)
(br 141
(ke 5 7 0x1a4af2bc5f8d330c6147993e0b794e6189f3ac6783acc31a633ce1)
(br 155
(ke 5 8 0x1661ce5d8993ec3ecc130c3ecab21e2ee39ceb0c133c30cf3)
(br 85
(ke 4 3 0x8f3ccd32cc79b320bf3ed63)
(ke 5 8 0x758498f35bc7dade5996330c2cccf0b315e708b38698379f63cd6f27c8f)))))
(br 30
(br 117
(ke 4 4 0x2e4e723cd316130429d1b)
(br 125
(br 187
(ke 4 5 0x204bd8c2b4e384558c3192e8b221ce2ac2d)
(ke 5 5 0xa095f15e619829b88f15e2acf9166d3932b1abe9b91b0af2ad85))
(ke 5 7 0x23d7b265812cc23cab0c12e4e715e7c8b92ee2e46395e18eb796615e679e61f239ce1)))
(br 121
(ke 4 4 0x15e46cb30cf2246797231c2d)
(br 117
(ke 3 5 0xbf3049f1ce33c16933)
(br 115
(ke 4 5 0x7b182598c284c982638ab9814dc23d61)
(ke 5 8 0x5da36af97630cb3061932608332264c3304c73ec166709a617634cf9)))))))))))
(br 102
(br 117
(br 94
(ke 4 6 0x2fc5989a18c27ccb96f3dc8d8bb)
(br 204
(ke 5 8 0x3424f84f93a26e36867a7651ca58fe56cb684fb3a408798c309d8fe51c9f1376756f)
(ke 5 8 0x11e46c62ade282bd96d2b62dece902e0820427d613dc27c4093a46d85)))
(br 121
(br 103
(ke 5 10 0xb096d142614bc853caf5bc27cb913631e5dc3dd8511b5bc5bd9923c6656b16f15e66597)
(br 89
(ke 5 7 0x18f2be0febd8af86aaf6286c79772bc50c63d4b14b60c9f0d58d16ada15045ad3b0fb282bb86ad774dd6f)
(ke 5 8 0x15f19d52c5789f52c65d7b0ab34463d990bd13e13e618b722426e3f8ab047a8e3459d5bd77)))
(br 103
(br 94
(ke 4 5 0x24c4dc4793e5dd4b1775bcb3)
(ke 5 7 0xda20423c1423695615658c9b31e60cb1a821b4c2a960dab791e18f5056b2ccf7))
(br 123
(br 89
(br 91
(ke 3 3 0x17b51daf31e5bd41)
(ke 5 8 0x2825bc4faf62e4b096f51c5bc23ca0a8e5584f83d89f08108163cab23c156b79632f468aee16f5056b))
(ke 4 5 0xf64b96e27d771332ac2ee5586a97732d5b))
(ke 5 7 0x1865f86188b97a2ac30caf25c24cc71266a88baee0672fcab057a965bcc32ccfb)))))
(br 94
(br 182
(br 141
(ke 5 9 0xc78b78ab5bcf372c52c52cf31864985994b2ccce9e650ccf0f334c638a397b0af982a585dade7d8eb)
(br 183
(br 96
(ke 3 2 0x9d95e7b8eb)
(ke 5 10 0xce8ab2b65dc5dca09667b90f19333a1ee559f611e579f21ee678478fe2acbb99d1a6798eb))
(br 176
(ke 4 4 0x1f6c79771a131ebd8a38bd9932cd85)
(br 92
(ke 3 3 0x1a6a5966d38af)
(ke 5 7 0x56c608c12bcb3614a59a67384d8911a67d852cbd95e69cf30f31a71c32fc57af629e33d4b3dcd5)))))
(br 230
(br 66
(br 92
(ke 4 3 0x19e7d9d6c49612cc3dd5b)
(br 117
(ke 5 6 0x1827d8b98c12ee9b9733025bd372c24e8166a39776051b)
(br 77
(br 176
(ke 4 4 0x7c8c10fb624c79813dcb3)
(ke 5 7 0x8f1e6bb8679f2ce8b19f61ee1eebb8f31732c667a361ce3dc8dab61ce3ecc7))
(ke 5 6 0xb311e59982738f30b33ed3718e624b33025dc2cc609f639d61))))
(br 54
(br 72
(br 98
(ke 2 2 0x1d656d81)
(br 161
(ke 0 0 0x0)
(br 71
(ke 4 6 0x1eec4981584cb87b9630b3305850599ee39d5b)
(ke 5 8 0x274558608ab2cc4d3ec5bcab0e756cb31c431c559061e6688c097e0c10f63ccb305f9f639c7b8f32ac6b))))
(br 76
(ke 5 5 0x59966758eb26cc123cb33dc75ab60d513a349d21ce3ccd1)
(br 90
(ke 5 6 0x2de388388fe584748fb4dcb09ee3ac7d8e9614c104d8e22ee58c6198123d5b)
(ke 5 8 0x3dc15e629e623cf70f75acc08d32cc0de478c0966738799d205fae69b862ac20bf14ec09975bceb))))
(br 78
(br 52
(br 117
(ke 4 5 0x26e5845858128cc08f314e65d6f)
(br 121
(ke 4 6 0x16f1bd25c584b098ac097b0c5286cb9f23565ed85)
(ke 5 10 0x27cb36056f34c599f22ac60859aee7b8e921e13630c30d971332cce7)))
(br 56
(br 117
(ke 3 4 0x1812f6168c5584cb96f)
(ke 5 9 0x739e62443dc9b18643c698e72cc5ac7399716126e24450c9b0b4f90e709b3dcc1))
(ke 5 8 0x1ee07f3ccf33dd612de2696609a608f9039d732ee9b8b996113e2c25f85f8b35bc4d3ac91)))
(br 74
(ke 3 3 0x2ac2499e55ba230961)
(br 90
(ke 4 8 0x7584dae68daee58cb7ba21826a8e20e2b082d)
(ke 5 7 0x15b083304354478e8b0a34856c510f7684608e71ccf71f69b8c7039966342558738fb3056113491))))))
(br 238
(br 176
(ke 0 0 0x0)
(br 206
(br 141
(ke 4 5 0x17733d6360cc4852d8361423d47)
(ke 5 8 0x60ae613ac2b4e738fb1f25dc2967982fce73ac9d0b9a967b8b996b3065dcc14dc15f3ed3716b3dd63))
(ke 5 9 0x2e4890c21a4254559632046bc7496727427533614c485c828a6e6d579)))
(br 206
(br 141
(br 117
(ke 2 2 0x19e51d81)
(br 183
(ke 4 6 0x5dcb71f63ec9506f2bcc31ee33d37)
(ke 5 11 0x33d732ee22453b0627c60cf319e3dd37282306a18a5ab62ee61547)))
(br 155
(br 177
(ke 4 5 0xbb9562dc614bb9862d66790f)
(br 123
(ke 4 4 0x2cd6b2de798b996b39c2cccf)
(br 117
(ke 3 3 0x10f5dcbf19e0f32756f)
(br 121
(ke 3 4 0x604a58b30f95bc25497)
(br 135
(ke 0 0 0x0)
(br 115
(ke 5 7 0x448999bd2ccbb9f260c5acc996633caf0af19e15e59b560319864a85795f2ccc1)
(ke 4 6 0x1822be23d972d663cbb95e61857cbb9933049f)))))))
(br 183
(ke 3 3 0xf968d7709d3ad47)
(ke 5 8 0x1ce34c60857cc13ec798ab83dd4358c5cd471ce4e8d31776143ecc10cf3dc3ed6352cd5))))
(br 183
(br 117
(ke 4 5 0x1971812746d1792e5e52558132e318bb)
(ke 5 7 0xfa7c97726e579827d8cf21e1562ccbb8c12b67b8a79731ee1864e8c79772bc65cbc8b3724f3))
(br 155
(br 177
(ke 2 2 0x2fc878cf)
(br 201
(ke 4 5 0xf355cb597339c2f27395e3662bd77)
(br 187
(ke 4 7 0x6098f27583266579ce46c878518b73ac33cf3)
(ke 5 6 0x276bcacec4b0653c3dd5b6045e5852b633ccf15e3dcf96056b18517960573))))
(br 141
(ke 4 8 0x2b63ed432e656ca7b12614b1981)
(br 99
(ke 3 5 0x2747495b1821827d8f3)
(br 92
(ke 4 6 0xc2b02614698a3af22f22f2a19eed3963)
(ke 5 7 0x3463ed7b16b1f639d891ce26caf08f3dc7db0a156504d38fb5dc2bc35e5794f5ecf3))))))))))
(br 62
(br 182
(br 204
(ke 5 8 0x16f674738c3284648c53e43dc7390f354739331f2c78bb93b176b79661ce5bca599e19e43d5b)
(br 224
(br 183
(ke 5 6 0x3ec799661e6346699f233c2767d87c9ee2bcb308f3e4409e6e18bb)
(ke 5 6 0x1b4c71572f61f2d395b3549b18a2845ecb32b608152c508b933d1b))
(ke 5 9 0x16a204674d33cc7b80d2674af3cc698fb3542b65aac20d35bc798d329c508b351ca1850a963151b)))
(br 173
(ke 3 3 0x7c99939c3dd47)
(br 187
(ke 5 9 0xc71936f533183664d5a6e599ce13e1467c8739992ccf709505ba6e7c84a9475bc2bc4dd6f664f3)
(br 124
(br 121
(ke 5 5 0x1e447865cc54dd5f1a4c55bde757cb75bd8357cb9a8ec08ccade5b8b79862bd33)
(ke 4 5 0x31e5bc598c096f34c604e70d33025bcc3))
(ke 2 1 0x9f63cf3)))))
(br 182
(br 106
(br 124
(ke 4 6 0x27c539f63cc910a1af64d8c5)
(br 194
(ke 4 6 0x39c609cea596659c7b8608348c12ccfb)
(ke 5 6 0x156332678314e727652c9f3ecc10c556c2ac348305993ec1772659939cb3)))
(br 99
(ke 4 5 0x4cca39824f8a598a52d9939c618f3)
(br 141
(ke 5 7 0x2ad4727cfb05a9f6618cf0ab19e7b81665798a2965bcc33cc70ceb)
(br 183
(ke 5 8 0x7591e4f8679e61773ecab0c50f32acf90f33443441933147593e9db321d65843e4689993ccc3)
(ke 5 5 0x628c78a3a665994b1f6c28a39f213ecc864cf931561)))))
(br 117
(ke 5 6 0x9f604a189f6658151c61851d994cd6f0931772dc314f32548784a97e2ee604b330c30c2dcf35bd37)
(br 123
(br 183
(ke 3 4 0x811f22cd472ee57935)
(ke 5 7 0x12e5f91b5dcaf20460862857ac626e5f857b027c81365597e2bcb315b1995dc2cd4b1376049f))
(br 135
(ke 4 5 0x1991a618e5ccbba96599ce19930c95)
(br 121
(br 124
(ke 5 8 0x2dc2ccb718651ca718ab785a8c318ac08c096f27c3864cd47093604af)
(ke 5 7 0x604c98cc8b79020892545bd992cc664c0b0abb99f5dcc79672be2ee57d811775bc97))
(br 115
(br 97
(ke 4 5 0x2ae52c55caf11e5984792a31d37)
(br 105
(ke 4 4 0x2f25ccb58d3b0a30a56d99)
(ke 5 7 0x34ecc8af5dc5dd4b15e23c9313e1365bb022be5ccb599331c4cc1f29995e52cab)))
(ke 2 1 0x214f9))))))))))))
(br 192
(br 142
(br 158
(br 117
(ke 5 6 0xbd2142cca546c182ce90a2d4bd4dc1263698516f17f614bd17327c9d)
(br 123
(ke 4 6 0x26e26e478599565a8c293a5e999)
(br 115
(br 204
(ke 4 5 0x1f47488f6f4c294a17e2cc9d)
(ke 5 10 0x17a3044e835e689821332ac2f4bb34e73d9133e674c796618217a4ebaabba6e14a34e1422cd3727585))
(ke 5 9 0xb38638bd5dc2ee6384e97a2366884eb0a52847aee63c5fcc793e17ac2a6e5bcb305988d9a2b796733cf3))))
(br 155
(br 194
(br 78
(ke 5 7 0xbba1a23cc116e50856c8f26ce70a11912cc5e8c73cc1c47993e1ce3ccf7)
(ke 4 6 0xda6f51b1ce3dc798798da6f4bd))
(br 206
(br 124
(ke 5 6 0x910fa6f433c33ceb07d0f27383dca13ccb52f4538b3163284608cc9892dc85)
(ke 5 7 0x479666797a14a14a608f7214609667382f4e707917a33d773ac79999))
(br 123
(ke 5 5 0x2145a966304e71e6322869a7284cf2fedf97932e56cbd)
(ke 5 8 0x16b2ee60c2ccc10c156ce703c8c195e166609ce7c87399e0f906d2f51b099664f3))))
(br 194
(br 94
(ke 4 4 0x2ccd385d89d0a73cd1b1b54b)
(br 82
(ke 4 3 0x2cc5085ba8ecc91b0e751c6d)
(ke 5 9 0x2cc558c1142738748e751c2f2285473dc52ceb05998e798142598f331d33)))
(ke 5 8 0x33a3225e42cd9d46ccc87398e0e70a53dc7997a8d92e429663ac3dc3c96a86b3a2e6cc84359d6d54b))))
(br 134
(br 157
(br 117
(br 178
(ke 3 3 0x17e69afed995b)
(br 202
(ke 4 5 0x37a2ccb71e530c55cbd15727c9d)
(ke 5 7 0x6247c91e4985f8f618527434ca730c2f4254c339c166c287397a5b8c28c2ae66449f)))
(br 125
(ke 5 10 0x6d32a1af64d651736f4314bf1a62c6618af2542549117a3e25a86990a7c985)
(br 123
(ke 3 3 0xd32fca33e45bd5b)
(br 101
(ke 0 0 0x0)
(br 115
(br 173
(ke 3 3 0x5fc8f19f27c6155f)
(ke 5 8 0x9d2f657cc184eb0a5cda12cc2f44f8ab64c4ab2e4e98626c5d85d8d7b065986bc7b07b5fcab0d3214f9))
(ke 2 1 0x644f9))))))
(br 155
(br 117
(ke 5 6 0x5cc23c5ccb739c5f8a75bc5996e4e91b30c28418cb517a254cf)
(br 125
(ke 5 9 0xce28cc308f2bc142c88685655fc2f5a137a4a8a10712d457c85674c296617730c97)
(br 135
(ke 1 0 0xe1)
(br 115
(br 103
(ke 2 1 0x428af)
(br 194
(ke 3 5 0x509665b8ab2742ccbd)
(br 173
(ke 3 3 0x15f2cc618bb)
(ke 5 7 0x19730cc1861926478488ab13a6acb70d5ae65e464cdeb06bb849b5614b3564eb42ce8bf96b594b3))))
(ke 4 5 0x2ca3e4214598fa508b90af2d4cf)))))
(br 165
(br 194
(ke 5 8 0x738792c63dc578bd0712443dc579421d61ab1ec34c618b323ce709f3dc9d)
(br 178
(ke 5 7 0x17966dd51d56e4cc8a7b6a1cf735a116114f6bccb88b8e756ded)
(ke 5 7 0x15642839cb30c33ac9d1a1684af9ce1eeaf97f39d5b2d44e95e275a11eebb8314d09ce75b3a0e7274f9)))
(br 206
(ke 1 0 0xeb)
(ke 5 10 0x19b2bec28c366caf9731ee2be698fb3e459830cbbb5e5ccaf8e733c2ae739b33065dc186a7b365cceb)))))
(br 158
(br 54
(br 222
(br 85
(ke 5 7 0x1363ccb38739662847d85788f1662847d94a0b33ece1)
(br 99
(ke 5 9 0x58ccf284126384664e7254b32ee7987993e33c8783c9ce528294e756c2949d058cfb294c1)
(br 141
(ke 5 7 0x2ee4f8c33ec27ceb0c28eb30ca50eb33c2bc2bcb30af33cf3)
(br 155
(br 103
(ke 1 0 0xc1)
(ke 5 8 0x1d608f2cc5f86095e7385dc8784a9d64798f2fe7390f1d66098617630c9f0c304e9862cca717727cf3))
(ke 5 5 0xa54d4c31d6cd93e0e927c9d09f15e16630c9d3cc3accf)))))
(br 178
(br 117
(ke 4 4 0x7d8a16ec3cd371e4698c109f46cb3)
(br 115
(ke 4 3 0xcc95b182332609994dcb3)
(ke 5 10 0x2c6ea861b323324faee64cc2831daf1ab0b7966cc8d795ebb863b0a798608b334c12a8d8af33c3ece1)))
(br 230
(ke 4 5 0x344cc8e7312d78b5344664b31f63a577)
(br 218
(br 215
(ke 5 8 0x294c314a2ad773ec3a4cf0b33ac31c558598b52bcf30d5a6e2ace7)
(br 187
(ke 5 8 0x186758429ce2ce7984f8c73a42bcfb1990d99e639dc10a53ed9104289d664ab03c94a2d5b9)
(ke 5 5 0x37239d8509d30c73b0ab98c28fb64459c69d730f362593)))
(br 141
(ke 3 4 0x2b674cdfbaa382745ed)
(ke 5 8 0xfb1e61f6bb96b39c758598cf3cc6649f4dc6fc3847d8f313e9b8cd9772c6e898e1827042744dcc1755a7))))))
(br 94
(br 66
(br 206
(ke 5 5 0xc11eed7ade35e8d873b5e735773129b860860a6e2759b)
(ke 5 6 0x32e3041a4559cd5dcb998214a182738ab6bdb51651ce29595))
(br 78
(br 115
(ke 4 4 0x1d25291ed79852ccad8c1)
(ke 5 8 0x2acbb94a614f31826d57726ebb9e62eebb8b93ddaf1865987b9a616e1332cc9f17e758528c29d6304e9))
(ke 5 9 0x528744598bbac6595af23cda87d9f63aca512a739823ccd596309f1321f4f74dc29561)))
(br 104
(br 121
(ke 5 7 0xb912a678b507b9af3dd7723cb3841a365281564194a2d4b3)
(br 89
(ke 4 4 0xb92142e4e70af5dc8527c56ce73dca5)
(ke 5 5 0xb921567167294cf10a1565a96e27c4f90a679ee7b96319b63c39d372948f)))
(br 154
(br 79
(ke 5 8 0x59c6d57333a3365cd77079adecda665cc2745295e1772bd376f42e62ccb393a2ee9b8725372d585)
(br 99
(ke 5 7 0x619771567d8b999b5ac3057361435e99aee7387399e15e33cf3)
(br 205
(ke 3 3 0x2fc9d39c698c1)
(br 89
(ke 5 6 0x2eecc8af6d5611e6758cf5bdaf0e71b55846256f04e95e5cae619e2bc15eb99ce15e664cf98626537)
(ke 5 7 0x35ebb85c94a39226ece85c8db9ce3ecaf4ddbd0618b56743047585799edeb5e4a80c139cc32549d)))))
(br 74
(br 234
(br 112
(ke 3 3 0x2e5bd30a0616f577)
(br 117
(ke 4 4 0xa730471274c30998e24f8cf)
(br 125
(ke 3 3 0x1bd132619820f34cd85)
(ke 5 7 0x19e34e665776f4665851370e2678388692cdbd0c8966166bb8b399ec29e60b90e4c1))))
(br 194
(ke 5 8 0x1d11e62e436e8d9a76f4cc8fb4dc6749b1e646c2662ab3219b34e1e8e11e663bda1e60e22e8618f31a49d)
(br 204
(br 78
(ke 3 3 0xc31e63adbd)
(br 222
(ke 5 8 0xf32ee73b365dcc71e611e8794a092104cf0f31d639c67b121ce39a618b30cf3ac39)
(ke 3 4 0x1af1559d7b4155cd)))
(ke 5 8 0xfb1e6d78eb674275cd32a4eda330ceb18e26e7384f9e630468c6bcb1b6e0d25796733dbd))))
(ke 5 8 0x3ccaf5dcb361427c599ee12e30a56cb339c13ec29d64e885))))))
(br 94
(br 222
(br 141
(ke 5 9 0x1565daee30a1b4c33ec24ccf0cf3ac1b4b79773cc214214b318256c3cccf0f33ac6149559466d47)
(br 155
(br 121
(ke 3 3 0x1ce1a43498a1c49d)
(br 123
(ke 4 5 0x4ecb311e738b59261bf28c3e49b33c5fc9f)
(br 125
(ke 4 5 0x6d30c23ce72bc4f82d471069214c1)
(br 135
(ke 2 1 0x30ceb)
(br 103
(ke 2 2 0x833acc1)
(ke 5 11 0x10a598832ae2ace70479ce368cb8eb30c9d0b71ce27c11e274e730cc106d1763041b4b32bc2bcc7))))))
(br 99
(ke 3 5 0x9d39c60a6a51c1b4f3)
(ke 5 8 0x69a2e66c8782759b3dc66cab86d3ac0dad79e61ee2ae4eae61a751c2742756f4d4b9))))
(br 206
(br 155
(br 78
(ke 4 10 0x5ac2f9662ac4195739c1827398646c798f7)
(br 123
(ke 3 5 0xe70bf16642ad639dbf)
(br 90
(ke 3 4 0x739867d8739d660963)
(ke 5 8 0x18246c36e7c9e50f970433d6369c57cfb1ce3cc7310a17e1f6176b9977304b1b4eea8598ab0fb46c9f))))
(ke 5 6 0x33c6090a638b7a8e28e1e66393a1ee598850f758d4b1572751b))
(br 178
(ke 5 8 0xc131e58c8505aafe9bb5e428adb42df842976598738b31b417263cf92ee6857f4dc6556130a7d8c5)
(br 218
(ke 4 5 0x9d87126e5988d9d23ed85)
(ke 5 7 0x1471732b64e84ea9eb78ad8f928eb08bb94b32e6ac7bb820952d4fb4dc3ec1c4b358585)))))
(br 124
(br 155
(br 123
(ke 1 0 0xc5)
(ke 5 8 0xfa284b72cc2dc9b0af11e618b78318d096e57ca118a798478a12fc11e7386296f2dc5dc174b72fceb))
(ke 4 6 0x34c6295f3dc758509e63156f17366547))
(br 194
(br 154
(ke 4 6 0x18627c6646ac510ba50a6e73814273a6e7b8eb)
(ke 5 7 0x14279879a362967b8508f74dc5dceb0d30a130c2fc4f9d64a8af86085b8952cc4fa6e17752cdf937664e7))
(br 117
(ke 5 6 0x3794e26e4798626e5f89526abb89b98617e284e72cc55c9f)
(br 115
(ke 5 6 0x3227357752d990a12ae5dd3531c30456d6b0ba4a93509997e2bca12cd37)
(ke 4 6 0x137332bb82294279859a6a13e4d4f7)))))))))
(br 102
(br 121
(br 165
(ke 5 6 0x63c6789f19ed98ab6142ad6d63cbf9831970af2957709f2ca32ebbb0a3459d)
(br 103
(ke 2 1 0x59937)
(br 183
(ke 5 5 0xde8689cd654156a3ada1aa4dc28450a6ec8aee6bd9d)
(ke 5 7 0x27650c55afe18e509771fcd78a3b1e2766bcbb8a1b1e51caf))))
(br 123
(br 165
(ke 5 5 0x13e32c3d99624c294ab2bc855dc9f08133c9f31e28ebf91e37e6bc51d7f1ecb3)
(br 155
(ke 4 5 0x4196b11e679662d64989f)
(br 161
(ke 3 2 0x9f5ec33d77)
(ke 5 7 0xbb93e51d9363c13e9d93a2e637e156b7b22598d985c8fe37a65417e59b0a5599d50433a33a2ad7750563))))
(br 103
(ke 3 2 0x6d52ca158d0f)
(br 125
(br 85
(ke 4 5 0xb18fe2fc479662bc204a5)
(br 97
(ke 5 5 0x14b2cc2cca51fd3b2fc5784794ac2823c578a567577)
(ke 4 6 0xa38f62ee4ecbf1ece10b324c4ecd5058c7b31ca5)))
(br 117
(br 173
(ke 3 2 0x27ca389d27d4b)
(ke 5 7 0x17723cb782ccc316e27cb7b3a1861865388693a619475ec21aa589d27c13ab09a35bc7f))
(ke 2 1 0xa552d77))))))
(br 134
(br 165
(br 78
(ke 5 6 0x9f186186738bf90f2acab865ceb0c339c1cec2956da873875873912bb8bb8e76159d)
(br 194
(ke 3 3 0x2ee3764c8a12cce7)
(br 66
(ke 4 4 0x598bb39cb91a611e739565b59f5dcb30cb63c9f)
(br 54
(ke 5 7 0x34c34caf1972e660c9f2fe39cbb95b2cd6d10f18327c6996d2ac315b5)
(ke 5 8 0xc787cb0656c63cd796657af62b65cd775943acb1827d5b1d6b9844aeece815b1f4b339d6d)))))
(br 155
(ke 5 9 0x2bc7b9562dc5dc2eeceade6182e48533c8789d8bb99e30ceb17f39c39d85)
(br 157
(br 173
(ke 2 2 0x336b78f7)
(br 115
(ke 3 3 0xb7156d797f2cd7b)
(br 117
(ke 4 5 0xb317e4a8b31764f85f96f30c214b7)
(ke 5 9 0x28cf912a5f8af18a142254c310a3065bcb330a7d87c83e5632acf7))))
(br 154
(ke 3 3 0x39cfb3e45b9ce758cf)
(br 161
(ke 5 8 0xeb2e6738f91d6136878ab5ec324cf0fb1ce35ebd89d5dc3ec33c579ee43d63)
(ke 4 6 0x18317b64c59b1e3ac5fce717e0e7275575cc3ad6f))))))
(br 142
(br 121
(br 78
(ke 4 6 0x6d14b1fd832ee5cd3d17763c1fd6f0bfa86314ab)
(br 106
(ke 3 3 0x204368aa4c8dac28cf)
(br 66
(ke 4 5 0x31c5b859937204b718e528b9)
(ke 5 9 0x6d0b35dc5c830aa58da15ea181b5854dc16c9b8ce99d15455b7a1d236ade0550dab79669e94a0b36f4c5))))
(br 123
(br 98
(ke 2 1 0xde89d)
(br 89
(ke 5 7 0x3687d6ac9e8c4ae64eaee14a37e4f49d26c2742ac6d52c6442e5bd2da1915943696d2ac08a608a567485)
(ke 5 6 0x13731e478de8b790ace88b84096e33d6308f2745acbf2ac758b19964dd67)))
(br 117
(br 96
(ke 5 6 0x26e538a518a2363242293e04521424c6d2cc599ce2fc5b8b993e5bc9d)
(ke 5 8 0xb78b791e33c2a61b4b794a27a4e8fe0b72041762dca50f916e5989b17e4099242b3a09d204c5))
(br 103
(ke 3 4 0x5dd37166738f9)
(br 124
(ke 4 6 0x1371665594a37a6282ac7396642830c628ab39c9d)
(br 115
(br 194
(ke 5 7 0x369322244899d1821d20448da608ab2cc9d04f8da1664e84e9363a4a5)
(br 201
(ke 4 6 0x5289d2ac2ac4e982bb9650af5cc52d6d17e5fcb3)
(ke 5 8 0x33a99a6e2745dcb9b5e2f652c6ab3a0bf4ccab0558da274c11432dabdaee598b98304b35b5a1)))
(ke 2 1 0xcb96b)))))))
(br 158
(br 78
(br 115
(br 171
(ke 4 5 0x1f2509433ad730615af30d7b06398626d77)
(br 153
(ke 5 8 0x14231cc313735e598ab17ebb8d3ab607b31c34e63cb327c578bba862fd73)
(ke 5 8 0x1863f9662e45f8c325430cab099304304bb8af50c6bd5b)))
(br 135
(ke 3 4 0x9f55d7730ceb)
(br 139
(ke 3 3 0x518b31895cc5bcd3)
(br 121
(br 183
(ke 5 7 0x8f07d1d2529372cce08a5724294ab0a50a5644e6852ae66bd9d18f1d65dd97)
(ke 5 9 0x17f35e7caf62f6c98bf9af2e6c2865c999f2c79831af18963d670d7b3a63d77))
(br 105
(ke 3 3 0x23ccbade75947)
(br 117
(br 95
(ke 3 4 0x13306f60cbb986478b7)
(ke 5 7 0x59aee4a8de2053b28e538930b30832e460cb98c35bc9993e11e30699866d3327cb7))
(ke 4 5 0x13e23c408a12acb719611e1732dca51c151cb3)))))))
(br 66
(br 177
(ke 5 7 0x2fc11e1665f9567b96f2fe2fc478815dcb70598d15dccf)
(br 153
(ke 5 5 0x5bcc784f87bb1e558bb8b73e48f13718e4f9e615b27ccd9566098f27d770b32fce7)
(br 171
(ke 5 6 0x3ecfb1f239cc102fcc93ed7719e0cf4dc60860895324eb)
(br 183
(br 230
(ke 5 7 0x344b31e61663cca51d22ee7d846c4793e7589b88f0a52acf9)
(ke 5 10 0x173182598c7b3a166559373dc7484c88b97618e529f6166294648cf3ac2942eefc9e308f2addf099674f3))
(ke 5 7 0x6bcab39c3cccb63cbf8798eb3243dc4f84f9d631e7d84f9ce598bb8f71d639cbf)))))
(br 62
(br 222
(br 74
(ke 5 8 0xf25bcb319215e1b4a519e79856cb918e4dce70b32ee324fb)
(br 92
(ke 3 2 0x7b9762bdb3)
(br 100
(ke 2 2 0x1a63ecf9)
(br 80
(ke 5 6 0xad87c9aa0e7354b306d19e56d1b39c678af16e2ed3706d2b658cc7)
(ke 5 8 0x102678bb19656c6d5bc2ccc70f958c3e4186d98da56d37)))))
(br 173
(ke 4 4 0x34c59a664dce706d1962e4f7)
(br 124
(ke 4 7 0x1370453cc51a6e58cc30739425b8c90478e7154b3)
(ke 5 8 0x5bc14a2644ddd538a59b6613226ee292a3699d5dc06d33caf14a14a6387914a5bcf30da33c33cf72cd93))))
(br 82
(br 54
(br 222
(br 155
(ke 4 6 0xeb1ee33c7d8e921e619822ae7385bcc319e31cf3)
(ke 5 7 0x19e3ed6323631c344658bb0f331c5b1a2284adade2e66ccada36021284ab079254b3))
(br 246
(ke 5 7 0x678bb18e2aceb27d5b30a6bc739662e65fc3ccc1ade9b830c658c16d58f)
(ke 5 8 0x3cd9f21e55d7709d966bd859afe19316c9b87dac63267483cd7732659b6a0b62cd6d)))
(br 222
(br 30
(br 182
(ke 4 4 0x39c812cc7c8b38b33cc304fb)
(br 22
(ke 4 5 0x1774ccbba667b8999e613739c7b95e18e304fb)
(ke 5 8 0x599863a46389a9ee1ee7c87c9e639c3ec638579e63dd33)))
(br 177
(ke 0 0 0x0)
(ke 5 8 0x2e45bc254ce8ae172998b61f62de579332cc73a66878f30f25c91b18e2e83c8578e70b74cc31cf30b537)))
(ke 5 10 0x758f327c7c875b3639c5cc6ac9daf61ce9996616f2cd9d0b36143e58f0c7ade5fc4cd8313361537)))
(br 74
(br 54
(br 76
(ke 3 3 0xc31ce618e72cc2ccf3)
(ke 5 9 0x758b31ce1862ccf30578ab136de9c50b411e599d61667d9862ac4dc639e618e2ace70ab33c39))
(br 42
(br 121
(ke 4 5 0xe715e5c87398e266618cf)
(br 125
(ke 4 5 0x5d93e1325f86195e31c31ce7)
(ke 5 7 0xa126e6191e50c3d9722666388f2cce70e733c2cc4ccc309f39c2cc9992633ceb)))
(ke 5 7 0x638bb15e7d82bd3339c678678893cc1f64d82cce72e40e72042d2bdbd)))
(ke 5 7 0x8a4d9f22bc154269120aa3c87c92226416667443d5b15481))))))
(br 182
(br 89
(br 62
(ke 5 7 0xf92661fc5bd9d5cc28eb78a9a66c88368142798da3f99d52c5cc5dd4b14b3dd5b)
(br 54
(br 106
(ke 3 2 0x1322243ecc1)
(br 98
(ke 3 2 0x915cc52c81)
(ke 5 7 0xeb0cf3dc738c107bab611e738bb973296559221a75bc9989996f644c997b69c6ad7711b67c51d7f52ca5)))
(ke 5 8 0x5d902073942758d114b2e4853cc7b8f91ce15328eb9ade11e31c7b8854cc3454b29439cd5)))
(br 100
(ke 3 3 0x409d63cc579e63ec7d)
(br 45
(br 62
(ke 4 4 0x528cf2b62b6368508c51472dcf9)
(br 54
(ke 5 6 0x2b60c756c5794a2b6628c786295e17e489ce4798a33c658f7294ab)
(ke 5 7 0x8115b344a196711e528528429d6508d50f91a21d625c81315bd)))
(br 222
(ke 5 10 0xa994a3ac368af3145b8cf1865083e9720cf46cc1057b3a304d5)
(ke 4 5 0x1fcd5304a3a36628da1772dc13e479824299d)))))
(br 171
(ke 5 7 0x16f21e12a2ee7c8bbb0a5fc182b99a673b5e6442fd7331e59cbf8c79775bceb)
(br 183
(ke 4 6 0x9ba66285375dcf313735e9a830dbf3ac29547)
(br 165
(br 177
(ke 1 0 0x10f)
(br 187
(ke 5 9 0x5fda71d62fe5584f9861568b8738c71a730d0f0eb32c2846a9e609f2acf7)
(ke 4 7 0x7397f39c79966304d51d61ce3cc7b95b1823aca1)))
(br 106
(ke 4 5 0x50479aee5cc2bd7330ad79ce43d33)
(br 80
(ke 5 9 0x17e2546391e6185595e18687a66057a6eb5899aee39cf70bf0bf39c5b9d61862bcf3)
(ke 5 10 0xbf90f156645771932d65f8558812acc51372ccf714732c6991721e3adbf))))))))))))))
(br 160
(br 198
(br 182
(br 102
(br 125
(ke 4 3 0x5086d19d204c31262aca9)
(br 117
(ke 3 4 0x2954f0f152cb0953)
(br 121
(ke 5 8 0x409422a4e48b58f7345a116f2fec9966296bb8c98b5aeebc8408d115f7a45ba7e16661d85)
(ke 5 6 0x689850e08da2c6b7956548b58a930a5984f8b7344f7))))
(br 188
(ke 5 9 0xb796b19eb18b1abe1cea99f22a675857cf30a550ca9aee2d61e63ac7caa62c65283dd7752d93)
(br 89
(br 106
(ke 5 6 0x2967a4ab1f62e8b511d2851906d2a62a640b821f63ccf9)
(br 98
(ke 5 7 0x2a43dca50e711b3cc810da548759021524c87b94a658409f23427a481174268558da3e497)
(br 90
(br 140
(ke 2 1 0x758f3)
(br 124
(ke 3 2 0x61ba252961)
(br 194
(ke 2 1 0xf4987)
(br 159
(ke 3 3 0x23679abe156b1961)
(ke 5 7 0x1b43cc678e70ab3dd770ab2a6738a572411d174f77a44d4f364c1e2a596119d54ceb)))))
(br 46
(br 54
(ke 2 1 0x13518ca5)
(br 140
(ke 2 1 0x2a5e9)
(ke 5 7 0x344284204b9156f48789521536f4d89b90ab6853513f2c6b08f71722a6758f118c2c27b90f32ca5)))
(br 82
(ke 5 5 0xe70a93dc2c231a7a3126846d33a7b9173dd8715643ccb)
(ke 5 8 0xe68da1d6685b90da204a10f1624204a9172e088ebd21b92e4d1))))))
(br 210
(ke 5 6 0x29e36b725086d29edc96ac28355857a410a679a231e31452cd50b58dab0863c6d58cf9)
(br 177
(ke 5 6 0x1a25ac9f9ee5282ad3f3ec63cab3ec284629ee2dcf910f19d3dccf)
(br 45
(br 199
(ke 5 7 0x1a639c39cf71ce7c98a2c254ceb15367432c2dceb50c2e4fb)
(br 232
(br 82
(ke 4 7 0xa7a9e50cf714f39c60d612be33a7d953)
(br 106
(ke 3 3 0x7db0a7a58729657cf9)
(ke 5 6 0x18b08f4d44d4a10a12be584b705d6741b55f2c254cf91535dcc3bd29f9022a42046d3acc5)))
(ke 5 10 0x2ac6d2a6dc9c91430a562c4fcc5344316759520a153ca9a6a26a7d854db961418a5591b2c2354f9)))
(ke 5 9 0x11b2be2be3aca127e739770813acf71d6584739f26299d0788c39d6a7a8615630c1b4c53ec34d53)))))))
(br 178
(br 204
(br 206
(ke 4 9 0x6f45b91263c8787999e3dd7727e26e75985)
(ke 5 8 0x62c7da7e11279ac21af795770fb1ee3cd910369563cccf0fb0b33dc79b0a36630e63d610b762ceb))
(br 117
(ke 2 1 0x4dde9)
(br 125
(ke 3 3 0x27eaf98f615e9)
(ke 5 5 0x1a10cf5ad914fcd162c9b952f49e626e2d65996eb7966166c2bd259b3ac7a86559665b96b33cf7))))
(br 176
(br 188
(ke 5 7 0x19e5285a9f9714ea9d12958532663c5b85b9ce172b58b58552958500d2e898a5296b3e49d)
(br 158
(br 124
(ke 4 5 0x195384d78b32546649d0e70e762c7d9049992cca5)
(ke 5 6 0x4eca55fd3b6bc4089f6ccaf9832945cd8f2d66783ed8f0a51a2c48598fb5ad93))
(br 125
(ke 5 7 0xcc8f930a0c53e42d663b32624a509f3325c893186368811a731e5584094a13b2d6cc98f614cd)
(br 197
(ke 5 9 0x1d12e4342ca8eb66416ec191b344b713ecc8973cc878c71c92326799a18a654f9)
(br 98
(ke 5 6 0x488eb1021d6528b327e25da1036b325293a0eb294f9)
(br 89
(br 102
(br 117
(ke 5 7 0x9f9191866149d93e3cc61b320da528c296e13e2dc81)
(ke 5 8 0x2dd6b1991b53f35e798b58cc9e6d098518330a204664f333c2950f))
(ke 4 5 0xc29d132a6647c8368cc98532ca5))
(ke 2 1 0x195344cd)))))))
(br 188
(br 169
(br 103
(ke 3 3 0x851d63cccd)
(br 115
(ke 3 3 0x26ca515f62c30ca1)
(ke 5 10 0x4748f0658da2ec7718627cd6ade3844994e75831caf93a12e6696b3cc13e384eb2fc3ad0f)))
(br 181
(ke 4 5 0x33caf9bf37accaee1a6c28f9)
(br 165
(ke 4 5 0x15f073abe5c963664a55dcc988d8f3614cd)
(br 175
(ke 5 7 0x6d1ce2ece739d1d1c21f635a7999ac28614cd09d2ee7394a0c29e66699e0e7654f9)
(ke 5 6 0x14a19a67a2e3e5d726a3aa7b8eb8529eecc8cca1e33d77)))))
(br 175
(br 102
(ke 4 5 0x13f236598a53ec322d985999d4fcf3)
(br 140
(ke 4 6 0x1663cc342b58b360cc88c339c2cc2e53f3ec9d)
(br 195
(ke 3 3 0x13a32c698e7)
(ke 5 9 0x1e634c2e49d09d04e94af485396b1f2f486194a4ea3613a1727d85c9e614a1e64ebf29fb660a52759d))))
(br 169
(ke 5 7 0x13e5298f5cceb19e2fcc796b3346648eade2ee16f6645acbf5cc9d)
(ke 4 8 0xe0b66f49a109d3a4c7874ade6e54f)))))))
(br 120
(br 182
(br 228
(br 82
(ke 2 2 0x11e36963)
(ke 5 8 0x13f334d11e6d68f6344910b19664c8da09316333c75b5a5a864da506d2d44cb8228e1861a5bd2a42d535))
(br 216
(ke 5 6 0x1b44fcb320452cc2952a38c2b422c606d2a4b30eb31535)
(br 222
(ke 5 9 0x17b052adec48c486b46d2cec199727edc956b18b396361c372b1b3a2a658d79)
(ke 4 7 0xfe2acc395f2cc678eb204d68bd96334461d85))))
(br 176
(br 102
(br 210
(ke 5 7 0x5ed8f11b62cb1862cbdb92c98618ab3442ac4f84899e1e66ab3212608a558690b361d85)
(ke 4 5 0x27cc5156d6b3212666585))
(ke 5 6 0x2ee6945ddd969416bb24e912ccb2a04285a275a52e53d))
(br 102
(br 202
(ke 4 5 0xb795f062aa6bc88914a6658559c66563)
(br 194
(ke 5 7 0xc38f3332598f35bd530f35ac61c362ce9793cd5f0812ccf71d61862accb0892cc8115f24c559e629567)
(ke 5 9 0x5dd6310aa595f28e19e3ac812d658dad0cf0b5b32798eb674204a5)))
(br 194
(br 142
(ke 5 8 0x2ce2646d37a09953c61d5f6945c8a933224cbf54ccc96b32c618af94b2cc57cb79676949d0cc98631ca5)
(ke 4 4 0x1872965bc2556757ca993d1536f49d))
(ke 4 5 0x14a694b19ad6b58754caf96b2cc528cf58d1d)))))
(br 204
(br 102
(br 178
(br 206
(br 117
(ke 2 2 0x30e4fd1b)
(br 98
(ke 3 3 0x5dc4f9e63dd3f)
(ke 5 9 0x2dcf70f71525782acaf3ec2bcf3050956599ee28e7d8f30ab1e69f8204fb19e44b6e16333d8b)))
(br 222
(br 195
(ke 3 4 0xeb146538f72ccb18f3)
(ke 5 6 0x27e63c9fb663f9435dd672f23fbbe1f627e368d10f727e3cca92ac3dcb983dca95e42f2409f662d63))
(br 238
(br 195
(ke 3 4 0xeb1e62ccf31ea9f90f)
(br 85
(ke 4 6 0x18a3ec810912e4508a593f61411485)
(ke 5 7 0x11117b51cbb87d8f35acc289f3dc9f8619f620cb313e2bcf307995e43c890bf13e15227d3f3adb3)))
(ke 5 9 0x1c8b31f63ac2cc9f1e6d08cf2e43ec798798f31147910221e3e9661b461c369d662889))))
(br 176
(br 214
(br 112
(ke 3 3 0x1262945996e27c45)
(br 82
(ke 2 1 0xb33dcc5)
(ke 5 9 0x27e3ac5598a408bd947306488857641021d64f8cf2446d07b96e2ac3ac9f1a518a40b421b369489)))
(br 230
(ke 4 5 0xb932a24442b56614115a10dad28a5)
(ke 5 7 0xb5985244451123442ee61c3adb36945590213a11458c4fdb30f361c8108934595)))
(br 169
(ke 4 5 0x674474c5b0a33a62c9f19eb98d69855bceb)
(br 194
(ke 4 7 0x798f33544f99d14abb833cf366d67)
(ke 5 7 0xe10cf1362ad6b14abb9ee2ee2eeb59f6b18d68f32ee35a679630cf6754b)))))
(br 142
(ke 5 7 0x19e3ac24cf3342b397917e614678bf59c59b0ab793e758f354c33c6ccb58a55dd63)
(br 206
(ke 5 7 0x7aa8ede8fa25433c33cf337a42aca58c21ea983ed635e458dbd1853d49d)
(br 158
(br 194
(ke 3 2 0x5c94a5954b)
(br 178
(br 217
(ke 4 5 0x851f5bd1eade9951ea7c87997764c2e4eb)
(br 74
(ke 3 3 0x31e678e718751dbd)
(ke 5 7 0x30e34d873265dc2dc5799ec78214911720da7a833c852dcab1732ee1663e4738c59d6c38bb8b32ad47)))
(br 92
(ke 4 5 0x3124e8895dc6784e9d60aa274a5)
(br 202
(ke 5 9 0x9531eb19564487bb0e3b205d24461c7d224b304a9221f4cf1873ac2244c8950d293a3e9f23b2734a5)
(ke 5 7 0x2ccf76cc79aee3ac6a8b1a6a6246d5f91b4366fc9ad21430c638cb274a5)))))
(ke 0 0 0x0)))))
(br 176
(br 158
(br 124
(ke 5 8 0x59c8f3840b4b30fa62c9519516b31e61d6d2f461c850b79636549d)
(br 117
(ke 4 5 0xa38a3b162f69a89f5ecbb98b6cc62d87)
(br 201
(ke 5 7 0xc79af0b32acb39676cca396b3cc5dc9a85eb1e5acfb18f35e59c7999e19e16b6b46ad352cce1)
(ke 5 8 0x36618f3ed631f667b5eb19670fb68cf705ecb90fa599ce3cd77))))
(br 182
(br 94
(br 177
(ke 1 0 0x193)
(br 195
(ke 4 5 0x79b7262d851e6a39ab3e475993)
(br 201
(ke 3 4 0xe4b1e689264443dd6b)
(ke 5 7 0xbb98f2962f6bd94731e8d8d314b3dcb30d39770599e6d0a3263c31ed098b7256f))))
(br 228
(ke 4 6 0x2cc64c1f6599323e8cd685ad)
(br 208
(ke 4 5 0x3e97b19a55b7230a8c993)
(ke 5 6 0x44462c62d4b059a96c29d36147c9a361d470e5b0e614c798b3e4c39776e5ab))))
(br 102
(br 104
(ke 4 7 0x598bbb5661c5ecc396f684b59772ccf7)
(br 214
(br 177
(ke 1 0 0x193)
(ke 5 8 0x28e5bcb33ecc98cf11b3ac1a15ecc28cf6ac5bcbda36798c98f319e126c28b38c7ade51c6456b2ccf7))
(br 230
(ke 4 4 0x6adab5ad6f614ec8f21f642b420bd2446d)
(br 208
(ke 4 5 0x7f6ad7b2f40fb6157b20464c0fa5e8973cd87)
(ke 5 6 0x6796e51d7718b3acbd1ab07b8599e6a3b0ec28428bb98520579)))))
(br 94
(br 202
(ke 3 5 0x1791d664dad1f2b7987)
(br 92
(ke 5 11 0x3b26b4614bbaf62fe16646c499e63dc7d8eb6ad7b30ed09471ad1ad1d6c4ade1ee58d79)
(ke 5 7 0x16633c1eeb7aee3cad087b8679d15bcc497b684c9b56d685bdad3ac91)))
(ke 0 0 0x0)))))
(br 182
(br 124
(br 94
(ke 4 5 0xaf8b346d4b0f328eb78b5ac618f244ab)
(ke 5 6 0xfb1e661d6f57c30e6a8d095619e30e6a8faa58b72de26cd563c559ee3ed63))
(br 117
(ke 4 6 0x5bcb9386a396f30e8da9e18b61d4b)
(br 103
(br 177
(ke 3 2 0xf77a59343d8f)
(ke 5 7 0x1852ce57cd3236372c2a96798c29ce2360d117aa7ade2966a9ee1a1222a596731e5ad93))
(br 201
(ke 4 7 0x39c971ab1ce71da152cc79660fb58d6b)
(br 187
(ke 4 6 0x236799110af39c7b8c5a8e17a61d5f)
(ke 5 9 0xa795f1ab316a598714762c5fda72f62fe51d85306a58c2abe58cb3))))))
(br 188
(br 102
(ke 5 8 0x16f30e598c29873562f5a12dec391b614b33cc46ccf57c3aabb8204f733d63)
(ke 5 9 0x654bd17730a8eabe07a83dd6b3e59d27467833d6b2ee5c96f3dc8785adbd1727d8f92f563))
(br 175
(ke 5 7 0xa71965bcce8953ccd5316a58254f35ecaf0ce9e65bd1b17f09eb16b799d34c2cc6748e9e634d87)
(ke 5 7 0x8eb42639ab6cc45c67b163563cd7731e624ab2f56f0f3334c3875af6a796b))))))))
(br 158
(br 176
(br 125
(br 204
(br 96
(ke 3 3 0x3689d264f935a26ca5)
(br 95
(ke 2 2 0x9d51c99)
(ke 5 8 0x28ee498713f0bb1863f987156538d98c90994fc30e7c8fa4c83e992132488bb8e71f227ca551cb3)))
(br 210
(br 124
(br 95
(ke 4 5 0x3564799557c9d0b5abe51c99)
(ke 5 8 0x166644bd9951a4c309f09d30c2bc2bc9d3247d04f9a62ec8509d3041925acc3abe073b0e63d6d51cbd))
(ke 5 9 0x61cb7a8e6246045f8d994ed9966a3bbe58c28e5e8c90c7b665cc9f61c2fcab5dc2be3a2bb97a60993))
(br 216
(ke 3 5 0x2f470b5a2049a8f9)
(br 228
(ke 4 9 0x13e368b531ea3b0231ab595f6b46b535)
(br 234
(ke 4 7 0x9f9a6a39323041561a5b92f45dd3560457cf9)
(br 154
(ke 2 1 0xeb6d577)
(br 94
(ke 3 4 0x4fcb5182d6989)
(ke 5 8 0x9fb120ab5ac5ccd9abec685298f4fc5acb50bf51c63ca5604608da06194a61d5f0c363c6cc559875acf9))))))))
(br 179
(br 117
(ke 3 5 0x316665b3594c193b)
(br 123
(ke 4 6 0x2d60c6ae69fb1216a79b020b36058f2d6b2977)
(br 135
(ke 0 0 0x0)
(br 103
(ke 4 5 0x694d330215f2558d095664f3)
(ke 5 7 0x654264e1326294f93025dcb5b1a6245acc4b029f9e60578c94fcbb9e6cc8cb)))))
(br 215
(br 89
(br 198
(ke 4 8 0x35ad99951a638a79abe2bec18cc95f6246558f)
(br 204
(br 163
(ke 5 7 0x13a7584c977244759921b47c8fa3725c8bb9b92ca13273b022ee654a5)
(ke 4 8 0x4abdac79b313262c850dab2875a7631265535))
(br 210
(ke 5 7 0x1171954ec1c2738d59e6af98f2de384f91ce2e6bb8265773a26b58151c5dc9d8bdabe63d89)
(br 192
(br 196
(ke 3 3 0x2ca4d45298f)
(ke 5 9 0x5dc264c78a39c24abaa0e25eaca1c22f4214d16541a90da3893231edc8c79c2d68bb84299539d35))
(ke 0 0 0x0)))))
(br 62
(ke 3 3 0x20599224664a5)
(br 71
(br 104
(ke 5 8 0xd30a53cc3dca31861ce4fd813cc3dc79972302664a54dc39cbb84a9862ee79b4a0d230c1e6c492238963)
(br 92
(ke 5 8 0x254409e61c2698a5986c798d2049a86394a2be4d4954dc1a64297a3124e963)
(ke 5 8 0x31ab795f28e5dda51991352647c86927413aa3b023244ed63)))
(ke 5 11 0xbd0e71e63584a8bd1f2ca8a50409ad63c57da526a448c10b71565e8d658c4e8c0999294b9))))
(br 197
(br 124
(br 204
(ke 5 7 0x738f71e631e2cc3eada2763e977714d68a5acad4995)
(br 117
(ke 3 4 0x35aa38a3aeed2965)
(br 216
(ke 4 6 0x34b5226c7083855f2cc9504797a3e8c1)
(br 121
(ke 3 3 0x11e57b66ca92a3e98d)
(ke 5 9 0x5987d0e10e1634a761c4e85995e24c558b59a60b357cb5b1a31a2acc3936738518a39662acf7)))))
(br 117
(ke 5 9 0xc9166ca8bd0d2aded68dc8dcb5ac094a2cc8114a5b8599923059951cc48ccb0619e55cb78b99875dd35)
(br 121
(ke 4 9 0x38a2ded29992ccd2995312366b29772d629593)
(br 115
(ke 5 8 0xcc8a3868ad69f8bb94a1b151c6056b77ccca7e322d99892ee9f8c1b32bf9660b35dcc1)
(ke 5 8 0x1472d65990f04c8cf51c33e13e5957f51cb30b6b5acc8e8b02a39894fc30e2ad995dcf7)))))
(br 242
(br 198
(ke 3 2 0x13b3e45ad89)
(br 210
(ke 5 7 0x3e56b07bad6c487396b4d4c79771b95fcd4b021776cd8709f1875dd931873e547)
(br 204
(ke 5 8 0xbdb5abf98916563d4b0bfa965289d03eaca4ed371172ee2fe5dc7c96551d87)
(ke 4 6 0x99344990720da70b5a35a27ec7b124d581))))
(br 95
(br 175
(ke 4 5 0x1ced28b5a7e738b70e73e58d)
(ke 5 10 0x33c5bad645c878619d627e302b59ce30e1224f8af3dc27c691ce12a70827c6d3ad8111725d47))
(br 155
(ke 5 11 0x1ab1776646056b4fccf9ce2bc1ced287453f0e73e58d57c5ac594f32c62bccf16b46c5acc49ee43c4eceb)
(br 71
(br 200
(ke 4 5 0x1932bed28b5b1a27ec087c93f1b35dd99)
(ke 5 8 0xc99ab5bc28ec3b3e30667d4b27e30ec790f07c9ab27ec68624f91b3356c698f6955f))
(br 239
(br 47
(br 204
(ke 4 7 0xbbaee9a9b932a63cc484fa760da3e565)
(ke 5 8 0x1916a4dc98933ea398f1915adad26ac08c39472be4f8af9cead89ab2632a624c79f2d28b598f15f6258d))
(ke 5 8 0x1352ee31e5bc67a8e2ca9f8788cf2446d05729427c5293230d6d13f2bc3cd5f))
(ke 0 0 0x0))))))))))
(br 200
(br 175
(ke 0 0 0x0)
(br 177
(ke 1 0 0xfb)
(br 192
(br 171
(ke 5 7 0x32a9d8bbb1e759f6ca8e70fb5dcdca8e19e6556b16b17763c2d4c111b6cd65)
(br 99
(ke 3 5 0xe734c264fb2cc798f5)
(ke 5 8 0x34c3444a9e60eb10a598214b334c304fb1e68d993214738b519362c7d85a9e63d4ab)))
(ke 0 0 0x0))))
(br 204
(br 192
(br 163
(br 178
(ke 4 4 0xc39af1564cb1e62cad9663e863ded1af74495)
(br 173
(ke 5 5 0x59932bb8e773cbfb4adc8294996b40da5283dc99275d1)
(ke 5 5 0x698eb1ce1f6e89b93ada531e1ad2cc69cd6b4a63d6d)))
(br 171
(ke 5 8 0x1d13720852dd6513b65419eb2b1e2ca63d770b79b313e758993059b19e1cec78275d15dd35)
(br 173
(ke 4 6 0x1b960c6b44296e39d65312d9873cb797f2dd3b)
(ke 5 8 0x33d935b535624e89852c66b4745355dc27c624cf1ce615651351d52ce62c64ded5958f))))
(br 165
(ke 5 8 0x1562944283d43d5352ac4d5875dc6483685c9ea63c679851b5b3192b28738f722e5955b)
(ke 5 7 0x5088518f254156498da3241b55b16f0eb1ce59a6a3255b0ab63d6d)))
(br 192
(br 163
(br 173
(br 99
(ke 1 0 0xe7)
(br 115
(ke 3 3 0x4f89309f34c5acab)
(br 123
(ke 5 6 0x27db91323863d9663265582cd8713ecf97f694d7a3613a13a78827cf1255d1)
(ke 4 6 0x3a57f2cc9f12617a2cc5fa362dceb))))
(br 171
(ke 5 7 0x33c6085eb4a5cade744284bf274eb062ceb34d1b0c11a67d8694c71e2274e7)
(br 181
(ke 3 2 0xf4b725999e62cf5)
(br 182
(ke 5 7 0x27edc9852ca16ae88b78b2b0ee78c59655fc5947b8fb1653ada7)
(ke 5 8 0x31e7998b0fb316698c5b2630e6e4c597f2cc3366a56f18e2e464cab2cc758c99821b964ccf62daf)))))
(br 173
(br 181
(ke 5 8 0x5da7e61c608d339cb716634c788b795617e2e6598598bf2ad1b26e0739665dcf133cf7)
(ke 5 7 0x19e8d8cf46cb7061a36c1859a2ed983c4b79d619b2dcf71ce9d83ac66cb76cd65))
(br 177
(ke 5 5 0x9a93b2d62ac4d4c798b594cf3dc30cb28558b75dd0f)
(br 181
(ke 4 5 0xaf09523ce734c39cc10c31825dcfb)
(br 165
(br 154
(ke 5 8 0x30ac4b2659cc18dc993182c78dc8d359c9bace7bb1260ccf0cf5ccab82ce4eba262577)
(br 82
(ke 3 3 0x33d6717763d1d)
(br 178
(br 199
(ke 5 7 0x7d96730a12a8d8d7879b0a30a8dbd20b5615a9067b5ec4833c33cf36bd8b)
(ke 4 6 0x18b2cc172c9b1659cf333c62ce7))
(ke 2 2 0x1e655d77))))
(br 154
(ke 5 6 0xc31a6878529f61e266ceb0c109d3acca98f39c3c577)
(ke 4 5 0xb7b36594619f639d8f075aca33db316511b63d77)))))))
(ke 5 8 0xf738259c5994a9fb1e69c56cc757c3451b0a552c1f6af95b3558d)))))
(br 176
(br 198
(br 157
(br 159
(br 125
(br 82
(ke 3 3 0x29d891ce598ab)
(ke 5 9 0x29c354b31664c8d50991264e8813145585946d13a2ac464559aa5f8c289d13e5c8598812ca354cd))
(br 123
(ke 5 6 0xe290d14e2d65f8b7685910d085bad669b161732ad670ab17e1722dcd309d28daf)
(br 121
(ke 4 5 0x1b364423cc51ce599aa4e8b76bc62567)
(ke 5 8 0x5bb5e17e34259b2216727c2ccb75cc37e4e8bb6cc274c8ae65982fc2dcb5966868d593a41856cb734ce7))))
(br 173
(br 123
(ke 4 5 0x658ab204c55acbf14a19f73c6856f27c6bcb7)
(ke 5 8 0xb72fe2fd991a615f2fe16ed5a1a7396302ccb71c32e64f8d29ce75849873b421ce5b9a64e917))
(br 169
(ke 4 5 0x17eb993e75860c9d39cc78274a719927cf3)
(ke 5 5 0xd99f2274c31a67388cb4253b1e4a8498d36cceb1a1081464fb))))
(br 155
(br 78
(br 169
(ke 4 4 0xf3714cd1722fceb07c9ce3ad89)
(ke 5 7 0x7996b306e28cc8b939c7d9a957da10d0ad66a4c09f20f32cc39d5f13f3ed89))
(ke 5 7 0xd4881664c2a22332d996e27c678c357cc1840ad61e633d53))
(br 165
(br 169
(ke 5 9 0x8f1ab64ce70a71ab31ec29e630a24cc191ec790f09d0f3196c385985396a6993e758af98f3e4334cf)
(br 175
(br 78
(ke 5 7 0x30c6ccf91864d8b91812fe599ce32c35412e499ce3e4d30b3714d5a7e366684c1b0a1667c8614b329cf3)
(br 134
(ke 4 6 0x34cfb12e5fcb30b334ce719616a2bcc3)
(ke 5 7 0x9f98514a6843544fb0e7982bcf314a166619f6264c48a5714888598d11f6d083eca53e56d)))
(br 217
(ke 4 6 0xb53cc3dccc8f333c4fcb329e73861b1e32d0d)
(br 136
(ke 4 5 0xc793f39c30e739d633c334f3)
(ke 5 8 0x738e11861f26ace7244708b9b52c78c0b0622e37e798ef93f2cd6d02accf63ccd)))))
(br 181
(br 125
(br 115
(ke 4 5 0x4344e922294c50b313a4d84e972093644bf)
(ke 5 5 0x8687b0bf3e431e559aa0c53e46a9e616664c75cc7ae63cd65))
(br 123
(ke 5 7 0x1891ce2dc6b41ce59b4260459d65644354d31462ce5b8b218b2cd910b729d73)
(br 105
(ke 4 5 0x4e84a85c93a56c9d091434b30f9314e7)
(br 124
(ke 4 6 0x1562e64e8c0b8a4e9673cc5f8cf)
(br 103
(ke 3 5 0x8139cb32ce166868e1)
(br 115
(ke 5 6 0x14a342c58c509519124c6441a49b0d090a48966868c4af66459930a19124d8b0914349d)
(ke 3 3 0x191594599912bcd5)))))))
(br 175
(br 121
(ke 5 7 0x1a3714b76442dcf93123549d0d50f91aa6249d6ac352bd8595876accd)
(ke 5 6 0x1ec2fc2fd0d0359662fc9d2dc2cc93176d982ed1b5cc6cc63c9f34cfb))
(ke 5 7 0x1872e631ed098f64c912cc951aad98699733150d39c6cc61dab2e6644f3))))))
(br 134
(br 210
(br 163
(br 115
(br 195
(ke 4 6 0xab06727c5fb2610a2fec991e1b36acb717f5acb3)
(ke 5 6 0x2fceb0b331e1ecb3126bf85cd7f2ac5fcc99852bd4b))
(br 123
(br 185
(ke 4 7 0x1cf5b4689f25ac64cad8f96b42fc679aa32c5ad77)
(ke 5 7 0x2fe31ec384faee599a30d598f61c49b2634263c65428c66bc65acb3685930a368d6f))
(ke 5 8 0xa32e65f82de3197e598852dcb78a707caded68c9aee1ad64c5fcb7b8635a39e60ae6366c393e758cf)))
(br 167
(ke 4 5 0xe763cc4b563acc4b029a96b)
(br 165
(ke 4 6 0x22e24cd31ce32c6cc698d59f632cb31ab34256cc3)
(br 157
(br 115
(ke 4 5 0x6996b6042cd7f326ad9a1)
(ke 5 6 0x16f1952de758b79f60f924c5dceb6ac30c2dcf70eb1962dc659d66993e45d5b))
(ke 3 3 0x3e58f6adab2c6bb95b)))))
(br 144
(br 163
(br 123
(ke 4 5 0x2bcb32744b8cb6546547d)
(ke 5 7 0x6684eb0a19ad69d6332d48c385504cb32132c39d626ce71662fc638cb27595))
(br 165
(ke 4 4 0x1f66189f9ceaf863c63cc33ad65)
(br 169
(ke 0 0 0x0)
(br 167
(ke 2 1 0x61d65)
(br 171
(ke 2 2 0x24c738d3)
(br 159
(br 117
(ke 4 5 0x6cc9913e33d6516563c5cd77)
(br 125
(ke 5 6 0x1ab24c4fabe6495f1ceb2855aee63c09b39d650cd2ad6b)
(ke 5 8 0x1361772cc5cc9b2dc9715e2ec63cb99363662bc4db567382cd6531c12a7b99e09b3dcd3)))
(ke 1 0 0xf7)))))))
(br 120
(br 194
(ke 3 3 0xd093a1864c8b5)
(br 192
(ke 2 1 0x27589)
(br 202
(ke 5 6 0x3247593e13e738bbaae1ce3ad3b0eb01f4992cce74fd99)
(ke 5 8 0x39d47276d09532eeb68c90d0922334a398f2653b27e52da1192b68b6a6a62599))))
(br 192
(br 78
(ke 4 6 0x1353a21f227e9a95f39a7c8d2ca989)
(br 159
(br 178
(ke 5 7 0x16b0711d64a8852dcc296b244b36cc0e77b467b66c7839c930214b3255110b35ad93)
(ke 5 7 0x1af3dd730eb34c7d8e74ec1ab2dce757c3761ce59ab66556b))
(ke 5 6 0xc99953ac7cb5a614ab8b29d6d79ce3dd5b069ab63055f4ec3e4c28739851367cb1e2b63ad115954b)))
(br 159
(br 117
(ke 5 6 0x27db30b75cd471652644e8852cce70a71910e75ccb313a9d86ccb313a61d77)
(br 125
(br 163
(ke 4 8 0x13a314d51923e89b0c93347096628c25cbf)
(ke 5 7 0x3856519a6fd6b1a65389f1562bc2eeec8369aa5fa7609d5ac2d624c99594e7))
(br 115
(ke 5 8 0xd30d363c254b6995154428bb82a8856847d2641744284287d264912cc26c09962d952cc9d)
(ke 5 6 0x4cada2742742dc9913e594992cc9104c96633c7d0558b7684cd))))
(br 163
(br 117
(ke 5 9 0x16f154b317e4c8265a93046a4708d4b5a0c12cd6d21439c3698a0892dc24cb333416eca8654bf27c9d)
(br 103
(ke 1 0 0xe7)
(br 123
(ke 5 7 0x1a12156d32a16d2cc3546289f2cc5f90a4c9220996540b3265952449d08909309315659b42354cd)
(ke 5 10 0x6084e8972fc0bf224ab39c10a3549f16521587195274e70fb2fc5fcc72de598cb))))
(ke 5 10 0x63cbbaae384b691145cc18c90d49ce08f39ded63d652d6296ad816ead9d617e7d85b9ee39d3b)))))))
(br 182
(br 125
(br 159
(br 204
(br 178
(ke 3 3 0x215871b4668c1)
(ke 5 9 0x5ccc39a6608ab1723358f0a73163865cc9f1aa59866992a381aa4fae61826e464b223353b))
(br 228
(ke 3 4 0x69c4fb5a368cd)
(br 216
(ke 4 4 0x16636ba2a387cabe276594c9)
(br 246
(ke 4 4 0x3029d98f6e5471ab302af965)
(br 102
(ke 1 0 0xc9)
(ke 5 8 0x9927c528dad68bd0a53e42bed59654846acb29a90b28dc972c796b0b91b92f5470c8aca51cab604b5))))))
(br 171
(ke 5 8 0x185192ccb4265434d8f2ee296b282fd910bd18217e7cb4a0d351cc7b0234a645994ec60535)
(br 163
(br 204
(ke 5 8 0x61cf95cd6f1735fc3546697e5985ddad07d3e4ca8b7b42d28304d30e194e59b1e1f2304c9)
(br 192
(ke 5 6 0x1b41ad724992f40a7304bd30a758b37449961c5f85a982294f9)
(ke 5 6 0x16f322b7b5ad08c38b59a61822fda36143ccb9aee2de2d639d871871f4f9)))
(ke 2 1 0x18157d65))))
(br 197
(br 159
(br 117
(ke 3 2 0x69ae6c09ce24cb3)
(ke 5 7 0x5bcd32d62be085665a139c30a1ced68f96040812cc852d6e1956598689323e4f766547))
(br 169
(ke 4 6 0xc29936c5ab1b923230aa5b3230443d63)
(br 157
(ke 4 6 0xd31a51567c8c29a6b785995e798c10f31a6604f7)
(br 171
(ke 4 5 0x3e4a38f934ce703057351ceb060b3260535)
(br 163
(br 192
(ke 5 6 0x2f4f30b339c1ce598c393e758ccb72d29d172d870bd304f9)
(br 204
(ke 5 9 0x52c3dcd31aa5945cd6f2ccf3684738608cab0e758c3aee1a561cf9)
(ke 5 9 0x2ee296d08c90f311931e7b83cca7166b7b5ac28b7aee3ac52ce70578da30461c7d3e5a5)))
(ke 3 3 0x33257cc29a1))))))
(br 98
(br 102
(ke 4 5 0xd094a14a409d60d2294f7036b32294f3)
(br 90
(br 124
(ke 5 9 0x730f21b5a90f71d630279b4a08f6a4ad98751cb595f15b4eda51f439d2105dda551c61ce28fa4d5b1)
(ke 4 5 0x6d26a1c8991920eb69481))
(br 204
(ke 5 7 0x372296d094a1d6408da4fc4fca394b6947f0da1665dca5166369a556c1b4a593f61c7d)
(br 144
(ke 3 5 0x186758da6947b8e7)
(ke 5 7 0x2f4c9ab652ca787581f5871a35fcf951da506d1a20da5e93506d027c7d51da53e581)))))
(br 242
(br 165
(ke 4 8 0x5fd9f1e6d3b0ea3888b260b95fda131254c60583)
(br 169
(ke 0 0 0x0)
(ke 5 7 0x645811f256d8161c5bc35587665470c4b5a312688b2a420dacca7e15b1d65dc61ce70ad9871f4f951da5)))
(br 163
(br 204
(ke 5 8 0x14a6849913e294798da1a652c73836b0e3e83e4ad9a11f5a508134a0da7999a0fa334d5)
(br 195
(ke 4 6 0xa717edfb020eb6046d1aa2b61aac282f5b93e5a5)
(ke 5 6 0x1f4c29b11b13ad6f29626a0fa7c85a97a1f22f46e5856941d6788f31b581)))
(br 169
(ke 2 2 0x614b1999)
(ke 5 9 0x3ac4eda163d6516e738cc8bf5ac7b86ad5f2d6594cc9e69f8684e718757c69c6855f3cc57d8352c69d35)))))))
(br 102
(br 214
(br 210
(br 165
(ke 4 7 0x56c79b3264cc787bb1613e2bd730a761547)
(ke 5 9 0x798f212e5791b0f3122558810cf326349667b87b91b3ac4ec1569d96b3dd5b26e1d657d4f))
(br 144
(ke 5 11 0x10217ea396e7985298e33cb33163153f16f2f6332a595e58c52d0f02953b2d6192665654fcfb)
(br 204
(br 112
(ke 5 7 0xb34ec2ad6b1667b875ae6bb84097705f9669d9f69f833d8f52c3ad53)
(br 140
(ke 4 4 0x5284fa224493e758f7684224c9)
(br 98
(ke 5 8 0x14a51c1f427c910b9a7651ca594ad0852a2215e27e4f9472ccbb9ee3ec2dceb0ab0eb2dd5b15329481)
(ke 1 0 0x81))))
(ke 3 3 0x28e3245e54b51da1))))
(br 230
(br 178
(ke 2 1 0x65485)
(br 202
(ke 5 10 0x1195dc12e6a83c96f694b318a7581c259b327b8cc9f6a3890a9e1663ac4f8f31993dd3b)
(br 210
(ke 5 10 0x15b0eb4ec3543ec615bf68411ec2ba2a38adad61a10659e6c88e119611e7b966c38b79f6a387daae4dd77)
(ke 4 6 0x24237262d3b28eccb7e74466577))))
(br 194
(br 144
(ke 5 6 0xc39d63ec4e8d218b3ac5590214727e408c39c91a4f3)
(br 120
(ke 2 2 0x2eed0869)
(br 228
(ke 3 4 0x18f306355a551caf953)
(br 121
(ke 4 4 0x33227ebbb32d98a98bbb4a27d87)
(ke 5 7 0x28e5dca9b322a6c39d62760bf66455a8e15f52cc33ec4ec51cb5b4a5dcf7)))))
(br 202
(br 159
(ke 4 5 0x3acb28c39e632444ad63cd8759423261d735dd99)
(ke 5 8 0x758bf1212cc6587584f9667b8bb9f6c38b18f71d69d94f))
(br 210
(ke 5 8 0x1ee33c7584fb42345472d63cc7d92135e798f723cb584f8f3345475dc17abb8eb3323dd3b)
(ke 5 9 0x1913ac7b8fb1d62ac810b310ac3888972166488a38c30813ac7984089d8eb2cce122599))))))
(br 94
(br 214
(br 144
(br 125
(ke 5 6 0x1631824f8f3126c496f1ab6053b1955953f16516f6056b)
(br 123
(ke 5 7 0x6bcad8ad94a9d8ad9375ac2f218ad4ade1322958151c24d8b51cc498f3065ad4f)
(br 117
(ke 3 3 0x1b5474fcc0a96d28c1)
(ke 5 11 0x17630c348ab214214a38ce28e4b8b515e598a38369af4fc302a3b4a799631820b54fc7984fcf3604d3))))
(br 90
(br 192
(br 62
(ke 5 8 0x28e52c9f8d33cc316fa834cf31b5890fb1ee1c834d470f74fdb91a508f624f9)
(ke 5 6 0x6244286d2f2738f313731275862485060a8e389f620823c3ecaf18b3dc3dd63624a5))
(ke 0 0 0x0))
(br 210
(br 165
(ke 5 8 0x6855f07b97930a5cd472e41f2ad973316dca8e4443e58f60471589)
(br 157
(ke 5 7 0x179794ca81a4f96043cc7bb261d613e698bc8c50c5604f756cbd963)
(br 163
(ke 5 7 0x5e42f279b2a32a7b8eb179794824eb3e4d315ebc94f0f93dcad9f2cf98b72c5ccc59d661468d776e581)
(ke 0 0 0x0))))
(br 246
(ke 5 6 0x14a14aa38f91d151c75a223e41f638932368b28c11c5b91323e485)
(br 234
(br 163
(br 197
(ke 4 5 0x1ee3e49f8c10eb1f2c7979)
(ke 5 5 0x6d2ac47b1e1821d636af21f22f236855b1e7d8d3594f31b47c84286d294b3))
(ke 5 6 0x13b39c7bab652c33cad87d98f4fd5f14b0f963c9b8d9a7eb294f))
(ke 3 4 0x9d96b62488947))))))
(br 144
(ke 5 7 0xa52d6296d28b7a7e3ad950a56253b0e71816954713f3ec7586d1320825ab022e565)
(br 192
(br 178
(ke 5 5 0x7105a31226cfb3e43047cb16429473ac3ad8f091132798428993ec6d)
(br 196
(ke 2 1 0x9d56da5)
(ke 5 8 0x1831d963c222a396b2ee34b4a2ee13a31e36b4a6a4f971417751cf709d4fca782753b3e59505998f51db9)))
(br 92
(ke 4 6 0x614e882cd5b62416e73b924e989189215a1)
(br 72
(ke 5 7 0x758e70fb1ceaba761ce3154f2961d65dd9561c369851c968547)
(ke 5 9 0xeb2eec3a8e1eead8f929e6840f35dc758f961d4729635e3154f1a5a9))))))
(ke 0 0 0x0))))))
(br 178
(br 144
(br 102
(br 125
(ke 4 4 0x49a7e30d5f0c718624d4b)
(br 135
(ke 2 2 0x296678eb)
(br 103
(ke 3 3 0xc1a7e5793f19952cf3)
(br 121
(br 159
(ke 5 6 0x18e2e5a10c91265784795f2dc24ca395609331c4f8b70a12ad91)
(ke 4 5 0xccade5784792e4796657b0ea38664d095e27d4b))
(ke 5 5 0xad96e519531724f92628e53cb761c27c24d471922e64dc2ccbf2dd3f)))))
(br 134
(br 125
(ke 5 8 0xaf18f23c738c163cbb99327c6855f52c9d869d5f049b665ccc99ce2ad3f)
(br 123
(br 163
(ke 4 6 0x28d77136598bb93f5cdd56541932e6d090a664b9)
(ke 5 8 0x3029b864cb930213ed0972172c0ab61a40b356cb71f46846056b26d3f))
(br 135
(ke 1 0 0xe7)
(br 117
(ke 5 7 0x302c18c1ab69f89f89f3429d84fce731ea58c398f54c1f4214b92f22dec883e8b966547)
(br 192
(ke 4 4 0xb352c214c890a498d99832dd3f)
(br 92
(ke 5 5 0xcc8448fa2545530e62a9e5cc956342ac4fcb3215a1)
(ke 5 9 0x1553f754c68cc94b30eb68d30598aa5b4af18751c9f96631c28e5995e2f44fcbb1f45ecc3)))))))
(br 94
(br 188
(ke 5 6 0x58d532767daae6058b18ea396d0850c5a8ede9572e41a658dad2da3054b)
(br 208
(br 92
(ke 4 5 0x225bd0fa739571f6408c38f735a4296d)
(ke 5 6 0x18b26c855cc798eb18130c4118b2deb6a6e6d4c599d4fd574dc39d4f0f331dbd0c75b47d))
(br 182
(ke 3 5 0x16e6253f5bcc5953)
(br 202
(ke 3 4 0x15329e0eb53dad5bd81)
(br 206
(ke 2 2 0x30e56dbd)
(br 222
(br 92
(ke 2 1 0x3487d)
(ke 5 9 0x12a1b43dc711e69b89f98e3dc7d8eb4dc156a78eb624798d254c31d4707caae1d6a794718754c7d))
(ke 5 8 0x35e5fca3864c6d1f2c587bab61f62ccb93163167590a6ccc78f34dca38a38eb62c6d73581)))))))
(ke 5 11 0x2fc7395b05c9e633d6f18931d5f3329f84fc3e9722ac64a9618e5bd4f14b54d6d))))
(br 204
(br 142
(br 121
(br 169
(ke 2 2 0x1f22658f)
(br 159
(ke 4 4 0x18a42b12d99a10b90b72ad43)
(ke 5 9 0x1565ec644b5ade18614e5991b06f2e44f8af3066fcb30a919a18d624b933c930cd172d0a961722bd3b)))
(br 123
(br 102
(ke 1 0 0x187)
(br 98
(ke 2 1 0xc7947)
(br 159
(ke 3 4 0x2ccb91824286d)
(br 157
(ke 1 0 0xbf)
(br 155
(ke 3 3 0x4799e26433cc1)
(br 66
(ke 5 11 0x2e4cf3421961665cb1e0c7b225cd6f2cc4d9822ac2ccbf15219e2fd790b7966304b69792e547)
(ke 3 3 0x1b4cb17233d4b)))))))
(br 117
(br 163
(ke 4 6 0xc08cf32c434bf0cd314598c1)
(ke 5 7 0x16f63cd78c8adea1861a6e1cea5830c4fb1e2965bc304bf324324cf54c52d3f))
(br 115
(br 66
(ke 4 5 0x28651cb334d8933c5b53f2e423cc11471824fcbf)
(ke 5 6 0x2ee6bc2cd8f26e31cb34fcb31022a98d2649f98a07b27e62972137154c1))
(ke 3 3 0x7c97e539f230485)))))
(br 134
(br 192
(br 165
(ke 5 5 0x10f22e7089363c254ab15e4fc7b31e7384f862ce763c85)
(ke 5 8 0x32673b5e61c37673b361ceb5a7e43c36a4dc851b37b557))
(br 188
(br 163
(ke 5 7 0xbf2ccb7126d999327ceb0b3172334f704c8b92cce70bf5cc64ccf)
(ke 5 9 0x18f2ee3ad3713739c172738739864d98552c52d5b0bf1776bd3b))
(br 163
(br 115
(ke 5 5 0x13f1b4b315e132628552549f0952e49117227e5b8bf0b32ac85)
(ke 5 6 0xcb4fcb327c49a862ccb989b2dc2ccbf13f095304cf))
(br 196
(br 159
(ke 5 7 0x5ccc18cf18d5ac6a8852e537166264e71d51f4634e10d317633c599833ad5b)
(ke 4 7 0x2e66e4d78d99af2cc4ab4212a75b1aa1937))
(br 117
(ke 5 7 0x2dce719e35e5c9764a9ce12a618b999ea18c7aae16630d4b)
(br 115
(ke 5 8 0x31e5993f09f34c5589b0852cd3f56cc196b4fc60c9fb1e166d7860cb35dc35e5c99ea1856cb9a7e55d37)
(ke 0 0 0x0)))))))
(br 102
(br 173
(ke 5 6 0x17227e4f8b72fc51c9f19ebc9d628e0b9166a599e5acf7)
(br 159
(ke 4 5 0x1722cc5bcb330e5c849a6e1472cc2ccc92acf3)
(br 188
(br 117
(ke 4 5 0x13755c4789f6754b05ca963f8a389f0f352d87)
(br 75
(ke 4 6 0x79a6ebbb1e15e3ddaf19e43c204fb)
(br 163
(ke 5 8 0x558bf2ac4f8b918b296478852cc52c679873cc2fcfb)
(ke 5 9 0xab99e13e16623c4f83d99e408d6b42559ee3ec152679853cd4b))))
(ke 5 6 0x14e5bd472ae2dea18c5aa67589f50ca384dc975bc6785c94b2bcf3))))
(br 182
(br 54
(br 159
(ke 4 5 0xb3314f352c6256b0b351c61d8f)
(br 163
(br 188
(ke 3 4 0x15319e3aca18d3)
(ke 5 8 0x191026cd33059b2e661ca597733c5cd8f30e2f661c4c8d52fcb79661aa15e678c70b32ac1e6c398a2fc5b))
(br 157
(ke 1 0 0xbf)
(br 169
(ke 2 1 0x18f52d11)
(br 171
(ke 2 1 0xc339d43)
(ke 5 8 0x33cab1822f21d6889e65dcd095667b7e1822ad0f52c5ccc8b1e1661aa67855982b587382cda133d5b))))))
(br 198
(ke 5 7 0xad9631a152ca18b1a7e27e50c33c6aa96598cd9572a6c78c5)
(br 62
(br 159
(ke 3 3 0x15b604e71a63cd87)
(br 165
(ke 3 2 0x3250f2cded)
(br 157
(ke 3 4 0x2cc758649f22056f)
(ke 5 9 0x5cc2e4d52eece96f50c31e5996f1bd33d19064aee1d6de8b79f2c388caae302ad85bd4719e56d53))))
(br 98
(ke 2 2 0x1ce5c8eb)
(ke 5 10 0x1aa17235454a86102a38b7966d09e639c678c58b33ad472a61723ad432142e54b0eb3426f53f)))))
(ke 0 0 0x0)))))
(br 192
(br 134
(br 159
(br 125
(ke 3 3 0x57d5f24cc796b)
(br 105
(ke 5 8 0x2fe61d1115b1ee5b95f0f7322c78cd8558b739d6b2362b66cceb)
(ke 5 7 0xcf12ac7867ad65585196e2cc222c98c999124c5d8255911ab56cb339c0c52dc2dd5b60ceb)))
(br 157
(ke 4 4 0xd9b42bf96ead8abad61ce6855f)
(br 165
(br 208
(ke 5 8 0x2acd33261a62cc9345c618bc9170c11eee184749364d8f0d39f6af863cd31933dc23c64c7b2bce7)
(br 217
(ke 5 7 0x23cf930c7b8eb63c34d5f0f730e31e6988895e17963cad98523ce7)
(ke 5 7 0x7582acf712e7c8f734c7c985182619f61a675b1e15e61c34ec18c2b26c78c291134ce7)))
(ke 3 4 0x60ccf2ae186758e7))))
(br 142
(br 155
(br 171
(ke 2 1 0x304e7)
(br 117
(ke 3 4 0xc31e66785a986a58b7)
(ke 5 8 0x5b85989306b2ddb33cc1ceb5ab611e166166c78e73dcb31866bc46ccf18f4fc1ee4fcbd6842cd853cd4b)))
(br 159
(ke 5 8 0xa93ccb598e2d5b50598f331da732259c52ccf30a59d5f31c59cbd0c7a962dcc53cc3d4598c534d1b)
(br 157
(ke 2 1 0x17f51d6f)
(br 171
(ke 2 2 0x31c758e7)
(br 173
(ke 1 0 0x14b)
(br 183
(ke 3 3 0x1af3167b8eb)
(br 99
(ke 4 6 0x2bcd09e68d8d30f3684cf52c6086985998552ce7)
(br 141
(ke 5 7 0x10abcb3617934cc9810a7cbda59b2228e684cf62c68467b1e0f363d670bd6154b)
(ke 4 4 0x3dc738c999e3dca39a133d4b)))))))))
(br 94
(br 222
(br 163
(ke 5 7 0xb78ec87d946c783dd8f62cd78ab30eb78429720fa8d9661562e579)
(ke 5 9 0xb339c4dc3169bb4214e60d3711b62cf363c3167b8e721e66d6b53c3dd3b0e70d098f4dcfb1373ad57))
(br 246
(br 199
(ke 4 5 0x798854fcc58c5a9616a9bbd226e62dd9)
(br 163
(ke 4 6 0xd685585b46d46cab6bdf32966b58b0392e4b3)
(br 91
(ke 4 3 0x1573cc75a9e5487116d1f53f)
(br 181
(ke 3 5 0x18b3dd9b34255c9d93f)
(br 73
(ke 5 8 0x3a21a73cc52d5f2cc62d3b0a794b3cd3718b734b398552cad9571574edb3)
(ke 5 7 0x13b6ada752cf34dc3886985c9f613236b762962e49b93f2cc4fc1c4214b352d6d))))))
(br 182
(ke 5 7 0x558a594716331e8d8f9704f29a169c52dd11f52e605)
(br 214
(br 90
(ke 4 7 0x18f3e44c96b4dc55863d4b62c5bd47)
(br 66
(ke 5 11 0xd79b5684c9acea597914b56c3dd3b03eda91c53f0d78d9926a5b162f231e5e46551c0e4b9)
(br 163
(ke 3 3 0x62cb331e5e5d5)
(br 167
(ke 4 6 0xd7b1636a6a5a109330e465a13cc6d0912dc34d6b)
(ke 5 9 0x59c6fc3e4931cf1cf5e4c9b423424dcc5b422363e58f132498daa593b11b11b1b55b)))))
(br 197
(ke 5 10 0x3cc3e4854dc312c79a11a68d966305a11f264c8552c17259a8e1f22ac52caf28e5a88d8799b34dceb)
(br 155
(ke 5 8 0x1f21b4678f71ce1d6628684b58f756cb30b32d4312a58a5b1e55cfb)
(ke 5 6 0xb5859b42296c78c7a8e52ca394f46c51d6f21423cb5)))))))
(br 182
(br 54
(br 141
(ke 5 7 0x1f26154b31e0f32cc75849b1656c9f1e62acd30f333d47)
(ke 5 7 0x69a9633c684c782acf351d6f6ace751c51cfb057a8e798dc9a14fc8886993f5acc7))
(br 124
(ke 4 6 0xb31f470451dbd31a8d8de9b951ca58fac58ab)
(br 104
(ke 4 6 0x19e56c5c987156798e74fc33d8b)
(ke 5 11 0xb57d44fdbd1ed1c15acc7a7e51c4454b0396e5f51476f42362e49fb7a684590a928e638fa1d12d585))))
(ke 0 0 0x0)))))
(br 196
(br 142
(br 54
(ke 5 8 0x1e60f3794eb860c79b668d90d24c53c59cb3a36e0a9650cb7859a1ac789b89ba9e50d6b)
(br 122
(ke 1 0 0xf9)
(br 161
(ke 4 4 0x16f39c598f334ca910d3ac85)
(br 165
(ke 3 4 0x18f13723c5cb1e5a9a1)
(ke 5 8 0x2be16ed387382d4f918333d4f4dc2fc5a85a96e2cc8513e2dcb9086859972429ce16a758549ab3cd3f)))))
(br 54
(ke 5 9 0x6ab4231ee08738eb1833842cce156ca79436841cea1859a7ec7a1a34213f3850d5ac43511)
(br 134
(br 106
(ke 5 7 0x1662bca150c57d5b0b69362bd3f0a199e07b11273a7e1ee39d5b2e40aa598bb4fce71f63dc99)
(br 80
(ke 5 5 0xb5850d8f764384384b72da42a7e2e4708ad89f9c24a866dbb50da1)
(br 93
(ke 4 3 0x9b9534dcb592a2c625543)
(br 74
(ke 5 5 0x1b34fcec92650ccf3b23527653f63c376cd866d4f6fd6b)
(ke 5 7 0x15f3845b9ee1d6708e70ab33cb90550eb3849905ca9e13f66c2cdaf50dbf)))))
(ke 4 4 0x3acf73446a9a103dc91354f9))))
(ke 5 6 0xd10da10242a3a2542650d50c9f9e63accd09f9e69b82d54346591)))))
(br 188
(br 169
(br 216
(ke 4 4 0x3150f1ce708798f91993ad6d)
(br 115
(ke 5 10 0x296b6869862c9d2e4af95b19e5cb561a6708c594a5b42759963417e23c798e163587)
(br 135
(ke 4 6 0x304678e10c993e3844991e1c224da7634eb)
(br 198
(br 103
(ke 2 2 0x12a69963)
(ke 5 10 0x30a11e32cb79851965bc9d30e7995f29c1664e85cc9d30e7593e1c25f81864783696f27c384bf3acd3))
(ke 3 3 0xf32947a96d)))))
(br 165
(br 134
(br 192
(ke 5 10 0xfb0b191e599f6304c30c313e7c811eaf9f6698f70c113a758af98516d68434d930c35dce7)
(br 182
(ke 4 4 0x64c7bb26bbb1a2ee685b1)
(ke 5 7 0x5dcaf8739631862ad631cebbb4a1f63ac57ce70619f62be73b4a5c823cf90d32cc7582555f39ce1)))
(br 94
(ke 3 3 0x34258d3767581)
(br 204
(ke 5 8 0x685f515673ab67d5471ab3c6bb8dab6839c9d6745fcb6b1a0c35dd63)
(ke 5 7 0x31a31aaf86a58d4dc4f8c331aaf8b1a6ec093a2ee604304c70cdb425589d18358d8b))))
(br 198
(ke 4 6 0x2cc8f2be5fcd31963dc34c4e89308f314eb)
(ke 5 7 0x35a7099513a3ac70a1a1c2738ca97ad28b78385870e757d0d073a1a5bc31d812f54719b28e57d6d))))
(br 192
(br 165
(br 124
(ke 3 2 0xb339c39cab)
(br 103
(ke 4 6 0x19d1563265595e368558a56845e8c1)
(br 117
(ke 2 1 0x79947)
(br 201
(ke 4 5 0x9f14adf9a7336738c399b34e79983)
(ke 5 8 0x7d84f9a60c12ac5794a5985997a738f30b33dc316af9a10b369c136738f566d85)))))
(br 167
(ke 5 8 0x3acd58f777c3e47b95621a608558a13d59b0c157c3e4758579e639d87)
(ke 5 7 0x608e734c2d4f30d33ed851f21f2c7abe5cc27cf510d3acc11a61d67ab36ab963)))
(br 204
(br 196
(br 173
(ke 4 6 0x5fa7654c6985f8b33dc18e2e4529667390d)
(ke 5 7 0xeb08539c34214ac69663d54b18d2e634c798c32642bca50ab2854b1b454d63))
(br 121
(ke 1 0 0x153)
(br 54
(ke 4 5 0x314758a9b1e58c21ea9b4254c7597752cb3)
(ke 5 5 0x172c598f3ac8f15b3ad8d2cc122c698a3162c6868bb9cea59532cc85))))
(br 169
(ke 3 2 0xde97662cd3)
(br 165
(ke 5 7 0x27cfb0294f71a6c68cb3dcb18d30b37246d3c46ad8b)
(ke 5 6 0x7bb365bcc3865875b1a1ce698b516678859ade7bab611756d63)))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube3_ : ClosedState 279 (0x2d000500000000000000000000000000000000, 0x1040001052003a00001000000000000000000000000000) :=
(br 172
(br 117
(br 102
(br 165
(br 178
(ke 5 8 0xa98ef5cc6099ec185caee2e6c784186098aceb3231e19e54d9334c2e57b)
(ke 5 9 0x1530cd9535e4c197f2eece85fd4718618e30d7709f54d7308693e29d9d5cc65d7b2c25e45e4b09776158f))
(br 189
(ke 5 8 0x17310d336458c29733fcb7aca608dfb3665cb29161fe13e5f9829d866d3b31e336b993a53c43543)
(br 183
(br 178
(ke 3 3 0x326ce982654305a1)
(br 78
(ke 4 6 0x14726e63c9d830c8351c9b997276e78315976659d)
(ke 5 8 0x13b35629463d970b690a2667fb9e10a47b3a29ed19610bd5dcc1)))
(ke 4 6 0xcb2f265aa663c63c9f0bd5dc5dd73))))
(br 100
(br 78
(br 206
(ke 5 7 0x23c5086f4ecc51975d4a185d4c50bb9535d4a14dc2866589f18e2765fb261423154b)
(br 157
(ke 4 5 0x3bd43142314b08284ed0f35f56f)
(br 185
(ke 4 5 0x1332ea50c2857d17d59c2f4c5)
(ke 5 7 0x2661972cebe9861e6ba96e508c5286d597a0d7aa6ba97b29619350c509675f4cb))))
(br 94
(br 105
(ke 2 1 0xa5975)
(br 69
(ke 4 6 0x16f0c15d40d2608852953317e3ecba89b94250c63)
(br 33
(ke 4 6 0x7f88551ca1aea182518ba8ff2ec304c7)
(ke 5 7 0x5f553142ba96d1940b35bcb71cc6313616e998b30fb0692cc8509b8d2519fe0ca214c7))))
(br 118
(br 99
(ke 3 2 0x15ab2ace23c85)
(br 79
(ke 3 3 0xb39431333fc4cc8f)
(br 80
(ke 5 5 0xd28ba88b3044a8c12767f8458c14dc17e458c154c85)
(ke 5 7 0xff12a0954dcb71a5214d28a1aea3b95a12a5d8b78951655d48f08f08f047ade9b96e2ce23cbf14328c8b))))
(br 190
(ke 5 9 0x26634a34ca3942286658a1aea5946953b173196999820ba96665830c47b4a2cd3b1e4ad)
(ke 5 8 0x54ca12762e222c8518904cd992156d0508855b410ab68f2d295a0cb1822854726ede95aba99d)))))
(br 105
(br 192
(ke 5 6 0x32cc713b4345c8b327486851c9131c274738c2d29752e4bd15b584bd37a67430c738cf434c5)
(br 165
(br 94
(ke 3 4 0x67d9729e33c39d7f)
(br 86
(ke 4 3 0x15312665c9363c608c56f565)
(ke 5 6 0x24c658599ce628bcaa64f8a98c35cc4e89327c599ce2fa3b454c8d594c1)))
(br 186
(ke 5 8 0xbf899853b1ea983b4ad2b4768cb65c9d09d39cc10bf0c75fccb97a17a5ca8e34e51c6e4568bd54d4f)
(ke 3 2 0x7397d32d53))))
(br 101
(br 96
(br 165
(ke 5 6 0x13abeb1e10f5cc478a15f58f39c2e6be8b918ea385e58f18f5cd53)
(br 186
(br 163
(ke 5 8 0x15313e31e4f8ff65c18e7697d1e57319b09f31c830a52fc3b4be8c717d274e7)
(ke 4 6 0x39d7d1932fd3313363d532de0e754d4f))
(br 153
(ke 4 3 0x4fade618b99ce27d9319339d53)
(ke 5 6 0xb7b864f8e717b2fd7d1fe3b89f5bc5bd615cc6f5733fc3b452ade2debea8e18639d43))))
(br 94
(br 165
(ke 3 2 0x21e53c5f58f)
(br 78
(ke 5 8 0xb7972b9af639eb7850afa9d9750cdaea2a6b98cdade5f54709f0be93eba8bda1ea18509670e73154f)
(br 186
(ke 5 7 0x31e4fae6508deaf2314a71722644490aa3862a9e15321543)
(br 123
(ke 5 8 0x2145fae61469d9fe2fd7b1650a31e69dade4cca194f)
(ke 5 7 0x18e738b993b0a153d8110a0da1b4449fe2e5bd10abd96f)))))
(br 92
(ke 4 7 0x17532e39d7503caeaa194b4344689d)
(br 98
(br 60
(br 165
(ke 2 1 0x6f58f)
(br 167
(ke 3 3 0xba98e7696d)
(ke 5 8 0x73a1a7faf63fd0d5cca996f1a55853b15339d736045cd532f67f854cc75bc674ef51c54d43)))
(br 78
(ke 5 7 0x2ea4c85b8ba9865087f932c082cab654c995d43bc810c316eb783bcc352d9d)
(ke 5 8 0x4348129c518b714a34a5688d18411ea98ff061aea868b690d2046d05388b1754345d56d15499)))
(ke 5 8 0x9f6f431da51e4868f2284a19331324581165083ca1aa39435d427c868baa8621a4c8ba88b2849d)))))
(br 103
(br 186
(br 163
(br 92
(ke 2 1 0xe7214bd)
(br 98
(ke 3 3 0xcba1a1025e8ad)
(ke 5 10 0x18265c8112221a50cad1123025f8a72f42f4a50245532f4638a98b29fe6094217d54c638c117e294e7)))
(br 161
(ke 4 5 0x21a1af2f55319739c39c73b0663cbd0bd65d7d)
(br 98
(ke 4 6 0x498408519bd1246d2850d15a091124bd)
(ke 5 9 0xb295a1651ce608a53b4bb9362b44348914e136488518be99d244a10a307b64cc12f4434b9))))
(br 96
(ke 5 8 0xce813ebb97952d8f0beb32369420da498c990a5bd6516533a29c6856f10650cbd)
(br 192
(ke 5 6 0xa397a59ca118ea3862a9e4585183cd3729e5e9ee18a4342b5bd1b75f4b9)
(ke 4 5 0x2de5bcb294239cc50ce9373dcbd))))
(br 94
(br 96
(ke 3 3 0x35b265fca1)
(br 97
(ke 3 3 0xa593a0f6ba8c7)
(br 186
(ke 4 6 0x998f351c3cd5329e63943)
(br 69
(ke 4 4 0xc5142638a3862a9ec097b)
(ke 5 7 0xa79430bf4cc598b34dcb98264c764c3154b1812f665c132c098eca82e5bd5f49d)))))
(br 98
(br 182
(ke 4 4 0xcc972bfa76bd8ccb7abfa9615350d75)
(br 134
(br 165
(ke 2 2 0x1664e88f)
(br 186
(ke 5 9 0x68cc98498b351da728e2dcc78a38b35fc51cbf5cc23d530c72e2a781fc47b5e53d43)
(ke 4 6 0x30cbf16eb982dd734eca78de9435ec2fd93)))
(br 118
(br 186
(ke 5 6 0xb724450cb726c372a794a3c84d94f116508a789b11631c99)
(ke 4 9 0xbb2645b9930bb5ccbf88f6644582dc7931c5ecc1))
(br 78
(br 95
(ke 3 2 0xbfb26a9973)
(ke 5 8 0x1535d49b8c75d5770d39feb98499475fc2cd930c31661773fd731734ec2cd4760463c59860cbb5fd4b))
(ke 4 5 0x2961ee3fd813027f98f306cc953)))))
(ke 4 5 0x4cc5f93aa394f0b352cc1))))))))
(br 115
(br 96
(br 94
(br 201
(ke 5 9 0x2cc6589987f96632de532e68cb087f21d4b32c32cb315333d7d01948f07f284cb31c584658b334c1acfb)
(br 165
(ke 5 10 0x28463986d28ab089142de8fb19633a59830ca13e4355a1)
(br 89
(ke 3 3 0xbdb4267451d9f)
(br 171
(ke 5 6 0x15328465ccb2c22ee32cc70c716118e659775f41acfb)
(ke 5 7 0x1562485d99eba94235ea99372c226ecbaea68828e54d7517d50daf0c7684cb)))))
(br 118
(br 186
(br 98
(ke 4 6 0x244912ec558489422484c8a11e453ca5)
(ke 5 6 0x9915619642832c6d2841e4618cb23c6929411e65865a862849d091132214c7))
(br 165
(ke 5 7 0x9d13a54c63af2658ce9a2156326614cb2a6274a10bf9531cc294ab0a531cc5)
(br 171
(ke 5 6 0x294cb14731c68986284628629769b8bc9930bb5dd53)
(ke 5 8 0x55b2637abb8bb93ace85ddbd5f432d851852facf851c62933664314658628cb51cff17d2757b))))
(br 182
(br 70
(br 165
(ke 4 5 0xd49a169da130a5dd9917754c2eecc8cc99d69cab)
(ke 5 6 0x1a5684c282cd9964d3b2a62eed29a90852eecc97254d43))
(ke 5 8 0x52b7aa58f92ae2ae52852b2647afa0a591e658c510acc85959910a5f4ab13b13b314ff))
(br 190
(br 78
(br 101
(ke 4 6 0x58434a96704696f5790a58d2598349421de52d43)
(br 80
(ke 0 0 0x0)
(ke 5 8 0x34c999793821341322696637a70437aa5af25d46909926655c2cc30d7766416663aeace8618b92ee2cd43)))
(ke 5 7 0x16613224cab11e5299619723c52d79286678a58d325429666424d932ccd5))
(br 78
(br 165
(ke 4 4 0xc98c9af20cb5cd850ab0de6297630d77)
(br 171
(ke 4 4 0x16a77afe5dcbb10e628a398e698cb)
(br 186
(ke 4 5 0x16b2ee2f224d530cb125470b513e9b98e1af54d43)
(ke 5 7 0xab18e24c658bbaee5cc2cd934dc5dd8517330ad7b320b364d9f))))
(ke 5 7 0x18535ea99766aaae2f2d28ab90a3aa55d770558850d52d465a66c98d09830509aac29791a55dd4b))))))
(br 105
(br 124
(br 98
(ke 2 2 0x1c4b6879)
(br 94
(ke 5 6 0xc9afa63cf351ca5afa2eaa99362ac7d2862865b82ae4eafa478479435d4b9)
(ke 5 8 0xa9ada16e16e4e8ab855a9633ea995f23d7d02dc9d51ce089d15647a9613aa185aada234b9)))
(br 194
(ke 4 4 0x4ba968699d57c999472ccd5)
(br 208
(ke 4 6 0x1723150d18e2742968697214b17cbd2cc2ccd5)
(br 215
(ke 4 4 0x2a64ec8f2cc5785ca8653ccf)
(ke 5 8 0xb517228e52d7517235423c5c98a1225a99e14b5f414b23cbd33c8905598a17d5fcb325d93)))))
(br 123
(br 106
(ke 1 0 0x17b)
(br 103
(ke 4 6 0x10d1e65eafaa38bb85eafaa182f4b3286b594f)
(br 98
(br 187
(ke 4 5 0x5ec5d94728ed29af2e659812e7fb3a5b533)
(ke 5 6 0x1330f2558868c9ada5298133ab582bc7951c64d3307950cb3))
(ke 5 8 0x14316a5b4434a191a4dcb314a32c0cb2fa5289764c5ac5cc6757f51ca19665dcbd))))
(br 99
(br 103
(ke 4 6 0x2da3b46a85998a21a5c83cc619165e8af)
(br 89
(br 165
(ke 4 5 0xb98d0afebe96d2fe2fe23d9d3549d5dc43d93)
(ke 5 7 0x2ee5d4c986a93a3562fec99262ea5d854c9d4cc15f2e662a1a2e23545a8b927547))
(br 194
(ke 3 3 0x4e9aa2e497)
(br 187
(ke 5 7 0x2ea79851ca9aea52831457ada13a4ba9613a5d4bd1da5299d0a55b533)
(ke 5 7 0xbe8a397a5b54b3b4ef2da27c2f54f22c37a32ced1e41daba86ad795f49d)))))
(br 93
(br 106
(ke 5 6 0x14319d0bba86bdafabbb3a2eebf8ceb0aa596629650ccf)
(br 103
(ke 4 4 0xab2fabaad61ed372f45b4b9)
(br 98
(br 124
(ke 3 3 0x1612a62e56d)
(br 187
(ke 5 8 0x7913a33254c52aea332332a593326e3d83c83ca8652c2744dccc8de54d9d1e4992cc4dcb7)
(ke 4 4 0x4ca6e2e6ba8baa8613e2bd4b)))
(ke 1 0 0xbd))))
(ke 5 8 0xc2b56274b31a21a2049b066a966578c99960af2cccf1ab1931a2ba833cb32bd43))))))
(br 119
(br 103
(br 73
(ke 5 7 0x3345d8c0ad65d42b434ccd51c3154f0d5156a18e689baea31563)
(br 101
(ke 4 5 0x2ac609935bd4714353c1566088f304c29935f54b)
(br 80
(br 161
(ke 3 5 0x146608a51562ed7d)
(br 163
(ke 4 8 0x1ee1eec996f2ea6085696a2de66946146c18f3)
(br 167
(ke 3 3 0x30d753065196f)
(br 155
(ke 5 8 0x16a419750495e5632ae5d57d30416520c22cc3304ed0c11dace8b184596320ccd0a319a30cc5)
(ke 4 5 0x594b691e55c5dafa2fa638d5)))))
(ke 4 6 0xa30dab19064798216123cbe9a62ec5f543))))
(br 96
(br 157
(br 102
(ke 4 5 0x18627c58d8530d370832c2b78d5)
(br 106
(ke 4 4 0x1832de479970c308d2ad9d)
(ke 5 8 0x5942acb7b3a3fcbe89d5ec2acbeac658464d6f32c33658cc989d156be82ed7d584d3)))
(br 163
(br 101
(ke 5 7 0x559daba98527c5bd9d1935f59330a5f4bc8beaf63265cd6f66c5e43b455b7a6743fccd0b55f565)
(ke 4 8 0x1cc478ff2bc558c71a2518478cb86955cd3))
(br 127
(ke 4 5 0x1750558ce95eb2965354558c328563)
(br 97
(br 101
(ke 2 1 0xb096f)
(br 80
(ke 5 7 0xce8c2b1e30ab29774dc65c15e4686f2964ea66ce8bb99a6a8c7)
(ke 5 8 0x1aa23c6aa966696b17d19d35463834899b1ec299a9baae1aa4dc4dccd2bca78674d51575f543)))
(ke 4 5 0x57b3a3453728615e50d6b)))))
(br 124
(ke 5 8 0xa3858d3b2acb193ab996b354b6850cd51431e65a864ae2674c096aa3afa17f3545598a698bb)
(br 187
(ke 5 7 0x1372bd4b0af14aa3943064b3a594c34dca1ac615650c799aa15e296b6830caf674d1)
(ke 5 7 0x28e3443366599a18ec486593e1aa0d54eccb14a2d43cc58d3b15e58ccc94252830d370fb5848933585)))))
(br 121
(br 105
(br 201
(ke 4 5 0xbca8e4787cafe27c24c1725e99e32d4b)
(br 124
(ke 5 7 0x9d0c09262d49d29657afa35417d5d42255326cbd147296122ba8a5852d7d6047d14b5b417a6057d274b9)
(ke 4 6 0x65cbd23ccf2fea58a9aea14b33d81)))
(br 102
(br 103
(ke 3 3 0x508b95954b)
(br 104
(ke 3 2 0x4599322cb3)
(ke 5 8 0xcb0d0af65991228425cd513b2964f852c8b59425ccc95e15ed5b0a13a0a1674674b335577)))
(br 99
(ke 5 6 0x648998b315e57cb319ea59aa2ea2eece8b314b5b4d1)
(ke 5 9 0x4b8695ec3e57d33a2dc28e6a9772f450c0dac48ad4dcb30d532c4dc2ce9b97a1722b4579aa50ccf))))
(br 125
(ke 5 8 0x186c29774dc5599a31cb711e3fc28c4997e34c3fcc318e27cc1)
(br 105
(ke 3 3 0x54cbd33cc7ac67b8f9)
(br 127
(br 104
(br 163
(ke 2 1 0x768cb)
(ke 5 9 0x2ca4ec6599d0182468972a65d85ecc117665a760b2b325d8c132e5dcbf92e5cc67862965305754dced))
(br 103
(ke 5 7 0x3269b94617a1422b56319a51c214a3aeab2826cc32f428ccb304ed)
(br 118
(br 99
(ke 3 4 0xc0897146a38c1)
(br 102
(ke 5 8 0x10a28c28d7712609754c8b26e5dd6513e5d85953b2dc4dcc30499821826156317b51ccb)
(ke 5 7 0x594a98628a3346326cd8c9acabda7658c66c51d7354cc1)))
(ke 4 5 0x274bf674c117315b4dc4ecc12ec5cccb))))
(br 123
(br 103
(ke 4 7 0xce98a284b28af4dc33a2bd6b58ca197d)
(br 101
(ke 4 4 0xbd8beade9dab617b61547)
(br 93
(ke 5 7 0x12ed7af627c35eb197e9d856d615bc13b2faadade9b977)
(br 91
(ke 5 6 0x34a5f4c28498f24b8142a394619d51caf3e427c5e97d059274c1)
(ke 4 6 0x33a51973126a38609335ac28c6fc55ac624d3b)))))
(ke 5 7 0xc194229d4b21a050af2a597554c2b450aca24cab16b305835d56516b55cbb06d2c666a6e17a24cc7)))))))))
(br 178
(br 159
(br 196
(br 105
(br 134
(ke 2 1 0x738a9)
(br 118
(ke 3 4 0x912a4488648fa264c7)
(ke 5 7 0x1a22b42b45b47d31c2ccb3b1a688c958459c7d85aac2674bd06918d33a488798e71f4d5)))
(br 117
(ke 4 6 0x1667f96d3063ccc914b3660a79dacd94b60ccf)
(br 100
(ke 4 5 0xa333cff3b47d83e8284cf5b4ef)
(br 106
(ke 3 3 0x31a5eba231aca9bd)
(ke 5 8 0x2be7f9522be799da16a1752f43b59331ce709115a17a7b824caf976769527f8639ce3bcd1)))))
(br 124
(br 115
(ke 4 4 0x5d8cf18219d5b4d32e69b8d30c5584bd)
(br 106
(ke 4 5 0x2b4de99d3dc5c43dc48b425e8ef)
(br 105
(ke 4 5 0x2e46c4b53ed6131a326b69612e21f6585752e4bd)
(ke 5 8 0x1c118a56833ccf2e65b8bf2b433cc10679720c9655612f433c49983314eb))))
(br 220
(br 92
(br 102
(ke 5 8 0xb31a12c2b981f4b734c665833ac498a16f41fe34b0a634585710b38fa234c6b42798fb)
(br 94
(ke 4 4 0x1d6c090a51cb59a6549a1)
(br 115
(ke 4 7 0x34c1550d34c428b51824687d)
(ke 5 8 0x3ac549c11bd1f4332deace1927d95a1aa1d63cc688799aac691a31a3ad0d))))
(br 100
(br 117
(ke 5 8 0x3cd3718e42b3228423c509fe0ff284ed17a04190a6687d584664ad)
(ke 5 7 0x19a19a7783487d34c19a779f61a615adeb32332c882bcb110ad099a584f3))
(br 76
(ke 4 6 0x234768bd1aaca8634d53d434d81)
(ke 5 6 0xff08f3bc3cc3cd710ff3accd2f46690d604ed1663cccf0ed15a0fa5e876a1a2acd3))))
(br 204
(br 92
(br 117
(br 100
(ke 4 5 0x56cc399aee8ad9875b461c146ad99a2b5bd)
(ke 5 12 0x1a65b8599736848d1424f99a2fc19a5b9820933ccc71ce1ce6342cccd3142b6cd8b388152ccf))
(br 102
(ke 3 5 0x8d3541c8c92e2798fb)
(br 115
(ke 4 4 0x5dcb98b6a1a18d2358516d18d23561)
(ke 5 6 0x4796716d31c34caf1ea3ec4790d235af25d8d3542ccf319b33cf7))))
(br 68
(br 102
(br 119
(ke 4 4 0x798cf15e7fa8e0fb32561)
(ke 5 11 0x27c5b88312627cff16e24cb30b760ceb1ea1fe678869a60c9126598cf1612dc579e61d63b4fb))
(br 104
(ke 4 5 0xef3047990d2dc609ce2bc3fcbb)
(ke 5 8 0x5b4eb0d30d31f5615ccff1e63bd6d15e2ecc90b699e0e75b4d30cf3d4c1)))
(br 100
(br 117
(ke 5 6 0x15a102479764190a0aa509a13342eeb98428a13cd6d)
(ke 5 6 0x3e8cd2da0a328c4199a769fe1613bcfb0de9423b43826695a0c752c2acd35b4f3))
(br 96
(ke 3 4 0x7796d1d62da738f5)
(br 104
(ke 5 9 0x6558d33a7b8d32da3b434cf50ce9a62da2ac5b59d2cce70b315a5b4f3)
(ke 5 6 0x31c2ac21a5b56139cc507ba1a5d85531aca8739ea3ccd5))))))
(ke 5 8 0xf31f63bc3bc7988914279b221e6b0877b42668684cd322584eb1a11a13ac2f46b4cd5c4b9)))))
(br 157
(br 173
(br 105
(ke 4 6 0x28c6f4345f96e2fe2fe5b91e17d61cc093e7595f)
(br 127
(ke 5 8 0xccb7abc99958cbb302334cb18768599634cd0bd60432c5b98a342649d61992ecc09a21ee624d5)
(ke 4 6 0xc519a5f8d7b3266b1a17ec09d61af664d5)))
(br 163
(br 117
(ke 5 8 0x34d7f17d0ff0ff665730c15fd7b027ccd434bf999334bc8cc9792e4628c93fd8719918a3356f)
(br 123
(ke 4 4 0x658609a2368f91726a8d3)
(br 121
(ke 4 4 0x4bb32354b315e3263e4d3)
(ke 5 8 0x3323145c9ce1ea6a839cf532c37a6657317b32cef0cb0833bc5999a04f91e1ea2e4e7304326be9663e4d3))))
(br 175
(ke 4 6 0x2eced2fa61cc139c7f8f3)
(br 176
(ke 4 5 0x19a1f2698f70cc99a77aae608eb)
(br 117
(ke 5 9 0xc4b0e334648c50cd1961af3358d664ff19913231a6297e19a5e4c6b2609918acc8c89926256f)
(br 105
(ke 4 7 0x5fc2fcc108f17660afa77aae2ae7c8b3)
(ke 5 8 0x1530c39fe55c7799a3dc3ec5e4cb19abc9da325372fa778ab9aa1860b93fd5339cc1)))))))
(br 155
(br 169
(br 117
(br 195
(ke 3 2 0x3ccff324324bf)
(br 165
(ke 3 3 0x31e335791b15f4c1)
(br 102
(ke 1 0 0xb9)
(br 204
(ke 3 4 0x2b4608c90ad2e575)
(ke 5 10 0x33c0beace679896acd38ad18a1fe5e8c117235ebe99ec5833d790ad17ac4b1e15a37a3e8b932575)))))
(ke 5 11 0xc119a6f5cf5d4bb31a31a66af2304cc8bab12116304a943ccf18e768ba8cc8b9304e70ed19a798f9))
(br 165
(br 121
(ke 4 4 0x13e31ccd3358b31e678eb)
(ke 5 9 0xc59573b40c92f26698617d28c3b4c1284c30a358ccf3bc3b4fb19908f146679d61d62ec5ccc13062cce7))
(br 173
(ke 1 0 0xf7)
(br 117
(ke 0 0 0x0)
(br 102
(ke 4 6 0x2ae3ec5ad57304bb830d570ccaaeb199e778f3)
(br 171
(ke 5 7 0x3d45e4bb1f62dd630e71f2568e718277afa1727c8738b59767690f33cc3)
(ke 5 6 0xf93dc28cf760cb59ee28d6333c43cc30c10c130ce7)))))))
(br 165
(br 117
(br 105
(br 103
(ke 5 6 0x638a90950932b4b905c8c764cc11af14e518ad1723358f1925f48f)
(ke 4 6 0x14e12663d4f1bd3058f08f3245e4cd27c51cef))
(br 96
(br 204
(ke 5 9 0x1532da5f4cf21a2e46382b4b932c24ccd062d53334c9)
(ke 5 10 0x15364c6298f17d23dbd19abc866a1a1ce33c27ccd2e429ed085cb62638b685c99a32561))
(br 100
(ke 3 3 0x6f44fb0e2a8cd)
(br 195
(ke 4 6 0x54ced2e4a98f333413e6597a31432ce7)
(ke 5 6 0x4f95a19a6186699e31cad10a6bc27ccd0cf19a30d8f2e430ca985c99e1662ec5c9ce334c5)))))
(br 121
(br 105
(br 194
(ke 4 5 0x664cf624d531c588679527685485caf2668f9)
(br 103
(br 71
(ke 4 6 0x224ad1521261127a96a3341bd5e4692e4334c9)
(ke 5 5 0xa71525e8c931c6a8d097d03597ac092a2d4348cd5e4b9))
(ke 5 7 0x1563d43257962d812d4950de92a5e96d05e91e16a578afada5c98d)))
(br 87
(ke 3 4 0xbb9aa332bb992668cf)
(ke 5 8 0xd098e598f90ef18e4b8bd1aa3245c916678678cd0ed0cf334c7b3261ca30c399a548458cf19a61cb5)))
(br 119
(br 103
(br 105
(ke 4 5 0xc91aa5a9990b56242ad793d4224e7)
(ke 5 6 0x60c60cc322cab192176c18c987cb32518c797d1bd2dabc986608bb8bcafa63d63))
(ke 5 8 0x63c8f51cb518a3246a9f215e5f46a8c75dc5e579316558c71aa5842b4768bbadacc8a38d5334c1))
(br 125
(ke 3 3 0x63cc757c618cd)
(br 115
(br 124
(ke 5 7 0x16d17a2fa2f4599822a6244bd16d3148f08f2ac2f4c1023d7d1f45e8c12e4d3)
(br 188
(ke 4 6 0x6198a684c9ada6086097215e0c16855f2cc5b4cf)
(ke 5 7 0x2ec4791e59b12699121a62bcc285d8bb8d52bd992641a6cc86999e5c82fab6831c993b433cb9664c1)))
(ke 4 7 0x182559523242a5890c166428cc73b4cf))))))
(br 117
(br 204
(br 102
(ke 5 6 0xb998b27c7988696ec38649a1182b789f61cb79af0bf3166bc6318765cb9)
(ke 5 9 0x112304304990c12842342150d37a5c82649109917e4ca1a2e4550ed604369bd3142e6ca8ad0ad2e4c9))
(br 188
(br 195
(br 105
(ke 2 2 0xde5c961)
(ke 5 8 0x932a6538bf9663cccd0548b9334bf05c9fe27cc08c097e39ed78bf2fa35e2fd536e4d0b7a3bccb))
(br 102
(ke 3 3 0x10d1fe62cc1)
(br 189
(ke 2 2 0xff5cccb)
(br 222
(ke 5 7 0xd39fe65c7798f0bd1822e43cc6395ad78638c5972c097d)
(ke 5 6 0x31634c31cd995a738cf434b90ed0a92f59519b60575)))))
(br 220
(br 195
(br 100
(ke 3 4 0x4f97d2e4a98ff)
(br 84
(ke 4 5 0x2ccb9604cb17e19662824c5b9725f4d3)
(ke 5 8 0x34ccb9fe146628659820cbb7ad099a0de334d30d319a5f97218231499)))
(br 186
(ke 5 6 0x62cd331d810c51e4a9584d097a5f5811b32e2c58bf98b66cb91bd0bd654c9)
(ke 5 5 0xde8cd19e34ca90a9315812fcde8cd2fe35a17ade97d604b9)))
(ke 5 8 0x54cbd0a1166ba8852f425cad2e42e4c51d91a12ea5f4b9187334c9))))
(br 123
(br 106
(ke 4 7 0x434991b49132a6f59902b5996f4b9)
(br 115
(br 94
(ke 5 5 0xb0b0e8c8be9f22322c27cb0216632c25cf30cf34cb9)
(ke 5 7 0xb31827f87c96a2c4d319e3057d0689665e415e598972e50d))
(br 105
(ke 5 7 0x17a17ac09610f92d58118b5e57d05eb023161f2c0afa5c83047cafa19e2b4be9722c22e5795d42b599)
(ke 5 9 0x5f423c5595ac986bcdcb1615ac899e7982b4604bd3fc5c966434244c08b9664d1))))
(br 121
(br 102
(ke 5 6 0x1af22599177166648dc8af1a259b3218b664664af25d8702bc9761d79)
(br 105
(ke 5 6 0x15f326192664bc80d65eaea5c99e16abc98b08f6047d17518126cbd1bd16a2f41ad752e4f9)
(ke 4 5 0x5bc5799e19ecc95f1922e4cf5d42b4b3)))
(br 119
(br 105
(ke 5 8 0x5e4548c90f50692b45f49130437abe9992240fa5a8c962c8f30230e6a9f2182354cd)
(ke 5 8 0xba82b4f50992324885ccf532cc10a907c92260946093284cb2259309f182b9b32146548478cf5e4cd))
(br 115
(br 105
(br 92
(ke 4 5 0x33d7516a7c8cf182be88d)
(ke 5 6 0xbe88c97a61447b326841125e9ea6083025ea325e4cf07d17a5840912f48f54cf9))
(ke 5 6 0x19e062b325e5752ccb32f5191f22f27a8be9962e4c1))
(ke 5 7 0x31c61ccc8c91875e4cd0ba8d2de9993045e4cd32ced))))))))))
(br 157
(br 117
(br 102
(ke 5 8 0x7f2b644902bb96f2f65b4c90b909f74464b922ee5edb908d2ee30c30cc913f27ca9a320d263579)
(br 100
(ke 4 5 0x2cc85215a55b4bd16d2b44e97d)
(br 101
(ke 4 6 0x3660b95bd471472f4bd14a2e46296f56c51cc1)
(br 96
(ke 1 0 0xd3)
(br 94
(ke 4 5 0x5f89f5fcc79953129f8d289d1a64fce7)
(ke 5 8 0x4e88d274b3634634d32da6285cd3f2ec31a5b4c52fc2645b95a18a56cc3))))))
(br 115
(br 198
(ke 4 6 0x2fc6a87cae64c98a9f9763567881aa5d8b94fcd3)
(ke 5 10 0x5d96630c305531a6d58bcafa3266b45ccbd0d283d16ac0b5a5e98534c3557d02e4d35f4c151c60583))
(br 119
(br 188
(ke 3 3 0xc29771a4cd)
(br 125
(ke 4 6 0x2258d2bc58ade2debb8933345dc32469ada5f557)
(br 98
(ke 3 2 0x1f2634694c9)
(ke 5 6 0xc13345ad8d15eb98d3182324bb14718d34464956344ab0cd2ec618cb0cd35619a5f54734c8f))))
(br 121
(ke 5 7 0x1a26997a5f5811ad5bcc68cd0b71ad167634d302be49972668c92cd3f)
(br 125
(ke 0 0 0x0)
(br 123
(br 101
(ke 2 1 0x25cd5)
(ke 5 8 0xad9621950fa7cb2acca8e5f413acab1a4c98d1f2568bd2fa5c8d485e972ad9aa17e18956cc697634cd1))
(ke 3 3 0xcd2b65999615b32cd5)))))))
(br 163
(br 190
(br 115
(br 78
(ke 5 7 0xd36155355d9f196d798b6ac3e47257964c724d4b0e18b3057505c9f232d81)
(ke 4 6 0x699721322d4f91aadc8f92f22324887c96a5e8c1))
(br 117
(ke 5 6 0x699752f45e4cb3021261a65e85e99e5c862cbd1af32cc9)
(ke 5 9 0x799aa0f96a4ba9813dc6043026782d5812bc2e4bd62cf90579f22f5793ccd318b0d355c3e5811965e4ef)))
(br 134
(ke 5 11 0x688d51ad19675818e6289d2cd95264528d539d991730a532a658cf1ee0bd654529cebc8c9)
(br 214
(br 102
(br 121
(ke 4 5 0x17a5bcb332c2e45995e326664224bbb4a64979)
(ke 5 8 0xc918b059b4a64ae635e35eb99712f44fb162e66297213e5bd793ac32cb985cd6f5e4ef))
(br 94
(br 117
(br 210
(ke 3 3 0xc0af2c097906962cb9)
(ke 5 7 0x648c714e32a598c5a960b33245d4b96bc32a648f90da5d4c5060aea63c63d732de52d79))
(br 121
(ke 5 7 0x1221b4c09a61a65c88c92227e63b4a3025e4325a92d46946383e5a534d75)
(ke 5 9 0x1f21222d5812ccba865ae631c24452982122122c08b5181694605790f95d4184b934ce7)))
(ke 5 6 0x2e4f31ee1227795e1a63bc67b021921a6c09d61726041d65298a062b02758b95e4cb)))
(br 230
(br 89
(ke 5 6 0x659e6215b9171694ca8688cd3ccbd01a4bd2e47c85d4bd324eb)
(br 98
(ke 4 4 0xf93ac738648699f2ba8cd)
(ke 5 8 0xf31531aa5e8ef1ce3e455c3027c8e76a4679e6dcaea372694eb119654bd0af6158b)))
(ke 5 7 0x5dc758788eb5cc3bd7911962c788ef324bcb2a19655d8516b2ee30eca865b0a057b0ebb9925e4f3)))))
(br 159
(br 181
(br 173
(ke 0 0 0x0)
(br 198
(br 106
(ke 3 5 0x19939d9519a2e43dd8f)
(ke 5 10 0x3bc3bcd10990b33dc5c8869a60733e45cae65d8c71a60d327421ab997631c99314e70b10b93cccd))
(ke 2 1 0x79981)))
(ke 5 8 0x6041a2638498c9334679e616e5cc6ac5cb1a2ddb32cc5b4639e67385b9a60b31e6634e7192334fb))
(br 167
(ke 3 4 0x3c47c8ef0e73dc63ceb)
(br 165
(br 175
(ke 5 7 0xd58af0f33c47399e1ce1a639cf1312c285d8cf0af0bcafa739a67c8fb)
(br 117
(ke 5 7 0x18a305832fa5cc24c30d8319e29d8f1792f46bcbe8cc987634cb)
(ke 5 8 0x1e619ed58d5ada18ac18beaf2738c78be8cb33cf364c0b962c9308f31439c39d6d33cf9)))
(ke 5 7 0x6b4be9ce63d752fa758f117673863ce73ad8d54d7d31a1ce7f9571f61ce79abe1d655d5b))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube4_ : ClosedState 279 (0x1002c000501000000000000000000000000000000, 0x1040001053003a00001000000000000000000000000000) :=
(br 188
(br 103
(br 92
(br 118
(ke 2 2 0x2e639c9f)
(br 74
(ke 3 3 0xb55cc738f5)
(ke 5 9 0xe76f45d455a3a0b592655b1a2c8de91d08d14ac695223a0f6b996324c578cb0a52158d18d5b571)))
(br 198
(ke 5 7 0x14a25414a5791a1b442ada2be58d1d09329432c8e95e3b4a9)
(ke 5 8 0x2da1f4cb2a458ced19ade842b320c294a8e8529da33575)))
(br 117
(br 176
(ke 5 7 0xcca3a19a19acc866aea171334b96b4294d998f5cc9d99a126294b90e76158d)
(br 169
(br 115
(ke 4 5 0x31c6295a27c4c99613e5c8bf)
(br 82
(ke 2 1 0x4f8c7)
(br 73
(ke 5 7 0x2e41726685cd99366ba99963c27d4b0ed0b927d8732dad)
(br 118
(ke 3 3 0x548c30cb27c27cb9)
(br 97
(ke 3 3 0x1732de2fccb)
(br 79
(ke 5 8 0x1966695220452d4719a56835aa39965c8a397333a4ecbf07931c18f2e6568a951cd3)
(ke 4 7 0x1fe5cd735d42a59d30e2fcff264cb)))))))
(ke 4 6 0xb38b39a623d672ee126c794732d4b)))
(br 89
(br 102
(ke 2 1 0x18d634b9)
(br 115
(ke 5 6 0x5d454d9d056aa6de831d7b4741e49310a2949d23ac6863d9319352d6d)
(ke 4 6 0x1a11a127cc29a630c4741349d474ff1ee43ccb)))
(br 82
(ke 4 4 0x7930c4c8c98e93142bccd)
(ke 5 6 0x32cc69d231c658f7634e70b9334a995f39c34cf52a5472e4568ed32c0ed32c7933585)))))
(br 116
(br 184
(br 115
(ke 5 6 0x4f589634e49a51855d40a56349d54c14ac693f18d2754f)
(br 101
(br 78
(ke 4 3 0xceb4abbad6c2b1a0b927ceb)
(ke 5 8 0x2e433ab19a50b91af53cb196b6348d0c9a7a3e8678b311e65c852a4162c791a35410a7f9725ad1d))
(ke 5 6 0x3ccb31a630c4fcc719d31a53ccf06793d58c57d1d0d311d2bc4294a27ccf63573)))
(br 198
(ke 5 12 0x8513a1af5cc739772e633caf1961a94745c9ce6755f29e2e6b7839d7b5ac6747394ac2963)
(br 196
(ke 3 5 0x1cea795f2ea8e99d)
(br 194
(br 115
(ke 3 4 0x2be67469abe4e953)
(ke 5 6 0x34cb5a3a34a469962ea2cedeae60ba996c797327411a548658bf2745acb51752959d))
(ke 5 6 0x548549961666590a29433c698c72c5ad0cb0a52759d)))))
(br 196
(br 92
(br 103
(br 118
(ke 4 4 0x3d8b88faba9ce09f1fccb)
(br 198
(ke 5 5 0x2d4c78a55c4851712542e615265a860a932c5acaf2cc8d)
(ke 5 7 0x2cd351f41732a47d18b5d4ab2e22ad635c4ff3421711fc2a4b896ac782d4f50a9214a51852551d)))
(br 105
(ke 5 6 0x11a27445cd0ada73966254e727663d3f0e73ac17f2be738ab2cd8d)
(br 104
(br 89
(ke 5 6 0x1e64496a1a1584cb10ac691a2ea196296ba839c856f45d1a12356d)
(ke 4 6 0x39d3f1ac4ed1d2da6357727e4785b452aee25d43))
(ke 5 7 0x25c1fc4f9716b476ade0c6498d596f23ceb0ed063aeab684e87d13e31d710b3254e7))))
(br 68
(br 103
(br 118
(ke 2 1 0x688cb)
(br 206
(ke 4 4 0x5b55f6345b4c6a9608d43d63)
(br 122
(ke 3 2 0x1b15b45b575)
(br 142
(ke 5 6 0x18d5cc931ce1fe578489aa17139c58c166c6ae67f84a97163cb5)
(ke 5 9 0x5283f9b12146c4b50af43cab1351352ad7509a8da50d8d05a8da35452b9217358c6e58d5c56d)))))
(br 105
(ke 5 6 0x1852da9db56738599eacf8599462dac6827c4995a39ceb)
(br 101
(br 117
(ke 4 5 0x116286568ff2b42b5532cc286568b327423ca9)
(br 118
(ke 0 0 0x0)
(ke 5 8 0xd12da614ff1ee2da8785a88b1ab2b423cf713a7396615a30ab58518b6ad66888e9bd2da634ff0d14d577)))
(br 97
(ke 2 2 0x2bc758e7)
(br 95
(ke 4 6 0x2cd8d1aa3ac5785b4d54ec16d22c4889d354e7)
(ke 5 9 0xb89ce1fe0b5474b698d13a7396613f39c2c27398d24c7fa3a0f3276c68c69ceb69661432ac2cce72bcd1))))))
(br 84
(br 194
(ke 3 4 0x2ce6588e99e2ce7699d)
(br 82
(ke 5 9 0x1ee3bc3aa428ff1ee42b1a2bccf186042ae66798e1ee9d8eb)
(br 222
(ke 5 9 0x34c6890a19659ad6659623e85d5b48e89d0619a234cad0d31d633ced)
(ke 5 6 0x2866c4e4ada1a69d8da2da33d8d1d631e58d6d03458d5b4b31b4cb))))
(br 104
(br 159
(ke 2 2 0x5b45999d)
(ke 5 7 0x2ceba98d18f31ab68474a50a5286c6b2623a7f8ad1ab475612ee32643c1b452b1ab683688d684b3))
(ke 5 7 0x4a8b69967382558d34ccc98d34c1b4cb0d29ce15669b0a1a64a95a23a12ac6847585664d5)))))
(br 92
(br 220
(br 184
(br 115
(ke 5 7 0xd2a9e1d69e8639da0b34fd6d06394ac68d298d5ac1f553)
(br 122
(ke 5 6 0xba996688c70b328e6686956313d6643357533c3acd3)
(br 101
(ke 5 7 0xc6ac651d932c654ca39662cec286b4d29752d421eb1953634cf14f28613e59859aa659ceb)
(ke 5 7 0x5297727e688b18850f721563634cf0cd31a7585a9661eccf18e3ccaf13f15e3acd3))))
(br 176
(ke 5 7 0x21e33c638cc9873ac450334b332c73b0a05d5d462da54d4326d68449a54f462d6d0d0ada112668ad5d4d1)
(br 182
(br 104
(ke 4 5 0x50c599675dc1dac685a956678c58b31a559d3f)
(br 154
(ke 5 5 0x2cc615bd1bd30e758b531a558ed33c33d8b6f4c2839c8768575)
(ke 5 7 0x18b31e678eb07d3b4c299639c6988799e31c0ed59d853ac450d330a3625d4c68ed33ca9)))
(br 186
(br 118
(ke 3 3 0xd5996b3963)
(ke 5 9 0x1431a21f5532ce31ab18de8ba19e11e7b8f318e51ccf29e61433d6732c698e74741a427c1a4ab344cd))
(ke 5 5 0x33d6b33469b161536348d5ccb30ed0ed3349e8ed32ccf0eb34d67)))))
(br 204
(br 122
(ke 5 5 0x16659cb58ff58cd99856acc1aa6ba8ba8668d358d71)
(br 66
(br 176
(ke 5 6 0xc692a448b89966787b8cb33cb32ac528c58c598e31a31a678c698e598598cf32ce7)
(ke 4 5 0xcf58d732ea6f4c6aa61d65d567))
(br 176
(br 101
(ke 4 4 0x19a2cc6281e8cd23417423c930eb59c9d)
(br 179
(ke 4 6 0x13f306799262957313d1a63ad3b)
(ke 5 7 0x68867a76529a233cb324c34caf17504a9669e98d13a73819eb993b334c5)))
(ke 5 5 0xc69851730cd61575057aea23a67953614cb0cb5c567))))
(br 184
(ke 5 7 0x4758f694738b68b688e912d290a15f694694ed35aea8b68b1b4a7a8669a508f75585)
(br 176
(ke 5 8 0x2546799e6884ab5a428698cf087345d52cd8d26a31e32cbd8bd89531aea82cc8d345a5)
(br 194
(ke 5 7 0xc7867ae619a6596f54c33d5f032d5f274e70e75acb30e718f5bc382c7ada5ac8f)
(ke 5 9 0x46a6a10ad0b1a05499ea183483ea6a34c5d087704c79ad2142c652c5d344b36f4215a5))))))
(br 204
(br 76
(br 106
(ke 5 8 0x52cb09661eab3b0a6941952cdd530a9e8a9b3a16b2cd8d)
(ke 5 7 0x34cdc8f55d42b42445dd1d5849315e3bc738ad294d1065b723d585))
(br 194
(br 68
(br 206
(ke 4 6 0xcf3d4cd0f5354738634b332d53)
(ke 5 7 0xcd62c5ccb799a658569ce598b588e8a932d670334d50b32b5530cd59cf5))
(ke 1 0 0x167))
(br 84
(ke 5 7 0x17533c7586794a1a614a6890a4ec2ea688d32bc5c45c51d16b634cb)
(br 176
(br 198
(ke 4 4 0x5ccc79fe63c529d61a2468d52cda1)
(br 82
(ke 2 1 0x6b4cd)
(br 106
(ke 1 0 0x13d)
(br 101
(ke 5 7 0x2ee668d795a0fe618ba1b49f3342351d13a13e13e7390f2b4b3)
(ke 5 9 0x6542351d126234b309f4ec6186895e276d299a274334ad)))))
(br 198
(ke 3 3 0x68b3aa98eb1635dd71)
(br 184
(ke 5 5 0x1775ec334cf1773345799e87ac60cd6b43b4d599767553)
(ke 5 7 0xf51961a28e8b18d5ace668ed2a663cb599a1a27689d0d12959d)))))))
(br 212
(br 84
(br 194
(ke 3 3 0x16b15e23c32cb3)
(br 101
(ke 5 7 0xbb9bd1770348dabb98f32e3eb7a678479d60855b458d3d16367571)
(ke 5 7 0x57cb1b3a31e37a599a26f543234deb3a678c55cc16a634d14ed6d)))
(br 194
(ke 5 9 0x2f6af96f2da6a8698e731eaf95312230eb6859ad66a8558912d58d)
(ke 5 7 0x1a1234d68952cd8d1931ee73aee6849a83693f69410a1b4d09663264fda53456d)))
(br 101
(ke 5 7 0x1a22cec2a3a2eaca88e97507fb1ab1ae229631eba8b199e6758f166de85ab0a3ad6d)
(br 157
(ke 1 0 0xd1)
(br 194
(ke 2 1 0xcf34caf)
(ke 5 11 0x2b5753444fcd3014a345631a68eb1a19e0a524c568ed345750c68da1f4ce8ed6f4cf1a63ac58d3f5b573))))))))))

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H3_R1_H4

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H3_R1_H4 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H3_R1.H4 := by
  intro c hex hav
  obtain ⟨s, hm, hr, hb⟩ := hex
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact cube0_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube1_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube2_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube3_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube4_ c (not_goal hav) (factMask hr) (factMask hb)
