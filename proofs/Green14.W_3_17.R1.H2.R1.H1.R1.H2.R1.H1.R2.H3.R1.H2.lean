import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H3_R1_H2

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
private theorem cube0_ : ClosedState 279 (0x4000002c000500000000000000000000000000000000, 0x52003a00280000000000000000000000000000) :=
(br 119
(br 159
(br 99
(br 163
(ke 5 6 0x11128c3858168c3d42c58117f5946047a9655acd32e26a8bf962594354b2ad65dcf3)
(br 181
(br 103
(br 178
(ke 4 4 0x64b3ab48c8b5233ac2973)
(ke 5 7 0xe124462d692f4c4b3a316182649990c5b429c9ea1d22a58109c87493967da12ee18a284384e963573))
(br 73
(ke 4 5 0xb098a67458d8b6fc69dd3)
(br 185
(ke 2 2 0x28c5d9d3)
(br 121
(ke 5 5 0xd6ce95628dbf5dd77354645650f54456f1bf16134d81)
(ke 5 5 0x315656756f34c4195688b467f9c270956358a70b12eca3)))))
(br 178
(br 127
(ke 4 4 0x66cf35ccbb96f2e6cd94635e5cd63)
(ke 5 8 0x32465c3259b6fc445a75bc366d39695fc5c488aee798888b9ad21776cd390d30a1191334f3324cf))
(ke 5 7 0xb99fe2c62c61460f667ae688aee444649992d24e5773cc2eec08244f344589))))
(br 105
(br 163
(br 90
(ke 4 5 0x13a5c42c464b62c8ade352b08d5)
(ke 5 5 0x171302585712c2594a36442c51128d8b70c5fd8b1aa584910a31ad68c28d9b5bdb1))
(br 157
(br 197
(ke 4 6 0x2ac6ab1a342d38e1b7e5bd6b)
(ke 5 7 0x18969c322c68c6b3eb58cd85a992c2991192635a72d6b785596f16b58573))
(br 121
(ke 5 6 0x126b59aa584479aa579111eab5ade19269cb58b49111a9156b5ade15e3142aca966565)
(br 181
(br 106
(ke 5 8 0xb496a28c7d23a5b44889c9892d2678b68cf2223d58d)
(ke 5 7 0x2f4b28595690c0ad2c5969122888b1acab782bd6f18a2222bc62b16c69562e660561))
(ke 2 2 0xc95bd65)))))
(br 96
(br 163
(ke 3 4 0x122888bd302594a3)
(br 157
(ke 3 4 0x33e5a4bb0d52ac2ed73)
(br 103
(ke 5 6 0x6a851851ac65cd6b048a22bb8549462ad390ff342b485d99231565)
(ke 5 7 0x2d2688a33fc5a4cd192b282adc30689561a23fca35a56b))))
(br 102
(br 163
(ke 2 1 0xa32a4f3)
(br 157
(ke 5 6 0x5ac5fa72324b7973306578935a44e4b98b98935a4bb)
(br 127
(br 81
(ke 5 5 0x5dcc19a15cc20cd09eab58cc8665634e450cc19735a565)
(ke 5 7 0x15eb985ccce976b589c8e1ad216960cbb16a9c8a918a5a4cf5945cca7))
(ke 5 7 0x1922e61aa2d264aca6786486a8d528cf533c355730b499eb28cc98b0b299e9b96124d6b))))
(br 163
(ke 2 1 0x558cf)
(br 103
(ke 5 8 0x594a30d55cc4dca91361465a8b9956b582ac6a86a96ab59831372a493)
(ke 4 5 0x9317e1523144eb125aad60b55ad3b354ab)))))))
(br 103
(br 96
(br 98
(ke 4 7 0x8f26e3024891a16523ccd28423cd31560da3fccb)
(br 186
(br 94
(br 99
(ke 4 4 0xb28c32845192234c1ec9b)
(br 155
(ke 4 5 0xacb365dca317d336ab96b)
(ke 5 10 0x2c6ac8c9176a994634c61b5e2a651d9b1792aea584e4915f48f19b14625c28d733fc32561)))
(br 102
(ke 5 7 0x428b28a394b55c8f26e192564bb54c2aeac8c94dc4dcc3284214ff)
(br 54
(ke 5 7 0x9c9224296508f564564564ab32c186ac891444224f5)
(ke 5 8 0x1a917126c7a992cc9791d24e4851390cb5644e4ac92215918e5097930c1ea5589f324b5))))
(br 54
(br 208
(br 161
(ke 2 2 0xa12457d)
(br 116
(ke 4 4 0x2b25098e2b29b8b99fe11a21491)
(ke 5 8 0x23c5e4bd19b65d372de18663942ac96552cbb8bb97d55cac96b29eb48bc8c59462e6508bc8a130d39)))
(br 197
(br 136
(ke 5 7 0x15628e64519152146a3a32232558a960451c5494366450c302a599159569)
(ke 5 9 0x1aa1febe84d4beaae1a61365185d91229cbd2c41a4bd1426057d2ee0f528c1a450afaa987aa8e4d5d1))
(br 136
(ke 5 8 0x664c095951c51c638ab5e4a78bc97d52c564665912f2a1969)
(br 172
(br 219
(ke 5 9 0x17d03798e619370d51a4bb96b30c52d832c61366997a17a244d78639d2b985ccff32c32cab)
(ke 5 10 0x7154c55d212c6c299123c5594218528423c4d8a1244bd0beb5e2accb0244bd4dd81))
(br 232
(ke 5 5 0xbca727f8bca6a1ea15234a8e0cb5f5430a323c638ab51ca1)
(ke 5 7 0x5f450cd51432fa32cabaf2a38b99575ac2fabcaca58935))))))
(br 65
(br 99
(ke 5 7 0x9505192a7a8244a30b123c9130cbd09c89a3a854c6197a50885)
(br 155
(br 85
(ke 3 2 0x12242ad654cf5)
(ke 5 7 0x1571212ec0fe55cbb16aa9855cbb5ac66c66d730a117abb9710d22b2508bd65c5656554ca3))
(br 85
(ke 4 5 0x8d09a91a48859244c086921416a09642891134f5)
(br 71
(br 169
(ke 5 8 0xb29465e85a98617a6681c4bd16558c910c31225e5570a32d24e42d4d33d421ccb)
(br 190
(ke 5 6 0xb12442ca489465e96917aa193528e7a87a8710b1244b5)
(ke 5 9 0x32c6927a4d4a194616a244d35bc3d4286b7976c18b79432ae52cc18b0aee618e18bbb5e52d63)))
(ke 3 4 0x232519431655a42f4e9)))))
(br 197
(br 85
(ke 3 2 0xb53d41d491)
(br 105
(br 99
(ke 3 3 0xb12444389b)
(br 106
(ke 4 4 0xbeaaeb59651392257d5acf52ca44569)
(ke 5 7 0x65ca31222fa55cf50b53255326a19b50cabad613628c908b551c8f)))
(br 77
(ke 5 9 0xab8c653c9c965165244bd1473341424486f3542f4328d2234a3)
(br 69
(ke 2 2 0x2ca444a3)
(br 81
(br 70
(ke 0 0 0x0)
(br 94
(br 74
(ke 3 3 0x14e1c46a922378ff)
(ke 5 8 0x28438848848acab28cd1ea0de488e2478b292e0b116a388652e62ca54c349424383485090e2447b))
(ke 5 7 0x2c4a996b3d43d4910d22e64dc50cff15751ccd0b512a24511)))
(ke 4 3 0x1734dc5ac8f5cccd55c9f1bcb124553))))))
(br 193
(ke 4 5 0x1aa3345a4f51fe518b48a5b02444c3)
(ke 5 7 0x13d5ac32d4729e1aa2d6479a61395aca794b30c17abe96f50c30d77)))))))
(br 123
(br 106
(ke 5 6 0x2c470ab2284cb474932b24496a1465cd390bd1622d4cd)
(br 155
(ke 2 2 0x5cc4996b)
(br 176
(ke 2 1 0xc08ab)
(br 85
(ke 4 5 0x2c42a4a1152518518c59265a9c21631f4c5)
(ke 5 8 0xd34f4cd98128cc18d351cb18b487a8a918d5942f45a4f52c57d50c5dd4b)))))
(br 105
(br 106
(br 156
(ke 5 6 0x16518a3662c44aaae68462aa65ad8b2442d64a9125e828cbd62c55ad654cf5)
(br 116
(ke 2 1 0xab911)
(br 72
(ke 5 7 0xbea9654c4445e89350d8905e99d614b996b564a1ad659489684c495316f5642d6a19655f569)
(ke 4 5 0x222684a399a16a51d8b0cd1b489))))
(br 99
(br 94
(ke 5 6 0x7109528d692324e48f2440fa4d83e91e5481f56b09123c85)
(ke 5 8 0xfa244c9126478648e25a8e918a22210a23cc92a41f4b1))
(br 71
(br 169
(br 122
(ke 4 6 0x272bea96449472725a83499a0612d4c9)
(br 94
(ke 5 7 0x1a57d3125c4a9272d79351af5646bd6324414b6f4a932459569)
(ke 5 5 0x4289333424cb501a4a955cc507d19a2d2428429652d4c9)))
(br 163
(ke 5 6 0x32416abeaae17a3a4484c962c17abe9572a454b22558a96bcd09850b55f56f)
(ke 5 8 0x2aea5b3616569c9a8cdab2b79a12d269ccfa8655c9a85a8a94f56b)))
(ke 5 9 0xa305a9ea26c85316b48b117a2ac31650d532a455c909922ae748ca19a2ad61))))
(br 99
(br 69
(br 177
(ke 2 1 0x6f56b)
(br 185
(ke 5 7 0x2d53727216a668b55649c9576ccd398b2ca2c5391d237a684b2a6e4f56b)
(br 121
(ke 4 6 0x2d6b296b1629b8b2a8e53c2cad982c51951d4b)
(ke 5 9 0x5a85653723d5729e26eb594b284c30a3b461621652965aca7939284c366ca3))))
(br 42
(br 81
(ke 5 6 0x2b2bb8b2aa62b2b58668a91d2ba8bea320d52444284f5712a599)
(ke 5 9 0x588b510a2a42a4418b128454c5097626c49856474942618b584997615954c9e94b23d63))
(br 177
(ke 5 6 0x1861af73d5313d0f52caa994635ed38ce8c53169baca4f56b)
(br 81
(ke 4 7 0x18b5947ab5ea99a3066a6e5949cad62a64e573)
(ke 5 6 0x3146bcbd0b14e41f45e95226e2d69cae61f4b89ab2846189b87b2eccd)))))
(br 102
(br 69
(ke 5 7 0x11eb9ad612e7fa8653ca58d38ac8ac91ecd9712d69b816247aae3cd47)
(br 177
(ke 5 7 0x11e24c4996b4e452cc9165564bb1591924d8a19391395dc50d6b1972ee2f4b9983564a3)
(br 186
(ke 5 9 0x1fe19b23d4335ab8976d799b2e6a9824d532e69c8aca9629651d610519fe1262aecbab25ad37)
(ke 4 5 0x1653d54316b55c152a1ae651c5654b))))
(ke 3 3 0x4dd5916352c5ad43))))))
(br 96
(br 106
(br 180
(br 153
(ke 4 5 0xb5aa6a9b3a5e85eae6186578f5)
(br 98
(ke 3 3 0x55a762356b5942acaf)
(br 197
(ke 5 8 0x2bd733256522250c478d29db4244afa0dab589d3d4b69563ec37e14ecbaa622255d171654ecd3)
(ke 5 7 0x336cb8a5b062ca7d8b2a86a199d5cd6f50d6517755c5b5111433d5a108f06b30c30c2c4ab50caf))))
(br 187
(br 156
(ke 4 4 0x61a7655ab2abb42508a9b160ab564c5)
(br 172
(br 97
(ke 5 6 0x52d4b55c888a597a0a3594b9a6e26e264a10cea964dcaf)
(ke 5 9 0x2ac0635945e87bae655ac654cd199b32ea39632e654c9e8b29734dca3))
(ke 4 3 0x2e2d4b52619325c4fb09d2acc9)))
(br 215
(br 172
(br 203
(ke 4 7 0x14b285332de55c8f30c578618ff28e638ab)
(ke 5 9 0x2fe4794b14731c266379862bc5594b60cbdbb20ab60cc897f14728cd1))
(ke 5 9 0x1ea0a13345aaf6444ab8a127457933324352352a39223d4990d322e1a62ad530af3fd39))
(br 194
(br 156
(br 125
(ke 3 4 0x2e6b595916f4ec58d65)
(ke 5 7 0x7f93b16b17d4ec2aeb59655648f1735656b2ca2b2d08ac9531534cdc10ab62ca1))
(br 172
(br 125
(ke 3 4 0x60ca384da762aeb5933)
(br 80
(ke 4 6 0x16b4dd374cca59d3133704c30cb91a274ab)
(ke 5 6 0x26e266cd94b6755752d3b6755334c2f48894626e5789099d2ac8f)))
(ke 0 0 0x0)))
(br 156
(ke 4 5 0x55d433d43d5731fe2e655cb2a2e2ae5ed59)
(ke 5 7 0x1ea55c66a8e5ac51d6d3244c8b2b520a115ec88bdad615e2e652cbd60d59))))))
(br 116
(br 100
(br 172
(ke 5 6 0x4d8449762547b32d7725d332ed530bb27c6993a043996a98af07f30cb5)
(ke 4 8 0x5f42664eaa66584ea762bc2146907f2f5a9))
(br 97
(ke 5 9 0x1352b25acb194b32c1764cd5954c9b8b99fe0912c412ab595e27a11e3024aab25e8bb96b284c7)
(br 94
(ke 5 5 0xa994615928c7b684b897d18108d3fc695bc875f48765d4754c66cff564cb)
(br 88
(ke 5 6 0x9d862af26a49d1a44ec9109d9a6c081a643a8e3fcc7)
(ke 5 7 0x1715dc6913b1472dea98b791e3fc4eb2e658274d32ed5917309d34d81)))))
(br 105
(br 180
(br 169
(ke 5 8 0x1bd5944ea2233a5ad3316509f4cd7d01a55927c5acab314594ab8b6a224cc62af211e2ec13eaba6650cc9)
(ke 5 8 0x27a162a18c31a1336336be8bcaca5ad170ab16b5e4c596b0912c5a15bc6fd6116f5f53b))
(br 215
(br 157
(ke 5 5 0x16166c9d5bc5daa62d48f3024797661848865943274b10b9a42122a18439472d4ab)
(br 163
(br 67
(ke 5 6 0x1812d455aa62b246956484518c75944cc5a84e9460d654cc72f432c888bc98b604b1)
(ke 4 8 0xa195311e7a8692ac2448d0ab3242acb1))
(br 169
(ke 5 8 0x2e25e4bd2222ac21ccc9794d4346be98532e2ad5905a90e11e9985a956648565791972ae69c8f15950cc3)
(ke 3 3 0x4ea8652c27557))))
(br 194
(br 71
(ke 5 6 0x17d532a6a3956156b58b28ab2c29d89d91115356431621a8e4f8565532d6444c3)
(ke 5 5 0x564fb51d79316a98c33ecbcac20c35acc70c5a8e5e4ab))
(br 157
(br 85
(ke 3 3 0xc596f2d62d65cd21)
(ke 5 7 0x16f2e6316122b78b085acbd26c604c35f48f1792fa6189f162488871b4488b1186cf83257d4849d))
(br 181
(ke 3 4 0x2c49d18e0be558c3)
(ke 5 9 0x604b88489815f4ac93a5942aebe8872742749f11ec58cdade31d470c398b136a39562f250cc3))))))
(br 102
(br 127
(br 97
(ke 4 5 0x47a6e5cc2c4bbaca17a32cd796b66d651695cd43)
(ke 5 7 0xaf0a19622f4fb13e5ac54c7b4dc1125e8b14e411ea9a765d823c62aa60bf28d4717350ccb))
(br 163
(ke 4 6 0x2fca999627ccd99727ca3192478266a99963249d)
(br 100
(br 97
(ke 5 6 0xa195e20c4ea7614223d530478fb4ed6116527628423c9097b5dd37)
(ke 4 6 0xa994b45c0c64eaee5cc20d531ed3b2ec54c9b))
(br 79
(ke 4 7 0x4ec6446744191ecbb0a2f2bbaa632e5dd37)
(br 97
(br 78
(ke 3 2 0x9bac64194b)
(br 172
(ke 5 9 0x16b14628585051acabb8af4dca32ea5cc4188f14e1334dcbc9365dc32c55d6552d53)
(ke 4 5 0x872ee2c6cc9530b2b0a9b961)))
(ke 3 3 0x2764cccb54c4ecb1))))))
(br 180
(ke 5 9 0x2f55313b2867f85ac9d91e54c5bd4330c4f49d96f4f49d8a593b60c8f13b62c44553286314ab)
(br 187
(br 98
(ke 1 0 0x159)
(br 71
(ke 5 7 0x156548cf87a8cf91acc9326bcc31562f4b18cba6eac85b5530bd4dd19)
(ke 4 7 0x15766458d992aca98a9b1613e518d627a52cc3)))
(br 208
(ke 5 7 0x1ea1a92764fb023fcd48ab2346a4c32641967f8469561fe32e9b97a1813064794330d59)
(br 97
(ke 4 5 0x2769dadeac8ac88f60c5d55307f95e2a571)
(ke 5 5 0x594658a315911a9d82648d1432acff05d97a28c3d4564912ad53)))))))))
(br 180
(br 61
(br 102
(br 181
(ke 5 7 0x1f6314b098b16f1aa2de664c350c3866197317e30ca1ade584c59769d8674a18c527553)
(br 204
(ke 5 8 0x2de5dcce8b99576cd3b2e25642b25c4bb54c54c5dcbf9835654b)
(br 123
(ke 1 0 0x93)
(br 222
(ke 5 7 0xf31fed0976b7a762decd89db06192bb8ce8c918324d530b795322465c324bb19718a2ed5327559)
(ke 3 3 0xff6853b13b5dc5bd59)))))
(br 106
(br 123
(ke 3 2 0x15e2742ac79)
(ke 5 7 0x578bd12a13a2bcc909d2c42bc910f51962bc1627a911274791833165dcb08b595331c18e30c9d6650f))
(ke 4 7 0xcb2fa7997119952cf35dcb585498654cc7)))
(br 75
(br 157
(ke 5 7 0x3065799a19a6583fc3fc8f3346597619b2faabb1266c684ab0f31112c57d0f356427cc95bcd3)
(br 169
(br 105
(ke 5 6 0x11119609f65d571976f464b1661d6511d0c93156f05eab22fa24c27cc955d33)
(ke 5 6 0x6885dc9d32c1264e976ac99d322ab9922aecc96533432587))
(ke 5 6 0xcd94b306b28d51c366d4345c66cb78c1a9679855d3d0f352d77)))
(br 105
(br 157
(br 215
(ke 4 6 0xbb54cde8f5624ac97d5bc68573)
(ke 5 9 0x5958b18b68462da56fd6b33656464b125f45ac74b42b7837ab78f56245bd5918b5f4162b79616859f))
(br 139
(ke 4 6 0x1aa334ac93a6746aad632ea59571a150cc9)
(br 85
(ke 5 5 0x2ca2de9ead652c73d7f6fda137ec5adeb5824d6b66d43)
(br 169
(br 100
(ke 4 4 0x16562c62d3313332c4cc8f)
(ke 5 7 0x274998cb564889652fadd8999ea1a22c46685a9aa2ca17d6ec43b2e32e5948f2f58b))
(ke 2 1 0x2753d)))))
(br 102
(br 169
(ke 4 7 0x266ac8c92759d2862e2c5987)
(br 127
(ke 4 6 0xcb12630c5185196224ccb3062ca5acc350c56533)
(ke 5 6 0x3324ec30d6b45cc1864a76276b5ade1261269db162765ad61)))
(ke 5 8 0x4f9211744695215617a4795e2d4d11aa0bf0bf4ecd509d91e50ccb3dc2ecc9)))))
(br 75
(br 187
(br 102
(ke 4 7 0x26eac89ca9665b3aac95754c2ed3b13913728cff)
(br 106
(ke 5 9 0x2facbab2444658ff276b182ad4b276c18638ab196a987a8cb0cb1e4f3)
(ke 5 10 0x79a96c09572c6638a31762bc28cc513b08f2ac2ed5307a956518889e668852cf31922accb)))
(br 106
(br 71
(ke 4 5 0x1170ab2d466ab2a98be8ab2b29d8ff)
(ke 5 7 0xc49f69c89cb2e1a64c8c493928418ea593b284a9b2eac865d7d197564c19d21622ac79))
(br 102
(ke 5 7 0x3423fcc187faca23cbd09f2ec66d3718e3fc13a5e8af3cd59)
(ke 5 7 0x27465865976a9845ccda72be95211e48aa612211eaba765e8275533a4d3))))
(br 123
(ke 4 6 0xab2d4688a306a946142b999638451ccd)
(br 135
(br 97
(ke 5 6 0x19ab19594e4a133465aea1592e655ccd2746bcbe9370cd674af)
(ke 5 7 0x3542a6669763166885197e0bb564cd54c9f051a2e65811e579a20ee6a84f56332cab))
(br 102
(br 156
(ke 4 6 0x16b196565530cb5cc564a302bd37674c3)
(br 163
(ke 4 5 0x1fe354cc89d10629661d53)
(ke 5 7 0x2e25d94b05daa62a6618c28b9b526642ec579769095e28cc3675375645853b)))
(ke 3 3 0xd0b5e52c23d37)))))))))
(br 121
(br 159
(br 105
(br 103
(br 185
(ke 3 4 0x31d9b315b3594b895f)
(ke 5 8 0x2e59b1aa23d9b1672e462adeb294711b08f354b7abe13617a2d45c8a923c70ccface6056b))
(br 75
(br 163
(ke 3 3 0x14657922346638d9)
(br 184
(ke 3 5 0x352b7b3665cc395f)
(ke 5 8 0x1a765c59cf705b91166c2e49530eb38fb0b730e66c8f4ed6f02dc5791e11e5c8e95bd5f)))
(br 54
(br 163
(ke 4 5 0x548e92bc6a8c098e0c73a4b1)
(br 123
(ke 3 3 0x1265acb0ad65c4c5)
(br 79
(ke 5 6 0x57cc49711b35945c4d398accb42b2b2e1d23156f09b16f3a511)
(ke 5 7 0x4ec254664b898a236549260de4456f16f314b392662488866cd39265bd5f1a72ce2cedf96f5acc7))))
(br 47
(br 183
(br 87
(ke 3 3 0x4a9974ec2dd6b)
(br 79
(ke 4 5 0xb99b23444a86953b3a4b71691b23a511)
(br 85
(ke 3 3 0xbd1653645197a364b9)
(ke 5 8 0x244951b2122748b29224a8d92e46896e16a12a5885c5112e65ac9d31c2e466cb598e19b3445c8e92dca3))))
(br 123
(ke 4 4 0x5ad7116e275991a12d65c561)
(ke 5 7 0x59db30d966ccf9a70b293e4ec595a765c3445c44a9725b85b85bace27c57c13a254b759c6b16565dbf)))
(br 99
(br 184
(ke 4 4 0x5bc951ac23c930b91ea4e973)
(br 74
(ke 5 6 0x302df8b524ccbaca3421eab5ade0b11ac23d6f2ceaf947)
(ke 5 6 0x24cc48cb893594b78b2a8e4c8b50b53445e89d1693159d)))
(br 123
(ke 5 7 0x2e6364b591e5c8b759c5acc54ec3654716f59460571)
(br 91
(ke 5 8 0x4f8479a28d96113a5bc5e8952445186253b08f5945bd715a428c4e9b251cb9)
(br 79
(ke 4 5 0xd913a5e8b789d3144ead24e46c9260b55bd11)
(ke 5 8 0xb58cb90619247ade364bd0c50cba365e9260bd70c6ca8e0d951c77)))))))))
(br 108
(br 99
(br 178
(br 81
(ke 4 6 0x312644bbb3633ab58b5afe2d65dd73)
(br 165
(ke 3 4 0x604bb9690e1acec4973)
(br 179
(ke 5 8 0x332d596b1e93321329cb0a64465d8970db3048b861bd6247d19ace8ab)
(ke 5 9 0x1911995dcc49c3352c898532e1b36257f2eed581f45b35635649911192cd89b8c499170c1ad7f5ac64573))))
(br 163
(ke 1 0 0xd5)
(br 175
(ke 4 5 0xb9adeb4b3a69d8916f6442dec8b5632269d81)
(ke 5 6 0x2de6842e6499aa598af0b3334296bb972888a585bd9d302b5b123025ad1d))))
(br 103
(br 176
(ke 3 2 0xb5ad2bb967)
(br 183
(br 89
(ke 3 2 0x59dab23c62537)
(ke 5 8 0x1722545082e45b23c4449f2045089513e2f416cb920c204af07a91d23c2f4e91422bca3))
(br 155
(ke 5 9 0x30a625671a15dd651a15ccd48b3b56c68b9b226155f1730916256b068459cb96ad5f0a35ad81)
(ke 5 8 0xcb95e4d8af84aad2624b3604c48bbace3065956917719959d9b19b5ac624d3abe0b3aca5ad995ccb9))))
(br 91
(br 81
(ke 5 8 0x16b09b604b79221f58909b91d2cc9d09f20425cb905f2ac2cd61)
(br 45
(br 176
(ke 3 3 0x5acc38fa6ad77)
(br 204
(ke 4 4 0x6ac7d594595890b31896ad1d04e96f76c9f)
(br 85
(ke 3 3 0xb389711d17d6f)
(br 92
(ke 4 5 0x6cdab30e15c4982cc624a161d6f)
(ke 5 7 0x418b361d8d57cb5981091625370f516f2448e89e8fa4785dd6f16f4741ab4dcb36249d)))))
(br 21
(ke 5 7 0x64ade4d87f0be9b8e19370811fcb30b358427c2882847f2cc9d19d1ab4dc2de8e93a2e497)
(ke 3 4 0x2cc8e8811654dc5bc8f))))
(br 87
(br 176
(ke 4 5 0x3026bd6f2d69d8d59875dc64547)
(br 85
(ke 4 6 0x2d6c18c498a3256566414251ade2d6bb947)
(br 183
(ke 5 8 0x6bc810f64098a106b59472221426485acbd1723258906ab5e35e408b298932461cbfad651cb3)
(br 204
(ke 5 8 0x5aca39aa13b6841265cb122e66058327c31449966254c3861d9727cb913232565)
(ke 4 7 0x2ced0ad2324c8b06322b5947)))))
(br 75
(ke 3 4 0xb297727613ec1947)
(br 71
(ke 4 6 0xb65bcd3aca5ac595472ee7b8a3)
(br 106
(ke 2 2 0x1722d8a3)
(br 85
(ke 4 4 0x9f47427d650668feb5947)
(ke 5 9 0x13e28e2764fac21872e6d0926325652be34eb5a6e0931021ee13716cc56cc57d1127cb9)))))))))
(br 106
(br 90
(ke 5 8 0x7d1d223c51c9b09c942638ab13933c3a51d2762dece9655a44ed611651b16ac9db123a2142204cd4e4b3)
(br 123
(ke 1 0 0xcd)
(br 102
(br 156
(ke 5 7 0x4b91e0da578a157c57965079102369662ca61ca30b331c594ab)
(ke 5 8 0x5181665bd7131cc909b15e594678d224c2cac187aade3c8c92cc2ccb297115611a28caf2e569))
(ke 5 7 0x2456b0f557cb8ad233ac48685732d69c81e4f516924565))))
(br 99
(br 104
(br 196
(ke 4 5 0x488d490a1265c88f2ce498b36042a511)
(br 180
(ke 4 5 0x5acd08b3445770b7b422cd651811af5bd5f)
(ke 5 8 0x1660b9132c08cd24c7a8c89662e5716a46a4549922ca17115ca90f52ca8e8264a927d99)))
(br 136
(ke 5 6 0x31215f6ac9d2e62ccff09d6658105eae25bccb93e53c9d09d2d4b9)
(br 185
(ke 4 4 0x19e352d09ab6055f3429c8b5b025c577)
(ke 5 7 0x5c45dcbf8bba8e5fd9b2d23422c5375ac6bcb399157d8109f0c48fa5e8bbb4652c571892ee3d89f2bd9d))))
(br 103
(ke 4 5 0x2e624c5c848aca444b92d4578cd)
(br 100
(ke 3 5 0x2e27a8af166334b5)
(br 104
(br 102
(ke 5 7 0x1c95c427c594936642e25496e3325bc5c470cff2e6409715bcb309d966b0ad20b32e40b3665655a4ab)
(ke 4 6 0xb324c46d712cab48b89692e42e48d8ab624b5))
(ke 0 0 0x0))))))))
(br 103
(br 108
(br 123
(br 92
(br 74
(ke 4 6 0x51c6848318b2bdb32d651d65)
(ke 5 8 0x4d8b9b922e613ec0b66ac8b9ad607d46420caf1523e8b324c5490a10a2a48f6ccb5aca17760547))
(br 106
(ke 3 2 0x2bca151d6b2bc9b)
(ke 5 11 0xb319a684935942de59ab23424d851ad69b8af02bd591770d2a3ade408a38d7aee5ad61)))
(br 105
(br 92
(br 62
(ke 4 4 0x625a56bca38a3b42bc8a38bcaca53d81)
(ke 5 9 0x318971746f1262a64286925412a418930951671ac9713612a4797a1d42543483490a1d4a9))
(br 106
(ke 5 7 0x11e27c498c62bd975655f28e186ac91e498c3136a39392ca57ad64a85ac910fa5e8b5)
(br 99
(ke 5 6 0x2f45192a2a47a8af05d1f49510a18b254b387d244a7)
(ke 5 6 0xa914f2f56f1925bc7d2d45a4bd0bc8fa26ca90955848f))))
(br 87
(br 176
(ke 2 2 0x6acbb96b)
(br 183
(ke 4 6 0xa396b2e651a7a5aca786aa8ee1851dc36ac5ad97)
(br 197
(br 165
(ke 4 5 0x605656244f8548b28c65c85a453926c497718cd5)
(ke 5 7 0x5ad5f5956b26ae18e1a9e6ac2ca2e46ab5e57d4714f1aa5cca3))
(br 99
(ke 3 4 0x1772caa5acecc96b)
(ke 5 10 0x13d296d98955956730651c222a59475dcb5824db3167564af9831595dca38b39995acd5)))))
(ke 5 10 0x2deac8e1972b28b2ae660d432ee5aca98d7a6a0a112a2a47d19a2e547))))
(br 105
(br 92
(br 84
(ke 5 8 0x302bc8c090e1655e48f37a10e6f4a3a2229651d850b29712f5210692e25cd69)
(br 66
(ke 5 8 0x639656242458d2f24a84a96a16516a4aad212a2d5810c08952d571)
(br 144
(ke 5 7 0x1ea234a1ae26844992a2bc5f4c59651973164897a1472f581)
(br 90
(ke 4 8 0xb891a1d45c4d522c9318108f23a24cf525457911)
(br 72
(br 94
(ke 5 8 0x4b89519c2d85d09532e53cf520c2c450caf17c4d83124a847451464f50956948f)
(ke 4 6 0x12a5944649308c91623ac29a11362e92a7a911))
(ke 1 0 0x169))))))
(br 71
(br 122
(ke 4 8 0x8ca6a9c8b493e5e8b719a2725a86903096a5a4c9)
(ke 5 7 0xa9085325650cd0a39523486a9ab614be98174451d21244bd0bd19a2d511))
(br 106
(ke 5 7 0xa79ea4a8d63496b15e3d4a71620b99652456b26c2bce9)
(br 141
(ke 4 5 0x4998a538324a72a428cbd0c59222a49b)
(ke 5 9 0x2422a4bd54c0e4f531c5884e48c98e5e8a99924a81f4a999253821c5647124424ca931431561)))))
(br 102
(br 92
(ke 5 6 0x171484b89591715a5650459022bcb89ea1612e25a8b8ad224573)
(ke 5 6 0x23c2ca508810b314234a7209b2f42ccaf12212234b3a5a8631a15ad731853422bd6528559))
(br 123
(br 84
(ke 3 3 0xaa1a44d8b9)
(br 66
(ke 2 1 0x2d559)
(ke 5 8 0xbd28618125d470498af2e45a48f07d1712e4b59892842f44982e93e49895041926469726896a2b259539)))
(br 99
(br 141
(br 66
(ke 4 3 0xb9122c096b2a448ae62e4d1)
(ke 5 7 0x594b4926a597a53c2f54715e5485947d2b2675390b98d629c5786a9422f491))
(br 69
(br 66
(ke 2 2 0x1925a4d1)
(br 144
(ke 4 5 0xb296a2e4f51422b25e8af)
(ke 5 8 0x17317a3e8f50952bc479aa2c4628bd2443d4d13026bcf51262e66a848b0a4e43369e94b5a4b5)))
(br 87
(ke 4 7 0x2d628d732be9c94729e0a96054b)
(ke 5 6 0x1422caa38b28f554c2a451a9e3e9ab18a0fa5185497a218444429a22a54b))))
(ke 5 6 0x18b1595a4aca7a2b2a5ae62e22b25c4b9594244c4969244d11422bd9d))))))
(br 89
(br 108
(br 208
(br 87
(br 183
(ke 5 6 0xb58bd840b5a5ad3b16507f1ecd792a644ce9aaa38355472863ed87)
(br 175
(ke 4 7 0xa589f52cd58a5b0e2769a9390d551d8b)
(ke 5 7 0x30ea39aa2865ac355470bbace3554b6fc2eea59472ee51c3792ad78df86aa8ec3b161af4ed61)))
(br 175
(ke 5 6 0x2ca69cb78d526e27629d3b6ac565470d5b16a593a13e3165c8c5ade35587)
(br 183
(br 123
(ke 3 4 0xb58a33562d62f89f)
(ke 5 7 0x9528cd589d94306aa8ed58ac9ab4dc792b2c19772761aaa38ce9375ac9d16503c9721f4a713b27d87))
(br 207
(br 123
(ke 1 0 0x137)
(br 63
(ke 4 5 0x4ed872ee4fa6e0c35dcc7)
(ke 5 7 0x1e4316c093a4dc9313e6ac5ad471e424c3149f27424d8723c33228c5ddab0cb52c8f09f61ca7)))
(ke 0 0 0x0)))))
(br 187
(br 123
(ke 5 5 0x62cbfb56b09ab23cacadeeb9af1565cd3d0cca8e5654b)
(br 87
(br 176
(ke 3 3 0x1876ac9c93d)
(br 197
(ke 4 6 0x5a44fa222ca64a962229d8bc8b2b32a396b)
(ke 5 7 0xd7ade5ad3d0b59929d94b0ceade2f2c38c751c5bca3847ab25acd5)))
(br 78
(br 79
(ke 4 5 0x14e6fc6058307f2045b96f)
(ke 5 8 0x14e19d6acc396e1ab5fc4dc69d7f2dc7f13707f1376756b5bc9b95f296619470b92f4356639322dc8f))
(br 60
(br 195
(ke 3 4 0x264b791e57c2dc9f)
(br 204
(ke 5 7 0x1473a669c6596523c67cc19bf27c2ca564a307f6ad6f)
(ke 4 6 0x159204888c916f5648f1111923f82048f172584b7)))
(ke 4 4 0xfe51cfb23cb5ade2dd9915930e4449f)))))
(br 180
(br 175
(ke 4 8 0x1830b29aa3554b3124e93b62cc386bd3d5bc32553)
(br 87
(ke 5 6 0x2feb29af2ca9db7e296565831595bc1bc61dbf13d5fd6b)
(br 123
(ke 3 3 0x8f16527cacaca4756f)
(br 195
(ke 2 2 0x5acb2989)
(ke 5 7 0x2d6a9a76b598918327aacb3e2ded78ac96b5fc564c18ac96b5fc50cb71532b24f8ac96b5bc9d)))))
(br 123
(ke 4 4 0x564b5b5ed3ab2b28aca962fe5bd47)
(br 87
(ke 5 9 0x564cc8c1a965ac9c8b5a7635e18752c9dabec586a8b29af62d4713b5844eccc99d16551d6f)
(br 78
(br 163
(ke 1 0 0xd5)
(br 91
(ke 3 4 0x13e57d3d1a747457d3b)
(ke 5 6 0xc19891894eca9869d7f5656b302624ac8c757d8126ec195f5648e9531594ec9f)))
(ke 5 6 0x478af8d52a6c3854d8727c691eab29112e42dc54c9f3346051d04fb322cad395356479)))))))
(br 116
(br 99
(br 192
(ke 5 6 0x16b37e2d4c352c4c94b5dc58a8e296312af94724c68537)
(br 72
(ke 4 4 0x1111261fc444c4b5618a2759d)
(ke 5 7 0x5642b2ac94b3549d2bc5c97732c8e9596ac54c5bcb90bbad6acae609d2e511)))
(ke 3 4 0xc917a354bb95e27d73))
(br 104
(br 99
(ke 5 9 0x15f0b93343d4910bda8e2156f0d2a8e52c6bdab51c9e8c597f52c21465b323c8a3a36bb8d095f0b54f569)
(br 180
(ke 5 9 0x1731893dcb295f5acac9653062d6b786bd652e67ba8654c37e594ff13e2de47a762fe57d4b)
(br 187
(ke 5 6 0x4dd4b27651cb91b11473d42d57346c6a4c49992a46bc9e9872e652cf7)
(ke 5 8 0xac85c5430f22e5435645653b0af972a58a593b2b2cc99a1375bca3))))
(br 99
(br 156
(ke 4 4 0x15f5942856f2e61595ccaf)
(br 163
(ke 4 4 0x2bcb28990af2fe57d851e559)
(ke 5 7 0x3c9651770795943d569312b28af57d4b023ca752d5316b0565695ac564792d53d)))
(br 102
(br 71
(ke 5 6 0x1472760b64e864a962b8594b951caf183356242a396218330e2d94b15f14716ca58b52bc93)
(br 79
(ke 4 5 0x2e44988110224d3950c9d94b5a4790792ca60d59)
(br 87
(ke 5 7 0x1592722b252c5714b5a54b564792d61fea18bd9874ec9307912627547)
(ke 5 6 0x28e3bb423c8f25c97a3d45a53b25c51c4598728c16cb488d07925c9d))))
(ke 5 7 0xec96b24d590c2ab25799116562430aaca7213d2deb996509352d69))))))
(br 75
(br 180
(br 105
(br 157
(br 183
(ke 5 8 0xd519214e23cc3bde6bcb392a12a5385489516e4786ab3a3423ecd7b0ee185b9112b2324d1)
(ke 3 5 0xe9b3e66d5f29c59cf7))
(br 175
(ke 5 7 0x19b5bcc5a7a5fcc59d352ca71c31af5bd3313354c342c597d30e56539)
(ke 5 6 0xc5a96cf9872ce16e27cb2afe24466a225c454d591535956f)))
(br 108
(br 175
(ke 4 6 0x18330e29c4995e27a5bb1612a61c61caf5bc61d53)
(br 183
(ke 4 7 0xb2a722b29e8b723ce18af0cb61c68a7626647553)
(ke 5 5 0xc1ab2bb91d17f5945ecbb857b0e9d8625973066bd53)))
(br 116
(ke 4 5 0x4e97a444c704e98ec08af)
(br 104
(ke 5 8 0x29631c9d8a9332cca7654ccd16f2d48b30e18e8d8b78a18c58bd9fe9d97f2dcf7)
(ke 5 7 0x296b7a76276b3847b3a276595432bccd2e48f15e11ebb8b793e11eaf99614b594c7)))))
(br 194
(br 108
(br 175
(ke 5 8 0x70cd5316a596f2a64dc69d4708f62cb795e19d564c30af6042325796ef98499472de54d87)
(br 183
(ke 5 9 0x578b76ece19876853b306342b28744d091e595471a165c51d53)
(br 207
(ke 5 8 0x934ed3b34e664664c70c72ee9bab211e88832c354c723d470c313e34d53)
(br 79
(ke 2 2 0x6049b93d)
(br 231
(ke 4 4 0xbbafe60d5952d773557f34ea3953)
(ke 5 8 0x35634e5dcc1a962b29e942c5aee59c4f583296306bf95e1595fc1992bcc5b5ebb8bfacaa3953))))))
(br 106
(br 71
(ke 5 6 0x594af5649c857857ab2698b50b91967b81e5651963d4c7)
(br 203
(ke 5 5 0x2845cb121fe54d391893a4af2ca6747f8d599d5fd59)
(ke 5 5 0x7a8b7a7630eb298e2bc594cb0c30a12bd3b1e4264564578f23a59d)))
(br 105
(br 116
(ke 3 4 0x33a604cb15f28e46895)
(ke 5 10 0xa3855b12548690a92642a46d0579721ea479222de2de48a725e84e96213632c23cbf8af2e4cd))
(ke 4 6 0x5aab251c2d4cb1474442545659d2f4c7))))
(br 108
(br 123
(ke 5 6 0x1a2d79395642dd3b2961562fe5b8d197f0b908132daf2bd47)
(br 87
(br 183
(ke 4 6 0x266a3a66a3b564eda513d65c4f55f0733564e587)
(ke 5 6 0x51daf3249da3261d4708f2ad8b0c92b235e6654735451d61))
(br 195
(ke 3 4 0x54cb79472c22de51cb7)
(br 78
(br 204
(ke 4 4 0x23cc31fcc7047afe5b8a993b11152c9f)
(ke 5 12 0x4c831c8f32e31c8f30226c50ab26181f4a7136648a58c932c55851d7f0c723cb71111962dc9f))
(ke 5 6 0x5bc4f91e204508584c329c464b951c88a6e9b956ac8991f46696e0fa334c966479)))))
(br 116
(ke 5 8 0x7f33a5f4a389f2858111b07f6ac2a43f93a5e8ba8a593a54d1131c674af)
(br 104
(ke 5 7 0x19951c9d96e2ce6591b15919218151cf51670a9335110b51526598e27a17f2dd471af4ecf7)
(br 99
(ke 3 4 0x2725e8f519614232c79)
(ke 5 10 0x18908f5645c91e102649992b2a385aa7a2fa9d8559874e4334c30f715e15e3c84084e4813348f15927ccb)))))))
(br 116
(br 87
(ke 5 7 0x2b2cbadebb91d1115f460446d9d57cc70b9199354c58acade6c971)
(ke 5 7 0x65a964f45c93a29ec493a52cc0aeede8b795f2a64586fd8146cc7))
(br 102
(br 106
(ke 4 5 0x3c87a91e26c15eb78f2b99022727fb2e24ccb)
(ke 5 7 0xc511e4e8665652ee578659eea59652a65649d8ac84095e664a9b7a3dc9f))
(br 108
(br 123
(ke 3 3 0xc596108f5bcaf)
(br 204
(ke 5 5 0x50c9f2caa59530af4ec23c4f86297f2bc266638af5bd59)
(ke 5 6 0xc311e5fca783155931c2a65c93e3165646bc6aa7616560c65d775bcaf)))
(ke 5 7 0x3d539192478cb0a59531e59d03ca722d431491594c70cb0af594f7))))))))
(br 123
(br 112
(br 159
(br 108
(br 89
(ke 5 6 0xd314b08f5accf062d735acb752ccc96f31658547062cb75ccb0851d4b2ad77)
(br 105
(ke 4 5 0xb09652d42d4d516b28e12a499720952e4ab)
(ke 5 7 0x4985ad630bf24cab1af306112b996e1422d46aa3a12a4dda118a5f8b08b91aa2ac2e4a92dca3)))
(br 90
(br 196
(ke 4 6 0x1667f8b9132b287f8b74ec6356b)
(br 192
(ke 5 8 0x2e29b9611fe314ff0ff2cc559a714762c715616a459434d472d6264b9)
(ke 5 7 0x7a851db12e62ee594549771b4c58b93d5a95c46a561)))
(br 102
(ke 4 5 0x5ac4e4ff2d62dd736346353b)
(br 84
(ke 5 7 0x33c5985997e19e1265db3269ad63fc6d6344dd9f0b59722c65593728e3fca3)
(br 81
(ke 5 8 0x1fe31a336355732cab58b5b062e6bbade5dc2fcd51a62c434cb90a12dc2d6368b73153b)
(ke 5 6 0x10a9d956628a113b5cc6d05ba76214d305bae634d65))))))
(br 103
(br 108
(br 89
(ke 5 8 0xab6042d4a5965204a58b966416c55b1609f51d6114328eb791e2c2322478ab5ac59537)
(br 92
(ke 3 4 0xb295928e5acab)
(ke 5 7 0x23c23c41b06102b196b284ab05f9021562fca928c2ac23c58cab14728c59d6b2fc09a0f4a32bc95)))
(br 90
(br 84
(ke 5 8 0x18d29649b1228652d795945f4a1aca51d79322624a10428ae28e8e85593724d81)
(br 140
(br 80
(ke 3 4 0x14326e594b9981)
(ke 5 7 0x7aa8e52c2d67aa865c4a39ea5ac9314b5cc2bc498d9943784c6aca3161fe2e54729e5842ccb996b4dd81))
(br 92
(ke 5 10 0x181595852344f9064749308e8ba7a91e2bc1265654b16550ca38a59472ac85)
(ke 4 5 0x18a5945087f97d604499812cc628e498128449))))
(br 102
(ke 4 5 0x2c629659aca5c4bb8b9ad6c699f)
(br 81
(br 66
(ke 4 6 0x60cb996b28eb29732a4a10a12c451cd1)
(ke 5 7 0xc49372f217951d81284b985aca11592d6b999d142bb98d06d2a4628b159539))
(ke 5 6 0x1972ca5dae6368d36342861569caca2e6296598b98b36347f2a42159f)))))
(br 173
(br 89
(ke 5 7 0x28e5f8bd89cb1ab28f5135272b296e45c5bc1fc47956b58664b917758547364334ff)
(br 105
(ke 4 5 0xd951c5bc478b38a91bd791b48f2fd3b)
(br 93
(br 185
(ke 4 5 0xbf86f28d3b2d610a7f8b7)
(ke 5 7 0x35ec697b33e34a9d8a11ea36a7227235e68ccfa765183698d1990bf2a42a43687fb125aa765ed63))
(br 95
(br 80
(ke 4 5 0xc08b55ac4485e51d2a42ac4ed6b1b4a3)
(ke 5 9 0x58c9da6a3d8b758c449b2302bd9732660da4e45ac6293b674364369475e42762a46d23ca3))
(ke 4 5 0x508b510a2a4668448b788928cd9)))))
(br 89
(br 108
(br 187
(ke 4 5 0x9f16e6657f09f62cab13d2e6b0817e55a7a51d6f)
(ke 5 5 0x5bd656848e8b7acaa38d08c0a8ec18c688eb0a5856b))
(br 102
(ke 4 7 0x28e5649b94b272b2823d470d995ea5aee16e5dd73)
(ke 5 7 0xc50da2ca52cb517317e565613fcaf302578bf51c5096abb8a3857aee344a9)))
(ke 4 6 0xa393b2dc5853b674b9ad623cd92fc4eccd)))))
(br 106
(br 103
(br 108
(br 81
(ke 4 4 0xbd1421ea4a97a2bc204a10af2547d)
(ke 5 8 0x224b92ac4f8a10b915e4a8a39832b2156b58af24c254b183696b0fa6986992e4d84d89707d2d4cb))
(br 156
(br 178
(ke 5 5 0x56c55b1a629623687a9821a6908b985096232e62c9b06d634a3)
(ke 5 8 0x17328cd326c559a15a4f53d4a367d73173284578b9996b582f49b1422e66585a5732bd59))
(br 144
(ke 4 7 0x1632862864d8a1942ac8b929e1a22e547)
(br 96
(br 90
(ke 3 3 0x93172172578a1)
(br 180
(ke 5 6 0x26c50caf26c5189515eb98475730a367d735ac52d6524d3f5acd329e34d6b0b1595432fa52cf5)
(ke 3 3 0x5643491a224a3)))
(br 180
(ke 5 6 0x136ce8a1ae6196564935cc2e4af065b76b296a0d3224f5)
(ke 5 6 0x5ccac94367c32c9321cd1474a59422bd590a115e2ac6328624ccb2e4b5))))))
(br 159
(br 105
(ke 5 9 0x62c2d5892dc2ac4992669c55b1a2f4c13d45fad25b8b28bd2d46359f1a70de2dcd95ac36547)
(br 93
(br 157
(ke 5 8 0x146d78d2ac2272b983d4995ad7335ecc85ad396445ac19a40b8a306645655a42fd89)
(ke 5 6 0x4e42acb48378d196eb9ad6595830bd6245a5711735acff0a3169594664b496b5cd77))
(br 91
(br 108
(ke 4 5 0x1ea204b928c2056305e94658c9b)
(ke 5 6 0x16c449ea9c8792742f45cd1d0a13d4c128c6745e94623a499655a4b5))
(ke 4 5 0xa315628d733226cac615628c935ac66547))))
(br 96
(br 105
(br 157
(ke 5 6 0xb099f5848f16127c2deb49622fa4d85897d09f26cbf)
(ke 5 6 0x50c5a45ea7a0ee5fcd927c484ac97a18b364f551c2d66c9651a55a517))
(br 93
(br 81
(ke 5 7 0x8ba8627a50d65173306594bbab265d5960cff2dc7f9775bc2649f16b2b224cbf0992c53b)
(br 144
(ke 5 8 0x16b0f52c62eeb9a72b2ac6b597d2b20a61feb5ae62dd3b0ac9694ecb59262b25ad43)
(br 180
(ke 5 5 0x3062d6a18a59435cc12a7aacaac943162286b982c58b24d3b)
(ke 4 5 0x159286286b99655656b33e50c5ec934ec6d))))
(br 91
(br 81
(ke 5 9 0x3d45e8998af23a319ea2bc7f857afe2fc58ad613e2844a8d91e42f4b5ab215e3d4d1)
(ke 5 7 0x50c4d97a1365796a07ab06b492648418cd91730af2ad33))
(br 81
(ke 5 7 0x16158d171265644dcff13d5dc2bcb2a8e13a34886932b0856c9926c5ad7709b5653b)
(ke 5 6 0x4ecb5926276b189d89daee564d958cab04ecfb5ac55ae609f2ad33)))))
(br 173
(br 105
(ke 4 6 0x2dc4e49dad627c5fad65c45857f2fa66547)
(br 101
(ke 5 8 0x1613325a53b2964e5730b70b71772fab7823cbf3fd3b58c2dd33)
(br 93
(ke 5 7 0xb994b0b48b39eac18b5ae69c89f2e630e478bf1cc664c4b4e908b708f17e5aac62de27c5f97d28d3b)
(ke 5 8 0x27d39365472765ac688be51816ab191e5585c81ec4ec632844783644c946629361363645c8cd2acbf))))
(br 180
(br 75
(br 157
(ke 5 10 0x585a5336594c48589616bcb70bb3fcac8cf82ed435bc6bc50cbb316c1afa5dc5ec6bcc3b065dda3)
(ke 4 6 0x1433122ed432fa8b9771432ca52d83))
(br 68
(br 157
(ke 5 9 0x9d6345f44f87dad6c597d5bc7fb122fc1fedbab22e62e65185f97d60d1d)
(br 122
(ke 4 5 0x22e3fc5b97634c7f996a186996e2ad6b)
(ke 5 7 0x16ea18cd0b73659d11733a698b592633a5ac3fd4332c47450d6b09d139296d2ab206593aa18cd5c573)))
(br 108
(ke 4 3 0x156408952fc5ba8624ccb)
(ke 5 6 0x2acaf1ea2fc50cab17e162b59469d85897e9d94b2865d97b35e52cb7a864cccb))))
(br 75
(br 187
(ke 5 6 0x674c18d1a7651a723fd612cebe8ceab252d630a315632d33)
(br 93
(ke 4 5 0x1834ec6988b9af594c19894ed63)
(ke 5 8 0x13b28c588b293b2ac578cb0ff1831a68b85ba763188b8cb1fe2665b89995616e51cd323c56597)))
(br 101
(ke 4 5 0x11e2de6bca108f17e2ad672e6ac9472964cd9d)
(ke 5 6 0x6697e5f89b2d45acbf274ab1391423d4a30b51ea23d6b18c5197e2dd3b2ec27651c5ad592fcd9))))))))
(br 108
(br 103
(br 85
(br 102
(ke 5 7 0x5954b2e651c2cd6b02048f52d8309caca322b5ac618319d58c8f1635ad59)
(br 92
(ke 5 7 0xb704fb2eac8acb06c490a5b8b9b42204acaca30634d470b18ae34d6b)
(br 52
(ke 4 6 0x595913162c2c198151cac8548951ea2bd6b)
(ke 5 8 0x2963d8c485a28e8e88121460cb196b5649b06d04f95e508579021025a8258af254f5))))
(br 155
(ke 4 5 0x5644d8ae2bc604c496624d6b)
(br 134
(br 105
(ke 3 4 0x143286c48a1acab5959)
(ke 5 8 0x14718950d596453f28e6bc4fd731832d6a196628632cb5ac62b2336b28cd8cdb06a384a87d5aca3))
(br 92
(br 101
(ke 4 8 0x811a1286d396e2e64996f5942cd5917751c58d6b)
(br 181
(ke 3 2 0x549365ccb3)
(ke 5 8 0x16f1a128e10a5baca56424ca3ab260c2d9471a62b21064985b52c8f08323a10aac9472dcb3)))
(br 176
(ke 4 6 0x11e59a8e1472cd8326a5ac5ad89)
(ke 5 5 0x3e8fa418cd20c6928c4f96635e2cc6595e2c65acd32cca31a6166b59ea3348f))))))
(br 91
(br 89
(br 159
(ke 5 8 0x5fcb79693028e8d0b22b584fb06136c48c89472e635e60428d69322c1aca16321a584d598b5cd77)
(br 183
(ke 5 8 0xf1a7a58c595435ac50d8318516b2c2d0a8e4d458d77)
(ke 5 7 0x8699a26cb0866b5e2b22cab585c84cac22d65dd8b4f45a543435af62ccc8c2b2235eb098751d7f)))
(br 85
(br 61
(ke 5 7 0x18a5f936398af0bfa8e53d3313d276bb93f2042a59158c1cca3)
(br 96
(ke 3 2 0x5948e9362bcbd)
(ke 5 8 0xb58c49694744744ecb92b23d5771634fc3c88f08f214b908131453ccb14f26c172b189b4fc97)))
(br 105
(br 79
(ke 3 5 0x13f0e61f48f5bc86961)
(ke 5 7 0x4787d10d1eab284185bd3b2ca2b9721723125aca927e5496f4ecbd2b251c9710d3051d))
(br 81
(br 134
(ke 5 7 0x23ab793e594c48c093b13ec18cd96551c5a5591872fe2fd6b)
(br 183
(ke 5 6 0x2ee5c85c902d6860ad61022e4d109f102274204474b91f53f)
(ke 5 6 0xf64744f8bf86293e2fe53d8b1895a4c4a3a27d3f2e46045c85c97927c6284fc9f1f561)))
(ke 4 5 0x58d1d2ca4b8b78b792ebb886858d6b5bc7b)))))
(br 85
(br 89
(br 163
(ke 5 9 0x736bcacb06264628c0a3a62c62cd7a66bf8d08bf11eb78a58a5b026453f)
(br 159
(ke 4 5 0x11e5956333415cb916b0d0ad6b9aee2e65ad83)
(br 79
(ke 3 4 0x2b2ac94b5dc9a983)
(ke 5 9 0x8b96b1812d6ac856da727ab59352b2bb8bb94b60c8b91e1a75656f09b0b5936bb85dd59334bf))))
(br 105
(ke 5 7 0x14f2e417258d3f5ac5647a91eb78479369d89d93e18256ca796f13e4fd47)
(br 95
(br 159
(ke 3 3 0x16b2eeb18a3)
(br 96
(ke 5 6 0x990d25648523a0a38d2136ac90a4f83783493627c9d)
(ke 5 8 0x2d64cc474999635dc5dd1d5ac674665676b4276bb91e448998bd9332e6228b297758d5b)))
(ke 5 9 0x1971776bcd388b89da96435592de4d5771992c2b5899a8e5794f))))
(br 79
(br 105
(br 172
(ke 2 1 0xd190d)
(br 139
(ke 1 0 0x7d)
(ke 5 9 0x5bc3147d16126d7f6048f13a0fab7a8e21a2fe27eb7a8ecd849b1213a2b6478b7a8e8e8d096f59451d35)))
(br 89
(br 163
(ke 5 7 0x64459587296a59813222fec3b1618161c2fe47a9630e5197214b60467d835843223228cb0661d6f)
(ke 3 4 0x5cd59286286a5935))
(ke 4 3 0x1475e4b91333ecbf98351c9b)))
(br 105
(ke 5 7 0x7d23c4ba3a47a760dea38932e42e425d1716f16f25c13a2e46f4fd3b62c45d61)
(br 73
(ke 4 4 0x23a47b164dc684b58b48b362561)
(ke 5 6 0x40946b094b23c2cd6f1831832fd6151c7b16314615e23c972e41ecc4ac22c65cd6f2cd17)))))))
(br 163
(br 183
(ke 3 3 0x1d12e25e4a92f22d59f)
(ke 5 8 0x16e16ebe8cf17d2ac8e8b323c2dd3f17f2ac474cf0cf5958b067c9f91ec5847b0e5fc9f))
(br 157
(br 159
(ke 3 2 0x342b79a127d8b)
(br 183
(ke 5 8 0x47b124d423cab0ab5f42d25eb420c12ac479322ca474b70b731a3429a860afa2d49f)
(ke 4 5 0x27c5a44793e60afa2e59f)))
(ke 5 6 0xb32deb49722de478d098d0b95953f1562d616b3057d15616a12a2d5651890b55956b2e4cf))))))
(br 125
(br 116
(br 96
(br 99
(br 79
(ke 3 3 0x16f5bd5915965c34d47)
(br 94
(ke 4 5 0x16e3fd7718628e2c461b0218151d1d)
(ke 5 6 0x57962162b7947058ae67f8bb93909d4f4a396ec08d916b55c2d54b2724f4c3)))
(br 105
(ke 5 8 0x24c9d2765f962af93b17613b4756f09b13a2fa48a8e4f84e88d1625b82548f30c2dcb9)
(br 97
(ke 5 8 0xd90aa244c08b913b4742b29b97a26e089564c91725a88d)
(ke 5 6 0x1762f413a3485f8852bc2dcbd5dd590850b72f44ec9d474c9))))
(br 108
(br 106
(ke 5 7 0x312348b92fc2d66194731c4b82e55f27651c9f0bf1992eeb185989734d59)
(br 97
(ke 5 6 0x16315eb59595bc5dc5dd6f31c2e59916b0ce9812bc255995dd37)
(ke 5 9 0xb791727e5d902af869a764d4605470d35649f0bd16313e638f61724dc93)))
(br 105
(br 159
(ke 3 3 0x2bc4fade9d947)
(ke 5 7 0xc313ebe9712b2ab8b8ae62de5f4d0a7615f5ccd7b166acb7858ad29d9660936040955658555c97))
(br 99
(br 159
(ke 4 4 0x17ab59d35ad733fc28d47)
(br 89
(ke 3 2 0x6496ec08c356573)
(ke 5 7 0x66d4755c28427cab986bb8ac86049d5dc1ed631865e857ab257c2bd6b16b5cd3d11752d69)))
(ke 5 9 0x5993f0bd5acbb9390bd4fcff0afae64f9761661925d95e0bd2d22b225d572d45a4599222a4c3)))))
(br 108
(br 159
(br 163
(ke 5 8 0x146604644c7063863b02d989f2cc5bc9d30213ab087458131c9f2ca354d3)
(br 157
(ke 5 7 0x27ca70a313e49ac6b1ad624c11eb79a62ee27ca32fc1466995e0c93225fad6b79ab12629cb3)
(ke 5 8 0xc7146b78c89b32865ccbb5acab0671ab13a49ade594c934cb18c58932cc8f0931ed5f)))
(br 96
(br 97
(br 87
(ke 4 5 0x5a85aab218e3aab216f5ac6f15924c95)
(br 175
(ke 5 7 0x5646496b5bd3d10d2de9d85fca713ea58c089f4dc5fc378b79a15ac564c9137604c7)
(br 183
(ke 5 5 0xc29395646f2f5614eda11a1594564cc9a11a14dd77)
(ke 5 7 0xa7306306342bb93e6849f30613ebba76302b5b3e0665831375dd591b57f))))
(br 100
(ke 5 6 0x1650bf51c5b55f0bb13b2fd7709f2ac6a97e5fc5dd5f5649b)
(br 79
(br 172
(ke 5 9 0x10a26cab13327a0a32454731c5c9371a130ad194b18e332bb93724451cbb97b2fe06d69d5f26cd5)
(ke 5 8 0xc095f0a31a69d9a74ecc18c0aca50c936840afb424dada17719f2bed098ec08275a12e54705dcbf51c69))
(br 94
(ke 3 2 0x6398e4d8ab5dcaf)
(br 73
(ke 4 5 0x1651a4bf6842fd591666a8af)
(br 61
(ke 5 4 0x5bc9997e5193318ea3ad636ab218ea38565472ccd5)
(ke 5 5 0x172b7956b5899a66d097e55a8e1b5775bd651aa5f8af2ad59)))))))
(br 89
(br 187
(br 163
(ke 3 4 0xc72665f97f2ac61c9f)
(br 157
(ke 3 2 0x15e2fc5aca7)
(br 158
(ke 5 7 0x23cc315e64ad222e30d590c358411e619596042c6b7ad61335bcab)
(ke 4 4 0xc722e2fe578c393e2de61ab22ad37))))
(br 208
(br 163
(ke 5 6 0x11e69b165bd652d62de585ad19913e5947b191306584d5)
(ke 5 7 0x45caf82bc47a2e13ec59a723d5f52c6ac428d996f23c51a760bf2ca9d8d527230d6b))
(br 163
(ke 3 3 0x274d30c7594564d5)
(br 194
(ke 5 7 0x5ad8904798611ec48c49aaaf89d94b5956327669cbf67c9f15ec18c1afe2feb589b9a757d59)
(ke 5 6 0x5bc578c4abe2d657d655acb295f16b5bcc1a7616b16b4ed99117276b786456f57d59)))))
(br 180
(br 181
(br 95
(ke 4 4 0x13a6a9aa60c5dd6f4ec5bd3d)
(ke 5 10 0x1ecaf1a61922ec2ee6856f1bcbf93a57c1bcd330c1ec6495e538618b7a7a664c7))
(br 175
(ke 4 6 0xb962cac9a615934d6f0b798657987)
(br 157
(ke 5 6 0xe628c578931611a15bd5913a325991991595bcaf30c2b23256f18724cd3)
(ke 5 5 0x665831650cc986a5aee13e665a51928b8648cc95e1c52bd6f5dd59))))
(br 75
(br 163
(ke 4 5 0x4e8d51462ac5dcbf0bd2ca27cd3)
(br 187
(ke 5 8 0x9b94b30cc384f82bd37332619874d45589bb322feb188695e2c6b79863324f8cc9632ad59)
(ke 5 8 0x45c60da73362de618af30e34da11a35653b0af2de5fd65)))
(br 95
(ke 5 7 0x3126653d274b183995e15e51a762c62bd590ab4cc4cd47)
(ke 5 6 0x22e176232338bd27457d1723cc31590ce61c2de519864f83125484dc9528c2f48f30caf)))))))
(br 159
(br 105
(ke 5 7 0x9318d5cca3830a4792651d650b128e146648d39269d8d694e14ec4a7614ec08c6aca2bd6b)
(ke 5 7 0x5cc366498519733fcbbaca15eb58afae2594b515f334bb8b0a7651cbf))
(br 89
(br 187
(ke 4 5 0x5bc51ca596ecc97e2bd3b3342bcbb)
(br 194
(ke 5 7 0x276698b098d2965a93b16e698c315e2eca91592ca4e45853b16551ccd)
(ke 5 6 0xb94ec1e4489762bc649794ecac8aca961622d6c69614e4cd)))
(ke 3 4 0xa91525389d9862fccd)))))
(br 127
(br 116
(br 99
(br 159
(br 94
(ke 3 2 0x5cd736045ad63)
(br 136
(br 89
(ke 5 7 0x1622ddb35dc5cc7b0d5abec485c8e15c4a3862dc305cb86b38d69a15cd6b)
(ke 4 5 0x2ee5acaf8b5ae6254911721724e9460a35cc9b))
(ke 4 6 0x122604b3146302176bb9ad2cc518af5ad73)))
(br 156
(ke 4 4 0x2be4d4708d196356456553)
(br 158
(br 185
(ke 5 6 0xc0b7a64ab25dcb8ad209d5645657116b13ac09662c62bccf)
(ke 5 8 0x51c27416a61a36302b197a19e1325995e30258ccb04c96a13a6a96633caf16313a5e8274b332d9d))
(br 163
(br 101
(ke 3 3 0x1792cc9d0b360457cc1)
(ke 5 6 0x30233d8117a6091128c4d95b15e4c8b11771ecaf1aace9771e46bcaf17f27427591444b3))
(ke 4 5 0x2e632c67865ab630428d33)))))
(br 135
(br 192
(ke 3 2 0x33ca94f42d4cb)
(br 103
(ke 5 7 0x46a864f4599520551c2549462225cc910a927a4e4bb)
(br 101
(ke 4 4 0xb35aca927256c2e6af865d735653d)
(ke 5 6 0x2225ccb482d5592cc5644e8af565732746a8a91535ccbd0e1444bb))))
(br 96
(br 103
(ke 5 8 0x5e45e97330cce8a19962b2b98fe33ec082b2a1ae62f4c0ad21262bc910af09317ab998118132ca3)
(br 97
(ke 4 5 0x469792f446ae607f4e55f0ac96a64981)
(br 101
(br 88
(ke 5 7 0x1475c42764eaf23497ec3a8e2f2b983696628e5185fac6c091d)
(br 100
(ke 4 3 0x10acda7628d4754ccb96f5cd43)
(br 73
(ke 4 4 0xbf17a1a48e8a23023497e57c27d735648d)
(br 70
(ke 5 6 0x4e4bb9911a12e48e82cd3b6041462e64f8fe14627d6f17b51d59)
(ke 5 6 0x2f2b99810f22e613aa997e17643ab227c8e83f95f1a4bd)))))
(ke 4 4 0x2762764eda954c2f454d3b564bb))))
(br 101
(ke 4 5 0xb5564b9ab29e96a2cc2a59d54ca1947)
(ke 5 9 0x1862f4b989c89c8911592f457d3f675b36355f2ee5ac5c53d169564a9ae65d8214cf18a27581)))))
(br 112
(br 99
(br 159
(br 89
(br 196
(ke 3 3 0x2ee5acaf965)
(br 187
(ke 4 5 0x122264b9b6662c7b0cfb32b58ab)
(ke 5 6 0x2226456b0b7b5eb28d99a15cc2ca54ae25ccb962c265916b45c47a9625955f)))
(ke 5 8 0xa91722ecb296b5cc5acab09358c19253854972314a3))
(br 103
(ke 5 6 0x932a617354ca32c65c95eb18b924cb50af2a53d0b91af2cc58cf516b2bd39)
(br 89
(br 156
(br 87
(ke 2 2 0xf2ce965)
(ke 5 7 0xa995f24c24d996cc6ab4ab29536bcaf9ea2ca1eac2ac60f2334549960a911b2d5650a932d9d))
(ke 5 9 0xa92ca8d8d51322225185ac55952658355b32bd470b5aa699815ec49852a42b22b2b28f6354595892d53d))
(ke 5 7 0x46c7b24cb289eae62e624cbc96227c4caa66585e4cea6a1af2f29c8c559563))))
(br 102
(br 159
(ke 5 6 0x17329c4e42ad110c695e28d732cc598c94445c488abe0b330e9ca7618d4e4c8999594bb)
(br 103
(ke 5 6 0x29d8d24c4594e8885fae62bc204c51650a944415ea19535ccb3)
(br 173
(br 101
(ke 5 8 0x342cfaf20b354c5997954cb10b15acb1a721631665ad392a42cc2c461cb367d47)
(br 91
(ke 2 1 0x59939)
(ke 5 8 0x2c6156458b2a360c6ac29d8634b323c5fa76bc8664d4aca9b823c634b324c1ec23c23daf2cd3b4e4bb)))
(br 89
(br 187
(ke 4 4 0x15e2ad4728c9cb0e5cccb)
(ke 5 7 0x31661cc2835e9caca0bb4ec8d4e5a163432c1565cda14ec32d5358409cb0e1e5a14ecb1))
(ke 3 3 0x5cca3266ac947)))))
(br 93
(br 90
(ke 5 6 0x9c91b0f611e9fae64e49e9531ea5982e662c9346ccf)
(br 66
(ke 4 6 0x54d6526a4ec99ab626ebb93f)
(br 156
(ke 5 6 0x1ea29c1e4f515e6a96611a2bc9d97e1852a42a47d1791662b6548991b4cb)
(ke 5 9 0xd51992a4369a21325f8c52320fa234a956c244b313d0b9a7a5499e1662a53f))))
(br 135
(ke 4 6 0x15b16308b2a4358a350c35ea1a725799e0af50ccb)
(ke 5 7 0x15f18ab29732e6c686f2ee0f618daf09fae6499660b0966c2824d6556cbf)))))
(br 93
(br 156
(br 179
(ke 4 8 0x2d6254adb1a33c5996b60cb18c7)
(br 197
(ke 5 7 0x7912658d5f1d14ec4dcaf93b6242ccb1aca30a312bb84e9af5a4608b2b0e26553)
(ke 5 6 0x5acbb95f18561d5f2d65fc54d773224c8792fe59b82598af34257c57c634974ec1663789954daf)))
(br 159
(ke 5 6 0x6084c8b892ecc8519922be366c3b0e60c5948f6bc26da31a133ad0ad65c42cd655cd69)
(br 158
(ke 5 7 0x1652446657130e6bd5b04ea66bb84c96631ab4b122d624479)
(ke 5 7 0x31257cd48625bd18b7a5691991924858737e316c197d5a4265894ec5c454cadb1232537))))
(br 99
(ke 5 8 0x950c128c658489362d6304b313f1664f4b31822544da72272c48b219628c2d24e8c10b5b4a4a9663c8c9)
(ke 5 7 0x91047aca6085dcc14e444866966272c6966ad85cad209d4e5771692c45a45a4bb95b4e479334cb)))))
(br 135
(br 122
(br 105
(br 89
(ke 5 8 0x1a126627c9a94613ea18c598518b4cc8f54c28cd394333c62cb7)
(br 103
(ke 5 8 0x12ac5ad66242ac6aaca18e16e2e55f4f49a89aaa617d156a98558d515326d6b0952e543)
(ke 5 9 0x54c11ec597d3525bc2bd9719762cab5ac8f1aa3664f8b596f2ac3545eafa26664aa627a286b596e56c89)))
(br 103
(br 108
(br 177
(ke 4 7 0xa1aca324c49892f2bb8c4b069a95f2d626a2ad53)
(ke 5 6 0x28654cb360ccb52ca5b06a184aa6a126af86a9435acaf))
(ke 5 8 0x1561162bc5ca7215e5a82f9762bc910b93342cd772bca982ec8b1432bd6b4e4d52ea0b538563))
(br 89
(ke 5 7 0x5f54b2862de9e93313352d772ac364b713d1b24e55f)
(ke 5 7 0x6cd992ac5bad657c2257d15f25c2f2b996b56c63ae64f4a5a662f2b195627a4f855a722dd77))))
(br 112
(br 105
(ke 5 7 0x1926ecb58a98539a129cd51560af2a4b950c2545ccc71562fc3645ac5cd79214b94e4cf)
(br 103
(br 177
(ke 5 8 0xdd9462bca98b79975ad370bbb5e35ed39670af2a65a9463346c906a58b5a8615250ccb)
(br 87
(br 165
(ke 5 6 0x3d861aae0beb2ec1a865cd772acccb0634456474b02518cb)
(ke 5 10 0x3062f2b997d6846f46f57d65c5f46f5836bd432be2865ad5705dae6bb8aba6a1461732ec594a35ad37))
(br 69
(br 84
(ke 4 7 0x55d532ca2adbd2be56c57d85)
(ke 5 8 0x1530b50b528c5da960bcab25aa860a12ac5c90a10a5f97632c2e6b59462d539))
(ke 4 4 0x18b50ca5979594ab3342acd9))))
(ke 4 6 0xbea2e156a58af19a296549124e577)))
(br 105
(br 103
(ke 5 6 0x54cb886cad6be8d90d95645659d172355a51535e5734e41aaaf8429725c53d)
(br 173
(ke 2 1 0x27d53)
(ke 5 9 0x9d2a66a84f90e5d8a915e2d6624b886aab25b8af96b2a62bcc90d52c45bc16e27d3d57c61423cd954cb3)))
(br 103
(br 84
(ke 5 7 0x26ec0971664c558c50caf13621a658fa15e312b192217624c11abb9532ccb9)
(br 108
(ke 5 6 0x1aa2b29b86a963172658c495958cb90952bcb304a95e54c9b)
(br 72
(ke 5 6 0x2d66a8b9272b591115e604c70a10b91aa578c08b95d4bb)
(ke 5 7 0x2fa0855cd6b3425d88515e675a91570c715e5eab20af2ecb9))))
(br 181
(ke 3 3 0x2ee55cad943)
(ke 5 8 0xb18bb5642c62e64f5772dc5a4932e6614930f627c52c9c95e59abe13d6cc5a452d7717d56d7317d50d17))))))
(br 112
(br 103
(br 208
(ke 4 5 0x2244286a92218e4a92ab59aa18e429b212a214b9)
(br 222
(br 66
(ke 4 5 0x46cc09792a6434694cc8a3af2604b9)
(ke 5 8 0x891266683a96a27cb308929c1b48b0b328c2e48306d24c7d0369262bc2bcb50a336495))
(br 92
(ke 4 5 0x9310a2149312a5a84588912654985)
(br 194
(ke 4 6 0x2249c8af2226a8b324418e4a9b2232364b5)
(ke 5 9 0x302ab9462bc5648d1532444596624c2bc364d522466cb997e1b22d483)))))
(br 194
(ke 5 8 0x31c5646256b4f46045d96b4ec57c5faa61592bd4b0af18e6c88d1722d5812d654d47)
(ke 5 7 0x4896f244cf93e2fc5782455f2de3353905723a21a4f85bd47354d9)))
(br 103
(br 108
(ke 5 5 0x18e4a8548b354c224d50b320c5792a12a58c9709524cb9)
(br 66
(ke 5 7 0x5189b23a548c72bc648c111b0c131c9105cd695ac444c0973244b9)
(ke 5 9 0x11a2d6564950d2488a90a95e5570b595e17226cc11712a5730be95e24c9e8bca8ec0911)))
(br 96
(br 163
(ke 5 8 0x2b28e981073274488a58d24f84f91a30219426c8d8c704db42bc8d0ae24e96215955cc9)
(br 183
(ke 5 9 0x30a5f4d08b4ae616e9d84f9b2684be9592445c826986e189db5a09f324acb2e11a2c56b)
(br 203
(ke 4 5 0x1a12e24ec912746386489354c9f)
(ke 5 9 0x322af97d2e229ec28b1b022fc57c638589532fc4faf22b25acafa7a30230c5c8605bf2d64e8c594f475a1))))
(br 89
(br 180
(ke 4 6 0x16eb78c917e2d65882356f2bc2449f)
(ke 5 7 0x17e5fcdf89c95e3595e5acd52a65f8beabe0af6bd8b2fea38d08d096b4ed6f))
(ke 5 7 0xa984e9265bc54c2758151c54c27c5b93a32e648c592e13eb58d52dc2d4c91712c41e4975bd69)))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube1_ : ClosedState 279 (0x100000402c000500000000000000000000000000000000, 0x40000052003a00000000000000000000000000000000) :=
(br 108
(br 172
(br 141
(br 142
(br 117
(ke 4 5 0x30a649a50bf274bd0b720430cb3)
(br 123
(br 94
(ke 4 6 0x16e33c538b31635acbb96f11e599563365acbf)
(ke 5 7 0xce88f14a4086d19d27c13ebbace14e1b45dc7993a0b720c7d0812d4b3))
(ke 5 7 0x30abf8c1ace322c799d34a5e8ceb32b79e632c3cccf)))
(br 87
(br 123
(ke 5 6 0x5dcbd13e2ce126d796e0a36bc5999e11e59cab059ad659cf3)
(br 103
(ke 1 0 0xf3)
(br 105
(ke 3 4 0x2de68d171a35ac3ed8f)
(ke 5 9 0x35e37a2e27c6181b4694bd30d7706f63c3122d6eb9835bcb382cd9163cf307dad6638cb))))
(br 54
(ke 5 6 0xab13e2fcf718617e17e559832fcc798619931eb393e7d8478b793e63cf3)
(ke 5 9 0x31e558d1177294f717e1ee5dcc793e13e748d31773ac2cc5dd6716729cf3))))
(br 183
(br 121
(br 206
(ke 5 8 0x1f23558f1932cc950b52f42667c86bd7731ee793a31e12a4e8d117a698598688b363cf71733265dd99)
(br 204
(ke 2 1 0x17f63dbb)
(br 85
(ke 3 4 0x6bcc78c7ace3ec3dcb3)
(ke 5 7 0x14e4a84a96a2e45e8598950bf966e493a1667b87d8748fe32663cd787f2cc352598d198f3ec69567254af))))
(br 117
(ke 4 4 0x952153b1331829996ebb8cf)
(br 135
(ke 3 2 0x13a304664d3)
(br 125
(ke 5 9 0xbd0f660c9d8a52bc3065793e30c624c79a50618b3644c1035591304d318f346ceabe0952bcab)
(ke 5 10 0xd188516b2e663cb71a633da30af19d6bd771962ee558ce9667b8e9)))))
(br 204
(br 85
(br 125
(ke 3 3 0x6bd632662bd8f)
(br 121
(ke 4 4 0x23c9994eb3b1e09d59d7f)
(ke 5 7 0x2ee2cc1b41b4b313a529ee43c6d19c95254c791e354608c785c86794a5990a5f89b31e6ecbf943274e7)))
(br 99
(ke 4 7 0xd28c112a2b64e8b339c2ee7389f22e7d8f3)
(br 74
(ke 5 10 0x4e86bd7f1365dcb315e1d634c8f39c39cc30599ce67850caf3ccb9)
(br 96
(ke 3 4 0x1a2449aa1b44289d)
(br 173
(ke 4 5 0x21e58c739065999e39cd7b4a274b9)
(br 206
(ke 4 5 0x1ce998f7204624891220af274f3)
(br 217
(br 92
(ke 5 9 0x552044885987b8af24ce72047d0b32140599ce2a9025283e93e0739662293a0f3214d1)
(ke 3 3 0x8113e1e64e8b3))
(ke 2 1 0xf7214e7))))))))
(br 218
(br 92
(ke 3 3 0x9d6145e8d1)
(br 78
(br 85
(ke 4 4 0x2ee7b8af5fcf321e0b331ce7)
(ke 5 8 0x738fa1ce16629cf31ee388e71865dc8b8e20a71c4f331c66cbb90f1e6d287b8799f21b589))
(ke 5 7 0x6081b4af2c6528389f6429a51a61f6b197a0e095e408f90c12f4d5)))
(br 125
(ke 0 0 0x0)
(br 121
(ke 5 8 0x814cc9f2be13e33a4095ec284e9f207107129c9d2f420429c9d2be59862429cb327495)
(ke 5 9 0x286558c899d33e63cb339c6755f0af156bfad630c4f93b0e763caf9a613639c60cc795e57ccf)))))))
(br 178
(br 199
(br 92
(ke 4 5 0xd8b166bc7b8f36643cda9)
(br 141
(ke 5 8 0x3dc559662dc23c579860ab2cccf0678fa658f518b15e3d4f3)
(ke 5 6 0xb187a9a915e3ed576f4d50a59ea12a244d56640c934dbd1cf6a56f)))
(br 181
(br 183
(ke 3 2 0x1a93ec674f3)
(br 212
(ke 3 3 0x15e67b162fead93f)
(ke 5 8 0x1f633a3d59d326614af3543dc798fb3828d8ef981057a86df834c798c71ceceafec5991)))
(br 217
(br 106
(ke 5 6 0x2d4eaafe43c6a55f0bb16a244cf62c658fa739021ee7c8bd189254af)
(br 204
(ke 5 10 0x19e2ac1667385b8b31af2cc8139c7d1e65c85786f4812cc950f71f6b18558f33d4214c9)
(ke 5 7 0x5995ebb8619f6192798a590f15ea59563525c9571a957d8b)))
(br 244
(ke 5 10 0xb51eacd8fa474afb3a172c48adb021ea6f4c90f30b53d4c0b220852b65c860ca91f41f4f51bd32599)
(br 235
(br 100
(ke 3 3 0x8eade62ceb)
(ke 5 11 0xafaf6615c11ea57ccd9b935ec58675432bec499118b2be56cc1b5219d0b3305436643dd63))
(ke 4 6 0x33ade8eb316bb9831e6d4989))))))
(br 160
(br 175
(ke 5 9 0x9568cd999d09530c9d1f62e47ab66254f30f5675cf0b361c30a6949504a9eace9a621e62d63)
(br 177
(br 135
(ke 3 3 0x30d9931667983)
(br 199
(ke 5 9 0x5e8cc956c68c699e35e5b9b12da2d63325b8931af33c584bd6942dc678d50cf3c46f599674f7)
(ke 5 8 0x19719d5fc678578b72d6ce9ee17a559ee2dda505f8fb6cd9919ebb983)))
(br 181
(ke 2 1 0xf29a5)
(br 91
(ke 4 4 0x60d8b2ced98698e763c62d6d)
(br 176
(ke 5 6 0x3dd8f1b52cd9963d8d29463da50c4b1a69471434da51cec797214a34a3ed8f1a52f56d)
(br 199
(ke 5 8 0x55b321e2618fb07a89f664d30d346c33c46cb33dc43c23c558b317333cf732c0ab6642e4d339d8b)
(br 193
(ke 3 3 0x57b3246db3)
(br 217
(ke 5 6 0xcb43c1724f9e6172738659263d452a2e35e5dcf317739caf)
(ke 5 6 0xf52744a8a571431a1eaccb8a3322759d5dc196528c58a533d9b)))))))))
(br 142
(br 175
(br 183
(ke 3 3 0x392e49665a8a5674f3)
(ke 5 8 0x614674e29024e89360c499721664d85b9e6182698c762c2045c84096a3d215e409e6324f1))
(br 181
(ke 4 8 0x2fc478b32de7b8c71c31df2cce70649a6ab8f3)
(br 199
(ke 5 9 0x1a62fe599ce33c11e7385999e7b86a99630c62c295990af60cf352c67563)
(br 193
(ke 4 7 0x799993ccc5857a36d98c111b56c56cc9)
(br 196
(ke 4 7 0x1ee6798b6ccce9e63327394a3365b8c9)
(br 157
(ke 4 4 0x5fcb71925f8648b75bc3ad77)
(ke 5 9 0x8d98b3320e0b3a3723e58d6e4ceb3ad9b8ac68d993acca9633ab194a11b3acb708f15733cc9)))))))
(br 196
(br 175
(ke 5 7 0x3546586998e0c929c9534c254af3cc17a6a8e2ac22b6639b15b42cc34cf50953ccb9)
(ke 5 6 0x46cab19ecc8c952c0b73dc73ab69d87d87b93356d6b))
(br 220
(br 157
(ke 5 9 0x739e356d9b2eecc8ab95e09f3ac7b8e73c439d8b1832eeb098f)
(br 193
(ke 3 4 0xb098b6ccb595b)
(br 199
(ke 4 5 0x55c55ce7674579572d662d77)
(ke 5 9 0x1a52e42ccc594a5842bcc90f119d34cb51ee30c6aab62b62bd1b11b58c39d8b18b5856b))))
(br 157
(br 173
(ke 3 4 0xcdb1a6dcc195f)
(br 171
(ke 5 6 0x6194a2e49d1a61a62be618bf3ec6586cd991775bceb)
(ke 5 9 0x2da7995e61c608d30c11025b4fb57c1e63ed5f29457cc9)))
(br 181
(br 122
(ke 2 1 0x798f7)
(br 92
(ke 3 2 0x9d614795e9)
(ke 5 9 0x1aa3e4798e718656c9d2c21ee1ceabb7a3485bc33d8b3e4ad8324bd18b3e5a91f455cb798b2be584a5)))
(br 187
(ke 5 6 0xab8ab9f20fb55cc918f63c7c94a196648b952c634274810f33255f)
(br 100
(ke 3 2 0x7d1f4fb2a49d)
(ke 5 9 0xc319e352748409662049d2da2e4e70e72941664096d16d30c529f619e7a81a49f93a3d41a4b909d294f3)))))))))))
(br 120
(br 175
(br 127
(br 97
(ke 3 4 0x2de60caf183196b18e7)
(br 121
(ke 4 5 0xcb19d16aceb0a19223ac7ae2578d1)
(ke 5 9 0x31e3246aa7e7a93b18327e73873b0e0a730ed99965989d832cb363c2ee678648d52cc2ccd167563)))
(br 135
(ke 5 6 0x6887a8599633442cc6189323ccb0b9133186c19b331e59b9e61ce7)
(br 115
(br 73
(br 105
(ke 4 5 0x7498234432cb115a12a344684b88d16bcb9)
(br 195
(ke 3 2 0xbf9662fccb)
(br 159
(ke 3 4 0xd996663cc198b)
(br 231
(ke 5 9 0x186186608b5857b0614b2bdb314b62cb307995e458609856ccc198b17e304618b92cc9d)
(ke 3 3 0x19f0d230c2ccb9)))))
(br 64
(ke 4 8 0xd493a31e9f9aa61cb319e34461ccb)
(br 181
(ke 5 7 0x1ea60b3ab8856b0a1ea4a8588c7614b88c12cc3226992ad48b88b32e42ccd1)
(ke 4 4 0x33c658cf254d318630e34d7d))))
(ke 5 11 0xb88d26a86a9d22e461b1e324af13b34c1b32dec7b9e6589f80d257b52244d51923459d))))
(br 160
(br 177
(br 127
(br 104
(ke 5 5 0xbbb7acc8c78cb63463c196559ead2823433cb53d59d)
(ke 5 7 0xceae211e22c6599963cb59521975ccc7854b3ab899e09d664d5))
(br 181
(ke 4 6 0xab3bc65c7b996588c315e2fc599a60f763ccf)
(ke 5 9 0xef2ac0a93dcab32c598cb3445c8de96215e126659521ea3bc6596a678658cc8a919d344ef30d8f)))
(br 181
(ke 2 1 0x3458b)
(br 176
(br 104
(ke 4 5 0x1a55b45b58f1a118b634d29262d4348852ccb9)
(ke 5 8 0x19e5cb5227617273b1a69431e16642956678599ce1a64a97235599))
(br 199
(ke 5 7 0x1965585fce71ee5995664c2bd1b0af28c2cc499966781724a85c956738679ee698598689ce33cc3)
(ke 5 6 0x17732c498bb8bb95e32da10599a233d830688936cc8133213a5c86a8c59724a8d1684e7)))))
(br 142
(br 173
(br 127
(br 193
(ke 2 2 0x5cc7a8e7)
(br 181
(ke 3 3 0x1c161c599961922a59d)
(br 205
(ke 2 1 0xf727571)
(ke 5 8 0x19d1713d432c67b025cc5c4e70cb0cb1eabe8e76fc3d45cc7a96a67ae239c33acb96732db30b8962325a1))))
(br 181
(ke 3 4 0xab2cc5f8b8b3e5fce7)
(ke 5 7 0x13e3dc738c28c133c39cf766c39c7ba76be85f4e75c437a694be99234233c6197d39d83)))
(br 165
(br 187
(ke 5 8 0x3425f4cf0cc9967985c9ce1ce6082cd9919633cd50f331c28cc9)
(br 115
(ke 5 7 0x3426a97f1725985998230c7049d12a608b915a2d57d)
(ke 5 6 0x1ee0a92d58f33c325830cf15e15e678d51a6c79815f4f3)))
(br 171
(br 181
(ke 2 2 0x30c738d3)
(ke 5 7 0x34c5f469afa779a14ec30c6993b39c199199304cf3ac4cce75dc30c274608c339c698664ef33d8f))
(ke 0 0 0x0))))
(br 181
(br 176
(ke 2 1 0x1816958b)
(br 177
(ke 4 8 0x3226a95630cef0ef32c65ccf06999e7b957)
(br 161
(ke 0 0 0x0)
(br 173
(br 127
(ke 5 6 0x3d4b3156bf987156738c30de9d261ccb0d51ce1cec08598c332dc1)
(ke 4 5 0x7a9aa77ccf2cccea7e3825c59f19d5fce7))
(ke 4 5 0x618344c339c33c61972254c09ce6991b)))))
(br 171
(ke 5 5 0xd1664648649827583256f6e4d0861afa759a617d34ce7)
(br 177
(ke 2 1 0x32cff)
(br 173
(br 208
(ke 5 6 0x6089f23cc90c91627f85fcd339c23c7f9a21a239cf7)
(ke 4 7 0xc91fe3dceb1a62c46187f9aabe8d99ce17d39d83))
(ke 0 0 0x0))))))))
(br 96
(br 115
(br 176
(br 89
(ke 5 8 0x1f2d48b923a2144a8951449d0d1234b915f5b48eb421812f57d)
(ke 5 7 0x9d352695c53aa35b4a5c89d6843e57d1772fa63c342af87cafa6984eb06478fb))
(br 197
(br 165
(ke 5 8 0x2e62cc24c478b93e4d3166be88eb060b3354638ab18f2e5650614d31a2499831f62cd5f)
(br 171
(ke 5 6 0x18f32e2d6999a61ea2fa758b2972678fb1a12fa2c42ca7c972354bb)
(br 178
(ke 4 6 0x21c599720b32e4d50b71832e449abe1ea558c7)
(ke 5 7 0x438679ea31c5a9265c9a616e2f649966166c18c185c9a62ccbb))))
(br 190
(br 78
(br 88
(ke 3 3 0x1ea1a452981)
(br 124
(ke 4 6 0xe24a8b711e8e8de2d655c83166168b9)
(ke 5 7 0x30a255e90f57042b67ab32d08705a157c18ebf8d1abe50d711a31770d2658439aa11e2e4748b331d59)))
(br 90
(br 89
(ke 3 4 0x2be63d591bcbb94b)
(ke 5 8 0x16252c2f4b891e2e26a8999713462e257cd331cc788723c5e86394a2ac6aab230a5c4b9))
(br 210
(ke 5 9 0x658d32f4cc9121ee4a86995a0ad52cab0f52b212a5e98e143254b9)
(br 54
(ke 5 6 0x1a6698ab21c23c69b1e1a639834c8f2cc3024a8a533221cc7)
(ke 4 6 0xe49516212a5c8254b31626383ecc72942c4d5)))))
(br 204
(br 172
(br 199
(ke 3 3 0xe79572e432cab)
(br 67
(ke 4 5 0x2142e5a3074b365fcc72ed4378ce297f13367577)
(ke 5 8 0xe92865c8639866741d25c8698c3275a50b291a2542bc8517731cb30d796610abf95615e2e4d5)))
(ke 5 11 0x1651770b731eb29f22f630d572e6594599435dc5ccb2b1e60c2dc52a76d0821c5998f59571))
(br 218
(br 92
(ke 4 5 0x344cfab257cb30b318ec28f9)
(br 172
(ke 5 8 0x569f6528e217a294870e9274498d50af03d97f1ac4998e598bf8598d55dcab)
(ke 4 7 0x19130a604c75ad572ca2e22e2528478b33d55f)))
(ke 5 5 0xb59567a8b593ab59652be598598ab63c15e3896b73c6396627559))))))
(br 117
(br 157
(ke 5 8 0x5649f23a2deb2b322fed08bb996342be8d0ac22ee4742d57d0bba3a2b2be93a2ee166c197d584c9)
(br 103
(br 178
(ke 5 7 0x8f18e3162ae478beb067a811ea190a32c7aaee2de4748512a2d41a4a923cc9)
(br 184
(ke 2 1 0x7a8c9)
(ke 5 7 0xbeaae60420c658bd5dc1a1106cd98eb98b9b0611e106c997317355c658f523d9b08f60c5645a97731d1d)))
(ke 5 7 0x5dc565572662ed57474475651eabb9920c717a3424cccb306ac8598c9594c3)))
(br 119
(br 176
(ke 3 3 0x2ee3ecfb1aa9d96b)
(br 172
(br 183
(ke 5 7 0x6a99e57956c98c0b06bb82f5bf0d52bda316b15633cc70674c730d33)
(br 204
(ke 4 4 0x6398e578579aa15e32cab1651aa2ad3b)
(ke 5 6 0x618d319e2bd8f4ccc32766a84ed7d2ac5ac6795a2743683682caee5e97d30cc7)))
(br 171
(ke 5 6 0x13b0cf5dcb28679f227cd30d32757d0c90649862ee244b15acc717d0af5acd5)
(ke 5 6 0xd552cbd1ea1925793b5f4b582bd6f0d099ebe87a86495e6a85dda131d65))))
(br 116
(br 103
(ke 4 6 0x6d18e46c23c5c90a2bc5e8cb)
(br 101
(ke 5 8 0x5c8be9592e46391d1624985c8c756c57cacade8b8c3)
(br 135
(ke 2 2 0x13eac95f)
(br 125
(ke 5 7 0x1592be4f8af2c4648af93e294bf09d1925b82d4b719227c1ec4f89b2f4c715723631c324af1592f4c3)
(ke 4 5 0x4f89d604b597e4995f05b89f5656f)))))
(br 123
(br 104
(ke 5 8 0xb58bb8b72ecb2aee15eb598f276518931330c8ac663caf564d5)
(br 101
(ke 1 0 0x16b)
(br 106
(br 87
(ke 4 7 0x1f2b593b31e26d5917a50c50c95)
(ke 5 6 0x12612a67926c785ac9509d5c4f50f55ac9d1a116b5c51d09d564bd0b7b165653b))
(ke 3 2 0x8ea765ad65))))
(ke 4 7 0x13ab8ade354be9a6af85f55f15f31c33cd55950f))))))
(br 78
(br 105
(br 100
(br 117
(ke 3 3 0x6849f15b4753b)
(br 121
(ke 4 4 0x2b29d92a2f41ccc89f20f956571)
(ke 5 8 0x2e4cc9de5c45eab2448474ac9de4b8449f613e45c1f43a447ab21915ad5716f2c29d9de2e4f9)))
(br 94
(br 172
(br 92
(ke 3 3 0x8f3cc73971)
(br 72
(ke 5 9 0x4797d2de778be92a7c8be96f3cc1ee6a8b70ef11e79912276758b3)
(ke 5 8 0x798bf9ee17e2cd6f0f3136be8da9aa77857c9b39c7584d96f3cc8d81c4c48e643c5c5435f489)))
(br 92
(br 190
(ke 3 4 0x1ce3dc9515f196ad971)
(br 210
(ke 4 5 0xada762be498af96e126a0839d8b0b72cd6b)
(ke 5 6 0x50457cadb1256ce716673abe1ceb88738f9286b5b8a1e639cb187395f61db5)))
(br 142
(ke 4 7 0xd087d8b338a389a562cb09f21e6588a9)
(br 192
(ke 3 4 0x9dafa5acc4971)
(br 72
(ke 5 8 0x2b6b59a533ad096b31e3d5410d09eaaf8d08f515f3e57d13b0f557d89)
(ke 5 8 0x16b62cbe8c49a117d62cadb42b59711633165bd41224548738f317d0be92a5c4f3079afa62da12255f))))))
(br 106
(br 124
(ke 4 5 0x18b5655f4ec2fd5765c779591e6578f5)
(br 184
(ke 5 8 0x1d215e8e83ccaf564564af8f332cc793313322457ab24745645988957ce71a10f357cf5)
(br 74
(ke 5 8 0x674d48fa474711222be3cc489123d46747a85648966589)
(ke 5 6 0xf52b6c481667a912a08be858a3a12247541312c28388999d54ccaf8e76148918511215b39ce92cd59))))
(br 88
(ke 4 7 0x15f19613ec59f22cdb306f15f2dd8713b56ce9)
(br 124
(ke 5 9 0xaf2dc24c5b8f70f512a2bcb89e630e27e14b24c8f3dcbf98f23cc495f0b5ab657c8d1743dd7d39cb9)
(br 116
(br 91
(ke 5 6 0xac8c596f2a4b517232c2bd6f5c430254afa2e256599)
(ke 5 5 0xad972738b3564a093e312312af9520cb57c798658b539d71))
(ke 5 7 0x39c4984992a7397227c558224950cc8cc9662c9ce73abe6248e92a5c96e11a474a9)))))))
(br 106
(br 123
(br 124
(ke 5 8 0x5ac62d3b0bbace23cbb564c78ac96b2dcaf05d8b716409b564ab1c4bd)
(br 68
(br 208
(ke 4 5 0x1591ce2f5732dc39cbf14332c5acf5)
(ke 5 7 0x156a0b126651d31623a3d2c5afa23ab88739b52f4be847967614ccb6eac8658bf1ea0f31223d59d2f533))
(ke 5 8 0x4e439c658d24fc47426c3eab24b8bd30ab593b2fa504ac92209b0e72b4564cb12a3d47b13325c79)))
(br 135
(br 119
(ke 2 1 0x1ecaf)
(br 122
(ke 3 3 0x2ccaf9fe5d8cb)
(br 115
(ke 5 6 0x29657cb31775642e65998e266659892e22e2af8fa2fa348568bb99626657cb3564bb)
(ke 3 3 0xff2be659761965ccc7))))
(br 99
(br 122
(ke 3 3 0x472cc38879)
(br 121
(ke 4 6 0xaf2de408aa35e38ab22459d03d8af56573)
(br 89
(ke 5 5 0x408712045b88f16433a1f4711e42bc5dd59674e70ff5cce9)
(ke 5 6 0xc32c6659fe3d8970bd3ec12a26c7b12a3d8af9960f6bb8ab4cce7))))
(ke 4 6 0xb98af2ec2eccb3fc0792ccaf3cc684f5))))
(br 115
(br 97
(ke 1 0 0xc7)
(br 95
(ke 3 3 0xb14ccbd31c3a4b9)
(br 99
(br 116
(ke 5 6 0x2f4cb1265dcaf3cc7f0acb321596648356c2d65c96616656571)
(ke 4 5 0xb896215f6bd711e62cd8b2e4254658b118b2e4bd))
(ke 5 7 0x529d21712ecb963c7f9430ff2865d9612f42cc50c892f57d2c22e4b505ca1e3fceb))))
(br 116
(br 99
(br 171
(ke 2 2 0x2be4b8eb)
(br 206
(ke 5 9 0x66cb59891a957c324c487987b0eb236c497aac8ac8af2de46c51933564b197a57d771591632f541)
(br 101
(ke 4 6 0x2d6b5b36b985cd5b45c564f3159296bb95f)
(ke 5 7 0x1810b5ab20bd565812be3f8ac8e0b0257d7118915924c24d7117a624ff6055b))))
(br 101
(br 141
(ke 4 6 0x5ccac8acade5dca18ac94158cff)
(br 190
(ke 4 5 0x2ee564564eb0a9474c48b1)
(ke 5 10 0x5c48781d6b9b2e10ac4971197346ac9d6ad8c7ac657c564af9767f8ab82045e9d65c479ab257d6f)))
(ke 5 8 0xbd1f655c9d8ef16a2fc17ed088356c8ea761f21064f82ecb72f42ec5bae62eeabab27582ed0f1de3ccaf)))
(br 99
(ke 3 3 0xc33247f8f3)
(br 100
(br 171
(ke 4 6 0x8323a564d08c35dc5dd7d)
(br 172
(ke 5 7 0x2ce286bb96f17d18336ec197b2fed0b329d8a197a1962fc3327f91b50d73)
(ke 5 7 0x1765b8b393e2fc60d9d675996242557d11d2a48f56d3b)))
(ke 4 5 0x2b254ab27f88e43c7f912598598ff2e4bd)))))))
(br 156
(br 106
(br 122
(ke 3 2 0x48b12af965)
(br 172
(ke 5 7 0xb1933224bd2d4d31ee1222d47c8952bc11ac28f7615936158f2bc910af64463da1754705bd)
(ke 5 6 0x9535230a5c81625eb525ab76dd95e10e5e86c56558c1a6d4b1e55c91)))
(br 116
(br 172
(ke 5 6 0x29432d1b294678c72bc69846d5b15e46d9d21446c2fa3898e5a97a0b5614b9)
(ke 5 6 0x17d0d35ad570e756ca931cbd16a15e528549a62e55f))
(br 94
(br 105
(ke 5 6 0xd99a10b55f4c78c73d45c8e757c62c62cbea862cd6b181079ade1661e644afa5a86751b21559)
(ke 5 8 0xab27e1ee2ee758a916a658b08b198e5bcc5aca694eb09f9d65a8f317d39ccf))
(ke 4 4 0x1ce625652e45aca93d4d3))))
(br 84
(br 104
(ke 4 8 0x2bcef2ac5c8c319e779172be6391b1fe16e3bcf7)
(br 116
(br 105
(ke 5 7 0x67ad61729d85c8c757c57d872b60cb57d710658b51b57d)
(br 99
(ke 5 5 0x1715c4ad9fe17a2d57d1570cb56d6b19e2cc6593f6755f)
(br 97
(ke 2 2 0xeb32d1b)
(ke 5 8 0x1bc4742ec8315e6586597e17d0bea2e5c99632e5c4cb31eb19fe2c619659865976afa1e27633ceb))))
(br 117
(br 157
(ke 4 6 0x11d56cff2fa648a197230c2fa2e48f16f324d3)
(ke 5 8 0x316236ab8b288e98b2f58b23a5c42868daee6499e19261827e6486f48e992adaca7f82faad91b32583))
(ke 5 6 0xab18e17a29650cab0b756c77a7617aaf9ea1de474cf0ab3e4850ef07d33cb5324d3))))
(br 117
(br 100
(br 184
(ke 3 3 0x2362b6698b962d65)
(ke 5 7 0x1611729d8ce85cb52b29592545643fd1d70431c33a8e9fe5bc67aca8d89db0e4fcbd))
(ke 5 10 0x598b22e234c891d22ce4488d9d25e8792e217a204b332c3a42f5592e2638b897223631c594b915b5c4f5))
(br 123
(br 106
(br 199
(br 103
(ke 3 3 0x2e4af23a14b23d8b)
(ke 5 9 0xa59850cb0912acbd2e2448999335c4c28d119d08f1fe9997a4482f4ab6dc2045c95eac93f))
(br 221
(ke 5 6 0xe729c73ad62c65b8d356d3b0bb8fa6585e8c58cf6dd650519a21e4af)
(br 177
(ke 5 7 0xac9713fc812ee19619e579a21560b76757719e1967f97a23a2bd3b)
(ke 5 7 0xacb82408b2ae219668868a762b257834c892f42acc591d1590bf39d331592bc71))))
(br 104
(br 92
(ke 5 7 0x316408ff14a56439d6b08f24cb30cb27612ab29591655c4f3)
(br 141
(ke 2 2 0x2b252c93)
(ke 5 9 0x2ce798c9966ac9feda856c799fe2483ccff62c1ceb597716d14aa0ac21662ee7996f31658481)))
(br 101
(ke 5 9 0x5dc624bb91e5bcb09de0f523ca18ad9fe584e72243c8b9)
(ke 5 6 0x2f45c55b1125e8f322452cf52ac174559726982964a97204d91e698812f4e7))))
(br 105
(br 121
(br 159
(ke 4 7 0x2e650cbfaca5ac3555f1892e2b7961)
(br 54
(ke 4 6 0x564b59ea558c71650bd5651b05597abe961)
(br 68
(ke 5 6 0xf55c45c4ef08d1566887a839ab2778b75acac91e559712f56f15e5645c857a3658495)
(ke 5 9 0x2ca57cb9236584be9592542ca4a99219218e2be324952e571))))
(br 119
(ke 5 9 0x1aa6a97a2543557127e0acafa4495611e354cf0b599e63855d7d0cf5ac33c63ab2b7961)
(br 115
(br 176
(ke 3 3 0x17ac58b308f16b2ccd1)
(br 197
(ke 5 6 0x16b5b45e9aa166a0989254b91af2245cb122c57d18f2fa594b59561266aabe23c55824d5f2e571)
(br 190
(ke 4 7 0x29657cad9662e22f4890893d455cb599e17a5c543)
(ke 5 7 0x5ac5c4d52fe57cb356431e6a9aa5793627d5970c15b2ccd523c2d6da8224d5564ab06bd8f2ccb9))))
(ke 3 3 0xdac2a2e5c9595c4e9))))
(br 116
(br 99
(br 187
(ke 4 5 0x2e65e95e4fc3fd631592cc58c5c5592d65f46d)
(ke 5 5 0x5f4b8836ab2cdae68d93f0932beb18b227e09746c590ff58cbd))
(ke 4 5 0x17a2b2578da2bcad9961927d86485dcc92f4f3))
(br 99
(br 115
(ke 5 6 0xb599b565b53160f21ac498f25995e15f2cc5ad73059ad679a7e3162bcb9)
(ke 5 6 0x5590624c6199e778fb196ac96533a3555f4fcd517a3d4b2a360f217a648b92bcf3))
(ke 5 9 0xd516e5947a8344529665e8ac99230c2cc2e4a72bc5646754b33cf3))))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube2_ : ClosedState 279 (0x100000002c000500080000000000000000000000000000, 0x40004052003a00000000000000000000000000000000) :=
(br 190
(br 157
(br 123
(ke 3 4 0x306acb5e67c2fd5b)
(br 93
(br 105
(ke 5 8 0x33e6bc9d18277b16ab8abad661c20c20d8b18d162d7abe30e5fd5b)
(br 96
(ke 5 6 0x3a4599992aea998a13a5e4b2a86159665830b30af50cd5)
(ke 5 8 0x8160ca99430b32bc65a42de862b0e06d354564ab95b27599)))
(br 105
(ke 4 5 0xdeb661d2c29995fc5fdaf)
(br 117
(ke 4 5 0x609872b65995b274811430c156c9515b2f4c5)
(br 96
(ke 5 8 0x19657d5301b4c516255b062fe7f9af64c326adb0657c61c2c58354c15adcab2598c3)
(ke 4 5 0x33261c59b26bfb320cb2cd8717f30d5b))))))
(br 156
(br 169
(br 105
(br 96
(ke 4 5 0x1a31625649d1333e4244bd)
(ke 5 9 0x99b7263c67a1a286cb89d10d5e419e6a8bc97a90867459a66c2810ec396a16a558b11972f4f9))
(br 195
(ke 4 6 0x61490996608c5065b2e2fcc19e218a32cbb)
(br 96
(ke 4 4 0x50cbca422b2ab9796f5850ad09d314f9)
(ke 5 8 0x21abc98332e45865985274f10c508698a2f4c1aea7584cc9d2ea65cc717730665cbb))))
(br 161
(br 178
(ke 4 6 0x1bd2f45caea06d2f4f71a617a5ecc1)
(ke 5 7 0x1a615e34d0d069ad613a4e8c15ada12f464d772fe2f4c15ed97314679972fec1ab267468557))
(br 167
(br 194
(ke 3 3 0x18f1d2d790d)
(br 96
(ke 3 2 0x3e4f93a42acc5)
(ke 5 7 0x18e354354d34341a6b596a57c69a1a32e63d593141a62d50d3a431c758d3069b427b86295f4ccbd)))
(ke 5 8 0x61afe434f28c7ab2bf8acb3a698654d318218f6cdbd5e464c609330638c166d590cd96b4cdbd61557))))
(br 161
(br 96
(br 54
(br 172
(br 203
(ke 5 7 0x352d1ae23c679db9764da92a275a91b9725fd1a53526f5990659563543a49d70432d21)
(ke 3 3 0xbbb3664ce09c95fd83))
(br 182
(ke 1 0 0x153)
(br 82
(ke 3 3 0x19e4e95732c54db9)
(ke 5 6 0x2d6e08f95acb28909623e4889224ea9648848aa63722a6628d22e2888355c1199244314f9595a9))))
(br 182
(ke 3 3 0xce9532f45fd83)
(br 86
(br 184
(ke 4 4 0x69b066e4431831ea69b2e378b1)
(ke 5 10 0x379a63fc3d4ab1220d218b3d4ab13a7c85e94a2d65c8306bab823e4d1ab21f213aacb3217234c95))
(br 78
(br 101
(ke 5 9 0x32e2e25ac8365d71266d1a9e55ca5852d975643bd77)
(ke 5 9 0x3d4b32a6564b30d2346b898a166314ab09f0693bc54d0f2ec61865d6b19754c68d5917f52cd3))
(ke 5 7 0x5a8678f516648a427a96a5a8af56454cb8aea0af564d0b4a448d28d289115e6a86996a4a8a5)))))
(br 120
(ke 5 6 0x1aa34c32c6786785ca2e69a9e53d971a6cbb2ecc97933c6bc6798760d530cb2ea2bc5c454c9534d57)
(br 144
(ke 5 8 0x5fcd30bf9a62ea6797a172c18cb9330e384db2ec19772bcd55642ea368951626bcd333c6bcb50d543d53)
(br 90
(br 123
(br 172
(ke 4 5 0xd189d18a33a5985d8d3166b887f9af29e60da5)
(ke 5 8 0x3e4c58b93e5650b316534cbd0bd32c53c2e5653543e423c4aaca6285c899b523d571))
(br 195
(ke 0 0 0x0)
(br 87
(ke 4 4 0x5fccbb7e2e21565ead62ca45daf)
(br 186
(ke 5 6 0x2acd33e456469a1a34d9730633c3f97a32e1af65c7a9a663571)
(br 105
(br 184
(ke 4 5 0x18ac5b523725c8f565c53d33)
(ke 5 9 0x1af65c369262ecab84a8595c12ad4f0f565c2e433c951de2cc47b5ec584347cb5e62933))
(ke 1 0 0x95))))))
(br 105
(ke 5 5 0x1f2a787caae17f66d590bb14f65d530cb9f2e3a9e2cd6b)
(br 117
(ke 4 6 0x2f43e4f9674bd12aac88114f5c4c5)
(br 101
(ke 4 4 0x1025ada12f54f18765cc393e6bcbb)
(ke 5 7 0x26d59314564b71712ccf70c1ab22b26a95965ca99871bd18aaba1e30cbb))))))))
(br 165
(br 125
(br 97
(ke 3 4 0xcb8fe6098e1824e983)
(ke 5 7 0x13a7b8d51bf0b54cc2e49d1666386a8afa665fcb92be354479262ee6fccb97f31cc1))
(br 35
(br 96
(br 101
(ke 5 10 0xaf8e60bc8da2c9210d24794a162036aa65894a54c8e95f614908d20d2ac911274614bc95a0c3294bd)
(br 171
(br 93
(ke 3 2 0xbf93a628d5)
(ke 5 7 0x15b31c30d331264f88f1332b45e8ad23d972b613a499a6438eb0e61ec56c8b0d354c3323e4d324cc5))
(br 201
(br 105
(ke 4 6 0xa78f737e11ecb95b2220ad2d423a5648f27493)
(ke 5 8 0x21cc511e4f8af22259867cb324c67824cb331c2cca791611e2cc4f84f8b331ceb))
(ke 5 10 0x6fcc30ab18e30c9318f34c68cf38eb68cc19330bd13e484ab23ca98c797f34de30c7ab2474b3))))
(br 120
(ke 5 8 0x2247b89106d354b32559316a32c6193a19e52837a40aa615e3498a199354ad1530cf34cb1)
(br 144
(ke 5 6 0x5e98e11e23d533d4cb91e5fcbd34c2f45899619e2d4598679a62bcd5)
(br 90
(br 123
(ke 5 7 0x598d33d45e8bb98a478bb9e6166156564d35fc224679aa11e33ccb)
(br 105
(ke 5 8 0xe090d17a11e7ca3a4cc7ca66c78c7af229eadb8a29e68c24d9f1cc33c126479f217a449ea32e5657f)
(ke 4 9 0x274ab8f32fe2eeba97915e3d45fcb317519633ceb)))
(br 105
(ke 5 6 0x1127794f19f29e478bd23c2f489166c78c79961665657f)
(br 99
(ke 4 5 0x14a2ccd532c8116299832ca5166a98c3)
(ke 5 8 0x1ee2cc758f22043dc6932cc5162040996599532f4176658ab1662bcd50bd0b33acc3)))))))
(br 20
(br 96
(br 78
(ke 4 4 0xcb294588658c51a42acf9)
(ke 5 7 0x2ea5698a3541647c94a15a5a82b49318b224314910ab10e63cbc94a368af8c71aa32cbd))
(br 123
(ke 5 6 0x8f5dcb31e65997f17f5dc5fcf33143ccd50bcb1e53ccb)
(br 222
(br 120
(ke 2 2 0x21a6151d)
(ke 5 8 0x17f434c78ab9162bc7a8314bd11e628659022f4eb0b335454c7a98109355cc72742d4638599aa32d21))
(br 204
(ke 4 5 0xbb354d533a4e8ad1750f5274b905649d5fcc5)
(ke 5 8 0x3ac5298a2e4658628da13a7c85dcb517286834665dc133aac84eb523d4bd)))))
(br 144
(ke 5 12 0x31e34a5caf22cce09a977ce38bcb462f2b099d0bb04991e698c11663bd8b0d509334d7f)
(br 90
(br 105
(ke 5 9 0x63cb096d0b95e4ce8bc94f68c2ca4cd8f29ec58bcb3e31ebf95b)
(br 191
(ke 2 1 0x638c1)
(br 123
(ke 3 3 0x193434cb0cb53c53cf3)
(ke 5 8 0x18b2ae5e46595b02f58b63c31c61a9eba8a799f22c30c7c8c796617a659821e62ccaf))))
(br 78
(br 105
(ke 4 7 0x19f33a498f362cbc8cfb2623abf8c597f3a457d5b)
(ke 5 7 0x7b8eb1933041ec771de629763cc931761e65993331c61853cbd0810c32f55b3325e4cb))
(br 86
(ke 2 1 0xc73dc8f)
(br 142
(ke 3 5 0x2fe4a9990c53e459983)
(ke 5 9 0x23c6597a1c11b4b118b17a5fcb31720cb1b4a53323e41b42f58b33a2cc2f5791595fc95)))))))))
(br 169
(br 96
(br 78
(ke 5 8 0xe08cdb7a11ed18b36f579179294b12b26586596b6a4704bcaee222222de8a535232eac8b897253cc7)
(br 54
(br 101
(ke 4 4 0x529995b5791a4b899931427cb3)
(ke 5 7 0xb586191e1662cdbd314691220ab186478b356418f55dbd332b6831cab1865e4a5))
(ke 5 7 0x11e2cd570ce5acad6f42f464d4f5d430c8f5c4ad31c5f8c51665a85e8b50bd294cb)))
(br 78
(br 105
(ke 5 8 0x32e6358b55cc39de1bd62c11cb51bb6158f0c2b1e6bd5f21e1e638a31e65de323d4f)
(br 99
(ke 4 6 0xb32c49733a316599aa2f466455dbd31455cb9)
(ke 5 8 0xb21a45c9e255ceb16a1d6798348eb16a6590f31455c659760448b36f4cc9e22ecd5)))
(br 120
(ke 5 8 0x25cc50cb6ecb58629e61ea56b7a4586583e9622e4568b334c16a22ccb1662fc6645f98a34d87)
(br 72
(ke 4 7 0x2223e4f51666996a16ac3999)
(ke 5 7 0xb90c72f46a8315750797142c8f522cc7372a7b467c88ec795f05c92a1f27a91e55b5e69832cd361cb5)))))
(br 197
(ke 5 6 0x314d31d63c4d56e4b917a23a6296a31c2ae31cdc8ab474c1)
(br 96
(br 98
(ke 5 6 0x2d5597046d3467c8692224e8d18eb25465ccd8f29a363d71)
(ke 4 8 0x1c11a665d5766cc39a315964c68d5f0dc97565d8f))
(br 98
(ke 5 9 0x38ac795e2ac5c4cb2d4f708893a6385c4970c78f3274f934c63ceb10f1d6488f1)
(br 215
(ke 5 6 0x16a204204cb1723e45e8c38c2b261a6cd8baabe3c4952d4d30d32f4564d563c8f)
(ke 4 5 0x21ecb95f3545c8bd18632d8f))))))))))
(br 134
(br 156
(br 172
(br 173
(br 186
(ke 5 8 0x1a64d9d6244bd09119b1d6ef98a1226382ecbd1df3149d0c73125c8b5)
(ke 5 8 0x4e8f71af2dcc4abe314314f72fece85e89d181654c197f6f417f34db71b76f585))
(br 203
(br 206
(ke 4 6 0x4d9732f42bce916a31431553)
(ke 5 7 0xcb1d217a6c8d515a2f637ab998a366286ef8daae663d752ea64cd317f30c6cd6b2ae54d85))
(br 206
(ke 4 5 0x3366fc59afe2fe17a315df5dc68d5f)
(br 194
(ke 1 0 0x153)
(br 208
(ke 5 6 0x17332218a5cdfd1c17b4bd5d4644bf9736f43646a8b909d315b5)
(ke 4 6 0xbf8da98a2ed750d9645b318f2ea5fcab))))))
(br 169
(br 220
(ke 5 8 0x6c8c5040b1a24d8d0b51e4c505ab1a63d976a46cc5e8d56546541e4d32b461ca5)
(br 186
(ke 4 7 0x17ac78f92d61b33ac811766285e8ad6246ccb9)
(ke 5 7 0x628f10789960b3654d927432c6546554f5ac33c558c5654ceb2ec79a631e1a663d891766cd87)))
(br 181
(br 171
(ke 4 4 0x31a3026984e93a2b4d31972ed95)
(br 161
(ke 2 1 0xc32acd3)
(br 167
(ke 5 7 0xad98134a6847916a26db956cd308b0b70c724c0fa56b7269b66326326c08ba9a134ccb8cb8d363cab)
(br 175
(ke 4 4 0xb33c5951866c8c71956055b181684d3)
(br 173
(br 105
(ke 5 8 0x36ee3b46655b766cc3a7e43c68cc2b7e17343d971b91a56857f)
(br 97
(ke 2 1 0x45975)
(ke 5 9 0x314658f716a1062ccd90529931724998e6e53f68477dbd30e65d8d173106d28dcaea19f4fcc38b3654bb)))
(ke 4 5 0x1aa355a1634685a930a1aa685a5))))))
(ke 5 8 0x498cf6ccd1869868cd36cd5b0ff31ec48366ad9661262fe5bb66ad9a63661a6ad986d082cd5b60d5f))))
(br 159
(br 178
(br 161
(ke 5 6 0xc52dc5c84a9765dcc1972244ab1772bc366bf8bb2443e8c697f2e5770ab60cb3)
(ke 5 7 0xc897f1b356c2b4ad86cd5b5fd5b30e5acbf96e698adae60ddab62ccd93225fd83))
(br 181
(br 193
(ke 1 0 0x15f)
(br 173
(br 105
(br 70
(ke 3 5 0x604b999d1e55fcc2995)
(ke 5 6 0x15a2dc9b24c9d09d2dc66cab16470d7f19b0ad13a2dd950ab0b521c498b7635df))
(ke 4 3 0x275732ed951b233cf1234b3))
(br 208
(ke 5 5 0x2c23149d34c584f119131a3e93acaac26c85c82e4d32ad4f)
(br 167
(ke 4 6 0x6290e5a89d0ab254254b71b92b4d3)
(ke 5 7 0xd909d0f92ec6cb2ab09764896618a4e824d5f2d45b8ad1892e4d3)))))
(ke 5 7 0x2966ca22d081ec3657f4758319e56c7b15b2dc1dcd315b34cd18bf2dc930d960d5f)))
(br 165
(br 172
(br 78
(br 206
(ke 5 6 0x34cbd0e932c5988f5fcaf8b9b1e6286983d9862ccd9)
(ke 5 9 0x2fe57cba8d499b6f5936cda3366c7953614336ba8c56d4b9b2e17f315830699722eda1))
(br 144
(ke 5 7 0x18a598c50c52e468b321a21666a8c50bf98a5d95e17a3146a9a632e34cb5)
(br 199
(ke 4 6 0xf732ebf96516a16ac2975)
(br 89
(ke 5 7 0x6d4d49991cf60c7bb266742bcbfb42bb8d0abe1836659f)
(ke 5 6 0x2fe698ba8ad8ad90e6996af386997f6fcaf16a196cb82d4c33edbb)))))
(br 178
(ke 5 7 0x33a172cc8d089130269857cd323c5e8b363c2f4f70d50c51663d88f2bc57c326d0b1e15e63c812e4d9)
(br 169
(ke 4 5 0x1bd30ad99a643caf8ce823cd36e58f)
(br 175
(ke 5 8 0x31e1668885cb765fcb32ea2fe498598d332c24cad986d085b44e97568583)
(br 199
(ke 3 2 0x64ccb5cd77)
(ke 5 9 0xdc86cb422ccce8bf9565d5932e660c5595e30da119733e474474af6cc18ed08d085db3230cd944577))))))
(br 178
(br 87
(ke 4 4 0x18d5dcca89b1c45dc255593558d1ec2e48f6ccb3)
(ke 5 6 0x12226c62855972698678d32cc2dc478955fc679662f4f7))
(br 172
(br 203
(br 186
(ke 5 6 0x1a233de734c6885e9962e5210b90b90eb32cbd1864e8c19a32ee26cc5)
(br 222
(ke 5 5 0x1211212bc21cdd97a2d457a42ce85e8d309b3646bc3fd733149d)
(ke 5 6 0x17a2d434cc56746ec5a9212bc3765a862a42da8ce874996186674d919d19523c6589b3149d)))
(br 78
(ke 5 7 0x16b34cbd17237a73c816744998a1cf5dcd90bb1d665583)
(br 90
(ke 3 3 0x2adaf1755fc5d4af)
(br 108
(ke 5 7 0x5e9f624caf1c434c8519560c10abf86f47bb3abb8bd92660cb3)
(ke 5 9 0xca8655af68caf0bb5fcba8f72446a8225752f4102628d52bc5c8d16845fcd3)))))
(br 169
(ke 5 8 0x2ea30cd909d2d4758bb6346985db0e13a3c4274eb1760c699eb599534d97)
(ke 5 10 0x1756e434cc6ae2618ab2e22e2ba98768434c34d716542d6cbb1232aab83ad1119ebb983)))))))
(br 142
(br 165
(br 120
(br 64
(ke 4 4 0x2d4cb1b24e8ad16a2bcd5)
(br 82
(ke 4 5 0x684c69992e4609161b4c30b931d8507499e30495)
(br 199
(ke 5 5 0x199316635992ccce8c1674cbb3a678c68b934c9505c8c162d85)
(ke 5 6 0x1b22bc254b918232e1756355f09d0b32e5a10cf8ccafe5989f8b3614d519733d8b60c93))))
(br 197
(br 96
(ke 4 5 0x2664798f38a59afec195f0b30b924d65)
(br 108
(ke 5 7 0xbb27e9f97f11e59824cb31367b81665cb1e69847859926093306598d24e85fcf71a62745954f1834fcab)
(ke 5 9 0x1f21ee5c8bd0f727e2547c98a3540f75fd8d0931ee47966628bb1773426393a09557cd098f18f594d3)))
(br 176
(ke 5 5 0x7155f3420f92d58f31a6289d1aac18c297f2be63cc1)
(br 204
(br 78
(ke 5 7 0x55c63cbbb4ad086a96660b06634314ab5fc67cd09831a15fc1a6748cb63d73)
(br 199
(ke 3 3 0xb317233ac18b95fcc1)
(br 96
(ke 5 7 0x6cd972ee34abbada5d4166acafed08ba8bfb4ac1965)
(ke 5 5 0x26c11ed297217f694c55ccc18b9aee5fc2e4628a52acb3))))
(ke 4 5 0x3644e8acae61b2c28578b363c614c1)))))
(br 157
(br 173
(ke 5 7 0x2dcd30d31f22dc2f5a134c9d182b082cc810d3254f1)
(ke 5 10 0x1955846c8698953145aac22c2788b997f6658d067cbfb1a4eb4259416b3c4c316b34d571991aa61583))
(br 159
(br 167
(ke 4 6 0xd2ae2c6b162b631ac5ad6095684f134c33cf3)
(br 178
(ke 2 2 0x31c60999)
(br 197
(ke 4 4 0x6c8bb2ec952dc5a9a61916bd83)
(br 204
(ke 0 0 0x0)
(br 173
(br 127
(ke 4 4 0xbd3156b16e2e2609661665acc7)
(ke 5 7 0x59afe5ac684f116e13a3c56b0bfae20fab598e5985b8638b716620d6b34dc3))
(ke 2 2 0x166c18ff))))))
(br 171
(ke 3 3 0x2e2acb0ae198b)
(br 160
(br 167
(ke 5 6 0xd093a34daf1e634c619e231a1d5634c5584694c6834cf565d8b)
(br 172
(ke 2 1 0x18363d99)
(br 185
(ke 2 1 0x1c531599)
(br 187
(ke 1 0 0x161)
(br 193
(ke 2 1 0x61d5f)
(br 189
(ke 3 4 0x6cabe63cd0997)
(br 191
(ke 3 4 0x1a6afb7e31a7b997)
(ke 5 8 0x5ada56757968d5f3260f15e4366698d3254c2ad6b0b1e65c57d870c385d89334d5f19e65d8b))))))))
(ke 5 10 0x17109734c6ccd098f274d309d3158b0d536463c5d57130462c609592be638408a50cb63cf1))))))
(br 182
(br 120
(br 160
(br 194
(ke 2 1 0xcb983)
(br 224
(ke 5 7 0x2f263c33abb855a9ed0b16c5b423fcc79c357c172ba8d354c14a348ab30e54d83)
(ke 4 7 0x1263dcc19a12cc23ca50c396631e5a84794a368ad)))
(br 157
(ke 5 5 0xd915b3458b3456119955c57d5b6845998a1aacc8ad9a232cff)
(br 208
(ke 4 7 0x2bcdd966e19833cd3f068972ba8c157c52d99)
(br 199
(ke 4 7 0x6ec60869aae13e7984587f18265aa653c4cd5f)
(ke 5 7 0x32e2ad99182a98698c152c9fabe15a2f260cc137aa9b8a14354cff)))))
(br 108
(br 94
(br 169
(ke 3 4 0x565332f265cd3)
(br 106
(ke 5 5 0x5a9364b8916ecad8da564b34eca08a1ab2305a50afa7e53d8f)
(ke 5 7 0x13b28257cad8d3306428a0b4ab08a08d28695a1505612b25589993f1a6304c7)))
(br 204
(br 199
(ke 3 2 0x2acd52cd53)
(br 172
(ke 4 5 0x65c6d182598bb862b2ed295b059a1e2fd33)
(ke 5 6 0x2cd115dc55c2dd3b6544ed892c29d859a7e37ead82ada552da1059a1e67d53)))
(br 176
(ke 5 6 0x1c51f257cb31f25a856cb51f430a9f90216a1872945ab16314d1)
(br 92
(ke 4 5 0x174c289d855a825b98f342afb1631e1f553)
(br 99
(ke 4 4 0x62c314d3564a98a530462d3f)
(br 197
(ke 4 6 0x40aee55a961822d55f0c5166a989f82acd354cd1)
(ke 5 6 0x3ec57c6d10231459ab2e085d8c51825e43043058f2cd53)))))))
(br 144
(br 157
(ke 5 8 0x2bec69591591562aebfb3257cb9316d085daa62c254d83)
(br 169
(br 165
(ke 4 4 0x5dcc18cbb122b2cc8ce8cdaf260dc5)
(ke 5 8 0xbb966294c7332332758629432ec16a2e493133564d331ec9ab260da933a0dabc997197664c1))
(br 187
(ke 4 5 0xab8df956a189998eac961)
(ke 5 9 0x14b3049fb163fcac827e3058b57da115f65452c66559286cd89fb1e0c157d83))))
(br 96
(br 157
(ke 5 8 0x1613321576845eb422cd612a6378ad95f3fc614688bd2ee57c66468b425b81563fda15fd59)
(br 169
(br 161
(ke 2 2 0x1fe33d77)
(br 204
(ke 4 7 0x62b1eac8c79dd5dc62cc78c56e4564c796699979)
(br 94
(ke 4 4 0x7f852b8a614cea6665d59)
(br 188
(ke 1 0 0xf9)
(br 153
(ke 5 9 0x64ccb98f3226143fc55cdd99163d8b18b6741b4dc847b1e644cd9773062cc6d565c1)
(ke 3 4 0x18b3d58333a32659985))))))
(br 172
(ke 5 8 0xbf8b9ae664cb334abb8429a5166bbb42a198f14b33250dc30b3046b42bb9831832f4ff)
(ke 5 6 0x2dc2954b0b730a49a96c58c19fe53c0cb1b92cd4b66511))))
(br 127
(ke 3 3 0x2824ec65aeaa9943)
(br 169
(ke 5 7 0xa094a5659f29e19b5657531e067b1e32eac95656cd3)
(ke 5 8 0x1c55054b0f31a6af93315e60c3dd5b56462c999832b65b89fb1e6a87155f31e56d61)))))))
(br 198
(br 70
(br 120
(br 123
(ke 4 6 0x276659fe5fcb594f16b50c2cd4b)
(br 195
(ke 4 4 0xcb4eccb2b69c8c8a9e38a53d43)
(br 231
(br 161
(ke 4 5 0x684976849d122cc8498a7ad6698af)
(ke 5 7 0xc524c9999663d3313324cd30b95c41662ac65a66ccaa615f4cd4f))
(ke 5 8 0x38a6e55327614f4856b0a1972b88c316632cc7996274d48d350d530911ea31e5ca9609f1965c8894ed99))))
(br 90
(br 123
(ke 4 6 0x1a25c45cad65caca4ec9f94b62c50cff)
(br 159
(ke 5 9 0x1226056b2be625610a1b162dc9d0b5b165c9a63fc2e4d5)
(br 195
(ke 4 6 0x31469aa64e553372624b896553c54d43)
(br 105
(br 184
(ke 3 3 0xf5266a994f)
(br 169
(ke 5 6 0x11115b6e5a911e9986f1acd123ca19261a21a255a227a8624950d492a7c86794f2acb9)
(ke 4 7 0x2229c9435acdc8a5b1e6240b950d8b5942dd3b)))
(ke 0 0 0x0)))))
(br 78
(br 106
(ke 5 7 0x1952cc6903c9667a8912ec126b88d2ca85786f1e4b316e7a862922698a59430d356cf7)
(br 105
(br 98
(ke 4 5 0xa9ae2498afb422e215e29e5c9f2b5911)
(ke 5 7 0x1712be122a9874b0e56c7b8a9a9e29eb89f22d62b65b9532ccb9))
(ke 5 8 0x758b89ee5c87b96214a2445c8b317654ca51728791e7caa632c54c812e253ceb13b3dcc5)))
(br 72
(ke 5 8 0x6142e4b916e2c4d333a5d8bf1726a87b52d652a62ca5b97662a42062aca5c9d6143354f7)
(br 66
(ke 4 6 0x65a425c44fcf92e4748d1)
(br 144
(br 93
(ke 4 7 0x7a8f2628b10b09aa5c8b74fca186a8664d52e553)
(br 117
(ke 4 4 0x14b594c51a6a997208b54ca5)
(br 105
(ke 5 11 0x1262ccd10d12dcb09535acc793b2be0f2b28b295f16b2cac5b4231650d712e41cc2dcb92c42e4c5)
(ke 2 1 0xa58f7))))
(ke 4 5 0x34d533e45c8748b33542ec6d)))))))
(br 78
(br 108
(br 202
(ke 5 8 0xaf9e927650ca78499e954c9515b1535043dc2cd5b4fca189daaecc862d5f29e13f62d992ae54cf9)
(br 192
(ke 4 5 0x9d92a4a9616245ad61714f922213b3c5a1)
(br 212
(ke 4 9 0x53caf8afb1613f62cf9684c7983276296bb953)
(br 222
(ke 5 6 0x2a654c6d30cc762d5318a528c59532e46243553b56c0eb715531534ed57)
(br 242
(br 92
(ke 4 5 0x2558905d664b092a62da1)
(br 72
(ke 4 6 0x1992c231ea79572860c352d77061b122fd53)
(ke 5 6 0x638c315b2a6624b318b6846d1f253c7dad64ec810f954cc5)))
(ke 4 5 0x4992aa0bd2614e09c51a4585a1))))))
(br 106
(br 122
(br 184
(ke 3 4 0xb332c448f750c50d4f)
(br 196
(ke 4 5 0x14b2cca192a0b12cd210a991252d99)
(ke 5 8 0xab2ec55b422a6685e916e4445886655b2961332c41bc790aaa99a12cc16629ef492a48595)))
(br 72
(br 105
(ke 4 6 0x13f189224888950dab5889282d08224a192a48595)
(ke 5 8 0xc511e254af1127985a8c7222558368b256c9b06d3145685b92a224bb))
(br 202
(ke 5 7 0x276126ea8a08a7a862ec7bb169f89fb6ab8850d3f06928659a4208920599)
(br 42
(ke 5 5 0x388598d2589962fca0b52628685a92cc811853325c489)
(ke 5 9 0xb3704888c4bd212e2cc9554c40833e59aa6f484cd53316c2b8ade971)))))
(br 98
(br 184
(br 192
(ke 3 4 0x29e366c5a7eaf957)
(ke 5 7 0x658d9a66a985ad5b4fc54c4f8f715313e5ca862a62a65c86953c69b165cca794114f54c176a994f50d95))
(br 160
(br 202
(ke 4 6 0xb99eeb09f20bb3e55318b3aaa7999)
(br 82
(ke 3 6 0x1e9196a9b665acd0983)
(ke 5 7 0x930c27c8590b7114d99f2144254349720d3008c58b918b205a16a408ad486910225491)))
(br 136
(ke 3 3 0x27eabaee294e954d99)
(br 208
(br 175
(ke 4 7 0xa59e239ee18bb18b34c638ff09f92a3e561)
(ke 5 8 0xd35853f2ae50daf33e5fc3cd3f19955ca1a761a5176ad943296c1977))
(br 124
(ke 5 13 0x2ae56c3023dc69a7eca94f5856b18b66c5858f13b60cbb95f034c69654528bb54c53ca58ad9534ecb9)
(br 202
(ke 4 6 0x790d253ca98951e453c810811a5e9)
(ke 5 8 0xaf93b2a612a52ca99722a6debd2294511bd04ecb316b1ec957a469)))))))
(br 105
(br 116
(br 22
(ke 4 5 0xb93e48894116216265571)
(ke 5 7 0x4aad657c4fca1ae232aa99620b592a1f2248b72c4910b112621c2a67cab618910e2e92a5c4b9))
(br 92
(br 89
(ke 1 0 0x5d)
(br 161
(ke 3 2 0x5b92ad096b)
(br 91
(ke 3 4 0x17d6b4fca093b)
(ke 5 7 0x1532d60853e4931412d62e8174851641a11754f28255c932d67c824c1646f0d21ccf930c8f))))
(ke 5 10 0x1f2498f2289eae294105b9f2c48c58c09f2b896a0892b4f1)))
(br 97
(ke 2 2 0x1e2588b9)
(br 95
(ke 4 6 0x6597227ead98e55ca782ccc754ce9)
(br 99
(ke 5 6 0xa98c48a7b425c857d3f099966a99625c4254b96242e5412e2b894b29e56c5c5532c4e9)
(ke 5 10 0x23ca1ad654cb89661261261fcf127c5b972294116528a98349e2599620b13c44096a1fe3c4e9))))))))
(br 120
(ke 5 10 0xb32826544481c8d522448966112698c73d4c0823ca19a6344b905e53915b2ccc706d314a5)
(br 90
(br 122
(ke 5 7 0xf2c28952e269aa61a631cb908f13f31c53c478c72e4156448b934d8b15b2a650cff)
(ke 5 7 0x18a2826892224c813dc699a23ecbc9721750933dcb93e41fe28612ab5b7611ec79792e5bd))
(ke 5 6 0x1a650cf71a6348614b33d47c82946d1222c254c81314204b9)))))
(br 206
(br 70
(br 169
(br 78
(br 153
(ke 5 8 0x2ac658659764097118a5a86597a3326185a8bb354891f23547487c98a0de5e8b334c1227c971171294c1)
(ke 5 5 0x60b0e34d5b14b24c5e4608c52ec9c8c534c294aca962b218aa597130597))
(br 90
(br 195
(ke 4 5 0x2b6528f50f5255330f565c4ed65)
(ke 5 7 0x2e22442ac62933564344a506299e558c51af23d971b51b562c6bd974cc3d57919f56cd3))
(br 66
(ke 5 7 0x1a61a66887f8915c4b295912259863cbb997564ab304344a5)
(ke 5 6 0xab18a34461ca53c45d8ac888b2e20d591592cc55055294c1))))
(br 120
(ke 5 7 0xb35ac798d34fd5f1a22cc6259956d3b13b1a6ab89da8633230a3455f15f6254b)
(br 127
(br 175
(ke 1 0 0x13f)
(br 159
(ke 3 2 0x5acd5594304d1)
(ke 5 10 0x1667b8cb6645fc5a97aac8d10bd2ca2b25dc2ad6b344c12722fe1ee5fca1aca9d82cc628834ed5b)))
(br 106
(br 96
(ke 5 5 0x3522b634a86b8b6a15ecc8bba6618f70c3459952d59)
(br 72
(ke 4 4 0x2c9761ee4d8a19e6164ac8bd26cd3)
(br 144
(ke 4 7 0x5dccb8cb95e685435649f8176ccab22d54b)
(ke 5 8 0xac9662c8bd19714b4cc8934c204bb13b296112ac9ee0f72be4cd5915e2e217134d591f4b5))))
(br 78
(ke 5 6 0x1572b657c2967bab262855cafb16698bb98b18b52cc1)
(ke 5 9 0x6982225aacaa58ad8679732d65fd432766088556599))))))
(br 78
(br 173
(br 165
(ke 2 1 0xaf999)
(br 157
(ke 5 6 0x1965a86997a30c3fca998a1893c4664ac9a66a83e5e51a168cc1)
(br 169
(ke 4 5 0x8f2d61b34e4cfb261fed9a726bc3466cd3357ccb)
(ke 5 8 0x7f8f1106e185b9a61ea1b2e28c16656b05998e34d5f057cbd3fd39))))
(br 153
(br 169
(br 188
(ke 5 5 0x811a5a9081294205e940262b2a698c52be3bcf90c51b230511)
(br 197
(ke 5 7 0x61c314639fe1bb2cc5a8b3182ee91ec7847862b1ecb823cc785a9266986998a31cef)
(ke 5 8 0x5f9dd66daf1a357cc38598d4bbac783cc6596a1966085dcc11023a4c71b2c88de98f1d23d597)))
(br 175
(ke 3 3 0x1573c46a8ff)
(ke 5 9 0x6646a83159962d4b1730b317ebb9af5dc5cd4b17755cb58cbb1ecc8a598e3365cc65d6b3fd59)))
(br 203
(br 171
(ke 4 7 0xd552ca1b3654c0c7565396547045ccd5684b896b)
(br 165
(br 172
(ke 4 5 0x326bf98f6ccbbb7a6cd8f5cc1aaa18c170c31553)
(ke 5 7 0x2f5a91b363c5283d58f54d4115314a6042f4f562454c6cc30ca550432cda98b68418b6259944577))
(br 161
(ke 4 5 0x23c4d9aa1867f9530d52a643ccb)
(ke 5 8 0xa51f21dec485a91e698c7196a0832d392ec608628c117f0bb0c777d7350559))))
(br 208
(br 165
(ke 5 10 0x1e657c2ccbb126afb162be78824d5f2e65fcd517763c302afb121021aa5e8a55046f4b98909c335559)
(br 197
(ke 5 7 0x5fc1664989318e9f9760934fcd30b31d334c49a82af943)
(ke 5 7 0x1fe4fc254b89e237ee181fe9cabe2fe9d8355771263dc314bb3557f50d59159078aee1aab8a864ed57)))
(br 169
(ke 5 7 0xe298a31c658609112d65d8e98c55046cc6cd5f18766c5058f24c204294e917a36595)
(ke 4 5 0x63c78a8217a4a9853c47fabe2d63c557))))))
(br 127
(br 96
(ke 4 5 0xac8b34ec166ada7e1225fcb356465a862662ed53)
(ke 5 5 0x1ee56cbb266a98a98cb4e456d3f1a2224b515e24543))
(br 169
(br 186
(ke 5 7 0x758e931ccf1792425d85656508133cb50812b216a528914cc63cbc9652b260823d0f08f3055b)
(br 105
(ke 5 5 0x182448ac8b596642b3e564af9332d47258b4ccbc96a3d46088565d8f)
(ke 5 9 0x16a7585a98e0d963c458eb176c395656468956528c7197266418ac8a530c254bb0a5085564cb1592ccc1)))
(br 197
(ke 5 7 0x2ecab2d460a86b28598684911eab28cb89f9b2a0a960d331d5f)
(br 218
(br 165
(ke 4 5 0x685732feac8ac9821b2bb97f5646098e196364a5)
(ke 5 7 0x1222e24ed573545e55f0af9a6699b24db4a69922a18599826a82bcb54ed59))
(ke 5 9 0x5784d9a6ac856c7d1021c4af1a6ac9b23d49084a982282694624b51430a1afe5ccc79ee16a698c156491)))))))
(br 86
(br 120
(ke 5 7 0x388b316230a624dc8da30a54c8111ea9966c281f4cb204204c2ab61a64a9120a99a64a83588f344b9)
(br 96
(br 178
(ke 5 9 0x14355cac94b29e638b92a60d350c344b9296c58a595363c21ca58a58f93d42b6614b356599)
(br 194
(ke 5 8 0x598ff564565af775794cc266c79663bac5aa62b2a78638c59b92b22cd5352c3fd3b)
(ke 5 9 0xa199165d7566db5332ac98f07fab2c18a19990cbab231d4b31655d7707fab69d953)))
(br 156
(ke 5 8 0x1430bd31cba89d31cc39972ecc507c98a7585e9a6a985e9721592cae08698af15310f56533614d5)
(br 66
(ke 4 3 0x2e4f954cd12d4d1172274c7)
(br 90
(br 124
(ke 3 3 0xc52a63165c8d1)
(ke 5 7 0x1593023c9a22241d4b90b90c7344810344b962c950c58698b598e3c853d8911e504b93d585))
(br 92
(ke 3 2 0x2826996b23cc7)
(br 98
(ke 3 2 0x1a48153d533acf9)
(br 124
(ke 0 0 0x0)
(br 106
(ke 5 7 0x12aca8c1a823c82cd8522470415e3c92a6155908c859ab6ac90210229e136ea92a1a61572ed8b61469)
(ke 1 0 0xc7))))))))))
(br 127
(br 169
(ke 5 6 0x1764591e2ec659822ea314a19d60b32ec628cb8caaf26593a196304c7)
(br 172
(ke 5 11 0x1d62b626663a725eccd8cbaee5fcd0a86286c195b2e630a9998228656c275730c15fd3b)
(ke 4 4 0xc74e4998b34e4c1224b550d650684c156d3b)))
(br 169
(br 186
(ke 5 8 0xb58adb3e6bca1b3610a2759515b67c5f362316316bc847ab6304c70d89793058f)
(br 202
(ke 5 8 0x10a13332c629d6061b2e4e9b250d9726656cbc85cd9730a56d5908518b2758f34c214314bc93a364c7)
(br 194
(br 197
(ke 4 6 0x31e2d4504d363c9d18232e4cd6b0b51b231ca5)
(ke 5 7 0x1822746c4dc8c38e0b1e4a8a536615934d8f6bc8f4cc4ccb3))
(ke 5 6 0x15b624c188318ab5862ab2cb8b5b16197352c59b10c15e58f))))
(br 197
(br 167
(ke 5 8 0x5ac63c12a65ccf5acd33d45c8c72d61a6a1818e359a655aca2d60559ea5aaca79933)
(ke 5 6 0x3422753b50ccb933069b2e55857972a1aca274bb6ccd0a820812ad650a53054b))
(br 218
(br 106
(br 172
(ke 5 7 0x1662ac34d973658326c1a43095e4e84089d484624165852d4224c1)
(ke 4 4 0xd08a7a820fad08af2e56529eb28b298255d6b))
(ke 5 7 0x5958532e2eebfab2a58464558c15654f13f5ac5cd41))
(ke 5 9 0x2bd7f306304c498f0dfb2e266c78b9b062b2adb4a060ab65cd65352d08ad8d96540e95644795e30585))))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube3_ : ClosedState 279 (0x100000002c000500200000000000000000000000000000, 0x40004052003a00080000000000000000000000000000) :=
(br 157
(br 102
(br 169
(br 98
(ke 4 5 0x242528a90a715277812e6594a408bf)
(br 93
(ke 4 3 0x648bd23c5990216623db7)
(br 120
(ke 4 5 0x5293e2cc294bf27dbf2fc528ef6642cc81)
(ke 5 10 0x8f13e478bd29d8f10219617a5394a1de648529660a737e7fb6e192294bf))))
(br 120
(ke 5 6 0x37e5059909f126ab87f8cc99923cc90b2478d2a42d093ead82cc27cbf56c81)
(br 127
(br 173
(ke 5 7 0x4f822c832ce4f9a132d9b083594234b298a2e61964184fd65314b3)
(br 161
(ke 3 4 0x4fb7e70d6f3065fd65)
(ke 5 9 0xfb0ccade70cc9ade5fcb9b42332595830b9aca62ab21a1584176d098d2b25bc8115259541)))
(br 176
(br 142
(ke 4 5 0x63d8533255c3dd5b6546658d)
(br 208
(ke 5 8 0x9f17ead8ca89f654c6b66a08b6b7e3265b57766434a9f96d1825dcbd)
(ke 4 6 0x2dec78c319527dbf3065dc366ca98319963541)))
(br 183
(br 142
(ke 3 3 0xc332630aad881)
(ke 5 7 0x336ad8c5326ad92117a1bf56c816846546298f0c9594665a155c204ce9023cc478cc8815b48318a2e559))
(ke 5 6 0x342594478b32346fcb293ead8ad8adaca648c28dfada59559))))))
(br 105
(br 183
(br 94
(ke 5 8 0x5a88534a172c098518cd0ab2ce8c50c78de8e855da12dc6057d2745853f)
(br 79
(br 142
(ke 5 5 0xc16846f11eab95363cb555c8515b274b09922b6584b7)
(br 86
(ke 2 1 0xc1584c9)
(ke 5 8 0x18230ab686655909578c9d31a332be8ce99d1f24e96d2c2608c6895365a113f0c11924a8a90c15f4f1)))
(br 100
(ke 3 3 0x21cc323a2a4b7)
(ke 5 8 0x34214ec78604c5302304a71bc12a4384e89529c8f088b1a584ef30c6243a42551d684b7))))
(br 173
(ke 5 9 0x1a15844749f0d099f30e4797f3249f3c41874749f54c3debfafa31a2fe6357d17f584b7)
(br 123
(ke 3 4 0x1a131e2e4b3987)
(br 83
(ke 5 7 0xc691e4fc11ebfafa3e5932ce5ccbf84f8b74fd6109f18723d53)
(ke 5 9 0x1968e93ea998f10613ad08f127d570f15fc9f8664b0aae478b7)))))
(br 108
(br 142
(br 120
(ke 4 5 0x55c9d09d13a6493e5f85498615b2fcb3)
(br 204
(ke 5 6 0x3045bcbb1824f93e539863058f0cb32410a6489d2fd53)
(ke 5 5 0xc319316613a61ab65393e658c10f255ca727430e6489d2fd53)))
(br 182
(ke 5 7 0x1a934a6287cac22b26293e5cab61f6315616646649f9e22c2304bd0788c566553)
(ke 5 9 0x54cbd15b2a655cc284fc4089f295536fc60427ca50a5665571992dd8d04f8bf1eec69996949d)))
(br 100
(br 173
(br 79
(br 142
(ke 4 6 0x54ca918232a4e93f6fcab9a53c4be961)
(br 120
(ke 4 5 0x19561c9f9575b41264eb3a08f5fd7d)
(ke 5 6 0x7f8b9ade4eb3a182b6832cff173326b796120c182d08d093a2d57d)))
(br 127
(ke 4 6 0x2fa2b4b28b29962dc594b304e91e32d53)
(br 75
(ke 3 3 0x61ade5b97f)
(ke 5 10 0xbe85ccc35bc0c52a4a987328c9d0b3304ab8a98d1afa5b48f1bc4744e96e11e15a5f49d30cbf))))
(br 183
(br 159
(ke 2 1 0x608c5)
(br 195
(ke 4 7 0xbf173322519768e83791d1e6be82959d3c553)
(br 96
(ke 5 9 0xac89d565a1674b28ad0f15b410a55cbb97e2dd1d1935845dd7d)
(br 78
(ke 5 10 0x56439ee1986ac8f32e650c32c5dc6198a32a5d8bf54d9d1531e65dd7d06f579322a99a516e5851d)
(ke 4 6 0x54c1e45f49518a55ca91e2ce88e96d2ed99)))))
(br 73
(ke 5 6 0x5da3a3bd5323a659dea98b7274ef13e16ecc8c1176ab93f)
(br 63
(ke 5 6 0x17aac8be8b959418a6749d74c6f46549d475790c12ed53)
(br 78
(ke 5 7 0x2fa618beb4a2dc2c23063155365454d9d061d8730662af2a99615f4bb)
(ke 5 6 0x1995646649f17ec3aa616d1875f4792ec9f87f95316105fb06a9a3a2b4c1))))))
(br 94
(br 96
(ke 3 3 0x16f3bd531733fc2cd61)
(br 90
(ke 3 4 0x3bc5f8419fe1fe7b987)
(br 78
(ke 5 8 0x8eaa6bc830ade172b08e79067f87f97e34a2156f2fa5855b1612de20c7b)
(ke 4 4 0xa990a3dd5b2a62b67b9525bcff2155b0a954d87))))
(br 96
(ke 5 8 0xef5bd1120c274f10835f4126418bbb42b68a195a1268e93e13a6145dd7d04f9066856d08f474a5)
(br 98
(br 119
(ke 3 4 0x811649094a09d294a9)
(br 84
(ke 2 1 0x24cff)
(br 64
(ke 5 8 0x13a2dc7917625c478594b73fc21c3daa620c5d96d01e5532758d3fca5)
(ke 4 6 0x2945b9fe23c4593a09d2dc5c8a988f29521))))
(br 116
(ke 5 6 0x2942e5850ef17e4093a2d45bc9d10a3fc5f8b756ca9)
(ke 5 7 0x27c528b715b1022a430e4f972302634ab93e5c881274f10788f72b6548b2b0e614b5)))))))))
(br 169
(br 93
(br 186
(br 101
(ke 5 7 0x3045e8c91de286c39773bc172c6b3e4f8c39790bf4e4ff2f4548c119225c5f8548c152ccf)
(br 103
(ke 5 6 0xe7aca1465e9732ae2425e45f4f51732ca64a863660f56cd8d0f560c1796cdaf5954b)
(br 102
(ke 5 8 0x8710e408bf2e264829d0f2f42f4ff05e91127464986111296478cf98728c192b9a86594366a593355c9f)
(ke 5 6 0xab85186bd4b23cbf2f22664f96555c2fa4f96d50cc9))))
(br 96
(br 153
(ke 4 5 0x13a4799213e6c8d783249f2fd570ef09f2fccb)
(br 98
(ke 1 0 0x93)
(br 142
(ke 3 4 0x19e3a459ab23249f)
(br 219
(ke 4 6 0x5946f2b211e648cb33c30c5294e0c943d43)
(ke 5 7 0x5945959d2fa478a506f5f488a9614a08d444cd50c24c5e9b22fa10e3354b17d274c9)))))
(br 78
(br 161
(ke 4 4 0x649924445e986294cf8c93349f)
(br 100
(ke 3 3 0xcb6555719952c5cd9d)
(br 160
(ke 4 4 0x204cd0a32f4628ca862b1a5bccb)
(ke 5 8 0x1264454b1ea2f413e5f88895952d573341d20fa1999a4f87b1269984cc9f2f4cb))))
(br 195
(br 102
(ke 5 6 0x2cccb286528a19920a362d7165481192a186cccb4cc9f062a8232c93)
(ke 4 5 0x4353327cd90d950c21c7f83653327ccb))
(br 51
(ke 5 8 0x871663d4890a593e3c99a19a19e529b219e3646697219a484c5)
(ke 5 5 0x27ccb05490a6491e4793e67c9f50c314cb33423a4cc9f09f43cd9))))))
(br 82
(br 103
(br 165
(ke 5 7 0x428bcaae2f47aa422145d4cd16a2f46719a214ba8a727c5a982085304cb)
(br 161
(ke 5 7 0xf56ccf510a11665b320d95e51b1990872f2ce887afa6087a9b35d446c11ec59825d4c9)
(br 167
(ke 2 2 0x46c60975)
(ke 5 7 0x314a088f0c532c17aa097a5044e4a93151b18d179675990f518d2f2d98c95d45f4675b92b25d4c1))))
(br 101
(br 153
(br 95
(ke 3 5 0x2145e88118e21a4f8c3)
(br 119
(ke 5 4 0x24c330c352daf31e08ec390e5e5a32749309d21c97)
(ke 5 7 0x10253c638b78a79bf61ca58439825e4d198552c21c9763c9f)))
(br 173
(ke 3 3 0xc49fed98c5)
(br 83
(ke 5 8 0x63c812727f94318f52c2f2ba8baa964f83c8d9182b7825c7b53c304bf)
(br 73
(ke 4 5 0x1413fc5d49f0793bca7863c275bf27d4b)
(ke 5 8 0x27252ca78ef13e2bb2e0875bc10eb79fe628438a08ef5bc2ccc713e2fdbf)))))
(br 102
(br 171
(ke 4 5 0x29ca194e4f84f8a724c5393e23c5bd0f30c4ccbf)
(br 108
(ke 3 4 0x5e94e2044796629c9f)
(br 199
(ke 4 5 0x49b1628d1108764c24c5197a0b327cf3)
(br 136
(ke 5 6 0x9b10e5d4a711e26c59a661e49f0b209f52cc70a72cd8b17119221cbf)
(ke 5 8 0x56cb796626c778a18a1ae2538bf0a18c129c5f84e9665e8628a716623c93)))))
(br 100
(br 95
(ke 3 3 0x2a55717d27455cbd)
(br 99
(ke 4 8 0x6f29627c4a8de27c4cc8f55c675112e61de5e94f)
(ke 5 6 0xee4fada27d3355c275111b216f2667f89f09f52cb3)))
(br 98
(ke 4 8 0x5985ea967993ace91d14f63463d6d29cd9)
(br 96
(ke 3 4 0x13e4e84ea3a6c8bf)
(ke 5 10 0xb30c593e5c83165993a5e82758b17a62c30d332759d07c986c688dada09d2f45a8479668e94e6c8bf)))))))
(br 203
(br 153
(br 101
(br 97
(ke 2 2 0x31ecc94b)
(br 79
(br 165
(ke 4 5 0x2b45e9a609363c9d18f3045f4c9)
(ke 5 8 0x5c8bd21a5685497a31e6c8ac84da22609b334c6cc3ccc6a22c385dd7d0855b4c9))
(ke 4 4 0x31e10e5b4c910eb787f0933bcbd)))
(br 105
(br 121
(ke 4 4 0x316c78cd4442d4d909b2f49f)
(ke 5 8 0x43b1e31e18f73d1118b3649f16f17d18552dcf14b77cf1b1e4f8478a59591924f8933bd57))
(br 97
(ke 4 4 0x364a58d79de27d4b55c13a53829c9d444f3)
(ke 5 6 0x182b68f508723cab99207b334a761c6c86697a126608c708f3249f))))
(br 156
(br 105
(br 172
(ke 3 2 0x2fa6798f5f4c5)
(br 190
(ke 4 6 0x18ade8ad0950cf2b58d16a304304bd)
(ke 5 6 0x2f2d78bc9de569650f9314654e7b16635b3182366ceb72c7878873d8f62d89)))
(br 141
(ke 3 5 0x18232c62b1e196be8bd)
(br 98
(ke 3 2 0x678cf24cc1)
(ke 5 6 0x5647f97d06f674b29265f58b19d2fa788868cd1e21f46597a15a78862d650f16cccd6f48b))))
(br 165
(br 96
(br 136
(ke 2 2 0x9f29d8b)
(br 103
(ke 5 6 0x7b5e4be98f23c5f45a8bd1bc23c3158f242ac8ce9650ad23a4797d0952d4c9)
(ke 5 7 0x8f0f6126c58cb1e24f827d8b18a778be95917a24ca7)))
(br 78
(ke 5 7 0x30ca723c31c5399d2aebe8c93c46151d27c0cb3157d09f62cef)
(br 105
(br 103
(ke 5 7 0x1b311e4998b5945951d0c591ece98d63c254314548bd674c905a9ea2f57d)
(ke 5 7 0x63c43b1e3a4be84db161522b4f10cd1e25393e16a15a648bd0f130cef))
(ke 4 5 0x11e538669de19a2b4cf2a4788b91b23249f))))
(br 79
(ke 4 4 0x5cccd19e888c1136be97a698c9)
(ke 5 9 0x1a67a8cb17abe890ab205e96abe992678db85cca7314c30a706097a67833c648c30c12f57332cff)))))
(br 71
(br 103
(br 108
(ke 4 4 0x2822aedb85aa3a69b162da334c9)
(br 122
(ke 5 7 0x5688d52cb924c63d751755f4b518f3340de2d44a926608a58a596a334c9)
(br 171
(ke 5 8 0x16f0ad19a6354b6ccbeaf20d331430462b7a62c5f43056531aa58a599ac785b4c116d50c52c8e96a334c9)
(br 101
(ke 4 5 0x18f1722ea474c10d254921182628c9)
(ke 5 9 0x14b18f14b24daf1b335e50cde9af366c7864849b1e60a96c594f060b16db96f)))))
(br 100
(br 165
(ke 4 6 0x5e56d3bcd7a665944985f5793165b583)
(br 167
(ke 4 7 0xdc96f133444c79652b6be96d)
(br 182
(ke 3 4 0x1c363d9b17e34d33)
(br 102
(ke 2 1 0xde943)
(ke 5 8 0x1960c795232c2f262ca96551d4cc5bcb79ea332889570ad16a60860b1e2f231e658930a94449d4cd7d)))))
(br 97
(br 108
(ke 5 8 0x930935e424cc196613355c4349d4cc6683e49d4744a8c529d8f)
(br 101
(ke 4 6 0x3c99a3c8c52747483c96a2e452cc1)
(ke 5 9 0xb50889d22e456cc79af2daaba662ae4456f304d30b518f16ab298a10d266266b8a22222498c796f594cd)))
(br 73
(br 105
(br 173
(ke 1 0 0x9f)
(ke 5 9 0x1570c5bae19aa5b9ec783e58f66c3e59f30e1b3346ab8b3aae62c9f73c2d4ef18b53c2a5af0cb61d33))
(ke 5 9 0x85234cb30456862cd92cc364b50b690d364b914b334628c7))
(br 79
(br 153
(br 102
(ke 4 6 0x3db3655d592966cc7f868cd994b34d8f)
(ke 5 9 0x31e31e31e3799b5bc4358f0b527511304d31722223d4c702ccd310d3058f1572fcd9))
(ke 5 7 0x62c638d92dec591d304a72b66985395b172658444a730656ccd))
(ke 3 3 0x314a732c254d3))))))
(br 60
(br 225
(br 79
(ke 5 9 0x13318f1ea1a61965999d19d63cc3996b3a66df832d335c44cc649de31e5c5e3)
(ke 5 8 0xc519a32c53d6f31e378ff0c51fe659860ee63832cff324314ef))
(br 247
(br 142
(ke 4 7 0x66982cf9666993e31c504c315732463d4b)
(br 134
(ke 4 6 0x19630432d331b21a634d3329c5999a4f8c5)
(br 190
(br 78
(ke 4 4 0x34c648cb34c5cace444c90cb31533)
(ke 5 6 0xa1b060cb30db702a4c932c30c9b1962ccc92b53306595a1652b4c90b524cc5))
(br 206
(ke 5 7 0x658c50b518a698cb0cb30c62a664e8b7992538ef5c4549fe09d4cc9f0c313e638c909f204cd)
(ke 5 7 0x1331862ea4ccc9102bab1ee099516665899aae3cd850c3664cd066986324c5)))))
(br 100
(ke 5 6 0x2f2332599111ea998c7899aae4eafa6742ae638ff13327d1d)
(br 98
(ke 3 3 0x30c9d43c7f8ef)
(ke 5 10 0x24d75304474e90f51522b45950d29c8e865a6656cc134c1664e90d3649f0ba95a3a43a51d09d364c3)))))
(br 49
(br 225
(br 95
(ke 2 1 0x78933)
(br 103
(ke 5 8 0x4f8e397a5e95ac78609ea5188e92e1827788d9360c152ccb)
(ke 5 8 0x97196196649fe31e296cc94b19278b7e5c432cef0d34cc9f)))
(br 103
(br 94
(ke 4 6 0x1bd08b1a6c5b665947a840af2ba8bca8209b43d43)
(ke 5 7 0x18f16a31e5c8499821576f47a95a31e3247aafa19642952254568b54743645a86bd8f2e463c499822b50d))
(br 108
(ke 4 8 0x5a98b4345e91d1674cd8f27c27cbf)
(br 105
(ke 5 8 0x1267793317e266126c59871671e62f4cb12a182569262cd8f27c53d5b)
(ke 5 8 0xbf47456849a964f95b1de2fccb1430ef32c324bf2f455c52ccb2222f4c3)))))
(br 103
(ke 4 6 0x324628bd15a18a2b59916a2423fc6484d8de27cc1)
(br 79
(br 119
(ke 2 1 0x998c9)
(br 153
(ke 5 10 0x12a2b4f30f62ce434c119a2f468c9d63cb78cc9b361c274c932c324444c116767571)
(ke 3 3 0x5e8c114b6fc27571)))
(ke 5 8 0xc92ccff13a598c70de5e87f8bd25c3fcc30a309d06f13a51986778bf)))))))))
(br 121
(br 172
(br 183
(ke 3 3 0x302e4a825c467539)
(br 167
(ke 3 2 0x8db1e5957d)
(ke 5 7 0x19d33e5fcc71972febea961fe306bea722ce9982f59f1652e45f57f066b3a2e640866ae234a5c4bd3fd43)))
(br 165
(br 178
(ke 5 7 0x3e58f1923146992611e648cc91a2ea4fcbd06789f62ccd2e42b45c89f97a3242e65dd3f334c7)
(br 190
(ke 5 6 0x19931c658d33e4b517f23cd33d4698cb102c798a8e8bd)
(br 160
(ke 5 7 0x444bd19ad08fe13e2e69fb660cd664c5b3a13f5dcbf9731a1366c5b1a09f6cd83)
(ke 5 10 0x6684f9963166791136a07f33acc8cea7e62ccd0832f4634ce98b2751131c1e25851d11d33d83))))
(br 167
(ke 5 9 0x18acd98b444c6b0e635951c92fed0965504684c6965624595711655f45958f)
(br 160
(ke 5 6 0x1b30df99a7f8b68bfb1a30ed08c3b0666aceb08b9911585873925c56f)
(br 161
(br 190
(ke 3 3 0x2a4bd32c648d3)
(ke 5 9 0x664335a1183316d98c92e42f25e85e9963165e9662e64f8971112a435ec6ae26682b4cd324ff))
(ke 0 0 0x0))))))
(br 127
(br 161
(br 178
(br 100
(ke 4 5 0x678ba8fe3048516a3042cccd6742a57d)
(br 101
(ke 4 5 0x1af5dccb8d9b265ec6cd73)
(br 102
(ke 5 7 0x183376c59b314e60b063066790a2de30c5c583376c69790f718211e5e59927e65c5d46093f6ed77)
(ke 3 4 0x5bccb9776ec2f579))))
(ke 5 6 0xc199a32e5e8cb85eae6648998cf1822f51117b1975dda51862f4c49a15cccb))
(br 160
(ke 4 6 0x11d584e1ace167335110c387bb66cc8b7ab2b9965)
(br 159
(ke 4 5 0x5b8b9a3a3665bae6678b70b72cd835955b)
(ke 5 6 0x17f2f4cdab6186b39962de19abfb3a19e5fd8f0d785e9960b35d4cd56d65))))
(br 103
(br 199
(br 160
(ke 5 8 0x16758424d4f2a4c2979675990cd17ab098b52c724ac971332b78a5b0617246d65)
(br 165
(br 120
(ke 3 4 0x224a760cc127c5a8cb)
(ke 5 10 0x18b0a923cad08f3356531a1522d4608b296534de3386175304f198668c5959318b60c8f5f460d61))
(ke 5 9 0x3156f2fa5dc5bd730c118b34cd9aae5849fa720b298d66cd334664d4f)))
(br 160
(br 184
(ke 1 0 0x165)
(br 193
(ke 0 0 0x0)
(br 178
(ke 2 1 0x19331d9d)
(ke 5 7 0x236585793326c98d3926cb3617931c5b4c6aee88853d9b3d4236664daaee14abcae60c752d9d))))
(br 205
(br 156
(ke 5 12 0x5ccc09852e65d55956c64cb995b31ab793f18153c0b762cb918e2deacaae10d565830c72cabe977)
(br 165
(br 120
(ke 3 2 0x3062a42557d)
(br 92
(ke 4 6 0x3325f5af3162f460ccd31a5f565)
(br 197
(ke 4 5 0x49860d1d23cc108f34d7d)
(br 99
(ke 5 5 0x9f91d5f4bb8498c5594c115908f59411ebe95955cd3)
(ke 5 7 0x324955948895a6087c8b28aba3a609a60c13d49124223a34ca9)))))
(ke 4 3 0x11d56d9911e648b753d65)))
(br 187
(br 161
(br 136
(ke 3 3 0x6097d23cb99af3050d)
(br 178
(ke 5 8 0x2e4cb97246c6bd0d6ec1727aafa08f55c4357319619a7a90e0cd6647057d236bc8b78baafa334c9)
(ke 3 4 0x1735b486b3246c32d7d)))
(ke 5 8 0x17d2ae568cd1b362cb686082f4c120cc7064b32788ba8c13662f261afaa58106c5a9628d3f))
(br 161
(ke 5 7 0xa910632e4b8be8b93d45f45c992236bcaca18a5cd59)
(ke 5 6 0x17d564b787a91e8e88eafa18b35e5cacaa5846c8696f594434a58934753f))))))
(br 97
(br 199
(br 160
(ke 4 7 0xd9ac274d7931a594e9b321736656f16f60c5bd1b)
(br 156
(ke 4 6 0x2e486aded19775f48dab25842554f)
(br 165
(br 178
(ke 4 4 0x314648be97251982658a718323d0d)
(br 142
(ke 5 6 0xcb65ccb29c5fd8343460d6106498327cf10ab8a724c434d90c132c8f)
(ke 5 9 0x5d59732cba88f5dc6e46155929d0d1e2584c184790d1851330bd21aba8c5196cbab260d7d)))
(ke 0 0 0x0))))
(br 160
(ke 4 6 0xbb31d113a65940d26cb062ee594b8ade17160d9b)
(br 167
(ke 0 0 0x0)
(br 193
(ke 5 8 0x668bd04fab26c8b7a2210d5644356521e8e98223cd929c324474d91975949f1653bd4b10d19a59539)
(br 161
(ke 5 9 0x1961764450d2fa4459727d9f0c9222bf84357f59432c789de0c95956f)
(ke 5 7 0x2b246cb08bfb32275995f45fc5fc9f4351110d0db9975fcc75cc5f45cd995954b))))))
(br 199
(ke 4 5 0x5bc9f9674e44e56f564ab94f)
(br 205
(ke 2 2 0x13f56d83)
(br 193
(ke 5 7 0xa099a1826cab25fcb791e434bb50c5bd41594ad818a6c8ad99ab28b2ae25053f)
(ke 5 7 0x5fadea08ce973176d78c5afeb2a860bb50c684c5ade28651aae1b31b5595734fc5bd33))))))))))

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H3_R1_H2

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H3_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H3_R1.H2 := by
  intro c hex hav
  obtain ⟨s, hm, hr, hb⟩ := hex
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact cube0_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube1_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube2_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube3_ c (not_goal hav) (factMask hr) (factMask hb)
