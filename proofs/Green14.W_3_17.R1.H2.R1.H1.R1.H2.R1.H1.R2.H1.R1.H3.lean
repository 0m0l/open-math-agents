import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H1_R1_H3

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
private theorem cube0_ : ClosedState 279 (0x4000010001b00000010000000000000000000000000, 0x32e6e002401080200000000000000000000000000) :=
(br 163
(br 183
(br 185
(br 109
(ke 4 4 0x18a8e9c25ec27453ada14e384c3)
(br 182
(ke 4 3 0x75b4abd853ad22ea3ad99)
(br 117
(ke 5 8 0x3d4be8255990c32a6366d6b06332ba9dad995f2f65f4d2870aea3325ed5917d60d1d)
(ke 5 7 0x7b1426698633c1de6694e03cd993b4334ef1ecaf0c30c3384384f31ee2d2484ef1ad242332ac8f75ecab))))
(br 175
(br 103
(ke 1 0 0xab)
(br 77
(ke 4 5 0xceaf671d9932238e645ab60c70593)
(ke 5 8 0x871c26a8a118a6f85b4c33bc2aceb0c336c1de3d8ab1d620cb70b58b530cd7)))
(br 85
(br 172
(ke 5 8 0x655833346094e6657b09d09b09b5ec855b413ac197b3bc10a5789d314664e1)
(br 55
(br 205
(ke 4 5 0x708df0e121c254eb16d1d6898f7)
(ke 5 7 0x1b32746691d0eb665a50629d618670875adac18b6999322a98a688ea422426a86f99a3dd7b))
(ke 5 11 0xcc9c21c2d78f716d6441be4d9aa3e8b68da1364e89517b1aa528b518a0af0a133d133b5c1)))
(br 205
(br 83
(ke 4 7 0x1be334df5ec7a8ef0c338419ab6861af66d8b5)
(br 77
(ke 5 7 0x30cf535c66ada6f8bfb3e6faf61c4c316635ce10c33bc60c8995e1532a4db)
(ke 5 8 0x14abd90610621ceb05a8f6628439da3bc7b1ae0ae7596636c2841bcb30628a10b33ac6f2bcc3)))
(br 215
(br 181
(ke 5 6 0x1c1384ed2dcd51e94742425ba9a1e91133146f30da50b3366704ef)
(ke 5 8 0x2da3846f1953221365b8e12fa1ea5b8dec19d61d6c986ccb746c1fcdb))
(br 182
(ke 5 7 0x64569376c799532235aceaf6186306be8b73ac5ecdb)
(br 65
(ke 5 7 0xb5991474668ce94e33aab8a7334ac8f71b6caaf619e29d93)
(br 189
(ke 5 7 0x1ac5095e1aa5b8799663d87994e1be33ac193614d60ceb)
(ke 4 6 0xd295319d16eb48b56b4bb91d3ada516b38583)))))))))
(br 171
(br 106
(ke 5 7 0x13e57cb694a26cb684daf6618e0826d6d35c26cc32d411ab597b2cc37cc5)
(br 142
(br 204
(br 102
(ke 3 4 0x384bd8b59de2f64d8d7)
(ke 5 7 0x17b64c37d21070b06518f716b17b64cdb18309f5acbdaea09d36c908f70a55d57d))
(br 189
(ke 5 9 0x3263dc6d9751bb63ccb86684a85499abab3a326335790778b31366684e88536c254f7655b1)
(br 185
(ke 2 1 0x908db)
(br 199
(ke 2 1 0xdb66d5b)
(ke 5 8 0xbb97d5ac5ac7095f67c9738267cce95f60c1dedb8b4b825759b16b1792d2c1b2e0ef6541dee0afa5e593)))))
(br 98
(ke 4 8 0x1b61d65b55b19b5ecb994613e30d832267689d)
(br 122
(ke 5 6 0xb89971de1522d56d15b336c786daf60c32a45c430d7b2cc2341eca929ccd)
(br 102
(br 97
(ke 5 7 0x16d04fadab595b3bc575972dacd84d8d63594e1de5986f8b6b364d8debd81ecb30ef29d7309517b26d5f)
(br 79
(ke 5 8 0x16b1b6cb85ad9766c54ad63045a88514d10a13660ab6b6841841936136cdaf633e66d5f)
(br 187
(ke 4 5 0x2da1c6518f666d91284a333d7b0cd8f646ca7)
(ke 5 6 0x6fab65ac37d7b1ae518b310e10e4d8af8d9af614e26d6d1ed9b))))
(br 97
(ke 4 5 0x16a50aea2759917512aae84e8a137c4a89f28d7b)
(ke 5 5 0xdf28c3d83d90ecd9663bc538644cf5ed7709b0e325438ca315f44c9f)))))))
(br 180
(br 102
(br 182
(ke 5 7 0x1026b87b2bc519662ac1b4a70ca90a2f6cd90a54c8135a4d95d)
(br 112
(ke 5 8 0x55b1ed797b3061423064a8a993612a362edaf6ea85b8a329c6744a84a84a8ab474856645855d)
(br 119
(ke 5 9 0x5cc4f8f607b2556b2cc2cc872d61acc30f65085997b1864d8bd96e0832844d95e0d626ca7)
(br 77
(ke 5 7 0x32ed58ab38c3791f0fe159354af03e98218f214ab0852840ea5783a98629c8d37d7b)
(ke 5 6 0x3dcb315612a61986508599c61aa29a5095e468718df29d7b)))))
(br 118
(br 81
(br 182
(ke 1 0 0xb5)
(br 112
(ke 3 2 0x2044aac253583)
(ke 5 6 0x2ea095314c1b4a5387918a1824686094d26d7b08d33a5d45cc5596e2ba1b44f89531597)))
(br 96
(ke 4 5 0x11a26c5649f0ef284bd8b5)
(br 90
(ke 4 5 0x65cd292ab08b68b73546644a98a5b5ad0c55c575)
(ke 5 7 0xd51133144d8439132842cd1f0fe27c951132bc12aba95d284eb0af5648d13e26c5581b559284df))))
(br 90
(ke 5 9 0x38c7b8c19755fccf92e67cb738c0fa7199e1463062f6ba92a75870ace1c62acb59ee8e8f5)
(br 122
(ke 4 4 0x29a234b725c3ad6d08529a6291ab68ef1b4af)
(br 142
(br 106
(ke 3 4 0x9b182254628b7)
(br 74
(ke 5 8 0x5398338455af61c24b8b70bf96e3f9d612e7b83dcb73042dcef)
(ke 5 7 0x2842e9b12c25ec67946322574eb2b21be25c4f95d36c1366f8db2dcbf8a12f664ceb48485)))
(ke 5 7 0x16d26cdf0bd9366086289b37d6d1ecc53cc3cc9b2347b95e2dcd5))))))
(br 174
(br 204
(ke 5 6 0x2b6668214db0ed5d4eb1c28e8ceb3e65c56d6d28c3dcd5)
(br 188
(ke 5 6 0xa330442826d7b35436cc507094666cd68a15d4608d55eccd)
(br 224
(ke 3 2 0x1823545ecf7)
(br 106
(ke 4 5 0x1a52dcf718a57c35d6d5c45b57b)
(ke 5 7 0x9b214214a333437a28ccd182468c50c51d667ced654de99a37a62b2e0c51d6de99f3840b35accd69561)))))
(br 144
(br 98
(ke 3 5 0x19d33237ad8a3a2757b)
(br 189
(br 142
(br 83
(ke 4 5 0x3bcef2acba8668b538cb98db)
(br 193
(ke 4 6 0x13a2cc2ac9f0f72bcc78ba8e31a26f95f)
(br 204
(ke 4 4 0x5989b30426dbd0a509b64d75)
(br 61
(ke 5 8 0xde99f6c5756cc57851aee2ac3624689b66cafb2204d90a2d5b16546e438c254cf96ed897d1bd675db)
(ke 3 3 0x1363bd952ac26caf)))))
(br 90
(ke 2 1 0x354cd)
(br 166
(ke 5 10 0xacb3e6746a84684d8b73621565cca7136778a71b137ccf9066686a92a083334355b1294362778d527595)
(br 102
(br 206
(ke 4 6 0x33226c539be36c156bb89b38c15e3d89b09530cef)
(br 190
(ke 3 2 0x3265ac1f5b1)
(ke 5 8 0x32b621366a883234a50fa6084d9aacc86aae264457cb9b32428599aa2e6b8842b2232229c5cd996c5ad)))
(ke 3 3 0xb71662bc8d)))))
(ke 4 6 0x1b115f15f294df15e2a4ef0b73542d67195f2d51d)))
(br 189
(br 111
(ke 5 7 0x314ab60c9b332315590c336c36ca70a70a114e0b22049b564cd)
(br 109
(ke 3 4 0x678a767c618a3)
(ke 5 9 0xaf0ba95e5197f2ccaf85999e186234a71366682dc4fb3e26ce30668b70fe768af35457cf5)))
(ke 5 7 0xb569437c67b2e0972d55f0c56acbf8cf65c2a46fabe2fe33cb567c65ca3)))))))
(br 98
(ke 3 3 0x5a9da5b42d5b1)
(br 171
(ke 4 7 0x12a2a58d2ea668c69dabd96d)
(br 169
(br 122
(ke 2 1 0xef5357b)
(br 90
(ke 4 5 0x4a96d29c4d895306bd8cd)
(br 82
(ke 2 2 0x1dec6991)
(ke 5 10 0x898ae946171304cd0cd5b428c5ed713045ad69362668eb2341c65590a1da16e7792a1b13349d))))
(ke 1 0 0xb7)))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube1_ : ClosedState 279 (0x4000010001b00000000000000000000000000000000, 0x1086e002401080210000000000000000000000000) :=
(br 95
(br 153
(br 118
(br 106
(br 68
(br 154
(ke 4 5 0xb75ed3b634d28b6916b996e4ed99274664b5)
(ke 5 6 0x9b0ab13ac39869d89dace2d49b60c4ec4f5c409e4e92a5b8664b51455c45649d09b3356d))
(br 76
(ke 4 6 0xb593edf89a96a4ec0d69daf627631567)
(br 96
(ke 5 8 0x9f17b5ec9db1a09a1c4b513527c59af626c5a89f1b48d17b18a2dca50145350e2cc8e09995b49d)
(ke 5 6 0x5fda514ab88d291a2feba846ada13b26cb684a8ab3157b0b25c45a8972dd69))))
(br 99
(ke 3 2 0x5a94a27ccd)
(br 102
(br 97
(br 91
(ke 3 3 0x534790795c422ca9)
(ke 5 8 0x14229428c955ecc49612343bd710895b41e422ca30a123cc50811835349b16717155ca9))
(br 79
(ke 5 8 0x16b33e5b454ad65d58f18b136c38b58b6ae2bf87558932e33663cb5ada33eb8aae30e19626c5598367d7b)
(br 91
(ke 3 4 0x1822a426d8323462469)
(br 85
(ke 4 6 0x6086517460b0658464460d7b6248d1711022a56d)
(br 70
(br 121
(ke 5 6 0x146abae2549826b46b15b6241e4584811825d8408c11715849b)
(ke 5 7 0x4784922c4d89d10e2e8b88a9304c1b3a2f6d89612ae21d3b0c496d21d6b))
(ke 4 5 0x2f65cc409524a8d228463ca508720589))))))
(ke 5 8 0x991022843c96e0f24d88130c22cc10409865284e89b09d4d49f))))
(br 121
(br 106
(br 102
(ke 4 5 0x30c11ab8ada2e2564b886d5b58f26c26d89)
(br 179
(ke 4 4 0x31e1ac5ecbb2745d8935b48d)
(br 70
(ke 5 8 0x1ad18f2d6bd9352e22ae5ad890ceb329aad65ecb889ab5a9d826a4d8ab17d6d)
(ke 5 6 0x4494d14a1122145d6fc4d56b2decc9830c6a76ab8379355b49d))))
(br 102
(br 119
(br 79
(ke 4 5 0xad8d62ec4db0e2e2136c78a555c61d7b)
(br 97
(ke 4 5 0x249365189b254b7204196b790e1462dc8d)
(ke 5 7 0x634bdafa2ec28c6b06b63c2fad68bdb1e4d91a15b5bc870658d2234b7)))
(br 70
(br 196
(ke 5 6 0x2b638263d6b634ad93b176b38ed9af5ec2d63597113663d57)
(ke 5 7 0xd62eaf61aca51612045ec60d6f2ac5b9a2366182b598f2fa5356d))
(ke 5 6 0x56c358409364f84092a2244788730c0fe314a50950951a4b7624d1)))
(br 104
(br 70
(br 91
(ke 0 0 0x0)
(br 122
(br 157
(ke 4 5 0x2fa5ed8f2f6c797d6b424c52b1218d6256b)
(ke 5 7 0xc78c796b6fcad98d6245edb129a5857d0c79462ec2ec2ed895ad67))
(ke 2 1 0xb597d)))
(ke 3 3 0xd2438a908f314c3))
(ke 5 9 0x81059ca92356b09911a9a8b72d4b397d0dabea6a2dc8d02d48d5f4c317d13a55cb593e08d3056d314d7))))
(br 106
(br 123
(br 157
(ke 5 9 0x26c31a9a97b5acb88b5ab2c39670b5a6a156bdb1e4684e845863495275672dc09b60cb70b7624cd)
(br 181
(br 97
(ke 5 7 0xb72da0b72445a91a5fc458cface254b70b70730634d57f0ab235bf274254cd)
(ke 4 5 0x4e88b2feb8adab995624c2349f))
(ke 4 7 0x16e274891222ac4b99626d83)))
(br 102
(ke 0 0 0x0)
(br 157
(ke 5 7 0x5644d468b1ab5b329a9670c35fcc68c798d2b2bd8b39ad6249d)
(ke 5 8 0x13a8b89a97314a5ac5acab08d60cac8bdad65b49d0ac93a2348b30dbf0a518330c17b30c8d5ad67))))
(br 97
(br 117
(ke 3 5 0xb591a2d6439a27a8b5)
(br 107
(ke 5 6 0x8d13a344548468d108d2a56b0b6ad62da5ac812d4f5)
(ke 5 7 0x294be8b719a9d84591a2745b9a25ec4fad608727421c2741956b2045aca5334cb)))
(ke 0 0 0x0)))))
(br 157
(br 106
(br 174
(br 123
(br 154
(ke 4 5 0x189234ab98260cabb826349d1992ae5ec89)
(ke 5 7 0x57c498ab15e468448c49264db1e08d304428c693a2d2584892dc13a5b8c5b2e16ec48d796757d6b))
(br 111
(ke 4 6 0x6655731a9a8c6b1257c5ac6d98d0ab2257b)
(br 118
(ke 5 6 0xb88891af6357b17b6956165cb8977695693066659d09d1795ed57)
(ke 5 5 0x4e93ec4ace4fb3ecb855d9f4d47057b09b1794d58d))))
(br 171
(br 154
(br 70
(br 118
(ke 3 4 0x166112c89836349d)
(ke 5 9 0x1ee3322ee5ed890f72249d0991227a8970c337c488b513a126bb84db1e7b8489ea1262ccdf18f60d8d))
(ke 5 7 0x16a5fdaf635c931ae0830d776f59117b2fecc87059d6249d))
(br 98
(ke 5 7 0x2f637acc8c89671244c8793d5c12744745a49311a6f8ed)
(br 175
(ke 5 8 0x19abd87b9912744a84697b344a532e33c498e298f08d5acf71b609d224ed6646741be4499a3b571)
(br 77
(ke 5 6 0x11a3b4895ecca98917b2358d3dc6d8ed13a44b321bf13ebd8930f763dc1)
(ke 4 5 0x3dc6f986ce93e166c6ad663c5c4ed)))))
(br 162
(br 72
(br 111
(ke 4 5 0x18a6297f2742749b049abe4697b)
(ke 5 6 0x17f6b4bdb222dcbdb1a4e89730cc796718518d5ad5f1991676356b57c8d19d5ecf7))
(br 39
(ke 5 8 0xa530c4f8358971fc3b4b598b2d6afb3212ec787b8b50ed5ed9723431e57c44afe4d82549d0892d4b7)
(ke 5 6 0x33a4e84dabe1be468b70ce91a11a4e9a21060d61fc1fcc527499)))
(br 180
(br 98
(ke 3 4 0x954747907912a76891)
(br 196
(ke 4 4 0xdf12633ab58c78f52dc8d)
(ke 5 7 0xccab263d7135a059ad646b3a0f5334b707909b19a4486192a76846830d7f17f67c30d772dda5)))
(br 177
(br 204
(br 90
(ke 4 4 0x5ecdcabe768b7035b125acf7)
(br 198
(ke 5 5 0x1862feafafe5accf186bd91a13a2fe468bfabec487a8b59893dcb7)
(ke 4 6 0x10a18667cd6af611aafb62382c493a12a1fccd)))
(br 193
(ke 3 3 0x33e614b763426d7b)
(ke 5 6 0x614235ad18a1ee5b96a3d425cf718a1b1614d6abed7846b0ae0bba6b45858d6bc234235ad2457b)))
(ke 4 5 0x1a2488fe60c9d16b2b25591a1832ac1fcdb274df))))))
(br 109
(br 118
(ke 5 8 0x44aae5744eb2e1525b8bd85c5575fca91c412a54ac21832f659c6655f2a53930c314c1)
(br 98
(br 180
(ke 4 5 0x19f3122146f6941824ab828e86d)
(br 142
(ke 5 7 0xcf8b19872fe7585fccc94a5c5b36f44faae16b67545)
(ke 5 8 0x3121862c6c49575ed7d2c6c48962fab197b624515ad09727d7f27430c4faba33e55d65)))
(ke 4 6 0x9d14a3122fe33d9755cc12a40b217f1c4c3274f5)))
(br 103
(br 119
(br 102
(br 180
(ke 4 3 0xc12847910a3c91a05d28481)
(ke 5 10 0x18d0cd8ba27c692a42c2548c123427c810a513e428a155c13e548850bcaae2cca514e2857b))
(br 98
(ke 5 7 0x54854af65a4264428c11c10ba548a159cc8916ab891)
(ke 4 8 0x29d392ae4695208b304a1099182529da122474d1)))
(br 118
(br 171
(br 154
(ke 4 6 0x6356b1d55c4bb952152608b5)
(br 98
(ke 4 5 0xc359ca118218654b320b361c28dbb5c45ed5d)
(br 84
(ke 5 6 0x730e6449022e26184688107130d9919917713930d9119b0b330d675ec30d5f)
(ke 4 6 0x1c439b32ea9715ec584cd15f3048d))))
(br 83
(ke 5 6 0x1acb189a8a92f6bb82357b1161aca933628d9f5fc334204b51822a587)
(br 204
(ke 5 9 0x1b15f53930e58c3055d2d21822a466af62d258caea3a2be14abdb360a34e411a225392a4c3)
(br 215
(ke 5 7 0x152d8839b1a18a2a5450c36c4b5182bd8608cd5742845b8c55a41521525291a2d539)
(ke 3 3 0x519450b54e431569)))))
(ke 5 7 0x8359c7310a1fc5d88e8852dc5f4ae8c10a3214474b5314294a9)))
(br 111
(br 118
(br 97
(ke 5 6 0xbd8518e2224315612722726acad89c95b55c4089d4e44496360ca9)
(br 142
(ke 4 4 0xc513222455c62982332224a9)
(br 70
(br 73
(ke 3 2 0x5848930430539)
(br 67
(ke 4 8 0x272af9632d62faad8a72ae60c2ad77)
(br 187
(ke 4 4 0x1662ac4d4a32ac408559debf8af)
(ke 5 6 0x7f55d5b0ef60c3091e1824e8d637e66c8155c449391ad5ec57aba15f4e45ed692ba29cab))))
(ke 4 5 0x5487f16628c2a4539560af31493))))
(br 82
(ke 4 5 0x518991649d1e460d7d4e48e8cd)
(br 84
(ke 1 0 0xc5)
(br 98
(ke 5 6 0x4c84c8f22d62649118366448ab21575f493664b895d2f6b586b264aeafe5dcbea7217f1ad7b4d48d)
(ke 4 4 0x1464093a624a155c3290246889)))))
(br 104
(br 121
(br 142
(ke 5 7 0x6c49333e2cecb84e9deab859d570a50de5a8a362433a77a8a18a2755d)
(br 122
(br 70
(br 171
(ke 4 5 0x16b2fa5395b32ec781aca359c1fd7b)
(ke 5 6 0xd7b1e9c97b18931ab184bad233a12eb4963272cc8b49772f658ca7))
(ke 3 2 0xbe88130c9d))
(br 102
(br 70
(ke 5 8 0xbd9465ec7f14631243856ca363c1fcb355c0d6c78b35a458466463d5762563)
(ke 4 5 0x28c4a96e0d230ca5106314a515220557))
(ke 3 3 0x4990ace8a5))))
(ke 5 7 0x468468a5234a289d5fd573bd1d09d1d64e8a32342744b8a3294f5169334c3))
(br 121
(br 177
(ke 2 1 0x1615ecc1)
(br 180
(ke 4 6 0x1fd7b102578ab9365659f2ae4f834942778b7)
(br 119
(ke 5 7 0xb396b33e10a2b6468f221456c8127c5ac8355c55cbb8fe1761fd7b)
(ke 4 5 0xce8d2ac2438811860b3234c507f5ed57))))
(br 118
(br 96
(ke 4 6 0x8d1ac52af611a558b706521c21c89)
(ke 5 7 0x4494e11a2e8f2b485ec8d10eabb3a2c614ebd89d55ca92d21b55ecd2aba08313abd8a920561))
(ke 4 6 0x3c91aabad65641e4b7102618a5))))))))
(br 143
(br 156
(br 118
(br 173
(ke 5 7 0x1b62d56d30d670db5ec59cbdabe19e628664cf31e57c8b)
(ke 5 7 0x5ed83336624bb8658cf17b6ad5f030d8936d7308d18632c2d42a48b33d63))
(ke 4 7 0xdf0eb5f4b698a33c5b8654b698a6d9ea3043acb5))
(br 162
(br 118
(br 171
(ke 4 5 0x3665b4bb8645775ec36cbdae217b6455f)
(ke 5 8 0x5d58f58cb79771755cc2c6bbaf62b6332baace0614b530ccb0db5cc18ad8ab65ed5f))
(br 106
(ke 5 6 0x16d56d7731e18a6dace2cebd8ac84e8f759d5f0f70cb58cb7)
(ke 5 8 0x1326f98a1d6af8b70c533c56c2fa56cc53d433630cf557cdb08d16e1d662a3a0d72be618cd88d33cb5)))
(ke 2 1 0xb18ed)))
(br 141
(br 119
(ke 3 3 0x9eb36ab95f)
(br 109
(ke 5 9 0x6a86282456d2723489f0a14e41fcd5274a6abe2dc2be4e93d2a4f5)
(br 111
(ke 5 9 0xa91393141264e8ac8da2a545139294c557c45c32249abe6a83365ecd5514ab)
(ke 4 8 0x2d659c1aa5159729ab586ab06ad98613aaf8b7))))
(br 139
(br 173
(br 154
(br 171
(ke 4 5 0x314c59b6d8b12e38eab16322bb9da18622cd5)
(ke 5 5 0x37c70cd50c51a528ced0c337cc508b355210db1aa3b57b))
(br 166
(ke 2 1 0x1572a4ed)
(br 162
(br 118
(ke 3 2 0x4cada4b95d)
(ke 5 10 0x1c4df1a2be98633c6d98a18a5a848863d5d5b4d504c85d3145f46b91a10233a469a2354f5))
(ke 4 6 0x3347a99a37c624624cd26ced2be1953b4a9))))
(br 118
(br 154
(ke 4 5 0x30617760dbf11a27d992ee508b599b1895cc8b)
(br 189
(ke 5 11 0x1391a4a936d892ee27c658548cb28c20466c690cd27c9b1aa1363348d)
(br 98
(ke 4 6 0xc49b69caba33d5d19ea297362cb5931)
(ke 5 7 0x9c9712d44f42d53962433cc48db2d65493d126c588b33636c60c60d3d32d5f))))
(br 106
(ke 4 5 0xdf8cf1165cdbf19e9a8cd)
(br 109
(ke 4 7 0x2fa61825aba4c8cf3141ea6191d294314c1)
(ke 5 8 0x658a512628d7b4d44598a08137ccd0be98337c9a9ea618cf)))))
(br 106
(ke 3 3 0x36c234c35adbf)
(ke 5 8 0x18f0db09f5ad453145a826ca53345aca699a32cc306253d2a4db2ee1865144f89357ced)))))))
(br 90
(br 118
(br 102
(br 106
(ke 5 5 0x38211a09a4d8e08da448268abada2342dc61a6651c9b22571)
(br 176
(br 64
(ke 3 3 0x1123d44a8a9)
(br 74
(ke 3 3 0x1ad11a448a9)
(ke 5 9 0x3a8468468b27a8ab89a09a449521572de2ae9d9471b45bcb728657ca9aea55c9d9120da34a4496f4cd71)))
(br 186
(br 158
(ke 3 3 0x142cc8ea902112754a9)
(br 153
(ke 5 6 0x1692e2c897127c2e2ea9862daa98d28b8b6662cb6b5a13ec7952152d68ea9025c589)
(br 163
(br 214
(ke 5 7 0x15226ca10842e9525bcc32e63c99e628da3364483144925422481)
(br 68
(ke 4 7 0xcd952cc99e30c4d84d96e17773571)
(ke 5 8 0x1993845c46289b12a3c8408952843363d8c313e1ec4399e3cc618da294a9)))
(ke 5 8 0x28d892e22e25bc28d8f1ec205ad5a462d710ee6345193e16f1ad5dcc798e5c553))))
(br 196
(br 84
(ke 5 6 0xaba8618a2853306787f2cc438ab51c23c43a663686a1e62dd63)
(ke 5 8 0x7f1941fc708b22e811e1664f9022c86d09f11e50caf92a2481a93114a21d991943685d0e1204a1))
(ke 0 0 0x0)))))
(br 103
(br 137
(br 157
(ke 5 7 0x336bb95f19f59cc6abe2cebda8a336c38bd8b71c259d69)
(br 173
(ke 4 5 0x3156959ccd8ccabea282deafb369e935)
(br 163
(ke 5 7 0x718e116ebaad2cd95f46c3322dd695ac2ac5b8cca36c98d5855b3616d6656b5141c257cb6b362ad6f)
(br 154
(ke 0 0 0x0)
(ke 5 7 0x17516e18f5ec625755ecc163cc38c488158d311315bc65abe332b68c50539525b854832d9957ca151553)))))
(br 158
(br 175
(ke 3 3 0x1632ae5858933255d47)
(br 154
(ke 1 0 0x16b)
(br 112
(ke 4 5 0xad902312a391e1a94e284a91ad2c29d985)
(br 91
(ke 4 4 0x62ca92c2549534ec2a547)
(br 84
(ke 5 7 0xa3b827185994665c51c7331621c8f6244482d99b1576241cd7b29c624a1)
(ke 4 4 0x2a64ec6bdc11572d2eaab659cb184c8c14ed99))))))
(br 179
(br 157
(ke 5 7 0x58cab9323549c8b48b8aae17c61aae5483848113913961ca9664a313957c2dc87)
(br 156
(ke 4 4 0x17315728d5b32d7d2ee57d1f)
(br 67
(ke 4 7 0x1b12ea5b4b496f1451968f8a296d56c6cd57)
(ke 5 8 0x2f65a45ccd8b0a488a3b5e152ab96d5149883325a59b2f6a38b6aa655ca3))))
(br 186
(br 156
(ke 3 5 0x61cc797754cb195f)
(br 163
(ke 5 7 0xad88716b06a31430ca1112bd946da8518b695210e20428ca1112cc85486282f8c32a4a36b59b)
(ke 4 5 0x6655721c6655b17f0813d4c7aa61992855f)))
(ke 5 5 0x2e95705d2a42a5610ab9524d4990ab8da15717b4ed9b2a539)))))
(br 113
(br 106
(ke 5 11 0xaf0914cca387915f1649b0792c65b88d0b73044c8c4a6a8981563f8b744c89)
(br 101
(ke 4 4 0x1fcb754c26cb1aa65babe18f54cab)
(br 175
(ke 3 5 0xa189316eb192a59cc7)
(br 93
(ke 3 3 0x16b2665b917)
(br 91
(ke 3 3 0x17f12aa198e14331d63)
(ke 5 8 0x26c528990a32344d45fc8d1bc11e4d88d2ac11e2fe67d3d45cc7093156578bb8a996b4f49f))))))
(br 101
(br 81
(ke 4 4 0x408ab0fe55aa621c4d4c3)
(br 67
(ke 5 7 0x4f56f665572723babe2be266b896e1fcbb8c31894f45dc3f8c34e55f2045bd35)
(br 137
(br 154
(ke 4 6 0x306bf8b5b1254c1892bd3363cbb95f)
(br 64
(ke 3 3 0x3fa7aaf8c3)
(ke 5 8 0x8b8b74cc1125b9aa16e16eb59860fe5bd5313d57d990772dcaf0b725c3155313616f54c7f14557d85)))
(ke 5 7 0xc592e15b0ab57d1726c5b8b7a6a16e5b91f13957c22c6f09d1fc2dcaf1e567))))
(br 99
(ke 5 8 0x1e56950d833262dd390c7b2a99899ace4a8ab8a993612ead8b19692de5acafa869e8d5)
(br 97
(br 98
(ke 5 8 0x13313360cb09392544e4790b7a664a9471c43c9855d45d425c7111e5bd13)
(br 106
(ke 4 5 0x2253515727cb795f44c9b)
(br 89
(ke 5 6 0x1c44796951c5bc4f8af4cc1c44e4a390e8f81131c46f5fd3b)
(br 80
(ke 5 12 0x8121c5bc59d891c410ec1871664b5851b129995327a199145475d4c28408a39335d569)
(ke 5 7 0x15f2558313d13d6145bcb192a388c2ac28988747c2c92a2a43a8c28f2ba8a3)))))
(br 93
(ke 0 0 0x0)
(br 96
(ke 0 0 0x0)
(br 106
(ke 1 0 0xb3)
(br 117
(ke 5 7 0x1bcaf88f16e8989716e584711476242553960c63cd684aaa60e22664ab3261575)
(ke 4 4 0x9c871254590f2615750b315e27ca3)))))))))))
(br 112
(br 158
(br 107
(ke 5 7 0xc4a8a5bd532c60b754d5f0cfad20f6ba96f50c1e6a193555c6c4102b4b1258547)
(br 103
(br 163
(ke 4 5 0x1b155c755753125bc23569)
(br 171
(ke 4 6 0x2766241759b32ab093931254935)
(ke 5 11 0x26a61cc7af6142b585ac7b116cd8b795619b2a429dad584c398558cb49894ec2855f1891892455b)))
(br 196
(ke 4 7 0x2956b31eb48c31c12a4d68a993b614704cd)
(br 102
(ke 4 5 0x2a5d512a1952a48d1022c6bebaa59561)
(br 186
(ke 4 7 0x1434758f2be5f451cc375454d85)
(br 156
(ke 4 6 0x31e30d8d2f656d8f186ca854afa15b31d85)
(ke 5 9 0x5ec8995b1610caac21ad5858d63d431632c2a98599572de2aec6a6a61426d7d28e35ab08e2284c3)))))))
(br 142
(br 157
(br 81
(ke 4 6 0x18963c66ad217f55cc3059d57664624a933c64545)
(ke 5 6 0x18959c55c619ee1ee0c32ce6292ab48619990a933c2840b64292ab48b318614267bb21892556958ccd))
(br 161
(br 81
(ke 2 1 0x17535d57)
(br 74
(ke 4 4 0x15e1c6669ab2a6ba98e16f15cd7)
(ke 5 7 0x16e5389b2aec78b30a71e614e5bac618f3ac5b8cd1ab2a66b90e2ea34591)))
(br 163
(br 186
(ke 5 9 0xd70dc8a2688d89022f67546b95216935c688c36e4711022147c433c6b8d16e442842ba228833c7175599)
(br 179
(ke 3 5 0xc36257b2b6b496f)
(br 102
(ke 4 3 0x664cd92ab490a4aad26257b)
(br 200
(ke 3 3 0x16f1ae4a8a3)
(br 123
(ke 5 5 0x6b8a90c3254579661c66a8bd99e2e626c27d6b35d99)
(ke 5 7 0x12ab49d50c31365acc78e3254eaad2cc8619691aabd96f))))))
(ke 5 7 0x664518a98b4af65acadaea2ee63cb397d32254cb492a2a468abe5ecd98dcaa65f5995d51f))))
(br 102
(br 153
(br 87
(ke 4 5 0x428e31892cc214590a310a4a8d1)
(br 79
(ke 4 5 0x54c4a840b1e102e0810a40b1ed68a9)
(br 55
(ke 4 6 0x1863556f1c1214408b7186d68ba8b72a57f)
(ke 5 10 0x618c7117214b595651c7996f07b156354b308314e5b8fe21c31d8f))))
(br 157
(br 171
(ke 5 9 0x2cc38c7f0a529c3785188128c6a97d664584a90d5152c699e1466346793e2fa634c3)
(br 198
(ke 4 6 0x167624689690a52a450895)
(br 81
(ke 3 3 0x5d2858f1e62dcd1)
(ke 5 7 0x2dc4789b0f6c78b729c204174a933c1aa598b396e33ca518615e2ac584344852045842048525569))))
(br 169
(ke 4 4 0x4f902255471472eab7963)
(br 163
(br 183
(ke 2 1 0x8d26cd5)
(br 189
(ke 3 3 0x678b30b326c34569)
(ke 5 9 0x18f0cf6248d13e30c6ab323aa07190a4098966410a469a2b48adace36e63cbe8beb3235575)))
(br 175
(ke 2 2 0x2c65b8e3)
(ke 5 9 0xb79e61e6478af1ed8f10e27c06b63d6f2ac58cb796e16f2ac5ecb72b6bb8478b316e1023456918d5bd6b))))))
(br 154
(br 62
(br 190
(ke 3 3 0x6c57744d39)
(ke 5 8 0x1b116f1aacc8bca721730d7166b79aa55c19e19ebba269cb1a54ca195728e17f2dedea26cc98d1b94e56d))
(br 46
(ke 5 8 0xd73556f1774e5ad02266b9aa388a163416e25cd766499957664c69366a86ab224e56d)
(br 56
(ke 5 10 0x1ae31a7b85bcf76b43dc7918d0b735c599aa27c61b32102d88638c34e51309c8a263495)
(ke 4 6 0xad98e11e618d518d2541426b94611328449))))
(br 106
(br 194
(ke 1 0 0xd1)
(br 78
(ke 3 3 0x15e7ba664ecd1)
(ke 5 9 0x17318f23451c164f72ce5d56d35a28e21c59c33d6d16b294b4a764ccb69473dc7d0b19262ce33c87234d1)))
(ke 2 1 0x46895))))))
(br 121
(br 104
(br 161
(br 183
(ke 5 5 0x23a54c5b4b75cdb9475211ee23a594214a5161234cd)
(ke 5 10 0x16e4ec335b31bf16e6656b17b51cc58d72c65b5210d62543357504f05b67c8763c8f))
(br 153
(ke 5 8 0x2fa584c491a16e2c24699a3548f1610a32ac6a8a516ebf83355311a3556f)
(br 156
(ke 3 3 0x2fa6797d59d3b)
(br 162
(ke 4 6 0xb728e3146a86aada1aa4293b)
(br 169
(ke 3 2 0x5fd1d33c5b56f)
(br 139
(ke 2 2 0x2acb597b)
(br 157
(ke 5 7 0x33c7b85299a08e99e518cf3225183f99a59aae189334b7023c8d33569)
(ke 4 5 0x11a66aae5bd7d0bbafabd8bd9566696f5b4234d5))))))))
(br 107
(br 153
(br 102
(ke 5 6 0xbe8b8ad62daa98f226c448a92345f45b88d6241e4d5)
(br 106
(ke 4 3 0x2da2dab5b1a4dada22535)
(ke 5 9 0x5f454cb597d1535b4c11464f81ee2549f15e6091a242b7a6a16b27c4c8204a3234f5)))
(br 139
(ke 5 8 0x28a90a8663d435d4b5a862dd6914358c9c8bfaa626ab78bf85799f5ac5acb6ade56d47)
(br 163
(br 75
(ke 3 5 0x1832fa5b4f51aaad8eb)
(br 173
(ke 2 1 0xcf5ccaf)
(br 185
(ke 2 1 0x5b56b)
(br 77
(ke 4 5 0x2de2bd8318f5a4bab06d585b56f2aea1993)
(ke 5 6 0x67ad623c16ec1a7a5f4b6ad62dea18de28655cb7867aa664c83)))))
(ke 5 7 0xcd8f6adb1e0de5ad6f16f16d4849ea6a19a2b6c7866ade4085ccb296d5bcbb85cc8b63cb7))))
(br 103
(ke 2 1 0x6693b)
(br 106
(br 101
(ke 2 1 0x7f54d35)
(br 154
(ke 3 2 0x274895b49b)
(br 182
(ke 3 3 0x8910e334892ce334b3)
(br 161
(ke 5 7 0x28e578b899a1bf484c6ae25cca39ad334b30b319a4780de51ccd26c89)
(ke 4 5 0x19aa398d4ed9f334c34cc4ed890cd51c9b)))))
(ke 0 0 0x0)))))
(br 117
(ke 3 4 0x4a9825d4c151c9d8c3)
(br 122
(br 103
(ke 5 8 0xa385d5b44e427cada8eaf854c812dc57c99157334b396951c2654527a4e48d)
(br 97
(ke 5 7 0x871463884c8b39212dc9d17d5bc5195f59c59c2a57d1e4624f72341325484c8ad91aaf8a99472dd3d)
(ke 5 7 0x27c57c7b11aa186256b51c9ead628cc587b13632d53)))
(br 113
(br 106
(br 154
(ke 3 4 0x93089224c6a2699921)
(br 102
(ke 5 7 0x51caf8af87f29451c5291e28e678999ad0c7a8657c51c99ada2d226d4755c9d94710ab69574cc8d5c479)
(br 70
(ke 5 9 0xaf5c44ecafa766248f63d632ae2765ad330a29335c4689635b4f70890b289921)
(br 198
(ke 4 5 0x4d96d16e54d331a54ec5ad433dc7d)
(br 91
(ke 5 10 0x2a63e947344448790b9ad2514910910c11f5430911642d62acb9a8e50c79484242a39ee2251d)
(br 182
(ke 5 6 0x930dee09711e44883691233654caf84cc79122b58fe2d651d43)
(ke 4 7 0xbb8bfaf6a39432f6a39871eec793b26c3dd5f)))))))
(br 142
(br 91
(ke 5 6 0x4f45a45ad21236518c15ed213454703a95e9098209514668aeaa1859cd109e8379ee60ac633d3b)
(ke 4 5 0xcd22460a8ec8a7668af65b48d))
(br 103
(br 102
(br 163
(ke 4 5 0xb2584c48b091aab8ab9611740b65e45d5d4a9)
(ke 5 7 0x63c5c41f48111218d624336c48ba548b18a90a955d5f4ec5f4ca91a408a515711ac484295757d3d))
(ke 4 5 0x5955724226a4848d1352dcc1))
(ke 3 3 0x2a623caf935))))
(br 104
(br 106
(br 157
(ke 5 6 0xc785dabe2be6785b95ec685ad5f33c5acb757c7d2dc57c9717b2ed8f6348d)
(ke 5 7 0xc194513a4b89319e2ec8d0b596ea194715f0af5ac33c2dcaf51c1692bcb74cd6d))
(ke 0 0 0x0))
(br 103
(ke 4 6 0xb5a8e2349a866aa60b5adaa3865a6a6a93b)
(br 102
(ke 4 5 0xa189b1121129d85c4d70c317135c8951cd5)
(br 106
(br 101
(ke 5 6 0x59d5f11f11f57cb726a3062fe558bf96eb6ad654d33)
(br 68
(ke 5 8 0x54cab916618974d410ea382f86f2be6193b26c0da4d91a28e5c4b7)
(br 71
(ke 4 5 0x1355ad6d2de5ec9b18f54c61d3b)
(br 77
(ke 5 8 0x58d1f57c9a8b6a8623a2ad7b2beb68268de2da618a18c10f2b6b3660cc99aea382dcc29352453b)
(ke 5 7 0x13530c4d4b6a8a116998aba6a57d6b27c2bc2864f89122d47)))))
(ke 3 2 0x57c9ea8e4cd35)))))))))))
(br 157
(br 106
(br 153
(br 123
(ke 4 5 0x30cc793623c15e7092a668c398f09d2bcb7)
(ke 5 6 0x4f8cd08f3b42bce119f5ec7099a07f3344fafe2f667c67587564e3))
(br 162
(br 72
(ke 4 6 0x12a5b95d0952ba5d8f50b72fe4d82dcdb06b384d1)
(br 61
(ke 4 6 0x469c62bc57cdf12a2be2dcf70358f7274e1)
(ke 5 9 0x7695e57c574f71a25d8629b62bc294870db10e4e82749944c4a84e8893dd99)))
(br 180
(br 112
(ke 4 4 0x12a37c31e4a9ee63c4f8af254cd)
(br 98
(ke 1 0 0xed)
(br 161
(ke 4 4 0x31ac3987564df09533438d77)
(br 91
(ke 5 6 0x38c3c8cf90e18f304db0469227b85999a31e3dc21c7b95e5fc95)
(ke 5 9 0xf730466871aba6f91a304cd1da0e35ac20d473dc304449b65657b)))))
(br 141
(ke 4 4 0xc687a8db36d8726c334b337d7b)
(br 198
(ke 4 6 0x19a70ad61c25e55f0e15dc1c27baf615e27d83)
(br 207
(br 68
(ke 4 4 0x709a51ecdf60d7117b6545ad99)
(ke 5 8 0xc13dd713266f8f7624b5b8216b704e10e31eeed87092217933a1b6c4b823357b))
(ke 5 6 0x6bdad37c6db06e08c19123121126083d93a254f70e117b22491)))))))
(br 102
(br 153
(ke 5 7 0xe15fcb598963daf2fe2943844fb1ebd9c62dc23cc3)
(br 180
(br 112
(ke 5 7 0x35a10a628b088523419461d8f214c49424085fca398f2343e9a204691ec789f1612bc95)
(br 91
(ke 2 1 0x6d8f7)
(ke 5 9 0x6c5611825ac19e46a8e11a1af235b161cbf86087919b166678a99b6c7af61b611a27d872eea18c5)))
(br 174
(br 112
(ke 4 5 0x8d12a5e5612145dcc7b3a6647d589)
(ke 5 6 0x5ec8d6bd7b67caf826d7b63cdb16117b0af234c13b40f2142c6abe5097d18d304688795ecdf))
(br 109
(ke 4 6 0xd1142254378c50a720c37d43)
(ke 5 10 0x6291aa9936204548679426f8d11662dc274294b330c0ed7042858d37cf5)))))
(br 118
(br 112
(ke 5 10 0xeb146ac91314613ab083892a13a2fe4a8a34e4c307798637cb30792dc6d8578a31422a4cf)
(br 98
(ke 5 7 0x304548b4b3e54d5d28a6d83166daf65184c84c94533d9117f0db6445f5593065dd39)
(br 97
(ke 3 3 0x2722a4a91464e4cf)
(br 96
(ke 5 8 0x1771de54d3d19e5a4474db5ec5653315f15f22438c67af636d5d15330636d39)
(ke 4 5 0x5982e8b333c9951499939)))))
(br 142
(ke 5 5 0x254d12f6609b629417f36ceb3143dcc35149d2754715d3449509517f18328cdb314e1)
(ke 5 9 0x9c9452d26d9ea3bc08a2549d09523428c89827c9d36d5d384c51821c215f2344e8ac99e7a8274c536cd1)))))
(br 153
(br 118
(br 102
(br 182
(ke 4 3 0x3cb12408629522e232cc1)
(br 50
(ke 5 5 0xc12857b30c6d08d1364a8bd94311a408c489509563ce1)
(br 61
(ke 5 7 0xb597b54c23d6b2e6c78c889f2f6a38a997b17b12a4e84a96ebf8cd8b318a102658a99752856f)
(ke 5 7 0x17b1c15ad8718763c51dad08f54c694384b78de12a234c33144d8cb2bc51c32cc5aa61c2c797b27d83))))
(br 106
(br 74
(ke 4 7 0x5d85d93e17b5d479122c38b72bc2dc9d)
(ke 5 8 0x2dcbdad6316a9826d8f17b67d8717b33e60cc7a8e19d1e56f56427c7184d49d32c13a659472dd13))
(br 113
(ke 3 5 0x17b2a6ac8a9aea608bb)
(br 112
(br 101
(ke 4 4 0x9f274518899535fc21d6f)
(ke 5 8 0xfe2bc518628a121c518952bc175284875bcc304e93e598a996e31e1535bc9518a28cc7))
(ke 4 4 0xc33149f18ab583157f54c3056f)))))
(br 106
(br 123
(br 163
(ke 4 6 0x38c2444d9732bcbf92a5b84d98609b5c4cd)
(br 169
(ke 3 2 0xcb5fc62c8f)
(ke 5 10 0xe308913516e488fe6589513ebf85791eb582dccb0de27d8302546581f4cb2dd6b2bc38c9f0cd23d8f)))
(br 121
(ke 5 9 0x136c986090e254458458955345ecc193a17b484484af234087275595b40f22549b1c232ccd)
(br 122
(br 102
(ke 0 0 0x0)
(br 101
(ke 4 4 0x9d60ca996b16d09f64d8f)
(ke 5 7 0x2261fc5cd6f13e0acada4e84f91a61827479046847af6629861865ecd12bc9d2da63c4f8d111223cbb)))
(br 101
(ke 4 6 0xfa13aa6ab23e89f5649d5ac274baaa6708cd)
(br 113
(br 102
(ke 4 4 0x50caf26c8d12a3c8a99ad3840f24685ecc11b56d)
(br 87
(ke 5 7 0x106534b68a6a9a5657b17b5b467cbd8952342349f08d3856b)
(ke 5 7 0x11310e22644890af631e234bb23c2d63fafe08d61c9f)))
(br 102
(ke 2 2 0x7b31c95)
(ke 5 8 0x11a0be13e8981c4af5649d15916f12a33289ad60de619735bc274af13ec18ac84f8af60c2751363cc7)))))))
(br 122
(ke 4 8 0x14731e3348f2fe1522a63f86691ab79e62bcd1)
(br 112
(br 154
(ke 5 8 0x7d255131a4ac83494616e16f6b58f1ec1c49f2a64e85789f16d28c85)
(br 82
(ke 4 6 0x62ccf9a23f84695310ab78c788d2bccd)
(br 102
(br 199
(ke 5 6 0x15e27ca1214810af3442bca90852bd6f1ec5649f18b54d4d07b62495)
(br 79
(ke 3 3 0x54d7f5ac21547)
(ke 5 7 0x5ac5f4b5afe12a2144697f51c634a3aa62eaa388d0f366ca9af613a2542559b6b4254255ad2156f)))
(ke 3 3 0x6b45d2fa2da5648d))))
(ke 5 11 0x1591466880d662c2d647b3e19f1fc50c875b4a198b2f647ade08d17d8f3cc579a23dccd)))))
(br 163
(br 102
(br 180
(br 112
(br 104
(ke 3 4 0xc50a328c5398f53495)
(br 64
(ke 5 4 0x306508a68428724a87184292ac7a3a429be33c5d28465)
(br 74
(ke 5 7 0xcaedaf6ea98f60c21c47aa634a306caaba05b184184856645745ec63d6f23ca714d07263ca3)
(ke 3 3 0x50946349aa2148d))))
(br 203
(br 189
(ke 5 7 0xbf98f17733c26c46b5a3443f8d6936ed9be4757510a0da344c11aa31ec195e1ad76d9f)
(br 200
(ke 3 3 0xa12e21424a8d1)
(ke 5 9 0x306cf8df0a99b63cc718469aade8d797f306ddb865ac5cdab0df2d6ed8e606248d60d6d2863149f)))
(br 60
(br 182
(ke 3 4 0x2359d38aae881)
(br 161
(ke 4 3 0x6b59129c4aaf62de37d71)
(ke 5 9 0xba11eed98314e468950db1e662af60db314b70429020edaf64d92a1be38c4a8c18b73548d0f3315a5)))
(br 80
(ke 4 5 0x6f94305d0953b4c51bcdf28cb99916245f)
(br 216
(ke 5 6 0xb71822dc81624628665710851c64091a08d5c469186468810b79e64a86f8e6644d1)
(ke 5 8 0x1432da3e8688d5304344f35eca185357b5b48d04a91a4084a81467991a688344a3305e5))))))
(br 183
(br 144
(ke 4 5 0x1912f630c6785657b3226dafa50c6ec8d15257cdf)
(br 189
(ke 5 6 0x37c354e11ee3cc6c4e4b7630c7bb320a76c43cd996b573304db2046b4951c55c46885cdc566559)
(ke 5 6 0x50cb68798d8b7a2a66c4f350d912e61531bb5cd993847f)))
(br 174
(br 81
(ke 5 8 0x9f3042857b314ed0a9983664c49c217b67cdb0c49426f860ce108d5b4e3)
(ke 5 8 0x9097b07bad616cc18f7624bc8da3122f2d299d18967c376c48f763d7b0f3485db))
(br 189
(br 81
(ke 3 4 0x1e63f9b63846f8e3)
(br 144
(ke 5 6 0x11eb99b630c678d5054b3e2bce30be942136234c11a22a4df)
(ke 5 6 0xa937c2cc609366186f9aa2557529a304ed56467cdb)))
(ke 3 2 0xac991284a3)))))
(br 106
(br 78
(br 91
(ke 3 2 0x1362cc5ec95)
(br 201
(ke 4 7 0x15d5bcc799d5ec9088997b242cc8910369362ccdf)
(br 69
(ke 2 1 0x628b3)
(br 174
(ke 3 4 0x63cc49996fc66d9d)
(ke 5 7 0xd167c245b16b4708c51795b54516f33acc8618f33323dd211210af3cc214df12a0ea6d81d49b3dd7b)))))
(br 111
(br 104
(ke 4 7 0x122bb9935ecb695d1212343f8e1)
(br 89
(ke 3 3 0x3843c91a3cb0629521)
(ke 5 7 0x991932449b30c0da46abaaea421b6b79690be6d88f8d638d7b26c0e31b49b5b4c1)))
(br 123
(br 77
(ke 5 6 0x1933042bd830914745e55d0e35b4c15ec5fcb488d2445906f254b7)
(ke 4 5 0xbd91e5b83e92a5b95e15e0af1dcc1234e3))
(br 96
(br 121
(ke 2 2 0x136b78af)
(br 113
(ke 5 7 0x3697967cb4abade819e23d9f574891352869085742bd9d48409b23d9f36d7b)
(ke 4 4 0x5a4db193245931b4db26c5a4b3)))
(br 113
(ke 5 6 0x29a4a8a53440fa2c9daae9c23eae6a6af64a84394a5b82dd2110e2548d)
(ke 5 8 0x2d25ec79122534b6846847986254ed0a692a70830656479314f3))))))
(br 98
(br 109
(br 142
(ke 4 5 0x2f630651b3e1824d8cc97b5cd532d65ed7f1fceb)
(br 169
(ke 5 6 0x1695ed751695b42a4992ea76a8a2ea5b56f0b79d628d5d11f2ba3623856f07327c9d)
(ke 5 7 0x5191e2745fc7f0678a75f47f66cae8cdada348548a293a28c9f)))
(br 112
(br 81
(ke 4 6 0xbd973514b69751933125d55d06ecaf57583)
(ke 5 6 0x5a4af624b496f44c674955bc2264aaba4e97509d09d25559))
(br 117
(ke 3 5 0x22c4b89d11a2f6518f3)
(br 121
(ke 3 3 0x6d28c5489d)
(br 103
(br 122
(ke 1 0 0x175)
(br 81
(ke 5 9 0x2fabd8d6054adacdb2263cbf99733664d532f6768215690ed5ed73)
(ke 4 6 0x15e5489928a548fe2d260a2676921)))
(ke 3 4 0x5489d1b44697b28cc3))))))
(br 118
(br 96
(br 189
(ke 5 8 0x33238c38ca30d286d37cae8b49c69e85b99e3993e26c4894208926c8f1c66d85753d14636d75)
(br 180
(ke 5 6 0x6d86d8ca1d46b4b8a7a36c719361c65b8519ab3bdd3)
(ke 5 7 0xd899936c910df3ad6f146e9860d9f0cc9224486d86d93e38ceb05dca133c66ce328d5d)))
(br 103
(ke 5 8 0x2845bcc32ee67d750b31452842856f44cbd9521131325095e0a12a4a3)
(ke 5 7 0x670951c4478a3021d4513a4d9be1be2b2ce870b123844a8a35ed4d0751463857528428ca5)))
(br 122
(ke 4 6 0x294548b494523430d6133a1752110e4e8db)
(br 112
(ke 5 7 0x344b78c4aba2dc122389751c41c49d11e618b30912dc95)
(br 103
(ke 4 5 0x5395f1466f8db0a33bcd1)
(br 109
(ke 4 6 0x6245b94a3325484e9365b4c1)
(ke 5 9 0x1462bc21d6f2ea448b7b225ec6acc18b7b2214d2545349d5ecef30c2ccdf048897254e3)))))))))
(br 161
(br 106
(br 113
(br 144
(ke 5 6 0x6f8b5b3e5dc2eabb95e234af08d2ec608d78468af6658d17b3358f)
(ke 5 7 0xcc8af19957cbb8cf9775a457cb49b60e161c70d773343046896d09566575))
(br 121
(ke 5 8 0x176a282faf6c79970af5dc2bd8706099f6fc2bc43ae6b78255690b30c126cb9ade384cd)
(br 111
(br 104
(ke 5 5 0xc16659924cc764c932452122ccc8bbb265b55916f2d25b4db)
(ke 5 7 0x1825a430517304cd61cb7aa61213055f066aa6639360c133433479177484b3))
(br 99
(ke 5 7 0x3b55f1da27d9304aab21227a96e0b7b264d9b6193254899c213a294cd)
(ke 4 6 0x2dc893822deca8488ed5a4bb16f304254cd)))))
(br 102
(br 183
(br 109
(ke 5 7 0xc5881304408c7a9aa98bda360c16359f0c5aca32a5a4a99c2b98b5821599654a98c59b35351d)
(br 121
(br 207
(ke 4 5 0x35a665b317b3b45ed6b15e469772ca23d8f)
(ke 5 8 0x4756b2e2408bd9ad5cc2e668aca16ea986648d2a65b4b2b1e05b5bb205c131a72d77))
(ke 5 7 0x29c8131d772d611ac798e6c4c69912e6a99da50b3e6888514a2f6408cf8810bb94e4a98e5cce1)))
(br 180
(br 187
(ke 5 6 0x254284df09538c20429c95384314508953b4c695927cf3)
(br 195
(ke 5 7 0x11738c47c5389b66c9f36c385530a991723429c5093e384df09f0bb2bcf3)
(ke 5 7 0xd9b66d798b0df5ec8f88fae629c37c33270ad62f627cb29b63cd9f)))
(br 186
(ke 4 4 0x1be54c3d55f5ecdf54caf9da18e28d77)
(ke 5 8 0x13e37ccfb1ec791f14a29c27ce361cdb18f3cc14e6d8578db2ee0a75dcdf5ed1b))))
(br 98
(br 109
(br 183
(ke 4 5 0xcaad68e99931e64c63d6d1f553)
(br 180
(ke 2 1 0x27ced)
(br 175
(ke 3 2 0xb2b0ea98ed)
(ke 5 8 0x312b691d0c3aa6c791e2f66545f1d6b98c491d61c31eb694654d1f076b1e65c67c4a89b61c9f))))
(ke 5 7 0x3cc29479a3a28ab494528c4e8cc9592545bd130955d4e1))
(br 112
(ke 5 6 0x911525b8b793a5bd532ee14e52b262ea2de4ea3a0b7254d1)
(br 118
(br 96
(ke 5 8 0x1391715d4b489f4f49c8b6ab26f8478af06b37d7b13d14e638478489422d22a69c93627cdb)
(ke 3 2 0x193244c75b4db))
(br 104
(br 109
(ke 4 5 0x1522ec1d57b2de2dca50b72551d)
(ke 5 8 0x5d414abba4221c5184a9c68e91d2de2de3588e8c121ca507a96e16ec791a2de4e8638b7254f3))
(ke 2 1 0x6d8e3)))))))
(br 169
(br 143
(br 166
(ke 0 0 0x0)
(br 162
(br 118
(ke 4 5 0x2dcd52ea4d8a918a6d8c306298f5d4a3)
(ke 5 8 0x37cac9753d4b68db1ee6a84e830c9514aba9c20c735412aac8db384c5))
(ke 5 6 0x668b48f52de304db199177304c1335975a465cc119a4d9775ec304304cd5bced)))
(br 141
(br 118
(br 156
(ke 4 4 0x4d8c30c15dc36c4a94a1be36ca9)
(br 158
(ke 5 7 0x608df30426ccd5ec575890a95d457426ccd65c3356f)
(ke 5 8 0x1893344e96f1be669830bd98a6d9820cb3545d46d952bf867946628315595dc18a6db2ea294d)))
(ke 5 8 0x9d16e7a9b62f66084e98a15232c4d8bd93136ccd17f0db57ccb9aa0c533cef))
(br 137
(br 112
(ke 3 4 0x2de669750639aa9a939)
(br 102
(ke 3 4 0x6256913161caf96f)
(br 106
(ke 4 5 0x719825bca28a28c507f2dc9d18f18a4d4c7)
(br 118
(ke 5 7 0xbf95f2daa294631e549691b15bcc55fc4f8c6abe5a425c27c912d2659750a15bcc1)
(ke 4 7 0x1735d4a2ada574db18633cc5)))))
(br 118
(ke 5 6 0x15d1b15bccd1455d44e5592ba658df0c133c638bd96f3353d)
(ke 4 5 0x6f8c5344b5936529be668669c613a37cd5)))))
(br 141
(br 166
(ke 1 0 0xed)
(br 162
(ke 5 8 0xba8c509f1a25fdbf27448b262f65b88d354f50d137c0a944ccf19636c2f6618b715d18e658c5354ed)
(ke 4 6 0x6d99626c548f51a21da36cc5)))
(br 166
(ke 1 0 0xed)
(br 193
(ke 3 4 0xdb36c659770cb30ced)
(ke 5 6 0x36c32c7a8db5ec4e427cdb1750db314e10ba9b6768d897331c7bb7e1735ecb735545)))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube2_ : ClosedState 279 (0x10001b00000000000000000000000000000000, 0x401086e002401080200000000000000000000000000) :=
(br 175
(br 100
(br 154
(br 161
(br 171
(br 99
(ke 3 4 0x13a4d84d97a6d8eb)
(br 109
(ke 4 5 0xd53545c85c94ac689d04b8f6594bd)
(ke 5 8 0x316162322ac96d0875d4df0873ac9b0df5c4aca765b438d8b1913ac19b38c9b5d49f)))
(br 144
(br 111
(ke 4 6 0x182b68b6a9a558ad1935b450b1a15a528c5)
(ke 5 10 0x3025d4368855d5912f42a6c09755343025d4c897ab69d615a6a8644bd0b117a5b4f736c5b4ef))
(br 186
(ke 5 8 0xdf1d6142638d71532f4a68ad1ec67c9b09b5b4b70eb2ec2e4db)
(br 183
(ke 5 7 0x3ac8717631c9d17a2a6a685eaca136b69b616d64c354a99b6322509562da3dcb7)
(br 172
(ke 5 7 0x31a1762747b046b1acc8bd19131a31a46ada2f4df8b591a38c9f35a2c4eb)
(br 123
(ke 4 6 0x24cd733ec08a9b1a6d86db162dc634bb)
(ke 5 6 0xdf6343bd9f16d11a644b509f16d29a5b9d618ad79be6ab1a2da4e94d1532f4db)))))))
(br 182
(br 159
(br 166
(ke 4 5 0x11a55cd59ee2c42b5ad1aacf953)
(br 96
(ke 5 7 0x67d9f1f4cb162ac8588d613e564d70ab17632c6b9ee06d3544e9b611a35cbf)
(br 206
(ke 5 7 0x62cf70d52ac2e4db0c50ab38c2acad2c4354bf1b41b565)
(ke 5 9 0x3886d98a2c49713a1be5587b96a6a8bf1b42d4428cf9aac28c58c99532ac31a6f9622fcad))))
(br 163
(ke 5 8 0x674b58eb05893e68cf75ac354db02eadfb5eb5b222ea6459b55c1b64d8ab0eb2dd6f)
(ke 5 7 0xc31aa6d89b16f1c665aae037cc55d553065a422d4759362ad535bd13)))
(br 173
(br 186
(ke 2 2 0x54ca38bd)
(ke 5 11 0x13e6141826d9592f57138c7f07f5e4b29593b4469a5594235592f4eb6745aa7e5f4bd8a9ade2b24854d))
(ke 5 6 0x18d54c6294d0ab336156b98382a6b022d4cb15626d7954d6f))))
(br 166
(br 122
(br 102
(br 84
(ke 4 7 0xfeb784da7e0feb1850d632de63831d795d4ab97b)
(br 94
(br 85
(ke 2 2 0x25e6d969)
(br 77
(ke 5 6 0x9f50c31c54cdb19c5d86b86b93e9795b2a66d97b1fc19c8d)
(ke 5 8 0x4bc8311a1fc4f87b2841424f9760a18f62344387f2ecb7)))
(br 77
(ke 5 8 0x40bd2398950b492a4fc2555727c2545d9532c45d8bf1fc5b4c769c0ab176a18b0b164a8815945857b)
(br 80
(ke 4 5 0x1632ae15455c2a92a07b50c77b822fa5a48d)
(ke 5 8 0x8d0c3ad24fc9f2ec5f86385b077ad25d4850fe5b92a06b2540e64f8c33bcad)))))
(br 99
(br 161
(ke 5 10 0x2ee26cf712a6d8f7634568b10b75d45d4a12ceb48c69a331eb18d692f1655d56f)
(ke 3 6 0x5ccc198d2c65d4b397b))
(br 117
(br 66
(ke 5 11 0xb19ab5b4bc9b10d5adac3862cbf92ab4865ade27ec29572f628e50d75)
(br 93
(ke 4 7 0x584b993e36c2dd5950c595751422ea8991f)
(ke 5 9 0x8d2858116e754bd97517532c23e50d631475a4971610b713ea1b1a28e196b78d6ad231a9f8a1aea5ec7f)))
(br 93
(br 63
(ke 4 6 0x3559b35a5ec4f8c6aca6d975)
(ke 5 8 0x59cc584fdc150cba8a1ac612a16e689670db59c950b296e688a14fc2546d97509559c5097ab497b))
(br 84
(ke 5 10 0x2f2614ea98106d27c6b4c29675d465b3e1b6286b18b3a7e27e26cd707f1674fccb63436cb39755ec5b557)
(ke 4 4 0x7b25e658b18a1ad26d8ab))))))
(br 106
(br 111
(ke 5 5 0xb0936242ad85face589c64f8589364f9652da5584849f2b543)
(br 99
(ke 4 5 0x6896d0ad50c7683d9ae34e5ec9b)
(br 123
(br 93
(ke 4 6 0x16e68a5e5b4b3890a3e09d34543)
(br 102
(ke 4 5 0xdb2c45583f95a2dc5b4bf)
(ke 5 10 0x9f039a7eb6a866b9b64b8c315a2fc5acb704b8fe16125cb732c0592dc9d1695b4ab)))
(ke 5 7 0x10a9f93a574cb09d25459c5b49d2fc0fe4a8c19631369f9c612a2fc12a4f8b687f2ac1fcad38ccd))))
(br 194
(br 118
(ke 5 9 0x27c5e9531d630c638ea0cb67c7590a1d64a826d6f5ed2f)
(ke 5 9 0x2545e58b2de5e895142758f70d8ac6708635674fc37ca5))
(br 118
(ke 5 9 0x1535e4bf95b054da9255430bd59cb685e93f0ee5849f1614bc5dc5852f5a46197f255a5)
(br 102
(br 178
(br 82
(ke 3 3 0xa1b524a921)
(ke 5 9 0x50c38c9550cb68d727c27cbf0316b09433bc951ae5b8719621de5e4b693f0c719f2da718df50c9b))
(br 186
(ke 5 10 0xa91572149f1792a46b4d75b4285732b659c17ab49a909f5b5430a9a8659c95)
(br 182
(ke 0 0 0x0)
(br 82
(ke 3 3 0x70a3e56c4a9de38d43)
(ke 5 8 0x2fe8f85bb165cce105ba86a192f2e65d97f14362cef16109f156a19c61c25ed5b)))))
(br 186
(ke 5 8 0xe28529ab2a63d92ad48b28e12f54302558d17ad4ace35250cb39791671956d)
(br 210
(ke 4 7 0x1c6528718ca2f54318156cb6885)
(br 94
(ke 4 6 0xc712ece90a5ed2f242758979211ee59cbb)
(ke 5 8 0x2421d64a8b7a8647cad92a59cc7077875b1a4a84a9c6574bb0d492a6c485)))))))))
(br 161
(br 142
(br 182
(ke 5 7 0xd51721c6369a52ca304978c13ac1b4609c6484b396a16f1c656d530b50b5485ab06d2e575)
(br 172
(ke 5 7 0xab9a519d0a13accc9d631ce32942d66ab1a17a2b63baea1d637cc5)
(br 178
(br 179
(ke 3 3 0x11b2dc6f8c7)
(br 102
(ke 4 6 0x20c559be2e44a84a9de12a54ce3)
(br 151
(ke 5 9 0x1563f85590e25c4d8d493e0e5936b796e136ba9d60e15bcc7)
(br 186
(ke 4 5 0x3bc2aceb1c612a5a9c63bc0ab6ac953acb7)
(ke 5 6 0xd7254b992a58c2dd6f3ac25455ca511a315993ad9f0ce9b167cd1)))))
(br 186
(ke 5 10 0x17613e6ac708f65b92a1765c81ec9510a5584f9821c25486b4e11da3acb509f09f15b54ceb09b384bd)
(ke 3 3 0x4a9217158d)))))
(br 118
(br 182
(ke 5 11 0x5c4c793f69431c9fb2616ac68e2b0258c1d6e2aaed08c1070b5a27d750b50b510ad68ba8cd2f569)
(ke 5 6 0xb4b5a2d24f8a9837c8766c21ceb55c33413e559d6254ab4bc9554c9b126638952549f142315692ecbd))
(br 182
(br 86
(ke 3 3 0x9f1b47b8ef)
(br 180
(ke 5 6 0x4b90a35a4f86896213635a7596a1763ac344b7234234bd)
(ke 5 7 0x172b88ba3544283acb55d5a10812f42dc8d09f0389520f65a9ae16a2a44b98e2ac6d)))
(br 178
(br 102
(ke 5 7 0xc72dc5a4d52ec639aa35cba8baad24f8ab0cf9ae2dc55cba96936c9b)
(br 94
(br 90
(ke 4 4 0xba8d75a44c875ac24a8d1)
(ke 5 8 0xbb1d631da50c71b4b484d89904b8dab0b1a176c98bb26c4f8a50249d64b96703f9d607d3acbb2dd75))
(br 214
(ke 4 4 0x584eb2d4b486b8eb2358d)
(ke 5 9 0xeb2d25d9576a45b8b19577a4295711755a4344b891a14a14ad49696642ac3acb51b58d))))
(br 102
(ke 5 4 0x9b0ee4d96a4a86b93eb0b42ccb8a2b49f5c40e4284bd6b569)
(ke 5 6 0x54c6ac3acb92a65e8d68cc8b1354c73acb50db3dc18e6b93e5ead213e3dcad))))))
(br 159
(br 122
(br 182
(br 86
(ke 2 1 0x6a8cb)
(br 84
(ke 4 5 0xd2b025846d153614ce885)
(br 90
(ke 3 3 0x1d632c3dc7127cd7)
(br 75
(ke 4 6 0x2d2234d52ec3066a9961626d8d7)
(ke 5 8 0xb711a1aa5d83f85ead22eccd26c1fcb717e2ec6d8d510a668214b73ac9f)))))
(ke 5 6 0xd72f436d672f4b098d09db1ab39761ae3f93e07f56c9b16e66833475ac259cb5))
(br 118
(br 182
(ke 5 8 0x5a4a98b3b0a234584972ce314cb4bc2fc9f069cbf2ec25c55c9d32cd5012e5b996978c50d559cb5)
(ke 5 7 0xce8c532ccb3155d16aea95b15b0bb0bb59d692bac2961))
(br 142
(br 182
(br 106
(ke 5 6 0xb116a498ab0ab62c5a4bb0c28fe25ccb3dc17e4d8c6ad659cdf)
(ke 5 7 0x1625a4d71c67b96ae283acb50b538cc1042b8ac281d63165bad2e28b48df674c5))
(br 179
(br 180
(ke 4 6 0x5da762dd850b762da70c098b7544ecc595b6159d)
(ke 5 7 0x18d30ecfaca1ed595812f20b9595850d52ca1aa5ad9f57438cb5))
(ke 5 7 0x674eb33ac38cfaf216a36275b0617ac0aca19f3ad850c538c5db0a19d67d6516a33a6683acbd69569)))
(br 185
(ke 4 4 0x2ce156c9956b5b1a55cf7)
(br 194
(ke 3 3 0xb58b919f5b459d69)
(ke 5 8 0xea98d1d567462c38dc533a558bb2d67b8c584f8b936c5db4e1ee5a4cb18d1a1234675696956d))))))
(br 151
(ke 2 2 0x2c2b4965)
(br 157
(br 174
(ke 5 6 0xd486199f7651d614b299d34e594c6b5e6645ac5a5a7614d5)
(br 122
(ke 5 7 0x5e5570c35a4bb85e97133561199674cd2faad9675945a585)
(br 142
(br 180
(ke 5 7 0x18d2fad399d33a4a99f0c518a58b3ec28ceace1d65eab638a0bf2158509563561)
(ke 4 6 0x6346a8c519f322b298515b5e458567))
(ke 0 0 0x0))))
(br 122
(br 182
(ke 5 8 0x2ae668b53aac09a52c633633e2fe75b5a59d750ad96a2ea6b4eb0bd33569)
(ke 5 6 0x5d4cd1753ac30c5d5570d55bd611670cd1bf2d57d17d60d6117559dad0bd95b3343ac9767569))
(br 118
(br 186
(br 97
(ke 4 7 0x2d4568971721ac2542548992e628ad94212e21d67)
(ke 5 8 0xb695616d12a559aa23a5acbd8eb2dc7556956c20d6116e183584ad9d61835a56d0ab3149f))
(ke 5 6 0xb68ac9a51130ab7556d3143155d1675a4ae8b7674575a515719b15656d695b4d5))
(br 142
(br 186
(br 117
(ke 4 7 0x16e6b84b9365a8a112ab48bc8d72da56d7f)
(ke 5 9 0xb55b4b7136718c319f33c5ac7b9ae09b2d25a8b69692b459ccd12a7083357b2de55cef1611695b4df))
(br 106
(ke 4 5 0xb496d16d3dcae9a55a4ae97f2f2584df)
(ke 5 9 0x2b60f64b8b9956ad96d2c2618b73ac7084d96137cc50adb4a5b4b5)))
(ke 4 5 0xc196b0b759cbc8b49572f67182eab69725fcdf))))))))))
(br 90
(br 118
(br 101
(br 159
(ke 5 7 0x5f88714559c6f62d3d0b58feb68c54bc5b56d23ab38b6a5e18b5b55327a5b8ab)
(br 154
(ke 2 1 0x5bd13)
(br 156
(br 94
(ke 3 2 0x1674f447c9b)
(ke 5 8 0x8f8c308d986b6a8ab38cc95b5d49e9530b396d6649e87256d1674f443859d3d2a65b47f2052f))
(br 162
(br 184
(ke 3 2 0x5f91b21d67)
(br 64
(ke 5 7 0x5b46b5b125eb391f2da4f5990beace12f5f53d1531c54bd6d1fc66463d1f0f559d75)
(br 44
(br 194
(ke 5 6 0x3894a4bc971bc285134bd67244b747d1f4bc4bd130c8a26a99322a65582dc79097244c3)
(ke 4 3 0x16d5f5670a15d52f16e30cbf))
(br 194
(ke 5 10 0x10e978cf18654c7116e0fe4bca103facec581864bc8b1c46b04da5e6281c4c32a631d1f)
(ke 4 3 0x62cbf25e8f97d21d6d1c567)))))
(ke 4 6 0x22c4bc7f0bd1856249b4bcbd16eb485eaea50967)))))
(br 113
(br 102
(ke 5 8 0x2153d1470b3b329eaea316429754f4b089e97513d26d8f2f24f82ac4fae213e4082ad752a56d)
(br 74
(ke 3 5 0x1a52c631eabaeaa1967)
(br 99
(ke 4 6 0x26d6d3125d5432c659d3d)
(br 103
(br 171
(ke 2 1 0x5098b)
(br 179
(ke 3 2 0x33ea398f5153b)
(ke 5 8 0x2b65acbd93b31616d5149e86d152a28a9ac647a262d2514a111b0a151d750a389f5b579)))
(ke 5 9 0x16e2a628a0b2c2a8a5b85b54527c59d3b08f4d4d544c2dd3d)))))
(br 103
(br 158
(br 157
(ke 5 7 0x17a15a28456aa630d85514ab86b5b1182102569855a45a561)
(br 197
(ke 4 9 0x1fcc396f0d62845f44e56d514c28359ea97957)
(br 151
(ke 5 6 0x17b17b226d7b3617f66ca12ecb38548cd96770420c359672f56b)
(ke 5 8 0xad8a116d2acad96719b5acbd91e13e30c56c8b28547))))
(br 162
(br 137
(br 182
(ke 4 6 0x478811524785dace568c50b195220575)
(ke 5 6 0xc511e568c3152b38b3ad225e1024689f5f4284628498bb59d75))
(br 151
(ke 5 7 0x33618ab5ada5d88b23e2da3d59962c5d48fb0a1162ed730c30568fe438c70933d567)
(ke 5 8 0x45845aae8f95b066d7547c8708b51c8711f30ca98d68be8a9644b8a760a995a9d843986c2856d475b567)))
(br 163
(br 154
(ke 0 0 0x0)
(br 179
(ke 2 1 0x16d30d69)
(ke 5 7 0xc48d55b4152b6ac25acd6ada58467d5b5d42b6478adaeabe80ab5bc8f09f3156d19916d6b46b5755a513)))
(ke 4 7 0x2ceba95731a5f53913954c44d35))))
(br 102
(br 99
(ke 5 6 0xb19671572d22ec4d93e13655ada1362dc559634f543)
(br 93
(ke 3 3 0x4fc7f20450943)
(br 91
(ke 3 4 0x2da26d4717e2c25d53d)
(ke 5 6 0xbe84f916b6a7e3122da4289784d93ebaa7a11ab0ad2ba9755a56d07a9369e91e6189e8478c551cab))))
(br 106
(br 95
(ke 5 10 0x22d6b2b62ce17cbb5b53f27615a0e2c292f2fec599b0c35ad6d13f2dab98b597556c62d5715b47d45)
(br 93
(ke 3 2 0x14526c4d4b9)
(ke 5 8 0x2dc569675152f16d2b45c92f27611e9a90e28a4d44d58b0ccada1369aaf28982b54559cc3)))
(br 99
(ke 5 6 0x2a65584a92627a66d3d16e27d4316d2a62865b54505bac61c53d4bc9b)
(br 97
(br 86
(ke 5 6 0x12a59d451395b4baa5e0d608f58ca12ce9e8b491b59d4516d4e45d4aba7a4d487)
(br 77
(ke 5 7 0x5b46153d12a2f29a8e227a9c88f8750da1e4c28e21645b4791852c69e91e25575)
(ke 5 6 0x62458cc29672f2ba84bd4526a25e4d5791e44a9635d4c5)))
(ke 4 4 0x12e4a84baea50c9515344cb7))))))))
(br 122
(br 107
(br 103
(ke 4 5 0x15b28a5d56d27a59c0f6cf8c356d47)
(br 139
(br 163
(ke 5 7 0x17aad8b697527ab696908f5d4b097a4d81ed6b2dc26cc3)
(br 162
(ke 5 5 0x2c42e858aea13a2fad8a8654cb5aea5b8b397d17d4f499)
(br 158
(br 97
(ke 2 1 0x408b7)
(br 186
(ke 3 4 0xb12eca98beab65acbd)
(ke 5 8 0x594595b109b5b4b5a7e16eb48b2ade2d24fac216e16e16e50ad231e5f56f624594b78c4ad25acb1)))
(ke 4 10 0x10e334b3ada2c42ecb731a2dab49651612da9f97d))))
(ke 5 8 0x4cafa2349c9572c6b6ac25fd7d16d66c5b4ba9675ac2f45c56d56d470991ad6ac26d9b2d69e953)))
(ke 1 0 0x13d))
(br 117
(br 112
(br 154
(ke 3 5 0x63a8e559533146193d)
(br 158
(ke 4 5 0x58c50c9b35a615890c330aba94218e26cbd)
(ke 5 7 0xb6aea2da978a28a1a8a4fc54d752acd114730c2dc5b4b13151d)))
(br 158
(ke 5 7 0x35c5947d254b716927eb2aca5b96135c35d7518631cbd)
(ke 5 11 0x50cd72862fc345751434bc9d8b685a4d75d5472f45b4c51868e935)))
(br 123
(br 106
(br 142
(ke 5 12 0x1610b71265b8ab1c524d8b04db362ad4723e196ab82e2d29c54fcba9575ac5e46baa616e97ada2c29d945)
(br 162
(br 182
(br 199
(ke 5 6 0x55c55b16a996709b51c62c658ab16326d1f0d7a7e59d6b)
(br 163
(ke 3 2 0x16766c6956b)
(br 154
(ke 4 5 0x16b4fc2758b3ce5d96b33662d43)
(br 181
(ke 4 5 0xba8b2ccace684cc9a2286b8985)
(br 73
(ke 5 5 0xa98baac616e2ea5da8673601366366d3b1628662dc5)
(ke 5 7 0x116b88cc971164e28468ad344344b8ac63448d15a0b758c5d1b9275a1))))))
(ke 5 6 0x18b344468c693a30a2dcad47c1f44e8c698d5c4ba96e56a8618d2746b49db1e5ad8506191624d752b567))
(br 161
(ke 5 6 0x3e9363e8faa9b1a2f45bcc098d2b41aea985b95a26d6d03eb1a08735c5dada2b48d)
(ke 5 8 0x1532f235d3f2a6186b58cb35d575b4c283269f8a9aae33d6d62c5b57f))))
(br 112
(br 142
(br 157
(ke 3 3 0xc496713d33c55d61)
(ke 5 7 0x16b2d25096e5d4ad1ae8f95719127aa997b5d456986b684d96b35c5d56117559d470b5ada2ad3f))
(br 154
(ke 5 8 0x55cad1af5d430d6d09fada2d6ba9ae16d51c9faf20d75b44fc7135d792ea2b42f2ba97a2dd43)
(br 158
(br 107
(ke 3 3 0x50c9f5acc589b)
(br 99
(ke 3 2 0x17558c5d543)
(br 103
(ke 4 5 0x312c4b0a336ba9421f42b567)
(ke 5 7 0xba8f626c2b4b70b28e25f4b494759cad17d1852b45f575284c30ba9422dcbd))))
(ke 0 0 0x0))))
(br 104
(ke 0 0 0x0)
(br 107
(ke 5 8 0x4da8e1369e8b6a6a08d4f4cd16b22c4749b51ca98a3a7e50c5acab93f0ba996a99434d4bd)
(ke 3 3 0xb4a764a93f)))))
(br 112
(br 154
(br 158
(ke 5 8 0xab98618638c67aca2b633c6383898619e35c61aaec894219718ec7a86ba8ab8cf0c35b4ad)
(br 137
(ke 3 3 0x2a65b4cf15317556cc3)
(br 88
(br 190
(ke 1 0 0x147)
(br 198
(ke 4 6 0x3e93f67d4326cd714331c618cf)
(ke 5 11 0x1532b6ba97a09721c25ab62a6358249364f83e867d7935ce315609b35cb715b31c51cc315b33d6d)))
(ke 4 8 0xc8a8616d56ccd9aea39530a9adaa18cf21d75))))
(br 142
(br 107
(br 158
(ke 3 4 0x1b128626d8f5d469589)
(ke 5 8 0x55cb48bab0616d5bc21d7550c332baa8a199515670b12d66a85bb8ab69a528a5953f))
(br 113
(ke 5 8 0xb72c64ecb48be97551c2c4668c6ace9f834458d430d14fcb15b459c4aa8a2ca5d46b4cf16e31d3d)
(br 103
(ke 5 7 0x1522da2ea9e8da244ad09e8d6b22a29422de58cb151cba92f175514d1)
(br 97
(br 158
(ke 4 6 0x312a9b4abdaea50850b820e258456b160875a567)
(ke 5 6 0xb3ad259cd2adaccad25ed7551c585530beace5d545))
(ke 5 8 0x5d49e85f425d8f4f49b13d4bd6d28a594ba98f0baad6b18499363120ba2dc9b4f543)))))
(br 158
(br 107
(br 91
(ke 4 5 0x2f42549b4e4b0b162fa2f56b)
(br 46
(ke 4 4 0x5f45bd852c2c498516254d75)
(br 61
(ke 4 6 0x10263cb2902ad84fcbd5ac6249fb0a16f56d7d)
(ke 5 8 0x28e6256d28e2ce6157d1171c65958f56c6244097d62c31eb2840a2e1bc678c322c30cc28ba9856256b))))
(br 103
(br 179
(ke 4 3 0x50ab6438ba95a1854ed8f)
(ke 5 7 0x549ad1f4244614ba95b2a4bda8e2c69d8b495362cab9c6478549c1175614614b49896b4a1))
(br 97
(br 179
(ke 4 4 0x1c55b28e1ac871750875a4a1)
(br 86
(ke 4 4 0x17523c1ac8135a3a8e09855f4a1)
(ke 5 7 0x6b17d27216eba8c49751c4a105e9424a83682c97a35a4e4cdb4656cbdaea25e4ed852848f)))
(br 91
(ke 4 6 0x31297af625c9b1565ac50ce3)
(br 85
(ke 3 4 0xa198eb297523c568bd)
(ke 5 9 0x102b29752f624c9b0a156cb599f0509369780bd5d58f26c5156b50c2d6ba92f58cc7))))))
(br 98
(ke 4 6 0xb39392c57d2ea2b44bc2d2685ad5d56d)
(ke 5 7 0xc71ae4e8c789d1991a2ba92f38d8f35c4e838d911b468962b68618618914bcad)))))
(br 106
(br 102
(ke 1 0 0x169)
(br 88
(br 182
(ke 5 7 0xb18498b74fc58c6ba8e1a25b8711f436a8a0ab9aec79791794fd3518f2f20ee1b54506d4749b)
(ke 4 5 0xca5d4c6a8a1a2735651794d47d))
(ke 5 10 0x514b6823466daf3323447d64cb588f09f55d8b16b1226b9675b41f456c8f18f59cad51513)))
(br 142
(br 102
(ke 2 1 0x33d3d)
(br 91
(ke 5 7 0x276ba94750c9daca6c4baa86a29a2588b29451673049516309b5d53d)
(ke 4 6 0x4f8d75b49e99e3886891a26cb1)))
(ke 5 8 0x55ccf2c535152668cb13e31c5d4609ae199163304aba762c65d4aba8e67826c952dd3d))))))))
(br 159
(br 118
(br 106
(ke 5 7 0x17921c5a5d3056ad2b398b5a53b59c665791164e9b6b18b3ad6b68b6ab6d383c8669725a4cb)
(br 101
(ke 5 9 0x2b44e89f3d44f4a518559c27ac294213d66d350c2a7a5ccb68cc9b959d450f514251569)
(br 109
(ke 5 8 0x14d4f4b69d66345b5454bc2dc4fad22c209f5753d1b959c27d6966c6944f4a516931589)
(br 102
(ke 4 5 0x955a4c514a1164f83f97609f314ab)
(ke 5 8 0x8e862ad22846295a294932ba4995b0934f4b0849ada468c19392ac69d89)))))
(br 109
(br 122
(br 158
(ke 4 5 0x42ada2b65e8b4b064293509d2f459ca91ac28481)
(ke 5 7 0xd6ace4d49d2ca2a4509690912ecc1acea6812cb159c162b3acad58588d509d2dcb91ad5a56d))
(ke 4 5 0x2ca62c254a15749d9673544f5350515695b4c5))
(br 117
(ke 3 4 0x18a5ccd70b29965e8d1)
(br 119
(ke 2 1 0x334bd)
(br 123
(br 106
(br 185
(ke 3 3 0xb5b162ac5ad67)
(br 176
(ke 3 3 0x5b44b98962d4d)
(br 179
(ke 5 9 0x1832765ac28ab58b4a9a122a296d1695748b05f2ed8b15915d5a42356b4ec93)
(ke 5 10 0xb18d72d608d5649a8b589f1646b8b924cd991611a668b48c483c99a2c95609b58c2449f2dd8b))))
(ke 1 0 0xd7))
(br 111
(br 85
(ke 3 2 0x5b579644d5)
(br 82
(ke 3 5 0x184b3a76469aa4993d)
(br 139
(ke 4 6 0x2b53d15b234458ad9aa2845b4cd)
(ke 5 9 0x1ab6458b5b48b24c5a45b54556c322514b694d2c56916d234ae96524d67))))
(br 102
(ke 3 2 0x9f5349b5b4d5)
(br 101
(ke 2 1 0x2dc9d)
(br 93
(ke 5 8 0x16b59c23567514a681a2c8aceb68b3aca4984e93b27cd5)
(ke 5 7 0x27d456456d11ab6ace6a8b1024d6d354d111b1365b8a9))))))))))
(br 157
(br 158
(br 109
(ke 5 9 0x618284eb2f57d14230c2a5451635942fa50aae17ab48b485489d2f5893d458cc1)
(br 111
(ke 5 7 0x17d234a926a588a91da6197d2baa29850a92ba6195a23a2ae6194a1ea594cd)
(ke 5 9 0x7a84897a2ae5a41ad7b334102568a295214a4d4c11692c221460ad2585a52ba66866aae768eb)))
(br 176
(ke 4 8 0xd52fa59430d7d1b633cf517d3145951d11d35557)
(br 173
(br 162
(ke 5 8 0x17d5f4c537c6783149d36c274d51690629bebe95a1a28e85a5990619bebe86f999614ed)
(ke 5 7 0x678bd2eecfb322f43551d34a23ac2ad217a5a466aca0c53b581))
(br 191
(ke 5 12 0x17d5f4db6ac6fa8a61cbd836c7a8ed515690569da3541fcf52d2c685ed4561437d6559c3b557)
(br 188
(ke 5 5 0xb496523a4d430a595671a515a7bad21a75a4ed3555d)
(br 174
(ke 5 9 0xa137c5698633c668b297a2d25ac24cdf354354db0d3b0a1b637d451a7354ed)
(br 162
(br 109
(ke 3 3 0x30a5f4628ed)
(br 106
(ke 5 6 0x5ac5b9ea4e91a31eb4b32089664ed049b326f86451d0b72b45a4ac91a63491)
(ke 5 8 0x498cf2b4b59b12720fe11a499be19e549da0b29266f89c9da62830cf519d314d1)))
(ke 0 0 0x0))))))))
(br 158
(br 151
(br 102
(ke 4 5 0x5ec5098b18b694baaf6b182ec4d92ab48ef)
(br 109
(br 96
(ke 1 0 0x65)
(br 122
(ke 5 7 0x1fc4b891254b10a11626385f4b12741942c6be93a09b31ca11225e858cc59671942ea534bd284a9)
(ke 4 6 0x5481ac851945d4a13ac08562ceb5a4bd)))
(ke 5 8 0xa13acbd0cf3d4152bd9691692de65859ccb0cf5ed750ad0852d6b196b2f62dec597667a8a31ced)))
(br 139
(br 107
(ke 3 4 0x991be36c618bd)
(br 118
(ke 4 6 0x15b08d5ecab9893d4645753346d85084faae1accb)
(ke 5 10 0x2ca668ad8589863125d42857b306ab85ead259cb118b5942a45ec9d30cdb08d334f5)))
(ke 5 8 0x568a930ced18917a6247f316619890b11fca13d43d4c5aca6d84784f9da668d7)))
(br 156
(br 151
(br 98
(ke 4 3 0x758db5d4a29ea28a33ced)
(ke 5 7 0x2957516d34ac59632a54512a76825cd11673b46893a29a548b90fe3097f172509b633cf5))
(br 141
(ke 5 7 0x30c4996d1a233c5fcdb314152628b69b62ca5e8274c3344f5)
(br 143
(br 118
(ke 5 8 0x36ca28c51a41e43146527c2fa4f9720cb27455ca930c2a45b5450a955ccf055ada3048d)
(ke 4 6 0xbe96d11a6285093eb08c530cb29b633cf5))
(ke 2 1 0x5b4db))))
(br 162
(br 118
(br 143
(br 99
(ke 3 2 0x644b3ac65cd7d)
(ke 5 10 0x1aa2a427b321945ccad9aa2a5a729a19ebaada061b2254aae18a186548cb3ac354c28eb15231497))
(ke 5 9 0x5dc2b465056aeab6856832cad18a328568a92c65694d1aac58a696b59c2d2ba98ab6a5e17f44d57))
(br 122
(br 106
(br 180
(ke 4 5 0x59cc7ace568dcbb6b3ada2dd1b)
(br 70
(ke 5 7 0x8db322442451f1995ccab95b08d9262e2345a115b4d425c8d96e5ad6d)
(ke 5 5 0x23e59d8d2dac8922ad8be2b46a4d7644c517d6d0911ab1ab6456d59c79)))
(br 103
(ke 0 0 0x0)
(br 109
(ke 5 11 0x30c5892f5ccad8b9b562fa5c85d95b5fc9d0be99d27567058858972428ba98ab684a96d1a22a54d)
(br 91
(ke 1 0 0xeb)
(br 97
(ke 5 9 0xd153446cdf2b64b8eb14d344264a92342b65b4df04696d1c4d111f35c9d08f126234ad)
(ke 4 4 0x204cf96b37e56d6d15b59cdf))))))
(br 86
(ke 5 7 0xad861a2e186499a15a43156d048916468b4ab66a82dd1f11a7b8ef)
(br 106
(br 182
(ke 5 7 0xc89268d8ab2b613e32cc595630c16eb19268f96b3dc2ce162ad9be2dd69)
(ke 5 6 0xcfb225a42959962c618ae861ace244ab16eb99573dc5a55b))
(br 92
(ke 0 0 0x0)
(br 82
(ke 5 5 0x2fa7587797525e778bea3e8e9a20c308d56c30d7f314df)
(br 98
(br 119
(ke 0 0 0x0)
(br 109
(ke 5 5 0x55c693562fabf93a2ca2ae3489f5742d25882c4df5d56d)
(ke 5 8 0x5b4c586d13a498589755b411abe89d2daad98609d5f51f11a264c3156758cf)))
(ke 3 3 0x2348f93a758df))))))))
(br 171
(ke 2 1 0x32dbf)
(br 151
(br 118
(ke 5 7 0x614b7b0ab6ac6758b7850b0ac6832cbd0eb6157516f31c584509792cebd86949509535569)
(ke 5 9 0x284cb2d22dcbd14a758ba99a0d59526d8bd98e3443ad6319a7a8d5))
(ke 0 0 0x0))))))))))
(br 180
(br 95
(br 162
(br 98
(br 72
(br 109
(ke 1 0 0x11d)
(ke 5 9 0x13b37c4ecad0694ccb393b234f313e1be5884f87a95b24c5ecb39e612f2ee49ada6a89d99e1de3ccb7))
(br 182
(ke 5 6 0x798db59d9d28d3f3cc1e4db2eac78769630ad12e5ccd54bc4cd77)
(br 106
(ke 1 0 0x167)
(br 86
(ke 3 2 0x778b14ecdf)
(br 186
(ke 3 3 0xd28f92f3b456cb1)
(ke 5 6 0x17d0778da589e63b42c51d11d36c8504a8589a20cf234a16659d11d0ba362468618cf1be38858973674a7))))))
(br 118
(br 86
(br 91
(ke 1 0 0x79)
(br 182
(ke 5 10 0xfe186b3832d671de5da5e56ccf1be2b637c8d204c295d)
(ke 5 7 0x56c2d665a7e4cc9786586f9862764985d93b33d671672b69d96b37cd6ac62766f95b13b5757b15d3548d)))
(ke 5 6 0x4d8f233cb72d4468c28b90592dcb511ab69aa0cb2d4a1))
(br 106
(br 91
(ke 3 4 0x16b4cc59d3b3dc3dd6d)
(br 182
(ke 5 10 0x2c66fd9119e37d5b15b11a2b6df9e6c7846c99b1eb38df9674bc59c59d2f5dc13f25e4d8da59cdb)
(ke 3 2 0x2ce4ec2355b)))
(br 122
(br 86
(ke 3 3 0x5b48d30c678b7)
(br 70
(ke 5 10 0x519e67788b94d5b45ecb68ada2e6f8d711f276678b714219e5c8b5)
(ke 4 4 0xb9162254b12dc2dcb517708a2e94d2c56d)))
(ke 0 0 0x0)))))
(br 158
(br 91
(ke 5 8 0x7a84a97a0bd36c851651ea668b596a19e0f27692a2d4cd1b617a75a5e0f512a6d84a99a2d53b)
(br 189
(ke 5 8 0x428bd5d44a9da09b5d47799a19a2f4b2ab60db2c42346199a2f4f50bd07692a668f54ec3b4b5)
(br 119
(ke 4 4 0xcd4fc5ad2f215613345c99a7a8618b137d3b)
(br 182
(br 151
(ke 3 3 0xed5d4668b5)
(ke 5 10 0xc4996cd9da36d8b17a2ea6698635cc49eaada2e15b3d51b1575bc46cadace236b182e4589ea3353f))
(ke 5 11 0x36c664f556c56cbd19a17aad9ea2545a9da8b8ad8df46cb786da7e4bc3353b)))))
(br 159
(br 182
(br 151
(ke 4 6 0x18a6545aac2354629da1a23554d)
(br 139
(ke 5 7 0x16e76858835dad1a2469ea35a669dad6b1e644335831b60b53067696e56cd5)
(br 121
(br 193
(ke 5 6 0x768b51ea1665e4b39aa2444f8935746248d1a756cc5)
(ke 5 5 0x2b26aa9ac79aaa6ae6b09dac4866a9ab18bc826cd53355b16715b58da7))
(br 109
(br 193
(ke 3 3 0x3d58924d673143d4b7)
(ke 5 9 0x1ea1366a8b387aab658da715b1da4742c4b762d8f091624b184bae6628474c50b73d42dcb1973355b3))
(ke 4 6 0x3dcd5312ae86aa9a314354f5)))))
(br 119
(br 178
(ke 3 4 0x628f317aad8b7)
(br 122
(ke 1 0 0xf3)
(ke 5 12 0x18a19aca866ab632a276ad97959cab91d35a60c32c9d9e62dc4756b312ae9da1676cc1dab08d12554d)))
(br 166
(ke 4 4 0x1166aac24a8ed1aa3d4b7)
(br 174
(br 98
(br 106
(ke 4 5 0x7988b56cc4a76276b382ce49a766f8b7)
(br 118
(ke 5 8 0x4ec578693348d197214458d262466866b4a1b66f9420b0b4a4689f32469479)
(ke 4 5 0x12627cd765cad9792ce6d8df)))
(ke 5 5 0x5b8ed13b2dcad967624d507596e16e6a92a5ccc18d53b597))
(br 91
(ke 3 2 0x16747459ced)
(br 98
(br 178
(ke 3 4 0x1a54ecbd19a6255b)
(ke 5 8 0x4ec5c44a9b6705891896145c4b9b4a798214db2f55b16b1a51e6adab21b615b6246d9e64bd67))
(ke 1 0 0xdb)))))))
(br 166
(br 153
(br 118
(ke 4 5 0x1a52f56109797a6690ab68d5)
(br 122
(ke 5 9 0x5ccc48ab126688d50d1324488ad17d2c43548b8c32f56d)
(ke 5 6 0x1e63bc3cc16e599de4a8978f3214335612e6bd8bb98f2dc79b5a192688235772f45dcb75b4d5)))
(br 106
(ke 4 6 0x19a3b4b397b1b4688bd1b6b68b7)
(ke 5 7 0x5d4bd12a2ea2845e8953b417aba85b92a2eac59872f6b99833bc27c4aaf67785585dada4689b3cccd)))
(br 142
(br 176
(ke 5 13 0xb3aba354c29222344a8ae8d50db254c104d9aa5c8cd17a2d5890950488c9574c50c9614ef)
(br 179
(ke 5 8 0x37eea95b6747555d3142ae778bcb66ca8d395b312c28b7)
(br 196
(ke 3 4 0x2845c8629aa3ac314ef)
(ke 5 6 0x2159517f31e2e26698a18517a628c899d1aac7b4a19f6945eafe19aab98a355c1))))
(br 122
(ke 5 7 0x6758970425cef59d570bd584b28668c48ef2f46248d1892f4c515a167624ef5f55b)
(br 174
(br 106
(ke 5 7 0x2b636c694b70b719d63d7b34ec79591da177584df31418ac79a516ebc8564648b75ed67)
(ke 5 8 0xef2f61a523466d7b08d0a12b42b47930cd29672f2ec8b3b3abb83248d584c50b3af658460cbd95b69495))
(ke 0 0 0x0))))))))
(br 142
(br 163
(br 186
(br 119
(ke 4 4 0x5584295e2ce6f82f55b12a3d95b59ccd)
(br 112
(ke 5 6 0x59c952cc6b84ab3a31e5ed792f45ed991672d4428429d5205990852f56d)
(ke 5 7 0x15e1ae758db6fc36d670eb2f417c204e319117917cbd26d6d0b99d60fa1ae408bd5b416a7191b59cb7)))
(br 202
(br 173
(ke 4 5 0xbd92a12a77baa5747556d)
(br 179
(ke 4 7 0x33a3145baf638415e8d9832f6cb84a9de37236d6d)
(ke 5 8 0xeb65c7097b2f21026b4aeada2423bc4a8cd10a28c950812d4e1077a4236c6cc7792a62836c855b561)))
(br 106
(ke 5 7 0x6742149b15a6f86d9c6b685b4df12e628ae89516d3dcb7)
(br 98
(br 210
(ke 5 9 0xb697323490b3a2acb68e11b637d1f2f20db3ad7321448424c678ef1b65e83bc24ceb08536cbd6755b)
(ke 5 9 0x6cd73584bd84b8df59c2155b67432e60d6118156d5d1730d628ceb0a33846d97a0bd3ac552bab68b5))
(ke 3 2 0x1f45e8e35b4c1)))))
(br 159
(br 179
(ke 4 7 0x774c28953bc6d86f8519b6628708db4bc534b7)
(br 98
(ke 5 6 0xa996d306b694616d54d590eb4bc284ae96d2e66d828d3b0de518971766d836ce127d5b)
(br 119
(ke 3 3 0xcaab642965)
(br 112
(ke 5 5 0xad2b56d6543342f55b59428c32cbd15ac28e09850a356c95)
(ke 5 6 0x54c5b8e304295aca8e2b0a7b9ee5b85b9c626c25cdb3556d)))))
(br 157
(br 176
(ke 5 7 0xc515d3bc0cd3bc9565460dbd59d5d17a628d55ec59c1deb382149763db31535ed85)
(br 173
(ke 5 6 0x18f02ecc566c254973bc314ae98a2f430c95614b282bd8f694e1)
(ke 5 8 0xa331428d57185574c32ba3bcc699d2545a8629aa0ef55d95)))
(ke 4 6 0x3662f46b4bd2156d2ca2dad28d5))))
(br 122
(br 166
(br 161
(br 94
(ke 5 8 0x4a85089513e7792a4d99a2bc4b97535c2ac518af3445dc61d753ac13f28c5bcc754c54c9b2ea594db)
(br 104
(ke 5 7 0x9315e28c5e45b92abd975167162c68f60932156d0a316d25c8d)
(br 182
(ke 2 1 0x368ad)
(br 54
(ke 4 6 0xcd1ec354af09f0f66386395615e6b8db)
(br 74
(br 50
(ke 4 4 0xab19a3f99a4faee2acef1673dcbb)
(ke 5 9 0x668ea89f99ac097516b2e6c68cfaf659c3dc6385d9b61362ecef1ec3daf6594f31b62ac4f975335af))
(ke 0 0 0x0))))))
(br 119
(ke 5 6 0xa992a5eccd0f33acbd335470cd54c2c4a9a7eb68af5ec6598b23654d67)
(ke 5 9 0x1672e64682ecb315e2dc8504990a589a215a2346d06b91a5eada16f5840cd234bd5b49b)))
(br 182
(br 163
(ke 5 9 0x2b66b8eb6748d15a5e830cd50d52ac6b4ef27c468ab3345d4d70cd36c6d0ab0932bc2145fc8d25cd1)
(br 159
(ke 5 9 0x6a9e6c88f716e6b41aa2c4f35643544f8b136c3bc2c232ca316eb98ad54c21425cbf9aa2b583)
(br 169
(ke 5 7 0x354baade50cb50d52c45e86a91a1431b45e95a16f50cb98ad1433bc85)
(ke 4 7 0xd12ec7587795645c2ad9b1593cc214db))))
(br 178
(br 161
(br 102
(ke 5 6 0x254ef5d5c52e2136cc9ad11a2e85ccf36b4953325c4d5)
(ke 5 6 0x1b6ce977326e6aea5e8bab5a1aa39a389750d52358d))
(ke 4 5 0xcb85e8ef56d3f0cd3bccbaae4fd31))
(br 194
(ke 2 1 0xef56d7d)
(br 198
(ke 5 9 0xab861c639dea98ceaee59d4307113ecb854c77a86ab8d78ef4cd75)
(br 202
(ke 5 5 0xa1ae25c485334569a551c768ad25451c2346fd475c57d)
(br 190
(br 171
(ke 2 2 0x3363bd3b)
(br 163
(br 75
(ke 3 4 0x2f46b84698636cc5)
(ke 5 7 0x17103f9de5e8b88bd0ab344b50baa620feb3af62f6758558b70cd3bc5e96b5845857918f56da51675ecaf))
(ke 1 0 0x15b)))
(br 161
(br 119
(ke 5 5 0x6743dd770bd2eed68ed1425e9710b754c28ebd9536b4cd)
(ke 5 6 0x1ad33213e2b47b97a334bb93e28e2ee4f9da28e2ee62c9f2f5af0bd3322acbd3365ac5dd9927d9f))
(br 163
(ke 5 8 0xb89da2f41b49f12e5c4ed17a62819a4a82497ad69716942f4768b3b5abd82844a842ae23365edad334ef)
(ke 2 2 0x334ad967))))))))))
(br 118
(br 166
(br 106
(ke 4 6 0x17b584b396eb798e27c5da864a96d)
(br 202
(ke 5 9 0x18350c2e8cd7c56d16d59cce90a33aac84f99a5d4a9a86286b0861ace4a95d)
(br 210
(ke 5 9 0x25e0bbaf63d8cd9b568d773164f86757b2e697a860e147d7f15d58495)
(ke 5 7 0x1f456b6a2f64a99b59cbd97aa182554362ce682f45690abc8205f15b5d5))))
(br 182
(br 161
(ke 5 8 0x35a2d4655c534a408314852f46a854cdf25ecd8daaee2f5f132217a2a62f5a16b575)
(br 186
(br 153
(ke 4 4 0x1af4bd993acbd51c3bcd7b1614651d67)
(br 204
(ke 5 10 0xb30df3359b1662c9671c608a568758593147c47d0b99af21481)
(ke 4 5 0x856e4bdb3a5e8bdacef8977164cd8ab645d5)))
(br 163
(br 202
(ke 4 5 0xb090a6ecd38ae9aa35a5759d)
(br 210
(ke 4 6 0x5841592f4c52142c87d11acc95d354354c1)
(ke 5 6 0x2ac1649b15a0f2355132acbd11a1e59d3145745a84284f8ab15926d5d355b5)))
(br 159
(ke 5 5 0x35ac1953085085675590cd0c5196ac9aa2b262c32c2dd8b54d2f)
(ke 5 8 0x35e38ac78ef0fa196b3813e5aa5e28cc50c29821854bc2145ba26226e19934bc4084d97a5a8cd71531)))))
(br 186
(br 161
(br 214
(br 83
(ke 4 6 0x5dc9551cbb93e16a9795312f1d437cc5)
(br 94
(ke 4 5 0xa38e13bc75aee54c2557b31c61ca99d62ed2f)
(ke 5 9 0x28edc89f33a635af33e3367796705dd7b66cc6a5e15e3bcd799f51c7b)))
(br 234
(br 94
(ke 4 5 0xbb93ed78255533bc3acbda5e0af3acc5)
(ke 5 7 0x2b2978bd99b322a3a8e6295e322978d7b362f670ccd9debb862c7793e18a6faae05d9de4bc95095314a7))
(ke 5 8 0x62c578ab8a737db50df1476bd9d0df35ee68629de64cdf92f336bd8bbb4618ea98df8ef5c4bd)))
(br 163
(br 188
(ke 5 7 0x18a1ad3acbd1de1ad2f57b2141a89f2147d15a1c25083e98acc8315972f66cdd5)
(br 179
(ke 4 5 0xb71c23bc2545b92a28d995ec3bcbd)
(br 173
(ke 4 5 0x674754c3336cc98a5ec30cef)
(ke 5 8 0xb08853b23adad2f5613146b4b98ef1ad65daf0caae6ce863ca9ac2c88b08b998a674d79713325ed7f))))
(ke 3 4 0x18b3157b2ce2ce7795b)))
(br 157
(br 106
(ke 1 0 0x17b)
(ke 5 7 0x4ab0a7784a8c18c1ab64284aac2d28255610cdb0ab3af611a6744a8c19be33d5b2c22cebd946564c5))
(br 159
(ke 5 8 0x5846744a96165c2b4cb8ef18354d852624a98518212ace8cdac2d28c18cb8ad2ce518ceab2628d5)
(ke 5 8 0x47c4a8cd0951865ed6731412abd9aa32a3aa59cc556c146214c55e4694c196758547))))))
(br 174
(br 106
(br 157
(ke 3 3 0x7995e37c315a5)
(br 166
(ke 2 1 0x2dd7b)
(br 169
(ke 5 8 0x718db27c5b8ab5b41567bb160ab335791aeb68c54fc5e57b)
(br 171
(ke 3 2 0xdb5b45b547)
(br 163
(br 91
(ke 2 1 0x7b96d)
(br 98
(ke 4 6 0x17b1722c24d8ad93e2b22e56d1672b4df)
(ke 5 8 0x2f259c66c718bf95636c214cd0fa4d8ad0b32357b038c9f3342e4db56d6d)))
(ke 4 6 0x1ee3dcc5b1e26cf316ec18c19b6b68c5))))))
(ke 3 2 0xca92a51da5))
(br 94
(br 119
(ke 5 8 0xbb89f2f65d89b4bca39652ce4a84a85dd7b31610abca865b575)
(ke 5 6 0x1ed4310e27c468b294e2049509526c5d4a1175214e1))
(br 106
(br 161
(br 111
(ke 5 6 0x27ca38d11262ac382328b69a2588635210651563697506d5b4ad)
(br 87
(ke 4 5 0x166468589367983086d2b424cd1)
(br 93
(ke 4 4 0x468f7136c393f0fed792a7196d)
(ke 5 8 0xb792a38c6d8b798e2ac950950b35ec719366689f9871ee12a5d4ad18e4f897))))
(ke 5 6 0x579a25889706d2b42ecb313e16657af6468b09671c616223442ada5b85ec46a422549b))
(br 178
(ke 5 7 0x1790b99c28f8ef1b6d78ab0ef25e798dabaa12a5dc2f6ceb5e12a5cca76b543)
(br 186
(br 214
(ke 4 4 0x5b4b38b690a16d2157928442842af25b543)
(ke 5 8 0x50ace5e40f6a195a18b6f4194ad66cd19a70650ef08527cad34ecabe2b6859d2f18b3bc95))
(br 202
(br 66
(br 74
(ke 3 4 0x1b6708b70b71767789f)
(br 214
(ke 4 7 0x2e6bd9436d4bc856b3a5b40d521)
(ke 5 8 0x28654c9b13e2cc5eca194206f9360ab26ce31de3290231e33c26cdf1e63bcad0bcbca07b50d9d0df5b459)))
(br 189
(ke 3 4 0x1eca99de5bd43)
(ke 5 8 0xa393f584e10bb3167785385b8e15bc77b863d83d8ab17679829d6154c35a718db27d43)))
(br 161
(ke 5 9 0x28e4f8b5a5ebb96ebd85bb162ee4f9de35c6d85b85ecb714e3d8db17b27cf70779775ecf3)
(ke 5 8 0x51ce105594e978b71731de59a5e1de5ed2118b4fc10a599811aed6ac20b31b62d65b8c33851f))))))))))))
(br 166
(br 154
(br 159
(ke 4 6 0xcfadaa98e133615ad68659aac0979)
(br 161
(ke 5 6 0x5bc77b025ed211a73cc55b0e5ed590caaa66d8bd83ad5338575)
(br 169
(ke 3 4 0x9093ac68c70ab3ad6f)
(br 153
(br 188
(ke 3 2 0x5fb3ead96f)
(br 172
(ke 4 9 0x17731e2dc61b167585b9aa38c6b97b18e1865dce1)
(ke 5 7 0x5ac659c238cab186d78618e30adb52709421ab5b4d4b161813d4d7)))
(ke 5 6 0xab96d56cd50ad1aa71855cd51b6b7a2e30648466c6aaea1b61ae759795bd47)))))
(br 106
(br 161
(br 182
(ke 4 4 0x6d13a4b89d3dcacbaa5d4d1)
(ke 5 9 0x972543b97612e598b715e0db0e64a89931c25431cbd8bd95e798d709718e6d8e31ec2bc5d81dcbb25465))
(br 91
(ke 5 8 0x17e4e8bf97e5749d1c6d281f4b69a22cc6392e16b11f60cf72544bc4bc9d2a651d7b)
(ke 5 8 0x5886d1963dc579a204b164bf1ae4e83449d2b413a5f8bd96625c51cb695e01fcf34bd7b2ec8d)))
(br 122
(br 119
(br 161
(ke 5 10 0xf351c438f32cccd12e2de5b8b798e1e61ecbb9762f65d4ab1591655d4eb)
(ke 5 8 0x1653cc5ed472ae56ca991b0cb31a97843865a5e51d33))
(br 161
(br 109
(ke 5 6 0x15347ca99ee9f8a9ade12e28d2f0c75ec344146c699525565)
(ke 5 8 0x18e3442bd170a354d1b35c3457b1561a25d8594b12ee1e651dad2a6564eb))
(br 182
(br 70
(ke 4 4 0x15b1a73acbd87597b2149793f345d5)
(br 186
(ke 2 1 0x18b51cd7)
(ke 5 7 0x1570b160499946c58db12f4ccc3897ac655c970bd0da2f66044ccab90e66826651887605d51a1214a9)))
(ke 5 10 0x46c9985bcc351c32c58c5b106142638a30fe0bd5bc5397e6d9521d52a4d14bc3ac8d))))
(br 142
(br 112
(br 178
(ke 5 9 0xab07b29c6192a12a5b84a9566683ac9525c5780ab6a4954fca3)
(br 194
(ke 4 4 0x34a6d8b71564a8ba85592a5ed2f)
(br 202
(ke 5 10 0xae95a5b42dd834fceb0fe3d83d9460a34fca714755c4292a0704cd604951942b575)
(ke 3 4 0x16f6a5430855b575))))
(br 161
(br 178
(ke 4 6 0x33e6c53f5bccf97b2ea77836d9f2ea75979)
(ke 5 9 0x4a8334bd96e2ac956545ed753bc6d8ba85bcdb2ea4a9d628e2ac718c697917b5d4ef17b36ca5))
(ke 5 9 0xa395b2f624219abda5e778db0778b751ceb0ef694214778429d65956d0cf1de4fce3)))
(br 102
(br 186
(br 112
(ke 4 7 0xfe8855e4ef25e2ded68c3254214bc95a286da96d)
(ke 5 7 0x6b5533dc5ea8612a38d7b0a35b412a768f705899e54ce32a42f6595430a95b4ef))
(br 82
(br 178
(ke 3 3 0x38cbd38477921)
(br 218
(ke 4 7 0x20c5997a0f24a8a93842a4e313323655cef)
(br 119
(ke 4 6 0x1431436743d95230c30d53242ca8ad)
(ke 5 8 0x33d7b38c23e6da5e28c66c6a5536549507b2f6979955bcabb3a2b4e1))))
(br 202
(br 182
(ke 4 6 0x778e1214810ef484568a9)
(br 74
(br 161
(ke 5 7 0x8d0ca2a6234a72f65bc3cd9f3bc2de7998f1bc5bc7f0a34fc7b)
(ke 5 8 0x1fd335bc8f85847b4fce113328e779530a359451d7b))
(ke 5 9 0x38c6d8ef1c22aebc9422ca5f8a18ef2cc574574ef2b485)))
(br 178
(br 81
(ke 3 2 0x71a7e709a94fd6d)
(br 182
(ke 2 1 0x53921)
(br 189
(ke 4 6 0xa716650cc59b91432621ab255b32c6d8979)
(ke 5 6 0x18d4fcef2c64fc9513f584bc9c20d692ac68a9b1a4a98b5bc31663c9558d43))))
(br 151
(ke 5 7 0x6356f2ac5d8769815ec2ecef062cef5ec14e559c2b082fe7094e28cdb)
(ke 5 6 0xa398d2ba51c7b1475ed9b0f71c25757702b9ee5ec584e16b4384778bd8a351cc3))))))
(br 97
(ke 5 8 0x266574778a91d428e4bce14ccba9672b655ca99475ec95)
(br 151
(ke 5 9 0x4e8a32eab68e10990af2757b6141465e8a909d1464cccb1795ecb70a338477867952c290a0c71ec95)
(ke 5 7 0xbf67c614aeab259d133ad471e6152678abb4a38495163615771ec5b4b391354c0cf1d6a39531ed75))))))))
(br 154
(br 159
(br 109
(ke 5 11 0xa987f1d62fc5d8a712e6289d5741aa3e89d63454c674c699f594ae97a04b90a628bd13a3056d)
(br 95
(ke 4 4 0x6a86aaae18ab28d53cd5b)
(ke 5 7 0x5ac6748d56c5b5532ca16e758e36746a962c88b294715b5b4a98c6aae19b2a6594a357583)))
(br 161
(ke 5 7 0x35c3cceb564af1de07595621c5e9d62425596ea9ade2f636d57)
(br 163
(br 171
(ke 5 8 0x35d756755b0cf186be8adada0a333d7b0b31de28ceb05e8cf5d4db)
(ke 4 4 0xeb5b56f0eb0eb5b5751750d75f55b))
(br 153
(ke 4 4 0x5f8c32fd7730617d2fd6b)
(ke 5 7 0x2b431c50b1a708538cb3b421ceb5bc71af61da658659c213a6a86a9b6ab84397717733c6196f16d54d5b)))))
(br 174
(br 159
(br 112
(ke 4 8 0x51860ca33144aa3ae29612ca2c22b4cd)
(br 119
(ke 3 4 0x7b8f32ca60c3dd53)
(br 182
(ke 4 4 0xcb60c32cdb19a16e4e88d354f7)
(ke 5 5 0x4744759718315365c3dca98fe6a855c519e62dd831b623a595a53acc5))))
(ke 2 1 0x5b583))
(br 142
(br 159
(br 194
(ke 3 2 0x595c53ac5955b)
(br 188
(ke 4 5 0x14a5190a2d466b320c5214bd)
(br 178
(br 204
(ke 4 8 0xc68eb6eccf92f12f2d636d9150cce96d)
(ke 5 6 0xb725e1562dd913623ac51a863843acc536c0eb304c8b1a32a1d6315b36c553))
(ke 5 9 0x67436cab8b532e645810eb635537141a156c85182d285699d35a64460b2a19638c16ea99573dcd5))))
(br 161
(br 186
(ke 5 7 0xdb0fe14e978584eb2bc4bcac8f62ad472d67783ad6f5941de3849714e28d6d)
(br 176
(br 178
(ke 1 0 0x16f)
(br 106
(ke 0 0 0x0)
(br 218
(ke 2 1 0xc53acb5)
(ke 5 11 0x1c21475b4eb04ea8e5bcc79d638d211ad24255ccd07b35e55d6716f36d951671d638cb51570db5bdc5))))
(ke 5 8 0x1aac0a4258cab86aaf61d62de6d897ac6b28ab85aac62ae58cc52ca3556d1a516359579)))
(br 186
(ke 4 6 0x1565e9d5384254ef5842d453897146b697b)
(br 210
(ke 2 1 0x17b58d6d)
(br 202
(ke 4 7 0xb51d63aac08c53bd210e158cab83ad632aecb96d)
(ke 5 5 0x674c51d50abbaa62ac22ae758db0c555c58cd57556d))))))
(br 122
(br 161
(br 182
(ke 5 8 0x368758db1764b84bc87161234a99520eb4ccab06daae17cdb2ca9f89fb1e5d41ee6da5e518ad)
(br 198
(br 184
(ke 2 2 0x584e68cd)
(ke 5 9 0xb08978d6b8a97b5a798ab1b6d78978519b65e83346ac51a5eecb32b29570c713225e5589f9465d553))
(br 202
(ke 4 5 0x5853f35e12accaca668ed)
(br 178
(ke 5 6 0x3320b735c7587f2f65189736cbd354b08a30a316ebd8ab0af17612a5b8a3234cd)
(ke 4 5 0x5cb5a2f6c7ac225eac953)))))
(br 159
(br 194
(ke 2 2 0xa35b553)
(br 182
(br 75
(ke 4 6 0xf332d2f25e519b655ca38ce8d556c58565)
(br 83
(ke 3 3 0x2ed1f152314db)
(br 84
(ke 4 3 0xd691a62ca34bc6b96e28d53)
(ke 5 9 0xd68dfab659418aa98cb35a5e8d1645530c59b697ac2306ad8b0aca518ad))))
(ke 5 8 0x34a09736ca997a6342bc5399a12a6b96a2bc5d8cd1463acb7)))
(br 163
(br 182
(ke 5 7 0x1d6598a7302ab8abaea1b62a6234eb5bc30c75a661a12357b)
(ke 5 6 0xac98a1d67785a8eb58c56431477ac2b78beaae2ea5657b))
(ke 1 0 0x17b))))
(br 182
(br 186
(ke 5 10 0x35a35e754518eb7d59b0b5146354bdb5aa38629864bc25d53)
(br 159
(ke 5 9 0xa99962edc50cb31432d854bc2a6659aa1612d46a99a1aa4bcbf)
(ke 5 8 0x1912de16a334518abab23554319d4ccab8c12f6da8b196f6946759509735547)))
(ke 5 7 0x17b4bc4bcb750ceb1de30ceb14662a8ed685eaa62dc619d656cbd855c9525e1465ea8654d59)))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube3_ : ClosedState 279 (0x214000b00080000000000000000000000000000, 0x6a003400000000000000000000000000000000) :=
(br 117
(br 151
(br 183
(ke 5 11 0x2d4d1068aaa54cc15b44e98b2daaa95916d514a682d5e15a45b5533142d26296162454cfd)
(ke 5 7 0x5c4ba855b0e29a2f569314332558c793a5d4c33145fada14216161c2dac59975a4c52dd53))
(br 172
(br 98
(br 95
(br 169
(ke 3 3 0x31eb4b2e61c5bd5b)
(ke 5 5 0x953f48d23599514468ab1ccc12ba304cc91a9cb2e1e4ed11a60863c854e417a2355d24569))
(br 60
(br 156
(ke 4 5 0x2fa5d4811752facc8c7ae617363d35)
(br 96
(ke 4 3 0x3b5810ed5d59d1da5b569)
(ke 5 9 0xde93a6445d63cfd0fd2bc54d8717d2da26e3b8c7a8a2dea9b32604172156a99fa2a64d49d5d463d69)))
(br 96
(ke 3 3 0x991262bc1cc95)
(br 74
(ke 5 7 0x21467c9d23ccc9fa514c0ade28a604af2d20e62bc91)
(ke 5 8 0x2ea9b973173515990bd60463d6909d04e932b78af3f4664ae96924456c56d770af5cd39)))))
(br 104
(ke 4 6 0x5e8c7a72b69bd574be96d3325d49d)
(br 100
(br 126
(ke 4 5 0x1ae2bc63cb7966132274bf0612fc5c93a1e579)
(ke 5 7 0x4d45b8d6ab9aec2979284c59732741353049d5d42dd69))
(br 107
(br 94
(ke 4 5 0x2ba4e8c10bb93ecf8488fd13a5f82b69caee5bcaf)
(ke 5 5 0x972742de67d872544697e67c8d33e5bcfd15d254c1))
(ke 4 4 0x5588d3f4bf04e91a4d4c1)))))
(br 95
(br 98
(br 169
(ke 5 7 0xba8baade2da5d58f1692b6bb8bab0e30e63c262e9ade366c3b5e5bcc78d6c8983)
(br 180
(ke 5 8 0x2726f4852ea1e4234c1053ada5f4b52da5548529a1e4a28b56442342dd5d1912f491)
(br 171
(ke 4 5 0x4a9e2408911392641829c91a132234a7)
(br 70
(ke 4 5 0x2625aade5aabaa28aea9a4e45742bd6d1995155b)
(ke 5 6 0x13aaa87e96d56ca6ab6654baab6b69814fc5f55d584a287895d53435)))))
(br 104
(ke 4 7 0x2e55b54c9d09d2344e4bd08b2d56d04eada2d545)
(br 90
(ke 5 8 0x1532da2e45e84891a9a8ad89aaa65f4fd1531772a63996e11a4d4df)
(br 94
(ke 4 8 0x5b55d1726049d10a32248969056c7f5dd39)
(br 100
(ke 5 9 0x2dc9d1750b716e4e93e7884f982b682049d1422e44f90a31a2748d05097208910a4fada7e895)
(ke 5 8 0x1192ea444276cfa6a1165b9822fa4d557175574b90b956c0e627cc154cfd09d182284ed))))))
(br 74
(br 186
(br 98
(ke 5 8 0x2e65848f2d2655570c4a7ead95528a31e3a63a6c7b165bd530b51fa51591)
(ke 5 8 0xfd27cc135c7685f4a99fa5c82e45b9925a8989812f4554d1))
(ke 5 7 0x18ab9a7e2ba2ae62ad20cbb1ec5aa62a6b084ea9a0af2dc2d4b498a30555))
(ke 5 7 0x2228c8fd304284bd2d46b86b9fa2745e8a132428a5b49d17a2d4d1)))))
(br 157
(br 179
(br 87
(br 170
(br 100
(ke 3 2 0x1692d4574c1)
(br 98
(ke 4 6 0x5b4bf4e44a95d1bb0bf37d6925e2725757d)
(ke 5 6 0x6896d2047693a08d2d4c112f2b23b4d50254b75743bc5b8d74e4bd)))
(br 174
(ke 5 7 0xd0864b76685595b4564ef3122f25b81727e9921923bcb707933e2f4c50df19220c598f35ed7d)
(br 162
(br 180
(ke 5 6 0x779de7698ade8ad166deaf66743b4688b55f4674d09ab19d5dd6d)
(br 140
(ke 4 4 0x13a5f4d1564bc97d3145b4d5)
(ke 5 8 0x2fc46ab22dc7698a11a5a8d709d18a2dcd10d78d6971302b683cb326285a89d3457d)))
(br 172
(br 126
(ke 4 7 0xc0b2e6fb4e67d990df5ed7d089272c3991)
(ke 5 7 0x2da3b48c8c0b0e0b15a4bd1815f4c11910b35ec2f46f49d5f467c315bb61d39))
(ke 4 5 0xc89fa56c5b5872fa17a2722d4624b756d69)))))
(br 107
(br 95
(ke 5 7 0x9c992c88c8a321aa5b93a0b74e4bd0a318922c6cc22c51afa27e5bada5a82fac39b32c2312575a322cc5)
(ke 4 5 0x30e2d47916a28cb71922da58462d450a332591))
(br 92
(br 195
(ke 3 3 0xb52f64e44fcfd)
(br 180
(ke 4 5 0xb516d574df1daa286496a2dd3f1192f6314c1)
(ke 5 10 0x5144bc5f89c9be28a62d4567cab98d1456ac37d5d2757d05f8469bebe982195584c098d1455b53f)))
(br 72
(br 111
(ke 4 7 0x2d4c309d3445f8b498a2f6608aca322ba30555)
(br 98
(br 172
(ke 4 4 0x6459127467d1913961c2cd69)
(ke 5 8 0x3597e4e84e8bb5e5616454515b61c275552ba2f227eaead25b8ed04596e2fcb3))
(br 104
(br 78
(ke 4 5 0x76ada564ef2c26355515946456587)
(ke 5 8 0x8c8ad14618217e51ab2514b695d2aadd96e2d24fc5f85b95a5984a8ab17e2ccb5))
(ke 3 4 0x1de2fd552b20ef5e569))))
(br 97
(br 96
(ke 4 6 0x5855916e564b31bc439de5744a9922da464df)
(br 78
(ke 5 8 0x5648d32aab9de0c525d2f0812ae5f855cef2ba2ae5f8973245f4ac8ed16d324df)
(ke 5 6 0xfd574cc98a6f8204df2d42b2cc9692ba6485d84b99f1a2788978bf2d48b)))
(ke 3 3 0x598bf0b33bcc9))))))
(br 151
(br 169
(br 195
(ke 2 1 0x62d69)
(ke 5 6 0x18a6356d16d6458b1aa3144fcb90ef18a2dcc15a464cc685a860adab4860af6145274648fd644c3))
(ke 5 8 0xbe8c93258762cfd0c930260ab2bd8182c5ab2b4955))
(br 172
(br 207
(ke 4 6 0xc89872fa5e4aeaae2aa3f57b)
(ke 5 7 0x18166cc18488c3644be93a2fa346b49827784e979316304df17b0c54e47eada4c462d7b6fd87))
(br 95
(br 171
(br 200
(ke 5 7 0x274c54e428cf116a6185849d10230c9d5b45b4bd17d0813149a96a6b83156d13566416ab697a34491)
(ke 5 7 0x2f2bcb0e186b898116132ec18bc9a35a465c7785cb3ebe96d))
(br 159
(ke 3 4 0x16930ec39692daad961)
(ke 5 7 0x5b457835ad1983575771770836457730665daf54c076b0eb6b7e18a0bd5e58767d5b)))
(br 88
(br 193
(ke 3 2 0x9fac2ab97d)
(ke 5 8 0x628d74fc2d29f99237c5a58754c584a2b3e2c20c54d46485a4c926a6b8c36442c2cf9715f557))
(br 81
(ke 5 7 0xc185a5532b60569862759155cdf0c885ab16c1ad2a98b6aae56d3f)
(ke 4 6 0x2e4c92faae8b4aa60c155caeac20ef55d55)))))))
(br 152
(br 93
(br 98
(ke 5 7 0x1915658b3222d58325410a5797e17e55c5754d5dc1832158b1e65dd67)
(ke 5 8 0xb51572d4c917a5f4b535c27cc15b43c5890bd3bc55cfd))
(br 85
(ke 5 10 0xa982fd5d0c585a95ec5b1eb3a8a2baa6859d8b54c15e7eab26280832e4bf3f4df)
(br 69
(br 98
(ke 5 8 0x59c5faaa31e57891166b3a8a2baa685758f16aab834e60b163f55905f8d7644c587eab259d53)
(ke 3 3 0x2a62bcb51fa6b8c3))
(ke 0 0 0x0))))
(br 107
(br 173
(br 172
(ke 5 8 0x5dcccaee4d5873362e4649fa65c5ba1e182b785f986049a72c387eb365559f)
(br 179
(ke 5 8 0x65d532d42d57d5b42d4a9b1269c2eab69892fabb8fd)
(br 186
(ke 5 8 0x5f47eaeecc83057755c5b9352ee5a85a9822ee7e8649353156d1531535dcbd)
(ke 5 8 0xb567d6f66d6d19f61c66cbeb0233e5f4c3aee272604a286f56d3022da9c94567cb1))))
(br 93
(br 183
(br 229
(ke 4 5 0xaeaba9f9452ae6442fd55)
(br 221
(ke 5 9 0x574bab369a8fd14d62455caa96a60c564aab22175515a7)
(ke 5 7 0xabb6628ac8aae534aa8abb2218a3f460ab218a16aae99f3125fb3627e55583)))
(br 171
(ke 4 6 0x5848ca7e17e9a95902745ab365fada16d66d77)
(ke 5 8 0x564af28a555670c895ec5829acdaee5f81fa2fd5959c5a54d60c43c5f983564c5ace5358705baba59d3f)))
(br 205
(br 183
(ke 5 9 0xb318a2f426a519452d426aaa94d2a64eada16d26a5ab222daa297e1a730559)
(ke 5 8 0x16d322564bf1bb30428cb55b4585810b562d9f55c55d3f))
(ke 5 7 0xb38bd1468793f54c2d45eb5e2dab398754d750c156461da7))))
(br 162
(br 97
(br 90
(br 98
(br 190
(br 173
(ke 2 2 0x2dab396f)
(ke 5 9 0x1b359cc58cf8f66442fc79b32b385faaabd8aa9675bc59c9786f9625cd6d01ecaf1beb385792a2fd77))
(ke 5 6 0x6648d16d6b5672babc95d35a6442fd9954c59c2ced9ada57571))
(ke 0 0 0x0))
(br 98
(br 179
(br 173
(ke 4 4 0x664ccb4ebe9530be96d2bd77)
(br 197
(ke 4 6 0x5788b5b42da4596615e48995244b69772fa4e8df)
(br 189
(ke 5 9 0xbe8ccab23d847ada0711e48d122578dc9751b913cb68f311a4e8ccb2a06b2bc2bcb306b37d77)
(ke 3 3 0x4b87b0af5b4564bb))))
(br 151
(ke 5 7 0xbeaf60a762c4b8915ec5dae6ac85396d5c42444b8b697b27553)
(br 183
(ke 4 7 0xd6962153644be9bd5ed592742ee5f9592bc54d75)
(ke 5 6 0x15e3162b66fab22cd6d2e615ead97e0cc9be5b55b5d577))))
(br 92
(ke 4 5 0xad9ab1fa8c8b72f65b575)
(br 104
(br 78
(ke 5 7 0x9c891644244cc8c8a5ebd8be97b5d4ad857ace645772b28c80b11ac815ecef)
(ke 4 6 0x2bc978b114d28c15e489da14646895))
(ke 2 1 0x15b28d7b)))))
(br 87
(br 106
(br 172
(ke 5 6 0x3322458b2de5dc6946f59756c62de15a473d732aa6657b)
(br 151
(ke 4 4 0x5b5733145b96d5a463d55)
(ke 5 8 0x12662cad97b13abd95b464b9aee0d62b64585a55b69c56cb5156c7ace1562aabd97317756cbf)))
(br 104
(br 173
(ke 4 4 0x232baadabb84e9621625dcc5)
(br 189
(ke 5 12 0x51828c9d2045a88573c4c8d625e5347b31a0ad2fa8c85598abb83d96e0da2724e84e94d2acb1)
(ke 5 9 0x14d08363c6355d315672b23b48516d10aa68488b52ac274b162c1911674649d16a2dc254c52ad77)))
(br 98
(br 173
(ke 5 6 0x2aa5f4d5acec78beaee6e4be8bf63c2357d59c5faee2fa2741e48d56599)
(br 189
(br 61
(ke 5 9 0x59c27567166be98f16d534bb8f22e64bcb39775645dc5dcac99559c6b)
(ke 4 7 0x25e0b35dca68fe25e3391a27c5b9762ce4bcab))
(br 197
(ke 5 6 0xaca9a2c5cb176978d9ab2b7848aaa644beadab38b3aee29a31e645671712c4ab)
(ke 4 6 0x1592de64c215732ee035acec797d2ee5cd6d6acab))))
(ke 0 0 0x0))))
(br 98
(ke 5 8 0x971563c8bb095275670bb2da2752f2b21f23b44e8952fa5c575)
(ke 4 5 0xab5d53f2d456c9d3445d859c2ec795b4d5))))
(br 172
(br 97
(br 126
(ke 4 7 0x322a997d1622725d4b917a30456cc9)
(br 156
(br 94
(ke 4 7 0x1ac5593a2ec458c10235675ecaf05799f3155b)
(br 70
(ke 5 8 0x5fab62ac4897b664d108f2c42ac5d85983593abd8ccab6608b997717d5ec5ecaf2b6664c5)
(ke 5 8 0x5b9a22b62ec5d97b3bc274df1e45886549d2fc2bab49772bcc5)))
(br 174
(ke 5 6 0x2ecc52f62e4688c11bb2a66288908b69d8b1735ec9d)
(ke 5 8 0x2d25ec9a9da192c28d1274274aba6aba8951692f4c1))))
(br 87
(br 156
(br 98
(br 70
(ke 4 6 0xc387b0963caf64587b17a6655b08b2c45ccab)
(ke 5 7 0x3c96d17aadada694beaf65756918f169142adb2a03d8da2ec811622acb9))
(ke 5 7 0x993445f9da0ed3449d5ec3455b068956518b38d62fd7b0d156cbd))
(br 126
(ke 4 4 0x60cbb2ee18a558449a70c563d5b)
(ke 5 7 0xbe8ed17a2ecad8bd8a308562cad8b3af6dcad2aa9821732f2bd834462b1e1e1694b4aee2ee63d3762d5d)))
(br 78
(ke 4 5 0xba98a9cb3e5cd5b15d18a4e4bb)
(br 96
(ke 5 8 0x10e11aae9563f427cc566c2ba4d47e956c5831ec59772ad7b0689353b4468c50c53f55b)
(ke 4 5 0x1762f425cc55d4fd0bb0c537d39)))))
(br 166
(ke 3 3 0xc517ade981)
(br 169
(ke 5 8 0xc55bdbb22c5dc9786497771cddaf62d455ace2ee518ba822cc53f52f1de1726fb161695bd5b)
(br 170
(br 151
(ke 1 0 0xb5)
(ke 5 11 0x15716f60cd11465f46493a1465a4bd0d13045a8b318ab3851aea2ae2ac0f12756f5ec2742759b56cbf))
(ke 4 9 0x17e62916cfb3659cba8bbab662d57))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube4_ : ClosedState 279 (0x4000214000b00000000000000000000000000000000, 0x6a003400080000000000000000000000000000) :=
(br 157
(br 100
(br 174
(ke 5 8 0xef0953ac6fb066ec468b763c63c57b2e30631e1824faae778c1af66682da6f91a0c3234ef0cd35567)
(br 180
(br 195
(ke 3 3 0x79ada25e6698d)
(br 96
(ke 4 6 0xa93344486693e1de5e8b516719a63d7b)
(ke 5 8 0x3b5a510a5485796ab6857b1a15e5e84bcbd84d8c8952254796accd)))
(br 120
(br 102
(ke 4 3 0xfeb896e4a982b8af612a5c4ef)
(ke 5 7 0xb69462f25ec768c6aae6643ad876456d2fc31a5f8ef18631a6aace09d2952f))
(br 198
(br 90
(ke 0 0 0x0)
(br 84
(ke 5 6 0x4e93e2da9794a6545ecc107f182d582356731e5799a1d133587)
(ke 5 6 0x19913e758e3254c109a982578304cd2145eca52fc6692f0c159c9d)))
(ke 0 0 0x0)))))
(br 106
(br 95
(br 77
(br 191
(ke 5 7 0xb68952daa2ae2634254b8ad21e25b5350b513a3b451497adacc8bd)
(br 180
(ke 4 7 0x30e5ed992e2254c48bd2ba2f65b4c49bb3dd8f)
(ke 5 7 0x468cc9712f261d5b18f5b4ccaba63463d8330ea982b2c7aa628a5748d08d67d7b)))
(br 121
(br 87
(ke 1 0 0x16d)
(br 102
(ke 3 2 0x1ee61c5749d)
(ke 5 8 0xf70bb1e45b45296a186b5b32cc98918ab39790b3906bd8bdace2f6b5b325e4b6a8a5749d)))
(br 198
(br 154
(ke 3 5 0x1bd1bd5ac9d294ae96d)
(br 91
(ke 4 4 0x1de3b5992da458dd8489067b89d)
(ke 5 8 0x274ef2da664f11875ecae8dd9eeb584696d2942347b8488913dc9315e13e4585296677b1e1de5eced)))
(ke 5 9 0x245992746656d0b68ccaa6788df2458f5753528a2f657569))))
(br 85
(br 123
(ke 4 7 0x5753538c5b85b4df26d8f0b761c2dd67)
(ke 5 6 0x63d5938cb395d1e56726c793345a4ccab20f2bf9be09b38d2f))
(br 120
(br 89
(ke 3 3 0xc79de5bafe63ccd)
(ke 5 8 0x4d4ef0c325c26a6193e13530c9b17f19a6b89530e26ccd1875b43355d0ed25c4bc4b95d274b7))
(br 90
(br 151
(ke 2 1 0x798e3)
(br 91
(ke 3 3 0x30e5a58763cf7)
(ke 5 8 0xb698714a2d614ac399a0cd12ec4ad27b9366f8b309b09b3dcaf63c3cc25cdf0df63d67)))
(ke 5 6 0x608b3b1a3bcc79591bea293a18261c77871b1a37ccd)))))
(br 118
(br 95
(br 104
(ke 5 7 0x5b58d0af3346085acc69de634cc9393cd6d0669e6bd93a17b63561)
(br 96
(ke 5 6 0x16d2b2294a9836ad211a2958d1ad5ed8d112157584b49525c4cd)
(br 102
(br 195
(ke 3 3 0x3225ed6d2f6c68b7)
(ke 5 7 0x2da5a56d306b48795fdab0a963431e57af631a31eb88c69ab5b48b0d8af62a42dc54b1a2f49d))
(ke 4 5 0xa530cb4ada09d5b54516d2bca9))))
(br 102
(ke 5 7 0x5987963cab0890df5ecc137c789a50df5ec9d0c332e5783c4b715ec384e8c115e61ca1)
(ke 4 7 0x9d2752f3c44bd8715e38c2ac71982167304df)))
(br 124
(ke 4 8 0x1be5744d98611a6889795d38cb518a2ba5e8d7)
(br 97
(br 111
(br 96
(ke 3 5 0x11a5a8ab59cbf8cd)
(br 90
(ke 3 3 0x28d7f2ce0a51e4cd)
(ke 5 8 0x2fe1395fc9d2fc2723c89d1bcbf59c2fc1bc1e481234cd17d2a42fe59d3918d334a5)))
(br 107
(ke 5 8 0x1690f73c55727c6645b4f719531a7893a2da7bace167274798f765c3c42ae628ab9a24e8bd5fcbf)
(br 104
(ke 5 7 0x2dc52b1a3dd672f614abf9e65f84084093a3145b84e89731a529e212f3c4ab)
(br 82
(ke 3 4 0x2e2bc8af13aa298d)
(ke 5 10 0x11abf8b5b3e0deab8ab9672fe37b421e2b58b70b72fcef0b705fc9b2dcbf2043bcbd)))))
(br 104
(br 95
(ke 5 7 0x514ac93a11a6693a5fcc38b6a7217f2745b55363461c978a291acc8234835eca5)
(ke 4 6 0x8d18a2d46b8b702d48d2dca50bb0b52dccd))
(br 98
(ke 5 6 0x2344f8b704eafe17e5789f09d0af204bf5b45a4cd61cd7)
(br 107
(ke 5 6 0x312294b5b1acb9362a4d7846adac397e0cd5fc3343349f61cb5)
(ke 4 6 0x13e61c7915e2345b58d2a44095d274bf)))))))))
(br 162
(br 121
(br 90
(br 179
(ke 5 6 0x316b6b32634b698662d530cd5c435d7d0a51193558f)
(br 183
(ke 4 4 0xd52bcc7b424e8d6aea17534485)
(br 199
(ke 4 6 0x3ac5786892eb6aa616b5b4d50cd5ec2bd5b)
(ke 5 11 0x66ba22d6df8b89aa4bcd99ad16b6843446bb3618abe8ba89d54d7f))))
(br 95
(br 102
(br 182
(ke 5 6 0x322684b58d096b5d41aa4eb1e1122a4c792f2bc63cf7)
(ke 5 7 0x778cfaf64bc2947b8af5bcbf95d31e4e8d589d2a5c50578a998f274ef18a2a5af))
(br 104
(br 189
(ke 3 4 0x1865acac9864e98f)
(ke 5 8 0x1bb25e6cd7d275670eb09d66d6f2b61991eebfad60eb5d47b825c8716d3ac294c52758f))
(br 98
(ke 5 8 0x17b5acbe98f04d90211a4689d3547910a2a59914e13a2a56d)
(ke 4 6 0x528af3323324697b6644a877aba4e8274895b4d5))))
(br 102
(ke 5 6 0x3147b84196e34a3dc57b1e2757b344b38baade4bc3458f5b4ab)
(br 98
(ke 5 7 0x51b1e4a8a35bcab0bea320ab59cd51e40f228cab23431e459e22da3c52f)
(ke 5 6 0x7698e4d9562bc5d9aa07f34414a30cd14649d0d71861a21564e98e32ca9)))))
(br 151
(br 118
(ke 5 8 0x618c50c326c5d8b598e18a788669421915b4345992fc18f2046897e314cb)
(br 124
(ke 4 5 0x2e6b5b2e7197d2d4688c5)
(br 106
(ke 5 8 0x2e62456d11a579c61ac6196a2ac48b5a694ab664332b8adab99ee3145b42fc5099a274ef0913325b49b)
(ke 4 6 0x16f2fccd0cd2d4778d105ccf7334f1))))
(br 169
(br 118
(br 95
(ke 4 5 0x27431575684ba99131ab684e837d6d2a599)
(ke 5 9 0x32cab31463cab3142aca50a32a44e98e0cb1e4b70689461e4c306f8b6b1eba8284ab27463c9f1752dccd))
(br 124
(ke 1 0 0xdf)
(br 106
(ke 5 6 0x5fcbd96d22d670bf6641967793a0ef2755918f1de2dc2fc8b095274cd)
(br 104
(ke 4 4 0x33a21c3bc9d18e08d3bd8d)
(ke 5 8 0x314bf2fe18a1523149d37c0f26689b43c26cbf1be2de6593a778dc96a1676acf1)))))
(br 181
(br 124
(ke 3 6 0x469aa5a8d13dc76975)
(br 118
(ke 5 5 0x3566697b664ab15665857af6b3861aea152342152ccb1a31cbf)
(br 106
(br 123
(ke 5 7 0x342c682fcc72ac234c32dd8d2fc5b4ab0ab5ed6717b0b995e5b85b8bf3bd8f)
(ke 5 10 0xb398d0639866f4bd8b759c66559274274cd0cb2bc5646693e778e3))
(ke 4 7 0x5757543db931a5f8eb1e2668c504e999634d1))))
(ke 0 0 0x0)))))
(br 152
(br 121
(br 102
(br 179
(ke 4 7 0x16d2d2c198f6348d2a61ec6bc5f9862d2634ab)
(ke 5 8 0x2d2c38b6997312c786198f5ec63d5d5ac63c778c3af6b48f216d63c8b0a130ebf8c695d27553))
(ke 5 6 0x6b8a90c397e2ba32d673c4c513a59cc39e21b12755d0d75d4c9))
(br 169
(br 100
(ke 5 9 0xa9274b396f334b698d1b131a4e9e219132ac396d37a635690c193aae85a4ca9ad5c4b68b39ad634c1)
(br 118
(ke 5 6 0x5bc31c5e8ab6ac9b6cd8f61ccd5a41362ad5917e63982cc8254d699a32d8d)
(ke 5 8 0x31a4e9de304294f13343c4b3878afe6b8628cd37cc3)))
(br 91
(br 181
(ke 4 6 0x1865d4664d70b7986758c69993b4718f9)
(ke 5 10 0x5f831ae7992625733acbf192192bd8bd9361825d4eb1ee0f730cf11873b4cd0f935d83))
(br 193
(br 97
(br 107
(ke 3 2 0x54ade4d8f7)
(ke 5 10 0xf119a196608574aeaced58659ee2da6089d15d35a2958d17b2e26b575334ef15d2ae18265ccd1995bceb))
(ke 4 6 0xcd624334eb3262a4c91ae4f8f9))
(br 181
(br 97
(ke 5 6 0x3b58d18a332548f115918d334334aeace19aba9de1673c4d7)
(ke 5 7 0x3ac7198909d3acbf0bf3b43ac77aeade992c695d2ea2ea5e99a4f8f9))
(ke 0 0 0x0))))))
(br 117
(br 172
(ke 5 7 0xef61c63cc963cbd1d35bd535d4cd16925e171334c916f33267cc319918754c2a664b1eba98218f54d39)
(br 182
(br 151
(br 183
(ke 4 7 0x16a528ed16e2f46642fdc330c558ba9913325a4c9)
(ke 5 7 0x19919905ab32304664c95a5530bf8658b5192e38c1644a932455831ca92d5af54d75))
(br 95
(br 97
(ke 5 8 0xa9aeac185496e2eacd9572e62decf8a9b2e13e2e65b8c6ad654d7f)
(br 121
(ke 5 5 0x17521c9d54c274a51a24e8cd0c92bc8d04e99a61c9f)
(ke 5 9 0xc496e04d96e648ae90ea986480d664b1ea9852b1a9a952c693a648bd0bd334ae9755ac9f)))
(br 102
(br 199
(ke 5 6 0x3cc624b7064aba624ab2ba5d56b17554c2cc769563cc9f)
(ke 5 9 0x192a98c1afe5acab8de166649862d65bc2ad5330e5b84e9871ad5bcf3060ad631aa98bfaea61c9f))
(ke 3 2 0x35ea99af54d8f))))
(br 202
(br 151
(ke 4 5 0x62ad25ac2a56f334b8999)
(ke 5 6 0x9d3c4b49921863b4182c69925f863553192609876b460d8d54d532d23cd8f2a430455d875c4cd))
(br 151
(ke 5 7 0x31e372ccad6199192b598f5a4324d99a5312bf86f30cc313e648658c925c5b85b8bd19ac38335892ad53)
(br 102
(br 121
(ke 5 8 0x60c6f5fcd7846ade16e2358f18932e4f85fc7f2de55987)
(ke 5 7 0xcbaba4f9925ac46aba5c4c317f15d5acb7077b0e19227c2dcc35fccbaa60b73245d55316f2ad8f))
(ke 4 3 0x52b565fd8773d8f54d75))))))
(br 172
(br 156
(ke 5 8 0x29459cc537c30460d673b4c30bf59c4e97b0ed54cc33440cb3b4c31de38cbd06898a35cf3)
(br 102
(br 180
(br 121
(ke 4 5 0x54cbd96716d0bf3bd870d518715e77b1e0ef61cc9)
(br 123
(ke 2 1 0x16b30d7b)
(br 111
(ke 3 2 0x77b7a61975)
(br 119
(ke 5 5 0x4bd6b18ec397554c2eadc8b598e5b8dc9bd2ea31cc3)
(ke 5 6 0x17b2bc649b9304c384daea372618ba8bab1e17a5b58731ced)))))
(br 169
(ke 4 8 0xab5b477b262dec18ceb0e62cbd8778da9a13b58f)
(ke 5 6 0x1464fb1e2e22f52f0c19da61827d8f5ecb68c51de9797b0f363dad)))
(ke 5 6 0x3252f16b35454cd7077ad2bd975196768768b88cb5bd535d4df30cc1)))
(br 107
(br 121
(br 183
(ke 4 5 0x30ead96a4e93622cc8b3619a2a4cb)
(br 179
(ke 4 6 0x1b32fe37e6accf87b8876645b93ab597e19232caf)
(ke 5 6 0x4e4b4b7e5d42fcbaad609f0f75756b2eabf85c45d5535fccd)))
(br 91
(ke 5 8 0x16f54c6357f2ceb58a9ab65f8b784e97ec185acd561cf1)
(br 97
(br 123
(ke 3 4 0x6bc5f8c6afeb5967)
(ke 5 8 0x9d1825d459d5332cad82d4bf2b6cd826d830c70deb38b78a993656cbf3c40c56445a97e31d6b))
(ke 5 6 0x17ebf8649963556f21c4f8bd09f07baba2fe9a8c727cf13556b))))
(br 102
(br 121
(br 100
(ke 4 3 0x2ba4ea5e2fcaf0a51752a4ef)
(br 120
(ke 4 5 0x14a5b86893a6449d13e6286298b61c2049b)
(br 90
(ke 3 3 0x2dc8111a1a22a4a5)
(br 95
(ke 5 9 0x4d952102c49ad3b4274d15d42055d2d217b2744db0e1a22a4f706192f18f23481112574af)
(ke 4 5 0x16931e6290209d5d423c8b3442bc9b)))))
(br 118
(br 180
(ke 4 4 0x17560cb73059726c63d7554c26c2bccb0bb3252f)
(br 120
(ke 3 3 0x895c44e98d)
(br 210
(ke 2 1 0xc7971)
(br 100
(ke 1 0 0x175)
(br 85
(ke 4 5 0x17563ccb13e5ec186548a9aea63d91)
(ke 5 7 0xad82a58d17531d6b18d5ec31ea99363792f31a21c32c21d752dc5fcc693e0a917b2057526cbf))))))
(br 97
(br 123
(ke 4 6 0x11a3c4234d55ac2fc59ad65cd7f2dccd92f)
(br 181
(ke 4 7 0x294d099509135452b1a7785e8c95d43c4c7)
(br 151
(ke 0 0 0x0)
(br 193
(ke 5 8 0x9b0a51692d2b3b563c9be16e3446f93a1922fcaf2f66350f17e31ab98bd8de2de4d9de0bd68575)
(ke 4 5 0xdf324cbaba0c137d8d1a15d462c4f8cbaf632cef)))))
(br 106
(br 151
(ke 2 1 0x18d634ef)
(br 169
(ke 5 8 0x6247786497e3049b0e32ac3bc4e96e13a63aba1822758d)
(ke 5 8 0x634304304b718e2ce55aba1e26e41ee1223c9967796e378e0b1a26d83)))
(br 111
(ke 3 3 0x62c9b3bc62d5d)
(ke 5 6 0x12f63c26c5756b2eab589b2dcef1752dc9b2fcbd84fb1677aa6042ad64f827cbf54cf1))))))
(br 111
(ke 5 9 0x15d19231454b563dd692ea2ce6642fc5aaea2ce1365f93aa985183c89d2fcbab360b49531bc43ace3dcc1)
(br 106
(br 151
(ke 1 0 0x18d)
(br 96
(ke 3 3 0x1e23bc7b89b)
(br 180
(ke 3 2 0x7b96a54d67)
(ke 5 9 0x14a0da5743c4bf2443065f97b2bac198916b6644d4ab9ee788684b5aba2d633aa9b32b393a1e23dcb5))))
(br 104
(br 151
(ke 2 1 0x4e8c1)
(br 121
(ke 4 3 0x9d14a17e9c89d25ca52fca9)
(ke 5 7 0x306768628a99da5186344e9da5fb1632c2f57519b28cf11522444e97e0cb60d733bc274f7)))
(ke 3 4 0x59c979822de788bf)))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube5_ : ClosedState 279 (0xa14000b00000000000000000000000000000000, 0x400006a003400080000000000000000000000000000) :=
(br 169
(br 172
(br 126
(ke 5 7 0x648b11563bc4d9922ac324bf3ac3ac5e4ef1be668e3)
(br 119
(br 102
(ke 5 6 0x3ad796f4759795d4c39690ba8ce8d3aeab498726d8b)
(ke 5 5 0x179324eb574ba9791d6609d676aea4e41d6ba93a0b73ac4d9825d4c35758b))
(ke 5 8 0xaeb1e6646098f5a45e55d0c137c1d6aeb325d4c517519231e7986695d38d19)))
(br 152
(br 174
(ke 4 6 0xf2bc9690c15c4ef324cd)
(br 180
(ke 5 9 0x17a758df1973561dec583caf637d8b3260ef62d8d31e624bdb7666983)
(ke 4 10 0x1711935c43059730e2e2c59832fec699a19abd977)))
(br 122
(ke 5 7 0x519863457517b189674cb986759de2eac48ceaf6ca8cb9890df30c2ea619dec5ad22ea5ed61)
(br 187
(br 97
(ke 3 3 0x1893b57b5d4cd)
(br 92
(ke 4 8 0x2fc314312ba8c59dabaaf63ac60ad2574cd)
(br 111
(ke 4 6 0x334c18ed3164d8eb0669927eaea09b334c5)
(ke 5 8 0x7f17e3163ac4e9ad3060ab6bc7584d9c6bd8bf312768f35d4cd))))
(ke 5 7 0x324ca8c787798f62c871912ea5f827e5baba08b65c64a7e16ec3ad2c8876861b162dc6258f5d4cd)))))
(br 121
(br 172
(ke 5 10 0x15d0bf1226285f8629a24e862866c7b2ad8f1de2ea6186196eb78c38c18b75d577334334d5)
(br 166
(ke 5 8 0xf53446a8bb8c1ad25743adcb6543ad812dc4e987306c584eaeeb7863da556ccd)
(ke 4 5 0xba9815853f0baab6b482dd812625dd5d)))
(br 97
(br 187
(br 172
(ke 5 8 0x66815e669be3ac2ba46b326f856cdf1da57a7215d3ac9d31427437ccd0df57519)
(ke 4 8 0xc095e66a9a5c437d752c25a43ad5d))
(ke 4 6 0x2ecc5982bab0a274df6655929a5ec56561))
(br 187
(br 172
(ke 5 8 0x314608cd3147e97e768182cd95616e579c60fe2bc3243f86495e5b8628b72fceb0649993f4df)
(ke 5 8 0x5745b8bd87693a17e13a7596e1ea3d98316e7685ec9b37caf0c59566f4306768e361c9f3354d))
(ke 3 4 0x19a5d9de35559)))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube6_ : ClosedState 279 (0x214008b00000000000000000000000000000000, 0x400086a003400080000000000000000000000000000) :=
(br 169
(br 162
(br 118
(br 200
(ke 4 3 0xbf62cd109b314b6b1e3456d5d4cd)
(ke 5 8 0x2ea5b56f2ee5d5af2b618617ed7b0a2d6b38335af023d2f2eed7986c5826d6d066936c5837d8b5dd69))
(br 106
(ke 5 7 0x615192ac5a85fb5a13e66ada09d5b4df0dc93a618c719ab59de13f334e3)
(ke 5 7 0xba9ab2fe59c8b35c274c59a261862cab16d19962c2d56d26d750fd2acc337c3341e4688b92ace3)))
(br 172
(br 107
(ke 2 2 0xc937c9b)
(br 102
(ke 5 7 0x3b4c118633a5b461cb39deb489d19d1366f9925b4e317730d8b1ad0c92f5795d462c62c66d795d55d)
(ke 5 5 0x4b9da35462cc31deae992ba9692ea6658b30c21c59cc3304df)))
(br 182
(br 102
(br 186
(br 118
(ke 4 7 0x1565e8b713ec7ad230c644790c8b166b4c9)
(ke 5 7 0xc33365ecc926c30d8b08114a2ba64830c9b18a889be35c5ecc889f0c59022f2ae8d7324e3))
(br 96
(ke 4 5 0x4f8ad09f3bc26c4f9361ac5388f5ecc3)
(br 159
(ke 4 6 0xc586b62cc938c2fced0b73bc324d7)
(ke 5 6 0x30664d770ab0b726d8f17730c324c88619a2204618ad3c5bd02dd6f0b763dbb5749d))))
(br 92
(ke 4 6 0x9b31659cdf0df3546b8e3)
(br 186
(ke 4 9 0x35c21c4d98b324528ad079314609866f8e3)
(br 200
(ke 4 4 0x26c5b8bd6ec9798b6657718b59cc3)
(ke 5 7 0x24c64ace60c62c5fc26dbb2fdb92d2112dd878845ad2c583556b3165aace6192f)))))
(br 113
(ke 4 4 0x2d24fb5eba99a18733591)
(ke 5 6 0x644ba93656c2dcbf2fd693b45ecb49dac59862b66b8bd8ba860ad2c595b37ccd)))))
(br 162
(br 97
(br 181
(br 120
(ke 3 3 0x2c56759ccb1e41e5bd)
(ke 5 9 0x275593bc639de628f277b724645aace6a8ae8bc96d2e2d59753343bc2348cace688d7))
(br 179
(ke 5 7 0x3167686cc9d3325d4df1b313a6fb42b6b161be768558f16ad77)
(ke 5 6 0x4eb366f87699b5cc664df1dabbb160df5757f15d2b25d56f)))
(br 118
(br 151
(ke 4 4 0x2b2336b685faceb68a916e3156b)
(ke 5 7 0x2ceb399a55b5666c0b399a6f956c5866ab613e13e3325fb3e5d462d590d559d6b))
(br 151
(ke 2 2 0x2da6a8b7)
(ke 5 9 0x55ad606face558b1564b72bc6382c4b73c44fc27c659de66865ace0af5645584fc9f334e35acd5))))
(br 173
(ke 4 8 0x6299a35c33e9f97538c314ed0cb2dccd14d35d6b)
(br 166
(br 102
(br 187
(ke 5 6 0x2da2dcd515e2ba6b8628d5ada2d230c2a5615eced16917b274df)
(br 151
(ke 3 3 0xb6af6768e3)
(ke 5 8 0xb7827e77b065b83556d2dcd28b76056d63c1ace330e4faf61da5583bcaf1e26acc30ef5756b)))
(ke 5 6 0x3556d35c0d75ac5ec9d5dd6d3c4c302757735c0c337c9d5655d))
(br 174
(ke 4 7 0x6a9de5accd09f1aa718b59ae9f977)
(ke 5 9 0x2d62e26a8d75b40fd37cc32f69a9da1be608bd30c30c5b9a235c304e35dd59))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube7_ : ClosedState 279 (0x214100b00000000000000000000000000000000, 0x400086a00b400080000000000000000000000000000) :=
(br 157
(br 172
(br 126
(ke 3 3 0x35cef30cc915e6f987)
(br 195
(ke 2 1 0x66969)
(br 192
(ke 5 9 0x17d3049d0b49de5e96731e35ade9aa294558bd18665ccd)
(ke 5 6 0xbe8b69aa60866cef2f56913a2f61953056937a694cd))))
(br 162
(br 179
(br 111
(ke 4 5 0xbe9623347c8588b519a6184e824caf63cd5)
(br 102
(ke 3 3 0x17e35c4e9de2bcc3)
(br 106
(ke 5 6 0x634b69ae10631e4b95e4e9265b412a3cb325f9e63326349d2fc2c4970792bcef)
(ke 5 7 0x488972fc6193a798274f30f33142e4629f21e25a9ae18614a0712fcc3274ef))))
(ke 5 8 0x15b179334c58d7644668c30bf354adada0d54fcc897719163d69))
(br 171
(br 180
(ke 5 5 0x3bcc30b137c35c2b4df3e41bcc130c5e99a1265ac1be66b1e16a13e669bd60cd5)
(br 176
(ke 5 5 0xc93343349d0fd6f4336c68c6afa6089a8d517a3e581)
(br 182
(ke 5 8 0xd71bec38bd334334c91711af1beb39862ce518b39620bd18d30ccd0cd3c4bf0b10c33345e85499932591)
(ke 1 0 0xf1))))
(br 169
(ke 5 8 0x6a84e9a2cc84e9ae5f8cd5b4324fd0778e32f41aeb3b3a1862d45e85a8c13556d0e30c33ac63cef33569)
(br 173
(ke 5 6 0x3022c2cf99f38c6f9691ad30e30ec5ada668b48d10c3354668c32fcf109717e17d5a4c337d67)
(ke 5 5 0xb117e35d7f19f19f5fcd699a17e2dccd3541266a8c937d67))))))
(br 162
(br 169
(br 106
(ke 5 8 0x5b4cc89d2fc6384b9ae13a618ef59cac8255692f25b4cd)
(br 124
(ke 2 1 0xd734567)
(br 113
(ke 1 0 0xcd)
(br 121
(br 104
(br 186
(ke 4 6 0x18f2fd9d5dc2956f2fe1a12958f2746b4ad)
(ke 5 6 0x31e2da122ac93a1852742756d59c63d99167644c282959163c24559274bf))
(ke 3 4 0xb517e5749d314d7))
(ke 4 5 0x2accd17f0ef344bf19a5fceb17f35cc3)))))
(br 121
(br 104
(ke 5 9 0x31e13abf9592de1592743157556c6bc55855ade12e778ba8f70f75ac6b08d244bd8bb0c32ac9d2fd67)
(ke 5 8 0x1590be98abf8628b596ab39ae16231613abb8cc89d66457b3ab58c79995b5671c1564d5))
(br 187
(br 97
(br 111
(ke 5 8 0x378ab332bd95b5d4204ad97e1aab682a466af6b48beaba12233559)
(ke 4 7 0x1965f87c9ae166314bf19a759a22ce788d5))
(ke 5 6 0x7c8d73e4758bf2dc16ecf95935459c1beb38af354ab))
(ke 5 9 0x7c8758f92ac6a8668f90669deb396e0d708b0bf3dcf106f334bd97e5cc588d13bd6730d6b))))
(br 159
(br 169
(ke 5 8 0x5f8e305a4cd2ea558cb07e9af5d55d1712ea66b160ab3345fada649d60b709b2fd6d19b62cd7)
(br 91
(ke 4 6 0x30635ce197360c5f84fab6584eb)
(ke 5 7 0x60ceb5743e4b68d518b1813546b9c62c22c262ccd5745b4bf15d5d4c93ac9f)))
(br 169
(br 117
(br 100
(br 174
(ke 5 8 0xbf60c2de6099ab69ad33663c6a4951772fc66aea18b63d59)
(ke 5 6 0x5f8ccada182ac9fa12abc98b6b4de94a529522d466ada7797f5bcbfada2fc305593f575))
(br 121
(ke 4 5 0xae97e6284a9592eac7aba5649d2fcd1)
(br 91
(ke 3 3 0xcd305690bf5745fcc3)
(ke 5 7 0x5e4bf09f5dcd78bf55c6bd5d55c9d052aaeba99a0c999ab69752babf868863c26d6d44430d8b334ab))))
(br 172
(ke 5 6 0x71866ce31aeae861abac58c35d45d587334ef0609873bcfd)
(br 182
(br 113
(ke 4 5 0xbfb163bcbf8c795610e1752ac9f6bccd)
(br 102
(ke 4 10 0x5d5571bcb38bf30c574b497a2dcef077b7a6a8d7)
(ke 5 6 0x9d09d3c4bf09f0f35bccd93622cbf35c2fcef0b559c4f8bf986186274bf3c4d5)))
(ke 4 6 0x2d2788f31752ba6693e7186698616b3ccbf))))
(br 97
(ke 5 9 0xb59824f8b597e3e43143249d3ac3166b96d3c4304ef159354604574bf860ada18a7595b5dcdf)
(ke 4 5 0x1ee5d58b2ea648d55b45c959))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube8_ : ClosedState 279 (0x214000b01000000000000000000000000000000, 0x400086a10b400080000000000000000000000000000) :=
(br 106
(br 180
(br 157
(br 173
(ke 2 1 0x16763d6d)
(br 171
(ke 5 5 0x244668609867789f8f76945f98f3dc2b5871676656d)
(br 169
(ke 5 5 0xbcb1e7786696e2f2ce8c48ef59c63c6093f0bf6656d)
(br 182
(ke 4 7 0x68cc1b8aaeace5fcbb85f83dd4559d8f)
(ke 5 7 0x1ee634b759cbb87b9670b396e66b1e1b359cbb8b3af6a285ed5d5e46f57f)))))
(br 162
(ke 5 6 0x4d8c799a54d5d2dc54d6d3353f11677855b2e5ec684c7adab38bb877ad638a244b71775b4f7)
(br 122
(ke 4 5 0x4fcbd98f22c9fada56c3454d)
(ke 5 7 0x574a686b866b065353f182182c196754d6d035cf7535770c11775342fc668f75b4c3))))
(br 195
(br 169
(ke 2 1 0x62d4d)
(br 182
(ke 5 8 0x6b5891aebf8f76054d14d3349d85bace04fb82b584fb2a13ecd89db1e5dd57)
(ke 4 7 0xbb96b35c5ac5acd76bc6698353453557)))
(br 185
(ke 5 9 0x15d4fcad8bb89a9772fe61861adaa68b38c331e4bcbf8c56943dd6d0b3ae2cbad61ad6947b96d5dd45)
(br 162
(ke 5 5 0xbd9530cfaf6ae85faee5fb1e67dab5b42d663c5ad7f5b4f7)
(br 166
(ke 5 9 0x1e5bd1ee1eec086b5813356d17f604bba6a614bc9891bd5b43dd7b3d45bcbc96b09f1eebb85fd815b4d7)
(br 174
(br 157
(ke 5 5 0x2f23dd6d55cbd82fccfa6abbab65e4558f71ad2cd8f)
(ke 5 6 0x4fc3cd7f2ee54cd70c313a2fcc198617f27cd754d6d))
(ke 5 8 0x18d0619ee1ded69832f65f97f31e9d8b88deb5a0d75bd8354d6d)))))))
(br 118
(br 162
(br 159
(ke 4 4 0x302669b95ad7316e5b4cd5a44bd67)
(br 102
(ke 4 6 0x5a4ad9732ce5c41563c8294792fd6d0619165ccb7)
(ke 5 6 0x4bccb17e1670c54bccb17e97a5e5b96d12f21c30cbf3448b)))
(br 166
(br 152
(ke 4 6 0x186b797b26c5b864b0a0cd204c5)
(br 102
(ke 5 7 0x1c15dc5acbb855aa626d6d116b693f16d344c09773144fcb7)
(ke 4 7 0xbf16f0c1b16628b48d15b5bd191294ca9812fceb)))
(br 169
(br 180
(ke 5 8 0x5fa6217e2dccd0c52625f931312634cd1976558f0bf18f3356d12f18317e758c316d334c9)
(ke 5 9 0x2fc2de5184d99265830d67344664c52fd910c697e27c274c7868adec899ab6987))
(ke 5 6 0xb69d64ec30d6716b276276b49713342eeb68b898659d6d32230d6d3353b0c30cd0bf5ad6d27d57))))
(br 121
(br 107
(br 166
(br 102
(ke 5 6 0x294bf1622de4d85298a1ad26c62b0e1a25a45a5911875b4b7)
(br 98
(ke 5 7 0xd69622ee30ea98a996f2ee4d93f6049d5fcbc89f9875b56b18756cbf)
(ke 5 7 0x28c1a2b697e064b22b694a705816156d1522dc56c56cbb96f26ca516d234b1)))
(br 169
(ke 5 8 0xcd04daba5bd831835b417e2c5933329fada2da4fc66d6f16f4d49d6442fc2d53f0c4a7e2fccd5a45c587)
(br 162
(ke 5 8 0xae89f97727cb53345b8a92fa468b11912956d16b2ce5f4c5)
(ke 5 6 0xc5276cdaba17ecf8b599ac3ada0cd16d2d53f2b6b482dd3b2ee5f44fc2fd7d0b5ada4e58756d67))))
(br 104
(br 162
(ke 5 6 0x66ad64fc63cbf314b38b395659d3f17e15a294f75b459d7b)
(br 157
(ke 5 5 0xc797d59c574b4ab62b62ba274bf5b42dc1ac274c52fd53)
(br 182
(ke 5 7 0xc904583f93a5584e855a7e9f9a12d2a691a6685344fd53334a50bf0bf54cc3)
(ke 4 6 0x16718a2b66254d14d5a4ae95362ceb))))
(br 102
(br 195
(ke 4 4 0x6249f5b4b88a6ad229a5a55b)
(br 159
(ke 5 7 0x2dec197f2dea69710c5574ad82ad7f2f22bacb82ac815b569)
(ke 4 5 0x2de2756d54c54d6916d56c27415645ada2dd5d)))
(ke 4 5 0x17eb596913a62ada2f2ad8274bf574c9))))
(br 100
(br 166
(br 102
(ke 5 7 0x37ab584f97b5e42745bb4a9f8bc99161d6d12f0a9ada9fad24082e67797b2755d)
(br 151
(ke 2 1 0x5bceb)
(br 88
(ke 4 5 0x61d951ea294d70c396935d6d)
(ke 5 7 0x4e8b68c554c2624e93e7589896d0f2618b68c50ad9862a6b687595b27c9d35cbf))))
(br 169
(br 180
(ke 5 5 0x15d32aae8f52346f4b695a15a11a60995634cbb1a6853f574714aeada61ccd)
(br 195
(ke 0 0 0x0)
(br 182
(br 200
(ke 5 6 0x63c63468b7a5f93a35cbf0eb63d6b1de63d6766417e758b73364d8cb35d6f1bd33217e25cd71933353f)
(ke 4 3 0x5bcc56b4bf0c10d7274cd))
(ke 4 5 0x306c699a6b5315e4c2b361834ed71))))
(br 171
(br 97
(ke 4 5 0xae935574bf5b44eca3664668b387786f334c1)
(br 157
(ke 5 8 0x569c6b696232251858ace2e25a5711ae2ccae9671711dec8ada668c885e49d19a18aae93e2c4bf)
(ke 3 3 0x162335952fd6d)))
(ke 5 7 0x26235c66827ccd0d72c56b25e1715b428c5f88d66d3f60c2f6cdb1e66aba2da17d30d5d59d3b))))
(br 107
(br 95
(br 173
(ke 3 3 0x664b566c4e969)
(br 181
(ke 4 4 0x3f4aea6ac898aa687baae16f64553)
(ke 5 8 0xa68ccaae54d9b15d17728d572745dd5304e98ab385b49d5fd3b15d2a65bc8b)))
(ke 5 9 0x1822ee5b58b55ca695b66c56c9727cb7855cc10be98a15b2746084e96e58afe2d666c535835bc6f))
(br 104
(br 78
(ke 5 6 0x15b4ecc6b22a9ada31aae85bd6d5344bc19c388a92fd77)
(br 98
(ke 3 2 0x5fa9a1648b)
(br 102
(ke 4 3 0x815cca53bcb32ce408a52fcb7)
(ke 5 10 0xb694a1eea296d177295672b61eeab91a574152294469eea685bc8725e5dcad))))
(br 99
(ke 2 1 0x5acf7)
(br 102
(br 82
(ke 4 5 0xa2a8a54c55d9b5c4a6973)
(br 181
(ke 3 3 0x514ae8c8aa61ee5754d)
(br 64
(ke 4 6 0x59cad95d1ee53459cad94d2a6458bd95d1535b49d)
(ke 5 6 0x2345b97e5cd672b655d7116d66d572de5dc23460d732dd5d))))
(ke 3 3 0x45a9a9789d)))))))))

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H1_R1_H3

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H1_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H1_R1.H3 := by
  intro c hex hav
  obtain ⟨s, hm, hr, hb⟩ := hex
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cube0_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube1_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube2_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube3_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube4_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube5_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube6_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube7_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube8_ c (not_goal hav) (factMask hr) (factMask hb)
