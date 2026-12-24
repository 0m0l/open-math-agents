import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H2_R1_H4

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
private theorem cube0_ : ClosedState 279 (0x1024000d00000000000000000000000000000000, 0x205a003200000000000000000000000000000000) :=
(br 172
(br 102
(br 174
(br 112
(br 203
(ke 5 6 0xd39775cc37a55aca15662c2ad7368455d8504d857aee43857a6e58d9d)
(br 206
(ke 5 8 0xcdb529baee62c70cbbae637ebf8478b7b86e095f1c333258d83)
(ke 4 5 0xb29851fce09a959421eb2b0a558c29731732ada1)))
(br 119
(br 203
(br 169
(ke 4 4 0x9d34cb1850b323ad9913a5dcc1)
(ke 5 7 0x15f0c3336e79a319b186639933046193ace8d7ac626ecc86753718eb9aee0cf284f3))
(br 206
(ke 5 9 0x79ade336ab9732fe26ebb84e830c7997a5098e19169d631a105d986b78f209d34d5f)
(br 96
(ke 5 7 0x4dca98ab8b1aca478b998ab19532ee336ab97b2e657d8b)
(ke 5 8 0xc29572ee142665650f35bc6457b2fe2a631d73079b226158b))))
(br 175
(ke 4 4 0xbaafe6993a34d9d3d4674db)
(br 203
(ke 5 6 0x30c7987b972ce91e758478b93ccb70eb0d92ca7998a19e45c2ac5e8cf3ccd3)
(ke 5 6 0x1772dc7f9d63cd993227ab3a79ade2debf8b2ace5ecd3)))))
(br 206
(br 175
(ke 5 8 0xc12ea52c5dc61ade18326d1b0c334cb18b78ef23446c46d751771e62eebab3e58c81)
(br 119
(br 203
(br 80
(ke 4 7 0x16f63c5bd7730c8b86bd633fc4ccc7aa61534ccf3)
(br 98
(ke 2 1 0x2bc81)
(br 62
(ke 5 8 0x1632de31c7f861b321e64095308309d43d77034c8930c2bd771733cd21)
(ke 5 8 0x16e9b9122f417a9b9362ca13a5eaa6b48b4b022c6ba8146cd9e6b785bd8f15e1e654c5b5dc8f))))
(br 169
(ke 4 6 0x2f5372d216555d852ee4796f)
(br 183
(ke 5 6 0xc322e30218e61b3634666cc8b1e3360bd66d813cccd9a319b64dc12c63cd77)
(ke 5 8 0x18b594c0a6e63c18631d6918f595570b2a6eb98b2afe14e33c4dcb18b198e5d9a11ee6fd77))))
(br 98
(br 203
(ke 4 5 0x13e31c659c23ac364509e640921)
(br 144
(ke 0 0 0x0)
(br 44
(ke 4 3 0x9f19e5bd6527ccb0e128599)
(br 64
(ke 5 9 0x3323645f9652cc285991962ac664c195e7085b8479b616e11e6db327584dccc9695dcf3)
(ke 3 2 0x1e4609d6304a1)))))
(br 105
(br 112
(ke 3 3 0xb2578ab6642cc91)
(ke 5 9 0x23c63c8923cc319e1e4f508511227411e4e9991e4db0910f27985e830d531532f48f0f32ad97))
(br 112
(br 80
(br 64
(ke 4 9 0x18326665cb3b2615ecf9990cda6eb78598af52dc1)
(br 44
(ke 4 5 0xd089263986c08b796616631cab0c365d99)
(ke 5 8 0x11e2fec087913770464cccb3261b9e156228adb02b982ccc759c302ccaee11a5dc6199758d85)))
(br 72
(ke 4 5 0xa7156429576645f8408e0999594b3)
(ke 5 7 0x1562150f16646cb196f32c5786586fc59059196a9b32409772c61e4cc859614a5)))
(ke 5 6 0xb189d17a136408fa1e6479b213629c102b488d23ceb))))))
(br 222
(br 119
(br 98
(ke 4 3 0x36921197204cbaa631d7f)
(br 215
(ke 5 6 0x5ccb78b9b2eb197f0c75cd6513e1971f4b7aee0a165d53)
(br 80
(ke 5 7 0x32acb8b2b32644c286159754cb2b0a65d6560465d752de2a6bf854d6f645c1)
(ke 4 5 0x6cd812ea5dc31ea98b297755d8517716f55d91))))
(br 98
(br 178
(ke 5 10 0x1736643e2ccb669b99b1025a4a59572de665c11371566646648165c2dd21)
(ke 4 5 0xcb8c79022425cd9b2a6408a992165d95))
(br 112
(br 194
(ke 5 7 0x177284c363cbbb6665c58cabaa62ae2b6bbb8232ed7863d9b1b35cd67)
(ke 5 7 0x7042a6b79732041662ac6d1992049133220456c8f32e56859d99366bf99919956dc10654817059728565))
(br 203
(ke 5 7 0x1e6b385bd670b93b4bd0799726c91e5b8a10b2ab634c9b)
(ke 5 6 0x30c2cc47972b2859d5b54cdb0b4ab630ab39730bd5bcf3)))))
(br 238
(br 178
(br 93
(ke 5 8 0x17ab39972e6304ef18abb983664b48584ef64c1fe2dceb1613bd7b)
(br 71
(ke 5 6 0x2ee60c60d992ce2ea112cc870b06cbacecbb5e73d7752c1a660aae2aeb48ab8778e16bc6bd6764d85)
(ke 5 8 0xb4b1e59c5196713eccb66304384ab6bc6647046bd990ab6e49bb0a5082359931597)))
(br 194
(br 179
(ke 4 5 0xeb5ecb73d5616fc798c334c54c55daf0c75cce1)
(ke 5 6 0xba9771ea55c7047096630670aee2eecb869b2e478e154daf0f317719754c205993bc5ccad977384a1))
(br 218
(ke 3 3 0x54d7317f5d46fd99)
(br 202
(ke 5 7 0x5eb7e186e9ae6909af08daf65d5c10e9ae6cc833270b065fd53)
(ke 5 6 0x17b1deb98779021a16bcbd1a12b6e083d59918f5dd97)))))
(br 230
(br 186
(br 98
(ke 4 4 0x5bdb956d8f102b2b821d166597)
(br 203
(ke 4 4 0x30a5958b704cc8cc965305c118f6148f)
(br 175
(ke 2 1 0x5bdc1)
(ke 5 7 0x5bc62cc2b1e3822bcc17046097ac58b2860ade509de2e65fc284ef099b1e5dd8b6cc2b6bb9b331e66d7b))))
(br 178
(br 189
(ke 4 6 0x30c5dd8f236768e12ac3b51719b3fc34cf3)
(br 183
(ke 5 6 0x65cca868dcf68466ccb8bfb02c08f33521ded18d362dc1)
(br 192
(ke 5 6 0x37e5dcc799b1af3ccb1b16315970a11632cc628a5b16d98cb8d1a961a63155b0d355dc1)
(ke 3 3 0x17ad49ded9ac665d85))))
(br 218
(ke 5 6 0x5ecad5ccb795f29c57cc297b2cc2a6c291e242204c5)
(br 194
(ke 5 6 0x177684e09b317754cbb9422a6c5b2e1a15dc999bf5ec0c0aee704e12855b)
(br 192
(ke 4 4 0x5cda10c35bc284ccab638248597)
(ke 5 7 0x65d9f5cc5ed6333215768458d9762c55ccb9992b6bf8fa8af8e105097a619996856f))))))
(br 204
(ke 4 8 0x32e11a3bc5db6a7057b32e225650e1655ed)
(ke 5 7 0x1e4ba86a553316ba8e25941dee885d491595c111b048abe619537f4bd)))))))
(br 108
(br 158
(br 112
(br 82
(ke 4 5 0xf91724a8f9154c2858cc71bd2cc6d)
(br 54
(ke 5 7 0x12a3126955b12a6158115e618c498111e59cbf060561254604c294239cb3)
(br 74
(ke 5 8 0x654ce98531233a614c4b860c7186deb2e3065ecb098569416f2ce2e5e96f4c2b020c2ac66248f1162bd5d)
(ke 4 6 0x1ce2dc8118e574a107f102694b9))))
(br 105
(br 94
(ke 4 4 0x738eb13611e4e93661830da515d624b9)
(br 124
(ke 4 6 0x1262dc65d8b11e4e96105d9972542549d5bcc3)
(br 194
(ke 4 4 0x2e986274174599720c327499)
(ke 5 8 0x54c54ccf0a308a62c8f2ce2e9864a83cc952641e64a8c48952e47d09509326c9d))))
(br 175
(ke 5 8 0x18e58c58cb30f92ec31cc106093a5bd6325c3050f1762c60e26098e61827595312304b9)
(br 91
(br 177
(ke 5 7 0x306cb8cbaee30c65c9b9f25849baee69c3e59730630da5)
(br 174
(ke 4 6 0x624cb9672fe60c2ec5dd975bc3057b)
(ke 5 7 0x7984dad2275972bd6f3e4d28bb8c5acec28c284093a16f2bcf95ec3ac3dc6090a274bd)))
(ke 5 7 0x15b46ccf2bd375dc575530b35ec54c5dd7b2c6c58ce84e95323c5dcae97b28597)))))
(br 174
(br 115
(ke 5 7 0xcbaae45a6e32ea9855d5334c68cc995e2a6314c10699722bc9d)
(br 71
(br 171
(ke 4 5 0x54d852a6698699c2342afb1618626d91)
(br 175
(ke 4 4 0xd3674e134c2e4f35bc67563)
(br 112
(ke 4 4 0xd334d9d59ca98b28ceb2e60d63)
(br 206
(br 98
(ke 3 3 0xf35bca99d60f35bcc3)
(ke 5 7 0x62cb195313617726cb793ac485dca9936cb89b8c5ace60c3d4578c30c31e6cbade58cb7))
(ke 4 6 0xbb96f624625650d365c594b196e352624c5)))))
(br 93
(ke 4 6 0x186b1abe285772dc30cc54dc16e5098e0c5174b9)
(br 203
(br 98
(ke 5 5 0x102274c595e79875aa61ee3ac594f32e425c4e84ea6e2bcc3)
(br 80
(ke 5 8 0x15e6748118e2bcb70e107d1fcb909d0a6618578b92542dcc1)
(ke 5 7 0xaf2bc9d12a7a8e103cc9d62cc30af196b386985b862da138434cf31f4b9)))
(ke 5 8 0x1e6b79533ac57c7589b30c43c9d2dc608afac6ab97b2c65fc5fd8326c2a64e9a67a82e4d318958ce1)))))
(br 94
(br 222
(br 105
(ke 5 9 0x59ce756cab89b2c65c865cb954cb784d85f98a2a656cb191e13ab39861915bcaf)
(br 91
(ke 5 6 0x11b2de329226296711b2042cc5dade7598abbab62b6b78b32c659cb9)
(br 98
(br 203
(ke 5 6 0x2bc758579ce0de12ebf96f1bd3709b8de5c9861d658d53)
(ke 5 8 0x2b65fac617eb99862b61bc739721d62e5670498c31ce75afe06f3cd6f0c31e639caf))
(ke 3 3 0xe2478ce8fa2c654cb3))))
(br 92
(ke 4 8 0x34c699a62eb0a4e88112a21427442842b4a598c5)
(br 97
(br 98
(ke 4 7 0xde5d4690d23788a2ee249a112e4e84e97f1b5cd)
(ke 5 4 0xc5ade59abe58cb362c3891e4d83eaea4d82249b2759d))
(br 117
(ke 5 6 0x166674698b1b022951b1a5204b706d1ce6748114aba98a0a531553)
(ke 4 5 0x9b99e2dc519ee3167998a32e63c799a633a274e7)))))
(br 97
(br 98
(ke 4 9 0x5092a1464cc6f15e0f426cd317e34837977124f9)
(br 74
(ke 4 7 0x5fcb3b0265c58ccb91e5bcd309b69434d5f)
(br 144
(ke 3 4 0x163604b79632dc26cd3)
(ke 5 9 0x1a618e508f302845d0914cc698c0a3658c511f44496e7c82b6af8d318f4cc5fd633e49b))))
(br 87
(ke 5 10 0xa08799f25b8b79e64847c96e1f252aee1e64985b93e1268b8e7)
(ke 5 6 0x2be26c6085bd5f1a659a365a460d6311b57c5a50f0f95bcb7))))))
(br 112
(br 123
(br 103
(br 72
(ke 4 6 0x59aae408599f2156bb95a34a4682945991a3159d)
(ke 5 6 0x15e0a31b4ad057b0a30a52a7a28c57942146568a55f428465cab1971972ac850ab2e55d))
(br 109
(ke 4 4 0x5f46d57434c8d15d2141b4ad)
(ke 5 7 0xad15d0ab214559460da5989e85c9ea28c9f31c28c31e368ae90a558b32fd77)))
(br 117
(br 54
(br 87
(ke 4 5 0x3145698617e30d3d0c539c39d5d)
(br 98
(ke 5 6 0xde9466d85f8ad30c32eb9aba07930c2855d5f422ce7)
(br 97
(ke 4 4 0x63afa12aae851847916568b3)
(ke 5 8 0xd295a2a6c299956ca108b39c15a508a532c32cb796619754c9e97d0db294c7))))
(br 72
(ke 5 10 0x56c9e8952fc6389e98631446830c8d18ace855c4998a768478a998e09a628468c539d5d)
(br 86
(ke 3 6 0xd29952b65f902de8b9)
(ke 5 9 0x1666945284a9a523450a7a5f43322c88f14a7686644a9a53b4c50578db16e1b6638b28e72e55d0c73b485))))
(br 105
(ke 5 8 0x1a510a34a54caf85ec8d615732be54c2cce71a95955d15d1532ca4a9855f437a3e88d214b9)
(br 99
(br 66
(ke 4 4 0x32d99684a11e45dc8f0af65d5d)
(br 72
(ke 4 7 0xc523658cc3236b994255c314af5744f4a5)
(br 174
(ke 5 7 0x7f12a5941f41c4d092a614cc8f2266e18ccb2e3694217f1e4c5)
(ke 5 8 0x1f476b4a1dade85285ecd29976657d181594c497d28460585165264284954f46d))))
(ke 4 6 0x172bb99eae8ad0be8cf59ccb036aba2b4c3)))))
(br 96
(br 105
(br 122
(br 86
(ke 1 0 0x69)
(br 158
(ke 5 9 0x19e2acf92fed4ade674b392a2f425457c62c5126c9d30c214e71912fe62d53)
(br 174
(ke 4 4 0x32e618cf1ce6797ab798b0b35fd53)
(ke 5 9 0x25439c23cc30c2aeaa993a06192ad29752ea57d1b136b496f2fe618e70ee95b614bf96f18565d532759d))))
(br 117
(ke 5 8 0xc60a323455c23d8f2b45e9861815fc24c56aae30c3495a5f58f1812f4db08d2dc15a5c85688d23ce7)
(br 77
(ke 4 8 0x67176244bd0ab2345682ec3588f2f49d3bc594b9)
(br 72
(ke 5 9 0x4e84e85e8890bd2559d09d1c44a8892f58b3bc46862cef2b4c3)
(ke 5 9 0x2f4a315629c23c9515a11e2f49d3bc234b904795a15723c448ad2742744f4be91e314598ad2e4e7)))))
(br 109
(br 117
(br 154
(ke 4 5 0x18155cad9ce614c0ace18e59d730bd1675cd83)
(br 119
(ke 4 5 0x3597a0ad55c8f047aca50977296b297316155cbb)
(ke 5 7 0xed15a5f456da130618aadaee13e31411e629ceb39570bd16760c3155b63da5)))
(br 127
(ke 2 2 0x176b191b)
(ke 5 8 0x2ba234f721e5b82e4c1a1e9a85d9de17231cc30b35850f236af89e97d26a314a510f0f72e49b)))
(br 115
(br 98
(ke 4 6 0x2342fcb32c25f48f08d2e4eb0468b93acaf)
(ke 5 9 0x5582ad3543c4d43acc9aa63fd3513543d670bb10f4d4b30ff3bc2fa878ff57ccb))
(br 117
(ke 5 7 0x1de26ab38c359c285631675bcff0b799b386b7a6a7f96631e33ab38b79dea98c5)
(ke 5 8 0xb2865b321965e846a6a1966289a8ab2362ce659860ab1932ca7fac658cbb0ad55cc3484cf18a31cef)))))
(br 94
(br 105
(br 72
(br 117
(ke 4 3 0x59ce70b93cc3f97239d53)
(br 92
(ke 5 7 0x39caf9ce478cf1672a6878b7865cb3b4e73aba2b6468f7)
(br 115
(ke 2 2 0x13aa98ab)
(ke 5 9 0xb798613a2bcc508f26c3163164d8c515318b55d913162756f23c275610ceb0213a1ac8f31c5bcab30cef))))
(br 78
(br 77
(ke 5 7 0x316314b917616656ce718f65cadaa657c2be56d8f2e415362cb955c8f0ad91e2cc71)
(br 97
(ke 4 8 0x71167172ab95b2c659c8f1572ce2fc7161459c89)
(ke 5 8 0x798e72e4b1b0a11e2f87987995e3482e4e721c12c2c647b0a2a62f85c90e2bcf5)))
(br 66
(ke 5 7 0x62cb18c59e62bc54c67972584e721c1665c98b26c2ce2ccb92a639ceb)
(ke 4 5 0x32ea98c715618a2ba3e9721ce3ccaf))))
(br 109
(br 123
(ke 5 9 0xc50a33862ec6d18e31e4789b9de4e8c716527a369ea09d624a51a505b91e3123f84798a4e9721724d485)
(br 93
(ke 4 6 0x1de21487877ac62c69088793a0c357d1b)
(ke 5 9 0x58c8d8b18ad9de3156318e46c6d135214eb18127a23c5d55b27460cad91b18e2750f)))
(br 115
(ke 5 7 0x18615e6287f9751532fc812bc26d754dc5c98a7590f)
(br 118
(ke 4 5 0x17218e8d84288559c629d6274cb)
(ke 5 10 0x28c08d9425b96f59d5b3fc31e50aa61fe234b31b41fe166a9a6a33a0fe5996e4282de408da629d6274cb)))))
(br 98
(br 87
(br 105
(ke 5 6 0x15d15a7387391a16139c23c9a8f246b1e618cf05bd8f274f3)
(ke 5 6 0x2345dd3717258430c1b55d0814dce72b42dc7391a758cf))
(br 117
(br 190
(ke 5 7 0x3922557f1b60fe528da54cbf8f22645c86cc6d20599)
(br 86
(ke 4 5 0x9a839c811ce56c6d66436ca98cb485bd)
(ke 5 7 0xb78f20f2d28b28cb1fc9b8bfaa673aba0ba89a7392204511acc89110236831c3f88f1ce3c854c8b244ed)))
(br 123
(ke 2 2 0x9d574db)
(br 99
(ke 1 0 0xed)
(br 105
(ke 5 7 0x911ce2acbf9ce33cb90558e76748d07989b5757d15a0ef55c26ce70e72e49d)
(ke 4 4 0x5d4e71862c2778274c316546cdb))))))
(br 86
(ke 4 6 0x3c9b646d6719e32cc709a9b6166659d6768d3)
(br 174
(ke 5 6 0xbb274639b633c3ac579ce0850e7274596143a8c590a2748f073ace19eb795f2ccd3)
(ke 5 8 0x10a695992f6254c70c70bb36d0f09a9b632ceb3b46942548d10a6984a836d0f3b4254d32746657d)))))))))
(br 177
(br 160
(br 118
(br 120
(ke 2 1 0x57ccb)
(br 93
(ke 3 3 0x32d77196758cf)
(ke 5 9 0x2e4cb0b918ab28c48e132cc48b729432cb298a7586397a2745942f4eb0eb624a31731793aca9)))
(br 94
(br 117
(br 109
(ke 4 7 0xceaa654c8126e3661fcb96acad8d9aca11b62583)
(ke 5 7 0x186d98a996f14a56cc3624294a9926c78d28c197232c6986958363cb7))
(br 122
(ke 5 7 0xc35bc59cb9316d596954d8f0b913a5b9a618b34cdb)
(ke 5 8 0x15f18a294624a316634a6d8cb2dc6945b99731e679ee31e1b65c9a609123cef)))
(br 206
(br 108
(ke 3 3 0x3d465cc363d8b5a4f9)
(ke 5 9 0x2d278812ab296a7097731e2dccb0b73142a4c33ac4e8bc8f10f531e4e9a61d6274db))
(ke 4 6 0x3ac63d736b5653ace11e20e112ad68a934cad))))
(br 139
(br 169
(ke 5 8 0xb55f461ccd0beaae698d9384364f10499a6334ef0cd15733ced)
(ke 5 8 0x1e2334778d931c678d90c75f457c36d65334e115f2fa698bc835669986be8be86caf2bb869acaab95d))
(br 169
(br 203
(br 174
(ke 4 5 0x6784996ab28cf38435a624ef0b9384cb)
(br 180
(ke 5 7 0x674f51de3ac618bd34c2b4cf1af18a7785e867aceceb1e19632a67430d6563ccd07599a33cff)
(br 105
(ke 4 8 0x1de61c61d5f2fe63cc88bcb1261493)
(br 178
(ke 5 6 0xa3334cf0c39da638384c799e6c86bccb3ac12e31d5f1fe3b4c3)
(br 206
(ke 5 7 0x519af296d99961fe7581c2659fe6386cd5f30c32c32ceb18633ced)
(ke 5 8 0xd98755b31ab19e9b8c7386d9b7a35655ced65432c18e7087f99a7a8cf0cd365ad))))))
(br 175
(br 105
(br 73
(ke 5 5 0xf130cbe92a2a45f55d3857930e6745a58b18b624f5)
(ke 5 7 0x17d17d30c33ac78b297d62cbc99e17abe99d0f5645ab0f50b933c33ce15e4db17917d6456f))
(br 108
(ke 5 7 0x17911625cc309331cbcafe674c898f14a678e11ea3f8cd04792633cc714a25cdb)
(br 120
(ke 3 2 0x6698e22ccf)
(ke 5 8 0x1da66819ebc96a708cb1b635a6d8ed1c2bc87ab3a366bc9c23d461ced1891c26daca5bcc7))))
(br 196
(br 82
(ke 4 5 0x1da638be9e27a8cb2de65afa17ec79d60eb2f4d9)
(br 71
(ke 5 11 0x2d2c58c597a274629de618b963cd30c796a31ce10c518f384769d613a574d9)
(br 199
(ke 4 4 0x1e23ac759c2d68d69b217d6b4d3)
(ke 5 8 0xc39bd6b4cf5bcef30c5c8e15f431c365ad36c32c678d698e768708cb0e16b4ff))))
(br 217
(br 119
(ke 5 10 0x4ccc308731ece986314ceb1e4997917f19d63d5705a926c39a612630e999961ea3fc6198e11e3c4cf)
(br 112
(ke 5 8 0x24cd317935abcace63c30abcaee1a6be99e17d33d7f0b298e3acff)
(ke 5 7 0xbe878af261c4797f27a678870cf55c59c8f30e1e221c24cbe8b49853d48f63cd3)))
(br 105
(ke 5 9 0x33cc39de0f2bf9b60f512ebab3a09d30d7d30e73c6298b3bd8f)
(br 119
(ke 5 7 0x31e55c6384794632cff1da36ccd0bd31e10e2ee7f9961fe61870afa0a31fc2f49336ceb)
(ke 5 7 0xcd36cd916a17e3fceb0d930ab087f36c24cc71861d632cff19ebc86c85a8cd3fd5d)))))))
(br 175
(br 105
(br 112
(ke 5 6 0x4f4b92ca479575f416ad6af20955f4c70db2fa6255d)
(br 122
(ke 4 7 0x9313d35a6184c95d6a58b18e5bd6516f3e431d89)
(ke 5 9 0x31ccaaae3157d1f23643656f30c5c82fa589ad24c668ab8d930cf1)))
(br 108
(br 97
(ke 4 5 0x16ab2a7a2ae25d9d0e131c6755d)
(ke 5 8 0x1962e53d13a6d8ae99e7a89e94a0db116678b296e66808b63ccf0cd2ba6d89f96eb286b4cd5e4e1))
(br 112
(ke 3 4 0x5f4b298e2ca6d8cb)
(br 120
(ke 4 7 0x1725744599e3141626798e33455cc3)
(br 118
(ke 4 4 0x16536c2e4cb16519e638cd)
(ke 5 10 0x5b8ff18632c5089d186668669fe5f4334b90cd46c334618b92366085757931cdb))))))
(br 127
(ke 4 6 0xef0cd384bd98930e5b8c317636cb486d8c761d5b)
(br 109
(br 199
(ke 2 2 0x3bcd9989)
(br 187
(ke 4 6 0x19a18e66936638a333c73d7f3844dcef)
(ke 5 6 0x3ada71a631cbb2fe60c69c5ca7ec48be9de27e52cd798715b69db3)))
(br 91
(ke 4 7 0x709770d92e68d98763ccc8679834dd5b)
(ke 5 9 0xbbafa1725f58f1573b45cc18ebb9c2a5869b1e55db31571de6257d14b3b4cf))))))))
(br 127
(br 169
(br 117
(br 112
(ke 5 8 0x4285699ab28c70ca965284bf166b78bf043aded79972ce17ebb99608b2fce7)
(br 119
(ke 4 5 0xbaaeab28bd18e165334334bd3045dccb)
(ke 5 7 0x6bc538c31af30432cc70db09b0a9654cb6245dc304e70c15dc5858f2cc2f4609955e464d6732d35)))
(br 141
(br 112
(ke 5 8 0xb28af92667857cb3142668588a119728ccb066af22cc634b32f235abbaba59cf519b2be61d65187284c7)
(ke 5 8 0xed1972a4654c78488c726c3f83fb52654cb16f0c1634cf3b42f2638a936d5f))
(ke 5 9 0x3bc304c48caa6a65ccf1c216638461a660b2abe6d8669da041986c996f32e51987334659de384c7)))
(br 173
(br 112
(ke 5 7 0x2fc2824998e2be668594c717e1ce49b1e59cbb99675933)
(br 109
(ke 3 3 0x15f31c9a9772f4eb)
(br 115
(ke 3 4 0xb763cbba6a306c397b)
(br 117
(ke 4 3 0x5bb2e5059566d774d4cb)
(ke 5 6 0x182196458c757cc1abe2be5d8b397931c4997918e8d99e76830c284f157ccd)))))
(br 174
(ke 5 10 0x31c5f85f9d65a9c23123bcbd97a30466aca4d43855f)
(br 175
(br 159
(ke 4 6 0xbd2ec595692ca6d99a19a638599ce09331ce1)
(ke 5 10 0x1651793c436660d8732c619e236c32d1b19a5d8384658f5504c7))
(ke 4 5 0x1e65999a36c19676a8216659c2d4634eb504e1)))))
(br 117
(br 160
(br 187
(br 118
(ke 5 9 0x2ea7a8e756c4f9535e4cb0cb5bc5d43859959c6656101e45688538599594176ba8912f42f4a9)
(br 94
(ke 3 4 0x18ab08d5aa65bc5bd5b)
(ke 5 7 0x3c59d32c32c674c30a936ce12342366f5796655b2ce59456c3c862a361b36357554cad)))
(br 197
(ke 5 8 0xb79a52f42b4b097f0d33cd4b0f31ad585671ab1b318f6b4ad31a3b4c48c5356ba8ef1ab34cbd54c5bd65)
(br 202
(br 169
(ke 5 8 0xde9732b4b49750c35bc15a3158f13539c2b4a5634584a91b25fcc189bb56ba96918f5bcbd)
(ke 5 7 0x1a12f42f5730628619c2468e08c518f5e4ad46cbf86da6e58436cc72f55b0f30f356d6f))
(ke 2 2 0x2f24d55b))))
(br 154
(br 169
(br 187
(br 96
(ke 4 7 0x13e21ccb294538b313e2d4e77443d499)
(br 60
(ke 4 6 0x1cebe9af5f5735e4c2b3258432d75)
(ke 5 5 0xd58cb31eab9c2c7865ae61967ab32122122ba867314ad8e12d4e7)))
(ke 5 8 0x62d750caaeab08d33325d5955e43562958b5ccc7afaab863d8b65c2fa4789f59c5e4614d30875d56f))
(br 171
(br 190
(ke 5 6 0x17318247b362f42f4b91953360d363d8b1731ab62d7730c17a5c8ceb56654e7)
(ke 4 5 0xc58458c0982768c32c233ab9aee62d5d))
(br 174
(ke 3 2 0x2de5cc5cd9f)
(br 176
(ke 2 1 0x5e4bd)
(ke 5 8 0x2ea63d951ab2ea3c42f2738c699d5cd992debb8604638f13161e63665c8c1604e75f5670cb5bd4b)))))
(br 178
(br 187
(br 173
(ke 5 8 0x236878c311e11ec78d59465b8f31cf30c63b2e26ebd85b9730db13e51823c7930ce1)
(ke 5 7 0x30c6d9a12f66cd7d2de1b6c5aae19b30d610c185d89f6ccdb1de3cd4b))
(br 192
(br 171
(ke 5 7 0x34c346708c7b263bc5f4c79a66d8698739996ccbe98d70459cc52f63bc5f4e163cc3)
(br 165
(ke 5 7 0x26edf8b38d369c166bd8315a759ce70c560cc597a36c6846d98a5f418ad0ade3b4f3)
(br 193
(ke 3 5 0x65cb499b2c2ad8e1)
(br 176
(ke 4 5 0x5ecad9ce5fc3155b2ced986d95b1da5f4e1)
(ke 5 5 0x315ad63cb39976646b5a363dbf2dd9731e7999731e798c36cd37)))))
(br 197
(br 169
(br 119
(ke 4 4 0x4a9ad63cd319d5d436cc1)
(ke 5 10 0x21e19a6746b5b32fa47b1e14ebf9a61ab34d890cc98f27c664698d78ccaaec791e7081a6b499963d97))
(ke 5 10 0xd923c6cce99d74dc73c8f30c73da363d573062f679869cb39b627d4b))
(br 169
(br 203
(ke 3 3 0x6dd8f55cd596f)
(ke 5 5 0x384b3335372aed98cd5fcab9b66b5b31a6d69c23bd8f1570815fccc9c25d58f15734ce7))
(br 183
(ke 0 0 0x0)
(br 171
(ke 4 4 0x9f3148117a7385858f18566cdb)
(ke 5 8 0x2e616639c3157331ed98f34fd3f332c19993829fb36336d398f0b731e69d9717319963cba97b4dd5b)))))))
(br 187
(br 112
(ke 5 9 0xd98a50a5674ae8ab9b619676876ac2cc839cb50c318e65c1fc4f9963cafa0c343d1b)
(br 119
(ke 4 4 0x4f975334be98630c628f2304db)
(br 98
(ke 5 9 0x32e366b9ba2bc99511b624b095d1b318936c6cd8f5d42decb8cc8c139d7d)
(ke 4 5 0x2fe2966598f2de10f2e68d94a36cbe8ed5d589))))
(br 202
(br 105
(br 199
(ke 5 9 0x17a6746698d5a465c2f569157645792e62d2b78255971912a57d0a90692b575)
(ke 5 7 0xb4b5e5f4c5af25cd612ea56c6cc932fabf85fd7d65c6756f))
(br 119
(ke 3 2 0x5f4ba98f5d4cd)
(br 186
(ke 3 4 0x6f5fc63d0f315b3)
(br 196
(ke 2 1 0xbf96f)
(br 180
(ke 3 3 0x63cdeb1e46cc5)
(br 190
(ke 3 2 0x628e15bd97)
(ke 5 9 0x6657f38421ec797f1570a9634b78ed6bd571cee78abb662e6c7b32708b98c78c317321d6f65d79)))))))
(br 119
(br 109
(ke 4 5 0x23d575cd8f55cc55a4cd5e4ba95a142608bd)
(ke 5 6 0x2c2ce8bd5a427d75102186628ad17a698c724c65c498bd1c23057d))
(br 203
(ke 3 3 0x1c22aec297d5a58f)
(br 196
(ke 4 6 0xd34ccd5b1e14e356c7a1e59c34d7f)
(br 217
(ke 5 6 0x26e7097d2ea879755d5ad2fac79a6099b5a69afe2fa5849f)
(ke 4 8 0x61417f36cd309317aba9852ce6996963dc1))))))))))
(br 122
(br 169
(br 187
(br 102
(ke 4 6 0x30e8d8c736c76abe0c343cef)
(br 109
(ke 4 6 0x2fec48e12b6c398d296af98e0e131d1b)
(br 108
(ke 4 5 0x678f318e11b65cc313ac6952bc8e10c75d4a5)
(ke 5 7 0xa58639da1753c4608ba89b0c14d50f33c2d413e8d84f94a76af22e661d5d31ce1))))
(br 197
(br 105
(br 199
(ke 5 7 0x594c49cf23c15a5ea1eba86457955c15aec849b3ab48ce9951850c319eb4aae66597)
(br 203
(ke 2 2 0x3566355f)
(br 71
(ke 5 5 0x4d45ab0e6bc9331aa5a1e5a5ab1355e4b49b6c3abe2d25e557)
(ke 5 7 0x1794d44d57f09357c29cdb1e44cc5390f06daea594ef15d17961d5f6b42fe64c931794d4cf))))
(br 109
(ke 3 6 0xae9792d2c3abe33cc7)
(ke 5 6 0x57c26c9a99e43d8f2f2619da18f28ccf3bc14a31e4db1218261cd5abe6c818eae9562cc22c664c730ce1)))
(br 188
(br 102
(ke 5 8 0x2fe274c7a1e5a4c696f2ae236d5abe15736cd30811a63b597)
(br 108
(ke 4 4 0x528c32a42a466c9b6349d)
(ke 5 7 0xdb1c217557c879da638469976f44c97a23c8d2d2d990a31a4e9720d26343848513a569a60b934cf1)))
(br 186
(ke 5 9 0x24c4e8d99523822f4ad34c638635b33641de4099a19d57cc9854a3633a23cd336c43c638879de624ed)
(ke 5 7 0x16f1a636438457ccd1b663dbd34c334d90cd1b2c6aca3662cc2cd8d19704e9525e8cd67569)))))
(br 154
(br 174
(ke 5 8 0x61972af98e2a457863972bb86d9772f45dcc10f16a433d9f)
(ke 5 6 0x508c58c70f167d670c71a631d5f52cc69a630463ab6bc957))
(br 160
(br 175
(ke 5 6 0xc743c638f1674274d30c73b409d62c62d6f34c5a434d7531cbd)
(ke 5 9 0xc58ed1890b75e4708c71e2665891c2ce8b799d34d5b0bd0bd16acead20d9384698798db62d67))
(br 175
(br 192
(br 198
(br 102
(ke 3 2 0x7452168456cb7)
(ke 5 8 0x36436d3f21e3043124e98e364db19630c568e146c62459d651b33e42ae4e9861f25958b34c46ced))
(br 214
(ke 5 6 0x18b2f4db0513342f4a5059982334ed52c5e46386c8d30c33351b0a14dd5b)
(br 102
(ke 4 5 0x6842cdd1342c59757342a59d)
(ke 5 8 0x62cd31b61521b67c88d97a654d09f2152c485bcab93a619a6ce8ba95a2362a4608c496531ced))))
(br 197
(br 174
(br 109
(ke 4 4 0x1a669a7e46cd33653f236ce8e885949768587)
(ke 5 7 0xbb18613f364b719e2ca12a6188f5946a4951ab2f66196e17b2dcf313f24cd3))
(br 180
(br 198
(ke 5 7 0xd30c316a799a6498594d333cb29952e4d084e9b26d8d096e19e364f9)
(br 102
(ke 1 0 0x1a1)
(br 109
(ke 4 5 0xd906196534cb90c71862dcd92759d)
(br 105
(ke 5 7 0x2f433d8f18924c5b8c485496e166fe972275a10b51a119d6249d2ca5e86188f3e53d)
(ke 3 4 0x9d4f4c319e13d364c7)))))
(br 196
(ke 1 0 0x165)
(br 198
(ke 4 5 0xa5126594594ed0d32ae1577056536c34da1)
(ke 5 8 0x52cbdb52b28cf34cf31b6bcb5a2ae5bcc3b3a0cd5949eb422caca991)))))
(br 187
(br 141
(ke 4 6 0x6b5b35e46cd7530cb98db)
(ke 5 8 0x79a96294f35bc6198e0b35bc1dab79868787686d8ed2e45bcc72ec1766c861ade9b85d4c314b2ccf1))
(br 202
(br 180
(ke 4 5 0x62456cd346cbd6742a4cd)
(br 178
(ke 5 9 0x1a64897a30e638f31a630d7b2ae5bccd05c91b2de669b21b32cd8d)
(ke 5 9 0xea98d0c36b51b18d55c5bc56d8d34c644804e8b5abcab635a745c11210d32f5a111b3e5750c69ad5e589)))
(br 174
(ke 4 6 0x4dc2ccc719e36c95186305a1)
(br 180
(ke 3 2 0x6751b24c46cdb)
(br 196
(ke 3 3 0x39a52cf10c346d79)
(br 200
(ke 3 2 0xd08c374579)
(br 208
(ke 3 2 0xb9aceadaae6b579)
(ke 5 9 0x1da7043824e8c118d46c2a4ceb6a31aba86593e2ed1b34e23633c364669b6a5879ade11b30cc76b579))))))))))
(br 173
(br 105
(ke 3 3 0x17959db36645e5a7)
(br 187
(ke 4 5 0x911462365a8c71ab2360e16650f65c63d7b)
(ke 5 6 0xb49676cc618c3364798e75ec2cec0b121ee1422e4619b22d4e1)))
(br 165
(ke 5 7 0x39ce116734c2ccde9872bcf362db31c262cc48ef36c39c6d82bc6c8c76cce15dc62c43c638cd5dced)
(br 159
(ke 2 1 0x34d57)
(ke 5 9 0x316b385dcb75ec3bc70b1e3b4c318e1c231cdb036c67b16c78c734d57033cef1c22d233cd363d6f))))))))
(br 112
(br 197
(br 169
(br 108
(ke 5 6 0xc3334518b361c2548f24cb09a611609f36d8763434d5d)
(br 135
(ke 5 5 0x668c398e2ba6988529c6acc30d333d5717931a1b6b283c935574a1)
(ke 5 6 0xbc8cb8930beaae478499735f4498cf55d5f0b09790b55f55763cd3)))
(br 175
(br 105
(br 108
(ke 3 2 0x2543e9b66855d)
(br 66
(ke 3 4 0x3425c8b295a3342e55d)
(ke 5 7 0xad10e5c85398e18624c8f1f2ab84fc569262fa27e4994e2cd7315731a12a5a8cd09357565)))
(br 97
(ke 4 6 0x8788f55c6691631a8d8c7)
(ke 5 7 0x284672e6678d924c12a6396e18e364499b613d31c31c54942364ae99e8d84fca1334b3)))
(br 160
(ke 3 3 0x3b5615ccd318e3b565)
(br 154
(ke 4 5 0x19e30d570cf5740a336d573dc24cae98f1672b4d3)
(br 178
(br 165
(br 109
(ke 4 6 0xb31b26690f18e306518d3)
(ke 5 7 0x1731462cc2cc45b666785697d0cf24cd305cc5198ebb956051a1e6787699a36583))
(ke 5 6 0x17b0af6846d833daf2fac79a61a631c68ca336c2e58f34c8793730d57))
(ke 3 4 0x63afa3e55715e6995d))))))
(br 187
(br 123
(br 171
(ke 3 2 0xb09614d4a3)
(br 174
(ke 3 6 0xccab6314a3594b98d9)
(ke 5 11 0x5f46d8c78d92e6ad85bb06cb8b75ccc795631a664a31662b6364518b998e6d96f2fab2961)))
(br 141
(br 87
(ke 4 7 0x408c628ccf08118e55acaa595d)
(br 108
(br 198
(ke 3 3 0x6795b0a554ccd)
(ke 5 9 0x67866946296bc96127a6796610227a5299615f2ca35a654c2aa6669b61964f4b70afab64f4c3))
(br 99
(ke 5 7 0xa315b30c5757328db356ca08beabe31aa98b9aba5085b89f16654c20c59abe4cccb)
(br 90
(ke 4 6 0x2de61aca153294cf2cc56d8f0c32dca1)
(br 84
(ke 4 5 0x18633a6595f27c5099a5f45f55d)
(ke 5 8 0x658678a333cdb43c678c356d6517b5842dc6d8b32e6af8658c3b1e58463d8554c36d5d))))))
(br 108
(ke 5 7 0x5944dcaf2c29e8db146408b089f2945b8b79572bccd0584db61d5d)
(br 135
(br 87
(ke 4 6 0x1962fa40aca55a9658433d57)
(br 60
(br 99
(ke 4 3 0x186b29b630d730a319956ccb)
(ke 5 6 0x7398ab996e1425c9b61ce19a574a130c5745bccd2fa6582e4db0cb30ca3))
(ke 5 8 0xe71732a62a6519b62b8cf284e72acb51b6332658ab95d2c254ca31530db2a6cc99a15d2cacc95331c67)))
(ke 1 0 0x18f)))))
(br 154
(ke 4 5 0x1672c23dc639862b4ce98d34c2e61b357cd35f54b)
(br 139
(ke 5 5 0x6c863d3d34c6b436d653342ccb559d4b19d0b959d5734d7d)
(br 190
(ke 5 5 0xcbacac395f584568b357d6752c32ecc8674d357d57)
(br 178
(br 118
(ke 4 4 0x9327d830cd2cc55cc318331e31ca3)
(br 109
(ke 5 8 0xb397934c10a2363495a16660ccc95631c8db6630ca13341b53d)
(br 102
(ke 4 5 0x584bc936ad8adb322c985)
(ke 5 7 0x33225431e51a1e2ae60cf704dd8f43cb52b455ccf18e498ab98612ad084dd5b2dd3d))))
(ke 4 5 0x13e66b0666b668d93f2cc31c46ccd30c334d3)))))))
(br 169
(br 119
(ke 4 7 0x27c7911e6da1e5bc63997)
(ke 5 7 0x618f3314d91973b5752f4b31e217531ccb0a536452c769e6af8a5855d5f3b4db))
(br 119
(ke 4 6 0xa329651982618f34dd4b18eb2830d5757c62d5d)
(br 175
(ke 5 9 0xa590630c6396630d65059b666588dae630e799570a517530e52cc736452c3cc31ca51866c9732ae574f1)
(ke 5 13 0x43ced1ee52cae852c43d0f19ea59da364664f3594b49972c2574ab98a0ed5957b))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube1_ : ClosedState 279 (0x25000d00000000000000000000000000000000, 0x105a003200000000000000000000000000000000) :=
(br 166
(br 127
(br 120
(br 180
(br 115
(ke 4 3 0x32cb92345c9a20b2244d5)
(br 101
(br 179
(ke 5 5 0x18f152628bd8c533430cb184e98a5c8c9186d58dfb426256d)
(ke 5 6 0x6ad9d32e30eb68cd172b998115f5b4c50c0abe58cb3))
(br 87
(ke 5 7 0x852b58f1f4314b9325872f630c60d63334ef1361a4468913540d266b022c6314cf)
(ke 4 5 0x58c30d5f3bcef32485166688d50d531573))))
(br 196
(br 115
(ke 3 3 0x27e9f8af09135499)
(ke 5 10 0xde9a26756718f58cb98d119e57833ab18fa65858ccb5b43445fc2bc6299e54b021aa33ca1))
(br 220
(ke 5 7 0x58caf0b091a5c8b0987694b908d634c506287d32c6f5912a43142b6688c516333ca90a926581)
(ke 5 7 0x37a3358f19d5b4644de8cd0c55b573042ada658628b199e5b58f1d35ccc519e5ec30d5f604314e7724b9))))
(br 117
(br 100
(br 87
(br 78
(ke 5 6 0x5a58f322306ceac65742fcc3ace2ba2ec1a46195231573)
(br 174
(ke 3 4 0x3e8b91522ca62987)
(ke 5 8 0x51c7797e1de418970ef5cc850850fa5d8b689761c0b9ad25b5a51f42a827d77214a9)))
(br 101
(ke 5 7 0xb99675a446c5cc9d67c59d5d1663f89f0a954c518d493ac383f8c19972a459cbb18757563)
(br 178
(ke 4 4 0x2f65c85b99a334b718ab196d)
(br 185
(ke 5 7 0x2c613a5b8f63bd3f1de4f85baf633ab690a13f2845983b9532d2625672a4564c5)
(ke 4 5 0x8519ab193f167312c3959)))))
(br 102
(br 172
(ke 3 3 0x142e791b5cc30d63)
(br 80
(ke 4 5 0xb8b0e4593f2a40db58ca9605b9)
(br 84
(ke 4 6 0x5ec2756927c3195361c30d6316330e52981)
(ke 5 6 0x65996594b318a408778d213e594594b70b30b759c1dcc55ccb9))))
(br 115
(ke 5 8 0x34a2741e5b92e42344eab21665cda51e42bcb9059af64ead20612e44b98961c3129f98718927499)
(br 185
(ke 5 7 0x1b9142548509762feae85daca18757458cbb0c32a4cb18919630d81)
(ke 4 5 0x9717eae8a90cb60450b0e18b5a565)))))
(br 115
(br 92
(ke 4 5 0x2e6af9832da0f2598c33157b0bb89d31533)
(ke 5 6 0x4686a93a11a6857f31262848859b863c98ab4af60915a4284488993153f))
(br 119
(br 102
(br 80
(ke 5 6 0x5d8c0a6665cceab218654ac61925ccc0a7e17f32587)
(br 84
(ke 4 3 0x5dc6930c65986b199631573)
(br 172
(ke 3 3 0xcb2e6c7a661865dd63)
(br 100
(ke 4 5 0xbdaca2cac38b2ac615ec78618bb16962d73)
(ke 5 7 0x2142bc4e84795a348af2c6ce98b0b195ec78428af5cc890ce912314cb)))))
(br 87
(ke 4 3 0xa52a4c516923c4c89d574d5)
(br 84
(ke 3 3 0x638cb3457314232cc5)
(ke 5 8 0x17319614a16523cbb3442e62cab19762744b99214a3c9761765085d93a18e658973142eca3))))
(ke 5 8 0xb48b962466952142648d561cc7049b023242345b8a1169594cd1aa9f8af)))))
(br 117
(br 108
(br 197
(br 105
(ke 5 6 0xb29662e4e71920b963c2757f36c30ebfaa60952bcc3)
(br 77
(ke 5 8 0x2bca51e627e6d94614e4e8c52bc324b35fc314c3aa61b654c9799a25e5d861cdb14a27cb9)
(br 98
(br 195
(ke 3 4 0x931b6599731b673953)
(ke 5 7 0x12f14e126578db52c4e92a4fc931862cd2f2a67389f859a5ecd8d982bce725573))
(ke 4 6 0x2ce58d632ba275891812e458cc3aa62a66256d))))
(br 179
(ke 5 9 0x18916e18a788c1afec4aee1ab58d61065d63625531632e454d6d0dcaf657559)
(br 206
(ke 5 7 0x46d5b56d5b46cbfaee2ee61b565fd63192315892c619763452cb1b12d4aa65642047889910a54d6d)
(br 233
(br 98
(ke 5 8 0xb998f16151ccb8a3ab6c082cac39b660c5852f58c2b678857589585771892e665d53)
(ke 5 7 0x2c628c5ecb9163644b72e52f1a630ed2851b12b0852aa62c61524e8b92dd810f16246255311b564a1))
(br 242
(br 98
(br 169
(ke 3 2 0x625895dc58d6d)
(ke 5 7 0x1633c4b2878ab613a3c577052da12b25cada2b62b6bba36bf94b2b61cebd9b32ee15d356c498d58d61))
(ke 5 6 0x18115966cb0b02bd8b09632a6c4854d632f62cabbb22296356bd9632ee54d6d))
(br 169
(ke 2 1 0x17758d6d)
(br 92
(ke 4 6 0x25e5cdb92c22c24085b55b6842bd59)
(ke 5 7 0xb28ad977312788c38f125eb68bd8c7b12c09a915b5b44bd636ad61))))))))
(br 100
(br 185
(br 169
(ke 2 1 0xbb96d)
(br 197
(ke 4 5 0x1b6549526195e30e4f8618873145a4ef)
(br 182
(ke 3 3 0x34a3c44c8853c59d)
(br 172
(ke 4 6 0x2ed8934a18ecb8629de34c51d7b)
(ke 5 6 0x548528b936df92dd691696f474c52b12bb816ebb90a284cd18f2ee2cda9)))))
(br 178
(ke 5 6 0x2e5892d22d25cb162d2bba3659ac662c508a99a66696d)
(br 101
(ke 5 7 0x1470a118aad8ceb0e1835645a58f59c2949d1673c45b4b94bc3c45c89d30d6316318763d53)
(br 199
(ke 5 8 0x5558c4289d09d0fa5487797b3342fab1ab23cc498b718a2da54a5e2664f858ca930caf)
(ke 5 6 0x1e66a4ac93a18b5b4ac90a5b4bb93e5ec5b4f31f456547)))))
(br 120
(br 196
(ke 4 4 0x498cb2da4998a29434c99)
(br 92
(ke 5 7 0x1a6314b89631ce698c5af6186b1af631469963605b90e718627d691b30997256d)
(ke 4 6 0x8127c618ad09139c659862d24989f14a54899)))
(br 102
(br 172
(ke 5 6 0xb697b1632f6508c32843bd8b13e1425cb0213e2c62e4b71e630ccb)
(br 180
(ke 4 3 0x2cab0996bb996b6aa631e2058b)
(br 212
(ke 4 4 0xb3274a554c314b90b9204cb)
(ke 5 8 0x1ec4f8690c096eb289f2e42e430d6332c2a4690b19520a95c58b09f0db2a581285b9))))
(br 115
(br 92
(ke 5 9 0x34265c790d31746e57b63452d6d0c0ac230ec5b4a21e2bcbfaba3022649d02558127559)
(ke 5 5 0x3c8f2b08b6aa66246058b65cbd8f24eab204eb12c585658158499))
(br 169
(ke 3 2 0x14a65926284db)
(br 109
(ke 5 8 0x34e499471ec58cc32eec085c91b0730b969c4fd1b18e498498cd9894fcc7b16b98c48a118f2e565)
(ke 5 7 0x2a4b189724d872c259c58c604a54bc4bcc311b2d2b092e25e5c861952c7866d5951ccb))))))))
(br 172
(br 102
(br 109
(ke 3 5 0x302779572748d8d3)
(ke 5 9 0xd55ec1fd4b0af34c5c4ce88f2ae619aa30caf09d34c3556362c32da717f34e62cc70af584ef))
(br 97
(br 115
(ke 5 6 0x12a4e8af0579613145c97618a2d22349d316ab95f2ce5c85c8ab344d3)
(br 121
(ke 3 3 0x364ae9b262d5f604d3)
(br 119
(ke 5 6 0xab8cbac6638315632ec31c9d18f2be2558b0e613a5daae2bcd3)
(ke 5 8 0xe633c2846c8cf2ed772f658c5d95728c364970b72bc12a33cd913a2e4d3))))
(br 87
(br 121
(ke 5 7 0x1aa6395d354bd83995d2e463c8f15d2f6b39a612e18934cbdaba6045fcbd97752cd9)
(br 119
(ke 5 6 0x699ce28e648479a2584638ae8558e734c4b86754752cd5)
(br 115
(br 105
(ke 5 7 0x25d8b62c930b95f462d7b0933554718f1a255862da12f665d6b)
(ke 5 7 0x1723064d9b25983553307b62d331566296b04d8de98aa597b60cbb))
(ke 5 11 0x1a66054709d2dc6782f6b594735426c9d08f234d515a1aa5c86c98e28e63ccb2dc354cf07f344f7))))
(br 123
(ke 5 7 0x6898b5ccdb1962ce32cd50d28bb354c5aae2da6997b6bcb382dc9f1aad298b36432c35425c9f364c5)
(br 121
(ke 4 5 0x4d847abeb891ec58aeace698c7)
(ke 5 11 0x5d91b2c66d8d91812ae68c4c8b312acf9611572f65758b0cf19f57d4b14711e3149b19f2fa62c9d39cd3))))))
(br 177
(br 102
(br 120
(br 100
(ke 3 4 0x2be34ccf1861862bcef)
(ke 5 9 0x19e0cb30c5a4cf0cf3656b097996518d22bcdc98633d690c5136204d963c33ca5))
(ke 4 6 0x1026a98661b1633cc90c958462c890db0c730ca9))
(br 92
(br 108
(ke 5 8 0x1b935e678dcad663c4bcb716536c4bc4bcc31b6c5b0232e5b5a9)
(br 106
(ke 3 3 0x9792e7b8bb)
(br 123
(ke 4 4 0x855b4db1650db33cc50b289336cd3)
(ke 5 7 0x152628b491a5b4af99e12657c6795334c24cc08bb0629262149d152284db))))
(br 120
(br 108
(ke 5 9 0x63caf89997e15e2fc5497e15257b1e5b463d5f16d14a274c96ac27426ca528c16626caf94a284cf)
(br 100
(ke 3 3 0xfadeada1de4e8a5)
(br 180
(br 73
(ke 5 9 0x589a2ce9c9372c795330657c6f56b09d17131460cb6ace2cdb3)
(ke 5 6 0x2da3722a4c513a65b1e2ee19e678c565d8f0deb1ec195e1962bd6b))
(ke 5 8 0xd2de87d0d319ec0835668afa12665869862dab3458f15f11a294c6b1e5f4a933d89))))
(ke 5 6 0x16114654c679b21766a8bb23c324c713a16934cb098a354ef))))
(br 102
(br 182
(br 121
(ke 4 5 0x1962bd9d30e6c9e2356b085a4af30e34d8b)
(ke 5 8 0xaf62cb0852861867902b48b597230caf30e10ab48b49a61866c992788db))
(br 119
(ke 5 6 0x3cd6b169186648a90a31e6c38b4992b5ad25798f30255c9d)
(ke 5 6 0xaf3c45ec5a4f335431c324c331d3326cd4a96af8c396e799b22d261cdb)))
(br 210
(ke 5 6 0x1a118a724d481523e9a67c8698b48698f155c7d3240f92a47d0c715b584990732e4d9)
(br 222
(ke 5 7 0x5ed2f2a5693c4c0b1e0af5a57705797b3c5670b3ad2cf831434cdb3e43e4d917d3bd57)
(ke 5 8 0x236628d311b365810f95ec2fa5dad21a61816ad893c46d))))))))
(br 159
(br 178
(br 177
(br 127
(ke 3 2 0x5dad26255f)
(br 109
(ke 5 8 0xb598f16d69caf97235434e57cb931c4c8a115a5d8bd18e1422da599727a8638b70a12e4598afbb65accd)
(ke 5 8 0x32434d5f0cd3bc6c8d357cb731e14b14b31cb7a5e7596b)))
(br 182
(br 196
(ke 3 3 0x1d66f46c9d6c68b5)
(br 204
(br 200
(ke 2 1 0x5ad57)
(br 127
(ke 2 2 0x37e5cd5b)
(ke 5 9 0x2e27986d9ea3ac3bc36ceb1a1166668af324324b90b336cf30364b96cce752c3ac4bcb598f67573)))
(ke 4 4 0x2dc6d869972b78cd1d66c8c9)))
(br 192
(br 127
(ke 3 3 0x33462ab6b4989)
(br 198
(ke 3 2 0xcd2e4f92b4f5)
(ke 5 8 0x1b65e856b5a0db2e4b499a1665b9693346c8c50a12ce2cd7b2ce6c9690d9314bd0bd624eb)))
(ke 5 8 0x1692de10a584eb11a6340d9584eb0b0ae63d59915f5a4cd1732c2cc8c92be66866b1a169334c48c92f4ff))))
(br 176
(br 117
(br 184
(ke 3 3 0x5d96f16d334bd)
(ke 5 6 0x5b4b3274d9624648cd06c99a668c918134c6297aa38578a34bc6698a1472f46696d62d8f))
(br 177
(ke 4 6 0x364f71e23bd2f0519de7f8db)
(ke 5 9 0x12f2d625ec5815f24c579a2b68c48c1234352609660af9325d98ac69ce0f12bc2bcef334354738db2f4ff)))
(br 151
(ke 4 5 0x668f11de16e17a649d635452ce7)
(br 175
(br 182
(ke 5 7 0x1e67c9a6126c58db3d42e4e70c0b120bb2d4609ce7f81b67a9576fccd)
(ke 5 8 0x18f0b193e644b32de59ccaad62d66d9265ac73cdb68434ce1b8ac59ea33639cc89813fd8d))
(ke 4 5 0x17a6993631cdb6842f4604699eaad963)))))
(br 163
(br 172
(br 102
(br 119
(br 203
(ke 5 8 0x28d930a35ec6a8ad1967989b89b95e51a961462dc65a66133355570a715e274d3)
(br 105
(ke 2 2 0x15eb08d5)
(br 86
(ke 4 3 0x3ba578c16958114a23dbd)
(ke 5 8 0x62c6898107fb0a23cc115e29579067982c58689816745f04e9462ae998518af52c27457b025bdcb))))
(br 121
(ke 5 8 0x354b29a610e479a61fc5789b65c2ca69af617b34d5f)
(br 117
(ke 5 7 0x34a5bc6945cb025b87f89f65ca33062cc7f85f96e11a2dd735ec2fcd3)
(br 189
(ke 3 3 0x15e354598d3)
(ke 5 8 0x3555f34cd28cf16f0af11e344d323411e699360db10e4d97a15a679a632c354af65c5bcb7)))))
(br 174
(br 117
(br 203
(ke 5 8 0x738af314314cb05b93a54cd918118a594ba9720c52a6ce9922ca54c2747f953674c1062afe2bcd3)
(br 210
(ke 4 5 0x5dcb718a34dc3099314ff2fa738b9)
(ke 5 8 0x30231617ecdb023365f4e75fcd317b2dc2f6b298109d674c5193177604ef)))
(br 87
(br 105
(ke 4 5 0x5ec5ecbf9a35f5a52f62345f4d79ce5958b)
(ke 5 7 0xe768ccf9a117b2cce717b3067b86c9e6d28658f365c60c608c918b344ef))
(br 92
(br 123
(ke 4 5 0x2fa5ed9b2fe2febe9a618555da5)
(br 115
(ke 5 6 0xc10c54cc1652cc559824b8bfafe2ccbc9675f411eaf8cf62cd3)
(ke 5 10 0x365651261fc3c85992a6991b12e2f41a66d93a7a8c1)))
(br 122
(br 105
(ke 5 8 0x1825f421c4d89d2f43045e85599ec595f2cc2cd7f0ef2ac5b8bf97a33cd50608b35fd53)
(ke 3 4 0xab304ef0b3364364b7))
(ke 0 0 0x0)))))
(br 190
(br 105
(br 117
(ke 4 5 0xad1922f45c8a98579ce4e981)
(br 122
(ke 5 7 0xc10c12f57517b326182bab8260abe65cbda966049d0e71aa2b5a5)
(br 77
(ke 4 5 0x55af67995e39c1ce5797a0b93e581)
(br 87
(ke 4 5 0x39d4b0d55ec3cd6506d13a2f4f90c917b354ef)
(ke 5 7 0x3161ce4b86958b52c694c5b022962967c82754b39cbc96724c7992e09d3e58167c57c39d9f1a52b473)))))
(br 123
(ke 4 5 0x6d8cf5bcbd9aa344b70479aa344ef)
(ke 5 7 0xc9075936609992ea5bc3257b3acb715729619232ceb3bc1923446a9de2dcaf)))
(br 206
(br 70
(ke 5 6 0x1dec998a3442bcd309b0c52bd573546887798a19934caf0eb06a95e77982a587b8579de3ad6f)
(br 78
(ke 5 7 0xc9981296699c119b32e4d87b8d31cd815dc65c970e715ea596f3acc51773acc519234c332a59825bcef)
(ke 5 9 0x891d62bc2257516f0e71aa6984dcb72de75b4a15ecb98112e244ba94b2de758d30738fa2543ac912bcc5)))
(br 222
(br 86
(ke 5 6 0x7b8479a61a6578ef09b34a4d9652eec9862877acaa58348b9604eb)
(br 165
(ke 2 2 0x1a6578eb)
(ke 5 7 0x5c9b2c09ee2f628cc51735ec255a5604eb0b9302698629332ae32e698605670815e5a50ff5ec97)))
(br 186
(ke 5 5 0x5c9b259b4a4b965315813ac244f92ca66d8134c57d6f)
(br 178
(ke 4 4 0xd3316c096f19b0b32157b)
(ke 5 6 0x18b13abd9ce36469885604b786134c7a8b79d61a6578c596f17b25c5ec853dda5))))))))
(br 174
(br 117
(br 212
(br 203
(ke 5 8 0xa9196302699722a427cbf9b22fe648548cd1962e42e4c95c47d1772fe1fe4d8bfa962bcc5)
(br 192
(ke 4 7 0xbd16e5e42e259972bd8ef1713145dca9)
(ke 5 7 0xe18c55dcc59ce5f425c57b166987398ae08d36b46b4f32e4698d939c6b473b3632666d775ec5dcef)))
(br 188
(br 192
(ke 5 7 0x70ccd8cd932594d3b822ca4c9a63bc132e2b2e15b2e5a1)
(ke 5 7 0x32e62cbd18b3045dcb93d459469577334594d08d0aeede8ea8f19a66759f))
(br 108
(ke 5 8 0x314f117b4dcb0b023cc5495e2fe628b282e4e72bcd32de27d8b1a12f669577)
(ke 5 5 0x1972ca5c99f0b962c5fd810b35ecb90a91921722bcd362dc9))))
(br 127
(br 212
(ke 5 7 0x7a9aa628f515e604f119736c1e6579333bc1729982cd33304e7)
(ke 4 7 0x7397e5499e32c6d8bd9333bc304e75e4594c9))
(br 122
(br 108
(br 91
(ke 1 0 0xd3)
(br 187
(ke 1 0 0x17b)
(br 192
(ke 2 1 0xbd95f)
(ke 5 7 0x6a8b92de26d790c893657c60abe12a678af34d8b15f1793162bcd36842a4af8c58c597b2fe6a95334da9))))
(br 188
(br 197
(ke 5 8 0x59966af8cf91e3bc579a61a61a657cb936c2e45499a1de34ccf)
(ke 4 7 0xdb15e6a9a72fa698a9054b4a1e677aee15f2e581))
(ke 5 8 0x1d11a65c4a98d29970c591e2cda10c59a613ebdb022be0d2cf8af2bec59a62be2fe13652d8b34cb36a4b9)))
(ke 4 6 0x1822bca3352324ef0579de5ecf3))))
(br 178
(br 127
(ke 5 8 0x3bccd5ecc98c99992f26685e98a32665466992bd82e4c5604eb0688c93bd6f)
(br 122
(br 108
(ke 2 2 0x2365b95f)
(br 102
(ke 4 4 0xd32f2caaf65e58b2e428581)
(ke 5 7 0x14b3e42445c9a67c85cafac0869975326c592e1bd0ef64d8b52c6f45eb02bc96f)))
(br 117
(br 192
(ke 5 5 0x17916e429792f5792366646999a1b331466d7b11b34cd9)
(ke 5 8 0x3bd4b14b62c3bd930c5b7a5ccbd52d8b2fa5caf618b1a6a599a12e26e1e6b9af617ac9b2a2ee6556f))
(ke 3 3 0x16f2962de7997b))))
(ke 5 8 0x2ee2ee55cc09de6697d05ccb72961b2c099a245952de2de52cc51a61a6372d2b025e8779815f4eb))))
(br 155
(br 172
(br 119
(br 102
(br 87
(ke 4 6 0x674892dc508bb13a3485287d13a648b0977224c3)
(br 80
(br 206
(br 93
(ke 4 5 0x14b2c66d8cf1861633fc8b)
(ke 5 10 0x182197304db08b33c63d3355c3056f1976640d245b026185ac8b19e36d630c331c5acbf))
(br 174
(ke 4 5 0x5dd7932ec0b7a182d28de89f2ca58d85)
(br 222
(ke 5 7 0x5e59530ab1aca2ca31ebc8bc986ab81fd791763057304e9861166789f19529581)
(ke 4 5 0x34ecc8c1594bc8bcb4a2c627595))))
(br 122
(ke 5 10 0x2c60c32c6cb94604e91a26cc316e5dd6313ece9764484f89d30423cad)
(ke 5 6 0x17628c33cdb1bd27c63db3182176ce8c1976ceac6b282b5655e477))))
(br 174
(br 96
(ke 5 8 0x618a133c6d0cf2541b41426792a51858cff1d66287a8e71864e8508e70e7142594c30d52bc8d)
(ke 5 8 0x771ea284c735430cc50b2992758648559aa5785b89f15662c314a315e3dcd1))
(br 190
(ke 5 7 0xc905d93a6d86199e0cf23cba94617667942324ad0f715e186b79aa11e2b4d1)
(br 206
(ke 5 6 0x618b19b6176619826798e2bc354c10bb36c9d16309d30c274eb04e9ce5798a0a15ccab85d94b2bcc9)
(ke 3 3 0xbb75cbb1a2518cf)))))
(br 175
(br 102
(ke 3 3 0xc096f19558c65d5d)
(ke 5 6 0x1b25751b0db30d7d304e715d3655717d3425bcf50f527d5d31c1b631c6a4d93d563))
(br 98
(br 102
(ke 4 4 0x36c294d9164bb8d930c30d65)
(br 174
(br 123
(ke 2 1 0x16b2e4db)
(br 117
(ke 5 8 0xc497f624b197f2dece97330233a6042e6de8ba053926bfb4ecb832edeb3a30565)
(ke 4 6 0x13315e24c9d32e5d452caf2ec52cc1)))
(br 206
(br 70
(ke 5 6 0x52cc1694e71ee0e7694eb07395e36c0af52ce73ac9d)
(br 78
(ke 5 11 0x399b23fc0492ece72bc1cec0887624478bf15e5d8b197f19754c970af2fea585d5532fe398bbade758f7)
(ke 4 5 0xd91ee28902308a11327582bce71653ac91)))
(br 222
(ke 5 7 0x2bcbb2f42f46d9ee58cbd14b59456d750db60465ca59ce7587b8ba8c49975cceb17539c9d)
(ke 5 7 0x27da5172308d90da7b9630bb27431e54ceb0bb39d75)))))
(br 91
(br 210
(ke 5 6 0xf52ea43cc7ae65dceb1732eeae82ccd11aa1d666a661123e4334f30cd3ad6f)
(br 196
(br 174
(ke 4 5 0xb78db1ce1ce6a8579a21d633a3ad6316b2bcd9)
(ke 5 6 0x60c3d4bb17f274d96042c66cb321b23cc33a3649d3ad6f1cd17d5bd75))
(br 183
(ke 4 4 0x31d7730cf50ceaee758758618a1364f3)
(ke 5 6 0xaf5f4af604cea662662e675aba2ee31e99aea17630c2ecae9aa1f26d8335773ad63))))
(br 108
(ke 4 5 0xd2b3a5d46749d19d6f49f37a58c578579633dd5d)
(ke 5 7 0x3545d86a8af18e33cf713a2bcb19ee6d86d96631cbd3ac3ace7))))))
(br 174
(br 175
(ke 3 3 0x30cd49ea6ad53)
(br 181
(ke 4 7 0xc70c32a46198e3fd89163314ab981)
(br 184
(ke 4 4 0x61cb1b0e58d8916331553)
(br 169
(ke 5 8 0xc91b6bb875ac63d4324ff1922f4618f562465cff0db0c93ad7d2a45dc0e75dceb6241b63fd8958cc5)
(ke 4 5 0x628c1132bc9de5ec3cd89)))))
(br 171
(ke 5 6 0x57cc31cecc8db1b27a8b58af99236c61b322e4f533565)
(br 165
(br 178
(br 102
(ke 4 5 0x13e33cb18c15e458cc936cef)
(ke 5 6 0x17b324ef1bd314beb1236cf531c6c8eb0c398a6db021b219e7a95e0eb314b9))
(ke 3 2 0x54cbd604eb))
(ke 4 5 0xc49d61d630e628cb99ab28bd624b2866b2e57d63)))))
(br 165
(br 172
(br 102
(br 121
(ke 4 6 0x65cd35fcb785796f30662caf2debb9de1722755f)
(br 117
(ke 4 6 0x5297f65ca98628ef5dcb29b619754c9f)
(br 109
(ke 4 5 0x1a63bcb31a658d5f15f1debb834daf0d53bd97)
(ke 5 10 0x6985fd5308b64cb198328c699de1a615a7799d3542bcd933c4f8ab))))
(br 117
(br 183
(ke 2 1 0xf35b4c5)
(br 187
(ke 5 7 0x798deaa66286c96d2e4e7153324be8c118a4e8c49972daa983056d2e4db06296d36cc7)
(br 191
(br 115
(ke 5 5 0x625a765d5d1735b434d7d06993a13a60860d533159d)
(ke 5 8 0x312675736f4c52f2a98a993e1a324c599530cbaa669b361b218a29c779b61b64fb061a665cf3))
(ke 1 0 0x9d))))
(br 122
(br 182
(br 188
(ke 4 4 0x69b4a2f4294d90659ce33cc1)
(ke 5 9 0x1832de3dab28224c11b22143448d67434cab664e4839d99304c4860b0a0892f59d16f15f60c60da76958b))
(br 174
(ke 5 8 0x364d518e625633649b15e156bd8c10cf1a2354639de18b2fecd819ec5b36cb8be97f54c1ce60abe69cd3)
(br 190
(ke 5 6 0xbb17a664d346d5f19e5686a8e7305a515f1ce1ce778db17f2bebf9532be5ed9734c9d)
(ke 5 6 0x1816945d9824e9de2f466ca98449a75fcd3674694ad))))
(br 87
(br 121
(ke 2 1 0xc734cd9)
(br 115
(br 191
(ke 4 6 0xc52da39aba674315bd24c674b6966c18d3)
(br 187
(ke 5 8 0x608ae98a33c35419d332e65593a6f4ae9aa2e4c52ec4d82759d2da5f4b3)
(ke 4 7 0xd56759733a6997b062972b6869afaab983)))
(ke 3 4 0x6d345833bd77)))
(br 121
(ke 4 4 0x18b2bac092665ce757c23ccf)
(br 115
(ke 5 6 0x3642ba6c93a049966468c530431637abcafe6956d17a17abeabe17a2ba4688933cd3)
(ke 3 3 0xab95f5f4469825956d)))))))
(br 178
(br 117
(br 109
(ke 2 1 0x878ef)
(br 115
(ke 4 4 0x16d172608a9aba2f4b936424cd3)
(br 169
(ke 5 8 0x658d94bcb78c90d9312325970c932e61c9b0b1992628d3)
(ke 5 10 0x57ada172324d306397a3343bc4d88515acc9895b42e4638ef62cc906497a62a5e3665f4364b91e631c9f))))
(br 122
(br 109
(ke 5 6 0x34cbb8bc97662d8915d31a6c8408409b25a4cd57c334ef)
(br 190
(br 105
(ke 5 6 0x873166043e5575e4d885ab1218b7056957c1c430e24cf36fcaf19b1e60992d55f0b52acef)
(ke 5 6 0x18e2d4688bb18273ada1aa31c9b06896a33c5a426579304ef))
(ke 5 9 0xb38c75b461d8b3cc878b68d94bc9305a8cd5e55f0d905d8c765cb38cc8ccb16604d316957c9333c31cef)))
(ke 4 6 0x5b45b4db16934cb19923cc354db3bccd)))
(br 169
(br 176
(ke 4 4 0x18a31a62563182c58afb566356d)
(br 180
(br 102
(ke 3 2 0x3d4e18c965db9)
(br 122
(ke 5 8 0x31aafb8a3121ab62d5f0e70b533ccf2ae65cdfb7ab68af98b37e69afa1a657cdb)
(ke 4 6 0x17a4bcc51a6738b69965bceb)))
(br 188
(ke 5 6 0x2a4699893d57d19a2be699b2c49ea6f5771a6758af99758c3d4d59575b4db)
(ke 5 7 0x6357f32e58cbb85f4f557c36cbb8c90ce98acbada1b62fac58629ce36464afe758bf8f55b589))))
(br 175
(br 177
(ke 5 6 0x3026d98957436cd31b6312678d4ad27aafa1ea2e56d)
(br 122
(br 190
(ke 5 9 0x18b6a4bb98118562424ce196660c2c4f36ac8d83484e8cf97a7c9a6356c4ad21ab2d56d)
(ke 5 8 0xe299e39c6a8bcb66c68e2b16b492611b316e28c398b574db))
(ke 3 3 0x6d8c92c22ae60569)))
(br 190
(ke 4 4 0xb48c93ac2d2c4ac6648f51ce2e56d)
(ke 5 7 0x35a5ec3acef1e63bccd0af68460cd08c93ad690c5ac2324d09775b40cb192b486c9696046056d3ad89))))))
(br 172
(br 105
(ke 4 7 0x39dbd1960e725d570cd58c39c5fb325d58f)
(br 196
(ke 4 6 0x18f1ce17d63cd933a6bc972ba5bceb)
(ke 5 8 0x16d31e65ce718e3342ba6196d19a6c87386756f1ceb6829c6596d3158f3ac65c364364cd5b49b)))
(br 180
(br 105
(ke 4 6 0x30e55c59cb6b22cb99a624b69ea3ad8f)
(br 115
(ke 4 6 0xf163c6289d1d6304c530e65cff)
(ke 5 6 0x1e208d344f519a063b127aada14ecb8c918a5e863ca918f17eb68c532ceb)))
(ke 5 7 0x6297d3adaf5dc7f8e716f1fe5fcf562431616b62cf55fccb9a62de33a55c7f96f66d6d))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube2_ : ClosedState 279 (0x224000d00000000000000000000000000000000, 0x105b003200000000000000000000000000000000) :=
(br 172
(br 108
(br 112
(br 174
(br 206
(br 74
(ke 5 7 0x153116599ce03d26e7395e1aa26e3557730c54c30d7731c354d3)
(br 79
(ke 4 6 0xe715e658c31ce6a86198e1af5dd53)
(ke 5 7 0x6395e43c31c34cd55bcb70bb98e2d627abb9aa6185f8d539c30c2c64088b2fc3546696f2cd53)))
(br 74
(ke 5 9 0x332354665770a32e4c32a6354409663145385997e15e6185c9a673815e5c8c539c5f8c70af30c9f)
(ke 3 3 0x1ce7b93ecf90f)))
(br 102
(ke 1 0 0x81)
(br 210
(ke 5 7 0x5987a33aea8519f23da31c7c8b9604b58e72541cc7d06392a2e58105c92ab7a7a1ce66439c4f8b31b56d)
(ke 5 7 0x2843daa689ea7a59de96f47b59d2547b4f919329621599))))
(br 105
(br 97
(br 169
(ke 4 4 0x1462fcae87994eb58df9a731d6f)
(ke 5 8 0x6a92ec7858d8b25d8f2ce1f24ab1ecb9813cc3e44aad6b7a7a2ec1ce31d6b16f3cd5d))
(br 169
(ke 2 2 0x43c5f96f)
(br 115
(ke 5 6 0x67cae8b723c5e9720892f42cc4a93a3164795e2d26642f657aba52cd5)
(ke 5 8 0x6ab1e2bcc795e2f45b85e9d617a354b95bcf304789b17b2bcd52de09d1812dece95e0932bc9b3e547))))
(br 98
(br 87
(br 155
(ke 4 6 0x2ee13e13e5daba4ea222e47339c758f7)
(br 163
(ke 5 7 0xba99d62c8d96f316ce89523612ab7b4a1ce24c7389f2746ab3acc8e198b1825bd5d)
(ke 5 7 0x18b6058f2d61f21f2b495d296bb8b498117757413e6658b5ed7706a93ecba96738316a596f5dcf3)))
(br 95
(ke 4 4 0xb709d2a661b2a39cb48ae96d54ceb)
(br 71
(br 117
(ke 4 3 0x8139d5d704ae98629a7389327495)
(ke 5 8 0x6384b87339c5bc399e69b95d0e6b78de09babacf9ce1f24b98616e7b85b8f313730ccd))
(br 79
(br 102
(ke 2 2 0x18e79897)
(br 77
(ke 1 0 0xc3)
(ke 5 8 0x798e71860e72e4971761ce3044dcc3574302618bb15d39c730599ce2ec6192216d66412e30cbd5d4a5)))
(ke 4 4 0x1d61d67992e4eaba1165e9860813ad6d)))))
(br 91
(br 183
(ke 5 9 0x34428c9b9e65dd3d3e4ae9861866686095e0f60de6182fcb35dc26e2fd77204eb)
(br 135
(ke 4 6 0x9b31e3024da7a27a658619cebb937)
(br 199
(ke 5 6 0x2e4f926c4292e2e43dcbd6042042759917a7584e8d513d6049b95e16626c23ceb1e64dccd)
(ke 5 7 0x1995dc738c597b0af59d5d1ce1ced28c5ae61aa5faeedf937))))
(br 182
(ke 4 7 0xd2a364f8d551c61887827ceb63d530a988f63cf3)
(ke 5 6 0x5dd7743cc304b986c7831c7baee4f84b8cf93e2bcf30c74f50f15d19a4f84f8bf09f32d470af3cd7b))))))
(br 102
(br 174
(br 119
(br 171
(ke 3 3 0x33661863ad633654d47)
(br 185
(ke 2 1 0x3fd37)
(br 206
(ke 5 8 0x1cf54d470a3b2ec58a9ade0a130c48889274b18c12f42ea61aa62bd37)
(ke 4 7 0x27c6194717aa98d51e62a64f8c33d4604cb))))
(br 117
(ke 5 6 0x605372de5b8b79a630213ecb9c237e2ee7f84b8b35bd6d)
(br 112
(br 192
(ke 3 3 0x13713e3fc28c49)
(br 171
(ke 3 2 0x34d7730c27cbf)
(br 136
(ke 5 6 0x6f563234e48e4922ce834c5791a18e30ca169428591)
(ke 5 7 0x11a6fc618ff2d65dc3fc4685faee30c30ca35cc60c5bc6886a9532decb96b674cb))))
(ke 5 8 0x33e043b3654d4734c5b451cd31732dcf70c30bf54ca99a62dc4f8c534426cce9aa2bcf3))))
(br 180
(br 169
(br 119
(ke 5 6 0xc31851a27a830d5763d6329cc13224d9a64799d6f4cbb224e8cb93e5e8cb)
(ke 5 5 0x314f30f5322cb8f5322c79a665d851a62da1a6cb97a314eb))
(ke 5 6 0xc596e30c6997713e7b8ff3541aa15e7fb1e778cd8b7855b16bb8bbb1e59cf3))
(br 192
(br 112
(ke 5 6 0x429113dd9b5ac5b8579fe14261b820b21251b27c674e68e6b4abb846ca130d71)
(br 119
(ke 5 7 0x28cff06593e2bc9f09f1a4a351c34c4f9e626e5b81e4a51bd285376e437ab79e631cc3)
(br 105
(ke 2 2 0x2de30cf3)
(br 189
(ke 4 5 0x17a4e8c318e4fa3658ced)
(ke 5 6 0x1a509f1e49b9bd1ee799a231e704790792e5711372f4eb0ed19d1da535710f3344c5)))))
(br 169
(br 119
(ke 5 7 0xce87aa8e0fe659a70cdadab78c589f19b30d571023c986e08d10519ea285850a311258c4f97a32d8f)
(ke 5 6 0xc785bcf511232cd31a6c79770cdb7ab7875aae32d6d))
(br 97
(ke 5 9 0x2945198263c59336e79de31c3bc3bd8f3cc2bd770ef0ef63c3bda711227c9b04e8d1444b7)
(br 205
(ke 5 8 0x3fceb0d12225bd471ee5e96e16e1464f8639fe778314c72ac2225b98f2da314779e60ab51cd3)
(ke 5 7 0x3fc3ac6889b9dea38f30c72ae32cc5185382b69da296314eb0c789d69511196768eb2dd77)))))))
(br 96
(br 174
(br 117
(br 115
(ke 3 4 0xcb65cc50cf98a9a8d3)
(ke 5 7 0x27cc91351c35b4d793e6398eab992cbaa62dc3bc9a986336234478931862dcd3))
(br 105
(ke 5 6 0x16f2a6ab9de13567c54d352a661ade6a8ef2a633eb7a8e7a84c89d15330c5f46ab3e2e4e7)
(ke 3 5 0x18eb68e72f66a8ef)))
(br 180
(br 158
(ke 4 6 0x7a8c334c30cef1d61d62ae30c9710ac796734ce7)
(ke 5 7 0x39c75aee1de5bccb09b32432cef3ac5b4c518f12e1d6b794b34d53))
(br 192
(br 115
(ke 5 7 0x4f47599d2fa4e8c5a7a2ac4f4b934c674768254eb5f4c5)
(ke 4 7 0x14627a5ed3d156126a39ea698619d60c532ced))
(br 118
(ke 4 5 0x738739863253513532c5b8598cb314eb)
(br 117
(ke 5 8 0x62ade5ccdc8b7b1eb699d034d5314b39d9d27465c369710c793a2b5c15f421422465ade2ecbd)
(ke 5 6 0x197196a58a98c33bc7b8b78e751c738a39f22dea98c33d4d3))))))
(br 174
(br 78
(br 106
(br 85
(ke 4 8 0x18a284f713ece9112bc73843cd315e5ecf5)
(ke 5 6 0x2bc7aa1e33a779472bc798af1663c8598a3b3a449ea69851c798b7674f7))
(br 100
(ke 4 5 0x1692e630c5faae0bf55d99254eb)
(br 105
(br 85
(ke 3 2 0x9b2242bcc5)
(ke 5 8 0x17aa39530bd2bc2aece92aa997a778f330c04892a6197a17a579ce112254f506192a39cb9))
(ke 5 8 0x9a8578ef2e5473fdbd12a5f83495e1fe2bd9739cc519716f1533bccb2f4eb))))
(br 117
(ke 5 9 0xe646c65cce9812fc458a9aea2bce7314314c098e34c18e6997a12a39cb9)
(br 115
(ke 4 5 0xb9354c5844972578bb8d343c34cbb)
(br 105
(ke 4 5 0x55cc30af1aa798b916f29c5f9aa2bce1)
(ke 5 10 0xd51de3ccaf0b743c5f8ab05b9aa5791b15e5b85795630d771fe222a99c23bcc7)))))
(br 105
(br 169
(ke 2 2 0x17ace94b)
(br 199
(ke 5 6 0x7392e7989735464856da52de5c81ceab97b25d4d05397231581)
(ke 5 5 0x798c2aae1eab7adeb7b1633ad79895bc5eb2e5356b)))
(ke 5 8 0x1ce32d9731e77a1e1ea5d9aa0c51365796b1e62dcf70bd18f32455c7399d077aa66594d314eb))))))
(br 166
(br 180
(br 127
(br 115
(ke 4 6 0x63c77b1668d3f62cc493a62868ada5dcf1)
(br 106
(ke 4 6 0x6296d244b3234569ea788af0ef15d3d4cd)
(br 117
(ke 5 8 0xfa5498b2a4c5952b999a102488334812745b46695a2e46f4c5)
(br 120
(ke 5 7 0x30c30e5fcc79261772ec18ec39564b8ab18f2a4bb98610a234b33d4d1)
(ke 5 9 0x13f18615ec39732dc51857857ae66186193e77877aa65dccd)))))
(br 117
(br 169
(ke 5 7 0xb6aee09f62c27d873bc32c5b4c96442fcc318727ca918b2558f)
(br 115
(ke 3 3 0x18a78aee62a7e63d8b)
(br 187
(ke 5 7 0xc95ccbf8cd2dc3245b97e0813642dccd192c78c787897e618324a91873342746c8cd2dc9f)
(ke 5 6 0xbe8ceb165ccc389fb36c185cb125b86cb22c7b2e5497146c4a8cdb165c55718b5ccc3))))
(br 122
(br 84
(br 105
(ke 4 4 0x11b1e62ac30d8136655ad618b64553)
(ke 5 7 0x6187984993e0da3e86d2d6379862a631c7989f324d915316b1e654c93156324d1))
(br 108
(ke 4 6 0x19210f30c95186c78c912615d30c49ad654cd3)
(br 120
(ke 5 12 0x16b0690e72c67797f30c2cc9f18f2acd1234156688c7055ad66692208f0fe186699a25c8ad1621de34cc9)
(ke 5 7 0x31c3bcb68913547382d67799a688b5953055aa61aa30c6491ea9854c8f2ad8b334d3))))
(br 102
(br 187
(ke 5 5 0x15615e62cf318b27d8b2bcf32a66c8b686c98f314f1)
(ke 5 6 0x3c4c316b2e278986b185793f3cc18f34434cf35b431e32d633bd53))
(br 97
(br 108
(ke 4 5 0x192548bf9f2b18950f92da25577)
(ke 5 8 0xc0ad660cc796d3bc0d163d630d131e6897158d5719678822cd139c3c577))
(ke 2 2 0x2ee5b8f1))))))
(br 174
(br 188
(br 127
(ke 5 8 0x2e6759921ea274d51de5ecbb95e2eeb9870b023d4cd04c9e22e4e7)
(br 187
(br 108
(ke 4 4 0x33a3dc7bb16579c2e7989)
(ke 5 8 0x67cc91aa15266831c5598e30ccd1e41962bc815ccce99f35654b2e1a723654b02708e7))
(br 122
(ke 5 6 0xab89f15ecfa8e2e46aa8e54d7f17f0ab51da90d92acbf93e28e478a395e3bd8b)
(ke 5 8 0x3842fecda8e32ec18364668ef51c604ab9733146049f1aaa39531ce7084f8af2ad8b))))
(br 196
(br 127
(ke 4 5 0xa91ea302758629ce2c6598d139c628314d1604f1)
(br 122
(ke 5 7 0xa92f658cc58a954c79afe2c62bc9a8adafabb89a9222fe5dcd9)
(br 112
(ke 4 5 0x60d633643657717d6045dc6286c9aa68491)
(ke 5 5 0x36461996739722fe6c9533166c992758d11ce5c87398a36581))))
(br 184
(br 84
(br 102
(ke 5 8 0x2ee2acff2bda9384384f71a60c9724d49d62c63fcef)
(br 212
(ke 5 8 0x5999d31c6885dc599c27b8709de3026986299618162c234b318a18a5c8c917732ceb)
(ke 3 5 0x14716670b0258dc9)))
(ke 4 6 0xb99925dcc08698ef62c2e466d816a4cd))
(br 192
(br 108
(ke 5 8 0x39cc197728e09f62d113421ce5b89f2e42ee9b98627434eb58f331c684f114762d7b)
(br 212
(br 84
(ke 4 6 0x30c3d49926ab58a393e126618beaee2e4e1)
(ke 5 8 0x8538473847b4e599ce30cd31c25c834ce70eb09939c9131465ccd))
(ke 4 6 0x699a6618f30a91867587598a1d6668e7)))
(ke 4 4 0xf534d8b13a34d8b15358ccd0e115358cd9)))))
(br 120
(br 192
(br 108
(br 82
(ke 4 6 0xc30b3186624a9185322619363456d163152344c5)
(ke 5 9 0x126798c18d6b72b18dcaae1df6e49bab6c78dc8c72feb58ab9632d6bb9860d15b4e7))
(br 196
(ke 4 5 0xc5196759521527f86198f2feb18c798b0d16f56d)
(br 220
(br 102
(ke 4 6 0x7044d8c527c559770d32c4b9)
(ke 5 6 0x69818a699865fd631fe0da7a9a25483149f08539c2cc61d350855b4d103e88f30c344e734cb9))
(br 92
(ke 5 8 0x7057134c9a9873824d4b35b41a6b88b8b1a39cc50c79a6bc834c692e2548d1)
(ke 5 9 0x2b62c4b693231466869869ad619656932b68a518a2d666b5a099162e0b0a1a62c4a9)))))
(br 184
(br 198
(ke 4 6 0x3125e45dcff0e762c294658d32e6619723fd63)
(br 102
(ke 4 5 0x61cb98bcaaeb69631965dcb910a285a5)
(br 177
(ke 4 3 0x6ab4a7fb4ad2992d28a12e4c3)
(ke 5 8 0x1727f8bd9875dc1a52e4b30b93141d6428cb3ac2e4c3196598c5325a56e461d890855e56d))))
(br 188
(br 222
(ke 5 7 0xff5acbb839cff1895dd5b0f552d7b6e4d5873b0e30e6c98f6b56d)
(ke 5 8 0x1572a6cfad62a58d067d6b635b33d419a5ad8d3fc1b2548c55dc5ec335870b11b461ca91c155d6d))
(br 177
(ke 5 9 0x364549851a231a549b2de9a530a1ab2fcd163c5fd8305f9a26157730c0d1634f50d15ccff)
(ke 5 7 0x30ede96d2fead9d630e5b4ff0c39a21b56d6f4c69ea1d534a18ac6aee62d73)))))
(br 108
(br 192
(br 197
(ke 5 9 0x6cc31caf1ad6cce15ac5e5973125ec51c7993e30c73bd230e4fcbfb5a19ac2ada0953066185fcc35ad63)
(br 141
(ke 5 7 0x27caba8e087ab65baee0933856b19163c87ac631eb687093d5ac0a94dd8f56cc3)
(br 155
(ke 5 6 0x39c61ab62b65ed791473acc51c22dd730d68669862a430cf93856b)
(ke 4 7 0x21ebb98f0b74fcbb98e1c26998e618e711e2756b))))
(ke 5 8 0x6498f32255cc298b0878bbafec498f1916447caee5ac12ec4b1e316c2986b196d))
(br 188
(br 192
(ke 5 9 0x579368d861a6e2ae6386b4c71c52a56b0c71527f9c23cc65c2a56d1772e67f9d61fe5acef)
(ke 5 6 0x2aec596b0cb9d635a639532a467d71385770e11523d4284eb16b3bcff))
(br 100
(ke 0 0 0x0)
(br 192
(br 92
(ke 5 6 0x628c75dc7f9da16e3fc2dd773ac2d69b82bd6d62cf3)
(br 187
(ke 4 5 0x3d4dc8af3fc3853707fb8275b722bd1b)
(br 212
(ke 5 7 0xb191b163124578bf93a0ff5b49f0b598e1ea2bd1b0e14dc4e96216b2c44dcc5a222759b)
(ke 5 7 0x2362c4c5a8e2366187695626e744f3027c656fc13eb6963744ff))))
(br 84
(ke 5 6 0xa99fed798b2e65acb88c58ff0ff5c430c5c55358c1d61727b85c9633b5715ddb9)
(ke 4 4 0x1da3fcc58c59e61772dceb)))))))))
(br 174
(br 163
(br 188
(br 127
(ke 5 6 0x1c27095e778eb6747a8668eb6042ac2745a8c13ace7)
(br 117
(br 192
(ke 5 5 0x52cc89c2c5a6ad78e12e45fb36336778bb9a6384cbb366b57f)
(br 182
(ke 4 7 0x2a66657f2de67de32ae16f2048db3a3163c4e7)
(ke 5 8 0xd68c167c46caf1833c6bfb2e66d771bd1c335a19277baa222cb8bbaaec586bc2bce15dc18a304af62ce7)))
(br 122
(ke 5 7 0x364f319638423cc5afea989b23cbf9aa2bcd30d339c2bcc081ce6095334d8b09332cef)
(br 112
(ke 5 6 0x2fc8d854854b16604d32acd370c355970cb5dcc099a4f95e658b71812fc698578bf39cd9)
(ke 3 4 0x1e6354788a98d53bd6d)))))
(br 184
(br 212
(ke 4 5 0x5c98b3057733473b3a19a5f5810598c55b4cb)
(ke 5 6 0x1e262b165c85c9921926656d3accc972605772362ee7b9520a95b4c59a6708c88d2991724cd))
(br 192
(br 108
(ke 5 8 0x13e33639cb95b4cb857a6e27ceb1ea0b33324f8af0e716e0672cc9f2e4e1)
(br 92
(ke 5 6 0x1eaccaee6585b4eb3343c43acc5182738be99b34cbb89f10a758549ee34ce1)
(ke 5 6 0x1a2759823143ace70ff2fcb5236708738e134c3d45dceb19a0af5f41b599384a9)))
(br 208
(ke 4 3 0x13a7a982334eb2da5dcd9)
(br 204
(ke 5 7 0x5b89f11a5c98208d3056d1771bd1f43056d324eb0eb2da1b2bb82ad8b34ce1)
(ke 4 3 0x1ea6499ac58ff3845bd6d))))))
(br 169
(br 187
(br 180
(ke 4 3 0x1fe739115b4eb1ea5ad9d36589)
(br 184
(ke 1 0 0xe1)
(br 196
(br 215
(ke 5 6 0x674eb09f32c18a759ce152364f50eb19d46c6c9c211b384ab)
(ke 4 6 0x5f4e143c5f4f11373ac5fc879b21c25fd4b))
(br 188
(ke 5 6 0x1b23ac5f59718a2962fd355f5996b43ad971113346c9c20c53ac7084ea1e364e7)
(ke 4 5 0x648f54d43056d0bf3846bcd9)))))
(br 182
(br 171
(ke 4 5 0x62d69304ceb363225e571)
(br 183
(ke 4 5 0xcd8ff674364cca2232e66cceb1238a44569)
(ke 5 8 0xd35e45e4d90b319b5e4f531667589304c166c6f4d35e4e11b230471d9b665115fcb4991)))
(br 177
(br 196
(ke 5 8 0xb56c4e4b224dc5fda717d11169d6f0c316b3bc5e57f65c4447a9fe0d930c709111373fd9d)
(ke 4 5 0x65dad0e164597444be971))
(br 197
(br 171
(ke 4 4 0x1d6be870afe34c1d6be86bcd35e4ef)
(br 191
(ke 5 9 0x725893327a8489a6c49790d366434ce11e63ad1107256b1d627d8909f384d9)
(ke 4 6 0x7f8e743c778759fec48be9c25c537)))
(ke 3 3 0x638e70e765c31d7f)))))
(br 154
(br 127
(ke 0 0 0x0)
(br 171
(ke 5 6 0xc13d59918b3842e2604eb5dcc31810c589f2e5990c55dce7)
(br 112
(ke 4 6 0x30c699722ee2e4c71992a5810cb1ee39d79)
(br 187
(ke 4 5 0x274c930c33e629ce758d1)
(ke 5 9 0x5c9222a5893d43d46254b1673ad8b1bf2fec085bceb60c1673d462d6f30d6b034cc096d1bf62d8959ce7)))))
(br 181
(br 171
(ke 4 6 0xe115ec596d16d30c1b2664e12dac0977)
(br 159
(ke 5 9 0x18119133288b161cec48698b70c59566385c9cec09c21ce5a4c08c0b5a7a8c0ac60e131c2ecef31239cff)
(br 112
(ke 5 7 0x18e2bc2acf70b51aa0e7624b89726985c4c71ee34ca918b2de698f70952bd890c317e2bcc48b9604d9)
(br 127
(ke 0 0 0x0)
(ke 5 12 0xd90578f70c3156b788f62c5bcaf08f0f35bd9f34c3dcef624f50619b23bc0c4b16619673d4d360460563)))))
(br 190
(ke 1 0 0xeb)
(br 187
(ke 5 7 0x1b279b4a364675890d96bc17231d9952ceb0c70d90b32bd4b38439d57)
(ke 5 10 0x31627e2e6c5a7e5b4c93fc619d6302304e70c0a7e79957)))))))
(br 154
(br 120
(br 182
(br 196
(ke 5 5 0x3ccd339cde9833d4689161ea699de5bc69996a995b)
(ke 5 7 0xcb31a18f55cb914b18a61972a3854a96dcb020eb605a905caae17251d8166430cc9))
(ke 5 8 0x55d810a3b02634b96557119217166577061b02beaae75989))
(br 96
(br 117
(br 188
(ke 4 6 0x1772dec68b79755b55315331aa5981)
(ke 5 7 0x5dcb794b18b55d991771475b4a5b023021da274b9192ba85dc2e58155d71))
(ke 5 9 0x1532ae1576046e5572a65dc4f8e76656d05b4a5b1a69af27a8ff))
(br 186
(br 127
(ke 0 0 0x0)
(br 117
(br 100
(ke 5 6 0x549961525eaa62f22e6c4a962e2ab854d893225e49d)
(ke 5 6 0x408e75b4b95e454d8931409d63d5717751c6442f4cb54ca9))
(ke 2 1 0x55cb5)))
(ke 4 5 0xb697231469972ab81865c9c29e810f2e4e75b54b))))
(br 180
(br 169
(br 182
(br 115
(ke 5 11 0xb530c0d262986c79162fa60863cb33fc344b93c418ac79d60971bd1ea77b1e43cd318f09730cd9)
(br 117
(ke 5 7 0x304408648d92a4871fe6fc4f8ef19b19134d8f65c5bc2f479b1e0ef63cc316727dc3)
(br 122
(br 104
(br 197
(ke 4 4 0xc790f0c33bc6f423cb534c34d91)
(ke 5 7 0x16f0d311ec785996f62434c5eafa63c7f96a7145dc6658f6e42f57d67433a5589f0558c323c4f90f63d67))
(br 108
(ke 3 4 0x15263cc31260da2a49f)
(ke 5 7 0xf109f334638b78c73bc31e6699610e19721d8f21e18f5e465d8b3bc649b715219ac8b1e19230d6f23cd3)))
(br 108
(ke 5 8 0x13e08f0da4f9e219266b1e0c5344bf0649e6b79860f363cb9)
(br 120
(ke 4 4 0xd31926199630a668c799a658648cb30cd1)
(ke 5 7 0x8898f2ae668c7996196638c13bc32c799aa08896f3cc3bcc93343bc2f4cd30cd3))))))
(br 119
(br 177
(ke 5 7 0x63cce8c3afa699521ea63c7f8ca98b18d65cd1322614c6b1e619e23663242f4871873fccd)
(br 117
(br 202
(ke 4 5 0x18f0a932c3fc549861025eb1e6685e97d17d274c9)
(ke 5 6 0x24c24c4faaec587a95732ebeb1664812625cd362d8f))
(br 122
(br 197
(ke 5 8 0xad192344c39e231c30ccd0cd30d570f119ac78c910f21c1e2c39261e21872d4a95f4d3)
(ke 4 5 0x674be8f119a4e86698e10a334644a934d95))
(ke 2 1 0x16f39d8f))))
(br 105
(br 197
(ke 5 8 0x3342a46690e39c12a7592e2a45c87999a10e2acb52a4cb9c16f45a99a644f563c8f)
(br 122
(ke 4 6 0x63cdb99ad98f11972a58f16b31e19d5ad895bd95)
(ke 5 6 0x30cf116332eca8bd63c65c65cc95bceb1970f158ccd)))
(br 102
(ke 4 5 0x618eb15631ecaade1d63149f0c33fd97)
(br 98
(ke 5 10 0x17e788ff0499b21862cc204bf39c5e8324bf2549d15a0bf39c8117a5bdbd16f32ceb)
(ke 5 8 0xd93d458c0879367ab3a6cb121527f86c98b5f4c695232c324bd1ce32a3642fa6393631e5bccb65ceb))))))
(br 187
(ke 4 5 0x548c531ccd1965495e7989f3ad4b)
(ke 5 8 0x674eb1a65db16738ff2c6334624699f273b1631eb1aae1ce7fa7ab594b)))
(br 169
(ke 5 10 0x17134c664b8ada3bc2c66996d17278826c52c9b72463db362416ac4952cc9a9362644d9)
(br 192
(br 171
(ke 4 6 0x2e41ce384b916d12a2bdb9384d930d6b)
(ke 5 7 0x5dc6c86c9c2152698789675b4c30c496734cf50b79a60bf46c2fc5bade6c9c2b594b))
(ke 4 5 0xeb3ac78ae26258d0adb325acd9))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube3_ : ClosedState 279 (0x24200d00000000000000000000000000000000, 0x125b003200000000000000000000000000000000) :=
(br 108
(br 166
(br 180
(br 117
(ke 5 9 0x75463c54c9333e478c097e4fc23ccb8f763c23d7736c30ca993e32e3069f9672dca9)
(br 124
(br 122
(ke 5 7 0x166499960da618b70a925425454b020a909334c951225d832c648bb6d485)
(br 142
(ke 5 5 0xfa548850a934a2edbd34a6290234cb717e0bf1ccdb05330c9d)
(ke 4 7 0x3024e8af92a398bb1972da549862be5649b)))
(br 122
(br 91
(ke 3 3 0x8ebda3e9520392a485)
(br 97
(ke 5 6 0x4d9921a424c750691b40de5495f15f60495036952254d1)
(br 109
(ke 5 6 0xda8c913f31e6996d36a6483f96629c254624a92ed5f0d30952a4b9)
(ke 4 4 0xa9196474a91aa498a982a4cb57c9f))))
(ke 5 9 0x378fa04db4a2a4b71aa2ee59cc79b6b19720cf08331e6d96b2a51d3dc0de678bf2da344c3))))
(br 120
(br 177
(ke 5 5 0x5f8d10af2a4c305c986af86756d31231231261b02deb12614a52a4cf)
(br 182
(ke 5 9 0x27c668da2a42a4a519e049932136528da2a4c31792046946258134462d85)
(ke 5 7 0xd306799abb81eaaf8cf27d810c496117756d7b2eeaf9610a955cb5b02618a389f1571770a963d7b30ceb)))
(br 210
(br 117
(br 163
(ke 4 6 0x1852b6152b69612eec0957)
(br 97
(ke 4 4 0x335632b631577255810bf58d810bf56ca9)
(ke 5 8 0x1a716ed5966878af5dc23c518bf1632b62c6bd96ec7863cb72b659d83054ac61525b92617b60c9f)))
(br 123
(br 177
(ke 5 7 0x5497223c5198f04ea7a0854f58f106d78bf2144e8a963cb917728cb705f95217e4a85998b2e4cf)
(ke 5 6 0x52c9f5ecb38c38bf5acb3302b69772dd5b0935acb3b060fe5c8a327c498ce854b163025999e2dd73))
(br 112
(br 192
(br 92
(ke 4 9 0xb5bd20f412a618de0de4f87b2a4d68fa3146b485)
(br 98
(ke 3 3 0x254a5932254f9)
(br 80
(ke 5 7 0xc28c484d0c35ade90b49503d92a5484f8b77a4a907319e31c950c319e7c8fa1522dc85)
(br 66
(ke 2 1 0x548bf)
(br 62
(ke 5 6 0x1af32ca912a63c67a7a2a433c54a8e2c212a24d5f6acb3)
(ke 5 7 0x166388590b4d58cf28e5987a4a85f8a918f0cf6342a5ab28e598da186126126d59472cc99))))))
(br 196
(ke 4 4 0x2ee2b66195263c67ac6c1ab2bb9671ab57d4b)
(br 200
(ke 4 6 0x5faae6acc3254668508f912a428a9)
(ke 5 8 0x16b31eb198f58cc32c6bbac26a4d08d48c7bd2b68584955642960da66ab214b254368b958585))))
(br 172
(ke 5 7 0x4e85198a3025b8c093a254a330c6046199e19e2ae2eec097b51caf18305099ec094b0a35ec9b)
(br 142
(ke 5 8 0x5ec1f56313a59c1463e9663e98a30ec593207528cd59421b642851cad9460b757dab27433a2847d33d81)
(ke 3 3 0x2a47d6043795228d63))))))
(br 192
(br 124
(br 103
(ke 5 8 0x1772cce13121c2af9862a45789b0b714e26c136549632cc2a4af0709422a4c31f438485)
(br 213
(br 97
(ke 4 4 0x9536cad8af1830a956d8f)
(br 112
(ke 5 5 0x306498e61e457c7d10a5b98a6296e2be508af9662fcdb)
(ke 5 7 0xf518f24c4d8fa2be7a88513a5b82dd472bc1f42ee5d8b73d4db)))
(br 81
(ke 5 10 0x3146d93e51d9f16e3069f8708952fc3144d98b63c27c498b72bc34c6d93a0a963cbb9630a956cc3)
(ke 4 5 0x6298a2ccc6b5e2b6618af96d1616bd83))))
(br 112
(br 194
(br 74
(ke 5 7 0x49abe19e634db15f51c31a4f827da91b56b2be5ecad986f682cc67ba662d611971e9634b9)
(br 92
(ke 0 0 0x0)
(br 102
(ke 5 8 0x6ac23c4599e638bf13e30c0da5999e488a30479b62dca907b13e33ca5)
(ke 4 5 0x7b55b0ba154548931ec4f8cf1b4a5))))
(br 234
(br 175
(ke 5 7 0x950950fabc9525982cc952842cca533c2942a48505cca13162e83d254b9)
(ke 5 8 0x30631e52977584352d9aca585832f617ea39590b95dc33d7325433c14260cacb5ebb8cb98b63d63))
(br 244
(br 66
(ke 3 2 0x5499e8e95f2e5ad)
(ke 5 8 0x7b1f5bd0afb12adb7eb58b5bda57c1cc1eb1a6192a0c795f0f4956b42be3d85499e1524f85aca930ccd))
(br 54
(ke 5 6 0x36cb34f42d64899e1265dc33d8f6244f4d58cf29419e0cd33db374579)
(ke 4 6 0x528c5aee1eabe27ac7b1a4a85299a0952e485)))))
(br 123
(br 84
(ke 5 8 0x27d8356cb98cd842a3ab696b2ee62436cc785c8bf33d63)
(br 74
(ke 2 2 0xeb36cc5)
(ke 5 8 0x2945c85c99a528d113216e4f99e67c688c5b1eb6856cb7625ad06bd7732e5b96d6140fe5b8d113e36cc5)))
(br 117
(br 97
(ke 3 3 0xb195232eab95b)
(ke 5 9 0x13f1521fcb31521ec4998316d3364fa8e18930a5baee0b95b454858cb765c6282a563624db))
(br 105
(ke 4 4 0x598b72dd5f624a907d152618598ab95b30c95)
(br 97
(ke 5 7 0x50b563c89513230a5081e9724d81e8afab65b81d58914a264a9)
(br 109
(ke 4 4 0x2dd7923d8b5b4772a4b92eeaf8b996318d57d89)
(ke 5 8 0x4f85295216313eaf98e284b3344c28e8952d5854a7a28c2cc498cb2e4b7))))))))
(br 93
(ke 4 6 0x528b957d791832be5ad1d0f95dc31563)
(br 165
(br 112
(br 109
(ke 5 5 0x26433c950a3314afaf2624b094a5dd890956b429585179214b9)
(ke 5 6 0xa329406f5dca52cccf09f2e4698b198e31658cb357c93))
(ke 4 5 0x6787a9a62ee62865af27a8c4aee58d5f))
(ke 5 8 0x23a1ea384cd0db584abb6e5ec5e55f62c1c26697b5dc38563)))))))
(br 158
(br 112
(br 84
(ke 5 8 0x2eead8951b41b4a56e45ac5ac7d3aa695951772ce382b5b12c0941)
(br 210
(br 62
(ke 5 7 0x1c15b44a9953120e64a94206d564b316e12a5cb022825dc2b24a98175561)
(br 192
(ke 5 7 0x26413e625596e4b9564b082856b56cc30db185564b5aee03997e4f8b951c95)
(ke 5 8 0xb796d09519251c955dcb58810951ad18b254b31b5610b18678c35bc1b58525559)))
(br 192
(br 74
(br 163
(ke 3 2 0x33c9f2e45ecbf)
(br 187
(ke 3 4 0x2ce618c709b186678b3)
(ke 5 10 0x11715936c624cf01ccb96bcce9676f4c2ab256cc31a930a62cb3866d5936636c36d4b75565)))
(ke 5 6 0x2d651ca506195e18e26c6594a366a393256433ca52cc6d))
(ke 4 5 0x35a5ad6116f6145bd910995b45297752d89))))
(br 117
(br 163
(ke 5 8 0x5b459db92a44f8cd8a31665b82dd6534d810a09a534c60d6d5bc13e565811596457b)
(br 169
(ke 3 2 0x32e58c5656f)
(br 193
(ke 4 4 0x282618b1b025055b0852f581564b7)
(ke 5 6 0xad96e32458d6f2dcb18b32dd815644f8ac8b2aae58c302b1aee2a4db))))
(br 122
(br 172
(ke 5 7 0xc4ade26c5bb322d25bcd31695ec30c5b8368c78db28e4a9a6c082546d9a6177176619362dda5)
(br 180
(ke 4 5 0x186dc9895dc34d65095382b58b7)
(br 192
(ke 5 8 0x2e4618725494736c4f92a1475b4a56e451c289657a436c5489f09b30c56cb726436c59d8f0b75ad89)
(ke 2 1 0x5bd53))))
(br 97
(ke 3 4 0x16d1ad5b5635045b553)
(br 120
(ke 1 0 0xa9)
(br 84
(ke 5 7 0x14128ec08c0ad6302cc8c0ada31e19758d770b75ad6915b6251d)
(br 91
(ke 5 5 0xad9590bdab2598b4b4a31eb6a821a5204214bd56563)
(ke 5 5 0x51cd9a8e5996b30252ccf15929659adaa39362d636d63))))))))
(br 160
(br 112
(br 182
(br 216
(ke 2 2 0x2a43e8c5)
(br 210
(ke 5 9 0x14b03996f2965a83e9327c8a596f724bc8fa21436b5a316c286e46d14b1f4a9)
(ke 4 5 0xb19f236c3e4a530aa583e4b706d2956f)))
(ke 4 6 0x15f6155b2c62bea58b7b4a2a633a2a5636651d))
(br 117
(br 182
(ke 5 9 0x51cb32ccb32a45331e2d2bc81fd5327e368b4b16186b786d8bd0db14a54ac605496e36d632de51da5)
(br 196
(ke 4 6 0x1631523065bcb72b6548bd13ebb8549b613a2f553)
(br 210
(ke 5 7 0x31ec1854aee5bac65bc5d4b0a8e0812dc2dca917a27d5b)
(ke 5 6 0x28e30c5bcbd2b2cca3a634c50a92f5b31472de2a4b7))))
(br 142
(br 91
(ke 4 4 0x1695dd972a456d8f58c56d6f)
(br 98
(ke 3 3 0x27d6311e52cdb)
(ke 5 7 0x5dd4b19d2f23065e4b19365fd4b2c6296a396f2cd6d0cf30663cdb58cad8a5a8e5aca9)))
(br 172
(ke 5 6 0xa506193a186b4b3a34a34c2ecc32f40db2f4c528ebaaeabbb4aa596f5b45bc5bd6d2dcf7)
(br 97
(br 182
(br 120
(ke 5 5 0xb595f2a43ead214ab781f4a91a2b1849ad2598b4af20bf2a45e5ad58c6d)
(ke 5 5 0x5d4b3265795bc2ed631692c65bda5166315752d25bca9))
(ke 4 4 0x2dd8d17a14a4e8f1674a9))
(ke 4 5 0x1a22a4c51665e8679e26342f49d))))))
(br 159
(br 176
(ke 5 5 0xcd2da1a6a39d6316af9f2665475b428c2ccdb334e1)
(br 182
(ke 4 5 0x14713e3025b8db1833ac3165b8933d426cb357d69)
(br 180
(ke 5 8 0x29c9157c1a6ceb1ac589b2dd5f13e7a8b295f36c36ceb)
(ke 5 10 0x23a6341d6429821325984f9423151d0b71d66686691d36c16e758db2f581))))
(br 155
(br 172
(br 210
(br 142
(ke 5 8 0xbd33d772e656cb187c8eb5bcb707596e27c24ccf1fc36c7586d9ee628638598c33e55f)
(ke 5 6 0xb71d60f20e65198626cf71773ac5c8c32f413e62830ceb13e5b8354810a33024f8c3384cd))
(br 186
(ke 3 4 0x17630d5f19d1d65b8c5)
(br 175
(ke 3 3 0x33a1ccc33e4674e1)
(br 196
(ke 5 7 0x3143685eb3a1b51d39a17f3e49d60433a0c5674bd18e2ee60c9b605bd)
(ke 5 9 0xad8a56142f4c505e98ace867413ed995b09b13e6fcc1b025bd7708f13e5ad65674e133599)))))
(br 163
(ke 4 7 0xe15dc474bd836c9319ed9a3a3358159464d75)
(ke 5 9 0x678db1860e133d4b18157cada3a2ea3acbd0b5870a96bc870b02186af8b733565)))
(br 165
(br 172
(br 112
(ke 5 6 0x15b34a31ca55bcd296619e57b3a314c5b760cf334b30cd0813145cb4ab6981)
(br 123
(ke 4 4 0x17abf92667867936b684f85b57f36cc5)
(br 122
(ke 5 5 0x57cdb2be6993a6593613a69b3a33435457cdb0cb2956d)
(ke 5 6 0x9b1a632d6d2cc4d9892be04f9b6d298a15e18a4e89b34d1d))))
(br 176
(ke 5 7 0x1472cc694c08afb1a634b3332302a398ad28678b32bec5ada70963)
(br 180
(br 142
(ke 5 6 0x639921967c89f09b0c91265999e3065fc678c193e6d86d8478cf5dcf7)
(ke 4 5 0x312b68af8d3635772beb69b6324f5))
(br 198
(ke 3 3 0x3028e8cd36c475a1)
(br 192
(ke 5 8 0x13e608b333d1d1b60b936cf50a395e166b68cf1b67086ccb32c636cbd0bd0db384cd)
(ke 4 4 0x15f2be8e97a5e46cc314cd172334cf5b599))))))
(br 172
(br 192
(br 102
(ke 4 5 0x518b32dc3446d98a13e7095f)
(br 142
(ke 5 8 0xc5070ca32dc5dc4d98ad287c93a5b8931321912bcbd1a526cd30d31362cd5f)
(ke 5 7 0x3acb305b95e16e758d29a626dbd17e7c8d30eb2f43855f04a90a2f59b19b5dd9d)))
(br 204
(ke 5 5 0x475a52daab8ce97b3342e51d19d335a55d46bc474689a666d6f)
(br 186
(ke 5 6 0x5f98f35e1616bcd31b334adc82156d2c2366bbb3616f34d5f)
(br 171
(ke 4 5 0x16f3a65ec69ada7091ed185e4d36cc34dc3)
(ke 5 5 0x18f3663456f68c5bd8305eade2de62d1d34c2fc6786797b34d93)))))
(br 176
(ke 5 7 0x18a5fb6634ceb0758d362c2fc5d4cd0eb664d298ab686656d5b565664ca98519919ad2b025bce1)
(ke 5 7 0x1b95d46ccb6870af2b6b16d18598bf6cd9b2658f2f44a8bc98b4743ac7ab3669862cd357d81)))))))))
(br 120
(br 117
(br 105
(ke 2 2 0x16f30d53)
(br 101
(br 163
(ke 4 5 0xb79810fe2bca965c0c66049f5ec324c5)
(br 160
(ke 4 4 0xb32f2b68c4ade1b4c31022a4c5)
(ke 5 8 0x59ada1530992a45499219240aee234ff0bcb022daa993e15ecb9522aec0854ada21e6297730d4d)))
(ke 5 7 0x54c1ea59a8e13e578a3966a6859aa664864864a8e50424d533140a92ae64a9a504c3)))
(br 102
(br 100
(ke 2 1 0xaf8d3)
(br 166
(br 220
(ke 4 4 0x2e56d1724d8c50b596233d475b4d3)
(ke 5 8 0x69af67f9572c5772da36240af26445b44d8d35c40cf26c5897234d81))
(ke 5 5 0xbc8bca8e0d351cb90cb51c8952ca38679a65c85b54b54d61)))
(br 122
(br 106
(br 105
(ke 3 4 0x9e94b29a14ea9947)
(br 77
(ke 5 7 0x57c658b49860af52c0da3ea9ac48a114b06d2ed4d57cab9535e42be54ca593f5a4b3)
(ke 4 7 0x1890bdb125e44e9962b42bea69762bc344c35a48d)))
(br 101
(ke 5 10 0x24d4b04f88509f234d15a434c54b12b38368af98931a468d32ccbca9a2da34d47)
(br 105
(ke 5 8 0x57c618b48ab2ae59c54b1e192af986a69470618b35b553)
(ke 5 8 0xab18d2354d2ec1692a46244b8a71b4c6ad246a9a54cc3))))
(br 127
(br 103
(br 158
(ke 4 5 0x57b1e15e284b4b2e659521772a581)
(br 160
(br 101
(ke 5 5 0x11a26c534a95e4b32e59d2f24684687d2a56d04995228cc5)
(ke 5 6 0xb18ab0930b53142bd8905aad2b1b3ab498b2a56d17557d73))
(br 169
(ke 3 5 0xbbada58d8f31aa6973)
(br 166
(br 180
(ke 4 4 0x58cc79772a462ae61526055f)
(ke 5 7 0x2be6242e4bc862aee6246255f6045c4d8ae632e5199f624625810c563563))
(ke 3 2 0x60581574574a3)))))
(br 106
(br 180
(ke 5 7 0x5b47d504cb16d0c50d15b4cb534bb86912226d4d27a504af)
(ke 5 9 0x14d15b26d4d15d57c535712da54d89189196a085056d2ba51d79))
(br 100
(ke 3 4 0xb95343154732c534af)
(br 98
(ke 4 5 0x6593f17630c57ad2a682ec935a57308132d41)
(br 95
(ke 2 2 0xb3214a9)
(br 101
(br 163
(ke 3 5 0x5d4b798115257c2cd7b)
(ke 5 7 0x16f2c61a25a4599a2b6a9a1a2bc8b91a258d4157c2bea0851ada14e1fcd154c59d3d))
(ke 4 5 0xb32cc9f5cc619260ad2a4af)))))))
(br 177
(br 97
(br 104
(ke 4 6 0x67abe63c935c4b498d55c234cb5342bd41)
(br 160
(ke 3 5 0x6798a498ed32c32ca9)
(br 158
(ke 4 6 0xb49aa0b32e454cb595260cbb96b2a56933c3557b)
(ke 5 8 0xae9693542bc658adb02548508a91225c8b88af5a54d0b4854ae2a695f55ccf))))
(br 103
(ke 5 8 0x17918f16632cbcada1162cc4a9365dcb4a9a54cae93d059b1ea09520a9534a996d1535a431e65a82574c5)
(ke 1 0 0xcb)))
(br 160
(ke 4 5 0xb795b2be634cb0cb0af34569)
(ke 5 9 0x59aa655c34c68abe2bcadb0209f5a42a5912e25e557062b021a2b48345692ae5499615763cb48af5ed4d)))))))
(br 174
(br 117
(br 163
(br 187
(ke 3 4 0x306d68c9b02326cb953)
(br 176
(ke 3 2 0xcdb86599a5)
(br 242
(br 77
(ke 5 6 0x3267f93f62c18cc9afe27e2fe439a60ff65d5313f3025fd83)
(ke 5 8 0xc18e132460ccb1992f2698649990c965ce1b166a5792da16e5b4698e15648517b2da197644cd9a638581))
(ke 5 8 0x2ae2feb68b6ae20d370d59193316ce98127e2fd8318b34c72cc99831a6bf83fd9754c9b))))
(br 159
(ke 5 8 0xb29892da1975cc2a569475831812dac198b2da54ae217ac4830581594db1812e218353573183594ff)
(br 155
(ke 4 5 0xb197f19b5cd732c630c2de61ab236d77)
(br 166
(br 127
(ke 5 7 0xb4b2e2a5733861962bcb997e0e124c152648c532c6a46599ac38cb85798acb8e15cc6686598161d77)
(ke 5 8 0x5b9772a616e1892dc186b1b2e152274549925baeec18b999b1975dcc19b654d0f))
(br 169
(ke 4 7 0xe161cd788f65da90c91c265d770a95b430559)
(ke 5 8 0x58d9d16760416ec18c1ac6385772de1b6ab8304c92dc6db2e34c708324b562565))))))
(br 122
(br 112
(br 72
(ke 4 5 0x1f4c72d60da7fb1218e62599)
(br 66
(ke 5 12 0x13f31c6d8cb1b5710b914708f65d7153423d916a4a9062d3f5c5992b20c914d36c34d472a579)
(br 90
(br 188
(ke 3 4 0x1922a654a8e698c3)
(ke 5 10 0x4f47f98e368d3186548b90124c91729e8126638a93254b62418928e30c6d2a59113f15362599))
(br 54
(ke 5 11 0x5ac57cb58cb95b3fd891535ac6d89e96634c65859986b8854cff16b24c6db1251da914d1fe51d79)
(br 62
(ke 5 9 0x2b662c31d97535a917d2bebe8db1863fd4d0cb51d793322a60a336c60caf96e3247fa9a5ad89)
(ke 5 5 0x5cb1229a2e54d624a693f31cb32545c459b525acc7255811575e51d))))))
(br 109
(br 102
(ke 4 5 0x27ecb85b89f31ca957c2a4a3ada14657cd3)
(br 84
(br 99
(ke 5 7 0xb8a7ac499113e1fe58cbd09f2e4af9915343fd3d0a15c44f9860fa2e579)
(ke 5 9 0x1475fc65daf2d2bb93716b4f49f94b17757cbb13f09f88f21c61aae28cd3))
(ke 4 4 0xbd57c2dcb918b52d5f0b94fcd3)))
(br 105
(br 97
(ke 4 5 0x35e5fcc6b16b7ad65343355f)
(br 163
(ke 5 5 0x2da2a579049af2c582f56560423d8b55c5ec9b1572bd59)
(br 169
(ke 2 1 0x4f559)
(br 85
(ke 3 3 0x6a95e21ea696f)
(ke 5 10 0xc598d5bca683558b3029f865cc6b16316605712fa594d0ad2192c49792b24985482444ab16334b75355f)))))
(br 91
(ke 5 6 0x4f4c10b943c24d3d324c727a624592f24e85d86189f98e60ad211231c91)
(ke 5 7 0x24c668619821863dc2be4e9762f23c93a2be5098e1762be6185649331cbc9820f21893fcbb2449b)))))
(br 112
(br 72
(br 84
(ke 4 4 0x5acff624a3b0228e55d99)
(br 196
(ke 4 6 0x18ac085a9595945ad4d27ac08af1122d4a1)
(br 172
(br 105
(ke 2 1 0xd52bcd1)
(ke 5 7 0x344cf4dcab9730afae6a6b7e5599e24ca9aca12a1426aa7a638298b98619665dc6199e5095655ccd))
(ke 4 6 0x853522bc3fc3b98a638d360499))))
(br 102
(br 172
(br 192
(ke 3 4 0x6754b26e51ca1)
(br 171
(ke 4 4 0x6189b09b98650b925bc4dd9917151ca3)
(ke 5 6 0xb30c72ac284a35dd775349b9472bc52ca399621e2d66397b08f52d65)))
(br 188
(br 192
(ke 5 7 0x52c28c6797b51cd08a594d284db1773fc28caba8e54885)
(br 163
(ke 5 7 0xb69572ee5782fd572142a6ab94215f6a4c597759428ccb)
(br 165
(ke 4 7 0x1532be2cab18639922e66d94255c684af0db32d77)
(ke 5 6 0x16e5dcd48f262cdb04d90a1525099208d594234cb3fd4d))))
(ke 5 7 0x28e5794d5c42ae54ad69f86da9617717755d71302a3b3214762c595631475dc2cd6117155cc9)))
(br 84
(br 192
(br 163
(ke 3 4 0x1fcab8a30aba3a69977)
(br 158
(ke 2 1 0x1a95ad89)
(br 159
(ke 3 3 0x1b63fcc196b)
(br 155
(ke 4 7 0x14d65caf9773566d8bd95f2aebe96b)
(ke 5 7 0x2be32e67afa2e65f4af98336c1f5ab2bd972eed48adb121772be67af2a68534db1fe5ac85)))))
(br 196
(ke 4 6 0x31d7715e58c6ac68a9a4f4cb)
(br 188
(br 203
(ke 5 6 0x196afa961a62eecea8e0ff32dbd2ee1f4a10851fe2e6bb9722354d)
(ke 5 7 0x2ae698c315e5cc2bcd498b53458ccb1e5af30e68cc58af11a6ac8f))
(ke 4 6 0x11a2ee674cb065b52cba9a3169fae617766557))))
(br 196
(ke 3 5 0xb194b58cc93163fd65)
(ke 5 7 0x2b6b595317d2eeab85f5532be4dd930f20f2ce8abb86116cba8ebc82daa38c5a7ecc85cb525e571)))))
(br 163
(ke 3 4 0x3146a8ab97233426d7b)
(br 109
(ke 5 7 0x60d4d0a6972625632da13a16e2aeb699aac85cd5716918ab4b2e3065dd6d0a96254b0cf5351d)
(ke 4 4 0xaf3156b16b26c3144d99e15e58ccd534b7))))))
(br 102
(br 166
(br 210
(ke 5 9 0x1713ac5c4ed1591c114209b27c3d9727585085cab2bb8c313e3c9da0721427695202c99e614a138581)
(br 192
(br 172
(br 104
(ke 4 5 0xafb0628c628429c218b2dcb9)
(br 184
(ke 4 6 0xc2b9e5ddc515b70462d7b0ea892ce8d3)
(ke 5 8 0x1c21d63855b3163a2bc95f1c22cdc114615e0c319d124e1284cf036d5f2dcb90e134d85)))
(br 112
(br 188
(br 176
(ke 1 0 0xb1)
(br 232
(ke 5 7 0x599da348a16cc348fa1c132c612a43fca38af8d1ab6294a935a368658ad851a8e508b10cb29459)
(ke 5 9 0x36c5483681e45716261abe52c5095715e548549a6e08698c333c65)))
(ke 1 0 0xcb))
(br 92
(br 105
(ke 1 0 0xeb)
(ke 5 8 0xbb9523141526d8308c3aca30e5c5770f65b9d63445dca92eec285493e16eb28b107d17b2857108f344ed))
(br 84
(ke 5 8 0xd587a94607b6ac7715f285771861c8cb2dc28e6594a2b64f9d634c32e58cb69466d86e4285573b4cf)
(ke 4 4 0x76abe6d9c10c51da348b1)))))
(br 212
(ke 2 1 0x6d8b9)
(ke 5 6 0xeb34c62ce4af62c6b08758bd9722d670aaeafb3e5ad5762c5ccafaee3c8384db1ea0cf384ed52d79))))
(br 172
(br 155
(br 175
(ke 4 5 0x1867689109f31c091674e160460557)
(br 98
(ke 5 6 0x60455d990a33859d0c7986d281c2ceb32c0942079664af)
(br 192
(ke 5 7 0x1d61e414270456cbcb0ade8488452ac7718e618598c327ca1674166285c1594e1)
(br 210
(ke 5 8 0x6193e638a31d61e41c2b98639ea2de75b3255c52c33a70ade55c8d0f51c255c9b)
(ke 4 4 0xb19422bc5cc2cd655bc30d57)))))
(br 165
(br 105
(ke 3 5 0x156708db19ecc981)
(br 112
(br 210
(ke 4 7 0x28c31ccf5dc2ad0f1472bc43d6f17355d99)
(ke 5 8 0x2ee0cf615650d16745689b33c33cab0a131c1466795e2b660cb79961425bcb28cb2cd99))
(ke 5 7 0x6d9ee3145d55f181664c58b309f6956d0c72be19631c9f26c5942ae32d991992849f314ed)))
(br 186
(ke 5 9 0x166cc8a31993ac6898a0b33ac3aca32dc3ad7b08f1d66995f)
(br 192
(ke 5 8 0xf2598a30eb0a32dd7b0db1d662876abe34cd997b2be6945193e161694c299d66c18b6159b594e1)
(ke 5 7 0xa32ae66d8f2ca34a6cd573842fd9d55c7586db86b68518b318f70d7b0689c25ecd3)))))
(br 176
(br 112
(ke 5 8 0x16714b26c598a99475e43b8af4fca5861aae29665912cc981)
(br 165
(ke 4 5 0xa382cd471966e4b95b4ed)
(br 163
(ke 5 6 0x55cb69653146996d5d427cbc869604eb16f57cb68d9acaba851aae34a5b42e55f604ed)
(ke 4 6 0x17a5c8c94fced16d18a2da6d861aae75953))))
(br 192
(ke 5 6 0x314db10f2be0c51a4ed52c166758a31a6a389f9da3ad472be0ed3154b09117a3ac3acdb34cb9)
(br 184
(ke 5 7 0x15f18d28e9b870b2e6ccbd8d32daa3b321996543265cd995b433a5b5996a53f)
(ke 5 6 0x186bd9a6759b119164c6655751c34c5dc5b4db43c1c2cc99e57d4b))))))
(br 180
(br 117
(br 159
(ke 5 8 0x2e663cb89412a4b28b29820b990aa68c517a594ff0db0db31583)
(br 158
(ke 5 6 0xc11a65b9527f8d33065e860ca91893fd5b2ce58c5bd832dcc91631632a4608698a955cdb)
(br 84
(br 166
(ke 5 9 0x36cd9aae2ced586d8b99fecb80fe65b4abb832cc531265d53061b1e5cd8332430c6d97218a36d81)
(ke 2 1 0x618bd))
(ke 4 5 0x314632f455cd29924aa9a17a5a8c1))))
(br 122
(br 109
(br 84
(br 158
(ke 5 8 0x18317d55d8336663cb8a7e2ae29a63ad629abb863d4d58c4fd4b)
(br 169
(ke 2 2 0x11e6994b)
(br 159
(ke 4 6 0xcd95f32a29ac78cbae25ac53583)
(br 171
(ke 4 4 0x87534b68c7b2e19252d5f)
(ke 5 10 0x2fe35e3e55f0bbb2e35eb19772cecb9fe1923aac4abe15f3257919f30e59cafb062d657c2e4f763d4d)))))
(ke 4 7 0xc69a6af8af9769f869ab254c2faaf9590d36254b))
(br 104
(ke 4 5 0x5bb1a5b55f29a54c34d4b)
(br 101
(ke 4 5 0x57cd304997aaf8ab34d4b)
(br 105
(br 169
(ke 4 5 0x336beade2de478d9b2ea58c3)
(br 175
(br 97
(ke 0 0 0x0)
(br 165
(ke 3 4 0x2b25e9890b53242d4a9)
(ke 5 7 0x2f42f4b50bd29a5489f85988e93a1f24fca96cc13a4e98d3e53f1910e654b1619d62cc696d2d4b7)))
(ke 5 8 0x2b209525cc10955bc5aa7a29a56ca92de609571572f45bd5b0c32ae548558c796ea68ad9b34fd6b)))
(ke 5 5 0x2be304c71822755f2ec2be60a964d8bb2253f2b2608ad922534b7)))))
(br 123
(br 109
(br 142
(ke 5 7 0x63ca589d06085eafea5865a9a62865aee2e65e98352c58c62a82534a9)
(ke 4 5 0x534a093a2f54162465a9a54862ab21412a56d))
(ke 5 6 0x1363149d17752c3146796f504a696e18aa5a3a27a2d4b9))
(br 97
(ke 2 1 0xa68a9)
(br 142
(br 159
(ke 4 5 0x126324d31722e632eab9522ae594c1)
(ke 5 5 0x18a2a4cb9525c8e62a42a4b92ec17654a9609f67c3148755ccf1815fcc1))
(ke 3 3 0x15f1a62ae548c1))))))
(br 192
(br 96
(br 117
(br 163
(ke 5 7 0x1b62c2594c50db5b459427559474b716524c594992de1fd5907f594348a92f4d3)
(ke 4 4 0x16736c9bb2e4f4bbaae2ca60d3f))
(br 118
(ke 5 8 0x5982e4cb5945947aa960d2a58c519e4f965186ac93f0cb15233d3d)
(br 109
(ke 5 9 0x27a2aecb8d3594b096d474694438b90b934c5295f5647f8c3)
(ke 5 7 0x14b17d55d5907f24c2f6b296e2ad470b917b564b285955963c564b28ab51d3d))))
(ke 0 0 0x0))
(br 186
(br 78
(ke 4 5 0x2f476854ac6c49d617ab0959)
(br 105
(ke 4 5 0x27e5a947594ac9410a954ceb)
(ke 5 6 0xf718e2f56315f2da57d7317331d633b4a9062a8254d7317a18a6595216126e5a93f324eb)))
(ke 5 5 0x62ac2af9b6b2a7e1b34754b0b91611715b5994f452d79))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube4_ : ClosedState 279 (0x24008d00000000000000000000000000000000, 0x125b203200000000000000000000000000000000) :=
(br 172
(br 108
(br 158
(br 105
(ke 5 9 0x36c9d62cb939d570599ceb38c595763cb1861ade34a57431c644b49a5254f557c33aae8c2aae5bd53)
(br 175
(ke 4 5 0x2cc584ae986255692de58c19d30c9d574f5)
(ke 5 7 0x2ba2a6c5aae2a6ae96f5b416673af61835bc204694bd1a534eae8c28c1aba2f59758cb7)))
(br 155
(br 112
(ke 5 9 0x58c539862dc284db13e668b58b930cdb0c35dc30c951ee54c1b65b826cbb9426184a972b186196b2bd5d)
(ke 5 7 0xbb99a5742babb9d60eb57459ade17234a574eb58c58ccb852cbd18b5d4a6ac65acbb867b2654d5d6249b))
(br 160
(br 182
(ke 5 7 0x7b85c8d11265c99718e5eaea1a654d690c30c32f56f)
(ke 5 6 0xc2b4a64ccc84aac6136a58af875ac631d9d2a6b4875ade694b919d62ca996f5d4bd))
(br 165
(ke 5 8 0x1792c25bc5e5533126d8b1aee16d5dcb316d54c9b2f616632c73abe1962bc1727b96336ce1)
(br 180
(ke 0 0 0x0)
(br 192
(ke 3 3 0x9517232eb1961)
(ke 5 7 0x1a6af8cead6cbb42b5b226857315f18eceae6bcb4e34ec1aba0bb9aaae95b0c29aa1a73555d65d63)))))))
(br 102
(br 155
(br 119
(br 169
(ke 3 2 0xc360c5955d)
(br 91
(ke 4 4 0x2eeb78b7aea2deb18bb828cc358d83)
(br 81
(ke 4 7 0x60c5bc9d2ea304b98c195ebb8c196f63cc3)
(ke 5 7 0x1776645e97552d8309758cdb1952de32ab08c75bd990bb55c2355d19558cc3))))
(br 112
(br 174
(ke 4 3 0x1565794654cc72c62bcc3)
(ke 5 8 0x3061b6186b78618a355cdb594ab14630c31d6f285990db0db2dc54ca306394261ac61862acaf))
(ke 5 7 0x18317365d7732e3d465ceb58c5dc618f51d6b786db022ee3d55d)))
(br 165
(br 103
(ke 5 6 0x3b46d9532ace10ed1c24d8156579c2518b1abe1633b4b3)
(br 175
(ke 3 4 0x62cb08b336c35563)
(br 109
(br 112
(ke 3 2 0x8f31c5dcab)
(br 203
(ke 3 3 0x1566644f897354ef)
(ke 5 7 0x5d9de2a6ab8c58bb1992a63faee1ee58c4e9de54d690b3142cc8bbb4a468a987bada56c9b)))
(ke 4 5 0xb7831d99384778a99da32d99384354f72ad77))))
(ke 5 6 0x16365d710639c2778f71a60d56756369d5d030d6369d81)))
(br 96
(br 180
(br 169
(ke 2 1 0x5bcef)
(br 183
(ke 4 4 0x2966a96e7a83557730c2dceb)
(br 165
(ke 4 5 0x3bc2fac5aee336c59975dc62d835b42cd5f)
(ke 5 7 0x598db26c5db32bbafa758e71b60e734cb962c39cab15f12e1b6c99aa1b657cc7))))
(br 192
(br 158
(ke 5 8 0xb0b261766196336c30cb70c333c0ab63cc334c34ce7)
(ke 5 7 0x26a7586d8c336cbd0db2b4ef4dc13e5c9dabb88f37a5ca6a26a3bcab19e1de7385c8e757d4b))
(br 155
(ke 5 7 0x5ea6a618619d62ee1d65b85d98618654c9b36c2ecc33456f1862ad650c327ca985d8c336cef)
(br 165
(ke 5 7 0xb936c738b798354d6d1731b61727386d9533ad350db0ab54c54ce73bc39d5f)
(ke 5 6 0xb7aa62a65bceb2eecd8bb0bb2e44b863c9754cc30b932e5e4e7)))))
(br 174
(br 78
(br 106
(ke 5 7 0x19f34c388f2639ea2bc30d4d0af1ea9b831cef1772bd4b)
(br 100
(ke 5 6 0x2e634d4b2de4dc5dd5702fc8f55d531350ef26abb9535cceb)
(ke 5 9 0x19617d39c30c65ccb942778b726a759b631cbd19904a9ce9e8c58c58b7abe9e9532f4d3)))
(br 117
(ke 2 1 0x30ce1)
(br 119
(ke 5 5 0x31c9b98e6185d89b95e6889e95334c15e9b89b95634cd5)
(ke 5 7 0x578579aa18e60c595530d5142a698e15e58d3730c2ee54ca115e519c20e1354d3))))
(br 100
(ke 4 6 0x15715e9eae62dc6198f2a67594d)
(br 166
(ke 2 2 0x815f4af)
(br 94
(ke 5 9 0x11e2cca589e8a591e2ed7d1971b64b8e710a9e8af84d8d3504bb0d51b6a5b16186b7953)
(ke 5 9 0x32e4f4c28956746657d3d44f4639772bc15f4f4d317d39cb90674f53554b))))))))
(br 112
(br 108
(br 166
(br 174
(br 169
(ke 3 3 0x58cdb62436d79)
(br 176
(ke 4 6 0xb58b7314b5b0259c56d7717f30e5dd79)
(ke 5 9 0x315890a16fc50b3a2e45fcc511ec08c3834d812e5790c34dc5e4d5)))
(br 210
(ke 5 7 0x16152c5b4355912b6d68955842e454b12b182e42e4a958c55d37095585810b19422c24a8b09671b585)
(br 192
(ke 5 7 0x9fb7ed686292a5e41b67b8c1a7e142d68ce9526382a4a12e56369c17736d7330630d37)
(ke 4 6 0x5dc284c72a4c48c4a9658563))))
(br 160
(ke 5 7 0x49865a9636854d4b2a58d06d0b92a662ca958c2dc63ca95bd6d)
(br 165
(ke 5 6 0x658c715ebb8b096357c31ab695d54c54c25e5799636d65)
(br 159
(ke 5 6 0xc58b2b32b686d99a2ca39d892ca58cdb18b1b658d5f0db60d5d)
(ke 5 8 0x16530d5718b2cab19b666cc098906daf230d770c35ad5d)))))
(br 174
(br 159
(br 175
(ke 3 2 0x59cd334cd36258b)
(br 181
(ke 5 8 0x2a45c8c1b12c08b9b161a162c6a8d4972888d518b39cc096566462d8934c36d63)
(ke 4 5 0x31666d4d31654b066d9650d31712d4e7)))
(br 165
(br 84
(br 188
(ke 4 7 0xab2e666d3518b60c664b1aa62a6be95f)
(ke 5 10 0x1890b1997444adb326d8ab352bb84d4beaee2c66d8ccb06c0836d8957c63553))
(ke 5 7 0x19915e18ac48758678bb9ce316bfb325dd532acb50b099219e36c2eec1888aa65595f5e4cd))
(br 166
(br 84
(br 192
(ke 5 6 0x61abe5ccc18cb989306b18bb96b19b2eebca6e15b23d7d)
(ke 4 7 0x2ee2e4478f715ebbaf22e2b182a6be9ea23589))
(ke 5 7 0x3226a4c4ac60792bc284c95e4cd312bb8639793122e581))
(br 155
(ke 5 10 0x538324b55949319eb18bc8b1acaccaa6316b585e5735dc36d81)
(ke 5 8 0x16f664c39775cc73af230218d21d9955c61c5e4d315e6496a2ae0facc9790c5aa6604bc9a91b4a9)))))
(br 84
(ke 4 5 0x18e172abb0252cb1b5226e54d711575e54d)
(br 102
(br 166
(ke 4 6 0x55c9f0f2584558c760579)
(br 176
(ke 4 7 0x156b5857a5e595994fca98635793023254b)
(ke 5 7 0xd9864a7e5ad630c362c9faaecc9810658cc8bb98e5585599936d790ab3254b)))
(ke 4 5 0x5b4b09725e42ee5596552c2646256116d2e53f)))))
(br 117
(br 169
(br 182
(br 115
(br 108
(ke 4 6 0x6643054b04098f24c6d5045eaea1a62cd5d)
(ke 5 6 0x49a965a452cb9304ae84c96a2e5752d21712e4f1099574c5))
(br 214
(ke 5 6 0x364f12ba1825e5bf66458d5d52c36430d5d5bc5e463c365ab2de18a34cb550575)
(br 225
(ke 5 8 0xc2aeabf9670a714160d8f0dfa963659916712f19d63cb3b06b18c68619b2186baade1865bd5d)
(br 82
(ke 5 8 0x19955ca596f166b18c117e30c628cd63426ab08e498950575)
(ke 5 7 0xa752c24cdb52d8d1411574d5750bb952b48bbaba1823356f)))))
(br 202
(ke 5 7 0x2a42e4bc89a93d324f10a56349d17a3129e8de98d18d625693643bccd)
(br 177
(br 105
(ke 3 4 0x15d63cf3b264996f)
(br 98
(ke 5 10 0x5a4bd14d55c24ca69690d68a52a49d6345e96f0db575893642c26496a08f624574a5af25a565)
(br 217
(ke 4 3 0x14b2a49312654b560cd36cef)
(br 196
(ke 5 7 0x2ba2d47889d32436cbd04792617211e2e49b36c5f9b21525bcc3)
(ke 4 5 0x18618230c60aea648cd5a5cf1692f4db)))))
(br 187
(br 183
(ke 4 8 0x1ad0ef23c9e8c32d2648d918a5f84d4c328c624b3)
(br 196
(ke 5 5 0xaead25d4ae98a13a3c4b499217aad992c3aba306a58ad8c55d4d9)
(ke 5 7 0x2ea0e7664664ba99207393aaeaf29a8a5864aea1521925faba2ae619de1ce29a648bd19a6d8c33bd69)))
(br 83
(ke 4 7 0xc31792fea58575794d4c539c26aab9752ba698cd)
(ke 5 8 0x15d4d41b612e64a6ad5836d352d2575830e719278b5652cb495d624634ab866aea574d3))))))
(br 109
(br 155
(br 178
(ke 5 7 0x6a465cc49b2654ad16e2e25088d1361b26299a0693341866ccc536581)
(ke 5 6 0xabaae56cbba9a3021875dd4d5741732a55d5c458d41))
(br 176
(br 96
(ke 2 1 0x9a93d)
(br 108
(ke 5 5 0x56cb75354d2945355d6245046946255d534c515d165282628c396562d6d)
(ke 4 5 0x5745749a9722ee5c96d534cd15d19a594c5)))
(br 92
(br 160
(ke 4 5 0x54a9656c4eb32b18c5ace5b4d9)
(br 166
(ke 4 5 0x18d1892c6ae84fcc5142b1b4ec0969)
(ke 5 6 0x14b2ae58c5b54b2c6a5952bb854a7eae8c096d1992754b5742ee60aea1716643058155d35)))
(br 190
(ke 5 7 0x534325110c4a9a4f431569064957575352744d49e85b56d2cec0a6a5945a53d23cc1)
(ke 4 5 0x2d26254b1892e6cbaee26ac1aba0d958d41)))))
(br 115
(br 108
(br 176
(ke 5 8 0x5ba7ac588125e40966b69850cab1a4e862985534314a68d32545355d)
(ke 5 8 0x15d2da14b5045754d3141412ca62a96c585044da962cd4b27a2daa0ad255cae85b8b696634eae895534b9))
(br 105
(ke 4 4 0x9d17229ab484d4b9574304504b514d2e561)
(br 98
(br 166
(ke 4 3 0x5c8b95c5690910b32e55d)
(br 174
(ke 4 6 0x4e9794d42cd77306a593f)
(ke 5 8 0x5845a5412ca9f8b962449972b685c9e2b6a82312505610951025f45ead22c2b2a960bd4d557)))
(ke 5 7 0x13a08d5b44d8b6a6a788c115d1835ccc1926a582049356c2cd4d13555cb9))))
(br 151
(br 108
(br 166
(ke 5 9 0xad9670c30a929589302644f158c2a56d1810c69a56b5635842a569)
(br 165
(ke 4 6 0x294b094a20454ada0b95b49f0b79652ccbd)
(br 160
(br 94
(ke 3 5 0x26e2e4b785cadab1969)
(ke 5 6 0x16e35ac484f8b756c2deb0ada204628a9694152c6b125bca516e6945bca95b563))
(ke 4 5 0x2ce9e8b49e25bc9b8c493d13f5b561))))
(br 100
(br 166
(ke 4 7 0xb196916928cb889308f5a56326e548cd)
(ke 5 5 0x60a22b0866acaa58c58b0ada16552d635a4316b496516d5853f))
(br 98
(ke 4 4 0x1753354d27e1653354b0a69862f569)
(br 97
(ke 3 2 0x548cd58d4d)
(br 102
(ke 4 5 0x16527e296b49023b452a9a14d27ca9161161534b7)
(ke 5 6 0x3c428cc18a089e96eb1ab61666089d27c5a4bd52c5a54d))))))
(br 97
(br 160
(ke 5 5 0x2daba97716f5a41267896f0bd5bc5b92e306294a936563)
(br 158
(ke 5 6 0x2d2574b78ab8608be952b4b122bc325992c6ae84f8b736577)
(br 155
(ke 3 3 0x2ca604578d95dd4d)
(br 174
(ke 4 4 0x2bcc1b065f460cb958d4d)
(br 176
(ke 4 5 0x648d919a5a45a5770c0aae5bd35)
(br 154
(ke 4 5 0x17532ad99e2172c085c5995dd57)
(br 120
(br 171
(ke 4 3 0x1debb9812a4c69525dd63)
(ke 5 7 0x5c4b4b2e59c5c4c51de5a58965d690c95c4c6952b1b1e18160c0fa5f4a95a577))
(ke 3 3 0xc69a52e434cb92a569))))))))
(br 193
(ke 5 8 0x1632e4e496f3643649eab61923655d26a2fa2ba3346cac2a6829a669412e53f)
(ke 5 7 0xa697314d56c5755d69cb92c2a696f26eb1811e5bcd958d41)))))))
(br 122
(br 180
(br 160
(br 120
(ke 5 8 0x499630d53bc618cf162ce91a2745694d093030cd12345cb1e2b56d)
(br 169
(ke 2 1 0x9d6f4d3)
(ke 5 8 0x5e8d330a1aa34d99332678c3199274b68b73643065ac67ac60c31a64eabec58af8c316d3656f)))
(br 158
(br 175
(br 197
(ke 5 8 0x1763c46c8b78bb304b18a930c16e4a8618c717a4e83249529c2dca934c364698699ce33cb3)
(ke 5 8 0xbe9762a46c85497b304c30c317759d830cf1aa31cb79662e21526957d19f5bcd3033cf167563))
(ke 5 7 0xcf0c58c133d650b12ca738f12a4b29992de62d8f06aa9a36577))
(br 159
(ke 5 6 0xcc8b5b165b816e5998e336c599a574d52dcd357c1a65c85b8b30bd2ba274d3354e7)
(br 166
(br 190
(ke 3 2 0x19e35430cd3)
(br 169
(ke 4 4 0x18731230ca958c2a56d0d92ba334d3)
(ke 5 7 0x16eaf9b21b2b58619a6548d50d55c42ee1b530d635c467d5d0c492632430c9f2a4f1)))
(br 169
(ke 4 5 0x57c6899e2da558bb8c73bc2ace7)
(ke 5 7 0x1aa2cc638bb182af99e1830b324d5f39c1666a8679635f426cc90ef2ad77))))))
(br 174
(br 188
(ke 5 7 0x57c678b28beabe739e2b9b4e34ec09770a95f54d163324cf1ce19a778d354c2a535)
(br 196
(br 165
(ke 5 6 0xab344992d45c9ce1de6a84d878a6a678a985999e364c9)
(br 158
(ke 5 8 0x2d4699aa34cbd0d5264274b9062d5334caf95334c5799e4883e8ef324324d9057d8b34ca9)
(ke 5 7 0x5b433ab1a6e62c26577284cf2a66c8174d90af0b3174912e42a634cd932457c324d92a54d)))
(br 184
(br 100
(ke 5 9 0x788c3335632ea16e9f8a68225772d67895e2141de9f93d18654cb50cd2a42a4a9862d532d4d3)
(ke 5 6 0x135254f10a99a66685aca99a65499a2e4d35acb94fc54854a7a4d599))
(br 200
(ke 5 7 0x5ac9a9a92a454cb534c688d526434c534a919a6485956b30657cd9)
(br 208
(ke 5 8 0x5b4cf364b92be5cb5229a6686cb321e23649960415f4fd811814f58b0ad9814f577)
(br 136
(ke 4 6 0x16b6b4b5594a585496d54c39d3f0b94d599)
(ke 5 6 0x16b344698d92641b2b289f8b1afaaf83649926eb5bd23a226535)))))))
(br 108
(br 160
(ke 5 8 0x61b62af8d296e2beba86799e164c28b18c71b4a99362dd6d1990c35d4d3)
(br 188
(ke 3 4 0x17719e3254d52c53553)
(br 166
(br 200
(ke 3 3 0x699371853c581)
(br 208
(ke 4 4 0x4a95f605852da15f6058d)
(br 216
(ke 2 2 0xa958d89)
(br 212
(ke 4 5 0x2e5976bdb926e26458d89)
(ke 5 9 0xa903c4548dab1b1a61a6e5b99d0c365c69869de957c34eb1b12c08c0ada181744186c0b7272585)))))
(ke 5 6 0xb18af98e52c9bb02b28c0833d4b12f6053d13d54d6d))))
(br 102
(br 166
(br 198
(ke 4 6 0xb1ae25489b8f1604598d31564dd816a455d79)
(ke 5 8 0x6495733e2dabd9870b91a6c09910bb9812c678ae21862aca9))
(ke 4 5 0x6653f324a59810baabe3bd79))
(br 120
(br 160
(br 186
(ke 2 1 0xb68ad)
(ke 5 8 0x3121deccac60cf58db92e45697252b7a58d895b424cb1af218e9f8312678c3392b69991bd5e56f))
(br 158
(ke 4 4 0x324d52c6c699916659d35604cf)
(br 166
(ke 5 9 0x55d7916762467d890d55b54b30e5edbd055d79312bbb1a1862cc5c4cf0deb12c8ac605d33d81)
(ke 4 5 0xc497267a9657d6d0cc8c95c557))))
(br 96
(br 188
(ke 2 2 0x9339d4b)
(br 186
(ke 1 0 0xc9)
(ke 5 7 0x1535c57134d5b17154d994f46a454cb894b6656d0995942a434cb88ed2e42b69e873a96b685593759581)))
(ke 5 7 0x17273864941344595812daa99122da5ca8260455d3d34cb5)))))))
(br 102
(br 177
(br 166
(br 180
(ke 4 8 0xef16eb89023246d96b6d4b0953)
(br 184
(ke 4 3 0x1eec09da54ced2e433cf1)
(ke 5 8 0x65cd59521da5c82ccd93c581077b02d48d296e33c26cc33642e4db1da3bd61)))
(br 159
(ke 4 6 0xd39712ca7bad660cdb0db57c3dd2f)
(ke 5 8 0xc35e5653bc1ee59857cf10b33b4cf1961deb2aee60c2ca7796d54c2f2b296957cdb52c54d57)))
(br 187
(br 155
(ke 4 5 0x77877a9a54cbc986649de1de36d7116b6055d)
(br 166
(br 123
(ke 4 7 0x2e236c5b96b5a5b517369c5ed61)
(ke 5 8 0x2946499e5785b95315715e619de19e30cae8aead26c8638ef16e2ad870b0b0e306a99b613a55ced))
(ke 5 6 0xab2bab29533bcc9aca54d6d5e436d810ab059abe78877aa636a6646e55336d69)))
(br 169
(ke 4 4 0x584a6aae30c2ccd93c4bf9b65189b52cef)
(br 159
(ke 5 5 0x1a657c62d83584d557ca69b61613652f06cb3260565)
(ke 5 6 0x67aae30cf1165165302a6b4e6d9993b4c18d54bc0d93c4b357d4b)))))
(br 177
(br 97
(br 120
(br 158
(br 119
(ke 2 1 0x15763caf)
(ke 5 6 0x17b63c2855f354931362842cd5730254ada1962cc50abe67863c9b1975058f14d604a9169324d9))
(br 171
(ke 4 5 0x19e60591196b8a9a548d1)
(br 160
(br 108
(ke 5 6 0xcc93614a314cc8da344c7893274c683e8b55b463cc694d294a9)
(ke 5 7 0x32e2e22da5485495e2da2bcd163c2a42da45ad66799611a68b3a0cb85b4a95accf32c93))
(br 174
(ke 3 3 0x18133aa6971)
(br 166
(br 108
(ke 5 7 0xa51b49b0c48da628c286d30652997192c495230232e54d8f1925ad69)
(ke 5 8 0x32c3557108909b08b284489722e2c2b125097160460431c935cc22c46996548314a92bccf))
(ke 0 0 0x0))))))
(ke 5 12 0x54aa607d2d4c95745481f4b53255d152cc9812d29e831ca95045a4638cb864aba4ea9a182768d9))
(br 109
(br 96
(ke 2 1 0xa993d)
(ke 5 8 0x54ad2604d9534cbaee29a09d1aaa69b2c4854966c79a610a5b8b494d2a45345eb1231eb69b2a08ed))
(br 118
(ke 3 2 0x245412a4cf)
(br 108
(br 105
(ke 2 1 0xa6941)
(br 101
(ke 5 6 0x126528a084da9a6796b16d25e598c553425e59a7a5b85489794124cf1)
(ke 5 7 0x63c26ca533c3066cd4d27abb8a094d4bcb7097a9a31ea08b724cf7)))
(ke 5 9 0xf102d64691614d18f504932a55d2a6504244c4b0254a9a1a22948d2cc5e4628c09664d9e2678d3)))))
(br 160
(ke 5 8 0x3567885c8a99520c7996d5863d536f4f15a4364b49a258457cd92de59cf10614d90ad344f154d75)
(br 158
(ke 5 8 0xa995715f2deb4b8216657c2cd53574604b48d92ba2be54cf162ca93c55f2de634bd95730257567)
(br 169
(ke 4 5 0xba9dab7873aba312356739e25342a569)
(ke 5 10 0x5c4bc9810468ed2e4c109f1a2788cc8c69da548c955d3506adc13c5690c919d3c55d))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube5_ : ClosedState 279 (0x8024000d08000000000000000000000000000000, 0x125b20b200000000000000000000000000000000) :=
(br 157
(br 176
(br 98
(br 177
(ke 5 8 0x2e6574eb0c136c3996e0cd36c971360eb18cbf0d918f36ca3)
(br 121
(ke 4 4 0x27c519b25899a13eae96e13a334bf)
(br 201
(ke 4 4 0x6c95d28c0f2b99761c228cab)
(ke 5 7 0x1b63845ccd905d8f10e157436ccd5cc631b63047884bd693345195d5cc73))))
(br 179
(ke 4 7 0x574b931a3642e589173366b48d59b358cb7)
(br 197
(ke 5 7 0x364a31691465595d3646a8cd0e119a6d8689763bd73)
(ke 5 7 0xb18ef2d65ccb496361458cc7b025ccb70e16242dd7b))))
(br 180
(br 120
(ke 4 5 0x3bd83354344b69265acd52ec354f3)
(br 106
(br 197
(ke 4 5 0x19a2dcaeb065585b8cd0bb57573)
(br 204
(ke 5 6 0x31456db718f6755b69463cc4ada36d6d1de2dc4099a0d96255d)
(ke 5 7 0xda95b2da77aba5b9852b60db60d6d23c5ec2acda96eb383047312e2ecc5)))
(br 85
(ke 3 4 0x933426255d62cdb)
(ke 5 7 0x3ac7999a2ce6887598a62cb909d09d60c5cc9318d0d7abac19460c534a57459cc79735b4b9664db))))
(br 160
(ke 3 2 0xb696d2e58d)
(br 174
(ke 5 8 0x36460ccd8625af604d297259dc16059b197312d79910b95cd990c497678828c6dae60b92d4384a32ad8b)
(ke 5 6 0x78999334a68b99e22e6c5b021e21e2c486cb166656d)))))
(br 112
(br 108
(br 192
(br 151
(ke 4 3 0x5298ecd9732dd9b2e54b0c75ccb3)
(br 181
(ke 4 5 0x17226e126638b29726db1626cb18d9ac22e4b7)
(ke 5 8 0x6cc31d6317213eb9869972d999318f58d6514d26ec19b63661a6c581f4a693e2ba665652e547)))
(br 176
(ke 5 7 0x53462d9b1731b6b598f19a52c4a96610a51a5e12f2e6668c596b31eb6866ac6cc85ad6d16b6255d)
(ke 5 7 0x1635b4a586aa9a2de5742b6b796e050aba6394b35e4dd5d2e4db62459c5ad5d2da23a5b4ae8cd59599)))
(br 174
(ke 5 8 0x172b5813ec0972a39633365cd7134cab973302b583365cb02a39523022e62d4b960c5ad89)
(ke 5 7 0x5cd616642d64f42e49ea8e2e4698ab51c3226bcd35ad65604b5)))
(br 117
(br 109
(br 176
(ke 5 5 0x19b0b727c2da6ca82608c519a18ab6aca18d52c6049d0d957589)
(br 180
(ke 5 7 0x195594b68d0a3ac183654d66c2a4ae9b2a6b125c58b09318b2f4c7)
(br 92
(ke 5 8 0xc0aba2e216d604d9534624b68a586098acb9632fe625370c51c130a699896bd8159436541)
(ke 5 7 0xc12f4a094d2a4152518bb6244c8dec4aca1b2a08c4ae2628a382ba629b2a68b1a824e8ae8cd182264c7))))
(br 108
(br 151
(ke 5 6 0xb4936624604c52dab09810de0deb196e1262f44fa965c8b18b30b323d6f)
(br 121
(ke 5 8 0x3e84991e5c8c511e2da3f96616606f574c528c5845993627c5bc5054729a574604d996d584b7)
(ke 5 8 0xd994151c51d8b2de2dab096e2da2dcc49263161813165c96151c9f)))
(br 102
(ke 5 6 0x2e5650a513e2dd2f0b715220cb31a616534cb72e5470bd2d22345e89f2e565165284f3)
(ke 5 4 0x15d2e5472f43cd473165c926275472e4bd161304b7))))
(br 122
(br 109
(br 108
(ke 5 7 0x17516e15229a132b296ec085ad99316b685498e2ccd30b1b6626cb70a69a6c582e5835b569)
(br 102
(ke 5 6 0x23ca69aa2ba5358b5a42e4b48b48b49726a85c98eb88c096916931d65)
(ke 5 8 0x66c9b98b0b931d71306ae9520bd27411acc82e28eb32549720cda9a548d98c71a12756b62d69)))
(br 105
(ke 5 8 0x5c8b8b16354604ad88718d382b49715758b06cb225a5630b2b02a385a8d9504b7)
(ke 5 7 0x978b597613e599a2316a68b1aca2c6a096e1652dcb9b16a0a82a594ab689f2ccd918b1125acd5)))
(br 142
(br 108
(br 196
(br 109
(br 77
(ke 5 7 0x604bd1422e4598a6b163162cd5d0c5ad259456cb4937574c5)
(ke 5 5 0xd50a731c294c51812ba18a34d4b62cb1b1aa6952316a58c195b574b9))
(ke 5 6 0x1b33cc3cc26d5d24c166a68f329569302302ad95d0b358cb716f2c65756b))
(br 160
(ke 5 6 0x18e6d9522d2166b69362b65a4b79a615226cb70ba9b65b563)
(br 200
(ke 4 4 0x16d1a631d812dd4d14732e5b55d)
(br 192
(ke 5 8 0xbd8a31b62d651cd336cb192f0db53466c58daf5ac1b3534db0b1a9a97b166396f04799736d37)
(ke 5 8 0x3cc9b1a62963065ad5d664a918a534c7869ad64bc366b596ec596f)))))
(br 109
(br 102
(ke 4 6 0xc5ad262cb1869966b497a172428a1)
(br 96
(ke 5 8 0x6042e2664a90c51425caba31e55c4989b62cccad617ac1ad21565a428d370b931d65)
(ke 5 7 0x2e25e8b93321372f589574a906a93a09b2e4c093a498548c095d60cbd62d69)))
(ke 5 9 0x5e9e62145a4bd2aeb589315b63c62d4734c6242045b8931a518a6756b09363cabad21692ba55c93664d5)))
(br 102
(br 180
(ke 4 7 0x1b617663cc5ae658cb74bcb88c19995945956b)
(br 182
(br 184
(ke 3 4 0x1571521b6c5ae65c8bd)
(ke 5 7 0x1735cd81595b91812f4b935228e1735944490acc8584b99b629a5944f8a5a5e59859965644d9))
(ke 4 4 0x1b22e4b965d6536c2ed2f)))
(br 181
(ke 4 5 0x6c9812ca69aaec0b4ab098b6246cd650d35b4db)
(br 109
(ke 5 4 0x85354d95d5835a5410c4952b896d3642ddaf2845189b31565)
(ke 5 8 0x126599b2169634c1a9a25ec49650b7a5ea09b2037a5e518b363cb7)))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube6_ : ClosedState 279 (0x200024000d08000000000000000000000000000000, 0x925b20b200000000000000000000000000000000) :=
(br 151
(br 180
(ke 5 8 0xd532c5997309f0c53551d0c50c532c59ac64088eafa2fe65c6a96324c36465862c9309d5f46397a27ceb)
(br 176
(br 112
(ke 4 7 0x6695e0cd31a67b1658c6656d2ccd9)
(ke 5 6 0x314b3364c48ccac6b69666c99a0b69b266b024742e42e4cd16d0bd314c094a2da4f85c96d2f4b3364eb))
(br 192
(br 154
(ke 2 1 0x758e1)
(br 190
(ke 2 2 0x344b28eb)
(br 73
(ke 4 6 0x2ca1d6e09992e41ead38eb31c26c758d162d6d)
(ke 5 6 0x7596d09f14a5cada6c9630c585caf60cd314f31990b362d9351d65))))
(br 188
(ke 5 6 0x1e6332b69732de1d6b68f50d93ac19a599c2ccaca5e99d31a0cd665652fa5b563)
(ke 5 7 0xa097505cb662958930a5f54d58c624384c498b365650b90d28d5504d90a55bcd91aa62d8d0b56656d)))))
(br 121
(br 117
(br 87
(ke 4 5 0x2e45298a2f4c55bc2a44f9726c8c7)
(ke 5 7 0x5e85c9b24f85099a31453977314d95fc7f0cd23c32c25c3797a0a92945e9b23356f))
(br 102
(br 172
(ke 4 6 0x674bcafe4faee5bc27caf19e628d3)
(br 178
(ke 3 4 0x16d2f62e44693e6d969)
(br 163
(ke 4 4 0x1b25e4ccada2c56d1525ed81)
(ke 5 7 0x34217765cdb5a43c4c55dc674815dd690d915ec5a9a2ee2ee1b654a9ac08604d92c25a56d))))
(br 142
(br 108
(br 98
(ke 5 6 0x2957f27cb29831bc6648117f564af0a506f14a5782e5a55656f)
(ke 5 8 0x16619e6d9065c8a55dc5fc73052b325795234c5656f))
(ke 4 6 0xbd1a615e6aad21525a4cf2e46a8af574354b5))
(ke 5 7 0x2fe628915a427c6995d2da274b7a8eceaee5e840afe574c52bcd9))))
(br 163
(br 172
(br 108
(ke 5 10 0x5fc9f3142e56d07f3857f11e5bcb319609b0a513e629663845b4932bc2cc2cc579c26782cd7f09b33cd3)
(br 102
(ke 5 11 0x2e4c593e26cdb19e2bc5584d8cb18b27c5c9d61d65b4b305e9de5fc679a60ab27d7b)
(ke 5 7 0xcb2ea5c9a6ab97f36c698b93ac1de558d55ecc104797a1a617a314ef36c5bc579963549d)))
(br 192
(br 117
(ke 5 6 0x9b85993e4d97f13e4e8cd85993e5c89b8b92bc34d6f)
(br 112
(br 108
(ke 4 5 0x1366d88b33cb30b2972498598b927c23caf)
(ke 5 8 0x9f126174b933cb512259815e5a99e55855821cb533c1ea24cb523cd315d0a12a4cd))
(br 102
(ke 5 10 0x6c86794a2f44f9b22ac5fcdb5b42cc55af619e778678439652e4589a62ba1b91a44fada2c4a9)
(ke 5 5 0x1de4c9528e86797269830454aae6d86596d4757f2debd96623a316474cf34cd9))))
(br 160
(ke 4 6 0xbb8549796946a96f3656d3322da5d4f1)
(br 188
(br 182
(ke 4 7 0xd92d44d9b316562cd3067b16598bf8b7b3ae1983)
(br 187
(ke 4 6 0x2ca15e598cf5759315d60c19acc8cc99e69573)
(ke 5 6 0x5cc3ad57023d5d38565354d366cab96f0d95345d47797b594f5)))
(ke 5 8 0x1b3364e118b18b6cceb0c50c52bac185c95d27cb33ac6d8cf1a66c8e1867b665cd9962d6d)))))
(br 109
(br 119
(ke 5 7 0x4e8f516533455d5934c13ab98b99821aa5a4cd5dc2b24eac605e93a30eb09d61d66685dccd5a583)
(br 103
(br 108
(br 187
(ke 4 5 0x5b44191e2cce10b32a4b9)
(ke 5 8 0x1a6478384a924c3845494a1524f8595632cc4998b55c23cd30bc9a6bf8b2ac62cc1523053760c9b))
(br 96
(ke 5 8 0x1812d2abaae699735649a983043ada26d650b697920d770c1a3a2b2bb96517731d63)
(br 66
(ke 4 4 0xabaeeb697213631d5911d177384a9)
(br 102
(ke 5 7 0x2ee18e2eeabab21eaa68285570d22ccbb9631fc699725a565)
(ke 5 5 0x11d5cc5eaba15658c9331d81069b02ab82accb1262f569)))))
(br 191
(br 193
(ke 4 6 0xc53165dcc52cc548498b326cd9)
(br 187
(ke 4 6 0xb3312b197231c5589f1af0c497231c2ccab1fd73)
(br 79
(ke 4 5 0xc1564eb3260d9565a70e13644db8659973)
(ke 5 8 0x1d664c604759a615768cc990e38e3ac15dc32cca6b8632ed197315958c5cd7d26a152172564d9625a7))))
(ke 5 7 0x1651d6c1a3a2aeac849b6655c7362c534c1ae60cd17241aee16730e5dcc50cd384b3))))
(br 103
(br 205
(br 187
(ke 3 2 0x364d9384b3)
(br 197
(ke 5 7 0x3858311d5f4b2ada1b27089bb66598608d95641b236460936abab21ea1265655753455c55c93594d3)
(ke 5 7 0xbf9a6306598d314a599b20d3565815fc34d5726c535995f4d355c09b34d575642fa69ace2cdb3)))
(br 187
(br 89
(ke 5 6 0x23c5747f5b559364b904b0f6638b68c526a7886689a9e22d4ab)
(br 177
(ke 4 6 0x18a2a4528d3b666595917d1811df5e5b30d95649b)
(br 65
(ke 5 7 0x3061e24d8b687893614a2dec19de5d8609bf2f2b295919d5b5931932bcab0669c219d2f2559de32d73)
(ke 4 5 0xe12ac6a82ad4d3c43c460afa2da3bcbb))))
(br 177
(ke 0 0 0x0)
(br 89
(ke 5 5 0x564d94dc4dc7895e364d94dc4dce16fd8b1351b23856f)
(ke 5 6 0xab2b22b57924c384b7906578c69591b25fc9b0709595fd8b)))))
(ke 5 5 0x1935757331c564cd1962e620cc7332b9ad2ac8ac8ef60cd5))))))

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H2_R1_H4

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H2_R1_H4 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H2_R1.H4 := by
  intro c hex hav
  obtain ⟨s, hm, hr, hb⟩ := hex
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cube0_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube1_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube2_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube3_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube4_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube5_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube6_ c (not_goal hav) (factMask hr) (factMask hb)
