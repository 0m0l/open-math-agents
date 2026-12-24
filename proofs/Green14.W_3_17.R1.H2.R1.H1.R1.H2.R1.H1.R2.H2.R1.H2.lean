import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2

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
private theorem cube0_ : ClosedState 279 (0x14000b00000000000000000000000000000000, 0x2aeaa83400000000000000000000000000000000) :=
(br 159
(br 115
(br 152
(br 169
(br 109
(br 162
(ke 4 6 0xb12d25cc25c79314698b9)
(ke 5 11 0x34c8914235c971462c42f4ad0b4ae20b16456d3145ccc13f45a42c4fd63426c5e89a98d3055d))
(br 200
(ke 5 8 0x24458ada1695b4b517a08515a628b53c41a65e85b4bd2d45884c83cae25a45e93658895314fd)
(br 88
(ke 3 3 0x16a628ab3f583)
(br 81
(ke 3 2 0xd760c304c9)
(ke 5 8 0x1870a766c61c2ad736ac3167e96d314699361852fe5b4b535c5b417a4d9fa2ba5b4c53ad83)))))
(br 171
(br 193
(br 126
(ke 5 6 0xd0869b16598b916a12a608bf3ac25c5e82c569304db)
(ke 5 7 0x305b316a628c53045a85aaba16a5748d0e291d3149b6942bac58be35c2f4870c962c8897636cd3))
(br 199
(ke 5 6 0x6485b4b13141d6ba8b696262936538e30314fd26cdb)
(ke 5 8 0x26a66cc919f34c4d4c52ec2fccd9d60fd6ccdb03c5c9078b92d9862ba6ba87ea826858b)))
(br 179
(ke 5 7 0x18a0db2e4d362c21d6d35cbb1b6c182ec6dad2c5862d8366d5d)
(br 174
(br 193
(br 109
(ke 3 2 0x75982c689b)
(br 95
(ke 5 8 0xeb11ad298a3f42d262ada0b4ada2d26957f3149b0f35cc26cc9)
(ke 5 7 0x1a61ae5182dc4d96a648c50b766cc55a57f16534c16a4d8629d664862ae604db4e628d362c95)))
(ke 5 9 0x18f5a4db0b7aeacd83f421cd32d45f85a8a33242e4db4d59b05a98a2fc2de7599216e3f4db63d73))
(ke 0 0 0x0)))))
(br 142
(br 173
(br 175
(br 186
(ke 3 3 0x3b5692d45b89b)
(br 192
(ke 3 3 0x5a97edc967)
(ke 5 8 0x2da594b38854f4c110a5f8d1b0617e4f46e56d2d5690c10b52fda50b52ce2fd4504f4b55a49b)))
(br 193
(br 126
(ke 5 8 0x655690b495e6d8bf15e4d85792ed382e5850b497abcb7a30e382b4aca1692bc5f8a309526cb5)
(br 180
(br 77
(ke 4 5 0x3125a8624b53549110232a4a8db314314c9)
(ke 5 7 0xc110a6d8d5464c485d8d19a72ca6098a0c55b4b50c10af2d4d3))
(ke 5 7 0x5b45a834da30c51a65ab022da34c5cc6f5a53147059f69cc58648bc98adea3211a12a698c52d55d)))
(br 199
(br 158
(ke 4 6 0x5145a9a5304304b70c134c1aeb696a62569)
(br 109
(ke 5 8 0x34a34a214c508546469ad2604c111918a1aa2144eb4aa28648a116e136724bd08b1a62744b98a304fd)
(ke 5 5 0xb68bcaba5145b58121493604c5302799190c566d9f)))
(br 211
(ke 5 9 0x61cd28b50c52e22cac39fa504a284b9366d8b396a30462cd31a5314bc85f97532569)
(br 196
(ke 5 7 0x2dc4897e4f4ba8d189b3f45a4910fd16ab2b362ea2dc0bf3155d66c9d)
(ke 4 5 0xd366d7135267cdb1a6e0b365b565))))))
(br 185
(br 109
(ke 4 5 0x306574519927e8c88aeb1e6cd4504faba594c1)
(br 117
(ke 4 5 0x2d4b31a21fa5f8ae98330429a16aae9652fcc5)
(br 93
(ke 5 9 0x31628c3256717e18a1b3314255756ccc959c6343156762c5f8be15f3b45b4ae85d4b557cc921c514af)
(ke 5 6 0x336ba96e57c2cd9b59c21cbf22c1fa628b396a3662eaaf96e3b4ab))))
(br 197
(br 174
(br 109
(ke 5 6 0x3121fa3058f0c160cdd93ee4b1e136d384db0663569)
(ke 5 8 0xd3835c60ad2324a3306c699930262460da159cba8af8a30b95d58f))
(br 175
(br 77
(ke 2 1 0x5a53d)
(br 198
(ke 4 5 0x5a8b95a4b39823b42ce4a8d12dc59cc9)
(ke 5 7 0x2d46fb225a8c95a47e8d9b02b38c28569826f8d30852ec214b55a53d)))
(br 171
(br 193
(ke 4 5 0x5a9a6d296ad29c13f47782b4756cd69)
(ke 5 7 0x1753360b93f469ad2ba8305694f45a45a4ba9fa5382d4a75b58f))
(ke 4 9 0x6cc5b8bb16a2e54129a0c5232a2b3660d67))))
(br 174
(br 179
(ke 3 3 0x325db09335c35cdb)
(br 182
(ke 5 5 0x6ada709b5fda736cbd1a2314609d62be0bf26d691813acb5)
(ke 5 8 0xde8d72fcd0875b1e1ab464c90eb36ccfaf20eb3246958f33e36d7f)))
(ke 5 7 0x31ec696d30466d751faaf86accf9b357d691691822d22be5aaf26745a45a49b5fc3bc5a4db59d57)))))
(br 162
(br 173
(br 175
(br 77
(ke 5 6 0x33a33ac09264f4314bf1b6b681266ab3e15a6db0a09d31575)
(br 92
(ke 5 9 0x18519f1b6c586db0ab4b4e0b15a49f19f34eb686faea3723164fb0222263cb5)
(ke 4 4 0x1692c42d56d16d6042c575)))
(br 199
(br 88
(ke 5 7 0x1ad34cd28355694f4b99722d46b4c29aa3441b6b498ab682e4d3169314fd)
(br 90
(ke 4 3 0x629266b56d0d31695b53d)
(br 158
(ke 4 5 0xb4ada464ed34cfd5a4b917e2d22e4ad)
(ke 5 6 0x628ae9794642d2629fa09b3146bada18a1d65b8ad2746a8bf0c52b49b04d9a62da2b4852e4db))))
(br 211
(ke 5 8 0x2d216eb68d30d32e462cd159c2bcc297ea08688c53ac2fc5b4bc9aa5d45b4c516936c9b)
(ke 5 13 0x5b85f85c8c5172dc9ad2f25a4bab16326b78bab365fdbd0b696e3149f1752d553))))
(br 169
(br 117
(ke 5 8 0xb9ad25e45f8b4ada16d29cb7aea15664453ae66283b56d1fa08513a6d98a5c82e6b698a2dcb5)
(br 77
(br 98
(ke 5 7 0xb88bc95acd96d5d4c5aeae0af25c4b796d17ec8814ecd9a614e6f8c79791e40f220591274db)
(ke 5 6 0x63c6994236cb90509e25686996a5cb16c885896e3c8b116d21cb51b62fcd5))
(ke 5 6 0x3e9a6274db0db0db34ca106dadabc837c4e9b66285f84b8a336c31aaf96d2d4d7)))
(br 201
(ke 5 7 0x4e976cf826c88b2209f1be5c9b6c5abe22c6f9b96cc6d99b1ab57d67)
(br 185
(ke 5 7 0x6cd8b09f2beb396a16ec89561da2bcbb19103ccc566cbf3ac27457dd32be2748c9723149f0c5644db)
(br 175
(br 77
(ke 5 7 0x5689e89e90e5b8b9176cf9aa126644d998a13a2e4274d536c68424d6d19f2dcb5)
(br 88
(ke 4 6 0x24c9d36c5582544e9ae5d88890e2ce64491)
(ke 5 5 0x176b398a344598c696a0fe4e9b61564296a59c6d8852ecb9)))
(br 171
(ke 5 9 0x3541aa4d9621365c8c513d2d58f2f25b46292636c5b5b329a655911670a75d59b)
(br 179
(ke 5 8 0x1726ad41058a9a5b4d5176a0b4e34e34e5c8d76e437ca68d7644366b882e45ab66a09916fc2e59b)
(ke 4 7 0x6d98f5a4b796934a34ad39b65c436d9b19b5bd5d))))))))
(br 117
(br 197
(br 109
(br 126
(ke 5 8 0x27c5b4b081e4a75a4214b0956628ae942324b69362545b49d142136284ab14e28cbd)
(ke 5 7 0xc1aa6ba97313555c302cfab615618a2849d135136314c90d293a5eaba0ab31569))
(br 158
(ke 5 8 0x23216e274931612dc27466cb54d4c10609fa5084e8ad9572a660cfd2e42d4584c12f4d7)
(br 186
(br 174
(ke 4 3 0x324871e22e58318754da7)
(br 176
(ke 5 6 0x16d324688c51692f463c5e85c9ae1662da518bd324fd15316e69cc1)
(br 169
(ke 5 8 0x2e45e8c10bd1727e8b528c4d495324464d105cdd34d4c5)
(ke 4 6 0x2e535306654ad8ad8c195732a7ead231e56d6d))))
(br 81
(ke 5 8 0x63c65454d6d3f4c90b69fa56c6f9fa305690b91beae8ae8ad8b92ba7e85a9826bb0611960cd1)
(ke 3 4 0x3b47e94d2e631e6055d)))))
(br 182
(br 169
(br 98
(ke 3 2 0x156b98792fd91)
(ke 5 8 0x6aca310e5f89f0d728c344a71ac35c5bcc926c6ac6dd8316963d5b0b90c10a33259d09d34573))
(br 173
(br 199
(ke 5 6 0x13a5c9362dc4f82359d09b3145a4d72fc1b63c86bb0624ca3)
(br 211
(ke 4 7 0x60d83574bf3245c8d116931461cdb)
(br 193
(br 195
(ke 4 4 0xcf9893f45a8c50c5605c5)
(ke 5 8 0x1693249b1692f43246d9723445b89b35c325790930bd26cdb1a2cf82344e9ae2e468b6e2d226cc5))
(ke 0 0 0x0))))
(br 171
(ke 1 0 0x171)
(br 166
(ke 2 1 0x34583)
(br 176
(ke 3 2 0xb79766bdb3)
(br 209
(ke 3 4 0x3e8c930231583)
(br 193
(ke 5 10 0x2fc688bd2fc5e8b91a2dd82358d35c17ace93609d3045a8b917abc86489317a598c39693146b573)
(ke 2 1 0x36dbf))))))))
(br 192
(br 185
(ke 4 5 0x26a6097a274b094d0b5574c5)
(ke 5 6 0x18913aad97a2ba16ead9821892dc9a96a2d213aad94d0b28b497e36d5b574c5))
(br 126
(br 173
(ke 4 4 0x306304a11462e4c909b17e254c5)
(ke 5 8 0x16131455cdb17960c13e358b4942e99822e4305730ab2e62fc6449531553))
(ke 5 9 0xed095175585732a69a89a91a464c11a22e655d752e2346b48b4ac276848a9a274c5)))))
(br 192
(br 173
(br 175
(ke 4 5 0xb713936c4e98a274b5162c78b716936d6d)
(br 182
(ke 5 9 0x1d46aad22f45a85196961d830c10d52d45e89e96e5a96913ac386a9693c42d46a89d6e42749c8b56958f)
(ke 5 6 0x9e89d2dda517ab484ea720b72f4b50c7aba78b122bab48f115d2d5890bd694c5)))
(br 205
(ke 5 10 0x6d8afaf2126c68bd312b085ead260c2c55f29a2ea60d5d15d36d8b)
(br 201
(ke 3 2 0x4db66c593957cdb)
(br 109
(ke 4 4 0x5893909f62c4dba6c5abe6449d)
(br 175
(ke 5 5 0x1113565db0645ace13e4e8b4b221622548713622db32d58b)
(br 213
(ke 4 4 0x2d2366c58c1ada62426d8b5a55d)
(ke 5 8 0x15d60c499365a926ab9691915bca695d15d60d8f08894d1190b55a55d60cbb)))))))
(br 173
(br 175
(br 126
(ke 2 1 0x25cb5)
(br 180
(ke 4 5 0x63c26cb5354588c517a3049f)
(ke 5 8 0x4d8c91874d4b55d461cc49837149a8c511a11a5eb3e16e60cc996a19f2c42d53d63d39)))
(br 199
(br 90
(ke 4 6 0xba1025f84d9692c42e4b0ad23e98712e2c53d)
(br 78
(ke 4 4 0x6945889f5053d1f44b85059f2c539)
(ke 5 5 0x694608bd17e788c15a55726d691692fc2c4db31428c595610bd26cfd)))
(br 193
(br 77
(ke 3 4 0x274628bd192169324b5)
(ke 5 7 0x684bd16a9c97519f17ab48cf825cb55a4f30c91672dc4998768c33ed28f10b55a4b1))
(ke 4 5 0xcf96a504b7aa62a6b4987))))
(br 197
(br 90
(ke 5 6 0x15f176d98be09b57c791b309b72d8f0a3136a98ae88715f2ed83)
(br 200
(ke 4 6 0x688c91222340815a4b1314f10c90db314fd)
(br 222
(ke 4 4 0x9d1e23f4bd1722c55354c9b5743c56909b3f583)
(ke 5 6 0xba860d5d4f49336c4e9821b67e9c660aa657c305bf09b15f6358327de9))))
(br 109
(ke 4 6 0x790bd3f427cc10c117a7e93a13a2f49713628d83)
(ke 5 6 0xb485b96a534b512626ca6851abae582fd8f0b4b22e38789530bb2ceaf89126c26cb509b4e55d60dab)))))))))
(br 121
(br 120
(br 162
(br 182
(br 185
(ke 5 8 0x1bf64cba898b3e35ec78d49ad17e628989ee14d31e54cc564431432dcb0a53459d)
(br 181
(ke 3 3 0xb164c43b265d4ad)
(br 173
(ke 3 3 0xce95315369c2fd41)
(ke 5 11 0x3426ed910d5b22b1826c6b9c364553396b78a98d79bb645ab63cb397f1531a164593))))
(br 105
(br 217
(ke 4 5 0xba9713025cc5ad4d0b89765ad63)
(ke 5 8 0x2b4b598f614bc8b5b02b4856cb7b1e18f56c931315ad9b0b7862ac6c7b222b611a2c4cd0b75cda5))
(ke 5 7 0xc7a7a5a8d115b08d5cc5899a1aa5acb891a2d656c9f3345898a1a21915cc245672e22fe59d6b315b3)))
(br 152
(br 169
(ke 5 8 0x19234c183274eb0ae93a5b4d71a65f8b28c18ab64cd598332ec89735b45a42dd97574cd)
(br 178
(ke 4 7 0x1972344a89166c6a4d8ae65a4c5574574ad)
(ke 5 9 0x30e5cc5ac69b3666c759690952344f98a2b465cb999b19b5a4cd60c3362daa098967c504eb0ed5a563)))
(br 117
(br 177
(ke 5 8 0x5e46badaa096e315af5d49e83799a16eb98295890a909d3256d0b294a54cc51692e654c2d5412dcbf)
(br 182
(br 102
(ke 5 6 0x2d661c30ec1aba18a13eaeae618a5b9365f8ab644b4aa617e5cd5b)
(ke 5 9 0xa95049d0a993a648b504daa6244b298a173114a50a996a4f97e10232d3d))
(br 192
(ke 4 5 0x6baba2a4574c499abf95b15b5a4b984a8cd574c5)
(ke 5 7 0x5d4b2b06ad92a1da5f93d0b2ab62b65e56933418a165624a52fc2fec49731731736b4b73354d))))
(br 107
(br 182
(br 181
(ke 4 5 0x2a66fd9113e35b0e0b761d5b14158d9f)
(ke 5 7 0x54c54ccbaa65a96332c2fd5b011ecfb1eadb0e34238ac19b318318956c56d5363d69))
(br 177
(ke 5 7 0x534b5b222d6d29222825a8c4843b3e33ec78498adb1e32452b62cd85b94d0b74f569)
(ke 5 6 0xe0b3e4d56b2de09366c2d56b1975a55d2d665d9b15d6242d466ad26955b)))
(br 192
(ke 4 5 0x34d6516a644b982455d5a56d)
(br 182
(br 180
(ke 5 7 0x3062b58934460d5d17954c54c649793066255b0e0b1254d63)
(ke 5 7 0x61d4d2ba314bf16ead9220da4d8b5b22cf83685944f98a48ae62ba56cb5))
(ke 4 5 0x9b5a5795ac649a61535a4ae96e08f2dcb5)))))))
(br 160
(br 162
(br 119
(ke 4 3 0x2d6c8ad6b39aa6cd731675acd1)
(br 105
(br 185
(ke 3 3 0xb3ad6ceb660bb6ccb7)
(ke 5 9 0xbc9a3172c6ad6366b385e46dac615ab3b360b6aceb5b265bc2d6b7aa62ce33abc8b3ada64d5b))
(br 182
(br 104
(ke 4 6 0x1b32a62a6c895b055b1ab58c8ae61526cd93)
(ke 5 7 0xc697e5f8f718559cc89aa17e7584e8634c99da549b616a5acd7))
(ke 2 1 0xb595b))))
(br 90
(br 182
(br 156
(ke 3 2 0x34e60c34db3)
(ke 5 8 0x611b31923aca934ec2864b066cc3b6c1b421b3345895a41695d4b5ac6162adb4a2a635c2dcb58c958d8d))
(ke 4 5 0xc19794742c68eaea2ead685acb923a3ad8d))
(br 156
(ke 5 7 0x3b4b70db1a65c9ea0ed1b6758d713a688b156d6d09d0d10689da5f8d35b563)
(br 84
(br 118
(ke 5 8 0x17508716d2d2759b610e5f8b71d61425cad20b95a4d158c5d4c9)
(ke 5 7 0x569b60da5c96958c2ceb1a3a17e759a21b60d754c5b5635d4c9))
(ke 0 0 0x0)))))
(br 180
(br 105
(br 173
(br 182
(br 169
(ke 4 5 0x6db1e5ccc182c46d93656997)
(br 196
(ke 3 3 0x628b91ae16e36ccd)
(ke 5 8 0x2d51d6dcc39922dd9f32e63d83047b1e68433ec19b6df8548c799aca8e498318367c31e6a95a655a7)))
(br 142
(br 196
(ke 4 4 0xb518a0db314a923c6a83791a2dccd)
(br 203
(ke 4 4 0x334c1b1e1965b8335c119f674db)
(br 210
(ke 5 6 0x28457ad619ac18b59832a4cf893336b59832d433ed3824d9f2d58f)
(ke 4 4 0x60cb51aa152589832d4c50ad30258ccd))))
(br 162
(ke 5 8 0x2c46ab02cf96a314668d504b9aa3a6dfb82c78cf8e08cd63c56b3619aa9995)
(ke 5 7 0x162668b50cda2236d891a7312b28c4b1e66ac633e3363545cd9733433ecba7a2b4f5))))
(br 181
(br 102
(ke 5 8 0x58d45705912c22e258a7a15d4f45856368c366ce854945315731914c429a514b2b8269579)
(ke 5 9 0x3141b6bc98a5495d47435c5cac60b9a9a54854b827a854a626ec56af21eed799d18568c3dd732ea4f545))
(br 205
(br 177
(ke 5 10 0xc4916dd9a316a49822cdb34e5d86285d8b113666a2217664849b1e35ec189e826cdb33597)
(ke 5 8 0x17367db35344db8ea9a3a0db54d950aeae62c27ab020db1926684daa69886d88731e54d45088aa6324d7))
(br 109
(br 185
(ke 4 4 0x11d63d4d6cd452eca921c1fcb733476d63)
(ke 5 7 0x18f32e11e66ada575791528e82855d4c5832ce13630654ccb82a51d15a335a76ed63))
(br 177
(ke 4 5 0x669922a68899654c4596edd98f)
(br 221
(br 169
(ke 4 6 0xb789b1aeb7ada2dab9866b2e2625b583)
(ke 5 8 0x2da0cb4743353160d5d21c57ada35d8306bb06b78875cc6bcab1735bdb330e2e6b385598363d4d))
(ke 4 5 0x6fc2dccd2a4ab16e3255d0d721d83)))))))
(br 100
(br 182
(br 169
(ke 5 9 0x3ac6293109b28d3126cbf09b152558893344b8bc89b1793ac988c52145a82fccd1972d4d7)
(ke 4 5 0x2e635416a6a8a960c54b06152b195b0d72d4b1))
(ke 5 9 0x1d656cc191a2b4a6877aa67a9524c42d626d9f262694b18306a98b3ab6ca8c1a620eb2fd6365ccd))
(br 182
(br 169
(ke 5 7 0x9b33460ceb2d4ad98f6ed6f3062f84c4872b43766adaf58c18a60ceb37636d97)
(br 193
(ke 5 9 0x2a4db18a3446a8549ae16a1ae2d4d51a2ae8c495d33467d630d58d5334658429b63ad4d)
(br 217
(ke 4 5 0xd53126a8bb58c624eb0314a95ccdb)
(ke 5 9 0x38258cb3ab619634458cdb0c51da548c512e6d8d156c0cb2355b2e6668b18ad96a5cc574cd3558f))))
(br 119
(ke 5 9 0x1a22d61ac59ad62ec4d91a1965b99a31426c15624d6b2bcd5)
(br 196
(br 152
(ke 2 2 0x32e60ccd)
(br 84
(ke 5 7 0x14d18a16758cb90ed33eb08ceab62c6a69d6668768769b68e858ccd15b474d7)
(br 102
(ke 5 6 0x11d0ada3a4daa65fcb98508c556c3145b85090ecb9d616a5944d83f8912dd63)
(ke 4 5 0x910912d68e96a6b85a9d616a31563))))
(br 98
(br 217
(ke 3 3 0x58ccc8a69220f92a583)
(br 72
(ke 4 4 0x2ba334589aed28cb9a215d24cd5)
(br 210
(ke 5 8 0x8e82d51d35c535630a965418f6459951460c60c9b204234a11528e89f33458d31)
(ke 4 4 0x2c66659526232a6698f33424cb547583))))
(br 203
(ke 5 6 0x58c35d8f24463d9956c152e08cf9ae575830eb23a2f2b1858ccd35c33435ca94c553)
(ke 4 5 0x468768d708d58ca690266a3a11a2d4f9))))))))
(br 100
(br 102
(ke 5 7 0x5aae2c68eb195262548d68a95b45b4adb32262ae85b898ada34d63)
(ke 4 6 0x4c42d56d1533ad9505a9d6b693118f58d75))
(br 162
(ke 5 8 0x17938eb58b75c46956b67cb185b95e2c618a59d4d0b39eeb5b6654c34a6cd9d15e3158f)
(br 102
(ke 5 8 0xb19625d90eb58439b663c2ba4896ecf8b08cf963574b696a2f22ba54ca117958cb38b29634c58d)
(ke 5 9 0x16a1aa2457918aae848b3e31eb1aba604b697215d0a15d51d2bc284bc8bc96a59cf50244c557531)))))))
(br 109
(br 160
(br 126
(br 118
(br 101
(ke 3 3 0x2051d0814c425cbd)
(ke 5 9 0x21c5b8e627c60c872a51d1714c415221d1d28a3aca105cca9214a504c4a10a997eb69d6294bd))
(br 94
(br 152
(br 171
(ke 4 3 0xba89b17954d7962d8f1bd65d69)
(ke 5 9 0xbcae65ac2256917904db1665d692a44e8d35d563064ca954c518c1ad219754cb15b460d67))
(br 122
(br 81
(ke 4 6 0xbc897316a99791535a4a10c958458567)
(br 105
(ke 4 5 0x33a59c5d4b6aa65845e49b28444826ca123d69)
(ke 5 8 0x5089b0cfab6ad96d2e62c2c58d2962b48ad85858b57dab25c5e4ce826ca994225d750975b49d)))
(br 142
(br 200
(ke 4 7 0xb12e6665752c65e4b6967)
(br 101
(ke 5 8 0x12eba8b196d6acab2e65e4306ba92e152b88ba8a95b55306f1361630a763cc1936548855a456ca3)
(ke 5 8 0xbc8bcaa6112c48b38c799962c892f2a9aea5b4518c58c5b3a5e4b38b10ba9d61364b9125b569)))
(br 107
(ke 5 6 0x294a918354d752756312e097204c9b7a12eba84b840996b49522756d)
(ke 4 6 0x294152bcada0d25082a4b4aea349422ad8b)))))
(br 100
(br 107
(ke 5 9 0x1712f258c7d23a2b66356907d2d2b682a64d98d1ac56c4e92e529612a456ca3)
(br 122
(ke 4 7 0x2d24b8972145a4ad1a6b88a30b214625c81)
(br 82
(ke 4 6 0x1750b23acc6975474ca8635531d6b685f8cb58ca9)
(br 142
(br 188
(ke 5 6 0x274654ad14ecc86548508567c568c3b3e4284b936142214ad6f4a9)
(ke 5 8 0x19915a6b5751752a40fa2b59905fb3e5089709726c538fa5cc284ad2a569))
(ke 3 4 0x4f93e4d8fa548bf)))))
(ke 3 4 0x9525c25c85175274bf))))
(br 156
(br 122
(ke 5 7 0xb904492ec19763f9722b425c25c9d2f55f05e93a2b4a10ad13a5b8b68ad1572f4d3)
(ke 5 7 0x17a2741a65c8ed069972b68a558c1525b8bc95b2fc52ac654b125e8c5ab6156c19732f458ca55b4eb))
(br 162
(br 84
(br 86
(ke 3 2 0x5c8bf2e4ed)
(br 118
(ke 5 5 0x12e284b70b69d611e5e4a52fcb39561562c8bf18d284b9)
(ke 5 7 0xb68528c8973534162528da214d10eb0d36c5751b95b4bc9722c49d)))
(br 66
(ke 5 7 0x1695345d0fa474b90d89724e8ad1da09757c174b71a22e4b1)
(br 88
(ke 5 7 0x29ac29aa4742eca515a0d134c5b89b1c95b49d0d31362e46d)
(br 92
(ke 5 7 0x2dc7907934c2ad6d1e41e4b709534c590b693a2b49b03e4b71858d)
(ke 5 9 0x2fc5689b2f25f8ad09b1e4bf15ab693a2ec0bb2944d8f22b430a4e9425b9aa16d634d1)))))
(br 84
(br 180
(br 118
(ke 5 6 0x1891672fc50972b185f83e9d617e42ada189284558b7214c68c68ba32e368952fd1d)
(br 74
(ke 1 0 0xad)
(br 142
(ke 4 4 0x34d835b4cb8de8b19eec48ad)
(ke 5 7 0x18d2621ee19726d312da31e3dcd715b2a633ec1b7ab68d89631125d5893acbd))))
(br 152
(ke 4 7 0xcdb2eabb1a4e8b195a32a6482ae4d97228cbd)
(br 117
(ke 5 6 0x1922fc325190bf18b60d8954c16d3449d65474d5362cab85fac65ccb9)
(br 177
(ke 5 9 0x11d2f42ae6baa665415aab8bd34caf973106cf98d08f1ae59cbf0ed284b9)
(ke 4 4 0x1574746f8d754ca511d0d355cb9)))))
(ke 0 0 0x0)))))
(br 140
(br 162
(br 102
(br 175
(br 182
(ke 5 6 0x27c9f136d68d114a6b591302548a687bb1e55827c58b1656cdf)
(ke 5 7 0x5a49f5758b1c5302c898d1675d46342a5912ea60573))
(br 169
(br 174
(ke 4 5 0x17f21d73664b685099d5a41e579)
(br 188
(ke 4 7 0x1730ab28456b3229cc89751a6da8d5ae6664a9)
(br 185
(ke 4 4 0x31eccb16665750b15a42ac87)
(ke 5 8 0x33a56c6758f071b1eccaea58d8b0bab22bf87142b4115b5664664d362d690c59622b56d))))
(br 181
(br 174
(ke 4 5 0xcd8a722450b1a302142c693e11d66485)
(br 185
(ke 2 1 0x1b91ccb1)
(ke 5 6 0x5489f13ecfb720ab66d8d054b1a31a4f8d6b48a70e32a42a5631a25884389f04fb1659cf71692c4ad)))
(br 199
(br 173
(ke 4 5 0xc095a5cc5bb026655d19f5e45cd6d)
(ke 5 7 0x2d25cc26c2b4174b718b2ac214c55cd5d0c58a15ccc59a68e8d518b66d63))
(ke 4 4 0x1695ccf71a6b3b36c598d3225b563)))))
(br 106
(ke 1 0 0xd3)
(br 92
(ke 4 5 0x478a962c509672542ea5b485294574c5)
(br 98
(br 117
(ke 4 6 0x58d5d2f25d5531795acad973)
(br 107
(ke 2 1 0x26cfd)
(br 82
(ke 3 4 0x15b5e4b193612e29cb1)
(br 77
(ke 5 7 0x34eb4af269ab619b5a58b63c63d7f58c5d4bf83d856b3234d79029d9b322bcac6a995f)
(ke 4 4 0xa98d31cd6b09f54c698e6c58bf8b5af25cd63)))))
(ke 3 4 0x14d2a4b690a528ad)))))
(br 126
(br 117
(br 100
(ke 5 5 0x5fada2e6baaa60c3af2b6ab609f2fd1d3065b4ab0c528d5d)
(br 102
(ke 5 7 0x2ba558f229c2a4ab18b574ab284448ba0f22a4574ab1a45b4a5)
(ke 5 6 0xa9ada5a447426cb693eae9616545095319558d691463163985f8a169d5d0a91ad1a465481584c5)))
(br 107
(ke 5 7 0x5e9635a58b2fe58c58d8331aae854ac21532a454c6099a192a995226c6094a15f136584a92f56d)
(br 142
(br 174
(br 77
(ke 5 6 0x30a508c52f2ad8cdac618ac18c78569a61922f4971532ad8b)
(br 102
(ke 5 6 0xadb8e518ad17329c634a167c2845fca758c28c568ab18d2858b)
(ke 5 9 0x314b58c52ac5190a2543244295a284224bd16331a1f4c1)))
(br 173
(br 184
(ke 3 3 0x162d297a31569)
(ke 5 10 0xb9b3ec198b5a5a535a1b12a44db2a2dac485b4bd61462c335695d4136334ca8c55a579))
(br 184
(ke 2 2 0x2d25e8c5)
(ke 5 8 0xceb162d21526bcc12b59932267569087664bd5b432a2c5695cc316b6b0a14a2b45a4c116233575))))
(br 182
(br 169
(ke 5 7 0x58b125749b0559364f83596306b5e4cb0890c590e3595a0d326cae8448b12b48f)
(ke 5 7 0xd6ab65c4b12ba17a162d6abe2ba2d2af93e19922589))
(ke 5 6 0x8711e5c4b126c21c26c8f2f4528ae8ad3121525896e17966ca7)))))
(br 102
(br 117
(br 169
(br 174
(ke 5 6 0x29c4f84296e324584ab0dec58c59565b41425599258c9b)
(ke 5 6 0xbaac61bd6d58c64aea3594d62cbc86b5a45d42e455ad2c48539691615d573))
(br 174
(br 68
(ke 3 3 0x8f29c4d8a1)
(br 79
(ke 4 5 0x2ed8b30217664862c8e942608c68a1045254b9)
(ke 5 7 0x692ac5d9423042e6418a11565c84186f156284950a118328cc9)))
(ke 5 7 0x31614ec7ae6c1ad2cc85cada1122858956c2b64fad614e14ac4ac60a758c6356b0a92d2b986256960d4d)))
(br 111
(br 81
(ke 3 4 0x5a5830a7574b095b)
(ke 5 8 0x29a57c535832da15f15a6256d15a479aa2c49b08329c2c55f58c23a27d8b5746245889f56d69))
(br 123
(br 180
(br 177
(ke 4 5 0x56936c48a11bc23c6249b2c466ca7)
(ke 5 9 0x2f460c60cbfa9a142ae8ad142378c785ea9a4d8b162d1d15d5cc0ab62c589736256d))
(br 198
(ke 5 6 0x1635acc4ad663cc18b1b36ae8b696357c1242d68e9732a54d)
(ke 5 5 0x15d1755855f2ba302cd858ae66996b2be10626d9b58c7f)))
(br 177
(ke 4 8 0xb495d54cc495f18f2be5e4830de4d8a7)
(br 192
(ke 4 4 0xbc8a95e5691795745e561)
(br 182
(br 107
(ke 4 5 0x16229420ca31e4588a314a2a49f)
(br 197
(ke 4 5 0xab23c528c49362a65189f)
(ke 5 7 0x38e56c8330e57d9f03e88b1cdaf058af21cc2a6e393647827d8d2d2574a9854d5d26d9d)))
(ke 4 5 0x14d316b994d5a42ac4797957462d5b)))))))
(br 96
(br 142
(br 174
(ke 5 6 0xfac1b063149b10a181314eb3cac79a72d616d795835a434d8d)
(ke 5 8 0x16e17338d690c1aea7587596d60cf289b09b2b41a6c59622c6628bd5a55b))
(ke 5 9 0x16116913eae86a83e9aa5cb1a5745e8a558c1f4d48a53ac18127ceb09f153294d717a2b56d))
(br 192
(ke 2 1 0xc566cbd)
(br 117
(ke 4 5 0xb68a99a25296919f2b642973474c5)
(br 107
(ke 4 4 0x23a5c92eb691d18331569)
(ke 5 10 0xb697215a33e2b4654a999562d9d214b98b9b4aa698a8e8b188e9365e82f4b95b569))))))))
(br 175
(br 122
(br 105
(br 80
(ke 5 8 0x1752d251454cc099f1ec8767c7f11e33e5f97305e8f64bb360f228a4e9aa13d2e4f9)
(br 71
(ke 5 8 0xcf8fd59476dad19766d632a61722f49b2d60a28f25c8b7049b225689c9452ec0bd24d8f5a58b)
(br 53
(ke 4 5 0xcd13a2a42ca4b95a9c8a913a2b4bb16515a54cbf)
(ke 5 7 0x1721452e57312e274b73165b92a13a498c599a3fb3e5c9362d254ca909b25c59))))
(br 95
(br 126
(ke 5 7 0x5a45cc479525689d54cb284b93e1425a4258358851ad9d1635e4b38a11ccb1)
(br 162
(ke 5 8 0x9d1945cd5767c812a4b98ad5b42a4851633362a4ad82549d2c4970a92ec56cdf)
(br 180
(ke 5 7 0x1af1833e48f634f911eb6aa6568b12a43365496325c2a4bb)
(ke 5 8 0x15a7c96316366ca993a1a22e4bb0bd2844e44f8c21fd7513e5cb3e1915d4c1aae30658d8d0b9604a9))))
(br 126
(ke 5 5 0x5a47b2cab49624b89f0b116927c24cad3165849f54ca9)
(ke 5 7 0x5b42ca176c685493e3f99a5c49b06b2f45d8a984fb1acdb3e54827ca92b462cb68bd25d69))))
(br 162
(br 105
(br 102
(ke 4 4 0xab2ac7f1672dc2ac8f0ab2b623cdf)
(ke 5 8 0xa118b181284b9274568d3b16b48b6ab61be5c8c5b22628fd0a13024e89510a5c8fd15234487))
(br 95
(ke 5 6 0x428b12d2b38b99425c813a509aa4d82a64dada628ab87eada644d7)
(br 98
(ke 3 4 0x6956d15364450969)
(ke 5 8 0x2e48f0fecb89b27c1fcab16e6685b93a19a27c5885b4b9142769520ab16910e4f99a35cfd))))
(br 107
(br 100
(ke 5 6 0x1821965485293eb69fa0ba98d54d6d2740b91fa4f9655b4cd)
(br 80
(ke 3 4 0x19ac189b2b65f98b)
(br 95
(ke 5 6 0x644c08329912747eaea574a53069c98d15b3f43f4548bd5a56d)
(ke 5 6 0x2f45a4a90a933460825d6d2f4a901fd632dccd165304fd))))
(br 102
(br 100
(ke 5 8 0x62cdf0ab152294e31fc5d8a98359fa2e43f56927c5a427cfd37d6d)
(br 105
(ke 5 7 0x2e662c56963035b164d8a10c58b490e4d8ad91e6f8568b108f2acfd)
(br 192
(ke 4 3 0x4f8951565489b17927ce3)
(br 182
(ke 5 7 0xbb16e294314ad0ca584b713e5498b27c27ccb18b644b295632269427d6926c3f44d8d6aea57479)
(ke 2 2 0x20c6589b)))))
(ke 5 8 0x8f1425497e09d2fd5d27204daf25f8768bd285690bd09d17a5088f18a698c9)))))
(br 135
(br 126
(br 152
(ke 5 6 0x2c4c78c558cb59632c4b5858b0665d695d57562d830b1196b8b36ab85a4bd09b3155d)
(br 162
(br 102
(br 79
(ke 4 6 0x1575d4bc96d18b5cc2b48754c62d6b)
(ke 5 7 0x31e0f25b98aa98225532b4136548ad66c54c205912ac15a5b8b89790b75a49b17923cb1))
(ke 5 10 0xcd94a2e2ba9692e25b4bc8bc96d6455326c4f98a15334cb1))
(br 107
(br 197
(ke 5 7 0xae4d99212e6284d97a2c65baa612e32c334b718a28589)
(br 177
(ke 5 7 0xa904d9612a4c50b69526490e2f44a854c9b2942a65496e1365099a0a5594c1)
(ke 5 6 0x18963cb2ab607d3258f17a3146092ea984e81f5532a56b)))
(br 177
(ke 5 10 0xbc8b4b124d9830de3162b95b26c588a512a2a4b70295533364d8b71fc26c87)
(br 67
(ke 3 4 0xab8ad2d634aad983)
(ke 5 8 0x62c62d691f55326c1e43f8b732c13e408528f262810c9f0de2a64d95a1532b6bc856d7960c8f))))))
(br 117
(br 98
(br 169
(ke 5 7 0xa28792ba2e62dd731e56d1922e6509691751523345844dad227589)
(ke 5 7 0xb89610cd594648379420cd1a59115d09b5956905115d284584a681bc8114226ccd5a589))
(br 91
(br 102
(ke 5 6 0x28c4f9720f20dead91e0f24486244f95356c9b07b16365c95)
(ke 5 6 0x1822a4a99893b4514ae93a2a6ad9654e4ae8a9982274bd))
(br 154
(ke 5 7 0x31631660cb90c917e2e49d16d2a5755e5532e25b4b585eaca584c1)
(br 182
(br 84
(ke 5 7 0x169624172ad93e1926256b07b0b927d831366699128a322b498918b5cd53)
(ke 5 9 0x14a2f41024387f2f45293615326cab0b927ccd1632a6608665530f226c2e6a9b226249d))
(br 196
(ke 5 8 0xc5856d690bd2845c85e9126695b1dab48ad99a2d2b18b4a9a0cb8ca66ac2548cc866aba2a49d)
(ke 4 4 0x23d572b65845ccc18c798356c9f))))))
(br 118
(br 162
(ke 5 6 0xb1b2e1b931a5cada31a5c942172b684f8b95a4a904789f334c5)
(ke 5 7 0x32e5bb4a16eb485c8f22c21e4379522d2628418608a9ad25496e1526689d2e563))
(br 182
(br 102
(ke 5 6 0x1bca31a723c2c21fd8b27cc58d70dead8b2837b4eb186454d0ad1f463d6954c9b)
(ke 4 4 0x1722622a49b35cbd0a9272514a5))
(ke 5 9 0x2c6588a51692045a489334312b18625a731e4dac66693106b99aa295213130535)))))
(br 180
(br 105
(br 122
(br 102
(br 169
(ke 4 5 0x2f49b1520d65686494e14e2a4b7)
(ke 5 8 0xd24785b8448de4795a6a85e95216eb283256529c31e5956316560cad8b88bd26229c548ad66c9b))
(br 126
(ke 5 7 0x9888f2f4324ad12a65d1d56ccbb16a9866c9b58cbd16e2b4a1)
(br 84
(ke 5 8 0x5c8cd9734744b8861bc7b0864c49b0cbaa6b097a1533665ea9a11e2f42f49b2b410e5e8850972b4c9)
(ke 4 4 0x16d2e45e85d8b92e4508ad21545))))
(br 102
(br 126
(ke 5 8 0x1420de2dcad0a111e21c4a9561122847f0a123cbd197306558624b88fe2f4b126c284648b8962594a7)
(br 123
(br 177
(ke 4 5 0xc59362bb06594c4aea11e26d8f18b18b1ad6b)
(br 181
(ke 4 7 0xad6348f142316a29911c75e4b0973)
(br 193
(ke 4 5 0x136439422ba47b1614e5745749b4c45756d)
(ke 5 7 0x29a0ab1564394eb9967136cd815aab9611360de26cb162d8f))))
(br 83
(ke 5 9 0x2a64d8c199b2624384487911d2e4790792a44c4c494243885162c58324872ca2c563)
(ke 5 7 0x2a61acc195b152112568c186b0d50a91ed5b03c8d65893615d60c10e26d9754cab))))
(br 152
(br 126
(ke 5 5 0x162628478ab2f42c4c5aa660cc50c1aae66c8f1975e5532f49b)
(ke 4 8 0x7b893172b19832a64d95a60826cad2a44a8bd))
(br 142
(br 126
(br 94
(ke 4 7 0x28456cc595a5746f55b69c325912ca58c9b)
(ke 5 6 0x538ab3146497124cc11424d857497324ad0b18732541366298b5c4b1))
(br 96
(ke 5 8 0x21c95634a117211e5684298a06b69c2b460d5d3dc9b1852b65cd65)
(ke 5 7 0x5c8b962c9b1922542e66a8b595aa2823c9517a42837cb90f210a136136429be0de214732a4c5)))
(ke 5 6 0x163574b18b19fac58c799556cc513d16d15d3554517a1be0df58c8f2b4b9)))))
(br 95
(br 126
(br 96
(ke 5 9 0xeb0eb2a60d2c689b1629886bada0872b4451bc2b6548b19623a8378da2ae4a98d09526d1d)
(br 84
(br 88
(ke 3 2 0xc19924d8f5)
(br 142
(br 198
(ke 2 1 0x851acc9)
(br 77
(ke 4 6 0x179262c1862b2ea9898ac656c2f589)
(br 220
(ke 4 6 0x1a560c60d95336ab9630bc95a5cd53)
(ke 5 6 0xc78c7ab654c2da654ad60cb995b2feb5b4a6542b48560c26237b1e625e5))))
(br 196
(ke 4 4 0x6546958c58d6d16d09b2f531)
(ke 5 7 0x1733d4b185ea62514614ca96d16d173654f531e2eb2e2da62936635310c551553))))
(br 94
(ke 5 8 0x1ae8e9530894c4b693658426c54c3788e936509161ea58885)
(br 75
(ke 4 6 0xc19623064389b050a3a62856cf5136648d7)
(ke 5 6 0x75aca4749b23a4284d9be5098a23a0855c4f52c437c16d214eb574c9)))))
(br 84
(br 182
(br 169
(ke 5 7 0x13135e21cddb1ed589889715acb865d8915a4c5830ad56c67573)
(ke 5 7 0xb18b1a3ac7832d9f29ad3a3a3e5831315cc60c3ac6bab658d89))
(br 196
(ke 4 7 0x2f4584b93b4c52f4a696131a758b194d23a6b931)
(br 203
(br 169
(ke 4 4 0x23a8eb2a2c5bd4c43b456b1a0a72b545)
(ke 5 7 0xabb362b4408c6a625cd6363c31e8e8b9b366555b0b190a26c2624d9b92b68e8474f52c583))
(ke 5 10 0xbd01cc855fcc798acf98326217a31573474136474c511d60ca98ad0eb5cdb3))))
(br 96
(ke 5 6 0x13623a4a825d5b3b45687583792a3ac852ba8e88e95d26cc5)
(ke 5 8 0x6282ed451e42e40ed5acb994ea29653acc51535b485))))
(br 126
(br 102
(br 85
(ke 4 4 0x35ae6508ad18b57462ca7)
(br 83
(ke 3 3 0x18b66d632ca2da2855d)
(ke 5 9 0x15315a5ccc585497360c2a6b697f1635e42f2aeb066555323a5945898756c37cc3b164d85095d15a5cca3)))
(br 142
(br 173
(ke 5 5 0xad0872a426c2b46f28cad2b46f06f2f42f48525c1f4b1)
(br 174
(ke 4 5 0x6343147310e568a12145b4c5862d7960c9b)
(br 177
(ke 3 3 0x419362842a4a7)
(br 185
(ke 4 4 0x1461f55325d532a58330a4f8a7)
(br 169
(ke 5 6 0x28c3164f9520ab62c2a4cb95a0d6204bd784f597562cc28c78c5b06b6906c1ae4b16c78d765c97)
(ke 4 6 0x33e12ec5b0625ccb214588cd936c5b1e0ad62d6b))))))
(br 122
(ke 5 7 0x15225cb98ad18b25d7109b0fa549620ad26cb9aa6097654654850452b49f02f55b25d65)
(ke 4 6 0x5582a59f2e6ca9d63061f4eb07d25cb9aa62c56d))))
(br 182
(br 84
(br 169
(ke 5 7 0x1755e4f52b498856ae63145e820c9b1462ac21d7317327ccd)
(ke 4 4 0x56dbf0b160d8b32d5b34e8e8c79a70cd2c54d))
(ke 5 7 0x60c588d509b3066686b979335c312e1025745e8fe31553))
(br 84
(br 203
(ke 5 7 0x173654cd09f2b42b4b999a1ea2b58d655531632a65e832ac7aa630a5d58309756d1d)
(ke 4 4 0x75826ceb67c6f9732151d))
(ke 0 0 0x0))))))
(br 105
(br 122
(br 202
(ke 4 4 0x142c898d2a45b4c6a720a7324fd)
(ke 5 10 0xcd21c509712f2ab9672e428ac7ac653433565167066b3663cb91fab085f8a12f228a988514a762d53))
(br 126
(ke 3 2 0x2a6628fe2dccd)
(br 102
(ke 5 7 0x5394e654214b9162a2853aae042b36538fe15d21ca1)
(br 92
(br 63
(ke 1 0 0x145)
(br 83
(ke 4 7 0x2c6ae8a905d5143c86d0a2942428ad)
(ke 5 7 0x21c7b83dcb72ba8e9630da43b1a04e9ee43aae13a2fc31e7b95b2dd45)))
(ke 3 3 0xc128a5094521d1d)))))
(br 126
(br 177
(ke 2 1 0x18f63ca7)
(br 117
(ke 3 4 0x2caca91d2ca5f89f)
(br 102
(ke 3 5 0x15d2b4b693e28c62ca7)
(ke 5 5 0x28ccfb1a21451abab2aaecf98b25c538a3584f519f27c628e663d99322c597e29c4b8a33d56d))))
(br 117
(ke 4 5 0x5b5612daba95266c5f93a13166cc14d4574c5)
(ke 5 8 0x18d2baa98fe28d6d18a3042da7a91d0a316129c5b49f334a9)))))))))
(br 169
(br 91
(br 117
(br 100
(br 186
(br 62
(ke 5 9 0x38daf30e2a425460a1e504b487910f21c3bc1ec9531621d73)
(br 101
(ke 1 0 0xbf)
(br 140
(ke 5 6 0x17e4e8a90d72d41ae5a90e2845f93a2551d19915235ccd)
(ke 5 9 0x10eb68cd06f3f42753520462cef0811de1dea0b9e57428573))))
(br 200
(ke 5 6 0x62ca32042fcef21e4d89509b35ccd0b69e22da06f26ccd5a5310c6ad233573)
(br 193
(br 102
(ke 4 5 0x5e4b68b9a620ae2ad8b1732baad85a4bf15661c9b)
(ke 5 7 0x1412e63f4c383f5956645cc61cfd634464c397357435e28d6d32a32a6f4b196d65d69))
(ke 5 5 0x3bcf11de6693110f0cd0cd5b51957454b1a31a7e866b3257573))))
(br 98
(ke 4 6 0x4aa1e1e2b984aa325a4cd0b497e5cd91)
(br 102
(br 120
(ke 2 2 0x19625459)
(br 140
(ke 5 8 0xab0fcb09525cc61c5585e4a7196b98b20fa23c951225ccd7b16304cb8baa3a58d5d)
(ke 5 6 0x2c664458d5d56cd765ccb60d312fc32cbc96a2ad69)))
(br 113
(ke 2 2 0x4f4768bd)
(ke 5 7 0x5a90e1e57505aa323c43165ea1e6b8474b523a508b4a622822449b5a4d72f44c4ed057304bf)))))
(br 107
(br 120
(ke 5 6 0x2b69ab1e61c45a9ad58af90f62c9b13d19a6584e96d192204b1)
(br 101
(ke 3 2 0x34d8b57c7f)
(br 113
(ke 4 5 0x2c5872be4d87b2d4254d3)
(ke 5 6 0xc8869b1617e0a34649d26c5a4a2ab63165046997528aad9412d42d49895b5a4f5))))
(br 177
(br 101
(ke 4 6 0xa70cd3b4af8d32c4c593138c4c4f1)
(ke 5 8 0x7a8b486a9e23b44c4e35acc58c926225c25caf931304e31e23349b))
(br 197
(br 113
(ke 5 6 0x13d1752d4cb2ea1aac8a8a30e32cc157cb50d55149b2c41828e8c928c60d31)
(ke 5 8 0x3f9ea6a8668ad98327a5cdcb1262b5753d4d30cd2d27682be6690f26c5d4ab19628cef))
(br 152
(ke 3 3 0x6ccf11da3bccd)
(br 162
(ke 4 6 0x334ad89b2e6519de5589b1a638db3)
(ke 5 6 0x7eb661aa4d98235466b22334d31c6bab661de43a3a1733d4778778e326c6bcce8c56cd6d)))))))
(br 67
(br 106
(br 120
(ke 5 6 0x3bcb11ea1de63d6f16b1fccb3343d55d2f21424d973514bf0cd574b522c9a96b2fc5b5890972c4d7)
(br 122
(ke 4 3 0x1735ccbf334b997e2b545)
(br 119
(ke 4 3 0x122528bf334b119a6589b2fd45)
(br 111
(br 180
(ke 5 6 0x156c8936c4b12c8ade5b466936c183358362c2ba2b4cd56c51493)
(ke 4 7 0xbc99b58cb6849b1609362d450ad56d5f))
(ke 2 1 0xa28c1)))))
(br 124
(br 111
(ke 5 7 0xbaba6b6b0665c5b55b316af8afb221ea1022ac474932d569)
(ke 5 9 0x5eaea0936d5690ad97ab982b6589a228254aea2d29c8912f418b4642757522cb9169304d702f4d33d4cb))
(br 136
(br 107
(ke 4 5 0x514669a62fd691920bd43ceb)
(br 117
(ke 5 8 0x344ab09b464cb956156b999a32c2626697e0608b532c558cb99ac58ae9694c4c9)
(ke 4 5 0x4c4c8a8a5a4988548989a615658d5f334df)))
(br 88
(br 107
(ke 3 4 0x6f9be335690973c4c9)
(ke 5 10 0x9334c3f46682c9362a45962c5a47d4742acad9023bd69334df06fad2988f50d33c4c9))
(br 100
(br 186
(br 122
(ke 5 7 0x2da16a5a8a33f54116d18b3bc3bdb35a456d5f15a1a632d73)
(br 117
(br 119
(ke 4 4 0x2f5792fc66c9b1732f4cb62c5ccab)
(ke 5 7 0x62c5857318b4d42ac359fa3165cc5cccb1aeb68cca3a19ad6a325cc1f5351735b55d))
(ke 5 7 0x282bcabe8e96962c5a4b95b456ccd37c25cdf26cad86f9965acd702ac60c9b2d67e98d474ef)))
(br 102
(br 117
(ke 5 9 0x3364d97932e56c1bc5b48cac63597e27c51832ec5aba2d2989560a12ad73)
(br 85
(ke 3 4 0x815e462d5f1312a4df)
(ke 5 10 0x262b4826d5d15aaf8a95a4ad9be15f26cf10284bf0cdad29893662cef078865d8b3bc9893656cd3)))
(br 193
(br 111
(ke 3 3 0x15b15a3bd6d2be62d5d)
(br 107
(ke 2 2 0x1d6ae931)
(ke 5 9 0x4c462c659ea634b496d0a12daae96d3c4ae9694c4bf0bf27c5a45cd5d2625185e5732da4c42558b2aceb)))
(br 95
(ke 5 11 0x16d13574d790ef284cbb2216d274c6a625744d4cb96d5cceb15b1424c4df18f1be5acd7)
(ke 3 3 0xb6a62c59be2da3f4eb)))))
(ke 5 8 0xbf5a4136499265a4ba9ea1693bd6b34c3bcd11832ea3441de5b4cb97eb48ab3ac274af9690bf3acd7))))))
(br 73
(br 95
(br 173
(ke 4 4 0x7a87a936475692be1828e85fcb1514d7)
(br 181
(ke 1 0 0xd7)
(br 77
(ke 5 11 0x37c7a91d2c65086b0f523c9886f98a26264858d9734c37c37c69b361696ac8f0ae1ab37c78abe27cd7)
(ke 4 8 0x732625147e93113e57dd3066c5f6cc39b7658c8b))))
(br 88
(br 107
(ke 5 8 0x2745d4d321e3249b28a54864919098acab489f3049c8a28c90c95b4f1)
(br 113
(ke 5 8 0xb4982b48fd2be34c634b49365aa3a16a1aa698d151434d31)
(ke 5 8 0x1360bcb368e98b3bc9893669809134c8b07d131244ab62c1455a48e9a628aa082d57511d5a4c926cdf)))
(br 158
(ke 5 6 0x474e31a61826b83c4d70c12e4d50a28479a66a86a9be5a86b91d1ea3acbd)
(br 81
(br 107
(ke 4 7 0xb48d625cfd2ba2ba4e9921693248798a21e464c1)
(ke 5 6 0x119192759a216a1925c96a3249897a19243cc138c062a3a4c569324df))
(br 193
(ke 5 6 0x4c4d32b67a8e31de2be3c4d762c38c2d58b2ac3246884d4c935ceb)
(ke 5 6 0x6b86b9ea3bc648c1474324d728a718538ab10f35ceb))))))
(br 85
(br 117
(br 100
(br 186
(ke 5 6 0xb98cab062fec69355cc2fd6d5bc2da3e9c60fe38d8b)
(br 193
(ke 5 7 0x77afe4d59532eca93e5b5731350b4b2e4da6209b33427d3112a7184f85c84f9422d24d99a2558b)
(ke 5 7 0x173474ae8b98a13343356d15d19a9898b17311d0c55b4bf26219728426d3133591)))
(ke 5 8 0xb499a62b06b6871b12879411755cc09f335832fced1310c18669a23051962c316668bf26d11))
(br 152
(br 120
(ke 3 2 0x34d693b4cd)
(ke 5 7 0xb49de0fd2c44d9c60e32d25e826cb53259107e9be5a4bf18d0c934c5b4c92a45b4e30df316698ed5a4cd))
(br 142
(br 77
(ke 5 6 0x464cd1027184a8cd17e528812a44a96962c6b38ccd17e648588b49922fcef)
(br 111
(ke 4 5 0x57c324b15a4324a316957d8b)
(br 113
(ke 5 10 0x8f464ae9751fa2ea608379a618264811ebca32324cd0c183799ad08ba8cd5ac76866992b48588cd57d8b)
(ke 5 7 0xa29aa68aea6496915f2d26698b3b4282769c732c62cd3))))
(br 162
(br 77
(ke 4 6 0xde32c778669c61aa6f8574d52fc37cf9)
(br 197
(ke 5 7 0x769e2658a55d4769e25a46599a04f99add9aa718659de28228cdf)
(ke 5 6 0x1bcd58853b4bf1a63bc669da3bc334e306a99a698285bb37db3)))
(br 118
(ke 4 6 0x1e24f8df2d2c581ac732fc62ccb)
(br 111
(ke 4 4 0x1526487d2ba649360d562d5f)
(ke 5 8 0x5389b17e32c67421e2bebc8c7ad26488f26c1163247f464af9691692eab993e13e3588f62ce3)))))))
(br 117
(br 118
(br 102
(ke 4 5 0x2a48d43c508879972fc5ccb69e21fa65d69)
(ke 5 7 0xfd3243256928c9e86f8cb5d4bab1ab696960c989fa4d4b6ae656c4c45e4cb65cbf))
(br 100
(br 186
(ke 5 7 0x5cc2ba8ea3217e7e8a9655cf0cb09b1f46b8ad97eb684a851ada3f58b0b993a2e6b687d09562d35)
(br 200
(ke 5 6 0xcb3f49b665193349a8448cd65c4a8b496d32e4c4bf)
(br 193
(ke 5 6 0x9aa82b9aca7e87eaba1af18b6f55d4646543f4a95a470cb48ae97e2d2b9872ca96356d)
(ke 4 6 0x3f4316b698b574b6a320e35b4aeae66698d))))
(ke 3 2 0xb6946a090f)))
(br 107
(br 120
(ke 5 7 0x2d6a28a526a19a2d2588ad97eb686445896aadada19a988cb0cb62cc9)
(br 122
(ke 4 4 0x5e96d2d46684c4b55a4c9)
(ke 5 7 0x316306a0866a322fc8885a97a2be4d93115f334549c656cc5ad238c5d4b498d57d6d09b3f4c9)))
(br 77
(br 95
(ke 2 2 0x31ea28f5)
(br 113
(ke 5 10 0x910b495d2d4b69aa1790fa57d6d23261c2beb6ad2c599a6482c55f19aa2931)
(ke 4 6 0xad96219ac591d57cc907e992a09be1452c4f1)))
(br 197
(br 111
(ke 2 1 0x15f324cb)
(ke 5 7 0xb48ed16d1fc6b324cd11922c146334ed1bc51885169245190ed324cb0e31ea0fe56c38c8b334d5))
(ke 0 0 0x0)))))))))
(br 175
(br 91
(br 177
(br 181
(br 215
(ke 5 7 0xbc95d1835d4f727a2e2c5985514196768e33f462c475911a55e4c2ad23725a581)
(br 113
(ke 3 4 0x11d32d8b1661eebc8d7)
(ke 5 8 0x78cbb0dabc67bb3e1eed48c0b4e615b536acf97618b3ddc90f75e4c696f1796ada3)))
(br 101
(br 229
(ke 5 7 0x19a2c47a9ae28a788ed2ec5aaf262c9e98338c5f81e2488bc96a2c8d888e9c63e8244d5284f7)
(br 193
(ke 4 7 0x35a3b4c79ab0e363c7c9ae1627a8cd2223b58b)
(ke 5 9 0x1ad1db69c6ad8f1ad19731a362edb2e7b99f5e432ec7a7a615e30cd1e218d8b)))
(br 197
(ke 5 7 0x1ea192789362ec7c9ae16d1369e835c9b60ce30b505a9366a8cd1a234cf7)
(br 93
(ke 5 6 0xe328a718fa2f28e9c6478b994231468cd585b43357972d9f1af60cd7)
(ke 4 6 0x24c7b8e317e60cd55e4648cd1792da60cd7)))))
(br 162
(br 173
(br 186
(ke 4 4 0x76865b024f9bf35acb9a7)
(ke 5 6 0x1367890ecf97e334ed0f934c62c5b53d38c5ac2c5810c79f2b6865b0a204d7))
(br 181
(br 197
(br 158
(ke 4 6 0x5a4ae969674b685aae2cf86a8f9634475a5)
(ke 5 6 0x1e7215692ec4985d9c637e33e3cec0976b385985a9aa2d2698d10d53e4f7))
(br 194
(ke 3 3 0x3b5b3354c0b66b38d7)
(ke 5 7 0x58b02cf87caeab687b83e4b16057317317367c6b93d634674c686a832d813e46357167d67)))
(br 197
(br 123
(ke 5 6 0x17627c4d99a17626cf902d49b27c21c4d87d2ecd50d319a354ab)
(br 179
(ke 4 7 0xcbbc65d9963143bc7699a3543665d9a63f624cd7)
(br 158
(ke 4 8 0x3c56d1222d4d7354354f51da17632ce3)
(ke 5 6 0x1ae3549b03fb3e658f935c3d4d107933e6a9761aad697643cd535a7887896a1ea698438ed2accd))))
(ke 4 4 0x31ecf97665ddb67daf634c6b66ce8674d5645ab))))
(br 142
(br 173
(br 192
(ke 4 6 0x1ae38cb167c3b5670b51aeba8cd)
(ke 5 9 0x65ad22d26b9522d22ea6b86959f5a4b127a7196a012a49b3eb49c6608cd0669da1a35d45f9ae38cfd))
(br 181
(br 198
(br 73
(ke 4 5 0x18b3543d4d31c6316d98d7)
(ke 5 9 0xe30be1eed591916a325673965cd9f0ef1ee1ee698608254b53dc9e9c6c585d8e30c13e4d7))
(br 126
(ke 3 2 0x35ccd3b42c4e3)
(ke 5 7 0x16a06b97627a304e35d59f2ea625a3366614b5322698b54f4668d28cd16a7bb16b4838cb51855a581)))
(br 197
(br 126
(ke 2 1 0xb15a4cd)
(br 180
(ke 5 9 0x932c46589b38cb50d72a438c7b9821da66835d673221767b8b56cc0cb2d4699ee334ab)
(ke 5 7 0x5b4c116a1ee5a9c635c698cd604354d59aa5a8c0ace0e32d4c11223355d)))
(ke 4 5 0x2c4439cb32c55816ac098d6adb3))))
(br 122
(br 197
(br 90
(ke 4 6 0x255671ae4689f162334254f9)
(ke 5 9 0x2742d29c9a6334334c905894d5a4694669ab694d884aad24f4910cb1fcd53c432cfd))
(br 207
(br 173
(ke 5 7 0x2c434ccd0489aa5f87d5d4b52c42d4bf0f14f45a4cd35c6046b84e9aa5083d8bb3025ad67)
(br 193
(ke 5 7 0x911fa4f45e56932e0d72ec2445a936e586b85a976d58352b6b465e45d4d19965cd6b)
(ke 5 7 0xbe1263dc2d58d68cbb18d5cd6b1361762d62d643ae635ccb)))
(br 173
(ke 4 4 0x354352bcada3f45aada6a4d7)
(ke 5 6 0xb5859b661aa4d83f45ab966b9e263465b06b4878b562d5810355b360573))))
(br 107
(br 124
(ke 5 5 0xb38b3ad65a4cb245835b42f434d6d56c3025751909d34d8b)
(br 182
(ke 5 7 0x11a334b484d96a09b2d25a962d298b2d231630665aba0b55756b065b3e624b4ab66a809f324b52c4e3)
(ke 3 4 0x2d2c58e32b614d3c56b)))
(br 118
(ke 3 2 0x2fc4f91a27ccb)
(ke 5 10 0x598ef1362ec35662c59b0226cf15c460c60cf718d5ac3c427c87996c5aba17e5e81ed0f3bcd5)))))))
(br 73
(br 142
(br 118
(ke 4 5 0x1c64596b2fc6f82fc892ac2fcbb)
(br 106
(br 123
(ke 5 7 0x16b0b9176c5a8a09d2fd5d16308b176b895d27a4db161a6b596a17e2acb58ae98b26cc1)
(ke 5 8 0x5c4ae9beb48588e32cec096a2ba4e82d53d18b16a6f85a58b3bd450df1713024489f1692d4c1))
(br 113
(ke 5 6 0x1fa5e8b913d1925a8b11eeb58b118b26c35d5b18b2acc1)
(br 107
(ke 4 6 0x5ac549a62c44d9827b85f9fa18b37cc9)
(ke 5 7 0xba936c19fac8b166f8bb17e648b58ba9ea37c21cb5823cb53d4bd0c91912c45a4f762cd3)))))
(br 122
(br 106
(br 180
(ke 5 6 0x5c8f1078ab64b8b695a26c589e25d85b4c6b0a2f491)
(ke 5 9 0x8d06d534bb15a2749eb622b626cadb42b68d0ad630ac8826cbb5c54518b2d6c6856cd31452fd81))
(ke 5 8 0xbf3456717e13e549750bf3f45a99216935cb105499235cbd))
(br 162
(br 118
(ke 3 5 0x2746a97e38c6f8bb)
(br 106
(br 173
(ke 4 4 0x7185f9be3c5692da6059f)
(br 181
(ke 5 9 0x35c5db16604c68d70ad61462c6bace7b8ef0f713d2d4e3)
(br 197
(br 85
(ke 3 4 0x34c7b8b509b64437d67)
(ke 5 9 0xf12cc6985996a0d73c45897617634c1f43f8b21bcd31ae7b85a8f738c34cef059a7a162284f737c9b))
(ke 3 2 0x6bcbb5b43dd85))))
(ke 2 1 0x314df)))
(br 92
(ke 4 6 0x58caea7a3242fc5d85f936b19aa7b8ed)
(br 94
(ke 3 5 0x9d604604912da7b8fd)
(br 192
(ke 4 5 0xadada5749f3c5651ee6085f8f1274d5)
(br 106
(ke 5 5 0xc11823dd8d5b42743dd6d2b6c7b12b6ad2788274f70f758d5d)
(ke 4 5 0x31a0fa1fa528b127cb4b16c89655b4c9))))))))
(br 85
(br 142
(br 197
(br 118
(ke 4 7 0xcb5a47e98d3022549e8cd)
(br 100
(ke 4 5 0x1526fb06b4821c6aad2b385e426d6937ccd)
(ke 5 6 0xcd0bd0c096a6a94a1aa3543787f3dcd30cd27a302c182d46f0b51fcf738d6b)))
(br 77
(ke 2 1 0xed9b3)
(ke 5 6 0xef5acd59aa77992b98b2659da1da2c56b76c8718159d731913062f99b0c69c631a778f75adb3)))
(br 162
(br 197
(br 106
(ke 5 7 0x52ace2ce574cd05759737c3c4cb1de4384389b0b526c5934ccd1bc2e42e4875ac34d110b5294f7)
(ke 5 6 0xdf27a2da469da66866962065a7a6f9f216d14a65840997444f7))
(br 77
(ke 0 0 0x0)
(br 185
(ke 5 6 0xed644ba9671ee19a1ee6a97ed983dcd50ed334f11f23b4b399634c87)
(ke 4 5 0x3556d17568c5d58506a90e7b8d99851b360567))))
(br 118
(ke 3 3 0x16910e1cc3fb1621ccb)
(br 111
(ke 4 6 0x1360d55a58f5a4c911a13e408a52d58b)
(ke 5 7 0x7f07f62ce317e5accb63c64aba1365f826d8338cc6ad6658ad62c2358f04fb164d8a53dcd5)))))
(br 107
(br 197
(br 136
(ke 3 3 0x2d96a22cf7)
(br 100
(ke 4 4 0xd6b6b36b4936668cd172c689b2d460d6d5a4b1)
(ke 5 7 0xd18a506fa3209b3dcb52549a9965a5830955ac184a53c4d50a298131a5743dc9d464f9)))
(br 173
(br 162
(ke 4 4 0x6a97e335810cf9aac2975)
(br 182
(ke 5 5 0x604d5386102b48d2969324c09aa5a4e3324324f108b3e59f)
(ke 5 6 0x2d45497a1526486499a2d2474b53d41527c87196a3c581)))
(br 181
(br 209
(ke 5 6 0x1830f68e96d2ba5a51d22cf70f75140f25a85a97a324e3)
(ke 5 7 0xb53d432cf11c33dc2a4d5585af2d42d4b11e219f5b4c938c2c45b59f13516d83))
(ke 4 5 0xb4af2cf8f9464788b4992604cb))))
(br 113
(br 142
(br 100
(ke 4 5 0x5acc58fe5756b2b662c67c5ad8b5a4b5)
(ke 5 8 0x3163799a294334b1172181514335693551918b0bd0b49361ecd563c634588cd5acb5))
(br 102
(br 182
(br 100
(ke 5 7 0x358bb19f15239ad61362a58d2bae084d972c58d697556c78d69)
(ke 5 6 0xc5936378a50811e2768b88549da1aabcab60b53556b08d16a26cbd))
(ke 4 4 0xadae25a46ab163163556b))
(ke 3 5 0x1762442c4b51366a8ed)))
(br 111
(ke 5 7 0x4d82da5a99a16a31466a8aad8d5306445191833549b2225a86451d0cd0ae936b4b066485b4d53dd8b)
(br 101
(br 197
(ke 4 5 0xcd0cd5a45145c4f54f4f15b4b493d306324ed)
(ke 5 6 0x2d628a4dada0b25d99a306234bf0bf2fd753251d176788bf514873b41da5f8c90c190e7881f4f126cf5))
(br 95
(ke 5 6 0x358a2916ad9830ad8c52e6cf9761731e2cfab64596b11eb58f52cc872ec1227a94526cd5)
(ke 3 2 0xfa2e42d49b)))))))))
(br 181
(br 79
(br 113
(br 102
(br 126
(ke 2 1 0xb3584ed)
(br 84
(ke 3 4 0x14ac6992b6989)
(br 196
(ke 4 5 0x574893551916a3c44648d)
(br 100
(ke 5 5 0x7448eaba63571464abb322f48d30e11ab99195756d)
(ke 5 8 0xfe6a8469e20b9574a69690792da514795cc53489354584ab1712c519)))))
(ke 5 7 0x35c2d5452d26a8f12c45b4788a93242f4788d50d52ac5146b96a9e8f7))
(br 117
(br 100
(br 95
(ke 4 7 0x17556c8115b5ccae8b98aeab6b689a8b32ec2ed31)
(ke 5 6 0xb68ada6a5758d62d5d0b360c464464b32ec464b6ab6668a69190b757456cc195d4d495))
(br 107
(ke 2 1 0x2fcb7)
(br 94
(ke 3 3 0x1832b66696d43c2fd41)
(ke 5 8 0x282768c115b046ada2c2c4a1e4695b0fe6245b9e21195cd4d2b62d4b74742ba534bb2b60792ac7f444cd))))
(br 118
(ke 5 8 0x3c4a085144e96e3f4cb0e6cf89a8a91fa4397e2e656c6247e8adada5f85fa9a584cd)
(br 107
(br 120
(ke 5 9 0x1922dc3545759f354ab95b16e49a6a1ee334648668d520c56cbf15d2b65bb461573244f461d6d56cb1)
(ke 5 8 0x1fa0f556c7b97e1ee5a83f5693241ac16a2fcbd3dc4e8a9182514f91fa4983e45b60d19))
(ke 5 10 0xb485f8ad97119f574488b132d6d3345b45cccfa6a7a9e2056ada788ab0732fcf7)))))
(br 85
(br 176
(ke 3 4 0x648e31da3dccd)
(br 166
(br 142
(ke 5 7 0x5e8d11691de634d51692ba63519169324cd38c232668d1191324eb)
(ke 5 6 0x19516533419275ada604334aeace6a8579620e3334579961965ccd52da2dccd3dd45))
(br 117
(ke 4 7 0xb2a3a2d4c197517e5d51d11d334b29924f55d)
(br 178
(ke 2 2 0x2d25ccaf)
(br 102
(ke 5 6 0x5a47899634d6d574d33dd45354768316699aa324e3)
(br 152
(ke 3 3 0x15d1e2698e3)
(ke 5 7 0x2e41a55a4d53dc34cf73543bc2c4af3c41a2a09da32d670d111935459c3045a4d3169354f75751d)))))))
(br 100
(br 174
(ke 4 4 0x669694c5651aab38cd3acc6ae65a51d)
(br 176
(ke 3 3 0x3f5915a4d52ca66967)
(br 166
(ke 4 4 0x274d71d63d4a90a92fd6908e9692a4cd)
(br 178
(ke 4 5 0x5e4b695a759fa1fab497556c254cd)
(ke 5 6 0x16231abc858ada31eba9911623d4f10d29eab485ccbf3ac2d25cd1d5d55b)))))
(br 135
(ke 5 7 0xcd15d12a6b9aa5c4ae9aa32ccd3c45146a9de163624eb)
(br 120
(br 177
(ke 4 3 0x1aa6a8b15a4d162cd50d55e541)
(br 174
(ke 2 1 0x6b8cd)
(br 166
(ke 4 7 0x1675147a8cd28a2c4d567cb48eb)
(ke 5 7 0x1875b4b99a55b4b49ea13a3d4bc99a196758254d50c29713543554159d45))))
(br 140
(br 124
(ke 4 5 0x14514a5751d2d46a82f271a8ab18608ae93a644d7)
(br 106
(ke 3 3 0xb51de33438d45)
(br 107
(ke 2 1 0x38d5d)
(br 119
(ke 5 8 0x18b21cbcace3165982a5692baa699a14d334bd1c61c62eccb)
(ke 5 11 0x47aba2cc4a8a90bf58c5cd5b3342ea608b117a7185e9a6344304f7)))))
(br 160
(br 126
(ke 3 4 0x17e5f9da34c718d7)
(ke 5 6 0xcb1a62d26b9522ea474b696a1da2ce6896a3dc912dab39aa0bf5b4d71751623dc3dd6734d45))
(br 105
(br 195
(ke 3 3 0xa6ad2ad9ea14d2ece3)
(br 200
(ke 3 3 0xcd1527cac21ea53573)
(br 180
(br 124
(ke 4 6 0x2545aa3a2bc62cbcac635c254f5)
(ke 5 6 0x2b65d44f4e31623169ea8a3d412a4899a6a85745a8ae96351458cc1354f7))
(ke 5 5 0x11d28a6a9ea5a94533e7c96714523a1aa7a8c695d2e4f7))))
(ke 5 9 0x7a8669de344334ed0d158c2c4d70cd0bd2444a95d29a102b18a7334634d7474eb)))))))))
(br 174
(br 177
(ke 4 6 0x3320de489891e2d28f935e2fcd719a3ad19)
(br 152
(ke 5 8 0x31619a788d71c61ae2ca234cd12ad883e99a274594c104399678992758f9)
(br 107
(ke 5 6 0x11a8790f3c48c8608d55a4244b49f2c0838cb49920b53541e4cb3c413a8c8d33e56d)
(br 192
(ke 4 6 0x3122d4eb1895a4778b48913c4cd)
(ke 5 8 0x17e4f88d2ca64865cd6a1e27c3257310f6246b5712f25a4c909f73c659693543549b3c42d4f75b4cd)))))
(br 166
(br 120
(ke 5 6 0x1351bd3d48782a4429eab489d504b28ed18a758164eb0d15a4cd)
(br 180
(ke 5 10 0x624705651ee594b99892445188516d324bd0ef204688ca8cb1ae09f2e6624eb1962accd0d33d4a9)
(ke 3 2 0x43d8132563464eb)))
(br 173
(br 117
(br 160
(ke 4 4 0x13a28cbf5ccfd0bf5a4c9)
(ke 5 6 0x18935c27cc49962dab188d5a45cc9f33427c27cb9ada1da5b446ad26485e5692e630e43cb996d32565))
(br 122
(br 180
(ke 5 8 0x6984badab68d51da335790cd2dac58b6995316cb8699a535c594fd)
(ke 4 4 0x1a6192bc86b8fd504b6adad29aa5ccf1))
(br 102
(ke 4 6 0x5fada5a5631a6478c916d6b45c4b48815e4f1)
(ke 5 5 0x61c5b4a09f2588bf12acfb3eb6989354f131625ce321e35cb9))))
(ke 5 10 0x1225a4c69a65d9ab75c879393d46a8e35a4262b69e22d27685ab1a1c67e99632e2fc9b026cc92fceb))))))))))
(br 162
(br 105
(br 102
(ke 5 9 0x2b615a479b631e59d9136cab16e1566a84d8db30c34e634c598626c30c4d9627782d4ab0ab33ce3)
(br 106
(ke 5 8 0x5bc5089315a162738e304996f3bc6d93a1ce38cb518b06f2b66f8e716238c91)
(br 90
(ke 4 7 0x30d3d2b621c4a89b162738e3)
(br 98
(ke 5 8 0x1ce1862ad670c32fc1ce4d9911ae2d6619626197906b59cc795b0d59865758b14d5cc574b69732e4db)
(ke 5 8 0x16b1675649d0ad39c274db30c33c63c9b3f44a87e8952ace71c636cb9)))))
(br 177
(br 109
(br 175
(ke 5 6 0x1ab3149b31e74c74d850c326c4b8fe19a2e4e308b33d8b0e9b226a57f)
(br 191
(ke 4 4 0x32231d9138c678e33328c8705993f5d3)
(br 171
(ke 4 3 0x2f2cdada63ccdada3158b)
(ke 5 6 0x16d152232c58b7067b167e8b698b31419e6acc5ada18e186668b698a17e2b4cf3f567))))
(br 117
(ke 4 4 0x232186b696d33462cc318b314b7)
(br 118
(ke 5 6 0x30c6798631430cbf22c19e29cc362c644cd316618d597e4d8b58d599a62cb7)
(br 97
(ke 4 4 0xb7b76b585293609b5bcdf)
(ke 5 7 0x19a16b3c422d5d2d678b16678b133c2d4e318e2fcd518b18b33cdf05758b33cb7)))))
(br 186
(br 118
(br 175
(ke 4 5 0x1b637c37cb918a06d936d9b1e0d15b4cd)
(br 126
(br 102
(ke 5 5 0x26c5c86194216e449af5dcc797927c1365083c94a22591)
(ke 5 7 0x1ad30a63977316614a51361361b61366f9420df5c4a53145a4b9))
(br 119
(ke 4 5 0x19a13a5584e8a13356b0a362cc305b58b3349b)
(br 182
(br 204
(ke 4 5 0x644c898a334314c894a3c8554c899a3449d)
(ke 5 5 0x810b73445e4b497216e5f89b20462dad3343c5ad322408788cd344c5))
(ke 4 5 0xcd63c4594e1e26455715726c33599)))))
(br 126
(br 92
(ke 4 3 0x31c6f99e3149b0c52ace7)
(br 102
(ke 5 8 0x102d58448b118f2046f99e1ad5b4ab97136c528c31562dc3146b99e4082ce5298f36c790b722599)
(ke 5 7 0x7955cc79ae31e4db326d98a0950a5204c533c2ae102b684e87936ca519e37d99314c3)))
(br 102
(br 119
(ke 4 5 0x16d2ae2ee758bbb565bc5bd6b)
(br 91
(ke 4 4 0x6784aaf263c8116f30ceb)
(br 175
(ke 2 2 0x1be6d8c3)
(br 182
(ke 5 6 0x664cf0c599ed68c5664689ad36c6b4c3038c7936c37ccf19930ca5)
(ke 5 7 0x11e618f10cf37c274eb30c6b8cf18f36c33c6d8b138d19)))))
(br 104
(ke 5 8 0xb50618ea6543bc779462fcc329457c8c96215f6c4db274294274c311e314ad)
(ke 5 9 0x33214a3c83c8f119129479664684ccb5ab698a0813140c52056d6b4b519935a3c45295a35a274b9)))))
(br 78
(br 213
(br 118
(ke 5 6 0x28c559910c314663859d912fc322b68b6abe6d9a72fd915b426cef033986322559522dccd)
(br 115
(ke 4 5 0x619913445a8b9048ace1a736c36d915b4c5)
(ke 5 8 0x449863dace644644c5354bb96f30cab1360b79366199a32275859c59d915b4db)))
(br 222
(br 98
(ke 5 5 0x1861be3aca3075b225f85e4aeaae0f263d996e46fd915b4db)
(br 126
(ke 3 4 0x18e36ca130c5c8d7)
(ke 5 8 0x688638639a2498a72de618b50a09da5c86b8c33556d0c8967162688619aa1673556b16762cef)))
(br 204
(br 173
(ke 3 3 0x16d36c569be6a8ed)
(br 73
(ke 4 4 0x16d1aa18a6d8b516b2da59ced)
(br 223
(ke 5 7 0x3acbcb1e26c668f275855d9136c63d8b5b42b2778ed0fd36d6b06aab23b577)
(ke 5 8 0xb688d234ef30c3acb73343166447799a7686698a538db))))
(br 173
(ke 3 3 0xfd36c768eb)
(ke 5 8 0x354669562f25058557c1e4a0ada6d8ab89eada75b7e1852ce18a2857f36c7592617f5b4c298b2f25cca7)))))
(br 69
(br 222
(br 126
(ke 5 6 0x568a913676986bcaaec8861ace2ceb498a0a95e4bf9852c438cb9)
(br 140
(ke 5 6 0xb695d1a25a859c36d7f534c50f12b416d59cbf9e25bcd5)
(br 182
(br 179
(ke 4 4 0x19e528ad1ae1be0d6628768c562cc3)
(ke 5 8 0xd59b66bc628a936dbb63c16e2a44db1ec58b79af1bb63c63d8b6441c66dafe1ae152768b90f13553d))
(ke 3 3 0x5e44d8b3ade2d22b58b))))
(br 213
(br 175
(ke 5 6 0x16ab39fab8bce34eb6869d6d63d8b16718b2ceb8b1a16a3545cd4d16d63d91)
(br 179
(ke 5 6 0x8733c5b47e9b639d99645192da3f43ce67b16618628fd1722d4d7)
(ke 5 6 0x5e4db1793f49e88c8fd6444f429ac7b22b687e8c798b5b5a7)))
(br 77
(ke 3 2 0x1b66295b3158f)
(br 198
(ke 2 1 0x568b5)
(br 220
(ke 4 5 0x1fac88fd1aa191294a90eb2d56d)
(ke 5 7 0x758b715a191314c308d3441b62da7598a19e314c373c6a8314e713d3acb5))))))
(br 60
(br 204
(br 106
(ke 4 7 0xb515a718ef16e668970528933bcc7)
(br 90
(ke 1 0 0xcd)
(br 86
(ke 3 2 0x6699a6d8c336ced)
(br 118
(br 102
(ke 5 7 0x2f26197955ca717f2ac0ba55b1e1de2f262d6d27c136c796e1915e577)
(ke 4 5 0x17e6d95736c9b5b4a563cbb831cdb59cc5))
(ke 5 7 0x16ec78c305b2f2778c79c66686b45d0a11675a45d2a456cb73341c6668870cd0c55b58f294db)))))
(br 199
(br 194
(ke 3 2 0x18e7692e3bcd5)
(br 182
(ke 5 7 0x6445ab822dcd68629ce1ae5485c8cd0973146b4535912a4db)
(ke 5 8 0x172354768cd704629b31526d9910b7b22aa8334ed0c539c6a83157936d69)))
(br 187
(ke 4 6 0x1862acc999a31c5a9aa1566186199a35d67)
(br 188
(ke 4 6 0x354668d71da19a35cdb59c5b591)
(br 194
(ke 3 3 0xdb16f3546dace35cc7)
(ke 5 7 0x4399a10e6d97316a69ca09af62d7117137a0b762da716ab684d85a8b396d334870c553591))))))
(br 126
(ke 5 7 0x678991026d8b894a6287695a15662d912d2156509da3149f2b48114a224db3341b6b5866b166acc3)
(br 98
(ke 5 7 0x2442a4bf09b2d26d84f8cf29c4f89b30c3b4ab1426693e284528950ab2a42a49b0ed24591)
(br 182
(br 106
(ke 3 3 0x17e558c7244244ad)
(br 86
(ke 4 3 0x1ad33437ca50a30c32a4ed)
(br 104
(ke 4 3 0xcd244234a90910c7334a5)
(ke 5 6 0x37c718234e333c224db1ab19e29cc3156c89864885391218ec589b14e619521692a43348d2fced))))
(br 140
(ke 4 8 0x1d65aca130c558a502ace3334910e31b6548ad)
(ke 5 9 0xd6408c59da27cb58a53346382a42244399a619a20cd5acd5)))))))))))
(br 156
(br 117
(br 187
(ke 4 6 0x146608c517e768bd0d118b37cc3)
(br 172
(ke 5 5 0x2ea344ba8d763cbd1555eced17a608778778b73057f)
(ke 5 6 0x30d7516ebf8bf8bd5d4ae98a6d8d5975624bd9b6c78618c51611915cc63d6917b09363d753b595)))
(br 172
(br 107
(ke 3 2 0xfd56c274db)
(br 82
(ke 3 2 0xc336c2e4df)
(br 94
(ke 5 6 0x5a46986d9426798b4d47e9b62ac36d7b30c36c69836c9330c9b)
(ke 5 7 0x14e28426ced12a5ecc10ab2f60ab2f67793a688ca86988f73439ca106998b30e7e97b5a4b9))))
(ke 3 4 0xbd664ae8c4aeaad98b)))
(br 154
(br 117
(br 174
(ke 5 7 0x4e85e8c32d4c5972c18c1ada3165cd592745b46c4b684eb16ba96a6486fd8b30616d324a317e36cc5)
(br 120
(ke 5 8 0x16f18218b60c529563eb163e8d7316b6aea2de5d4bf3242da5f9862ee16e13a618a35b460c30ca362cc5)
(br 186
(br 96
(ke 5 8 0x192674bc8c96746557311264864b1ac593a4f43bc619735b4136649da07d324bd)
(ke 4 5 0xd72f42f4b6b1a2dc3e8bd62cc9))
(ke 2 1 0x16f4f56d))))
(br 172
(br 126
(br 107
(ke 5 7 0x234234bd09b30cae897146cd86db166485f8bd0c95bd91)
(ke 5 6 0xc88469725ccc9322ce86e5755e430c6783b4b93258b))
(br 174
(ke 5 7 0x1a63bc37a64b365ccc30d49925c93a1731be4e84e9ae2e4d5)
(ke 4 7 0x1da25cdb1be1427689530c39cd714a0c3284bd)))
(br 182
(br 97
(br 186
(ke 5 6 0xc91b64f8c5b7a5ecc13246f867b1631426cd72d416a6b85287d3241461e5bd314f1)
(ke 5 6 0x3169e9bb30655d9116f4f45acb797e17ebd9e21e45ea7a17e2d4f106f93a3c58318336d5d))
(br 109
(ke 3 2 0x4baba4e8a9)
(ke 5 8 0x5a8c93c45d4b539c608bd0b51aa5745e916cd838d755ac39c609991753c42f4c19755758b)))
(ke 3 2 0x5d5756ac5d56b))))
(br 158
(br 117
(br 183
(ke 4 5 0x6089b2dccd09b35c3358d19d31a5b4c3)
(br 171
(ke 5 7 0xe71b62f461829cc34645eca90c33bc6fc4d8d79c61ce6b8718c362d6d)
(ke 5 7 0x16ebf99a3c44e9631b61b6c399a2c661cbd57432a4e8bd2da6f8ca93a30430c60cb758c58cbd5fd75)))
(br 172
(br 204
(br 220
(ke 3 5 0x16e5fd631de668bd)
(ke 5 8 0x61c33460b1609b3f46743b59b39e6691a2f65082957b285c133a1b66b82f55762c9b33591))
(ke 5 8 0x5bc669630618f2588c39fa5c8d71420e3244bd1a90e7b36ce98b34266aba12a186b79631195ecc1))
(br 177
(br 102
(br 109
(ke 5 7 0x20cc7464af8d323d91035b22618b70575190a515a0ca54b22719361fa2e2ba826cbd9195d599199574a1)
(ke 4 5 0x9b0df23c4d853b16769861363c4b7))
(br 107
(ke 5 6 0x3558d0bd574a119e30c5a9fa3166f8678c7b160c124c62cb726cf1)
(ke 5 8 0x62ccf06faba6a8db1712ea768bd8cf18e769fa142698d50afb162be5fc9b2f66f84d98b3c4c3)))
(br 107
(br 174
(ke 3 4 0x16e5a8cd0b53542d4bd)
(ke 5 8 0xde99a2946086097aba8ba8c33c426c5d4db64c3c45c8ab982c68ad87389b66d6f))
(br 97
(br 179
(ke 4 3 0xbaaeacc98d1bb1bb66d6f)
(ke 5 5 0x376cdade35b5e47af61b62aeddaba1e21a633d5762c2aec5b566ecc5b322f575))
(ke 5 7 0xad19e332ae871b16ab876ade4798f2de5ecab1b6d78b7ace1b619e3226d8ed62c316ccace2f575))))))
(br 117
(ke 5 13 0x312c18204c917e30cb51da1924e8b90b534412e4d97ab6aea0ed2a4baad216d5a4db)
(br 107
(br 177
(ke 5 6 0xf11c62da38d6b0ba8b722d8b0ba9924d8274528deada508bd14a26cc93f4db)
(ke 5 8 0xb684097a29466cb55b57502d452aeab69573c42f56907ead204dada5a85e8c93f436c9d5d58b))
(br 182
(br 97
(br 180
(ke 4 6 0x1fa2f43c4ad0c91da54ace0d5ace7e9b615a3f575)
(ke 5 6 0xc5ace634156dd89b31ab7b5a2d4c28d104099213a689e22f575))
(ke 3 3 0x568bd36d69))
(ke 5 10 0x2a4ed18b6f4c89b62944884db2a1b62f24d98b37cfd0bf0bf3444d9e206db06c69750c92d4b9)))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube1_ : ClosedState 279 (0x4000118001300000000000000000000000000000000, 0x66002c00000000000000000000000000000000) :=
(br 121
(br 118
(br 102
(ke 5 5 0x1429e97b0a132c492dca13bcbb16e4d8558a132c5d09b19709f26d370ab32cc1)
(ke 5 7 0xd89de6998915e33c608a30678ef3045acb395732d3d))
(br 158
(ke 5 8 0x1823a8beb3259cae91a698304d7189204a1156294cd)
(br 154
(ke 2 1 0x35cc5)
(br 82
(ke 3 5 0x4d9de4dd972e6668c5)
(br 78
(ke 4 6 0x1567791a214cd09f1de608cb8d7324264c5)
(br 102
(br 119
(br 122
(ke 4 4 0xf2468af234810ba902508a9)
(ke 5 7 0x312a995709f2d628e4d92a2bc51c9b1666484f90e4d99263c5d2f650854c9b4dd97))
(br 103
(ke 4 3 0x11aa99422ccab96b35d67)
(ke 5 9 0x4dc658b597f07b324a916e2cc2cc9b182468b59472bc54d8f35c4dc32e5fc5998f5ac65d5335c9f)))
(ke 3 3 0x2d6649460a363567)))))))
(br 141
(br 169
(br 122
(ke 3 3 0x324ed32cab171324cd)
(br 118
(br 102
(ke 4 6 0x1d516e4d89d0cf5cc65d636245c4c1)
(ke 5 9 0xc905396a1b12dccb0d331c64ace312186448ab27c614970ab2dcb99961823142dcb5173284cf18d32513))
(ke 4 5 0x624c316eb99ca618c8992102394cf09b3bccd)))
(br 187
(ke 4 7 0x66a26508b994e2e6659da3bc3b4e307199e30ce5)
(br 139
(br 113
(ke 5 9 0x35e2d4a52fce5189335572e61753356333c67c6244697e5c4b29672c65b8c9)
(br 122
(ke 2 1 0xd72d4ed)
(br 120
(ke 3 3 0x65cab97e0b739573)
(br 107
(ke 2 1 0x5b96b)
(br 105
(ke 3 4 0x5bced5d4b72ce7296b)
(ke 5 8 0xcb0b5126ab9672d65f8ab16730ce5032ce50a52fc2e65ace52b65aa7a052aae5acbf334cf))))))
(br 103
(br 114
(ke 5 6 0x16513d2942a573234bf2dd6b18a16b3129e96a1122d6ab82fd6305288d2fd6b5eccd)
(br 118
(ke 3 4 0x18255d3d13d16ab58cd)
(ke 5 8 0x6156506356366d7d3c42fc664f108b2d48116a78ac61025296538c3c4649aeab85f864aae77b36668c5)))
(ke 5 7 0xd70c50c31de669da09f59cdf8cd2fc2fc9e96e619ca1de3b4c9)))))
(br 101
(br 181
(br 118
(br 158
(ke 5 10 0x624504c48c36c4b51ca4082d5b14d4b485a8c4ad21892d4a0b62c295d)
(br 95
(ke 5 7 0x4f8ba13a668229423041822dd330e25285c4294831c4cf504284c32d41a499)
(br 122
(ke 4 3 0x16a558b5334c49b12d567)
(br 102
(ke 2 1 0x19d63d73)
(ke 5 8 0x31ac28448cf97f16eb986093a2d4c6b0a0eeb99562de69a260cf5cc22585089089634b50ee34d67)))))
(br 102
(ke 3 3 0xe51a63c4b7)
(br 100
(ke 0 0 0x0)
(br 122
(ke 4 7 0x16f0b516a55c29491156728994f4cf)
(br 98
(ke 1 0 0xe5)
(br 114
(br 97
(ke 4 5 0x55c5a94a2bd3d0bf19d4f49d)
(ke 5 10 0x4f42e9e2678b90ba98d33cb513a19e624a09065d433c8f0cf2bc7d833cb72fd3d29433cab))
(ke 4 5 0x5fcb29022ca9a98533d3d)))))))
(br 169
(ke 0 0 0x0)
(br 186
(br 100
(ke 0 0 0x0)
(br 103
(ke 5 7 0x19b3c47a9712d42a455c5a9891744f58d66cbb850455a7ac794a728c5)
(ke 4 7 0x2045d19a31e5296e728c51411ca2a4628cd3d517)))
(br 103
(ke 5 9 0x973b4a32e60b3b12cd9953b4c898d2d4bf0bdb363365ccc5b120bdb36624b563d3d)
(br 139
(ke 5 7 0x4f84f97e5dc23c23d5b2decd9da08f2dc2665b97e62ccd97e34c9f04e97e619ca08f394336479da324e3)
(ke 3 4 0xc499a768c88cd30d77))))))
(br 171
(br 115
(ke 5 7 0x254c126a08923c8993e2ba11e3697e2e25a982768e5)
(br 91
(br 77
(ke 3 3 0xbf3947697ec598f)
(br 69
(ke 5 5 0xb298f312728ed0e559d9f5cccf334e562cbf0f519e7297e11e254ed34d6b)
(br 61
(ke 5 6 0x35c8f9aeb9ae62d4769a618a3c57b16b27a16ab99ca13763ce3)
(ke 5 7 0x10266866a7a8f8d70bf33c699ca332c58b52fc2fd673b41bf2fd670bf1da8f8d19ae7a85a99f0b547d73))))
(br 118
(ke 5 7 0x36236ab885c5d56747356b2f6e484e85aa7a9a8b897b75589066ae2ae8574d315d2ce678c597133599)
(ke 5 6 0x6553d0ef19e11a67a8e7186794a6683bc46965334c3))))
(br 107
(ke 3 3 0x4d467a7a1e2594cd)
(ke 5 7 0x13d3c430c788778bf2e26499a1de1425a99e89967089334a33325a4bd82d4ae93e698cd2fced))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube2_ : ClosedState 279 (0x1004000018001300000000000000000000000000000000, 0x166002c00000000000000000000000000000000) :=
(br 158
(br 96
(br 118
(br 134
(ke 4 5 0x66ccf0ab15733db534a63cd35ac21d47)
(br 199
(ke 4 6 0x29c778c4aae5ecb58d310e2ad6b2ba58ccb)
(ke 5 9 0x26e62421d372cec49630e73366fd59197189694b1ad6c28bab321631b4d2b5a185312438c4b164dd5d)))
(br 102
(ke 5 8 0x19e2d667aca3cc6914634c578ab3cc750ef1e261833cef14731e09f34d89156798e32343cca5)
(br 142
(br 82
(ke 1 0 0x175)
(br 70
(ke 3 4 0x5999934a6b8e3)
(ke 5 6 0x19e3c416e6b92a19e2cc9562c955ad8f35cf305a99e71851cc4ac22ca624c78b555ce7)))
(br 82
(ke 3 4 0x1652d4cf38c234f3)
(br 90
(br 70
(ke 5 7 0x5bc26cd315e344d69e630cd712138c23655ce30e36247999e2de2f650d8907b5fc6b5611b155ce7)
(br 178
(ke 4 4 0x1cec796b3cc1b4c31f44a98505d484b7)
(br 214
(ke 5 7 0x286a1b0e798c364cbfa8e3821755902ea8ec486b8e713e5858f)
(ke 4 4 0xe09a2c48e0bbac28d139c39dc16245d))))
(ke 4 4 0xabb1e10a5b855a8e0cf2356b))))))
(br 101
(br 82
(ke 5 8 0x2d4ed19a2ad890cd59419a5590630c4b8bf1652d4d1)
(br 102
(ke 5 7 0xd30c795e708409da1da558b28b29e60d327d6b112698b5156c79892dc2d4c3)
(br 118
(ke 5 6 0xba830ac7aea5a8b90b909114221c9731e408cf2d589)
(ke 5 6 0x16e5955733c5d4c32d419e7a8798cf2d4619a20c32d4b9))))
(br 121
(br 102
(br 205
(ke 4 6 0xba87b2d616a4d8638bb17b2fe57a8615e778ab)
(br 85
(ke 4 6 0xc49995fccb9af2ccc7937)
(br 105
(ke 4 6 0x322634ba867b12136c78b29892ec33d8b)
(ke 5 8 0xb589b83bdaf285a52d47789b5cd1d63c0b3214f159463cc596715738259cb513728589))))
(br 82
(ke 5 7 0x3124196e16eb296a30cd10558b5344c70a70a759ccf)
(br 118
(ke 4 4 0x17534c67853b1259cd317533cb5)
(br 90
(br 104
(br 103
(ke 3 4 0x625475cca723459d57)
(ke 5 7 0x738c597b63cbface5acd696117f18b2ce4bb12468b997f036b1e5ed8959458466cb39612356f))
(ke 5 7 0x2e639c5d4b09891026bb5e4dc478ab87b31c15ec794729c62c4096b35ce10c491a384d3))
(ke 5 8 0x16614631233cbb1666880ea594d68ba6246b485234d33d4b9)))))
(br 141
(ke 5 9 0x2fc5d35a35c619e219e7196a1472d633c376678d698534d891855d4b53b40ab99ec491a3d4d1)
(br 91
(br 171
(ke 5 8 0x45cb51ea2fc768689e2b58c5aca0d722c4d84d9cec7833d8b071b12bf96b11d63d3b)
(br 176
(ke 5 7 0x19e11a739ad2d4d111d1a24a8b90d131e624f50c491d384cd)
(ke 5 7 0x7186683d96a4b89519ac48624d1294e105ab5a12a6b4d33b41a234cb51da2e4e7)))
(ke 3 4 0x1572d4e10ed2ac3b4e7))))))
(br 161
(br 134
(br 115
(br 106
(br 183
(ke 2 2 0x16e2bd47)
(br 87
(ke 5 5 0x32610e2cce351c6899726c4a8b338dbf0e30913457f)
(ke 5 8 0x1cb28c7b1662ea55a8e17628c55b662ea38d9b0d162d7f)))
(ke 5 7 0xf76bc4a95e16a688bb3dcc5ade09532468afe14232468838c8d18e3b45d4c95fca3))
(br 118
(ke 5 6 0x3daea6486486498e6a82d4891aa6985d4e30559aa529960a121c21c8909b44cc1)
(br 112
(br 163
(ke 3 3 0x648cd0ab31c2bcd5)
(br 181
(ke 4 5 0xb7175324778c76646695618b5bcd3)
(ke 5 7 0x16e19a658ba8ac99a6985b9920cd2ac64832ccd0cd5d4b716e5d8c719a5d42acaf35577)))
(br 106
(br 125
(ke 3 5 0xc3ae6bf9772de5acb7)
(ke 5 8 0x34cb75ac29421c32cc5afe5b9c613e2ea7196f54c26c2459b6bcab2fe57823cbf9565b9c631d47))
(ke 4 6 0x10eb999a54c9510e71982778b7)))))
(br 118
(br 184
(br 122
(ke 4 3 0xb9312112899724496a32575)
(br 113
(ke 5 6 0x5fcd6afeac99117f192ba8608c890ed78234c10ab294ef)
(br 185
(ke 3 3 0xd797f6b4564ef)
(br 230
(ke 4 6 0x9f112294cb18939c64afe61c54c9db2662c9b)
(ke 5 8 0x334d790e27c558cd32c0d52d489182698d78d33aa35e29cab31c28ce7)))))
(br 214
(br 68
(ke 4 6 0x368b512a6685a9960c713e4a9aa0e3114c1)
(br 54
(br 105
(ke 4 5 0x32227c628e33243c96a14e2d413ecd9366093b)
(ke 5 6 0x1732e4e70629aa6384dae626cf31de668669c618a26c11e669c629cc1))
(ke 5 6 0x33451b1238cef5fce35d44d84d89f08f38cd52547b)))
(br 64
(ke 5 8 0x12a0f6c4828dbb174cd1c65a8bb1721e66683d9921e628d7718932d75)
(br 74
(br 106
(ke 4 4 0xac8cd5fcb7b2273b36638d3704294af)
(ke 5 7 0x18938cba97b5cc5bc4db763125d4e31ec2ec7194a17533428ce70b534c89))
(ke 5 9 0xe333e2ac6249f54c2bd3b09f5ac322f4aee6682bcd544c35559)))))
(br 102
(br 112
(br 89
(ke 5 5 0xd138c95624344d6aeac493b2d646b5a4085192abbac215e2acd5)
(ke 5 6 0x5592a2c2638ef25428c409c63d828c8d3442bc5b94e2844f8af34c89))
(br 121
(br 119
(ke 4 5 0x658af18227c5dc7a9732cc5cca5)
(br 79
(ke 5 7 0x67c558d70b5b3e62d9f2ee5d99734c35c5acd314ab7866ccb96a2ad7f)
(br 183
(ke 5 7 0x316b29712a615e2e2c5aee3662e2c59770a532dcb0af14a3245b8bb9472ad7b0d31aa7156b)
(br 191
(ke 5 9 0x192cd8b9966788b996a28e4d85b4af324d51652dc3d44d8a391e5584d8b515618e3125948f294d1)
(ke 5 8 0x1b489354b516e2ac344a51876cca386ab0e66c24d7b6bc354d994737ebb82f6c3b5e30ecc8d365caf)))))
(br 139
(ke 5 6 0x3d4bf96e2ac579e2182718448f70b31eeb98a32245c8c93d42248f2d4558c938cd5)
(br 106
(br 123
(ke 4 5 0x4989d936698c126e3249f1370d7324af)
(ke 5 7 0x32c2ac9f11e698a395e7a8a9966a391226cf131c08951c5b9e26b82ac5ed472bce3))
(ke 5 9 0x2ad7f15e07b3dc38c5d8af1ecef5ec255653043049f09516b35cb7)))))
(br 98
(ke 4 6 0x324b73d5530f551c4848d1e66a8e1)
(br 106
(br 182
(br 104
(br 91
(ke 4 7 0x3ecbb9ee28ca98608ba0f767c51d7f0baac88d)
(ke 5 5 0x28e1e6ac8acaa655a8ecf91e5bc32428c1b4f751c51c6fce7564af))
(br 54
(ke 5 6 0x71aee64900871b223ddad09b64411ecf9c6e0a8e1bf6b559)
(ke 4 5 0x5bb3e5fd59146428b33241ee564e330599)))
(br 70
(br 198
(ke 5 6 0x4aa266645ac324953dc66438d7f0952bd590bf9462feac9a22a61ceac8b70f75ad21)
(br 105
(ke 4 6 0x13ecc9ad2e22dd6f1212bc38d59)
(ke 5 7 0xdf95e9d8c915eac956bf9c61167983d9373dc7b9af1bf484ac95e16e2b2cbafe5bce7)))
(br 181
(ke 4 8 0x19f1ee3d49f1ae2bdbf2e64ec664b7)
(ke 5 9 0x8b9990956bc48b5a17662d215dc5dd9b02dc915dd590b51561e2b789f54c2bc1c6bf8af5653b))))
(ke 5 6 0x6b96e44cba8a316e6b59d2264699217211a688649c55d4f3))))))
(br 153
(br 121
(br 118
(ke 5 9 0x19a32d8b1756bc4095913e25ccb2eacb865afe057996dd8659eab3825c60992614ef)
(br 142
(ke 4 5 0x2d57f2accb1ce33616ebf85aad66b8ef)
(br 102
(ke 5 7 0x63cb7976b593e60aa666c9b35c2ec57ace1760c126c52992778ab06a96a32e6bc3458b2accb)
(ke 5 8 0xbb0d135c1ee9b967354304c50f72e4b39aa0da648c10a395935cb396a3156d))))
(br 106
(br 191
(br 163
(br 125
(ke 4 4 0x3dc3d9ee5b4b719b5b4ccb5a5c575)
(br 113
(ke 5 8 0x5b4ab366bd828cd692128c4491e5587b05191e35c578decd93b)
(ke 4 5 0x156898f12f65989b31c2dcf70b516b3c4d7)))
(br 157
(ke 4 4 0x718ed2fdad0fb1712fd67)
(br 181
(ke 5 6 0x898ab24217332cf71732dc334899861732ac6ec9f09f37e618788ed2dcbf)
(ke 4 7 0x156abb6630cb9876b121dacd8cd97363d17))))
(br 183
(ke 5 9 0xab8bf27c559171ce51cb98484335bb0bf44d6b30c5ad61)
(br 199
(br 171
(ke 3 3 0x2dce339c638cb)
(br 196
(ke 5 9 0x71c598cb316718c292a0e776cb91a2146cb8d69995b471c1ad2accb65ce9ae663575)
(ke 5 9 0x1af38e65c66c7db76a38972a659cb585b98d32e2d62d6dd8ba9965785ece764d73)))
(ke 5 6 0x1ce336d785cdaf51c2ad6b2bc5c4ab9892b62ccc3316b588b93b6bcbf))))
(br 101
(br 169
(ke 4 4 0xb796b65cab0c93bc5d5af)
(br 181
(ke 5 7 0x5fc2ad8f17e768df9da5f8c91564f8df97f17f2fc778e14742feb98ed0ed2fcc3)
(ke 4 4 0x7688eb1e30c5b9427698f45d89)))
(br 96
(br 115
(ke 3 3 0x2ea28eb898f55d1d)
(ke 5 7 0x71a3aab89f1614348e9920cd3bcc30e317e76878866a1a23465ca5324ef0c93b56b))
(ke 4 4 0x312bf8cd13b31eab8bf8668d72fd6b)))))
(br 155
(br 121
(br 157
(ke 5 9 0x316c68f52ba11e2ed5333e5dc9f03058b2ec2eeb09667784f96e18f6fd7f3340d56746097629ced)
(br 197
(br 118
(ke 4 5 0x14e2dc3349f34c334ab04d99a59cbb)
(ke 5 10 0x69b3a24213e3127baba634d50c7b1232ece9b1234c79896fc1aac79953124f84f98f1de625530b75dccd))
(ke 5 6 0x58c7693ebb96f18963c5bc6fd8f36ac98c48c49b53357537619f5d58f54cbb)))
(br 106
(br 171
(ke 5 7 0x2fc26d8f62ce717f5c57f33591316634334aeb1263d3b)
(br 191
(br 157
(ke 4 5 0xbb6341865f9da1ad1ac5dae25f99a0da2bce3)
(ke 5 6 0xb18d6c798b2e231e58d890bb35adc95617e2ed8b326bb8c3))
(br 186
(ke 5 8 0x624d78ddb0a6b48693e1da1cead91e372c6b3ea985b8cf98b09f5ed8f0d7af6578dfb262fd77)
(ke 5 8 0x5dc66b263358f35a31ec48c496e18f574e75ec67c67d890f763cc6a7635a1c63155d13b63553))))
(ke 5 10 0x6485d97b0ab54cc498f38431e69a76668e72dc0c31ce9dae20e14ed8913b63d57)))
(br 163
(br 121
(br 107
(ke 4 5 0x1992347ab3a5756b051a365ccd5)
(br 185
(ke 5 8 0x16619ada86a8c49563bc4a877936d699a0cd3bced5ec3bd6b)
(ke 5 8 0x2ee2eab585d5975ec121234d517b574778ed0ab344b599316b0f72adbb08f4ecb33357f)))
(br 141
(br 122
(ke 4 5 0x1b5ad16a698b73b51316e2bd131c635cd5)
(br 118
(ke 5 7 0xd516a0899aa699a625c608c73249b0d51aa5a99e19e608638c123c5fcaf38c1aaba833d7538d97)
(ke 5 7 0xb532e1823242d4cf38c2cc5b4d709723a5a99e2f6579c61125b4719f66a8c5)))
(br 106
(br 191
(br 125
(br 186
(ke 4 3 0x376c7a1a67d996b46b4856656d)
(br 182
(ke 4 5 0xb72f630438cb50e32e67b913)
(ke 5 7 0x16a574574ce8da3c410acc9ad332dd96113638d910b71992c2b59733dd1d)))
(br 113
(br 157
(ke 3 3 0x2b22dcb32b2334af)
(br 87
(ke 5 9 0xf8b761a23044bb1e1f166da535a6657333a908f52ac2422cd7b3367395b)
(br 71
(ke 5 6 0x63c6255b0da9561562cc519cebd839ca34845a99d0e13344851d2ad9b)
(ke 5 7 0x1752ea518ba96e7389b073b96ad839ca366c0792d451af666cab))))
(br 107
(ke 4 5 0x146789ee8e9e2b589b0f156c146458ac97156ce7)
(br 89
(br 122
(ke 0 0 0x0)
(ke 5 10 0x895cc7b26cd11ac26c951bf56c56cd9b267396b27612a2f67396b276334ab0a530c12a6384a9ce2d4e1))
(ke 5 8 0x4d8326739561ea638c36ec2ad6b03448f39c44caf2e4649462d4e71ea4d84789b30d5b)))))
(br 171
(ke 5 7 0x1970cd38c66d7533cc484b8cd91e27d9f56c67cc496b44c66d73)
(br 181
(br 185
(ke 1 0 0x175)
(ke 5 8 0xb0a262cc688698ed1712b6669ea19223a789ae1663366bb2e1864f8c719935dbb1a265c38a665bb5bcfb))
(br 201
(ke 5 7 0x899732ac44cdbb3e5c4af6fd5b066d8744d8f15b5ec38e35d8f5cd75)
(br 196
(ke 5 6 0x4ec54cbd95b0b75cd750cc96a6d50d16d2e45aa1acd9ad5d5bb)
(br 221
(br 125
(ke 4 6 0xc790d3326b57b2e6ba96f)
(ke 5 9 0x1c619d63d7327608f35a7758f44cbd956226156c391e2bce3332cd87c58f5cc674c899956d75))
(ke 5 9 0x2e631e519c665c2ad7b038d8f23cfb061dbf33e51ab65cc17311e7d8d7226c79532dd75)))))))
(br 96
(br 181
(ke 4 5 0x1753bc5cd1d2c234cef334474f1069aea334ed)
(br 176
(ke 4 7 0x324e31ad5cce3474628cd2ac3353b)
(ke 5 7 0x19d48432490aea1da38cb9b36624cf0ed0ef1e2669861da73ab611227d3b)))
(ke 5 10 0xe10e354c7a8e70d7314668d111d5cce10cd3c447ced5acbd8bfa760b5434fb)))))
(br 106
(br 125
(ke 5 7 0xc799f5ac30cbf15939dbf16756c23a5b9c6bf8b382fd9f5ad5d)
(br 113
(br 171
(ke 4 5 0x3258d2d428cb719a3765fb1e59c5f8cd18f5758b)
(br 141
(ke 3 5 0x10e2dcbf33e17e6797f)
(br 196
(ke 4 4 0xc7aba474474bf08d634b7)
(br 95
(ke 4 5 0xda36b3e498a51ac5849711d2dc5dd5d)
(ke 5 6 0x4a956518e75fc2b2bf85657f2dc8f16733c2dc1ac254975fcaf)))))
(br 173
(ke 5 6 0x574618cf33e3163165faae19a67d8907395e1da5f86495927d7f)
(br 179
(ke 5 7 0xf12bc6986998733c63466b7e8d9262fe6698d3c437ebf9da3dcbf)
(br 95
(ke 5 10 0xcd3d439d9f19f3c455cdd9da0c33c5912b239c30add835ab276839d596b5bf176bf867c67d5d5acf7)
(ke 3 3 0xab12e31a738bb))))))
(br 121
(ke 5 7 0x648a13d4688bb84f9a6b099a1de39d7f0c69ea19d33ced185077b7e634f534c15e33cb333567)
(br 141
(ke 5 6 0xb51827688d59d1d16a64856451982769c61da3bccf)
(br 176
(ke 5 8 0x39c2fc38cc91c25b833c779821925fce1334971c233c5f8d6982334b50669c2628f5)
(br 181
(ke 4 5 0xb31f6474bb9da5f8688ed3bcc1)
(ke 5 7 0x18d644b38b39da2ce15d2fced3042dcbf33c33c574c13b47086789f2ca778b28c938ccd)))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube3_ : ClosedState 279 (0x24000018001300000000000000000000000000000000, 0x1000000166002c00000000000000000000000000000000) :=
(br 106
(br 163
(br 186
(br 113
(ke 5 10 0x19b3261ce0decdafe19f28c698a51661a65791e33eaf89923c224931a62945c8af1772cc2cce70b925ccf)
(br 102
(ke 3 5 0xb3664f115734c7a8b5)
(br 223
(ke 5 8 0x3326242d478826d7b0cd936cc9cedd8e730e5b49f0772bc39473936cb84387d98613615e519ce688f5)
(ke 5 7 0xcfae276b2e45b622e2ce81a2d2ae2c989090d2da5c591086b26c48cf8bdb265b599))))
(br 174
(ke 4 5 0x664e337667d7f0b339c7da26c4921)
(br 171
(br 102
(ke 4 6 0xca96a6241bcb9ae26645c42cd993c423cd3)
(ke 5 7 0x599ce2da5a8cc9da19e718f12fe639ea38d710e35dcb9a2619d38d21))
(br 204
(ke 5 8 0x2bcc8ad6274b69462da13a51b3e1c66687188696d37aac87899abd921)
(br 196
(ke 4 5 0xa9ada5197b61c1cabd99a32267d93)
(br 189
(ke 5 7 0x5c43959523c5795f11b2fedf8acb26c89210af2425c438cc91e2394cd)
(ke 5 7 0x5acbfb6232ad8ad60d35ad9f0c31c6bbb22322b6921)))))))
(br 157
(br 172
(ke 5 8 0xc28c993313e2bcc319e0ed3325fb3ec3ad633e2fd7f)
(br 179
(br 103
(ke 4 5 0x1571393b4d330cbf0bf55c34cb30bf5756b)
(br 196
(ke 3 3 0x574cc9ea3c4bf)
(ke 5 10 0x3b433230e438998d8b7a3359961ccf986574bf5ac1dab8aae0b30ed33258cab8c92fcc30ed25d7f)))
(br 102
(ke 5 6 0xbf2feb8b0eccad6358bf96b13ab89992fcc30cf0e52fc78b1219f5ad5d)
(br 95
(br 207
(ke 5 7 0x1e2c8aee26ac4aae3b5352e26643b4e52bab582749f1da39d7f)
(ke 4 6 0xb599912e1dabf86645a9da6183c4c355c55d89))
(ke 4 4 0x1cebf873b3e2d66784789f0b533d57)))))
(br 154
(br 113
(br 175
(ke 2 2 0x4e4bd99f)
(ke 5 8 0x7695d5fc234bf28d7f17e2cc8f15e738c48ab8d299f19f55c5b5dccf0bd91ea98bd8518af66d93))
(br 223
(br 201
(ke 4 6 0x19f2bccb986b5857ccb33c5b5530af1462cce7)
(br 171
(ke 4 6 0x32233ccf946116b597767c5b5910ed30cbf)
(br 181
(br 95
(ke 4 4 0xed13e67c67d5d2de61861b3e5748b)
(ke 5 11 0x3c4c396a34c7d89d614c30d767c0af61c61d9f30d9704f8d767cf5187226c495d))
(ke 5 8 0x18512e76986af8c889739d7f1775b439c644c36743227699d1775b5890bf0e75fd5d))))
(br 196
(ke 3 3 0x6c57f45c44d93)
(br 201
(ke 5 7 0x1b919f26c23ca339c61b361dac28c299e6184f9ea19eb9ad630a5b553)
(ke 5 6 0x2d6ab99f5ac5acc35bd9116b6143228b861ad657d7f)))))
(br 153
(br 181
(br 185
(ke 3 2 0xafb26578bf)
(br 97
(ke 5 8 0x2ce3341465f86595e06d2fc4493e7682fced2d4bf1da17e4e8ccada334344c713e788e1)
(br 196
(ke 4 5 0x3b45f85a9ca19a7a88d2d44f97e2d4d71962ccf1)
(ke 5 5 0xf527c35c8f1761ae2cd8761d9933e5f8cf9952d46b))))
(br 169
(ke 4 5 0x59d891da3245b4e70c966575)
(br 97
(ke 5 6 0xed27247b32674c49960d130aacb261da1673b4bf5fd5f)
(br 139
(ke 5 6 0xccabe6542e24ba268997e4c8b55d466567624ed175332654c9)
(ke 5 9 0x17167c5d5730479da1da5fb121595b4b387392627cccb261ce3d83b5895b465aea5fd5f)))))
(br 156
(br 118
(br 179
(ke 4 6 0xc316d332ba96d30cbf2a632216a729992ea574cf)
(br 172
(ke 4 5 0x2f65b57517b6945b5911532fe5ad95)
(ke 5 6 0x2d6869991ce32d9f2bacfb36718c32babb8618ccb22b597e7297b16a44b72574c885197b66575)))
(br 182
(ke 5 6 0x5fabe332166718ccb36cf9ce332332c987393aafab21673447245cdc10c319933cd13c56b)
(ke 5 7 0x1c6a995933c5642d4e35dcb9b36cfab25dce70c8ab2af8baaba2ae33cae8f11a62fd6b)))
(br 161
(br 169
(ke 4 5 0xc488767c8f33267dbb32e33e7a93e19167d6f)
(ke 5 5 0x22eba92e8bae25d4ed1cabaa2ec48ac8cd073afe71aee3221accc8ba8cd6256b))
(br 171
(ke 0 0 0x0)
(br 169
(ke 4 5 0x2e243461559189574644eeb7623db1095624ed)
(ke 5 4 0x10d0933b47299ac9b76bb9da6199f66cc4866dbb3b4e7)))))))))
(br 141
(br 163
(br 118
(br 105
(ke 5 7 0x38c16a479422ae4b89e8ba96a6389b2a430c8916a3049e93e0b55d4af)
(ke 5 8 0x8f3949f0b52242853d23ccf0cf2bc0f66698e1366482d4c70a318911d23c5196a25ccf17b2bce3))
(br 103
(br 120
(ke 5 6 0x7194a1caca8bb8cd4749e8474e35f41c650868a3a39589)
(ke 5 7 0x1a22cc1ec55cd323a07b334519a25d51d11d5dcb50b5394e3))
(ke 5 8 0x1ea0f527ccd34c4f49eafaba8fb0af1ca788729a66188e8f50ae9ca4f4c335c57ce3)))
(br 161
(ke 4 6 0xc7087324625bb192698769ea4f8d78638c95fd17)
(br 169
(ke 3 4 0x665593764f92a28ced)
(br 158
(br 103
(ke 5 6 0xa134d6b19a0f16146895738c345890e361d172d4624be8d28b35ace5)
(ke 5 7 0x624cb15930c564bf09d594be8ba94a264e50b51822849f15e699da45d6b))
(ke 4 5 0x5655f2ee33c5aace69abe177564cf0d35aced)))))
(br 156
(br 118
(br 81
(br 115
(ke 5 7 0x3a98e564e30e35d4c10c726c2ea5fd9b2ee5c85c8a913a5f8b5)
(ke 5 7 0x33c62865866ccb07b2ee7199e5a8b593b0aeb12152235993156b0cfaaebb99e5f953))
(br 96
(br 158
(ke 4 5 0xacb82bda1a382b395d62439d99)
(br 95
(ke 5 6 0x336ab9261ce9d8ab99e33259cac91a37e22c32d5f27c4ec6fc9f19933d6b)
(ke 5 6 0x6246598eccabe5acd31ce18e9a8ca96a1b559069b2e38d67)))
(br 71
(br 169
(ke 3 2 0x19556431c95)
(br 205
(ke 5 7 0x2e4c74f4e72ea38cb534c1e261996314294718b396a678b386913e19e7395d0c530cbf)
(ke 5 8 0xc48d317e1672fcc30b532c21c9b1c6c48468bd8b530c4f97eaf85fa7617f57ce7)))
(br 101
(ke 5 6 0x4f42bc872444391238d670914f4cf2d41724f84e8b930cbf)
(ke 5 8 0x19e31ce72a439c6795e19e5d85a8575892ea7397219e2aeb58679c65f85f8c899517e449a614a2fcc5)))))
(br 115
(ke 5 7 0x345592b2ca98932219b624c897e2fe66d3d2d428c2d4204a317f235590ba96a264e51c52e50d)
(br 112
(ke 5 8 0xae82d559033ca52d55f18e30cb51661852d44699e19e52ad69e8c5)
(br 82
(ke 5 7 0x594ab9468693538c7a99e19623c5f88699e15f33c30d6b4f4e5)
(br 103
(br 114
(ke 4 4 0x31469ad65489e96a0d32d559)
(ke 5 8 0x19b5b4c51727a8234f534c3d4e30ac93538c3d56d2d43449a8c11352d65a86156b4f4f1))
(ke 5 7 0x5ac6291e4d459c8d0d326412e4eab2728f115f0b5a7a2b2b288d394b5))))))
(br 161
(br 115
(br 96
(ke 4 5 0x4f4779713b5752b22ea5c45653d13d3b4b5)
(br 81
(ke 5 8 0x7090d04a90d2bcd119210d344ac88689d3257f0c9191336649595fd1d27a5a8718a91925fced)
(ke 5 7 0x51cac8d32d45bcb512a3129e95931c5d9da21a12a322bb9530875c5750ef564c9)))
(br 118
(br 101
(ke 3 3 0xc488f45c34c9f)
(br 96
(ke 4 7 0x2d631ca997110e698ef08718e3bce3)
(ke 5 5 0x1066394615e3d9172a6639c6ac98918ea9aea136b8854cb5224d3)))
(br 100
(ke 5 8 0x71870a1a1c666867ca30af5d423e518af334f1060a1aa3886aa6718c50b3334ef17509f334f5)
(ke 4 5 0xa99228e96a2ea3d9570cd664a3))))
(br 101
(br 154
(br 103
(ke 4 5 0x1464842e6ab9894f455cf12d455ce51573b4bf)
(br 181
(ke 5 11 0x5a8e54f4f109d3142d4ed30c30c90821cd31ca9e93e45c0653049f1865f89e94a384564c9)
(ke 3 3 0xc49dacd8c364517)))
(br 158
(br 181
(br 112
(ke 3 3 0x189274528a1)
(br 118
(ke 4 6 0x788b534a1573957538216ac295d)
(ke 5 8 0x3c45a96a244ab9ca1e255cf11ca5a99e099394870e545c274678f519a4f80cf2fd57394a5)))
(br 139
(ke 4 4 0x17d0b5332768769ca2d42fd8b5f557)
(ke 5 9 0x16a678c49da0e296739438cb555ca50f1624cc8a53d42a4bf55c5a9cabe99e3842fa5d4cf3b59b)))
(br 169
(ke 4 4 0x4f9da30c3bc3d49f3245d589)
(br 97
(ke 5 6 0x1ca1c219276aea30a1da1da7297e0892fc6899a324ef2fe35c294bf5cd6b)
(br 181
(ke 5 9 0x1ea3049f1925cc3045297e1ec17e17ecc93e614b990e0c12fc5ab12768e1)
(ke 4 4 0x18917e17eaf8e10ba95f27cc9))))))
(br 181
(br 118
(br 95
(ke 4 5 0x6793b16a16a699126996a9a8cd2ba4cc9f)
(ke 5 7 0x13b2ce5a93d0b52846499e13d27c2d4c2a6a4f49f18e4784f93d3bcd3))
(ke 5 6 0x32434c628bf33c5cd9728e4f4d30999925f99a2b216a8eb7a6193e594cd0cf4f42fc5a973324f1))
(br 118
(br 157
(ke 4 4 0xb55f467d771675c467d79)
(br 187
(ke 3 3 0x44c931c69a975)
(br 139
(ke 4 5 0x27a6697e31c2fce31470bf4f4cf)
(br 103
(ke 4 5 0x2e6c48ef4f42c69e9c62fc62535)
(ke 5 6 0x9e9ce27a7393d51cc708916a5f8cf97509e9a6a393e09f33473821d474f4c3)))))
(br 115
(ke 4 6 0x6253d4f4c492a1925f97147417ebe96531267d35)
(br 113
(ke 5 9 0x9d89e8528b8a766685f53d2d42348b152668a516a4f5470a54d4cf)
(ke 5 7 0x23a4f427ccd2fc6493513b5f43354727a678788a393d33c14a61a7617ebb827c5999a2764d8bf324ef))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube4_ : ClosedState 279 (0x80004000018001300000000000000000000000000000000, 0x1020000166002c00000000000000000000000000000000) :=
(br 96
(br 154
(br 171
(ke 3 5 0x9097f3165cc778cb)
(br 156
(br 118
(ke 3 3 0x6b5794ec65959)
(ke 5 7 0x5a95938c44cd50e316d38d89354bf0a31227b84ecbf05f9c95f4b506a97e44c9d39c314ef))
(ke 5 6 0x1de65c89877ae60ed1b45a9e26789d9aa5f976b19c662c9d9930d55ad7f)))
(br 156
(br 118
(ke 5 9 0xae96728c638b52ba5f4d68cf87198e2d57521c9d0da2fab38b3aba5e4ba85a86d6b4314a92fc29d59)
(br 98
(ke 1 0 0x15d)
(br 106
(br 174
(ke 4 5 0x34d670e35d42dcbf1e62ea1b4f7)
(ke 5 7 0x2b2d685985b97e68a2628c47cd112a0d15b45b97e4e8cfa1a07b9562fd0d0ab564e3))
(ke 3 3 0x16a7197e3dccf))))
(br 161
(br 118
(ke 5 5 0x58cbb33465ae60cd32c7714e2e265aeacb97b2b2578669de368a90af5c421cef5d4e3)
(br 134
(ke 5 6 0x165334ca97348466877aea2dc21caf38c0ab2bce309f3ecd5)
(br 142
(br 115
(ke 4 5 0x2545d57f1210b55d46b28e5657b2bc51d6f)
(ke 5 7 0x1c62ea484af38c12a789a65b82b25597f38c7d9aa06599734c9f0b52bcf3))
(br 98
(ke 2 2 0x19a798ef)
(br 102
(ke 5 7 0x2bc55c9f3cc2ac379c60f6599731c613e5d992294ef)
(ke 5 8 0xacae2c98564b36b4b687b8af34464c0f6326ce9664ea422da5fce30579a262575))))))
(br 157
(br 179
(ke 5 6 0x16b1e6cf87b9468d8f31de8d9921deb5af619e1aa5fac60bf6c4ed)
(br 123
(ke 4 5 0x1971e61f66a95eae97e29c354fb17b3bd61)
(br 102
(ke 5 9 0x5ec5195733ce326e1c6316ab97e26e798ab8d891235abd9da0bf1062e42ec7d67cef)
(ke 3 4 0x1c65b8d1aae2aebf96b))))
(br 118
(ke 5 8 0x22461b762f646ce31b11c689973564898cd17662c1ed7b4dc658bf)
(br 106
(br 171
(ke 2 2 0x3c4738e3)
(br 155
(ke 5 8 0x1561acc983d8668b75ed5d2ace306695d38cba9762be39cfb1e213e334f3)
(ke 5 7 0xd35857b5d47b9f65fc1f6b0a2619e46cbd8af38c33a559210cf5ad73)))
(br 134
(ke 3 5 0xb09532e65595738d47)
(ke 5 9 0x23e44c5ad730e73ec1ecef224538af1562ba5d51d0c92aebd88d96a718798f131413e798f10f33bd37))))))))
(br 103
(br 156
(br 118
(br 95
(br 101
(ke 4 5 0x1671862d481294224529aa2e42d499)
(ke 5 7 0x4ec39425cb512e9d9732a4b707aaf616a152a0a76518ae97b55c47cb998b0a959d6b))
(br 172
(ke 4 4 0xdd94e47c8919638cb559c67573)
(br 179
(ke 5 6 0x788659123d43c45c8a938c29cd30c54ec3d94e16e7187a8890a938ca31c13d4719021026b48932cb5)
(ke 4 6 0x7a8d799738cef8ef0e365c8f8cb28d91))))
(br 134
(br 106
(ke 5 7 0x7196a32cb56bc38d6d11339c59c2d4e30b52dcbf03c96a1262e48934c67d57)
(ke 5 9 0x4493234c2dcb50b529c2d4bf0408b38a7294b517e65865aae728b9))
(br 122
(br 62
(ke 4 4 0x35e3c46b4b51eed78913458d)
(br 70
(ke 5 6 0x26abd96e5f862cb76b45ad1305b97e31a5aace0a13bc4d45b4d1354a3)
(ke 4 5 0x2cec78a116a3685f9a2b58628a106d2e535)))
(br 114
(ke 5 8 0x9918a549c65a8a50549c64c8fa16a5648991a18a5ed5d062c8d16a5b8cb2fc57557)
(br 98
(ke 4 4 0x3bc4d48d26a7885f9deb695d)
(br 106
(br 174
(ke 4 5 0xb38bf16b4ec5982e4f72dc2ac5f8b71ad28ce3)
(ke 5 7 0x44c7d2e6112b696626a6583c4cb16d16d59cb33441b40f25a8599463e9c60da1eeb587b967234bf))
(ke 3 4 0x62cb98cb22627632cbf)))))))
(br 154
(br 106
(ke 5 7 0x64c69a266fcaeb165f8acae62e6cb8b9aae18b2425a85ecbf28ce3)
(ke 4 5 0x65c5f95d18d16ab687789d996afb16c897e48557))
(br 160
(br 106
(br 95
(ke 5 8 0x3b4658c5a7619ab08718668e32f6768b75d41eeae9733dd5d1b47299a4ec574b70c32ba2bacf97559d6b)
(br 101
(ke 4 6 0x3dc78876946156449da5b48e96a1da2dc97)
(br 113
(ke 4 6 0x30a5aa262cc65ca30598c68da5a8ab3345ed67)
(ke 5 6 0xaeb5e1567a8e72cd130379731a659ace1713b4aeaf655c334a316719a5a8ab2cd1f))))
(br 121
(ke 4 6 0xc916a2ea29c41af632d673b42843d4b09665cccd)
(br 141
(br 114
(ke 3 3 0xb0973334334e3)
(br 118
(ke 5 5 0x146519c6615752d465952c296a389632be71aea8985a83e8895d4cd)
(ke 5 7 0xba8be8a35d46bc7b2d56138c4299a0e3042992b0973334ef)))
(br 101
(ke 5 9 0xfa7685d5753265ac5d589204ed2d40e276876aea528c682d5675f45d4ed0a516a5f9ca0a92d51d)
(ke 5 9 0xe34ecae8e53341666691a2d43351d05a91a334f558416a394ab0e35ecc5aea19a17e106669ca3b56b)))))
(br 101
(ke 0 0 0x0)
(br 121
(ke 5 6 0x68c69ad65cc698b55ecc69deb382d56720c1af20d672cd3b)
(br 157
(br 141
(ke 5 10 0x65cb51aa0b30ce4985b1923d94e10a579c6d7816a7194ed1828dad3765858b0a765ccd)
(br 171
(ke 4 5 0x68cc5b16c5b465b97e316518ef)
(ke 5 7 0xbf59c2cec7869ad65ecc5871aba5f8e570cc9394bf5ec2d4d8ac6b396e1aa16a354e328d61)))
(br 181
(ke 4 6 0x1ea6a9aa6684196e2da55a3e2aeb98ef)
(br 171
(ke 3 2 0xbdb5e71973)
(br 141
(ke 5 7 0x17538c788ab47dbb0e30669c653b461752f671b2e19347c38da30e365cb30cd8b5326718668b558513)
(ke 4 5 0x33664ccb91f1132e664d131bb5ccb758447d7b))))))))))
(br 89
(br 106
(br 171
(ke 5 11 0x25c6591b31c4b93b6bc32d1f09f11b47cd309dafe7388fae638c1865cc394cd5acc58c88e34ecbf)
(br 160
(br 179
(ke 4 5 0x16e3c57b47c638ae97b2bc28c5ecb717b5acbf)
(br 137
(ke 4 5 0x1611ce28e7a8b5b0a2fc3855d)
(br 186
(ke 5 9 0x294728b90bf2244a99a614b686fcc791f1c62fd7b5743358d)
(ke 5 7 0x6197eaeaba4f8bf0e3644c9b223823e95d1b45bd7102ba5faf63c8b9394cd))))
(br 105
(ke 5 9 0x9d95e05790e468579325a9324492a2d4634cd18d4eca393e0b7276b597e1473d5210af17e264c7)
(br 182
(ke 5 10 0x3125fcb58bdaea718b518e16e788a39bf2b27988995939d4317e2b25ac71a720bf3c5670acad62fd35)
(br 215
(br 163
(ke 3 4 0x33ab7a865593b)
(br 154
(ke 3 3 0xd8ac6bf93b)
(br 157
(ke 4 3 0xc6ace57b1ac696e5ecbf)
(ke 5 8 0xe363c8985a99a19a638738b75ec25d2150c2dd670ba9435ec5ecbb0e762d37))))
(br 185
(ke 3 3 0x23e6349c947)
(ke 5 7 0x37acec2a6a51cfb394788f34dcab26e669373cc7dac21375ec51d93276738559ea0e75fce3)))))))
(br 121
(br 122
(ke 5 6 0x16a50cab3344b8fe689616b48530e66866aea28cc9)
(br 104
(ke 4 8 0x2fe19a124cd2ac334c550c9c93b13b4dc7f)
(ke 5 13 0x13a1de3bca1959146b0973324788ab13b3169b99a03d99a6bc3357f2deb096a16a137584cd31450ce7)))
(br 91
(br 115
(ke 4 6 0x9d8953249f10d5bc5f89d04997e564e5)
(br 112
(ke 5 6 0x1596b57513a3148713a564584953945744e97518a8e85ccab2ea558d325455a822f69b93b584cd)
(br 97
(ke 4 6 0x468f22deac8b092a2ae4ecbf08d334e5)
(ke 5 8 0x17e14a66a3a0cd3d48e9a614a2c6574bd84ec7f17e8686f28c5f8852ea7a992718e5))))
(br 141
(ke 5 7 0x565473d49d8d113b1de7199222628eac96739431c578b08853bc1ea6493e2accd)
(br 101
(ke 5 7 0x3bc648990ef294324ab16b1924f8a5434504e518a14a9c8275594d41564f941334e1)
(br 156
(ke 3 6 0xe51de618d318a4c8e1)
(ke 5 8 0xbf9c66489d9a22ea468c93344e8a50af23a5a8c53842ac439c6778f5071af64ed0d324e718a39499)))))))
(br 68
(br 106
(br 95
(br 157
(br 181
(ke 4 4 0x1f61acbf87bb161f65855d)
(br 118
(ke 5 7 0x18b4e455ca319121c618ab1469cb76316ce85b8a31862ad7f)
(ke 5 5 0x9a8aeb161c61c6c8aae2ba57c5758b5846b58d4d42dd6313555d7f)))
(br 155
(ke 3 3 0x618ce5ece328c28cb7)
(br 154
(ke 4 6 0x18b634d8963644bd9732c69c865aae0f12dd6b)
(br 156
(br 91
(ke 3 2 0x2e6574574cb)
(ke 5 8 0x15d3dc72ad62bab18a50b19562bab59da1da28c6c4362b58d632cc316b24d671590ab3b4e3))
(ke 5 7 0xae8f71c61c6ab8ae9da1672e2bd8ababa58d750b399a3b45b92a618b98b3986c28634f75756b)))))
(br 113
(br 175
(ke 5 7 0xe70fe25c4996a32c564bb17f635634ec8d87f21c2ec4ba6e55c4dc4d5132d4b7)
(br 63
(ke 5 7 0x7389714326e5b9567394632c5b8a192eba85baae0ba9562c65a96e3dc44c7b8b71592ec4dca339d7f)
(ke 2 1 0x972ecb7)))
(br 101
(br 154
(ke 5 4 0x27d7f5ac9f5fd133264f8af96eac8d785755f5fcf7)
(br 161
(ke 5 8 0x32e4fade1fc8f9563dc27c971751736b47b8d12dc34ccd)
(br 160
(ke 5 7 0x18d5d45b8baabe768bd96b16e8e8768bda3ab38c99570a516eba876ace1a666ae216e1567b8669753b55d)
(ke 5 9 0x7f31c5b49f16e574574ed2ac3c4728ed2d43b47b95925c574d3))))
(br 104
(ke 4 5 0x51c912767d85d83b96ea185d8b70bb3dd1f)
(br 92
(br 143
(ke 4 4 0x1762ac6187b96e13e2dcfb)
(ke 5 6 0x26eaf844ce71fc44c1e65d8519ce9b93e14630c27cbb1a628e9d93e17c25cb739cfb))
(br 99
(ke 2 1 0xae89d)
(ke 5 9 0x2dc73a825d8970bb2ac39c564b7244191274b705f16e4f94615d2dcd316b1ee25c5b84fafe5d4c3)))))))
(br 121
(br 118
(ke 5 8 0x50c4fade11b29caf05598e708b90a730c26eba99a0ce99aa18668335ad50d751674e4cb)
(ke 5 7 0x5797216e6893e5da6e2bc2bc83334484ba96729c6999a2d46882d56b5049c99614331c668a19753451d))
(br 91
(br 118
(br 95
(ke 3 3 0x34c71869a722ea4e4cb)
(ke 5 8 0x1c62ae2546c54328eba93911b59cb534c34c7a99a1dd5d42d4590ba96ab895d2724d4cb))
(br 122
(ke 0 0 0x0)
(br 102
(ke 3 2 0x1e22fc384d3)
(ke 5 8 0xa193717e38d0d1592ae13ab09c209516a254e35d4ba8bf25439cb55845d44a9e2688344953851d))))
(br 112
(ke 4 5 0x1da334ac9ca76975504504cd1594d4cb)
(br 118
(br 101
(br 156
(ke 5 8 0xab2e4cb90e9a9caba95659c204a30af2ce6186197e5a89f)
(ke 5 9 0x372186b8887186c6b0a5aaea3624f99d05a8395592bcab18e23e1565790e1424fa862ae64535))
(ke 5 6 0xaf0e331c5f821ccd0ab31ca305a9c621cb515e31cd30a116729c5051330d1b))
(ke 4 7 0xe717f186688f50a722646d391592ba65986728cd))))))
(br 82
(br 156
(br 118
(br 186
(ke 4 4 0xe532cbf1ea196196bd82fccb754e3)
(br 179
(ke 5 6 0x5d9aa28cbf0b70b517e6a9c617261831a4096a2fc3aa624b5394cb)
(ke 5 6 0xcb1c618a15e7182bcb532d590d53227296e5195716e718719911912dccb0a7564bf)))
(br 95
(ke 5 7 0xabafa21a5b9ca2dce337a6455f1eed28af9ca1caab8f72dd8b1ee9d93a3d4d7ace3c42dce3634d5)
(br 134
(ke 4 4 0x29c38c6b1967b8898e52d4d5)
(ke 5 8 0x1ea4dd5738cd10ab0b51f4cb0e30ab3dcb90d111a156718f1254d50c51cace8172619ca3857d))))
(br 106
(br 160
(br 74
(ke 5 7 0x579c61f67b95f38d8d17e34a17ec88c2aea0b92fc244e3634ed1b14742bc0c35ac792fccd)
(br 95
(ke 5 5 0x719670e53349d89d82caea5bb0a6fc9d8cd17b59d6b)
(ke 5 7 0x769863dc1ca2bd8f05baeaaf9c61c6c28bd84b90e28d753b43dc5d5854743958d079334cb)))
(br 157
(br 95
(ke 5 8 0x3767187a5671bd4d4c2b1ac883b59158c6359f5fc55d890518c323a316c692255d6b)
(ke 4 5 0xc32bcaf59ce319a3dc27cfb))
(br 155
(ke 5 7 0x1851ea2445792a718c307196e5c83b8fb1c66882ad7f0ab244bf)
(br 161
(ke 5 6 0x1963ecb70b716f31d931750af564e31731c66687a85b9a238cf7)
(br 113
(ke 4 7 0x2bcf717e28c578b732655d35)
(ke 5 9 0x2fc7dad655c3ed47635735aca38bf9473ec2fcbf996196ab96e17315f5fccb2ae2e6a38fb64cb38cd))))))
(br 121
(ke 5 6 0x14e8e9de4dcd10c53b42844dcd11733bccd0ab1a22d4cb)
(br 141
(br 102
(ke 4 6 0xe31462dc3bccb0539c63bc5d0c334438c85)
(ke 5 7 0x51caf8ef3243d471aea0e35d54132ced02d4a09da659ca16e30cd1))
(br 161
(br 91
(ke 4 5 0x538cb334e10cb39434575474869c61ea38ced)
(ke 5 11 0xc728c688518ba8a33243bccd15e146429c62b25d42bced1cacb8539a21da7a8e32ac3b5170fb27ccb))
(br 171
(ke 5 10 0x5f9863847184098610e5b9733b47a8779c665865a6a51c38d3b)
(ke 5 7 0x669850ed2ce334e50e51c24b8b538c5fb1a30a204a33b42047299aba8728f51ee3bd35)))))))
(br 106
(br 113
(br 95
(ke 4 5 0x2458b23a3ec952dc0da518fb0632dc93)
(br 87
(ke 5 6 0x4c8d616a368b7276b384a8c79eec6866d8d236ac92217662d21)
(br 175
(ke 5 10 0x4898d2ec3447f1fdcb1ab2acc593b16746c952ae5b8504b704ab1aba8649ee55cb91350d6174b5)
(br 55
(ke 4 5 0x12262c5b92a55828cd12ec16d28cd12d57f)
(ke 5 7 0x16e0952dcbb14632cab8738b75656d28c7b9562c69a9371674ed7f)))))
(br 157
(ke 5 9 0xc51a35844ea726358b2dc634b1afe55cbf2861ee2fcfb)
(br 179
(ke 5 9 0xa09da76a722dc518504b731c3b4acb1a658fb1413165f82dcfb3162fd37)
(br 95
(ke 3 3 0x55ccb2dc3ed63)
(br 201
(ke 5 10 0x2c6bf99723e28c7b9960cb2ac8da8662c62d37063d4327cfb)
(br 91
(ke 5 5 0x2e563584fb08f9f668847c871533dccb0c29733ec95)
(ke 5 7 0x2724d4cb09c9968d85da6e2367d8c91ee156ac99646c7da862864dd8b)))))))
(br 141
(br 104
(ke 3 4 0x12a51d752ce2864e559)
(br 114
(ke 4 5 0x172618b507d986628274c332c6143b8b3b2e38ced)
(br 98
(ke 3 4 0x12269a7251ced)
(ke 5 8 0x1c63bcc914716e2d4324d31967a8a0844d410af2ce438a34e4b532c2ea639a61c64ec3d547324ed))))
(br 121
(ke 5 10 0xaf29c34cb99de242344b39212344e8d32ec5d4c73d4344504ed32c1967696a0d150c50c7b9964ed1d)
(br 101
(br 154
(ke 4 8 0x32e5ccab8a317e768e11922e62fcc3)
(br 156
(ke 5 7 0x3449d16a3145bace1946286197e1ea4e85cc8717e5a9da07f394e1)
(ke 5 7 0x39431aac8c950ca18f5324314e118b0ab58c2d5533b57505f9da618709430ed30c2fcc59432dd57)))
(br 156
(ke 5 7 0x11355ca7394688729ce38418e51828d733145f9da17f38ca118a344bb0e362c2ce71a762fcb7)
(br 171
(ke 2 1 0xb72fd8b)
(br 91
(br 95
(ke 2 2 0x1a69d8e5)
(br 176
(ke 5 10 0x121324688ab3445fcc92764a9c609d9920fa689c6868254d1394254729721c2628f5)
(ke 5 9 0x1c6648d31a23843444aaea0648d15fce32e68683e9ea394394c5)))
(ke 4 6 0x2d4a307a956146c58a338cbb276648e1)))))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube5_ : ClosedState 279 (0x4000004000018001300000000000000000000000000000000, 0x81020000166002c00000000000000000000000000000000) :=
(br 103
(br 156
(br 134
(br 114
(ke 5 7 0x2dc5296b1fc39c6bca50a529d7b07b2d608929ca50d51e4b50b31ec59841112558be96a29c99)
(ke 5 8 0x17216b2c65f94a6a8cd8d3355630d50d52d5672c62ac699aa16a60aa6718ef0448991935cc66d7b354e7))
(br 158
(br 181
(ke 3 3 0x114e134c728a5)
(br 82
(ke 3 4 0x1c12d59b31e31e66d63)
(ke 5 6 0x6b4b28b2b165a8ac9bb66c2d58f1b339cb518b63c645e72d4bdb360b55946c58f21563)))
(ke 5 6 0x7198f2e4488ba31eb39aa17e6282fca538c5a932369ca07296b2fc6d3157d)))
(br 154
(ke 5 9 0x3bd932e611327ca99de2266198221a1866345a9da6587b8bf061a26769aa31ab9ad61975ad89)
(br 157
(br 179
(ke 5 6 0x77a1a3142fce516ab09a62fc34d5d15d186b58b33542846987ab1a2d4f3)
(ke 5 9 0x5ec2fabda362b2b08c1236bd9aa5f8a30bf5ecb1a3628d8938c0bf5ec62a36778f30d513d3956b))
(br 158
(br 141
(ke 4 5 0xe519b2d4699521ca5a85f94a3b56b)
(br 121
(ke 5 6 0x362c58cb64c305b13125aace1412d56b16721429ca5)
(br 101
(br 181
(ke 5 5 0x34a768ed264b50ef1da528e5175122529ca21565594f11b13b45ed892d541)
(ke 4 7 0x3b58931e2f6529b331e728ed0ed2d55f))
(ke 3 2 0x2957b3b435cb5))))
(br 142
(ke 4 5 0x548a51672e65c8d71c6a987b9675ecd5)
(br 118
(br 106
(ke 5 6 0x5d42d56732c2945cb2659cba96a898a995f38c14a3c88915f2d4bf)
(ke 5 7 0x5a95d0b544cc8ad6658284b503d96a5c82d6438e2658898e30b51466594aba8548b397b2d4f3))
(ke 2 2 0x1c66a8e5)))))))
(br 75
(br 121
(br 179
(ke 5 9 0x26614ecd89d89db3e54dab2664ecc5b1e1ea3b4b723c2365a98b0b54ec908768d74ccaf0ed1c2474ef)
(br 185
(ke 3 4 0x15327a3f98d13954d8f)
(br 177
(ke 5 7 0x27a242708d74f46ad3706ab1a9dafe62c3669e84e8ac9214d42d53d63ccb)
(ke 4 5 0x31e8e8bab1e9b9da1d44a8a55d4ef17f1663bd3b))))
(br 141
(ke 5 7 0xba9daaf8ba9ca3262fca99aa0b51aa8ba721869e82fce51da15d354769c62ce778618ed5fd3b)
(br 156
(br 115
(ke 4 6 0x35d8f13aa993b2c607f39444c5196a3557f)
(br 157
(ke 4 6 0x2ccb7274e116316e8697f59c59d8d19f574d5)
(br 139
(ke 4 4 0x2dc7f274c34f4b50e51c2628a98aeace58cd5)
(ke 5 7 0x314e12742dcc7aeaae9aa0e12758d035d8f354718ef43553))))
(br 176
(br 157
(ke 5 6 0xc99632dc5182fd8d5fc24c4889d63459d5d2dc5fcc989d564d5)
(ke 5 7 0xcb2bec5963038dab3542dce14745a8e5505531530e32ce6a83d4cb57d33))
(br 106
(br 186
(br 153
(ke 5 5 0xd999b0e763cb73b59315676996af859d8f26ea98c783b4cb57d0d)
(ke 5 8 0x16e658e32be2a6c9876ae6634744d8ace10d54c19326c71aa662ced0638e373caf99363d37))
(br 155
(ke 4 6 0x31a9dabe64c276afac6574c799b)
(ke 5 6 0x1933b59966d331b359c3dcac92158c166e8b1aac87dace1fcc6876a665b89f2fd3b)))
(ke 5 10 0x9e88ea668b96311d31a23a38458ced4f43b4c3044a825a98f3b4628559ea1a28ea66af814a2d5413b553))))))
(br 89
(br 157
(br 179
(ke 4 5 0x5b8ef30c4e4e10b53cc474474bf18d574d5)
(br 158
(ke 3 3 0xab394798c1)
(ke 5 7 0x4c86aa6e39c779ca4e86aa1a1371f639d7f28c126294186bfab26a8c5861afe4ccb70ef5acbf)))
(br 181
(br 160
(ke 5 7 0x2749e9325d56f3947987289d3842665749d08993ac69aa1e21671964e8d53851d)
(br 158
(ke 4 5 0x788e14741c26b96a1c21862dcab394394d3)
(br 142
(ke 2 1 0xd159cd5)
(br 134
(ke 3 4 0x1ca304c30c32dc394d5)
(ke 5 9 0x394619733123bc70a6a1aa1aa186dfb324e58d0c30b739462416e5f9ca22659cf1355332743955d)))))
(br 139
(ke 5 7 0xe157479b1646ccb3cd8f17e4ccbfae62e61ce99ade13a14e4e96a798f523a35563)
(br 121
(br 155
(ke 4 4 0x2d437e5aac62b2b198f274d5)
(ke 5 7 0x37e4e86349d63cae91d0379ae38418ebf8b539d3d0b536629d7b366d796a9e85a8f51aaa082d53d63d67))
(ke 4 6 0x1ca9a98f2c23948f3669cac64cce7)))))
(br 96
(br 158
(br 115
(ke 3 3 0xb796a2c69c8ed)
(br 118
(ke 5 11 0x11b31216aba85fad622e0eabfb4a2d4aead62bac796f1b12de16abaabe0ab31d6332c57ce3)
(br 142
(ke 3 5 0xf15cc4e8ab1a6798e3)
(ke 5 11 0x5bcd70d11326bdb135d650af6244dc9f3cc2de57c362b59753123a9ae618af9c65a8a5))))
(br 154
(br 134
(ke 4 4 0x718ed4ecb597e0d55acf7)
(br 190
(ke 4 4 0x7385a9e6272624b535c9d)
(br 206
(ke 4 6 0x65a26b59da2d65f96f16f5cc6657b274d5)
(ke 5 7 0x4e473858d393126a87782d5b10afb625f8d6b4abf85cc4796a899963bc34cbf5aced))))
(br 156
(br 98
(ke 0 0 0x0)
(br 106
(ke 5 8 0x2ba31c9984496a15639c91274382ae8ba1892d663d5d026c7b275c11b41ee59d3b0ab1c6a98489335ad0d)
(ke 0 0 0x0)))
(br 153
(br 134
(ke 5 7 0x7182accb3b45aaea26cb73dc2acaf9c62be7d8ba97e0f72e65f8d75acd5)
(br 142
(br 181
(ke 3 4 0x911acf70ed32c3c4d7)
(ke 5 9 0x768558afb364ecc78af95f38c2ecbf39c57cfb0e32ad753542fc2fce71f616e71ac21ae59cf3))
(br 190
(ke 1 0 0x16b)
(br 98
(ke 3 4 0xf12ac658b51752fced)
(br 118
(ke 5 8 0x1562fc4e8bf96a1723d8f67196a17226cab1172be5faea6a85aad616a21c5585a8875d45d49f09f2fccb)
(ke 3 2 0x1bd57cf15ad99))))))
(br 118
(ke 5 10 0x1a639c5f93b2b2276b39aabf89b9e617eb58638af8f31865a9532f6ba8cb)
(br 157
(ke 5 9 0x59d9f16a5ecae8b395f2fcaead67b9aa15e618f31de16a564e7)
(ke 5 8 0x2ba3dd5d57c2ad0d10d54cd507895d354c30c7aba7997d)))))))
(br 106
(br 134
(br 156
(ke 5 6 0x2c654c3dc7d8f76fcb397eb584d8e51733ed8f0ab15e2dce3)
(br 181
(ke 4 4 0xbf3dcb9996df986b397e9986187b9f659d3b)
(br 199
(ke 1 0 0x18d)
(ke 5 7 0x1c63ec186558b72fc2fc9f34a9993b1337245658d0dfa6a17e9db32af8b987b9860bb2fc384a34ed9b))))
(br 142
(br 157
(ke 4 4 0x5fcb39992fcf71c61865fcfb)
(br 153
(ke 5 8 0x31c5b8f713617f57c30d992eab39735acbf0b98baabe559c62ce3dcfb)
(ke 4 6 0x3ec5f9eeb599f2ce1563c4518bf0f131d75)))
(br 118
(br 157
(ke 3 5 0xaf133112bf98667cbf)
(br 95
(ke 4 5 0x196c4afeb38b75055f1730c359c2dcdfa82b5937)
(br 160
(ke 5 8 0x64c9b31c2d657b2657cab32c0b55d513146254b715f38c2d567)
(ke 5 8 0x224b715f2b25a99615e16a5b9c63c45ecc8b8a6c55307b30cbf84385592ac482acc73cd37))))
(br 160
(ke 4 4 0x5f9ee448e105fad63c991)
(br 157
(ke 4 5 0x2458d394b5b1a7b97e2d4634fb)
(br 156
(ke 3 3 0x31e5cc78b223856b)
(br 155
(ke 2 2 0xf36458d)
(br 153
(ke 5 7 0x559961865f8c6ae6b58b399f15f6657f0bf2bec48fb)
(ke 4 6 0x6591617e61ad65b8c8b262b21f62fc61ad6ce989)))))))))
(br 121
(ke 4 4 0x13d1a227a8e84f4c727a624b532ced)
(br 112
(ke 5 9 0x18e2ca9e956156a093916f2acaf89f4f5750ed284cb18a18e2824e42d67da7a2ea5acab32cb7)
(br 118
(br 186
(ke 5 6 0x2d618e55abe3da7a54cb532c9b8c327d5f11354ccb14603c97e1ec712d4cb2dd41)
(ke 5 6 0x13d39427a5a8e230cb50b56254115927a2fc995accb))
(br 114
(br 97
(br 141
(ke 4 4 0x5f9674e42fd3b5f45ad3d)
(ke 5 7 0x478aca1a2dcbf2b24e93d2a62beba82dccb1562665f84e913272cc857c3c8af9672fccb5056b))
(ke 3 2 0x4f575504cb))
(ke 2 1 0x788c3))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube6_ : ClosedState 279 (0x200000004000018001300000000000000000000000000000000, 0x4081020000166002c00000000000000000000000000000000) :=
(br 82
(br 121
(br 155
(ke 5 7 0x2acb730d53334638639c2478479aa18e16f30c599aa4f84d93d13d344ef)
(br 119
(ke 4 7 0xf520c5589b1a225cb993d)
(br 83
(ke 4 4 0x4e9ea5947096a9e84f4cf13d32ced)
(br 185
(ke 4 5 0x9e99e2bc2f667a8e5985789c99e4f4cb)
(br 101
(ke 5 6 0xcb93a2c69e89a89e99e5a8b195727a4b87b867ace4f53908f19acb95edf9532de4185792e27d33)
(ke 4 4 0x28ec3a76bf8cf20c344ab4f4b3))))))
(br 106
(br 103
(br 113
(ke 5 8 0x5ecb395359d132d4518cd50455d350b551c51c66c3351b5048d051aa651cab)
(br 85
(ke 4 5 0x2b227254d3965c5c47ba826584689111223d13)
(br 75
(ke 4 5 0x3d46893532cc79475cc32c8f)
(ke 5 6 0x5198a344f105ab0e5991315f32c9a9963445187296628e28e688c53c573))))
(br 113
(br 87
(ke 5 7 0x2e62b2bf9712ea5584993721cc58acb1e3d4345372ad5f09b95646cb7)
(ke 5 7 0x51c2ac5a9472dc2ac32c9710a60a1a234910911e459cac93725c5640be4d9ee44cb52dd5f))
(br 97
(br 123
(ke 4 4 0x1415accb23eaf857cfb27c32caf)
(br 114
(ke 5 6 0x952de7daeadd84dccd65c9f09519a5ccb70d10b35ccaf)
(ke 5 7 0xb311225d9726e768f123c4dc9f23e4d8d104ba3e1963c4af5cc474fb)))
(br 99
(br 125
(ke 1 0 0x15f)
(br 122
(ke 4 3 0x13a325134858d2ac5c4ed)
(br 112
(ke 4 4 0x224af86b244d12ac32c97)
(ke 5 6 0xb31730b52e244956659da091474d10b515633e5655f1752be7885597351c9b))))
(br 87
(ke 4 5 0x32e156b9b16acae615668abe658b3)
(br 89
(ke 2 2 0x1732dccb)
(br 79
(ke 3 2 0x19626c57cfb)
(br 85
(ke 5 8 0xb51dd5f2fe9991326e2e67b8345331ee3d48f0f551c236344cb2e64dc57cfb5bcb7)
(ke 5 9 0x26c5bd733b42e6af9ee6596a4dc5ac1ec2e63d9361ee68abe1415ac51a3e7d96e1431f647c57ccb2dc97)))))))))
(br 112
(br 156
(ke 5 8 0x2dd3d1da28ce31a20a72ad3d33c2d65a8ab31c15f3ece50519da5593d32c5f4c5)
(br 81
(ke 4 5 0x1412a6196abaf62aca99a266a82665750b74ed43)
(br 161
(ke 3 5 0x55ade5d4ac996a993b)
(br 91
(ke 4 5 0x6255f0cb276ab9531413ec72a82559963456b)
(ke 5 6 0x1890ab54c2e672a26334729daa08aca6a09f15eb583954133d3d)))))
(br 118
(br 101
(br 169
(ke 4 4 0x1752accf2d4a3143564304cd)
(br 85
(ke 5 8 0x5ec6393d5d49989ea72af8678b9a662e2a08cc9ea2f69ead62660eaae628c72aeaa083d9414f58f)
(br 90
(ke 5 6 0x2dcb998f30cb75049c8434b74f45c48757c282ab8619415ac50472aea27a408716245f5414e4cf)
(ke 3 4 0x33d9b18eba93d57c97))))
(br 113
(ke 5 6 0x992be2829c98e5a90d2be10e9c9822d5472ae3129c89ca826786386785a91e9c8b713930553)
(br 99
(ke 4 6 0x5396a5cc518cd04499e55897)
(br 119
(ke 2 2 0x13d304ab)
(br 102
(ke 4 4 0x27c8d84799e3044494e26cb7)
(ke 5 7 0x23e27d1b1672e64f5390b3a7246d674e48747c2d42ad1b44c5199e1395ccc5))))))
(br 103
(br 114
(br 156
(ke 4 6 0x5aace5397d0a71569e855b325044f557)
(br 171
(ke 4 5 0x1c62cd3d0b520cc591eafa7a658cd)
(ke 5 6 0x63575057cb55042d56b4f42f6a38b50e3504559735eccc8974f51b)))
(br 156
(ke 4 7 0x51aca634be8a9a1a5a8f11ee27a234f5)
(br 120
(ke 4 4 0x2e6a09c666a362ce4ed57)
(ke 5 9 0x31259c6698262c16555d3d282658609de1471af282af99a3bc28e71a7a8d8609ee13d32cf5))))
(br 97
(br 119
(ke 4 4 0x2acc930432cd15ac5cd57)
(ke 5 9 0x4dc9c91e2822d62d65aa7a4cc2ce5baae14e47c2549f46caf21a47c4f95f33a2be9ea72728f7))
(ke 5 6 0x4ecfb28e6888732d5f143304e31ee0cd182778cb15f15628646d4738cc9)))))))
(br 103
(br 157
(ke 4 7 0x2d6634cb8f3334608f727abd8b08f50d34f557)
(br 156
(br 181
(br 90
(br 137
(ke 3 2 0x2e64f4704f5)
(br 143
(ke 3 3 0xed31a5b567)
(ke 5 7 0xf527a63d3d13d2cc55cb69a233e624f559c714c38cf99627a558d365c56463d3d18d59d73)))
(br 158
(ke 3 2 0x3d472a1a394d3)
(br 105
(ke 4 7 0x635132eab998b15965c6356710d1ca354b3)
(ke 5 8 0x7b8f5112cb99618a34465cf53bc1a23d4a362c38472a265583449aada0d1122b69aa394be8224cb3b4f1))))
(br 169
(ke 4 4 0x18d0ed5d42d4a33b56759c519791595ed0d)
(br 175
(ke 5 8 0xb9af69e8fbab20f76bccb1ae08f4f47a8b29c635d8b0b547c67c3d57b0f562d67)
(br 179
(ke 5 7 0x5cd8f0a0aea62465a7a43463d8d5cd9b3160ed0659da7a95966d7b)
(ke 5 5 0x13d6cce3226332b9b364f4f544cab27a5a97332d8f1730b55ecc78d999b64557)))))
(br 154
(br 171
(ke 4 5 0xb596532c234c157c719732d53d0b51aa32d21)
(br 106
(ke 4 5 0xab65c5ad73234b698d2e6898e3)
(ke 5 8 0x2e62e60d31de9e855b2e60ad62a62259727a5a855b325b59727ab5879ae657ccb)))
(br 160
(br 106
(br 204
(ke 3 4 0x11d474a31223b4234cd)
(br 114
(ke 2 1 0xed1e4cd)
(ke 5 8 0xb30b32245c8b5a2638c658711c62ccb52345a8b32d5bd08999ad29752244c8b38f737a334ba9a52e571)))
(br 141
(br 102
(br 114
(ke 2 1 0x36885)
(ke 5 7 0xe32f6548b906d2848138ca93b4718da1c663b2e40b361c6d69712d5750a39c62cc5acd75843cc85))
(ke 5 8 0x5a8d7395470b55ad3d1723244f51d13d05aa26388898af9c62d65ed730b196a5c458cb89992a4895d4ed))
(br 121
(ke 5 9 0x1921722a4ed0b69ea1465cc7ab365ac32d8959ced05ec659dacd9472d69e96a041b162ea5856b35ccd)
(br 101
(br 114
(ke 5 7 0x10e768ba8970912acba9025acb08c796b1da388992d53d)
(ke 5 8 0x40864a3a5acf10e09712d44cafa3e8b93d43122ea389712d4ed))
(br 176
(ke 5 6 0x11d0fa559ea1566685a8e35ec3845f5715ac2d62d6be8fa15666816ccd234e5)
(ke 4 5 0x16b4f45accd13d31eb39bb0e533257d8b))))))
(br 163
(br 141
(ke 5 8 0x1135bcb523e1ca6bac23443945d4b51ae9e86697565c2d4ba8d7abe7197b)
(br 181
(ke 5 8 0x20deb47c59820d9735c34c8fb8e19b71d1306998216ac48d568c71d73)
(ke 5 9 0xe3226599ad1c644cb71612e62ea719aa5588faf60ef19b47c3129eae6bdaae1de68cf3)))
(br 90
(br 181
(ke 5 7 0x322654c498b2e61ae31266ccb2e6ab8c58d8aceb2844dc11ca59cd3)
(br 175
(ke 5 6 0x8f44cb3af60d29c6b0982ac9b32ae2aebe8abb125d4cb)
(ke 5 6 0x59c55cb3b165cc46c5f557076b12b3879ab2cd9732ea659612ae6258f)))
(br 114
(ke 5 7 0x17b2ae0a92ac5497d66cc7aae65848a3604795227c5bb6234d6b)
(br 102
(ke 4 5 0x1570d33cc8d8b5aae1da369a62acc1)
(ke 5 5 0x3048db3618278832cf51633b4ab0850d33050d2343045c8a93b56b)))))))))
(br 96
(br 118
(br 158
(br 101
(ke 4 4 0xc79894d4ab1a64fad610e27d5f)
(ke 5 8 0xb7156af98ec48da434664c4aae1229c97534c13e508ba95f38cb509f1375eccd))
(br 113
(br 175
(ke 5 7 0x13939c498245392ce4388d857af655d1313621d332f610e9c8cb5d45eccd)
(ke 5 5 0x21d472b2a39de2b221caf0ba97b51cb71715d4aba262ea1dea1ab20ab21c54ca34e4e7))
(br 185
(ke 5 8 0x1427388995e0e72bd430c71a68f8a70d33bc2ae5ec77a8e4cccd09a9e657c3bc5b55f30ccb)
(br 203
(ke 5 8 0xcb5aca384cc9f0ef5ec4cccb334a19564ecb5855af61355accb5645ad6704b99613332cab27639ca3)
(ke 5 9 0x21d7517567c32c61a2628c29ccd4dc334b715eb794322647cb39a60acaa64d98e2ce4cc9a99639dbb)))))
(br 106
(br 113
(br 175
(br 87
(ke 4 5 0x15951c9a8acb1e26643937)
(ke 5 8 0x1923ec8d96e0be2dcb512e09e5a9372dc438d726c0ee7b95916d21c669562b2334438899592ac8f))
(br 163
(ke 5 4 0x1752fe558558bf9cebd90d2acc7956bd8ac9752d4af)
(ke 5 7 0x5ed4326654c2ac9c92631e24263d532dc58ca9a6a2864dcaf)))
(br 123
(br 107
(ke 4 5 0x27cfb24c6498f09d1464cd6b1a317326d47)
(br 104
(ke 4 5 0x2dcc316a4d89d08f28c434af)
(br 92
(ke 4 7 0x558fb1364ec63c930ab1365b8698fb5ac5cd47)
(ke 5 10 0x2dc5189c956af8af93e23e3ecb715f4ec47c2dc9f63c2dcaf0ab1a6a393614726c8f))))
(br 121
(ke 5 6 0x17331ca393935cb395e1ae9b8ac8b595935c2de669594dc9f)
(br 115
(br 186
(ke 5 6 0x9999914655a8e6899f66573565335b42b2a1a422665fd4718963d431535b57b04b98950d71)
(br 182
(ke 3 3 0x4cd7350c89935)
(ke 5 6 0x32e6bcb358451cd115f5cc5cc5ccbfab213a5bc5849f4859d19950d212c2242b98a19595c51d)))
(br 102
(ke 3 3 0xb32246d17135c34c95)
(ke 5 7 0x4d8d6ae65c435c664cea3a99943266b9abe54d6d564186998b70b6b5a9cace1475ed75))))))
(br 115
(br 78
(ke 4 6 0xb8aae4ec5ecb8a864857d2e2625611435651d)
(br 74
(ke 4 5 0xc5a8ebd8fb3ed7b564c4aea3da864ed1d)
(ke 5 7 0x226b68ab9c62f614663d715657f31e13eb7a42a1aea624aca86b895715f1a2b0a664ed1d)))
(br 121
(br 119
(ke 4 6 0x8d0a391a2b24f9a62cccbb7a136bd965324cd)
(br 87
(ke 3 4 0x35a36a7a3144cccd)
(ke 5 7 0xcb31c4dcb709e8d12d4a713d28e2345b9ae04b8cd4ccd719526c55cd33342de668c55f45bd3d4dc9f)))
(br 97
(br 90
(ke 3 3 0x1473dd1d16b4f4d7)
(br 119
(ke 5 7 0xb584a99255cd326ebdae6b593b324cd14714e254cd10d26cc927433434c66ad69e935)
(ke 4 5 0x9f0af344cd16b272469474342d64f8f1274d7)))
(br 100
(br 113
(ke 3 3 0x2be2361eccd3bd47)
(ke 5 8 0x26d1d2544ec9d89b27cb98f627d473345855326a778b0aa65accd0cd4cc1e2668f751c5a8a38f7474d7))
(ke 5 6 0x8f8ba1d43344e9ae2ae699e22f6156a998f0872bc2f6c796357ce3)))))))
(br 163
(br 141
(ke 5 7 0x16f3943d4c313e728e30d715e7996a1c66386a96f23e38d7b)
(br 121
(ke 5 6 0x156538d717b16b5ccaf073af6478d697b334c91c2314ef)
(br 181
(ke 3 3 0x3545ab0e8f973)
(br 106
(br 157
(ke 3 3 0x5c4b895939d7f)
(br 186
(ke 4 4 0x332bd8dfa4216a5eccd0ab0e75ed0d)
(br 183
(ke 5 6 0x5ec639ea4e96e27cab1ae6ed7f2e613a9091339c31cd3)
(ke 4 5 0x17b5fcbdb3a156868c397b3357108fb2a56573))))
(ke 5 8 0x39c5cc484e75ec23cab2761a21c63daf64ecc9156276708bd8b795647c4f93b2dd43)))))
(br 157
(br 158
(ke 4 5 0x17f1863bc7285b8f3344384d3)
(ke 5 6 0x1aa1aa739aa2dd8726e798579a66684f8bd95e2f61ce29d8d5fd591610f3334ef))
(br 121
(br 155
(ke 3 3 0xef26c689ab)
(br 154
(ke 3 3 0x5a9c25ad21173564d5)
(ke 5 7 0x1611eab58af16f59c31e6aa7209d344709892842ad6b31e10a7899a59cd123d8f15e27c3456b2d53d)))
(br 181
(br 97
(ke 5 7 0x3ec2dd3d3ed6f1411393ed1f07da7a778394778d527cab04399647d73)
(br 106
(ke 4 7 0x6b5bcb093e1ea478af0fb47c47d73)
(ke 5 8 0xd70ef11f2de11e9e9732dc224cb13a2d53d27219a3145aac24f9c215646c19aa096e4d4c9)))
(br 115
(br 106
(ke 4 7 0xb093ebd9635d58f1432bc2b235afe396b7973)
(ke 5 10 0x14317b4e413637e359131464da1a2ad430d14e44e5351432f62b2999574758f))
(ke 0 0 0x0)))))))))

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H2_R1.H2 := by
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
