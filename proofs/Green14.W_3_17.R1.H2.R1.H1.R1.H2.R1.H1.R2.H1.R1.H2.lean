import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H1_R1_H2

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
private theorem cube0_ : ClosedState 279 (0x10401b00080000000000000000000000000000, 0x3086e002400400000000000000000000000000000) :=
(br 157
(br 170
(br 106
(ke 5 5 0x649670af1125b81fcae96e5fac64eace13abf89b09b5ecdb)
(br 90
(ke 5 7 0x3065b9822dd673445ecc92546242a57d1821825ba7a31215759cb49c219e304688c95eca30a92be2dcbf)
(br 78
(br 112
(ke 4 5 0xab89508155cae9462be312a392a618c9)
(ke 5 9 0x6d9525ec5bac2254b3991191624bd8c19462fe6d9a22b628c1deb395d2fc65cafac65ecc9))
(br 112
(ke 3 3 0x7130ca310a2a4c9)
(br 104
(ke 4 7 0xbdaae548bd9462bc1fcb7060af6ae945)
(ke 5 7 0x214ae97628c324af9c65a46255d2dcc10bf875304db1572f636ca9))))))
(br 158
(br 94
(ke 3 3 0xa3ad257c59557)
(br 92
(ke 2 1 0xb75f4a9)
(br 90
(ke 4 7 0x17d28e6b561147254508b495a1662d256ace618c1)
(ke 5 7 0xad9852d228a0e2584a392a5a5695ecc885bb0aa295a618c28af969254c1))))
(br 176
(ke 5 8 0x598ae9aac48b5095614bdad22d23aaab8bdaca2bac2afa17d55d5f)
(br 179
(br 162
(ke 5 6 0x2d25686b146569863222d4d116a5aaf665cb70b557cd532e5ec28d912b45a84e8b53857d)
(br 171
(ke 3 5 0x1c2be8c9594b48d5)
(ke 5 9 0x16e16a1764a99230a2dc70b0a5f55b0e151c5a8ad989655692c618532ab482d2c29653255f0ad5f55d)))
(ke 5 8 0xb485a583614a2965384a30b499257c57d7d2fc2a4db)))))
(br 159
(br 173
(br 175
(br 172
(ke 4 4 0x2f59f354bb0d52fc614c1)
(ke 5 8 0x5d8509822d45a9a22d26a9830d70d73053d63c3066ba8e050ad2354bf0bf594c91a733a51d67))
(br 119
(ke 4 5 0xc58bf15e12ac89a212a594c9)
(br 182
(br 200
(ke 4 4 0x5e5852b43458933a5ab4eb38c0af264cd5)
(ke 5 6 0x61cc28ac936c39aa17e61436cac9aab4848aca19360cb39a518361cb5))
(ke 5 7 0x36c5a4d5167183614ad324d2ad25949e96a34a4f4b297a708a9))))
(br 182
(br 185
(ke 5 7 0x595830b52ec1562ed2f62c5b9aac59572d4c19652fc18b2fcceabec885e84e9aa594db)
(br 177
(ke 4 5 0x1d66a9672ec2fd5f3558b0d536c62591)
(br 197
(br 90
(ke 4 7 0xc492f354c485f9697149eabe312c1967)
(ke 5 7 0x5a45a45cabe29aca8ac936304564bb5a467d9112f0bb2fd5f15f55cd5))
(ke 5 7 0xc2871ad24d9aa1aaaf864aca1aa0bb3555f2cec887155f2ca59cb5))))
(br 179
(br 109
(ke 2 1 0xb4991)
(br 93
(ke 5 6 0x7f2d2c29de3125b8cdb3e16ac599217a30464ab26cd5f)
(ke 5 8 0x2f4c88afb662d4cd86a8c49822f56962c2aed987095f1696245a4c29656cd9b5cc8b)))
(ke 5 6 0x2a4b19820d28b53055f62c57cb53858b30ab486daca58cbd))))
(br 151
(br 158
(br 112
(ke 5 7 0x17b1631023165ed5f12a2d56f2c65b815abd8b55a54730c17b5d54714758cbd)
(ke 5 7 0x42ab25e82f65ea8e5a84d850ac6b29364484d942b48c11522e4db))
(br 162
(br 106
(ke 4 4 0x5a95e2cc5a9c217e6cd5f)
(ke 5 9 0x16f19e2fa09d62d9118b2d4d10a312a3595a6195e2ea5a8b717d14632257828d752d4d15ec5d8db))
(br 166
(br 179
(ke 5 6 0x62d7b28464aeab98c95ec36d8b176c38c48324bb30ebdac658cbd3161766a8950d565569)
(br 182
(br 180
(ke 3 3 0xad1c2112224bb354bd)
(ke 5 7 0xb78d092162c3246ab0216f62d751d50d51f43ac8f166b18ba89d29c13a6a9a22b4354b35cd7b))
(ke 5 6 0xe10e12342f6b185d92ab2ae65d9852f63555f32435569)))
(br 182
(br 180
(ke 5 8 0x2e6dd82d460ac6cd864b0615a6545797a3245a9675d460af61162ac15e4d8bc95613659af636cd5)
(ke 5 8 0x3544d8db0b33ad632e60b5355810b3b36ba8645632ea5f57b))
(ke 5 7 0xb18db030d990f657aea1666aad2bd86a8b9aea2e66256f19b5a45d4c497d58d61)))))
(br 163
(br 173
(br 174
(ke 4 6 0x5e8a35545549560c654c4ace5d42b57d)
(br 179
(ke 5 7 0xaaaf6322af97d514c08578a95d42542d4c90953042b4555c112a5784a9aa0c92f258d752f569)
(br 209
(ke 4 6 0x19f58cc097b1924a89e96a304694bd0db35569)
(br 189
(br 87
(ke 5 8 0x14619e30ce114d2b2698ac9aa0952b4b530c6082d4a332467d8307b35569)
(br 81
(ke 5 10 0x9d2544797f08f67cc30c892a2b45d4b53445c8c11691365d4c90b4aea694bd)
(ke 5 7 0xd319f30cac857c359866991e4a89f0c19a630c9b0c793623cdb)))
(br 177
(ke 3 3 0x19f16a33dc1)
(br 192
(ke 3 3 0x6a97a25569)
(br 180
(ke 5 9 0x16a654951aa624d719e2b4648b90b535412aaf8d3305c106d9aa254bd)
(ke 4 6 0x2be4f555306ab9ab0b569451593))))))))
(br 189
(br 170
(br 106
(ke 5 7 0x182274b70e32d42ac4a86b2bc384254af16e598ac912274ac9662dc5a9360b7304db)
(br 74
(br 104
(ke 5 7 0x11e1ecb529c5dca696e11e558468b73041dc3594d2ea61828b323899d3123046c4ca989534af)
(br 112
(ke 5 9 0x26c4786494e2ac5483895e0e2324b30a6a7a59cba96e175324b5169306534d3)
(ke 5 8 0xdb0d66089b1690fe7586094d274c909b18230c579a60b7534609520be1cc7b1d626cc918634cb5)))
(br 90
(ke 5 8 0xd89a2136345750a94f42e88111a6881fd753244d8c328c34c11a358d34844842dcd128cc1)
(ke 5 9 0xbc84db623046d8c30ea31ebea4236cb386dbaa11a312b394668820468946324e1))))
(br 185
(ke 4 6 0x3aa5146fd6959c39e2bd675d4ac8db)
(br 188
(ke 5 6 0xcca8ac88b52da0c95d46d8d5244508ad17a1922f4a359d69)
(br 158
(br 90
(ke 5 7 0x1755fc519662ae5a5c11c1624b38d2850aea5e85fcb3ad257cc1)
(ke 5 7 0x16932228a4e834d75305911525d44a8c12b45c83a99d2ce34a674a15a4285915d4bd))
(br 179
(br 186
(ke 5 6 0x12a5b4af15a2f59d28d690b55f466416a4a97a192332709465b591)
(ke 5 5 0xce9912faca986534ce8a697d345450e10e15a45a45796e57cd5))
(ke 4 7 0xdb2f4719b65d4d53822ea5aad20db67591))))))
(br 177
(br 117
(ke 3 3 0x4f4bd15f254254b5)
(ke 5 7 0x1be9e9af26cb6adab79661c24da7a242bc85a8618b33856766c3223225e91e2ce5b56f0d537cdb))
(br 185
(br 109
(ke 3 3 0x648bd16d6447f)
(br 85
(br 180
(ke 3 3 0x608d50e1254254bd)
(ke 5 6 0xaaaaa68b4a605212b21aa384354b55146aaaa384c889095f2d4951c2354af95966575))
(br 117
(ke 5 7 0x24266435ca914261abe1923f8b496d1c25782dd691c2c78ba9210c15656f)
(ke 5 8 0xc128a5196712a484af09516a28a28c12accaea7098615257cb48708d5514ab8ac9212ceb787096d28cd7))))
(br 179
(ke 0 0 0x0)
(br 170
(br 106
(ke 3 3 0x7095e5795726c57cb5)
(br 109
(ke 2 1 0x26c9d)
(br 74
(ke 5 6 0x14627457ceb3245a58f2ae5bce12d42acab95d2de688c1)
(ke 5 5 0x608d13045a85099213a689d631e13a28cb50a33849b))))
(br 158
(ke 4 4 0x5bc5bd5f04dabeab85a8bd136c79995d569)
(br 109
(ke 2 1 0xc496d)
(br 182
(ke 3 5 0x38cbe9913025d4a3)
(ke 5 7 0x6bdd55a42ccce95632ac884dafa2d232a5749b17d5d46b4af96acd8574e109b57ceb))))))))))
(br 158
(br 173
(ke 5 8 0xb789515a4089330c61416ac7952678ab8448c79c22856905a56563cb52f45c855c8d1572a4c1)
(ke 5 8 0x61afabd830c5eaf64d8bd9b60bd15a19e5a8b334c2a4cf17a709161862ea5e8b926c126548bd36d8b))
(ke 5 6 0x70aaa57d8b19d2aabd854828c579a2bd8d12b4cf28c618678af17d30d673855b))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube1_ : ClosedState 279 (0x10001b00080000000000000000000000000000, 0x1086e402400400000000000000000000000000000) :=
(br 106
(br 170
(br 157
(br 174
(br 112
(ke 2 1 0xb32dcaf)
(br 109
(ke 4 5 0x4e9365f85f96e17e16eaf89f3042fcbb)
(ke 5 7 0x26c5985bb0658cb71762cd671922be12260c4e87f2dcbf0c11662f667cbb9572fd35)))
(br 78
(br 198
(ke 5 8 0x57cc38afafe5dcbd85b8bb17eb186d93562416ec4b060c92fc57c6da6a2cd57)
(br 206
(ke 4 5 0x26c59cb316e55d9f3125f8625671675ed33)
(ke 5 7 0x5fca3a8a1b6b19362fd9f30e26d9f31251c6d82dd632fd7b02557b51d33)))
(br 70
(br 198
(ke 5 8 0x5b86d07125c458af2dc950558af96eac9a215e344cc8bf32455d35)
(ke 5 6 0xb71c2b49831350bf3257b0bf967565450a393530557))
(ke 4 6 0x15f1c212a4d85d9b612a254db2b260c972dc55d35))))
(br 153
(br 182
(br 95
(ke 4 6 0x2b23249a82ed676cccd89322c5ccab2342acb7)
(br 137
(ke 4 6 0x56c7193e11638caf09d11a22cb316e09f2ccab)
(br 172
(ke 5 7 0x13e0d72ec9116f15e15e27c8716e60843982558b30c127c5791a1a22ac2bcb317621c9d)
(ke 3 4 0xad95e3458f2ac598bb))))
(br 166
(br 95
(ke 3 3 0xc193531216e60d7b)
(br 91
(ke 4 5 0x18b2f63d97367cc3848ade1562ed83)
(ke 5 7 0x4e9c2ac8ac8ab15926ac587b2bca39835ecb30b33242864f857af65bcbb)))
(br 78
(br 196
(ke 4 4 0x2f62dcb38708bf2545ed83)
(br 189
(ke 4 5 0x15963d8f5cca396633a5f8c195917e59d8d)
(ke 5 9 0xa399f5bc5f95b070b262dd590cdab254d6113508b2fc63cb70b3385730ab16e2ed8309515b38567)))
(br 70
(br 198
(ke 5 6 0xb7953485352fd730cfadeac9670bf2de63c2fcaf5ec1ec5585596e2ed83)
(ke 4 6 0x912f6578b715b2f64f9822b259cbb08b1832dcbf))
(ke 4 8 0xab97b2de5ccb3b1e2ce5bd590b554c38583)))))
(br 163
(br 90
(ke 4 8 0x63ccd8cfab66ac1124d88b5bc245452aeb6921)
(br 89
(br 189
(ke 5 6 0x384bb982908951361211cc4d93a09913a3583d91a1a65744e88d254af)
(ke 5 7 0x4a8899570af66cc1932908c192a2749b04c8c14844e84ea26254ab))
(br 87
(br 77
(ke 4 6 0x169254235210955749113a10a274c9)
(br 173
(ke 2 1 0x6b53495)
(ke 5 9 0x2265a4e30e10832dc950d148420c4a86b0952da10a65559169484910955d54d19d274d15ec2548b)))
(br 91
(ke 5 7 0x2548989d2ac484b79365ccb795d2f64e88915d0951f44849d304db)
(ke 5 8 0x5a4b68c99835741b6b688b08b2349f04593e4e85dda533a574d12ac4a89d5ecc1)))))
(br 161
(br 78
(ke 5 10 0x5789b1769083a9932cc4b8598975642ccac8ab176b985d9b62dc58d89)
(br 166
(ke 5 6 0xaf976176c78bd84b93e648909955ed592ea61cbdab25bd692bc0af5dd690955bc15eb9897484b7)
(br 182
(br 172
(ke 2 1 0x37d77)
(ke 5 8 0x499663045bcab15e15f2de5a8af26c57cc796e09713e6081f49f2ecdb1690c1112cc82acb534575))
(br 70
(ke 5 5 0x5ccb186fad20b51ac55d8944c25cb98ab176b989763521)
(ke 5 8 0x16626c2ad93324c78d118f665751532be1562bc5db1e9086fd695642ec4f9b60ab5cc5d89709736cb7)))))
(br 166
(ke 3 5 0x62cad9732be2aeb7953)
(br 154
(ke 4 8 0x8f1c6c5aae5cc17eababe1c6bd8aea2616e57553)
(ke 5 7 0x5746d84e97e17e89b1e1366d849966ab84d89316e57553)))))))
(br 154
(br 161
(br 175
(br 144
(ke 5 6 0xc089b26c5b8bb634322c697a17613e4da9a17a5e4b9)
(br 171
(ke 4 5 0x2e49b26cb90b936d9108d56436d75)
(br 186
(ke 4 5 0x2a65883c95a3225ca8a09b54c31a5b4872e4b5)
(br 162
(ke 5 8 0x5b4ac9912c436c4d93a16d25cb997609b44cb5021d912c4ad1710b15b4b9)
(ke 4 7 0x27e2a62e53f36cac82ed3f15ac8b1a1624fcb5)))))
(br 200
(br 171
(br 89
(ke 4 4 0x62cbdb165ec8d09b2e437d3b)
(ke 5 9 0x972e44f9c66f97227c47826c718dae09622342c49d08d2a616a6b8b92f437c2741e49b2c4ad))
(br 172
(ke 4 4 0x2a6c694511aa298763c63d7b)
(br 169
(ke 5 6 0x2f2484bd861d8f27c6f86049b5bc38c38d5b18d36d3f)
(ke 5 6 0x2da5958f15b5dd450a2ab61b6c998f56d6d4fc594b686d96e64d6f))))
(br 185
(ke 4 5 0x2de9f89d36c2dcaf0b295e12ab7aea3826fd59)
(br 195
(br 86
(ke 3 2 0x22655c5d4b1)
(ke 5 8 0xadb1ebaa6655c908db04cd59784136b6aae2a6b78d60db55db517515b5b4a98ba8db53589))
(ke 2 2 0x11ec793f)))))
(br 173
(br 206
(br 200
(br 159
(ke 5 8 0xc49732fc2554527435c8d2ec2fc469721ae5e4bd16d09d35c5e96213b2c4ad)
(ke 5 8 0xd31592345884da8e588a39720f21b4ad5b44ea8a06b962a3856a7627557))
(br 175
(ke 5 10 0x30a5b5132b22da5653f30e2ee4f8bd15a2e4244b117e9fb3e5ecb7975)
(br 185
(ke 5 7 0x15e4fcbb08d2b4244bf172a28678af64c4fc4885f93a2b579)
(ke 5 8 0x5d55711eb29792ae9d84d81e4db2442f24db3e9f8cf846ab25d5331335ed87))))
(br 107
(br 166
(ke 4 5 0x33eaf8af1856942bd7313333e55d87)
(br 182
(ke 5 8 0x67cb7b1261c44d5d266226a28a99475d433623cb117e36d57)
(ke 5 8 0x5e8bb0952bc588a996a16a57491078aba2ea594b555c226ae9592346149d)))
(br 197
(br 200
(ke 5 8 0x2f26f4ab97a67d934fcc9b125ec2e4588bf51466d572ea44d6d)
(ke 5 8 0x9b29acfb3e594ac8abaea33ea6b0e1a761c6d975226ae856587226b68b689fb3e5355f))
(br 200
(ke 4 5 0x23cc9a8a28ebc836d9f55c326ea9994fd6d)
(br 71
(ke 4 7 0x64ccfabe62457d935b4b89791131794ed87)
(ke 5 7 0xcf95a192ae8bdabe2da6a4911925ed5d61c1222755d6945b4b5))))))
(br 182
(br 153
(ke 4 6 0x177385731735ec6ad87534ab953)
(br 159
(br 185
(ke 4 4 0x1911561764591a5db165f85c8bf19135cdb)
(ke 5 6 0x1930d764464454cdb153564624c397e19f2c454c5c9b65d8b915a5bcbf57d8b))
(br 163
(ke 5 7 0x2de1b655d911b6cd8cd8b7af2baaa60ab44c6dae61796457b)
(ke 5 7 0x1165886797e13a6d82c456ae657cbf96aa297b0ab5bd53))))
(ke 5 7 0x4d95f574a68d62f4c496f2baa9854d910b9575471330c7a66116b7a9a57c0fe5589d02b47f2ac8b54d73))))
(br 162
(br 185
(br 163
(br 109
(ke 2 2 0x6445b8d3)
(br 173
(ke 4 5 0x2da2bcd711a384bd95e2e59d)
(ke 5 6 0x16d0568f60d6b695e2da97913674bc8b32ac53466d6d0c8ada59858d9b2b48b)))
(br 109
(ke 5 8 0xc896d1562da4897e1dc4a96e16e25eb69765a43c92a16e4e8a689d2c45b4ab172a18d3)
(br 172
(br 70
(ke 5 5 0x5586b9762ae5f92f2ec5f84bcab2dd9d057a8655cb3)
(ke 5 7 0x674c8abed3a86614915ecab8d30af0b72444e9c2a695d))
(br 91
(br 85
(ke 5 10 0xad1a2a18b688d34456a5e57c99a262cc12f50c5daca644950910b35b4bf)
(ke 5 8 0x2ce31ea18b499114d5d49514d485430a192a9797606b8b372c27eb395f6cd8b13f54c8b))
(ke 5 8 0x2fc2ed691a22d56d08b2b6578de4bcaf4bc9996625e4b8ab384af8d309707b1bd43)))))
(br 175
(br 161
(br 75
(ke 5 8 0x6744a9762d2588b918f2d4c8aea0fa0b52dcad5c42e45a8bb0ad16a2e58f0db2dd6d)
(ke 5 6 0x9315a6d8932e42b46996e0ad24c2b49d96e5a859cc8975254bb0db0932d424cad0db2ec6b))
(br 182
(br 163
(ke 3 3 0x55a263226d95b)
(br 109
(ke 4 4 0x2e4971f49f07d2c4bb19115d2dc9d)
(br 173
(ke 4 4 0x1674fd9d2c59f2ce44d8f)
(br 73
(ke 4 5 0x5d913644b3b4e55d1362c26cc58bb4bc59d5d)
(ke 5 6 0x5da7e44d8f17e9f8ab25e2ec2fc2c4b70a99168996763d8b)))))
(br 194
(ke 4 5 0x33e2fc2fd5b0cfab6a68d098f2b45ed5d)
(br 206
(ke 5 8 0xb122ccc8b49b631e5d8d362c2dca3af61761a2488b4b3234d5b)
(ke 5 7 0xbd9752b45fd5d18b2ea5ed4d08d16ac684689514731e634ad64567)))))
(br 180
(br 182
(br 163
(br 109
(ke 2 1 0x4d8d3)
(br 173
(ke 3 4 0x18f0da589132bc66575)
(br 189
(ke 5 5 0x16623dc12bc598da344b10ab4bc1acaf6fc5b86746d2c49b)
(ke 5 7 0xa9b5658c67c588b526d1317564422c57a5e1c62b4598af59d9b))))
(br 199
(ke 5 9 0x69c5fb166759f56c26cdb4fc25d670b544c44c5b9671b6a982ed672ea998b79670b72ce5a8468ad2ed2f)
(ke 5 9 0xbd86896e66c26c4b9a224c5b95a16e558b38b70932b4b10932e55305baa66d8b38b3a8654d77)))
(br 161
(br 166
(ke 4 5 0x25da12b46db165e425c1e462cb72b59d)
(ke 5 6 0xf09916b5672ee49b5a5e45d5912dc62c2dd972eee68ca977674ad))
(br 173
(ke 5 5 0x2f62459d167384ad2ec579471c2ae82b458b3a574d3)
(br 179
(br 105
(ke 4 4 0x56aa636cc584a8b906b2b57b)
(br 203
(ke 3 4 0x5b9472b4ae97b)
(ke 5 9 0x48a9a5793b2f61ec4995e2ccad16a2b207b2bd4704a95e2d4e123416a1222bd7b1765694d17b574b7)))
(ke 2 2 0x574698b7)))))
(br 200
(br 182
(br 70
(br 95
(ke 3 4 0x49aae4fc358ad)
(ke 5 9 0x63c2b57128e62c5991626c63cc5956166578b8976978ad837a5e438598b50b3156688ad16e5c513))
(br 92
(ke 4 5 0x59c2c8ba28e59d4756c51c9b09b36c6d)
(br 78
(ke 5 8 0x2dcd3b1e166a3856b1e3c8d10d21471e4597042d44d8ad1562dd53)
(br 54
(br 90
(ke 5 8 0x5517e498978d611e25e4da8e19e51cad1e451cd10bc936344b1)
(ke 5 7 0x28e678f12b45f825d4751c598ad22ca3b821dca99362f21363c92636cb1))
(ke 4 5 0xc28ba488c28b22b4912d416230a5a8ad17479)))))
(br 70
(ke 5 8 0x18d33a50cbd850c4d2c655cb389350cad5c428e598b512a2b46357b5fc0bb17eac9476755b)
(br 161
(ke 5 8 0x63cb88dade9752b41a43689d6342f64e92a0cc8d115abc93a5d59d)
(ke 5 9 0x30a25431e54c6754734c0f29db2e5682bd3b28e598ad18d2d45b93a70ace15a33a7086754734d5b))))
(ke 5 8 0x2ceba96a898b3a8e1ae588bf18f1264dada11e2cca39a61362ec175a11cb0b52b49308d56543)))))
(br 166
(br 180
(br 161
(br 93
(br 94
(ke 3 4 0x2444497b04892a5b8db)
(br 86
(ke 2 1 0x5b975)
(br 70
(ke 4 4 0xaf92f255591c62dd210979662bd67)
(ke 5 6 0x1922c41b6af92f2dc95242488908df92a37eb98954fc6b5872be7189089559c7d))))
(br 109
(ke 1 0 0xb1)
(br 77
(ke 5 7 0x324af17a2f6a39ab5bc5b57b04a992c599551caf987565bf0af38c28e579870af5bcb7)
(br 85
(ke 5 6 0x24c5b9a215e4a8254b72f42dcad0d31be16d1c62557b2bd47)
(ke 5 9 0x2b5591ed471923595e11a254b30af2dc1acb79a637d7b)))))
(br 179
(br 109
(ke 2 2 0xb74fcbb)
(br 163
(ke 4 6 0xd311e1ecc188f1acaf0af2dd7b)
(ke 5 9 0xe134256ada6258b0b157c8b15f2dc16162d5f3125b4bb0648b72ed7b)))
(br 182
(br 104
(ke 5 8 0x5897331651c8b2bc224565bd0af384ab12f1565b85789786752f16ea3922bd8db)
(br 94
(ke 5 8 0x25e26d8f162c5af62fd3309b4bd590bd8d60af1d445962a3822cb1112ba85f96e0bb224db)
(ke 5 9 0x564162c192f1b656464baa356266cd97b1669789b754b11895d5471bf5642fcdb192d6859)))
(br 188
(ke 4 7 0xd316e97947136bd85ed4757c568bd)
(br 191
(ke 3 3 0x2c25b9c22c2bd95f)
(ke 5 9 0x2bc51d8926c9f97660cb709b34c31271b36b095f18913f1614bcb72bec584bc4bcb75857b))))))
(br 185
(br 109
(ke 5 9 0x13a979471a7116d592f2ed5f09d62416e69c9d5b416e4eaf60d7091254bb156a18d3)
(br 100
(ke 5 7 0x12a2fc688f657846966bd93f57ca1897af62f6999761432de55cb315a6995b)
(br 163
(ke 5 8 0x488af2665d49f9212acad8d28bc8ab0af2cdc70b758d7b)
(br 172
(br 151
(ke 4 6 0x5b4bf08d2dcab0e12da4584cd6d2cc5b4bb)
(ke 5 10 0x6fc63c579662fc790ab2de31ebd91a34a15e469c2999632be2f6ad957))
(br 91
(br 153
(ke 5 7 0x2da2bc255a731e458235e95b58b12f15ebd8bd8f62c25b4bb)
(ke 5 8 0x1fd2f2a62dab7a5e484a99562ce2c4244952425d862cab166bd85d47b17b12a558bd8bb48543))
(ke 5 6 0x15e2cc166bd8f6091266709162426982346b93a1a65ecb30b69162cc790f6bd95b2bda1))))))
(br 175
(br 189
(ke 2 2 0x176b0967)
(br 163
(ke 5 6 0x2862da5e4b3b0617a4d8ab38426c9f1432ce1924d95acd95b)
(br 161
(ke 5 9 0x3aa694b38b12ea5b9591a536c2ea4b8b73258d0b713e9082ea5bb1a324ad)
(br 173
(ke 0 0 0x0)
(br 179
(ke 3 3 0x2ed8b1ab36d3f)
(ke 5 8 0xc916e18154d3f18b4856116161431690afe19b67c5db3e54d3f13f60462d632ea55d6d))))))
(br 195
(br 161
(br 144
(ke 4 4 0x12e6db1213e558ceaf61be2bdb5)
(ke 5 7 0x1125d89b4bc4cc4cd955644fc6556f36c62c625632b26557b0ca8bb4cd75))
(br 173
(ke 2 1 0x1592bce1)
(br 182
(ke 4 7 0x1225bcbb3566553313f59c62d630bb266bd957)
(ke 5 8 0xb196e978bb8bb4cda505ba66c48d32ce2661764cda518326634cc916359d7b))))
(ke 4 7 0x6851351c4cd592ceb689b17b34c4fd43)))))
(br 159
(br 112
(ke 3 3 0x30e5a5590b71692cd67)
(br 182
(br 109
(ke 4 6 0xab12ed29692dc4f8648b72742749b)
(ke 5 9 0x17626c648b362cc1ad23c85a435645abec597302c84896e4db0633ead97e28e046ad25db0657d67))
(ke 5 7 0x62c2fc9515ab48b496ec49730db59c62c17ec58b769d5f)))
(br 163
(br 180
(br 179
(ke 5 8 0x6895e5c86992a2f6648699822da2e4bd0951b65b8bd9660698b31ad7b0af226ad8578df4ecad)
(br 173
(ke 4 5 0x5e49b1822f41a68995a0f2254af)
(ke 5 7 0x1c258425589179276ce8c18b099b44d971931791c2c1afe1bb2b244d5319f2de1b6d5b06b697b)))
(ke 5 7 0x157057a263f8b31a62dabd8b960d6d27c44d9b5b4e101fd9b44d7f2f61c215a2dd7b59d5f))
(br 175
(ke 4 5 0x34e32e8996ebc8ce8615a759d5904daf22ecdb)
(ke 5 8 0x1591592357b1c218959c312b3af65b95b61c2b65ed8769459c6d8bb9672dc36d890af38569))))))))
(br 154
(br 94
(br 185
(br 161
(br 86
(ke 3 3 0x1751562ec5d4a3)
(br 112
(ke 3 2 0x1d62ac5eca3)
(br 109
(ke 4 7 0x27e57cab9422e4594ab94e28dcb15707f5bd97)
(ke 5 8 0xeb1212ec484ab07b0a3484418b335ceb156e58b795f156cb82ecbd8ab17d59))))
(br 173
(br 107
(br 96
(ke 4 5 0x2f9591755b433d970631165797d)
(ke 5 8 0x13f13f26655d891912b29c94d07b33eba825cae89cb22b693a328ac89993f67ca11752da5a8ba9575f45d))
(br 206
(ke 4 7 0x30cbb913644ab9751756a4bba8e2de9993f)
(ke 5 8 0x3221465c89f97e574beb3ecfa9a70513574c88cfb0a14d4cd590d4af267d751775f4a1)))
(br 159
(ke 3 5 0x648bf57d9172c568e1)
(br 153
(ke 4 7 0xbf55c6b85faee63d6d28e2de2fa3256d16d3854d)
(br 175
(ke 4 7 0x16f5bd6f54ca119ebaa2656444d4d22e0db51d57)
(ke 5 6 0x4599ec58bf96f36c156b785199ea98ab95354c7597b0db55d75075a260eb55d9116f16f35cdb5b547))))))
(br 175
(br 161
(br 90
(ke 5 6 0x850952c44ab56ba855a260d996d6ad754841762ac72c9b5d53d)
(br 144
(ke 5 8 0xb932234c5b9815d57929a6d9420a134cab0d30a13222e8b690a18730244a9a4d825d752ec35c9f)
(br 171
(ke 4 4 0x3f9ae4db224baea50aea649366d89f)
(br 117
(ke 5 8 0x62d3d1925653f2721625642053f0c88feb79ae13e26d750c90c936cb9)
(ke 5 6 0xac89f8645bf5bc644916c4db2ed3f27a32eac96f0b92de2ec1fdab5d58d)))))
(br 158
(br 157
(ke 3 3 0x43aca6957b5742757d)
(br 159
(ke 3 2 0x6dadac5b165b4d7)
(ke 5 9 0x19151c5ab36ba8c89535bd13157147147645d319f2aeceaf622ead845cd8ade5758b)))
(br 182
(ke 5 7 0xab99d36c2e4d76ac6d8b962d3f22627e1915bd132ea3225f4649b6a38898b7a4264553)
(br 137
(ke 5 9 0x1755e56f31a5755315b5344ed9d153644574adb166145757f)
(ke 5 8 0xceae233ebc99d644a682d5795953913f56467d750cf9b6bd862d3f29a5d56f)))))
(br 195
(br 161
(br 172
(ke 4 8 0x1c25d8ab1d614e1ace12b6c7870a7e1c277997)
(br 166
(ke 4 4 0x2de32575312b69b14845bcdb)
(ke 5 8 0xbd89f98f3ac9d8db16d08f15e8993d16f5d46dab677992d59572b65ecbb8bcade60553)))
(br 173
(br 157
(ke 5 7 0x1a5136c889b67467c89ababc97f0bf1791924d8aeb16b297d)
(br 137
(ke 3 3 0x16f142aeaa611e5e539)
(br 139
(ke 5 7 0x27eac9b6c89222da9f9365a8ba959186998ba8bf8bf11e6daae65c27ace98b2f25fd7b)
(br 109
(ke 3 4 0x2da594c91420a126d79)
(br 172
(ke 4 5 0x1971c254c519ae3843857914228d3f)
(ke 5 8 0x2fcc8835cb117c568a11ae5fa7e12a15e3bdab0c92e451aea16531e6ba7a3224f553))))))
(br 159
(ke 4 5 0x5c4eb5b59118b5645758b1766ba7a3165b4db)
(br 153
(ke 3 3 0x1772b217eab953)
(br 183
(ke 1 0 0x179)
(br 169
(ke 3 3 0x4f4bc93b33d13)
(ke 5 8 0x17e322b897518b5d4305595ed3d0cf5b5570cf5344f46244eda1050a763c5a92dabd86757b44d5d)))))))
(br 190
(br 163
(br 174
(ke 3 4 0x1773ad5b33e5bd13)
(ke 5 8 0x1a35bcbf979534ba9710cfa66b68b786757b5b433c28c9eb1e5d55b1912ea4ed7f15b36d57))
(br 157
(ke 4 6 0x272678c144d5d0dd95b0bd99e59a7aab97f)
(br 153
(ke 4 5 0xad9c15b4c29795bc4842e56d35d9118b5d557)
(ke 5 8 0xbab164799d33c6db16b686797f31eadaae2aeae8b697716d17756d575bd17))))
(br 200
(br 173
(br 182
(br 86
(ke 5 5 0x5797550c0923599208523421d7523c10a4fdd516f5d579)
(br 201
(ke 3 3 0x1535bcab93f)
(br 212
(ke 3 3 0x2ae63d7b0ef5d543)
(br 156
(ke 5 8 0x6b91a33cd58b93362f8478d722c2d4678b95e422d97)
(br 206
(ke 4 6 0x39636c5f35c8b55c665332f65bc32575)
(ke 5 6 0xba97517eab8ba8dd91224b7e27e31623d572ea45862d570c95d485))))))
(br 188
(ke 5 12 0x19f4e42845aa7e5bc0bacf9392f65bc9993a1777546d2841729f90ace84295a2de67d75)
(br 178
(ke 3 4 0x6c49f8d2b3a64c50d75)
(br 172
(ke 3 4 0x5dd3327e33ab797b)
(br 158
(ke 3 2 0x35250c6958b)
(br 194
(ke 2 1 0x4e4d7)
(br 186
(ke 5 6 0x2a6458a115334af28a1843942ce84286fd5728ece99217222eab8bfaa62dea18649a551dcd)
(ke 5 9 0x3123245f88f1bf2e4851122b42b4998c9a7e5edd513f6959d))))))))
(br 171
(br 158
(br 157
(ke 0 0 0x0)
(br 189
(ke 4 5 0xd0aea28ed9850b1215ab6959)
(ke 5 7 0x509521865aa2e136ba9ae1426d8b79d662d530d71d65b4b798b0a136d43)))
(br 152
(ke 4 6 0x5f32eb68850855c4172a1aea2ea5b4ad)
(br 191
(ke 0 0 0x0)
(br 186
(ke 4 5 0xeb2e46da861a950c50aa614222d8b)
(br 178
(ke 3 4 0x214c4a864ec50d8b)
(ke 5 10 0x33a2866259b1b65ede50c491626633c5f62c70899b2e1622fc4595ab6817ccba862b571))))))
(br 169
(br 183
(ke 5 7 0x64d3322d6d0a95e58918d2b4595b10d8a86266b6877d6d5e575)
(ke 5 8 0x2ea5d5393025ec99b1e2da286baaee2eabf8635650ad5b53f))
(ke 4 7 0x2dd8f5bc2e4acaeea193b0acade9f947))))
(ke 4 5 0x1312eaac8a315734d4306992a2fd5b0bdade55d3d))))))
(br 86
(br 112
(br 100
(br 186
(ke 5 5 0x9556c9b2b612a35a862a656d1314d2ba286ad8c594355ca3)
(ke 4 6 0x1365f54d5bc29ab7ab616d16d56d912ba51895))
(br 105
(ke 5 7 0x5d4a11795f5472c42be5885bcb1645435f4a3abe55d4316f54c5bd5b2ba9e8af95d15d56d13)
(br 97
(br 158
(ke 5 6 0x2a651c62ca323d57302ab95f051aaeba94228e54c55d5b2d461d5d)
(br 137
(ke 4 4 0x2dab7aa62fa146b9a9a2e65f55d)
(ke 5 8 0xc896216a518bc8508c39460b1674c5afa2f25aaea0d228451d7b26651afa0a1675756455b)))
(br 157
(ke 4 4 0x2f25f4ab851aba2d451afa5753d)
(ke 5 11 0x16d16221d9130e53456d6f17d574146adae60ab284c8aa62b644d5f0be99156d57)))))
(br 100
(br 200
(br 175
(ke 3 3 0x5fa7e286ab985)
(br 171
(ke 5 7 0x38dd5674c6962368d64c4c58bd8f618b4c49b5b45b4438a350d5b15b30c1ad8b0a12861469889526d75)
(ke 5 7 0x2de2ee5bd435b42dea1aeaad84f8bf16d5b4caaf2518b504d9462d4c6aa69f8b68cc96d56d47)))
(br 90
(ke 3 4 0x50cb6aae57c5d55b)
(br 189
(ke 4 5 0x5f96d51c99aea29a54d13051aea5cd43)
(ke 5 8 0x17e4ec4cd7509b14357c9d858ada5c53f04daeaab8baaba2264cd7d56c9f))))
(br 190
(ke 5 6 0x5ed5f0bc95b4eca3aba15b3169e84fab62d53d4ec2eead98b5d557)
(br 175
(ke 4 6 0x2ae438b115b2fc28446a262da9e85f93d13d234b5)
(br 90
(ke 3 3 0x1732b6226ba8875cd53)
(br 185
(ke 4 7 0x44ccf2ea50aa650ca3845aae1b95d55b)
(ke 5 7 0xa9889ada2a656c2fc89aba4f4a10852ba9d95b2de9e889aa617b2da9eaae5c48d)))))))
(br 96
(br 158
(br 171
(br 157
(ke 4 6 0x6c57d37a604ccaca2fa6855f)
(ke 5 7 0x1870eb554d8aaa5b45b4aab12ad875abe2de57c8b07508b234cd97b15b51d7d))
(ke 5 8 0x16f5ed43276aa8b7abed8b0ec096d2ca30eba8b7abea985096d3125f469ab630e5b4332b698557d3f))
(br 78
(ke 5 5 0x226a98c955444c5fabe51a665f9212aaab8b7a2617e458c95b55b)
(br 182
(br 95
(ke 3 4 0x5bd5527e57c4cd57)
(br 137
(ke 4 5 0x56ca38af13eaaa862dea995f)
(br 144
(ke 3 4 0x2aeaa855a8657c57d53)
(ke 5 8 0x2862b6a381d4a355caf8ad88d0fa27e5183b9563e9c61ae44851c7d23c116ab94329cb1))))
(br 190
(ke 5 8 0x67c5fb624cd4744c509335bc9daaa57c4855718f2de55d5b)
(ke 4 7 0x16f5e51354c9f8baaae226af89c96f1332fd55)))))
(br 158
(br 196
(ke 0 0 0x0)
(br 66
(ke 3 4 0xc89952daab975)
(br 112
(br 171
(ke 5 8 0x56d7d0c359451c7128431a509a60a162ccf0c32cc6b835d9150d75)
(ke 4 4 0xa98ad99ead986a998f54d475d56f))
(ke 5 8 0x63cb79470cfa8eddaaead843aa66baea04fabe554b297555ccf))))
(br 100
(br 78
(ke 0 0 0x0)
(br 70
(ke 2 1 0x5f471)
(br 62
(ke 5 7 0x9b55d6d0a3ade54d131430d4a86a99b955cb9836abeb686e56d12a26d5b5d426c5884da2648485)
(ke 5 7 0x2ae27e44d6d14329c598b955c35d5312aba89f9470872e485))))
(br 78
(ke 5 8 0xa294708f554a995715f4e43129989cabe2aa312b6aae116a98c898f2be2c5390b16256d56cd7)
(br 112
(br 62
(ke 5 7 0xbf94717354cad95711335c56c5f4d75d42b66b89c8cf44c1461ae67ab655c33d535d56d)
(br 182
(br 54
(ke 5 7 0xbc85897556c8708726c898e22b6ba89b28cd71531461364e51323c5d4b3)
(ke 5 5 0x89a7226c698af9571134e4cf0a994e14e2a64d9a61624389715b28c7135d75))
(ke 1 0 0x15b)))
(br 95
(ke 3 4 0x1570ba51a664fd6d)
(br 97
(ke 2 1 0x234b1)
(ke 5 10 0x2345f4b1028d5b35d7514708f2c4438c78c7aea2862c48713956c56d75336a39532864cca335d6d))))))))))
(br 158
(br 94
(br 178
(br 90
(br 199
(ke 5 10 0x2cc1322249b50c31269ab62dd132a616e9f83d8bb136a19ae1531024699e2ae0b23786b9022dce1)
(br 190
(ke 4 6 0x13b2b6538b10b3384608ad97b2642cc5f89b4ed57)
(ke 5 5 0xa754c35d5f55c8154c33d3b0b71c29f85b8e150db3)))
(br 120
(ke 4 6 0x59a7614e2cd7b17b16626d8f2d257d4309b54cd3)
(br 50
(br 190
(ke 4 5 0x26cd3182ab8b3860abe978305bb0c158d3b)
(br 175
(ke 5 8 0x8b0d29a61ae5d9021ae2c6a18cc98962dbf1a62ec62c8b182d29671634ecdb)
(ke 5 7 0x163163564565a508514634cdb09fb4ac78a19a6478a3286698a18be132459b62ae35ca1ab24ed91)))
(br 70
(br 91
(ke 3 3 0xbb2a6304d7)
(br 64
(ke 4 6 0x1136956125c5d8619462a8699b30d363c85)
(br 55
(ke 5 8 0x30415469afa4c97d154b4b1e17d154b4982ea8ad93f276d285a55957434c85)
(ke 5 9 0x1822143aaab8d2af65749f95b2d21382a85c8aaab9632b6be98f1822144b))))
(br 200
(ke 3 3 0xa72148516e5c889)
(br 190
(ke 4 6 0x369362e4708a31ae3a8c1)
(br 91
(ke 4 4 0x429632152f17550c58d3b)
(ke 5 8 0x27e57c6988515f4bc1d54318f38465c62cad97b286df8428da9992c5d515458d3b))))))))
(br 186
(br 163
(br 180
(br 90
(ke 5 6 0xc1b32156c79671432ce18659af63765b55b0eb0b131e4d95b07f5ed63)
(br 66
(ke 4 5 0xb18ab2b6578c797b26cd30b3af656ccf)
(br 74
(ke 5 7 0x12e28c17b34c492bc36cc11e258d4308f34c3f89f2f6384a1)
(ke 5 6 0x2c66dcb3ba627c2bc59d9f366bd84d869af66dc5695e2cc508a359ce1))))
(br 175
(br 179
(ke 2 1 0xad97b)
(br 189
(ke 3 2 0xce8b528591)
(br 204
(ke 5 7 0xc898f14348435ccd96a38e23c8f2d49b6bc36d4358cc195b)
(ke 5 7 0x2acab8cdb3e60db958c650d76849b2d463d432d4c89a5372624a14842855d))))
(br 120
(ke 4 4 0x17b2855b1a619e5ed9108111e34cc3)
(br 90
(ke 5 12 0xa1b362de5fcc7aa65f4c182e8951624d8b31860a126c7b64475ac659c2c650d915ec2846b9a52fa58d5b)
(br 190
(ke 4 6 0x16f695832c6b0b06ab96363cb38ccab635267d7b)
(ke 5 9 0xa150c5b48b63c285212dea995b19f5ec31e54834c8908f2a48b18f2842849558c14358cdb26234c85))))))
(br 151
(br 109
(ke 5 6 0x2a658c59d5f051936a18ca2c650c58d5f5a45ecb48b799157d4358c58d5316318b5a43ad6f534a1)
(ke 4 7 0x2f6d996357ca990263c57d7d))
(br 190
(ke 5 7 0x5a98b13e89854b2218f45ce11130cf62cb1af61c21362cc56c8f34c26ca92d557)
(br 139
(br 109
(ke 4 5 0x2255728456da51610a157cadb222b650d69)
(ke 5 7 0xb384daa656cb4aae6844846515f242afb425a8adb4a28656d6920461c26c33d8b55c50d5f2d259d8f))
(br 161
(br 109
(ke 5 7 0x23c59d5f35258d5f15f5bcbd9421522eca157c4285095f2a6b7b2232e62569)
(br 107
(ke 5 7 0xcbb3259d5f2de2bed982dd5f54c1ec37eb78bb26d8f)
(ke 5 8 0x1a104ab4258d5f16a26d6d176176b18b1af61bf6458b63cd3)))
(br 173
(ke 2 2 0x644d095f)
(ke 5 6 0x5ec6db1e322c48cb97b57c2f6af8db60c64433d8f1915bc6d9ae2d433ca157c6bc6b98b61d53)))))))
(br 194
(br 157
(ke 5 8 0x10aaf8e15a4c88d283aad25097d0d8af657c70ac615f58cb5)
(br 159
(ke 5 6 0x1892da0baaf850b226d8b515907f284625910c15a456c2dd5f2d4d7)
(br 151
(ke 5 8 0x6d8c3a9a5f56f2cec78b72fa1b65f55f1c22d5630db16eb48b484d8b721559)
(ke 5 7 0xb50b56442845a858ada2d4bd9362de70ab68b8bd86d8b754c45cb50db5a55f))))
(br 210
(br 90
(br 163
(br 180
(ke 5 7 0xb30b135ca1b3663cd756c68d3b58406b26cd321408f56cd73040924081acd3304a1)
(ke 5 8 0x15f2de25e4fcb797d58cb18c1191224bda72286ad8855b41a35f426d8f58c9093f18f5bd61))
(br 173
(ke 5 5 0x17b305692da72c40b1eb08285696242d26b93b13b2857d)
(ke 5 6 0xbf2764086b96d0af96e6bb16b0a7e1892dc26cb4abe16eb79aeb084d8d758d43)))
(br 112
(ke 3 3 0x8b12e2d25189d)
(br 105
(ke 5 6 0xad850d8f5ecb18a185b912af9812c65b8a160d6907f5bc65da11245b8a15ed47)
(br 109
(br 50
(ke 4 5 0x27ec3af6182b7a8609b3ad5f16110a5347f)
(ke 5 6 0x1122ed6f2b62ec8508128c608ce98912460ad213a2be3f8a35eca1))
(ke 5 7 0x5a45bade56cc1a7e16eb18c097f0eb2d2c18afab6a38b08b0b025a543)))))
(br 180
(ke 5 8 0x9f98355c9d963040b422dd431673566ed8960c9d9630c109d9832c659902b0833d895ed47)
(br 190
(ke 5 7 0xc336644c5ed8311762c9daae27616d5854714730563)
(ke 5 10 0xc393f604bd851ca1b2e384bd9435859109b286c3ac63364ecc0858591312bdaae302b3858463d5761d6d)))))))
(br 112
(br 105
(br 173
(ke 5 7 0x5845698950d8f23c61b3e58c8b13611e26d8f15ea3985)
(br 163
(ke 5 6 0xa912a4d89b1fc4a8a92a64d91e3464796f59ca9916cd8558b304a8d6578358c323c6245489526d7b)
(br 171
(ke 5 6 0x2fac582b48f63c9b22e54caf83791363d8b22c2be4d81ed1323d7b)
(ke 5 8 0x15f2de34215e5598b2beb785796f5ec5bcbdb0ec7a8618f50d63))))
(br 107
(br 163
(ke 5 7 0xba0d62ea4589522c3591e30c62416ca91892ea4a946ad82e89518f2a463cb196f54c9b)
(br 91
(ke 2 1 0x4a89b)
(br 190
(ke 3 3 0x3125d4b7957)
(br 199
(ke 5 9 0x13f2a6c591609750c50c6f26cc296d2ae694b2b12312408aaa725855b)
(ke 4 5 0xba902316a991626db30a93826155b)))))
(br 91
(ke 4 4 0x1c4ad12aa3abec187b1634eca1)
(br 163
(br 103
(br 189
(ke 5 7 0x38cab9c6e08a723c5085688f2cc234aa9951575f4a3)
(ke 5 6 0x23d63624ab8479522ae50ab62be5bca99561672a53b))
(ke 5 7 0x23cb497f2be5bc23c5a4be942362625555ec23d5305095b13d7d2d23595a408a918325567))
(br 199
(ke 4 7 0xc59572b55b2de15b62d672c657c2ad53)
(br 103
(br 73
(ke 0 0 0x0)
(br 157
(ke 5 5 0xd0afe53ac65857d0d8b0a2ce61c815a42a456828c812cd57)
(ke 4 5 0x555532be342ab85997b5f45b4ab8d29575f55b)))
(br 73
(ke 3 5 0x15a234ab9b315b5f55f)
(br 86
(ke 4 4 0xe22a435ad22eaaf95f4ec2855b5f481)
(ke 5 7 0x5d55f2ae276204ab95f6842bd5b2ae4e4ba94213b1bc9b0b7ab62b64095723d7d)))))))))
(br 96
(br 91
(ke 4 5 0x4795f16d3b15607d2548b)
(br 105
(ke 5 7 0x3791624d572860c314e2cd7b51c31ea19472ac234498478d630c24c8714722d5b)
(br 161
(ke 5 6 0xa38af9d6a395f15b63c2bc930af2ace318f0af2ad21)
(ke 5 7 0x1162e98f28e38c2ae368e3060d6938d4717d18f242b29471c6aa86baca4aabe2ca484a39995b48d))))
(br 95
(ke 5 8 0xbe861d3b1c42b57d2ea408bd95f174a92da26c57cb7)
(br 107
(br 161
(ke 5 6 0x61c812cab696f0f654cb75bcc096d1122056d4e42ed7563c63d47)
(ke 5 7 0x15f116a98b716d2bead85b9753361755b446ab60baad8eb5d44c952a38d88c198730a15b5b55f4e53f))
(br 103
(br 163
(ke 5 5 0xb496d0feb495f2da468a91630a156c57c174a95ed75)
(ke 5 9 0x5f5574ecb195b2a6bd91a1572725d4a157c1c44c85d15f5d4a9))
(ke 0 0 0x0)))))))
(ke 0 0 0x0))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube2_ : ClosedState 279 (0x10001b01000000000000000000000000000000, 0x1086e002400080000000000000000000000000000) :=
(br 118
(br 103
(br 151
(br 158
(ke 5 5 0x28a514a95ec2a432cbd2dc51454842b0aaf8a395351d7554cb4af62857d1635d4264cb57cb5)
(br 166
(ke 3 3 0xbd2955f0bf2a567)
(br 172
(ke 2 2 0x18a5e985)
(br 162
(ke 5 6 0xb4aa615217e62ac657c3698a0f6548b18a95ecafae618a19616e14a62b5ec28314912a567)
(ke 3 3 0x2d222cc559d47)))))
(br 157
(br 158
(ke 5 8 0xae9814d4c117a2f64d4a904cb22a28a290a0a955c59d7b0d8952b18264a96045f55f08d5a4b5)
(br 170
(br 95
(ke 5 8 0x284c52eca5304628a30afb325a8e20d22ba264d51fc2ba6a96e2ee30ca9)
(ke 5 8 0xd24c952c88c89393142a464464539314790af8b759c870cc98a4d5590b70c1314cd))
(ke 5 9 0x17eaeb2e57d5b06757b0914e4c52be644be95f2a46d4b70d55ec5fc9c8aeaae62a8ab38ad95d14556535)))
(br 163
(br 98
(br 102
(ke 5 10 0x3e8692ba2ce4687902cb321b42e97b554bc835ace336adaba5081a48d5b45b485)
(br 81
(br 179
(ke 2 1 0x70d5b)
(ke 5 7 0xaa8b6aba2eb3642842ab60ba5589a96d5cc5b44895b4e59111b19b5ec2a61d9561162155b0c35cd75))
(ke 5 7 0xb997b0af2ac5c4a559c116b395e2a428a45861952ba85396d2ac79)))
(br 83
(br 85
(ke 2 1 0x5a8cd)
(ke 5 7 0x6185b4a310eba952cd82a4af1865498916e08d66d7b46c6f0bdb3641828ca903d8af186518cd5ed73))
(br 113
(br 84
(ke 4 5 0x2be66d3d10ecd90eab97b16aba811e2fb362aca3)
(ke 5 7 0xb50b515e28460a6a182bda7a312b695d1914d48d0c114a2d4b7))
(br 80
(ke 5 9 0x2d47122c5585d5c53125aaaa33653485191514a91452341524285193d2d4b717b18964430cad9735d535)
(br 85
(ke 3 3 0x8511a6693d)
(br 189
(ke 5 7 0x1aa468a507b2343d95e518be86199a59c6b70c19a19a9e91a2a59b0a308d33573)
(ke 5 7 0x16e4190e1575b4cd2ceb586686f0a30fe11a6243f8decda362ce19a28c21ca966d73)))))))
(br 175
(ke 4 6 0x62c8b514514ab0ab14527ccb0c510e8d93d)
(br 143
(br 152
(ke 4 5 0x28cae9450cd146a998a2a6b3aaa2ba51557)
(br 169
(ke 3 4 0xa32baac98a152ba967)
(br 162
(ke 5 6 0x62ac62a48b3156366c6288d1aab1b1658cc517728c5f9675ec2a417e5495d3155b)
(ke 4 5 0x5b85f957574a35dc5f99b56cc5))))
(br 141
(ke 5 8 0x214872d59b2a42142d5755b5574f42b25d5774e45544e5912b20c528d751852ea2d42a5554f553)
(br 173
(ke 4 4 0xa355ca9574c517ea294d)
(ke 5 9 0x66aee5598b2b2a98398cd0ba946ab8aaab2bd8aa89a97e5656b1892f654d670aba8a4e563))))))))
(br 113
(br 102
(br 70
(ke 4 4 0x1695ec6556d2fa06a57d5d)
(br 161
(ke 4 6 0x2ea438ab23c9f8f6254872be2ad8907f5dc4fd53)
(ke 5 7 0x2664fc214b515b0558fe2954d2ea4faa62a69d93613e2942a69d93f2ad5f)))
(br 100
(br 159
(ke 3 3 0x5990a2ba4a967)
(br 175
(ke 4 6 0x156a193b2a62ae54c950bca8e12a51d5527c5748d)
(br 191
(ke 4 5 0x2aabaadaa3842a9a2ae4cc27d474d45553b)
(ke 5 8 0x6bd6d5e49895b04a96e2a55551c534255554cc2ba44dc55b4a6b1e35e9a97554c9f))))
(br 96
(br 169
(ke 4 5 0x2b22bac39464f46f0ab13d2dd5f)
(br 187
(ke 4 4 0x1bc234af276af8aaa6a2a487)
(br 70
(ke 4 3 0xb527a5756d2babd96d4f535)
(ke 5 5 0x26a43a7a21d5f14a26a57c932ba5556718f15551d132a55f50c9c9355d589))))
(br 93
(ke 4 4 0x2d44cc56abea198e2be4cca9)
(br 101
(br 80
(ke 4 6 0x10e9e93e2ad5f26a0b227cb7)
(ke 5 6 0x2be4fc40aa6aea9a42a26aea7aa289e95b5d49f0afafe57cb727ea996a2aa4f459c4095a27c99))
(ke 5 8 0x9b09a952aa8baa864aa2e2be24d531770f62fe50d532665b8518aa92a4cc9f))))))
(br 106
(br 95
(br 180
(br 68
(ke 5 9 0x133335552662d44aaaa4fca69452dc534adabe1ad4fd6d)
(ke 5 8 0x9d95f0972dc254c52da10a2cc2549d96e12a4d8d23045a8ad))
(br 191
(br 157
(ke 5 7 0x28a4b8951869a9121fc2664d96e0cca665b9162ad55)
(br 159
(ke 3 3 0xa296eb6967)
(br 151
(ke 1 0 0x14d)
(ke 5 8 0x15b4d54555c53409d4d54d5b48b5b4ab0cd27c60cb596e0b767c56d8926c5c44587930d5515551533))))
(br 202
(ke 5 10 0x4ec5ecabaaa0895ac9d92a12ab1aaa5342f69daba15aa296e29a4fd6d0aea76514c5)
(br 213
(br 162
(ke 4 6 0x554b727e57cad08910a5bada26c5b4c5)
(ke 5 10 0x1732da332b38ceae2999752c6aa85b8aaabeae8b682d56d57cc2a7e2ce4fcae96d16d4cd4d))
(br 224
(br 170
(ke 5 10 0x2e6c697b5ac2756d4cc4d56f2b65346346645ed9d5753b16b58c5ad45)
(ke 5 5 0x1b49a95f4fd5d0b9a7eb68ad9354ec16eb381c4ad5b545))
(ke 5 8 0x5c5552f6ac94d17b574a28aa95d17130aa294d57c4cd8917b18d09d665332be55c4ecd488b56d35))))))
(br 101
(br 154
(ke 2 1 0x54d59)
(br 174
(ke 5 8 0xb691f19a59d3f57cad9552ae2262b42dd3f54c4fd4d)
(br 184
(ke 4 5 0xb7aa62ce8f933044a66aa85b8b6ab23353f)
(br 162
(ke 5 10 0x2be26cb51c42dc578f210e5a8ab57c214b712f10a629221132156d038abe5682ad5f26585)
(ke 5 7 0x57d670c796e5658509d19a4faaa2da2b2aaa9a99857c2dd675b53f)))))
(br 99
(br 161
(ke 5 9 0x9515f11f54cb4ab26b4b492a2b46b49b05b92a9a9715d42ea4a8ab11e29426c893342552f)
(br 154
(ke 3 3 0x99aaa5d45bd59)
(ke 5 8 0x1670b7ab2c18b73125b4cd2ceaaa6618a0cd936136afb0a59d2f15704b98a57c9156545)))
(br 97
(br 151
(ke 4 6 0x29448b0aa298a28a4d94d)
(br 86
(ke 4 4 0x87114514bda76b38899125ed6751d5d)
(br 98
(br 72
(ke 5 6 0x2bc1bd7f0d65788f13eac8a28ae96e2d247861d3b2bd13)
(ke 5 6 0x514514790795540af1e55d26ab8ae28987b2ae0af1e56d5148d))
(br 77
(ke 5 8 0x157306b7aaa56d33099afea995f0a9a26a281dc5ec8f55423d5b1555fd3b)
(ke 4 7 0xcb9635b465d5d51c13ab796e28e9a93b)))))
(br 93
(br 77
(ke 4 6 0x564a192f5bcb18bfa7613e61d5b)
(ke 5 7 0x4ecb68bd95a12a23c438ad50c5d4a1a7e4cc9dab20911e42bc9559c2549f1734bcc5))
(br 85
(ke 4 4 0x1595b448ab2a184fcb333424495)
(br 79
(ke 2 2 0x27eb695b)
(br 77
(ke 4 7 0x19ab78af2b654c9982ba57ab29d92f)
(br 75
(ke 1 0 0x16d)
(ke 5 9 0x28e1224a84aa76116978254af2c6478af16b21d432ae2d62da43a7e2b22bab3a765986294308b5b4ad))))))))))
(br 101
(br 154
(br 169
(ke 3 4 0x32217a2d58b4f53f)
(ke 5 8 0x8713e2dd8302ad570fe4f8b54f59b5ac2ae1892d5550c356cbf16d09f2deaa851aeeaca6627a66d5f))
(br 98
(br 151
(ke 5 12 0xad2ea25c4d8a16bc488a72dc4fa8a4fc10abaab2c28bd)
(br 159
(ke 4 4 0x3f99aae8af8af99ab6967)
(br 162
(ke 5 8 0x30c2c853afe4ba261425584893ea98568854cd8505bd5344d5d)
(br 153
(ke 5 8 0x16f645532b6272ac98960cb589f2a613e54c5bb1e13e558558b75bd55)
(ke 5 8 0x15914613e614614519225e8cd5b433415a48a26ae9390a35d553)))))
(br 91
(br 94
(ke 5 8 0x44d674bd4d2b23a8bd96d2142be42a7ac282154d0a14f575)
(br 174
(ke 4 4 0x8d91f13d5542848fa8a35aa295a3353f)
(br 44
(ke 5 9 0x13a2e69793353485614ba9551331131af2be29d2f51428a97aa64fcb514d133554cd)
(ke 5 6 0x514a98aa94d324508b5132aa95915f4fca9ace2d44c88551571))))
(br 77
(br 175
(ke 5 5 0x47caa8aaa7a1554f55311316aa28b5675754f42fe56a8a5e52f)
(br 151
(ke 4 5 0x54d6f13d58c31d7b58cb7a9a1692b545)
(br 97
(ke 5 5 0x5fb06ab8ba8538aaa66bfaa6aa94510e2da998aa8b52fd6f)
(br 169
(ke 5 7 0x15666c7f05a956378554ab336bf84b855adec7866a3e28a2aa9e88990a1e4554a69753349f)
(ke 3 2 0x16d27c2fd89)))))
(br 175
(br 63
(ke 5 6 0xae27a30a9f93e19a16a9eaa659d4d1852b45a85e8b52ea9e8ad1424389f04395a265855152f)
(br 90
(ke 4 4 0x43a7a61985515992ea9ea5e27a4fcab)
(ke 5 7 0x28a43822cad30c5b57927aba89eaaa27e16d514ad6149f0c728a244514852ac25cc9)))
(ke 5 6 0x28a998ac9564fd6b05aa661564fccd3cc3244295627cad1852f51327a59cba8c92d553))))))
(br 102
(br 95
(br 98
(ke 4 7 0x3491e4faaa13eae942312554ba92a2145553b)
(br 91
(ke 4 6 0x624b6a665749e842a9a2aa5753b)
(ke 5 7 0x2d4528ab15b2f699aaa4f49d8bd85ed3d57caca5e4d82149b2ea2d56d)))
(br 99
(br 166
(ke 3 2 0x9f55426ca5)
(br 158
(ke 3 2 0x336baa8657d2f)
(ke 5 9 0x12a2f42ac81112b496d50cae8b78f62ac54ca750c50cc50a9aea4d81432dc69255891894c555)))
(br 97
(br 166
(ke 4 7 0x5b95513e23c97936102aaaf65b426d5f)
(ke 5 8 0xc504d9122845298204d8da2055506d2f2554a13155d6249e82cc284c551c17a3a93609b2be9eaa64bd75))
(br 89
(ke 5 8 0x16f5542e2b7aeab58fe4397b0fe3d8bd91a57a8e11e51d6307f07f50d570852aa9d82da62ad22d53f)
(br 91
(ke 5 7 0x4f899aa62ba0b2a393b5748d31427c8905923c286ba95d04955495)
(br 87
(ke 5 10 0x469826253f57415662a8e4f40ab51cc555456d4d08d2b64fd6d05a5752da554812e225543)
(ke 4 5 0x9f27c9f8ae91a1551fd432842869784093e61c9b)))))))
(br 98
(br 70
(ke 3 5 0x16d215592d2276ae97d)
(br 186
(ke 5 6 0x15f0fe4a9862bca992ea392f12a5a84a90a0956447f15e28d43)
(ke 5 6 0x50cad90a5dc44d535b4be8b792e2545ab6213b1759d5541c55d)))
(br 95
(ke 5 7 0x14d4fd852ea4295512a0c35544aa7616b4fc5b4aa96e4ed35)
(br 77
(ke 4 6 0xa18f627cab89994354caf8af97514d50d2f)
(ke 5 7 0x22612aac90a2dc4a89f9474d49f16d26a50d7508730c4d42da9aab25748d)))))))))
(br 106
(br 170
(br 102
(br 161
(br 184
(ke 4 6 0xb49923049b0c123c26ca511b14a2cc89)
(br 77
(ke 5 8 0x2ca2948b95916e15e9d86cd6f54c6b431ca9b322dd5f15315366455cbc9530cf8b2ccb826258f)
(ke 5 7 0x266b7ad25b92a2d4579ae23e1e651d6f0ab63c1475bc952dcb3)))
(br 153
(br 77
(ke 5 7 0x12a36b2a4a9592d2bd836ada1861a5674675835ec54d6d5c427589)
(ke 4 6 0x171059b065285288527d7118917b1762787b254b7))
(br 166
(ke 1 0 0xab)
(br 163
(ke 4 6 0x16e479995b5712ba3f96616e4a83125ec952ccd3)
(br 77
(ke 5 8 0xbf8b758cab8558b497655c4b0895a4bf0bf2dc1b4c35ec5a45e4b4b1e2be64aba15729589)
(ke 5 8 0x5744788311258c2156907f254bf0c197e33cb487f2ccb7))))))
(br 166
(br 154
(ke 3 3 0x17eabb1218d4cd59)
(ke 5 8 0x564b396616630c9b0b49365f8da2dc30c2445285f93a3f85795950c2145296e688ac84e96e62585))
(br 174
(br 154
(ke 5 7 0x13b2f6c48cf8b8a767b82645ac275836653b04c97760c951225ed3b624bf)
(br 78
(ke 4 6 0xb38930bf63d891672d63f85f922cc96e166a3979)
(br 163
(ke 5 6 0x1564a96d2f6578d30c492a5ec44c912dc6243e86992a5ecb3)
(br 91
(ke 5 7 0x950890c4abe4a84a8c15ecbc969244bf09525c66463d8959d3b)
(ke 5 9 0xc567cab96928a54c26d714ecbc96905d8bd95633c5d6242ad5363c09f2fd3b0a292a62ad62be5ecc9)))))
(br 182
(br 154
(br 171
(ke 3 3 0x3224e89f0b564cf7)
(br 189
(ke 3 4 0x19626d333dc2dcbf)
(br 201
(ke 1 0 0x16f)
(br 198
(ke 3 3 0xaca6613ac4991)
(ke 5 9 0x64467c13abf8852b21895ac6fd8b0b763cf74cc4da6662cb598931e2fcb56640bf96e5f9594cd87)))))
(br 153
(br 91
(ke 4 3 0xac97eca8559a20bf21571)
(br 179
(ke 4 3 0x5d8b3126cc8b30cb25cc5)
(br 201
(ke 4 3 0x4fad63dca9ade7995363d59)
(ke 5 7 0x5ac8b28e196c785589f5c417f2d48b1367b813e6589b116c7ab21561bc649591165acbf))))
(br 161
(ke 5 8 0x3dc57a26c79470ab5bcc7a8aa98f75bcb48d683e9a2bab7e15321c3dc9364c22cc9ab21a25c4b7)
(br 184
(ke 3 5 0x1a55aca390a22545)
(br 163
(ke 5 8 0x2ac3f8af1e6578c3314598d31450b31a6315690b515e2756f22c2cc4e8d685ab32274af59c274b7)
(ke 3 2 0x16a34463dad))))))
(br 78
(br 206
(br 153
(br 172
(ke 3 4 0x6558f5acb396f)
(br 204
(ke 5 7 0x30632e625675fcb98c316e344f72ce2558907f0953145bb3eb587b8b597e2dcb79730c559d8f)
(ke 5 8 0x5ec3dc629ee254cf96eb585b8309eec48caade2f6c1817b5adb131567)))
(ke 5 12 0x3dd4305f96746c4ecb726abd8186318c55ac6257707f13527d7f2fc1265f9669d9932ce50d57))
(br 198
(br 52
(ke 5 7 0x624b74cc4d8da4cc4cc95704565431596142aec48999ee60c1669db2256535)
(ke 5 9 0x2d667d331169a967059136528ab176af87f03097e2cc61a6a9d89d96e16e56543))
(br 177
(ke 4 4 0xb52f663d7b314619222d53b)
(br 161
(ke 2 2 0x664bd933)
(br 183
(ke 4 7 0x12a3149a9594cc3069996e57c0c35ecc52be2dd47)
(ke 5 9 0xbf16eb9a662dcc185bb1e5fd3359ca995f17b51c5cd35))))))
(br 77
(ke 4 5 0x159116c997b2be4a93505d95f3dd3b)
(ke 5 7 0xa52b25a8a515e2ac44c3f966a183445a99e2cd3b2a6ac97f2e65bc2955715960d35)))))))
(br 154
(br 161
(br 172
(ke 5 7 0xaf855c9d17aeb8d716e2ad5f09996eb5857a7646953)
(br 123
(ke 5 8 0x8b35c970d326c6455f3169f88f2de5d8c70af9365b8af)
(br 88
(ke 5 7 0x36936b783f97a2bc6054d07731c1fc26d5f18ea981b5a90772dcc895307d5d4d7)
(ke 4 5 0x54ce68c1254bd0a996ab694d))))
(br 157
(ke 5 5 0x28a61b3a33c55c27427557674bf067dc11570cf245872fd5d)
(br 182
(br 153
(ke 5 7 0xa39872fe54cb599b1166b9ee2b629a116cdafe5f80b75357f2fcc1ae618654d59)
(br 159
(br 95
(ke 3 3 0x316b991616a5b97f)
(ke 5 7 0xaf84f8ba274b996e2e6658274d7644b10cb05b93615d2dccb62c62c5896b1761912d48b35cf7))
(br 169
(ke 3 3 0x5cc589ae0cf2c591)
(ke 5 8 0x911362d44e84faea2cd57062ccf55c55d5f2c42c43dcc88679915d56b30619e5155b0c55ed47))))
(ke 5 8 0xbb98b2e25e85f9710f32be9f94767cb299d29a2fd5727ec1835d4d0bf575750798bd67c7342359d4cd59))))
(br 162
(br 185
(br 182
(br 163
(ke 4 4 0x1ae1ae898d4aea5ed711a26b591)
(ke 5 6 0x1c5352352e49751627995ad695d2ac6457163c5d05d2eeb48892e2568344f7234b7))
(br 174
(ke 5 6 0xaf5645fabe55a3e5651f2ce6a4aca3eaf96e2be9f96b)
(br 166
(ke 5 9 0x35a35aa18b71c10c6abed885296e5ecd691a655591435e4d117b05f94a5645b8d715aafb0a28651cd3)
(br 198
(ke 5 8 0xc79532e25296b0568bb0712fca557c5acd30710dc8e257c952dc0d16a4c896e16eb88a51715ac8d)
(br 86
(br 194
(ke 4 5 0x14a2dc245ad57c2dc4b8a531447cd3)
(ke 5 7 0xbb96e5ad69071059a8e4a8699a2a9a865b869a8eb4b5a10e4bd7905991251d71))
(ke 5 7 0x9782dca516635ea1bd216e6992a31e2cc68b5ab2830cd116e0da628ab96625559))))))
(br 175
(br 182
(br 163
(ke 3 2 0x55afeb595b)
(br 181
(ke 5 6 0x13f3dc5c5c9162344b891a5fd131711263925c4dc95ab3975)
(br 73
(br 173
(ke 1 0 0x1a3)
(br 197
(ke 4 7 0xd59a245b4229a69d8f0568c2d18d38f75745a5b3)
(ke 5 7 0x2ac56a8611a4d86b8c344caeb363461ee4fcd12e2575ab)))
(br 91
(ke 5 7 0xbb2b58b0bb2342b4ab3442b5850b108d25c64d9f18611256ae215a44d5d)
(br 55
(br 208
(ke 4 4 0x9f3143e956b895d091344ad0cb16a30d67)
(ke 5 9 0x17517e35cad2fc67b222acb891615b286c88f7226d484bace22659d5d))
(ke 4 6 0xc897122c5c59308b6b46855d0970cb21d67))))))
(br 173
(ke 4 4 0xad684ac97514d24491344614d32b59d)
(br 194
(ke 5 8 0x17b16e2ec589eeed996c699366c66d6711f2643c8916857b15315359cb4b1627eb595a0ad59d5d)
(br 174
(ke 4 7 0xbfaced69a531a62c47d9d0b5a7647da9)
(br 166
(ke 5 6 0x1ad66cbdb3ab49751c11a2c687058d15a16934434dc162d43)
(br 206
(ke 5 7 0x2ce1a6a19592ce5d8b38c592e5b8529864684a9671a25d4ad)
(ke 5 7 0x1a2644b8859cf570450da91535d450d911a66456731eb48b39c51227c57f6b4ad)))))))
(br 205
(br 182
(br 163
(ke 5 7 0x7b916d69755a55d1a22ced68698d72c4bab5216a59cd1234568c51a6d08568d091a2c656cabb826b591)
(br 181
(ke 4 7 0x342c28899671b4ad70467d7113330c44d5d)
(br 73
(ke 4 5 0x2ee59cad9531774cc17cc996719f33d1f)
(br 55
(ke 5 9 0x1621ee4d8d31b4345ad19161455d712b42c44392e57425c6184895a2aeb88345df3c2b398519d575a1)
(ke 5 6 0x1572ceb88478b893658821cb88da568459676b454d5d)))))
(br 161
(br 86
(ke 5 7 0x3d8ab1366381c4d12d65d836847b1e6986895e2d264495)
(ke 4 5 0x5e48d5c4ba92e0975e54d17914a68a9a2359f))
(br 105
(ke 5 6 0x54cb38952b415ab3abaa3856ab61172b42ac58aa651d1f)
(br 98
(ke 5 10 0x5745697b17e2f6378ce95d25d670a995a8fb5e15a2f215ab3aba4885685ed6757557)
(ke 4 4 0x5694d5e4575850cf16630d67)))))
(br 200
(br 182
(br 163
(ke 3 2 0xadaea59d7b)
(br 199
(br 86
(ke 4 6 0x589e6e08a19575c4a983cb0a122234d1)
(ke 5 6 0x226688b19571ab396a1ae26141365a8b322e54c970931acb11432ac6d))
(ke 5 5 0x1672dc2ac9715a5baa623e54d77056aa66142d5132ce468ad5c5a1)))
(br 86
(br 173
(ke 3 3 0xa399d1a150c6158f)
(ke 5 7 0x1223442357b2f65c53b2f268985244b714734d6703095318f1b5791bd1a637aeaae25a543))
(ke 5 8 0x2eea1869ace28634cabae22ce2de254bb1662ad7750cbdb3a1862bd5b)))
(br 182
(br 194
(ke 2 1 0x6b58f)
(br 214
(ke 4 5 0x17f17b54cb3aa61569f95d63c5ed47)
(ke 5 6 0x19354d5d5755b16754d8f15d5dc2f6aea8e33a5d438af8b1e7041f45688d684d1)))
(br 161
(ke 4 5 0x2eecbaf6d69790ad0ad5dd9d02b4d162d4d)
(ke 5 9 0xae8cb89daf606d2b456a5e4eca3af62ba2ba65b2e488d359c2b2bd85ecad0bf5749114734d5b)))))))
(br 166
(br 161
(br 104
(br 186
(ke 4 6 0x312b685eaf21ee5e4f89a12b56d1122f569)
(br 172
(ke 4 5 0x18b5b5872c615662d6916d5ec5a58d)
(ke 5 8 0x5687b8ea1ee2bc8b0bd8a515a7b96e499224e8b31ae28e578498ad2dc24c5b98eb38bc8558b75a52f)))
(br 94
(ke 5 8 0x2ac2c434cf72b42ce5acad31c1ee5696e15f45c35a489eeb496e0b75a463a5e54c9b08d162264b3)
(br 54
(br 224
(ke 5 9 0x2d25bcb695624c4d8a531c2c4d709315f2acc78b32de2c4d3)
(ke 4 5 0x63936499926395a35c35cb11691655bcb3))
(ke 0 0 0x0))))
(br 179
(br 175
(br 174
(ke 3 4 0x9d16e2b4e0985)
(br 186
(ke 2 2 0x6ccb6985)
(ke 5 10 0x5e9470d117a5b82c4c591636baa334ad13f0d0926c58a3b125959f30a2d246d870c328ebd98d)))
(br 105
(ke 4 3 0xcd8bd9665ecad0b346d69)
(br 196
(ke 4 4 0x1eecd9875b48dad26598b4fcb7)
(br 182
(ke 5 8 0x2dc65b065a43fb365ec2cdc3030d1b5a4b5b5e2365ba8e16e5ad87)
(ke 4 6 0x5d8af1a248848ad21765e9470ad61cb7)))))
(br 173
(ke 4 6 0x30ac79aea384db0eb685b5875ec6995f)
(br 182
(br 194
(ke 5 5 0x2be1ae488559ee5ed9b1366058715a2e66049d2dd33)
(br 163
(br 104
(ke 4 5 0xaf2b25d42b44296e1167b97b)
(ke 5 8 0x3826995a2d25e41b5c12cc2446791a6999a34e458bd96e5984888b2ea2dcad2f41b4d7))
(br 153
(ke 5 7 0x2b25ac468ac93636b0624c26d8f1775641fd6b2f423c2c8d6b0e5b8458d28bf2dc0852dd69564d1)
(br 104
(ke 4 5 0x24cad2d67b9830f72dc57d59)
(br 54
(ke 4 5 0x13e589362b4704ab09b2f45a4b3)
(ke 5 8 0x15f0b355c32c55959126b48b70bc842ad25f85a4bf5642dcbf13632d5f2d65ccf7244bd))))))
(ke 5 7 0x1852dc6b869af22e61732dd2f5ecb29753ca7557933a6155f)))))
(br 174
(br 159
(br 180
(br 182
(ke 5 6 0x9f35c224cb33445c2b58318b57cbf15f1e651d67056b0671455abe38aa9b165ccf7)
(ke 5 7 0x35c5d89f254569672fcc51832dc27632cb70b72ed5f))
(br 171
(ke 4 6 0x4a8bf2ce6285f8f35b432c3dd6b18ab995f)
(br 175
(ke 5 9 0x12632d6709333a1165f89b3dc122e2996b69851d52cebc8658ab5cd9f)
(ke 5 9 0x2dac18b6ace0bf5b55915b2ce24c4ab122cec398a2dc091694b75cc34e5f8b70798b73dd735b59f))))
(br 169
(ke 4 7 0x35c6198a4f8ada7628e5586993b2b45b4b7)
(br 163
(br 175
(ke 5 8 0x6782b48f18a09f5acd75b413ecd93b2f6bc8bda365ac6053b2f6568d719e2d63129d97b2dd67)
(br 180
(ke 5 6 0x15e4a8cd2f20ad704bd88d8d305b92abdb6ab384face3359b0ad156c18b38f719abd85691356d6d)
(br 182
(ke 5 7 0xcf86b891234669863dc11a4f9aeab859af62262266198a17b3142b48f0af2ccd3)
(ke 5 7 0x122628578c30bcb3e4795a69ab619f15e69ace18634d7b))))
(br 175
(ke 5 6 0xce96e16e56ad2624b297e35218a2dd9d30c678498b4b8a1363155919233a15a595672dd79)
(br 91
(ke 4 5 0x244b4841b2a5ecc49225a567)
(ke 5 8 0x62455cb48c90d4b0eb597e62ab62b2bd8649590b315e66cc482fd8719ebd96931567))))))
(br 182
(br 159
(br 95
(ke 4 5 0x1693355716957c4996b0b4abe244b7)
(br 123
(ke 5 7 0x659962f49d13e0b757c9b09b16e5880f65e9692dcad0b489f57cbb)
(ke 5 6 0x14716e564589665b9362bc224b113a668b73356918321d5f2be4f8ad1692dd530b75accb)))
(br 163
(br 94
(ke 4 5 0x9d1a444d6b34d7b1567b9220c533cb1)
(br 104
(ke 3 3 0x25c9d2f6558af)
(ke 5 10 0xbd86688555c224ad5c41fcad3146191e698d719e25c30c9d16915a4f85ed9b32219a22d692cc6d)))
(br 153
(ke 4 8 0x336a98bfb062a6bb832d5363c54d6b2ce56c63d59)
(br 175
(ke 5 7 0x11b2dc31c58cf71ae4d818cb72c65b9751ec5d56b2ec2c6c68c72ea17a2dc5685e962b492616f594ab)
(ke 5 10 0x2a622e66c8f12e26cc763c498b18b796954cb71c12a65a5770bb30eb585a4c72b2594ab)))))
(br 194
(ke 2 1 0xaf953)
(br 198
(ke 5 10 0x4aae26648d1572548d6a4368369a92f42dcaf96b5a5650b4aca54d5950c50d3b)
(br 178
(br 102
(ke 5 7 0x1672b616757d3f0b72f611263859aae224b71662bc58ad22d21e46388d2ad43)
(ke 5 8 0xb79690a19762dd3f069966ab8a193f0a1a7edea86ba96e33aaf9592ae54c50d3b5a4bd))
(ke 5 6 0x2ae37ab39796b459cbd5a42ced6af617a0ad2bc1625797a0f72f55f5a543))))))))))
(br 103
(br 102
(br 158
(br 94
(br 186
(ke 4 5 0x54c2045ba5e30c8f13e29d47054d4734ca1)
(ke 5 9 0x2765ec336a38a3af662cad953534468852c45b89793b28c214ab96617b204bf0b729d650b72be5b4b5))
(br 174
(ke 3 3 0x10260912b2975)
(br 70
(ke 5 7 0x33acaab25a4851692d425e7aa9a055cb32059918253565)
(br 64
(br 166
(ke 4 7 0xa166d47236bd95b2a60ef46caf8d0af6ab9c1)
(br 36
(ke 4 6 0x654855ec8d92f19554d750b4aeab29c1)
(ke 5 7 0xbdaaacc96932a5b42ae598bf5940a134d57284cc8b532a06923ca990aa3858d5f4bd75)))
(ke 3 3 0x3d5991a62dcb1)))))
(br 166
(br 174
(ke 2 2 0x31259465)
(br 94
(ke 5 10 0x2ce1792843fa8e2f6aba624bcf505ecf514ea3ada2f659c5b579262428a992f14eb28a38b72be5295b)
(br 64
(br 151
(ke 3 2 0x1755a42dd63)
(br 169
(ke 2 1 0xab97b)
(br 173
(ke 2 1 0xbc955)
(br 163
(ke 5 8 0xb99ea1463d4d6ada22cb11462ac7aae6bb9ad5b4cd9662ce5090a29463cd68bc8bcad26b59b11b62555)
(ke 3 2 0x5b469baa5d51b)))))
(ke 3 3 0xb995551dad))))
(br 174
(ke 5 6 0xa3b325e5750c50b72241a418a2ea76509820ef2ce2e98a314558baa388128589)
(br 170
(br 152
(ke 4 7 0x1ad5ec55861ad610a9d842aa6408a5)
(br 163
(br 196
(ke 2 1 0xa5204a1)
(br 186
(ke 4 5 0xd29cd2fab89ad10a2d5ad14a5f481)
(br 171
(ke 1 0 0x85)
(br 183
(ke 5 5 0x2a6428bd9825f4362a9b32156d890a3625a863c855edad)
(ke 5 6 0xfab4ae26085edb118aa996d5a4368815ec812adb11b14ed696b485)))))
(ke 5 8 0x1662dc5584293e18a5185b94a11e2cca50a5102509de1423044298aab8324408c16c4c4ad20ba29563)))
(br 163
(br 182
(ke 4 7 0x5a95655cc09630bd5a45a57b1ad1122f575)
(ke 5 8 0x50b122ce1fca15ec4585eca13aa408989696b42f55b5d456d71))
(ke 4 5 0x59cc4851ace2b650ad2be931))))))
(br 98
(br 154
(br 172
(ke 3 4 0x62cb5aae30e9d955)
(br 95
(ke 5 6 0x9d8ad8bd0c3214488beb68aaa76ab82f4a12b62455d)
(br 88
(ke 5 7 0x24461d5b17515f2e62ea5dd395ecb5b22b6a8e17a5f53b)
(ke 5 7 0x6446243257556c56d572a6c88ab2aa4e4baada5f4d6ae6a38a28adaae5553b))))
(br 157
(ke 5 8 0xadad22d4ab8a3028d692aead8abaceb28ac8abafa0a35749108d55d9d0a91574e57d59d4503687d5f555)
(br 162
(br 70
(br 173
(ke 4 5 0xcdb1e9c9a2c894633aac8b1)
(ke 5 7 0xbe897858abece9310b1962b68d16743456d15f28ebd9710c5916ae8d899d5ad67))
(ke 5 7 0x548a38cdb42ba8bad68b8aca0691a133a2e9528f9471671c458d2f0bcb3a2e8dabe859c5d2b22455d))
(ke 5 9 0x63d5b11a2f55b2ceb695f4e40f69caae1595d4bea5e1a25c42e6978378af2c44897a5541e42f4b15b547))))
(br 122
(br 157
(br 158
(br 180
(ke 3 3 0xaf91a2c45d2f62dcbd)
(ke 5 7 0xbe97b2d42f418d2f57b28c6c4554b29b157cb555c5f4b52cc5f96e17eaf9322be508d88b72c563))
(br 94
(ke 4 6 0x235575942356959c5f55b15b1654e535)
(ke 5 7 0x388ef0b11debe9351f4146ce8b49452849caaec6aca7559d2aeb48204b116aa2ace4c48d)))
(br 151
(br 175
(ke 5 8 0x2faa297d3165d4b508f2ac2ea5a9422fa16eba9629e83d8b39962ad4d)
(br 91
(ke 5 6 0x272b18b9a8e5e832d6708b2f54d05f4d12354505a90209117eb197a61d3d)
(ke 5 6 0xa3514528bd59cc4aca2e2a2afa4f4b3ab217d4f4b3a9a0a359c5cd453bd7b)))
(br 139
(ke 5 7 0xa99751222c56d0b51625b48d5145642dc22cb884597ab6962a385195b16b31628aad96251d35)
(br 163
(br 94
(br 173
(ke 3 4 0xc31869e8d6508b1)
(br 181
(ke 4 8 0x5f4bd8beb22116b49752a69e82d48f122b6967)
(ke 5 8 0x34cb185a8b69eecd82853d57cb98f606b2844183d966698538832bd7b)))
(br 158
(ke 5 5 0x5d49a89a9167055f16e336362bdb5a2b60e2be969234b5)
(br 166
(ke 4 6 0x23455ada116b3822d672c426a58ab613e2c4c9)
(ke 5 9 0x2da0478ba2dd6d16d21cb5023c44902b69352c45a4be859b122c56d2fe2dab99ee5645b4b494559c8d))))
(ke 5 6 0x163634b1ab216a2c5450bd08d5144e56d56c2b2468bd95f51469aae18d51553)))))
(br 94
(br 158
(br 157
(br 178
(ke 5 6 0x57cab8bf98b24442b36bdaae16e09155d3561cb30598fe3bc4295f2645a8692dcbf)
(ke 5 9 0x69457cabafa30ed28c133abd86456b0a1166bdab236261d8118f166bea6a5a45a485))
(br 141
(ke 5 8 0x16b2a46fc8555c28442a8e142a9aea11e1de23423cd355ca9aca1630c35d44395204caae5991a2dcb5)
(br 163
(br 173
(ke 3 5 0x19f4d45a96328428567)
(ke 5 9 0x15f0ae94d34a5081ecb518659af60fe1aca110659c538b35ed7506094d0cbb5e59d752842fa9a9752cd6b))
(br 175
(ke 5 4 0x5a4b5214b7695631165f8b3996b28c35ec59d6b1af58d75)
(ke 4 5 0xa158d652ea2caacaf62ce2156b0cdaf661d53)))))
(br 163
(ke 4 5 0x2cc58ad6b68ba94d1755cca32855b)
(ke 5 8 0x1865faf61861ed730beada2c56b06197eadaae165272ad898aba9d953)))
(br 158
(br 151
(br 175
(ke 5 7 0xb597b4e5396948121ca95d4c294230a0f630d7d23c32cc297d62c24c6189d97b2c6408c297d62cbf)
(ke 4 5 0x17b16b54c5ed472d2b195259d450ab51cb7))
(br 141
(br 182
(ke 4 7 0x3369c97551c58d6b2ca1992d663d7555c66d53)
(br 70
(ke 4 4 0x5baca2cc5386c5475a57b)
(ke 5 7 0x5d4b7aea5f5572a42dd530c3aa6b2b2e5ac9daaa5559b2d2a395b0aa996285531535957b)))
(br 163
(br 175
(ke 5 5 0x2c6be8aa942142332cdaea1755ad6d664b698f3365acd7)
(br 85
(ke 4 5 0x5791ab48a70a75545a4b3)
(br 205
(ke 4 7 0x59a7630569272272b691a0ba087175750b31bca9)
(ke 5 7 0x16b2dc5ac5ad7d2ea9a8baada11ab48b113e54c61b86bd85f5352da2a55b))))
(br 180
(ke 3 3 0x3aa388af91a165204b7)
(br 171
(ke 5 8 0x15f0b2afa2caafb32166166be9876c5652aa1662cac897d605350c0b2a1321865fafa57ca9)
(ke 5 7 0xaf85b95f58c2a4362d7a8abe8cbb020b32c45f8a9166d896b58d7b))))))
(ke 5 10 0x56c2e6ab85f5572fd6d0bf55456c3e9895f4a98b5ae6262bd8b9ab657d6d1890f75f55551c5553b))))))
(br 100
(br 154
(br 174
(ke 5 7 0x15b2ea4a8920da234712ea54d973165fcb98249755b4bd)
(br 159
(br 94
(ke 3 3 0x2b22fd592da46953)
(ke 5 6 0x5c4eb564214c56748d08557c5896a16a5348d0bf0852c4c55b42545f86b96a5349d))
(br 153
(br 166
(ke 3 5 0x1596c58531a2f4b6981)
(ke 5 9 0xc13dcc887190a1ee21460aa616aa385b5910fa2755502fc85182b6ab20b73bd4305f97a5f55b))
(br 171
(br 157
(ke 4 5 0x27cb317e2be718bd0e309d2fd7d)
(br 94
(ke 3 2 0xb69432cd5326cd3)
(br 78
(ke 3 3 0x50cbe94d51cd7)
(ke 5 8 0xba9550851825d4f71752c47d5b4644b69712b2468af9176742d42aa518a52eaa38c55f46054d))))
(ke 5 9 0x644c6b22322b6aa6286aa95914353409b0bd5d4b70438955d4ab50d5f14d2da2daba8ba9aea395b)))))
(br 122
(br 166
(br 105
(br 161
(ke 5 6 0x5b96e3dade5ec8d17524c2dd5308d0b31365e83695ab48b49772ca5ecab)
(ke 5 6 0x29c7f2ae498ad5a430d7b5a4bd8bdada56c8d51c59d53))
(br 107
(ke 5 8 0xba962a18a19572a428c468b713e4099a2a428c59ca91b56d)
(br 117
(br 161
(ke 4 7 0xb196f2f65a4c0854dd561c1365bb1a2f659575)
(ke 5 9 0xb7afa51cc3a625cc3bd5b1472f6aa8a3abe2fa2a61622fcb74fc2dc6895551d6d))
(br 101
(ke 3 3 0x5b90a28c214a9)
(br 104
(br 66
(ke 2 2 0x2cc578bf)
(ke 5 8 0x4b8da1f5673aa1d43e9522de5ecb4b7a12e28c5d91a0c71462bc5584696ea1b1a0ef0c757ca194a2f575))
(ke 5 9 0x568da2dc5893607d27cad15e2ae51cb32045385782c86d2cc8d08d0b725e4d84c47d27cbd))))))
(br 170
(br 182
(ke 4 5 0x855d4b51746694717d0cd21533)
(br 190
(ke 4 4 0x27cbdb62a38688eb4ec7d)
(ke 5 6 0x5993e428a7286428810b74ec2053326d3b1322a6ba8cd0711323349f0cd6747d)))
(br 182
(br 163
(ke 4 5 0x16b56cb4aea13ebd85e9d61695d4ab)
(br 153
(ke 3 2 0x45ca199a2b553)
(br 186
(ke 3 4 0x7b953684b497b)
(br 86
(ke 3 3 0x2ae5bcb493f)
(ke 5 6 0x15355c215690a910a1361ae4f8ba3353f57c7b9652f60dab5962af9d615f235694fc45c6188555d9d)))))
(br 178
(br 186
(ke 3 4 0x4a8a531a5a543)
(br 161
(ke 5 7 0xd486b5b12f46945e86d09963457d696742dc9515626c51969674cd)
(ke 5 7 0xb393b2be15f5a418ace8468cd57d3f56c2fc599de9d89da6257d57034cbd26553)))
(br 194
(ke 0 0 0x0)
(br 198
(ke 2 2 0x2d24c575)
(br 180
(ke 5 8 0x27c7d4ec38856d9d2345683bd770ceb5aaface2f4668ad10a17326259dad255470bd54d75)
(ke 5 7 0x3ac9d8cd266ac85e8a32f4569ad50c50d570bd54d75))))))))
(br 102
(br 174
(ke 4 5 0x51c953042744aa76aa851d4d2a625575)
(br 182
(br 178
(ke 3 3 0x55a864293f)
(ke 5 11 0x1530a36b4ca90a1952149f0812741692b44db2a2fc850852f26e57520427c36b5a0bf214bd5345d4b5))
(br 186
(ke 5 9 0x9798f6b54d2ee3d8b125e0aaa996550c554157554ef27c5181edad25547)
(br 170
(br 166
(ke 4 5 0x9f14a166a995f26c4ccef7049d2041f5ad)
(br 96
(ke 5 8 0xb885584a96e12a4daa630c14a2554317112a9daca1deb49572549986d13a2149f)
(br 206
(ke 5 7 0x7785289527cbf186ab95f0a512a13e26c2cc7b1c642af612a2945ecbb8b7b1e2be5bca51ed43)
(ke 5 11 0x5c49f15634c578b726c2be5b9de0ef27c529ad0f3594b31470b734c16e77a664a85a53b2fc85))))
(ke 4 5 0xab95a704d6b2a0cab28bc96967432aca34cbd)))))
(ke 0 0 0x0))))
(br 121
(br 102
(br 158
(ke 5 6 0x5bc588b72da51caf11e1025689515311a5954334c34d5d)
(br 174
(ke 4 5 0x13f0ab34d6b2f65baaaa393b)
(br 178
(ke 4 6 0x12f0b74ec5ad6f2ac4a96e2de52aaaa193f)
(br 170
(br 105
(ke 4 4 0x558af0fe40942a38c78ab5dd6f1692bd43)
(br 161
(ke 4 4 0xa50f6478af05b8ab5dd6f)
(br 157
(ke 3 5 0x2d4428a52c6254b7)
(ke 5 8 0xd28ab2f608b2dc254ab5a5472c655c2849f0f630c5298a31260c60c9509f5b4b70b726d33))))
(ke 5 8 0xad0a396d2b6a39a61622de55a8640aea29415aba88d17b2945d54308d5b4d1)))))
(br 98
(br 162
(br 182
(ke 4 4 0xba5f85d2a4369621a22c48d)
(ke 5 8 0x1671351a2b28528da688b391a35c51cd35f4344468b12b428e28e69ace5655d))
(ke 5 10 0x30e9994728c5bcaab0666d5d2e65d49504e8adada99849a7e5f8b8899ada15e28d5d234d714311a51cd3))
(br 90
(br 104
(ke 0 0 0x0)
(br 107
(br 162
(ke 4 5 0x5b98f28e9e89aafa1355d41469a88d4e56d)
(br 154
(br 158
(ke 4 7 0xc151d6f0cf95b25db1182b296d4fc51d75)
(ke 5 9 0xf732227d5709f5ad554cc9f85ad5551c31e5bc9fada594baaa618d2da7ba8618f28c46855cbf5f55b))
(ke 4 7 0x28e5acc789b2c4b2a862ca272b691a08351cb7)))
(ke 0 0 0x0)))
(ke 0 0 0x0))))
(br 97
(br 107
(br 98
(br 174
(ke 4 5 0x5d55b2ae54ca30b391323545)
(br 78
(ke 4 6 0x2fa2724694714715956caca729995716d23535)
(ke 5 7 0x2720a9162b6a6a1391332aecea8a0be93e51a6a13561c9f2be9c8a38a38b14d5895b48d)))
(br 90
(br 158
(ke 5 7 0x4d4b5ab60de27d532be5fd5b1755ac5f49aabe26ab68b71752a547)
(br 154
(ke 5 9 0x2de5ac2356b162ab9455b45bd530992daada6615756c56d6d17d5ad47)
(ke 4 4 0xab95b5f44e49d13328ea99452c4f71c5472356d)))
(ke 5 6 0x2be274b10daa397f13e5bc51d5f2342da9982f89f51ca9)))
(br 105
(br 163
(br 98
(ke 5 9 0x28a46a72898b12b4668468ad28a28a9cada11e162a2aea179272b3aba4d45d555)
(br 102
(br 170
(ke 3 4 0xa691219c47902508a7)
(br 71
(ke 5 6 0x2da2da568408d62f57b5d4f51a319b5e468d7b15f0da2eab4ace56d4d)
(ke 5 7 0xf52848b033942468285692bc15e509120ea1027a8892b4224a7)))
(br 122
(br 71
(ke 4 6 0x1455f4ba8baa265b427abd850ad25e8d1)
(ke 5 9 0xea234378ef59c359312b453859cad0ad2a4af0ad2f42dc59caf0ef2f4a1))
(ke 3 3 0x1424d48f4f4bd))))
(br 169
(ke 4 8 0x6689b33450a7a2b45e8c546c46d5f)
(br 171
(br 154
(ke 1 0 0xbf)
(br 98
(ke 2 2 0xbf45d45)
(br 162
(ke 1 0 0x16b)
(ke 5 9 0x272132594bf17523cbd1652c456c23cf523424cad4f426c508a709b0409424783794e2c4204ad4f4cd))))
(ke 4 5 0x2b4628bd4e42bc59d834f51b))))
(br 104
(br 162
(br 98
(ke 5 7 0x27252856d652fab3a7246844c8d57430a4884891a0d60e2898ea5685f4c8a722b56d)
(ke 5 9 0xbc831ab38a3ada9c8a312e2a5672e62ceac95b5348d0ac9462a46d))
(br 122
(br 156
(ke 5 8 0xc22765b4ef274810af93a3a8b691213a3145b94a2b61465945358d59c3bc4795f5b48d)
(br 157
(ke 4 5 0x1555f4248c488d5945f4519ad1596355527471)
(br 153
(ke 5 8 0x102294518c509d2a5552d20bf2a42a4ad9dea6846822c8d04691e668a95356d)
(ke 5 10 0x3896f5b4ab96918919aaa88d5a4cf96f2ae5ec2accd5343345eaea2f62f6b3a5e0b4a8ec486694d5d553))))
(br 102
(br 70
(ke 3 2 0x5294ab396d)
(ke 5 9 0x225750ea28e20555044aaa5b8b38ef3bcef51c5b91e998a388f4ccef5345348914757d552ca528c5))
(ke 0 0 0x0))))
(br 98
(ke 4 7 0x55cb69472aa5d4b295d09d25e334cb)
(br 99
(ke 3 4 0x14a56caaa6611226d53)
(br 101
(br 102
(ke 4 7 0x10229a5096b2a6409715545a52f)
(ke 5 6 0x4b9ea17a588b50bd152c5abe5a85497a9ea5e29a16d4d4aa94d4cc9d))
(br 153
(br 82
(ke 3 3 0x173534b88bd)
(ke 5 6 0x1792e64d8a35b45348f55ca394d146be8a9ada5ccbe902568d689d0b317e29a5088f20555))
(br 151
(ke 2 1 0x1674f565)
(br 163
(br 170
(ke 4 6 0x284b487b2845188f2045c4a5)
(ke 5 8 0x3125ec2d622d6953429a408bd195695d417aa68a98b9af62dab89eaab859c895742f4a5))
(ke 5 6 0xac942be8afa7a2fa2ca9eaae13a204b4aaa0ea5955d))))))))))
(br 94
(br 104
(ke 5 10 0x5d0fe69af659cad869abe5f9431762340d24bcbf2dd4d)
(ke 5 9 0x3da86594598bf1421662856b2fc2fd6d0b7b164d9430b68a116d26d4357d3517d0bdaeaa696d2baa3953))
(br 85
(ke 5 8 0x8d51456962698254d118a638aa81a49516f2ea3f8af2154d34ccd0409352c4e3)
(br 82
(ke 4 4 0x1452aa0f6a691b0a195f334e3)
(br 79
(br 107
(br 102
(ke 5 5 0x29aa6a7e0dea995f13f29a2ea535472c45a4a695f09b4cd55)
(ke 5 5 0x9a85d5744689d2dc3144e8589527a89a89d2d6a38b6aa62da2755f2dcb5))
(ke 1 0 0xb1))
(br 76
(ke 4 8 0x26a5148d2d427423446a8a5358d13a7a9626b8d3)
(br 88
(br 105
(ke 4 7 0x4d5451b5354d5392356d1532b4c529a2ea594cd)
(br 107
(br 102
(ke 5 6 0xba224229715b428cbaada57c815345a4136af97350d65)
(br 154
(ke 5 7 0x7b136b695b3124685b59d174604aca9a7a8b28c4862d5f4e56d2d45649d)
(br 122
(ke 5 10 0x16f51c2d54337a5a48d0205452ca4684a8bace8ccaea1892358d05b8ea15246a9a0816249d)
(ke 3 2 0xaf8da3d89b))))
(ke 3 2 0xc726c9b23ccd)))
(br 102
(br 70
(ke 4 6 0x31251a9a5a4be8a69435946995d)
(br 52
(ke 5 8 0x2ea2a64e93362434d475545556d053a86b295d09d14e2154d)
(br 166
(ke 3 4 0x15a448d31d44e885)
(ke 5 8 0x5b53f2b205d5b422440aeaa184aa8e2be31c699692f6a38b1a864cc7b0b4a86b2aaa15351d5d))))
(br 86
(ke 0 0 0x0)
(br 90
(ke 4 6 0x2e8aa93a3da8e4d4a291a13a2daa2aa66b8e3)
(ke 5 9 0x488a328a0eaa68850ba09d2ba488a32ba3d9652a626a46857c8d08d5b458cb58f654d4535cc5))))))))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube3_ : ClosedState 279 (0x10001b00000200000000000000000000000000, 0x1086e002401080000000000000000000000000000) :=
(br 175
(br 161
(br 112
(br 106
(br 77
(ke 5 8 0x6b2ad596353528a08724d5314d5a4b118e3422a6c78cca8e0b15b5352d4534564a3ad24d4bd)
(ke 5 9 0xda2d24a92e2acb111e15655d3528ac888d0a3a9a24d692b423cb50b5a6a2f415aa292a5a4b7))
(br 102
(br 170
(ke 3 5 0x3165ad8d2c62dc2d557)
(ke 5 9 0xc931e5585a4649365e8c796a2dd6509b2f48f28458a7a0a390e4d96a16a5b89e95631aa682f53d5a575))
(br 142
(br 158
(ke 5 8 0xb29752544d88714723c5d49363c21cc596e5acb516f0b58b768c6458f5d4bd)
(br 186
(br 86
(ke 2 1 0xa294d)
(br 94
(ke 4 5 0xd112a32258b72644534c91624d8a1)
(ke 5 7 0x16b04d90e24dab2a66399114224ca990e5a8a69560d6156718a1324952362c45585592e352a692a214b7)))
(ke 3 3 0x4a96e64565)))
(br 94
(br 166
(ke 3 3 0x604a14d4b6aea62d69)
(br 154
(ke 5 6 0x15ab698116f27ac68b29771a954d7509b31e458870f726d9b09b36d57)
(ke 5 6 0x594b798d2d223cb554cb390e372644cfb1e2ca1ee595a358d75)))
(br 90
(br 162
(ke 4 6 0x2b46345b98f2b56d2ea5953d)
(ke 5 7 0xea89e8ba93d6353513915a4f4cda7a26aa98b15d56d0c7b5a4d5650c69754f555))
(ke 4 7 0x31e5b46fa8a589576441be5894d27a508c9))))))
(br 109
(br 98
(ke 5 6 0xb4aea58936d38b9272b68aa99a15626cb9156b684c97a5a565)
(br 122
(br 94
(br 80
(ke 5 7 0x2f2c0a9a3d9892d23164d55327a27a163625692a64e575)
(br 100
(ke 4 4 0x26425c951eca99570955a49b)
(br 50
(ke 5 6 0x136308c4a7a07f1ecb929a4daea44855972b485a49b54c25c558cfad226565)
(ke 4 5 0x5b4895349b13d12ead8224f75d424565))))
(br 102
(ke 5 7 0x9e992b68b4aca4d97211e5d82d22892a5b86345c969594ab)
(ke 5 9 0xdc8ba4d8ab2e45b8d10689691425ba9a0b93dc5b45d0ab594c91532ca6253d)))
(br 106
(ke 4 5 0x5cada2da5894d26c316a68a28ee2e4f7)
(ke 5 6 0x1552544d9ee1622ad6517a09b2c4cd936594bd16517a5ca7a1361a4194b12ca54d35))))
(br 106
(br 123
(br 91
(ke 5 6 0x2549129a568718ad1ed6b11607b2544983d96b2b4bb)
(br 181
(ke 4 6 0xa68950775b4a294d17cad1452e493)
(br 73
(ke 5 8 0xbec595a458b92d264cb118211a1dc4396a06f5a4bd1452e49b0b914d0eec48ad18b25cbb)
(ke 4 6 0xf62c666a9a588b51edab26d47))))
(br 122
(br 178
(ke 4 4 0xc797aba8952accd2acba84a99a5b967)
(br 85
(ke 5 5 0x5b4a697508d56559515211356042e41dc895d46accd9455a5d3)
(br 73
(ke 4 5 0x2f4ba96712a59c892ec254b7175073484ad)
(ke 5 7 0xcd1692f42248726c5ac5d48f12ea38f65c8bb06488d2b4448514baa362ec2256b254b7))))
(br 113
(br 74
(ke 5 8 0x16eb1a9a29aba85b8cfaeaaa8b1aca2d611a5b8ad1912c45ca8a1752b5570ce9c153569)
(br 154
(ke 3 5 0x10e534569572c42c559)
(br 204
(ke 4 4 0x4690eaab222d51d15a163554cd)
(ke 5 10 0x14d19ac782a64db1e31e558b1a8e5b4449623045a8ad24dad2ce368ab831ec896259caca8a5a571))))
(br 85
(ke 5 8 0x26a554cd1649b0d60cd26d6503585926c890b919a4780d6588da334ad)
(ke 5 9 0x2b446c772c4324588e621c2ee56ace18a459261260ee10ea99624d85b4870874d4b9)))))
(br 100
(br 122
(br 169
(ke 4 5 0xb4ad25bcb399a12a1262de4396aba8f7)
(br 61
(br 180
(ke 5 6 0x604b6b5a5d575302302b687bb1acd8cfaca14246d77)
(ke 5 6 0xbbac618e5958f1fc638cfaca2d58116b2dd6312ab28b95d42e4ab63460557))
(ke 5 6 0x1eeba9695949316e0cd59419ab2ad25588d87b9262d2b58b595721c8d)))
(br 142
(br 119
(ke 4 7 0x1553224a8bd10aba9560be3163992616f2ad65)
(ke 5 7 0xbaaaac898131a4a8315910ab322ba9be17558cb50b199f38d65))
(ke 5 10 0x2a64da9a2dc554719566685b838cab16ea6aca1872d635b1a644ad16b3dc37c7bade55c38cb50ef2f535)))
(br 94
(ke 3 2 0x779deb28f7)
(br 139
(ke 5 8 0x2ea2b45a8b297528a6ba3a4982849326cc50c88c5514645352b41369e96a1751566f965334b1)
(ke 3 4 0x59563254a28b5)))))))
(br 163
(br 122
(br 97
(br 189
(br 91
(ke 3 4 0x4689912a5cc2d48f)
(br 170
(ke 4 5 0xa6ba65ccab0c919a4d8b5)
(ke 5 8 0x16a37c9b2f4d191e508bd16a2ea6691ec88c896a4ca7a5342d57d2845d4ad59c5d5790671bead973)))
(br 173
(br 90
(ke 3 3 0x1672e22e25089b13c87)
(ke 5 8 0x6442e57d5149099ac89522e4b88bd5d46453902eab397125cb90c8a7a50ad219126cad))
(br 141
(ke 5 8 0x16d5b57528a67460d7d59ca110e2544b8c8a262265ab5a15a32647ae20cd554584b695560c9b)
(br 181
(ke 5 10 0x16114d284c8a7ad18d1af255468d6d14559c514ba9575cc5cc33ebeace302b896d1a51612cebe96d68cb5)
(br 205
(br 71
(ke 4 6 0x284c097526c8916d16f224ab2721ad26cb5)
(ke 5 6 0x44c5bc4bae6558870df5b48723e4691f27a2f4971351635d45a96960dad1bc9b))
(br 85
(ke 4 6 0x2dea6ad25d422443ae623c4b993)
(ke 5 7 0x8f2fa2425a5830b4adab19732de5a9392d25d45b4644b698968d630875cdab)))))))
(br 106
(br 94
(ke 5 6 0x26444a9a2e2d284488d224669675a45a4b3922b68c88449675a575)
(br 92
(ke 4 5 0x1691ad5d4f72ea2e2669675b45b535)
(ke 5 7 0xb189524cc8af65b48f16b2dc1ec3356d26cad1cc4786293632236ada56836a9a15a66853561254ab)))
(br 70
(ke 5 8 0x5b5690b4afa8d8b496d26c3364daae58c2dd7b62555284be96716e2ce1429e9555ecad866d132accf)
(br 205
(br 94
(br 182
(ke 4 6 0x5a5d50c96a44daae136b499a59c568b5)
(ke 5 9 0xa695b2ce19eac866967584534b3ad24d433ec497b16731e5ed754f47b025d675d469))
(ke 5 7 0x8716a64866ada478a14f47b2e414222621cb523ccf06789b1ecad015a3491e6789b169324ab))
(br 61
(br 196
(br 91
(ke 4 4 0x6dadab191b1695ac58d7b)
(br 85
(ke 0 0 0x0)
(ke 5 9 0x4795a2f65084f426d7d2d25e97530258c58d692f423ccd2842ceb4850a7a136b69726d85b5812f656cb5)))
(br 109
(ke 5 7 0x224baad2ba97329a4f4a12f44f4a917b17b26cb98b693d58cb9)
(ke 4 7 0x14d46d835a4ba96332419e398bcac626d7b)))
(ke 3 5 0x1b6678ab236e6895))))))
(br 119
(br 97
(br 98
(ke 5 9 0x2d258a8a66c8b2ae5bc2ce2786b15b2ce45b5628a6456b1560d62ad7b)
(ke 5 9 0x11e1a22855508f2b4ad97b12aba88f17b26c336ab850af6aa99a4d4534ab8951574d4bd))
(ke 5 6 0x284aa8ad474bdaea234c95545899a2f662823a4daea4d4bd))
(br 123
(br 106
(ke 5 7 0x1b65acbd8b69670b695a59d731ac71aba5cb362b42b56b2f6bc84d866d6d2d555)
(br 102
(ke 5 7 0xfe186ab96915515526d7b13d17b554b53369e8d5aaa156b98aead61865cc1bcaa936bd8bd8c359d75)
(br 142
(ke 5 8 0x955ec5a8bdaea2eab08baae617535d6d0b696abc87086b96a32555)
(ke 5 7 0x5b45b55515a1c20a130c30cd70e159cb54f41ae4d97916b07f26dab2d65ec6b19b35c5ed674f4bd))))
(br 112
(br 106
(br 170
(ke 2 2 0x3345b8b5)
(br 179
(ke 4 6 0x15a2c4568bd5a4baa9a0c32b545)
(br 86
(ke 4 5 0x8d11ead96916a47ada19abc91f)
(ke 5 9 0x15b5646691e234bd26c5b8ba94509b4d4b505a56d23e4d96223e58495))))
(br 154
(ke 5 7 0x2f206b15d44cad12a29a9e91e5e45697a618569791ae17d56cbc93d2845b44f4a12d4b1)
(br 170
(ke 5 6 0x17b2ac5b8bd89b30c5a99aab9992de2ad9916aba8c1aba29a33a644955ed1d)
(br 186
(br 142
(ke 5 9 0x16d1365ed3d254b982853d2f6548d117b09b12ab497a0bd09b2d56d12acc95d)
(ke 5 7 0x19464af231eb699a284bd59ca15ecc30bd2540d62f5672b42f65e9672c53d17b13d17a588b394530cb5))
(ke 5 7 0xc8a8a19147da528a5b51d2d416e142668c49392c25ab4a16a2b42d418656952be87044aad22d57b5153d)))))
(br 111
(br 106
(br 170
(ke 0 0 0x0)
(br 179
(ke 4 3 0x33ab4a9a2b5455b42e55d)
(ke 5 8 0x58a9a2b6644b11366286295a1362ac5691eb682ea5c8b11696456d5e453561)))
(br 102
(br 98
(ke 2 2 0x186aa89b)
(br 66
(ke 3 2 0x4791e5596d3249b)
(ke 5 7 0x2b45899e5541626d8c90a95549b5acbd95b15a2b6284aa91e1125ec2255526cc31551795ecab)))
(br 98
(ke 5 9 0x2b63362c66d96b16b0c35ed6709a986588619b6be86dadaada8a47419e2b2469862a555)
(ke 3 3 0xd5a6a56c4d53d))))
(br 106
(ke 5 9 0x3582d46b5ac33e8d8a2ad6b395b0b396a322b5ada59cad16b2ac5155b23cbd8ab89b1565ed55)
(ke 5 7 0x2dc4d4ad0cf0cf474b50b51352b4c90cf96355caaaaa474b523ccf1922accd)))))))
(br 154
(ke 4 9 0xba9c22d53d13d62cb9870aaa15a3246a9c68b953)
(br 158
(br 139
(br 111
(ke 3 6 0xc35546d8ab1625d4cd)
(ke 5 10 0x5893659c2dd8b1ae5a84d97a2aa614255751892ea1fc5b96a5085ac8716e668284c2ba263cad3842c4db))
(ke 5 10 0x8f14210211e508db33411e2fd7b1b6509ea1b6b297a2b45ecb51622ca2d65ecc31622d4e1))
(br 169
(br 162
(br 106
(ke 5 9 0x1550c523e58812a7aa3e314255555d42ac2ad8b1967b856aee30cc58b96845b98f59c0b12e44dada534db)
(br 109
(ke 3 4 0x644ba9727a895)
(br 91
(ke 3 3 0x2ea4ab22708f5)
(ke 5 10 0x15b30c30d67684c78c585d4c356c930c5986559ea06fa4261861ace2acc50c531e588aa856cb163ce1))))
(ke 2 2 0x17a30cf5))
(br 162
(br 143
(br 122
(br 109
(ke 3 5 0xba1ecb29725345357d)
(br 106
(ke 4 5 0x19d2e56d1592ac31a4a96e1562354d0b891a2dcad)
(br 91
(ke 3 2 0xb99863dd8b)
(br 85
(ke 4 5 0x1ab5cc67861b365ec3dd8b)
(ke 5 8 0x1260f65a85cc7b2e42ce5c9760de204a684d84d8de56856b16278c70b925c66c26d8b3dc930a1564c3)))))
(br 109
(ke 2 1 0x26cd5)
(br 98
(ke 0 0 0x0)
(br 112
(ke 5 7 0xab11a2dc2a449a3a588b718b2ac9504d9ee2c663d752ce5a8b48b68b4b0a7b8ba92a59cad)
(ke 4 5 0x31e156ac9722b42ac8d2dc2ec2e58b24cd5)))))
(br 141
(br 112
(ke 4 5 0xc8962332b6962b6a9a5b84695ab39aa1672c4b5)
(br 122
(br 109
(ke 3 2 0x5b5652e42a54d)
(br 85
(ke 2 1 0x1553556d)
(br 97
(br 182
(ke 5 6 0x468ad09756c62c9b15b6ac21c62d210b52fc4d926113234bb)
(br 170
(ke 2 2 0x2d65f48d)
(ke 5 8 0x2f633acc8b48b4afa6742fd91635a12d65659d09915a6757d234a6ace0b72fa674c6ace53585)))
(ke 3 3 0x11a5c84a96e126314ad))))
(br 113
(ke 5 11 0xc591a25c588870b124c2dcbb0b71265cace16eaa9aa1625a8cf)
(br 106
(ke 4 6 0x568b115a26cc55b418f2b569172b3955)
(br 90
(ke 0 0 0x0)
(br 98
(br 111
(ke 5 9 0x498b5826cb12b65a58b2b60da4697e498adab261850830ca1152be8cbada6d86188f0b156ccf)
(ke 3 3 0x23d5b24c5f8b1))
(ke 0 0 0x0)))))))
(ke 5 7 0xaa86196d31430cc31aab68db44c5541aab6a26c583dcc35cd57)))
(br 122
(br 143
(br 109
(ke 4 4 0x2b2ba98d2ae5eada14230d4d)
(ke 5 8 0x4096a2a56d29a17e30cad0bf05098e2d4c314d2b24997a0d117aac9562aa534b7))
(ke 4 5 0x1550b75b42354d15a34261ace17ead8b396d564bd))
(ke 0 0 0x0))))))))
(br 170
(br 163
(br 102
(br 171
(br 83
(ke 4 5 0x2349b23619ebd8439b61de384c3)
(br 84
(ke 5 7 0xf60f64d8db09b1ec608de0de6f9861361bc870db23c2d64782d48f16b2cc871755dc10e508c530ccf)
(br 90
(ke 4 5 0x17112a47c3f8438c323c624cf)
(br 89
(ke 4 5 0xf6778de1be6a8c790e2d67082591b11b21ccf)
(ke 5 9 0x312ae99919722423d7b0ef5cc1e64682e99e18634982087304c911f19e11247895384234c5)))))
(br 180
(br 112
(br 104
(ke 4 6 0x4296e1fc6f91a558b306192a578b5)
(br 204
(ke 5 9 0xd525423a4d98f474ca8d52548504d9562d459895234254891421aa6755d)
(br 80
(ke 3 5 0x26b4a674c4baa4095d)
(ke 5 7 0xad95e4a8ab3365ac4592a5985d42ad8f1160fe6d92a538ad86a85784690a40af612aa982559b5749b))))
(br 60
(br 184
(ke 5 6 0x5596a0ea1749b085674ab19d1864d91a136136d29aa2f637ca7)
(br 214
(br 109
(ke 3 3 0xc516e254254a7)
(br 213
(ke 5 7 0x174ab1024788b0810ba5086a8f32545bc30d7b14d60c9b)
(br 189
(ke 5 8 0x136558b717433c5b8f321466cce98f53423c4489b0a69e64ab6236a65c7e5c73d674d7515d0891b4d5)
(ke 4 4 0x4d89532423c6f9860da254d5))))
(br 189
(ke 5 7 0x2542548eb3a1362846d4ce92aa695d14d254ce90267c2155d714574d5)
(ke 5 7 0xba8aeaf22ba254f4b2e2a634aae8d2bd2c98b3b2214e4a8db2ba2ba6ab362ea694c8b5656d8f))))
(br 216
(br 70
(br 173
(ke 2 1 0x224af)
(br 181
(ke 3 5 0x354b316e2bc558d1)
(ke 5 8 0x1565cc4495e2dc2bcb314e33e5ccab5ec5bc186b78f75ec9b0af0799a25598f0ab22c1e6bd95326dab)))
(br 68
(ke 4 5 0x5b868986d28b335430cf31b64d8a7)
(ke 5 6 0xa692a1d45a8ab1a46a83a92a6085345cdad254c917b1ee5b87195631e2dcb325410a798e32d481)))
(br 203
(br 87
(ke 4 6 0x70cd58d6aea55af65acad8d5)
(br 207
(ke 3 4 0xb5aeabdb6a56c5ed67)
(ke 5 7 0xdf0fe38ca12ac19e509666190e5595b2f64785592a0df0fe558db29c35660cad97b37c9b)))
(ke 5 7 0x2ce798ef09b37c26c6ab36c18508a736c2ac11ad298928435c4495eb58578cd9362855b)))))
(br 183
(br 189
(br 185
(ke 4 4 0x655b333214229cc33bc6a8b39c23ccaf)
(ke 5 8 0x6c5b13848505d714224d5644332708468cc9c2448449aace86c5c75e418611a354af67430c6a99f64567))
(br 90
(ke 4 7 0x5b9ae2544d992336678d5044936798e1)
(ke 5 7 0x2a6156b582359150c36c3859b5ccd987f1c2cd8b6b06336b588d94d50d9f)))
(br 174
(ke 5 8 0x2f667c26c539122d629c57b2e69521584cc864d7b3362b6cfaf20fe5ed89)
(br 189
(br 77
(ke 4 5 0x54c4699756436c890df0df67cc3)
(br 97
(ke 4 6 0x14e1acaf156478ad9422b64a973)
(ke 5 8 0x7a8559be36c1422342bc8911e6f95b33ccf11e29c5b84695616e29d9f0c916e5785788f35521)))
(ke 5 7 0x3d4af13d0df0df11257b5616a61b562ac5b91ecf8538a116a224cf))))))
(br 122
(br 70
(br 106
(ke 5 9 0x156b68af645915152115eb48558b695eb797b6fc24244cb322c22457b2610e2da2cc4795eb38b7)
(br 100
(ke 5 10 0xc8ab2166b3b3a3dca6ad22b63f87b8af13629aacaf61b12c2be96a2f644d57)
(br 104
(ke 4 8 0x1452f653453890956618b316a24230cb7)
(br 84
(ke 1 0 0x8f)
(br 80
(ke 3 3 0x27a42618cf)
(br 103
(ke 4 5 0x19b6c4c494e58423c99312be85588b2ce5f4c5)
(ke 5 7 0x799931161865b5670f32ac624b696e2c230cc48995f4264798912da0478f2619565f4c5)))))))
(br 158
(ke 4 5 0xa9afa2bcbd91e4c98617d5ac6c57b33c5a589)
(br 190
(ke 1 0 0x14d)
(br 90
(ke 3 3 0x2ea62575312408c9)
(ke 5 7 0x33c6483c8579921aa489673141d46495215726436986bdade2f2ab969324324bd8db16e0a91b4c33454d)))))
(br 142
(br 106
(ke 5 8 0x578ea64c578559c63dc9b0952dc17b3dc9b2d4264564429be2545a866575384b3)
(br 98
(ke 5 7 0x17b264678b99869082ad2160c1329085495930cdf17b1321566492a122214db)
(br 96
(ke 3 4 0x33cba96938c23c95)
(br 104
(ke 5 8 0x21c2ac384b50e15bc709566187095e14d36cb72540c33bc952a41de5587096a2dc8d)
(br 112
(br 74
(br 87
(ke 3 2 0x1695341c4b5)
(ke 5 8 0xb35d4b48598b560cbd8b713d2ea60cbd8de0b72845bcb51fc31eb78438ab5d4bd8b314d30c8f))
(ke 4 4 0x16f11e26c2a53d0852d240baa2a575))
(ke 5 9 0x10e5cd692f6558ad8a71566189b3bc6d8bd8ab38c95))))))
(br 158
(ke 5 9 0x8d624be97b2c25bc2a575384312709c62a626cad860af6624f3)
(br 106
(br 174
(ke 5 7 0x2bc1e5670793ccaf3142422ee5ece1234b30b30a99564786099e2bce30cf8af38cb7)
(br 166
(ke 4 3 0x5b8af2f6559362f6254b3)
(br 206
(ke 5 7 0x1c62bc1b49b1662ad9311637e64cb30df15eb38648c11567191a095234b7)
(br 54
(ke 4 7 0xea7b8cd9165a8c50df2bc2ea558af38c37cb3)
(ke 5 7 0x5798a1452ae468b338cbd9690b355cbab7e336458578b338c9b)))))
(br 90
(ke 3 4 0x6797b16d304f75bd35)
(br 190
(ke 4 4 0x234cf1e6b39130619be264db)
(ke 5 6 0xdf51459cef061acebd9863cc33cdf19959c1be508a736d5d1670a70bdaa633ca936d6d))))))))
(br 161
(br 106
(br 102
(ke 5 6 0xaf0952ac8f0b7ad62aec78b72cd7112a56461cb7aa61532ac23c579e6c78b789536c9b)
(br 166
(ke 5 6 0x4795631e4a8c72de5598f16f5acb30f32bc254c796f18f484b7)
(br 91
(ke 3 3 0xaf11e718b3)
(br 142
(ke 4 6 0x15e2ac47ad67186faa638437e4d9e616f26cdb)
(br 70
(ke 5 8 0x5dc6fab22ee484b7b1ecf9132de1c64a8c6a42b59560df38c578e145c63cf3)
(ke 5 8 0x192799824d8e306d314ab0f71e638cb50b52bc45cb3))))))
(br 102
(br 121
(br 183
(br 91
(ke 4 7 0x5346b8479a2a69692f61245a87f25425489)
(br 187
(ke 3 2 0x3d9925d9925acab)
(br 199
(ke 5 6 0x7b35c9b0af21c2348f0b52ec21cc599f2ac5e42bc448bb6c54d)
(ke 5 7 0x378db0caaa65ed4d32433ecc98b59413664ae2df84394d14d6fd6b))))
(br 171
(ke 0 0 0x0)
(ke 5 9 0x8e88d6fc778bd9771122557708d61cbb2b61775a5972bc19f2ecc598723c1b15357b2bd8f18f0952dd63)))
(br 109
(br 169
(ke 4 4 0x63d4d5bd8f2dec393632e5a58b)
(ke 5 6 0xb596f47423d1f1a59b1522859527ac785b8f60ab93d63ca718f2ad65))
(br 112
(ke 5 6 0x2ee5b98f31ebd8b50955a4ab0b71561562f6a6adeb586f8ba8c793618f2ad775bd53)
(ke 5 8 0x16f29c63c0a12055337cab2a68e9562bc468a137d1718f2dcc9))))
(br 122
(br 121
(ke 5 8 0x31eba96a16a648891522de3454d0b716a468234bd9751995958f3125ad3d)
(ke 5 8 0x15262855953059aee16f2a5531772a650a9a234c90b7a263dcbaaee6485d4c954c3258f08d2d4b7))
(br 142
(br 98
(ke 4 5 0x2deca86fb1e136a99b61923cd59)
(br 100
(ke 4 7 0xac8bd9de54c534e12557517536c4848d)
(br 96
(ke 2 2 0x31e36cf3)
(br 112
(ke 5 8 0x584c4863c872d6ba8bd96b1915bcf33125ac6c54d2ee2dea9aea14230e5b91f05ba9a6656f36c95)
(ke 4 6 0x14d25409321d8f11e5d58f0b75bc953cc21cdb)))))
(br 98
(ke 4 5 0xf32d2c7aa66d88d0853256d)
(ke 5 7 0x9ea6a182469e62da6497b2d6c78c4aa61c15acaf0d6b1e5aca9ade4d4e1))))))
(br 143
(br 166
(ke 4 7 0x2ae648ab9b6152324f51a23848e8d5)
(br 152
(ke 4 7 0x5dc408c937c2058918d3d45aaa60db37cc5)
(br 102
(ke 0 0 0x0)
(br 162
(br 112
(ke 4 4 0x5644a8c78be9692558f5d51d)
(br 122
(ke 5 7 0x54cce836c6ab1e2a42e88d33c558b72d56d06799d2357d)
(ke 5 8 0x15b1aa54c558629861422a4db0ab1632dcf70c53442dcb5)))
(ke 3 4 0x17e678b72d56d)))))
(br 141
(br 169
(ke 5 9 0x13d5bcf50409be6698619a37cc91aa18614e20cdf36c27256cc533c334ef)
(br 106
(ke 2 2 0x37cbb957)
(br 98
(ke 3 5 0x17d2ee6f93919e3255b)
(ke 5 10 0x6d8c93d437c678b596b234538a116b30d3d0c332429cdb55ccd09eaae2dc17e17eab8b5ade618b73d4b5))))
(br 171
(br 90
(br 137
(ke 3 3 0x7b98627a708d5)
(ke 5 10 0x19a166b589b4f49a9c22646486798626a38cd50234bf5145b53518b17e9e8b998b1fcf3))
(br 106
(ke 3 3 0x5acdf14538517)
(br 102
(ke 5 9 0x16b0c336cc7a7a32428459854983384cd98b2cc5f8be8db30d3d13d29d17)
(ke 5 9 0xa72342556f0c337c5acbd99e17b474db3145bce122608d314f5))))
(br 169
(ke 5 8 0x5aa7a13d5d4e118a0b74f4cd17527219a5399e27a14229ccd1aa71854864881284ab0c322c4d99a354df)
(ke 0 0 0x0)))))))
(br 180
(br 163
(br 122
(br 182
(br 104
(ke 5 8 0x5b88f36c6486498a538b316a1865784499116a5ecab)
(br 94
(br 100
(ke 3 3 0x2344391a4d8ad)
(br 72
(ke 4 6 0xad22cf70d515ab387baf61566d8b5)
(br 90
(ke 2 2 0x59c248b7)
(br 86
(ke 2 2 0xda4488b)
(br 70
(ke 3 3 0xd52246d09b0d52e4cd)
(ke 5 9 0xdb26c498fe19a5788f0d532e3a8a99164d8ab0c32bc1b430caf24c16335447cc326ccd2245d469))))))
(br 54
(br 224
(br 90
(ke 1 0 0x8d)
(br 100
(ke 3 3 0x15e29c568ab)
(ke 5 8 0x6247523c4b89303a9724d82263c95a558af354354b191a0c319e3c82e59d3122b56707936cc5)))
(br 109
(ke 4 7 0x18a1ec4583c8ea65c9b2e4538c9)
(br 100
(ke 3 2 0x25c499912357b)
(br 106
(br 189
(ke 4 6 0x1ee3b64d9722344499a12223d67)
(br 92
(ke 4 7 0x5ccd3889334ba8a1b5659c59d1b)
(ke 5 7 0x15a458ab30c6283c8cd10e598af0c895a314b38af6ac1672bc5598a2cd1b)))
(ke 5 6 0x2b422cb50b52344499abd99e1d4448bd91a668b530c5ec2accf07530cb9)))))
(ke 0 0 0x0))))
(br 158
(br 94
(ke 5 9 0xc318f6245ed7523c30d6f03286d1eccf2845345c8b5234694468a68baaf6619121a519f6247b04923491)
(br 97
(ke 3 5 0xcd1e423c711422e48d)
(ke 5 8 0x31212a58466ccf3124682352108550cb388917433c4291a2ddad2e462429a624f3234cd)))
(br 162
(br 86
(ke 5 6 0xba678b705ec751b4c323647af68db3abd92ab395b35444d71)
(ke 4 6 0x17b142368951a2c893114d0d5236ceace56c8d))
(br 166
(br 94
(br 176
(ke 3 2 0x31223415495)
(br 179
(ke 5 8 0x18315a4590e22ca115ecd8e088b6ac30c57af61122f650aea33e11e7056311f30cdb)
(ke 4 7 0x192225810db6245bccfaf65d543055aee58d73)))
(br 74
(br 179
(ke 4 5 0x599922dd1b11b30c1e6478af5ec2dcdb)
(ke 5 6 0x6059b5dcc186a8cd625432ee286c48b7ae6d18cd864ac22e6ceb1e33e6757b))
(br 54
(ke 5 8 0x2365ed6707950c488469a228414e2c2558d1234448a13342845e4b395a2c62157b17b234c9)
(ke 3 2 0x10a2442accd))))
(br 190
(br 70
(ke 5 5 0x674cd324bd624d2a42b093166d1b704c4b122b4ceaf656d67)
(ke 5 8 0x11e3dac23a9726685d4bd05eace56d8928416e30d672f25c45e95a02eb122b4a115b1c4b5))
(br 102
(br 94
(ke 5 9 0x7f5ac478439865082483d9425a81fca122c23e5095615b6948902b9421423f861192286449361aa1ecaf)
(ke 5 10 0xb9112b885ec3d9726d85099ecd956112618c49aa3246d189255ad0b715630cd1))
(br 94
(br 68
(ke 4 4 0x2623695b694695ad12430cb5)
(br 90
(ke 3 2 0xd698647895)
(ke 5 8 0x5b9673245c8c7b9ac88e683fb12d38f72f608f31236b7a1ee3142e82c64787f4c46d6b4a1)))
(ke 5 8 0xce9673dc19e1a5ad1ad0f26a85edad142648da19e116de9ad1e4389aa1a5210b399235495))))))))
(br 158
(br 186
(br 204
(ke 5 8 0xdb16eedb1217d204b108130ccd0f71b65e8408c10ef2f51d)
(br 199
(ke 5 7 0x16233ccd1c21ee5eb362f6c48e98bdb22236d785e95e26d7b674254db0bd35d1d)
(ke 5 8 0x3366fc3bcbd19d67d7b0b517a908678db1c2cd84a9866687b8579863bcbd1b962567)))
(br 102
(br 66
(ke 2 2 0x336475a5)
(br 210
(ke 5 10 0x608b71861427091a4a85b91a30cc492a6648117d4846255d04a9c23bcbd05eb123366246192a37c75)
(ke 3 4 0xcf16330c812b430d61)))
(br 86
(ke 4 8 0x31223a50afae08da255452ba708bd)
(ke 5 7 0x25495304b08ccb1230ce10e162430438589235b52d42d42dc15b625a52d4e12f467545))))
(br 142
(br 173
(br 112
(ke 4 4 0xbd574cd09536c5744ab060af5ed75)
(ke 5 8 0x694ae98a08f314951751952542bcc532433e6a8bc95e718cf8a10a13bc5799e2ea5e8db))
(br 176
(br 186
(ke 5 7 0x324b31b6ce9ad66cd516d12a6086d99b3341c64a96d2d45b413633647b1e2cce10953bcbd)
(br 202
(br 102
(ke 5 7 0x14e1b660dab32436ce126c37c6d9562426b4aeb361c32556b)
(ke 4 6 0x4a95d3dcb91822343bc954841726a9b62423bcc5))
(ke 5 8 0x9126d6d2e4629aa23436c574d52143dcbd06abaa18a63dc52545b4b5)))
(br 182
(br 98
(ke 3 3 0x2c4e2b4e67559)
(br 186
(ke 5 9 0x2b44d97b11e36c23cf71de5e86483dd793543dcb517ad687188116216a4284097a2b599)
(br 109
(ke 2 2 0xdf26cd5)
(ke 5 7 0xab9890b56545e870962598b191e6a86a8b51eed5838cb146c2d42c4ce9aa17919d23cd53dd7b))))
(ke 5 7 0x17b66466458aea668204cd16a17b5d46d97ace9911565ecc18db5cce1))))
(br 162
(br 90
(ke 4 7 0x2cdad69ccc9aa0dae285c4d52b45d57d)
(br 106
(br 182
(br 186
(ke 1 0 0x199)
(br 166
(ke 3 3 0x2c4b115ad6979)
(br 211
(ke 4 6 0x589912cce11622cd6737c8984d9ee0df2c4db)
(ke 5 8 0xbc81a359d8f46c59c2bce31b4b11b6bd8cdab637e1b62cdad5cd9d))))
(br 173
(ke 3 2 0x11ace97959d5d)
(ke 5 7 0x2e21b4ad03695abd85692ac995ecd8db0af5ec1be8d836af656b3a33a64c2b57b57567)))
(br 121
(ke 4 6 0x63cbeada368ceaba1624683f82bd5b59cad)
(ke 5 10 0x1755ecb582c4c356c30c0da508ba0b396d36d9d5f46d2c459cad91a2b42ce5b4b89621422c4db33cdf))))
(br 106
(br 174
(br 182
(br 179
(ke 4 5 0x2b65798a2ccc315e5cb4e19556c6751b2b42cd89)
(ke 5 7 0xcdab26f966acaf617b3359f06f8af3358303141e48f2e4df36c3845787095a898a998319d5ecf7))
(br 176
(ke 5 5 0x5e4bb8b3b122cec492a70af259c598b3b6acb86f86fb3e59cc5)
(br 179
(ke 5 7 0x598b9674384ad97b2bc2cc2bc6f972dab2689b3660cc495b2f6654ad)
(ke 5 8 0xe0857b3a15ec1b0219ac497b34ace85785ed212b4d2b825e59f0af1ee38513))))
(br 74
(ke 5 8 0x19d5bc57b3aba91e2bcc791b1b6b385798f0479c259ac216f44d73)
(br 94
(ke 4 5 0xb09435e4a185896659ce10b39433dcad)
(br 89
(ke 4 5 0xb12865896737c2ce6f95a0ad37d21)
(br 77
(ke 4 5 0xad0d623d6d2c217b2de58867c6d2bd43)
(ke 5 7 0x9708f2bc55859c8b11311350c2c4e0b36382bd91b6b56d1b4ad))))))
(br 202
(br 189
(ke 5 7 0x674f333ece92a5e4ba87997559c1664288f08511e68ada0af186b786196d6fd73)
(br 181
(ke 3 2 0xb9aeea1979)
(ke 5 6 0x579e62c4618b09732ac15cc9214df1ee384ab2ba708b199e12a61916cd842842962254db)))
(br 189
(ke 5 8 0x6741ecad17a186508cf92ab39735d42ce5e59b2ee6fd6d)
(br 181
(ke 2 1 0xb0975)
(br 74
(ke 4 4 0x63ce12e6cd8c4aea11e30cdb)
(ke 5 8 0x1b322d9b59c66d431835e4344d790a5e5ad1891a27084d8d136cd584d9632f56d))))))))))
(br 161
(br 122
(br 121
(br 119
(ke 4 5 0xc3ab2bb95619224caf064a9a5082e84a992234ad)
(br 183
(ke 4 7 0x1812545b96b1b60ab334d15345ec6d8af59c2dd3d)
(br 215
(ke 3 4 0x684c38bbad659caf)
(ke 5 8 0x5d95b15b59d6515e2eda75645356b1592d6bb8b38b395e498b284695e5b8565771fd9f))))
(br 109
(br 183
(ke 4 5 0x2a6284558b737e29a6256b)
(br 111
(ke 3 5 0x2a65949b2e4508c5)
(ke 5 8 0x59d4d2ca13629a508ab66cb58b68bb69d8b594a68a69420a162d532f461cbd95319f594ab18b2dd1f)))
(br 91
(ke 5 9 0xd50f6bd8931562b23dd1f0ab11f24d8b2d6bb80d567d4d5ad6f08b09532553)
(ke 5 7 0x5bca99560b29be558a6ade2ca534af5ac0955dc4aaee2bd752ac156bb92631a1de2bd4d5acc9))))
(br 158
(ke 5 9 0x5946f8c4902c491a37e5b9592ca5bccd3cc2ca669b62ca2f42bcb503cccd594e08bd5bd6b)
(br 106
(br 166
(br 94
(ke 2 1 0x19f3dd6f)
(ke 5 6 0x1be4d96261c9b2bc5dcb316e5786d324df06fb82b595a15a1e638caf25409b324f316e36d6f))
(ke 4 6 0x1e65aca99716845dcb896e2e2b595a1a15dd6d))
(br 102
(br 121
(ke 5 6 0x5d859cbb976578ab16e478254bb2bcb2b3e5ec95654c5b7e33eb586556b5dd6f)
(ke 5 8 0xa990ecf9a72de6d8709531b6b5837cab5dc2d66f8719561be648db45c2ee2deb5953384b7))
(ke 2 2 0x2da2b545)))))
(br 158
(br 171
(br 139
(ke 4 6 0x19e1c2b59993345a8c79c2ba8bd0e119a2f565)
(ke 5 5 0x53aca6d86d9ea17a2e4f536c67a3619e2f4382679c23ccb5))
(ke 4 4 0x16f384c39865e9830509c22f58f))
(br 162
(br 143
(br 122
(ke 5 6 0x952b58556cbf2b2678619562c65b82ea5cada534db)
(ke 5 7 0x16333ca9aa628456c8536cc50cf2b45a8588bab0a2ee4a8534ba92a1ee6144a95aa9830c9556ce1))
(ke 5 8 0xba8db5b4b98c8b2e0c533c33cd556c54c56cd559d1b02dd6735517))
(ke 1 0 0x189)))))
(br 190
(br 163
(br 122
(br 70
(br 162
(br 121
(ke 4 6 0x4f4674778af6acbdab65ad67)
(ke 5 8 0x792b4578a903c95a3d9726782a47b2dc6886792115218619eb39322ce2d656ccf6c46c4b72d4564ab))
(br 171
(br 90
(ke 2 1 0xcf6256d)
(br 102
(ke 4 5 0x142324478df30d7b1e60a75eccf)
(ke 5 8 0x1d51ee3aa47dd556cb5877af6618322b6986242b0b7a3cc7547b96b37a5eccf)))
(br 183
(ke 4 3 0x46c7f2d49eb622b259d7b)
(br 90
(ke 4 8 0x59c4f41862cd6b33c7b192b093158c58593)
(ke 5 10 0xad866a421593242ce5cda32e66788f59dd55346c5a5312b186953d2b290af615b5ed93)))))
(br 97
(br 94
(ke 5 9 0x23c975ac8f1de11667aae189485632de16719e285215d433c57af60ba99e508498a10d613d1ac9923cb5)
(br 90
(ke 5 9 0x15e568bd91e3586699e2b64981acb791e33c57a7a408b1a364f4bdace5cc989712b658499)
(ke 5 9 0x2f61ee478f75148995703dace5ccada42568c527a0584a95c456aae27a1be4c49b03c9022848f5eccd)))
(br 187
(br 103
(ke 5 6 0x5ad4559c5155b0b54855b24c5385ed4559cad07b16a5e93219a2d4ab)
(ke 5 7 0x2ac578b31ec558b790e6482b55b24c534568cd2dc2de3f83daae2d4bd))
(br 61
(br 205
(br 109
(ke 4 5 0x972c65091e11e4d97a1452844c88f88f26cb9)
(ke 5 8 0x59cad99e242b1833cbd55ca2859ca11921664789b5ec0bdace25847a2621ccf2d433cab))
(br 223
(ke 4 6 0xc097b2d6b39571575cc36d5b)
(ke 5 6 0x17b6c4bd694baac615aa28b196ab3acebd9570cf5cccf2ae5d4bdad6067a9abd85c85098f2f4db58d89)))
(br 52
(ke 5 5 0xcd3142846299e2dc1fd632c2478cf067af62625ed75284bd)
(ke 4 6 0x4f4bd1522c631eab9726d82f5315ec4f4b5))))))
(br 154
(br 90
(ke 4 4 0x2ea5143dd6b2da9e8bb98f56d57)
(br 94
(ke 4 6 0x5e4b993d16d55ce12b60c355cef)
(br 70
(ke 4 4 0x5b4778f315b4f4b9aae6085ed6d15d56cc9)
(br 173
(ke 5 6 0x618e12262ea6f9b662862b12050926568e15dc2da6f8c7a8a61986778e119e56830cad5ecb1)
(ke 4 8 0x23cbd8ab96651455d3d2622d6bc8abae60db55cc5)))))
(br 162
(br 98
(br 121
(ke 4 5 0x1324795a2bd672b21861166784d8fe2bcb1)
(br 88
(ke 5 8 0x1c4bc9862bc59d9d1b4ca95b1712e42844c99e026c496746d234df)
(ke 4 6 0xc305acc359cef0c322c6189b2a40f62e972264db)))
(ke 4 5 0xe0aeaad95a50b825aa7a8e82b53d234e1))
(br 98
(ke 4 3 0x5b47786dac2bd8ef0db55d59)
(br 158
(br 90
(br 183
(ke 2 2 0x384d2975)
(br 87
(ke 3 4 0xad86d17a708f3)
(ke 5 9 0xc315b0cdb1eb1861ace5ece11633cc8f1572f66696b58cb385ed632ce70870ab63dc312ad96b3cccf)))
(ke 5 7 0x23c619c231ec497b1947797a0e12a41c2cf97a31e31eeaaae0a9645991572ce16766d635eccd))
(ke 5 8 0x5845ec2b423ca96c46559cada9a6683dc68c5d58f584e116138cb5))))))
(br 171
(br 154
(ke 4 5 0x1c25a8ad11a64ada2f437cc5)
(br 158
(br 122
(ke 5 8 0x23423c8130c4699a2d65a8624a105fb065acc32f4798cf)
(br 139
(ke 5 7 0x59c798c329c4d8b394231ec59c25a9b633c3ccb50b514261860aca2ca4699a2de594bd)
(ke 5 8 0xb136c2ca2b467cc596a087316c79c2678db46d892de26cb28bf0baa36618cf0e12d4bd)))
(br 162
(br 122
(ke 4 7 0xb916a89ad63360c359c7b66cb533c6d8f3)
(ke 5 11 0x5945488b45c358db2266186d99e0da5dc67c619b6186899623bc79847cad4742da798c319e384b5))
(ke 0 0 0x0))))
(br 162
(br 177
(ke 5 7 0x116679771172fcc514d0c56c4ba96a678bb96e7a87b9753851f)
(ke 5 10 0xbb8cf0af1be2fcb398f1a519d5ed773d4cf47c11f19e6f98a58847cb5384798574c5186474db))
(ke 4 8 0x5e86799aa68a12d637cb396f19e0932d58f4f55b))))
(br 161
(br 119
(br 121
(ke 5 6 0x1672da7a8ba9672b43d54d0b111a2b2628ab9652e51d0a69652eccd)
(ke 4 5 0xb7854c56a42bb992558b585d51d2ad47))
(br 143
(br 123
(ke 3 5 0x14562cdb69ccd977)
(ke 5 7 0x1751770cd54cb70565455dcab0d3b162dcdb5d4a391d1ecb72a6177534ab0c5a3a6d8a98db514e1))
(br 183
(br 169
(ke 4 4 0x4d4a285a9ae36c7ad451ea558a68f546c87)
(br 121
(br 199
(ke 5 9 0x33e6b42e5bb26a23aba9450b2b96b6815266a3ab08c58c59b611add8cfaf6a6967)
(br 163
(ke 2 1 0xd597b)
(br 229
(ke 3 4 0x5b91653b1635c2acaf)
(ke 5 8 0x33e5eccd335a1192c5a9a15e316645ad59436d350bda9ab3836cbdaca5b49a8c8995515a7))))
(ke 5 6 0x14d28ab1b4e6d85795616e5399aca8439ea6d83d4db2ad8f)))
(br 87
(br 85
(ke 5 6 0x3348e9e6caa3a798cd564a6853425545354e30ac98f514e1)
(ke 5 11 0xd52ed6b0565452ec514a6ace79879a2e3d4a68c523a2b4669e65ac35819f5ecf32ec7b63c5ed47))
(ke 0 0 0x0)))))
(br 163
(br 142
(br 109
(ke 2 1 0x16f29ccf)
(br 119
(ke 4 7 0x325612ae629752de2eabd808b5e4c530d45)
(ke 5 11 0x33c584a287f23e33c8b1532acad8508952dabdaea19e7b8b7b06708a296316d5ece3)))
(br 154
(br 119
(ke 4 4 0x18a2da62975484ad30d5b)
(br 87
(ke 4 4 0xb68ba8c55b54556c4856b)
(ke 5 7 0x15b2ae2aea69893025ecbaa9ab796f2d45bd450cf162ab870af619e6dada2f656d8f)))
(br 166
(br 106
(ke 5 9 0x358bd99256856a3e15a578e312a2359b19212a7096b1635ec5ec7095e38cb3)
(br 162
(ke 0 0 0x0)
(br 122
(ke 5 6 0x1631ee558db5bdb10d6857aceb785b8a70feb1af62f636c6488f8cf30d57)
(ke 5 6 0x33636d6f12a5d4d2b62b18095385a3655572ce5e5952ea1de618ca96d2bd7b))))
(br 162
(br 182
(ke 5 6 0x33a35aba855962599aa1ee568644f3113354c50f5075314db)
(ke 4 6 0x1aa18abdb5a191674d55d4b882b6628d56748d))
(br 189
(ke 4 6 0x3149c97523eb68d695e2625b59d)
(br 206
(ke 3 3 0x2422b56d16f23557)
(br 202
(ke 4 4 0xb56b4ad2c61b6ab8ea9ad5d56d)
(ke 5 8 0x24255c33cb52f416ad699a19b3025acba96a2b6b182b4c366c679165ac47cdb55d6d))))))))
(br 169
(br 154
(ke 0 0 0x0)
(br 162
(ke 5 7 0x6d8ad354db644b71aa70a3e2da5c8ad0b715a6aa3e7a81ee6aa3e0f747cc7a3a5a817536d6d47cc5)
(ke 4 9 0x55d8131261c3dc65b1a5ecb29ea57531)))
(br 171
(br 154
(ke 4 3 0x15a6a9c633cb3384234bf)
(ke 5 11 0x6d833c8db365dc18689ad6a291d26223a13966cbb96b2f65097a7a84699a0b3234d50f53254d))
(ke 5 11 0x508c55142ee7a97529a2b2ad86a96e2ac56cc33d46d8678db38545033d5b1b617aac9ea57458d4d4e51f)))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube4_ : ClosedState 279 (0x4000410001b00000010000000000000000000000000, 0x1086e002401080200000000000000000000000000) :=
(br 153
(br 118
(br 200
(ke 4 5 0x2d6eaaf6c6b36234a99ad)
(br 172
(ke 5 6 0x18717e1823559f09f09f304b5b1a2bcd563c30464cd55bc634694c6ade61d4d)
(br 193
(ke 4 5 0xb8946354af1de3165c49f05b9aa5c4bf)
(ke 5 8 0xb596e32a57ad62fec6864c9f5c45c56f2da31e28e2e29d8a3986bf84f8a916a2bd6b66513))))
(br 106
(br 182
(ke 4 5 0x7195e4295632cf70e32d44e8bf)
(ke 5 7 0xac9732f21247d17e7ba762dc2fc7b8b72758d1b116e19f16ed8b0a5e54d0c799f5acab9730bb534e3))
(br 166
(ke 3 2 0x2b235c35db1)
(br 182
(ke 4 6 0x2893a1b47a8c11827b8eb1c238c1b4608eb214b5)
(br 198
(ke 4 5 0x1c4c10496c43ac5a8da16a3e89d)
(ke 5 6 0x3ad730e11d6b78c89991863687d3045c46091a1d64e86b8da28cc56c57d))))))
(br 144
(br 106
(br 91
(ke 3 4 0x1c650ca39c64689d)
(ke 5 7 0xa1b6a6755d32653415e798bf0c3326574df2345747d2ac598bb16a718a19470bf3dc9d))
(br 82
(ke 0 0 0x0)
(br 78
(ke 4 8 0xbd96f50cb7326332a39d636cc5)
(ke 5 8 0xb6828eab9327184c846aba6294d0f68da2d451c4faba5341de7597b51d9d29a5748d21457495))))
(br 183
(br 161
(ke 5 7 0x2bcf335c4d8a7176438c98c72ac5b8a9863593354db)
(br 171
(ke 4 6 0x36d9566d8333e336c886d9eea38bf)
(br 163
(ke 5 7 0x6f8d52ac6db3e12a3dcb50e10b33dc6daf61660f6578d7195195644950ab36ceb)
(ke 5 10 0x2b229c548a113a14ebdaa62a6638eb0d8b1aaf810e6b8e154c758ed2d513))))
(br 171
(br 95
(br 157
(br 118
(ke 3 3 0xbd991186191634d5)
(ke 5 10 0x4e885314c684e8850eb3d48d0df07b89b10e24cc36459d0b5b1acc93a13a4b863599574d5))
(ke 4 6 0x768a160c6a8db0d51da2859109913636d7d))
(br 123
(ke 5 8 0xa69522da5a8850b52344ec9518d2944e827cc118d2d4d5)
(br 109
(ke 5 8 0x5342a47d06d5f49930c2649f274b684caba2ba274853142761c6c694d294d5)
(br 200
(br 106
(ke 0 0 0x0)
(br 81
(br 66
(ke 4 6 0x31466cdf12e6291a2759d)
(ke 5 8 0x6183d8eb1b47a859afa2d48d08d6345dc1d6bbb36768658d7274b286f89d30c99))
(ke 0 0 0x0)))
(ke 5 8 0x18acf84f9470e34ed7f6744c94d10a19d5c4a691a2944e9be0ed664ae99513b63495)))))
(br 106
(ke 5 9 0x17ece983705713322d6c697b4eca986d8f70db5ed47)
(br 163
(ke 4 5 0x67cbc9465c45e44c85c4a3674db04c946304ed)
(ke 5 9 0x17b0ce99513b6658356c332ce8dd946384254bb9d6c18b597b36d3b3146743159957c3325197b32a63553)))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube5_ : ClosedState 279 (0x4000210001b00000010000000000000000000000000, 0x10c6e002401080200000000000000000000000000) :=
(br 118
(br 106
(br 74
(ke 5 9 0x1430cd27c27c6382345597e4d9471861fc4693e66af617e4e81e45ecbf3340fe5f93a25cb7)
(ke 5 9 0x5b85ba264d96a16a4385b92609b1e49f05ed8d1b41b426cb55c48d1710da2fc5a93230a6649d))
(br 169
(br 183
(ke 3 3 0xb715632c26cc3)
(br 119
(ke 4 4 0x4b8548f21523d89b2dc950c396e284cd)
(br 191
(ke 5 8 0x5d4c387f5c4c88669756c41fc1fca366428c6697527c25426cf51752858d)
(ke 4 6 0x5ed871590f66399a3ad8f18f65c9f))))
(br 97
(br 95
(ke 4 7 0x60cb68b72d611a136518b75ec2dd9116b27c274cb)
(br 87
(ke 4 5 0x2f6534a10508eaba84e8b732c1e4c5)
(br 119
(ke 5 8 0xb70952a4c71763045346593a14d2a46090e11a2843d8b75ecba92a07b2c24a93a0de4d8194c127ccd)
(br 191
(br 55
(ke 5 7 0x69599384b68c29995d426c658a13cc2cc4a97b142cd8758cc9365ed471c134a5ed3b)
(ke 3 3 0x1566099a28c1c495))
(ke 5 6 0x51c6094226c5acbda8ecf8cb96d55c51c8760c9513a16e4d8a15bc6f)))))
(br 79
(br 163
(ke 5 6 0x19b38c55b32b6aea2fed69591ad254eb09b1562bd7b)
(ke 5 7 0x33e55cc185fab68b98f31621d750cb2ac5a9c6898b899a37e30e2d8cfb26ac8548eb2fd6b))
(br 70
(ke 5 7 0x1616b4389662c25b87185b9de4c87595e1de15e19a5baf62d4c10990653046b5610eb2dcbf)
(br 91
(ke 4 3 0x1735d561255751755ed47)
(br 205
(ke 5 6 0x2ac778b34eca38fe31c2de5990e2d6142b793b17551caf)
(ke 5 5 0x6acb397b3866bcf35bc15e75ae62de51c51cbdaea5cd83))))))))
(br 122
(br 106
(ke 5 5 0x14316636ada0ea5b54d19a1b4af0cd2fc1b4970d12ec8d)
(br 107
(ke 4 6 0x153057a86468a18cd27c629991022a57529a2356d)
(br 102
(ke 5 8 0x3d9862ec9d8872cca90c32bc2e63d94e0ba2345487b26c0ba4093e0bf27c5d8a393b2cc85)
(br 117
(ke 5 6 0xc991a664bf4ec63c285ad5359b0fa2342fd975f42a44689f5b456553)
(ke 5 7 0x10e778549860a930c8d2c22ec8d29a2eabe8bea765f832c639de28d53)))))
(br 106
(br 121
(br 98
(ke 3 2 0xaf2bd6d2fc9d)
(br 161
(ke 3 2 0x3f9365795e35ccd)
(ke 5 7 0x832ec4e8b26197e6685fb1a28e379361362aca38fe11a344658468cd2ce5f82c8cd26d6d)))
(br 102
(ke 5 9 0x17b2345b97e106b886f6bc8d15620c61d4308511ab693e14a27c7f38c3dc1361bce309d9c63faf62dc95)
(br 123
(ke 5 9 0x16a10aa68634cb2742749509335c688bf5ac2dccb02c96e55ada07d2dc468a512a0c32fc9f5ec5ad43)
(ke 3 2 0x5b96e3fa9a5b49f))))
(br 102
(br 119
(br 97
(br 96
(ke 4 6 0x8d284538ca9731dc4389d8e6c692a11a5ec9b)
(br 186
(ke 4 3 0x12a3d9524a8a16b42a571)
(ke 5 7 0x7b09b306a38f6bd98718754c61c5ed732dc2545cc7b0bd8f65383d9661872dc5f87b26d61)))
(br 169
(ke 4 9 0x3f93663c6f0f653853b0e13b29c8307f30e4f8c7)
(br 61
(ke 5 8 0x9b2cd471762e6578cdad61362bc9f1732d65b8d89612fa6353b)
(br 91
(ke 3 2 0x4f91a4d93b)
(br 70
(ke 5 7 0x2ec578d885f49f3053b16b2b626c8708713e29c57a8e10a5edb109b534b09ad2fcf3)
(ke 4 6 0x30ec588715eb58b5b061062153b))))))
(br 113
(br 79
(ke 5 8 0x1472d608563c5349535a70865c5d1531eca92fe61c9b31e28ecf91318f4ed7b07d1b95d419463c855356d)
(ke 4 6 0x51ca7234b687f07f2ad7f))
(br 112
(ke 5 7 0x2a6638bf85357f284c30852de4d84db1e29c214a11ecaf1ad31c5b8c3142a68a9ac22149f)
(ke 3 4 0x1e65496d56c4d89f))))
(ke 0 0 0x0)))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube6_ : ClosedState 279 (0x4002010001b00000010000000000000000000000000, 0x10e6e002401080200000000000000000000000000) :=
(br 171
(br 106
(br 89
(ke 3 3 0x2f61fcc789f)
(br 90
(ke 1 0 0xc3)
(br 82
(ke 5 6 0x4e8cd0c3634718c68c537c3346658d19d5c48d10626c3faf6314bf)
(ke 5 6 0xbd91a634f711a7babe4f81cdc113e628275c126cbf))))
(br 142
(br 204
(br 123
(ke 4 6 0x17e12a6689d29c2146f97ee08a3)
(br 81
(ke 5 7 0xbf8e2679c23ac50cbd84298a6f80ba6889b37ca5179179384b39432f6c78bf)
(br 109
(ke 4 4 0x1522543049d1972fc274a5)
(ke 5 8 0x29c4e86f936294b383bcc325437c778e11d6c19c130633424c8513a77875b2e57cbf))))
(br 180
(ke 3 4 0x33e60cb39de18f674e1)
(br 174
(ke 3 4 0x1b518ade8c1b2a5e561)
(br 188
(ke 3 2 0x1bd345bd7058f)
(ke 5 7 0x9510ace8ec9c9386bd8f4b1ece8be8ceaf6de828d9f2f6d8ac21a216a6f47bb1e5ed95)))))
(br 122
(br 102
(ke 4 6 0x18636c67af657c20ca904697e2845384f8832a4ef)
(ke 5 7 0x36c7d2a43acb5146548b51462c2c6856cbf3ac28ccf2340a359ccf0234a35c4c697e2a4ed))
(br 102
(br 95
(ke 5 9 0x14e12a768ef1047b87795257c8d046895584c309d0608ca418950832149f)
(br 89
(ke 4 4 0x13e38d9110a678b39e60e638ca5)
(br 97
(ke 5 6 0x1823bc2555d10e254c114732eb09363825ec3847793e294a7)
(br 83
(br 82
(ke 3 2 0x3d9824f88d)
(br 178
(ke 0 0 0x0)
(br 199
(ke 5 6 0x2d91a2864386f0e35dc719c26f8ef6bc5eca1b362747b)
(ke 5 9 0x19ebe8779612359b2d2bdac25c4be8c11545a89527c58577))))
(ke 5 11 0xcc9525842a55f10a294e30e33847793e0c1284584609366f8418304a90cc8c12a49f284cf)))))
(br 97
(ke 4 6 0x37e4db0629c7085f9de65c44d5f)
(br 187
(ke 5 7 0xa744cc898d2a457c95037d4328c59ae20eb5ec235712fc60d5d)
(ke 5 9 0x1c250ca3062af66f89528c37ca717f1de59866cb394621ccf09b09d6443997b2fc8d)))))))
(br 180
(br 98
(br 142
(br 179
(ke 2 2 0x254428b5)
(ke 5 8 0x3bc6f8a11992341de2fceb2541be3ac8508d665910df60c592ba17e4a9461852143e95d085254db))
(ke 5 8 0xaf0791aa17eae89508d1f411a6a90ace84a875ac2708dabd85d2ba5848d0578da5744a9aa2d4ed))
(br 142
(br 112
(br 199
(ke 5 6 0x2545a85a9364d8f7166578578cd29c2145a89528c2045087d10a2d497)
(ke 5 8 0xb58a15ac33d9b366c3866afe1995fc7158760c5ecaeaee19b67567))
(br 91
(ke 5 6 0x334d53dc334ef2fe19a334ef3dc3dc9763c33ac799559c354bf)
(br 70
(ke 4 4 0xc7b82bb8ccafe60c584ce8953dc67ccd6c57b)
(ke 5 6 0x2fe718429be31e6d89560c5f8852ce13e214553824a8a1334ef))))
(br 118
(br 112
(ke 3 4 0x5192a254a3204508b5)
(br 189
(ke 5 8 0x254d880f25b89b30c2fd8f2ee899912ce46b3a1631676c48d3042cc5749b0bf254d5)
(ke 5 5 0x60aee398f2285912ee5b977255916942047786a8c15c54305396e26cb5)))
(br 90
(ke 3 3 0x2f6668e114309b334d5)
(br 122
(ke 5 7 0x2dc17e4d91a11a778a10a33446c57114e2ce61cbdb3246b3a0d13558d)
(br 174
(ke 5 6 0x9f2142e8d28b71d4ca8b89952343dcc999d30659dc15ecd5)
(br 198
(ke 3 2 0x58c70b1e50cd5)
(br 102
(br 184
(ke 5 7 0x2fe7f500b624687548d67438c578c39bea18b7029c792343264d89f214ef)
(br 224
(ke 5 8 0x428369aa25466d872ce67cc7af631ebb8428953859d)
(ke 5 7 0x428a1085254e106d58766543332c18ccafe5dca99673bc6640d52ca46b32d88d88384951aaf49d56757b)))
(ke 3 2 0xa19be2bd7b)))))))))
(br 177
(br 106
(br 90
(ke 3 3 0x38d8d3dd5f)
(br 189
(ke 5 7 0x31a7b8af8fe2fc6f852857c95634cd09b17e17e5b8c32745855d)
(ke 5 6 0x334b717715f6142dd5d67c7f04a89d2fc4e97e30c664bb0bf1af3dcb757d8d)))
(br 102
(ke 5 9 0xa7152468539c22dccf0a737c5847f0c79826c55f17b17b584bf)
(br 142
(ke 5 7 0x1911b6bf8fe31e2fd611c10db1fdb10c7ac231e26c7bb62bd85fcdb0c52be2dcb297e7582cecc92a3dcb5)
(br 98
(ke 4 5 0x769dab088516a2745855d)
(br 90
(ke 2 2 0x167254ed)
(br 174
(ke 1 0 0xbf)
(br 198
(ke 5 6 0x43abe4a84a9520e65face3dc63d610eb1b64c9ea132528609b91422549d)
(ke 4 5 0x6449917ebeaf6c293a5f9a55845645dcbf304ed))))))))
(br 174
(br 102
(br 198
(ke 5 7 0x2be27ccbb322be329822ce30646ac218f584584c125465cd5)
(ke 5 7 0x5c459d613bc518bc8d2ac2708e0abe38a6bc6091a10ae28ce9aab88da8bb98f1aace9a55857b))
(br 118
(ke 4 6 0xa32c26f8ef2f6c7ac25ed772fc584e160c66567)
(br 106
(ke 4 5 0x3142bcceae2e0af617e5ed8d1991996355f)
(ke 5 7 0x5ecc532a2facb866d7b33ec281d6c190acc8428bd8e128c75b0610a63cdb31579))))
(br 118
(br 56
(ke 3 3 0xcf61ca31861862acdf)
(ke 5 8 0x1de5b8a744c559be2bd830b359c142c18a72acdf15eac8538ab33c30c9505399e2bca3))
(br 122
(ke 3 3 0x13e5397e668a3)
(br 119
(ke 4 6 0xb712a14e468bf93e33cbf18d294cd)
(br 111
(ke 5 9 0x54cc399a4749b09d34430ebe94209b16114a4699a538668a70fe5f836d1d2fa564c5)
(ke 4 5 0x11d17928c4aa3a5a8548a30a529c29c214a533ccd)))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube7_ : ClosedState 279 (0x4020010001b00000010000000000000000000000000, 0x12e6e002401080200000000000000000000000000) :=
(br 102
(br 186
(br 169
(ke 5 8 0x17746d9951c51ca737c36c718a72a4409bec38c38b73bc36c6fabe326644c6ade35a6658f)
(br 142
(ke 5 8 0xafb3255c55cbd857d992a4c7bae31c5a8a3b36cc96b06f1aec7b560a38f6d5b5a1be63ca3)
(br 106
(ke 4 6 0xcc8b693651c419696645b92a2f65a571)
(br 214
(ke 4 6 0xc7b1eb78f6d58a32ee10225428e6fd7b1ed69)
(br 79
(ke 5 10 0x2b2a3b7e1712aeeb8b8ad2bb846ca90a3152a6baabd8950ed5c451d9966cb585297157c28d8f)
(ke 3 3 0x1772e228ecc98f))))))
(br 199
(br 177
(ke 4 6 0xaf8f65d90e35c6393616d47cb314e0a736cdf)
(br 144
(br 119
(ke 3 4 0x27c578b709f2ec2eca7)
(br 121
(ke 3 2 0xd526c644d7)
(ke 5 9 0xa31524f8bb09f2ac439c61765385c4a98a3ade5b4df26c204428e314210e539b609f38cd7)))
(br 198
(ke 4 5 0x16d332376a98cf99b55c2d6b791a2e655d7b)
(br 171
(ke 5 7 0x15229d9514e6d85a9ae31c59851cd719536c9f0cd8df51ca3)
(ke 5 7 0x5cc438d71992842ac2ac3db325985a8c726cb68ca88d1b154ca7)))))
(br 121
(br 171
(ke 2 1 0x9b5bcb3)
(br 119
(ke 4 5 0xa12d6d79735bcb687b176bbaf62b62ed87)
(br 183
(br 182
(ke 4 5 0x2755328e644b29362ee51cb3)
(br 169
(ke 2 1 0x9b5ccd7)
(ke 5 9 0x1af1912f65c4cc9aa6b467c578d719f5ed956fc654a3b6632ab88f60956bc6b5732e2b286b82ccaf6bd77)))
(ke 4 4 0x61cd51662ec8d14726d69))))
(br 173
(br 175
(ke 3 2 0x4d936c38bb)
(br 195
(ke 4 4 0x8b8cc96d4856b19954c9f)
(ke 5 7 0xa31c6bd96b16966c9f0cd9be8b86f8a3ad25bd530a39be19966d9f0bb5bcdb)))
(br 82
(br 119
(ke 3 5 0x3daeebda8e176af953)
(br 112
(ke 4 5 0xa68639535bdb125421599)
(br 113
(ke 4 6 0x9f55cb184f987664b8aae54d5f)
(ke 5 8 0x2a61062acb797b51c4683f93e4d84d8ab11b156a98b29b6539be07f26cd5))))
(br 183
(ke 5 6 0x2a6354ab0ab5ac2f6778bd9ad3847b05dc7b3bcbb11d19554cdb)
(br 175
(ke 4 5 0x5b57118e36c5c4cc93eab98d)
(br 171
(ke 4 5 0xcaaf65c54703daee5c59b17b09f5c4db)
(br 180
(br 119
(ke 4 4 0x3d8bb0f62eca10f72556b)
(br 111
(ke 3 5 0xab2a64d832942a38a7)
(ke 5 8 0xcf8b5b327059b7c4ca8d6b3edfb0e4f857a8e1761ec55aee0d761c2d66b91a1b632acbaa65dd1f)))
(ke 5 7 0x1b627c558bb9536bc6551f15e3bc13e718bb8ef61c6db2e6b57161cb6850ad60a15ed7737d21))))))))))
(br 142
(br 109
(br 80
(ke 3 3 0x9f32263c3856f)
(br 113
(ke 0 0 0x0)
(br 223
(ke 4 6 0xcf89b5ec708a9ade0a737d7517b1c259557)
(ke 5 8 0x54cc515751d9314e6f855d932d64f8c99630df55d8f055aa66556f))))
(br 144
(br 113
(ke 4 6 0x5d93e2ea5d49f63c27d7b09f64c9517718763cb5)
(br 119
(ke 5 9 0x55aea5ecca9932ad7713e63c3265d4ab0cc956bda8e09516d2756f1775ec29d752dc2745bc8537e2856b)
(br 91
(ke 4 6 0x63cc384a95f6445cd8f1ecb6ade1761fd75)
(ke 5 8 0xc985dabe3265d49f09f26c4998a1365584d8ccb2609326d752941565294e6f83d8ab13e5d4a1))))
(br 81
(ke 2 1 0xab8df)
(br 186
(br 67
(ke 5 7 0xd69ab57c3acb51915ac2d59b6640f675b1e3222d553)
(ke 5 7 0x2f61dc6447587f2dc38c758ca28e1d638d5f1edab254075ade5b8a725553))
(ke 4 5 0x18e3b46f8eb644d69a53322557b)))))
(br 118
(br 172
(ke 5 5 0xd68bd9ad29c9d18e2ec28c54cc729c9517b08d5a571)
(br 137
(ke 4 7 0x2de4faae519be236538b30eb2bc5b8bb)
(br 74
(ke 4 4 0x3b9531462f663d5719f6b45dcef5d569)
(ke 5 7 0x35a35a54837ae21022ae8b837d775c41ed715a45c55751c27d8f16954ca3))))
(br 122
(br 166
(ke 5 5 0x54cd6b5a63d630ef15ebd83296d5bc15e368428b734569)
(br 182
(ke 5 6 0xd15a4428b55a4518b4aea2e8355691695d42eeb4b3a6346d)
(ke 5 7 0x115991a2326548cc8b5b32b49576740f66b8d53dc8d1992f62beb18f654c36d6907b1ee6bc8d635ad)))
(br 106
(br 113
(ke 5 8 0x61cbb5ecba86fad20bb1f460b1a18d2ac6d0c109f2ecab91a12e2d25d8c15b45b4b5)
(br 91
(ke 2 1 0x57897)
(br 201
(ke 4 5 0x1be12e578ab37d8d0c6aae4e8af8db09d2ad6d)
(br 223
(ke 5 9 0x9b10ec696d13a5584d8ab27c30e2749b484af3cc2bcb31750be5d86089d1766d85a8bb0d72bcf7)
(ke 3 2 0x2ac599695b4af)))))
(ke 0 0 0x0))))))

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H1_R1_H2

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H1_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H1_R1.H2 := by
  intro c hex hav
  obtain ⟨s, hm, hr, hb⟩ := hex
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cube0_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube1_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube2_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube3_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube4_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube5_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube6_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube7_ c (not_goal hav) (factMask hr) (factMask hb)
