import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H1_R1_H4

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
private theorem cube0_ : ClosedState 279 (0x214000b00000000000000000000000000000000, 0x400086a10b401080000000000000000000000000000) :=
(br 100
(br 190
(ke 5 6 0x18b29aa697530c575773ac3ad5916716755cad85eab253569)
(br 180
(br 166
(br 172
(ke 3 3 0x5b4ab25e61d8b)
(br 102
(br 182
(ke 5 8 0xc78d2aee2a6c79a14bc5e454b06152c8a7e2f22a5870bdb064bc644a92bc644bd)
(ke 4 5 0x17b12f3acef4fc5ed8718b0b75dcaf))
(ke 4 4 0xbd9ea32a25ed28d29ea66c856456d)))
(br 169
(br 96
(br 119
(br 152
(ke 4 3 0xbd5656d60d8d3342dd67)
(ke 5 7 0x19a59c50ab29f8a13346547d2ce9d84d8c31af62c30d675b42dc62ca118b27ceb))
(br 117
(ke 5 6 0x4c59b26c32ca95b432d2f5b44a86b9973349f0cd16d4c4bf)
(ke 5 6 0x2fc9b0bf334718d70ac9750cd5757b37cc593625e718cd30d5d1f49885499a6f8334df35d6d)))
(br 102
(br 159
(br 119
(ke 4 4 0x29cc6a621acbf13109b5e4b7)
(ke 5 9 0x1952a438ac69830a31e6559362dc6b9022f2574bf042af25e8c799731a316705912a56d))
(ke 5 8 0x1de32a65d8d2f6c382e22f4ef18b2a5b35d44d9565e45e4a917a35c2ad670e2936684c89751e56d))
(br 174
(ke 1 0 0xdf)
(br 198
(ke 4 4 0x11ab6876b2a2fc8d1673b4f513f25ee28d55b4b5)
(br 182
(br 186
(ke 4 3 0xf5655af2ce76b727596a35cbd)
(br 90
(ke 5 6 0xb38a90c3614c89be1c563c31e71a5e1ae3adc56bd834fc59d99)
(ke 5 7 0x851bec58c51ae3221ae65ace0eb3b52f66430642842b2262d3f)))
(ke 3 3 0x989526f45d4ed))))))
(br 171
(br 157
(br 182
(ke 5 8 0x13f19161c58aee66cb38c7a7e3222fd872a43bcc10bd564342ae8a9038d8f27c27cbf61c63cc89954fccd)
(ke 4 6 0x3043349f304d518b09f3059b3bc4fda5))
(ke 0 0 0x0))
(br 159
(ke 5 8 0xc183bd3b0ef336c599aae9950798cd35583574ca8c195b25ec7ada0ef59c978628ef5ad61)
(br 173
(ke 4 5 0x33462d676fc5659b18f61d6d)
(br 176
(ke 3 2 0xb69aa3bd67)
(ke 5 8 0x30d6d59c63c2f5671675b4c10c161c62c2fcaf182778e28ef18a6face0df59c608c799abd8c196d5dd5d)))))))
(br 172
(ke 4 5 0x784eb3323345ac9f2eec59fa0b33acc1)
(br 171
(ke 5 9 0x664609750ba95d334e31864f8ba9ea05f9755b45d45d58b4d49f3ac5d462c9f3bd6b)
(ke 5 8 0x1c66bd6b5856d09f3d44c4c5819ac5b1a322b0ad675831675a625dcaeb4a5ecb699aa695b)))))
(br 118
(br 102
(br 159
(br 79
(ke 3 4 0x32ac49973ac54d6d)
(ke 5 7 0x8d32d892762ac5b49896e16e5b4d50a30f32a4558cb96ea98b68c508b176779892e632d2f))
(br 169
(br 60
(ke 5 6 0xceb2e409c1644ba85d4ab0c72ee54ada1675d5711671874c495)
(ke 5 7 0x31a63c5b58916d17759cc7aea3bd6d2c25dc2acdf30418d22dbd3569889887788b3d587))
(br 171
(ke 3 2 0x60ada438c3)
(ke 5 7 0x63cbb93b2eed5ada3062f4b6ab25845cc3156d1162846a9564bc32c3598657a9a27630d5b))))
(br 156
(ke 5 7 0xad95257856aea172658bd0a93042042da3c952628a93d49d8eb08d21c5782a4af30cd1)
(br 162
(ke 5 8 0xcc86a863ada5c82bc813bcb68d51e45b95a1666884ed6d1a2628618468cc97537c30cc55b4a9)
(br 84
(br 111
(ke 5 6 0xc55b5532ce5b5532ee306a69562ceb69125ec63cabb221532ceb697b5dd3b)
(ke 4 8 0xf5644348c31121743a84690ab6977))
(ke 5 5 0xb396d2c256c1369daae63c6fa7613e37d3109f3ad53)))))
(br 121
(br 106
(br 90
(ke 3 3 0xae86d26c8f2ce5e56d)
(ke 5 6 0xbd84a8ad6644ec778c559d4518f29aac9221de59d7b1bc2f277ad61deac82455d5b4cd))
(br 104
(br 98
(ke 4 5 0x1523ac469562dccd1861262dc91)
(br 70
(ke 4 7 0x19a514b54bc8131e2dd6d4fc35c9db0e15d4ecf7)
(ke 5 5 0x2accd3342e9521ea4285489d96e4a8b68b38d72dcb5)))
(br 107
(br 98
(ke 5 6 0x24ca983696215226d4d0b52ea6185a9832ea4f89c8a68793342d6ae9222d48d)
(ke 5 6 0xb754d9713e9f94d624cd153145234be95d2d416e15e4095d3356d))
(br 102
(br 87
(ke 1 0 0xc3)
(br 123
(ke 0 0 0x0)
(br 186
(ke 3 3 0x13f16d54ca2959204ef)
(br 195
(ke 4 7 0x1312a48d1972da4f8b70e096d4fc812e211a27cef)
(br 159
(br 91
(ke 3 2 0xcba62c4967)
(ke 5 9 0x2a58927c136b684f952314811de5acef0ef644cb99531e36663d6d19560c6542056d16d63c989116248d))
(ke 3 4 0x2dca98ef04f30c3bc8d))))))
(ke 0 0 0x0)))))
(br 106
(br 122
(ke 5 8 0x15333419a9d83ca766693e13655b1e05099a244ef5ac1deb392607912a284cd16d5ed59)
(br 123
(br 157
(ke 5 6 0x16b2b212624d8f5b5572ee31e2c42c468d5d2dc2dd7759c2eeab96713f2dd61)
(ke 4 5 0x2f65b4ac8d753463c2dc6756d5dd45))
(br 119
(br 102
(ke 5 7 0x19b2a6b68a9ab21456ac5798628ab587916ebc96116159c55d6b16d5653b)
(ke 4 5 0xac8af5657b5b45b9829d826c9113b2bd45))
(ke 5 8 0x3065653b26c872d4488d72b25145792628a2a62eeaea762daac95616d3325647913b2bcc3))))
(br 97
(br 111
(br 98
(ke 5 8 0x4ed4d2ba565771532eed58bdaea2fe65ccdab62ea4d8a284096a2a599)
(ke 5 8 0x1e4bfa7653421c2a4892bc1022f64daee7b8a9aea668b90a9977234b5))
(br 107
(ke 4 4 0x1529d8bf9365ac2fa5485a8a95b4f5)
(br 117
(ke 4 6 0x14d2a4bd0bd234688ac98a3565d4cd)
(ke 5 8 0x569365b8f22d6459753344ecaf0f715d22c688bd196488a9866aae534a9))))
(br 123
(ke 4 5 0x15266aba5b4d71a29d8b7)
(br 111
(ke 4 6 0xbdb36408a923460af6a989fb122d424cc5)
(br 85
(ke 4 5 0xb68b711eb0b1208f5b5533345b4c1)
(br 94
(ke 5 6 0x4c419454d312a465c32d892da31c910812dd3b26254a7e25e4584bc8b5b4cd)
(ke 5 8 0x6527e409313124a82cc8d5c43129faba2c22eea69532a4334c1))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube1_ : ClosedState 279 (0x94000b00000000000000000000000000000000, 0x26a003400000000000000000000000000000000) :=
(br 162
(br 115
(br 189
(br 106
(br 87
(ke 4 6 0xbb1765ba9a0d6ac9222d216eb3b3229a5a56d)
(ke 5 5 0x4db323322dc9111d17226cbb2a65bacecc97e2dc26cbb2441a26149157c9d))
(br 104
(br 90
(ke 3 2 0x13a2445f4af)
(br 120
(ke 2 2 0xad534af)
(br 87
(ke 4 5 0x2cd672dac88489695345cc535696943157d)
(ke 5 10 0xb3159332be91a6956d665592ce11ab7b2257cc30be91a5c8ac96d3ac9d0be8eb27575))))
(br 98
(br 72
(ke 5 4 0x474469024eb5aa69696ad592e6322a68598955a4af)
(br 186
(ke 4 6 0x599d6d787caf22a6538ca8f9274b896d)
(br 213
(ke 5 9 0x27430d672be3597315f67c2fa35a7613ac58eb6bc4d8af)
(br 87
(ke 5 7 0x17d5b45a4598f914d1bd16640bc2beadab38c886f54d5a4a70ac8b3840ab23d96d78573)
(ke 3 4 0x142ca853afa1f2b69bd)))))
(ke 4 6 0x26cbe93a57cb48852e457cb1))))
(br 169
(br 90
(br 175
(ke 3 2 0x2acd526c274c3)
(ke 5 7 0x1366b43144e89b65cdeb429f9366b5752e26282dd3b0933acd10615693324d8b93556d))
(br 117
(ke 4 4 0x2745a4b95d4b68bcb2e5bcc5)
(br 78
(ke 5 6 0x5f8b90b931416e6a85d4a72da629361a25542da68b225e4912da29cc50ab5bcc3)
(br 81
(ke 3 2 0xcf3f4b92b491644d1)
(ke 5 6 0x1792e424cc3062ad25e53b24412ea6979244c526c5b8c522c31645aea116628d16ac9130cf1)))))
(br 157
(br 175
(br 159
(ke 5 8 0x5b985176b4862ae209d36c62b0234eb686d8b713ac8862cb730a5b4b5)
(ke 4 6 0x2e2c697162c8b08b59c1f2c097d275ab))
(br 179
(br 98
(ke 5 6 0x6058139e2d29f9665e40af5e47b191245ab0f373c91316d5b225f49d)
(ke 5 7 0x6a8579a233cad0b735433cb55b45a4b531a332c8ada4685f93a2ac589a22ecef06795a2c4fd))
(ke 4 5 0x344b518aaa8354d5aaab88c286896d66569)))
(br 185
(br 109
(ke 4 4 0x344c34749d31430c730b709d314b9)
(br 93
(ke 5 6 0xb116a122628488b53542d41aa43abe5c8564c52bc0bab5a5c4c52d4c3)
(br 85
(br 90
(ke 4 3 0x186345972e55f31463d6d)
(ke 5 7 0x15f30c579a232e57cb69aa15e628438d51741862745f4af314564d51592e473))
(br 69
(br 90
(ke 4 4 0x35a59caf86a8c52dc30d6d)
(br 197
(br 200
(ke 4 7 0x2de2bca73142ddab16f30c7186299e15e5b4d5)
(ke 5 6 0xd38e65798a2dc3142da57b4e6a8cb8cf3566885882c4cf69cc3))
(ke 2 1 0xc8887)))
(ke 0 0 0x0)))))
(br 175
(br 159
(ke 5 5 0x15658976488b93156d5b4c50c52dc9b0b93442ecdb)
(ke 5 7 0x1861b630c116a6ace2fac098d6946354d6b43449d08b5c5ab))
(br 179
(br 98
(ke 5 5 0x57afa5c56d2cd972de5b8af2458f16f122a68c09552da5f49d)
(ke 5 7 0xb69723bcd51b60b52bc30cef3443445c8ef65c6446a8ab19736c5d96e0b333cfd))
(ke 5 7 0x628ef2da0d516d34555169244b894e2ad8f1691ad2bd6d554c51bd0cf18f5a56d5356f)))))))
(br 120
(br 106
(br 160
(ke 5 9 0x57ad2c5973344bc8afb1a254b88b386ad673bc196c596b57d85)
(br 72
(br 104
(ke 5 6 0x2dda135a529065bb2233ab491a17618a579da322614ad)
(br 194
(ke 5 7 0x2ce5acad2d22342846585692a5b89b3165085dac65ac0de7b87bad66589b0cb4fd5f)
(ke 5 5 0xaa862b0219a2bec08cead24a856ad24a84aae65e5d5)))
(br 215
(br 28
(ke 5 8 0x628d695a3687b98658ca115f14a56b0a0afafe5dc2957b644d10c296b2b42dc8b3d46b4cd)
(br 189
(ke 4 4 0x196314b194a5d85d8f70bb25cc3)
(br 93
(ke 3 3 0xed16e2e2528c5)
(br 101
(ke 4 6 0xb987b986b996e31630d532c60ef3356b)
(br 69
(ke 5 6 0x3dc3dd6b2e62be3dd5f2be49b2ec58d59975acc30a5162162778b70a5314cf)
(ke 4 4 0x16b0f725cb557d3b0b51acc3))))))
(br 189
(ke 4 4 0x3dcf732c3dcbb0b88f2618af)
(br 119
(ke 4 5 0x5c56b2c44d99a5b86694a2d6b98b98b8abe5a4ad)
(ke 5 6 0x2cec09735ccbfae26456915a6749eb162e218b5c4f76355f))))))
(br 103
(br 177
(br 126
(br 82
(ke 4 6 0x5c4c29622157130a538c522c9d8bb)
(ke 5 9 0x17d22c3d9622442c4a71760b39065ccb12bc29c5f8af091314a91752f25c4cd))
(br 175
(br 194
(ke 4 5 0x7696b32cc597d2d63b5af)
(ke 5 7 0xba8548c5aa6c68768c696e18ac8b5a1ea16a2942a4c36bd7d07a98b38ca518a2e65b96b6bd71))
(br 84
(ke 4 4 0x4697d534c50af186768a5)
(ke 5 7 0x43c5f86b48b5cc2fa4f4b52e234429caf5f4c5091091344ed1692f25c42dd6b335a5))))
(br 123
(ke 5 10 0x2d62dc2848112a0cb2357d0a12dc6896a29458818b204b5942b88953355f)
(br 186
(br 188
(ke 3 3 0xed1faa996b)
(ke 5 7 0x33459d6b316589fa2be2957d0a51673b459c554b3ae23456b74457c66cd9aa62cebe8b88d15acf5))
(br 87
(ke 4 5 0x18a535732765ac5cc7e8a914d31567)
(br 213
(br 175
(ke 5 6 0xa13b430d8d0b52e25284a9e734abe8b49810875c4cd1812fa644bf8d68d15cd4d)
(br 169
(ke 4 4 0xc55cced65c3145acb13f421cb7)
(ke 5 7 0x1715cd5514d5bcb589d9624199a7787695213b244c50a6922d982fcb10b12e67a8c53f567)))
(ke 5 6 0x2d662d692fe16b6bd791975bd53262548ef0d1294294fd0ab31567))))))
(br 118
(br 104
(br 175
(ke 4 7 0x718bf34e4589db225ecba9862f65d8cb)
(br 189
(ke 5 10 0x2d238ab385d9a529c6185d95e6b59116932ac58c5afa15ec28b985bb0ad4ac60c315e2a56319129575)
(br 98
(ke 4 7 0x2a669591176b19672d60b76bc53b1619130d73)
(ke 5 6 0x1632dea68b1ad25558b1555ac2bc15e5dd552dc32c2dcc359d97))))
(br 101
(ke 5 7 0x9b11a2be18b57c9b2b412257a9a5d454d7927d552a658c58c9729cc52045ed85)
(ke 5 7 0x6293e5d93eaf9025f8628f64095e2dc6b46194e668cdac654cb9952152af8528af0815d42dd63334c7)))
(br 121
(ke 5 8 0x11a5286195aa68c315a2345349114a628688c532c3446bc2e8f655b1e53481122294c517b26ccd)
(br 97
(br 104
(br 86
(ke 5 5 0x32e24d7b24d63644bea9a6283798b12237abe3588f)
(br 102
(ke 4 4 0x224af22563234a714a0b722575)
(ke 5 8 0xa50b385284b98ab1afa3dc8d15f17d5ec57cb9916116b1b2215ebd98a2be316b18f72954d)))
(br 102
(ke 5 8 0x1792d25d42345e481704205ad1623156b058ad6468cb8b99763dc810891763dcb75c42e2aa95f2945d4a7)
(ke 3 3 0x3e98a9e8c52a45bc8d)))
(ke 4 4 0x568569a25b9c617b2dccd))))))
(br 135
(br 118
(br 181
(br 222
(ke 5 7 0x5e4a90679fac59b96bc79152e08dcaf2b697256b7219e5787e9865f56706195211e689852dc1e4c5)
(br 255
(ke 5 6 0xc68d0ada27c4fdc119e449b92dcb733454b4ab38a12f262cfd66457d85)
(ke 4 5 0x2dd990c6dcb2e66d992a46bd85)))
(br 169
(br 175
(ke 4 5 0x19e26cc8ae65fcc29b616d58d8b)
(br 182
(ke 5 8 0x5c97e2b4644c51726d99b6fcaa8569c63349b1bf30c3145b8b797e38c619d607f16e25cdb1c633d8b)
(ke 5 5 0x1b63342b4c30c362cbc97f31c186b499a4d9b63acc58bc9365d4c5)))
(br 177
(br 117
(ke 3 3 0x5bcd119a16f5b4c5)
(br 109
(ke 5 8 0x638cf19a57c5c9951863d9412be54831ce30e32a42a4cf5b46ac688679525b8c5)
(ke 5 6 0x284cf1ab0cd15271936214a91aae796f19e688cd09b38d8b)))
(br 197
(ke 5 9 0x2da5d9970a133d672ee33219eb386db2e5b5731ad2ceb785cd990c329d59034e43916275ab0e34fd5f)
(ke 5 6 0x17e38cc50ba628fd27cb684f861b22af9763325e433461aaa32e19a7eace314db)))))
(br 117
(br 109
(ke 4 6 0x5b8c55ac13adf98a3356d54c31563)
(ke 5 8 0x3165b840ada2da6885bcb59635b4a909d314d104eb2e58c2dcbb334c3))
(br 113
(br 106
(ke 5 6 0x16a58c2b4cd065ac6579962d462caf1662ee5dae617127e5d85cd3f3345b432c9158d5f)
(br 109
(ke 5 7 0x3325697354c2c5633f44fd5f2a44d8ab04529a4f84d88f58c554a55b4cd)
(ke 5 7 0xb68a91a20ab2bc294d10a5163085234b92a462c56b322ac5fd635accd15f052b165ad6d2d4cf)))
(ke 5 7 0x13f2f25085087f1e42745498a09313a6294a0ba9933155326c33d63))))
(br 160
(br 175
(br 90
(ke 5 9 0x2da62ccb0d6c69851631635b57315a31a5c4c29ee6a8c28529c65b4cf0529c6688f5)
(br 118
(br 75
(ke 5 7 0xb932658c488a95b58d16d644b485d85c93ac285c83a6549b6b18e496334575)
(ke 5 6 0xa5176b49752a42e654b1a27e73d8519131a59c2e5852745a4ba82e49d6142e436cc32a4a1))
(br 106
(ke 5 6 0xb494d0ce96b3dd8564d853dcc29ee4b96313ab68b69a3244f92e20911427b93f6158d)
(ke 5 6 0xb198e274db0f50a91de529a215231a2849d2e42e4e3))))
(br 126
(ke 4 4 0x5f96317e5face6d9da14a2c4cf)
(br 119
(br 179
(ke 5 8 0xbb0a5142679da27e25cd999630d731732ac11a54ad61222a58b3441e4d5)
(ke 5 5 0x1a2aa9da634913555533e18eb5b1e3b5731aa3458b0639aa34577))
(br 182
(br 177
(br 75
(ke 5 6 0x6d9b65f86d9861a2758c70f732c4ec6d8d39763dcd5)
(br 95
(ke 5 6 0xc696f66c635a70cf5f4354688910619a254b221aa1a2538768eb5bd8f)
(ke 5 10 0x18f38c5cc658d56bc5b97338cf90d533c7a8eb1c116b2fa1c65cd8f724d1)))
(br 179
(ke 5 6 0x11a274d13cc64cd50db326354f51c92d24ec19eb597e64ced)
(ke 5 7 0x1a2558d55bc33c689934ec16aaa8aa9a2b7955326634d52d2b986a86a96a3456b)))
(br 91
(br 177
(ke 4 4 0xc799135e5a8d50bf3b57916b0bb25d8b)
(br 203
(br 181
(ke 4 4 0x38ca90d53dc36c554d527438cb5)
(ke 5 8 0x63d732f25c4d51733b4b789d83e4cb1523445ccdb3b56706dace25c2745cced0ab59c3b49732d8b))
(ke 3 3 0x2d676aaa0ab62d6f)))
(ke 4 5 0xd11732fd7315e2fccf3b42d4e3))))))
(br 170
(br 95
(br 119
(br 185
(ke 4 6 0x9d2ac6188b0cd0529a24e996d596b)
(br 157
(ke 4 4 0x1aa199644d11cf63d991d36accd)
(ke 5 7 0xcd37adb8d9865986cc8c75ac5aceb04d9023445d433476ad63286656b245ab)))
(br 118
(br 182
(ke 5 5 0x314cd13a3423224e9a22fe6893a1a2224cd664c36653b25c61ac6332b58b58bb5cca9)
(ke 4 7 0x6899a6293630c58da532e5494e57c2a599))
(br 106
(ke 3 4 0x334578c33449d5b4f3)
(br 117
(ke 5 6 0xb79972dc629864698a18a5486894a1a25a85bcc33356d)
(ke 5 8 0xd0852b324eada06d13a2a49b13a30cb9ada629b613a58ccd)))))
(br 90
(br 117
(ke 4 5 0x5f4b68cd3cc2a425cc530c30cb7)
(br 121
(ke 4 6 0xa5224332cd93619ae48cd234439a233d6d)
(br 124
(br 104
(ke 3 2 0x3325f42956d)
(br 113
(ke 5 8 0x19e8eae61796359718d57c57d7d0cc8f22a5a131a5e4cc9220f258c4898e2e65786855f26d6d)
(ke 3 3 0x1732be234a516326d6d)))
(br 104
(ke 4 5 0x2748d2e633c5b4d50cf214e3)
(br 102
(ke 5 6 0x5c415e6aada11a294a92e632caf9aa26c5c44889b2dcf7)
(ke 5 8 0x5c5732e24ecb1b322e24d8b88c6abe718b58719ad1b46647b87b99f26d715b4d5))))))
(br 106
(br 78
(ke 4 5 0x33a489de18ea99deb68cc92a16d3bcd1)
(ke 5 7 0xaf23416b675995b45b4cd1e419a718b695e16eb996d0ef5ad9918d3324a8b78cc9595cdad3dc91))
(br 98
(ke 5 5 0x7b2da619755b4759b62e6322689e608b33c2a427591344ef)
(ke 5 7 0x439e631cef30c6d8b68ef3ac9d09d24438c659d64693e1c66586d9eeb685ccb59ee5b8b68e357ccd)))))
(br 90
(br 185
(br 121
(ke 1 0 0x18f)
(ke 5 9 0xb19663dcc8ada6b4614d12dc889c518b1eeb5871adab89aa14a604be98b6bc59859ada719f2af8f5))
(br 190
(ke 4 4 0x19f1a2689a2c5ac6718eb)
(br 113
(br 89
(ke 4 4 0x1634ecb698d58d6b04da7e58d8b)
(ke 5 7 0xc98b1afe634ba8d2b025acc9ada0d558d853562c6ba91e3546f12658c4f8b199e27e58cc08ad2dd8b))
(br 106
(br 175
(br 182
(ke 4 6 0x9d96b030ccb695693665fcc093658d8b)
(ke 5 6 0x2fec08c6861afe2d6714b1b16b8850996619422b58b17226d85))
(ke 2 2 0x2c6b689b))
(ke 3 3 0x30cc5334d13cd69)))))
(br 175
(br 72
(ke 4 6 0x9d61585356779aa33c5acf906153f3bcd1)
(br 119
(ke 4 5 0x6892ed5ae62ecb699a9da7e356b597b)
(br 182
(br 118
(ke 5 8 0x2c630c47d73045ac6cd8b19362ec58ccb1671a34fc69d634ec58d6b)
(ke 5 9 0x2765ac5ad6319734ec099b31ae787aaea2ce7e84d98a58cdb))
(ke 5 6 0x4e89b1724e8a515a548fd09b12e30a4e811a4eb22688b4981334ed))))
(br 117
(br 102
(ke 5 6 0x4696f2056d2044f8a93b42da889561fc9f96f204b196e32e5bcc3)
(ke 5 8 0x58ced5b44685d98a18a428950b198a3b4a903b4a95b4d1))
(br 119
(ke 5 10 0x16b356142658d10f31da2dd3b186b386ad7b32e63d530cb0cb6ac5dae65accd16d0c7244d5)
(br 121
(br 182
(ke 5 6 0x62952332338b199a2a631eb1aea2e69f8768bd93b334af)
(ke 5 6 0x9158ca99730ad3324699a58ccd186688489aa3157b))
(br 106
(ke 2 2 0xcd664ed)
(br 104
(ke 4 4 0x8911a11a54824caf214ed)
(br 118
(br 102
(ke 5 5 0xb994e53b2e368508a9664194812a64ec81089152618549995cd6d)
(ke 5 7 0xc72c64d8af2da6286d95a13b5b45cc618a707506730c9b36ca917b30a0815b4ad17b284cb))
(ke 4 4 0x548c33f43e458ca95b4c5))))))))))))))
(br 159
(br 175
(br 157
(br 180
(br 102
(ke 5 10 0x35427c5d9e22ec4d8c6ac25b4bc8b338cc90c91e25583f9b61763bcbf)
(br 109
(ke 3 3 0xa92f45f9525c8fd)
(br 106
(ke 5 8 0x18535e60b1a31a2d65a99d2e46945aada17a16ab69360bf6345a99d2da488f1)
(br 115
(ke 5 6 0x25c5d85a93616a5c8b32e44889b3142d4d10e31762c2768c90c9634c1)
(ke 4 8 0xb3304e331a5a85aada2e4548ef324788ed)))))
(br 120
(ke 2 1 0x1653b579)
(br 198
(br 102
(ke 4 3 0x16ab087697e38cb50ed2fd6d)
(br 96
(ke 5 7 0x2cab2972c29792e20db59c325617141ceb09220b739c2fcdb1850a538c36ca932438c7b8f92d56d)
(ke 5 6 0x2b4db152648e30b7244d5294354b938c5f8d58c939cb5)))
(ke 5 8 0x38c3247a9b61c66a85cada5a8db06acb52dc6d9cec08c087eadad28b296d181694cd))))
(br 142
(br 115
(br 77
(ke 3 3 0x5aad2b498a3258b)
(ke 5 8 0x1263245b8ab304304324b31562dcc15a58b1812745ccd599b1690d5634214c962cb5))
(br 90
(br 104
(ke 0 0 0x0)
(br 113
(br 188
(ke 4 5 0x16d5ac5a4c919f2d65b8c19360c95b58b)
(ke 5 7 0x58c478b7604b89892c65bad2c5971634ba88f5b46058b69462d695ac16e634b6b16648c58648bd5b4b3))
(ke 2 1 0xcb5a4b7)))
(ke 5 7 0x1922fcbf26c5d9de668d10cd04d8ab335693540cd13ec5ad22ece3)))
(br 122
(ke 5 9 0x5fb1a0bf33e6d85f99aba8bd5b4a91923344b864b166d9fa032c911366a96e16e648b197e788b5)
(br 102
(br 182
(br 95
(ke 2 2 0x2d27696b)
(br 109
(ke 5 7 0x1fc9f1524f89f62d971972dc11ec593616e5da1e0fd62cab)
(ke 5 8 0x1665298d27cc962c6583026a96a3256b0b72c65e4b59ee21e768ef)))
(ke 5 7 0x35462c599c62d4bd1da1aa789961363c47696e2e65f8bc864b16284db))
(ke 4 6 0xa12fced2a471836cbf30432c354e31925a8fd)))))
(br 169
(br 135
(br 117
(ke 5 9 0xc9306c586b1c62fc17e3166d95238d890cd0669b6c48df9924d8669892dc5d4b68d99895a4c5)
(ke 4 6 0xdb05ccb18fe6d9b923cb49730478c926d6338ccd))
(br 120
(br 117
(ke 5 6 0x1693b427ccb1892ac18a5f9cea698719a32c534658cd5a4b716518b5a462cef1654c4c9)
(ke 5 6 0x66ac60c519d33465ad29882cabcb0e2459d0d5654669795a53b))
(br 115
(br 157
(ke 5 5 0x16ac58c19b760cb55b5691870c95b43145b4c95a4fd)
(ke 5 7 0x1fa1b5314c4ad21836444d8b4b16b685b4c50d3ad23bc6298218a16d31569136b49792e65b4db3f531))
(br 100
(br 126
(ke 5 6 0x5f8b6855b165f96d316474b6b16559de75b165b427cad19a1692da5fae62f43e8dfada5cd8b25cdb)
(br 180
(br 119
(ke 5 7 0x17a9885b4852f5312761362dc65a3a5485f8bc93662c1ec7589b2dccd)
(br 182
(ke 5 7 0xcb1b617a2d45c854936718549961965bb5e0b54c4ab1972fceb04d9d6156718c5ae62fccd)
(ke 5 6 0x1d6c699a634a938c76a620659d6548718eb62d1d11d2622d4c5)))
(ke 4 5 0x2da5d4a31752d44c4719526db16b6832d8b3bd8d)))
(br 117
(ke 5 7 0xbd312bc9fad59b65b40852f4b69b6cb83bd792da4c477af2584b69366685e96d1da2dccb)
(ke 5 11 0x5e8c547426d312a465c4d9825b43b4608bd2e4db0b93445b4d50ed0ed5cc4c5970cb5b4cd0cd0cb4c4ef))))))
(br 166
(br 120
(ke 5 9 0x16916e18ab1afe5e4314c1ad21636256f3ac5fc60ceb2e6c08314738668a5324b19d6c58f5)
(br 84
(br 180
(br 117
(ke 5 7 0x31260c31ec1ada66c2f4c1afe1916f4855b4c506f156d28cd9833bcc90ef3358b)
(ke 4 6 0xbf156c590f3061b6325631632fccd))
(ke 1 0 0x181))
(br 102
(br 100
(ke 4 5 0x2e6c18bd5b4b19b63ac9b176778ab62d69)
(ke 5 7 0x161604b68718b19d6624eb1bb5b43acef2fd693160ef2da2ad6910f60573))
(ke 0 0 0x0))))
(br 178
(ke 4 4 0x60ae6669691e209b5e4eb324fd)
(br 176
(br 180
(br 157
(ke 5 6 0xef0d56344897a19276b4a34a17629cbf33434ed797f5b42fc5a87996733589)
(br 117
(ke 5 7 0xc48768cd654549da2f439cb51bd2da648b58b699266b1632a5e98f336152cab4a31eb685a8cd62563)
(ke 5 6 0xdb1921da6d99ac59955b4694b698a16a1da36ccd62563)))
(br 192
(ke 4 6 0x2d6624ed19ad2a1e64443d7305b9d639cb5)
(br 186
(ke 5 6 0x3340b55b54116d43d6316d38c87ae60e363cb507596aa086296d39d8b)
(ke 5 7 0x5cd0f334a096e18277843c8d19a3256d0c90ed10f324cd282548738b70c9334b5))))
(br 126
(ke 4 7 0x5b4bc936274bd192059af26486497e758e3)
(br 120
(ke 2 1 0x3b5a5)
(br 84
(ke 5 7 0xc938c262635a72eab69927582f5690b6b1a5c9b60eb2d2b68d29753b4d1)
(ke 4 6 0x18d312b49af60cc59891691d6ba869cd56356d)))))))))
(br 180
(br 160
(br 177
(br 182
(br 179
(ke 4 5 0xa93127685c9b61a25a995)
(ke 5 8 0x6dcdb0d11b61a2758cb196758d29c63f4c69923558f05c9c612e13631c659c61c6688d563cb5))
(br 175
(ke 1 0 0x171)
(br 126
(ke 5 7 0x1da38c62cdb173316679c65785f85f8c936cc331e648a116a30c2f464af275995)
(br 91
(ke 5 7 0x3b57d2d4ca8c7ac2d285aae63325c46945ab6e34a3c45ab1ec5967)
(ke 4 7 0x2d4be98f1b60db3acbd62cb39520b92a4ed)))))
(br 175
(ke 4 5 0xb90b56145aadac382e5853dd3b)
(ke 5 6 0x16f62ceb18534ad78b6b1e59d3b0b5b0a30a76862d6d16b614b53ad61)))
(br 166
(br 120
(br 117
(ke 5 6 0x1922c6769521bd126324af214c5344624459630ab344cd)
(ke 5 9 0xc3857af634463cf70b109b0ed6249b16e4099a6045485386686696e2b4c30912a4334af34563))
(br 102
(br 123
(ke 3 4 0x2dab99772ad8f)
(br 177
(br 113
(ke 3 2 0x13636c5b4c9)
(br 121
(ke 4 5 0x60cb6af65f83259b30e4d86485f8cb60ca9)
(br 109
(ke 2 1 0xeb324a1)
(br 100
(ke 4 5 0x31616ebf98b5eced6947256d)
(br 118
(ke 5 9 0x26c2cceb0a930612a5b8bf9361125858926c548c78c1af6d297a3365eca70a708126c3aca95b4bf)
(ke 2 1 0x2ecc3))))))
(br 195
(br 104
(ke 4 4 0xbf17a2dc8d1892f65b4ab)
(ke 5 7 0xb68d986ccdb63d7316762c23ad98d9b2aa98136bb9da316799762eec19de36c6ac5e9833ad7b))
(br 213
(ke 5 9 0x43c26cc909b17a5f9da316c7aee36cab1362a4509830bda6ec58c5aa6316459d62a663ce3)
(ke 5 5 0x2da55aa60ed62c7195e1865f8c5a6e2da2f4c93b57b)))))
(br 142
(ke 5 8 0x31eb19d630ea997b1875cc694b6ac6284c536c15e61c5b5633ac6ac5b56336cc9)
(br 117
(br 169
(ke 4 4 0xc497a2458b16365458d6d)
(ke 5 7 0x2dab18c5064ac6c1a3e38cc58c49a56ac325832de5e858cdb0ed34458c58d6d3257b))
(ke 4 4 0x7b9a2192b18ef05fac63dcdb)))))
(br 158
(br 176
(ke 3 3 0x60a762cd3b59c3358b)
(br 172
(br 126
(ke 5 9 0xcd33c6d8cc889182614ed1de668e717e33c1026689b1d66392a12a2fcc30e70cd36cb11710e7614b9)
(br 102
(ke 5 8 0xdaafe674b3ac631c758db5ec62c758bd96343cb70ed09b30c7997e3322fcb3ada17e5ecef)
(ke 5 7 0x7697e254d526cb686d3b46d90a31626c368718469ce4297a1ce588b585faf659cc7)))
(br 157
(br 179
(ke 3 2 0x3ce61c39cb3)
(br 184
(ke 4 8 0x3dd931663dc5a9720a13dccd30e19ad5963)
(ke 5 7 0x6746d8db58c7b85c982c2859ada1ee1eec599a19a35439c2fd6d615c1)))
(br 142
(ke 4 4 0x2f4b51ce6a8e70b538cc10b59c63b4cd)
(ke 5 7 0x668608f762c5c45ab165b4b90508b33165cb0a0b535e5ed8b33563)))))
(br 157
(br 170
(br 182
(br 96
(ke 5 8 0x1f26a9a11522f5990cd34489077afe4f8f70d13325a8e19b732668577)
(br 204
(ke 4 7 0x64cef58cc397e11a5599a2d42d4d518f0f76fcbd)
(br 84
(ke 5 8 0x2ce578e360cc49951b766c3258f58c7b83b4bf16a32587)
(ke 5 5 0x63d630bf61c7b8718f72ac35eb19a23ac25cd563c15e61ce759cb5))))
(br 119
(br 123
(ke 3 2 0x345772f45dccd)
(br 96
(ke 4 6 0x19a4a99ac693e6f4665651da1996f4bd)
(br 102
(ke 5 11 0x4d82dd8d316e189b0bb3ccc926e1361fcbf09f22c5ad656642a427ce18bf0c91e59916722dbd)
(ke 3 3 0x315913b46a8bd))))
(br 196
(ke 5 6 0x2d4c54744745a97a618e30813cc2acdb0c516e78836d8f3dccd)
(br 98
(ke 5 7 0x1da3cc64952758ed2fc7999a39c78816673a3a5a8c7a3a655ab37a306b18c78ed335a5)
(ke 5 6 0x16a3b46a98363cd586a9ee668bf96b0cd60cc7b320e720463cc192e334bd)))))
(br 172
(br 126
(br 115
(ke 5 9 0x18b0c959caf16d17a614c117b31659cc92343248517b2545fcb397b3059918533230a665b90bd2c587)
(br 100
(ke 5 10 0x18762c628518cd29c37e599d62cceb2da614c59672ec314ed19e17229c4d8ed30c3ac4d85389b334ef)
(ke 3 3 0xc599a314c118a334db)))
(br 182
(ke 5 7 0x17f3165f98b5ed990c92bc7b898b0e3321cec28429a211234abd97a17a69459c5eb32648668c5684c1)
(br 175
(ke 4 5 0x26d852f4d29820cd62cf7)
(ke 5 8 0x19a33e3258b33462c3057f64c3256730439c64afede8f73bc335a51851852f43b58b2fe3357b))))
(br 195
(br 197
(ke 5 10 0xfd17a3249b17229c668d59ce1fa2f2af99e3cc5e4e3)
(br 188
(ke 3 3 0xd59af5ec71d5f)
(br 179
(ke 4 5 0x679225f8c9172192668b5)
(ke 5 7 0x98853b0abd9891fad7875875b0a38d370e30cd0b738c6aa6e17b4dcc919171d9d))))
(br 177
(br 75
(ke 4 7 0x3b4c12be2d4634f10bd3acc496d)
(ke 5 8 0x3acaf8c19da1d65b85b5b71af63ce30b736c38c3cc71992538af8cd8f3324cf0c78ce3b4c683399a5b4bf))
(br 96
(br 75
(ke 5 9 0x5e96d26cfd1862fc2dc4dcdb1927682f4b69367785c9a230629ce7)
(br 219
(ke 4 7 0x18b19ec68b13f4bd86d8679ce31a63ce35b45ed61)
(br 51
(ke 5 9 0x30a2f2c1867b5e77b1663c3bd670c92ce60cc79fa316af8c784fb26b681adaf31e29d7b)
(ke 4 5 0x1de98b0a35e1ce98ada5843bd67))))
(br 69
(ke 5 9 0xfe57c7398636d8b18b2dc63c9b6ac538b68d5ace3566dc55b1657ccf)
(br 60
(br 204
(ke 5 7 0xbf13733463d6d5e4b6b1e34ebdb3a17eb386758f1e6c599216e2d4d5)
(ke 4 6 0xc59fa1fa8e8fd3242b4b56145e4cd0fd0bf3359d))
(ke 5 6 0x36c6185499e3545b4bd99a26d372f4c799a63d8b3f447466af619a19ac7ada648b684daf6334bf))))))))
(br 155
(br 170
(br 177
(ke 5 7 0xcc85e8d11d674cc59da668284cd17a6db121d662cc5)
(br 187
(ke 3 4 0x31e668669d6c5993)
(br 197
(ke 5 7 0x2f476a620db54c54c9b3b479ab23bccd1972de2d4304549da16e0fe32ed5aa62deb898f334eb)
(ke 5 6 0xc399a65471b0e35661d973acccb1263c6ad830ab324cb8e33ad874c553))))
(br 172
(br 126
(ke 5 9 0xef054cc562ce71c60ccae65fccd31658cdb19d31665d8730aa996f1533322f5930c958ceb)
(br 102
(ke 5 6 0x1533ac65cdb19754ced1973acc51713665dd9962c3ad533bc62d5f)
(ke 5 6 0x62cb99d662cb72fa2e62eec585d9de76836cbd57c3b4c5)))
(br 152
(br 109
(ke 5 6 0x3145e9fa45856b3258c314ca936162c69fa5ecc10571c629ccd)
(br 189
(ke 3 4 0xc917a674c93ac31ced)
(ke 5 6 0xab3563163167799a76c6765cc396326ce30bd18a31c15c64cb18fe668558b738ceb)))
(br 177
(ke 5 7 0x2f216ebd99a15214e669b60cd36d8b0bd1ab31c4b89b6acdb1af2dc719d61d60ed5ed8317b29cc3)
(br 202
(ke 5 7 0x3f4bf18a316688458fd2e4314a11827685b8db18638ccd)
(ke 5 7 0x1b6de98a7e86db1a18a2e4ed0d118a2e4bd1220872ac618c396e1fccd))))))
(br 100
(br 182
(ke 4 6 0xe319a214bc97a30a5498d3043144d8c79c639cb5)
(br 177
(ke 3 3 0x316d7b0abd98d)
(br 96
(ke 5 5 0xb8af6474c5af676842936769dec28d7862c953bd8d)
(br 195
(ke 5 7 0x674c69527587049b334ef0ab0cd26c334eb1bd31a5a82f49b2a5970cd33a62d7b)
(ke 3 4 0x1528e99d1da18b5eccd)))))
(br 120
(br 102
(ke 5 8 0x11a7798626c30c5e4c522c63d8704a9161164096e1da608cc8e0b1a5e563)
(ke 5 6 0xc12dce30609da65865986152618951527e8ed33c1dadd87e9366f4ed63c6557916558cc5))
(br 115
(br 90
(ke 4 4 0xad2da6285b97a16d3149b)
(ke 5 7 0x2c4fd16e63462c558eb5b4c132e63c9b0bd30c5884a9867e87e97a316b69826d830c971223acc5))
(br 95
(br 109
(ke 5 6 0x1da1da182b698a2b45e86297922cbd09b2f2608d5b1e36e1fc6389b58cfd)
(br 117
(ke 5 6 0xe99972f21795bc63cc3b2e4d84dac65b4cd11658c58cbd16d304cb)
(ke 5 9 0x67831a4685c99e608398c31ab30e4d91626cbc96d58c0815e49b5ec2f440996669da09b3b4f3)))
(ke 5 5 0x758e30ef1c660863ce31873accd17ac196e658c1625632f4e316333cb5))))))))))
(br 177
(br 126
(br 160
(br 113
(ke 4 4 0x18e15e4894a9da7662caf2d4cf)
(br 109
(br 100
(ke 5 6 0x24cf51767a87d316538bc9360bf5e4c58d59367585f8a709b1dcc3)
(ke 5 8 0x30ca92fc52859c952c43b4a10f534a17eb898b0b9b1e989672fc611990f5184a10bf33cbd))
(br 100
(br 117
(ke 5 9 0x2ea2cc10e59824c9b1425b8c362c0c25989d37a2a4529363b8d797e0fa294a15e412637a4d8a57056d)
(ke 1 0 0xed))
(ke 5 8 0xbf1522ca2e2468955cc8108b62cf55f45285ad792e662c5c4baace588c58bf2a4f1))))
(br 169
(br 120
(ke 3 3 0x6649e9c69e99aba971)
(ke 5 7 0x136718cd284c89b68782855f2fc36cc90c38db2dc6db5617a759832fc24c768cd8b2b566d98e38d37))
(br 158
(ke 5 7 0x71871a1e36c62c6d9862fc2d4b69c678ad6b88bf6bccf1851855d4ed0a136d5f)
(ke 5 6 0x11a5d8bd324325993ac17a5f8664c929cdb13b17636c36d7938d37))))
(br 120
(br 175
(br 157
(ke 5 6 0x31a19e71af20cd6bcb75c4bea7a31a3b4be8d898933555)
(br 122
(ke 4 6 0x13632c6358b534679410b58cb33d3d)
(br 82
(ke 4 5 0x382aa8c6a825f49d61467b1a362668678cd6054d)
(br 192
(ke 2 2 0x614678cd)
(ke 5 7 0xd49da18d244d497135429ad297513a68aca6244db5abc8325ad5d45e4baaa627ab88d898d534cd)))))
(br 189
(br 158
(ke 3 3 0x1d6c194d35426ccd)
(br 157
(ke 2 1 0xbc971)
(br 166
(br 117
(ke 4 5 0x32454992c29a3191176bf98b)
(ke 5 7 0x1866ab82336669ad07a8d8b066ab0a10a2742dd9159c61d8b6f462462573334322488cd694d1))
(ke 3 3 0x538ad0a733565))))
(br 196
(br 160
(ke 5 7 0x1da2b4a69a216a6789d0a51227696e14d19e528989675f48d2d430cad1bd3b4a9)
(br 157
(ke 2 2 0xb733ccd)
(br 170
(ke 5 7 0xed6b4634659da2ddad3342747695235a16e668d28d898aa69a20b7334634e98cb3b599)
(br 155
(ke 1 0 0xcd)
(ke 5 9 0x19ecd8c7ae6fe8335b131ab38c531659dbd18b3342a58d7040c5344568c399ad9879b1ed68549a56154d)))))
(br 210
(br 91
(br 158
(ke 3 3 0x33ccf62ca68cd)
(br 166
(ke 5 7 0x689226a88511a1316149d05f9927586b4eb314634cd)
(ke 5 6 0xb54c44e833d793b4449950914ec255313b55519910263ccd)))
(ke 5 8 0x30c6a8d88c5973604d9b461d6d68c90cb63d91534b893b))
(ke 5 9 0x5e44c5b1644be9810cb176b98604c1afe75a9a195644b2835a3454d645bd09d362be866af2aa975)))))
(br 102
(br 155
(br 189
(ke 3 4 0x14e6daa62c2768eb)
(br 98
(ke 3 4 0x26c5d8509b60f675981)
(br 175
(ke 4 8 0x17666c1aa9e97e38c6a8c31eeaab1a1426d981)
(br 84
(ke 4 5 0x30c5b8c9624cc8c4b1a7682858936d55)
(ke 5 5 0x33244876ab236c62c665553ac2d46348d1421e66d49b3b426cdb55589)))))
(br 170
(br 186
(ke 0 0 0x0)
(br 204
(ke 5 5 0x3b4bf0b531ab685b8b56342eceb5b43ac3ad6d2fd3b)
(ke 5 6 0x3ac54942768509b63dcb7534649523b4950ed625ad6942a66b4ed0c916a71abe1892a56d)))
(br 100
(ke 4 5 0x1da5dae6bdb5ab9952362d4abea693b)
(ke 5 7 0x5ed4d3b46353d2f6bdb4a57c5b4e34f5a530c9b19638da51426d86d8d198330ceb5350f05c53d57cb5))))
(br 192
(ke 3 3 0x137304af8b5)
(br 186
(br 96
(ke 4 6 0x57c6295317b3ad3710f0db0b538d5f4f44dd55)
(br 78
(ke 5 8 0xc8abe9e83129b9d634476aaa0a12f42e4ed19217268995624658d1192192b69d6a081925b4eb504b5)
(br 158
(ke 5 5 0x1b6759d676a821ea6dabe508c8af63d4a157cdb4dc3acb5)
(br 160
(br 117
(ke 5 6 0x2c2be96a0b936ca92f437ad59dac482f45a9726556d)
(ke 5 7 0xaf819271972b686885c8c938c1725085a9c65e82e45f972c69b60bf2e45298e0bf2e4cf3b4a9))
(ke 4 5 0x2a57b17a758e354c1d65e8ed0d12d555)))))
(br 169
(ke 5 6 0x1da3e5555b4b29c655419271ada3b55f137192554eb)
(ke 5 7 0x1af08d5b435435e5a9c6b88648d5664664b507bb1ed295f4ed55)))))))
(br 192
(ke 4 4 0x759823353d2e65ecf10eb61d4d)
(br 186
(br 172
(ke 4 5 0x1c636cfd32e0eb65d971fa29ced62d37)
(ke 5 8 0x758c599abb85e8c599a9885eadaaa93d14157c05099aca9d60cd624bd8dc9915b43acc362d53))
(br 120
(ke 5 12 0x6785ed7718b554cd3625e49d064b0ac19872aa62ca096b27a29ab28c48c354ceb)
(ke 5 7 0x3b418b2eeacb326683b5590ed54cfd04c57b26d590c355461d4d334eb))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube2_ : ClosedState 279 (0x814000b00000000000000000000000000000000, 0x2ea003400000000000000000000000000000000) :=
(br 157
(br 171
(br 123
(br 109
(ke 5 6 0x23cbd95209f1aaaea6a1722a45f468d5d04f92ac6982574bd9810835a49b3355f)
(br 106
(br 95
(ke 5 8 0xc6aaa2c23593e2ba499de2c231aaa845942af82d5811e257535027d5d23c57cc797b1ac30c4f9b32849b)
(br 97
(br 119
(ke 4 6 0x1ac9f09b284c11593345749d0931714d4f1)
(ke 5 7 0x26c6f8ad171285351711692946f89f26dc5136bd8a1316605350a15655f))
(br 77
(ke 5 6 0x9a96a2be294cd08d3049f15d26a5a9be17b2f234627d8b57c5ecc087895d08f6059f4d4bb)
(ke 5 6 0x26a13521cb511aaf82ed5f0bb4d42b2669de14a5ecc699a4689138c9f))))
(br 102
(ke 5 7 0x17b1c61be11a14a4dabe2f2c6999594b898118b15d285593bcc3)
(ke 5 8 0x2ba2358b554c31622fcef1c614a1822d4b109a96a16a13e1ac8d05f274a114a1554d4b526cc130cdf))))
(br 96
(br 109
(br 79
(br 77
(ke 4 6 0x2fa2b4648b10a13f460cad0fd24cad99728581)
(ke 5 6 0x9a97b294a11547e8508bf3143f4a965c5fc4987eb2e2ed5f))
(br 178
(ke 5 7 0x8f1bec68ad2fd352f62fe2fc9b08f3f41facf98d2d26055f)
(br 68
(ke 5 6 0x3022c25fa6a08f26cfd5fcc698119762caaabe0a14f57b)
(br 189
(ke 4 5 0x26d832fd8f2fe37c2ed5f)
(ke 5 8 0xc50c51625f9972b6478b897e5fd351bf1c617ecbabe26a30665d5326c57cfd)))))
(br 172
(br 178
(ke 5 6 0x9b126ae8fd3243029a98638cccb062ed6917667c9f32e7785e8bc97d574315990c53f4e7)
(br 68
(ke 4 5 0x5a4c0859afe4c4c939cd51c637d9d0b49de37d8b)
(br 79
(ke 5 8 0x332cbaba488b939c618c90ef15f30ccb99a1162e4cb89a849aba6f86f5833bcd5)
(ke 5 7 0x3bcc30ed3445998a21c469ce38c26a6f9622ba3f4c9))))
(br 158
(br 190
(ke 3 2 0x73af6664df)
(br 178
(ke 4 6 0xe30df6f4ae9b1354cca6a0ef604a5)
(ke 5 8 0xd98ed0f963c30da15a49ab026355f342604b331e60d611a531a1ce355815ec604bd863d813555d)))
(br 207
(br 102
(ke 5 7 0x57cc32220ef30c30c8d3b421cc9035976779921926f98f15f4449f)
(br 81
(ke 1 0 0x9f)
(br 97
(ke 3 3 0x569be23cb1)
(ke 5 7 0x39c8d554870e73244985c84690e1b4769264d9aa0c939c9f2fc0936345c57d37c2be499c639cb1))))
(br 193
(br 119
(ke 5 7 0xb28de192de98639cc78b2863ccd6f45d93e0cd0cd594c319a4d8a51ce12a5e8c327d99)
(ke 4 6 0x6fced2fc4f84d58d26cb10bd986669be0ed2fd8f))
(ke 3 3 0x10e7793e5943bcc3))))))
(br 177
(br 175
(ke 5 7 0x18d2ca5a45a46458d5e4c68e332e668c68618bf334f15c4be981)
(br 67
(ke 2 1 0xc365cbf)
(br 55
(ke 5 8 0x14e618648619a25ecbf0cd1fa6d8d18664bf9363249b18a2cc464c37bd831c156cdf)
(br 111
(ke 5 6 0xbf314b16f4be9b6634b127a5a8c1b4a2b28c8ae6686daf619236cfd)
(ke 5 7 0xed186669d6478e367c3347e9b60ed16ad2861a325ecbf)))))
(br 204
(br 102
(br 97
(ke 5 10 0xae26c478bf8de65c1bcbf13e628bf8df5ec5a51907913a2e21225658315c324408a52ecef)
(br 178
(ke 2 2 0x9f3bcc9)
(br 109
(ke 4 5 0x795a4fd314ae9712f2a997b)
(br 79
(ke 4 5 0x1792f65a43bd5d197564c9)
(ke 5 9 0xb885ecbf54c26c6f16637e5dae21662ec5fad2469da0bd9791ecdf17b17b54cbf3242fc87)))))
(br 109
(ke 5 8 0x1f4b294a14a6487d18ab495235e2ba594c52b41164797a2d25ec27d652fe5d9fa17d5749d)
(br 104
(ke 2 2 0x22c5f89d)
(br 111
(ke 5 7 0x9a97b27a6196a2fd5d1da29428c9f07929c4eab260ce731407913a294fd564c9)
(ke 5 8 0x9d2a4bf1de244bf0fd56428c7e9921e2618bc85657d5749d18309130217ec198a5a9ce146564e3)))))
(br 195
(br 95
(ke 5 7 0x3c4ad8d619a768d109d37c6f0a936c5745a88c99a36c9f)
(br 199
(ke 4 5 0x15b3f4bd99a3245a51938cd527c36ceb)
(br 79
(br 111
(ke 5 6 0x8cab24d4d51f21fa142334c51726d8a75a4b88d4aba1723f5351915ecc9)
(ke 5 6 0x3348c8fd17a5ec334284fd3f4a95a426d5d3242ba6698a6d8b899a5ec4895d38cd5))
(br 109
(ke 4 5 0x23cae99a6691e574574fd6fc4d47e89a95d7bcdf)
(ke 5 8 0x23c28c322649361fa594fd4d4334c6ae2575ef37c5d8e3)))))
(br 222
(br 78
(ke 5 9 0x1be0629b6be89e97d5ed5d17b33435559192ae8db19a2a57902fcc9334bcb1a0db584fd)
(ke 5 7 0x152d183e4db63d691de4f9652a62d2c799a3022b2bc97d18f3355d2b62ec8f13e1b67386d9be334fd))
(ke 5 5 0xb0ac2bd878af2c79b6bd8ef574bd9b634432eae9cebe861a6a3bcd515d39c3f45ed5d36d81)))))))
(br 180
(br 175
(br 123
(br 109
(ke 4 4 0x9b15a3d43045097a0bd284cd)
(br 106
(ke 5 7 0x558608b531ac098f574932222ba66868d5d33a2f4316508bd193674cd19d24559)
(ke 4 8 0xc1684b519a6186f96238c688684df3e4344bd)))
(br 172
(ke 5 8 0x6fb26ae827d93614c78c284b8df64c25cbd68c6e4674beb4613668cbd0bd2c59f1a758cc1)
(br 96
(br 72
(ke 3 4 0xcd1f4599c69e8bf)
(br 94
(ke 3 3 0x2dccd27a2ca604db)
(br 158
(ke 5 5 0x19a2b4e70d53342ec334e36bc4f2fe63ccd31628465)
(ke 5 6 0x5f85b99a0d5574b283e58d5759f604db09319f36cb9))))
(br 177
(ke 4 6 0xd58e36445ed7f2fad198d30a9e85c5912f26159f)
(ke 5 7 0x915746d85745759d67ccd0e71aa9e87a89164437c6d86db0217a6ab461bec485b8db5742fd533348b)))))
(br 189
(br 174
(br 123
(ke 3 4 0x2f4be98f09f36c36ccd)
(br 158
(ke 4 8 0x1aa68cd52e2122c498f2dc2dccd34218263cdb)
(ke 5 6 0x335870bd1be6082f5ab17a26cc136c1366db0e18f324618db3359f)))
(br 158
(ke 0 0 0x0)
(br 170
(br 118
(ke 4 5 0x54cc199a19adc831ece99abb85dc6d9916c595)
(ke 5 8 0xc1071b062fc6f4db1bd31e7b97a2fe5f8ef09f67cc90bd3541833124fb866d8c18f763ccd))
(ke 5 8 0x1fa28cbb987644cd09b36cdf09f1be27c665d36759118560daf1913065f833461cdb0c3b2271b3a60d8f))))
(br 177
(br 191
(ke 3 3 0x36a625556643f585)
(br 111
(ke 5 7 0x468c3334d52a65dced2fa0db2b46cc8899a5f58917d0cd5642b46285399a6da3238219a14e64b32614fd)
(br 207
(br 95
(ke 4 5 0x30cbd3542dcdb6945f5890cd2b236d19)
(ke 5 6 0x619892e2614c33546248c9a28c97ac486096e18a464cd1853f4db1890fd312cc8688e3614af))
(ke 1 0 0x141))))
(br 169
(br 119
(ke 5 6 0x1831833040f2305836ac305832b24b8cd63c334ac84f99960d93)
(br 111
(br 126
(ke 5 6 0x4d9b632a61c9b564c916a3065c860cdb15618b30eae8ad324cd)
(ke 4 4 0x6d84599a5f9b6668b56acc3993315b3))
(br 199
(br 95
(ke 5 6 0x2b5796ccc1b0e6242326cc676ac6f4c48c4b5631497)
(ke 5 8 0x3ac162c49193345e89f0bd19ac495230433ac38adb6e1ab26c4f92e7e9b618361ce3))
(ke 4 7 0x33a8c9831b660c608c19aa33461ce36bc9f))))
(br 173
(br 126
(br 199
(ke 4 5 0x18a2c436ceb19215e5b8e3)
(ke 5 8 0x18a26c36ccd15e3247183148f0af664e767c3346d8335993062b2334af09b61cc91872c4df))
(br 140
(ke 5 8 0x36da30e32f4c785e82d58f3543545a9be9e9bf67cb88c31872e2c48888db6643558f33437d7d)
(br 196
(br 87
(ke 4 6 0x1a7342c0911162cf98f0cea222dccd)
(ke 5 10 0x66836c66b1e136ae9992fc6d8cd1626f59f22c2f46a8c198a3c45a8c08b133587))
(ke 4 4 0xd39bf37cc78608ae9412dd9f))))
(br 174
(ke 4 5 0x1827785785d9de63c67cccb3ee08fd324cd)
(br 191
(br 176
(ke 0 0 0x0)
(br 178
(ke 3 3 0x3059f3f4aa9ab)
(ke 5 7 0xc48c1b3218a19ac4b1e18f64d9d6fd99193614fd19d17d68c7ea321bf3f46751933559)))
(ke 4 5 0x1870cd63d550c15c5553466659f))))))))
(br 174
(br 109
(br 126
(ke 5 10 0x5f450965664b189f26c28caf97a17a5684789f2ec67c4f95f304163604a133426c538e72a627cc9)
(br 78
(br 189
(br 199
(ke 2 1 0x6289b)
(ke 5 9 0x1af1be17e2a6d7b421763dd5f1365c9a11aa3e4604d09ce0c35f5a72becf8348beb022fa284b90a133589))
(ke 5 6 0x26d6331a19a3dc9b344650e72f46d57c604be95318958ceb09f1be5f4a3))
(br 102
(ke 5 6 0x14e4faf6b197b1566f8bd9be5085093e62814236936af8b7)
(ke 5 8 0x15b0ca50972c689b57c5b85083e8a12e4324ad15515a4daf60eb664c506188f5ecbd))))
(br 123
(br 189
(ke 5 8 0x7c88d30cc3304b51726f8bd0b918b26c3c4c36a42d47885a89d30d814d4d50b9344234cd)
(ke 5 9 0xd7982619be3446a45eb524d8b91a926d7907d31e5c96a0f16345ab02182ac9aa0bf564558c33355f))
(br 158
(br 106
(br 189
(ke 5 7 0x16a38c358b3189285e14d42e26685f8b7135245a91a71af4d5813c43c58f)
(ke 4 5 0x197604af97a5a982b886fb0e35e57d63))
(ke 5 9 0xc30469be166bd8d6d78b32bc6f9ce2b624cc33045ec5a97a0bf15f2f67796e2f4cd))
(br 172
(br 169
(ke 4 8 0x3cdcf2c666d7917964c1aa6fb0e1bec598f)
(ke 5 11 0x34acf87387e98264c5e5812f25f4e70c137d9f1c658d5f0eb33ecb871b1e0d52dd87))
(br 102
(br 100
(ke 5 7 0x2e277829d773f46bdb15dcbdaf661caf8ef5c457cb73bca16bc304bd0df29d790ef6659f)
(br 91
(ke 5 7 0xbf3ac2344f8b197e2b6c79e633e73d7731e5ec8d15e778488458fe153244d59de2d4d5)
(ke 4 6 0x11a7997e2bc61c778e327c5e8ab)))
(br 207
(br 100
(ke 3 3 0x4c5a126257c9d)
(br 92
(ke 3 3 0x1aa608af39c354df)
(br 104
(ke 3 3 0x11a6257755491)
(br 106
(ke 5 7 0x690469362bd3509b2dc18ac083098a1848b2dc2bc45a6a26a469221792ee56c9115e5ed8f)
(ke 5 6 0x11a08d2d4f911abeb566285b982122af8628b756ce7)))))
(br 104
(ke 2 2 0x2aa5ec91)
(br 111
(ke 4 6 0x9335457c62b56bb9630499aac38628a75ec91)
(ke 5 6 0x312604bd8eb0469225785797b2446a55315e789aa3cca98629ce234911792e4b5)))))))))
(br 126
(ke 5 7 0x6f9926b464ac21beb2864ab266835ab099a718c55049b23c6497f0cd1926f866541284db)
(br 120
(br 118
(ke 5 8 0x18d18d0952dc6299ad68bfb320bf19ac682bccd6c57b55433571)
(br 100
(ke 3 2 0xcd57c3acbf)
(ke 5 6 0x334d10d12fc2aa668ad8669a24f4b730c18d57ca51192825293613a6297e634a097e2aa488b52dcd5)))
(br 102
(br 175
(ke 5 11 0xa51862dc30dad1b6aa9893020a5355710b71b6b2b1a06daaa5e5ad2f65c5a5)
(br 192
(ke 2 1 0x159564bf)
(br 210
(ke 4 9 0x7996e5b9992f67686a9b62fe5eaaa584b8959)
(br 204
(ke 5 8 0x554acb2ecf91911937c56436d555fc5fc324768db0eb2dd555ec5fd89)
(br 184
(ke 1 0 0xdf)
(ke 5 8 0x16e5e4a53b4c319236c30c5494ad786d9ad5fd7b19f15e1da29cc197e5b98955417f6c57b1c162565))))))
(ke 4 6 0x37cc1aa63dc9e86db021ee2fa9e95957cc1)))))))
(br 117
(br 109
(br 169
(br 197
(br 135
(ke 5 7 0x192232439366085298a18a4b8d60cc936bd97517b57419a2758f6255b)
(br 191
(ke 5 5 0x39e2f412e7ebce575890a12a4aeba60de54af6539bf)
(br 159
(br 83
(ke 5 7 0xb49752a4668b705b942cb9350de8cd5a4ae97515d4e4c5)
(br 91
(ke 3 2 0x19a15c5755b)
(br 77
(ke 5 6 0xae98ab48ae9926657156ccbad26689e8caad2608b48e72e2142b197a1cf56d75)
(ke 5 6 0x4d4c11192e42a4bd2e2cb866a323f49a95606f23c2d2d59972acc5))))
(br 111
(ke 5 9 0x152152668b49572bacb952334c395709b5749c8e7aea6297b026ca90428ae5198a2acfd)
(ke 4 6 0xfd2ea2accd1fa1fa4bad212eae957)))))
(br 152
(br 174
(ke 5 5 0x4e98a5099a4d93517f31ebdafe5e4b197b17b5a4fd)
(br 126
(ke 4 6 0xbd6145a5792f2c698558c58d7f13f5cc65d7b)
(ke 5 6 0x13f2f45a41dab4af66089d1ab6256917f58c5a57b0c91421922aca9634cd)))
(br 172
(ke 5 6 0x1753353523223250aba2fe9c88c86698a16e5ead21732fe5f86091eab9730c9574b1969314fd)
(br 177
(ke 5 10 0x5e4c566c3050f1be4985fb2e32e53853af65fc9b0bd97f29c0975e4624cc97ed39af6ac6b)
(br 186
(br 213
(ke 3 3 0x625692e613a3350f)
(ke 5 8 0x3d4a918a17f464cd13a1fa1fab98cd9734d5bf04e8c39fa1fac7ba63a6cd92656c3a65384e8a963d7b))
(br 96
(ke 3 3 0xcb9575a45a573)
(br 78
(ke 2 1 0x1795e557)
(br 156
(ke 3 3 0x3f5691fa6297b)
(ke 5 7 0xc4a7e27ecc86ac215c93b43b58d65d73724a9322c48225914646657b335691610c5594284c8af25a4fd)))))))))
(br 199
(br 173
(br 160
(ke 3 2 0x9c9922f4fd)
(br 178
(ke 4 4 0x17a608c53055d2fc5e97e23cc53f42dccd)
(br 189
(ke 2 1 0x19923ce7)
(ke 5 7 0x8caba575994e45a53f62c4e5816243f47eb2a9f9fa274cfaba2bac08c0a727383f42758139d57))))
(br 185
(ke 4 5 0x5642baacb2e3f5412a4bf15d2ea9c8b095d4fca7)
(br 191
(ke 4 7 0x15d6aca73166542ea98b56534ab8c098b5757b)
(ke 5 9 0x7e873b2e555752725a432eabaca5845a54d051aea61c262ba863b7acb847b56aeaf60e729d3f))))
(br 205
(br 173
(br 135
(ke 4 5 0x139152335890c1464574ab8c4b324e4c5)
(br 159
(ke 5 7 0x5097918a7387e8c55942a5410c51425f8a33f43025e941274284a916533589)
(br 111
(ke 4 5 0xba8fd4e4c09422e55d1395045c46fd7d1655d557)
(ke 5 9 0x9b58c665391712caab9412fa5ccc097919f594fd1575d4332c4a721fa1364e8c5574bf))))
(br 177
(br 213
(ke 3 4 0x26d3f09b554a0973)
(br 203
(ke 5 7 0x2b8a73346084fc573f414ed39af574575d713f14e6bc87)
(ke 5 6 0x10e23c2e49b23c9f8bf79dcf4fd731063123f58b2f62e5312aa1312fd3f05c8c569cdf26ca7)))
(br 185
(br 135
(ke 2 1 0x21cbb)
(ke 5 8 0x17b55d3108b31410e5d8438bb2fd95574b9135314a68cf9795843f56529d3f09c9572ba1fa5753129d7f))
(ke 5 8 0x5fcc0aba302a6af62ca4e4ba965314a70872ec17e538539cebd85ece765d57))))
(br 211
(br 173
(br 111
(ke 4 7 0xb294acc98a3045c8334c530c30ca9)
(ke 5 7 0xc484d9ce2d2574ac98a39c668c36648f19d0cca7eca87e9395646249c96918ac497a0fd2f56558cbf))
(br 189
(ke 4 7 0xc097530e3055d14d594b0963)
(br 177
(ke 5 7 0x17a18a5caba538bd624b2a7e1fa2ec30cb287e97e35a6f94e0b743c5f8df65d59)
(ke 4 6 0x1890a7574fd5a4bf0b743c43cb4b2e53573))))
(br 189
(ke 1 0 0xa7)
(ke 5 6 0x2bacbae6aea7e14156d872fe62d3f6ad6332e61c39d7f17f304c155cb197e584b496539d3f5cdb3))))))
(br 121
(br 102
(br 196
(br 82
(ke 3 3 0x1534fcb2a7ead955)
(ke 5 6 0x29a9f963664a9854a7e9f953153535693b446ad24fc5596f63c4fccba7eb989fab629aae89f99958cb7))
(br 203
(br 91
(ke 5 7 0x17315d5bc574c796f56c1fd53332ac97134e5dca9ac62ca136654b9aa60fa6055b08b58d3f)
(ke 5 7 0x8d2fc51ade4fc5ccbf11e5589f87f29454c4fd61163554a90871532ac9b))
(ke 5 9 0x5bcb995915558c5853f1595ccad8a92c6618b998b1632b6b891a13f2ba5bb1e1632dc58cbf5dda5)))
(br 104
(br 172
(ke 4 6 0x17d4e4244b3316314489992755d)
(br 95
(ke 5 6 0x5996656ca994d2a458d551991632a653891091574c5)
(ke 4 5 0x13f56caab124645348c9462726544e4ae93f28cc5)))
(br 99
(ke 3 3 0x5f91958c2d55d)
(br 100
(ke 5 8 0x58cf1163274bf2b21972fcb79995649d16aae82dd3f0ab1fc314bf01fd59575191532a40a954d3f4d575)
(ke 5 6 0xcc89157463d395645753f1772b24e9812b2b98ccab608d574a689d244bf)))))
(br 115
(br 104
(ke 5 7 0x232182464aa95d182348409226297e0b9a72274c50c598aaeab231632a6286289d56575)
(br 100
(br 172
(ke 5 6 0x1362cc5d87e9821a72bc608de86657369c9d5745bcba9362bcfd0c165d69)
(br 186
(ke 5 7 0x1571722e946cd8ae95763c2dc1be5c946a9b16155575771faad89513a5042fc274a354c2747e89555d95)
(ke 4 5 0x305313169f97b2de5a591)))
(br 96
(br 158
(ke 2 2 0x234ad953)
(ke 5 9 0x275590990b75d467c16524d75574950996644e48d1149a86d08d2541aca981bc8d2555d564c5))
(br 98
(br 172
(br 78
(ke 4 6 0x6f4aeae655cbb9816642a6ab9a75d45756f)
(br 186
(ke 4 5 0x1991e454d5d1692a64a8bd15d15d65d39)
(ke 5 7 0x2bc2ca57b2656cb98f2cc849b1666ca9b32ab8c09992a6332b9a723262a631657b3233654c8b1696f55d)))
(br 95
(br 192
(ke 4 4 0xb985e8beae6ab85b922274bd17730d5b)
(br 187
(ke 4 4 0x4e453aba54c2bd392445a595)
(ke 5 7 0xb48fd2721024898f27ea99572ba9884c5732b654d7515729a2b62e6abb2a5ed9f)))
(ke 5 7 0x62cc599566cbdaae33655d5b13155432ac583f9725dd53)))
(ke 4 5 0x428b508f234bf15d274b9)))))
(br 169
(br 100
(br 172
(br 126
(ke 4 5 0x2c65b85b9de14a6f8629560d6574bf)
(br 180
(ke 3 2 0x779862dccd)
(br 174
(ke 5 8 0x30c558b73349a8d3af25dcbfb8234e67519274664c50ef0ef334334df31e2ae58cc38c52fd97)
(ke 3 3 0xcd55d191794d575))))
(br 186
(br 177
(ke 4 6 0x7199a8c8c310e2fc628fd)
(br 187
(ke 5 7 0x232314274628d798b1f45ea6a35a1726bcb56a535055b5ebd8bd57438d69)
(br 197
(ke 5 6 0x21cd78fed584647f6fcab1bf43c7f35624cb70ef12656cc3)
(ke 4 7 0x31e3bc8c99a3b44e85e58d1da9a83595b12655cfd))))
(br 200
(br 177
(ke 3 2 0x872fc2fcb7)
(ke 5 7 0xde99918b2ae7e8abb1a5ec07f0d67a97e11a2f5312a4618ab087186cb8cb96e2ee6557b33569))
(ke 5 7 0x3f498a7e152c6a7e156bc9714fd990b761cbd99a0cd3f427ecb8fd2dd63))))
(br 91
(ke 5 9 0x6085f85397f58c1e41f4a726d630a709d6257543c62cbaa7e16318962cbd94e618b493f56ccd)
(br 85
(br 118
(ke 5 8 0x13d3229c9591733341bed584a9c63125eccd5d417eba8a13f4bd9ab0a762c5ec5ed8b5d4cd17756569)
(ke 4 4 0x2b260ad23345655d0c519a4d575))
(br 94
(ke 4 6 0x62922274608bd90f17e668cb8933bcc3)
(br 82
(ke 5 8 0x9c93d0cd334c543c6fb2232e5fac60d619a5395b5d4c30fd163032eab98a66b32618274c35d559)
(br 67
(ke 4 5 0x3bd5932e7788d152668b5)
(br 76
(ke 2 1 0x618bf)
(br 97
(br 102
(ke 5 7 0x235591de11e2fd972aebd9191591d75ed0f1592fca709d32e4095b)
(ke 5 6 0x5d4c528c56451b2e56cc51222a44e8b52fc13a58cbf0629daba83155d564d1))
(ke 3 3 0xd14f4c129c2a4c7)))))))))
(br 187
(br 97
(br 102
(br 173
(ke 2 1 0x5b8bf)
(ke 5 8 0xaa9752b2b7b325d58b1755ed690c505295206729cc50bf2dd5558c11a5b837ccbb16acaba17b5754d))
(br 172
(ke 5 6 0x58c9d192688bd2442745798aae8c58c15a42f4628c595b37d39)
(ke 5 7 0x5f8b4af64e4b497eaa8b1aba1710a55ed550c95757509c9752fd5b)))
(br 91
(br 172
(ke 5 6 0x31619ab18335691693f4cbac65a460aba04e98a319b5664c9)
(br 173
(ke 1 0 0xbf)
(ke 5 8 0x5a4bf5ed692de2f6ba8c39752dec5aaa29ab099a09d2fc17e1367798b335550cd04e99a5757b534c9)))
(br 172
(ke 4 6 0x1993f44e97aae9922ea574cd18716932573)
(ke 5 6 0xcd17b5d4bd98933462d755a41a51e4c8ad2a686456909d2aaae8aa95d5d4c9))))
(ke 0 0 0x0))))))
(br 122
(br 177
(br 197
(br 109
(br 126
(ke 5 7 0x142282538df04c97a2dc625692a65e9420712ecb123c5a4c9)
(br 102
(ke 4 6 0x57ca10de4d85494e11e2d2af8df34c57cb7)
(ke 5 9 0x9eb063e4d385ecdf54caf8afafa1bec4ad25485082be4e97a2e49b15f0bd284a90a12dc2b457cbd34d39)))
(br 105
(ke 5 7 0x10a63467c9b0b7324619762b24dabe1922dd531752b25bcf3)
(ke 5 10 0xaca2e0a0b126f97b2723c45a8f706f3349b57cc305a468abe618c91aa5d8669e611a334334c3192354b7)))
(br 152
(br 109
(ke 5 6 0x66af61692f4d316e1695045a5530925f9810f2589fa1895a4a9)
(ke 4 4 0x3cccd26c699864d9364996a5ecc337c5ecb7))
(br 80
(br 215
(ke 5 9 0x6d8d31be30d530832dc18336cb7504bb823c7b8cb9524e4b4b22604c29061752d20de638976446b36d5f)
(br 224
(br 194
(ke 2 2 0x2beb4959)
(br 203
(ke 4 7 0xa0aa64f4a09b62d2b88b8b3619aac97b)
(ke 5 7 0x2d2505a30cd5658d2e21b69e9411576043327e9575f4604b493956591)))
(br 109
(br 191
(ke 2 1 0xac953)
(ke 5 6 0x54d3f1534f4a90af97a18168dad4e411e69869abe66b06a09625f4505ad0b4a8257d8919154cfd))
(ke 4 6 0x57cd32ec5dd5b30ca98aca2e17656cb7))))
(br 71
(br 215
(ke 5 7 0x15f1da5d9531e633661830d5f5ec27457ca90419a357cab95334cdb)
(br 194
(ke 3 2 0xcd9fa6da723f553)
(br 200
(br 77
(ke 4 6 0x1623b469b025a47e8b119a6d8d5)
(ke 5 6 0x798d5abe66d8d2725a42f4fd36c2d2af9535ec69c8b99b16f2fa5a55f1575eda3))
(ke 5 6 0x2faaf8b71a72ec65c65d691973f4db0f315957d9730c3f4db66c2d26d830d5365d7b))))
(ke 4 5 0x2be0de2a49757cdb06b30c36cb7)))))
(br 156
(br 109
(br 80
(br 172
(ke 3 2 0x6927457cbd)
(ke 5 7 0x17b2be186b48ba96954cfd31622d6967cbdb3a6044e8c0aeaaf8b4aa65e82a6b49a52f557))
(br 53
(br 197
(ke 4 5 0x8734c4b89723c559361bcbd)
(ke 5 9 0x1fa2ac40abe5ec5a4bd2a6548b48bd25412e5e9320c32a65e93a04db222a4a097a528ad))
(br 71
(ke 5 7 0x14167cb0b065642cace8c0af6ab8cd9ab14e136c1aa60bd5a434c3caca5644fc4e85c8ad09d2f4d357d8b)
(ke 4 4 0x2d234425c3797a21c6f9a627cb9))))
(br 111
(ke 5 6 0x54a7a27a5c84f4b527415728d8b2b4c30bf1691995d45f986564ed)
(br 99
(ke 3 3 0xc795f0bd5645ecd1)
(br 118
(ke 3 3 0x2b2255691595d58b)
(ke 5 8 0x3ccc598f54c2855b1f21533cd8b0b493d62cbd2b26985e84793a09357c5a55934cc3)))))
(br 159
(br 197
(br 109
(br 126
(ke 5 6 0x648a3504bd5d4ad95f15b04ba825e858abe2c4cd17a17a698b754d69)
(br 186
(ke 3 3 0x32e55c69953)
(br 84
(ke 4 8 0xc96558d2f4569a6a984fabe2c47cad20b15a581)
(ke 5 7 0x34c23d5334ccb834d5326d693342d217a5c49b34a6682dd696055f))))
(ke 5 8 0x5d9a645c2d2324bb354498df1924d8d316eaf869834ccd5a434d751de2dd53))
(br 152
(ke 5 7 0x36d8d0bf2c5733345499736d690635975a5710b4b06548b985eb067e8548d3334db1732ed57)
(br 192
(ke 5 7 0x2ed5f3c457ccd1be34c5a45a5730af91e2ae306af942669b615f6755b)
(br 207
(br 173
(ke 5 6 0x6d9fab495f2ea2ea798b734c5a4d51412e25d43f56536d9d)
(ke 5 7 0x7999b15f57ccd594ab976136cdb060a695f5a4a90b9abe16eb499a306306af85a464b06b29613f4db))
(br 173
(ke 3 3 0x5d4789691711975a4a1)
(ke 5 8 0x3347e8c1b1ab296f1535d4b08d580a12b59754cdb5a429a1995a4fd1691face9b62ed73))))))
(br 180
(br 197
(br 109
(br 126
(ke 5 7 0xcd183332ab91ecf9532c55723c2a4c963cbf8588ad37c504a11922b4d31526155f)
(br 84
(br 169
(ke 5 5 0x4d8c3624df65c9f0df6fced2c4bd15727c34d4d63c55d5f)
(ke 5 6 0x30e3dc698bdb121be63d5713d2ae34d5f0c19be57d5b))
(ke 5 7 0x5ec5ec8f312a98619be29c63c8734c142438ab1ab23c2849f57c34cb7)))
(br 102
(br 172
(ke 5 8 0xc38af2dd772a62bc798b70792ecef0ab186af863cab08f3ccaf8af8792a6618538952dcd3)
(br 169
(ke 5 8 0x5b8c32ea1e49b3bc26cd30d357c2dc77b1e1561752ac9b17530cdf)
(ke 5 7 0x56c60caf9da63ced5ecc3116769561de2dcf317b1a66482acd31eec7a9a0c930d57)))
(br 111
(ke 4 9 0x172162234c3156be86195324cb50b1344768d5)
(br 106
(ke 3 2 0x3063dc30d3d)
(br 97
(ke 4 6 0xad952c19532be1ee3bc5788f34423cb5)
(ke 5 8 0x60cc79592dc2b264abe6985a8a69a2798a98578ab9522acc93bc254ed))))))
(br 152
(br 172
(ke 3 3 0x698fd0db3243f4bd)
(ke 5 9 0xef1bed58779366fb3a2dcc799abd957054d83324d31830b10b731e668d354c54c54cbd2a4db))
(br 80
(br 173
(ke 5 9 0x18f1b660c698fd1535d43cc1ec498c9674d357c674669b6cf86d8c1b7e1b6c795f60434d59)
(br 172
(ke 3 3 0xb9ae6619dedd953)
(br 171
(ke 3 4 0x6999730ccfb065ccdb)
(br 169
(ke 5 7 0x6adbb1ab054b5665ccd04a9fa11630ecb8d32a4db65430d773b4334d50bb99a6f8d30d336d7b)
(br 160
(ke 1 0 0x15f)
(ke 5 9 0x618b75ec5d834cb989f254558db0db2f461af6668c89730c4ae66d81a6c489f36c60cc31915dd7b2a54d))))))
(br 71
(br 169
(ke 4 5 0x2ac5f9526d8cd1fa6d9a61debd959)
(ke 5 8 0x54868d5f6ac2dc31e6d8d532a2be34d8f17e26cdb67d4d14d30d7b))
(br 53
(br 206
(br 173
(ke 4 7 0x1fa54cc793631254cc795257c67d7b05e9522bcd3)
(br 189
(ke 5 6 0x334d3324618db36cc7977177324a95343563557718636d53)
(ke 5 5 0x799772a61533f45faa657ca936c61c5d5771535cdab)))
(ke 2 1 0xbd8db))
(br 224
(ke 4 7 0xbbb1e66a9abd8549b656465d53)
(br 206
(ke 5 9 0xa90ab15263aa6768a996ebd8bd95330c2be61ab6668335772a63e4b89aa1363f463cbd9532a4db)
(ke 3 3 0xdb19aa6af619565d53))))))))
(br 109
(br 126
(br 100
(ke 4 5 0x61dc76645493e57c5d4bf)
(ke 5 7 0x2841425f9351525f8bb2742fc5098b5d4b10595c11592eaa997e2a6af82849b5fcbd))
(br 84
(ke 5 6 0x5858366d8b5c4caaf654cafaea062d8f65d7517557d81)
(ke 4 7 0x604ba8c962d5f30c23cdf13629c57c870bd63cd3)))
(br 97
(br 175
(ke 4 6 0xc0af65c44e866b02316699e230256575)
(ke 5 9 0x1e20cd27d7b17b1a62f67b97b3162ecef0c934ccd0f71a211e699e2c18316cb82eda53167797b60d75))
(ke 4 6 0x67cc598718ebd8ef1da5ed7557ccd15337c9f)))))))
(br 152
(br 109
(br 126
(br 169
(br 180
(br 94
(ke 4 5 0x1bc8704bb1ede99116369c65c974fc9b)
(ke 5 6 0x4a8ad17e4db0a76875304654a907158507d6549b2c419562cc899726cc5))
(ke 4 6 0x1525e85fab255c2fe614a15742fc6453f5cc5e57b))
(br 171
(br 189
(ke 3 5 0x19b26d75366684ca983)
(br 177
(ke 2 1 0xcd959)
(br 185
(ke 3 3 0x60cbab3633591)
(br 205
(ke 4 6 0x9a89b19a2fe5eb7a64575)
(ke 5 8 0x32e314608cb93e14e66b1e32acb8cab16376c88c8b1ab4827d695fc5a4bf9955d583)))))
(ke 5 8 0x2ea1622fc5645ea825f8df27ecd82f59f2b24fcbfb06b18cd8acae65ed5d)))
(br 102
(br 91
(ke 1 0 0x10f)
(br 105
(br 189
(ke 3 3 0x1be4788354c54da7)
(ke 5 9 0xcba7e27e27ecbad20b129cb4aa66f863453aa69f90f58c11e9fb0631660d57055a7e29d73))
(br 98
(ke 5 8 0x554aab32ab8aa9595d49f8ee8a98813b5690812f6ae8aba1e17b5a4ab)
(br 84
(ke 5 7 0x3258d54d7b1be2ac5d634aaad215337c8793f58c5c414acdaf60ba5ed832a6ab94d)
(ke 5 7 0x1635d4b88abaca2cab48c7aba13a3dd4d5ec5c4bd9570df58c63c285895a553)))))
(br 96
(br 171
(br 98
(ke 2 2 0x136ae8ed)
(br 105
(ke 3 3 0xe713a13ac18bd)
(br 154
(ke 5 8 0x5d4b297318d5fcc5aea13eb98b9aba5959b0b989b66d7b02b56563553)
(ke 4 7 0x1c63dcc18a9ad2186ba95a32abd84e94a2f4a9))))
(br 169
(ke 5 10 0x15ab29632e216e04537c932b42b46d12a6987698ab48b48e316960d7b0499352b46297b17a38d5d)
(ke 5 6 0x1991635ecac97317aac97b5a49f8cd8ad1632e6628cdaf62f55d)))
(br 84
(ke 5 8 0xbd8bd54c62ad20c498aaa8be8c55a443cbd58c27cbd8c6ad2569922745a4c51752f557)
(ke 5 8 0x17d17f33661ae662862ac61f2bd85ecc554c5f42aecda6a186bd8619a6648bd)))))
(br 115
(br 197
(br 174
(br 81
(ke 1 0 0xc9)
(br 67
(ke 3 4 0x2a6d39532f45a8c9)
(ke 5 9 0x2ee1e4429fa11a5fcb49226287e9723243f4bd16f2a637e2b2d389f2ca2d4c509b32495)))
(br 180
(ke 5 7 0x568b1304d31592fa628ab8c1aa65a860d531be162b78af2ea5c8c156418f2bd590acaae4d953314fd)
(ke 5 7 0x2e21a678b06162608fd0bc9a6665590ad1832f43158f5d557)))
(br 169
(ke 5 7 0x1be4fcc198f26dab5a42ac26d3f634ab8d58629fa1822f466cc55655d)
(br 171
(ke 4 5 0x3bcbb09b3f467cd3175314c18c32ed73)
(ke 5 9 0x27e1a5564aaade34a3f45649ab36336ac8c32ee5d82d4c52ad5d0c553573))))
(br 113
(br 169
(br 172
(ke 2 1 0x15d66ccd)
(br 102
(ke 5 10 0x4d8d31bb634b28b89369f95d2acc78ef10e2ee136cd93e0ae9566f98f18727d7b)
(ke 3 3 0x5893664ad20ef30583)))
(ke 5 7 0x6fac666c55819266aaa0df334ba93eaaa2ebd830eb48af2ad8302bd632ec4fd731555ecb7))
(br 111
(br 169
(br 172
(ke 4 5 0x2ae648c515d3342acd3334574c55a42acfd)
(br 102
(br 97
(ke 3 4 0x9b22d632f655c34d5d)
(ke 5 10 0x26c14e4d8a134c634a91dab48fd2f6574ab02c654ad2889620d32ac1a62ac4f8fe2ba1eca726cc9))
(ke 2 2 0x16a3f591)))
(br 139
(ke 5 7 0xb497b0bf19aae8b4ab2324618cc94aaa9412b22c563)
(ke 5 7 0xab3358b2fc66866986156baaf65045754d048b162ad59)))
(br 105
(br 189
(ke 4 5 0x779a70f154cc30c945c54cb7)
(br 121
(ke 5 6 0xa987798b54ccd5a417e5743355967d630cd2ba58d3f)
(ke 5 7 0x11ec5ade37610ec58e588f7bd8b55cef30c2dc3358b1833251718b05e8439924d8ab0ae8cd62cc33bd53)))
(br 120
(br 118
(ke 5 6 0x6b4c32a6cc8cf97f625632ee5ed5515730c5ec4daa6b494d)
(ke 5 6 0x9b1765b8ab93e2de5a4aead2594bd97555c5ec60d5754cc3))
(br 123
(ke 2 2 0x1ec5d969)
(br 118
(br 166
(ke 0 0 0x0)
(br 171
(ke 4 5 0x5d89d18b54c62826d535ecc3)
(br 180
(br 170
(br 197
(ke 4 5 0xcc98663ca98bb85baa67797b)
(ke 5 6 0x6257b674608bdb0ebb8c184db76a982fd7b58c6246258305f98f2ad7b0ab54dab))
(ke 5 10 0x62cc318661d8b3266957709b1872ad530bf6ac6353f0ef31ebd963))
(ke 5 6 0x67cc18bb850b1230d77306bdb1a17f6349faa633e3f559))))
(br 189
(ke 5 5 0x2aa16e1ed532ba4699960db30c1aae528a9983324c3)
(br 169
(ke 4 8 0x4f977574c39693ccbf26c5b855d8b1575a4c3)
(ke 5 8 0x60c61cc19e615909f55cbb0b4b3216e26d6f332b495529a11aae8ba96f28d7762cc3)))))))))))
(br 172
(br 102
(br 177
(br 109
(br 135
(ke 4 3 0x32ec1a3234e6994a5e91e2dcfd)
(br 111
(ke 5 9 0x15718e34cc30c51fa34cb11720d356c5a4f7171102c19362743f4a51830c9162162b4b4e294a7)
(ke 5 7 0x63af262c62aaeaf8af9fa10e31c5bb3e19f2ae3f4d330c8c8c52be2beb48c72848f)))
(br 91
(ke 3 4 0xd32be5d8c31a556ced)
(br 175
(ke 4 4 0x1c65d95d37c37d8b1693b4c3)
(br 139
(ke 5 6 0x56cc50f33b4698f362d9f037cd362d690bc97e3825e43258b37cfd)
(ke 5 10 0xae85a48d142162c19775a4df0df55cc518334c7b9861862fc6382fc618b167c60d6f34cf3)))))
(br 171
(br 109
(br 126
(ke 3 4 0x575533064d8a7)
(ke 5 8 0x9f3dcc197508b1822a6de854d69644c784fabe6285389b1866f8a710ec18c5b1e57cd3))
(br 97
(ke 5 7 0x1a27b9810cd9eeae9750f7332779deb889f5d4ed04fb82cc9761ee1decc84daeac5b0609b3bd53)
(ke 4 6 0xfd37c778e309b0f762d5f1830d53163bcf72ec9f)))
(br 180
(br 173
(br 121
(ke 3 2 0x34ecfb022c58f)
(br 113
(ke 1 0 0x155)
(br 118
(ke 3 4 0x33aaf8b72a62be2dcc3)
(ke 5 7 0x9b1626f4c319754c1864da2e618b136c6193616257b4e1b662b825c4cc93e57cdf))))
(br 197
(br 203
(br 187
(ke 3 3 0x1e164c55b3215663d75)
(ke 5 7 0x2de2dcab3cc30c55abe33261d5337e4f9a72a63326f95f36c3cc5b98718f54c9b))
(br 60
(br 123
(ke 4 6 0xa68db14226cc306a9366d8ab57c5bcf3)
(br 119
(ke 4 5 0x5bcaf986177665831e632661d53)
(ke 5 8 0x2ac588c516eb787e8a736cab34d532be30c30c55ade2eac18a99b66f8332619533145dda517157ced)))
(br 123
(ke 3 5 0x136618ab1b6af8f3)
(br 47
(ke 5 8 0xca8e0b221e634d832a65dcef0c337c6db3222e54d870a99de46575)
(ke 4 4 0x57cdb54d5f1de618cc8a737c664f3)))))
(br 169
(ke 4 4 0x17719d64d87675730fd60cdb0db9936ed97)
(ke 5 8 0x1875dcab0ab0cb9da18a77986c1834c77ade18a2ee5dae67987ba321eed98d31423f430cc55ccdb))))
(br 174
(br 169
(ke 5 5 0x19726c34cf30649fa6f865c5bb16778558db0db5e4e3)
(br 197
(ke 5 8 0xc930d5f1566f8af9a62be3ccd505b8c3176bb8519e6778618f33dc2e21fabc98157c878cb9465fcdb)
(ke 5 6 0x8b90f2e4bf9b61923bd77077b3636cc30a334a65cf3)))
(br 186
(ke 5 8 0xe598b17760ccc8bd1a61926f9fa0bd62cef54c1debb8778d354cc31531834642a64d9fa34cdb)
(ke 3 3 0x2ee5b863b3218b604c3))))))
(br 97
(br 156
(br 105
(ke 5 5 0x5a457491316cbaa67797a17a4a95f306ab87798e43c9d)
(br 109
(ke 5 8 0x1727684d84e9426084daae5f46393a584284c12f460c5d8ed2ba368f2274274c18bb55c5198a1da31cb7)
(br 115
(ke 5 9 0x15f09d56c33e275832ea6f88b66c5d4ccab61de5d82ec912bcc5)
(br 118
(ke 4 7 0x1722ee254971562fd5f3445b85c83c922344c5)
(ke 5 7 0x1765e8f305d97aaf82755f37c5f5773324e89b336cbaba56c62ca99de3ccc5)))))
(br 96
(br 180
(br 118
(ke 5 7 0x173285535bd770f2c28d12e2afb1656c284db0db091344b7)
(ke 5 10 0xc595f2a6699de1de68877857d5d3065bc9b3bc574ce9ee2be9e97762cd50d512a2ba2f55f36c37d5b))
(br 174
(br 109
(ke 4 6 0x1464e84e98e316284d557ca9aae25457cbd)
(ke 5 7 0xabb160a1354639ee15f3bcd31630f755d5f2ee1ee4eb166f8c58ab0af2ece7))
(br 171
(br 204
(ke 4 3 0x284db2f4469a61832ecef)
(br 210
(ke 4 5 0x26a36c9d0e72f462ced17a9a8c199d5c575)
(ke 5 5 0x54d8b0bd26c39cbb316778cd9be13a73b022ea2846986757557cdb)))
(ke 5 7 0x2f413a6fac618e2a6199274df43c1b63067795336c53a6a878bd3b575))))
(br 174
(br 78
(br 197
(ke 5 8 0x3998a738c937e358a31726f8ab86b1533bc799aa0d337c27cc536c0a155cd53dc39c518f31b63dcd1)
(ke 5 6 0xcb9becd8cd9ee3ccd51de2f273ae60d337c62863ae66d8314df0ddb2e55869cdf36d53))
(ke 5 7 0x11ec586715e778cd96f3cc62cef34cc5126778b318a3ccd10358a362cdf153069ad23cc6fb1658cd5))
(ke 0 0 0x0))))
(br 87
(br 115
(br 174
(ke 5 7 0x176ce85bc5bcab63cb298a3545bcab176bb8bb97f69d8b)
(br 156
(ke 4 5 0x6997767cc556c2b662b262b636e664c51852ed73)
(ke 5 7 0xc998f1995bd8b062b16b9834ec59921bd2cac79833155b055ae636645ade2ac2ad7762c24cc199f56cc1)))
(br 139
(ke 4 6 0x2de589221fab198305a4c93f55b37c2acd3)
(ke 5 7 0x2d2182778fd0ab13a574ab3bc574ab62c769aa1563f46a956dd95b38c332c58fd37d77)))
(br 126
(br 113
(ke 3 3 0x2a6304738bd)
(br 115
(br 173
(ke 3 4 0x11e698c55a461575)
(ke 5 8 0xb7857c932ed8b33616937c810699a63cade37cab176c5855982ae85d86098a34d73))
(ke 4 5 0x9b1da27c9b16956cc915d2acdf)))
(br 156
(br 105
(ke 4 5 0x176b19830c55ccdb0e756c37d8b)
(br 175
(ke 5 7 0x1da56cc591e17a5085098a6d8e3066d9f5d460867c9d56ce7)
(ke 5 6 0x1be39d5b2dcdb1c637c56c56cc52e673b4a15b39c56cd10e737d97)))
(br 174
(br 78
(ke 5 6 0x1a20b1aa66f9b63dc62cc955c4a98a4d8ab8cbaa65ccdb18b2ece7)
(br 98
(ke 4 4 0x37c62c9f156609ce09f37cdb)
(ke 5 8 0xc585d87189aaa626cc10c1304af9762de79836cd337d8b050abe7b8d295f58cd5)))
(br 96
(br 118
(ke 5 8 0xbb156c18b713687b4631cbbaee31c62ae626c26caf92eb48b4ade0738509b662d355d557)
(ke 5 9 0x6d2d2097135154d54f456cf762d9d15626cbb9aa468738a55d436cb185f4db5d49d))
(ke 0 0 0x0))))))))
(br 177
(br 102
(br 170
(br 109
(br 91
(ke 2 1 0x60d0f)
(br 105
(ke 4 5 0x4dabe4388f14e13630cdf)
(ke 5 8 0x15218a508bb0c50c537ca70c318aaf83066f863b125097560c174a914a55c5eabe43c9b)))
(br 118
(br 189
(br 97
(ke 5 9 0xcb8b49be2ddaf33ec199b17557c3b667ceab0665d7715f15e5d95b)
(ke 5 9 0x204bf1c604b23462583336169254d526c2bcbf8f68b95f2fe2dcc18a71c637c9b0b71ed53))
(br 169
(ke 4 6 0x53b126f8c6abe31c9b15f32e618b7)
(br 214
(ke 5 7 0xc689b45d8916e18d60cf3336136152c684d95b2dcbaaee33618d6449b1765d55f)
(ke 5 7 0x3145b986cc8b4aee6348d6651733630c664b76246355f))))
(br 91
(ke 4 6 0x60c5388b1e626c5dc79ab616f3cc2bd771ad57cbb)
(br 121
(ke 3 2 0x52936d98d3)
(ke 5 8 0x648a50bdb665dd5b17e649be61857c6999214a0c311a4d9926fa2e36610e6497a18631a62495095324d5)))))
(br 169
(br 109
(br 83
(ke 3 2 0x464e326d5d284df)
(br 91
(ke 3 5 0x2be4fcc387ea1ec1997)
(br 97
(ke 3 3 0x11e57c5096937d83)
(ke 5 8 0x17957ccb88f06fb0610f6acaf8d64395f0de4fcbf9c62f223caf8df65c9b07b0c195f26ccb90e37cd3))))
(br 77
(br 113
(ke 3 4 0xc72f637c4399b)
(ke 5 6 0x57c7985f8c716e6a97b30cbf860cc357c5a4bf3b460c60c7b3247b2c4528fe040b16c198629cdf))
(ke 5 7 0x1a60a130cdf17e458478648f6bf94e37c5f830ced2dd7b)))
(br 171
(br 109
(br 175
(ke 4 5 0x4789514a31a4daca1a362d69)
(ke 5 8 0x2ca31462c37c9b17b284bf936378bb04d9be28426d3f0de53867cfd21d83))
(ke 5 6 0x1692f66295f3b5830cfb06b88bd8bd864b16af8c55942caaf85996537d9b))
(br 159
(br 121
(br 180
(ke 4 4 0x62565312698699b60b156cb7)
(ke 5 8 0x5a9651525f89b16a2cc6db122b636c649a60fe122b28b289b2d4b705b97636d8d))
(br 139
(ke 5 7 0x5b9aa6faca38c7685a95d31ab8866cb29fa6d86a860d5b382c48ad8db59569)
(br 109
(br 83
(ke 3 3 0x66c7eabac4965)
(ke 5 9 0x3dd691a73f4b1306d39655a4af98d37c0b92be3d91e6981bc7e93622c8717618343cb7))
(ke 1 0 0x15f))))
(br 121
(ke 1 0 0xd3)
(br 175
(ke 5 6 0xed20476876af63dc3b4df30c23c69869b1618d5c45c591284db)
(ke 4 5 0x142cc97b26c879b6c186db3618336cb7)))))))
(br 87
(br 97
(ke 5 7 0xc53b47b9760bf1eeaaaf616e508bf1a7314df1e21be8bab61a20c556ced0234ca97ead9be2ed77)
(ke 3 2 0x3255b3b517))
(br 97
(br 109
(br 156
(br 175
(ke 5 8 0xa52f4768cd9263dc9b2e61eed18b297d33e5ecb4850972c5981)
(ke 5 7 0x16e17b2ae4e8554ed2a4bf2f64e8bd95a1a65c82fca93b43b455d7d2ba629be0a9af6548b71573157f))
(br 96
(br 111
(br 77
(ke 5 8 0x15aa993d60c60ced0bdaae4e857d573dcad8a99955543dca5)
(ke 5 8 0x15a8c942698a924c4b854cad23c5283026995f2849d0459a6284b9))
(ke 4 6 0x3b5752d2c189e9eeaf8af8b723c60d0f))
(br 84
(br 192
(ke 2 1 0xb493d)
(br 111
(ke 5 7 0x9d0a11831f42fc368fa50aea768a997b54d953b4bead2274c50c929418a5a49b10f22cb9)
(ke 5 7 0x1722a6bf82f4f757c314c1a1ea99952fced10f1f42fcb90bf57d69)))
(ke 3 2 0xcd99737d53))))
(br 111
(br 123
(ke 4 4 0xf6af8b79a72f6d986f62d7d57c9b)
(br 158
(ke 5 7 0x19f0de5ec35b060dead862d971835eda70b48c1afac58c69752955f)
(br 173
(ke 4 4 0xbf16a2a4bf5dc1925f8db9a75f583)
(ke 5 6 0x9b2d44689b3044595a27457ca096f5f416aba9392ba0aa89d1ad835ecbf))))
(br 106
(ke 5 7 0x1693b42e25b95aaa93a2e29e88b2fcf116f05d9812749b2955f17e7b8352af9814f55d)
(br 105
(ke 4 6 0x192c595b5bcaf84389523c2dcbf)
(ke 5 7 0x15b23cbb3b44e93a2a47890e57c629daba85b88f0a93144597e2c462cf7)))))
(br 109
(br 96
(ke 5 12 0x33634c5a48c95a14abe98d594a995d0d52a61e4ed23c2dc7d0d33145749e8b49da54ca1)
(br 156
(ke 4 7 0x17a4e8bd1a62dc5497e18e11e5494217d284c5)
(br 84
(br 192
(ke 2 2 0x2d256989)
(br 198
(ke 4 4 0x5a4ed1a6c5a82294274a1)
(ke 5 7 0x5e8ed07d0f72f58932ac4995284ed5a42f450b5a0cfad243d415f42b417ecd9415d53d)))
(ke 4 5 0x54d5f18a2f59b18117ac497d))))
(br 123
(ke 4 4 0x354574bb316698bf0d12ecf3)
(br 111
(ke 4 6 0xfd2f250ab618c9b1165f87b)
(br 95
(ke 4 4 0x1aa2845d89b09cb825e4ed)
(ke 5 9 0x4d8af8588fe31cb326cad92645ce304d95b38c588608d51a69e96e16e34c11e4fcd30d15d4951624f4f3))))))))
(br 174
(br 100
(br 119
(ke 5 6 0xb71862f42dc618b76ac5eaa64d82f4cc936c58554b709d30cbb)
(ke 5 9 0x156464ab2f6a995335ebd9be2dc67c38d7557c38cd5055b327e829d7b186356664ba8f6788f3))
(br 121
(ke 3 2 0x316778bb3bcb7)
(ke 5 7 0x7b15531661848ab654caf2ea6ecd585d5555eca99de04daa613656cb715338c5ecab3558f)))
(br 180
(br 169
(br 189
(ke 5 7 0xce95629d9133a71b0e376d586f8cab0660838cca992316142eeb6ace868b7a76aea2ea65cc3)
(ke 5 6 0x64c26c76956dd83bd9d5d426cb76ac61c13eba9be102649be624df2ea7695630d8b))
(br 197
(ke 5 8 0xba9de30eb898f17b3b418677a9a0ba9da30d7b29a6f8b88c3a9a7995f)
(br 189
(br 175
(ke 0 0 0x0)
(br 176
(ke 4 6 0x6f4de95633e61987356a6975)
(br 170
(br 186
(ke 2 2 0x3725e8c3)
(br 97
(ke 3 2 0xde8d65f8c1)
(ke 5 7 0x4f8dd956768d53b48b98337dbb3b4c4956675ab0c1b2a63cd9b0e0b732437cab1c1355bd)))
(ke 4 6 0x376ce9860e3644ab19d2dcaf0c795664587))))
(ke 4 5 0x1a32aa1565f96ed199960dab))))
(br 186
(ke 5 8 0x17a1ab5ecab18660ced05e936bd8c307b136778dab1276826d5538d53)
(ke 4 6 0x6057b0ed2ac6357b3065baaa5845555b))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube3_ : ClosedState 279 (0x14800b00000000000000000000000000000000, 0xaea003400000000000000000000000000000000) :=
(br 159
(br 120
(br 121
(br 162
(ke 5 7 0x2b4578bc99a2e656da51a52e6628b1b663226b56363cb88c7ae62ea18f6ad9154d6d)
(br 117
(ke 5 6 0x16d60d83335872c619218a66ae6ae85f93515ec18bf189334c503349f165324bf5b55b)
(br 107
(ke 5 8 0x1692ca6045756b02c5532d26596b5b467d6d2d25897504e8b55b4ae97e3022f2b499aad8cd826ccd5a563)
(ke 5 7 0x183183574658ccb86b695d16d18756d9f15d18f312adad2668594ae8698b75a4cd16d2d563))))
(br 139
(br 107
(ke 5 8 0x2c617e2da5b49b2c59116d5d553026d8760c5b57556c1aa5faba0bf26c2da4d9922c456cb70b734ccd)
(br 95
(ke 4 5 0xb75b4ab136668d30f51575b45745b563514d5)
(ke 5 6 0x1924d98b2dd8b2a655862cb72341692ad53324cd18f19a2bcb1)))
(br 169
(br 106
(ke 5 7 0xbf3d435c32225cd72c56d16d13632c55b222b4b151466464465b22ccada2f2a2989173574cd)
(ke 5 6 0x1eac19fa5f95d0b4962b69ae64869ada1b96e34c9b1562d258c2accb3b4cd))
(br 85
(ke 3 2 0x335833555d)
(br 181
(ke 5 7 0xae91a668ae97e758cd3245a58b55c3226aada30eae9ae1d62ae669da19a3d41aeb6aba58cb7)
(ke 5 6 0x35c669963d44d832ccd2bc3342fd6d3026bab60d29ae32c6256956d63))))))
(br 135
(br 118
(br 117
(ke 5 8 0x2da2accd1570b093e6087f2ac5f8790b927c306b68b6972a08b49425481a569314db)
(ke 5 7 0x9d2dcc79532e4a90b9314db5145ac3144f8518c507927d6d36c18b36d6d2accd))
(br 117
(br 109
(br 98
(ke 4 5 0x2d655d8b13ac496556cb982b647b1259583)
(ke 5 7 0x2c2608bd4d42b6668c597ac48ab95b26c1fc54972b583244db1ead8c7ae617230456ccd60d6d))
(ke 2 2 0x2da2acbf))
(ke 0 0 0x0)))
(br 160
(br 162
(br 105
(ke 5 7 0x22e2e62daad9e60a92e4274f536d532b6366b98c2ada5bc36cc5ace5c4d5)
(br 182
(ke 5 7 0x2a65f9ea342798eb15b2a66b8274d515a2a4db0db1aa5c8ba8bf1b61532b65f952354ed)
(ke 4 8 0x16e17954c5f9da5cca92ce6d85e456d6f2dda5)))
(br 156
(ke 5 5 0xc1ab636c2b45e9a61b67586d85bb06c79d634cdb56d6d)
(br 180
(br 105
(ke 4 5 0xf523ac1967324b50f72f42f4db)
(br 91
(ke 3 4 0x33e7693116a0bf2d4d7)
(ke 5 8 0x1b617e76ab60ed36d971533251d0c94c4a90b91d635c36cc90bf3b43cc5d5532d56d)))
(ke 4 8 0x4f97e5c8d336cb5952ab8698b698b2a553))))
(br 180
(br 105
(br 121
(br 100
(ke 4 6 0x1766698d2d426ccd3d45753132a15b2c56d)
(br 109
(ke 5 7 0xb895260c56ccd0ad66c0fe66ae6cf82a4ad98a0c52a5831533349b)
(br 91
(ke 4 6 0x54ccb2c622dbb17634a162b6858ccd6255b)
(ke 5 6 0xc7b3e1bc58c9366cbf63c6f4758f624930b18de66ab630628ac795608eab61aec7926334b1))))
(br 109
(br 122
(ke 5 8 0x54c8506916d54cabb365cc23c5bb1616eada3a0c95b54d2a4136a98a997a594cd)
(br 77
(ke 5 8 0x18a2a6c58bd1531532c4cd0cb88eaaec5b362a63dd8b2da6246055d4745753160c5155b)
(ke 5 7 0xa98c1b3e24c508953040a9474df2e42e54531e47b068e847aa60df22cb10459be225893358b)))
(ke 5 7 0x19a62c6b84d99a3d4c915b2dd5303358f306306334c92c517)))
(br 100
(br 126
(br 117
(ke 3 2 0x2ad632cccd)
(br 111
(ke 5 7 0x2ae162b684dac63063b6b69368e8b69953342b5630c893623a518cd62d53)
(ke 4 4 0x871722bc58ccd11b33e25cd7)))
(br 84
(br 203
(ke 4 6 0x19b38e98866b1658c62d6d54c54c316a98ab47583)
(br 142
(ke 4 4 0x33e36ccfb1e2b6c186158354d6d)
(ke 5 6 0x1ea4c453475b0656dbf043b7e37e6db1e26cdb31635636cd71ab2f4b99b662d9154d6d)))
(ke 5 8 0xed0cb99a6b8c50588b3aa62ad8337c7596a1171e64686b84db2262d530eb27ccd0a9870d5326ccd36d6d)))
(br 109
(br 84
(br 182
(ke 4 5 0xc7875ae64db3ea68d714d3ad830f510e35d53)
(ke 5 9 0x314314c2b065cd891832a6cba3a35c5cccb856b027a8c19534c454d45))
(ke 5 7 0x9b1761653144a86290a7582aceb4744749b1ae628768952dcc1))
(br 118
(br 169
(ke 3 3 0x19ab1b122c6cb96d)
(br 181
(ke 4 4 0x262474fd3f48e96333433589)
(ke 5 6 0xcd9170c49e6b98ad8eb63c22ec483cccd66d630ab474b698918a172334b756d83)))
(br 117
(ke 5 9 0x2a456c5b5830c499a28c4d98a2b658d892da46b1e0b30c662ad6798c796b1a22f4ab)
(br 107
(br 91
(ke 4 5 0x54cc116ab58b5b0646c5742c59f0cd6255b)
(ke 5 6 0x3e5170ad89345cbd07b97a3e56b15b126204cdaa656d8f0a95acf3))
(ke 4 5 0x1ea2c6162c184996d26cb154cdf063d893cccd)))))))
(br 105
(br 121
(ke 5 7 0x5c8668912ddb30bb1565a8be176578c78cf96e2bd4505d96e63d63)
(ke 5 7 0x7b8cf88e8f5655391ee51462ca2b1e5c9b645c199514ba98b36d53))
(ke 5 6 0x629b616a7981526d9d6608cbaba3f9b613e76ada08d6b4534a93accd02fc9f3acfd))))))
(br 160
(br 171
(br 105
(ke 5 6 0x1b66195f0b52626f854c3558b37d450c31835f459cc92b545274ba96936cf5098a2e33cf1)
(br 175
(ke 5 6 0x1da5a51d0f1336ba9da1aa7ba8a306c58bf152b997132662cdb)
(ke 5 9 0x3dc186cd96b2fc638c95a4679da0db1beba8f14c43c436c5f97518617e5e5533b545)))
(br 169
(br 162
(br 105
(ke 5 8 0x35c61859cdf35426c618b936c64462cc592a5583c986b384e85cada64c792d2664ad36cba9ea15a354f1)
(br 175
(br 120
(ke 2 1 0xd75d4cb)
(ke 5 6 0x196d593a2a4bf0bf13aba9da35c64c31d752e45b8c704eaea4d9da4d8ab1cf2fc5c8c32a4db))
(br 182
(br 106
(ke 3 3 0x6391b09b36c6149d)
(br 92
(ke 3 2 0x769755c4f51e5ad)
(ke 5 9 0x1566d82a4a331e4d89d1526d95a09b1865497e768458df1751ea6b96a0cf13a35aba8d73d4b1)))
(br 118
(ke 5 6 0x2a43c9562e2658344a3136c8952549862744d8e62944d8b72acdb0cb3665dc2744598626cbf)
(ke 3 3 0x588f11b613a3c4b7)))))
(br 180
(br 105
(ke 4 5 0x17a30cdf23a0bd5b4f52d43d4f1)
(br 186
(ke 4 6 0x1862b4a917a1be5aada1ae3d589)
(ke 5 11 0xbd1836f4ed474bb9526544c58d02f5312a5892be0bd0bd60c30c6f4db3b4a95b4634236c18d75b4b5)))
(ke 4 5 0x4c4b68bb9f23ccb51ea3c575)))
(br 175
(br 162
(br 123
(ke 4 4 0x18d2e4db2e6b89735c58d173614d5)
(br 186
(ke 4 5 0x12e5f8cf1ea31e6ccab3d4db0cf3c573)
(br 118
(ke 5 7 0x5c4b918631dab16d2742ee19e32c509522dcdb62dab59c6440c32a5916acbf)
(ke 5 7 0x675670d50569b6534b68ad62d6734c3566456d274f5))))
(br 120
(ke 4 4 0x9c9692ea30ab698b5a4f5)
(br 156
(ke 5 9 0x18d15231ced19e34c7b82da619a60c75b4db3d42f462cf535c35d77)
(ke 5 6 0x5b46dad223a769522ea0f73067aadab49ae5a83b46bad24758d))))
(br 162
(br 182
(br 179
(ke 4 5 0xcf3b4bb9866f82ddab35417e549b61e636cd3)
(ke 5 6 0xcf8d519f66c2e4d31e23546db1e1ead69625bccfb0a35acd9771a6cf8589b63b4614d563cbf))
(ke 5 8 0xd3afa5f9673ccc7866cbf0f359cc30bb869cd33cd9f2ce5b830c5e59f34cdb))
(br 156
(br 105
(ke 4 4 0x5b462d6762cb68b763cf5)
(br 182
(ke 5 6 0xd71e6cf96e0cb60c17e61ace7682fcb399ec78528bd1ab2a4a92e4274bd67c35d872fcdb)
(ke 4 6 0x1b67a9be2dc4e82f57735c7682a4db3ad89)))
(br 180
(br 105
(ke 4 5 0x183694f51863ccb517ab68db)
(br 182
(ke 5 8 0x1bd37ec2861cdb63c63da718531e5ab3e0db192c38b5236c1837c769521865a86acc336d67)
(ke 4 4 0x1da8e95265460c6f43d4b767da5)))
(ke 1 0 0x16d)))))))
(br 156
(br 171
(br 175
(br 109
(ke 5 7 0x30c5cae661c565832fc186ac8bf3043d4a10568bd3d45cc1bd8b30cd3)
(ke 5 7 0x58cbd97e3066b8b10d109d62cc33d4678d756406f62c568bf30cf7))
(br 109
(br 193
(ke 5 6 0xbe8bd17e0b93b50f5644d462827cc12fceb05396934cf5)
(br 105
(ke 4 5 0x1450df62cb993a6189d30c5e9693d59b)
(ke 5 9 0x17b2e66649a90e18a7581e4c50be9729ab165ec5b43ad7b26d0f10f2859b)))
(br 193
(ke 5 6 0x58d5506593a1353acc143cc309b37cad9862d27a85f4d72c4d3)
(ke 5 8 0xccb222c6b39590f11635dcbf0b934c19b2b2bb9bec5a1e17758cbf0f534cc30bf2f62fac58bd9da3c517))))
(br 173
(br 120
(br 118
(ke 3 2 0x1a23ac2fccf)
(br 91
(ke 4 6 0x35c589ae17e7ab1e21e2fcb9aee2eaaf983)
(ke 5 8 0x35cc38bf11a6b98a17e688ba94518f5b42d4f533c0bf5b4cf0f3344a503cd6d35cb1)))
(br 105
(br 121
(ke 5 5 0x1ea57431458ada5795528aaab1e61c9d16335a5b4b5)
(br 122
(br 103
(ke 3 4 0x31e5cc30d5f2e457cb5)
(ke 5 6 0xb497e5655f0c5abeb397315a5c96936c2b236d690bf1b65655f2f45a4af8b48c336cb7))
(ke 4 4 0x1a72b4b9274db37c2bccf)))
(br 135
(br 109
(ke 5 8 0x34a5b4af9da16e136cd8c52bea287696d3045b4a916d17e62b1e05f916c797a182315833ac624d7)
(ke 4 8 0xac9725dcac99e2bc5f8529be76863ccf2dc6b8eb))
(br 95
(br 170
(br 118
(ke 4 5 0x295892ee27ceb09d0f2332549862ee3ccaf)
(ke 5 8 0x16d3ac5e9b657cc797714a2da31cbd3e4d70b504eb065742a435c815b4c53cc1832ce5dcc530cdf))
(br 185
(ke 4 6 0x56ada3cc5b4b199e34e36cc31892dac195f)
(br 175
(ke 5 6 0xc096d19e31c7aada514db0db30c439ea2daa28a295926c28a4e9865dced)
(br 193
(ke 5 8 0x5e8c55d4b18c332a624ed0ed3f4ae8618eb1fa34e578c79a335d6d)
(ke 5 8 0x618768ac97a3120f561c56b1e5c8f51d630c56b36b69b62ba312768499635b4f3)))))
(ke 4 4 0x5e9555b4c33acaf87995f35d83)))))
(br 175
(br 162
(br 118
(ke 5 5 0xa92acc318e3459b2f65f8344bf32c2ac43ca91732fcdb)
(ke 5 9 0x62c953162a45a986344d33d43166786794a17533cb13c42da13a2b4d33d4db))
(br 107
(ke 4 5 0x659590f760cb5196362b1b5636c3d58b)
(br 109
(ke 4 5 0x2fc6998e5a5812d2c5860c9f5ecb90c709d34cf5)
(ke 5 8 0x3027e861ad25ecb91a27a9a6055986ac87a8c30f55ec30d632fced))))
(br 170
(br 118
(ke 4 7 0x14a798759861524d8cb16e5f8cf)
(br 94
(ke 2 1 0x7c8eb)
(br 91
(ke 3 5 0xf935c5a8a53c4688d3)
(ke 5 8 0x4697e62899314469a617d3acd13cc314cf0b505f86facebe959314c30cf0b698a2d4f317d30ca5))))
(br 162
(br 120
(ke 5 5 0x22ed68cf2c4629e6c78698be9e60b163ccf66c1da5b87e8c533d77)
(ke 5 7 0x63c27430cb53cd7d30cc88bbab21daca97d0f30fd34d8f0ed19e34c3b4be9e616d3b4c366d69))
(ke 4 5 0x5c9fa3145e8bb9da16930c2f4cf09d3ccd3))))))
(br 154
(br 171
(br 120
(br 117
(ke 3 2 0x5f991324ed)
(br 152
(ke 4 9 0x17e16a43ad632cbb98b5d4cf11734c33ced)
(br 103
(ke 5 8 0x2d6c398b16b30e62d911025a8a112a314528be962ba83225d96234cf5)
(ke 5 8 0xbbad654c5758b1713d42fc7b8a984f9ee6b99f5b4d5062d833226b8cfada648ed))))
(br 105
(ke 5 6 0xb693109b2a66b9be1552744699562cc33dc30c5e85eabe324f5)
(br 135
(br 117
(ke 5 9 0x32c574194ed12a2ea4e93e17ab29826d864aee060d591595dc9d16aae85aaea2b208b194db304c3)
(br 107
(ke 3 5 0x8730d9b37cb598b)
(ke 5 10 0x6d8574db05ccc5b4a6086daea769721425acc18fd152645812ea768c183224eab25d59b37cc3)))
(br 170
(ke 5 5 0x1be35c758758988eb2fcdb67c6d8eb0eb5dc4c430ceb60d5d)
(br 90
(ke 4 6 0x1815fc6bada619ee37c30ceb)
(ke 5 8 0x6d9522e63f46a8c35647a8b586d9826b836d7306d99918275aba0c33ac2e4c8ad65dceb1ae37d593f4c9))))))
(br 169
(br 174
(ke 5 6 0x17eaa9be17e5d4d70698df5553109d16d30c6b9b609d3cd59)
(ke 4 5 0x5b43049b1e236cd75d43226f830ced5d559))
(ke 5 9 0x3dd5f19217e57c186cfab65ecbf1c13126858315f36d6d5555d)))
(br 162
(br 175
(br 120
(br 118
(ke 5 5 0x356163295752fd63196b18b726c102b69560ab3445b5ad5d4cd)
(br 106
(br 123
(ke 5 6 0x1770872ec5b9b326cbbaf62f632c66c9358c26cd714a21cbb0529762ac9f0592ba126688952dd8b)
(br 179
(ke 4 4 0x5b4ab18b62c5599a698a5)
(ke 5 7 0xd316d58c63c5f8c783697ed588d0b134d9131e6045b9a615634d6d16d58c5cc29495644cd)))
(br 103
(br 105
(ke 3 3 0x4aaba66891)
(br 102
(ke 4 5 0x2057508162c6cc45ae612a116d6ac62a658d5d)
(ke 5 6 0x528bf2ec2a6529631632c48b2da409facd95b18f19b6cd731735f575)))
(ke 4 5 0xd5b225b5632c42dd751a21ae26cd3))))
(br 122
(br 105
(br 109
(br 106
(ke 4 6 0x644604a11dcb69912e65ec2741dcad61479)
(ke 5 6 0x13a2f626c7b2e4548ad322a983b8a913a6185a45a4c31a4cd))
(br 106
(br 184
(ke 0 0 0x0)
(br 194
(ke 4 4 0x2744ab2213a5095624cc78c097b56479)
(ke 5 5 0x950cd6b463c1b5ad604634284c8b02b38c5b22b7ab662c4eb025ed59)))
(br 91
(ke 4 5 0xc58bb2b6618688a933430d53)
(br 85
(ke 3 3 0x1731862d433ccd)
(ke 5 9 0xc759c9325424cc59ee13656cbf0b51bc2d25f4275812e55904dab2668b995b0bb62ccf)))))
(br 85
(ke 5 9 0x2da2745b56d76d916ad731915d41cc1fc639aa8d8f70db5ecbf)
(br 95
(br 72
(ke 3 4 0x136a98689266a8cf)
(br 182
(ke 5 8 0xf26b91a1ae36c9d0c893a2c4d50db2b435a6d8669025c4b90812d435ca9)
(ke 4 5 0x236618bd9525ecdb19446cb9b5e1aa36d57)))
(ke 3 4 0xba96ead88116e618cf))))
(br 107
(ke 3 4 0xc796317e6a8db)
(br 118
(br 95
(br 177
(ke 5 8 0xab99a1aa4d9730669362a4c36459b0d11ad5b430d8532c55d7b)
(br 213
(ke 5 6 0x6d8c32ee136c89813343626893a3284e8b99525c4549e729ab98c36456d)
(ke 4 5 0x4db1e2e59b26cbbaf61915d5532745d55b)))
(br 135
(ke 5 8 0xcf0c33345b44d8b698622cdb2ce614b69b656436c68b224e82dc9b58c19e31e6d9ad5b575)
(ke 4 5 0x3c8a954cb997b3342a65ed9127463d75)))
(br 123
(br 105
(ke 5 8 0x2c462c9b334334c315658ccd1ab30c18646b1611a48824c8d09362c9b17112a63c5b5632e4d5)
(br 106
(br 95
(ke 4 6 0x11b17366c6cd6d24c5bac62c6bd8644c2ac65ec9b)
(br 80
(ke 4 8 0x1ec49ae261aba6149b1960f65b96a33461491)
(br 90
(ke 5 8 0x27c4998b2c64997618e1635fc9b2dc24c58d7f0dec59361365b9860c309b614590b7574cb1713025c8d1)
(ke 1 0 0xcb))))
(ke 0 0 0x0)))
(ke 0 0 0x0))))))
(br 169
(br 120
(br 186
(br 103
(ke 5 6 0xcb204b9b1eb9952342d69855b43165284099ad98d3)
(ke 5 8 0x196768204fd0815b45b8bf3b4558f316ebd99a162334d302a58f5b4d7))
(br 105
(ke 5 6 0x7a87a8d71365f831ec89365886a98f5ccc596f2dc2ac5b99e2c4cd)
(br 177
(ke 5 8 0xae9aa4d97b1965f8688cb59c769363cc5b4cf16e14ec5816e5f936bd8798d532ccd)
(br 60
(ke 5 6 0x17e5b4b135c1367698e6456d59cc716d1365f9aa322244b69562dced32dab)
(ke 4 7 0x5745cd9762cb6b56678cb05b99a2fcd7)))))
(br 135
(br 118
(br 126
(ke 5 7 0xcf0cf0ab1166197e09b186cc8c88f262c50b325585bac607930c664ab5d4cd)
(br 182
(br 102
(ke 5 7 0xad827c811a730c9b1e162c2ac58c61b36cc9ab0c362c9b64436d73)
(ke 5 5 0x3226184d8b90c32a4bf0ad18a0f25c8c88569366449d1991e4c32a4db))
(ke 4 4 0x16326ccc8559995d45d4db)))
(br 111
(br 109
(ke 5 7 0x2ae224cd15a2a45c8aa9693156d06695a112116c598631e334335a726cd3)
(br 106
(ke 3 2 0x6998b34cab)
(br 85
(ke 3 2 0xfd33c30cd3)
(ke 5 9 0xcd6858b5b42fcc52042755930c4984585b4bf0a93344598652819ac58c598a4d86291633cb1))))
(ke 0 0 0x0)))
(br 170
(br 118
(br 85
(br 189
(ke 5 7 0x6647913619a8d84d93ae38d789b31ed98c7aea1915d577)
(ke 5 7 0xa963cc52ead98cbaee0c517ecb98632e32e5f8cb8a9334ba936081334664a909b6456d))
(ke 5 6 0xcb8cd15218a4db2a6ac6bd6318f322ba863c9b6657b06586658f6b5cf08135a19a30d995d56d))
(br 111
(br 106
(ke 5 7 0x9b2ad991a22ac528ae9225f8574cd28417eb68224cd34cb5)
(br 102
(ke 5 7 0x8d1422a46998617e528618d31365b4bd9560a92f634c5ec9b2acdb)
(ke 4 5 0x17e2a4c33142fcc52746998a30ca936c30cb5)))
(ke 5 7 0x2ac58c664d52fc5fcdb05b9595bd792f625c5ed631aec79a61aa36c31e36ca93356d)))
(br 105
(br 109
(br 180
(ke 5 6 0x62c568cd3d46698615ac59bed3837ccd09b5ed8f18b0753d597)
(ke 4 5 0x335991523163c8b68cd644f507b11629cc3))
(br 180
(br 91
(ke 3 3 0xc331658c5bcd7)
(ke 5 7 0x5bcb398b0df24c59ccf6845bc335971e619a678314df0df334b15645ec35d6f12e33d8f))
(ke 4 6 0x5643798b16e6a8f30458ab3d4c3)))
(br 182
(ke 5 6 0xc8824cc337c0df314a936c1126684d98ae299b19b30cb19522e4ed)
(br 109
(ke 3 3 0x9b31cbd91d664a9)
(ke 5 7 0x1626f9fa1be6283345c4b93f426cc50cbb32549da2c60a9344ccaea654e299a7683b4ab37d7b)))))))
(br 171
(br 109
(ke 5 9 0x5ed7d07714eb99860b91eabeb1626cbd859c9d2ea17d3159918b34d0f05ccbd97e628a95559b)
(br 139
(ke 5 6 0x2ee2f62f6b19be2ee6a97e33cf10789da17e62ccf5f43c4d3)
(br 103
(br 120
(ke 4 4 0x2c65dae267d5b316bb8d3)
(ke 5 11 0x18b5d4aa87a8458459dabe9591da334116c8952b18459a68786997e1162fa698b55cc22c668df5559b))
(ke 4 6 0x28d8b37c75810ec59be7e86458b5b45c555))))
(br 173
(br 105
(br 121
(br 199
(br 185
(ke 1 0 0x163)
(br 190
(ke 3 3 0x1624d8ac9ae2ce56497)
(ke 5 7 0x16d1790c55b5552f617b554acb4a2a45bb3e2ce1366691a12626cb112e33e33eb68ad66d69)))
(ke 5 10 0x2bda72d2ac8186df8af59c30c4d8d76ac7f0d5ace5ccaf1ad79cc9859d6d5bc62d7b69d7d))
(br 109
(ke 5 5 0x2fad38f65c936c785899a2aa5f4c35f4bd8b9b1e0c35f59b19b5a4f5)
(ke 4 6 0x3343358f1ecb48b9b365f4f518f3c4cf)))
(br 135
(br 109
(ke 4 6 0x2a4cb3342a4b909f3158f18f3556d)
(ke 5 7 0x3b46945f56d126cd8cfb4a2eeb69da09366cdf16e33563244b922c659fa5b43359963ccf))
(br 120
(br 187
(ke 4 6 0x34a7e97e5bac65ecb6867d6d2bc5ed75)
(ke 5 6 0x2da33617e2c59f33c8b3345f99f694b72f66696717e3556d58d8f))
(br 170
(ke 5 7 0x5b82e666b1eb69770ed2dd8f2f26642e6c78d538acfb365dd6d2fc0d52fd8f1b65dd7b)
(ke 5 7 0x7683b45b4c359d170cc98a5b4bd9e63325b4db3567e97b1ab5b48d96319b6658f)))))
(br 187
(br 135
(ke 4 7 0x17f32e4d9be618629d615e6a8cf)
(br 185
(ke 3 6 0xf12dc618cf2ec758bf)
(br 120
(ke 5 6 0x335af17e6a8658cd3b42dc2dc29cc52fcf30833362fccf)
(ke 5 7 0x65865b2e2ec7597b0688f32dc3cccb1da5b97e1af3cc2ec7597e65cc5011a669e65f8d55ed55))))
(br 139
(br 120
(br 190
(ke 2 1 0x33d9b)
(br 205
(ke 5 8 0xd98c599e334334d322c1915b4d52ea4d8588b69aabdb1e19a26ced)
(ke 4 5 0x6ccd30d326cb10b6b226a82c4d362d8f)))
(br 170
(ke 5 8 0x254ac8b50d32fcf317b34418f34cf3336668bf97b35431e4d826d6d66ced)
(ke 5 7 0xb391a79866d6716a5bc6f9861862fa564cd3cccb85ecb163cd30b509b3b4cb84d8d30d32c58f66d69)))
(br 121
(br 105
(br 199
(br 189
(ke 3 3 0x1752aa5a49b)
(br 197
(ke 5 6 0x2fa66c2c5e30b16c48b0a72c47bafa1626c56926c2c575)
(ke 5 5 0x5f4b7853ae269458916cd8468d50d56146ac7891a5a59b5b49b)))
(br 217
(ke 5 8 0x5ed5533e68cbb2bc5c89932c4dafa19f2dcbdae619e1965bb5e2e65f56f)
(ke 4 6 0x17336a5ed9f2f219f19e7aafa3825f56f)))
(br 120
(ke 5 7 0x1b32ceb68b716d162be86911a6297b0d72c46a96a2c4668bf0cd19e35d9b1931365fcd55b58f)
(ke 5 8 0x17b0ed31eb68b798a59cc7b6631eb68cdaf608e98a326644b491ac78d52d555)))
(br 103
(br 205
(br 120
(ke 5 8 0x3f43f46448d5b46687e94a5885f8b6962cb91619a69821d751ec2c4cb)
(ke 5 7 0x8b3150f10f5b4cb8f50b517e334ac81ecb137cd305496d22c2a45f8cd43ced))
(ke 4 8 0x17e3c51d1e22d465822d0f78c49b16316d591b))
(ke 0 0 0x0)))))))))
(br 169
(br 120
(br 103
(br 174
(ke 3 4 0x18b5a45b5ad18b5cccd)
(br 180
(ke 5 5 0x1732ee62d8b1962ad670ed0873f4bf29c813f422cc516e34ccd)
(ke 5 5 0x2ca46cc58cb5b5910cb5b4bf19659d6d66c69aaa5e429d6d33563)))
(br 118
(ke 5 8 0x1460bf5a49b0c516e163664abada11a156409363044597e31cb18b75a4cd)
(br 100
(ke 5 5 0x19a19ac58554c892a4d96960d5d65ccd93632d6d0d3334d7)
(ke 4 5 0x1a61a6b485f8d7316ae869ac608d34d69334b7))))
(br 170
(br 180
(br 90
(ke 2 2 0xa9334c9)
(br 118
(ke 5 8 0xb68b697e1b6bd8cb98626d990cb9365dcdf0ab2eec785eca158ccd0b6ac6634c9)
(ke 5 7 0x5b4a911d1a67998a4d8df1a60a937cc91be558a11a66d99a19a608bd)))
(br 174
(ke 4 5 0xcc902284cd1927986d86d8c9334df)
(ke 5 8 0x1b61da192648b73b5631a61dab799a2d41da6681be438bd942668b558d99)))
(br 200
(br 180
(br 90
(ke 4 5 0xfd7046485bb2e6997b18f11d324df)
(br 105
(ke 5 10 0x4699e2844a8558a136c5b82dcf52341be6d8b72c41524d9926685eccd2f437cfd)
(ke 5 9 0x18a3f47681b4db2f422c4d8b7136c78b68f233240963142768769be66831eb1ada5ecc9)))
(ke 2 2 0x5ecab8fd))
(br 180
(br 95
(br 109
(ke 4 6 0x1da2dc62b3a6f4624bd31a1beb69521822f4d3)
(br 118
(ke 5 8 0x398398b73041e4c30cb58c5ec10a609964d8ceaf25dcc6b2e142c497b0b3b32b685b96d58ccd)
(ke 5 8 0x17a1622da649be33c5643d51b356c296d32e2b2cd93619ab59ae067334f3)))
(br 105
(br 121
(ke 5 8 0x32436cc531632c62d7b2c65b8ceab232e26cc918b59ccd)
(br 122
(ke 5 6 0xcd04a96eb3866ab206d19a5e9b65ecdb18d2d43c88509b334c9)
(ke 5 11 0x4d9670c504d98b1625695d0459623146d304d396d62cbc9890c365c62d7b2ce669b618b334654c5564df)))
(ke 4 6 0xdb46cb1b2e33458c6dada0df1b6bd84d8db5b4c1)))
(ke 3 3 0x549b655cf517b3ccd3)))))
(ke 5 7 0xb998a2c6698649e6b19a6122324b70b19a65499ac6855c36d0f33581)))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube4_ : ClosedState 279 (0x14200b00000000000000000000000000000000, 0xaea803400000000000000000000000000000000) :=
(br 157
(br 120
(br 106
(br 174
(br 91
(br 180
(ke 4 4 0xad604bf2445d6347b9832545b53d)
(br 175
(ke 3 2 0x62cb33343349b)
(ke 5 7 0x6697e3999ecb89e8b55b43dd7b0c192209161ccd554164624c3b1a5dd671873065b5a5)))
(br 100
(ke 2 1 0xcd33567)
(br 181
(ke 3 3 0x4f58159cc19a3)
(br 199
(ke 5 9 0x13e4d88b0ef1364997e16926c912fcb38cd2ac6ac499662bc2d4498c51ad57ccf)
(ke 4 5 0x2be59cbf166778c505fb0e57c9b)))))
(br 171
(br 184
(ke 5 6 0x3dcc68ed0b12d44d8bb3dc30cc7aceb693e2cc5d826c9f30c3bc30c9b2fc14a598a133ccd)
(br 104
(ke 4 5 0x57ca0b1a32e17e63d6724c2fd916356d)
(br 204
(ke 5 7 0x4daaa0cd5558d2ce2fd8d0ef335651814f4655690a50b363c7687b9675ad6d)
(br 74
(ke 5 7 0x2f657db118d604464bda7a5043045f8679222ed690ef0bf5ed55)
(ke 5 5 0x2ca6456d0b112659c7116252b1a11a2c44d8aa96d294cd)))))
(br 169
(br 103
(ke 4 3 0x17e58ad2b495f6344f587)
(ke 5 7 0x25c3f848ad20fe6b85a4d727c4fcbd8c1ad21fcb7055af631a3f82858d24c26d692fc24cc3))
(br 175
(ke 5 7 0xb11713dc0b75ed55335695a56d2e25ecc6b222da5a567076aaa2ddad)
(br 160
(ke 3 4 0xb897e5b8b68b363d63)
(br 189
(ke 5 6 0x59cab1663dc2ac4d97e18d2fcc30cd1773dc2cd671672fcb7)
(ke 5 8 0xb68b385b97eb19d132a6259935abfb1a3325c49b1691ee33577)))))))
(br 118
(br 175
(ke 2 2 0x5c45b967)
(ke 5 7 0x2ae0af28cd10c332415e6199a3149eadab6a7a54aae19b0b3504a958c2d251aa6059adaab955334cf))
(br 103
(br 102
(br 171
(br 98
(ke 3 5 0x146c89552ca574214bf)
(br 175
(ke 3 5 0x3227256d5c4b295d)
(br 140
(ke 3 3 0x55591245995b45b4a5)
(br 126
(ke 4 7 0x9f191594c097106f5b59b2cc2cd87)
(ke 5 9 0x48b364f86f2cc5d827cb29665f8a50598de4785b46f0b306f684d985c4b696677b360b363d872343bd97)))))
(br 174
(ke 5 7 0xb68cd82adbb70cc7aee4f4c59fa1facb8bb98a32e58cb761c1222dd790d7b5a2458b1ad5b55f)
(ke 4 4 0x3f5553142ccb715557d63)))
(br 82
(ke 5 6 0xb2962ab9550cbac65e4aa8d123465ca90bb3bc5c55f55cf7)
(br 90
(br 158
(ke 5 7 0x32e54c2a62bd8f30eb6835d875745a431eccb1e664c7b365991ab68c598759419b6656d5f557)
(br 174
(ke 4 3 0x16e7b8bc92234635c8d3dd6d)
(ke 5 8 0xb11530b155d6d6445c4d123454aae152345635b431e48abe7b857cc384886d152ab8b15b4bf)))
(ke 5 6 0xab8bf314abadaa99573f4b10b10a33148516d315530c555cae91a15e24495))))
(br 91
(ke 5 8 0xc793f17ec18ae8fe6b8e332459c6195519a066abe2fcc3574d1)
(br 88
(ke 4 5 0x2bebdaf2a09c65a4c90c90c955cd7)
(br 85
(ke 3 3 0xbf1865742bccd)
(br 104
(ke 5 7 0x5184e97e31628c4783795e13abeaaeb68de0b32958d2ba5f8af85f8528deaa95d334c3)
(br 102
(br 82
(ke 3 3 0x18759d5f0ef554c9)
(ke 5 8 0x2ae574ef15d5ec5755f077af62caafaf230e2fcae84d8c893eafae22be1762ae13ebd9652fcef554c9))
(ke 5 7 0xc18a332430661afe2bc1526497e0f755cbf8c18fd3249f07797b60ce3)))))))))
(br 170
(br 174
(br 119
(ke 5 6 0x5e86a97e32417eabb061922cd7719216ec69aab385e8378bf2ce648b38c92dccd)
(br 111
(br 187
(ke 4 5 0x5f4c35b5a109b60c30ccd2d4334c9)
(ke 5 8 0x6856d18a2d5a11a12fc2046799a5f46dabe18359cc91a12fa36c26c668b532587))
(br 95
(ke 4 5 0x334b73dc4d9aa09b5b4d7)
(ke 5 9 0x15f05796e26d5f354354d13dc2847199e19e16b5b4f716e6b8c199215657cdb))))
(br 156
(br 118
(ke 4 7 0x12a28c579a21826f8c69b626cab)
(ke 5 8 0x2ee2fcc514a14a5296d2fcf919e6f87b9ae1832d4e30c305fada274628bd294db))
(br 162
(br 118
(ke 5 10 0x28ca11de57cb597b5645fcdb079334cb85fc57b225ed770db1be2cc37ccd59cab)
(br 106
(br 187
(ke 4 5 0x3dc2ec5596e7b85299aeb96b)
(br 77
(ke 5 5 0x9d19abf8a5675595fccb97e2f6316645710f75b55f)
(br 44
(ke 5 8 0x12277ace3dcab1193343dcb50b316b2d459cb763433419a46b325c4a1)
(ke 5 9 0xaf81ee3bd675acaf81b4933bc9119a19a52b6636c3dc244952dd8d))))
(br 104
(ke 5 7 0x1ee2dcb507799e5f81265f91a7c86f89d19a558c305599a214db)
(br 109
(ke 2 1 0x2accd)
(br 102
(ke 5 9 0x4d97e2855f1be3bc815b4b59791ad5dc37c77ae21be5aca933c3bcb7)
(ke 4 6 0x678935fc9b37c24cc319e5a8d7))))))
(br 180
(br 96
(br 118
(ke 3 3 0xc3ab236c5ed67)
(br 94
(ke 3 4 0xef2da5a9ee2feac8db)
(ke 5 5 0x5a9366a9770facab326ab1a1aac19672b2b691abd8a91362ee5b836cdf3151d)))
(br 90
(ke 5 6 0x192518bbadab396e6a9ee16d3dcd718d0932fc342b3ada324df)
(ke 5 8 0x34a5eced07787d36c5f9be6286497b3b51d0b39dab687686d9c635cbd)))
(br 102
(br 198
(br 104
(ke 1 0 0xed)
(br 214
(ke 3 2 0x5b92a76963)
(br 189
(ke 5 7 0x19514a538e3254c916e558bf13eccad61c66485f8ef2dcd5064b321924a9da232284db)
(ke 4 4 0x33217e778a52d46484a8df2fd63))))
(br 171
(ke 5 9 0x1924794a8c88513671827c5286f324ef0648bc99e19e3064f8de7797e36c33ced)
(br 189
(ke 5 9 0xa52b262c9f09f5fd8706aafe3bcbf17f17ed7838c6d89b61d9f0bf1decb877877b862fd67)
(ke 3 3 0xa52957f2d437cbf))))
(br 118
(ke 0 0 0x0)
(ke 5 6 0xd52fa6b43243e4b560d5f36c664f73547d0bf0953245f9f21ee7196a3062d67b8bf3548d0ef0d137c9d)))))))
(br 140
(br 119
(br 106
(br 162
(ke 5 10 0x10eaf87193e142678b706155f2cc9d052ada0da2b24a99a5f8ab05f99a6f84e8b725c1e4b58a516e564af)
(ke 5 7 0x26d590cf55c27c67aaeb68ab97b5642e2b6b1a66860c9b07d2dd69))
(br 94
(ke 4 7 0xcd2b21822b26055908f5842fd6d55ccd33c2fd69)
(br 104
(ke 0 0 0x0)
(br 102
(br 88
(ke 3 4 0x2cc45aae2e2af8c9)
(ke 5 7 0xbf95f16d2fe5dd452a60deb896b2345c59b2cc5d0598de528322598debbaae18d584c9))
(ke 4 7 0x3f4488a955ca294a678df)))))
(br 113
(br 162
(ke 5 6 0xb555c4a8a93355f1f22c619a2e55f36c5b42bd3d13d2d413eab9591812fe5b55f334d5)
(br 172
(ke 5 7 0x17a5fc8963d6918f55c30e234cf3f4bd9822ae5eccd)
(br 171
(ke 5 8 0x33c2c58d2d29e8f92d42c4c18b527a5e85a93d35413e33c47ada0cf5b56b067ada5299a12a334c9)
(ke 4 6 0x19a19abfa7e7e8db3020c9634cd57cb2963))))
(br 111
(br 162
(ke 5 9 0x2dab3893274bf3e416724d8f2be6a8bf891126ac8669b629c0b15fcc697d1ad5b4c2abe5dccf)
(ke 5 6 0x6686689157d8d15960cb0963334354564cd57d8117d15f2d45b45a9aa2b569))
(br 109
(br 162
(ke 4 5 0x6656d2be13ec099a2c4fd)
(br 180
(ke 4 5 0xb68ad0619822c4509ae5b435d592f4fd)
(br 192
(ke 3 6 0xab5fcaf9672c6584fd)
(ke 5 8 0xa9ada594ac85393e29d7b27c5b8a335d6115f6345b4b295961c63cbf95f58cfd))))
(ke 0 0 0x0)))))
(br 160
(br 126
(ke 5 9 0xc89da15f15f25cbd2ae5a4bd18657ca10475692842aec594e649b617a7182d25484b883169284bd36cd7)
(br 156
(ke 5 8 0x58cd70cf38c6f85e9b63061dea98b69b6478b3316af85f8db16d35d6334428c15f2e4ab36ced)
(br 84
(br 90
(ke 3 4 0x31e37c7c82453d38d69)
(br 204
(ke 3 3 0x5a5692f2ab963)
(br 210
(ke 5 5 0x2f46babe5e9726d8c95a457ca112ab48b6a7a28ced)
(br 100
(ke 3 4 0x2c4ef1dacf983)
(ke 5 9 0x1632ae316af9b617e2f4b915a15f5b4ed36c718769be35d691632be2ac3b5691452fcd1)))))
(br 162
(br 175
(ke 5 6 0xbf1a2d78ceb0a7b8768cf1362456d355910e362c62c2ecb716d274db)
(ke 4 8 0x7bac62c6c88f71b6c79775b4ab8ef))
(ke 5 6 0x31e7b8f763ce317a6b8e326c4d8f75b49e9be1ee1eeb696e23a5b55f)))))
(br 175
(br 100
(br 180
(ke 5 7 0x2a4df1c664459cf502f4a13f4db0b52e41c64d8bd1fa37d59)
(br 126
(ke 4 5 0xcd614b89b62ceae8678db2baac8668bdab2574ef)
(ke 5 7 0x18559cb885859f55c5c4166abac266838c66af6c5ab22b26f8668bd87f37d675741c61366f99a574b5)))
(br 95
(br 111
(br 97
(ke 5 7 0x7b8488598d5234515452c23695d314931521ee5fc2ba499225b49b)
(br 73
(ke 5 6 0x628c0a3a2d42d56d5a426cb68c2922a284d891574d5)
(ke 5 7 0x5b49b09b3542cc2ccd55ec6a86ab565fc668d65585f4b695d1fcdb)))
(br 119
(br 106
(ke 5 8 0x122b6a8a295452da2458d06b1426695d0c15a4274b69790935fc9b)
(ke 5 10 0x179574a11ac33cab96626c33ca53345885743355733cc506299e6882cccf18a344bd))
(br 122
(ke 5 9 0x2da6340b12f4db5a44e936b69aa5f49d1aa588b51521aa61a8a0c8a724e8a29522d4b49a22da634cd)
(ke 5 8 0x1423f9722da5284e9b35e446849ace2dc284b11791795a49b3dcd5))))
(br 113
(br 123
(ke 4 4 0x63d6d16e1c49f0d52dd8b0ae8b735579)
(ke 5 7 0x48b22b689114a26d8b2f214a5b4d527d4513eb69572cc34248aba67867af26684d8910cf33495))
(br 111
(br 102
(ke 4 7 0x812daa2b1e17963d5d33c234c318f26c26ca5)
(br 103
(ke 4 5 0xf71223449362c2b45090e0f724591)
(ke 5 7 0x1823dc1367b85b5452945758b2ce7b8b124cd507915d15d0a55b49b3dc2ce3dd7d2c4c3)))
(ke 5 8 0x7f16eb38aeaf2122688b90b728428a31eae99e126618ae8a12dd8b16d1762dc9b)))))
(br 95
(br 119
(ke 5 9 0x48926c68c6982182588ab97f26cd506a922628d116b2fe0912a45d858982ab99e18f2cea99572b2574c9)
(br 111
(br 98
(ke 3 4 0x1b4588db0b6ace618c9)
(ke 5 8 0xdb08d30d7b0ad18615a58858ace498c32d40ad60ca936c2d4469aab6824cb51860ab63c499aa3249b))
(br 109
(ke 5 10 0x1572f45b4b116d21455d3d0b6ac2369ea2b4a90a93145b4c1)
(ke 5 6 0xc35b45b8c916d344f515768cbd33d6d16d30c2ce468ac85aaae4d82c567136ae967284b7354f7))))
(br 126
(br 119
(ke 0 0 0x0)
(br 118
(ke 0 0 0x0)
(br 109
(br 97
(ke 2 2 0x1af55c9f)
(br 107
(ke 3 3 0x11d1460fe5089f)
(ke 5 9 0x3d46087f0a12ec3d4a307d33c1523e94e2ae18a3988e8c59672c29f8fa4b8b395321c21c678c58f525d8f)))
(ke 3 2 0x59ca360c5fd59))))
(br 84
(ke 4 5 0x17b1de6749f8a9ace1c636d57)
(ke 5 8 0x1572feac84d92a0d52bd673bc5a8c516715d1beac85fc9b146718db15d2d57b)))))))))
(br 159
(br 162
(br 160
(br 118
(ke 4 6 0x568b70cb2945d81e4a12e40a1164b92a4db)
(ke 5 6 0x71b1638cb71b66886f8ad97e5d4c696d2e4db3e45ac31eb68b8abec88508d736cd5))
(br 140
(br 124
(ke 2 2 0x2c46f8db)
(br 111
(ke 3 3 0x1b6cd9562c55f)
(br 109
(ke 5 9 0x6f2a45089f0790872a4691aa0f21ae54962668c79670b154c5b55f0a9b323448529457cb9)
(ke 4 5 0x1972dcaf93a2bc930cd5ac2c4166c0979334e3))))
(br 175
(br 105
(br 77
(ke 3 2 0x31e2c462c93)
(br 109
(ke 4 5 0x344548ad316ce90aae85dada2b4b908711e2eccd)
(ke 5 6 0x6f21cd50c6ace4982e4932d6588ab0bf173316b38cd0b138cb7)))
(br 85
(ke 3 4 0x6f8d52fc6d89b)
(br 95
(ke 5 12 0x2e454acec69422ce5c8b69522d42546d8a92c4f518a1ea688499de08d16e7a99a08756c499be0d556c9b)
(ke 4 6 0xb11aa10e6ab225d4b39be1a2334b7))))
(br 105
(br 109
(ke 5 6 0x366ddaa610ec78c5ad60e62e43345c912b9858854cf55cd91)
(ke 4 6 0x16a6a85f9f22c48b8c786ab2ea98b586a8e32dd73))
(ke 5 5 0x2c4df54d532da6a96b0d50a92dcd70f5214589523f4db)))))
(br 152
(br 169
(br 120
(ke 3 4 0x669925a4ae9926b8ed)
(ke 5 8 0x3d43b5413f41ea6999a5742f46b8ef0ef324768df08731a608d32e6d98d703d4732c4a936d69))
(br 109
(ke 5 7 0x1825cd8d32a2e4d30fd2fc34c7eb06152a085497a34c628c10bf2c4fd5a557)
(ke 5 7 0x539623c4d345c0f12d2c196e1a65a58f1c65b8ef3243c45a4c95ad5d)))
(br 122
(br 120
(br 106
(ke 5 6 0x2ae5ad6d29a1fc56cb6ad25b81aeb697e2d25baa62945b8ee06d535b134a0d15342fd6d5a55f)
(ke 5 6 0x698b4aa629a2da5a4b145c3249f54cb28d11fab28b4aa66486b8c9534316698d157cb7))
(br 175
(br 90
(ke 5 5 0x5a44989f0b1294c596724c8717eb696959cb734c324cd)
(br 105
(br 109
(ke 5 9 0xcf8b499a3f4b496167cd9ba6172172cfae61065cd6d0d52d23e58b)
(ke 5 10 0x33e4a8871a22d25498b2dc2d22d29c97521c4997a35459c7e9753242dccd))
(br 80
(ke 4 4 0x54b1a9c87e99217e668df)
(br 75
(ke 3 4 0x3246f90e26c36d8b)
(br 102
(ke 3 3 0x181354b717a2ea2a4c9)
(ke 5 8 0x6d8fd060d6d5a45a58136ca913acf97a2e6b68b49766d8df4e41625b4a93f4bf))))))
(br 180
(br 105
(ke 5 7 0x3062d47e8d760d5b2c232a5b4f91aa5f843893192baaa6368ad0c953410cbd0bd5849c8648a13f4db)
(br 100
(br 126
(ke 5 7 0x27d6b0bf2dc634589b61b6b098536cba8b505a9ae5186bb2aa98ef)
(ke 4 6 0x5aab62a630654d53475952c26d952cb8ef))
(ke 5 11 0x1170a99525842a6548b3ada5c8549626d8b72a65aca915365c5789116a2c4d706b96e2c4498b69b6688d5)))
(ke 5 8 0x3bc13e29cb29b67eac2534b287e96e1b6c785bb061425e55334c54cb5))))
(br 142
(br 160
(br 90
(ke 4 4 0x2be37cafb166f8d760d69)
(ke 5 11 0x2ad691be36c2d26d9da548a985eabe04397a548d35a58b0a932abc821c6b9925b55336c718648db3b4fd))
(br 175
(br 113
(ke 5 10 0x3242dc60962122668ba8b698f62c23d9f306b4867d695e44d9752c4192ae975334b5)
(br 119
(ke 5 7 0x930872c5c733e156d986a92617a2c46aad21262dc669365f859cba95257434cfd0b7334c9)
(ke 5 7 0x5ab8e5f96719243820449b2e3249b1690cd30659cb562cdf)))
(br 180
(br 105
(ke 5 7 0x156b585d517324498d985e854992778d754c5ac588f92dc17a4396b2e662c733045c8399532a4db)
(br 90
(ke 3 2 0xa9aa67c8e3)
(br 100
(ke 5 8 0xa99be548ef12e4b97a6d85f8d72a4ad82158b57438e17c6cc7336c6baa63bcfd)
(ke 4 7 0x304b12a4bd3f42a4df0549b6628d51de15237cd7))))
(ke 5 9 0x2d62bab59533bcb299215d45c649c62ba1fa172439a66d85b96a2a62dc55cc695d36cbf))))
(br 107
(br 192
(ke 5 6 0x11933e60cf117e5b858ad6a695d09b15d2dc5ead28b8db)
(br 109
(ke 3 4 0xfd2d22a4669fa30519)
(br 91
(ke 5 8 0x519191a629ac38d309b2fd8306a8b2b58b489b54c2eaa99692c4f1)
(ke 5 6 0xb497e409025a4f12c4634b12eaa094a54c5a9e22a6b4854cf1294d519f0589e22323c49f3556b))))
(br 109
(ke 5 10 0x23c38cc593e2ac62c8f0ad21c539fa0dac68c198b28d19)
(br 118
(ke 3 2 0x3f55f2355f32c91)
(br 120
(ke 5 6 0x1b32d663c4d95b55ccf84d96a6a8244d30912ce1222c8b3354b7)
(ke 4 5 0xaf96a16a6f8634574b557c27cb531a8c8d338cd5)))))))))
(br 169
(br 160
(br 162
(br 109
(ke 5 6 0x2958f294c79a231e37cd50a116363c2e461952768509fa1975e413a698fd5cd57)
(ke 5 6 0xb896d16234463c548d13b59118f2be14a778c79da35d75))
(br 152
(ke 5 8 0xed60c12eb497ac79b62c4fd16a1a635c35c648cf2fcf1)
(br 107
(br 126
(ke 4 5 0x14a19eb68b196d12e5e9872c62c2ca9b65dcc9)
(ke 5 9 0x5a8a51aa6344f42fd892dab19773c465c6fad20f114a33c5eadaba8db))
(br 142
(br 186
(ke 5 7 0x2a55f32414267abe549da1925a82fc509b62f2648d33f42947e854b6619e76828ca52ae688bb8fd2f4ef)
(ke 5 10 0x678644bd34cfd02f4872f2ca97355c2856316361cfd36c3b4df0649fac68b5))
(br 97
(ke 5 6 0xb51fa7885fad22d2c6b065dcdd876ade27a3b46db5eba8bf1926f8d515527a76857ccb36d63)
(ke 3 3 0x9c9be5e4db5d44e4ed))))))
(br 152
(br 120
(br 102
(br 174
(ke 5 8 0x18708763dbb2e63762ad7733c61c7797b1a6648778bf0c927c55b061bb33cc3)
(br 182
(ke 5 7 0x14a204cf13e2ac3b4664812dc2de21c2344daaecc85f902619ad)
(br 188
(ke 2 2 0x6b4cc8cf)
(br 166
(ke 4 6 0xd8b1255cc38c8af62f6d698d)
(ke 5 7 0x19e1de35a67b3619e2de5b8c6992c897309d192322c898d704d08204c36656f0b758d55)))))
(br 179
(ke 4 5 0x5bc21cd30c530cb75b4b514a324d7)
(ke 5 7 0x1a61de1ae7e8a918a6786297b3259128c31435c6496e1a6634658c89691a64d98610a29a628a533cbf)))
(br 170
(br 118
(ke 4 8 0xc31becc99a1962858d13a31a608678df5a45a4c9)
(br 124
(ke 2 1 0x6295d)
(br 111
(ke 5 6 0x9d0bf1b6324c52a4408d3574c91b61a66799a14a14a678c90812fcb5)
(ke 5 6 0x664cd15d0832dccd5ecb49923665bc6357f0cd5dccf))))
(br 180
(br 105
(ke 5 6 0x152648bd1591926f861ace16a1366185a9927a83d4678c355cdb)
(br 100
(ke 4 6 0x5fa3a6f85e9b62ba6286daf63b42a4ef)
(ke 5 8 0xb385a9621d487254c117a16231ca906f96231cc798a6d82f4a90bd0bd2a42a4b135c6f9ea0c133cef)))
(ke 3 4 0x31a438b719e5bcd3))))
(br 166
(br 120
(ke 2 2 0x19eb196d)
(br 162
(br 105
(ke 5 6 0x57cb98b121c56c9b1aec7833cc7ae66d86accd1ae30d67)
(ke 5 8 0x9d354669de2f65fb0a5b4c685f83d4bf5cd912ceaf81dec88df2be5f85f98f59d69))
(ke 0 0 0x0)))
(br 156
(br 120
(ke 4 4 0x15f1a633cc30c317733cd7)
(br 107
(ke 3 3 0xc31ea2f431555)
(br 177
(ke 3 4 0x2be5ecdb2fc36d55)
(ke 5 8 0xbd8ef1a60c326cbf3142d46d8d33e47782ee6398a26ced51436c15a5f8bd5a4674c697757cf5))))
(br 162
(br 170
(br 90
(ke 4 5 0x6aace65c93197294bf09b36614a205a1334df)
(br 118
(ke 5 7 0x63863b2e1beafb66af8ef0cd32c28c6699e37d77062996618bf86f99a57c9b)
(br 119
(ke 5 8 0x912ee10eb395614a37c4eafe4d8b390e5f8bf863aee678bb88713e668678499aa65cb7)
(br 124
(ke 3 3 0x2fe2a4db0bf0c736cd5)
(br 98
(ke 4 5 0x499865f8a506197e508db)
(ke 5 8 0x5297e2f656c5fc93244bf091284d50db2a465c29c8d0d32fc17ead8a726c156528db2a4cd))))))
(br 140
(br 124
(ke 0 0 0x0)
(br 107
(ke 2 2 0x31e5fcc5)
(br 103
(ke 4 5 0x628bbaf263c5dc87334ef)
(ke 5 9 0x6144d97e0fe24c9d2f22849b31c58cdb0af9b6668334d534c2c6c796e19757cc3))))
(br 175
(br 105
(ke 5 8 0x1912ea438cf63c26cad9261425b86757336c24c618b708736d67)
(br 95
(br 119
(ke 3 5 0xab26c932ce21c5b8cf)
(ke 5 7 0x2da11e354334a12ce7a8478a116d314b39f230a50926142cb8bf98a18665d6717556cdf))
(ke 4 4 0x6455b3342848710ebb8cd59cdf)))
(br 185
(ke 4 6 0x8763cdb6fcb398f08733c33c439de69977)
(br 199
(ke 5 8 0x2ac9b0f521c354df1b635c6784389716331c4d8354f535c18a4995b37cbf04397e1265d49b1ae3d4b5)
(ke 4 6 0xd33d47e9a75b4df0f50bf37d971deb3977))))))
(br 105
(ke 3 2 0xacada788d7)
(br 195
(ke 3 3 0x1b633cd71713d4f1)
(br 200
(ke 5 7 0x19a5086799a35458ada2de2d6b198631e5b4b735cf1)
(br 215
(ke 4 4 0x8f334db0c319e78836d1913e788835b4d7)
(ke 5 8 0x668679de58c30a5f825c354bf35d6d0d50bf19eb18658bf33c589ae3b435c35d6f30d6d66cf1))))))))))
(br 171
(br 158
(br 120
(br 97
(ke 5 5 0x3546f35d830f55ac1525f8b599eb18d7902b59522facc95d33d6d)
(ke 5 8 0x3545b4ae8811625a8c106f2a58f0b118b2cc58b1e1af5756b5b4cd0fd0a117ec787e9ae0b163ca958ccf))
(br 160
(ke 4 6 0x1751eebaa3a2ea769521c65a8fd)
(br 140
(ke 5 9 0x1c61de38c664ac9451593342b22d8d338d9b19f1ae1eccd06f2d4609ee0871ae2d8d338d8f33c5acc3)
(ke 5 8 0xb585aafa618ef0ef33c3d4679b61ea2d636c644bd1832e4db3d46a8ef5a4bf))))
(br 162
(br 105
(br 109
(ke 5 7 0xbd8ca8b923c9d1fa12c5ccb92be5f85cb1e18a334cf)
(ke 5 7 0x8b82ccb91de31e2be5ccef14e2c4599c6b599a678c3))
(br 140
(br 97
(ke 2 1 0x294d7)
(br 124
(ke 2 1 0x678d5)
(br 103
(br 107
(ke 4 6 0x334548b596a334518a966d770de14a334bf)
(ke 5 8 0xc78e30a511a346778549625d4e30ef56463d911eebb99a11a5c8254cc8e3334d5))
(ke 3 3 0x2f6668ef5ac9f))))
(br 160
(ke 5 7 0x1b66357132263d5f036d7157ced0a93f427c2e65f98b33cef)
(br 170
(ke 5 10 0x19a5286691a7199e2be7c96a3bc136719ae284678b597e5dc2d4645712f6af9ee2d6779aa3b42a4db)
(ke 5 9 0x1c633571177355a10b35c4be862cd55b4f72ea1c6c8865cdb19b1b6bf86d97b5cc5ac6a97b3bcbf)))))
(br 166
(ke 5 9 0x2544756930257458c3348b8698bf30c768d295d3bccd1a613e574813345198a2a4cf4c4f1)
(br 152
(ke 5 9 0x6d8679c634d970d33c42eace9911915c4db2f410e34cdb1e26785e9da7e82a4c90cf2f4ef)
(br 142
(br 126
(ke 5 8 0x7799e34c6b82eca131c4488515a31e4089f5a4ca98f18f33ca932458433d8b2f4db)
(ke 4 8 0x39992678bd3bc6d84b86499e19e6d9da548b5))
(ke 5 7 0x1fa63c678f135c21cd72fc6b8db2fccf3f43b55f0a906dad25e86795f3b45a58d2e563))))))
(br 175
(br 156
(br 122
(ke 5 8 0x35aad9be618bd16716d30cba8b3b4215a5b986ad9a63b42b4356b697e6d834dad0bd93a5e8274d334559)
(br 162
(br 90
(ke 4 5 0x30d675f4b39ad2c43e45f4c32fcdf)
(ke 5 7 0x17e6f8f92fca09b652811a699be61836c628a094a6f8e32e436c564294db2aced))
(br 97
(ke 5 9 0x17d2ba162528df2fa5f8e28ad9beb38789eeb68ba9673b450463463ada6d82ce5ec2fd5d314df17b3b559)
(ke 4 4 0xac8b19b6244d316a718ed))))
(br 162
(br 105
(br 109
(br 102
(ke 4 5 0x478872ec2ecc31621422a4cf)
(br 122
(ke 5 6 0x4e8a9095354568b69725489d0953545681749d2e56704e9aa2a4a1)
(ke 4 5 0x37dd32e65c84b84a97237d8b1811aa2a487)))
(br 122
(br 124
(ke 4 6 0x10e16962cb990e5b84eafab382d43f96e21cbf)
(br 85
(ke 3 4 0x19d74d5918631a30d67)
(br 97
(ke 5 7 0xa10b70935645649562c17b674c59852855b1d31263165d8776e46f97b18ead856c8d2d567)
(ke 4 5 0x16735a16e62c9359d852e213a2dc95))))
(br 119
(ke 5 9 0x59ab2604b59712841bca916266826cb124c10e2444d967354ab)
(br 124
(ke 4 6 0x1becf9625a8c317216e21c9518aba967)
(br 113
(ke 5 6 0x7317124cb13541624399a15924462cb910e5b82a45999a2e4cf)
(ke 5 8 0x2d45f8a924cc319e62856cc599e2ac564c33342b662d8f1715642c4930c3126b383f95b5ecd5))))))
(br 95
(br 119
(ke 5 9 0xcd17135a66b662aacf8cf98a678d5067ccf3346aad612226d7b)
(br 109
(ke 5 8 0xfe2a46f8a9294d103c8b7294d51fa2e638232854ada3b633eb6ace7a87e8a930c5ccc5)
(br 111
(br 173
(ke 4 5 0x4d9aa1aa4397569ccfb025fcc2b2e5ecc3)
(br 177
(ke 4 4 0x19730d85122c292632eb68d574c26d9719730d7f)
(ke 5 7 0x17b0b332e2aa4d98618643826cd50ad30c915eccb9560c30a1244d50c331493)))
(br 122
(ke 5 7 0x5ac59c4983c99ab6861893342b38e0b223456d2740de24c6b2441e46685b893244a1)
(ke 5 7 0x12650916b59261065b8b587327d9f09358c5b4488488e22dcc30aaaf65fc9b)))))
(br 160
(br 109
(ke 5 7 0x30a3444794a09d30d5515a6ac5896925d8b0c5ae26145294231618528456952274b9)
(br 123
(ke 5 6 0x913444e8d68d131e614b50b6b3a336508c8aaa362c2b1a64458d8f5ccd5)
(ke 5 6 0x37c2e45c996152679da16268aea0a93b45a8354e32c591)))
(br 140
(br 109
(br 182
(ke 4 4 0x3446a9a22a4ae8c099159ccd)
(br 226
(ke 5 11 0x34abac09422ac63c950c6aba62c63c9527c604a9063b0252854962668d5)
(ke 5 7 0xcd99135a13ec686f9862c4cd14d0df33463cb917f322615630cd15a43821dd330c7b)))
(br 97
(ke 4 6 0x629223425a89d1aa2ba668d1)
(br 124
(ke 4 5 0x3dcb52e426ce317d2da528d5)
(br 106
(ke 5 7 0x4d98e1366f96d0b138c599c66746b58d1be3826b471b025b4cd)
(ke 5 9 0x629be1c6528b50488955645b92237c6b5811815b44a8b6952c78b9977316ae82d4951666b45495d38ccd)))))
(br 90
(br 113
(br 91
(ke 5 6 0x2aa26c5a49116d1aa2547d3dcb89ad6bcc589109b5b4b1)
(ke 5 5 0x2da669621364f9ee136669aa19a11a2956d16d2c4cf))
(br 122
(ke 4 5 0xf92ac4f893334ad8930813dc274b68a92c4c3)
(br 111
(br 123
(ke 5 7 0x55ac6b1966678439633542ad7b0b30e261831ebfaf64d82da4d8cf24c6845a56d30d8b)
(ke 5 8 0x65ace0a5344658c5024cc55b44e98618a4d962081234cf1aad0856cd505998a67b1e136528618cf2a4cd))
(br 72
(ke 4 4 0x2dac2b425a4c69f219e2dcd1)
(ke 5 8 0x35942142418508b71ec5a4cb1a219633463cb194a3456d0c5ada5c85b8b197f5b49b)))))
(br 109
(ke 2 1 0x5b4cd)
(br 123
(ke 4 4 0x14a24437ccd0d530c5fc9b)
(ke 5 6 0xed18a2b237cd519765c638bb3b42443b4bb9526799a17731c3549b1be21cef))))))))
(br 142
(br 90
(ke 5 6 0x63d835a435eb69ee2e23dc5a4e363417963cdf38c5baaa5e4c931ed68498b73dd75)
(ke 5 6 0x1da2ea3b4c91c67e8438c91da294df1beb4992cf99eb48c73b5750ed3f4a9))
(br 177
(ke 5 7 0xf12f25b5ad0bc96d3c5712ea1b63b4b685aaf25c863d6d0b962d69)
(ke 5 7 0xf25e8ed2a478aea2ea7e8c29756342cc2a5c11fa2d569)))))
(br 160
(br 162
(ke 1 0 0x18f)
(br 187
(ke 3 2 0xc39e24e4b1)
(ke 5 8 0x18f0c33062dc6796a3b51d33eb480cf35c7eb1eb6ade0cb97e8b8cf1170bf33c30e6785f8b760cd763d63)))
(br 166
(ke 4 5 0x31e78866b0e2e66797718f37d1951434d5d)
(br 158
(br 140
(ke 4 5 0x33ccf30eb58f118619a30cdf)
(br 120
(ke 5 5 0xd534c952fd832dc22d6363c378b163cd733c5f4bf83d5695acc3)
(ke 5 6 0xbd2d4b73d45e9866b8cf0cc9ea6a823ce30b498661d830cf054ad230cf55acd3)))
(br 162
(br 187
(ke 4 5 0x1792dc679c66a96a678f91be3b555)
(ke 5 7 0x2d263cdf2fc8c85f86fab2334d30f52aa7c9592fa554d30d35cc0cf3358f4656b))
(ke 5 9 0xd72fcdf1da34c6fcbf8ed5a4c32e661c18733cf11a6c786183b4f155577))))))))))

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H1_R1_H4

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H1_R1_H4 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H1_R1.H4 := by
  intro c hex hav
  obtain ⟨s, hm, hr, hb⟩ := hex
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact cube0_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube1_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube2_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube3_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube4_ c (not_goal hav) (factMask hr) (factMask hb)
