import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H4_R1_H1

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
private theorem cube0_ : ClosedState 279 (0x2c000501000000000000000000000000000000, 0x1040011053003a00001000000000000000000000000000) :=
(br 154
(br 176
(br 100
(br 117
(ke 5 7 0x856642cc63832cb327c11e4596a157724ab9875b5752947d0baafa27c9d)
(ke 4 4 0x679e634c7d33c698ef4f456c9d))
(br 92
(br 78
(ke 4 4 0x2cc9f32ceb302bea7a34cb31a1314e7)
(br 158
(ke 5 6 0x1a10b32b6dc8d49a5075bb2dcb0211a42b025999e11a698599ce0c739c55ccf62d99)
(br 70
(ke 3 3 0x429812cc6658b)
(br 62
(br 190
(ke 5 7 0x5d4ad9a95d4166479a67397513e61ceb1a5684cb0b89a9372ba86e5a555ccf05d4e729581)
(ke 4 5 0xc5981342624306ad9a16e410a2b6d6ae661d99))
(ke 4 8 0x31c33dcd352684dc90a598c596a0a55d4c5)))))
(ke 5 8 0x604448b332c32cb119e17521a4c9a2315a90434dc912468c53056d13a29599)))
(br 184
(br 163
(br 187
(ke 4 4 0x15734a868e755dcd1575b599)
(br 100
(ke 3 4 0x3a4599d62ae778f3)
(br 204
(ke 5 6 0x2945d4b939cb98759964f8cf1a65c8eb0b93045296d39d57)
(br 115
(ke 5 10 0x30e9e8baafa695a5304c399621aba8ab1e62da698ad8356adaea8693d2da5984f8c50bdab6598d3274b9)
(ke 4 6 0x69867972758d327c33cb11b121a4f4e9)))))
(br 167
(br 117
(ke 5 9 0xf534c6ac3a454aae324c363cc18ba8d330e798469a61ecba89d09d3cc61972304e7)
(br 173
(ke 4 7 0x13aba8c169430d8d39c12ed28ab2e44e9ce3d4d3)
(br 96
(ke 4 5 0x7390d0c339cb93b4b68c9)
(br 103
(br 177
(ke 2 2 0x624d78ef)
(ke 5 8 0x618d596f11a5c96d6347a810a738f32e58134c31a2a4b6b127b8d085c9da35660c61a1a63575))
(ke 4 4 0x32c3c98e32ce70469a632ce9)))))
(br 171
(br 117
(br 115
(ke 4 6 0x31423cd313e31d7523cd313e1a64e8bf434b9)
(ke 5 8 0x152c785cb3231e7481f4ed0ce9de4e9921726cc8308d24cb98c330427cbbaea1922a4234b934ccf))
(br 119
(ke 4 6 0x2c48d654529d23246656d)
(br 115
(br 116
(ke 4 7 0x2e46084699e5c8b1182698634b114aca8c3)
(ke 5 9 0x9d09d0974343e99619e479a630421a69aeadc8634be96d32c32d0d6646646986598a4d83e8d130cb9))
(ke 5 9 0xc30b9182698cc8b999327c2e427ca9192698172c69a658865aee04f972cb98d1822bccc952878e930ccf))))
(ke 5 7 0x1a13b25cb1a30ad4839cb97243566585c9ce34c2ee6786599631cb93fc63499b4e5c9cecc833ca93dd5b))))
(br 192
(br 92
(br 158
(ke 5 9 0xf30c119e738599d610f33cc719630c33cd79a673aae19eb796b0658679e6a5ace1771862c46599e3fd63)
(br 182
(br 165
(br 117
(ke 4 7 0x59b72684c48699e633ca3983)
(ke 5 9 0x738d098a30ce70e731c39ccb2cc1ce658b30c1a1e558739da3cccf0cf1ce608af8ab19e304d3))
(br 167
(ke 4 6 0xa39d630ceb39c30c6894a34c3ac739821ce3cccf)
(ke 5 5 0x392614c10c13acc79d6685c9614cb684698eb66557)))
(ke 5 7 0xe733d0f1973ad4b14b1a159d7d0eb0619d6be8b59cea783acd0afaab85ace71d655d0d)))
(br 196
(ke 5 7 0x11a2954b3445b4a798b29e32eb9ada16d52d670c699d52d6333ca9)
(br 84
(br 220
(ke 5 6 0xb6ada67a9e58c698eb5b4c1ada5f4cf52c3ac67875aeaab85b4b398651c34c33d0f55d3d)
(ke 4 5 0xb31826984c9a209955ceb0a593d2c4cf))
(ke 4 6 0x1865b557304d31d608d5b4d1))))
(br 182
(br 165
(br 100
(ke 4 5 0x2a6679771d6ce8cbb16b98cb9832bc7d)
(br 101
(ke 5 5 0x7aaee478bb8e72843cc67ace0b969cbb82ad7743cb3)
(br 115
(ke 5 8 0x15e598b92cc5096a11e588c70b930c11e5fcb334c2fe598174b923cd1)
(ke 5 7 0xab1a67a8b33d45a8b105d2e45499e142779a733c33cf31d634d73))))
(br 167
(ke 5 6 0xd117233c8723ce707591e33cf50cf2843acad8d898d33ccb)
(br 177
(ke 3 4 0x16f6f4c9a1e6795b)
(br 179
(ke 4 5 0x1ea32c3ad3b3625d454d8d)
(br 198
(ke 4 6 0x345735cca133c22ccb0d5ae6598438ef34d53)
(br 169
(ke 5 9 0xd35bc33a428b36643450f1e632c324eb1ce458b79a6de85086786796619232ceb2b6b98cc8b939d75)
(ke 3 2 0xd35bc3ad99)))))))
(br 167
(ke 5 7 0x3b452b1a3ac65867b2ec78698cb6ac31a67867b561a632c1a6d289d2e431cc356ce7)
(br 118
(ke 5 7 0x6985c99e142658e71e643c75ae663c7382e4cf28553)
(br 173
(ke 4 5 0x618ff0eb33c69854ceb32c33c3e8d7afa274e7)
(ke 5 7 0x3acd08cf32e2e5a90cb2746ac33ce7434c186584eae6c6aa631e52d63))))))))
(br 176
(br 100
(br 204
(br 157
(ke 5 6 0x215dd6c4518eb0ef1d6abb2ac58d31fe3cc75ada2ae1d33724f9893ada5)
(br 171
(ke 5 8 0x28c5f8b993e294eb51c51d170cd5c430451d6d14765553)
(br 185
(br 66
(ke 5 7 0xd31961670b328c51c9e98e7f99e0b27796d356a99835e5794749313e5986b59362d473125dceb)
(ke 5 8 0x60d1d2daa5863a7e4f433cd328c638ef0d515e798519963165e4628b307d0f2274cb3ad47))
(ke 5 8 0x23a79b3ebb9873ac3aca351cb585b57554c54cb6a961770f328c63a8e4fcaf))))
(br 134
(ke 2 1 0x33cd3)
(br 210
(br 157
(ke 0 0 0x0)
(br 163
(ke 5 8 0x3e8cb3acb69b932cbc8e48d52eeb9ae235a4a834d711d6ab8d1)
(ke 4 7 0x1261a25796d27ab98cb57c27e5ad7356cab94f)))
(br 186
(br 104
(ke 4 4 0x51d951775b4ad0b316a2951d)
(ke 5 8 0x1b95f41a63ac764bc99a32a65827cb33ad471791de65863ceb52d1d165ad))
(ke 4 5 0x13f296d6a3a16abe8cd0bbb0e16a9f8598c53456d)))))
(br 92
(br 104
(br 179
(ke 4 7 0x27646953189474d28cd153276d68c088eb326953d)
(br 197
(br 159
(ke 4 4 0x312a39a139d6d16b34a5dd3d)
(br 89
(ke 4 6 0x2a657d4b5dc854f446873a3a15e66a8e1ce3cd3b)
(ke 5 8 0xe728e4746856d0ab9a69e82c88f24ce73042d4428ab11e27a126a59e667851ce72ae4ed77)))
(br 89
(br 102
(ke 3 3 0xf313ea399618d3cd3b)
(br 82
(ke 4 5 0x31c8d2d4931ce11634831c14ce717485)
(br 142
(ke 3 4 0x11a24c7391ac6975)
(ke 5 7 0x3326945c53d28ed28dc96ab691e4f465953296c691a19e19e9e86848d31a3325ad3d39c85))))
(ke 5 8 0x2e824c7f21e19e32cb5234699ce4ec46879aee30cad1773346642358d2ea6251d))))
(br 105
(br 74
(br 115
(ke 5 8 0x8eb1e6953d03eb4abe86958b634628758c118a23c9d05d28e31a4c86289d23cb317d17d51d79)
(ke 5 6 0x146162c09629fb1228e8eae6162ab9530ab13f2c53b))
(br 44
(br 204
(ke 4 6 0x39d6b234498c70e7475470469669d953)
(ke 5 9 0xba98d1ce4fc334c09b9614614beaf247465aea27ed287531a23a428cd0cb235ad))
(ke 5 6 0x57cc751c39d572a619639d4f07398e9f824cbe93f179166235470c585)))
(br 115
(br 99
(br 158
(ke 5 6 0x2cd7f34a166c098d06bd7f51cbbb321e616227e678932cd8b)
(br 159
(ke 4 6 0xb89e617f6957116b6647d2cd6d)
(br 155
(ke 4 3 0x126c694a5ac7d2d61acad)
(br 167
(ke 0 0 0x0)
(ke 5 9 0xc2abe694579751f45d51d0f32b54706cd5f2cc5d430ac097532d4756c07d694bca8e30d5716d0c12b553)))))
(br 101
(ke 5 5 0x634b327d3b1664fa8ecc8bc859a8ec28ad8eb27cab97551d71)
(br 97
(ke 3 5 0x15324599182274b3)
(br 103
(br 158
(ke 4 4 0xc098d2cc2cd9914b09f3ad8b)
(ke 5 8 0x604c69892148eada51c5293e296c6b3211d2cd8517d13f2ccc6859a3ab88d282354b63495))
(ke 5 8 0x18d2ac1564fada274dc9a12fa16ab88fa6342bc60971234684be971274b3)))))
(br 103
(br 171
(ke 2 1 0xcb54ceb)
(br 74
(ke 5 6 0x16ac68c0a7a18d2d51d0fa234f323a27ac695e2e60fad69a51a54f485)
(br 101
(ke 5 7 0x8d5c4a596a2be52c4757130a5aa8e0b551d5313d11ab59161473ac9f)
(br 185
(br 184
(ke 4 6 0x3358b3121e659caf4fc0f73129f9664298d)
(ke 5 6 0x6710a13ead8488932ac234c11472bc10aec84fb4219a608639a70429267b89f66459))
(ke 4 5 0x23451d9930aa594f28e16a3cd3f185604af)))))
(br 99
(ke 3 3 0xa512627d47)
(ke 5 8 0x13b07f859a8e4c99630c4a855d530685996953b1531472a6599472a652dad31a5f57932c9f))))))
(br 76
(br 104
(br 204
(br 66
(ke 5 7 0x5ddc351cc593b2a6b68a3a7a13e06b126488a539d0d)
(br 192
(ke 4 4 0x32a28ed6ad6ada8e6256d1a51476553d)
(br 234
(ke 5 6 0x244ad51c9e82342ab2a21a52a7615e598cab265d54718352d1d)
(ke 4 6 0x23a2948d27e56c86ada15a28eb6aea1475b5a5))))
(br 198
(ke 5 5 0x24c9b90a2353b2cc4eda115b21a5fdab342afa961b356d532cd89)
(ke 5 7 0xd7a76d6b023aa8e90d02cd5b6b421aa3b4ad4831c869ad51d75)))
(br 106
(br 198
(ke 4 7 0x32c52c56c696b42764abaad496666454d85)
(ke 5 11 0x2cce751dd56151d11d6542744ec8e8b29e9a5063a8e34256d6b2ae4ed6d6641471851b51d66495))
(br 105
(br 86
(ke 4 6 0xd6b023e859ada4742d6ad93f6246d)
(ke 5 6 0x1811b456c9506d4fc2da274594759911d2fa4a9821664fc274be96d30585))
(br 115
(br 96
(ke 4 7 0x4740eb51d1d27a59996cc979)
(br 90
(ke 4 6 0x498cb14a30c32c5930a0af47495)
(ke 5 6 0x15a274ad2cc16656b0a11d2b452ca39668685d50d254a3979147434ad31c166cc84e8a5434c3)))
(ke 5 5 0xadb329d856d3b2d50d1823049f2cc23a56af22d547)))))
(br 68
(br 212
(br 134
(ke 3 3 0x68a8eb993b)
(br 197
(ke 4 8 0x5c49d2cc588b51a217151d730cd2bc3453b)
(ke 5 7 0x68b1a28ecc91e196c79a23554b6344f42da9f86aa7ab8b3225473b1a344cc8d34ecb3)))
(br 204
(br 82
(br 97
(ke 3 3 0x2e2ab8a9a961a239d3b)
(ke 5 7 0x1227988514611e434af34451cf321a54c4dc6b5475c5730ef1473ad570b34eccd))
(br 102
(br 40
(ke 5 9 0x659662cd730d355c9f1ad1664749315ea396b1ad30a5c55303acb317e4f8af15b30d3b)
(ke 5 8 0x2e6a38599962e6ad8a3aae2e69f8c39af32c57a8e2cc698bf27c61a7628eab82354752da1))
(br 104
(ke 5 9 0x5797718211a1b4b347452d8d21a2440aa468558a5851a8e4ecb313b435b95b45b485)
(br 96
(ke 5 9 0x1472da2762b66a91d2cc8686a8a586aa8e8e8a59472cd6d2342147551d4f44e867a1ad081aa9fada4f571)
(br 78
(ke 4 4 0x474cb51d672fca3a3a599aa1892b4c3)
(br 103
(ke 1 0 0x91)
(br 105
(ke 4 6 0x2b64fc6a8d2a8e1712b53d65413b2cc6e5472b56d)
(ke 5 10 0x5dcd7839c54ca587587f6bd9551cb6996569661670e72ccd52fc56cab82bcb332cc3))))))))
(ke 5 7 0xad65439c4a9aaa5856c954ec2d6ca886ada69b1a29665827652839d4b47486b1a5b4d1)))
(br 188
(br 115
(ke 5 8 0xb321adc94b31c31d7105698e588295ad181634c50a395a0fa4ecb132c294c1)
(br 105
(ke 5 9 0xcd305471470b9a2e4f96613e498cb51c619d618127d5b14755c57c304ef54c6842b4eb0cd3053b)
(ke 5 8 0x13e30cc2813eab8cb54c2e6d698132c9f0ad31c294c551c13e35a634cb334664c34eceb)))
(ke 0 0 0x0))))))
(br 200
(ke 5 6 0x5dcd51a27f8a919228e28e73902932bbafa28e33c75b72ab95f)
(br 192
(br 163
(br 173
(br 116
(ke 5 7 0x13a4e8c13ac304d327c32c739661721967f8eb31c744cf)
(br 92
(ke 5 6 0x758e735e1ea142d299e1ce698234d11eecf8c733c7585fcc739cb3)
(ke 5 6 0x32c5996632c698eb19f3526795219e049966688e726599)))
(br 181
(ke 2 1 0x34ce7)
(br 116
(ke 3 3 0x34c5f49f304eb)
(br 84
(ke 3 5 0xeb27e615b91665c56d)
(ke 5 7 0x39c698664cf1731a67397235a31cd09852d4c28dcaae3a21d6abb325c4684d12e56d)))))
(br 165
(ke 4 4 0x33d8f1d21ce33274afa0e933d83)
(br 177
(ke 5 9 0x2d4cf5c43a4cb3fcc18749995f4c7832cff4ec6156b)
(br 179
(br 173
(ke 5 13 0x9970cc39965989f1561d25f9fe2767585f8659fe6187f96b31c2fa4f9a62ee5f4c187bad6664cf)
(ke 2 1 0x34ceb))
(br 173
(br 157
(br 104
(ke 3 2 0x26e4799639cb3)
(ke 5 7 0x1952a47b86599927cb93ac2cc2e4bf9a67387b8e730427c3a49d09334c7397e17e27cc3))
(br 181
(ke 5 7 0x9f8c11a233e5bc8b0b361cff32c2e4d30c31661165a8cb0e939ccf0d30b92ee6782ccb939cf7)
(ke 5 8 0x33c5f4bb8d117732cff0e72645dcb31862ee659fe13abe8e73a434583)))
(ke 4 6 0x1a630ceb4ec3a430d3b39c5dccf0c10c13bd6b))))))
(br 204
(ke 4 7 0x146598b91a232c619fe19617231c7f8eb5cd47)
(br 175
(br 198
(ke 5 10 0xcb1a612a678ad8bba3a4e8af1422d4469aa23a638b596333c698214cf2e4e9)
(br 116
(ke 5 9 0x33cb3214614cb0cb34cb108d2e43fca918230a4fcb5)
(ke 4 6 0xe71965ece716333cb31a62de342bd9e619643ca9)))
(br 163
(ke 0 0 0x0)
(br 198
(br 116
(ke 3 4 0x3fdab1a62d673963)
(ke 5 7 0x6bc851de5b4cf344758f72da34c7aab62d6344698d78b59ea5acd799e39db956cb9))
(ke 3 5 0xb519e5a8cb1723a4ff)))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube1_ : ClosedState 279 (0x2c000500000000000000000000000000000000, 0x1040001053003a01001000000000000000000000000000) :=
(br 102
(br 186
(br 172
(br 117
(br 93
(br 169
(br 193
(ke 4 5 0x2e6346a58ef24c61b4e4cc5cd43)
(ke 5 7 0x5cc32d771a355c4ccb9979356d394126e5cdab2ca5bd9905ea8250c73ccf9574dd95))
(ke 5 9 0x5cd0d0c352c998b0a8216eb784354b266172a185ea6ebb8b9b9630ccb97f2ee68d373064ccff))
(br 203
(br 163
(br 99
(ke 4 4 0x9f2ee35ec98869995cc594f3)
(ke 5 6 0x19e66ca75dcbd3fc3fd7113e5189309b33c53a1a14327c52d0d0b933c6947d9af3fd99))
(br 155
(ke 5 7 0x1771931ab31e7986090d332b999e3327998f2f4332c7aae5946a5730bd5dcc3)
(ke 5 8 0x1726785e8cb31e618cb6bc434ccae635e10665aee7f94f0a798e31e31c4359930c1652e59933d4b)))
(br 71
(br 171
(ke 5 7 0x30a595433469b986186a58b763c6bca5aee3057918f4dc615ab2de50c5e463d854cd53)
(br 136
(ke 5 6 0xb7999306a08c363cc1b065dcc7b0a665531993064354b)
(br 101
(ke 5 7 0x539332962965dc29c53a9649b1ea9861a9e1af54d5b0b6a8253d6f)
(br 178
(ke 5 8 0x4f9263fca98f23ba6759920407963dc13323686184fa9656ca78a9a6e8686d58f143664c1)
(ke 5 9 0x19e30c4f90d1435dcb794f2a619e9b89b8c2aa64354b)))))
(br 82
(br 167
(ke 4 7 0x102659954dd8554c504c709bb0a6188128454d43)
(br 77
(ke 5 8 0xcd83c89f1e4c71531c46d04f877aa643c791645e83bc878f227c8104faa6274c1)
(br 182
(ke 5 6 0x1792865ea360912f4c70a98f24088798f2fec2831d4b0fb66c66ca5aa650d99)
(br 101
(ke 4 6 0x2cc54ca130aa995b10f5c47906530456c81)
(br 64
(ke 2 1 0x888a1)
(ke 5 10 0x3823c8c118f33250828e54d9955c888b20b22fc63aa618e9b999236508fb09d18e59b0a2864dd71))))))
(br 60
(br 236
(ke 5 8 0x19f29e8d96126e236ce827d1b0c32ee9b89b95b3fdc11af08eb5ec799b26eb8863ca7a8e3fd0d)
(br 134
(ke 3 3 0x17351cb9a6e50cff)
(br 194
(ke 4 6 0x29e29c5993e26e5b85ba8e0fe27cf3)
(ke 5 8 0x126639da0ff2cc2ccc7324b9a8e50c7f93714343ca796e166674504a98a9a96e09710ff50c9f))))
(br 96
(ke 2 1 0xa58ff)
(br 72
(ke 5 6 0x16656c2854f0ff29ec28a79852e42f42f4fb58453d0d)
(ke 5 6 0x53ca13fca19fe5e844ac218629650a1a2e213e8697221a59481))))))))
(br 119
(br 103
(br 94
(br 96
(ke 4 4 0x1fe23ccdaa6cf93750c4783da6e58557)
(br 72
(ke 5 6 0x810a34dc6387fa86a096114154c28c69a8e08754d430f74dc8f)
(ke 5 10 0x142519c919223d371fc1fdc918e392ce971284388798a32e24089204997634c19cf32d4725570bb50c89)))
(br 64
(ke 4 5 0x50b0a22ca1366284bb0c728d9d66466571)
(br 184
(ke 3 4 0x7fa86a98c70c14dca1)
(br 80
(ke 5 7 0x2965cc3cd8554c5042c9fe2ae32e2ca6e1190c4c70b28a5aae478798592867f8304664c355d3711931c6d)
(ke 2 2 0x1432246d)))))
(br 96
(br 169
(br 101
(ke 4 6 0x43a663443c8bb27c11ea598611e274a5)
(ke 5 7 0x9d3244382ed8527c528b184489d34c27c449852ecbd0631469994f0892eca596530c2e65dcbb27ca1))
(br 127
(ke 4 6 0x27c5d8bba6e4f8bbaf63729998633651ccb)
(ke 5 7 0x17751c63c2f547584266296d796b284a32f42849f15ec18ccaca5085197a2bd7730d37)))
(br 187
(br 82
(ke 5 5 0x505412bd6f2a6658cb3cd996758554d4b1463cc6197a9b943)
(br 97
(ke 4 6 0x2ca2f53719d5bc6bd530cba6ea5943)
(br 94
(ke 5 7 0x3b4f319623c50c9d2c24dc890bb1531fe23c7992e31c91)
(ke 5 8 0x628a11242ec910f31e4a1854d9d2864dc8927c2a65d9430973ccc9))))
(br 82
(br 194
(ke 5 7 0x8789f1e69b84491e244bd0bb2846588f0795e5530659e6142a98508fb51cc7)
(ke 4 5 0x32d474749b824cc766c31c63a8e2f29994332d53))
(ke 4 5 0x54c798d3976a98449e65e89f)))))
(br 123
(ke 4 6 0x93664bd126489662865dc9996e34c2e4cf)
(br 125
(br 118
(ke 5 8 0xbd0bd5943fcc332628ecd848a825e95714126e31ca50bd18660b0a0b70b723c7f8c32f45f85c8a531d77)
(ke 0 0 0x0))
(br 118
(br 135
(br 99
(ke 3 4 0x244cf0a32e45288f)
(ke 5 8 0x30d3728650b2e9b9432accf050aca30ab99fe4f8c32ee508bf1a61433fccf1725e82f4bb18634cd1))
(br 127
(br 101
(ke 4 6 0x30419b50cc167c3044f8a113a60aee5057b)
(br 178
(ke 4 4 0x382bda865ecbd14131c5ecd1)
(ke 5 8 0x1825dd3330c25c4f9e62ec244c34dc33c63a8e19ea197a17619e2ed9f18e17630d335cc50d7b)))
(br 103
(ke 4 6 0x8d95317717a8d95367c5c825cb931cf3)
(ke 5 8 0xa517725c196c291e3145089999650d7727c1a25281ec8f2e42745cb0a63854c559823ccd3))))
(br 103
(ke 3 2 0x2e44897126cbd)
(br 105
(ke 1 0 0x8f)
(br 82
(ke 4 3 0xb327c32cc70bd0c732d77)
(ke 5 10 0x1110b72f450ccb0d5aee2f6ce9ab5dcc18b29735bd4113754c0ff504a9916a38bf89f52c27c6bcff50cb3)))))))))
(br 160
(br 117
(br 188
(br 60
(br 178
(ke 4 4 0x549bd21e6287fbf2705ad)
(br 84
(ke 4 5 0x37a5094a5b49f14ade99d32d53)
(ke 5 8 0x186878ef69c3327f8ef32c32c204ff29461461437240b5ade93ea987646cdc96b561)))
(ke 5 7 0xcb296cc9265bb663b45b4d68923165e9721a463ca980ca498bd54ca5143594a9))
(br 140
(br 169
(br 193
(ke 4 6 0x9f09f3d54b19e30c4999963c2fd11)
(br 82
(ke 4 4 0x888a166599724791b46ac4982cd6f32ca9)
(ke 5 8 0xff0f52e45498f24c33cbb3b4166b997731e61b560a13b46b58f0a14449f)))
(br 165
(ke 3 3 0xd096133c58583)
(ke 5 9 0x2944fae618a658c318f33c5c4548c353c4457718b2c22dd830b99fe2c2c787fade5dd67)))
(br 204
(br 68
(br 118
(ke 3 4 0x284658f554c64565)
(ke 5 7 0x87b1ad994a63cb38fe0feb08102b0b66b28b288105295219e40aa6ce87a9470ceb1e51d651a558571))
(br 178
(ke 4 7 0x50c8113ed98c5ae231a548764b93227699d)
(ke 5 7 0xb08498205612ddb30408c293ea99da2c2b8863d8f13e24ccb03288f24ca50a518323d1154ca9)))
(br 220
(br 68
(ke 5 7 0xf25e97162c5945e952054acaa3a364dc20452c6adb32a42e54754c5c561)
(br 60
(ke 5 7 0x366b094f2dc51dad29e51cb72045b4b38b298328e4093e13eb882955315351cc189b8ff594a9)
(br 52
(ke 4 4 0x17259ca928eb29610294cb2a553)
(ke 5 11 0xbb07d6b46b4bd2e229e13e2fc6b11e3146acb3295530628b354d4730627e322a38ff594a908f0ca53dc9))))
(ke 0 0 0x0)))))
(br 119
(br 188
(ke 5 7 0x6642f451d971532cad796b2a429cd59521e465aa658585)
(br 140
(ke 5 8 0xd3ac6196bb82956330cb594f065aeeb087696b12e19652aa616b29e50834c8f14653cb594b3d4cf)
(br 204
(br 84
(ke 4 6 0xb28931862ca4f86594a2ca32e5ac9f94267985)
(ke 5 5 0x33c34ab091e2c29b87a9770ee9eac28f55dcc288167553))
(br 194
(ke 3 4 0x19d23c9bb564fc54d6b)
(ke 5 9 0x3165e96523cb5847aa658cbd15e13723c7faca28eb587f996bb8b1879a6e3fd3f)))))
(br 121
(br 92
(br 188
(ke 2 2 0xa931ced)
(br 103
(ke 3 3 0x1656658d08131ced)
(br 89
(ke 5 7 0x1e42a4b51461711e4c70d63c8550498f22e8888f52044487357121599)
(ke 5 7 0x1ea5ccc2a8e634c74fc11268aee12e0d62c259d3f171224d11672a618eb28cb3b599))))
(br 84
(br 188
(ke 3 3 0x2d65e91e678b3)
(br 228
(ke 1 0 0x15f)
(br 89
(ke 4 3 0xc712635a7e49b3233223ccb)
(ke 5 5 0x34ccca226892e26e65dd126e222cc91e678438c71654dc0c759d4b6653f))))
(ke 4 6 0x13e6885196e33c769791791a634479)))
(br 123
(ke 3 2 0xb789133d99)
(br 118
(br 135
(ke 3 2 0x5c8bb2e4cf)
(br 105
(ke 2 1 0x5e8b7)
(br 103
(ke 4 6 0x172244cb93f594a91ea214214a1)
(br 101
(ke 2 1 0x66479)
(ke 5 8 0xab05597a638bb96e638ab5cc5c9762c651863866563594970d1152284a51652fcff0a917a3fcc3)))))
(ke 2 2 0x2a633cb9))))))
(br 176
(br 117
(br 163
(br 100
(ke 5 9 0x4e89f2e4cc89b052a22594b3164594594bcb5a4089f9650bf166d697a0e26957105f93a3fcc1)
(br 92
(ke 5 7 0xc28791776642f53f0c51ec5e85e8d22f24fb4a0d23058b6b419927462824cb31e5cd09f69571)
(ke 5 7 0x8695b15b204608d6ae2126d69822f462ca514ebc8594dc9c96b40fe5b95b5cca593e3045cca566479)))
(br 159
(ke 4 6 0x2ee1e63cd992ee5c8b8b1e1733fcbb8f332565)
(br 167
(ke 3 3 0x3065c4c7953)
(br 165
(ke 5 8 0x5e8182dc93e29c2d4cf63d79192182c1aa6366204888bc8c1172c785e99932565)
(ke 4 4 0xb28ab999325650c92f553)))))
(br 123
(ke 3 3 0x13f2d5472e4f3)
(br 125
(ke 3 5 0xc151c9f977089594ef)
(br 127
(ke 4 5 0x1654dc5bcb94fcbc9e61de5e547)
(br 135
(ke 2 1 0x32553)
(br 119
(ke 5 7 0x153464a38304bd32454d65594c952c9f8d78ab9af3254723c62864cc918f614c1864a8e59579)
(ke 5 8 0x13f2a628eb889f85997131d470934fcd10bd33cb90cf5e42f4c9)))))))
(br 188
(br 161
(ke 5 8 0x3b4ff3046f4798ef33c62c1fee79971427f9e6b98d6aa631ea59d63aa1decc8a99993ad93)
(br 155
(br 119
(ke 4 5 0xc78ff3ac146409572a65d8eb324cf)
(ke 5 10 0x15b02ecc943ccf1731fe768c308f1fe6798f05487935ade992a99d61827d8f707faa61da0a96f55333cf3))
(br 163
(br 119
(ke 4 4 0x1a6649992a6648813ac324c1)
(br 105
(ke 4 6 0xf31d66795b1d68d875b321e655875860957664b9)
(br 121
(ke 4 5 0x32e152518c70bd1af322cc83cb5eec9972a4eb)
(br 123
(ke 3 5 0xb95cdad14235a608a9)
(br 122
(ke 3 2 0x758c13adad)
(br 125
(ke 3 2 0x2fd733fceb)
(br 103
(ke 4 5 0x2a6324608319972e4eb0499d65aca9)
(ke 5 11 0xcb28c63b326b4cd99130e09f1e4a732e14e32e0f2538a99824fb1e06097a6b4ff6bc6b57f0632fceb))))))))
(br 119
(ke 4 6 0x6791e3b43ac8f1872ec60aa63ccc9)
(br 117
(ke 5 6 0x31cc7863b3267833d8f0cf6bd5318f32e19e608a727c0f2324c998f54d0f)
(ke 4 8 0x3166648d8a93b4cf1f63dc18f54ccf33231cf3))))))
(br 204
(br 184
(br 163
(ke 4 4 0x31c79b3a325972a59d3ac67591)
(br 159
(ke 4 6 0x18e66ced1ee1fe778cd9e628634ceb)
(br 173
(ke 1 0 0xed)
(br 161
(ke 5 7 0xb31a6d78c78a91af324ef18f10f6cc7f8c787f9866b4b90d32a4b76bc6bcc93ac2ee5ecf31773bd9b)
(ke 3 2 0xb1b5e62d53)))))
(br 118
(ke 4 5 0x51ca918ea59d643c13f2e54b0a951cf3)
(ke 5 6 0x13f13f6749b94b3cc7d456d3f1823ba674c9296cb86d14b2b69f8c12a4eb)))
(br 184
(br 212
(br 84
(br 230
(br 117
(ke 4 5 0x4998a368791472e454d37)
(ke 5 6 0x1a69f96f1b4b30b933cf315b3cc7da8e2eea18bda7e7686091ea194f28e4fcef))
(ke 5 7 0x3bc79a8632654daf51c1d6d78f350c2a675a6ece866d4327e2a69b840af631ced))
(br 60
(ke 5 7 0x4dceb05c89b2059d143734eb1f66484085d89b9d63cc638cb2e4ed)
(ke 4 6 0x19b1820d33045ecc150cef14f286304eb19d3ccc9)))
(br 220
(br 159
(ke 5 6 0x1821de30e304eb1e6648eb61c3fd8d33664451c60ceb674a9)
(br 167
(ke 3 4 0x191342634c198b)
(br 163
(ke 5 5 0x1d13ad87342182ceafe1d6649823b21d6d7952c58434c11cd3161d673d9d2a591)
(ke 3 4 0x5c8f31dec58f332553))))
(br 117
(ke 4 6 0x236c898b18b61d4711b0c5942d78b950c53d37)
(ke 5 10 0x13f3ec5f8cf1861fe638d3067a86879da1574dcef051b5e18ec894f0b3316a18fc8a94fcf3))))
(ke 2 2 0x62cc690d)))))))
(br 204
(br 160
(br 172
(br 68
(br 206
(ke 4 4 0x16567c759028d8ff21e688af)
(br 118
(ke 4 4 0x759776457319618636b0a32261565)
(ke 5 8 0xb3ac2644b786f4d9b22c7875a760bb8ef3442bdb3775651a96545ec5790f1de3ac3ac7d46d1fd85)))
(br 92
(ke 4 5 0xd52cc6786f47f3ac6947585710675b0a33ced)
(br 36
(br 206
(ke 4 5 0x2bc489c259857afe3dcb36141aa4099e306594eb)
(br 118
(ke 3 3 0x1a52f650b0a0c759c9f)
(br 85
(ke 4 5 0x1b4ff1ee598508f733c34cf3)
(ke 5 8 0x59da51e65985088133c2ded2b2259cbf9730598f22ed6f1fceb07096633c759bd59459443c284eb6cd85))))
(br 206
(ke 4 4 0x63b86c28b99d643c2cc63d9f0ef58d77)
(br 178
(ke 2 2 0xad3adbd)
(ke 5 8 0x655a1734694d0af65bc5ed951fceb1c11d66a5bd1b31562ee6582bc8eb66bdb0a1426942ce23d853aced))))))
(br 176
(br 140
(br 119
(ke 5 8 0xaf29c568a52c610eb98528af63cfb0ad17614a578b199647979)
(br 106
(ke 1 0 0xff)
(br 123
(ke 3 3 0xeb5ccb9b1a428cb)
(br 112
(ke 5 10 0x1663fc1667f8b35cdad1b49107f8eb24c89075b1a31cd290a0fb1b4af031a7f966449961126e585)
(br 136
(ke 3 3 0xc69ad30a14a2446d)
(br 101
(ke 4 7 0xd09125bc368792cc62979)
(ke 5 6 0xd098309f6cc16ec78599fec68448a513eca82e4c296e568da448b39222e49f0912953b)))))))
(br 68
(br 184
(ke 5 7 0x1733fc3fd65384234eb6b42cc67863caf0fb0ff6bd734fc214b2b16c69a5)
(br 195
(ke 5 6 0x2ccc2862d73655dd34a0cb2cad09e62bcb316562d8d)
(br 217
(br 117
(ke 5 7 0xbd9a52ee60cca85993b61432c3ecc5ae6c683f8a713e62d65)
(ke 5 7 0x499661664f8af1aa1ee185634ff0ff344e12f65cc579853ecc59de30a69577))
(ke 5 10 0x634d09ad10f2cc61885276758f71f635a1c2c6b920c33ecef05bcb332cb28af3cc7f))))
(br 36
(ke 4 7 0xb28f2688cf2e423414c595712e427c813ac778e1)
(br 112
(ke 2 1 0x52965)
(br 119
(ke 3 3 0x1ad294bb985)
(br 92
(br 121
(ke 5 8 0xd69d66345cc6351161c13f24c5359455818e3c8b2922598594932ce9f9a22cab88cf)
(ke 5 10 0x69424cc7b0e5dc9d98308f0b36b462d8d1731a69fb665b8634c5b0e4f8c69655c4eb))
(ke 4 6 0x856b4235110c5594fe9d61ad6bd8d)))))))
(br 178
(br 68
(br 197
(br 118
(ke 2 1 0x758b7)
(br 117
(ke 3 4 0x3667f9ad31ab8987)
(ke 5 8 0x18d1767f9c231a7d8bb8ce99e7784dc59b1a79809f344b33cc2ee5d9de1e65baf619e3bd0f)))
(br 87
(ke 5 12 0x9b89f0fb26e688b30da28c28d3f3fcc290f3843fccf08d9c2698699ea0d3234f3)
(br 219
(br 198
(ke 4 6 0xa199132e615b31371fece8ed)
(ke 5 8 0x384798ef16e708f31dee18618cf16e1fe28ce11fc33c5ddb13b452c52ced05b87f966a3b0e7590f))
(br 208
(ke 4 6 0x2963cd732f6d686cd437947b585)
(br 54
(ke 5 7 0x11a30cff1aa1d6498759863cdb31b328eb88548c896730ced)
(ke 5 6 0x46d773fc644a10ff674b387f87f9de204fb0758f35c4b3))))))
(br 84
(br 194
(ke 5 7 0x7f9667099d1b309fa8edb9d636e2bcef0a10c6972234369067698b)
(br 54
(br 222
(ke 5 8 0x3f8d12cc2ad436a43ad671e519ec583ad4319ee08678e10cf3b579)
(ke 5 9 0x4fc65c47a863cc7b8ef0cf3b4b5aee0ff50ceb1914fd8d))
(br 222
(br 118
(ke 4 5 0x810f3174688a111162ccf0c74fc6dc29d8b3ac7d)
(ke 5 8 0x3847f9c23e85d2cc15e708d34fc0ca7099e19e778ce9bb32650c1fc830cf62ceb))
(br 206
(ke 5 8 0x1da9f98e0a14fceb21e244450679da3869f8eb1f43bc3bd3f03c8c3314eb0eb62c5d)
(ke 3 3 0x13f4fce17744fceb)))))
(br 92
(br 104
(ke 4 4 0x1da7f96f2ccc6aee4fcf3)
(br 184
(ke 3 4 0x18aa3b5a634eb)
(br 118
(ke 5 6 0x9f93e7986399e4988b1a127ceb31a13f3fc75823ceb33c8118d1bd20585)
(ke 5 6 0x33c4fc5b8fe33c8108f16e5cca762d4727d873ac3dcd5))))
(ke 4 4 0xff3acb33fd7b0eb43c3b4c7))))
(br 184
(br 169
(br 122
(ke 3 4 0x64dad33a62c89)
(br 185
(ke 5 7 0x6b42f2675af0ff0cf3cc758eb6743c8a9294314ed5dd8d)
(ke 4 7 0xb78ea8d58f2eb952ceb1a734caaee35a67593)))
(br 177
(br 122
(ke 3 2 0x558b933ccf6b489)
(br 119
(ke 4 5 0x63c529fe33d7716b4fc30ccb)
(ke 5 9 0x4fc4fc508cb3b42245499e0b331c31e509cd31a5284496e5787f88932d7727e0b32bc2a4a133ce1)))
(ke 0 0 0x0)))
(br 177
(ke 5 6 0x674ff634e13fc779da43d770e118d18ebb9661732a4cf)
(br 169
(br 194
(br 183
(ke 4 7 0x1ab1da5acf5734142e6ae61fe14ae6a7631a8e911)
(ke 5 8 0xce9111ea1af73431ad796623abc8d79663fc77a3ace8699cf2ecff1de5ac79b16b9862ceb1873cd67))
(br 201
(ke 2 1 0xeb6f595)
(br 187
(ke 4 6 0x43c758791da3ad008f214232ca963446595)
(ke 5 7 0xde8850de98f634a11ea18f6f48eb7a1e6d68675bd52c6bc6f44f8f2c6ae635a35a6291d5bceb))))
(ke 5 7 0x3cc33d9b0579e63563d59b6143cc674eb39eb98d99e60cb3cced615770cf63d67)))))))
(br 172
(br 165
(br 194
(br 87
(ke 4 5 0x891e4f30c33ec384d31ee1121aa6083c889674ef)
(br 101
(ke 5 6 0xf308f197674eb67c4e96354c6383f9630c33048f3bc45d0f)
(br 73
(ke 5 8 0x1d64f8eb23c508b31ee6797f1530a12c62cccf43c594f3)
(br 80
(ke 5 8 0x619da5ecbb93e33c30cef0ab3cc182d09aa28e74d535cc306b983bd532ee419636743ac878f310668565)
(ke 4 4 0x1651da3dc799651e67d830d5723cef)))))
(br 182
(ke 5 8 0x778f31a15fd7308bb7e66c594f35ec4f99ea98a99867582cd9f3cc7d8579ee0c954c65cd53bd77)
(br 206
(br 185
(br 119
(ke 4 7 0x419862ec60942102628508cb294578d1)
(ke 5 7 0x1667993e1e6578f70f713e13e639d6102166798759ee67831ccf0b33ad0f))
(br 193
(ke 4 4 0xe199f2ee778e143c594eb)
(ke 5 10 0x1963ec3bd570ef31c304cf0ef3b431c708619de878f70cf18654ceb19714631c758d13cd77)))
(br 191
(ke 0 0 0x0)
(br 178
(br 185
(ke 5 7 0x38631ccf060b86c7879af605099e70a1e3526d443daf0a133ceb0c119e3acef)
(ke 5 5 0xcb875ac21565857b18321ead877b523ad4310f56d77))
(ke 5 7 0x286c795b30658473cbb8cb8fb63c1fc6ab1e678578cb99ebbb5e1773ac76a1e1aa3ac678a13bd73))))))
(br 155
(br 171
(br 117
(ke 4 5 0x1736144ed7f1535c5733464ecc7ade18f30d65)
(ke 5 8 0x1f634eb59850a122ccf31e64c1ec614c3185594c116f27cef))
(br 183
(br 117
(ke 4 4 0x2ca4ed3b31e79879aee2ca1e69d89d98f5ccc3)
(ke 5 10 0x6399e5dc5794618e304c33bc7b868867467a2233a5098e798bbb3e0c33bd0f))
(ke 5 8 0x2ccb32cccf28cff18e21e7687f8af18e7d8f71d50af43cef)))
(br 157
(br 189
(br 121
(ke 3 4 0x27c618d50d52cc2cd65)
(ke 5 7 0x66c58d650ab3847b8c99853bc20c2fc9f16769464b72cd83156121a618304c9594eb))
(br 171
(ke 5 7 0x3b4c29f60b21824d96f0b2b5eb09de30d8f1de5fc2c277ade2fc1066099b27ceb)
(br 207
(ke 2 1 0x1613acf3)
(br 183
(br 117
(ke 5 11 0x6946bcd2965584b993e32446820c9f30c27c8109f2fc27c8f0c52ddcf0b708127cf30c913e204b9)
(ke 2 1 0xf364ce1))
(ke 3 4 0x28cff0a33ec7b8ef)))))
(br 163
(br 171
(br 117
(ke 5 6 0x2e6cb8a5294468b993e13ecb8ce9af54d7104fb2e294c1)
(ke 5 8 0x18214a28ccb1062bcc119e19e4984f84799e699de1c214a778d30b7304fb))
(br 189
(br 119
(ke 3 4 0x508fb0a524c79943)
(br 178
(ke 3 3 0x2de598c90f31733ad8f)
(ke 5 7 0x9f63cbf33688a3a27c63ae6759936446e58518566cbb9c22b63dc7d9aa1aa614f3)))
(br 185
(ke 4 6 0xf3294eb1931da3c9d633cc718219331cd1)
(ke 5 6 0x3cc678c8aa6594579e6599de3cc3bca50ef344a30f30cf2eeceb3e16d294eb))))
(br 189
(ke 5 9 0x3fd1d186759651ee0ff3ac1a565ceb63d771771ee6a8bb9c2182354ef)
(ke 5 7 0x778851362e667b2eb8b1e7596355cbf96d2d660da31e62ae176758b28af3bd77))))))
(br 176
(br 157
(br 119
(br 100
(ke 4 4 0x16514e7d90a2943ac815e43058b)
(ke 5 9 0x35e12e3f91e05d91e30daf464385192b4464a70b2957224af17730cfb18a0fb144c10c690230579))
(br 117
(br 173
(br 79
(ke 4 3 0x5bcbbb4a2f22cc8943573)
(ke 5 11 0xc90658f22245f94ad691a19622460d652dc1267fb7e54cbb82256f17e324c3))
(br 140
(ke 4 5 0x5e49f2ee27c9f5cdad2ee9f953)
(br 96
(ke 4 5 0x16e27c5b8932e45114a2ca5b4c9)
(ke 5 7 0xd3ae635ac98b9966448c94fca98a985c9c94fc5337e5faf62cab9a7e4745cc9f18554db3))))
(br 121
(ke 3 4 0x1669f97b069a7e2987f)
(br 112
(ke 5 10 0xcfad628cb35cd3f18554c35e0b35ccbc976c6ab61572dc29428d3f13f324bf3ec4fcd306991256cf7)
(ke 2 1 0xad881)))))
(br 159
(br 136
(br 121
(ke 4 6 0x18d2e22bc8d13edf8b8b5a5c830e59b9a32577)
(ke 5 7 0x192598a303d89f31cab1727fae2d68c38b9972b286ccb35dceb0c91733ac5c99e0b951cd3))
(br 178
(br 92
(br 87
(ke 0 0 0x0)
(br 121
(ke 5 6 0xc396631c51cb7156324614b88d09715cc234ab1a161c93)
(ke 4 6 0x1731736cc5bb6651cb31b330e5c4c91735dceb)))
(br 121
(ke 5 9 0x6a96627c891563143ac5197b5c42cc2cc9f146d08c92246292609f224af)
(br 68
(ke 5 9 0x17b5cc518579f6192428a31a61feb993e33c34c2142b9665b85994734e366c798724ceb0a39f6324ef)
(ke 4 4 0x428ef0e15ecb71466996e5990a24ceb))))
(ke 5 10 0x1466a8d68679de0da7b8f307995e24c598b9093324eb1aa1d62bcf36b54703bce131ccf8eb5dd73)))
(br 155
(br 121
(ke 2 2 0x24c88953)
(br 119
(ke 4 5 0x18316554c2ed792ca5bcc315333d57)
(ke 5 10 0x448abaca61c56d730bcb5ec7aa615355c325655c4bb9d62ca30a594e13fc7d8f7)))
(br 163
(br 171
(ke 5 7 0xa35dc3163ec891920d3324c13bc6bd792e65dcb8bb216d3245c489294eb)
(br 117
(br 195
(br 82
(ke 2 1 0xb9911)
(ke 5 7 0x23a1662dd0d23aec8b331e3cd6570c891665dc8d1b32ee4f9531dd594b9088b2a5b4b283bd6524cc9))
(br 165
(ke 5 8 0xdf8cf1e6c79e6d9af2b996d3262cac2888afe3f82e49f19e324c1)
(ke 4 7 0x193694d79730cb30464b5a2225cca5)))
(br 119
(ke 5 7 0x5948512623c8c94657851996146bc87d9922e6594c7)
(ke 5 9 0x2e6594ff594892fc6383c8a51126587b99e708638498d52cc578cf3cc244799a6061cb33856516524cfb))))
(br 169
(ke 5 7 0x64d9360cbc867b5e0cf595853ac55c325651af32cc29de22232cf3)
(ke 5 8 0x15e33c3cc678931aa798619d633c60b1e21e182758ef32565))))))
(br 136
(br 121
(br 169
(ke 3 6 0xff11e61c6d31675985)
(br 161
(ke 5 6 0x35e27e166b998b2a4eb3fc5c45c4eb13f24c634cf2e434cab)
(br 155
(ke 3 4 0x13e548c71569f8b3)
(br 92
(ke 5 6 0xb317330e75857a9616b31c62b5a6356730a9f831491152a59da5c4cf)
(ke 5 5 0x638c3b3a2cd912a42ac4787f96664854a7e6388f0a933d4b)))))
(br 117
(br 165
(ke 5 7 0x43d530b9b1e54c63d8b27c8331630462c8118e0c12e4a933c31cc3)
(br 159
(ke 5 5 0x15b6ccc1b0e19e5cab669856dcf5cc3242e45499e2dd43)
(br 163
(br 100
(ke 4 5 0x59916c3966116679720f26389b)
(ke 5 9 0x6bcc58c65c9912e670c5cd970bf34262d87043ade30e4f832d873fc79))
(ke 5 9 0x62c619521fc6098b106549fe1525b8cf0429fe23cc90810c93fc62c5387f17333cb718d27cb9))))
(ke 5 11 0x2867f852ccf196c3943163143324cf26e54cad8648c74fcff3842a4708b30b345cd30a914b43ced)))
(br 188
(br 165
(br 100
(ke 5 10 0x6086797630cc13bc17275b422bc8d8779a628e7d8778609d687833cef1662bcf3)
(br 92
(ke 4 5 0x1da1a127c512b630419ced33ceb)
(br 208
(ke 2 1 0xc73b4ab)
(br 112
(ke 5 6 0x4f9d62841ecd696631edea8e56c5995651cab28e4799e409566799d19d2cd8f0a13b4a9)
(ke 4 3 0x9f1023b467902408cf3b4a9)))))
(br 161
(ke 4 6 0xeb63d7b5cc2a4ef21e0c93ad91)
(br 163
(br 171
(ke 4 4 0x3ec65ccb99ed79d618231cef)
(br 195
(ke 5 8 0x1963dc7daee28cd78538dd93ec78bf3ac3242fceb34c1520f2599fe2bcf3075aa63ccef)
(ke 3 4 0xe163cb99d61fe798ef)))
(br 157
(ke 4 6 0x1e67f8ef0eb26e204bb99277aae0ff3ad5b)
(ke 5 9 0x19e1deb582c68799e16333cef54c872ae18e498cf1862dcbb9d61fead8f3)))))
(br 159
(br 161
(br 117
(ke 4 5 0x11d0f3192599fe2ce63cb75cc2ddaf)
(ke 5 9 0x1fe3699e2bc558d30b31aabd8b9192798558649de3f83bccf1a63eca3))
(br 206
(ke 5 8 0xb9851b862e62dc518f35cd7717364cc72f61d63fd5b)
(ke 5 6 0x5cc62b5a35661cbdada1fed7b4e66c6a58356c6bcc8863ab65ed93)))
(br 155
(ke 5 9 0x31ad9b1e2fc6798b3ac33c61ceb3bc31ae79fea997707f9daad8f3)
(br 171
(ke 5 6 0x69b223bc1f6cb886b5e759a15b4da851d936446446cceb5dc19e428cf2dc33d8f6343ad776bd43)
(br 173
(ke 0 0 0x0)
(br 169
(ke 4 5 0x18b2864741ea7fb1ad79af3163259111d50d93)
(br 161
(br 215
(br 198
(br 84
(ke 4 3 0x1775dd8f0eb2cceb32e23ccf)
(ke 5 6 0xe11e63bc2e47996631e16e7f8799727584491a7a830cff58c1fe448f32cc386b38b963ccf))
(ke 5 8 0xf73dcff1de1fc3842a4ef28d77033ce128cbd90a0b321463cb7aee35a648b93ac5ec315ad17b674f3))
(br 205
(ke 3 4 0x3267a98f3665ed77)
(br 225
(ke 4 4 0xc9b427f8f319e31a3cceb)
(br 135
(ke 3 4 0x7f9a1322c689b)
(ke 5 8 0x6b433c7797b5cca38852ee4485dc83324799733ac60c63d731bf2e663c7c4225916cd771676858d)))))
(ke 5 7 0x6b4638eb1ad62d9128cf32cc6b4eb3226bc499d61d679b161d6b6b0e0799661fe7598f5cd7b))))))))))))
(br 160
(br 140
(br 117
(ke 5 13 0x13b09f9a14ec88b0a5cc5cccf1fe27c5b8c31b32cdad63c445835841feb9ae22a45854b)
(br 123
(ke 4 6 0x16e5ad8f1962e2b994b0b89fe2dd63)
(br 119
(ke 4 6 0x58c5853b1a69d93f2d6c29465cc658c32d6bb8cf)
(br 125
(ke 4 6 0x224579665dc768da2960e14fd5f614284a9)
(ke 5 9 0x4fd7303699ebc8b33565c5931714fd6115f1422cd8509319619eb99da27e0895c4e158cff)))))
(br 188
(br 60
(br 117
(ke 5 7 0xb8ac235a6f5ad20427d7108f13b64ca904e98a2041b4a932c2845cd8b61553)
(ke 5 8 0xe1070b267f8b09ee18519631c813bc58d772be32ced0b795f3cd8514b2c6584ef25c384b3))
(br 84
(ke 5 9 0xf330a2c6329961262bcfb1ee0a358cef2941fe709661532beb98af0af58ccf023c52b0e32c23c9d54ceb)
(ke 5 8 0x3261c2568a133c528eb5c4a115a3cc5c4eb14a1d6408c21bd204b90758b918585)))
(br 92
(br 212
(br 84
(ke 5 8 0x2222a6758558598d261475aca0eb444891d62fc6387599e2867f8fb594ed)
(ke 5 7 0x658fb3b412224c910f2b29e6688a79533ac59468454d851e4488799aa3b481))
(br 84
(ke 5 7 0x4454b0eb54c2cc75aca58c7d8b296b2c67b83cd4b2c605d316deaca614ed)
(ke 5 7 0x1e64085b9d63b4d6875ae254ceb1a63ec53ca99e60cb58c759da3c8b88a595361461)))
(br 228
(ke 4 7 0x30e18b6456329e29e645634fcc98eb2be54d6d)
(br 212
(br 194
(ke 4 6 0x32ce11daaf8c595f27eb28c5a962be5ad53)
(br 178
(br 117
(ke 2 2 0x3fc9b865)
(br 54
(ke 5 8 0x1633fcef1c2bb8b599e1de3cd3f0ff0d33ccab0cf1c14fced)
(ke 5 6 0xd29f8cf194c58679021de0af1fcff0ff38489044a7e33ced)))
(ke 4 5 0x326779535dc3bd3f1533ac444ed)))
(br 178
(ke 5 10 0xd797f33a3bc27e57b227f98b0cf1664fc7596e1713fc4084998e76830ced1ee3ac79a6e0ef2056b)
(br 181
(ke 4 3 0x778e13bcb8ac613763d4f)
(br 182
(ke 4 6 0x2ad8b13f3fcc59dab194f1850a53ad53)
(ke 5 9 0x6bc7f8f30eb1e635661ccb0a31967fae662c32d9158c39e7f95e53d71)))))))))
(br 176
(br 140
(br 184
(ke 4 6 0x6a8f2889fe1663bc7bad663d3f)
(br 157
(ke 5 8 0x1d63426982c53f3ec684ef04f859ae62acff05f9227d9c23422c4ef4fdad)
(ke 4 6 0x2bcaf614b338477ad607d9269f8c78ff6155f)))
(br 92
(ke 5 8 0x13f16513f5c42f24fa767589f9f62e24ed6b615112765953f1022ce4453f13f594a993b2ccd113b5e4f3)
(br 60
(ke 5 5 0x30a2a675877953614eb35aca8e156d3b18535a57d4b)
(ke 4 5 0x4ec678f32ae9daa6588a57247e454dd135a5c5b1))))
(br 212
(ke 3 4 0x3fc798eb50c3ad3f)
(ke 5 9 0x34e6146798b1d60eb4fd5b2ae1d62ccff16354c69c7a8b31a71e654833ceb1e61d6a99574dcb9))))))
(br 186
(br 90
(br 115
(br 172
(br 96
(br 94
(br 89
(ke 4 7 0x1a92e2448921342841c8dabe8fb)
(br 101
(ke 4 5 0x8f1d214230828461264428a98558875f489)
(ke 5 9 0x13263844a8ea38824e9a63ec8f1563a40d6618be8c733c7d94211234cd1)))
(br 142
(ke 5 8 0xd323c498f2224b31371776d4ceae21fea185c4cea6eea80d49970450c698699722cc5589d09d584f9)
(br 190
(ke 5 8 0x1cd68c9bb9a764c714a368166498a51b42ee6584dc4d16663932e089d09d15613a2e4d31662b4f9)
(ke 5 9 0x30a0726883c9f218e448491563fc3e44c8c77456d26e3699d0a10e2ce8894d4b886d1323e49d))))
(br 135
(br 103
(ke 3 2 0x2cca132c2ccd1)
(ke 5 8 0x16617a998932cc2f55b0bd2fa9994332c224c30bd2b66988685696617a156868b3224d1))
(br 99
(br 187
(br 97
(ke 3 3 0x21a2649b1425e879)
(ke 5 6 0x1e4758bb156b887f07b33ca39e62ca13aa3867d5356cb32be6bd3732e09d3a5851535b533))
(br 194
(ke 4 4 0x1325b48684889954c264c32f5ab)
(br 57
(ke 4 6 0x28440869b020a12f4910f2758a5)
(br 213
(br 103
(ke 2 2 0x2a65c8c3)
(br 89
(ke 4 6 0x326c997f186ad8a3a1a08f126ad9a228e56d71)
(ke 5 7 0x10d6742fcbd08f6cc51d710afb4654c21a2f4e930d5b0a9a9e5fc264408bd3ad9315b0bd64ca5)))
(ke 3 5 0x5c4688eb1e62b6598c3)))))
(br 123
(br 161
(ke 5 9 0xb31f2166678cb0d1a1a7057d07f2f410d33cf92e42ccff059a1a68814abe8ff72571)
(br 105
(ke 3 2 0x16152d0d23d7f52d7d)
(br 187
(ke 4 5 0x59afe868bfafaa5b665f4799812cc7db06a3933)
(br 104
(ke 4 4 0x2da314ce90d06d15a604b3)
(br 213
(ke 5 6 0x11ebe90d132204b32e2be9373ccc50b32f4a3a1a296478ff29e2e4cb)
(ke 4 4 0x15b5c48698a1027c8408631472cccf))))))
(br 105
(br 161
(ke 4 5 0x392be8679562fab8b1266c5985999e63d0d)
(br 213
(br 134
(ke 5 8 0x33652cf924c52d5b23c578578498eb2b6478b753c24ccf)
(ke 5 6 0x1267c8d10cf2e2a39f229668d5b5f43e45e8d7afab08be9933bd9d2b62fa2b4cf17d5c553))
(ke 4 4 0x54c3e57d2f251cf924c3e4bb)))
(br 103
(ke 5 7 0xad08695a4494323c4355310250850881122628b68812fa27c2050d2e4284bd)
(br 94
(ke 3 2 0x1422fc264ff)
(br 98
(br 134
(br 192
(ke 4 4 0xb989d144c33061ab14493)
(ke 5 7 0xa1a8624c725832b64783bb3a204911669b865a8e2e2a18f27f8264c353c51cbf))
(ke 5 6 0x33a33a40a6a2e4674815b43562055b5f42e4408ad54cbe89d1e4f903cafa20571))
(ke 0 0 0x0)))))))))
(br 160
(br 124
(ke 5 7 0x5b4b931619e19e47aa613aa989913a7a82f255aa6b696109d2e4d3)
(br 92
(ke 4 5 0x13a9a98a1f48e86595a408245891b9474d1)
(ke 5 8 0x9b97a2ad6d54c4e85b4bd26432e5e96d3442046147597abc833a6f5530c55b4eb30a3c8e9)))
(br 154
(br 124
(br 96
(ke 4 6 0xb68a17249d5f4b6b02584584618b31535e4ad)
(br 105
(ke 5 7 0xd5a1ac089d04493a488bc89d2c221a21581181174b930251cad91e0f2b0847af22dd6d)
(ke 5 6 0xb68c6aa654c5899ead85b4cf5e429e55d0d2fac08c097d15b5b561)))
(br 116
(ke 4 6 0xfa224bc9a609134cb34345e8c1)
(br 68
(ke 4 6 0x14f14f5b465b5612268aa61af21a5eab63125c8c1)
(br 92
(br 96
(ke 3 2 0x23d712746b579)
(br 184
(ke 3 2 0x10d53c6e557)
(ke 5 8 0x53cabb027641e55b181181445c916d16d604725572b62b5b917d1b95b5610c5ada2cc34d5b07543589)))
(ke 3 2 0x52b7264d6d)))))
(br 176
(br 124
(br 163
(ke 5 7 0x5c8c5b025985c9d62e4b31d61cc4e9820813ac3acb91666785e862cbc91e2cd1d18b5b4d3)
(ke 5 8 0x59467a3abeafac0aca356305830ef54c5f55f14a1b118b3051d1ab2ca5e58163d4b))
(br 188
(ke 3 4 0x18123a1e4608b9)
(ke 5 7 0x13a47451db947423cad344275850c520421a17a9f8be862a1a182d6a8e0cb2f4816a499)))
(br 92
(ke 5 8 0x608d362cf91025e468a3a1433e57d07aae25e45e4c09f21a24fc344f9624ad)
(br 124
(ke 5 6 0x5e45686054b11d50cab15b3621a6a18798e5a9e4786a5e762d4b6057d)
(ke 5 7 0x5f4911eac48c49ad6049909b8d1624b89123024746b43d4811e579)))))))
(br 117
(br 103
(br 178
(br 94
(ke 5 6 0x5659d112302548a94747a9815c42a45f8cb56c31cc1)
(br 142
(ke 4 7 0x3057d23652d8f2fa52d5328e2369f9f20ad2a4c9)
(br 86
(ke 5 9 0x312489811ea6045c9f210264b661592442458146414b5e4c4b66324ad9521221b4c10f531a60571)
(ke 3 3 0x1890dac08c13e57d))))
(br 160
(ke 5 7 0xda205192847a87ab927c8bd040a32122ac8f967417a52d9d14b464a911d1473d571)
(br 154
(br 94
(ke 4 6 0xbf2a4538538b221a4482fd535e432cc9)
(br 101
(ke 3 4 0x1726088915211e204c9)
(br 136
(ke 2 2 0x85434b9)
(br 192
(ke 4 5 0xf93e55729621aac8868c52a493)
(ke 5 6 0x15310a122b0849992a9b1215a435590ac926294c10f910d63d5924c325910c35c557)))))
(br 172
(br 161
(ke 4 7 0x11e2e4be9427c88118f0c14757118f434304bd)
(br 94
(ke 5 8 0x31cb69425e431d8108914286a8e53c224124618e48c11eca107b2fd37)
(ke 5 8 0x52c7c96d08f0c751d1d0a39f2be831e56af251d53153036982be96d53c868614a10a15f42851d18143537)))
(ke 5 8 0x4dd53306498cb0499121f25c87c992a3864ae24443e4bd)))))
(br 105
(br 121
(br 94
(ke 2 1 0x46c9f)
(br 99
(ke 4 5 0x4d553564a587aa9e3125c53f06f27e54d47)
(br 83
(ke 4 4 0x23d4b28e49853c931533d49f)
(ke 5 6 0x3d44c89a92214f23cb708f11e9f9364993e7c80ba4f91e5484984997227cf7))))
(br 91
(ke 5 8 0x4f9127cac22b24e8c751c09d3e5474d45854109f9f213f46ca917a31d65)
(br 163
(br 79
(br 141
(ke 4 3 0x1652a53f1ad24453aca3d479)
(ke 5 7 0x638e6498a35fc65c24c5e9464e85e49319c60434ec0af22f23e8e955c5c543))
(ke 5 7 0x2a4c73243e49d0a99de31c224bf11b4fcbd14f14e1f2c0ac235aa986498e77831d1b4fc93))
(br 169
(br 97
(ke 5 9 0x4cc479114cc77047a22b795b048a222684790f1733bc2ae4793e1de0c927c8f63c931435942fcbd)
(br 94
(ke 4 4 0x31d6f4cc933bc4ccbf1332de56c9f)
(br 79
(ke 5 8 0x2b24cc7929d571266085c5571266486087d09d15264a22286b282646d2e22a4f5)
(ke 5 6 0x1e55914e3d4b291e498478c7055c934cc2a56f3bcc9))))
(ke 5 7 0x24d57296296b091e778568998ab9265bcb291e4f8bd)))))
(br 101
(br 160
(ke 5 7 0x629b10f505caf2b68f20fa748b695211231244b5a2ec493622a4bd)
(br 178
(ke 5 8 0x30c799530bd0872de648c13fd4f3525841fe5eab20a93bc5eaf217a1de4c8a9172c08bf51c3cd4b)
(br 172
(br 96
(ke 5 5 0x192be94a14a5eaa6296999de3fcc311ea99471fe2f51d)
(br 60
(ke 5 6 0x15b5dccea96a98b69532759d4d4c28cd99d5c43fd0d)
(br 192
(ke 4 6 0x21a51ca79421fe2855b2f40f64e90d3a4434b9)
(ke 5 6 0x1710a12f42f4891721ee56d7728e3fd973cc6191d192478648ff2ec49))))
(br 169
(br 95
(ke 2 2 0x15230535)
(br 119
(ke 5 8 0xa38748bd6a4e896d5e42e6bc96f30cb081f4c962535)
(ke 5 11 0x2e4ff29e11e19b19b5bcc7af2bc98531a63cd4ae6132366bcb0e64414e2eca9624ff0a753d35)))
(ke 5 6 0x474325791791795cc7b51c5bca7a8e3d83daee9a9812c253cada6a52cc3)))))
(br 98
(ke 5 8 0x51ca99410ac8ee619471352ee51cb7325570498fab28a1)
(br 100
(br 178
(br 86
(ke 5 6 0xc715dc11260ae4fc57624499520854747a8b93e41f571)
(ke 5 7 0x6242c23c8811522251d0a9166ac8811592142cc7d24c3fcbb0c1224bd))
(br 154
(ke 5 9 0x3525c4ac87d83c91e153645bd444ab8fabe8b9ada1615b4ab9592b43cca39772a62ccbd)
(br 182
(ke 4 3 0x3047ca8e1e4f90f930559)
(br 184
(ke 4 5 0xc11665e8ad56454c564bd2223d57d)
(ke 5 6 0x5f45e86b5470d6a8e5e8166a393ea5a3a15a392598b73045d97a12651c15a619de15a2f4b73e559)))))
(ke 5 6 0x17917a2e62f58928217a605710911474344c89f275810712f42a61ecbd30559))))))
(br 116
(br 154
(ke 4 4 0xc48fa0ff32d0d15b19660ab2294bd)
(br 94
(ke 5 9 0x10f1472d6638fa0c13ec52d0d2de878ff32c7981b4c130c28ebf98517714727ca99820f63fd5b31d59)
(br 160
(ke 3 4 0x1f21e50f294ce87d)
(br 134
(ke 2 2 0x196878d3)
(ke 5 6 0x2b618e34dc11b4c766d7131d8532d77614658d354c27ca99535c43cd817057d2740af14724d9d34cf9)))))
(br 119
(br 105
(br 124
(br 78
(ke 5 7 0x31a489e6584b585796151d811e655c51caf67412662b02ac8225590c0ac20b24891e5e8f5)
(br 71
(br 94
(ke 5 6 0x143282b7a3aa392233ab6aa65f46056114308724559)
(br 122
(ke 3 3 0x5b5472fa1e750553)
(ke 5 8 0xb69262d65f4af2b2324c796b5940875944d926a38a395e8e8336a389f474678af0c930d57)))
(br 169
(ke 4 4 0x3d48e97d04c9765e879844946214ab)
(ke 5 6 0x286498c0afa3d450d1d0b593610a4497a26a564a185bcf304c97a4754758473))))
(br 159
(ke 4 4 0x594f3634b2ad62ca17ad4a8e28259561)
(br 194
(ke 4 7 0x23d592f4548b086184ea66ce9470ad5e553564c1)
(br 103
(ke 5 7 0xa09524d4559711f41f4a9324324f508f0c132423cb89522822a48908f584bd)
(br 97
(ke 3 4 0xad13a13363c8f564bd)
(ke 5 7 0x1792f48754c274b1053aa60bd5e4ac85e93aa393e2862ca56458a8e2e2a39ea5b4ac8a754cab))))))
(br 103
(br 99
(ke 5 7 0x419eab29614fc23c91192419761193cc1f4c922c10a23d4123a4987a885126558478284bd304c3)
(br 96
(ke 5 7 0xb0865ab230c5657d0bc9963d4ab11e4dcc31563d46595a10608f142ac88930c30c248f928cbd)
(br 155
(ke 4 5 0x55b06b09650bd564a3051ab2c796b)
(ke 5 7 0x1792ad650ab53c20455ab250d6f14729650c67d595f4196478ab3165e561))))
(br 96
(ke 4 5 0xac8ad1592c27c8892acbd)
(ke 5 9 0x54c54cbd2861968e9963cc5586585598e528478ab224629435dc232a098908e952325654fc5bcf9))))
(br 122
(br 105
(br 135
(ke 2 2 0x2b6b28cf)
(br 123
(ke 3 3 0x1651415aca91725e547)
(ke 5 8 0x50465c5cae251c50d6f05e97ab796e5f56523c50ca093e282539f20b29f23248f1712e4cf)))
(ke 3 4 0xb2ae26245e96d))
(br 101
(ke 4 6 0x815642cd611412e4699a21662b2474a3977294c7)
(br 105
(br 94
(ke 4 5 0x15e23c2bd3f0be9f24f8a09f2286ac922688cf)
(br 124
(br 66
(ke 3 4 0x53ab2382c7979594b9)
(br 178
(ke 4 6 0x49926c5a869f94323d8f2f216d1d)
(br 87
(ke 5 6 0x2e4ac8acb3a51d474cd7d60452d815f4ac8da5b42e51d)
(ke 4 5 0xb396d0c0afaac981274c698f51cc6ada47561))))
(ke 5 9 0x2e22444d4c908e9265499e312688568498c94fc5f08705799e628da27e44985)))
(br 136
(ke 0 0 0x0)
(br 94
(ke 4 7 0xa519209146c559f2236204933025984891e50d59)
(br 73
(ke 5 6 0x2c2ac9432b4cf07c9221fe5856d2cc2cc9b8cf564a0a964fd1b06d1592ca3226053f474c7)
(ke 3 3 0xb28b90b3564ad)))))))))))
(br 84
(br 154
(br 117
(br 101
(br 169
(ke 5 7 0xa0b1e2742945db121410b67f96619e6485d9a932a6290d0fa2f59d1a932ac6863d935b579)
(ke 5 8 0xc355cbb96f1712f2625670c356c302ab8bb97156d470c48e969c2e4c353c53d41))
(br 103
(br 192
(ke 4 4 0x51cc18cbaced99472eeab8f652c60d890853e54f)
(br 171
(ke 3 3 0x4fae22e261953)
(br 185
(ke 4 6 0x59d4114a5e47b14a28c850a324d530cbb125e55b)
(br 73
(ke 3 4 0x1af54d37296504bd)
(ke 5 9 0x3247d1ab6bd532faa79375c430d5b1535e4a59412f426e54cbd0a32fc698c491152c85)))))
(br 105
(ke 5 7 0x17252cad84e9f2c089f51c2f430d8153c2825e47954c55c498a79e62dc8f)
(ke 5 8 0x1f4bd17e23c4faa652c5c45faae312a79923022f4c5))))
(br 123
(ke 2 1 0x344cf)
(br 121
(br 124
(ke 3 4 0x1724cc9d0c56046046d)
(ke 5 7 0xa595334c2f4e9614344b314f1892cec4a9630cc714f2be34d41053b125e4d32f4508cb54ccf))
(ke 5 7 0xfa0da434ff1532f428254cc730227c6798934d173b40b328e55cc73a4fb))))
(br 178
(br 117
(br 105
(br 163
(br 99
(br 159
(ke 3 3 0x2e256cb7973)
(ke 5 11 0x2cc9917f3367a8bd1dac5b722faccb02302c89411af302b88c08bf97abc86e4bcafe53c79))
(ke 5 12 0x31e5e8c0afec0b16675b935217ab899146c17e8daf21dacc8c59995f43323c879b02b78a784f8cf18d53))
(br 169
(ke 5 5 0x29e5e4318a58b795b27cc15f4c51da0fa474c933c8f)
(br 121
(ke 4 7 0x2ce53cc731663c63d7d52c2e543)
(ke 5 8 0x2e42f4b918ea5823d4b53c32e3488550c63c6454334e9f99e13f33cb7))))
(br 101
(br 160
(ke 0 0 0x0)
(br 167
(ke 3 3 0x1471e654c5c543)
(br 163
(ke 5 8 0x9f19e2fcc72364359710d1e579197644b885985e91d5e581)
(ke 5 6 0x5b8c9322312be85d8d99fe1e57305c99e27c2a667992a585d8c497952cbd))))
(br 100
(br 142
(ke 5 8 0x15a2ccb9a8e4dc3c95aa9af208f2b46797950cc48c4a9615a50d3f)
(br 118
(br 159
(ke 3 3 0x1893522e25f999)
(br 165
(ke 3 3 0x7d33ccc8c7)
(br 167
(ke 3 4 0x17132ab89837645c589)
(br 155
(ke 4 8 0x2b44d8c70cf2ec33cbf54cb9854ccf56c1f4c3)
(ke 5 11 0x1fe6799ecb8bb11e2e6c597d50c1e4c7060ae26256f0cf55c28d5b07917350d53)))))
(ke 5 10 0x5db12664654624f50fa286315a92f25e8bf32e1e49b98918952c4dcb7a7e26e65d196f43d452dbd5f4ad)))
(br 94
(br 160
(ke 2 1 0x5cd3f)
(br 192
(ke 4 5 0x1472f256ca785c97d52c3cd37)
(ke 5 6 0x32ea38cba9632ea18a9b2e2ed4356c5d8ed52d8919b31e2b654d37176b8843589286286c78a19716a53f)))
(br 98
(br 159
(ke 3 2 0x24d9b5c467541)
(br 203
(ke 4 4 0xd4a8652d790f96044dd71)
(ke 5 9 0x2fa1e6a387c98f52cb88972f2a195b1263fcbe98f4dd5317153c2fac0a965048f)))
(br 118
(br 95
(ke 3 5 0x23cab94129e0c6a393f)
(br 45
(ke 4 4 0x29629679879ae62b45da6e52d53)
(br 55
(ke 5 6 0xa711e2e5111260c11a4bb27e27e5b8fa3322e45d2846043e8a594222485)
(ke 5 7 0xc66044787991e2ec4baa69b83cc7d5cc1f448a6e27ec094207d2857911c624cc97930225d4b))))
(ke 5 10 0x21a604474302a58d25681bc932a650cc797316c5f937052c816f57912e56834afa5c87d)))))))
(br 105
(br 121
(br 124
(ke 4 5 0x2d6c69722f417951cbd28c6357d)
(br 103
(br 92
(ke 2 2 0x17131cbd)
(ke 5 7 0xce8bd29653c9fa3617aa99460c521c21c9121c853243bcbd08f4fc628fa638438c708f3158d))
(ke 5 6 0x6646748eade2aced15a3158d0bd2e41b581352624cc9da0b3b66369935c4c7)))
(br 122
(ke 4 7 0x1bc5e98e60a8e09331d3f0c754cef)
(br 198
(ke 4 9 0x6783bca1b124886933ced1f63e47b8b9)
(br 123
(ke 2 2 0x5f45e8ab)
(br 125
(ke 3 2 0x638c74fced)
(br 119
(br 99
(ke 5 10 0x3329f9812f20de24c8f33d47186316a98a39412f2b586792e17d1b4c1)
(ke 5 7 0x8f17d0a32ac5e99e3b48523cb897a5ac2f42f51d3e55308f30451d3f))
(ke 4 4 0x31c4d9571f426cc70c7244cf)))))))
(br 104
(br 123
(ke 4 5 0x1d10972e49bb122cdbd3ccad)
(br 96
(ke 4 4 0x24c7aae230c558991b4ef)
(ke 5 11 0x15a0a333c498c31fe19e10a7fa7e7685689b90e2648f18a2145c51d15a9f8214ed126474cf11d2ccf3)))
(br 103
(br 121
(ke 5 9 0x5ad530a7214ed1712f54729e08762cb3979604ed52c15a7683b5993145c8b34fc27e3e8b3324c7)
(br 119
(ke 5 8 0x2f41566290e26c97156488518fa7685c4b9a82244ed28cbd1791da6198e186154c1)
(ke 4 5 0x18e5586397630cc685e54727e504a3)))
(ke 0 0 0x0)))))
(br 105
(br 117
(ke 3 5 0x14f172888cb54c9f8bd)
(br 118
(ke 5 5 0x4798e2143cd1133ce8ae62224898f4fccf0d25b431db91855e4bd)
(br 119
(ke 4 4 0x16b12e23cb897a67854d6d0bd2acf9)
(ke 5 9 0xce91d0c54fc6d11225c5c49f9792f451c9f8cf61417a3685c93a7c9e63325bcf7))))
(br 117
(br 94
(ke 4 5 0x6394a2ce9f99e63926a396f1765e4cb)
(br 118
(ke 4 6 0x624c998b2ce2a6c782fc50976b982ed5313f31d4b)
(ke 5 7 0x7f94aa98275536742f26598f5b4c505287d14a658bb18e8eaa653ce9)))
(br 123
(ke 3 2 0xb19891b4d1)
(br 99
(br 116
(ke 5 9 0x33a9f8fa2c6ce9732d63e99ede83ccbd07b17a9f87699e634b90cb33a8e86545c93a1b4b3)
(br 104
(ke 5 6 0x1da19e19e76ae618a44476adab1a22529de14a578cb)
(ke 5 8 0x1532f42d65eac653c58c1f45c9e6d389315632227c5b5cc6e4559992f24284d8c50752e5113b4cf)))
(ke 4 4 0x294cb17a136498a133ced)))))))
(br 154
(br 117
(br 172
(br 94
(ke 5 7 0x2ee679791373a47f856832d9d29432465976a9854c56af2738b08ff2de4dcb3)
(br 118
(ke 5 6 0x9d18e26e0bb675535e46197755d9d2ae13ec7aa615a29e54c9f39c8f065aa639cc5)
(ke 5 8 0x5998a7387398e11e6487f8b36bc6bd7918aa9996ce93a3365cc63c62839cad2ccbcb726756d)))
(br 94
(ke 4 5 0x5e4c92dabc94a3a4b8981)
(br 78
(ke 5 9 0x18654cb09791a6302584bc9ce5c8265812c214a7455b2a6cc8c097d03155729ec09ce7c8ce8658b26f4c9)
(br 118
(ke 5 7 0x19b29654cc0af25e45f8792e26585e48f09f2b4629ce5c8c9)
(br 134
(ke 5 7 0x5e49f34c5687c9772a6429726781a4b90b913e4289932c33cc5)
(br 86
(ke 5 8 0x7389323c4f8b68a9972bc85c9121723482145f5810b924ccf3e423c5856d0a555cc9)
(ke 3 3 0xe954d7917931ca5)))))))
(br 115
(br 94
(ke 5 9 0xa98b89d2584448cb166e08b32b4bcaa6186cb8ff05995ab08248cb15a073124a131d59)
(br 118
(br 172
(br 169
(ke 4 6 0x1732da326ce98f0c323c9d0cb284284ad61467579)
(ke 5 7 0x4e8cc8cca665584e98a3a49117230cc70274c355c15a6198e9b8ff))
(ke 5 7 0x16d1a4cc8e909123c509790adae24f8ea13e23cad0c7274b9))
(br 86
(br 188
(ke 4 5 0x5c9812da2bea585c863adaa9959)
(ke 5 9 0x16d0c72e227c29e69b165c9811862cccc991172be8b08b35b4f9021cc7942cc8d39666e559))
(br 190
(ke 5 7 0x1575c4c082be55cb098a7c93a724c594f6042aec0b322e2598e49a1584b9)
(br 206
(ke 5 8 0x296c0af22ac598d31a4266a999615332c8909f19663ab20c562cf9)
(ke 5 7 0x3266647c8c7284bcab2ad8f93020796e559314564b35b46d))))))
(br 119
(br 78
(ke 5 7 0xf9604bc85e8bc844b3aa9ab254c618ab1fe2664fab2294cb)
(br 94
(br 172
(br 97
(ke 4 7 0x31e67b065e5531fe2ae3453714f31c6bd61)
(ke 5 9 0x6793733a678bb1a619e65aa61967f8a99562a62ad9b1611fe1462ed5315634c9f))
(ke 4 5 0x14f2c22a6bc94a2f2b6981))
(br 118
(ke 5 8 0xcf30c55ab21a6186ab9732f2acaa63b86057921423c558ff15931c564508ac98ab68565535e4cb)
(ke 4 6 0x15931465ab2314564a1159196bc95a6742b57d))))
(br 123
(ke 0 0 0x0)
(br 118
(br 135
(ke 5 7 0x2ae5cb020c734c55d5318e5e91e33c30c5c84f95650ab205cab2678b98bd54d79)
(ke 5 6 0x15f32d471591d12b265aa618ea5af23fc0d331c9f5651707fab22e4cf))
(ke 3 2 0x51ccb564ff))))))
(br 178
(br 118
(br 172
(br 104
(ke 4 4 0x43d3714b67455ba22e5430990d2664c5)
(br 94
(ke 5 8 0x568ff18e488a333c648478ad15326cd31c41430eb4dcff1a5c1)
(ke 5 5 0x3826a43ac164c5674ff3ad3735226e63d7d1a96646d)))
(br 188
(br 94
(ke 4 7 0x1812867f867a6e34832c696a41531a5c13d470499)
(ke 5 8 0x3adaf51d0d6a43d5ad1ad28ec0819e2867f9371a46d6f40f2628678d2154b9))
(ke 5 8 0x3527046d1a9314990f55c42ac3445e98ec0839cc50c55c4b901c4bd3d4c9)))
(br 115
(br 142
(br 99
(ke 4 3 0x6886d13f5c49b8d3564bd)
(ke 5 9 0xd49371724291e3fc558dacc8428ad3e42f655cad3444dcbd0ab8ad2e5710758ad23c7d8245472cd61))
(br 94
(br 76
(ke 3 4 0xd4ac2565a954c9b8c7)
(ke 5 8 0x1a93e458581055b2663cbeaa60c355d372c2448a11a638a86674509221a64485089f15a658b312559))
(ke 5 8 0x2322b27c9c11810c55646d0b087aae21f2bca963e4bc8bca8ec095ad687c868851d812b27c95ade99d)))
(br 117
(br 134
(ke 5 6 0x61b1e13ea3af217a4c99631430226ebc8d213628456972224cf)
(br 142
(br 94
(ke 4 4 0x16f0cf4dc658c9564ff1591924fcc7)
(br 184
(ke 2 2 0x1a6a1937)
(br 66
(ke 5 7 0x16663c9f54cd36649f8bf17e2dd9923cc90f933c13e649fe05951cc92964fc2cc99664c7)
(ke 5 8 0x5f89f1221d42c8678790ea7c86992630c9f8acaa6479371fe31c6d))))
(br 94
(br 99
(ke 2 1 0xd48c9)
(br 127
(ke 4 6 0x33c6498132e51c9b942ac85646930242891)
(ke 5 8 0xa389f3250f1de19267af25c464c5d99b56553067aa630d37)))
(ke 5 8 0x3e4ac8cf1a465d590acafacc8acafa61a96478b93e43d41f2e0ab264864ae25699d))))
(br 119
(br 94
(br 188
(ke 3 4 0x1ea4dc4918e324cf)
(br 100
(ke 2 1 0xc71c559)
(ke 5 8 0x63b022de2aec59712c27c8704cf23cb58ab99ea184dc26cd355d9d196132286449a211e2b45089931d59)))
(ke 4 6 0x7c9793d4c087cab2568d1))
(ke 2 1 0x2b50f)))))
(br 172
(br 118
(br 115
(br 155
(br 104
(ke 2 1 0xad23cab)
(br 94
(ke 3 3 0xad31c6395a618ab)
(ke 5 8 0x1421e46385f8759420d24f9422945598a3683144f9761f6638c30c73ad710eb0ad31d85)))
(br 161
(br 104
(ke 2 2 0x1fee88b9)
(ke 5 7 0x18f3361961965091e4ea9613ad197a19e18f32dc15dd7d31e68daf2a664cbbae21972ee1975dd7b32cff))
(br 163
(br 105
(ke 3 4 0x15627c558e66397d)
(br 101
(ke 5 7 0x2ace92e66388f6142965e9424e8b98cc94223da50ab1851a25cb1e2e633663c63d4b54d79)
(ke 5 7 0x4ccab1773442b4628399561d64198e2b5852fa2acc78c2ae660cfb)))
(br 165
(br 204
(ke 4 5 0x5fd7f21c5fc9d0c743c21ccf0b917f2ad8f)
(ke 5 6 0x55953275532e455b0a172314c706593a2ac3a4c72f4314d1))
(br 169
(ke 5 6 0x3263889d6bc33a6398ebb93a13a65b5ec2832daf63c56d7d)
(ke 4 4 0x372e086297d6d43445eb46be85f59331da7))))))
(br 169
(br 127
(ke 5 7 0xbb33c6885d992ce875b1e5e851d9b32c5accc8bb30a34573)
(br 135
(ke 4 7 0x19917a27c5ea6e2accf18e33a50cd104fb3a50cd3)
(br 117
(ke 5 7 0x674cd94b1855cc9f13733c2ae428932222f26598e17633cbd)
(br 119
(br 97
(ke 4 6 0x35e60c9b97717952c52cd7a6616b2f4c7)
(ke 5 7 0x1963d89d32c6993e274648f62f232c9f26c2f48f2444d8cb33c5584d85599633cc7))
(ke 1 0 0x185)))))
(br 97
(br 155
(ke 4 6 0x10f1d6b58eb2841de50aae678ab8a13243fcd1)
(ke 5 8 0x2e4bc9d62f4c752c52c2eea598e7785e9f63fc19e55c3fccb5c423c678679fe2acbd0bd34543))
(br 187
(ke 5 8 0xeb32428ca3172a599e296688a39960b73ac7fa6617a33c3bc31ebd99b3fccb1a2a182acff1f63ad37)
(br 205
(br 104
(ke 2 2 0x27c7f943)
(br 184
(ke 2 1 0xeb3fd43)
(br 79
(ke 4 7 0x678eb18e3ecbd1853fc5b59951c9b943)
(ke 5 5 0xbd1d633ccca8e50ccb0ff1a49b9d65e86933c28e778ff32d85))))
(br 127
(ke 3 4 0xbd60d430d128eb9937)
(ke 5 8 0xab17331ca18bc94363c3ec4e8759722665597331475820cd332c7d98ea38678ef0b91925bceb60c33d37)))))))
(br 117
(br 142
(br 155
(ke 5 8 0xbf8e9aee54c274569921762a66397a1422f88315a26c5397a31ccf)
(br 161
(ke 5 7 0x1961ccb88a98cf2f439c8f0cb6641733fccb27413a6984f99613a738cf0cb3fd7d)
(br 163
(br 127
(ke 4 4 0x32e18ec09975cc5f99616632ce7)
(ke 5 7 0x9997e27cd317f2cc5fc7c9995f413a32cb318eb085f85298ea986489d0bd31d6f))
(ke 5 7 0x31cd7831c599cebf833d6113ac7867aa62964f8bf54c6bcc72de3fd33))))
(br 94
(br 155
(ke 5 7 0x2a62dc638d38a30f61b8a766cbb99e1732ae678a5b1e618508a798e2cce7)
(br 161
(ke 5 5 0x9f1a639c4c9ce30ccb5f4b99930bb19ec1aa6cb8cf18639c5cc7f10a264e732cff)
(br 165
(ke 5 6 0xc797f0cf31c2ee6398619629e639ce32cbb0bb33c638c79cea984f8739f65e561)
(br 167
(ke 3 3 0x21e879a50c75f4a1)
(br 163
(ke 5 7 0x2dd9b32c7f8cf0678cb2955317d19e3fce71330fb18120d9b2a61427398e2c2336c099709f39cd3)
(ke 2 2 0x196d78d3))))))
(br 86
(br 182
(ke 5 8 0x6e57718654ccd8bb9a733673822b72cc8dc8678ff2858507388f284f9)
(br 190
(br 124
(ke 3 2 0x618932e54323ccf)
(ke 5 6 0xe71e44f99613e698d233c9f2a6cb9af53c39d371b91ce1ced1a86b8854cc919e0c97049f0c739d99))
(ke 5 7 0xa11cea9861a6e0d27f8a998e0d20f213e33c691ce36b8217314b69ccf0cf5bcf9)))
(br 78
(br 190
(br 124
(ke 4 5 0x16e27d4b2eeab85f8b72845dc315610c552ce7)
(br 54
(ke 4 4 0x1433323a43a460499166738d31a5c1)
(ke 5 7 0x1ce9bb461ceb08a398e1cea18649426189f32c284a19ce1cea38c308939ccb6747358111599)))
(br 124
(ke 2 2 0x2a6698e7)
(br 194
(ke 4 5 0x479fe52ccb26e27d472ee54cc70a999631ce7)
(br 184
(ke 4 5 0x1869b8cb0e731c34e9baa619639d43)
(ke 5 6 0xb993729631d731af5dca5a8ec198f34e34c52ccb54c2fc65849142224e7)))))
(br 82
(ke 5 6 0x52c738be99e4786599e32d7d2f2a98b999b1860e2be98e1a733d37)
(ke 5 6 0x39c33c24dc10cf3e4a10cf0c565c32cbb1991fe2cc9313227d5339d6d))))))
(br 119
(br 94
(br 155
(ke 5 10 0x13e4887f11e27cc312e28d570a50e653cc70a318e7485d8ab324224d1)
(br 161
(ke 5 8 0x6191e306306a5899b4673977336d597903d986c19931af5dd5305dc7f32c7d8a33fc54cab)
(br 165
(br 176
(ke 1 0 0xfb)
(br 169
(ke 5 7 0x356bb9a3614c186155766c6bc6bd7964c5cce099d19d5e58f)
(ke 4 6 0x39c31cce8e95f4698cf18632cc723c31cab)))
(br 167
(ke 2 2 0x142be9a5)
(br 163
(ke 5 9 0x2a65cd5332c2ee65b361064d86598e3ec18e659ce18e28cab0479221f254c9b15331cd3)
(ke 4 4 0xc730a6748934c21c6757932c66d6d))))))
(br 86
(br 182
(ke 3 4 0x3ed8538219e7c8d1)
(br 115
(ke 5 7 0x1c9990795c427cd19f20f247943344bc9865f4f930ade8a789113e69889)
(ke 5 6 0x4f8891b45f4f9284688a195e06d284bc8bba8630ccb)))
(br 182
(ke 3 3 0x9110e23d8f2943e579)
(br 78
(br 190
(ke 5 7 0x50a865dc6193328e658f918317766422452ae23e4e7)
(ke 5 8 0x27c32cc90ab14b27cd31f230c6385dc658c7112b88eea6660d5329651d850913e4e7))
(ke 4 6 0x1af0678e7734c518e32ca519718e678cbaeee08f9)))))
(br 115
(br 94
(br 89
(ke 4 4 0xbd94b5f4ff5ed4731ea582fafa99937)
(br 105
(ke 4 5 0x15ac7887af2a982b5435f42b4c7)
(br 125
(ke 3 3 0xe620d331330a13a46b)
(br 101
(ke 5 8 0x3f91e9995b52ca38a5a9ebe81fc870e66382fa4c91e2fa53c8793a2fa55a862f2b082654318654cff)
(br 93
(ke 2 2 0x2a65ad37)
(ke 5 11 0x68d575f45689733c50c7f21e4cc8f0b09332b4be97b1ac092508e931c2fe53c6b053d331ac44943344ab))))))
(br 86
(br 182
(ke 5 7 0x1433fdc1296a996118e30650c51ca1b4a688d39533e4a394228e628fb0c72cc64d4319b4cd99)
(br 222
(br 194
(ke 4 5 0x13e5ca9643c2cd3354c9b8c7)
(br 224
(ke 5 4 0x4cda7694a39fed1af2c9a9e52d8f54c3027c8598f91a57d)
(ke 5 6 0x2fa2ac53d532ac6289323d371732fe5994334454d79)))
(br 190
(br 124
(ke 3 3 0x19f2ae5ec3154f)
(br 204
(ke 3 2 0x1af73473577)
(ke 5 7 0x6959319f2f628e63b5e2ae4cc1e4d352cb3266348dae089b8b898e7d832c699a364c32d771a35c543)))
(ke 5 7 0x26e639a29b855a8ed787f8c770458432cff18e4dcb31373ec13e5c8d78cb3fd43))))
(br 142
(br 66
(ke 5 7 0x5c450cff0b898e9b96118e34ce907fa8665889031cb31a622972cc8122699612e4f9)
(br 99
(ke 5 6 0x17132cb934c618b31146882684794a10e74830c9d2846d)
(ke 5 8 0x23c6d06d32c1225c8a38e0a965dc9f1fea1996116508a39372962fa5dd332cc9d14309323cd1)))
(br 78
(br 124
(ke 4 5 0x55d7d17b17d55cbeb1e57d3315753cc5)
(br 190
(br 184
(ke 4 4 0x2c253cc76bcc726e4cd5b196bd8c71934cda3)
(br 224
(ke 5 6 0x133196cbaee2964cd9317b68c43c32c36aee68d9914709a296bf94f1534dcc7)
(ke 5 6 0xc995b31c74577346ce8d59af0b94ccc186754b56dcd)))
(ke 5 12 0xa18cda664dc244491d22fc50889186cc830d991fe6589996626627c6598e28e2669b8c75c445)))
(br 82
(ke 5 6 0x6e44397954c71196372558c52aca190e0cb21cc75f4266628c70c770537)
(ke 5 7 0x428286629fecc852dc118a66553024942264c71fe4dcbf94f70424c4dcbb29e32ca10692ad7d))))))
(br 127
(br 78
(ke 4 5 0x2ec638a3a865c4c95cd7350ccd97a54ccb)
(ke 5 5 0x4d8cf13727c5099e28e6390f50cafa8e509965e8a397b18a50d7d))
(br 125
(ke 4 4 0x17a5b8c34dc5c85b85ea8e30cc7)
(ke 5 7 0x50ccb5f413e5297713733c26d532f418e8e8878932de8b95327c43cb7274d3)))))))
(br 115
(br 188
(ke 4 5 0x36632ceb1a6a38758d2a38a52f46a553)
(br 142
(ke 5 7 0xeb1a2cc9320d331cb91f2a387d869a8eab8c18c7a8e0c762cb30b93ed4b)
(br 78
(ke 4 5 0x1d6a39c929e604eb2ae7c80eb51d7d6a4bd)
(ke 5 9 0x23c34c34cd11964c83ac51c7f9224c9662a651c3ad471a63ed8b15328e4797228eb883e5475f4ad))))
(br 117
(br 163
(br 101
(ke 4 5 0x17a6b49f4346485e90d5e4264c5)
(br 105
(ke 4 4 0x56b024eb524e9f25e8d6aa64c8bd13a3251d)
(ke 5 8 0x2b4604b99f22245c83fcab9663ec3197a8e85ccad0fb1665eada18e5282fca5274c9)))
(ke 4 6 0x19ec1b1e5f51d2da648bc89b9925eaa62a6bb971))
(ke 5 6 0x3e58114aa98c0a8e5e89d0d33e46497a32d7d0a982f58b34d470f93156d))))))))
(br 192
(br 90
(br 158
(br 116
(br 99
(br 163
(ke 5 9 0xc10933043dae63cc5784f9a6ac8614e72ccb58658b32fa34d5b)
(br 184
(ke 5 9 0x182b58e713ad58c36745ddb53041823da6635e0b717a60aeee684f9a60ff30d630bd2bd59)
(br 172
(br 94
(ke 5 8 0x1862144e8609d6126275850739825ac8b073b563055b0ff58c5acaf)
(ke 5 9 0x1b46155b0e72b673b0a15b1b49918527c9d1a62eeb18af06189f1b4c1))
(ke 4 7 0x4e9fe1b45996327e3056b15b1825ad7d))))
(br 105
(ke 5 5 0xa38a38b8ab2b790f56d472e27584e982be8798599ce30cb9)
(br 97
(ke 3 2 0x7791632ceb)
(ke 5 7 0xac95716b2b251d3b2cd1728e3cd6f0b345c73a1e0f675afa9d96b2e211aa3822ceb166ac9633fccb))))
(br 172
(br 112
(br 117
(ke 5 7 0x3fc6389569c0f26187387b31dab0b32e46149a81724f906679ee12617223d3b08f39cd3)
(br 105
(ke 3 4 0xaf19e6147395b)
(br 99
(ke 4 5 0x1fe2bcc49162bcb32b649966d585995e73963)
(ke 5 7 0x5dd711850e74d427ca120c5933c2bcab0498e723cd107396633cb9))))
(br 105
(br 92
(ke 3 6 0x4797f6bcc139c678f3)
(br 104
(ke 2 2 0x1ce6095b)
(br 96
(ke 5 6 0x19618e2fa4797a23d3b18e16e17abea8e7584eceb0ef1f65eac22fa5845fcc796b2cce7)
(ke 3 3 0x1e64a9d62cc39d5b))))
(br 104
(br 92
(ke 3 2 0x15e599ee33cf3)
(br 123
(ke 5 8 0xcf2b616f3cc2cce712e2cc528ae2bc73ac24784b84196639cff)
(ke 4 5 0xc123c60966609823c98e0b3304ab39c1e4f3)))
(br 115
(br 103
(ke 3 5 0xeb24c558479862e4c1)
(br 96
(br 89
(ke 4 6 0x5fcd396b24c69c6b31c234b9)
(ke 5 12 0x8f68c9995b2d62846583d8ab96b1fcfb19b1d60f61e4c31ac2bc758cb06b30d730991964998e2ac284b9))
(ke 3 5 0xcb09d31d7716656c99)))
(ke 5 9 0xda2ccb397a2e43ac186478cd926478a124c6198e758ab30479824d372e4cf)))))
(br 92
(br 112
(br 117
(ke 4 6 0x679772e22b67f97d1574d42cd47)
(br 123
(ke 5 8 0x17752c185594b0966a38264b3146ad85f8a329451cb396309323483316b28ad2d62bccf)
(ke 5 5 0x30a4c88f39c12a4799e0f645c7b15e34c679a62bc8f39cc7)))
(br 104
(ke 5 6 0x2caa39e63121e6468a53dc5c42cd5b15b584abb5e27ec5b720b34fc6bd5b624e7)
(br 103
(ke 5 7 0x62cbe9652d64d4e72e23a22ca56d890c48a2d6820d5b5c4f5)
(ke 5 11 0x3acd304c8c59d114723c359824c98934c950a3b16c293515b5c4e7))))
(br 84
(br 112
(ke 5 10 0xcf1666986998e33d470b73ad6517d59c0f74dc1ec479fe2487f8f70eb34d7d56c1feadac62c631d57)
(ke 4 4 0xc49a227e3d4d32b632c51cd32f4eb))
(br 76
(br 196
(ke 4 4 0x2ca73a7e27e699ee639ce1ea698638d32f55b)
(br 115
(ke 5 7 0x14b04a91e2f50f1fe4dc5e966ad8ad8950cb30434c5e966b0985)
(ke 5 7 0x16656cb7aca5f44fc23cc15843dd5b34c1667098e16656ccb)))
(ke 0 0 0x0))))))
(br 154
(br 172
(br 134
(br 105
(ke 3 4 0x2de39c559f21ab39d9d)
(ke 5 11 0xcf19d0bf95ece95f38a5987c98619e6757330ad58db8db8c50c524dbd1b70933159d65ce7))
(br 94
(br 206
(ke 5 5 0x26e1244c8699e61a61962486993275860ae63fc30d37124e7)
(ke 4 6 0x2667386998e61b2e166999ce2e659ceb3043fcd1))
(br 206
(br 62
(ke 3 5 0xf334c619f24e8c7)
(br 78
(ke 5 8 0x3044ec3fccb3ac4ecf907f9821d6498870c54dc4ccff304490eb1e40e6608793e4e7)
(ke 4 6 0xef26e19e55824c493047b98a7382ee609ce344ff)))
(ke 0 0 0x0))))
(br 171
(br 92
(ke 5 6 0x304b68998c55c41a6b69710d323cad2da609ce2fa634e1)
(ke 5 7 0x3ac3040853ac77982678ef2de5848f0e74345f49d34cf9))
(br 165
(br 175
(ke 3 3 0x2fa7caf2699f2738e1)
(br 177
(ke 2 1 0x5f4ef)
(br 182
(ke 5 7 0x2f26987c9de1723048f61cd3336c695606d5f4c13e464d7939c8697d312316479ce33c5e46098931ceb)
(ke 2 1 0x7990d))))
(br 167
(br 182
(br 117
(ke 4 4 0x3361c4dd9e710d0e72e58f)
(ke 5 7 0x19e64cd30b9142b08b91f25cb26628479a62acf943415e7cb1273815660899314ef))
(br 117
(ke 5 6 0x3265cb066242e5ad0c1afa7c8c1a1a30a0e769d7d0c563571)
(ke 5 6 0x18234da93067c86787b9f21ce60b5a1f2868be85cb1a61571)))
(br 182
(ke 4 6 0x609f20e7352c3ac27c9a615f1727c99e18b304eb)
(br 176
(br 214
(ke 5 5 0x34cf9182698eb39c689f21a64c95a06095a758304ad34cb9)
(ke 4 7 0x745910c16e4f91771cb254579a633c274e73e5a9))
(ke 3 3 0x799f21727397d)))))))
(br 172
(br 190
(br 124
(br 112
(ke 5 7 0x568bb91e2b6b0a8e0e73dd370f7314de9ab2c6678af0e934d4b)
(br 116
(ke 4 5 0x1c1274ada8e0af51c56c9353cd3)
(br 105
(br 163
(ke 5 7 0xbd0bd2748718ce71264786088f28c5b849847922798738578e71f4b9)
(ke 5 9 0x13668c585b5346479972e62acad8c7946a58b9863c951a75c44ccab53cf3))
(br 103
(br 165
(ke 4 4 0xc11427398a758629ee478b3)
(ke 5 7 0x1ce28c3ccf71ce47926608479ee2e47b8c168c3dcf32ee509d61e63ad47))
(ke 5 5 0x3562e49d2ac8f14f1e4f708f1ee5096621c5b84e95624cc1)))))
(br 134
(br 116
(ke 4 5 0x759162ccb18a59a615b52ccb)
(ke 5 8 0xf733c24c7f8f2de8489ee0e25e83dcc553c1ee62a7673875853d5b52cd3))
(br 184
(ke 5 7 0x2b618e758d58c11e356cf29c1314ceb26738a795b3269982ae57cc70619ce3accf304182738e13dd37)
(br 94
(br 116
(ke 5 5 0x1d6639e64f9d64e8af2c62961cea394727c738c331cc1)
(br 115
(br 224
(ke 5 5 0x6749d32cf756c51cd30b31960c3165373042643466195b2854f)
(br 76
(ke 4 5 0x35e56c698698cb3042b66996628e68d9d)
(ke 5 7 0xaf142116274c7266478619420d651cfb3042b63043e9426586596616611e674c10c156cd3)))
(ke 5 7 0x34c5094b30c51982678cb3bc2cc166389822842cc59cd3264eb)))
(br 74
(br 112
(ke 3 3 0x599ce56972678eb)
(ke 5 8 0xa11822bc33c314eb34c1664dd1d0d30fa6f41bd274b9174c50d36bcc99822b47593273856ca398e34ce9))
(br 213
(ke 4 5 0xd3a8e608878c9a8ead87098e3ace71e633d37)
(br 222
(ke 5 6 0x698294c139c708c12b6738609a629634ce11646cc3fd5b15b53c6086095b51ce9)
(ke 5 7 0x64cbbb4627ce71f613e7598238456c294618e7304e9))))))))
(br 206
(br 155
(br 112
(ke 4 5 0x19b33c738af1ce629f27b985)
(br 116
(ke 4 6 0x4689d3ecbd1d63d83ac1c4c12f4c315b27cc7)
(br 115
(br 98
(br 184
(ke 4 5 0x1d611a7592613e274b3304234f7)
(br 124
(ke 4 3 0x7593a1449d2847913a37977234c1)
(ke 5 9 0x510f24e9d50af96b31c792cc23c2dd733acbb8cf4341667551d093274c1)))
(br 99
(ke 5 9 0x2cc2c8284c315f1325993a0a12742acc16f4d5a6603f8a209235982618398c31e65ac8b15e5e90d)
(ke 4 6 0x7b8c117a7b86198257ca10a1122598af)))
(ke 5 9 0x18618a758759ee02f9425ea3a7588d1ee608608508c1126759f20eb22cf3))))
(br 157
(br 134
(ke 5 8 0x4db6e2ccc29ce69815d6f17e29c8306f314d317910a314cb0c568ceb)
(br 78
(ke 5 6 0x1822cc778f32f5632ce2bc59cf33e4d30164c132cff)
(ke 4 5 0x608629567c87f9a2304ef1d63cc1a239cc13fcbd)))
(br 153
(ke 5 8 0x6993adeb365dcb995f1bd5bcc71561ce384689fe2ee57d4b)
(br 163
(br 127
(br 78
(ke 3 3 0x182738eb09f09339cc7)
(ke 5 6 0xc1093304e747430433cbd3ac1967389f23a7b84a9ce608d130a0e73443acbd3dc8d))
(br 85
(ke 3 2 0x70ae27391d304d3)
(br 99
(ke 5 6 0x27ce91e639ceb3a49f0d339c798daaee5e8bb8ef0953ad1d)
(ke 4 6 0x19633cef34c2f4f70d327413e1bcd33ac274f3))))
(ke 5 10 0xbbb566d4b1879a3a18539c9d35657c578bf9a67382bce943c7d8bb9ee0bf93a738629a675a1a34e434ab)))))
(br 134
(ke 5 5 0x31ce714b14b3a4d319e1167c99e1cea58ad8d34eceb)
(br 142
(br 163
(ke 5 6 0x1ee34c5e99618e698b795b694eb0ff0f958417a7fb4a7382cc3fda539cd1)
(br 210
(br 155
(br 115
(ke 5 7 0x19e0bd31cc11772b6b882c98a156182599a260cc12b61d6d589d1ee5e4f9)
(ke 4 6 0x45942609f2284c117e5e9d667828cab99e3acef))
(ke 0 0 0x0))
(ke 5 9 0x3dc3041e67b8c14dc659d619e63c5dd91254304304cf2f46287b8c13e53739c584d30608f34dcd1)))
(br 94
(br 222
(br 104
(ke 4 4 0x2de599ce4787995627659cff)
(br 105
(ke 3 4 0xc33bcc708f39cc1)
(br 103
(ke 4 6 0x31d4706198228441982758509ee9b8af)
(br 115
(ke 5 6 0x1e64ea8e36986609d27493a29e45a662bcc70b328e31cff)
(ke 4 5 0x638609fe1fe6194f13ebba6e13e5dd4731ce9)))))
(br 116
(ke 4 5 0xb7adeb9aee3acc71f20e23fd85)
(br 194
(ke 5 7 0x9d961028d371ee4799e182186738a11d615e7d98e1af39c7cac23cc8f1613ecd3)
(br 117
(ke 4 4 0xc1182659661f6b286387393b3fca1)
(br 178
(ke 5 5 0x688f92b60b3344c10ef1e62cccf2c27c8cf2b62ccd3)
(ke 5 7 0x34c1a27c82c6cba6e679de0c356cc7ac22b69b9662e2cb8a39423ece7))))))
(br 194
(ke 4 5 0x7c8af1c231c7f84a8f9137384b9)
(br 178
(ke 5 6 0x3043849526e798e11ce26e5c9a22de0a73567b8c14dcf9)
(br 124
(ke 4 7 0xe1060893304eb4dc5599e15e384b9073a6e3ccd1)
(ke 5 6 0x1822cc5c9ce29633cf3344708698cf0eb28e70879879345e9)))))))))
(br 178
(br 159
(br 124
(br 92
(ke 4 4 0x1d63847387d0cba8e63d6d)
(ke 5 5 0x1d6c78f51566985e98d63d8f3ccc9adab08ef1ce67859ccf3cc1b333cf33ad37))
(br 196
(ke 5 9 0x1ee3ccd10b39a25696d0f70b34745698e34cf31f63bc34c679d6548384c718d34c99)
(br 212
(ke 5 8 0x1c22f4474955bc5b5611612f4d30d79b5474b687d97a54831cb09a62a4791710698a90d36148d634b9)
(ke 4 5 0x8ead65ca8ed387099eb69a25c9fe5842e499))))
(br 163
(br 105
(br 124
(br 71
(br 190
(ke 4 7 0xc5b16d499132e1ea608d7b261eac395b)
(ke 5 6 0x19b326a5ac21dec89de26cdc94b62c1741ea79ade31eb0ada1665e44381acf33d4bd))
(ke 5 7 0x873cc1e6498798fa1ee39c990f321d6d0f30fa13e3264396653c77b165e5610f35bc73))
(br 117
(ke 5 8 0x314871663d45e95263853db90995f45f9722da1325b48e84c97a56cc71ad58579)
(br 103
(ke 5 6 0x5988f2a4b8972798e1172d4835ab6972bc84a8a91de55823cbd1c22e519)
(ke 5 9 0x2f47a982614384a96a43dc2f4c10f5166c2a3256c304ad9720c1326584ab0c10ad614ad98e2e579))))
(br 117
(ke 5 6 0xff2e47f98a7f8bf1727085c81f4b922ccf0b30b922cbc98e0c72642f4b6af22e4c1)
(br 99
(ke 4 5 0x16664c5c966738bc8d10af33cf304c9663bcc1)
(br 96
(ke 3 4 0x3e4bc8b90ab33c39cd1)
(br 121
(ke 5 5 0xb68be99e1a25e8688b939cf90b933cc50b69a25e4cb)
(ke 5 7 0x31e64433d8b04798b474be9c2598f93bd1d2fa598679562e4c51712ac679ce17a688be8b932d93))))))
(br 165
(br 136
(ke 5 6 0x798cf1c219e778254c495a7382a4d318275826433ca97057d)
(br 199
(br 85
(ke 5 5 0x32cf7099304e704c9822fa2b8af2f4f934c3dc3e4e717d3bccf)
(br 155
(ke 5 5 0x304b319e1de384c30c33ac62ce762c7396608d33ceb3dcf3)
(br 92
(ke 5 7 0xeb58432c64cf315e39cf934c75afa1793126788d152698c33ac7c839cf9304ad)
(br 197
(ke 4 6 0x678d9bcebe9a63dcf91cf0f18a934ccf0cf3cceb)
(ke 5 7 0xd59b532e1c359d890699f2d4860b523ac993121c22f5190cf0c173c634f73562fa305a93e561)))))
(br 190
(br 124
(br 105
(ke 5 6 0x5999e23c23c559de18a08f3d5c153c3cec5abe1e66ad67)
(ke 5 7 0xf70559822cce73cc758c116626e1827a8b323c39c7795659ccf))
(ke 5 6 0x17ae08624cf1893aca95dcad85e93211e34ceb06d305a91c11a96b4b9))
(br 115
(ke 4 5 0xb90c6932c49972ae69ccf3e46f579)
(ke 5 8 0xe139ec59d61eed399e3ec8795f0cf0f92f2698c596631c0b93dccf3acf3)))))
(br 155
(ke 5 8 0x182759866796355c3dcab9c21666886190f05199e7b8619ce0bd0c539cf73cc33c5e97d3ad4f)
(ke 5 7 0x1d656db32b65bac22e4b582e45495f56d7d06b4eb384ff)))))
(br 163
(br 124
(br 78
(ke 4 5 0xef24c5e84a95e609a934a316174996a4c539d7d)
(br 92
(ke 5 7 0x3ac1ee538af1ce698798439a6678fabe82343e9a63ec316688af19e798314e70d362c598cf3ad6d)
(br 57
(br 112
(ke 3 4 0x34d8715e2fd7d)
(br 105
(br 188
(ke 4 4 0x1de4c8779de474990953ccbd)
(ke 5 7 0xd68d6b4a6b4d39f662db96956d0f334abe823c79843b4eb68578478b68eba20e74745ad6d0e75f4b3))
(ke 3 4 0x3168e982344e7)))
(br 112
(ke 2 1 0xf734d1d)
(br 103
(ke 2 1 0x698e7)
(ke 5 7 0x24c1e4af0d32f426c2ccd126c9b5b48e87d34c18a579827386882bdad087474264c38875b42bd7d34cef))))))
(br 190
(ke 4 5 0x759ce599d65e86d265a9)
(br 92
(ke 3 3 0xc59a23ad8515a345ad)
(br 76
(br 112
(ke 0 0 0x0)
(br 214
(ke 5 6 0x13e5e9823cc31cbd1825e4d339c1a65e99616632cc295b34c294c15e40ff39c95314eb)
(ke 3 4 0x3eda9372b6985)))
(ke 3 4 0x1ce60869a32d696d)))))
(br 157
(br 105
(br 190
(ke 2 1 0x57d5b)
(br 173
(ke 4 5 0x1d6709a52be0debf88f5ace7)
(br 96
(ke 2 1 0xc796b)
(ke 5 9 0x1dec7813a7cb1a4a9e60f95acef03e5ad5acc49ce9f8c793f6141263e58d0d98a755cb396f63ceb))))
(br 104
(ke 3 2 0xf9634cb56cf7)
(ke 5 7 0x474952646b4c6af23e418a9f8ad8f91465f9f2ad98a7b8be98670814a3acc10e73fc39cf756ccb)))
(br 165
(br 175
(br 121
(ke 3 5 0xf933c3e57930a4fcd3)
(ke 5 11 0x4c8b31826149934c2fa166d6ab6614b9033d8f34cf91ad5e456c869790a53e4c30c160ce71b318660cfb))
(br 190
(ke 5 8 0x951ab624c1356c7b56799a63bc45ce13e41833e58f3ac39d5b0f71e61827391707d2e4cf)
(ke 4 4 0x609ce3842cc4e9d61c23ad8f)))
(br 171
(ke 2 1 0x30d5f)
(br 159
(br 181
(br 198
(ke 5 7 0x3d21ce38a384624af3d2699f23122c6c895f34a698cf3e5ad)
(ke 4 6 0x21a2cce71ee21a3e5a556c1ee19f39cd356dad))
(ke 4 6 0xeb21a699893125c9e63e470abe0f96358f))
(ke 2 2 0x56c7c95f))))))))))
(br 158
(br 116
(br 101
(br 163
(ke 5 7 0x4f8ef1d65bc5f9d62fa778639ce4e8abb1e1d639cb3)
(br 172
(ke 5 7 0xb793b1735dc9f17330c31ce7077a7645c2e4e7186bd8b891b04eaeebe875ade31c77)
(ke 5 6 0x2de3b45bd3b56cd28d22c49d2c6be9710ef17d39d6b)))
(br 105
(br 79
(ke 5 9 0x2de13abe84e8beab65bd470850c7215a51a527424c42b826147511b235591472ce56d71)
(ke 5 8 0x1175ac9daae24c5b8c751cb11cc1ccc30b311e2e4e7))
(br 115
(ke 4 4 0x1574dc5d8b90ac96630cc7)
(br 97
(ke 4 5 0x13e2f5592e216b2f4ac98e16b31c17aab94b23cef)
(br 103
(ke 5 7 0x14a7586388e27c8304793e5185cda72b23898f26e4f96b24c5ad63)
(ke 5 7 0x15b51c58971066c7b17327d47564d097151c4e87b2f5591620af3ecb75dc17a7d851cfb2c56b))))))
(br 172
(br 115
(br 89
(ke 5 10 0x6948d10a6bcb90b0976398879561a55845c93a0da9b865afa21e5fc21467cd3ae65ac93059274c7)
(br 125
(ke 4 5 0x34e998e24dc55cb99860956fd6b)
(br 99
(ke 5 8 0x8512a658ab12630c17d1c4a51b44dcd297a274a116b26633ccfad6999ab346bb97f16556cc314734c8f)
(br 78
(ke 3 3 0xb09a66745f4a1)
(ke 5 8 0xd78ab1965085f48734a2fac7856cc318f34d611fc6799f1d64cc55a6e47855c8789b9d64cc69ca16bcb9)))))
(br 117
(br 105
(ke 5 9 0x32c27c8509d584be93e9d82cc9f2765e89d92611a13ea384e8bd474b708f2ce67823d3b172274c3)
(br 99
(ke 4 4 0x142284c319b24c59c1b4a15cccf)
(br 103
(ke 5 10 0x490491af2f44ab4a2151b1a526e26e248da5089b9722eeb389b8164c35bc26e619af5dc49824c7160c8f)
(ke 4 5 0x10a50887aee186b38bb96606d2fd47))))
(br 119
(br 71
(br 103
(ke 4 7 0x6984f84969460cb594664d372c6348cb)
(ke 5 10 0x8715627cd316113b2ee9b8d22de619612c62ada51612fa6997a26e2ca5595e18663843963163694cb))
(ke 3 3 0x688c70bd34c31cfb))
(ke 5 8 0x13e7d96728e63c9f46cd304f9f630cc719e1560459725099e31d0f))))
(br 92
(br 117
(ke 5 9 0x65b4213eaba760a14ed9b30619ebb8234b35944dd710cf1661572ca7a89d1662ae5fce762d47)
(br 115
(br 80
(ke 3 3 0x1764a8599962e2274c7)
(ke 5 10 0x56c1264a8af1d44c84c93a638ada1e4ccb30c30d359499aae2ca16b31d470a3a7eb0823cd355d8b))
(ke 3 3 0x4fa6a5c4ed)))
(br 76
(br 204
(br 115
(ke 5 8 0x2ca614bba965cc5956d11d09d4ec6bc61acaab8578368c72cc4e8a551c2ccb284e9ea30d5b)
(ke 5 6 0x48a2e69827c9b3ec7b86984fa766388713aa38c317732cef))
(ke 5 7 0x2f451cb298e18eb09ce63b26c597d29658c3dc73ab61f639c3bc95584d3))
(ke 4 4 0x698ed0ed1d6348665af19633ceb56d71)))))
(br 154
(br 115
(br 124
(ke 5 6 0x14abe8be9561375641b56d2347598a51cab862afa4e8b097d0ab5b4ad)
(br 182
(ke 4 5 0x27c8d342a39662b464d790752ae285bd)
(br 190
(ke 3 5 0x29e65c34d8b3426649d)
(br 172
(br 222
(ke 5 6 0x5fcb998e13a13a9b97a3fc9bae65ad9d0559422ee4784e972314ed)
(br 206
(ke 5 8 0x19113e32c2749995613a7f8ab8eb2ec5586396618e165a11864ea6e26632e7f8c73b42842846598e3fcbd)
(ke 3 4 0xd59936d450985)))
(ke 4 7 0x53cb098531d6115f2e4ad1855aca587f94b67579)))))
(br 117
(br 101
(ke 5 9 0x63d592e61ed595bd3b1595dc565671575842e4bca8e28ea785dcc32da5654b)
(br 99
(ke 3 2 0x30c835dc5dd59)
(br 103
(ke 5 6 0x5b4ab94f28e09f24c2ee9b97aac8a597d26e2ae869f204693ed285690a434b9)
(ke 5 6 0xc9ada30d6d63d5729602f93aceab216d09d5f5610b72e547))))
(br 119
(br 124
(ke 4 7 0xa795623cd319e2ac8d2fa2f25f42856d2b44ec9d)
(br 103
(ke 4 5 0x2ac2ab3a3b46f4bb841b3a5e8cb)
(br 105
(ke 4 5 0x2c24f8c32f230d9d15627c2de5e89f6f559)
(ke 5 7 0x2345eb3a6f452cff15613a349422b24783b5590c75e499159314cb))))
(ke 5 8 0xb795929e1572e4cf14f31c1475e4d30629a632d5945c336ac9fe768f7))))
(br 172
(br 118
(br 157
(br 115
(ke 4 5 0x30ab98c50ab34d9917d2f42acd1)
(ke 5 8 0xd12f468b36196315653fc17326ccb156778315733ac2fa778eb30c0c35f4b291e2acd3))
(br 163
(br 206
(br 210
(br 81
(ke 2 2 0x5c45e8d1)
(ke 5 8 0x74c5cdcb17a614d366c122698b99d6e1831cd378c66c665736cc1226984f98e18a284cb68c34583))
(ke 5 6 0x1963fc87154748fb31c5590a7788f18e1a6738cb27418e4e8429bd2f579))
(br 222
(br 98
(ke 2 1 0x1a4a1)
(ke 5 8 0x3fd9328c6957332c27c5e9a63d8cf0ff3a41de65aee34c2f269aca30a2f6558bd39db70bd0ff61533))
(br 210
(ke 3 3 0xad9af1f61b55cd7d)
(ke 5 6 0x27464dc109d6645eab673b5e5cc39d9109d32ce91f6c2bda1f631e4c8369935f565))))
(br 165
(br 104
(ke 3 3 0x55b321566291b)
(br 94
(ke 2 2 0x1f68d8c7)
(br 54
(ke 4 6 0xcc8fb0c31367498e30a8b9a630c67a36142314ab)
(ke 5 7 0xd293318a33a45cd31de18e7393a19e57c0e9274b939ded0c76f585))))
(ke 3 5 0x3823145c9ce3bc57cc7))))
(br 115
(br 142
(br 155
(br 178
(ke 4 5 0x1576bc508bf9f63145fcb3)
(br 99
(ke 5 8 0x57d6b20cfb12610a558b59862d6598bf899aeede89f)
(br 104
(ke 2 2 0x2b4628ab)
(br 98
(ke 5 6 0x1732d6398ab3e42ec5593e13a08a48966bbaaed28eb09f2fa4e8b35c406f0f59d19d6f495)
(ke 4 4 0xb894215abbab6569d6478ab)))))
(br 163
(br 190
(ke 5 7 0xde8f90da322c79a5068daf3e49d0c732268dc106fc9d64599)
(ke 5 7 0x1cf5ccbb97f2f612a2146d49d199694c70d11662fe63859875ae6659fe322ea99964cc28c2b1e27561))
(ke 4 5 0x47ab66795b2ccceafe638c28fb5845fcab)))
(br 190
(br 54
(br 167
(ke 5 7 0xb88deb5ec7b7ae18deb0632e66cd370413a6f5c164c314274deb82d18c998315b30ce9)
(br 200
(ke 3 3 0x59a8e28ee093b)
(br 173
(ke 5 6 0x9f6f49f70452d7b64c6e5650e0b4a3265993b32c18e9b8b32664edbb)
(ke 5 7 0x658d7ae2a399909f1c165cb29c14cc639576f5371734ec69c64c33da74dda3))))
(br 78
(br 116
(ke 4 6 0x244912ae5d94f09f52c912b669821cd317a638cb)
(br 74
(ke 5 9 0x4f96613e21cd315f19d4cc3d2cea6624cbb3141bc164c52cc674598c534c450c30b334cbd)
(br 184
(ke 4 4 0xc733ec18c73469b8d18d18c56bd4f)
(br 94
(ke 2 1 0x778cb)
(br 224
(ke 4 4 0x26e3e49151d7b18ead94f)
(ke 5 8 0x19f0d7ab6cc91e28433aa58c7664550d21c4b30cfa8e1667954b19f664183735994dcc5))))))
(br 222
(ke 5 8 0x951421c40d256b825e9990ad3e408f2f4c72944dcc5)
(ke 5 12 0x558ad1562e5470bd4eca79061732f4ad98357c15a5e95e1964c84dcbd2c213ead8d7a9e4a855d71315a5))))
(br 206
(br 70
(br 165
(ke 3 3 0x3449519e61537)
(br 155
(ke 5 7 0x1a516655da50953ada30451f22cc9d31427468dd50e6b899919e7589993ebb885)
(ke 4 7 0x13b3159930a1d64a8879a24ccff)))
(br 155
(br 78
(ke 5 10 0x4fb32228998e62662dceb1e520c6384f8eb0512547c9262965598a0e63ac12a629225983884cc95644c3)
(ke 4 7 0xc312a398a115627cc71660e931c85))
(br 78
(ke 5 7 0x69c7798e18abf95f0eb15634c3accb6644f8c89d61fe658478c5294c751c3fd3b)
(ke 3 3 0xcf98e4ec9514232d4b))))
(br 222
(br 94
(ke 5 9 0xda8599472e67f8699471fed28678bb1d666cc32ee5ac5598e2cc6bd334dc51c30d371663fc9d)
(br 194
(ke 3 4 0x1995e475a6e3fc1e4c7)
(ke 5 8 0x1476bd377a47d8639663821241c8691b426ef49990dab284988f18a6885c855da54dcf9)))
(ke 5 6 0x1d2a598e1664eda51a53fc11e3a4c74dc52c2b4c18b34dd65)))))
(br 117
(br 103
(br 155
(br 66
(ke 3 2 0x5ccce97a67493)
(br 94
(ke 5 10 0x951422e6cea3a64c9b1651b49314e0a71b466d1d2ee594c794614206d2846b06b2545398629e69c83)
(br 86
(ke 4 4 0x2ce3142ca36a3a7c86931c6d474a106d315bd)
(ke 5 8 0x28468c931424688b14a2ca2946d0498da4a8c7474254142628a514f18a594931b57d))))
(br 167
(ke 3 4 0x314b88f95f4694bd)
(br 94
(ke 4 7 0x2e6584bc9650a72e65f5a52847498f0ff5e547)
(ke 5 7 0x16117d2ee638b96944f8852de4ab1e8d88db4a31d1d0f91a5474ad0ad0e91653146d5f547))))
(br 105
(br 157
(ke 5 6 0x11e36afa2f430c13e5997a2dede93a3323a65eade2e65fda708537e3e5992759d)
(br 91
(ke 4 5 0x4eade5f49d2c231d1d51c2ccbd)
(br 163
(br 79
(ke 5 7 0x2148d15a47456d7d46c3a43a48531c5cc658cfaf20a5b42ce97d3a49d)
(ke 4 5 0xb797a3bcbd2dece85ea3a0ef2f57d))
(ke 2 2 0x32ebe933))))
(br 99
(ke 5 8 0x2dc274106ce93e14a5697334a4f8748f6594bd0c2a662cd1d51c474c3)
(br 157
(ke 4 5 0x1a327d7d1612f5a533a614584bd5cc5f4bf)
(ke 5 8 0x13abbafa2e4a785284397a27d7d30a674bc9b366c5f45f4b952c5841464f9fe2e427d6f5cd47)))))
(br 116
(br 142
(ke 5 7 0xcf5f44984f93aa38a39f64dc14b30c4f85e90a7d98e09f09d1665ea8e4ccff)
(br 94
(ke 5 7 0x28ecea9e55c87a6e46c27d3729e51ccf5f41472842e69d91a658c33fc0a351c9f1261363ec7b09530cc7)
(br 190
(ke 5 7 0xf28a513a19e29427c31cff275c113e30c528da13ef492a07fab6a3ae214a274f9)
(ke 4 8 0xd30d327457cd328e33c8d46c3bd371473fc27cc7))))
(br 103
(br 206
(ke 4 6 0x17a2ac638ab89120c6397a14662a6e26e31d4b)
(br 190
(ke 4 4 0x1375dcc3284c707c8da6299f)
(ke 5 8 0x342314b9855a8e53c17a6196f55c2f42f4c331c18aab96558d8523ca79611fe06d30cc72f5cd)))
(br 105
(ke 5 6 0x19d18623c9f2760bb4ecc35f53b28e5f45f4a3ac231cbd063a8e4ecab)
(ke 4 4 0xb0b4ac897f6f4628b789d9fe31d9d)))))))
(br 178
(br 115
(br 193
(ke 5 8 0xef31ec9af643c2e4629d6a58cc82156d2e53f0eb1995853b)
(br 201
(br 159
(ke 3 3 0x6998a3ec2e4b3)
(br 167
(ke 4 5 0x1d67c8b9314d78638932d634d8b)
(br 163
(ke 5 8 0x1612f65984749331cbd8da17a638852ad190b30b32ac768c7afa2fe639320ab2f4cc8ff5e46f4b9)
(ke 5 7 0x31e4992663cf90931da5c8b68ed5e54b2d618a6bc52d790ff2cd5b))))
(br 105
(br 92
(ke 4 5 0x638b321463ada28ede97d)
(ke 5 8 0xeb13f2cc264abac2a384ca9647852c8f31643cab05996b09962d470b34fcc7161062dbd51c51d6d31d79))
(br 217
(br 159
(ke 3 3 0x33231c5e8b9)
(br 157
(ke 2 2 0x30e7597b)
(br 155
(ke 4 6 0x1428e8bca962962b5bd0cf2f4ad8b3)
(ke 5 7 0x17d3521667c8de8ed5e430cb90ab1b475a3a099474c705698ede87f97aa3957))))
(br 233
(ke 5 10 0xcb97a284568cd98e5846f54f0dea6ead8a38a3ad64dc9f94b2cc51cb58c32e42b493)
(br 157
(ke 1 0 0x15f)
(br 89
(ke 5 10 0x1f2bf8bdad637a1b4c50ad17f474c751c18b24475a8e7b8bb1612962e463abe332ad937)
(ke 4 4 0x63cad1429b8fb18f2965b579))))))))
(br 117
(br 105
(br 66
(ke 5 10 0x24c5b96f172366b08b096f1ccb311b5e45e44f8ca166638b951c2e58f19b0c751c51cb90b952ccf)
(br 54
(br 97
(ke 3 5 0x31e47a965e4ad94f)
(br 103
(ke 3 4 0x5f58f18e2f2a393f)
(ke 5 12 0x13209d9527690e10e5e863ca724c5fc6385faf266d7f3168d8a397955cb396f27e2fa51d5b29e52c9f)))
(ke 5 7 0x769bd27e27ead94f264f946c549bd2f216e2f44c98ea385c8184cf31d4b)))
(br 97
(ke 4 6 0x33619e31ccf2b4b918edea9626ea793b)
(br 99
(ke 3 3 0x4645499e2f22cd47)
(br 193
(ke 4 5 0xf95f45c93f0b93d46f579)
(ke 5 8 0x30e52db32b655ca793b32c5f43b4b92362a4bc9963fc33cb951c61c51cbf4ed93)))))
(br 118
(br 92
(ke 3 3 0x24d3f1473444eccb)
(br 84
(br 104
(ke 4 5 0x8690f0c73bc56ca39fe1327a8156cca9653dbd)
(ke 5 9 0x31c1a5470ab52c21423cef2ae43c8714726c5515721e23c691473d4d3))
(ke 5 8 0xcb0a397d1b42148727e3695727652d9934c34c296698d22ae32d3b06d26579)))
(br 119
(br 105
(br 190
(ke 4 8 0x1523e45698f52c62d4f2de58cb59571474ec6d)
(ke 5 6 0x28e6f57913f296478ab18ea38b08c75e4bd13b21dbd314c58559eaa3851cc75e56d))
(br 101
(ke 3 4 0x51a8e28d475e4a793b)
(br 103
(br 81
(ke 5 11 0xc785486952c4456d062a96be89b8a963cd08c752cb58ff2f4284c5a9e4fc5e4a5850afa2f547)
(ke 5 8 0x15758c15aabb7a9b9865b44dc5dafa14b5e43e4912ac2a4c7))
(ke 5 5 0x9911a2b42b4c35ec5189baaec794718b5acf90c3264bd))))
(ke 1 0 0x147)))))
(br 115
(br 142
(br 165
(ke 4 5 0x5f41fc4292a2b44793a2ccf9)
(ke 5 11 0xb32fa30a4e86b434d19264991543a88531c75966196c78614993324e8759f2a3937))
(br 78
(ke 4 6 0x5e9d655ca78314eb51cf95f43e585)
(br 190
(ke 3 2 0xbd2cc792b4f9)
(br 182
(ke 5 9 0xa593b0b35ac2b4214b30ad30a5cb7226455c759f2d2863c991f25ea8e37221583)
(br 214
(br 94
(ke 5 5 0x3ac75a8e4ed7913f28e8c865885244b318e37219631d7969499)
(ke 5 4 0xa7af24296b23cf93143fcb34ec2e46e46952ca397b3e5a5))
(ke 2 1 0x9d96b))))))
(br 190
(ke 5 5 0x7c97a9b9473ac5c82f4eb21a658ad85884f9d6254eb0eb274f951cd3)
(br 117
(br 187
(ke 3 3 0x6291d32d47)
(br 163
(br 142
(ke 4 8 0xb69ad2fc5989f31e21427c9d3e4678cb)
(ke 5 6 0xc58990da3486997a1a64caf21322f56d16626cd315a06d17a69ada274f9))
(ke 1 0 0x183)))
(ke 5 8 0x16b0e8a8e3e451d8318b1a69dada3e4bd33ca318e698cb0698cb2f57951cb58245474edad)))))))))
(ke 0 0 0x0))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube2_ : ClosedState 279 (0x20030001900004000000000000000000000000000, 0x4e002600000000000000000000000000000000) :=
(br 158
(br 175
(br 122
(br 182
(ke 5 8 0x5a9b905eb8ab48e08bd6342f45eb822a5390bd192b4b4a1b626464b322d255da10699322a589)
(br 196
(ke 3 3 0x16534a37d69)
(br 180
(ke 5 8 0x5589f27c558e2618c183888d30cbb0c715612a6b4b2976648b518b2c64fcc69872de5b8bd)
(ke 4 4 0xc693f2aed2957332c5ade6c565))))
(br 171
(ke 3 4 0x3226d94261b326c565)
(br 157
(ke 3 4 0x16ac49d62eeb1987)
(br 178
(br 180
(ke 4 6 0xcd62d6f362324eb62c5e986d28b7b22332c48df)
(br 177
(ke 4 6 0x1970b721450b32c8830cfd62c2d58f)
(ke 5 8 0x694fd304eb66469462d992841613ada52f4c48c7b62b78d296d31e2de1764bb226253f)))
(ke 3 5 0x16f312116b698f2f5a5)))))
(br 160
(br 180
(ke 4 6 0x2d5ad38a508c93d43d4bd0c9aee5bd65)
(ke 5 10 0x2ee30c559fa2d45e8cab62b7aca0b52c67a8b7aca2f56d16363458587))
(br 120
(ke 5 6 0x16d1a5604302639fe26539564c09ea102a298616a11a5145a8c130d69)
(br 180
(br 178
(br 196
(ke 3 2 0xc08a16cd99)
(br 94
(ke 4 7 0x9db8ad98c8a5e6c4609d634c85)
(br 96
(ke 3 2 0x6d8c336cdf30c6d)
(br 100
(ke 5 5 0x950bbb5a7e8db2acdb1025d84b92a1b33ac3adc52dc85)
(ke 5 6 0xff16e1fe30c81061b5acc90a5b8c3714a10509026686d8c30ba21495)))))
(br 94
(ke 5 7 0x3122d65d8f510a0816253b112324c492a1024285a88b305a5)
(br 122
(br 196
(ke 3 4 0x37c8d34a619c5)
(br 109
(ke 3 4 0xdf99b35a4f96f)
(br 91
(ke 3 2 0x9530c214c9)
(ke 5 9 0x11a7e9422d6b789508b12a5798628e0e2324af45c1a4468619921925d93e065cdf51cc396f30cab))))
(ke 5 8 0x176a2861945254ab16e30c468810810b19864ab5ad28388750a10b730464b4ac0957))))
(br 176
(br 202
(ke 5 5 0x186c0b029f9262ae2dc8515763c254c9224c348445d570d363caf)
(ke 5 6 0xdb2eeabb065dcc4b02da85ad8169458c6f85eb4a34d8f))
(ke 5 7 0x2a663cb186d5575dccaaa65dcc7ade186d8989654d29b55ad8104bd633d4c0837ebb98636d570f52f56d))))))
(br 142
(br 160
(ke 4 4 0x57ade5c417aeaada5bc528d536d8d)
(br 175
(br 172
(ke 2 1 0x16358c8d)
(br 210
(ke 4 5 0x1632f56d1655bceb0c73342f521)
(br 178
(ke 5 6 0x37cab8644cd58d53306322d89ab5bc25eb78cd1becc8669ab0df59d81)
(ke 4 6 0x604ab9812f521332628d55b45bcc0855d613558d))))
(br 195
(br 162
(ke 5 6 0xb99be9dac655c6446face1468f93b58c4855773416e59c28cdf755b5)
(br 176
(br 202
(ke 4 4 0x13e36d5709f31e49866ad663c955acc78b7484af)
(ke 5 8 0x3562ae4997731260cc56746744845f19ae286ab1a13e1be4846912131e5e828d212bdb5))
(ke 4 7 0x25e30c5b98f58c51855d9536c30d67)))
(br 117
(br 193
(ke 3 3 0xb0b32b2ade34a36d3f)
(br 144
(ke 3 2 0x28ab7986564af)
(ke 5 8 0x1952da0b55b46544fcc7946b28655632deb0b22276cf8db16e12ec78bb326a287fac660559)))
(br 93
(ke 3 3 0xc6ac22cea2959)
(br 105
(ke 3 4 0x2de1464a95eb0945)
(br 97
(ke 5 7 0x28c514519feb196d32a514b095e22d6f0af19a25d57)
(ke 5 8 0x18f12e304519fe32a65c7f58c51434a5199319ab2a7e32ab7957))))))))
(br 162
(br 180
(br 178
(ke 5 10 0xc764cd2875b161d6cb9591731932f697b3a1565cd6f051916c884fcbb1be5bcf7058d8b774db)
(br 109
(ke 5 7 0x47c9db1627647da132a6fcbb61c30e9d91f64c654654bb12f3557317132a5ad6f)
(br 179
(ke 5 9 0x25c789dd32a1026f96f30c34cb79c214630cff0f51592eece8618df4ecd5)
(br 172
(ke 5 12 0x2eeb191f13e2bc8d32a5eccf8df30c5c465d7317333abb9fe0c764ce119d1711869d8de9a55dcd5)
(ke 5 8 0x12e3ac2dcbb15e5bcc305bae62e6c998e9789d96b2ee54cf7)))))
(br 195
(br 184
(br 179
(ke 5 7 0x664d337cc36445b4ed1912dc5bcdb13b15e30c2bc61b1a326cab821da36c3c4c30c337db5)
(ke 5 7 0x978be1ea97ac655cdb16f1be4bcc30eb1b61aa36d911be3dd3b05da763d43d5530f55bcb7))
(ke 3 4 0xdf59d8f1671beb5991))
(br 185
(br 172
(br 127
(ke 5 6 0x305a50c3644b28e2b3231e469d630c63b3a34a64d95)
(br 87
(ke 4 5 0x6ab821864688b13a63d9d38435595)
(br 199
(ke 2 1 0x64cdb)
(ke 5 8 0x3dda56dc5dd63177186cf97b0db66425c5db2a051b4a6d858d952ecbd86db260bb18e25d6330d2f))))
(br 178
(br 151
(ke 5 6 0x35e5bcd5ac65bcc30ab0bd986d294618e30cbb0bb34a146655631955bcdb)
(ke 5 7 0x27e3545d86aace18e2de70b223fc644c30c9ace31cc764c5d9a5295911955bcdb))
(br 169
(ke 3 3 0x6ddbf356c8971)
(br 184
(br 171
(ke 1 0 0x19b)
(br 181
(ke 1 0 0x1b5)
(ke 5 8 0x31ed2993176979b639a644bb0a71766dac61b6b69aa0db4bc1b63565198eb39fe2ee35e979672665ecc3)))
(ke 1 0 0x191)))))
(ke 5 6 0xff17b3442a6c882bcc359d6d28cc88bb19b3fc156c88bb35414a4ed9130d71))))
(br 178
(br 185
(br 180
(br 230
(br 102
(ke 1 0 0x8b)
(br 183
(ke 3 2 0x1a54bc6fd8b)
(ke 5 8 0xd981ee6d8c74bc3247faeec98c485a96e30c81081324711aa16a60b4a34a15947d771a54bcbb)))
(ke 5 11 0x6d4116c8b3219722c325d92146a8204c93f4668c16d5ad197634644ac9412ee1ee97b3a1916556f))
(br 177
(br 81
(ke 4 4 0x25e324c719a7f89798631e4bcdb)
(br 202
(ke 5 8 0xc68f736c698c8b4a2d41b697ade1b630cd899a16f36c7b9590fd4bcbb)
(ke 5 7 0x2765b9fa2d4933dc2dceb18f0b7564d3063b566446accd30c664db)))
(br 159
(br 182
(ke 4 6 0x193654ab1461925d8519d60c7b4a519950ff64cdb)
(ke 5 7 0x60c66b2a34a979561b33dcbb05bb2a7586c43fcc731a3ad9536c36ca3))
(br 156
(ke 5 7 0x618b7b0636c2eed596f60d9d2dacc8cc8cc9b65bcf70ceb3264d59)
(br 183
(ke 5 7 0x1d66498f1fe1863065b8759fed5b964bc7fa5ed685a98d34434c36ceb63c19a97b32ca8c799518f6c553)
(ke 0 0 0x0))))))
(br 160
(br 177
(ke 5 7 0xeb62d2f12f5b4316979462ee7b86db1a3aa3545c428d993f416eb7b6263591)
(br 156
(ke 4 4 0x2ded686f9ab60d9d66428d8d)
(br 198
(ke 4 7 0xd3254638db17a193675691691425d8df)
(ke 5 6 0x1b10d8ae2ca9b760c60d932deb4860d6f46c306978f75dcb7ad264599))))
(br 180
(br 218
(br 102
(ke 5 7 0x6190a4f91a0da4484f8853244a8b8902ee8708ff1862048b)
(br 151
(br 201
(ke 3 4 0x2ec638db6bc5dcab)
(br 219
(ke 4 7 0x1d65b893176316192c192e2bc62c62c7128c31cab)
(ke 5 8 0x5ecdb18616cb72ec176bd93e0932dcc76bc5ecab69458c97)))
(br 200
(ke 4 5 0x2f426ddd33a5e90a3aa3245dda52541e4b5)
(br 172
(ke 3 4 0x19937a64cc09a5)
(ke 5 7 0xff27e28cc91b66092a2d435e5d8972f4f72f66dd770bd64c6f8c0a7ec18c097719360dad)))))
(br 230
(br 56
(br 209
(ke 3 3 0x11b564c30f76244fd83)
(ke 5 6 0x8d8c31a2c69a511b37cb79861a2254c1366d6b026cc950ff2d5b165c4bc28c97b2e2de65cf719760d89))
(br 69
(ke 4 5 0x65d633549d91755caf96f)
(br 43
(ke 4 5 0x1930ba6749fb4a64c6f9aa0db3556f)
(br 251
(ke 5 6 0x634d28254c365cc130cc58f71be16a5d9aa25e3dd89)
(ke 5 7 0x634d28cd5dccd326625636dc6f9a562c0ba4a8b51aac885084b9891aa30c9518920597)))))
(br 196
(ke 4 4 0x64cb88d56946dd8d0f722d9d)
(br 206
(ke 5 9 0x1b76b52f32593102102668409be2ae4b85e82492a354c316f12e19a6195922c6451b)
(br 106
(ke 4 7 0x4bd9336e69422d6f0b525c618df)
(br 97
(ke 2 1 0x648a1)
(ke 5 8 0x8b2de1b68d864d6f1be1fe4592e1b355dc50bb5dde10db46ddd2142e2648509b61922848d9562d4fd)))))))
(br 213
(ke 5 8 0x5d8d313930c30ceb18131d831a60619d6c19764a855cb798634c30cbb3341d6b786256331d2f)
(br 183
(ke 4 5 0x6d8c08c7b32b69993626498f18d3fc8d)
(br 169
(ke 3 3 0x32e645810db0db60557)
(br 171
(ke 3 3 0x644cd665d7)
(ke 5 9 0x8d0eb11acb9893225b5a5362b18758df6346645b58f322665b360cc49b106db1263d6331a9f981))))))))
(br 122
(br 77
(br 175
(ke 5 9 0x34c5d8df3162dd5902f4db192758b560c16eb7a5e056902618c91b62a4cd0ad3122f521)
(br 160
(ke 2 2 0x16f4bd63)
(br 205
(ke 4 6 0x67c30d475a4df25e63c36d87)
(ke 5 8 0xb70db4bc37cc358c2b28bb02624c1a8e32569055adea98565693c41aa4bd63183565a5))))
(br 86
(br 105
(ke 5 6 0x102a39162bc49921102618cd2ac204b70f715930cbd)
(br 97
(br 69
(ke 4 6 0x15727d5933e58d1f19b37c5596f)
(br 102
(ke 2 2 0x2044389f)
(ke 5 8 0x17b2ae4cc5d827c7959c18e448c393e1be40a4216737c5a8af17643863a5e2ae2e6ac86face4bca3)))
(ke 4 7 0xb4abe398b79335dcab04496e5d98e1763b4df)))
(br 65
(br 175
(ke 5 7 0x9f31c618bb0db2a44bcb50ab0ab16a27cc33342d24b82e96a2acb7)
(br 180
(ke 4 8 0xea6193a334274db08d324234b70891aa5e8b5)
(br 160
(ke 2 2 0x16eb18db)
(br 185
(ke 5 9 0x2ae51c55d7747c2bc564c367c9f96f2c606d96e12e61ac6978c08f70a355d53)
(ke 4 5 0x2ee4bc4bcb7097ac66d85bad618730cf1)))))
(br 68
(br 106
(ke 4 4 0x4e9761766386396e06d25cbd)
(br 109
(ke 4 7 0x5189d1952a46184f85d2ec5582ad392f42f499)
(ke 5 6 0x5e98e468bd2045a8e21465649933eaf89316e9c98615218e5e8ab0c328ced)))
(br 53
(br 180
(ke 4 6 0x28c5789f17a2ac0ea618559aa4e8b5)
(ke 5 8 0x16a7bb12b988516361c3124fabe1b62de55cc9186ce82ad5f1b69c84689d08d2acd5))
(ke 5 7 0x2ac4e9aa2de4ea4228c979861526d836c851462a4c9))))))
(br 98
(br 94
(ke 3 3 0xb7aa634a26c7b214a3)
(br 171
(ke 3 3 0x5c4c324237a384db)
(br 84
(ke 3 3 0x54cdb5cc8f8af)
(ke 5 9 0x1922c657cb4a3e664b892118712157cb4b0209331c669210a358c29d211955bda72726d8af0cd22d73))))
(br 106
(ke 5 8 0x5da5e638b095e16331d1f1591eeab93a214558b71573045ccbb36c688bd)
(br 90
(ke 5 9 0x18676876b021daab98e3b45b8bb1a61fa3044849330d1f0ed214264654e12bc102518c30c359cbd)
(ke 4 5 0x3249f2ac698bb0cd2ae6d8ed)))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube3_ : ClosedState 279 (0x800040030001900004000000000000000000000000000, 0x2004e002600000000000000000000000000000000) :=
(br 182
(br 178
(br 104
(ke 3 4 0xa32fa2359961cc88b5)
(ke 5 7 0x5c4755a90853557d33c6193230d6b0df6e4b5b2630d873041c29c96acc8ea830c9966591))
(br 87
(br 106
(br 105
(ke 3 5 0xd64c96b0991b4468c7)
(ke 5 8 0x25c32d931331265d8a38931bcbb89321c5b8dcad630a2d6ae9711e4c30a38931475748d1872dd13))
(br 70
(br 127
(ke 2 1 0xd9993)
(br 112
(ke 3 3 0x186314678d3)
(ke 5 9 0x24c5b92f2ee3223325759d51c4bcbb982314c30ce8f51b933a7898634d6b09f1131464c8d3152314cf)))
(br 112
(ke 3 3 0x6e57d4e42759d)
(ke 5 11 0x1860ad0771dc6b704519fa08ace85a96e4c8c530c7fafa0d35f45b8a91390569a6be8c51a4cf))))
(br 122
(br 106
(ke 3 4 0x6893a2dc568d3)
(br 118
(ke 3 3 0x7257d2b430d87)
(br 109
(ke 3 3 0x174618992757d)
(ke 5 8 0x5b93a5b9be4095a1326986996abe89c86f8a317634cad234c30b71322fa5a8186102699be5bd7d2b4cf))))
(br 143
(br 169
(ke 5 7 0xa31b610ecd86794636d93504342c9ad216ec886f9412d2644c3)
(br 177
(ke 3 3 0x97b1ee492f12f78d7d)
(br 201
(ke 4 7 0x3365045b8db1fe4bcbb8cd8cd9a661d8f)
(ke 5 9 0x5b8c78ad38463cd51b66986999b1b6e186cd850b521dc33662ec33ae194128e4ebce2fa15aa39be484c3))))
(br 171
(br 190
(ke 5 9 0x679a604e4cf1a4709a6cd834cad2b627ccb9beb596f1211be5accf0ad0ad37c4e8b545cc3)
(br 195
(ke 3 4 0x5f89313eb598f)
(br 220
(ke 5 6 0x18262d5334ca98cc9aac78c343c6fc1c2568c354d91)
(ke 5 6 0x1533559b0ad54ca31b309366cd333c1522fd9b1826d8a998ac6ae237cbd99166cc3))))
(br 206
(ke 5 8 0x1fe15a67d7d2a5410ff2824f92f0629c233d7717d18228c6f8c530c1324389d31e344d5)
(br 213
(br 106
(ke 4 4 0x6e5935a4b899106e47161541)
(ke 5 9 0x1c25bd7d2dc64cff14133c4e4c99b626644c9f0eeb2634d9b16f54c3b44cc8796f5f4c3))
(ke 5 6 0x5f4f736c7f8519635f4a93844e4ed18ac287095a12f5f4a92fa30c7695a40b7230a17625c5a8d363cd5))))))))
(br 126
(br 109
(br 190
(br 97
(ke 5 7 0x4c8a32de25c6f0974bc4f94212e43c2ec9f17e4e85186593a25ca5)
(ke 5 6 0x31667cc78c787a98e5cca14bd630bf21e548d592eb984bd632edb304c96e28cd3))
(br 180
(ke 5 7 0xcb09f254ae91231e609aa10a5186658f284322508c519127595)
(br 178
(ke 4 6 0x3667a98f62d992e664464d71)
(br 174
(ke 3 2 0x505955cc6559b)
(br 194
(br 80
(ke 4 5 0x61c529730a563cc7b0e5cccd86192f64595)
(ke 5 6 0x31e17628cf518f295710f57d458cc7b2ab9828c4bcbb61d3b))
(ke 4 6 0x66ca50a56a4c8864557276ca8e4b6a3262ed73))))))
(br 112
(br 97
(ke 5 6 0xae9851c4b18af57451985254254578439465685bd851855f49d)
(ke 5 8 0x13e5485bac621c152be93a28ccb0ad0ad31e2bc254a12dcd316325e27cc7))
(br 97
(br 82
(ke 5 9 0x58d6323e284c70792bc6145d94625c2ec4f83c95e28c654c297d25c710a337c6149d)
(br 64
(br 80
(ke 5 7 0xce95d10f15d61c255732d2ca8f228c358df16f1be4e851976be965)
(ke 5 7 0x5189d12a0872ba2ed955bc438a31ea2ed7d17d37cad))
(br 76
(ke 5 8 0xa0987574b98b8a8e12e0772bc7914721c4e49d47c4f8af2fc51c628f528d7d09d173254b7)
(br 96
(ke 5 8 0xb49732355d19d2ba4a815eb59aac284aae25942ed7d)
(ke 5 7 0x13a06f2bc51c9d16e6a81b57d704ce9a15744a9652846f9be3689f284b881ac5d8a32855d0a12548d)))))
(br 82
(ke 2 2 0x7932cd5)
(ke 5 9 0x16e449aa21c4082049995345ccb0578c11125b8cb23e594b70d52bd1734c518594b72643549f)))))
(br 189
(br 180
(br 206
(br 190
(ke 3 4 0x5b8d31fe38437cc3)
(br 205
(ke 4 5 0x1aa2266f95d51cb798634c33cf5)
(ke 5 6 0xff1b31eabb84e8df0c35dd4704ea5e5bcaea8e618f191d4ec64c618bf5dda1)))
(br 106
(ke 3 3 0x3d5a12ba2b24ed85)
(ke 5 6 0xc9afe46b265699e2ba764cf19633651b26708384cb2ec608df4ec7a9864691d2ee182d097d193654b7)))
(br 190
(br 156
(br 103
(ke 5 6 0x12f58c8b18e11a6f98644c0de61897ac651822857aba2a4d3)
(ke 5 6 0x6f99930a61847d990a32a4ed15e618a318e34ce10a308d30cff))
(br 206
(br 111
(ke 5 7 0xcd9213324682359b44c33db330c146204c32ca698ff)
(ke 5 10 0x18670cc326666caf15244c518549a619e19e30cf52ec3d4f1))
(br 96
(ke 5 6 0x658265733fcb9ab24f4b29be28cd324261897861a76594b7)
(br 86
(br 200
(ke 3 4 0x1736fc67aae4edd9)
(br 204
(ke 4 5 0x1fe658679462d65d8f511f0cf55cdf)
(br 220
(ke 2 1 0xa92a585)
(br 224
(ke 5 8 0x17355cd99736fcbb8b9a5e186186699132e6cd88f86fa7634c4eccd92f284b98d3bab008f5)
(ke 3 2 0x3aaec8a968585)))))
(ke 5 10 0xa30af14651cd39be9d97330c0a337c37caf30cd316e19937c6a428c9d574c504bd633fc28ccf2a437d65)))))
(br 185
(br 163
(ke 0 0 0x0)
(br 127
(ke 4 6 0x31a196c98a3654595a90c761461b4e13a5959d)
(br 157
(ke 5 8 0x564b299528cce99e1b9594d38ceb2a5b8ca9a70f5594cb0bb1592bcc3)
(ke 4 8 0xc28c2abaac99d19d1da674a516eca9b33365652f))))
(br 200
(ke 3 4 0x689851aa32ac399d)
(br 178
(ke 3 3 0x7f9130ff6cd99)
(br 205
(ke 5 7 0x2ae31c234df30c30c6a99611a1862bcd534c27661b0e2725fcc34ecab8f50cf674a3)
(ke 5 6 0x55c17661b3a18669ad61461be578bb1bed099530d3b)))))))
(br 203
(br 105
(br 103
(br 84
(ke 3 4 0x16e22c498be0de24caf)
(br 90
(ke 3 2 0x2e24e463d6f)
(ke 5 8 0x1169c8810e21064c8204851325b8ab8c302f9025b85748124c5195a16f1be3695e132284c5)))
(br 109
(ke 4 6 0x1952856f2dc608429462a6504a9)
(br 112
(ke 5 6 0x5a8c312ab796e16e548a305bb1e438c328e1aa498e263c3446a8a921caf)
(ke 5 8 0x2d65791f1be6189317715e63cb796e1862bd470439be35517))))
(br 98
(br 101
(br 84
(ke 3 4 0x474be99e19e528db)
(br 144
(ke 0 0 0x0)
(br 174
(ke 3 5 0x1daa09952ee352b28d5)
(ke 5 9 0x36ab89652d22e2be8389160e24f90a274528990710f22fa4c8b223a266be8ed28585))))
(br 35
(br 111
(ke 3 3 0x61916284cf28c22caf)
(ke 5 7 0x27c638971526d854cc996536ca305196343c43cdb33c3544c84c8af5bc21c5a8a34e44b855c713c4c3))
(br 109
(ke 4 5 0x8513213e6089713a09528ca9)
(ke 5 9 0x4994627cff0518f127cae96f1c49c95e0e24b9861862e65196e1fe15e619be2e643c8981c50f30ccf))))
(br 112
(br 101
(br 185
(ke 4 4 0xd12b45f4a909d31c284af)
(ke 5 10 0x4395e2bcb798f5a48795a15e5285298e33a5a4205851955749d1532c6574c89521464cd7d))
(br 109
(ke 3 4 0x4e8852dc548c7)
(br 99
(ke 4 4 0x4e4a12a66a93924c2de6a8518954e4c3)
(br 91
(ke 3 2 0xa133c5bcc3)
(ke 5 8 0x8731e64cb18a910f10f1429c8794e4438a319d2720e25192a25eb795e2fa4e447d852d4c3)))))
(br 70
(ke 4 5 0x89ade618ff2dc6f840a1e44ca915e30ccf)
(br 91
(br 185
(br 101
(ke 5 8 0x4fc4fc8b0ff31c31d6f1211025749d13f2de7b9a23dc9996916b22c679952bc5f4a9)
(br 65
(ke 4 5 0x608c71fe2de67869cdb3dc31cc3)
(br 47
(ke 5 10 0x12e3047bafa3b45f45d15d654b29464cc1ea58cdb1cc18e51a2626632ab79861fe3dc93)
(ke 4 6 0x609b633c6387b9160ff31c930c72de2bcc3))))
(br 195
(ke 3 3 0x1ea618b79b625e3fca3)
(br 190
(ke 3 3 0x11346c9996f)
(br 180
(ke 4 6 0xcb64d1d1ea33a32cd531e2de57595)
(ke 5 7 0x1eeb78a932c44d5d1b62de4ccc308328ca9b0a644ca98f2ca5c497)))))
(br 103
(ke 5 8 0xcdb368797d03b5cca315e2a6458b19b617743c44cdf0632bccb)
(ke 5 8 0x5cccb0cb28c4f8b995e37cff33aa095313e17425c438a993e608d10b8ae65045cd7d32cdb)))))))
(br 112
(br 217
(br 156
(ke 5 9 0x2a4d318e2dc5a9a62bc34cc76140f2294a932c2fac29862e61865cd9d1855f5590b99b566565)
(ke 5 7 0x21e32cb184299d34c6dc58c6595abe95210e10e2dccf12651caf34c63821ca936d93))
(br 224
(br 174
(ke 5 7 0xc38ab91a11a6357333a2b264d950af126234ac8792bcc31a66a97d)
(br 156
(ke 5 6 0x6746d5731591262eb0e0c761ca505d504372674a55cd85)
(br 183
(ke 5 8 0x508cb31a0ee5698658d7d0a9674a39865f4998beae663caf0429526d86185696e2d4578a997d2a4d3)
(br 201
(br 180
(ke 4 5 0xc516a2dc2dcd30d531c336658930d534caf)
(ke 5 8 0x17315e31c2b4d327c5b8d319634d0f33c58cc70cb2e651820ccb0cf28c6995ec298d))
(br 84
(ke 5 7 0x61cd890a17d10e5f98f18eb98ba4cd9d06997e18f142214a333c1144e96332cad)
(ke 4 5 0x1635a44e8b50b9946c28af))))))
(br 194
(br 185
(ke 5 7 0x69b1ec794667865a5ec7893146564db13930c274c797769c4e553)
(ke 5 7 0x2c66d8a99524e58f34c51a5e5a4c98d32a665834d1f3566183558f19564d9d))
(br 174
(ke 4 5 0xb998630eca93ace89c89db42675b5)
(ke 5 5 0xc7b225950f0db31ec3959674c898d5cc5bcda99330cc79930c30db64c9d67569)))))
(br 91
(br 105
(ke 5 9 0x64c8118e5745487f17e1ee5dc5ddb313958c25d9347c354af0af1aa30d6f)
(ke 4 6 0x25c9f8af18e186c393909fae2284bb))
(br 84
(br 98
(ke 5 8 0x2fa2264588734c6933c3fc990cf2947686d4274b18876145cd7d6ccdb)
(ke 4 6 0x17c8b14624c234af15715e438db))
(br 105
(br 109
(ke 3 5 0x19e5d8c12844b8a3)
(br 217
(br 106
(ke 5 9 0x1320bb1e25792a32c8b17625c234af19e1164983c8f132630a6fb3a568b5)
(br 97
(br 178
(ke 1 0 0xdf)
(ke 5 6 0x2fcf111a78863932578971dc458459320eec890e40aae5084c84c95a234af37c23415e6f8d15f539))
(ke 5 8 0x4c97715e5944097631ca11392d437c5dcbb0c72bcad)))
(br 103
(br 87
(ke 3 3 0x17d2d63b8c7)
(ke 5 8 0x11f1ea2143d4932b4504bb8498c72b443973674ab96b272619422fa5a8cc86191a18e4c8438c3204a3))
(ke 5 8 0xad16f1be15e3d4abab62ecdf5ac47d7730c1be47cc315ea386f8c58bf47c2d4d50d52bd17))))
(br 109
(ke 3 2 0x7331c284bb)
(ke 5 8 0x498ed31c21d852e27691732c2bc3c49333c7f86f8770a508d2725089922c1dcb2976254c3))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube4_ : ClosedState 279 (0x800004030001900004000000000000000000000000000, 0x6004e002600000000000000000000000000000000) :=
(br 122
(br 196
(br 180
(ke 2 1 0x1e530dad)
(br 175
(ke 1 0 0x187)
(br 160
(ke 3 3 0x54c9912a698a1)
(ke 5 8 0xabb02594c3146618bd16f2dd530c35f42aebeb5e3666345bcb50a9986c39a60d35f59b))))
(br 126
(br 100
(ke 4 5 0x54d81181594594b1a8257c6b569)
(ke 5 9 0x519322845ac95102c38b2abe1ad2856930c30cb68b1a820c716ea9b021476b56913f57cdb))
(br 156
(ke 5 5 0xc35b430cc096d61d655957b33e33267d6d0c36355f)
(br 105
(ke 4 5 0xb69410b55f4af85e8af61c99)
(ke 5 6 0x604db19e30d6d2b6618cf17d3b57b17d30e6c4b496e17d05ab5a2f5696c55f)))))
(br 194
(br 80
(br 126
(ke 5 7 0x3026d8a99869db026da765acc331ec38c7ad231eaf8af9993021b65acd998f61d65)
(br 156
(ke 4 5 0x1bed9aca63d872ca294cf1b68797d)
(br 196
(ke 4 6 0x57d9356cd363c9d95309557457d65)
(ke 5 6 0x16eae9531863266989dabe2d2a08c30c35acd3153282548c393f57ded))))
(br 44
(br 157
(ke 4 3 0x61db12fab196ed69fa62569)
(br 178
(ke 4 6 0xc9a7e30eb78c3b02332ae8d89992fa9c989)
(ke 5 8 0x34c2d6654c7b0e5a5813b2a084cb422c65a58f1b3382382c7a721af4e5813121a657ca99636c4bd)))
(br 35
(br 175
(ke 3 3 0x5da7663c57565)
(br 169
(ke 5 6 0x1b361c2f4c317a46d8760430c65ade0931862fe5bb0e6bd63)
(br 174
(ke 4 6 0xc98d35045a583061b0ec086658759461d3b)
(br 173
(ke 5 13 0x1633fc498bb0cf28c63d8927636ca92f615a326c48c49464e4e113930c4eccd8cd98f5a4fd18f2ee5acd3)
(ke 4 5 0x10aacab234d8f10f6040b7565694ec43d65)))))
(br 157
(ke 4 4 0x17d2ba2bebd9ee58c6f87e95f2ed69)
(br 178
(ke 4 6 0x10f4e57b0b7304c4861c4a9c2d886cd873367e95f)
(br 199
(ke 4 5 0x16a4e42bcd3153624b7b12152d88c3a727095f)
(ke 5 7 0x30ca99b32d215361cd335e43c13930c6997a3065055d18154dab)))))))
(br 218
(br 178
(ke 5 12 0x679531b336c618c09b63246998f1bea98bd1d50db664604bd55d870ccb0eae8c0afa33261d41)
(br 82
(br 160
(ke 0 0 0x0)
(ke 5 9 0x157121272be85f557634ac8c78df54c61b0e6bd8118f18154cbeb122ae1b628c61b0ecd82c26d9532a50f))
(br 90
(br 180
(ke 4 6 0x1026049d97d0e1276a38a397a33662557)
(ke 5 8 0xc497b272b6b363663b58115718f62460cb598f604186c0aa6c380e2618619a6abafa2fa5b541))
(ke 5 8 0x10a2a6ab90a12ac0a1e09543db908507e92aaea825f457455cb090a10ac78b08fd3120c92155360587))))
(br 178
(br 195
(br 97
(ke 5 8 0x3aa1467e8e2cc81b49937c5bc6cd39302d68bd1815743022aecc9fa584c9)
(ke 5 7 0xc1aba7f94632631e519b63265d863ce119336cd305bb1634d5309f95736db3))
(br 160
(ke 3 3 0x4ab52ae9b1)
(br 190
(ke 4 4 0x132cc86099ac095732461b32ea8ab96f0b7664b5)
(br 205
(ke 4 6 0x93324678619b336d0f0db2da30cc49462be2bcd3)
(ke 5 7 0xc33326257b1894fc2ec36cd30fd30c36c9f95d2f6afa1e272c5a1e32eb799304fd5f3f59915f625b9)))))
(br 190
(ke 4 4 0xcc8708a958dd92d460561)
(br 160
(ke 4 3 0x2c29daba61c699965493b58563)
(br 205
(ke 4 6 0xcb1461e2618b098954c33c619a6ab93b)
(br 220
(ke 5 9 0x312548cb8e11532a42d58961c1b630d5318914a6189f0a936c51aa6c39fa5642d56d)
(br 195
(ke 5 7 0x18ea98c3312abac24ec519fa1b6a99b63fc5bb121061dca53f4c30c71b616b254c33842dc5acc334d81)
(ke 3 2 0xabb1234d81))))))))))

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H4_R1_H1

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H4_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H4_R1.H1 := by
  intro c hex hav
  obtain ⟨s, hm, hr, hb⟩ := hex
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact cube0_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube1_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube2_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube3_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube4_ c (not_goal hav) (factMask hr) (factMask hb)
