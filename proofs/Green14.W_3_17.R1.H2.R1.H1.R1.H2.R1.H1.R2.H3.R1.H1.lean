import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H3_R1_H1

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
private theorem cube0_ : ClosedState 279 (0x24000d08000000000000000000000000000000, 0x20925b20b200000000000000000000000000000000) :=
(br 174
(br 157
(br 119
(br 193
(ke 5 6 0x2f639ebc8db6bd9f356bc9991795cc2ac62cdb5a577)
(br 185
(ke 4 6 0x931b6cf97b5e411a75ab234262d69)
(br 201
(ke 5 6 0x33a6a89f1791a15a4d79b6355470db5dcb485a9c255963)
(ke 5 11 0x1b6758931362fc0ae6d976b19473165ec594cdaae2f22fd77))))
(br 95
(br 112
(br 73
(ke 3 3 0x2153711e27d792e4b5)
(br 85
(ke 4 5 0x31abc9812d6c99521792a57b)
(ke 5 7 0xc18b915211e16ab08b920c174be9372c23185e56105c96a4fac247854afa64ccf97b27cb19734dca3)))
(br 104
(ke 4 6 0x23c799732e4b1ace3142f4af)
(br 108
(ke 5 8 0x5b4bdac6196398831465b8584a32c66283145b88f28cb19361872dc93)
(br 98
(ke 3 4 0x6a9691a44c8a9)
(br 101
(ke 4 5 0x16726cb38b735426aac9892842dca9)
(ke 5 9 0x5bac2b695909d26c5b9aa09b264b509f1aa19a478a12e4354c11523125b4f1))))))
(br 207
(br 71
(br 112
(ke 4 9 0xb08b64dc428951065c8cd1526d8af)
(br 121
(ke 4 5 0xc49522daf29b98a2f4db0c50c5354af)
(br 117
(ke 3 4 0x2c24d44dca936c314cd)
(ke 5 9 0x314d51263342d25858328cc50a91829a85dca3306c4841b262f265cc4ac66d8af))))
(br 87
(ke 5 8 0x79ab24f8cb19a344314e108328ebd82d98a798be93e2ecd50799aa438345670d51f493)
(br 109
(ke 5 7 0x2a46087998a18251862ad21892a44dcc38831f4d93846045ccbb314b9)
(ke 4 5 0xd124c5cb067585dae63cc314a3))))
(br 215
(br 87
(br 121
(ke 4 4 0x2dcd930e6c9722f58727cd9314234d5)
(ke 5 7 0x1692dd590e662893354b18a32dc4f89336428c28d371960b7364629727585586c8c528ce1))
(ke 5 9 0x1563059319762cbb9832e62e4c09c24d4cb98961cdb0bb5ec3ccbd85e5872d2b9820cb928cb7))
(ke 4 9 0xd51b2354f312660d872e658461d8b0a39aa61cab)))))
(br 158
(br 112
(br 172
(ke 4 5 0x1aa3e8b32c61b4a10d49a51f4b9)
(br 84
(ke 3 2 0x4dcc0a8e5ad71)
(ke 5 8 0xc58cd8bd92ac0a8e624172255811931a6c4ad6312bb8d962d6526a5acbbb025c42ac5acb7624b5)))
(br 117
(ke 5 7 0xacac61a6a384e8a385c9372deac9b2799772fe2b24f9822e4548b089f364db)
(br 122
(br 105
(ke 5 7 0x19f2c60cdade47b16b586aad6448b518936462466d652e4cf0b915935547)
(br 106
(ke 4 6 0x36c4986daee1423bd872fe499362dc5c563)
(ke 5 8 0x5b9a3304304a316b2d46c89a9666785c8c9989364db0b5aca0678db6bd595dd63)))
(ke 5 8 0xdb2d6b28498bb98258c798cf1471e635e5b9b211a2ae6a89d16f275892f65b45dc4f885694d92e559))))
(br 163
(br 172
(br 108
(br 189
(ke 2 2 0x2e4c098b)
(br 210
(ke 5 7 0x698f362c64d6f19366c33262d935dc332bb85bd9b62da306a8d167583)
(ke 5 8 0xcd9812e45999933d8b2e4b785e9aa698b796e09f4dcc50d51a366d6d)))
(br 78
(ke 5 8 0xc5afaab96f2fe698ce8eb31462ccfb0209b64cbb869b16146605a30eb60cef0c0afa3557b)
(ke 5 8 0x6759f2f61a6ab8ab15717eab8cf9366985c9463ac2e455af6608608669562e581)))
(br 188
(br 192
(br 155
(ke 4 6 0x684cdb267086caf63343cceb)
(br 215
(ke 4 5 0x68ce78c1977274eb4d462cc5b265dcab1c5584e1)
(ke 5 9 0x34cef1ea1ea698d916d3345c8e097f172758788eb5ed9b05dccf98b2e43656166ce1)))
(br 214
(ke 4 9 0x17719e62cbf9a32f6f19833d40cf34d8b75462d65)
(br 71
(br 122
(ke 4 4 0x558b3172c58cfb3669983)
(ke 5 5 0x2eed19930be9a6c58cd8b7aee5dcaf1b270b3a1de2d4a318b34c5dd9338565))
(ke 5 8 0x2e45dcc1a3a2ee7a8598d31c219a6c9af384be99b5dc694bd867cd355d1d1835b479))))
(br 184
(ke 5 6 0xc8ada34abb89bb022ca60427cbb952c5860c6a98b2e5c90d2aee39ec08c898b5b599)
(br 192
(br 108
(ke 5 8 0xc55b4b32e4bbb9e5b59966c788346e0b36c58b082ee709723c5c16bc73c36da32f63cd37)
(br 92
(ke 4 5 0xd10bd9d66985aaee27c7d10a7096d)
(ke 5 6 0x26e7589b98b137156cc9c232d37314eb1a223a3167a9a62c217e9b8ab38499)))
(ke 5 6 0x5dcb6b322da5c8c5b3664c28d771a6ccaae2ce34ad799b1835b4336758e162cd9)))))
(br 166
(br 121
(ke 5 6 0xd5274c51373642d69b9526d96b3165f57709d18b3344dc2bd8b364eb0c518b3342fece93736559)
(br 193
(br 187
(ke 4 5 0x1b661d891875e4b48694b98ab69d59)
(ke 5 5 0x5e467d7f19f36d8758d692f6364cfad6625632b21cf5cd8b1bf3ad67))
(br 177
(ke 5 7 0x2fa2fac49591812c22fe5c97f65c2a4ef19f1875fd8969cdb1973025956b)
(br 185
(br 181
(ke 5 5 0x1596bc2bd9719d5fc63462d693bc3bc34ccf0cf65d9f)
(br 187
(ke 4 5 0x6c9692b2352316bc9c22f277997)
(ke 5 8 0x7a91d30231a62d972b234e34e4f9ea34e5851d67c69d590b0b3e7581c2548d933c314ef62cdb)))
(ke 5 7 0x62d572ce69cbf82dd8b2cab58bf9562ce62c56426d6b55ccf)))))
(br 155
(br 172
(ke 5 9 0x3345ac5acd933c1dedf97f2e62e6cbaaecd859ad605d9de67da758cdb1730d95acf3)
(ke 4 4 0x66ccf1815946057168cdb))
(ke 4 5 0x3425bc66cc136c6782a57738599))))))
(br 157
(br 177
(br 119
(ke 4 4 0xbb9766d8bb86f32c24cbf)
(br 199
(ke 5 5 0x1723c4b08d50db0c528c8f0e119633a314a30c526cbf)
(ke 5 7 0x1461b6bb8438e10a91d63798a385af17b5dcaf0e11770de2ee70b5e24cbf)))
(br 81
(br 120
(ke 2 2 0x16d27cd1)
(br 180
(ke 3 2 0x17a6c88f5b4db)
(br 108
(ke 5 6 0x17917b564bf634e1584ac98ac08c0ada2ca584bd8b0adac98a9)
(ke 5 6 0x1522e4e118a34411e3158127c20c20c9f64cdb181344c1))))
(br 73
(ke 5 8 0x779a25d86a95e32630454827cc127cb68a92e5811935a4db07f07f64ccb0cb1b2384bf)
(ke 5 7 0x15e1724f8b697d36c669aa5f4ac96d5e43845d8cb0bb1826dac20539de0c13bc9f36d69))))
(br 163
(br 120
(ke 2 1 0x658cd)
(br 186
(ke 5 8 0x62d610a316136c7598ab985c8cd1612c24993a2a462cb09728e85caca2c4d3)
(br 192
(br 92
(ke 5 9 0x708eb0b9ada0b6629b63163058b35e19e5a8cd2fab285a9f22c4d3)
(ke 5 8 0xc136ccd0cd1b234c18a4f8b099a6d93a1f27099e2fc26cb54747a9a62da34cd90be961304db0db3348f))
(br 108
(br 188
(ke 4 5 0x33469b165bc5cd610b95b5a5)
(ke 5 7 0x2f634d592da12631662d6d58433d6f28ce19993165bd595cc16f23d5934da5))
(ke 4 5 0x2e61de5dc9f316b99b611a594d3)))))
(br 109
(br 102
(ke 4 6 0x16331c1cd8b26e2e64182e48734d4d)
(br 154
(ke 3 3 0x332c0ab25dcc1)
(br 155
(ke 5 8 0x6c90a638bd18213e63ca30e121418f28cb198a4eb022ec534a9)
(br 166
(ke 5 5 0x604b91963d4a90a92ec354694694b90b919b31d8162cd9)
(br 84
(ke 4 4 0x2c63d462d773022d63057d)
(br 96
(ke 5 5 0xbe9de759a6c791e28419e69b164d8c79a6b08c79a647ad2604b9)
(ke 4 4 0x2949534d992e41a64297a31e3bc9d)))))))
(br 103
(br 154
(ke 2 2 0x3e454959)
(br 155
(ke 4 4 0xac8c55954d364e128c5656b)
(br 166
(ke 5 5 0x6042fac09521de1726999a2ed7714634c5c4c797758cf1)
(ke 5 7 0x16f364b48b92d4608a95f434c34cd95645641ea47ad21c2c0877976bb82845dac62ca3d4c095934d6b))))
(ke 0 0 0x0))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube1_ : ClosedState 279 (0x24000d00000000000000000000000000000000, 0x125b20b208000000000000000000000000000000) :=
(br 120
(br 159
(br 105
(br 177
(ke 2 1 0x1412c4b9)
(br 117
(ke 5 8 0xb30b35342bcae8ad264b896614e3145c926a39ce19263c152a69260b924c578a951cf3)
(br 102
(ke 2 2 0x28e558f3)
(br 175
(ke 4 6 0x3024c8c12d2738608b90bb18e6a9261915a4c9)
(ke 5 7 0xbb182b48598af344224ad185060a8ec093228253459d6b1692cc2cd712e4e7)))))
(br 117
(br 100
(br 157
(ke 5 7 0x5aaba535832a52f0bb15d2bd890ad9524f8c4966b484a86296d57561)
(ke 5 8 0x2c215eb89733363da9a1975cc5cd4717160c9f04e8b98f60f6bd89f3fd8916318b0a92f6b18c52bd2f))
(br 99
(ke 1 0 0x9f)
(br 108
(br 98
(ke 5 5 0x1895345056d093312a6a8249966798815b4b6902b48b6a9a574e7)
(ke 5 7 0x14d1e6c492f0f30b914a738294b351d6d14d2ba5349f4ec9785fa8e1761892e541294a9))
(br 98
(ke 5 8 0x15d504b694d09328eae966739722a42da6644a9712ba1835754d39d69)
(ke 5 7 0x1ad25e5c56102ec815a54d2347785a49d93e1661692cd3b2356d)))))
(br 93
(br 127
(br 99
(ke 4 6 0x588d513e344628b95cc9309f126c08a1)
(br 106
(br 98
(ke 4 6 0x32429ca6ae660c9f09d902648de96d1a569)
(ke 5 6 0xb5225892342cca6af60fa23c182b09662d55f14e5ec593065acbd96608124da326d69))
(br 100
(ke 3 4 0x584a68c4aba9d8af)
(br 104
(br 176
(ke 4 5 0xae94d2da15d264bd91a3149f4ec264af)
(ke 5 6 0xc494118957427c234a0b46b48862ea2eadca82b695d09f28215d24c8d5a459))
(ke 5 7 0x5c813e0f6599727398a2ba334c1173346166c18ae94d27c2e6d1983204e731569)))))
(br 177
(ke 3 3 0xc7574d90c74bc24d3b)
(br 122
(ke 4 5 0x4d9264f98eaf93b024d6926ce7)
(ke 5 7 0x162b48578c934426c26d6b5756b5a426cb31992bab098a0a52ccd939d3b))))
(br 121
(br 157
(br 95
(ke 5 9 0x2d2294d11922e466abe28ebd86a9360732745795d19a324c516929a574a9)
(br 87
(ke 4 5 0x312cb989574312aead22baa386696d17357561)
(br 63
(ke 5 8 0x17b5ecd095f5a4244528ad624d1043ad2628b499219a534b4849ada574d9)
(ke 5 7 0x25c931b22da2d24aad26492eaf97f2f6d58b68a6b0257547))))
(ke 5 8 0x15e2bac48b6ad20c1ad2499a22ce2be4994d2a57315e173091604933145098e2be28426cd916d2bccd))
(br 99
(ke 5 7 0x1361eab1926598d9966a69631413d40f6598cd6045a43354d282a6b12282af9a2354b35ccff)
(br 115
(br 89
(br 108
(ke 3 3 0x1612d253457d5d)
(br 98
(ke 5 7 0x574a68e62ba9d8ae95e15e25c6ad3b5b56915f14d2bc13657ad22d22f63c8b54ecb9)
(br 106
(ke 5 5 0xa69ea4ecc18973fd5f15f5a48d0b51264dada15f2ba2d2575833fd89)
(ke 5 7 0x2d22da34aa699d3fcf5122a68a6a762e56913b5748d))))
(ke 5 6 0x2ce3fa762ba2dab491a3545a42d2b981cd6960cff3145b4bd85a4c54ecb9))
(ke 5 6 0x17314d2bcc4aba60d5d5a4535610aeb0651cd54ecef)))))))
(br 171
(br 180
(br 157
(br 97
(ke 5 6 0x3323043455f364af8d12a45785f8d115e15e6649f3142bc604634d124c5dcaf8e72ecef)
(ke 5 6 0x3449357c5789f2eccb54c738bb1260933bc9f3ac0eb27c5f8c95b4a3))
(br 158
(br 181
(ke 4 5 0x16306798558cc30e7254e08a93d4d3)
(ke 5 7 0x1ce698bb3d55f18b1ea684324325632a58f53416357ca95f4c31c116357d77))
(br 166
(br 177
(ke 5 9 0xc78cb1a4649862c46797718f34a18f33d9718f3bc3346198ab886ccb88dcb1e618c91aa5dcd1)
(br 117
(ke 4 5 0x64b2e69ae2c795309d30e4f8e7)
(br 105
(ke 5 8 0x618648b91926883495231eb89861722b4e717133cf5)
(ke 5 6 0x186779875cc4e866b0e2bed5aee30ec08344af0d130d6d))))
(ke 4 5 0x2da324cd0c93ad5307a9a6af828c75aa634d7d))))
(br 176
(br 157
(br 188
(ke 4 5 0x2f6d097d5749f0ae99a5f4ef)
(br 204
(ke 5 6 0x64a6a32a6197628d8b09f31abd96d3646498a0c931567)
(ke 4 5 0x658c512a19aae8618c9344344314af13e254d9)))
(br 177
(ke 1 0 0x13d)
(br 117
(br 163
(ke 4 5 0x26a4f8ef0b92558b34c2e46498a18127d79)
(ke 5 6 0x5cada9a93e14acaaa60c513e9a9ce2a65b57118b18a5e577))
(ke 4 4 0x146192778dc869a8e3158b3253530d6d))))
(br 184
(br 188
(ke 5 6 0x5787ab3e34abba8e1dec3b0e77aee192698c3adaa6963)
(br 204
(ke 5 8 0xbb823cb9192192bb986172739d69a96307a8c9744324c517232ef29869aada1d657537)
(br 166
(br 100
(ke 5 8 0xc36945c8a91f4628850bdb4a66862b92b6834c23dc967cb19ea11e31577)
(br 92
(ke 5 6 0xd360454d63163314604be9870c56956d6ac578c39d634c54c61ac618719a629635ddb9)
(ke 4 5 0x63c7d19ec694ab181f5a55b4c3)))
(ke 5 8 0x87172dc8c95b4bb986152618619721864fb1e5dc27ce73ad35))))
(br 188
(br 174
(br 157
(ke 5 7 0x17706a9ea2e57d17d30c5dc779530bb57cc915e28c9f1d630c738668c93bda1)
(ke 5 7 0x324b6abe0c95cca98c35dc186cf8a695f5dc75afa2ee64ccd2a66587a9a60c12eec98d33ad47))
(br 198
(ke 4 5 0x1dec28c3952294ef0cf2a44995e30a2a4d3)
(br 192
(ke 4 7 0xc31624c98534c34ca90a919e1622a4d32bc61587)
(ke 5 6 0x31e5dcb90c31a67a8c28a9aa670577204cd1d50ef704bda761917056d))))
(br 108
(br 158
(ke 4 5 0x9d8cf1ce152372b5b1e5acc2a9a5dcc3)
(ke 5 9 0x18f65cc32ba548ae98a07458d30d6357c126618c5b1e5aca39a6342ba96d))
(br 220
(br 92
(ke 5 6 0x5b57531a28cb9b0e11e69868ac6a68549350b55b53d)
(ke 5 9 0x27a1170a6adac798d2ce5d58f4d4bb8a68b1a7ab59860a33443456d4eca9))
(br 92
(br 105
(ke 4 6 0x24c9513229abd8c10d29a98612a678b1)
(ke 5 6 0x4f4549a12faccada30a58d4d284b38c70ed34418e6199e9a8ba867aba534c5))
(ke 4 5 0x69a6a4cb364ca8e5ac265770c16855d))))))))
(br 117
(br 115
(br 101
(ke 2 2 0x1264f8b3)
(br 96
(ke 4 5 0x1a651cb31a6b08598d36044bd69)
(br 108
(ke 5 6 0xb32da4db0e408fe1269785991e166254af31451cd3)
(ke 5 7 0xd35e45e4af0951024bd693142bc4789b24c6998a24c8f04998a5796627cb917f1614bcbb))))
(br 163
(br 105
(ke 2 2 0x2a4c08c9)
(br 101
(ke 5 5 0x30aa695d5e57932e6656d2c21324997307d28c1fcb327d81)
(ke 5 7 0xef1b20fe1b2b693e669663025b4ba94a6c98a093314af16d2c22ccc9)))
(br 151
(ke 5 6 0x3d4b499215e2a42bc9f364c09975a57713e2d2c0ab618ab184f8ef584cb)
(br 169
(ke 5 6 0x499b26c8873246c9263f8c4864ad2b78192b4b2e2e63056d27c1824f834c87324ef)
(br 187
(ke 4 4 0xfe29c6386295e2da4095e5bccb)
(br 154
(ke 4 6 0xb799662c62d73624af0579965bd81)
(ke 5 5 0x15eb68c3b022da1965493e2a58115e34d7f05798a11ede8d317f5d5ad5b541)))))))
(br 122
(br 180
(br 100
(br 169
(ke 4 5 0x32e4d8bb9de1751fd5f19734c21d6f)
(ke 5 7 0xaf2ba67831267afa1526799e5d8af26c106559debba2e1a60d534c932ea58d5f))
(br 190
(br 88
(ke 2 1 0xd5254cf)
(ke 5 7 0x32d5f2cce71a207f32c57cd524c54caf9a61ce32c2bcd51a65582d4890d11d43e858d5f254cf))
(br 196
(ke 4 5 0x344cb8af2d4cf6cd672fe1a66355f)
(ke 5 6 0xcf45db3306a68366b6acea98678549a631c9532c9d1520d260b8a2c55f))))
(br 160
(ke 5 7 0x6c4b95b4d9614ceb3edeada688b92949ab122cecc8568c4adaba8354ef2da34d79)
(br 196
(br 154
(ke 5 9 0x1672b65b4d116767cb69122e4cf16d34c187234d10b933c54cd36344e8678ad8c934c54c2e4e73455d)
(br 182
(ke 4 5 0x2d45494a2b433c528daa682d4c938a5f55f)
(br 186
(ke 2 2 0x54caf97d)
(br 166
(br 100
(ke 4 5 0xa90d11a6de8cf34cb18a30d52bd5d)
(ke 5 6 0x36428c18e54b7a689aa344658d30a533db3028ca50750bade9a20e719e5c8d55757d))
(ke 4 5 0xc38fe24cd317954cbb8c0b1654cafb5656d7d)))))
(br 188
(br 166
(br 105
(ke 4 5 0x172264264ad1b22a454cc9)
(ke 5 6 0x659966396d1522da3bc54b7a0c757c2acef0cb39d870deada574574ef0cb2a4af))
(ke 5 6 0x32c678d31175b469869abe3bd533245dc67cd30d32cc304af1812ad47))
(ke 5 10 0x26a294b33a23a2698d4867d4729a6993217258834c5356d05d4d4b96e44d5990991a6548548b699e264d9)))))
(br 102
(br 180
(ke 5 7 0x54c5d55f6849f3643649d2e6bb8978bba9a57867ac604fabe54cb9ada1de2be332b69b21b2ae9735dcc9)
(br 176
(ke 4 5 0x12f1532bccf36465a8eb695f)
(br 192
(ke 4 6 0xb90b194a6c83654d0fe34cb933218b33cd951d6d)
(ke 5 7 0x3bc6ad5f37a1b2d899d35665ada634364b6947192ae963))))
(br 105
(ke 4 5 0x604b157c57cc90c0a2ebe953)
(br 103
(ke 5 8 0x16a4a87d5f4528ed11a15eaf9b30d23b4a911a598979771b22bc9b05a8469263b48b17d2bccb)
(ke 4 4 0x5288754c979962da26cd9))))))))
(br 159
(br 108
(br 112
(br 192
(br 99
(br 151
(ke 4 5 0xd996658d610b35342cc9b)
(ke 5 8 0xd30a716e2a5ab2c2126b285baba2c625424db31ecb357c136498475a72beb1869963594534a336c28c9f))
(br 155
(ke 4 6 0x57563306b29b65acaf829a574af2cce7)
(br 92
(br 105
(ke 4 6 0xfa29a6258b5746924c534e708516b1f4b7)
(br 109
(ke 5 6 0x54a9a12aae8a690a52cae9662ca6bd6316d29ab98fe2ba13ea383eaca534a3)
(br 117
(ke 5 7 0xfa3eac6d396128eae859aca25e12a575474f42a54b2cc3d2ba4a8c518b1f41cec59612154d)
(ke 2 2 0x29a4987b))))
(ke 5 6 0x27a3ac4bcae98a6d9895744297e12a28e2dcb534c58c518bf33561))))
(br 204
(br 178
(ke 5 7 0x584b31b56d0a32dab093b2c65999a1b68e8c49633526455d)
(br 160
(ke 2 1 0xa598d)
(br 182
(ke 4 6 0x52cc56549d96b2e6d099551c4bd8f62d61)
(ke 5 7 0x13b32a599634bc6d99a0b94ecc1961073b16b5aba16b0b3b3661d3b57589))))
(br 198
(br 176
(br 102
(ke 3 5 0x3d8f25b96627c518db)
(br 66
(ke 4 7 0x5395d5345b8b5172c5967)
(ke 5 7 0x16616b5b55d19b2d66cd4d34c49abea5b1612f624ae96b58c4ecb5b260b34bd6f)))
(br 160
(ke 5 6 0x53459b1664ca5ac662ca923a316a69721666a8c78b718f58d6f)
(ke 5 8 0x57422d6331c931a60b9574b6966d38b6ade11e2962da4ecb1aba254b335589)))
(br 176
(ke 5 6 0xc2a762d6b1b5e9db126d8b693b39c6ad4d0d09915b547)
(br 196
(br 106
(ke 3 5 0x14b2bcb339c5b8c7)
(br 99
(ke 3 3 0x27c5bb4e4ab1664cdb)
(ke 5 8 0x2ccdb0b326e1669d8b3ac65c851a7657cb58b704a95e738cb9a65cb1616b34d6f)))
(ke 2 1 0x638d5))))))
(br 117
(br 155
(ke 5 7 0x1b66255d1b3584bd839c58cdb0b1aba5bb122963124985b96f624b33cc62459b6658cc536d8159458d41)
(br 92
(br 197
(br 151
(ke 5 8 0x12a598811364984d8a69525282a4af2f42cc5493e093584b396d081152a68b79af58cb7)
(br 163
(ke 4 7 0xe0aba5b44f97360452cb689f5845b541)
(ke 5 5 0xae9b6c489f0bb6354b6ccdb504c6a96bd9735346982554d60ce7)))
(br 176
(br 98
(ke 4 6 0x19ad68812cab69470b7335991752f46255d)
(br 179
(ke 3 3 0x13b2c66994d6cc2dd89)
(br 71
(ke 2 1 0x1af5756d)
(ke 5 8 0xb18d31b6e1b1a665b32c613639d7b222c096d19a574b714b1762dcb7b121ce28251cb734cb3))))
(br 204
(br 160
(ke 1 0 0x9d)
(br 182
(ke 4 6 0x15d36cc383eb122056514b51c102a596718f5a52f)
(ke 5 7 0x65cb74ec6249f5742f6c09694f434cc4aba2e8628fa3344f835eb18ae8fa9e8cd2dd65)))
(br 180
(ke 1 0 0xb7)
(br 160
(ke 4 5 0x594dcada59d752c614a6256f)
(br 174
(ke 4 6 0x2c6c48b7181314312b29a65b5a7)
(ke 5 6 0x14d59cbaa7ac6a9a30a66852d812f56505eb02b2859a9aa5ada1655b56f)))))))
(br 176
(br 98
(ke 5 9 0x28ecc9652056d181534165664813345d4bd05ab1251d5d0cd3325749d)
(br 182
(ke 5 7 0xc5ad231e316a393b2cacc95d0c38b32dd8b4bc7993b18b63c8f)
(ke 5 7 0xa6b160e762d8919a574478812cc6b4a684eb12c596e14739ca085349d624d3)))
(br 183
(ke 4 5 0x2f5412ca798b28b6a823062cd694bc27547)
(ke 5 8 0x62a5e624a38cb8c4b06ae92a2a4c69890d318a2dd810a361434c624b75754d0698c516e2a5691ab58d41)))))
(br 177
(br 105
(ke 5 6 0x23c5d9ea2e4b7831eb29ea1ea2e56b36c32ac58d55a43e5813d55f)
(ke 5 8 0x14a1654dd1d1650b72beb489d2dc4d8b3172a08504c5972b68a08b49412dc978d395f15f504db31cf5))
(br 122
(br 180
(br 99
(ke 5 7 0x6a95d5ac62d4d2dc6645b9260a934c7983258b24d5f15f27c26c2dc594b91526996d18b57cdb)
(br 105
(ke 5 6 0x5b96f08913a29a5b83664e96eafb165d8b916612a578b704aa9a5ac24d5f62cd5)
(ke 4 6 0x5b8a0ada1465b95f2e4db09b0b33ccd5)))
(br 192
(br 99
(ke 5 7 0x5cc798d087b5ac36c57ad66ccb75945952f05989362cae84dacaaf87992f0f357c9f)
(ke 5 7 0x136b695f36c5946d96e17613636cb74dc698b2ade17228e534d30d357d8b))
(ke 4 4 0x36d8b5b4af84e849b16664d3)))
(br 142
(br 124
(ke 5 6 0xc095f0db59434d8b1655bc34c4d8a362c52d9927569)
(br 115
(br 155
(ke 5 6 0x2cd8109b2ed5f09b5ec594a58a69652ec5999326c5798b57589)
(br 106
(br 180
(ke 5 5 0x3155d0a734c62cc19664b936c195ecc869b161664da961a6314a6826d8b2ccbb)
(ke 4 6 0x15b2bea08ccada2ccbf96b72434d8709d56d5d))
(br 92
(ke 5 7 0x1750d362c2ec69834d5d62c26c52d8b17659b12062aca57589664136598db52d9918b34c314664b32ed69)
(ke 4 5 0xa734c24c9b17552c4bad25342dc3489b574b3))))
(br 87
(ke 5 7 0x2ca3546855d1670ae98ab48932ba5c899595990a516e5acc7ade1aa5754d)
(ke 5 8 0xc7302508b957c548c50b934c18ed996f2dc2ca5acb31aa2e42e4d303594656c4dc972dc9b))))
(br 157
(br 121
(br 106
(ke 3 3 0xb315d26ca3893314af)
(br 176
(ke 5 8 0x2e42dd67097604634cd57c1fc15ccd5ec25d6d2cc6042bd8d0b713e6698a1676255d)
(ke 4 7 0x2cccd13ec48b722da75746354129a5b456d69)))
(br 124
(ke 3 2 0x274a326cdb)
(br 77
(ke 5 5 0x2c2a69722f4b925cb698b60d5d2cc15f25cb30b35a49d)
(ke 5 7 0x812bcb30af9665346255d27416d60c971b620cb902bcb09025c8a52ccc50832dcbb))))
(ke 4 5 0x25c63864b325bc9b37e31464ac216926cd5)))))))
(br 102
(br 180
(br 151
(ke 5 7 0x1662dc6645996eb08a94ec2c65ba2230e17e5d95b18760ccb93e2de3162cc2cd6d584bd)
(br 178
(ke 4 5 0x1724ed9929d5b31460cef2f67f96f)
(br 157
(ke 5 6 0x5ed870ff5cdbf2346fd673fd872e6b68b727c57456cff0b31de30abd8c55859b)
(br 166
(ke 5 7 0x1fe18e3ccd98c5ae2b99fedf832e5c8c72c26db361113fd83)
(ke 4 6 0x15b3cc574ff4747988e9fe2dc4fb0616f4758f)))))
(br 176
(br 178
(ke 5 9 0x2e6598c50c91de6d98f19269b2a166172bd8b99929d862adacc834d955d431581)
(br 157
(ke 5 6 0x8d5ecb30b35fc2ce5f8cc9666485ecb31672fc629725996d2ce32459c51cb316729c46966cdb3231573)
(br 100
(ke 4 5 0x13edf946b993e5b5992cd4729a0b36652f)
(ke 5 7 0x15728e3d8b351c8d1472da4f827d472f45ccae84fb02a685b8bd4bcb9))))
(br 184
(br 100
(ke 4 7 0x322b698733ecb96d2c613ec5aba29ad2975)
(br 174
(ke 5 8 0x32e16e6989f2da17217a7f91234e5c8c736c2d45e9fe17a5b8ccb0651ca9)
(br 204
(ke 4 4 0x709fe1e69b9373146997230e5cd6d)
(ke 5 6 0x604204831426385b85491a3164f9726057b18a0b7604d32da5d565))))
(br 174
(br 200
(ke 4 5 0x88b0651cb2b3228e594c9)
(ke 5 8 0xa6b0251c65d652e43369d8a394d604a919706996e605996845949d9922ca51da9))
(br 192
(ke 5 7 0x16d07b1b618a2f45b8dca8e5b856cb73ccd35943162cc9b15216662d6d27cb9)
(ke 4 6 0x34cb72e42dd6366466d4d0b732a6a575))))))
(br 174
(br 100
(br 78
(ke 5 6 0xcd8615614ed4d2c6276c1911624a385ccff28e4ed1d)
(br 96
(ke 4 3 0x7fada9d8b0a8e16d3fd83)
(br 84
(ke 4 5 0x66cb88b889db12a694709b1a44f91d3fd83)
(ke 5 6 0x4f8c1a3a624ff1e63129daca2c6b29fe2da7989f5c42cc6644fae258547))))
(br 112
(br 84
(ke 5 8 0x35262458cb98d39a634cb98a136cc75c42e6b88bf60c2e5470bf0b96253b)
(ke 5 7 0xb7276146534ff28e628a3b062e5971329d8c0aca1feb8b321722c6264ff624b5))
(br 105
(br 196
(ke 3 4 0x1b6685812ca0b9594bd)
(br 163
(ke 5 6 0x316739812ca5c4b9181275a902658127452cd299b2e599)
(ke 4 4 0x34e534a929a798b52e4db6656514d2ca274e7)))
(br 196
(br 99
(ke 2 1 0x54963)
(br 98
(br 178
(ke 3 2 0x1832442e4ff)
(ke 5 8 0x2e493534799835344c82dd4d1833fc9139c3060b960c93604474a12a41322e49d15217ed3a761322e4b5))
(ke 4 4 0x8926e54b064d9fe5842a4b9)))
(br 109
(br 96
(ke 5 6 0xb18a966460d69474342cc8c19729d8b68ccb06a384c9690c52e565)
(ke 5 6 0x13a2e251da92a460d692f43322e2b4952264584b49712e4c5))
(ke 4 4 0x16128ec0b3213ab485a85a9475b4b9))))))
(br 180
(br 100
(br 90
(ke 4 5 0x5bcc5a5e16e314ff0ff4ec4ed61)
(br 96
(ke 3 4 0x2ca4d9fe62cb7961)
(br 183
(ke 1 0 0x9d)
(br 176
(ke 1 0 0x12f)
(br 127
(ke 5 9 0x5b94d18a2ce4f8af222c186299d61cc589dab62ce1466288e966b98d59712b663c1bd8358ca9)
(ke 4 6 0x5344744f9b6a68c5a5e4ec9d))))))
(br 109
(br 96
(ke 4 4 0x7faca1fe9d8638629feb8961)
(br 84
(ke 5 6 0x2e239a827f98153493276628c18b898b31c2c6c59723fcbd)
(ke 5 7 0xc59122e5412761722964087398362d1d3121729d8e66294d)))
(br 96
(ke 3 4 0x3063fc314b913b584e7)
(br 94
(ke 4 7 0x166584698ff39c9d09d31c56ca9)
(ke 5 8 0x498a69264a88e99d204e7274c50a9040b0631eb08b89fe1262544f8812e4e72d42dc5485a8a9314c7)))))
(br 192
(br 84
(ke 4 5 0x51c698db4f41a636d3d5c45356d)
(br 92
(ke 5 9 0x598a3ac26d9652dc4d98218e7089e8b52e21ce3056534c2d4b28a5947276cc96a5c45eada534c5)
(ke 4 7 0xbf18eb29c22c269863ada1652da6d8d330499)))
(br 84
(ke 4 5 0x14b34c5c9b61b65eac6ba94d)
(br 96
(ke 5 9 0x5bd6316f5c56509796532459418acca76c6839cbb3153b28e0ff33262aca5c4b9199165314c58c95b561)
(ke 3 4 0xd34bcb297132459589))))))))
(br 151
(br 108
(br 84
(ke 5 6 0xba89d62cb78c5aa6b4859858d692e465d535b427458d871372bd4d)
(br 112
(ke 5 7 0x659531fc51d6d2deb09532da5bd8707f58cb311d081534af)
(br 98
(br 87
(ke 3 5 0x18b5a48112a294594bd)
(br 89
(ke 5 6 0xc0aca3046cc64ac628225cbd584c0aea0c92545d4bd5a45bd75204608609630a55d5ad1632f56d)
(ke 3 4 0x58c498a692a2f4bb)))
(br 77
(br 182
(ke 5 6 0x5d5610da204a9836659ac20c96fccbaa6cc8b28b916954cbd)
(ke 5 5 0x58c5c9530b497a4e85998b09d2f5610b0b0616962c62d612cd7b))
(ke 4 5 0xb0953081294b31720de2e4bd)))))
(br 102
(br 180
(ke 4 6 0xb32ca3cd83204cb18e306599652f465c9f)
(br 176
(br 192
(ke 4 5 0x9f1c26145c85cb3216d2e4bd)
(ke 5 7 0x5b4c93065980f2cc9c2bc8b69112ccc5b32dc82ccb6b320bb664304c3966c59755945b4bd))
(ke 5 9 0x294bc83242e49f0b33843bc8f32e13e5dada0f270af2cc8bc8c55d418b5b46393e16d3b4bd60565)))
(br 96
(br 100
(ke 4 5 0xb488f5a56d0ef5942f5b92cab4af22ca3bd61)
(br 99
(ke 3 4 0x166378b2926126b0969)
(ke 5 6 0x2ca5cb020c52e5615944e953181585792d22a65842ca35ab096662824cc55a4e7)))
(br 90
(br 100
(ke 5 9 0x5b4b79965945e89d0c52bd691110bd2fab48baacabc83bc54ad233a196b4ada11d5a5656645b561)
(br 112
(ke 2 2 0x2ca638af)
(br 101
(ke 5 5 0x26cb28a91791635a43bc9d2f439cb0926c0840ad2264c5)
(ke 5 6 0x102504bc9610812bc5858707d0b69025c8d9ad260575))))
(br 180
(ke 5 8 0x2ccbd054d631112fa4e97a658cb8be8c5ada889764e97a2cc65cb7996177274af16f2a642b3a594c9)
(ke 3 4 0x19d5b4c5a2218ac0941))))))
(br 169
(br 119
(br 79
(br 101
(ke 2 1 0xa91f49d)
(ke 5 11 0xaeb2eac9825a43057508898255c9d36c2ea6495a3845a45d4c3aca14eab8c5959284cd0c399a5a8bd))
(br 180
(ke 4 7 0x11e2eeab826c7f1125489d182abb2e6d96f)
(br 109
(br 102
(ke 5 6 0x7a8a12f25d45e447aba192664ba8665975656508f14e31561)
(ke 5 5 0x26c5298d11e6085498965cc90a92f42b25188f3055d))
(ke 5 7 0xcb2f4648bbaba5e4cd664cb16f32ca519260814a65adeba8bf96f34c87))))
(br 183
(ke 5 9 0x14117916d26aacaea19d5b4bc86685994a66ada364cbab2cc8b6832c8765d690548b521d89)
(br 191
(br 79
(br 112
(ke 3 3 0x564cd0d95e462d87)
(ke 5 9 0x5e42d455c5d4ed0f2599790a75d47f33417259855cb936c2ccc909331cc107f1822e4d95b461d89))
(br 63
(br 186
(ke 3 4 0x2b25e4cea8e6356d)
(br 174
(ke 5 6 0x35a675ad1c35e56d0c139cc48ac8674a16246f59d182ac98a18a3843859d5e597)
(ke 4 7 0xd334ecc8c69c26245659736419d0c565d59664cd)))
(br 203
(ke 4 6 0x31a33a6f5593142b2629a616a16a69af231d5d)
(br 182
(ke 5 6 0xc58ed18a1b2bc96aba99234cd3aea34cd918ece8598c517231cc1)
(ke 4 6 0x5a98a19918a73aba4e96360c14ed68c594739cd3)))))
(br 154
(ke 4 6 0x179183182bb8cb8cb325770c3aee3057957457559)
(ke 5 7 0x59979334ae8305790c95a4a92ea2ca5745e58d16565d870d913a5d589)))))
(br 115
(br 207
(br 71
(br 105
(ke 4 6 0x14e1824a85649334eae8ac9826d97226a5a8b3)
(ke 5 7 0xd909338436c9a98214eae8af0af2d46096924cc50db3063056d2b261d6d29c29d5d15d60c60d69314b3))
(br 96
(ke 5 9 0x1729a84eaf25a4b0959234b315e1b6172498fe15e628d3)
(br 87
(ke 5 8 0x2d4c50b51b24085a972629261b25e86c85c93724c1266298760cb30951b31264e82e55d51cd3)
(ke 5 6 0x1a64989f166598b90b91fd8716134cd918a62ad2538b9364658bd1fc9d))))
(br 79
(ke 4 4 0x1663844eafe2357f136384b9)
(br 191
(br 87
(ke 5 7 0x5cada51d7b30612612aa396a628ae85c9b2708498a397a17a62c9d34c2ccc1)
(br 63
(ke 5 11 0xd92746c8e67994e25c4998a2e4179364b904d97a2e49d34c16d68c932ec34cc1)
(br 89
(ke 5 7 0x3656916a51cc49592758318318325cc39b2628b496d2f6608d3)
(ke 5 8 0xbd274d305c9a66c8698bd2d4c39e626cc184a92e1b64984e825cd913a5c8b534cc507314734cc1))))
(br 96
(ke 3 2 0x1265842ccb9)
(br 108
(ke 4 4 0x408bd0c517a4e95d2545748107b2f4b9)
(ke 5 8 0x2d45c8c583593a5a4bd0c58672e4b496115d5657b2745a424c8104692a204b92d4c5))))))
(br 121
(br 183
(br 102
(ke 4 7 0x2cd592ca3f8ac98e18a2a48716d23c594d3)
(br 108
(ke 5 8 0x2bc13a4784ea3a5b48129c1026495e1652bcbd3140fe2bcbd34c51ca9)
(ke 5 6 0x54ad22d2628648bd16917a5a9a617234cc4ada5dcac96532575)))
(br 191
(br 105
(ke 5 8 0xa0a8e5c8b514e31417a8e98e0c55842b4c71fc62c504b928e31caf)
(br 98
(ke 5 6 0x6c94e61c5ccd96258158431259a6e3f8bb98e1b22d4af)
(ke 5 8 0x1755b4539b64f9723346484f85c9b23346493a0de30265c9f31ca90c1952324af)))
(br 207
(br 71
(br 108
(ke 5 8 0x14129a664c3966126538af3142a44fb2e15eb68b0849b1669cd3)
(ke 5 7 0xac8c915269977444ac99aae8548b519a37e69ad219a19a69b0215d1a72a45a9262bcc5))
(br 87
(ke 4 5 0xaea8e32c5dc6296a2a55d3246fc4f8a0a8e5dcd9)
(ke 5 7 0x302b39692a419a548d9664152a698b2facbaba4d45f4c5ada58587)))
(br 79
(ke 4 6 0xd90c4abacb9652b230ec1af64d5af)
(br 223
(ke 5 7 0x2e4b93146485caca0a9325770b916ac08594b6ac228e302a69410c517ab2b166c8b381fd7732569)
(ke 4 5 0x2ee5954762c6385754758460d87))))))
(br 109
(br 119
(br 78
(ke 5 10 0xc598166c224c1ab227cb99635f4c4860937564b48648c16643049f16962d771612b26045657718127d47)
(ke 5 6 0x14d3248f1651471732ed3708d5dc4f976479821655844dd471635dccd))
(br 191
(br 193
(ke 4 5 0x12e628bd1723043644e8b6aea3049f)
(br 79
(ke 5 9 0x2e58b30269ca9182d189d0709572e4a30409b21b2304a39932e44e9660e16bd73)
(br 55
(ke 4 5 0x1972fa62465d810c4aba6054d0a32c62cd77)
(ke 5 7 0x1891a6136648c118ab99bf15951cb32e658da70e1504b915b10e0b35b5471a76fd611a72c634cc7))))
(br 207
(br 79
(br 78
(ke 4 6 0x5a4a9111574575814d4b90d9624574b3)
(ke 5 7 0xa6972c39732b251c302a6b0eb699a093146172c1b0e548ac8b99574d44d4b6afa0fe24cc7157584c1))
(br 193
(ke 5 7 0x444b189d11133458cc3961364b48bb888b72674c118923a5dd81)
(br 187
(ke 4 5 0x59cb699764c5e4a30bcb0e56d63)
(ke 5 8 0x6cce9b1669cd32c61a63364e8c14d4ac82e4445a75745a4a91b31a7474c15f461d41))))
(ke 5 6 0x172c08aeb162aeac9823849a941147574b92d260ca9))))
(br 79
(br 92
(br 89
(ke 4 6 0x1366c8c119631666ada4d4364e1)
(ke 5 6 0x24c3057310666af218250ace2844eaceb9af2285992ea65828cd912a304af))
(ke 4 5 0x1b2598609de19a708c086cb162cc9d09d16a3057d))
(br 87
(ke 5 7 0xc18ae8499b2b08364bd1b2575773242d493274574548c5182365370a08c924c07f1ecd92f4b9)
(br 119
(ke 4 4 0x5293a668f6584b799616f274d3)
(ke 5 6 0x87059b0660ca7166b782e5e32de698de1a60e124d930935cc13a6987b5bc7f)))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube2_ : ClosedState 279 (0x4000002c000500200000000000000000000000000000, 0x52003a00000000000000000000000000000000) :=
(br 115
(br 108
(br 155
(br 96
(br 73
(ke 4 5 0x2ccb32755923a4d45e553)
(ke 5 8 0x2ca2dc9d85faee4aafe618b72e6ac88e95917f2dc2fc9f8b72febb9660cf65d5305f93a2cd35))
(br 159
(ke 4 4 0x5b8f35fc5b8d9aee5cd65)
(br 123
(ke 4 4 0x5ccbf87999e2ca5cc930bf1595fcb3)
(ke 5 10 0xb31772e65f8b71775fc3024cd772ae11e4ccad91e6189b08f2cc2cc9367ca785e43cc49b5665d595fc9d))))
(br 176
(br 163
(ke 5 8 0x182c598118b5e4c38c39af2a6bb86b4b30f724db31e634d8b0c13157f0bf16e3225e57f17f66583)
(br 154
(ke 5 6 0x1f6a9b1612e628bb9532cc2144aaf23425dcc493a09d5dd81)
(ke 5 7 0xd98bf5ccbda7617b685890b72a633ed0b061a11a16bd3b5dc54d11)))
(br 134
(br 159
(ke 5 7 0x2d97626c18cb760c6984e9261652045dc5dc99444a38c192615b2145dc9d2dcb3)
(br 105
(ke 4 7 0x88959296ac95324cb913e2b6598b7)
(br 123
(ke 5 6 0xa191ebf9435fca394f2dc50ccf0830bc8e6a385b9665ccbf)
(br 78
(ke 5 8 0x20d472fd8314750c51d531262fe4c85f96ea394b17f50c5fca193b23cb3023d4b5645645ba7654cc3)
(ke 4 6 0x1433429d8bfb3253d8318717f50c5e4ccb06a3953)))))
(br 169
(br 96
(ke 4 4 0x932f22424784f97927cbf2744fada47b3e50cb3)
(br 105
(ke 4 5 0x25cbc89f2f467cb319ebc9264a84b97a2ccb9)
(ke 5 8 0x69c8796633cd785997e17e43d7910f0b321e6194f13e30623cab97e4e823cf30b350d87)))
(br 92
(br 211
(br 154
(ke 4 5 0x34c5d2cc2cc62c9f274bc8698c4b0e5e4bd)
(br 178
(ke 5 6 0x205a12f2228bc93ec3b06d788f18b5fcb304fb66c0979166d09592f453d21)
(br 172
(ke 5 8 0x16a214f712a17a5e4d308f21e6bcbf9663044d8c511e2fc950d317e3b8bf96627c9d)
(ke 3 4 0x9fb425f8d093e2dd3b))))
(br 197
(br 178
(ke 4 5 0x52d436bc3dd7f0d353cc38c1)
(ke 5 6 0x66cd32eec494f4d4c1afe4d99e53cd325c204b70c11814fcb30b727d47))
(br 78
(ke 4 6 0x2dcc39832e63123cd771431772224a84aab2ab97f)
(ke 5 7 0x1745e47d07d2dc42a7e43cbf96626620c9f1a51732cc6bc3e85a5ccb318a50c5d0c55fc4eca39115e495))))
(ke 5 8 0x8114729e2f49b0bd34c4f816e24d3f47437a4757960d7f1814fd471474d4b3))))))
(br 98
(br 96
(br 89
(br 191
(ke 5 7 0x9f85fa8e4a88711a28e498de0a398e4dc6f56450cac8299432649b9fe26e52c8f)
(br 159
(ke 4 4 0xb2b66bb84eb0651c69c93)
(br 127
(ke 4 7 0x3b92621c4c97731661d5323c4ec47b4e2dc26543)
(ke 5 9 0x26e2dc479831a754c4cd5313556c9d9831775648f0a5ab251c9904995b1a74cc8f1bd9f))))
(br 74
(br 76
(ke 5 8 0x6a41652dd990876a51d2fa52cbb91e09a63831cb53fc2ed535642dcb9)
(br 92
(ke 4 5 0x176144d31bc450ce4793a498498478a2234b7)
(ke 5 9 0x13a2dc684b8ad25e41ed4f19e5fd7913a4dcb517f2ec931331260b24e96e2ca2d48704923559)))
(br 99
(br 78
(ke 5 11 0x2dc770fe1444188f0d6498144931bc24c7b10e0f60de164a383792610ea98ee20c99)
(ke 5 9 0x474a11812b22e65dd594cc69883134a993216e28428424cb71349113708a464930ea4e4bc9532846d))
(br 69
(ke 5 8 0x132ab97e17ea78cb2742e65f9531269b817e3793247860d3f07317d31699a9e23cb7)
(ke 4 5 0x2344c8b90bb24c2fca1161055274b7)))))
(br 72
(br 76
(br 208
(br 172
(ke 3 4 0x18e5f9371372867f94f)
(ke 5 10 0x30e6a4d3a7662c9bb022cacc8699815f46658319b3065ecba97d4e44e4595995dc61cc082758166547))
(br 204
(ke 3 3 0x10d5644e96576581)
(br 156
(ke 3 3 0x5f4beb52b2959)
(br 172
(ke 5 6 0x5fd9d2fa26ebb8c08c0ae6ecb3ebeafea39376bc2867fb2e32ea7aea2fe53cd3)
(ke 5 7 0x16117d54c594b09534644ecc08d35fcc39811617654718b595a9)))))
(br 121
(br 89
(ke 3 3 0x2966acbf84f)
(br 92
(ke 5 5 0x9a93a18ed08cf26ca39365b97a13a29e5fc955642dc81)
(ke 5 7 0x13a46433c5d54f53c478812d45b97f5641365e8b71592d539)))
(br 61
(br 159
(ke 3 4 0xbb9690b95949d947)
(br 186
(ke 5 8 0x1472ca4e4408d65e8fe136349335dccd9a1674c18d48b96cd590a7ab25dd19)
(ke 5 7 0xb90952dc5ccab9471a153c8b04a92a51c512e46f33260d7f23cd5ae65ecff5645648ca9e1a49d)))
(br 91
(br 140
(ke 4 4 0x17f564bb8a1b0626e22d65)
(ke 5 6 0x27627e4ed6929e4e97f2ea1fe4e599564274771cc13a3b9263e89d0ce1269f96630651c24d5b26cb9))
(br 64
(ke 4 7 0x13b56c999832cc2cc9b0b361c564b5)
(ke 5 8 0x831a623213a8cab25081441449d254b90d5ab22846909aab660cb330c272ad8b506923250830c6927487))))))
(br 90
(br 76
(br 156
(ke 2 2 0x2a6d4959)
(br 176
(ke 4 4 0x1791876a4c1a76276bb8c397951d81)
(br 192
(ke 5 8 0x9faca5dda907fb529d89daf22fa5e54708b2ea34c34c955641649d)
(ke 5 6 0x1472e45951d3b2cb8f733a2f2cebb2e48bf9a65d559))))
(br 92
(br 78
(ke 5 6 0x930ba2e25648d0b311a2e2a98a20512555924c8f02892a31c7b)
(br 71
(ke 5 7 0xe8850ab20fab889aaa6b4ae24984aab22b6599a61022ccf708114b24d87)
(ke 5 6 0x1f5652044d8a10b31711f4409e61361e65991a0ea2045084989b4fc7b)))
(ke 5 9 0x12a13a063a7e5d5654e45945d4b4b3aac90210222c23d9d124be93a5d41b44eb024e4102ac89d5e4a1)))
(br 54
(br 80
(br 156
(ke 4 5 0x11e11e31d7733d971995fc7f56456469)
(ke 5 9 0x1812fe6048f0fe37ac09a130d4f0c32fc694c0a4211e2fd9956456519))
(ke 5 8 0x658bb121274599995642751908f06597a4d8bb4e481))
(br 78
(br 92
(br 172
(br 167
(ke 4 6 0x69cba97d6f45eda11535a42dd83)
(br 127
(ke 4 4 0x16e32ccba6ed3859afe33265d43)
(ke 5 8 0x31c55d7930626e2554b6accba6e51dbd2d235665c65d4b28660c8f5fc24c1acc317f67c7f)))
(br 154
(ke 5 7 0x23d812f2288ff29e0a24ab02302cc97968455c342e4a9e66571)
(ke 5 7 0xb4b3e47847afa2faa78659fe0fe3fc3fd8105bb329f863a9ea3855c9fb422dc286d09fe5a53b)))
(br 76
(br 204
(ke 3 4 0x23a2059d342ac981)
(br 188
(ke 4 8 0x26e8697567cbf8d0ba26a4348d09596044ed1d)
(ke 5 6 0x51da93425ccff17d2fca78ceafeac86a51d1a14ec51d7d17f56581)))
(br 80
(ke 5 7 0x23a28ec086757f29e2ca9e2498653c690491811a48f6f453da11332fd59)
(br 140
(ke 4 6 0x3fc9fafe4fcac96e2fca7953)
(ke 5 7 0x6f4a78249fe2fc37abfb3a2f23499913f17d4ec2fcbf94f0ff65d590cb54d69)))))
(br 48
(ke 5 7 0x458d35649b2043d8c39321764a88f2e40fa408c39332e4b7045ab261ca1)
(br 92
(ke 5 7 0x9b175684b88fa102c392e11ec59872fe6985fc972dc9513212e564a1)
(ke 4 5 0xac92e0b25b82cc34d7f56499197674bfab25c4a1))))))))
(br 112
(br 80
(ke 5 6 0x9baa6a9a6e42a7e2e454d872d45f433c4796a4589c89ca7e63a6ecca1a23c2fd3f18e61c91)
(br 90
(br 92
(ke 5 6 0x2fc678c32fc638bb2644789934c23cc724c11e6993f2cc2649f)
(ke 5 8 0x479664e42998727e27e339432cc1a63dcb323c17e34d8125499))
(ke 0 0 0x0)))
(br 96
(br 99
(br 76
(br 89
(ke 4 6 0xa59332b627eb297717f1262dd470cb19f23d53)
(ke 5 6 0x20c2d4a791e11e658a997e2547f2da1b45e8ac893474a1))
(br 172
(br 94
(ke 3 4 0x2dcbf94220c284cb)
(br 78
(br 89
(ke 2 2 0x23cbf8b7)
(ke 5 7 0x4785f9374642c8cb8a7a665e44dd7f2ee54c8f144b905fca791e498a78bf94f23cc317f21ca1))
(br 90
(ke 5 5 0x8e9261b4508b31b44917217211e5988e9332842cc4993324439)
(ke 5 12 0x5cc27d332845c8930999f6bb97f0c352c1b57327a51c9985ba9e54ca11724a8bd97f17f254b3))))
(br 156
(ke 4 5 0x23c5985c86d2cc91594684a108f17228553)
(br 140
(ke 3 5 0x24d5316e444be977)
(br 180
(ke 4 6 0x1c554d8b685651725f44cc88aee17f4fd71)
(br 184
(br 74
(ke 4 4 0x2cc6b24c62d3d11e55c9d20c53d33)
(ke 5 7 0x2841bc1fc9f16e3b87f0de55c5516e3592613716a3588f1ec9d01849d24c85))
(ke 5 7 0x32c4f8b76854f6048f1665e5352a631666467d794449d)))))))
(br 105
(br 92
(ke 5 7 0x16e08f1dc9902348f2549308d27e59816e4a9261532fe564b88decf92a4783788f2cc9d)
(br 176
(ke 4 4 0x2fe62d7f1964e856cb323c60579)
(br 169
(ke 4 6 0x1ea9995b27c8f08f33c11ecf96628632d4f)
(ke 5 8 0xb351c9a822cbcb3e5fc9a93e4782a91913a4a823d7f2cd7d))))
(br 101
(br 127
(ke 5 7 0x5ec2cd734ecb35d49d13524c2cc9909d36e2657954c5e45c867cb354c0ee59932a38c89973465cd43)
(br 169
(ke 5 6 0xa111647b3e116678ba99f08d13a4993e11e30e4f84e942a7813e9994767cb3)
(ke 5 6 0x346a194327c8f14233e5984eaf24f94317708d27cb32e426abc94709f2cd61)))
(br 92
(ke 4 6 0x31650827c8354c4194708327d8b23427d43)
(ke 5 6 0x9f0a1ab24aaf22fc9f22ca123c2f2ac92aa9961296acaa6ab88f24c565730619535657728537)))))
(br 94
(br 101
(br 78
(br 89
(ke 4 6 0x28ea19532f62a6bb9733fc52d0f)
(br 92
(ke 4 4 0x143164a39535e4ff07b0fe54ca1)
(ke 5 5 0x1590ff624624b4afa21ea39433fca99fe2fc815e41a431ca78d21fd7d564a1)))
(br 90
(ke 3 3 0x18e5f8cf54c264ff)
(ke 5 7 0x4c98e1fe42845885166a98b92a6bc83693215330e5ca860ff5ccb34841874857d08b54ca1)))
(br 105
(br 92
(br 78
(ke 4 6 0xbf84db1653d851364fc6b17f2cc26d43)
(ke 5 7 0xd297904b90a2646109908319e62ccf29e3592e16562c9b244244b3))
(ke 5 6 0x2744288926c5649b54c6389d26451c5fd7d13f0bca8ebfac254cb3))
(br 99
(ke 5 8 0x13922c272459220fe249162dca104d85b942ac93a0b996e4e97212222c4e93219d3cd3f)
(ke 5 7 0x13717922d594dca10810fa408a122c9b3cc1e648972179316316a197215926d3708b54c85))))
(br 103
(ke 5 9 0x4a9121754e4810488a390650c50d751832ea4784b89b2544092218924cb509127c122b293523d8b174b9)
(br 90
(br 99
(ke 4 7 0x6f13e4e8a797f34cb92722d216e9ca7e0b94fc81)
(ke 5 5 0x5f44091e102a784c97d23d536249924426489274174174992e4d3))
(br 78
(ke 5 7 0x24c8f2f6312a98c5ae249a9e1851acbc93e21e2a6a784c91e658bf8a991e26451cb31852dcd3)
(ke 5 7 0x2649510a11e2cc91069973594bba7e1a6478ba638cb)))))))))
(br 157
(br 105
(br 183
(br 159
(ke 5 7 0x6448516ed08d0b3669d8d05b8de1a76949f3c6c48d38b713eb0812a66c8f2dc62859cb727cf3)
(br 71
(br 79
(br 211
(ke 4 6 0x255cb38637acd8e99c356c2f2cd98210e66d87)
(br 203
(ke 5 7 0x3843cc694b5564deb365f4cca220de564c1085324305a1)
(br 205
(ke 5 7 0xf32f2f1a225f45b8668f36842f2608b69793646f4b54d4214c9)
(ke 5 7 0x312c8952c48a9625bd0d2b12acb866b42d44d4c15f468587))))
(br 100
(ke 3 4 0x624cd84a9865b987)
(br 91
(ke 5 7 0x66cad8952d4c28c1264304a1b420e92546095b30e8e87a84ab4a2a5c3)
(ke 5 9 0x3e85491a3963decd94310e564cd1a45c93a364254b5182f19a730c12a628b916a2a4f3))))
(br 38
(ke 5 9 0x26427c7306197e2ca32d87182264953226849d2c2648f327c6945f8d292a5bb861395f42fa4fa2268597)
(br 49
(ke 5 9 0xa31723a65b84c9962fc7998727c4b827c8eb4a5b8ef70c274274274c29964f8609de2e597)
(ke 4 7 0x4fa1a634798624a7564be9893424f8ef2741bcb9)))))
(br 119
(ke 5 7 0x4786491e18ac6aa60c15e431abeaae4eb2e2fab9961)
(br 159
(ke 4 5 0x5bace868f32e58705ba1ab98b6b4e2ce5cd61)
(br 95
(ke 5 9 0x2dd730e93864eafa26a5bafa4785cb4e11e13e65aa62e633ed79a75855b027c5bb02b394e17258547)
(br 207
(br 79
(br 71
(ke 4 7 0xd0ab632ebe8e59bd65cc2afaa98d0ace1ee56d61)
(ke 5 8 0x434624564be8cb4350d1d232460879ae6a9b2e196b08f298d2c21c228e608e95f581))
(ke 4 6 0xc55f5531ee55c5f46186190eb395b))
(ke 0 0 0x0))))))
(br 101
(br 195
(br 127
(br 196
(ke 4 5 0x1b75e5c31536cc3a45c9e61e6649a3)
(br 211
(ke 2 2 0x5cc5988f)
(ke 5 7 0x5c99954dad314cd864b42bc8df847b36b48d0b02169346cd8665ad192a987348d68454cb98f35959d)))
(br 183
(ke 5 6 0x18ae29cd27d530d0b86635431651a72cad0ae60fe33672c629c323cf3)
(br 71
(ke 4 6 0xa99431664f8f315324d9f)
(br 215
(ke 1 0 0xb7)
(ke 5 11 0x18c9f54c0a356c54cbe85c9532fac4b2e2a6d69773125a55317369cd085dd11434be97621a5f58127d9f)))))
(br 123
(br 95
(ke 2 2 0xa12dd73)
(br 127
(ke 5 8 0xa90a328d9766cac91a595730a920c106cd82f4608a95cc8d0832d499)
(ke 4 4 0x2eeb9b2e798d250c8f5bc24cef)))
(br 96
(br 65
(ke 5 5 0x186584e1b3e4f8a1b32585735bc3bc8f04d56f5ccbf)
(br 185
(ke 5 10 0xcbaeecb9992f268c1992353527c6646b5a1584b29fe13e2a6cb9de1593420c565d994d56f0bb09f28cbf)
(ke 4 4 0x5bcbb932a98d18a996f18c9f)))
(br 204
(br 78
(br 173
(ke 5 8 0x8d5cd8167dc31735a45cd7d08f386cd93e2dc3864f92e09954c285731865f4bf)
(br 183
(ke 4 4 0xf3106cb9863fc69c9f5cc54cbb)
(ke 5 8 0x37e7face33e4b99b19f604d0b3ecb93e32e604ff19d2ed730b98fe5f87799d1812fd77)))
(br 69
(br 185
(ke 4 6 0x54c648ef65ccb95b27c314a716eb78bf)
(ke 5 7 0xa118a4189717e11e5084797212ecb99a1975bc2fc6059b56ca9))
(ke 5 7 0x9f0812fcb99121022257709f2e4cd0b911e10a5f8ef2843bcc5)))
(br 78
(br 203
(ke 5 7 0x2eeb99736856f1064f84f91e1862fab98b9aa67783a42d5591913259b1912f2a98d999b624ff)
(br 93
(ke 4 6 0x19a24cef13e2e67f97a2dc5f4b996f19154cc9)
(ke 5 6 0xc097e2a5813fca997d15b10633e4b8bf23c27c5a4e19862dc10666dc318d6f)))
(ke 5 7 0xbeade312ad91e2fa644c4b5a5cc17ab78ef064ade4f820d9b3fd9707f95243581))))))
(br 112
(br 159
(br 89
(ke 4 8 0x3fd89332312c39672de5dc27c3fcb75cc5dd61)
(ke 5 6 0x628931a72fc17e3996ec18498c95cc5bc2e577071192b985dd73584a3))
(br 123
(br 102
(ke 4 5 0x4f91e4189f1265097629c24cb7)
(br 93
(ke 4 4 0x4796a2a468d3728c204c5)
(ke 5 7 0xb709f2de11e5b9b2254c50a326426e6c96a2e427c28c5c96a14654b022ee146214146bc96a2a58323cbf)))
(br 69
(br 195
(ke 5 7 0x6b5990648b733414247952bc847b06634a99a32fd890b713e3fd81)
(br 222
(ke 5 8 0x5f9522f26689f1ac2b8a72d48f08f16a62823cc365c2a581)
(br 204
(ke 5 8 0xb91523241b4c535a6857930a60cd6973334cb8314bf1852a581)
(ke 5 8 0x2dccd18a0d78de479861ad16f23d833461bdaf5848f1a76045c9861fea997e30223ca7))))
(br 51
(br 127
(ke 3 2 0x66af2664c5)
(br 79
(ke 4 4 0x10d2a6334fb69d733345cb0ecc8c18dfb0e2ecbf)
(ke 5 7 0x5385dc6f1de1de6191e34e17251b0e30eb98de2ee618c39832dcbf)))
(ke 5 8 0x1528e85499a19a62af2152d49a118305f91e2dda7286cc82fca90ff2d589)))))
(br 108
(br 159
(br 176
(ke 3 3 0x5bcb384fae61675cd77)
(br 183
(ke 4 6 0x14727d673226485196ec197305991e27cf3)
(ke 5 7 0x34e444f334e61da127c5e8509a73125b8478932e62e6518c39732cd0d)))
(br 183
(br 123
(ke 4 5 0x18ac18a71463cc9f23c6b46b5832dc27d97)
(br 96
(ke 5 7 0xde5eb322ec29d97099286c383191e4f818c9f2fc4c91e4e93e14e5e8b323a314b7)
(br 91
(ke 3 5 0x66cadb8661cd5999)
(ke 5 8 0x3322cc1e6bb86f059922d58d24a986478cb93e1e6c394e18612a1526491e1353324798727cbf))))
(br 95
(br 96
(ke 4 4 0x23a5b89916e869531815849f)
(br 123
(ke 4 6 0x5dc434b71ccd388f60c2dd73)
(br 78
(ke 5 8 0x61831946378ad9831324789f11d11e5b8618619376f427d870c32dcbb91e13e519a70c355c5b89966581)
(ke 4 8 0x4a961172d091d27c4c84f9863322ccb7))))
(br 207
(br 79
(ke 5 8 0x5766441999444c130c604b30b361c332bb8c12ed0d17354c16623c9d1823dd61)
(ke 4 9 0x2cd7760c6f2549d095304c330e24c7b8c9))
(ke 0 0 0x0)))))
(br 102
(br 91
(br 159
(ke 3 4 0x5c8a7166498bf)
(br 127
(ke 5 8 0x5c9871831652cdb729c2d8970bb5cc23d8717e2e659b422d22e4c5)
(br 71
(ke 5 11 0x3425e4c68d7b0a5e4c88c53ccd7b362deab95b0674f35bd7716f60c1e6b7b0e15b30cbf)
(ke 5 7 0xb96b46b4bf176146b98c309d5bc7f17217e59b5e35a2ec9f))))
(br 121
(ke 4 5 0xc3a7e35ac39654fcff2cc61c8f)
(br 97
(ke 5 8 0x8f27c1825385497e8886093756427c22c8f3241428eaf26485f9115a4325a118526eac87788f24c9d)
(br 73
(ke 4 7 0x4f94231426e509de2cc47b4e1873fca3)
(br 94
(ke 5 7 0x2e64184faa62dea182fcff13e51a225645655326e3fca70bf14eb085dca32c250cb3)
(br 89
(ke 4 4 0x4391e5ccc9342c38305b128c9f)
(br 83
(ke 3 3 0x20cb998261d43)
(br 95
(ke 4 6 0x1570478c960c83177204908c902b2749f179234a3)
(ke 5 7 0x14254c7b07b23cef15327c0b961c9f09f23c324ef50c3fca3)))))))))
(br 159
(br 176
(ke 2 1 0xbb989)
(ke 5 9 0x1870c19fe16d342c1adeb4859cb316d27c8ebcac185c96d68c79b12306b9823ac1ade16679b221695bd77))
(br 96
(br 142
(ke 5 5 0x23cb32a65f49f09d08513a4797e09f2cc11e4289d2fd61)
(br 95
(ke 4 5 0x27c4a89d0b320c2544e91e10a27499)
(br 127
(ke 3 3 0xa311e2dc27cb3)
(ke 5 8 0x11e5844e8bb84e8de0de4f8632554327c274a10ac93a478b530cef1661772c21864c8b35bcb7))))
(br 69
(br 203
(ke 3 2 0x16a2a42849d)
(br 195
(ke 3 3 0x1fe4f8c50b74748f)
(ke 5 8 0x778bf0cf9bd60c50ca98deb06b785e59b306ad91e2a655cb393a17d2755b09d60c4748523d99)))
(br 78
(br 93
(br 91
(ke 4 6 0x730c628cc184a986b78ff)
(br 195
(ke 3 3 0x17e498a327c68543)
(br 204
(ke 5 7 0x585a10c554c3e91e27c4b9860deaf24ab4242a3a1a756c54cc1ade2dea19676245cc33a3e9de2fd77)
(br 95
(ke 3 2 0x1574748f27ca3)
(br 79
(ke 3 3 0xd3ae64a88f)
(br 71
(ke 5 8 0x60cb783d8348de3b9fe584618932d221c9503db0630d7706f1263fca9)
(ke 5 11 0x3421f47b69cbb8bb8bcaa65dc4dd890695f5bd69c6f0933064b8bea8677887)))))))
(br 71
(ke 5 8 0x30c2d462ade5b861a3a4a85b93e2a45bca315303492a61862946152418b7983474bf)
(ke 5 7 0x1614747f96e3bc2dc9f0509863424f91d6653d37e68d1d284632c25197e03db4e27cab9de28d97)))
(ke 4 4 0xff0a92fca316a16a5b88e8bf214bb))))))))))
(br 163
(br 159
(br 176
(ke 5 8 0x38511234c08b797f17f694b318b645110b361c5fc2cdb30d361d8127c0cca22598d96cd77)
(br 184
(br 121
(ke 3 3 0x2fe5dcc916ec3983)
(ke 5 7 0x3162ca1924fb668d95b236d9afe17a5399127d8b34c2e44fb5a61cc9332c182ca69afe63977))
(br 192
(br 108
(ke 3 2 0x34e5993a27d8b)
(ke 5 7 0x27cd49720d32e5990549a660ce129c8d8e10ff3146289d1666998e13a2ccb926431c4e85dcc72cce9))
(br 208
(ke 3 4 0xccaea5bcc5977)
(ke 5 8 0x5fcb92b635abf975664b78bf8c70d3366ccb162febb8cd8cd8a707b2fc3365fd772dc2e5ad66583)))))
(br 49
(br 192
(br 108
(ke 4 4 0x3064f8cf09d5fd990de93e33d8b)
(br 112
(ke 4 4 0x3fca917e08d5e4b917d17f3fcb5)
(br 105
(ke 5 6 0x2e59b33c2cc9f62d8b17261c275975f46cd7f27c5c8cf46c26561)
(ke 4 5 0x35e59b662965c9773cc3fc5e51b60ccf))))
(br 225
(br 105
(ke 5 9 0x23609d2fc9d5e56f0d962cc38ceafe518bfa364f8f30bfa3a5bc5842fe5993ec585fb36594b7)
(br 103
(ke 5 8 0x851e68d8a362ccd96f0cea36c184d9533060de2841bc9b28c28cbf14320cc1)
(br 95
(br 176
(ke 2 2 0x5fcc1987)
(ke 5 6 0x2dd8730630e668ce21a5b9b2324c105c9b2cc8ce1114cc4c982bf8d5866a2216f2fe6649f3649d))
(br 91
(ke 5 9 0xb31e658461c9b3342e427d1b111274c908e9651bd0d1725857f19b1826ad6f09f61cd9)
(br 127
(ke 4 4 0xf33343ccbd0c161c60aca444c9)
(ke 5 9 0x172c3afe30e334bf93a37a3659119c6f2c252d7f30e1925fc773043351b))))))
(br 236
(br 103
(br 203
(ke 5 8 0x518a110660820daf2f43cd6512e16520d75196d7972172a58d3)
(br 193
(ke 3 6 0x1166ac5b8976bc5f94b)
(ke 5 9 0x549e6cc8ceaa65f420c609422a41acb70931065c81725e9064bb5e1532ca5c91b34c3046bcb952d8b)))
(br 108
(ke 3 4 0xbb96ec3983183584bf)
(br 100
(br 95
(ke 4 6 0x54c65aa633ac1aee5f4bd86758319d54d87)
(ke 5 10 0x668c119625c2cc9f0f30f316665b0e30e519fe1a6a78c396e0a9b2e11d2f58732cef))
(br 101
(br 189
(ke 1 0 0xbf)
(br 203
(ke 4 5 0xa993a779792f4519fe2e427ca9)
(ke 5 6 0x1af17e5f4665112e427cb923a46982485a12e2166b097a3a61fe7994333587)))
(ke 5 7 0xa78a18595873cc4f96630e60cbf15727cc118b3342f2c597a2e40a32f4ef65cd3)))))
(br 247
(br 214
(br 108
(ke 3 4 0xb92a6bb97f30664561)
(br 100
(ke 5 7 0x7d8d3304773fc3fc7f2cc2dc971de10626ccf08b222594bf)
(ke 5 7 0xe933c5a8bc8cf2f43d45e97216661cb2af265cb90b2972d48594b9664cd)))
(ke 3 3 0x52c9b09d3bc54cff))
(br 214
(br 204
(br 102
(ke 5 6 0x2fc850852cc4099217e2cc891ab0672343e93e888df971594b9)
(ke 5 6 0x8e9963e8c112a6c86c9d208d32c2356507d364b90b308e826d6d0b485304c9))
(br 188
(br 178
(ke 5 8 0x324ff10262c8d99a0fa5a8990ff1875fc305af2e45fcd9)
(br 136
(ke 5 6 0xb79a61a6d794b2d4d282e4b56bc2e4c15d43fc5f96f18b2e587)
(ke 5 5 0x19a304ff5bc812f46fcd90c946d9b62cb9336baaa637a2e57d09f46cf5)))
(ke 5 9 0xa996d1ea17a5c8cd5c4316d28c95846942e5a1365c9121061d711fe609923166c9616a45c4e9)))
(br 103
(ke 5 8 0x19b3044084d8c14342a4ba8c13fc5f479acad794b33654cb90d7af28d8d3)
(ke 5 9 0x518be97930e5c49d54ccc996165366c39fe30ea994f15334c28d8b17f6649d21a36650cff1532e49f)))))))
(br 38
(br 225
(br 105
(br 121
(ke 2 1 0x638b7)
(br 205
(ke 4 4 0x1949f53c6396e46c31d7f)
(ke 5 7 0xad93e4b9813665f96ec398b16517e3964fade11b13ae583791d0b3584b704d93e594c75fc46ccf)))
(br 96
(br 103
(ke 4 6 0x1431bd113fcc099b28c1bca997e0d960c83)
(br 99
(ke 4 5 0x16654c888f5324a98f62fe2ccb7)
(ke 5 8 0x4e9531ccb08604b3274d91111666693e13619219ab29667f84749d16f30662d332c22c2c084d93366cb7)))
(br 141
(ke 5 7 0x1592f25f8b3324564b52e2d48b8b42584bd1991835642d4bfaf2ce84eb0209f2ccf5)
(br 78
(ke 5 6 0x11d364474c9085364b70b7324bf07b1921664c8b731c2ccb717e6c88899231c9f)
(ke 5 8 0xbf1922dc28c5b99a19a21a6c8cd27c3d97e0d9434b70c533c67)))))
(br 203
(br 90
(br 99
(ke 5 8 0x5fd770c9565ab236a98659e62ee4cc83074aa65e4d30d31335d49f)
(ke 5 6 0xbb91b13a2f2c388332c32cc93fc15321c9d34c34c9f))
(br 94
(br 105
(ke 4 3 0x5e55313ebc93a2f227cc7)
(br 81
(ke 3 3 0xc3aa61827f91b)
(ke 5 8 0x22c8d83d8f313e4e9592749091b2f2a98a99820c727c305531533bc274419fe65860860aa646ccf)))
(br 96
(br 99
(ke 4 5 0x1a633c7b2ae2844e99213e34c99)
(ke 5 8 0x15706f62cbc9a6196a5aa630e8693e13a498ac84aa3633627d0d33c32cff))
(ke 2 1 0x868ff))))
(br 192
(br 108
(ke 4 3 0xa78bf274c19664e8b362c9f)
(br 116
(ke 5 7 0xd30bca366083057911d2ccc705e8b71e66386593e27c8d2fa474cd8b734c9d)
(br 112
(ke 3 2 0x564c56acc7264b5)
(br 98
(ke 4 4 0x32cac99909d1de2fcd326579)
(ke 5 9 0x4e82fa4f9664e9a64c8cf0ff36632d5930427427446c7f996142639323363fc8d97d564bd)))))
(br 108
(ke 4 5 0xb73046998727c73027ccd58481)
(br 204
(ke 5 8 0xb324c65992b6832d6d264488e918a17e165214b31652242deb28cb2dccd)
(br 100
(br 96
(ke 5 7 0x5844c8a30ea3342244c96a5e4b093e1365b8b3126428236bc9ea58495)
(ke 4 6 0x448b30fa0f546cb505a9a6308518d323642921))
(ke 4 7 0x19a304bd0ca3fc909964c86396a3a579)))))))
(br 27
(br 214
(br 108
(ke 5 9 0x2c21365b98a584538b093ebf853aa61022e4cf1530f33dd6f)
(br 96
(br 100
(ke 4 6 0x329610653d4bd0d21366691d)
(ke 5 5 0x4c8b3234b92e4c08c0932d4972659322e57f26c66ccf5e467427c61d79604e9))
(br 102
(br 68
(ke 3 4 0x172c389b2eeb8961)
(br 92
(ke 5 8 0x1922043f8a796e16eb78409fe24c3492e17c5389b33c0932dc7d1664f86c5793324448d)
(ke 4 5 0x102166a991b2f49b02b9665a82f4628a75e469)))
(br 100
(ke 4 7 0x850c23e83eaca67437a2e5794442ead7ae2584b5)
(ke 5 7 0xc09322e4638cf2d45a8cb2644483e8852e47497a132302132bc96a3a4c5)))))
(br 192
(br 103
(ke 4 5 0x5e51b6cccd972698d789728cff236c18f3)
(br 127
(ke 3 4 0x2747998e3046cccb)
(br 119
(ke 4 3 0x196c59a63843a4d32749f)
(br 167
(ke 4 5 0xb29263164f9a63cc2dd83)
(ke 5 8 0x11d34cb31a61666399b2dc34c639c236469ac21828d86c9722666393e3cd7f)))))
(br 103
(br 169
(ke 5 6 0xf185eb862b2cd8bcb226989711624c65b5e0a334d4b)
(ke 4 7 0x11b2cac5a86236cd9b31e60a366c8db0614b3cd77))
(br 127
(ke 5 9 0x1325a8a915319663865aca1965e8a99831e64989f17f2863846594e19a32ca3)
(br 119
(ke 5 5 0x17a32434ca59a64faa6a993e2a6cc9964e8bf9530cb34cc7)
(ke 5 8 0x4997aa78f30799b3266bf8c5aa6638c389d2fa2ca5c90d18e1a66c8d31829989307b126638a35fc9f))))))
(br 16
(br 192
(br 121
(ke 4 5 0x17a1fe6584694f34c8d16a5dc5dca933c33cd9)
(br 105
(br 205
(ke 5 8 0x53d8b3323a57f0e946c9f09913e7786395733c33cb9)
(ke 5 5 0x9d6acb296ebfafec593ee58c599e30ecf93e5b96e638c393ebf9a765cc591b33db3))
(ke 5 10 0x2fe1ec4c89994f2dc2cce113e6382e49f16e16e599b21774cccb09f60c2e4cf)))
(br 103
(br 169
(ke 4 4 0x8db3634c34d4b0deaf23d591)
(ke 5 8 0x2e2c59912f255c7d17246cd31af2e26b4f311d60c31679854b3232c8daee1a65e59b))
(br 101
(ke 5 6 0x15352d3331cbc9a64f821d5309f34cef1fe0ff61cf3)
(br 83
(ke 5 11 0x3bc4385c8cca225c99a2a61b29998213a698ab98e4f813a608b918e4f93218e708708bd3fc34cf3)
(br 99
(ke 5 6 0x55c5313ebf9a612e3d84f9065e97abf8f50ef55c1363d93e998255110b95945083fc832f4f3)
(ke 4 7 0x5e45e91b15752c9f0ef1bc3bc8712e4e8b9))))))
(br 108
(ke 4 5 0x13e55cbf8b72fe4f8cf62c5dd61)
(br 112
(ke 4 4 0x8dab231d592d4bc8ce28cb90bc9612d485)
(br 116
(ke 5 4 0x5aa36599721666398279a9e5b89f36662c9f34c9d)
(br 92
(ke 5 6 0x11a3cc24c5f9a660daf18a79aca1e6bb99b33c60c9f)
(ke 5 6 0x17a13a24cd30bd33c6293a3045fcd311b33d9d1822cc27ca131c1826394f31559))))))))))
(br 169
(br 71
(br 122
(br 100
(br 96
(ke 4 6 0x955bd1d19a4f89311d31c2546451d175334cf)
(br 84
(ke 4 8 0x624c88fa5e44989f6f462c8e9335a434ccd)
(br 108
(ke 2 2 0x2de4f8b3)
(br 66
(ke 4 5 0x5a4cf1a646c4996a2d26649f)
(ke 5 8 0x12a2845989f0cf19a46c4908966430e5a8b31724cd6909334cb51322842d49f1462ec61)))))
(br 103
(ke 5 7 0x4096a2545085c8d785aa96ba85a9a6d99351af69d8b26a1a4b88b88695f4c1)
(ke 5 10 0x2e4264be89327233e99a224d4499822fa182889352a4d30cf92621e1521a4d3444cd1353649f)))
(br 136
(br 100
(br 153
(ke 5 10 0x1af2fc4f957664b927422c4e8fa172698c10c15b45e45e4c12e25a4cd)
(br 165
(ke 4 6 0x4eaeebc9872ec27c274ef65c3bd83)
(ke 5 9 0x27c7d2de0fa698d90699751f4a95d4c48d7b165842e5992f2316a193a33450cc1)))
(br 112
(ke 4 5 0xd31996443657934cbe9af09f61d43065b0e34d4b)
(br 97
(br 108
(ke 4 6 0x48853166cc8da55c9d16f34c27cc1)
(ke 5 11 0xcf9a62345e54b0a7296ba9992845988d13a304cd0699825a8ba9d22f2304b9))
(br 79
(br 108
(ke 5 8 0x3125e4b793a182cb84eb163163044e84eadecc855d6f34c24d87)
(br 102
(ke 4 5 0xc897e66c99b3e30ab79a62f22d2cba9618b50d87)
(ke 5 9 0x16a0a5ab246856d9f15965c5f887332999355bcd330417e60972179304c7)))
(ke 3 4 0x274c71b24c8cd)))))
(br 171
(br 103
(br 183
(ke 3 4 0x68cc91436bc9a99b)
(br 215
(br 203
(ke 5 7 0x6ccc7296bc9910d9af2c68acb0a31a272639355f44dd71)
(ke 5 8 0x6346ad770beb56c58ba8c2ab2182be8cd992b286486092634d8b2ead99591395f579))
(ke 4 6 0xd5b3e17d4dcd9af233ebea96cb9770cbbde67d9b)))
(br 97
(br 183
(ke 4 8 0x16a314668c121c50c9d17d5e435e66d3332464535)
(ke 5 7 0x6159b15cd397717ed7849a1e1af336d58bba66cf8de9a704eb6666c9f04fafa2fab497167d97))
(br 79
(br 207
(ke 4 4 0x324b48c5afa3253317d65d4b16d3166359b)
(ke 5 7 0xd19c56f57d52d970999a6cd8d186099166d6f19b322acb4669c9a97e34e5dcd985db1666d0f))
(ke 5 9 0x1260b521c24d7934c17d65c2749b93a5d8d33bc930bb43c5e4c8ade1795dc4d56f2fcc9))))
(br 178
(br 195
(ke 2 2 0x69ca58f3)
(br 183
(ke 4 6 0x1922ea304c933daf0c965d43)
(br 203
(br 167
(ke 3 3 0x8d8d31373043257d)
(ke 5 9 0x137304648a59a60e1182609ab19633249ab21a62f2a5b666781a6a599e22cc96bc32c25d1b1824dcff))
(br 193
(ke 4 6 0x10f744c59e6325bd1927994b5d452cc16bc3254f)
(ke 5 9 0xa783bda7093296499ab0a122c296d9aea12631cc133daf17d53d8b)))))
(br 108
(br 78
(ke 4 7 0x5dcceab265cc31923164f893)
(ke 5 11 0x1592b63059f32e60cc596f66412a3043ccc531633b7a26ac3865cb4b16698698c9126126c3861893305ab))
(br 195
(ke 5 7 0x1824f8385ab1827f9976a427c7d1c26ac7f99219252c93)
(br 213
(ke 5 8 0x31d6f13566d6f21c644cdb4e18a5d42d9fe18a6bc4b99e0cf25d7716f1af5dcbf)
(br 183
(ke 4 6 0x346b4ab21a3325af15970c6bd35043a6a3159b)
(ke 5 6 0x35e35e998e98d7af2a5aee36ecdb12614d9a96bb9712422964c93a629de33d4b26ad78ff5e597)))))))))
(br 93
(br 96
(br 101
(ke 5 8 0xc961d6117e9a89aae633ea593e27261cff17330e498a19350b952ccf)
(br 161
(ke 4 4 0x5cc9f19ebe90a648a708527c6f)
(br 211
(ke 5 8 0x2664ccc926e7789992621c2e64fade0a11e926d37065c9b1269bab211a9a99e157324bf)
(br 171
(ke 5 5 0x266a58a709f2fc13e649de9b9715e5af4dd5909b065284c91352fccf)
(ke 5 9 0x26e1fe24cac99e4d412a678bf13e648692b26789918621c538c919f27d4b)))))
(br 78
(br 97
(ke 3 5 0x55c8885099226451943)
(br 100
(br 161
(ke 3 4 0x2fa659692ae5cc9f)
(br 79
(ke 4 8 0x3d8b9132ab8fa2fc2663e99608e518e9)
(ke 5 7 0x28d0f17e17a7f8439961fe3d99934e32cc385e5a7196de9693bc93)))
(br 94
(ke 5 8 0x19649a2224c66865a664d49f0cb3fc6289b96f1fe27cc7)
(ke 4 8 0x5f8b924c32c81222a584456950ccd0cb3a49f))))
(br 51
(br 186
(ke 5 8 0x1421262e660d591fe668f533c5e87f85f99e4089913730cb51af224bd1022845c87f99a658c5)
(ke 5 12 0x30e18731aa1ae64ccd9050b3265862ca1b3266b3e4f9af04996a26e669de1967f81424099a364cf))
(br 42
(br 204
(ke 5 10 0x5090221559049ab24499a264548e918a19a648d38cd13511d19a4f9961921923349f50d87)
(br 186
(br 100
(ke 4 6 0xfa4c8a90cb1f4b50c4b7a428bc95933472489)
(ke 5 8 0xd48b53a410a6797232c678bf2047f85ca2219660d5933430cc5))
(ke 5 5 0x438ff0ff32c19649b4e0c943d4303251150c1c2548c932c9f)))
(ke 5 8 0x2441f45f95255c853242142a4c909b2f4214b933c324c507b0b29925194b334564be8549af32543)))))
(br 49
(br 203
(br 103
(ke 5 9 0xd32f49505e54b304a1051982778cd85198b3045eaae9b832a9646c9b0572e452ccb)
(ke 5 8 0x3164a94617a799a64f82854b057126d78618698c3a6a4fade286c38c127c69a9e6587792e18732cff))
(br 236
(br 195
(ke 3 4 0xb9182364658bf)
(br 187
(ke 5 6 0x26e4445199e7a85e4cf55c6790f13ecc9b214b33cad9960cb6bc32cef0cb2fdab)
(br 215
(ke 5 10 0xef2f46084a96ad98c92fa509165d4d591b60c1263589711b60cb933c50cc316632c6f4bf)
(ke 4 7 0x2ae778b90b93cc60a6e3665f55733c59983))))
(br 225
(ke 5 7 0x3cd870ad9bf61c9f2fcbf32c32dab1464f8f334c13ea1b0eb78c891d0f334ccd99e30e46d83)
(br 101
(ke 4 6 0x3462fcbb99b0ef61ca58a599e3fca31262cdaf)
(br 108
(ke 3 3 0x9b99e518bf)
(br 95
(ke 2 1 0xb2911)
(br 94
(ke 5 10 0x43c4a99e62c5c88d966d78c59a62ee60d4b0cf4dc33c8d8f366c50d87)
(ke 5 6 0x16a3049b9fe27cb91870c16bcb30c38a1b5e598c5972888518b50b533c33cb910f2ccf5))))))))
(br 38
(br 225
(br 79
(br 141
(ke 1 0 0x187)
(br 195
(ke 4 6 0x28ca197a5bc64935182584cb)
(br 105
(ke 4 5 0xcf94f3d59f50c32499a22cb87a9111924d56f)
(ke 5 6 0x13a0d9274b332d7350c32d4b19747432d333040deb7832cc165de1))))
(br 127
(ke 5 5 0x166a1a222225197e26c61cb35945f9462cc2cc5f93a65996bea8628c32d8717146cbd)
(ke 5 7 0xef17e28c1fc4b9962de7985f85e8de324c126c284970bf2d46646489a9a62b28d88128ccf)))
(br 203
(br 96
(br 127
(ke 2 2 0x2e6a1937)
(br 103
(ke 4 6 0x13eac94613e648930abb364d82849b314564cb)
(ke 5 8 0xee88959296658ac93614b32c999924f8a788694f32c9309f19628cef)))
(br 94
(br 141
(ke 2 1 0x26539)
(br 195
(ke 2 2 0xc932d43)
(ke 5 9 0x17d0f655cc713e30c9d14609c9a6be9850ef0933fc264d319ebc9961a63384c82e2659fe13926ccf6ac8b)))
(br 90
(ke 5 9 0x8684e93e09555c6598e0ef30d4f2ae3cc274cb31c6986599ed58638ff46c27d87)
(ke 4 7 0x21c9d3bc8da6e3146486193a18a8d9870c534ca3))))
(br 89
(ke 5 8 0x6990f14687992438970cd1a632c8d93e649e645943143304658b9a367f8594a322246cbf09f1963ccd9)
(br 81
(br 100
(ke 4 5 0xc126c304cb1d21b2628bf)
(br 108
(ke 2 1 0x6789f)
(ke 5 6 0xb51d27a93e888ff304b52ca444659c226a1375cc9317d594c50c13fcbea722f24e4990c13a4bd)))
(br 79
(ke 5 6 0x3a46c8bf19a236648cf99b0d362cc397a26d4333661c32d3318b52cc1)
(br 94
(ke 5 9 0x892c2669a65a8911822249b1d23645e4484cb2c24c86589b1325f539)
(ke 5 8 0x32d7533c708f313232c8b0f319e24cd30c90cf3d4c10ff17e24d1b)))))))
(br 27
(br 203
(br 215
(br 119
(ke 3 3 0x19634c61957)
(ke 5 11 0xa10609422e48d99e2f92625c12a62ccf28c6188d98e0a11466794f043a6a50cff0cf25ccb))
(br 127
(ke 5 7 0x1392e4f31462f24e4b99964cc30479a6e0c15cc634cb11125d43)
(br 119
(ke 5 7 0x33465137304cf13e31669aae13e30c9d0fe6089993a13e3d85718633ccb)
(br 103
(br 101
(ke 3 5 0x126325731734d4cd94b)
(br 241
(ke 4 4 0x9b4d5735a4519a625c28d37)
(br 228
(ke 5 7 0xcd8a36fd570931b24d4a7135172146649ea18234c8d97a1721a65e91b19b3049b)
(ke 4 5 0x5c9422d45d10a5c94e23266cc10b919b3049b))))
(ke 5 8 0x5f12e30c43849a9e2ee126a794e38666da338637ab98deb36b78649a62de29e366324cb50d870d36fc9f)))))
(br 215
(br 81
(ke 5 8 0xb51962fa5e99e30c438970b317a26ab98cb3fc4d4bf)
(ke 5 7 0x1826392a618ce46c9331c778cf32c264bf2d450c6591b25c30c5ccff12618724ccb0ff46cb3))
(br 176
(ke 3 2 0x5cd7960c5dd8b)
(br 59
(br 187
(ke 3 5 0x675d59d30e304b991b)
(ke 5 7 0x35637ac199b2e62e62fca7b4e126192bc9d91e62ea37eec93ec384caf261ccb16628c44427d3569d5b))
(br 33
(ke 5 8 0x6997933cc11d210a5c8e10853243fc2ccc922224c444498b369cbb99a19e53cd9)
(ke 4 6 0xb51b43164c97a7498b16628c3d543254224cd))))))
(br 103
(br 105
(ke 2 1 0x15956497)
(br 141
(ke 3 2 0x25cd7b1a4e573)
(br 96
(ke 4 7 0xa123a32c629350de2867f84589f04326cc9)
(ke 5 10 0x5c8cd8bca6e2b232cd99355cc2b24e5bd5e57332225c2f4aba6e18ad7b560cb10ab99376648b))))
(br 127
(ke 5 7 0x17a3842745391b31c6182e49d1593049c83f98626d730f329d4317961ccb)
(br 79
(br 105
(ke 5 9 0x5e5592865385e559254748609360bd5f4cb14b0cf94b32c9d065a1a5e533444266ab84e85750cc9)
(br 195
(ke 3 3 0x5f4d999609932cf3)
(ke 5 6 0x31c618c90cb336332a598233279933296658cc9864e8a199b55c79a664cc9d116304cb0c762dbd)))
(br 119
(ke 4 4 0x196304cb09d30c8702d4c932cd3)
(ke 5 7 0xa73846486397a438798cb0f329cd30539e64b837935274608d329cc306994e30d4f))))))))))
(br 121
(br 172
(br 192
(br 108
(ke 4 5 0x29612acc94f274c52dca78d39ee33d37)
(br 98
(ke 4 5 0x594cf4dc4e8cd9a753c53c33d37137284b5)
(ke 5 7 0x6393a2dcc713e5c85a98629e274d319e13a32c9b8cd8cb53c52c244a7a6e59ccf14f34cbd)))
(br 71
(br 136
(ke 4 4 0x2866699917f2e54b0d296f274d9)
(br 178
(ke 5 6 0x2ccc9214ce9865099a16a334b91372de6cb4e6ccc199b33a664c5)
(ke 5 4 0x52c34aced58cd89eb56b78d389d5fd3727d9d34c65cf75bcd9)))
(br 203
(br 178
(ke 5 7 0x16a30c4d8a717a508b519263831ccf314146649fe18e4f44f84a97a334b9)
(br 136
(ke 4 4 0x5d49d2757d0cd6654b02e49d27d43)
(br 185
(br 187
(ke 3 3 0xfe31d392964f8cf)
(br 142
(ke 3 4 0x17a9b8b518a0bd3fd43)
(ke 5 9 0xb78cf1992de4f833a9cade18e142e4aea314cf0cf3dcbfa6ecd818a9b9bd66cff)))
(br 206
(ke 5 8 0x4e85385e99e9b89f0deaee66d751a632d6f2fe638648b39431225e8cd091314ff)
(ke 4 5 0x3f8ff0cb33c69d7b0cd9feb389c8538cf4dd77)))))
(ke 5 7 0x1969b96e2ce6396f6ac6789f0b7b3653cbd8b7afe2fa4dc4dcff5dc63))))
(br 154
(br 165
(br 196
(ke 5 7 0x9d274d30a72e4618c914f32c27427cd331c6fc62c5cace69c302bab2e60ccf)
(ke 4 8 0x5f4658c713e172678d960466583069b3e33d79))
(br 167
(br 193
(ke 3 5 0x172274951ee192ba987)
(ke 5 7 0x27469847b12cd9754441b2bd8b934c66cc51b2c5b022e2605870cb0499a65d58b16f61da7))
(ke 4 5 0xc498131660cbd8cc8ce8ce9b237a62dab6256f)))
(br 142
(br 159
(br 108
(ke 3 3 0xc49a1595892dd37)
(ke 5 6 0x1423a4b32857133433c67952b898a1522e25e8c52dc24c5b9a62ca366b38d99655fc312548995dcc7))
(br 108
(ke 2 1 0x4dd4b)
(br 102
(ke 3 2 0x7f9695cd43594a9)
(ke 5 6 0xbd0bd2fa65831c6057d2a54b0cf2fa1fe5f5432d44e9835cc5cca932d7d30233d7d306a586994b594c5))))
(br 178
(br 159
(br 98
(ke 5 7 0x13733cb916631da13369c9990d9604b71693fc5cc15266b325a5710b51692a4c9)
(br 100
(br 92
(ke 3 2 0x142cc89331cb5)
(ke 5 7 0xfa548ae2544d96e15250815d830c18ae5b91e12a1065085497326ccf03e9523122a4b30b3334c7))
(br 108
(ke 4 6 0x4ab32d984fb0e5c8d08b74dc16e9b8498b72e4b3)
(br 102
(br 180
(ke 3 3 0x47ade2e461cff)
(ke 5 7 0x7f9372cdb334216e4d8d09420694e4d08b9ae261cb90690598da20c1b5754441065d5995c4a9))
(ke 5 6 0x1223123125097a1365485a8991366983664899e189254cf24433ca92f4b9)))))
(br 165
(ke 5 8 0x2e461c9f062cc953cc70c72226842544f9ee34c2a5756ccb91751752e4c905a8911924a8a95f4cf)
(br 158
(ke 5 6 0xd09a64897a16e6cace3fc6792a5b8244cf684b89721892d4c9)
(br 161
(br 127
(ke 4 4 0xbd152b99965cca912e668c18d78cd22cc9)
(ke 5 8 0x29e1a63257f0f730618a3257d6bc22d1108f2ddaf0cc96eb48669922fe5bd731af23219234c955f4b9))
(ke 5 7 0xd097d1bd3246258708f2fad39bd3025d4c396e6858b)))))
(br 190
(ke 4 5 0x27c619d223c5d4cf2fea594f)
(br 187
(br 153
(ke 3 2 0x47b166649f)
(ke 5 9 0x5fc5fc32e5cb3262c9f04ab32678b99d1152638d90c7324b75c4c7254b899e61cb966461da72c29f96f))
(br 161
(ke 5 5 0x16a698a930e5c8cf2e47f833cb962ccd06597216e648cc98b3349d)
(ke 4 5 0x16f34c678cd84fae663a7e2e49f724549694fccd))))))))
(br 127
(br 159
(br 178
(br 100
(br 81
(ke 3 3 0x32265cbb99b)
(ke 5 9 0x10a5cc6cc8f0598c52cca919e4785993e26d831872ee2eeb998318a26cb70b7b22322c1854b125cd43))
(ke 5 7 0x3364393733c5cd69322c69775ccc18b4b0e598599714dccd))
(br 136
(ke 5 10 0xd6b8661c50c166d098b33ce999739651aeeb981c21466785b992b99875dd8318b34ecd82e4bb99231d89)
(ke 5 5 0x3325a4635712ee35ec4b062ee60d732f4bd16a3046285cdd160d81)))
(br 158
(br 178
(ke 5 7 0x50c5cccb30ec49691525cc851975dccb0b52f4352549166482cd7719231ce1)
(br 94
(ke 5 7 0x2544e8cf5642dcc72dec498119b5dc2eeacae6342c38b79435c4cb)
(ke 5 7 0x2e62eed29922e41721d2bb93a6587b8649966acb55642d42d4e10a932d81)))
(br 161
(br 178
(br 198
(ke 4 6 0x5a8c53846bd73152b8859a725a4cd)
(br 77
(ke 3 4 0x19633d972fe17333d83)
(br 242
(ke 5 8 0xb499a30c5c8cb18a2f4608d58a911b1af66446d692144744298b304c9)
(ke 4 6 0x17509f3042ddaf2cc648a733459ccb))))
(ke 5 7 0x694bc8cb17f1a50cf6ad83196ac8274c31724e8a96643344eab2305110cf39660ccb86bd7163573))
(br 154
(ke 4 5 0xbd2e6ac977336ad97b0c359ccb)
(br 153
(ke 4 5 0x2dc59ae616e5eaee5bd59)
(br 172
(ke 5 7 0x16730c6ac65c2ec305975dd734dc5dccb9a75cc6057f4dda31670cd59583)
(ke 5 7 0xd399b35ed085b9c2304618bb9af32db30b31825d583)))))))
(br 103
(br 205
(br 172
(br 155
(br 97
(ke 5 6 0x1a35cc32e458b523c5d54b3045ab0228435e5091e63aae0c755d1b)
(ke 4 5 0xd0ae25bd5768c65c46d7707b31d73))
(ke 5 8 0x614b9615991795f54b2de18eb38699a36151b604cbaae60c665674f446c31d395cc34c1a723cc160d4f))
(br 142
(br 165
(ke 4 5 0x24cab98930247afa1a35f537)
(ke 5 7 0x518934345ccbba3631c5ccb89735dcc48abae25b88c9995f53711b18e4dcc9))
(br 178
(br 165
(ke 5 6 0x55d372fa2225e5994446497d664c962cbeaae698648d78beb4e47b061824dca3)
(br 99
(ke 5 7 0x2e42ae69a72649a6d08b7bc608f325c34f4b994f0549a616734cb70d33253f)
(br 198
(ke 5 7 0x668b51b32dd3f1693146ec9b97234246c56cb918b236d997d4e45f54f)
(ke 5 7 0xbb9772e5775dcc95bd3d0c34dca78c197310664977366f285b98a9f8c194f26e5cc9b))))
(ke 5 6 0x199146306dd9a765cc899d2e660c8f18369c51b16b885e59908f60d4b))))
(br 193
(br 141
(ke 4 5 0x181684499435ccac86b56f0bf4fd65)
(br 134
(ke 4 6 0x5cd3f5cda550d111435945954f1215645cd39)
(br 92
(br 159
(ke 4 6 0x16916e52d99199324d38d297317359511)
(br 178
(ke 5 9 0x34e56420dab2ea3d464b5e5cd431af4f4a78478c5aea69ccc8d39113054b)
(ke 5 8 0x14f14f0d94d5bb2962349e94b30452d751ec53cb70f513d29ec08ba9354448f0458c144543)))
(br 71
(br 73
(ke 3 3 0x16152c549395f5af)
(br 176
(ke 1 0 0x111)
(br 183
(ke 5 6 0x5dc9085b0951ee1929f9b2509925a8a318635ea1a2210616a305af08370cf5)
(ke 5 7 0x2f25a8a9192a1a2216523a608b496a7a850861a225954b))))
(ke 5 6 0x2e61462ec29c594a34fca314e1469f8c52dc18a6356550d6f)))))
(br 97
(br 141
(ke 2 1 0x6bd59)
(br 155
(ke 4 4 0xbd685653025ea6a34eb9975)
(ke 5 8 0x488cd05c99631c3329a97d55c9caea2722d4c0a7a4448f52cc72de2965c90d181584c1)))
(br 217
(ke 4 5 0x69d5718e6084f99634e7b93f)
(br 81
(ke 5 6 0x4fc6bccba364dce5973564ab9af3dc9bb0260a6a26e8d8685374fda3)
(ke 4 9 0x18131cc098e2eccb9371ec434cb3047b93f))))))
(br 97
(br 187
(br 141
(ke 3 3 0x2ae5953927c4dd6f)
(br 96
(br 155
(ke 4 3 0x173284c92deac9b20b736581)
(br 99
(ke 3 4 0xb29571972845e981)
(br 119
(ke 3 3 0x23d3927ab7961)
(ke 5 8 0x32d6f2ae5fd9b17f27ab98274cb0469965fd0d0772e54b27c434668cdade19aa58b994b32ca7))))
(br 78
(br 136
(ke 4 6 0x6c89f69c3650d04f992be8ef19931d4b)
(br 172
(ke 5 6 0x18aa58508ccae62fa13eb7996648cd1a72de08265c5fd814dcab92a65c17e4ab0218152c9f664d9)
(ke 4 3 0x18132d6132d99364ccac260557)))
(ke 5 7 0x5a8ef2a431ccd16aa5843cbd4e419ab2a6e16a3325c819acca968689aac22fe3b8a119acc8bd4dc67))))
(br 108
(ke 5 8 0x25423c24d0d27c5b98209f11eacb32a593511d0ce91e9aade4e961)
(br 100
(ke 5 8 0x5093a17250cb926a4e847a96888478c105a91ea5aca222b091b)
(ke 5 9 0x1221422868891e5a9391396648b15211e222868538ac93ea59613345951b))))
(br 193
(br 154
(ke 5 8 0x2c22a54f199274608b9ab2648c50ac8f75bca795b19961cd9)
(br 172
(ke 5 6 0x21a5f57f4f56f16553c8f1e5060ade99b8628659c9993d2ec53d81)
(br 178
(br 159
(ke 5 7 0x3325c51b334868b9086b6e264d905b166324e105999a126302599b2324c5)
(ke 5 9 0x3164f823d7f4e450d0f18b4f4c5a7a3146c83254314362c850cd634bb82cce14e56f1891ab6454f))
(ke 5 6 0x19230431264a861ad50ccd2ee1c2189324b92e628cd90b9325770c39662de62d713353f))))
(br 153
(ke 5 6 0xd698111e2fd575bc2fc60a7a05e84e9b25fb7e9b97f)
(br 185
(ke 5 8 0x26a1d1565ab5fd3735a36666c2cccd8fe3c6538c59ee9f8e587b2ec4f49f91b0a762c36268d3f4dca3)
(br 89
(ke 5 6 0x10d16161d3f2b627e8e9b223ac08878b3a7e5fd654dc2ce9f8b2afe43d39)
(ke 5 7 0xbd4dc5656f1ea2724f5571374fc27eb7a2227a4fd81)))))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube3_ : ClosedState 279 (0x4000002c000500080000000000000000000000000000, 0x52003a00200000000000000000000000000000) :=
(br 96
(br 97
(br 70
(br 155
(br 204
(ke 4 3 0x36223d33344af1a2284cf56557)
(ke 5 8 0x2cc2cd812fed782bce95659d61452d812842845caf22b2bb96b1af23ccf))
(br 127
(ke 3 5 0x2b250cad9964cc54d35)
(br 169
(ke 5 8 0x10e5dd5b5dd976744d499b5e13ac185cdaf50c564998cf5e45e49aabe35e57cb3)
(br 176
(ke 4 5 0x1792e4b95e5352d615e598fb)
(ke 5 7 0x52c7735e166cc91e34ebf874a9e286344bc99e2225a488a965ac9a933664ab)))))
(br 94
(br 127
(ke 4 4 0x65996a9865a6a4dc1ad43)
(br 176
(ke 3 5 0x2cc9ab5e5e4b58fb)
(br 190
(br 172
(ke 5 6 0xbc89999612a23c9112a2846b31c0d6a59335dc28426e5092250ccf)
(ke 5 8 0xb492233ca18b32c4d08b484eaf2348960e953d8107d93908f464912e22a623c691bc5e535))
(br 154
(ke 4 6 0x6399b5d5972feaca6e0d254d79)
(br 172
(br 169
(ke 5 7 0x1971decbb2e5acc729e14267b0a32e3bc67aee32e33d83)
(ke 5 9 0x1b435942358bb26633a6799703792a0de1aca131d370679423281331bcef31c658b327431cab))
(ke 5 8 0x23a31c3a5812cac0b52464245392e29bad630a5b553))))))
(br 90
(br 78
(br 76
(ke 5 6 0x592cc134970fe2c9960c65c811ecbab2584890be9de2cc6b)
(br 88
(ke 3 3 0x95196c0939)
(ke 5 9 0x1b45dca10a13649c81962cd590951422cc91144591121420d60de378872d61fc6b0f6638b3144b9)))
(br 142
(ke 5 6 0x1d571296c08a1ae2d48d92d209998ed78a5ad22cd59)
(br 92
(ke 3 3 0x9992a1264c875)
(br 176
(ke 3 3 0x264599329e979)
(br 127
(ke 2 2 0x5649c943)
(br 190
(br 192
(ke 3 3 0x4ca6e3a4644b3)
(ke 5 7 0x1692e2d484c86f2ee09512123c4ccb30e4c75642e2264d79771664c8fb2544c8a131d591546d))
(br 85
(ke 2 2 0x224658b3)
(br 155
(ke 5 5 0xb5b02b889906d12663932498d69983699e24ab213356491)
(ke 5 8 0x17727a11e2cd335649c9792ca5acb690e1262d2b696626abc812665c6d23c254134a116663ab224553)))))))))
(br 78
(br 101
(ke 5 7 0x35e4995b2e4d7a6647850a9e19723cef0479de3f8478479431fcff)
(br 99
(br 80
(ke 5 10 0x1332b6478d611eb897d2fe54d4f13315353c911595ec6f08f1263682dd4f08f364751a104556539)
(br 89
(ke 4 3 0x3fcb5835afeaf97f13956c8f)
(ke 5 9 0x1bc164379af614bf8d64e4b933a4782fe9b88f2e44181deacaf64aaf227252cfb)))
(ke 5 9 0xb735ed397d26e35624cc180acb31a6cf91e06f2cc23c955fc7f8286285af2554f03792a224ef)))
(br 142
(ke 5 11 0x285370a130aab95b2fe2e2bda6e1712845c4e953cc71a108726eac9712e457cbf9663fc23d61)
(br 92
(ke 4 5 0x166638e6999650fe47943)
(br 192
(ke 5 8 0x17d0b317f52cb32f23694f31cb082846d166ac9191d22a83c8d94d537)
(br 172
(br 127
(ke 0 0 0x0)
(br 54
(ke 4 4 0x509262bd3713213331cb3)
(ke 5 8 0x6b2ccc70498bb037942679334dc998de2644cc1ac9328429e9996e26e4ccb331c4cc4c8b354c4d)))
(ke 5 8 0x2868c9611115a56126e3fc2a9d2464b11322764dc9e96e18e2bc56c8f1fe59b5226e54dbd)))))))))
(br 105
(br 92
(br 78
(br 89
(ke 5 7 0x5f2d44f2643186923c9f8a188f1bc17c56ca396b1bc56c8f14757cb7)
(br 99
(br 53
(ke 5 6 0x56379269a95f2223a96a4fc604be849afe28e68424d7162d4f)
(br 71
(ke 5 7 0x1320a2a58550c2378d28550c22c82c8ee49813cb519f19f28ebc99609ab3e52c9353c75)
(ke 4 5 0x4f20c2287524c770be08a20c6f)))
(br 159
(ke 3 2 0x16a499262dda1)
(br 74
(br 58
(ke 3 2 0x1bd7123c53cb7)
(ke 5 8 0x14f11e106289260d61a753c1ac50d4f1449306308a07a314c58a22a85924c8f1bc214378a78a224cb7))
(ke 4 7 0xc2aa65f44849317637afe2fe54cd3abe2dc5fc8f)))))
(br 142
(ke 5 7 0x16a4cc6393f5c4594b5b425984aafa27e2cd715a45f4b98b4afe12ac2ab227651d61)
(br 89
(ke 5 7 0xb5a7e5fc2dd5f133264a38b5266478998be2fe378b48b54fc8d)
(br 99
(ke 4 5 0xbf9472be5ac8f16b16a5958b)
(br 70
(br 104
(ke 4 4 0x2d6484a1959484b48b495b2d48f)
(br 59
(ke 5 7 0xcfb5e34ed0847b0a9084c8ab0c524cb502898a3a49119915f5e533)
(ke 5 6 0x19e53c2f969314a39611795952108f17153d331855652115924c11e3caf221cb5)))
(ke 5 7 0x23cb512e26421d472be358992e21812c25a91e50c95))))))
(br 122
(br 71
(br 180
(ke 5 8 0x50c9e91d276266af95729e57cb5b4229688aca31657c2feb5a86b88cb9710cf59553)
(br 208
(ke 3 3 0x991874e4368f226579)
(br 215
(ke 5 8 0xb2953464448bc9994442dd3904eaf2348a38a9aca5e455d7f1a357c6a451d812f2be93209d5e571)
(ke 4 6 0x691565e45a84c899a32a395327657d790994e585))))
(br 89
(ke 5 7 0x6f27d5f2758b09f2bebe84e95f54c484684ad97d5a4999aa09c8eaaf89d15b4fcc7)
(br 161
(ke 5 7 0x892a64eb166646894b196558b886796b224d505a4a992a13e65b4652d7d)
(br 53
(ke 4 8 0x8cb165e4952dcc70b73544642dc89274344ab)
(br 44
(ke 5 8 0x1de27c9d07313a4a8418b5969684b892a4eb1613e6a825449ad209f54ca5827ccb51d7931c5e4ab)
(ke 3 3 0xb989f12a1de25553))))))
(br 72
(br 89
(br 159
(ke 4 4 0x5bab631d5b5ac5d86386cd7f27d47)
(ke 5 6 0x17d2ad7f15b2744cc2dc9f2a6af8b59876bd4719f56c2d6c5abe584cca8e56456d6b5fc8f))
(br 116
(ke 5 8 0x16227c4d4b590e16ec5b425f420cb1034afaac93a0b4b2e56c9f162a9827c5bafa2b651c5b93a21c8f)
(br 104
(ke 4 4 0x1a1132342638d095615631d59)
(br 98
(br 71
(ke 4 5 0x9f10e1a413499147684ad9321a49d)
(ke 5 8 0xbb04d2cab49192725898e1626a84982c8348ee254418de4e828e5f4773546386844c8ee1a49d07314c9f))
(br 71
(ke 5 9 0x4c82193319e4fa8e564cb8bea666accbab2336a3b0a11165d6919730e28ec5b42342b593a12151cab)
(ke 5 6 0x28e8cb1650c12e27cd522450ca386b2d65581bc4f8b22249d))))))
(br 67
(br 172
(br 85
(ke 2 2 0x27c7794f)
(br 169
(ke 4 4 0x77b2ecbb2e47b5e53c2d4cf)
(ke 5 7 0x23c5984fa9653cedb5eafb4e332bf8ccad6638598d18d1a8618aa593a32e68ca595f23c4e43154b31d7d)))
(br 142
(ke 4 5 0x3420d2b4a9650d7d08f2864fd6b)
(br 182
(ke 5 6 0xaf8cb99f54c3147155324c2b6bca6a16167cab8c7664991334656b)
(br 192
(br 99
(ke 4 5 0x266af98b4f499ad6296b2935)
(ke 5 8 0x132296598b4afa2e2748da11e62d3317d2d49d08896b5a49995617d2d561))
(br 212
(br 73
(ke 4 6 0xee0e9274950d216a448e92c44c86a8d22ac6d)
(ke 5 5 0x23c991bc5acc70993424e81c8990c75957d0b49331bc69))
(ke 4 6 0x2d25acd193332eb4afa135275391531264ed79))))))
(br 163
(ke 5 6 0x2758b2cc6d16623d8b36462c5657d2d423c5acb331c26561)
(ke 4 6 0x8f17d53cb48c7126b5a7ed082acb30b331d65))))))
(br 93
(br 106
(br 89
(br 161
(ke 3 3 0x588debf93f)
(br 181
(ke 5 8 0x2c9322244e89511a13a1c14e4990fb565770ff242b083827aad24e4b1)
(br 70
(ke 4 4 0x15915e298299721e5591721547b)
(br 191
(ke 4 6 0x2bea59651654fc1553d13956456537)
(br 211
(ke 5 7 0x54c891bc1247b2223fc3daee60ca597b56457c7f83d8de9988e87f86f1b453)
(ke 4 6 0xafab22b2a593f2a6445bb))))))
(br 98
(ke 5 6 0x2bc8b1224e86d11a4f84687b10e0a64992a12a2442e43491a2720b21a55927477)
(ke 5 9 0x3fc955cc9995333a358d19772fc1cc4cc2dc9524411a4f9727d84fd6b0b933d43)))
(br 108
(ke 5 7 0x2f44a95e0a12ac9127c488bd0992541cc1cd6b2cd3709f17a2ad53059a3a314b9)
(br 98
(br 70
(br 127
(ke 4 5 0x254954fc4993306b0d21694fc532cc59553)
(br 92
(ke 5 7 0x9f09f4d4249261dc24c9f19cbf8a60f23b8830b28f2598de1663582482993e1dc69)
(br 85
(ke 2 2 0x2bc43935)
(ke 5 6 0x9a8912448e8bc8d235eb99335dd594dc24c9a9391cc34ad60e652c9cb06b082649119756553))))
(br 76
(ke 5 7 0xcca6e2ad1d0872744843f8b99534ccff03793a254b907f89f13409a41826827c591bc6b27491)
(br 28
(ke 3 4 0x4a8e621c913fc5c8ab)
(br 52
(br 80
(ke 4 5 0x499775644dd791720bf24c9d)
(br 85
(ke 2 1 0x7f893)
(br 72
(ke 4 3 0x2cc3b9264e961135395a5592749f)
(ke 5 8 0xbd96650c368872ae26a24d330378bf24c65d775643fc1346f5a49d))))
(br 172
(br 92
(ke 3 4 0xff1663786b27c9d)
(ke 5 9 0x4a8e60b22ee4a9fe126a993e3b84f8da1cc9103d93e1cc4d4933fc3fc8727421cab))
(ke 5 7 0x872741dc508952e43a41dc930b31bc9d2e42ac398b91e57102c8b924c91))))))
(br 101
(br 127
(ke 5 5 0x9d54c54d7903c8be59a76ad96b2ee57c0da5997954d39)
(ke 5 7 0x7a80c6469665c8b32e44cd534d4888772e49327c4d4ef0499d2284bf2745e561))
(br 92
(ke 3 2 0x9550d4327c8d)
(ke 5 7 0x143142a18a117e4288d0650ab3d43d4690bf21d5317958455c4d4ac8be922a985cc835ac2549095724d37))))))
(br 125
(br 99
(br 153
(br 163
(ke 4 7 0x398b52f627c599223fc2dcb9)
(ke 5 10 0x13d2dd5f0589a157d7d19b2e61febb89f2f611e4dc6293e2844196e2cc6a85b97aafab22ee55d71))
(ke 4 7 0x27e33e7f8915fcff2d4912f6d996b17259883))
(br 106
(br 92
(ke 4 6 0x16ea594311a4cc9b93e2d22d42b2998b5234b3)
(ke 5 6 0x2b228e598274bf183564bda8e177565332ccff022cbf4cc60ca19332ac284274bf24c91))
(br 98
(br 92
(br 74
(ke 4 4 0x10629afe4f9661064dcb713f2bc6f0af52c93)
(ke 5 6 0x9127c4b851c730debf8832cc8d0b30ea1664692606f2cc9d))
(br 127
(ke 5 8 0x4fc3996b51c51dab2ccb98a3b0616e9984a89d1695e543)
(br 155
(ke 4 4 0x2bea5b66579262ee2dd33)
(ke 5 7 0xbb8a195e2d64998316657ac213e4884cc51c912cc913425c427c5f8d2498ab1a12dc9d))))
(ke 5 7 0xb58d0ac24dc4dcaf0c197b51c499664cc912ac14724cb30b3684b9))))
(br 101
(br 127
(br 161
(ke 5 6 0xd78b134609f5ed97065dbf5ed690bdb5e0b11fd975cc5a56b)
(br 185
(ke 4 4 0xc89c33dc628b316956d3b)
(br 169
(ke 5 7 0xc6d58cb89ab564991e5e44c845aea31461cb356c1164789f08b24c5984c89d1cd47)
(ke 5 10 0x1872be302628afaf22f2bda8e2ca22d9f2be3bebd8bdad661d470a3af69a9c317b4ecb3))))
(br 92
(br 73
(br 78
(br 79
(ke 5 8 0xafa665843145ece911ed18cf95f5cc3d98e1fc6153308d5e4b9a962faa1953)
(br 95
(ke 3 5 0x13504323cbc8ea1dcc7)
(ke 5 9 0x17d0610b2638bcaa609e598998b5266598c767c2fa2faaf98ed19430b306131d5323c50c15468c4f31d4f)))
(ke 5 8 0xa189a8afa962425e44cc6727c6884f88f2cc8d0d26289916a664b08851992351d))
(br 136
(ke 4 5 0x15b23c9d06311abc84784eabe59943)
(ke 5 9 0x8d1531a2999472a650c9909995f264b314f266558a199e1432a6cb8a1af62e62ae5cd7d11a54d3327c27)))
(br 176
(ke 3 4 0x26a24daf21c60579)
(br 67
(br 169
(br 103
(ke 1 0 0x159)
(br 153
(ke 5 7 0x16930aa796b18567c57d772eac88cfafa5e45a4bcb2e26abb8c2979565af)
(ke 5 6 0x285ab286314594a58a7b2e13aac93515931daf6ac9319f1ab53d5b)))
(br 190
(br 78
(ke 5 9 0x2b653c65cd1a9ed797714b2aebc834899314b5a6626a4ec9994b5cc53d43)
(ke 5 8 0x9317a498da588990bd284c715b266598a795618e52d730b118752d43))
(ke 5 6 0x31cab859a9650c5dc5596b4cc1fc57da324c598af8aca9e5ad3331da7)))
(br 122
(br 169
(br 188
(ke 5 8 0xa394723c459622ac992225f4af935274498af93e11e2accf)
(br 89
(ke 4 3 0x4cc8f51d9f14b1914cd5f)
(ke 5 7 0x1912d258847a862665588c96227c8f2b64e8cc94726413a478b48990996bc6d1435c493)))
(br 190
(ke 5 6 0x999561af5cc4faf23bd3327453c52d795ad7967c55d4f1de9991e09d16ad18b119926543)
(ke 3 2 0x2ad3327d99)))
(ke 3 4 0x4c8b3274d18c724d7d))))))
(br 89
(br 108
(br 92
(br 142
(ke 4 6 0x159159614cc8bba965ac9fb4256569)
(br 78
(ke 5 7 0x27e1bc3d8888ea9f86f11e0e65b81bcb71d45115f1a40f620c510ea0562fed287b98328ec59331149f)
(ke 2 1 0x56485)))
(br 87
(ke 5 7 0xaf9265ac931bc9918a2844a9aa0bd1a561036926264c7)
(br 52
(ke 5 10 0x62c9d0ab11e13e5e8558ac91ee889ab16c0939352644ac93a488d516b09d51d61)
(br 72
(br 99
(ke 5 7 0x4985315f17b24c9fad66acad97e4cc9f8f60be5b88f)
(br 176
(ke 2 2 0x2645e89d)
(br 169
(ke 3 3 0x11ecca222645dd59)
(ke 5 10 0x13e2fc0ceac89d93f2ee888933064cc9f62c4c93a13362c8f16b0ab055a66ac8722665b8c0a6a24d37))))
(ke 4 5 0xc1a762d6998af97f52ca186a8c097f62d47)))))
(br 106
(br 92
(br 70
(ke 5 9 0x13315e26651cd7b3e614c58c5ad639aee1471cd6108f15e5fca1a9617f67c97)
(ke 5 4 0x998af5c45a899ad28e9261e44caca5ec315332543d))
(br 156
(br 122
(ke 4 5 0x6849d4846b2ee24c6d1854cc56cc7)
(ke 5 7 0x24c578b1057b06126d58b4ab633e998d216a5ed853222bd830af24c614bba6631d59))
(br 76
(ke 5 7 0x5fd7f15e498c2a960d6356beaee0da274c75646a561)
(br 172
(ke 5 8 0x116254595dc469fe21c892cabb97b314791335f42bc999262861832bd9d52c2844a84a8da274c7)
(br 180
(br 142
(ke 3 4 0x24ca59330d0a7ec193b)
(br 122
(ke 5 9 0x16b1165dccf8af96252d8308912a275bf06d56c5ad33)
(ke 5 6 0x5acbea966fc5ac6914b56c54cafa66d48bb8cfb066856d)))
(ke 1 0 0x133))))))
(br 104
(br 172
(br 200
(ke 4 5 0x11a2142159926e54c214c7)
(ke 5 8 0x33a13b33ad796950cff2a6c1835e7f9696749bafe0da09a1b44896921467c23c4fa662feb491a31d99))
(br 180
(ke 5 7 0x2c267c50d711115dc60cd0abe34244565055ae227e638d088d2e4b0ad62e259553)
(br 140
(ke 4 5 0x1b511234428bd27ec09432a664499)
(br 92
(ke 5 6 0xc723a4cc751712d4a3ae2242d0ae2684b5b022969985c5336648d)
(br 212
(ke 5 8 0x386a3863aca4cc990d218ed089d86b4d0b86a39535841b571)
(ke 5 6 0x15367c6d3143687f90a999772a64296531c2e24291203fc9167c605332648d))))))
(br 98
(br 54
(br 72
(ke 5 7 0x2869c99954c1ccbfab20e69b8f65ac9c85cc935645657f31c1443021a4455649d0aca6a0e48f)
(br 172
(ke 4 6 0x21c579262884a87223467c69)
(ke 5 7 0x2c40e64793a17d6a53952c4397f604ff0ff27c1a4c091e3024e8aa1a15a56d)))
(br 142
(br 99
(ke 5 7 0x17f332bfb86a395b5a4c097f15b5c4b2a7e2fea5933)
(br 153
(ke 3 3 0xcc96d5dc5dd8b)
(br 90
(ke 4 6 0x3fc39a8e2e5612e25a460559)
(ke 5 7 0xb90511269f8b24e85c91a3063498b60451d613421834fcadad22ee50d5908f099274564b952c91))))
(br 38
(br 72
(br 172
(ke 5 5 0x306bbaeec1b3a1655dd9917d19d59499ad218e4dda1)
(ke 5 6 0xd488f1fe484991ab30656c99a7215b2ca4cda913b5b569))
(ke 5 7 0xb68de1cc4e83c9322bc46ab21712741244eaf65b42756909d56469))
(br 70
(br 72
(ke 5 7 0x3b93f13e3fc998e62987f8a22c23c8e626a5c89d1ac56469)
(br 172
(ke 4 6 0x7910e2cad0979604cc97f2e460467d7b14b5a469)
(br 182
(ke 3 5 0x17b6045e4b52d21a4b9)
(br 92
(br 52
(ke 3 2 0x1351cc4ccaf)
(ke 5 7 0x12e08f16e2669a8a2398bbaee49a964d4b50a5b42b48cca662983585784cc8f1475fc7314c6f))
(ke 3 2 0x1a94cc58569)))))
(br 52
(ke 4 5 0x3fc7b4cc478c08d2ab248969)
(br 72
(ke 4 3 0x1547b11473144671145907314559)
(ke 5 7 0x1262c8511541cc9906f06b06b25427c831442643789913e228ee08a14473164b9)))))))
(br 153
(ke 5 6 0x1b74dd7b16b1ec3fd8b17721c7f87b57da717b1fe5b8a58bf2d662c8f)
(br 163
(br 169
(ke 2 2 0x1622648f)
(br 189
(ke 2 1 0xbf56d7f)
(br 181
(ke 3 4 0xb7594d4932e18b9)
(br 217
(ke 5 7 0xbec5b562e4ac9c30e1b52564995fc584c591e3161ccb7)
(ke 5 8 0x2e4bf8c08e6475991ecbc85a93a2c45585fd3f18b57cb7)))))
(br 169
(ke 3 4 0x126438b92b64796b)
(br 185
(ke 5 8 0xf656c508911724389f94b24c5955b5fc26ed58d5a7e1fead96e2b64fd6b)
(br 217
(ke 5 10 0xda7f8cfad6b898b2fe594bb84995b5ad3f26a2ee5fc4fd6b4dc5fc6fd6b56469d4b)
(ke 5 6 0x5eca5aca3fc9a97d56c2d2b28c2a723161629e9596fd6b15b2f657dab))))))))))
(br 153
(br 167
(ke 5 6 0x5ec23d8319716e50b06d389a8c0b4e2dd8b18130662cc518316962d43)
(ke 5 7 0x1530b596e5ad772fdcf0c198b73caf0af142578c55ac4f9436fc5ac478629732d6ac9390d150cff))
(br 161
(br 165
(ke 4 4 0x179685735a56511d222c18bf8ccb0633d59)
(ke 5 10 0xc397f444ac8ff60c60d790b551c49b9e30e51cbc8850850c3b42a384299e21b8611e0e6629620c52c57b))
(br 185
(br 98
(ke 4 5 0x589061a424c873fc4991d0773dc73052c8d1dcb9)
(ke 5 7 0x688b904f8c72fcd79ea21c6bd8b3446b0cf5e43645dc6cb5e29622ccf2f215b19e298b731ca1))
(br 169
(br 98
(ke 3 4 0xac96b1721a45ac73)
(br 71
(ke 5 8 0xbe9472f2909690f518348451cad89099e459221de3d54b1792e465c87)
(ke 5 8 0x33c6b29e3bc33a9e3bc564cf2843bd6b05088719cbf18b2e42e579)))
(br 57
(br 188
(ke 3 4 0xff29613e3bcb531547)
(ke 5 8 0x1de62c28e3d58b3442449089d2857731651d775fca78a3ac22c4a5853d1d274c5))
(ke 5 7 0x5ca8e908565472444e851ccf3d4314689261593454b))))))))))))
(br 108
(br 159
(br 155
(br 181
(br 93
(ke 4 5 0x191342132c08e12cdb70eb8bf24da3)
(ke 5 8 0x4c85b6cc26d8b19e358c498556dc32cc1bc166679060b64d8ce9812dcf30f30b655893))
(br 175
(ke 5 6 0x24d73312799811266ad9d07d0be3f862d732ec62c1adab2ccb7)
(ke 5 6 0xd582ecb76045cc9316e5cd7f1811e95fcf3594093166d9afe5dd89)))
(br 89
(br 176
(br 163
(ke 4 7 0xc59a1322614c09872ee18770d6b)
(ke 5 8 0x2b60bb35688aee352b98b9b5a6245cad238eb9987684bb05f0c5ae6d69a6316232ad9bf70d6b))
(br 197
(br 191
(ke 4 5 0x176c696b6246451160c5a57718332260547)
(br 193
(ke 4 6 0xf62dd813426241aa2e4bb5a5af)
(br 187
(ke 3 5 0x16b07b2d65d94777db3)
(br 181
(br 227
(ke 5 8 0xd6991067bced081acd36fc5a4f718739e4356910d60435591634378c72ec64547)
(ke 4 5 0x24cd3634428c709126cbb))
(ke 4 6 0x6cdbb05f2dd5f06ad5f605a715f6242dd47)))))
(br 134
(br 196
(ke 5 8 0x30a69d7f30e322b58bfaee57c5b4bf9721f470b862fe578c39af2ed83)
(br 192
(ke 5 8 0x2e65dc2e6b5b42594222684855ccbf97717f6aca58f6051274508912ddb31a71a71ec2ecd0ad62dd83)
(br 156
(ke 4 5 0xaf9876841f59131a60d6b)
(br 193
(ke 5 8 0x850fa2544c8e892288b322e65a4b687d6846ccde9d12da38591)
(ke 5 7 0xb75cd6518d322bf8bfa8e2d2af8b997f5dc6642cad4b1a2d2d08d0b0e2ca0fa61da16456b)))))
(br 204
(br 92
(ke 5 9 0x1692ee61c51cbbada1b34749d8ecb6e70da15acb2ae61735949d9890b99063156b56c5cdaf1470af4457f)
(br 85
(ke 5 6 0xc1b86214e1ad660c9b17f34c254628d33842e6bb98318151d4b)
(br 78
(ke 3 5 0x177444c48fa47451c91)
(br 64
(ke 4 5 0x62b7a5b47d1c21c22eea39651695acc7)
(ke 5 7 0x4ab4eb58b5afe296bb8bb8e1342595730d09891323e91d0da2243c92a2845ac99384d5)))))
(br 211
(br 92
(ke 4 8 0x2961656cd85356c0abe2bec38c0b5e2d64757f)
(ke 5 9 0x6457f594af8c2991342385651875dcaf91d624d50bfaee4e89c8c71b36056b14b17f34cab))
(ke 5 8 0x1a12d657c51cb5b2260c7d33a2e4342c1a3a172b28c1abeb485ad5b19d19135ed88e160d89))))))
(br 78
(br 105
(ke 4 6 0x16ea393624c5583b96e2bd6b0b72d651d5f)
(ke 5 7 0x2d607b296b99562d6a18a10fa638b90ab15e6285085c8be5b8c199934e5845fdab26cf3))
(br 45
(br 161
(ke 4 4 0x2ecb92bc55ad616574583)
(ke 5 7 0xcd8b715620d6b09f2ddbb34c15e2dd99156584f30558b96642ad8b0bb43583))
(ke 5 8 0x14316930ec896908369ccc98b60cbb0639722ac20caf16e79861d652fe57cb58b592a314d3)))))
(br 103
(br 123
(br 105
(ke 4 4 0x3e91e5ac8f10a4d95626c20c9518b25cb9)
(br 89
(ke 5 9 0x33ea395928ed59392b6c18a3aee286b98d388f08f5dcc1a9616a2156b)
(ke 4 7 0x8f12627c5784a9065c8a396126c52cab)))
(br 105
(br 92
(br 89
(ke 4 6 0x890671a42e86f21495014d8b2148f02f90a23c91)
(br 94
(ke 4 4 0x489351ac971362549092e2148f)
(ke 5 7 0x91135255bb02292a5aca3b163e90d694254b5a4228651c5a84a8ab23a434850af19725c25c8f1f579)))
(br 90
(ke 3 3 0xfa23c4a889)
(br 94
(ke 5 7 0x4783787d10a18b1f5891121f491354b09360d52cc95)
(ke 5 7 0x13e23c26c214b30c72bd472cd590b35cc0de59ad66a851cb59665583e8ab23c95))))
(br 87
(br 121
(ke 4 7 0x9b147296c58638fa5084f9722964ab32296b094f)
(br 106
(ke 5 6 0x9b0fa2ac26c52cab50c26c4a9262544d9022863e84087d284b3)
(ke 5 6 0x1361565a8b097a1862965985ca86888868811865dd572d650c950b32f4e9)))
(ke 5 8 0xe115630c1f4950bf14315651cb3244342b588a2e66bcb350c3169aaa61662ad471a51732ca5987d4f4b9))))
(br 173
(br 105
(br 89
(ke 5 6 0x2d62ca4c91e9cad611ea3afe1655fca38b9aa64f90f)
(br 75
(ke 3 4 0x51cbf8a3aca4ec69d53)
(ke 5 6 0x9f18aa998a4f9862d49d23c558d397908f5ac5aca3afe4d8ab1aace8b296b434bf84a89f3a489)))
(br 123
(ke 4 6 0x1af5cc28ed9972bf8b293517f51c9f09b2fcb3)
(br 78
(br 97
(ke 5 9 0xfe26aa593b2a6444b58d09334d59f296478664672fc54d4f)
(br 89
(br 135
(ke 1 0 0x153)
(br 95
(ke 4 5 0x5ba324cc910a3922c091d)
(ke 5 7 0x1355dc4cd791875ac60cb58b08d2b86332c1a8e4d57f05c98a2e59919c478a3afe08f26a628b761c9f)))
(ke 2 2 0x29e4d8bf)))
(br 60
(br 204
(ke 5 11 0x5e49b9421865c81ec9db4e444b930230c69c9116b1f47091e59b3e2964f50f14b1ad0b360d470c54d57f)
(ke 5 7 0x165434d39a151c9aac25985d851d612cc9317954c0c35dd611612ccd097967c8f15353dab))
(br 97
(ke 2 2 0x2cc5f97f)
(br 195
(ke 5 8 0x2f2b996121a48851c9160426c628d211e5fcb909930651c629a11f4b30314b369d53)
(br 93
(ke 4 6 0x54c5f8204c527d9f35e5c97f)
(ke 5 9 0x9f19f1f46d0fa2e467c8f21e434910b95fc6bc2e50f1475fcab05598a33e5fcb916e2fc9b))))))))
(br 89
(br 208
(br 161
(ke 5 7 0xb98f330635edf9c75aca39af61caf11e0ccab2b997b30661d0f)
(br 163
(br 176
(ke 5 8 0x6bd770951e6df96b2bd8b1af15ec185c8af61c316cf98330e4f8bf)
(br 197
(ke 4 4 0x11e5ad9f3564a847b0eaf85b88f1ab3cdaf)
(ke 5 8 0xc898718330a5ac5e5872dacc9af2bebc98517909b2dd87185179332c1aee15ebd8c89995ad0d)))
(br 157
(ke 5 7 0x15e6bd833326bd8360ce15cd0d316c38d313736630ec1b562be61c5f89b87b2bcbb)
(br 155
(ke 5 6 0x798d5b664cd772961bf674c8ad61e657c7b8af5cd59)
(br 154
(ke 4 5 0x316316bb8f362cb698757c52d73)
(ke 5 7 0xceabe1eed58f75e4c5b064782750f08f57da71df18b1ee60c8f3cd4b0d3a965ad33))))))
(br 180
(br 172
(ke 5 8 0x579652ec645830a5b0650d0d1ee055afea593b27acc860d994cc67d53)
(br 169
(ke 4 5 0x33e498bba6619f6658319f5ac2ed87)
(br 181
(ke 5 10 0x18318323d7f0bb3069d8578bf5946757f33ec59a92c23165c9814f4584b2886b129c933)
(ke 5 7 0xc18af6cd7f30eb28b298918b4457716516e9d849849b8a44469888b0e2dd5f))))
(br 194
(br 78
(br 172
(br 74
(ke 4 7 0x1991ecb59a726ebb89b1263384d9e60f22448f)
(br 52
(ke 3 4 0x1aa4dca38be1e626c93)
(ke 5 9 0xaf94b694d5ae651c51d7f30626eb595310f26616e5f9561470b74ddbf27a3543d)))
(br 196
(ke 3 5 0x2e4af899ad62448e8b7)
(br 181
(ke 3 3 0x1a917228ec091d)
(ke 5 8 0x4cd5f0b74ec2e5f3296e89332bea3874469122c189d8cc98b51c8ca3a1723cca385c94723d53))))
(br 94
(ke 5 8 0x6a8b910252c4ed612a61a63dcb71812c2a387b89b9f654d59)
(br 87
(br 181
(ke 4 5 0xc59ee4cc6aa6e26ecc961)
(ke 5 7 0x1332be306a5860d3b296dd9b32b25dd370c1ab2a5afe17f434b098b1af1992c2bfb06a38564a39aa584f3))
(br 105
(ke 5 7 0xc3aa621eb994714757c51d6b1532be5ac9513d2be51d7f)
(br 123
(ke 3 4 0x2eb164ccb52e42d4bf)
(br 195
(ke 5 8 0xb589da1a664c5a8e136a9b8a37e4f4a3abe1f351ca98bb744664bc99112260565)
(br 60
(ke 5 6 0xbf9c24a84f90f14727a2557f56452ca391d2fea39652a62fe4cd5923dab)
(ke 4 7 0x6fc4a9335cca3b3e12a2fdaf15343c51d7f))))))))
(br 195
(br 121
(ke 3 4 0xa59530af51c4f95f)
(ke 5 8 0x4d4d98a651c51c8f0f728e5b97923ccc8cc96e69cb0b06181584b9ad62f223cd59470bf5ad53))
(br 123
(ke 5 7 0x5ac67c60d0d1ab6646ac8f35e2bda562d470c1afea582d6c0a7a52d73)
(br 87
(ke 5 9 0x1769b862a96bf86ad4b1ec52c8f08f316998f30bb3326fd6b1992c226635edfb16179332c19b35fd47)
(br 78
(br 213
(ke 5 8 0x4dd5933aacb16cfa6a9991e51c4dcb71af1bc2b24786648f51d7f13b0b74dc6653317f51cbf)
(br 204
(ke 4 4 0x9d97f60ca3ae62fc6750f08f6bd33)
(ke 5 8 0x2a6ce9612fe4f5a514b5e44f5811836f46fd8d1ac604c48deaf235ec5a6637a604ce85e57f69547)))
(br 60
(br 213
(ke 5 5 0x9daa6999351af51c1bd6123d9951c6cd375fc4444798108f5655f)
(ke 5 7 0x51d8317f5fc5d9332549f1330aca96c191e11ed785fd4b26a17f60d5918354d0f))
(ke 5 8 0x1b3183694cf89f67c952ecd589ea66b985f8d5a8e4cdaf13d5fc4f50f)))))))))
(br 180
(br 188
(ke 5 8 0x13b21a9d89d2ca2542dad0972cc8a593b3dc60c4cd771a108f67d3b2be4b953)
(br 221
(br 75
(ke 5 6 0x2ee4ec2ed5f2a634257d830d113a888578d30c554c868c197f66559)
(br 68
(ke 5 8 0x27cbb34c2b24f97212a618699563064cca997e0f65782bc4e8d32ac998c30d52ecb7)
(ke 5 7 0x6390d19918a579e64f85795615919960cc51991f65c93a09f664558c196b2ec950af17e2acf7)))
(br 78
(br 75
(ke 4 5 0x1832ee5b9834eca99111971574343155315360d59)
(br 68
(ke 5 7 0x685995648f2226184d97e04d9aaac8852ac17a47830c8f2e4d30c31ee1592ad8326634cb7)
(br 123
(ke 4 5 0x62a762feb5886ab2578b7)
(ke 5 5 0x15655b163166395650c61a1a2d6434b918a578c309b2dc1fc61ab24ec952e599))))
(br 176
(ke 3 2 0x2dad09726a56b)
(br 134
(ke 4 4 0x23a684bb9891991a66856b)
(br 197
(ke 5 6 0xc49a64d9892bc6386a96d684c196b276f48b6b425c97f50ca597727653cab)
(ke 5 8 0x4cc634d09a665cc182acaf17eac9a12542acc52e65dd592d6286c193b3545fc2242d2e599)))))))
(br 187
(br 75
(br 121
(ke 5 6 0x52c88b3255a96ac9390b74ec6bd5334ad59365848f6bcaf18e2ad47)
(br 153
(ke 5 9 0x34e61869cc32748f6ac21e61b3221e5d8879563dc62caf)
(ke 5 6 0x57ca98a9b2e618ab0c3aa65d8b92eca984798621e558a58c35fd83)))
(br 97
(ke 5 9 0x12acc83f9612669a91e1974355910d4444c8b72742964ed0d1561a2cc85b9974dcaf)
(br 125
(ke 4 4 0x156b997e27cbb15e15e2ad33)
(br 169
(ke 2 2 0x1e4c38ab)
(br 153
(ke 4 4 0x5c8af274579af18962cab)
(ke 5 5 0xb73dc5b8e62b2a5b061832dc835ccc393726c4a89f1e4c3a7652c990fa2f5732bcbb))))))
(br 77
(ke 5 9 0x34d7f29ed396527651c7995f0cc94b5fcaf94f60c62d53)
(br 169
(ke 3 2 0x16d5f5e430c9d)
(br 92
(br 193
(ke 3 5 0x4757f2be0e45b919)
(ke 5 8 0xa793aa5ab2336d193b2be34266cc5869926a382ad4731266cafa6628e5fc67d3b14757cf3))
(ke 5 7 0x5091d12a5d8b717a34c910cc961254c311d09d15e2555909d60ce9))))))))))
(br 105
(br 159
(br 90
(br 163
(ke 3 2 0x161264274e9)
(br 91
(ke 3 3 0x3d45db1a56ce9)
(br 181
(br 178
(ke 2 1 0x599a7)
(br 158
(ke 4 4 0x56cb0b125a4624990bb3a58b)
(br 198
(ke 5 8 0x445ad604b0842ae2264161265ad6a4604b89692e4172429c310d585891a91723d539)
(ke 3 4 0x8530a9cb4e35426561))))
(ke 3 3 0x1110f357d4318e35565))))
(br 156
(br 175
(ke 3 2 0xc6ad2c3973)
(br 181
(ke 5 7 0x5e8c718a3865fcb31666a85c9d21228684289d31c352d098ac685989b2c243569)
(ke 4 5 0x56cb7674ad98716eb297f)))
(br 78
(br 163
(ke 4 5 0x4f8b59912e2e18d52c4628bd0c72e59f)
(br 175
(ke 4 6 0x16e21ab4b7e2dd0d31634e5d8c75ac35493)
(br 157
(ke 5 8 0x2e61eec599130eb4861d69302ad85d858ab6cf8264c56356b)
(br 181
(br 173
(ke 5 6 0x354589aa62ac2435690e9059a3a6ab1a1c369c6a90d24416274899173604c7)
(br 99
(ke 2 2 0x68c49991)
(br 198
(ke 4 6 0x93604b32e4588628b92ec132629ee18a2ccd5)
(ke 5 8 0x1662f4604b11712e58b3862cc44ad21aa58835458ad27489905b8d52ec9105d8f716e24d692e5a1))))
(ke 4 4 0x634b730edf85a4b756c56cc7)))))
(br 91
(ke 5 8 0xe9224bb4347485b1561d25d8be13e598689260ee2cd47)
(br 163
(ke 4 5 0x1568c857b323a43d4225a52e46cc7485c8c75acb3)
(br 181
(br 106
(ke 4 6 0x26c3b858b1a594bb07a9366795b)
(br 173
(ke 4 7 0x18a10a5cb32584639663a43a50d)
(br 198
(ke 5 6 0x176e19725d9661662ecab1611721768696210a3d4629261722accf)
(ke 5 6 0x10d1d2172b492670cb49650f534a2ccc76fc2f412a429722accf))))
(ke 3 3 0x1a74457f5943cd5f)))))))
(br 103
(br 90
(br 92
(br 89
(ke 4 5 0x7d2ac3548d12a24417485)
(br 85
(ke 2 1 0x23c95)
(br 73
(ke 5 7 0x8525405111a3382e90a4a8d618e18ead87a90a2c8b48b5b02288628f515457c612548f)
(ke 5 11 0x53c428d616b09eb5eaf83782a91a7a9212f22d6c08bac58d614762c530a3b163191e2bc95))))
(ke 5 6 0x479392cc2556b4e4592be59ab2479222c41262fa558bd23c2ac5989135489))
(br 144
(br 88
(ke 2 1 0x244d5)
(br 94
(ke 5 5 0xd620c26cb294b2245aca386ab2e6bc8f5f42e46a88f68491)
(ke 5 6 0x26cd51562cc4792211a1844884884882e92e4a88d23cb9)))
(br 92
(br 72
(br 94
(br 46
(ke 4 4 0x21c6b1362d623cb30625a125543)
(ke 5 8 0xb598b28e50caf11e10e4643195b13520c9704506f354429362d619cb3))
(ke 5 8 0x4285d06f28e1063eb169aabe2ac418ba4a82862e92a4d8338748ba5987a89b1662ac8f))
(ke 4 4 0x16b65c5ad8d2f22f263573))
(br 72
(br 106
(br 71
(ke 4 6 0x16b51cb58d256c9b2f45f4c5)
(ke 5 9 0x8b14327c559622ac358d29d21622bc55a862b2a396b25462cce85a4bd0bd3d54326c2cab497d272564c5))
(ke 5 9 0x2d62d2c591e2bc166639622ac26c2c2a38e8a322cd7d2c2448b296b5a465d391531975f55923cbd))
(ke 0 0 0x0)))))
(br 173
(br 135
(ke 4 4 0x139594b58b5aa613d6ccb3)
(br 167
(br 78
(ke 5 4 0xcb54c972a6beafa5fc2e4c54d57f2e48f3022dd47)
(ke 5 9 0x55d7d2ca3121d25ca6a51c694d521a5f58910e478e921a449613022a6595692d44d539))
(br 79
(br 90
(ke 4 5 0x88874a6a51c4f45e5c32fa59a8e4e57f)
(br 72
(ke 5 5 0x3144e50d09b3a45fc628b723c9c9562745b97d3664e57f23cb3)
(ke 5 8 0x5fc59aa64ecbf91d0b151ce908f2f41323e97f3149d)))
(br 71
(br 191
(ke 5 8 0x5944e9791712fa5aa8e2f24d59b1354e451c9cad62ca4d45853d16151db3)
(br 90
(ke 5 7 0xd49692e211270889184266599225a5890b360469d79)
(ke 5 6 0x3144c8e12cc5e547604b93146a93a2d234e489810b95e4bd)))
(ke 5 9 0x1390264b34e56b1811613025a966d48e93325e5471391662c29e82cd6151db3)))))
(br 180
(br 75
(br 153
(ke 4 4 0x6bd5315919754d4f222a997d19b6bd5f)
(ke 5 7 0xc5a7a2bea59430afb5e2aecfa76316a98888d78a9a9e5fd9b1531534e57d65c33661d432964ecf7))
(br 89
(br 153
(ke 1 0 0x1af)
(br 123
(ke 4 6 0x2ca2e58b4f49cad64794b)
(br 93
(ke 5 9 0x50c5f45f4cb57c445af13ea994b2bec58a1ae62724f457ad616550c9c8ac8b14f57f)
(ke 4 5 0x16e9e96b0af34a6657f5ad43))))
(br 203
(br 169
(ke 4 4 0x13e4198b564bea66a78ce8e91af62cef)
(br 181
(ke 4 5 0x21e4795ea185cb321aa23d0f50d8b05c8b550d0d)
(ke 5 8 0x664868d0afab29892221a23866a8d9b32296beab22fa11ed08a5a22c58a786955950d71)))
(br 153
(ke 4 6 0x6a97d66c5f5712fac6aa65cc634b8b162be62d6b)
(br 123
(ke 3 2 0x23ca799d5ad7f)
(br 93
(ke 5 8 0x5a8ab21a27427c27d655ada150c9d8da32267417d8b35eaf9aa1962b26a97d16e5e8b9)
(br 78
(ke 3 3 0xbd0bd214af96b2e4b7)
(ke 5 6 0x5c8d516e16e888b72d6a19562fa172c585a9aa584930910b535424cb914b3450d))))))))
(br 194
(br 89
(ke 5 8 0xd3a765f53b266af8afafa69d33356a9847868499afaafa965fc27abfad616b57cd7847b3e5fd47)
(br 116
(ke 4 4 0x4889521cbc92a588da172638af99d4cc9d)
(br 88
(ke 3 3 0xa39321726a90d)
(br 94
(br 188
(ke 3 3 0x8f67cb908f57c9d)
(ke 5 7 0x891ac2b2c091e1322dc31c9991e5c93311ebe8ceab22dc5647aa8e4885644e95323d39))
(ke 5 6 0xa592a4eca382663c9725d8af2555f434b908f2dc9108f274d5)))))
(br 175
(ke 4 7 0x3556b2d6d99732e4bb08f6ac62d471a71795f533)
(ke 5 7 0x14313b67c8f286c58c5a960bb43c4ecaf13b67d730c5a8e2bd6b)))))))
(br 123
(br 90
(br 180
(br 104
(ke 4 7 0x99b162e4869615ac3cc7faca19643559)
(br 106
(ke 5 8 0x9d94b29e30ea191d266093286448d283eaca6747926c224bf14308926c52cb28af24c62cf30814ccb9)
(br 92
(ke 4 6 0x6592e62ab232c9f8a591e598bf04095952ccf)
(br 68
(ke 4 3 0x2cc8f17d32ccb32d430cf2ccbd)
(ke 5 10 0xfa2fa31559050d6b13f5c447ad65993b2ca102be85f4b31333fd59314790c50cf32cb1)))))
(br 172
(br 103
(ke 5 6 0xf32e5835ac659262964dd731432e65d85acb921a2e69b9661832ccab)
(ke 5 7 0x14b2666a86a9e62cc708a38c53fc658d54cc69d4b14b5f577))
(br 196
(br 68
(ke 4 5 0x30667a8632c2d66aa662862866796613f24cd1)
(br 103
(ke 4 4 0xa1a96c192659859ad60de24cf3)
(ke 5 5 0x5999650ccb4dd4332cb326455a7e499264b972196ad9aa0f34fcd1)))
(br 188
(ke 5 7 0x1470a5996bb82e4bf56c4d5832cd331e6a393b060ccfa8e59ab66285f54b0f351ccf)
(br 212
(br 68
(ke 3 4 0xcb1a2354b0899)
(br 60
(ke 4 6 0x5c48f1963447096613f17d0c551cb360499)
(br 192
(ke 5 5 0x4ecb5966a399e1e69fae214b2cce10a388f32ca39664fc2cd3331499)
(ke 5 6 0x62d3f177484b310a28e908f333c24cb98f358438499))))
(ke 4 4 0x97068a8e59a8e60451d710bb5accf))))))
(br 144
(br 103
(ke 4 7 0xaf3ccb5a8e09b15ea3b064dca78d585acd52ed43)
(br 89
(ke 5 9 0x17f18b0852bcc5af211eb097f314344bf0ff32d4726e15e5fd43)
(br 194
(ke 3 3 0xab2e45d8cb)
(br 104
(ke 1 0 0x97)
(br 180
(ke 5 7 0x29e658bf0bf2554360d3b13b25c4355931425c449332865e84b96216e1434eca79aa32cb9)
(ke 3 3 0x5e53b1aa2b231547))))))
(br 78
(br 106
(br 153
(ke 3 4 0x53c578b714f32c224bf)
(br 180
(ke 5 7 0x368793149b18a3ec53ccb50c32c684730cb176a1ae60bb17e408c59620da659260c52bcf3)
(ke 5 7 0x60ca193b2d6382bba721e624ca1b12368c4af618a5ed59)))
(br 98
(br 89
(br 153
(ke 3 5 0x60cb9aee62cb595b)
(br 76
(ke 3 3 0x5fcb91fe2d64758d)
(br 64
(ke 4 5 0x1feacaf61feb48c688ead29f8bf0bd9691ecaf)
(ke 5 6 0x2b24f82d8732dc2d62d91e2d67f9352343fc9f96e56479))))
(br 54
(ke 4 6 0x26d431694cc47855ab21fe658f3)
(br 61
(ke 5 7 0x7fa6620cab176ad93f039902b484ecb89595a44fcbb50c4fcf3)
(ke 4 5 0x136ad9772ac658e630641860d6950c97))))
(ke 4 5 0xb997e53d332865e8b5a7a51c2f5433fcb3)))
(br 66
(ke 3 3 0x36976708bd)
(br 75
(ke 5 6 0x684d51595a5433066286a85e9960ab60cc50c52c46d17717d31533)
(br 60
(ke 5 6 0x13f1725a4448cb2ec4fc5985ac4355917d1b5692bcc5)
(ke 5 7 0x19e2ec658bd15e2ccbb266559022b2508b13145a45fae6b58fb26c5fcc512616926d432ecd5)))))))
(br 135
(br 90
(br 173
(ke 5 7 0x15309d4ccbc9810b316b54cc48e95f4bc96152d751390bb54d87)
(br 187
(br 195
(ke 2 2 0x18354cb3)
(br 87
(ke 4 5 0x33c59a96c1859a6626c4ccab)
(ke 5 8 0x17332c618a992e17655af2ce9712b24e5331bd60cb30c5a6633c266a5b2e59575)))
(br 194
(ke 5 9 0x1662b26598b30659859a6608f2cd536f41392cc999aa30caf1b30b357cb5953306ba89c94b33c54d87)
(ke 4 6 0x1725654b5649e9532f245b7a2962ccaf))))
(br 99
(br 103
(ke 3 3 0x1530f665c8b5ac5acaf)
(br 89
(br 169
(ke 3 4 0x35ebba662eda7)
(ke 5 9 0x1aa0b9b3233ad3a66ba9221261ec1ed3313323c9d2fea580e95dd332745cd5f4f45dc2ee9c97f5955b))
(br 75
(ke 5 10 0x1392dc6293abb8bb9a75eca795f4cc4cc932b60bb69d53)
(ke 5 6 0x22cba9654e428447aa62a64e85ad3956c56d4b5cc12a4e8bd09d2b62bcb94cc7b))))
(br 93
(br 78
(br 106
(br 98
(ke 3 3 0x153286368b3)
(br 74
(ke 4 6 0xb89d25ac4988eb48a5ab20f6598b7)
(ke 5 8 0x2b650c1f49707b12e2ee99ab219d5654b17d50ca9912748c48bb95f52c9c9531770fa32d5908150cb3)))
(ke 5 7 0x4f8498be59aa66596654c975a454d5b31452cad9620599ea2b67f9965e8c3))
(br 156
(br 103
(ke 4 6 0x204855d42a6509c20853a4b11752f42ccd5)
(br 106
(ke 5 5 0xb92bcad81a4af2cc25d532ee598b296b56d990b596556c5cc5f5432cd87)
(ke 5 9 0xa9aa6598a9ab61b4c50910852e4e915f2c42cc6597a30c54ce1)))
(br 66
(ke 3 4 0x1d2588ba9722f4cf)
(ke 5 7 0xcb0af0579663c9aa159355430bd18aba86292e2cc61a961990eea59aa16b354c38b350c2e450cd533c91))))
(br 85
(ke 4 5 0x2eea596b14b29e998cf0489a233d43)
(br 103
(ke 3 4 0x52c9cabe59943)
(br 89
(br 98
(ke 3 3 0x9d11e12274939)
(ke 5 9 0xc1b1aa18aca9627a31aa197f1ac49a964e860d5f2ee99850c9134460c28652c998f26a9721aa5e8c3))
(ke 3 4 0x6292e0f26291e27569)))))))
(br 99
(br 78
(br 159
(br 89
(br 92
(ke 5 8 0x3d8c596e2dc4ab42b58b9ab65dc316b5a8e2b6c4971)
(ke 5 7 0x244b13a45ac8e856d393d4d50910570aa1f49933a62d5f28e5ac810b55c4c5))
(br 121
(ke 5 8 0x16b5ace9171284bbb7e171302af9776aca3825cb728e24cb915f1815ac57dab17f51cc5)
(ke 4 6 0x5d98a3a45cad65ac5b98a2c4176b59aa2e493)))
(br 89
(br 106
(br 156
(ke 1 0 0x15b)
(br 76
(ke 3 3 0x15ebd9911f559)
(ke 5 7 0x5fd9d5fcb99851e426ca156456c62d330f515f5643ca7ab481542fc50936ac8ac95e474e9)))
(br 116
(br 88
(ke 3 2 0x51c8f244154b9)
(br 76
(ke 4 4 0xbec0989244624af15b0f61dcb9)
(ke 5 8 0x1022724897108133aac98a0452e25bb42228f21dc930b709323c6f15b15b1475c4450b49a55c4491ecb9)))
(br 92
(ke 5 8 0x7f8ee2c41447b0ea1bc4783796e15914b2e651da124c5b84c97f56cc5)
(br 90
(ke 4 6 0x174ada72629591e47b07a9026583147923c24499)
(br 98
(br 87
(ke 3 4 0x11ea593328e3c939)
(ke 5 7 0x991bca39967f84c91e3e89b0991331fe3d87f96e23c9109c8fa244264659533fc81))
(ke 3 3 0x13d266b4919))))))
(br 75
(br 173
(ke 4 5 0xff2ec55827ccb24c2faa788f54c26cc3)
(br 180
(ke 4 6 0x14b24c1f4ac8b954c589de3fca795f4cc2e4c3)
(br 97
(ke 1 0 0x7f)
(br 187
(ke 5 6 0xcb4d5530d58fea58f51725ecf351c2f6a395368c346d59af1563fd33)
(ke 4 5 0x3cc565532be1263cd47564a395f29e3fd33)))))
(br 61
(br 97
(ke 2 2 0x1ac7d88f)
(br 121
(ke 3 4 0xac9731335dcaf94f)
(br 180
(ke 5 7 0xcb14b0cb2ecd518a18a47879159315bd0c5665330c520c20c20cbb1994ccb9)
(ke 4 5 0xa5afa28eb896b18a62956a78ff4cc5fd73))))
(ke 5 9 0x20c2c4629263541f47f8354932fc4cd4f51c6294f1ea2f48332c1a91f47a996a984995323c26cc3)))))
(br 156
(br 159
(br 175
(ke 4 4 0xce9e619d2eda31722cccf16b2ed73)
(br 181
(br 121
(ke 2 1 0x1c35dd73)
(br 209
(ke 2 1 0x28493)
(ke 5 8 0x34256d9f05d90619f56cb296618a33e5fcb324db31a76259f2fead8910ac5b8cf284b315626dc3)))
(ke 3 2 0xadb66b9977)))
(br 87
(ke 5 5 0x2043c8b937a2665acb30bb9e6c29911160c53cd975accf)
(br 69
(br 204
(ke 5 5 0xcf2cd732d60cf5ccc5165285535cc2856b3855b165132284d5)
(br 186
(ke 5 7 0x678e9564a133cbd16616a284589363a4508b32455b0b9b2e19b2a63eab6628196adaa65acf5)
(br 98
(ke 3 3 0x5ccbcafabe99ecb95b)
(ke 5 9 0x25cad902214354cf54c1b5732d610a708b30c49793855b2841663e95b0f2214b1))))
(br 60
(ke 5 6 0x132bf94212e5cab62b66289aab65657f1772fe7f9661773146855b0b53d575)
(ke 5 8 0x284e9091594999732d654d5b06d0a13cc5d99e5e81bd2047d1423685989a96b56c23ccf244c5)))))
(br 144
(br 186
(ke 5 6 0x30cbd23228e2ecb9366565ab0a3b16999372cc266c59a317754c97)
(br 87
(ke 5 7 0x3c8b90c333d4b1e6a58a5afe5ac5dd332cca78bf8cf0bf966bb83e8bd3cd47)
(br 60
(ke 4 7 0x26e51c7f8a391e17752ca3afed596629653d69)
(ke 5 7 0xb5ab22be6842cd193144a881232de99e099355850629022c569))))
(br 72
(br 159
(br 121
(ke 5 6 0x932ca296bb82cdbf5ac3a453cb91732cccf26ec09731895fc2dc665115ddab1810b958547)
(br 89
(br 91
(ke 2 1 0x771cc5f)
(br 185
(ke 4 6 0x33cb92ecc0b3eadad65dc35ab59655fc6855f)
(br 217
(br 61
(ke 4 5 0x6acb285dafe34eaf87483b98aa396b)
(ke 5 6 0x15b0c4aca1d2a3afe604c5162c09d218ab484985d893264b915b6256b))
(ke 4 6 0x19d5fccfab633d6b2ca1ad5fd47))))
(ke 5 8 0x1d25a45c97656c5acd58bbb42888b4aca0c0ad62dcbb57c2dcb29471730bb2641ecb95ac93)))
(br 87
(br 180
(ke 3 3 0x679e6a78c54cc5fcb3)
(ke 5 8 0x266c595f1335dcbd97f51c3cd4b0bb8bb8b351cf30e955c0b34dd5928eb599e1660b92ccd18f351d85))
(br 186
(br 173
(ke 5 5 0xc53125e98a5d97254c9bb127498ac0972172c48e92cc31519)
(br 103
(ke 4 6 0x1363ccbd1663a42cc30c7f2e431519)
(ke 5 7 0x4ccb554c57d4b315992e4b92f6d08bfab23a5470798d5aa64cd7725c2f585)))
(br 204
(br 89
(ke 3 4 0xd156cbf88b147594c5)
(ke 5 7 0x748d11aa2b66283154b5a4284628b9296bb95b0f351ca992e17613e998b95a479))
(br 60
(ke 5 7 0x26a5643d54729e10ea995b25c56c23c4dc47b42af8adafe3fcb3)
(ke 4 6 0x3d88f0d65a8b13cc3cd1933c26e678ad98923cb3))))))
(br 159
(br 121
(ke 4 6 0x5c4b089909962457cb59d2352a3969)
(br 89
(br 181
(ke 5 7 0x2d23c9812b65a4b297618d2e2594bb2b6b9862d69099635c3)
(ke 5 8 0x36612644470d475fcb98a38b92e2c0b662ee5c4e9099624b98595b35a47b))
(ke 4 6 0x5c4af9655a45a4b931216b0b8ad6749695cc73)))
(br 87
(br 89
(ke 5 6 0xa3902c28f2ac83c9d20ea51c0f4812e42045c479296b48a593d28e5dc99)
(ke 4 6 0x5ca664cc8f3cc40ad23d8c3))
(br 69
(br 180
(ke 4 7 0x33e33d4b2b6316b58bea662665954f15b2f22cd53)
(br 103
(ke 4 6 0x1661f4f31861aa5994234431481)
(ke 5 8 0x51cacb024cad67497909916b3a4931712f2a98a79860ff6bc5acc08e92fcb356c604ac86198126497)))
(br 186
(br 103
(ke 3 3 0x479e62ccb9)
(ke 5 6 0x17134628e79953132a38bb30a1892e22aa665984cb02624b89721c91e45aca3b02748a39655e55b))
(ke 5 7 0xac89906b2542555f0953fc67467d4723c2febc82cd472fac084cce90ff2fe599795c55b02657f2cd85)))))))))
(br 106
(br 103
(ke 3 2 0x59ab2a9ab22e543)
(br 89
(br 78
(ke 5 5 0x810f2684811391e47d07d265a92fa62450da105961559)
(ke 5 6 0x1fe126204af1b45fca18de57dab0acad62b2bf9432bc79))
(ke 5 9 0x614254408af1721fede8af1f47a84d922136348b925d69)))
(br 103
(ke 4 5 0x588cb54c6bd4326e5e8b9)
(br 98
(br 180
(ke 4 5 0x2c25b8b30b96f479684ac9712bc7b)
(ke 5 5 0x4ec30d4b2a613ea58b92e4af565771ec7f8f2d08face93a1395dd75264b3))
(ke 4 4 0x7f859b0a2be5e93a2e569))))))))))

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H3_R1_H1

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H3_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H3_R1.H1 := by
  intro c hex hav
  obtain ⟨s, hm, hr, hb⟩ := hex
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact cube0_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube1_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube2_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube3_ c (not_goal hav) (factMask hr) (factMask hb)
