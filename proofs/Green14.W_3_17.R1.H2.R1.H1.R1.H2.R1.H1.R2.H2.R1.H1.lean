import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1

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
private theorem cube0_ : ClosedState 279 (0x14080b00000000000000000000000000000000, 0xaeaa03400000000000000000000000000000000) :=
(br 159
(br 177
(br 109
(br 160
(br 126
(ke 5 7 0x13a5497e13a5384e9ae648b73d4b697515235c35d692f42f4d3)
(ke 5 7 0x2d2648b91752f4af96d2ec698b6952a28c78cdaf21956f5752742f539))
(br 140
(br 126
(ke 5 9 0x1522f4608c5474514b114e284d32be66c60c2f55b1a64d99a08916266b1228a528d7)
(ke 5 6 0x11d30451426cb937c66c8e9521a62f24d8b11bec5abe5cccd))
(br 105
(ke 4 8 0xcd17914e26cfd0df4745cb161be98ad20cd3f573)
(br 185
(ke 4 5 0x2be3f4628afad23f4a118a4c4bf)
(br 175
(ke 5 7 0x588c526c6287e9ae5f85a45c97ebc85d86aad2c585a4f525c2babc8c59d3614a1)
(ke 5 10 0x3363f428597705892622b6cd87a962548c49761fa6086f8549fa3049b2fc62497))))))
(br 102
(br 175
(br 197
(br 200
(ke 5 7 0x34c9b17615335c2d2b591e7185898363c528b49924d9be0d32ecb7)
(ke 5 8 0x3246995d60c529be4d8b695d35a598b70e31ad74cbb0439832ec458888c914a4d87896e6b4b5))
(ke 5 8 0x594cd8c4b565ac2d6d584db4665c3467886b962b59c632476976b6973))
(br 185
(ke 3 3 0x79ab638c34d8b)
(br 180
(ke 5 9 0x5b49b2fed587697666c6ac2fd9b5e465c325792d669835c9b16b1e23245b8df34d8b18919b60d5b)
(br 120
(ke 5 6 0x3595b176574d516e3249b2fc62c5ba8a354514f31c12c56b0fd324d3)
(ke 5 6 0x1793064d8648b156c354bc8df0459c637ccd9924db16698bf)))))
(br 88
(br 93
(br 113
(ke 5 9 0xa085a8b72d65a8bd35c52abe1ae698c90c91832dc97)
(br 120
(ke 4 8 0xa68da2745ab3e1a62d6afada2daa28a6ad26b8c9)
(ke 5 6 0xf517e7a9ea5ad6d16d2d55f35c166688c9169354f3)))
(br 77
(br 205
(ke 5 6 0xf134c14a6a8c92fc27488b1a5a94d0b52f4d707eb76a0abecb8bf10cc183254156cdf)
(br 105
(ke 4 5 0x3c467d8f504b957c24d6960c3f4ba8f154c24d11)
(br 111
(ke 5 7 0x14160c2d4933066b4888b4992c5abe05ab564986315b60cbf)
(br 113
(ke 4 4 0x15f3546083055f324316a985a8c160c97)
(ke 5 8 0x3cc7897e57c5b431ac1b16548af1822da5a89d0932f4bf18920cd7)))))
(br 69
(ke 4 4 0xf12fc6986995b37c34ce3)
(ke 5 7 0x14156cd71be38c698d616a18a7885a8d71e2698bf1a63c4b49ae16634ce31ad6b))))
(br 95
(br 173
(ke 4 5 0x282624d70c79be8c8c18d51aeb4973)
(br 181
(ke 5 8 0x1a635d911a35a4af92606b35dab0b49f23c45a4f31da0d710ecf9aa5d983)
(br 93
(ke 4 6 0x1693b4698af8c53542cca50a535c3c4c9)
(ke 5 9 0x32ec78ed0a29ea0ae78b2257cb48c8aa61020ae5284e992cd8d5b066b8d30b51aa2943f4c937c9b))))
(br 74
(br 193
(ke 5 7 0x2ba1ae4d8b4976c58af8af8b762c9705285a9926b8ed66c6ec71b1e3e45b8c8ad6c5863d8b65cd3)
(ke 5 6 0x3ccd331ab499b14acd98b504af9ae069b168e85e95f35ce3))
(ke 5 6 0xb5262648c137c474d107e9822d42745a8c5aa6648a095f2f4d7))))))
(br 162
(br 173
(br 160
(ke 4 9 0x3458b63da532e64cd09ad5b4c282fccb5e4db)
(br 175
(ke 5 8 0xad694c29ab326b683356d62c6146d89e8b519ac5ad21ad72c2fc9760432665cd70cb67575)
(br 140
(ke 5 6 0x66ada5f8e30d118a738c5aea31eb496b71426d992da6d86d82b59b33579)
(ke 5 8 0x31e2fc568d50ad3358f4f43365faea2da5d4b505f8d766cf1))))
(br 169
(br 200
(br 101
(ke 4 5 0x5b9c657c5387a8f35bc38d97)
(br 85
(ke 4 6 0x1933565bcbf86fb2e13671838cd51be39d8b)
(ke 5 8 0x6a96a2fcdf17e344698d72c462cc50a7062b36b797f0df1aa34d970c519a1be34c88962c593618b26cb7)))
(br 186
(ke 5 7 0x17f614bcb361a6b58dfb16316336b79ae2be658668cb13635ce3)
(br 158
(ke 5 6 0x6ab1ab8b166155f15f2fc16a32d5f3366984d86ab1635ce7)
(ke 4 6 0x1aebc834d7966c64d5f5c4b798518b5b5ad))))
(br 181
(br 140
(ke 5 7 0x548d12c45a9c65d45f9f20b51f2cf9aa1ae35467cbf2ea788718398d72c4db)
(br 175
(br 197
(ke 4 4 0x2c4e338d9f34cb6962589aa71a7a5a8db)
(ke 5 9 0x5aaea3461c6c28c296a35d3d34632cbf0d538cd58c68d323436cab1e206a9c69e86e4d70d73559f2d56d))
(ke 4 5 0x24c7896e1facd99b162788db0b138cd3)))
(br 175
(br 109
(ke 5 5 0x5a4699621a66a8628e9972739aa344c286aad22e541)
(br 158
(br 184
(ke 4 6 0x1fa354669a61aa3d4b50d364c34dc5)
(ke 5 6 0x354e735c698d099605bb62b7aba1da355851c51ce38a354d30d52d41aa698cd67569))
(br 102
(br 214
(ke 4 5 0xb6b56c0962c782e2469e25b8ed)
(ke 5 8 0x3aae298f05db36cf855b3ab4814adfb22b682dc950df1c63b4a92bac08698f115633ec982c59171571))
(ke 5 8 0x35c31eb899f26c5d8d719132d6d2345c8714ceb221ae49863d912dd6918132237d11))))
(br 180
(ke 4 4 0x18f2e4668db058b223354d)
(ke 5 10 0x1a119a31ec88c88cd5e4cd8b69b61c65057555cb88464cd1b6ae8d688c8e75756f))))))
(br 152
(br 169
(br 200
(ke 5 10 0xe305acf334c2c4df1b312a5589b334cb8c5ada648f50e32f56902dccd5a4f1)
(ke 5 6 0x1730d363428c575b10cd635ad2d23166996962ce726c6587896935d83))
(br 178
(ke 4 6 0x39c6dae6b98b51e2699690d365d5d)
(br 180
(ke 5 7 0x62c6d98f04d9cec7b1666d570d35ac1ceb68699b665c5b85e98755d83)
(br 174
(br 205
(ke 5 5 0xd31a69a98ab99ceb5b067384d99209b60cd73c43c597)
(ke 5 6 0x1ae1ce5db065acf32d61c6648db18b1b67387996b3c573))
(ke 5 5 0x16d334d30c139c6d99230673aea1b62d5410b6aea334f1)))))
(br 122
(br 120
(br 107
(br 173
(ke 4 4 0x2c45f8b4ada57c58ada5a4cd)
(ke 5 8 0x5ac2d260c60d6d26c6445b583316588a516ecf9762ea5a56b57c1ac588b48b526d53))
(ke 3 4 0x15b2d65d84b93656cd5))
(br 175
(br 90
(br 104
(ke 3 3 0xa998d16d5a4d7)
(ke 5 7 0x13632cb1306cd9622dccb1852da5db02c0ada5a45b58d5ac594b69690529622dd8156c5b4c096962cd7))
(br 100
(ke 5 8 0x16d0658db2a4c199a32c6d84d976cfad2152152b4aea17e2d22d2589b6334fd)
(ke 5 7 0x17a2c58b5a49736c6b9fa1a236d691965483595b09b32c5d99a2d63342c4db3f4bf)))
(br 160
(br 126
(br 111
(ke 2 2 0xbf56cb1)
(br 101
(ke 4 4 0xad946b992ead98b097274db)
(ke 5 8 0xa985cc9736c12e6dab66485a89516925cbcab6594b08509466d97a1615cc1364b8d756cbf)))
(ke 3 2 0x5b56d5d4b5))
(br 100
(br 90
(ke 2 2 0x2c254cd7)
(br 102
(ke 3 4 0x2b4b9ab62daab94d)
(ke 5 9 0x36c31632cd119f35c0d3ada6955b29a8e9b6b48b0860cca95a2f55b09b2ae589b6336b09535a4fd)))
(ke 5 7 0x2b654b2e19d5cca99835b454c26c972c4474589526d8cd0db35cfd)))))
(br 142
(br 175
(br 118
(ke 5 6 0x16917e32d6960c648c15a41426597eba830465ad29e9c736667cc58ab5a4cd)
(br 115
(ke 5 10 0xd5b5a6442ec5a4bb71435d5b24c2d49b18b09b56d8f1696cd830c595b5a45aa7a33656d75)
(br 113
(br 96
(ke 4 6 0x67cae9812ea1ae69860d693245ccad8c193d62cb5)
(br 102
(ke 5 9 0x27cbd15634c58ad62d65a816ac593623d8f0c096a528ae98d05986f9362ad8b5a4c9)
(ke 5 7 0x13635cb496216b2c42c55b5d45d42f56b31a9e8cf98d5a4b696216b2f53d62cb5)))
(br 124
(ke 4 5 0x1526b85acd33045a4a935c56cc12fc62cb5)
(ke 5 8 0xcb983043992658c1b362ac574325691693f449962c88648574c909b15a58ad2c18b48d54f58b)))))
(br 180
(br 173
(br 186
(ke 5 5 0x7396d1c75e438ebc99219236c2d4e762c17ac48e716d324d7)
(br 158
(ke 5 6 0x7695217e668a92fcc497e66b1e1ae5a8334bf694624e7)
(br 102
(ke 3 4 0x284c18c19922d43b4bf)
(br 95
(ke 4 4 0x3542d4549ae71c6b9fa304db)
(br 100
(ke 4 7 0xb117a4b8a336c28cd73f460ca9)
(ke 5 8 0xe735c65826c971c70609fac5a3218b25c2f5192a4e493635c464c11762e4e736c35cb5))))))
(br 169
(ke 5 8 0x3065e4b69971750df1c65886999ac58588d338ccd0bd35c6486496a15a33435cb537d91)
(br 171
(ke 5 7 0x196c186bd732f25b4db0bb1835d4768d51fa15a69b066f83f5bd0fd60c659b6c58c18bc8c93b56b)
(br 174
(br 193
(ke 5 7 0x6db16382bc9f2669b6e28db2f5191856242f433e6d992316739fa0f367c26d8b65c36d6d)
(ke 4 4 0x1a6718f35acc7b9231ab98634fd5acdb))
(ke 4 6 0xcf97a698f35acbf8b59521c62a573)))))
(br 160
(ke 5 7 0x192ab86856d0e362cb50b68a9af26f8b985d59517ac59b6152bc9733126d9a52da2f2ca97336cc956cfd)
(br 200
(ke 4 6 0x2acb98b99a6c6a9a668fd)
(br 185
(br 174
(ke 5 6 0x33e62cc684658b33460ce7634b962c649fabc8a118a6d867cd30af314f3)
(ke 4 7 0xce9b67e8ceaea1b66298b5b46354d))
(br 140
(br 166
(ke 3 3 0x16f62cc69793356b)
(br 171
(ke 4 5 0x37d5b2f219ac5aba5c439d6d)
(br 174
(br 109
(ke 5 9 0x63c5fcad14e2da5fc9b3f451b066343f42fe608c197f3349b09b33651ab618d3f56b)
(ke 5 7 0x2ea33e12ac59366345a9aec18cd0c90bc992668a30bd19a32467ca360ce30cb0cd62cdf))
(ke 3 3 0x7197556c7397956d6d))))
(ke 4 5 0xbcaba4d8c50b562468cb29faad98b)))))))
(br 107
(br 192
(br 173
(ke 5 6 0x16d35a5aabe304bf152c493d2da5a81e6c497e66ad21875b42d55d0cd5a4f1)
(br 181
(ke 5 6 0x668aea320b13e55f0b48d631aae97e0e35a463466abe5a8b12da574b2b3e5a4f1)
(br 197
(br 175
(ke 5 7 0x67c528b70f115d33457466ad2c184a86697ac891134c39d690cd284644f11692225a96219a39cdb)
(ke 4 5 0xb49a666c60ce730eae88c863cb539d61))
(ke 5 7 0x17966cc39691af5b423265b2e6d8cb72d9b67dd31d3674c88cdb2e6355f))))
(br 173
(ke 5 6 0x3c4a086a57557c192738af9e261c5f9922f5413f4c796a31e5f8669b636ec1860da15d569)
(br 169
(ke 5 8 0xb09fa6342dc37caf9965a8668d5996b49ce6fc60d5f2de5fccb8b485a9ce32e5fb564d96b)
(br 181
(ke 5 7 0x2ba594f12be1f2bab3e09157457ccd0668b138cb5634594fd)
(br 197
(br 175
(br 109
(ke 2 2 0x1fa648e7)
(ke 5 7 0x574754d586ccb15a5910e599acf8788c699a19ab4b0619a5b8bd0df2c4b505e9a67c8b49ce3f53d))
(ke 4 6 0xc498f5a463daf1a61ceb4b06ae878a9a16953587))
(ke 5 10 0x30e5d88c9b65a45a4cb0df0b12d4c68a51361ce49976e582ec6584db3ed1b5609b5a432cfd36d5f))))))
(br 120
(br 95
(ke 4 5 0x1acc1857ab62b65d8ab0599aa56c9b)
(br 121
(ke 4 3 0xc3abab497317316b34d9f)
(br 105
(ke 5 5 0xbb2dcaf14e2dd6b0a72dd8b2d65587e8c8aae5a4c9)
(ke 5 5 0x2e65887f324b515726c324704b15a45ac588c193629d9f))))
(br 175
(br 118
(ke 4 5 0x659692fccf98b18b2ac9f)
(br 126
(ke 3 6 0x16237ccb16a3245f8d3)
(br 109
(ke 4 5 0x31a34d831a656c624ab5a41fcc9)
(br 111
(ke 4 4 0x63d6956c6ccb10c596a528c6b164d854c9b5a4c9)
(ke 5 6 0x16a096479561925d8698ab1533249b08cb4216a67d6b684d497515d152c69693249f)))))
(br 140
(ke 5 8 0x61cae8c59570bf316ad9be33e3999f6746bc8f1362cc67d7906f1871924f8d314d2ac27d7362ce3)
(br 100
(ke 5 7 0x34c55aa631636d832b62a610ac5956718f32b636d73)
(ke 5 5 0x2d6598de3066f8ab9b62a6798d5624ed17954d6915337cbf)))))))))))
(br 169
(br 162
(br 175
(br 186
(ke 5 7 0x1aebd9be3b57b35e35ce31af32c1b321ccb5bc39c658d719126c71b5633a66d5b)
(br 177
(ke 5 8 0xbf0bf3b444426ccd17e5899a6f8c717e5282949b316618d598b2dc0bf3349b3b591)
(br 105
(br 179
(ke 4 6 0xe71aed59970ab64ccd8cb)
(ke 5 9 0x1aa4459b2f60ad35438c2d4df22c55887645110d72dc1bec896924d8b0cb5bc66cc58c59916ad97))
(br 213
(br 78
(ke 2 2 0x1ceb68ed)
(br 122
(ke 2 1 0xc88d7)
(ke 5 9 0x558cb1676b4d759cb690e19a5b54d62c535772f60cd1e21e2b3ae2c68a68a68b694d2de459e23b591)))
(ke 3 4 0x634b38d4ada67459d85)))))
(br 183
(br 105
(ke 5 6 0x156738d635c3e46f9962d6b1837688956376bd9862b2155444645596ec9b)
(br 177
(ke 2 1 0x4589b)
(br 186
(ke 5 9 0x19b1a12f26443c4689e2d08b5554344629ce1a26cd415b43366b8e72827e86886b99e1a2314569e639d19)
(br 78
(ke 4 6 0x1566146f8ed3343b559554564a09ce19b35d19)
(ke 5 6 0x614d709b19135d9b0bb98e30cab0b539d412322d433c6b9e235e464d766c55b560c3314314b539c8b)))))
(br 191
(br 140
(br 177
(ke 1 0 0xbf)
(br 78
(ke 4 6 0xba8d7186738d10e7354bf1ae25c344c71ce354f3)
(ke 5 7 0x5a9aa34426cd719a0ab1aa294cd38c39c334e31ae458ad866af216214a688b538d75)))
(br 170
(br 177
(ke 2 1 0x5acbf)
(br 189
(ke 4 6 0x688d51862fc38cbc99a0bf1e66693a159274df)
(ke 5 7 0xc6826cab2d6cc853aea35ec599b3342adb718b336ba8dd99b2fd6d)))
(ke 5 6 0x1fadf9795b44597b2ae1fa5d4fd2c678871876aea39d7b17b65d91)))
(br 111
(br 170
(ke 5 7 0x19b2cecdb1a156322cdaf25d43446a82ad973358b15d1a1366ba9635dc186669592c62fc274ba9af5dd7b)
(br 160
(ke 5 6 0x39eb39635b424cd32ac7e85895234c5f8cd8d364597)
(ke 5 6 0x3166189b1972c6664bf1622f666862d97564d30d35d569)))
(br 103
(br 177
(ke 3 4 0x1e2769165ad9b)
(br 187
(ke 3 2 0xe7555693d575)
(br 186
(ke 3 3 0x619571ae1e25e58b)
(ke 5 8 0x50438d191ceb598b35618b6ad6718b356d78c5819d672b261b9e3224655722c14d59cabb165acd3))))
(br 95
(br 223
(ke 5 7 0x16732e5dd5b66cab16d354ed06b1366b8bb86ba821ae8c93a0cd2ee7687693abd8d3)
(br 215
(ke 5 6 0x30c5d5772d65385d4b38d6d59b7356dd97b2d632d97)
(ke 5 8 0xd5acebd9995eccaaaa2326595b5dc1aab19773b55511939c69b2e2b6342bb9975045ecbc9632ea56d9b)))
(ke 4 3 0x27acc99a739ae71aea0e333597)))))))
(br 156
(br 177
(ke 4 5 0x1c6619be4585caf60c337c9b17f09b57cd7)
(ke 5 7 0x679862febd95626ce70c39726f82bed58bf2b24d82d57732cd7))
(br 152
(br 174
(br 172
(ke 3 3 0x37d690df34c62ce7)
(br 102
(ke 5 8 0xe30bf1c61c669aaa5a4bc9a135acb8cc9ad19b35ad0ada1362dd832f67880d326cc9554df)
(ke 4 6 0x19731632cbd8bd8953c46f97ed685b4c197b2fca3)))
(br 180
(br 183
(ke 5 8 0x61ada2ad9b19b1ce4d86ad6d32c3c4334df34c6456b0cb1a637d7b)
(br 111
(ke 5 6 0x3248e96a1925b469ace5642fc8b1966997b055a22324a9187664b68589a65659726ccd)
(ke 5 7 0xcd19260c2acb58cb05b5bf3343c4d35ecbf1ab59cb1ada32e59cb70bf18b334d318b564cf)))
(br 177
(br 102
(ke 5 7 0x2de2fc55cb78bf15726d9b30e1da5fc62c62d8d33c34cdf1b1254768df152c69992fd55)
(ke 3 2 0x955bd6733cf1))
(ke 4 6 0x1a6c686997b2ca5b42d6c8936cd99a59d6d664f1))))
(br 166
(ke 3 4 0x59cab34ccb5a46695d)
(br 160
(br 180
(br 179
(br 177
(ke 0 0 0x0)
(br 142
(ke 4 6 0x1926f8bf19633c7987e8a91be30cd7)
(ke 5 7 0xb50d32ea19e5bcb51aa324df6acc35b41ab2d4baada1ae7e87e96d2dcf5)))
(ke 5 7 0x7a8d70d71eaba8d360c718cb5d4cb9be8e8baaee3365d5630c6ac634c6f8649b35d58b))
(br 120
(ke 3 5 0x2f235c9b31633d63)
(ke 5 8 0x2f259c7a8c58c5a3aba82fdb317e284b11ae34c57c35c2d45b4c937dbb5d49b0648619a633cfd62d63)))
(ke 5 7 0xc68659195d47399a32cd58659ab2d40c7274d746439d596acd0b5e3cd1915f39ccd98762d5d))))))
(br 171
(br 160
(br 126
(br 122
(br 111
(ke 3 2 0x9756d712058b2c4b5)
(ke 5 7 0x15b31612e2ea4a97109512eb482fd992e22c65d9920ce5091e5dac630619c970bf22c2fc9d2f4db))
(br 162
(ke 2 1 0xb18d3)
(br 97
(ke 4 5 0x4dab6b19be6486f8bf0bf1692f51d36c33cf1)
(br 100
(br 115
(ke 3 2 0x5db066d95b)
(ke 5 9 0x60c9736d8b2ce6f8bb0c1af21b6b397316356cbf09d09d17562cdf32c15a29cdb17e678d3))
(ke 3 5 0x63c9b2fd6936c678d3)))))
(br 140
(ke 4 4 0x61ab6bab1617e5ca8a11d62cdf5d4b5)
(br 175
(ke 4 6 0x58c658db16366cb985aa3ab48f11ea5158b)
(br 109
(ke 3 4 0x688bd5d49c945)
(ke 5 6 0x1aa789e24e8bd4c462cc198b3542c4c937d1d11d0df58c62d452e466c24d8b0df324c3)))))
(br 154
(br 122
(ke 4 3 0xc3abe6d97e5899e274f1)
(br 152
(ke 5 8 0x38c1b676aaa3161b6564c118b2d4e70b519b1365ab16738db1beba838c698cf13aba8bd97e60cf1)
(br 172
(ke 5 6 0x304fd57cc162c5ed7339c13a57d8337c38c768ae95f37c57cfd302c58c5b0e1b662d7339cb9)
(ke 5 8 0x2ea2fcb5664ba98a5ccad97e4e9ce3541e2c59a617e6d87396f2b634cdf))))
(br 158
(br 115
(br 97
(ke 4 5 0x2fa4e49d2f42544e9fa15f36cad9822fa5b4b5)
(ke 5 7 0xbd93a6a8af96a18b57c34d7d306b4b166989d182ac9720d51a65a89d18d22c21cbb464af8d33051d))
(br 140
(br 124
(ke 3 3 0x18230ca28d5)
(br 106
(ke 3 6 0x62d6d23a6fb1e59599)
(ke 5 7 0x609866f88d2f4564b114a316152589be17e564c333416266819a549626f8bd9862f4d3)))
(br 105
(br 111
(ke 5 10 0x1862ea5648e97d5ec60c9b3066a8cf15930c5a4db12619ac8849b0e5f58b)
(ke 4 8 0x1667186690e6a8b138d5f0669c65f4cf62c618f9))
(br 175
(ke 5 9 0x1c63541aa36cb5b0e13abd97e0bf474c10bf11d60c4757b5d4304cd2ea768c31962f66f8a29b662ca1)
(ke 2 1 0x15963d6d)))))
(br 162
(br 177
(br 120
(ke 5 5 0x1a26199a11e588d333e57cbb15f5c4d52cecd85aaea17e59d7d18b644cf)
(br 140
(ke 4 6 0x56c1622c59f66ccd38c56cc305b4a538cf9)
(br 170
(ke 5 9 0x1a236c56c31ead94a6f8d316b2ce36cd55ecbb8d514a33c618d30cf38ccd15b19e38c644d50bf3e4b5)
(ke 4 4 0x64469b22c59be2d46dafa17f57cbf))))
(br 173
(ke 5 7 0x3545a861a3262c61ace13659d7d39dbd1191ce59d99155062b325ad190d11196642fd7b5f575)
(br 189
(br 105
(ke 5 6 0x172739362fcb39aac889b31657cb106f9366d85f81ad6f37cc3)
(br 78
(ke 5 10 0x2ea18b2ea18a2fc5cace73afa2f20ed1ce5f8c3665550beab226ce70df5d4c519633439c619a235519)
(ke 5 7 0x17e30ce76442fd7d0cd17eaa8b11b6df8ed1e218618a4d9ce0f12945a8cd38d75)))
(br 197
(br 105
(br 111
(ke 5 9 0x5bc9b354284cf06319b444b10e7564564c32fa136498db)
(ke 5 8 0x5bcaf83f9623559b1aa39c3227392a5f4cf0b12ce7c85885accd33c5d49b3c433cdb))
(br 120
(ke 2 2 0x39c618cf)
(br 175
(ke 2 1 0x738db)
(br 115
(ke 5 7 0x35462862936136644b11bd3223f4db04d98a345750db3325d4bb17d1625d4b5)
(ke 4 7 0xe31be1bcb118608b1bccf1bd0e3664d50e325d19)))))
(ke 5 6 0x5b4ed2fc19a719a66789f0ad35434cb13c41c6ba8cf9a68c8cf97518f5555f)))))
(br 156
(br 97
(ke 5 6 0x17a698564d3554698c1abeb19be1b62fabd9730bfaf6b69ce1a234cf1)
(ke 5 6 0x2c6769765ec5ec9b2e6738b50bd2b239c13a2b4df36cd3))
(ke 4 6 0x1551a6574738b385f9a6324d32f6336b1987334f1))))))
(br 162
(br 115
(br 186
(ke 5 9 0x18a65cbdbb61021e57d3159916218a5ecd117b2d466cdcada1865f44f86189b5ed5f)
(br 213
(br 90
(ke 5 7 0x16d0c563cbd96d5dc5b57d057adac784eaf6b385d89717eaf93d)
(br 189
(ke 4 6 0x3445face5fc5f56f04b9b6c78714c309d36d5f)
(br 46
(ke 5 7 0xbb02756d314bf0d718a588af95a2fa6b8db2742749b14625cb9)
(br 175
(ke 0 0 0x0)
(ke 5 8 0x26c8c8568b915e354af1866893a36d190b697e4db4e15a19e5c9fa2da15e5b4244bf59c4a8b119936cc5)))))
(br 222
(br 126
(ke 4 4 0x678bf186619772f6568bc99963d7d17d5b4c5)
(br 98
(ke 5 6 0x2ce19359d6d0c9afa6d8bdab22aa36cac8992757d17f1e599)
(ke 5 5 0x2ee5bc4d9931b64d84d95e30d7b0ad1722742b24e8ad34519)))
(br 204
(ke 5 8 0x17e63cdb17d2bc2fabd97e2aaac98a13a2fc59c913545b42cebeaf65a84e8b50af5ecd1)
(ke 4 6 0x65d792fa31eb496f69c65cb50bb8b13457b)))))
(br 160
(br 179
(br 175
(ke 3 4 0x5b5ab62cbb985)
(br 126
(ke 2 2 0x1b6588df)
(br 91
(ke 4 4 0xeb9c32b44b8d717d30cbf)
(br 203
(ke 4 5 0xd71aa568bf33c2a4cb1b62322a4c3)
(br 84
(ke 3 2 0x2fa788c35b4df)
(ke 5 6 0x22ccf5b4464665cf2fc25cc31aa8c84e9192d42c4ad37c2da32c37cbf63c19d7256d5f48d))))))
(ke 5 8 0x61afa2da2da6bb1e2d25f45089d66c5f82fd6d58d8f0d11aa4b862dab57cdb))
(br 120
(br 182
(ke 5 8 0x2c631e2c6678af59c355972ee5788b1166a969354af162c78c7ac65f8bb99b5d45d55f)
(br 237
(ke 4 6 0x186554bf2be5f5ad0d715f30c67ace1d157d75)
(ke 5 8 0x5dc4b86babeba8b10aa9632fd5d2f2604c28cdb2ab38c09556b41ae30dad57c91)))
(br 95
(br 170
(br 118
(ke 3 3 0x5dc81335e1)
(br 121
(ke 5 6 0x6fd6d1a52bcb1adac79770b1b4a3157f17731e3557b)
(ke 5 8 0x9f061ada2da408a930c9d0be986468bb85a826c913558f5742b2408a5334df)))
(br 140
(ke 5 7 0x59cd10d15b459cd518a7985a8b10f9186498db06d8bd98631eb1aceb69be186688cf19ab38c098a5e491)
(br 175
(br 186
(ke 3 4 0x768d72f630c5b4df)
(br 97
(ke 4 6 0xce9850655f4d58d19ab5b41aad58d71e437c8b)
(ke 5 6 0xed1b6136c0afad58ca302488d59815b5e106db565dcad)))
(br 182
(ke 3 3 0x69dbf31eb3975)
(ke 5 7 0x37cb38cacb857af635632e328be9596657f15924425c6646bb2e35658cfd050ac6bd8bd8fd2bd8f)))))
(br 140
(br 113
(ke 3 3 0xd11aa3358b1aa63c97)
(br 121
(ke 4 5 0x689a231d7f25c59cbab360975fcdb)
(br 111
(br 175
(ke 4 6 0x18a618cd1aa36c5d4b10b917530c8b)
(ke 5 7 0x244b1186ac836cc55f433d7706283d97230c59cd525deb19918f2c66d858cc359c2225f5995d59b))
(ke 3 2 0x62b32bf95f))))
(ke 5 7 0x3425b41beb3835d6d19ac7b321ea37c30cf92221f2be9beba8669c6af83d4718df57d69))))))
(br 158
(br 183
(ke 5 7 0xb539d8716d0d737a16ac5a821be8c83051d09b63cb5186b695939d69)
(br 180
(br 172
(ke 4 5 0x30e5c8bf1be4b85c8c339cc10618df2fccd)
(br 122
(ke 5 8 0xc48a917ac4b0231e59d6d06d952334c32fc6242f58105eace1aec7ada5a86f86f8fd5058b)
(br 182
(ke 5 6 0x1c6354b505aabe0ed704bf33457c73866ce0b565f98630e3f58f39c1866f8e757c16ac78df2fcd7)
(br 142
(br 199
(ke 4 5 0x304e717ed58ed1ce6092e0ed6f47395e0cd62587)
(ke 5 7 0xd296a718609ceaf8738c5b56674c12ce61de734adf97f))
(ke 3 2 0x1e637c2f4e7)))))
(ke 3 5 0x4d96ac78fd5b433519)))
(br 166
(ke 1 0 0x163)
(br 160
(br 180
(br 179
(br 126
(ke 5 6 0x7a96336c6f8d18b535c39c6b95e19d2c437d630b1654c3)
(br 182
(ke 5 7 0x18f69dc958cc58a97146586e58f38ad3b561b92d42d5c561c1a334e6b96a30a2f4f50df30dbd)
(ke 3 3 0x17d2d51d32a32a6f563)))
(ke 5 7 0x15261dbd63d1d32a37a1eac3ada17ab1830ca91fa30edf8cc84bac62dac3b1e57d83))
(br 126
(ke 5 7 0x18f2ce5f87ab0e0a52fc2a45f9b6678678db324c930c2f4db31e5f96f35c36c1ae649672fcdf)
(ke 3 3 0x6b97e2fad88c7)))
(ke 4 4 0x186c18c32fc6d870d831cf274bf30d77))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube1_ : ClosedState 279 (0x2014000b00000000000000000000000000000000, 0xaeaa83400000000000000000000000000000000) :=
(br 180
(br 175
(br 123
(br 120
(br 106
(br 73
(ke 5 5 0xc693d16a68adae0b1a6889b63c675710c096d26d5d)
(ke 5 8 0x2ba18d63cce84d8bb156c59791742c4ce98d3d422d8f59c302ae9425e4b705b8d163d6d))
(br 91
(ke 4 4 0x1226686895a2f25a9ea4aace284cf)
(br 88
(ke 3 2 0xb6afa67ad663ccd)
(br 85
(ke 3 3 0x6791a26ccd)
(br 103
(ke 5 8 0x5f83d83f9021762e83d8bb234a13346089e824c5d574be9a32ba59cc89ae1226891a5b4b5)
(ke 4 6 0x59cad0f6508ad136668b50b51822a4d7))))))
(br 160
(br 90
(ke 4 5 0x68cb3a7a31abc867b1e6b9851c55e56d)
(ke 5 7 0x19d04897ab68489a26341aa3442451d6143926a9855b5450b68ab2e4db1a535c7197a344a9))
(br 90
(br 107
(br 103
(ke 5 7 0x22c4885885d684419423883882f4715749505e92a63c2049f234174a9)
(br 106
(ke 4 4 0x15d1e563c9f1744baba0f64d8ae98d27d11)
(br 94
(ke 4 6 0x1c4712fc38aba4f8971a130c3cad097d26c6856d)
(ke 5 6 0x16d3348e96d136589025ac30cb11225b48d03788130c9f))))
(br 111
(br 179
(ke 4 4 0x30c8d0fe6787b07f0812b4ab)
(br 215
(ke 4 6 0xe319e3447f1524981d8e316d2b4ab17e11a2a4c3)
(br 197
(ke 5 6 0x19e0e26188884d9266a89e92216224c244cf0d1b4261aae27c55b1e30ce4aba2a4689265f56d)
(ke 3 3 0xb693e1364d8a9285d3))))
(br 104
(ke 2 1 0xcf63d67)
(br 102
(ke 5 9 0x16e136c7850b4ac596d1b15e55d0b75c4d505bae22f567)
(br 106
(br 179
(ke 4 5 0x2dcc2b1e2da5e92230c63cb9)
(br 197
(ke 5 7 0x5747d0ad2441225b9421712dcc30930931fcb910e27d852ba5bb8a6cc17a27cb744415d13cb763c9b)
(ke 5 6 0x63c5b9362dcd7b0a508c69d36045c9c5575791c51915e56d)))
(ke 2 1 0x378b7))))))
(br 107
(ke 5 6 0x3549c9362345b4d524427c3549b33425c26d5d19a1364a98217a1166789b13e30ca9)
(br 106
(br 179
(ke 4 5 0x16d3ba589772442e45b4c6922608618b71612accd)
(ke 5 6 0x8b1224f495474c109b31a48868c56aba66942179334634912c2322126ce97926c6b))
(ke 5 13 0x469be3e4284564a1334df12a12a488b90499be568a930c334116669422a4cf0cf304334bd066ace2a4d1))))))
(br 96
(br 158
(br 177
(ke 5 7 0x1c13622fc5ab0a634614d3ada1be31a6a84784b9667185f8a136c3c42b4bf33da3)
(br 111
(br 213
(ke 4 6 0x27a3a17e668d397d5b4498c79221265b4b5)
(ke 5 7 0xa92b47c8d50db12633ead97e30e1f2d096d2ac3b4618b939c5b4b5))
(br 89
(ke 5 7 0x7789738c5b85b9de6a8ed0c39c67385a85baca27cd7)
(br 107
(ke 4 4 0x3547c96a3e456c9f25d8f)
(br 67
(ke 4 6 0xed1b6354718be9ce2d459de1)
(br 199
(ke 4 5 0x9b19a5f9da0ab33cef23c558b712e718db)
(ke 5 7 0x1f42ac5b9c61ce508db16a71867b0a18b574cd0e36ac564d59ce36da5)))))))
(br 179
(br 182
(br 90
(ke 4 4 0xbf19e192738ae9ae12e37cc3)
(ke 5 7 0x346f4981372684ce9122b627e5d86486492e192e086195d37dab69c3c4768bd1b339d39))
(br 72
(ke 5 8 0x769c567c9c9a72f65dd9d0bf1623344ab1a0e72555d)
(br 94
(ke 4 5 0x23a35c224cd23a30da7614be8b5)
(br 50
(ke 3 3 0x15d614cd15ac697d)
(br 39
(br 97
(ke 4 5 0x24c254cf2b62b664b8a2ccbf8950cd325ab)
(ke 5 6 0x95334d52a6474b51fa2545b85f9927386f8b90b92ec6684186b33daf))
(ke 4 5 0x334f2b1a5f44fd851811e57147151d0952e55d))))))
(br 172
(br 173
(ke 4 6 0x185382674f09855b4be8bd1fa4b8c3)
(br 182
(ke 4 5 0x675a334a63c70585069d8b575a1)
(ke 5 8 0x6144d8b1614bd0e730aae8d28e28bd615a3073b16be8beafe048b16738c931e0bd68d870bd6159d)))
(br 207
(br 102
(ke 5 8 0x788a97045eaf2316b282dcbc992ae8c79790a12f22f4c9674b08d28e0aca5c55b)
(br 88
(ke 3 3 0xbe89117a16e37d1d)
(ke 5 8 0x5c82ecad9862f4e719218a38a3991e5cb5e26d850a9136bc87691d56cbf0df15d39c91)))
(ke 4 8 0xc0abac696d2ba3e8ed18613e7e8354c933439cbd)))))
(br 159
(br 179
(br 93
(ke 5 8 0xbf0b95e4489da3d4d50b9324244674f53441926a8b7334322498b71ea6b8c298d0f5192d987a8c962cdb)
(br 73
(ke 5 9 0x644d73541565a9be16d244df1ea122789aa35cbf18d16a648db)
(br 173
(ke 5 8 0xc90cd12e6d8b53246a8bd1b62dc589ae19f34ece8d19a75b466ccf8b5614bf)
(br 53
(br 233
(ke 4 4 0x2f46bb56634739662f2644bf)
(ke 5 6 0x6cc6497e17e6d8c89d730e5586b8649be0f525cdb6fc6cc344668d76acb3))
(ke 5 8 0x18131a7681ecc935c5586a8d72dc2d4559ce0c69f2624a936c7f)))))
(br 207
(br 109
(ke 5 10 0x2a417e549723166495b27cb286496213e508b73343242f46fcc92ca669361ea19262cfd09b51497)
(br 115
(ke 3 3 0x2b6629765f8c9)
(ke 5 9 0xcd0668bc9e26a8ef0d519a7697e19a1aa4f86845eaf261c9f3344b9927186a86a97e0fe1767795b334b7)))
(br 200
(br 102
(br 113
(ke 5 9 0xde2049b1766fcc92d668c9f0d563c354b105699263cab0b506b1de6497a2c6324db)
(ke 5 6 0xf10b19e26b85f82dcc92ecef09b162324c96ac6b2ac6a9be0b137cbc85d99263cdb))
(br 88
(ke 5 7 0x6347ab4663ce0b1ed58ef724675ab6ccdfada0d71be6c4b547436cfd)
(ke 5 8 0xd52fcad6342ec548d568d8f366d597e17e64ada3f416a738c91be8e8738db0bf3d4bd)))
(ke 5 9 0x15261c3158b17ab68ae972152c08574c93342f5850fd19a2a589))))
(br 177
(br 188
(ke 4 5 0xd9b1ad19af31a17adaaa65b591)
(br 182
(ke 5 7 0x1a50e3b2235edc8325917058d1c117f3469eb5619163cb5322718bf69c2f4db25c6e4be986625c9)
(br 158
(br 209
(br 80
(ke 5 6 0x30c2eccd3b4668b51e2678788b5354354d58cf0cf3e4df)
(ke 5 7 0x186598c32e25f9e26a85f85a8d597e599be19a2f4e30bf36c1da2d48f0df2cc61c67cb73c4cf))
(ke 5 6 0x66c5f8c9ae26359107cafec783b4bf1b9354354b50a92f585))
(ke 5 10 0xc28b287686fa3ac298f34ee99ab51428ac2b6a635910d797e2859f17d0fd61559))))
(br 195
(br 179
(br 198
(ke 4 5 0xbe8d1b12312b6bb66accf867b4662dc5)
(br 102
(ke 4 4 0x38a574ce8d897a16a6456d)
(br 209
(ke 5 8 0x6a9aa2fce72ec6f83f4549ea6d83d45f9766b81b639d9d4e45a8e2afaad8be91d1ea644cf)
(ke 5 7 0xe49c3674da9a136630a5b44e59d0b55f4b133a9c8f10f53f45a8bd86f96a5c86d4b535db9))))
(br 172
(ke 5 6 0x2f4dfada346ce99a19b33a64aba091574e702ccb939c2e4668d7324fd)
(br 158
(br 107
(ke 3 4 0x31eb68cd1713d42d4df)
(br 206
(ke 4 5 0x2a4db0a933c6a86f98f3343d4bd)
(br 197
(ke 5 8 0x1be6cccf2fa59ada1da37c6a9720f1362678df3342e4db02a97133cf5)
(ke 4 5 0x1521e27ab463d46f96d16d56ccd))))
(br 200
(ke 5 8 0x734cf17e63d9d30a2ae7145fb1a1c568d6d071b8a8e981)
(br 102
(ke 5 10 0x37c33ccf1c63d46f93e2dc574635a35e59f2fe33ead96d)
(br 207
(ke 5 6 0xd18bd5e4312d1ab61223d5851fa324549ea1412a4ad9726d8e384755b68c37c548b5614bf)
(ke 3 3 0x15d5b47e981)))))))
(br 69
(br 179
(br 111
(ke 5 8 0x1915b42a59d1c53b45597e156b699a19d5c4fd2fa1fa2b454b1a1e72fd5d)
(br 120
(br 107
(ke 3 3 0x1aa73aba25c25cc3)
(ke 5 9 0x30ced1620ce61b36ae96d33430d9f33c21cd11ce1da19a5b98f35462cc79a11813d26858d0d52c491))
(br 115
(ke 4 5 0x5a96a67caeaf22f24b8b3)
(ke 5 10 0x153334628679865f8628284cf162669de17e3bc619a20cd3b4d51ae18b504618c79fa6d8b5))))
(br 207
(br 209
(ke 5 7 0x1c537de5624c889eafa1ce3346fb1638a5f4c6b1e3826e579)
(br 173
(ke 3 3 0x595c563cbc99d)
(br 233
(ke 4 8 0x19a574589c11c563d8b322584574c699d19a70579)
(ke 5 9 0x1b6ae99e66b8a73421dc11b6f397917137c2dc2c4cf63d8b))))
(br 158
(br 199
(ke 4 4 0x1b62fc1aa669be4b8df17a2d4d7)
(ke 5 7 0x15d30c7685b55d3542f45c8cd36c166c59ae19a2a4df05e8db0b53558b18b1666685c8cd37d71))
(ke 5 6 0xa28738df5b4bb3225c99137c644a09526d8d182a56d28a6d97e0d7aa668c37d8f644cd))))
(br 207
(br 174
(ke 5 5 0x346c0b3a37ce762cc785f8f296a335790b909b334c9)
(br 184
(ke 4 4 0x17d6c57d3553d7143f59d09eb8a674cd)
(ke 5 7 0x7a941674be952282c5977675c10c919d7057b17d38ac78ce85a9be63cf9)))
(br 200
(ke 5 7 0x16a35e37ccd334cd2b42a4971af37cbf0bf12a3e4910d3baa7056d1a51be5b58f)
(br 158
(ke 5 6 0x5f8d71c639c36ab886695d674d50cd63c2e4186549da31e6a83b4c3334df)
(br 179
(br 111
(ke 5 10 0x62ca0b164e4bf8f2af65dd9d3022fe1d5675793022bad0ada1e55ecbf8e294162cc0b6a1522d57d)
(ke 5 8 0x7c84b9ceb68ed0b13d42ec3f9726d8ce9aa16d2a4c90ae99233a5b4ae8c31de5f99a0ab39cb5))
(ke 3 3 0x3355d324a096d)))))))))))
(br 195
(br 140
(br 173
(br 121
(ke 3 4 0xb51bf5b5672b44759f)
(br 88
(ke 4 6 0xcfb0a704bc9b118b6546f589)
(br 209
(ke 4 6 0xde9a14f4deb8a614b697d0c50b559d89)
(br 253
(ke 5 7 0x3359936c7c86d97a30a5b4ca9ce17919f62ce30f12fc738669b6cc8499aa3e467d8537c9b)
(ke 3 2 0x1be354354cd)))))
(br 170
(br 198
(ke 2 1 0x5a8cd)
(br 121
(ke 3 2 0xb694e2d51d)
(ke 5 10 0x19a5b42b236c9b13e2dcc517a0c136c9b16a8e8c798916ab686a84d9b62dccd7ec18963dbb1bb67d77)))
(br 171
(br 103
(ke 5 6 0xf12c4608e295968cb6b3263d9f36a595a30ad2fa58b663622b4cd)
(br 106
(ke 4 6 0x16a37ed197960c9f17613633e6684996a718e7)
(ke 5 8 0x5f45e95ac19ae1be598498d72fc24cd117638cf91b305d9fa408d9afa1be4d8628c1564e7)))
(br 177
(ke 3 3 0x7e8d519533463d53)
(ke 5 8 0x322c28f0ada6a85c8cf3f467c2fa739fa5e8654ceb3e66ab233abc85646f99f62c37d7f1915e565)))))
(br 126
(br 115
(br 111
(br 100
(ke 5 8 0xae9593062daad9361365c85fcc89361f4a71592b6578a1)
(ke 5 9 0x1e4a7205590810792b4db0db28459456d7d2e25898a0811e4679720b1314b5))
(br 100
(ke 5 9 0xa74fcdb3062da58857ace15eac8eeafe2b26784d8af1062855b)
(br 221
(ke 5 8 0xac95b1b6d989b1461ae56cb74fc2dcac93e2b65785fd5915959ccf)
(ke 5 7 0x4fcc51ae2ae22d7f15e2bc6b98236c2bcad8ac9666286b8af1b65e8e2166564cf))))
(br 120
(br 118
(ke 4 3 0x19a669c63355b33c33d53)
(ke 5 7 0x33428cd72d4b2afa654950af28c166ab8d1ab66685baba678b8a827a8b8aae5b471855ccf334b1))
(br 103
(ke 5 7 0x449912b21462acdf0f513e13e669b608536c36c81152588234a335cc9)
(br 90
(ke 5 8 0x2ccc596233424daf37c56c5b58335c2ac5bace648e3)
(br 109
(br 85
(ke 4 5 0xa9ab24f8a715326cb693e5ec62d65574c9)
(br 80
(ke 5 7 0x7a91e5e84d8a96547d0973d4668379525749f30a6451d09f2c4c9)
(br 79
(ke 4 5 0x6b84298a2da3e98a35c4d8a762cc9)
(br 160
(ke 4 3 0x5e8ad37cc90c90973d4b1)
(ke 5 6 0x28c4d94625c519beaea3a12e3164daa619a2ba8e94e0ce8de4d8ad8df0629363798f25cb1)))))
(br 100
(br 111
(ke 5 9 0x4f9365484d92e13e578d629c614b698b24c2ceae849ab2518ae835ab2284b395609b0932c4204a31bd5b)
(ke 4 3 0x9f56c9f3349f6fd7f564eb))
(ke 0 0 0x0)))))))
(br 182
(br 91
(br 191
(ke 2 1 0xb3959)
(br 172
(ke 0 0 0x0)
(br 170
(ke 3 3 0x7398918d35463d77)
(br 174
(ke 5 7 0x6246ad8d312d199d18169dc50c90b39e2c493d63c63d77)
(ke 5 10 0x68cd78355c963c68c9fb129eb46664ce8d563c6f4c7afa6540ad4fc5fb46c189e98969d5b)))))
(br 77
(br 199
(br 173
(ke 5 7 0x35c35cd519a718af324334f30c90358932d4d537c504db1551995e4c489c9bd34ee08ac9c9674bf)
(ke 5 9 0x2ae3ba768d51bf32471aaedd8718e49eeb185f99b56455c1e5bf5543246d8d99bb554c18c4ac6565c7))
(br 159
(ke 4 5 0xe2b1269cc8868cadb8ac19b3)
(br 111
(ke 5 9 0x324d389f2ae39c6ccbeb32192354d18e756439caa8c92c6bd8a0860ab2c28649591bf36d5d)
(ke 5 6 0xac8db55c2fd7b07999236d5d0a91923b4acab61994f430a665bf5657f))))
(br 70
(br 217
(ke 5 8 0x19537ec88eab2a0f36fd9931af08548b53323222d4bd18d3353109e991191635572b459d89)
(br 190
(ke 4 4 0xab8b52ce62cb556c30559)
(br 136
(ke 5 8 0x7bb3a55cf72b2cc854b122ae56454b7264456c5e8d51e619d574c933437cab)
(br 172
(ke 5 7 0x718bf1ce0da18242a62cc99233c6a99adc86a8e70c193e304c968c334b1)
(br 199
(br 189
(ke 0 0 0x0)
(br 49
(ke 5 10 0x17e759a2334ed1bf37c7b8649c62ac38cb10d39925e87b9b917e334bb9aa1ee56cf3)
(ke 5 11 0x6ac6247259d68cd39dd39ac487bb822c6c69911dd66431ad799955c55d9519115d3dd9d15b69deb)))
(ke 5 8 0xb39770bf2bac1866d6719b4f4c88d3b0676860cc919aaab2260cc97ecb18df18c3b57b))))))
(br 84
(br 170
(ke 4 8 0x1b6628c93cc5e87996a63417a325915dc624cd)
(br 173
(br 100
(ke 4 7 0x4f9462fc588deb063362c4cd18369c59cb5)
(ke 5 8 0x33c9f3b4850d72f46786d96215a19e6fd673ccbf0bf0bf36c971891e63b4f1))
(br 100
(ke 4 6 0x191162df858b3616a8e8c68cd5dd57)
(ke 5 6 0x1ae4f8cf1bf15a6d85dccf1627883b4cf162689ae5e8ed0bf36d410cf3c563))))
(br 172
(ke 4 7 0x1223043c9ce06d304bf19a33aae8c9)
(br 174
(ke 4 6 0x1e63cddd31e79b8ab38c49b660c60cc9)
(br 102
(ke 3 3 0x589e21625a8ab)
(br 109
(ke 2 1 0x2c4c1)
(br 193
(ke 3 2 0xbb95a6255b)
(ke 5 7 0x55cbb8429571555dcbf0d72c4b19da37cbf2b6798ab0df3242b6c48d5162788be95b39d67))))))))))
(br 196
(br 84
(br 102
(ke 4 4 0xc68f333aad87b963554bf)
(ke 5 8 0x59c2f59d23a1bebe8e0b7a2face97e1be5aab60cf59d8d036cbd474c6aaa17e6f53d))
(br 77
(ke 5 9 0x5e8dd99aaa9a316a6a8df0b5342c193d0b71e637ccd0cd36d5b0cd2a658d910cd1556657f)
(br 91
(br 120
(ke 4 6 0x2c6aa99d0d16f42d57d31a1676055d)
(ke 5 9 0x5e8a99e639d5d3224f41eab393d162ad9552d42b43463dcbf6c45599a16a57539))
(br 98
(ke 5 7 0x8e9e62ce79922678f91625a86f99a5f8574ad95a5f4e71672aa2d663d5b33a37a6055d1675f4f1)
(ke 3 2 0x15d6d4cd3cd55)))))
(br 189
(br 170
(br 121
(ke 5 6 0xd53dc7697e27d6313e11a5f99a1ce354af2ec2d4a7)
(ke 5 8 0x36226c654ed0db63cbf8db26d1d2ba3621be5fc3dccfb6263c9b3343bad88669bd65577066b2a63d9d))
(br 191
(ke 2 2 0x1dac293d)
(br 169
(ke 4 5 0x30aacb1663cce837a5fb7ec88c186859d645af)
(br 177
(ke 1 0 0x167)
(br 199
(ke 1 0 0x179)
(br 174
(br 111
(ke 4 4 0x1366294e4d9cec1b8a4d8ce94e64977)
(ke 5 7 0x1e6c5b4261459d790e493d69c69d9d0bf1e6e2b5e1a32fc36ce71d64f8db1ce3465f8f33259f))
(ke 4 5 0x4db0a7693d0314df3057d167165324cd)))))))
(br 190
(ke 3 3 0xc79593162722d567)
(br 170
(ke 5 8 0x33e6d8df1ce1712d4cc9e68e8bd0665633cc5599a1bb6fc71d8f33e5fc9b)
(ke 5 6 0x644b38c8b16b28c916a19e39cf137a335671a3594bf55c65559))))))))
(br 159
(br 115
(br 179
(br 162
(br 90
(ke 3 4 0x11d3767146ed7f6856d)
(br 88
(ke 2 1 0x7e96d)
(br 92
(ke 3 3 0xb6b4e10a628fd)
(ke 5 12 0x7b2da4095e2acc51a12845d8db062ab62ec5096e3727682445b4af3146f8d12b43ccd5))))
(br 173
(br 126
(ke 4 4 0x2e4b70b928c624d705199237caf)
(ke 5 9 0xb71b616e1722dc970db2c43b4a31da5786297e36c648b72b41fc5e4b71925aada08930519))
(br 174
(ke 5 9 0xbb0fd0deb167158b392d1ada3562da56b1a605a10db176c48634635a15b45e4ef0db62435c5e4bb2dd83)
(ke 5 6 0x3f4ca877b1a6257931a31a5d85aada2da2ed9555c3f583))))
(br 193
(br 188
(ke 5 7 0x23a0f2768e28c557434e9cb7268c6fc9b714bfada2ba1626096d3bc30519)
(br 58
(br 174
(ke 4 5 0x18b36c7e90a68c624b68c596d36c9b064b4a2ccb7)
(br 173
(ke 5 7 0x1bd32a1b6d3b16b68d28fd46415ed296d31412e7e9a162437a5e8ed1fa5b4b7)
(ke 5 7 0xc48648c11a12d56d694da9c10b562c8c84c5a532a7e84d98b68d57)))
(br 45
(br 77
(ke 4 4 0x17e75ddf2fe67da10fd17e67cc9)
(br 182
(ke 4 7 0xbf2a6d79bf31656cd197f)
(ke 5 6 0x2546484a98a1465c9b6989fa2dc614c5abad28574c696e3f5890db0ad2dd19)))
(ke 5 6 0x23aadada17ade8d7abac5b125b4d198b322628b68c10db57531))))
(br 109
(br 191
(ke 4 6 0x366324fd3127e97aad8b29822dab0945)
(ke 5 7 0x2f46291914626d8b3f469d6d19f62417a518c154c14e316cf9913f557))
(br 95
(ke 5 7 0xbd584192cdaae11955d5719268c5749b2f26285b95e2442f49b314768c956d9f)
(ke 5 6 0xbf9921925e8df6cc648b0afe366ab83f45e9020fd55cc967cb1)))))
(br 140
(br 109
(br 102
(ke 5 7 0xba156588bd156a99832c6da8ad96767c1a24a963112285890831532acad)
(br 126
(ke 5 7 0x2858913e12e60829cc52c42b66289b2b454c285891522c45696e10a097474b693635cbd)
(ke 5 7 0x12a6090a304c54742c56d069d6d304c695a19f3145698d0b95b4a919f1532a4bd)))
(br 106
(ke 5 9 0xab2d4609627184199a2fc22224cb51821563128899a6f8608cd3bc08a17eb199a1565885f95a5b4f1)
(br 91
(ke 3 4 0x474eb0cd3bc718d7)
(br 124
(ke 5 7 0x1826f8b38932fd832d42a45897a152304c504696a688304b51832f4e3)
(ke 4 6 0x1573bc6b99a0d13ac2c5b5312669be2f511)))))
(br 120
(br 118
(ke 4 3 0x34a21cb718a5f9fa57ada2dccd)
(br 121
(ke 5 7 0x1670ad99ad285bab6668235675746a8688cd2b5890c7aa656c342c4ace5fd6d)
(br 100
(ke 5 10 0x27c578b3106bf89b1de2dd7915666ccd16d19ab38ae87796d3345697e08d25c718a09de2fcb1)
(br 88
(ke 4 5 0x16d6249b5b58f2d62dc33571)
(ke 5 5 0x5b42dc7799a6255d0ef334bf16e1eec7adad196e25458d6d0b733433424d5d2fc9b)))))
(br 95
(br 119
(br 102
(ke 5 8 0x1e410a3797a31a66c3c9da60c6f23a306439652a66483b4871926a85e4f70c529cb7)
(br 104
(ke 4 5 0x851522bc3d45e8d606d2bcc50b396e2f491)
(ke 5 9 0x8d3b4498769561532a4b399209359c312b3aba5fc9324432a489ee3042442449b60cd5)))
(br 182
(br 179
(ke 5 8 0x6154116e7a8870db474689f236da716e505a11a765416e3cda136636d89)
(br 193
(ke 5 10 0x376166d38988758db7ac6b6bc3549b54c634d08ddb1e31ad3aba34ed18386e0b4ead97f)
(ke 5 8 0x68d9135e1eeddb4e2f2dd875b22538a99a3376d58c487c8d555cf763c15d15a6258f6ed5b0d098936d7f)))
(br 196
(br 84
(ke 5 6 0x56cb099a56cb199a7989f3e4334f316e6b8df060c6f2f4db)
(ke 5 8 0x36c35cae9aa0da2d41aa4896116aae98a3324684692226cf317a354cd0b51d61d658cb38f7334b7))
(br 98
(br 193
(ke 4 6 0xde5e45a95b47468d5d0b7335a5)
(ke 5 7 0x674b8ace33abf8ceb1e2f22c2b586f13e63d572c2bf8cf9aa66d7f31e60467ccd56da5))
(ke 4 5 0x2825846b858c9735435466ab62b63555d)))))
(br 100
(br 126
(br 109
(br 85
(ke 4 8 0x15d60cb08df93663d5314ec58aead65fc57567)
(br 75
(ke 5 7 0x2c4ab8c7aa65fc1acc5b0629c1528e9652c22c55b15b1d360c2ae8e95316d6fd8b16d5fc9b)
(ke 5 7 0xc527c08ed795a0c560c9b0b593e2b64d9062ce20ca310e584a91360fa284cd31628ca7)))
(br 111
(br 179
(ke 3 3 0xd628c890d65595b)
(ke 5 8 0x53b1e28c29cad99a2aca914666c1de549622da2e45192e16266c32a588b925d5b0a357583))
(ke 5 6 0x12e59c5fcad8c894615667caeb067585396e668ab10e2c4ef)))
(br 119
(ke 5 10 0x2b4b106355360ca90ab952b3820d5d2ae60cb28de598bb15e38666c4394e2dccd)
(br 182
(br 102
(ke 5 8 0x15b0e314ea9871aa656c6ab1e59c8302a583081152c7aa655854c5b88d1aac78bcb0659d5d)
(br 179
(ke 4 5 0x36c7995e28c2d4971566f8c1)
(ke 5 6 0x60d832acbf8e1b1e15363c7ad8325c63c2d58318316a5496234e15a15a428a991d3d4214bd2a4db)))
(ke 5 6 0x23a2d4ce86d86db3ed295d1a519a25c7196a3347996259cb7))))
(br 109
(ke 5 7 0x54856b120bd5b43125e95217a2a4b725c1532f47695259cab31263c6bd8b2ca2ceb697a2acfd)
(br 107
(ke 4 4 0xb6b1e5acc5ada3f56716d1fa2dd83)
(ke 5 9 0xb51eeb68ef0c192255824cef18f25cb709b2da5a8ab3dcd51d605896a6a9c60b50c19672d56d354df))))))))
(br 179
(br 123
(br 119
(br 95
(br 94
(ke 2 1 0x488cd)
(br 106
(ke 5 7 0x48b1a50895245772c25dc932c2564af0af1225885598208b2dccd)
(ke 5 8 0xa115a5695930cc79522bc8d04192a5b99a16e608568f52c4334d1)))
(br 120
(ke 5 6 0x20cb11762bc33cab0cd12a5c5452ba6a96e19a1a25685b9aa2acc3)
(ke 4 7 0x504af156bb9226a86797a304688cd)))
(br 189
(ke 4 6 0x2d430cf10bf6bcb72b26a85f8469866f8db)
(br 182
(br 95
(br 171
(ke 4 5 0x1f2468a933c2b4d50ad2c46bcc3)
(br 177
(ke 3 3 0x34ebeb766cc69d8f)
(br 225
(ke 5 7 0x56b1e2fadd8ddaaa17a12ea28fe2a4554b70f51aa33559)
(ke 5 6 0x2eec197757417a88b7e376444e2aaa15d3547991addb1e0b1354b7))))
(br 111
(ke 4 4 0x688d519a30cdd96a2e541)
(br 120
(ke 5 6 0xb535c2d4af18631e2a58f2d47a8469a2678558ad0b72bcd5)
(ke 5 7 0x1aa16e16e5b9792c6d795e1e62dd552c655ccf0b72bd8f2d4354ab))))
(ke 5 6 0x5485aac619a54a3a19ac685b97aaa8354b51af3c55d))))
(br 177
(br 95
(br 196
(br 102
(ke 1 0 0x18f)
(br 198
(ke 2 1 0x5b8db)
(ke 5 7 0x2d42d51d17d2f469d8f7546e4b53660c7ab6d39b37256d0589aa18abe91d0cf1aa5682a4f52f5bd)))
(br 140
(ke 5 10 0xad36c6a824d8f17d30c474c116a5b4932b26a86a8ad36cdf0498bb3546d8be9a27982dccd0cd30cf1)
(br 182
(ke 5 7 0x32a645a712656cdf66ddf1e31bc5bb0655cd3b5e2b633c68cd7b4ec78be87cb1e69d7f)
(br 91
(ke 2 1 0x19f5dd7b)
(br 84
(ke 4 5 0x17d1773b59523a5f4334ed0db2f4c5)
(ke 5 7 0x1da176798c19861910ed17abdaaad98851e22443b4bd99aca8d98bd5f4c5))))))
(br 75
(br 109
(ke 3 3 0x6fa3232437cc1)
(br 91
(ke 3 3 0x17f1863c4d1)
(br 111
(ke 4 5 0x3121865a8c50c31f2c68b116a6aa322b65ecc9)
(ke 5 6 0x5f4c19890f31a22da6bb5e0c33459f0d11e26a8f91eb5b47ad8935d8f))))
(br 205
(br 111
(ke 5 8 0x306598619a32d48f1162cccf061ada324c491924c11917d2d5df30c5b4c91df24d5b)
(ke 5 6 0xd71893ccb50bb3247e97d3f4629bd5f4c7ada2ae67db33c4cf))
(br 215
(br 65
(ke 3 2 0xfd35c504db)
(br 55
(ke 5 7 0xa98c30c90b56ccbdaaa2d46b9f22a66d8f346432aa99e20cf35c324df1b65b541)
(ke 3 3 0x63cc93256d0fd3c4cf)))
(ke 2 1 0x63ccf)))))
(br 96
(br 189
(br 170
(ke 3 3 0x1c53626545dd9d)
(br 176
(ke 3 3 0x19f1be3bcb719236cbf)
(br 174
(ke 5 7 0x19230cef0c91bc5995e37ce70db10a3463797e1a7684324234df6c45f5bd1ab67577)
(ke 4 5 0x649ce15e5f8ed0c90c939cef0428b11acdf))))
(br 119
(br 156
(ke 4 5 0x344678b10af1da7382a4ed30c39cbd)
(br 93
(ke 3 2 0x2b24495e334c9)
(br 68
(ke 5 6 0xae8ab9661922acc360cb32ba17ec18355c32acaf3b4bf15630dab1aca939cc316e21c2c4509062accf)
(ke 5 7 0x39caf6ac618ae8c360c8d16e2ac4445b9aa30c2dc5599e08d1ac668cf32473))))
(br 140
(br 68
(ke 4 4 0x678db19939c11a549be0c336cbd)
(br 111
(ke 5 10 0x6196a186c18cf2ae4758f34269cbb8c315725c5692637aac86185f8e62d55b)
(ke 5 7 0x17d39c9718667c7899e3e433c6d9a21e26a8679ce398b5)))
(br 126
(ke 5 7 0x6b8d795b33e2b62257f39c589ce36c448449561526499e0b739cb5)
(br 182
(br 91
(ke 4 4 0xd13c43c4cf0972fc5fce7)
(br 98
(ke 5 6 0x15d05f9b64b8b3162738e615a1623e4972ba9c86b8be9ce37cb5)
(br 84
(ke 3 3 0x1be619da34e648f1)
(br 90
(ke 4 4 0x1b31be1be4986fafa1ce37cc9)
(ke 5 6 0x1be17e9c8679e22726cce705f9da574931866f8579e215a6ac56caf39da7)))))
(ke 5 6 0x332334475bd1be2b47365455c69c73b3ece8b502d4e755d7d))))))
(br 87
(br 213
(br 173
(br 199
(ke 3 5 0x3cda75b4bf12e3f5eb)
(ke 5 7 0xe72da342c59bd32ab6b7e2fa615bf5b479837d7d315a70f11e65fc7396e0b739c6f8ca96d324fd))
(br 162
(br 107
(ke 4 6 0x972d47885f9f2b68be9ce2da5b8fd)
(br 115
(br 91
(ke 1 0 0x1bb)
(br 118
(ke 3 3 0xb96e462977)
(ke 5 11 0x689a12fa2da388b33147e80f63c98a568b90be98a5a8628ad344811bb1661666788c8c53446f)))
(br 106
(ke 5 7 0x2e2498f12c42fd771773b420c7684997e7982327997e5dd6d23a589de498cf0f32d58f)
(ke 5 6 0x16d17d314cf3c45b45b4ef2da5f99a19a629da17730c334ef1773b4d1))))
(br 160
(ke 2 1 0xa9654fd)
(br 170
(br 119
(ke 4 5 0x3b468a3a2f4c90c79226a97e21cc78b7334324e7)
(br 140
(ke 4 6 0x6f96a8e85aada6345e8cd)
(br 91
(ke 3 3 0xcd3c4768e7)
(br 182
(ke 5 8 0x1867686a97e2a4c912e2ac63cc69772fcdf0c33c43345f9e632a684e7)
(ke 4 5 0xcc97706499aca8ab3147986297e39db3)))))
(br 126
(ke 4 6 0xab19a648d719e18a2f45b4c939c3258f)
(br 119
(ke 4 6 0x6896d444789aa33463c5f8f1324324e7)
(br 91
(ke 2 2 0x5dc798e7)
(ke 5 6 0x18a6f8d51e61be648714f10bf0c9314df04996a2fcf35b41a76847f38a2fa2ccc51be325a15ece7))))))))
(br 222
(br 225
(br 111
(ke 5 11 0x62c464c4ba618a5a86b83d9da464c4b1e3b4be9a174c6b0ad1fa314625d333c31454b0634ead98d)
(br 188
(ke 5 10 0x74cc5514788a29ae31e6a87156d574514ed0a295d354ef0ef33460d5b)
(br 56
(ke 5 6 0x1925a87398a18a6b8be8ad34439cbd1a7058a8ac78b70f3564d5)
(ke 5 7 0x1aa0b53546b9261dec187e8488ab464628a933c3cc668c32fab69e23bc2c4669522b639c779593f4c9))))
(br 189
(br 193
(ke 2 1 0x554bf)
(ke 5 9 0x598d51ce1ce355791590cd574c92ec314df1a2d082da5f95a768bb992342ae82ac739be325590cd3cdbf))
(br 207
(ke 5 7 0xd51d337c931be6ec24dd311956cbf041b76d78c591918b74cc48dd85eba6d98dd9d356ce7)
(br 215
(ke 0 0 0x0)
(br 193
(ke 3 3 0x5b55b39c39d41)
(ke 5 9 0xd999e6f86a9de32433dbb2acad862dbf06fab6bf92e2b617659869d5b3242cc6ccdf0fd3258b15b6ece7))))))
(br 204
(br 189
(ke 5 8 0x28a324bb0bb312aa8b68fd565b92ee19a798acaaadf983)
(br 225
(br 211
(ke 5 8 0x625bf2da1de5f9261fd45066992514bb17760c1867eab22b25b55b)
(br 172
(ke 3 3 0xceb226296d)
(br 173
(ke 2 2 0x37cc199f)
(br 162
(ke 4 6 0xc5971474a08d516ac7868afa2ba5f577)
(ke 5 5 0x18d33a1528e8c7ada2da30c3558d2d4ef324fd3bcc93f4890fd2d45dc2d58f5b55d)))))
(br 207
(ke 5 7 0x3546f8e9b5edf9bb1acc5ba61faad8beb1273856d8915b74cbf0e99ce1da3ccbf0fd565b3)
(ke 5 7 0xdf9d351474d5962c3167387eafead8dfb662b256d83))))
(br 115
(br 173
(ke 3 2 0xc59fad3b122dd9f)
(br 100
(ke 3 3 0x18d316ae959)
(br 91
(ke 0 0 0x0)
(br 172
(ke 3 3 0x17a6f8b3314574d5)
(ke 5 7 0x1fa6796a3141ac3fb7e0b3314bb15d2f4810dd8fe1c33145eb660b33147e87f5ec6f)))))
(br 124
(ke 4 6 0x11931a5a8c519e2326b8d5)
(br 106
(ke 4 5 0x24c68a8a2f45ec325a75743ccb5)
(br 121
(ke 3 3 0x6496a314d7)
(br 107
(ke 2 1 0xad893)
(br 111
(ke 5 6 0x16ad986695624cc519a2fc6896219e1225b4c50bf56cc309315d33cac8b6ab62a4c9)
(ke 4 3 0x17e5e8cd3445faba344c9))))))))))
(br 204
(br 51
(br 95
(br 189
(ke 4 6 0x514379866247999a5dc5dcd5)
(br 213
(ke 5 8 0x19a654a999a61b2a31e48877a8a5dd190ef704514e9b660668c31aaddbfe6756d)
(br 225
(ke 5 7 0x1192da2dadf8ef33c33d6d63c3cdb31d32b663d890ab60c57577)
(ke 5 6 0x31edea32dd877b4632a0cf2a5bb5b4c182ccc18de68db3))))
(br 85
(br 189
(ke 2 1 0xac955)
(br 200
(ke 3 4 0x2a6649fa1be8c96d)
(ke 5 7 0x312678598c937c48b5e5fcc78c48c7b862e86a8cd1926fb7a1bf1b36bccf0cf5fc73)))
(br 215
(br 189
(ke 1 0 0x155)
(br 84
(ke 5 8 0x7c8ef3251d17d30cbb8648c788cba667aa62ee54cf10e099ea0989)
(ke 5 8 0xd52cc334c517a2ec648504b318678837cb325c16677877986186628619fa19a5d8618bb624a1)))
(ke 5 8 0x23263c3342f4cf1767797b18f18a518a90cd284314509e2678df70c3866f9bf2fe3bc97))))
(br 60
(br 111
(br 102
(ke 4 4 0x15b464598c9324852ac1acc315d5dcbf)
(br 100
(ke 5 5 0x85474a3314c31567e8474a30c3314b50519fa2d4d7)
(ke 5 8 0x16635c2a45a8d530c2a439c234c31aa5a8aeaee214bf05a977574b69772fcc30b5142244e71da354c5)))
(br 119
(ke 5 9 0x1aa6a8b711a2a4bf17619a6282f6c18bb334c30a29767382541fca91862dccd1562ecc9)
(br 106
(ke 4 4 0x738bc879b1e478ae9193ccb50f3334bf)
(br 115
(ke 4 6 0x5a87f3141867e992bf85aaf22ccc51da324bf)
(ke 5 6 0x1568c99a2b4334ed03f9b66485b96d042952314db2fc1e65f85f99a08d3f4c90c92d4d7)))))
(br 119
(ke 5 7 0x33c359be619520bf2a4254913143d4234a90913b4244ad3442542fca91422b4cd0cd15d3c4d5)
(br 126
(ke 5 8 0x619cebf839d7f36c39cd731e598f517a2542accd0d72a42045498a678508284e7314df)
(br 140
(ke 5 6 0x354cf1ce3358915a354354cd0cf33e619e20ad2a48898636c5599a354df)
(br 182
(ke 5 8 0x156354669be19a428768ad9be548b52fc1ab5fcb503457d2d4cf0b52446f9ce1ce3542d4c799e5fcf1)
(br 91
(ke 4 5 0x6dc2fd9f0f53c47a99e2aadbb1a3cc738f567d89)
(ke 5 6 0x37c7a8cd17a244c497e2d423a5a98939c31e489b33c4c5))))))))
(br 69
(br 213
(br 182
(br 191
(ke 3 3 0x6bc5f8a2b36097514e7)
(br 211
(ke 3 3 0x336589ce6f8ef)
(br 199
(ke 5 7 0x6b9be3bc5a8688df505412adc3785af54c3ced7b36de9390972d5c5)
(ke 5 8 0x3361a12fa67b760c32fa6795d675df17931a444b366c17a5a9816842d57d1c5655af))))
(br 140
(ke 5 8 0x344c31e60bf67ccf09735c3f4669b60911fc12278af22cce70fd0ad186669be1be162678569a2354ef)
(br 119
(ke 5 7 0x4895d0b7186669a23146a8cd5543666a99b3c433c628d10c52ece70b10ad17d3d4d11be35541)
(ke 5 6 0x36cd79413c4cf0d739c186a09be1be7387397e4883d9fa2f4c5))))
(br 207
(br 115
(ke 4 6 0xd517a2d46ecad2f237c1be619790b1244c5)
(br 95
(ke 5 5 0xa90c79be6282c4f14645892630c2c4851625099e2dcef)
(ke 5 7 0x3121de142679062a4588b533c33cc30c337d9b0df16e3bc97)))
(br 171
(br 90
(ke 3 3 0xb697d39c33db3)
(br 140
(ke 3 5 0x588c31ce354688bd)
(ke 5 7 0x186668b11ce0e73bdb30bb1aa4897e2c466ada0bf33c5e82fcef0cf5b4ed2a42fa738cf0cf2f4fd)))
(br 219
(ke 5 7 0x56c0e730d5b37c6bdaf2d4e75f4cd98917f6cccf0d10a90a95f4cf1aa334ef)
(ke 5 8 0x66cbe9b331669cef067b42ef8d3b5e0cf0cf2c4df0cf3660bf33cb70bf3bc314464cf37c5758979d8f)))))
(br 111
(br 85
(ke 5 5 0x1aaae8fd574c919a5b454b161927eaa619a17e7685a9aa32555)
(br 95
(br 173
(ke 4 6 0xdf9a710a63cd18cd96216a33519)
(ke 5 7 0xc928c7f0cd5dcb09861ce3255d1ac1ac2e47f36c2da5a9190b557493))
(br 115
(ke 5 6 0x5a95b2b4574c930c1fa518468fd30cb90ad986628b3)
(br 75
(ke 4 7 0xc515ab694128c5c83d98a2c46d8649867e919)
(ke 5 8 0x324518de2cc21c3f55b17f2fab68fd2d41524999237856c6f464c3)))))
(br 119
(ke 5 8 0x5d85f8b711930ccd0950ba5f8b70bf54ca912e19a5d9921922dcd5)
(br 95
(ke 5 7 0xc90913145eca90d51f236c73a320f55eccd0b12a4429b61522d4669ae2ee6a8518c939d6d)
(ke 5 6 0x971ea618d79b6cf8d70b539c39c1926daaa3ba5547f11956d7f))))))))))
(br 171
(br 123
(br 182
(br 199
(ke 5 7 0x1aa27c6b8b10e32f4234d999e5a99e35c22ccd1a23e435cbd0dd936162778ad354bf)
(ke 5 7 0xcdb4217d33c6a9e21aa2b45882f5a12d5af1bb346c697d66c23cb197d6bc66435da35dcbf))
(br 94
(ke 3 3 0x4f89b334bf)
(br 95
(ke 5 7 0xaa93e26c24ca12ee45b1e668509aa2b4cf3365accd152344569861a2354b1)
(ke 4 8 0xa1102508c32eccd0d12b430cd51792c4f1))))
(br 96
(br 119
(br 193
(ke 4 5 0x35461b86768b12fc6f12e1da30ce7)
(br 158
(ke 3 5 0x91464cf06f30c5f8e7)
(br 172
(ke 4 6 0x5fcc91ce2fc5c4c59620bb62da30bf09139d6d)
(ke 5 9 0x19e18617e678bd1da0a730c29c6f67c4d8cf0791ac66cbb27cc90a717f2fcb5aca668324cd1ce2fcb1))))
(br 140
(br 204
(ke 5 9 0x2b4ad1267c8d50ad2f461a7a13e634d989b67c09f4759f1aa5b433cad2fc67c1be26c6f30ccd)
(ke 5 9 0xc78cf37c7395a1c63e4d192e30c21c4f8b598f6cc4db3e09568c688bd5645b553))
(br 126
(ke 5 6 0x1b61e2478ad39c5899e18639c9f0b12d45fc6686b8e727c5884d89f36cc9)
(br 77
(ke 5 6 0x2e25f8768c33c42c45aa622d466d5d5b42fc9706695d6ec57559324df)
(br 84
(ke 4 7 0x1f23b44395a3144f9b62c4788668668ad27cc9)
(br 98
(br 217
(ke 4 5 0x60ce71bc33e7399e346302398b12fc39cb5)
(ke 5 5 0x1aa33c564e716a589ae498569b61f24faba5b46698f18cbf))
(ke 4 5 0x19a564ac8c63326693e4e42f4b5)))))))
(br 177
(br 126
(ke 5 6 0x2b667952588c33c43366fa3219e19e588c32d42da31ec8b5e66cc9)
(br 140
(ke 5 7 0x18f06697e758d504997e30cf117f0bd63ce309724c7c96a1366685c4d519a5885a8cd30cdf)
(br 182
(ke 5 6 0x6ed952fa66c66d3d05a85fb5e9eb1e0f499ed7b1acd82fdc963d91)
(br 95
(ke 5 9 0x11d2a4488b56647348eb461da669770ed19a3c4cf09cb4a34ade9951c15f58f)
(ke 4 4 0x32433cf11bc66c399924b8be8cd3c5a5)))))
(br 204
(br 60
(br 90
(ke 5 7 0x19a6a8c506f98a5f8629f215b3f4c9060cc56cc23a5f4c527ad29ce0c9334774d998f6456d)
(br 102
(br 140
(ke 3 3 0x16b1c637c889be2ecc3)
(br 80
(ke 1 0 0xc3)
(br 100
(ke 5 8 0x29c37cad29d8b30c6bcbb1af2cc27cbf09f15abc9de1de26cbb8778de2fca917f31666cc78c7ab26456d)
(ke 3 2 0x469de6a8a73bcc3))))
(br 106
(ke 2 2 0x933bcbf)
(br 100
(ke 5 7 0xad0f51834745551d6f4bf322548c7854afa1772fd915b411a6f8c518b2cd59)
(ke 5 8 0x36cbf0498ed2fc23a3789b36cad12e2845646d94e2445d8bf39cc5)))))
(br 69
(br 126
(ke 4 6 0xa136cc50db2f42f4cd05e99a548b5)
(br 140
(ke 5 9 0x5488930cdf0d53bccd06f8c6b1e66b3e2141be6696b31e488b5)
(br 84
(ke 5 7 0xded98214cf3bc66ccf336d797f5b46cd9f2fc3acb5)
(ke 4 5 0xb5033d3d2d56d2fe46b1e4f8c33bc33cc52fccd))))
(br 126
(ke 5 6 0x31e33dc30e199a25cc93ba63c64b2219a9eb5e2f4628a11925d862daf25ce7)
(br 84
(ke 5 7 0x5f98632424415ac7a7a678cf3bc618e309b3b44f8bf3bcc1991324cd02b4bf5b4db)
(br 120
(br 98
(ke 4 6 0x17e33427cc30b333ccd146dd830c7699a5b591)
(ke 5 6 0x15a6a8cf1aa5d8ad30ccd0d51922b4bf3bc2b46bcc78bf3356d))
(br 102
(br 140
(ke 4 4 0x2fceb63c5f8a13bc354ad)
(ke 5 6 0xed0ad056b1e5fada2b5c309f6bc60cc1b76bf97e19e16629cc963c33c2b4bf284ef))
(ke 1 0 0xc5)))))))
(br 140
(ke 5 6 0x3e5a168c54d8b0ddafecd97d0d50589de678bd0d73e58f)
(br 199
(ke 5 9 0x3acb51de0d533c2c47795b5b43549b0db1f227d1d13e56c7cb3654c588d5314bf)
(ke 5 8 0x5e8b52fa3f462b5e2ba3f59f0cf5fce70e73bc5745f59f0c50ef5fc66d6d68cbf)))))))
(br 187
(br 123
(br 170
(br 90
(br 196
(ke 4 5 0x474bd2625e9b50a95ac6bcb733463d6d)
(ke 5 9 0xdf1935b4386d099b26dbb322322bd8b6b4ac78668d28fa5b4b7))
(br 95
(ke 5 7 0x244d72f45b45b4c10f917a489aa2da688694b70b75742f4778836bccdb4ac7858cb70bd63d7b1bb5b4cd)
(ke 5 5 0x2ba5b85486696ec796d0cd1be33cc119a2dc609de5ed6b354ab)))
(ke 5 10 0xd51a531eb096d28a19e354d79bb3465f8669792fcd517ad59933bcc48d089899b2fd6d0bf5ed5d))
(br 200
(br 169
(ke 5 6 0x3cdaf70cee86fac606fb3accb1e2f634e33abd963664bf0465af58dbd)
(ke 5 7 0x6f97e6758f19298bbabdac6376b682c65eaf6deaaa1bd2fd99))
(br 207
(br 170
(br 95
(ke 4 5 0x704af18f3041e460ae21861da3c8c15ec5ed63)
(ke 5 8 0x77b361d363caf20c2dc4191930409f324bd982cd9633346f4e7))
(br 191
(ke 1 0 0xbf)
(ke 5 11 0xe70c9312694bf574694cc82fcb70e9850b5e66cc92dc648af18a2f4608668c1354bf3bd5d0e346579)))
(br 193
(br 87
(ke 5 11 0x6691d694c48d7af6156156334c90c916e7387198b2dc6487797b684c4b566f5af1a53125ecb697eae941)
(br 177
(ke 3 2 0x1bed79925fcbf)
(br 204
(ke 1 0 0xdf)
(ke 5 7 0x16105faba70da52fdbb554b0af6156778d18b32fdaf37cbf87783bd536ac5557b05f992ae8555c36dcc1))))
(br 87
(br 174
(ke 5 7 0x2dac7b5e2acf3324ef0de1c65598b2daee98963dc316d2fc2ad93)
(ke 4 6 0xf36ac3cada386e08d8b12c78c498f2fd55))
(ke 5 9 0xaa8ab2323bc5f97f15d63c31ee186f97eb68f2d58aa85b99e3bc5545b4c91c31562fd5d37cc1))))))
(br 191
(br 172
(br 177
(ke 4 6 0xc1465b334e17ad198f3325f8fd)
(br 96
(br 115
(ke 5 4 0xc297ed1b4667dbd1bd30abdaf65b45b4850953f599)
(br 95
(ke 4 5 0x1aac2af6345bd0468d55ed99)
(ke 5 9 0x16d1decc87e97b66c6ab322f6b887792a0ef66cbd0fd2e22f4ab32437637da30b163d19)))
(br 102
(ke 5 7 0xc78cdb7a066d6d0dcb1ebd8f2558bd9dd13ebd8c317b354792fd99)
(br 204
(br 72
(ke 1 0 0x17b)
(ke 5 10 0x6a87adbf3360fa316ee96d205c15f4b6885314254ed39c10a324c52ac2046497a7e83146f8c93f57b))
(ke 5 8 0x2da3b4588c91aa2f4162738c93f43f45eaf60af63cd1863caf705e1)))))
(br 162
(br 177
(ke 5 6 0x33ecc97e23a1526d9f25f86153d0e992ec89aac784f4314db25c33e61826de36643151d2fd7d)
(br 207
(ke 4 6 0x778e31b639d99066dc16648b04d8f3664af)
(br 87
(ke 4 4 0xd29562fccd06ab1ec88b1)
(br 69
(ke 4 4 0xc88e736d994f4c8b5615639db7)
(ke 5 6 0xab17b2fc739622ac5a8cc9ce0e709736dab2fc3cc5f8378b70b72fdab33479)))))
(br 176
(ke 4 6 0x34a63d1d37aaa8c7b6e68c60d85)
(br 170
(br 102
(br 177
(ke 3 3 0x183665892fc6458f)
(br 199
(ke 4 6 0x77af66ad8b0d52ac39ad8b122fc6ad9b)
(br 189
(ke 3 3 0x15e7995e4db3e6acbf)
(ke 5 9 0x18b3cdab1a1156475a12e266dab15b17ec186846f59b7059f0cfb62c4b321892adb7))))
(br 198
(ke 3 3 0x63cc118f2d45b4ed)
(br 182
(ke 4 5 0x17ef589b25d8f36c62599)
(br 109
(ke 4 6 0x37a1da2f6609996e47998a0da5e825cc12151d)
(ke 5 8 0x18f4743246096a30662a3a34a5ec2bc851365e8799da518de8cc82d4f367c6ad8f4746f57b1a53b4bf)))))
(br 115
(ke 4 5 0xb17048c8c36143059f6942fac2b1219f79599)
(br 95
(br 196
(ke 4 6 0x185332579c10cd67469cd70ceb3263cc56ac5f563)
(ke 5 5 0x1712c66199f5e4629853328c8695bb1a5332b18d299967dc1))
(ke 5 6 0xcf8fd3120cc9fa6d8c18cd66cc937c588f32c4c18cd7057138266cccb165e519)))))))
(br 177
(br 95
(br 173
(ke 4 5 0x464d3b4ae08d298a34eb68de95539233589)
(br 209
(ke 4 5 0x49a323dcc48c4a8216635c3126b9ee3156d)
(ke 5 7 0x5845ec585d31af60d5538e67cd78bd4658507b8c5166d7831ac1b5e4c5a75b41eeb68e9b2255589)))
(br 215
(br 103
(ke 3 5 0x36d6d1fa2b47b931)
(br 111
(ke 4 5 0x64992504b10973066d825d414f425cf7)
(ke 5 8 0x1ae2c4e31aec185b99a162282c195e1c61aa504af4f42f4688cd1ae0972dcd53dc74c334e3097504db)))
(br 75
(br 209
(ke 3 2 0x5b51937c50589)
(br 173
(ke 4 5 0x1aa37c6d8d538c6da32336b6989)
(ke 5 7 0x232585851c65546d8aa9be1ae5556171c1be38c625d32d43a66a9e232591)))
(br 205
(ke 4 5 0x15b704e399e1367b85b4f768c392d187059f56cdf)
(ke 5 6 0x5045bb3e4c5a51c90f13f5c11615ec382578eb0f935d19)))))
(br 169
(br 96
(br 172
(ke 4 5 0x19962dbb372b686e56d67458985)
(br 221
(ke 5 5 0x4fada334df18d6dc27c6f9de1de2dadb8df0df2fcb1)
(ke 5 7 0x655190c95b44649717b2fc6bc35c9f2dd1936c4f92e0b125cef0b68ef324df037c8d23a3b4972fd83)))
(br 204
(br 172
(ke 3 2 0x5fb4ebd8fd)
(br 193
(ke 3 5 0x1be64cef554ae98d)
(br 200
(ke 4 6 0x7747756d5e4649be334df38cdfaf66ac6adb7)
(ke 5 7 0xa91be624324fd23235631ab69890c5855ada3c8d597e6f8a72247785f9be2ac6dc9f19ccd))))
(br 69
(br 172
(ke 1 0 0x16d)
(br 95
(ke 4 4 0x2c48c89b36c9709b37dab)
(ke 5 8 0xdb8df1af386376559b614e1196dccf6446441eac5b66c88559b62dccf0ab37dab)))
(br 111
(ke 5 7 0xcd09730ac29fa6d8cd322b68558db574c9024cb15b4bf)
(ke 5 7 0x1832e45a8d50559b6628ef0d70db25c23a4b992354bf0ab17e2dccd)))))
(br 173
(br 95
(br 207
(ke 5 8 0x6ac8e8bd1ab3344f5991d71aa66dbd15e152574554b519a1be354af0f5665891d30aa8c57ccc10d52bda5)
(ke 4 5 0x18a5b5c12da6253d06b9d34f5a71890f32bdbb))
(br 235
(br 140
(ke 5 6 0x12e11d304b7162718f91e65785799e0af19e8e99b0bd355bd)
(ke 5 5 0x579923822bd410cf3c467982474a0b7a57835d3d6ada5))
(br 205
(ke 5 6 0x4f8609c626cd51bd2c467cc92b26f83f4c108b6dccf)
(ke 5 6 0xbd27a564c18648d51e415edfb3223a35427cdf09f36cc1))))
(br 189
(br 170
(br 193
(ke 4 5 0x23adc8f2b56654372d78f2b8ade999)
(br 172
(ke 3 4 0xcd33266cde8d5)
(br 123
(ke 5 7 0x1565597a2dcc10f3334334d11b60ab3bc584b717e668af15d2fc5e864de55b425cb726cd5)
(ke 5 7 0x714e2b32608af37ae98df8bf19d74cde8e2b363e48e94e2f26fce3665911c5316192774de96d645ab))))
(br 174
(br 123
(ke 3 4 0xb7354798bcac25f98b)
(ke 5 8 0x669be35e5fbb26c467d792da67413e6491d1f2f282fdab584c10cfaf20d52fdaf15962caf))
(ke 3 3 0x62d5918b664564f7)))
(br 170
(br 123
(ke 3 4 0x182779562fc79589)
(ke 5 9 0x3562bccd182648ab1911833bc3bd8b33ed2866b1215e6ecbf0c1b322b2579ab1832d43359f0cd63519))
(br 172
(ke 3 3 0x784c2982648bf)
(ke 5 8 0x1af625ab18b474b70c92bccf97e778cf8f162418b474c93127eaba1892d43bd5d3dc69545))))))))))))))
(br 162
(br 120
(br 123
(br 106
(br 91
(ke 5 10 0xc8ace2e258d6d2ba2ba25d8b3445f8ad1812544d8ae942af97905ed91254b88b897957555)
(br 181
(ke 4 4 0xb3ada1deaaada5746a4d11aec698b5c55f)
(br 73
(br 187
(ke 2 1 0x2bcef)
(br 175
(ke 5 7 0x1910d189b63d6d63cae9c12e22dab3b1a0f55c4c7b1619e57581)
(ke 5 7 0x1b35b5570cf2aeb884897e35c678af59d8f18f18f69d63)))
(br 82
(ke 5 8 0x2f2bd95f1a2392644c7acebc9911b4bbb82b68bd95f2543345549b11a57c31ec89815b571)
(ke 4 4 0xb52d49b15a1de558b68ef18157cbf)))))
(br 103
(br 102
(br 91
(ke 3 4 0x95555772c62eeae95f)
(br 119
(ke 5 7 0xa131ebb96b15529430d671572c4284294bb0a12c55f)
(ke 5 6 0x5756b01acab942afae20b516234a408a5284ab57c7f)))
(br 90
(ke 5 6 0x1a2be9811ad5b40c35b48d5c42e88d12ad096d574344b893d2da574b7)
(ke 4 5 0x5b96257d7d2da0b72343bc4696d2c4a5)))
(br 97
(ke 5 9 0x2fc5742d6668b155cb38ad3bc15a469622843d8ad08126ccd16a2955f0468508b11ec5f4a557cd7)
(ke 4 5 0x469a22c6589ae3342fd7b))))
(br 159
(br 102
(ke 5 8 0x54ccd8568b72b42dcef60432277ae22e2bc8c7aba6a85c4bc8ab66ced)
(br 179
(ke 5 8 0x1e63165c45b43b5812f2629ce2e2322438b162cbfada2dabc8afaba6a816ad0ada322bc9810b5574d7)
(ke 5 9 0x2f218f16e6a8bb1ce38d6d0d70b739cc50d518f64464571354688e75b45e55d0c53b4bf)))
(br 177
(br 103
(br 175
(br 207
(ke 2 1 0xaa971)
(ke 5 6 0x17f2ae76b2216a39ec8ada2ba5b4b899a3222fae79936b461ada588be8c8ada1cf6bc5b5935c53d))
(br 95
(ke 4 5 0x67ca92dc8b2bacb8668911166282c46198a5756d)
(br 215
(ke 5 7 0x2f25c4be96d64420d9f02d56d5f53d19118f5b42da61afa1062ccb717d2f25b5b30b765d67)
(ke 4 5 0x32e3f42c55731eb68cb96d2a4116668b13159b))))
(br 106
(br 87
(ke 4 5 0xb68768b75045a97b63c976448c89128226cbf)
(br 95
(ke 5 9 0x334704688c51364b8ad63d6d2f22be5b57118f136ae824d7116d574b7)
(ke 5 7 0x5b4b125c598bb16e18616eae95504bb1e30d6d57c5b57f)))
(br 118
(ke 5 8 0xb31764785996e668af1710b70af2a4d12fc5b42bc5f96d19b5e4cd3140872cccd0cd2bce3)
(br 102
(ke 4 4 0x4698a5f8c316232e56cb7)
(ke 5 7 0x17e2b62bc2a6c79772fc6457f35c5a97f15d314bf0930932fdaf05b8bf2d45c4b6962af8294bf344c3)))))
(br 87
(br 174
(ke 5 7 0xc7ace0fd59d7d18f5eca317e2d44a8b699a3542ce33daf5f577)
(br 170
(br 95
(ke 3 4 0x529aa2256d18a2a4ed)
(ke 5 7 0x3546285b4812dabb99e0d11bcc3095354cd0b715228c628bb8a10b698a52889334ed))
(br 179
(br 160
(ke 4 6 0xe763ccb9da688d517d19ecf979)
(br 190
(ke 4 5 0xcf3145f8c30b51626bada1ce3b4d1)
(br 200
(ke 5 8 0x63ca52e217b3665988d14ad5873af6745a10cf63d6d0ed0eab56204bdada2a579)
(ke 4 5 0x6899e30c6a8a56045b579))))
(ke 3 2 0x18f5b44f57d))))
(br 69
(br 213
(br 179
(br 103
(br 207
(ke 4 7 0x57cd51862faa08668c32fccd8e717d0836bcb1)
(br 174
(ke 4 6 0x5b98f57cb587e96d6845b59b0af96a3157d)
(br 63
(ke 5 6 0x50477adadcae26043bd6d1bc2dc5c4a52d6588b68739de5057d04a97d3bd8d)
(br 51
(ke 5 7 0xb698aaa9912e2668be92a17e54863d9116d5f43f477a825886a8c505999a618b697d2c55f)
(ke 5 8 0x65daf2fa17d6bc588bf35ebf8ef12a27b9e1a219a2c4811de255e7)))))
(br 106
(ke 5 8 0x6b98d79cc357cbf85896d15f5ac7697e34e57c2aca52d677825cef0932fc25cab63c1644a8afaba5c4b7)
(ke 5 8 0x2bef38669de3f43357f30c2fc57c5f866afe619da17f30c5fd5f35c2da2cc3bc87344122bc8b3314e7)))
(br 199
(br 103
(ke 5 8 0xae848b3e54cc8b225c4ae96d2d633ead8bcaa66684e4c8ada67cb1)
(ke 5 6 0x2dc334bf1e61555acb316e35d5f09717ebf824cbf56cd5))
(br 181
(ke 2 2 0x33e68d5f)
(br 175
(br 207
(ke 4 5 0xb88c098633c8762c30d7d)
(br 190
(ke 3 3 0x30cd6861a7a19133cb1)
(br 192
(ke 4 8 0xbfb826d4ce99a5b43b45bb1619ac8b5a19e334b1)
(ke 5 6 0xbf98b0d54f4c8ae21af5c4c8b1a0bf6b439e3b5913343b43b4d54f56d))))
(ke 3 4 0xd097eb686696d5c555)))))
(ke 5 7 0x5fc17ec797d56c67d6b1792fe6442fe8cb4258b822a56d63433c16267b3e1863d4d15f567062ace3555d))
(br 106
(br 95
(ke 5 7 0x1ad57c48acec89791ad5b46d0c31de1b5710932d62dd5d)
(ke 5 7 0x17f17f59cc782dc4bace554ae9dec09a934a5fd8131ed68d4981674167605a72e2b686b58f6455f))
(br 102
(ke 5 7 0xed63caf8bf2ac2f6798ab2945885983597e0d63788715f23cc30bb0fe3b4b7)
(ke 4 6 0x2ce3d4d715f09159d791672cce70e72fcc5))))))))
(br 160
(br 179
(br 104
(br 182
(br 200
(ke 4 7 0x4bb921ded397d31e9c9c933a3162bcd09b373dab)
(ke 5 7 0x31ebe9ad62c48b42c78e0afa1ad4e5852e213a3663bc57b1635a6858f725ab))
(br 184
(ke 4 5 0x664ed58dad0ef5f4569521525f4b5)
(br 190
(ke 4 7 0x2a4cf8e73324e8df46421ced15a294a91ee778b5)
(ke 5 8 0x569de3cc568d39da548d5b4219747477877b3a3b5996146f4bb8c29da62d91))))
(br 106
(br 182
(ke 3 5 0x5e4c88f23e4b8985)
(br 184
(ke 2 1 0x8e8b5)
(br 194
(ke 4 6 0xb767ccb9227795f5dc6ccf304896e3bcb1)
(ke 5 8 0x67469d9d5e45e4489de63c464284ef5dd991796541994645baf225591))))
(br 107
(ke 3 2 0x2da3f45b4b1)
(br 103
(ke 5 9 0x2da2c61ce578b322d9914a5f85fac62bca90af2e4ed16d1223f4578a92c45f4b5)
(br 115
(ke 3 6 0x1865c4c28b93b4588b5)
(br 109
(ke 5 5 0x57c284c32be559192e45b4a9294214b92fc0bb3f46c4b73d4b1)
(ke 4 6 0xa31527796d2fc2347c96a2be5b4b90778fd5f4b1)))))))
(br 123
(br 175
(ke 5 11 0x9131e6a8b91af2d4d68d584b8d193a2d58d34435468b22b69770b6b1e2dac898d5c43226a848b1a67d85)
(ke 5 8 0xb683556d63c16e5f95ec79aa1bb5b4b5555770c7ada18f5b4cbaaa31e77ad617935557))
(br 109
(br 175
(br 194
(ke 1 0 0x19f)
(br 184
(ke 4 6 0xb68b68ed2a45695263c7a8df62c62cfd)
(ke 5 7 0x634d1152356d68549c963c1722b5ad64c4fc73cc5b56346b18c58d115265d936456d)))
(br 171
(ke 2 2 0x3f4b8979)
(br 181
(ke 3 3 0x2e4a963d792aa20d9f)
(br 199
(ke 5 10 0xce8d75b4cb98b54caa97d0a95e417e1a24bafa15a3564badaad971)
(ke 4 5 0x3165e55332ecbb1aa98a9b26b68bc82a5972fd63)))))
(br 95
(br 207
(ke 5 6 0x2c637d790d55ac6747697956c19e768b5977344bb89b63cbc97135555)
(br 177
(ke 4 5 0xbc8ed644b897d18d32e1da15ad68d563d6d)
(ke 5 7 0x6f867868b56b6b1e356af9710d51daabaf231eb68704c79716ad5f1575dd91)))
(br 88
(br 200
(ke 5 7 0x688d731e16eb889d3445c4d530aaf977035d5f0df63d6d58c5e557)
(ke 4 5 0xd558cad95f37c20caf96333c57ce7))
(ke 3 2 0xc7adabb957))))))
(br 140
(br 102
(br 119
(br 175
(ke 4 6 0xb73826b5810b763cc8b563566456d)
(br 172
(ke 1 0 0xaf)
(br 95
(ke 5 7 0x1165ac6ad6719955c6f1995acc30ccaae5b4d509face554b7)
(br 55
(ke 4 6 0x22c54b326789f09d08b33ca516b2c433cb7)
(ke 5 6 0x3326794a106c097959c65c3c8835b4b717b19e27c33c830835556b)))))
(br 113
(ke 5 9 0x5589f2ee5fc6b2be0bb6646db3e3c85e4cc85d92a6a8db58c58c2ad6d1aa9f8aa96d2b6564af)
(br 117
(ke 5 10 0x358b196e2da56c5eccd97f3025e4bdb4217b684b597e66d9955c37d630d58f21be4e9635dcc3)
(br 107
(ke 2 2 0x15f2c46b)
(br 106
(ke 2 1 0x16328599)
(br 126
(ke 4 4 0x18656430d67664db0a515a30d6d)
(ke 5 7 0x59cada22564c30488c3564bc96231e2da4585595e6785586053f57cdb)))))))
(br 106
(br 60
(br 87
(ke 5 7 0x5b5630499e66bcef2da39d7759c59c798b15ac71559)
(br 93
(ke 5 6 0x2ce6446156d18556468c79b021676157906dad655c12e798e759d99)
(br 78
(br 172
(ke 2 1 0x739bd)
(br 115
(ke 1 0 0x15b)
(br 121
(ke 5 7 0x675990ceaee2d63f95b29417eb39262944f1ae27c4b85f9262cd8f)
(ke 5 6 0xbf095052acecc96d2fc254b7136c29de1262ce254c295f3bcc3))))
(ke 4 4 0xc8b0ac089e9c61c6cc8f9))))
(br 78
(br 172
(ke 3 3 0x30a37a5f8613459d)
(br 88
(ke 4 5 0x5ac63cdf1de3db62c296d)
(br 158
(ke 4 5 0x645af6c450b0a60463c2dcdcada5291228599)
(br 74
(ke 4 7 0x31a604c28c6877b322dd8d6144758159c63591)
(br 95
(br 182
(ke 4 4 0x25cf90ef1e630b2230cd1)
(ke 5 7 0xceafe2d6c6b322ce24d672b67cb0218d33e7caf21e667c0a5344ef33eccb0a11234591))
(ke 4 8 0x18f37c778ad142578b5976222618b7))))))
(ke 5 7 0x3cc6fb0ac293d0f96048709e912285990f3132225910df27e1be57858d990af5b4f32fc0c4b1)))
(br 104
(br 172
(ke 4 7 0x30cf333639cce8ce8c22449d)
(br 182
(br 90
(ke 4 6 0x1c93ccccace13ab39633cc3cca5644644b1)
(br 78
(br 88
(ke 3 3 0xbe95229591)
(ke 5 8 0xcc9910a528d670409ce3cc6187994a332409ce3bc25cf31f20e7684c88ef0973ccc359cbf))
(ke 5 6 0x1632c46d0a524591057b2214a5690a15a1525889f9462fc8d)))
(br 200
(br 177
(ke 4 4 0x6f8e3176b397d274bf3cc5f4db)
(ke 5 9 0x9d475671675ec275770778d58bb3562fcc33bc7393a37d6709d57d7d))
(br 194
(ke 5 9 0x56d9f0ceb5e6f49d31ad8ace5ec67c6742751d2fa09d3cca559d990cf9ad234b5)
(br 190
(ke 5 8 0x57c2bd6708d66459ccc8ad58c2aacc86f17e234c323c7784f1ccbf2f67985c9be342664e759c9d)
(ke 4 5 0x31a6844e8675670b55ad9923ab39ad1b62357b))))))
(br 98
(br 109
(ke 5 7 0x3f456ace1cebe85dad62a453815accaf20ad2facc97e57d63)
(br 117
(ke 4 4 0x55d7d2fcd1afa79afe63d59)
(br 115
(ke 5 9 0x604be847481684beaaebc95b0850b7244274951791e4274604cc8f2beace122588234af13a5f559)
(br 103
(ke 3 3 0x122378af37c37d99)
(ke 5 7 0x358910916b45f4a905f4812fd9930c618a359cac8408489e65f8be9626b81e46f49d59cf9)))))
(br 92
(ke 5 11 0x73ace578b533c37cc318115f0ba4bace1e45796369c15e9e93e5645a9ae0a9294db)
(ke 4 7 0x16258d7f0932745fd6d18d234bf37c59ccf))))))
(br 115
(br 175
(br 159
(ke 5 7 0xad9b6c086db161b6c883c9a762cc89b62fd6d0d3b0231a1bec0b721762da62b222da644c298d2d567)
(br 69
(ke 5 7 0x2ccc509135468b225fc315810d15f49d0912c42dc6445bada5c459d7d2d5ab)
(br 78
(br 194
(ke 0 0 0x0)
(br 179
(ke 5 7 0x1562dc7f1662c4d71724b820cbf16e1b65db3e04b9023b5ab30c1fcdf)
(ke 5 6 0x16d27a6446fc645590c8986d58df9ab36d7b13d356b697b36c605591595f55d)))
(ke 4 5 0xb134a628d52ec21cd296a17e2ecb3))))
(br 170
(br 90
(ke 5 7 0x750e2244be846902b68d0826d7d2344089927432e4097d2bcbf314254b7)
(br 104
(br 66
(ke 3 2 0x57ada36c9d)
(ke 5 7 0xc50af24419d5fd670c533abe93a18a1de5b5a159cc893abb8244bf12a56417e5dd911676645f5592757b))
(br 118
(ke 3 2 0x28448902244c5)
(br 98
(br 78
(ke 5 7 0xcc97d5ecbb8ded0ada2456715d08159cbeb3e5f85ed7d5645f459d9f16d5fcdb)
(ke 5 8 0x2b217e564b697e564af1b64284a8bf24422cb39591b6cb97d))
(ke 2 2 0x254ac8db)))))
(br 200
(br 171
(br 159
(ke 3 2 0x7e98ab68d5)
(br 204
(ke 5 10 0x23432ebf98a4e88d0a1102264fd15abe82642fc81314314911a216d3449d3b411abe96a12226cd5)
(ke 5 6 0xbc97f16d18a19e37cfd59c5fd7b6fccb84098a3bcd10c51a2eab7a4e971)))
(br 172
(ke 5 8 0x5e43145f5b33bd9f0d517d315990c53327e84eb2eb387e8bf9da2fe65c9d0af12227a4e9aa3457b)
(br 179
(br 203
(ke 4 3 0xd518abc8d52fcd120c9d)
(br 98
(ke 5 6 0x2f25d8b31be3420f2d98bc8df5f47b0c31be274234234bb19e57ada366684c09791cf3b491)
(ke 5 9 0xdb354be93a3b42bcad13ad599927e469a2b68be85f8ad3b42743c9aa7785d96e1be33cfd)))
(ke 4 5 0x38cd5b165c41facc97b5fc66577))))
(br 104
(ke 5 8 0x2bc55c21c57b56b39de4e8ab86ac23599275675b455cb3af62ae18a22c2dcaf59cb5)
(br 98
(br 179
(br 87
(ke 4 4 0x9d0f65993ab6b325b5791e4604b1)
(ke 5 6 0x1de2fc792ecd5afe3c91a619de2fc9d1ab5b57f19e06f55cbf2d456cdf))
(ke 5 8 0x5c57f13a6d8b155c5fd590db0f6332abab615b2fd77))
(ke 5 6 0x17e6d8cf59cb389d37d5b1cf19ee79fa09d59dab2e4588b5))))))
(br 170
(br 95
(br 98
(br 72
(ke 3 3 0x5dcdf19e09337cd5)
(br 171
(ke 5 8 0x2ce26c59c6458f58c769523343346d8f219a37c6d936cc8778619363549d0cf21458d77)
(br 182
(br 60
(ke 4 5 0x1aa5fc9b2ee7687c9ae10a5fcdb)
(ke 5 9 0x23563334344b50ef1bec88db2049d0812142d44e8851c44e4c88d213a13acb86195e58c2bd910c3664a9))
(ke 5 6 0x3cafe5acb19ad5fc5f5af17f67d7b07590a5fd970bfaf615e67d7717758c2fe6d8df26ca7))))
(br 104
(br 78
(br 119
(ke 5 7 0x21cf318f644f3294558cf8c68e26185b58d2ee6a8558529e630d7b)
(ke 5 6 0x5dcaeaae25c30d9f2a42ee54b2e0de3cd9922467ca9234c69da5dc5dcd51ee30d5f))
(br 123
(ke 4 6 0x711de5297731a488852341c4468b72d430ccd)
(br 189
(ke 4 4 0x63cdb1862dd630b706f2bcb3)
(ke 5 7 0xed2a4386bb9de2be5f45b8c89e6634bf8856656d58c2a44a846b1a1866687c96a2148b))))
(br 106
(br 77
(br 72
(ke 4 6 0xbfb1a5ec255913322babc81ee3bd8f6656d)
(br 171
(ke 3 3 0x15d16d6645099a2d571)
(ke 5 6 0xf2bd85bafe2c63cafeccaf62feaf97713c0cd32e44b32c7b1ebd99b2be1bb3dd771e56d)))
(br 119
(ke 5 6 0x17159cbf84a999634356e095d2747916d2bc35ac897924577)
(ke 5 7 0x66d8d12e5dc5b57f2cd7b19963cf31711715ed772341eeb898d322af824495083574b7)))
(br 102
(br 118
(br 64
(ke 5 5 0x199285915fcb8abe09d55ca90a51992256d1526656332e1e57b)
(br 84
(ke 5 6 0xbfaee2c65ed57224ef54ccf8c303511246b3211235abd8619776456d)
(ke 5 5 0xf250889644bc86b2342949b1ab5b4bdb32448d599928571)))
(br 121
(ke 5 9 0x792dc29427c4aafe3c8b38792a5991672d663cbb93a2bcef1630ef2a56d)
(ke 5 7 0xbb97b234b69be2a42fe3788119726cef0539de3dcb7052b624087b9227784595258ccf)))
(br 84
(ke 5 8 0xc899915b58c29433e39ac6678b695e19e58ccf1162757f15e618d99ab1ab1e66357f08933e30d9936ced)
(ke 3 3 0x8d1ee58d6d))))))
(br 90
(br 123
(br 182
(ke 5 8 0xb391a4892ec78c7abe5ac26cb73543e45b8c89aa688cf)
(br 175
(ke 5 7 0x6c5776accd9c537d8b0d899ac7ae20956c4684d16343443446ab5ac897d)
(ke 5 7 0x26c718d10cd0b715d7158f18f55c9b35411acc9913457b)))
(br 102
(ke 5 7 0x1865589b13e1772a4cf38d9918a5ec5ed6307f5b4f30e32bc2da678c30ab2bcdf)
(ke 5 6 0x15e2747c8758df314a30d716d37c79ace57cd121c59c95)))
(br 102
(br 60
(ke 5 6 0x15f31e2fe758ae8aeaf67187193e15f1366a9ee1c63b4af)
(ke 5 8 0x8b061ada5ed990812be7b87199e27d990813dc4eb2e1161cc1bec893a27c7bb6218f5ecd896d0e365caf))
(br 106
(br 60
(ke 5 7 0x167664255911da36c9d02757b59caf04a9de12a2eeae96e26cf7)
(ke 5 8 0x1be5acbb98626c5b9ee1eeac81fc7b8d10b7244ef0c31ee6f93a12209163cf707797b244284f759caf))
(br 109
(ke 3 5 0x136cc97f314af8d1)
(ke 5 8 0x16730c2a4cf3b42bcc30953bc6face1110ef30d671be4e83b5990ed122bdab2688f7))))))
(br 95
(br 123
(br 179
(br 107
(ke 3 3 0x12a2c44896d)
(br 104
(ke 4 7 0x3557b31e5c4c298d2346345b5ab2f6c897d)
(ke 5 6 0x1be1be33c30cb73348d122644bb8489623566342c5815b4d5)))
(br 182
(ke 4 5 0x6cc26c1264bb4611638b4616a2c49b30cd7)
(ke 5 7 0x15d1a21366a86f8cd1856bcc2ae2604136c2959244d52846343458517716b2c6c6981244d7)))
(br 159
(br 182
(ke 5 9 0x30232e2a4d2b1e634c0b4e6d8d3ace2d41de6a83bcd565d91)
(ke 5 9 0x67d8515d59d671ae3b46d8ad9be2ce668b56046bc6056764416ac28d5b2265d71))
(br 177
(br 111
(ke 3 3 0x13ad7b0a1aa5a891)
(br 118
(ke 5 6 0x19ab6952362c2b5e15927455cb699a598be8e7ae2614a117116d644c5)
(ke 5 6 0x6d96d6447c8b725c6a8cd30c2d45c4cd33c35c274a136cf5)))
(br 213
(br 78
(br 182
(ke 4 4 0x2d4b386b8589b69c8354d11da3549770591)
(ke 5 7 0x618b3967354ed6046b86046536c2441dabeb5ec883bc6a8db59d5d))
(br 69
(ke 5 9 0x322604cd2fa18ab684b95219a599da35c2a42e20dec0ace31abf96d334ef)
(ke 5 8 0x9b694811525b4cd3b47787a87c8f52a4db0b68973d4d7)))
(ke 5 7 0x1d32ee2cebd85ed815fc1bec0b221262ce768d71b6be83b5811a55f55b5fcd998f336644635a316756d6d)))))
(br 113
(br 102
(ke 4 5 0x5c56d26c5486f1635ac5b4a5)
(ke 5 8 0x33c58cb884fd812da5896d294b582e8c294a4f8c589b24c1f4b73dc6142dc344d73dc58cb1644d5))
(br 111
(br 123
(ke 5 7 0x2225886a95633c1ac6b93e2fa294c30ad142498c296d0b117113e6a8f962c9b)
(ke 4 5 0x18516d4f433ccd4f4589853224e8588cd0936453f))
(br 123
(br 106
(br 91
(ke 4 4 0x13d164c5aba5682c89f26c59cd1)
(br 77
(ke 3 2 0x62d6d2ec5b4d7)
(ke 5 6 0x2bac0850b0264567316b89a22e4c58a116b27a574d7614176c59671863220ba2958135d6d)))
(ke 4 6 0x689061c56b0e25d83d8d122ccf16b1026189b))
(ke 4 4 0x9e9ab1852746442dd3d33cd7))))))))))
(br 156
(br 120
(br 103
(br 179
(br 174
(ke 4 6 0x57cb682e8fa1ad5b48d091254608b285d11a5f4c5)
(br 182
(ke 5 8 0x19914652852aae14ac69a21460852fd57314664c395717d31eb196a1ad204b1)
(ke 5 7 0x15f3b4664c52ca3327e82c4fd6243b5790a09572957d)))
(br 123
(ke 4 6 0xc7abe6195f0b14d5572c65295d)
(ke 5 6 0x594b693509aaaebe8a99572ba51845935295ad2c6b68da1827685a96d574bf)))
(br 107
(br 88
(ke 4 4 0xbcb5ad9abe63d6d02fcc355d7d)
(br 121
(ke 4 4 0x13a5b4bf16d59cb516716728cc5)
(br 97
(ke 4 5 0x274b38a31b557314274b52fc57c2ce4e97e28d7f)
(ke 5 8 0x3062d4810b55f4468b7182b38c505757d3145a828c811221575f49d5b4bf))))
(br 113
(ke 3 3 0x9f8af60ced)
(br 104
(br 97
(ke 5 5 0x15ebf8b715f15f5b4870b697d57cf70ed0be9de4e82049d314bf)
(ke 5 7 0xbe89115e2da2da51852b1a5f55f0a094ab697e76828ce72dc2ba5b97b18f0912fd6d0b7294f3))
(ke 5 7 0xaaafa332bc9650caa6ab68be983574574916f45f85f83c9865756d15517d574af59c4d4b1)))))
(br 160
(br 104
(br 182
(ke 5 6 0x75a7e61cc7946554588b397ec396aafabec890a2b4db15f63cc1b1a16e5f459d8f18f3ad63)
(br 119
(ke 3 3 0xa9b0a1eebb97d)
(ke 5 9 0xed5558315533abb85e8ad59433ead9616145dd8d1672aebe8674deace5dcbeb1216561d5f)))
(br 94
(br 107
(br 126
(ke 4 6 0x4a96525cb397d2da284db)
(ke 5 9 0xe72742749718754cafb1212e2fca92da1ce5b9222ee5e45f4a955c2fceb16d0c399e5f87a92a2c4b5))
(br 113
(ke 2 2 0x15657cdb)
(br 115
(ke 4 5 0x5e4be87d16724457c5b9721b661d6d)
(br 103
(ke 4 5 0x1526d82a55717e489ee778b5)
(br 95
(ke 3 3 0xeb34a13aaf96d)
(br 175
(ke 4 6 0x478ad1562945b49b17219f5e4a1)
(ke 5 7 0x4d8a91fa16e4b8830c4af259428cc3ada9f8c4826d8925c14abe9fa146b6b1e2ce4fcab)))))))
(br 118
(br 84
(ke 5 5 0x19eb38b68b09726d8af8af9b658ceb0db6356d0b694a2c222cb933cbf)
(ke 5 7 0x2da2ac30cbb17d33c19eb3855abebc97d2da6d9720dabc98d57c5696d16d294bf))
(ke 5 11 0x59cfd2fa618aab1e7c967186b68b399e6f8b296d30a2dad6832eb6ace679ae2da33cb915f2da6d8b1))))
(br 115
(br 200
(br 172
(br 98
(ke 5 7 0x4eafeaf97d1975b4704489bede87eb0eb38bf95e17d274d28d2b0ebd861cbe97f6f599)
(ke 5 10 0x30c55d6d0c33bcaf93a13ac384e95e688be95f0b333a9a985274cc97b5fc2aeb697b61c5784e8b359cbd))
(br 170
(br 90
(ke 4 4 0xaf17e4085f91216d2fc91)
(br 98
(ke 4 6 0x1572fcb397a13aca813abd9022156d08d0af2f491)
(ke 5 6 0x3b457ada1da4886d4d5bd244428de93a0af2fc274a35b4bd)))
(br 171
(br 188
(ke 5 7 0xb697d2f4428cc93a2da2da5e95a2d42f47696d1675f4c5)
(br 190
(ke 4 5 0x13a4e98a9a99916d59c274d1)
(ke 5 9 0x2f4ed36633ce0858b2ab685b4d117a51837e51adac086556d18a6d83b56d30268567)))
(ke 5 8 0x6b96ab6817ed5ada488b6ace1b6c08628bd54c3b44fcb513a604d29ae2ccb397a31561))))
(br 170
(br 94
(br 172
(ke 4 7 0x17d33a5f59f13a664bdafe34a2f613648b3e28d87)
(ke 5 8 0x43833ca35b5670ab93a28c8b13a4d461cb7244244af1832f66656d2fc67c13abf89b0eb2141fca35b4db))
(br 98
(ke 5 7 0x30e5ec214274691832355d2442cebdada33e5fcbe97b564bf04eafa564b68850eb304db)
(br 104
(ke 5 8 0x5b57d0ef56430cdb08d17b27557182182c6ada182758564ef16e5782dca3244ed0c1afa2dcb5)
(ke 5 6 0xb68a328d6d59c2d44e97e0694d4769b667d7f30e5f5953b5992da5f57b564c1))))
(br 175
(br 172
(br 96
(ke 4 5 0x16d2fa60468d7f1672febd85756d2f65fc91)
(ke 5 11 0x3f47eada5fcb389131458855d6d3445b45087056d694bd61c6b4b39a35f461d7b))
(br 179
(ke 4 7 0x1a1574a116a5c8508b5604c68dc8b55b46ad7d)
(br 109
(ke 5 8 0x6089d2e5790bc972be874d9f60461cc0ab635abf81e5a31a564cbe97f0bd6b56d)
(ke 5 9 0x585352c44d4574c519d2f42e4ed5e46045cafa13556c9f96d16e26a6096a5f411e5c9da16e5f4bd2fdad))))
(br 195
(br 172
(br 207
(ke 4 4 0x15b18a5fc6e4ce98a50ace19759d7d)
(br 174
(ke 4 5 0x2da59cbd93a30a59c59caf2f42847356d34a5f4c5)
(br 189
(ke 3 5 0xdfbc2b697f70461567)
(ke 5 7 0x679fa594be85b5c15fc172f08c559c19eb683f56732e274d71821362c4c51672e56d78557))))
(br 174
(ke 5 10 0x5b89b11a48856cb52dc2dcb9062b3e9a89aada5f8508b559c2e45b4c50b9284db062af259d7d)
(br 169
(ke 4 3 0x6d9830b759c5e96a59d79)
(br 173
(ke 5 7 0x5b9890b74d4bc962cf86296560c0bd302d2af26d86b58959cd730636c655572ce183694fd1352d56d)
(ke 5 5 0x2ce6d8bfafa19938262af2332beb762e46cccd97d59d6d)))))
(br 171
(br 204
(ke 4 4 0x6ecbd234c15656d05188d30d67)
(br 222
(ke 4 6 0x26abf93a628ae97a304274ae99759c59cd1)
(ke 5 7 0x15d2f633e9a860cd719730cd09a95749a98a2fe65cd115d1de186bd935305cf)))
(ke 5 7 0xb91820b95e4d1b3e1bd15e7e99f332ac84589d1820bf2e4af19e778c51464e9665e8b11727e97b56567))))))
(br 170
(br 95
(br 104
(br 182
(br 66
(ke 1 0 0xf3)
(br 198
(ke 4 5 0x295bb63c6d86d93a199294ed)
(ke 5 7 0x28d8f3ac57577091274cdacead97763c5dd9155c5a8c38b53cc16e2bc619665dd7b)))
(br 172
(ke 4 5 0x57cc197f16317d2757b17b66467d87)
(br 82
(ke 5 7 0x5f4bb88d634f3634ed5dd7b0872dc5ecc519d2fac4818276b1a5f55f)
(ke 4 5 0x1f246b1e2dcbd32a3b43cc6d8ca97b30c9d))))
(br 109
(br 96
(ke 3 4 0xbf95d2ce27427497)
(ke 5 9 0x5498f30e136bdada368850a52745b55d09b17b54c12a548a513a619da042afe63ceb153274bd))
(br 111
(br 118
(ke 5 6 0x8d5b4a91365486d31a5296d23443846ab2294c10a90a92949d)
(ke 5 8 0x2742448d17d564675352fa468a90bf8da40ada03c9262bd6d3e408d09d17d6ac6d314c3097304a5))
(br 107
(br 90
(ke 0 0 0x0)
(br 78
(ke 2 2 0x17a55cc3)
(ke 5 10 0xdaab879122b6879aba3ac1a52a5571891ad8f22c4d9ee25c5795d2447597a0c685292e7c91a574c1)))
(ke 4 5 0x12ac694a1b4664c13b42f491)))))
(br 80
(ke 3 3 0xa517a14a5a8c5)
(br 90
(br 82
(ke 4 6 0x304644624cf5b47cace688bd)
(ke 5 8 0xdf59c30ce31be2ce678b39865186b8df21c2ce6f8f960d6d0679be38c91))
(br 104
(ke 5 7 0x1463ac488b38db63437d8706d2b22ee438294c528caf0c690e16733cc794636cc10af9da3bc9d)
(ke 5 10 0x2ce33c5e8274a507f26cdb061af6ac9be09137cf71d628c678db30430c5784daf63acc5)))))
(br 95
(br 109
(br 171
(ke 4 6 0x1791260d6bdb7e68d7f0c89f2594bf9762c6304cf)
(br 182
(ke 3 2 0xc8b92e19a3)
(br 94
(ke 3 4 0x322565a52ba4e97d)
(ke 5 10 0x2f23699f322bc97f1ab604ae97d6bc14a278bc97d67c7f04e8b96bd7b0ed0ed3046949d2ba5f465))))
(br 111
(br 124
(ke 4 5 0x9a8f515a2da7684d96a2da56ca5)
(ke 5 8 0xb68b50b52742ba5b49d16d6acc51824d8ad9722942b64395213a6acc33b4194b68912ac58cb1))
(br 118
(ke 5 6 0x11a294a9564be99155d6d3442b25285299e608b18ac96d274c305299e26cc5)
(br 107
(ke 5 7 0x18f55d6d2ba7c8c09b115d0f963c30da355cf70469ea182294f963430cb5)
(ke 4 4 0x509ab24460848859cf7344c3)))))
(ke 4 9 0xc119e2ba67dab3223c8c12c6619be16333ce3))))))
(br 159
(br 120
(br 174
(br 195
(br 179
(ke 3 3 0x3127986a96e3123f4e7)
(ke 5 8 0x15b1790d71a2798c08799815e4d51ad5b45b4c92fc63cb5ab65e4b69e618333e4f9922ac1aac08fd2dccd))
(br 205
(ke 5 8 0x3029a8e760cbf1533cc09b5e4d53dc2fcc90ad9925e47999a1aa19a648f31a162567)
(ke 5 7 0x3dd7931e6698b3542f26ab3e3161aac086ab12b3862ccd0cd59cc9)))
(br 182
(br 123
(ke 3 3 0x56aae5c5a51812d55f)
(br 102
(ke 5 8 0x2dc624b50ef2fc55d531562fd991710fd2aeccb0e2e2af9922ae57ced1990b561cf3)
(br 179
(ke 5 6 0xcc9570bb55cc539c39cc9187157664d10649fa19216a73aae57cd7)
(ke 5 6 0xb51aeabb223cc55c9a98339c17126cfd046b4a5a99258cad9d654cd517f39cb50ccaa6c8854d9755cbf))))
(br 178
(br 126
(ke 3 3 0x35d67324664cd)
(br 70
(ke 4 7 0x3142edb11666a8c5192ce8cd)
(ke 5 7 0x16e6ab0ec49aade8e319234464466cd505b9aac38de99257ccd0ab9876659d)))
(ke 5 10 0xfd1dab88cfabe3245f8d2af211a688d56746742b5791facaa826442e2738d519ac4981))))
(br 160
(br 100
(br 109
(ke 5 10 0xc69532a4b193629c5684d8d73165eada15628d6716d2ceb083e8429522ca5e827c970972c4a51952b571)
(br 193
(ke 4 5 0x19d1beb38519aeb298d1ae4b8811e4e715a3bd6d)
(ke 5 5 0x28cc5ace1ae634b0946c8ae2054ada6f99f26cb394a6f8ef5c4b1)))
(ke 5 9 0x2e22ce5e8b10332695915c46acb39536f4d2952b6823d5b2ce2ceb094613617130e47b5628d652f4db))
(br 140
(br 182
(br 126
(br 109
(br 102
(ke 4 3 0x2bec999954c5e9122b589)
(ke 5 9 0x4b8c126c538ad0c129417a6655315a27ca90c11522b4b70c12c42c233aa9936097102549ae29cc9))
(ke 4 6 0x3345e9572be54ccd0519ceb38644a92c4c9))
(br 198
(ke 5 7 0x1f237c6a8ef59c5898236c2b47796116e57c2a4af8ad36ccd)
(ke 5 8 0x9f1b60bf37c758e32d416737c7196a6a85e9ad16a6d9d6a99670bf58c2b477aaecc855cd5694cd)))
(br 184
(ke 5 8 0x2a42e5b10d8992ca85c8539b6548cd992354cd634cc981)
(br 192
(ke 5 7 0xdb0cf8eb6b41aad696a18218936ccd2545f8db1ad334d56342d43bccd2f561)
(br 176
(br 126
(ke 5 6 0x1b6628c91ae6bb5e538bd36d7f0c49b6b58778db18539d67)
(ke 5 6 0x19f274654d51b61793361de5895235c6aafe12a6d9676b4cd))
(ke 1 0 0x7d)))))
(br 175
(br 126
(br 109
(ke 4 7 0xc10e716d056adac8aa63564bace35cc28c5594c9)
(ke 5 6 0xc895d3146bace7386f8558b359c25c599ae6482ccc916e2accd))
(br 174
(br 90
(br 115
(ke 3 3 0x9a97616ebc9a132567)
(br 123
(br 91
(ke 4 7 0x4d8f23357909b19ac5866ace1c6608d1)
(ke 5 7 0xbb17e344bd19a19a558559bec08931564449b26abc85cb0a1ae5e56d16b59cd5))
(ke 3 3 0xd51923e4c09aa67ce3)))
(br 100
(ke 5 6 0x19a5c4bc99acf82daab9b66083359f2fc362304e71be33567)
(br 95
(br 210
(ke 5 5 0x1792f25c9821ee354c16356d06a9de37c910d51de37ccd)
(ke 5 8 0xc098509106bb1ab691a59c6246349159ccf8cd0c119a35cf75e468c3558d614a1))
(ke 4 5 0x2e4db1726db3e1b65d93a0b936cc1))))
(br 192
(br 90
(br 115
(ke 3 4 0x16eb88bd26ad58b9)
(br 113
(ke 5 9 0x3e9aa0c59f2c69af2f26a98b5b45b51d3dc35d91035cf76acbd063c9b354cd)
(ke 5 8 0x44417e7c9be2b662c4d97a15a9a85c9ab5b4f70df3e4d509f1762fc26cb70d537ccd)))
(ke 5 8 0x19f05cb1a6d837cad1da31a6956d354b69611be2c27699a1a55842f4cd1a519ab693a2ae6345b4cd2a4bf))
(br 102
(ke 5 5 0xe2ad6192bcac234a645972ca3bcc95c459cc883f9922d56d)
(ke 5 8 0xe30e36b4584f75e47691d694294c916ab8867d85192b285aace0ca372b38b39921ae5a86b9673dd6d)))))
(br 126
(br 176
(ke 3 4 0xc93257f2ce2da5a8bd)
(br 200
(ke 4 4 0x1625eaa659cd499231565183315531a93256d)
(ke 5 5 0x16555cdb3062cab3ab62fe54cb3ae214616ab38b396d36d5d)))
(br 200
(ke 2 1 0x55d35)
(ke 5 8 0x13555c5945a8b2ab6c08c4864ada3125e55b0c967d351835b4bf0b70d4ab69a864ada6d86256d59d5d)))))))
(br 171
(br 120
(br 123
(br 106
(br 95
(br 77
(ke 3 3 0x17571655812f65b53d)
(ke 5 6 0x3462c4bb90614a499de3461265dc831fc0c36053d15d2f64f98f1ac274c35b535))
(br 103
(br 182
(ke 5 6 0x1ec4193e5a8cc9a2af986c6841a6a5284f8a52ec20cb1)
(ke 5 6 0x285351552f2bbabac097962d5f07aaca0932ed5f61c4d483))
(br 107
(ke 5 8 0x18b27c9e81c4832d49f1762c461ada0ee09b5b48d27a5755f)
(br 77
(ke 4 6 0x9f27aaf84f93d4d41dca517b0eeaeabe6198f)
(ke 5 5 0x5ac9f13e5c4a14d426a4f9763b8870a14d4344234ad2ec15a284c327d5f)))))
(br 103
(br 102
(ke 5 6 0x57414a468b15b4bc94a28427c52986bb97eb58a51065d823d6d2c4ef)
(br 90
(br 154
(ke 5 7 0x61d5d62c5dd5516b30e9e83e9aec683eb320bac08b15b430c20c8714a63d7d)
(ke 5 9 0x2fc63c5f8a935c174bf186cc8548c35c4234e59a20baaeada1a35b424d8f0c35755f))
(br 82
(ke 5 6 0xcc83056d2ca4697d0c31c46d5b4c11712459b3056d2346b1761a2618bf2a44d430d6d2c58d)
(ke 3 4 0xa308d18b4d48d634b1))))
(ke 5 8 0x18211a2d8569de1a335c5f53d0d727ac5abe146344bf0de2b4b593e2d6468ca88d26c57ca50a52fccd)))
(br 96
(br 179
(br 103
(ke 5 6 0x14a28cbeb3e4c465d5d0a130cb515d2aa5b4ca91211a3f423cef09331565)
(ke 5 5 0xbf35c768c510e5f9aa0bf35ce71ae344778de23cc3))
(br 158
(br 174
(ke 5 5 0x4d4af96a334cf13eb695f30cd49815b4b59aa0cd30d7b)
(br 178
(ke 3 2 0xb5b32beb6266535)
(ke 5 7 0xc78694b55acbd8c08c31da33d7d1a117b7056d1ce33ccd93e6a8ed5b43557b0c35f599)))
(br 207
(br 88
(ke 3 3 0x4d4ceafeb8979)
(br 102
(ke 5 5 0x19909b5c427c324c319709f324cf5745f95f3247797628ccf15f30d65)
(ke 4 8 0x28c7389d32a3b555262594ae87695d26cbf)))
(br 193
(ke 5 6 0xaa9871aa2624d89f30d7f11e3355d2aa649791ce9897f2fcb312e2aa5f8b11aa39cef)
(ke 4 6 0x778de30e359924f8ed06f30c1064f86291928ccf)))))
(br 177
(br 103
(br 175
(ke 4 3 0x2caaab2258b8261ada2ca5f53d)
(br 95
(ke 4 5 0x644b299a166b69a531431597)
(br 98
(ke 4 5 0x588932da5c4b2999334b3)
(br 126
(ke 5 6 0x64ace5b4a92da9eb325c4b50cc9665c4cd0b898f2ce478549712ccb1)
(ke 4 5 0x439870b36bc9e95233464430d712c56d)))))
(br 97
(ke 5 8 0x12e12e4797d46456ca911926ccb97b2da5f8382b6b224f55f)
(br 106
(ke 5 7 0x16227a5a91e1760da4d89e91963caf89b5b45b4c524cbf0872fe306c784f4bf57cb3)
(ke 5 7 0x23ce356cd121c498499925f85f83b4cd57cbb0bf31e57cd70b69c62fcb1))))
(br 204
(br 78
(br 115
(ke 5 6 0x51851b3e1deb38d08d54f42256d0b45b44116d65420457535244bf)
(br 106
(br 95
(ke 5 10 0x9a84f8c8a6a63d6d37e54c2ed9b32ab696b634bb89eb020fe3157916d26a5dd5d)
(ke 4 4 0xef306598bb04d53d27cc3))
(br 118
(ke 3 4 0xc31913456d16d334bf)
(br 100
(ke 5 7 0xd719a4f8c30bb2ce77991644c313eb69865b4ca84f99aaa866aba504bf)
(ke 5 6 0x3446689f334bf8bf9ae3789706b06f334a52fa146379a22b69a85b4d124cbf)))))
(br 51
(br 200
(br 103
(br 98
(ke 4 5 0x508a50812cccd152262334a3)
(ke 5 7 0x176594915acc793e668a30b899a5085185999a19a618b682e9de464bf2943b42545b4bf294a9))
(br 106
(ke 4 5 0x3bc6b8335af30c9132e60c3f97e35e5fcbb)
(ke 5 6 0x1bc4b8204cd2fd6714615a5f8c7ada7799a6480c3314cd2fced0bf091314e7)))
(br 193
(ke 5 5 0xef33487354bf0ef39cbb2fcc32fcc39921aa7393e1ce14a1de5697e33565)
(br 158
(ke 4 7 0x6a97e2ec678c30bf186568595871da6697d)
(br 179
(ke 5 7 0x35c15a6a8ed2fc2fc779862ca334d52caaa87ea82152be8628cd61ccf)
(ke 5 6 0x67986aa83788c8894656d2fc9f16d594166b289f09b2fd87)))))
(br 60
(br 106
(ke 5 5 0x15a4baceae87799a598cd66c5d89730c574b69a509b2ee12226c9f334bf)
(br 115
(ke 4 3 0x17e2b567176ae8852fcc5)
(ke 5 8 0x468ad0cd294628bf0fd2fa2ca6683bccd2fcae8b3176448852fc644ad33435d675b4c90e30c32fced)))
(ke 5 6 0x324738e3214eb3347382ecd54f49f15d1ea5a84896630254a7a2f25a90639659997334cf))))
(br 195
(br 115
(br 103
(ke 3 3 0x245352c45d8a3)
(br 95
(ke 5 6 0xc0abab693a2442ccc50d71225d8408b116a35428c4289d3249b)
(ke 5 6 0x9b06ba7a4f85f46453535cb104d9925185193ec898327a59cbb)))
(br 103
(br 51
(br 179
(ke 3 4 0x1972e2628fd31a57565)
(ke 5 7 0xbb354af9fa3225d8c53342a46294609f4f43159113d2a4bf0e5ada18d4d56518f5e4be8b29915c4b1))
(ke 5 7 0xbea6a2ec5084896630254a7a2fa2cc26a35976588322af96620c23c23c832eccd))
(br 106
(br 79
(ke 5 7 0x60c9e8cd254b8862aba11e12249a6a19a26a4e9060f24d97e17e60c9e8c199a1363d49a8a52ecb3)
(ke 4 6 0x16a1e4274d71362ba344912fc35c8f))
(br 100
(ke 5 7 0xbf35c2fceb166378c8abe1c6176c18c19ae549466b85d15a574bf0950b3136b88cfaba06b35cfd3349f)
(ke 2 1 0x334bf)))))
(br 115
(br 193
(ke 3 3 0x18d554d2b42ae981)
(ke 5 8 0x478bf17d26c4f8a30fe68d6d1915e467d5d2ee5ec2da574bf59dbf19116d4d4ae86aa7a59cbb))
(br 106
(ke 5 9 0x3222ceca82eec6b22b683229a95f5b5810cd2fc618c918124d9b2be63c4f5a957457579)
(br 118
(ke 4 5 0x30ca512621c6197e16d2fccd)
(br 88
(ke 3 3 0x1926456d4d4d7)
(br 102
(ke 4 4 0x1a20deae9865b430d5d3245b4a5)
(ke 5 7 0x619a22fa634b68aa8c92da574d12fc57c4f4bf26a9e8a327c2fcc90c359c09f65d6d18f5e463d77644d7)))))))))))
(br 126
(br 115
(br 96
(br 175
(ke 5 7 0x1355845897d192c095d1615c46057f1715f45fd7b5644f4db)
(br 195
(ke 4 6 0x9f4c5591b6bf83ab3e13e4784a86ba7a2c4cf)
(br 79
(ke 4 7 0x17d1ac33c8712aac8b127a30665cdb)
(ke 5 5 0x6f0955644a94eac8b133d7d095116244ef067ab219ebe862d7d67c8f))))
(br 204
(br 90
(ke 3 4 0x5f4648f22ba4a93d)
(br 100
(br 109
(ke 5 8 0xf2538851426f81e4df25c2b49f1761be56cb39591595fc9d)
(ke 5 8 0x29c11ace98b5fca726c274c30bf9365d862c972cd59))
(ke 5 6 0xbe96d5fc166ac99e5e8be9910cf2f42f49d30c2b22cc7903cada0f2acb2216d5fcca8cf5f4c5)))
(br 195
(br 192
(ke 5 6 0x27cbd2546d98a1766784897d2c45645f5652e45f4b5)
(br 184
(ke 4 5 0x594b3ada5fcb1324796445b57b0b12d5c9)
(br 72
(ke 4 6 0x2ce2ecd719e2cc27cb95644d4b1)
(br 228
(ke 5 6 0xbd97d0df2fa5c93eae8ae8beaf6b69910aeafa5b4b5)
(ke 5 9 0x2da5941e56d7545b5c12ca2ca9a97d7847858d0c90b918a3c862837c792e4314bb0be9165eab22d55d)))))
(br 222
(ke 5 7 0x604705910df5f4c516a584c914e64ab2314c08b3afa4e8c08b093a116b684657f56418459d815f4bd)
(ke 5 7 0x17aac967102be92a1e5593145b46955926a604c31593245fcbe85d93e57cdb)))))
(br 140
(br 111
(ke 5 6 0x244c399a2e48b1592e226cb119a5499219a3159937abe9991633242c493171564c3)
(br 113
(ke 3 3 0xcd24cc10c12d44f599)
(br 107
(ke 2 1 0xb0959)
(br 117
(ke 4 6 0x4f99b1667782b93e3788f30ccd)
(ke 5 6 0x2a4186b6b32668528538de3e88316d23c22c47ace6798219e159332634cd304c9)))))
(br 160
(br 100
(ke 5 6 0x19e0f25c418b26cdf2a4b131ebe8b2b165c4275610c359cdb)
(ke 5 8 0xaf85a8c89526f9862e25f4cf06f98633cb11a55c4b29b61b6be8c31c633cbd))
(br 80
(ke 1 0 0xdb)
(br 109
(ke 4 6 0x18a6097f35c5758b1a33166186299154c67d65)
(ke 5 7 0x16d58d652c69e88b093304cf0df30c3bc564df15935cc9))))))
(br 174
(br 115
(br 96
(br 119
(ke 2 2 0x30cbe959)
(br 154
(ke 5 7 0x564c089e95962d5933d8b33aacadad098118135d3d17756d870bd9b6aa862cd799f36d7d)
(ke 5 8 0xc92b22b22f65f9a15b42148d19e3782e5a536cbb8d0aaa628468b91af5ed7d068c9f2f6315591b64f55f)))
(br 78
(br 175
(ke 4 5 0x1b6d197e68c9e8c3b165d997)
(br 119
(ke 2 1 0x6657d)
(br 195
(br 189
(ke 4 4 0xd28c1af227cc917ed08be8d18df565a9)
(ke 5 7 0xcb89f2a62e4c515926a46831446ab25dd6d0e78df6f45a8be8c567c9b))
(ke 5 7 0x13619b2fd6d0648b95f5352fa2e4a99b62fab38ccb06564c5))))
(br 195
(ke 5 8 0x3165dab22f41be3c895314564a317b26a18a18abcab25f862ace07926c5189517b2dab3835c9b4f4b5)
(ke 3 4 0x16a684b52fa57c8b))))
(br 170
(br 100
(br 96
(ke 5 5 0x8d1c66d88d37c3acbf09f09760c6698327cbf3bc3bd67)
(br 204
(ke 4 6 0x37cb68ef16a59c5f8c689b16704689d1e5833bccd)
(br 102
(ke 4 3 0x1bed091ac3b625d8ee234ef)
(ke 5 7 0x37c1bec38d0b7a4eb922fa59c6db621be1a126ca347461b7a6f8d727479))))
(br 95
(br 109
(ke 3 2 0x9b35433cc5)
(br 111
(ke 4 8 0x8d334bc96d4442453531a63c26a46b326a8f9)
(br 119
(ke 5 8 0x6186192660c9108d26cd52742d66a8c3334197244cd33c334c1)
(ke 5 9 0x2f42d49b5b4136499826a8d10d5334314664c33ac142334d533c354f9))))
(br 123
(ke 5 10 0x37cc309331e6f8bb3549b0df334688669c617a3541a1234bd1aaaf9ae1ae19a35d5f32e5b4cf)
(ke 4 5 0x3e56d59cdf19a186758e3))))
(br 100
(ke 5 6 0x13e3c8b538ccf95919e6f8594db08d564e33040cf9591acc137c9d)
(br 95
(ke 5 5 0x274d71de2da6f8b68ef9ae7b830cd7184a168cf70c136d79)
(br 123
(br 107
(ke 5 8 0xd099ed49810872ec3549b2d65f5a93022e4c362c1c662c9f136b6979)
(ke 5 7 0x6bc6c426d8162c13e6f888976bc9aa6a49337cd098162cbc98613624ce3))
(ke 3 3 0x354c138d3d))))))
(br 102
(br 140
(br 204
(br 170
(br 119
(ke 5 5 0x13e6a8bcb3e4f9922356b1925ec6f13e5298619759ccf)
(ke 5 8 0x10a19d8727c67846864b3e6f84d89f19f37cd506f30c3364f85da3a14a14e56c6f30ceb))
(br 182
(br 119
(ke 5 6 0x1775ac1bcc31aa1aa0de5eb1e0de2fc12233c6f30ca50a715a19e30d9719759cc9)
(ke 5 8 0x2cc4797e619112b617e6498f234136c795b3542346199e6f8e3))
(ke 2 1 0x6e4a5)))
(br 113
(ke 5 5 0x3248d23c4d9aa19ec38679820a521c63c9f0c133d81)
(br 198
(br 184
(ke 3 2 0x6f9aa30d63)
(ke 5 8 0x30e44462cc92a46881ccbf3ac2f65f8df30c63c5889d08e952648648b091a609de0c1254d5))
(ke 5 7 0x5295213e609872e4528950df5c4d50c12f42d65481bcc12f4b898614a5c4eb))))
(br 170
(br 90
(br 106
(ke 3 3 0x23430d6d6649b)
(ke 5 9 0x1520a563ccf0a93241be5ac26ca517b3dcc30f6594469c635c618152bd8c326cdf3241526f8e333d99))
(br 95
(br 204
(br 106
(ke 3 2 0x2da3bc5ed8d)
(br 97
(ke 5 6 0x548c19de0f26297b3b47b8bf9973bc9b06f5b42a58d)
(br 118
(ke 4 5 0x77b96c1b8e23c8d1bc2349b)
(ke 5 9 0x6f11d2ca21cbf96b19560cef2f65b46b93e648428c12ca0a13bcf70ef2a4cf))))
(ke 5 7 0x3dc8d2ee768c908d19227d7b0953543064e8f730c18676861ada152cb8c78cf3bd67))
(br 175
(ke 1 0 0x17b)
(br 204
(br 119
(ke 5 7 0x16b32ae198327c31a5385390626d8f08333c1863c9670a760c6f)
(ke 4 5 0x4f8cf17f38c539be63d7b0de37cc338663d6d))
(ke 4 4 0xbd90666cc387189f63ca9)))))
(br 198
(ke 5 11 0x6a9ea37c778b69da0a91666f8529c6b188b33c7b87b9913543dcc32d4508392b6ac62e2c385859f304c9)
(ke 3 4 0x674b28cbada2da5a971))))
(br 192
(br 90
(br 140
(ke 5 8 0x2da4897e12626a9e9aa1826789a8b39260c14d53d222619be04fb329e8254c133c1acbd146718eb)
(br 98
(ke 3 3 0x32235d7d26a738eb)
(br 190
(ke 4 5 0x2f4f735c6f8b689ea6a3898259ce7)
(ke 5 8 0x67ada6342ca35d874f53518d26a5c45ec62d355940ad3969a98f35ccf18f2e4f75b55f))))
(br 140
(br 158
(ke 5 7 0xcf30cef1d635c7185f46f17a17a9a9ce19d1426f8ef6f53531a2f4d5)
(ke 5 7 0x2c226a1de2fcc6acac18be8bdada0cf3bc738df5956707393a06b27ccf3bc6b8e32f559))
(br 115
(br 119
(ke 2 2 0x1bb5957d)
(ke 5 7 0xaf857d6d6e4634a119f15a12a588cf97abea6a2b25b49967c9f16233d7d15933eaf85f5bd594c5))
(ke 4 4 0x5b4ad3dc675590f73bc5859f))))
(br 140
(br 158
(ke 4 4 0x1a95f47cba25f5990569f25f5a1)
(ke 5 7 0xc58c7ac2122aa92a2aa172b096d2fc2fab09622da5949319e6f84ab4233c6f095324e70913bd67))
(br 115
(ke 5 7 0x2aa5f436c9eabe1b63423b48d5b4554b88b93545b49d15a6d93d4d41925889a9224f4ef)
(br 170
(br 95
(br 118
(ke 3 3 0x74cbd89aa621b63549b)
(ke 5 8 0x4d5351367b9aa26a57c5499e306758234d506a8df234a53e42746a9b60d527c27ca50a533cef))
(ke 5 6 0x7192a28c59cb509a9aa18633d5f0d5664679ae38c8d3dc136718d509b274db))
(ke 5 7 0x9f2e21f4c95845085cae2b084faf2cf824cbf2d42d45958b2f2284b09ee16a1ee2d56d0b55f53d)))))))))
(br 174
(br 175
(br 123
(br 90
(br 107
(br 94
(ke 3 4 0x688fa6087106f26db1)
(ke 5 7 0x950831326784f8c3132328618f622d111362223d83e9a94d4b59aa19e05d27c4d9353556d))
(br 113
(ke 4 5 0x6045e8c10f962cbc9aa4d86a99a15627cb9)
(br 104
(ke 2 1 0x24cb9)
(br 111
(ke 5 6 0x2342853530c5f888b46e298b0f918f3556d26c1865b49b0592acb9)
(br 106
(br 77
(ke 5 7 0x6a4b698117e9a8bcb1e17a2fcc0a2209f1f45b4591425e4b7)
(ke 5 7 0xbf2dc6053530c6a4c08fa0b72b4cd0618fa0fa604b719a5082c96d0931fcb9))
(ke 2 2 0x1f4b6895))))))
(br 120
(br 97
(ke 5 8 0x3348d634bd81b5812da9ab1a15667d6b18119abd85096e6a82343db5e1b4604234cd5ec9d)
(ke 5 8 0x17612636ada9a96b2ecd509b19a1426797e1765681fc4d9aa5582343f8cf334b7))
(br 95
(br 107
(ke 4 4 0xd53446a8ca5b4c163427ccd)
(br 106
(ke 5 7 0x2e58d11a31a5b8c68a11fc445773345e4aa8c126c2f47158d1555b41425e96d26c9d)
(ke 4 5 0x4e96e619be668bd0cd33c30cd1)))
(ke 3 3 0x2da3358d0df0b73357b))))
(br 96
(br 72
(br 115
(ke 5 7 0xbcb0e5ec5ed853025e5590e317e254b719717633d67)
(ke 5 8 0x2ca1672d4a11562d49313559427a5a99e6f80d66a97e0830d65f99e77824cb599e2ace3))
(br 126
(br 109
(ke 3 3 0x13ed284f992302324a1)
(ke 5 7 0xd0ace19e3155939c4d4e74f44a95935c16e739592da2f4e316b0bb324324cf1ae38ccd))
(br 90
(ke 5 6 0x16d1ae1ce8e86f9722f26f8c968437c62b02b382dce71c64a837c7d0df5b45b41f4bd38c38c684e72e53d)
(br 54
(br 189
(ke 5 7 0x1aa3442e4bf06b37c3c4cd0b919a26cdb0db38c39cbd)
(br 207
(ke 5 6 0x78861936e285c89ab8a739de31439c8d0e7284334f16bc564bd)
(ke 4 5 0x39dad2fc668b8a7a1aa4f56d0a111a5f567)))
(br 45
(br 189
(ke 5 6 0xbd0c930c1565f99a2fcd51de0c52e4e70cd36cbb15927a36ce3)
(br 182
(ke 3 3 0x13e6848959c3c53d)
(br 226
(ke 5 7 0x3244a93a2548e8788c91f42544489f3344f0cd1714f4c2871af2112b38ca19a32565)
(ke 5 8 0xc097919a27a2e45c9b64f49f0bf4742dc27c8d3344f4b398122419acf967595af))))
(ke 4 4 0xac91d3bc6f99a19a7189b))))))
(br 177
(br 109
(ke 3 4 0x16d1f22f4668fd)
(br 120
(ke 4 5 0x688d519e5b433ebc96d33430c6682dda93553d)
(ke 5 7 0x275792da33d8f4f4b692630cbf2b219a649be16d63c5ac24cd54f46bcb7192564e3)))
(br 213
(br 78
(br 179
(br 216
(ke 4 6 0x3425e4444bd19ad08775a1325772fa0cd3c581)
(br 192
(ke 4 5 0xd7334ef1b616a6f8c69ce34267577)
(ke 5 6 0x1d1078b1ae2864b3a1ce39dc5744244bd1c517a66839cb50c33c42d4c95b5a1)))
(br 158
(ke 5 6 0x2da6b85e9b638abdb522f6c482d5895b4d516d0c33c4cd)
(ke 5 9 0x316bd8e99a3354d78bd192bc85c98136c2ec648bd62d9f17b0c367c244ef0c33c4cd)))
(br 69
(br 109
(ke 2 1 0x37cfd)
(br 179
(br 115
(ke 3 2 0xb56846057d)
(br 111
(ke 2 2 0x1426a8ab)
(ke 5 7 0x18d334b599a31a68861866aca678b28c32ac234334c32dc63cd185b89316ef398f6058d354f1)))
(br 158
(ke 4 7 0x1a95c4b69aa78830cef1ae6685a9ce1aa334df)
(br 102
(ke 5 8 0x19f12262cbc96d33c2fd9f0cf0fe67cb719f19f2dcc33c433cdf)
(ke 5 7 0x628cf9e2d19ad136489e26a8bd1656b4911ae39cb55e468d6d)))))
(br 60
(br 109
(ke 3 2 0x5599a7e96d)
(br 179
(ke 5 6 0x6b84a8d73257b3bd7918f6045a9aa1a13242ec5aaf27386182fcc32cc5947e8449925585a8c524cdf)
(br 158
(ke 5 6 0x17217130c6a99a0e72d56d0489aa26a599aa5a86f98635da9)
(ke 5 8 0x2445c96d0499aa39cb503bd7935473b3e0c962d791be325c306f936c786497e2ac2ec3f8ef2dccd))))
(ke 5 5 0x16d1c66696a6aa7a59cf10cd27a59cfd13d2ce2fc91))))
(br 195
(br 72
(br 113
(ke 3 3 0x355591e462d3d)
(br 111
(ke 4 4 0x2b259c2d4cd17e1112fc93)
(br 115
(ke 4 4 0x17e32eb3ab2ac972172b397612a564cf)
(ke 5 7 0x5f85a92a314d199e67c62d3d0cf59cd5284478558ce3545d8b7334f1))))
(br 94
(ke 4 5 0xdb0d72d46695926c2ed9f1ae36c9d)
(br 182
(ke 5 5 0x5c866a7a59d3531e3169e9672d416a678db0cd324fd)
(br 102
(ke 5 6 0xc097909b16a3247938c324679e2316568b3142649673f5c5)
(ke 5 9 0x6047e822ce72ce2ec648df2e4628b53f5c50df0739923446527435cf1)))))
(br 93
(ke 5 7 0x6d82f69e9e26a8618f935c2d4634c4a7a17c4fb1668d9f09b1724f57b0b9244e7)
(br 223
(ke 5 7 0x16ac59792ee0b5604bcb3e316325670648bd62cbc9675ec624bc87889e9ce36d8b18b2da64862cc959c7f)
(ke 4 8 0x1922d4688b397e5649e9be6a8d716d36c93))))))))
(br 170
(br 179
(br 119
(br 189
(ke 4 5 0x13a5b8c96c4314688e75f433589)
(br 72
(ke 5 7 0x1830ab62cdf32e5857733e0cf6f5b10d51b174d8d11118d33d89)
(ke 5 5 0x342664c49d33446a87b9826259711a66b1ace98d2fa17a3358b0b7625b1)))
(br 182
(br 196
(ke 4 5 0x1c30c399e28ccf1bee196a09d354668d08d52d58d)
(br 198
(ke 4 5 0xb5182e796a335a123463cd5)
(ke 5 9 0x60dcf3320f739e37d9963cb50deb1e19a619e236c334f3064aee2acdf68435c2bc5f9e63426f96ae197b)))
(br 98
(ke 5 7 0x30ed08f91e2de9460f370d9904884699a5ab12342624c499e39c6f96a312e0b3e1826257b)
(br 91
(br 189
(ke 3 2 0x6c4c4afa6259f)
(ke 5 6 0x18d2fc6646896a668c93cca32ee33c634d528c4886696a355893c43066acbf19767ce7))
(ke 2 2 0x37c668e7)))))
(br 187
(br 123
(br 90
(br 91
(ke 3 2 0x3c47d354354e3)
(br 77
(ke 4 6 0x17e234889aa1aa668d70f91aa2fcdf)
(ke 5 7 0x684678e31f4d88fa2f4d72da9a8b6b1215e2fc15e6a9be3446186c48d3357b)))
(br 95
(ke 5 7 0x8eb3e634bd9aa13a6883f85586aaf6c796b0790fe5b99a16d3546688e8d52dcc1)
(ke 5 8 0x5596d26c4e82bc9b3c4509aa3443626a97a0cf17ac78f318f2dccd)))
(br 102
(br 207
(ke 5 8 0x679890af5e4f10bf3bcc7bae10232e5bb42342b5813ade89f3bc3bc9b0bf5ecc9)
(br 214
(ke 5 7 0x11a578579e63126a8ab3c43c87f18f2bc6096e61c2dcc4837cc31e416a57b2e61da1)
(br 193
(ke 4 5 0xc396e5f8af0648b773cef0bd8f2684df)
(br 98
(ke 2 2 0x234758b7)
(ke 5 8 0xbf15e1bd5e4235a15b41972dde92d61c617a5bb42d29b12358f2d62dcaf04696ae79630b561d89)))))
(br 207
(br 95
(ke 5 8 0x2d5b147418a8e9821aa33c9d5ecaf182778e70ef15e6f875c3bd1135473936488324df1bb39d31)
(ke 3 3 0xef1be32456ce7))
(br 193
(br 95
(br 231
(ke 5 7 0x474df0ef624579be488314a33c415e6f8e72d4674c4af616d6858d)
(ke 5 5 0x6bd872f658c3bdab17b58c579221466484e98d304df))
(ke 5 6 0x778e70e361c6a8a32ac788e72bc3146848e97b324df))
(br 96
(ke 4 4 0xbb314254b50b52f66a98d)
(br 72
(ke 5 7 0xc51aa28cbd1aa16a4685ea22578d08c79cf6245b97b61c62563)
(ke 4 4 0x5d9ae37c790b558cb53c4c51aa2f4af)))))))
(br 195
(br 123
(br 189
(ke 4 7 0xb70cd316b897126a6a98f0d537c6d93616333589)
(ke 5 5 0xc6ad6634d74d463c9b16a6a8d11465b85a89b0b52dccd))
(br 109
(ke 5 9 0x14663410a628bd665bd0c927ceb19f1464d860af60f2324cd)
(br 102
(br 91
(ke 4 4 0x6486a9e2c799f15b2fcf30449e22d4cf)
(ke 5 6 0xd51e658ccf31433c58dad5b43cc27c6798ab585e58f5ec5ec63cc197b234c9))
(br 95
(br 189
(ke 4 4 0x73dbd18f5b4136b6b0635a4c59f)
(br 182
(ke 5 7 0xe1873de756d8f0ccb369a96a3ac6f45a85a93663583)
(ke 5 7 0x2441363cd9f31aff84d9e6d29368e8bca6a65c6ed312d41973ccc5067d7965c9b16b4d5bd)))
(ke 4 6 0xd123a6f99211a16a4d9c613e6b867d9739c5ec95)))))
(br 123
(br 189
(br 104
(ke 2 1 0x2fccd)
(ke 5 7 0xdb37c5786695616a5b8b711a6684dada5f9aa1aa6c4bd2da5791d0d51af2dce30579aa6f8cd0cd36cc1))
(ke 4 3 0x1932acb53126b5895b563))
(br 193
(br 95
(ke 5 9 0x2d4c68cc9aa37dcf15e2f22bcccb7ae18e7b3e0d6b9ebcaf62f6d5963)
(br 120
(ke 2 2 0x19aa98d5)
(br 75
(ke 3 3 0x254c10a3664304db)
(br 215
(ke 3 3 0x9f0ab2bcbd8ab334df)
(ke 5 6 0x15e334758669be1d61825586697b334c937c2542accd2bdc30df0d52ac62c334ab38cb5)))))
(br 102
(br 189
(ke 4 4 0x1a5585b115ebc83c4af625ad)
(br 181
(ke 2 2 0x70ccf989)
(br 177
(ke 1 0 0xb5)
(br 169
(ke 5 6 0x1ab2f45f855bce3766fada356c4864ada37cb50f31be5f8b70df2adcf)
(ke 4 4 0x5f98a5e8c55e42d4d51e65fada2e25b4b7)))))
(br 214
(ke 5 8 0xb68b6b565f8e78df2d46246ade71d65fadaad97d0c4adab181aade96d2fd7b)
(ke 4 6 0x1971be4c48e8bd9225f96b0bf58d9f))))))))
(br 120
(br 195
(br 103
(br 102
(br 98
(ke 4 5 0x910912d4c7b7667c9f0b523424565)
(ke 5 6 0x2d6312c782cc9119728cb75adcf63c648b70c965c2d45996558cfd))
(br 123
(ke 3 4 0x32e6ba6a2dcb5)
(br 179
(ke 5 6 0x5942dcd5244489812f2cb8d685bb1eb696a0b5594fd)
(ke 5 6 0x4d46298d33e1225a8604d5664d496373d811aec796b5b4b54f4314a3))))
(br 106
(br 72
(ke 5 7 0xb72bd670b74f42dccd15319d4f48b26a24c9b13d5ac54cc509d0c693524c8b2dcbf)
(br 189
(ke 4 5 0x5b8bcb7a35ed4b826b4d7a7ad497917963d6d)
(ke 5 7 0x31e67c136b697e13527ac087d0d71364f84196e7b85b97eb68224b7334b5)))
(br 121
(br 207
(ke 4 6 0xd119a2bc244e713e628d12fc2fcc9)
(br 123
(ke 2 2 0x6bc668d1)
(ke 5 7 0x91146628d112a15e5a846865dad27c31e65dad2dccd1970b55b411a5a857946628688cd5ed67)))
(br 95
(ke 5 8 0x1d65b415a5b85bace60d7d0b7244c526a13a649ce0a32dccd)
(ke 5 7 0x1464f9831fa67c9f0cb8bb27cb7334b382bcc915b25435d3d0648fd16e314af59ce7)))))
(br 190
(br 193
(ke 2 2 0x1de7398f)
(br 179
(ke 5 6 0x1fa678c533cc31921c32dc2d4254cf3f4d74c435c33cb71860b533ce70a331581)
(ke 4 5 0x19713167cad8c59795dccf18f344f7)))
(br 187
(br 123
(ke 4 4 0x2f6bd9de6a8ab63c5b4cf0bf0d535d35)
(br 199
(ke 3 2 0xbf67c67ccf)
(ke 5 7 0x19f1de3f8f317b67c28cc32fc60ccfa6a3bc4f93e2fccd73c5e59f04e8feb399219f304cf)))
(br 207
(ke 3 3 0x31679ace5e459d7b)
(br 199
(br 179
(ke 3 2 0x5b4cf3dc6f589)
(ke 5 10 0x1792b60912fc9a96a6a8e34f43f43f5cf33c2b658ccf1cf354cd1ee09b4f47b8cd1c6bd8c9))
(ke 4 5 0xc516d3242fccd32424cc33bc2da625a1163324cf))))))
(br 195
(br 126
(br 111
(ke 4 7 0x16d2b4509b6564b38b919e2f659c5b4538a136cc5)
(ke 5 6 0x5f5671590b359dbf2b2ac8f260caf32467a7a19eb38c90c51ae6db5e18a2b259cc911e33d9f))
(br 90
(br 158
(ke 4 6 0x9b0cf0fa4fb5e35cc0a6a0d7274b7)
(br 179
(ke 4 5 0x558b708b2fc2ed7b2da11a2dd89)
(ke 5 7 0x16ebc95b2da122bc98a5b42da46a6a1be3145f4d72624d85395b2dcbf)))
(br 72
(br 179
(ke 3 2 0x62af66248d)
(ke 5 9 0x4a8ad96ed29972da1793553516d0e62b654c9f2ca6297e18aac862d5906a97e1beac8c56957b))
(br 78
(br 189
(br 190
(ke 3 4 0x6bcdb2b2312b3983)
(ke 5 8 0x3426a5a1336cf93d0d0992b38bc9a560c27a59de162437abc864b4261471465dbf69559))
(ke 5 6 0x3ad7960c6959f19f16ec1946bb8cf959306be8cface2ee59d8d))
(br 91
(ke 4 5 0x1831d613e2daf6cf9aa3acbd95b2fc2f4a3)
(ke 5 6 0x3ac9eb521b662862ab2bd86d862ab2b696d2bd595ec36c9eb1a11a254eb0ad28d35))))))
(br 207
(br 189
(ke 3 3 0x648df59c5dcc1)
(br 193
(ke 0 0 0x0)
(br 197
(ke 3 3 0xcb9bd0fd6ac68cbd)
(ke 5 9 0x9d09d31418abc9823563042bcc96ac678df3f46f5891bb1bb2d46f433cb570c3b25a8e2b7ad1b2eb3993))))
(br 179
(br 189
(ke 4 4 0x5995e778bf3242bc7798235e60cdf)
(ke 5 5 0x18217e5a8c518d3bc2e4b319277b9e2cc564c933c70c60dcf37cfd))
(ke 3 3 0x18ad5b865bb566097b)))))))
(br 120
(br 170
(br 102
(br 91
(ke 5 8 0xcf89b13a1a25285f883136bd86a8a52d4254624bf3ac35e67d8d16aaf8635990cf35a3126a92a34491)
(ke 5 10 0xf32fcc52942fcd519218a6186295e57c294294d50ed30c1865f9922daaf93605d2d4cf))
(br 123
(ke 5 5 0x2be1a27997d2956d2a4cf18f057b1e4d9aa0d15b4b7)
(br 95
(br 118
(ke 4 7 0x1d634abd8d12dc3457b2da14a548a16343ad99)
(ke 5 7 0x16a34464ada0853446195b176759924e8489a2c689b13a35a04db82b6b1a369aa0b55b4cf))
(ke 5 6 0x9d1da1aebe8c699e31ac48c68c699eb683548f18d2bd83))))
(br 160
(br 175
(ke 5 5 0x3261aec396d1ae6aa7a1eee0adac6819e7b99f63579)
(br 103
(ke 5 8 0xb2b0e9e96a5b8cb8cbaf2c6814a54afac48d68c78c7a7ac6ada2ca63c63d7133e0588952d57d59cfd)
(ke 5 7 0x5b8d563c6185b4d518631e648b39a25796d1da30ca90a93240dab69aa16a3245b4d12dcbf)))
(br 175
(ke 5 7 0x2c4cf6b4e0aca9e8c6ada6045f5b10d56343925aada9e8335cf392b6b1a695915c46c579)
(br 169
(ke 5 8 0x16d06885fb22b296d5fc13d306b297ec38634bf63c59cb697131a66cfd362c88b293d61ccf)
(br 207
(ke 3 4 0xcd98734a62433579)
(ke 5 8 0xbf9c62bc6057f18733cb8875afa9e8489711b12fab289e9d65f8b387e8c499e3ad8f0eb2fd6d))))))
(br 192
(ke 5 8 0x5fcbf1c62fe6d85fab26bc444ac87e9b66f86a8e308e9fa6db1e57d19)
(br 126
(br 140
(br 175
(ke 2 1 0x9e98d)
(br 113
(ke 4 4 0x2c4cf91e609b66d8af33e5fcbd)
(ke 5 8 0xeb2ce648bd0df33437cd7059cad8de6f98633e18a17626ca098963d5b23d8716d2b2bf81fd536bcdb)))
(br 100
(ke 4 7 0x35c5096d37c58859ccf31e6d83346db22af959)
(br 175
(ke 5 8 0x31a9e8cd6bccf5f4498c518619e599be5a82ca31ab89852d53d2b26b8db)
(ke 5 7 0x54b1e5e8d71861620b15f4b537c2958717163d3d12a17d31eb396238ccf))))
(br 102
(br 198
(br 140
(ke 4 5 0xdf31e648d51b60e35c55f)
(br 95
(br 170
(br 91
(ke 4 5 0x1da33e548c360c539d61fc354f7)
(br 100
(ke 3 3 0x3faa6548c3)
(br 118
(ke 5 6 0x30d972da548c32a5b973d775ec5eccbb32468bf8a90c35b49b0c31af6b55f)
(ke 4 5 0x3dcd55b45496b0f763cf307f16d3cccf))))
(ke 3 3 0x37cf75b4bc965))
(br 170
(br 80
(ke 4 4 0xc484aabe5ecc911a3b4a9)
(br 175
(ke 3 4 0xc3192648b754cc79ad)
(br 195
(ke 5 6 0x1367987996e3326a8cf85b92a64876599294d699e324a9)
(ke 5 9 0x14e2cc294e31531aa6b58f23433c648c32a43cc7b96e5a859cc90b699e35464b1ecd86a8b70a532483))))
(ke 4 5 0x6f8e35c4b52a6c88c9312b6979))))
(br 170
(br 95
(br 117
(ke 4 6 0xa9afe378871872dc3245e8b71e6c78c3)
(ke 5 7 0xbfb127b879b1e6c43cd7b17f17b1fced0b518f5ecdf0ed1aa37d9f))
(br 100
(ke 4 7 0x79afe2f6c7b5e30c20d9f3360cf3cd87)
(br 80
(ke 3 3 0xc49191d61be3cd7b)
(br 90
(ke 5 9 0x2f63cc5ac29d8f5fdaf0a516d2f6c7b3616e478578de11a409e616e528bd0b73541892a4f333d87)
(ke 3 3 0x67c4d9b6c78df)))))
(ke 2 2 0x1d656d6d)))
(br 170
(br 95
(ke 5 6 0xd2136768bd97b3b4972942dc679223326ecb3ada19e3b531)
(ke 5 6 0x9519257c5b84d9f27b88d1923e931254b509d06d464db))
(ke 4 7 0x5f53d13d2d5af2f20d52e29eadaaf8c9))))))))))))

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H2_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro c hex hav
  obtain ⟨s, hm, hr, hb⟩ := hex
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact cube0_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube1_ c (not_goal hav) (factMask hr) (factMask hb)
