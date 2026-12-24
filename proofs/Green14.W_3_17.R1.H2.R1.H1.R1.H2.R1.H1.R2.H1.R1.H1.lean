import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1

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
private theorem cube0_ : ClosedState 279 (0x810001b00000000000000000000000000000000, 0x6e002400000000000000000000000000000000) :=
(br 158
(br 102
(br 112
(br 170
(br 196
(ke 3 3 0x382bdaba2baba969)
(ke 5 8 0x5a428eb4aae5bccdb1e54d4d714af8ceb065f466c54b1e54d610cd9531d15edd55d433acd9532d26555d))
(br 186
(br 174
(ke 3 3 0x142144ab189285a5)
(br 85
(ke 2 2 0x18b2f569)
(br 234
(ke 4 6 0x18f2d25f4bdaae346b195333a4d8ab97b15358d8b)
(ke 5 8 0x31e58cc5854c9b0b316e3e892d79365a95b0d362c56c34ca98c726c3d8bd8ed28e54cc3284bd))))
(br 90
(ke 5 7 0x548adb02bdaaebe8a9a7e9d97b166d29955844bc56ad20588816956919570589)
(br 210
(br 82
(ke 4 5 0xb7b062dec585baf656d4d)
(ke 5 7 0x58c18ea6ade31e584b18c7ababd82f6a685395697816ebda9a284c35a42f6a38b7574b486a53589))
(ke 4 10 0x12abd9425f54d5bc62cbdaae2b6b09630a157595)))))
(br 118
(br 91
(br 174
(ke 3 5 0x584a9af631cb4989)
(ke 5 9 0x14d16abe9592aab78bdac25d4584585552fa25e2f6a9aeab18c58ba8b53169784a98662569))
(br 119
(br 170
(ke 5 7 0x4f9992de5d431e46ad2574a984f86c4c10a95845a5892357b)
(ke 5 6 0xb49661664f97d2d212a3eb3a2f65f43d56923c5ecab9692cc8d))
(br 175
(br 77
(ke 5 7 0x2c2cd92f186106c49531895745ec4bc61847b36cf9631a954d75)
(br 84
(ke 4 5 0x1611a5535992f6186abaaa17eba8c7)
(ke 5 10 0x13b1892ec54cc495617ec583d4df13e34acc957674b09892fc6195d0ccb3a304c495d5548d)))
(br 189
(br 77
(br 166
(ke 4 4 0x61957382c4861a5eb4953)
(ke 5 8 0x294548bd18957489754811532a4ae84bcc32a65e852982ba86192f15554d6114725e54c85))
(ke 5 8 0x13e0d65f84a9860cdaea624c328455854b3261982aa8cd95330ca9584b48aab1219b312aa9955748d))
(ke 5 6 0x21c4f93b19930ca98ab584a15d46d5692ae2eaa98ad9572a589)))))
(br 94
(ke 5 5 0x2d22345d4f10d323d4734d752c21a628e34d7b534f5)
(br 121
(br 91
(ke 4 7 0x5545d8ab2c6c184a95d62ca993b)
(br 105
(ke 4 7 0xc797d2c614261847b162ac63d530b198b1fcb1)
(ke 5 6 0x15b2ccb4b066045fab6484b4afa2b6ba8618598bb2356f)))
(br 97
(br 119
(br 186
(ke 4 5 0x1555ec2fd9b14756cae953)
(br 170
(ke 5 9 0x30657ccd9822fa66d612d2183705895ec2b666c5298220599147312ae953)
(ke 5 7 0x2ae604ae859ad25bc234528815f42554715f294598d6bd9572d24689517b294a982349556c8f)))
(br 91
(ke 2 1 0x22d8b)
(br 120
(ke 2 2 0x564a9947)
(br 111
(br 105
(ke 4 6 0x588a99364688f51c3a959)
(ke 5 8 0x1522c49b15a0ea4795608b2a4a1050854a9a4d95f29414a0da5749b166608bdac22f628e549695348d))
(ke 3 3 0x15f204a9947)))))
(ke 4 7 0x5d44694a6f86fad21beac96217537cd3))))))
(br 112
(br 94
(br 105
(br 71
(br 169
(ke 2 1 0x17b6bd75)
(br 163
(ke 4 4 0x35986bd8b52eabd93626a5d55b)
(ke 5 7 0x2b65a58f33ead97516ab78c7af6738244ad92a2de5f5351892d45ec67d5b5d55f)))
(br 89
(ke 3 2 0x15ec59472bd7b)
(br 197
(ke 5 6 0x12e2ac2d49b57c2d49326c5bcab2a63f8b78ae95a56caf)
(ke 5 8 0x2d25ed5f0fe4a8b7826d4731ebd84187f5d55d4d41ecb526c26a3f956af85a47b2de1fd5b2842b4af))))
(br 97
(br 90
(ke 5 7 0xb3175316ba96130a5f53923c55cb484782b88111e3daea2c65d4be9854e4a1)
(br 154
(ke 5 6 0x8f1571945f4ae8ab8478da28d7514d604a91a52b24e8915bca1)
(br 194
(ke 5 6 0x28213a5094258cb79692449505992e13a2448f574a35d43b56f12f11e9c8ad28475)
(ke 5 6 0x328c7284518ab05194223c3292e156489755a43285191a08127456c5356928c23d7528495))))
(br 80
(br 173
(ke 1 0 0x153)
(ke 5 7 0x2a627c57ca995658c2dcb7849abe7588b92f0d64f89357c5fd535ed6f60ca987f11724d7509358c9b))
(ke 5 7 0xab0a51a550436ab096a16ab493655a825a40b24d96a675751f445c7f05924c1646b26c1fc970b556c8f))))
(br 105
(br 90
(br 197
(ke 4 6 0xadb1eb496ec493957cba8d89895bc56caf)
(br 173
(ke 5 7 0x14726acf91e17551c5a55f28457d6f09309a98123c9b0c494243b1e07b63caf)
(br 175
(ke 4 8 0xb49423a268575272624a15ec13526dab23c23cab)
(ke 5 10 0x5d57b1475bc31ec79475a4c4af65d4b7aaa136a9861aae28e5bd63))))
(ke 3 4 0x5f54d2ae186ad95d))
(br 97
(br 78
(ke 5 8 0xa39532ae6146556106d5f411e56d7d655575f4ad850a9a5656f2ba9a8255613124e555)
(br 118
(br 90
(ke 5 8 0x389360de508ad0eaaea5848f17d2aa9c8ea840b12584204ad5a41bc4789f55c15b2ae3794221d6f)
(br 80
(br 87
(ke 3 4 0xc595b5bcb4975)
(br 74
(ke 4 5 0xb495d244b78695892a42a575)
(ke 5 9 0x3d8f26faea30a54854b122ea568ea2ea2ea21d5706d2b2b7a6a15a62465)))
(ke 4 5 0x2aaaa9664b855479254a90695395548d)))
(br 70
(ke 4 7 0x2aa61d612c65bcab9662fa478ad)
(br 90
(br 71
(ke 5 7 0x9118528e55cafbaa6157d02b57d55d351b45bc30abe8c0a6a3885095a5844d)
(br 170
(ke 4 5 0x4d26c5796f04d2544e4a1)
(br 80
(ke 5 7 0x1911b4c28aba6a17d55d8917b2ea5f5392d206f58cb495706b56cad)
(ke 5 8 0x9a8e224c5b9391460e2358408912b42f6b496309f55cb3))))
(ke 4 4 0x55c558c087b55d752842455d)))))
(br 90
(br 173
(ke 4 4 0x22e54c2a64daaac4a724989f1835d4a1)
(br 189
(ke 5 9 0xb12dc57cab93e1421c126cc48a767c7b555170551557055316318557d2f)
(ke 5 7 0x382af8c1aaa55c1366157524d5f1854bd6307b38255cc0858d5f3ad530afb0654cab)))
(ke 4 4 0x58c4a8aab0a0b758ca91412a62a4ab)))))
(br 94
(br 105
(br 115
(br 197
(br 87
(ke 3 3 0x63d5d0b75bc63d5b)
(ke 5 8 0xa9957136bd8c2b122d4ababe2a6ba80da3598622c4dade1562ecadaf6af96f16a5d47f))
(br 80
(br 63
(ke 4 5 0x9b58caf9472de4daf62be67d5b)
(ke 5 6 0x15756ca98cf89b5ec10eadade4784d84f08f2d45a45aab62c6ba99d30abd95b17d5f))
(br 71
(ke 5 8 0x7f3025d59f2d2ad8ab17226d5f186186a398f5ec5d55309b2f656cb5)
(ke 5 6 0x55c11ad497d5ec26a5689a936ad8c0b1e6cd7b2de58cb3))))
(br 97
(br 119
(ke 4 4 0x8f23c8f5ed5f15760c56d53)
(ke 5 8 0x15b06d3d456c8f2b662cf509b1751ea47af6af87a9475bc5789a8f50f556c17d26d5f5ecbf))
(ke 0 0 0x0)))
(ke 0 0 0x0))
(br 118
(br 97
(br 90
(ke 0 0 0x0)
(br 111
(br 84
(br 177
(ke 3 4 0x4e4b098515f5d426d7b)
(ke 5 7 0xa698b5bd5f147272aaabebd95b1555842cc5098b5d4306aa85fafa28460c285535d557))
(br 82
(ke 2 1 0x3c8bf)
(ke 5 7 0x194c12245d4790aea6a26a312aeaaa4682ac1563591a609220ae91a4d4c12842de9a85ed355d4ad)))
(ke 0 0 0x0)))
(br 111
(br 96
(br 154
(ke 3 4 0xab5ed5d1895bc28575)
(br 70
(ke 4 4 0x5ed892f6ae8b097d2a42a4a5)
(ke 5 5 0x49942a997554ca517b57450aa655855855952738529424d94244c4dabe2a49f)))
(br 92
(ke 4 6 0xa52c25495d2ea6142fd35)
(ke 5 7 0x9f2a609f5eca995613b2a4b095215eaa91a13b2a458ca94ed7b2642342aca92842ac5053b294bf)))
(br 113
(br 189
(ke 5 8 0x15626a2a66396e73aa6378ab18eaf87f0b306f2ac304b73bc2ba608ab2bc2d49f)
(br 96
(ke 5 7 0x4fc2dcaf15b2ae54cef1572a5550bfaaaae850b0a2aa5aabe2ba5d535)
(ke 4 5 0x12627d5f15554c57d6315b2a658cb5)))
(ke 0 0 0x0))))
(br 122
(br 99
(ke 3 3 0x15b1625098607530cd3)
(br 105
(br 97
(br 84
(ke 2 2 0x4e4c58b5)
(br 189
(ke 4 6 0x509352e4d0972beabe54c57cb70b50b528547)
(ke 5 6 0xb916a5f85ab0616aaf95362c2ec60ca995f62c4d45a8af56ca1)))
(ke 5 6 0x2fc4785b942b785d95b2fc28eb198f23cb51572c654c54d8f0b55bd8b))
(br 97
(ke 5 10 0x18926a2e4116589572c42c57b2de4791a0b1234991350b9234a10bd96f4d43693a12123c5c94a18b2e4a9)
(ke 2 1 0x22d69))))
(br 96
(br 82
(ke 2 2 0x1426f8b5)
(br 90
(ke 5 9 0x5593539caf8c715309539cb71d618662c8f18f2bead8ab08f156b79ce2c42fc2fd5b3ccd3)
(ke 5 7 0xd2508be91a6f98611a798e308d15b3165bc62d5f5f4e7)))
(ke 0 0 0x0)))))))
(br 154
(br 171
(br 157
(br 184
(br 111
(br 100
(ke 5 8 0xde6359d18d3541bcc50c69aa31a5697e1261265f84994e7b86f4c513eac8ae8ce9312b4a3)
(ke 5 8 0x4f9464698a08d2cc7b9aa0ad31424cd52fc2b46a87a8d5634b10c891a634ac9da0ad644e7))
(br 113
(ke 4 6 0x16a568a527cc91da0f727cd5)
(br 100
(ke 5 5 0x162588f73545aafe2b4a30ad17b1ee6a97e1de2fceb)
(ke 5 7 0x9f3dcc30b32aa2baceaaa608569552d4304c52fcd5))))
(br 172
(ke 4 6 0x18137c9f354bf97e2fe61b3aaf983)
(ke 5 9 0x1be1866f98a2d4bf1ee1aa0e12b46a9eeae97f030c2b4df17eae9eebd983)))
(br 115
(br 173
(ke 5 7 0x5d45f4bf0deb12ce97eaa973644beb2a3acc5850986316cfaeacd8b88355556458f)
(br 117
(ke 4 5 0x1666486497e2cd6f14e2f65f97a0c95d4b5)
(br 197
(ke 5 9 0x1d32de0d317eae9590c7b2eba8508d33263556f26c2f44d8932fc5689f1622d423cb33548b)
(br 69
(ke 3 3 0xb517e2ccd5)
(br 77
(br 169
(ke 3 3 0x56471b225fd75)
(br 201
(ke 4 5 0xc79b3146b897b2b25bd9b)
(ke 5 9 0xb797ecd871b1e322d986fb36336caaea5bcc083559b17a28d712b2a18d9828cbab365bd431b35f5bb)))
(ke 3 2 0x5a9751acc3))))))
(br 121
(br 117
(ke 4 4 0x3256f18e2fa46975644bf)
(br 173
(br 105
(ke 5 6 0x1712e648415ab8b22316be8ca99f5d45c4568dfafa53583)
(ke 4 6 0x4faea09f30ca32ba5d45d5a92aa5f84f8bf31cd5))
(ke 5 7 0xc316f1aa0de6189f62c8b0568b530c2fe599aa2fc354d334cf717f354cbaea3de63d6f62c9b)))
(br 169
(br 189
(ke 4 6 0x618c598d6a46198b27d751210c33dd5d)
(ke 5 9 0xbf8186bfaba4d8e16a46fd9104fa867188719130d750c30bf986bab1615f644eb0af8873ad73))
(br 175
(br 117
(ke 4 4 0x6197330d590c35d465cbf)
(br 197
(ke 5 8 0x8b12634c29a5fc644535a134c9b0c522c6344591a5fd591915546a432581342ae9aa18a3d4c18e15f4c3)
(br 97
(ke 5 8 0x2aa3026cd9d3dc2f666c9b09b5d59d2845d4c52aac1973)
(ke 5 9 0x1360e322c11a6f8ba97b15a6f99f1de31d8327c9b09b2fd9b))))
(br 189
(ke 2 1 0x28cdf)
(br 77
(br 197
(ke 3 3 0x708ef5d43bd7d)
(ke 5 7 0xc5675712aa142ba8bf8bf5f44f87baea2faaa9be2aa3221bcdf5bc33aba97f1752aa5f56f3859b))
(ke 5 8 0x1da384315711753bc314ba9be554142baa9a0c515a6f86f8c527c6fcbf5f55b))))))))
(br 159
(br 172
(br 117
(ke 4 5 0xe111aaf98b32462cad9ce0c931553)
(br 198
(ke 4 5 0x1c62fe3dc8d62ca99aa09b354df)
(br 207
(ke 5 6 0x39d5b0c8b02af86a98317139d8b384e3354c187097a315790f199b39d7f)
(ke 4 5 0xc517a578bf17956c314a30d562dc3))))
(br 174
(ke 4 7 0x1d6c58c597273afe2dc66d7367cd50e756cbf)
(br 166
(ke 5 7 0x5cc31ab7b062debc8c183558b2fc60c7b8e33545fb3ebc85e8cf9923165f8eb6055f)
(br 175
(br 192
(ke 5 7 0x18b19b0ad62ccf97e2d4628cd85fb166ab5a0f76ad9d0bd3ad79)
(br 188
(ke 5 7 0x3ac5fb1619b69d8d15a2f4b115b1916ad9d67c17ed8b061923062acd50d562cf7)
(ke 4 5 0x67417ec6b161936355b56cbf316ceb3e0bb62cf7)))
(ke 4 5 0x14618b674c59ce5897a5faf2cf8bc99f60d5b)))))
(br 144
(br 169
(br 174
(ke 5 6 0x284c587597a64839cbd305a93022b579734469553542ee604d50eb324c5)
(br 198
(br 94
(ke 4 5 0x18b2b4f73542844d8a739c324eb)
(ke 5 9 0x35271826da937c3cd792b456b52644bb95930262c3043665dcad64579177554d5))
(ke 5 9 0x15f3acccb9a644bc9892b2604e70bc97b3547393a0bd9aad680f26a8d31bed498b0c90d362dcd5d4ad)))
(br 170
(br 90
(ke 2 2 0x3cc738e3)
(br 106
(br 78
(ke 5 7 0x1771e6cfb3ac88e704d9862fcf75bc63439cb75ec6b55d)
(ke 5 8 0x5bc38d7b30625c37cd795ec198b6356f0e30c36357b17b5c48d17f3260bf982428915e55d))
(ke 5 9 0x1be1beae8bd95d324c51520c90f66496e2fc6386757b30ceb274528c1)))
(br 172
(br 94
(ke 5 8 0x3545fd772fe2f9732de136cb9ce0bf91a6a9ee1a7324eb)
(br 106
(br 78
(ke 4 6 0x33ab798131adc87b9920f767583)
(ke 5 7 0x17631634eb99a55743063e9922feaeb9a6f4d68aeb4a0df30ebb96f6748d))
(ke 5 7 0xc31733245758734d5d3248d0af9924e8a5042992588c1)))
(br 163
(br 174
(br 173
(ke 4 7 0x15a674df2e45782e57938cd50eb192628bd)
(ke 5 9 0xaf0d5304698598d491a6a8c30d51a664b3a1db355795ec1722f6698c939c2cceb2f437cc5))
(ke 5 7 0x37c39cbd5d46acbdafa17a18abd97d5e41c637d9d1be6f9a63bc354e32b5750d4864b3a2f5755f55b))
(ke 5 6 0x15ac0864b226047b9aac6867479af2ad85e832437cd52b43dcbd57d75)))))
(br 183
(br 166
(br 106
(br 189
(ke 2 1 0xcf983)
(br 123
(ke 4 4 0x9b1864db3660c1166185d88b3cd8b)
(br 112
(ke 3 4 0x7f34c9116e4d8c7)
(ke 5 8 0x4c89122c78b1ac68b7564ba8e0b0216e60cbab622b26346c5750e72c45f91616e26c5d55b31c89))))
(br 94
(br 70
(ke 4 4 0xef2247b8c90b117e564e7)
(br 191
(ke 3 3 0x17b1c2738c7)
(br 213
(ke 5 8 0x2845898e559c2226254e70a15dcab39c1fd750e12c47bb3e16e638898f75ecd3)
(ke 5 10 0x5598b2844a8b10f52258d0c33dcad9a631c67c5b8a12fa708564c9159384eb))))
(br 118
(ke 5 8 0xac942708bda2617b2858330c0e12f6899426f8bc8bd8739d6899590c70c36c5833241426f839983324bf)
(br 86
(ke 5 9 0x284162509a67082acf731a2262fd8131a5e45f9ce3d47baf60fe2fa2dd7b384c9)
(ke 4 5 0x6197b17b5dcd332430cdf)))))
(br 170
(br 106
(br 91
(ke 3 4 0x17f62ccf89560c574bf)
(br 174
(ke 2 1 0xcf979)
(br 198
(ke 5 5 0xc58bb0bf936c1861861966c795f08d66c9b64c62c8b)
(ke 5 7 0x5ec6959116a19f234244bd986ce8ce8915647b86197e2d48b0f7091565930c31ad19f6759360c9d))))
(br 90
(ke 4 7 0xed38475875afa1ce76a263dcc68bf)
(br 96
(ke 4 4 0xed2343b57711339c5ecc3)
(br 118
(ke 5 7 0x634c199132439cbf18e2262fc618618bf5ecdf18336228419230c9d674e1)
(br 98
(br 174
(ke 2 1 0x11344d9d)
(ke 5 6 0x7585b89930cdf274698eb30c324ef1833cc2b2619be4686b43898618e50a2635a30d59274e1))
(ke 3 2 0x5f88d634d3))))))
(br 174
(br 189
(ke 0 0 0x0)
(br 173
(ke 0 0 0x0)
(br 172
(ke 5 6 0x1771732ec5fdc331ace8e099d64d9b064ae62e65e9d66757f244d531a3ac142e097f3858b)
(ke 3 3 0x384c139c698eb))))
(br 172
(br 206
(br 198
(ke 1 0 0x1ed)
(br 117
(ke 4 4 0x1ecc91c20c9704c5057cc9704bd)
(ke 5 7 0x15b2e61da2f4c331cc31e65dc5ddbb306cf860cdf93a695c167d8b0c795617a508e49bd2459b)))
(ke 5 6 0x6455b67d916f4f68735955d4c687698e67dbd17319366dad0e739ac5872d8b6357f))
(br 175
(br 190
(ke 2 1 0xd597b)
(br 186
(ke 5 10 0xc89d61d6cd8ce87699d1aa1ed436b4cd98367c604eb2eed595b)
(ke 5 9 0x326c886ab5a322c69131eea1af217133e588f70bdae2a3b3a61450d81)))
(ke 3 3 0x33a654ba8f3))))))
(br 106
(br 123
(br 99
(ke 2 1 0x54d5f)
(br 189
(ke 5 8 0x17951c64cab3c5ab192ce856b129d8c98468956255515f0e351c5e5a95fc30d53)
(ke 5 7 0xcd8c6b562e2c985688d5c4c097ec5abe302a986198d0ad54d7f)))
(br 172
(br 99
(ke 3 3 0x224bb5cc31553)
(br 72
(ke 4 4 0x62c7098ab9878b3ac5afe2fe69579)
(ke 5 8 0xcd88d62cc0abe17abc9771933163260bf2358b5dcbcb1a54c62d7f)))
(br 137
(br 99
(ke 2 2 0x2aa70953)
(br 170
(ke 5 6 0x33e6241c6bcaf62f617b34d8963466dbd13b27dc12f622571)
(br 189
(ke 4 6 0x11a6a4bd6259d4ec4edb51895e5a5)
(ke 5 8 0x2f25fd892fe5d4bc97367c1beb89732fec6b9a2ee1225e4c593e2fe448b884faee5ccbfb1a385a5))))
(br 207
(ke 5 7 0x19b33aad8d48b9b9a4a8f1022d5b5545557b1890bd5c4bc98117a2e59d2f26257b4ecbf)
(ke 4 6 0x5dd3b2fe5ccad97e1552fd7b)))))
(br 98
(br 112
(ke 5 7 0x519cd0a34ecbd942332aa97d44c5e4bf97333a5d559)
(br 111
(ke 5 7 0x1775544ecbf09d97e6485193e192ac9774eccd953048a764f8a3af656cc3)
(ke 5 5 0xcf9e617a788399865ec2f6bd9535d4df8e657d593acc9)))
(br 118
(br 172
(ke 5 7 0x2359d1be31a244a1304304c7030d9f284e10b9966b997f31a1a72fceb62c5fcbb97328431a3299d5e4c9)
(br 137
(ke 5 8 0xbd84689317b27c24d5367cbd8df06d2bc624bf91a7198213e5ecc30cf97b284e1)
(ke 5 9 0x56c6f9792fe5cd9f06a4c967d7b0ad5d456cc72fc6745ec7597e31c95)))
(br 94
(br 112
(br 100
(ke 5 8 0x17b27618b6a4ce9795d42ea4a8ad54c3dca30c5b02a697557cbb855afe54d59)
(ke 5 8 0x14d226698c71ee1863dca312a5085e4a15d4ac814631d75159534a114d5fda5))
(br 105
(ke 5 8 0x39d8b56467da739d7328e33ead9531131e22fd7b0a995f30cf7)
(ke 5 9 0x21c518af9af28e4a863ca35ec5ecbf0eb13e3589556427cbf17528e51828da917ebd9ce3dcc9)))
(br 100
(br 95
(ke 2 1 0x39d7b)
(br 189
(ke 5 6 0x73af2638af6a4698bc9c218634c4ece33dc09f0a76753b3dcdf)
(ke 5 7 0x56caf39c718df15318b276c69ee2a63dcc7173037d5f4ecf70a356d9f)))
(ke 5 8 0x14244ce7091122a99ee509c2618c70c597b3dc899a62fc5f4b9))))))))))
(br 122
(br 166
(br 105
(br 100
(br 171
(ke 1 0 0x153)
(br 183
(ke 5 11 0x1e663cbb857b5662c3357b14e1fcab2b607b92ab4860cb708d30d7b2ec5ec9b)
(ke 5 6 0x54cab1ab63c6755f1432be5d863d7709b156af95362c1564a8b706392a5085d49530d7b)))
(br 121
(ke 5 8 0x4a9591552fc254d515a0da11a3f9422b468889089255690c4ad22a57515b55ccd)
(br 94
(br 180
(ke 4 4 0x6748950cc316ec58a10b71862857b)
(ke 5 8 0x57d8d62c896acc791ac6ade55c55d5b2ea08d28e23c5bc46afa618b75ec55d53))
(br 106
(ke 4 6 0x30c9523cc31692bd4706d24c5b985)
(br 102
(ke 5 7 0x635772beb4ab208d5ed470952dc6542ddc120417b60ca99025f557)
(ke 4 5 0x17e23c204c295a17e50aea2dc4997d16f51ca9))))))
(br 106
(br 175
(br 180
(ke 5 5 0x584a18d68a39ab7559d37c5f85d9862dc624c699d3358b)
(ke 5 7 0x9b18531a5d9ee6b45bb5abd9850c59ee16e2357b6356f04f936306bdaae1ee55d75))
(br 161
(br 94
(ke 3 4 0xb48af11a2a6558b7)
(ke 5 9 0xbd8688b792a5595361cc796f26cc716209f1566395e13e19a8b84f9593ccbb17709b5bcb7))
(br 189
(ke 5 5 0x52b3a1be31c7511a618559da12ad68c326cc933430caa97a25458ad22fcb7)
(ke 4 9 0x18b54cbfad256c3dd6f2ae0f162d7518b2dc3dd55))))
(br 111
(ke 5 9 0x559172fc2d2558b133417e5497b2b26b4a11472345ec8118317d55ca933430654d572f65a4b130c1ecd1)
(br 104
(br 161
(ke 5 6 0x8d2ecb719ab499a2456f2acf317acaad2c68b4aee5bc3dd750b75ecc9)
(br 170
(br 97
(ke 4 5 0x14a3690e3dc519521526698d28c7b95917b3348d)
(ke 5 7 0xa9b36c195b0f3156c59de2d25b88b8ab5ec17e6689c97b2dd89))
(br 197
(br 175
(ke 3 3 0x30d692acc3156478b7)
(ke 5 9 0x2a42dcbe9692ae478beaf615612622c47986186a98b718516eb7b1a5dc325752fa55c2ed693ccef))
(ke 3 3 0x17b1562edaf))))
(br 102
(br 119
(br 97
(br 171
(ke 3 4 0x15f2a6be96f306bd95b)
(br 183
(ke 3 2 0xe0936c1a8e23cbd)
(ke 5 9 0x1762d254d8b0cfba6bb82dd9d57c6b45ea8eb48b4b06bd95b054aaa2f6c58b49532f575)))
(br 94
(ke 4 5 0x1ed4713e2dc9b14607b2dcbb)
(ke 5 8 0x27c0f6bd95e26cbf14627cf31761522bcaf2ae5ec5493e2eced0812c42ec26c6b5695ecb7)))
(br 91
(ke 3 3 0xbd2f62f654889)
(ke 5 7 0xa113e18650b123125f8618bf5eca90a950c186bd8c4aa60bf6255717b5bc382619895a49b)))
(br 175
(ke 4 6 0x11325e2fd7b2ae33e4fcc085faf6d3975)
(ke 5 7 0x16916930c5d5470a154c978898bf25e2aaba9575ec5dc2556927e25eb7b5a2f45489515eba8ba92f5ed43)))))))
(br 170
(br 118
(br 102
(br 64
(ke 5 6 0x1862bc2fcab2a6cc844ae2ba82ad991743b25482348f17ed6ac22c67d589)
(br 84
(ke 5 8 0x17b0b08bab623683d8b0aae665d90842dc891ad2c2c4861830cbf234ad97e23c5390e1165b8b795622435)
(br 184
(ke 3 4 0x224ab844ad2468b5)
(br 54
(br 68
(ke 2 1 0x6748d)
(br 90
(ke 3 4 0x2d2585ad31217e30ca1)
(ke 5 6 0xab30629d9d31216967464b5a2de382b48e08e0ac6c485ed896342d2629895d4a1)))
(ke 4 4 0x18632457cba91a55c63569624a1)))))
(br 100
(ke 5 6 0x5098d2dc5f9520a9645751132eabd85b8872d4234d5)
(br 99
(ke 3 3 0x27cd515218531559)
(br 106
(ke 5 8 0x2f63caf65f8ab37c5ecaf05798a2242fd7b30c322c297b2ec5b971)
(br 98
(ke 5 8 0x4cab22b224c6194214a285750a524c61861b12186ba94226430ca92fc44c9f)
(ke 4 5 0x9d8c35ec5dd3918944c2fd75))))))
(br 102
(br 106
(ke 4 6 0xde8b24d8359691649b234c913a2b22dc89)
(br 121
(br 104
(ke 5 7 0x1d4a92a4c49562144484096a1566249d0bf5845b95228c286b09562fa28c5d0b72148d)
(br 196
(ke 3 3 0x14751c5b95216a5d481)
(br 186
(ke 4 5 0x1ad5dca99762dc5189f0812a4ef)
(br 176
(ke 4 5 0x2e22349b1a66948109b1a66b4a9)
(ke 5 7 0x19b186b797116f1762dc8516f5dc324214d6942b48a12ec5b8b51522de558508ab214d3)))))
(br 100
(br 119
(ke 5 9 0x2664f86197510a1865d94230e4f9ad16e54c850b72042d2bd9571614cc8d26c584a9)
(ke 4 4 0xfe2bc5490e2ac6d2ea6194210e2aca7))
(br 97
(br 186
(ke 3 4 0x5fc5195318b2dc5f469)
(br 176
(ke 5 8 0x18a16e234a90a91a4234d10a31a6625573062dc6997e3442fa1ac8d23c81)
(ke 5 8 0x5095b4ccc55a55911234a2748116e46840afa0d15f4cd84d9025a42055715b4cd89)))
(ke 0 0 0x0)))))
(br 78
(br 106
(br 91
(ke 1 0 0x16f)
(br 144
(ke 4 6 0x16f2f6558af17b2ec156af97b6346fcbf)
(ke 5 7 0xbd96f645ad3122b2c68da0f758c3156f1935ed850af9ee2de57cbf1475ecd1)))
(br 97
(br 90
(ke 0 0 0x0)
(br 98
(ke 4 7 0x1636b46d234528389a208d34451868aaebe921)
(ke 5 7 0x1ad57c1ed7b3dc90823c8d28c5644eca51025f80e65ed216c4b08bd8f76257d)))
(ke 5 9 0x4b89095628c5f4bf3120973ad7d2b62c69d97e2ec0ef56d7d2fe5dca3234d1)))
(br 70
(br 106
(br 198
(ke 5 6 0x558b706d1570da5fb826b55914a1a65f8af1862dd21)
(ke 5 8 0x156bd9ad13b2fc6d15e2ac4c98a5ec488b74842d2648890a555d71))
(br 100
(ke 5 9 0xaf44cc6a765c4bb95f2fa5ecbf19d56429c674bd98d2844d9a60f70a30b72fd61634d1)
(br 97
(ke 5 8 0xb097b1eec48bb97b4e421c5fac2c68be8d10da6281e828c49272369be0815f4b5)
(ke 5 7 0x56cbf16116a17ec498f58460d3913b306c4b1a688be8d1314f3))))
(ke 5 7 0xbb0d531c2ac5b8b73cc6a94a6882ee799a2be8a9850aea07b3dcd10899d6be8d53247d)))))
(br 190
(br 172
(br 206
(br 111
(ke 5 8 0x508993b56f2ae23caf8c50509022d25bc9091a668a5081274c3)
(br 117
(ke 3 2 0x1697542f575)
(br 118
(ke 2 2 0x9250879)
(ke 5 9 0x1ec612844088d055cc3284cd0408619626987b2ae6648d08d2dc5e99a778cf846834d5b335690cd55cc9))))
(br 197
(ke 4 6 0xdf4ccab93a335c509934c32ee68d31ad76575)
(ke 5 8 0x1320c9264ba834c99704a10d2ac22c655d613449d05097aba8d3161334c5)))
(br 160
(ke 5 9 0x17e6196ab185c8bd5a430d570b517a568558ab88d3bc4e9721025698634cdf0ef1a6638ad9612c655cc9)
(br 180
(br 163
(br 104
(ke 4 4 0x2d4898cd2f45a8b11f465c8f)
(ke 5 8 0x7b3bc5c4ad88d3bcbd30c4845e96e156186bd8bd97a33aad9a63ac30c30ccd1832c4df))
(ke 4 5 0x624af89da7660cc319733aad8c48c362d57))
(ke 5 9 0x2ea1631a65d44bc6f98a0ef3153351cce89d8479866193b2f657c3cd8f31430c778619be4f98955d61))))
(br 118
(br 111
(ke 5 7 0xab959306618932be5f8ab0ab3342fc664cd0bf19a61827cc5564a1)
(br 106
(ke 5 8 0x15f2a6565850afb0a648892f60c351c2be63a86172b08a1ab2d6810a628ad32571)
(br 102
(br 176
(ke 4 6 0xc88a18da548549025a8ce84da8664969)
(ke 5 8 0x9b3244a85e999284448ccbaa664c5b7e2bea98cb9cd33ad69895a41923e88510222571))
(ke 5 8 0x933155f0c526c5482a662abe5b85a5972844bc2a64bc9b169254b550c26c54c61ad22857b))))
(br 102
(br 172
(br 98
(ke 3 2 0x1422c42c4c3)
(br 161
(ke 4 6 0x19234d5b09f2edd30c58df5a4ab0b72242ecf7)
(ke 5 7 0x17acd95f32e32eb49a567413e798ca9dd30cc32a62f4559a60a365cb71696958b)))
(br 91
(ke 5 8 0x324a3ac254c156af855a8e356a985595e15e6187f51ca9af662d69)
(br 180
(br 163
(ke 5 8 0xaf2e66995637dad0559a65e837c9b6ec2bc2c4c356c2fed68d69860d3354354c36757b)
(ke 3 3 0x2ae57cc90c90c962d53))
(ke 5 5 0xc89aa19b584c328e1f426d43584c92d4ab95f28e54d8f))))
(br 94
(br 106
(ke 5 8 0xad92e26cc7186159169224c72ac314bf0a09125b82aea08652e444823c895a4d3)
(br 100
(br 104
(ke 3 3 0xef1a62865b8c5)
(br 91
(ke 5 6 0x75ac228e2f6afad21d6ac95925e51ceb282b183f8d31462a553)
(ke 5 6 0x15950455abe0f6a3824d634bc152558a354c28454c871412ee54c931692acd3)))
(ke 5 8 0xc50c562cad92651c47a8e57d69169316ac8d78acb16a99a6618eb)))
(br 62
(ke 5 7 0x55ad26a84d992638ef16e1692ac52aee55c5a55f0c954ceb0c75a4ac9762dcbd9aa37d8d)
(br 100
(ke 4 6 0x57d5f57d432bdad34d475a4316a1aa62f6ab95b)
(br 111
(ke 4 4 0x61a8e282528ab15751c558935a4d5)
(ke 5 7 0x2b62dc558ba20455cad86916e2b6a39862be6ad5f24c54d8f56cbd8c315ea3834c4792a5b855d9d504d5))))))))))
(br 118
(br 166
(br 106
(br 174
(br 175
(ke 4 3 0xa997319f5ed9f17e2b58b)
(ke 5 7 0x17750444b162446bd9f26c1765ba262f2ba8bf5ec2b4b744c4c89519a5d589))
(br 194
(ke 4 4 0x26da738cb7aeab7b065baf63065bd5f)
(br 74
(br 224
(ke 5 6 0x31263461976a18c927c6957b0c72f644ad230614127426cc72256f)
(br 234
(ke 4 6 0x18d09162c67489695691435d460d89)
(ke 5 6 0x1a5334dcb1a654b4879122b48c597b5bda52dc5bcb486499a31a654b48cd69543)))
(ke 3 3 0xcd5a4c6989))))
(br 102
(br 186
(br 174
(ke 3 4 0x34a62da96d4c4979)
(br 84
(ke 3 4 0x1b52ac3c84a992d8979)
(ke 5 6 0x2f62865dc3858b5a4254c49a93caabb46b4877aa60a1255891531a75a57b6d5d5)))
(br 202
(br 84
(ke 4 5 0x2ae1a4a12c24a8b7853af655d55)
(br 80
(ke 5 6 0x4a96904ab827797b0ea94a4bcc19573bc95624bc95d2145e4a50b31564a87b5a57b11e4a95d30ce1)
(br 68
(ke 3 4 0xb49365a49b16ebd8f1)
(br 82
(ke 3 4 0x185552556f2ae408f1)
(ke 5 8 0xb783255d21427c5d9de186708b716927cc909f06710a23ce116e5585f8b79920c9675695ec95)))))
(br 210
(br 170
(ke 4 5 0x254c7b3ebbb0630d7b5a45dc0c35a57b7056f)
(br 74
(br 85
(ke 4 6 0xb48f218e7998f5a4479c20f25b8a9)
(ke 5 8 0x448a2112b4823d691e4548bd8ee5d98b5a4ef0bd9667085dabe1c25fcb49862a4a1))
(ke 3 3 0xb79596742f465)))
(br 218
(ke 4 5 0xa9aaea99615ec9f99f5ecc4855aa6b495d)
(ke 5 5 0x2f631e61b82bbaf6b78c7aae316c4b1e156a98624955ed69)))))
(br 100
(br 186
(br 174
(ke 3 4 0x1debcabe254c597b)
(br 189
(ke 4 5 0xad32aab95236a4a8bc96912a5e985)
(ke 5 9 0x50c7082149f2ed5766cad8b4b1612aa99de12a62cbc955385d50ef6145545e9851536a55f)))
(br 170
(ke 5 7 0xbd8d884eaf6b7875b1e61444d7b5bd8d17955c63569)
(br 202
(ke 5 6 0xbd8738e08b4af64ab065bcbda660852556917b55d130e084e9c250c950e121559)
(ke 5 6 0x67cac92a4a9c2b793316f2bec68c19c54bcc19775bd7b1590bf2555d))))
(br 95
(ke 4 4 0x30a77842a82224a52a4df)
(br 111
(ke 3 3 0xad14a459572a4c3)
(br 112
(br 99
(ke 5 9 0xa0952558bd5d42aaad961312aa9412ac3c96960c9505b985254704c294a2f559)
(ke 5 10 0xab16911e2f8b72542f64eaaa16f34ac1b0a5642fe655595742a457aea2eaab857ad24a8aa985194a1))
(ke 2 2 0xb7254c7)))))))
(br 170
(br 102
(br 174
(br 205
(br 112
(ke 3 5 0x34a44ac2704bc989)
(br 68
(ke 3 5 0xc35c44f8c33824d95f)
(ke 5 8 0x2be55c5c4304ba9de14223423557315d319d33a69481584608bfaf21e208d67c6198258d890955d57b)))
(br 218
(br 80
(ke 3 2 0x5ecbaaf6234c1)
(br 189
(ke 5 9 0x35a5844085b8bf2246743698a3041a97f1aa55d7118f11335abb9535848d)
(ke 4 5 0xcb91ac599727c1fc891533167785dcc7b3a5d4e1)))
(br 231
(br 189
(br 85
(ke 3 3 0x19f624ed98d)
(ke 5 7 0x4694ea38f657c35a3da7614ea985d9532ee57c5e4c4a8e618598951120f6468bf0bf29cb7))
(ke 5 7 0x31aab956628c69de2dc2744a98ee985d446b32156b08c58ab624e103f96e38489))
(br 36
(br 196
(ke 5 7 0x1ab3165588113a25433ead98b07b5ecab94213e5ecbb)
(br 186
(ke 2 2 0xf6d2999)
(ke 5 9 0x1a56757b33e1566757f2ae31e654b89996ec57cd297b33aec8b88b72be6a863d7b1aad68d28bd8896b561)))
(ke 3 3 0x29d7b3146a961)))))
(br 171
(br 97
(ke 5 6 0x4db06306ad860a7633660c3bd3b5c40df75d835ec66d5f)
(br 175
(ke 2 1 0xd55ec9f)
(ke 5 8 0xc485f97e609663cd3b2344ecd50b30b30df29d3b2f6276c78f61892fc2fd3b21c26c17ecfab662c9f)))
(br 183
(br 204
(ke 4 6 0xd89692346195b024986bdb3a17f30d75)
(br 193
(ke 5 7 0x17b136204354cab3abd975254584a90c6ac22c216ebdad25d5ad0ef2f634a31c67d7b67571)
(br 184
(ke 4 4 0xd69758358b35ee89af5ec22457cc37159d)
(br 214
(ke 5 7 0x1862f630d470c78f651cbeaf6cf87799f66cc5b8a2c26ecc599b17f5d5af)
(ke 5 6 0xa70a730cc89bb7a457c6bd7717730dc15ec66ce28355c57058f)))))
(br 153
(br 193
(ke 5 7 0x31c55ad233eba855ae262c5d86ccef17e6bc2fc6ad7567d7b)
(br 61
(ke 4 7 0x1532ea624ef0c367c5a457b1e584baaf62f667d5b)
(ke 5 9 0x54d875ed531b36246258b5a4be8bdac22d22d2d6afe3126bd7504f8d518654d7b19f56c2fc618ef62d71)))
(br 180
(br 62
(br 184
(ke 4 6 0x6ab3a2357b16e314304ef)
(ke 5 8 0x1aac79c12f65d4955dc63d9917717b355830a154c0fe31c5b8bd93e2ea778e1255ad))
(br 218
(br 74
(ke 5 7 0x17b5dcd6b326b47057b6245ecd6aea35ab08625c10796b4d504f98b6bd53)
(br 54
(ke 5 6 0x1831424db5a5aae2468a150c23450b12182284ef046942304c5)
(ke 4 7 0x1892d4a19aa9d8eaaf660cc5ae2468a1)))
(br 36
(br 244
(ke 4 4 0x5b88d354254c79422341ed8f3159d)
(ke 5 7 0xe08eaae26b5af54cbf9632b60956b57b1ec234608235892ea4088966434a31ae0b12654665750956b4a1))
(ke 3 3 0x11a62b06ceaf6b08d5))))
(br 175
(ke 4 4 0xa93058d35a6a8c19995d466d89)
(br 111
(ke 5 6 0x2cc46b064da2e18ea985ed773123d8468a913656cc3)
(br 189
(ke 4 6 0x2a66257f1892ee2fe53a765b8c309b60cbf)
(ke 5 8 0xcc8cca7616a634b31c629c2dcbb1fc26cc75fc16e30c9d94e312cc82d59f60cbf)))))))))
(br 95
(br 111
(br 157
(ke 5 6 0x55d5d57c5758d15761c55c6155f58c304284c55a42aec18e28fe29d7b)
(br 175
(ke 5 7 0x1ce24c730c59831ccab2aca939c9d182468c51aa4d8448bd9421125498609b24c5f4c31832aca5)
(br 139
(ke 3 3 0x2b64d97d5ec60ca9)
(br 187
(ke 4 4 0x9330c30d7b16960cef1832a4ab)
(ke 5 9 0xc1952136366beaf61526449c88962c5f44daf6c19bf16956c4e426d7b66cc3)))))
(br 106
(br 157
(ke 5 6 0x2ae5ec8933a55c55d5f574614ab96a0b769415e4aaf62d569)
(ke 5 8 0x5bcab0592d5831164d8c51631ab2dcababe32a34a46b06628b70cdabaaf845862ab6abb7e3062d57b))
(br 100
(br 98
(ke 2 2 0xda46977)
(br 175
(ke 4 6 0xc596318e5ec30c46ade1d6ab897)
(br 91
(ke 2 1 0x4e897)
(br 84
(ke 4 4 0x9d8ab1573bc1de2e92a4e936ab9830c32557b)
(ke 5 8 0x2844e8990591025a57b1d63685d9691d6c68d6aba4687792a09513a30d7b0eb2349b)))))
(ke 0 0 0x0))))
(br 137
(br 111
(br 96
(ke 5 7 0xe71662be4589f04fa2e4d93b0892d255c4f9261835ecc3)
(br 100
(ke 4 5 0x27c4e8eb2a49b15e0f654c4d8b89694eca7)
(br 106
(ke 3 2 0x11a5996f2bcc5)
(br 84
(ke 3 3 0xc32c65bc30d7b)
(ke 5 8 0x8d13246846922598af09927cc50aea764889d2ea499832de6298613e5784e9665084689f1862cca5)))))
(br 98
(ke 5 6 0x54c2a62d4e12ac2fea99772be5b88d23d7b13e15e27c9135423c4f8952d4c3)
(br 106
(br 113
(ke 4 5 0x9160caf5ecb704f95d234bb1ad15f614b5)
(ke 5 8 0x9f2ec648ab17b304614b515e3044e8af234274458b526c234c309b2f6c49662ba12ab48b52662ccb7))
(br 100
(br 87
(ke 4 8 0x16f14e26cba9ce27c9d87396e30d7b)
(br 175
(ke 3 4 0x2de758ba96a16ebd957)
(br 183
(ke 2 1 0xe7384c3)
(ke 5 8 0xb489f2ea50c2cc38c9b66cc19530b5176bb97f2ae4faf607193e0a939c9b1762cc5a4a75ed8f))))
(ke 5 7 0x15f2dc2bd7b574c396f2ae19d2857b09f2be23c2856f2d45ecab96f2a4c3)))))
(br 172
(br 74
(br 106
(ke 4 5 0x1632ed912bcbfad2186b795f)
(br 112
(ke 5 6 0x16f2d230d9d34a60cbf98e34a62a7230a3e2d68a98c366575)
(ke 5 9 0x57c5d5693bc4f95f2ec1de3d89f31c6749d324314c3)))
(br 67
(ke 5 8 0x1deb49632de5d43bc58d5f38c3064d8b735457c26cd530c274e1)
(br 60
(ke 5 8 0x6485098a2d26446d34a5d47098ace93916f1a55a4ba869591314d5)
(br 180
(ke 4 5 0xc10c13bcc9122304c50891226a8e1)
(ke 5 6 0x3aa4e4d2a729c98a27260b3207d0e1295995d415f35563634332b88a9aea60d33)))))
(br 74
(br 186
(br 187
(br 174
(ke 2 2 0x192b0989)
(ke 5 7 0x5a85a98a2a62d25a83d9c663838cd8b5a2f66b5693245ec5ecaf354b195b3165edcf1de62585))
(br 207
(br 106
(ke 3 4 0x9b27cf12f60b731c89)
(ke 5 8 0x57c77b1e60c2ec55abe09b39d7b3242f67398614e0f65b88908930ce119b306624c5))
(br 197
(ke 5 5 0x578ef54cc32a65a8a99aa628b4853aa62a6a099219235583)
(ke 5 8 0x12e6485b86a976cb9833364998e3121766a98a3a626cc357c57d6f))))
(br 106
(ke 5 7 0x65c644c796eb4b4a1636458918d2de55d5f0c698e13e5d8af5ec2be2f6b78af26c9d)
(br 100
(ke 4 5 0x2f6cc8cc98d264b496a274c6ac22f65bd9d)
(br 99
(ke 5 6 0xad89c8b7939274ab3856f15e1c24f8619364d89f15630d5f0e32dcb5)
(ke 4 7 0x2d2b79891c4b08af8af16e9c986708e3)))))
(ke 5 9 0x5396a31266d5f1de609c61127084d889354304306b499256c6aaee1775bcc185dabe5a563))))))
(br 186
(br 174
(br 171
(ke 5 5 0x15f3ad5354ce339d7b19b56c63ca998962c54c27cf115f5f4c5)
(br 117
(br 80
(ke 5 6 0x2b262b2e694c518670862b1210e3844a87098aaf97b)
(ke 4 5 0x6297a10a54d5f25454d7b3243141fc2892a2fcb9))
(br 99
(ke 4 6 0x1536aca9af23159b0c52e65d84aab60f154d7b)
(br 63
(ke 5 6 0x17958c51cc50c55cc1be66af654c15939c334f367d8b)
(ke 5 9 0x334694950d519a2ec579e25f4779c25086492ae7877b2e57cc497b1b415e649890a12fa2fc648f15ecc5)))))
(br 180
(br 194
(ke 4 5 0x32e3bc69d5f1c2ac8e11bec595f1635ed53)
(br 184
(br 218
(ke 5 6 0x1dec58cb98a316c48c397750c694c486fa86314eb1630ef54d7b)
(br 200
(ke 4 4 0x67d5b2a6629d6774ad33abd98b)
(br 197
(ke 4 4 0xad8df54c37d4307d3bdcd)
(ke 5 6 0x186cb862b3a31597157674675436ed4333a57c32aceb2e67d5b02ad475dd7b))))
(br 204
(br 98
(ke 5 6 0x2155f254eb2b2bb8bdaa6648c13ace151c385590e154c214df1b5334a1)
(br 197
(ke 5 6 0x695592a612a334ef31219abd82f47d0a9b6a4a9cd177674e1)
(br 189
(ke 5 6 0xc897933eda8df0c95e4ce8c88bbb3a0816b57933547)
(br 173
(ke 3 3 0x1c2738c367457d79)
(ke 5 8 0x2e6ac9572c654c8534abb8c3384a99892be758cb95f3243bccd1bea39536ac6ad79)))))
(br 234
(br 197
(ke 5 8 0x3ac618ef54c3855925e63cc48df54cac94e60c0e163cdab1260d57)
(br 98
(br 189
(ke 4 6 0xc951ccab6abb8c36445dd9d25458cbd)
(ke 5 7 0x4f8bd2ee6ac75a8e56458d5f6b45dcac9732be55d8f2c65dcb99b5254ad8af8e12f553))
(br 206
(ke 4 6 0x17328e55cad8a3af657c0955ecd5a8e57d77)
(br 218
(ke 5 6 0xbdaee12abdaee5e5531a15ec645894bc10a409beb1959)
(ke 5 7 0xca9af28612eb182a8e1143625cd2542cc40818e4ab9aa18bd2b42b579)))))
(br 214
(br 189
(ke 4 5 0x18aa9862a8ebc8b18a3b3eda815630d9f51d9d)
(br 117
(ke 5 5 0x2e6ac9e6c3a5ea197a3146fa8e32658cd5abe2e65e553)
(ke 5 7 0xc9a8e2a65cca1ab2143564bb0e12f258ccfb9a2c6daa862ee57d9d1632be15637d47315ab)))
(ke 5 7 0x50dcd68c6bd8b066b4a3858f1b554c2fa54db55ec324ac8bda5e2fcc5))))))
(br 172
(br 194
(ke 2 1 0xa997f)
(br 184
(ke 5 7 0x1e21e262b3a5f4629a53045e862cce95f214215433241e489)
(br 204
(ke 5 9 0x12e629924a88914a284bf92a1f4608315d7182428608e129469489674192778649c2695b5)
(br 214
(ke 5 8 0x1432fe4a86494e1c2224bd0bd2f4953acc90953c414ebf8f26282f5790eb266ce94232a54d8b)
(ke 4 5 0x183674bd75c32450b2aea850ce68f12f553)))))
(br 160
(br 169
(ke 3 4 0x9530d8b1aa1926f8c7)
(br 171
(ke 4 5 0x5c8c7baa5c4b966c2e58b)
(br 197
(ke 2 2 0x37c6a8e1)
(br 177
(br 92
(ke 4 7 0x66c5d92aea8f2ae2c89ad0df1976bdcd)
(ke 5 7 0xc686fb3631c644af9927355f31da31773325e836a648c750dad15f2fdab))
(ke 5 8 0x33a65d613225ccc286fb3aaf8c79d5031ce11beafb5aa1b3e0bb1d66ac38d8558577)))))
(br 169
(br 80
(ke 0 0 0x0)
(br 197
(ke 2 1 0x61895)
(br 98
(ke 4 7 0x19905b99257c979d631c6196a33561)
(ke 5 6 0x5e4b512a16a57cbd9362545e57b2be64ac21c629c31e5a8f14e543))))
(br 173
(ke 5 7 0x3322fc5487092a9c8b08cd17e5e9850bf1432d430d570b92f571)
(br 176
(br 194
(ke 0 0 0x0)
(br 171
(ke 4 6 0xb898f0c31e6668e7354668c530c57c875c59b)
(br 161
(ke 5 11 0x19a1523847b14e2f5ad13e5ecc90c92ee39d910cd84a972d685eabe3e2ca85eb1e5a8324eb2f666d71)
(ke 4 7 0xa91decd8648b53143146495f3adad19f63c30d71))))
(ke 4 6 0x28e37c5f866cc72554317a6655f))))))))
(br 172
(br 98
(br 156
(ke 2 1 0x5cda5)
(br 112
(ke 4 5 0xd2ae662c9d864b825dd69)
(br 106
(ke 4 5 0x7b15e255a7244ab8ab95315f0bb24455d9762c9f)
(br 79
(ke 4 7 0xaf8df674648cc982b489119755d8b)
(ke 5 6 0x4297e186af8a993b13b2a6398488a769cdf08d05591a609421ec694ab0ab8f26199b674cd)))))
(br 106
(ke 4 4 0x704c5aaece8af84ab165b8d399d18b245a5)
(ke 5 7 0x8d7059d0cd3823856915f6745a4853241d4778bfabe608429c2c2812a779923342e6ce98b38595)))
(br 137
(br 112
(ke 5 6 0xcd04889730c9517a54d3b284df1472a6758618e0b1246854ceb2acc5)
(br 98
(ke 5 8 0x17b2ae9d8bb95319b2a64f9573125396f1762bd7b30c758ab95f19754cdf)
(br 106
(br 175
(ke 4 4 0xbf16e2242ecc593e1c62ed7b)
(ke 5 8 0x2a62cc4d8bb1862fd3b09b186a9af61125fc5dc9f03fb16cb862c916244ec3f8bb5ecb7))
(ke 5 6 0x5e88512a095654cd0df1612d242989654cd0df6157b))))
(br 102
(br 106
(br 91
(ke 3 3 0xb317e3164a8c7)
(ke 5 8 0x8d2e42fc5985e42259d66c9b05992a478bf1666bcab91adaaf613e17966c4a9362ad5f))
(br 98
(br 70
(ke 5 9 0x664bb93b2a6b49573045ec2ee2e29db6ab4957332ce866d9d62434a69c9f97367d61)
(ke 5 8 0x795a4c48b903c97e428578c49560f633a249862f6ad9892ee62d6918954c30d5727ca1))
(ke 5 9 0x2761426959f2f65a45a411a324b4966b0866da551d7b33234a32adaad234ab0b3a2ae5a4789a562495)))
(br 98
(ke 5 7 0xeb1771aa9d97b234a737c558ca6a8bd98655c9c8ab95b27d9f)
(br 106
(ke 5 8 0x5b89d91e18523c69c61b4ea0b16af97967c57d57046b3e2dd7b)
(ke 5 5 0x3bc50b4ec299213b3257b1792be37c13e6b4c965485)))))))))
(br 166
(br 102
(br 106
(br 174
(br 91
(ke 4 5 0xbd966448792a64d84495a0ad34ce1)
(br 163
(ke 4 5 0xd35a48d0d33259d0c92d2bc95b)
(ke 5 8 0x2fc7b8e326c2ac6fb2a71af64d8bd91a6482cc9534c2f6559c20d315f26d8b08d38559)))
(br 91
(ke 3 3 0x18313634ce1)
(br 100
(ke 5 6 0x17e38c950952cd430bf0e325455abe15a69832a67d7b27ce32549b)
(br 82
(ke 4 5 0x1623287b91a71abe50c892542cc18ed29552ace1)
(br 163
(ke 5 6 0xb4962a197b1624486995a15e30c26d3375569384ab1362bc6757b5a4d32542d270830d7b2ccbd)
(br 172
(ke 5 7 0x5f8ab0ab50c12a2f48d22458abe4d8aa8612556913a2f455cb491a7082c4f309b30cd3)
(ke 4 4 0x5f9363cc2ace32ac5787996631ce1)))))))
(br 170
(br 171
(ke 3 3 0x9f3cd8963c60cc3)
(br 183
(br 214
(br 91
(ke 5 5 0xab34c4d89b254619c210278b5e30c5d8b4b0662cef)
(br 100
(ke 5 6 0x2844687792a1a6548d89e630cba92a708254e11790c35a5c11e26357b)
(ke 5 7 0x254ef2f637c2d2c79593848b82ac234a134c62cef14330662ca91bb63c5a5832b25598b384f3)))
(br 189
(ke 5 6 0x5b8bb9a2cfa8ecd97730677830cab37c376382cfaee2d2c185e5c166ce1)
(ke 5 7 0x34cb49e62d2708c5863ab6bbb1e1de38270b362be34cc3)))
(br 186
(br 214
(ke 5 7 0x2662eea99833627c454992192254e10c90ea61af60ef54d8b)
(ke 5 7 0x2842eec7953192cd96963cbb99b3857b0c316e63c70b12ea863cf316e0a5159254ab384d1))
(br 180
(br 197
(ke 5 4 0xc954c6bcb73bc8b8d7aa6bd8af5dc2dd531d56258f)
(br 169
(ke 4 5 0xab069956c798f13e7087796e30d7b)
(br 187
(ke 5 8 0x956ac698b7176c18c188d33e778df30c0856b4ef0ab37cc90408c930c5b82b9561ab2ad8f3857b)
(ke 5 7 0xbf86fb06d58778bf85bb3ea39170f1654d799f60c67cd6a8e61851c254b73245598963d7b))))
(ke 3 3 0x18717956cc32a656d7b)))))
(br 186
(br 112
(ke 5 7 0xab25450b5235a6482a632992bc97761cbf8d8b1662463cd68559a22f5795a4624564b4b166a57d)
(br 100
(br 84
(ke 4 6 0x55c9890e0d426cad08329438c655e46d495)
(br 119
(ke 5 6 0x154a12be574bb27c5cc6558b2b64a8cd8c196f62c15abcab64d854d8b16933616ea99955e57b)
(ke 5 5 0x6984d9be71b3e56aba37da912aaf84288112a2f543)))
(br 94
(ke 4 5 0x1e2519425a4ef30c5ec619531473bcd3)
(br 91
(ke 4 3 0x17e4a9a63bc5a4815ecd12b4f1)
(br 121
(ke 5 8 0x47ade2fcd30c79a6a18588be97e694b482a9897548115214a4a95d284ef)
(br 139
(ke 4 6 0x6995d26c548c59a62b6bd9be1525a4e3)
(ke 5 8 0x2b25ecd314a1472ba328ad840b16699be2a4655eca91a25745e4ada8e2e64a8c5ab20d15bcbd953294ef)))))))
(br 82
(br 218
(ke 4 4 0x2f66197955d531335645cd3f)
(br 171
(ke 4 5 0x5f47895330c708c5877ab6384f3)
(br 159
(ke 3 4 0x2e632a79b1ab795f)
(br 183
(br 112
(ke 5 5 0x336234508bb99231e5649570463b8263c97b822dd7b675a5)
(ke 5 7 0x3cda50a16546548d3cc31cc308d0c96557b3bc60c3257b0a945cdf))
(ke 3 3 0xa98a934a2ee65559)))))
(br 74
(br 202
(br 121
(br 100
(ke 4 6 0x1362cc5a58b2b67083da860b71fcd3)
(ke 5 8 0x16e08d62d692245a49f3bc2ac5b85b91a23cd315b13e13e408559a6508468a1063d9d316b48a32ace1))
(br 112
(br 100
(ke 5 7 0x4f9530f61776746755d18f5a57b15d31c61ade4fc21433ad231e5195618628d5b)
(ke 5 7 0x6551cc7855ab228ead9420c35bcd318f28e156ac91a18b142da8366bda5e156a3b3a0a15ec5596163d69))
(br 97
(ke 5 8 0x1591ec5190250850ad29997b2d22d2478a387b16960ca323423cd31332f65a4c916915332557)
(ke 5 8 0x2f635a4db3a2c256d433824f8599530bb2dcef1533dcc9))))
(br 121
(ke 5 7 0x1021a6558a38f72345a4699121772049f0891a65b8c198e28c5bcb4a66558b7b1656ce1)
(br 91
(ke 3 5 0x3d87b2357b316778d3)
(br 97
(ke 5 5 0x2ba5bcbd8acad219d5a54711e5a4810c19025184795b51ce1)
(ke 5 9 0x9b5a52f1770c7564e35a4d307b31c4288f63c519561362d233abd88f2ac5195b51ce1)))))
(br 112
(ke 5 8 0x508652ac284af34a19d284ae8d15a42a61645a4a12ba559921925b8d69791a2574ad)
(br 189
(ke 4 7 0x34c56b5a45cae856aa6648648df2ac574b7)
(ke 5 9 0x50cb48ab9a6328ad0b2574c91473bc574b71590ef55cae8779a5069b5aa18d15a4f3))))))))
(br 113
(br 93
(br 172
(ke 4 6 0x4aa867389f15d2d2af8a195f2dc5748d)
(br 82
(ke 2 1 0xaa95f)
(br 91
(ke 5 5 0x1692262351311357d7b2ba3e8fa5557b1692b5750b4af255583)
(ke 4 5 0x2864fc3f8855ec955a43fabe13621c8d))))
(br 89
(ke 3 4 0x2bcba92a2d258959)
(ke 5 6 0x1430af2c44b8b48af34c9f136156a18559a61be27d7b324122bdb062c4af1130699835ec952acb7)))
(br 112
(br 91
(ke 5 6 0x274912457b18e4d857b1634cb79332ba4e84a9a60f213a24c9531cab)
(br 89
(ke 5 9 0xc7ade62c5a547063b36ac9475bcb99752ba5a4ac9562497b)
(br 212
(ke 4 5 0x2445754108d344af92f31c51cc308d2f49b)
(br 223
(ke 5 6 0x17a13a25c9d28e4cc9d564ab30c2b218b5a4bd26cd315503cb362949b09b56cc7)
(ke 5 6 0x3165e41ec5595ac1ab2699790d362c57ca398631c9b)))))
(br 123
(br 77
(br 189
(ke 2 2 0x2fc52947)
(br 161
(ke 3 4 0x28ed5ad24fc51d6f)
(ke 5 8 0x63c3cca39830122d0ade7998f62d8901bd8b234d595931e57449b16b48aeafe31655455d7f66d5f)))
(br 105
(ke 4 5 0xab11e2fcbd85895f24cad12a2ad8b)
(br 189
(ke 3 5 0x3d93e618bb17e2add5)
(ke 5 7 0x488d66195a31c324469760d630c60d5508b1860e2234935bcae87f2d255b165f85a49f8ad2ed43))))
(br 121
(ke 5 7 0x11e568575bd26c564892cc638ac9761a258a8614326c9f)
(br 120
(br 91
(br 189
(ke 4 7 0x18326c5e85daba4d8ae95a2cd130912fc23cb1)
(br 197
(ke 5 8 0x7969c1c4bb13e2b4598bf112575130d15a4b785eaea2de978b10912fc8b)
(ke 4 9 0x50c688ad0912f4ae936344598bf116d5889)))
(br 69
(ke 4 6 0x18629424c8913e6184989f2fd5f28617e564d3)
(br 223
(ke 4 8 0x5d85db4eaf856cc5b424dabe18b57cbf27ca18d3)
(br 77
(ke 5 6 0x316488ad162adb16d38892be09162457c7527c17e378c95edd5)
(ke 4 8 0x56c5d8d32d231c698af1ac97986568bf1762cd7b)))))
(br 111
(br 95
(ke 3 2 0x116af94a60d7b)
(ke 5 10 0x1431a634e4d8a3af650cbd89315e2b5a10d132452a2617b2c426cc95d450c224d330656d59))
(br 105
(ke 5 7 0x2f6498b72f6af862c7f26c17a4d8952bc564bd88996e4784798b0b75ecb3)
(br 93
(ke 5 7 0x13e2b4b48d0849b4e4dabe15e5bc5bc9b15aa197b0b112a5742d2bd95d2b4b7)
(br 87
(br 91
(ke 4 5 0x1262ac2443d9835ec60c3c8b15a5470915bc9b)
(ke 5 9 0x468a3ad2bd83257b2f66ad8f286b498b2b64d8ae9436a462c8b))
(br 189
(ke 4 4 0x4daaaa38bf07b15d26cb709b07b2dcc9)
(ke 5 6 0x156574c596e4d89f8b715f5749f2ae17a2cc0fe4a855a663166955d2dc89))))))))))))
(br 170
(br 102
(br 112
(br 85
(br 180
(br 174
(ke 4 4 0x32a714e2af6b082558f35431589)
(br 104
(ke 3 3 0xc48b51022c262495)
(br 204
(ke 3 2 0x194a12145d495)
(ke 5 8 0x38c8502890a508ac96e349aad6aee51c798bd93363d9d18f6240f2d6aea1aa31e34dad21495))))
(br 153
(ke 4 4 0x2f6ba96f60d7f2f618eb7b1e13e5d553)
(br 174
(ke 5 7 0xc58c7234bf8d6af27057b18f28c336ba8bf94631d990c71465ed89)
(ke 5 7 0x3db1e638ccb0618ecd8e08d5081214b51ad16ac58674a50bb94ae097d17763d7b))))
(br 157
(br 180
(ke 5 9 0x6744a84ab32624234d10b71421024a9596b40b327ce31de2047b11a5dcc48d52bc5bb1e35a6255d)
(br 171
(ke 5 7 0x1fc718518a90a52ccdf0c49be1bca70c93325a97d38cae8c795d2cc9f056d895f4c3)
(ke 5 6 0x14a29c5bb620a3584235895746645296a6257d674c4aba1be518b715d30d7b)))
(br 173
(br 87
(ke 5 7 0x5f55d2de8b99b2ee574c30ccb3630d470d516951d8f)
(br 79
(ke 4 4 0x31ccc957664c30ab986ae8a9)
(br 174
(ke 3 2 0x325755f4c3)
(br 81
(ke 3 4 0x1865d4c33bc6f98f)
(ke 5 8 0x95284c30ba986548495f4b52ae274c31521866391e16a204204c312a0f65498f19954c9b)))))
(br 77
(br 205
(br 70
(ke 4 3 0x18921481079254a38895855d)
(ke 5 8 0x3122be4fac25d4b19e651c6a84a8c9175284c31631632b2baaa60853255d))
(br 189
(ke 5 9 0x575472be37c7b17d27c5d46faa61462d58918934c2d4d545c5d4548ae8811246a98610a2d4b7)
(br 197
(ke 5 7 0x573cc8d16e16e6a8ab96927c3542359930d333065d4af9530c358dad079b1e186af9531696255d)
(ke 5 7 0x1175bd1716eb195f1631635d5530b53545a49995d2a6468ba9691935749f))))
(br 189
(br 61
(ke 5 8 0x1426f8c731e34d1718f54c1925f5772be5d4c30408c314e5a8ef09534cb7)
(br 139
(ke 4 6 0x30623c46a8e324c30c738c30cd3)
(ke 5 7 0x25a8e60c491925f4125471aa2ee102beaea6181aa4f9863325186194e34d53)))
(ke 0 0 0x0))))))
(br 121
(br 119
(br 200
(br 186
(ke 3 3 0xa55c4c7953)
(ke 5 7 0xa515246852942ce8548c90bb2765f48d58455cb4b1254c795c48d13e66c33ab4aee28e0f25b8c96b485))
(br 79
(br 70
(ke 4 4 0xc396ec399f63c63d5715730656d7d)
(ke 5 6 0x2b21745dca50a555c17452afa14aadb3e2b66658730609b63c2057d55cbf))
(br 222
(br 66
(ke 4 5 0x2349d08d28c5084d99226655ca5)
(br 176
(ke 3 2 0x2a57727466c9b)
(ke 5 8 0x1520d21865287517d2de5dcb491a6082de5291a518b717626c28d9b2a66083d9535d45d)))
(ke 5 7 0x61cc187b2ec5b8a50bf16e2ee5d91a2e85b8468c328c5d8ab916c58234cd8ba2de5a57713b585e9))))
(br 104
(br 95
(ke 4 6 0xc30c32a45b85b8ab624625572d29d8bb1892ac8d)
(br 183
(ke 5 6 0x1ab3360febb9562dc11e699860bb5841bcc10bb2148d)
(ke 5 6 0x3065b85985591a468b51565b8febf8cf8a9b1611a30d5b0b758c8f)))
(br 196
(ke 4 5 0x142cf91e5fc2949f17d102294bf)
(br 161
(ke 5 8 0x31e32a654599aab09a6c88d6b3246b1e35a3166aae20a134d775bc63c9f)
(ke 5 6 0x5b8a115658c9b2b63f96954cad96323c234234bb15908d63d5b2fcd3)))))
(br 100
(br 119
(br 91
(br 77
(ke 5 10 0x2ed9d2343c88102c91ab097517b27435a4857b1ad4cc8508d1d4304ba96132221495)
(ke 4 7 0xc32eebd89f1062c2214ba92abd8f662c5a53b))
(br 97
(br 186
(ke 4 5 0x4cd5b33662ca98409690a554d7b)
(ke 5 7 0x17d09b2744a8358d63b9764a89d90e2cc0ca4689526cc106b04693e4d8b309b2fd61))
(br 157
(ke 5 6 0x5f8ceb3e2f6b083097e3364193e2cd5708d2a65dd69)
(ke 5 8 0x2ccad8bdb3a584ba8f654c9b51c33655d5f15f13ac18bd95f3063d9770c154c9f))))
(br 113
(br 85
(ke 5 8 0x5a43f89995207f63ccf93e37c9b0a95dd7b04d9be6995f)
(br 157
(ke 5 8 0x2f61fc1aab49775a4b88b4af2a1846aba4f8574bb13eaf81747f16127ca9)
(br 79
(br 175
(ke 1 0 0x15d)
(ke 5 8 0x11317f16acfa8e31e2955326c54d7719f17b51cc395350c2a6ba9611872a6a195213654c548cfaf65dd97))
(ke 5 8 0x468df0d52f6bfaa667cbb8fe0a737c7b07f18eaf887))))
(br 120
(ke 5 7 0x69af6254ae88b9a61a6a993612a29c2144a9365b831c294c326d5f)
(br 111
(br 80
(ke 5 11 0xad93b15f336ad8a527ca993615c34cab0811826187b09f1561ed75)
(br 77
(br 79
(ke 4 4 0xa90fa2b6468ad90a2421fca5)
(br 189
(ke 5 6 0xafb364e9aa54c354ab45c5d445cafade2bead98607b234408519862a547)
(ke 4 4 0xab2ad5311723451c7b04e8a9644c3)))
(ke 4 4 0x27646986a3a8e548f627c2a4ab)))
(ke 1 0 0x15f)))))
(br 97
(br 119
(br 186
(ke 4 5 0x17e4a8a12be5dd7b2e254ca5)
(br 176
(ke 4 6 0xbd93b16626c4584d9a609b234bf)
(br 36
(ke 5 11 0x1420a3624810815f455c5d8791ec4d98b1762e2ad862aface8608816c4254508812b6c491a0c123475)
(br 96
(br 189
(ke 5 6 0x4e86b234478b70cb99d2346749551c0a56c4c49992357d)
(ke 5 5 0x2949094a0d2378512841cca51767b839ab63362b69995727c8d))
(ke 4 4 0x50af656d470a92dc5eca5)))))
(br 120
(ke 5 7 0x14a2246a9122745a80f6bd9a25296e31426c51ca10a1204d3)
(br 111
(br 80
(ke 4 8 0x1995f456d4717b2fac48a506f14a6091a20420575)
(br 98
(ke 3 4 0x5796113a2948d)
(ke 5 8 0x13abd8ab28c6089d27c698812245484e95611a354a526c2742348111207926c408a9294bf)))
(ke 4 5 0x14a4d8a52be51c9b22451c95))))
(br 85
(br 106
(br 96
(ke 5 6 0x37c699be1bebdae21be34d210e35742fc5ecaf93634cf7)
(ke 5 7 0x2f67197b2d2719362dc38d5d0ac9c66982b246ae2574df))
(ke 0 0 0x0))
(br 106
(br 113
(ke 5 6 0x8d14a598b50aeabe5d82b25d8a38ae8f25991a4f8ad97b09f4ecaf)
(br 123
(ke 4 4 0x15914aafa765fabe5648d27c34d47)
(br 95
(ke 4 7 0xc196e5743792a52af60f25b95f26c698df)
(ke 5 6 0x16e16e4493616e2be3c93e16e26cd30a391a4ec234af166a3936294df))))
(ke 2 2 0x2a629cd3)))))))
(br 174
(br 123
(br 163
(ke 3 3 0xaf0ab4ecc118634d7b)
(ke 5 7 0x55d3b0bcabec59530af8ab2fc57d7b1563053b26c57b1e09d57c4684e88d5ecc9))
(br 112
(ke 4 5 0x6249d16e34c6386389d2ad13)
(br 186
(ke 5 7 0xcbb7a2be4f87184a99212aa3af613e3044a9cebd81f4c138cb709b0a9ae2698b72243c589)
(br 144
(br 113
(ke 4 5 0x19713ea39924f8b71472bc2ac4d95e5b89f63d7b)
(ke 5 9 0x32660b1e5796e2ed7b32e57c698f30bd95e2cc26cc90c918a4f84f95f24cdf))
(br 137
(br 189
(ke 4 5 0x9d2dcbb3c46f83044686f63c912dce3)
(ke 5 8 0x5fc8913e2ee4985fcb751da50b89e262867cc5ae22febcabe1220f151cc78b727d89))
(ke 5 7 0xc48c4b3e55c3255b2c61e2c7b1213eaf8b487f09f244b70b496e44a7619d32413b3c4912dd7b))))))
(br 78
(br 214
(br 144
(ke 5 7 0x28eb79ce17e5fab2b19eeaf8c996626c5f9cebd85f85f9ee458cf96e1362ccf3)
(br 183
(ke 5 7 0x5f8e5ab22eccdab2cf8628c9936648ac97b30c39cb70cd9361ee5597b16e60d47)
(ke 5 8 0x30abf96eb18916c4cfaf20bf2ed7716360c5d8c917e60d63073ac65bb1a306c3860cbf1834cd7b)))
(br 206
(ke 5 7 0xb718a3856f2ae16e28ebd8bd9ee9085ed5f2ee2fe908e295717b16ec19595bdc11330b75bd85)
(br 91
(ke 3 2 0xc292167ce7)
(ke 5 9 0xbf17e6f85f9eedc8acade326c789daae1ee1ce9087b93b345430dcb0618330c7ba76bd87b83dd5763d89))))
(br 70
(br 198
(br 144
(ke 5 7 0x67d770bb57cc18b497734c3dcc318f0f730d7b0bb89738cb7)
(br 104
(ke 3 3 0xf716e5ed572f62dcbf)
(br 74
(ke 5 6 0x15eababe718c89e62fe58cb79ee1ce176718af1eed685d87198230d7b)
(ke 4 6 0x17b4ecc90bd97ec7864b5a5646d))))
(br 144
(ke 5 6 0x2ee51cc1ae25dcc3a8651cbbad234ac39a65d8b30ab2bc63ca3b2630d7b05789738cb7)
(br 184
(ke 5 7 0xd88c1a666bdbb2b662c62cad9a6b4871837a262fd7b0c79821bd2fca51132cd57)
(ke 5 5 0x6d7046c5ad5bc0dad6b16adb826b58f5a434c645a55a4e31b53b12a7bb826b57b))))
(br 91
(ke 3 4 0xd12447189748425c95)
(ke 5 6 0x39d8f2a612a9d9c15dd13356c786f98f54c5dc37d53565430c10f72ac26c689762d55f))))))
(br 112
(br 160
(ke 5 7 0x30c639562bd75061a26568a389db1e59889889b164ecb70c71472f4f7)
(br 180
(br 102
(ke 5 8 0x26c28e4696633a4a8b30faa383cab2558ad0184952acb7)
(ke 5 7 0x6293b0c309b2f42bcad3dc1266195e489562dc37cb30c31662dcd35658b0b318e1a65b8c50d32b513))
(br 70
(ke 5 8 0xce84fa2651d9d2b217ad286198acf9570cea8ebd8b3)
(ke 5 8 0xb316e28e3dc9d0bd9566684a99a5ec63956095244638a3af65b82dd591592acc517b2cc79))))
(br 123
(br 105
(ke 5 7 0xb988f2f65e43cc30cabb024989757d8b0af85ec8f63d8b54c1862ad7b09b23d47)
(br 175
(br 188
(ke 5 8 0x2ec619e25685fcf126c5c81c4ad17f26cbf0791c55a4ab0ab0ad25c2149f0ab274c9)
(br 62
(ke 5 6 0x2764f956c0a76ce8608bd26c2f64f8932ec1365589362c2acc7)
(br 53
(ke 5 6 0x44ccfaf619263c5ec51d8164d3b26c4f85f95624c4a84989b11a0c94ec972b58b)
(ke 5 6 0x2fc9f22c24c9b1561262ac2348b06f26cc30b4936234bb))))
(ke 5 5 0x13e64a7633aa38c797b55cbf63d3b0bdb3a0bd5ed7951c9b)))
(br 113
(br 188
(br 172
(ke 2 2 0x304489a5)
(ke 5 8 0xaf15b26c26d1311327caf13667cc79135ec07926d4733417254c792aeba82eaaf835a3593667d7b334c9))
(br 91
(ke 4 5 0x2a6ba9732ecacabe9d89daf6ce8b3)
(br 89
(ke 4 5 0x4ecbfa8e13e90af61a6ba959)
(br 206
(ke 5 6 0x5dabe2be9d8cd27c5d8a3956bd86995e13e2766684f8ab564ba83249b09b2ac51c8d5ec7d)
(ke 3 4 0xc9352604cd17b5d55f)))))
(br 121
(br 105
(ke 4 6 0x3162eb3e31e6695923c56c5658b5bc174bf)
(ke 5 5 0xde8bf27c9318f69c69d471929d9570c75d42ccd28bf564c5))
(br 115
(br 105
(ke 5 7 0x674bcaa6de95b1572ea4858b34e0c94845e4234b351c324a3aeabd81762cc8962d59)
(br 91
(br 93
(ke 1 0 0x159)
(br 189
(ke 4 7 0x57b2e09b5e4af166a3a4215eba8bf)
(ke 5 7 0x244e58932a645b161221221fc892ac67ccb8cbab21631fcbf4ec56489973276484af)))
(br 175
(ke 5 7 0x24d8b13b192cf95926da703f9562fc4d93e19224c4f975062c9b69d592ec156a385f9922ed7b)
(ke 5 8 0x1a515e44c5d8909662fc44d9d17a2cd4728e578bb0932e58917b192ba8cdaae56cbdb1e3244997e5649b))))
(br 111
(br 163
(br 98
(ke 4 5 0x66cc4b3e6055b1935ed21)
(ke 5 8 0xd3030cb956c62456b1227d5b26c598558c90b3352468ad5ed2109b11a1662bc568ab34ccd))
(br 189
(ke 4 6 0x5a43349b2b6a98bf3242fd3b)
(br 100
(ke 4 5 0x5dc5649b65d532762762b21722147f26ccd27d5f)
(ke 5 7 0x3a6af97e9d95b0ab54c57c89a82c595b2ee1265d455aa6d0869827c8d57d59))))
(br 95
(br 189
(ke 2 1 0x13b1fcb7)
(br 91
(ke 4 5 0xfe57c7f0ad5a53b04aad24d8618931774ec91)
(ke 5 7 0x18918a8b8d384397617f22cc562c9f1a726d5f0ad0fe38a57c9b09f2ae09f2b5693153b)))
(br 105
(ke 5 7 0xc930d471264d95b2f65e8ac97611e5b85ed472bc51cb3)
(br 189
(ke 5 6 0xcd18aa98234c930db515a2cd3b2b4bb0fe898952dc2f230d5316e51d75)
(br 175
(ke 5 7 0x9f1592ec13b27cad1a72eca999b3164f9361221acab9a7314c3)
(ke 5 7 0x61831c9328e31c9f44c30c30c9f564c50ac8cd5a42bc5648f13e488a98bb31cb7)))))))))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube1_ : ClosedState 279 (0x10010001b00000000000000000000000000000000, 0x86e002400000000000000000000000000000000) :=
(br 122
(br 105
(br 161
(br 109
(br 100
(ke 4 5 0x13625449102ba97a29a5096d)
(br 94
(br 186
(br 68
(ke 3 2 0x31ea396d5a4ab)
(br 92
(ke 4 4 0x18e408952844a98b1fc2846d)
(ke 5 7 0x31c951532ac63c6f51f2beb48ba3dc9c9422de54c2beb4953284204c98dc8a157c611932549b)))
(br 183
(ke 4 5 0x2caa689b6f4d28d2a7a14d26d6d)
(ke 5 8 0x47c62d5f27ab48cf95f61cc5ad215f31e4d922b68cf9695942e6b2a7218b59557)))
(ke 5 10 0xb68b29752d25bc0da30b26af94730e63cb78ab5b4b9)))
(br 121
(ke 5 6 0x16f2ca312b69653245c8b52daba8c48b29951692aec496a62d3d)
(br 100
(ke 5 8 0x5b43d8b59670b52f456abeba9260b55d55316f04a8bd5a4bb0bb62cb704a8af9655a45b4b55d4ab)
(ke 5 8 0x29a5eb3e136b69ee2dab38bbacab48b38b3a9ab785eaae1726641a15b4892f575))))
(br 143
(br 109
(br 100
(ke 4 5 0x5095714d254254a70379572f49b0950a12f569)
(br 106
(ke 4 7 0x99136b785b92aa684d84d8915156d0bd5d42e557)
(br 94
(br 186
(ke 4 5 0x316a398b284558a395326c5b489)
(ke 5 6 0x16d2ae316272a6942af94d16555ca9ade15629a50ad25b55b2dec1a9ab796957cab8b494d54c9b))
(ke 3 3 0xda5946d2056d))))
(br 100
(ke 4 4 0xa68ab57cf715b59c56d57)
(br 106
(ke 5 7 0x2dc62d8f126ada8a2ce255530bd0a6aa64aaea51c51d57)
(br 94
(ke 4 5 0x56c7b96912a5cd5f2a662d7526cad88b28e33d57)
(br 90
(ke 4 5 0xbf0ad17eb682fc4e48d5b4359022ea4a8bf2b4c3)
(ke 5 8 0x11a2b456cbf0951e4ba90255c811452548d0811b4c31562dcb9))))))
(br 163
(br 94
(br 186
(ke 5 9 0xb1ace9e9732c259cb68cb97322569057ad22621b6b3ac65ad9f16b55c2044f4a12622d6b386456d224b5)
(br 158
(ke 5 5 0x59d6f2da55c4c9b10b5695635f42d67b8b096a22569)
(ke 5 10 0xd5baacfac669419eb196a1b6b48b3ade226b18db2d6478b333a15e2cc568b559c36cb3ade4e56d)))
(br 86
(ke 5 8 0x36267cb7afa409691b12ae272b68b6ad22e6186be971515131ad25459d75)
(br 182
(br 106
(ke 4 6 0x5cb1e644b196f2d25d46d)
(ke 5 8 0x2bcb78439720af59cb3ace9e9025a99e2ce554498af204b530c59cdb0b38da58c5d56f3242e571))
(br 158
(ke 5 7 0xb497d2de59d6917d584c48beaae54ccd9362acb5ade5a975)
(ke 5 7 0xb99675a54515b0f2b39ad1b15c4b51422e21fc56d571612d4c95f48d)))))
(ke 5 8 0x5689536d3d0c35f4b915f2d41672b4c33546485095f15f1426d88f08f63cbd))))
(br 161
(br 109
(br 100
(ke 5 7 0xc714616f6554d17517628d752f4f713e172ba96f2f45185d44a97ab4aca2c65a56d)
(br 75
(br 94
(br 186
(ke 5 8 0x2be19731d3d1d611eab8508890a168cb89ad74cb28cb96d2255f5a44bca3)
(ke 5 8 0x6254d316afad215f5a5650afad21ee5a5875b45b451a7217159557))
(ke 5 7 0x176a68b72da0955d412ab48bb3ac62cb75d53d2da274b1))
(br 80
(br 186
(br 92
(ke 3 5 0x18e5e8550854f4b98a3)
(ke 5 9 0x10a18e2ed3d0aa23d6937263999184136c48da3ac57c638f71fc5a47591633e31ea995728cbd))
(ke 4 6 0xb483dcbd62458d8937a312c396f2f54d))
(br 180
(ke 5 7 0xb10d5254458c72242249514d11248867da5594bd09527a2f41b56d0bd594b9)
(ke 5 6 0x588c70891a5594bd2722da61c37ab685ea7ab79725b571224b918e28cb798e1fc5d8a32f575)))))
(br 106
(br 186
(ke 5 8 0x15718e3b4612d218e788b91532acbd0b91124a83b4c499d2541b95b4892f5d516903092e448449d32b599)
(br 166
(ke 4 5 0x31e589c112ab484a8bd09517aeaac617a2ad6f)
(br 170
(ke 2 1 0xf755d99)
(br 202
(ke 1 0 0x165)
(br 206
(ke 4 5 0xc79995dcbd5942f5675a42f557)
(ke 5 8 0x684b797a58c382c4ad25946f4b6ae211acc80c72c4bd2deb687b96d5a5a5))))))
(br 111
(ke 1 0 0xb1)
(br 107
(br 94
(ke 5 7 0x4a8b50b53dcb385a8c5a7a62d9b142ba9362ec59d5b5a517)
(ke 5 7 0x2ed6926613d2c4b696a16aba84b858975624ab98b18b5bd3d2d4f31572da5d430eea975534c9))
(br 166
(ke 4 5 0x2dac3897ade654b484f9ad0a12f575)
(br 182
(ke 3 3 0x2de4ccba969)
(ke 5 8 0xd6a5e0fa14640827cb30fa5b98b26ced0c593e50aea1771425e88d0b3146abb3a2c65d555)))))))
(br 119
(br 111
(ke 5 6 0xa297e9d94759c4ec55ca2986142a397208b55ca285148151cb1)
(br 99
(ke 4 5 0x61abe5acb99674bc514cf)
(br 103
(ke 5 9 0x5b545244594bd2fa17a9ead217a4885f4b115aa282f4f12aa4f4beaae9d85ac4595b3c54702c54559ca3)
(br 97
(ke 3 2 0x11a32c4cca3)
(br 94
(ke 4 4 0x2045589717e4bceb1752bcc9)
(br 95
(ke 4 6 0x2b4ed0af1614bc9d90a27e4ec6d3acc9)
(ke 5 8 0x1e64b9722b42ce578a38be96d2054d07d142ad9752c40b33169f9755b52f3acc9)))))))
(br 175
(br 182
(br 94
(br 186
(ke 4 5 0x1ae2ed691d68f94735c8f96a372ce967)
(br 156
(ke 4 6 0x4bc6b88926c2449d1561565c9b625e51ccf)
(br 183
(ke 3 3 0x2d4c29ad0b10b7585a5)
(br 180
(ke 4 8 0xe0922a3b1230adc9a135a091624b534a2ce62d9d)
(ke 5 7 0x91354b0b4a3161b6b38d71aa6b98b1476256367c0d72445aa7ec982fc6d8d74fd87)))))
(br 194
(br 180
(ke 5 7 0x769a76e4d5244354e286a8cf2b4b113f2e41b44286fdc57a4569c13241927685b8c935cb5)
(ke 5 8 0x2c42b59f534d4b3e6446a5933544fc23cb913f382cfbaa61c585a50b519335c2c51f1b959d75))
(br 184
(ke 5 6 0x754324eb0c92d418e6a8e0b12b185c8b1176c892e5c9a5354714355932b545)
(br 64
(br 100
(ke 2 2 0x27eea975)
(br 90
(ke 4 5 0xfe2aced16eb38ba5b8b12ea6b8558c78f6594cf)
(ke 5 8 0x2dcab36c59cdf0df25c24419e469be1b6759620bf37cad0569622ce5c98e1da38a35cce9892c49d)))
(ke 5 7 0x25cd5354679561672fc9d0ba972648c317e644d50c733cad0c92d46d)))))
(br 158
(br 94
(br 107
(ke 3 5 0x1692d25a9892ea25d47)
(ke 5 7 0x58c584a3ad25d416a769963ac6956f58461d6507bb12276c5ad229ab194716e59c97050ac63f8bb5d4db))
(br 92
(ke 4 5 0x2ea1424a86d5a450b5a35ac5967)
(br 90
(ke 5 5 0x59cc590223458a2e2dcd735ab48b4b32332ba8c798b594cf)
(ke 4 5 0x58d652de1b618e4aad22d2c48d996316366575))))
(br 166
(br 94
(ke 4 7 0x163624ad9671c15a4755610cfbaac2975)
(br 194
(ke 5 8 0x1bf1aa55842992d48b7142b781e44a9aa23e588c95d45cd3f)
(ke 5 6 0x33e6ad697042c6c486d92ab3ad2ea942b090a2b45a4b1312d6975)))
(br 206
(br 170
(ke 4 5 0x17e55c5baae664b891a11a64975)
(br 162
(ke 5 8 0xb16b4568b3b0a2cec59752b46155b2e66a862d690d75cc316b49733548d)
(ke 5 7 0x19f0da5ea72332ad99f4fda51675d45d55709d8c591ab29675a45a585)))
(br 118
(br 162
(br 90
(ke 5 6 0x2c96eb39755c45c5910712e6c28408b9b5a5d59933c4bcc7)
(ke 5 6 0x5589761459d752e46643558527412ec29751855c4ad0ba9852b4a1))
(br 194
(ke 1 0 0x175)
(br 210
(ke 3 5 0x18360d6f2ea644c595b)
(ke 5 8 0x16aba97e44d991992eac882fcb55c55505eaeab082dd6123e16f33cba8c9555ad09daaa6b567))))
(ke 5 9 0x3626a4c599106d08d2c25ab5a59c1cd3123fae6ba8bab0a1736c4aa93a0df6b4ad))))))
(br 91
(br 182
(br 159
(br 109
(ke 4 3 0x9d59c4793a4e9722c4bf)
(br 106
(ke 4 5 0x2e23245e86592e31660cb597e05d2f569)
(ke 5 7 0x12f17e17e5a81472e642966649d617e409671462c4b50c59462d4c90bf2f4d7)))
(br 163
(ke 4 6 0x10a598649ae758a28ab33c6acb59aa12e274db)
(br 177
(ke 4 5 0x31e2cceb2ce13ac58479672d52f)
(br 179
(ke 3 2 0x5bc6d9136bd53)
(ke 5 8 0x166b986f41d6dbac2b785c5735158b0db97aaa88f36ca2a3ed588fb261921022f4b515aba88fadea996b)))))
(br 210
(br 170
(ke 4 3 0x28ab59dabaa8e19235563)
(br 176
(br 181
(ke 4 5 0x9eb1eb18b94f56930a4fc6bd71)
(ke 5 10 0x1d6be8b358c18f386b7b5a5ea5e614bbb160b51ab25d6351c9f833c6dac63553b))
(ke 5 9 0x9ea8e23eb597d2ea5ac6585f52f0bd5d4db17551c6ba7a2ea19e36d3162d63)))
(br 196
(br 186
(ke 5 7 0x2952f2a64aa9a4f42d4ed0953543ad6f14217216a67ac69784b8b51d6a3859c519424f431d1f54cbd)
(br 156
(ke 3 2 0x2a655455563)
(br 170
(ke 1 0 0xb5)
(br 177
(ke 5 6 0x3aa978b9942ea9b6b09d631c9d0cf0cf59c6b96abe995)
(ke 5 6 0x2de05ead29ea8e54c62cbd6f417ab4aa606d942a9ace61d4d)))))
(br 109
(ke 5 6 0x27a3b42ac9d0ab0975a44197a2aa172554b1a8a5f89d674a39532c6554a1)
(br 107
(ke 3 3 0x4fd474f4b55ac54ccb)
(br 106
(ke 4 7 0x12a5c4b284eb0a58418e76aea17eaa8bd)
(ke 5 7 0x2c4b1234cb32cb53b433cbf0a98b2ac66797a30c638428b496333cc9)))))))
(br 182
(br 63
(br 94
(br 109
(ke 5 8 0x11758cb395309751c2fc51cab5bc62c5fa7e1634bc25d474e42e6a38b3ac654d75)
(br 107
(ke 5 8 0x174b9ae658cad97e8b8a399228ebb8cf0baa8e32553)
(ke 5 10 0x2de59c4984889358cba9aa5f43554719218b0b0ade58cb3996979470c915631d533b45bc4bd772a651ceb)))
(br 184
(ke 5 5 0x51dab56d9d5ccc5a7e2b6d2b125f9aa17e568b506d32563)
(br 194
(br 169
(ke 4 7 0xcf1562d5451675a46493f0ed1b63256f)
(br 173
(ke 4 4 0x33ec5a2e8b992b38c596736c3251f)
(ke 5 6 0x5d45ab163256f3558b5dc6b8c58d75bd331734fc17562d2f12f4cd67)))
(br 64
(br 109
(ke 4 6 0xa98c90b928c4b8b193f2ce5f82fd672c46249d)
(br 103
(ke 5 10 0xc59732a656c24d631e225e5f85a9562c4648a39532b658cad)
(ke 5 9 0x5dd772c62c6b3a5e54c9f82ea59897b16649d6192638234c90bf27e45cba947192589ae17e2acdf)))
(ke 4 5 0x15a2acdf51c3acc5992156354214c936c6d)))))
(br 77
(br 163
(br 100
(ke 3 4 0x5bcaf2ea5a42f4b5)
(ke 5 7 0x2e22c49716a6185c8b896f2ac589aa16a16aba8f70b530c7597a04492e244bd1622e4db))
(br 169
(ke 5 6 0x1925a9ae5e8c91bc36c2d4d720cc793e47c21c6dade37d9b08fad25d4c986d91f5bcab)
(br 159
(ke 5 7 0x6bab658cd545c58c9799216345d830c90b517e6b9e608b2fc25c5184bad25e8b90a3324db)
(br 173
(ke 5 5 0x33ec29e663c63c649b631d6318f51427a5ead25bd17)
(ke 5 8 0x58a9ae09853cd331b62668bade0cdb82192c59d6316b18b18e0a66336639aa1163166bd6336d2f)))))
(br 107
(br 100
(ke 3 4 0x2c4eb2d22b6518b5)
(ke 5 9 0x14d14d33cb8899b1217e5e858c2c56951c2f5332fc9e9ad1ad33cb88bd58451d392d42f4d5))
(br 111
(ke 5 8 0x28a5897258cad9532e20812fc519692b4c319e28e5c4d5)
(br 103
(ke 5 8 0x4597a1b45bc9115328c51cb8ac275456ac617ab496a14714763cb515a2f539051dad2d4588ad1aa5c545)
(br 100
(ke 5 8 0x1710a6a6625ca3ac6598534b19669f85fade0b3584b93ac3ad69)
(ke 4 5 0x91274af2acbf2e4b4966368bb059cb951571)))))))
(br 106
(ke 3 4 0xaa9691615bcc2975)
(br 109
(ke 5 8 0x2faad94d2aeb497d55d6115728eb782856f54c5d56308bade2d24f4bf56cbd0d6ad25d42c65bc9d5f4b9)
(br 118
(ke 4 5 0x226b1a5e6585c97e2c6638a1)
(ke 5 10 0xcca7ab7a2ead85a8f355cb18508b554c2fa35a9e96a16f2d44b986a39ae15730c5f86193d2e4df))))))))))
(br 118
(br 106
(br 161
(br 184
(ke 5 8 0xaf2c6b68aa96a2944490e33a56aea0df5d5130b495631cdb)
(ke 5 8 0xb79552d258cb7855ad217664989534b49532ac648f115eba8a997555495))
(br 175
(br 74
(br 99
(ke 4 4 0x2c2554ad96711f1755551b)
(ke 5 7 0x1560db2dc6193a1160ba1fd5d30a2aeaa8c24e97ea695d34eaeace27c74d55155644bb0aa9672ed75))
(br 174
(br 170
(ke 4 5 0x2dc46b3a26c9d0b719d32c91)
(br 206
(ke 5 5 0x17747c226b9b169f922898659b65d56d0b90cb27467c6393b2b567)
(ke 5 8 0x2ce2756709d2acb6a3e59c9132c62c8f93613a0c48c24eada1a723eb691a5f88f89dace5c8ad)))
(br 184
(br 92
(ke 4 5 0x514b68db1851d55156715767459d75)
(br 86
(ke 3 3 0x16d2eac296d59c2259d)
(ke 5 7 0xbb16a16731c59cb532c18e6d91326c5b5452d4352946796907919111259cb5234bf1751672d4c9)))
(br 204
(br 194
(ke 5 8 0x488b50df244a28e22142a64893a2d45d3222ce1c575)
(ke 5 8 0x64aea2d2b38224a50bf26cba9122eadc88d2d44e8a9854c6796a8996724555))
(br 194
(br 77
(ke 4 5 0x3caea5a8ad5a444d53042ad26485d48f12f5b4b9)
(br 92
(ke 2 2 0x2e63f967)
(br 180
(ke 3 3 0x912ce2ce5b8ad)
(br 86
(ke 3 2 0x2ea32459c91)
(ke 5 8 0x1750a294a6596a16a5f82d4b79961c12fd452747902ce9f93a5d4cb17e6486584bc25d6732c47a8a5bc91)))))
(ke 3 4 0x31a6e58d312aa99d))))))
(br 182
(br 174
(br 186
(ke 1 0 0xc7)
(br 109
(ke 4 3 0x13a26d1f2fc9d2dc59cb9)
(ke 5 7 0x147674910ab16ea98e32bc5985b9962e56713f16e312a382ad4744c870459834fc1e65ad3f59cbf)))
(br 184
(ke 5 7 0x31d63172de88534a9989f98716127e5f9632d458d8d04fcbf1363c8ad1672e545)
(br 169
(ke 4 4 0x5c98e2dcdb16944c44c9b)
(br 92
(ke 2 1 0x16762d5b)
(ke 5 10 0x59cb396e5f8f227e704c90baace5a8ad0db14537ab39222ce67859c911671225bad22664bc9b)))))
(br 91
(br 196
(ke 5 6 0x2aa59c951672aaae8c296f6154d0b3a66aa8ea8a3b3aae922147574b9)
(br 210
(ke 5 7 0x26627e51c9daba2ba316b08b0ad6c289985aae2b5a8e28e2ba4aaee3264cd6f18358d55)
(br 170
(ke 5 6 0xbf1b628ab8852aea67d3312254d8518d2c631ab78ccaea4a8cc9851476755d)
(br 179
(ke 5 10 0x12e244cf8ad2e20c5953615bd5a54533a2e232c51d6b1b61b6c2aea0db5d4950c799f28a9d91323e51d5d)
(ke 5 5 0x57436ca386daa68f8c697113327ec2842b06c1a8ece97557561)))))
(ke 4 7 0x2ba4798b0bf47c5bd4d56c33a48ac216324555)))))
(br 170
(br 100
(br 186
(br 74
(ke 5 8 0x26614763ca350cc796f2c657c57cbba3616aa3b5613e15218e6444bb667794311b57d53)
(br 80
(ke 2 1 0x7d6b475)
(br 84
(ke 5 7 0x15f1dc29d5319e898368ee3847504d06a5a8368b533c8706d0ea518bf)
(ke 4 7 0x81059332709432be38bb21974cd8501c5ad50c6d))))
(br 166
(ke 5 8 0x57c89b1a09544d6316f34a99b8231ad8b1e2dec2967)
(br 176
(ke 5 6 0xf689d1b12d4266c2b4a34aaeace5c42355d34a31e574c2b0ece98d)
(br 56
(ke 4 5 0x13e3691a25459cc296a6342beab8368952fdc5)
(ke 5 7 0xa35c4cc89505515f2555d1d53325c457d83254b3aba27655d8d1759d)))))
(br 112
(br 101
(ke 5 6 0x2eaa2a3e55c54d332842264cc9d2ac2a6a28898ab664a5)
(br 97
(br 84
(ke 5 10 0xd4349423d85096e28c95153316d8aea584c48b7b0a3a84491a07b254ab09516f614b5)
(br 90
(ke 4 7 0x2ae8981a83898d6653323ed6aea4e45116761495)
(ke 5 10 0xf2189194624752848f8a116c5bc9126631c578274a69425192a13b14644c9d2ac2848d)))
(br 99
(ke 5 7 0x146998295432665586b57550c47d532ac9992a55cb195b2a64a9330b359cb5)
(ke 5 7 0xa294a4ec226cc81a82c96629ca916f614b51755cca39892d45785a946534a1))))
(br 90
(br 99
(ke 4 4 0x9f60cb754ca1a7a6596d2beb38bf)
(br 103
(br 175
(ke 5 8 0x3122ea548c6a26b1aeacc8e22dc16323d1338c4e5671571572c69d97e14247c1532847f44ccb)
(br 91
(ke 4 5 0x1775b4b1a262ea8f84e5670a958d3b08d96b5d547)
(br 196
(ke 4 4 0x19f51d9b55d1b27215346d63)
(ke 5 7 0xdc9025c446cbf38acc96d1d51c621d47236cbaea2ea0b65f96d4e42765f8e3584a9))))
(br 101
(br 63
(ke 4 5 0x27aaf8f321c5bd532ceb3a6654c590875c4b7)
(br 91
(ke 5 5 0xbf23e1c6a995e2fc8f97546c8fabec28a985d56f4cd71)
(ke 5 6 0xe255a2623e5f83b8508ab2048757c21c44c4392e26d6d)))
(ke 0 0 0x0))))
(br 103
(br 70
(ke 4 4 0xcc94a31ab097e17e29589)
(br 62
(ke 4 5 0xa32ac8944c449ce28a55c9f09f28439d39)
(br 42
(ke 2 2 0x13b39c6d)
(br 80
(ke 2 1 0xd591)
(ke 5 7 0x1752fc2765fa7207390e59821d3b23e5f88a55c9d89da7244cbf09d97e448c8854d7522454d392aca5)))))
(br 109
(br 81
(ke 3 3 0xc31422dc63cbb)
(ke 5 9 0xa6aa64d95326c5289525c0f64a9422764f44e54513b55cbf09e97e5b850cab31c154bb))
(br 97
(ke 5 9 0x4484ea26449463a8a513d2ac9b17d2ce14a9d97e15727c449426f895)
(ke 5 9 0x67cb18a31c659c4a85dcb5a8a55cb1a766f97e2365b8bb)))))))
(br 162
(br 182
(br 86
(br 84
(ke 5 9 0x4d17556cafa26226738c5859ad6978b5873ab6b399e1466f82ecb599e5f84bd671462fcc7)
(br 174
(ke 4 4 0xa994744c2d65fb3e31e4e567)
(br 184
(ke 1 0 0x1c5)
(br 194
(ke 2 1 0x1754bce1)
(br 214
(ke 5 6 0xbf15f62cc7ac66ad676fc8f8cbace62d751395f423e26ccb19e23593)
(ke 4 5 0x18f63d2f18f44c62c9cace64c2fd7d))))))
(br 92
(br 226
(ke 1 0 0x139)
(br 46
(ke 3 3 0x1beea98532c4e4db)
(ke 5 7 0xf8a8edc8dcbaa0eac28d491a6b5912ea9c8ba82d56327267a5e2ea6d82a4ba96a234bf)))
(br 78
(ke 5 7 0x9f97e23ed597e6d9520a69b65498e1ad4e4cb054a72534e1)
(br 112
(ke 4 8 0x19e388598595d4b529a5488912221459c8d)
(br 72
(ke 4 6 0x4692f4e44bd4d33c4bcc708536ca9)
(br 70
(ke 3 3 0xb392f15b2fccf)
(br 68
(ke 5 10 0xd69752e21465192f0e344cb3851956678c309737c10a6797e05599e428c336ca9)
(br 186
(ke 5 9 0xfe1671e5850db0b330c1025a98f2ccc590a1c62cda133c31c6d83e85990a67b920cf215910cf2fca9)
(br 84
(ke 5 8 0xf1156679391b61d40794e4cf2d4166b38b5a5e36c850851462be10a58d2f33cbf)
(ke 4 3 0xd6b163f85905907f205c5))))))))))
(br 112
(br 173
(ke 5 6 0x15256942b3afa16a1866598628c33d4d28430cdb61414634e6c56761591)
(br 179
(br 194
(ke 5 8 0x6db160db30c6593f2845a85dc4b99630d4d2bccc94209d32c9762cb5a5e0c36c53b)
(ke 5 9 0x1690c596a19656b5a30ca118e2d4a95d46655d6d41525094d5f45d591))
(ke 4 4 0x15f2ae33eb797362d2f0a15a54d2842755f614db)))
(br 175
(br 173
(ke 5 9 0x5a4cc89d8ad69cc994d0cb0792d45fb62b38b3b2219e17e54a2636d85)
(br 143
(ke 5 6 0x5ccc58549b615a2fd851730db614c30db2ce638c29910d69672b459cb562ccb)
(br 179
(br 186
(ke 2 2 0x66c97947)
(ke 5 10 0x64d713223620ecb86b48cf4ecb598b6c4ad13b67c35a568c58c374d936142b469d855742b54d))
(ke 4 4 0x3e9c633cad704c897528463585))))
(br 119
(br 179
(br 101
(ke 5 6 0x974e4ba8a34bca9861863a5e5f85b92e568a98cc9754bca5)
(ke 5 9 0x15ac586124c56cb94ecb597e6f8978a506f2e60794ec5cd2f39c5ac9d97e54856946678c7))
(ke 4 5 0x17d56cba86f9912855b2fc64573))
(br 210
(ke 2 1 0xc295b)
(br 77
(ke 3 3 0x1315bcb195b)
(br 70
(ke 3 3 0x5f4ad30c4e57d2a4cf)
(br 173
(ke 4 3 0x62dbd59d851670ad61591)
(br 185
(ke 5 8 0x32c56aceae8a90b3ae2574bf2dc2dcc70b515a57454c898da96b59c55952678c88ba96e214db)
(br 179
(br 109
(ke 3 5 0x1126445faea614a9)
(ke 5 7 0xc7b0a9796b2a66585a99e31c2fc30c8b18b17e08b17e5aad66785f417ec2b624e4cf4eca9))
(ke 3 4 0x1712d4574ad4c4b7)))))))))))
(br 186
(br 74
(br 109
(br 84
(ke 5 8 0xfeb19563687f2e4ab854cb92ae51823ec694228c4b98612e638b09632be55cbf)
(ke 5 8 0x16731cb49424e42844d9466442dc890c716725ce12f434a63c2dcab28caf84e47f2ecb9))
(br 112
(br 99
(br 179
(ke 2 2 0xc33247b)
(br 161
(ke 4 5 0x1562ad8f2a6ea8a9b5abbb5aaf98f2a65acc9)
(ke 5 8 0x54c8db5a35a5a8a99332acae847d5304791f46d5f2d6c2897a7a36658d73)))
(br 94
(ke 3 3 0x2ac6125c778af)
(br 97
(ke 5 7 0x33e614a9b0a5aa3e2a6c59572a4518a99562a65aa7a30a2ac674c916ab0851cc582d58b25c8b0c95ad67)
(ke 4 6 0xee54c5aa860ef2a471ac20f6b38a3))))
(br 100
(br 161
(ke 5 6 0xab1762be4f8af98e13e5183aa4f85eb1eda96a0c71632edd51632a591)
(ke 5 9 0x6746ac8db5e28eceb5a166aeac264433ab0b0a12f584a9b1612f2ed67))
(ke 4 4 0x1335dcb59632d55f50cc7))))
(br 66
(br 100
(br 161
(ke 5 7 0x1666ac2cc9310e598b727c3ac6f9461667786856d7545195317c5b97126c2a42c6dab5a644a1)
(br 179
(ke 5 7 0x9315eb58b192e9793332c5aca90e13165182a477a5e57cbb)
(br 80
(ke 1 0 0x15f)
(br 185
(ke 4 6 0x67b2eceabe28ccb17e2cc25ed09911917556d)
(br 176
(ke 5 9 0x28c7592f2cc2f45999667444d8b12f28c4ccbf2dc4cc28c9b1332cd93)
(ke 4 6 0x645631c951ca993313368462d69))))))
(br 112
(ke 5 8 0x2ce518c296a508af0a12b416a898a32ac11e2ac9b2f42bc5585595a2ae57c54c5594647c535672f4cb)
(br 103
(br 90
(ke 5 9 0x51c30a5cd992ceaf8b195f15262cafa7a5cc5ad6766457b2e0a9baa0f6b395210e5e8af0af6156d)
(br 80
(ke 4 7 0xc2abecbb32af887146332ab8af2a451cef)
(ke 5 8 0xbd1e25e8ef0bd1fc54ca35b42b55f0a311f3325f8ccaae39c54cab2a41569e96714655ca5)))
(br 111
(ke 3 3 0x15332ca18a9)
(br 101
(br 94
(ke 4 5 0x2c22be4bceb224225535b44bc7795f16d26c81)
(ke 5 6 0x1de4085dabe8f96d5c4c28b2204614b3abe5a8b38afa7a694a1))
(br 80
(ke 3 3 0x11f2ae5f8a3)
(ke 5 9 0x4bc9e95704495216e4795317e548b78b1b662ad4329c2da448a308b2a49b2f42fcbb057d672fca5)))))))
(br 58
(br 101
(br 143
(ke 4 6 0x55c5aada59cc2abe54c5b4a3)
(br 80
(ke 4 4 0xbd75457dad55c5196757459d85)
(br 179
(ke 4 6 0x578c716d2d45b4a330a978648b530a5b533)
(ke 5 7 0x2f5612e235ab6817a4b8b54bc2d5572cc5bc5eac29995d1ad58c63d530bd55d8b))))
(br 99
(ke 5 12 0x2c6b1baa54caea7a614b981633ad2f6bd6d02d58f4f4d6971192a191f185192b38ab91b28c28cab)
(br 97
(br 111
(ke 4 7 0x1525b49b25c47ca995632465ca996728457d85)
(ke 5 8 0xe49695b4b08548549660e22f4592ccb515a166648d197a9e95d30a47ca138411e5a8a116b32567))
(br 100
(br 179
(ke 3 3 0xf62cc578a3)
(ke 5 8 0x1612a4898a330a598d78ae9af7256d0b99614bd8b0134b56b42d47097a2daeaa861b550ca1))
(ke 0 0 0x0)))))
(br 82
(br 161
(ke 4 5 0xb88b396a37cc8aa62a6ea844ae2284db)
(br 158
(ke 5 9 0x31e53451d99189384508b52f42d45f952ab8d7855d1333accabe316322ccaa6153316ccace2de57d85)
(br 143
(ke 4 4 0x57d5f754b88afb0a1b628d53)
(ke 5 12 0x2a470854d9962cce86d450b1212e16aa399e36db517e548a39de0bd6d4e10e128ece95f59c57d85))))
(br 194
(ke 5 6 0x5b4c7aa647c2dea9ace65d612da2845b5674cc236d79671b347d5f)
(br 158
(br 84
(ke 5 9 0xb31c262d634bc33d5719b191665470e350c2daea8a128662d53051dd558d67)
(br 234
(ke 4 7 0xe165ccc98f6bd5f0cb54c51ca98b35b4b3943)
(ke 5 8 0x33d5f58cab8408e11425b89b224bd19954c55ca9b1650c2f567)))
(br 182
(br 94
(ke 4 8 0x58caf844ace54ccb057912678e119210233ca9)
(ke 5 7 0x15f754dc8e23aa754cf196c498b1fc81066c7b167754cf1532be59ce31a1324a9))
(br 218
(ke 5 7 0xc58408b58dab38459522d6a3acecb83c91f3163687b1b4a917ab39c20a92f5610ad12f31d43)
(ke 5 8 0x152af9120cb59d710f20b322589152384aface2c28f8979572a647d8b0ad50de5)))))))))
(br 194
(br 174
(br 112
(ke 5 7 0x18912e5e84e99231c950a30c3254ad06d97a13f28cb3992428c48951b62a64ed3d10a19636c2153b59ca1)
(br 66
(ke 5 8 0xcf2765b877ace38ab68b696728c4a85f85d8cead2b3abe6489d85d8a333c5b4df15f0ab2da488a332cad)
(br 86
(ke 5 6 0x4d89f93b3bdc531244c4ab2e192b689e8b4ace31d5f)
(ke 5 6 0x1a85b8ba1de57cc918e27e509965a56716d28cc918e3a84a8d289553432c2451327a33e31c95624bd))))
(br 153
(ke 5 8 0x2de659925a8b490ac585cb5eb085aace31e59d530585a509f5b4c91c62de67ccb0956354d)
(br 159
(br 166
(ke 5 6 0x2c2d2b0667cb98d297a34a6490ab6828d8b0cb1b666d9f59c2558d)
(br 176
(ke 4 3 0x17e5c96b4bc5f8db62d9f)
(ke 5 8 0x5b42d2979890855a4cf8b5325671b6af828c65ace1de5f8624a317eb687096d36d5b)))
(br 180
(br 175
(ke 5 8 0x10a5f842ace1892d42445a90a18f2d4ad4f46249119218b4bdc52d416ac497a3125c82d5c52b56d)
(ke 5 11 0x9515a2145a9c265c4ecef2daad8c5a5e0648ef4ecb6ab6b38b38898b50b559d6d0c725553))
(br 179
(ke 2 1 0x5b92f)
(br 173
(ke 2 1 0x8f8db)
(br 169
(ke 3 2 0x2548f8a147cdb)
(br 176
(ke 3 3 0x3162f58b7ad2f)
(ke 5 9 0x196c5850b623858b534b5a7a14d62d6d16d5cd2f01566db062fdc10b998b1a56ad4d4bd1f)))))))))
(br 210
(br 82
(ke 4 4 0x2eec498356c5353d5f456d71)
(br 74
(br 158
(ke 5 5 0x2f4c4a9a58c5bcdb5bce12f41c2b7b5ab086382ad613855d)
(ke 5 7 0x625772d65bc584b92442b6c194631d5d14d2b60db2f4d6ac2b483846dac29f95f15f47d5d0c950d8d))
(br 158
(ke 5 8 0xadade2b6c4851cb79871432d2c797a0bd5bdad58463cb7b5a2f5613322c2be82f5615a563)
(br 182
(br 156
(ke 4 4 0x15b27e19e97832cbf60c584a3)
(ke 5 8 0x44d1319ed68a30a92fc4bc4290235a5a45197a2666457115f16f1c4215610855c5c5))
(ke 1 0 0x143)))))
(br 226
(br 74
(ke 1 0 0xb5)
(br 174
(ke 0 0 0x0)
(br 66
(ke 4 8 0x2cc708b799633c8e9691875c4a693d)
(ke 5 8 0x584bf4e55f2fcaf97ed686b56944cb493f57cb0a5eb696a2faa693d))))
(br 74
(ke 5 7 0x1554d29a8faa658d73634b08b0870ad22c21c2b4ac69e95d)
(br 174
(ke 0 0 0x0)
(br 66
(ke 3 5 0x2c6584b4865a72b694d)
(br 90
(br 176
(ke 4 3 0xe48d6a7a0d56d13d194bd)
(br 190
(ke 3 3 0xe12ceabb1216951d6d)
(ke 5 9 0x2cea99390755ad15a408910bf1c5c962433c5f92f4e5635b417a51d890ad5b53d)))
(ke 5 7 0x1c2b3aae58d4d2c650cbd152b3a9a4f58916b17d55c5356363450d71))))))))))))
(br 142
(br 112
(br 74
(br 100
(br 170
(ke 5 5 0x6755716375455d752745a8a9aea2ea215995bc5855d)
(br 186
(ke 5 8 0x33aafa365bcb195706d9ae6754714759c644b56ac778ca877b56638a315716a31c9f1915bd43)
(br 194
(ke 5 9 0x16116160d5f276b493f2de2bab98634638cbad2a98b4abe2d2ada3e3322c2b486d96157567)
(ke 4 6 0xb3a9a2aecabaa5756131a16165569))))
(br 109
(br 105
(ke 5 6 0x2aa3f8ba863b2aa18b7986508b717a47aea55cad9610c35cc16e63ca15bd1f)
(br 85
(ke 3 2 0x13a28c50cc7)
(br 94
(ke 4 4 0x5344291e4b850848a9a21585)
(br 97
(ke 4 7 0x13a1ab12146ba97310e8f8b711f1bc56c9f534a1)
(ke 5 6 0xd658b1e27cc70b398e5484786f13e13a28c50cc72dcb198f31c4289d2c4a1)))))
(br 163
(br 105
(br 173
(ke 2 1 0x55583)
(br 181
(ke 2 2 0x2aacc95d)
(br 85
(ke 3 4 0x11ea9aea2c2b495d)
(ke 5 7 0x1532c62aac185991f5a426c4d8daba8aa9735bcae8b09735a59b15718f57cb795d2d232a0b32f5755851b))))
(br 94
(ke 4 4 0x1aa2b4972dc4296a28d75)
(br 106
(ke 4 4 0x23630c5d4b71ce13a2bcab)
(br 97
(ke 5 9 0x6248f2ea5a8c493a28cb99612aa575933062aa59d990abaaac48e21692d42d57513d2acad)
(ke 4 4 0xc49612d25ac8714327d7505a4b55acb7)))))
(br 91
(br 179
(ke 4 5 0x1451865153b0c32d451b1628a2d56b)
(br 157
(ke 2 1 0xd530d55)
(br 159
(ke 0 0 0x0)
(br 161
(ke 5 7 0x195534aa9632d615311b35cb546c9b58c6ad53156638ccad628d75)
(ke 4 7 0x23662c26d751565acb4a3e1754f51b54c46d63)))))
(br 73
(br 90
(ke 5 9 0x18f2be8daea0b2c48c48b496131cafa86a191b31c8faea2e88d90a2b45e84795f15a584c3)
(br 105
(ke 5 6 0xb091767d755ad4357c2c46388f63c578bb95715f5a51f)
(ke 5 10 0x30ca2a3eb5a7a50d1b31c312388aba3e61a9a4e83bcc327e518619ae23630cb31751465e94214331cab)))
(br 181
(br 105
(ke 4 3 0xafb0aad8b7a862aa63d53)
(ke 5 6 0x31c31cb50d70c72849f0af942509572d28f8c48b54ecc347ca18b316a2f457c47c6f30cab))
(br 99
(ke 4 4 0x26cad95b1bc38c971ed17)
(ke 5 7 0x17a739aa14323655cad8de69b1a1745a5891d55841ed7515e378a71ce21cd31752f4b5))))))))
(br 106
(br 123
(ke 5 6 0x25c9d89d825d8351c9b15526d4710acc8bd5ac26d3b2d4af27e57ca98a39364ecab)
(br 88
(br 179
(ke 3 3 0x2dd852cc5a8bd)
(br 54
(ke 4 7 0x23ec296d2b46149b0eaadac88b30d316b61575)
(ke 5 6 0x16933e3064b97524cd754d834ec935a42d469ad62da34c34d7551cbd0225432f599)))
(ke 5 7 0x26cd31225e825caf2b432c9d064d555d4716645e96a16761479)))
(br 90
(br 86
(ke 4 4 0x3698633c1b53d03911e6196751ccf1b4a3)
(br 94
(ke 5 9 0xb1ada6945b4368650871861ec6d4f4a12a65093d1521ee2c8fa0b99673223d942588a35d45b485)
(br 204
(ke 5 8 0x1756d41ae33c54aea51cab1365ac9d9ee2ea2a4a355426c85)
(br 84
(ke 5 8 0x3695506d6d43e8dc862ca15545d2daba87553d2aa1943eac22aa5d485)
(ke 5 8 0x1c52da625432ce5849e82cd755b4b30e21f45d4a158c9e9535d47d2da67b1e1632ccc96b46d)))))
(br 94
(br 186
(br 50
(ke 5 6 0x15354cdb55c6da7a549691430a147ceb0b096751caf)
(br 66
(ke 4 6 0x675472a6b698b2ce0ad34d1f0d31d628d43)
(br 81
(ke 1 0 0xa1)
(br 163
(ke 4 5 0x9765d9f50c5a56d2e6698eb)
(ke 5 8 0x1ac2a69e8a98eb21cb70972dc758cb57c55cb09a61a61d631c9354c73b1e18e34d6b)))))
(br 159
(ke 4 7 0xdb36c64aa64285596210ab38c48855a4214a3)
(ke 5 8 0x36d5327a8dacead93b1bd2b4b58588ad9b659c85167122b0ad214d2155d)))
(br 66
(br 78
(ke 4 6 0x13f2ac4b9853225089b15a28cc9)
(ke 5 7 0x65ace64456ca319e14665ace1a658b0a2ba2a45b4a36541a65885499219e518ae8a932d75))
(br 70
(ke 3 3 0xc3324a955459cad)
(br 86
(br 194
(ke 5 7 0x1531522d2162698ea28c28d5d17519156c4ec9d15233c4eca328454c9759d45)
(ke 5 8 0x328b6b5a664ae8698c8ab65755b2762a4a394613a50850952618cb04e90e2dc9759d45))
(br 162
(ke 4 6 0x1c4196b797347cadb0a6354d)
(ke 5 8 0x2ba30a5f5613122c6a69522c26255d554575a50550ea332332c288a57595)))))))))
(br 106
(br 161
(br 109
(ke 5 7 0x37ccf8c758c2e258aae0b718e4d8955bc5e8cf834d631225bd8d17555cb9)
(ke 5 9 0x2da2c6b88568b51cecc8c715338c950b55c433ab88f32c45eaea1c655c55cdf15b5bd67))
(br 105
(br 143
(ke 5 6 0x1262dccb26cdf54ca395b28e5bc9b162254db18b0b136d57)
(br 173
(ke 2 2 0x51c588db)
(ke 5 9 0x46c67c8f15f674598a989b1664289532446c910b309526c48a8e17e4caaa15551c598d0b1654d61)))
(br 91
(br 123
(br 163
(ke 3 3 0x312c4ac217ab6955)
(br 143
(ke 4 4 0x17e5cc5ad5f09757c4b96d32d53)
(ke 5 9 0x23c67d675ac59d730aeaaa5acb48312c7aaab185f897614b8a8a2d4c496959d3b0b39614ed53)))
(br 109
(ke 4 6 0x5b44e8b3a7651ce718e13b38c97)
(ke 5 8 0x2d425ca991f0e351d750bb09565cc4a7651ce70bb13a31cc90791ce5aace0915b41fd3b13b2d4bf)))
(br 175
(br 123
(br 77
(ke 3 3 0x18327e47c5553b)
(ke 5 9 0x9f2d56b17632c5a4bf05fa3e55819eaa97e9d859ca519217e1c69dad627e55854ccb47c7f0d70ab1fd47))
(br 115
(ke 4 5 0x9b15b3258b2fd5b316d9ace9f82ecb4ace9d947)
(ke 5 7 0xe98c2962162c88e31692544f97617e6fb06052aaa6f8bb16aba81454ec9738c5a4bf1992d567)))
(br 77
(br 182
(ke 5 8 0x2fc6d91f2de0b137c6daa61b46d60cb88bd2c458cbf0db3dd3f15d0db2f547)
(ke 5 7 0x1b63dd572de3ccbf1b663d5b1832b6a387ba3e12258d55))
(ke 5 7 0x2a6236b78a9ace0f75751f0baaba2f5470bf62c5f99139c17a4e8cb36c13e6d9c62ce54c67d733dd3f))))))
(br 94
(br 117
(br 186
(ke 5 8 0x1ae4f4b98c8a8631e50d6114358c4f5571472be50c1426d9468f8b78ef2be1ae1ae50cc95b553)
(ke 5 7 0x14334a1b6b882fd5f56c855b42fd5f4fca993b6142de2fc51b125b4b5))
(br 109
(ke 5 8 0x14d2945756b2e659cb6a7e08565cb6aa6c28ab8558971a6a3aea2ce6444a851c891570bb5bd435d4e7)
(br 123
(ke 5 6 0x12a698baad68f8baaae1965ad5309b0b696a6956b51cd7)
(br 115
(br 194
(ke 4 4 0x56c9f8b0aba9d859c854fcc9)
(ke 5 9 0xad947205892ae5bd3d2da5a85bc58cd997628d4315612a58d8b14355d75))
(ke 5 6 0x17621451ca527615b4f4a18ea51c50aea0a1aa6c8985254d3)))))
(br 90
(br 123
(ke 3 3 0x9f952b4abe6b8d3)
(br 117
(ke 4 6 0x9b50c32d5f0a91c4d719626cb11432ea4fca3)
(ke 5 8 0xafb0609b15f2ed435d45d450cb359c60cc7a8613ea38b08b1aaaafaea2beb393f38c56c719670e35d4d7)))
(br 186
(br 86
(ke 3 3 0x16915759cceba664543)
(br 161
(ke 5 8 0x19137c758a96444983895631a63abe718d71b62ae28ce70c727c95)
(ke 5 7 0x1de2be33d5565cc5833cef5cca911b6142aa18e71a3654c7395271b56aa9a65cc51a8e59c95)))
(br 82
(br 161
(ke 3 4 0x6456f554c6967)
(ke 5 8 0x254ab9beab8eb57d99554c697d0b396f57d85054ace6342ce9fb0a1995f4b7967554ef))
(br 194
(br 78
(ke 4 5 0x16b2ce5b4ae854d972dab7a764fc6f86b9ee3ad5f)
(br 66
(ke 5 8 0x8d8b0a761762bd6739d3f67c57c7786f9a636c142ad84aace73ad21be518eb)
(ke 5 9 0x1eeaf8d33dc778f7714b0ad229a3bcc7146ae8778cfabe28c9f8af8f716159d697541c639d5f63495)))
(br 202
(br 78
(ke 5 5 0x2de58cdb214df15739d970b7aaaa18214b793f5356d)
(br 86
(ke 3 4 0x16d5b477aba2a421495)
(ke 5 6 0xb08cb8c759cef574e71a6b39573bc5190a2ba167584ef0d69de42ad223e50d8d)))
(ke 5 8 0x75455c851460d30cf9ce42ac6c887bb3a2c26b4ae94358cb7957664be96d27555)))))))))
(br 106
(br 166
(br 174
(br 175
(ke 5 7 0xb39c331a89b3ab98c696762c67cd49a11c159d8516b0ab5cd1f)
(br 112
(ke 3 3 0x2b69fac259c2ad6b)
(br 196
(ke 5 7 0x2c612a44c914fcad91f09534cdb0db59cc5a7e47c44d5b18559cbab1e16118359d3f16154cb7)
(ke 4 6 0xca95ab3aae0ad44d5b0db47c62cc19632a659cb7))))
(br 94
(br 115
(br 109
(ke 4 6 0x44a862ec2249d1322d248965)
(ke 5 6 0x68454c9b62c342ab96f56cc5912448614cc1565f9221672545fad254cb7))
(br 123
(br 161
(ke 1 0 0x167)
(br 179
(ke 3 3 0x1a658ccb25c5acbf)
(br 182
(ke 5 6 0x4bc61d332d258c35d531364d9225a5832c64cc9b09b2fd8f1a56153f)
(ke 4 4 0xd74fc4fd9d17347d2f6ad3f2a64cd85))))
(br 109
(ke 0 0 0x0)
(br 112
(ke 5 5 0x2dc24c970ab0952dcc70ab50d6b60cb397524c2ea4a9132dcd3)
(br 88
(ke 4 5 0xb688b5b46f16b59c34c930b32d631d43)
(ke 5 5 0x59c56cb9b9258d1325e2268996d59ccb2dac58c5ab616d2dd672fc91))))))
(br 194
(br 153
(ke 5 7 0x31e4eb4a24c26cc95b4b584daea2d60cb62d6d16d2de5cdc132a54cb7)
(br 159
(br 198
(ke 3 3 0xf7384b095f)
(ke 5 8 0x1a517367c6242c2d29ee584b393a5b95f6c40659c2c58b759d450c934a2c46e4d09222e6382cf8ad5156d))
(br 162
(br 173
(ke 4 4 0x56adab3824cd367c2c4e1)
(br 169
(ke 5 10 0x3a67089b6ac59da92c45d4ab0b68e15d4ad18f2dc63c47cd32bed88b9b1a2ea59d6f)
(ke 5 6 0x8fabe16f4bcd5ace2dac59c68dabe356b38afa3eb996b)))
(br 183
(ke 5 8 0x33eaa95346c3dd831ee352c697554d1f19f56c1a6adace31657cb68704ab3846c5731736352f)
(ke 3 3 0x2be3244a8ad)))))
(br 74
(br 224
(br 180
(ke 5 6 0x59c6345cd8f67459d8b68cc599d1e5624ea862d7769543)
(br 198
(br 197
(ke 1 0 0x143)
(ke 5 8 0x16368c8d9b95bcb58a18899c23dd7315f67416e7b94347c55caf857ce31c2b18c79575ac36cdc8f75bd55))
(ke 4 6 0x17327e166b1b122aa36d5b15759dd5274a29a5)))
(br 244
(ke 5 6 0x4cc634a99a661cd2ad2b49eea99a3634694c6b1ea18c7a3662c2ad6b1b3286c7b1a694e1)
(br 173
(ke 3 5 0x5ccbb98332a63c69565)
(br 161
(ke 5 8 0x708c698f634b718e29463cb358c998979a32ce36d69)
(ke 5 7 0x1aec4859ae69f8a9ad24cd6115f2c254d1f06dabe1b6c48c79c22ed67)))))
(br 196
(ke 5 8 0xca588589672fc59baa2265695563c6d42fd6718d554a509b09f2fcdb)
(br 206
(ke 5 8 0x15ab3b1631eb982c5690b5a8acf9d567ce48cfa664fd8f5b4c18708d32865558d)
(ke 5 10 0x17e2b4578b309b09b34cb15156d36a5558f1731436d46d58b1b95558d)))))))
(br 162
(br 182
(br 174
(br 206
(ke 5 9 0x1131670db236c782358f44d5b0f72ce8f85c89d392c78db34e5ad9f1ee59d3f044d9b05c8db34d5b63d47)
(br 179
(ke 4 4 0xb59930b962dc11722b5851a711f64da9)
(ke 5 7 0x32cab13a2242ac6997228e172b59ee16e1eec78db13f5acbf15f31e31e684c99222b513)))
(br 184
(br 86
(ke 3 2 0xc8b0a6a567)
(br 88
(ke 5 7 0x31e1c4644df2c66342d42d4e71e26347d1b6c8ace47cd316b2ce5f86996b2cc54cb19366346d)
(br 92
(ke 5 8 0x1be09b37cc8abe58ca39a66d8b18db4bc2c64791f2d67b863c5796b67ca38cd98b25d67)
(ke 4 5 0x73ad651cf71e4d29eec88f23225f9120e71e52f))))
(br 224
(br 54
(br 109
(ke 4 4 0x12e2c4b934c22437cb926c2249d)
(br 181
(ke 5 8 0x69b1eb38bf2e62c4bb8708d363d9d12f2cec28224bf2264bc5c83e8b32c58d)
(br 163
(ke 5 6 0x59c978b38cda5e16659cb164416611a5c8ad56cb967cd363c34c63cab5dd9d)
(ke 5 9 0x2bec689f8c9aa6236b18cdaced997e37c55858b223767b8c993359c89837d9f17e44d1b0e74bd8f))))
(ke 4 9 0x711c64f89b1e45896a27459c5a9722e8ad))
(br 212
(ke 4 5 0x791b46d96b1b4b11720716e4ad)
(br 180
(ke 4 4 0x18f69de91a72b4dbb1edc84bd8f06d36d9b)
(br 220
(br 92
(ke 3 2 0x4db1636967)
(br 169
(ke 5 8 0x2ac712ce0e236846d1363431e2eaea5a80f2baace5688996716e4e863c26c6d5d46d96b18b634b1)
(ke 3 3 0x1ab316c6abe2d66ad67)))
(ke 5 8 0x1e9244e71c62443564890ad08228598da5886855327456862c5d0da59cb9)))))))
(br 174
(br 112
(ke 4 5 0x274bb98b67463d9513b61567)
(br 105
(br 170
(ke 5 6 0xce8b31b4558b72448505f922468598b72ce4483822cc6d67499)
(ke 5 8 0x33a2be226adb162b6c286d8f747c6a4ca8ad07258b63ccb95b51ce795f5dd9d11f61567))
(br 175
(br 170
(ke 5 5 0xb997131a2d6c288d2fcb72d6c298f2ac5bae65dd9d)
(ke 5 8 0x234952dc4e84e89d96e5acbf18f09737cb9147276568b9ace78b162ec9515a674c2a262e659d1f))
(ke 5 7 0x326a3ad65bcb198b1132353b2b47189d9ceb384e9b6276276b39632a60bf59d6b3dd97))))
(br 206
(br 194
(br 86
(ke 5 6 0x6984b93b13b2dc69acec79131a759c4bce106b5cc64c34ce147d5f)
(ke 4 5 0x73ace5ccb583b8b39ceaf89784bace5ace1))
(br 74
(br 186
(ke 1 0 0xe1)
(br 170
(ke 5 5 0x18d2ee2eeb382dd5f1c2b98892dc798bb5ccb59ee3848d)
(ke 5 7 0x34cbb8e1199069997235692beb982cc61384afad234c57c708d323567)))
(br 204
(ke 5 8 0xb75ac9d0f72e646846aca0b991aaaace2ce32eb9ad223e11ab3aee0e12b575)
(ke 4 5 0x56b1656c28e56ae6b498d))))
(br 86
(ke 5 9 0xba8e147d5f1b92be8f95b0e24bc6e4b1385676146d3322a618547d7325447d71)
(ke 5 9 0x469cd3527049509d0b72249d1c24a8448b5b3246817eafb8236aaa1cd1f57115f15f23e5cd5315538585)))))
(br 174
(br 112
(br 179
(ke 5 8 0xab95a31c9d96b15e31e5985acd318627456caf166a38a38598ad4ecb7)
(br 123
(ke 4 9 0x6988d2ae5a54726cb997a1365b8af)
(br 186
(ke 3 4 0x57ccf92a17aab8ad)
(br 137
(ke 5 10 0xd316b2458f34c2d66991ece95a13b39cb709d2cc5a44e8aa86593aaf81864ea8ecf9561866f8c7)
(ke 5 7 0xaf96e584554b3274638599552bcb985e8a39a631d5b)))))
(br 105
(br 143
(ke 5 7 0x60c5b92a3062b649ace15a2f5750bf37c55ca99ee19f1325c8da9362dcdb)
(br 170
(ke 4 6 0x16e59c6d8a9b1a31c51d9f03693225557)
(br 89
(ke 2 1 0x15755d67)
(br 179
(ke 5 9 0x36a674adad233acf95a2f436cb751c6384a864889b1e56aae33e56caf)
(br 197
(ke 4 5 0x5845b9575cd5f15730d131b6ad953)
(ke 5 6 0x2da2da8995aa3ab65cc2b55716d15aaf9932eab59570a398f44d5b23d9d))))))
(br 175
(br 170
(br 206
(ke 5 7 0x9d2d64e8b59be4697e0cb1fcbb08d064d472ad9f17e4d8488488e71ee4e89db3e31cb7)
(ke 5 7 0x10a122634639763689110a2743dcab91a59cbf19f31a31cb7))
(br 179
(br 99
(ke 0 0 0x0)
(br 86
(ke 3 4 0x7899d18f67cba969)
(ke 5 6 0x1722ec25cdf2e58930a32c9d67cb484e86d85f93a48b3e5acc5848a764a8614955a4b7)))
(br 143
(ke 4 8 0x3165946585d84d98ec1ada5dc60d853dcba8db)
(br 197
(ke 3 6 0x5b96d32cf11be898db)
(br 194
(ke 4 7 0x19f1c4488b91745eada6b88f)
(br 182
(ke 5 9 0x2458931a122ce85b8bb5a51317e3927b813a2f45c9ae28ece9eecf8624b59ae38228eeab3ac1975)
(ke 3 2 0x15735c2dd9d)))))))
(br 182
(br 91
(ke 5 9 0x44c15ea39ce5ac5d8cb3c56713f2fc59ce309d16313a489b607f2d29f9473dc54cc7)
(br 77
(ke 5 7 0x1172fc6d91f2de2ea36d5305c9b61b67ba7e25cb915e7b88d1725e8c919f2442e47b9135a547)
(br 56
(ke 5 6 0x2ac5d1471b64e8ba9925d8e30912fc59859992468ad)
(br 100
(ke 5 10 0xb90f72347b95e27e558fe11a4f859c7f2b59f05f91a2e456ad211a4e8c7)
(br 63
(br 163
(ke 4 5 0xdb2ea5c85c95e1725e8b3)
(br 92
(ke 2 2 0x5ac6d8f7)
(ke 5 6 0xf72fcb38b3ad64e9265ac6d8b31e44fd9f2ea59d6b2b4bd67cbf3761b6b5817abbaa6898738db59c91)))
(ke 5 5 0x28e7bad212eb397205d2e58d0e309759c63c37d6b2fc91))))))
(br 91
(br 99
(ke 1 0 0x153)
(br 203
(br 180
(ke 2 1 0xf751d67)
(br 207
(ke 5 7 0x2ce59c7f3dd3b1671ee9f8aaa8e36c106b394716558ce7)
(ke 5 5 0x2767b92e0f72249d226585132ce36c51c2bd3b39c91)))
(br 196
(ke 5 7 0x19f0ad276ce873b0a48857972b3848858c9118b274e71eeb0817e4996324555)
(ke 5 6 0x58d774ecb598d5acb19eeb08c193b2c6c58b198d09151d55))))
(br 92
(ke 3 3 0x19d584db2b6c591f)
(ke 5 7 0x1bed58ab1b49d97e2c6c19132456114723e63c499225f83c59d44c274db56c0bf1b49918324555)))))))
(br 182
(ke 5 7 0x6f48567cb38bf2d44dae264c2fd8d1b426c5fade166b1975)
(br 198
(br 194
(ke 2 1 0x3856f)
(br 224
(br 78
(ke 4 5 0x2d6998af844936368b317e2bece8b722495)
(ke 5 7 0x2de46cb98b21ee384950f30af38c951c2c18254891c2898528c786d16a448c93dc8d))
(br 54
(ke 2 1 0x63d43)
(br 204
(br 62
(ke 5 5 0x89abe7b95f3dc710a98e24a88d04a92e0f75bcab1752d4e1)
(ke 5 8 0x31e55c385732d65cc9997e4683dc8d312b1846ade11a12e2ec4eac62ae31e99ad62a61ee46ade4a975))
(ke 3 4 0x306469d763c5bd53)))))
(br 186
(ke 0 0 0x0)
(br 171
(ke 4 5 0xc71130e159cb313b1be46abe34cbf)
(ke 5 7 0x255990f75c45fb0ec4b1e67c5f9610cfb3209565cbf5cc6244a8e159c9d))))))))
(br 158
(br 86
(br 186
(br 120
(ke 2 1 0x2a4d3)
(br 112
(ke 5 10 0x16718622c3d8a39424782ac612542ce4aabe6986194631e59cae95e5e859cc5aa657d85)
(ke 4 6 0xa9b1ea18fe5a54739cd31961a639ccf)))
(br 90
(ke 5 6 0x2d2b197d16955cca9c219e39c1a633ce156c2d233ce157d85)
(ke 4 6 0xd315d39c122ae93b56cafad22d654d8d38585)))
(br 94
(br 186
(br 161
(br 109
(br 123
(ke 4 6 0x68d6316928426cd1ac6694a157cb78d3)
(br 112
(ke 4 6 0x284ab95231c518d315f15f28e59d6318f4bc97)
(ke 5 6 0xc38c5ac6312478a955d8f15f3ac152c68c8aae346664eb0e75956f)))
(br 112
(br 181
(ke 3 4 0xea6b96a34c5a4ab)
(br 82
(ke 2 1 0xc7963)
(br 91
(ke 3 5 0x58caf96728e54c2d5b3)
(br 73
(ke 4 5 0xd5abec795318f1aea38ab)
(ke 5 12 0x5bccf897ac623611e699361ae458b315e28d9b51c75873b160c763cab0af1472d5b3)))))
(ke 5 9 0x15655ade698a98d362c63cbb39c788c79de2a6758c7)))
(br 163
(br 105
(br 179
(ke 2 1 0xb18db)
(ke 5 7 0xb363c63d9d19d67cb18d98b574c98ac631ecfb2216919b2d4d7166b6858ce71de2ba15ec79c22d597))
(br 109
(ke 4 7 0x1672be65c989521af57cd2ac6c89d61d6b68a3)
(ke 5 9 0xcb9522cc54ca116a70870ace618ef1d618658ce70e10f725c7586456339c54c33670b1e59c738eb2d4d7)))
(br 151
(br 177
(br 179
(ke 2 1 0x2d4e1)
(ke 5 7 0x1422a463b5e708f11ce5b8cb19e3c47386389725cb695f63434ad5850ade759b6d1835e62cb736d99))
(ke 5 9 0x62c70b0a5b462da35341a56cd8b31eb0ade1c2b396b))
(br 175
(ke 4 5 0x6cc6d9b363c5ada32a632e68c6455358d13)
(br 179
(ke 0 0 0x0)
(br 177
(ke 3 3 0x1ceb6aa618f3851b)
(br 181
(ke 4 6 0xd798b18b63c62cb538430c679a63bd57)
(br 197
(ke 4 5 0x1892a475833ce734c1b6c796f38557)
(ke 5 10 0x22e54cc98a986baa665c8f15e3bc78a36c783847799755c6856d60c54c3bc55ce146d6f)))))))))
(br 178
(br 174
(ke 4 4 0x13b2645bb322ae4ed9d16f2bece8e1615a9)
(br 171
(ke 5 8 0xd998b25cdb31e1e21366d8f734c34c8d18f316a189d9de18f6c4534c897d754e1)
(br 177
(br 76
(ke 3 5 0x2be788d715f39ca18d3)
(ke 5 8 0x362b78a686db62c397d1913164bd4d362c397d0852d5ad1b12becc8384f71e239d8f))
(ke 5 10 0xeb2c2c59690bf694eb16a316b4abe34ab58c5a7656c62c6a439da563c36d990ccb3ab4a860e156d1b))))
(br 194
(br 174
(ke 5 6 0x56c765530e12363425acb7aa6c48e136c778eb1ce33d3b)
(br 180
(ke 4 5 0xb691b03858962d2f0f736d5f1de3853b)
(ke 5 5 0x1de34c5aaa67082d55b362af953385170a1534e12d6196312534e162d2f)))
(br 210
(br 82
(ke 4 4 0x143316c68adafa18d38563)
(br 90
(br 176
(ke 5 8 0x56ca3922164e115b15b286c78afb16738b49d625ec3846c9794738462d5b63c63d4316e51ce71473ad6f)
(ke 4 5 0x7399e5b45a4d31632645bb4651cb58c799956d89))
(br 180
(ke 5 6 0xa39a6584f729a6d8a19471ee6b82458906da5ea69c20e734c85)
(ke 5 7 0xae8ae9b615d584e15ac1ce3dd4d1893842448936c244e1147286698c75856f))))
(br 174
(ke 0 0 0x0)
(br 177
(ke 4 5 0x29a2da3dcd71d6b0863c91384b5)
(ke 5 8 0x2ce09dacec48e119e276738d9a8ec4ad216939c7582d21a92270ac25b4b5)))))))
(br 112
(br 194
(ke 5 5 0xa130d5b2a63128d89d8b3ab617d56d895a457c31e5bd1b54d75)
(br 84
(br 196
(ke 4 5 0xbe9612ea1a663c5d55c6b56f)
(br 46
(ke 4 7 0x35d951bd2aec792f2be59c5f56375575)
(ke 5 10 0x28ebe9b90ea368a50b327662cd9afa6558f06d034d8f19e36baab18b71d52fabaac21ad5856f)))
(br 74
(ke 5 8 0x35ab48d2b065a5d55843062cb2a0b76b45bcc3ac2b285d0af8ba3226546bb1eba81c56935a5d589)
(ke 4 6 0x6257d2d2624b2b5a36975))))
(br 103
(ke 5 7 0xc78e251c5bc594812dc0e24086babe46809abe985264a9046c8165c5955f5d46556d)
(ke 5 9 0x30c5b95f2642a42a4b75d4d705bc992ae6b8c59aecc89530a0ea174a95d431e6b9762fce7)))))
(ke 0 0 0x0))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube2_ : ClosedState 279 (0x10001b00480000000000000000000000000000, 0x1086e002400000000000000000000000000000000) :=
(br 106
(br 161
(br 184
(br 109
(ke 4 5 0x5d976d29691322dc27cc1)
(br 137
(ke 4 7 0xb313ea28b313628e468992bc13e5795a1662acc1)
(ke 5 5 0x2d2182ab8872ae60ada0ad21c2e459aaeba8ba856a8a2ecb51452bd6d1454ed67)))
(br 154
(ke 5 8 0x5aabe136ab8952a631aafa8a2beba97b193156b7a262ee30e13eab8d615eb9ab2182172558b713a2ecdb)
(br 214
(ke 5 8 0x5ab6a254ce8ba891584245590ba8acb1e9984aaead78915a426cbaadeaa85a4b316aa296d)
(br 74
(ke 5 8 0x2c20cac69760f25781e4bb24409f2ec915a54d0c69762bc4eaaa1763c575)
(ke 4 7 0x1452b24e9661665a8af0a296a4d8b9)))))
(br 154
(br 170
(br 171
(ke 3 4 0x16a4d93b2746d8b3)
(ke 5 7 0xcfa8e4ec2fd7b574c6851cb72445a8b6973059a26bd85b55b09d189235732fc5645ccbf5bd33))
(br 173
(br 197
(ke 5 8 0x116cd97b2fc2d51304e8af67d592ea2ae4ed911911594ec9b)
(br 206
(ke 4 6 0x4cd9f0ad244bd85faae28e4cd7505faae5d591)
(ke 5 8 0x5690e2fcb512226c4f97b0a297557c8f05b434eb6922bca8a55d91)))
(br 182
(ke 5 6 0x2666ad33534bd97e36d570db2b2c5a7eaf8ad16a898b793636d5311315764547)
(ke 4 4 0x13b564ae8b98b554c5e55f))))
(br 175
(br 157
(br 170
(ke 4 5 0x5a936b18a297e16e2fd7b0bf55c5ed5d)
(ke 5 7 0x191614ac85b9455a5670c2a8a2d55b2c215a34ece85a5a76155d))
(br 159
(ke 5 8 0x16a2ed8b1565f85c9b6b685f85a85a98317cbb0b736d670bb1b628a5b4bf16d21d5b)
(br 162
(br 170
(ke 3 3 0xb526c5d8bf)
(ke 5 8 0x17ecd8ab1b64784595a2fd131854bd8b5b45b42b45fb16ad8678b512f2fc5b84bcad2ed67))
(ke 5 9 0x17e2f65db365644a8b69b613a2d49b09b1b62f65baf259d470b75542dd53))))
(br 91
(br 174
(ke 5 6 0x5fc255832f6b484e9b6a38b48aab0e2d2555674ec2fcbc8b3062d895a56716d5cd3f)
(br 74
(ke 5 7 0xb085ed475d41925a5612cea697363c2754709b266b79632a60bf58c635694ed55)
(br 44
(ke 5 7 0x17344cb38aa97e998515734bc17eb69894fc59c2fd554ec172b684e8b555547)
(ke 5 6 0x26c5c9732d2a382fd6d4fc5b5455c42d46d933276608b55c555))))
(br 182
(br 77
(ke 5 7 0x25e172ab94d14554c449710b25a8b495a16936cb912f2cd47)
(br 70
(ke 5 7 0x27e5f92f1a5555332a60e22e5451734fd710ad1722ce2cd472b20bb59d3f0c1a7e59caa9572fd5d)
(ke 5 7 0x1724f85c9562742444e88f2bc176b385591e5a84cc8714744c9795a195274a292f0b19762ac5cc8b4fcbf)))
(br 189
(br 77
(ke 5 11 0x55c2d41a44e97e2d46f8af61d3b554ad89daa65345152f04e9662d547)
(br 74
(ke 1 0 0x15d)
(br 151
(ke 0 0 0x0)
(br 162
(ke 3 4 0x1692e6ae95a2262fd55)
(ke 5 8 0x2262ce5f95d59cb88aaad20af55561155565632ba2aab496117f564ab97e9d947)))))
(ke 2 2 0x122b4955)))))))
(br 109
(br 96
(br 154
(br 170
(ke 5 7 0x284ab8312ae942bd8bf0bf0bf57caba721224188f0debd95716e2fd6f)
(br 210
(ke 5 7 0x2b69f93b28651c50c2853f5641f448ab650dcd0a1122ce98517b4f55f)
(ke 5 8 0x1570b92f2af85f9735642f2afaf254cacade5d42f2af95b574286ac8afaeaab8a395715b2a69f95d5cca1)))
(br 170
(ke 5 6 0x13eae9422dd470a14ed5f08f142142a395215213e2a4a150c55cbf)
(ke 5 7 0xbe82e57d5d4328d290a30a214215435a4574b72dd3f575851d442842a8617a614ab8852a4a1)))
(br 94
(br 186
(br 80
(ke 5 6 0x548a32a451a5e2ae9a859ca31352a5470a316f4d54305d8920c3534a30491fc95)
(ke 4 7 0x7a2ae534ce9122545b4b951c28c5da86b48a9))
(br 154
(ke 5 7 0x27455cb9089695792b657cac85cd3f061b96b7a9a15b61cb9aba5089c88910a28591)
(br 194
(ke 5 8 0x14254c4f4142bd89b284beadea69694bc2be2d2bdaba9d80ea5096e2a53f)
(ke 5 6 0x912457b2854d13d58416e50aba2862e40a35354328569))))
(br 92
(br 154
(br 156
(ke 4 5 0x15f5b5431435e4b9866d791756945fc50d9b6455b)
(br 46
(ke 5 6 0xba957624ba8baabedc8bc98928cc489d57451d752842a650c50d575d591)
(ke 4 7 0x28437d6d14237c5197351c55c2256f50d75)))
(br 194
(ke 5 5 0x1755149e8a99454bd632655d2ce4ca8a2bab0a765a58909d5b44889d1fd5f1732a53f)
(br 186
(br 162
(ke 5 6 0x5cdb52ce27a518af8a31432be548ea2863e8755690792a56d)
(ke 5 7 0x16d0df5a4b88b492a1572a44a95d4f49cada5ccb48a31692545f55d1695c547))
(ke 5 10 0x5745cc992ceaf8c896950c264b717d2a459cbc9435b46445d5142542544e96e12a5a5432da2a595))))
(br 97
(br 151
(ke 3 4 0x5e4b38a10a114e3a895)
(br 163
(ke 3 4 0x5f5ed5526c53895)
(ke 5 8 0x2aa56d5f4ec37cafaae2aab781c53b29c28a5553b2fc514514a6aae4eca10b0a7628495)))
(br 170
(ke 5 12 0xa115b21c40aae8b89517f2ae13a408954ec55d732fca983f89f50c276af96f2a65b947)
(br 80
(ke 5 7 0x2fa9a2e65d4a6a8a14520455c55d4d5ccbf07d0bea1848acea693d0245672a6b995f514b7)
(ke 5 9 0x5144a8a713f2ae17f5b54517f4d44a97e3c85384e97ebe89d8bf8a3286a69475b4b39531e4b7)))))))
(br 111
(br 100
(br 154
(ke 5 8 0x5b45d44fa86cf97514655c4fab62b617555d875ec2fcabaaa14217e2b65b4ad55d91)
(br 170
(ke 5 7 0x2864ec27689829d4328d7b2ba518a693a13a5784ed132a41d4a3aea4d83061ac8d15b57c1947f4ecbf)
(ke 5 9 0xbd94609b146bda86054ada4d84d8a926c4fa86ba89d89d9365184d9752844ecbf2142f6ae93129a4fd85)))
(br 96
(br 154
(br 170
(ke 4 6 0x44cbd93b29c5097b56429cad97e17e5ed57)
(ke 5 6 0x2b64fca1850aa613d5ecadaae14e11a509575642fc56ca10ab50c23456cbf5b45ecba96d4f55f))
(br 170
(br 95
(ke 4 4 0xab93915d1acaeaf69d8a9)
(br 84
(ke 4 4 0x15727614ea1a2614329c87)
(ke 5 8 0x44d7114313e508d6b4a862d25089eb122b2cc850d135c42f69eaba468b48b493d1b4a7)))
(ke 4 5 0x2862ea548eadc8a115f69451d7508d5a485)))
(br 97
(br 163
(br 84
(ke 4 5 0x5f4a2ace2cc2ae51851aea50955)
(ke 5 9 0x5ec51a6a3c811e519365c889122051a8a5691a1724e85ecaf9352b4a1))
(br 86
(ke 5 8 0x2bea2856d352ba15d4d57b067ad2614c8ab6af88993d5ed454ec226af811a278a3514bab225a553)
(ke 5 6 0x2b65ec59c28aaa936a98a2a7257c60d7b5545149a9729d828aab93b2a4a1)))
(br 95
(br 159
(ke 3 4 0x15aaf8a951456d35)
(br 157
(ke 5 7 0x2cc5c91a2a54509b5542cea28c295a5555f1391572a455ca10a32ae57456d5f2b535)
(ke 5 7 0xb91452a4aa862cad0ad26a09624c8d2b54556c28aad8ab2a517)))
(br 92
(ke 4 7 0x59d5b5149aa8e54cc589aa76152ada7a13551d75)
(br 89
(ke 4 3 0xa391a4f56744d552a53b)
(ke 5 8 0x14208d15f26a49ab64ec549354ec4ecb4a8e54c5b45149d9523229aab65189e93b2acad)))))))
(br 103
(br 157
(br 154
(ke 5 7 0xa72b65f82a55557c5ed594e456c57d3d1392f6aaaba14661cad8b899155457d3d0c156557)
(br 175
(br 162
(ke 4 6 0xb52ac8f12217e4c8549421325c89e89e90e59cad)
(ke 5 7 0x2c261d3d16a9c9674e4a904597eabaaa0a115660aba27a4282b56908557585))
(br 119
(br 162
(ke 5 7 0x166b397f645b10b34e56719127aab85f9395545545e59156ca9)
(ke 4 6 0x22cbf2723245ec9c9573055508508557585))
(br 189
(br 84
(ke 5 6 0xb18b355cb54f41ccb52fd912ce2d4a3226aa84e55727a2b5912aa4e42b57d59d45)
(ke 5 10 0x55cb4a7a2248996a16a518bf142325552c2163192aaaba1554e42ce55cb32b545))
(br 162
(ke 5 5 0x19f2fd9117f4f5552b65f4c8b32244644be97955d67)
(ke 5 7 0x2fa30222d632d53d17155c30cb52fc2ce5c55721c664b89461772fc5dd674e555))))))
(br 151
(br 90
(ke 5 8 0xb68b397d5ec22c5bc8b62d3d0a2b165d93957c28c5a4b08bdace468b6952a3829caf9165b553)
(br 66
(br 93
(ke 4 3 0x1592f454a9a2be598a12a545)
(ke 5 6 0x57c28a316af851ae6459525d4bd1820af204ad1522bd3d2a60f6a294d2857b))
(br 162
(br 92
(ke 4 4 0x1522e6b18b397b166bd95f58cbb)
(br 86
(ke 5 8 0x19115e23ca92847b07b24451af60ef59cb1811abdafab69762f614d24d8b0bb2455f)
(ke 4 5 0x62cbd942b9ace2f6b18f62e62ccbb)))
(ke 0 0 0x0))))
(br 163
(br 173
(br 81
(ke 5 6 0xa28a926a89adacfb2eaa9915ec2b4ef5dca29352842f29a95a1425a9860c6234af)
(ke 5 9 0x11316a19b44c5c85495a3db3e4788313511a0f2548bd0a158c8b0609422a42be4596a618bd8a913d4d4af))
(br 189
(br 53
(ke 5 9 0x26a2faaaa7a60860ace1865a8c34f45557f073186c89790e35b4b9861ace5182ce5f47f5b4af)
(br 158
(ke 5 7 0x2d4558a916614220d9f28c59896152b18598a9146618508418f62ccaf)
(ke 5 8 0x2bd6716716aba9912d25997d01eca95d55507f16d645790399660af5d461aaab98578c359ca3)))
(br 213
(ke 4 6 0xa92849aae65f4ad152b6a2655967)
(br 205
(ke 5 7 0xc1514b69552a5132c66087915e2f48b05bc3fada89854d3d22cb505688b2045e8ef0ab2a4a3)
(ke 4 7 0x91285134d45aade5742d569)))))
(br 137
(br 169
(ke 5 7 0xad1c659c245352b4a117a11a05195650a6a608a28a296f2acad96a156284a9)
(ke 4 4 0x5496f0f6b78aeb0e9a8568b507b2a545))
(br 171
(br 154
(ke 4 6 0x555774f48b644ac98762c5ed73024d8b6455b)
(ke 5 8 0xaa85dca35ec0bf2345fac66453d62ca917a458518bb8f6bd8c794556d6d))
(ke 5 10 0xaa91a30e9aab627a22cbf2b2a295362c6445557515954d772e6057a7aadade145152adace0ad2fd63))))))
(br 100
(br 154
(br 172
(ke 5 9 0x2b6b797b554a68bda8632eb98a6ada2e6baa662b62b6af87595f2b6b6a7e2864ecbf98b2e65ed57)
(br 137
(ke 5 8 0xa19752da5e4bda864ec6642fdb156d5516f51c2e69995b534a995f)
(br 95
(ke 4 5 0x1332aa4d933142ab85cd6d2b69f8ad9572ba5553b)
(br 74
(ke 5 8 0x5bd432be57c9f16a051655911435ed57143316644b9aa6ba955)
(ke 5 7 0x5cd570b9b2aad82b5552e5576449f0ab9475d57f14d17556cae95e4fca3)))))
(br 170
(br 157
(br 95
(br 78
(ke 4 4 0xb0aba1cc59d330a92ce57557)
(ke 5 9 0x2d258c2545a48d5ec2a457d99095614152abaf6c6828cc6b626757b23458ca90a957c6d0235835ed5d))
(ke 5 7 0x44d672feac83f9462c62b2778e22bc55d5f15f1913bd5b))
(br 153
(br 95
(ke 4 6 0xeb0bb3bc3595e30d7b08759cb68b7)
(br 74
(ke 4 4 0x2f6cf8bdb1e166b781eca90c32ecef)
(br 119
(ke 4 6 0x27c5d85095e2742855b56421d75)
(ke 5 6 0x10e17b234af2cc62d431475ec5b9664f82bd7b19150ca68548755d4a1))))
(br 166
(ke 5 6 0x2861de6c49d5ec9d2b231ebaa864a98506555751ca9)
(br 163
(br 74
(ke 5 7 0xeb2ea758b55bc1464dad25742ba4c860d8f67427c5484d8fe2d5755ec2d55b)
(ke 5 7 0x16f16926caba260b515e4dab65ec5987f07f2857f0ae9571bc9b13e2bca3))
(ke 5 9 0xaf98f2a61deb48b786555727d130baaee57c5d58f21c13e2bcb7a261524ab220ef5a4bdab228d43)))))
(br 194
(br 159
(ke 5 7 0x1612e65998b16a5f9731727595b5b42a6b495b0bb254ef0b49762ba9d856c9527c2fc4a9d62d55f)
(br 153
(ke 5 6 0x13ebaaf6b68b3ab60b353561077a9a5b5591751675b553)
(ke 5 8 0x5a4852ba1d6b68d2ac6978b6ae65f4b3ac6bd95b05baf62ed5f53457c3bcbd8bd8be9deb395f5753b)))
(br 186
(br 166
(ke 5 9 0xbcaf60955ed4315f0c79764f92a2a54300d5b52a44aaf610a30254adaea95d)
(br 153
(ke 5 9 0x2f635eb684aace17a2deb884aab25da8e4f98716d0a32f4af0ef5c56950cab8bdaa61523bd5b)
(br 161
(br 184
(ke 5 6 0x13e4297b32228c5a9af6d4c88ef0af1462d4ad0b573569)
(br 94
(ke 5 7 0x64426d7b15e27c5184a96a429912ec4daf62be5a8bd8eb3165187b5dca395f2a64f82d5472bd69)
(ke 5 7 0x1b57c56d5a4a38ef07b4bcafad24a8a916f2d22dab795f2ec4d96a2ee5b49f09796d1de6bd695edad)))
(br 77
(ke 5 6 0xb55a42142dd9d0fab08ad8b32546f4718752045e8b55a56d)
(ke 5 7 0x2a4b328c4f85992a152508afab619d2f2b682bca359d7b)))))
(br 202
(br 182
(ke 5 11 0xc11672fd3f19155c50d5b0ae8b2ac8e29574cc26d5305a59d2cc0b2b49362b5472140b22a4852bab094d)
(br 161
(ke 3 3 0x23a59d4d17356495)
(br 189
(ke 3 3 0xae94d56cb4a7653567)
(ke 5 7 0x276ae95d2765f9de2a4850bf34aa68a385ccad9dea68a6ad21834fca38ef57495))))
(br 74
(br 90
(ke 0 0 0x0)
(ke 5 9 0x15b1314ec5ec5ec51ae656d7f2be56cb997b604ae8cd897af6286b997f17b62d695341692f4518a953561))
(ke 5 9 0x58cab8a7026d472cc4da5e35a899b550d611432b415244c5852f16957d430b34fdc50c159d6d)))))))
(br 67
(ke 5 7 0x1675c56950cb195563cbb8aaace99857939554ae9693bd3b1430ab2d29dabe27657d57)
(br 137
(ke 5 6 0x2ac5785a9522bd552344ecb70a395e9a8479552d22dd5f)
(br 158
(ke 5 8 0x5d4aa91ab489fb0a36824d574d4b18c388d15757c15ebdaaa5a55d13510a554a9)
(br 186
(ke 3 2 0xa31f48f28cab)
(br 172
(ke 4 6 0x2665c44298532e518b9a662fe57d7b2ae24d35)
(ke 5 8 0x2f6a393b2249c95b0af5ec9dace2a65549fb0a0da5a935)))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cube3_ : ClosedState 279 (0x20010401b00080000000000000000000000000000, 0x1086e002400400000000000000000000000000000) :=
(br 170
(br 106
(br 144
(br 202
(ke 4 5 0x55cc95dca38a3ade5cc2bc5d84a96e26d8f)
(ke 5 8 0x59ae25dca393e30e2f25657b2bcaf96f0bc8e32bc4789f5edc1136c78af8ba97b51cb882449b63dab))
(ke 4 4 0x12a36caf26cdb5ec36d9115f14563d59))
(br 74
(br 104
(ke 5 7 0xdb0b75bc2f6ceb1e57cb7b322de5dd91484182ccab2538c115e2ac28cb516e24caf15228c5b8ab6ad75)
(br 112
(ke 4 5 0x34cb7b1e35d752d435c34d6f2dc5bcc9)
(br 100
(ke 5 8 0x5d4a3b56afaea5dd2130e06730ec78ef5ec63c5ed212eaab8509931bb2dd6f)
(ke 5 6 0x28eb7b1e2dd750bb4845d5590eb63c8f13e5bd7b0abaf65bcdb))))
(br 90
(br 158
(ke 3 3 0x34d7b1895d43056f)
(br 200
(ke 4 5 0x68aea5bc579921a2c7868abe5bd21)
(br 144
(ke 5 7 0xe32ee5d94e31e5bc9b32457cd309b35c5bc51cab0b70b72acaf0ab57cd1)
(ke 4 4 0x18f2ded58c79923048f15e324a3))))
(br 112
(ke 0 0 0x0)
(br 96
(ke 4 5 0x1995b5211215ec36c6fac633236d6f)
(ke 5 9 0x1d5212f69089094e648b309b2dc2426494631e58cb78a32ec324d70a71762dcdb))))))
(br 175
(br 162
(ke 5 9 0x2ea2b26a83c9911c21aa6996e2dcba96a2342d49513a2a4569a23225c4b9)
(br 106
(ke 5 8 0x2da5c95a2d5213663b8b69752e493097176908b929a4d89f3244854718d16a59cba84da425b959)
(br 186
(br 213
(ke 5 8 0x6997a152688c10b19762424d8509d6648ad0bb0bb3243d97626cb70b725c4f8931b32acb5)
(ke 4 6 0x3666b8e11a516a608cdb1e9e8558bb16a56cb9))
(ke 5 8 0x27a0eec4b562e56d2d49e959714172664bb254608b50ab344b705b97a9e85b85a8bb325910b559d65))))
(br 195
(br 106
(br 172
(ke 3 3 0x25dc10af5cc5ec77)
(br 166
(ke 3 3 0x18d2f5211213243257b)
(ke 5 7 0x569764d8e3634db5ed95484654db584192908b55d436cb697b59c36d5b0649722d557)))
(br 202
(br 90
(ke 4 5 0x9e97563d5759cb7855a42b08698d158c484c9)
(ke 5 7 0x2ce4f4b897508d5b4c11212345858d3225d4953445bcba88517524259d610855b4c9))
(br 210
(ke 3 5 0x18f4f4b556ca6959)
(br 90
(ke 5 7 0x25ee2936c78a31c54bcb3ada1775845858f2b6ba863c66d616d41576d58f6253d)
(ke 5 7 0x11e6d946324225911946446490a17755c324abb1e1c23454d19d5649504d8c955cad)))))
(br 185
(br 109
(br 106
(ke 3 3 0x156514952dc2ecb9)
(ke 5 7 0x17a5e94eb18a29729785349505197a14e32a51992b2a7e060b2a32ab29452556f0b68c96549d))
(br 117
(ke 5 7 0x4fcc784a8bd095325210bd12a2d5ad33263d6f5d463d59)
(br 93
(br 100
(ke 5 6 0x2c64bc2f5671615d4951aa5d43fac62bd7b5345d5590b52f628d65)
(ke 4 6 0x1aeba863c951e4b712f564d509796e564c1))
(br 61
(ke 5 7 0xb72ee689472b2354b096512f5bc5bca3ace564af01fca74bc1fcb758d7b)
(ke 5 9 0x51c2bd2f057946c7857ade147584978ca97516e688d55356f09796eb2897897a8aac85b9914fcab)))))
(br 106
(br 172
(ke 2 2 0x5ecc6945)
(br 176
(ke 5 6 0x5bd2f2d4bd8275812de908b8b1a16a10a9089534665575)
(ke 5 7 0x950792b5451b61775157b25e5c4ba92e2ea5690e979366344bd7b09d36d6d58c4fcb794516f5d55b)))
(br 94
(br 178
(ke 5 6 0x15b21448ac66358f31a192758db5bc59c192e5ade58cb51af0c95bd75)
(ke 5 7 0xb1a7a27ad282de9eac61922e42e4b90c26490a1b644ac2ba959))
(br 90
(br 178
(ke 5 5 0x324b3a7e5d4951a616e68ac61a2396649671892dd6f)
(br 176
(ke 5 6 0xaf25eb69632f6c78b772cc49475bc5d4b892134c0f616e97ac65ecd1)
(ke 4 5 0xd15b4a297556c5d428a569a232563)))
(br 86
(ke 3 4 0x46a8a254698c9)
(ke 5 10 0xd3090ac23026bc9798f4857517513ab78ba85dadeb2959254c90ba8558a3594594b71612bcac945254d1)))))))))

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H1_R2_H1_R1.H1 := by
  intro c hex hav
  obtain ⟨s, hm, hr, hb⟩ := hex
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact cube0_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube1_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube2_ c (not_goal hav) (factMask hr) (factMask hb)
  · exact cube3_ c (not_goal hav) (factMask hr) (factMask hb)
