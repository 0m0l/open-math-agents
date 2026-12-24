import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Branching certificate for `Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H2`. The lane checker on `Nat` bitmasks and its soundness proof are
adapted from the merged `Green14.W_3_15` certificates by Michael Siebert. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2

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
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let u16 := Nat.lor (Nat.land u8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 u8))
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let r := Nat.lor (Nat.land t16 (shR1 M d16 b)) (Nat.land u16 (shR1 M d16 u))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u (Nat.lor m8 (shL1 M d16 r))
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
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 s.1) M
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
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 139 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 17 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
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
def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 560 z.size))
    let off0 := Nat.shiftLeft 560 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 560 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 560 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3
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
lemma reject3_sound {N : Nat} (hN : N ≤ 279) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 N g r0 r1 r2 r3 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject3 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (560 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 560 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 560 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 560 (g + 2)))
  have ha0 : Bit active0 (560 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (560 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (560 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (560 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (560 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (560 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 560 := lt_of_lt_of_le (by simpa using hx512 : x < 512) (by decide)
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_512 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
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


lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 279 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 279 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 279 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 279 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 279 s :=
  branch p h1 h2

/-- Closed for colourings with the prescribed cells `l` whose first `m` reflected pairs disagree. -/
def ClosedP (m : Nat) (l : List (Nat × Bool)) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal 279 c → (∀ q ∈ l, c q.1 = q.2) →
    (∀ j : Nat, j < m → c (128 + j) ≠ c (150 - j)) →
    Fact 279 c true 0 s.1 → Fact 279 c false 0 s.2 → False
lemma up {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (h : ClosedState 279 s) : ClosedP m l s :=
  fun c hn _ _ fr fb => h c hn fr fb
lemma vacT {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (hq : (p, true) ∈ l := by decide) (hp : p < 279 := by decide)
    (hb : s.2.testBit p = true := by decide +kernel) : ClosedP m l s := by
  intro c _ hl _ _ fb
  have h1 : c p = true := hl _ hq
  have h2 : c p = false := fb p hp (by simpa [AtBit, Bit] using hb)
  simp [h1] at h2
lemma vacF {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (hq : (p, false) ∈ l := by decide) (hp : p < 279 := by decide)
    (hb : s.1.testBit p = true := by decide +kernel) : ClosedP m l s := by
  intro c _ hl _ fr _
  have h1 : c p = false := hl _ hq
  have h2 : c p = true := fr p hp (by simpa [AtBit, Bit] using hb)
  simp [h1] at h2
lemma one_bit {p x : Nat} (h : Bit (Nat.shiftLeft 1 p) x) : x = p := by
  obtain ⟨hle, hb1⟩ := bit_up.mp h
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  omega
lemma fact_bit {c : Nat → Bool} {v : Bool} {a p : Nat} (ha : Fact 279 c v 0 a) (hp : c p = v) :
    Fact 279 c v 0 (Nat.lor a (Nat.shiftLeft 1 p)) := by
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact ha x hx h
  · have hxp : x = p := one_bit (by simpa using h)
    rw [hxp]; exact hp
lemma pb {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (j : Nat)
    (h1 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 (128 + j)), Nat.lor s.2 (Nat.shiftLeft 1 (150 - j))))
    (h2 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 (150 - j)), Nat.lor s.2 (Nat.shiftLeft 1 (128 + j))))
    (hj : j < m := by decide) : ClosedP m l s := by
  intro c hn hq hne fr fb
  have hd := hne j hj
  cases hl : c (128 + j) with
  | true =>
    have hr : c (150 - j) = false := by cases hr : c (150 - j) <;> simp_all
    exact h1 c hn hq hne (fact_bit fr hl) (fact_bit fb hr)
  | false =>
    have hr : c (150 - j) = true := by cases hr : c (150 - j) <;> simp_all
    exact h2 c hn hq hne (fact_bit fr hr) (fact_bit fb hl)
lemma brp {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedP m l (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) : ClosedP m l s := by
  intro c hn hq hne fr fb
  cases hl : c p with
  | true => exact h1 c hn hq hne (fact_bit fr hl) fb
  | false => exact h2 c hn hq hne fr (fact_bit fb hl)
lemma fact_zero {c : Nat → Bool} {v : Bool} : Fact 279 c v 0 0 := by
  intro x _ h
  simp [AtBit, Bit] at h
lemma not_goal {c : Nat → Bool}
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal 279 c := by
  rintro ⟨b, a, d, hd, hbd, hap⟩
  refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
  cases b <;> simp at ht <;> omega

/-- Root state for a red first agreement at pair `k` with `c 128` red. -/
def rootT (k : Nat) : Nat × Nat :=
  (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 (128 + k))) (Nat.shiftLeft 1 (150 - k)),
    Nat.lor 0 (Nat.shiftLeft 1 150))
/-- Root state for a blue first agreement at pair `k` with `c 128` red. -/
def rootF (k : Nat) : Nat × Nat :=
  (Nat.lor 0 (Nat.shiftLeft 1 128),
    Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 150)) (Nat.shiftLeft 1 (128 + k))) (Nat.shiftLeft 1 (150 - k)))
lemma right_blue {c : Nat → Bool} {k : Nat} (hk : 0 < k) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) : c 150 = false := by
  have h := hne 0 hk
  simp only [Nat.add_zero, Nat.sub_zero, h0] at h
  cases hr : c 150 <;> simp_all
lemma useT {k : Nat} {l : List (Nat × Bool)} (hk : 0 < k) (hcl : ClosedP k l (rootT k)) {c : Nat → Bool}
    (hq : ∀ q ∈ l, c q.1 = q.2)
    (hl : c (128 + k) = true) (hs : c (128 + k) = c (150 - k)) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) (hn : ¬ Goal 279 c) : False := by
  have f1 : Fact 279 c true 0 (rootT k).1 := by
    dsimp only [rootT]
    exact fact_bit (fact_bit (fact_bit fact_zero h0) hl) (hs ▸ hl)
  have f2 : Fact 279 c false 0 (rootT k).2 := by
    dsimp only [rootT]
    exact fact_bit fact_zero (right_blue hk h0 hne)
  exact hcl c hn hq hne f1 f2
lemma useF {k : Nat} {l : List (Nat × Bool)} (hk : 0 < k) (hcl : ClosedP k l (rootF k)) {c : Nat → Bool}
    (hq : ∀ q ∈ l, c q.1 = q.2)
    (hl : c (128 + k) = false) (hs : c (128 + k) = c (150 - k)) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) (hn : ¬ Goal 279 c) : False := by
  have f1 : Fact 279 c true 0 (rootF k).1 := by
    dsimp only [rootF]
    exact fact_bit fact_zero h0
  have f2 : Fact 279 c false 0 (rootF k).2 := by
    dsimp only [rootF]
    exact fact_bit (fact_bit (fact_bit fact_zero (right_blue hk h0 hne)) hl) (hs ▸ hl)
  exact hcl c hn hq hne f1 f2

set_option maxHeartbeats 0 in
theorem cubeAll :
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, true), (110, false)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, true), (110, false), (135, false)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, true), (105, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, true), (119, false), (113, false), (117, true)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, false), (103, true), (163, false), (171, false), (131, false), (115, false), (179, false), (99, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, true), (119, false), (113, true)] (rootT 1) :=
  ⟨(brp 145
(vacF 145)
(brp 133
(vacF 133)
(brp 121
(vacF 121)
(brp 115
(vacF 115)
(brp 157
(vacF 157)
(brp 151
(brp 100
(vacF 100)
(brp 112
(vacF 112)
(brp 124
(vacF 124)
(brp 118
(vacF 118)
(brp 136
(brp 110
(vacF 110)
(up
(br 114
(br 155
(br 97
(k 9 15 0x4a4c55a54b0b797b32eb4a8211a2de43a9205392e2d58d37e1613329a8dfa720c55a5295f44a49aaca0d963415ac6aca5f462ccaaca674ca97d5ec33a5f49917d2a50f45434ac19951395f585066bba6b4295b960d612acc6897654be8c3855b2ab2ad2a881322acdf21eb285f5392a22ca5dd3529c5456f0a7366b4a4a5949c82fac59612eab49de1255a48aaa21a16753560d4b0baaf63165d460d613529a8538d11652943445998331a29c975dc1a9494ba8b760cc68ef2a20d7b1ac5acab4a82b1862818d65d2955c294de8cd18d2ee5bc6a466af65485997719519ab498aa48be9695456526a898a484557d1af3429a9410be9834545f585545632ee18525c1515f4669d28aac20a52a40cbb32bba96a4860d7d4d408d334bea2a0beb46c58c56155159454414e9299a2f6868d48cd12ebe85f5510539dd63c376cbafa9297a2a21512958b0a3b66b08b105f8975ed776556953c1572c6778c698a5448d15118a66862cb19a35452504e49912262a1a24a65c067ca75f5a3053b2e9292e62865d252fa634ef5dc2eeb284a58b23431a2c5950b7b1632abaa52cb8ca8ca8b52cc4b85952917ad98cab4a11a2d45ccbbb4a5bc674d28ab16a1b92eece97d32a2f49765d253144942c6559956346ccb1835b16be865c7f1765e9de0cd6541a467452d656ecab19d2f5515a559)
(k 9 15 0x6748d5a4868b794712538cb7037cca9aa305655442ac5e8be98d14712e5b9be6285f4b49593043044b8fd1aa1a2559be2ec5e85a4fd1394342b23197a07e9c62ec8704b8435695655f07eaa2ca8c62a222a7493960cd50869822f42be48a2a5597e0304a12bce314e0a8aca4d4af95a524b48872a2c58ca983284fd0af969504aca1a2f4bf07d21a2c4609be2ca2ca4d5ad1352b25a4bd0af97e8695652a9e0bd5a42ad4f05e8b328e2948d1561422aca754416953ca091a0a153cab57c5040d114eb4a825b8a88b485baca688a88a55042a2468a895f2ac1ab2deb48e65ba4aac8a88292628a93042d23a551454ab53cbf024aaf9292cc5391a284ac89485cd69504295511650ce967316b4a5221aafab25b82f657d69504a885289291a2a54f16911a1655a5510c6b0a31ab496eac9566f99a0a153c688156a8ace4d45094e18a1652ad492c256416932a55adea8832a6aa92564b51652ea5f4294b110d564a49a22ca4d48682acc117a62a9e5f8b28b301832fd8529459a727e8614b2a925655f26a05f4c50c52fd8519a0c52b2468fd19ab4aca4d4b137d13))
(br 135
(br 102
(k 9 14 0x102678bb96e94a4a57d610ca99ede8cb2dd61694cb95f5a4ac832e5ecaf84a4c52be5ed775a435a5a57b5652552c0be9691422c59529d59062d9558c29c5bab292a860c596eb08b08598cb19eafaee1430b72ce5ed8b1a55856958c5ecbb9851bd19e5dd972deaca82524254c2816ed296934462c29da31bea5a52053956a1a6206956f2340c365cc398d2ad694c423430d7d564166345291c6bba9210230cb08cba62177204619490d198b5bd312c24a8b1855a621aa585777342ee548478b35ecafb0a1bd584c28c59312ee38c55a9258c634e919730a18d2dc5398715f5dd8b5a4ad50565053b3256468925041ccb95f0658bf1862ccd55dd690558518ab14e30d6f19d316cb91aaca4aa5823d611610bbb7a6854b053b3e30d6f6a432ea5865c732f6c5865853a96b78b7814e61966d08a90a70b32dcd135ab0ad20bb9025a58d062d67326b48c5aea2dd9717737a34a635310c31b959c538b71b96ecc9ad2b7ab2a083997715709d14ab9b2a28237d5f02347302356f4c459b4e6548730c196af97518608d34e5390752c3446186193a17e30c5b90e14a284989beb79562d61a729cbbaca18b594b58c32accf5256d)
(br 117
(k 9 15 0x8d2b2ce8a49435f56534416d564b1957654af9831410ab93a5f85b49d2b56f1952be08f2b459932b08469912daa09512925649d0b6a8256426543132544ac9412348f163292564544acb2a57c9d5bc0b1b2aa095f1fc187674b6abe13a2b5955bc2345689d60d611494a4cb1825b82da544872b29285f8e304594108b2ae3197eb79b24a42fc1752daa09511432624eade5b8972526597a0b71523e96d0c59674945dcb3a825682c29a96a1ad544a1a4a17e1dc0c622cbf2dc372b697d59d415bc52415f21d8b1422dab3a82054a965657718b55ca1a4a71816a3eaca9499e18b5bc2cc5f93a10e2648f0bf2da26ac38b696e3166544e847adaaba920b091eab823c872eeb68970c593a10eb7a6a0569022745b57721c4b952a585b5632ce08f58cbb8bdaceb08a58584c5b1a2ced582b48716ec1ac64e85685f88f60c4c82745497e17d292635352ce5b4ad21d6f5045bc10ec589959c2ceb096d08708d1ac5b46b56f14a5fb1640821c4c9952b46742b56d5bc21c6544c95abe91e2ce17d584b3ac65642c6c39972ae59d8b0a95b49d544c3)
(br 152
(k 9 15 0x59d63019657b1ab1a862d6a48ba82a4df5b54b029d752ae56414e5e8b6b06a5865487524c305b4bf21cca9be2961752ca4d56350426acba9653829d6321cc305bac62cc5a4a4967163292b295a14e2ccb385bac61632d2a096b18656ada678504a5ada053a925f9fa2dcdf2ad8b0c5a822dc528870b709a90e26a15a2a4a56341a524452a82b69026785e9651656746542742adc319e2f447a82b68a48b294914361cb59951655058d0c19592ee2eecf9635056d294cb0fd1490a498207f29ccb17eb68a49fa5585b816d504a5524a595613529ccb18a4e9be2ea372b6816b4d458b72478694a72ad49296029c7d15ac6aca2f416329253aea5a4fd05b8bd10e5f85484ea92568a5854a921b9364c4ac653adaa0986b786e4c306185aad6a4861814e23d8930da352d7506596e3140c30d2986c6ade4685a9872b549595290cf17e21c595432b219ea481b36456b21c32eb59575245acb182ad6d61d43296538678ba8558cf5bc33d57524ac829ca51752da33c8752cdf09d1672ac09aaea5b4a70bf244bd36413a16d61cb3ac6559960c69632b56517a2ea5a41a43c95a2f45a4a95b4cf504e3)
(k 9 15 0x4991a0ab0b48fa5dc4689d15d971070b51425b8fe29ccb0c11433545dc9d0a196d5ac929412f45b4a08a705b54b5dd25234e3050ca8ac6be8b316b2822d45097d17d2da544871663e8718b32f4cf0bea2a6842ac5e98305399762c5595211e2acc55a416629d971995dc322ca8bd0c51aa67aae9a8b783125a5832ee59821d7714ec5a9659d4105f597052ba6ca98f62c60cd559cab860db719562c62adeb48234a90ca97d35a60c62adeb4a2aa884e834e5acc123c4e90e197684b585a4a75bcab19ea48be8c68d0ba659467b1613233ccaac231631667829d8b0abad6294a90ce97d62cb09328a854b0a01fcb294e55b161ad0a96e56d5f45f4b69ad585695442cc478b096d062ac25452529cbba9617d62cb0967053b4e372b3ada17d2ca584b317d59d770b69512eab399e17517b2dabeace0472f6b398762c63461d6d585695056305bd6d4942eeb78b7ad218525c31659cb7ad2b691a2dd4108d17713ab6a9216f32eb68be8ab9a75b58b0bd2da504beb0a32a16e6a811ab6ace558dc85bb6e62d6f5a551564c3))))
(br 160
(br 117
(k 8 13 0xb72ce678a196732c688618b705bb0e41d8d1fa0fa16361cb398634467afa478655992d22f458cb49955f432c598c59432042c65b861cc319ebe91ede85b8c319e13292b1ab082647495e0ad1872be65ac65b93a0408ad5bcb70a19632ee51c13a2c9490f2b797d2dd6d14b0b395a478ac8bd95f5a415ab391e0a8a8ecd84e48757c51c3ba9671ada67838c47ada6694230e176588c302d4548b11a32da56ac6d396733c0c19672dab196e658b19a24e8928b117a5b4122c485eaf607317a59adab485f45eb560b75ec7793560c33d8d2dab1ac24b81a75b4c5b0633d4b0cf59c4c40872b56562cb39952ee41c5bb1659c98ada2ce0b115a59c8730c6782146199a3f4b723d6f01895b58b60c3163a46c97a31661adea58b685ecb762cb3aa24e807ea9643aee1775b5672f45885b53930e5a457cc58c595f5456f2ce5b9c60b719eb285885b4c5b06618cf52c2dc678bd2ce0469a2c58bd5b569584bf)
(br 152
(k 9 16 0x19e30d650618cf52c5a5635b421c6185282dd692b42bc4395267a1a2c61692b2c68618cf0c319e3658d46d650c33f416e6585b99e18533c79067ad254a1a5a8162b699a0654dcadeb48292c19228dada0b4b2aaca1a0a95b4bd32c58c316a596315917b362b490202a57528c2a448b1a5a54b2c6718ac8b4a963125a56346d6d0b19522862dcccab216e2eeca860dad08715edc9775b417732ea1ab2c6ad28699e5085b45b433d4f435691731875ac2dd5916553d1b16917505494a5ccbd8fd634364bd8fd2d2c1adaa58bd82dd59152868524ac8678b1186655690c323def17b31a34a6dd692945dada4d40c35b54b3f56f2fc52430e51c8b16359cc3059ca730cd9034ad396730ec58dc8cf5bcd90c3196c483065799658c65cc3ae659cb18e62b26557b62c33462c61b1e19a6f832e618df1cc16ec199643adeb482956f0c4ade60d63052ade08b364c4ac6d398732e32e2f6b58e399734eb7a928d82c6c194a658c31621b25e9de1b230cfd1491b21913165ed590c3525a51975a48d062d9b5a472c30d83052ba2d38cd9a7634d0a9219630d892a54b5b42da5482dc54a8e0a951d6d02a4af51d95163635690b69855a430a19ab6ad2cb82bd4316ec6ab28683aa17e32c71a923658d5b461cc686c9890cb19ed3aeab1a6a0c39975bcc329e0b72bd3f0cf196364538cd0ad16d3658716eb18668669620b7b16cb98763569594ab)
(br 102
(k 9 14 0x5294eb684382a56d29ccb05b47b2c4df05cd6330a0a3b2e5ccaf95215e5bd952fa29d7710aa1ad232a2c6a1ab2868bb94b1856a42b4bb8b7a8e5cca785bcb9aee29c42a1ab4851cdc98d10a5bd6914b2faa8ab21a152cb48bd8a55bd495b4cf06faca5d4538544a1ad22a4cf0b72865eca88679672a4538214b096e59c53ad2b18539510b4b2e18d5a5432a23f8b489530a2d29291a091166204850cf27eb096eac8196c694b294508b19666e45445458515133d590b319e29c5b94b5242ce6585094a147284b390d0cb6345896110a3f966294a7059ac25b829d6f2fa2de5f56708314e8685096714e5285cd4707f16e429666f8428a9054a1a5bd4714e0a762cb196e67ad2b69562ca5d459ccf0568c35a45942945e8cf5a57b1692de59432ab4a1aafaee0b719ebd82dd8d2eaaf8c6aa2ac8b38c6977564a48508d50a929657d0d5a42a2ac8bb8c316ea481fc5dae617a60cc35a4b31672ee2ee59da91672eeac8bba922ee1865dd675a4cf5b4bf)
(br 97
(k 9 14 0x5f56565c8733c2cc5b8b39733162dc655615a42ceb999eb184c8b719e04799ea59deac832e53a960c38793f49a81e5a71fca758c5b428e12253ada59b0a1de29c4346fada58c2ce51d6d29614ec694a0548a55b5470588a51223f43163f91ab694e59ad207d2441512cd6d16d435470b1ada21a58ca959ccf2ac4340bd59c5baf6b68539672b22f42a2c59675b5690434b3adac1859c9d2f5770438bd1fc0b115a1e48724c2d2a881b26a89d5dd4b60d6d2cc21cac85dd8b16659d6d1692f61512cec588f166b695a0a95b50d33cbf1a71851328692510d2d25dcb72a217b1c4c2829cc199752c07f3448d12228e4e8a25982dd7b30e5cd475a45493917752d0d0868d52eab48b13422d2c497759d6d0bea6a5445e8bd9511f4b390d16d16d4345b54b10d1d28daee10d5ec4353917d346a8b0a0ab2342f5510bf3f43f4b6854a1ac4ad2a78b68c1b1259c17660d612ce29c59cb75dc356b397318d58461cb3ada14e6550d5a40a92a23eb5e2dab38478a7434cf58c97)
(k 9 12 0xbd019ea5b2ea1825c5088d156b496ebe95105a8fa07d33d7d5942c667851cab2be4685594b0cf156b4a861966241a2624af9bec78972be2ac439960971644397733d690625672f6c2a725ba1a17e1aa2f57719e05b94a868d51aa658bd162162689560a5162468bd2fc19e2fd7b02adbb33c5da1a2de25ca399650ad218b5ec5dcc28af94b5a462d9f65d3905f97b64c2ac5f8bd5a45ec5a4529964885a45599635467942a8ada167156688434b105a4fd4e4176b49d26a97e0e221c234ab32c35416b1f57d05a4acb86b69c65086a8bd2d4558b38b69770d132eaf84b952b48548b6abe9ca1a6785e82ad932ead686c8e92d21d250dbd59437c0daad2ba9652fcd53f417e678bf156b49be2ac67a723642d25f9c6b3864cab19338d430569222fc7e87e8c79935a4e30b4b4219e2ed9746ca15b434430a9c94b0ab5a4bf0156b490a52cbf16a6f8b69630b5b0a19767cbd9775b5390578bf5b46a4b680f2568fe2a5955dd6933d0d2954f)))))
(br 165
(br 85
(k 9 15 0x2d2cb8c506798ad1810e468c55a4678468c541d2505a4c138c688cb12e22ac38cf05497a59486861ccb9695442bc5f8a72d2468cb9873bc684b4952b68af9651990a71b2d0ada14e5b4cf4d4a553c0c52a253b4e3062bc3bc5790e25c62c17cbe991594b095129d870c532e29ca38e68e6853b7ea48cba4ad085f49d0beb12c39510a737e0a71b46cb0e9c85f5a732e92a2a0df08914ec590d21c6fa4acb9475a56d0cb90e5a46786792e2ca5b4a483156d2c2cf8d90c5316b494ea78146be8b531453cc580dab694e2bc8d053b2e51cef0cf0d913a5394731515062c86a9e086b1e5387790e92b2e51d69564c305458d61c5a42d2438df19e29d510b48cf65cc3a92a78b490729e0a753cc68a197b20eb285a59717f31683a4a4685781a2cbad2634a7057a4a8398aac814e31683b06b4999018653b2e41ca3ad2a88454234cf8b498acb94e51c2fe5ecc5a4a83ab208d1661422ccc58c529d9730e1a283a92b699a0124fd29c29c66b2e0779162b266adaa3986087021c5398277ada3f49ab2e029599312b69523f417b664a94d54737c1893045f8cd067c4690e2458928e39a1b2e38a48ef1b233462b3ec194e3aa37e3358319951cc35b5870cb98934260d7553d31)
(k 9 15 0x2ca5394713f68c0df10e2f56965c2fa67aee928678354cf2bd4f0b295733c2fab2aee5a410e2bd69094977594beb0e16524a6293525d630a395e1772bc0408da4b9775f4cf3140c5ad243b2e51c13a92aee77ab2618be82b247a9234661d295940c319e47afa0c32bc5f4cf06195ec3ade9a8658af057aee55c4b9861435bc9485659717d2b2ab91e67a4a758538bd0c343429cb7a6a9882cd770c1aee5a455ca896d2d252a9e2a25a46f85dcacabe5445a56d494cd06f91a2f62d4b4855cb49c652a9e16d29c306baa9e0874d42ea5a4e30c790e949fa6fa62094b060c621d6f344eb2c416ac38564a88b48fd16ad596d18c294989262da5858353c048b4a62ab2107152478b333425c438b33ad252f407597d25da70d55dc0ad684b2b16aba9e34415a478ac8a90c529eb499a9299e0c53162de6793116d564a798a3f47585a8fd22c18a6254f0c568d510c19895b43ad594949769c1aa5f4bd30633c332b686a8c51834345ec62a52b487784a4c56ac5b4ce8c55bd59495771612ee1d6047b027582b4e918a4354f60c5ec334eb4a56504b9fa1cb26262d6f3ac5449897a2c25f4435771391b28a85ed393720ee3156f0cd46d3160d6d61c62c1313f49379c26235b7e5bc0c5565251775952906b04b98a62ca70565732da62b7e346b797a29e4c4494bd0b298a6689884088f3143358b5b4cf55cc32fc2624385392515f37ccd06f90d2bcc502da53a623358716f05f8a75bccd49410e658294b68cd38ca70b693538c8d97d2fd4f2f457c177306b69752fc6f838c631152eec195ea785f8438af8b6ab2544bf494524a88a337ccd3540b499a15234e66a62b69be262564564cd0a918a564669515f41a760c6246f8c565d390cc9a7183695a106f9c624c37ca318acba9232ea8ada0af0df38d6d1972eebea6aa78ac85a4ac9d63342ae7591eb78cb9590bf96d5a4cd3552533ca1))
(k 9 14 0x20e17b434b6ace5dcb58312654c35f432a56aca2ca7e90d061b7eb6aae25219565467b1a86816ed9b22b2a621aa898eb0d10c519632a86b4a5b8d596f17a33ceb49489ac20c5435594fc17d684b2b0e2f631492ace06563c1aac7b0a5dc18ab0a4a31e6958f14a6b4be9de2c25dd7b454b697a2d6594494b296d2c45ad611252ca5b4628594a918a86aee6783bcbd2da3f46ec6f96d61d390c51993f4da90d4c42aec78ccb426d4435ab495e5043b565f44353116d3566d5255dc2a47796d5859553c53cbb8628eb1954c4a795a0ca96ed297b33432ac3977089089685570c19a20c518637d836c43065f5b961d6f17753d6d0b7ada043b0e6a85397730d83113262559faa48b382f56f14a3982bdc3176928529be3160af1acd5053b2a5ecbe8d888f2245295e3f5835bc654d9aae618494ab17a0ab23459cb78abada5e9862d60e18bb6556d6e4654b6b1a66ab22c22f467816d62ca4b72b785bd6d0c5ade55d95584c33ac1075942dec598718a5395637c2dec38b096f55cc344c15a3f4d51562da14a5e83359517a6a85b56714e5590a061c813359535a1b518666afa0bd654d6adab0a9ea88b59252ee1a51524356133ab498d494ac855d6d524494c599d31a5f5513342d2a495104b8b69652cd493441425ecb28b35249a816d5a5870b355d4927e589be8984e4a496275875867b4607eaa2c28be96d10d21c38cdf5a42fa5b56914a2d266a2a3ad8717b0da8d99ab17a434af49569021a6897d2c46a95e1fa434a54e5770588bd2bc55833455ad22f66acc0ab28a86ad691fa29475a721faa8acea78b48654d19774e50d05f8bb9d105a47d635955954926a8982fa32d7710d0cf196cb9655a4af05249c97e37cfd21a52a9e0b797d23d49067b1a948fd0a79495f4b096f04799e2cd574d4eb2d55f)))))
(br 116
(br 138
(k 9 15 0xcd18665418666ab22e25445682ad7b0c3544cd53c3346a8c72d231a0df6353f0bdafaa7ab21d653d3505b8af18eac83646396e75a7a05e46fb1a668494cd5446ac5c4c2a4a0b52e4579be9eab20669bea884e82e24e8635ec5a9be9e817b18cdf4f4b13ac54415aa89252ac354564df15127466afaa797eaf817137ccd09a96e2ec18b6356517132a9a8c0a7a6185845d96e66aae0be9572d26f9860b89832345598618655cb49be66aa2b18b18ca9651a932abead20cd11ab88628c70bdb465846b4c097d31cb499a55858463afa07f2ac2ada32c231ccd30d510364ab1862bd6302fcd518e5c8b88c197123415765cdf1f4c35f53553d3713f1432d216a2be6fa7a0be996a882645597b2a2658a89be9e972b182c64e88d1be2b5512be55c16aca9510c2b2aab86cabe9e86596275816e65af20578cb5ac5ab1a31c2ac638b19693557d0cc95616e31cb50c7494cd50c32c5b89d0b91aa458af0bd99a2945bc8b3125b95f1715ecab93a0b732d6315e9284d9972be02c8c766445ade58cab065d6f2c6cc8b79635c4b737d3d0658ab2e42fa579aaa8ab20b796e1632de5b9beac93f032cb2ac631cac96a032c63b1aac863aca55ad6a1a628785844e93229ec194709d31c196b18b88635715e492ab20544bf33425c31d5f2e257afaa79aa26a54416a5799a18e18ebc92556418718eb299a19a3bc4dcaf0cb25c63afaa78c39592d20c75f54f4c4ab0af0b2a9e58d512621872d42d4a39372bc4b83b89726e5f8c605453762c564a898a5f85a8ad31c1f4a88a90d52345685a98a26e5dca399a31caf5c42842fc508c763425c63afa4c8548a79592fc4b8be88d1972a26695e31cab30d4b)
(br 134
(k 8 13 0x654529866f8c753c3066f8c70c744c31d4f504057a962bcbd1862dcc75dcc282be579969fab24f415e658df18e0b759c32c2bcc751cafb2a0caaf661ac617e1866f8c30f625cafb565e4c753c18e8982accb1be0b721c5581125b91e5e98e5784d99716e61ab2163052abe2f46756f0c799637d972bd5905f9a56ad4f495692d40c34dc5aac656412e2d45fa6a5657727e29e52d6936405ead2a5a4a4f456452821cc71862f5695040b1ad25652552c2ca54844cc716e5993f0578b765c0f6214af09b58d7b0df18e77d5f0af30e58d435a5412ac15e2dd590a950417758d4114152cb300df6d58d30aacabe18757c5ba829f85b8a595f2865286393f2f42b25b82ac790ca8bd31d6303f96e57af657c31a0bd58c578f663a86a0ad25a85645a4aca9ebd8ac81fd692ae2825ccb55dd5f14b057d875a5411412d21995dcb4abeac9662d228204f8a55e5694946155957d3f2fccd)
(br 146
(k 9 15 0x17d14f0b797d2a4cb2342965bc0a595e4497a63aee17d05798e5ea967598556455c61475ab29e8c6852a8218ea586345e8e3294639d617aa781712bd591d60c358d8d234664b884686d56475852ca0ac60af2acb8a9e15626eb8ab261afa1593546ac53caf018624d7b2bdab564c72f4b55a431c25c63b0a05491a2f56930c18e5e8528295852d24692227559063863952274bd53c21e548bf10f1895049d18617231c43c4b94b18e4e97a75aa22825bc2d26189d0b712e2d45049d3ad8d055ac64fc618c58151295412dd8316a75a7a18616930d590b49863025a4a553c50416e4eb165a455c5b9c62ae04eab2544bf16a5bade7597a6c855c9f1570bf565810bf54454418b564c0aae2dea1a1e2c6545412dc2a2a58fb30c1773525e56350429627cab94b2be4dd651e5cd05b95f4dc1e5292d5810564b755ca58ac94b29ebd85650f50d9914f061b0aa094b26ea894a1592be9e8594c68b724c719832be9ea1e1655dd370ab179156c6a82b184a4af8ab5940bd604ccaeeaca961f6504c98619d6a89662ca21e52ca0ac60c2abe2a58d15f0c6abe504b7595774fc52c6385289f1520af16a27c508a55c45115121d370871412b2408a18b531c10e57d591832ee604b30acaee52a6e5b82dcc316329ec280fb50ca894aca9836640e32345096616e634a78bd89babe50d772957135450c4584084294a57829461b3230a4a8daae2a88a194b2a218e2dcb38a89432949fb160bb30c5ec811812cc52a6eb1830eb298529463a9e5585dc36abba7e6a850ca795121cab9c6159694ca8a5b3ab78578ca90a306a58b70bd8a7b2a57aee9b8b195104195e5447b31cbd5a4cd)
(k 9 16 0xb78c3664c2aae4fcbf0594caac65650f2ae63816f5f4b2a623ad43195564cb1410b7889565a516307d9813ada52941565c8ab9630bd0fb6641365e999654d2ab22ae21ec09715953104e9612dc16f694564c09a51c49d2f4eb2d42e25a9410a08b5635591866a9b219330aac8c3059c6ca82529d62821f60af2144ea82ac9aaa885f8b097118e5a9411610b54fc0ccb4ab2abe5f5572dc618282c28c32fc7daa20870f2274b705a96e0be8b097d695992dcfb03ec5ab325babeab852aa2ca84fc5e96a0c32d45e85bd57294fb60424c22c5aaae1aaa88236bd9f62a2a094a11a2beab855c5b9f650461aa22f657c57d51295850664fb55c0a5504bf1f6a89d641c6943325a87d85e85eb4a5ab1a0b53545599f6155f15f43d3f5645642b2594b737c51c34ebd9a50b7614b2aae7d9414c418720e31d711855658d0759852dc6f90718ecc82a5652c20bd2d46a8a5634a8a820b091e5b861c7716e6585599517ac0a8657cc1857126638136d295f2dcdf0c72b2584c6a828785a861a0e9bac66683ac9898d61c1d69eb320b095f2dc6a829593262558b08a51aa4b8316e095a156bcb1aa0817a4b8b52cc186d28a0b1a52a6eb184c44c456b32ce81be31d634c58d52c0a54dd9306aafa30e5e85e94aa78618bd0638df64d3744c2be5f8c71f630c18e5f8fb07196f1725f8af96f504d92f4eb54535))))
(br 119
(br 142
(br 125
(k 7 11 0x14eab8295692a262846c46cc55a414f5d51b2d41528d8b90ab12e604b498aa899e0ba92ea794909e8678b72ee5aaea3f5573442f2ab93d0b8861a92ab9fa0b72942ee2dca528c3065f8b71564b8cb9612f20d6912b0a8e2ae51c3c91b1471475dcc1b0e18d5f21c61b0e2be5b8ca8cf51dab524b55a40b715728e2dca322417e33d4f25d69544d5)
(k 9 15 0x1792c219ec58438c31073556b03164c45296b2f2639c6364bd0d0b0e63cbb85dcd2b56684a8b1612a2f42d5612d65dd7935422a2446c897354316ab97733cc553c30c678b58654b5a9e55cc19220c192e508893f4694356d2b160c7694ad33a5a9aaa4814e6c8df62c314bc97706796a60cac86faa2c59aa0d561c33d5746d3f0a89d641c564c8a7e18e13f2745491626468b4a2d25445b93f14961cab9be0df5d4b48264bd0c71366aaa24fc31c458274d92644fcd11510a8a2a3ad8727e55cdf62c6b03f463a2a5a54f05a4d53f549036559644364a49251e4b4a7e04e8ad2dc679693645280f22e51519e2944b8d66a82658b2d25eaa2bc818e2744ba9e264bd0b497722a63821d7913f20e55c9d22c17927551494d52842a47e89d06fad2a78a495127e5dc60cbe8654d2b565dd6953c910b4a9e29e6c8df1ccc518b2c215918758d152ea0d5356c38cf31d8b2c219e629795a54f1870cf15631d630b91635c41635c4d90d11b2d7b325647d0cc835e67907664d958c33227467af61995c43557d58d1523d3d0664d90664973645cae20ab61c6a8cf0d51725f5771d6bca6a1713653d1770c695635467a2aaca860d55dc60c3c99719718e2dd1b1971265dd870c3b3a6bc655a531637c3f4cb87919e295796ac2f26798ab4a920cf1073558b0c6b462d637c346c6b3ac8868d8d0d11be65da562c17ac68b89b2604baaf2ac965018723ca19b2cc95619e66419526cd9172b88b8ab26aa7a0ab344112c6849977674d505bb161be62c5e45098b654316f2b4a12633c366cca0e62d9d355695253f2d55f))
(br 117
(k 9 17 0x13f29e18e38cfd151063b9630d4f454187544bd2ae1512723065f54f2f468a2a11514a68a7a09caf24c94f04d5791425b9be162689fa06397abc85e581172365430c71729c862d8d55c2ea688d919e1723e89c9571831263a98e2dcbeac613f17d644cf16eca91e50d3d0d92b20972e463a7217b6545f5634f5150589a27e96aaf853c6197a0ad33c63867b160c193a1f44796218e6784c97abe96a0df2fc1aca387f30c6085189f17e5e8d13f417d2a25eaf217aa78c30b93441722742ea6386385caa258d7d33c5d410e639327197a508658cf1611e4584ac93a5aa2a0c716a6082d4d10a117d2d4c133c2f263860d79584564b681b2c896938c2b2d6ac25f494af25f82a26798e0c15a529284bd4954b02c4d155c365610365572a2b097a057cb92b42a25c8c39752a2b097a6ca6a16e55c2ca5c8c32924f4d13f41512eab085dd29304cf0ab97704d8bf55cbd584d9494fb05c9b20a531c5e85b8bd1726c96a2be58d510bb95a1632a25696e163364a88ba9634e4bd4d42945a8b08b193f2a427e548bc98e38d6918b2f661c71aa25e85b81025f8ad5e47d97a2d4719b2928528990448995d4a100ea4b8b531c306b28b52c6be9622f4d13f541)
(br 152
(k 8 13 0x14a8d8c797d5d4bd53c30c08738cbd186a79493f45f45e858d7d2da0be96a3e86397a678e33042c65b4ab1712da5d4bd36430cb69295d4be96d61cc587f28eb88b69565c82d2ba96d2acd90ba8a797e5e82e42f46094ab69632ace33f416d61cc10cb13e29c63860d4f14e5f8c39565e862832ebe96a16a2e2be96d3047d0c30c70a318ebc85d4b1afaa794218e46cb52f4cf026c5c97e5e82da53b2e51c18d58d710b894eb6b0e559b28aa962ae2daa58ac9573042ae2f53d33c2ac5e82d251d752f4fd05c97a2ad35364fb0ba815625d752f563364069cab30e5a9b2b1a7a1795d4b485f94a2da05baea52ad226a14abaac66c8b53f541)
(br 97
(k 9 15 0x2a45aa4ab481812725a4cbafaa7a6e8a98a02d48765c63a4a09293560d6312505d58353caba2abe93d4dcc10ab0abafa17d31d632d41f4568b19562ae31cb545431c5a8639569282b2a5951494fb0ad1f611e2ac28492963156548bb9632d54b3142844d423c63a4a08a8d66385a52505d487564b1a2abe9292854b0a79512a4488b52fc2a45a852ca8a4a609f65e99e06285b4a518ab495218e15923d37305250ab149304fd14f16909d5b4b18b1862d9709d29c63ada9ca960a552c2da9c96953cbf454d105247d1725e4b505e49117ac2aa22d69c837a19ebeb16315694945f418721c55c670ab31d8b0ad17a30632ea8afabca961792ea55d3509d18b18a558be975285511972d29ca6e8a82d2b897d2ee65c5dd8352c5a40fa2444ea92609f632aa09fa3065f460d151835dc67833d8b1426382d24e4a131c5a42accf20e5aa821712fa6096905093a14121cb524c3044d4a8a2a5d445427a359822d4b901ac62a96182a8a4ab4b069bac60d5963674beb160cf2e265d7d3042d260aa227441d3d1570bf15605e9422accf0c75c58b05eb2e2fa31c2845f97a67af2a5a2aac81acdf00fac598221b2e4383598e51c678609a12d22ea31465c5dd8304388f31ccf62d150bd2e20bb8d660a927e94230633cbf52c2fc838a10bb99e9c8b49faa08b489d09d1872ae2d252ca8a8e358cf304fb5b4d5)
(br 92
(k 9 14 0x5441572344e97937c754be89d27a5a8634ab18b33c2ac3557d1d50ab32eb698d1f44e8508ab2f57952d150c6ab23f430e5dd790cf55d3509c99e2ac664c8b4e5f4c699e1a2558fa06ab1a6559110730ecc830e6ab1abe8c750d3d0718cf0cb61c31a6796a053a72c39568a86797730e37c32c6796a053982c39569aa960bb17aab9510b717652c1165a91217922c6f8454df285513f42d430638c38cc12ac6fa962f212e2acdf545352b20e32ac57d910d50ab1826891e9ea6e09716a6c81aa594971752fa5ab5e6785a85d4c696a12e2b45e8b5364cf4d54158c1aabc85f832a68af2be9855dc17d614d5544b282f2b1a6e0509794dc7d9fa2d43f43f49c8bc941544d525d850d90ba9aa3654b06a92e9caee16a1371872a2af8d65f85b4bea964dcab30455ca885dc63a7258c5aabe0ad17a9c8364bd15aa8a8216d15a608b69b26f45a83c85a982bba9667a6a05f4bd3f579037c8761c6386e4c89fa2f4beaf23587e97b18e3062acdf28412e09335462cbcb4e9c9595f4b507eaf20872cabb98319e1fa5b5791ac372b697d17d64579060af262b2e0a8b0629c9761cab1650438ab3066a8ac99ebe96a1632bebe96d0bc9632aebe8be8fd13aba81463e9aa33d6d4d42fa6655f0ccafab6aa2175332be867adaac942a58508c52ca58437c5d4d55e469c274bd0ab17a16234e558bd5f56307eb2a1995e57d57d390df17518518a1f57d0bd284d5545374554f)
(k 8 11 0x2dab4832eb699e31ed6ad2664d517aa586a8c117a9b82f4b497e0639422f6314ab5b45ea96ac82642ac7d8b52826c97a182544b586cac617958c9d6b41795d45e51508d3654b1f65056d4d413a6c8b52861b2628a103654150c62860d8b5d54b0559b2315371510ab62d412f5bd151296504322ac94126e5eb5a0a15a42ac508db987142cca962a2284baa82b6a4a06b2f21825097a26e3ecd918a37c36458ca5af20c50c725c2846297eb4aa216a3042845a98e2965a4187595691792a2c2abe296c197ea485e4bf1990592eaca96d5a541354fd))))))
(br 117
(br 94
(br 135
(k 9 13 0xa882bebca7215762cbcaa25c85e5511751512757d0a896e50d6f32c12ea0858ca896e55c16ea0972c582d45f96eb79b21415dc3655738c0d95bcb5025c5b9b2baa820d92826c9892525ab1a1412e4948719b2ba85b4d14e55f0d286199a2d5810b1a820b39b24e9292d58d1954e559061a522e44a45c99e0bf27419cb9364364ba9c60439762fc9b0c096a469a2ab86c8b39c60bf62c5c96f30c12e59ccb0b90b92a4cf05b967294d9505514f42dc71858cabada1362dd595bc58c1824a56d060afa6553d55c58cb394b286acb020d92f24e96712e6c9792e4718191365954f41c6cb8b92de9aaae2f216e5b56f5643643165e4c4ab25b49b0d94d54b5d41976942eebd8b18af2a54b4a4a182aeb6a9650ce35a41b233c142488d962cb90b70b92d26782fd95282136b49b2b7819e2cc5fb4a0a913ec5ad22355738d514945a427a52cbf3642a220c4597e6782ea6ca7a68811a92ab215126458ca89520bdab2544bf13e2a25bade658d12742b2545671430d152ca890e1515e4545251a2ab9c62ae54459d590c299554430cd6af2508ac8c3143345910a894332ebc8b19512ae6192509b3457d2e515)
(br 125
(k 8 13 0x27aba8fd2d213d2d47e9692bc152057494b960c18c1022e4a315c45ade24a2d422d6f06327424aa89725b99a2d25445448e92527a5b8ab8544afab22a25490e5f89f38c2eab3854412ac0aeab78e355c0bab3671aae9a8b393f2de04e9515bc71b024fd57494d90b085848712ea59521292fab496d5dd4b2ce5bd430b7b7a2de55ce315716e5caa22a215eb785d4a92a2718afa529e8a5824a4891227d514741c63657502fc5c9523657555c2ae71862d57585514d4cf)
(k 9 14 0x2a206353ce31a229e16f30c2c231dcb186a7aa28a81672aeb0986a8a3a11d2b2066aceb08c770c52aa2179584625294fd250658d95449f82e4c0aa2365511c65851d1fa4d454418e5f5514547e863a6a4caf20c75445453517931625c33d83019d59334634554f11d06cb4a4e44e57d11a9e9a222a2de50c63868ac28e8b1816e33c63af2b1a8655c9ca6a175584638ba8b0912c495916f0bf30e2ae5d595584d90cd30e35ebaa522ea31d394f4b557c30c2eaa78c33f42a2638678c75e42ea5c860d7531d4f05499e61a2a0cb5641fc3589331c18e33a5f5435a4b6863aa267a4a1863445842aeb796130c2b2b79a28e8b085097d2a2bc85449d172584c31510c35d54f1a28a861c639772fabc85f56d2a261831d8317d30d4f4d42f6b49511752d25456d0b48b09b21ac9b26a545790c1ac219a948e32cc2deb48ac843adea89429297e09d4c4ac85f49d04c4bc996c08a531d350bf1595bcb485d5892b25a4c72c28e84a4cd3f417e25c5799726c2bc63a860c726c274638af5ed610639795d535057863b1265c9b1292c65bc9f8c72a45bc4b8c72faa1ad29296aa585482d471b4a6c82dcb50638e317654b722e57516718518e3a85c8971591a92a45c97e52aa22a24e429eb182f2d7aa22fa17d58daf4e4b92c2678584b91362ccd90a58baabe9c96f0c594a17238c6396f57d512fc0a92f2658d958c9c96a9a85f82845f98e66822466c378995d4c708915217957d35089152265752fce33f458c2e45b8ac8992d40718fa5d93f6e412eb1b125485b8bf016ed7ac2b192e6caea0d92fc16d3643645497e0a96f4b55848104bac63165296f2f2638e35a430ebc9671662ce2dc29434ea797630cc728429631da725d5149541)))
(br 103
(br 102
(k 8 13 0x544548a18a931c2a431d512ea9e85a4ac8a92ea1522e4294b198eb6869cc7545251510a911e618ac863aa292a2aa5858cb49492dc172b1a8623a27e524bab2e13f2c6438b198ea1a960a495a478205594545c8b18b0a7e04198eb18cc9714fd430a116e94a7aaf96a15950c59c12628ca907750c5b96a1462dcdf1869e82ee59d752c628254ada2dc59d434950f02dea88a8a96cb8548b709515aa8aae47816e20d992a222d6f15138c2dc5ec508605a3694be952b28b555c8f4f45c84585485a96e4782a4ad38c2a22a46c95ab08a89431522dcb9494fb0c30408a552d25292504af97b09f94f282af8b793f2a41727d969282a8ace14f186b48509f60fb16aaf8e212529e40931059c8f1162d8ee0e31027d8a894b4946190e54aae09e90223ca096a1572a20c155c8f4f4fb14127e2caa8a4a0aa282548ab9290b795723c94abe5a9160b52f20635e525204a32dcbf)
(k 9 14 0xa3aca11eab96716e50c02bb2a5caae1634a4b096e195584c58b950d0f0b78bd94358cd95042fa948b918e2c608f65459cb92a5750478c72dc5c982040b2a565611672865c9b2af82865c8b758c2ea5c98155c55c25c12eb196a57c25ca39573ecb92b405f47d2e46385c8c72b54b0b72ae31c5cabe5a9829a8c08528295415d40652bcad17e2d5692a45445b8a1a1e2867d8b738c63b221f62845bad214b21c638172bea969a8ac9692dcb502255738c5c8479771772e463a8610f2e5350fb17e5495a6082dd0f07d2b25a8bf1812da2965a8fb23c4f459cbc9572c656ac202a5572865650f2965a825d6d0974f45a8b18a198b66459d512b5412e4d949429654852d6332e59d430b2a9663852c2c2a593f23ca95d42fc55c4396325452cb496a2be0ac96ad185f8a155d4b05baae544fb5bc09528ea88a39512dcfb38c50c2a450cb552cc730405496eaf96a52cd94744f457c27aaf94b15f296b797e4782c69e96a2ae564b39430df254568b543c2fc4b8b504bb1a5b56352cb918b16950c172a5a7217d58c59d5f0a955d3d04755f4f44f49c8a92d25297e27a2948e823c8b09715f23d632a452cb082fab7abe9e96950cb534515))
(br 91
(br 108
(k 8 14 0xa8ade8e860c3aaa292823d1d22a0b7a7e8e9355e460cb786449d2ca8e93522a6f82053d26a1431029eac205e5952c2a1a6a1952b21b735665d9518c8f0275955c4b0a869eade5aabe0a91025a8585632a22a25f82beb796158cb54d42c6c182744cac6b08316b1b065a811e5484c95a2759516115a274bb96d60cbf495411430b1858d4158413a13640ade16a10247b4a50ccd15ab0b2a318668136b7ac6564b096ab886f8136c59952b2b79612d55f4f42b44e823c50c58c8f334568ab9512756f18b0a0b4a668ad5846647509d0a92b4996541613165bd6350462c598ad0c5ac65bcd293aa8b06928b89512be15a18358c58d512ae4eb162825c4af81c4b191e5a8a18b523419558d412ae11e57c4c5572d49d0bc93a55ca885b4c3abe544b195723cad5bc32a5a8c595a16a16a2b49b16611a47abe14311e55cad265614d50f)
(k 9 14 0x13516725446aa20fe0fe4589e9390e630645b1225d5f37cbf1250a489d2be29257cac9f69e8a885653d2da8797d1869282be5c4a89f64ea3ab79470fd1512724d43162cd5137d5f051d65294595510b2a8e57c175225491894f5570b492a595513f455d253ece33046585bcb1b0e27aca8204c2ad22a45a4b0a92c189f8ca863929129205634f41e44a82826548f2865d4794f49b0204bb1e422a58d4316124ca92b55f0bd96d5bc17924a4dade32a3062a51519530692ac2a887e8b08b0aa292a7e2ca22ab78a8b0611e34662d570ab91e9e8b7a7e5a85c8b28b522a409beaf8b782c262d671fc2ea62c81186b7b2a0b79692f63f95aaf85c97d0b391e4c56f2c2c1a825f818d6f23c65443ac22beb091e06323d8b5240f258c8f56426c548951024c5290acade1265bc5faae618b79952ca32adc97d5bd5730657cdf0afb0e58c316b295f2b21522e5636641025caeaa0a7a0548b96541af6548f0d2936c58b34a557058579054ac247b2a0c5b2a1ad585832045c88f58d411570b8902b089497165d3f0b19692b2c5a8692a1e04ab2a19515d255bc32e498a08bc8eab794323c5c46551d1954949d056ad22be2b44aade157524a191e5a8b90544815bc2de51d571575449d092aa25c85bd1d16f4f4751471492eaa8b061252744f4a88b79572d29290251c494b95c45445bcb4951474a084a95915a2de564814f55f5ec34acc951031941306cc9362547905fad245860c9b2c2a8ade0a8b46af82a4a8aaeb08a48694afb9660c63141292564755bc8f1512e5653eccd))
(k 9 17 0x2ae1fa03188723ccd5456f021cc19573355158494837c63a4a0d67e89282a256487454928949265d4c733428e6f85c8c72a436535028e359726f9fa5a81fac38d637609d5b47e85d4c5ada6690e0cd3643f48a84e9152eaa88e66693516a43b0e2da1b23f466aea26262c9d55d6f04a88d3643f4274cd16a4385a4b6a4a3f49aaee1a24bb065fa961fa4e49e82ae21c952ca7e84789d0775bc2dea88fe668ab94b1352d42ae9e99a6c97e7d82c2ab8971770cd21d6d2342744b96d10e54834a4e89536551066aae094b4aab81653429497d55cb191a66ada03356f1269485bccd16a4389755ca9060c9d365514f4043952aba7a0d923425c43952a595145405f8c6265573653543c2a421cb394718e6685d4a91832de12e1072ceccaa212e5493a2d4d91610b797ebb8c7335250a396a9a81692c659cb521cc717e18e13218eb28ca689faa0809752c27ab395757cbf37c638af8316af90e51c4e9be31c22c618274af98e5aa6a0b6a962ce5a55f37c2b25249d13531cb51f68e826aab85e53552cbf3f4c115728e624548ca98957c2ae14321d0f1591d48f18ec08ac96315f2ae948c74e40755654b035ab2af8a595f0a5947584a95d51d16d1722d45942de5faae7d810eaf95e0555f45b48517d11ab297e15e3026396a9c830e58cc72deb684b821d4b29e5faea0b797e4782ce4395e51ce307507521c0beaf2b48aa4b98eb2816f59c4b91e27411eb498e1f5952d5413f42faa58be859d991e4474ca97d2d45f465561054b12ab85f5993122e55f43d3d2d214f5a45f43f45f53d2fc58c578c72d55f16d17215e5d4c752d39454d107ea8204397627d5f057d2926cdf0509fa152284a1a9607b126478830a908f4f4cb08312650abe6396a0fd21c21c9b1667d813eab8ac855c9b654c18aba52bd88705a91e19727cdf2ce41c1f62d42d4a96342cc55cc393ecc97521d5f0ac8b521d434f50f334b1))))
(br 113
(br 95
(br 102
(k 9 13 0x62c2625e9251beab8262294bd19eab9f61595a54f0b7867aae7da920cf2eec68b3aea2de59d69504152988152e58ad2942acb317729e67a4a2f229e62d591831665e5254554b08d15611a2f45590a27c236c287d92518e55d771410df474ba85dc9b95e61d255a4a502d2bb95929e928ab234c10bab1a24a305692ce27a4955733c56418eaca9e2ae18c564ab37c29e478b34951557c1f69e94b29e07730e55c318f2439f60ee24c55c8b3040a12156d2ee59a921692ee52a82028454b0eb485e45a54f5d54b4c44c46ca825e830e4dd695242da9895f05682953122a53b0ec5a96559fa2ae2ce55c4fabe14416660848ad255ca51662340b3525b52ce7e8f222a5c90e169584a583c94a29213aab967304630658b38a753c2cad22a40fd2d2c390e5982d2b38c614a7e8318b32b4549821fa5a45a4538b92b454853c6f8b252c81454ab021ca71640e66c9661420810c62ad690b92d2538b21425f4b39528a97a2962d25056704f8c59672d6a7ad257d5733d51)
(br 96
(k 8 12 0x16b16e57c2ce2bd5f2f28a85dcab91a2dd25059cab434568fd043937234544b49fa6a811a55a2a4947e855c8d1353f4d52e42a4928272439528683190e31c51a964dd350a59692aea49513f4a553c55c5e54b033cb894aab8a7ad226aa5a1a14f1522354b16e8a8b489a87d96eab89a8ab52c5a54f3f53102ea86aae9e8a88322abad69e9fa0bc8a729ea49fab49350a89fa0bca924f4fd26a2b4a14dd1318d29253c19eb785959359ca7aa20df4f42dd490a78b398b37daf30ea897718eaf862cbb96e1f67e96b05b9be1652dcbb9f6af8594fd53c2ce428b391ab694931653cb38953546786f92518b5bc5b44aace5baa2b48635870928d95dc63a6a14961c3554f3f41fa438488fd5dc8d52d1d)
(k 9 16 0x284af91d2da5dc4e54f2965291507d971296ab94f2ce9883f45b8914c452c2dd69474898b909a9314e452d152743125b4a09fa07e8e6245515a49e96924a2144eaa226a27a3fa722a252cb49411955a4b6a821425a55116d2a2614b4a72a79fa5283f49a84e55f1695449a94aa78b89592c21792655f0a894eb4a3a8a80871875e56953c21c55cb496d1af5d49352cfd0a5a9e55d354c4c70bea2a3f49289c9510d5a725456916926a31c7ea8252814a21d755b408729d952d62ea7daae10e3f4c191553d3104d4b6aa2a0a265487e81faa8a9e0a724aa8a3ab484946b14109aa72bb9691bc2a24e4991224994a2d25644d54b4c41844c81fa5454f60c6f0a724a17d1c49a9510993f54f24d152bcbd0a7a2a2a2b4853a961415dd130a58af9694551d2624887d85057514b2ea9aa6249422c46a2a5c898898972262b385451d046a2a5ca9e0a894f61c9bad28995610d26a89817ab4aa28e8aca625b9b22a23642da57cdf454454af85a567544af05b56915116d15f245393f415f21c6f91a4d42be59c8b3f4b9454678234a308a95a435690544b491ab68a889d4d5571712ce30e5dc589670b4893306c38c396259d5f0af0891421e45518c870af15f0af21c2bc4e8611be31af29b9fa52a9e07ea829c855ca09493f5691390af97155c5a44d450a6ea7815eaf94f2eeb4939504fd29467a262a222a179112245155455f0d597957c14f1e4a50bb11637c895241cc2845288921c6c8458fb09137d6702e244ace57cdf2dd515a41fa3ec6c9255dd4b474d5)))
(br 135
(br 152
(k 8 12 0x58c27d57052ac6a1818718258ca72eaabada50cbd0a596329c19eab9495ac6c813a539b2304304172538c736563043982ab97a9a8286b6ad61575acad16d0b197929d433341875a43326b4a769d790a719a30454b0eb1a86316a59560b5a6aab94b0b5ab22ce2fa5a5872d6b1a865ea2a0a758c4549a9492966085d5410baad6a482ea525a729d4b3342ae52cc10be9412d2ba985334b117930e2f2169132638d95d5410539824e55705397710eba836463aeaa08b19350ab8c762d755e54b2f4fd)
(k 9 14 0xba86786f8af234d5018d5f5432be9e98215250caf9b20cf6bcc2aa292815231cbd13aa88234bc9aa6084dcab3653502fa469aa2fa5eaa22f20873547311232d35053a860d11be438cf17d29c50d910c43547316732d3d454182bc9570c750c0af3545ea2a0ab37d8518ea89290b330a1666a8af814ec6b0ea19569e9fa0a5274c28469aa0fe235250cf17a06a90e2f52514e2ce6f91a0539566c89d1fd150305852f4354137544b691a50cc113a928255432f22ac19e538b595132ab39770af9431c4c72f42d6b3977355152bd590316b4832c4fad25d55f4954b05d4b333a32ec6abe0bcacaaf9faa085e54b27a17a2ac5d4b294a152364ba966a085dd250b4aca16633d79504ab8594870ccb0a639574f55f0d3aca17a294b88678a56542acd10a55053d18b1692e2c38438bd19e63a4aa1ac65245d4b48c2a820c758d3d1672968a862d93062d9358c31ccbad29289286788715619e5794e8aa86ac833246a4a0811b25996930aa083728aabe59c37c568d955d3d0ccabe5c4b385a58d2c259c8750c06fb32c2abe9e8568d95045bcb4a92c38c122a5a58b18750c2b28a96936414a5d54922a2de9eb3e0d969d6329c18d32cb2a7a505672ac1692ee6ca8225267c52c2d2538c7504d949455cac89f30a9e97a1425dc525972ce0b4a96524a90d394929d4367c20429d3d6d41692f2a595728692857d992829e9492b4cf5b4cd))
(br 125
(k 9 13 0xc1085434305250244bd1b2305512e406aa6a2acb918252826a5e9522a25c8911826781674e4d11828682cab49a22f4fd2bd4f1571b217515eb4852caf19e2bca918b17751cb702bda55a543294c11b28681492bcabaea147296524a71472925b94a60829655ca52f4d93f42f4678284bd1b2aba6a98852c6042942da5e99717730ed9a8eb496e2ca06329d8d50cc105ba9214730416e6aa92b485e8df52cfd04897a2d202ed8b14631664cde90e44ad25b84899e6a824462cb709137daf07705c4893544a9652dd9301ccbd29c578538ad33c1aa2549291212ab296eb4982a8a3a2de55c5a42946365450c50ca5b3e1fab4a8e50c524b0a96c385f4b4ada14b2d2989faab90e0ad30447492867d472b250d0d2cab49562ea4942629eaea2d292952b685d5690b4aeaa58b494b504fd12523a5bd430c59826142a428e8e8d915239ad2a897a1650711462d27e94a4385285a54f29650d310b49525445c9265e89b8388b2b1a528a18a1b0e98846aa25595e0ab9252d2b682dab4a8216921d313f42d259abe58849421531152a3959434af85396f26e51cafaca2be5b54f5a4ab37c2d2ba94f0bb98553d41169494504a494f0ad15ea58a094f1472ae9e85a54b494a95b4494a79410b4a825246045d56921d772ce27a5255757c12621c57aee057aeeb2859d8d0d2887665772c286ad2a185a4b68c588712a8eb2e51cab85a431a5c90e2a59728e59cabaca15a2bc5a5670b4b2e60d4753d5133ccd)
(br 155
(k 9 14 0x31a6081aa6157d4e4615510a0ad252417aa0ac66685d48906aa824d4a50a89355e4c144c17ab4821c379aa6085e8b4aa2304a482d25e8af544a4b0a1aa14e60a6a52a9e7e8a882dcdf30404c98e7e9723345d46a9fa3345e9852e4b31510b737cc158c0cd2955118215133458c35551272528c1615594f430a5d4be8d517a335630b89352725a4af0cd0c28b932a29456aa21729a98e5ea9e8a81666caa22a2504949853f467caf1412ca4f407f294d9544a711506ca4a6f8bd09a9be2bc7f02ccd94f45696e31a167142538990b330a6faa22ca1fd4b3f4b90b196e1b230463585544040b3a66ad2053966669b292ab20d958ca886695e0cd3f49a94e0d18a55d5510539429e8b1a6a60819a538c1544a486a8b11a2335415a51305e8ad30432eb48a54942d2668102668c11722b5510b90bd2bd355e417a2b5510bd4d4a14554f2ac0b8a9e564599724f8a3058cb33346096208ab3e36433857d9f2d2614b28d93356305a57122a668a114aa79560d144c364b911513d163504a49fa22a494364ab544cd29c4946c860857d5745437c689fa2ca4549a9b2b18284c126a2d21825a4a10b4a82b39fa8996e05456361c9294f3043f4a88a0a260b3495591152d2a79aa2a21632a259a4a2be545150df0b35046154f3f4cd2bc8d)
(br 160
(k 8 13 0x1b933c294af8cf335630a51596143342be6393e32ccf5441aa9c8a582ee528d517aaf8294cf02bd7733cd550d6915266a1a1630a5a62226dcaea54833d1303f98e52a7213928cd54d42ce54461cb68bca72a794a0b3aea438b494a9885e99a1692dc1692bcb7294599aa7e86c8a90254d929ccd0cd27216ed18a7a6a334c6aa20fe538b72ce6c8668b76356364c19a63551614a505b939354544634a715151ccd33c16d365350052a92bab165399a7e814ad299a5d416e6ca6a0bc94a1672957536414eba99a7eac698814a549a23541fc634a595ecb98728e548a716130e15e29d8d50ccd08717529c578295872ceb182a4b705794a3796e6a8b10b134429ccd44c194224a54c4fd0d51523640cca9e364a715ecb857853ac653d87335255a4ab)
(k 9 16 0x1329a96d19a7e82b40632956d2faa7a2a14a254ba8518c74d51d1a50bb93e2b218365c63aa2a7a2a6699e26219703190e7ea622a25c51529c0734b6b1658ca74c575060a629a8245590a733419d29cfd26a98a2abc8304a51770669fa98aea0c14c53515716972c49a2a22a2da2c49314a13514abb9151714c58331c5d42a4bc939175545350b89692f2d28a88bb8c72ae9a95f5d44c57d454cf53cbd010e609152445b4ba85b5355dcab99ea787e82fa67a9e9a9be6a84c4c119a67c518608fd01423c99a528494a908eb3e9a9821692a431e565753353165c4c42625e9221255a48ab2e1a222aaf8cf833460a4a19a53d1d5a43441022ea1f84353c688fa8a86fa62cbb965790e11519a19a988b958c1fc6083f4d14543f460a624383026c9396846241b29a95163cbfb960cd244cf53c2a26688e8c1ada5641b267c15a929155b4cd1513346089d4941b2b48c137d1d16d0ba9fa4549aaf298b162f85a4cf8a4892ad24556d3341fa609152d28e8ba8cf98216d334df4c4870609155944556d1991821cb335515a54f65c2ca7e82351d0292c1b4ab69fa18921d754c411a334608d15b4a885c466aa20b68da6686c9822f5313f51561ca718f0b493137d9701fa9894ab686fa6acf8b68a8a3a4d4af51cab))))))
(br 111
(br 106
(br 142
(k 9 14 0x16e3145a8358893f5490245672d62ac6b0488b8912255672d6c184a84d8c11ac244528950d692a5c48959c4542bcc114a62adea887ea9e29e524b48ac94914a06b19733d352e4b490627e156398fd26a598ba83645986b4f5152922922dd690b497908712e2dd59292cb9834fc9b02cea8ad2063aa28a861caf1623192e26d696ac6b0a79695442f2a796927e2a25249f94f2ad8715118b4fd6760c149305571515a40d69e8bc98b545150628488d922c55b0e9fade5fabe0b3af65d45d45aa8eac826d7b05badec6a92067a9251cb709b57c33c524c163416e598a516a3049aaea2e2524599faab8b898d2fa1a52fa60b2613e2ac25c4a8b31e4d28608915f4cf54431426d9704496ab085b85b97b33cb0a8e16f71c19e57d9955c3145b85ecab3064da8e16e3043f4bf05b98262b0ea48428cd04d96633c79026cb718a2ac972441fa18b524852ea4a91229e62cb684d94f316a4982a8ad27d82da60b42182544cf02be4d962182628b355c314c1a8eb485c851c710b918e7e96635e53c434a88a89661691fa2190ecb8609690d92d2225832de638a89592c2306b499151c9b2ac28eb4832e364abad2159292cba7e4dabe3f45c4a4a6a5a82be3596f3042de60c9b5a42e25d4b698216d2c2c192e5bda71512da4fd870c118b5bd572fd4b)
(br 172
(k 9 14 0x16e0b74fd5f05089b2bc26cc5a7e1855041aca39362357b1131972ce1365b95eafad230a63457c63457d3f0b35a5412dc0b551cb326ccd1b20245852ce5ec972bed585989704b95eb48b49854fc26c62886cb831c7916a314cf4e4316c995f0b8abe9f8bd94732e57d7b17d55d850dcb16b796343c19ebda82c9865cabb169f99a0558b357d3f19e14a16e6785a8a14fccd0cf0a126cbe8af8fb524c1634234b683eccf2dcafa722be0b96150f16f0cb942356beb0a9b816f2959964c59c33ccbabec2a82a8a7a1855cc6794f28252c64cd904b8cf2da694468c115718e66b0a34a0a531d411951565c53764d510026c636ad9d57c5b96a11a314b69825785f4cbaf6314a88a8ada61816221b2e2f65b4a8ade162608b30b31426799ab4a4a09b32e2dcb3b1a3325f53917d53c16659d710b96153d16f04689e95ed586297915eb7abe5f82e2bd827cb957c8d0a11665b8c596716e9c85f866d6d2e55143d15)
(br 137
(k 7 10 0xc3b06a495729e2845c90e32e4f8204a12dc9e94930465d834f53f2d24d827c678ee59827e59b0e2924f44f5575bcbf57c61465d692fa4d42fa5a4b2b2e2d25952955c614634c117555cb0a7a17555c595392d22d22cc5a55f3f5494dc09b1665a84385d56910d4fd5f285970b31ac2d428458ada15f19ab48b68b758cb31754dc59ac62da9c8a12cecc8448a152426cafa1ab494a04d9fa438b306c9665b9674fd830434b70b94d4b533d41)
(br 167
(k 8 13 0x4e4b492e2722be9a982868af9370870962d23192e15165426abc9652eaaf9712e4619fa025c8a9724193e0fb18cb59462d23264182e53517cab052ca10fa2943f4cd2849f20c19a509562d2162508970a590e2589b8fb14b2d25a95718c62c24ab4a962d2c99564d8508ab0c5a6e52c5593661886cb83f541137544282694afaa209b4347d9374e45d40c54e4ba9f657cfd25d8515f0875d4b6821c9b1561af69d4b1754dd35199494c1021c5596d61cb397e0b09721fa5f5794d45f41465ed7d1b93f4b95445f47e8beabe9ca6e8ab0626a2a24d4fb052aa20a511230cfd156b4a82a385c8528524a1334a88e23142f25d4b918a2962a27d8fa16a55c504ba8beabe9ca1a27252c1572e5393ed6d4d4cf)
(k 9 16 0x3054b05a4a48f2588d91492d2609f60792d2524b714b43c0e64288316e59c504a5a8e559662ae59ca894729615165ca38cf504b905989b31c544a094b51c2c46091521c282b49490b4af652d5133c9494216914aa08528c1524a894b2ce15f2caa4852d25282525691364a4544a498215f4f5155bcbf062d6f2ce3f5512921970d94d4a4b4219e1fa65d8328eb4a963425a4cb82fccb88610e2cc6b19eab80b95bcc19025c4b5a2a0cf205690cb99e18ab78b49a5172b3b0aa8a1e2ea0fd19a869495a44e5850ba9b2544cf504c302dcb318aa882ac6296f0598a162c5789c8d93158354537018e4db0609a936638d6d785b47e969284771350b4a4a2f29ab065bd3752c2da2944dc7e96d18726e869675a5832de33d411872ae2e6584a896d026a54583635af1fac3a9619933cb089a98516130abe8cc97d5b45e4be8b397d614fd5442ccc58a10d630c5999eab96701cda9332508cc8cf2cedc97d5453d2968789e833c4b9674f42cc679675b4d90b6a1a9c8b3aa2a080ee618ab13922a5447e93605f22c4e4a88fd1b22d4b315d8305449726c0772344b936c189e90d37e5445448a91a0672ccfd0a8a2a2be52cc118cab08d2a22d4544ba982454c31ac063156c2abe5041127eaa2b7a6e5c8af94b0364672ac5ba6e0d91824a5375bc4dca082ac61b0633c4dad22d25b5292841994f4a8a2a4fc2dccf2e431cb393707e8468ae545372ce558b70b733cb333563)))))
(br 103
(br 135
(k 7 12 0xfabe834e55cb914a5456318662854460ada0d3afaa59412a25b5631510c55f4ac855897182284544c55b4c30af96d2ceba8d396758c18eb18b4adaa599a9285f43e9722da56539058cc52e55119a8a8638549511425c8be98b55c5b9672e4ac9310af9b234428426aab959644b92951502a49a972b18b18b91829896a1675645b42dd59050adaafade1662da5c8c355c12a284a93042beb6aea14e16ebd96d0b357d633353d)
(k 9 15 0x12909aaae10d1dc07f20c3d98ed7a7a5c8529750af4e420c81156668b92728a9250c14f5590c88868b958d3d26a89818a608628c116eb4a9217218e2e459ac61672e459a2a9e82cd0d1493145584396712e6883025a4baab2868ab20c4345596e9fa3a2721392c65ca2a0c12e5251ab3345ecba8454b918e418d1474272609690b4906d5a1aa785c865cb91860418ba5c9824e56d02c698afa3e96a02f8a736451c5498252831cb306c96962ca73342cc4a8b91a2053b4a5d5312c2175584d12a4634a386698e2e25c98a0a7aea644b918e9a96a8e82d2b698a29e2d2b686658b564cd09a94e14f29d970cd0cd5446098e558668b910623a688a7829cb08cd69cb4ac654862455d6104ab02ac97231658d2911d163334c7314364475752f2172bea6a5aa4aa580ab58d3d3645084c4ac86c98d15f64453ac69e96a15914a5a831cb54e50d10d2ce2a241858cc718b2c62a56716e598b18b290d2dca794e2b21524f85ca9e2a22ce31c588a55ec4fa7a0c2ab25a55f18d2a50d284162634a5b2e1062cd5f0c5956434b72d4cd5042dc2dd31065ca390e214a714222c598b38b714e17b62d512accd02d4ab9512e4c54d414eb482bcb5059caf02bc81634b54e4c51b22be2825b8c53355902e66696e2a5690a926a06096e4188b62c5b48755c1692ea5b99aaca621410629672bd396e4b093553d0d05ca962caa8852cc5062a96544b90afad252ca899aaca4a18a095152668c151c11615f25465ca71e4cd18b2d253cc155c0b996e544a73342d4d10b794b2bca798a15125429ccd1a21691223298a458a39668d85b828ea4ad254416e57d690915449505bd692dca733428eba9a2558bd9572960cb99aa5b1a28e19733460aae0b51fc5f45a952a5aea19a18a3357d0ca96533479544b9474fb))
(br 97
(br 96
(k 8 14 0x4d94a234b2831c9b1728e8529514d421a1f45a48765c63a4a169494252ba8a524a4d50d28459465d690bead21a52fa98949474b292526c1ac868508cbafa98a6a5a8a58a8ade21aa795916f1dc22a4d44d4929854348d1352d46b09e93560ccb82751519a17d58d255e45449e8668b511a92b1608d2ea2d535272c1a9e5bca3a1a4d82a2b1b061352ae4f4a8ac624aac8d651cb31350a893529494ac626a11521a495835f54f0cba7aac9429b821d572b20aba6258c9b1312dcb52a2183544ab96f1292965456d052ad2aca4a32e2dc5c5570c5afa0264c192a5c53d2fac5ac60ab65d6d545151572922a255d6304eaae525314d50f)
(k 9 16 0x4589d4c44e49a85a8cab2216adc85bc871329aa623f8c39a72da2c6c2aa22da16a1633565bca3ae29a96d18732e17143c5097d5bca3aea9896552c24a4a54b09f2c6878558558b521a4953707f306878a88b88a888d0349663f89b2ad3709bab25045b54943ca56145bc2e6b78b7956b1856409d564ab4757b2da0bf142156a49790a117e94aea2c62523c96a7ea9619752c2d63fa9204d9754a55702959962d594f50f4c431c0f2285514dd150952b22b22557b2da5448a8a091d052b1aa894909b1162b2a8ade1789b973052ca55b4a8ade29604d96aa590e4dd9710c1754348a94208ea964dc948f22bcb5017d7b3062dab99362966585b5732ccab51c1fa22a21c5bb2e4dcbd8f25b44593632d6f2c4156438a5a8e2964dc02cae6a5b2e51c9b9560c5a52ab93743c9b0b51474a4296544b598e51c544928a227cab2cc4a4559370a5252b38868a4a625448aade5f8feb499a11d26aa5816760d633f492a8218e2ac0c72aca52cc5f85b58309b9970b359ccd2ad250ac96a254c19950c19972ac564a792a2d5254342d428e558bf52d1d5a443ca094709510d13a5a87ea821752b24ea1e4c813aba8b552c5d49e8aba6a87ae221e2f665c9a8fd50421a4d48e92ea582ea2d51d1fa4d54b51cab4c42c69b8638b7937172aba1e8a9b22a25bc23ac385bc81236a893960cab82955121ab89290a3957252b482e4fd18712e2850d0976ac1ab5f4a396a2849916f32e32ea397d17d435294c54b16930626458c5a42eab4b2eaca521756153502d5bf18b2a2c18b8a9e19716a948b78b55c5595a52506b58323450852af6046b7e3faae1713345e4c09392d22d216925d7565d7d53d154dc55ca8825d5160c6148aae22929484dc7f060d694dd4b09bad216e25cb784e85cafa9ba2aa8ac61712525bc5d53555c3f45ad291572d64d49d5253143cc5))
(br 88
(k 9 15 0x26e2c687844cb68438634c5572961834e4af94b11514a22a9a93118d4f2fc14b29e98afa26e1856355f0a49351f5130c494712a4d9354c53d04dc55ab257a4a0ab2beac85f55f53d1502ad7b2da15616aa4a6aa584a98d2d22924e8ab3ec2d25591b09d2925a48d8c760c3ec26cb50b52d25f8d61592925a4b28b52fc2aeb49f6b7abe8e98227e44c14a5a9694940ac97557d3f2d51d1652da16544d411134f48e9fa017e7e95f4e57d2daa78322cca7a2d51d454d106085aa96ac8468a116aa78c082bc5cafa5b57514f0c291a284b94e53509ba9e161234b909c91a4c4992b22b25b41725a4acafaa7abe8a81ec89857d7d04bafa285852d2a7a720c71324a54b4c4fd16907b2445789b0a7825c60b1aa4ad229e8a8b7a7eaf852446ca95a47e812ec6a92609f62b22643048a93f16eaf84556118cbf474c5058cacb0a5a48aabe2d230529058d3d19f33ab498158d2516929e8aabe24a948f627a1fa52c871592ea5a44954b4a4a1092a9658428492a822e62cca097b09b1962cd5f4f461457d6917b30a9e82cd5f0ccabe468a145559055c9b1523c8594baa7a5252914b2fa504874c50f0b32b20e60b4adeab93653c4dcaf16e3d8a09690a3936598c12621592d28e8b29594f47b1d45a453c3f5752ca9885b4af8a146ca521c1725183c8194b914a4394e1695845ecc6a361692625b88d94eb78b926c633ec57c7e92924a06a32c24a4f55f28454826c7e9429494a10e3f4af8b713d5844f51b05bac652d294fc10ed389b1751652ea9ea52988136afab28a96a2d232c988a78b4a624d8b30988c132c5988a88a93715c3391a22a12553d3726d7b16916952ca78b28548b35053d22ab685d4b1a4a34450816a5a49b19643a7e1371734949b30410a9e83fa4a27cb309b4555f0a3ad24fc58d3d1750b494e2cd635045d414ebaa8213629d4b4c4fd2accd)
(br 85
(br 102
(br 163
(k 7 12 0x5b4bd959614a88a8a7e2a5852da26cd2b96ba8c28b9aea7e8c2852adaa49512c215269426d6f0a90b312a428b99973064db325851d5a465c5657b05396e2f65b49b09b15e54ad22da9e814a5d56d5a4fd2a2a08ac9154dc0b89a726d7b4c430e295315b41695d5312ca7e834aaca62594a89614754b)
(br 83
(k 8 11 0x6c93158d410b4a3aa48c589b96723ab1843cb4b7a2d24549f96a5956f5640a0a62b797327eacb2e14a58cc3ad2a094f2c6a094b14b29eb486894b5cd2522a0d158c3328aab29e86156f5256d09114f4dca588aad214f4dc59862d9917147569052d8b4753f36422a9b9412968daa20b327e2de215311752cab48f2167294468853642d22d2b6a822ea14ab68528b512ab4a62a58b494b0b494b0c1ad2b994ab6813eba9422d25a82e2b496b1e4a54c54916914b2d2254d9544fd)
(k 9 15 0x15f09bb32b48262cc98ea5857ca5a6e59c6946148aabe4c4b3a7a0c726e598b28b726e59a4a434b38cb5a498a82b1824a6158b2c65982c6b28732cc5094a1372051554462cb997b2c614f5a4b18a896357c2cc9895134ea598e2d2050902a8a2a151454528a59512cd634dc0bf5a54f2c616d5d49887e8a110a2e5635042d2454810598bf5a4d95456774c53cb989f9410b3142a885083896642b1615256421a455691fa5084fca91fa688a084fd73346afb325d4da9291734fc1735a5253045b45a9594c54b26c8705a46ca4a2a28aa9e5cd370a4ae6166af824a50a962962f89f9513ec234cb21c52c49462cbca2aa7a6e2b84dcaf8a79496e56905293121d4b2da614b294f23a29653d255a48a8ce27459ca594f04dc9b53c59d4129252d691374557504dcaf94b62c4d96614b2cc5094a0b9205155447f65c27ec58a0ac653c1675049eac65b84945d51517c1362dc5f58d3703397326c398338a88e65991531c27ec59412c653c316a893f2c653c850b490f1fa5f8cb95117c2d2af85b56952c52d4f27e4d90e08729e544bf1362a2599150b6a825256931c1b29291502149b57c2f8949411025446c9fab1a6e218b491527e14b17c57ca8996cb85a459abe544b193f2dc15f294c594f2fc0f6255632ccc71510a112a2e4504a894b2cd634dc5760c2da9291d07dabe544bc82847dadaa484dd3d137524a887d9631592c6544a1505930a894215f67415ea094b5b52507da9252d1d5a4a50a5ae618d5645f42e4756153d14b2a2292544fb15159d1d30419762cb3a3a58c11d5a58b16a2c6a096e9f82dab399716e28419718ec5ab23655f4f45642ceac863902b49375442b25fa7e8a8284fd02dccba1e9e8c6a82ac831cbe85f5855a4fd52417565c2fcc73f54b4c56f)))
(k 9 15 0x18b45452aa24c429651d3101acb95f54f06b1661371ad8b26c65cb39472bc5bab2058d0f2e64dab298a7a04389757c9a97214e09b4f446ab253ca513a9280b2b799726d3d2a2235590c19652e2a7a6e0b52bc2349a972afa2a05aa6e358b6a9614a2d42da5297d60c53812e29d975a5250c0a6e4e42e45086b14ea5a6aa785a54716d2fa2ea548bea6aa5a628682dc16e2c86329ca50b38c760c2948a9692cab7825c8d0c604490ecb8c726c5b96aaf8a495f30253c14aa485ecc1936a3ad2544fb12508b0cbad29290a0a74d49d04d90e13663826d3151c10d5a4639365394a28e2d25f4ac9491694949b26a5aa968e9820b393d50416629cb3a7a5a8afa2a13f29c54452d912ccb39fa1352daa5a1a21a4554f0b6a4a4344f53f04693d43d15564b90a0ac653c5042dca39361472a45b8a726a52a7a04a9955bcb1a7a8a8a3865d4f28e2d5690baaf65b45c4b6a6aa5a1a005769ca71792ea4d98eb1a820b894726cc71632e54b3f5310136cb96725c5b8b49150b74fcbf57c69c5b4ac8609250f25449b10d53d971351591755453f16d0a796f5c5354c40a526cc116ab494e2d24d4ac8599590baaf65bd312a24da8e2a25a45484283a9252749b029d692cc9894a63a968e9b20d78d09154dd3d57c3f54b0baa4a435411250654b52ca5d50d4fc4fc9282be9f96a0b71365aad28695eac8b69690929821952ca16a9294ab4a1a05792557d7d2da8aa9e2c6060c711522dcb78de12e2dc9b2d53f01fc9d14a2c25aa7a8a851ca7aea7d85d46cb423f414ec499715f5647e9494fd4b474d1))
(br 102
(k 9 16 0x15157c6156309494a16323651cb3614564a39829e859cc5aae5a4b78408afae6b1a4a19957cb09691b28a85b498ade18f32ac599b55d0d2c260d3f0c18b291514ab7902a88598608b30d94553d0b32d24544557b1695955116f4fd5f06153d55c306afa921852d2bd965544294928b30b4abe868b4acaac9154dc1735a50d0752cc29cb7a7e4c5412fc4a45a4b7ab2183102599315040e65285386ca2a3e83c8b18ac94e60d732cc1415bcb1ab20a52ca94aae98a7a169294608b30a5166ac816f295755c4bea62a4a1e05397362cb0aae15f5bc275572d2a48c99695442d2caa8e1692944f4b313d2925a43a982b684347510e17b32ec585ec7526c2f64347929460b0a0afa822e25d5474356956421aab9690bda9255c26d475c5313ec147314811412e60a743426e4d9f6ac8f21592e29e94710d504a48a48a961413631c795a4a51292c217e65c1ec5757c4940caadeafab286a829f8b88584d94f42c28d8d91369f94745429c0f22a453a9251d71054a7a5a5294c4b5)
(k 9 15 0x7304bb0a08131225cc5455510730fd5cc57cd912e9e826aaf9662cadf89a8949fa53814ac6a4a0c55f5150c4b0a7eaa21822e6364fd15f2fa3446ca2a9ea6e50427a5a94704348a8f6af8b493f22ab79473140a385189715d6927e5aa1a68830a57d394349282cc50a1e8a972ac832a294b289b6cccdaae9f96f43402556f304b54f462c0e626d6f4d403989b6549d3644a4c14f5570fd5250f029426557434c13ec09e93a5a9b2a0a621932be3e93105d460a7aaf85a44e47f1821396144a56929d571851b21b2b4ab29b814a548584afb2a5aad2a0a1a13f29c2d213d2a259b065fabe15f2c668a8207f14eab836462aa2c982fc4baae544099525572a262b0a15120468814a6c8a1544a4b061a25243155157d694dcfd1631632be17d1422be46a6e62aa29aa262ae52431460aa213f2924182d2305491ecc51151974fc9b062d150a898ab48fe0e5b5668ccd9364fc27a5448a83195726dcb08b4fd8b5bcbf57c2e257c275492a22b2524b495129c61547304182182b4a9212e2cc4c8c151c2dec9826c5795f2e2408c15a551314524d13ed1d)))))))
(k 9 15 0x1592622da16f4f4275354c49b82a2b4a6e4f85d55709aaae06ab2e5e823cd5172c1a965456d0ba9774955925cc304356d26c0fa8699a159262c595609aaeaa08628558a889b2f486a4a1ad32a4098aa8852a8243418a316584bd5442f54b4956d5a4274669671690ba8bd5b4548c552d251414d57702deb29572ea66ada28e2eab6a1a10d5d417ab684c8bd2e2baaae0bd5b42d2528655d54b3f4316ab84356d52d354c4c329c4d4608ab1255641693555f04dabea0857d3d56426c5e82a24fcb4b16b39565999a14e17552c306b4ada169282ba9fa0caadaaba7a16d52c13a4d8bab162e5574d4bd4c455c09d52d2504ba9655c12ed4a9e9aaee15943452cab85e8b39572deb6aa292ad20c1a9e29e4aaea17553c0caba8b552d0d2ca16f17a13a4caae9e81752da4eb16ab855d712daa5a6a989865f8645591860b4a8e34aa795250d31055cd51575946659333455ca895f15114ec5852986ac80ca1325d4b555ca928698a7a296504595510a082d2389262ec59a7eaf84fc9316529d4319914b282295752a2b699a3165dc57cbb85dd6950ca899a2ea544bb986aca4a0a50f2ba82e5572969885284a98614b25cbb9572e54f4d4cf)))))))))
(vacT 136))))))
(vacT 151))))))),
(brp 145
(vacF 145)
(brp 133
(vacF 133)
(brp 121
(vacF 121)
(brp 115
(vacF 115)
(brp 157
(vacF 157)
(brp 151
(brp 100
(vacF 100)
(brp 112
(vacF 112)
(brp 124
(brp 110
(vacF 110)
(brp 135
(vacF 135)
(up
(br 125
(br 142
(br 111
(br 102
(k 8 13 0x2cd5f2865a42d2af84daf62158515f28e5a4a185a49b5f575029d1b26cb515f15e26c53846d5f286438136c197114ebd94316f11b2de4dabe3194a32e2f6a382b2a7abe116a1831aa25c8578a894e2542bc5ecb31432e5591752f654547514cf15f28628a14f5d440959545970a529c169544af84a8b95ecaf0a28da14ab8a9e29c2d2af9432a243ace55857d8514d2d2ba8ab9691751512d2ca8538570eb275a52142742faa8a365a4b496f2cea89432ac9502e2a894d1957517452b7a29a2d65bcb9a8a1571943025d5472de5cd456e40cab16ab93a10a8d84d865515a52241d657c6cc4d85689b3ad9518c1fc2e48315e678a291b053a3658451d456cd4d0671062de29c9b0792a25158b2ad7b043a8e1615a48da9210210a28ebd99746d452d4b7)
(k 9 15 0x54485152ba85a5750baab29085a4a911a11abd94326aa285b8bab2e31631655d4f0911522148718d5125429651da526a29e55c570a2b2e2dc515352bc255452ae3b89f10625c2ce57ca5a52438ab14b16e578b95d429c5a51108729eac812e24443adab48b6aeaa3821d472be5ba365a815128a5b92a2349105b92a28a529520be8c62be644b711aa885f5515149d0b696960d4b28a56460d4f2be4d8a28e630e5b4b49571832ea2c25b58716f55d4b1872ae5a54928a0c693a5855728a9a8c613a0758c65188dad2a484c96f2e24a44389b514b72d4bf03784fad24289b029c58ad21615a4c888a42aea0b119ea59431571bd250ab90a2faba8a68ab89713ea5a4a4e8c0969055c8d564534ab97d484236ac95708d1c62754960419e5488d8b92dd69614534be8c88c586796eb497214d6443c85bad271aea4a855ca585c8ab50ca3ab217e9e829c9b16e55c13e2ad8716e55c8d1a51575f428e398ab2ae46b02a48a794704ba9651cb91c62be53ca49561c651ca5a52b494a07712ea58c39570b317e255815245b54714b2923060c6a783d8b152c9714e2b25854726c2544189b1694a4316b79570ab34ab4a925b8b0959296a196a6082754b051c5ba3638c438ab5642ac4d8b7286b0aea02748d5245594a2d425cab8b75d4c101545bc56b225f429ac887a5b922099275755440712544cafa234166469430b315e2ad51274584a185b99d302302675435d4b5514d1))
(br 113
(k 8 12 0x12aa88b505694d6445a8448b096aa296e1512bc2357709361d4b1772d2af9511512bca18ee51c2d42ee5bccf9971cd7500c63992abaaa2538909510a52a25a4928956f459c5ac2158914a9e94304a98936abaaa20a8aea4a8a551d910d2ad20b69614a56951c1f5432d4b7304584a88245512f4688b104285b85111a5eaa20b95449aa8a57842969075a8627a5445690aba80eea5aee2dd251512b257c5a54d0b796e159285751745d54f254c10a59215b4a287f05d5771dc5394750c51ca2a6a0d29755a54729217515e2a91b514b72d4cf)
(k 9 16 0x28a2a25d4c12dc0995445ba8a304bf04693617c5448716109b13a2ae5285854b05daae4790eaf9450bab0e12611e5d48755cb3aa25f8514baaae524b08ba945544544524b095162c4d8a49612a243b2a2924f4a891b57cb733421c0b521d6152c2eaa1819a5f57519b6659f1820cd664a493562c5d54f55c5d4be8ca9755bd5123c19ab085eccd5641822ea5aab22ea55cc6ac2a78b0862ab20791225a8a95b54b0c685690aca866aea2f6334a798aa8a361a532e5baae59cba9612860ca4896a3145d430a1f462aae8d85ec544bdb365f5572c2479521662a246ca905848b2a2c58a195117c65ca195121ca7335450c2ac22c21612b2a5982c685082da23c7f564b09352d42d4cd182ba89a8ac8bdac259832eb9a362c255c8b5e5450c48bcaf627cc8b162ce5d465c9f32243859d7b167634a28b097555d4f544b933c13aa8825cb516f2faa88b7967514af025c632d42d46297555c13a4384eace0c62decdaaea88a889916aa297e15f55cb38af9452945e8b0860d5f23c5690e2ae2ae57d6117515a0b566cbd8c128631ade28608518a15abd8a4912d2aae37a224bd8468793144aaa24e8ab9690955445a4a890e14916f5457b16aaf803cb162ed69315615348114d11210a584438d2a9a40a8a5b99a2860549425a8548a1314850b096a34405d25ca916a629320a12d25a8a90b50b3b56544c525c2d42d4950bb8f222cc551cb704a96a34407925c4596e2f65dcaf132628ae0a6abe514b70a8abe2ea54460a962b25a5450255a35456f65c2c45682ea625612d4a88b212a3345a82d4bd96e1da2625e4b52a5750cd34a2d5990bd99aa8b8a28a19c33456aa24685a982ab91e16150c16eaf86282f24a8a12dcb5182a3ad20bead2cb85a57d17524d770c551d4b05e547147315695152933ceb)))
(br 146
(k 9 17 0x5b44585e8c548437c5b56905bafa9b8678df12ea59822fa5b45e94b02ad770da2f57d177296b6ad27282be2dcc138c156608b537c1825b89b98a0c123462a967295e36412e5ec1e4b498a09122c15721da316d2e25a5771e42044b8c52ae4e96e6a84f4bb36410e14ebd97e1995b42ce4e88b10e5b943354df013abbaf65b816eb9ada6f8e316d0ac96907d5ece52dc2dd4318a6a85b45b9be0bc8b090e3d8b72a4ed33cb901e4c52da4fcb7aee0f20f25d8b096f2745a96e09d15925c5397e6c82dcbf09b8b760cb7997354df26c1562a5670949595f4534b69975a4558be84e9292d4a6825c9d2e65a49b840973306a6af65b98a0234b737cb533caf5140772ae468af5b4a18a69592ae5b85e9572b25144084dc6f0c596d2c2a58bd8b559c932bc13720494a9a1321593025a56f4dca6aae31a5a4b697d1293062d465581264ac96929a4a4c1af64b85344e8f212a2ec458935a45a85d893097126b4af640a8a5b98a14529a4d4990ab93a16155cbd1bc2daa594d13f2debb84e92e4f9b21450a592e59cb905a54b2b2514632d45144e97504e975514acade55cb72fc564296b793e55c5b9826f85a53f05ba8a16d2a411ad29693153f5845a4515770215452ee304b75bd5902e56d2b2ba85d57d1755b42f55905aad243b2e32e29a5f45d49750c4a4a2849b1662825cad18208d3045a9c65156d085182ac8c1adebba960b55a418ab0ade27e504b90a90b728616eb696a17d5d4578b53154559c1165d46096e27e13f2a460b2228a4fcac96ab68ba8d94d40c55654b08f4f42fabaa6a11a3154565d5733ceb)
(br 144
(k 9 14 0x2fc2ce578ad1692dc24c57cb74a4cf3ac6942dc6f82d2ac9be3ad95214be814ebd95f2ac56457d811b28d82f6bb96e0a195f2ad8137c57c61c8f3ad7d25417e4681831262ec812dc67ac27584982fcc09260815dcb7584e9314cd059caf6342ceaca9a26411625c8d29a5b85f8eb14a6c8e90b396129a29aa8af64096e1511165b99e15610229a3165dca311e4997e0b52545981c442b165399e6c8af0338498a5314a897e2625cc4480c257ae65a96e7482dc55b4a0ab204b991a1672d65b4812e6be85b9160b98812d4b715202ad6f2dc52ae615665c59cb699e53481234af0b99120ab16e538cf5ec18359ca75b414e528b765d1b0b39662e45397d17d29e5acab16f0656942d646857afabd96ea89be66a8a2ea1362865448714b11e2be608d2840afaa68a88bb862d5714e26c6328c4388f514bf047a862360afab25b4bb98146da5047af6bea9a0b6a9abd8b509b0892ae4394d46c31573514b73341435b4b50c297d14b5b4b52440a746c4791a5f446c4096a11b29cbea9a08b664548be832eab961234b304694e2a4c546ca8a8a66860447abe18ab09670a59516944a4c55b40951322854d57cb0856479159284e30acb2e25c8f5d409916e5f8a12fa5484c88d152284c5514eb33ced)
(br 136
(k 8 15 0x14133d51069539304664d29492826694a04d99509333ccd5449c98a06798228cc6aa218309b10ee5aa23065ecb719e6693935438c29ea897206796ebd96d0bd92a26c4e96e33c5f8f25f5510bd96e2ee5b462cbbaf653ccf17ea099a03caa25045a99a0b710e6d4cd05b94a7197e139282548a118232e1522d55723c504b933ceb5d42be19530a17e2cc5bb4aaf8695995ed5718d18b5bcc29712fa0b765cc28c298d59d7b544175332d2ade372b0846856b726a97d05489d36a365751570b397e2cc732f66aaa2b699a05288d1512ea1a523d5f2dce33042ae548ba96d2fa9c8548c1544cf06085d4bf365570b69b233d512f41675d55119555c5ecabafa0bd2fc5b97b10ab08518ab97e12a2f64799e0bdaa25f49514a5d4b75bccd3ac17a2de66aae98a7a2ae0d538c6c85c8ab96a6fa9e17d2a4bc855c9919e6c82fa67aae584b53ad35)
(br 141
(k 9 15 0x2ec5f8b90539be2fc5d45dcc5af65b99a17e2ad390ab97e29452cdf05288d524a599a9882f667a9e0afab25b85b85b8a95dca799e668152394b90c18bd9772f4af96e2ea6799aa09390b505a99e2dccd2a298ada7682dcbd86797b17b2dd77067aeea799a2a20695572dd85055c93694d90a716e544df3343645ec5dcb7334e54c54d02aca517216e2e414ed39832956d2fc0ab91a26c932fc2ee534a72f614e2aca7aa23465499e18d29a60c0e21bac249af62a4bf0a086bd7d55d773165b9ca08717ea88a93a45ec5c4c184d8a721d6d026ca529c59c5ad4f65cab053ace2d6a3859d8328ed299716716160ccb84389b51cb50a39362bcc5af65b8cb8458b351c12a2ac598a75accb85a97b51cb733cdf33414a26ca30b990e2d42c20caa6b4a08755c4d96a13618c5d420d77316a6af65b99a16e21c087584508bba8254823d6d1325a9720b09772ea43952042aae438b595166ccb98b2f6ab9260b72da5a91653811aab90e5dcb3334cf3b40ce316ab8972fc59c2cd4737c3066f9360488b521cb90d297d59c5c5572fc2ce51ca50a3a9659cb937c0861aca39be4dada0ab3342da3349b08d2d65a4852e43345599e2fd51050b1a234bb8b49ca21417c4a9832e2c5b1a15738cc1aee3165dcb4a522ac2ae718448b551c872945445ac62d732e25dda504997119ec59775ec5a99a17732eb98a68b6b065a45b57751c9b2dcd50a513605857328c9b14a09b60ca699a2d4284b48cd394b715e0b39571c47492626c55cb494a2bc5b97e2f217729e4981c4428b55dca7334cf31545)
(k 8 14 0x973acbd1be2e46a8b70d8afa5bc176bb85ba8eb082bc8752c32e438a728e2dc5eaa26686a8af1d69c8a895708752c52c5b862cad544b914b5bd310d299a19a19aa0a960eb33c2d4d54e46040b92a4cf50435459ceb4e5753b41ca31412e2bce5604c52be5b428e62ad2949d606cb1672a623542da545a50a3aa2be8ab0c597d5b4af80733556d156b3aa252d413354d0cf0bf0559aa6f85f95e33d4f1d606c93a1a72fcd52942c215933c33c4e88737d752d41bea79ca5c8584bf161364172584bf37c23c1beba972679d6ab8be95f02ad4f2e4df16117633c559b2394097264af8cf3acc517d1792442d657c8d564d554535))))))
(br 155
(br 117
(k 9 14 0x2d4908a695916a928a694716160455c17b535692c612e285451fc564265455bd253142be408ed1152d4cd0bd29a64429a8a949242356628ad1ccc88a129abc9320bd2be8a96a2f62f6b19691715145e53550409d16ac6a8a50426c3e85a55709b564972f4126d58b48ab8c513249942a6a4a6c89a92127a2b258ca78b316a9282f4630830d623c3d96a2dc11e5ba4a628a286249349428c15aca9290beae2929266289e86295151c4985455f0c524c3154745403c9064998a9292e6895e1592c65a45145e93d3641393149934422ccd1fc13518de30d126a18a3643446c8c621d4566d6f0ed28a284e30ed4846045e84d54529e61c6ad4d17a379322f22d4b736416a5b99a0bd1321622948f1fc5ec1cd2745e932a886257d4f56f3451501bc50b02564bd06cd691692c2a29632b23f8a2ade5b8598598b7acebd83f96f16a14522a3f8584b89695ec5aade3198a6885bcb1a6a7184d49916f2ae5ec55c5854d2de2f4991bc18a5e835662ad21ab3142c25e4c55ed452aea696e6ca4a5f8152768cd514242514bf0c116a5a42d25a8c14a4b8826cc11ec26a6085ec9a9d25f8c6528685572c659c608d92dd250a685148d2d42e42c226cb95f45f4bd9812de2debca6a3197e05f4bf27456aa226cd109b0d113560406b26d7b14d0b9302beabe1d29a8c65f8cd2c40e9316af85bc6555f3a4c5aa255cbf0af1ec0a8adec59790ab95f29e718a79452d25447f3a4bf18ca518b1452644f55f0c095a2854d0a88b0b0e0995856707357cb19c609959c2a2cd9631512c6c597b57c7f0c098b57c2faa894526431ade5f8a6815c7357c5344f4a696130226d5f28e468b5334b7454df)
(br 113
(k 9 16 0xaf1252dc2be488a32429295eac9130499594949a94d53cc10a29663042e428cdf0599be28a59d4103ea2aa795ea882a2488ac9255a45448a93e16918d4f2bd5f0c115e484488494af242ac82a8768df46d451ea0a395e275451da8996e6a815f44d3d28a2bea68514a69413d489ace5b89e97a6c816944d3d28a5b85149e96eb38494b92ccd10b48ac97259d1329e58c2f2c6a6a5388a92509aa9e5c8f537c4549e92526a0a895f454bd5e42b26face57844d150a73d4b7304038ac6b49392bc29e578f50df14f60cc98c6578d62b55105e4af2e428c58c89959634c14d444cb73545140b758d673d42dd133642e457815e898102beaf2a79454555113d1672be58d1524a514b7344ab09e84f55f282534f514122a4d5133642bc1b2a294d14537c768a2b2e1223d4504af1b22d23651357cb71450a29635e5151b29a9aa29a29a2261eac4a7a5b816930237a9a4f4af0579be14d634ed2dd5f0364c0af2565632ae9a9825082f40fa2ae4196718ca49631320b396346ca39aa57a8a1672b2524b19b22b2524c13d40633546c8ab132a2836545455132dc29e8a814a565632ac5b89f01aacead2ac95e92abe29e2ae564b9014ab1af2a79454540b09592bcd551457c4c8558c12bc53ac689a6a5a82d25e55126a8a8af9894942d40df13253cd55451b24aa281823565aad29289eaa24d4272604c2a2a4d45685f42b4beaa24d51515f53457cb8989494e90294c0aa22a46345aa6a8aaf2a786a8e50d54d454a8a5786b55124a22a9e8bc951282302ab8b54d42be9293556432a5f4d68be8ad3a5510b4abe9282d4e918d5e53553c4d48da8a5c8a291514504a8b5634c11b29a84c94d2926244f42aea6a2aaf8624c086cab2b19454d4a144cbf)
(br 123
(k 7 14 0x26c22aa895626a2e559055a4a1833053509a942234be94d1ec5f4a69566088a925344af1510294ab5ecc4a4a5ca9e0cb8c599d2349b13d0ab23411a3eaa25c9aa2a22c45c88d17d2d4d1514052ac65584d88d5ed45053ca69065589f055961514a69360590a75f4ab5451533434408d545153349a83146ca4a4f49a8cd5640e92ac5a8558214a529a46855aa26f99a344136628314ab334d9514b3)
(br 95
(br 108
(k 8 13 0x2dc508a8ad2628b48bd8b76aca89aa14f314316a7a2a39a5bd8b1344a8a10b8a9e62b1a282ce91a0ab29a6286747918a29e37dad11e6a8ce8b0a9a9293a24a2353d0a89a54f416961c2f2bd8498ab3154f53457d3d4542a453cc513629e564ab08f13611ea88bc8a311e629261aa24c59ca8b060d11be5057b2ac504bc8c520ea696ea299a2f22f229d5915a15aa0829e4698a26453ca095aa88a0855a9e0d55059d1812e2584504b88a79412ad8d1830c196abc941132ce93a08f18a498bd9831565b99aa28538cd1a212a2be5a4d55053d02dd5f4f417124c5599a18f1716354f2354545513)
(k 9 14 0xa892527417d53c5f5251515045a93aa289a9722a24f49a8a695f2a20c6534244ab60c5344957b2a24d49353c122a89395645042654f0b4a4a06d0de4988b53cc526aa295e10224c2a28da8204998a2dd815e4a7a8a5346042dd45062a9aa7a2a4580ea628b7514b5334136a29511820b0aae195205514f4908bd88d087306534812e6a299a16f3062f6d58c298358d4502644db0a2f692a8a44c9d0c697244cc104597b2a2a299a6a9da05c9455449a8d61614d4a8818caf58d352be26a55a9e5142c69aa26c18a8824aaf95e5455928a116135514b544d6f0acaee5ccb48768a766c515830b487f28a5395615611a768d20c608d29e5346322c444116a795924a3797a0a151419c47840b06a79565798a1662825bc76abe0b2314769412dc51429a514811fc5ec2dc3face314a72825599a72857c2f655aa28a82fa0c6ab9695443225a5514f5150831361671ac22ce918c1caa094b2ad252e454417d604b4abe929350346b7abe928b7a6a578cd5642a25f4c194d45460ce90a886aa6a8a8ed29abc84689a9252fa568be99a26a284a50c697b4542c650a4ac1854515062d5126a8a94d5e44d4a129cab53c1ccb18b509d2e65bcc191b0b9b2a5c4c196f58ca50c5ade4d8e78204529566cdb704db2a5c56f09b1630cd26ca51631365b8578b51da58c394578b21ac6329c53c69d631631631362ddb54941b758cab46d835ec0a55f56316f6042d42d44695e2e5614d4102668529da13a0be9324e97206b26c579aa1026682cc74afa234675692951505b93a2345c8b38c1956668d546d51514df))
(br 102
(k 8 12 0x2dc1ec58cb084d8735c4b71528da8a11b1692c25c4b7515150948a526c538a292927a5c82b972418a70af14e4d9291f474857d3d0a5514b313d1634541a259d4505795f60515534735452cc5799b3068d8d962c364545152b23c865d4527a688a24a4b70b094d2e232e58cb30af59d4515f0afb4ab1a220bd8b760452a8a908578a89452cc2dcaface8a8f6468514c594e15eb389e8294b5514acac62b20e69e85aa8ab79970b39632d2a293d16316f32ea296e27a888a094b29224246d4507f11560c53a9ebeaf629e59cb1a36a282b5952e25a51518131616f514730cba8a48415d155ecb7062c7f654c196327a8885994f2c662d715ed6329e14e889216d429eb8853ac65bd1b15abe8cb96313d5bca7ab2a88544b18e62d2cb8454528888b714a9e8b20909eabe85ba2a4f47d26c15116a5a515252504acac6534b357cab)
(k 9 14 0x9d2c62644696a04e96a4d8468c19714f4ab13d264a5026c8d16a3e831653956b38ac8b194a28ac094d284f517d24a2f22ae2d58114a9a8be9352525a429ca54f41812d2afa4a4d42d25f4a6a4a57ab222a2d2928be94d15a9a8565250c69169a9720af8abaa2be8bca6a8a8b498314e9294aa784d8ab0c08ab26c6b0b50acb1a4f4be94d2ad6706b0358c62dc9b1492d413e3186f14a2dc830a894e2e465c52a7a55b161972deafafa2acc6ab24d409b27c559356045ba9a0c6abeb894d2b29e9427a9820beb0651cb49360b197160cb494726cb50c59631320b515cab2cc5f45084289d234cb8a50b08a3a36bd818d832deb196a1635bca396e4da8a0a69424d8ab0b193610628c55abe58cb794726c26d8b1f42ad67090939294949425b9ea03593d29aaf93528451c564ab0ab2849b02d2a6a8aa3828a519422b96e16e28a14514292a824d8ad2d44d4a685ed4d0bdb2ab78a893527c52a8a5995e13e0d64445295628a0c63594726c27a608bea422d25851516318d22a5a56f09091518c6b26d5f0514b30d6468444ac8a50ae1ac8d2ac15620c7d0ac8572ac5f45f488b064b8d631aa20a8956b185e51518d5454f2b25153515116926a5044895758c4842ad6f564a381344488d60c5ecab0c6a296e5c9aa24a1511569e8b54543542d4b48af495590af82e43eafaa894d45416965c559835f52553c4549e8d5a9a0ab544a082a2be9714553d1835349b0b71560b7156a682faaf9512ad3d4547d0ac95129a558a30b196e544a759cf505297d27460d630ab14e8d85396f1832de51c7d2f216a234929664d846c8d0a395e5ed4d0beb06264b883558314ab48be9612d25588d4f4b7055afa16e2e45984e956234d5040afa1a35f49745551514d1))))))
(br 160
(br 95
(br 154
(k 8 13 0x33c52ade14ad39be38cb51da3543ac274973646345b4eb0c6adaa78b6ab27285c8a50e30a537cb50e916618d09d664a12e4759ca09d2645dcb73641322ee6585b9aa5a838c60d612dc4c868d752c2568ac96d0b6b0633cb7354d944d6305c96f2b416eb7b1608fb0eafa9e09d635592c61952ea6c8549da89aa20488b697d2d4d50d50d53946f95e3642d46ca22a7817b60d6114abb8b73ac62cb0858471838d6d365832d458c6357730e6aa269c832d6306549d2dc6788d1326c858cb738c08d306ce96d364d504396a3542c65aca91612d4cf3b545)
(br 182
(k 9 15 0x18f16e16e6f8d95d44e44a45d86ca3e5f4cd2266a85282c26c86ca36db9732de5b9772ce1831c65e5831c6db8cf2dc2c66ca265dcb390735545071aea1a2365512d21b20a5252585872de599312ce6686c8306b195f36569167544d54f41fc2deaf91a2f42f6b38b494aa785ccbb96659ccd0c38b723cb38545873162dcb3b5a2eceb055b4a34a634a94c42f62d4489aa1392a26a9692940baade438972945f4cf3ac275311a72de5acb38498872faa58a716e102187205612fab499a0a92946a89316e08717a568d516ea89728f85ac2d25296135ab785cabe16329a29443a620ad13a399722d657c2de634b35845bd1f335b72dc2de235590d095624d6329e14a2cc10e58ccf4c49769c62c1692345494aa78234c5b1a60c5bc5d966038b1a43a3e668c18a5ade0d9634a681c58d2ded891a18358ca696e98b0e8d9ca06aabe9f9630a511333c0b96b58720e284af8a9634bc8dbac68996a18714ee588f2e647cb399aba87598d0585873ac3357531a8f8b939439659ccd29e18361c5d44b98b69cb39d631638d135440e52ea718b3a3e75a721632ea5289b1722a44c41964bb4e0b513a2a5632d683a26a29da2ce53c2ceb18768bd14aa59d605c929294df19e2c659c60c71b1e564679d65a8718ba8cf1c65e89496f0b938c2b45bd872ce1c65bcb73acb55a459cac8a58a594259cb905b94259c284b399e759ca16e16e59d6f2c26c82f2768e55dc18db717759c14a658cf09f9632dcb39be09f99e549da0dcb1a60cd094259ce50d38c62cecd858db714f684354728b763c69cbb9dac192efb8284baba6b9860cb719e26cd951525)
(k 9 15 0x2c65bcb39d60cd5a4364758728d94c5632cea681d638cb48d944d631ca9e8b085e8ad0bd252bbad216a3940c64e8e33644c86c8b38a139437a6c93a2d4acaeab1a4a2ce26c2f26c89b274183675632de614b09670b78ae41c564b096f62cb393a6a86856316b1ab306b1b6e5bcbb96733417758cc192e4c4b39daa28a283ac729734941ca2acdf1ca5cd454946759c1613b46aa8a4f453cac8e50b311e1be1aa49acea2a4a4b862c89a8a4f415ea28e5494a70cd1a228a534d913d24a24a58cc39be2727694e13d294768529be3645146c91123e6a92e4d82e4ed19a28a6c86586f91f18c4f43acb19da6792e0de33c534929b237c334ed29c1d637c6ca4a47d672a406cab2929d662c46cac86ca26b58584d91d61b23549b1831835151b0b08fe2c2c1a4ab18a68758c59b20e54c54d0b91b292ac6c383b43ad2558cb79455dc2c6163584eb0d90a69a53ad6114a1bd454948face5baf616f32ca79630b544c152a797717958cb90bb967204b99633343acbc85e4972e6bd84b844cb35842d579634c2ab20cd2266a8e508999a3acb704fcb18e5634ba985334ed5340c396e66a260564d52ea6c96919a89ac69e813a2d4a15d4b48ba9691b2ac82857517558cb496753d2557c316615590b39d6a7857cbdaf262c5ad7d1c6898061c873349d62ceb0614c596e66a26a684d8df14e3a42f25b9853541752dcd90973b51320e59d4505bade59c61cb385297aca8d38758d9316b796b2ceac85d4e319a3b42cd6306cb1612a294e35ad134f551)))
(br 85
(br 111
(k 9 14 0x3dd690a1b1e4d4b507f1524d45b9ca074967235692bcb50a10cf196468b713d2e4e51b2ac8be8e51b22fa1365649a8568892dcd905699672ac67a8bd98d1b20f533c5f456972ba8234549ca14a6c8365ad6356305a9023446345f4468ad65c6897218d2fa5a8d915a52ad2a784e859cb509b25c8d0b9afa053b16b396ecb83dc9b06c96e3449d09b1672dd4d0f705bcb75cc1ac5992e6a84e9a246af605399609d244d120465ca78408b70de2956725c316e3862c4d8a529da732eb98d95b5450b68b72a26685cc32e5aa9e578ac8ad545350d919a0cd172d88be99d18b10a1aa4e92e18b334ad5ec1aab685729a2dac582dc9b29e13629c67b16ba9b2a882a2deaea06b3545b8b55b4a6a727aa3e04899a5982dd632960b196ec694b5d5310e5163058ca7af67b90229c18d58cb323e4c4b73354d0549962e45b82e4f71691720af2845991ab685c8b35442da508b332e5b9aa0a795926c2e56d1632d6a89ee1360711364294a5382c67b93629c58d310c6ad612911a7b8a758c4d9972ccb73354546c1421acaf2620a74c45999a16713666829cbd89896e10ab399ab1a7a0b916a2754f09d4c5351972ce5a417d65d6914aa78b949511)
(br 113
(k 7 11 0x2b4b715e659ca1ee5a8cb9ca58c62c5aad2578d95642bc2bcb51b215a1967285b9b2b19ea1520a92bc679ca3643643dc53b1ab18a18f70a71ee5c8af96d2bd6953c19e3656d51459c5b86c9691352ce57a9e2e41a719e31a61cd399672872a6ab1a6288816e6c9690c394e2dd514f45a9451452c60b74e43645ba8ab686cabe0a50b38de5b9b22e5513d42c62bcb51462a428a1631f5392d4cf1453542d44e4af9770a51422b5632dcd94d513)
(k 9 16 0x16d0b996e5ec9aa8a1a2a88a689aa8a544a31451166682eae28950b194e9e82dca794ea299a05b94e6693d05395a9aa264940ad53d510b593516eb19454940ad5d49e8bbabe5b49aac608526a53aa2899ea6c85351b0bdada888214a71522da0a7166bbaf65b85b8a7444cd02054f4948395e0c597728c5b4ba9b211a5a82dcd90c5ada362be96ab18b6a8a929ea72819d1f419e48af22e6b3a8a578cd2a212e0ad24458ca88b1a4a7a99e2264940a511ab1a6a514b50ba89b29442852a8a534cd14509a89b58d253d4a714505b5632a29a8355872a29ea2619928a899ea1752c22c6b7a7a3d408d29da10c190a5dd752dea299a5b9b20a296a544514cd2dc152a283c85447d514514428c26a85a431a4a4d44696a0b72f6544bba8a4f4cd2bce904898d58ca28b18810a1b32568fe2c665c428ae1752c64b8b196f59c11ab193529c5b42446c84c975665632dcf508708728412e2b8408fe7485b44091a28a5482f8a1234a68fe33c2c62b92e5ccb759caf0ac8872c657850cb98ad29c579673341635b56f4c5110514284535315b48d29c5485393116308f3345bcb197730e535315b45b4cba8a5ba361422945a4b9054afa2ceb6a8a16d514f5262839ca6582fa5a8a6a8a928bd0af1632d6a887129a4f4cd0af0548a10a29422a4e90a78bd27a2c65baf612eb6972928bd85b8ba94a4c56d29a8d99614d16111eb696e2a4cd39414ab68c78b73340cb1662b853b422a22a2b8aea66a8a47c0cb9364ea8a929b229a32e53c47a8a0a28cd674cb0a52848fada0b6ac631a5b4be98f11aa7a8a47d510b4a4a3349e8a784b8d9495451590d92965283654515e37ada28aa89360cb09c89d16a8f95ea79454d42f65b4e514d23e6685a52556432eb988f1b21975cd0717301f57958ca8b5e65d1b514b7354f7)))
(br 90
(br 146
(k 9 13 0x16f5b4b385b8bd36236419633d6d5d55f06786790e3065f4975b40679b2d29755b4f518305c8a56355f0d3aea6345f5975b54f0af3322da6c865cbcada5f45b4cf0d92f5755654b18b2dc7d142be9592da678c68948915f459cc596f5b457d592bc2cebd9435f4b69961c9264c5a86be96d33cf518d0632fa6a9722b4b68bd0b72de7585b4b92526f8529c66597d2945e8b72da16e718b93440a74d56d029d352fa5c8f52b43ac7197a67aea09718b14a2f44c96e33ceb05b93a0992dce319e7a9b2b18c797d2be6342be1296358f19e5f59f362b68be84696d071b3aaf87197a57ab21aa38c5f4af8355971c6b695e067afacb8b68d996b57d8d2e54f0a794a2bc2fa5644a4b7a8667aee14333c57ace1965b41f45e96d15a7182f5a52dab09592dceb5a4354be825cd527416133c9490207d58cb392e468294cb19e17d13ab396ecb829c7586a9be4d82dc7285b9aa658eb1b23e8674f714e2ea2e24a4d51325b93a15e15e758df0be89d37cd105b9be0d2b0a4799d3dcd52357b0c69972ce2523782525b86f59c31e3a86319ea792ee181b233d7516f3956766c316678438294f760db30d38cf2f2cfafaa58724a519e2d632e6fb16675735b545)
(br 154
(k 7 11 0xbc8584eb5f4275751a70ed1c65dccf05696e6a85e4b6abe718bcac25b8cf3651358c1773ac36474a260caaee7586c86cada89b06b089d0b716332c2fa3e9592da679c62fa31a5b4af0af5642c633cb710e899aa9c816e6c9c60b71472e6578c62c64384693265853cb597330a7685b4832e63c8af05396e01b4cb3b49769d6333d45)
(k 9 16 0x56832cd50d52bc32cb953c25c2fa4799e7586f9751aa2e4678b70cf14963417a6c8cb0cf21c5caea98a360df61c9f96305989f0a710e4d8b737c0ee4688133d1b0911d62e4b08d539438c33ceb4e413f18c2be4d810ecc9365c9be6a832eaf96e10e1424d8b75b423cb68813ac1be5091f11e0c22e646c891291e4b72865286c42845688f936af94321c286438c65c9961772dc32e9f8610cba363dada12a23d1329e5dcb19062b40a146c615b42965ddd50bc9632ee8dada0f68f9522c6a197203b8972b4c296d2a438c479592dceb33c28653846ca51021ec2cca193e051ada8f967286439be11e23e2be52cb19672cc2dab08b09635cca72a4a199e16758ca385dc890b797733d592be1126596346cb7335753b458cb78e5056b4a0758d11beb1a5232658cc39c69cada16e26c67c2dd6333c2da6782944c9be32e67a968f87195f0479964d815f33c6c9c69f814275a5238d632dd135d4f516306cad62622d22d665579306d789758c584c1a8e32a26415ebc9613165f4cf13f0ed25d8359d130635790cf306ce98535462c62d6118b16c58cb590666a361732966749c99e2d26f86686a87697d0ed0ca9834fc579964289d44d671730ed2f2634cf564b765c15e678678679b253858cb099e17933d970509b22ea264cb0ed05799a3b48533c4eace5b830a5289f29c65cb717933aa385786316315e264b732c1f46689d05e47d354584cd1325b8668ce9aa469ee14e25c16325d391a22b2b991a0fa584768cd2dccf46d7b0ba99e2ce6a81972dd750d52522c643a0e2bccb1672c628ec19c605d56766cb98866345ccc18c1a8eb099e8985b96108716eba82e5610b097252cbbaea6785d4cb19e7285b85985baea67811a5399e6c8598a5aea674b09be668b1837d4b26c0df1c6a5b161b965c52d472cc8d3551b5b545)))
(br 102
(k 0 0 0x0)
(br 75
(br 101
(k 8 17 0xa79d217a75a4a0928a52f4eb5d43548d84f4d517a1daa79632263d4850bd2a5510910eb3b40af15aa79aa3b5351293d5390a917b3a42da5c8b73d40b726a234af13611a5b4a51e45ccb182dca68fa2351b21420e534b717611e2844683a8cf1f4af244d50d50b7166146488a534446cb93b5450528a94944d56104da8a1452dcf5354d9060d632ee59c252b18b3a8a5b8468a916e1523d8568e91520a1514b760caf01fd7517a949453d42be4d43d8fe1453dc654ac96d66d6701f4875159766d772be58c2beb18f63f83d8b395f60c572dcb94942f407d2a4568bd3ad6114a0910711b4af355111350b0abe5a5770bbac2b682b4578bd584528544713545ca9e4c51f05357b58c534568508ad21d6d0af8a91754c56d0b196d2dc54a8a528b68ac8af9635b4265452dcb946ce5)
(k 9 14 0x34a5b4cb8a52dd453642867285b57311e2a25cab226a4954f16d2e653cbd813a31af64d4e911ea2827a5b45f18d2da419ca2c624acaab2172b49612c65b5830a108914223c9d18c284468e911b1f48709b2ee58d2904a9d213a30666c838fa163274e926c47a9aa296e6a85d860d632c2132a282f56344437a568bd062cb68f22949d58c14d13a508b359d45494b70f509c8af3d51f24a689d617215108f4947a972568548494a92e4bd05b4bd951514b9020cbe9220b692241a728f862d5109a95a9c9467a9aa0eb5b421cb3889af216d26a35ac65c8c69752b4889723542a45ca36a880fa23cb734454811eb08ba997494a92e54505b9ea2a5393b423c568bd11f354d911b28a2365149101c4508912b4ac9aa4a4a295e0b394b11a548791321f5612b48f28a4a4eb05d49c9632b52928a7a9ca67824ac593a13aa2828ea291f32e5788f9ea09d26c29a4a4a11972ccb3a8a0bd96729aa8a3e7a96e0b697d47d9727e2140c62346b10aa285b8870d646c8f9ca5c9aa04e8378d6578b35145c826d7b32a2e4a697d3d49e82da274b916611a5ba8a929a208f94562cb19ea3ac0a89066a9ea46c7595a0a915a72813d0da3192a122508ad056aa28f9066a95e23e1da8889e90a10aa289285b457cb6aea4d4a88d647ced2a4b933cdf))
(k 9 15 0x11a5b5452942c61d2929525e8342b69252443c9da15910ecf852d310b6a6216e75902b7816e1fc549020319ee2ed635cd252e410e568b4a8e16d58d3138c0a6ada5b9022dab9a8a2da0bd07f2dd6d21c3065b95f2941fca285bada5ca367299616d05692215e658df53437c2bc489962c6564b74d53906311b2dc2442dd690b696e6344f55f2bd59048996a79ca10a244ce91a7b96729a08d9472ce4891a1e56d26a1be06584d9be46922b69352e41352bca32cc163635953065343947b8a318329a6fae606595e2751351c2fa5b442ad235e5ccb6ac618358d4d46cb7514d509e97a1252f42363a83a9d617b58ca782dd63236af8a7a965c9daba80b758cb38b3b365cca585c86b2e69295276815e8d92208db365cca595eb685cd8d29a17b28ced2dc07d13e18c832bd3535545024cac9221ea514b70518b692257a6a6aa722960a352ce3052ca30feb6a365142967194d28a14d15ab6a3648817d5a5252ea6355916d27a6345b45a4a5922a79aa1735b45ba8a1691692c6146a58fa1b56d38caf03ba9657c59c8f0a39775b45b9c60b7205453ac65c14b23cafb22b78b6a8a47cf5394cf057d872ea58ca294d2ce6f87a8499133542da48a3611b2445146a9ea5999e0534cf244e514a26a41cad32c05c58d0c1ae64d9aaa2a362be58c2c6b79d631a13a13ab1b06264678bc96d535454941634d4a285149e9c63183e99e6a89c87187189d665631670de5cd453d5132dc394a29252ecd9))))))
(br 165
(br 90
(br 103
(br 154
(k 7 12 0x20c2f250ada6a8e30bc9aa1aa2ac6f8e35b5590e35145e465d5719737d8122a5e56d16d1815dd6328a15745476ab25c8bea6216f2aeba9591572eeb6862d810b7b02ba9795f40c12ea478b96342ae5e48f5f51128e0872bc5dd63454eb03e8af37c5b462ca7963166565750cb9472aeba9be5c82aeb79d647838242ab22b2a4a8a17532e9296d1422ea6654738d1d)
(k 9 17 0x5f42b27b972929471970ab564a3a3a09328e8d92519a28a2acf5364126ab9c6028d5722cb1a4241c2eeba82e58b4c42c2ba9974751b3b40ba9be5ca4a2b23162ccdf1c68e8a49390baaae2ac4386588f25d593d416638d1d2922b2524830ba96115a8e9495b42cd393b55f18d0316b1972928cd0e34747aafa0cb8d15f5250eb04bb468f83ac972aec58b34542c2c58b31a324ad2823d890d2b16609255f51d5641c6025db53058b166ac961474ed1991ca0af485450f74540af20e5c85711ede8305592c25159902cd7d2b26f9ee8eaf60e527e7a8cd17221c24a475573ac15e58cdf1633b4306be8bbab29296624a12e41c68c92926d987b9072425148e9be4959707ba4a8aafa11d37c12e3dd1568c2eeb7997495590608ad4842e51d20e76b160ed4743b4455611aaac9490ed1ea9ca3e1d62e4718569ca51446c46c5cb120cb46d390e3172569da98ada46809321ce55b40b32221ee5d57d37d2505b51b514ed2e40df5b54505b4b3514ed3344a44e56d28a2ee0875dcabada08727e5d56965d2507928e8a9d62ea5a4b6945049aae1975a4b096d494eb0d3ada65c929451315d42e4598961722cd111732da5854737c059abe5b575584a29da8e95228a1cabe96d11d0eb5a41ca3ad7d0559be3ad1d56457c24a514eb5a42fa3b4b91aa17d2ea5a4b91aac59450ed0cb37d735648765c3946a86a83ad7d4a46b05729e5e45599617d28a5d5592da0c15b4a2af20eb5a40d55f5972f2ac96d49425d4f1dc1591975f54517d4a4eb14516f5d4ed21d771792c25645b45a465ca79bebea4a7b8a291d17528a76a0ea185b4838b349458d4f14f3d408d15a4095e24c57c8a92523a23aac81a758d2523a2a8af139163494e55f4971252b211e24cc12eaab9473ac2361e4b197529e3d84090a28c16358498b1a5d411646cb309758d452e42ea94862c8b2c65d5453d4252ba96323a514eb3b4c5))
(br 111
(br 163
(k 6 10 0x2c28e8f514532e5146a98569c4756926d7b1452d2584a90b916108d2d25985ca628e9455b405cada644b347535)
(br 123
(k 7 12 0x3065f5452b2b693516d02facbad2584b69562c2c1a9e16d2d252826d8d63c5b4156c0ae6bea8a18b5b42da5cb4eaca4a0b495e1062d255b162d2a78be94918b5656d2342c2c795914a2ea658d9131294ab17d584b7865cc5b4e3ceb8ab231615a948ac8a52ad695ec0b969c31660956ac97d5b49b04a8ad5d42e56d02cccb4956908119ab09520ab2cc234cb4d51d)
(k 9 15 0x1890b957c5842b25d4b09da3d4929360bf474ba97d57c57cb99634d5ab02fd8b14ab685851d1ea494a28a291d24ab69362c61da2956d2a45b53560c5d423abea9229e4753509f26a3540b962c5923e4c46317d26a55ada28a175514758c4ada928658c59828ead21aa03eafa5b52523e2e662d1d03f93653da72ac2da929210599692ea558b94755f564c18e517229262ca126a3725249aaf217d4e51f262b68a2831655a9e5152523ab484c48fada17d4941825d5734754326a06a8b947d6d2624d5a7564334564f504d98226a659422da5f44d5b11f417d5651d0d59755652506051d5d53550d5f21d9709aada2da7a89284ca6a758302b6b368e818353d752da768584b69d6928b78e33068e93e16d2627692511f0b6952989434742625789d1723553518c4d458dcb0ab50c5085fa621420bf2624e88117d13a2fa3b51b1aa4d82f956b78494475350a535466abe24a47498adacb8860bc8c65f858d6f26250c468ab32c5702fa4197e2ac4747693627246ada0c7a3ab094950d1f21c1352ac3168e82accb15d5f65c2367685b5213d41632e47596d585251632da9a8584ab475830b69ea2da76832c570baafa55a3a8f92ec383b47a98b23acc819643ab2ba83d51d0cb5d55f04857d3d492861daf1296f51d03058d34a8eabe0ea04b8b366d9715f5bd8b0872fa5c46aa3eb691a32e38c16d474bf0d2a3a5b4cd1e4514295250625a72be3d4811974a45ca3aba8a28b910e7295217521caf91105f93a2e4b996d09897e3056f0cb65d1d4d557)))
(br 123
(k 8 13 0x16d0ac9562e52504c91a4d4314a1afa21c2ad6d51411d28aac93526c474a293226a1a526c988b4a368e89a94311a24ab6a8a529b215658ca797934a558bdae20ab1326294351515034a55afaac8bea8a928559452fa9a9d21250830c61bc46a8a4d814256515179494a4936b688a8b495949410e5c57d515431594d4d5032d315b417262a4a24a4d427c5e8a516d2b262c5b4ab28a2749b474d9066a8a4d43145ea4a7496609f15eb682da5598353c2b4565352bc166b684fa865ca4a1561aa32d4507f13e5c8c495905b4d5182bc9594d4af4541961666091a0ee2bc598b696332d35474e3)
(br 95
(k 9 15 0x4d4a517216d24dd3029e9291d624354564b923aaf8c624dab062c9aa3a312929910bea6aa7ac623a23a3b5892f6b0858c4e9d6354728ed5b58311d16658c3065c5311aa1b28fada22a3b48e95f0718e529476ada5483b4cd31414f354beb0616332c6c8d55bd350b695f26a658b69aa11d23c26ab7846ac2658469a27584c492ada2da4c5351527290e11d2621aa4745713e0ed32c6a84c4cb1667290ec187591d0e50ed1ca3556d21c3b48e8c68f86a8d90af3142dac1a6a4992ec384e8d508e86a8a569c3fb560d52942c65b4bc9aa9a91160c631452522954f172514b68b3018d6360d353546882b49d364930a296f32c6a8a28136bc9963456f3ac494e521c1832cc8d0cd1d21c63fabe23a364728cd1da51433465ada54838d5f09315f38d8d031b4e1aa3a4658d957d6f0d6af20d55b5a716d5bca2b069a8758af129334c51dd7708719a3ac3ac8e875afa1aaaca3e31a34662c45ade1da8f83556d1520b35b447445492ab21d662d3557d6f0fe43814ab683986a90ec582cc4710e75ade2da4545b53108d2d28ea3e37b360876fc336c58728cd13a5b57717513511a6c8c53ad6f09925257ce312c5d44e8748d11b21adbf0cdb161b2bb84c5a731669d7b0e56ecc5b4a11d5b4af935664694c6981312b698569dcb0629316c4df862a4acd9d6b781962e4ed1aab68aca2a1da3651d47c24a758494eb28a4c59b38c630d91c634463494859852b1a3456d2342e24a47699a62821d8d4d49355c15f2da769453346c83656d28a2c236468a3a3789889c91d26a514ed21c08e9366c8ed1a2b68578a29366293524d07)
(k 8 15 0x3348e8688d925c4a49285885ea8e24c4744785a49724cc510e6895e14a4c458cac846d315b4ed17d1725b475a2a1d6252252c084d96d5d4ed1568e82f2ac8f529e474ab17d23a23eb685bca29d69a87f21c1d21d6b78c62ac0a560c631562b84d4469ca2fa74b0647c8e9564b84c4eb1aa0c197d3ac6a8ab15d3521d870bcade0a515c3f9560c53946a8528929352342957d19a748c60c51d226ac19564b8598928409d69a87f21d7709aafa14526a474573ac728b69aaa395e28a05f5632645e9da3f8af0e52ac4c4b084ca8a2ac6a8de1253942bea4931272272b694526a7690e839962be2cc0c1455355e42fab693161c11d2356d51ce3)))))
(br 80
(br 111
(k 8 13 0x2e451c8d5b4a1a8a06795298833d1f010e4099e54a6218332ea79314456d28a7282e498ada2ea48498a9a0534cb0c59752e4cf5b51b514ed057ca19662acd50ab0a51521aa2ac9b4e4c1051415acc8c15b5970b688d6655728e9099e7a819e2ad6d4c42ea2454f35535062d8d252678b998529e62dab29e3ac4397534262c2746a8b926d6d60c4a4588a28b92524f81d6bead21daac85798b5b4cf02ace532c48472857876952a299e0d52522ac4e9223acc121d9707a94f18318d1463656f5b5351835358702ea568b3182679ea145252274a93ac4d457d8d0cb95257c9aafa2be14a438c099eb6972ab85f56916d13a0a53044e972ac82ad810ab56433c294ab5a54f0d50d523419ebea860b915633d7d5b5453dd25)
(br 146
(k 8 15 0x2ac17d2dab794f28a5589a87285bd772bd59090ab2a7810727457af64d8c5514d509d2da1565151d364bf06c8872fceb0608eb21c336b7aae0992523d8d502345728a7290e578a28b7843972728d941c58cac83c84b8ab245450871452b2579ca29e564a2853d690bd956ac9455f4e90b494a0b494ab6862a3aa29b27b9962865645784885b5592bd1524203eb1a7a9821565bc24c2ad3560423c5594556418953d8d4d4ac82355929a518a6ad2558b4828c8d564d50812b2a295e72831a609453d45b42c63da8a31a6097276824cab05dd6d24c1aa608ab564312b69592f29a9ea6c8302a2ada5643b4d097d1835a42bc5eab2040952b48479455b48765c2b235a18acba8a4083b82a4428ee1524baea2fcb90b1a8a17a19662ad294aee2d208f3045d4a95b4304ba979315573accf)
(k 9 15 0x718d95251d11d4d438c32c719293ad4d0bea2a1452bc0fa33c55a8a7b8f53542866a8f526a07d29a2b4af1591ee5158b2c68a9c614d3141aa294cb5147a9b21353d48a8be8c51b2a2833c75a2a5154d26579017abe8d52945c92e8a91d10e6583061ec9732c26a60811a4749126a608bb996439c657818cc116d26a0c6a6a5a4c1474ab14526a1aa16d294a29712b28d8b69352b51514513538d1d32cf7030e60d7d47d3904b8c535472a8a2ea5f45f56d15f2da304e519618d57ce31b2bb8bd8c555d5906aadaa2a2a2da55c12660ce50515ad1572957738d151b29a85dcc109728a2ac4c9b28e97e05c97aac87aaea5149a8628e51152347a823630559454bd5f423438ca29d626a5c86a9eab68428c10f53651d13929211aa284557d0d94753526436438c7286c92ecb86293511d31270c36472b66cbaae0af4548e9ee458b68578f5057ada1eabeab28a871a3a16d2e25f51523aa281722b46090e55ce31ea395351f4cf53c242242a29aa0651722524b98239426a6086aa42394bf0ac9825150732c2be8e9211520a35b407590eaf935474c115251490aee55ce3135031a5c91b5651d25253421c1b4ba9729a9820a94742a51b51428a4885b5113ace507a98510a46c628d55643ad4d0c55152133ced)))
(br 85
(br 111
(k 9 12 0x29ebc835468aa21825e55f02948d4745b52150ce3047492a864d408e669354c5c708eb164d49897eb7863cbe9ea1a12faa189b4751f04291a26a4749aaf247d8d0ad5f4ac96d38c9105295aa7a4a14a8ead2608989452b24445a45c8c69691435149b474cd0ba9ea0bead25154349419a5d55928a5b4a8a3a688af97314524abc88e8cd26a5154316947ccb65c1ea2b4c5ac610209b2cd1d60c58cc589b0b0a3a5145456360daf04c5633166789ab065b54f0494e953c58c8eb5e15114a5f4f50a897d19652a3a8fb0e17d11f5b4f50beadaa28a7a6a1452bc50c74a9e17d53c62d6d0c1172ac8be2be2d25b54f2b215e2754526d2502949a95a2e4c10c594323e608a88d928a6893623e2a23048732c222d29690b4896c59668eb2e4b8614ba96d2f6668294cd5142a4e526a08d057af65a4c113a3655909b17d05c94acbadaa2865d692c2624be959161067afa295692b2c596d53d25046996145294b90ac9352344d4ad02e5592a28f85483781f56931a2d8d926d8b294c1062c26d750ad69481059ab22e25654f2957b0baafa07f62ca5544cd474f7)
(k 9 16 0x264d95e431ea68302628f22b2c883f88f116b4a3a39474a4a1a55141450ee92aee41caf0aca0e1874554f334126c69770468bb85bd5941cc52bd25394494669b25f8d10d91ea1452a25293535426a8a8a6a623d44d488a3ac3861c16d25d8710e57b06087394514e965c0529b28a92e8f85651d26a18a5b4973145a5512945ec6f45425c48a6a6a88a9353a40b4aa25295909715a9aa2a729eea786c90734401b497146628872bc2cc62a0e7282fa535770b196929ac192e579d236412e6281224d8c525d4514d15a474d90a298a1025c9ca0a695eac8b4a9e14d14a62a8a749ee9299618a2bc66824c5e4c59975649aa2aa785145a457ab26293549428a484a8afa24aac9353d42bc31a5f5772c6514cd1512da5dcf50a794d28a628bb88d16d18b2ee518b6b1a9a9ea929ca06895a8e83043fa4a1251165e53525cf519a19a7b9b2678608d124a1f44081f54f1a224a5157972c9885c85f4f523a5344685496d4943d4c11aa57829e5291d57c988608d1242146485cb1024c4af21d87030eaf8a90fe43a9e11d2ccbc8749729285e51523a15f02f26a8dac69454d51523aa7857d15344514135644c11152d2514cb5e43041fcd162d252bc454304548370fe1aa57a4a2f21a20c14d52576c670608e550c9aa9e67aee1632b25b4b4af20b92faa8935196151244c153c1221752d2a88468a54d4c11b2a7a3a063c43b2eb4a9e15a624294d95b4182c68d94d5253dce3))
(br 131
(k 7 10 0x28a4d4514d95e41452de629832bc3565e54d0c528a8e9b29285151d3444749889894d334c18cf5b419a8eac20b68c66693a2624d4a89725186699e394548cd2e4872fa27c5285291a4e86095119a6ab1a1ca33c3065dcc5ada6685c8c19b129a4ea62bd8334c516f5ec5e56d514ed)
(br 171
(k 9 15 0x876fc4c42623157308762c8b1060c51822b46b3accf08e8cd20c3988e8728c54a4eb47c26a758b7866a4247ced0e318a9282cd6d18b57c4c4688b31fc0b65487f2be71829a474ed57c3b56d47c87043a3a29418a4c56d3220729da37c8762c1462cc470cb166439d6b78768769151ca75837c7691a5a51d47c6f06588b3b46899ecd837ca294f2948e84a4a92344a49d1467689491d24a514a50a313a6288e94d364eb08b15f3b43ad250628d536466857ccd3b51f13504766caf9c64f85348e8ba9251caaf87294524a2622f24c5813b420ca55b49a9be2de0d198b5bced1beaf87f3345bc9a9aa4388a8d518a17b5b45691d53c18a75a4a0a91c63044d4b960428a54a5211618a758cd1e4ed33c4b0b684c4ed24a37dbb3ac3445b462a4a53c2da608929caddaee14a3b44548eabe0a51aa6f86e56f19e68869d5f29a5f4ed5b434ea7a6ac5839e518a534ec5872a9e2f21355b56f16f4545b48aa3e1a75bd253ad7b11d0e9b1610e528e55b421d354c43ad1f37c11d5bd6d28a23c4751f0eb314d1043b8e08e21d8b0b78c52628e85b48718b25d1f3aced0729af3ac1d633d6d31474a4acd847dc72ee2ee5183b49888f0d130a3b51f66c454a6b0e0ba985474df0c53b411eb6985494bcade75b962f223c2e6359876fc3345c8768478a9494eb33c0c3aea5e4eb534565150beac229eba9734741aa6f8728df196354ed5b51f6cc630344a315a768a78d124a6c8394c394f316c08d114a052a2a3454f1da4957b2341da528bc8ed1a26698a0234c113a5c8a553c7683046ca9e9291d4d493)
(br 187
(k 8 13 0x8a94529a16f3647488a9c63558716d2422da0579aa358a298ad6838c6b18a52a2a0d924c354a2b5608a91d57cb690e718de1792e28a8b88c54749953c18a514b6a3a16d09919e62a8a5bd151b2354d10bea9262cc88395312ea31a3146aa72b68718678c55b46a8bd96d515210c69353045652119a4c4a2810e719822a4669452cc132a28c13151d3b4242ac9691b22b216f38d916046ca6a5a43649f89d14ab69d65141aa394871872da66c57cc3ade33c4b11d28a26c9316d60cb30514d9474514af14a1452deb697f2f228a2f29494f33ceb3141da5344b99651424cc503154527417d57c5ead24d4a6862a8a2f64d4932bcd53a525)
(k 9 15 0x18b0d90988fe439456ac08e9dac58d60b93b53133c5b41714748a91a2e5512ea29e495630a89be5186f8a31b224a53d4502a4df28a3151d24a3647f6ac5145c8a7862c629462b45c9da494eb33c6300a8afab19712daa79aa28a6894a1352da234d51a25c9260c50d6758544a29b14743ac8737c4c413562d7516d18aa89450b6aa2515cd474ed16d26a14537c6ca3a0eb31418ab6a6a18f2fa7596d5451553c3ac6c875af629e1d662ada0a531563495830204d91da3551f14f05b1b23b4eb60c1b23542646f86c86c9d6928aec182651d1ca5b46a88e94a0689d6a686fa3a3957d1391a23549085c9ca76a3e31822aa893509a96d2bc5b4b894aa79aa29e688d923a4986a89d11a33422a468a938c2a46a9350a68ed23aa88354669da4d86f8d54d45114d26a4944d492a9e31623e6f88f9da8e8544df19a4d5315f423a4d56f1c623c454b6a3e1c6988252a693558cb996f2da4891ac682949a823ca526aa8a3a2da929151750ed08d294baa3a4d4928a8a2ae081a2b6857d6d5e4988c62c21a23348f1664c5830608a93b49291538d1109891f3b4e53ac3b4454928d55bc544b693138c5b438d1524ae084c51d6ac38cb9484870528993aca781da534b31aa8fb660718e54c4af1d6cd8364768d56cc4748a8c18d91c6928668e33b4eb08a8cb1aac1875a3ea793e26a2a44686a9c63341834d59153c8e852aa24c437c718e52a437d355f44c48f86f96d1aa4891ac683356d2620b6a3e76b669081c6928e53046682a49ab024c41ca8f87189d11f395835b4ed3ac870989c623e518d908f8e35b41323b4e347447db348437c6c9710c0af22da3953118acd89284d4df24a314a508eaa22de9a8c5264584b79dac184c8b68c53b51f076ada29417d14a4ca3a39476aa2719d63183b4cd23a29e5348e8ed5443653506ca9e1b2928ed5b4931dd87)))))))
(br 175
(br 95
(br 167
(k 9 13 0x4d411ab199e6ac4548e867aea2a2535636cc5440eb4557524a5348eb563a622ad5b162fa4d44d4909252e44d44949094a6aac63181b2558354cb10d830bc84f8633a45f0631dae58b18928d972cab2ec176365b33062ac3342ece51b23b5cb47c24a748ed11523a6c860c9094a6a83543ac728aec183b48e8b93442d22e4529d26a97618b3ac6885a9210a8a6a484b94e4c696d16a484a53551f18c970454e91421d24889c96ac1847823d8d3b4494a697d4549294d354454cd3a4bb04e4d54d4668a68ab14d3351505a85a9a31726aa6a728c68c6a72484ed47c2a47292522a394c15f45088d13913945492922060afa62cab39619529a2951508f495b35a4e321d870388d52d4c68ed21c4ea6a5b462c6aa9a2da5f51111d18b21cbc8929592faa6ad21c6364564a69d62c2744629711aada93a2faa683549d0d5534975ec16a6a8c69c63445f4719d62fa5b4a54e41aa2f2b08ba99938c24a23a3354d2ed876cc534ccaf618b21cbc86d559535ab5a5150265153ac19519a408a5454929d219a354ed48577060d3905f4a54e490aea768564af1da19535462cc399a5d4335591da90a9a0d916a14a6fad21be5ac5d4ed4842425a462b2a067b665ac6cb225a5755451d06ac8738c15e295392a2c18668e519e3642b25445c9ca418295692a22d25448738db30d5a725440d5ad25d48738cbdbc61723346f8b68ad2bc548df5a45a9c6d98c61b221c5458318d2fa0df19ca517d1a237ccd5ecab454172bd8b0a4236a072b6637d7d684c68685616ad6949567)
(br 142
(br 118
(k 7 12 0x13d062d814d4b504eb0a04799eb7862cb9635350a14f4c105848f6642fa2d58d524cd55c2526781c6ceab21ac478b16d462a9219e1792dd595d4b50b78b15b4ac8284b3ada1291c6d2a7aba8234a50a12d462cb3ab252462b1a6089e84e975564cd4fc9084799d3356f13a344658609c613a2a4678d119aca85f4b78609c6528c8879255750ad0cf2a45845c89d1c660a6a19a3165e440ade19a1cd6131551)
(k 9 16 0x2755105b89f22c4c8b51512ae9a82ee59c7f27e61cb72ad8b02dcb534aa4892a7a2925e53515166cd198b4f45a83982349b2d549062d795446753d4442d4ba8458b55e492ab21492f24c8aba4a2d53511c4f426d492a204da7e5a8d124aac8ac9791795453513d26ab5b9a2d64d462cceaa24f5995bc2d44d827c22c4daf2344c55441364c84d9a2a68c689b1a22645bc16e398996345bc9b2d54946c0b492ab7b0e35616ab78254a893d0b54fd6f61cb72ae0636ac2c45aaae358063274b16ac528274568a51cc365911362d4b719116a16ec59633063166cdab61c2c66cdbf2deabaf22ae05a5512aec5ade5b9832cc5a49e8b08871ab2d2c5aa210ec183649d16b2b45a8d6b39be125364608b50c11b21b22d4a10d916abcb0e0b48b4af2a8949050982beb0e4384544eb1a36422a544870a894d2b243982364df0bcab261cb559c0b6608489b213d27e1ccd908f305250305a55a431658cd98b60dc096658370bb98762cb18c6b662d9222ee58cb583198239a7e4d4b506053f59c5985459b21c2de598b558c304598d916a0c11492d46c8b2c38598b51cf4fd6762cdf2dce300a55448738cc118a2de16e719b2067b56a8843b0e0d912a3156f19e5b833db355c1b24f85e9964caf21815b4b08608caad2a4834a33cb75bc16c62c7338c38c1755dcb75bc0d92ea5bade38d795641c65bc6796e94a7e5a8b09631615442fa43b0e2b222a5d54d292bb82755127eb38d29150ba979444528d299523462c25db35f5a71962925aaae688c59a30ae3564b85445aac238d671831a75642deab8d62d216a8893514abc8be8be9512b2b08e359c871291c61795bc304e31cc0b22cce309d15a6cb220734fc252b789f8b2bc9672d4b737ceb))
(br 137
(k 8 13 0x1c62dd4d2a28a86c8e34d40e3545351570b4ade8383226a8ab5bcd907738d3d5ac17a3544f4182a88c0a9abca2a7182b55109130e09d1912cc696553d22a6c93205b9c68a9352d419a9e84e8b909d53515115364d105bcc598234e72b1a1661853ac62957694bcaa21812da3345d437ec08cd395575352916d2fa2cc2c62cc2b4e32845996f55cc115716666aea2c618b332b6858897166d48cd0a12a43faae728c294d0609c6d2840966038da5294ba98214a2e4e50be88d204cd23d514f4302a697904095a2e411e678e31725485c8ad12e38cc113aa88b54d4ed)
(k 9 15 0x2dc615b334e17b2ae6f8991a2be88f8e51be38cc5855cc693237c76aa29a82842f2c6ad292a7e16937c7283058d2d2748508e941c37c37d691a28aa7a1822ea5a8ccada09d2d458c4e9da37d8d0136be96737d151a23b5510718234e32d42d4ab838cb79672358d37d154fc13aa89691ca1d216f55c5b8bd96911a748c697b2d2b39be8aa7a0d50872d2718b537c6882c56930292838c72b4617b3946cce349468aee57ab2016ac69813b5572d24fd6d2a21a21a93025b56317355ced0204548956944e84e8b99850b76d4955f4ed4854d07496a37c1692dcd100e6559611fcb737d4d0b495737c55cd10bc9572ce6fab2a8a2a1b22ae2dc5996737c332ab9da31a16737c76aa22fa1be364c6961695570a518b2de6acb72ce8aab21da0a52ae15a364b737d1558d3d3340a54e42c21e4beaa2ba9da056b1a5b557033ac098b61cad545350bd17b18b294df16116155c694182d2ab219acaaa22ce157694a52fa9c8b3823ca90b3335955d4ed4f41ca0c51caab9daa68a6830294a9a0cd98323ccf19b30665ada76a7213a2e433c870ed2c606c932a8b0e4b86c866d6f0ac9725bd8d2c232cb92c22746083191eb68584c3b66be96a19e172659daaba6a8f85d56119554430a15a11e668df25433c12e67a52629daa6a421612d45bcdf0d1ab22ae6f8d14e417d2ae15927da73346784f932bc82aebe94a0d392e55d7d264d10d117208761cab96729414a4e8be9722de32a5f5612f66696e6faa22da3345c8a516705b49d2c45298362c5f44e4a519aca91e06456d3449d09708d59cb909c90e0c60c6748b306359c9d0e92e4a50c588d2c21cc23439af66449d17212a7196e6fa7a0cd5e4604ca96d19a6886acc19be344334264d11ab3066fafa4e8bc86046691e6885ed8337d611812f2302364df38d4d454eb))))
(br 164
(k 8 13 0x13f0c095a7a818a634b73d43ad1f4e56d04399633c6f8be9613ac2ec6589f19e445572269a83166f93a0c597919eb796e0cf3165baae8d861cb709b1962ccdf0b738c61c23ced33c598b70b337cc106cd792da654cb2dd1b3655705bcb73ac26cdf05b8ed33c13a2545096e71826d8b37cc10e32de5dc11c284e362c26c38cbb96eeb83167ab62d981776d4b75e4674df564d94fd8d0be8c59d63646fb0e1be70423ccf3042ac0a1634ed4a40ee6f8ac8ed33d6f1770c5b122b432ec6977364b738d3f6041d62366ac6c8ad38c18271ad631618d13662d9746c62dab37da504fd8b2c232e2dd1b37c46cd905e59d15a584b738d955a51d)
(br 159
(k 9 16 0xe332c6f9973067a830e304b718332e6f83b58332cf55b43d4838cc8658ba9be7a819ae08b93b5075b52905b8cf37c11e0ba6c96e33ce301f4a13642ce468bd046b1a2ce172abada678364bd2c22f234a58caf07d11a7ab1a0c5b1a585951675ac6246cb46b696e7186684b8c5841ace468c58e90cb95e3e89b167334b76340c5b1a5bccc972468346584af38cb719726d6d37d594545e432c5e57537c2dcba9c63125a416e718df0718df18a33db5604b4833c4e8c52dc37c5bad63b5a530468c16e71ad61812f2679dabaada16738c1b2b785dccda36658bc96b34632eba8d11b50fa22450b1a62cd99ab635812d2ce8bbaea6c859c509da5ac704c5b46609c65b85885d4e302858d2ea8d8ab3657917530233a5b40873045cb16e68c0af2c69da1722ac5d4624ba99d2dce368ccf071b1a5bcbc94331609b03e9c626cb762c62c4daf22eaa1b2e15e2ac4b86cc1065a5bf62ce32dd6737d594743666f855c294b76045e57538c2d62958d02dc4da521362e58b37c294b597903647d37c5ad792c65b9c68ead258525)
(k 9 17 0x31a6656d60421c16658ced33c634df56409730a8f8c384f8cf47d6d6040cf2e44ea3eac8b6ac275819637d6d60433c634b904799ec5ab20c591e67ac28e810e6584799e76847d7d2c29a9150664cf1a237d290c138cf5032ced47c21c6f9992c68a8674e90bb84e96e718634be8fa5b9c626c598634beb2e38cc10e3166679be8a8e52bc03e96e7185acb70b737d1b63419e664ab1c60e31bec6a36b688d8c69c6ba9eaaca721ea5d47287a9390b91eaba8e51fc0d65587a91d32c3d4e31593acaf0929d20ab1fc5789c8af59ccf0cf13518326c26c9a93ec39be3b84e44e51f3947485a42bd3923672846d752424d49c9da67826c65b061562d2ac9351152da4d420c4d8cb28474a72cb8418c195632d6737c871351390872c62e53523a658628242c191d15c2c62ad3523a8f996578475611152d21da355215642fa758f54e402ead59d65c8d55e5634d4cf0ba9631814e5ab0bc9ab5d45e5632726784e4b0b06c3831a9cb061563f8908929595a42ac6aa7267ace3162d24855926a0c6a367a8236274a526d151671d276874a6a9cb2e6f92ea7837cb70df04598713a5b9d69a82dcc3b025d43b50707197d2dc604b90df0ab1c65ba3a17733c6f8664c5b4a65438c6fafa5ba2aac831661cd3ade6ad8105c8ab32c1c63657733c6f871833d6f2fa36e7198b474b75e43165b9a75653558c5d416e658cd0c133ced0cd17530e33c33c5b98737d1d58437c36e65cb71aa5dd750b70b933d6356521009b334d59aa3564585bac6aca2a026cb3afa5c9be2dd255a543))))
(br 168
(k 9 14 0x6a96715229472ceb17d3a5150b685eb2a8a91d11528a28a528608d9475670d998b1aa8a91d55c6f1950455875f46dd9558c51438cc1a3a9f833489a2a0c53651d55c31664c930c5866b1e8a91d6cc5f4ab17a5c4748e36cc55b2a8a91d61ca2a9e1ca41c6a82ace54f41c6314a29b28ead64585e853d6730419aa293d056a3638c13ec388127e09f10226cab5bc26d1b3142cebc94f13629a62a8a8e9b216b0668b928d9529e1ad8b0b6a22b382c23999a156898b5a8a628a7a3e7294e28a060c8f172528bd454a29d6354d114f2ae28a4445646f59c5c4222c6815a8fa2aca86aae2514630e313623a4f58d05ca2a4751f21ca50668b1a3a53c474a69151ca22a14a8eaf20b194a8aa3e53b0e0cd14a4189e88895914a47c8d2bc515750a54741522388e8fe438a78444cd22ac58a2aea14a2551d29d672ac5349e945058ccd47c4d82de8f961334790cd34426c564b1a3e60ca54540d95d4ad1612ce1365851528a668668b90ca972c892a0c61671ccab2951d2dcdf)
(br 182
(k 9 17 0x2ee55cb7a260ad534ab93f2de668b90c52ae4f44f4534ab3345cb0e51409f97744d834e4b514532a2ee63ccb19a314478d5564b08e1a9a2e51531a2725345ca3ea782047f06856153c204b9a8a628a285da9e31e60d3f354284b39729282dc8388d31427e5dd2529e6a8b50a73320b722c4546294e2d414e2d58726d1b1595bd1d0bcaee292c38a78b52f267861cbca92515830aba725248eb2a89818b61cbaa9a8a93d29209fb06535792ee53d45334d916f14961c45462aae15778ce5a9e08f9ca9c8a29594549485f4b7a925651d2d428a5b8be8b793f5dcc685a957584cf0ad1872de2deab9422de53c5bd5723c5dcb7ace658315610c198a2d545365250a490e10e28ab7aee1725bc2c54559c49423c518a52de62aae689d6017a3054d4745c94559c454a2861d1328a2e4e5284a70654c3a928e9452d455c166b19775342c6bc8d991e9f9454942ae6dce5b1e61c63ca68664a2aee61ca117730ebc9676cc59cbc85097930ebb8e1b1ac9a9e71829e5a853ccd2ac5283554d2920a56354f23447c292b794f14d47c8705a8a51562c88aa3e53936c38c1817238db3094a8a11a3954d66c27ea2b06438534a29152344b8c6588c6828ab795e379aa19a23a334870394af23a58831b1a29a8f91a29a14aa286559303958d29466b1ea78fe55ace2de31a47d290929722d48e88a8e50b92b48eb2a53416a8ea52588ca94d2526aaae0b3a4a9f939066a9213662d4560c272ab8b996f514a484953f272ca8316b791f5258321c27a4fd59292115234728a519aa295612523a35466aae2ce5bc66a8a948728d51213354d2dcdf)
(br 189
(k 8 12 0x59cab17a33c728d12c44da7a3341be0ab6ec6f9cabe8354bd6ac0ab6d5590c39772f5cd19517a177335596b42f42ce52a36558bd19a2e475859cab2e26fb6abea2aa7861cd91a2a485f4e50b09b54954f0b98559b24a4a71a21632dcdf33489816e2f5253021be66ac20b7494c5a5275a9a0cd11a534234b51beb196f0675632de9e94d4941d26d54f0a6a9e92aee0cf53cca86698332a5f4ceb32156674be8cf29a60d6308d3065351b1830d5024ce52bc75b3a468585832529e8628654d5983326728469aa57a9a92ace06799a534d90534af494e541d45)
(k 9 13 0xa6a2a4f414e316b19731ccdf5345ac6fa7a524cd04f4a6a2a6f8b196a0948c18aedba9a584a91425bc5a8bd08f0fe5d4ad4fd253ac33c5257924a24a316a68b516f524d90d91821754fc608ad2d4929c614d2925685398214d2523999a23638c9496a6fa3a12a24a34433a6c9aa4693d0df27e5cc59c1be398b52c2b18bcb566c99a040a4a5a8a50d91be2d4cd475451491072faa281cc6691a6ca8a55d6b14504da8aa682dd1b09b5245ad4547429a8985cd4d334e529c0b591a6c8e9514524ac8609b25151d2d43342f4eb3440b731eb09d61d64754d1770b1a3a6c8a68cf3ad4549429414d4545ea9e125535452bc29e8a94533428aa7ac24a54f28abe88f53c61c8b53453cbd534a796125211a29ea6a8a4995e07325253ca7334e50a6b1a14d63557029d4d61c9b12514f2eea688e86a88f0a111a5ba9a4da8a30689827d4d08393e3065d4a696ea299a6c86345eac20deaae9286f439a4ab08928d14a54d0bcafaa4858cb70b50a916e2952559d453adb33140d996b664b0b1a1be3446c96126c1d6475613152502f595565390df06c8c55ad59065459c8d634314bd3ad254fc2261be3651d55c6345885e936aca7a17d49424a728df1c6ac8628e50b71a28a853ce30a918a948c0ac2929d60a7654a7a26059cc529e8d9253642dcdf0c138d1d53589))))))))))))
(vacT 124))))
(vacT 151))))))),
(brp 145
(brp 123
(vacF 123)
(brp 103
(vacF 103)
(brp 115
(vacF 115)
(brp 119
(vacF 119)
(brp 135
(vacF 135)
(brp 131
(brp 105
(up
(br 95
(br 121
(k 9 14 0x5fc8f8274bd0bdaa25a4d510eb782642924994135462ababb8b39791422ba2ba928ae9394f4bd048aba06d5749e9322ba929aa5c81aaae84a44a58b2ce9eada5a84a5672961aa4a54d026d6f2f443ab29299a09359c2bc4d8a73142babf8ae88755d3519a988ad97704795a16724c4795ea592916f2d65dc5bc9bb162d206b6ec24c35b4acfacea08ada922de52d712ca5f48d09316f50455c1fd51234ad04695a6081424996d1a4b2855d8f1514dc8d3142f23488d26e1375bd412f42ae2aebe8af957544930ab9362bc0d65e45f67d5b0ab9592a24d85457931e57ade6aa6a17b2de6a82baaf9932fe1aab7ab29b826d5f17b59d3905e9720e623c2de378932bcd552d2542411e495691aa3143547962c574c08a949413aae9a2a682d41cc639095a431d5d6ad4901fdbf23ec5839b4614d62dab5442341a32d55f125316a8a7a1a55a435667cd1a3e1892744385e8b51a2d2b16ae8244d51a2a8a82b785a4c795f79c2baa694118f545bf0b9057aa29e826aae96934a1aaa8b16a0adeb586a88fa82544ba8bb98f0d50285692d53d282d5afa2be5fc57577584092ad22659d4f45e45a51f5056f56c07331d4d17510e16b3025a821d8f4259f4d456c47d5952557053b4e0d562c5795b1bc0fec583995edf82e41e4b5050a421e4c0932ae8498509728481ad8b18a68aee177574314d155c33e4784c8cfa4a4247f031dab5dc4245c8a111ecf85c8172edb562d226467cb96fd5d1212d217212eb0b562842e5514258b24d5f08f18b14e3982d4234a762c24a3449113229cc511ed282bccfa4a5049d03458b1ac5088f21d6f52d1d)
(br 116
(k 8 16 0x16b2c53119a13d09e916ac9ca26a4f5310b1a7a669f24240b59162645aa7ab18b18b58b72d4cd15f13216226c25c4d91a15117cad0b90ab8965685991a4ca6a849aa2a210e9c85ac3aaea2c6b28655632b2628dd02844da42505633554d056826c752ca668b78b1316614c68b157cb58b3b2a9485ca825a81d49096f2d6ca857d211b2544b919a25231a5fcb79612a2ca96b244d558c2d66c85099a1b46eab29e82be62cbdab25bc9116a16a0afa6e21d570d55448d05c58f08f4dd572a256a12091565394d4162282478b91572be17557d3d29a5052958c13565557282535313f4c3)
(k 9 17 0x1624d45a8c511a254b385d5412da4e80d6a09326a986057c5eb625ac9132a564d52621572de4f49d1392ea5bc4d97a16f4dc33a634caa824e49d0d517a9eac69289e815f17abaa7a4eade8e86a89d059c914f44e44e42459559457d3556405d2d53513a2725bca8b16314275675b4c313d2926683454b1954f44d4c58b513231561474dd3e424aa684ea6216f21c5a45bd5d2ee6696e022d4b5e4b584e48d5742cea59635053119a09a85a9574e469c67c43ace5acb198f5050923d7d0a0a1219a175504a5a12318d29352eac58a12f2a082dd3119a9ead604da82296bc822ca0ad6aca623349d04945649aa124696552c2baaca7a069152988318438d684a8247ade0b2aae9a858a7226a17d4d4b10c5a722ba9eaca458ac8b149457458cd91775a452cb182dac589ab3831aded68b199f16731e5bd6923c0b223c932b608f704d2adeb5a825c892892823d412e55919a11a16256c2de5fc8d56525047ab29a80c6c58a111eaea8284a6e5e816ebaa8214292823cbd04d57527a458ab9690bd28439967494b95640abadabc8b7a82438a096b13d0a0a9647ade2ea5c97a98857d3d292669f2056b2a11e5ea82057c9352c3191e15d2f4a149424401ad6f5ac6f2f54129a0b792237a4a0b5ac69e81263995d23c17aae873285250368ea08f5acbd504b95642aeae85356d06316eaca4a668a4856a822b208f126aca9609123c594b6ad6a08ae95929606f11e24d9155d352f416f58c16ab189b52c8f0ae91e5945ed1f52426c3163989b23d3557d09354e5)))
(br 87
(br 183
(br 165
(k 9 14 0xcf8be9655a45a4e507c9092d5750565691bd7f0478d593d08f5a46b1812125a44790e7a89e9353c5b10bd0874d417a21d6d26a4f428e21c8f3023446d17526a4f49896a728c685a9412ac4d48e9921226a86a868b3a50427a504478d621db11415d4bd3d5b907ab620e5624929564c4c096d2cad88544a0b622cac695667c3f0f50b69653d4ab51c17a9a8c69ca09896a558d50989352b23597a7a8de31a2445a868ccf9561ca544993e40fe2825a9ea6489285d4f5504504acb8228224a59979262b69352f48772c2ac7882d4a09560811123443c4991ac478ba90e5e86748719a649eab885a5412620c4ad2a09ea1815f4b88605bf61c05e96ad882d56d625692a2a0a7a2d221c5a8604b5282424bd1691a321cbbb1a0791a25a95106a966695091bd1d0a8b3a13214223d0956c424bba829a9c217523aa089a91d42418a8e959316928a0884a6a2b29293d1512d221229cc547427acd98b2f613524a508bb98a3f8c691d27a488c6ec83d54123a19a92867d2526a848314568b51bccf85390e27aa39771e42747887898d2d2a0878a4a11a2843545888724466d7b2d2848c6d68df91e26a54411e8e8f5424bc85a8bd1ab35e67c8705e8ab254668b16fd25604f3)
(br 168
(k 7 9 0x3e47291d5a463ab20f351c5b99a0ac889384b731e9e863ca399a1c2354e11c248986378618ab0c30de70b1e9e8e11aa2ac6aa7a3958b5a46e41c2df8de51d7b5646b1933166e8e5564dd24a1c2729ba2e464aea24a66b62172b688d27a728f939492892a3a30ccd5a42824d4f11ca06f1869e9c27e90e2f62b2c998b31ee19bf5049898962cc98b732a2e2565ef0c5b12565bf0c39c26fd8f4f567)
(br 160
(k 9 15 0x31c4a45e9fa67d5d0bd16eb181ea4e8dd1ca142cf86d0b69ea3946e96a1862f4649faae85e85c9ca3756321c336709250569862fa2d4e13f462c66c6f32630a5d58f17d2da5d4c9a8e7a864c6e95b316cf8212728ae9ea37593316e182f4709ca17a2da2f5092ca5d42da6246c4c9b82ef8ba9891e6e1aba7a8c49753725846e9facd90e0424b19aaae8a39aa66d5d2ea714f524ad28be83546ea1258c3cc67d953d55d24ac48988625953d4495691cf17d78cc7ac67e92ab3856cb29ca47423a494b690e2f2a38b692559d69059ccf9aa708709ca24a78ac6588284c48b72645c87e8d299b2d52902d4c9a52166c49c2b6830c5e9121676c41ef62db119b64da9091624990991aa5c9ea0b53d472815a5aa522e4e14c406b6dcf19c762c1ef6c47e8d6d58cc98d1312cec999531619562c322d598b5d43f5937bc62d6b21c38ec99ab3165b830c588e170478d67316c7ac60448de66c3945a8c4966e0863d9b326b386955d62ce10b3b1e5f4c485e82e46a8bd66cc9aceb68cd98962cf523a1893d4728cd96b0728fd64c2d4548e562547385315a53d0cf9ca0a1132728f11670f21923745e8e121c704c59e6cf83d4625c9070b265d45d4f31e59f1b423c0f26a9c23743545e9e26384d4d2b1637e67ce3b2205e8d621d8b0d51cae085eacec98708870e50e51726a92ac4922ae86e989316316316c98575c15ac5b57567c3543746ab2a3958d04a9aa2f46e98e8485749eb160aeb166ab8231659c4440d6c59673556d64c2dacaa4a0f53cc728728f5385895a559)
(k 8 13 0x3845d4f50b490e19f34a439ca9284685b97a33e5d411a30c8770d5d4d4564668ac9c23c45b459c5dd5d384fd19b2b20ceace614bcafa1670d13359d5b5693d42d417ab28186b39595f5693d4179384b10c3162b39fa98815d2c266b22708dd475470c29863943844a45e9863e46a9ea1a5312cea3a0cdb62624c7aceb6816e30c6a99a3956b0f3186382694e531292ab22f62d46a8f10b6b727a83f4e10cd1fa354f50f52e2142708588d53ccb568d470b51ab5c42d4928c363c19f6956b565630ac9e605b4ad17a949593c416a4c8ac97a7a8f24a463862495244b48cd058ca115a949693f43124c9690ad4a4b5384c30949591590b3244bd3c4798c48950c49320b2625a51c456a522e466cd6989172b496a564e12342b2b3862d6b2b2624565951ac0ea7a8b3063ab262467d292741296256d09d564624ac9ea35b7e3125b423c3cab2a381223089d3842e4f52dcd55753d))))
(br 199
(k 9 15 0x32a3e563030cf11c25856307896130c252584e11e65a86a8f323a3e461a4ab491e030d9d3d5694dc1255b4b1ace5e43f490870a7a4780bd3e5654840c3385814f5374e41e6b2826e7aaca27a4756160459c8485f47c9793d5655d41373d48ea421ea3c46a96104f33e5b5a34f405aaea5f4ab05e83359d5b509234344f90378bd5d4d53d49ea52b4a8e0ccab6b39750c68318c32ce7e97624c1fab6ab6356c586183f45a92630cf51ca1614f4e123d630c59ca15b77c559c331656cb51e5291e262c424adafa7a8708a38bb3d4386a395b5b4fd0f5495670b38b698b6ad6316d0cf97d06748767c2f56d70cf559d475d42f47c8c323a1aa17a6182f53756c2fa2e46aacea39ea0be91e5849bab616d59d473853d5a5410949ea30c3594e67cc589379c3543d52919f31678b7e31606fcf50c33858b67c930f52c25dace4dc1c27e8f119a17d0cd4dcf52c23c4c30e51ea68a8e1e213a4a47894e19a59d5b1260c33d42d2619e21292fac69611367091e01e261b56bd8d624a2cef39ab24d8b58c3c430e62d671754dcf51673842542ce5f4f130c30cb39c2b1a7218618b59c3557d15b1952b6b3ada0d558ccd3c48e8b59e690a9a23a51c1ca1613854d24a488a09250e1535690e128e7eace26e56c47547070a9a4dc6d1fa6687c86a8dd30c3c42645c9aa3e5630adad629c62cb395b1b558d4107e92a4d41e4d530ce10e11f22e41aa70ac60c691ebeab68ea7a1f25348e866847a3a51cf348551)
(br 191
(br 163
(k 8 14 0x3446fd7b1611aa27a378f32d409896a3456d179585a3073d6d68d7b2ac1e69891d0f329a6a8a69e25842622d468b32474be94d1a2cfb4627a13d23aeb9bf6657b0ac97542468b2655808d5f4f50e13f53129a1c28e8d28d51ea262d1a7ae1834661a7a5e484a6eb4815630d9f2f6ac81a34dce11e21a34dcf530c5648d0122ac9c23c8fd3553d29a1aa1aa4a8668b32f270a3aae85f4a586a8ee1bc2ba6a93d1cc2b2aeb86798264ab04d8ab575c30b3b86156cf82adad1a2a5afa18a195574d51f29b9ea17a32a648b11aa0be8993126a9ea5655d3c521)
(k 9 19 0x534a4ad618b5342d2484729262ed5958de717918a1aa424b18c377c534bc99b5855b0ae81fa6692161d4d62cad82faaeb1a5a4f79591890f55342f65a54d2fa6255d090a9a5f56d04946b12524dd75658b52dbf0b3b16316474708d552ce18798f9162344708d51211c2ae9632d2be94d2e2a5b5609b354212564d51867884f4a69aa212564f170d5b0a694958c3d48e8d514d23a70a9631614d62c6b06aafa3c4475610b09c23cc730f91aa3841aa3847cafa5c5ef62d4b6ae0705f4ab6cc4947ab1656c2d6b487885646b3541fc30c564b49aa35aceae81adc31952b2b3ab69e862d692421aa3c55b18b31a1ea0e12c56d0d156569242262564484498708d6c5abab3a9a2da574ad8424b68d656cd50f316278807926d5b1266a8e62da574b485748eb323c55929a1215b4ae8628cb0930d668b7668d7d2ac2b24d4a696d3542c45f4a686a8d15646b3943547c9ea1ea57429a4f4ae9ca3d49a93a14d1acd538429cf362d4b6fc6f0a6b7e14929ab48a693d574bb039a3eb18b1a6e1c22f42d2df8bb1bf5753d05f47f6fc4e4b4a3e1b32acbb5356716714d2b24849ab8624c0ee6557d1592426a8345795847356cb70c5b7e574b1839ab60aeb5abc84c56916931a2727a8d55b462c90aba475bb0b11aa1c24982fa8e8d5574f309cada2423cc6aabac5b563322ba4d57d090aba4d5df56d4b26e32a1624855b0708cc97d52dab0b0b5618d312beb76ad8e62ac6ad3752577))
(br 207
(br 163
(k 9 16 0x2b24f4a6884aee2624f4a6acebe827a72ada475990bea825349e9e219d474ba8bcaf60f55d4ac94d05f4ca9867aa7ab38bc89e91d29ac083d48e94d14c27a948f126e3588f14d3cd7b05e4f51ba619095d55b48430c474ab0559ea1ea2827eada08734a5e4e13328eb461753d5370bb8d50e64f47a94d1ac5dc618f31cdbf6ccf19930ab03846a8963983d470a521fa4f5992adb309e956c9bb60849ea4f4a69b930d9b0ab0dcaea1863d46aa9a5f5791890438d53d57505699d6256d2faa08ba83d487186b6a12e1ace129384ba8ba9295b41ea389a20713125d4f523a8488e94d14d27a7880d63a88d704d48f5aea7a9860b6a127a94d3cd7b094824d295d4f50624e118519a5d458986505293f426e3c46a9860f5625414f43851d56d690385a32523997d06b4dc478314ceb8e0dd1dc47bd61953127888f9091c2949c726e5f5db03d52119a9b8c494d3c4beb4631264c7eda30c523e23deb6fcab05b52935429a788ac98929a5f4d568cf30c49791e261890870a7a505370e14a42527082987a8f11cc29a7a8e11acc30949c2424f32840e11ba3c46b30c7999aad81aa4a46b10e618e98524cd1b1485a32ac19a7e8949b53023f4e10a096a4a4f31ca398ba8aca820cd385290669e217a175654d53d5214dd7717706a9321db5dcc35ec3f47a86b12618966c73d7b30c7991e21237414c5343c5891ac6259b30c79b861ea384a686a989177312a092964c1ea252bbbb60ee1adbf5ecab59d5d)
(k 9 14 0xae97614d3124f49358c2c649a961ea2968485e4f521294ab60ba98930c931092820d66a8f90358fa23cc356d3700bec5956a5849817c935b429a4d473126adb0e0934f44a4b4a9ab582ac2ac7099524d5d0499860c323c499a20f224d5d0d51622b26ea42a685895d5045042d43d5411fc49a96b38156c59294f45a490830c6b242c5a9a27aad8be89309294d26abcab61ca354c581aabe8d62823e58b24cadadaa587edf83747e92524c1893846ea825f5ab0494c33c4729760619ea394604f91633025a4e128419230c728b88c4ad2709422ea6eb3a1ad3947e8f95e55b125169534534494aea7a0c32ba9e926e98ae8be9631ba06b2f55d5041eab495d2c6a69762820b13847c8f329a30aa0a52adace438485090f51aa4a55d26a0991aabc8d10bd0bd354354f3574344ae95b4742d41795a4d5afa3c4f515d395310ce9c256c5c4790daab2c0a6aa58b485a96952cba82d2359aa1aa1ba35ad65d91f0dd0f534415a354b51632424c9361793543549517c72969354be9211561ea9b96b1ac930ab0f54dc7883593524c3c49489aa6ed587c97656c870509aa3845acbc95b2ea7a93530d490f50ba97d3d48eab223a2ead5ac656c26ed591f0358bb1266a8354be9567a88f95b2541ba5d87315643ace1852f47998d23eacaba0ce9c28e8f50beb122ba3c59d3454b50577))
(br 143
(k 8 15 0x141474a68c494d5744749c9892825356d16d0d53d56552dbf02dd7b1926684d47e9622f6aca722ea5643954958d770a59594c40548de2dcf530c1fac5ac65741e62ba7a8e562ccda62a6829a564f51ba618b48fd3365ecc596214b66c186c59092baf785b4530d61cc6ccbd9563147a88d24472872ad22d58b6fc6f0951ca2ba7a96e1724a417b62cf5565774e462c3c55d0ae96532a4897716a31cdd01bc6b2f42d2c596d384e506f1692ba1222d46f1935dc790ae96a3165d4bb9930e162569254f5505670fd1592ea59d7b17b2b203cc736ad7712923abd99a326b3aba17575c565c70ba8acb8e35af607aa52358bd8668b16ac730dfaf655aee0ca96a7093114139417d66cc9a820318c370d9b08d1a2bd9934a4f50f5535675a423abd96752d47)
(br 223
(br 163
(k 8 13 0x94ad211ea58ac96516527a474a6ad214d564b2aa21e24a4bc8e18a69e230a94ab2ae8bc96916532a4f46558929aad82f2654d55445b4c2ad2d984f4ae8e60c5574b48b495d644b6956e38d627a574be89e870abad88bea9aa5af611d644326b296d5642f6ac9935746045ed652d22f256d5d4841692da7ab2223acc82b6be9ea2da8e8ad979575890e50ab1cabe8d69aacea96bb818caeb8627a1814f52916527ac483ca2c4f11ea3846eab216930d6d5343d46a92132a12c3845883346323cab0f51ba354aeab26d4989090dd6a49512927a58b1232aa6bb6bd8bd9b3090af67e8b28909696ccae8909292ba2fa575895ecab5dd67)
(br 179
(k 9 14 0x3d4ac9324957b0928bec58928234c91c2848b10bd8ee23c9918c3e412a62c532f42b414cb3384558de1413f45045a95d4f41c22f6be98b14c4f4a69567284e4c5ab2534a09ea5b8cd98b0ab169242c599b2544841415a45a92162d872960c61591e4980ab5657b4e4169272b693161c1392d27a8e5162374ab5ed4d0f512a2c5412ec2fa614c4a820c6ae94d27252c1951ccc31629e9392a2c08574caa824e5091f33861c219a484b7162ed8384b16241c2a098932aae8c35b5871950a15341893847a8a63f82b4e11ba378bb5ed5b05f5bb1aa06e8e22156d14b2d27ab665ac16d56ca8a7a2ba5a4d9a82169242b6a9ae1b0e078a9a29a70ada4242526454d27a191535c35657b09d1212643945a4f53444e42d22c4f11eaa698a27a1aa7286a8bd32a788f519429a6a83554d39591090ab21593126555d2a29e8ae95150457435a344ab13a9c921534dd62c6b079aba17d3d53115d17b3945741ad8b3d45b49495d1651650e15b57b2baccab602ac6b5b4e5070b3262cb29eaa5a72035b16ae96907a8f23454b50577)
(k 9 14 0xab1c223c538788d516d135384c0a5235a7a2525a42da788f34854d16d0e11e69884a8708c329c35413a379c235a7a1e690aa22723341862dca10b49ea2d28eb3a9e8674f52da030cf13156d5341f27aa7290ab6189644132d49095f4c0826a48435b166a9895e42f61e66752162c1aabc890b16848c8a3ab2831c3198b384798a68709411e426cb124c2fac58dd9b33c45a8f51babe8354f55943163549116aa09561ea316bd9215342f2c58bd88f5f4e11ad6d0c494d5b4c08c08f315d385991b12f629a9089097b23c384c75f55b52c5742f6ac87aa429c85946b56d26ac59912b62fa1fc57468b1631c19a7a8c085f24c688e51aab68354f55748e87a99d272b28d655bba1391a2b68ac89caca2823556d3d42acbe8d5475b905e53923a3556d1594d43629a96d2b6ae8bc94126235a5046aaba33a35ab68d8aba9ab1604d8951acd516d2b65749d1690aea6262d7b18c5e43885a89d1ac989262621fc2ba3d45aad2282728d655afa7082824e5652b65b4f516d4743165952128247466890b5a18b6c4bc99d1e456d81574f352d77)))
(k 8 12 0x59418eb8863aca49a9658c24c0fd394bb5acb70b1a9a29629666cb188e312aea7a52ca691e296544a68fee98574a8ad658c394b72ed67027a2c4930fe5b88758d370b51b1332b28d58d88b57041ad7b57432ab18b2ad6ba86a8594c30558631325d9aa7a8f34842ba5e45cb322ba7885753513531c93063aca0d636a49abad5a96bb80e160484abac981b11fad591d5d4b394b57423ab09671950f5425752960730ca97d2f45ba6ed594b575215dd47)))))))
(br 143
(br 165
(k 9 16 0xc096914217cab0c4aba5ca3a2de1360ab29a4db3e16d69d8b1fc4ba827a808f5d4e517d13a5bd0916a2e4b499f32e3f8cf97d2de1a724d8b16f2d20dfb16b48ba4d91e7aa822fa02f6be8d6479ca8495915f34e534b28504ad0b28d634e57ca695a4782746f2be4bb167aa7205d4a6a8251c8f39412a3785657d29a4683f9691672d22d259d8b23cb78bab2ea09ea9882acb785056f1692e4953d51d2f43945f42d4599ca47833e2ea5a91e848488d904256d2ba2459f23cf550417d312ae94114123cf5474d505f4b52346a816a4d8b969c56a826240956942e45e9ca15a5aafa1855e42c42d258afa5aa627e829c5aada2723942d272afaa08c482d42a4ab5a57d4c4f51851ea1855b4b196129c6882acf51622fa72af23541aa394b4ada2facf87a8e562d415342d2558a08b91a20ae5a9260a49612c6be9411a75c4b51413d43167e8b0b4e5bca3b0a538a498b0a8b163deb7a820a3ac25a9854247f0a496a3d4eb8524cd2a21412c25c4b54248d1612a25c8cf8584b517a8481eacbb165bd415a48f474e1)
(br 102
(k 8 17 0xc3384b29590e11e62ac4a44a495061d5f2c65b4ad11a284c899555d293d458cca9693a4c30af9e635461aba1e65a4948c91fc58cb48c32ba5b8336618e14a4195325291ba2c45b82dc953856329d4d1691690dc12930cf51e22d255cb6959384a70475775a4b285dc53ad2475952a2026d692f5292a25945851d4244755d1fc09b2342b6cf9861aa16d65c5b4ccb3668cc355caea521865953119f4748f51c0ab1d23950916a6a865446aae5a4c30604b4986a68c295f3025a4b08cfafa8e9c20b4a9a7094e2ba17d2c28e94d384648fe2d22d41b95d1771ca58c7f2dd49)
(br 116
(k 7 10 0x4697d5245c82826198e6e8b1818131cdd254e10c54c54d030e2dcc358d4d0be94d4a40b555d7d0b1b162c6c28b1534e14e42d4a68a88ab963534c34c4fd0488c130c31aadaee55caca725bc5ecb780dd31c8f1422e4fd30d5f62d513842ee2d423c6494d30d574c535)
(k 9 14 0x5a8619773d4ae8c31922ac549ea0a130ce12baa6a5205d5293d47296551c1571b2619792ba7a8e5535310f5031655a9a0a698a9492e7a98605aabe5dd6d0fd5f430d4d3853913929a0568b31caaea12384d50b9166099574b499209496a6194d061b16ae91e0c9156b48c58c3574973d5410654fd544be95d05f4f52bab4a520f51cab297d0bd2eeaea7202ccd51ca848c35745dcc58c98b4b166542f4cab222ee64c2dc5cb16c4aba594f5504072969545411414e461c5bac6708ae8505691870c32ad3962c2baa0b3e1874a5633d42ba7a8654e13f472a62a6826a79a621411ca6aa1230c6542525e9954c4ae82d26545498694a9a05ed772f52929a9c81aa6c99f0c997a5356959c364c4adea09ea05a93a534a09e629a504f5475752540992cc5ecab2fe6a804b8faae9aa5c82826a97230430aae98a8e8dd3cc0bd9aaa8a6a7082f6ae9694745b4be96913a948604bb97b5753529a05c8d1234ab9860ab986d19c29c85bc5bd8b5749c8baad2a09ea1413c4355090d111e3051d1861394d4e10b31761e20ab4e4a0a125e85e89cabe26a51d7b0ab67c9702ae5a4c1284c31761e218b4e50909c9414248d0af96f62cbdad25e91e0ab9636cd772de0c13257b16f62ca73d46b07f1413545c82eeae97a3553504d98a0aba6aae9721571415bd5d474f30b797b2729a9c22522fab495d0bdaba5a51d0604bf97768d5d4d42ce3166caba0e1624baad2a094d0b916e2ae364c309d1662ac5c9c204b9e2b484792955c1415dc469e22747f2f5393d4955642f219f5a529031d8556d391472c655c2d263a928e82727eb0aa6861cfd2729a9c202d5415a51d3cc7882825e82f541292b2a125345bc5c8974c459cb496f09c94926abc94116d26a504b91fce1394b1))))
(br 175
(br 63
(br 132
(k 8 13 0xc511aa5816242ada575350ac8575892caa5a4a51c16d2e54b4d4f506295926464819a58ab2165264588588ad62c9315664a961629ca4a04795a2ad4b0b5595353cc0cd2ac9c8b13942965682857d2da1564dcad1ca58a6a708589650c58d8afa7a8b28ac8aeaca7a8b14954b0f5046ab25d5291620f50e52c5594953717708d2eeb78235590b590e58aae18b1367a8348b16054b4d40872c4949655d4b38bf8e505086857b31a558d621c8d1632c5591790e14d4788dd1752ca7aa969c97a0284ab3342acb097a0ab694b098aa5823c5099aa48142a499a08f4d42acb7b0a18b11eb09352d54b3851d)
(br 142
(k 8 13 0x10a264544b1ad60b316e9e85a89e93ab79b27c8285252f20c51b29283588f2965a8e61691ab5754b1691695ac6246c96a9e97929acf8314668955759f534142b49514f4334274a69b254466b4a628334691511b24e9420992f46c86c8cd2b4694a698aaea96c582ad210df8a12ad4b5dc5bc55c1694f58b70c6b05a9322c44f26cf312129a149484ba8b48bd96f2ea5a4f317a9e96a0b50d9604ac8cf97d0ab0d92e58b5a54b29a0b91325a84e9b29ea4a0498ab52cb516e2e40a121c5a956125142a59592e4c914705c9ab13aa5b165bcbd574f513529a12a161524b533411ea496105a58b0f512a2d57d09d2dadfb1a3322febea8e17f32262cb918ed5abaa583d56932a1855a426ac59635456b4f4e1)
(k 9 16 0x46aba5e8b11d22ba9e92504f5694944947153d2725e95d3943a44f467c5a467d6b4f4a89f272ac616d2c60fa58cb15342de67c5b9633e45885d4b119f2ea33eb19f245a7a2523242dd592c60b7395652eeae83cd3d0f9374b50a6ad24a46485eab258c2b29b93d1e209bab2b49e658965494cd0e50172bb88b3f54b2a29a818b5a4b19512354d06958b1662e47c8b762d510f958c5892a31658c5a4b13953d1514d56b0172c5a7a7289504d49c8953955905c97f3569aa963357718501bca59fa334b32542ee4e4b317a2b4e52355d05f4ca9fa575391472729485084e5773a46042e4bfaf23e45fcb152d3516716639e67cb785a58536a655bf32ec585689c852cc6a72d686c96915d2d29cb12c59632341fa4a49cb162c6b59629e96a7082f45c8b2a72a587ca420f917aa5870ace2fa6545f45e9952342725a4bd5953d04e44caca5f4bd09c937594f94842aecf97518a2845bd8b0b297a2d2a39495e5292d426416716e2d2dfb16316b7a7a708c90132be95952cbd0c697a0c6b5aac9c26ad3919233e5ec2e4648bd52d355dc27a4c85c98b26a5349e8bb85ecb4a7ac5a725e8c95955d05a4aea965344a99214b29ab481acaca7206b15ac599f5a4bd0a68c9312b49393cc8d0a596a334334ba82ad8b52cc90558c5972a5817255b6a668b50b52ea9c852cb3b16296b1aba5eaca05f5692d46ca962ea1565658b4e42ac274bd4dc0974e4bd0142bead258cb713233e2d24397a728d94f4f9494f5)))
(br 71
(br 112
(k 9 18 0xb50e50fd1ca68818b6accba96b695d2d5390b89492c22dab486a4beb0e9c96a9e90905a8d61cc4a45b4aca7acf82d24a56d2d416a9e866ab2ae90926c14b3f47a8b54e41ac49a9a30a3d44a49c96a9eb16df8a599f0e79ab57431d3962c14921c4a939574a685a85bd8b5753d394063b16a5a720b50aec5a7a7e85645a82d56d52d3909c95d26462c7e8b7a962d24e48d2d53d3d5890335495745645742c65b8ab5348b15d2ce5aa521fa3161895b4584c5ad21496b56361cca96a16a31e6158b0c75441bc49ac6b58a5861d690792ce4c88b16acf86bccfade2f6d5ac62ce1fa2d41165e8b51adbf169126d585a45731216a5a46b5bd8b5753d1b305b4bea967285ed592faaeb3e0d60b316e2855916aae8535792ba2d54b62d350aea9216e2b45a94b4d5093540316a596a7a8bd4e56d02dd695ad3d0b916e1812f2a596a9a9f20b51472b259d5d0aeb025b4fd4a4a885655d0c6857354ad99a19a2f4614a113a7ea9a0c592ab385ec4eab27aa720ad4e41512fac79372b5091fa13a1424e4f517aaca6a16a3622442345c4ce949312654b51842b2df8ac9a967416a3d5cf624955743623126758709b18eb185ad7d2e26746ad7d3726fc61366d898962c2e4d89615b4b504d8a68a6baac584dada58cd50dab466344db0a09b2c24a58b2c65a99ab4813a61cb79226a8292574409226a895335510ce9970c715d34ac3b162ce65cc797d3162f56d0beac65b5952d4129312c396a7aa720b5172284c6ad265432e9496f58c5a4c695d5b40930d6d585b9515bc3b0cb876ed8b48b495d4a41264aa72c6b167ea7a61856c2d26059767d4917b0b4981524a6b3ea383f4b90b4a92584525872d43d4b09513446343025a4932dadf8cfa8eae8354ab17a2d25aa12a5830c5487a9a50f534ab587a87a8fad88d29871eace9612d56909516331ab585b8368c7274254cd30d514f51d)
(br 122
(br 124
(k 8 13 0x16551c05761c991891656c4079142d896b65d8702ac40b3e6a85089d0da224b90a10da5eaea61a7a121564949491494dc30d3555c0c14955908eab206e4c35d59f1755b52951ca48cf8d198d0359562846d0d1aea62c67cc5ad69084a99a6181acbd0b70972f4e50b78851d426cc68d62ecc14953d5a430c2dacbb4627a5d4acb6627ad58cb82f5970d62643044e9869eb169c81362bb0e3164e4a496a1562d24e5b116a6258b2fa31667d6f10c136cf85ab2e2b85d5692722de5a85bc4bb1667cc11ad2505a46b494a49393454b)
(br 106
(k 9 14 0xcfa924d4524b4a7a0795e418b4f5a15a4176b1817cab67d4916318d2f65f4bc96767c67cb7b16ac8a58b7ac659c2ce2dd3d18927a5a54b62c6f57459c564a593d3c4296bc9fa18b2fabc9491a92923c44eab259c0b3b1ab5ab20c1285894f55d0ae8ac8499ab5754b26ec5824d7d14b27a508bb58c4da424c84f4cd14b3c417d1a4e8a962960bb2453d6242debd9575655d030e558ad1ac644b3976668335851bf5743344897aa58ae8bd0c5a9a30aac99a9b81acbd0cf987684c4aba9ead2928908558469692f4624b90d5aba5952152c55c32eb19b30b496f2ac5bb16aca6e0bd1726a4bea969a82fa909762425b85f4b28fa18ccd525091672921422f4f102f5a331a9e94930426c2f69eace5242554d3344a4a6826a508bd3c4254c113aac853525292292535293355717529a5245a4ba90913a2da5d44e8611ac2749556428e9484da9a2d2a499a3682d2a6a523120950b2cc95d5a53d26a7e85e55d2d25941a95e4ca967574284be967564b2af66ac1e4b4aba5f4b299531a5ec5edaf16532abc8fa25d491471d335e65d630ba97d564ca8be97567da30c6afac5a6e1491955957b2fa3462ce204b919f4a5750a11020aa274996242ac4c83124cb1a6e5675ad3d484c3)
(k 9 17 0x182ac825cb7ad29e92107e859d5d0e7af659d392d53d17b0572fab19950b5172c5a4210955c62cbe8d197d51d212922ba9c860a7a0cd0da9e9491692ae9c89c855dc5312bea4246ab215a31a1766344dad2204cd1fa0b3902628d14e54d1b32ca1095f44e8ce925335590c6ab25d53917d0fd15a3346ad755a455cd19ab5b54705b4b515a908cd52418a2b4f11fa09b55cba9693354d1691652e25d4b49fa36216962cb6a725d5210c396d48416e59d654e41bc6d06f3f4c398d6c461d393123165b5cf2ce46867cb1a423169c9325a82f66352529ab19692ea66a7a9485f4baaba0b9484b485b4b7b465ecc156409931235e608d115a90afaa481e43689d484312265212d25a8285211690a1132908a22d25bc753053d29a8e8142ab95d13a4e406d2755d2725c82f6ae8da2de634bdaae60ab29a98613952c21294a8e1292725a89d4f44a49ca9a1092722d4534b495952c6b0b50a5926cf96f17c24a264848d64db7e1252ea25d692422425a53912906cd591acbaa6e2f65bd3555c0b3976439e22ce264fd021a5266a9a16d14d55cba833a5e59f5d5694a43462cebdaba5d52151c19c4b8d886c5292b2c686c5710f12deac929172b48b8959574ba8da3622749c826529272e697509d255211390b4b624e4baa525aa7a6184846688768c52c6688776c6545b419ab78b5655a314d6acc3035a964f42d2a693d4a41ad376cc2525f4b784d8b51ad3d29a52d6309c9694945a4112b492967490825c488d624d394f4574668fd126a6b16b281694942e4931691ad4b0498488d6b49214f58b0b4a961252d630d694f56f474bd09913d27205599a19a68ad2a69491094d4c491a34617b1729c969061c9c96a2425c93233a4e4bd52c3345746697aa6b161875a4ba8b50ab15a2d54b6cd6500bd126cf96ab4a7a5bc2ea5a5971971265bd9f05a8bd5a43452105c9696fd5d62d4b474f3)))
(k 9 17 0x484f90ae92228e909aa0684d55742d26a96a9e85c8354b92d2a5a4a0ab15ab48a95341694f45bd5d15d32e2ad253555933462c4d9490aca7215d264172b297a0575792e456b166aa969281222d4b906ab1667d7952caca6a8480aea5b2e15a2e45a44689095d26449a9653448415624dd352c3554d17d9f05a4cd126a6861c6315618a0d516a9089d2e4570e617cb496a0f22a42b4733145e85a9691852c2909724982658d16a485872d22da604b4b3edf8d60d615a2d4c399a1522f4710b52756f52c29ab49511515ac11ab48b4a425aa7ac582b666a9a0cbb0e66a9216a9e9368e816a5440ae5a99a9e9aa05b8a1354948c2824d213546693631d4d121061cb91225a8ba99a9494d16929216a5d42458d484a882c99a6aa7a61804d4c32dc9113aa89aa0b49aa1696845b9869e99aac826cc599f2341392d48d0beb1e5e42fa685574dcad30c33e62c2dc5a91ace8644ad16a16a46b1a05caa2c585a9752aed999f5f4d5424e90cd0cd2125e9890ac8ac92a9e8d092905758c2ac598cc936acaba2c614d5b52949452418a3054b4942ac4da6a849aa0811424e4c527a09d5653515928e0a136aaca425445646696d242a68508c70a1564b6a7a0a113aac96d4d4d51591593a42dab196935418a5d49b3343621b158cacad2544d52ea9e819ab1a7a1634f4d52a20bb58d4d4941815646b0e90bd9512ea2eaabb46ac9769ab6614705d49b142b184eada9e9aa2b209d564d54d59909097a0a6a42334c54a46a84f46f18eb19353f4c33c431216b24ab4a7a6a85b45ad3d0a5afa1a552d6d067dc512a625694f455ccf969296aea4a6a8b585b89510e929f2ac8b4817cab564b282d29291a5e85a4b1a7a055936a4848ac61a32f64d89eb3e62d5957429658d6916333e26c2acbda96aca4a6a8c59f26689c8cd052d7d4e466aca19a0b526c624b952c132254bb16a2dc56a9219f36662ce90b519f5e54b4d4d5424e5)))
(br 55
(k 9 14 0x26c5983d42f5091861e230c948e968d4755c17956474b460316624ab3e4f549413a5e8599c28ea961861c2a882f4f52122d44245dd791fa70a969a8b28f90e930c1867aa3a2ba1962c4910a91cab48598e92d42c4619fa70a7ab78ad839a8e1771860c3485792ce3a55b61c3a42cc7482551d1d261a8e18b12a2cc2cd633843163e8b32c67a87a8ac9d261a7ab796e09cab651cb3ada1562c5593144d9e20a896e6a9d21aa0d51acbd18614b0ec0b4ac66aa960c59aa3e4b34f46b6ac574a5832a6ab660c5354beb46908485a34a5470870d526c25462862a4226cc356cf50d9817aa5b562558b1367987e82966cb56c58ab0618c556c30caea8e15d52c2cd3d6acd53d51d00dc2fa96c59a731e0d552c15a6a8bd1adab0bd1620b131e2f49b354474588bd30d5b031e6aa4231e949ea3948ea8e8492e15d35417a49a7234a5e4354e91629a82b4f11350d5564e930c14b62cf34743a44a81d25649913a2c69e94b12ab796618b624ab059d77074b4656cc596730c52d630ec93384c7)
(br 47
(br 99
(k 7 9 0x494d523a2f433ec59366187091d62d3d13d67cab23a508ab1ba2f227a749361633547e91d25c5765c08ea7acf85085a9c2a595629662d4b16a30c278618619c23c9421aa2d4949869e9353a49b5bc08e9c2508ad1cc212474c917a2dc0a1564e913a2f4c325c2d46a8508a68ad3a4c326d5b)
(k 9 15 0x70813d2d490986d59261670b38a11567aa7a3a4bb0a4830ca14f5b30a899a0e10a13d4c34f42ce7aa42ad8e605a4c32c67a8544b495d62c364c33853d1290b191d2853d2929081fab49c2424e924d8715127a19a16b2f66acb194262d3d1cd6f0c797a62c5c83f4c31372f4a1078b1a52c3d41ea619f29095218f2ec76d4b2ac2123846184958b565370bd1562d4e39cb0a16ad4b1d32c65ace18494b596307d30ca1061ac674b2e04e96e2e5250e157426a3747e96928474986d585e82756b2ac5b8c362d3d5bc3d4729350e5494152c48ab16374cbb18b6acad9864754d1630ab142669210c0963534e95244741d2618bd58c1862d45ead617a92ad209b172284c35753d0a90f52ac5ea9619d1ca9286493512522d4b04697a2d6708f90e90f51d25a84d4a113a7e9869eadecf82ed6309b97609a97974d6f52c2ed6b67c152274c36cc1864d8a591d2e425430c9d1523e830cf50c34948e9421fa74b2eab90e2ba3443542d2574ab97b354e51973e52506a82ed253e4e51d2b189e826cbd06493a928d505ea7a355631350cb9426aab27884f49a9aa749861ab3540b74f4d509c94b65cf90ab16e1aa17a7c942ce83e54b5e4296cface9285947caf233e4a49093959cd10ac92109e972b389526e2c8595392925341fa3659d2547d1592ba252a6826cbd4e46ac3558d17a17a12c5902e96365c5a490ab64da7a4d4a130cf503166c95149467cd5aba12a484d13cc1aabe8564d56741a22b54929abc9ea8e87a9591423a46ac2b2509ea394142618284adb3e5fcc5ab292a6e0bd24539048ab662d350324ab13523a5c9e61262ac7283565cacabe9612f54b42497))
(k 9 16 0x13d04d935284162a6935314f112909aaa26a9d2242139314b15b40b13154d27a03e9764d9aa3a5630aca4a2d29494b0930b312158c99163136929aa1367985d827499099354b33e40c113a4d8fa59c2b259d393144a8252d38ee0813164a53d2424d942619ea09a98609093d58c99059a964f52504c8fa284c3354f50ad3cd1d0a59ea1e22527a98647426e569e62c626c26cb1049ac6569aa8484945a99a1362844a4b31292925a9ea4740324f51f49a9e219a749360cd3c4648e903c4c5ab24a4f5484ad98b2de7a91d2c62c63b9fa508274a49392527a8b19d25a9860909ea4c84d8909422524949a9392d4c33e42525bcfd0f512a1b45bcfd2cc5a4ae93913d1d24994b0e926c51cb31292960e92524d8b34f56f2d4e10d124a1fa13a5bcdd07eaea29a4e52526a789864248e84249a8e51b42d25bc9a9391dc4749a93927a52c9b2d44dc2d49aa522724e9fa709624382ed492de10919a3d4bb2deb1824d8b2c61b81f4b10e51ea4c827a1d8fa56816a4f4e11eaad89ea8e07d4f427a7091d56c425471dca104f4f519ac384dd5927ab78bda8e598e63561d2275633161ea4749703d449569565370708e52847485a8fd58cc5a7a27a4745a85891d68d475bc8709494d272b381dd2109310e1592725249d16912e6a8fa4a9ea1ea688a693d06108712e4e8398773845328413d2d42545082853d58cfd19a9484245a916212254508ee6a9d26196e1391369285889b1d29a8dd027a5349b13529aac9aa508ad0d509a9263b83f4930931dc9515a02d4a158d3d29a2b49b3a42b24d4a11350ec3a43549a9424d9ba61818a398970b7068876498fa79a3a09e86a8b565c991cc5dc6184f44f4fd2847312a5b86a8b504f4770f25a89530c9b0dd0b185a95129ad5b52364ad9421622c652cae8d11352964f4ae92a5a8760d93542baa589c95d4f4b526c93384c7)))))
(br 183
(br 47
(br 158
(k 9 15 0x11d1aa49551087575930ae90ead85b4505312f4504e152c1ca3545e96b0e5495590e123a0d53947ea827091d2dc24aac86a8b710eb599a08e8fd5aca092521cb954415629c5b8f32dc558871aa5cab21ca988386c4ace08729c564c4b7e9b86248d16e15a10ef780b643bc66acb7505a53855d0b8956087504b29712f434aa09c2a5b1605729655819a359561fa296ce8bd9ab2969898f0574b51aca5b167094e03d4a1674748b5a6262c732dc3e48e98915916a3f4ac96131270b163a498a82172334749311faca8f78ac87aa3a5b8749312d23f5515ac3840c69c2c9a621c2c5a821c2c4aba43b8e1e61c22f4870c7a82b685587a887504285255643d416a21c799eac4821cbd31292a960624b538411e6a88d3cc5e8b58d50c8ad6a08708b9624ab6fc1e6558362988f52d65d5412f44a45c85e8b916ab59c243abacf83858b2da0d2b02708b3ada0fd1522e4873d55b0d50bd364494cd5640d55644d5313c40792522e4c7274354d90871b26242e4c4b4a7e8b48cd8ad142948b91b25a9c20b517a378624ac9c22f4b3b7e1b22e4a70e12e25b86259b05e96a3127eb3e439eaae8928b8af61722a44a89d31c6c813a37887384fd544c30b50f51ca334b59f24743a4788fd0fd07496a43b2a31a31c5a8d90569d22d4fd5c42b416e5a82ce4096a2e4fd3d42d4668ba9422b4e94a4c30c716a3f42dc568bb18c25463d670c631c5ba526a816a3791e1fc0a9172a09ca28230cf121c364b72f563)
(br 160
(k 9 15 0xb758d912a26145dc848b711d0d91ba848b7654728b962c6542f4558de2dc72a620f51ba394644b698b67c3d4b696a17a324fd5743f55102da8497a7287e9e2b190e1fa3d4494ae8ab67c2dc7e9251cac58c78b70fd5c5630cd83847f62c3d5632dcc792a0e51fa7082123f4bd3946eac617a3241ba5e8ab1e645b3e0c496a312ad9ea1e2928274d1142374fd30c8759c326728f50f51aa7982dac9aba3d42dce538417a558559761932f46191e1861ea6494e35865cbaaee0bd1accfb1611d62ccba620f524a5bace4a8ae93523a135644b39ea3742f4f1122ae8b3a1215672b3e070b127291d24ab486e85b8bb17a384e5634875640c5956638b517a37823cb916a32471c312cfba662cab0174ab1fc4797a0f526a3f57d31a0b512a31c7285591ecfb1270b7e0792d25582d4ab1fc2f2798374b517d2da7a98526a7094ebb862ce599f2ac18d6c4c496a2e4e10b48709fa2d4a732431a23c7eaea1251ea595970a13f447b625e90ea584d8b915a3745649885a8c2afa2b652cad4253505945a89558cc30a89614d4e13f4e9)
(k 8 13 0x1ca5948e83f46e8e521c31c2dcdfaf6ac8ac84686198b2b5090c31c2325313a467c988c308491d2f46190e19d2625e86197219d324a705e8e1644644bfa6217764c6185e8c366d9d2746a8bd186df9770dd17a186e190e5fca15640a13f4549861c25a8c7887424e955d3507a8ba863d252bacfa52594cd1353a449418b425353a4355755443162ea33ece9ea94833a50b3e1c75dd93045aba156848438c730c53b169a8212c59971865b87a8e521c0bd23c5b9cadfa4aaca6e05589a979384a717a05eb366acc591ef78de1892ca538c59923162624957d092b16b29592ac16a1fabea624742f2be9591929a9c20929563f8cd99f3164797adf86883845e96a19253a6a0b69972ea5596a1561355e4e129d315dc4741ea3f5310bd4d5790bd19b19b6c423c55b3e9a833e70b3a8ea1213508f316ac9cb2ca5e8478c497232462cab3cd2521d4b)))
(br 63
(br 187
(k 8 13 0xe906acd1ada66884ab27a8aca3a01cad1adacf9752d45657916d4253107eaf25b48ea961d25d4564f54dc38468d091590871d216a424b115c3a55b0c917d2f57555c1c27e86497d1c284a969a84d5090dd0b6afa7298526acf81f4848b92f45b9893d46e8e50e52e41ca5b8a142432272ac6438b15d44d4e90dd23a15d172cf9693d41755ac2844d9765e8ae96d17d2dac49c272ab217d3d49a8b4a3a070afa5b4f50b49c23cd1d1e41d529cf50a10d97551d65c2da7a85f4b499134e5e4f52ea364bd0ab16a2fad2935384fd52d41)
(br 207
(k 9 15 0x7083d4e15053d16d27a5054b07aa961c13125b4e514b15d64cf523aa087287aaba9eab223a0384648f25acb3ab2ae8615d352d4169c2baf58aeb2604b74d4b05a9092c4394588e913d1ea575935048eb4605056d68c9e9ca4748b51c4745652508f1fa1923e4708f23a43a46e8e51c258a8207e8cd26c2ac52c9b3d4749922b255c2825585a932a59f209eaba52ca096609e9ca27aae94b2ac4b0a59594d4ae858a7a2962c4274e95049b385bf07ad7b34655819a728428fd384ab12c0cd3d4c90993e43d4614fd2ba282654aea7a70936a38ae0564cd4f452c508ac98a8e9561323162bab59563989e8ae823c4a879574f50b51ea84a821413d4312ae96d4f54726cf309a95923abc89a8c4a7aae89a852cc917126a5e9ea3c5250474791672f27eba670c65cc29950aeb0ad58c297570def0f90fd6559b1630c49ca2f27e9c22ba52cf514b1c28ebc6a082d4c90dd2c452c5889e8849ca3747aa825e80f52e4c91591e23745b4948a59fa7a97aa08928cd0e54c4395092c49b0e923a11a4742ba4d8a1504f50285412e4ac8234b93d42ea6c5413c4bd2cc5314104c4bcb626754b5f452c57492a820e9504a5bdeb881c25c8bd13524a588929753e49b13d0f524a5e54132c3d46749897a3a47c976ac83f4a11310f52b2574b6a826585a816a949fa4f4b1072872abac996d5049b51da31930bd1622cd9b05f4f54c44245ca6a17a92a964dc2b29299505cb125c55d0aca4a16a2e45eabacda7a1722f42e4790bd2ba9482e58b2f23a464cd8b2e5b42f27985592917270b12f185a45655d64c424b48f10f152caeb621563e5757bc29617aada122ea395630992ea7889d1724a4bd1e62ad5d69d41094aba4f40bd504949ea0b378ccaa7a475a50f3129302708b16241b12f41c4e166c2cc58b56362162ce8b968d6d51c8b1911592ba166278708ab1624ea7a26a58c17a729354c48e8728dd4242b25589d385415ac87)
(br 197
(k 9 15 0x92bc64380bd3d5252adbf0e524a1ca1e636472a4ab4821cdf9c22dc0b73d4bd0bd3cd650bd1e6189254624b896a708b72355d4f41353a4b70564f91e6156598394928729255acb29563cccd0494ab564c96fc6b07c9657bc624b2b7eb388e8f907d12529c8e99216b26a708c92cc3943e4cd23a384b70c49e23947097243aa21620f52bae78384e91ccb7014dcf2dc2587a9091ca2ea5c8728f522c3984a8dd36e70c6f7bccd8575b10729724247a87a9c2c4b7eb381c29e8729091ea1cab4925564325512ac2f4748c90ab5643f0b117a102598708b11292f45a936378d605aa7a3f4729c21fa624b39593d45447ea3a1421922c4a70c49b16a47c966e582d4c28e52753d15d1729a9c20f11fa5d4bd16a395310e11e62e51d5ac4f47283a4708dd3f5630c9172a88564b3ad25d45d4fd0ab1662dcb39756c55d7bc1caac9650395b12e4508274e1192538b35759b15d36e2a211d1ead88f265c2f4589fae581f25456d32e9e8e9169565e30ae9652a27e8655632a2d88acad2f793643a820b53e45e87aae21ea156849e62825445053d26a708a09a30384b3172458a08f50b55c4504e126d9b21c19b342d8a8217a928b884747a8b56c54111d26a84879a4a37bde282564b282daa0b1256450535384564b294113d23a3f470b12dc8162929096241ea92aca1ea47459509504f36fd4b)
(k 9 13 0x28e4f418a4c8b11bc0de9a9a715923a2da282ae88e95914e77d512ad931ac65c24a2da4c54169c11d4c4b296a16a3f54151da30788d91fa5e85589917a7c827541212708dea587e8988a0b96cb8849410aea8252da756c5d4ad858b220f11c284a9624a5753d0b6b625745745b5b15f4564aeaeaa0b361914742ba4959156451c5753d674748ab95113d574614ac99132ea0a62c9847458a7a07ea82408ac95151c4f4acaba508849d223a15d4745a4ae959504e11f213d5a47e8b497552cae8c9ab25ea62d190e1922d6708494cd0b7565370f52121ea92a9607a96b2f42f4589f21ab654e11bc2f47c87295d384870aeace0b1384872dd3d0172e9aeaf787297a655752d66241cac898978c7bdd321c0fd5c4dc8be9951023225cbde0bd3948e816a5393a708748b52e5cb21c36a644f1ace11d14c2d48b0408b121c655677bdd32dd930a717a1952c270966131172ba8384589ca37474b6207313a709fa4382f4b913d3844f47e9d25bb5612531a728c89970e52c41727290eba8634e51c21722dcf55641c27e92505d4d91fac896d3d54b1d21b23f43845cb62574e51fa4942dcf578c574384648bd16e7a85e8e13f5d359da750563))))
(br 71
(br 97
(k 9 15 0xac8cd51ca88b68cdacea0859d290ae92aa09fa19151d1d09d09d355350cd1413f42b26a8ad9592c24a863c951aa2e4fd1b12d6027936d896b1e4b08b92d5690c704a9352f458d292545bab250969354910ac995244cd0b48b9734674b0969254362948b92d29896a2da2dc2522e4b4b36654c4b4a58cfd57431c2ce6a9223342e4379faa8a7a15951ca09510cd28217551ca0a627e8172b3a829282f4fd0628996fc5e85090eaca6a1aa0d55049a8ae9474a4acada15d2b29aa621aa2f417a3a9721223f463a52565634f4f10385bf6444a49a97b05d5c133a62c871c10e12face8b49352ba6358b6fd594dc1725655d2d217a2eaab8acad2988ac8b697555c19b59c66afa19d66cbd9ab5b5694a5470bd1fa0b517aae90e05a96d4244255d66c4246e4ca86f17d2da8496a0de7eac6b382ba5a4ba90967c6d5654118d0b2b52099305890c6b7e67d595742f451cac99a28e564c15a46743845eb6217ab182ac594995045e8625b13855d2d41644a85cae232a3624cac60e12e4282cc82d478ae2505a918716ec4932ae9fa9e9ea0254ad16ab1a820b196aa09572a2988354584b53841d46aaa204d9612d4584b29fac785958f61c164b08c72dd634f42b2788b51fa2b215a3153154416a4682e2c7aae175655512b5094d4e9)
(br 177
(k 8 11 0x4c4e523a3d40b94f54109eaca1721ac2da35a12a09ca2b22e2564b2a9634e0911ac6f16a2dd413d4bd0b71590bea4ad3a9617a16d2d42d4b93948e8244570de17a2ecfd16e7a8e95041293c58f0de2dc16e948993a42ba1767ea82564f54f4d5098aa2074da761c84a3a5654b0fd2a216a57416a378b75acd50dc9528ea7a05c96aca9592ce67cd55748e8d899f3d463410eb682dd594f49116d2ba2d69e96a7283a6b3b4e27ad5869c5a8ae29659c6f16ec389494b29cfd504e1)
(k 9 15 0x322df85654116d4f4a3b2663c6b070a7a5642124c5cb1c215974da709d66c16aa3b46a58de0b48b563cd395913d2b2c98d67982b252d0924a19b3d4594e555c494a09fa16d3d4b52f456ccd8de11d1ca84806d52db12f54124a27a5d8ae94b0e52ba4747048e99d4f5472d457451cb5049569132a597a7eb464381acf307082d4e16fd4b1bc564b7031a55b7e07a8de1566aab2594c4b7eaea7a0570de2ad5d048969564bd504424989750ab33460aa23585e47a83f0b51652f4708de2b227ac483d5b10b6b1270b722bb7ea59360b5384494304668e516e19b6d4c4a4a9e83129e96d3948ea82ac8c485a83956931aac83ccf51fab3a820a09e25947a97a19a1722d4f53cc1291322e4b52343945a8509893f5413853d57435ec482f49b1e6cd8346504b55d42ea685412e2d8bdea58334e11d23941f2384e523ab48709faa890ec585049e8ac93d2642e529354334394669162ba3947e97214b27ab68ad9322962d29e91a5a9c22822d416d4c4a093d51d690f527a4d55913d574ab0a3ad256417aac8d699b16a6243d5994f55d3cc504a58c497951c0fc0b52827aad2575472340a09eaa3aba4c8e61e65645e89e9c20b53cc4f49a9852da5f42ba5ab26708ac8ae9311ad2faa5b625d4bd50416c16cf313d2ba55ca59c28e817a928d156416ab693d17a475470b695951d570504f526a49472936a59f209e95d2349a91d2d42823a8a08d628e29651cac91a1222d5411592961d45649d474f509e87ea8e46835a827897a29835ec897a4741c2ac82d47991aaea7a0e5212ac86949a9752f47985e8b33855d5056b21d9f)))
(k 9 14 0x28284816262c9a8964e84f49a9aa27a52d1d0c8967296b19773f4990b38362c662c4b254e1012a70a7a4c58b0166c5a7a1771ccfd3840e127459b165dd1d52cab03d54b0575292344a46392a9e9c21ea2c64c4f913d296558b1058ab216258c5998b4f42d4166bb9634747a8bb9792c67ea96708e61824c53d0c15645a8b13e40c5265590f54f4f329603ca96988b115d07309e2754b2d4e126c5043744a4955d41ea4754709d1ea375410c118a275350408923643c47092235ab21623045689d0b19fa3646b0788569c23646b62c1c22787e8f51ad314f4c329c394588e909d1623a54102757b316598a70ac9c2588544e1135424e907c93129cc58b34f42cd671cc5043160e51c23d5d369d411e335e9eaceb1816256413a244fd1292b53d38416a274953d42824f4b515a748761312ce568274953d41229e8ad3a48b30cb711d0e50bd0b6a3a4c4b55d430c849d21694c44746e8e5262ac8e968c3f4ba91d0f54a42742ea4d9fa1671367ea52474c366d4709d1fa16a1092f46e89d70472962c884249897a1ba3a4c35d42ee1d261b361822f458b46acaae9a8728dd0fd5b44a89d1bacd878da758c2d43d56962d6706e96a0bc936619faba88e9350e51bac68394d117ab4ab226a3f44e9d2a08788608504992f4f504c93a234e109116a3f4c30dd1ca3f55112516a1f216a8e8b11d22822c4c4a62e387a879a3a152162728b53858b04d9c217a2d4f51d261ad20a71653741324a4e12d5b102dd5932ac598f63418f4a4e13f5634f426a5e4c496a17aa090901cb495813044c4b50c113a689562b20b5604688fd2ac3f4812f4f505d4f55049e935135424f102d58b3d42ac5aa3a79869cd19311fa7bcbb85a88eb124d58b2ac4749e8d88b51fa9a9021a22d44d8a7274e152c87))))
(br 191
(br 63
(k 9 16 0x15656c6b05f51d5749283c4bd1c23e46f05a9252bad1956a58b58b596753421224ac6b4ea5859c7095d1251c24253926eac86dd6b15d59d4d12518126a8497922c79ada29a495c11fabe9895a442492ab2312aea96df83cc6fc3f11d09d3d4708dea5b56c5827224aa6b7eb38474848d659c1ea47509070ac25a89b936b4a8e1391e65342f44d4f33c42ca5649b4ddbf07e88e936b0a8eabb661490788ab5349baba35656d4b69c2c4324136599c2212588ae08e9322c45f4b524c13217d4c48e96a498962da1ef2d5691892123843851d574ab0c92fa16a574849c20fd4c4ac93d29a5885f4b53e49b68c26e2e4571752ba11d384b91594dc2e4f111d0b129a5647091d68c2d25a975212475b32ac4b22d4767c14d0e113d3d55b5f42fa5aca69c2b08de1d23e45e8538b31622725a9c22ba2ba5ac92a9a0f53e4588ae8a716a2c4e14e4475492745641f2be98952cb90ba95d5653769c18b29cb915d24a5ad4d29215962d371590a6b4eadace5bac62fa5b44259f0f155c56467d7d2c28e85f4f50c93f45851d079afa0f519a5e8c93c55d4841793d53123a0f51fa5e8c90798c96ad312223161ab316709722ad1d5754b07e99a2ba7a873d5d2f2aca6e0dd9596fc6ed5b55c1c2ae87c856d5d384b91e22ad4b4d428ed199315d0b765452ce114b2ad7d1211663a5610f51ca4d53707a99278a9205d5953d4f90e50992e4574574952967a8a59572b68497a1ea2b6574fd14b2b6584ac95d4d4e14e577)
(k 8 10 0x3d4748708c31d2b08568b49672f27a8e93555b01c24e895574d551c316ae830d69242a6862cf30f517d2d42d49d3854b14b0ac98678aae0e63165e413ca593a3c5636ac26c6197b0f10e123a30d6173c58430cf155d4729c1eabe8ae9612e215d6341aaae9b2d386abdec583644c97d52c625490f52baa6ac60b13144d8e903145e9e29aa124744f4a495906197a7882b47d14d314d53d55b0354f552c9882d255cf53548eb66023ad99aa848d606a9eaae88ea12a59361df5ec474a68535673d5c30a7322d98ac98a3a5f355c2ac4f4f1574c351c97))
(br 71
(br 199
(k 9 16 0x7991d0cd23aa69370ba8bdaca7a91d51c31249461ada0e15f51d04f56d23aada8203c4c3316f3830c49b7e1293d4bb67d6b0498bb5b430cc5830d9f24c30cbb3d5675341b32c23598621c08d10e3ccb515aed8708d8afa5847a93d29abe8f1284569862782dab391d30c9709493d282709091ea1292d4a087aa124d91d0f523a2fa3c54d1b901eaedb3adc9a16c4d1a7a61b3ea3ad202edb3316b3a9a061a7a2ceb69c22ce84ab69c8b58c595b05db86b3ada26a33459c7095b3950923a0cd76cad83347090e2b461ace51c62c1c23c456ab651cb398627bce2ce2b68491d25c0e13356703550923a3855b26c2b65ace90d55b48e829a66ab65ac4f47eace70986c3aa20cd5948e8e106b3543340b38d62ecbd3d48e8dd9c22f84247c8f52f44d4539c243b660b4a52166a69353544a49a9c21aa2527094d23a4989a91d0a6a524749a9c226a51cf921d9f0484928cd5349aada14d3349a9c20be92619523456ab69a94d3a44943354d09baca384a6a724d4f530d570a09722ca6682e54129a7891d0b291d53462c24c37ace2d22d53d504f505d49505e8992d47ea7aa094d0cd2c21612825aa7a29a1612d5413f4e902649e9ea0ba274568d14954103594e2421e4ad0c532a3d4929e704698a3d4bb12556c9b0cd17ab0a9a789860584e9484c323a19a7a85c8489691fa7a85c97d07e9ea3945caea4a8e95041325a4c30a8b0e2a224254499081534c30c3334e90b93945a4166b486184a9767ea827aa7a6a8b38a71293341615f4fd0adada5356750430c2fa4aa8216d3d456cfd59d390b50c396a6a8544a92d28e85358b0b55f43545aac2618634b0ad20a72cc568b53f462cc68a69b15f4e55053d38563)
(br 163
(k 9 16 0x29615d2d2424b5034b365e8f3016a5f4f53e5b902da70a82485b9069d413d434e5f54129a70a965590976c8704a56d3f46c4baa7a2ea8494d0c49795a41752fab48c4941574f54259b30c16d344ae91a2b21721aa7aaba4c82e45a9aa09e9295b4b521208d1325a8b9574e116d2b25745749e8aeada754a6b7e1c2c483d55d2121a433a66ada6a9562d25b49e8e697d574a69e64d82ea7aab25c43844a4a49ea4743d54d0ad0368cd4845a9ea3c4572ada309e9c227a2ea949ea4d82fa949493d5095a4342624d52fa342564be97a212475a705c9693f5952e253473426cfd0a130a212b39791c45e44f49b212d49c23825e4849e2ae986bd819aaea521869e83cd291860a5b4ea093d066aba949c2b684f4bd1822e55902963349b3555d4242d25e4d54755b07e94d23ad18354e50fd29a7093619a16a0f5655211754a4a69aa2b85349493123acd8be9293845b4f921c2da26cf52922b25d51d16d1792da8eb4629a29a7a8aeb0a1756bd492dacd8a68709fa4755b30d57)
(br 171
(k 8 13 0x292ad835472aba4943854d23a4989a8788e95341e474874a9a3b817aaca6a19a15b26cf11d2a68d616a6aa124747c8c30ac94d384790d54841c2a685356b4d4e924c0773c49b1d24d4564ae93516b2b63a54d1ac2b2a58b697d1d29a8564c323a15a70a9a4987edf8729251fa474a6858cbca9a4d4b58c31f25d8654d52523845356323aad8574458a59352d4e11351d2334564a596d26a534d526c1aa3855d24a1ea3a42b2484a126d4d26a61b7e2b85244d49b9761fa7484d49309d0494cd5349b26a5d9e26189a91d09aa524755b0c323acb9c226a4dc4d492a525f44d4c33e487)
(br 179
(k 9 13 0x6fcf50d39aa3e5251c20e56fd3103d5bf1726a837e7c8d53d435443a12928708870b4b7e65cf51f298afa5c43d43342f95630c3542ba709260949fac68c730da7163065529634c30799561562ccd51c230dbf15c0e930c4297617aad90ea680993d46b0b517c5642f45c8b53d4709260f5574574ac8b2618ae86695d316c49c20a59c2c49ea5a8b3092a965acac86a8f31c26255d2e4142ae89d15d2b22c9862bb7e092ad258c564748f5634c30798e156c5d91a24a654f921d3d0a580d65ea962f85f4424b552c17a7a82faa596a708ca8bd4256924c16a7087090a4242d4f318b2da708559ea424b516d2fa57492972a58234b51a27a9e60b53d4f90f52126a86e4c48aeb3a5a8b33856915dbf0e11ea42430c10930c5e97618649ba62daadac605c9aae985db421ea12639b7e1aa39421261b0aadabad38394624f524aac94d0394ba9e25e8e110a425630384b53cc618bd1764255d0931ef65d4b21d41)
(k 9 13 0x32e47424d4d06b46a9ea4759775d4937eb486184f4a49867a8e5094a7a5041353853d29a0ab04cb525a4e14f49362dbf5742825d829a525d36a4929262925b4534e90b51ca1863854d29229290926d384f46694d3d4504a69d21d21762cd4d2822d65353d35432e9e94d19a708aeb1858c186a090929a788a684d4c329a3ccf11493549e94d13d29a70ac6948aeeb8ae826d295b48e890a9a0e11d2b4a82df85748ea922c6a6b4ead8498c48e158cad86245e57d2825589a83d4849aabc92656c2f2be9890be94d2ac1ea3c45f2f45340d65eafa709260b91ccf35b5bf0b695b0a0ada558d63160b91c2c59855f45f5632b6131282484b90f34241e62d45eb567a81cdab31a70ada49b4e0e12d45c8c497129ab195b0574e11ea5a8b903849b2d458cb956da7070af231614d354c499d5e4c08d49091bb312bcafaae819a8894d2ac3145c8cd3cc2d5992fa69cb9166708a094d3541562d45c8cd3542824f4b517270936b6b7e2ba961a7356ae89e8b4ab21255650956c10ea085c4aca7a062521564a4b4e7a8e930c2b2ae85c4c32fa10ea0a7a708574ba97d0ac9415d4176e995b57492986d385745e525564265d715cd558d37)))))
(k 0 0 0x0)))))))))
(vacT 105))
(vacT 131)))))))
(vacT 145)),
(brp 145
(vacF 145)
(brp 133
(vacF 133)
(brp 121
(vacF 121)
(brp 115
(vacF 115)
(brp 157
(vacF 157)
(brp 151
(brp 100
(brp 97
(vacF 97)
(brp 85
(vacF 85)
(brp 73
(vacF 73)
(brp 61
(brp 119
(vacF 119)
(brp 113
(vacF 113)
(brp 117
(up
(br 99
(br 77
(br 165
(k 9 16 0x33e69c4945e492b6ebd8929795dcd78e39af34e1993125e5b735ebb97b53c3f4544a917a2bc53c26492afe748bfa620a797968d6314f5ec13734ec49af302b18624b6a4abfb9613758c29a929075edb31adbf0df1a222aa78594fd1ea4d5bf03e95e14f48488ac622acc8889155d47508aa9e2828397f5f433ae397f11d1725fda75441515e49928217d19a4744e96a222a08ee262a78aec181dc4949887769cdfba617924a8393734ebd850da70749436d4989812be5c8c08c08ee4c51168c17ab68cd16d3f42d4bf9250eea18e926214526a4946b5e4a09250ee68d4311528a494bf9d24c5b502ee595251dd912fe3e868d1d17941c2ea76829a3abfb02e583b837c771acbf815cb528274876a62c181dd7513a24aa88cc8c10cd5d4a884a5251f57908aa0e24abf9d2cdade0fa5fc23ace8b6a626fced1be2daa08a883b9fa3357951c53c16a53cfd22a252534af6f42b47691d22a275991b31791da3f46f94f60d6302c6bca527e91d22a2480623b8b90fcbf92929e22a534af1311ea4a460d4558c17f514ed22acc8ea23a13253d155451f)
(k 9 16 0x454848748bd077504212a288e97924aa8892a82b4ade1cb2f615c077504239695e45149a9492827485766d6f0d999b09929a66cd7b7e3b8c9a9ea38544aca3a4d4a294f2e213528ab18c99ab5bc37eb19575ec58d4f5f45149a95766c1451e45e9295ec3b45e85854526acdadea0821237ca0b56b788e8bd1fac9853c5a9fa475af1471be22a51509282cdad28f9060e210968ca7aea28653ca514d29e548a79092f4564b097717d53c60c8f9a914d54492820e6bdd730653c6b2a2514f523a4d47694f47d7d58c2a2cd97d29eab9e229e11d17ab187e94f28a475af10916329edb9771fdab3060a53f4b1855d1523a848bf97b19b55ca7aa28f8cd872d935fc66cbd98316a6f8bd99329aa7a8eb486bd7b28e356544b487e97aa78445831291fc2f22947517aebac6a092e19a17b5349a9153a44d47a8d623a334534b488e1755949aa126bc6694f58c19aa6ad2a1819ab2a9a4d4e90f514f4d48e9150f52d2534909151d422a688d1a8611d5a5495f41091e4c08d111c8385ea9e366bfaa235b56169524ba9352a253c41cbf8b18424688df71d511ad9d0bfa9a504a8853435bbe68cdfa0e53d79090a9a4d4545153a5830a096a2b426a6f9411415a4475bc22abc90929e2c629a7a8a194d2d28e9151242c69a8bda2a3a8a09350d1052aca84a3a2122942fe569a253d155451f57c2ea4d4a2a123265fdbf14f51c135425572a25142a25a50951c1be54484b6628a10924ae097f68c75d935bc1932feb1b960928eeb79632fe57da31630ee12564d690ed28a4957f6cdbf0ed16a504282564bd17b535251410e1544a295924a84b5635b3a19a2e4544bd1931634946b12521224a425690948fd2ee928b22c619353ca8a2a5140afa9eb19594d48a9454240fd2a2dc9291297dd631515fd251adab0ba8a89594d5090d4aa2515150fd35a0d65e82a2ce94a6b5710fd4a5255bc4d5475e537))
(br 65
(br 84
(k 7 13 0x23e0ea0ae948ee49476a12768d2239bf15e3583a8a190ea391f14109717a21c6b04854f5d4a097951c5149aa3e7e84246b09aa3e514b49111c40d6e0829eaf884a6e3589b96751dab5d5812b45d82caa8a3e10e37c4c94f6ac4d4a28c25a45d88f94f2827e9ba2de14f2ce2cea08a6941292af8d6d581ac6f14725c4549293721c6102da3595a928dd0a295a2ce438e145569149282282b38504fd24a45543444d1)
(k 9 16 0x2ce24ab78d617d53d470cc9252d25699e0cf10e4f89713206b19e51d7514d53c7694133c53d4770cad15e3c89283325d4cf4749513a1451d41d54713228a23a4b88733cad05954f33c22a678575f4769722bcd104948e8e925c4c8a59452eab196f28abe969254b515e27c5a4c88ba969242be9729482da9291d05f5255a4952d42f4a78a78de4e88e94d17a57ca086f264bb1250a0a3ea28769e215a2e5091752be0ad4540d6ce9311d2a8af624a4256f0f12121d253d511e5c30769722744c9761622b429e568b109295a4a89d1d4604bd084abe1d4604bd5bc57c2b45a8ea2f51f058ca8a9e504ad33c474d469d5128657cbd81a22a8ea5354f04248a8ea5354f51c3c51f03455145457c1355d55f53d0933cad1760ad4c410e56a1212526a568ed154b50af96a0f55450922a494cf1255bc2be5157d1455451f030a3e1b8b481e4cf15f47d7d22a1152f41e48a99ea892553cad08489a2123c9ba4f81544246113514523ea79251e4ad13513508750cad2d4991c41692d45e9723342143c9ba28a454454a2b5644416a8a9d22824245d9ba1514d43b5450c2abe514b694b454b92742ec274b91ba4c85e84756914523ab38cd2d49538414f5a4a295a2e42e4bb07d14f2b45aa8e28e28e47cad1292e47907d24a23e5e8a797b05ea9ea391f2b5510be94129e1bea8abe64c55caf86f94171d6f0c9a9ea38a595714b3b41c257d7b326a7a3e4f8494e915a28a2c6514572822863847775c28a5353729e22a4d4d4853c8eaa25357557c03aace53d452c692a82d58b38d114f28256a221c24a42f47092952c29e3a51508fa9e37d352424a55f2e49d05a83e95a17a2bade15f05513cb9145172749762863027487d51c26a5356328a1451c4ad1ba28a4849a89d13522a515512e51f264fd))
(br 53
(br 165
(k 8 13 0x928529ba2a24942751f3443b45a941068b465e4a0afa2825e476aa22f250d252b417a4554f1ba37c0b92fe4eb7a15a2e46e87d6645fd755f429ebb97f2de9288f8a7b065ecb78a7afea893e1295ec1fabd85c97f1fd7d2ae5657b2ee5b49a8ea4943b49a91d1ba4944a45fc7f1524949d6641fa688dd14f6a45057d0cf4942b4d48bf94134653d7d24a3c82f4b928e57cbf854b064eaea16a4d43d4344a09bad48a78a799e3468f85493560d7d05d54333d2558c0cf302d3ac617a2be69cad1722be53cd3ae2bd8534d11da47492afe14169caf97f29ec1aa24b86885c8ad1ba4f89297b28e0fa3449295a2826e94a14124a568dd07f1c25c814f5f4b92fe3f847492af653ca9115384d1274af)
(k 9 14 0x14d14d13e254a7afa16f5454104f8a53744aad20a8a824e8a50bd169254ab8a89472ae6e93ed78ab8ab8f24242a4a6ac629e53525056a3a53429ab1957495511a329e2ae3c90914f2fe47429e56a12a88ad1d2a89350b523a4954329a2a229e9a8a792550daf58c175534a90bfa86d18549513b421cdf0abaa2515093757d28ab298329a22a534d7a9e17159cab8eb9cb50d2503754529e5485dcbd14aeba4a3754358c1ab2a4a1a4a3742b45249298329a689fa3c817a92a868484754710924a53d670d5aea5685e9ba312c8ace2866cd7f75c3741be6e85ea4aba892a8a059d255c4c1a8a14aa79fad7aa2b48494a91e22864d50906e9520ad494f1143425af1352ce3f44d47eb5ea282a4dd0d595a2f5250688f27ead21070f120e60cc8b5eb18d7a8e0bd60cbd8c9b4ea78d597b36669c15a60c7541c5eacea8a824b84d48a85c8ae2fe3793a13523a5a8d12124a8a50b18b3884b0aa8868a2a2fe3793a294af1830345512ae8eb4634669c68d5747c29ac183449d0b52546fcad6ad6721c3749a8d18df21222aa7afa21260460c8a9a753c4246fb66a893e163504849492da534d1282425a31be21213a6886f94f25426a5e8fd2e42ea7e89d17a374756a4149344a788a94f275990df29eba8344d1a8637ca78a78df4d563212be8d585651553c274baa9a505670bd15222a16753cfd1ea5c88492a04aa3a4547a9522e4529a217514a8e9a309ab228494129e56aa24babe0dd2941ba3793a2522f49504948494f2b4a51251251355c4af95a3741fc708a29fa5c93a578424dd0b396310957c3fb560aa1fc514c0952b495a2ae59c424769256ac2ec494a95a45a47f254871510a894d494a90af94d17ad5a6a09d1da2c6544af97a3f8494bd2527e972282424dd09290929eb4853443a4a1352f4b384d5512ce5f55f425ab05ea1264cd997b51cad25d37))
(br 131
(k 8 16 0xaf92a13a2b56f0c191f57c9f1691a31da494544a48ea57ca094d34457d091512ce535252b4388fe29a50ca08bf8bf95aa896947c9704eade1d223e2a54b07d0b52824d4e94dcaf1791da5042c65fd51286848b6959274971430bda8659c9714d0e94a5372ec7704dc7f0de4e84dd092545bc1a25e492ade60c22a534d12828fa961d21651f4264e95bd372bc424344a0925172b49670bf9672be568a50d124a4aaa212a0fd544a0972c183b97b12a22a5345883894a688a08be96d4547693517b2ce57cb69fa5ca3e4b87604255f26e3f97210924a3f8848ed24ab792a0d1112b799b0a08d124a3f83d48a94d3451f52c5e4172bc8e95bd372bc2d22544945457b2ce5c8928b48528fd544b90a1a12494956ac7f05a8a529a1f4d10252bd9a23b57d2a24aa3e4b8688a095114369d6316959cbf82a25e5a758cbf858c9913a1a22543f4b925dab059d4d292689095ed5f03e8a897b2e5791793a5372ec53)
(k 9 14 0xbe96958c6ad672fe34e8e94126a53c8a94d14d2fab3b565fc5fc5fcb7b56e58b79510a691d22aa8b9215125d7b68d5f0af058d7d0c097b68cd3aa2568897044748a97b5a414d28a6895ebfa962da59c274848604c4b8ea896757c1521522945a8e2688ab8bdafa28ab395f1411575ecafaa2568548ac8bd5449a92a4b8a897b38e2be1696dd7b52caf66c137296439522dc26e504a895e14524a9b87ea824e8494b70cd2d4953a42745b89929615e09d2dd471769b83e8929292da4e82e892afa0ed2ec4e8a54d44949091f2527e8aa4b97228e21c2ce5bca589d37c848504a78992128f92e52853ce9052b065054b10914151d372bc14a2749b89753c8488f89a93a2a5412ecdd07d1d253413d4b03c4a91fa1514c45451f24aa59376cc14124a5e4c0ade5dd4b50c8712511242410951c9290e535372825b8504848c207e2649d0c996773c22aa889d5ec4854353c2862a909282678549350b3a9e505510a0a868489d47c972b477)))))
(br 103
(br 120
(k 9 14 0xbcab22a25157b18353c29a53d750bd12a3155157c5f47694d14315233a6297b5142c287a6a2fe1755f5af14d35eafa3a0a6ae25e4bea862e52558c15152d690929a2b781322d5790fb2545d44a8b53451d57c564b492513523abd85451d26aaf84d57d24a3b54f25d97125159474a69350d114d14b4d4cb15409932c7a89550c8f8fb62425403ea4aa7a8a28a4948ead20faa294d5f4a08a293543c11d2558ccb0928bd5f4a691d17d17d50ca494d0a6ad2a798a2c69a9064b82d5351525e425c2ec57a4aa189507d1353b466892857a864697216315e4b98a3baee1351524f96f13110f2644d4af92a0c520c879462b83888d1523442f44d4b507127ccb21c26a5451f24a1255d44955165ca78bc97b179262315970afac6424a8a3e2b85149892526ad780fa9a8c55d44955165ca7b4e4baae29e18a7682b2584ed2a2a28aba6a8f8544f502c25498a76a8a15729e5ca6a8485457905a4a891655cfb25428c544af0952a4d147547)
(br 148
(k 8 12 0x2feb6a1e50d630b18ee5fd4b0f51432ea52d1d57c33e3d466abe0bc9255641f43baca1eaafa964bb2e0af95e688a28852847dabe2be6894316929665b6a15f14c474769f6cf8bd8b4a8643c8ea861a2a6941212af84247d14235e35a964b85796d16a3354b02a92a7da861762d4668af38412a8e8ed19a5482963594225cc51dd771653ed6f3265ecb185fd4d57c5bc1da5350f58c3ecd196f57dc7058a8a50c9f95f65c16a3b50f0951527d9415045c89518a524a194525c43c3d55f0b7a4a7d902bb96e23a53416eac96d514a085357b03bade62a960a93143ecbc90919aa284a8849422de2de6f88b08b3ec2f5093151d5a5470ba9da49435e65ced19aa2808365c35a7e25d1d0bcaeaa6abe0929792a462aea12a494c10ed11a57c7084b98a84a9618a15242425c6cd5f5e51d0b717931419a3154d5b5255a557)
(br 162
(br 92
(k 8 11 0x2644f8c516d2bc22c2fa4c84695eb38ae0852eea1a4a314669062ee15e2ec66906a0850c2347090ab397743c30265c5b5472bd4b1dc5b41f4cb8793b42faa087694143cad1712ee2ea2b42eabba4abea860a090924a568ed1ac7f16910922a2b43b0a8ace29650531286d383b43ba3e50d59035ada50d252342043c88511a56492884879084b4e5d492ada2121e4ed52cc525c109314928ad25c6685085692e335410468ad32c15a428af1dd0f05090222c214953ecb7)
(k 9 16 0xa58c51f617560cbb97b3b466a8215a7d8a318a23a8e0a10432b4a909f95a5a832ea58b39f6278628d6578214a112a5d8ee24a1422f24249288e14713f59cbb96f11d4166c2b45089532e1e4fb0a0a6250c33456af215a2543c9f68796e08d16e106589ea0da1744a823543344b505d11a214ac9250c197f69c061234be92565cbb95e5d54b31405d2265487f284688c53b49701c48d07d2dc17d21e368e20ba13c7d2d49702f6469ea578ed038a6a5a932052d1d0b8b2e928ba1e4b52a429a335790b552c4d4214b39770f25b9f64a82c4768b559c2da50c8d0fab482d46b2fa2343e8bb8a93b50f0b53ecd10830a7aee65c24a2d48488e20d6725c17b306a785788365c970eea582dc9515e7d98a2b85b9770bb9c2544b697b056a3ea385b4bdb6e2bd6766c59ca38b390e4185dd250a914224a4fcad1b716737c36e146b39be9f89f951212b788ecd82bd6728e11a2544f90e41ad212a0ee5485a82eab7892a7ebb89fa8e5693e0628eebb8474ad077315672bc314594ad0cb8891770f22a92a28456a3a02b57515e42b2e9296e7d81dd7702ca5790ab685a8bb15a2bce10bea865457559c17c358b38ae1525bc7755c29a4a8ed09514240819a4a90a4d531042a4a5242ca5a8ed2821dd3f2b4b743c0ad24ab695e5d4494baade0c50d65785686b0ee3ec875dc10e34462a120ad27c518a918abaaae06c59719747cbf95e1b8212ba87915e65d3521d4752c65))
(k 9 15 0x53c5dcfb31521084a821765d5213b443c2345e9b2226a8a6a18a2c65b89a89faf23147daee18a5e55707d8c56941656f53f6240bb6f5632125d466aa2b3a4a1092d426231521212b28a09215d40ee11cb51da2262a255c5ba12568c54d42d455c5b96742437c545091165085b88b31428cd1454564b09090a115e27e296578bb5dc7704d597176a894b55c2a2a08a89093ec58ca8a1e5ba4ab7804bace28575425410cd2a20b72fa5082dd5f1632be4bace849ea2c615f55ca39160cbb324b9570cc8fa8885049728e898c55d42bea796f28e322605570468ee07751c9f062ada18353d7d25d4b42455c614bcade07d0ba8f2a792e2963bb4ea8a6a046ada2b45e9062da4b812e5b54f5641a725cabada2f5350bca6a424971162dcbd19aa8abe17950c2f4468ad5450f0970595a725ca3b5a04ba6a848a89a2b6a9610915137c8d1091a25e8628bd19aba89aa220552544c429e84aa23460daa788b5648d0b38ae10914c184831670d399f57d4f1ac972f4995f51508b0768bb2643ecaf59c29e59c212bb8ba94159c6b1fc242be8455632a2d38b697d59d431570bea9e5456915102d5752a22a906a5b2e4b8425752a221e52c4ba86065d6d5a4be94159c17d454af16a3354323409765c9fa96628ee28654450ca8b2e4fcb7494b9))))
(br 87
(br 155
(br 163
(k 6 8 0x3f4167505515e4a08b529ea2a26171132a28d894f3f5211650b39325c419153567345b10b29d2284b8a9e8a8a88132bd9ba315450625912e2a8a2a02b5915bd514d509)
(br 183
(k 8 10 0xb297d5442657b2ceb899d30a708b28b509d11a2b4e13154512916530a5f4fb302a4a427e85c8bd18a2be1453757137c5a8544ad0fa0b526c2f4ad5e45445a8356ce93a7098a84a6ac49972a2504ac82f6a0b3e0a8b76b1b12b88b18bda96565291510c52ceac82b5452b2b885a54b2b294c2618a28a7e9ad0504a29fa4c8529090d1136ac97ada8214bd0b1a82514fd13532e545ad1f5cb4944d4928284e1614c49712fa595630872be224b2a26035b466f870af20993850960551084b720e924a2b4b2aa2b88688cd884b463b8b297137ce151515)
(k 9 17 0xbc8a105148a932bc9252121d22854f17c3264854f0bda8a2f69aa1218a2e435a3f5676e41725e8ad2ceb885dd4b28a0a5315690bdb1e64d51535251ac7d853cbd24a0991164945f3a4494a11250284610ca1b9366281baaca96514a79f60974d453d25179454a2824aa59495a4a28af94f17b2be53cfd11528a6e8bd59452ca286ead213abaab2ec8a29511513ec564771b424aac94906297924aa8af6386af86297b53d710b499f1dc3ed5f2a252c8715c0bb9a928ab2a922f2495515ec5e4928dd0991c24a56512522a3756952c5455f10d971651650a2a6a31470ab2bb95f056a1228428aa68849c257ca79f614d5a42d2a69652a2bd8a8ac6838468bd1ba1ba494fb1651fa2149a9253a43d47e9421ba2f456a122f8fe0265355050f14548429ebc8df16a8a86e859caf9325687d93615257c26cbd0e129a29abd9291dc9d04dac65ecaf9e20e12b44a57d1152f4132a285954f2cea89fa5c8a62c6175504514e129a9aaee5ed0f14548415f5e54f45409b1dcfd58d4128a534534a2af653d250bca8a564a083157b1773f52559dd907aa5214f3f5210df0b4a9a5454f4542825456329e5645ed4d1594a525284564a093515f1355ec2f457c8ab5aa784c935385511512f615a70a8a8483f4b0a8a0bd3842ca3e92516a7ead20bd29a595511c2b38455790fd15292ac633e0fd28aa0925212bb8928494b297a535511c2b38fe22aaf90e35b5611557c29eba82dd3532ea28a096514138445492a9eb4aee5fc0bd29ac298114d670928c55141dc62ad208aa9a4945ead2a796764c2f253ca09fa1d25046890937428a4843ba9e26a8498a1fa29e544bd2522a218aa299f535255ec22abc8be8bca6a594595211934554f0508d13f42f4dd50413a2347e9321a25842b23598a5e85ed414a52558cbb)))
(br 43
(k 9 15 0x10928ab0ade050cc51fab79f643c770b484948e8c517aa89f6b78455831155bd5f2c6e38af94b0494948c529ea58a59f643d8303a97d0e3a865ecc1a4aa588e8fd1ba0c51ba3a88e8fd2dc6ed257dc1fa3756971cfb5bc7709b3361632f65bda917b5f55f16f3ed1f5dc4a424ab8a8a3a864d4538450ca593f4a4c48a292126a474929027d89fa1e1be0fd11d26d6f13550c1c2b7a8a7d87d92543cb709d16a3d428a3b8274a29be02a8eea1a4a13abc996a585449f9451ba1d89f8ee7d90e0929353c4a584ca8a296948fa15128aa79722fa2beb685a54f043925132a2854a52a589487a9353c55f1f44744d4f129e2b223a375695147132c2522c8bd0a495157cd104ea969285a4af8f11d44d410474afa5ea9e4d92ecb87e97d0a89794746eac20fa23a494358dd58449422a9095157ca09720928fa1c429a821ac23ac19710a60d1535911bab4a8a4b837451a8a5842da535450be94d515155e4515410b90c18eea284eac292a1e1752de4e83147eb061120fd18a4286e9321fa44b06d9a8a2a2286b782f44e8fd494b91712ee5c4c8b9ec19b30fd17c3b8c18c1ade1f83147eb0650c64c18ae187e88973d836cc6b515b507ea4a1514745452529a4eb121712427e8a2a3a0bd2e52503ca8a5443b892921274c5204fb59c2d2505831832f60bda5262a123b83157b33e1512fa748c52f6c1a9e2125a40c54a4a6ad250477074cc1ad2cf837e3f52917ab4af68fb362d24a422a4745ead2d8808732c4da3ab4af22820bd5045359c094af6b489b7ac5ec5ec7d1792826586456926d9b47c17b36e64d7d1455a5eb05c9691adc353c9703158347c4746eb2e02d49b3d51f18abc85f49b11d2ca28ab6af617767cd986fd71366bd8fb8b91bac18ee0c19461ac9b1ba2fa120dd1ea4a47718347d4152d47)
(br 183
(k 9 12 0x77081252e38bd5a460c5b941035a123ba8e04caa2564f10fd2122a292ad25050713528a5f407ea52bc8eea385e96e0b54748a9411355844d4a0ab283b362ce1ba2b5410b5274c51fa494f11d4326a2949282708ee2ce1253c445492ad226a4954141c4d5913c4345652f57b425692ce5e92928aa0867cc7a8664dcb51dc31410a09c2b3828ab489a9e2cb90e28226aa4a0e0bd14526a78b7217933a7e8c54a54766c830d1a9226aa0811d26ad190614c9d1e2cb8425c70df65cb757c12523ab2a8656413a928fd5044746ea92326494be8ad09d18a64cbe9412041255b4e7b0635a8a32660c1fa474990c199b5148e9c24e8b8983151183514e12056704e929282b685655149452494a3a2524741d4fd5144948e8a894518a7e8fe5b9f61ad454474fb11526a31509282396928dd8e5bee16d6ecc1b8e358e589291d4a44c41dd1d28a4e8f168c4d48aaf23964a52521d9704690960c9485c4949cb16d16d7dd834244d5411dcbfa8e15a2f4142848d145416a2f50947418a265831a52125ea4a23a495434949b1d24d46297a26a4d5512c28494119d18a92b0616a4d48a9413849d0c1a4a2f4f10baa12142315251590d124ad4975454b941d4b)
(br 225
(k 9 13 0x18ab48535693c46f60cb085f5bf50c1255844d4929e2c197f52c57c25c5897b2d2a194d5f424a4e86e94124ad9ac224a2fa7d8a95047eae25c92e2f63145cc2621c1c217d374873edb3515ab0a69513025a5610972e4089374384776cc4949721ea2b06b382d2594fb52c0d60ad112a29613ec9d59c59ca085f0c515a2c25443f44e8b095a2054559cfb2dc296849252c22d242429a9290952d7b125282b3a0e3f81713c4b495f53c9292e32e212af96e1a28385451524a504424a094f11524a5cafa29a474a084e8bd495610871252b24b8928dd43d4559cbb08484d59153cf106b0534246f87e9151ba5345ea9eb4831e5ecc1a9e5b4b3aa22ce4a5455040c53c423ab4a52514514bea9ebd80d1535450a298a29a68a52b483454d1ea474f15fc14f314b09e22a258541050a1218a2d50702d444b8ea292917c3bad2c18de28664c32e7889d0b913a288a7a9a21219141ccb94f3c4bd0629095a4a0a52bd8bd85c94d0d9a9a5c5455a45154159c8307f1292a45fdbf12916a594c504c887252cb9be1592dabd8285070ee2dafbb060a61fcbdafe848bd81dd4560d4152d47)
(br 239
(k 8 12 0x1a357c7d80867daee2ee11d24a78ad25b54b08aab226a7892957d97050c708d67d90f1251635f41fa16a3846d0e12a4fb5149d59c57c504a7a9a1fa5c8a78a7abe0a89412e55f59d830bda962d252d5f068af6a49452825a94f5dc0a64e8a29412e5670bd97952caf8b18b1abebb853ca0afa5845054559c3b47c2becb94f11524a504a2ace5d92e070a82524a885ed7d534cd9061a35f4a894d3445a925282b18b085e972b392e060ca6ac6789ea4549a8585672c692a1e2c637ea6850492ada5d5830c51a329a49583584454b9017abe94d564f50bc8c560d2526a78a968384a45311517cb7)
(br 253
(br 29
(k 9 14 0xc5142d9beea58fb12565c52c6b0fb47c3568f8929410708dd6ac6b43c0a5515cf060db727e35b6613f302b081524c8d61fa15a4c8c8835a827093a29a60c708c5205456acfb59c1ab3ec878d616357d1f07892927eaf8a88cb2ea5144947a8bd4a478a96cb81c2d5997306306449f62ea5449f892a1e28a5d49f8514e10a6a8ac895f1455f5ab3ec9d59c8712529e22215f2a47e86f98ad587e8c52e5670a5af657c58c5a468d7d17b28250abebb832eb495f53c8494159d1f25c65c87828acb83f551282534a2b56b39f65b8a196708fac623e4bbae24a22a1323f8bd9633064eafa26a53465d253c460d6152c4543d4d10789eaa082345e8b21f4c18bd8d692a1e838848a88bd94f5f4f10345836ac29ea2868a52bdad20a2ad229e7894125c5a5ab75c614cb97d0848eee9850b6617965d8f0a2ada544628a08b6996fbb062da3144a4a69be1ea4d4a2af21b347d410b48b6b7e8f8315291323b9074257b52d47)
(k 9 17 0x26a165454929352b44d48a9255b42e2385692be7e829653caf9774253514b1674845aa4a1832be4683f8208c21acbd454544928fb06b57cfd0a7aea1675d416eafaa2d585d492a4218f37e65d472bea8af611510e1dd971770eea383454d30683a960ee47ca785049721eb38a586897b534c1a0eb193abe8a794b26a1be3ec14b594bd0b3a42544c516a8e8879514d43eca5a4a4087d857ca5aea15157c1834250752cc54742ce688bb4945dc839474d49d58408752ca7b2e10e47ca78b718114b65c604d58d60cbb56eb8fb47c5d8eebb83568f8e13363b8b494139e282ac875dab32e1ad2525c0d6c19413226cc5b82b4629023744eb2e6041468f9251127e8ee2ddab3ec32e1816ac6b1252ec7743d67053dab5a45edd70a68c1af6b4b3617b47c604770629be3459752d475141ab57c7d83eebda963baee28613a13a3d48712ea5b2e10f58d0705e57b0fd35618a3f42851d5ed9b5a43d4424c552d474a42a2af89a94553c60caf90e05057d2d4a7a3e21c52ccb8bb29a53c53cb1a3e3baee2f62d2a7825d7b75c23a5357b15158430665dab11d29abdad2cd8544f529a4749aa96a383f492ad25443f47a93521e4957b12518f25c50492a1eb18504a894d32e7a8bd98332e9a8bb9974954b41cf1))
(k 8 13 0xbeace0b959d5f6ac28ab3857d972dc5ed071fc4d48e8326a794329ab4857d97544a5afa2ee2ee4ba8a8f83f55f11538452cb38a88cb2f6af86ad752f65454d1652ce2a2af8a59512f4b95f42bed58a8a3e4fca594758421c10752c4baf65e8a3a9a10eaf9e20d665c47c9714b51c5dcb390e06b30a8f99710eb397f3ec8794b3843ec59ca58971ac0a118a204fb59d1f14b51d4d515b30a59692be8a8f524a2be3ecfd1412a251c53c28eb694f52c51cafaa24eafa14d2ea51d2114d24ab483eca78d6a4ab39475443143eedb99f41d4b584044a96a890e2c253d770584a6a4a3d49aa96838bc90911d29a4d54b29ea39e228e3662f253c92b2e1b77dcbf99751d4b1b31970629c252ace16d2cacb81fa35b66b390e2dcfb0cb8ee1ad0f51583)))))))
(br 111
(br 91
(k 9 15 0xa294d0a29f6628e087e912af86689d1fa102c188a8fd57c274a29371d41024c48e8f228a2be8a87da3a4e87e91518a0c53ed1d54426e57c7d93a2050938447447427484a8a40a5223a4942547e9492be748af9376dc9b9975c59b2be238a0949092ab2cb9453a45a427466a1e9887e8c192949451494a3a7d9361f628a4fc60d4168410f3353126e59c274429f6ba87eabe5c82144ea2a24a4c4ed125145204fd2841b5bc65c9b865d450a894d6cc205ab0ec604ba9454dd670fd1294943851d5bc3ec2844a88e945095534fb59cb18a0876945564a694912929a255754dc5f1fc11d55d9730623a4956f1452c208a9c24d56f11557c953a41f6668ed0c199a3b495043c9a8fa3b8fb2be1f64d4afb1213543d3127455caf92e5c810a275574dc5d55f27e60c12955c4a56f4dc77157070a3a102a2ade7d98a2b81fa50a8a584948b9084b36a08a6a6e32e16111d212a28b95a59b1b32de9b9361452ca628cd1fa53428aa696f1a54a51d3ed47)
(br 81
(k 9 15 0x5f4a58fea789489d05156966c4a44ea96b793f1691752a2a592ecb8b784c94d25c2fa4e8a884b98ab08878972e5ab15107e92e5c94d0975159319716123a7082f8fecdace087a8a4a53117d2966289a951222494fb05c8949351c24e85c8d19c2a88ee0a5a6a3753109d2d252cc51250544c53851d3ec575bc04258152d7b1dc26a239a32f64a413a3ba96b78d62de53425c5bc2a2d2a8a5f4fb16f5a494b265ec2f63154529a23a2759903b9da18aa2834eb09328ea12a5a3eab8544cd0bd98926a4d8c52742a28a9c21fa9483f49294d6acc98a28fd24ab794f04ea8a5344a41024eae2b794f26c274668a917c7f0b79653f43f4b9092aae1c2b79f60595752a2bd89286eaa24d55765c0e12e2d199314566c3f33e13a495895bcc515c564a683850909aa12d5af655c6ad9308a8fd5941133029a94524a4e82a945375710a293a3f4e1252b78d69b8cb8cb8be2dee98624bead2e3b864dc4384dc8eaa23f56732ed58b385054525c65c849411675a5c30cb85720c3745a89d0fd2e45f52c302544b8a2a28a4d5094dd7b03ec475bc65c644bc9c715147ccbb1ea5b961295a59302248718a5344704c97214d514285292a45f04dccb8ead382f99719726ebd9320c55149ba9a19726ebda524184dda702a29b98a5845086e21c990bca8a5849ba9a09d3147694d1fa0e3ad2238b68be8ea524db36a3852c6b04ba964fd970274c511529a474409c23b821cfb47c2748793f0fd25c6b59c2fa2842845f14f25c6b1c732e109314bcad216a2e45f66c2dacb8314584b6a3a8489d47c2522e4a105747c5f0544b6b8e2f91f1ad4b0fd26a18a16115c4393aa282dab78b4a527ea2202394f2cea298a848e79671450c55444a5692ce2389488108e21c9b474fb51d83)
(br 101
(k 8 11 0x2da3754f14f1fc52c9f89f8a893552c9d28a1512d2be8a8abe12928aba95113525257cb9564b693aa592ecb85485bca92745c81fcaf93a43813a929151da5c85485c91d29ab48bda828f92eb382525f4a916a69c7716916921e57d790a8abe4d4929725145a52925cc515c68c21d4b0605311dc0a118ab6ba6cb96766d6f02746091a2e54b0628b54a45cad28faae2a26acba8a2822cba98a94ad217211cb78570d5ace2fabd92eeb8a89150a691aa28c12ea1455348a8dd1452525e51d5a43b54166c1ba8885454d28a8f8b09294742e4a28a291d4a59752d47)
(br 79
(k 7 10 0xa7b06a595f1ac1692ca94a960a14a44dabe336274dd09d52c770238ca57c9b106b78252a58ee1fc9765c11d1fa4da5251452c4182056911c5c825265d9b43c10974d7d09d1821722752965d4b1dd6f55c5a4274871691f6a684da5230652cc98831410810a14a5690a28b55a51d60cfb11dc70514bc86ea582e49497952c4a56920c514fb65c0a0972d5993386418fb53d47)
(br 155
(k 8 14 0xee092b461b89d0be1ba3f4928c08b56747758c2745aabe2d25442e41255e4b909d631fc5a4d38a8969302af85347e89d12553c5f4afa13098a894d6cd7b0ba9252ca534375695ecaf8fe1da18a9a8cd1fa252928624afa6a18aa8929084a6a495591255046b58dab08a92568c275b31591652d2bd95f1fd970a91723367d837476952334609420ca24a66ca90812e47f0a914a2d44683156313522ac09596acbd99b1bc4d47e9151e4949620d65a8c10425692525883b462902164b91fc2d419a7d892af25c8be1385a8c507eaca1fa494a916a7d85148a9256a42c45aa82b488e0b572c282295450c54d4514a8a2a7082e51302e93a52ae2159495291dd6f1451fa294ba9292e20c998aa28b7a6a8485c4a698a2e25bd9d45547)
(k 9 14 0x1513564e8b929e172a595f05ca9e3f8a595f28a11557cb90ba89d52d2902deba8c152caf8a5a7e9482a2d3ade077222086c1ada5654b052cfb4748aabe4e90ecb8a58bd852d2569c7705aa8a4a41253ed45252d38608be888a9626a514989f64e90ecb8a284ea9666c396a595f65c2223eda316964c17d1f65a5d365d9b11c135274a8a1e2b2645a317123a5641fa294fb09d43d930c4997174d19972a462aca09d5d48e8432d54b72c2523288109497152c2ea948a543c7d93a2e59b1dd6f12e28a5342a45a83f4a9204314b6869d1d584b793acd8b917b0b6961172cd97b69c14517d4747e8eee9adea588a91d29a29a94ad28faae3660cd4a4a68a12de0a90e6a288108e85a98ab4a5237b360a2a9ab4902444a916a0baad2444a94a43f49a88516a264ba8d38fe5ca9612929ad98d59451696dc4756f0a51bd833ec05e51d60c3f42d4c2975475295a59b14d062a525c5ab32e6cc274548b560cfb11c0c1a22a588e94d2a25142d49518315769ca93ec9d02a51d0a93f5690a952c2d2515833ed2921c50460d6919b35664c5a43154b16ac78a58768f8545691a72a21fa4d4a2af2a5b2e32660d4f25d47))))))
(br 91
(br 125
(k 8 12 0x5d559051a8a275672be2a209d4d57d092ab29b870a8aab8205692a2514242545cf36e2b8a894d1514d55f60c5345a5291972a20a893a8e95965c3b26ed5abe0b0a9a4756903f4c52125d5372c2a884a89d17d2e24084243b2b54559c7f1512ea1d4274e1055102628ba856a8a4a45445e929484ed0b28c52ea54521282514fd3f4ba9ad3122b4544c4b062e44eaee564a28a8b063a818a40aa25dc84842481564bd14328a5652949457cb286289d2caa88a88545a530a4e82745732e595453842daaf965292564594aca8a28a57c5154320498a528eade13a09d5bc949fa0b8afe5b5291573069aa1215117f2eea2957534b784e8abac25e86dc5bdab5a45dc5a5b35152947547)
(br 160
(k 8 14 0x1462f6928fd0284bb21e1fa3fac620e5d5512b25dcb69432629a85e95f3f4565255bc9d09a95f5442f4af99a2be1632a24b96f2be5ea125c817aba8ba8b9424a69da0ad5d42f4baac69a817ab196f5e412eb18ad2b22e5674956105bcbd29aba82beb787f176ba8fd58c1ab5dd4d0bd29a92ad21365d48395f5442c657cf50af975544b7a6a84a6e0a92b43f5a1050b6e5dca3aea0f24fc11225c4744c3645689749471cbba1e3a83f41fab39a31d5755c45dc2b5b713f0cb142b3b422f259d755344c4569093854509b0b197b6bcb784e8cd1792daa2a1e1ea3f55f07eac69b83d55f2de1912da92a1e1fa1755ed251ea9baee4082e5690f524ab194525c1636dd452d29883f56951d29)
(k 9 14 0x14714747529292584334568cb8569c212e5bd29475450cb8ae1b34a45c94551c515af2de14d454514b7a3acd91612a5c456828eb097a16f544314b3a8a7085ecb7a8a55c12a62862b5e1ab26c9751d2947410a508ad05e92e5c818ab6870a3acd8ad08d23a3145692ea2a2a848db8a89455bc5bd3f027e94945204bb1632ee1bc7f6bc17ab08c49592f4b89022e5511675346dc5c56f07f16715d3f5159b05eac21774a543177252a68b18a687559c4da8a4ba4a1292c22b82ea4da3a5648aade1355bcb083569f8d5ad28ea52094b2e2b89a84a597474cb2de45af216d1026153f2f65d4ab82fe605296ac59472dab26c56ac2b785e4c88c530a94a7e2c218a594baadea8a3a03159d27428462ade59d514545f4ab85c8ad2f63156f4d50957c04e96d57caca6ab78c0ac24a42ea4e89f88133456a8a30626a2f56f2ae28a45457ca19834d59722c5d4b09211720a69361364b81dd6f2b5790ad50d4517915725d293b41295156f27e50c5bc5dca2a7e2dea1b422a24fd071350bb5149f8a8836660d974a5455e42da275452842c665d7117aa1aea13a4fca889494d51427e83866d6f17b28acb88e0ea1b3306a2a52534775e44fca89633a42f6cba862ba4a878b78ac96328a3f4948a2a2a22a1b351cb1a2645af21755441722b5515e462831456a9a385450565971635ed754a42a2564bd0b1aea94a42768948f502b59d0bd15abcaa20775bd592ae0ad544ab947315351570b897a57c2b44717d28e2b4ba94209b2f4624e1315514541762b5711c2a2a120b498aac97715917b5342f8fe0aca0e2b2ba94232e629761635444241422f976ac84d8a115a15a204790a118a5dae24a56f49537)))
(br 101
(k 9 14 0x2f476a523c44e82759b296b790e2d252c52ced0bd8fea094f51c2a2af8514d11daa58be97b0f12f54f0b528a2824e8a095f2e5670789522e418ab494522c0f25486297223a78aa22a25146c4bc94114c514bda9e4ea8e08128a3c4611723021723c8848cdafa65cbda52628469291724eaae09b09d2d2b0884a523c4bd09d0610612747d0a51c43146e8f222a50494909174a90c51453b43065b54b454b90ec4a4a78789152a22a22748a91a1e2b497a13a0c522d690a293522c8d21214d14aa79291294245d0b48e23c95216758c1e257d6313a468848b19094748aad25a84c8a29da29e3b4a095f4d48a9722b92e17a1095a42f46eade4fca91bd9b0ad17a1eaa087a8a8a3a4d50957c1724084e830a1227ea09521152ca849252f54b062abe5d826a4c8af89f9492d49b3c4092ade4dada27e3d55f1429485448d0830b52eaaf8a891544420c8d1b457c9a9611354443f88a91a5e84d4a596a2ec772748706f0a8a820f1172275514255f19709e32e3f86f52c5442e4f523a0a960d254fc9f024a5c909545692822d250418a2ed610c53c42129a972a8abe2c24947682be4eafa1255a4b90c79a7494f15441fc24aa895f2ed4158c5e47694151c65cc191f0495592bebd97f2c629827492b5a24a5e8929da2be125315a75b42a2ac9631212125e97111f0ed2ea988a1084a6a494c560cafafa5c8274bd0c52d45c8629834956152c9741c2f4a082b45eaf29286e9760f522a8388b07a89d41d4104d8a9176ab8a5a0e9293e1715142643a9ea4542ae0fa2b5453d41365c81dc9d15aa2a2a172514c18bb0a8972296a2b2e9aaf202be4eaea545072ee9a83f85cb067aa820ab93a17aa893628a5dc7d1af31e5dc1a21e4b959c59cbb85e92952d971fc65cb38a160c11ab39432ed2525d0f)
(k 9 13 0x1dcaf8b19410d9ac66ad5f29e1412e45049d59c2bebc94f65c970a0ade53432ebdaae24a2ae6e9671451e2274d11672ee2ce6e8ee17c8709aaf61da26a5c8dd0555442e46e8f22861a23748d2746b0a6ace0bda9aa8a6e3b92e878993149a85512a1da3750f084ade9b8154991422a20ba5ed094dc5450f0dc2a2b785088e9151fa4cabe1815bcb197f2f69b8be2a22e4a892a8e8fd22a4c9a213228452a8208e9356ad430dd545091810e95dc5083f5412a2b18a894d5ed370264528f21ba3b452aa2bd85d5772a24c5ab43c530fd041a862125d55f34416f17c9fabe2de418a18a90d12350f2743444a93524a7885d57711517d5049295958d3721c59c69d6309aaf25049287692526e24a3754158c2f658d371411da494b913524a78aa20b1abe5a5432823564dc4749291558d51424371670cf8688b5212c0abe0b95a4a8aced594d26e524a88ed6c4454b48b08f11354dd515e4565255ec534b49410ed28250d9f1723c55115f50ca6b5614167c5717d28229a5055f69c374a888d4dd6314c9717b27d07))))))))
(vacT 117))))
(vacT 61)))))
(vacT 100))
(vacT 151))))))),
(brp 145
(brp 123
(vacF 123)
(brp 103
(brp 163
(vacF 163)
(brp 171
(vacF 171)
(brp 131
(vacF 131)
(brp 115
(vacF 115)
(brp 179
(vacF 179)
(brp 99
(up
(br 151
(br 227
(br 177
(k 9 14 0x1aa2549a855829986538bb052a3a1daa6935060cd388ea78f129c5b85494d1391322a464aa259825452a6214a2dc4f0b596e178614629522ac474928eb19a5b88e0ce13c2d94e7792618b26aaf84c8ed30c334a894116a34a2d6c293516a709660b53042d45302e452a6233e8f8a6499de4385a8c90548b7494a114f31423aa894d13516aa08a114e9e9b22d4a8a9e1523645aa8223a4d5092ac7583745a93214d6445aca6b0a6a9860d5262a88b9166085614a12ece10504af0c195f53c29d4129437462a12558eb0b510b152528c11aa618bb3c414a928b512531414a909aa0214b6a9e494230d3b1a2594a0d53645a8628d5544e12ac644ce93111d1891729a8c4a4a50986778ee0614d28b738477ad60e11deb5abe9e85f4d518a1aa31a385352dab582f4628d53169aa122fa624b583895a1a531ab597d264539daa883149914e18b2fa6a8b68f12e662b7e1bf2b4598a73b54d1511314345f416ac49c23bd1d0ef1c21932fa635693154d1510b598164ca70bb18961457d816ac047604b59e20f2326624c6ad6389829aa9e1c22dc3bc434e1070a7a3b4b5694384be96d16e3bc688c597d0e11dec8ad66a8584ce8dcada5c43b4a762cbe8778a75ad3550483)
(k 9 12 0xaf1cf5840772bc6090967d590534f13144f4a4857a9a708ef5a45a45b58b6359f0ef4543b8a738477a7a9cab210918b384af4f4425354e4b4a9226a2cc771067085987715913d4c4ef21c1dcc313d0b312620ddf182c583169e93538419121cc5a6a98b5ea8ad60ef4746ac76a9a0c54243bc7098630620cd124ad5892982a68c5a7ab4893106688b998613d3856b077106608ca8dd22a3069e8b69dacc82b462a6a1424d46eab284a7230a2b2529c31868e8529154257d05990e3ad830c8a125656b0759262d624cb30d13023b4b5906061926778769d6424711da3c8d11de79906d5830c87156e1b16a8abe21a2a4284ef06294d21a6243bd6b67c21a47d890773123c424ceb31421a5358938424acc8c118a77b26b48be8be91524a3e86bd7107d5844d4d793118ae1b061252ac4c462b066bc635b75ac1562ec41a6a494704ef0ac94969490823a778d5285c123eb68c297d18923a6291f5a5935454f0539c22d61d6608609991dd5f0c59c23ac1522dd0d4243441c2869352da3c8af050a6a84ab2a087699a47470870a624248e9e25785093e2844a8c568ceb20c618085384831660d85b29c438988c5166262438374991aa6189e8ce8a9474f10b30b3262439da0a1674988c53ac775456f))
(br 219
(br 119
(k 9 16 0xd191d1a320c2f6a48ba868af6a88bd8a8b46ac8ac9a32a2438ab30c68cba8b4b56304eb0a8845459142305591514c48713502858b454928cd56498986b581c212526a609753ac831862ad8b055b4624a344304ba8d190e418c3156c5816abca2abdab2a58b4898aa25d414d70ccc97d5a4b58624c2965544ba98a11d4844746896b544664bead2bcb262ea2a2535a33025ac544d586097520c346a89752acc504d4a6883304bab3e6ad7957c20c356d293529a3c85945957952c15620d255a4c11ab06690618275ab2242494be8908b5754334831cb3ad650835a4b5aea044876338870604bd0c92b4cd1c241814ac88fe20cab0339461fcc30ed23a0ce0fe1d8831ef1597ec476ac17a8a852a3a0c9594ed644935458b53c16a3b84f4d12f20cd674bca822994f06291d2dc7682d53527a3b46892a2e45e8c516a3651d264668669aa0d8284eb10e26a3b45a9723345b13d0b59853029293d3340bd0fa60a6a3349e8ed4c412562c6718b16c27a5a8cd15c3342144c96a07d504ad14c15a3053524aa79d64182d4608ad21c1323c82d49915a438a605e8a516a5451d2646a9266184d57d29a28253c2d53d38407d534d124a5e434492aa21793162c8c58a8af2c8a9e8e8c32ad63)
(k 9 15 0x2c630c16c5ac7f07f3841c23f89330c31657cdd21daf0950e12845683348516e30456ad60f21632d6629353c45ac4f45351521a6889aa127095e0853849a82bc589a226a3c98a758af85249eabe7584d4768e1544544544ed1c2a0ac6d788a8484ad3b46e83568a9d64342b4ed1ba388408ad2fa172c58fa15abc81223895a2e5313b551121485b3594a8b162a2535631692ea54458ca89dab58849511a5312758dd0910d22e4ed6b42d27583ac472bcd131418a7585d47952cb5862caf0beb165acf118b21216562cb597276aa20c12e415a11dab1828481fc2395a84b56302609d6374544c09ab3c5634d4614c6909302062af2a88bc98158cb5a6a195544172c0ab25ad15169534e153c830670579a33064980d1142758cd5344755124d630ba95124c4b9932c61a324d5f53c530629d609aaf675abe21a0e15e5351da5343b4a68a6b186b4c52a20609d62fa78ac6302a8a6a16922a5445d90a604604993854f20d1f11d0584b295130c30ced4742f2618f30c53ad595ec292545090869864f42c28a859a7a579c2b58272534e1186578ed07094b67c11d5ed512962a2534a59da17b2d660551384c36bd5f0375595043b418a419d6a587885645d18126434986a8ade16e0c12b53514d3149e89a8bc8c19857c45ec5ec931062edab15129ac0c1e14229a548b90929792a4849563ac5d8830534beaa25057b30daf3c430c5d8ab11d16b2829e8b22820dd30d4d6ac282a693d644e158c04998d1f5513b426aba8315891ab385691c135e23a3b57923ea8b2618a15a30215a5f57514a60a6a0a5474928c52a20b95f4c49813569a9e21852d26050d0caaf26151d385630a8b463464186e86a8dd0ec294304a12ac5d8c53c4b58434ad18a17524c41a960fa5e5513b45a4475513855f53c77))
(br 211
(br 167
(k 9 15 0x57ca69422da649d614a2e4758ab15929a509de37414d57cb69da16d3b48a9de0c55643bc624c8942d586e96d16d3143b46a9dec181de528eb5341d6374c508eb7277ab2c9830da30a16ad5f5d521135062ac26081dad58eb4d462aea1751e24783156d22a064982b6a6a498ab60c1d64983025d4ed24c5d4ab1dc6641c4799825d48357d4b0beac214eb888a91d0758ef6e46e9cd5d45e44d4c2b12b085691d1de375716ac1de3745e4629463ac5db5670c3b46a8ef0ab386629795b418ad589a8c515a47ae2c188a9252ea5f420c6349289a8835e4634528d95c5ab62d5f0649423a234a5f5df396c58dd18a31a5f420d1d5e41153ac2fa628c93b4284ef704694be9410295cd3b549302bc91f5b59354426a4180865348f2ec29a6285c97d4d4836cc2ec0665d91eaf82844198a0c517a106afb5608311c3b9829a8c6866909171312a88fe929d616a2946185c8b50b524ceb04395f10cbb01fc629325c85e55f18a5a8242495911fc5445e509181305350bc9511e4c52b48302a25e4793142b90614ca73b41ba284ab0b519a13510cbb23c538868a09515b4c08a898114e9a94d20ce102ea7691d1e47f1420f2438ba931099314648a14846c8d519aa685e8b514e9a85a87d0a531462466942929261756ac608928ed2623358105349a992c585a97519a988c50ed175475791e4534b69791211e22d51d344830c506094a38535052981635250a50573445e4ba8430ee12c79474ab3bd63)
(br 177
(k 9 15 0x2a2535af09337e27a4945c8dd30c2e54d3057b13529aaf92623a2a2848c32ac5d8836bc770a6abe1f53519a4349eaf6077cb94d49a91d29ac5b7ebd90630c29a86a1615f19a4988e8a119a218832ec8f1351412a2848b919a18a418c314d2ea858668848474d42944298a42cab29c26a3146888e11d284568b515923a534c50a8a3a4949ab5e3b816a62a6a534928cd24c19c836fc1fcc312528224a54935151125534c514c8f3ac1091e48309e94d57c424425b5186498836bc2ea0e2bea7219a2d425ca90b91661752725c92a15a3c8874d541018a9c95a2941e4a93ac106568b34c466a9a13119c2b46090612c2e42a4790970ad12a3345ea82418b314c1c4c35448f0848cd0a619c931860cd1e48329ced0850870fe3025ccbc906d789e8bc83651d26ad7aa253443416652932355411dc1e410a41956538628cd17611d254c316d13929462c4ca825a86684306a90d19a2d59530ca10d51df12cd58588b514c53906479c213d474538928b51fc0851f4928a74745045a8a738477010a3e96a2f41b55d4b523cb9047aea669da14a16d23ccd1a292a820bd142504768a74d417a334eb4955119d0eb05a8f25c91e08f14a5d5414c53d0c50c5316528a119a29c0a7214cd1da98a9a4989091d19a27a1d633447a824c4b5023d413ac4e4e1262334b113d0689252ac768bd0cd2b5510559a23b4668c1534096c585a8ad19a3c8928ed15a68a82df82451d1c2334a720c02958128478a4a0fe2ad1d5443163c8528c596d2f23caea047aea5a8669e292a820ee2ac1aa3c8f116ace82b4ed03c8965c91e17519aa08a51da98a7a1951aa5d4a10ba8a5484c49e20d514a90823cad152294ed1e54d30cef)
(k 9 13 0x18660909564292b6877ab2ba83b4c31c20c35045057b5841a15d595282425594e4023cd53842da508eb4d4435614254107686a9e2374b68508509e247bee2f63841c21d81b19c4794e15a2840f25690615a5d8175182fb95a109474929424182b4791426191e75aa2b785b4b09d66cc5841b334a62ac21d6b69820c55643ac43c669da4956d5d411c34629c83186d981d6928b30f130c8f1fd5162c26ab6875ac21a23b43b49a8629067583b986608504f116d3b45b4c305a8ed0b523c9310675aea1a20e15348314e2cc23d8b30a3554d0a691523c539c20775b4ed30c30aa685b4ed0c523c9305b4ad2ea7693520ceb5457b0ed0833ac2dacf8eb23c53adea58a5819a49aea484419393bc242356668624cf91e84926076982a59390d295a76a3a3855103b5354e42b49a9255450920c0795ec8f2cd8b09c9513bc3bc84862c831768e9da1992cc544bb3848712527a43421aac91d2842b24c9ba06a8c294238ab24748f0870fe0f24e4c08ee12a1512724a94227a5a91e14d2de166a88ee1662a25091e6a9c21525b48495a3047723e25c53462d3d0e15448f3b45345352106a88f1425657503c8ab142b69829c82b2478ab5ec1156ac9310ec5aa2779862a24e462c4e57b24c52c3054d05d57b4e53d07697222a508ad5443b46693d0f22965a8a69424983f8508ce5d91e2a24e49e8455512722f69e91e0508b54549eaf6097455ab24cef0315514741722b5512969a81a2a8af69e94d17b09eaf6778ca9090ad545df01c4ad172a8b162980c52b551474a693d68c833ad5f)))
(br 175
(k 9 16 0xcc81da9c93d22a6194d23c1a25ac47aa2151344af20c2ea778c10f31de16a494cd03c91e09919a2155120ce162c07116a47a7a4d418b4f48a90d23c5449e90d1dce111527a17a3349293d23c4f4ab3bcc3068c771268f95eac8ba876982296d78ef0ef0831690b352d991e4106a596f2d260811e418b33b43bc5bce191e9284895a2e4609062ac6949334411e4986ea8b1623e5783b8a88a911e7685a44c8ee2a22d48f3842d2a480f22949362c2957b544ef30d1d0bd1ba0e120c4982b4770ad23c4b9860ad1c21a2799060569da384830f11c26191ec5aa20a1634568106d5b16a88b4a3a0c362d655250902396615a19a425af17247c8318532207962cc2991544a691e10d24a4749e91d29a6098962c1a58532229ad582a24d49c94a2d4668966184f4a691d19a2d976478a893905cb5e9e94d1dcf10a8b221a526a6558b2d62a24e4a6a3e26a5349cb5e4186bd3d2725347713d23a4344e4b529a14d27ad48a6a1a2d48313d23a534768cd16a5d82845aa7a47486986479c2b185348e9a324c1da535ab08eb56688848a59a2d18242a493d175545a36bc334a68ad3460ad62dad1768f9060b6534352b189a94d6accf8334e117b2de3562998a162284716fc3325d54b07995aa8b46418a6823abcb7e6bc3045948ab56c58bd8b50c552da36d454418aa89494743b45aa7a1a2a6b1214d2a4524a698acf9261791d4a884703c92a2d4e119a1c4c323c4d45451d31613d0d199531652aa25d57b034551475ab24c474568bd09a9826acba96a13d66462d51344833bceb)
(k 9 16 0x671069c8424baa923262cd51033aa25ecc35ac2ca5851d0479863ac6ad1d11517547561020cc13ad6562d4b15129a19a30c548c524c2ca5357b17314129abd8ce2123343c5a91c21091c25d46688ea0ad64190d23a4f44b16a5342845a9762a23345a98632a5ac9e94d20c316594b8aa219aa09d60bb534316614a915aa88c29791511c2b59062f262cb53b417b5acb8aa2216a094d3c48f0a8af62a221a3754129a788c690d27a2d64f48eaa22e2a69c23bac60609debc860985332bd85d54d1351954f4a6a72b988e877877a4a4548eb160ef2721de9eab218b3854d5cd6913527a08f42c11e9ca6a2d23169c9c204f4c323c4198222a49466aea77ab2b58929352e22160b5bbe418770b5b1647a6a18a4f4eb047a7a434e156426a2b4830e121a3c45ec85b16216c891e0c323c49870906d7a8219130a0cd3b51f0c5935139384bd9062cc0a0aea5a5ab31ac591eef8a6a6ac6cf817358cf11d69a83b8a706cb1ab19c218b474759310579636247598b3141616251d3846ac364acaf214ec5a6a23a30a989355ed4b04d4b2a123ac8307893d1d63755909a9655ccc2a123b856484876ac69a8428a3384a70cf876b163ad992ea19a10d42cf158c0568ed4d58b58cc2886ac28491ea080ad3347d079474708c982b47d19ad5ac62d61c26895e3ac830831ab30c65415abcb5666ceb1dc31664c831660f362c3700f24c8711021f4f11c2c587730c30c708b31e65794e35611d13d3446689623a30ce117b106768618419795ec859e2c588e84198b3267685d9e2b18c98132628a6418c33ac8f5456f)))))
(br 135
(k 8 12 0x13d2826a862a4a0a769caf96b1251823559730c06197a9a9820b5abe294dd07d30c8fad62d6afa6a9c85ad3929a2ba5347105ac519422ccc34d4d5564197186a8a6a27a9c94d4c42a2b594d0599860b34f4a094d334d51410a51aa618cd49563051b162c65e46eab219a18d545350a15754114b28216f504a496eb086a8b586a8b118a5babe28d4d028d1552ca494d4440a6ad657b3e041b162da375355641465658b5441463556d16d5454b2b6cb822a3742b65cd4d355595ac162355592dd5f4e4e10548c5444928d502ad8b146cb829da75bc1aa59abe17547c242a4890aa2cbad66184454103389515221c2a4a769cb5986065d49594a0a22354cd58c1469c8a894b2ba53511384ed)
(br 143
(br 156
(k 9 15 0x2ea1bf53453470ab26258b18926a09524c588bb53593076aea0c3564988312859aa3b50928d5b0a352c5d4a6876a6231210b3126a8dd5748aa1205895ea691531a7081bac4aba53415e644f14d437413257a9a708ae8e142c2eaae8bd29a0c34d48a94d304ef5641aa629351ba15b3222992a3bc35415e6a8c12543c4709624180a1305593bc8706a8ed22a608628ed22a84946e3ad610960c0c53b509262ba83846186a8dd1b2cf986ba8142619de60a6a03048730cef1c28aab20dd0dd62cbdab2a88768dd076aea4a8b12a226aacac616522adda96cb86e89a95d2ea14d4c4c106a9463b5090ba9da3748767c1baa680f2b68d35d4ed30c424ac82549315920c518988b69c21aa3b48aa12cf8960e1454788ed1ba438778e11ba0508b5564ef1593851502a56d5d4709da61ad60e15340a51aa33ada76a96d3858c708eb60c0d1212ac9c25b94b0ba96221c62ca68ed52c1152ba588c31c4438c0861ae6a6ab2d3815e58ce12ea4a87096218d05ab326353522a087374e1abac582cd830c3126c5b8e14d30c43b4e65d595ad5f)
(k 9 16 0xef1daa48a78989632b2a8832eba9862ea565513bc6c8ed4d43040d94d5630cd1591623345ba12aea92077b3eac90950415d524cd15d2f60b1bae70d8b1632f6cb94f0c59c2d3a6aacaa23162bc58cbc828d9730c254588a329457a9e19734eac8beb3eae9651862bd09076bae3343b466b2eb188496356c15e334f11daa7a9209519a28d4f15e0c58c356484b4eaea82049a9ed38334a7b162bc619461973bc8f52d753542f65a5492962ea19a56c0ed4255d10e30d6b5245ac75a820c347476823d8b3554b69c3ac1932c535047a6a8e9e229676852c848cd3b44d426ad3aba788a59c26aa9eb089883b4531a20c48b1304eb19a3848f186b183045794634cb1a962c618658c5d5d73bc70ad623a58c344e11f6159544159355831862c466ac60d52c6668364b4ac619135551385d75aca58654609d60eb1c2a59cf62c3ad83062d512d270ad647abe0b1956c18c695d2da604b4b260cd58d6b14603657519ab196964c51b6ea7815930d6b3bc53cbc9733ac2eab68e116d18275a960cd1866c830d6b15f4740508875d4a367c33461ad6989de0cd4c4ed0cd09314f2e64198275aba19a21c386b58acabe6186195918b52ce10930c310607930c624832b55f3ad5169d4d))
(br 167
(br 211
(br 121
(k 8 15 0x3b4790ae8688a10f21a57915221d1d544191312c9aa213564d5d4244b23c19a474670528ce0ed12a3151d1aaae8f22a25746f3bc146254ed0a315105a91ea594a574669aa06c97221c66aea1592da21c66b2619aa5aa2a09262de15d0ae92a2d4a111523a1dcb912c8711e52c296a08d524cd316d1594d4668988c509a91918acb8e59af18ab7aea26a10e1428c8c5474c152c31a60826abab160feadb3e2b25d428c5e57510e6053564c78d6f5740d519aacb165ac28266823cad1424383553519a2b25d51d28d9315910eb783f86298911d4c59708e9355f43b46288f32eba98162d4b54483)
(br 166
(k 8 14 0x518b6b2660cef0c93ac3bc6e8509e20a51c26c823ced23a3146e8c109a8ef294d95d495057c830c314a77982292324355893c4b1062ada2a42b4499de24a354ed02c4709065b4384ab1263385d91e16b2e25b48314c8533563030cd32b41712da52b6a3066a99558c1de8e8304768dd11e4a8d515f2d66acad9420eab1657dab2b63a9860f10673bca1146189182618930989de518ea1de1aa3751918a18a6256d64ca50c50a9232324ad3ad75484182ba8d30d92b46aaea34c588618eb10e608cd6b42c63842b55f30c30c668418a712e758f11c258b022be3846a8334ef1c25888e8e134c49833456aea3542b45392a618f21a658c70d750c31262ec4649a8ef1c24190e1a66941aa9087799a1debaac6dd80cd5d5191c2558ef126c18ce0d330c668484ad18618a464af962758334c51861aa5d8d33c419ab18d33848f0c526a186779930ad98305ea625e5c3326334ef18aba9ab28d5d)
(k 9 16 0xed22a041aea78a3a0ba90e1722ac519e28ea6a020cef156b1a6a454454c35ac334564c89635b4a4858cb11465640a36ed830709466ed595453509a9b20a134c5255d18a05311e8e84794a28d353c45e423c4a8a330c848a4941294669da14612128c4a98609358c242498ab146545bb1515b4a5149146669deba824ccd2b218612666aea1de424488cd1c23395625c478338cd1c22323848f2ed8317d0544bb6ac55b065ac156c196b0e14d5636ec1ab544baaf218a9096f28c163384669062ba22a544e119a47a96b09aa0ef0eb434628dd5d43340973b4a911d3bd755045d5490ba9813b54b0c51793125057508314a2ac5d4acaf21aa5d4a118a1c22f2294629de518ba8e123d1d03c9d686aa20a52ea77823d6d1d6a5a2a2a219a57ca88fe4644746a8255a532a2d4c0ac614b3063386a91ecc8a30c598152d5138416a6181e4ba8b5475313bd5d44412a508c50b18c93c4778568a9041942788ef21d1d0eb56408f302ae8848b914a312cf98158cf12c4316ba85087d11e66862cef0b919a7890e0f10ef0b93c4871b20ef62cd78f12557503eaa23167799ab1a820fa0be98120d8b0c4906509e2316758258d30c33ac8f52d25)))
(br 203
(k 9 15 0x2c45a8a10ce0f2284772da618ab1069a9de1755f42c661821c9f20cb6a6a788186a8946484ed0669da18a0a560d79242242f19460ef17d3b5491592fa17d1f4b695930c304c894a425356ec254565352ac7789f11924c3bc5311e18a16d3bc76af2484a32941da4b8ad1ba848cd64c2da335150cf9a63845f4a8b8a19a5e5915041c2a8909151644b183bca50bc946564c32da20cc14d56b35417d20d1519a21ab48668dd81f462906c6a6a435596dd510d30c54d45185654114e64460ad26045946299108f29423a9a8870868c54d4a3564504cd545932962b21a60871469a91d3054b2d211d52c0a72b476a6a0c55650d28d5162419a0cd6ec3bc8714edbaa218a354504629da33428443a3aa58464ad0ed0588b66291e14a284ef14e5187684984394b162254bca820c12545e8ad0fa98a3a6985643345caca0c52c4648d519aa4a2a4c42b4588ef18b12a5e51947427c5f498aca1d6314314b94642e4988ef15a29628ca70f11724259102a931474c11f53520d753cc594b59891c2304629410e10cd18a5d4609e68e84b8b10ba91e30a5d56b4c40ed2a5932d6a0ac60989da518ba9811752d25b4be8629068e9e6a5810679aea077982a583accd1babaa928a8b59bb1d628c1d6c996b0769d6dd87690d1ba5187690eba8c197136a464c099a1baac8594769bb28c20c5d4ed0a118a8e9e6a5aa2888788eb0b89890c117131278962baac628c5bcb58655a51925ac192b29952d6dd83e86c986324a3078b563046490eba8435bb1d6acaa208f5d408716269972334f31750fa192509de18b5d418b2a478aea4383bca528c23235e62c7d20cb699aa88ba8f10f119ac98588cd5ad635045643bc75aca0418ab62d652b23e8418be96d3c4759420b620c2ca564be9753bc5f4b69e2dd94623c28c53824ca10b920c334548f15d4670439262e4d302cae5ade366afb82624334c48418a329d8b544f352d25)
(br 219
(k 9 17 0x768624eb5343127048c9515d466a2204a9211dca515e284d5092a6a1c2a68ba9691351c2c089a2ca0d5434baa820af355350778855a490a9a3c90604392a5045895949410e8e9811c2a69a60ef1aa4958b151179169535910a6ad25e559135041976d9aea2ea4345a4b197553424cd10b4a22494ba8770a1182499d6175334acaa2888b4843495162b1a4a4845d4254be8e11deb4963534837cc5d4acb760ed20c1ba3bcad5343ec498a88e11de41a220ef20c69a4a43b265bc67041a32314474625355841415459317d312c58ca9892fab7a4a0c4ad2c998b53453429a9094b18ac48a5a6a0c48bef1860464aca1a26b4c0b12d58ddb1610d12e1f56564d513b42debc9930b7afa22aaca22534e11751ab065541125624b2b56f1ade169242b28c1356125222b297d5446245bcc0969495bf0c10b29612ea625512d2ddb96c58334529215d45e4ac8528cd595510dfa9ab4b2677946084921624565355bc3547798912529a9a8a6abeba8da821d41494156dd8a33555103bd4124218a0cd58cef1c2a69aa169334a883356f2a2ac8c48549b23b4af8ef5d5110618cd3bc76a4a2c8518282cf8cd146b796915919aa89213540d35a4a89de051ad2cf9e292b8a0ef24c928830baa9a12534d8b6ec3bca69bb0a89c229a7796f5649097528ca705d441a6a2d2484baa9a778a693505188730c6a9895d4ac9e205688321c51aea76982b5825458b3e0b11dab5876ab662c2d45b21c5bca729608e92a3bc324a764caf96b08e94d25464c3548ea9aac8cd5a41933168e88756466aa252c9301aa508c996b29d3515b32662d1917c15147443862d752de0faa899a508a6862d51474793bca305ac2c5815d51506695e3045d49a8f23454b12505646698a578d696b5d54d26218a86ad218b28c6686a97d1753b45650d1e468821c7d3020b94345eab22ca504cd5ad5120cf3)
(k 8 15 0x17d10634c2fa60c7915919a484a5314302a69f604d4708ef58d4d60c5f458cb0b061690c12c65a57d534b782c5912b292942060a6a1e2c48d958d4d60c1aa70ab248469a1a3061deac8242b4a323bd4d3ed9319c56c5845342ba8894d6adbb60c544508c50a0961312a88624a69c2b496f7ac584a68a69c22386294d3bd9328c03bcb120d355bc57cb78869150609de92b3e0e134c77b26b4831a6b4ca9aac184d477b0656490b2622a4d56f5443bc434a69563125d8928c30e11de6a99a0c2a9a6aa4224a33e60cef169384b158d6b09a90660c51802bd6b634c498a4354d2620c14355b67c29acf90d06098aac99164c4356f5a4262c18c486250d18ac9ab208e98a50486b265bccd544f3))))
(br 175
(k 9 14 0x15118b474b18d198b0b53ac930575391515355927a0a6baec58872c68e8a68872c6669060830a897558d11024ca958d254f4a48454544baa9a758888909a619f535750eb12162d51475d713929205a8479063ec55b2eb197b1d69e96ef1852460860d3d77d63060b3e0d524abc986314b1ab20ba8c11a6cf85089e8d23442f4c5a7261ab2eb818b30c62ab2698c5829487316acaa21261aa418354833345c8c358dc7017a5b55930c564e14e4455490830698832eacf82de5890630c69ac647823cc33ec1867d83059d0c31a620c8f1f6b192a9eb2eb58475590acaba4841f4478ae8c0a42619a606a986ac9862ac41887474186bd9c33ad7508e8bd88f564c3186474668b75658b061af675aa2304698cd5646a91e5acc0a42312b996d06aa422ea8e866a4ac8ac6a68ac82d5751155346a82546aa9ab1811e50a9a14223d1505e90e58d25564c302acb118635559384162484ba8bca6a2d48317530ceb4e458c30c8e8b599acf8a68304c35b42c6a6a3a908908cc86a9a63055d0d526a0cd6354d58d5952419a3542eab1a3a4189304c8b524c5598608eac61a22c65a9d667c8304e492ac613958c6256d304b50d515a33a534951e4c323c1aa0608cd23cb13ac58d1d20c2c62b48719f16d5d4cc8a685a9da5bd6323cc33ed3d69c10624d5904b19f3164785d53d29a544356a4890aa2c5906121524a684794d67c93474f3)
(k 9 14 0x4856501e660c6ca3a4c461b1651820c538c362c988eb5d43cc354648c54943165ccc518b1c230cd557424a8e8d52f5594d424ac589896d098a225845652562c18660b3e51812562c83334f352c0f25d4b1a3a10e186b193115d2a228447aea988a111eae95169c0c596a439065b830a2555d1e4ba8c5979544a3475110cd0a12f20872c25d4a317910e41b168e9e616d2d634c5b57567c19a618b68668e116ca30792ac2b2ae8e11751755451d20d8b06694b30c5585b88f0b711e668b59c241ac66a85e5510548f15d56316d16aac830c21c21c64aea122acb16a88d38d90bc99169c32ed38b721d751752c5634740a121cb191e0b6aa25094608f2d6c5862d6b11eb19066683224099a08758da716e75a4aa085451d1d62d60d321c558b71063652558c19a30d59043aa28e8132cc8d91a72faaca4a19a30d6b58c75b3a0a354412c7916a068b4e5ed5975cb185d4792c6668e1182418608b696a2223c96330c5b4d367c112444b096a1e429c888c115a419d647858c5d429c568b758ccd08f3ac8319b0d119f58cbaad63e62c6ac84955908f67cb1abad39867d820c564565632d4b11860b2982364baac61da5d42d4bd575114c53d)))))))
(vacT 99)))))))
(vacT 103)))
(vacT 145)),
(brp 145
(vacF 145)
(brp 133
(vacF 133)
(brp 121
(vacF 121)
(brp 115
(vacF 115)
(brp 157
(vacF 157)
(brp 151
(brp 100
(brp 97
(vacF 97)
(brp 85
(vacF 85)
(brp 73
(vacF 73)
(brp 61
(brp 119
(vacF 119)
(brp 113
(up
(br 91
(br 125
(k 8 11 0x86aea9895224a1672d242a3aa882a48ea6a16b474855142c25a88513a2a25a413ab5a8a7084e9720b495270931086aea13ab5967514876cc5142aeba85e90d1573dc37086a8a7095230428a2741ee275a51f51d2d409d514b4a3a1250874754511d484b905485a84e90e6948da3aa29c251aee2a20baace2a212a5d4cf0a89595d4bd5bced4845a4ab83ca8a5442d44a95713a2de5dc4eb1216d55ca1951161514ad5d52505ddb72dea394d0baa869082b4b397725421cad1e44e8aa1291e44ea8ea2851cb0935274284c10ad1e551474eb)
(k 9 15 0x949515ac11d5ad61384b3b661432de60d253ac89886807d2557558cbba4a056ac6928df4742265dd0d09f97a9281615456b2f45ac50a5216a70a3a37b5e0e1434514a8a2a17292886892a8a468ad2ae236a6a2ad0817aa894d45444d0d0b949575292067a8a2f4a694714928a2f4a8adebc8a8a4a0c72c2a88b515129270ad68eb360df1c214729a4fca90953045aa26868235131c2226a685a8850c72b54545459c4fc514e113f4a56b06f90a45433c5e8b79612c67096abca3a18221c28cb94948305a55127e8e863a6a2ca4548685b4b48bc96b5651d4fc09513abca3aa4858d1d2269a96a14d2f259d592149a8a69d613a5ca2a29a86816ab48b39d658c154872540fa5e48690e4ea3a6f827e5d4954742864aa2a6884549d1512d2b189f8d913f5d458d513d40b51b29faea1774fd690428c113abf8638d92cc274b1af2a8a3a92abe1da26a2c6929d64c42b22c67aa4a1ea4d5132d416d2b458cac96a75834abb9c22c28985b55f2d50d5a43844d5130929d62265e94d2be4e8f55444a4708b19671252c2c18b396368415a92aea2523846f6bc59cb087507933ca684356713558415a3c99e0a9434569c2db86796728e2b8b88b787aae2438494ad1da6794d5d59b06394627c4a8ad02b51b384435132a444c7096a41a8a0568b197a89a6a0ea0fa5ea4a3d4d95042824949d0bd1daac8569151daa2813a2a5453b49a8b505e4bd544a294d454e102a2565752f4949da169684b182544e8ad1f57549429a55d2514d37d153ac2d4514ed0a69a28a8544b19da15f5351537c28a768688df4555744c2ae2ae9295228a5a8c10a9146304a117528257d673d537))
(br 99
(br 112
(k 8 12 0x598599ba1522cd4d14f29488829eaba9a2de59c53d710534a313a52af2a2852866cc1af2c08b896553d5145453c534d914f14f1326c8b56040996054d14d2de55c9d45417a9a8c099a2745e8a52f2a7a2a29a0428faa793e2cc2744a9328eaa2af822a439772742f2bb96f098af2b384cad62ee1da344872754505c8a951428a4c94d29d6305383b5672be2ceb590ed98374a6932294afac6a8a1e2c62365b551053c9d0bc983265636bc2759b16f051aee21db72c607913a8693287817267451aee9b86cd772d664d4f46d45504514544a4ad6504a7aca1673442a51b514dd0b199a29a282c283eaca548518a91a229ca7a8a868b50a70a78b529a8d8a7aa2e4877454514af95129a2a25156b0a2ac218512a518b56bd4f47569)
(br 84
(k 8 14 0x16729e868a8a6a4540b19772ae9a969434836bc14526a3ead615a275410dd37d0f0a32fe1dc1ddaf021d1b24aa8a6e13a534a18ce9435b4a8a1e08713eaf93753c0775aca0a1e9894a09290ea285a48326e5f54f16524a5344185ead6b19812ea5347bb360b6398a092521cb1821d6313a8794f50c5a4a088a85dd255a459cb78b4aeea0b3608758d0f5b429ea682c6b4a82868a7a2a0ba93ebf8505752a253c56b0a92abe668a0829a9b85a5572c65fc9b8face82a2b1b5e534cd97f1632ae534a2a6ebc8594a88faa1a4a28a3c453450d255a428aa8a6e9084dc53c832ec514534a1aea26e57d51345153ac26ea895f03eafa534534a8abe29a14a3ea6e928af93745458ca4859c872be58d5143cf5)
(br 154
(k 8 13 0x4ea622ee177564a494d4c57515f1e253c9baae10d57c8785e51d21e4dcb508eabe29450d0f26e2e48e8eb57c2e50f03f9723ad372d5750a790f35e528f53644745a8b90a091210e3894a1612b253ca08831549510f26e539e2b1823ab5a862be4dd5714329a5ac534df0758a5172af93715f26e294df53d7545419b2645694d2942c653cf14749b8275374542eeb29611775ac264a68472742ee564b597229a52aea0f2132274a70a513a2e48758d0f5146145ad451ea4c426eb79832d61ea1668eabe438b59570ab96b2be3b93721db30b58a53d44e93110f2be26e3f9722f28eac60a313e2b4beb5e1721f4528bd4dc27d5f05287d5e49893a1915d4be9811155e435ebea6241a9e29e57c22a274ad172d68494ad1723c815aafaf2c083269b93226e4e97614f1aca53ad51)
(k 9 15 0x8788a9250a7a2a0fa92a8a5286f8ed14f49429d9b10e2c653c2b45d8bc94f2945190e9b82cea79464199a09913729e5287893e9282944f94f5a44c8c094f4dd153ac2825ad9d262282b39ea10d27c34637c8729e1762d65bcb3254cd02654d04cab2356a7aa28a9d60b19514945d4b1a82ce9673d55f021cb366c0b32eeba9694948a82646faea46c3344c89d58d4d11d1eaa482d466ac619a2e5695046cc27d0d2ce1ab5d51b0b558c29414ad088691d6acb593eb4a9eaf8b596f17f53c5bceb0b4ac6132bf853452ad2b38264a55adaf1572ce5ac4c8a510e3ad9b0689255fc5645ad1d1eab388e91530a22a7485a51d1ea6148aacea7abe1251672dea28f534643859c43a8a3d5b31451eab18455931d2a78454bb14a274eb4dd511fc5fcb396f2d2504322a89812d2a789294129e7585dca89755045fcbe977494a78544a29ab2c6be8b1a8208697a4a4a55a46f6bc2d25b46f2ce0b4a5237ad62d63c4a08a69415d49294d1ee668b95a57710ecd8095335751829285d45299a868564a694f4745347a8cd13a35e625752d292ac61790b919f5354f1a229e5dd255d4b7a2aaf8b68f528a1795fcb396f2d6ba8bf96f2d6a8871c7717928a2ea6dca2ad6b390e0de1dc24a5c93119a538494bc96b3348758d0f098852a9ea89691d62d22e45042525344294ab48ded782e4b5892ad23dc5fc454b4ad6a88e621d9b053cbc93229e5e54d0acafe53d255d40428c2494a516a668d913ab1833475aea5dc24a58ccd1d64a8ba8431256bca55a55f1fc1695fceb03fa9e16329e528929d637b5e09f5dc10d5a48a9252ea3b577334454f510ecd82f44caea1252d652aa216b1dc454668c12d6b390e14519a538295451823348758d0f0668a5182b48684cfa2a33421c495153d475aea0cd182528f558d5f1c543))))
(br 123
(k 9 16 0x5342fa58d313d410e60d3129a0871325284c4a694e2cc29c5991a27ccd5142e2a796b3d5510b313e5046e8f50dd1660b31426e97627d453840ab9f6ba95207da6aab9633c4286608a95a41464684e8fb1e29a94351455c5f581054a9ab485a8ab9592c6788548b8a8653d694c41f63f82eeb8ad21467da862b2644bbab2594b884c9ab60c51a8253417755ca716628cfb4d545294282169504a794e27ca928a10e1453eca717627d433350d07da8a1433ed0d4842de53cdf19b33453cf503b9c214a29e668e120c4c45ac2a2534a737ccd1791515ace166d6905e5572c6708f51792c62e22b4a6a6a14d5e4e15142d27089a90e2a24d454470af2538a89350e15e4a353d37454336b785196353cb58a2860aa24c85153514f14666d5160c14aa2851898a9ea89e229e1fccd9790a71635e42f56b29ea885dd6f2c60b51bc9f9495ac6bd4f3856905a4b53849a856aa214f54410ea2a6a16b2eea29691692d4e128c1b360d51043a8a9a805ab4a51a8a709350c15456b0a29c25456f2cc0b513a70a8a1ba305510584c2a8a709515bca73ed1d)
(br 111
(br 83
(k 8 13 0x1ba4e845419a4548b5a487226cd8668dd2c2878ab8ab94521c9f9f61690cd43c7d90e58c14d43c7d90e6e9611fc02ab2e28d4537421a28c9293f51451492a9e28237424a43b3612528a4393f3ecb186ea1eb699a27e5b42c2b48b0a1e868a293f2c630214d1554543c9b9da8995223a1f62d6d190f21c5a48e8b490f5ac3b4d1aae1da4756744c43c6688323ab18a6a6e5a45357d51427e535453b426e66a2a179335250cd0fa254254fb474590a29da1f6928b4a3ab08514a914a14d106d9851cab9f64394f2c66685ac7d90e1cca7963474dd544336988a2a3a28a5bcb1a8214751419b34666c8765d752a2988b697267d573ec10e9883b55144c5d45c8b6a62b182628999f5142755119f15129289adecb822acd9b32c65c82745b4ba90ecd85458930229abab6658d3155d0f0a794a30658cb78a68fa285134dd35)
(k 9 14 0x508ed1521525886696308ab2e7584548e9d6b38ee2be2349a8468769325c86696210f3b41251f45b1f6669524382a25291a28a548549d605ca2a4350f10d57d5728e2be4d40554d55f2942d24548d2e428a9a84d452982af962439961512a47d99f169282b785485451d21a7da9e0a95a48aabe19a27409929ad999343ceb04fca8abe2a2879528984e8a29693746689d2a4830a91723343749291521acbabe4381f49a96a29a49486887889abe3b886a2229a4345a93f0cd495692a44755c28a14f10eb49063eca9052a1a28a8ea6aa3819a3f97205513a295352a2a285a83f93a3b40fa5499a28a5a4a553c1753b46e9452a464c66cc1ade57d3544d3727c16a5144fd5715c2748705c8dd55c438fe0a78262cdaea604eb55cb5013aba972ab95929a8a84349919e5344388b02e57155ca38b898314a9b93aa2a6a08709d4dc7f54416b5443c9ba24a0d15443c9ba14259c604a2a1e769d61ba4948694a2525344593f11124a5355133428ab596910d1752626e8cd8eeb38b585156b43d570dd4dd132a4a3))
(br 135
(br 83
(k 9 14 0x282384b69972a27d8a8935495572fe2cec1829a515c35fcb7a8616d2a20cd504a8ab24c56f0993621525854159c624988b09511c24d43849a8f56242c24d56d10d2ce4d4b0a8a5689aa62cdaae4389a9451ba1452925dad64fc9b82e5511793843b4544a4ad66e93555c131544a28a2941684624bc9415d5670dd16228ac9ad61ba5445acb6a6a3843847ab121355b459cbca8a568335b91bd2a25d56b4c55721c11529abfa863422865457507aaa2515cf59c2b2bf9972d25ac265674fc2ce5f44445c9355d4b4b360b12e44c5112d2cbaae39b660b6a9a0e5b2e2ea33579564b6a865857f05e545286b0865d450bc9c229498a6a5b5595bc24ab484589d2eaa28ba9311ea1ba64c98a8a5a5495ad9f16d1ea34eb292530a5149b8a094d1b950d7505285c93a36415ab68593347f1b90cd50c1ea78aa20874c4528b54d4711351ba1627a8a199a548535a70a914d3649919a22a1523354529ad08b5385c9066af250433473d7959c5e49a96b55c770b69432d44e8868ba94550ccd04e8cd5149a8b53856158c13a379610625152f4a68ed1456e4b084c4f11b2274b091aa886c94919a2d4534534ac951454590a6a2a2d44e853515264a48de19a1b2868b5584e10a6941434534a8a2a19a3b4a6a8a149594a287ab12588594a29673b4504a2a1ab095204c59766d7919f1792ea326a0b4eb18a482b5490cf5d5451bd5456b4d513)
(k 9 16 0x2a8e622c2a23c9ea28298822d313042a45d4b19671fc5055f286668bc87694529a5459b1516ad790a2ac2a085456d2b20dd2c256a8a7dace0544ad3124d4ed14d2ea17d2e2a2aa24d4fb1612da4d52566d571755dc326ab99f05156726a64db70595456bdcb5dd6b1ab0dd2b26042f256a8a7d96b50ca30b69352f22f2c49310bcb5ec7b6657c6bd6b0a894d6246ac544a69456ccafaf25046cc6ad452a2454c4886a62d9af22a25d54122c544a29890994c56b59c544b29351c21fcab9832ce9b8928990a913257cc11cb2ea2923ee6bd456cd6b5dcbb0564a49c215228a70ade09929a9aaea0768cd0e43acfb2d654827466a1a4546cccba8a282264bc8fb534e14fc57c9a833569504a281fcb5ade4e85055f16b4d57521d7706bc2146bd3522db317c169222d9af21523d465ccd9933ad250708cd0cd5a438466a22d98b48a344d6b11c13a545b3013a4cb2e5ddb30e1252cd9da15f32ecd9b34942be14526a4e951385b30a8b2e89ad63baae066a8a708d5a6a1c25e4b08a92746acc19935d45145148a9c2145584aca6a28a56489aa2b782a2bab366cc22a545b35e454454545495574dc9f016a9a819a1b9529f93e3041355bd4128a14157c0ad28a429d69aaea58c6090ebb8ba95119a1521ea454514549da759161411ea3ac8b1dc2ea58ccd0a894129a3d589086af25ad3122c50c514a19515aca321d6704c41f498b2e0fb65cb393166ceb0b558c8b05a93f5dc2d4334a93ac3b42844c4a9162d996322c2a4b31dc15171d9b3265ac1163ec5adaf17c66cb196b59c7f05452566cb5abe1661822a589045ad6988ad6cc8755ccf))
(br 83
(k 9 16 0x2622a49a865cf511305ac7d3755754458ca28b19135bc21a528f555d355f428a28ab1adea0864c6794d44ca7814728abb94f65ca699a5485bca7aa22d4b19c2b485041bace5bc10d3c4182b5ad25056f0514dd10d5a56b55c87070b3e10d262b4aaea78b782a2bf8fea791305055160c5187319f226b7a8e07f1c2a08282c1a7e898b4a9eb38dee185ad750b5a8acf8ac9515bc22a7a8524a8ae266aae2925341ea98aae51421aaba6a50c5acb791d24a076a62b7a26a89e216b2ce3f8434b6a8ab7a8212522a24a72d7550ca385d45caee175236bbad61ba454334a2aea475671fc0c15b4514e15dca888e94514565d135bc4c41bab5a2a5345452555d6966c1ea898769150a294759444c92aae1155e54f3347ab2e0b909930614a56a8a1da89ade58ca7a2a514a69251255846e99b11524a24ad388a9252f44948a93228a4946ea9ad9aae28a3d4b384c8f558c2854f1fd5101464184e932a882346e932a2a2a70853d512ae0b95d453d5149429abc820c5689d2eabca9e8a829ea28a2ac6cf81512f4a328a2d5795bd134d53716f2d2252a289a87f2e45fc5c4a68fe6684c89aa2270864d510cd11d28a6eace33654466c470cd65c4945d446d4565c495511fd5721c0c9ad6cb93709d14d5443348759c7f02e4668e15fc625671cd3f6cc02e243aae54b2e50c70a8a4d416a33559161515251592d25ac514b4a8e8eb3e34a149282c185a5cb50d6f1431523853f2ae0bd2e2a18b911d27e709461691cb5d5430792d6ab90e14326aac9490a190e4a470a8a0a2ac2594b4b962a42c2a29c2b78668e107093566dcf55c334928a91c29f8e6145664252e99d75d43325d593376b785a4cd14d4953f1750a2a1a48455d25334a908ea8a9a84fc79384375dcfb)
(k 9 14 0x3ec37050c552d45342d55f1da548860a90b50dd5f1f69f89f96630458c1d64fd5f0589d67d9161b70fecd9460b608e9f65049f9d6458eeb38548fb0cbabe3eccd1250eb086b362f8cf8eb65d5f0929d67d91620c5dc544709065185482d4669064f8c10708cd57c334494eb3ec8b1dd571b314232e51854b361522e450823a3e96a214758a927cfb0a9169282458608cd09a9162a4eb3ec418ee26a1355d48d93f2d46681b91328a2de758fb2a43ac5045b4a196a6693528c19a2f96623a8e051caba6a3c8155670994c456aa2518b49821821454d45ac32eb58b5ace495b70d124aabaa2518b09572c628a49455d5126abe8344514a7a4a5485948ea9e495515a459cbb8a797765c3fa822db5e2ce5ac8da8a51cabb2e22a434d1182495691755056d0bb91b2dea2845ad27096928214641b6e0dd44c92ade60c22628ab5b6e0eb11d6f1eaa385e4a0ad2b38928a112520d575442b4a885a4609255dd9f50d9b0a895233426a535152c6cf8458c108e982115384a915929e544a08929412b4cd65c22a7089294f33460aeeb484588a9a2504eb086b4622a43432e8a8f5265b31351eab58869a21513352555d5f0a8a8e57c0ea2aea2a1a4d45a49a8ab967514e12a41e43f9511570a91425e8b122ceb0e111b2341b5510791672be24aabaa23f8a3851c9528a214a116228a494a922ccd3ec87))))))))
(vacT 113)))
(vacT 61)))))
(vacT 100))
(vacT 151)))))))⟩

theorem cube0 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, true), (110, false)] (rootT 1) := cubeAll.1
theorem cube1 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, true), (110, false), (135, false)] (rootT 1) := cubeAll.2.1
theorem cube2 : ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, true), (105, true)] (rootT 1) := cubeAll.2.2.1
theorem cube3 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, true), (119, false), (113, false), (117, true)] (rootT 1) := cubeAll.2.2.2.1
theorem cube4 : ClosedP 1 [(145, true), (123, false), (103, true), (163, false), (171, false), (131, false), (115, false), (179, false), (99, true)] (rootT 1) := cubeAll.2.2.2.2.1
theorem cube5 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, true), (119, false), (113, true)] (rootT 1) := cubeAll.2.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact useT (by decide) cube0 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube1 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube2 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube3 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube4 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube5 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
