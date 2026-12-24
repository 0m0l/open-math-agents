import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Branching certificate for `Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4`. The lane checker on `Nat` bitmasks and its soundness proof are
adapted from the merged `Green14.W_3_15` certificates by Michael Siebert. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4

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
    ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, true), (99, false), (91, false), (97, false), (105, false), (101, false)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, false), (103, true), (163, false), (171, false), (131, false), (115, false), (179, true)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, true), (99, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, true), (119, false), (113, false), (117, false), (111, false)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, true), (105, false), (101, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, true), (119, true)] (rootT 1) :=
  ⟨(brp 145
(brp 123
(vacF 123)
(brp 103
(vacF 103)
(brp 115
(vacF 115)
(brp 119
(brp 99
(vacF 99)
(brp 91
(vacF 91)
(brp 97
(vacF 97)
(brp 105
(vacF 105)
(brp 101
(vacF 101)
(up
(br 95
(br 131
(br 102
(k 9 14 0x1ac5644c4b92520c6b7aba26e4a45bc94942928b504dd2527a2d2948d612929d3120c14d3445bc94a4a319460a5aee4e89f14b2a253415c4fa6e4d85453715929a949422de4c423ac58b92525bc989365399225232423a4e92929456ca48b195f574b78b096f2be5c54b23414a274538d61514c56f050ab62745386bcd3a5e3f83a53d2a2b79162922e42e472aeec195f2c652cb791a0fe9785c89d4749b21c4a45bc94a622a22965456f3a4ae94b2c64488115d29a5458b14915d4a4a69423a4296544b913a4a53126c5716d2ee2924f4a693757457cad8bf95f52c9b8ce2ee8793e768a494d13b06b4f4b504e9922de1422744f8a35dd290b78fe28d510614b94c54b3b452ca88bba6e13b574a6a522b2159574a8a6e13b575292842ba52c8d13e62a4a798a594d1161632d44f4ed3a44942d4574a89692c614b564a8ade9293613e5bc8b2842bc57c67c9f5741369e827450aba949da1692c6a485a53b2da58d3d08b484b50b7ab215913729ab493622d9100dc9b116acb0a13b2daae89d94b2c6535691991772fe60d5d1775a4b1857d4b1694dd6f56413a2bc8114a27d51675251acd5)
(br 142
(k 8 13 0x5bc16a9d8b1a9a2ca2545196f5458b02745c96f192a894a15d4eca496abc89d890951534b798a0d5abe56d512820ab5dc4996f0b4891126c7aa215d2d2126c7a9a132b1aee5bcbc969504fd1bf14d63cbb96f484af17f19209915ebb8bc9855249118a5acb797909e8d6c884594248aa2195132a896f3f409315d56d7f5342febca924f52127433e25c2f2cf84995ebbaba18f584316b497516924c578d62857758c2855d0b190622d6f5040915ac3cad24853d049aee57c0af5acbc8d60936acb1942b483c8bb9a22c626c57942aea925a9aa09b27428213b5749d62c2756f2f42f24fb56af9752d658c57cd3ab65bc1ab57c1161bcc558c730af9162d416abca76265990ae96b4ecac8c7a82116a6b164981657920c5bc5a4ae9632debc85bd692a258c504b7b162be342b196f5e46b1512c6386ad96f2849b354d9)
(k 9 19 0x14b2855d35417a5b42855d354142728a93b5410d14e411624cd54f41421166c9aa15d16d2ba2f54127a6a9ca17a16f2f44e44e94d314729a20c69754dd5b15d2961062ba1f9215bdbf14114913216f30648a82ae80f2ae9329a82ac499ca3064dcb7aba92aee6a95eac8578c909c95e0c1294ed16a1622945445c9da728574bd9694a42bcab0b4959272574af12262a4a6881264e8c58bca6e4d89e9725e9b20ed159494bc8c497d1422eebc96d504e516509b4949e9b20b6a92504b50458d692814124a49af2284a694124a5dcac9622f4508d67284949e9265a95e2d64f4b902d4e94f42c6a08ce8c55652524569056cbd92ed38bc89a93d25d5f15e0e5057ac6a6a8214a244274489d29e8172878915acada6ac7aa208b17926c5cab662cbd86accf8971ac0e56b49112e3320c28f27292258cb584b972cf926af8af02d49143c252688bc9ab1269295e05a5252aca483458b252d597b2bcb182e462c24a559490bcaf6fdcf60c3523c9291a9129654af0571061a32d6278af24c6ec5782aca09ca1b8adad6359222e59f5dd5d3553b09119216f0a72e4bd36531)))
(br 155
(br 98
(k 8 16 0x1aab497702ba6a8bd49468aee51824d770ab1a206b5dc29ab4b1e1dcd528c29a4e84186e3596f18d1fa5bc9d12224a578a684992e9784e9e61511bc2a27e94d264929466a8152245692a29285192f454909a252a9e0a895d2f624ab49aa5785a525244152b489d12279a7612f252768142ae9da11a24c9d95109f14a2342de52ad2a78126b490212f5a4a5565253cccd02d26ac6b0e6a797b2c63f81b97b1250a896929ac5a9e5747f27e5180fe5f55907f53c2f2584a7a4ab794612e24a1955a4aca9e3fa5e3180a913a2ba4a4188b0928991fd2f324eb)
(br 116
(k 8 12 0xb90a304957728c7f09293d25c518929771fc632de135504b92f41fa3054f0594baa9e7e9720a0aca4d42944e9514952f3acc905d4b524c274ab16f2ea14d5a490951594a309093a2d413a7984188b19c914ec1e65a8a30992f426a4594116a4ec4542446c8b54d54f2b47684e59f19558c9da7a5c9aa08b4541ca5d54d1692ea9e84197a5489f14613f5356959445a820bd15928c79a7a5a820c51ad210624c51828d692cabb9aa10624c58ca890a2c64fcba8a35dcbd0b48bdaa297992033ab25287929a60416921c398a353d3f0c0a9ea89e6928595212f62ca2c29faee30654449a9e1bf0d3916438ce18d504a89614bd633b4cd)
(br 80
(k 8 13 0x505750acac69294d09297524c1fa5e84f8928fd26ced19c12628cbd07ea821751fd2532411624d633b52f0a096a185042a52caaba0aeaee545415d4ed1415345bcc09832e62ba5a4a88da177574a89415bc498a33065a54f5d426c4fc9357d253cccd0669926c87694108b19c5241e6aea820ceb199a04592a6155d0ba8f35740ce3cd5f1469299a07728caf5640b48aedf89f0fd69c9b024cfd2eac28cd1690375dcaf0de5186089d09b13f24ccd146798358be97508b5a4b18b18fd2ea4d8ce0fd6141fa49975294974bd4f0b789f34e4d813a4b89b09d24d5d15d29ab48b4891544f34ecd5)
(br 53
(k 9 16 0x15126a5a54f29a1692eaa0a5e7e84d4ed28212f1e6b49752a25186e1464b8594b494618d524ed121264670bb8b4b1e518970ae07e15c672bc146ae9753f5512425044844d55d7343565a55128257490b0a5ca9e13a5f4a685e8b5094b5658cb7929734651ab6155d2e429a518672bd590b497b53413a25248825cc12e55d2d22de275513cd3b3540cea680671943f585574d50baa825e9720a69460de9797a759b22a2504b29592ba4a422ca314f08594a1166a8ce09f53c45946a68a894d04d9da3544f8ce0b52f4a33f42ea535413cccd0c98bb88b28cd505756f12224a5282649b13e33856cb7982274162ae9692a225c91169294f33553b12f04c8a35dcbd96f4944947e8528bba4a979922c4eb0ed06aab2544a6a4a0372f42b21b9aa5186a84f91613b2c66a83ac9b10a58cbd49458c4f9da3380f26a96a19f5bcc1a4a33e15f4956f0b52beada7615d39e5d5410792ea4a4909da09fabe5d5690c9575255dcf33359d0929fa1fabb82745ea4a1632ea5ed41163494fd4bc4bc544908575932bd59019da725eb18a4965484182a6ad21853f55118f2ee1692babbb26578b49211212d257464c3f52f1e6ea8ae921685852e54f05a49094a2a25a4ae89f24233b2604893aae9690ceaba484c12a279a766a82459307e9aa2725e9720a69460ce9292f2f4eb36579)
(k 8 13 0x13213529a3fa5e22cfd02de75946444bd1923f4d9058a9a29e1653cd3b3b40bd16257a9e3acfd09797a8a9a22ba2ba51921033b4e4bc5f490ab25c87997525e2b25a4a6b2612f58cb4afa15d31ec995e14126a485cd2e54f16315d169534574a68cec9812a488b9574b49e69d9aa1da33417aae9690aeaea4d4c96255129a7e826c6695929a4e94a2784186e2b24d4a695e22cd50534eb1a2564bd19a42c15d42d4f4d4a695d1161bc5341386f42c49ab26a9461621fa4e4bd1da2766c8518ed09f1da7e99a0b4a9e8596f11627c60c5bd9326c29e3350b28cd519c1da534d102424e93628c6735434464876a821652fa4d5910d57354f2b25c8cd0648cd1623f9d69787685d4ac97204dade24d5d4ecd506495919d4a55d2ea534cd3cd8b)))))
(br 187
(br 83
(k 8 12 0x519da2820bd5c4a593f2e44fc5fd4b4a4fd0ac93a16952cae8c514294a4a0142ba946318fe09297a3b5611412e53f4bccd14913b5bc558668a09fa16a8e91558429452c9f959495290a7a42272504fd13f4748a84849caca2727e8ae93f4748a8d6c5812e9da4228c2725c9fa13a518f3574b184ecf34844fcae9fa8e84e4bd4557908a85e8ed192398cd5842725e8c91393cc9d09f93929692a520a5274ab314d10ac9311592babc8b585d4b94fc564ae93ac58b585057527e51ade0d63ec4fceb0a0a4a6693b584bd04e8fd25e4d8cd324d9)
(br 59
(k 8 15 0x4a47684e85298214f29235852c9f9614957f09fac2979d6648125584eb262649b21060495390798f24fcb5aba4e8b59ca2789724c0ab5bcad86b5ac06d1acab04e93260c2ba4c95642d4f28c29e56c573ccaf04e9463cc64c2daa599316d5a5c70b4b269096921e31a9298a27e5d4fb6d41cac695b3322f224c85ad22b6baafa1ab30664ca32d6b785252115914250492a7ed3a9e26a5a4326b293539490a7652853cfd1da1da268398931461265aada1da1fa3b5850aea6a4a4a09395b46b051aba2347e8574baa6a504ed2845049a85aafa3b4e92e46ac3ed7515e2faae8629795bc484b18798adad6aea760ce96a3ed9915e0dfb3232ab4ad6b185e44b99f1e4b584c95eaea9215e2ba798a35045740a369c5a96f574cc8d3a92c9828d5d49428c28d6f126508ac8b4a92073146146d396f2455d3153f474d5)
(k 9 14 0x474d10e51a25e90b017d3f2f49090b09f12642c9088597524206342d830ed1fa4c94aa78ae8574792164854f0574a124c85a7e8e9aa0909254ec4fd1d3441421e55d01025a93a5095e02e4c113aae8d6090ab6ae9252853b09324451aba4549096905789d574ba8575834fca10a093b13aae9751ad1d354989e626226a524eb23a5f417a32428292b0675ac21212d2a79411da12615c4fcfb0d49935945049c94b5b4be8d66889c91523a4d4a09b25c8242c98db9ab24aafad269c484b494b09358c1632f493216ac9720d5aea60d4f1692b29fa3a6aa5e2762c29796f12526a1d67e9d226252424ab78292ba9da3f492926b58504b0b0642c29e504bd19209d26ced1fc2e43b5614fd2f0b29615048a8508e92d42ea9496115d2962ba52dab1fc52c52cae94f1755047314126d6f0748a1172a09491492c294a7e768a78ae93a050a7e5cd5d29694961494f33344ec9c8b793927e0c124ab78bcab657ad61da27e52ca09493348e852d211fa4758b0ed07ea7e8eaf27985583c8c11ca5c8484b193927426c58c932e49713907d99ab08ab0fd22a474b94fd2f34487)))
(k 9 17 0x16f4947591d00ca60aca28d4f0b28b953c759fa17a8a8799632de4fd1d62c5941722554f0bd3acfd0bd4542a2a796327e8eaf201f8a32bd4f16f4745a49c9d6629a216b4742d623a55a9e4fc504594a0a7eb085444d8eb2c6c7ade5e853c9b324d904a58f27e07e21d2505d5312e4949fa5e84e84c4fd2e4949da252304569926684a404ea2aa793f29a5184fcb92527e9252f424c13f2ea978a35249d04c4b0a9e4f4a89fa304b915d2925349fa527689789798227e569926689d89283345a8a3182ac9634f56f09b1d628d3f25e5344a8b522a5f55d1151faa887e91558c14a2b81bcbd28d3f08a8ae28d0f1631810fd5c54f16d19a0fd534ac9514753f4bd8b0a51720b52e4fd0a893a13f2c65e96a1223ac9092a8e858c8e97a8aaf204849d53c3994a1221cd1d19a29a474eb314d115d11523aa784749108e922a7ad629e4fd2f09793f26c4bd1d08892f4746f02a23fa5e4d9560c61cd6f0cd13f3ad610218fe1cc1cc9311512f4d4632e4bd1812ea09e1fab792f26c669926c8395791251412e44951d3b424aa795f02749b53cb1b0656c2ba5454f2be56c632f414e56c858c66c811658d5b2163182b67693f048a9e688b195d3ec9b0a520c573540bd2165c8ae81e4a55449085c8428990bca6a5c921544ae9260265614d4be96d544aea166aa9e1592e442c29424c851366a885ac2a7a7e518c18355834749d80a53b45a9254ec56d1d34426c2843589b4ec8e9aaaf9e60a7b06758648b1a620a893658c484873451d01a2a795f18cbd057324eb27453c2c6538c65041352ea5b5513f4c903f44a8528955e551282be8474b51ca4556d27a6897212158c0fd5e42da7e942314748c61464caa209309328450418cb524245ac62425b42da36535242b18c296d16d28474aa2a797229e58c2c214615d5153c22d3f0a106b22d6360d1d3552f25da7))))
(br 85
(br 106
(br 131
(br 142
(k 7 11 0x60d8b5455f2824ec18a2b248aba12a5bc60c60d5951d510a494d0525871f5832deb582845c8c55745bcae8b0aa268a8e9095e16151c2bc57c15ec1ad6c3a920b7962a099731a60c23d7966465cc69832f2c3a922ee5ccbc96f11e24223c5895ea3ad230e15e23cbca8eae96a31229a5bca3ab212f3142f265cc584d98b25497af664aa2062d5114264a9a2f2285492de16a0caaa2688b52bc2bcbbadea393d4849d)
(k 9 15 0x12114b28e3caba4f4574b58b695d15d15d34eb79472445cc975045053d394282bb98312531a574bc89295d5dc6fc5d4c68508d152437eae8694b4aba928f2bbb06a58485774dc4945a54127a1255a4a58c585b58b5a5415dc90ade1292f2ae94d27a19d18a1e413652c7d1ad5d282b48a897d2fe5a42f6df819d1f57752c5e57b6ec24c60ca68f2d1aba90a8e5786940b125ea0ada4f56916d2b262c116b68b68bca6ac591e0b509d34445ada29aac95ea59ca13a26a5349e95ea88578a089d26abb8bb8282bbb1623c57b0616d2bd4752c282688790d10f22526293a0af2f44a8b90f272ab20bd3944e8b54f55d3841f450465d4b1e452c8b14106b28ea594927a0b4962a093d3f42fa5654b27a2ba5f54915d0acaba5f4d151d212bc09e8f2af92e1473148b1490d64f42eaa6959292c181691ec3baeec1a961412ee4f54b5bc1a2b484857713d68c5dd4b575472bcf10a495952c5249ea42018a90afec1a960d12bd472924f55d2742ba5f56931a16f15eaea422b2116635792ba0bb8d65bcbfaf2122579832de358b15a525179099116b28b48be98960d5d4854b023d212d2c1833e5dd791dcb482f223c77484b4b0635a9203e8992bc4f86f57415eaeab2a382d2af83caba2ba5ad596742deb68ae8ed116cf91e9e9827a84f55f09ea9a564af1593042d4564af3941595fcbbb7a11627a57b321d22d69e9ca4985a85dd412925649e95e0d4a4a3457f2926083458f2ee72b0613d2bd471352822d657cbdab213a748578c14f55104e8e51691994a4a095ebb867c67c9357c03e93668d7b2bd4756433e24d5f28e60d3d5753b))
(br 155
(br 122
(k 8 15 0x5d53d07698d304ba8af0caa92c38baa9eb28635755644f44ed6f1592bc2eec388b13a0fd51cb79823b8e797b10b2ea51d931ec27a6089d04baee4980c15dd2161c61c4eb26a385cade7985057714f0f2e799f15e25d8b2f6498baa160bbb2a5789e8baab25049f5bca30a305730e1cf5ecb79932b2a395f2bc42c4ed6f28e6091eae85ed8b2ee1a742cbb97357435a5d415ec999f574c6aeeac867cbd97530457abe9c85183446294630624260cf3147306c9916c38484a30bd5057509c8fd24ac5892b0611e31417c5088f1f492b7627a1fa6892529ec995e242534284be88b2de29a3eaba11e314d102bc3d88f565930acb162bca794692982b48264c10459823e8575213140d6ac95e2be09e959494768d66084849caba504fd23c53c365414bd63)
(br 112
(k 8 11 0x4797a9782d25ea5e4884f4584aea2a9f851d5d0b9162b496f39417b2de5e8be26a5754f544a307989ca5ecf97b15d27e67c312ae8a8b06a797b28c1e45757b15d28c7727426a0f2ae98a0951065184a8a30dc2f2a7959534ae9421834d4aeaa2628de6c89e82748315a13a4fc7d28c4f48aa5e27a4d422a5757715d53ca31dc394574574b7a7e61c5f2c64ec8f2d45344e4535693948a8912725a4b11ec9e8b50b116a57416967d4d56434448818c8d2d53d23c63c574544aeab2a3824d5d15d5857728caf)
(k 9 16 0x1163b80dc6b34e2ba5445449eb7e2b8ba8cf89769d5f23c12e1fa4c8d15442f45d53508f12e9ea8297858cb7afa4d409f2eeb794764c18258d9f16324cb9a722c65dc2f2d0ade51d755745a4a8a7a2de5dc344bb8674d29b537260cbeaee92ad264d732ee60cb79750aebaec9ade57cbbb1a51c60ccf851cbbaba2de60d2564d692423d808b64c9f5bcb985d5930aeb26b7893306bb85dd9351ca3015d15c8b62d6f28e58c534ba8ae9752d490abe4795eac84e8b52d21ec9f83c8519b212f146be8ed0c3ad21469fa9a608978a32d4370909822ca2ee63cc9ad2518688ad12a29a648a88bb98d5a49098a9792e14d364908b49211351daa89250d9242494a130451824a3c8371162ee4b9b206d544b48a4a5e1da909820a8b76c399f2de2b24844956964ca331458c90969159634224a32d4770bbad21225a4c192a057593305691691e45a4489624847b09f951142dd99f0d6a8e1c760c575470bc24a5749aaee2b2284bc86b60c454aea8e1b89f83e8833444764c31e858bb89f30663c4762ca32bc146544608ba89095d305a15bc1464bc908c625e4586b61c2b2b48b48b11ec90826aa89152f428ec9aba5195e1ca12128ce909aaa22a28a9695f47689a85bccf9a75d5215747715d24206b5d4c982cac3aa24849fb065182faa8a6a5a49089a9652d215aa8a2a9792e5ca9e29a15ea8963058d512de5758d05bd5d494a6ad2ac81dc579822e53d15d0c13f52119704f4ae922a88b794718d4f4fd03458d3f5212bc0ae8aeb795f13d2baa395e2d21492ca565212343525253d2425655d58cb50a8a7a13d2b23c84f5bc589830cf98f15927ac9ade5ec58cb7b0635864d6f0772bd473048f1472de30667cbb84f45bd25304534a49cac9ad204f3044e84f49095964d6f02793d64ce796f51d5d05795d53caf860da332ebd85a42f4fd242c997b5bd511ed3b)))
(br 163
(br 27
(br 87
(k 9 15 0x15d474bb95914f2ee17918a23c755858312131e5dd4b0bb94b5ec122545610fa2142eabbaf62da5dd4b1ac242a788e81e468a9aacb7ed194b5ec5ec9f8ae8ae97553c850ae951264488c5585830da92928253d752c2bb8f6042b86ae8d18534b2af2a5af6296c782d47aada4758723dbb06289b0f6b48b511e0608912eeae8b55ec122a78d111e2d5691ac179474ae94d5a45e4ba9fa2322ea564b0a3a4792a16922a3f4d116a1692b2d18fa11d2d4b487d2b21693454d23d3d11d04754f292baaee19d474ac94f1832b2bc88e94d2ea564c5584a364c1324ec62826c99095136244d11e44842b24f55d17d27690b465dc5f54b1f46b11604d94b57428435ad2ac81225a4d11ad3d0529a22e42eaac9420534c12bad1977296358fa1a22b2ae98a908f614b5b448468ca5aba2d2d9ab20b55a426c1756cd612b24aaba2d2584aca428e827a689795a43465657b4853b23c09098a5e5c35849f97705e561474ac88e84a4a49755746b5dd932f62b2a5946bf85745e8535591d403491621430b06a798a51829a5754f28c9e8a68b527a11e2843e83e98aaeab23c83e82fe3eaba53559484f3)
(k 8 15 0x5c80f28eaee0e1b06d088353c1f53b64c0c1b325d54f4747a93b15927a52cbaadabf85192f0bb94f64c979ea07d64c18aa497728c2d25254f4bd1d61c1f644822cf523a6c8a7853ca08ed1e5770ba9423a4d90ac94f28c5dca7afe29e5b52f394b905bc908855448a94d242c9a9e22a23a384528f2bb9461ea4742ba708f523a2482954f1ea4754d364c514f045ad27084488b4743848ea7e05758753cb69721772c244a3a384a32d45745a829ac996f564518a6a4208a5e490972a782b25b46b26d3b04ed5d4f417d2feae9692debb8aea9e565213d4c11dc60cbd9771753d405aaeabba5e2ee51a3a079ad2d1a9e2424bc5184f4b50d9314e10f325e7a85dca314f1615dd2f4758712f1462ee146364bd07497f26cb53853f1bc23ac38b687a9824744f4a589f96f56422425ec38f20ea9fa3a5a93612a2d474815d2b25a93616a3056164d6f4ec8f))
(br 59
(k 9 15 0x4e8f2798c98132ac98279868c5b5734fc17d2d51d182c3a5e4d85644e8e13cc2d4a0a5e1c223a97b0e1c212f6651d4fcb7aee0fa2de47a761e616964c295b3484255931e62c42a2595a30a6ad2c9a5ec38c9adea78a88c98ae96a4856f1593069fa7645864c3645a4b2a422d5870d916ab7a9e1822d53b03145bcba916a79b2274132285210aea42a785fd6f4ecc13d412f53cd909faee2ba4796a708534851f62741da3ed3b0ae987264484ed3d4c105653f2429d8708b4a3a0594753f4bcb526c4f0749c2294574b786ed41252485872e413a4856f0b915138452b0e2ba2f22ba909725342f23ca3a16961c5456f2959353ca309daf63061823953b5bc116d98459a353d870b4a769f8b08a5ab217f3841875d57b17560d1d5dc2c247452b0ea79460e11ea62853ca32e415d2e55914f30e7a9827988e8acaf65dca78474b518223a5057716d16d68d4f61c1462d2564b53848ea7e978e62962b2ae82523e8a51ac214369412c5691fa0ae9424c8bba9e09d5e4948a55fd21064d6153c14f11d1fac998a2784722c03cab2ae85287953cc5053c511ac2f9723e85c9320d65a94611d2421fa52c908a322d790fd13b4841461ea7eb260b164cd194b366bf91624211c518faae94103588b13c22c098ae23a2b29d8965a91e2ba5b49e8594991167a868cb48bf8bcaf690aba5055907912a04e87d315150be8a14558328d4f3ccaf)
(k 9 14 0x275771160d960d4f3143a4b508a8f509d474c5136169474b56dc16a3152f0b51832ee979c29f868d4f09b276c993e16a1832d41932d44326db30ae83a645b32b78565831d29f96a9d91e0b492a2d25746b344564276bda4252d7915907d1a22f65bd3b1169098a18a18ab487e96915d2d23f57906b1166292a4f5931211212841e47e8ac8b10f23763f5215e42447ea3e5c87e84848b5745641163cac25d4c185088b5fdc314d2952153cc50fd1511225a55927a2f65dc675cf0ac8d614f5757909d93a62afe909a23d85d52105aa961fa1f4b15b44544885d4bf9935745fd3d2d490ab2159326191292aeb9ebd95f2de15d2425a5a3116bfa3a29a1211b4584fd3444749e96a3261215ec584b6b06e7aba9d91e27a2ba484f516953c2522455d2d22ba33a9e96a2f223d21564f32bc2f45445dc544aea9ec3818ab68e65dd3f11e7085dcc505449d1165185a54f4bd870732ee9f861ca31163f44893e27647a3a0c5162364a59160f64bc9d061c6f4849e88f304f50908fa0e614b1f46b3444581b4d12545a49e88501f52913d3456918327a7e92ac981c2628da28228453cc5184574a08c1a9e3e89904eada56425464c830a4aba564a88fa16245a3a07d60cb48c1af2a79a251842851ada3264842fe4892168d590368d2464344b10489621a5830489a22783682c4d11a4a30910da4ca3a06d1611627e9a20b1242e7aba9d91e0fd2ba484f50b4890b6668d5d282ac8454a353cf32bc47)))
(br 75
(br 203
(k 8 13 0xe91823ec13a6c98a0610793144a85e24a859461412924592502ca399b228cc554418d31474a4ab485a4a898a3a5154bc44428c74a2a17515124ca325ea0828d0f0bc9754bd4b17525e57d514d42ea6c91517928272969272bb92f0bc8b552d155f416a8787da7202f28c58a2a23d4125e2eabc89f92f3ece55b45053d56421e2b98f1a757d632e4564a48ac95f4fc5649eaa205896a4955f13f13f2a2af8ae47a76047a7a53d69047da35649d89eabe9c857d795fc9e9825a4518af8af98215c8f06ca6a2b29c98a16d2b29c94147d4b1492821252eaaf982b19ea09518a47d3f092a7e53ca4ad229e4ec53d5f23ea88564afa7e5a4f3016ab195969d3f05d5512b25a49513f2925893d57c8f13d14f292b4852492abe5653f02fa5a5db62d5f0730b9192c8a9e5ed514bd1d)
(br 211
(k 8 17 0x5d4a898a28c091544908a88a8a6a2ba4fc8ab16484a353c16a9a93d58cb90365791162754f0d913ab19ea4ec1210649871a26445ca3aa885f4f10e52a25d4b9505634bc23c5b4ae93d5643f4a884797956423c1cc5c98a1775257957416a16aae99123d634753f17705caba2da575594fc15968c2d4d18ae9f91e9d84748aab21791d2b096d5441b2484b91ea2b23a49090f29575039a420d2a423657f3d4484b909b026accb86b0a76bc82e4d93ed5d04f0908772e47a87611c1ea1ea87aea23a2e55d13529226ac7862a42a88d60f22241e4731221612a2174795d5352425745453f2e47a85456d2942f28cb185f5150bcaa28e817262aa2b68544d4baa172dc82e5ad1a2bc8345b92f23e8584d9151484c50bc9514d4534a894a74ac697a9ec184d52f090a5e28c0beaa2b085d5792a2b1a6a484b953c4e42f2a7aba1794bd633d418a2ea5858b53c26c3154f1ec58c8f4750b)
(k 9 17 0x31e8f89c9350995444d4b6a822a29ea5e22a4d42428a8e19794d58306b5514d50b0b931a1b26285f4c692552c5e47898d18ab185e4d9122a88a6a42c182ca5d5514d45452542ca50909511495b5831212a24d50b05b5835048595d0a895d1512ba17b062fa85a6a484b928d4f051a9e28218a9c92158c2f2a594917953c33eb6874d7953c505630a7aca90a5ec18b48535394bd0b141058d4d4bc58cb6a969ca3e7a8bf860c8f4fca78909610dcaf22f23142f5449f06745257960cc58a695147cf327aaf837664d6353c195342c8ac653ca4ba60fa23c7d8af8b99695359f16929a074cc9665915456309098a1ad6e4545495e54f60c3163222e563544a4a3e97a3a0a0ac6187484326c3ad2a7a5e4ec7984bd4f0b1a5e3cd41276f38628e91f64ec53d0f14f15d24a6dd791a9314f529ea5887a7e2429dafe34a504b497b2ea4fdbb0172589f6ae82f2d2abaa782928eaba564a7a7ec98179210bc92153cb90aca7e0aeb269faf24851d15d2ea2ea5fc92a9629e609ea518475872ba1251f474a7e24a0c16a4cc95d24a2f2c39eaa59e63262825844854f2e458c282d492552cf5090a9e242a4a3a97b060d195d4e55911d52462c2bc518c19a33cc2e50f5653f2c68f85743a54f272e799311d13f16113504e11d7524ac5a9e5184955929e4fd2f42d77)))
(br 187
(k 9 16 0x1211211fa24252a7624213627e5245b1ec5252f4743f41f52101ed5d2745747ea425095e1630f25ac9093f1494bd1d0bc84bcbaa8252c992923c9ea6c87082851547414f0c28a9c227e8e8a79ea3c8ae890a3a24211a2fea49295d49c94619279aba15947cb7ad63e87884e559455252bc26a2ba2947091d53c3d5491e4474474e14fcd91210a79422ba9293b1cc1f4f509f9352925655d15d4e42ba9f851a9e8a9c213221e484a497553c564a48e617d1e24854f28ca513522a4841e41ecc91f4024aba798a7946c1959494af274c5090a9e15d2f2ac890a9e5047d1393b40bcab24e47d1328a8ed1fa9f83688aa3a2724855d1fa17d0a323eaea723f464c9c8aead68a8fa07d4541463eaba22a8e8c257852c7d07d574574a59fa035af214f5bd751f453c8593251828c7d07d2da146ae8fd5e4af3945748e81e51d15aa79b25c8564564a5224708b91212bc13a5b4769123841e4504a789d15914947d3f2251d15e11d2ba5b4a586b0aea7e52ca08fa4e5790ed3a45045ac9cab28f972518484a096961c27eb29352da3f453d9314129653cc3afa5c89a85651526ac99c22d22742f2c3a9e58c65c525794fd1d4bcb50798a32bc1423154f276528484a4aba3b45a5253d426aa783c9352524849daba3b4b90a33065ac057b2660ca35653f15d1629d892a96b784855d0bea422d6aca9215d2da5f54905797d5fcb6ab29c81edbb0af29e518f352c3d4b1815ebf8f35644bcf552c2bc8789a92515d48587092b0e43c5797f52d4f1214ed83051b065ac2d658a76252a5ade35821e3e851a7e18d1f49a81b4991460d628c7d574af5641f4f547cc1)
(k 9 16 0x15e57cd38a095115e57c459a723c22ca58d913d3043f18505955f4e49aa9618222c1fa5f4c1265510728d94f4b6a82978af8af0a315e628574b127a2c25052f2d42bc4e8a6a5e2824f422cd913d2bcb913d29223c5052f2d56338414a2e490b4e24264c2949098a06c92124c72d6f2945c9d2bf872d6f05296f69d9300f2ba8fabc8574a8b4e534e10dd8de2ea4d4a6b4e528ae85d5a750442c69d794d490972c194604e8b90a5304a30b9365830a30534a53145c9b2499e612104e98a2a2484524265793145098224a5a8d6c18909691632d25249096a28c275512425d4a496911a534d9314930b498a2f25aa1616d58c8a9210a89462d46ca6a5c860d6309d544e14bd4f08f25e1212d2a7853c8b2e4a3023ea094918a4f499179494790978b928431a5acaea92146a698a459b223e296b785256b29e4f824a35ad63cd5f2bc2c6a58bc95d242a793a1464f4a496914b27a9089a93d5bc2c65b54b09b25e5ac29a4e49ea5e5ad9f15e25e69d6357c574142baa424954f0b1a7a52d6f1ac4e51f304f50af02bc1cc57aa25193a29e6cb06149274524b49b29781cc52aa20511cc578a55341e44989d15e15e2944eb06a4a4214d4842bd6b0a696124c3f49093a0c897957cb5aa252458d4d2d26ca5e648a785185bd3f3f49095e27a2f231453ca322cd92e44f4116a493d1494848f0504b49892f29faba27e2bd490485b9292bca9e51830664d7953c9f85f56924229e4fc735252f2d51d))))))
(br 104
(br 83
(k 9 17 0x4744fd6d2d416d2caa395929a5acf5304b78a893928228252c9c9ea3848e8608f512e23a2e56d1595fda70870b79ea9eb2eb18bf84f49094a3d4349829d84e8c116a09e8f66094a2440f34f4b538458c4c88d18218258d6915915d2b24e9631829e9ea097a7e4b8910136978e23c93f2d51d0f509e906474a49c20e123a23ab193f2d46090e07091d6645bd631594fcb50a50bd594c14ec8f6741eaa582da7a92552d6f0e24744eaba5a4a882952523a6c8c153c10e1fa6493a2444948a8f53043f04c8c11fab189727e1fa304182a592e23a9faee2d25a4c113a545250a59fa5c8e114d296524305653d453ca493f0991e6a8a3ac3a5e14b2724e84749d544608565991825453b41c25c8e8e12de65c12f32eb189fa3a5c85bd412925349782944696a2f54b3d43705bd9730e25e63cb799758c3068e9594fcb50888ed2e4c121c2b2484b52de3053b23c30425e4fcb5045a5e52a3a05c97a3852f4542fa5352f1594ec2c617aa8a5e2a2aca3a928b2c584a8529823f432a4a84bcd9122484a507e8ba20e48497888ac64fc2c8e22b44fca393b23cb547411d1729797a047a5e5a9c28a8cc9630fd2c6272564c12e41e460ad209113a242244c15fc3056911c16a3048709c941292c38a493969d631392de9d91e7aaf222a384ac80ceb16b496a4bca6a823042eeac85fd8752d393d414129a798a39fac19591630ca8b961c4baa297a3a8f84e883a423641e45aab208b2a26c8b486c92a1253cd4b092982296534a88a69255a4d94bc182a692f4854f0952429d94a1821b25a4609212944e4b18c11072fea59211ccf509c9510398f6a58b643c5a4ae883a3a454b5384c5)
(br 67
(br 143
(k 6 9 0x12f22a22a709590b5504f32964bc7e8c104bd8753467d591872d2a5a727a85182d55d2a279861d830c4b0ec89510c8b0ea68b0a8e7e82c61927eb0ea899f4bd1d)
(br 125
(k 7 10 0x18724251851a224bc61d5f2d613b3f57709714f28c15d4ed772be7e828c2fa57abec389e96a2bc8aac69ba221fa23a385511ca27a5dd694bd8305891e728a8a7a708a309ea762c68e9fa27211eb185656527a9fa221ca4f48ea5ecb8454729460c38a32d55d2d28885751d3f43f4a893f4bd47)
(br 188
(k 8 13 0x1824e4aeaca1415349c907051a824e415ab69392ba839c227603c9c2ae96a29a5b4182ac8a31f44e95e01ac7b1b4af2c511394172a792f0a6a9e5e8a69391391465352f385150888b123c979fa0b594d505690e541c798729693f4a6a82a595d22a30412f2dea584ea8e79a422d6296cb90b4e4f503f54125e525630888f35647882554d3f48aa7e1e62be0f353d8361cb789f8fd2c2bb82d5111faa39075744bc28c838f325e529155445aca39592c653c9d9514851d)
(br 197
(k 9 16 0x25e1ca22c2b2475250b495e7a8e28385e8f511a3945889d08aa224956f0f513a22a274bd24c29417a5789d4944bc9c9ea2ee2c45c9ca8594624a06d22cae89d3d4f309797a1071e6b28690b692529a528bd4bd830564bd1dabb85e9111dab2ade1ea1ea518729254bd0b30425e41c7992e1465782d453ca32c43cd211151ca3d45451d4bd870a31e641de719311111d2a2c994619d52c545413cc2b2a0a0eb78978f327ea69652de5447e8f31b733e97a6e1e616d2caa59694bd770f51821413d41ea57a9a575bd15d23acc8a59ca0fd5048eaa283b0623a3d48a89f96360c2ca5b4f320ea585a8889ca475590fd22a2a25651d4bd971590a79ca29ea69770f54e4a30ad1465947aa5e858fa17764c13f60c4b9fa09294a3d50b3052f0c38972740fd5956f304f30578a8abe4ec0b4a4a608e53d457a96c1824a578e55048eade838d613f60c0e51eacfabe858ac9251e624ad1ade1624bc5189094b5bd87052cac95d67d831592962c22bca88729592a22bd6b5056f41c57c52d6f27624a13f4bca889cab2af89fa96ed84748ab3e5456b14b23a4bc524b195124d8765c8f)
(br 206
(k 9 13 0xb785acb6b3e292b196f0e107916a5251d24d8709f946b494b2de474c389c96f2967288e87e9392356312509eac6524aca3a9f96a27a2b29d982cb82becc87091d61c2ca564b6a3a9f96f2d43d4c398230e5185a8282839c222a395111b41222c97a2da7e95ea38c196314b2b2296578e50ac8f51ecb598207b2d69d8a0a3a7e8a593f18279aee1510729ea2bd4b60c4956f41c25e478f30b5962182af94d2822dea59ea16a1212bc4f4a096a478f30b1951504fd1920f32d549475871772de3043d48eb0e09f98723c7996a122394528f5304370e516f2ee799871cc5a47e84fd8303f61c8f14d064ac27eb26282484728a09fa2a28ea0e57a8e3582de72a224e48394d0609da147484fd0fd05aaba58d112d69ea760b513a9e85892f4545749793d394e115d0fd20eb48c90f328253490ab21073c47289d4a45cd393d44541465452f3c4504a88c93f42b29089e941292b182b2c0a223f4799494fcb54747d)
(k 9 15 0x2be58ca893b2b227e33eb78c196f61c64c2bcc3afa4ecb7a8e2fa5642d252cb79ca1da609ea58c182b1a760b54fca8a3acba7a0a09ca5c8a30fd162548769590b7aca9d8224bd1da7a98231e5bc535472d60f51b452ca397a475071bb326c395ec8867c57b062825456f09e94b2823c49486e2523c4432de2be5049f926c38c796f0fd2222a297b0ea3ada1fa4e43047ea5e0a316a9e89c856a7a72851a2a708af1490fd6442225347b2d69ea760af57c5356b08b0c3a9252cb793b302608838c11fa57aca1924e55d3d42a2c19472824bca68a891929a2bc51ca094d28d9111129a3cd3d107051a2a888a8afaa4a3a12f1e22bd870aea824bc9bac2151272b28a09514f5970e516a0caa92c9a7e2bcb516f3953d0b125e8a85f53925e535633842de24d3705a9624f59716f51d3b04989cb0eae94d13928e52cb79ca17a2be524a695d3b4c114705114b28e328b78dac88b5a92579ea1915bc58c9f8545635bd8709e9512a44fcb796acb8095545612cac393f2de2223f4a68b7987584af51d1d23daf))))))
(br 75
(k 9 15 0x5793b058b0e2a2978f357c494729511514bd4f0ad2ee1924cac617913962d5f0574ed18a394a8a9e518ac8352908b15349c93b2a2afa0e15a0e52a2bd88eac6258b491d24223a2f47a85298ab19a353d2f79c18a928315251514552f15927a5c858d2509c88f26c7e96211158d3d4ec27a50457c5e8c556539159079182afad253cb18608c90c5a5e5dcf352cf50ac8af95923c798b2a5e9f89e870d8b2f697aa211544563475970ed22a5341f63153b15d29a544afa3a7e89d97705a49529652829653c6b5dcaf3152513f29e52caf8c9a6e88813f4948894aa78304ae9da7a83c864c62d255dc444a894d69d3f474a309db4e23a7e94d0b9444629254ed252c64451d1ada70ac8b969c574fcaf84847ea763d4888d38ae9b91e24a14d364bd19227a5c8649ea2c616158d4f187534a4862d5f29a9f86c8b19722422e4c95451d4bc1694dc534a4abe0c5abe9294125ea59ea1492a2afa3a0c11cab49514ed070a4857d9918261cbb9795a45355d15d24a27460987116a59ea15d2a2af81492b2574bb96a3889d1652a2bcb329fa3a79b062c615d5dc4a54b2820af91e28c4552f62c25e548fd146bea9a7a81655dd3f3cc1e6af8a3534064ac6c3aa25252f4751f)
(br 131
(k 8 14 0x52c3f48e8c11693944ed5160c4985a4c09ea19d29ab4a76475476dc146a58bb9c24ec1413d54b1514ed8343c152a682daa58d660ce500e552c370a0afa282c594635b7e1492ba504a68e619952ca4aeec19ea1464851d61c28ea582d45045042becba72b694d394e1159292296504a4ada282ae94d3d41492d55d4759f0628a916a2722de574a6a82729c206b126c38a0ade14d57c1ad4b1415bc373d429aaf8aeade8eb160790dcac8459629d91e2b25341cabba922b25b4c385e97d17d564272b695d3857752c634c79774ec2c49b8245592a24856b24c594ac93b23a2965cc12a9d89d94b1ad7f6fc2825753b0b48e550492a96bb81521f43c962254f50729629da9ab495163d8309292156454492892aeea583d47eb1623a3f57931e0f51466347eb16bba82b7816253511394504f51fa0a360c31559574a883d54152c90828d832b22b2a88528c54851d51caf)
(k 9 15 0x3d58353c18a455690a5a5e3f4799ea1165451d61c9d84ecbb92f3843c51d4fc0fd2a53b23c2d252d112421612549e9fa2223f44449564c2d2888fd24247822a708454789215851d5345bc4544eb0663cbd8ac94f64d111fa5195e1fa4bc28cf3028d793653f07b0a9116978f317712153ca33141c227e58445a3a518c393f3ccb512107292127a3da762d261c979ea6081ad110bd0858d69e9213041ac628fd07e8d6315111ec18a52ca791d0c55854d11529622a315614442f2485613f4a32bc60c4758707a95230e1fa9f8e52d43d4c126c2b2484474a35347e8728b50a69caac9151fa2ba5bcbda3a8895e12127a7e89f96f4453b23c370b51f63cc544c51112a23cc1ca1b88b2a297b6e0e14bc79a7e27e060d112d44888b1fa9fb660ae96a1fa9fa229d91e090a3a3d8b48fd11d2b21fa9eb2622a314ac8f60bda3a5893d0b52d2ac91e8895e2b82d2888fd2b24a87da7a2420c524a5893d2422b8f632662c2ee5e4628f6c181ecc551c62c308c542c14d2c23f5471a45bc0931c43e8c620d7707e98a455472c462cc183188b64d0b11ca304313d15c092b16b794714d16a4855f2bd590e50c50af3954d04894a27e27e2bcaeb0258cb51392c64bce54f418b28d4d0bda7a57d390cf8ae51d2f454e11871875ecac95f2de2be5bd9f0b51fa16967cb7abe2d2a382c6c0a726355965d875757b2be5bc51caf95e564574ac8548af182afb3e2b2505636442ba5a5872be35ebd96352457425e2bac614d0dc278af182af8acadec59ea1413f4a6951088ac622cb504f56f51cc10a397a57a7647830e67d8328c1693152529a29a8aa5e4842d2c19cf33e0fd29acf91e9d8315692c631658dcf0af9e628c2e65a4bba72858b18534f35a58367c2c649897a8e14685b0e7a87a8628f227214d3155d12f2728a93a0a3534889393944e4519522ba4549784fcb191e4ed3d2d4e11bd37)))))
(br 108
(br 155
(k 8 11 0x995644caee7a8a51c262a9e1faa78f53146086e2e4534928b91ea458888c91722f49e9211fc26c564b91ea4f842cc504a8c525cbd04d4fb2f49e84d4bd2baa797214129a9c9ea0ac9513154d0bbab29c9c2518ae8bd0b7aba0bd4949a88d0535253149a8ee52a9e26a4f4e11691821255a45c84f982c5827cc11725084e5592ea629ea798a683b95a24a534c514d32451c3147f0c512a2b4972f40e559453ca0a6a5e8fd1631592be5aa7a5c856858cbd4f4628a78428ad2ee60d634d429aa7899454e10858a130461cb18b1a9e628c93d52f)
(br 163
(k 7 12 0xf55944f4aeab25344ec98a2227a0a74bd1d0b513d4f45a9654c48e93e1fa3cca75bc4f470ac25e85047e94d25e7a853ccc9654bd1d3241694c444497a3a29e8a8a7931534a511d2c25345352f384484f531415d53d112c22223f56f0bf9bb146888b093d4bc7f09788b0f6888f315c23aa78ae83d49e9e6d9888888a3a2b54f22c2629e91d11523a4f4a32d47711d1ea4f41fa4f4f31314447909893b3f44bd1d27a2e92129cb9)
(br 83
(k 9 15 0x953149ea221212b4888fd32410aa897a18a14a4c43f48a8ad2e44a84a8b93151114d04d4955349095a4748884d49d29a30559296528f54947e9920710b19314f485182358708a5254bd0fc2b424a9d93113d2e44a853d4b12a62a2209d4944c5750a788eade92ab24844947a95d29a3f54b3241514ed6f27e29e5dd4b16f0b7a4aac8a78e12eea58d61c2294952f47b0a8a9e29e5dca88a794b65c7f0a894d11642835951116a782e2a6ac62c65c5511cd8727e26a08b235155842e24d4b493f15a8e93d2e40b19c29a89a9412927a95a14a29e384c524a2c67aa9a17f29ab19fa17553c30ec39752caa7afe5656309b4fc58d510b50ad62cccad28e99226223a3f4c91a729e081544a588ea9e52810aa8a3a709613142967e8a89594749e97288815962d1553c10ab193f1352b26285d53f27a5c81ad3f474490ba9692146089d05959129a5656327e8ea4a13123a53c852c216b4c470892a9e10a2e4a793f2d68eb1614b26ca785ac5c94b4d4928b593f4758b65c4749a8ca93d1720ad474528b925d6327ed3aa25ea5e14b25c4743d54b61c3d48eade1490baaba2ba7e92552c79182bb80795654127ab793126c2ca2b25a59762c4957707aa96316474bba824f56f1cc2947a83cb0617732e3f94d1510d28f2aeb9e0bd18b4755129a29ab4b6e03044eb6ec58d613a508c55bd591750ccaeeae8ae9892ea9a82f5752c28a809d62cbd2952552c2a25dc4f17513a0a59691745d47962d9709a91d545a71fc18d62cb296152c5849285e9654755108e94d62d6961d2f53cf3)
(k 9 15 0x528ae9ea44426a5343cc8592f0a35354f121474a5051a9a3ccf50574b094d53ca325e7098a24a5343d4988f352c9091d058d353849883f4a6ac67a89f84d94f2c6a896908523e53c26442936cca3a979922c64744754f04f52f3841754c53d085475112d412ca782baa791d3cc9eabe08ea7a504c194b58c314988e953c3f11f1fa4f41462b4b192647d1d4bc8b2e425e494a523a09d2947a9613cc2baa79492b24e4979c223a09f9753cd1d15aa78978e92d4b90594a49ea4c98214a3843cc4bcad3d452cfd0628f204ca92494a7b32978fd474c95dc4ecaf94f24a0fb26c09d53caf94a474c5172cc8294c51720a5895665252c2648ae94f2b21412765cac2494bd5dc47453c9f98a13b27e9e853492a9e4c4e90fb0de4a97a24a48449495325a702ee5ca3a9f81327a91214a628b90568c52944951d172584bd08e8b0b06d3a22a794608d26c568a789aac6564b2a9e5a49294a628b91a758ca88f14d48a8605632a22d2505874942c69a94127a3ecb905056314b14d58d8b61c1974d54b2c6bb853ca0ac6d3a620c515a28d4f0ad0b49511a46b14692a3a5e853cac9165444c42f28e8fd2e59913d585110628ad4d462d2526209d264568b498a1515e46294a16a0792143d84fca7b0635a4a2b49b4741fa5358b14f0d3b0647d7f282b19ea64a5e14a2f414b282ccaf247c29253492abe50465d4b62cf504bd5157c2f29f84fd790c5aa28f916504b94745dd313cc97))))
(br 100
(k 7 10 0x10f4d41351fd2f4741ec5683da1e03da9a62ab218a2ee9aa96ae93a23a14d2547aad254829697a6a47420e0c5916a49614bd1d5a43cc274c3a0e4fc51c5dc60d4141d4b1355655d2d416b5ec4848794a4e84e8b7a429889096ab29753b42c65d4b52a29a85a4bd1695345a44e8b54ed25030ea89169aaca5349a92516a2e4a084d4b29772823b8594929411ec872953b3f4e9)
(k 9 15 0x26a1594e56d07d12f03a442aa297a9e4b85955d23cbd0518ae962312a5a624a452cbaa727688389290728e26e51c8f147305590a591a14722ca10692f44449284957728eaca165189c8aca4a14726e26e51c69564534b290a28d1125423c0af91e9b9475649896a3ec2fa20ebc96326e3689b96323426e51ca110728e46a9a29e859165895e1632ea5a54d02ee4caba28d5925e9c80bb8fe3d94226e25cb15744bc7d2f4f504bd0762c4bc4754726ea7815d564795dc1162da7698752d0709fa9a9ba720f215153d4714d14f1e4aea6e8a816928d4d2d644515060c5755951d1527241c8b1393ecaf137159624978be92f4d428c5244c8794bd1d01e47726e51828c7728e3125dd590a752cf30a315eb7b3abb88d3122bd591770bbafa9a8af52d075742765392f12f2762bcaea0e2b22bd3709794e574f515925e9aa722b24bc518519592721595dcb18bba9e7492f1dc5444bc7494d53caea6e0734bcbd90f29d1527414f25269d4d60c0a3575595dc9782b25188f5b4a692f51c28c57423d4d15d565390519695351116917b2d253d4d4bd370978a59514c49cada12f54435a5dd7952d350b11595aca58ed03cabe564b5932a68bb93509caee6b4c4ab217762c579892faa5aba839ca2721d24bd4f0b11d24bd491591153a497aee1594549c8a484e49a8f211a2c48b52cf31692b245453c9f94964c4544756922d2f29c2faae91515d4d53711d1ca57425eb083a57d2baaca2aa385742fe61dbf624af9770ed2fa395975b539065d395b4aea6aa580f2ae92f4754741cb5384c5)))))
(br 87
(br 106
(br 131
(br 79
(k 8 11 0x15d3d49d94b474b69592ee62c1255fd5952c2ee67cc7ad25453b6fc5fc1412c56924256537159242b59260bb9372842c4c51ec1fa14c648a167d6b1ecb52ba52cb494b2c47d1424d8862ba544292b4a6e5ac930b594b14b494c526e1591694eca898a498c395916d30ea58bfa764d8d6c184d867c9b1ac2ba4daee08b2e4358b52c43c82d59f1ac9b5e41e25894b242574c511d32a5649d85aa76504a5ababb84a57713d2827a8b484c94d4851d61c7311d16932a7a8f7a3a358334909ea0cd534caa3a45b0e4edc30ae9213d4574a8a765653756c5a4a58b485851d2ee56521296bc84f5692b252d410bdab24ecbb82d47360c306908b6a7a7e826c3588b33418abd9935652957547)
(k 9 15 0x15d5dc09ea7662d51242c7ad630e5dd4b18b18b17a27a70a9616964ce998b28252d770c5aa2c7ade17f17f2dedf8d61692a29294163c5249a93b0648791ac9918d0b49621e4509faa0848806e508910f235ad292aeec181223aaee0ea1adbf1770c90fd31a5757731e359320f1192358c68fd2c5411bf0689791ad8f22d5b0a0b065d49e9fa2d4c583f492a6ebbac61725649eaa22fe21ebb8bb90f1e4a381ea7888d172172ba9fa2ee5650f25461c9b84ecb505aa767ea8e9eaba17a2442ba9b8f22b21e21e58b0ae9e21e49298a4a8384b503ca7658c5eb3a9e8bb95928e0830f2a0816d1658f4ecb521e47863cbba820c563d4d62cb15a42ba5d4a493d3d4079524a6ab61b760d4715b2d663ca391e8e8df977039ed4ababba6e2ee5fd475652124c2962b6c3852c90b16b78ad88b30eeb87e0f207356c49a425a42d4baa824ec19a928929411cd4b5dc56c24ca6ad211624c90aa2c782d2ba92129abc8b696a2f22846281325a89d4f46692123c2b24a8cd1a52b290a520908e6bb8498b7b4664d591e55d51cf305a4aeaf69d9732b22d25ec35afe52c2d252caeab60f24986b15d2a23345ec4f59f0d6485595bdbf058ad20cfa820bd5053d5a490ab617b2d60a111e5882852533583126b49215343340d65bcb9a42169494cd4749daa2c7826e4890f2f6ae9690b597b574728d6141292345692c45242b69d9495749299a049b36ae815b2d6ae99a3e8ae9952fa5a4d1525210bd0335ad0f2ae8d10f15043947883359d2f231599495830f117a264688ce8a15055b0d124ab7a96bb8a886ccb6962484a591629617d3d4654a68acaa28ea42688a588e94b2b2b4a820c94749d83247d33404ca42ca9ea19a9d9e227a334bd0c199b5bc0d61e5c12f2bd83365ed295dd215655d51c7b))
(br 155
(br 201
(k 8 16 0xb095960c0d1544928ca9595753b5bc2a25753b24c2ba1a21296555d5bd3b0cfae627a574928495691ec5742bab4a4a45adeac8ae2de30619f5756f4ec0589a334292ad20ceb4af199b67cb498d4a4caabab7ab20ca93b57419a564cfb96b4926161545830565831594ed35062c9b72c162b4a7660d255bd4f27c5e44a4cd0948cd5753f0aea4a2c25753553c574a785757914c2d2574e10ca9835d54f28c66a921ab18b0ceb3ebaa52ae9351392d260cae8518cf8cf926ae8ce8cd34ab4a5292ab2bb814d24d6953c2de6883f4d698d60cb48cd53d5163c0c19753f54f544ac84ecac96a159314bc9a207b15c6297953d690312b7a769e9772b219d3344f4bba765652957547)
(k 9 15 0xf52b218a62c49a9e2ba2b6a09250ca8c55d456d9f3162c2b7a42494c395160d4f0ad98367c1256758333662d6f5649f09c9ea0baac29085e5615442f470ad2a7b1e3060b12c2d588ab06a7a8e2ba34413231942094aea4199a24c2ba668d6a9e5652505d43f20c1d4928cd27c5045a83eb520fd60cad86b284928c619d24a3e89298a102508f61baee2b22f61f862d6f2c62f2cf8ae19f57c2f2af8d599b15d2f2a3ade3465e4a6af667d3b0afb3eac8f603c589574575213d457d592c649815d2b6ba9252c266aee2b615b27c3563d8935dd5d3d430a74d770674baade24d7766cc58ba96f56d5918531213e51d6f0bcac2c7849b1609f18932abbb5663d5b53ca378c049ababd845ade2b85456f2b6c783f490aba0d1926ae99108b5bd3b16f565472c60baa9e18b336bb98f5bc2b2bb98f56c63c6718c31ebd95929e2f6a397724ca30628a115d53d7707d29e15d276565a329ea398f19c2de9d99f03d4ac99223d5d674a785652117753c53c7093b0a38ea5449d9294845bd59574c50ba97753c0fa7e87e99a56432aba9394855d284571edcf08587e2b258c27cc783c8b91ad8b24c5081f89d9872b262cb18276ad963316e799f15c9323c29e20c35b1e0fa20c1e46b5dc3382ca32a315692c2a7b1e0a653c18aa7b0e07d142859254fc1d4508c518716a3a8fa3155b07d18a8585a8a10b487ea42a7b0e3586ebb8c60c1aee53c7d18a2ee315471590f22d4418d64f89328c5a4ba8caa7e2ba2d2344aea7667d5b00bd335416756914d57427cc795b67d7b0669591f44ec5f49d9a2494c517524a19a24a9d8494790790dd291c2ae942bb8c1848492ad2c784955d17524ab493f5dc1892ea909255dc4858f0acaa24fd833154f1edbb))
(br 163
(br 43
(br 61
(k 8 13 0x28407aaba296b69165c85748aa7a688f22b20cd5054b05c88f1ac588648a11ac58ab294879048ab22c4d119aaeaf60793442f29f94f07927e3c55d2c414122ca1334fd09d9620a13c41e4454a6942ac8cd53c0b923c334589421591e4c522c1fa4a46b0a12c40a1675293347d5744a4334f35041223c83cab213f11e3c96268ad21160fd29a5088e8a89693f4a698aa78674a1177142648ac9a12e41832dee797f22c126648ac93b33a468651f4c5574132288b48be8b497d2f29d959584047b2a4caa25a54d17911d13a62afe3c82baa6a9e13a8e82651d674c934521)
(k 9 14 0x3445c815d4845ab06e78df83355d2a2e782355d16a9daf6478242a698325216a66aba0a6a76689790b2b829d959344bca422523355d5ec19ad1a7ebf83441e42fe3c8cd11a36ababd853cba8cd27aae9fa1a316229e9d9291f41e4d15a42e42f29d91e5ab263366cc66cd1ade2ba15d484c573ca584ec359a227e70cd194b5e41923c43c49560c4555915d13b5bc654a7b869094b3145318f0b6abe306e78ae8aeaea159575cf0ae9612b2eba7ebfb6615d5bcd18b7afe63c474b283caa21323069094d575cf4ec8f0c19623343c4a88584bcaba544fd1612ba4f4b50b0a9a3856947414d2c5830b514266819d3458f5a53d4ec17923dd51a212911e3454d0bea9a23c9db46b4ab2c991615911129adfaf666c3369d9a35bcc78574a10b7a425d42654b09daf660d5d2d5cf04586b19a508d11690cd3f41a2cea42648bb93b1591321449d8d606d0ea2763e9621ad7909f96252d1f09e9c21492c49e921474ac89e9594ec8f2d57f0ae99a34419aae9690c1a3a334fd3242b29d8bc91f60c2b2368d607d0d647cb10ac574b49590cd2d25649ea764796ac99361721f4628d198323c574b49732de1692ba588cd53c2841925088a98ab485bda31796cd2156430ad18b4afe5bc23c4f4ec16a5882d2c197f284cd5b48b07d05aa3e5c816a40840b3a668204b529a3c9423147301c43e96211e9093d2d4484c90cd0cd2b2484c90a099a2b25d5211594f4b575c2eae797b2d271c254908cd5dca781424599a2545f0484acaba5a94f1b58326cf3))
(br 71
(k 8 12 0x13d2fe3d4908b50689462444f4b5068a9a90a3a16a4844c8469c2242a6ab20f51511613c51d07511a265592421b87e1fa2649089087928c908f56540f2519515b4ac9a2141132c193d19a0d15b43c95928c5742feac9a331ebd9874749d9a29088e2d493093159162335411592d43344c83a8b6959464b512c18a11929a1b8ea3c80f22d48c94d1d4370ee259167985081447d1322842769091aae9410cd2422ea52c66ada1a2574c98a58f314d2fe689415a41e652d5d2f6908ae8cd08b1a2505696cd5904d9752c2e19930a115d1e466b668e89081e4c9b46242335611213cd5d15d1694f41e44d878959585213453b0dc7b)
(br 183
(k 8 12 0x2c25195905fcacaf62fecd946ca81ad7f2ea15d5dcac94f28c53d210fc4a4c38b512922c1ac5a90616d57429ec39322d40dc94916bf8474ce94f1f423aa79295e4564a7929314a327c33a5dd5d13d16d322252bfaba50467494aeeac86bd5d3465040dd770bcaa2324629a25e56109098a146d7abaca95f4741e47e8990a3242c18ac9210518ae9594843760cc52f2a781f55d0bc99d57419cb11fa3340792d2ceaba9eb2623a5949eafe9d8f6242242ae8b514f3f42fe5d5952ee3265d5790acaf211a5643c8335292b264aba2d59d1f40c22c4470ac9323384c835eae906228ac941204270a7aba504334371eca114f064d6953d5905647d57529314f3)
(k 9 15 0x1a24188b061cbd8d68e95927c2f21b82f5773060c50dc654c195919abbaba2b253d510bbab6a5b765ece78f604a8b513a0d90606e4d80ea298f228c5a45188e458a78628a329e1b8f67981445752928c2044c84b3cc52c1e45649da52ae86894b3065d43457f0a13cd6907d1a25e4d5a3ebd9835745ecbf9a236ebcab21321151e4584bf9e268a3a0c2264bca9e518a78a794629e23a53c955d46685a59d4f4fd060cc397f4a45e54f1f42b2358b914a4c85646754d07d2fabf8f220cd1484670265752c22f6bf9460953f468c3156114f5dd210ce0f2264689464983e85184e19a1e4a78a324c1842849912c24c60cbf9fa4848b3cc471cc2d2358a1035290a9abf98f15117556c5fccaad223e28462aba8e856cc797f22c688b55b4a30a317b0a153c28d6d26c5b4ae8c529e02c245b0662a9e4ec7909d91629e4ed5d058916b69422d44b3cc2ba5a4670a791d26429afe09498a0dd7f22c149234574a6af2a780dd830990fa788b5474a327c574484b69ea2f69d8484b69ea1428e97915d4eda30162ae951242688b915a3c83f55d14d484a153c5e4a09950ba95d2c42ea5757f4854f0c197b4849ea763b812129668af22e47914b32423435847521296648fa030ad26692104d8f353c8e946508a897523a08ea9a1a25757f2144749dac29094b314371edc3))))
(k 9 16 0x326254306c998a19d4f1e606b306c9b1e11d56c23aad88e8a7ab64d8c635662c628c595b3469093d24c2649289b0a69624851d3cd5f02de51a3a484b194b18c56c53c16a35a3a31abe0650f2ad8ae8a093956d1f0830d6af8a0ade17f26c14ac194d0c1972358524f11066294614679a9e0908a11213154f1cc57c2f251a824f56f4749f1dc06b5249323e0ae9a29d94f172252ac89b15c13f47c57064d8352412531415d564b4a9223e9c9a2358ae49afe1251ac634b4a9e10f34450852d2529e628928a597b31a36862ad22722d2c18b4abe12552c9ca522b8d6ac8689410fd5e41c46898a47c2922ba9d9a22ba4e4a5af213f2925ec9c9a28f83f4d1314508ae5885c82b4a113b2523f47d57452c2ca5755b4e418a5e55d4ecd11692ea52d4f4847b07310612a14b60c172bcab6908fa03c89b2922b81e5591cd8303c8f612a2d47356ca109caba2924e4b105aa7e0b5575390ae8b54fd415651f3cc29243ca5ab649414161d5d29615952c7b106dd8a094f276b580c2314508408792d49d0c22655b15947c53c5753f42c6328c53ca584b05192118462ab613a2b25255d2828f9e63983240249223e89d28464ab207e86d3247d1325885fc3f4bfaba5ac7d0b9265211ec3f43c82e55d48408513a509623d8484c926cf315c04a47eaba9d89295d4fcb11ec284a58709830baa7e3f4a153ca0814f5d492941284282ca8e12d5ab1412ea58452c9f941495831830a52ea9fb26318a594127ca305089d8991c2589211ec38e050b8eac9751ed3f0b5504a35ad6f1dd77))))
(br 104
(br 112
(k 8 10 0x394950834f410e1ed6904392651c539066689b8a510a45462a8e4184e84e8b0a8e0f62c5374547928c58cac93d11e28ca58be91e58a7a43b0e03dafa8a87a8a5a2a43aee22a04cb16ae8b995b535591631f656d3d4dd390b790e4dc830872d4e50a38795351507daba53414928e5aaba15d51ca6a2a51a3a0571f64dc2baa393723cb514a0c4a8e4dc8f4553d44411e4e4b5159126282b79060f65045aaba0e526e51c830c51e54d09c8f62c419d5a56d29a4e42e47b1262f4a391e6755d504f50cd06284996a518cd5743155147507)
(br 94
(br 67
(k 8 17 0x5948a8b5584888aca7216f29ec594b4942c64987b0fd1112d54708518b2962224956f20c24ab78a7b1656c4e4a59255dc6509c8a65a946f183ed8331e0e6c3853c42d37296c59061fa358fb53cb19392b652c24c8595b4dca38ca17725c3ec8f8ca20c7b04e51f26e3187310b0a897d1654720c093092a9e5dd0b1658b13929a8f8504a89fa534fb194a30ad8a62b63288314b2b620c5849c96ac3814d2223f56d23ac39062b25aa8e47b762e658c2b29f8a315d1612ba5653f5bd7705a8830a3644c1a7e4e45bd3d61c1fa4f45649ea224956f1612b249411c338532c49314d2c22d50b4dc4f41d653c60ad210a564a7946a68b515d22a5a5111610b560cfd51d9305646b146c5811c41a7e53cb7af22b22b2518b09592824ed6f5dc5a44e4b50cd62c2d453456ca69ea1728e8ca518c910b0a09516449eade41b0eb58504f109c96a589590f116a5184b8478ca3d84794b14b1255056f20d07)
(k 9 14 0x5194d4dc06294678a9a44547029a7a91d3c44747a9065188ea7a1821370d641a4a6687e16a28ea091d1474f429a7a93d24a1e28591d28c09228cc9a6e042a8242d3719c27a7894e1413c45aa0e4a89284dc2ba4aa3a8c85851d2e4fd33451c61cbb90762c1692725aa0e478478bc8a61065e4674dcb124c28e25d3d20e0831b43f11e2d4a728e0915a50756411e2144e90610a19c61c8f13941c970a726e5a96210711e4b89e96b20e3f42e51d3c40d61f4532d623cb50fd0c116f41d591292729e823c6b10751d4b20c9502e4fd11e53816d23d191727ea8e2de51c51d2941ccd02044794e5a9371770a7a9a5849ca1616b28e4987a93d29a53a822a25351d3c4a318c1252de53aee222a39071072be25c2749c8c15dc3054756411120d4712e9e81f64e88f20c32814f1eab49394dd8f09d24a4a4455610629fa495375dc972c41022749b83f5470b4a528391e4182de52d0728e478ca0fd4dcfb3342ee1b85049c93d214f102ee1f8b2538bd97351c3142f28a9252044e9295bc3147da6e418a390726e1e24a4c517723a8f85dd373ec6528c7b))
(k 9 14 0x4940da28d150be94d455373ec11e5388ea0e4dc8393728ea68539074ec2ee928e54a49308a94e4dcaf883aee1faa38c61fa0ca275150b79371b44e9ca439061591ec653ac8a9255f48c93a314534b691527a494194c51b42fa8aa3a17227447862a6e7e92e03eb2229ab497d13929a272be93a8a8f214e564838a311d2b2b084ec1ad4716121c5320e28c9d1832be08757d1d09ea7623a5656151c8391e13d564af89ea769b96a19a27472831472ab29c8474b516d147564e544416121c14d3d4834a44eb0e5dc478534a309d23c62a6e9289493d0519475a414521053ca315a23c87169242a3906a6814d564e520c5a93d23a88805961c8711e5dc376b4a6e4184393711e5aa4a52a1609baa24e87a92523a8383d8f505dc7b1ac14e3d98a92a9615d49429a4945aad28383625a52529a4756113a2e45046054d24a9b9fa5885845ca8e07b15941cc553416151c9baba28ea68a389daba5a8151275955846548eaba5b416d1ecf111d14eb0a9a628838a39720fb1ed37594fd484c9)))
(br 102
(br 121
(k 8 13 0xb0a9e1465245a94147c2d68f84a4b7a82ad89629e0fa53ca08a15bc58427ea6a522e51f22c29e2b662d7507eaea299722b6524a58b48fd50492a52584b4a522e4299611fa1065a8a58574ac942949614944b1410495292347d10607aa8249529106508f6bb90e0285212c48f17216d32416d214a118a468ba962948a48468ba96211a28cb697f5dd291f45bc524ac98a4c54f0b4ada2eabe96f0acb3a2ea9896f4f40bbaba5a59d4a4b79613f5411412b252433aac8448b4a7a5648f282b78a09592e4276588e12825644551f18ab096aa384585c84694d4a41724a48d13e45aba2ca1470b2ad2b791e2e53d1612922b69ea3a5a82d294b7e064a529daee5442c2a5b0610e63c18b5dd5952d6f49507)
(br 112
(k 7 11 0x21c9d25206d21e43b0e2c24a5471410a0ad27da6e1592743152904692611a318fb11eb09290fb1167284194a43b0e14b1625849494e53d470611f69b9462a2087474a6ad211a21d5d0a4afa1bf5a4a3a522d2524b78478c55851d0a531e08d23d9d1292d298a7a5385851d2d507)
(br 133
(k 7 12 0x504a79020c53c408e21d3715d51c7d06dd7521c51cf129cb11472945684f427a43b0e5dd6b0b497a4a4052ad27885a56d4a48761c2ba78a8e16253d37534c10a783f1612525bc8761cbb89482d559252588ac9921952946495954418a528bba52058a9e418a107e5dc43b163145094629e3db7618753419d2c56f564c797764d694dd25)
(br 94
(k 9 14 0xf63c42c43e8fb03191910e5894ec381e25894e53d4714129e3ed37041a7a13d29cf111e14f3c414643b0e2523c4ae94f51c252ae8fb4dd4d05953d22a5389b9773ed613044dc3244dc8f67422454a6207894631844851d5d464a093121c505372d427e16323c78a9a12a2e57721c0f6b494d0bb97b24c2d258dbb60cb7a829b9f60f10e60dda8ec391e418a31312fa574a68e20e2648b93c4464a88ce91f4741cc47a82b08a693b1614fc23d474a49314f2a22822e59511f58447a3e5891d4fca7835a822522e53161c948731729f93b28228d7708f08f47c172b4a62a38c61515bc9f82ea5a4fb5040f1504fb262aeaee53c2522248f262a38f6539fa13a2b252c20d8b4a44a4b0893051ade0b5a82c582c53f3ed610a694b23c518504589265bd6d4a48761c1af1ec51ade58464c51b1607b3ec1f63d8a32740f65ed4b27650428d8b4a4a75dc0fb3f48713e33a1612b2bb9f63d8438930bb9596747d8f6c98498418ce28c2825dd691467d92a12907b60d9307b13e339360650504fd20c5a96921c6b0b190e63caf92647a6e9284f4b7ad220c29a7888f2de1655a4305594f4106b297529a94aba0478a315d51ca5ade418a382c59d4f48e8c395d29651d3118c14d27651d291f42d6c7947296478ac8b7aba988f6538988988875a4b51691374ec0875bd3d3162d228d375644a44dcb0ad258d4d16f08f5854b49507)
(k 9 13 0x4a42d643b0e0aeaea9496151c9b85058b1f647c2524982c2b48fb5ac8761c4a4b0a8e1f69b95aa689f96f0f162cb0a7e56cb79415ac2d21ec7d15d3ec4642eaaea529f83ecb78a11ed415dc544a78b098b252a685856b504474a08b914d2ba5052961c0bfaba9491d4fc1613ec508f6a0aee538a7822d2902155d6743f5fc0b6a524594216d5742d2cea8253c7d1ed4705ddbb4a4ba94d5747d0ba8fa0ae8fabb93b6754115d2ca3065bd413ec057574a6b2a1955dd2964d373f45bcb58b49292c22ba1611ed3f64c1ed6b5dc2522743f18b16f1163ed6b21c2b8a59611595bca78f62fe2fe7e97b0a627e5056b61c19326c359fa1fa7e504a5852cf10bd8fa2852913b06553f2ba9d9fab08f6bb94e1692babb94f1775ec276ae9512b22c6564fb0ae9fa5ecb487e2ba584acaee094a765355d29e544ac8b09955a47b64d37494524b784a49f14e13e35b3a2ee5bc2b29294d4dca11294c40fe56cf12521ac5a8a59374945347889d0948fa62c8e93129c2fe58d4d0bbad29da4a31936094a9a564a4b0656cb789b856d9528e535295744a42740b2a393b292292b58b2aba94b3a2ea544b789496f5753129c2a2a694b2de2b2534a8a6e1694eca894b2de15d2b25459d4dc7d05bd5d2a29b94b285251ed07)))))
(k 9 13 0x928f60929075dca38f6ac84947d1593ec4e492a0e51ca30a39162d22eeaca4a05f55926eb49292342be4ed6f2522b253d3722c5645249c91a2be7e96a8884b89ba4a5e96212157421d2527e52d250873f5290fd1754956139e5bc4446084588705bcc553d213f5470909fa534494a686ad5d4846a4574a15d4fd159495770ca8b157492af6dda6e05bc7b544a6a6e2c22c27ea8e26e13a0f6bbaba2d4574469829ba4a51d590c10bca8e53cb18bb82e57551c4d4949474dd5d3f4b164c484534a592e18b25d770948909722987b0948ee22c358132909fa3187b5bd475fcc910705745aa0e9aa961774e4a690705a94d22a7988385394f1514dd8f1495dc29e5754d22a09d2345a85347924d1d51ca30a707911aa382eeae94e51cf30b49295342345aa3a888ae83caa21265aa0e4ab060bcada5748b02c4469463189c94d1ec1e43988b0ae9155dc7b3cca70631772de3d8b511683a960bd96923458a8e053aee4dca34e42de15c2724e8a5a2abb94e22a5342d4b151cf305a53753409d284beaee51d1544405bc7b11aae93a4e4a741d59314e1))))
(k 9 16 0xac95d5bc8f05756f2c65848f4f4b5023a5748727ab791e16160ca6aca7e811e4389929ace8b914b29ac5a2a1624f4162b195127a4b8b50a3aa24fca311d1063c4182ac8e613d2722a951078ab24f4c113ac984554b1254fc1ea4548316abc87e93909d5351f28c8711f09c8c124aac89ca7a1624f46769c264608928b52344b8d6a584e8c108d52c23a8f8ce4a8b10f14f57f09f83489fa824747313ab089e9393c41823584e90a949463784e9390c14a47884a48315125c3047e91d3c5790a693928c4e5771395645bd1d47c146a59591292749c89485354b2145649d4fcc51ec5947d89e96903d85d57f5754727e9485d4f127e14f3c421c9d56454824d3f17551d2928d4d13f1472ee16aa0ad217551ca6941262788b909faea5940b492650a7ea08a397f0ce0ce16d69cc5a7e49851d930508651549f94643b0e949fa04fc7b5dc5dc873ec296c58a127420c534ae8bfa965085fc43a960a124d3f62d29494cd04755111aa68a59772b292806962d2522a4f4d1125034a4a40a7eb08534a33c422a8885c839b0224a2e53f584789260b79064e8f11611e23393e0a8a7a45454414652c830ca4ea4ab78a8851cb789d2a27d979604314bc91f3441f69e8cd0fb4953f584146a69e23d9b25e813f3649d2525e8a382b23c8de4e88f27e2ba9498a19a14710e1ec08521d870f64799a3656108c99a4e95a1773148a8bd0a698a05723d1552c9ea7213d16f474bd023d5d2d433a5a9394f42f45a93d454d1444e1))))))))))
(vacT 119)))))
(vacT 145)),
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
(up
(br 135
(br 117
(k 9 17 0x33462b4a5d48a8534c498a1a2a8a4a19a2ba2a26f4a0aca5d4ed15d2ca8a8628648549daa8a4ac583645498b5446ca7e335252ba4848a8484ed22a3343348a95d24262a9a1512a53d282ca88a92519aac83b44948a9655852f1511965943165b5892ca92a96574ac864cbf8549514945452f62c658a8aea9e824a395892a4ba8b19a7054a5e62431297b16729932eab68b2975296a8a82b782da5d5514442545758b05696a5d462ada9c8a081da50465a965656d2ba9c9ea12f5442fabc9594e5150b18a090a888a08ed186568504bd1ea65856476a720b63d45eca8ac69791a22215118688b2a0772b4ed0cb504a94f44bc619410ac90a14169d4b23419c658b0963192978b08c1048a823054b2355108508d1dab081dab0b16a88658af282a595214b29429d3f315252e432a0c34c458af214629c58aba628189534c54c40c92ea65adaa081866244caf25754d18d56411ab6a829c9ea29a146a08c12a22ba11a29c2a2574c528d6d4e4ed0688a95ec654baabe13916a5d56d0a697aa894608d152d89820c32ba5058515d32a29d7515d32a564a096a11a57c589ea65a7a0ed31a16328452a9ac485c8c928229a1a7196428a3504a90852ba634304658a352c8d5b4312b094b09fada31214ac6ac6a698a19214d634a594a254172284528a94bc30c9798225e2a430666d95302b08b698152ca33b551494f113d076a7a27a504cb584504504a71861692f21e4e50e111a6c8a90d9585950791b22a429c854c42d2ca89f84fd953158913f38430666d5954427e538a10a71da30cc55b4a30a896d5e40c32a56d3b4c102949f94eca85b5752d2312a8af21c214662878962ae85a4a91e20a95b4a882a4a5132c49caa0996a6818b625513b460565023561654528295692c662817629589336b49635b45645b5b92c2a8a9a16927eb09630e5042b7632cc9ad2b6862ca3051b16565b9545414950d)
(br 122
(br 106
(k 8 13 0x13228411a2847914c4889505799634cab069ad606298b4e410a50a82b595e3589e9410e12ba9c885aea14227262866cc4b3e62d5d4e4e12bc9f94614a27215d4e4e12bc5349c8a0ad652cc30af0af3844e4c532c2542854d0af564e11a69c921078a1634d3d09c92f384b18d35045f22c15d315391590af534a08531463582bcb191a42c2ba9c98a6592e2d20cd2354b27e1695ec2c66c862c5790a669a61b270a824841266185a4ac9a25782423359930c2d2b6ac62bc8d0788c1564ba89295d5a50b0b315d6b430c458b365cd34f462c30c57ada15e15e3c8264c315eac82bc458d615d1e4cb966c59a61a118d11628d8b57430c568a318b2bd6d3853919c0aeab20bb3859f4e4494699750b31562e55d4f416b664790bb2554117c2b292878975504908b58a09e248434cb68314b589522c35b3e9c8ae24a4f4a08698e108b5b41c22356b67d392acaf034cd95041e23056d0af34d2558c77)
(k 9 12 0xa32daa093d0b1a82978564be9ca1593956d4942da574e11822d61c2ae8b30c129d8b05e4e116531676a722be92a9615d0c13b53916d1a6196af842ce509934d594945d411acaab297a7a10b5d4214569ca365634bc5f456ac67282bca59cab6869cb58ce69a4a1c20ad19c598a762d395042b4668b18d345460856452b862f6b59caa695613d32c4f4908365755052f10b11a06690aa0819d4117a9e9a692827a4cab208d32ce105a932768304c304fcb53846990ed38c48282698e126450485574a583855d0d321460ab2c5a725c8a693903053956426465a9a618ac94d4bc27e62d250c3061ab29c8a693f1754f52f26418f2bc9cbb627a52c9cb6665834e59a8214aa09894e461859a9a518146579922f461996b68fe1795d4b18ba94d0a6932ca95d4f42ea5383c8b117ab1aea1622f54d32c1754f4beac65352f5050b0b495f2da6245a4a35342c6a093f066559302ca8564ccac6a0a7a978146ac8bda9ab582bc51adaa0a722964fc9c8a598131a27e505693324e56d4948d05e45d4b19925754d4c415d2bc28cc353539314f1))
(br 112
(k 9 14 0x2e5514bc1562e5a515f2d45446198a9c85acd51561593542b46aa5ea08544a5956989ca1962d63555125e25e0ad3342b454ac2b480a95b5634bce50c59aaa8a828685b52f0991422e4d519f0b9077354af086a5e43ad601325395e868508a72ac5ca5e19f5e4b19aaca8654bcac22dab583161955a5b50d12f24090a14e63ada0a76542bcc5ad66ea5ea885b54b2a22da18b15ed6aa231a3744bc5c8d56942e487564bead60c50af1426aadabca728a8544af1865045056102525e45c986be810ebe95a2d5293948ab12a58c48c49720dd62d610a118916a72a529fa220b18b5146c4a525f42bc0bc8f2578b12c6ac85796d2c6948ee9f8615293125642bc2bc5c90a2c463b1630622c518832de69460d63585413542d4624991461560833443e8c528c2ac2bc51b164a815e35883116c588a30657d7935457c0ab34cad18e2e414e9f96a3158b3b53957414635463942314658395791513b4659415a4a593915acf8be0a3284538ad1ca4389c8cd18a15a314e530c2842d2bf92f314b58669150b4a2a5450d29c5440ad1b53919a6a8e530c1429c854485434354cd0d515a72a8257819686aa21421326aa2a18d34a9f861aa218d30a2bcd54e56b0434a71cab48204a71428a8e52d257a7e1aaa8b2a0dd22a638e50518e53352903958918651a1a0af2c417c58831d5f342618254c2a5239e2c463a1a579420852e69c9ba6aabaac8728064946639292bccd17918d34232aa0a5272aba06e95e63a720c337430cc4979435514c43543952910d18d15a31465a5219a2a46182b4cd4a46c90d10d454a765431c6a8284d5095585ad0624773553f0cd196162728684c2989284d54a55d01ca56a526192f3b414e428e50caaf660cc48c998f306579aa1262bc39454a1a0af65472a520cd19c3b9565686c8e532d4158d4d)
(br 118
(k 8 13 0x332a59b52825741aa1aaa094b5745f0518d620c5d4c767c52c52ca6b6a11a2eaa0b3e574870d109116a395c312f0cc8c14e58b57cbd83125acd335416abaa72a083c5250494a962cbaa82366172c58c54bc12562c2f575504638ab1aac58c508d344538c528cf15ac1aac5aca9caa21aa0bcabee187d58973d8b2fedd9970a8a221722be54a4a14a182928d54e5a719c152314bca220e56243c4439525e525065d7d2ca66d9916534ea89754e4a352c0f13125497952c6f460a7221a1e4694549793c5511390bb0f2bc8c28a50f119a62a52baa9a618a5925078b124bcaeaa2161304978d54f42b4ba8d550412aa682d4ad1aaa08494baa963558b2ba3c4baa820a94a54d1750ba8d66084697529a34cd56ec670be92952c2a43c460a52a6afe18e3c4c48312c5aa23c4baa82152a6a5e6189780ce618a0a5e548b9444129534c325e608156698ce31cd533563)
(br 114
(k 9 15 0xb594d12f29a9f86cd4d57c3c486aa215d4fc196ae82c55d2d2545255342ccb59255048d0509aa698ca812e65a4aa593d0b30ba92e658be9753121964ba5ea0814da70658bf6249708898a152658aea68234888a9624be8654b5a5ea885ac548795e414a8697d0f2b48a596914ac4a9a1750f2bc8a58a58ad0a5a4a6894631665d2f1630f25bca5996b485fa965a4b796b3126581f4ab44456952a086252514d17a304f10658ad5042a4a52ac0ad146cb8a08f20a315e488ad12e688a55a4d54f56d0b7a4a3741968596d1a72d6359891a6a689788695d2640b31fc69956888be96f17a928469aa15d444928a32c5410a8932354ae94d0a31322c42cc55a1634d254f55930c10a3f8830d321c29a504a905353d30c28cc985695e52d4106a94132acb8a08bd4fca6a4ab4ada08516292821d6b4fc24a5ac35451aba61a9a05bd5d4449792521458a82ac99a17a05bd415b4a88a55d4cb02a56d05a4a95b419cd32ad4144432a5ad510c599b5a45bcbd91a169152b697558d414bc2a22ba5ac8d5645e4a08a56241862bcad0625b158ca906195a6984596309730cc54a45745749495e5ac528ba95108915221cad08d304624cb30d0d53531)
(k 9 13 0x28229caf0ae94d4a4a09aa30466ca58a692935452c2153f2eaa0a4a0dd18929414eb594b3154d0a0aa252c11662a9a928468a516a0bd5345292529cc105a9754f4a885a9255042ea2d65e4a5b7a544c5534cb01ac5e57d08d6252552c29646a820a58d6af8d998b574a09514f45d42a2598c507932dbd045881314508671ad4d354c305c45c5293152515d24a2cca09aa3042941aac48c486b624d50c54a52552c33a6896d2346545296d2a52550416a12eba99630423434450a5ecaaa26a8b6834541545254f442c6281666a9b23c8484d5182494a50c106b65446942314d50d505091629c1e497314cb4a54d30c175504a88ba8b532c60a7a0855040d89c15a5415b4a891a27e294c5494b958c0b113228caf4e45b4af8374c2a42578b3235390c495e0af5ad5119aa09aa2ccaf18615ebd86b58b3526cc712bd5f03c96330d0b0951861465a8d54e42d42c618685afe6a82c6bd91a1b358d0b0d11862e5514bd95016ab1a160cd9aa578b95452f5053d0a095f4bca8a1a0cb10a868a50b991a5acae9ba17b234a88af951574bc9aa01acdd264a51963040d6508cb1660dd142ae9791c4654558a12c23745991a6a9861465ac1866aaba66a9aac86595916b25e3050d1290b55040b558c5d458c855ec54a825452f1820dd16aaca729e82ea58cbd90aa082bca31826686195d17514a304a708532d0d0c6aa209915215262485544aeb2a16b4e4c4aea6e85d4a31825e4c489485196b14ecd9791796245e52f2bc33e6152958c14a458a71a125263454979129624cb30cc553531))))))
(br 143
(br 156
(br 122
(k 9 14 0xe11653b40af33e6e8374af5b56b05a9a6aeab25042f6df95e978a31a625c15a769411a22821c26895e39eb58ce0d31463389723c5743646098653b162823b416a46823c76a965658b5942b2cf869d4b17b2d2ac83846d564769652045e91e2820d315ea0ab235b163120c591e5a9c2565995b4189265591da1a62dc8caca16e0ad1e44a9a6a0aba5c81566988f146338146628d314c97069ab22125d59f17c5d4364bdb6a16e14d244d31b2c5ac60d914627823ca31b24b986185564102468b728c12a2e48d18a3685d4dd2da11a314ae8b728c374ae8c4ada48b321a211a5184a8a30f22346d06992223225c6d14635b16579aa1792ba0cf95e5182bd6d52d893541822bd8d2f667c5a83145e9aa18a2f48d4241a66aabaac8578438848e515e5191aa09e20bda124698d030cd3634b518b16ea082d4d318956c6ccc0abe50575014215ea09c2cf8da11e316698b7070a8215e68b120d162d5f5a40b73841acd52bc282c59a64881cab48a1314a353416a2bd6b0569c22dc870d315933e5a45a91e0911645e467cbda82369aa3c837eac91a50408d322ada125e42bccf97b2eaa09aa3b4a35b529)
(br 138
(k 7 13 0x6a8b905acab374fb56431c15128cbd9aa72a1217d06a956a68be98d0b4956a6b7ec585a54d58c1aab18638b51aab6af217d5844c88f2d4498911760da578578b50af0af1dcb3234d50b697d1baac98e848a8806b374d50af10e46b1a15e31c21ccf96a6956d564be867d6d19f31a5f58b5356b3843441a2a695925c424bcb3e2ca5f4ac88f5845941dc53afa312a89592e41594248f17a2b25445d54d264534ad31ceb)
(k 9 16 0xc30c517b58c31c519660b3234698d28b32c60f22c4af315093c418a2d45997b2bcf300a32542345898a2d4f114131c1f45a8bd8a316a31cb32c66a95eac8a08bd18a18a6384c8244af15a3c8bf0bd91a122629466aa122d6618424619321866a82bd592ad653743120a311e32c62a96be85b8c51465ea5214b5f4d51d64c4282a582345b9460af34cb50af5ec23425c578ee6182945688d1b45085b8772d4e135408d67c5a8af5f42c5413c56d16d19f15e09762c2f8c31892825f59f0505292bccfaf651a1211a75931574e505cb125e41523154b28275830d5f2fa146c48af878b12ad85858b5050915f1523142c25486a88f18e698619b318e62cc52be8493159439e28c314c498f28d990c498a31d311c218a31cc367c31c69cccb3e43865ac6ad93f04695a354624cd8cd89733ebeafe156156be8538ab3c46a9961863ac1aa849991cabe875aca1022a462b1251a96b6818a5c97d58c0b33556d0c734caf8c49632ca30cbe98a848c19654c41e2312594c52f64695f3ad5d3b4394b18344bab1218a08d624eb0bb2f25ac459c272858cc51c276b3e0e530c2c65d45e4e5624394ba9633b4eb25c2dc1a6488d91466e834cc316505192e618e162ced2ac5ac344eb1f618a015e3b95620c85264e11a628cdd05e8a55b416d1e4a90ba8f2629d61631822ca3c98a9885f563384ed31c1525d431d630c51a6729860344850da5798a0c31a2674bcad2729c2948c68cfaba122364638488d312e2bc6086d14619f234e55b4ac9862fa3ec6356b04695e15e4886198eb685781ac4a8832bc911b231d8b036463986d88fb58ce13554d)))
(br 166
(br 168
(k 8 13 0xd919cad057922364b738422a374628c48c323c2ec8508e9a2334b59412dce11930d14bc1e441b4e62c6495a15d474c16f4152314568c147426456a2ac49d66380d11f65758b2f28a9d6312b182a5690624d11524b8c498e7585e8cd18a79a3ab080d162c579468e8519ca1962dc30cd908731ce11931593cc64cc595928c3262c2c594615d282c59792b4344ae9793046b062cc79795a4c108eaf2504a9175365bd0689412a46c864c694d9574d894162cb1959624eb43447458cd90af15d15e518d919a15e048b86c5aba345593cc72831d6315e5e46c830cd931a4683447298570c5e45ad593126398d06392a1c3326bcb6658c2ecc336591384d5)
(br 174
(k 8 12 0x6c80d92f2cf8146c5ad257a1aa793139421a18a34cd52bc0a33548c8b4a1a57a9e028d59314d51b28e894a627980d3196bea5261860a9e04c92269a627684659f1a622a2c64892e0a32d26685b9221b25a4ad19c1ba8c9460d319cb594e2dc1226996923d8b2ac2446c86c86c96ec881b2698af62541354f518b0aca1a235c308d0a118ec48c4afa08d162869a518231d590c70c48c11a4ac91d435691926286283153f1bd5f48f062982334c7464eb)
(k 9 15 0xbc9aa3946386a86a9ca31caf23a334464c49791b27a8869791192f2639d615a3045b8c72c235410a254e143418e3d4769820dd31c344f52ac6ab16584d90ca8ed335296341b20d9385b14340f26542dd9108f10b2dd7d2441a642c5bb7223463cdfafac6a52728638cab165f41d63b5894346c47d9950cd31d295d4152be8c918d0869b2708628e13ac1b2c49a2ca8d297d1a55854f1f68aac6015275ada0a16246c9793850d0488a33d52901d654b1286b4a7281c2a7979354384335611ea19a19a28cd9355190316708f55ac7699a0b19a2469ca94b1a01e446922364e15843946c8cf8b73850d14f2f239453cd9067d59244c48d9384d54541824747a88e8af232c68cd0c495e232a79460334ab1468ca9e6c9aa3ac050952654eb23ac4a1a2820ed67c5199a94aea9f81ea8a8e56241ea3558b2c63841eac6862c63a324a57530db104543551967cf50d55b579069ca31d6ba8365a5395411310639524a575034c708c5afac6a52729daa588c82ac30d292b4608518b7364f507a83d453b16a79a61ea689e608e94119c6184a94e668163254672acd909f90e12a1a28a8cd2bc22ac491d1f6b196e10a62c4550d0af18ade83128aac2316638548c332a3650d58d2f0344a7ac68a9967082a5bd312189454970ca94f4549f9630624972a4668c123d610a7941214464af95a23a6098e0952b411a6894f186628344468c1314504146c599353cba952c48628628e12a423462982b68c1abe869d63123160d370c970c48d378d9f504504618d8941189186ca8e088597928d9f3d40cb30db132ab1a520e1946c58ca8a558c18a234c31a22daa09d60a564c6a430451b42c5a9e29e344478c316e08d344a08c332c092a09a533a5e4ad3850d39569)))
(br 160
(k 9 14 0x2daa7872818967d093950b08490e5baba2caa880a333e3acbd15d2d51d3c40bd5b4f1252728ed5d40c4b626956d2caa785ec6448539429e62ce55955108483cada578c30af1b11b231d8b5441ea5796eae83d472a325eca319a3642f6b69ca2f618e479a6a58b718919334e23d090d0af6849891b46c9ea0f52bcb757417a32a69cc4aba788ae884ada72aa2ba9aa1693847881c2c4ad25d4ae8b516e8e8ed0768e152c0ad62c579a62dc8eaba6aac214f21218e30a654cd1527082b44b8af62ce54345ec488c58e51d6b2aa29782bcb506559334c62caf53c668549d62fa7a9750cc91a185624312c5aea0eb5ed612a51d06242f466aea788c58970792bcd54740bd564af17b3ac2f6669aa0cd5ec75aca86aa21852ca5d44346e8365934758953c5643654f34c5b864cf12d2b680bd3c5750a31b26aa3a0af28c75a1aa8a7e06694629c7ab9e2a22dcbd8668b90712446c8244b93d5cf19c70c2e47a8964b8464699b205c8b522cd30b91ea8c8ae1a64b88767c1c35acb099d19d6ed7b1c364c0b33c45c8d55ecc48e199334c8cb3e2d24c433a5adc3376ac8f562caf1932f621aa882e4f5464eb574f3)
(k 9 16 0x57c625632ea1c54555902bc51a9e6a82ec668af1b4204c492216d204c498e708234c8a127282b46889931c624324ad1325c9d61aa31c579a56ccc59710c91ba18e628628ad69589062cab1aa488558d5364b913230c4284489531ac48429b263b2a7082ea25cd915e5c819c57a9e6a9e63165e4d399b32a1090ad5e4a90ad1a26298e758264344b8af21325c509038899424bcb1a2f2345a52946346ccbd8af2be66d793545e4b88c49713ec70cc9a9eba82e4950b919a2f46c90a0975ec6c9aa15e13228c95235953c51d5441bb3d46257518b5a52f062462a3a34d693ccb580294a93c5893cc15ebd98b1860788c76dd8b53c32a789995e52f47472aa29881b264478b1231294aba18923a30d5103155d424b1a520574f15451d0f11ca988574e51da94996ba80c32d4bd9635d4ed0eb45416a6a830a54996a78ae8c73ac6d4245890afb6a63cc4a9e574f116516a31433263425d8157c7099618a5ecd53b51d5854b0294848b91b2a78c69c23ad8903559353c5780cd15e51b26a79e633675aca1c21d62bcf3564624b286a8f328c0b5654bc98d38419f31a6a9c23656b0c69a516a31a6a9c2b0815ec4a1a5842f2578b5a9e2d4d53cd594545840cf98d38515564d54640873c551191312191574464b68933c5592a26a82d22e4c516ec48ae8b919529eb8864ca315d29e43b12a88322695b357434a62a9eac9e68e818d5ac799eaac83850d5841aaac8488e51da848768f33355d4a53f))))
(br 151
(br 168
(br 120
(k 9 16 0x29d0917b1d6312a7a820c528265466b1631261432a5c4c49863354158c39437462b121aa7dab218a312372bd98b30c3ad7918930a65430cbdaf276a62a68654c31725c4364618b95040c131cd50991a2304e508d0a0b0a12a345952f428c20cc73545ace52bc5c86a85e8bd9aab58c2a820fb214186509aaca99aac8a085c85caea3444a97a2ea32a4a9da7581baa6b2a32a76a629e82e253ad23646483b46698e364b49862d2624334d92e42c633436ae19a735eb898963414658cc317276a9e02a4816554d19a2f22a4372c185cb1658c2a5810b912aca92e1721722a59530c0552a5950de98d18e54b020f3754ba9bd2e5893b423c508479da33462462b1a0c5624335711921936554d3cca53ac29c2bc8d05c59d234c91aa84a4a17a3345d8ac9821422549715e31614ab18688952bd7b199494ce94a33a5e8951952f2988654ba972c4ad214a182624a13ac0a73045e8a5694312928d15341a2578eb5e417a9889721ca31791a219a14e52a4a6c811e3e8a12f44c866a4a1721961325c97a42817ac89ba2e4a504c972146648634758bb264872547f02f59d1ba0a32f6304d106d29db52941b46c8bc9a525c28457b8a2d2609aa06cb5a664a70973124a8528528af3ac6c9a29284a8bc94f2f5751c429e312848848609a2d294a1722f42c631a4393228c95654264848c499219a3048484a992758e299d32a695690c31826258d4948d06e9a22c231cc686e93126451865d891977546c8c494d262364692159519531a30c06d694d11722858914a12e6346f431d8d624954942545348501f54f32a424bd14a254690990951da508cb3ad752a51d)
(br 106
(k 9 15 0x11a6194f18b09730c5c90929e6c85b44b9865645a54f05656d31aa78b59413348506698d20c634971692dc0fa1b25e84195a5bb221326756931a2bc4ca4a056902c58af5b449414625c57b16b698d564a0862c57ada634ceaca46a12728a788d109172179294234c8a122e54f02fc8521231ca518a2856325c23a489391720dca42c888d424ad0c50b1a720972deb2a1246986768284c712e304c88284468ce05c8ad1668491ac58be071193494bcab224a2651d079097242d2941179242c88654b29664848d424af03b95e364518c70469b515a578d918ec98ba9851851c4474cb8d1376bcb6ea79e60a123c28c35a9a3349e8a12bca784f59529a2f66340f2374af62c6b78415e58c848fb5ec1933365794631d796d458c9e8558991428e9b22b8458a315e5b831a578af9869e853d691428a86c8c6b4a3322b430c955a450a3ae28a084298d0c58af21541534254b0828c579226ea7a057a125996329a8a91a0bca9aa084882b49125418353c84b5a36815e2b46b0c730c913451d0489a2374508b905190a408c70b96d515644e1)
(br 92
(k 8 13 0x2f646aca8e92504697947492846a9e6c8c53cc05690a365954741695b4852c209520c5d98e8a9c21b1614ca97519a0b4952528c91754f45a43164b8c75045c4c92b42bc568d9324ba89532a848f362c654cdac24b81fda70a162c2b23691a338c72f41925b8364a115a58c6718e66a4a33225c4f449484899235e10ad10918ed68cd19b5b4c90e1063a4aacad217a594b6b228a9d60c5941664c4a4a1413224b82b54131246aca1312dab28b1a4a16d6e4c50cd165424325611fdb110904698923ca9064aca5d4991c31793063256f0c18b65e464a7e3b82a8cd2be2f258da71952ea182dc941322c5856ac2338d397531618a5d5b908d18b2a4f30bab16848c8ac24b9d607f12e324654c2ac6258316b2a8204bb4eba9855e45b563192758ba8478ad182dc85b5092caa0986bd8628314c12222b4ba8f22ca614ba83f8e11e591023cc315a3c83f92ea08c931ced)
(br 99
(k 9 15 0x928c918a19a3046289286196f33462942478264bd19a3046045e8cd0cd17a304712b4688608ba95a2f4c520c344668688b185db6aa08c3374504254c306194e186518c49326ea7a06e8a10a15a42cc618f24ab2a10612a5c4791a262a3a085344322d6b8604c992284b311e20c53bee14e6445194a14a13210a558ca132214c908512a264dd6d429c5345399208310e68862d9d5ac539bac4a2a7083acbd0b311e668a50eb14a214d10528cd1929283c8a1474a907908e8f24188e96911d1e4d1314f30992126442b5410991a2304c88b616628c538759092b462cb79634c44246081c56530220499282c4b4a07598a4c9091462f4608a7264595090c5145a53222a4344294a9212a092e0832b41c25d466a9e5384185d96b21c495632ccc90ad0a516b73ce18b590e0991524987f58c619662d60ad2ed4f0ad30c770ba8a553c6194e6e8528a914630c254b28a93441464b8a50a34c4c50428c51a45948714a0e2315ad0c310628c812b4386a785d57b11d69c19d8b30ca71e4ed)
(br 85
(k 8 13 0xcd06c8851861655ec19d8b2bd590669b2a78578ad09930c15266b168e9ba0a314133462b160af2442a4950d2819cd9146ca985254cd4f415231230c569221992bcb096331642b2a15e334c54742d629d8b0b4b16408bd96910a16964caf14f2f6192c5946da8688a314e152b18374d12bd89454e10b29ba634374c6b6e25cb683758931a5b4bd986282578625111255644f54158c1b2b185b459af661ade14a6e98d53cac8b22a45699a28253cb59c24c461831a70b22598408cd1412d6709312dc2bc358d92622b89762ce5)
(k 9 15 0x30c37431633a648a91bab29da84831619a425c3594ed24a4554f06ca7a3122d2ca94d454e10c90c88c960c1a2e7b16b28c58950ca8f262a9a12a9e853d8333632266cd3b2a306b183b4ad18a18a9f84b8c92ca68b169285e8594ca97a568e118a29a5945e9a28a9d61631d630cba8c98a11b1234af50462c654c59d634a5d44c484b2ab69da1da3746c876941294694798dd0911b24a85790aca8504eb5d45642b22ca8272a7a0cd18618b56509394798ed3beca879b2669ccb862b0619a6948d32216e32428c439e617a325096742da655831832e2624cab2611621c518b762dc73ad250ac9633945ecb185385b966848519a25e4e10f30e117ab08568bd424eb4541866e8ac93105791a849ca2120c94c42f461a12c59da306076b2ebd8deb26eb8de96d2c211a84b860b760c60d09316df9d6b2ade13d0ca8a91fd1d0c495231466a2a708970ad19a08d3347144698a3f83152519a9f82646548d47432aa68848991528e98a4b9d61d64246188492e644214d2825cbb1824c991212328186b2b861c32b47f12e189604929656948d3b40518b362c61b2a2c662a3a10962d151412c6070b16a08c5986dc816e45b160bd2da5958b186c882ccb29c362c62cc32350939464cc18d3b7e0c12642b4c49522622b420c4696684b160c59c35b50930ced06fd211526890916d334f30c50cd1da3cc508548a514284b260a319a5682a4568b71e45085191a628a608eb4e70d7b316618b28e50474a966d090cd18a0ed62c8e952264f36fceb5bc8f))))))
(br 166
(br 177
(k 9 16 0xc59892f622a2d232525314334608c505898a4b845460b12282bd8bd88a8c1625bb1156cd6123c314142608d118a478344c520cc70c886a895694d906299505399a314c7141186364689aac5863a1a3066ccdbb2a6d49514129e344d518ab0ad218b354156628d5344355414e410a6482acb15a41523645794eca8b08c5ad2a7a2a7086084e4668c10928c314ed68d13658b2ac1916c4a0a72634d53d408d3ac7a8c6b124b89c89717b34eb986dc578d66183d5a1125635891311b226436422c5a52515e4298d2dc4c44c48f15e4b8c362cab18d16942c634b49c21c2504928d92dcd5070861af6c49590c33642f65786899138569434e5029cf50c492e61b62312564b4b2a19534a32a6959d60c354d2995685410a72821ca688c282bc619ca2958d0c290a26272b42c49520f519aa08d106c9892fa62db70f525d4f0688ce195564548d96f411625c5088f35521018e529326e8f51cac49868581e447b4263425c23c4294eca8618f505382bca76748518edf890b2a68825c578a53246398918b5a54f066ad23122958d494c53c468409718e609212646480c75f4a714a3c8dd0618a52ea539e29c98a1894e4b08cd31a7089c961031d916245f5d560c0c53c4639d633431c6089730da11211256258d2a4ed)
(k 9 17 0x5f58b3941d6bc94f5d42da768f31d607894eca8564f13440c4a1a429ba159214f13ecaf0c59da0c35b46246ca62d88988d49d61d6b28d49cf1b95ecc9b42ca838661b421b9314859c362c374624eb14ac9a9ebaa4216d23453c46879314bd84286885398ec58344a090a0f220c508d66a80f242a2a869c23ec454d4868b2a5ec1a2494c997b20cc73ac0f118a3f823c789d64bb3618d25d8b03c4eb25d8317908e8eb6259b0385b31d68eb0618a634528d162db70869835047d8c514e654cd3842a4bd84198e758548635591a153cc53c4af6f436e64c3455923a78870cc9a9e344f306295e18620cc73acc10f30a929e788186568c531c142548c53c4eb5d462c58823d7b654c684b88682ad8b2c4ca9c20c33162c5bf564759a20d51a130dc31c30b1176344af186ac8eb49410d2fa354af5b475a8231263432615e6f4b16844958d62d4f395690609d62bc5d410660862aea758e131c0e11ba68860ce1504af18530cd517b0304c53c46a9f6ac8bd817b2f4f12fa62af21e231ced4c41c2db87296d35a6457b0e537a18e4798d05a4e11e23747a95e1d63d45edbf306729a2d8831cbe9b9322bd831c8f1e27583057b4c47a8e13b43740c52bd593c46a9f61d602345b95672af65d4f51c2a0b169c87a878a3a07f0fb19cc695608f10a669161bf2d25045728ce1039470b16558282729153850d1790b698b28cc6a7224a504ca9591ca183504e15a4d50475a52446243eccaab2b49e25788a95902823ecbc90a708f35a4baa1a2d21795a51d1ea7890e09291ac6849462b16b48196d297557c2d2ca98b314f13ad3f))
(br 160
(k 9 16 0x654c181a24ab4a3553d5a49c86949e97566c2d215a3b589494664625251a55d53d2cac59d60a90c3173186549dab28312c1ad259434aca830d7b5956f435090b69ea2c216e6aaca10e5ec64a1a31638a18b2cd895bc62c579aa216195424e11e610e42ce543466c08542cf11e616a75b321c22c4638b93847996a3c4af0e29620af2dc8590a72a7a03359918e2bcb73ac7987598b32642c2c45796e72a4ab48312c58d539433262cb490e0e55b4af43415ec9aca9f85ecb49a562c3546381d62bd7b2343ac5796e72aca0b72dab29ea9cab20dcb2e70d0d0869b55b4c4b26a7862ceb0cd17a39463a7a2e25e435a6c8849b95bc6aaea5f4f51a102659921237ecc932425831092dd7d2f27a8728729521cac184c82a456b4272b2a5e50d1612b22bc564d90be9aa654d29e2085695690b48cd1b2758be9ca5b83957d18334236272ad2332ba9529eaf62123c42b45f4769529284245297b3b418b36ed69ea5baea3060e55f40b512af89e2ca95286b1219618e16a4c8cb65417230c265a52d417a5c8cd65417a5c8cd5d53d056afa5a412e61a4a04bb1661a7a7282acbe9ca0f125c6685d4be9ca0975d4be9e255af60dd1e2be864c3c571664be8b94f466429cf10b78ee6eaea5a865452852b5aba9b27aa162d231c161694d919d2e25ec2b46a96160d694f4e118b1a75d4326b4a7a109434e1062cb54240bd424668b52f62e5a7152ba9da1a72d42ea758568b72e42de7591e355091a73069c9ea2123121892a49c857ad2c59561a52a46850918b0af60cc9ad2868579392126a85d4342c48c36c4a90f38d398b17a98b623165d464c8f3ad095bce55b563)
(br 167
(k 8 13 0x1972a4b08c52da64c03b59957dc3326b28424ed19915e78a1a5b4474b08624ed1d6548dc98ac58768f55ad650c5aca2ca628b2abe5b5c30c564d754841cabe97505d4ca9e23551d0f14941fc4b85e45f0ee458c3435b709717d0758e525def5f5a531418d455593842b28a8695093328e8425a54955f1b30929cacb8cb9b3216be8454e1216ac84348eb2ec4b6ec58c48b68312798e531470b66acb26b48859893261da624314314f11da928e10ca9c21c230a684f16251d5845d4b89a10f11d61ba3958911d04b9567aae2d38364e11eac1a625b563)
(br 159
(k 9 17 0x4248eb661e23658b5a41da8e875b1262c0d11f6ccb16b883ec92b16b4a7a0fb4f42d25c8d55b40d9aca5b5992bcc698b4242ca5c8c59aa7a808d594f52e4eb4e43b434e6cc6ccaf06cb2ab185a4d51894546c84688f1461f61b2ca8ae2dc4e4c49691b25396ac5a7a7082bc312649e2365254241710b717a234c486c8b9385952d42d45e8c595a7d8c495f3b53d033462b2ad285688d0b932476b12929d6b08424e51e23047a8a30dd17e2ac43569146da8b4b1216a1fc8582cd091f60d2b2a8a8634c09692ccd28f54f4b53845710b25c1ca628f12be172434e11651a50ca9c2598ca98d3d53d0b5b860f571d8d4548108a9c22e416a5b46353d384d50af9e23cc634b49812d53d0d518142515384710314ca9466a8b91e21723c4b53d4bcb6a01aad9aca5a96931a849952f24b80b31725aa7a21a5acca979454e11e63c472b12578c096934a624bc86351523a848634e134a31a1c2c8a2acaac60caa7ac585ace51c23d58d2da5e4394609b309e96aaf90b13d17223c869c2358cd886ad662cbc995072b8e62c86b1a3c4b48bc8788d9a125ac5c9791dc57d6118d0409c28a969654b56d43946cc859793c47d92e05845c96a9e85a8b5b861ba4358d454e11e610916a869ca3c48eb124382e478831657c8f1992e47896aca84282158b3c4fb4f418a848689793c51d3ad59)
(k 9 14 0x355091995ac1565790918e0469aa315090af1aab59cab28c5884af61c334a6e58b6641aab5b1a1ba6341bab5b162e431a468dd355653d431a0c531225ce55f48f0bd05aada708dd31c3945b4e11ba6a82bcdd1ca1a51bac68ccada70ad68a82e4eb1ca3365b81a562d6d664708b68639023545b8992d4e12bcbdb2a5ac384384e50b71827d82c416266a162dce505cb76694dc8b78b92dceb1e692ad21995ec3d4b718e2f6694e1029cb531cc58c6ac2579c23165ece51e2b58578f10374af2ac608f12d46a9f69c82b8608ce6942d47a96e0c734a788e542c0b56e4d2b025a4e11a51aa21418e7596e19d18d354694993c50b05a98e5842c2e78dd4540b5585816e40955bd110d9585a5385950e518b3ac6381ea5a9ca85a4ab186898b0d13ac6cc75aea0af6cc60cfb2b20c162c15e5982bce15b4ac9a231618930cac9ca92b86342564385b10e106ab32305593ed7b5a432e60dc32d61db37e758f50758e11ea728c70eb1eaccb861995b43b4d2acae7b160bdbcecc83058d5ac3165a98d1a50ccb4a5a8d55ecfb5653957d3d))))))
(br 167
(br 121
(br 159
(k 9 15 0x218a887588a99a3d56f193306624668eb32e868468c5354a308d18a32e318162284c52442c4b2a4a4743198a5a82446b2a45b08e96a454848474d11da548768d519aa8811ac984346911acb86316c60ceb314a323c14229a41962142a885c85c8c611d2e466b6612522a5a858a1a5346691e5485948e8f223a5a83c89916a328a68d51ea5082c4668b56ccc99060b895923a625a718c2d431260d253c5b31acc522c5785c8c117e2bc24a789621e20c95943b486a82cb8374a69e25843acb4a1ac49520d62bc11a0ed3aca92e45683266a9223acaf1e45faa218932e152c68da05748b106579aa3c4910e1983494a69d61896cc4948eb2eb498a1e24940daa08244b491a3645955d4948a97215a2825c9ea14d18d494c9896579a63b83acb918923a312a0a125a4644ba999362634b485a46c8cd505970b48f11da3652529ac49520c48a369dbb2d66cc578519b131ac98518cd1b21aa5f851982146578e20a34340d623ca32f4106528488e25f8495bb1891d6364a51325c85195e468504b2b6a1412348118d6246c952a88ce32e16a304579723125a50d0b114a2d450492b62169495973c41612c4a6a2a16a2bc588b89652e52506eaea2ea6685c9e2a09a606ed895a4324c8aca9282d2cfa1aa683346eaea2ca84886ad20ed2e45a8dd3c5412a43068686e8cd0a923a47876972488d9ad210211d234474ed23ca354487)
(br 183
(k 8 15 0x624ba916cb9190ba92521a3486250d24ad09a61bf624b28e1aeaa885b434ccb8af6c525171342b08624b098a464494c4b2e3124348a95d0479162bc21a5748b29d2534d8b4ec49434a8e8d68870a33b434aeaa3a92b12063b12df997594b88635890d299762421234da7584464c49af32eb2a4a21231265c6c8b69654251916d34a8e8ad17a3348f0374a722d972a42fa9296505c8cd1ead39975d467c789755b4d3505d3161032e8eaea1b292a32544be8cbadaa088c86b47bd7537ea891962ccbacae1a962c231224ad3aa2c185b4d303d4668af5b4d378c0d33b5751751528e8cb9195941c360cd3b4a0c73b4b299219a1722b45790e2ca6848f3d56d4241a5344ca87971c06cb5a6e4dabc6b285b4d6a4a5958334e5d5c354593)
(br 99
(k 8 13 0x62d191a60644be868b1241a9acf84748e94ea0b2e14d315b308f0c165cafb3e14d6854134cd995f70d8b02550d34c538d98d3312a6b26b498105358b34caf823c439a610e23c29a6291920db367c5d4578d3312c9aba0d29da5950d23a0d3192b2b8617565cc58c58614b2b0662ca370c0be284538d128c2b4768bd19a41811e6694623a3348365c1da3c9a6c9a82a88284454b914a2ea34c8f0a0b4e5383383b4928d523a3b87616dbb0a888eb2e34c8f62c930b2b2e14a474c4a3223a294668c51a7544ba99723c53946141312a882b4578d517a17a5ca4a2e28a8694c4b66312634cb9656ed1d46417d30a5c4b2b4a5d4c4898af2d9816db32ca2a2595976ecc520d4b)
(k 9 17 0x2d42d49911d1720b6324a68d6334a922c64c354bf1063440c92fc20c4698aa899a3d4a314b1655441a2419462d46ccc990d11d62d6921c1413c4474c4972a5828284878a3a5186e9b2a886ccc4b1623a24a1168e9721937bcd9a1acbad2538122bc9893148cb66ae8a931a18a2fa5480cd5f4b16ccc5a9a36662ccbb12b48b58830e186c8b56cd5d07ab124956922d9908e8f55045c462d89326b482fc51b1264d5d4240cd23a4348b2a42d25894d3157508b17d2825356918257452c475692a42d2574b90dd05a8c15a4ae97532e8e9e28c82a45ab12504589a64381e224a5c8d542491049aea548564b91e2354c10c4b260ba9e258b6624a36460a961820c523278962ae9163bb3e14d24ad086954d24a1aa1aa7a91d0a314e92b42c585348b1bd4655d18b31ea8997069a821952cac1aa2604aeb2605456570c8a88eb165756101a6c59723c58105c9a61a665d095f52552c3121722be594c4ac2929310b28a32a469a82a598114d179312d986fca09a66258b17d262434624f1a82cbad205197e304d502a48b14e28d1d24a7887691d12523ab48929b25c82d269b1664d0d545b719c28c22c51818cc529c32c3b8acabe28cb6b0610608d22c658ae1a52bee1848b663bb3e1aa36634c3c51970d9357435a694c29755044398331e12521aa0b6e0d51e2518eb64d51022db30534d578d9315c1aa29adf9896dcc98538872946258162c29c24a096698eecf86581aaa6b3e458636cc146534d52822a234ca762c34c1e2b68d35359370d6904086d51d3c5c31aa1061dc1811aac48c0a4a458a315d9f1251ba1892ca629511a6538d50d50af965454b91ba2a25388720d8b52caf))))
(br 101
(k 9 16 0x78ada0f5306d299333e6a864db133e624f15b53f2fa2a28a9312420c4ada42c19752cf15451d0ed0dd16a3956f0c4b4e5acc99e231eb687f3942f51d0848c370c25cc99d676aa214a4259734e70d6f5b45e9ca1468e9520cc8b13d56342d412420b1a165451d0b196b42cf5165395315d41ba15d24428cd94742ba564d5454e11310ae9aa5bcbea962165446283f90b2acdd3942d4989410790c9ade354a305ca9675aa276a220850b49ca3b487372046ada78962b18758788d52de518728ed21d5116f1aa1e22de324b48b92343c55121c3b4548eb2fc2da574f12c53f05a8d098d32e788e562432ebe86fd9f366c4ad214169c324be8649412d4f11da3f8b498903d56923a324c49e23b47f57c2ca5045d57d3ac47465d413c4a90d50c49652e4eb0b93b40b93b58928278aa20b911e758be9ca0c79972c57d2a232e5742c4770ed29d893c4c552d250e507aac63958915d3b4312ae96918958cab0578672c45187922a10a634519ca16942c1469f963384d92426a86258d0d518a18ad98dcb8664da10624beb425e59f042ada5d4c4b26b4857d830dd1892c4eab3e1692f2e1b26ae88582a56d1e430667cc9ada1832bd892c53f0c92d21893747295224262825c58bc60ca9b5485b331a1b298b4e0ab3658342d633c54d014662b12929150c517a455512be0619aa2c6624c553435428c624488b92c4c5494296af90b2a28e9e229a0d5424a8a3a0a32d26a91d060caf6cd5d1b28a9c205aa3a23aba90952c099344608c9794b186895aa88e10a895d212518b50c3484c53b561)
(br 106
(br 181
(k 7 12 0xa68b68af0e56c415ee19b71915e4a31b21897146959131d510b50911b2418ab08d0b542c234ed1093d4a315e0b51b2789160a52fc4a8568ab3345788c8e11191a13167088e708c12123d45f8c61653947aa16518384a336215ec68505092f25698924431a3d4ba94d4647090b364670c8af262425442460962c682558d1c32b4c48c694d67c910630af2ca5d42bccc9755b4d32165a82b54d2a22125f85c8f5254d91dd3f)
(br 81
(k 8 16 0x151296d39970628394e14ec84aba189326a68848e114d464c4a76b48ae88c9974954b67c5a49095d2a2193624630a6aba464909512540635a54d296544e12325085347a90d0b09931e45aaba709513445845754d2a229a788f53146b2bc5e4584c1a762fa34e62d8952d6f0ac95d15d5841e4ac9690cfb762bac1a761cac4a9a7083c9093b45d4f509119a3b46290629a2127690b2fd3f014abc90918d5110931418d212bca3253429ac5a1672810b62d7d32665d692ba544f114b30614b46463216197326b493f2ba15d3054d1212123157523cf525c312c694d1ba424a58b08af2420bf3b46e8c6a88ac9511152ba5456115d18d394624c9a7ea69c216953429663484af2728b089f8d9534e113f2de64c50575027ed0b16b4a9a7aa3218929a29ac1a7e858ce2ea212628ed06254b584ae94d384c7)
(br 71
(k 8 13 0x31a52c0b2465692942b4cd0b49412b5090a53125a4ac899212929a629a8592228209752cc32125a8a585a4913345a86255116a638ae8bb16a8e90d2bab78aea7e17663ac218d394668728d333e0b48ce558bb1a69f9222c663a9a708a695d2122a233484b1a0cd0f2a88c510934c9116a19a6386254d212909da15f2a231c5aa3a18e2545aa4a05da7e574792d231c52921534242a686e4d096f32e64d692a29294204a897162b4a4a1862952118e24a8498a788ae9092ea2c6334aea9a095304848ac99ac68609a119a64cba8608cd5356903c4c6a7ebc8c897931ab48634624cca9615a849a692922484f5)
(k 9 14 0x2e474c365a72ec36467c6c9760b9364634364c6a325d92a9f8314a890a4843b490ac24b84a8534e12444c84192e1412ca60cc7aa231a424b08dd4642ac5781acd1534e12ec0af17c628770d6368468c514129a709220b09c25c9b24848b15c1752a258c8331c0a1364b918a2d40b93653f16a3322c49086c921255631dc8b13f0792423089f92125470d8316d2a2484314a89216644846c8f52556325c132254468ee1ea15e3d45c8da172424d918e484970214b098d5446292125c29a3c870b2e2bcc720c0c515e3c8b52424b8c724c12529a528af3c4728f52420e12c4304908b52841e252969242628b08b12425c8af1dc18a788e505aa7e19a3654d3845722d9314c78c38470cc6aa2488b08bc9835448c9b22da19a32eb48d95d458c9f95160c1956856963d410dd0af18d3d4d311518b2f24296118e2c5e331eb48c4a7e3122b25e471d8960c364b48c76cd5d38406998e635c32c2b486c9894fd195342ac5649515d24a584ac922ae98531a684bc9892b26c8e18b18c8aa2638ba91d365412423660c6982485891b33122fc38495365630b0b662545882558d2f22c4f515f31d5d07092219142c5d5b33120ad384953653f5343124c9190ab0e120cc7062551494625410e158491242a5b4e1da031a3a4fd89306a89192160be89118eaea3a454e106382bd0d18ec4aa21a636541242ba86695118b2acca99a32a5f46995e077156b48da36411aa593f244e50950cbad2312a894278831ac492212a6c81a2c6b1e0b11dd970d162d693d5251211ea0d0b86c58bc98f64d69070b26ae831a7a9a61b245415e3d58b5a4e158c46424c4192212638569062cc998d20c5fa32384d94fd4d6ec67))))
(br 136
(k 9 15 0x2ad195345450d0b68b6b263382ca578c35456b37431cc98b50b50b530c8594602ad6136463ac605399a558c54fd4d18918612a6c86199a1696155143437658599334638caa7e2d4316a696128c9f99a2d45846394665dbb05790a31d935a40a115a2e58521414631d851192d26692a19927e4789f94664cb557408528c66b4a0c4b1660cab17264d955451d0ab0a31992d264cb557430664cab17231d512c28a9c22c25d457cc70ba99a0c11b2568ae96a33230ccd464282625931460ba99aa098923ca9063cc1ac25182965c8c70b918e66a820c92b58969cc9aa2928ac8dd9935951505847162ccb98f16f60c68434a65d3f1a55458b0c4952384cb95158da70a717932e5456319717527e5445712e518b68b2952544ba91edd854541312c9a1a75823cc5165185504a92da24ac082fab2a4a53419965c58cd0863b2ec4952a0aea19957c1bb3268eb326245e4c4a7e70aba312132a58a90ab0991995b46946928dc3030c624a352da50c36e4eb17131228cc7031cc2972488cd05196d2eae18ba96530a758b29752da316c298e54a82a89da08b58cc199305b4d178c3890b0712da5f88710651842cc496252c282594c490b62c624d88b2b1652de33060c4bc6a08ae8c560c282b697d52da75bc8f0a893f5ac5a4508bf0830fe306858de2c42a2575190fe42cdd17d52ca303e90a19f58c85ade1c23353f23c2ea5456b0588fe16c8f1dc11ebe99325c2c42c46e8b62bea68b697d29616c5a49fa9a548b695d16f146282575a752c694c79ba8c8ae856986534e10a316f69d0b19cab036647b12535691515042bc529310528af2a5410ad2d22950b0b795162c2d5632d6618a895d1315a4508a896914a3350b10b152a090af28362a091e4fc57cb6aba588564c4a7e574132518d9544dd434e5)
(br 146
(br 120
(k 9 14 0xbea967698631a14616a3155d0c7434c92fa2c2052aa25196d52ced62428c634b6ae208f62468418a51b76b496f0c496d69cc799714a32e5182beb4b3e63cd391ea5afa588152345892bea58c78c498f65c18ec5b7a6e4d0b3e6cccb91e1bb296cf85f4ca9a54658b28cc9ad205ab3e64cd3b1260c60cc697d46423d5f574b48d918e63c31c6cb4e31a478a3624b8983326a8a3a1834642c4c6993624364162315896356306c5912c46942c5b16853f08cb3e18967c8f0c51a6624c7b76312c98312c58e185899167db323c6ec3958b28c1ca5898964da15a54d11d2fa62c11ef1ac6162c9834ad3bca362b1b060b492a478b48be94b23cd108e91628ca765c63c52da70624b92c5932d6362326b48a9172065d63625a752c8f0cb98f3265d56928d6d0538ca88d2e5a70ca88d2e453b265ac4c8434b68cd2e48f34c234ca8a5183326b686c8eb0c915e518518a519a6394e0c71a752c8f19a19a364b68c7214b954541)
(k 9 15 0x1412b2282c98be8c990e42ca305a4548b1335412b20a5a824c8c59b362cd994b67ccb96f5a4ac85bcd396284afa478ac8c4864da15a45a4c35342b428caf16932628c8519a2c5414345a4574b7ab22c64fcac863458b1e21664c624859461b32c4684c323d8b5a54d16f1b72de58c5682b5692c42d2be8ad52cc306ecc1993624b5942578408b115a66a8255864870cb7b06868c198f584574b48b1969584638a89632ea3342c6c4ac231d4164c34a6e4b4a1a2c65454118e1422960bf2150d2340a53046697231d1910d14b2e463831656972a0aa2338c79832a229c4fc5714e424bab1213f624cb98a312c1a7e5d4b498d212b689faa286946dd858c58ce52baa694b14d30c32423262561534a591a08f52c2a45a8e510d544bf17523234a63c324ad544cd505a73ac19264565078cc9b12b78638a365d410b29412acb08584638b291d23ca96642ac518c7324584639726681463ad89504e500a9172a5b72c08c959457cc6ac2608244528eb624156a58619426442ac644c731218e2ca6158b23acca825482c2488c11b9296d39933ac12ea098e5c8334c709718e75992a89da1a72963f81a6c5b8665c52da725c0b15a48491939469857cb68d35a48c90918952c971192b2425a72d6cf8a094b30664c42c3399311929ca30cd3262c42c4b50e52342f452d410a5b4e64ceb1628c90b0625652d216952d4178cc99a647ade19338664c688ce326518a714d08d34c8f62d690518af0afb1669c6770d5d0479a62d2be8668b4962a0ac630662c3165a48c91ef19a7326b788c96911969c464a308ca822826991ea59561a75b45a459419aa09a69fb722ca335091892ca69c2826991ea58b12e4f5))
(k 9 16 0xc331c47993594ba83156f2a286828d892a257c2a257d753c4c9a3a454031c2e4c48c96dd653b5514c41b28a81dac68d9435514fd6b11519a0908e56246cac6372624bcaea3729fa1a2c634cc716327e3aed29a62d25d5190b4baedb87098958c6548a870b6642cd91ca558b49b94353f62cc7860d5d0634cd1ca1c26c9564353f08590d18e6c8295211ea07a92a558c73658958da719c3ac768e106693f1b27085a4c48e10d327e8c8cec59560c558c1d6485191ba3b462aea34cc71693722d2584c2b4a1d6294364b49c2c4a1ac98868c72421a53343348a8e52ac86a7eb58b189f98a1526684a8474868c55a5630a099a9f9c20cd22a6985a4cd2eabe9ea1520bab2617536ac8ac6c4a427689897d0bc90a0eb624b1434e523c1193858b0d28e160d931610af624638cf8c595e8c90b6f4262d28262c5956312869c242ce510d06348ab16434ab18e7080af46485b16788342c59e263dbb6f41bf2acd29892166358b1e2068b26d0a1a72ad236e67c1b73c50b0c51216dd650788dd4658d62c638c485a4f11ba31d6d0f118e8cb26ba87690b0d39d60a099a4a864d5d314e122ab085a4579ca34a0468a76ecc1b12548c1ada7582bac19793948a8d91a15a4e14353f28c454b48b48e525c2f42c4e51d63b59f2c214a0a73646897d3d42ea619da2fa42cb49ca558594b48b48ba9692a5891752d2b695f3ac1752bab29d62945d4c33b410a5d49896d27e295891e55a4bc8c49792c4e54341522ca1624798a758c48c4ac61a63155d3b4c70c52f218d3227aa32189684bc8bc9896359f03d4ba9628c91d64c6e467c638b1625630771a73ad3f030c28cb12f4f514a15d2ea63cb114a628c588f1b528cc9a1a0b19eacf828cf56851d5a4f13054d))))))
(br 117
(br 120
(k 9 14 0x9e81833128c97969c671795fc3d4ae8769795d45e4c523d4d1712826245845c4c121c4a8a882144994ec185c8c162c2ec3068e971305a719c1da534aeb122da4248c822c7766c14ea5b1246858ca70fe1525748b1268eafe29a151255890bb16a8e9410b0b123343125058b14160c6b29c17270d89584ed08c8a92354d0c188ca9a608b54742e4438cd505a71890a694e4685aa3abf91e9282345894d3043b4a69320ed624588494a760c3065348d2822c58b05c8bd264312469822c5a719c1895b48d16215929a3b8a696d2bac48b13157f0469ea0b5162b6a8206890a2ba5898aa685d8a508d282624b90b691a5a8c53b48f4e4162c199b32e2a262423458b2e4581828e9892845e8af16d2c4670929524f42345b5411e4770d391a32e5cc5358357c14e768bd5448732c23a508b916218369c284528b112a4588f234578254b508d29a588769251733662550d23a548534c5132152264b90c51525891e2bc570a50504b8989234b95443b44a95224a0aea4a4ab120a515e9294d234c51dc2a415ecdaa2366534284a90cb5448b21cf3)
(br 134
(k 9 13 0x2beae8cdaa231238416ecaabe0848e13158919b5955106696e2d4b2a82b08624b71a757c32a5b8b28ca98b6255f4f416ac4965584334728b515d2f25b8e15640a933561312a082a415276a3a505b9072b1266cac8d4aca62d8d0c492a595615451111d2ca0578b5624bca3a628284c5182b683645ab12b0822c5a4c894221246a3a0a93b410e5088d1b20a331509475890cbb7266cc8acaa885b8c198b34eb6862cb695231666aa2a0a4a2d216a2dc594c52beb08334b70c48b52d28e98a3661bf6258334eafaba1092ba5b8b495d2f262ab216e5b5410d399d11d282508628628ee4683386291a1dc6a4c08f2dfb0615d18231a5e4ba9652a51d0c538e594624595616a43145eab284b3616e20c478870548af15c3143c8ee21c8b6cd513cc2f23b45e45b54117331470862995345690d2b061a2c48518b72c2c58c19655b5512a45e41892f262932ae814ac496162cb69795441a962c6900d2d090a92989475693040fe56862d512643c8438812a41462a4608b762476899284608a51411325b8a96e459031631483624691251a260c8d2ca16e38469cc1ada62d412143523855d1b1344624b6a82589ca0e12beae9751b92c2a884689299547438446995625693654d)
(k 9 15 0xb896506456332ad3a822ea2b29e9e618d162ae8a89da0ae96ac49650b55653d444316c483366498b624b2aba2ca146c583cd9b316caaa22c662c5e5ad2ca34eb68658b71dc19a5b9a72a2caa82928548a099a1516946488d16a2ca9c9413b418916ed2b16564b282d5890b759457cc48b2b4a15e57cb5235954f40a316ec59195344653b0bfa7629a31a5fd3b66c8d2ca17a3348ca822a236418a9d98b24418aa88d96542b50962525584336a08ba8c519726416a315892fee18f2b36312d3aba31260d51474768cd98b5c40e562439466baad398b505250a093d6245742c64599a394b712515d475190aea3a70866db938652cc5aa288831257428c5aa4a6282d8ac8a618a2ba65cc496a4596ecd82ba5a96e0c52ddbf60cf319b2ba594a082c57931233aae98a1a211111acd96518b504cd0312cda32234c5a9a62a4a0c5abe0c4b4ac59c25a8cd8caaca66a7a1822ca314312a895f2ca314650bf98b4e48d69462c594a91653169c96a504ed5848f034eb68b75045b5654e4624b282da15c53b32b28ae96d04a8bf0f231246b325b565695391752ca18b4e4baadaa09da1612d43389c96129c564469651c26245aaba023cb56ec18b23cb56958916d2c2b28624b09e635a5942caa58f32c2d2a72469da0c491a2dcf30691a55951105ab1216eb28214b28cd6948d585954f4444648ed0b70cd3241326296ab28c593b1515c40a1544a51da32589151192b28d20848b5624c90316c499569464aa2768799092c2b882da6054b16c7a8ae95132565234093625a731634e53823c68561464b68316d299529c5baa26685b45b95123419ca72fd41494b9)))
(br 157
(br 176
(k 7 11 0x709952820ed34c5b9a5634d2adec49b334270aba18d3558d34228c608cd3b4312575a13c5251890c4b866955d0e11e2b480d95ace14658d5358b0d2a724340cd355190d2b7634ad99e63c476a4a1a5634788685251c25e5695357f0494768d0abae1969614bf8518b71ba29a16eae9c229abf8ae8bca7249422c5356916a19a2bd8d34c19a9296e79b4a0cd384788dd46421a534ae9e263428242492b6e15ae19e62ba534e16259b)
(br 166
(k 8 15 0xd905056d19c694b48d296960cc696e728699da2ba6942c4a08365912d2ae873c6e92228da560c0e53148ab122ba8e82b47d91a4748515d15a28cc8962d08588a323a2dd8d3845e42baac97938418d2bc6d0d30b112a708579e6b48694cf98a2dc18a468ab1ba709469c87d96933431a709b20ee0b647815d1dcc53cc8b06291923ca318d2d236458aba6246e88c939312c69691b24582f25a4e118a3b48f16e51b0606294634c8f08f1464b822abc8b5b1a698ab1dd9f70c574d2839e518d938410a37476946d28708c8962b4b061c24947d9951a55641c23b5a507094634dc14e43d419a6c9f68cb1ac59aa31216934a338c50e7b6647b1616b32a6259f0cd86cccd9163ccb1495695fc312465b11b215223c3425899b5fd6960c0daafe58ad21c36245fd1967d793c439478872af23125e5151891151e2cf8fe19f384282d29ca1a10d099162c16ee1b3667d8934a70aba5180a316ec8aba5e4e13650d)
(br 172
(k 8 12 0x1151c31196346c9a519934a79ce1b5a15ee8902d2b1a8a98b694cc96a5a91628dc30c4b326c831270a2ac6b0622a3126ed8d34a5e5151dd9f16d2323228aafe6a83d46696b34c5fcb598a086b125acd350432acd8868dd0e199167ccdabac4811e6986d55f34a31228cd28ae62b3eb5a2a798cc8e50689cac68d906ccc496e57ce51e637462cc69793855d02bcab374374690dd2c4394146ae9c21c22bcdd3551544431a7a8dd02d4a0b4a7298d0e198d5aca09eab6867c6643858d0af3758b5ac332b69720a333ed28c6985322848fb35515019c51b1655816694b163c4e50f12ca7a857d8d3226246245bb36166051b8a66cd69c23ed8d62c1e2d285198d3145b83145ab4a66ce160cd557539)
(k 9 16 0x1831972a5250ed312078d9f624c1a4a788e123c0d9495972dc0c69aae18c6b16b483d45bb160b762c182c6ad6b69654a431a25219f354c4b86bca4a0c4b865b8f30f51da2dc1dac6ad6c5ada18d312e1aca9cabe0af9cac58c486c4dfb3267ce1b166a8e18694cc9c21b270c5796ec199f5045ac1226a9411ca374d31a5312169166c5a525b8624e516a18b664cf99b0a3634d519b16a23c5182845a946c4a3a70a220868245892ad1102c491212c49aa0afb1a6c451b1619f57cb53360e1b12c599f084b12d099b5a529394354b584885a58b0bcabe2c59f3369491d23cf111d2ca7aa4a0d5624312694e128c3941c2e1a520e118a644d5252c6ad61da15e314d50d51a1314f160c0e5624c51da3541da3d4c50d3146354e123c5bb363122d2709c30ed1ad3427a816a709aa3b460cf573c8f0b53861fcc68e18d5314694e18a7384624cc8af394708c51da3d5a10d91c23d58d57c14edf9cf34a0ed23c3d4a710ee19a6b58c48c4ada166354559c2518598b5146156386949ca1aa7a96ec5a7210d1aa38623c5f870d1d15c31ae18ee4682e4d52820cd6ec1223bb86949a62f26244a47886a91d23c5f8a315ee188e8c493908b4a5c31dcc567c62433e5c891139122e18af09134abc82c457b7ec483c45a9720f2362459223348f17e6984a457a7217237e4899f5e409117258b7ec48928b48b51291aac28a331a9c84a8b123a28c8ab122b8b73159b3cd5d))))
(br 67
(br 120
(k 9 13 0x41982528b916c5d8928a51bc644bc98911e1c923c5898234cf5172424548b14956b08d0b31622e50b32c294549971a6798ac8f502cc930b5abe2990a928588bd1722d6af85aca10ba6556d32c4941422c52510b2da659ead88fe2822b29e89eac24743942da949ea2f28ea9a1ba2da6685495d474f306e8a5614234ae9413d53905e54d2827a85d8d30de0504b317242926b582e4948b1234af9963122a4cb8d33cd9f4949118923a1066085e54d0f54e42f2a68464548d366c58c58d8965c294468a917617269b3e92bc6478189474ba972304850b995d4748497a1592bce50cf98357c859ea6582342cc48916668234b908d2bc548a54340c1ada929952f25495132e8e9e6b484f56d2ba5644f56123a1710a95048e8a611d5b46cccb9060849612348316c3268e9412d65d91e928af96d023458ad6af8429415b4531191091ea5648d23d3904748d624b89952b260cb584691d2e633e624b9b2e60d5f0aea3a2bab595942ccb1b132e2da474a93ccb5)
(k 9 13 0x5aa82768e10385e370c60ccda4ac58f30e39e60e51baac8ed062d5d18b4f589385110a098939476a4a4085647699a1da375090b515216a5188a84a9156246921670884846866a9a2d414e234ae96a9e827a234b5625153847991eb08142b699a2da8485a5410598cb2bd590aea72366b49ad57c2beb4aba92a12728b695f0afada849da0f334c1a6799395642ca928768b52ca5ad3957c5b4698b4892b1a2ea7699a31667c2f4d30c58518cb67d411a2859caa69ea15f1413d5391411892225a84688c8b50ad42d1114118b5a45aa7272aba1ca0b56251105ad8d23411e5a9622ba52d894e416e5aac29e810a6359533466ca09ea16216632c790ad0cb146655410ad146b5b1a624b99a2469caa69c2948a885055d0dd16b3355916d2a265d1d1592a2595093cc57c28d51161504196af82b58b31aa8a3a7682dc69b7616957468a9a065d59152a0a222824a52533428ca096524a849ca141316b48a30851894541894546d11511567ca30ad14272ad6658548e52162ba5451d44428cb48695692a432c5684786d1961fc62c57946428b139433e658468a119251a2aa69c28689c8aea4a0b55b4474869522dc2ba92975115169435590a0ab2282ae9ea699e63ec03fa2ab59961892d48a8ae951475111610b08b55ac2d56d454ae8f54e4e10a91390f32a4708568cb1fd9f16512a1fc19c658a89893cc8d092942594494b2a82549220f32342228e96b084a725848d57c59452cb0a223cca9139384b53b4b9))
(br 87
(br 112
(k 8 13 0x4a4326574a13948aa1a1ca948d62c20b54a44a4b328d3917f0dd21a21a4a93d06eaba1a21665aa7a434a362416a172ae8d68ea2215d23415d1e46f14c27a40822a424aeb36f197f22ca33540cd5349304a9ba334ab086929102518588b915a505390911461a28e96b4446b0b91021466a9662c664c6ec11d1c491344469412ac76dc332c6702acb09329c82549eb120b922c5a8ab474b5a220459422b4b512a298ab64c09934c4a88491629afe16a2ba488b5564b69a631267c3826d59f5748b156b59aa01b4992ac3541baaea2a425c308d5a4b10558264d51b59f1412ba425691290aeada67cd50d52c25056f2447932c7709e9155842820ad574c519aa682b4b54f5290b52e418a888b099614d62c53593336046a9a8a89518ca3434a709103147f18cb108694d2bab486a9152447908b0628d514ab4832cd518a488b51e42ba628474911426a8b921a5882d48b1564a8ee28cb7)
(k 9 15 0x2a20ce55ab2888ad0ae8a316a6e85a4949662d660cbc87910648969146a885c8a112a698106488a35ac0911f47912628d5d3155902ba488f228d5105b4572cc5691a086ad23c8a33150919f0cd0f228d510488ee62a3a6a9e60b49aa928928ad1aaa08a095d58c1693152921a0a335486a822523542dca33443125044683592e2dd8b24c1226a8888b310d5355d059b1a2c46e9328a82fe299a60b520ca096e32d63564146312b4a522ba9c8cb0688a32de418b31966aa1272823458b163166a84694d0a94742b24247735423a8c86a959159534c53057f0b132c2baac84a9891268e866a127984743c9960c49712c466a1212632d1d4947f02823c9aaae857cb12823552527a5340bc8f258cd55741aa4c8f32da1aaafa7a1ba294628e50698f218a589aaa6ab20aeabe624f30af92a928d54749115f1892b223a8c8234d516b3056d2be2982dab18b194e589960ae7996a7887985042153916e3ccd32e42720ad16a9cad62dc799a614111a568b714632ce54a40b12445a87f16b34c8c95f4944745acb530457c2340468fed88b533e4095d2c48eada659e214625428c29a574793148c9161463385fc5048d1e4588929412541322544b17615d272628b722c9105acae91634c791b4770cf98357c3c44b88d0424a08c622c9109111625c46ad23cada28ccb354f5))
(br 177
(k 9 15 0x6a82e5413645841aab6a720c494124428252d391aa5aada1392c2c486d4baada31288867d75495412a4b90444a95051d17129a1414a4888d567c504538d52d4cd3b40b5664705694942d4b48ae9aa15d25cb48d95350b0a698932ca0aea654654ccada69405762433966528ca8cab122d26656d34a48a4a5485a89e83b54127aba8c532c9c82c25749562412a548d3504b88b1494b90d50c516a9c83142d4a915d21a58b125c52542414d282b68479a62d2339aa16967cae99919f14e6989496918323cc51b29299a7889481aaa0ada575390ae8244b7355894942ac2d2a694123c166aea220d323cd515d212282425692dccd3940ca91e2c453a162dd410aeab215d5653d2521b22d25baea6a82c4d2835a568ed17aba86c8cd654d30c196232a60ccd5b5410b499ab8a4a16e37e2ba6aab217569c5d4ae91e0b53063cada16a5ba829c834ca08d15a4ac82ea614c5b42698c54e4306655691a61b229d0b18a78811e6345b9aa504d30baa828580b1504689e23359f5b529534f50c4979252ae89e95d564312868624265a70d562d5d5043553d1894556115d05a9aa8a8355592e29e82d4c4aba8ea2218b18ab695d062dcf1ba5ab060b50d916a7da7a5755918934a3120b739414e478b72d58b5b5414e435462cf191e5fc5ccb70c8939574a08aea522b2624ab252ae8fb152c689c8c894139462b6218b2e6a0ad23f8558b313926422c559aa0e52cc504cd1762a48f08a9522d2668ce1ca574548fb1dc6d13914e1392a4670b4a3a504b70c896923ca08fb1412723b9aa1732826695d22ab08ae99530a644624c2b620cd784c8b1a0df91e2dd8b2feb4a52488ca8668a08fb14ec59560952cc568cb16e2d2644fb2826a815a28591574658a7434d9534e1)
(br 197
(k 9 14 0x17209519a5084955d1ea7891e2fc15f3348e84a8d514d394e157431260b2e558494f11ca3d42823c55d78c6ccc1afe1a51ca4958908caba58ad6598848588aea3242cf514d2a27689c94d4e4ae90d212568ab1667083550915d474cb8495093944a49ca82424aea325acf50394b14e44e4f50dd534599c2e19461462454d2ba146a08d5464af8504a342c4e48a8868488b335435415a6aa727a858a2a5182acb1166729c20a89466a8354a09895b5390b11aa92a12d88598408d5374126669f61251da508f19663ed976340d56251d21232a0e5575111aa70868442d411a2a69ea3861093948589c9c2625bf14d14129a312ae9c2424624849caf19460ae9c26a8f50c4bc61f760ce11eae1811d6947a8b33c4334e17ddb35fd690444b31112ea535410b34941062fc2d4b59666a939424e51251aa054ada9ca122be146a8888aba8e9da0a12822981da508954a5bf0344e514a5891e12a1da949662d46490b28c5c8fb0c494d2ac8f0670675fc1da488b523c584a32cd1108b0ab16a156284a323c6345a833afe23c22c408bfade0b55fc4548486eabaf1b12519666a8518e508f2d423c3b49e860cb5574b96941ca374ab1aaa6816a4c85a9aabf8548b523c3b45758928cb34e4e107090b4a42d43848c8b528c8f0a08a34e492846485946146669aa599ea2b81626a9254744948e8d54241aad28c9054864aa292a3a534ed12521672864c531462d22d429a8591928c8f3d497)
(k 8 12 0x22a7985486a925196788a0878a9a79a3a15f4e44743129cabe548d50f146485a12162788ed23c22c479aa28c22c478a33cc3cc2cc8b11e6a8a31e666ab20ae91eaf819a3f972928d505c94d2a4f308c91e2326a8f30f278a3a2322ba3b46e9151aa9c857d2915d252574b119aaf8a93c5250af952354f342413d28c2d48f57432a9e8d091eac823c16a478b36255d2b2888146588a923c1b451966a681fc2d48b14647811e5a91628cb34e4e115c2ba4348a9e62721aa1aa5a832d7916672ab20d524410a568b1166728162afa72354b557415a2cce5152a69c20c4a72b692507290d2c55f0658d543460ab23121ca2e47f2323846aaba84857c549da2ba534e10c116a1963f85b4d0ae254892979464f147477))))))))))))
(vacT 179))))))
(vacT 103)))
(vacT 145)),
(brp 145
(brp 123
(vacF 123)
(brp 103
(vacF 103)
(brp 115
(vacF 115)
(brp 119
(brp 99
(up
(br 102
(br 168
(br 100
(k 9 16 0x5ac3cc50a821653a46a90713a2a4539da0a790aca96d0a395f654b8b0a029453b166152f2beb1814e97b16a796d5942de4d8a114a16f28e4d8a114aca8654655cd3221f57553c16eca85ac7d5956305d49b3ec52824cf32856d50414a14a284d56545d45b9a7505193f40c326c508a73f430c3d94a069c9358c62d5957c5b4295634bca3a421473ed311a705a58b58d2f0b9b169ba82a6810626cfb51c16b30d1f16b15b57c3ed472dd4d029e4d9f6ba8850a6936ca8c394715a53d651427e815a2dcbab166185d4428ad62d4f4bc2be4d94d03db06535310c32850707d893142af80e65087b30c51cfb534d547414e3980ae5b92a29c830428a696e3099512f20e2dd6926c0b75bd371651872d6c89712f6b7b225b84d95e29d9d1ad5cd6316f2ea5acb9ab230e5bd6d29e0399868396b1e609b106b78418934dc2de24cd5ab2af96e0ad14e30853853926d58af89314e152b88bd5a52f05ba824bc2a4c321d8b1f407b5bcaf849a5e25e4e97a0d5abe5acb19260bd26c4eade5b9d205b97ab7832ab78f62f666cc58830f65ba6e7d820c49810e69d6d5bc21c62c83126a7a827988e8c341c2e2b18c3ada35a61d4f0b8a9e57cb1b0a0fe1261fc438c20fe24c53ad22e257dab62d2f28525)
(br 80
(k 9 15 0x1855344bc4bcb799624d2514e1460fd24a8e8e914d1753f453d25504282a68a7a3a29e1f5150a79853a4565a34952f24c0613f44792a1f6c28a08518cb29e8eaea05ca5ea781a4fd3ed15053d4125e3f8b592642c34e5ad4123ab7a4a4397a24a0928c2c5a3a0fa0ba9854bd4f4545040e649a5e9297a2b247418b29e564934bd25294f305ad2f454428a738423249816b62cb1a9a49808e499125ea8209615920c4d97a24c7d08f0b48a33ccaf9022de12cbd15f2d62bea7926928fb35420e2b54d05f28e56caf87910e2054d1fa4792a23215f4657105197a41c654a55358514114121c57c57c28da747ca3a9a25e41c0a320e2b5a756ca3a9a8eaea0aca82ae8224bd2be8e84bc9314641c24c8f15f20e3a4acb225754d35417a6a8439fa5ac2be4dc5ed4723c32aad9811a72e6a398b1814dc6716b16d51cc593728d4d09baf60bd1c2535692e25ad872be2be5ac538af8a7b5649b1697a2a15f1462882d21e4815048716b26e2d29795f2f44bc57c9b92629d4d494c3)
(br 60
(k 9 14 0x534224564c534457cb88225952eab08a3a9a7d857c931415bd2508112547414112632d4d47c9894a85892831525294a08494a5015e47a4aaf94f24d1d3cc4c424d2512512a1fa1d2a68eaa087e9250aca9a9882dc5682dd19654b4a9a8f94a0750a2b094d1fa37220416e5489d15a3a8858ad947534955d43f4ba87e97557cb894d29429aaf92f29e92a3a61812f62c9519529541067498a9a4a8a54f40c3169534b70b714e42b2a12f29c5b98a8e9c21755242ea3a8ba8f31d23f4932e43a453cb6a824745c42945c4b5b32205b9199505252a4ed01ec8f12608a204a484787d574b487487d1029e8a09471612eaaf8a3a9a14129ab195960cfb26c1753ec8f94d57c8397530c4958b56414d3ec4789330c5358b4742de47cd595d20c5a428244b225749b126b192a5b84f55929207d5a4a78478af96f29ec58ba94d47d59254af1692921361f6504b714130d630c312a204ae9494741472be3d9f6a795a29a12626cc3294d5)
(k 9 17 0x131131282494504275253a4bd16524a0c5126529a2504f309897224c2eabe8935241362749309b21ce93b429e5bca31366a83a94d0af94d314d108916f205251310a692f5aca78fa0329127e88f0371fa4bca78f6538af94f08f3161469bab27483647d09b146748a2b282a44091e8e8548e90a20a762c74ad297a4a2de53d97494a68a7ad60b6aea126929524785cd4d47c16f26c54ac604a8a35bd25564e9504bd0af11d2a418b1d2b79475045bca0a3a5b89885794f1f45bc4bc8eb1653d2508f1d253d412f4f3010e25ec591ea08c52a4043875504a90932f5633a4ed12f016923cb5b164aa9aa08a08a092a9e853447c4790aca8538a32d2364c54745ac4bc53ac214e146224d153474a2a7081365e8ad3648c83491e0a691216e6ca828f8b58a0857c5eb1692ab214102892a9296eb19d26a9060752beb78a6a3e14d2c24da8e12a10e5c42254d16129a3a8928ad1fa5aca69028e83a94d5045a453541044a9a4951d144c30d926e1872825189d0a0aea2153d3a414126eb794f13706560cb9a8e57c7b08913728e4d8594ba8ca20ca321cfd0b5ade57c37eb78b5abe3d88749426c2ea3d8929315941948ca3a1fa495415bcaf8a694147c3a4a685349b13a0f62885b3ad472dcbd0439fa4940b912a2a56528243829aa39462a4c33a4ed14714753428c4e8274b694f5bc2da4d8c1a9ea38f65e8bf051d692da2d6a78f6568b7857cba88322440891564b68510912d62b2af94d0a26185349513728c4789b85b16f20c28936c5815cb792a3064d88f58cb7354fb01eca72e22daa080f64d9d228297a7a09b5d4172ba8584a092aca9fa14e97a3a0fa1b24648514aa697a0a79472de518449021025e82f4e92923aaea14d16f29e57d1d225250890b4a9a4744652523ca530c474b6824d8b29e30c28253cae8e21f6409365e81a4952bc0e91d4c311d1ecad09294123ca5354f1))))
(br 177
(br 97
(k 9 14 0x57cb5594e920e0a141d1d13116552c5bcc6b7246575504fd14f05e88f5d4b6965504d50c298d2ea12f6dd6562c47db515b69d4d0242979424987f07e925504a68564a0aee5352f0baa925350726c34ea694114129aac890a3220e5d54923c4b0fd1252ca9795f0b29754bc9284b11ea58355611d22be83a921250e911ecf87e8748a111e9290ed38bb80ecd38fa23d6f2dc0c95d4fd050aea2f4b8a4a16ab2a5ea0b5624a47425e7e97a1652ea7e9255c44bcc3a9a16521cb894d29ac394f2ee495bb1412ee52421d4f5acbaae22f4a68a68bd4949891d4bdbd0594fd5c4af86a9655352114d2b683ad21215a4b08e9142041d972de92ab29b85b8509a914a5d52f033b163a442d5f1594bda720e2b65a43a450a422be2dd1961d4d0909aa16e2b54d1d214e839755242543c80ea5a8c93f4494791f45089791e1d235433826c790fd29a3e96e0a107d3f5ab2ca53453a5e288284e911e1a73f42dd251f56f505950b89fa0b74953704389b1753a46ab4e0b590ecb8a75dc5b9370f9847b3ed3adea0874a9229e30e23c5ba3ea69f614e25e4789324a0e92d65656f09b14e23d071252ea14e8394d044b3252447b5e1fa5353143c16229ced0f999f69c5ad5f5bcfb1945ac0ea2c48f41c15f1d48f12f564b48b209b3f45b8ad2a441c354979071d411e5ad2525e439121710931366a8b886d152a08ea38412623c891365e9d25a826c5296e3a414a475251fa35458492ab215a26ce95bc23c6a94907513615f24c4d96a749da0b714e57c730a726c11d162afb2e14d2b25c5a756c1d4a723d071e53d)
(br 73
(k 9 15 0xcb9d21813a44797a2c46aa4a0ce2e217a8e8e94c403a4ed192c58c5595210bd1da98832461ce918ab2a4a97a9e15d1da1f4ba9aa2ca74a9208f1426a85b9750b72d63e82f4612842a4b48df9753069b91e7e80b565c47b4e5ac5caea32a5a5a729ed59975d4b28852f45942a45a8d3b56ba9da7e9d208f6fc5dc5d59769c5b85dcc59872dc65d6b0bbb2e033aeaa79776ada721c2dc2dc4dc8f1d242829ed3b565dced5c525054999172b28332d391eba81836acb49955d59d0145ab14e3b5750db9876756562c2a4b4ada7e8c5843b1a0ccaead39950bbb3a2ea564b4b16584bd042b16585716ad254bd410c990e12514aa0b4e16a5049296e1aa17a282769d216e5652565c2dc1aa429af172b587e96b24a4785b8ba9aa5ace957c1fa5b8594c195f1aa7e82a4ed4948f0d502dc8f2d5413a5370d505cb4e11eb08354294bd214306cc9dacea820d0b3a5c4851daafa5e9e8324fd1752ca5b925171292644c58c8b6e5f4af85d52f1d23546292569ced023c529da3455f0529aa5954f48457c5b8282308ed1cd2f0929aa0bd19c284d553c2c25658d3425052f69c69c5241fa748a111ea0a1e2328f833a6ab4eaf8528a914215253a5ec3b2a14969c504b71492b223c74abe0a93b442a5e9e897860d6b57c3a462a9e16e16e29d2f06296e1b56fd2f5ec2163559316e4bd6d092ad64855f61c5042dc16e2a4508a55052f1cc2dca7b2229db75a54d)
(k 9 18 0x69ca51652ee0baa824f59769c871aa0d519c9783a9410408f2a687e2b61413f492b2e03c9daba93d3a419c332ba9da324fd0c91da92a82141192534fd08f1da3252547485b4e14d14f27a76aca42c0c92b54d098a9e7ea3ac98a594f1950b68a6a085c99553c2b50b23eef8a58a0b0642d774bc8705a89e9727e8a094d3a470827a484a08e92925a8af1d4d50838e91aacb94d25e60429e4952f14f0a74bd4d0c1a5ea09fa64829a7d9aa1aa7e85349e9aa14d53cfd64c3245dc428960c92146aad24f52f1250a16549ea0e528ae2de1fa0b79fa2de3c8c2748a683a9fa3ea8234432a5a5412920af8e63aa7a5a8a69f62ca0b5192ba95b5048f84c56f23e8e85a54123e4c49ea164381e5411750b5654b48fb3f45747d9415341aa1492b23a8e11cc52470959574b502f87d8ea294d52163ca7ac18ac868a9a32a2e4399775052f2dc9b10b1da2de0fc978d383f53430e98a7a0284af204d505a9252849e827a449da9894a2b80d51f498a82494978f207932a5a54127a5a96e4d88f91e16f0b11912954d0a54f50b0614ba8c24d83097e2821f49294207eaee74919119154b52f45a4ae93d142708a48a494a2824c4b90749365f81fa449494c47488f2d4ed21ccb01847d92ab788f3764bc141325250b129e52c8e874819230aea7e82f4d38549da308b149458469d2503e96e32c47aead582f4649facaa820fd11e4c4a91252d6ac8c99872d617a5ad411c274a7ab78254ba9655343b45ba928f90e29c32e3a94928253452c9e8224b513a2547529a6a887032c9796a14114165ce925e47ca921c5389e8fb2c4ed0b515229c5b84955f29253507053aca47c47d694bcc911d2825342baa08a6883a925051d65450453c68a9ab48b78a74f4e115c83)))
(br 186
(br 174
(k 9 15 0x619591b20f2798b905dc79079142499e620e2623f4a68f261a5229e57c464a38a6907564c30614614755bd412be1f6a396e8e8a689e9290328a128c51cfb53421c79146535291427e84dd5914b4a52530c4946594d1592324a4a327a8585bc8f050ab292835641b022b25dca78f23e8ac96a79962292534087504929e630c8394214f60ca38bb96f14129a655190309369b947296ce8b9142949fa35ab78930f36acaf8d6b82ac894a96928fa1e698851d4d051d1d03aade2254126c509fa2de929f66485c93d29a324a485256d0895dd4101e5472823256d4a4ed14f0ccb0615f6155951c1af51c1f4c91594dc364ac94909b1265acc969c5646c8c903e8933244560c750930950d928c7d05a8a1162ac91e7994d5049e88f89bb3a19d654c30c31a9292352664a58caa92d78d89992961462754917b1411e2ca878b569bb3a3eaee1830a11e2518648f1142caa8e1920b7225a55049eada949aa2625040a13f5410fd20e8e92532429e3d87e92520e4d8ad96f14128e8e94f19c2d6c88c9274d9047cb7ad6a085ac23d47614a7a3a0c095f6ac23d6f4dd2556408728ca11921a92b24c4b69412841f4c91841ab494a10b7325810254d56ac3544a9464f4f14a4bd)
(k 9 17 0xb11875c451c30c21cbd5c54f0bd064b0e0d51f59530d290cb865849a5ed5a9e2622ee4c59d2e60ceb2ed28c95b5475041623253132e010e5e96a30e61a3e30e60c2c423cbd07b60dbb3ed6151c5dc32e6ac6590ea79611852ee60ccb8cb51d41474316648d28c5992d5865d710cab16315651973ccb88cba522f57719717ab995f565370cba6e5842eecb8186c5a5e32dab53d41494a48af8fb0a09710be9652f494b0ea3a6215f28ed28a399f21c988a39f68ea7a12f26e57d8315f47c3245ccc31f6a394f5341525a4bd1875c42dec59772da1e6355a50bb9475a48c90e3165b479992a082de5dd3130ca0a52051a8e2dac39862daa0a9a06198316261d472de988b795f5b53d16f16f2be948b295f2de4a4c903257705058b5ddab1fc29e21cb10bdab25a4b2aee57ca790664b2e252095594c90c5ab24a4a55bcf304eaee21c15ebb8d5a5e3f8a72f5250a08b9192c396f33230ea480f365c3c8faa08a4a52bb832474a823154f3b54b061817721c61ae25ea9e9885dccba960e96941263e8a13254f5045dc52cb5874a9ea09da030969146cb862cbd5bd590d398b2f43162d628ce95bc8753c57c5383a6bbabe4a56f52d250afada1910bd67d6b042ca35ad8718353d31069c644b6b0e98ad653d4153457c32ea595b4c53d43c0a91122c5612b2a394d029a3d94e2964f52529e4181694756151ca79590c394f2beb48d9534fb0a58a7a5eac94d284bd1490a6887126c58e914d23a5085e8a69492847d53c24c5dc5bc528b15654b27a929e62b21975dd490535592847480832f597564a48faa782949b0830289124d96e16951c2b2afb3e292bb829a2893617a2c48353c7b3ecd514929a043a5e35474ab252433e61d4f2be047ab65ada714961d1f14f149654b4a8ea69420a69aa4488e95229a21cb11471471d2a68a22b252408719c61c8f51d4d284fb30d15))
(br 78
(k 8 15 0x665255653d1590a3a321812d6749196f4c3a9a1596645645cafa15f30c8e8e11953d0d55242b2a388e8ac96b1f6c88acafa9eade8a85349e87d94aca828ec8a9a4f5850a695930d1508ea8e5b4474618d54f56f08eac25b416121c284628fb57d1d22aa48618a51aa9e89888c862942518418618d52842d64994714e64b2a4f47da9ac3a42052ae2634b69810d11da61ca353414f4bd592923165654d45430216f3cd990a728d5929a928619252da4c53d52c0d928d4d1594f429eb08474c90a12c256d291b2a6853450a524f4534a4a3a42b2a03ed474756115914f2143ed472dc9b94f51c5091926e53ca373c6545b8989811b2518fb61d4d11d1421495dc619591925353141c79b0a0a13842dd1d3142844f4790be8c91463ed491594f56b0798fa2d60579e630d9d51c9eada06959d51ca48fa52d774a4d50bd1922521266a8bd0b797a354a35644a54b0d54f44a453ca31923ed4d4955d)
(br 87
(br 165
(k 7 11 0x4f403c92935464aba1924f5413cd9d1471594546053d5845a4262bd98351c57461abe3164f44c45b51928d8753417a1696045287b6ac7f3cc5a4b2a52bb9872be05ec62aeeac862d592eea09653cc1c12f6ac965644b0a520c93cd5f5bd25)
(br 174
(k 8 15 0x16e2ee2eea09872de478c519660d470e14f4a7ac205096aa49411590a09652d43ea8e9e9e62621953245e8169674c95dd2115b1423146556d4a416a3068f8c918ab0a3aa38949654f45a45dc5ac7996ad28c91af30e62cbb83245eaeeceb2a595413f416e325490c31650448e26197a16a70a7a838ac82b63e81063e8a16756d4a4ac80f31f5776752151c0b791e5ad9d5653d0648a15dc2ee565473cc0f2478c958411f564711922856b5040498a11f5472bece9070a3a3e26e47ac2093142af91f5ad493545c4af85cd290a11622f5711ab57d5905bc57d372c42c4bd5653d49410ec98a7a8e35e53d3708e94f302e181b51f6ac99575d6b1e6bdabe0498a375d6b0b74dca785ecc194f28c192c197b6554773c18b75d6b29e2b653d3717b29ea3b7a15f62c62821d1f2be1421928f96918aa3a3a030c7510e24d6b52464a622be51d4f61d4d)
(k 9 14 0x13705a91e3ed3d5bc0b117a61afa53c186b6a5214f5ac3ed6150430a694fd06596a8f88598ab0a8e11f30e5dd6b183585410584b71e64382dd611aa64a928e86a8654b50b567462ac22c235423a2c4b53cd4926e8a857c5ac8726e37e14721d1d05a9e65ad596748f08eac27d8564b2ade51d314f40f62f5770e5ade53c3145eaeeac95f04991e5acb68d18d58c997b714dfade2de57d375653d18b2ee29e5bc798b7ad6aca829286291532a07db2662dbf53c53d370c5847dc768c60cc5baeb58f357c2f65ccc316d344a7a8e3164dc6fd4f14f51dbd0afb161e20afa3e29c85ad651d614740dfb76618858c314a68a8eb6853a9ec3a9ab4830c6a8c9252b48f351c1e6ad947524acb3a53c1aa284ac8af9833022b629d87475490b8ade1f65b55f4f56b14f0ca95f3068e8c5192a381f658aca56457c628fb47464a9201d587306a396f2be3ed1d4f56105adbf28ea7860d6b1f6af83254f0c197351dcf33e57d81029cc31922da498835ac62d5f0539062846493151c7d8a388753d8753521)))
(br 195
(br 60
(k 8 15 0x24aa093d07e94e2da5352f0cb141292584a6a5e439250a0a4a534f352c08f16a494b10929625090e0a13cc73062d6b2c253c9eade2ee0cb2d4871e6a390629c1fa5349290e1415bc5dd5b08f1f6a390b2dc9b02dcca92aa681d549252535070b5129254fd09491e29a584525a720e4f49b354c302548eb2aa693118a09494d23cb116a284d51310bba52474a7a8e1612e28e9315349e8bb98b18b2eee79a713d142b5a827e814929a53d7d3146a96228251ca796a7989ea4a49aba16b504a794918b29e0c3524b75058b1864a90b14125e29c8590a57d95062cc31f6b694f35462a9a0d5534186b694d4a4252a3a6215d2da355c529a316caa827e83ec52ada12f2d652a629e8584798fd08f1362848515aca87e92f1e6c2856d4907990e4bd4f043a5e366b0a8edd86a88715f6142dd9532451c60c30cd08568a760d9518ab098b53429a5ba168e8af879a9e0f353d410af96b0b153c9318b42d4d49569)
(br 51
(k 8 14 0x16d27a5045acada622bea785e87e8e92f46aa8e57c9b0979a73f54f0e91462621f45ac4aa822de24c74a4a5e85884a8e924a549da43851c498a49292d2439622de51c4984956921ca93cc2baa08930b68b11f498a8e5b9062d23b457429e51d692f51d1471aa09b51d1d2dc17110214547584b58a70ae8a52d2a3a9a619f614129a4bc9b14a2c4418ae9262da6a8978c593114aa6a1608f4bc838ad1d208f5347e94a044a3a28eb694614d504289366a9867882f5411860c325e57d690a518690a9a14129a4aa3a2621863ed4d0c31492b653ca0ad20499fa5e8c31e6aea3ac28ae8aea9e024d8b535692821475a4a4aba8e88c8a39414a4a4ada6a829218629d216540c324c53b1614e5b57d5a430cfb535150af96b21652c53a9a0872be5e84996f3cd4f494a1)
(k 9 17 0x1613f492a824f432a3ed4d0beae29e83a4509862d66a8f35243025c48e8834f56f4542c27e96524a4bc58410e5dcf349407eba61fa655ab6f44292697a9e0fb30a3141f62d48736647ac21121a464b2add85b52f504474c2a624a4fd0fb455470f304996a29c25ece85aac2214871071aa64a3aa483ed6d1250b790e57d9d0a390e7d90b4740b11c22952f1faa3a629e857c29d6b62c51cb995f15f62c539d60c31f6af8ce8c50ce995083146d4b767da8e8e8ce8c190b57c2f47d8c914930d475b42be498d1a8ea7a9ab48595931655840c9594b696124c53a5e2620ca9fac28628c9474beac232a5c4af8f30474b52dc7981d25490e769061fa0b726c499d24c4c9595470b10978e90a9146294f30c5a5eafaca768648750f321416a478a135410624c53ad616a3255b67429c21cb51923ed614754907dac21fa3a4ed21611d20e3f47496a618d54f435428d0b14e0978d52d6b48a395f654a103ea8e2d6ca95b324c3064ada768fb19514651cad8518d50a3294931472b661a9ea6a420c91e6474619653f4b08d51654943cc7682851d41c2ca5ab3a15b1925ac2d464b068eac22b62ee948478a3126b59aaa48948a102d5951f647c62a3ab08648315770c55b5291990b1192b0a3a049992948438c9475830c294223c6299d484fd51c6044946a8fb5b442d314f411e0a124c51ad66a8518b592620cf319518b1e2ce86a8508b790ecab4e093324439655acfd50417a8f83256b62c988c596b30226294851d1d29e8c9461425f4c08f12824a430c5ea320c32826047d0a747c1845394264b2a0c316e3554911f16e51c539927d8478a09651862c4eb08f9655ac584c8a8e8e8b2b0228e29d4f5a54d57411edd8534a491e9786ed29192196b0847cadb76a69250b0a3e146a3a5e43851c871652525044394720c4c48f3cd4b)))
(br 204
(k 9 14 0x15930a585255041c443a7a0b11862946aa7a2b20b514aac8b7ac2798bba5292a9616f1954dd5918b05dd6f354529e64a54b0c90d514a7997153c0b12d57d14a0a3b7657d592166aa7a1412ee4c5470b8a4a5046aa9e7e8af83255f5240b7584b5adea0830acb96f3cc9286ad8b4bd4f0af96e37664cfd14f4bd47475690508d396f0498fa25450aeea09aa0b7977504a3a3a29e5dcc18e135561058a6225210e60cafa3aa38989950d299560c50aeea085bcb99833b46a95f4f4fd0bb90603ea824f4a79265a8a104394723c2d4a114728251c9bb9e57d7714721ca7926589e60a71ec4f4a496e83852d591aa47452d294955d021caca4aa08584c34f43ec5847996b524354588c34f49b8565470439869eade8a8454b114a28e8e83a54f28e524ed0c30b0a9e5954726e38e9eade9084c46a9615b45845b4aca5e8a8a395f4f43cc5bc874954b0294c351c6a85c4439863cd4f0b8a6233a1f66a8e95653d09798629e6a8b59c28a82965056f25e0b75bd375641e6528d553d2515f2922dea085bd6125ea385ad3124a3ed4f475690b71da384504505610931c22dc85654618b10b10b121450453d1d255850f32d641d650af9860b0a82b78c1a8e57cb596e2c4a79aa2523552557467)
(k 8 11 0x5c418620c875b4be9faa08439594f42da7e830d812be5b4605614f45b4ac8ac8ed6052552d37605472be162bb8ac8509261ed415dcd526e51c830f624d930951265ba3a53c2544789335561064a8223a8c93d2621421262b450aee4c5293f44f4648b71862bea4a0e1775dd6f3cd37296ac94f0b762c69d915649498115929e6049357cb8a4aae85854120e57ca484a8ce8589e62dce12d57d14a12f564d54f41bb30ca5a5212930d311a532a1e6ce92f5043553d3f42de57cb514f3f483850995061b16a7a5e10e28e504a799242d61474870f62dcb7879aee25eaf83548e8a5564afa7a32a3ccb0a821773cc5bd2908757d4b15f0c921d4f49569))))))))
(br 142
(br 177
(br 158
(k 8 13 0x2b63a62925a4708d90bd14a65b06306d38de07d3645e8b528256cb7014aa88d9674c2a2249420c98832ecc9aa7d83c8f116a11e6a97530c1b20ee6a8ad0fcab69c23c2d4a8a22438495951e49514a48410e549592d4544e114119d564d50ab364b75bc65c494a696e2ea8396b14d18341d4908516a2b25a45a56b3c416e3c8bd3659d1072d669ca89691253c46bc664b4b2e1725bda75d42ea5a94a478a6816e2b8bf544ba969354fb57c0a524cd90588a516acc8b48498f26c8365075659d0931c20a524c53b0e14e1fda723c29c3226cad630c768b54c52f)
(br 164
(k 7 10 0x16ada86aa225343556920e0ee16964c85354839262c25a941142ae96932d83060c378ce6a8bc99616b32c4c450a0ebb8126db9a75ac83abe5f816a315770b59aa1aa3149d34e2d55f574354838b7365590b59aa0a12d26a8cb534654b4832a5a4d5315615dc17932e62d9530a6a8d38b75355f06a8de1265b8d78654654993541f4d16e4b4aee0a116a294570509aac18bc8a124d5f41d21)
(br 160
(k 8 11 0xc1b16b58ba85c9115ac8714223d752d660c438ce23cfd0c8ab22ea588644d5255110365916bc7d8cb88f1b2106d5af292b4e0588bd3546caea0b52ba365a7564b70d31c21c2cb9912f21366a8bc991495a714c0d32f476aea7e96b2c206f284d50b93b4bf17d2624957d36a4d45a5255e42fa5a969284b132c1b2ba85a4b51b2ac96ebb8106d39622dc2f217a5097e1424a8ba81dccb0bd306499fa58aee30616d4c4bcb4e62c564589862ea564b75bd0707d92a2ea294b106a9aa294fd24a0fd3b46cb5a5f835443936c18d514a2845e9fa2a46caea338354d29253becf83549360c14ecb9835d438e7e8d96456b1970244d51750d5285790bd14a98b4e5f81fad396b2ea285791754c4b132d4f)
(k 9 15 0x16f1a709561c70a0e0bca4a354af8cb2fc3541b22f5a506cb16afa4aaca6a1da3441422ac7f2640b924c4d8cb3b4558bd1aa5f82ac494d286a9256458b71c2f660d9119109b126c98c0b06bc82d2df9832d66a8be9a532268b16db84c8ed1563023458304d9c253b4e2b8264619923b461c126c3b2209b1f465af22d25e44d8c314430c9295623e6ac2fac88af98334abc9264c9aa19134a328c91bd3c40990ce49b161e2695796ac5c9a2528354b29256645ecb598909331247d876d4655a70c394e14e928d10dfa4a3445382bec8ba66fd8724c14ec385b87d0f2285251a24db160fe16e1e49b0ca93234462587053b2a0f2888d169cab0508b7192d78345b9302c38444ca932345b724d793652f05acb167c658584d51611b232cfd60c57ccb834cfd07dafa284559aa14265b4eba838ec1ad608732c21cbd16b30cfd1754453101565d4b89b20c5544d169cc394e0c89562f4d916b38438462cc88a8b4a6459514abc8dc9a5322b89b25f5a71fc1b21d45e4a53544c8bd1a709d14a2d5311424386ecfbb722942c262baa15135414a9a9210d5132a8b820bcb4aa8a22d3854511135191332a8899705c72ac1921426a9352c210a4447e9754c5a738e4db06062aa24c8a88c53f418a4282749918b0fa4299206717ec597a6c814aa897505eaa2bc8fa0d58f2bc85e92110ab498a284d524d2f53c60c484c1b4e195484b705e99618932db53161968385b4bab4e5ac0a14859130a65a162d620eda8b590716ec5926af8df9831311891b25a4c514c60c5d5b730e14e5d4ad821c9b60da719c2a49096918a17e2c53132d4f18b33e6dc37e5895f61d1f06aada494a788fb2229c1c23c589030edcaa26258b060d213545eb226cb2a18932434ab68bab1654829e649aa30260cd1484302614ba92514e649893c5c11910354c324a1fc61ca76fc8f98362c61c8f983585694bd4d))))
(br 168
(br 167
(k 9 16 0x18b0932b6439bf2d62d630ead855aded394704649d01f4ab5acae9613246e4ae9ab2d6bc9aa2c22225846ed790529a226a7090ec382f41e4e10ab0fa28549232379aa1786294ed38bc869c50ada5e5112c2a3946c1813ac19ab61c0bd1566c8d55e44eb4e0bd364274bc9aaa385c83244c8a10c30a12f4b93f47985e49897a659a643816b2e44c97a3b4fd04eb1628e57cfb05087d69caf9475e4d5255751750519b2344f305e8a31a23258b18a9291109313616f3ecab15e1e65086285bcadb4e3157913a0ab64c314bcb06a39460a3b765e57515d2fa4889d254d55641894c4acb2612612628c558f31964c49d10e325830c8b160f324c55b261112c25d4b5b163786890e57db70fd1460a5274c506a8bd274438c928460cb7993087196d5864a92bc86585e8c514a7ea62d397e1da344528314992f2658c90bc8d383e979322518cb5d4b5942169584694b4ad6629aa9085b4c496964c5d4c696d2bec196b2fa2ea2d2c397d3062fa6d424db75ad3105f4b092629c5a4b0b56c3868849ada5a5930beb6eb58634d28688791522e56d312d385cafa585833146e45c4b0b7669c5d460c49b0ed596b03555932a344b5b6e306c38c18a3ab26ada764d7917108710630dab32603f5652e2132355957bdab17135a5f4e594ec385a4b2832ab49651ccc8926df8312dc9bf0caaea1a2325657bc936adb762d2f)
(br 163
(k 8 12 0x352908ba8c89614bdab3460c8a9aac8bcaea2f297af614d68cac97557c2c2908d514ab69ab4bc64424268c8f5856f0b096e68d5f0ac84c450b4e97ada0acb9ea684e8a52ea97b22bd85ed4d0cb0d4932324d55d45d4b48d18c5192caac2b78d198757d212be033063460cb5d4d38b49614bc5d46044c5652d25849b64c1c117215661ada97b46c386a8355912daba888ab20ed5b4c88645690e10648fa284d55b4c34bd7b07925e5d47d12a4c4c902848512a7090e1313245092612f1f45d5311f6558156519c21921465585652128228c7b354af60def04397a25e6885a450a5e70816e508fb2743ecad16f2f42ea7eaca061d752b24cb261ec132c3a5e528888bc84cb0e9785495d07d87d5d49d2dc95324eb)
(br 175
(k 9 16 0x69c3b4cb0bc9815ac5ac6a9791d6ba92a06589b26476b0617960cadb6e1923024c8ed5bcbf17906a925644bc98b172b78ba83246c8c55bccba4ad5ab215b5d4c58ada420799a23997e255072ac4db163ac156c5b8ec186d5a334e1bf31669d593064aaf618311f585ef38e0c8a3ed1856d6b21cc36dc1aa3241a95ad6160cc592a0b592669d8b2b63ed2161d4d06590760c2fac59791ab41c1e6c5ac21c7316c18578c36dc56ccb849b16c3ad690a921a9534365250b597514a328ba8f28381aa3656b5a46944394d1e42f4534d53c59d1870705a335ebd9877bc2b44e8bd1322e4274790ad3c4c31d6478534d53ed3d028462b8e62c344eb60c0929ad1a2a6b1619275b7e0d6bb23aace8e98b96c58b34630662c1b174d8b30668d9171d8703e8a126c5e4ca8d1b7e74cb5986db82842842857514a3e82947d344c30a112a14a398bf1a522a3f4294c313a21cd10628a1096c387bd87096928d13658b05e97513a28452992314eb6ac9318b04a9c214230e478ab1361cc5e4648ee6a9860bdb4ec586dcbeb22356c5986346356e38655911726ad8b61c21d6b2645ac316d1b822e42f64b85ecb713a2b47916b3125ecd1956ca84387b6acd147d2f)
(k 9 13 0x5b97d17d6fc69c655d709eafadf9861751a70d39aabab0e61a3e2ea156354384274d530c6ca7a0932dcc58528ad9aa61a421876445382f4558e10fedf98615628c316db8e2b0ee390e9782e46cb4e0c5af23c8d95d430c1aa61b4e5ed5900f23249330dcf0e190e30dc70e10384876458b0791c2354c361d2f47d6b16d1af0c91f661b221a760cac8928928d52848f8624b59aa7db22e3805eaf2285a75d48717e75820d6b05397e79829d7928c3550725595624b58644a3495bf0ae87e9b216b5e485b225185e8d512aac96e0fd1e6c496b2ea1a29290ec5870972324c08c4b2ac88ba95930c33a354648b9564a123ec8b8e1952f22547d5d4c18bf324eb23c518c90a32ac2ac519e60835acc51722844e9e62b81aac89462fc13a3249917aacb7e0a35d4099364a31922e5592dc0fd5acd316e3cc7090ec5a6a09b17e09962cb7364768c318338405e97261aea2ea6c9213067ea621e22f47083ec9d11e6a87982424cb2a6a86a9c25785b82646ca4ac8887092ad23c42b4484d514a21c79674354fb262e38688ad14a2f4eb4f56f))))
(br 144
(k 9 16 0xa730612626c51ab683b0e062d8d67cad9a60a135434ead90b6bc7daea2b66a43026c4d4b7e42d8b1f6c3abe0b89773125aced3f4142274569b22f2126ac9aa0c52f2b08c9aca28587055926b4a5e1a21fa2544285a58b1f6569920adb4eba9872d22ea61d8b3554d53c614b28be983354146d386a8d1068b0ed39e630eb0aee1562b6578a70d3ab665cc30688559928381f4d12d2798ad8ad99561c3cd693557706dd9930ec1a5eb5817924d0734ed58ad98b1af2f262d991f61890d29269794a5842b44c96ad5b020c329a58466457ad66aad208769cb08f36c4b58fb2f225e625d318965c1865dc43b4e5f55b10c362bc8a10beba61ab6c42945a4d511eecb16978bb8285d9362c58af3cc7045098b5ac9361d5f06a86aa9a0ab354b69652c21a258414262d5f3549314e97b0e5ac18b5ac24d2f156316a69aab4a9ea496f0ad93230665c0ea2648f56cd506a8c496b3cd9f5bc32e655750d4aeacf86a89361c5d42d63546caea3eb5e3ed5f4f42d411e5e4993b41324780fad49791e447aba1932debc8c98a12d2a7ab26a82145a9962fa674b49aa04396a7680ea5a9362bcb718616e2de2d4654992bc16f32acd8ea57cc33548f0d50b7987344b7315611692de05ab0e6885c9a6325650b71aa04ab2a30cd105490e30ced1691626a91e0f22a45c98ab0856cc18588b96148f15b0c9614a1169172264c505bcc9aea605a72be60d79574fd175076aeabb86296929ec180f22acc52fa1866248f58421c1925f45a8aa4c8ab595874bc2c2c09750ba942315932be2ba5a432aba969325831690194af2dd6509eab632423d610d11b2325656bc5843866a8c55a59d1654c58753547)
(br 138
(k 8 12 0x79b261623546c9fa1a63647e828d793556f04caf21425e97913a5f4991126a8509b2ba81ab142498b0b066aaea97813ab59aa0c09e65f96a13a13a58af630629e57cbf5a5490a106a8d969d7506aaea5a41425a4b112ac3ad64bc5a4142ae96934c2920d35ad692c45a52f61c60d59312644b49aa3657557c5e418769d79284284c1aea3166fc62ca75a54f5340b59e6b8abe0cc8d95c45ad6957d9d034ecfab6b785bcb51872ea34d5b17b2ea61c9357c8f009d69d112d6b785bcba93a5a4a69aaaf9f69e823cc31f6ac965444978ac8c494961c564589a6a6853d590ac88f2d413a7db22b0ade0d31425c8d90e10284ab2bc5f49d28c664a485c850a224e94d2c5830c297a2f6a68d95655d08f0bd2dc618284e121c23c4d9615341f6b096f0d91aa2959919c29a2d4e10a31626a95e04396a53d9334d690c30c8843895284b49a65e85095d29e6c8c48be932364508a68a15a42faa795d564d55d547)
(br 180
(k 9 14 0x13d29a062ac25ea8e0b0aea16edd82dcb564c21cc18c34bd4714957cc90bf15f30ec1862d6f50460cbc9932c2a38162ba8c9abaa382bac3b1660ca3a9a2c56f0f353cbb94d14d34ac18a78bc8c951d75504fd12f13d2824a8b114729a4f424cb113d29a2f57515427a2c55f13d2821422c5752f46dc57cb594761d4d19c2b414228ea68c2518bc92a17929a3e962579e229253c53cb127a0a7962a38bc8c95046645ea7aba82f23b88315624cb11491425f95e0839266ad2f524a393d57c16eac8a3a5e4f4ab05e5992baa085e58325ea493d3cc792d4d5062a8e504a786a96228e53c950a685394160c5058527a4a9520478c55846ab0629e9793d0799072c25893d2bc11151d830a3a629793d1e4b538417a9780faa7a5ec581925e52f29427a529aacc8928b70a794714a4959127a5185399914f0a75358b4bc53c17a979e214acc86accba9ec5aea2a853db712f62ccb85bc53d8b28c24c29ac594297b0e14a2fd9919c674a78a394f3142eaa78bf5e4146a38c2a824f56f0a6a5e28212524d4f6ac32ea7aeac58648a087d27a494a515924a628504a4b1624a2fd7918a6ab323c9b214d3142eea097a16b5e45e54929a5bcd507ead63cc53caf91f53410756ca794d14d5ad9f50431456857c5596a6aa9251cb10b58bd3f42f4f30a7b26a382f27996b53ca3a8257c51d4d5d419221c5bcbd5044454715f29ea6ab22d61e63556f0cb51c2f441cb588f6755f4f4d3)
(br 163
(k 8 13 0x2c24441f63c8bc95e6a9650c397b0d570c6c93a0d53ecc991f5846245ecc093a61d4d28c1f65e4479aa3140f26148718733264d793f42842f2284af354c2a2214f35462a9a14d3846a8d90274d53ec628a116164d770850ab0f2c98a15e4524cc9893ecd514d3154f28c322614bc993185285110ed3f415ec4979064b26cc9aa4ab061322e404e9f610a5090e15a2845b92a649d60ab17a7e864c991961fa274b91925886ada70bd142c991109932c8734c07d5e44c95e3322745e499050af23c946047b12788791893325e4fd254d514f0d51e44e9b2ba86c828c8f8fb0a15e4791a72be5bc8f3541a51425e47911e6a8ba8ba91e2ea5093a2f264cb51b28885e59318a1a21aa324c08d15e4628f10c53657b53559)
(k 9 15 0x518c398301aaba98621d871871a61aa3657567da70c39756a417567d59274316519b2b5a3e11f62cbc86d5c70d55643cd8315934c60dc378460c60c60cc8b3eda9c320e23ed3aea06aa3e2f2c192a2f2604b161d5f0df99f2eabb9831d729a1aa3658716e087186c3861aead3a3e021ca169cc1aee1b22c45ad8347d5b16b2ea5641325b4d506a8ad2ac798992fc664ba912264d51c20ad1e4d928da50b69aa1425acbf16216e5d47892a64888a160a10a12d4f30b54442ead385a9a226223cc59a67e90eb7a8233e306c3817e83b4e585770da8858c973c18a5f50b2b6cf86289d565770ed1aa0d567cb11d70d569d5947d6b021da7444b58b594d1e6c183cc8396b60c3cc15e498cb60dab06d465ad6cc9ab05a94283b3e5f8cf8c4b56acabea482749313132c7986a8c91fa3443449d03cd936947960c1b22f511193495590325316957503f56d24c564beaee57c28d6f03549d16a17d654659854c5112c215e64d4d60dc70d31c2314928648694beb067093a09d28c649b217519c28c29a445833849d0bf0bcade56d7534dc305f4d518a4e85e49d534d10142ad9ab2de6a8518c93657508733e10e6646c97e043942ad865b56ba9a67e8c19852fa1aa53492b4a0a32fcac85b4c2b06e187d870942c892573c1623546716f172799a6262524bcb321795bcad8798ed1aa60c644d9755751110509461ec619aa495ab1e5a701fa624a156cb7b4e5941362f2498ce18a4c4bc9e61563145e85586f3545381a2bc8c51b2c997d14249946c18d395f33e1c121c1fac985c8a13cc9314d1a23f4356bc84ea926a94618a2847e996c19621b20d927456cc1b8626810e3b4619722f46a8c9184354649e2364fd0d49191aa09d3cc6a9b2ea830da710e57dab1e57561d4f)))))))
(br 152
(br 126
(k 9 14 0x58821d410a78de2d4b12f41772d4ab0beaee5045882c4793041622de53d892ee448bba725a90e14d16a5b4a091254419d29abca965447929421c29e544a52fc52c64c52aee26a588f217721cb52e4ed05c94d10e5885885898a029c43afa58a9e0a5ab64c8a594f2fa58aee5c9e60992d40ad94b15d7718b504b509504f56f29eb596a4d4b121ced0b4a9e10ea582654f0990f31fd4b2fc1fc33afa4c96a51c5093914716ab490e28e5c9622d22fc58824cb492a4d8ca8948892d2ba90ea097a29a1712e4b497a16225269cb91da0a09474a45caea52cbd2541a44a85388713a4c85ac8712a5c84c8872965e861cb78ce30e53cb795b5acb14d453ca385ad6f2c656ca3a7a1da908a3a965a986698a39510875ac544fb0baa8e52cb50931621ec032afa4e8f65c85347b26c2ea2d4b19692c45a52f1695dc8753c5a410ea794b29aba8b79976d4c6baa328438b73ecd58cb9775a5751770fb5f4b8a6ab1a821631264d88f2f45051f534a926c608ea2c5750adae208f5d428e47afa5e83a97117a23d412d42ee5f55b2de1722f55105a9321872ee9793612f61c8f58d3503f86156914f296ba962be92902f57d0f2a8a6a2d21d569c356d3afa2f4b4ac6a0817aa8a3e32a5ed5b08f9f656d635349530c1770c55f54b2725455b14f12f17d53d515ac53c2e25f59d312a58ca8beb12a8ade16a2ac1565e8b114f27a2faa096a4385f4b50bd2e254460a6a2ee504fb0a096a9e93630a4f456d7d2e5633b4e903cac651c4bc53428eba94d504a52ac4d42eabb95129a0a5a9eb8a5e529413cc2ba13ab89355dc5452f14f2b651c5d4ae8a7ae24d57716929e97861cb1a6a5342c660ca38ca2c6534955d54126c2ee3d941058d752d2a092a1512c6ba94d4bca52f4d9)
(br 118
(k 9 14 0xb897d29a16a2954929615b29e5bcbbafa37e9a82c4bb9960873052f2d413d5f5a52920bd156a794d59429a3c8c94d40b12ee6592f52c1d235697acaa79492d56360417741c88a9610e2e42551153c47c19258a9ea682eea493d21c52c26c5ca8259461a0e1812d6bb84f4b92f2b78306bb83c96265a9e8896a2221721115dcc397d52c183504b2ade9e888a9e659222ee314a689ab225f427a53ca4a22292b596a2ee5bc2ac43b2629e5bd7d34c64982ae8704e93221d2a48c3843aca97824da714d2fa8f92f58c07932ebe8b55b54b1a72caad862862ab652462d650beb3eaeaee9c81775f4d35945f45f46f2645589b09eade4bc9c90e6582d6326a394f34c29ec997d58d653a4b50245930ab10e2657d194428a79471474f59321c5594929651c2c53d21c32cab5f4b50ea608265652ba628a394f2b65bcb18a494f5ac58c52587534a518702ad933a497a9e0f361cb7a8e574b68304c3a9e51d4d3252106196558c182b28b29e618d5ac1362ac51b265ac17248afab29d2a78b2a8e0c9306a398b1350c594f60d955ac53cc5aca1325ac529890b914ac584f5a503cb029ab4e09d2fc314624a532d7d58d2f0c496532c648625350438c1172c88518ab312d2842992b29d217d163192c4b4e595075bd51)
(k 9 14 0x53c888bd0bca9656c316ba9215aca796329453cae9293ac3121e4a3853a5ea88b592f05195b2c4a592f61d390a12ba5ac544ae8f253cb19b27082dcd3ac652c1071d2a0ac656c654b28614c9afa0b741db534eb1b0e8785f5752d22222ea7498659469c6156b2222ba1d2365635d5415bc16f30ca0aea065b0e60d75326b4a8e0f12fa5d55105f453b0a595872d61b23c54158c64d474bc08921cbd16e18630e51c61ca395b2d6be8302575112ea43ade5e9a62c60ea2ea479622de51c3c93214b5d51114b0b7ab651d751651472b6b88b7ab26089d043b0e0cba824da0e1862dc65cb590eb792f58cbd3a4132838c996b20e2c65ad2f5a49c9c25aa7a16b15d03a57d5955153c979e604ea5e574beaa229a574d938416f21c55852cc941cd319613d58c649d20bb8f2a593d384b50a7ad60a7ade608d95d414f3056b0c114f5dcbe8d9505750beaeab7a822d6bb9e2748e93565d45c97d53c0e95f4f15052f0be93d3043a4f15356312f10729a0a529d2f63453c25e6c94e5bd811070c30cbab2a09e217d2c4619824bc4bca09b2baa961632ee29e5dc788b794f2ee60aea658f30b5a8252d07085b0e302a7a9aae8b58749915bc5acba8e932221d4f0b794f1827499242c16f3c4e929a61830eb298353c2fabc8c0a9e27a2e58758c2645384c90e30c654be9b753d6b4bd512f535)))
(br 117
(br 112
(k 7 14 0xaf14e9c82725bc8892f23c1e457cb791e6192f1365056313a52ce92d53d04e9964bc6481623a49113abe853d7d1e4c515d25e3a45b45782dccbaee4bd634e4b54d44e40575875a4b114e08f2544e986a68a894d0b711e61a222be5dd390a69321472be4388f30d2f2843a497853453d512a4444af2541624bd4f14e5e8a79610a9132978548994447493a41852d392220a5ab27491114b4bc9d2d515)
(br 100
(k 9 14 0x29a07b282788c13a41e2b186049929ea8a5e0c0a9a12f29eba8bf5449d14f08730cc12b408717a24c5baea748a794103b8aea5a5e5a82ee3d8ba95d09d564b74dc182274bd09d16aae815c274565951ed9305497a0f66249d2dc1f452b4ea880f2ba8568bd544acb4e0b55d4ac96ea0ade07b3a4c5a9e52c2d258c4e84e814ade98958da75447f0d5aea1752f4a6ad209d58ca7aa249a5e928544a78749362ea4dca6977175242a390e0ba8a8a6a534e953c5d490a8e498a38a894715c0fa9093724c3f64c07d13230d6f3a42ea15f5d4935953715f5341d25d49318b2ee58d37050ada1f4448284730f22259518358cb4936748b15bd4105444d90eba8162baaba94858817a142b790eb682f23e90ecaaeaa08594ae93230d2151cb7027452a8e57cfb04d56f544a685b4bba82a38fa29a07d24d5d2c415a2be5c8bd26c3e8b2ade57d352b457cb797227595302a89d20a55bca7853d831d25cd4d05dd956746757329e0ad53ce951d2105d47f5dc8fa963d8b28b89852ca4c8b2986024dab1dd4f03f8faa5862563163126c38c39860ad3a42e23b9831f54f545350a79895d413252b0a3060c330ec596d5446154702645762d4f59462d4d48430e34e61d71312b18b2862cc3ae2625512d2a78bba9692821d4714731660c50aea14f28ec385296d5d5690498b2b06a797b1ab2ea2f6b29692dac5aa2069c8737e4d8c31fc1842bb0630653424a5357b214508a697b6249358d414bcfd)
(k 9 15 0x9d07da8e56a2a13a16f2beb1a7a5a9d21d22ba3048714d0a494d57c13a3da8e7d853456b02a78a496a0a38f67d82beb6a7a524a691e68a2a051d4d4540a6b2623d19282428cc8ea2d565344fd2c4296be93d18b1f6a6829c97a9aca85893d0deb28528534792b252c9791e9284c82bcb78f62de479624f429c478de4bd1509c8f207d1752b4751320c12c4093282ba92f58c754f427a3a899494b502fa5347f11eba9622a421c4795106516e545752b42a2be94d0a3a9a569422d5150329322d40794d4a09325682e4930b547c16a8f8a6926af8a8858c4d5952b45aa8252d6f23c21c282544934bc58c534af9262a2505472dc52ca88b1a9a4794207d9626554d0b916a9a8b0a524a9fa7498604282dd6f2bea8842ad27d9410b789358c58c4eab216313aac94b604b54f406126c16f2658b12f58da9594ba828e53cb7acaa882a8b510ab1b2a4a4142618b54e4fd07f1590f118230c5baea161534136265a909b112caa827eac62c69c812f29e4db5218634e3d97217d09353d2f1862c6a0b2a7e81ec992ca30d97545350b495129a52c544a5adec082a258ca910a3f8b195124c53ca59515bc7d09793a5a4b7869c5b92f58c4e96a09b10621d6f3055949413222a504a151c34e4bd6314714158d771fc1411fd771794549a92552c3a53d0fd0fd58d415bcaf8a08b50b54542d4a0a7aa3812f655352644e4b52828f90e0e913d142544875bc9784392f16aa396e09aaa21321f57526c5bc4a48a93d175505471152a2574a0a3e41852d7725e2ba5051f25c7b32cbd)))
(br 112
(br 138
(k 9 15 0x15d1742d6ac84bd4b4d4565391f412f53d35024ca1106c59815349e85894b053ce95350f02d24f49521cb10b13542a4588a716e9790614b2ba5ad35272061ad253cb11d252c604b4a5ea694233b0e1112c251d592721612d6ac8a5a72b685bc5bd612225ad59010ec5ad657d592969c97a15951c2be5dcc3b12444b0a964dd5d09911e3143441eca720c354618b1147062ad2c1851a966882bac496b254589325586a8c314e50a9a0d51625aa7a57826cb51863223a428e51a322f2464ac8e96f4c3a9a0ac96a47861d7d16a74a7a29e0565ad5acb0a9e9a8478c08b53a53d5bc30eb684bc8898625e5854f14d3920f3222c492f2c248af2ac8142bc9594bd3527aa5823d8914230252d990af94f3022654d5e45342bea6911312c08af86a8c351c8f2d6ac84794b0bcb5a34457c8f53413451cb791e79a32ae83a49eab618757cad897adaa6865d5f2ee11e14e689875b54b05c9422ee5a8ad861abeca8c585dd6d664316d696d27a5a8538c5aee1728f830d1f43da55ad594e49d0c5abe2c25ac74a9e16b1323544e58b5641ec478cb29aa584c94f3a465026cc5b1230c9d1892941a41b499122294d50a71864bc29c3a4c3564344b58c318910a29d2f62c584b592f1d2a7ad211125465af212a628e953c28c748a7a5e3e862d2f29c28c6a8e930c5108f8c556432c79a9632253c314c5ada18613229d8b5352f27a0fa25462899097a9e4e9d2329560a78f615e6a9e60a69326058718b15eb58979a22faa78ca12f62c0fac8aba1464bca715912f10a3557953c5105e94e12f62cd10519aa4bd4f5a4830518e960428c7996b62c52c146cc94b1f428c9935428e56cc5a9a1474445acafa72ac813a5188f44428d3952c254b58564c58a32554d3a4c314f14e5ac14ec5b3a053b0ad68b4b3a5e8bc86196914ec5a9a2965ac6654f5b52f28551)
(br 154
(k 9 15 0x5649ea5eb18838c39ab17279a961590c6a9e504a6a5eb193d14d0a14bd4b3642c252cac98a1072bc4a48c8f36744f5612f41e45082bd592962de9ea0e2b253d93062a9e4f56119f3065bcac93d5acd5051a9a2e591192bc8a6834946378a6986508538839864797a14b2eebe9593149e826410a5bd4f10729aa58f2bc92905ad6f18a3c851942ac9aa4e828cac8952845e8c536417752c9ea0e26e5ac5656f3cc2f23c93d16b564d52d55d0748f60978851e57902558b29ebcb220a71f4c92745c8bc8b58e962c5ac578f630c12221474ad6a081f58316347c5387490613a29cc90a317250a5e5e8a58584b58e953c7b0790a7851b16538992852f314326b79410c35acbc8ac8e925e282575ab0e92fa9eac60ab079ade41b225044dc30d6f126518be824c7957420c5bca32fa24d4117d2be61b56c582849d2ba25ed58b095d09d2fa31a5f4a156c1e4931a75bca353cd55445b4ae883ab65dcb18b595b2e40a118abbab651821d6b2c623c67cb5b4e19f04e98667d0f5ac5ad6365c62c5acb18b92843326356b315770c098d31667cb1ad65755f5642a2c581e4186c3aa2c58b557cad8adaee1972fa61cc31952f25f55f1952f232e5e97d5dd633a4564b098130e2a218b544a4b0eb58c59732a21811722d58b2dac3abe2d661c17a284c31da2d47358c6fc3c9632d65dc7f0ac8f25ac18a2f45c90a2d447ac653a5e2b22be58dc109b2e436ec58578b69632e5771fc29a634bb8bbb2eb6897ac6538af8bc8314a316a2e5995dd5b52d39)
(k 9 18 0xa11e447a9614223c11e4e946a4828c951a22da254790790b4ad626c4517a5085dcd1058cb7ab252c7941c12ab184a8ac97728da55ac7d069d6f2b62b2a39220b7ab224cb114752cb523d4101e547282c188898952c142a39415b42bcbc89b94b1e5591470a352c146254a58fa30ca10aca8e52c79275290ad9771425796305098b42cb1818b2759f664a896357c5cc2c6c59269bab29c81ed5114f2c66c81463c9a252c29d2f03caa22be57ab20b15a4af96b29629cae8a598925ea889d15929629caf62c16252d5f1871a297ac69c8674629791e461c12aa0ac66c8499832963069785ad8b365510ac8e957c9b8b595f2c60d18f22c55f56431661d5f0ab142b1a5e85833e635595aca5862d5130eaf8c59872fa6556347c14218569479564b1ab69c9aaa685e43cb06152748c5a8205cd810caabe5ad8b6949517d2a2162b198a9c85243154b0528f29794154417a2a43c83c98a0f2274b54bc2a21463c98aa5a72b684a83c9072d49c8949390a5a52c28b55e40c59e6a096a282c882c47916ac191e0b18f25894b16a62aba7685447914a2d42dc5289c96a1b25249c9aab180f22d4d5274b49390ae89d04e93613a618f26aaa217a1e641cb560412a5e8b489c96e5a89b85a4792fa2d5071515bcd558d9d030d6325422426457aba1515649d2726a84e82825493958c1225eb3a4a82bcb193a6a9062945a461c57a722d60f32745bc9b95eae857a72ac86192f0b0a8e5acc4aba5bca59864e497b0e2960f351c3cd375749d0a396f16e418a38b730c8595ec0832e57d0767434e8392f60457c132d486aa92838a496eae832ed4abe2be9b92f4e5632d48f02c6549daa885acc39864bc3065c4b595f2fab18795a4061b02ca95f195564c297d58c4ea7252cb509c93a272274a896f58cd53a53d)))
(br 167
(br 92
(k 8 13 0x2ea1795d4b28c532c10e3c80f265c8758ca919615a3a448aa2a095d00f65e92e628fb19228462c508588589423ed5d4642d64bc5ac322544c29d23ec995945943a47b2d6ca992909fa1fa10e3c8c50f30c31e62d630c79af27e85e8618f33f4a10f3314d302ba5398a799b20648bd5dcafaea1fa61d2f0c30bd3c46c81e49316a1e5ab21c299261cc4d9922c25e8979867e82ea7690e60ac60c91e6264ad08707d26421c4c8ad0a112e186594991f4c93f465c428c31fc5189310e34e24d915ac1261ec654994bc21cc33f4bd0194990f2c88c99831ec9713226cc90510f24881e487304ed544e94d45ac2d628d650874d4fd25e1595f45885a8132bc9421945a9fa2b5353a425eba82855126a5942c2bc96532cd32f42fa5895117a888564126bcaca2b2594b134c165264604b15f4e93cd15)
(br 82
(k 9 17 0x15129a1fa244a8a822ca6accaa421fa4847d03caa2534a484c879484c501656452f1a50fb6454d484ed17d1da5341e6b48f1315250b4a9215ea68518c12225ac3e92f05192f2ad7914d3ecc3454d104ea4a0bc8a124c3da5e7e85345343ed413f49292a0c53f45a54d24a51806724d2562c4947d0a889d1ecc54bcbd0a894d12a7e8494bd29ac589294d056a4a534ab3141467e9153ed110a69fa14d3f42ca9794d4958b0aca4a454a68fa29a12529aba9515a44e8a68f262853453525029d830fe558934d52f284f33645f4484a09da099504fd0672fa60d4d18d0955a45a54d4942a2d397713c3784ca5e3cc9312e0de24cb496f28c4bcca897ad228c9b02ea5347309d1bc2f28c2a252c6f3cc0f24846f07915c292a899960d2f2ac7d1152425ac2643caea2d2a68b482ad2f1692de5fa2a1da3f52164c1faa09155f41469a959159484a69690f122a5bd7d0ba96928e518a692a2d6908be026541242ba9fa12e2ad1516f10a9aaa23eaf20935e4162ac97d1f45681268aaf225eb18304d5aea2f28a97d2a21263cc55b1a3e8624d922a56a6a16f5f45bcad0c92c6b6a4a093196af81dd7d095654c29323cc25e5d499504264b79ab05d47d264798ee9a9fa10f60ca38182e0b0656d630933060c89260eec1b4e1a760d475d4c3a420c889364cc3a8eb4a9a5081511e40f2c18ae4b80bd5128c398a21ec07b5d41e41da3c89d32c398ae4b8a30768fd1e44e9264c85188a82fc73544930f67981511e5754841dc6c8f107d15a2755109328d351592921325a55145452c13aa89262b252d6f494ab05097d2925e51518958c24d69065b120a498960da719351c4eaea35228d87079187312a3ad290a9a62813a5b4a3162ba806d0ce4a8ae4d8ab58c535693ecd5)
(br 87
(k 8 13 0x21cafa4a0935ac5e8b589530cfd19615a04b2c4fd0574baaee258b48505772fc5a4b15e4bd1471595dcc53cc4541f629a62a2a29a314fd2c432a4a8b0858a9a4451505193a9298605e5651ec929fa649a21930ab136c187315c3264982d2575932c64985ad5915d5258315cc505ac7d32abe8a495932a4e8ca9fa18b0bf0f262ad2a6b6e03a89e5f9261263e9462ba3f43e9e615609d2acad9465ac4544e8fd3cca10889611fa5ad1526a1110936ad831e6aeaf20ac9691ecb5a422b2928c1a6a2d2183574d1524c55dc1775e47b0a13062b858d830adb3edbad62a25dcc38ca96924c67ca596956cf357c13a5b4a31621111e63caba326a685057518929a909fa29a57461cb08c19fa90af21495d4455590fd2b259460c34a3d8ea1831f4ab57461d4d484c551cd5)
(k 9 15 0xa6814e3e8a10a12b54d18b15969d2501622f5a721c2d258926508609367e8ce1352427e8aca4a1823f4928b7b2a0a72b421c539fab4b161693045d4909fabcad60a32964bc4bd2159426c3a8a31f616252c5192f62c5e47d8bc8fb654953f414ea69111112d6534fb25e13253497af28a897852c6714d28c9793a3b52534416a9784994608c8238f2518a88aea42534ab2545684a8a325e4d856490ad62baa684d85583c94728c955d42424996b4bc7d5e45341f451c3c89928d7505592a2de51ab27d80b5a9a5d4ae84cb0a909263385d452575454ae9211d4a689956c5d4c48a6975484930bb96f2baba8fd29aa394629a1755443165d54d2d629a7ea4249a5e509aa05a5472b63c8284935ad21048879544a68b503caeaa08c08a30ad5242e23eaa216b144648b55942b6ba987302302614a397518156c79535213b40c128d750c116b3c56307d0b79425e84c8b09892d65692215f1225689516b2f4c1545350ac96a2a22de08715658b1a5a8fa5342de608558a9182a89da32e5bc508b79822c65a4b52f5250b513232e5acd50699512541756ecd3b2e1592c5811355ac7d5f42d25aca105a4b16049553432a5d45d4b4a9a2685d54d162445810bab2e32a5a55b1955bd6b2b51508aa9a0aaa092526a2de5456b25e2a217a3389a8b4a829792626a4944d4928ea28253421cbc94d4d45d54732a3e94603c8a10eaad98b28c07d5d541163495a705aaca0a116a4987730ab182d5636542d45ead2979360146509515d47d0205751f5955042ca3e826565605210439951f5352b426a588bd1322c65a54d30229aca862cbca9a1695d4a6a82544544b7a6a3e8a894d2fa0f29a85e96134a655411a4953f4e9))))
(br 172
(br 97
(br 106
(k 9 14 0x2f4608b78d392f5b4af8559a732a5b45e95f275510afb162842c62757716d13aaf9260bd5acb98b189d5dc9b8699512c62755f65d3916b2de0baa82b7a6e1115ed470674794dc2f658cb710b23e71d6b4e4254b58a113a18b5ac7d4855f5dcc28b5a9252cb7824d772e633ab7a6e2ee284b7a8e2965bc57cbba6e050b0abb87daf65bd475d5290b592647c39abd8bd96f5d5470b6abe2d68fa721322ac2645592a28c5ea82d3aba122146cb84094a13a13a518fa5744e92f16d2bab58ea12f2d65747d26413a51ca32f4a107d17a2da2295d0c29420a30f655ada5749d2242944882757d2ba4c8b68adafa3a85192f2f48f45414627497b1a2e65bcb58cf96b4bcab0b794b2c64792f12f2deb597a1464bc5596d1632de23c9789796f5acbd6e42ea3e8baaba12a23c3ead6544ba96f2d6bc9ab1795b46acba96b574770a8b565acb19f6af85d54b16f2e65ad5d0c882858d65d6b2e609d28cb58e95dc2755f4e5294d45bc2bca39a62522a25744e8ea28e4c8f213957c574b196f2645e96a15f5742f494ad22dea88c297d2deb18544b18574792d23c56f6442a2b5b1a1632dea8afa3eb3a0b1b2eaf8608f116a16e9b8b096b58d6f28e7d826cf10b5956488b58b7ac65a9d29e86fccfab63165ec62c68cb198b67cbd8b19512d252b7e0ca9c1396bab3ead824ce3ad685abe2be1216fd6309c9b768c67d7318b11e285632f685a5e1b757c32ae785e5a719d1d2e7aa25a57306f57928c304699755a42855d0c113aa88518fb1d28aaf6a38c28951a31f41a25ac99112156328558a31e46d05d4aeaf262c7916b1f64a8b9989316519820a13a45ccad96b14251a2a2ba5d4c284e4a892a15f2c656cb999f4e4796545ccc596b28c9d47d4d)
(k 8 12 0x4393d0de6085ac5088f4940ea47a7a5a8b58c088f1425ac9916211e5acb502990e2ac4d83a8a39324793a8a88896b1972be5dc57d6b4e42d623cc115b41d3514d2725bcb582745acb512a47b3a9e8b5841cb5926af8b1a6e16923cd396b5bd252f40558e2294a32743042deae94b15f4e4a88a894a4e91e6880da588c15f416b34c60962a685b89c969254b89622be3689914b272305155f45a49c96b2be26e2dc97869d815bd6302c64e47523c5596260a7a5a85a85aac6544049ad6b185bd6b32ea89e232a172b58af97758c2be65d8b545391510ba9632de509515acc14d40afb2e9c89788f58cb516f305252f4e9))
(br 87
(k 9 16 0x2d65884a8932ee24a51ca69627998a05893a9299210e2d62de51d6516b5dc4513922a534690f309319c2988706710e5bd6b2c4bd16b1472de21c7da2214728c51cb709d444c509b851a9a216a89392745a81265a94a13a5891e0830f6558b71392c42c479315253442ba4544b32a05add732a56d391e54d03da725ac050a9aae83da72b594b75c57183316092b3ebca9618b142aea8215d2753d0a0aba2743f0a093d2ac5e4478c51ec58c6287e079674a583ea820ab5ad3d15dbf06456b2ac2d45ea8215d16a0f2b19696753d2dd6f049468ca118ae38418a362cb74dc5d42c6a696d3440ce8fab78935449ca4a2725457924a5f983654b4a9a4d49e8a693d24a2deaebae1a20ce93ab79392d2928624c1ada6155d71ccb04f5d367c296ae8ba95d33ea693d68c1ec49812568dab57468c90926cf83a6cf8f619f316a693d24dd723c5744995b15b4dc62d351a32f69e96ef18285152a227a23cb50b787b1263c824c7b23d5d04e4ae96967c4f5ab24c5ecd189eb3e62d6f494f317b2de2ea4e4418b495d2ea4e4ccb4614d2724988362d9f04e4a8ab65bd350c19857045cc8581e43d932ad8ee2c2ca9695349eb6e093106a68498830c196958c6dd516747d03c8f620c4998a106508caa3ee3ad6af80c54e5295acbc81f45e96a2da5f428c1e4c524d3949449407b14692a96528b7ad68a828cd113216b62c948b212626a4a83cc94a4a4898a1071466896b14b2be192948f35e426c518832843d83d8931a26293a2f2314bd0a10931e42f278941093282d592a15f6b4b586f59d0f35e44e5c1356948ee13742c49946094a6e929412d625257d395a47d575770b496f32a8a85a4bd8c997b5454d3442a2a5af250418a5e59304a5ab39ebb95f2dece8af96f073d832be5bd211e42debc91f1422f65bc5e5211f5295d42f657cb791e2851117b5355d51cd5)
(k 6 11 0xa15744e82beae89d3ccb50b5858aba4c89c96f13923d410b5a8213958cba98523d412d6789d216b3a4538fb364bd05acb11952f2574b5932798a516e2d21472d64e49934cbd4540c2aa25a54113a5e8274992d53d)))
(br 177
(br 97
(br 116
(k 9 16 0x908c895f2845e9261950fa3ca3e02c48f156788ea1a55945bd7519416e65d7525e5ac594b587f1d45b85bade57c7559441d7d23cb122220e08761cb5ade5e8ca97d2d269c5b8b79a75d5412d42dc5585056f12211e26d5b2b45acaf8478891361e44cb2a2445f45a5652823e96a6aa7a1820431264796b3c40438b923d5b2ea608bb81751d479654af9729c95a0a69422acf114d17a9c9aa15b21caf819565d3d0a0ade3e95f5d49c96e2925056b1411729796a9a812f2d53d6045349ea4230e5dc2d5790bd15628257da95945953d047aca09562d815353909b94d21c5355f016a9b91e439771812826544f42e2cba8252cb91d5d51952ee139342afa7a535a95d40a916f2be5aaea9e94113d484172bb92f23e27a49a72be85c81951e495534b295214920ead87f2b455aa27684bc47a960a924cada9a0ea2dcc282e2af96a7684c95f0871712c44c96a5a5650c39522c54d4f45f45f4b29da1a95f4b297a1522c450895535391a50b50bd16a4d8a908f0fe1842a95a09361c54897b165bc7d5941652dc509ad1cb2e2eaadeba85b81d4b71b50fad3ade1362844a9b505baea3eaee16a16a5584a84d8950fa284b524d2f655411bf2a22dc508ba96b5bc2844a84a9621565345dd711f5bd0478b747c2dd5f0508f11565885097a97b5216f2dcb592f15f65c56c56cb094177d87097a82bbb2a021d5f1894bda9544ba847a962eead9729a9fa16e07907e9265b85a47d5ad77504a594d0ab05c4558991f4ca9faa094d0bd54417a2855116a04c8fa654fd1e2a09269781fa9c85b8bd16ad497524c2d69c8b715d5f0768fd17aa88d399517a1420c898d32a7eb4eea81d4589fa5b8faa094b5bd25)
(k 9 17 0x13914b16b5d4c10484ad0d395f2eebab2a9c89c96b3042d6b28b511e889da09ab3ea093905bcb49771f4b6a82ba857d4d484a59fa0b79fa34e5ad9f5042542f2b78fa0588bd69d6f5b5752969289b96b2de19f57d0716b29a15f24d076bc272535bf0b957c21c9b23d3d01c45348f1e53d13d6545449792129429a57c8f12127ab590725eb285f52f0c08fa1a45c9694f411f5352f0ad8f25053d6544f4978978ca2424f475594fd04e8a52c41413f45292629d2f0fd13a15f1e2cb93714a5bd3d2960ad13a3ca5e47a4a68865c2656f2d23e823d372ee57d3929a52c544265990af94d41c55ad20b513c5acba8f2a485acb7aa2049a0e4cb320ba92683a92d78a096f0b55249cb0e2ba9b96f654be841c932644e4d396f2f414a2925a50724c8582745aa92839391da4990b1f4b7abe12634e42d5f5348f0571995bcfb4f40d39956f4768fa2855106558b1429c969534192a68bd16a1325b45e8a88bd13a928b48b48fa9e8be987535070a096a534ed24c1a9704ba9954e51f4bc2d21e45359527a4d89116932a4f4950d485a94a35212a2d4a4b2a3a84f4a5265b52323162943163ca1656d4d23c544ca8558992beae8c396909795f2d2c59260994bc62c93634ada9a5085257509c92f52ca4aca01e5772d6ca85a96b59549296ae8a483c93216b6442d4bab2e292d7abe2ad3d19118767432a5a55f0a14bd8b02ac50b4eaf8508c58ab5a44ca5e8595b5347d484d5))
(k 7 10 0x1a63e84c8b295105496ebaa827497a0e93245d4282baa7216e6c8499b2ba9390f127247849ad67497a9a852cb12a2074a6a29613274aca0994d468a5ea89920e925ea894b2f4fd14104aa724f41fa9a89a9322a24f44e4a8a82439d24d89c8b2a824f45945941e5355442d457d654f42d469d39504e924c5442ea97a824f426c2724f49925c5704bd5116a9a8af95116a1955dd5b4e44bd3d02daba96a4e4795048732ced))
(k 9 18 0x1724d8252a39413f4a119da70a4b2eb58b795f02f4ed4e55b11516a3b54723c1fc43821d5f28e33865cadabeb58b496f41cb10a396f2be47a9614b2a2534fd0b5aee13929a47abe76a422be10e2758716f13a535474f4156dd8050aee94ab69c8bca822c24a54705ad871a75451f1510dfaf6b4a8ea688f97728e274274bb97a30ea6a9616f252534b710b047879534524948ad951204448790f6a6a725056b47cb7b4e09cab65249d07d42d771410a4941142449562f469d4d00ea1e43e99b284d293a5e55d4a5475d4a30948f22d467ccc94742c2d2afa9a32e056b76b4a8e5bcfb4f45342be23c558a15240f2af8a1535390a15442f450868d392d2af9260792d61875355f4e4a8831651b0ea5a3e1511692f2df8a8b4ebd85e4d9aea525871415dd474bcd5061cb4a7aaf89e95f5bca585ecafa9a44497a8e0a6a964bcd514b2de92852d471a62c51505892f1bca50649193f4534534afa964bcd514b2924e451d4d25e8a8face8a68a69492c4524a6a4215f534a088aaa2978a885194e23d4b62c294a695d2725443a8fd14729a29a5dcafa9628252ca8a5e6a89c8b795f52ca692f455790584c4a7ab788a89d1621895a4558794f5473ecd1))))))))))
(vacT 99))
(vacT 119)))))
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
(vacF 117)
(brp 111
(vacF 111)
(up
(br 103
(br 118
(br 167
(k 8 14 0x544a18c515214631c081514a318e418988c50c55149742413e658ba9720bb2644f8a314e08750c5c98e418a296315929ac99750a29354c55124a4b86584a9451523ea3a2a2848c508d2ea494629724b81724b8c758c4755120d7d3c419a518ba9516dc3f997514b190e1dc6381021b54528c16b2f6a38a75159f056925544b198e4185d4c9aa22eab1815a2a479236a2859492a8a46d5165c054a36ba94544c514b95ec975040a28f12363f90ebb8b185b58328ccb94e0a90a71523143e902a28a88c532e8d85d57d2365c92e1c329c14547cba8f230429d1b65c3965ed810ba98a494d15dd570b9152097302b1892aee4185488d8c15f4ba8474ad2fe60cbd8b95442a45ca4a358b191f26224abb95729cc752c4848d8438fe304fb)
(br 137
(k 8 13 0x11a3154502a466b4e59d755ed630c526aa385953129a9f9490525315b4b38594972ce15a375972da548ba8831f43b8830ca12e2a45721459cbcac25b8424b1851c975d50d26216ebca6a14e25c424b386928c2124b8a72ce2e45b96a62a8ab9858d65059d7b12e1065aac61a55944356d4fd090b90b74a428c5a85198901f49729d7b32e54a36ba825c5caf6a885ad471611b727eb38ba9515acbdb360dd28c58cbd91a2c69a84fcbd9465b90616160c35ed3ac638665cc999b19b2c253ace4b8548c999f2c69a96d15965c16ebd825cb096eb396d26a5e5755cd4550429a525810c117214d4a45c96eba815228c4ba6a40aa227e0b7215971612c62c64fca913f2c25ccb196eb685e4b596f5d4152d3ac69a8428bc8812a5515150f)
(br 177
(k 9 15 0x1724c8a70bb16a29c24aa892e468a91b72fe59c1760f12545398ea18788791823355116718a2dcb298518a848b91eaa894d25dd70bd8b75145145147abba22d5103c45a92a638cd50daf5f405b976508a70c8a122e42dca897b59c9775c2ea46cb707096a838c70b50709432d46690e2dc2d4668f131c8304d5451e25c8f51751915449aa124bb5ea08df8c49654fc584b69350b515294a3a31c2b2949352e41728e925335751352ea26a494c73c54308399a1b1335751e2a682d4286e397b0a969cb399aba85ecb919a7887a8c985db12ba9651894d41a12ea53b4e1d5685675ed0950411d0be688ad0b29a75d48e966314a916714326a4384d5091721662ec5c94d384c726410e9482b97610e669420bb9676b4be8c56c4baa521615dd3f2d43e97518a20478a122c28e952086584cd079079264c729c5dc5f4b39772ca0fa21c5ca3e0b76cc9aafe2b820cb72da35a9a98e17918a284d788e59c252368d11522da5ec5d0b90d23c94e2f64c46296d5fda725d455cc2fe0e78aeb793f16f16f27e438860948da3e86925c2d42c25b5b1145495b314516a485430dca769c1724b8709350a2a3a2ea5a8c119aa18548b5314a75dc152d783f9351524b83851f20c5e4b69812fe598668e107d1a75843f1bf2ea1b4384a88ba5843729cc70c71661412625a8474a90f23343698e53a0ea584d426a3faea514b52a208b29c4b829c97116469e20a196125218ebd92a598a1092975584bd8218c75cca73340b516ebaa824d4a884b8a726a6382dcb50a88b725cc7514f515119a5140995149a9812a4514cd1452d4a73850f)
(br 187
(k 9 16 0x31c5c90d0aba3a504cd0b93c49085b4b39c221e7a9c2564b685f1ea388cd1720b92f68fa8232e152708ad04195a5ca1aa2833415921d3518a7894152c47466856a1e2ce43c668e216765c8fa8215a2dc70843d652b259c8743545242d58a58cd0b993555c1254a46394ea5a3a3d4c105b894859ac252d6d4945cd1d11d10f1592d50d6042dc548d299766cb685496118a2c2315250b2af2614c08bcace8eae6152494fb03b9c21616846ccb98ae32665d495b50f51428a53492a8612e629e29f8564a5a6217b564b0a3a534708a694105b8b09412a4fb2f65cd6533433465ca90e69975cc2d4cb9f65b8cd8b09570b7735730ab9612a4669f632ea59c20b7296708b92fa62a8a8d8a08be93528243cb50a198e2ce5f41fd0f2d421e9a8c53c54505ed1b2a41663ed4121e5b9430598a114b2a56d16e282a1a4a66850d4527e18e55c2a54552c135584f109aac255cfb1652daa5b6217d336a193f2ae2867db468e852ccd28a3042d45b8c743cf55d45b4bd945062ab25842ae5d5912c22c262a8a4d4f116b0a15bc9f82dd3f25c2d6b09676bc2f628c9fa8a2ea5b55916f28a28a9fac2cda821652ae5853f26a2b20b72ced99cf384565350c9aca564b0b9a3c42ce594595796c4b69592c262a8ab985189716d0be0572a4a17545b428cc55f46685b4a318225c5943682522baae5488d9292d44bbaa05145a91ac8af63665ecba98a5b57d16d334a752d09)
(br 207
(k 9 16 0x27e4242c2a293f2965c997051a3e65c47c970848cd2a49a8a28b519a708eeab82ae848cd2a42125ca6a29a55c8d8264b3424e131c5d4a585b49aa9684a0e05a97231d4b08e8e11091a260460adaa59355845d49f8a2a9616d34a4954b27e08b1836f4a6b4ea2ac22d4668c114653878a0e26a495972ea1a732ea181e51f4d545236acae6212664638c11831751724248d9663124d579286b082d4ba8c15b432e3e98114b0a743dcb4d5595bc47484892921252084afaa28c123431c94952b6847ca6a8a28a849c20c08f1564c4b3230447575029d4b5bd094d55708797329265ce10ac8f5172ba93f50c5d4484ab8ab97a948c7121292a2ada2de1f65d55728a9aad64381163054b04948b28ab996b5641c2878458c152c5ac33460ade2ea5149aae614522c608f152d5929d970a1aea52c16d2d451a9684a0e1835842e4a29755b4b5816a84ada5149a9435bd4705b470a8a11f182425592d69a9495cc11b65c9a90e0b6b2ed98a6935292b991612522c8485b51d2125488494d3845bd3529d4b07093522c5b47093529cfb55c5f)
(k 9 14 0x31c548f2a2851d6d0a918ea8a12145544b096b0ab93128ab59836bc5144c551286cd9e228a544544c29752a2cda8a4fd6b0614baa12b695166d451892ea9face5bc326849511514fc0792dcb69755145155159c2d46385aa123356f20d4104349896a4d5470b7a828d84356d14d59ccba7e2a4869755b47093511d14d38442478a6a5b47f0a6884a6aba8424baa8e8e9492dc5d4988f11751ba2ea3c5354359755c5642b25ba3a3c4215970424a921a31d75292b6853432c598a122c6acd196b18ebaa1a2b284a6a27e5bd4351573059cb9a8a2ce1e2aba3a54828a4fd734945d4a697d28a8d99a1591811e29a94955c5d4b6a7e13f5642b42dccb94e6455711f59d452d4fb1351752de2de286baae6ac85c831d733356d1671831ac2925a8a92b450cb396d0f122c9f8a19355d5735150f052d210b696b51cb3a8adb836eb58a2ae65b866866ad652c2965c916a3822d452a2b38fe0a93c4334a69354349894d26a3c88698211d3348b0ae1991c2a2a36b98b684c4bc91b22c6749897914546ca765c0f1674a70bc9162b8a28e146d7352d570b51c23d42ea9499a16a334215670508a922c568a755d4543c5845b53f1450668b52ea5cada2da42465c5b4a4b4ea2acaa58514848975f43c422c788c10a95d45e4baa36a5b2e0a916eba8868db97532ea58a290d24abeadacdaae26251428ad7898943152cd9e215128adb8a388db2e3f9f60c0b1251456b6e14e6bd5743d6b14505c96a334fb12e14d2a2b682e58912eac82a4ad12ea2a1eb3843d7516d2122da25cb5092b4e6fcc7094b4e87a9616d71c5b597084aca534baace9f84c4a49356041725b8a926aba8f10baa6a84aae19130ae189fb0232232eac9616ac5b49aaae15732e4356d28609718e55d0932e9aaea34e66549084a6a2a4f15157321db3))))))
(br 112
(br 162
(br 135
(k 8 13 0x2c2468ad0b519a7d8b3a821160855e4b5aae11653860d6b1a75e41bab58b52f22a90d1bacc93f13f734a4ae62b4876cc1462d46696108b684a494e31d9f054a1a29a3342650d5e45b466a8210e2dc63ad616e7d8b58fb4fd770b711629c0c75e4a70359522b4d16841352ca8694d1ba5483b96a4cac60cd29c6386682846d0ca214dd21a14e5dc5b95a32216e29cfb0a715abca9ae4813286aee3d46e8b59c736e10ab390e132374868b515a358284569f615aa08a73347705b95a0c75ac5382b8a73ecdd13f0569f63457308d1e50d0a095a29ccd584af)
(br 125
(k 8 13 0xa74244391b37404c8cab992a2b51d059c876cc2dc4c89f96721d7729e868235092362ca2cec185baee2ae59c45b4e30659459d775cd1d2d415229c56a1a2d4d90254792dc568254b71422c259a3616e29c56a1a6682844190a29c29cad0ad135236214a69ba3342a4650ad15442ace5bc44a3a087264538438b72b429ccd435c903745694e3345baee0dd5fc6694f3dc3742a45dcc1b0216a68a3a1a229c56a1ab3ac216e2b253cf714e6285a82b4c51ba848cd066835ade2deb98ca0cd5cc574744fc302b993f2a406e5bcad3350d1dcaf)
(k 9 16 0x1975acb898333e5bc534584b694d73459cac94d6dd771771972f24356b2f65bc1122362cca36dc37431d0d265af16c1ba848cd0cd0f2869061a221a2b4598c728c10a535ab2c664c29ebbb662de3266156732ee184748519a4484283750916f4359d29aac831d4f16a22a688b08c729c18eb5831d7b326b3a125190618532646d6b2822f2425b30c714ecf82dd1d07914631ca72d60a368462886af25acd128215a5842844f8856ccb6a12bb865d0d066ac265cbcb4252447433a2850932ebbade1b332e868b54fc5b0a71a22f214e65caf0af5dd6f0868b515a68886a8215e28c63a12b38cb98533a43418e51a12b5906cdad21ba56484884a6a53453483086ac21a2a6b9a52460d1d0cc91b55c27e65dcd13f14d2f2ab8c7264a490ed98212519061295e4848ee5ac334c71572364245f0425610cd565a732e1baa48535a732e8e90ecf8585cd1a30a71a2bca3a19a19a1fc8716e31dab029d795346685d8cd18a86814e5baf23451d4fc18e869cd16a2dc66868a3a3151b02b46eb3a176869320a13742650d15ae68b39651cf5851d05b9460772d437315095dc29c434a68dd1e4bc8a6a7e21a534bb0a918e6885bcbb10d31c8302650d1ba33453853a9a638434b68c8a9ac98cd08b16a31c6694ed3821ca90b5254659cf26a848cd2f2508c993216a374638cd29d777340b51662ec54a123442dc5096719a29c68af22f2b0aee5351d0b714e14e4598ab18b386cc68ace16a3459721c504a716e14e6395eb982f9770a353c47cd994f0d15dc5dc47581196cb90e1ba28c5a8c523a3346848e8c522c1a24a4569522d466ac623a3345686691d282bb95e29e16a37456b4e2bc28577424a70a799714d2f65845f2bc2b2224af2c6366459667b829ccd31d4b)))
(k 9 13 0x282152b4843c5ad1131c50451a36a8863a122965446c9ea141544544f50a73342ca615510c2a8266a3631434a6cac20bcaca66a52a682b55110910910a2d4ad1bab786e98e0ad2d4b94d427eb68a5aca15f29abcad20d294d5ccafaf266830ab696557c5dc6156552d0914f3445989911227c2d4668a7aa24aabe16a10a2d43ea9ea598e0598955a4b096a16a16e8498a1f65a4a78b0a12c285b90905baf253d5f14f52c5a4ab9f6b2a3614f1f6a89728e85e54b0b6a96ac86e8cd5449a82d45394f2340da5785e5352d51d2e4a685a94f14f52c53d09169296534af0b69a24241a221e57d6b3746695e0dd19aaf94b53d5131c04aaf23154d5cc18a594374bc88d61431d9d54434462a9aaf8a68508b91a22f8689792cd4b46d1514130a2864c4a08ab8b714e31c53c538aa2554d594056ad2a0b0a2d62d63ecb0a7e53c2ee44ca796315acca82b299a2c60bb8c729eb4a621812b45dca79632554d59419955c57cb9ac64aa6a6c82b5292b253c2d25681b4990bd96628c5391ab2a821462c655cad4d5090312b589943d3f29e0a114e5785388b29e4a88d5345e4b994329e98858d6b0b19572655f14d5cd354550d))
(br 120
(br 142
(k 9 13 0x6b04f09a4c82154f25c28e4584294516a0925a52510a3baee29ea395e2a21852fa358428eea7854477494972345f40da3ca9e16a8487a8a291aa889284597a2d2514b096a548434bd94f2f4182ac96127e5a85aa8a179312b19514954308d1572b21f6a8b2e159163584b56b452c848fb6053529c5a4a29570a1b2e2ea929793d45d49a8428a92ea54579042aea4d4458b48ba97b2ed5153cbd143564b095f2d22d2a78afaf2458549351452c217750d592bed18a2af226a2ec54a9ebe85494326a9296a6582c2a1884af6a28154992f42bc538518a729e5e559046946a89ea28615f286be88b24ab08bd85e5632b258543514b534415228e5bcd0a86ba945055d612a2ba94509aac6514af85395f0cb9169a88b18e3b94750d5907d172345612d5a31511632a22ee5f54550c21ca95e4564af9570608da4d4a72a21522143f95f0b4ae65445a55f22c873ec14b65d692c214b12eb4abe50c9a857cc198921c4b8b495758d5149428647d6104692eb18548cbaa2b48614c49351b4a88cb90e2f65dcc4aaea58b094504956965cc49522eaa88a284b97b58d4316123e17665c834d57d1511753455f53c95)
(br 122
(k 8 14 0x62ab22a258c29d6b0bd95e2a255ca7425350abae25142c653aa2928544abb2e58c14b07d5459d425811092c611f304ceaa2b580fe5dd0f1851c54118a4a5752f41432a24a8a75d450d253341512c6a1a8231409750d632ae57d290a7b2e58cc08305515ad352ea504929452d424a5a92e2641a2b192e19657a8629c305511c427c5789518110f182b594e9a84f8973147d09514e6682d4a70a8a0e16a21224b122a2282879451c4af116163504970a195134414b2bd1f0ac9512ae8f931424a7083314a31091a54d4988ac887ac6a0858d1f212a29322c655c5c5454948d5f415f2c6a0a1e34428a544af1a22a253a4a3154d)
(k 9 15 0x12e90909564af01492d48d674af0a90a892e27cb58da28c46a12be82bedfa42a698a2c65bc29caf21217321252caf3141f428a8f8a287d29caf163312604cc9326248d0fa5c853cabb0208d1343e97217314f4c47d32d091891451632a23e95e11a0835d45c4a8b3a3ea1262afa53428258cb59722bc58c1575acb917d4c55147c2ae3e84b88b10a5c84298a14b6747d94e2ae2ec322a8b02ea8438471722bc5181557d1f6674a718a41a125ea6a16942416328aa197216952ca794542451414e9aa1226a234b91f57d0b88fa5342e22357d0a7aeea6a8a2a226a51429c514af2357d42415e4f88b12e16a4697262a4a1972425a4970a6aea494d11253022bea693531423428668aea2862341963457d504b51634d45d41f65ccbcaeaa69353155919332e68cbb8e2ac812e2788332d350fe17b15965d4103baee92825c41aee51ca72341f625d690bc97725d9b092aee51d73315451430b8a869a84948d50457c638afaee30aa08b19754d54f0af8bdb12c28c504ca863157504585516f32eba9329aab216309956543064d592e2614994d5452e430aa28a396a1972eea193529c2b251ca6af253cc5058ca7aea5154318a175265352e429a5382c6bb8c72d465c5bd7718eba94550c16f32ebaaae0b52ae658a758d3521d3114124a13228a46af629e55c2d54157c53c16a25d5728a4c858dad302538a2853aae65a6a14607925cb916129e5645dd4517351caf31509434564125534a2858ca7a4a5148d5442d2564b19615f4a68a8a8a0c758ca78b194f29abba4aa194e28a2820a791ab8aa20a29632357150d252e4cd)))
(br 110
(k 9 19 0x2ca44c9a85dc8aa1244d6f02daa3a1244c539523343141b48d14ecb90928229cac8891a2a597316d1a28785accb8c527c4684488d21c2144c8b3885132b58ee1970f23156529cfb2bc2bc4a8a92ec15e4c8a72120a710eb38438a750cd128c1425d8b594b0a15cc1c429e5046d2843e92e5784b8b995e54806b1b43b8d15641f646ae6224af07d2a48501652f64d5592e6368e20a88da2143c8975640f29a97b5cc4491a578a92641ea2bca7053a9620d4f0af23e29d410f72862bc15950ca69511e4429ea688579670598d123450ada16766c4b8d1544628a9424a315c5b41f4a099a0fa3451303f84d4a894e2a9460fe11a539b2146669ea40a8a2a2106a18a919b29e26a264835f459541296047c972b45787d53c2bcd128205f56b12ea895a8486c94e7a98e0af454908b697b2ee12ea7a121a21f4b582346294684ad20bd91a2a5095046680ca2347951490810eb9a8a548d919a7da1a0a70a7504b999a1f45785792e2121972bc5d90e31c4babe262262a6821d312263342bd095943ed1d0598a766c578504af25c14e578b31127da8aa8898853d4d23ac284c466a9a29e8eaea14f5451514b59484865c44c57af6a094f514092438514b2b2e3dcaf16523a5145782e6a29652bd9729cfb2a41f40cb8bd5a4af92e29d4f0a291a29cfb2bc2bd093151b)
(k 8 13 0x2f22b25e4b48b751451416a8e8fa4d513029d1d053af253d4d46cb08a594117311311b5cd6129d4533453ca5852d792d653c2cd413340b2a62564a7a1a05b951474ad16d2d5455a4a5a127b89293513543424a548a116714567c2a4a2aee59821aa191b2544696d086a865445f29ccd3ec1425b86696611a54411a5b57729a5bb362da29a2648d25c23408f91a538fa29c598a12dc57734334a69095d4a4ae611a5b4234a714326a59a962b41411414249295a2cc53aee1752da4d50924a07d24a5992a26a53ac60971510eeaf95a29c12e568a752d4f31cf5)))))
(br 101
(br 118
(k 9 13 0x2e48727460858c17a32ec2afaab9e216a2e54106094516a4d8a28b916ab68c552c97023497514a888497b0972ea252d0a8a4e8275752925a84fd0903ea52384468875149fa12534929352925d41dc30a94889a9aba82f2c2a528e826d291c2a4a8a4e8314a4b062f412e2c949514abaee2ee9f8a28aba1298a525aae65b85ec9d04b8a0ae63f8a59412a22f69a93a848424a88fe1312123f8bb16325d7b3c40c4aea594b6ac6a09490b08cf9634a57305cadaa0a7e0bd26c58497046ada2629a90ea596a83817720443a8ab985e96a27e16e4d470ae61c25454b12e4e8a885453f4744b82ed6f1514fc4ba1278812e849e20b512e3c51d0974845b45f5452ca565095cc58c17cb513a3854b5fc14316c388c513625cf105a8f113a2d8975042caa093502f96a44c70a7e23a26a314f11824255704d8c547484a4214318a26c5d9e210e5a84389b275455cc3044b89d0bba1233e5bc8750c03721c9496a0874fc9498225c7118a12e4da963b89084955105845f1367083f898ae652c875149d0a590d09d484a290e087514569614a4b509722623a2a24d53121c2d41632a2a29571e49726cf1234a7)
(br 110
(k 9 15 0x2e25d41755c54f564a8a2a22a9a8548d90a94d41c2425511094c4151282b59c29a93ab780f75aca9474595090a8a3a15e3dd4f0a95040973dc548a7475091cc4d4ba90927561073d6715ca395e3885794314eb08ad14f2827485f49719f2eecd834452ada50d4b3dc1410fa29caf042a9e5aca09ee4682bc53aa25cc424a7a86d5812ea89432bc2944f97317315c53976b490e1352a20da2bafe2747f0771a24d88991a578294a7084b462149708d2fa1712254b2bcf70529ee27cd904c4849475f4424688b3a26b995e0a75ad0f2a4990428790ca578bb15227411f1e4428a95a54f0a92f6a0a9a10e151174544792122e6142a593a0f213a14284ae65d94e2ca19f2c653ad687843d7706f28228210e84ae643d6708487959ca88a10a152c1d759d6b43ca72bce15144540872bce1346a2855ca393e29c474f75ac1672bc2343f89b1521672bc539c24ea8aa0852ca70bd9695042ceb98a1514a595e02f47f5b425c60c7315e62a965042feac9710a114ab494150cf74250d)
(br 116
(k 8 12 0x16b2eed6825cb92d2b889934ea781f44e95e89afa1690af3c54f534c501b4b529aa28c10bb9315f45e9e29a828a5c92e1725b81e2628564b52357d0a29215f49d0c1534af4942d452862a9a0fe0a7b065791a5c8a294d1430b896e2642ee4c9c2a284daa25350f02bc5291a3144dafa384a6a964ea2a12e24a504b395e30219925c438b74544d4f10b50b53c4494bc9812d28a95eac8264af03a8ee4d84c9710b7504a693a16b24aa185cd792d6505352954505159725c26abc8a29692ce51d412bc2e2535452d22d4b744c08b16e5ac5cd41275450a593a5ad153850d)
(br 112
(k 9 14 0x29c4f8b743442a8a0a108e9451550d27d692dc4c8a505e8a55a44757329d0908308d5cc5c82350d17287a2a10757ca0af655c4c50f4d420eb09354740a727c5ba1a0bc94e8eae614923a53a960b714e86a1ea28a28515732965382828694e529350a5ac22965653528283a12068a8a2ae9898929c17b29d6f41c52ca68ac96f13e4c85096747462a8a53ae62dc27c4d4a71630ee26a8991609f2645b84c94eb58d143d152742925e4b693127429a9aac20a091d66c4e8235151791792745e4a48ba8eae613a15a29e4696922c22c4e942a594e16b2126286281ccad10a2751d5cca096ea28ab8458b9856ad28496e19b3143144e862af2a584ca1e53a1a6c87a91502deb58ee424a7aae2528393e0fa1ea4d48aac610d2c2ab96944c4d423ab495f2261cc8b5ac6889a8b29455cd0904e945435412dc09d2b4b0a6a1572d6989514547a8132b994b274568879ea17311f5a4ad050ae64ea3aa28514a694143cab94b23a21e11a3c9328694e5484288494520c2941dd452de4a4c521429515106b482d2b38daaf8b784eac2a584d4ad11a2941dc5ba1a2960775046896b14e8793a2cab489a84ea1a848b796929a0bca9a5656917943ca5a1a33a14b274469320b9af253d6716ea6a8a8a8820a743403794e5cc5ba8a4250d5ec2756114521209d11a53a9657c5b4a690d5a4c51e427416f5cd450a55a4830868fe14e10d56597172a2886ad25854b21caf)
(k 8 12 0x116504a89450af8fa0a91f507286be85487f13629d4d3d410e5a8a294b1434fc08b21d43534a70a2aee13f29aa195121caf47423a5794d2ee2125348e94e92850492ac655c5c44c88751410e5c5450b8a8a92ad20a7474a0856543306a2a7e0a722c3a8578538af5ed450a74954d43458404d8732e65398aa687551414514286a1253428aa6a3a23a2e2568aa3149d4d48e9452caa1826473314b6ae2b1a622febba6a86a12a59413dc2342dd4d0a68ea1325389f5cc1325349294ea59ea21a2d408d15a3c94ea282a54d14d5049a9253d44344fcb4a8a89853c970b59167b8a892526a26a5149f9252624c8bc84ea4a5454d29d1d3c4d9)))))
(br 99
(br 110
(br 181
(k 9 15 0xaf2c62f44c859c870f55c4212a78a795e5e81f4b3b062624248e9321512bca797a37b86193135665572a250ca328a438a28a799a424988438a33d57105185490e3b83994f1bd831212a21514c4849065eb5e14538e28acfae2cd8b88a1961292614a29c215e53c53ca488e8d1544e102bd6f17653c53ca73848370c2f43265c4d0a8a4c5b50594ba97a4f83794a1c22f4a29523eb5e145212b88bd11d30a2a2a29c2cdad21ea4245e89914505ed672bcb1aca70859c870b39762a25a54753c384af1312121ea424bd0b2ad2544b39c237b860a91c2087274bb15147c770e1146598528f517a28a544e11bc21c2ca708872ec2a24397103d54f544b497aa38a8a3e41b5e1ea2da515710b6aa270b36a085dd6513518526aa4aae33e59c5d98316d262a3aea1473062889a94321c50c99167385455cc2ea50cb7ab214a4747aa92169614ba8f55043648a9754d429e5653523a19a47484a2a0d12eac186659d2fa26a5f4a7b4a8f9eaa8abe2ea1c2b78b39632de2ec2ceb88e110e358bf857ace53a8a17f29c2c62ea98b3eb7a8610e145262c18a293129caf16f3066bd635450f)
(br 132
(k 8 15 0x17d4c4a085d4b4a8e2eaa094f1a22949b1450a094520ca78a2ae62825853726d7b0a28cdad2504ad0a28f51455cca090e2f4a914714129ed68d126d6d05d4f528a528a79762de55c585631b50fae185e9b51522756313653c7d6bc28e4d88fa9e2ca3d452ac64b8d782644389b55cb796647d9b5f421c6bccd8feb483b5750b32ce8a8b88d1176264264a551537544146b285e8528bb5c5751652c2146438991752da5e9715cc2b44a8a2ae22f56950c544a1830aa894aa0abe04ca860bb0b3a6e57d89614b684dda905d2f6d9b3aa8a2a2ca2ca1914541f4b3acaafaa28e82de5296d614254528bb595410529321412655117116f564265512c2cd84a8d093a294102ce85d89d584a30a526567514e1)
(br 160
(k 8 13 0x2ca5b4e104d90a225652ea3d4af14e668d90b3963334ba82a4e15a423e8f8b314e2d8ac9714dc669673854517530a53c57c52caf1933226254f47c88aa25281ea3f8519c226d510a8870946a293a2d2167385452ea549a20710fe6689b94a2d22745949a96d544083215930bd906a68428a359d45384bb1432ce5b41635cd0d1732ee8daca2da5440d60eeb9ac646d650b2ac69a9c229a5f457cc1a222d26645f4c1aca4d50d53c136548a51322e25b49d0b486f106644b997159caf1652d22d259573151644644bea9e8da8a3d4fd)
(k 9 17 0xbf8fe50c17f54429cb39fab88594be85ed7d28cb49fac18a88be9511472f6b49faa695e19143c215650450aabe94d26d4523a34a1772c6a69fa54458cb788691f5cc4353716954459452a1e2d25b410aee96d5c4b28b498310aa685a57b6fd6751457cb29670a32fe2bd6d0b69915c48e965515153842fe5f4afaa2524136548534a96ac214a68b314ebf88f946a282bcb388710a5482cca193617f2245b4852be57aa28a9ea1712a2b18c1abe09f12ebd9935a44c48f95f0af09a9a8af937384548184870a9264544a291f384a505c4a6ad25f5470519ea0aa274a515e8f9fa19a29457c57c529371f48706f0625512944549d57c43537384bb1dc3a42faa58889852ea625372965ecafb56869310973a47f1690b4a1a60d3751c9b16715e2ec15e7b857a3e5191104e9762c62e2d5a3eaf815f614be97b1e45f4c49fa8fa9619a26c50c1f4a90a91121f4fd21c3a8bd01671bca32ec8f8af2144f9c2b49062fa15250c534fd14d17a3856970c5dcbf97b07931260c514909692a252a620991fc7e89887d3850d1632f68fa9626a29a7e8c294d2d2624a29c29b94ea785f51d15917d4c45fc53d7b30614f26460c875d45d57d475511491752b42647083982a9c207e4d9465384382a4a8a9a2e6b39c25d8a685eca19361612ca548a7385ab09929a167584a89c2bf860c429363d4584a89c2519a2a281833449b176a280ee59c875f51d484ed))))
(br 116
(br 77
(k 9 15 0x42a3e10c60847d632ee51c2bcb18c15bcb48c129a454d3a3e51d7320c494434a692558c5e4a09255642428692522a15ea68cd53d5f0768b19452d46b1630863056f43c454a888aa6211f58c2b45aa36a292e14d24a6682e50d29a4945341fd253356305a50d24a19aa6abe25d4f1354c42cad78a08a69da8f8598c253c3c48f94f2e453c92892b521da534715fc0af504a7a1a495695147916929629252ce116526a24aa584954b21e5f4b4aa25341af64d652fa60ca682e63baca4d4e15056316912ea78b988323e0b4ae22d28dae629a5dd915045dc5454d3b42c65dc2e2a88af13ab78ee9281e25692ea7a8a7e82ca4956f2966681dacc99aac93116524a16a3b45952552ca685e4b99913f54158c504504cd043cbe9322ee5348358c2ee5fd99564a49da33217f5dd6309d2c6a6a4aa2a5228a28a525732ca21aa58544a494d3f45e8869150cd21aa296abc85dcc985aae25345ead235660c5dc2743aa9a2d50d1ab3068aabe21aa5a9e24251c9894914d292c28b09495145144a96521a29a5147511b334a8a9628a544524a29515bd0f3b581)
(k 9 14 0x2e67691505c4b197d6ad4522a5453508513524a3f4bd0a784dd931415447f1acad11524a2822d492a8a26a2f53120c29a868a294d49453450d4f4544dcbe94d0a6a8253c282a69291dd453f49d08a93114c3b8455071fa14529a7e8ee4488693115a3f4429664c95e0b89655150d21a5a89d2ca2c653d250ed0872e22650d51413a868a7a2aaf82752504aafa2b5155447f12110d1daa29152dc26464c6145f5155442a2b29892fa5c4594be8bd5a52553c1711f56913a17d2e2a78ed25c20c5942b8ee0bb214b3265453f421ab18a59fa0990f2b18b192e2bc53d1f5148a8504ad17a3b409715a8aa9e58cfd545352e416e4194f05da4a0a0a8a454176a6a4a3b96e1fc9d1251492d42d4928fe53c3b4a79255442825e492a9a1813325a8a38872cc58cbb94f2ed6508703f10e51cb31c40f71ccaf8872cc7f50c3dc0ee0ee5ec532747baee0c0a9a544a09da5145352558cb7254cd03e8d614f3f4768cd2240613347ea8210a544ed22a2ca4d4a29152d48302e459a8a7690d0af1060c21dcb3042a8a055544b1a6a5c9fa4c82825ad852e221aa68504a6a1a3b489172a28a89451515ac5c41815cd45564b529a0545596155f296a7a2a4e8668a893a28a454b907699a454b703ca1a3347696628a5a49a846ccd454b5254e1))
(br 112
(br 83
(k 9 14 0x474a68a6a2a1faa28bb9572ce5343ea1a54486ad6534b38af16713ea784f85bd6515129a53d152bc5a906e18a191d02f46695e8a91d5442eebca9a12a15e544b39faa2b360b29fa4c49a85b559455432922c65a48aa9a14d0b393a1d4fd19a5781fab19322bd1f212a2ae630a5a4a88435692a20bbadee68af5159b0595633f48f94504d56f41c4c9694257303356516ab49511352d28484e8ed1fa2d466a8a41a821ea10d1fc7519a292475510b526a45418151498a1a3368a8ea0bca6a3d4d909d3f466ca6a2ad48bf85b57f2c6d389a9855bd517243340c25343f15ede88688691d19a3c85794f275990af29e7b8a7aa2bd80f2a29516145a88ea0e23ab483349528a5454d5854b0a88a4a521574a4a8aca7e8f50b50a89635e4fd19d13284a6a514a68ab86cd9d19d2f2c094f54415e274fd51414a12ac09775e464cbda9ea6a2a1a153cb189915e13a14613a3c95e29e5dcb19062c613aa290922a4cb6a13a17b53c832c614d274af1ac505894353710714521ab485acbd9676cd510fd1da26a504a693141c4c85bd5929a52c534b0a8a4e850da72fe2f2b79315449b02b2535152d2bc8a6a6226a2d28a94550d9f10d0bd19a2044c90d1152a24eaf25ad7f0514bd93abc8a8ad618530666cd9a8a64cbd969505672bc534d3829acf9671675ecfd2bcd08504769851eab69650d3a82a6a0e0d94342d65294d3f49958d0f)
(br 104
(k 8 12 0x2142ce518951b54553417923ea68b3514ed026c28c6b5954129a2da52459828647c8526c51ad22ce2d22ce51af21322751f535453f41fa4256506d0991523a8c08b395e60465136a68752742cc13aa68d626ca55150d1631495dc2a44ea9a06a4a95355113a2d54b28a8e8c0866cbfa965a56d18114b2d2b69fa2da5bc2544eabe8e8a8969169296af97929e59c5dd6946c2d24daa237e53c2963589b5e49d17429459ca7a3621a50cb393a5457b5345945dcc196b5a419d2649d1690ea7e8604bc9712745c4a54348eb922e629acf8b3aee53d7b51515)
(br 92
(k 7 11 0x16d4d5812d43d45a51d11d2755105aaca5b46142d2b2a3aa88b8853d63296bc8614991da53d514d4fd06155157c9b857cc1aa25657b18129e6049d29609d6b48eaa2bc8ac84eaa2c28b3981594991591352b24e91b2d51507ea6e52c21e5291f194c29fa1592750d23a4c89b90f10f15c1750d3b42742e84c9da474b516d1da2642750d50545)
(k 9 18 0xb51da51457d1d14153423a3e94326203c94a8691d11b2c62bca88a53f42e6a29571810fa3354b15928a9b835858d6f15d0f0a194b595694a49a945262ee846d1514326a55ca49fa3883f4a2a3e3349b94a5aaf216a0a6ad2454a897a2d25a85a9511e426a5e90d16a15e274a8a2ac08a557c4544749a8fd1f45149a90d6054b1893422742747e94d0fa1fa454a2a1a35a6ea7846ccd16a19a09951466a1a3c8b485e4cd515290a69b25a413adb899514335512941370eeb296d29653d7705a88d8fab29455a41912f260d6359419b5e56f306b6a0e16310f2e6c98d61931adab0bca360af59452a1ac1a9a7ea821fa514282b1854aa2839310fd0b9a3e5b858c4ea1e254668c0aa254a9a768b188eabe4dc1452550d145475690830a1ab2b994f0b4a865455f01ad9d544a2a6e13a2a22e871132c0a2a30a4d4a28992950926c1dc5148e83a95e46c3c93625426e52cfd16d2364d94529428a1591d5154342a2b3a3a16341c58d8928a15f2bcb19775bcfd2641b2514f5177054b22b18a29772ca8d9fa29a514cd0b78c994aa282c6b296d28a3a8b494b2de07735eb29892d25356309b97364d452da529fa2ca2944a9453350d5040992d58128a14d4a49a9452827e95114d302544a28a30a295126d7f46ced02ca8e92aa884a8a551422a4d5430b08a5176868ed5157302ed353b45bcac85da8a86a6e1da3342d24a9631321652de58c711892de4c94a86a82848294b50b1a6a524868a8a3a4c81ac5d8995157308691d2543e8a19452d56903f4a291252886932254544b79461fa07d5950d5a5415acb3))))
(br 108
(k 8 12 0xa699a1712625350d0a897a29ea6a3ab48334a705294ea085451d19aa7a9624a3f46684c85155153c1ad25474494a88929450bd4d417aa78fe28a494a69fa528a7aeabb969099294224cd16929aa882954d4951d29c5148e8a684b8cd514a715126a1a126a4757552c4749aabea789a8fd28aa08294cd03c951535450b1a9a8ea4a4d9e20b19faa596b21e1fa2c6b59770fd2a25b4a55040fa47c9b1662ce136d78c224a23ebdafe0ad26c4258316347c7757c29e5149a95a26c4d4a707895a26c1365694eb8853c9289b2b45b8b357c51022a4b95aa78b69452be848a88fd0fd14617958ca895ab284b8b195126c51ada15a14659a8aa0826c25dab1ac2cc548a51fc2b4b6abe928ea21e5cca59570a5aae5fc9b14b21e19a43c9b67c3c57703babea78539830b714ed58a2a3ea0858c6b09a8f21f45294e14a14a2a46b1790fa59ca76ad25534f5)
(k 9 14 0x14129ab192e2bc7d5f42be544f50514a7b56528a290929e28aa695aa1a4a1592c64b8bc8b096f099252a2a86bb85d4ad24a24a14ea894aa6a3a0b91ea9284d829e2bcc8a3eb8ad2a294d03ea9a8e9fa28a0b5584a082e24b89964c87a8a28a28ab0a4a295771412b20fd5c54501d4b914aa78a785c5ab2dea1a12515255a416914e26e5ccaf1d54501ac9b286a291d2b41ee58ca713652a9a86810f6845bca3aea2a91b2a2bf86ada719316ec18bc9432da94aee05723e5449290a2c2434bd94f0a7a42bf85b50d29e308eaa682a2788fd494b2826d6d2862dc46cbc9fa0871b4b3514b910712917721d252a228a78a3a29a52410e5d48e952a88428d58870a3152949835dc0da5d4a91512da42a9aa29ea0b726c5387eace2ea5cc29d6350c524a58a894b5e4b380a75cd634a4a8a86838ba9811572da948fd2a22c84dd8317551c7d0a59731fd4326c5d8548fd14f50c50c4e9755fc3b84e91b2a25194ea682365bc835041c4a289b10a236a6ae628629aa896d52d310a49513f4a396b14328e5441fc4d121292544fd1432a21fc5d8a91512367e90ed38504a5ac642407ea588716328a9baa2c182b8ccaea5044942dacc887a92ba8aa1375d50914729626d1b4a417629d632a214629d1b534b3334ed)))))
(br 123
(br 93
(k 9 14 0x2350d0534c5434a295e28a4d416a3151d14f2368a85148125228a8db5e14f28c508a529aa298a23a534368a511a46d1519a41ad228a26a5a50914f14f19a17b4259d5442e24e8cd5145ec3154f535154dce10a298a21a5341c237ad60a51bc628294c525d4f5a41c24d59f0b528a5456301dca54d426a5287731414d5c4b4965454e153d3715110d5140f12950d19a5447705ba1ab4a82748474869451f40de204e114a534a35145c45fcbd8e1b26a68578a52f50d0448be29c4b864d9720d1b53c28a709a20c543410e2f50d2c2a19510870a1385454241bc1445e837b5e17b5c43e88da9a418a68bd14a21cc492ea78d105ec8d18a5454f28a84afa2ee58ca28b49452a23354d11b3842864354f08d9752a2a7870a1237b8608750ca88e10e114521c830275452ca708ded784e8a2a124ba821151524d4454e1070a2a10e28aa6a1a3b8314af19a384a753c5142745495e33458ce150429e58d512825641c25f57b515094dcdd)
(br 91
(k 7 11 0x21a5e4bd47428a28a2b57117a86a1229a16d1d4f55040a6a1aa282b5455a47d95e0a28b0a8286ad23eccd3a468866866a8a08d96a424ad29a62a8a14d19aa28a6a368a85148d9616bccd82c2a894566cb796154446cbba9214ea28deb58585510b515a315454251d5a41612deb488d961544a6846d7755d1d05345689d5dcc516b3345dc2ee448668b515ab4ad619b5dd57475453ece1)
(k 9 15 0x474a68a2a1a1451fd4126a15128a8e94d2d628a09f50d0d4240e6b68bd29a46d4166c14d46c86af211d2daa29611450ba8994c4bba6a86a12a58a282b5450a298a2ae9aa1a848a699a7d8a691510d06d08918a5690d2bd4526211554421ab594150ccd3a468852c9b95e2a42365780fea294a6c8a90bd95128a8d99aa08548b2ac228650408d5ec628a92654b43428c2643994a345450ce985544b09590a35153742467c21d8305347f21247551614be9713345490e26a5b59f66d5719708e94560db30a921c32e60d6928a57a9608e8becf823551152151474a4945314af5bc10d21ca910928a6286ca6abb9f60714243b8668fe0a70fe5e8b495121267d7106694e28a14515c3990e848a290923a4c88ecd8869351512ea60c2c2a897a8e85c4af0be98a54421c295715b4a31772fe61454571565453ed6b374296bc8fb2820849775a59b04c8f211b5048494aa58a599b3060a3112334af5bcfb51411d5a59b0b4a824254b11d3ed2905a8cd0dd4254526a2a25146894d14d5e5154dc1635341162886693ea2a364d42c25ad6908b09526a548b2945334fb47408d9162654b26ebca2a3124d42646c86296b27e56a8a1452b52906ea8a2a252d1d585091cc0369ba4c8b511a335450f54a452cb5827d453ec5145aa828d83354526a42451454509455371242545a8458d15144749496129a2dea2b3628a58cbb96108aa86585091a223a539061152bc4549a8515b32eea6af20af5eca29292c284a9618a17731466a8a2c2425351832ee2ee60d691452925456f2ae29219a28d5128ab5a3a7d83345aa8a4d426abc868a8a8a89a96142537204e1)))
(k 9 16 0x29251c5a54d14d4942d4494cd5649885685c8b79364e8094936b996a3e84f9252745680aa4489d1dc102a698a7e95e0791164a83c85cc572bc9b13a66a8a0b2ade4dc5351b2145a89d05bccd564a19570b7aa28e8fd157534a30a290d26aab8604b8a8a29a8da3e29a21aab951056ae25acb3973514292ab8a6abe9b87e842a3a8d8fe15128c2754d0a496a1515bc628a88ae51ad24db8e0fe1524c40c99ab1fd672754d5143345ad31018a3face4ea9aa88214fd1614348e83f96a10a4244d99ab4b6623a13a334b790d5140d290246c56ace0ac9616943de8fb26b3ae6a283f49babe0ad1a2a2acea8a9a0ea15a3345a91f5143f436e4d8a115c3f41d456a1a28a5251d5bc770214ad16a335455840f25351d21a14d2b48e85087943545315692bc5342be7e91d212b787e8a693a46c84aae0b54741fa3345690d2bc6dcabb5e46c62acab4813a424815bc8d83f4750c50c5474b513a0b093a2b51d0773f42844e98a57a3e2ae31428c9d0c515a2750929c5843143347e88526c5095e55c879cf32eb996f1574c45bc950c9a9a55cb09024e8518b513a84879cdb9cf60ccba362ba8abb9c21434847e86095923a4c5570b7a86534a384e8c155c2aea6a36c081575951b24a484cd13a13a1315bcc1a3651aa213529228e5251d262ab88d93754455c2d65b4baa6a2147f30610aa38b3a3ea2854466ada4742ae43ccd16a305590a39831f25187916a2741a25189d5354526dc714714d48487866aea23a23a7e85649899a4752121ea885aca3b6e1422747f0b38fe16b2cea3b6e4389b515b31472b209d524a6a4243c16533428e66982274bd09b172948ac94329270ade14d33575046d4729a6685349d23670aae068946334791521572da59c6dd4d2c27093a1461662a4cd0b513a2a4e146d455dced))))))))))
(vacT 61)))))
(vacT 100))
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
(vacF 105)
(brp 101
(up
(br 112
(br 87
(br 183
(k 8 12 0x3f419a6aaba19a394a595d4c42da1867ea62a886a88714631a21c5193a23464c988c9ace55859c850a12ce13a519ca09d59cd55742ce0a359c9d5741324682649d2ace53d432a9489d1122d25f47909d28c1ea355631792d2b69627ea822b25742b4634e552c604a584259d0a32b46ea5e0990a7186ce93a099274dd565514d454463c61cdf99556c1226ab36618ac99f2c660d5d0c98fd186b69590fd1cacf8c999f58d410408d522c6a8a566cb1843b56336b3a821ea2d26a91a0d5186668379fa3c96614a4d4728544a52ba1223347e9aa2ba5ace558c39435472ac6ac94214a3343f53515d15d3f4f502056b22c2e45289d504e54c53d)
(k 9 14 0x13a634395992c22fa5850928e5196b2ce61c3558d1832ce7eaa22da584b989496156c6347e80fe2c47b6fd9f59d391bf1463f44a45cb7ecf9cf19f56cc1ace3063f467d6751d5d033462a5235461a8e0505291fd6712919f59cb9a8edf86a88eac29788e89498a3951f5a42da504f515d0855451d26a2724d4fd1391ca3f447cad8a359c4383c96e29252d771fc2c54158cad9513f49d5f4204ae852caea3a2baa69393142a2b5a6ab084687e9421fa59c1e4c556c3f43356347cd507e93d504ac8428c51aaa68b395b5743d4ae8568b39ea2d262ab69c83d53931a33419a3d46aa9a1ea9ead22b62d65754d13d18359cbba827eac694bbe0aeafa15d212e983d5bf26abeaeea582964caba33e544a5a82b38728c52a2b58b485a4aea12668345692c42f24c462ad215d5dc43a9617b061ca0c99ca314a30e50d5344948c567c18359c893f55d18311d1a2d88504ae8c359c669faa883d4668c530c35472a821aa68ad2a38439472d24e40d51b4b4afa17d2c2848d14754b47cab1590ab1aaa48315291aaa68a696121247d670d50b3b7e10ecfa820e52853d56c19a37e9eafe06316e1bdbf094946142a4afe4f55b0a693d6fc504a6ab6b3aba02757d28dbf11f2e215d2823fb2660d6731e06aab647d6731e0fe97ad6a88438848ae8ac95d5f45c8b6959355bf5fc6fc33edf88756c2828e86aa9a8face2c21aa5857f4bd4b70c0b119adf8fe56c5046282ce5649d504669aa16b3345194b16b5051d0354b12ba28d413f44e45186055d52d355dc29a378b704f4588cd2dc4db7ead8a761c29a5ba3e1aa29c2e69c9514d42d658d512968e820d1f0fe29d4d4bcc7))
(br 63
(k 9 20 0x424a8ace2ee544cd09d19a19a52c2349d47459cb58ab94d2a24e4a0b2a10e29c8d274b4ac234e63929215850a5a3a4e433eb1a9a6284e4a0813a3cada5cace728aca6a0b0a967685f4b0a96848ab9676cc09d52cb5b4e13a334729792d209d19a94abaa3b3e04ea524755703348518a94aba394424aca6a094aae519690e5335491671352ba3d5594e45742ba6ac9d0c515684afa3561da5c8ab6654b5dc19a628b394b14d2966293d0a595969c9e8b714d2124e49e87915d7d2742b23c8ae8ed52c9e97227a29a2c45753d27418aa693d3352958d7f06147914eb18b1ad616354439432a5b56326a615512e5a71632a210917258ce51393d56d0bba965453566434e5fcbbada2c628e2d251d9521452ca898a8e93d26ab0a5e1511ca9a8a8a3a11d3145447e8874d4172439ca45811ad3997544b48156b49cacf89494932eb1ad60792c69c85caa226a26aa88978b12ce9c93a1855249499a2fa4f44bcb9394ed058a920acafa9c9ca2a22c21692ac855251d058aae17f5f54b4d50903ca960cc9ab2751d0d59cac490e3560b913531dab52d77052c9d2922e49eb4e18e52c94b56b18a493909c9492d651ce5072967604b58792724eafa30a2726293d31c2b29c9470f51ca9e97218a4f52967d5d57c1faa884c5513b41511cab6a3e13a395315042b24bca5a6a848544b5a624a4ac95d09783c9727284e8d93d5410ed2d65741bc5749b31a7283947ea82574f54f5630e51fa2967696b2ba16d3b5290fd0375675758516d0795742843c9721593125ad5d2ace50e51b23f417a4e872956ae9eaa08ae9631ab2c62acf5026cc6ac6a08ed14114135a4d9890ab6355d3953d67c5a43f476a9657419a768fd4a41cab685b4f51ca7e95d5042ba8485195955c172d58a352d355dd6f)
(br 99
(k 8 12 0x2c4ae8a3504a582ba6a9955042822c4a505096e132599aa9eac62a252c9e8d51774d45dc52caeaba55ca89da335312ced28a089a87e93552d775e45f09ab0e574624b127226a3c81fa3544f47e8c51e4b360d630b3041966bb85349e9aa2949d20c508ae598b758c4242b63c96e4d89e0294d51e4b706a8f2334ab04cb0e136ae90928452c9e8bbb0619f20d5b59c0a59dabb8d51e57917d5f13907b55c2ad4b14d0265572b65bc5720c1aa3c8559062fb3e0850a69326a8a696e418424769620ed534791ed6305a5894740ed1eca08d552c7905a54b0a7524a6a3a669368f8535691834e415c2a22bb06366212c1abe29654413aa8a7a1832625e5514d56f26c4e42d2275494744e5355dc544a083b9691393b4689950a51aaa0a9a1695343146aaa28e85396f06c94e4e4a51853553d58d2f)
(k 9 16 0x13518a16210955ca34a45586c86c8a330c3649b05654127a55ca8a621591311529e9ea1469a98630604e9faa59592ba9885194b5042964e8a34d57717d6f0a596b2744c4274295512d29e828d514d56f0851514d423a4d49c93a62ac29781e44883385b2d2429560b1ada0c358d4d3352914b2ae10c5657718608d6145844d56f09e9783649491a66855d4d1853f49a8f24d93a8f84e44d4ab6644d56108115610aa88172ad9861352046f3f56f1352ce3754127a2f24c4f517738e9aaba1313b461828cc32829aaa213d28218698aa22f2a59fa3562ee5e44f4a15bc21422d6f67c30cbb94b55c4f45bcad14a1354e44f4fd1425889eaf8b7852cacade9a82784d4a35bd5118314e9ca5e2a24e4544fd14d23a1164e4539513f423a849511d58514d0b19514c45f4c28a732a9c9fa528564abaa22ae9ca6a8f93a1564a4b7847cabafa163212ab884abe9484a56d0f94f56f29442454484a3e2125288494926217d55d1f2de4eb0a66847d4b2a25741475b52f23e16d4bcab6642ae13c9d09c94b27466a3ebe897814245ab24249d0519122122645e48493d2849d2b4598a08a307e9812ba9a93d2842144c49e9fa574792e41bc4d49e8910de1b83794655ade7290e15b28eb387288b0d50d5394794f458858d3d19a59c22c21c4d82849b10e4eb0609d54494850a72ad89eaf818a47472ad21b359d51139292535636dd1f0e51514d45a51d14d2b21472446caa208b15ca3ad26a81aa33462aa213a9c92227a6c88e86ca7ab4ac2978669690e54c42ba988564619229aaa20544aea6a3d49d244b48458a90ab13a489ca2b26c858c4389d59cfd5041420f298aa20de2ba278a10ac93a13a5082a22d93a22d3121dc706c93a2a413a564d51e4c306a8f51ca142c692203c88b3546f36403c9aa6c8a91bcfd58d3d5bcb7))))
(br 114
(br 106
(k 8 11 0x136a582da5f936116b79672fc978af2dd4104597e2bc599674f413d25d5f0b196e9784f4a1083116b397e0b4b06b799f0bb28e97813655922151285692fcaf56432ab38b302fd5f2de2bc9b52c2baaf855a962bc2dc2bd514bc14aaf8ab06317757d1f2fd490b6a3e2ce1675a44bc5fac6b685faba5b812e2ad6d4bc5faa2a08a885aa9629609d2bd2f1f4ab8979669aa122ce1424d8544a12ac45817646ad2147142b4aa257823eae88fac6488a887912251c23448ace2cd692dccd)
(br 92
(k 9 13 0x18a4c8ab0a313d58c5dca09563f84d8ab8a318c17952d6f2a21fc1fd412acbf02de3faa21572ce3f8b28a595b47c9b4e455c5f92f1571fd354244f460c55d5f0bf25ecaa720fe26d4158c52cab8b78bf5442ae5f9470518b55b51f26c3125dcbf0a3ada5751f3f4504ab9472a22a24e52f15728e5056d2a2568a395127ac48a39513f56f1fd3121c25e3d8b792f23e0a0ada4d51f26c2725949aa3e7e90e2de5042d243a3e0b1a82b79474bcb70ac90e2b25f53928e1655b49a95f4f49895927251c284afa7a4389e99a3d859cba90e1a32ad6d1424d48719f2d251adea089e9470ac96d5a4b1a82978fe2ba10e18d4b16b2ce1795b563296a08a08a094b27ab384e49eabe4d4a094208b58ca093547d7d0acaee2da4d42852552c56498a7a11f14a4c56d26aa0ade5f97a1662d6b382dd690598a15d55916d0ba16e5b4870b68b759c5097eb1a8217d2da12e62ab217d07f5a4b715929616f21c5fac6b6a8219758cc48b30b759d3d49415ea59594d418c4f4b690e2ac5042fd4b01fced21cb1aa2d380875449a89b3b4a097e28421cba8ab2d56f4c4f9)
(k 9 15 0xae941097932ac9ea26a07f26541025e50a6a47cb690e25e2be4d4692fd39424bd05255f2a210eb6a1276812266aa216d2ba98a82050ab29e8285592f29a8bc89a8438bf2ceb6a12a08468b508717ea084d9774d45a4fd4c4bd14115e2822d4870d88d9504ac8488d9544b496e2f24c9f20a894a1fc2aeb695105aadacc95d0a0ada4d5790a12821125ab1243a620a154417a3f8b55040fe4d8b52ee9aa12768a88575315042da9882344d4a121c26a459411323f89e9312824d4bf5645dca58565352daa0a125e810e6256d2ba2824d4a5af254531043ada04890eb6a8217e2965dc874d5093b49d5bc152a8816b1fca38fa46a920feae8d124a4696507f33e9785a5472bd592622da1511fd310afaba52d093b457c66818aa59ea24aac8a894b4c583008a50a4a5ad59043ace57d511fcf905442fd4b4c42dd470dc1415a4768f921c2ca564a0a62c98fe1092fca584d8fd26216e1225ba62378bf0dc5190ee387c8ed0a907f3d541052c9b2fc0849595b541574a38fe98b3e1252ca4d44949897e1312fd8352c2ccbc85b56917530a2da6158352d31050a6a2a45ba12a0aee141306a58b6aa20871512964e979564504a5a628895eb78b39832ee0a12da5e54117952c9eade51c5a4a695927a668ac9691522820aea59f27a85bd4b0ae9422a54114b1775241fd413b5095f4ab0b6a7a5441563f85bd511892929a8224bcade16718952cad1822d51f5b4874c419a558970a895a504a48505892beae8524a888fa825685dd492825aada2da55caf85a8ab2853521d090a32be159282b1a5e1092f25654128e4f452c2de4da8251d1f13927aaf84c45dca0a12b78a5a5e47d3521c169132a097f25e518a095f15d4d4870bb90e16d146aea822b255cad8ab95f21d3942413628251c2b2a09472eeb790eb6828d5729a2baaca6a9885753d3347f2f4f1)))
(br 118
(br 177
(br 99
(k 7 10 0x3889702ec9d2049b0af84e4793149704496a19f47c2e5312fc9b2942720fea693a29cb11312d48497e52c9c95d27a5c90957c312b78a58bf57c1fd2f54425e4b89b3149905447f18ab78588914742b4598a71621325447f18a848262b792f18a5395f166528de09297231298a960f20fe58a8209969c37a7a0a68f22c5d747c17a14a4dada1791e4a698a0ea199204688b9265514bc7b)
(br 183
(k 7 11 0x1892ca0c51f21e369d8934a6145290e2fd835b53112f08525e5c989494870de0d5b12978d3a623f8615313f5512522f24c42ba988ae91a07ab4eae8d88c4b3e16a275ab15d2ea5ca123fada09d2e44946a922a882d5a504396a2ea17a5f93a619faa086c53116612908717a4da622ccb50cd2ba3f85985a84a45c96a438102cc99a5747f2855f0b91aaa88af8988588fe2625f9722621864083787f2cd293f53d)
(br 211
(k 8 12 0x2962b89e94b14d2ec870a894129a5d85a94127a534a8b0615160c122a894d2ec870910bc94d26ca893a18a544f129d2f02b6a59360f1136c1a5e57c9705a9e213d2964bafe538de1aa26257d9f1491424c44a460d3104a4a74c45d95b26d6d0bb57cb505c91613aad9830d509e9869489e9512e4a119f5e44a45c8a093d2d5313f4bf0c519a2d47e857d5d09b25ea094d2a23022d4b58fd584cb93a1892fa978baafe544b68876accba9617f0fd162af9662fab39314f42a297a825c857ccd0fd4f4a69414a47f)
(k 9 15 0x2ce4383faee0bb21d516bc29a0f129d831bd7f0c190e29252d7918aaf85446294e18a274544d59723fa5e2c2624988ab8af8c32d54929a05aafa4e8ca9753c425cb94e51f05351f176978af837a9613d2a2d6a5e2e847c912ae3c8a58cd0bb57c0794a4b51bc7f01313f4f125237afe14d334a5a3e13a14b314a89e29794e04e4bb14ec7aae0b9262c795f3f45fc7f0509361365383f4b28af96a8f91661821213698a525a87f1bcbf07f2f23f4ab8a51392ba5049e96a25e928668b557ca88fd2ae2829297656c52d1f15105c8fe7e87e94d2a2d78a8b2a4eafa02ecfd306b397e18d2ed2f07ea3a1fa9c94d47d6118f17547c29a4f5912f25255f098b1e175524a6a3e2ae6355f5b42e4ca95d29a4c460c61a7a504fd4a43122ae5255f2ec16a5d53916d312a4a3e7890eef82d55f0b529a15f1b457cb52ed2f0b50af96a9e8534bb4bc5d1571e4524a894d27a2cc1754e4a493d3c45249ea52cb811a5a92e2be5359f2a297852cb50524b55b413aa69facf857d4929aaba3e4383c45aa5e0a596a55d6d14d31452cfd47ca70a6aae2be17726cafaae4e85349d3f44e4a496a0b51060b512e50936c783f49b67d5b055c7eb2a4e84d84e8cd3f52929c274cf8a493918f2bea8aae2be25257c43ada5a89482849b21457c8318f0a513acf90e7e9765f8a09510a59412d44c4a096217713d296cfabe5fc282545e74bc8f972be84bdcf2fe47c1723357764d6132e2ee1776cd5f14929a8f8a093d65d291fc57))))
(br 187
(k 9 16 0x2ea18233eb684f83fb762da5bc87033a3ed29fa66833e5f4a319aca9834741425a8fd05b4c35bc47d8328cb383244d93a3f461816ad5ada3f531135424bf5043d40bf66cb98fe26d6d10916a30c2d463859b3e13e31c43b0666abea4aba0c8adacc89d0b6aea0b0aea7e86649d1824687927c36643a3e199366ba8feb699a9483359547417e0bf4a44a4bb04f99aa382c4518fe1e24a48747d9f0bf8bf0cd47d295d56d07f57d491610c118e4257104a49d1428497e1313c42850928c14694857c94ba656cb7a1223e5851d5d53555c504ae9490c14d460431d4933415f2ea504ae972524c7032e4e8fe5c8305892920fe2ac3d89b274c769c0f52ea314c2b12ae9410afb02575495f459c668a493530459c62abacca3a31260428465c0f55e49d1422d55f1fd490b3b2ea082fc519576fc1892e42ad992d4574f104bda717e5c8ae9e251baa9aa122e216f5c5352ce1991835fd350beaf27eaba1563327885583f98318ad8a121d54d4244608c70f262b5a0b78ab664cd2942fa5bd7904f8bf29421c5596a5c9fab6a62a5867d5f2ce32e0ba8a34a59f21c4a4b097ead823e4e97e23ec8aae14611a59c8700f23fabea59560a316aad9574a4f50aba3e2cabc9670a5967594ba867cbaa925746455735659c16abe9ab1976654b5b47f01e25193ead87899952c0fe51aba628574c515d7446fc2d4628ab6a4c9b320bf9462fd5b4a5354245b4b38322ab8d5a96b6b3216d52d7d4c539)
(br 97
(k 9 15 0xad89126c3f4988332ba8355992343c93e3468f99ab6a520fd2ea94a9a11f0a317ecf8668bf2356d2bea482e4870b7a6247ca31092fc197664b911f5844a45c821d9d18a78832a2e48747c6296ab683c49494214662a12baa6aab828c9eab60f2a38d5abe02b8b6a8ead94657d1f062a8e1314f56f23e5384d45d44f46696659d6d21227a98ade1fa5bc2dacf93609751ca4abe15f2debaa6a8f90e2b651c1822746bd3555c5b4fd0a394d3148f946ba811a1e52951ca499a1315fcafa7a4f8af88f81e4b596aa085aa7ab68a094d3f45fc2625a89d212b782be4ea125d5574d4bf5742aea3815721d7527a33457156c785189d19a17916659d6d26a07c8b94f4752ca9890eb784e8cd2ce4f484abe02756f21c5389724451a5e0b79fa040936caaae4e8a304e8a356d670be93a3348496f2845bc2de5594a0cd5bc754c4bf5442c29a8c50a6a3eb3827a0b5664ba89d67c8713ecb82d448ada8fabe131644b385f8be8274b94d59105cada315671468faae15f4a43124d95105a97e2c55f0af9368f9670a316262a120fd0870ee5aabe05e9464f9e217e08767cb3a3e04b97e5a89e8bf3f55f4a42ea8f8c55856d56d39)
(br 77
(k 9 15 0x2925d45254b2a22a24a4a698a18351c524a3aae8f8ae894a7205f55f52cb798316f4bd6d1751994e4aeb3e2c829266894a72af8fa2724a4c53d423e284cfa8267cc397d19768d2f17e33e31c5f8b160c67d5d17918d3864bcb7b2a38ec185f831d874bdb35455f09a8a354447c67d6f2a2a085f851bde2c4162b6b3e23e2c59111f2fe2becfaea9cab61715d45b4589914e4574518b797f16f63c14650992baa6aab83665aaea0b92d451aca058abecc84e8b9204584b285aafa5eada15d2caaf828c274cfafe8f8bfaf2b6a9202d4b918728d6d47c5081462e51f5b59f504284bc8629795b45bc5fcb78fa1e25bcc51dc5b4574a102b87b1fc4f98a5c8a34d54b42414947cbfab617f28cc9a8e0bf63c2ead18b0b06063b069e863a5ec381b46397e33431d3d70d5f0518cd1fac1a8ea886a89d1a547c508c295d3326cd4755c57cbf851d612fed78ae9511ea15125c51992628ba82fead97e1fda706a8e22be438848c2a924eafa5082d58111a5fc16a848c15b4c4861cc0abe2ea61cc69815b4c485fcc19872e4649fab08c399716aa0857cd3ba65fc3245b509332c1aba8fa968e83f59b05a9095b54102e464b06b28518b91567c8439950b2b62c1a5ea88a695d11f04682b89f654bf162dfada5bc5345955104a59b3265fcb797e3de2decd9469ab22ab864497ade2a22da6645b56f67d5751c29a18eb8aae0c39facfaba1e21b347cdfb0e51c3868f94733ebf85f49718e61c34e61d1f0c731a97b6608717e27c55afa31c5f4f167d835b40d3b0a1725e88121d6d0c2aa2084b0ad397d06047f1fa31da72fad18d389a97acd868d8160d6d7bd6f52d31)
(br 67
(k 9 15 0x524a595115f14955c57cb792f52c5bd512cc33e17566cd1a8e5355747c2dea894d15f2de544aea7a4a56716f0abb3e59c27aa595d5bc7f06089d52c6645caba2ea16a2ac52cb96653957c0b9665392de1562e4c14d4f5047cb7b225cd5d02dec8ae2ab85c5915ac356b7aba7e85bd5d0ccb0a634f11823325a8fd5bd4b0b919b644d196f55d6d18f2ae1925f42fcb915619127a9ab12b78b585c860d6d28d6f4bd5103056725eb68c89670caadacc8b398f3c5571670c7a3e13a97ada9c8b99651672ca978ab9672fa594b9b1ea8b6628e5bc3c54b0c2a526644a4cc96aae8ae9952ae9c842804d2b4b92723c46252922c282ae9472964e49d2d47f0b6985332ab855cb53563055d0b515d2ded58c152cfd67d310a394967c57d4b15f2cea88af8c116a3f45444c8a8a924eafa1576643f575028c5d90a648cd544182a58b3aa2558a88fd14b2ae5d51f15159c12f325512aebc93ab08a384d4b29613f41fc7eaeaa589a8a5abe26a60c2be59cb58fe28e52cfd76d1f0b513a30452d5f0a596a7eb3eae8979571b716755c6318f2be7e813a4d59557c59d2f1fd512e51d02e5b352c6cd572d64bc574ab8cb96752d9f1890b5175575412aeb7816aa5957524948558b5162356be9674e42ba356a5a924a41ab5b4ca8bb68c2f2b69952eacb9670b2a965d4b3b661292babc9672fa5d59f4e47f57c17532466ac20a35d4f12de2c22aeaf82edb74bcb78c61952d652d2f1850a130a59d95366af96f1fd5105193e17555c5fb1e2962c42ae5ca3a5955f0ba95157cb585ac7f2e52f0bf0b10b55054b1514bd6f4d509)
(k 8 11 0x15714b2a2b391f14b057cab9675b4794e4669ea050b0234a6685c4b93f54b0af8bc9672752f05c9fa1424e97e13a284cd5451d030e8faceb68cc84a4cc99a469351792e219ac39993f5570b38a69575b4794e433459cab97d2fc2e478a5ea8a622725742d45188b2fc14a9893e09791619a4bc9d1ec5595d2964b8a305f93a28c8d0aeade51cab15c7f0c2aba4745a91d2124bace13929284af22124b8a10f51494249915c1ea7c909175474ab1fc13959cf515d4748d57c27c11a504b5059d7d2dea594a98852c55aba5051d3f428e535290a3a5213e9eaba13e55c55d390b517251cb52747f0a6aae16a61c60aba7e8a38c3a9a62a620cd182a4833547292aea3a14615d57d491751572be3f825c28c9f56cc54e50912d9f))))))
(br 110
(k 9 18 0x2bcd514a1e23345a9090ab4747f0c919a1aa618aba3a4247c936296574668870f11091b41f29c96a2724249f18e4d88e9391fd5f15f2de15e30d4d14a0cd5b4b19095942ac638d5475510cb95b2deba8ae8c30b79e2ab8c756413a7894b0abab2ae8518ac9e29c9ea0915451d4d4186a0864a6a4e4fd09f139161272a685d8575ab11d6648493e58c3c47f18ea4abe23a425511412727e8a58a8a3a9ab5e029da71aa0fd4f56f30d6315d1860872de61abe0aeade51caf0d530d510bf8aeade57865cb79e2ab8c74d5590cd15235463a3a424a10f52ee5342823f87b0de535630f527a5789e94d30e10967cbb8c328eae8848ae90921cbba960873d484a72af84398718e09c9567c83c4f50f1424bd1923f89093934461941274ae8b79e215d3346197e2ba3f830ca39565746a8618d53c4af2345349e9412a56d0438a332408758d4127a4e4c33f41563e4872c60c76ccb1a3a4243e4624ae92131a31d590c19472ac6aa3a424af16513a2de3a8654b89735bcad95e15b2e6b78ab2fcc35456705bda35445bcbfa6a31c4d44d47eada58cc319a2be5acb38a30d116aa58d518e8e821cbd4251f1211355ac2426a8c9574668ca9630b0a964d4a6b0e2a25356b4748482c6a6a5e29a0f1534d91463785c5512720f12c2b18ad9475654d2bc1e25184599a2722da2754d4849f30cc5)
(br 108
(k 9 14 0x458a720416ea099227a2724f4c32e4296534c50c31671862f8628b195a2cc6f57c30c598a698a9782b54d2424f4bb16625ebcabe059aba9e9fa3149f060d2127a51d7f13d282b78a394929a9782f2c395d2d2a48b1a9a4f55f2dcd507a852d994755f06aab214a3545e4c74755108e84b87f13e2345f57d9f0f509e9ea408acac214a23e5b88f95b27cb909e95957c8eabe4bcacaf22848f82a2af8ae56c9f2de6a93609f2de628274639a70fe8e831cb313e92abe28207f52d251e45bc172a5a4a18e8ea5e0c713ea585b961524cd5dcf304f4a09ea4956f23a01422cd5f58cc34f427a26d5f18a23418ab495727c2824f56314957cb73d4d53e41575e5510a6a6252413e7ea827a83d43d55957c0a898aa693d51c92a5e0995bc2646282c63c98aa6a5e538628a0855cfd2bea69ea29a9293e618315313cc5d4ae89e9752ba4f8af92f58cbb80b357d3d27cb19773342424f55f25e14927aaf95909b5e4598c527cf5354f1)
(br 106
(br 122
(k 9 12 0x4ea7a4d4a0ade16f33461cbb09eaf8484cd4bc56ca384492927a1e4fd048859848ad2788fd4f5092965d4212acaae5a44d4fd1e40c35d547040afa2dc59a921862cd3d4855f03c58358c1475d4b1ab2595214bc9703c8da2447e93d07895d4d4a69471490913c47e962335570cfa7a51c9157c4f4fd06199a2ecb30789363f57918ab484d8b4878aea274c32ba0bb13aaf8b302ecf126c4eaf2a4859a7a9093e19a3f45245e43155d51ca5a4217661c5cd4716704b88d59cc1a8ecfad21fa5a42c47e9355e452cae98a0995740f2aea7a2c45bac6a08bca925d83c87e94d26a5885b8ca9fab38909353155b77c16ebf98f524a6a7a2dd5d30e63cbb2ce52c5e462852d9d0c4a924d4a5af2bf850569296574bf99f59d5b70c0fa3156b17906f3154b2ce2ba2ea18aaea4218a2c468ad2a39560c4aba654625594844941795b4914d54b0b69092ba489690bc9692c4fd5043f41bc4c9662da1725a4fd59d3d5bcaf)
(k 9 14 0xc528e23e5bca393aae88f96f13a4bca3aa22ba9095e05f95ea8826cbf09b0bf2bd5127409b57c9d15e03e9364e8af5452109b15e4d4b54740aeaee26d5f524a581229295e6284bc9b03cb0e296b784096f2ce9798f2bd5104e96f26c52c5bc5bd512964e95e9aa122924f4a6822c9f1292925791a16a42414247c9b27c63abe11f26c638458b48b949459c2d2b38e226d0928e57aa26682456d0a3b129082bad2989314b6a9a5442baa8a7a17757463a6a028459b2e9eabe4bc2825456f2bc67d692ba5448b1572424e89e89eab62ba4f40f29498a5454725cb782ba5a5472a2629352bd591512de0a392257ace28e58cb78578578deb3a7ab69860a69427e95104dabeae826d4903dac69e96a2c65dc50a4a18f28e29a929295b45dc534bb9474a4fd2bc027459abacc97556492abe54424a30cb323eb693e668314ad13a0bcad24d8b69892a257a9617f57c5442755f334a084d8af52d5d12f15d2a252dab15f2de4bc274af1dc15727464ab2bf855d7715e598ab94b31535424f1))
(k 7 10 0x7eac6a094d59c2827e8a492f2a411a558990aca72242ad94725d5f3d40b78de57c8d3d410ea68a593929a9087aa827e97a057a820af504a4ada15e57d4d3d425e2be4387e95eb3a4a6485450905fa9621ccd15f2cc5442fd6d5341bc4e8b7ace2dc54817c972eeaf9ea19a296908ab94e4e89718ea885452f23e4382ba46a9650454b3e0c7282ae8438a752d77474f3))))))))
(vacT 101)))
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
(up
(br 167
(k 9 15 0x11d28617a4753111b17955d7d0ba94e1d6a88214548bb4c5455041ab51c9f02baae19a7b97606e1572f45ed4d1c25d8a68e137ca75a45c4988679430cf4c57d1252f4708cf31463831d7b12528ac9a860b110a12a29cc7475315a42d2a1831d1b2d298a8229a4c48e88e97a11d544a29575f42b4a68c72ae9294d0e3474bd0ab8c7474e15a45447083ac53aa214a495692f5411bdc30f51fa4d4928a89614740c54d551062ae2a28b89614948e87ea36be82e4fd0954741727e8875c4bb8e92c29293123a5e831c84a4aa897d1422c25e8515790f14c49518a8e99e18a51492817f514b098ad08a291b5e51d535690b4874a8a928285452d2848514ed1fa8da824b8b48cf074d7548468d510c2aa224a23ad9ad2cb92e0424e99ab5a4bd97621db717b19e23a3f492ad21fa47467a364baee1ab5d43f4335255a429a23a425775a42ee8e8f546d790909fa4d4929d263abe1ea4c43ac55d7d1e29a8bc8a719e10e15a678a73d4768384cb14e1e26798aa284e8fd4442e230633ced19aa28fd484098aae7699e8d8bb9451774c4306768fd4849a8568bd8bba8660cfd444c706857717b067b42bb98ea182749718e7486784e94a2c27598a92a9605959346c870a6ad2515470a2a3a1694754727c29a62846c7895255d1d0789471fc9f33cfb0cd1455e4334768fd0fd3ec14a7eaf20cd3043b47e87eaf23ec2e45298ac28928fd5a4494c1a9a4f9be1da2e2a294d26a17a334a6a4a29a0bd3352526ac28335ab212445790384cd1daa294d26a2f613a528cd494e909a94a5148494d15126a2a25d4544bd2e29294529a758a296929a7098a5d8a294d26a0992ec668b14945dca29932124457931d37)
(br 117
(br 146
(k 8 11 0x12eac94d5a45c4a6a8a0b4af2b094d0a698f515515ec2945698eb48fb16925c25c2525355929a67dd75a4c75ec2d23ed5907db266dd655dd430cd96e0a296e37b0616166c7daee9f8ce84ba9a33c5357d0c566c66c63cb8aa209764c38d9b5356906785c49d2dd973ec28a5b831d592ec64c5b88b17671a6eab89b82b29488765c9f04eaee1452d294b2e15125c58478a0eb49751e2274b69455dd8332c05449b0b2af2548a51ad7b6fcc716d08710928a4baee55c5dcc733d4b)
(k 9 14 0x2be6fa4225213a34ea8816e7daea948f1484c504496e37c25c56819ebba9660d0925ccb09ba125d825c4a84ab065fd472ae7d870a6e8496e62a8a05e46fb02d5abe55ca28a8a9614b564af9572759d1455b429655ccb16e2ed7d0bb95f52c6055116d55cad0a52ae2be19ea5831ccf55d811765ea129a82f2ab9510ad51428a5454131d1f025c43a963f8544a0abe5145b425d7752d832ae0ae10a4dcaba8e5b852d290a59574d4a09720bb92ea5a8a6785f4b6aae1812b415a5d5572bebe96d544c7424f50b904fd832ee9494550415ca39453ec2be594b49572a2514d12825d8ab9510af9575d4a5a524dc55caf93a16916955c9fa52b694537c4445d4ab9656042a260ca3aea15725ca5a8a2ea889a213a5445ecc18a8a9657d6d28a6f8bb8baad2514a8a82639fa14328ab095909d1322c4529612aebc8ac8b097919eaba12065a8e2dd9b09482959b60d470cda52ab9be09f0ab8de42a52514b70b737c15a4a8a531d470bf977306948bba8a9fa12b48629570f14fc2ec274a918aa886782b452aa263b4617d16ea48e30c71c61ad9d0b7314df14d1a355c2ea14a7a98e3c4d392e2dc838ac9a931dab06797534a665a332eabaa20c19962ec678b74a471a7ebc834e5ecbf82b5a75e4c705698e55cf10c52cab0aa2176a1860ccb1162ec68cb71e29fa12af81dc438b12be4d8275570b0a9a2f494a8e5b8b484f9e255c22c0f2214951525b8ad514cf3ed1d))
(br 187
(br 93
(k 8 13 0x334a2a3a3349aab255ca6850d250669c25c54512553569092ad251541067a8a4fca69252ae19e2f44754d5a4a092e145584494db88492510931d7b5a42945c8cd2d2ab8a484248d925514ab9495a431d415adaf29a524ab93f4742364fcb4a3abc8cd2824249a8ab97b3565d4d58e32c231d692ae4fccd13f2f684a4aaf88e94d17946c9a8474a518a19a3854d26aab84a48d8f147442466a4a9f84251d0848a54a4b08c7495690b892919e3859911d4fc19e60d9f0e5aca384e98cf64d0934e24a24a848cd31c1791d2768528b93f5cd1091725347098a1a233c2d2e694d19ebc9af16b2f26bca10973151d46d455cc19aa09212f60ce941142534cd495690b92121da424e151537)
(br 91
(k 8 15 0x66aea3f46ca9a0ed1fabda822ea49484830294a9a2d63053506ca3a425475cc182b0860a367daae2c224aaf87aa8203d462a52538a6a8eb9aae2360d2ae666a527ea7e12a29a6289baca0cd4dd7b0c9a8657c9baea2ea51c9287d925535574843f45946289489f9c2b58948cd2367d82c266a8e31d094744dc1f6b086ad792862aed7833d9d2f250d5f4a49b99a0668974a53f475255a43843564b99e5ac584a6b5e15a079494cd15224a23a314cf25c22433d256bd690c711b33446c4b8c7384f51f4669792863a41521ea6c89d55d1f15dcd29219a2744b86886ad79335291b213f29c8f9c2015d3f0dc15c972a46c99e8e83d4d10732740ea848e1364c55cc29a4e83458325c0fa494e331d3715708e92533cab8e10dc1ee55ce12744746851b3562742a56511b38413a2551d3dccd3ed45)
(br 103
(k 8 14 0x15a7b90a3343c8c12541825689916928a1731f42b47716c4954b2a48731c0a598aa28ed4247085d4b9a5246c78a3a1da52ca6925084ad257ca5aea0f72965ed1b19f4954133446c789b20baa4a66892a1246c7a8669253c4c127c1da5c84a8c50f12d2365790a28fa50c3c53f49476a3a1413c46c8c10f1182929ea0628629522b41f4b914236573514a082ca948b93d43b4568c98a15cd450ad1723151d1611452d2948f14953f051492a52204a9172a5a124b82e652d1b1b423a335691251253ed452a428a548b62d25043d49291d13f50418a8e83049f99a425255a59b08d8c155c47419a60a4ab4836463a1218e25c62a36a2851478925584b2a1228a709523044747a9b20da0da508a296112abc9433353f5cc334548c1092ad22ea1e46ca8a55c8db3e03699aa28669da152335254fcfb0515091c2548d90f128a2ea9299a05d3344ba360f519a3c91b31d4b0dca7)
(k 9 16 0x504908b5866a4a2e45e55f1daab8a087692516124acfa6ea2823a0cd21c5eaeacf9574956907a9821255a4a099a0584cd4956966ca712528a09f8790dca91823781b8ee0fe1c6ab93e1e257ca597514b5146096921c28a8f85f4d11da8e8a293517a13a7685853f296505a92d2284252a29352825a57d424514212b48d928ac18274ba9694747a9091fc28acb90914560c574949732c10a10a7a90909299a3d4ad2541f44742cad59ea0f715cd5875334514e1254a913a2ea29a3b423a688ed24abaa421da4c4bc83351b5041fd2552c14a9b85283459d2f2b2a962e64dca5972a28504848d12b4474a08594cd494689521454241794dce30fa928d12d652ad24382ca5a5251d2568b49a21a23b4a09092e45143a97d14aa2969344a58b9262172748504a4abe0baa58d6d582954505cd79515090a69412d252cd16a4c9b064b8514a092e0e9664baa96145292548bd296296494e92622921a23b492a964dc6b6ac3d4a283028d88ead2a694907e9a21faa0a96d499313729666b0611d3442ea909da5054726c28ab494107d1c2334385690cd1a24d9061095a48d9790ba8948bd425251faa1b362d25144e8a696946c2fe2e5450a292567d6950c24aab892ad22122e44e91b515795cc3d4236669da13119a8d9115e42d24c45ca36445411753562f27a8252a18f2274cd4954b29cc7))))
(br 207
(br 77
(k 8 12 0x534a58ab982768514ab931424f503eaf228a508e949423ecd96912529a1f455d1f05ca8a7480e11f57929c5151f20d7303d5835349aabe14a1fc3d49a9451f45146b4dd4524a3a4c186b23e1255a4ac9352bed586683a8cd3b468925274494c103d4612d2a68a69695151b52cc70419572be4dd4d05154d5cc2745c96d2c2a58cb831d4b1728faae7682e2aba8a7e8a68535731a152c9b9752beac84a58529a3065a5755140a730652a8a52d09494df)
(k 9 17 0x8e996b587191f1ee0ed09528a494cd2a45c99eab93705ac9a9453dc4599e16909890a5843755c5acf738c9f08e8bc9c25146f26a5845ac129214b099a295250e1172768ee13556453470a8a24a4d4a2a129b85a51d3dc474a68aca4a4fc47484866850a1292ad2839761690639fa212928c736e41dbd2124fd6d1455854b60c9b9430735a75149f8a28c752c5349b86faea2ea4952114d0f118e304f526a19a4252552c18e24ad3b0a5340cd18ed3b0a535b35155905e5252daa597526a0deb4e679375149fac2197474334564a28f123acb8a198e4dd255a57308ead237c27e8e8f532c4749a88e94d5a429250d1d24a9099e29a1415e57514d2ea90833ccd1ea3854b11d212212475255a4c757c23a3d5490a1aea4952112523ab483d49299629d3f0678c732ed78c1837c66ad223667b2eb98679f6a2ad6438b48534535253349a8ed55c7b82b266a4a3b537038c8765c5a4f707e8cd5a428ab4af629a3f55f4dc26e305970d63dc24a57ccd1da71aae6f838d5710e28a1452ae84a4a14a212be8a10ad057295254747692e658334a58c10a599a83860aae19a474629ee4f8474a909f33438c5c8334848e12a45755c2c4f722c055cb495f24a3e952948929e28e8628ad4245c92e6782be55d1d0a6a3a5486695a4a87096d0609da19a425255cc212c89a71c2af828a8d8c11eee3ad64389a85c8b9a12768be9452fe60cbda3a23a28a84a4a4b98e25855ca2a6e15766cc194e26e3dc5a4b09352e4334c10b0b363ec2aec28a29615a45e4b4a9ab994e6f8474f714b11d1eaaf8484a293a37c60ae6438a28f51611da8e8b48f50a913a5851d4949732c15a5d460ae6286af8294568b91fc2b45c94b60c971430a2a8628abcae614d50c988c152ca731c73))
(br 217
(br 57
(k 8 13 0xb49572fe57c66ca714d28e12a608bd9732be55c5147ead25c82b255cc14dc4b93608496166d5714112128aa699716916919d212e1a8aa384754729a9f8b494d55d7329cdf05e4ad474528de52d470ab8de7b8b995f21c13aab8364608de37d4726c474768a6ad22e65eccba8a1ee28acb95f52c65d5725ccb098a962d250d5f16935652d73037c951724247f08495a2e4a5b064b855c55c7525c15ca3879182a593619b51c2d2a19795cca58b48535735e498aae5398e0e355c4fccb9570a6aae2ae5853f29c474bc89091d37c4fca2a12a3ae61454fc14d5d5455ccbda8227e0cd3029fb2e23a71abe28a4241c24a4af98a12951caf8948e32c2a68b9a8abc82f53f28e57d0947414e66838d3f29a8e855ca7425255a4b7)
(k 9 14 0x1c64c44747aa8e23a7b8508254afa3a145165495571ee6695267814d262719160428fa4c4e323e33c3755c16ca288b1572d6504e33dc9f0a389d5ac9f82d29494551c8f86f55c5047d89d3dc23a4289f8f70ed384a918212a514b099a1b828ab093a23a5483354d0cd14d27e8e9c24a9be5b88d94508528a708504a292a6689d0d928a9f84fc832be8382d28e8cd5acbd9ee2d61bc5349aabe0cd1254749890a5856905ac850de5e47d1250de19a47453545214a126a47d7355cbb0c2aca5a4a28494a75d428aac9691652c25d4b4a8e3dccb0b6a964fc5d428eac96d52cc714d24a90818eac93f13718e84a4ab485a45d54d0c733d4b07f28e32e6fb8632e18e25d852d2d58a3a7ea2ae627e090b6e4257d0449ee31c25c63b6ea2a9614527eb984858121236e36e67a8aa5aca109484302a684b94b33d455845347e82966f93f51452c9ba1292ad2c186bd492b251c71c17d30a84a8ad7b861412d24d59b28a03b2a46f8f713a7db6e0a0a8a24ab496e2d267a7eb587a8fd24232e2da38468d5931d4b27e1752da27c31c9ba12928fd5a55f21c19755c748ee2960c151c8f85755c3706f0f51daa58fe0f23448482745c8a152ced25c1e415ca387933455c8d9822ae57c57c3f45760c55d1f25cb70a6ad229a336b4aae03b93a5d54d14524ab4860c538fa2ae8f8e925d730a69694747a92526a2d2a095757c514928b49471f45146b2ae9b85d4a71a2a696d3d4504fd05ed45534988ea29a3a498afa1312f6769413342f635829abd9572be66af23a52552cc711b060ccbaea4dd1b51428a55d370849325b4a28514b2aaed097552c304604ba945535733b4514fd12904e94e5d4afab213a14e41855d97306baa8a13f33455ca293f275094941832c231d4712929aabad22d2564ab93f03ec9d27ea291b5357304b8b74fc5d54d57d1d37c9b))
(br 227
(k 9 17 0x1611615cc27e5451d26ab58534baabe5cc5ccc193152c68d1d1ea4946089a9256144754d57ca199308319157d6b544c70b69ea15f5449fa3a7e814e6f8cb18e2921c63ed476142be0fb60d4727ed88a887197d0bd4a5475ad754742e660d292c21c64dc4f94b18eac8a194b1e2584639374242c2a88af9734fd1d4956916932e386538b096932c0a6aea6f89d1966bca113f50c7484fcb4b2e19a2a4cf0539be274b73ed730b68668df5a4fb070cdf35631d695cc1be31d6d125196b4a96c18a38b499719e418d79435cc236538cf0a913a5b9f6b5a8a2d214b275451b2057284212cda3eab85a55f1821af5cc33460b36ab813a2bae655c13a378668c13ec28a66a6ea389e5b823a515692da7d9370b68b497551c538495691fa9bb06a58748b49f629ad38474a746c5a5375cc05b52560ccd1974756957c08e9f6d196965c0a294ed39f66bd7302e25b5a5514b49f64dd930b4a3e494d393766d5737c3a40fa2745e8d6d58a696947c0a8a828fabe5cc83035abe5cd3705fca70a2afe28ac18d6ce8c094524a748b68bea8a8fa966393630a3eca58888c28f54944c45d4be96d4d42fa53a4a84b360df16ecb8494d1ab2604e357c2968495f1f60a731c5a4a296e92afe04e9423f84249d1824385a4a389e14e51d572dc28a8d866a4a26a5150937c2863f8a731d731092d21bea28424a2ad2b985a5512da14d37d8157c21c26cc713e29d4b60c73)
(k 8 14 0x42425c4e89fa128e85d49d3b428474a4a0fb26e4e8aba524287313a18113d371d24c426ec19470b92361b9f6668d90a11d24c41b27a8e9262c187694147c972dc4a4a891b0972ae1754241cd59262909da2be26e57d5913f2963069ba12928fd15730616946c8fae62d25cc5f4c9aae7d8545970d6afa3a6f8ba9650a694b2a2c19476041be68d5f28e8e857c9bb0629a2e6ab94e23aa3864dd305eb5660d5f28e4dc6b67429a76852cbda827a855d690d2a12afa3a8f8495593a455c3b54b4c4c7))))))))
(vacT 119))
(vacT 61)))))
(vacT 100))
(vacT 151)))))))⟩

theorem cube0 : ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, true), (99, false), (91, false), (97, false), (105, false), (101, false)] (rootT 1) := cubeAll.1
theorem cube1 : ClosedP 1 [(145, true), (123, false), (103, true), (163, false), (171, false), (131, false), (115, false), (179, true)] (rootT 1) := cubeAll.2.1
theorem cube2 : ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, true), (99, true)] (rootT 1) := cubeAll.2.2.1
theorem cube3 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, true), (119, false), (113, false), (117, false), (111, false)] (rootT 1) := cubeAll.2.2.2.1
theorem cube4 : ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, true), (105, false), (101, true)] (rootT 1) := cubeAll.2.2.2.2.1
theorem cube5 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, true), (119, true)] (rootT 1) := cubeAll.2.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1.H4 := by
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
