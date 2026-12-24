import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Branching certificate for `Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H2.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4`. The lane checker on `Nat` bitmasks and its soundness proof are
adapted from the merged `Green14.W_3_15` certificates by Michael Siebert. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4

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
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, true), (91, false), (106, false)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, false), (103, false), (115, true), (167, true), (99, false), (97, false), (105, false)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, false), (103, true), (120, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, false), (103, true), (120, false), (110, true)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, false), (151, false), (155, true), (99, true)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, false), (103, false), (115, true), (167, true), (99, false), (97, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, false), (67, false), (55, false), (193, true)] (rootT 1) :=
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
(vacF 136)
(brp 142
(brp 91
(vacF 91)
(brp 106
(vacF 106)
(up
(br 103
(br 120
(br 154
(br 177
(k 8 15 0xd19570c6ae2a78ceaa229e3745ab124c850c306ec9bd5842fd712d4264dd1570e6ae2a795166414aa79251511865f85a956c49520a55c4c29a12c2342ba8bf2a24c54f1ea3465849896adc8ba97118d545990638c2aaea7b125c818b4f55729e5a95106099d5c4c0951295090425456acd08515a332a494a7161286bb86bd8118165433a2d58134aac82d5bf47c0834246c989604528bb316c68ca8bd8c3425a155d7310910931c6045daae564bb85dcac9812d4a8a3e17a17e32cc30a1ae2564b53ad5f05c4a898162c16ab895950c2d59d6f4988b8989212605a10c0942189605255dc23c5a8ba97130a2940d6d39a110647a9e1ab604a8a4a6386252506848f5fcc5a1215632c624b891e6842945598b20d4f3dd4b)
(br 165
(k 9 13 0xc098518d302608539771ee1d684b3aac8418eb04f29e5bccbab265d752e2a79063167596a0fa6e82ea51d9114e2de57d2523c6045645d509284c129433a62c75ade0b517a614bd16a255895d5572be16a2945e8509822ea9896a2ea5e8a50d094260aae0b517acb85289116aab94eac8e2e88c5831d8b2ae0b52e46347d0608a918e558ab8c6528c353d710ab9773ec67c5a9570a15dd09063af65dd4f0b7b2e1855ed570674b5425771c5596ec55ca39b118b2be92831a18d6bcbbb324c8638c11165c8d95c45dc55cd5b0a0d95dc304bda62c6ab2a79ea0be8608c59a732ec2b12ab86ad8157c30215230429e62d9729d8955c1092c58157dfd5d4212bb8848fb2e6ab872d773161ee34e5dda160c61a9eb88c58312db99762d6f0c757d51098adecb95715e3dcbab961d33966ed77316a785a8bb9752145dcb8845ae65d4993ec614d082644297a3225a9f606f4915ccc297a2d59d4242be5bc6857365c53c5a9090cb97a2d57555cc356487)
(k 9 15 0x2e6508bf564a3a7a2e22e2cc82eecc8cbab2624b517aba835ec582558b625750d7af6b88baac2be8754be9861727d85ca4a1d52fa618619f63c8b50c315934e43821cbd1952d47db8a32a32a495a50990cb2d4428791464394eba832c87052997694baab2989865dc5c42ee8698b665253046cc2945386bd7d2ee564c496a389710634c085ab3265b9609114ee399f1ec16ad79a130c87425730588a523c658bb9733165ecfb16a2b217a2d468cbd9f6e29775d4664564b0b46494c105c5733165ddd517b31675a12afaae030c84b3a615595cc2e6ac85d57d53c197326615595cc717446acba86ad831722d56116f5641721ab374548b96a5612121932d4ba8644c297232e6ac993ec2d4c2a12acae63062e662d575f48705dcf72f66ac99017365caf3ecdd1770995bc6442bc65c64d774259d5ccb55643ed5769545053d712f41752c23e8a72a410e2bc971af51ccc9892643122a54f3041c9332a7ae25bc2c2a792a3d4b95f431c7a81f66bdab60cbf97b5841863ed8351cba853834661a6214ec59562fd6f644132848fb09929e3ec4247d9d6e58186366c68eb65c972f604797a848c5a4a2f660d4f31c2ead196132e34e5ed8b55daf57d51)))
(br 163
(br 119
(k 8 12 0x1790bc92aba8baaa25cc2f2ca99151561052af65f453c514bdaee29e28abbafa5581d6bd8c0aeebc90966c514fb06d0b53444aae6ac82d4478a766c5dc2d4bb8a75f4830bbaf65f4cd9f607d9852f2ba99930c1ee51aeeb9aae08b0ba8fa558872d417a8494f186c89892c2212585ad2f22e6389612f2848f7604b514a0712a22a579254a305298621c8f0b9aee35e5cc45898a7e5a8759775e41c31d6c197f22c21c759771d6c1977156db9575d4a89f6036b72624b5162161654d287d27a5ea121062ac2ac7db42624c285588365c32abd97f70d4f21569)
(br 161
(k 6 8 0x29aa785eda31771755e59b564b78bb867d772f2ba96f5842f2be8344bcafa7a866d790c9afaa7aea0dd2954f3363ed67055b463ed6f69551)
(k 9 16 0x34ac0aae51428ab3a9a30a6942d410a57942ca8c28c4b4a51425ce188d942a6a9e28a84ad21911312bcb513113e5cca59862fa1c5182c28528b5694a6ad2a786086949316c5f4d29451c41a252945534fb038b4a1a515623c711c534a5396a515095646044fd4530a0d890e32c684c35cc6849897d52c21c75b36ba829e98aea2fa4a4342ba9935e4c0a8ab381bd66cbb90e374908d268458b2a32a5f4d0a9e19b47d795d413f5e54534a614654d0aea66cd0aea614ca9bb08729e2bda50baa52342a29855e4856c434a7d94f305690cb9852f21a5604615754f46154517306194ec2979535571210a697929e578d08cd8a15e575212a2ace04bb2eba97329a12abc8cb97319f1d6bc96a058996ba8c29791628d8c130c6c46957518214aa68514a10529bad28c316a55a9e11f1624783ac3ada55d4851a5304fb5a57b2c21852ea30a2d5a53ecca85bcb99572d21692d50d6541f6b495729612a47b0ab0821c61ae62e665d4b0fb30acd96729e0b9aee08529cdd6540a5615bb0dd694fb17b08f18ed9a9eb4a620a72f2ca8b994b14ac28e099530a5e4a7aeaa6b1254855ca708b14ebc8ca9450b494d2857b3ec10617a264548b39a2d2b2a1690d15149715617a264bd8f7196cdaf208559c3447106894a2f579424af0ba87dac2cd993195189644b097960c32a98ade1a20dcad2edaf21892eacd99119b2bd090c890a7dace438548688a5095265790c494a032946ba942848ba827d75304fb3ac0fa19629a688ca5e8264d137423c848d19792ac5f4baa9652814d644be932294d1152a28322a68b3b5e6884b97a7a98606558358428ac19750bd14abc834455aea7a8ba8c9b12d2acec886657b30664d7d0bcaea0c4942375936942ea6259332e10a6257b6556953d51)))
(br 172
(br 119
(k 9 14 0x912941262ea509766687d8a729e5e8295a51ab1566357519d4f45d53f2d45d45e46892a2f47b0a70c72ee688b5034a84a8a5a5771eeb9816aceae60b51c5090c5aa20d112aa2ae6bcaae1570d15457d1772f664c2ad8b5a54f28c53c0ea5183a92eba80a157cb989fb3643aee27ed18b9942ce93129e08728453c835e4f703f94223451aae0ab6748f94f01a2ba8fa514750870ea50851475156beaf24b96a16a12e6894f05a8b11f5793d4cb0bdb4e2d23163ad9b4fc04196a7b8c49a50bc92e3dcbaafad3956b1816abc92e316b483acb51754259b18b2d21422d452b4a2a25359b3ed5715127e2c629a2a2759975e4970b1a7a1a2a6869d632f6a898e14d2a2618b51754242c4c58a516a7d8bd93f30a5357955d5f23c24c61498af65844fca785ed432a21767d83acbdabe5cd7929eba92a2122a2154368a8b1a2fa5cc18ecd97d2e668aea2e8bc8fb2e620cf714d30a5f4c885ecab8912f5a553ca50558c368c055b4e4bac65d4a683ad752be644d2a7ebc94f3d412631d6316322c2fa694cb8835d412a5c57d55d4f1632863ec5ed314f457cba8164cdb3a2e2d2a1202cae2d29755e53f2d499)
(br 161
(k 9 15 0x4397b2c62e66945cc8765c15e2e6b19bab3867cbb90e2ac172a2852aea538528a71462acc713f058ccb57c12a558eebb8bb82ad9f15ebe843b362c662c9f99752ca70ba93223c0f6b189314b30421c99154c72d5a305298958ca882e25a85c4b5694b51722c4529eab18d597151497034468d451c5632ac51434a515b359c28a5a82144cb4a5e85a85a8d1514214a525dd70991771711a23194a28a4a956c88de81a26caee59da50bb9973266957109514a68a8a5d5731712ea3565d4d117735632ebaa4219359cbd98b5440b5196d29815dc1a2a2ace9fb3617560472c694c71890e326468aee5d5630d90d296a7582d5a52ea68a7eafaf20852bc2945ab022be16a17b65c995dd752a20af5dc15ebb96a08765d7552c25c24212a4295e10a43b2e1ba0af64cb51720b525c644559795cc8559c16a5ed213465d45c8908952ea42aeea29f619717757d75052b2204baf6cb83d8ab31d7d54436ade999065d31664f51771d53325c4b5060aee7ab1a32e31d7552d4f)
(br 168
(k 8 13 0x2e868979535792be2f2be834a9a6748f05c58d53c10e5ecd108753c8d3042f221ca7b5610ec89322121a253d5f0a752c5eca791f2625e57d1c4848a71a43c8d118226429e5e44cae23b86899119353c284f72ada5294254bc85e54d0c59796ac46932b88674be9322541c4a53454518b2ce0a762cc8a9a0a32345e8a532232d9d34a14d57c29ccba9631232c322b797b2faea9a5345a30d917b1725e82e94d2fa694d15e4193624b8b4a326bea9e7a862d57068afe15769c55d7b1eec5b460bd5fd090bd3360284cb12a7597a12e2ac6597b12a68abebc834eda9a9634d18bc98b326688b495f18ec59972d264c62cd1b4a3d4bcb9235264ccb9795ecbd08734a3d57153d75)
(k 9 14 0x16359c534a72962962e652c5794e0c1312da9c534a514b50bb94d29cd168c1d630d570608af6d4c28f752c17a2c45790a3042ce2bda50af182c294aa680b92652129a578a69eea29f600e25a94e68b6a4f4d28b19a551509025468afa388868434b8afada86657d1c49096a5340c1312abb6a73420c618ab295a505e8e2304d294d1320836cc3d8ab2144a8608608f22e4a56141856654b3d54f11b1a2d3b66bb9a3050aeed5868b2e5e57517532210a5d58d18965d69031cbbb1632e7da421772fc614c585a9753ed97050aeea790e0b532ed18c5a9e7aa960d18f5674ba9a21772ced2832c5fb0a43a1234a099694ba9a23020cb2f4688a5694ba9d6bca7e0d169455c6150918b3469f90e27e7aa7a14f2143ecbc82fc6e8d16d453c6eb0a4c8688c723ca51813d434e36a86a9e3447d82f5a72aebcaeaa68b384890e27e5dc1ea294c30c127e5aaaed182cebd95753416a4394d14d10ec2a967d80d12953f695091670ea8d15dd4b01f4a516ad294d5a54f23458c304cc98555c30a84ad22ea1a5294ba9a22d255cba9f617555d795343165d434661b0aab87daeea582eece8b3b4a604ba9a205ab4a5d4eb1812ea68af216a19a375854253f0bdaee2ee6146ac2bc5d8ab5dcbcaea908c28c28fb316bba9635211f65d855a54f1c55f))))
(br 82
(br 168
(k 9 17 0x62c4c9790929090712658d7a4635d105ed8b5e43565ed671c5ad07b8c75bcab95f0cea4a694235912beb38b397b2ea14f69492ad21252d2c59632f62d2a7abe4b8d2892aea59cbc8bc95e2ea3d4d29793ad9b6242a418b31c31d632ea55cb3b126882f6af932bca9a29633a304305b539ac499d6946d5630a310a7a94d0634b921458d094948d2f20af66c1a22fdab286305a51a529aba85c95f1a2929522ae53c12ebc8f557cef5c424a3024249294f57c2ce7594f60c690b396f2ea4259b061af24249294f57dd10ab9a25e42dec8a121a25782ae8f816c4b91e639a2424929d608f57c31d4b30c57c12aeaaea5a4d2a9ec4b8a3225a4068b4aba98d2d234a3d492bd2348212479d6e88695811d15d4bc9912655f0688c323c344ba8a72640c7344344538835ec7b932bc96953418ec897b1252125e4424638d2bd224a695ad6456710955c0419baa7b4a29a92ad2c4b661632be55d890d7b1218e61b461521c44caf201fcf52e40d125c639722a58923c2a47103aac4b1a31cb92d26083aadab122a4b89992f24ca9e2ea29e55ca3018ec499d3443523c374994257d)
(k 9 13 0x5f5772f255c34654a962ce5dc5f4ef1572ce54a9e0494855dcef31238a34a715090d9b0a6752557c1e938ad2834acb9825d57d1a43bc6ec2fdab23e54b120ab2145f84288f65c2ac509de57d2553c0c362461465d753eca91851f6af811e349722fc1a55f4954b5a4063a9659c6b11e6885dcb39a230ca789fa4a5f830d711a20c3365890c31a2949690b99672ea68952bd81b2c89a158cbc817662461b66b98928fb66d570ab0893ec53cbcaea15213f68571495693bc312684948d3a9e0a5b56c09711912e6c6a4ab19790a7aea34a9f89297358d6750c6d4ba9811850b998b27d251250579f65e8d29a2c8a5206915267486a4a1770ab71431db36354f5a40b12845f88f132758d15e434a31cd10b3a9e3ed8d2f22ea2f268819d772ae2bcfb24a49b12afa9a1a12e4344990a799f5f4b891e29e424688a6963212478b482c5694245c90a21217d2ea688d49ba4c83b8c703b9565c90a2c64248f2a57b05f5751976ad4f0971520ab1792657d0850a92fa2ac995c5a70b51792e29286d4d299d5e4345912657758c6a432292a521a52157766cd16cc99172255912fabc8132b894d644494bcb36da8a78ab3366c8d4868a5217120c68af2b9acea1834e4b8f72ee2f2b4a9e1795dcb88c32faab86bc5f4ab58c2ea424619b35f55723c424bc8175425a1645632ae054aee5c56307daee31d4d5a4853bd45))
(br 73
(br 190
(k 7 10 0x495a5025ca95d56309516a12a65ca905c92a478bf1325a9de1a56ccbd96357d570ba92a3d5511752f20b52ee779ee172265511511deb18388a959d451611822c23884a8b52ea6dcabac26ac951babab122d4ba925186b4b2e548c28b51255a55f0953463d55152c5d4494152ebaeab19512be65c129344bc92558cafaee2ea49425d4559d43)
(k 9 17 0x5e4c0a8a37a6255102eea2a864fc5e4d285e885132ca86c92a36442af23d5890dd17aa6aa2b382e447ace29a116364c48975448d05098e18e5389750c099535af17e77ac6c8957062c62d8924214ea6aea5dd570c121227a534a29520975149fa860caafede8428c114d265910d11f614d265955ec31c2a4eb15ec4aa2b3b360645255dd43183544534baaae0d788f2a4f72aeb0a9628a52c3eca58abb2e1f649469125157654a6a521255347d8614fb16a2c62d52552d892a41973ac23c578a959c29cbcaae58cbd90aca83825e5752f54d6e424a4a8d216305c97a25485654ba925625510a724a51417aa6aae2c69f9deb481254fd690d10673ec33e608af17e34525535770b49210b4a9a132a8b22338a884fc90932ca842af24bace1515e42d24a5752f69e8bc88d1825dd6155c2d2a584786e8952a551023d751293d4c324a3454d31d5f07a8d1534a58b49091a2584364b4a9aa28514a690a03c94e429ba2d21f6a592a5486456302e2665252eab4853b3666aae7785dd450d158c494bc85ed7906ca8a92b3628a7dacea1b420cda8abb8638c49513dd4b0bc98921429a6254327e0852f6ca86c86960c1824a85c97ac4aa2c88a693f05c8d950c54a8a17b1441522f6bc94e3ec850688fb24ade8928f5644bdb12a8b36b38bb9793122ea302bd9610a68b55d4b09de6245d4b38758d112abdaa2cd85d5891615ed4b55c1753ec92a960ba952a28c127a16a5d54b5ec10a5d4c284f97a2545aaae7785c86d0ca90a5e8bd8928fb2ce5e5830439f649589255515a42ee18b30a59ccd16a9fa4a15752d610ce87d10e42855cfb0fb1a2ca92a0b9254548d149415e688bd3d551034694aeaab855cbdb5e4fd5119130624ad2ad29e8548bd05e9f62a4850d13d40a130a3499a344468a94954d57dc5))
(k 9 14 0x19955cb186649954410ea885489931ab0a9e0f2264588cd15215231cbdac694852ca9584a88c482aea8972439213ec15654af650c5a53158c12e5485c8a93123198321d4f255750152baac65e5610de8c4ad2b09771754c54b04ab122a4b48625d51093725e5711b931268ac2a78bd835ed9ac277811e54ac642431c4a5576bcb4abe0c75d5434f4b50264b550c2ea344b9544344af9572a29e9ea0ef2be16acb9a15a437a54865ccc8438eb2d4a95a54b1750b496a7784a8d157d3d0c996a59c0f6ba98ea1a4a33a30c1867585d4b1952bd8b3868d290975e45cac6a182a469c7b91eb19573bcb5151054aa2848bd951186b49ba0b19162d5290588ab50c990b4aea2f6b19525442643bd692f2544b92554505a4ab91e3449516a0b55a42d56152c13d3447d92a0d1514a796abd859cbbad230a2d4316ab97724ab4a960b482d52958ca931c34a61ace2d218b2d47a8954a5574f55f0c8b4e5a43d45aaae0b09624a8b51633454f023c38ac62f25c5572d458cab97b255453bc0791a26ea8a1822c65e4c71791827b8bcaae4a82ae5e4952e4f554417934a5a8459ea495632a205a916b19511baa285e45ed4f24ab185c84c97318d1624b96a3346ea8ab3858cb092529eba83884cac633458d755157750c4b))))))
(br 125
(br 119
(k 9 13 0xb922c2eea285297d0ad172b4a9e4b8285453ac29e4b84baee1a146ca2aae1652ae4c96928a52829e8da9250c156c0aa20690ba3d8bb896348cb929174528e2a2afa06ad2915642ad255c03c9851a5a52f242a8aa39520992e45ccb48bc96951c2a4909792b4aca8a0932ae5a54f28a8d96a28e31630d57147122a88294a92e45642854729a948a6957014a548b55a464cbdaa2a792616aaca365e8a28b294f294484b9890a9eac82b2c5a8a2a215aa295953c514b990ecb8a28294be95a2faa281c55917528aa794d46c975dc244548b5056afa2362e49724c145254bb09e9452ea478932d559047afa11a25ca905f4eb23cb5295570a88234ad514a91452d547344162ab82d55714e498b495751c186a38d1abe1753ac424c331614ea8aaebe8a38458ba9612a24990a049a9e2d2a3ac22ea2cabe947544ad2e41521265c8a52b42f25c829d6924c5e4a49692948505ecbc97114acc8acaa231abeaae1752a26188751c8f51455c29e29e535772ae5283188f564770589491522e87b8cdaae23d5915711e5291611e29c23c5dca75647b05dd9b05c8be19c53b16ab8cb8508a95f414229a528e20a95dc8495a215a553c9346ccd)
(br 117
(k 9 15 0x294af17d0a9294469321475440f22a4996645f4ba8a55e4ad0a50295792c2849690692a4ad0691422a4850b29160f22141e490aa22ee8492e19759425d7b097161425a70a391630d6f1dc9931430c1a41dca92b42b5473341592bc1165293262825ca515e2b229462932688ae28a1092b25d57d52c16a5d54b0a592ea1825c54a96a2b2e5bc2b25f4b515215aa88a88565592f66253d28a24cb514a8491aab8a29430b52f6254cc8ba88b2a4468b0846afa5655155ccd0ac9515bc2a4a8afa1655f4673048f1450bdafa2b25e8b298aa582965a5591a2af81b362d650c51a2aca964bb2e142286284b494a05797557d4b090aeaa1ab2292514092ab25949752d090b50c9925142ac90a5798a17d4842bc54a8a6885257b17b50cb48294af13e3125d49352c13ea58acade17e29a15e62ab2286528763b982bb86885a5092de1bd5a4b79166284a96918a60a8e948af85297517a3354b03045a95ea195f26abb815e2b57d50cb4856a8a0af304568608af5655159c04a982a893524c5448b51ce3)
(br 110
(br 162
(k 9 15 0x16734235611b175a10ad147342ba9b11a5691321322ce53d7d08d94ad0ae20b889922599059cad132be9712c284855d9d2c2265490a51a217617c284af214156214b326461ab20711325585d4ab0cb9568d8ba02e89925cb395652815e4b9320692e23895a1772aea78a746c93059b422945d46951ca95ec524b494d2c20a958468434ad2388a49612b20f627c578a52a4df05492629c5982cd592bc17f2ce254af565c3055857a1aacb2e4283c8424a55c4a483c8b51225dc61ab24c98a1a5594b485689916938d6709917114e265572debe82bd971a230c334254991e4b88d12bc5d8578bb25c61ace1662ec61aaeac82cec197d1524385fcc897d2f65d4ad53c61a8ea8855859cbb8e25d4930548b52642fa4c926044aea26571295990326b290ebba920af156b38284558af10ecb8b9ace08714a6949094d2bcbaaee4281e4b507914a0ab1b44ab2e344af2655950c2e6ac8ba8a52a4244528a92b465c5645a8a92945cc2e6578b51524382f6ac9512bc5a8a969415e2d49f2cc7926535)
(k 9 17 0x2cebd8b3ad25bc5649a8f657813ea7ab22d2a38a926a294b514d2cc28e8493217b564b0849aae34218aac84194ab48594c29a52eaab821c529520a1334c55a54716119b565430af17b2eaac9a114aa690a2921862d4628a91595dd470a7aee16a2c45295f1fc174524a528e0ce27ab3947214a918ab4812ebab2e0a9132a79ee18b332428cd122ac8306e185657d5ed4f51c65c5ed472be9aaa22860d11d45aab216753ca494d2941eea69432a25682daa7967684534a494a54415e3dcbab1a14ab78baaa2ac90a909561215dc5ecb48ba8992ca625510a932629abd80d2d596518ad99a15a57717b1692bea8b2ea78534b2aee2a27b8624baaa2cba960856a4ba8314cd1762a442b42ab85c4a91a55a4b295f2da0a94c54b0314b6ad290a9a0c4952aba7a14e55c4c969524a5054ad2424ab97732eb48991654254b1693129e9490c52ca265510a793d2a42a468899545750628a925c4a88709964452d7712c0fe29e18c4c952ba84cb5216552ca78a7aee1a22ed571c49305a4a953cb295f2ae1522653d157524a55f41090a13122c4cbad25aada3122c42f455cb7a928498a2ea14a30643ad22da085675692dea4870cbe8d15b45a589584a91952da29abd95708718624417a54b12b4aa2a3a360852ea5781752b4932b257a862ce2ce5f4594b3ab24d4af28ea881591e4a750c0ee5289a91226a0772949962429ca3ab2ba859d5f28eb496a2ce2965a487056ace5f4ac848a8ea88a88baab252543334e3))
(br 111
(k 9 16 0x16a0b521d671430b12d4a892e55c2da5154f16529e57c2e6116a5aca109514b6a9e4bb2e14d4842a484a8ab3845aae52852ca295114b28a5449765c6945a8bd92e5148495159c2cc594ba9452a22d4b955d59046a125445d44a84a446afa585452a45aa8e15615729c5f1692f612aa48ba9575454f04192e24450c4c96a258a188b14309711a12ea782e24ba42a19165c8e31431692a431a9e534a192e29e7b8a72aca5008d53c6325cb92361292ce38c55a8604bb1a5c8e3234a517b2ce55caf9432d5590b397316a5397b18129614e50d6f2ea32eab8428ad12ab4b3e0a95a54f51cc105c94e0b30ca54854972458a19452a24885c90929246895053cab2541564a85991b14d29e5591abd838d672aeaf857c8714559d4329429cb3855cb39662bd9b0af29e254ab0af16659c55abe1452bc59cab16f0b955c2356729c53c955442e64384697d16a2acb9acea1ab229e0b911643822d4553c29e558a75eca917b18315a438ab1832f6a7aa250d473349a8434045972c1a9632eab92e28a55cf71572de157694668b56044a54503b2b2b4a8e08485c90d3042947925c1712e54b3dc830b913e2c43dc4b8f229612952cb79672ae515a515709759c7bad25281eecba96182ab9675f48b62c4b05456f28a7b825c45a8ab3829a9094522c1e47b906528bd8971450b0a8a544b9145435670cb8e589666d6f3dd590b9a8a544afa6a578b389f17d21a1522bd451691452125457d2e49709913e2bcb481e4b48c125c1e45656714a57a1a1692fa5444a86ad6714a3192e04a8c64b93e5c9061595a454465d6946c12e55d4b0ab982424a8afa31a36664d592c2b49722c26942f2d8afa31664d695148b53cc5)
(k 7 10 0xbba424c8909510711224995a2942eea396a1264d466c50c469269084d4a194e51cb496a5e852d7728e14d292bbabe0932b257aee59d750af0af29d4b50c1265785a4af09553cacace05689553d6951d5130417567c2154b56452ca48c690aa59750695a4875dc29567057969172be8afab243b2e021c63214ad59c306438bf98353d4754431a52c57c8765c3043729c438a597d19c071514a592657aee0bea8a544ad2deb394750ccd)))))
(br 110
(br 113
(k 8 12 0xbaa2a514624b09568a94550c594b79a2488cd8f20d145589544991210345632ad432ea16f1a2d1828c48b8631d4f5455902ad4329ea2853c688992945faa2a48538df22a29418ea793f2925a8a396f2c60a314a18959caf18e4196d53c51c18920d4f294df545690579474d415e31d5116a14e5dc63a86688a8935031b163061625658b21d970d3ac660cc719f34633ec1a8e6f81e5350ad2eaa18a195e3340794d4a184895e3357721c2da4d4338631bed38a886fa6a1755654365ca705444b09924c7f0b54d4c753d4b0ca831a5a53f2ea579be544a7ace1150aca2a5454f2bc2a2578b11692a2b39be438ac893056a9e1be2645244c9692d47905d5a32d42654f294564a89153447f04caea5453531d5f)
(br 122
(k 8 13 0x4ba86534d917b28651d15021438aa22d4a515128d151b22145aab24d551146214ba8b51492a216aac94a15e1592bda351c365355bc0715445a844ae2264a504494a6c8991a2468b52861123455156418629cd94d59952c6643649086caa2528ba86c897544132428b50a792e5dcd9665590b19513653557c11a9882a2a79461326fab22442eaa1890ab2524b55f417d37c564a897d53c790b3146688ac85a8a794a3456d0ad0df29e52841ca515e2ccd15440b51e450ab20ad545495f42142ea58ca79b2484a894a5f416a6f85290aacabe3f86f8568568a552cd94d4c7)
(br 111
(br 190
(k 9 15 0x7b9222bd4b1972ae50c5d59736e75d1f18a50d4f25c67423e2cd972a42f665d090a53dcc51574d4a1b3e2120cbb36b89b355c314ce9432eaacae60971461ec6881ed752c63495208f9672b4baaf61a2a88c54242454902122a5976e5710488a96e5510a5524991941e42a40f23e932a88a795f424152cc9096a42beb489083f8a926a3c8996642a4628628a953d0970c0b512e254791090792d4991fc9a81f42cc5d14726250c691e45c4d12a5750970a58ee1fc2d96604c8ee2cc7f30ca531c2a4af95135e5a412e29ca92a298814a4c8529524b84c89129cc50cb87752c2c657da717b1a74c4c5a9e14f2be528b16bc242588b50cb0a65b41d94acb92e618544a285ecb695129ccba8e5259d029d4b29e549514c416a2a49715e0b4b52a389929cc51ec3125b54b2d257c5d55129218e29ca502fb36a39668d860c1612d25490925c32e54abe3d8c304c98a2bc5a8cd20d4f04855902bcc5565692c24d4791325d42d24857b2e6157584b4b3654a8e0529755652150d0d056ada50c5496121a0a92bca88688a9424710a95d41525d486b2e03ea8a548a18a92444d0588489755645929242453cb18950be548c616a24254491175424d117420c488a79672c612e2455f13254459ca3a863f850c910488b51512654351c7102d5471c450c2eacb8ba9a2328b51f4a912c5142a2619631222bd1516a07d5d45c5452a4a4a6a2122d41c40ce38b12312348ce859589544afa1248819c4b8e24c819617c991f414529e62490ace338971c4a9294ab)
(br 154
(k 7 10 0x5aaaeba851cc315e58cab1470d9152b29590a95d4099092acb2e57864da758d450ba8f7364548bab5214a2de488a95442a4186bd8f2cc852aea6ca9eceaf658cb7975322a898e0cbaca5c4ac8be14a2a5a95154b055d754341af5ecd90d9152295750ad14a6455131d5f)
(k 9 14 0x65cceade32e1972bcc552ca185991f0cb95e15e8498a50d7314f15114f0be58c8d29c1863394f59c53cf715f16725c52cb19ee2595614318aa28534c516ab4850c2ad3f65c6685d4b555c4fcb4aceafa1a0b357c2cc4a86884c8f25a8fe212169424b192244c34ac59851512f6a58c2abe3c98a638644b8af6314a1959212598a918a50c570b18a897b234a71510a791a53b2e1061512cd8b2c653cf72ac1dc2aca71661962ccf70a49515b43e8c33162cd4918d5456565d1b07703b9a70feb1966638a48cd8c35c42a4524c52862b817cb194e2a42a4f7015eac8a95146759cab145054a8a84a1a2ca58c438b305f2ad1b5cc2cca88a8b3258cb312e548c5054b1616d2a22a58b1942a4525a115162423459551565992ac3142cc4b8ab0cb53cf714b2920a712eb8aa2cba3609732c5983389759c8db8a15259c3dcb39662c68f91abd822454ae2a88ac859ca9106a698aa2834aa68f2514156a682ad4d6242e662cb3a9a53da12a50d5a42a2186a78314cb65c9708329e25cab06152119aac82f690ace55d4d43421a2583f96704b1863b96663abe5283150d07931c60c654c1ace3148d859d97057952c98a932a59caf08353c61af6868b385295229e6298e4b82ccad14a1892bcc50c29bb3225b59f0970f65bc5bc83162578588434a72a4876559b08d9095ec27e2958346c848af2ce28a694caa9e33acb8a7822a1252af64685ed591090c194ad2b12a888d97516f71cb38c64fccb85f14a57814ad2af6a79525582bc8f952314175664b7ada2ce2ce17ca92bca19560549432d487010eca9522d5691691695850905648d5ec62a8a578b484ca125d4c34357302a4c2b526299118315116a515972de1095b4a89860bda8a84b3e558c898919f29c65c584b498ac1a3615229cc752d47)))
(k 9 11 0x435892e251421ca2a8e18aac84854728a5257d0ab0ac8e25781ecaf1262b24d452956b1824ca926a43a9627e5145d50d5b4a48a9585612a46283193f62458ad2a38628a9292be8ab9494d5950930a5126a88a30ad16a49a3628a584cb25c05194a5657b32cab1612f686b26a38a528c4c4ad0b514ac49061324d4c48a51425d84c95aa887b1768d8988a132cc492e2a4489420da549691147d0a558c0a92658d2b23b9561632ac3263d8ab28c5682ad1528a4c906be854454926126a2825cad18e44ab25a87d0a5264ab09a8c56b426a5591b65c7b1dc4d416a2957d0a946d310529566299618a0992446685296a5582b47931c8352d4f10d19b31658cab05295633aa291a29e5bca28584a7946a385194a628295710c515a294c717114f51c62cb194f564ab54410e2ccba84c8a95854709eab20e25dd472ac5645c4a510d2e22d2565a52c62ccc5515730b31713145b4549511511525281c4af51c1664685098a17162d51564ab52c2b42942b4911325590d0a115a2356d05d591284568990624a11325591aa88584868a511428c29252ca2aee4c96605593252ac6628242544a7963174294992aca95f509))))
(br 165
(br 117
(k 9 15 0xa917d23c12621c9531c4a4a285d52928aab812a4998263b460a4aee564c5043b2e2b25155723c169304a515234a62cc2823d8b1850b2428c5b4aac82deceab25f454969514c54a509018243b2e17d304baaae47860865c932a451462d693152907f0932a41ac4998a63a4a0b198a618548d92a29280a8afa529a211a6291e1591895f4c54a5090c518918a5b5250be9653140a157ca509910628c28c62c8525cc54a5095dc3346c57504aafa3145d4a534419b3046cada92812e388a33143145eab20be96f23ca296531414247abe5284948f4d50955cbf018abea124957732215965c4957750c3641095f497314570be9352b292858d654245a4b697521213514a60a4a624988d1ab2ba9095bc68d3f17d0318c35f50925d9703d5592fa468a926a26a7147aaea24a16c2345f53521cc10be9892c23898ae28c11610b62da2b2b08e24682349a98243a12ab91e24a5f4498be8c48c3594b49315f450c98ab2cb90e0d8ac6d39970b197732e62a12284286be858cc556462462d435dc15e2125a4c098aacb2e9292e34a5d462d7d05fb165848d0a518b5f4a908f1262c28498aab85a4a92c21695fcb098aa3a5206fadaa39c62522641ac3dab22945f45281315f449b46ba8aa1a23c9520473053504783a8b1132418b492624a3598208317f1ed591693124a49358cc531cb5)
(br 111
(k 9 16 0xa78988ba18b53c62d590b194f2b44aa6a358a5058cc58c6528be9512f631653c31ab194f544bd94a4684c5634d4a7047ca1a9e52850d4f17405d22c8d1094d419a2f8608a886ebe82446c82e99a2b2544cd1643e86e468244cd1823894ac5869543316a794ecb86c8c10529352cca904c4c595aa78fe63820d9703f8a912c2cca562c6bd6305c4beaf665d3131660d4f3dc212b69610b693511d6f0b6a12bd8344304668a94c5970cd0cd2a4a8a3e5787a89519a33e60cb98be16634a98b2e0b6952c1a3e61a8e2ca494b081ee5487906059762d29594b0b862f6624ab84a425acacb8e20d12a57519717530455c668b918612a20d970a79ee55ccb89662ad22da58cba8b697565c31462c439525d4f716f34e53cb68bab2e25a621562d25c8b49315b42923e8ab966af80c594e559b35959750c28a658c49712e421cd12a46246086895216565d432d215298afa5281822bd1f6f42d246ada12e32eb4abe0d60a7906be8ab19f2625cc4fd8b29c1725148321d9750c2fa2c6538b49812facb9574a4316538f746c37abd94327e5b58d28ab884b92a2e2909720ee2ccc594f18158cc7315590b897d2b26054505bccba62be8538c531c2ca5b597131294495752e4262539c660829ca50972e4a29b29a8564a2ae65849f96d0ba96d18eaba620ab1725b48d11f2c25b4a91a53156951cb5)
(k 9 14 0x58c5c945054aea4d4a2a9e14a2b2a88b695218e9aa4a0a92949a85293222c29462ca7aa25b462418c4694a9aa121692945655115214a9aa4a5582e4a2a9e17746c51cac9712e40be5694f17258c8d5b43125c4b923602cd895b525294a39520ab11e52a6a5a83f88d1a324aac9470c48c12ea22c92ab25c85a8b197530cb68b88a78c31754955918d4d4b90931511592a29aa4a1811463a85d30cc7284594a48618a7544a68c592505446d3329294ae28538234a71eed1834a36aee9287b8459511ee3f88d53d590c31515bd4714718e2ca14222d8d046baacc9512daa78af9651a55dd254d4ab3d45dcdb9250ad19733ea78a7815a92b162d2a7b2e6080ce29ca1982515250e5a8618d3053514ea7aee51cab0609454d433416916c48abe60cb698219a30428ca28fa182484a2932bb90e2c6356bb8668c167c578ac96d33e0c13063195ecb94e1261321f47f1510ba2e258daf4d4c72844d45f49a8da0d15dc674c593165c594b6a4a53ca494a16329ed38304a52eabbafa0bbb3e2bd2519733ea7ab2a181315647d038b2e58caf3045ca6a5383589306b53c4c8ac8cd84b07924c8f15a2647f05647d14a608b94d4c702bda35b5472d4e3)))
(br 175
(br 95
(k 8 11 0x2c61824c9422d44b96a42468ab2334beaee0b5304668c50bd0c596a4685a98aac8be8a916a4c8c11ac61897295570b19a25342c6beaa22fab385aa12cd96a6191a315a331618233466c6198b5bca516f4d4186c5afaab91e19a4fc1829289f94f2d57738c14a6883588b2e43ad29090a12664baa9e535b72c617221c4a4558b92942d46885a9092ea364995653f5dc2f25ca0e2e662cb18bc8428b51352a2c58d6132509720854245f4a90c33352955cef)
(k 9 16 0x30ca50a529216f5dd592ac50cab93f27a1435dc9fab25c82e4b1a7a53c2c6a19612ae0c1161312baaae0d11a34a57558d3d292d78434c58b918e6096d29e18ea4ad207716327e3192e5a4832e45582e4be91b21c2fa2a42a52563459c3890a4b9962ce50c5245707f28663966528c58c72ce50c356b3a9e182664b183125c8ab59c6396d53d6910d19a2e431621d0d16d31a5d4b955c2ac970cd9726cc8698b156b3a7eac8664a48b955c31c0c6ae25c9493055720c2ae5c86298e8aa6a6f89f835660d3f2bc58ca481b85a4c4971494525a329469434641af2aca7ebb8ee17724c3455914a2c62d258d4f1594f45a5491fc2b2b1a6a639c610a27e236a49b22c2ba88d8e309718e4288f14927a83820d4f2ae4fc9e87aa924cb66047a7ec585a54f27eb28848ab27e38c18e6896d2d28da921432e4718c74f4a511b33258cba8c08d5ac2a19571992d22ae458c09570c52c22b5694241a25296946d490312ba9096bd570c70a9172b8ac65a53d5f44fca784b9a22d25eca194905caf22c6ab8874fc8f0a7b2e14967c58c972aebb825d630e35dc43a7e658bd94329e55c0c758cba8f2106a7957292bb8629a31069f932ac82e25c8c72b218e2e4be9995dd630b19725dc5dcc755d353bc5a4194ac8934fc286acaee2865249708fab229462d7d1971425249718a0c5196cb85f23e2baae0458baa7abe93558c1754fcb7ab22de50d7d26a25d9709727eb3894852868a523d460afa24c316624bdb46345590cd98b34645818aac8a52fae2a123054904698a3053509118a5d4528934fd5723c4fce31773165843461a7316c0a6a2b24d57514ab1a8610a3042c6548346ba952949092d23057d0ef182ac860a6a9e8b48b494a3054931ceb))
(k 7 11 0x1594fc2b44ba8a15914a62831492ab224a18a8494a47ace0a88c32956f04696531460afa0ac97ab68b29791862d4c54a557053d672d460829e53acea89c60ac8a75e4d08a758d4529212e21c53a8a53484a8a38ccca4a529594fc1724ba9ebb854424c458b514e30d4558d0704988b6ccb9853b36093214618ad2e41252e65e453aeed98ca861a9ac589290966d2955cef))))))
(br 97
(br 110
(br 168
(br 120
(k 9 14 0x14253c15f2d6ba94524c3443acf528aac85bceb4d48719729e3d43ad350a50eb1469a8ee2d22949761c2e21c4a68a31dc16963dab16931e535b318d2f6b5aea312564f50990995c54559c15617ab4ace16f2d65d4992b25a53151c52c2bc608970f2a382ae4c4452646ca6a09915aa28a50970975145291a1b255d356ec1d44d49914a14a0ea4cb2a2949770c811322949a97d0a55a4ab03aae215aa2855c994d4fb1750d91467a86084c9b228d3552c4f05d45962c2b26549715653452ace688b485e8c79b231e5346328cab86758f29ab48ea14d264a55d46246c9ea036af65d4519323642eaab85acb79325d4d972d3561ca70810f222429a528534ab514991630ab69421c2f4689595357528a2b2112608ad3d49b0508a561c16f14e5ac47694439632641e4312c3ad660a6a638578ab94607929c29ca30a687128c13e4b9322cb160992f42645e96b1d41464c94a029cd9146c3957265354c4146c384c8a329ac88264a68fe1c5a50c886c8a52d2d5b1e0d9265b32d6ba8264d102058f2b4529955a54559cbf)
(br 125
(k 7 9 0x8761c6082d6559463054716714d2cec58990c118959cab25c424c789a89a9025354716b5b51b15728e47d4528c145284449460872d2ba95a668694a698f0448992ad751d42d253463254c129c5d46293516b2ce1bc2ca5bd675649a9560b6ad610e1822649724d970498c490e2658f59d1b0b59592de5a5971592d25ad67514af)
(k 9 16 0x1871b25389f28c14736451a960c1524af46c5640921c4af1b40a321c4b89252411f6247118951c5ed350d109752c51ab244982038912608528891421126098729cd92ac17161c61d6b1652fa644790a1364c10970c14d4be9752b22b4528f23455f0b68ad14a5d4790a30f2304d152c33a624890ad52428c609b2c39361b2224568fe6380f255d7d2fc132c385190e14621c6544cace55cbf06313215a2845190e838b38bb18a07f59c19455ca31ac6297eb090215e09931e5fcd3ac655c970972de55cbf0a393e2bc28418f204b89d765452ace17b654c1a8e4b8c785d57132ab397eb4a8a043b0e5683c98226458c3b82fa294baa3e14ab3abe568fe639d63061af69ccb8ab8c1a9e65c8fb1e0791824caea132212b8983294971970990994257509911f424a52ac58cc183c96b2deab97e2ce0c73045c45348131462431c8fae2534a525c294b58ac94f26c5acbd96f65c28aac995306b38c197b51cab08d95915629a60cca8ab20446c5c4c1a8a2aca559cbf5a425c6399705998e65d350ac98359cab8be8be8c1a6a3583c967048966264a51fcc713c0abb66409355846bc3f98e65ceb57c1835b462cbd969306558408ab21d9718f1a75bc2cd1b1832f655a8e15928e4d8a30a34d41b2305751754d5ad0b78b197b2de47c77191316598fe2da51c9b294c752c1329a8d798b18a59d6b0a316760ca38c504f84d4eb396518ee19c28c28c3c8912b4875bc8116b18b30617d6244a86347c971310a32d28fa8e09a0c1234224848e2b590e5581463b9323645289a96f17d1aca384096f14a51d3126cc761cdf)))
(br 154
(k 8 12 0x2ae2aeeaac2b98c711214229655c99624285590ab932157265892b26083125c4b6b0ea795902e259587694ba98eab831cc3ae221a31c3caca0a75bc63ab20ab171434df14e31d750df13e29c61ca39a92ac65ca3a1a14a5d43044c8ea63b32a59b22b4518992fc4f97d14737c29ec395717d205610284baab23655f0d961ca598e0972d44888d0b0a8e4c8cbab255a2a0c730ea79591890991820ba93252b0eb885bc5d4a765c63ab2a5858c9907930419761d712fa099754beb32099182b88264fb565a50c12c6ba94e07928c5bc992fd573c40f22d4be8af2ae41c638f20af65cab9e2d49322ae2aeb99b2021cc79e220eb9b524cac20b5b3a584910fb2fa5cc790a589228413260d652d6be95ea485aca59733724c8ab9075c41972acb8a965acb9b5215e5d4d082d5973eca156545)
(br 98
(k 8 15 0x990d95942d257ab21691e44c8a75841091e5612ca07961c61d591b226484b2e868b0a362ac9711b55c2c22c290946264a752c264b282d284a1a2ad591210755a42444c8ab4256151c5a41a546c694792c2b48578795652116730e5a42ced2a1a2acd953407761cdf0668951243c8990b492e55c5197e026ccd16a6f8a761c8158455834a2d690946264a7040884afa4b96b09751cdf46d491571612fea38a7033a615092655965c2124c858c849712655904c8cbaae6fa92be81e44c92e146564a689929c59ccb95e7d8564af15958c6944c8564632c25c41dc4b947264df425730162204df0d5ace14ebd9971976c45d173585952e23185fd470ca97e2bca38a71ac4f907534204ab5a545)
(br 175
(k 8 13 0x5ac499121151fc4993230e126625ab5a56104347daea908608869be3326ad6718eb4ab218307658760d7d0c724cb7ac21853c45595e316434df0ab25d9705d4df182b78f155c1ac4996d1a21753566f8fe63ab2a58ab84b98e0ab65c5bd570972de63b322de17d6bcb498ed5837c970b331cb795746c55c2123349507d166529be08da4261cdf15e7a91a1870fa294599be41c0ad3d45a8d62d22947d14263936a4862d0716627c5d459855cb31f61ab5d5671cd611970b590e25d8720e59c2ce6f9075a4ab0ab96912e5a9670565675a4b195e788b3858cba96659cdf1320c114a264b30bb14a5093663a7a0f15a446d491912ea6ac24261d1b162b4831c90a36a494a0c7322529950b120e31c59c638ba8d919a6f9072056913218e46d496cc3c4669850c11a358d8d18d484b48d18fb23e435755654d)
(br 182
(k 8 16 0xca9152c642432e8d94729eca8bd2ce14aa68a70bd29a4bb8611b2deb39572fc2ce53c2259714abd9632ad6915705bc55a425a599212a494d08696b5d42d2c8b32425475cc2c4568a50a395a848b497515e5a9f60bd51c2f428e6f8af2ac2950d18edf80d9624a569ca6853853b7ed0886862599212dfab217a3d453a8e3a8534a51ea18929a529b245484b521a516a1975251b22a58c2d50969d7d52c53441c3a97d62c1d4b31592842ac5890d1021122042cc8694a2f848484a9621ab486387e3d475060d21182a4860d6922a3c9095f4df121122304fb26c1565647503ab4a6342ac8d94a15614259d1b3d4d90a495a18346c86a9a197754ac9a514d29585059a927aa423aa51ca48564c1694c6a1218b58450840850912424ad1472ae53cc14548d)
(k 9 15 0x63ac6a69492aeb99652c65bd4b2e62d5592d29890d1732d255c305653ec3ec28eb79091595d5730c71820c122a4ca623ed4b6a4564a7898a961a15bc584b7a962e65bcc1ad2a395705a96f3c4bf13104ca627890d0c1132294fb29c838be18e63ca482646c9092ac86a8e18e688484b49122ea5a4d91612964f509684750b78529712dea5852ad2639421572c63c4ba9321574f5090c114b1af5d4564b09e229658d152645849ea12525a75f42425a54d2920ba9692c651d4d2926394206118224458d1514d3c4992d29883c4a312e304489f612158cb48d92ea0c71b2c18bb14e5f54f1210d95a547435871451692b2a5949159292514b4a9e0953044c85296b32e2ec7761c2ac5a54f0529593c42952153460cac8ab1325354559c29a2b2534f514d2b2529e23062acac89929aa2a8e0f228a2cd090534ac92a3425354528d2111b33465c4c96b0f20b495aa6959294564564b4ac6171564b495e425453c45642c65591b36446d2113d29a789ea53853561097132a28369568381562f8558d614529a2957330e3bace0b8902a58b794514ab998755c65c898a50b3a363f92e1562fa2ac6b159312424b985594d32a19d2aca6a8ab4ace16b2ac4b9660ab294608991a52b22954d4354737c28a25d632961261321e4a52b2a68a48a495761c2b41e4ac8d13054b3d44343c828c638970f23aaea1321b2564b4a9a5282946b0a54354505594b12ec583c9970d925c534a49592ac5654b4c4f502dea3ad2146a595763c5242b5454844c828c4c9e2514608c395929266a9a7d94e14a53c2ea3c8a552c15665c7f25c097205731bf2de5c4a6a96ab821a528be2d2a784c45995621aa58d092ecba8e29e52414b29a638ab6bc2f8d609765ca7a8ec39be15661d0726d7b))))))
(br 120
(br 108
(k 9 14 0x53c5355f2c61261266693514f2be5a8a696914d24c9761c1595a4a6abe5142845c4a68a6a4a4e8408932d65eaa21524c463c1d545534fd59c2e6a696909d17a16a3b87f6fc24a3f54d1354c49309a9514c4624a895f3ad6f55c17a0c394b63cbcaa252aea654234528529faa2852c17ea8acec18544a589b294ab49417329625c7d3f4668c3969296478995ec59cbcb120c2b886a0bc94259d711f4fd19d04cb0e3eaa2528234ab2c62c6b985097911a295711575e4fd0bf8da2ce644b191ac4b0e316a58ce824c8d312688a92045294761c1022ce4491ac8aa27a8bc96902049d14ab1b120529a25a5672ae52d514954d09d1325640a59264cb0e274a39592f40bd5d4b49fa14d055932d28da2f551294132469212a22b21633f54d2a236861c49932549ea032adfae6ab932099156528d497aba82ea5bc9917acb865c9917ab9ab209e2741c47e97507108a2945d4b78ca4cb0ea8a6a9894e0baaf25489b0a54942a252cafa4a1522962aca515125d453f414e13268aa21ea294a90812e20ea2e2368b49791795c4a52846882845e9022645a43e8b4af22d2b394a539fa08f61cb49a107a8ea11e2645eabe0f6a592633a146c58478a125c5594a2a25ecc58528f557d5926d4d0a58a514b5649b0342c39422c652a9a29a51ca5aea7e8c38992d6564644265a52ea2a45347e8a961ca50a93d551175058cfd2eac3aa2565354c4c7)
(br 104
(k 9 17 0x15707a8d6af9612b20ea0a91463588f3d452852936a898e0ea584ac8a529c2b435651c7d0e093d1d4ad5d42c65eca8ae21632bec5947604ba9ea0ea2a2a28f515f2ae15731e31ca38a55d55128a4c82aebab0e14aaf952bc82969293a0c714ede85f8a7544a395711a478a369431c53a4a0a323c7daea528638538da14631d753d454460ca3ace1791d49283f4468de51cba9ea0bf19c52caf98e528d60c714e3a9470c729492a1a548544b3aea3d40c76ad632ce2fea894a15159cab92607daea295510a730ed5b1e0c759cb0a8e4cb12049b16625752f211e18b624c8b42b186f4a2b226540bab42c3b1254ace3225e42f2644b3aead9834a90b225e4a557d29063b46316a7855d5f18ebc8c88c89672f2bd8d58bdaa229e5e5750c729ed2932528538af0a53bca8a8a1916fcbc8a59915445ccaf8ce9a3312a8baa5d4f55654d0acabe061dd311c5292630e5daae2b258455cb0af2a383223d452aa2af94b043aa2534a58a5aea295870a695f28a56447056a8a294fb12eb385ecc396f5e5472bc15f296bab0e17514aa694504e8a91022f58f2b2294b7aa2b384e8a51462a22a44395f14ab7aae5f8568a50c10933f4244ad1ac1fa57826575102568544a68de2be25c7f2948f31ceb)
(k 8 16 0x1f62e6ac95f15f2a253c20450aea51ca28c389e94f2d4c28ab94f2a2928a88c72c6a29120a1544514a89122f451d2929569061d8555c5d4176ab8bc8a151d7309357d591120ba97961d570baaaeafa5228a2a2928c394ab4a9a2ae2eab485ad572fc2f22ea94aae2a25e56302f5752d4529295a5874c41fc24c43852d2923ca104496924c58456a8e0a30ee23c224b492924d5716930a224b084495aa3b0e14a18317624c5891e9e82948f15aa6abe778b195f052aa257d6f15f2b216916921d8f2b22955159cab97e0a894b61c2bec394b21c4bb0610e0669022b454899544ac9456acbf59ca58fe55c13e08b10e5aad25858705a96161cb395e25d4732ceb)))
(br 125
(k 8 13 0x988a4a9a0565514c41ec52ad247afa03c8a26842d48f0b524a40ad2b08ba9830792eab88cb8408a551c302cb8ca98351c515a403caf2baae617b2e660d475a54d5141269082754551c2e6605a12a25e45cd4555cd115105f58b28c2ec670ba93a15aa28a509d13a468995ec48afa47aae0be9912755117f14d322bd9835154704eac21326445297d51461cbe94b07e9835156721caf02055109908128d450a293243ace52cb78a284e86289d28c2748747c13ad198b2fab7aae5f82ca0c56256147d870c8aca5b59715109d1790c547cb09092054559c59416570d7f306a2a8e04e88904094623c7eaca8fb165ed5725c346b097d2b20a894d13ac5a3e09368c770be95f5eccb98b17633aae0c7aa260c102b495ab08bf97b10e2d2c1a8aa385448f04eabe438a68409592dea887e89d2a2a2ace04e91e2a23b8be95921d1f55cbf334eb)
(br 165
(br 117
(k 8 13 0x424b198713a6284e9b216f1752faab85d52961ccd03bade6c93e0973144395e0b197547c21c58ade51c1cc5d52924cfd31c26a03446c8c61963991a2fa62ca347c9716f1612ca9482056f2c218a28d293344d44c9b23bb0e0274d119a5a4870cd1dd6f05b5a32be624beade2525342b24e98a13a5f42fa4e8be92e8491a3624256962c11ab08a516168462cddafac3a3eab97e1521974244e98731451caf17e2925f54908d564b693a2b251d2904e9fa638639592522757504693a1dc6398201dd2928d87030e2757d62d1f25c5a547314df05092525c30e23c7728eb78cb8b8aae51d4536437c524b084a5652c23bb0e292584b88b4aea17e2fa56421cbaabe8f8931e5571871be5854707b1691692e2949493f4c7334b5)
(k 9 15 0x65cab2e298b1653406d13ab78b8a369885198b1716454d0c48d1aea3055908d15962d4d09a8b8ade368284a784db0e528ee26a51c8d4c4ab29c14a3d89d08913a608a30b8852b1a5d55122a0b89fa288b89591d5310478a30812c67eb5a2a4b8a9a5098e2620ea494d917317324aa686244ea12c298a0408d95345144eb0a628b960c25258497094a3e12125cc510d12e6ca9a17d1dc4a44385c8ee8f85c85ccb698a5f4b88eeb7a62c383145c89d1ac29a408a52fa2b228a694812fa2fa2e5a714ab98409592fa2946ccd798725d8b47c0ee598a50668fd26ade9754c56f55c262be93513107530413660ab20b94c48126acb82943645c8fd685a70b6951294bea3e16547ca889a8fe0be9627e9513d4342295692626c8ac9352d213652982cb92e15a0c11b23086845291f33460ad24d83591f0be99a4d4608c203f94a6c8cd5a4b331c2b45c8cb9830608cd43498b4619a608d919a468b92d232e4bae64d83f86f0329310dc238f613a11a5a4379822e49732c65c152bda1a4c45ec9085289b5a4c113117b26cd90b4a3e1876ecbd9734c4b917c1312d2515975ccdd83d56d26a2d2d29cd16d2a24d50960c34a4258125233467c8486d17cdf82f88495111c33b2ebd966a3956063aca528cb9494d44942956311f33447cb68a53041d446c6094f2eabe82eac58862bd2511b2ea2043055921d97037eaf96d664790c7305571bf2f632e32e5596d2c2dc983252a3ad20b6b2e4b8c716d51c2524e8c39972ac5c82745c8b22d218eb8b564a47575417c26a5b46109aae2136ac9725a4870ac93521c3787f31c5a42de9aae232e31d591ddbf065c8763cac8438ab16965d4733431ca3826cc10fd26a3c90e2b24c868d6f11f2de6ad875c4312b1949060a92624ccada0318a5304ba9363155969c5ecb4863ac661d295f5312d4df))
(br 175
(k 9 16 0x55c4389098e29415ab08c7454584b48cb8bb4f50705a4b3b069e841d7d2aea4825247a0e21c63830ebea0e31c5284f8c709f18ec3aaea499a75812eab9d65a42de9ea0e6c8b89592c226a0acaced59871252fa5acacb2eb48438c71593344b8bc9692b2bea2aa781295d46b31c624b0aae12e32e5bd572ce7582952515710e31cb399a2c20b325cab035afa868b913631cc15a43324c989172136608664cb9662e4c48ea335154f43021ad7d1d633430eb581624b9570c161c7118e2957d5a54937c3224e88a83585448b2924ea0ec3957041c7361c0e655cad24ccd18323e838ad544a49571870cd2ae9e866a9a948a889d17a31446aa255cd10c395747cb48670fe66ac214d27a3389719a55c48425caba7a1a25a466a9a9494a5bc2ae25d1f35617555d292c211e27a5a5075bd5905bc430fe3328f8b09526688f9a7025dab2de4ea0e11e196644b093a469a204ea12478b79610fe66a7a062d1f55c47c5bc9d41ccd083aca55cd15257d16f4d4eb17d18b0c55345cb5608da2a5344305ad6f3348712ec382b2585ab5a4c18ac8a51613ad5127a0a504eb16a89872ea17530e40a42d98d58c5aa2aca9ab38669852d23165c8a893d1724e8628b30d6df8b48a8a2a34621ceb5bd5737cbf)
(k 8 12 0x9b41c5f4b589318a684126c3957205611872b25ac126a6aae9485448125255c4a40c6a8ade23e28a2c2c78c6a8ade5650703396f174b88a53f5452b211e294306b086558f47c812b2a8ace0a688762d1f55ccd07f02e88159cc5018d512925650715104098aa2ace55d6f364eb0b0897314c58315610d9435730cd0813142e4b0ad62e219a43adea88b58b6adea48408868b917d14a3b88747d4f0c19022deac8b78ab29453c8fafa294a2852aa25c94d3f4156a885c9fa6c85bc8119546c694b88a553c948c59732de5c462d2905992222c5f4205b314a3b8928812c24bb06a28a28b314a15243583514d59872525848d8ee19530ec58408a569497534c559c0de6285bd9529a4085bca88fe052aa27ea3e5c82c661cc55352955cdf))))))
(br 110
(br 172
(k 9 18 0x14eb19510e34842642a2b397e16a3225eda529cf117707894e65857ca895e718488af8abaa27897e17e28e50c9f84fca752ca305d53f66c1fce32c626c5794e1367b8bf18ea595f5fc1c6284a1b4a2bec6a7a5ab460a8a2a364608e30c58419c6a88fa2d5690264cdb6a5d4b48c59910ba8fab4b4aa8831da517507d1325c55166cb9a6a1632accd8cf93f2ea658a89632ea63a86788578a889f97eb385faae41c2c6a89690994f4c757d6b0b5b4a34a9a886814a2d42ed7b6accb9362eaa89e22ca5d44356d38d690baa42063b52614cb8869c6ba8c15a43c459ce318ea8abe06894e3dcf117f1463044c85fcf72a2d684c94a6389a9512fc27c57cb68428c165c2144894a34462c609ab0c16d57724c1ab182bb95e3dc2d26094e3181a24395e169304a718b3dcab38d4b53c28c624ba8cb4343144dade3045b4a3ae615114a5596106296d434cb52c2da57c4c9512ce5f8ba93d0c15a4c72c275859cbf1a50bf196b493d21c31ac5834adf99321450831d8b305691461a530ac5a7a4d852cba95e1a52ea634a732c57cc750c4685fd8f2d22144381465fd9b5d5b508518b2d2bab4aa89e284852ca896f08765caf09714e15125c5eca897529cb0a121560b494e84902428c12ec2425a4a890a2965bcb4aee2a25bd67060a965a42ca5d56f15ea894e718558c12c21022aca510d2c2b58a8831569122248535212ea544851825d852d6d0b694648448aa25a4e33dcfb)
(br 132
(k 9 16 0x7d9670cb17e2058f0fb2be314b39262d2b585d4c7b5209b2da3445f0ea49a960f1126ea829c57b1e2f6b5acea18758a1883062ad2d68b4ad663a8eb08ce856863b3ad28638638f71662fc9b152ba826cd4aea316a598a5d44d9636d42fc4f8a716913e638b489b3dda562412e13263b4a5d55f0930f62ac42aca15f3125a4c7059d7f694b49753c436a584af98e46c654d297510a789260b397e32ab19e20b49762ccf717eb08242ba8a532c568930b3ad23d98e40b661ee06b1665f861cbb1667bac20a32e20852d25fb4a5285a4810b498715ece961215950a30a32ae5a44384d8a710e4099616725c21caf3ac2bc5484c8fe2ae4287598d2ae5a4ca893204bf5d4f1021c7f1365fa36c7865832ac6ace5a428d572fc099694a503868f96f1fc5490eba98e17f31cb796d0518d62cc584789963987891a0cb1664c818c3f8d92ac638ba8853c589644f75ac21c5ac5a5a553c2ac11514ac3936639ee0ca85490eba95e0f621cca96d043b2a4c98e75a8ea885b5470c71e2af82cd572be0c755cafaea28618b326b793f69455ca195f5d5656245bc6396d05b56f2cc6382cd6f26d470a131610278abeb487d8499472beea8afb5215219561d432d257d675841ee46c0af2d2e39d1316ba9e2c787880bf5d4ad10a7891b24c1e22ccbf1ee408a56cc2fc658744c5aea6387d8b48b78ab18ed2b765b432d873dd6b5453d)
(br 108
(k 8 11 0x2ea1694f55f053ad626c5acc394e53c68936baaa22a2265350a89352fc25c1a22d48126a5f9e27584d54f0a31562a24c8b559c2963f81bc8554461ca5a86286529350318a52d62180feb5aa250c9ab2a3994e71814ac583f861cb4ad64f8ca849b16538faa88a5a6a1695acb33dc2ec26c26c528bf2264985d93504caa238ca529d8715f2c61872d230e314b4aa2156a18e6538264608c5b521755c569544a18fab583d89b0379c626c26c718f6528c395f2d249832a3faa217554462ad217eafad630e0a72a46289b0a318aa6ad2a38c4828c608ea38d7117f146694ca9755453553cc7)
(br 180
(k 9 16 0x1835d4c685518a17320449952214788cb8b39020a93c421c5f89b2058f54421a548a6831e42952a89e29f82a4a89962a271a8e15216126c584a951cb502ed8f14a24d570a92ea214b290224c52af62eab68c553419727ec58a508524258c816cc16159cb796338c1615d4a914a78b1ea8821ccb0b2aa271a8e17e165312ab95f4f416132c63952a396ac386296118b0c8aea5840e65498e40aa24fc27a51cb09523141631ccc71463d2594a911f1822bc18e2bd1532a2c87b8730bf2bca96242bc30e63ccbb16ba8de8f765571544a70ba8c4b4a9e818e5098b4f4b09525aad62a20a89a9655311b3156b394e1610c58c6d591f2a41fc8f96b57c32a548a714aa897e0bb14ad99470d2aa2042a8eca8d798b694c2952b598e2d60d9a963d8ab1265384982b4ab2949b0315892f65b54d1a958458414247c628de2aca9544bb0585211f42ac4b826ca38de25d613148f9967b865ca3a1a59c18ed98a52d6af8578c71422da3047d1950c1694322c7aea2caa271a9e1b32d65781c6ba9653044089110a182214176b28578875d471225510b0a9a176304489ee2bc0a746ca88812ec8926c6280ad1064395e18f2d6625613dc1025958f0871ee08762c5796129d6b54421c2d4529ee1651bca74f4bb2a4fb)
(br 196
(k 9 15 0x9f847c98aa24fcbaad62c24d44fd4711b2c2b5ae652c04db66378872ec9f8146408f163c9a94718c32c214af0cb0bb9463789f06f20c7310eb58b095124d8713127a2c6286c3858d4359ca593d584b687b8bf594157296b6a6a2ae29642a6218e46d3d5d4b50ba8a8ad6638bf10d18a46c5095115603794e789610a1236584f732c4d4898a531c60c5397ec389a8a52c2a5a9e04395e06f5ac498b0a9e30e585513dc13521d571572ce61d5129cbb3ec2a48a9212962c20c2ba8584a91611c660aa216150d1514321a5342b4428a15452161c16315ea1957296b08a1860865b2abaa6a22a6941ee2fc63aae50cafaea9e96a02d490835afe3895e719a20c1634a892109308d90d2a460aea18e38d510e305088538d511955852161c18d38c63aa24d4b0a96a785a854aea26a1c6c68214ab5ecab8579d6a8857850cab90aca833aca90a0af182718eb5d5510ba98f2bc21463d75175294bb535213ec891610e311b24d8f0b099638c63ad613657c26d31061cf755c5cd634d4a595f2c65acb398e46c868fb2a40c6718c38e31f686982ba81667b8bf0bf5bc810eb136d998314a24c1bc43ad6c395f31c1f65ac529ee8d87b9650f769463830e3787f28c5ac498a528e0c6c395e2d66390a26a609c6a88544f717e1023dd610b08d69132d6a896761caf98e2ce5451b078463dd55841ee488c75458709e90e31d5f38d150d2aae52c0c732e508bf1976a5572c6ba8a585f8c755c5cd634c409b215751ea0af18e2fd632ce49829c7bac624c59cb994f1eac6b1e27e5ec6386397b1463ad753060731eec38daa9ec694a2aea3a9a31e5ad610c6850ca3694a5071cd4b0e0876456b16b53ca33563ed750abb523762d6439632546ec5ac870e1ad6ce8a6a6242b2a18f5d4b1861d712de58c21c5fad6058c87095876746d0a10eb3eda54d5513c499)
(k 9 14 0x126c3a9a0bb17555cf14d44d4a395f10d28e4d4898931152ed8705da861764994759d6114726a53c584585af396175584b6a8e13f28e24c9a9e231ca70ba8baa8e32e9a9e224c51cc7265870ba98f26a5d9f6a882cc579ee31a294a39870a391a519c62d62944d8c531c58451d750932d651c638a396b5d45d4b590aa898217517532eab93d5c44d56106958d2e2674a50c3b1a12616c4dace5c4b7846ad651c872159507f0e219566d47187634bd8c75ac3dca794ae887b8518eb18e328ab90ad2aea0e4ae26746d0b5b225c5a50afb9666c3beab8578eb70da55d535544f1052cc74d45ec0eb125874d5611654c40e34d54f051c9b26a5acc71c6c3aa28a8132b3975544b896113528eb98a68ba8c526a455610abaea5353107b8bf3c426a51d1314a63aa2215512da58417640b1e16132d470bb4d44994ec38a887896132c578cb10a305512ca51cb098e171544b08b0ae613155cb08408c72c2a8b0e53827cf11872be638a897e4cad614d2a20c622a4d4629512ed6161c5442c2a88b8a969a9e226aafa9e10e13555c2427b8af53c15e8d8b29024d5512ecfb2a5a9))))))
(br 120
(br 113
(br 154
(k 6 9 0xac98e0ac982c8ad63ed9316b2de19708731d6b644b1a623ad510aca623ac312c285dccbaea18eb1a620c699f2ac63ab260a9e3ed4b)
(br 168
(k 8 14 0xbc861d632f259ca3a9a18736431e5e4a75a53f16b2f25a40c3ad63789329c5a4b7a8e6c8b487b31d3104396331c18e4c9d62d23dd3f25595061cb598e3dca793214d5fc23c348650fa519b22e40c76bc990c71321f4539b21fa264b963418e5185387d5a403d91e24cc714e2fd7f0c728c9902acf718729c63afe1ee31c3f94615a53cbcad26cb4a528a38b497961c29c29cb59fa5a53f1470835a45a4bca7e3d809963cbc89d29cd91592d65a43d98e98859cbf1592bc639d618e1595a43223dc93264c10cd15e304b4a7e15e2fc4f8c707313e4c9d64a8c39790a75a42fe62d8753418eb48b4a7e3d8564c4b1a60c5798763cca9795a42f24c85a4a7564d918e988b489918e6090a16b29eac85e4c72e40fa5e4c707d2f27b85357f1721871f4bcad2539b21d620c51d872d61874c4c9a9e14d61cbc9ee4c94aba84c49f8eb18218263ab22e4f5)
(k 9 14 0x61d3114aa783645595953414aa693d61d630b582d56b3dd7532a5e4c296161d472c62ea58d4d0a512a614564f7156529470bf6accbbaa0c710aba96314a418294ba9894c46cd4d61d4f5a4364655692f21565a55901cca75a42f2bbad6a3a7e16a27e5a4a51d614f5a42d53f2fc52c534a52d614f5a4b18bf18218257ab2438a7807b6ad4f16a5e57508729ac3ad227ab18c131d5f0bc863aea0e627d8551c1cd4b05903918e29e52b0a14731c9fb2a18f04c8b962459d8f306528638d92d2b5a9e18518eb494b51d754c431229eb4aea2d261c4394e2fc57ac615e2d253ace1692bc53902c78b48578876444f8508bf16329d7718e498438b394b2c661c5a54f29c2d22654f2f26394a19b5d453c5e47d9875d4caad2a3a9a7e84c57516a294087295a50871d651d753441bc499611565642acb590e51cc115918d53415e4fc5dd8d2c6ac93d2d4295a52c218718753cbca9a1b2564b186c58f32e61d4b336988c385c9569f9615d4a70156c394eb19de04c843b0e2e4bcaea565311d61792d6af82fea6b662c2b5b0eb1829a5849361d4b31d43)))
(br 108
(k 9 16 0x5d44289b15a1bc0d41c49b2d429e528aca7e58c545473442b29f9692c628e5ac5ad750ad2942c6c3a6aa894e0458b494e9faa214f5a41324986f545310ce93d2041fa5389924d4d09fab226257cb4a7a5a8ab8a709b0932d6b38544bc926ab85e551187214b5aa25e47e8be53a7e2ae564b594f0993f4264ab8264ac90a53aa2988498a6ab253c975d40d4a96ba95916b16b08b5bcbab0ea8a629a97e2a24c4ac81f46f53c2a256861d3127e5341ec3e8ad5a4a72940de26d3f0994c423c5384789925d592d42c6989774d4bb09b169136c38b18fd1695ac7b14f25c326a895915129e15a1f44db0ea68b484c85694f2f2b4aa214e2d261cb1a9ea6b4a528bf8a88fa58cbc94d0930a751cac8ac855a8ea792e0428d22d624c99644ac94b01949924cb5b0e988a89590a685a54d544b394ec385e551286b582644f89b0b4a9a5447b6cc5a56b169296aca9e52aea2ee1874c4bbac69a98e15a0a326c569de27c10aa695109f957296ba8b563c08555c4b96aac816f4f5572d5352fceb)
(k 9 15 0x2541428494f1f65e431c835d41964281c5592d417eac89328e53a7e10a1022b27d8b499b29d751692d5311691f60755644294729d4d0a6ab21515d50901ed7514d1a4a74a4a5056414a4290e5f9f60bf28e949612b25a8c49511612a255c5448163c1435d56151c352ab898aa258c47c98b129a850c9717e27e27e58d851ea544534a898f05457f57d590638975fc51a8eba932bc84f4a8aea2c255c52cb39575458f059cbf214544a1aeaac8a194b2ae9aa120bb55c28e9f90e14b21cab97e0b4ab24d48731c286b18b09972f2284b3aae4b96a659d60baaa25d8b083a86f5513ac50d775d4cb04b8c15d42964995915f0a324c14aa693d2b24b8ac96751d7b04caa24f4544a689954451d3d255752b217526434a4dab2544f503fa9a106a894ac884d929051a8626d592d4eb2bc286ba8a194b5645e4b394b2862b24d8bd9513d54d0156ac96aa19514fca709728e544564a19475dc4f44f55704caea17f2b251d7532d513ac604b88b594714aa8816a4795610e51ccb0bb16a32d5f099645594fc544949590558a728eda851ccb14e948ea15629c544a33d40a34a4ab2954d3bc1d6a893d1a529e33aa88132afab24a4bc951534a50a587113f6955915f4f4b5023ea7ab2bb85dd59059ca590255d8f051aaeac8a55449e9d60992fe32232c52972a8929059d2957ca8a7a9f828d590a32043bc4082bd9124c54477ab24c82f26588f4a432c47ab23a81f6d5b125e4a5535752fcd1)))
(br 125
(k 8 14 0x53c34a51d7755ca887ea9a2ae15708929d5911e8d96916906714e44ac22ae2a25acac90e08514ec3829d8b2c2ab9265f99a2c20af95120561052aaeb797e2123342bca3ade3225349e85a947584544529475bc9d04389752cb79474a4d13ac5a40e2c395915e4385a531061d3121caf16952c5a5470409475a54d3f461c4989090e0338af5654b29d430930932bc5a4205872b21615a4af21ca380b0902349872de47ad27b8225590b7a8eb4861d654c4a75445345d5432b252c16a3885346f3f5670aca420fd63caca9a2b2758a521cd10695512d22965a57724c29650c4aaee378565911422bc063316c38becb9b330e5ac61d6128e398af5a42b25a85a8bbac251c7302d56124caf50c534a18b6a965445acb782957752c17c67cb78e6a3ad27e94e2b251ca58a3815e46aca5d5890b6b26ac8248558c658569544f7304e3)
(br 165
(k 9 15 0x5dc2cabb8bfa9a1822b56949414abb96953c26c628b4aa24d42d24d9352d42942eec8829d8b2de305695649a82d25656d26c5fd352d5252cc31c29410e98951286c794729c312a89592d206f12612a319822d2544cd29c2d2a884c8a5182ac8608d28b9312d7a6a63a9e2b24d429e34430468aeeac88d26a4394701fccb5641fa5a4a89261425a4a53340c63f57f1255a4c10b294f17220822c9314a669b253829eac88d364494c10a55a4c48d931636ec596f2feb4ab2928528d92b2a7aa21893046ca6a7b9561315b4544a52c22c2c78364af935434478b34945a45c8a88bbad2528b28b89694c44c4b4aa2c78ba831c5798b5dd5f0c7545590a88a8b06638639b29aa9e5f81b2ba93f182ac810292ad22d2949fa0c3926594d90bb997595292c20af494454bb9751822bd4f5654301565b59f305590a33653507ead24a411e1324989f3f43f94a09d2da3f8c15642b230a6a638b49610d927e235591770b694ac48d94d4f702bd315b4ac9612d2a396a7187184e83f96f12663a4a16925d0907186c91ac78b7a6a08d27494825cb7b1e5646310e688315292c21693142da584a89693159b142b78e30b49021694a47194a4d58349409d18ca316132cb784949d365092fc1465f8d115909f36466ade1a21a22a4b4a4a2d266ac217e33447ca3996948e3037ac60471bc4f982274578c492903d89326d595fc304b78af5a4c72d4eb)
(k 9 16 0x628b594e2d4a7815aa894f4244fc5ad5129c5ab160b52042c2428a316129c5ab160c1a9a5089313f2c2539094a4cd024aac9573641755445a95732d612042b2928b513f2ae65a522a25bc848b531ceb029d4d58c0cd61ca702b4488a56cc6f16b24cc753c9f8294a706f1060b929421c242535b362c9361d4f3f41670c71b2ba94e29492a9a5641755658d53d6d0d916b3561fa295b331c2e42ac498b0af2b39160cd58423cbc98e928bc8a51ad27eca85c85b45ad8b2cecab1a2d6b08a561c0895acfd0ad10a5298e53aa27182865649e91e32c24a4b9072ec126b082149331ccd04fc8f08527e929566c9de0c70c715e94ac65bc2bc2bd294fc31c25c4fb6656457a7a1b29a9d60c4a7a9f838ad21352b23ac60ac60acaeeba8b58b6ab2b4a9e060a521deb4ac64553d31ce307e95112e55c9d16a02d4639692949b60c2145092666809762c631ac1072ae4e8c762c5346393f46c930ad2acd90af16927a4fcb504599a2648700c591e7e9265ad4f5a45a49e9512945445442ceb09595a54f4545d43f448847926b485781fc5b09124ca52b24c824d6308f2f2a8a4aa698e7184c8658ba9296acabad2545791513454d1074f44a4a89691c69f8a695115116a2a25a53d2aeb084c8d10d14f49fa5238c631691a238c1a238d7f2d2a880cb1bc995fcb4a9a2d2624848d14f4a506449d5445a85ab4616159c5457f5e42ce31cb096f4f426551425590d911a38c38d3d4d4eb2fd5f))))))))))
(vacT 142)))))))
(vacT 151))))))),
(brp 145
(brp 123
(vacF 123)
(brp 103
(vacF 103)
(brp 115
(brp 167
(brp 99
(vacF 99)
(brp 97
(vacF 97)
(brp 105
(vacF 105)
(up
(br 95
(br 106
(br 92
(k 8 13 0xb696a4f82ae4f8bfb562bc6b1511fac18e6232728fd0c5a6aae88c8fd5a426479857a6aa883f569047b261325858b545ab1ac3045789a8fd6bc3f57956c15e47a164185a94124ab495d13524aab9ca2421935e490aba122655692bc2bc1a25b4af64c3458b5441b42da929512442ba1caa89222a27e95e13f24a2eaa0ada5a8a895d16a2a257525365830b49632a247a162ba2d434e4782454b19c23cbcaae728798ae9692f2bf9512bd5b26c09291e4bcb509091e2a23f52f654af056d1d2d55710b1fa10c474ae8fd2326088e90d2ba15d484812bc9905449b232ab8af16908e87355c57aa23bd2f15d0b693642cb523c750ae9223f41fa5451d26a5b4c10b6936169474ef04c989574fd16d2ae9a96a799261ca2d419c579fa16a908b68fd11d545571410af544ae86360c4848c84188e90d55c435215440d6435512ba7e932135394465690929364d55d24216d55cb58aba1a3a5514ecbb)
(br 82
(k 9 16 0xfd16a4d826d6313f091182b1a9231a1362bcfd544bb057031a92ad22d6a89ab1acad9060da2d455c3225655719c9093a4d85ad6916b5445a48e8c516d23a3149b106ab9769d82fa60aea454c686290b09a90b635632443724d5790784896241762bc95465630b5967326bc860a32122136509932cec4a7e7e824c9d17611a2925e4e51fa0fd23231579274791350c6ab25e5150399915e4fd2442fe5f4ba989149634bc926106ad81bc831265d982ab8b282ce8590637214259c74b2213a2786110a4795715ec49260de634d3976b18b38a11491822eced0a117630aea90867cc115e19320cef13615e244609260c13143149b2ecd585d84948318b24cb398285ad2a687e860ad216b2f259cab93aa889f94b0fd54452c275511ad8315708eaaea88309fa0371152a2378fd62c4795e31a0d20c567cabab21fa5d4a8b12378368fd184b498222a5245a52526a5a92619955ca59510b4b3e55cc116a2bd5b3cc2b61ac48442cb38ee4e9062bc13c5d49fa163bc55c4847e8f30c51fa4783f4612a2ab89e4e80da3f4a88c21dc4f0790a88ee594fd23242c37304356c68a8a164641acef1fa5792626c1ac13c22a484591bc6444a8592422b926151484830fd2425449b2ec99)
(br 142
(br 87
(k 8 12 0x498b3a5e2ce1ad6b06b07e9211792656b193654c18c62652f0a895d654bf85aad279926088b0616958c4cb1e978ca85aa225a5930b19935e4214c55fc9b15c13a0de1955447e93235976276534d0ad2176909515ac314b3b2a60c265b52ce5342eaca8c635a5e4585a42d2485795fc6709110279936e182a27994d5ac52c2d2799af163654936fc25e49b561de314a881e5791927eb06398245690908912040fc1e431b0656cb1a425d4534c12a229a5f55d42c7522c32a29abf92207965434a6283aa16bfa42688ae9632425a42c65756d2b219518d691641d4792d4216908b39fa1fa464126b197542d7f2648f)
(k 9 14 0x1164098a2f460c9d855d4d24ca1023caba9a3cc930d604593e358574fd31a624ae98aa69352fa3cc93284c1057077b066ac9f1412d25749087992f3bc5e53524cb50c58c61a131abf9792d631aaba9a2ae564bc9e60c5aa252c670b3abacf85ad892fa2ced9aae2ba77858cab8cfb16a68f324dbf13b2a2464a68936ac3f48c84659f0c52a2464d916a282534fd2ce4582f279a7e3640c5564bc9e61b2a6b3e49b064e82424c8ce24258cb4a5e16929ac996318f2ee265752b210290aae12155c9f857456cbcaea58d570225954345097f4fcb4ada5a8bf816d544cc9122f21bc793f42852119c484484acb322b25f55114d1e64981e464889654a69761892f2baab6ab93a03597a26432a458995e42f50d09f132508ce17f0ae9752f25459542cb48bb19d3f0c9af25dc2fea68b5132498bb2b6ab9b24d809d19c9b60c60d0b1832ec2fe5458b24c24c1acad8799264f8ae9690b6aba7e8b693642cb514b2a255c264830bc89524a339361e662c9309daf2524ac9830ab8d656c85b4e126c59164e8a495d159292574992d20c55ac4d890aae9d976248608bb18b14b2ae54452c936fc1269fb062762ba4c9592d25d98a1512ba60c6b1767e90b59c4544fc909692aec485a51515d2425a5890ab95d564c49491ab5a433e4fcaba92484b4afed298a31a1b23126452158c0a498969c8b136c184d8935fcbcaba11626d6942c6944c83c93f356575790c4b9a504c8985364fd53491))
(br 87
(br 72
(k 8 14 0x435510ae9faa68322a693b1e6ae9632a29a8b39511267e9152bac189a95d2a2798b597f4ec2b43269aabaa68f2bc88695d12135656c5fc4796b42cbd04d8c511e9294124259d3b08695d316499e604196d234bb0790d2322326bcada6249b08f19f5acbfa16a6ad201f90218a4d4a88de24a4d4908d23595b0d58b68b5a16cf9895a46245fc47a160e1b7ebfa6aaea9a092aba5fca8b0656c458b49512b6418bf9769d81932d28a8b230659d5d0ef26a52ca8b16499e6ac80dd60d11574798ae847a2a58935023c9b60c499ca16d45423c42d8b58c2fe5e56d2162b5690d298a2fe85abaa6a920fd0fd1acad8b5a164581fab38a8a1a4586b2ec2f21acef2163f4931790a894d4348d26c99)
(br 172
(k 8 13 0x5ea2a0812844bcb59ca1423c8c9a9a57485b162f464d672159518214d1e66087993b11a2f428446a9a8a98a14d0a1654e50c51e6608921324ec7989f9675840a15b49b15d3bc85b2a5a823cb590d67c1368a84d90b57446485ad208d5a45357910b11a5a50d10de303c8c1574494ba861454232a88ae9824558d0929821e63763253b08511a574d5a9a8aad2628da0a8932868dd06ad692a2978aeafe59cb5b2a2fe5ad3b0e19895fc62c5acc5b3e0c562c85b56b4822d8b2d62857553521)
(k 9 17 0xa88182c4aba54443492ad2368b196918317aa89350b19753122fe4bcb5ad2a69167e80a158cb3a320daac6bf967624b584d8c597f2d6858c596758569535211150c1634264575492d40da8c9252ba4342f4b38b55840f286824cb11b45e98ab48a09b90bd464648469320f2419fa09314218442c4bc9322d4d484314544371492d2304a88da2a20c9af2634d5ad22d2aea9a2ba545353f44ec08f58c70d692ead08b396b2fe2c2b4b1a312d5a9a908d2d482348108b2845ace515d214234a895d1e4102284e51240a1464a89ca3487790b11a09d26d412d41752a26e8bd454324859890c4932324b4aca8688c9891925ac509670498bb14259d191de08c8ea2848f42d6310b33e2ea6ada5142316c49675a54d062485b16479672ee3122ca434daa16bfaba9080630d4b55a411e59d2121a2ba12657521164990830931161ac993240951bd7915d465212823a86f0f2544931762ba504a88d64c8359922085744e9360de2344c91650824c7908d10d18a56c4986b1e41aca122c086ac65d4b388f624bca9a544991a4fd6542f2524e514d1e68a8a491963432aa49612d414259d3f2c611958cbc93f22c3245087927ea08bc8ca9162f5512ba7e84d87996724c1932cea08c4967535b514d2cebe91e276356a6b86050a9a8695d29213b2ce5f4c7a9a8a85347914d305253143047e84094d1921e50d16ab08234428978931e51519314211a9788f3943245e9fa10d2ea59d412d5955a56d)))
(k 8 14 0x2a2b588f2fe33e5fd5722d5b0929de22a628ac83cd9f314484ef1792ee56d3557426a7285b4c8ad660dcf5445e4c499126a2b272951189242545cf12126ad98628c4a6a5455b55c6b046aa20e955ca8a6a04fad2cf82b89f4fc2341f82b2469670fc0f25f49915c8306b27d57314bb0e514d67c2da5943957964cbbaba326a88b48395592a2b688c8caa42bc84e96d1cabf8d1aeeab81495b4c492204eb9ec49b233864c3656119d510b68ce9fb061b20bc9695759f08d2da5a46764c4fc62afe13a21aae9212d23a4c896d734234990454ae91aac9692a2484c564cbbaae5d85fd9f0bc96967c574b4b22ab95156c9b)))))
(br 92
(k 9 13 0x60d3f0ae7e82da929212141ac21c8504186b2b4a701aceb574a89320b8969434b38c6929fa578664b0a3a1d2908b28215954d426aba8aa13620c850d390ab884290e265575440c61b4852bcfd2ec15e929350b0a4a4d48eaae16d2324d557055cad4d42844da4a75aba1d29089287985857530a494af1851714945857555d510af0fb215353f49d0e500a962d655445a9e64450d027460d3f2d4f30b3ada608b287989909530557544264544b698290a3a15d24c585510d0aba5a417a579571572355113f2ba55d191ac8585f4b38bd5a43824e8ad872b1213ac19364655d11d2d2132474af544274608e515d2d2b39192a2ab91e2d21992b24e82748f2d42745a4e52ca1ca192aeb064dada1593124e8c09225a45a4af54416ab4a1686a4a68811a88a1a1267e87e89b24a8e82a2888428e94d50d0b291a24c235353f421a59c8d55c851823445aa3ab88a891d08695d49481060a6a4748d4ec2a28694109324a574608e91570ce56a6a08526c608ad12f15a49a3a3a839842d251570ce7e90624a26a0671a4fd24a428929353a49b2f4d9)
(br 134
(br 108
(k 7 11 0x5349a8654990a8b2655ce926c4d411aa695a15d2f255d4d17a7e8bc8bfa16132ab94b2d2888ab8671351322c655d4d3f4106ab8ab8c9aea4c8674449b4c46249a86555708d624ba9320c51cc4d8994944e8a9136c1855c9b2a2b8855da52eaa68859510a897555c9b2642642644689d26c67444574595512d2157694bca9a56a3a26a1513125fcc526413219359551312ab83b88b11a0852358953453429cba89f55d352b434e64d51444eb)
(br 98
(k 9 14 0x5a9570a73cc67c534aca7e2f2544ac87989915a53856976ab9221934bc20cfd0b4b3e13222253aae548ab8fd3945a844458d4d67c534888f313c2b2bc84caca2b2a8aae48a6227e04327410ca9079152151242419325daae0c92a24855716924223ca91572224940f2b49e65a8e61512ba4c8ae9515e42f2a895d5642f5690bd24216949479aba2222b4b49792aea8ace2ba4854d2451d02baa689d2345eab20c1951564274792348f1892b22ca5c4c4aa24c8908bb6ad9f5d44c4c4ac64fc5e55753411e14eaba9a11e55d312c41165444c4a755cbd3f4624b48458a75fc2f23596923c5a4bc95117608d20c3596929d572b45a4a88a88418470d626d5717514b55dcf29c5d4a889d27e1cc132ba9510aeab22ca564468ae9f936c19e67581ac564bca9a4c8ad0fd15709e2f256455d5120c1fa4844f24c9909923c9d2d204e9061e448481264b4822abc8f25697604554d2a24185446f15115c9b264479525289b8fd2222e22f41fa9f9751310935356944429a2f56908a96920458853569122498bd565255fc14d17aaca420bd5e42a58958c5c460d7952c474ac846a9a08b0e626ca72f5694bc29c24a4d4a89069b82946b176192458935fc0b55e42d58958c5e54b0bd08e5346549891d18d694bcad0368732345e8ae96210b2a29291120403f1ac810ae2c45a42b8ea24c790b195d2a2bc831292aa25755905e97129a2946b0d11fa4990b5a4690318572a2c18b1831ad285952478245691691e4648124791bc1e4b50a8969122498544aeb9e418b48e60470b2b482390a4d94e0c911a2b81bd8b0850f22b88f24c2d4a88ae8a6a7e544fd1cd833ccaf)
(k 9 15 0xa68b498d504908428b513a2ba5a4909636fc2424289929c34aae96360c9b08b2223cc2a43ac5290a2d27985a8909d65a45a4a523c8d024caf306478535691cab48af15763cae893046abac191e92855ce52ba8884e9e64dada152152b286251d14a11a4c96918309964cb495e92aa215e13a5a45aaba15ea885aa228584c87e9361fa458798e604d8a54849905d1327e97623a3f40c4981534b68ba14113c993f4a527414a2feca9fa0831267e95a0930932645744d94e7e9e6579921522421315d4356438a5484a90204a69892825d95226d6d2142a25d855d51151484a53a42d42ae4d95d5b42ba5aa160a555c3064e9932ae75aa2888578ba9892a254816acaa7e2bab6854aa24d85448d04389155c579520ba95155c57952398630a895e2b25d55726ca704c95e2d4933cc264282594ba95d2a24cb52112264cf95d6642c415727e46a9a5049a9520c1a9a34932c485441362ed8919c4291214d2345895232432a24d89282544992bc534a095108918305794e4189b0c92ec3f6d46045ad4126acf8694c0a9a5049095108529c62ca8885184534a89322d5892942ea2d4574af2a24c810a216c4ac655d4d2a5313f4dd)))
(br 155
(k 9 14 0x18a3595b14e41856cc98ce23cbf8b48a698a56d9f0bfb02e79162ec2a23942f2dfb66c98628e514e3465dafeab8ae9692a202ecadad2cf85657f2faab98a9293617a151454ae8bd0bd15b574a8a4a4782ba7e8d61fa4d4a6af229a6ad5d26a594fd00ca458d27eaf222a3f456942bf87ea5e6482447e93507e9216252f24cdd0b4a220e22b4f92d2535110ac8de608ad23422cfd2425648515a64821456a4a4849a95d2040acb9e5390619f306d99161ab6ccc1860d252224dafe1f82d2545251b4096588a698322c5fcc1a4a1f97a4885a52516a4449085e9faca8888bf9ab17abf95b5a4c19514955923c3f4a68222a8b065349109a94d5e424c636acc98a6b1eb48c18a68bd6ac8f1510a48c6535692b59509294d5a417a5c58b545594bcc52bc14209b16a395935e40f3575351693f58b16531679af2cf9772feae85348f1e6b482b2655692f2c9aae628494af0af16115e478aca5e6282a23f56562c5dcb28a6ab262b9ed58d63263f460829ac997f136035883116bab262eaabb9e6287e0c526c55dcf3cca703b89b3241da10a7e992bc83b864c4895920c1fa2b936ab818c2b86f2bc09b15d9355d2f314bb3ac13aa88ad1571d69a87589d4942b6a69411930bd1526154d185544928ba18929acf93f1dc214578b2afe152ab8578e614126abc8e9275953f42228a85352f2223cd8b1112ae5348a817ab495e9291e6884847e92612124c3f45a89f9512eae69492425d9d26e81571d2b2a42768bf857aea5a4ab82aeb284c965445b5165465513f415aab8444748fd2eaca9830fd1d2beaa28a8665572b21821fa588608bb6d5690b898368cdaaa292863474ac618d3055712f15955c92aa29a811e24c3995e12611e858bb67cd5ad23125d4b48399693055716924a64c799574fd4d314a5)
(br 176
(k 9 15 0x1654fc909512ba6e8bc9510c555d3502ed3f2d262a4a16a2424d4b49d24949b09d17a17d4bd512da11e5a5250539251ab14e60c928f3183183544b4ad6399fa2ca909921215443f45697620c3f45a8e66e8444908b524c4948d08d2421f8908854bc0f21c493106798b492114e60c116d4a9a7e8534fd21423429ad59832c4c15fc0bd29d1524a545ab306428a688d30660a5e29679c16252cb560cf31cc5445a40bd22ca890a2b52f0ad3cd150ca8bd2142145692213a1c4b5494810534c117a9282d2d588caba5e8b483486b22cb12442d2575252d42f4a6a421627e91e6295e24a4545b4b50b3aa2ab83125791e11a2d4c148417a578214b395e305210b1ad61632a25793a7e859cbb15a0a929c731790439767d93aab9920bb182ab8af16a6e862cd39af2962d2a685449d46460c7996b1cc15131ab588591e52c9173c4f0931062ec5dc22c4ecbb1262f5672324e88f08f023cac91a2f4432749b1a31772fe5e4b394e39aae10a3f424c5a94b3cc15d2d2928a59512d29790a2a22d42148a8b55a4ae95a3862d4a59e6408b19a30b49635fcbb94e1b32eebfb561492c61c4a596ac18e60915a47e82451915d2048b1a2163296499692d48f2bcc54742fe5785785791e31e978c611e62c72d7f2eee782fef395e0d626c4597f73c136579e618f59c2344c82746b1063cc458d395a408bf8e662aae5383045a8e618c458574c51fa478495511ba0ad365192da3f4671631250c515a2346ea2aa885345d4a895d494c55b47e95e08f0fd18a23c9b0a722d632960dd326578ca8fb19c47aa2e7b0611a0852bc495573243042b2ab9321252144c992628888544ed16d45469d354bc13a6484896903f15718cb490a264c5494812eceb)
(br 190
(k 9 15 0x528888fd2bcb1852d4129a574454aeaaeb380ee7e94a454e914b1251fa534a504daba20c49849a960a8af27e8a89e63885dc812b4af14d0c49715356317f18933256525574a58ac97504cb7e60d5d3cd9f09a9761cc3a49b0c49324ecb38a49512b28c84983cc8129c731368e8418730f31324982ce1f8731ac264264815649a9710fc3f4572edb30791d24d94a05764c1930fc379065d82394e75aae6285ac889254745aca6925294254244a694a1ca11126d833ac928ce09794d454929325783cd5d2c6cf86254d2ba15145472af23ec18208b1264c8ae9593cc9147429ceb11524a534a513662aae6881224949d0a6922494a50e514d2ba8a9253ac1627588594a27bce0728bd5452f2ba4445a52511959caf09b24a136498b1b062d285b3e0b51368e8b68b549426c398b51252a23045a94a498294c124aadaae06b6fc575830a69820631cd1d0498b1a166094a2961635347992560ceb060d4d24a3cd5d0a6a1656d690f329a1622f4608c18bd5746b64cb195ef383164daba0af26c60ad214a13a4d8368fd16a5792607ea62b18d3a961252324dabac183f4928bd0c10c117a234af5356909117f2bd5d42d9f09b0732940c614d234ae936c99d617f33e3984e94a4988e8312a693a304a556d573148f)
(k 8 14 0xa8935062a9aae8535592a23cc9b0b1b7e5d4d58a69152eac1824d6b4fc5349a89a94d1ac1ac3cca716b1513ccef08f42c8314d11e29a79926278a681fa41a166e8ce5285744992217f0b53cd5d18352c119344f315c5ac3148f0c53cc931cc2c6364629fa2b460aa2b583048894b1fa6291e2ba52c122ae82a2c4ace564b8a96629e6278126a691607ebee2a2f392612685ad69f8454912420852ea4d48b3646747411e2ba544f325e4d8ba93506fc9b624356a6a324d55d1511154647e93519c19d3f1ac539d61513743ac574b54540b524cbaa6a26a15924cc1aba8a9e60851323ac48aa212629d354bc3cc4c862b1a12626c8a84644d8c517a79aba4885388313f0c918aae8d675862a42a685e8ba99532432a294c95042cec48c504993264a9a0a7325353f4af)))))))
(br 93
(br 106
(br 77
(br 151
(k 8 13 0x8b73cc3aea1a72ca584c51d22c27d8b0b9ea88504a69352da2f8a68a093529a2f8504e126a45a824d43c9a707709915c5e5a731467cd79a74347487efc854458490b52242b498a29a4850d2340fd504a8af22a274b22b18ea8b096d5445a59f0504a49c25f4928505792f56916932209915cd3a925a4648d9234c51693225f4e91610644811322ba3a7daa2c38fb83b96961c61ccf8de16d2ea5f54126a1792da5f4c5545a71412a21721023a59518c594a88c52644d4315513845758c77c5c88d0de0672e49919531e5e8ca85a4c55b4524acaf270aaed985e43ec74aa23c5570b926eb4921054446b4e1f9b20b197567c1f6655510e15a587081132384a6aae2b8ba9630b1b0ae78b1aae9b8be07094d58cbab3e54460c60c7094d72c58da761c770749831911692423648d534570a6ac617a3a55169c9709a9692a24883f5372a2ca8b48b4a2a8680dc1f85722c26e53569494c52bd93)
(k 9 13 0x24a3a47d8588de2a21ac14a1f92a092b129f9513a4d90a8b0e58c1f6c396360c589fa16930e5b49093e1f63a45449b89f3642945e89917227d2160c69c69cd92d234e358a88b4b3e05e94d61d6919767d75062aba54421a2b9b22c6574fd60c950bc8bcbce65c574843f64c5d4365592c65a426a575751612c42ea6cab231270c9d9934857909f9b25a4909d22ba5d464c9f85e9b2ac8ba9632ba908535632ba2d2ba85e55d15d27e6c864d4d5a55908b0a69162b8990de9098a14926aba95d1221696ccc1ab27d88a8534ad17a6c9691612d2534b2a427487ebf8565a7346116d9861cc49773a4ac9210e9242d98ce11661c9f1b312129a2c8909594347d89a94d2c670c5fcbb9956cce917c2a229abaab614d5d4ac92168c2645e85e57f4edb30a88789514d4e90bd1326544c8910f22d5bf17c342cc95127d5917f1592ba5349d3325452164c6b08318a3ec74816970d873423593e29a2ba1322d4790d6326868fb5640fd6557f2d2535210be9754d4b494d3a45f14d0624e52d2589593846f67d57))
(br 65
(k 8 14 0xfd26a1191fa5a54d294a88a89412325a4a51571b25a4a8a3a38457ace0f121e244a52d21ca70962057aa238579070aa25b5694bcad070a921c22948eace1512950d025e4eaa2708a53ec579ba09925c484ab9691592423b81e4909022b24847d8de4c8ac97525e484b483646092a0c167d7569d211752c65a52f1dc5a46ad2f1652c65d4b4a4237a9a52858c6c9212a2528304a8aae2a258d2f04887d2644ea42378279210992442a24c92118d242a694a4b8524ac89787924257499244528ae8e8294790ac8791325a5510992d28aa5e70864d7733e1e490813d934bcaf31459c544aeaae0ad54472ad23f49087e92f2bc2a23f46704aa162ce8c825490aa2574fd17c879321792c25acb4ace54459c5450d15d5e55917915e3265ad514853b0a89572baac8b115e1ca3f52f384b9)
(br 125
(k 7 11 0xb18629324d4b484d4d91fa26a22c953f4254749b2b18464d94fc64c64c93116ab969534544a0827d512bac18a09325c864c609513145344c9671e42447e8c684d5753f4a88ce2a258d6b04f13517d572545d4b48214584b4b1e4b825456b062f43145693248aa297a3a0b13744bc4bcab8de574ad18a06f5ac339260ce2c45445b4a69514fd6b0ad08d5452f1dce1)
(br 59
(k 8 13 0x1fa48430e979212440b1ac29797725c54497b0e2d22d53f2e42da315492822421bac996b08531a3752f544544ae97218d254908544b098a97a3a1a71514bc909222d45445a88e95d484b921e31b060ad69c484ae8ad13e3e84693510f2c661cc50e90c515c2da5e4255893142ce6ca329f86ace92ce3f42543c9ab2ce43cc55d5eb1ab27e3db065a4b383653f242d38c383a45f4fc9090f5fc0d1ad258cba98a6c86c95ab5a1652a9a12a48409eae874a7e0ad242d383155924218a544e91ed930ac98a5a490afe0a893a2c41eda74fd6b24431431a6296d69c5a83a5b35a43152116b1d2a894a2ba5a47492115d1fa1d2a892131459c90a3a5ca762d618a13aae8314a55a4a8ab22b421a524b39ba1ca244b495a588b094d28218a282474a695ab482b4a48c561d514bc12229a4e9690ac95129a6294a2d5153a4e1)
(k 9 13 0x2ba4a8b094d2ba908ab8930aea423d85743f48ca423e85792acaace05289f1e490ab20910f2528af2545d48943422c534a8af25a48c8aba7612214a245671891b25a49aa1a4a8bc84348b384475514bcad13f32648424a4848e902b0890892ace2c89a8e10b4a163f49a92a26a97885a42868498ba8af594b49613f485a421e41fa8c9352547d2e454442c9a9721320aba9abf8b94d42924c9690f11212c6bf9752d2a6a1652826551099454e13a45449a8a8935294488384ab8de25cb11351c20d59935a4ab8c62d270aa29781694bcb595e61d2f2d664caba3aa88475512ba708a89952c28cace0708f226aba84caa22f8ab84ca5e07b59dcf02655126a978c64b85758311d2425453b090aa23f49927c2ce8c82a9fa384564b38908f62d24857f151242978c65797209d9222e557027c4c8971c4a50632e55115122a709d21322f4544b49c20545572ea4c902528264650f25a45d4ab8792d22ea0c25fd57264a50a505a5874bd512ba709160632445287b1720992d25c8379352952f25c25cb59871591794855726e2ea544928550c1564b90ae8d9182544b4ab206508b2a2b49222e52147404e98d2daabab2116275214ec0c2ba9212d24dd4d2949f03da9a5aca885d4b38baafe1f8a894d17a5a56b2540f6ae8a8b1a19329a2fabfaba5ac910a693764cbb86ad4d26ebf8a68bd5ad695645dcb38b29612ee59dcf1695ac13aae89dad2bfa420a4959172488fd54427423ac189d17aa8a4217d2b2494690911bc4b97ad982f463d9570c5344dd8f1252a2535876ac25d9318d694bcaf3146b)))))
(br 98
(br 151
(br 59
(k 7 12 0x3562e42426351d02d4b912231a6a5356311d0568e958d710eb1223725f4b918d5169c0f6288234b912231b860e12fa1612143c4be9d229a594fd15c3f46cae2624dca9a1721b1624b8be22e2eaa6ad3ac60633262c2d98ae29ae1ad23120b6b7210a8e92526ad39722fab089297d1714d4f1545870b88d58234d5a1a5f58953429a5c50d14d3c53158c1e2a685657129abaa423864dc5e4d590d26ea68142428ad434e15a59f)
(br 83
(k 8 13 0x1711327e91d0c9495511631572e2a8a6a17158d492e22f4a6aae2e22f5510c6935136a88d629a5d4a8b120fd26c5d5352e57d09916a5d4654c784c8bd6cc70aae15e2444da422d24842b44c9692444d8a885ead2484af0a8a3a2c65a4a8a2a709020991a736663d575446c9690b1b4e90972b094d2c25c58717229a4c4b89fa0992e57505c89b3645c4fd0fd2ead3ac60c9ab25848d0b8a9ab18408c95d51504d8b958c192578b95d52107095e55c2bc22ce132e32a164af2045e8e117231b862e2136a68429c22bad2868b8969157294534af0a6a625449295a0c95a42e2528c91362e5510d9312324bc969136a69fa1355c455cb4a9a609e21691c22784d5630d5b1e60d510384ca8bd6ad8f19326d692bc2d25e59355d37)
(k 9 15 0x4dc2348696115c568584ac85e8a51f259d215d430e70cd5ac20c93f4f11833269baa20434be8f10fcbd6cc193204ad26c32a08515acab2609286e50b56408bd18d691ac0e15a58f2c62c618c4f20c58c2c63c59f73c21a5f4996cc5e413ac49612654d26ab184e8f15442ae4884c94a90b4e15133eb1a6e0585ab3ac2942f47c95e90aea08126e63dab2d6070a1a3c5b361c1876cd0d26ecfad20a53c49b816563d372c2d595e09d58426a529e2c3aa221a5f409d2fa5e8be9324884e85649a9e222c4e97a52b66ab8d614a10d6cc4359f5a458431e60d6126e57aa255cfb0b09d21870fcad13208216446ac61875d42c2c39375440b24c8ad11ab1b064d8de0f160c122869831832a2564f12f414a868b92645443c4eb0be88d544b49722bc630f10c614a434242a89724c89a8579754342424d4a5274bd6cc264265bb33e63c0b2972294b4a1ae5b260baa1a584996cc244a886ad5126a484eb0f1356444a50992e5a720c1352e4abafa5a455c5d457a42868a882e5512d2d98a8b06b09f62ae13a5a58711a1592d286874afa584bd0b0aea17258434e5c8f12c2c3aa2c18214570a68a6b0ebc87888d172a8b4ec984082f485164378378852356326c97)))
(br 144
(k 8 14 0x29a4c8ed0f126c5d4b48abaca08b5d43b89b2d27894a2e43128e8eb04c89d8a5594ba9da9b8d39612e4c114d0788995346f03594a324af1692ca0a560c4c99f2c62b8cfb4e12e0a90e2528c91322b8ae852899535a764c3f0ed2e51d3125945a4b2b2ec992e09d6544183588325dcf078abacf817abb8584c960c6b106578244324b495e86860d752d264c29c57ac678a9a3d8278b0829aba9631ecf12bc5d4a6b3eb58b684c8ed17a4893123a29a169534b28a697113245951434102b2a6e528544c923a59429c3597127cb955cfd)
(br 116
(k 8 12 0xa512e0974d4b90a689d1fa4c8e11371753c4b494a39e11538429a9b94a9f8f60b91ec9705f4a69324d53b1571da3f44fc4e951494b904eafa1514d4535253c49b94a4f8d616927e1e22749f8de13f2d2379630fc2f43b47e9024bafe14d1bcb080fc972e40f21f4a6a6a26a535253c55726c2c23c45a42953f1bc3c50f14d2d2e18326a68e14fcb1a6e13a2043b44594a08b58c4953f69c3f5fc3847897d34e13d630e129ab4b3e5442a258cb903f2949709ba2a2e42945ca4a9f8f62a21c2b089889fa4a4d4b95ac77)
(k 9 13 0x11a294234f12d22c22943584083f14a53813a488a51ac538deab8534a50b8a62574b09726085b4f12c21512e2c18c62642d264a761b21e2575192d2a6a4a0e15fcb594d435690cfa9a474b48b49754353f13754464c5457129a22a664729512655717511d1575357d1352e42ae574b4a9a4d4f10b495d1692ba3d852aaea68aea6a9b9820c92bca882fe9b95eb48bb99355c1992a24e8f60e555cae93226e2e4c111415e5d4a8969435151c333e32667d692ea55d7d4941d657855cb491a2d24087e3262a2d38af0578beaba9d94d0af18c6b0a51692e45782945c87eab94e3d85fccc8e555c1bd752a24c84c88d14a09a91d2943f15e5c8534a53c4c11e55910d0fd31aa890d364be8fd1111fad3ac61821027eaba2924945854d2fa455110a695e7eac6265892fa664608fd5757f0a71611dc5253f17d2c26346347e925275515ac5749f8a8892aba4b86c8788b93043122fab0aba545251dc1d69f94e3d88e886a9a264264a698215d6246ecc9ad25446bcb489f8f65acabac292ace14d5a422a695831325a45a54d4fc2a245472932274a6aae15e1d64e88e95d1325c89a9e26085f45ea6e4340995fc3da1a59d5d2a2332394ae8be9992ba13a394cca1abf97755d25564324769950b909f972ca8f615e5e8a51321571ec2bc5c87b14ac184349b1724c82953704c93686a9a8882e49f17a2bc26c26cb917a9882bd3709b4354d3f4274888a529a264c15d495))))
(br 108
(k 9 15 0x2f44c8748fd4ec25e8a8fd384494494ad1110e95c42a29aa76384fd0a516a09b276528b51ac3f4978fa494052ace1f8f24842ea4955126a97b4e8e97207e92529ac18375591d23789f67c534ac9251d23853f09917a4d56517a4d4a694a151292534a560c5c892ab24841513f49a87729a529d2338a685e98929a528b9092942444bcab226a53424c4f94a2e4e90ba97a5752155c132356a68be29a3b89a99329a4d8534570fd26a09b1bc5397a14ea6aea5242ca7e9325289a9721634d4e14bd3704c95a544708a889a94e2e45443c9360792142349916a88ab2099444132baaae2441251fa584a8b064da762a25349a8594acaa217a9aa4a132889d62e4950810a6aae4d9511727484da420648b8965265873424d85a58926a8e826c58d355c4b90b89612640b8a2a5388a936a69610b08b92145689b4d56311508d395693852f4342a28e80a55452f4744a95a09b2f44d4a6951172869d209b03baeaa094a07711658ca54d40b397a52a8209b08b3a44897a9a92a08e89526c5caea0bd5d426c50a9a132534caa6214e16929c61dab5d5412945c4a8826c5397a5c5634d52f3f45045747e9512649a94d494f1)
(br 110
(k 9 14 0x58857a5e0e14449783f4889624bca16bc5056709a9fa4445452f292534609f622a748a488caba484978ba8ad1152ea6086248d16210e234588952bcba9fab388a9753a42c43c95725e1fa2c49092f29a5782ae56a6a709f611d22a5d52f1fa16a2ea4d4909fa4bc7d04d40ad6551d215514bc544ae8b5444484fd3ec454909753a4815844544d4a695e0eb544a69355d42ea888ad5245346095d0a0aea7e87ea4214d2922f89b2fa978a689095e15e2aaa2504a68a512f26d750e112f2b460a9250b5e2a213522255cbfaea242545492944fce11510a8aea2ea545492425284d4beac64fce11dce90c194d254749210871360bec9aae2ba55c9314a2f43f4ab90eba959055d75294e915914a908ce1fa544c99574bcfb4dc624708504a6ac62c2ab8625610d5b12a6a425489a8e114a1651849b15124226a368ee684ba9d226a32a579752822425442bc70bf25d5890c4a9a584989414bc2949516219f50498b3212f162418af6256304394d2c5750950af29458975484a90af2ea15e588b28af2ea9782bca52ea909922ae58ca885ad5117d58c772ea749fa10b5d42ea60559394324fd08596d564649895742243ad590a53a5514450d)
(k 9 15 0xab8b51573f41fa2d51d1c2b381fa42af24d84bc7e90a7d83f49b3a4151594ba9694749a9250fb092965474ba94e7e8e92040fd26cfb121284294e90fd0951fa2ba5d52128433e1fa2b89d294e91ec64c3a44f0909fa494ac8529d22f8d084d86b13a5293eab8a6864ca693629a3f4a117c24a5e94d5e4b496509b5d4fd26a1fa3b94a22a2c69a9c21fa57a5e9b85851d04bd6147452ace11d26a60a6223a097a3abc9353f4929361351350772d24d94a7e84d4544b49365294d494e93c42d429c5d49b2a4708584ae90b26a2847b49405a53129aba92a294a90a713226cb544425e5785c4b6a5e26a2c5632d213258d212942bcb19751572d22ea9a8af4bc1ec1322bd4d2952129c2ae26457a425d4154458b1892ad25b4b28ba29a594992ea2bd2f26cfd1571210772d27e89d16913a4d89a96921626cf107e8be26c992941422744c9fa1325a515384e94344348e826c70a3a4282d4a8a3a8887889d16126a5444d4a89e22164d4b51ec1575445ab5e08d574b486651d2baa8ace42a4a030aaba4aa89da125216788b50b89573c535242869d21252c455ce92a22a29089082bcb2a423d8439211512ea4faae9b858d0d1620214bcb2a5845f58c2d642aa274a6a2c62d29283a565057a22c2840aea1d2185164990591b959c87495511710b8af22d674aa23125c4c3858cba96561d511dd354bcfd2e4c9)))))
(br 83
(br 98
(br 151
(br 77
(k 9 14 0x18b1a513a2b45c4fd05c8f15c4b696160d510cb8cbad269d750b49e21fa4d492972a8b2621a2e44ea960811e22e4c58bd0f116a5442045e9b2d390a09d0fcad58c970364b489d62cad1691323983c8a89691cc14c418c586e10c2e45e8811cc850d91e207515c3785325c219fa1785294d14d43460cd9afa0551161b89d3cc2348504326414d2c26c8a69793f5630929b21e212e5c9faa8b4e3660d6f78d994d26afd8908a69657ec8b0f113a11a4281e5712d27e92ec587ec38365631521b22a45a8aa26e26ec796330e11a3c436431972d38f20791252747b02047b3845e90a04288d61c6b09d0f1234b48f21f8862e2534325872ea868529e22fa2949d0ad0d92148d1592c25f51107e87e5cb4e4b813a535a310a265870be86ca4ad98c49752e22743c49baa2d1b2e39858cd1ac232e08d0f2cbb4634eb18df9df1792b2d3b268693722d5701e4b118c5e817a34ad2868588c93c42965a8c787094d64d6924258c172c198f11117a5349bb267e8f607e9611e5510928fd21ad994d0f121a62d935a4f314d24a4d468cc198758463cc38b92220ae29a2f59330eb488d43413a17a90a9629a234408bd58c5c4b294d61d8b1634dc850a589a87929ab18434530790d61fb0ec5858c470fd0fd372b4af)
(br 61
(k 9 14 0x909692fa2d2356868b4afa3984e8a692526a788b1969434a510d0d91612ca90ac624258d4b0a59635c45ead22425a4615a72fa63c6317ab68b205eb1ebea967e8ed1974949aaa25c92e0b95442c28a8fd13749417d455511372ce92b66b48b29590bd29a2746e8c95845c8a69e29082c2d587e93564cb3aa209bb2659cc797a21a70ad252c3062c2d587e93564d510c696103763dab070b1ac9ad2047ad2c798352c6316732626e60d51296e78d60baa4252d8303715110d5a5930c186ea59e611d5a4e103f490b2aba8534fd242c287e8b094d4858373c06d15ab49023f4908b48f1242468c63c95e0c12d2b08cb9a71cc366c796332665c1788e92526a32a68cc98f21f81383cc3182fa2097a4e8c165c2f1cc1753cc7918208d1e4608c61b9722c668c68cc68be9792d20c10ddbf64c3cc5e4b4bce1821b8ca96909d2f497116c7b6606086089d3cc5e8e61784e88d1952d22187897d26a4b87ecb94a10d2c26c95105855110c9d38557)
(br 53
(k 9 15 0x64857af27e8d90c69a55b4b296173cba8b096562cc789e1832d4356b88e1306c695e15e2e49702e486a6231a9aae20a4b1abe8fd1b243565057a4a18d3051d5858752c3041614747517a458b915e32a10d1e2a68b95c4b680f2578b91b286aca1323242c42051d17a324af0bd2e56161c1fa7893715932a2f47c8c90851846ac18dc35fcaf0b11323f4b95d5210b296d17d64cb5826a4e9c226e52b9e2785c8122bea3a2945c93a3c4474b39652c26cb0e11d1cc1fa499721e223c4e94a4b85c5350ad13a23a2e5831c24885ca420f15c4ca97d17d4445c9fa57aa210d64cc784351d023cbd6cca506317a5c92e09364ce1817a2c8a68e1634384b164ca5815a3053717223d8f1ff086b121bb5c4fd75d8b6ac6304296731e4085fcb387e5e8869c2d995e0b12bc5c8e11c36ac484535d7396c584087e9721fa534f13bc5f46c8c91c265405ebf61f86f2bc0fd5f4bd3c46090622a17263d250c1474f36cd875a42ca8684b8570c618218c3f2e41cb61c630f385c9697ed8731ed9a3a0f1172c396b0264798862fa4dc8b0fdb329557)
(k 9 15 0x1572651d05892a214af0d918715ea89692e4262385570589223845c88e8b91cd8701cc9917a8e8214bd13218cb925c3f4b484845312126e318472c4af20c1bcc68c59cf304183484632bc6c83889a9211953f4a68929b83651d0fd1221633f4909591245a4b19592429b87e9211ccaf434242608d912e1e64d43707984d479304632bcb924c1fa304f10f112e15c8f1572c65a41927e8a89212924d4f11d43c4b49e62780c26087e93abe85c490b9e5a4366cb89293564ca6aae9b83c89d2d286831a9aaa214d495692427887e32658c4547e94d68cc485a9510bd11a8a935169242a6ac222a1893f42f53558cc998f654b8983544a6851d930cab1ed58494bd6cd694dc0c61d4468a55342f4a6a6a19529a62569494f117919216a1faa6ac65644d42fec68c9564c1a9606319517ad9a4a38631221593356a6ad22d21622043a8a523c5b4ac88d21521434af09116a1632bc529fa53458c30eb38c48c958d4d058d4d2f4c48813f4f10478ad3c414d2e27e8b558c17a31ad211e1c442a425783655717958c4456924248a1a9885c5512c60e64b8b894d292c38ab9a331231268c3f44894a47afa16d3566245e9b35a435668c931022f51505e8c91cd510c111e90ac20234631921d4b51b2b484781d45e90a5789114a90a1a8e8c394d11d26a08d274b48d91692051558434a32e61d693642444e8d94550d3848b))))
(br 144
(k 9 18 0x16d14a1720f657825c32655c9726cb913aa88276bb9832c659dbb1ecb595e2762f44e972b0b2a6486255d2a2584ed0ca9852da574574544bc8f6d397232a69c5a4751691925e8c198531a6acaba76b0a3a0c5afe55cd39720c48aa1ec4d9922650d0264a543469cb59572e551025ca51e41624785e93b5fc665572d614261da72e5310ba9672e41952fe64aea2fec395e0f28e93b5857117f2d65e417755d3b6642ea22cc9b5617aa882e48f2aea585dcbf98955d3b5842442645e4a51e41e45cb4a0852e452ad212e2765799286807ebf95e0bf8ea2f4af73caba6eb2858cd588c8588f2478325872756104b89d2644c4a90af03d8a12bc5508b09d61cb18bf95e5299215e0f2324a55a50d0579692c42625497a324654b484d9921e4a53c54d09f14a2ea2e22324caca34e5ac69d571328e9721cf09d95ebfaca2d2574264b955d3704596207e91e5895e2641621eca68996ac11e5887b1f22657f2d2758499691322d262c116bf96b2ae498991cc4ea3a099474b9584c1)
(br 165
(br 121
(k 8 13 0x4e9a50ef5dcb2b4a4d5bd1a72c2a8b16182274a8b061712f25948b63c2ee615a70baa1ac184d4469e20d62b25d48b2758b73c4f05657f22c15a1836955d1ecb507b3ac3ae6fd8b31e5fd6908a98f24a4987318f22cb105a50d1022d4930e631660c6257931e4592a5786346c8e617d69c585892e2d396574c5f45e50d2c2c198f08893e2057913a324c48ae0f216a3f51111a318776cc8b0a88f12ca0715241894749d2658d2442e4a481c5b3312b0a922e51d2d45f4544b294a1328e8b93f413e5c9611353c4d91ac5b4b289287308f1adcf3ad87065d594749a865cbfa6a7885dcb8a6232eaca1a06249d475872fe63d6109d0c398f10c6b2e557)
(k 9 14 0x22c4d98f474474730ac9694945fc5d5692b422cba8e14450d13126a494609e20ba1e4b905796a18c1e4708a90be9694745c9822d85789f09f2d28e852892b0669c750549fa169565252f422a889c24581fa3a96204e2e49908a9352b460c5c8994947e9261492b416d60d592ca928fd1aceb23c63cb38c7b160c4972929610c49fab1b9e23a4447eb760b92c230ebe97a60cc48c185cb56b8a627e8b0959064ac2c19690ac97d5a4365612f5251590fd60cb88e11592c24d83f46311d14ab88e122d115fc15d6242a25d50d172ac85648e8c917a5cac29285c870870ac24348b0a89752a46c93688b4e1261cc3187e92534e4d87085e8e1434384c7ac24582a4b90bd2fe24a5c9d630e1652fae5b2e63c9b09b22d7505650d2c24c8478fd172b88e11e4292ba9612ba15d2e49908f1e21265cae260aae298de898aea1a726404323c0f9721e57102e5572d28eac2608594b93120d39725f49719755d3115d2a20b969cabafa2e22f561474fd05f48f3045fcbb8a8b1eb885a97d384364435cf60c2ea5b5cf1c22e88e8a51c24aa2211e1b211e2e4c10528f22e4971892a2565a72642c25458f045ad2545972f414a4786256d4fc15d2d46cab215e365615fd834947b))
(br 172
(k 9 13 0x2d2544c98c48274e1116ae97515105a9c2aeb2ae7832a3c9d65fcc5a9a5d4b58534f110d455935a4c99262f4588e796962437673d930b139ee1a9a0ebb8675aeaae832675aeaa895e1a332e8a8b496a17f4dcd908696a364b087966465d7504298964ccbaa2312312e099503f0f25c8d19c35fccb93aab8157274b08e68e8b90574aba6e2e5350b58f32e4b0a3a498a691514d2fa574eb0ab95d23c2fa8c93a8e8ab9724c855d7534a63429a326788b955d352d216b2ae5c8a893a8e91529411eae93f0f129aab9692c4c105a88a9b29f8b583850d23a6caa218b1b29b85c47996a29a6ca1ab485a4a8a3a5348a8a69612fa2748a91d1512ea8692a2c557444057aea9baa211e15e798c198b326324af4ec192b29833ccb510d26e2e4d909708117a234af3ad5d16b32607917a5f4b9193312868c98c59993126857f4dcaf0c117f43464ccb91e4bad20d09756ccccafe5acbb8ba8b49992eabeb2e2fa2ba4e8ae8d96642fe4785293a1325c9825459355d25)
(br 88
(k 8 16 0xbe9650b48b495e9d8a50fd1e25ca4a1fa1fa3055d01e647afac49935a5310c5870b0eb48b49870c99875a48f5843f46a5154343ac5a4af3c54d03f58731aa694905c8b09891894654d3f5630c10b94942325c857931232bf9fa091182a685e5312327e92523c244758c11252925785348d172495873cd5d60c2e42fea69fa44429a7e9115b4af1360b195e26cfd4c43acb4ac2294304b481363487514aa69fa15e5a5253c40b89651e4af17a264fd2e4530b50535693c4a50a69315a4eb04c4bd1327e972ab81193f48b3c40a22d88b30444486887a9a2f41835f5312320791d40491a5690f241a9a7e95e03195e1e4fd2e45347888c9353044c45fc54969534fd3ac8f02e55d13129a495692bc5241827e8b5574494a6ad2c38304a51d62e5573cd75)
(k 9 15 0xeb14a1b932a5c452a1a988378789692144643ada55854d0b4ac23c42a2574b0a3a5c98214a1712d252a9a1692c2a6a2a05cae2594a51328c8ab9752d2132a685c9da9882aecaafa5a473cb195730eb08b089d8c78c63d9728e9fa2ba3263065958b544306ae8c196b544b485ad5173c1925955d0e11f2a888695d5a5932bc29a29ac1aba29ab495161c5743c531193535573cc654b28c5ae21a5192a8b0619755cb095d0c5987685694ec4646c95d06cabab08b090d5a54d494264648889b22d44b8f10f30fd17d21aa68b49e64987c97a5785e81e49917a5a54d099304060aca3e9952642144e8d92f52505e88126c0a61bc9b61ce79573cceb08c969304464fd0579fa0e6264d90f316923cc14dc4d47e8ed3c4a514d0d392e1691327e8c16341975a4aeb0e7988893abe8624bc969534ca951326b49752ca1fa5d54d44429ab48ca91d14ac495149429a595570af30eb48c38b495eae9e68683053124a78819245aae29a6c8b51111823f4116c99873ccaf12232634e239cf3ac2ba2bca8b8658c3055730e8eac2b384353105796a3642c2a68a6a3a60817ab0a9a17d444189435a9535313f56311d1930e123ae78a495e26247426464a1ac39e6232119584bca3a7e843478b12119534be8c9585255742ca928868c4a6ea6860a929f88e8529a932a4752508eb565f413247b2a7e84644c97d3f4878d94455160c95))))))
(br 100
(br 92
(k 8 13 0x2b4136234ad13292935090862c4187e3c8b22ea5b54b13b16112f62c62c3f20c4c975434555941510f2b8a9617a97a6a1065845894b25e929fa056a4a4d4f106b11d5842ce35aa2284484b389797f43459c484b3ac232aca17521c97a6a1692a20d620d6159c5892f494fd2bc2c226d251251322b45e49aaba23a4d4928b08f359d5155c908798a1136294c282852f296296b3a4a2e229630662567495610c98f32bc1ecab8f352c62cbca5e9a9fa4e8a5843a1a2ae9884382da5e4984d498aae10e59d2509b1c2888f603c8c65e443857a1a2983589d1355e42da2992f4349b2ce12118c9d8b2818d75494574574b1ac25a51d59c09d5d4a5a6abc8f67e85e4a59574d42bd253ccb5)
(br 134
(k 9 16 0x16512a29a614e116530a5d5312a45784389b1c24d40a91954d5315d45889aa96ab821c62c9715e61d6913a3649b624708604b52ea12e61c709b29aa5e5686c8b50f11690f65a8c49b28e85b4f122a52826a26c7b43c2ba3d9692d4af49426253430a9794b2ea32a384a692ab49521361363885789789510e4d8f65a8654e1365110564c09795349a9752741161f95214a26a5796a1162bc2bc5aada3846247084395e54ad2798908c39112fe2dac19895d42bac09792da8aa9a504b282bac194d2cab38b117f485610326a6a5eb495d0d5aea1a95c55d1852d25d54d2ca90a8e1e661c1937ac6e9cf1ec798c396321d671752c61ac60cb396373c1161acc38a6bfa42ca95e05c49b4bca5ad217959c594caac65a41e2b69652d2a5a822e20eeb1825c4e8f15c4b2a969a82d24b8bc93a2bd2f13f30e58cb4acea6817122d872c612ec0b9e18725c4e9363162bd65484a51691692f22954d13552c2c62bc26d695340eeb18af4d52f384fd)
(k 9 14 0x4c8278973f43842b49717129ac39162bc2b49b0a51c222c4d860a4206a26a5348b1360b2528e12825348b1362e859c87242ca9fa1f88a84d4a51366c8a68b89950a515e65567544312a897152cfd3cc4d49289a9e60f3162484af1c21872d44ba3a7e82f417a298f33f46e95e30e25cb58265211692d52f4747309094b3f4484928d94bc3f4f327413aae94d10f0655475d4484b52ca7e827e5a4a8b2a7e8b5494af0b4aae304908b50af18332a3c95e3d83d96b2ae61c8b15760cb595734e5a8bd1ccfd17532a4845a82a2578f655cfd2751d59c1c26c8ae96a16717a5fc2f49d2bcfd1da12f55c5a8ab8ab98759cfd475795840fd5d426aba969534c10fd2420fd21c908f64bcaf0af3842c6574b48c990b0a89593645a87ea42e794a2785743f5695dc3f4b48aea42bf87e9694bcaf0fd4fd8b1151fa1fa1fa9a94d2940a69368aa5e564baaae0fd2953f1150c4b264bcfd2bd794dc0a58972f43eaea2962c579058916b3a821fa654a682e26548b3f4a6ace92834eeb9fa097ae25d44b9953f55121e1f5350b3ada03d8f321d9516d14a655695d4534b08caace908574fd1896f4a69672da1691513f5676552507eaea564a592f1e69a95e26a26c22c929511871ac531211751594fc8b5ac20c58cb484c9515849730e978ab8584fd494528b58a69614bc8b59c0abac29795a17a10e2956714d4bcfd5e51d0578c12f42ceab8ab98226a2a25685e8a512a614994bd1d0ab95a304ed4c4f1)))
(br 104
(k 9 15 0x242b696514b2a24840b292297aa25757d0b52ae4bc909e28e8ae83054b25ebe8ad4542ba4e8f10c095d565190aeab2858564c115e2d25c4ca9e2183326ac8f316552cb9545250aea32608b515e9282d55d4742a5150ac982232ae8aea2a4e82a2528ae96a2a22d490ada2ba544ad474342ae9691691893325a48d5445a4ae8b48d911d13a63d511ad192169297229a4742ca3b52522a2bc5c8c1484ab98d4755115d23a454e10b924a2ae8ea16b08a683cca50f3182584b54742e42bc5c8ca91aa88a6a32929e2b3824aae9693bca88a8b9e15159c2a28e92552d87058490aa211c8b10610629a44479b6a374544ac94b4945912118727e8e84849d4542a2578d908d27e52ca893a15e78818c4daa242cb94946b0fc3b452c58461d6926c2f4365ad1daa8a4a1b2165365510c14851d0af29a2a2b08a89812fa5c4a693a8aa5e2a24845445a89704852f54470b0e8e82d297aa23851515d0a523a5a4274af17a2ce4bc799612965caa29291ec58594b6a425348884e98d1211b2b286c8b1a426342e557294574978565573cc2c23cc4daba8896a8e8568534af15129a529820af17a2b42fa57ad2a88b6a9a11d5447094d5852f455791512d215ea694b1620cba96535570b294d59ca5b0e09d2caac94b544f3011e85aba5a85aad236511055d4b05655d2d25c8ac9892d45891ab68b4857aba858504b92d215e4384289d11a10a364bd56460cac869d412ca5648f1e6a5aa292858cb51b215eb485aa421692d41729091526d6d043b122e4a68b1043ad2484af2a4454e14bd0d)
(k 9 19 0x62c869312a44c82b275a2a16252ca915926a574b53cc568c195d07759c2647593a15e2ea26aac8f32424bd8b4dc989826e83889b1fa4bc1161cd4b2ba7982ea9a9d61f422a1fa4eb1620ce158424a3f53f0fd12155d794dc2ea534caa621712c2c38a6a627982c6978c397552d3529a2ea11629a428954c42d22ce30a822969a94d1aca53f46545449b1791ec2a24d4971672d2c39161351833f54b175183544b38a8b0e18d30e5d55155d2f1ac90a3a7884d57511d52ca688e84a94b4d52514b1c27e82a96316915a458594bc9754d51d1c297a1a23a05e90a4da4a38455cf303d97a1fa1fac29c22a22f25444e8e62ae3d9e604d8e1475110c59369284e84e88109d12e3d97a1a5214e13f426aab84e87e93e26a77b0e798d6a582ea2b54b3cc31eb39792b25d456aae61cf30c5aa238415d2d4e159d114741c2889354344d48ca4a0f618526a4987b38455c1ad873cc294408730b88e12948308e91a23a708f6b39fa3c92104748692526a3d89313613523a798ca99115124a4d44eb2e5e8e6ab88e92511d08111a7e90d24a4d8930c58989252145690d26c5b09a97a0ef13a79a3a4347361c0854d44d45684693a8e84e9fab8821a1ec8524a4e97a4ba5e5c8a8822d7f4d4474fd09a9193ac4cac2050ae20790988f2b8aea5751124a7e82967e89795a52a6a01f93b2944f9fa8e97206e8bd5642952f4d48c85285345e5352952f3f537304d9))))
(br 98
(br 53
(br 151
(k 9 14 0x17acfab21355e4b89591831616ac793ac7e8595bf31e61c2b2bc9892ea59409d4d48e96ab8b562c252498b06a582f53524a1592da4e8ad1613125e4d2a3a2f460cac86a9613845eb1a0ea2f460afa4882b45e8568bd6ad3505e95a8a8324ad03d9925ea4a7581aa445932e26ac5eaf22e435a6145eb060a5172c5ae2649faa885245c8f960cb59a313728ecf8ca89d3422923e58370c3245c85e479192b29610d2b16ac8f96ac474b68b69612e4c48d58b096d214584d52ca6483554d525870c3aca5b418d30e6ad1d584324c4acac182e56d312b8a961922f4b68649953122e4fd064ac28eaa290862c9306f534474869c20a6a6e4289331623837ea68bd1c2cf8a680fc8f1592a271d3751c36aa8b7ec982a25eb7ea59366ac1c35fcbe9896fc0fd70ca6b7ec584ddd303706ab1a2fa6d55115c262be8f121af3b7e29a2f45f49b9361594347890a2c54764c624df86256105ea426ecb094d70d87053470a1adf9370c4a6ee5afe24a5341a5564bd3121fa4298d4dc4345eb4aca94d2e2ebb161e2354326495a518b6250d0e131223a635515842a2ca8e11255353763dab18c6fc1fa485473563a88e9590c7b26df8b0987316d583566a8851bc928ea408a512115165411d584869371ec30e63d25242b283257f326ac8568b089721447848492b1e3db2ad58585151954841676556121a8ea8e5e816a59d614748688e90d2da23a435ab454e16cd69)
(br 181
(k 7 10 0xc198d1fa5259f35e5dc5e54d75cbba161795358343c534c1a42306564b38c18d518248ab216131ac1a4259dc3063559242df87e91524ac1b9ea882b2c58f16fc24a5c8f160c23a608ad14d3f50b4fc384be87e88eab21aa3f5216fc67c5f447492ab229a90b7e778534c11fa17f3166aa9a385590bf98b5345ea42e187055916232a909aaa68fd0d54959f42d69)
(br 191
(k 9 14 0xb0972182bc949574494222a49251aac19351251fa354aeb2a1aa1aa3c89b8a49aa60a9aba83c49ba9a5c5193121375c5251aa384868f13f4608a49aa2325248f5355d0929313f41faa686494d494f126e24a28e6ad4d3545345c4a69fa24a5e91eb48a69490c49fa35492abac188694924a15d0da9290d1312327eae21821923c5794349b9fa1492325a46d1693f4d55343f4bd10f0a6ad243c7e8c62624d4b51834948f5d4b103c9251b43c4634608be853470b9acf85e8be8a13845f485935535c3244d50d597d5c4c18be8911d6a6a4aae83c54d11516a88a7e1e219f684a3b266ad4d1c24ec1c46485f4e1a8e6ad4d454d5086ae25b44dc869ab5351117117d4ec342859bf18b6ad4d495695643128e81c22f5592fa8a8624d29228e8bc8ae9c29a9aa16d1790b527559454868b697d2d28ea222b22da6956919234a324b082d4c9565834954b0a683988f475610a6b0e5d43422166ad875345eaca14d13a2f5755643128e8bd0d098742c35a63cc49a168d4737e31e72dab535690ac8ac91d142a4b060acb86624f13c23520faa4b4aca8284e6ab2324705690dfa92325a509d30e525895355d3542e22f4caaf215d51d1917162432aa398302e4b1192ae8a5262b883c886983187354c9535a918914d6ac535cd14d70c535696fc2c23125356d11e3adab14761d3b3f521)
(k 9 16 0xb080d9afa929aacfad224a5853f2ea0c4b1eb0822a5a9695c51117d4954b14d23a2ba2faba9693545d45dd6944408570d832ee2eeb497529692ab2169177306b082858314d31ed599f2ceba9aa1aa3565d5830b0a6ebb9fa908ba8356ca9895842f44ddab5d52111152c1aaba8baaba1890c90a15645c9495d4b09aa09d8a1574a89927ea422225854b60c52c2ba5d4d567c584312a69615758359dcf06ad210b8b5656d4b63c1fa92868a9a29a4955d05c59f42cd5aea0369ab17aa6ad254437e67cd5a4aaeab2024cd5ad2a69aa2e2534c49fa9085ea96c5863cae9512965d5b359c2ea485472962222b29281e4d521ab282b2a5a222969292129ab681a43c86135492844492ab2222354b917a8682c54d17a32a6a9253c57507e8bd6e42426a8b13c4484b55858305caba52c60ca587e8bd4856505c82d5255655d05c9fa9094b5c429a6347e8bd654b88d4a9aebb562e25345ea1629a15d1fa5887c97a318eb94d0fc24a5a926c1aeac5829ac5b7e51c2b2ae95160d6773c1952d23ca4243c24cc104a9212b22c55d12106359c58ad2a68b490f4443062d25d567296306908f63084749311d3f42fa5d4b2a9616756452c589872ce49ad28896add91e2ee534a88a896160c0c95348caba1faa88a69c12eeb4a8e11e29a29a2f5690fd545470c6875ac231a3ad655441aa624b90c15e4a4abac187e8d529a08f4947e8d50fd2f41e54d6ac3c45ea8e2a21aaae8a4ac2c1aea4a83c53f0a69821726a88c8c4931232a69faae87e83827e8bd22aa692535478ad222a5345e84a8e517a2ca0c6a69fab486a8bd13129a7e89d9834955d23cb111d1372c23c54d0e09a5244d58308b95d4115784ba9ab535692a26a823ad29c34fc5b4beaa20e14349b94d5a5110a6983574a8837ed09ab5346fd3b5a52556593))))
(br 74
(k 9 17 0x428534aea1a0a611d21ac194d2d29788e49811a3f45ab067984e9210b08a24284449284ea9a2bad61213545309d0bc9fa3e8b53cc9306091a1a416b48479175079485691691222d690ab26a87e9253c49b916778234978fd0fd24a17b061cc29a588a50788750d258850869295830f114a1754841fac49b35a40e6ac87d0ea1e68c869574b10f90fd2428c8692f5470a50d22f4292c18348bd5d42945ea42b185e8e10bd0ea1a431962b481d4708bd5fd5d42c8b0708f21cc10215d20460ab2248a59692427c89a8851025c8c626a594b094d2321e4469695347998311c2bac68be94d15463018cb50ae8c6535215647e8c182888d5358d0ac09243cbea9a858fa2ba1aac688e95d654708aea9a688545831e65345a43455120414d3945aad2545891a503cab24654d09d3cd5d4949323c0fd2e43f4d514d5ac13a428d510d13aa6a5e0b924a1bd5d1255a4f307e88a0630d23f43cb2a169304348795347d01e84918c369a2478a686885754d1f48f4dc9314d1c22ea3f49094d354584c103f4471a437629acfad2ac85ad4d31e90824a5c97a2c65acc597d0c2a6aea47a162ea67c7e8d58214ddad2c9a5e14d17ac3861d693cc7e8e606d2eaae82e55d2a27e825861c3f31ed98cfa1631e25ec396718d6906ec6361c6ed8f4848f51c8314729a1e22e58305e8e63c57f14d17a978498928788a6c1840827493102888498ba9692ba408bd4957f0b48ae1cc5343992626e5843997a9790a16951c5447e87895114d8312505e5cb56c90b0e30656cbc8d21222e43c87887956c9715d1a33069097551c574b49751192d27e81ccd1a8e0a2375834843f5fc2f22a223a90a92c1868cc1a42a3a5e6a85d41e2acb069f85fca6af21fa3ac5aaea32651d5906a8f11e41e25f57f13165492ab224a5c878a92c1aba22a1bc5a95b18725e29a4359f51d693cc9b)
(br 88
(k 9 16 0xb1a2215d15d5e420d89534575313f42627e9112e4169534fd3c43f44448b14d20c2d2a68b491551c4458326cd50a69252141e2239163ec3989b016ac1aea454b4a2230416360c9b121262494b914d4345c460c9b3c4fd04995b38607a1e49d92115c8b0aea9a2963f4c494d72d9f0baa9ae1ab648430e9095d15d17d4559f51c0b1a9248a2a3c47e8c4a42c19366a8a6bf856c3f490b066a8f1043d4d3545c9261727d87314d1c21713f49281aacf8e6a6a1656c835ac30629a49a421634345c85e4a4911172c188a8b4a42a39aa4d831290b0e4dc1fa494b4b161aa5a49ba9a499069782925a48b24a6a8b914d02e457574b492229a0f160d3f06d33e2c24683f4d515b3c57f172ae867da307924c67d5b5a453092b0626229a928b957449498ad224936048a4a2e55d2ea2d23f5472b6419e633e51c9080ca2184f1f468a1605248c8864845517929a484531d4574b490b2b616951c531a48b0468242cfa8e29a485835745326c11a5a8fd2421fa4842f07e9215746cd6951c11a5fd5d0494a68a2bf96b5a50b1cc22c2ea3f47526c29a59422d754840692441d52122c564b557422c39845b4622a3f5b3136b4a8e0d22e4484d106926c29a2f47e8aa18210d1facfa9a2f4708d245a162585748896a3f4222434b521e3f48b1153ac2e52109116a3ac9b85e14d2ca1596ac5caea908a68f30c997f4645c9faae82bad994d61cc789797f6ac59d935a5470fd1832c652cddafe3cd5b07e92560cdd86655d26e2ba5a45749aac6eb9bb5fd0b18c2d248452c7e92103c9fa1d43e95b5a5c509092560d0f18713b64cbf867d7f56c5243487960d5d22c0ca234630908aa244548fd2d2444468fa0a2348494789212347e8cf8bf9a317f67d5b0b960d5d1d49b15c0c621e8a8585710b4acea6a423f47d08d21e0f27ea4a14918c234ae8978ae969494631fab88a49e6384b524c8f)
(br 60
(k 9 16 0x1612a20a4a3abfb066a87c864afe92845492b0602f1723d8730eb0da5a4932b6479e61aa11e928479e629a07b0f15e55d2a247b060fd07c96564c5a54d3cc53478ac247a8eb38234b908d26a4756105f59f574b4a9a17f5742fa306bfaba4d95109da2a0d297d5355d29648b3e13b5fcb581366e57d10ac996b1a52166ad8b10b057468936e1a8e6ad7f535693543ac574a597567c5743554d23a435690b494b67ca8ab633e2fa29a488b55742fa6a86aa9a1932fed994d435692a2a383555d23a2d4a682d47b05a8f62c25d4869164091e06a9222d55d27e5449b60cf30bf8f30f35d54b18316d3ad510799023064d85fcc1a1624c5f4c1922cf8c193b1833ccb557419321a6ad4d24c1a562cbea9a6550b17d56d694955902d2478b95851d047ac215930639a9a468a508e91e5d42bab28c3a8ebf88ead618c23c524acaea07b5d5bb11d2c2564b284084e8dd70d9523aa49595757f2d6c18bb98318323cbf96b4ec2ba26d8316761442c60cef5ac1632ead098722c5d47b1a507b42cc1936bf860d6114735617f30a5d5b942c8c8ea2344991ea69aa3060c9654b8aea306a68528931023bc41b7632a30e8e94d23c04790232452a8e42c354409632bac191618c14430e6488114d67d470ae9923558326c1444088b11e06514c9b88f1d4935fc534859511632a21bc3988b60d6b3f5211510811512ea52c1faa897508e972a5b663d91e18c39811d752a25a458cd58545690b49aa3f49a8c39695c42d22489d24aa6b56c590610224a3f47529a13529a758fd2422391e17d5342d24848a9511645502c873494811514c49b24c564b086950d0d55946541aacab66b08d28cab66baa4215909b0b93cdc164c5642eaac9e623a70b66b48c393732617d0e6c399326c564468e11953068e8fd23d5151d2f)
(k 9 13 0x60c4eac209a95a49a6ea885d5371630a89696ad8b24c831473561e63562447eaa258ca5bd61512c661c3e443296c1826e4696a2b2434a69a23125d45a58f30493151161042a1a4dd935a54718c8f07e9355444944c56314d45424a758fd54429ab49511225a5152a224a7e90216a5a4a88989253f4730b4aa21028a91a498ac8c9ad21fa3268aaa2a39360c62a27c9352d4a68a90a92b28a892aa23f422aac85358b2d664c535ab4956924c1028a9510f111a4958315c17a29446842961454434bea62b488a8fd5454723c410594aeac22e48d14a0bf97957460cbaa9a3d82eaa6a32478a69752c2c197765447858cd11925657f1724d9aa1ab5dcb386547d9922e5831690bd3edbb0930de1cc45ad60a53c424c378bd3ec2f41f4c909db0e6a936bf8409710d5a8e458528b897a548b923cfd0c189343460c534b4926238a68ac97a3e4564b09792a22e4d50bd1aa324fd26c2040c65a4bd14a548b91f247a5e07314d2b24688e9f2b0812623ca546460cb18832d6649fa0d5aee2b22ea5ac7d142c18f60935343d90611a0d1116284b5a9a8c98323cd501f267c851024988e06abae4ddab28e41830e5a54d524474f923d2f13d21)))))
(br 100
(br 151
(k 8 12 0x3ec7b0e61fa2d49b10d175136c495124c3548a8434a1165484fd1c224218726c4dc6a9427eaa23584d44d49d62c5449aa6e7c8928b68e12d4474868d548416a4d89aaa221ab4886a42358c089a94d24a758a6ad221a3552124d610b89fa08b0f629a9b8868d50a69fa6253726d930c79873f49b504b08548509fa5248a9e6086b6a4d88a8d620ce16cd6909b1692ce1672e5653f5210355cf60cc385e53764c41858445873106b39311e41c28e8b89750c297561d7902e5cf64d673f46b54547)
(k 9 17 0xa109d94d14d26a87aba544042936a696b6556935413a4350f0eb544454608b55a410a2649d10b2d487aba928584d51151aa88925060d8b4948e8c1ada45415d17ac5a4a778e126abfa960fd5dc3f4ef05a82e4fd1dee1aba0e115d3f46b4fcb1b0616918c77ab607e9252e41ec3f46b3c46e96160c1fa5cab6b589294d08a94d5a477cd79faba80ad4947e8c609ab2a2a4fd33e5653714c9307892522a5a835a1e2c23c4585370584ad1ac8b1267eb06c98c59611067990e07e97249860ca89fa2e4569f60f63cc474b915a0fd3ed6124a7785447996b6fc172ae9c22a4585510b915a7e8f622c1faae8932a27d8ae86553f3f4585511ad8307eaba5a43f551151106798b48b495d3f43548e8dd0ad1062e4fd5459351d670b385b5835fc3bcf35854b0b49511150dd43c5d4b5ad2ca837486aeab09aa21a57525021a4e96a5a49b15d21a5c8dd3cd591e4434a384987e87ea6ec1ac60eb534306306d59fab08302a69fa4445ca8eae86a8535471727ead221a07326c869fa09a9727e8534ae8fd1ac50a4a428c111118216a6a8a6821a355a95355d2c629a4949d9835841e24354d51cfd14d7f03456d2d4b483c54d13f2c6a08b90a11f626a5cb5e2c65a5613f56b0d50b924c574b49472b64184348a96a0c0a9a4955d02b92560d3f3f42d48aad24d9e65883756102349b60cb39691192163bc2849b5d459c86ac207795162c930509dec190b5ac30a574baa8e2ba274c3b2a2ba2cab082c661d4d2ca574930a69dec190b6558b03db2a86afe6a82ea0d4ac25c8d6285ab5dcd18a697759c2eaa895d2da1812da86a9a0893742ba9d95126c1f47d972b0b06177306b0859c7dac25c84481471262aac2ca8c1a9a3e9ba32a5d4a6942dd860c859423740d6545832e56b0355ab306a69650352b197560d4d0b90eb26cc3acaca860d4d2ea5942eac181cc4997229a44b567d90d58426eae830e6e9161ad0d51d7f3f521))
(br 104
(br 151
(k 8 12 0x14d3945a459521434484a5a3a10d5a44752126c141167534e523a4557d2c2122093505690c1b4a5a5214342d25a8869794541622f48f4849b5b57d13a654928bd1ba11e2da6957947424a478b0ace0711ac584bea8e45b8616d3942ca5c58b2da2c2b3a4a0ad3e44c8bd454eb0654b895a5f46a8be97a8a82f58b18f5b5255a409509517ac88dd58411e26d953551d4855102d2564419aab69ca169169106a09ca8691d16d03758b2f23ad952d2a882cea386b5a54d454e1)
(k 9 18 0xb19ca4541cabc83948f5a43c519023c9524ca959c5643c51d22a4841212962d5654740c891e8e97d544b6a2ab082a478ace5a4ac823c9517a90a9a6085a4574c694b475592922ba149454aeb161835745651d5e42bacaa1a9083954118311d255512d22ca4744753f2d2ac85451d2ca90ad60bd52c4a862d691325fcaca1a59d4b1832fe2e4b48b48b959cac8f21672961791a58d4749524458810d23d4b12aa894143c1693854b1591e4574b69625a8bf9830c6af2778ca91d2ca2d286a1630621a1916551d042d95474868f22e4b491e1bab5aa290ac22ba45435e588ae92ac681e5670d2abaac9220851e48c851cc10913561e50d12aac88a962b4823cbfaca0c4b1649ac65ac6556918b2d616930ebf9830e78cec596b1ac1a95a4b5b16418c88458e090d5fd5d03eafe1b51d58b3124356923d0b0932d65fcef0b498930647842c498cab6a3758b5fc9b4854d3541492b26aaba2da136a69ca29226ea6a2a12a2c4474b59de30617d5755942c0952e55d04787b575492b27096a0955748685359514d43410211e60c95162ae94b5f4e50952da8a9d60162beaba5b5493946e91543c2ba56456595167534e514d1c28a85345aab252d0d5a51114d0790872455d2a2126a5826c672c41aaae97d13a5dca88ac8589593bc5a50b15964c672960d29915758304e962564a59de14d302aca3242d7f1511625656b1ac5440259365aad25888e8bd052a9a2f569162060c915345e85a962bf80792458326ca8b26ae8a682d50b23213221c5e922ae95162d5909d11d3c4be859583165306a8b16a591e1620b52c58902445a8a55a55942c3725a5930c791ea5aa28682f4cab7e64c3863acc6b265ac6948f60c2d611e5ac6b6fd1959d25))
(br 106
(br 92
(k 8 13 0x2ea3f43f55108f09909924cfd1592a286a420b696a2a22a247a4a3d88689b1c242d1d2425a88c951216928ea10b1c2418878709352d43bc8c90b4847b18421a1f4b38c61de09086a778c6c1824aa89195a45a8fd3cc2ba5a8fd384931e421648418ca392112142c6120c264928728fd2a24850d26c4847e843ce5242132544fd17c23cc124c9509da6a09b50457426d69494e51fa13290962034a4da4a72a963f45642f4ac8e14d46249aa4aae816a4d8e150442caca3a2964bc1caac96746485a4ab48ba96b16b24487817a56485a3ab490f1846545e86552f29656463c9b90b60c914941fa4bdd512f2f242d872655115115117527659ca88a89672762f587594fd10b2b22d6a8a3a1951835fcb09de32a264c18bd3f55d4846b)
(k 9 15 0x24a60c911e60fa147306c98a3afe458f35e408c8fa1854d2a2c59ba23c51c8781e47b0a695112f5a490a8e418ea2ba07d56490a760fa43c908a89213f58310f15926a3f55d0ae98930ebfa421226ac35a564d0b865f5475a54d1aca10524b49c216d26a5d5494bc4d43590b1e4ad09a8fa6e851c9a8f209796d2422f8a391e3c97924242d5d2d61c24ed692feae9672d264c1c2b4a5ec385655d0e152cc997f25ebc98f216b4ada3584ec7095d12f61c4eca3ada3588685a43ca827e91e589161591213f49a8574baab259c8f1e44d45649a8c624285818c26a31a923c865463276ac93a070abaac818d7f52c38485ad2b68d63d9422fe2425252f0990995fcb48bfa962d2978d61351c2a484857f264b11410b09475fd7911d26a655490bc90d0f3705472b642d691e41ac3e84792f1e62c85747b25e0b115d4848f25e2ca922762421e6ae9755643cc4d49d8e15fc888ac975242caaf23c93a05e54b524326489952d24ec5a4e15646b17921a5a415d7047296956459060c8f1e64bdc12f2a4962183704574baab25a413b244a3afe5a4caaf23cada4d96a1361675454704c95926d2101f42c936b491903495920c908c2048936ac9192749506e90623c4848c9591193160914d490af2bf850447af2728ba92533e5e422c3e96d16a19f5043f5195e54712507d0a6b3e47afe85ad24d96218b5a4092b16b487ec996b1510d215124569232568a88d09872a23942964bc9124234af20bcafe0f12fabf925574912a248559121464242c7834b1630e52c1a58b4bc1224592116a1876cc242a394d70ca5af238642cc3b16bf82d42c4a89755e45450d51d935a49b1acbd))
(k 5 7 0x54aea2a4a89e62650d1591eca68a89269b883304dd))))))))))))
(vacT 167))
(vacT 115))))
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
(vacF 100)
(brp 112
(vacF 112)
(brp 124
(vacF 124)
(brp 118
(vacF 118)
(brp 136
(vacF 136)
(brp 142
(vacF 142)
(brp 106
(vacF 106)
(brp 103
(brp 120
(up
(br 154
(br 134
(br 177
(k 8 13 0xa698626232a494b597230daf0d08bf1324e4c304192e5ab4e2bd7b16a424c4942c69ee182182528c329cab08f0ab0b920cc16bcc753c9e85285acd08b52a4664635a92653114f125312d39772e54313931a3121b56bcc4a9e614b918d30a6250955d7d1590b918153d1f0c08c098ea78a7a12d08ab8655595fc1b5304c753d3957c6347b85c94e0b52d45888d4257d2b230d9d0695890b5664990a51772bd5918931a664b950c05eb1a478d28d09af634995f4624634990d4b126bc855c54f04198e087171295a729c06357d4c5a725c1724185594e63932c58588bd18b25c31cbb95643c1962657718e61ac2a08505310c494550492972356685090a29a330c4e50924a14533e5d8c68b528a0b92ac85295415dc1251325c8f632a49414a50a125583745c8ee6185790917218210e2e4996fc8331c0c114ac0b462e29286042958d20d0955d73)
(k 9 15 0x2f40cb9325ab2a19762465cbb9327d8c49d15ac875d4a6aae1722823888705cd95535751752ee19f16a4384394d2ee5781462d48765ca697730d73087197045b3e6348730d6b4e42645d48719916a2d62ea3c90e5caaeac8d59930af186bd8538c70638cf90ebe9721995041ee5eda918d18e5dd995f4a55ac18a304c19ab30d610c72ee30416a635972bc1995f4ba90e5c836accab209966467ccc982be94aaf831a7b8c4b3210e664b88625775d4b95f55753c0634a13dc304c72eebe814a284c1684d497719718e684bbaeaafa9e14229e12cb11972d45dc508a70ba9855ccc698a388b58614a117eb990eac8214c9ab230a32e5cd59504a3ade0c1322ba85d4cbad62ea635736bc1974e57d2b23aa1f632c5389e0d9ae6be8beb2e9c90ef38508a71252723a8b99712fa5dc810cb03eb1a9c8832f4322418da9713045194a1592fa6042f8a52d4628e22ee2bed98609772be1064e5915ac4c4c29912ee30418225ccb1464e4bd0c12957321dd116b052ae2bb8284acad65dcb890e17153cc2833ed7ad6439775f5bb55d0905c45caeaab85bcaf05ccb5a7258b7ab08ba8322cbae6deab21612de565413022ee578a51861772bd612aece98d302b9867cd5ae20cab225c50955c5acb786acb7932b9ab21732de57ac243bce0a3294bb94f1090ba16b5d53921c2e6ab85d430c848a5674c2ae61732d541564717441092657130205cc792645a95eb0852aaed28364fb29e2c2564c353545))
(br 135
(br 177
(k 8 14 0x15620c6184945a8d6bf8929411dc0b630c3586298b68441b3e0a6b72bd8b55fca705a8bd5046046283e94d2952571c1622d45ea8215620c09eafe498d620cb9494514528302c68a550ca2b460359721722a45e996d78cea7a2e4b514a2f49897ea0830458b5e5fc17150daf2e45f86585a8c5172d78bf3ad2525c02f43e90a52a829882e6c4a9a2a22e6a6b2a0bd6742c45eb16a09ea14a1312344c53d2145e8990f627ad09720b517a5c8a0a624394ed385c465986062b1261a9a514b5959282bb8624c0b1a27a2f62d46594eca8284f518a62c31a2d4b90a73d58119d1812e2c694a9285f80d6bd94e21c2f653982c58cb30c62c0b562d8d33a539af5ad57)
(br 172
(k 8 13 0x41c12222d0757c18b41c875bc5ccc58bf2f665d57061af664cc5864487061b2e62cce8e99cb356c89eab78a68d38aba9a2725bcf567455c535754c41ba2f5a513d3d58b5cca715f26234e5bcaf872aae4396a1826740a5734ce8e221cb50993944e45a8c11ca2ae9894305796a54429c658a13959d23416ac59910e52ea13241d8b2ee30d9d09114a2725ed452725ec5a8e2578ab93930d971310c314e15721c5789cb4a4c90762d513745446442eae68af116e7975635392a2c58608c58c5b1a10ec8aa25d5312865ead61622e462ca181965aaee5459d234316b7a7a0baade989430b7951272e585f9862725d4a8ad6c597aa0822ca704395e5d58d27a14a2a22bcba857977695971755acbd08d0c69975d4a897a0294971c4438a730c5a8685772bcdd264fb)
(k 9 14 0x791970f251986199264c4828cc3524e51810a10a762cc3305570d390762cab8ce82e59530c1123659d029489172838a099532e364a76f58b5bd510a8b52364332b89491075445c8d95c4a89497545c5a10c6951172caa726182f6ceae26154157c182ab9390dd5246446f483861b5eca83666dcc732ede83748917283b16a8ad6149394294c519d17533acb86197555c2e5510b90a515e2e483272c69611f40af4e4c516a2c255ca890e33a584abb4a15130c5249cad67a91a2ea2eacb9570b796b2ee439a50b8977306b996b2bd611710c35bc2a44c8cb09920d6b544dd061952a6a8a06f57d1f5751751821ca16a3057d2346eade19762c14e5d57d1892ea2642f45c90eca9860ed97b5f4c88448d93d59706297d235070c518b18620c4397a2fe6e98eb5aa25345dc0b95d5892ee7d8b98a68d08bd31a65d752dec48508fb19629a5faee618a48c586589930d5113d31acc8d28a4a9a1c3534c31721723223125a93243aeaca854437621db96348d0c4899544264b7aea6e84384f8c6b1610e2a45cb22a897ab5aae988065cc5654cb57c970cbabebb8928b50bd0c59863ec92ba20fa3125eb4a535750d19463169282de988bd9f65e932a882d5a3062b020b95f58b494c155ceb)))
(br 143
(k 9 15 0x58c9904788b58cc50b1a8a0628e523d39132a794a08f11628d4f1632d4eb0a91572c62c67581c5392c65796a3d43ac7a9733141632bce52645644c85c8a9292608c89a915f564a4aea097314b9a72528146a795e0cb3ac989611722aea4832ceb1721b41c4a54e4b50a7a7215128a2aeba96152414a2bd4f28a1d640a7238857cc72ae17214e9c996b198a1627aafa3e8a28564af02bd595cd452ae2e6b196a1452c4f50b1ab23d458c5acf55ccc503d59955c3524c9495142a45c8c4857a9262aa20b1142a7837a38a9e51409755d4f58cc502bc5ca9e58c52b2a514b54e57d16b16b564dd85cac617d53c22d5928a55c2aeb895958cb515116353ca29ca0afaa255d6b0c5132364116265912be5ca9e7ab1a46857d6b02a44cafa63a9e31a58429eb896158c728c49591b22c65c85f54f1f6758142548549895cc5c90e58d315d557055cb90872f6758af3ec1eaafa8258c564b08d295f1576cd8b32657c875d457d712c615209715e418630c991e15721d971ecb95f54f06bc8331c2e4578f551c2e4988f555d6b5442bc172b18f529c2e657c21cb9564544b995f3d56b17317531a5c8eb0b9ab257cf55045ecb0863ad610e3d5912c60b95acb18d99972d6cfafa1ea21c6bccf98358c970872c65f85d5770a5172beabea7a725e8565572c61892eaab828d6b544b185d55728a5449921c0aca8aa08b504385247d6957509516a1853953ca32c614f5445d4625310352a7afab19515145d45aab238932528a896b0b59712faab8b58b597153d5128cb185654517a2ac993d4264a7841d6b1321475ac538ab1325195f2c62d62d6559632be264c7544055b3e5d4bdae63ec33ecb97b18eb5ab22f629c25cb513231c51a9e9c853d7117758c14116a265972eeb9963565452bcdd)
(br 132
(br 158
(k 9 14 0x17d55cc594e2c664461855d9121c8f05d8af57ca39571a12f62b2635732fa40857caf1d432243962508af9630bf35e4c4605a155c2fa63481132a89522d62a2146ab95f0b9ad6564beb16ab8ab96b544af8be0bf55ceb16c15f2e6ceab257cb59b30a174430ab5aea394dbb66beb221935cd590a320c7d8bf5ac2d62fdaf326be86099d0a717ed38cb5cd8155c17eb79832be099146418bf04198e17eabb5e099645315ad5121c25c5057317e12edd8659d60a75ec6545ecb997550429c764989323057d69c8358cbd05f4b15242ac193644b99623265eb3a3963225cd9362d5905ca820c162c2c4c6b3aac98158c0a157c342538cc99533a50ae6ac84199512e31a6557360411a4782e65099d316418a364c0a1196b99622e460b4216b18627cb106089f604a118d1825cb5ebeaae1af2e42be4097aa89ea17e19162c10a64d73675592be51c564326ce823d9d0ce91e2fc5c932be83dc5914ebaa82b1831675ab25d45d45ad9f0c16ccc5858c2fcc111ad798b6057d05395911a4383d8a71954c44f0ac98229c3044690e1b360498ac641ae61220fa2ea7596218b5ac62c61b86dd8ca820cd9b862fc265315ac5cc6bccfad635e3adb35f46cc2841f4b17457506cd936755921d9155cb5)
(br 94
(k 9 16 0xa78e682857367559060d71142a796b2bea8832e65aae32ea88a59572a21770abb225dd971740fa635573054f20c03eaae4b9967585d48f31a0abb5ebe9591755442b255cbb9732bec5b1a3e865d592a2cea7216b564b79470a7ae25bc31d6b54418b6756b16f18b1f6c68bbb3aac8d49935c45bc30ab5ae2beaae0c599d5bd7118b18b6755952dbb062d852bea78af9732d65ec0bf62d77635591595bc15f32ed7831d6b64d4f16b2bec596f1d6a8b4a2d85dc5cd9d17b33acb85ed91635591595bc33a419732be0cebaa6c5cd04194a322c9b1ab88c6afaab87543047b9776f571050b0a5c4c89d50cb9462bcea8c2916ceab2a5825c53c6198e22c8f0c30b5afa52c8128d513d40beb2ed78bf0beb5eafa9e173674b5ab215f5056f05dd9130a6755f0cb9f62be2e6cb875adeceab2a586c571061498a966bcb9b2e142b7aea2be14e429891712be5ccbaadece85d44e4b917530ac4b2e2ea5cd6f5f45c4d78548911327d97316b2e66155f0d99736bc5d44c9893ed7d63557020d6b2e23ec9895f15f03e8f55f56b6bd4f19d10a33ab79750639575ac10a98adec4959055c63906e09b55acb7b262be5f5af1754c4346af96f1575ad9d265910abae217510a98ade57d855448718917b18ec581eec29892ea52a9618e1769c9575cc302bb8f706bc8f62d4105cb4e3dd4f2ae3122ae3acc597b1b56bc98932a8afa0975cc759a505dc7b96ac0a9619660d412ae1af2be638850725855f55705f93275aa2ce86255119d5043ae6bd4f2e618b33ad39775048304cb160d792ed395753ceb63563)
(br 190
(k 9 20 0x2ee6857555c3ad4b1390b78b114ace8c1272a4ad652c3229cabe3160b123c608a364cdd8288a514614228c498a5305af55c5b0b9847b66ab85dd4b1d62ee14ad7a72af8a28645af33a35ebbaae4e56b21c1577345128208f144a094a1573fa2ae29d9d5242bece9cd4e4811c41de4797318230228260583356d79770ccaea1455bd9d040b623565bd7523c60a62b196a14929e5458d0146a4939295d11b93520f2528a2388a29390c1262152305a15d43026857533a2e2609392945cc23c45ae211e22d392c5633145143225ad451745159d14f49431a588a79631576bcc5ae26086342c549304d898a7a85d49c8a2272408a50b984cb3a65952372157794e6a720972ec2acb58a38e21fcaf264a11492a26849c98a728ab84e55f2c62722aece92529c2be55cb19324e40c4249391f453d252e4b515713957cb18685390490e22c655d396749294218b55cb982e6d0aae5dd6329ce50af18b029461ac64b8ab94b28c8f1425880d655d8b264928af96323cb93d45445449cb722e2189544418fb5ac305570a8ad655c716ec0d7aae3dd8d0635148f16a30563171145674635893d4c5234634c0832c7d1f629c478478afb3a07d57cb5b5e9c81c93aceab3aa48615c91856e5393023889285ad974e42e4204608b11f48719d24a292504c49392947174406056f6746585f982a48d79855c5576ec0bf33ad78e4b0ab8812e478a56ad3919d505632d429c4787d0408fa17752c29453a92ce96a0abb3a5396213919d204c496a0cb67423ca524a5f8b1284e51711391895456b125182ab82ae618eb79cc482dea49511810e454589744a51c433a49429ecf9732ae60ae20a56ac1222e45091e305a14e45ec5ed8b0a56749c8cb545633146d)
(k 8 15 0x3262847557108b2e2a58b1a82322a29ea1571592c45491e1512b2a58acae6538b995f2c6163294564872c42e6ac9512be1c45ccaf90e5794272855d7115f17165c8f157047ade02cae655cb790a23d97564a72d42be3aa60573564c4855d592e23122a2604bfab25c54b03429c957754c0ab215ea2ae67a8a597358cc51752b215e29e5d8659524c8cf8a794623d573bc5dd7328257c4e46092521c5cca0ac62be5649c8519421491c45659d272df847b262ae929025a82ae929622b229e4c9827a8c50b99af1915655715f52455c2aec89592a25ccafba2352b1aea1461c45acab9630eb57c8f132ce8ac8a79492b25a8a898a9c83226657155ca8a4a528146ab9515c42e4362388c12723e8b195716b2e258c8f16329d9d0ccaae9296a15f23c524ab8ac97364455ca8abe508b7991156292b994e728564a11490aca8ac8823d2557cb10af91e5c9ea29215e524ac8479ea2a25656357cc52358d))))
(k 8 13 0x4c8b91b25342e57155c5acaf8c10afa7a5c8302a6abe5bcd95442e2ab8ba862b7a2be5d5af15f2355107a8305711af342ba9722a5575f4a6a9e16f296a885f4b90bb9712d462aea2e2534099605990a52ea2345f972be982545573ac171634f514a534312588c114a44806b69c972ee4682d5af4f4b90c29735343d53d17217226412e5cb3e6c4abafa16a3d4528cfb12162304ab9122ae2aebe97227bde3165c4ce9892ee2946bc7b977634634b11827a82d4ab30c5f814e32c9717e619520ab8c64b85dd8d2ac5f972be8be9853021813640a114a634d93d5895354b6ec162304f516a29418d2c427aab9827a8b52640dacf814ae4ae21713147d17717d55c8d63431cab855d7d08d504b54f4b920c2ee5c82e5710d78faba8c58d78b9634c73125dcb50478d5983314971772fc53c34e62c8d2864b8418a192ed78bf2e429411a4786349750cb52657d0505a7634c098929a5dd4b3ad63)))))
(br 166
(br 146
(br 82
(k 8 15 0x4f9d654829eb89a22a250c629d60af1eea19510f71672ae6283dd4f50cd995f0b6b19621913dcaba96478668bb89f2ce75818a57da12c42a4b8b1aa79821432a2a282e99a2be6acd0853b66a790a34850d7115208553c214a8971514d108f10a1a150c77a4266912b48c0858c688da2a45d18d0813347aabe04f9823dd79181186b987b8a28c89d69fad22eeaf9de0c8857b5615ec6a8ab380854fc5d0a92247ba8a3ad691913020a9704c88b499f3457d58d434a45447b94f0a92a22d2544a311ede85dcc31632a2638da2c62c65a4eb29e5448505c58d186b183dd69097106214afac6a79622526345486556718e5dceb036971634bb8634d9ad254a9e62b121023441a2a88fe16324c132509762c6559de0c698158d211a2a186887d2a4d9)
(k 9 15 0xb49890ef152618458eb15e27c1672e2a294b2ae0972a42fd2958cc32c4c51ea145045952b198a18958ca29570b38d217e58ad272808f12eb1952948a33ac058caf9574a48f394b11427a8ba2d26244a4c69512f21b9694695a494979315450b3ac6c485f9734a4a79451a429cd15a4bc98a25210f58d8906295e2c421abb9572ce54ad2729860a597911e239522f2654a13ac29c3126895e5e42ce57d292f2589ea12963455ca8af20833144786295e13f7049f0a79ca4fc2a24f94f704a15a4cd1430b4ace55cc5065431657b7a3dcc515f18b2fe619ca0c5aced58629ee66ad2a7827eb489fae26685a4b399aa18c18a5afe1ee41d8b17f1672aebca5262a8a1792e2a29ead085141428391625c54ad20cb22c5fa52b18d29bd31a2d2a78dc9790cb13e94a8a5782965089717eb186595e7598a0d1a86a282aec5ad2062b7ab49290628bf11e48b12b184a4ef514c33942c655caf8d10b10b1234e54a4bc9eabe90216917f4a4c504894e2bc314b39527280af122348a92e2b48d198b4a4c50d118a1573446295272afa1433940a736ab48d22c659d2931454416131652d691a45a4ab9674a4c530d450548af204468a30639572ce25ca91462e8b39167584f8b89123dc58cbb84fd772ae18a28444ace3dd692f2408c084f8f75a4bc8bb96739410ab395f2c65dc814a4cd0be8b1951624d10af9812c69499a2c66c8c13d493))
(br 134
(k 9 14 0x2a4bc822cd116323cc50d150c1a2b49570519622d24e4c11890d15a4a95ec17b312de8685396957d0608a95dc518c75a4c50b1b121b364ccf8428c76ac31da15a5430bbad22d258cc716722c2f65a4c098258c58cc72ad5f53c3026283ec4198a2be3e8b48a3654811632f217932aafa721063ec4b8af8c618220d893425e48532ad9831da12ad6929417d2f6e1868b2a189326418c499f326559952956951c2d2a394f0ab1267d852853cb12842646ad67214fb3746584c8a53455f05ecfb2144c84c8fb0a397a2c44ca9eba8294d1395430a50a76547d9792c45e4b98cb205750a339414e20cd10daad23454f13924236ab49f64298aac82644e4ac8a3294dd1620a72041a2b4a8e548ac8564fb29e468538538685693eca7868af242902294c5059c855a42ce214fb346ac83147d8a91a2b48df9a3565a150d452bc55c14f264ac8a95d5430c49795d429ca79415ecb1829e68d435d4b187285397a14e62af6ac95e3021f629c608a92825e57b0b198162543053af253cc52953105fad218e14a3443957d6ac21e7297568563059cb4afa24ca3aea17e528538b3a8e14e409ca0658c114a57ace10f58c15e15521159262c4ace2cebb92e08792ed38578a559ca71592ce0e553d692e6195564b48b49caa2a8e46af61ca0bcaeaca9022ee17746cc086d2424b86098e528be8694a530a2a4c72eeb180e24c8a10daaee31cbd30a5e57506d2942645886591a72ab2af81632c2d082855f2faac8af9734e457d7925da709709caf2be8508c0afa65aee11a10253897057cb11563f89723c294bd8ac97b624a359c2a4b98ca8478a52eea7ad21735a4bc8a951547314c3)
(br 141
(k 8 14 0xbd8326bb9f65e43ec7707d9795dca73145f42eeac8ac9475a4af97d31423caf8a10c5b1a4849722cbb95f15f090b26bb9633465598a17757c629ba52a9e17558c1575f58b1772aec28ab97715f2ee529470afb4e5dcc2afaa7828c58c9769c5f45897951c28c5f49755c30aa79a32f229e5e57d5dd593143145dd5f0c5102294315a10a532a5d462afab19ba0bf2bebd857d5728e478635772ae15f654d1977564a798a729860c355c2925285d5632a45d55137414eac8b194a0a7186ba8504a931ab19592e6c485395914f29461af672855c55d7929c634b1a9e31a1755ecc6ac614e5e4aba966198a988bb81567d8c32844a453cca8428af3ed5929c13e618654d9252bbabe4686c8a58fb17b654bcab2a88a7862cfb55c224bc82ecfb2857709317932aac94f29cef0bc8f22e6a482ae7d8a729eaca421632f2538b195f30d29314cd)
(br 135
(k 9 13 0x29485335630ac9626589959caf1672a57b014ab390e989631ea05489924c2344cab2295672bd510cd04a43c86359ccb0b3aea4995e294c50d987d17d34257ace55d310a293159ceb3142f4a18b398a1392f46294e34e59caf9327a8cd5e43ac55d3108102ceca9570af51481214eb3140831262f48559c2bc62a8a15e5dd313740af2044c4a515f16750d59214cd3ec0a959ce50b39ca2be669262f42ce5eca89ea39466afa063ace5dca317e2a250ca729541052ace16755cb1a62052a627282b26592e2c6394f52b2265670e555c5294e053ac67aa0e46af62c62b23746686694a3d4a105e9595d41822f4973d472996af8605752b226259ce5059cbd14a538ca979195564a13d44c4a286ed95564dd54459c5f84707925c59cab94e02988b25c2ce5e46329c8132c0ce4589f0458ab59caf84599515eb1b421391455e4caace1a169d6324c22c46857d2924c126578a913e25259cb995f22c815f44c49493929507314c3)
(k 9 15 0xc318508d58caf8ac8504c715e22d632f40af26450d67514af82bd432beb19a27a82956315e1672d257c8b5e4156ba9630baa7222c5d445a8a5285ecab08e579a228a08b58cbf0bf5a42f615eaca8a28e5656904686d14522d7d58d730d1ac6af9866281025dd795a4b1840815e408a5315630b99de57c2ee4f9631755ecc55a4c33340a794aa195f0c31f61f6539432be5783bd7b15f08f2d2779860a55a54f58ccd0d10a395e34428aa596730c51d4f0a52b27d95e1a27b8ca8bea8ab191abd8564a50bb95e7d855828ca5644106224548a32956953d430b39a232c66865a9e0ca94ab197519661abe6e8b38a399a29458ca39572ee2ce5dcb1858c57af65dc6ad952eaacabe15e5d459c23cbf2ea295635a4c301e48d17a518214245592f4af0a2a9651c1464682bc912f4baab2618a48baa522a4a534428a1423561a29cace5d47bab2578ba824c9cace579d67d8578cd19519a23c0c36ad8b1672f619a478d16d5590c31223865799308b15e33483057af664cab51c6d4a484584591e5494ab485d5a117516718ed5ab22922a4a557d4f31521)))))
(br 134
(br 160
(k 9 13 0x2121d5424e55f4564988ac94ac282bc585ad5a4ce852b0aa285850905c8af0dd30d8532aac8294578c339427230c8f132caa9edd82956918510959d4710958417a538619a2a7b4a05a8c314a4257d6945cc5645c9962946748f132ca8c199d19d14a2bc428d39af2ce4bb42a2ac63420af5dc61af22d6c28214c29955144c4bb9955a5470b5af228a6542ee528814956953c2d20e257b3a7154559c28ab585f4715a54f195072afad88be96732a169685456756314516b0d124cc3093425615ec16b5bc67d3f58430a9f8c2863b2ab4a621a55ac62cd584292508f655bb0812d6295a55a54f0de98d0d2be81a25a8e506391e264a55f5a50618b95f42e6c699d2952532ab1b12548615090728b910a8488168407711e638635795dcd0ac632a0e2715854245ec4e44c98d5e4c28389a15a54f2940dbb0a6356953c58c8498e59d6b05bccb9692ee4397901c6579022645a4b194ada8e2c680e2215a1664bd969614264658312cd98b5a4b791a58cbcb2aacabe0cd14a4945f4ddb3a6255914f394528cd14f494710c48b95640ea23449112988a50c6a9e9290e0a521451c6685f5892954f02bd7d2d4668be94a98b4ab4862d6b18b2f6ac8528bd1c72eeb58e50e3ad6d2b1a0e39776356b4942bc5c86346391e5284c84ca62335a50bb95e334e50634295bd1a4b94957d58d43)
(br 172
(k 9 14 0x16a3957d53c27a2eee296a15e30d851731865a5451c414ec28abb2a32a62c2ce4b8214b3b4255b2230a6f573514157644b9a8a1855ccb496a9eac60b90b530c579470b953d8509929e4e5950bb9ee0853ecaf515211690a50e217246899614294294850a51c58d0688bd2642d4c309917a5caea13226465a124fcc696f2d24385a9632345a42d5851c53d0529752e414a72975424654b514a15e30ce52642d45c97521416a8496b32a6590e16a344508b90b530d4f2d6ba8d0b2a908d596927a0b490ecb9576548d005790a6eb1a52b6a16b30c8485fccba9e5eaea38a72af814a2bc5dcb599714ab9962a297d2be18615e2ee6f50930a4682eeeab3a368c715e2cedeb6a28cbd973424a7b0a1f62be5f509634a50848fb2bc618ce94aa2830c52a722725bd7d1690be96b29539336c6857aea988e23165dc618af28e197634bd8578a5614634c28af1b52958904b9422bc32e4b972baa9e32a5d41896acd097763446d8504295e6541424b9862d25dcbd5d54f57c22c468a50429f62d42ce7d95e34423c5194a9c8ba96f3261725a8d151d9b4840ceae6468a52f6a28654971576246ad7b1955a42ac688c314ab98ca8bfaeaafa72b198a0c6b6ab49750baad24fc8717d18d5ad6315f1f617a2e45298a04c95e334528b92d57d19b2d63364c81a953c970973445097a053c8f6d455264b90cb96a32ecd8bbabe12e132afa9e17a2fe57c65cd0aee4c9f657aea908b48992c63953d0b18872142f65dd630af2ee0992bc528e221d9b68c66c674528e215e5d466c52a424c84c865d9f3025d4c6aee59c873ec484b18cd0ce843b6acd9732956b51543)
(k 8 15 0x618a783edbb6144845dcc6952ca8a78bc8cd90e30d212e65e5472c628e5ad4f2a42e4a386cd6328e43a86baa62058cc55e5570d7aea29405292e62b6630a5d4caad6b4a9e9c80dab7658d89182a78848c151c32e3154f05ad8958ca785c8a78fb1a56950d754c45d450cafac6065952ba8bd9612be5aa129e88482d4bb84391a614634c54255704b85c8f60b530c5c8a5182b483daeeaf81fc538618b925c6391e03894ac494662a9e9c8a78cd072821d570e557ca911a84a7a08d4240cb57c0a55dc3caf258cc5425571950a7424b18b90872f25dc5288d57c2940da4598233e33eea9932aebc8b58c317229455c5a91eb198aa7a7258afa28653c17758c12ecb86096357c3421726fdb5312c6a86a79572952501725eaeaa1a7a2d651cbd85ca861a516719158cb91255a543179314a551571)))
(br 146
(br 160
(k 8 19 0x2be5dc5142e4f52342a257c8115f2ce2e48d33408d0bb94653cef335692ce0b4aee5e4cd0caaea7aabe0bf13e2e44fcf557c936842a2a29630eb0d0ad22d25455f53c1eea887158c08f5a54f151312b191ac68a18af9510a750c8518b0eb544a195f29e28657d6323ccd29416329e4096a2f21de57d6315f15f106a1a9e5285a54513f2c6544f51632ee31657c684bba86a7b1a4683d4316a1972b1a7a0c71995dd631a529e58d5f14f28a4fc2945388f58cef0c731a2bc5288d0a71a4bc84f8bf15614e529b22e5513356b0234a55a46a4e482e4a51a468a8a0c597933a59d6329453c2ceb49a9172b191ac4814a3ad6952c5e4528528cb05a88d23ceb2a42947a8eb2656329e7780cb2a44c96a0d25c811ed197764ccf99937a3e8bb8cc9b13dcb391a5a8235b133e588a50b55e42bc5a8b114a4c8529727aac60b914ab48e39a758d4f50d7d)
(br 148
(k 9 16 0x21d5f1d616a2ee4f8c59793bc62c62c68452aeeceabe668758758315096748d17f2f262c5d4bb9630bc952de9813ac2c4304a50b557c3445e4b1b8262a12be8146529de1a15e4b1abe66a963162fa2357717758c16b774214608f7294d29755dc5dc634a519933eb5ac666a861792c61d65e597163694c50a51ca1ee395573bc1ee12e67d632954305acd0acea1855cb13bc174528e50d23ac5e467cb9ac63826f4d68deaf2cb82a49716a20c558bbae640ac6d298a0b5162314528a958c59d7350c5fcbc85494a39418a849750a9395573bd7d1f414a5ad812d214359cab9636342e62bc4b8c321c2ae59c579a51c459c316538b515e32da558cc50578d09eab38588b50bb8f624caf1d62956350c1ea695573bd7d2345d4539a10c6b8228ca519b2e658d7118d2c6b58bc85e5b32d6b198a1712f2b58a50a552cef3354506190e2123ad5707a8eb5f413e2a5090c33d56b3bcb18b58579ea3425acbe90e0eb020c4b8ab64cb38b384b9ee0ba63b5e5a8a11672c4f55f410663ad6b1a861ca334394644d08ba023cb558cd1342be858867c9f33418b5f4d12d56942410758cb7afa2d61422d57d5d4f557d3d)
(k 9 14 0x18918929655ca915e2e54f18b3522e4c0811e5a85a91a58ccb98a3bc61982528da395c10529973bd85424a18a18a901b5c1152528fa14a46865ca908496a295c11cadd81de418d7b76e0ac6a7ad21860da2a579302084986368604872425a4bc952cb816a418a55e47d1691572c6295791b458c58d693945accbb0a84823d633021a4bc9527785e4c8ac65a42425c9792d2b3a86a285a457a8a3d45c8234c88b1aae77814272b42afa129e831aa793f334a293d0b39630ab963424ef51429e152a29863d41632ae77a8a8496a0a78c358d692ae2c6a298abe855d3f0c5997634424b51971c3634cd53cb08a1831597047a12179157704cba123e9debe82e4409792e6a1821d693bccd51421c57c334af98eb185c9ea9ead621258c65caf99a18d58d4319f37650cb187794310615e665211990628ab65ca1982dd8d795f58d8d0478c157c77858d8d18d225433354f0dd8a7ac6b4884abe66c42442831444ad22a43dc12eb4a9e5c9096348d0b1842912b497903488323c62a1266aa216350c7795121218a468322849ab2a42a4235093bc11e548b9173265435f4143214693354529571)))
(br 158
(br 148
(k 9 16 0x16b1f63ac2bc7580874245796357d5921456475a8ec28b5855ca1ad65f4a3a623ac2a424cb3abe15f694b190a84aea1474c410ea28c097555d091d617d2ae51d3128a068afa1af5f54158d091632fa51ceb2ae5a5091863ac14e2fab21863ac316aca12d28514af1d62b251c18b17d5934509186388ac94e55c839af5f487843d592fa3894158c8d5ec3ac3ed5904c865d074e57d18b5640e26957d02a5af5f5630ab8cb9573444e4ea942d78b4aced9aea6150957c1af58cb3a62a196a2c65a46959d182159254332684a15d446abe2c619f20c5588b16a29d6b50c654b4855cafb4a2c432eb495f21d7528a7799a2b210e186b19522c6514afa1e17b2eaab85f55758c15247830cb395723cbf1850bd152ce85a4c296a2f454ace65abe14e2acaf861aae17321d593bd0939459c50cba97d5acaf8508644d790657c8d0099154b5162d1afa1622d55f50d630b1847aaed8830d57674c083265a8bd4e5590cc9423445e96708f01ed5723daf0cd16a839a15f42f45a82f59d2ce478559a21911b4d0942acabe04cad617a2c453aea16229c3349f5f5570518ab5acbe973564ef424f5)
(br 160
(k 8 18 0xb39610b51eaac9855ec41c7598557c32ecf959316066aea2d421ce55ac67d733bc614c58ac8ac97a335a52ea19ae288d57d6903757d342ba8e532a32a14ed291a2ea16a6bd7d17d2d65ed610bd98d08f1321eed791e2c83ddaf2345385fa0ebe9592d417aba8558cc8bd6bd7d3d59d2e677833ab5aea5655f58c2ea58d7d0ce8992f65e8cd564394baad6a881961ea2d49958d432a22d205e8e519a2d543152b19515f48103d55f5d4a884c9ad58c9316317b06585a932be97b58d4316f0e55a55f0ce97a3945c8995455943c2e62b265d6905c9ee0cd5f45f55969d633bc51cb0815e30cc599a2d48d5642fa564ba85c92ed38668b90b96bcf758d7b0428bd564255635451b)
(k 9 15 0x2c63d5575ec3acb1abe1992d543236046af616b5243ac61aae1af23cabac6778ba98507d30446abe5a82c657c66820ec8ac62e91e7781748f2fc509ca332524664a4abe1570e557c186aba92479de7aa122ae1635a55f05cac63d458d315442f6ab8b4a623351b17b0b53bc13e2e4871a90bf14eb18264f52357b16308f1062fdaf0eb2d66cc619636742d4fb3bd570ba8b113239441c55daf3d5910e51d63456904787788d2d472b5e0930fe234b508f0fe72a0e9cabe0d78cba624398b0eb2d262da55d42645084398115758d9d05491e285af19115729d8b3942042e88d023cc5b266bc2de6597b4c4811311f5753d551424bd0f50549492d457ca19eabe91b02d5630b93d57d2d651cbd5c405a95e21d4329c30c5e8b555c6389f89f9ea16ad285c8ab09c9ea6189f9852d42bcb1af6468688ce97a375516540e22c4b514513f1862be4396a4c862c8d1d619a2d8af0bd1c44fca195121c853ec33459c62cb194e5a8428aba72272c59673d4164588cd1073163acbd05890a284b397a2c4e50992d48719d1392f41622d48f0bd8f62aca1264f52ae5ec4799a2f468817d23c9710ed296a332668b117a508d10668b562cb38588bd0eb2ce5ab3a479ea4685cc9704796a2bcf509c96a4c8e2af82fc53887021db35acaf95723cb50ab8c899610210e58cbd0872be68ac6beb4ac097f1c48d23c60458cb9b26614992d429c2c64796216334a4785915f2e63e9327285595f17f2ae6356b2e67ab3a77868821c389ba2349919a06148b17e9cb161324e5671632d23942ce5f4af902234509eace97aa8a121724241c4af18610a14e3ec9533427298855c5f15e30cfb2d41f64a86559b21410e1a562c43843a624296365458c212c5963186abb0a5eaa205396b2aece96a08f58c244b13942c65acb51ca21d310b52e42e6ce855cbd96a2c4fb334ef46d59)))
(br 162
(br 110
(k 8 13 0x30d6912110e16b50ca78c5186baa922f69c89904c95216b186ba8995ec53c524b48995ad430a90b58bae89212c62864251f2ce544a1ba24846294621e3aa1635ec6921e2a28f95250c9911f15e18b23e54af634a58d510a79755a46954950c85295710cab1659c12e579f60fb2bcb1a3e2c659c578b38fb14261a12061a124682d595212b18711950fb2344e4a5484c50344a367467485043caf17e438c31851c4990578c326426465461b0a0a1132848c31a272b3a46aa214a2642a25f45594a29c294af0a523e264b568c16a4c852975484fb05ab360cb8fa528b39960a765cb543d6b50d590baad22ea2bd6703894616f10ab390e8482b25c4af3d42ea528af2a42d6564990b399d2645f4ba8e258431c53ac654a12bd85d4a50ba8e228e564b796b11a43852ac64c85d54f0ac91a10a674a559d1f54541)
(br 102
(k 8 12 0x90831477a92ce831549172ba82e4b10b10524b55ac538a550d0f5c422c538b50bcaea5f42d453b3a33a7787216a19d52d213141710af485cd1ad1a12bdcd484717143ec58c58d950a890a7da3e14b30d631246ca42ce8908b99de1f65ad430af1ca58d7b5848d028453a86544254bc8e2e283ec1c4b547d9d0ef17929c1dea49852d47d90f5d4a55640852bc728365670a3185215475445d4bb8e50b9a8eb09592a277a3ea085acca9416740b5174bc97d6c422c294a70af1ca61b3a1865ac525790bdb5a5c5635d4c50d8afa2eaac82148108514e314a52fa050906588c51562b25f48f96a2eaf21ee292315752c615e90ad6a18504b58458bace85181023144aae6ac96941d751691215ac853bd29)
(br 190
(k 9 16 0x508a56141630d4b16750923e14a2855116350c174a88675692e6778c299d1c421230d5914a2a2c289558c8d0389512868785a850cd12bc5454147c11abd9510a90a92ec508a516a77a123e813e389634247b82c684b7e9c8146848791c4382b88715d4212cea723e86185d0d39163940e252a12ce872840af269430c83ac69c83622e9395e41432f6348988baba81a5a92f29cac66cca19a50cb16ab19025e42e87281b45494a84b3a1f134472a720af204848a539a362685315d4711f5290618a51ee1d51063ad9736684b3a36629422c8490765d391090f20a9106848c3674157425494e47d13916b32c12a0b50f22a4459de30c8f1747d58cb109720e2bc212d498533a2ae425b14a42b29c81a2cea120ceab2d59092ae948e2d2832c2ea521ca16a344545095659d14f172424252b9a0e9cac64698a05adc1159675092d4948a105c5c1322525091c133a5241cd5c4a4a121e575174b10ba85a88b12e389020409495d4b51740e0a12565755c42d6dea925898a2641a2578174b50558832d56b13212a2442e68396a264d14a4524ac94f045af252443d6b29e2e8992c5432a217142422c18a47a129481ca84ab24a41c12d5410c50545d93950956421262a5224b3a3b20e530a628d1109675290c31492d43565a9432a21a262b3aac8e207645d2d4588d14a4d485aab21621d92d4688e54a476472ab21d9395095ec99234f5)
(k 8 12 0xaf2122ce43c84aee0c315e4256b69459c2bd6b484c516b3d415ea88544b9a12b185797365cb497f2e6848848a50d164cc5949424716942e6ca8d10a59a23950958c16b12ecd95e30c2c66197752d21314336b5847cb52de42477212bb9630be21258cc30d154413268a8655830da32d62965cc5ccd117339509314f5564564a897b5041435acb10429622655910f1af294b0866ca593929559314294a18ef18a077a12264a5052aa2584a950414a548ef4a4e516b2b23bc4a47116119d04cb728794b56494ac61215ac5287d9090fb212d294b2c60925dca595e2e4fb0af0b39772bc2bcf73ed9b485593145ac0af21e5597b5ac394b88bd8c566d095642c40eca12ac96b5ecb54a4f52358d))))
(br 190
(k 9 14 0xc50b52ae7786346918a3163895171455cd795620c4b8c12b2628688c5545751f43b25a98b2342f63ac7d2ae14606723c458fa6287047d0d797737a05123cc11f4c55d446962077b0a5d5590a798e3ac564a35441c5632de1c4b51891fc5acb195926451814ec5ab22e620ec5ac67780e26e88f2945c8c599730a6bc6bcc5aea674bd54509167167264159312c59a22e45eaa214a2d4524951672de518b91632ea25ccb02d5072ceb1883a964ca8687a820bba9608b1463498a84818e5bdd91420a318e25c69102c48518ba84aa20b51674256f2961325ec10214e25cbd19a77a12b1a821990ba9632d4ef18aa582f57905eaea1b75d57b53d5115114150d0f5653114b017a5a8a568c8350c18a5e55705ab465e543018ebab465a97901dec5aea1467559d2f2bb84cb0a84a96ac823c0308770e2d19732d48350d63296a09494a41de5e4ba830ac499d68cbca960ab6d4106daaee1892ea4ca622c6bc8d499d1936fcbc9a2a1ab20af2d40b5295430bd95f68c16a58ad646b120b12d57552521)
(k 9 18 0x2949885ad312f2879490a4b3684ab20b552ca4a520cd9a233657d790bbb3657d6b50ca7859c2946f481425510c694a10657d6b53c3163368f8c5aa25cc106c58cbae662b9a0693126e4d6a965cca11c9265090a123ea7b0a142634629510a157c57cb9b2aceab29c850c9914f16721e295514e451c20450a9614b22c146a59426286298d03faae28c28d8d28415728c57b3640aa28485a8970c599718aa797952c65573012e41932a1a422d6186bc8b5a8687ab2988a38aba9650c2d6afa721162bc424970e6a7255d732960a12d625d3927e52cef19b1075e418e2d4bdb36b5a862f233a764c29420c75ac689790d1315a91c6afab2948a889c9291c4212a89de16757ca19511462a2bd850d632a287ad60a35443bca8b3a2a25dd1f0c599d5445ed4343d590a8a3e2a284a8ea097a062b36ca8cd90f2e65e82f55915930aa88779514242ce65d4343d4117315952caf9411470102988bd52c8f10aac94147c83a5266829eaca722ce3345e8a797747d4103c84b986109564a08fe2121a2ac8e25282d647ca0ab214b2aeac96b424a32f55105ad2129e47c3e8879a2265592e22a22654150cdd)))))))))
(vacT 120))
(vacT 103)))))))))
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
(vacF 124)
(brp 118
(vacF 118)
(brp 136
(vacF 136)
(brp 142
(vacF 142)
(brp 106
(vacF 106)
(brp 103
(brp 120
(vacF 120)
(brp 110
(up
(br 154
(br 137
(k 9 15 0x2c231d0f3225d55128e2a22da102a89732be51ca966465caf99110718ea2ab20cb973564a89469c86c96310f2e61472ea51906a28a385fd0f32263aa215e5d4b9863973514a8a72173514878af106a897b0832faa2a0e5dc28a55973322a39ca4c8ac9750ab18e9c94716516365465d6b2fa3065645596d1612c6ca843ad6b9a8a5a8a2831d451395456b05bc544ab28a729324e57d15929a4e44e4ac8c7515730e51b21d51b2cbaa2af98613212ea88c52f658c86801e59928daf18aa291516a142314a29ca4c825c638638fad790d18a9cafaa7831d750c595f2c671aa21632645a860cb5a8e58ca904b9326ca8a16362c244b1858cbd1b4c7057963265451772c62bc5a84198e71a72a080eeb98bea9ea2857ca795229e5aa1a2e605aae686a7257cb7951020d6b6bcc196f0a92723265d5595cd450cc9754e4a7850abe0995f420c4c4628af2a46c93905785797543539106acae6a292ecb8c18545af5ac38e59869c991415645053920d6310d051932306645395f54f0a2b3215929ae3aea58d7331cdf)
(br 122
(k 8 11 0x993645181224194e16b21ca30a730ce516d2c62ae5bc60c872c66f832eab95128c57ad615e0f26fa727186f82cca114a2b4d9062d515ac544df4e4c70644992da5647916d1ca408c70b2962ac9512c4539065b49c9461622b49c8cb8488988eeb2939264af18eb58a48c893229258c912726fa8a1511512be265993640afb1658cb5aa2488a88da9c85048902b25c59955d732be6c8b68c5951332b58a094f2d6af8579635cd3931c13241c578f265c4e46c89915e2b2cb9be0ad1022c463039499272b29510af565975042aecc8e50f258d7d5151f)
(br 97
(k 8 14 0x1325ccb5b2ecb89f322ab84fb320df2c421cbb9321323ca9256444a1e41c1321e45fafa3ecb185d4595a92646c8a6ab2b9a3e1573942eabb8b196d55cd92a203888755c539cab78728cb8f23957d66437d491121be2b272b425b5451652a231636ebba9e12e3ed572c61b21beacae68f828d0f0fa31426451ade16f28a4c858557564514d937d1520415ea29512c60264df25d971595dc173514a7932a3a2a41cab1512e614f2657506caea2656b16b0b192ebe8ba9632aeb9a3e1392b20a311c811ad0f31c1455ccac93225c0995cd452de6c816a5ed972be2da584afa9e5dd392de145265152bc29e564b514536432e9c825c9536428e6c9022b2514a78a2a8e29e51597264df5d42d45ccd958d0d)
(br 152
(k 9 14 0x156d2816d2b2cc9c6879ca0539c6079132718c72d46ca1eba837d0f54428c38cc703c932534d09750fb1562ca58d7d2a28f9520f20992da879752a5990a91ca15a2cc7923ea482b44c8ee1e4d9514544544b998e1575b4a8872aca58d450e50b196b1632dacc9521e45ccb798b2d65dd49514159664be98958cc743c53c538b51322de51451573058cb5932d4afa6fa2a48831d0f0d8843d5729ecc93232eaca1a0b9afa0993ed57434a9063855d8916b26429262d6f2045acc72a50f54455c2a55104c8b89832a4e30cfb52ba9512c64cafaa7831c544a943d6b058d731632a2be9321632d458ab26fa2a21e14615729c2ea589be879c672858cb9a2a14631cb98f207b96a12e6d4795c421e6ac8f96aba8b5aa2cc8b59632e61ca544ba94609514aba9632d62d6a89322fa5b4a888faea2b45ccba9be16b5f4ba951265992a42a25d43cafa2e6ca85683c96b2658b23ea4a8a43831d0f15215619738d0f54414e58d0f39412221a2d4795642b4a90ba8b598b544b195652c52cb1a1e5cc994542ca5aca696324452cb19732d63c8b59732c6cc8b58b196b15432e51d652d6b9837c5aca095a2a973664a90b996b43d49514af)
(k 9 14 0x3646385f57b544b19562822d4312548be9852b23c9be0a90f2d29328684c8b697358c2e69c8a0ac6548b98f20b18f24c862cc8932a88b582a42d57526571664106b58fb1be19d25c489510f2394995640b51ca4cbb21ca54454499028d7d3943c9c631d9d0991ca1f63caeaa48434c586faeab58718573ed3943c0a325d4f1022caa09730bd957306a48a79634e42ea35ebd99353d41055aea58d7337c15215620c439beba9f68fa8a21e37c4c91f2a22ee728488244df1c438c79058cab18eb995121e52c994542d4c599f0b5a1e718b985ed732be6f85dcb55050d0b531d3901c49109718e9c8b52c65582c633e5ec51adabe82ec6d16aa095f4e50d06a4ab264434558c74e437c568c757c13228cab18ea5a2aa780d65a8914e41f6879121f63c81f4cb05cc7d51c439be548a790f17d16b5cca594e2722c22965cd49272438b9ac65a8449592d45495625c1249c8a921cb1a820ab65c8a9be588b087d8f20fb1e45856b1be3eca0b3a1f6a6892ac8438b31bea48b991529643c5ccbba1a1be41cab4e409321a5049716b2e2878bb9713ec550ad2243ec51c1ec55a3e6fae65491a1392d4548565970eeb981e55919713ea79733ec3165dca19632aca58cbae68a865c7b0cb8f61ac4992e28e558177565975ccfb47c052ae6bb824c7109f2cd973ec1070d6498a32e6b28cb0638cbaeed28874e56b43c99514af)))))
(br 172
(br 98
(k 9 13 0x832be30cb99be8a9490df48405988337ccd455610b307294914684aca2121f4618b101fd63394518b52651524212133472a9a5581495949914a848122c2a122122956514f2c627289852a42a69be63859cb78bd8bd214af19a22a334234af4545a8cd1e40bfaea4ca8e8484c9be2d4af1f6294146468529420f22949942465d7b5d4729631091ca58d6730d395f43341e51509917a848bd9be2d4af2d62ce25cc30df5b4be94218e5d4b514625cc32645ea121092d63ec79295395cc2646f94d0ba9be9087285895e18d19730c9911a848a54e55f020c5187b37caf1862945e810a534df2bc334a51e41be618a516a334815a50d0af1862d41ee468a55ac0716748d2ea848316ce975654a6851c8994229414ab1913204830b11024b9be1752d430d950990b339452a1228e2c62bc8990630c2bc8990925cdf5f42c6484df0ceb165fc234674910e52e24cafa061b3a468a52850952c2d4b58c30a10e2292d28be9631421667293214252a121861972bc65cc314a8682945895e58d1f09cb2e18eb3a2611a11a508638b31864ca126fae60f615e294911021770a10f22ccaf23485037c5a8972ee25a1230c993ed45)
(br 161
(k 9 17 0x1e575434b50ca90a1622f57516a90825ca5a9e5ac6fa2a2ce31c6552104093204cb165a8df625152440a15a50d0df21e52c7d88a91f5cc22a5156720e1152fa6fa8e558b3865cbba8a18d2122a71814e37d8965569085664e522a28a655214348d0cb29a484a312e6887d14d29c29625d9737c064c6351c4b9be8a9072ac12128a5ccf712151cb38a728d0d145051ace87865cbbaea5345f4a59775152138cb102446892122a429c60854848aa1a5e88691f04f4b2975214e3156a885d50d3945ecbf97708d66c1e4214d15cc2d66556718e8790723ea28639452960e25a8e514f0e32fa5856306956714e71a7e514910b09c628a5d50d1e42d652ce328a2ac65c3cafaa8a2a4c95e0ab37c7d8558b48b490286a820fb16629c6fa8a14e2ce5dca395e7181452d25ec672c26f8a74540af51cdf1513ed2120e5594123416b0c65387d16a51806353ca72ac28a9097538cdf2c4cd0519625ec10e5f4b568c67c0419025a9322c459b2e59cdf02bd072ce87ad60b55142ce5444b9be09737c5a9621b22bc2c6b5975664994542fa5a8d10b39be46a425586f96b17d0624af5ad0f59c53d7728e0b12ce5d4a39be909c61a22f45a8be97b504c73d429cb385ac7131c59c63a7a16310e31d6b149087196ba94d14d41c59c85132ca8204853ec0be5386844c902b38c737d4503898e151156cba8a8f83882057d2ac0b31566f98ea682d65ecba97d65cb39be15606315c4090a7da8a90819a265636640890f2b299567408918c1ee1e5311c5b52d418d504850af28ea69cab486f85507d90a2d4ce8e22e267573037c835cc4cb322d6106264fb1e40fb2141eec59be1f63cb3a0d09be3ec850f2a6ad2a282fa10a5356937c2ac429f6da83562ab12ca8214fb51521434a5)
(br 168
(br 162
(k 8 15 0x55912b49ab04245d674a6b221be878322558718ab2159d0df1a247d750c308937d4d18c18e2ad9d2ea689714248f868985504be9ab21e3886445295629a578bf0a520c618879a215e30c33a48a8228ebe8718c76ac2d63c8911652fa688c343c712640b5acac597d6745ed7502148fad25f59d043c539bec591f5d4a506d1862946c828c559a23f9321be30c5f4429a2085334fb5348101b43c885226598b386f9f60f62ac970ab51c8f95e30c9906d2fa6645f5210b1ad23ec61afe5f4c2b9a2424248785990a2ce6fb1641c59cb19322782aeb5b96156a385289119a4090618559c5f55717d58d1f0b7b221ee37c2ec2ec811c6428c30c32658b0489131865187190a1864cafe68b3a1be0c362d950bda8e132344c35f4614bfa1e2ce5ecfb5348d)
(k 9 15 0x282ba839466afa0a09465eaea7a85a43950f4c56503f932042b4a2958b10e30c364f509890e72b129e85f8538a31865ea2a102109594262bea2a534990855948a94d264264668d11d42ccb394b2d252bf20c3394b294d099165424a50d12048ab221412842142844288116684921294f50cd1220cd1863d56714e41d8b09519a214394ba94233a62439664cbd9eaba902a08688244df19a3651f0c590a17d59450a7213962d3d42453521294630454af264484a509510a2fa10937d69242529150fc2044544a932212334a6965242528b20cd50437c3e94a7a8e216547c625151970d617b52c52c5a51565ca714d22629a9091559c454909ee072ad6344a6ad21caaf85b5091a2a5a0ec589e91333a5b49084c4b3b128aade242115245890cd1caa685948a8e5625090e522a2486f8d298522a5084b907345390b795f244316849311a2bd98d2657d234ab0a515e28442899052a821632f659d41214f50810ab2642cca58ab294df0594f50ce985334ba8eaa08878b30296498971ac599a2428619a25ac3e909282c586155f10a6351f2ce8394a14f10a3e8c32f45942d6668ea04b8ee618ab166529be0a590f62cb3aca30a9e830a2f4a52458d0619b2425750da1228a9323898e0a511a6f82d6c594631c294e5072891132b597a9882843c8991a2b395f2c616559cfb0a517a264316b2a72b595e17d13129e2bd7514e5e82f58b2965f42f491063afa57c31659d6b43caf265150cd94657c1695bca0b3657c4c95e0529be344a08b298529a4c95e021c9943d6b2822ca6897ab394716b29e504cd859d9b1fcc744c19a29a6f8fb234688224af0493d4bd484e3))
(br 175
(k 9 15 0x62d212827a8729092ae14283a7a09530c59a2a11537c424fb58418b272a0921272509ea53459aee242b382727a9ca839560d12ce9082950928283852852a12454df31c15e2d459c57a7a8782d4578c59673d499454e309c94d2844b87291516a2ea4545f4529893953903b8a0aee55ce558c1b2baa9a4c82d4284294992bd391412cc4245294158c6d4c2a421752bc15ed5a9e3ed4d2140a5264c30ba8e530d4d0e519a07730c55a1258d410ab16a2124c8a50a5186d5a9e6fa1a0cd1b27a8e522a22a39484ac208a9393d46fb2e17d3d4a684ca2abb89c88a89095ecc84e5153949face1ea53490a0e5586684c859caf1566fa2a718614df2724246c8142578b337d150b1a82085504344d5a9ab480ce558b114a1624b98617e848cb97b2d257a7272a1a468a091505ab321572d45da129e84fd152eab0824245563212c594f11f22a62d9709cb1a22a22a57b324fd670a084ca2a48414a5797d19a849eabb8534670fe839562822f424ca50a51562d485052852a129e91537cc706f99a06ad673ecb595e9c91305796a02f56b29e579221e49903c9326fa2a7182da25ca517a57909634bea7248437c0c72bd392146682bd4103a97d2bc2bcb193f295392d5b516921214a90b0a02d4af2124c8bd4e4a68cd5d426408d6149937d1543471)
(br 182
(k 9 14 0x484284e50c596f2fa55a120e52142bc72a72869423344e4488d90868e28496a0cd16a44c7aa7e5d41ca5d431cf52842de4fcf52d509205410c71c613938d0f242020a9ab492118b15e282c68a794122468a72868558e30e343c908534892421e50d28c29e5ccc72de15631d210c5967166718c343c1e4668851212727b81a5690f22e69c9ca869be2828394a1ca4549088a92119a3ed6107a9391860b23e8df4541a22d4e544cab0558c313950465c5994d5cca3434b10a09ca5840fa8398e1395cd0d0344851752d53905796a908e538cbd02cc5d89f4249090a12122acc85da12186504989cac48a4b3a10a45422a5358b395610af06d4e4b481a253d393951302bc68a967aa420cd62cc483e8af0c316737ca14e51507506d3d47284e4e50a315e214f522a508634f50b492162c85083902b08484f51cace99a849561be5ac18b2de53b2a7291318b1428a837cb58fb2bc3c8d1484e30de94a1b4615211b24241f6345392124280a11a2a0b1205095eca8a79956854d5a4cc8588b317b66c173214b30b337d8b0a116257a727286183e90918629e42597285154348d)
(k 9 14 0x668c31ee424484729651094f4654b5909455890b32ee62c8990a059c854256522a0bea9e8a94d395610428cd5940bb9a29c8c585998b52d495943d4b185f2c66f8852cc214fb0f720ec5a7a8494d0cd07d95e58d4d48458c10acc9ca3643949114f2c23947b96333458c14ec59ca61853cb08e22cc5f4990c697d29e3889927250a128a9563444c8e52ad07326198538df17e1a230d075f430c5f0f50c3264a68559be1092ac61a0e3e81ecaf176176534429022c63dc292318814241be4257d484ab2845ac62ca5a4229210ae2ad666c579731569c961424899662825ac8486fcd12d6424e50c3019d9962cb19562bcdf59c0369321e4af4242ee764af50425cab8812c6018c4751caf2c625cab37d1f0618b342415e908cf8af424df0bb95e17617c57a421762bd09214fb51437c37c790b18795149c90a2d22d2a282d6daa8a614bea727284286d0790fb2154518528a908132b1a8253c12e3d99b15618cdf394af09c95e13215e37d670a6b2a37c5a44ca9e4b9ca8982bd4518528a908b19b2454132b1834569272a68df394c3065d392c272828ca119926515141654b280632bca114a4280be689662bc509be32265459971265454250d))))))
(br 160
(br 82
(br 134
(k 8 12 0x10ac484b8af10aa685914f1c55153939428c146579be215090bbad2057a9e5cd974e44e45342c83089710a28c57a727291ab68b18cd0e519731a58d6d4e40c71566f8971fc5aa1208d18e428cb185284972da5dcb38b510919a614c71c56957c132cc8394851891a46240a31c58929a72a9e33a66ad2a1831ab1a9e3341675356d132165215970428429a165c4cacacca8a0c8acaa296f042aca145594b1b3abd8bd96f2c6af858cb39ca2bec2b1284853d852d65ecb69a1514af98567459c53d851472be58c51567674850b69a92ca6554f1a15154d5a458caf86257d064cbdb2ee2ada6342ce5a5890df65c63457adac2a9e1675b4b184b9675ed454e4a9)
(br 141
(k 9 13 0x61ad23346c819ace90a849395945246c8bbad24e54d0bb8af3423486854d36461539212a28cb8a48a38f716ab48728d14e42f6a38f7365c51391b219b2e6534d927272aee1b25141ee6c853da129262ce55a43162bdc13129c91ab6858c654cead2a68b19470d0ac611228d4f5145cd132ee3b98b18b47c5faca22662c3dc63ac65dca7a9abd810a68410e6faea382675395a46145d5692e2a7a8a28a27a674851326747d23e4c8cb0e2e88659be1262ac89966ba810ed48b9b3aa2a72b2b2e2c653ca58eab1219aa48a794d5a45f539051da93423881c4bead26a4352cba72de9a307d8bf64c2045f215455b4a90b492e29e4e5770a798e1b55a49c8cd0a79ca3358d5dd4d0d59b71dc08f8e248b524b8bb98b31c18662ca7859b2e5dc7f1392ea664a97145a431a5a5a925c6c8bd8c69992d2c59ab5dc63b42b2abe12236452c5595f65c32c548ab25c2c6514b694f2d6388a594f16b29e2d8ab12e5498e0b314e5588f92e29eb2a8e1665141f54f3dd51)
(k 9 12 0x1690a94e42a45a49cafaba8be8f554405d5393d5511c41dc439526386c8810d95ec1569c8892bc08737d7516728c4b99625d4d2ea409ca0ab2145d4df167175204e55ec2cc1669c89939437c59855a722fa75cd0ad2bab2e5482fac98a3af6a7851ca92f633615644ad2365675454509c8891321fd511522ea4e42246caa2558b38b30a31662bc59c8d5ec31c66c25c4190ab3ada0c328459cb3545450a30548b515e658514a926477016569272578578a32a4870b19522ceb698e71a260a8932214668afaeab2859c439632a441d5f1972ce62d514f45accd89912e2ca53c594971c437c4c8b293d1c55f17b0a316c4b95f2a4c70a89ca2d40fe508be87f0e2a8aea2c65a425d5f1630af5ad514f416662d4b2de4e46b262342b198b0a3aea335770710af2c64291abd86f86fb42af8c599d14f2c667469c83b16be947545652ac16637ca30b319d204870e52e258c394b8b220ba90215d670af146a38c72a57b17d31a674394548c5afa08918b26454bdab8b92614132728ce952c8853cc28b33942ce5adaf12e32229cab0af20cdf5d55151509)))
(br 163
(k 9 14 0x8d9450bda36435690be90d28417533459cb32843d45196a2ea41c44ca787e59cbb8a59ea569020439022cce5056ade7a97a84810d32272a7e3d439450a8a33e33459cd907295aa2ade8485f4c29835142eecd97308d90d30c4353110d29e84b12584e55a406f956578d90993954502bd693950d030d6d5a42cc10a57ad2a2a361862ca2ca2657d3d4b288515eb79560a31322ace543416d395690c333a2bd6529e8d830d9d16d6446643957d33a5c4990644df6645f4b69ca5c4ad515095ec8d0a783885c49911a6fa8a578a78a288d5accd0ab29e38a5d459d455ad0911b0655696750d11b17553c9885ed1b1462cd7729e55a1244d651651095f4cc9ab59dab2ce41d712eed091315eb2b8a2ce2faca8712c415e6f91ab48bb8b995e44d6567411366428c59a124c8668669be2cc815d54565c2ce84913029e57b2a4c5690e532a84a1ac482f4b50cd3942bc6691317aba8be84395e594be8e2ce9612ea0e5334ba91320415e3d8850ad10a44cb308f90d166579be46a8a2ca2f672815a6fb22a28b29950a12faa28654df5d48116f2ea5ea12b695216f42453c53c23e59d9332aba99d42459d135940a7af6558568bd31d0916f364f50152c8a12364365d92b46142bc55af6332c1b3a0971568f8b30c716f2ce578cb9912faa7a121912a51304b90e2cc2347130c9916732219132a5689917d3226557553c1566ca26132322ba8fb04cb065ec9730c815155114f0f52ac3122da42a1a16510a8699a0a92bd315a543)
(br 181
(k 9 16 0x2724348d89f8cba721675149f9021ca23618686a72334b171441ccb967644272b297511b3942849c8d95157718d10958c2c6b28e517732e8d830ce5434c6a7222641c1a27051b2ce18686a7217720e59cad4254506194f46c212b28668d9514334594a2a1247c869ca0cc96f424ab28a7aaee10943466410256a12a2ace149166668594ab28a8490d3dd7b2341975bcc596718e8482d463a125a4394848cd10931d8d4341072d5630e54e40b52851b18ebaada2c633e9c96f3321c65bd753d55f10d0fb46c2bc9f97559ccba8a7295e9cada634ba9631455f4236cb97b2c6b2aee3dc30aa2872884a8abe821c2bc84aeea285148daee44cb1af6b29321ca14546c8688d95e28a5d4cd0cb9075145aa26e285d4cd2625157d0425451cabe93205ecb39634246698d5b4e50d0aee59cb18bb8898af59d7b20e2ce5a5975148d0e42ac868568851ee598afac6053af6a28a29670a28d272afa0a751444d7b594af9321753ec3955f2f493175163058d072ee5d57d2ce8489e9751c52eab699a7288989887da9e44d692125bc26244d775ecb184257b31a58d6d594594be9750cd17d2ea84aee31c53810e84aca11b212e28b49095d4690ab3360cd594be9f6d0b2e31a65c839752ce0ad4257d0df2c641c8d0cd22658c84acab6a8a409520b6820d8b2da84aea9e861806690ecb9f68da9e17eb18418bf1568982048398b2ac2a51b0bd31d0959415a5f4428675652da5f47504289119a3a97d1c44e46c866aca4f4be91a558e30224cd1d45e98e7a827c910d12ce57859c49aca5f4a914e2ce41c2ac598ad2fa7a8a72041a2cb8f70b697159d130b896d33ab38f742462d07235455440c73d4b6aa202a5655a4cd43543)
(br 190
(k 9 13 0x1c4b18ad4249c9422123d49c92206394284aa20508912bc66ad2a182d49c8e546c86859d750a7ace3dd7b1675b44344c466a362362cd4565c21cd12a45a5432c4394514618b1a122c689aa221214559c7baf650c28ab29512ce2ca59d310cb1662ad0965c5cca79672c6689524c83945aad21429c8296cb9428481ca50a12a89431090ab2b45da12728cd04348d986729a21092ac718a48156319ca8495a1771a2b685dc7129aa78728f758d1b2445142ecaf072976848cd2a48d0728e215a2d29895222630c54a7223631c1ca8d9222a5092f42c6728a7848a8a44c1632f6558c71fd09544594b38d12a49924c2ce728cd11b1770c3234e55b4335430b52ea0e21675b54d2ea728b20915449917552459446cb69635141692eacb8bb514871452a25b46741be8faeacb99a548b28382675672b5450cd15a28ca29ea16729ebd87297507115abd9762ee0875d5670e8999342ba98953d972a441c394568b296ae28b7aee0b552cb79453d41546b4625971632ece50ce95aa291a29e59cb785947133a625970b79632ce7297654ada19730c29c83b161b70669ead396562c69d6d58c2da65dc11f6b78a28baaca35e62cf553d5142481)
(k 9 13 0x2d236415a668a5942848898f50509ea84818eb499a0ad3344b8c74247157c29e59ca5b2e10d5dcb38bab2e6683354b2be2ec57c594cd4fd092265494317b296296849392d210a087424ad0668fe31c7157ca18ea0952a414d2ee8d9ca6186651b3348983762cd6d3942da5eccd2beb2a120a59676445a4cd5b4226a6af6a28849390ccae25941a2c8adaa28e33d48d1691b21422450907b10a11b3646695a1864e4224cd1c55f2860911ea1ea2eacba723642ac8d8c74255f1452ce4c48491308d90965c8988a549320af22658c1eab6965051af6a2a1255842485434594c496304bac65dc65cbb8d152d6d16d0cd1c43dd4d0ab17e25d635ec16658d7757d1b234236668434c33943347a9133644f47a81dc855950902ce619cab48d91772ac5d942244714bb8b39ea56a1219a1ea335630a359d691ea334e50e528a28ab397b29e7295a1ca3d4b399a8491ab686a4b39861863d4d916321a46ccd0568558bb284e50d39562eab79ea1be15a7a91a84abe10d33543017317cb3aca8490a1672ecba91305d975424669135ec2cacc96f2ce2ca8497565cb1a8a29a5b4b282ed891672965959721c2eacb99a12e29c438b096d10eb69612ca5d57714559cbb066b8a594c482ac519be21d7565d09394a9205a1)))))
(br 166
(br 82
(k 9 15 0x21ac49493940a32ac8d91a6c8204d93122d23643645550c242a4839442a8ab48d92346280a88d6b489951416d28d69132869ca61b2a18e2a28d9491b25a42f628c28c618855a4e54345b45cd134e454421ab38c711b3dc2a4a18852a2caad2083962b6a72a29213442369080fe909562be5ed1b0449ca869862d218e12e86986b189c9ea2c62ae59ce316718663862d6d2ae0ab69d6352c2c65d4a9189292909511634e57d10d2362366c88db1a19f0ab69d1b5d418620cc51562a431454b129cae69886382a5892722722d2c48854356744c16732c59851c58d1f5c4b3ada544a9060d1b1ee5d4316b8ae6b69432a26c8b18df9b75ec51d7314358cb394315e869675ec8d0833142f6c88c70ee59ca975c31ca393e16315e2869f8d923431c558fe1562bc28c5598e2e6655472a4855a42ac53883083314b6a72a29be1525c4b6858cab98d2a58929223623631ac49523142c667c638ab47d6d4e431cc58e318918a5ecbba3607b956c582fd8b1423151b48446c2848fada314a1a8a18925c558224ab10630cdf07904bb565482ac61b12729460b8b4a6b4d0a8636e5fcbbada2862a46dcdaadac490a86ad20df10a395690ba98e1ab1fc63a1a1ab31abb87198e8da722ce90abea782423651b05ed1b484cd5b443455d1b0a4a362ae908aba725d56d0d950d3105d5212ac5a45a457dab4e50d06cae22425d56d2725a4156908cd3142d22f6c4a42afa36a781e5a118b1a70f2204b3a426c9391712f62da2ced0a72468b486f8994e4c51a12ea1ab59cbbad226543514fb)
(br 163
(k 7 12 0xd91321691625485493257a8a0aba1ab9a623d45442daa297b52c55c6c9452f6b9b461452ae549510e50689ca898cd1910bab66544bdacea2ad228a2d2898345135a4bd9573946c8578c55150d5cd9504caa228a5d56d05c481514cd1514c4fb06456d18aa297d0558fb5fc322d9862b56bb820c5598a50d930e51450146508a92ac4191a8695e3357b5a54f)
(k 9 16 0x1dc3e9be549390c30f70fa15e5d56737c334fb18c53c12e6f854a9e8d90d1e4139394c3059c97314af9be8981c42547f152729a20bba36434ba9454e4634545452445141e5312a4236618544c31ea6881fd5f091315133949906695219f5143343c8a290d312729861be89ad2169334335751caa482a4589225d45d43c8e530c395134e424421a619450bda72899ca2a499174484a28e50bb2a429e545a91ca634a89be53c4cb12524911690831666f8b48a2a7e0855145dd1b2ecfb334514a49ea1ca2d2a285d4a918e2a22d2a2ace6f8106315ab31ab4a9e89823545145242b18b68c50ca8c54855f46c2d2af83c98aba8638f5169515510d910d5a417686b1272986066952d48728a962453c244ba8cd10d28a7285dc359ca3c9860519a2728df29e89ad219a485495f4336548a2a860a7952728b1a424888d8ba9451b25a4909be1572d23c8f73eccd1451b27a8624c69ca04cb12728cd5d437d690990ba9beb394f5151305a4d95147a8b4931167434e508da8a3d4ba8c49692ce7287a855d69169624e52356d0ab9ca12e6c92157c33428a4c969394c530da12042645f4aba623347a8be886abe0815148684ca3631c7f05148121a2be6251b3948d0811451224c98a618312264b39ca11a28acaad207f394a889157d130c494b2be8d90d30c7a9a231215e3d53924214e55c14ea2861a1a728f70c32040869c6af95e5ead215203cad2518a9132728b4a8a11318672a72bea9e2425a459c9c96951412a5d462a420d946d6d1391022b44ca8a618244d915e2642bc791572ed31057d1b3642be6c89f8f709fa921c46c966428ad204cd3ec93)))
(br 178
(br 82
(br 156
(k 8 14 0x18e2ce57ce316317d544ab05395657d1b0624619131c43f98e38c23ebd8358b12ceb6a8a688988b68c503c91a2a4baa3e0a92dac58cb9a75cd1b514fb0bea625cc5cca914931425c05dc771c56730c4b86b57c57c629495ccc70a886294ed38684c48762e6544af8b321c314a765c5ed7715f31d1b0548c518d264a918aa49895cc05f6a4a918aa584c831cc6b52e8831c549326259957c2f6c58b1abea8832e548c55cc24465cbd9523154b0bb9071fc638c59636655f6845dc838bb8685bd65cc4952152524c50a32f658d511072eeafafa55a122e643c62865c4254916a6357d2e65a4ab15117e3ed1b0ab8c591318d4c55143ce317d1f62361f646d972a462c664d49935ccb38fb5b42a4e086fa926285b4e318e3150f5156b)
(br 158
(k 7 12 0x1132c61690c5b32c490a8484299a0d92925690916921545029c618f2a2864573149694d93326256d037cb35142d26fa6209715ea29f62621f62ccb6a8a58d0f06fb4e65ca3a260e51a1514d293226262cbdaea36662d890b351591316684bd9895cc10e62c630ab25cb39f6849521ca226ba96316f1ca5d46696318b44d991635a46247d9674255f0ba9c65a4638448549320fb65d6951543)
(k 9 16 0x62c2fa5a57510a04090ace91a0f51beaf8b30b35447f0bd95f5dca3952314ab0a88468c529da70628b48fa6f8468c529c47c5990ecb8558fb51d1b059952314c7524342ba82ad7308725c9906ac8db2e1be53c7d86f94f215c50fb5d4a90c895236a6444c8a950cb6b3231641c4c94b2862da7d9b20f221431a685cd2ea1cd5ccbab2e548c54257108f86fb42ce8a396b34246c75cd0a3eba82d6ce8e223e568850c321a47c599566cc61b166f8ca96b17712e7d825d8b37ca95ec1e4ce8548792121524259d1c4c50be9be29c558c70214810f2cea1a3dc3160be62ca765d0f50d6903c8d97142b50f07d8cca965cc8511f2b42b46faf646846c2ea3eae623e4bb2e2da2965cd0923ebb82ccdf132639520c329e2bc14e43d975d4df31418ec58af10e09765d1f2ee41d4352433a4c853d1f20ea4819d76575204c886bca9292156644e5265091091a220c5d4ce8e0afa51d1f047cad1935d5d75c5690ce9752e2448a917d0fe1cb674a90c58b3734c697533ad48568af1862fa5bca918aa493287aa2a28ba8c4a1205251b5d42364fda9514a904caae53cd90a382fa8a54a12d280c3396d2a12b78b785acd9b2e69d1b524a1837ca92da46c1b31972acdf2d654b5202cd972a462b525c5090d9b4e15231509525455cc1c6a881becba8a544a9050ca89ca54b122a231c718bb8ba9a532eb9a8aa48d943c2ea065cbd8875d4df47c8da8a51ca9023eea90f544a916ac48a881e5750baad6a8a1e037d9718e54aea2da3145d44c952a295146d4917b0c52f6b781a363463b12b1a9e34aa3847cd09912a432e548c55254508114917a2a4c6868c97764695e90f4952c89320c8952eab12a8a12be8ce94510a524c48619090710ad1e42ea674d690a1c509205510df14e31c1e50d50c0e2ae2848e262818b1c4df6244285ac7d0853ec14328e53d891c451c8537c6904b8b198b2acdf0bea36214fb47ca95a531)))
(br 94
(k 7 11 0x639470d4ad68797d265131863d42645497d28c53887166b08c72368487a844cb6b12728b696336454969062c8157cb485191b2d2468c58409f654a129e88d96108da1230d7d0f516b38c4251b24d390e317d0c493943c2a49cafa7194704395236484a1a2e82a485055d513ed1b18e0a89222d4992d221e3eca938c930b5053d632445f47d90e5485a91f10623e548728d2b48544baafa5a50920531)
(br 76
(br 163
(k 7 11 0xb9af62fa5ccc502bcd9952849134f48a843487226548c52faba88696f11a2a429e54afa8a862821a5bda92ceb98b7afa54a12988869710b32e20af17d5d5a935642531057a62bd9522621a930d6131545030d093ec3328a82a4322559ca84a8a2ea454898d38a3425315f551)
(k 9 15 0x79584cca8a27e8d88694f1674fd090849312a5910a908995250ce313143463a1e18a0b5424a28a92a28d8c752c2ae5682ee84a728d90d18eaf82d53d26206d31d510a196a292514515512b47f0a29222926198a28a544ba8a5a122e6544a7a2621252dbb1731734251f2a48108aa862129e884a9218652ca48849132a443c7aa86a2814684a9616729643caf0a2ace52d092265483ed452623647aa861092c69c8728a90a94253d57c936841be6fcd194f65ca908db2e41d5105691b2a429e38aa249a8a13927ab18524c52a2a298635253c9c81ca6f98a5454544c664515493d432e9c8312ba952a780df5d468d1b65ca90ba8f72c66f98aa28525450bab128aa860e1a9e30d971391e489aa2988548b64b87702d9523f8870a720c2a4628a7946c1818a5a8a346c868c730c57c4c4b1aa221a1f462b2e163545132ac524c49390ab1c4156729ab17e1c55114f2be55c5148d865956cb8bd85187b166eb86595118ed189f1e4a914b29251432e44d392924c57714b28ad598a258578bf0e20fe39551059b2e5482969c9491752ac869ca629262923560da38aa205f1e432c55b2e5490284afa28a152234bba121434c4a8b221091be0e26387d95ea88a2a861ca62846d451154c42ae7d8bf424a90989522623d4a285254518e2050920c4e469545145272b387a9ee31cab17e5182a465d51286988989432a2a2b1abe81a5332b398b6bccb8568af18e2ce65ca3455131ea524272a482d46caeaa1821c6188331c204a4865d3931a549c6a8a622621be694b198a33218e21d4950c15ec58b399760c524ccafa1862ce41ccb95e68889906a8a8a8784245d4cc9a5149352348d10c6b726c47047db32694d4a72a2b2e2921a5584a4827d9717769539514c5131149515435cd6b))
(k 8 14 0x4c5693124e56314914931298a9e04ba72a294f44c27a5156915f2ee28a244ab4e441c5f8792eaa49862d22a425c37cc5152a2810eba9692a42a4b4a860df2a5454c4152718314a78a95d456a8a17f3dc4c4d5b2e8da921a20fe24425d1b30c1526fa620e5315134e44b031ac4952a78b48e321aa182d2aba369e939057ad21975cc4c56946c4c50f5243145254302bcb6b32b08baa920a965cb6a72b983145cc5fa36a49bd326634db99965c6a4d7af632e64cc59a95b5395f441c7b8878df0af2ea46ca965c19a30c8d18abd887a86b4a8ab5844cb187d99acc9752d22da50c29c21c899be54820d9d2ea0e237c23e6f9752a5970c3226bd86f94f50d695140389bea2975175624a905d597312548a798a0ab62c4197521ea1ad29882365d5311ea5a88d8f720e6682457d15233417521d4318a87a8aa490227a1525d4ab8898ce96f2ac71ad2988b6815e6fae65f4a90df16608f95e54af63156951547))))
(br 184
(k 9 16 0x24228a454a91630548cd37d455a45147aa921451e4514b50b3a8a1634f41c4baa8a668a28cbb52989521634f42eacb8988ad50d455a40792645eca1aeaa2a92be85a454a625244553d06645499ab69431490438af2a5970a95b4a1afa1521992bcb1a86878cb9435a5455ac5a45a41525590d4c515054a6253c7aa420d59755f4b99522d226454af614b2fa54adaa2a8e1525a41f5131863d48484254f186028c81424f55452105a46ca86868f52da98858d312263d53d2f42beba97d05aafaa480d943d7550d3110916a2144c85a4c553c079674429955a44ca8686841d091b25242cc8f88fafa59d510795b4a188f98b0d298b0a76d551286b48d910929ec88b3b56322bd95121e5483c8548df424c5265ed1691b22d23655117d05a8c707932286b323654318a15147c2d4a88cb15e878d186b2fa5451b2a4997642bc9f8558af5cc53c43d9914f4247103ca122125246c95a0a7a965a4579be42842462c5790a6f952bd8578b390a0c59bea58ad364364be834e8da9619746d73215495b45ccc894f2962a443d691b20df2154950dc50b31be48427e59ca79be5ac2ac53cb392e29ec89ab5f42ac718a7a367d9520795a4a49090990d794753cab96914f52c29ea3957644df2a57b06f8c529cd583c8df43d510fb23e16718e5a88916b2c6b4843a9287a86baa8a195152cc8b195f2362be51d9936458c1b2ca9632262a55f292ba8b19135a458c37cbea262be5f4f554459c7d86f87d91abd8a4ada0a75a4879675440fb1bee3ace58c3ed6950d454f4a5)
(br 190
(k 9 15 0x28e50c2d4baa929088a846d150a34344b025ca3434a504b95f17ea78ab029c4ba3672ada0bb16ad398d1468698611b3142ce72ada0519ca2d56d18a86a269c8625752d252c054a425ed6b5d41566fad2a3939079163146454a9058ca92f686a7213eb4a9e0bda42b5a929887a87a93138c3d430cb18a3a623d4ab4540b36655f2c6898b18295690a9362728aba2a4e56d46d3d1390a72cc272b58a5132b189c96937c4e430cb30b797513243d4909f2369c9be4e4b51a225c4c8b496737c0f66f84e51b13e7190e53c53c4392116b2d26f95e54b2e18b33ab486fa922d613e6fa7215a3446649904cad614a2fcc329ea4846ca50c315e0ae529be9c91a163294a78af1322ae58c5282957548451ca7a366f952bd815e6fa62163186175b109f53c1a2d888d9522b4df5a468c46c618b517eb588d8ba07294a4695aa487b96727a3525cd831730e26a5970df27a1becb8c50b396337c12e6895e5489622630c5d14f12e1a95ac25d4f15c7194a9cada33210e25c43ddb06f9752a4a30b39be5adc15a419737d6916f15620e87ad6a4a86a282a461a9e44c7a8b08c72368484255148416ac49511150b1a9e52da92a4454488b52a222a2d4528fb2a5691514253113105d4f5262c4a2a15f624e52a20b55b4639315a458ca90a911a544638548468a955c5855f0f518b2c67baa240a129e80a918aaba1a5450914b05388742461847c62b2eb6a9e72818e197455312aea895f5ac65c578b38a51ca58d5f1315444356d53ce34e4bd)
(k 8 12 0x16b2be4ca260a72f63dc8118e848b79ea05a4af92657a9e30c8a9514843d453ce315f2da8d90d046c62a9eb6853d6d434a507a9c646c29e528c321286ad69c88487194711b18e2d671aea1c6212408b7a8e2642de13271a1eb5aa28a855ca594738c212a596b46d6d147021d4755cb1aea53c55c1525ad751676354f0af51d694353111b0e50538bf5d51b2a4870429753ed5128e9882beba95138c639ea0e357ca3a262d25cc2a5472be0c5ad22d88716610a7dac228e166ab8baaa28d8c74253d)))))))))
(vacT 110)))
(vacT 103)))))))))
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
(vacF 131)
(brp 143
(vacF 143)
(brp 151
(vacF 151)
(brp 155
(brp 99
(up
(br 167
(br 121
(k 9 16 0x17d1a62fa6282c48731218a64d7712d2517d30a30ac4975504494be8c490e0bf625bf1830bf1d2c48cfaea4fa6a30a5d492807b684e927d352e432e0875bd931912ea13e21d9730e67d5b4d41bf67c708cd56cc9a9aab82ac57cbf354758871c20bb9592e2625252321aa9aa122de61cbb8a397764c24c53b16709463223265dc6999956417d64d593554906aab21aa5fa6a18a27c6c8589a21895dc2fc58ade6aa4a0ed24a5885e93e1466c89a9aabaa1204e8fe648b7847b26589d62be314a6949335c104e9920f6354bb9c2335950648bd3f4588ba9590a12c4d30b28e121caf85093e9a84395f13e11e284fd04faea2c467cac8d323c27ca149462a325caba0b10bf0a133470a827e8354bb870b6ac982e4bb9a661c84870b6ac4a1a09f015f67cbf294c9982df9262ea366c38608d11a6c9a8e1756dc6fd9330e53a9a0a5644ac8c51d21952ee7e8c53342c4628b28ca9fa314bb99a13e5dc629d2c382eeb294a3a47585899aba856c49b3e1fc17d3545e91e285190bd0be9a2588d097d3122c4529aa62a120dfb12244439622be6a8a08b12e4d34956904e90d2e427ca3831265ca398a849aa2ca17d64d790a51c224c53b16c88c08d51c2172354614e13f435451ce14358328c0c19466284f97a9a83146aaba0c5364bd4943542e55d06ab265d5470a5064cc59834244898a6a835547384a30b91253448743559086a8e65c385830fe1421351468495a0ad21c4f9722f8a08d502f44caea868c19610bd132c8a6a354ad175165435470354a173c24a4eb02c491e748439bf18b0fd6dcc1abe15f2e4344a55942123446f16f32643a821d22f4768b914a4f815a47b221265bd5d0b79561cf624c199324ca5354bf0594c297d3b5110c2a8e222b289f0a32ea5a4d543457c3b4af93e09f61c5a4498b4ade325a308315628c4985593ec5aca355250ab0ba99130aa3b9e0fd5d4ca830eb293e21d251f54133551)
(br 171
(k 9 13 0x354768e10bd1c2534cd162ad8868768e123c6294e29a374708fe1463a428ca72de1d2384a683859729c8f0929323b4a68e11f60b523ce91fcc306692126c588e90589d63a4768588e91467089e0cd242768326be9325345e9d21792d23145a50d64cad9633848f24c0932f43f4a68c53341265e8c92e4264ad83045aa6a34c8f30ce91250e91469a8bc90d0bb3a4c909915b534d515916f2ea5c53517530ea697a788b8985544b09a12fa928b89894d44942ea619d233414ed9a420d35bcbf6545c45e89929a889da4f86546554d14d2d226ab1b7ecf86ee073de6cd870df94603855d625bf67c05e97e758e9186b28e109290d5448c8e1565a35bc6f05d9d21974949a83b43a4cba4ab894d68c3841dabe94d78d5b0b892526acbb66618699351c23c426ab883f52529217a1cb5d4c31fa9aafa63438469a9a749620fd64c346868ba9facb8384fd5bc65cd1ab60fb3744347e860a6a534e91c2e582b28693565db36240fd1525e8494fd3242a28a817acb952545250c88c165cb7a6a6187e8c32a2534cd3a40cd1a6434322ba97d3a52502e5753a53515114a3352165c68c68c9b1a6172654e9544668c8a4a48597366c38a89215bced59487)
(br 201
(br 163
(k 8 14 0x5d43a460c38474afa306c29fa5044f87b324504ed1ad172e09da2ac35aa097a74874a220ab72cc19aabaaa20d51ab6b55117507690e5d5212fa7e86a85d4d51625f4e91c28aac2222ac94d0c49753146a8e903554d3846547097d1b3534e9454444544a68e13a50d06ab2a0e92f2ca86b5952fa5e8d51c2a883857d1955d5410e119a1d6384e9534fd5a42fa6b4bc8c505ea123342acca936ba9aa0b13ac6a8ed19a0d12f2146559aa70a9a19a179534768bd5d41813246ab2a625213f55d)
(k 9 14 0x2f83a47699a384588d519c08f3a40e9505953f492ac60e12c41fa709aaae823ce904d9aa3f4518e914d0cd1462c4fd23ce15a4930384a30994343b4c191e5383e90d18a2d24d8e90b10a69da384791d21633b47096a479260a69da6687e9c205a9c24794d3a47f1ec0c19d2baac206a8ed3f5950d53855d0758d33245e8ae8fd3856909a9f65a41aa7dac24942ea9a8d32d23345a48a9c27484d4709aa4944d4709d25195626a49426a1aa3f5751c2b0a2a175584aca4232a1927586285e9fa7487e9c2b48354bd0768d53f5951c2ae8f6bb8534518993240a692a2f86a8ce5d87f05285b28c558136339aa3f4bb0fe534dd3ec534669953060c192a34c669fa5e84d4bd08f60c5bc3f58310ca682f88f136314bb354f103d87f2f41616549a9fa648324fd18a6684b84798a34c5bd350b7a6a5ea1274815666aa20c18faba82ac5eaeaa09612422123342eac197d1f5515bc3547e8b9574a69da4f83e8519421632ee574fd29a7d80975445bcaca125dd3529a5e8698c48c19892ee9a9fa0a6a827e99a649d20e94945049a94d3f4494a699a0b19612ee74a6a5344d4a09fa5e9e206eade5453529a574162a69892ee161302d685e56f5dd3506457d58cb494d504fd38435a62551135074b123d84d5892fa58832e74aea0b2644d59fa4954158c24a5f551058a122e4e9222ba98524aa08c49950fd1913a5832ee9aade1faae94d3b487))
(br 221
(br 71
(k 8 12 0x18630630633e1a66558732e4f8a6a8eba9aa0a3aeaa8a1a1512e53529a5e851d7517a334a69aa0bab2e2e25958743429a8a90d34c10eb18c48bab2e61d514d4c33a41d2379d60439d20c49d243aea30eb0a6a1755945d561484a686a8fd0c319aa6aba17d3a460d952e26ac4bb2e28e20c9f10ecb8d361c1aac594773d750caaca60cbeac22ea0e919ad2aca5f511544ed0312748379353558758445461cb1afa88833587069b7e0c4b66a39ab61d69534e1)
(k 9 17 0x1750aeb12df83757524a3845d421c4fa4a74b2e0b09fa4643a46ab2e335751651352cab08354ad1da51d75029c9f1aabab2ea884d5af1c22a21111faa8b7eb2b56c18494acaea1923545ead23842f4708b48e14343845f1fc26ad48b08628c49fa1fa655a95d5210629aa38405f6bd951c27eabae7aee0fb1fc538d9824a7493517c70b2e3223ec7f21c5f45d42951160c6f58c1353ed510fb5d58330e5dcc59ba1fa4d4f10ba94d3f43f4b93a4574bb8c19771ece100be3eaea0be35661c6f5443f47560c06f31251d83316a895d26430662d7530e5a54d0aeafa5dc62cbbad2709aa30c37ec58b2b0e1ba0bb4d47e9d205d595584fd48470815e629aa3843545e8e13f492ababbb9e1aa0fd24a0dd1d22ac43aa2b29922c46a99a2945449a9c20e11f42ea6a8fd24a5082a23d8ab51c12526a385ab1ec55aee18619a3f45ead20649722b565312384618c48c356d5121ce917c3f44943f4d53c45c43f45f37418a3f42f11526a274548325653f45f3a49f65ca30dd26a37e19ac3a9a1712ee78a4a0d31625351524a2c6182a8856d512c65dcad4d4e90d9017e7eaca90827d514d4e91a61f617559461cbba6a74ac21351fa4655d2d21a6c398353417e74a4a5e82ee624619d23f5750c39974942cac4b7eb194d1355742ca28e0f24faea1862e5893a4624fd09f2ea18727d71495513b426a624a69d214d2c4c49773f4e11693060618ab61c3a4bb17c7d93e0b0aa2c18b297d31214d5a4be9c21267e91961d470126698fd5d52110d24a3f56902bd953f49a8e15757735467))
(br 231
(k 8 12 0x589da385890909dab29810a6b0e385471651aa0ed222c4aea17a1212a2ba98b3b4bf1253b470892972444b115d0a15d4d567d5f1752c62a2af85d54714d15b14d51d7557d9f30c294748b79d61c258c4457114715f3a57567c6f0132ba9aa1aa2ea6e8e92f47082f4a50aeab23a4e15bc6f0494c35bc1c2618fd14e0b29fa5f926bb87089314e37b1605c4c49c2a391e2de2ba3854704d470ba62faee61830c5883f4bd29a6a9e214d30ce90aeac2534e11bd5b28c65cb185dcaf8e12224194d6ac624ae98d2ea5bda30a6aea15d625bf18929a0c51f66a86a8c51353ecdd14d3a57557d9f1890e91bc1ba3a4990e90fd18aba97aa383f4d50e92646044d462aea5e8e15dc1aa5c4f116138426a544bd1355c4709d25355b28c7b)
(k 9 16 0x2c4708dc85c8a5624ca8eb5d40b194d2ea769265f88762c30c888e10b2abe3841d2dfac6c4827c1ad3a475926afb5630cb1aea0fd1da6ad890544cd3b42a2869150d33b43f4b13a5750ed1a61753b4624619d2b1a4a43b2e31251c3b49f04d9891a6768e90de32e61be60ed20c4d97e1861fa544908d306e5754449299a76866959384346654c89890e16ac30c7085ab12cb8f618622a4945b34ce921d6f03ac76b56ba864449486982cb94d0e951c535b312510d1d63a41d649af2a6b56b48a69252ea191076926bca9a49419a768eb5d5ab57427c3f8384c08cd53492abeae9750624fd574ba9724440d3534889c21ab5342f5253a56924d8b04f870b567e86a8ed1d626a504e95d48883a4bd32a1dab8a4ab7830c6aa4a384090aba504fd24a768e11412924d4e96241a67481d2bca6aafaeab1b3e07ead2385970594fd1d24d4ca89f3246a8bd0c295d624b09c2b787e9251893840c51fa4f88765ce90bb89b30ca719f24d8b034265575135644654dd0c33a40e954589385af06a8bd65470b56b782cad59d20d53c426a5dd9515126a315713a5750619d292b2ead820c5f9fa49427ce90544fd06693eca987544b7ac207d1bc3a8930f6bab0614a2bc993546187e9613842b6b798330e7bc7bc5bd8b2b62c22bc66b064f8d59255dc470872ee1c21ec6ab0662c9b7dca3))))))
(br 175
(br 121
(k 9 14 0x2d4d34346283a49f4d44e4a88b49513446984f9b29285348698b32a5dcd119d29a5d55d1771aa3226046a8b786ab564e97557435551494cd5640bcb3acfaba4e467d8909c9a22d416acfaba588ab9392ba1ab1a6ae93967cd50a6b3e0a69fa574956244e4b16044f41a29e818a5989e91e4985a8c51663faba3329c96202ad5d4f4a8ade6ab16292bb9c20fe35616e2658b17c1a45885888647816acb8a895d1fc8f1ec5d43f57905a89a95d26476b5611e4d58b09d13237ade1594347e85d56f0bd162d5aba2ca2c49c93d0548d2ca9773b47f021a485892caca9816ac60437b66a39061bf73c13d67c182cf9572a227b7ed18cf84f47694d6246f13d26a2ba5889ed584f4ae94d67c302312a8b9ec582942c4b29892d569062b125955105d559316eb85a8b12eacfabad591e499d612619f4e4a8859cbf1722ea59cc51390b9162c491eae9da2de17e1aa74aa21596b46aaea55d350d105e9a6355750d555c344ba8c4a8e55d5d04f8c59aace8294c2b1618a75b12312baaa204f8d5316ceaa255d3543417a0b13a4688d565c2f55b17707b106cf810623d9f2c4d59a3316418d197ebb89618967c6698b1aacaade35633e18b2c46a868aeed592609f162c585fb460b167dab5bd5d05d5ab1c55bd7717d21ac48294c58be1265bd77355695646ccc48d503a466ade24cd562d5149509)
(br 171
(k 9 15 0xba8e90a896f4d4a697516f334c30645512ead19b35941865d8d7af66cc2ba34cfd0fd67c574cd0a6986749c2c089290d0bcb2232234dd312565c7f067d7930a499752de619aa2ea0c3354bcb7ea6874870b125bc2ea749621c26aa1a0cd2ea19a619d292b4636e32ad183550d24acb830ce90c3312708fe030da35454d26a494bb19521a1516fcbc84eaba70a16b9ab216227c5d49a8be89d494c305c591312092b3e5890e15d0e167c7691e61818674a4a13e2c46aa1acb84355924a62423c4549299567c2ba589952b275af2dfb464986187b09cb126344388a847a4a61b46186b983a4ca98667c186ed84e51505e9d292b3ed184944d83a52526a3b48f30db365c0ed23cc309b07091e3a4c367c67cc48e903a49f0f6cf83a5251da61af2d180f22d46e9d226cc35cdbf1fc30c6bd91076b3e0e11daae892ab2588d509290e2ba0fe58b3e61b4621a3b44945e47f30c33eae83bab2588619aab9ade0ba8d518a6559f57492a168485945887b3243f4c49c23544d4c30ed0e90b93b4252be9c2588709aa1251d23847691e6181fa92af2615bf18919a38424a26af1962cf8768928ed74cc30b2af21357cd8130adf83b5e30ba9fa435892ca0aca1a5957930a2cac4b7e27b2e5ec93061b6e0c363430c6c8e11dac8b3e0e95644d4928ed0b13f42fa708c31d294b3edf8384fd0ed43426a768748cd494c30669da37424c5b8568cd1662d4fb21c3b46e8b57ccc309297a3f47690d2e4e95943842ea4d5090d0aea5c89298674962cb8fe30a5d44387f0de2fcbd8588768c323c1ec4f0624fd1da589350569d23ac6eaca1da1d2375651c2ed87692526a6190ecb8769251256449a87e9350e90c33b5254a59f2ed63)
(br 91
(k 9 17 0x29a3028a83d8b91420b91ecfb3f44f43ec4988f3f43465ecc098b3ed4d334eb03f893017d8b4f44f4b1284bbaba2d42cea883458b4f4b1b121954f49a89ea2ab08454b50fd21a68a220c58ac8cd655cf0c099a1aa2c5596ad5d0c092a4f43d8ae98b3544f4c3544b4a9a2ba56ca683554d5642eebd96360c0b562d8932a5ec62ccb98358d3d4e4e107e81ecbd4f5251f61512c65a5255641754f56309eac6292bb9f6151354648bd2e63649eaca564564a89693556313e16958d77494cd1512c61634f48a9352d4e10c4aa22a22ee6aa2a1ab32eaca6a0c49aab18870b52fa5a435662c5f10e5eab292a1229a2d2564609751592d284a1a24a4540c5876478948beb18b4ab29e8212b7ab28696a1392de1225d55156449416a49a7ab185aa126a83551526a58ca695a159252ba8ac82d25d49513ea89924a52529a6698617529a3d86f14d08a8cd2547b19730c7f0b107e93d2d58906697616a499864782d5650b197651c6acfb2123d826ab1b2e2c662d6f30c5f3ace9)
(br 231
(k 9 15 0x2c63ac354768eb076aca4e4e124a29a494ed2c426cd56a432a6a892962624a562c142454e114a0fd272709092ce334928963aced2c43847e8af13d26cd567c1ab6044456367c4f4a686aaa21daae83f5630849e21aa70abac282ba708eb2c4b2b02c5b7e2ba544b883c5755641255ecba962848bd9bf3ada30ed0ba97b67cb19aa3ac2c66a87e9632725885ec6053967cc5ace708de1aa2ea848ed03f47954418962cfd5740b54f57b4e4e142c5640c2a4ab197b6bc2ea614caa122eaacb466cc1d2565252160c49954f50b4e58b75c604d984f4b2a72494a68535512ba494494a693d2ca9c92642d8b59c5649e8ed0acaea748788e92b2928709752baa68ad87094d2b6bd98115b27a59c7d86547f3a5754e59f30c27a0b55ec831f6d78bb827aba99a385630fb1c275b562de0d51d2caa12111434a6ab2d1868c6ad6f2e67481f6a89922f4fd17b1a32ed3903a5512bac493903c5915bc5daeab18186355515d4b09394240f11d23ad7568c3463ac619b36742ba6aa1a2c674ae6ac8d58625596fcd9aeeeb8604848eb070966109545476cd7318132a574575095ed6709c8ae8644ceabaca93d1f6ba9aa5344e4eb13918a4f48882ec66b3a29a5756717c58c5d49cab25984447f3ecdd06055d5348886555d0b9ab259d4d17b3129ea72708e18b38cd5d42725d4eb68c2ea5653d0b94d4a69860c913d26a618fe7d852515424e967c7b)
(k 8 13 0x17a12530cd113d0bab2a66989175068ad25754d564c889719a2c4d196757459d25424d50830d509eb8661aa21253541265e97213d5d4c358c4d4a884e8c52a2929610b505a559292cf8be24a5d5633545d48a8cb99f4d4c3424e90bb0a8a4a674ae8cb8b15d4df92613d494c30928b50b1186baa7a624b90a8aea3526ad61424ed062cc4a7a7e94d14d13d29a334434668fe16f2b415958d752d5353a4c33ac19f2ceae9510ae926386a8b16a696316f2f660432a868b518b455890768bd986a8969534e90b510d5449a82d22958962cb1a7a31215d2a24990b62c62ccf8d36054d3f44f44f4b51da2a22d50b1692a258cd5444e1)))))
(br 183
(br 172
(br 146
(k 8 12 0x26c6293ec9b9615105c96e5e99a1931864385e8cd13a3d8ae84a97a1f66696e649d61b234c1bc4f8bf0c55dcd50589a23642cc55b16379773544b0314d95dc2fa68b121a60de27d8b2ee6aad20438be29c479a618b2dcbb8604830f24f9b25c8ba8528b113e6282dc4fb1614a688d5544cd066aa219aa085faee1924185e8b914e3d9d6798274f316213a6486c97a3421632d25a8c11b25b9861b5224c09692dc6296a17a608176a093aa89d60c55f44e82e25aa1a61865c5a58b2ee7999535432a2acb713a13e23c1f43985f10e5bb2e13e2dc4e8a1186a88cb88f020dbd644614d4bd4243cc2acc58488ab32a27cc590631411e3ec55aea11e27c8365cb70c59560a25b8c31ad2e2648d509d0ab364b98c32f551334e9)
(k 9 16 0xbc9a934a1a96546fd79385290c495119d0ceb26335a54a4f15d4166a88c519a3165dce13cc15ec98a32ae14655c8caca6e85a82f4b50a896e2d2709aac983859304e82dd9530ce10c58b7334579f6a8a220d51a61aa70b1667c7585a808f3558b38475abace80c599d274e11d6ae96ac49e60e10a0b265bb4ab0a7a01ec9b0de708336624c5132708d92dd5708489d624ba80b52dd8930c5d52934c4245a4d538417aba8519630b730cd5544e90629b22dc186505513a40d118666b2a70a223165d475875b121aa16a5d5c13121892ea2d48714e23cb934c282ca8849aa7084244e8d3704ba853b2e628628d515d2ca6744257562c17aba852aca75aa279a1a0314d9384b70eb1ba0b11867096eab85985ea120bb2f40af675934a55d06fc61b22ab9c26a811e28cbd3c41d530d752d416eba85eaa2bc85e8dd1b208f64cf10eb0c3172c482f4c31d6baaa2a0864c2ea478b730c18d20cba8b50ee4c9aa86810613e5d8ab17c5f88f64c23d572f5093a401e46f62d5d35453829d935042acc985f9aa2f4748a116e64d8b17c2dc1b2ba98962c7310e0872841aa624508de64d8b12d0905ea822d453823c4fb16ae9720a71ec3785290e2dceb3cd35))
(br 117
(br 171
(k 7 10 0xbaaba2a24a58919b0e92ce618b15c42323855d1733269ab3e1862cad198917d3125957b030d6526ac880b521cc31dc7daea67d9b6044d4a897515117516e32274a6acd82a2b38a89293359b1ec2ea8a85d44c94e21c5ba4a05b894b2e439d223d9b5d53530c0c93f57517b03248765d7549432217e64b3617ed184c82f4528c966d754555159595)
(br 168
(k 9 14 0x74bae1413f4b09c22c262421d8b0a50cd495953b417132a928e175c378264b88bd1c2748c0859dbf0ba97b3121fbae0b3985264529922f547654fd1edcf0fd26a0f13f4ed07e936cd862c2ea4d4c908f385953f43161ad26c5db2a6485e9da92a821711890c4a4ab890e0e1625bf58c16721cdf992504792422f46683f90e1323845eb7e1670fa64a8e7e84c89d0fe1bf17cbd1c274b2a3db2617a2824d4284bd3a412521cc313622a1d21e52503a43cb2aa09fa4c81fa448cd1cc54824a5d83d9faca98127432a7e862d710c315acaa4a3caea18628230c990c30ee24a3f4fb5d47f125017c792747b13657992312314b083d89aa827e9c25b89a864b120668bd1fabab2a1fa1da2f43345e9faba85e8874958b504494c49750b39323de17ee7aeaca8264538ca9692b59d2ea17ec4b16b283a464a6a0c92b4264548ad1927685f98ac4821d8b0fd0bd4d421d256554105e8a393221d9505690e2f4dfb16b29061da13514a438a760411eeb8873460de0fe2948766c51c3f88764d951ecf3)
(k 8 14 0xca9fa768e119507e9da3848764c5947096e0b962cf30bb853b2a7e93d0c52ceb084a58913d5840c3992aea424f4fd2dc0c95d5950c48438b73f5952eeb0817515eae864ad2ca9fa3a5290fd1d29eb260588fe2dd5d06acca90629cfd16e9085ba7a79a8e2d2074a1a4f56964cba8332ba8af2dc4f4b38c49995d42c45e89e9c257b2621217e2c4b38b72740ca8fe4d49d21241b261420a13f4cd5d4f35744d4709890c596e08f30c5ea6aba83848f0e12dc17ac89670ad39ad7b2a62c5e96e10e47aea32a3845e83aacfaf24f5bf2ee07b13623dd727a0ee23d672dc5749e8bc93d4d417626cc917aba90ec99fa0bb14a18d6bcc58bd2d432a284e91367e80ad645af316ba89b334b70cd1864785c4c917a1ad09b5d4c91292e27690ec9a4ab184d4b70c917a7e8668fb5dc0c99fab3b2ab490909aaee10e47826c8764c09b6545e85a89b5d4fd1af356929352dd6358541)))
(br 132
(k 9 14 0x315754a434a948b70d5352242bbac234616ec983159d2ea34d9f3cd5d032679b12ca8b8a4a1255c561070b36336bd8d506aa52252e3b121ef5d492ae21aa59c90b2a10b1c224a8cae20254f113e6a8ed4a58967d5d019b5d4c33a5950c48e12fa588708cc9d2b88685d73360de186ebae6bab3e9aaae31260c6549a8ed0e12dd5711509f6258b2fa60c35aa39832faf78b75d422acaaae6a8354f14941a54957105f499306c499535431235a6198b454e10c5aea768768bd0890892f47698613e175306c896e32a2ad9362c33a6b4be91e64c5b8c48bd695634d4e91253065f431274a6a09a9d23349f0f6438ca8869356243a4698ed0bd26a5593e0b48c92fd893066ab1679aa219519559c5f81a626cbd574544fb0a88fa62cb388f3b45baea6a85b8b199f23c5f4cab260d358ca8aea17a0d695aba82f476aea4799362c2dc65cc5b260c9b9acb9735d5631712fa6555b4d4b09d208f34c1ab384951aa15d2ce699515d4ed069aba1eca885a8e908f2546ab128681cd5d4e962c438cfab60d309562d75575353cd41)
(k 9 16 0xccb5e06e992365c162cfd232baaba2ca5041fab2915584ba87984a48cb3a7e8505952522e23143cd29282d290b232b0abaa395b1970b899224a7485b874afa6a8324438b74440c9644e949565544136768644ba9da3c45945dd6106bccbaee7e9195d5cf1ec3165dc3f0b89da354788868b09973f48caee6fc7b0649ba1512f43f4c93a45445f4fd3b48764c27a594594b8a4a2ca5c58b1b132e3f5753a4b75042ea698baa6a5441a262525189354f10c4aa25d4d08d33a437ea88d30f11351513a45451117c5d492834cc4a527685d4c4a6a34cc59d247baee7854419aa0a4a0ad182478a1195054b2aa0b2e62c05517cb52653d3a4b730c07b494c914a2c45e826c8708733422230adf9892ee3db9e0fe26c26c5048f1771fc7b64ced1b22dc32eb885bafa17a4945c4c18bd0c323c3f8f632630c870b29324946196ea884d45f0bb8be17e1fc8764c0fe5e8b118634c4391e17a0a92f53509d17a152ba8d9494b7504e92e56302d49d62435aca84e8b51aa16a3548f6254102c4d36243aed496902dd3d10e2c4d30a72bd89504fd1831e65c427a27a7e8e950426a79ae2c98619834441953f55d1d21833f46a8e94540d53f45298328c1e6aeace3a50d0768dd4445285ba2a28c529856fc3cca73f474823dbf1861a25746f3553d6255103350d2ba948aea82bb9570615693f49a8345892c21fa3cd690b502d5953f479b1230cb0ab69e8be8be9fa3740f65798b29c0cd3f4bea2a0dd6253d34413d35a655153a41894f5152fa4351130d516043064d4ca9fa1891aa30d852fa8886b535135312479d20b3aba6a84d5933a42ceca99130607496778d7d06fd95382b3abac48df829c3b89b1ec5b95e37e21c6fcb723d933f5410c981295754164cc0b2a7e86aa221290951523a4fd504c19715853d58ce1))))
(br 95
(k 8 13 0x2ce5ccab95b01a653b1679ab20499da53ac63ac2ae758b995b141216b3851aae849631bc1da498558758acb566546f07690b2ad9319c3a4a301fcad99a34c1a63f89294e56d095741aaae9592b69c9e6bb83a54107483f4a31753cd415dccd15715b4d455c23d412f44e4c18a495b2724786249313556d573b449476812669abaa084d55b55cf3424434928bd24cad9a615b3149a8d335417724cab9a65c8bb99a26a2f46681326a8bd49455d35424e95640c5565770b38c921cbb97675b3e0e92aeb18495510ab8fd24a1f8c9956b18f30fd24a3a479aee66855c9298a34c2c64ca6a1634d4bd1351891895749aaae32a3141a6315952522ac4d9aa9c9da1891575f5512ee5045dd250b995b54535062b1667cb99570c526a34d5b03f98a1aa314d35dd5d3cd091632ae2f4478083575771fcf33adbf)
(br 207
(br 71
(k 9 16 0x698cd26a6189e98926a1fa669833541572825c97a3540bd3045c4c49e29a9867484d55705d4e92a49aa825746249a87f08734cc317d306092a8230c935c450460cfd21ccd3b415b34cd118a3343cc534798c33440d35749a8ba8d3534c315b28e579aa7882d4c30bd3146686183c45a986b1a6a74ab20929a2334464ba95d1a66a93556c3141aa5d4c543547061a4a26a494d305eaea5ec314f3136c488596755d894a4a4869a8215b5d535031529292baa8eae8c4a4a6a9e202b52951d5d26a50431242d5d26aab818aa3aba798a485889b575393b4504ad94727214134d0d22a0bd1aaab856cab963315594940c31261f8d590eb182b6619820bd1dab8b22aba6a74a1217b574504a4ac655c3341825a9750624bea525aac65ed3530c799d60b4963504ab8c324c58c334ae8ac94158c932ae1aa3f46149e8af1d462ab63c8282d5a9a0c3962a693957427a9c8fd0575391fabe97660d630bb29a0a35347ea16b38b18868fd2ec2b2c298142d571bc3029c8c48fd272b480b495d78d9d1892fa57593504fd2222ba183564bea7a9cac627a282564a6ad23123127e862cc897918b73cc393a34d4d574159574a094d73c3f8bb051b12564a6ab69cace06a8a3575291852ba115674ae9629c9491291a118a9c86aa92be9351811a6a68849692fa34c167574bc93aa68ae9791324250d26aacaaedf83cc9c8fd5a44f45a43065f4ae8bb64d413f49c8aca22b184983167eaba8595b59c1a4618bb163186cb869ab61fa85aae4382bc5a8534c4a7a16a7e9156041aa504504e9435095a418a4e8d51a66045e416a58b020d9962c494d61cc986049d06ab12848d359cf305a8a12bc4f4d33f55d51ce1)
(k 9 13 0xe951d690769fa49479aba1751460b9314f30629467d9b215730c7d9ba05c906929353a469ab2018a74b266aa923cc9286981465d9aa4957b09b51d5d019365d75354928e90c51a679aeeac81d29c8749462721d2518bedd84959705e8ad34c5f26a79ab6018a4d52565cbd3a42a4870252868a11d2c48baa6aad90b17c21aac8cd1352fa484669da4daae848b183c5210f2ad8b99631bcb38ae8629aa3c8b122a9c91103355d504fd5dc29a788eb51c0fd51ceb02baada72bb9c223229a7e90b1f451c24a6a8e120cc51f6dd8216a694a49461813694aba494948bd0ea2fa1626d5d26a848a684d575312ae88589b4e5593543124e50913926aac9ba10d06199aa68a69413f5690a0aee2eeca851d3d177505890b342d7b2e659c4995b5355d04557710ead89304549e942ad95960d39384a3021c3dac6c189328e1255740bb8be85aba106a3a120fd24a3549358c21651d5d0a3abaa686290b4e5593c424c0a0ad2574fd325473ac75cc181793555d4e47eaee0d129a1a22d4fd5a4604302e79793f55d51ce164caf))
(k 9 14 0xc5584a4b0e908a4aea0fd16e2f89b5740bd494ba9866cd7b316748bb83a4d545492ac23560dd146498bb976bd808f484519aa2dd870d5aee64d7551d5d0c317b1ec3a4a31e62f628c4e4ae9353cc831972f64789b56c34c668b90d50bd24cad9d23661d2334c33c41712ea9a8ad8872f4e91aa4181754d4e930c30e5edc7186ad90b17c26aba8669da4daae8487d8f65dca69093245e8c30b710e11e498ae93d16e2ea59c5e9faa39d634c6a8252ae9fa4940ad6243357149415b0d351d753545c5255740caab66aaba9ca122ee59c5dc9328e758655411255c46ad7703daeead86a86ab26c1ac67880c34f561060db5504fd58c32a9e8a32b62ce5dc9ea8e2ce33458cb3a7a5b8518cd0cd62cb3a9a0cd2cea68c88a32ee2b6b3a8232a1416556319b28e32ac4b029e9faae85195d2c626a1aa30d150991a230cada7a5b8ae8a31812c62b65049eb2a688b185c995146b38b1a7a4c9fa04aa7a454a39868886695d18918356c60d47604b3a9aa888a862428d7756d5d2fa5342a25dd15167534b1b0618960c56cb19a22c6312ad96a5753d4e4e12bdaf)))))))
(vacT 99))
(vacT 155))))))))))
(vacT 145)),
(brp 145
(brp 123
(vacF 123)
(brp 103
(vacF 103)
(brp 115
(brp 167
(brp 99
(vacF 99)
(brp 97
(up
(br 116
(br 120
(k 8 13 0x4b85eb1a1365d55705a4bab56634a548408d136ab9632a23a93b5f42fac68d5ac6a698a08f5d4be9710c511e1b25cac61712ea5acd954465c23d5b0872ed572f535061dab17551d4d056c9b1632ae2c6c498aa6a6254414a0fa65452ae22a45eaea2d54104597110e508bf93623c1365d97130a1f49b11ead826d7111ecbaae15b5c4bea9614226c0eab88bd25d514d4fd0a894107e89b534a8aea3a8b514a2d629415b5847519717611ed5ae21a5624b88ca9896acd0a9a2f56317152d354342fa5d54105d4ccab65f4c694d5c5570b59676545d431e4bb566057104b9722950d08d14ac6aa22fa195295410b119214a25cc55c418a698c10c56ad4d5a525)
(br 134
(k 9 14 0x31634e34e5dac65440ad16a3691e698142244bb5acc5858c8b0bb0d916a49ad61212c65d8b51ec5f06c9265f82b45a9a647b9e1632ea2944c9fa484b489a9512a40dab48c298b3f41224848d2e4484469692a414226cfd12258823563296545352827e8b2ad2569a615214d234baa425442a44dad22a20756254d14d1422f44da6ab19b23381ab2ed4d3f45a4a90bb1529a89a8d0ad24848b02d5953f45485a4d59763125a4d95341367e85c44f2d4488a914d2e25e4d94d56305d4b48de2c6604909691216845f175058a9a505a11dd6b1690eebf829a568da15a5d4a69fa484488b90a09352ea2796a479a6cf858ca5a6a0508ea9a94d34c1fa459630992a52f2a232e05e88d3644887ed38b198b4bc9b0a68b19511a6b88da1da2d4588bf9a71d4a6aea15165c991dc4792e0ee1752e2a8941175242a6b4e2c65a42c62ea2d56117c5d4b18ee9aafe16532a62cb49fa16558d4d036ac69a851ca94852f0544a695a06d2eab894265c26a5357556cd323d87)
(k 9 15 0x534a8817a4db0e988929152c61d49d89889da6ac388a93530e58ce12d460829a7098b2ae4995b4d4a097524a7e8ed02343aa6a6089a96928259cc09fa5685c55722a24a5ac5049293567c26a49ac6278a08ed2922ea9a8bca2ac396a69830461cb517a17d55c5eaa236535034cb55f426cbd494324314314b5b162f5652ea0d5b16b88c4aa20bd34eb8aea0bd25c2d2cb95b0adb4ea8b0ebea621575c4ba8a89c22f45d5990352d5b92b8821c9358c4bcba96b5458b4d42aeb28be85f5713322f5bb5a42f44696910e32551494fd2e4544152484c553455ca881a65a8a904796a2a4c559451d75484ed049b1616a324c68bd29a6297502558d2ca2ca5a5ab62c69c5497117a65575504fd07cb1a3747e97d2b23843bc7e9510b514d2a5ab17d0c3952a6a8e398132564d31c23f4b523d150548b13f41c212eba8bd2d46acad8bd3f46ac4b94d365630e10ad12e2f4fd1b2a88d08d097510e54470b460d08fa2f88711517a3f4ba9025d85d4a90bd3f46c85a85697518a698c123c5d45e972adaae9aac20c5a6a594baaa25a431a365350c691a2b4384dd4556303653558c69c1ba2f4d962d510dd485cf0d908aaea1e3396655750bb4bcbfa6ab19210cc9751a68a82ea628d34941a6be94d455bb5a59f02c4c51bc65c4d4adb866cc5f17e2c61a62d55b05d8a916a2fb2e43834c4d59717c5f84549a8beb182b46f17ed192602343a982569a62ea4545d5352d48f55d37)))
(br 146
(br 165
(k 8 11 0x21a2e4788da13634cb50b09927e8be832ebead278869aceab81b24e8d58973258918b6acadb12172beac20c5acec4aa22da0e5172cbace12e67d5b504b6ab663c564c7afa5dc5dd8d12e67cbaab6869612b2545e735665d8b2ce43b4e07e972435650d91faa08be85d4a898a86ab21822d48e8364a898a86ac22ba59486832eb29895d45857d315cb08e85c992c486957d09d35656d895845d4ad9671faa0823c5f45ab166990d0bfaba5d51516a394664cf93a332d2afa62ab22ce28256c21ac5ab263d75545a726410eac9412ce0b4b96478c5169376b3afa17f17c628993f44e95916a47a1a0a88993f4970a89815649d18209713a869611726c94e1ca30463c8f34c57aca544604a893a31e584bb8bb9692445a8d963d0d05c9592d23382749116a57b16d58608565a12745a4af29c6b02ae729751a62bd7d23c02bd8f32e47ad2be96131425c5a46715e2b215e2d56923d0d56cbd)
(br 171
(k 8 12 0x1953461e25f469ad64bcba8c8afed996b29c67cd389bb464989a8b125e11d2e4beab2cb8728b11a626ebaab62323245d45f03f1190cb90e9a92f17cb90ba96b65c534a89ca2d469ad64980872e4d35d55b23daf05b5591975d43f4b6a5ecc85352f162788534ca95d31ab885f9595fc74ccb95b5d53702f5352d25648f5f4a119f14e08f2e4588e565c2b26359719729dbb16532e0dcb325d5652a25c8634dcaa278ad6072afa5d56d6cd670ba8f64bc2b2cf92f1bc2ce8c9590979672764eac22fe9b8f11ac65cb38bf97704e8f6ba96719731e97b6617229a1ecf15aca70e513713a2f463cb15d42fa9d9b359c2ea3944e97217a5ad694bc17acb824ccb94d68c6fdb35fc6cd7d5648f0932b61712645d5192b24e8b885a4ccab2bf9752b69b817a6c8bb98f2fe4e94e56d612fcc5)
(k 9 15 0xaf39e6ad6133e1973ac6cab22ce3145acbf9762d653862dfb16774c13a324b104d9724349565dcf10e05cad65fcbb17132a3965c4caa825659767c6ecd3847873c8f2ee1ded38d6c58b89775fdab43c2760a6acedfbce59cb897567c2e2ebb5614d2c44dc9d94d564312a6acee7b1656c8f0dface5dc3565d46ac49ab2c595b19dbb1712ea5dc1266ad9f062ae25f5592eac5862cd9b9e312c6aced38c583698a13a5e8df8bb0acbce5799f4dc18962c9121e1924659f0624911ca478cf98a3648697e19f62c869ab5654d5fd5d15931e59c63cb3b4e13a434ac96717eb58338b595e12e538bb4bc0e523c2ba2f48f56423d6706c84b8af2341713f49d2e4a707e8ea31a3f49924d2f62c6346c899078b2e30265daf34e2ce4bcacb163882b4b6a1e2c22e4fd324694604bd19706c9266358b65468cd787e98d65d7118d69c9d5adcf04b84e95910ec598f23c5b431ac5aead38635712c20d398d584acb0204e8b924dcf14e18d75caf12eba87e98d5c58b4bdab54429ac58534bba1aac8c588f5d41e24357129a0c53c4b08d99974358f057b663bc29d9762d2f0b5a9a34a5b46996724ccb870462967664304d5830469b7226d9762cb905a8b95d453411662ad635665cad91e5881deb899529ad589b17665d2f3c46fcbf8358478c124d8b2b69b835634c4da9a4780ee2ec4d88b2b44798a5b45c422c5797a7ea5e86b3e26e3f431a29d2f3c434c4ba1a16b5d429ccba5e1622fc29d2f5c47516733e0cedd853ad617535665d0d0b12e4545614bc17f29cad95e3165fc674dcbd18b2ce6ec2facf9c11bf62d6b4ec34cb3834c8f136cf87795e1a6d58c78972ce1a63bcaf29c21abf9672ed4d70d69)))
(br 151
(br 93
(k 8 13 0x9095163cc396905c535242ba826a5cae25955110d0a09e24746350d70d6965c434908708438e165d69026acc8becbaae5445c42a22f8a70eef5b8605cb3e21acb8be1ac53b9eb589b0544a0ace5a4ac9e21315d4b48ad4342ea5458f15159c12256b0eb0870c5f2f21612fab49512aec7817c5f55715ee1ace2925949a872ad2454584789a75458721c58459c4d4b955c5843950d5a4e103d8628d626c15226d1d22a3f4be8beab859d754842ce4e82ca7e97d1ca5c88e9952fa394f111d18ab0b0ea8932d985449a8e99ab3f45f0ee0fd33ee99361720ad3c53118a2ca1e22648a8bd6cc3b08697d18a37826d4d1dc534c88becf83bb56fd8484a89410fc25c6f03b05caea624c521a1f8f6e78b390d21c2783f5412a22a2504e11dc5f415a264c5142a887890d5342843f50d5049b69c26acf97f4dd63)
(br 163
(k 8 12 0x234994356516518223a3f486932baa420e55045851d16125c57b1e65c5048eb3e2c2435872f467c1854756121ac39c2b48584b6b1e16d2ca8e83051d2422446cac22d278b0ea885c408d2650d172b294d61c5b4b881322e57d594708364c55843157161d5168c2a4b08b086e9615d42ca8694d04cb66b0b0e9081727e8dd5c44548eac211523ab0b0ea882c4c291d3c4a68bf87e8e161c19c3c4fd18a385972ea5350d11d063d9531470a1a535615a5ab)
(br 73
(k 9 13 0x18a3442425a4c52d44d89d0b49522745a95a2825f45049aa1a7e82da6545b486b12909da2a2394544434beac67ea82d38af474868608912b4244ed0ad2d4182a88b51366e8594c91725f4fd1411212a2282485753b4868aca2a2a2175356b1a827eb4e11e3745a87289d15e1ca488b52b42d2a09511721729a8dd3f59521c2b2545150b29727e82d490ac216a5ca3a1cf33e9085d4c51faa5a1a0bab12908a88bea827e80973144db16aca2ad38175315590dd545151512ea161315211b28e89085058958d0d05caa24c42fab1a827eb2a4c87e97d17543433eba9872ae545a30b285caa2e788eb0ec5867c454a8b4e08f2c2c7bd634eddac605fb7665ca88e61513148f5ac23cab886a421724dd5168de703148f61c66423c9bb5226ea8aae11d1823f5692ea6c4d3aa25a43747ea42c38325b90d393a1ba6353754434ea88d396561cdca42e7b161ba3144848a9323167e88f18709762cd394e09d1b22e51d0fd1b29a8b286e8fd544512342745c982b1ba623a4d4a08c29350ac9ba8a91d544097544989353f41fa4d462b168e9720c54544851d0b196a365355842d46c82d25aaea4542c64c9b2484c50b29952d2a086ca6209713a2bcc91b29a9fa86b56b8873cc3ba61c15c4acb462e21a73f49a8a9435ab17530e59c11ec3ac21675d50d48409b67cd5b16b495706c9891365f49d0d90d91823988f58422a26cb48da244908d90d90a9132365a92d21696ad893f50d58d4d)
(br 53
(k 9 15 0x3044e9752651d22a4d42fa5a4b6a3a4d5e76cd8f0e618a4d4b48545a71672a24793a30421a5345095169cd90c104c93a304ef1cd8701324e84e9612d260b0e7783f49a94d04c98ab085d49d435870b2a961223044ea4234ea8b16e789e07e870ad247b0e1351692ca7e8eb83f56979c8f61c3f0c797f70c471871152425458b73caf03f4af7dc2bd4b0e38ce2bcb094d5a40c52bc6ca1a5443bd710f1057b6686ad20ce05a5a92a2fbb6657ac2c782b2535752e2e784787e9510c0ac21fabab9e2d2545b32bdf716109ab1a454ba9610c68b51b25e8fd5941fae7ae2a582bcc29d56cd6902ea7295ed98654c29d55d409d2bcfd22ab8b9ea8baec584e8fd1821652d25c8f10c113a2d56121c5848b1212a215e868245510ef18a90ac223a3c40af16a568c1475610e11fa86ad2d9b0ed584c8fd10d0bd5941fa33adaa583c5cf04dd8b594b68e7ad633862c9d2ce3c4af5443165fc3854b11d29a435ab13633823a434bd1c2d995e1de6cc4db3eb486cd95131060b1e9a91d2f416b544fd0635956cc4da3a4c94d55dbf)
(k 9 15 0x4d4438bc97a2aec49a30871870f3ab2a5b460f9a96d3b124784d42ea5948f68d5739e9b817a6291e2624d4a09fa15926aab94b05089b36456aa25a51d3c4364ac89915209b17561c5d5ab15a288cf8c7b56c4ad218f5a4394548d9594aca962ca18a4786284b8a9594ac93290a1a15e0913c47718708d1712e58b046a1a2e49909917acb92e061c773c44e88769c55d3710c18a4c8c107e87e8b925c23a4347e93227b1661dcf03748693a2a49903a89925cab9fa1870bc27982cb8e634e13a54498bfe79d8f2ced986cc5f65c304364fd14d2a47301e4f121a6c8c114d17a21c4c93a23c132548ef1cd870951353c4478ab846a42384264708a69352a2649fa4e8132274f121a7e9b227823c6c91a08a8be4c95210d26455ca888d2d25e94d17117530e5a54d151264c93f4970ec69c17a17a6c8becb8d383c45f4790fd9705097d2ce548d90a50b0a3a6291526a2f259d95275b310c0c4a3a4546290d2dad3ac60433141d42a2484b498a234bd0bc21ad19ab0fd970c507e85e2fa1fb4e0fd3141522a2634c54747e87e4349905f49aaae4e810cb689a93a62aea08f34ec796754463cd396158cbd6cc9701f96709bb1e5fcb3886d995e3d8bc8c531e68c21c6cd370becb8d9818a7890d1dc4eb4ec3821a55da30aba625343155169c1711e4408a62758b3f49726ca7)))))
(br 136
(k 9 16 0x5448e9150544b29fa474b90b50d116a8a8fd5843645aa1aa582ce7e91d2e44556126e3c87e89d2ae2d2574a89572b413a2ce5a98a3f48f06cab63397e1824542b4578c590d2941a24e88f4554b04557d2743f42ce62d4b474b92c24dc790468b38f2ab8ab99f56c2bc4588f6acbf0fc3743047e92a1de3f4b51512d65651505687e96a2bce501fab08254fd375751edbb1752b2544cf9635ac454768be9ca22a4747290f16a4d8fd55d9501826eaea328b504e8a915a2d56111e4dd155c42ae4e84e9ba09b55c37551152244608fd2543f4b50ba99f524ac90f2a24e8911523f45aac2316be93745411e19d752ba1572b455ca58ce1822d455c488b556ccb91ebe937054a82564ae82b4915450d395a721c162a494111d1cac885e54130a584ae9570c2a1a474aeaa2b38dd14e23cfd2ba4741fa6289d5f416734ea88c53748eac21ca2a26ea6e0c51baa8834ecc9793f454a628687e8c52e5751151fa17d5450d17d10d59454571474544890d5ae22a2314868a09faba95d08e9815447e9970a88e53147e8d60b513a62972beb4ea5826c4eaba0489573157d45413a8a95d374274a895d2ea2a2ab8d94740d969cb5aa286ab24c80b15e4fd39412656ce531458cac9670baa32ae8ae9812c60c5136bc87e8dd464acaaebe93a0c522ab483f4955756105896712a548c91b20c53467285b4a10a1324529fa2a44dad22ce284588c91795d55d43418b67d690ba959314adaae9ba9a047ad2575312c22c655cb4a9a544434544ab98a2d42ba5a4af16a7282758b2fa8aab22e25a42c2274c51cab68ad979023dab2d5a521a0bb93ac5a2a2ee434e557432e5e5a52a23145e4ab95b17f31661c8f32e34ea89ca2b62b262da34557d52ce1)
(br 126
(br 92
(k 8 12 0x625cf0b8a96d39652d62a25d5190ae96159c5f85a8c52ca0c55c42f56562cb38315a754430a5958b2ceb0a968e82747b102628b694a9d8a896b2640bd23c1f89931455cba94ab882d6a89614eca3a3a3823142d69d8aa2c255cb597ab2a421672c6c296b0d3a96be83c8abb5656d4b17e484b501f8f20f2a592131571065cd2a9659d7d0c3b2a18ad2a3a29655cc496b615691210e15dc5e4d3afa07924262ae2ae84c825c5d8d92957104a90e2651d09712117e1ac43ae25f4bd5d531043b125fccf957047ae2b182aecf86721c5e97e09706721e27467c67d631ab43dbb056afaabb821527890e0d629c2c4434bc92ead97aba8788d58434c5b763c4875c419cab9c210e2fa63ccb91e1ec5f419c4bae2bf8be93155cbd52d35)
(br 120
(k 7 13 0x4d45e8504a89352ae538ad32428e0ee539955d42ae538a6942528a69313140bb992538ad5d45a90eb38ae862aea16b11ebaa821162bc4b87711e59c2a44795d5d54d315190539929a9622fa29405eb825a59717911ed5aea2d541030e5e98abe9892829885a9850bd0a930a5a45eb2e5c4ad9ab5d51d0bd08f2b6b8a6aa58588c914a2d44ec09713aa3ac2ca89d9da2f41ec4783e96d0f2655615c423c464b4b1a0ee11e579876ad4d31521)
(br 134
(k 8 13 0x3246cac60c92846cad211e16b09923ce55045ac47a6a0c92f2bf82449923d5d0b88b8a9a18d5ad4124c356a6ad22feae97ecf85c5631cf12ed396b08f0cab2eb1965504574b1a9a1cf30ed998b1cf5ad5159c1692846c85fa8e69cd3b96cab125e4990458af26426c873240a96a4993025e45acc48b5b4e64962a6834e5c599264548b4979152364bd0308dd152364995353105ac750ad9975ac8717e648a903a8bd254d94d57518b099099152364a897a324b28b8a6aba82d25e9b91c2be83645d4bd6ad71029ce15e43246cae29aafe28216d504a917136464b4ea584c4ca9322d2b284c9695346e85497a1cf13c29c628a12bc0a72ed6532eb585385387e2fda732521)
(k 9 14 0xba8b8b4e5ac52c5c45e8e799f21eb58a70e52e22f48f5d5410325955d4c48478d5afeb88544bf053b2ebaad69a811e19c53b56634605bf58cb385d4b8a32625215342c63125c55746452d510a58a59a6625794d42ea52c508bf19c2ea52c5f8ced382ec53ac665ca8ad6a085059f2ce1c230e65d7f52cab8578d331470a621c22ce65c5892a2b5bb3954118214b2f4728b2b48a68c58c57043148eb4e18a3942841cac596270ad23c85e54d2961c21892b4e550459c574c50953051d0184b530aa58c117a2ba2c6664c4aea15d2ea58cc4b4e2f54b315312642f4ba858d4139458812aba8a3acea698a8c91ebe826d7515e2a252c242b594e05795a3589714ed5b1609715e589f60b88a917a8ea960f655cb58579574ed213146342f4ab96b5945d8e7a8eb38635a71a759cc581eda72ee55d790dd18a0792d45797e2fe5dc2c65a490ad6c58a5af253bce34e17e5d4a5afed582eae7aee5fd471cc73c29d6318a2425790f0dd1152964d8ce1675d4192c09750c958d2116752c7b0bf18a5e42b69aaea52d7f11d26aab93a0e118a3044d4282a59c2315791a42c4708628e1474a08709a75e4790b393b00d25eaba484911692c54d3151923d61))))
(k 9 15 0xc888697e02649d2b647887a1ac49ca0c694eb39e222a3c421a4dce51525f9675a44dc878624e523c78821a488a61353944e8465472b64891ecf8394868629892324eafe1220792bcb48adb3e6291e5f821ac496967cc38312d394e2ed63048b7ec5aceae86491d2da0f2356634be93a2d22b6cfa6e192394b4a1a3686acbf0d39523c5892da0f113a628dd4641e4648a94d4eb0324b4a2a2d272a1a17678a1eba82ea59d5d2a28e84e8e51ba1670c493aa5aba544baa3a1892c4a58bf2845d45f9f617e6293a232624a88ba96a23210e2f4b91a6624e523d355f42a28a82d262a965d51d15d0c55d5355841ca478bf13517ec88728b894d45429c545a30ca99167c6459756d355d53714d0694c4acea6a622ce2b665d4b474f155c25c4984585c93724c1723665687e4388a93526e3c46f1ac59c5e5372d223a2629a9e21da5c94e0a505c91a465654748a88c9ca4d415a2549d83597a9a85a97512a16a255a70a59594d4f10366c398f1ad4b5f51d34c8f0b8a6a05a4d323d752cebe8276b296d3945b4a88594b6a425d5a34745d5352e4474634cb96d1622765c45eab29a9e2b588c8c58b50a71ba2743e96d11eba9da24255c12aab8b3aa25d45ac478b9485650d32d51d0ab86c97a31623d715d462d594d423c34ca89350be9a61b29a95129c2b45388f24d8b0b895152cba95926abc82357117a484589f68aac20b14d48c82553522a6989a91509a91e06991eae8d61f623c9362c9d15d2ce5642e25b5152ca909695842b215924c5397562c0d6c595b67d5d02f5c11ca5fd752b2ab9694dc14a8e8e50a14d4f1534c1)))))))
(vacT 97)))
(vacT 167))
(vacT 115))))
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
(vacF 61)
(brp 103
(vacF 103)
(brp 91
(vacF 91)
(brp 67
(vacF 67)
(brp 55
(vacF 55)
(brp 193
(up
(br 175
(br 131
(k 8 13 0xd90929091da39b0e0a55443021f551424544294948aed1a924d4850fa52a824849a8f24a416a454ba8d6d58b914129ab4b0e6384546b14d23a3161754a4a11cc5946b4fc2644d48ab864a44d82859d05288522afbaf239b0e0a897515c9b0184431091512e4b48ae4d8524b69757044245aad235b0e639d613f3b46c82e4ed28209aa964fca09722924fd2961ceb2cc24aa693f2a203c4beb0e4daa24fd0914d0ef17c61c6393f26d1d2261362a2a085a93f1c35045b02182648110a23a4d47d26c570ba915544a484685aad2fb8d61d214d71cc709aac2e18b6c39d65d81ea218bb61c2122b8a593f0948d5474849421ea4257917d9f078b0e30ea590f5dc4247a85d8c113c11d5a4bb1823c423a424d51e26c92161c9f93612e3c49f8a09095a45050f44c1094d47a8c3b862d8a887ab0e2965a4a8a8226a2f2a8941424573accb)
(br 155
(k 7 10 0x4842f21be22d814541126f8fb24ab4a9a42435e70575335770cfaea3f51306eade848708534ba8fd37d13212b4a8229a19f5342f235e6fa6ac0aea2ca90a9e22a282494f50f930a07195ac089745492a9e2ea0f53744bb0a5a422c5f8bb455090df1662ec2ca6e884a2ab48fd44d51)
(br 99
(k 8 14 0x994748493610926c1795450916c47484b46758434731210b0bcebc850a1a3585e45e8891d28a90d2e43ac2faa8935455c153c0ae53c359d68f81d235a9e2424751d3756126aa59690475816bcc29695245a46ea8224222a6054b06ad4f2fed790d5d4b4a9a33a614b48c5a9a0df67474a2a0d5884b9eba9151adaf5449b030244a2a5354f070a1a0df155151cce31152121752043c8214a11d25d8a59152de5a444a3e0e21f44296915c9b0a10fa38c730a8a3a454545090704ad67415abe8a147c74b0e15129a8a8294fd22a90a9e35e2ea4548913516a1028ab826f8d675b8e09526a282508d608a9422d8a788494243c6b2ec14d4854f2821152eaa794128452c434baa82176a799a4d8c092928261c434790b796914d282ba95a46c6b38d77)
(k 9 15 0xb4a92544a68a894d22a4d8a094924a2d252ca695eb68a69612922925348a8a6a4ab683ecbb0b4aa2524a69368eb8e023a6aaa24d9b243c384848b0949092a1aa6a3ab4b662da2da674bca9a092adab4a825259f1152a2a78dd1c23a48a9253865bcbb0e60e15e4748a094d434cb0474b490d22ae08b691d49473176718be2a245438cf508aa9a48438c709255a56d2cc6044a42d46cb96b6834a5a8cb5b4af12511d53438c16a6f8e34356d292d9871b3e9f884874a9e1415bc3c474ad22126c97e14912529ab4976778a083685b1b243d4b084b0eb484246ca825256f32c16961c4e9412924fcbb0b51253649f84948d27e6684fcb50cd4948513f2647338d7701722f91616c398bb3ac5042d28ea9229e2824942ca5d5cb0529d23158535ea7aa2e18d890929e3ad4b27e6585a48a95127e2965442a28e8eb5a4ef22c26a544424a89752e4b4afa2964fd2932cdf0d51e23a465cdf05da120ed32c57873475b3065d1d1ea65823ab4b8629a399decf85341aa578b91acdf08a8dd544bb0909ba23a494908b93e4a6996a784749a8bea9e4a46b1660b97044545a51f22c2045c89d1692122751f16c70426a5c92919d3c5f71adc309aac24a4788544949fa4d4b908d1e24a5c11f710947ccbad22b835853c6b7045f8b31cceb61c30e53c424ef2ec166a581cc84a525085c8733e4879d62d212952c8d87890910961d6915ccb5dc97))))
(br 166
(br 180
(k 9 14 0x23e5d4b286690d18a7085b57523e0e63f4c54742ec0f926c66a8a5dccfae631cc3a3a6c88e8cd38c1b21e4cb1fa2b4e108eae61c6314779ee31e6bd372263accf913384788d50e119a474899c63bc514eb51c8b5e41361167b8454e128a9bae64fc1ab5cdc733e3ad470538ef3162263166cd454dd9f137226d788e9452da3ac5b43151323a28a454e15ccb996d4548e8a291d43475a8ee3b6228e0efb82a38ef0d9936b9a26334a2a6ecf89b94523a44daf5e410d2524d9613845e4708eb5b421a585731791aa9fa3ac39be18b28e1be4d8434dd2bc758578579fa3ac7783ac6e95e4daeea28c3822cef18a7b81aa608851166f8e31d6a3a3a08691b294fd0b2aee26c6298b364374519770fd1ba435370df1d6a3a8a709f623e07eb6a528694c5aeeb29c220e7586a977070a0e1aabbae619a17567c5d5773f4a88d78cfaf2bda6e898b697310d3dc64c5b4d7b4a5ec2dacf99334ad9aee1775e4c586b4d4b66b9a6ea2a8201cd873bc718af27ebb874853a7e3bc09b2ec52b7a9ba8a3225b43647796d312b985ecf11c63bd7720e8e82dac397728a62d3f3ad25)
(br 176
(k 8 13 0x8e818e758cd1b2b2b02a58b68628fb0d561c6c4c89ad31292a3a4dc899475441f6c38c094f33407714e26d4b1f6d89512f6314519be3ec718ef61c61d4f47452ca885b4c098b52d650fb494eb48421e5cd9f0af4d4a8815a314df29ec095173c4dc7baf60334e11deb99ee53c6cc9a9512f644d3714b22626a5b59f0a31be1c26291d1513b58151ded17912529e5e5bd1eebf8758af2ee2ec2bc2bc7b8f22ed7b01c2c59eed79771771ee23aa3b9ec09f61762964dc14e1dcbb18eb98718c70f2e79c20f94dd7b0dd1c226c8f91305d8af5cc75a1e9a9516ad45)
(k 9 16 0x62c06ad4162c4db4e9f94751413629c6fb4e4dcbf94744c19a38c334719e2c3861d0d3ec37c37d7b4542faa38ef0d59a725c5ecc72fc2eea0b5e28e7d8ba97b1de9ba8aa7ae20bf1165d457a823ec4749881791f68db6662d1d2621fa41d135d4384778ea8c51ded98c8979352d3862c6690f6ad77515731131d65dc69d0717720eb9829c4bb4e5dc1736ad771eea2a823665dcc0b0e9f841d8b1d61d63dc7d854471b22c39254745cc6ccc58eb69d4514124a1252f2668eb704514668e30a735e70b561c22bc758e33ed7752c2827e8ef302296454a883648da1a3348ab02708bb9813d42f6625752a28994f1812f21773ecef071b560af3ed816ccbd9515153759422c3f447c868f7514a883dd452ea3f4a88a622d410c38ee62c3dc5cca5a8ee38c3a9e6f8252c392e1d683a4a1de53c26ca5b7a5449f9be5383d4d525219653b0e1b2145434759be53d470314a59de6f8b314e7b8a08a8a4a8381aa24294a0ecf94729e28213650492a961755046fae6d3886843471a9643d81086a7e43d750df24a8a8878a394b38cbeaa2c38ee14722c434c591f0c59fa5d50729e2ea54453116a08434dd0468971acc50c521a659be0c521ad2907494a37b409497e4353f50469c83a1e0cd10d3b4a0aea1be43494a7eb98a08e11a73ac6f8a71410a8a3a6f9361523345d57728e2a2638f738c37c988af1c23dd0d52dc10909255cca8867c75af21d61d6d2a4aa5afe0eb182878af0758e352c4a471a42545870515a726cc5860aee538778c528a1c6a59ee1d638c14a86a8a545473ed6d)))
(br 168
(br 112
(k 8 11 0x1ea3f56d16641c6e8f50c72367ea820dd43d3159462c9b81ccb314a6285a59b18533a9b8469653ecdd1471ee3ec2953746c3163ad6f2d687a8a04289931c6fa6e15a2942cc63b0a28e31ceb13741d0916f2f220eb58c58eb20e568d90c3ad698a1e9a83ac6382653118a518b29615a58704e8e314ec38514dd2d216662d6f3dc2cc146a29353ad473ec2de584b498a2c266431c7590768c18ed98eb61ca7aca20e2e4b79314d54b4745bc4c86f842a12b488494f52c31c83a1e2e25e437d693362de595814dd15)
(br 40
(k 9 18 0x2146d1be08ea26658fa1ac097294bf1960a528c429be115262494e90d637c37c6a946578ee08496b3645f96639843cf50dd42436443c849aa0ad38c759ea29e37c7d82057d1f6849baa283ac6d0bd2bc15a2f4af06eae27593226e3aca29691ba6f8b684dca33750945429ede8f517a5143ad6d4942122643eb0e14e0ba9d6b0b0e788a38ba8d561cfb0df2121e22c2ba8850e31be3acfb1f41be429090df51c975a441c5ec3eceb61c2bcc5841d8b364bd85289520e75b4614ea7a968e8e224a62c5b4039aea3d587474a2a8e758a283ad4b26e9291d53cef10921e3ac21262ca79aa18a355151b424a448a712a358fb0face83ac579463ec471de176364518733149d10f2262126c8e90a592e2125e4a788b146a38fb3acbd1811ea53c0df2f29ba2a3ac7da8a0e343d310df02a8c537d371d23ad132b42d63ed4516b22a98875a9e29e07d31c3b9be899ba16f2c2c387d0eb039ac253d873c43dca78eb06fa9e3ad473ec38c6387598b5bd4b4753514f14f02e54f3ac53cdf166a5b4e0eb52c1d65c97d1e2a7b0e0990e65f85300fa75a96a7852c5c9d66f8d66385e4a79d63bc7d815a75a3a1ccdf51c23a4c85c8f14950707d97924aa2837d850bb4546ea9e3d5373f437cb48c70908eb1b23b8c708e98e3f41dc459d6788474849aa3c45b4474b6b8eb78d496d31d6961c37c08e8d66f8a71dcb4b0e18e1095a54766c5b0d91ba0dd2645386ea9e638b48f141cbf08e92111d24a1ba538fd5bd871451fa0c12d26fa3aa39f608e9aa3c4d91314844946e91d22a2bceb0628cd3646e88d8b919a6f94e18153cbc8b283ea3a29e8ab0e638988c3a3a1614748a9d6a384749896d61c3c50905c98b3ac77a4a83a961255143745ea120dd1e2638c08424928f23e8a28fd3264583f4b924a399be2787e869c9295a2267e9be3481be8a92553c5a46e915425874dc9b)
(br 94
(k 8 16 0x38d1343c1132fca5ade16524a6ca7e0e344c98a1ed385d4929c63bc2c2718718e6d98294609e22e49b071b2637498a9ec38a78ef06a4dd53d610eb23a78844cbf011a5c8d61cc573acbf52c7784948e8a51ac518399dea7b4e0ef2e478b2e4b816daf05b48e915262d988ab8e39b0e1092fca087d21e1156049891d2da585875bc3aca097911d22ac3a962fa1d637484a8207d4748aa9607d1ba849310e34743751561d4f31c07337477a1218738c2cc718e61f652d8b15e8e9ee10924244c75aea113242ba9853f41fa425413d415a264b79d621418ebea265853508494f3ad15053d873c41f44bad21d67d8c3a968ea8e04b8af4948aa9e1b23b48a82ed153750901ac399ba6382824546b31ce344d37)
(k 9 15 0x3147da121ee4dd450f730e41c63ada1a75b42de4fd9d0f11ba628fb4249b14b10f26e7a824a9bade6ac3dd3f5141f61ba9bade52c28a6fa7e84b1626e37437c3c49726e1f62ecdd42461d2514b0af4dc71a2aa788482fd4b1764b87716d0f12faa7b0e1812da9fa0e14f2943d49aa1221253d1551ceb09bb5e12e14e458c769c17ed394716f4dc9b06fa6ebd8d797b1c613737d9365d1311524a374454b908d25c3b8896142fab796529e8a93f0455371f66f831cfd3a46e95e27e3748a936a287689a91515eb5887aca9884c53513509b1468a9be49437c7889d1663ec5148a8b35f44fc838b322ace9aa14f28cb593f0e0af628d1516b27ea29ba1372d65854526a10752d653b50909f92e3041369ba2a22a718f108798a1451729ba2a12e31cfd3a45145153721e76832c7194718e26d450c742412e2757d4c4dd44c17d69d1321e4fc65ca39fa13abe8c7424a28899ba28e7ea6a212514c0a2a12e41d25084a6a4948a81da2d97e6382d94b1f6a3ade063a8a12e41d253b4be883a6ab0838d3130215a3741da1a71ac929fa5ca964b84d87307d2626058731c30ea5a0eb29d629e5bcb58b78398989463c93f0af5ad8716f0975f45acb0b0e78867453aea644d282de3b9d63743ad311f4182a3b027d8ea9250d789b6b57518b0eb26232262d3f1f43ac4c462b0ec0ade18e65c3147dbde1eec594f0c71c61ba4554f61c61c6398b20e65ceb5954b47499))))
(br 176
(k 9 14 0x1c637c70ad2b6a1a1de908c391b06298562477a420ea9aab687d9af6141a961d6d5d5694743b416a614628e15a47789b18a7d819ac3acab9862ad290a3aa492526a2ea0cd26a1d6789755dcb687585ed6519a5d4dd4256f16d24a3856950416d1de3ed7524a595871254dd4f05d425c5390742470a8216d302b2a424a4ed0c39411c2b6a1a10730eb684358726e29d4f1070deaf65b4790778c541dad06f8eb5ed294252506f9874844e8b50a712961c3b47598741c7baf610718e2d45a4c56b435eb2b02c4830e494eb26c35a16a3ed813ac6e97ab6841d810eb0cf99683a120f72d4c2ad270a3aa587581d69295a1f25dc748b33357b0758ef6b426c3ecb5b9e4247bb3e2eebdada0bb434b58eb0eb43c0f26e98544d350dd069cdd1d6d488e8ed1773ad255ec31c3ac9b8f76bc25c3dc9b9c6c28a09731ba38c3ad0f5dd352645dc6383ecdd4dc6682ecdd5b45a4474f924a1ba4941766e9f2d996d3143342ec9714b3acef01cf1e4c09ab51d913ec374474f95cc3e5370b915e3ad0f4d4510bb14626e71876a1e23e4348ead219a14b3dce32cc3ec848669b30fb5ec8490f2ec14eb98e321eb59ba1ab39eb790918e23a3562bd8151ceb38545)
(br 167
(k 9 14 0x1acc717e1467d81a721aba84b8eb4245e5154d43854152c31d2102fc9714e38c3f4ba98ea5864c7c8e35dcfb14b385455b40435c15d4df1c238d370638e3212baa620694a53f50d0e11c6435312922da30e4dc53afa0bf3549b85098e38d151826f8af18e38c0e31be4594ee78638fd0a537c9b4353552c929210eb1321a334a644322e7b4e4b8a097d31cbf0e797e2f6bea6a3f46292e38412ea0b56d7837d473ec09b435352da1964c45d4d598e2122fc9769c2bc31c5799a3e471aeea584b8384df1de2ea3bc3bd0967d971810508e3375c308a8ef2759f4d41af37abb9721767daf69ba8ab88c3810d15a459be38d354dc0ef1c6ba8454df1c63bd874dd2104d8eb10d4943ad7d61c4343346c94a3046f8dd29c22c518485a72ee26a494909d61fa8a9724b87e8cd1c61d661cdf17518233471b5e6381463027e8d943471a6a0ef33471a42332625254dd4b0a712e26a9b81be459cf1d62ec9705f4cb1d618aa58bb25d972ee1ab455372640dd1d6d382bccd5dd4b1f60d5a2a9a8c51de9b8a21f64dce151565)
(br 165
(br 180
(k 8 15 0x38e4dc758658af1c63ad9719b34a624d9aee21a5b49885f4d51ba2367e90d5144348a86e96d1aa16d3557d51509077aee12e41ceb1290fd4dd450c52da3ac5b4ef0eb21a9487597a84a4af48bb86697d2da3bd0917720e7583e56d08694a628668eb294759975f4b69de18e3acfd5145fcd797732e5b5492621091d69297a0fd1c528c60565514e106bce9bb2cb93710d1c26857710d1c23f59f04ba4a75a52bc837c7ea8a1ad5f48e871a4a5e86951d0df11232e31ca3514e106f8eb3f437c70a1a1ee3ac3ac6a8e33ec1d6c28c58eb644df4744744749719f4dc38c75aee92a52d8862d4521a16d434929890fd24aba97a17749486865cd0a8a3acfd4a415a6b5451fa5944346398b20ed898938541)
(k 9 15 0x20e4dc63b0235e31ccb90747442420e70a3a18e455452bc10730e9a86f8ef49461c83a428485e4991412926ea8a0c713f74cb9b4e21acb84fca720e34e63b46312928c499118e18ea4b0e8eb660599ee4950918e28a5048e8514fb0f7212d19416bcdd0e12124858512123a4950762c5e47d8ed21e0fb10d5e4a538c3ec33aa28fd5043c9152544287d1fabc9c21c21ee2bcfb4749285c8cb18e3ec4f10f1c633484838c7799a24a8e97a19a0fd51466af22ea928a2212514334a28fd22abc8a29091faa09c2348d78c89af2927091d1c64942f63bd9d1496bc1362ccfd1deb999ac3aee0af2525bcfb1de1774d44546697238c94b0e1974d4778fd04cb2e3f4a32ee092a12455351de3f4b91250a9474474ba9fa9492e05f8c23b46f87d35e358e31af23e4d8d78c3a3e5c98e09b1844487d0d604ca129a9252425ca0e75818e8393605149b6c5a762c10926ca728e61c83b3e1c63eca09095dc3747e93522a758639071773023ac09d3ac8d116215094d430413a7da3a4347683ed1d2f2435751871da315210eb0b93b486a12988ba832d350ed2e486a12a086c84e85c92e758ef1c69297a0af1ee355452423045144d8ef0d91d69aa123f42bc758758759c63bcb50ef0eb4d50968c3bc1f67582e4b79d63bd094d44843ecd918e26a758ef4c44742d4eb1aaa48e361c1b23ac36462ceb4253529209a95a1663e4d565cc08fd14718e51a8abc85f8a29de38c28a7d871b0e0fd2e4a292e1092e5073ad251444742d441d3519a4358109d18e31641d413f421a9aa120c718a38cb52128a83144e90929c4543149d1411be578cba12a38448df3dd453856d))
(k 9 15 0x614b68c29c28682dac396a0c73ad090dd1c618e70a1a2ea4346956f2fa8ea621373a66bd9f0fb2125ec7eaee3bc30a7e97b3ac3ac6f86c8519be628ef0e697921a6f8fb3f45113f0fd112368b99372bc2146e8cd6845cc7e96b1b11fa5ada10fd1d626e57a824688687d9fa4245ac84ae2193366da8af504a50bc96b5cc2b4eab028e9c2a286f8334b68a52a4e31c21be16d31ce116d2ea6147d9d67e85cc6f8bb81c65ab62c09f62f237c6292ed283ac3ac3acfd67d791875b5750df19f3ed854740c56c51d19a35437c3eceb3f46157b17b0df70c9f99f65c1c68986aa12b6a8a9483b45397e3ec6bc226988b329c3b86f98b1792623b46ea263bc975cc2264b85f8eb43d3f0b49713626f9411150df43dcf0cb1763b4d9a7e3ac27e2d28998b43c0bca266fa7eb994ecb8424baa823265ec719f62ea878b496d0cb9ab68d0f4fc3bc768fb11b27e2bccd0bc9323b47da1eb9aee0b362c2f6b79f64fc4b8d48ef132169754e10b498a2d273ce11dec58708ef19a315775ccf716f0cd5ec6e838c5797b5dc1722bc4d9be604bca2a4c88a86e96937c17638d771ba7d8bb838c77aeed597b5e4510bba3638c0bb6ad7715e878bb8891661328ab0270a6eb28316b9a3a0fb4751b038cfb475210bf19f18e1c25b4779eeb988e8dd3ed451b52ea27e46c3f4fb2d6a2813726d7d2da2d66287d8639be7ea8a28a6c8c71aabc9871be1be1f66a98a10a61c12ea28e330e56861cdf12e6a9de14522437c638fa0df5e4c392e7ea3a288a285e4b5ae61fa214fb30e8e9c2b48365310899fa23631c71831c7d3851d5a43343ed1d1d69087b83dcfb5bcbb8356d3a625a4384988dd2da1bac59ee1216ad775cc17b37d132ee375375142ee2f22d63f5a917c29c7b9161be5dc5f99ab985dcfd1b2a087e846ca28e332ce15a53f59549))))))))
(vacT 193))))))))))
(vacT 100))
(vacT 151)))))))⟩

theorem cube0 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, true), (91, false), (106, false)] (rootT 1) := cubeAll.1
theorem cube1 : ClosedP 1 [(145, true), (123, false), (103, false), (115, true), (167, true), (99, false), (97, false), (105, false)] (rootT 1) := cubeAll.2.1
theorem cube2 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, false), (103, true), (120, true)] (rootT 1) := cubeAll.2.2.1
theorem cube3 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, false), (103, true), (120, false), (110, true)] (rootT 1) := cubeAll.2.2.2.1
theorem cube4 : ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, false), (151, false), (155, true), (99, true)] (rootT 1) := cubeAll.2.2.2.2.1
theorem cube5 : ClosedP 1 [(145, true), (123, false), (103, false), (115, true), (167, true), (99, false), (97, true)] (rootT 1) := cubeAll.2.2.2.2.2.1
theorem cube6 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, false), (67, false), (55, false), (193, true)] (rootT 1) := cubeAll.2.2.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1.H4 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact useT (by decide) cube0 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube1 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube2 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube3 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube4 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube5 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube6 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
