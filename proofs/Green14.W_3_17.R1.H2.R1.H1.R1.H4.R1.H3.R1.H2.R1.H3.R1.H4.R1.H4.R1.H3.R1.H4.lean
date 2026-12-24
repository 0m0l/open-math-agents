import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Branching certificate for `Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H2.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4`. The lane checker on `Nat` bitmasks and its soundness proof are
adapted from the merged `Green14.W_3_15` certificates by Michael Siebert. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4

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
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, true), (103, false)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, false), (103, false), (115, true), (167, false), (112, true)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, false), (151, true), (99, false), (95, true)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, false), (103, false), (115, true), (167, false), (112, false), (142, false), (152, false), (117, true)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, false), (103, false), (115, true), (167, false), (112, false), (142, false), (152, true)] (rootT 1) :=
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
(up
(br 181
(br 180
(br 142
(k 8 14 0x5bc3bc112cb839ade6f8399c616f37c7190ea48364608c70c71824a9c60fe314b78428c10e6719be19d34ac59de05d591254e31963bc87544106b08b783e87346c869b216a214518871751871a572d651ccb084398b2c60731f4c72c2a88a395f03e92a28c851475dd3f38cbd0434b78af594b09a551c18e3151b316408e33328a818ac4a2a215a508f90918e5e8254569122cc638956447d665652c2a885a8718c76941528d8e318ec2810a4a8fab2a9219614e5090d03f9b2254364c519a31cb309518a0c562d9d042b32bc98545421abb8c72c22140af5243359d5dcc29613ec89514e101f599674c2831ce119a354b30cb116045906669de0399125a8c138c0ad19a59a8a708514d2985224609bea38176669de01f5912f25dcc5b4a5a8215a5304e308d14629c0b528a5888562c86985224609be02f8fa314b515f1fac28c0a8a2f25ccc2991594e14fd29)
(k 9 16 0xb19c65c85dc639d217729c2ee948c72ecef33425231cef4244c4598d524a04a59d17c448b33548d084a8e38c5988906f9062ccc50e3494ad08708b14e2ecef1b2199224ba96327e13e7ca1e19729ca3a2666a8a0c70ad37d310ad1c21720b790238d9d18e7097a21228e2b4c707b90e3845eb6a66aa213135a5695f1c20b93844c4e32f54309890e2ca30a5fd7133a568e1015a459be58820caf1ee6399aa2a2a11524aa88454949be14737caf514524063a4acc8bd62d652faa89290b35056308924a4554533432e60c316c19126fa2611b10731d410538731164482bc8908331d1b51418b31d9d0a1172344538b351515384fd0ac909165385290df2ea38d311650df1b2848d99773167086683f90e29c718d91c29880b34251511f14e66aca05f0cd37c6c9ee38d75565430898e14a40734a42123048314e439be0608c75d48716a7183665dd87594629153853151c384848668b51c6385310e10d53342ca70a123f4b3031ce11be3dccd1fa44a8216f14e6f8e30c599737c74aca32e5ccb098b084b6634a65c2e5b3226424510a71c63a4875958308497565c71c38d1351d710508a91d422ccd0a91164a84248db3a19a3645dd6f306b0b5a1b55dc638bb9734fc5dc6399746c25509594e15150d))
(br 160
(k 9 16 0xb78658d9176b1a120a335e65d8325212914e6f8e11962ed671292e2b1a8a10e5d47e8718bb28e5dd4506c8a33d4578b91832ce5ccb097751525032c5d8a3385451fa8685a8d51835942d4519ea16a2ec51a1a316614594c2a522ce62d710ad385454253f1090709fa424a10fd212214990ed10d10aa28898e13f43b4434769c2849461c6031dbd5445b4bca8a614ed18504aac2a2a1a18e7e9c2548518a295118e748a88bf15f31ced0fd28a254254c7384cd07e93222c2129a84c9ea3f4a28c20a11327a8cd0fd28a708ee0f519a3f47513226a494bd28cd92cc5dc98821a709295949286f81fcb316f1674a5773b5753340e158c98a6a1712beb193f2da5d4f536418eb18a49635dc10d5b4ba99a3853f3f444c0d93d5254fd5107318b28c868856c4a89992e47d8af19d1fa434990e92ea19a3dcb30bb1462da58a7e438615751972a2c58af07a8d96b49913127e43ae212a614664689da3f413a3359904a89d6dc332b2b163ca1a2ee4c50f3840fd5d56733a614674316bb9671663ed991a2b296d4a5452243d42d4639650c71b27a86aa6a8485bc31cb3176b193f3f41aa4246c8c20fd16a2745d9aa36477172ba86386c9ea44c5c89a8fd0d93d5710fd1b21ea2e48957c18eb28644c717262d353855141c066aee76aea364f9)
(br 135
(k 7 12 0x21c8914529c7d9433347a9133b407f14ea2a624fc8a9c226a54413555c9d2a2a2862ca704087765d134543348a9f26f9461452ae53862d836bc1be3e49f97244cbf22c07d92a27ce914e6682a2a2a624fc8a9c20895140895dc7ca8a544e92bcbb0b089d262434d908926209d2bc274b9454e91311355442b545026ab1ade09914e98a8a4e8bd08b43515384cb)
(br 125
(k 9 14 0x384850f22b45399a2bc28a718a2a5223a3f4769722bc668335450255812c261545474e128c26aab9430af19a21a7088e8d51fa948c99575cd452ec10d20c5199a25228c4c8bd1c62bd1d0d528e849820bd0cd12947429cc5a1a6f8484a28be04ea3aa88475752ca90842a8a439c613547446cbb95115ea29c25182f4769462bc146a297507f434cd0abaea4841c28eaa221a3b5452248693537c71aeaab9212121c238c38d751da1c69aaa21da1da3357d21aa28be0bd2528e851d65434579824188d84845a9c632270a3a4345d438d512129a85448723642438474ae62bd452ed3105d817d8b28d4508d8af515710234af19aac862c831762bd1d57c2422d51d24a2bcbd3e409aaae544a29c23f83554908e9c63555124a10a4247ba8a5186a8a4a364343dc42a8a668514e10f73040fe3dc9514e668066548fe43b660fd16f55d1d0a94d41c23551d11d21c9282f57526a3146aa3a51b620d547492aae0a3474609faa881fce11c61aa3b4869351fa424254e111d26238446ced1ee439461ee2367099aa2b1623a5ec5d55726a56419a90a921c20b6972474e32125bc7b818a29c951c65bd1d1da3f4e128c3dc3dce1335455dcb3)
(k 9 17 0xb34248e97559430e86a62a382eeb2985302669310595874a51d5243063dcc3b025d51b05d430577262b6a520c5ada898e11293d4384fd05dce162c8d8d50988c15b4d2a528ea92494434cb84c575059a8e8490e0524c7385475dc1123e45b4c147d8b4d5570b09752ae928704ba90d6cc628cc9c95dc7258b0cca125d5650d8a12b0a5210d51c474868f555d310fd23611b384594615811fa94a3aa4a7e10d2e40a33d4d91d24c85851d21a7088d8af0bf28c3dccb11b1ee2bcbb4a428e638334e13dc3dc1b27baae1ee8daee18e3a470b26598bb9470e1252c5a3a344869ee18f274bb8af3066584a4b8a8e4187b8ef2ec5fc3b85f85d4b92924398b15e45829ca399a2ec5790610d3dcbb8af28c5116511d51c664d885d8f76bc29cc18bb1dca3a524483647082e4e1474f72cd3f051cc18bb32ced0af226748ce99732646ce103fa124fc5787091619a434848890cd15e424429065c8264b8b2e38415e2f8a751ca337d310bfb4a5b4cb8bf866972c19f2a28609630b7b028e8e11724241a332e645592e413a58d712b270832e419be84a2a26a06c907474baab20d91ea2e4f94d5630c70830b938c63a6a8a8b696f2ea58c32ebaab290a860b50e30e355c60cfd5b529157058cd92aebc96f4742ce71a2aaca7e2ae17d334f517d2da7e8b6a420b3614604f9047cc161408b365a530a7caae302614c597918b5bd3f0c12de90a3a0c10f962d1d4d5490f52260d90d9644e31768e81b289a6a09a97520cdf17607d3645d9c62f51d3e418e2cc1124e8a932c5d4628d518e21cbb4743166397b0b31767ea6a0c14746685d8c73bc2de658c898e7aa4a83836662cd51ea2aed287196f5d51d0c58e3475254fc36a674e11832de1fc2e42e48db2e19171d6f20cdf07080e6e1b160b32e487474c7059972172be99d1ea3855738d155455f)))))
(br 193
(br 168
(br 175
(k 9 15 0x3847689a8ed71d0727e3ac2422c27590727e7686aa4a2fa19d26ce10c53ad156cc3ac878f50c51665f45d9fa19a5a48da9a1beb4a122e4748e10b49be13a759362cc5d8e34541fab297511b1c6a68534811370e9584971b29ab528983448a98e1b27182e44e9c732e9a8b29352fa335110b399737d153ac45421e7694170c0733ac6cacee7a26031cfd3ac839695946147aa9a29a18e6888b03c8d132e4fc9b37d150cb9d641ca69154d4e11351b20c2b3a6c456a6a7593f2d21ab37c638614b297a3225959d2fa2b4eb4550962c05489d41ce10a69be38c3e4d944c5e46fdc732e1de2c27dccbb96535873ad350e102759d64467456b1675a1219d0ad33ac8826ce918ae696737c396cc96761c26a6f8e31ea236708eb5e42f66f8be98915a75a128ab0235a24ac582e4708cd6b47eb0a2fa3e42f275a2a20e3e43ad1572c12e8a9255a46741c28a9256b425c7584ba2a3d51319a3f5851910d896971c63b161915046fa36a68ae1c224a6142d24ba12534709de1362244b98e30e2ca4d4c72de7597629a4946391511524ab484558118721ceb38d63)
(br 155
(k 8 13 0x535350ce98e29a688df2f28a85988a93520e2cd6f62c38cf50fb062ad25ecb2857837c73315676cc1f64d8df1462bc2e46285d95eb398533a64c709663027c86f8d14556f71c16949420456a2ab7b16a281da2ed8559c18e768d92cc4d492a0e136284598248c59460c55bca39366f8f5455090e11d230e5a4e31161352d2d48bb35e12e30444b2ebd85141c6638df4549915e3156744c41c364b309b37c26c7788b044b266f8ae0c11f26f8b329c19125d091c233428a3b49720e1dcc72ec1da6391518207694531c8a8c1265cd38d63)
(k 9 15 0x4c42da4c4ed1fa4d84849b0b351470909262e38928fd62c3f4a2909076a4ac883c8fd24ac39d61d6484a683125858b3ad2505795a49462c7ca36a283122b5253ad0959c136334ba8be13621cf905bceb3f51102fa62a8a75a12a385f4136a69a237c7d85f47d13f37c598fb424ef1b23846f8365791be898fb0d695a11a2b468afa8498a0c59be5f99aa28284c71aa1c23ec2ce6fa26a28be963484fd1670519c61fa28c4d90a2554d18a5b4e134461c372b69a966c18726d6d51c226428c759c22c4dac66f859c508c537c5e85bcbd2da3625d57d3ac2f4b69c284a2a05b46f70cb299b5bc624a6a7ec59d62ce13e5ecfd02bc9715a365675354518b3125146a8b7aca8481c65db5e14d5858758d255a41d609b3ac3545ea125987c9f6b68a28e11f22125986b5c312528a7d9d61d683b160fd5a407a8fd25daf30eb8a264240af0fb5d4eb6f4515690fb6142cd075b54718533a5e45a4db86bceb1c283b161071bc5f834675ade38d875b41ea758d91fa35e65cdba8a898b686a86aada7a87a8c29daa2a129f831675a4a1f6a287a8de16d3341bec589915ea28e12146382ec970a28e621c3f47a92e6385c86c8ed514850c294d3d4a28ed1c637a26097614b28c58c58c75b4f5036475ada674f51daa2a12b38db89931641c0fd26457b2624ab487a8fd06b56f3acb48fd4950729ac38638378972ec24a514eb1fa534990c58d52ed076bd6350416141ccb1160e132c5994e0599eadb87a8e11160e91da638a31162ec870e10cb3d4988e6e38709310598c173462b0e0f531c3644e99683ac62622c25f8c09451662744584c53524a454be93239a0f51da3b8fa32d751411da102d69810bc2ea3b976e382629a9323d40ad13a3eb162ecb6a4a0b32a44e8bb3b5073ad6f075ada3165c8d5013a2b5793ad971da29d454fd0f)))
(br 166
(br 180
(k 9 13 0xbc8d523e494ef1f618e748b19751632e68d93f37c31447ca118a51ca30fb0ee4589b37c5ec8a84347d3f4e92bc35437d6715f62c49561026d2509b15e7d9d218727c538a08d2a4a4d8733bd770c592918e6f84a5253bc1be6b4811f2524d55b4504ba8f23dc578853ec22c5197337c9f82bcc58bb58c3bd3f495453341293344fc56a8a878b096d2ce25259c719f690815e62cbc967514639be8a8de8d5a8a61c314a28c8a5218a4a4a297638cc5ac60cd316315294fd253ac0eb2e6e393f36e1c63145384491517e2e6628b38c529c8b1c736e4db626f851ceb1aa28a4344a9d208b59cc79b737d791451c635408b28a594eb1aa37c812e66682cea29d635417e29c8b13726cdf3f54144c2826688d826c650fa31637c8390a9489b862d794a4cd0ad0890fa7e8d912a86aca3142244a8a70951528f81e4fb2f2344c503eca111f26c853f4254578c54354504a8c50a913615e5188b214d10a10c51123444d90a254df454e1)
(k 9 15 0x1d65489704b8de3ac5ed9b2bc3ac344af0e31c23ac6c93a5187a8e31b21d6db84e88b62c4c8af6ac5dc6bc5dd915143547a856a8a365670eb0d521a20e519fa0bb2044b8a321aa28d95b53f0bf35e30e3163851b3f46c83f46697e0a9644b0b5e1dc2fc4b85f897495ab515630c7aea3021873b5312ea9086c8bb91321a7ea7e2ce71c604bab9e2ce9f86c8f70de9beb38d793f6045b5757b4bf85c4bc9a55dc1a2504bc95ed999615e63ace1c24d5616ad455cc2eeba9810c086f977302bdaca8a85ecb29616f428cc9a365d42ea638748ed25c25c458bbaf2b38af0c515eb0b56a2a6e1755dc0df5b47aaea38e5dc5e4768e16ad455cc0eb1c2bba52226868bc8ed14ea285fc5fdb75143ad2921ab6a7e1be1772fe6588b15d6343c0c49616ad775ec1d6d58668fd1b21a237ce0a2a8d861ceb485810c08bfada758878fd1c63acbfa260d1454f55d4694c086c8ee7041d6c0b569f81aaa08df3f4908b699122a484771810eb45490b8222a3847a83adc718ec5b560baa52624ed0cd4957f58d5f1310ba99a4c51b16103024dabe2be77a36bb861c61d6d302948c398158458471ace7593148426c0e12ecaf14643d770cd3162bc0cd605cf356bb9c75cc6044d8274459c236e4d8cd5b475a8e2360bb15a7495e17934a8d8bb02b4af22c519122cce10629022b41795ec813222b5253ad67514fb))
(br 162
(br 180
(br 112
(k 7 11 0x6b5b1292116214ad31437c1f657963112c996f2c6458b347c8793f3341666888b09b14723e5796327e6f8a70b321e15e8d9f67e85bc5c8ba1fa2f2734d88bc9cd3f4b0b420a115259895112a08ea18e3ece389508b27e425b32ee12a1b244ac2d68c589fb6628229c334549f6425775950d)
(k 9 15 0x928fb17924a3ecad0449be3dc7d99a1cd37c7d9fa1bf6b4928495a532e5eccd1992123dcba892b4a5ed0d0e693f37c7d875963494fd5c43ac6a82d46ca4a3e82da6a8b9b8abc8fb334f906291f2e66f8fb04d897315bd0b9b9a13f2545cd995e447cfb3342ea6f8e30df3a50d0eb0518cb97326cdf08d93622cfb6fc12e3e8ad0ad215793f5650cd0b69027e8b6a122122de58c9b12a34a3166dd630eb59c8b0b690251b7e09b1f47e85198b37c47cfb07d425cd1092266cca385dac6bc877a4abe86a92508929229cad0e91ee0e65047d9252245399a0494a30e6449be316594e343428e6a92508924a1be3acb114e568b29f65cd992ea3dc9f99a02d49f9461cc8937c71a1acb84fd2519a778112468ad3447d94903ecb54943dccd0611ee6a9f219a0a737c758ba21a2b434ab1a4a4686f8f91c62ec7b9aaa081d657ace362a385f90f58d7d5b4504928fb0a70892b44b89f97515ea39be1162c64fca39367780e6a3a8237c37d151f62ce5bd253acfd21c0fd6f428d7b37c28ce316d19a3ecf70a4b5a1be1d67db9a5e427e6f8f710f3eccd070d7327e1c63ed7765c2e66f8d91c6d9a1a0af2c64fcdf1d61d6d88344628ad214deaf27eaca05ccc5734a4825c75afee698ade859cdf33492b4a2126fc7d84fcdf33438cba9b11d28692565c1d27d84fd732ce6f9fab886f4ad0e31b20a3b0a344df1ee3656d3541161e47b9122cc8786f84d9d68999a19a2d4224df16d38d0d09b05188b1364488989b25cdf1b20de8e6a389b24a759faa08de87184256f3acad09746c58cba8b19d238d3107d9164247b8424bc8fb3ac718aa0eb5b43acfd2f637871cdf1d638ca351d7d1d4316b68fb19a13658c24ab68cd0af2ea58cfd22412ecb96d1fa3353f37c27e7e8cd28e778929c617924a5b4c510f24a668fd3ad29))
(br 176
(k 8 13 0x6bcb393721e1aa05db56b9856a82778e9026ad590e1d49b0bb424ed0e91da12573c3849ab56b9874a1e434b68cd16d21c708f21c228cbb5043846688d8708cd13c578675ab2ec9b17b19a21e709467d912bb87b8e111642419a748d91c621a708f20cd3ec76b0244cb319117b1c221c51ace51c33462c7dada1ab51d3513238541056862cad5b56f43ceb0af0af63cdb85a84e9da878b98b197343c6dcfb5b446c5b49aae606f9361cc51af69b8664c09da5b50f144f9)
(br 178
(k 8 13 0x75b6e07718ad2aee08d9762cd770458a32122bd213ad670af05cb9e1da1da84b564b85e484972598768df18a32237cb68ed42437cbca1a37c3b8bb2ea2e4bfb2e89a7e074ace3dc1b284afe3eda52ea98ae6109226b39630a31f6364b99ab5cc7e97b1096bc970af17346c3323ca1a44aee1c23346bcdb9730871322bd677b4334334768f2424b90bdade7da622f237c2da2ccd51da8486dcd589915ed997743489a7e1af3d47685ca2675a821661bd22cba9d61d66bd3f02da2b5791da758a74fd9716d32e2823b428cfb1dc5ccc535e35e5daee87838d7911615a688af09916f22c4d8a337c28c5bcb30cd0d59f68787d97b46c384768d943489071af2345155dd37)
(k 9 16 0x26264cd08f95b45e5773161361911cce31660dec5b6e5f862cdb877132be97517d3165e5ab09d1ee62cb96bc4d4bd85bc6f24a5986f8e31fa8a8bb141322172b89120ef11a5fcbb25d370b89310768d12ccc59315b42cca771cbba1e32215e518668e12125985682b571484be8b8862afa849d60af21cf90df1f611637c7d9d22627082e26fa7e1f6bb9311660cd1dac09713e58b06f86f9fa4b8b887692e2cd7710d1da2fc6fa7e0e9695312642cc1da658df25c7c98ab987d8b3051b266acb1af216622a2cc8b6cc24ac89810e11da1cc7c8a35e57b4dc1d6518468971cc3363edbd21a45886985125212be8928fb0ad4256d21c1fa2a5bd30a5f43ed6d4a41d6d58b91f6708d91469f931334848fd1b2598354519ea4b8928a304b95a28d093ac768d53b486af2ec9b124abeb4a21a7e82a48d1c728c274b91f6b690e0cd37c7e8fb0ad152768e34a5a10e91c60b966c434bf1091167d8ea1f63ace104b9ea125212758e31f643475684570eb2623e46ad131f6d2844da521c948d88fb1be70b0a64443436ae79fa65d710fb0b31d666c7d8f95bcb1adac58b985d92e3ec25c7d8f90cb17628c7d9d64384fcdf1f609722c7d8a33ac750891d67095e21a1ea435851315f40f52359d1fa428869724ca82b3949))))
(k 9 15 0x5bc2123f56f6c4719750c590d2de2eccd0c589b37d091c6b481c258cfd6143bc71a4a1da37c719750674f5424ba9d643c116ba8b33f45e46f8778e349486ad2b687e87e8cd3ac5a45a8fd16616a2a4668fd3ac570b38e6718bb59529181037c7d9875b4424898e105d573424c38fb5b50d5a42daba80b3424c3ad2b6a1ab0a5205f4eb42407d916c28c515e7082f243aea2d4e3435694c49aa8e060ada2be759314842d4638d926e13f3355f3d4b48908385114fcbe890ada0bba222265b5734fc3041f660aee2be75a42b281be639d66045dcb69c209737c75a26b49fa4d54902ca66aee5d56f036466aeeb29850eb5b419d1f6b09975dccb1762cc7c8fb0d9684c2adabaabe0fb5b431c6c8d68ba9da4d4eb57c31c598b29d643561424212ba8ba87e8d95944baee2be7c93146c5b43b444cfd5941be0eb3347690d595991770cd1b26a8e3704758b95b57516d0b51b20813ac6cada7a90d42462cbb96d3f55f4fc109354b30e331257cb0811266b422bc19a44ac257cd55b44c42d471a260a399a44ac20cd44c84abec2866aca15f594ba821a669bd1c2b2aee1be3ac6a4870afb6a70a2622643457da5052489166669aa3163543ad295d56d3f45d4b6877ac21875b4b39d692ad20cd16d3ac335ab05994e5caea1aa62c674759615d418e2e46ab82b6a120eb1161af62cb6871af25aaea2ca2da899753644c4c58638ef1a15ec75afa5d420ec382855f6845eada849ea2c23bc2746686696d694d916d5bcd78c596d6dc6bdc72ee75826e6bd8b2f25a8d93d45caea1122ec748b30b68cd4a42a4e33ac5cad29282eceb0ed44c3ac7c875a625a84e8e1098b5a5d4ad1311c25e8c9ada6c83ad8b05ca62b6a129a831cb301c2e0b2259d770c72cc19a3858b2ceb49120f531c31c5f9af26c5da0e0af9662fc4d8ae1363bcbb3acfd58d41))))
(br 205
(br 175
(br 143
(k 7 12 0x534c291554425d6911d212385572de1de384b790e2bc0a92de708b91aa7d82598e598335591da42435457a122d4449071667088a8b395762c5445a8c1564e931c46c236a68b5384534e91aa7d855db307d90955d8b2ee779060a8a6a708b6a122ae424a88af474cb16f0a6915604b7a4223a4542c2435ab182a6ad223a4d426ac09213b46890955c0e131d150ab8d95647aa6a1b23e4b49970335693846a9f6424095454c73451d5449b)
(br 113
(k 7 11 0x181039a3a5057506c9751823ad3529aab844d0d24a0d53045a8254c12f2a6a3ab482f2baab22ae9a82f2ba9812645a4c08eb0eb44cdf0e13454d45418e8a93506fa2a758f5302645151da53417a8a8ed3844948a88ab2e604f562c1be8a8638d9182275255641350df454733ac37d6944c0d590eba82f4c113aa68605791be3451531c12a6084a9beb484949d1422cc534993640953044e90e0963f84e88a935264274ed1cceb47551)
(k 9 16 0x13504d8c53ad5122204498526d513ec2a2505852da18155d352e4292ab828289b0e4248ead21c3564a09575d43163f49711d212b4841a2aa88c284db165d53f3541093ad510c2a121d64557555d370db95756412eab9154d44254127e8681beb49814741a52eab4a3a454c288e915425512ee5051b083a4a27e34aa4a3a03651d3e48aaa233aa486f8f920e9ab022a21f24fda52d22d25452522a1f24248aa6a087a0e768df1f24549faeaac816a838fb1f25a5490c3ad241d415b427e8e83f5510b493f475496045a45a54122ab68cb91527e4dd592bc3d465c4fc74cdf5a4ab8c7695511970b4b2ed2a928e841cb499a0a8a2a4fcdf4241369f9074747aa4a0e2ad28e9415b41368387e8d92fd3562c1663b84d89aa9283847490975334848d91d25f8524a093620cfb0ba84e8af212b6a821eaa483d4d916a4253532d7703ed41222ba80e1322c5b3aa8a2a3221b54547d8f52d21c23d579197674baaa21691b24d8ad09d0e6628f50c509b2d5a55251d0565513b48e8bcaea5b47e88a8bb9fa5b5b5018a6593a4755916d11d2da8a8c23f4564b69092345c902316212455c1045b165b4892b416a4d9091160e617a2749b1962b57909b314599b29a9d6b787a8b916f2a24fccd12529a0c7455593a4236a681428a8a2224c738432eb49512ae5bcdf0b4ade424d793f08e9f24545a8e121c5791617e19a23a38466aa238e8d84949a91525d0937c730a08ed1166682823b5511cc1ea47470aa25d48d90e6387083849510e669f65984e8f50425251094d5775bc0b923a4e9da3a429a629353856111d2121792128e9c213f2742e57529a76a3665859d510c2aa24fcb69720ed2ccc704558110970d514dc5d41753145d53514d6117526a26a3f4b926e458544ed29a3d418ab0a3a4d4736ac544b48615512ea9bb2e1411f6445750598fb5242ccb4aa28e8a8a2a28222a65d514d56f3ac7f)))
(br 166
(br 180
(k 9 16 0x1cd15364434b09c23342bc08515e5e8a923655d8b28a5dc9518a09531d87454e104a98e085454e31aa899a21aa27e3f5450638f755ca198b08db8618b544fd59d1509504a89b474669aa10d4fcc0a8a3e817c8f8a3936a283164aa2a709a2068a2a708eb0b098b314b384357531631451c7190a3ea3ac38d58e103ac578d518ade822d1f2156751430eb6875aae316a1846ce11d605798b47d51236a28254429c689ace8a862d730d521a33ac38a29615cd470c59aa43557475b137c3ac868e119a0eb31416d6b4e321aba87e8668fd6f4136a38e3214d547421a448eb1473ac5198a3f4868ad1aa1aa4f8f233428e3c8fd1c617326c568a334485514fb1130668fd3540a3aa25ecdf1b28d8d521abaa3a0e344cb697714e06fadad68e1302a1a2a0e115e68853a263f46ac538689eeb993f1130c89be32c2368a8c5384d12142e64fcf70791fa0f727e7094ebb87e91b2264fcbda8e4fa8abc89f86399a5d46a821abc91f5cc38c8f871a1ab3a8aa085383a47f16129c9f99a0a28c71e45153f1fceb1c606f8ef29c2c26f8eb1fc7902147f3ac6f90d1aa9f8e347525)
(br 168
(k 8 14 0xb0a42c397b021ca31663f88e9c68d8a71c614e668af1d6dc86ac53a3ab083846fa8a0514af224df1c2458b347d670514830518fd59c8707e9613545ed4526c38c644baa8a75a3aa387093123a16d47c92829d752da8eb1614e354be85b51f14e62d4526c75aae0c3adaa18668c722618b33433468a8a3d51f59d410b085d557514a705b41cca7515572fe3fa1e14e18114e14e3c8d15c4316e98e31d6baaae0f51fc538e303857951462cc74540deb565ec7f3ac7aa4a0a089931c454df38d1359c16744cbda8a0c73451551d37)
(k 9 16 0xc08c087da3a3ad21043d7707d8f75dd735e41be5789b1d61f67093551c2e68f8335771d61465fc7dae6a3b4a28e146434688eb1354dc9faee50c1a25e4af23a6a9ee132314ed0cd15e1367d9413a450447c7d8c5764bc9c2b9b560af4dc494768d15dc758384792365382bd732ee7baf6a2825462a424540354af3dd732ee1aa435474848aaf60434639bea391b5cc9b8bca1eba8bf81e442aee1813343ac795ed4721e1472f21852f2d59c23c9816cc9aaee9b8df8f70d11c226e1da3a470aee3f8f76ac37e7b9ab3028f8615ab10d3841ab3459d23e3eda5068a3a4357b51d735149fab22f62ea879150bf9773ed4507b8c74848fae60bd9774343ec868d12265ed73515475b43f43f46c98b2ee2bc7a8cd262ba86c5892f661d1517b11f1c67da421b221a584c5ae69f8d5834489af2bd8c79fa2f64fcc985e4768fed5863821c579466fa8e2362bc694d59162cd1f5cc6945ec53b5609d38c42a261c62bd0d0385a56f4d5a3ea08214d10af0cd1473ac8b07f28c790b31d67e9f6a2ace0a71363ad6d07094e2da7eb6a17562cc0a6e03b4a75b46f9755146a84e83d4d146c494be94e1a27bae638c1be385450c09c67a8eb4dc4dc8d89b91b29c718a28cd3dc3f58b04eb023f49b1d67db4228a14526c709fa604316304830deb164d9be09b1916d545242688c591b1aa0f72da6689b13aa29f68f8a28fd0baa3a514be90d26c302668ac84eb02345451fabb85dc6898e5f46046891f0df1a290a8a0a93447ea1ab98eb51d57)))
(br 112
(br 162
(k 9 15 0x65d470ad21a5387710d30a62c32d6710d5840d2aeebca3a14e0cd1b24d9be86ad20b993632d0d5045f16f1795cc5b4a89f65a43ecb485a4a095a3347683355113a4d8cb47c2749f828d4159c0ea5793f5a50d17d310fd063ae643c20c51a367681e56110d19a10a76ab25b54111b181334428795851d1fa15e4d8474850a3334833ec3441168f8af37c2bc519f62e63624184a8813eca090f33415e46cdf0cd3ec3343ca8286822d1f21a254254459f68ead22a21412b4768b49513345449d14121a6cb2e2823b4794c432c8e8b786cad25cd0d21e9f91217159c5bcbc97119a0811a2b79673f55108516f3f42e27e9a22e21515bcb891b59c5bd471a2d8859d1d5e407910a4a8c54742550d4256902749b5bcbb8a89812daab8bc99687a2a11b2125bcc711d15a334f710d19a2b42eeb7a3a3f43f4629a20c725456a12b487e89518a2b466a6e2d2334688f51da2b49f8fd50409555c870fe1771363c843479314768fd28c224b799a7d9661512b40e65689d3141662854715a15a2cd373b43145793f04289530aa391601ccc526d4737c102568c508114715c9542406f0eeb78e35dc644c288b1776f4b08bbaae59c2b4604c892a7556f51cfb4742ae59c9d0df3f42de18a2555137c51cb796d425694545b4bb9690fe2da2b42c23c9592744d4565976ac274568ed5456f43ceb)
(k 8 12 0x51c3aa6b56f18959c29c1d63993a2f5710d162cbc850885424bd0c594731cb79fab48638bd16f2750f5440eb315512c25cc0eb544a498a16f0852de409895451505490d51c624c5a36629795441c646cb5525a55a51d0a886c902b79615a51d21a2621695241c6b4a628e96a2827a81d640aa215951c35a408a91a2a8ad28aada019a2a50d51d694c4b08166585090448aa2c251ccd5a50d50407daae5a4cd4742d26393713a7ea921613b42da449fa0c72366f9092f20bc909624d6ace5c53705c4df4dc63a1e8aaa2c282626c813675a6e1da3144ea0e849155642decb94709b9d637c302cbb0e6c8b89fa2da1714dceb424434b6884a6e5651555c17a2b5710675813ad471813166f50f1813166f50923a758c58c50c53029ba2a33a98ade0eb424604c5a2a22a62c62c4c4c5ade75a1e1815843f5713ed5754535))
(br 184
(br 172
(k 8 12 0x1514948a8928a28c99072627aafa3e88490955c5bd514d4212ab9515b4a29150b52ae59c65d73355450df3468a8a2a4abe91a1455e42de758e949451492ae61972a2928424a88c53acc0a6a9b93a0fb1a543cbc829cf746d452da1974dc5a4bba862d2a88b9af69284956927e8a99a1be2e4848fb05ccb392e6f8e91c6a2819a92ad22d24b8849660136edb2e6f8e35d53150c3a46fa6e86850d0d22a0758ef65d7528616918a5ec4b9d638c5a4639dea8a4a16a4546c90907da623ad7522a1d684aae5459715144c424b983acb53ed814d4bd)
(k 9 17 0xb996f32216f356658bab22be8cd1751f62ea6ace343430a5049296f1416ac3edbf614dab7a568b78a73d215e5a99a11338c6b4e943424a3c8d122611f2bce39256ecd8afad28848d09933ed6d1250e34343ed0927ea185993f0cc97527e6f86f8eb4956911337a435410eb3ecfd04fcdf0fd19a7da8aa483f54902fa38d8165c0c568d815bceb0275853ac3ad1519d5bd090cb89b37c21a6fade38d314d459c494e921a21a37c8db02136688bb837c74a623026c49f972cbae62de65c1d6cb96f494538d11991971faba9be878718f90e321a33474a6226c15a5b4e31d2bb873cde9095bc719d67da8aab8a196f2ea55c1ad5dceb13f424b6a4a1573ad3511327e1094fcc50a08345775ecd51772fe684b781667daee3ad7b286d695a2de3dc5dc7c8eb5eca199a1be38c6ca1a0fb6856d5156106291502e4cba4a45471ace1bd4d461c6fa2a1a95d4cea4ab7b160fb2f45682b4c4a6e8a8fd604eb16f30218b4946c8d114e8781aa428eb1b230a66b16a09ea1673acc299727e1661974dc37ac5ade75a6a2d22de5ed3718527e0bd6756962cb6a4a15a2346283f8ad0bd5bc5f48d3ac7a8468be8f762d6945509038cf5066ad28aace06fa2a3d5975ed131691f24fc9b82b466ad20eb35ecba6ebd84549f8f92bc35a36a56a2a4fd8b07db2e2fa3163edbd3029b9d6b781727e9d235e9b82cc448ad21c65ceb3ed57068b7a0c2b7a848cd24a37a7ead218e44c848614d547d4105689d1aa3f5bd3ed6751551))
(br 94
(k 9 14 0x84a1a17538c2ea71a1a1728aa62b48b684257521aa085bc3ad772129fa4a1691693ac2f2ba8b53bd474749aac200fb3ad811a28ea8e4fc92ac21753ec38d690cbaea9fa622121d61a36056f0989b238c4445c884868d8135251a6e274518851162b8e33eceb65d7502d5473ad614d55705a915212cb8b98fb6045845d5212de0ba9b23ad095a41468e9f6a3843d75084a1a4956950c0c598a8ead24553f16f16f1c63443ac71a6aba9214dc3ec5d44556917f0ed1b238d976045a4d150c24a1d684ade10f1d61d684adeba85bd255a541010d6f5855d5573562ea49486884a6a3456f4dc5d48aa7ef78849151821f6c0821ab48718eb3ed1d242455471152d221268a8622a9f8909354ddb95643ac4e8abafa31c4c47a8c389a9a30ed24a4db2e604eb5bc24aac89a91544c4550906056f2f628e8985d55737a6458b1756056f425350b79672f24c85f56f2ce84a2a16f5640d9146b7ab2d689a98962cacade5ed9706249b0feb79673f5253ad370c1090925334ed1d2010a8eaea4d49290e519c609d116ab9670ba9fa0c52051d0a315227428c548c4916275bd4956f04386f102519c626a42408918ab093a38d1d51ceb3ec32630a3d5475b413718e84aea3f426e31d091fa7a92559c5d4125645593167596d0f53e56f5045b45642826258b2b2758b78b7ab284a4a1250be97231d093ad151610c724a6c83ed7522a494e30928c718ab78929c635a495613ad1d5a551)
(br 220
(br 67
(k 9 14 0x1770ac8585a51fa5b5455dd4702ea7c8eb474b69255441663e451ceb1e43ac544bc9f22cd971faa2ace28a3f4236768d51c659821a6f8e35b53111d18132e5b54511d0b097551d452da669f21c675aae086ab2bb9510759355641bd2ea848fd0992128a9d6a8ade02ea62ceb3b47ca8a4955159c1c6ba8c58849d6b7aae9b8ab81455d428a7c8c122ab69beab94e10d2daac8988a293126a4d8768f52625990762c524a2aee13555ca48baa8a15a3d476aa215a334813ad6f43c3561da3265bd1d5e4baa8a02d4df604baa6a2eaa48a386fb2e0434b5604df1d29aa8aab81814d5571754851d0d2a7e0cd1be538f705c9be3ec74a8e7ca8ab0863d750df316b78197354639824c4df1d2175212b69a50c14d4ed55c694cb83a5773264b8b3515595cc16a3dc2127b8e33547ea8a2b20c4b0a6fa62084b2e6f8e35150d1090c49595bd510b6b2e3f468aae13121a564a29be18e212a29d6a3a2a19a2a2514df02b54518eb39d610928a6f94e2ae71a4a2a24fc2e4638d53bc3ec6092538c32eb98cb91f1c629cb7ace0fd14ec596116d1971fac59795bc12ecb84b9fa44d67544a48c4859dbd17214562d6f312538a895928a7ba7e1451852ea6250d2c246c71b8e5ccbc99312e3f49faea13f5cd4522aeda8e6f8b78bb85e59d30a285470ad0bc985214b7a8e32a8a1895bc26c59a8e6385689538ceb47569)
(k 8 12 0x2124d48e94506fa2a4c48eb1615a3b4514fb0ed08a8ed62c7e9814d5373ac49430475a3a1796142e4b78af1be7d8ba9d665d21191544d591b27e549515e4ed51498ace212474475492622ea22ab79810c5a6a3b509262475510fb11a322869810df1d67e8a39d63f49faea2ea48454b020eb3ed853b428e758c28df5cd1d515570544abb029a89f9574942de7590d02de87b024fceb17276a8a1526149f85498551c545350b9a8a86a261820ae38ceb17528ab9a3ab08d285bcbb9d62e66f8e35149282ea5a8c2a424245d51537c718898b9a126ca1a0bd96f5445cd094d4485250c11352d451d211374257513f12e0f29b83c91b3ec17234abb99725c59ae6a29da11b304544d28b54c42de59c570852dea38e33ac2aebb8a29b234428a42460b0a1a54853137d7347559))
(k 8 13 0x1d65158b0eb60535092935222c588a8eb514fd09289aa8a1974d5813ac849313b44c426c519d68e89a88e93560413a8e8c0884a6aa2ae60c0a6aa2aee0eb4444c4759452e68e87e8c58cb1894359718b13168cb9ade2e6a38f74d57555c4941755dda91476053509aaea8990d12542406890abbb4a27ed095110f0d91c63c9134d5450a19462bc38cc116609b0c528d473ac55cd58c12ea5bd73475611770629253ac9d16f2ae1d692aa24249089096aba865cb5151645453b418e768df1b2868474988c121a1a53025d51d3644d50955c37c37c584ef474928bb9313b5210f7083197356658d2b0a4b8769092cd455cc5e424a4eb3a11537d0d0b79662ea544609361422cceb3b50f07b8af514929510c10929455bc5bd5728e759da0b504a906609be1fc21cb79462bc5bc718b784296f51d453ad1d0a32122bd0d3ed59)))))))
(br 217
(br 37
(br 143
(k 7 13 0xe1515671511b2af8708f50839c2848535632f6768a28c11211fab1a9a4a57718e12e31c79514ed1451de55c70a12b98df1452be7d86a84489492e4c4535735154120c0ed58caba9a09715ebb9310d10c598e76a9aa288a8c106399a18e909da42468abe15e242af9f612929aa2a824d853563182364a88bd98e2c62ae1dab1a9a0e11a27ba8ab98a2a823ecb3)
(br 113
(k 8 12 0x4a9d68eaa20fe2d44a85995a275451870fe30e768ad3ac8e9314844c4bba8aa184948a9522144948a94512522a3787731c1575154d059d515351520c2427694d1452ae58d250bea8a302a6a2a39a6e0b529a36575089a9aa8859d4d1c208746c70ac6a2a8205495a92854a2a28a86812a5aa3a15231d0d384434758434a918e3051313f0ad37c304fb4754d0609aa2263845aa1a28a0954946fa7e8ea52b48868ed1ea0ef564a49654fd1d2d455c7787a9521294fc3ad412d5750898c143424a4a81f52565cc39674fcb54756908d9da0ad3d52509293a09d142638772d246cc14755114327e13a1323451d544604bc9251bea68254870e68d831cb91ea1a28e8c08df1a2a68b524a56a2a22a494454525870a894d1ccdf16327e5452514927e5aa3a14961c29227d1d2d4a089f951494f53655f)
(br 123
(k 7 11 0x28a61c30e5dd434544545149fa3a708418b30c39aaa184aa3a10925c4489525c448b347466a8a948ab81452b46f16327eb09066f84b8e115268a9a29223a23a7093210d20c1522ccd92641c2a294d2528e9de21a59916bc829aba8bc88b5151b242434d1012e305294354303bd2925c70931166a2a12b98a68335451ea2d25ed0d4a54105cc891664588694520cfb)
(k 9 15 0x59d4504557955d511571576049f8a8b26ac84c55127e46cab8485572a29b89fa1a13755c9f9672e6a2aca18955c27ebb9572ea2ea515735640cb136a2a1e27e61d7315730e9bacae5837c75aea30a455510eb524544abb16169564b293f17d1fa3b43b47492ea8887a825c8b28c286facab4884aa211524abe96555d371412ae4fc6fa1a09732c3ec8b0ed13f12e779368dabe2ae28ab687e83346caca5b4594fd54455cb99675145908aaa25048e85789d62c2d2454834dc8d8b98cb2cea290a1d641c4dd1542427e6689f9572d44e88b15e4d9c20fd19ab480b54749720c19a22cfd3bc3bceb4fc5a490a861be5a45a5370eb0b521ab490f4fd59057ceb4fc64c166afb0e90a9213f1695cd59087a7e2624fd73594b3a8a1de12e3bd3f0df4c459828a4b96617d524548e60972cc3b93115f3bc8b3ad574a413256857cb918a2c8544494a2a129b8bda1e3b859d4d03a9425482be768ea1292844e98a2c97e0b194d4dc3142757f43ceb2e657c45426eb29913ac1d64e91b21aa68988eb4a419a448f915f15129ab3abe4fc9d2522be49430258ca2aca62a6e75b565f83ad671311f22ce57ceb65cfb22c5a47c9070890be2a2524f920e5697327e0cd3a418e8e9bea682bc2fa9a0ed152b19094c48393f4a42a22542f963534515310b398e4dcafa2a2ce57cb9a0e708668e92120a6ac62be5cce11633a50731c1091c2b484255157d670b19252e4a68cd2129b9bed58384515290b49654dd5704495a25d5f37d9720c2367a88a94510f53494ac659d25050d1d57d090a693a0974a4f5504eb1a221a0eb2752522a15e5a9d21094a4484a8abe07524a3c8d58774a49d0f5212132274772d4ed14516350458c2746cabe83854aae11528a578869152a44eace7081ab2b2a29075ccb39572640a2ab2b99da3acb49574a45cce1169169524a08768b4a3a4955157d9732c7f))))
(br 13
(br 175
(k 9 17 0x668975a48385a8b48b526c45a7e2ea424c38475212d2a48b4a822ae23ab4aa2658599f6115062a2a3e4508e64181cc8325c11c4a45c9069f9be11d524a88544baab2be85651508112e4255127e5c8b4816a8e9362cc2048b4fc5947e921302a4a523022fa455574dceb04398b2cc1d87316327e1f62f89f8b28e918a2ce659d64586f93f17f2ce18a27e1b97e2ca3d45f3ac736ac18e7a9090c70cd16a2bd593a423a428c71663463ec638b35348391538416320c58c848e6d79be4fc23a454628a08be282424bf1cc356425690c5544314cb22c3ec5ed412cceb6fc3b4274e11f61f24544b9be0424cb5d4b4ab25949b94927e34647445509544eb65c7f02a24ea9a7491d1c221241c7c95729a7686686691b3b42a246d4d384fb012e2ba0e4d8e91c2638b495719a24a11b5349fa3a38466ac60b513a5844aa3a16120c4f99a2f8484ab9da13f163534cd49413aa693f4749b3bc3b410262cfb4748a88e9151617dc7d8a1a3a5348ab8e23a4756911a2a9492868e915705071294fd8707111d29a4fc7d0b2a3a4548162c4fd9715c3b48e9151bc484534315490a110aa09fa2a2254bc83f86f4241fcfb4744251509718e768760be45423a3b48a8be4a865d1d32c5b3acbb0870428be598264d918e3ac3e42145ca2a30415930e42a2a7590e13f2ae1c22d28eb0e2f83d44ea4a1f2304b494d27e8eac63b8b61c23d421444c8a9523056906090e6388e8f51c25a9060605512b28a9d60b5454e109f9511b2928928235592d5153d458c544d1b6e4fc24a9f8df65c13abcace09d22a6053f2c21813644e9155345a5490990fa1d6b383ac5d2855161d1d1cce309492158c8a8384fd23aa483168daae2426042fe639213b563534a087485351d30a3f442515384504f55451f)
(br 166
(br 125
(k 7 10 0x3b98227409510a2f99a2ce51ceb2cc3ac1613ad5108519ab4b0e2a251475aa24843a475a8a4082bd211595458959c2544e99a236514e117c1ee668e121c59c2f95eb997612150c23ab48335df21abda8e2bc1fa1bea29c20955a4a281fc95544ba99a0a29d25095eb390636e12517c2ec5761c0708be15d69242c3ae64dc1aa8e8eb03050d1e4428cd5a409d37cdbaf65fd4551c9b)
(br 180
(k 8 14 0xc10733644d89493733426cb09c20b13563f8708ef2ec16161ceb1613bd470cd0ef474f7051486a3a6c8e315113622c7b961384a75e427e418af1361523f42a45789b18e8a9c268851ca115a0e67189091510a28ea28cd0e344c18a7b8b998e2158b30e2f2b38e62ce316ce89515a5e4cd4741128e90d18a0852548688118e8a9c2418434b3a7e0eb2c4428af6fc2ce7588710d2c253b562ce25cc98eb51c23a3348314e21c579ee4583b85690d18a3989b91521a3147910d36a5845141e451473434b0ae62e661d3751c9b37c1fa708cd0b997605f37ca71c689859d932e662c2cec78bc952344fd15a14e43ccd1ab0f75cc22d67435455041d237c9f8af51431c4fc61cbb3bc1063f8c587329cdf334718254638ad1634a459cc5a7e3f8b195727e71819ac596d61c5150f2eceb00f24d94e6f8bb1aa1162ecef0584b3b0e5d9d630e4fce347525)
(k 9 16 0x2f2a29871ab14e28e28e598a390628e4dacabd8759590708eb01848331d13545150b315e15e25c8319335645a8ab384188b04d9be09b37c7729c31c20c850e6274e355c0cc4846c8de07ba8a58c9088e4583dd452c624a61d2120c1be364a70c3a42514f71cc3569091f334899da3643643b4c38af48455d4532c1471cc458bb23eab8a2a7e7785387f1bf242242d591f20c29c9b37c7708fb4616730e5d876a8e1be8fb221ea31446cfd2ea23a90b821da1369298714559428aabaf22f21a2a288ea427b84d8514df58d1f75c5ec6c9751fa28e3dd4506a9be28ab3987485ab18407947466981364474c09633f418a434669b23a46aa4204b8a9514ef04ba8a7a9a228a9286688715e44c6042c28ea420af0e64484fd470af1ee8f8bea290626e514484c09450a298717c7326ea391f26cdf2341b23f5630af34621a47ced24aa28c391d4857f5cc2c62c68daea10d59c59cb697358c2c6668e146cfd03d58b0cd1ea8f87182ec7198e41863a6e89ace236b1aa207191f64cb9ace58c1d638c8face58c10225d672c65cc58cc59c63dc64d1f185d70d79d758c38c2ed2521a47d672340eb12e4584b8f91c2418b9976b39636ad455040df1d6469631572c63b8b1afe0fd5f45993774c58dab1fc26c384cb1be53861ce915730e7081daa293f5fcbd9573ac5fcc72ed0f)))
(br 148
(k 9 16 0xfe4187337c4c49f88492e768e359c24ab49095841d638c6a85c9daba8b6967515630c99726acb9871ad203a4f75cc87a8a29c759071763dc71ada0b39be38d6936a6ad75505631732c60758df495694fc9b84fd7521a5a42dab4a4aa0ac204593112e26cdf16d38471ad24dca2aaec785d47e82ccfd212334f50da9d617683a4ab188e8eb2d22ea1eeb996958d431bd03ac77a12928fd19ab48f555c1ee5ccb31af2e643d311b725c2b4b983a46fb0a5a4970668b513a6f8d69da38d3159c3acb9aaea28909750e311d3047a8eb55d495f410d0fd644cead204d99a3f4eb062d973ac898e15a53755c0eb334b485b5093d420e3f841c9b2ec539fab1a821215cc1fab9a7ea4863cb9ac60cd4242122e57f4356950c5047d8384354669eeb98db8f758d6902edaf21eb19573ac1be2ecc51572ce5cccd4c40628d5675095fc11d424f72ceb99410eb43d3f515650908d0aaeb981dab9a4219a42459cb9a4ab4a862e619a0c738c6fa3a06a9ee8492eb485a4cd2cc43c7d9d6a2806f962e190f6fc5fc3ac55cef2ce8e81ee4b9aa86a12b4a7e1255a41fc538e358c434b283ad09495574dd5905eceb5143dc769455cc9b81726ad752f2615452e64dc7dace0baae690875a7eb08475a155c0fb3ac83ada1be25c4247d9d61be2b41ee84ada6a8fd19aa28ac91304ba122b212e3050937c4c4e35d41163ec2e462b0e6f821cc118e2d4e317b30e38c25cd53dd6d4342e61d6116c2b0ebc8bd9671852eac39be0831667b826c9737c7780c55fc6f2cc0955157f2ead79873ad090254a920c598599d605761c9b3ed1d5a547)
(br 112
(k 9 14 0x2d21614747e9855241d62cd671371610af4dcd7ace10d4dd7f5a4112bd9673ed450a3ad216951cabac21fa17238c85212b49374547a846c8a9a55a51d5442c65857321e21a58465cdf10d2e684859d090df0598de84b5e5cd1d5a54563c55c43451d155a416930e848b530aa3ac22aea482f46f86b48112a2f53709d43c4dcb4b0a8a82128a9a55a4c3a3aa8b122122d21fa5a8a89eab683ac3b4869721614348490f5a58f5154109f99a2f68486150d2a23d56d03356927e51d854543145a4112c2ae64dc878bd9673eccd0950c72cc4e91527e868759733b5455645246c9091fa2c2524cc96707717298a8a1131474257f2f62f62f6e19061ee8a90d31c869bedf8a4af228a84b5e2920b36d42bccb515730daa8e35629d490e3545875a407755cb9a8a26255c9fa1a8784c4758b32ce668bd0cc8a951441d51107424ed2d218e46cfd13f1fa19a3f4891872cd0d50421414551c7915e4d84389b1512d25143f8872a4b3085136514a8a6208eac238d5103c8af47459d09514eb3ec0f27583f98e1153ac7308516641c0a73f466aa22bd1520c28e5788a8f210a1cc3c8af5449b4dd65)
(br 94
(k 8 13 0x4257d5a4b2a4a0689675a5255644348d8e32c22d2455594fc4c4b084549faea2c636e65d095a418e878fb2d2989615940c7424928fb5a418e4d8732c68789096310d5a573565430718628d6aea75ad211d5d44dc8e9095952107182d4e3435692e69888486150d5cc7d9375654705f4b9176849d6345150425613ac2c2c39c68e83165c86393f38c386c7ac2758e9494594c28f503997904db12849d63451507a9096240fe759635943acc2ab292a6e1252da3b49d3acb28c762c1ea758ed5f41361fceb4dd0f056498a427682eceb1c6928b48b08e33ad1d3ed511630ef1c6365590a8ace4fc364b093f1764dd633ac1d6b289f90f18e3ac27471a2616133463972ba85c84b8b31d6ba81f4b9595093b41d2b4a1a18e1c65a83ac59aa24fd093d416544c7a96d54418eda875a6e46d633f541)
(k 9 16 0x15161cac94551c0bb0e631d655fc435570c758d0f04daca2caa899316561c594a2aae19d30aa8826c614bf972a88f517f515652b2b1a6e18955c2ea55d1d28ab0855d1d21a30a4c57528aac8172a3851d1d212c3a4258c0d94c50d2c29f83dc5d9974c545595731612ca51426c3f4a29d6a3828a2d83b5451fceb59c0b32123050d4854759455d5929223a495611610c89974c5650768b925d5951573055cb98fd5945cced51428ab28a293f5650d43c17b3acd09da292565850665594948a9456745148a8f508528a768a2a1a2c61d644cc0aa23d4a488aa8a7eaca9b84948aaae23a1094dc71a2a4c5510d5ae61d2598b99674c48a832e6ad253625e498ace176b19d6a285d48aab2594b0861d1d28a455511450eb1be3d476a1e61d6350c514ab8ab9453325d5735257d1512c231e16d45422abeaa25958721e187544a2a6eb1845486909262b296d098a2a26286ad2a38538bb0ed1d60733ace34dc0334df595314345b45b43458b2f2a89374541972eceb21292ad2ab8a295905949915e758f95444c4ac8fd10d51432e2eceb49569092aa251c176758f9166a29f6b382124c5213b456428e56451d3f37caba628682d2b399730ea19571654fd250ed2c61ab59cabafa0af10d25d69166ac84fd9713f6bd655157321db9))))))
(br 166
(br 125
(k 6 9 0x2425143c92a1ee5989d11605f21c3f976668718371be1aa0fe718419be2f830e4188b3bc6f99a8e8b480bb5951d17d511912e6254cd13a22c8916613a2ec5f514e10c113a28e59859dab14551c8b07f2eceb)
(k 9 17 0xc71c604baa261d471251fceb0f528a03facea885446f98759cc0a2a55ceb1cc59cab9450971652ce8a87aa4aa8906356226a8853aae0971bea2a8e458538708d917c2146c86c8de458b184b8f75149090628a27e514a712118e514f71ccbc92555c3f8df0d91fac389f97b2c627e3fb7e18e55c9f80d51cd1d55d8751c58cab8609668f81fd3f18e27e6f82c253a7e1fc8b196d58ee11330ea391f0ab93f2c67e9750cd485c10dfaae37c5dc29ccd226384bb11d0d1514595213dc2ec7a85d98958d1f75c4841fa5853f2ea12ea292122c5d412e638f75143352120c2263846f19a30e2f976d58c2017d6546c86a3a33412e22cef04ba8a7a9a228a9285487f182226459be4685d47eac601cda13b49299a908b19130be0e1226e68c52ea7685da4aa2afeb9837c8b0a8afe58ceb061ca889d28a7099637ca73560eb32c539768783547a862d652c666aea0b28f529d3f0bb236b19fa2e62e658468cb98852ce5856316311f59c777b459cc29732ee47c5dcbdaca5842c6284b38a72ec718f723e3087188b23e3bbae2ee18e3d5671912e6b184dd772f663d616ad4505f4c3b225b56301767e8f531d1323eb3aa2a0812961cef29c14e59a8209531622c584c594e77a4a24a5846388516322cdf0c383154722a458399c66f82eccd1faa082cc9f88518e116d58fe12a2844f97611a254d08ad16162ce3494eb051ceb1a229d790748cd2ec538e350414e459be8983045d9c658428a30e869b23bc3bc1874a5473ac8b5e415a27c4a9c61520fe4a83b20c1cc758568a74a41aac39732ceb09166f87185488b3bc6f85387f0c138c730ef33409f8e63f8e31165f8bb0e317622d873ad2547418b594435155dcb08a88f706291561c7baee18ab08c38850eb5848b5e422c08b255152a4d1013e54a1ab2862cc9a1aa2a82042a2a5848308a8a215a254eb22cdf38569))
(br 148
(k 9 14 0x51c212608eb50c5dc22d6517d59d4503dd095847b8ed5649f96d1310f568435476aea0b95d44c460ab28eaaea38b1876a123346ad1d5843b5594854317d2ca3f41fa5d5654fc30e8ea4218b262b69750ed5f5575240d1afeac874ace4b8abac63dc831762ce1ee688e925c55c31d632cd770bbac651cb38778e11d259d654fc30a749090b1b0a524ed1f698a8ab98175564ed5242eeb984fd731d6b2865ceb2622ccbbaae16625c759ab58d4543c524ac87a92558c4943ad6555d3705c97704e9da988548c72cc9f83b4971c284a8a27e4243f466898ae61fab3a8ab284253f2f6b08be9250759ea5b4988cd172ba8708f50813acfd03ddaf1d24c5911b70b312ebbaf232663c5cada59d4505a97d28a768f50bb3ad0958d41022c5d9de668b91c60bb0fe22c9509f9435b46695275825d0919a0c112e418c3862ace459be14744ce3054aca314e14343acb2875aee0df1d684ab219a5b408b3ac3ecd5675d50424973ac3ac7196a0df25cd569412a25cd50b38e66f84a9c61912f64a9d6ba861d21182c2a8e8e875822c75b2e2ec538e109fb2e29cdf55c1be8e8e10a111675a8e7e850825c8304bace459be19a29c7b86697651cef0599fa33412a59889474e108e90a1c21ccb5152718424bba7e5ec1663f8bb09538d6301164baf212a25d0908b3ed1d51ceb51569)
(br 112
(k 9 18 0xb4a3aa48b38bd9af2fe2f665cbf9f6b48425672c29ba8aa385b48ead21692aea3ac213f5b4c2a922daa08668b514e3dc1ee84b5e1662ec9f8b19ab0bb4fdad0769122cd1d5cc2cc718718eb1fd3721e1123ac598bb0bb1663ad612ce7d83350d1fa2124fd6719d2f2b185d8ed1a24fd61505455dc17a4dc87aa2161084a2aa89a55a51d1412921371095a5155458514708a90d5a5312921ea58d415b5890a09092d24356d043d5128ec2a2a17331422a538b30b308b106c092a6689f8b312a0fb254cd10f26e5cc9d43420c5993f1d676a8aac86c8fd2121764fc988cb51428e4fb0e2548da3a3f44747ea8a2ae61d0d05a9c60b51be8e8fd46c3454521421a21aa29495e451ca4b0ebb8c710d12a544a2a12b488d8b49811faa394305a45f0c3ac275a3a3f5510cd1662362b486a621772ce8e9d6a29f627e0bb8ee758cb51463a1e22a1327585848a8fe12a639662a251417a33551454834dc18e5148d9fa1d627e7e85cc9f152a2875aa220e849da0ad3647e9ea0cd2242a4639664fd0d50565)
(br 94
(k 8 12 0x75afab48b1aca9283b475aca15742430445ad292ab223638c5a5592c29f8988b490d18e38c18e38d7517765c9f9d618e84ad292aca063d7517330e8eb5690ac2031d094956916958c6885d4849ab48443d156049fab2a182ee86ad227e27eba9695642ea9f96958408b3ac5ca4a3d4ba89285c8f505f8fe758e35d5ab0f51fa0bb0e620cc7212f7acab1a824948d90926276875a225041c63ad6947418a75862909262768a09ea0a142471a2abe87a8c28f53f431c5a4e31a28a8584eb1b51eab185a49b9d684a4a0718c73ad694758914105d8c73ac7182f64fad26ca4a0fb5a51d22a2da5d4929daac82cc6093f262768d919708b0fe8496117631ceb0929d63d48a8282639d64c47a91d6bcb085488544ce359551)
(k 9 15 0x2daee02daeea295151c1613ad5161c2b2ba96311d098a3a4244c5755941dabaab22b25d55751c4c4b0a7e1fa3d54904b85da7e2cc4fcb1a62b283657727e8e81cc5d8768e925c59aeeaca8ab9821a658e60e65387f0eb2ed0f1512c655c16338cab8a291551ceb2cc514ac8f521216530ebf81dd455dcab9d639a6e1450909c6bb9091f45c8a496511d24a3f55105d88b59cbba8a7586c8df0d94345dc988d9185262304df1cc5146c8fd182898ac84fc7359407325c599853b54542423a908fd0989bea297204b996a29eab985cc3d5650b19d676a8a2b25950d43c17b1791cc459d67687a9456745642c6424b38973b54561443421aa29fa28a1167698122a0fe51cfd3ac0ae758a291520c51c8b44c514f55953707e91555c22aab8b28c5262455635442eab188eaa20eb1ab4757516a495210a7455430bb1732c64c48a9be07e9165c9d226271838c4595a1764b9313ad450eb23a2ea7aa92be8a884549295a435892ee564584ab94928a2c224aa88668b55158f0b4a2a1be3ed4521aa3858525131292b6b121ea28a494cd1155b412e5ccdf435592345442ed450cd0952ed5935455c5e4b197751427e9293129231e0c7176bb8b3565455cc1721cca7176878a493108daee56545098b22a89f67689284859756422a758f51634c5430ed04248d19aab87bac68a8f55445dc5cc5ccb955ca89690bb1fab18458538e65d47e8538972e64c591076976658d59691be3ac7d96ab3a8a18750cab8baae6a4afa1252ae3b4eb28e59cb198e25cab90608a9c6758a72cc51cb195714e4588497514948465c4fc5daee4c5455cc29c5da1e19a1d64242eccd4942b415ac099a8a8538e91be0fe2243e8bb166759fa14538c7490917337d0d5a41772cccd21208126e38d6728e75846ced21a2ed313ed6521db9)))))))
(br 229
(br 25
(br 180
(br 166
(k 8 11 0x2551f58c519be177316a29f60ef1be53877976928b185fd4524262cfb0bbaae4fc4fb1658cbb16334262ce3494eb066aca31462c7d8b88953146885486890a7ea8a06caee62d6528a0e662a1a0f75dcc59872c60a32f4628a912a68858c8330e6fa2a7085857312918b0c54a5772c2c38c99730b996d2c261c8358cdf0584df1de53818ec39d65d8bb80fa4292ab19c69283558b1772fea3861c7b9c20f2438c10f7182c5ae67da3a0c738c4b82544b9a2bc8538e337d13)
(k 9 16 0x177286cea2a3125dcfd1872ea8a8fd51c8685451521ac48668cba1aacb5a15951428a6f9093168a8434e34948d1452a20bb316468cd1974355935435462cb52f2344baa2a494ad06fa3e4544fcc5a4a66837ccd226242494eb3f43a45ccdf435650d50b194729c7d9c60731f65bd450b531c719d616151c869450fa25cdf47422a758b924a1be45416f1f49f1469299a125514b19130fb24a759fa18137c84987084a8a5658b04ba123a471aee21289a1a0989453168a9252b42de62d251091be8a99a18b3348983ed453acfd1771735140df5ccb7b2eac95715928a44c988e351d0d21d710b29d60cd0eb0e684a4aac838d1d05b4c49d6335614953f0b2875ab28a82de75a1258c38d594954316d1632c65d89f9c631c5c96f2c2758428b92de31cb099a16f1462ec4b9d684a4a0c7172424eb4540eb62d57071b16189494b29d6b78584bb58d1d544bd0c58c75942368998b2eea483acad0bb2c62245990f3342248f91b3f54509faca3145c4d695918b0fb212bbacaa2a1a1a55441312d53f18a5843ac848fb515771450a29095cc6acfb30ebb98551c51c5bc8da9223e31c84aa21d6225455951d1430cd2de4245e96d56437c254868852da84a8a0bd2da6897908304aade519be1022844a88504097ac4a12a8a2a7081d6c5aca025c7365d25564316c78c590a31e595090e11d6bb81d6b68cd0cd5dd255842c61d63bd09475594fc16a1bebaab20669c2bbaca212334334ac96d2c625ceb49543089a1a21237c37c18a7d87319675b561de38573475470849973ac1c63dc8d15a335430354669eec588e8cd1fa75ade04b8bb3bc35eb29c2c59135cc23a75973226a386683ed1d38c1527d9091a27087d89721e0fb12e8e96d424929d6bb86683ac6f92e2a45397319ad28539fa5b56351529))
(br 135
(k 7 11 0x17e32e5bd7704c4df29c870771432ee3f83b47707f2fc18aa29253ed6f3ac44cbb875ade29ccb0759da3ec538b188703f945594948cd1dc3b8c22d86f0fe4087697275ade59810d19a2753129cdf17e0bf5bc3f832e3badea19d62ee5bc32e61cb7945384a732c730438eb0e129cfb01bca2ae6898eb32cbb)
(br 125
(k 8 12 0x1460f926261ca315126e3dcc390964d5728629a4c464ccba8a2ae59ae606951d5242cc7ca8a1da23a494a30ac9663e5450e91c27eaa2b794d0869c21fc3a48307f14e29a7097619a1514c42154d3846a9460833dc254bb0a29c23a4baa620d128c5d8b53e410a7b96643aaec581ee51c8733451ca905490e1ddb72dea292138c4181fa708514e12124f833470aae1c242aae5bd450cd29a909062f821a4e8f7514bab1646d5721cbb0b908da9a13a4399a28a484c38a2972718585472ca8e93529aab96f04247b9661ee44a3a19a2755712a315a546cb7a8a70946bb85fd4330e356a381faa88fe514514a388e945544a301bd37544a2b16084b2ea288e88ea12a88d2937565930594cbaa2514a311d0ee2a2514a3645435bc2a2a29872124dc18128da504e8be0be4397665d8b55ceb)
(br 185
(k 9 16 0x16a53429a899fa9f86ad612de0736ac4356f56428ec3aee9084b865d132de4fcdf04bb565bcc70b793f62cbb9eea280f2989be31c4d4a294d18743443498a123986083f54d212d08bc9096258b06f94e51d1305a93524a748d11c2bbaae14d4847e8e90a294e77829c8faae5bc4fcb514d3f423ea693f1f225d4537c4749094d0a71324fc205290bba1268a8a7b825d450d124a47d4d31d6314d13521a14ea6aae29a63ccba8a28a10d32ea28f54c5710f56255718156428a708f5534534a29430ba9455bd3113129a3450d21dc709f929334848b918e04c94d3dd452c26c828a8e8c53dce15dc135212ab8b7a7e7688387690947cc70a2a3a2ae595090a2a3a424e1068a52534d53dd8b28c16f0fe7699a4240fe47c872ee0ed1fc8fac66385150918e08118e4349914728a849b23a4689ee59819a3fac644c3846690621c314748a291d384f70acaae4fc8889489f9c227e5650919abb85349f94520c5148492eb19de5d84243e4c796a29a4e8bb5145352104c4b513ab78b78f730e24a434848c09892ea61d3155c7371c2ca5a86c90955c14e65c730a3b46ab86c8e91c2d5a8abb821a5d4b510d364a690955c65c65d570594b8a8e398bb4fd4544ccb)
(k 8 13 0xb7987115197515771212a24543428a977515630514ed0a2ab284afe2ea515770a2a8e594bb8849b55656f1570b2959494848bf08eb7b1675837d712ea5e59714e62d571752b25143d470aa2594c70cd1ea6094562d6f04256f31c42521063a6a65d455dc19a6389703f4df29d5709286f8a94558911526ab88609155944baa21f22244ba8ab190610955c0ed21cc728a0ed1bc2a2515091fceb5bc53815921d6f11351cc711530e2ae28e5bd513b4544ac9451591dc4ba1275b261da4a4849211b251466ab23f46d43524caca165645ad5456f14e031dad61d5138d632cc21c3b4848c50ac9c6439d603adab595451250ed24a435750971d6a2ab21ab17964d4530ea6aee10e30a8986688716544c25ceb62d570455875942ca908758cd494425355641d625d2513522a26a454629d642470b1224ab883b41f476932314eb1c2b2aa21c629c5949a8fd264b88448a73854558cbb)))))
(br 175
(k 9 16 0x7691d5449f96d70c27eb6b0e22612925c2dabc8e675aae084ad24d5571695242cc8388ead2455510b524a4544da7ec583e44e90955c9fae610d6045d4b4b864fd4302e462aa2d582c813a628b2d597e1a318eb18af0448f922ae393f62c0b19775350731c6fb563160baab246cb691d26ae39becb90611d544434d916a0b09d63651d26a435091a22a25d455d3509fa3a27e25d092d458458d293aced32c7f0234448e63ec6c82644a88762cc72cc2ca3ec6399a08a98e5c88691524a669d21570fd1da47459aa2639c211d2b42253f1592da50c564af0a89fab1863b168a85b4868bf26a8491d304df20c5a4748292669122d42d4669f219a609da26e24a474ba8d954420e2cd5115cc70ab9da364bf17922a47486b8e2fc9bb561b22fc6388a8f94dd8b1592124742d41648721ec5890969212a1b2e0b69da4d48e9f231650c4ea2a23a6ac46c4e8e3a1ac5982179be4d87a89d24a1ea3856d0e14341fc4fc9a9492d4909da6587684386f2cc314cb9791151ea1722da6584709d0a915a4389f2fd7918ad18b30cb08eaf259a86399d6b78708a8a1212131ced0d11da424cb1f62d207699a4349a8f53048aaae3642ae768d125c5a4af08a9355443b54d31c9b0e11b231cb347c26a2d48a9c216d3028a9ea11531cb4a3a092a7e454f52d21a34fc2debc9871a28a8a4ad28eaee10d0b5454e1030459aa2638b50b79511cc9f9b216a30ea69510bb8b12d44aa7eb4a3a3024fc4fd15125544f562c1be3984553f2ea5a82925aa3a4556944c1355451305a9751cc3f8c38a109a93abc89509d2f23ec4ab46a885aad28e8a88a894d6ac5e543454eb1752d22ee37d4304ea2a4947a8ed0df3461826386396961d1d54422ad1a7e0d14743046c89d1ea9286c8eb4554d58ce3)
(br 180
(k 9 13 0x4948e88a97524aa88ab89b9975142dab79635458f09291d584ab8354a28e3475495dc0d124ac5aa25245cc37d6f1975dd450cba2a6744c50d50d6518f2ae434b788691d3ec6886f88e9d63bd0924aac83ad591c62a2614c5aa26f8fb212d6a8a494ad07d8f716aa283a47593f5bd253341be38d310fb1bea285d54507d8e35fcbba86ac957434226a89490df2e64947da8a7eae20fb594595490d110f27e6696d0df1f67ea8a07dae60af27e425655bd454342da3f434563514ab837cfd2125b551454152255510df1f6a294904a8a95445cc84a8ac78255516251d38444c3148a9c20f711f62d570b09151a22a5af12e2c8a963cc9a8a41863936b19be06692a26c75aae50c33457ae67d86842ee9fa3a71a4aa68b18316cb99a435591971773dc5dc37c70a1ab09650eb18b37c354baa1aaca7e2da58cb78cd04b8e11c637c92ab20a3424668e11c637d654354317306696f62cf716f0e15cd970758d15e423a758d54243ac579f6bb8848c51be1de6685cda52de2e6cba3aac837c92b8e1af38d771a52da7bac6a28384a90c5aae0ad12e54ac66f8a19733ec38d2553529)
(br 135
(k 7 11 0x196b9a8a1be3ed752a24fd590eb1f657a8a1be3ad7530e5449faca03b9d63989b1963ed5703b5975fc5f8514e9177274c521a3d45aaf2344cb1f63f89898b065ccd0cd5d465d215653713506f93698a1a58d6510d585431651c22ee7e8f50ed3021c27ea6aa48598598598f90b33aced115166868aa2c698a8a3120df62426c59a8a2e27a826d15384fd17503c9973ad65312769315456f)
(k 9 14 0xa28c9ab204b9be418b31090e65d4eb55c3165dc28abb88ab7eb19063f85657519718ea286c9210899714d5450830b322a4caa2b19c622a3d4708bb84c8a293524a4eab21455c4acb4675816558c3b55931d0728a1655144247a8cd0c70c49c26f9faa8a2a4182842b270a0e3b48698e0b1aa259459545454df26c10e638a2959145212439d65dc2b21c23798ec58848cd28a3f41b2d686c9faa8ac659ade028d614fc262b7a920fe19a8fa9a7686689924a748ac91f2124dc2423f82c676aae8fa9a2122128f96f11f25c5648f966a298e04e8af212bba8a61cab8514849c216a74828a39898a1a4c865d774a4514514abaee1754a4a694558c9d3b47f0e913a16528a56499098ab25149d3b46c8514aba122124d4d93856f32c212a297527e55c2124b8c703b56353434484a8a4da3e77886828a8e90d3657908683e51d5148310d28a6596a0a35149090d344252b685650d50c08e9ab21ab296325d7716331e35e435654fc2cd31515093dd731971211d61772b20b2a3ad296d68d215240a92cc19165d933ac19764cc5b4a98aca0b31f2cb82cc7ca3ad2ab2a28608a2a6224a564771121fd1d1fa758595451fa089474849d67082b5451fab8aa2b784d84182b865d51182b79363ac2ca35486b2ec38848eb4dd9304c8b22a47c8c10305653dc5b0950b519a255311523e47f04c460b4ab78448c147c9b07088733454966c5aae04a4af20c2eea29363ad6f1930425311823ad652c2b7b22a185156f1ee21c3e45145344c49d182aba3e1d255c70ade4d87f5ccfb)))))
(br 148
(k 9 15 0x5ed590bbac62de58cb6a42af85fc971c238c2124b8bd96f4c4df0971360acb2e4b96f3ac71a4ab485ddab1d623a37c474e31c2c58d28e12da3f563020c598eb65c5707699622c7a8e11d63f8d1847492ad23d58b1d671abe43d3f0eb26259c2124b8891f6042912569311971ee4b9be12e628cd27ecb9ab2de7584c4449063ece104759759ca19c6b48bb8eb16625cb7819a6fade98a1ea28bd86f8ed1ea0e30b55bd1d6042ee5bd1d4841d662cbb91219762cbba7e7eabe2ae0eb136cb92e5bc13ab7a6287a9206fb1658d6918b34658d650448b31d6af8b4875aaecb8494769d619720c758fe4b8ab9de275591131d60eb2eabb8e13f47aa929b85953f1663ac44c759770b196f3ad251eaba86688993119a86ad22ee57c3ad7509fabe18e3dc3f8eb58cf502a9661c2b48b698b2be9fa1a848bb96f1771ea3ad5f0568eb5c45491b58cfd1ab0d29a34c56f05b5315bc644f758c3b435e4247f0b915e3d51f25c1f63f844a3e38cad03b56d1a95ed1f0cd13acb8e34c56751541)
(br 184
(k 9 18 0x4fd772ce1be3ac46ce15a42f6518599d63bd370eb19626d0f0b31de46c55d313ec2aed193f2362a22d2e188aa7ec5abe0eb43caf88a8f910d1d25691b1b23acbf0eb0f90e1a8675b2e7d826e59cdf25c27431450a6e434d9236518334ad12e20e708af94308aaa2515670ad35646d6337c8310d13a092915274a29d64349715f1c2434ad09a93a434d90f546ccb1fc20e708f90cd0891828689d0a293650426cb33f4e91c737c3345c8c50b9212515971453f44e9d61124fd451d66f8a2a124945f8598e398b70c7583ad092fd410848f51c2c584555126a525812eeaf858c4549b37c708f51d61c23fa6e568564316a8a2a58cdf1ea8d8212a293f37c1ea435a5346a083344e90d37c65d4143d310eb28a4dc4dd7907597e2be4588794526e57c9b37c2fc4349aabe1363ad374242ca7a93528aa09b2b788684348337c0b32b545059a8655d0d4243d45bd0d50455cfb3dc115514868fd37c2b4a28a2a1a8481fa638b94d4868f51a24255f1451fa7d809759c599aaa2828c638d954425d453d40e91e5450b492e84a1aa0a3e1251252759d0eb1151ea8d87aa62be86c9311f6b683d470857c5b17e4dc7d9d63f84948aabe4dc7d93e44c454316b795749487057ca09eabb87a92522ac58454c744c832b450ca295709d38455d13434e3)
(br 112
(k 8 15 0x28611d54459c5bc832c627ed7a8ab4865d5709d26a515512c25bd0f09aaa21d6a2a6e10d5b459cb09631672de58dad51458d355058f0668ad21aa2a623ac3ac98b22ab9670989b51fab79570b79be55c47486a12e18a185c94558daf1f6b48515672d24fcb18b4adea08a0915292059b1658d691d641c8aaa210d5a41be8da2a3ad454dc0518ae449fa334868869b210d5bd3143d650a2a8219a4342623ad6f27e262b3a82e186691b0cd434fb0f5059a129a85bcb3435370eb22a28c658d9086ade98a1eac82d2a0ada27e2cc848b18c5963544848f52d21667ea82b28b28b797b2d2c2a1a07188b46d5121a5b51506c8b327e1a24482a44aaca3156904189b1168da2aa886ac9d2d227e7189fa36a4a3a1ab2c65bceb10909d545070df159365154d55f)
(k 9 15 0x17715e32e5ed430eb0c11d6be87691d1e44d47691d6041d6be9773f5570df06f3ac57825cbb8aa424518af1ea3ac7f075aae58ca885991551422a3b47eaa25157d1455dc28a3d48d1da4355915c3ac24a3c91b22abb9c69b85c83ac32c972e47f1151d641c3ac6c93120eb783ad5104b9315148693f5945446c87d1da4349fab2cb8ae87838c62d311d6ab8c5837dc35bccb81c6c5aa2abad243c55cc59630b19073b475ade9b81c65b47eaae2bc7b9433ec28a4c56f43c3f42de7eaea16565c77a8a9baee3163161eeb189890f5bd5107a91d2dab798b11d0475bd5e58b55d490c99ab5bcc5838c7bb16ab8cb9ab59c1963ac7f2de3dd6351445458d2521a3ec87a86be84c4cb8b39933164b9be344928c999721a46c4b8ef4dc3ac2cccbb1632ec9859ace15ebb9f613121ab7a1eac90e11513abe84fddb68c8d81064b9be3642aec293f20e77b162425449f8cd065c9762cdf08a9412b25c84a84a95a669d21f21972e4eb0eb22a4fca1a2a3ac9f972434ad0bf3646bd1b22c1611212a2be9da3a49d1b20ed25c6ca1a1ea2c65dced46ccb1fc56466822460aee3e4ed0f922a6f84548e8f23f4eb0c5aa268c3aca09497641d237d8b2c6c28474eb5a41633a46f9063ac658fe5684fcdf1ea8d88e8df21209b31cf51d66cade121236b79632ae3642c6524ac94133458cb93a4236bb8c730a77a3e1d613f1ea2e475aeed584753f04749290d5dc75a7eba83ad1d226a891568c5a45a416ab49151b29f831daf27e5a46caa28e89f95716a8985998117d544545153d58b38d5f))))))))))
(vacT 91)))))))
(vacT 100))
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
(brp 97
(vacF 97)
(brp 85
(vacF 85)
(brp 73
(brp 103
(vacF 103)
(up
(br 99
(br 166
(br 180
(k 9 17 0xd91c659c3bc6e8b29464543899a0cd23a718295450a507d3f51d365790214fd1ba3c4544b18ef18b2ce8d877af252862d7b1ee3c4af5144545ecfd3ac1672551521a354788dd0fd14a2a2788e35e5133441066e8e906a9de21a18750cb6a2a718c59673f43c98b15286943374a50fd06a8e35e4509de8e83f4dd1c689890862d8715e8a9d611d3642946691338c2863c8a50af11f334529fa6e94e31238c28e1dcdd1de9086686b5930856cc47466b566eaea1ba18937474a1ab2814aa18fd4340ee7e8ef484d50a519a1427eb5e59c8f8ef286b883f59108f9432146a8a52dac9b5a1ba2950d5142147191b15e3a43a4f7454610295ad17a6c8fd0a1b5e1fa9ba8a0af8e226cc11b209f284749fa868bf88db260cd50cb6819aa18eb6d4c59fac38644c3b661d2d598b57d211f42f650cdd0429ba3acfd2420fd152514529ba38d0d0529c62bc75a2a68a9e0a11795ec3f5af0e31aa8691f294294eb0a90ba9526e8d50d48a562c62c354759ad2957b0295af62d6329e7ea260d52ca748e306c94a354ba96558cb68b2a3e0eb1d2a483ad751ba7e96d15217735eb28cd8b698b67d75205133342142a25b4811523647799a054af65dd790b89ba44d8b18b326a79fa05edcd62cb3ae25b4ea862ca7a36689aa0fd374718b70fd3a50d5154111d19a14a214a89a219a0950388b758c810aa66976748b1857c7898910a62d632a21526094a3442dd1d38c10ad08214a53348e86698b58c2941aa528bb4745ecb898b14a2eccd544ef0608a947438c2f6c58a10fa4d8bc9671ec1660b31e4d595215e68af64294a1820fa5d84dc9b12a284a52f4136bd84dc5baf62a41e4529dec38c3ac613730e5d8a5544cd3ad25)
(br 191
(k 9 15 0x7a854a3a398af28cb184d4f511d38c1ea5d479374c10d90f53166e9fa22a4c4073136778eb57c2c2549ba2ea2c65d4b394a584544d53c51d26419a2948e9c628a62c52c878e60f23044a9366c83ad4b06057b3ac5ed1317b475150529815eceb2268a9310d504a97a7a55f475510d523a5c43ac434f11eebd8718d51d29a8fd1370e343d51514995e458ca28b39633c47591d1eaa887ab5e14aa89814748aaf6af83ac59d13326a8a6e0d61362a51f21a08eaa2af9636bc5b5470eb23a1452bd0d5ed4b058da721abe83e90d4dc1368e8af0af2c67a8eb1512eabda962a26bcb085d51d22abdabed185ecc5abe0a8965294eb3022f6afa2a1153ac7188e8fd21a78a8a28a1ea8a8a2a1aa5af222a2a27a85d55116e2cad78b6a8e5851d61cd1034e62d712c25b52161c4346d4c38758e35d5151870748cd1dd6306e8eebaa42af83025d55f0d1af6b8a2a9ba9e15152c788a582752110a2a44093543c8fa8a2ea30a2054501e4c298158d4b47ca88b289d18558ca88b195f2a2d48b189d2a22ccbf484cd0a2a3e544ba8336c58772ceba8614baabe515a9484eb060860a965d58110f514a89ea7683124d4949a519ab19e21ea2f2b682bc6094aac8274eb1eabda2a16d3ac579ab14f61c31219aafb56b1a422f62f6df87791d1d62da57b7a05e5614dd7b1a72cea1b56185152e48645432f6d5ac6a28514b6af664c57d630bdabe322a59376fc334a29710e91d6d48bf1b2d58514d59363acbb0549d60eb62ca18b326c274af3441a2788f50b1a962f69b9d60eb1a2788f56ac52caf98718b1b361c731d619169cc49af1de62d6338ca554525)
(br 81
(k 8 13 0xa51eaa295110d2a47e87883057528a46ca885b92a0893f4d13d4d50f114f2822546041fa2a99a539ea294d9125167296c58870d5ace62d1308aa264c4302539ea21e52d6d0d116731689aa2548bb94b2ae53d35055d134dcb714b05298719ad7b160c3acebc94130e3357766c6bd8b1cc264494891a24394f50ce307a8f23f44747e93228a14a28a7a95215e3d4fd3442e2a28ba8fd0fd4858710d4dd4f0a914516744d5114f11319ab296d16d15e869433f54137416e4485d5432a207e97561ca88aa2968d94e2a25f99a0c152cba83c91b51462d513d4ed)
(br 213
(br 59
(k 8 14 0x8e9823f422a7586e8e31d62ce78a3a4c8608fd11338c14aa2878a3a1c68989b9d64caf20f52423a55f28a17b5848aa6ea787e85d57d2c2594baac6514cd2621fa2dcf543c16e3f56305e4fd5ecb38b751458c3745b8cd59d5144c1913f4548b75150d50428a6c814a4d9aa334f1061d5128a529c60af9872a25d857d7728a58cb7334e9029454af6a28504c3acea883354158ceb4941813d4ac93152ca88988eb4842a44e8b3aa21672a4bd90215943535514ed)
(br 48
(k 9 14 0x2ea898a523a21a3ac768b292522a749361c63a44e8ed2dc504688748f519a5048329c816bc52a825f8ba98143ca383ad654dc4dcc391553c9b0d91a226e7588e8b8991514878cd374a95ec1255dcbd94f56429ca7ac69a810d514dd1d6a08d4afa624baa8252d451ea2dc768a70eb505910e9614624baa9eb1823a335af52c52cbd9454dc2eea28f522658d0f0ba9935dcc38c5a96316645631452c6bda82b29fa2ea2b253d210acb16a583d46694112eeb8c0b5e392584d7a9617d2ca604ba99a17516ea09813d50f58c6bc5f57b17d21e29cd7ac615e2f28797d59ca7a8aa18a29812263ac62ca08c5b5e29cc3a86316474aca960b2975474c09452b23acd11d2a38a58ed28218b322eb94b0a0b2287b4e28a44c6891d171495af58c23a14a929e22263b4226bc8d1454565254dc44c7a9251da61d0f06b525514c586e8cd44d4159d510529a23a44542ea7194aa78ba8ba963504909150719775e5251153024854f3344841a2bda2a7582f2ba92526c344eb1ba3021fc5b9c68e8605512ea2eab3862d513029b8545910f2838604c89795d4b1a9e2f22364558b0a1115302c5a9e0d56446059d15162d370ba9591c5675ec58c8d868b02454322d4979544504294d15d5af3d55f)
(k 9 15 0x14f374668ed14515e334e914f14e10a529c61427a8898a714f14ea29151b214f5148a8d911d350a7a8a3643340f26050f1b2a291550c0f560466a2aaf8a595f0dd1a229476a8a4c40238f2579a2294f507915f454eb0f519a3743354144d511c4284364f50f54740eb51466a82345130668a0a26748f520c11d57c85113274e32dc0a74c4669ba1a2364929ea0d1294668f50b3a6e1675454144ce30991454943748a925344eb07b12128a758948b394e344f53b4a914118b15e44ca70c3a82a78344eb1ea4745d45ecc08ed46c90a9eaf8c387d0549ba2fd410529ba5382c457c6b3ac6e9a23b56507a9ba3ac768bda9e32253cc5852a1a31610e3ac52b2289a82b19fa11b0e94855f1454dc1fa5147591b12e2c66c96e0d554426c758dd3f4a517553ca89630b72a2b3b9228ab087a91b0f14357b0bda361375ed4505b9891faeb85ba1eb18b3aa2898a6a08988a586e8e357cbd8af9673c51d0a52ee5641aaa8ace28a4c54b08a9d615138c6ca3aafaf203f454aea1baa894a899310dd1366a8dd5ec5b85f9fa2262c65dd0d68c42a8aa08565370759873f5410eb18138d5f53c990f11d63a41f45f99a18233428a6a8f519a5786c96ed686bc2a45faf6a2a521e22fc4d4b18bf0fa718509d652a4a0f557c58d350c5abe4c4b1aa213126c304549ea1362fc9899abd86249a8a952ca787aabec082c64d8bf5ec3d55f4a43a4fd3b44843887a8a513a4d81ea4289d2bc0d6214710fe52aa228a4842be42a2a5b82fc57af644c2be53d7b226bc878a1a7e811c868ca0ca294590d217b1ec7e8759131892f24a4f528a428d612558ca79675c4a93444b)))
(br 224
(k 9 15 0x2261f4c138c1fa454eb55cba9811aa5643c4a544c1513ac718f157d1d264454454f515217522a3c4908f62426a94a2425447e9751131ea8a90a688594b8a2a17519ab1834671aea8a8b19c92ea90abea782f6b1951614b2857d65334ba8f53b4322614bc9e21828a8c591d37a30ab1829466aae59c5653764c26e7586a8d13d48e82ec528ef57ca59373357b54525038d0f1832ca8d99a1135d4b19e21132da19aa7aea1ea5b42da754d518b3d4bab0617562cc8acab19fa2ce5947a862d4b076976b3ada03694a7a88d97d3356303a5651eab1866ace89aa2a082f67e9753ac59caba260a557d1d0645633c40eb2947aa2a2cea8a6e0869e2b188a8f55445d48aaf6af85290d35e3f44757b52cd108d913334296136b19ea354869e22963065b4c5ac67e81675b51f3343f4689ea19158c3745b8cd59d1354541078ac626aa58b19512f65d4eb1811525d4f50948b1152205632a21521f458a36669da07aa2a484c10f158c085335ad07a90a6885ec9b9d62f666cc59de2c664ce3295514943f414a869752420e35d51557c3f431660d753265ec7a8758f5605154dd4f12c53c14a3546eaae48414a9285947a8fa4d4ed52cc1052ceb26466860cd526ea78ed06a8e343d415d43a43343d4f10d09652ecdf9faa08294669e292ac611544c8e8a703356744d411da14a3d48e83c4a53352554477)
(br 235
(k 9 15 0xf506e9613051d17b2ca16729c6e8831421ba4d84dac28e9321d622a545130d522a8e8898788dd26c7585b95ea28578b71455eca895e2dc8501ad455c4a93d4544ba81ea42aa24d83795231228a545592ea3894a1ea0a73f4548b714a8eb0e688c897d2ea6142ca9097517533a94890aa266854585191316b297b3ac7a9da322614ba94523e2c65ecc3862cf55d45dc5d58b1de5ed455940bd294f51d6316316b397b5141a962d6317b30a6256744d515042c6c89851852faa29650a518261c57a2a18959c1af1eac88cd58d850a0ac661d7107ab72624644c4ac63926e4b097151462452a3a077b222cec2abeacaf6a8a4a0acaea1ea7ea9611d37a334fd2eaab8ab9871af52c3051304dceb2746097518b3dd7b4545ec3f4689ea1d629c1de3ad7b326928d15642ce55cc5a2a8985e8d11a304d9e238db3077af6c5abe8eaa21fa26e3f4eb1c63bc435751670d11d29b8a717e578538ef16e7b826e789415ec3269baae15e3ac5ed1359d51515790615631ea474fd08a8fd3d426ca19292c28e98214a4c48a83f4a709b2945b9670a54a435561474990a523a1ea7e8899c62a261cbb99a052936a889d1ee4c41aa78a3a1c68985d4b29fa454eb2657915709d2ea5ed452b22424c44e9452a25d4cd0fd16e544bd9d62a27a9da2620d53c4644fd2ea0d964466acab18789751faa5819ab396344d511512c60eb2dc5ecb199354567515410cd23a19a4746089d5dc30ebb8a59513d4544a5a3a5149b1511e23a419a5489d38d630b1b123bc13aa29155ec30e4dcbb04caf6594a5544eb49477)
(k 8 11 0xcd04d9ea1ba26d1d3044c48a8c89492c28e9320cd67c898545450f147438d1305444eaae7e9d64caf216e0eb5b45d47e9eaa58668f1086ada7eac62c62c659d135440b75456710f19143563515411451751827a8ab9652ce988b39572f6759da1d65648e8474f122ac3826d4b30436638ca52be61ccd1ea474871b334666cc993617955c336dface75aa20a93c4b29bf0b0b0e6442bedfb0aa8ac6928b18c12ea1fa5d58724218919ab1860d752c690abe0f75154111324a2e257d154dd4f)))))))
(br 148
(br 117
(k 8 13 0xaf82cab18334baab277a4a187346b29faab8136b49fa0950bf85bb5eba96ab4a3aa383f58715f3b42fa5d4fd0a534a8eaaea489285b57505b9915d4b69ea0b89752cdb50509ea356ba82f49b1712cc0fad78d6b2af25b4fd1870669ad30ebc86bd7d2eec8af65b45f41dcc38599756bdb507d4dcd38b88ee1712cdaf6d46bc6bdab30e35af25b4fd495635041662851d0cd4947a8132be97f19a284b4a3a4949b02658516530ad79612ea36a61d7f2d28eabe2ea0a55f4baaae177494a0ad207761c05cba69b87761d773020fa6a4615253056514102cd25644c2aca0b5594929411dd633f54b04285ba3a3f56907723e0b75ec971690ed23a19119aa0b461bd7b0b49416d4fd6bcb6ac607e8ed645633361fabaaae2fe1da3468e92526c2e4ba97f1b558cfd52d45)
(k 9 16 0x2365b93629c7d1751752c2b1a860893f442810ac3abe4dca585dd495d45516316d0bfb32525753f409a2a90a408a0a3659842a621af2be4dc57cc3a8628452aee282988504fd28a14128a50c7b17717a50c5091292ad2778a292523a0991468e9e24340428c244aee28a8e8f5172769a20b4a8a4d8182ac96926d1d14114526cfd16d05b966b19432be55ca296d26d090a195757c26d4b47426c564a496d143292ba91b2cccd3b42dcf7034e5955f50c3342845c5652da7ea82b1826ccd1faa58505771662f63f54b514f505a48951424255d5f28a28ab4a3a2365a4cd05255f2d28e849569282a294a779aa14514728a495696bcc38475850475752d47884291b33577007b6ad772c661d253348ead23055f0335455e4c38a2a1e57c5a42ceba96324aa2a82b683e8a103da4a24a8ead223a23aa28cd2945a4ab9454c4ef169052cc38c24488e94a1b57514b30e1ea295750cd5c4791ee30416552c52d455dc9886682eabb9873352528ab48e6061ccd4956916951457c30e3baeea590e0f523ac388e8a557c43461d1d19a3b88eac20f51723352502956916a5d531434594a2961475af58d4338c2d47e830a5ca1a495590664af94b30e928b5187505652c22ca0c39995dd6514b286aca4a5999a44c9883b47e9721da2d450476852d7f17e504cd225770cd0da0af5fc5acb93f4b316b2823b531514e9))
(br 175
(br 168
(k 9 15 0x675091ea1da4747a8b96cc14a375092b22f260c294c0b0e8e9360bca6a5f4b296161c3828eb062ca6047e91d6aceb0c19ab30ec897d0c3b3a9296558c334848d2a9e1c61327594a30e60c3028e9254448485f49924a3ac53ce92e4564c0afee48bc92519d46c2f261ceb0eb17e354cca9edaaf617b2f2758254bc9d68e8be8991fa5ed813ac2dc6a8890eb5ed1d3441752f6668bd565250be8e2322624bd9d6355090d397d0389d6da97b61c35a694c0b561fa3ad872f6c58718fd1d63542fce96454f80d1512519a0cd1d28a8ed07e94a6ea9e0dd4d43047e8a517a33525038a9e375153d43749a92522a8482645b9c624a344424928d11a32d6b19de17e5d44d9da8385d4f51da16b24a5b94f14a7185d4929ea6c9821a24245d4c49da17aa79ba8e83745e8a79412e535053d752ca7e8a79414d511035a6a375090d105e8996d54f0c5b1284a2a179264608d59b118936ad1aea0688996aca597b2ae3046f1890993bdbf6a51d3adaf05c8c59fa3748a845587604eb075a2aac859ceb1ea2e4ed0f513a3b46684d4bd1da37466ab2a087e85e89d1fa335630e9052b6a6687793a19a76ab29283747794a3b4668454295253343aced0294e36d48d8ef2f5c10eb0bd6040a1316779fa374a519a888668758cd3a57f08a9c6099444eb07e8ed085274970fd19a8a9d25ca9e1aa37430ed691f07589768d592c6236d98928d51ba4547ab16eb86e8bd1da7841ba76a363bdc105e8ed3acb9425851090e31d20ac9d2295b51b230e788bd9873365acc58a53bccd4940bd19a718e90daab26ea9e425150b29a22ca6142e2614cd495630b29752242ea615a919a2e4bd24aa79fa1753645d4ef0c59de3754f03164a9d6364b714a355090d29d52f614ab29de584152ce9a53c52547569)
(br 160
(k 8 16 0x1675dcc282cced20eac859d770cd6143567e8ed17a839ea19d316425650669093b453cfd5d51b0c1aea212335650b29753f46e8cd2da424eb076a12ba90d2b2625ab22221a375430848771721b2425af59591010d76599594cd1e205999ab28f50eb694fd5e5770ed1fa0c597a375091fab296d03f4d916a3c4f5495071c90d58b93b41dc849eaba83747e843579664425871dc1ea3ac6caf2424c5af6b2b42b180eb1ba294cd594c290d6641da3c8eb0cd1d6528d15d4494869e21420768ee2fd771ba668375ab3d4594b69753acfd52c3342da528cd066aca5b4eb3f46247e8d515e2e4788cd212868b68fd15e2e41853a59f14a166294548bd36417a294853bccd49569)
(k 9 15 0x3ac294b50418ba9c64c85f96d2ea428172c093a2bce906ad813a49b0dd0c22ea46cccafe14ab48770ba9d633474af638a9e2960d599f38d4f5d484a861855d4608778dd5a41d61aa78afa1ba3ac599813343445a8fe18316a594eb1ba334a952ca18bb8baa2a1de305690e30b91a55dd6350cab8d584546c93214a428fe181182768d129e4da96aca3a2965d453cb39434743550d22a07696d52c3a54f1dd6506e8cd1d6768614b4a9e868778dd2d21d6a594347561484185335652120ef58c614d59a1336ba9210668bd21ad5ad2ac8c386098758c2ea61ca510d1ec6085dc4bb16778b2886b4274ad21693a51553c1828e8528b923a1a1294689e229e58ce95a45d4166454850cd1c4609c622a7a8e9564166668c10c59636bce30b18c399a7e9d21755e4f55954b0d298222ad588aaea1b2b18d78bbaea424322bbac6b28be9b518b3348481fabe972356594c399a748b19093c435eba9ab30e2e45d4b19872e2669c6b4a86928bb886af20bc9c68a85ac848b95c4c0836484af2bbac6a1813a5c8b694a718eb0359d63a46caf605e8fd6acc09a534ebc83f58b5c470459511356cc982375af06e9fa604848c09ea179302d299f1c10e31ba8897f664c16156353c6045c8c38b54548488e8c39d64256555c3ac3ac6caf210d2e45e4eb1aa3c47196a1795d47e81ea608eb38d813b456436579494175294c106d5836047487a8b93027e8474e31ea26cd95dc38c749816141fa359d60304cc94ada9c63ac74a2aa7a969a814a5a8374a515ea785a585066ad2b29213acfd0b2aee614614eb3b455d351ea35e6143b4604cc9d6bc8d914f14f36416a4c85a982c08d59faa58c2a362ee3025f5ab30a066b0ec5aca90838c6a8a52d419a778e353d6947549)))
(br 184
(br 94
(k 8 15 0x2ee4dcb4a4a4c44548aaa250c7799a2e4454f508ab0e0d5a6a9888aaa22e5af4dcb4a9ec08304f51720c14347a9154c56b10d2a206b142a8a2a2ea316a889d143305250f70ba8e26089d4d4a501c55116e8a8505752a29aa26718294b6a8226226d0d060a2603d8ca224a72944da6a454d916530a07d3045c8899fa3c53502e569504ac9354342a2ac87e89d2e43162bc5447b5a4cd494e90b58549212944da9e2ea4848aa622a226a2a575159455132122a229e565152120baad6988a7a6a609ea6e85454102125d5132dc38a827a8528a7a4229e58d413f456417553d7b296988529792b214a185284fd132a7820c994255145415747c8490e1514dc54587296358282a7aa2089a82d7ac6d5878835a125c809b53c6b1d2a5a229a8b398b18b2faa7819a30aa20a61843a4508de5d8a79590cd5445457b295370335691af3f5630b48d7a9e7e8cd54541494eb)
(br 110
(k 9 16 0x1e45285189a9493d4fd0b490f514515432da28a484fd0899fa1875457f4d41464443d4c14d42bca91511ea514fd29d6b02eac597d1872fab69eaa895904357f5b410ab297d11b5d426e5b471355512862d22741944b89d28ebe8b4aa27ea8a6886089d14228c688a70a8af662c28c3351161dcf09a87e95126aa5b562a2242c38869212a24d54b5fc7d01c55161d6716926e1424c4a1b0e3f49094a2864e8856d46bd6712e1523f4a188f9435444d9a21692fa8691f2861062fc972ce26c610a18a89fab482864d47e94aa589ab0ed58fa4385d4c114a5449a9312843e8a56bc1fa518c12fc4544d94316522a484fd03a55144c8a8da8c21f5af1af62447c74b7a7ea6ac384d4908c23442925d47a8eb184294d125c4d4908faa588a8f514e2a2455351369b8a1915151594316a89493f5691d54f1690a30a33569a89b51451c21a2d258d13286528f51d6198b18b6a8e2361f565334fd069d8b5148f862d8718731659d6344d510b290a2ea50cb69513346c835e62d752caa78a88b1b161d2a7a2614b2ca5a4a5434fd1d45d4b4828d6d10aa2853cb598b2863d51f0b290a2a43a49b44d511690c1a9e2d2c38daac68986d4c898b53d1b3f48750403988728ca90d450c514c4aa20a321ca91c41512f63889b294d504c56b2a4c142426c22a5149b5ec42453c6896b515431091851af44c44c5299330aa08a49850a268d7d21ea285acbea8a0598da3896b15244c4da128aaa21511f4544a52b25145442754129e564a2a2626228a4c4510a5624839595ad351350c2aa2504ab8a8949282758625351652eaa0a9e5284384354129453c8f9d611b294369420a36bc04525dcd5f4c2aa243d453f499)
(br 126
(k 8 14 0x4554b087aee41d410b18b194f5dc544a5a0ea09aa1832a22a292a9e3163d58936a0ee928b297d0ee8398b61c16eda9ab059b6a92b5eb18514a89a2594c297d61ca28a2b5ea78d798b0a153d410a894558c2fac38294669422e5af53d255a4304a894518561c5a85a83eb4e2a2514a10a29324d4ba972a78a2951344a0a9675858d770d7ac675852a3614f24a528b90a7aa2494cd121282514544a7945494eb5a4ef0b196b514a48b5862daf1152fac38bf53c58c19a2e56354462cbea9e35638ea8a8a92ad230e19a4d47596a10d30ac58c2a921d64ca9ea585dca29662c6838b28c1991316a286bcc3ac6929d62ca1875947d1652fa66871c3e92562d455a5413a428aab83ad41086aeaa292124ab48c08528b59475a475a8a2ae89aa20c3b5a615510c3985544a59434d441c5298736a1d6495791871873ac61c5fa0ec5a823220bf3bc6c8b92943228f9253ad4558cf1)
(k 9 15 0x758528eb4946a8718d503dca54546a8a29153d54b0b50d92a2424f55046d0718d54d41b5544b694a099294eb1d2355151ab1723a4718759450eb1d25aa4a14526c294ef1d26a84c4b709a95138cc1135282545090a8982354f13d47d5f41363046a8e34d407d1fca51d214a778a2951135151675373ad2505291338c5444d9d22a24d428a68a9675a2a4e82ee3ad1350443d3114f2a229cb58a78e91d63d57b2da5454114e898a78bd9510a53bd412968d82c67496e2a43265a8a750d0f5142ca7485eca196d5dc890e91c6544b301d62cd376142945d96b5a5510b4aa2bd82ee58ce930e29569052ad278a86da85a5632b253cb6b3e0f20d52ca44ad214361c9b94a0b50fa3c89d1522ec508a53acef4945141aaa5ada1253ac6a8e95ec4940e2da8a796b46ce31aa3a551454cd05b8a126a6a84c851a863049a9e20d58c11891fca50928e266a862dc1fc45478945294505134d4e30b196a1695142254115729e92af622656428ebda8a5b82b2b486089d58d250495696d54550c16b5145796a305353a50d))))
(br 193
(br 165
(k 9 15 0x26253c7584ca2a2ee3ac3d48e8eb6bc604454ba9812956d4d42cc6e8a78f528a06b21d6d23a688624eb2ee584b48838a32d24456d604a914107a94923a6081f4a0b16a8aca23a3ac5456d51cfd1110d11328a8c38988dd1d2a78868eb23a3742e43bacaec8758758d9594b694a30e3d5810af14a3ac14a2bd0d14e595ab22238a6a1ba1ba528a114e21a4547a91d2d25143d4b491d544d105e94e34423a689d6151704ed604a916d0a8a6a2eaa09450a88cd23ac386eaea6045d4de9870e9544b90359d688aca0a89d6688ba945505696bcfd6cc294c08ba915302b68454a7911544710c08538dd5b468b821a2b48598a1444a911d1415dc30e8f9513ac3b429c4454f37447ceb5b416d504bc8eb5d4a8ad27eaf611d5444753528a2224745043ad794d4474c2aa2d7861d1d21a514475351dc2ea758bea8a43428a7eaf20eb3f4c285e50d2f6a2a82b48604a29151b29a8c08e95443027e91d3ac7a8d94d4514a4911362da9811b261d353123a8a49411b261ccd11d0faa8b5e36e69c61d77185474c0af6b285d54f0755148e8d53120b48fa2cd1d5456114f0b52827a83e88a9751825a4c08fd2d43f54111523a444d13ac304668ba8cd2423046118520e4c5510ee2423f4baafe2e4ed5b49b)
(br 160
(k 9 17 0x5dd650ed5d51b03a5131d65b43ac2ea6d5af09b14229d792da89a8e7e8c296d1132125dc5b48484d8b744d9b26ea3965435690b2a2618b42430e5b4dd20e89ad621216d5a51351c42419a214dd44c1a22f42f4b73d476adab383f4a50e91112f44d4993ac2641751d2b2b56898b296d2ce889baa7aa219a294868fd074a265ac528a37b421aa784bac205791225cb72a2295676ac10aba96105b99a3b4869d25c83e83dcb72a22a4cd21a1d67ead20ee38c135354778eb1462dc5459333e3bbda1de11225c7496e5c844c86a9e0eb21a9aac219316e3ad5159dab03f47797e2a23bdaf5ac4dc7e8ef0dd21a3f5af51c544434b759d6921c2a23f4a31772623acb09516ac1fa5f86e8fd6ac851724ca8a1fa2eabb8429ba2ca3d5070fd2127587e87e8b73d43f4668b72121511fad79d6b2844c84a6e43cb0a6a16e26a898fd13114a87aead583ad092a25c81d62e4974d486a221fab4846d4506e9aa3a43c4425ab22238a6a0dd214a91692227e80fc6a8ba90ad78bf0850fd3b4434f14dc9b0fd0fd444849de19a21e2745ea6a1d23bcfd0b321e7696e4386e9072ee5d58b2c2674bc90717e1bdaf1792c22f22856d61c1ea2e50714a8782127696e3bc21a295451e242535059a1e09b514758f56bc2ea308e90bcaee2fa838eb6ac6b42dd8b1b75b56944cfd6d42cac597917220e5843f58b5a43781073f579594b096d26ac382cc83a265ac20ebc9fa2950f0748b76b42dc7495126a8985a89d3442eabc8bcb565a4fd4dc7d04294a1ea3ac6e8a56b43d46ea262226892e05b5131a25b9ea16e3554521ab38ea00c2da8b2284a5075aca3e9fa1fa6250d07597a4347e8434a52124c58907e8a50fad49312142125e90d2e5350fd1723754526563)
(k 9 18 0x21247486ad205e5693bc4da3ab09351751351fab18584b2ac65d490b0e05e5932945e46c8e31d26083e9bab1858cc3aca90a6ea78b096b0759fa2f21fab5a3ab482da7e91d2cac399b14f4dd215243f4cd96703f57d21a1fa8eaf21de84877ad6b483bd6907ead2b583a57d58cb39e20ed1b25b817276aee294b49de14f1bab28ed3f43a4b08b196153c769094d5370bca6a2c67ea1e0774d45b8d11fa16e16e0eb2dd610b71363bcd51d23bbda26e43c1de2dc7eafa26a3f53721eb187689bac61c63f477a9eb29676ac4d4b68a79fa5c8334ef21a5b41fa2d477b5e2fd6b10d16532651c5b97d3f4779a20eb2dc77a12b490e0e91fab196733616d1f46690d0d114e7ead20ed5e45956b2ce8785287494f1a329e5a4848d135459ced5ec3025dd652d27e8b0a6a9b8ea0689e20ed4dc9b0e92dd7b03b46ea6eb2875ac67e81dab09e21ba3b4b19614dc5ad0f4d499514226b594f0a3b82236378fa0e22fc64d4f28e4b99b08e8a526453c9b1614d41af1d2b2a9e2c2b3b560ee23a3046a8fd5f56d3226656b0428fd1aab693558c5948eacee085d5c71670be9a75953153ca30b3a9e88b0e1a223a848c38be9a21d63bc6aa12a388eace0dd19ab286ea8a23a1ba4747e8de2ca5d5871f56b5a40a53f54517d28a4d509053ad20c126234ab4b5e61d6b01791f4848d11bc4b94a1a25fb5e33a3d49a9a561d6309559d1d3c40dd595871ea514768b294504d4bd1ba3d58729c41ced58c38c6a8f11d23b422a375136246c80fad79c622a7483e967375315ad0f0375133029a945145316b486898708a9d21ba454c2b56a7aca0d145410e769795156703bc3b46a8f514a4bafa18b33a6eacaa287683a46ea9e88812ea79ba899094d5634dd51)))
(br 94
(br 168
(br 211
(k 7 12 0x12e2fd4f14a1468487589b2122ec7a8989752da5087d53c84a26222214a561c17553d153ac4b8c11b2928305252627684c8b697553c6bc5eceb1b29294a1af1eac5875ada58cfd075a22c0a9626a78858cf504cac65e53116344d0f061cb39c617e25d9329458cb39090529323f43342f6625632da7ea4a308899720fd5b4b3a227585d49b084aea2a44294a10610a4d9761522151337541)
(br 220
(k 8 12 0x495693bc8a84745ad255a433a62cc3a6a989b224a4544744d4b2a62131264a7a2ac0858d0f2d2b589a91d2624551338c18753d4b2ce1763f5691353024c92518253c9b132284fd52c674d68d60fab2959494254aca6a9b85d8c11fab4b5215915953d351da5b43347ea4a38853cb3892afe0730c44b8552e53709b3020d6284fd52c0fa59cbb1823f5695d4eb08a88526c1367683da125d828d0915e18230e519eab588e9310f55ac2ea454a12cea790944cdd)
(k 9 16 0x15949466d1d5a45f5313bc64c9894f09945423ab491526211d3048a887a62d7ad614f2b28a8a79875a460aea45492a3ad68b38c4b0e494312c3a9e26e61c8e94f51c23a4c88ea4a1472fac3a9ed794a135614282c296b262f382d68a91d26461d4f282d7a267188e826a9b94ac9833484a4a0ca3c43f4b5b168ead22964d5313642b218289a6a0b915eb48b58c112eaca4a7482eac497d53c8484d97629e2d2988ba89942458462c7182ab6ac3a3a18235e519eab584748a8c24442bc528e226dad05487d5ac59c74a9e10aa090944cdd11d1352422ca8a8b09672ca8eb0e3b462cc499b2b20352d9af6b287ab12c59594dc6bcd68b29692fe7ea969285d53705dad25b81ccb92ca4ca120baa6eac83d98b1d226e52c9959430a7e8f513730e59d256243a48887a9913467eafaa789288886687d2ce9297619a2c67a9fa1634d4b38f51652ea7ea26a09d61311ba519150e3135364c11fa0da3f41892ca8998138c594eb45444c1d2b2a629a81d678b12584b28da9613751d26421e988474d95a48a828cba9ea294dd098a3a1c63a50f11d2b26e93203faca6e887a6a1ba5a46ca3a3ead62ca1676d4b0b120996bc5f9872fe4457d0595213f431675a2a1b23751d5a45f4d78c39d612e6e8e90bdab211d302d7aca4c8ac9352ca3ea961752ca614fd1ea17b30ed4874b2262d35075b168aa6ea7814ab49b23d4788298730b0a3ab489b93275822a5d461264b48549466ea1230e59c6bc594b09d636474a9603ad7b58cb097562405c9d63d5af62cb1aca167615594dc29436a62d5933453c2bd593a41f44b8bab6a14a14a474fd6244dd593ad69494304c981fac489718b52d25175484eb1ba1e252d313b5ef)))
(k 9 16 0x1871e24445c80b90a55ed6558c84a4a0b959535084ac62c65d4ef03ac9b494ba9654842125e4c98ba909734424899816e5632ae9a969565371152122c25b49086ca6ac38c497d2b21d21776ad252b2bd8c497d2d6b08495890eb3f5af5a40759d638d75624bead25645a565494625210142ba979624b2ac6175595154d53753c454909870ac9352eab19e20e924ab288496b336ac9870668579d292af622a172425256bc53d615a41ea5a438d315942ea5a5252d65e429d7b5650f50c0ed484b48d90359253ac4e8ac9652d24c4c15ec26247d592da5a58926c584b297950c1894d498b0e5a4564b69352caa78594b496d38c594eb4943d435e718d9495792942b2a18aca6a075b5e9a8e9242b283acbba6abcb02060aca9281d260aca0e9595634d4fd52c2d6ac87e87eaea8d85ecb38bb0cd5ac84a1a1d69283354f3f5690fd2ea2ea3f5111720cd1729296d21ab486257510d0eb4944dd352ec16e7a8bb97d4d5130b499a2ee7a9fad586c8ba8dd175424611752e44946e8fd5a56558c5d4788d907599a3d4fd52c0eb75c3f49a9a56bcce85297504ca1214a3d4fd75c5caca1fa20c4e81e2c490650c44c5295214a7ebae2ea3f43f49d43dab58c0a92caba8f12941d2b29faa5b4ea08b494b1692960ef0ef53cbaad252d614745f48e83a475b121d27eaca21253d594844845b5870c8aea5f4f111523a0c138d0d5a4294c08b49815ecb6a96988425571652da5e54b4d43f42947e97752c2d64250d0cd3f56950547))
(br 211
(br 58
(k 9 17 0x544a194909aaae544262ba8a56bc1fa4b9672fd4f1753b414e2955142429e50d310ab9653f44da921d6334529891631ea5b45b5315f42944544293614a7eacaa883f5572c258c1890faa7aca584b1aa29ab0e2ee2a250d670a518224a7597755c24aa896112526aabb0e15156421aaca8e28ab389a9510d78fa59d4558c21a3f4929352946082e54524a75aaebe9e214e3ac1d6a88b52364d85185a8b91fc2149b134434768be90d50c14c7b2e45f8b31323f8788758b3514a893617750c2d47f0ed24a4db3615229c971e422a4d5870e30970fa75a9e09aab2624e31d69294a2a20b55dc6e89d2a245428a1f9113ac9b0759662d4494435ab18912521aacafe444a510d1da5c8fe1453ac528f52a4d102c6304eb1eab2b12514342b69750f52f6b2a923121af62c6bd4f59429e6e8d90d13ac76adaa89fa21a1fa3d5870544eb3f47a9a2098a1a3d4e30fd3a44848f9d6a7846d452422da58d3126a544ed6054b1510fd1af12541c98aa2b1826aac97b2c2172b69513b42e45b4bd9ea92a960f25445ecc39362ce4387a90d24a24aac8514ed24a5e57d1255956350d0f0cd24a1d2868ed0cd0425654356350c334769de13a1453a50d1da9a85a87105a90a19a2d46e8c24d88393107489b1127596a29c434b307b0a29612a2749363bcb91463cb5a28a13a9290d1090ef5147a92521ad683649d21a375352943742da3d486ac64d8a914f09910a3a5634d5130768a913a2e55116a21a21a5c9e22ee3ac264428ef2e5453442ea61d4b19320ea88a883a54f61c52d8b14b5dc3a46e86e8bf364778eb28e46d7b5943d4c49750eb5441773bc6caca5d462cb6b121eabcb9e0a514e0c24da262fa35abc9756bc4d461d1321a3bb6a2f661cc596d2ea16a295791f5633f541)
(br 67
(k 9 15 0x13128ab18424a2aae58c830ed21253c976bc54455cb39a22a284b362a2212ab888a9e59cbf0b296d286988ab92152429e4c5572c69a82fd7513119a425652da2ca445630b28a3425472861ea23e4c4549060b24c4bf0b29116cca192ea7aa2c3819a929ea07a88694a2ee8aa9e0a54343e8b34947f0595af2eea78b296d2a29298750ce313528a484a512e1fa25c990a51f54f08a9ea689ba11561c9284947723ee089a9512c2494b6a227585984289d1824d85c8b51fc182b69751754d428c5caa23c8909513441463054326a545811450b32a2668d78b69752ee3b9d67e9daa58bb8515430ed5456714526a05c8975157d26ad7ac61353b4544fd1752ce5dd9b064cc2aa2a290d24a4d57d55c2a2b19471251094d55761c4349a9511614954b3c416551c18559587035a848a9594b69bac9a9e1853741dac2b5624a2ec49476b5ac9acea881d23f4b6b2662d4f0548d58fea8acea28312b09792ca2f29aaee2ee5d4b39ba1de4d5310899fa4d49285443bcfd1dd6561c1debe83b4848cd3bc1dc889fa212a1aca0e0b6a3bcfd1c122224a77bc628aceaf20d6a4a4d57907eb6a4457d545af58c59447c98ada0434a54d5ab2863a63dd6d0e30ed1c63ac74daf1e47b91b595770e4aee544758a891f5b4b28a8b5e28a3ad6162c4d44946e84e96d1ba9a90d2943acd7b5a1e2544d11872ea1d65dc77356624fd58d4b50426c2fd6d2ca6bc1c47e8514e91ba4dac650c5b4768a89452a4514a88a292558d4359d0f)
(k 9 13 0x970fa59d451513b42944c44d87d14ad785297ea784c4a911317e28a52aa28482caa88ab8b296354535294848b1829421452936a8845452aa29a8a95953161c0a5514d524a2a22ae58d3504d9d64c5453b4544a28172bea8a4d5573f44d44d452a8a869e22ca0a78eb59cbd8a944cdd594928a79faa88b29850544428b964c5f5775954f06e9d629461444c529ba6b551172b3a8a1362745c81f52517528a6e8788a94345143e8a297e7ebae0fd5f426a3f57d544444a284d49d1b50fa7e90d78d7907d111374294da87d3f45c87e90917286acad781fa52931172425650a5262424888b94d42747ea4ac3ac6a08c38bd98726c15289ace17224a354868749faa085c931544262748ed14a3754558d0f1351da604a89152ea10f24a3c91b5140c0aca514fd3a4718604b513a1514949a9fa769720fd21a7884549294f274869c60a09513f54f14f514dd294454b28ac9611255957b052a4a454b2aa209d4546044ea229a8b183c9631821f4909810529661f551594fd3ad4b)))
(br 67
(br 154
(k 7 10 0x172ba96d66d5706a8fd1babe9590dd2b226e3757d21ec9ac61e224a5e458cac85cb5ea7a6e1d60e31d6b29636bd4b62c2c67e9150b6aae5845b484aca182454deafa6a8b18ba9653f5c1222ab8d78598ee4454b3ac4c455cb19da2c62ca28d5153cdd61c424988da87d226a89572ea4548894361cdd098a8a35ea898743d6b)
(k 9 16 0x1670992ce5f8515431fa2222c6262b5b8228d516bc146988a782151523a28d512925485b4be965544a49fa1652c6a883b96d51c2622a9ab53c9b0b0a4222a1c41ead5909146baaa2a1b0e2625141dea2951182524545315f42a2524c10baaae2a2b39d6cd8a295110d4c4bf0a3a8a286b19570a3172a892e08ea86b094911d17d3ac98aa2c39e22d62d659d510e91932d677a9e14f64c5f46e88eb26b38c48ef1faa78d10d16dcb3b265fbd62c2524ab84356b10d42433486a4aac89288a9255458903bd4742492a3acd8928494b5a8a7784754906ea9e2c692a8a7e8594b914f24a4254514f2122d53150c1ba3354f28a071a9e34492acac597911d62429ec98a28fd22ab5afaa8b5e06ea9e2d453c75a427e82dd310d51faa8a2a0524b096d3ad472d43bc6e8e353d1d16d23a1fa2a44d84b9dea7943495875a45b4bb82f27eaeeb19671870c3b5eb58768a959d5106e8ee1325fa9235e1513d58732658c3d4374868b54c56750d0f10d24a1ea24a6685d4909455dced3bc53cc585a43ad6359435eb2a9e9281d23756953c7685dd632ae595795141d2a78bb8a7b0eb2957524fd1151ea1656dc5946b4bead2c385643057d35ab4b26a782126e8ed5d45d492ab23261ee3b58b5f41ba3ac76b16b2aae0bcab2a29250c3a4ab2ac624a2ca6e8c49653b567545371511151d64d87a89904a9327584c49914676b021253ac6a86bced1661366aa861aa35ec58d7b0ea88f21155b45a48aa8623a3b5513441827885f51d066aee24ad7aca2c6a29513b4544a39750495872ee598a11dc525111255a4eb3f54b))
(k 8 12 0x16a9a8748eb2128a8788ef1f42627882a8793a4564a29c61590f126aa29d25a85789b2126aa1a07d3022623f9c63542f6594a909b2d4eb0604899c626cb503b854afe7592a0449363bd77354f1474514508b90fa30ea39d6ba85e5455dc2fa5155102cceb1d2c4a6ab185c94f226b582965c913085514e91453021f41f477172065514c08b9145151494908fa9b9d6b29fa0b351446cba8f11513f4b90c12ee4c40a1b022a9c6262a8a968e859a1207d262a885ca8a0ba9632a27e96623a514a9172a582e4f11822a42a23e8b93f454454a8a0bbaea3e9454845449a959425373aced061ca91e4898548a74241fc305351fa3e85985f51d06f514a93ac03ea6a3f55161ca288495915921259d514dc4c4aca1e578be97503557d28aa8ac623a5156108e9316d40851fac3937544878fab285f89aa6e43d5926cdd)))))))))
(br 113
(br 91
(k 9 15 0x2741fcb38b1b0e7a8b188ab0e28a1875451555d130b19da28aab98705657528a76a4217930e4ca2a30e0992e23c92958c09d3bd711da65c94aae929d623624a2b28a9492d4534535252924d424a454a6b16279b206bc3ba7eba8aca2a5a96b58cc385eaa25246054d0b50c389e2a2594791f53f3651d0aba2a5c88a84549910d2ea769822745649f9352925a817c3993213f4749a9152d4d944c23a4d5910d922a305650a8a3a4558711d22a5a84fc30551474ed3ad5f165089a6a2f43ad252dab194d075ada4c43ac8d9310afab227e7a8af87d2629aa265a858d251ea534d95d4172928f50eb4d55107593a3365485c90d2644dcb389baca584750a911b2ca3dc868b51d4434995c444c2ce4fd132746ca9a0b196515a5ab5e2fd2951541076a4221421aa285e90d4849d10d2a40535a55dcc1484a2830498a5257cb512110a0fe484a293a43a3a17a129475450bd48447417aaba624e97224a2ae1291e44ea3aa282be4e8c14743725c5974955105d55128a53567484eb3ec0a2952bba1a4542b28a97216314d55c0bb97162c7d61d3f49428a5aa2a75807d2d49fa8e2b46ca8a05ac7d1a2a39412bedb82a54d55c57ca6a7e8686897926229abba2a898b08bb85aac2a385658b2ee9f8609251670b09513ec7b8b0b0ea38c39254fcbd6e40b162d250c11b2a883ecb55255f02c65acc5b5e5aabe0fb3045d45dc1f4fb694b551c12a5a8a3515290d904a9823648ab0e02546a88546c7d304fb13f4954d47569)
(br 95
(k 9 17 0x2747744c1dcb088533407698744c4755c1f6bb860a9a4a4771cc514a786691316122623aae06d1166694e5182f4cd027e239666687d93a428458fb08b06d274872b4284988a788117a2ee3bace16b27e4a4cd0fb24a52aae518fe23a14a0d5a9e49487474c111512514d29242b0e4fccd08a8bb9631662da56a4a66aae0a494d11c598a1334899b224a0eec386689d0c119a45aae29a4748a9b2468474f11b20b296627e4e90a1772c6ab841ad27480b3615251f6ab95a668feaf8518cd0ee0851f25846e8a52746690e0b694610e4e97205290a2b4733355705699a19ac08a092529e52a6e1ba5148a8514a79465281cc5185e94d27e294a705298243b0e18214f1cca31b2b3a3a26229e5acc388a8a52f44c94614a1ba8a98223a374d944c1633647702cc5290e3b56729a614b694f49488aae4dc8990a37429ac388891d59c60ca68ad0bd29cfb166b099a3886688e8e6089a6e8788995f29aab87e23a13f5848999a2e4bd2355103c460a9658c44cd905cac652d0f0b89311e409929a518d51dc9d1e2365455dc4545145150f2942c6878d90d913a50a269b85ac769823c44544549d1e25c81854f1f626453c928fb27453cc1295574d42b42949893a14e6c8ab8568a74fc4843557728421531334ef)
(br 83
(br 84
(k 8 15 0x1f6bb94b4348a83a86455729643ca8a6a454bd02a8f24541e4514550a30aa8aad66e89891513122a5e84c4b294b1d4a891521ca68ba94d28a45414d5d46528a29a9296228a30e53541043971514fb26ebb81b42a90e534dd7245dc4943d9514445349f9295b59f12512929a2aaee544252534552a24fd3128c4a45b54d2924c4c11dc5146048d93f5345144c44a56d55c504b2a7e86a8e0f63042d2cd8b49f624a5458721eb594d0b314553460b021752caa1859ada9480712f52528a7d8b6a961292e25956d43d3f584cd028eb486ecd828d4122ac38769152ce284142cfa6a9b83684549a8b66085ac309691cc26a609511a47b0c122a53431eaba1a4c45f0592ca5845e88a8d19462b54d16522a4ca7e87a26051aeac394514545478898a961429b8a88a6ac629a29a6e8b14fc262c093f32e5954b43cf5)
(k 9 18 0x58c9f83ed6133422a494cd44416944c3a96a5684fd6128e53c7a85a58744ca30a68fa0f719a458791ec53c66c879870cd2f51328c24a8e8584ad5145350f08714d14d4747a8c3a627887a85e50f34662d1310e8a9460a597a2b5150f514b455310bd10e197594b092514a52d69474c102963997a8e8a69713d4d909893f44c8e91505d51d24ab493f09fa8a4954d5845a45a49f9b2a599a38aa206ea2a2f4a305ea2a5947698208794b3045a91543422a4958753c535452942b4242568ed28c494b52e41751822f4b5146bb9f60b6982bba9658d9f27e14d3645a8990b5094aea2d52127e5185b4b196167c5345e9b22c65d49f96a17a2ea9494d484c161d1d13f30e27eb094b0b193f4348a92516143da716522a43c29243cad169304a510f2c29fa9a1c167c4945896161c18261cb18ee302484b4ac2a5a52668a58454a31822953111524a2c23b49297a0f72ea43d0d24ab883165dd7952c2c4b093f43c5dd25534cd0b0b0e0bbb3ea28c13ec9f86080fb1e4b1b3e4fd770d961c772c2a5a3a38866817ca79163d82e48a8a522cad02d5872a2b093f28c8d50c08737444d312ee2ee2d65d5313c41e4b591d13744c2f4b9454a308987c844d452965d53160cb895a2f41545c9465a81bac18bd52c11d1cc9910f26e3ec3995a234a5058d3143d13028d7729aa5937163296879ea6c855d751e244c1425281dab1af289a6e2ae3d432e5e98347436460d9f29a55ca5052b3e55c7152c2ae1dc8705f2c65acf516b44d0f305350cd0a895711d5a47366c3c46684747a96a13f4747a9b22d24fc1cd7713f51c50d61334ad07a8a51cc9961cef))
(k 9 20 0x4d48683b8ad2a5570c095a2141545088514128a524a895a5481933ec769d6ab8a2aee9a88e22a334a28f51672d69888a9312e41455d5350ba88b59d6d18114a5ad512b47f0be9816aced8769412ca5d5931455ac1515353161d43059d752be3f8790b38fe2144553522c1752c6af8fe50ccd01f486a4a22c792526082b5910795943ec3c8fe15a3b486916549661f60fb17d9f0b50b53041f45c932b184dcb5282344504bb8853362823445e48b52c335370cd23a4a4fb17c7f02963ec7f544a199a2624841313ecad10a3f952438528f50289324fc11d294fb30e2fb3e07a9422953709a91d2945c9f63f853cad12a61c08d286b88a1a9aa784a4c3a862a214f254c3a86388a794f5149f9692a262ca19875349491a2f87729429ea89433d46f0fb0529154c4534a49ea548a292113745417ab58b4a9e1fd1d5442945151d1374553506896b282cd8869f661d4321ca33dc778355610a33d4535311d60fe2525482e23c89d29aa5a6a17233419a364d51cc19a748feafaee1160e244c548be58427e5242ea94ada6bd771151352d47682f5511524d5253ac23454a262383ad2530e5ac24a524cd226af8548334548d913a52a4aa68af8a94a47755c3d4a2816560ca6a8a17a535755dc2e5574d417244d57545370889d60cd1d6af84582a45e8ad494eb11d571111aa57c7702ee53cc3a4ab494d3347a839853c7d1fca54dcef03f9f652c11d52d3f65cd783ed7f14b0a93ed975dc2d69a8ef0b50fb1162d4b5a8a282668b91eab887d9415340eeb68c3a8611677a5225816a94a861c43d4a90ad1874dc1f45c94327e7d82950d1874754b22c50c3ec5a9412945c94611a278be2d24dc4d54b01f45f1bd6b145066a965150d50421a5285a4bd1775351d3ec733dc9f))))
(br 117
(br 91
(br 155
(br 148
(k 7 10 0x1571615ec18ad58b925c55c0baaee62d41335695340815dd4107daca604a3a4203eaca5d48158cab9fa175564f517b0c590212e62d7b58c2d225dab2c6ac8bda9a30e322b29711fa5a49b26cef3345caca5358b16956432e5ed7d0c5ab25f4b897b6750955d25)
(k 9 15 0x908425692c20b931e7db46c085cb12302b29614d5570425632ae9a8ab9691ab2ec0e914259cc58a65dac692ab21593b456418b5eced17b5e5131572c684a6a0e60a39422cd7d0c5625092f28a85ed891ad03e8cd136f7acac583e8b9312b1862ab292aa20b305f5d45c8baa12b1969084af609d212438cd58c212ba92559d515042a25a5652ea2b20b95042c65ec973b5514d4ab86aced159068d915d4be98b55c15ac897b545354245ec594ed48417a17a84aa28aabe1ea5142a28a8898aa494ad085079176ba84d8b312e2b5453b435a4d4beaa228a4d4544bea4aab8155490c59632e41943eb52605511792eea2aca7e82b255d253341f47d8a8957494fd1570ab9872b4771cc3ec151494ad2bc2424555107ea42a4b0e05d88515a7ea4a3342651555c6521c0ed4d48a889544485492b2af8908182c5ad2424b088a9094d557084a6a05358d255643b417b2ecc0a123f45ec6bd632be89a6a19a2b2624bb1572c67ea4a0995e426d251910a9146bd84d8e684a2aa897adc82c61b23355144d41084a2613a2345698a2823ec5a99aa282d427456a12ce8ab8628b570451afa17518a30284aae17628c5ec5edbd44c74aa25ea6a2ca28a22d7916a2ae0bd2cc2f4c515aa89454251515115919a2b5571516b43342746690225c27426ccd3bc790a89752f40b19510fa309365e8ae2ae3165dca09455ec9d2ed255c42eabb8bab021bd66cc98bb2ee5fd450af97b5440aa7e8d99a3316458bd9593b5451750625755ddab07e8ad5a4a8851a8abda8289826c59895302146a281dcc515a2cc8b5e515013666af655c356b4aee5642ee55c77b6654468c7d8ec98b6ad7b514791a10bda8a565ab17b62cbb4954d))
(br 148
(k 8 14 0x3160f5424928c59fac382da7aa122d417c599255149758c5940775b54d28e585874fc3f431684a3a27e928a29570599164243f54151c971250495912da65db32c29f80b526c50aea6151d51c2f631525535875a40b35d4cd2d240897494694b68daa4a5dd452b20b699aa08599da28a30466a4aa68b08335695342f266a8a4c53f025d493b449462a9a38e6bc3b819a3b57968d975155743c1795ecbfa3a17225462807f6dcc3af68e8aeb49f61752da3f5632d22123f45b42d5692ea8e87e82d2d79a35e462a3a77a7e0c52f268d1d1da0c53f4c0a7e0c09f6bd85ecc39ab3ed1d1da90a921753347e8314ba88eaf67da4218a30e5d4b325c1eaa083144757b484fb20436ec18ba9210cead25eb0e4fcef5355f)
(br 162
(k 8 11 0x4242ce9fa4a0a3a3a5f4b50c523a848364534ad4fd2566c2b459cb19163065c509058d833562ed674949718318349434a5b5676dc579da5a53f212a39671d44cb060b3a7e5ed255359b1672ee58c44a263f459d256bc16744cf505dace928fd5c424a2cd67534975045d42b94d1751772fa4c8cb8575c45ec5d98b5352502b5975c5091831415ecb29762ca60dad5345f48b07160cb8b2e089485812b4314769325351d1e4534bb1542e421238976504816d567013d83314132628ae18508566cbf9915351d51cfb0c1afe5dc3b85707317d16565c991b50ba99a98ae20fb11c1816459b3263b8bb5355705e4473345941dc59b060eea695a13250426c58c772d5314fd0f)
(k 9 15 0x21e59c3223bd632f622a1f6bbacea694910f068ddb2c6c897b57d5111d0c89773ed3529224aa6aae15118aab94706d56326d411632cec187d95709b22687a9a1f61f65e54d23ad19352125ec424bd544a48a6ab2afbbe06054d55c6048eabe7d844455caf9f64945109524a1dd4d0494e92622ae51cfb1ecbd26c1574d4a494d3ec544a4a1e628ae065cbd26c3baae59c0a1136d7aa25346286297a2f622a424c55655f1cc314bd9911752a22f6a6aae15722aa69490aba6a1168a89aa9a26a614a6884a2a5e86290956551008ed2b568e9114fd5f04245f4fc30eb1861d2529a9f9362ea1635b4aca4a50a82c587e95904d4b28cd2eab1a8218758cb28fb2cea8b060fd2da9a858cfd2da92ae20ac99a5947687ea6aa893f0f51daa0abe0fb4243227d92151c22a4c8fb1363b45e42ae57c9d3ed351793225b4ab9632be84aa210958cb497519a15a274669255c4544849692f5415f4212cb93f05e89b49484841cc39574d42642b5094555f0fd157424212b3a4a7daa2163424b481dab395f13a898cd27ea8a82c59720629f69085a8d92a29a94d3145a8cd2b20c5316a6ad216960ca6a8212105db7ab4a9a564a0ace55c19ab88a6ad21632b4b694d2e287a7e928b489082f65da4ab4a9a242424b48334d1aca315512ea1495a4ba8335651792ce61d7518aa8b56afa3a15127e929352e44d49293f29a0474c524ab3aa20205512ec9b17224ab8aae7d89289a93f5c418a3a5635350f09529a2d4314ab862aa28e862c7d89f17a5ed512b230262d574d55f27415a0b551cbd29a8e85340ad5358718a2f5ab4fd250c51092b421227e335872b45c8be1da14d26a23af22d223a3b55117a534ab93f1f462936af82ee9294d4fd410c515a2fe57c1daaf8a69255fd9b2f64d8ab8ee60d0f1cd61))))
(br 87
(br 155
(k 9 16 0x2a22a292884a6a5688a84554f4d4dd0b9125544a28a29511873023162cd5128a8a8a894729e6052124ab29fa09291554428c7da6a56861d353742f2a39633f487065d514d4b49090c28a894f594be9fa90866c70444b56a8a2aaf829eba8a88cea8eb29fa1652be7a8594baac67ea8209915a2ca5e45954f2123582396528d514545940a621c84ad2cb97d3123a4b2989372ba8cbafa62ad25854f06b01ad4f424c55643f54101ac74af6c58871633162ec438cb9612ce848f5624a095954525062aea32ea58ba8a794b45422ac38749855ed5159430e89ac20c0b4667d130acaca5448d1512e45e4a7951282d5ac62a22a28aabe9a97a0a89753d54124219331417f68ca797944c53cb0a12bd81093c4ad314264c984c93a2b4dd545451590c58833154f030474afab4941062b2e32ebea8abd98919317b32658c4eb3a2ce53cbdb5aa8a4a051a9e1a330e64de728e2b849461d096b42b5bd33a40aa28a8a399714f29637a53cc9aa251dc70a88e099b1f662c74b7a5e84248d0b298a65ca3b823ed9d11528253cdd73c29ea28bd8749c153c26c5e4cea26b1bced185454f0314a552c568c99bd545090ceaa29284ea2ae9a6ab88b185f4d6ac62ca2d25857b05ead2cba962eaaca4a165524302a3ad216962cc897b58cfd4a418a53c7e87e9350bc9673445a4c78ad2cea094f5ed450bd18a2ce5ecd11ab2f666cafa82a8a2617b30e594a29320a898aa28a29514d4fb282878594344428b30f1152deaf614a565895a41676f42ec551672b24eb16a8863c344b49716841a25a4470bb14ab3b56bd8c59911672e263d7b545454942ea544c3ace15f15f5e4b38b3344545256443162a27a94520413622d7924a34465594136b493518b57d4f4554d)
(br 197
(k 8 12 0x514a093f1250a32758714d1ea2a229ac3a2aaf83154d14d09d545250494bda9a265b5514fb0a58b4871c533ed5f61c1db0f571d1f57c61c4953f5dc4705a96557c5145a96552d970472821e208e594a961c4555f090a8a1452a42b44eaa2929f6b390e17b296af8bd84857b57ca5a9e1ab5fc2ca5355114129aeb85cb9ea8abe1ea4554b47c1516ac4693a1255ec3f55f2e54f61c2a2be8929455a4524a893557c1ba2f89a92514c4a44e8b920d4b65c454928af9251ea375510a89ea30692a821151515049293a187494f15345045eccba9e30665d9b5156725c5045045355158c29a3f53f66c5345840c5345b35344716529a5056304954d11d3f61c1832f462a4a18a2621a226c62a4a4d5831912c23154d2741312a2be94d3d429aa898918a929353c4544b693509e24a4d45f09a9972f44d57114cb952d07)
(br 43
(k 9 12 0x5042a2d99630a6b22c1abe10a9f836629ae3a525855f2968f838ec3abe21e3ec594878d1afaaf88ebb83ec2255f11c4747e9452cd9703a462ac21ac17c3f42f4c51acb953c4549a9291610c54a48517b29e7e85445caf65849947c57ca284d462972a7858cb488e29ebd8b4963090b4658d7d57d1f5dc30ea885c94553c5142644d4a29d22f84c9092cd4b65c970b8ada22a242a69410bda8257cb95f453c7d81725eaa214d2a27d98a928dd0b2a420fb2755147561131035a627a8a8868977535250891468e9e20a322c39eb88871320c5535d70b31522f8b36dcbd8a08a6cd92e05a98abc83146b4950f05ecc1a9a6282e26eaa25b41716945ed6904766d4d315b5011c2146b534b898a409f6a2ace29e2a27887e87e91d5e48494f5a416965c5156764c11d5e4a79455a4a0af6eb86cd510fd5a423a5945365c5854f05a4f11694a51f29e37846961064cfd18ab4a522c218523a7ead2534f111d8705048d14529a4a56947c0891c44696947c2a2748be1d25992e21208eb065354511d1fa94ad228a4a54111d9b04a58350461c28d0965c1455b42d5614245b54105b51d2ca515090b29324a5415ec5943156161d1f52d47)
(k 9 11 0x645510b4985544a6abe163534a2aee0f12525858747c1e2a88b32261663e54b65c2a42ca90ac21527882b44ea4a3743d415a8ea4a78aa215a02b51d1ba7daa2d5a8ab38238a7a3e52c222234568e92756108d18a5ca9e0fd2343c494ad215a264358a79fa5ca3ec380be20cb91695154f0b925212920c2f8c52754b65c494a28504ad24a3144693a2e41614955114124aa682b55103595a5481acad315453c56725c26ad48f11b7346beabe2394b023b3628a125224830a6a585449d14b27e94abecb81933c4ad3ec5147895f22415a878929f620c2b4a09251453ecad27428a3d49295a7888e54ace08309e24a4245f1a321229a96152c8979282b18bd963163504a7abe424a297924acb94f52d7712528aa69252a2514a093a2e424aa88a09255342fa5691d11a535453c56725c59c22a60c9a8c51255b58329a3149d5f41255b4a88c560d6152c296b696128259c29659d7d14d584535294950f41ddf))))
(br 89
(k 9 15 0x1823b83f4990e22a21fa454a29324087e8c52e44a40b54a4a28c21fa314b92645725c2d43b82d4ed0768b530455cc390ab690e0853b492858d7f5149717524229aa28514a698a5445451514b2c65ed355e44d54105518a17abaa4a058ca5aca4c9755445142d46cd65264baa6a43a6e24a3b43b8c38a89f624ab482a23c8a8a7e7d8b3ad2a28534cd2da9490e28a2fe4a40963b4c511aa290a2fe1523144b264971251632ea428298b18c522c990a922a544514baa6a43a6e4082522825e90a08a9514d455264972e50f0848b52a2468544c1a4a4757f092a3a2d56903a84d565424baa965049f97a3f48513e01fc7e8c25e90a07d1549925cb90fd22a4949a85a57718958d0f05688d1fa3b55117550433662d75302a68689411690d10f23f56349422ab1a122387e8a890945458ca595929a92b220dfb16a89692ea52c22a544d128210a2b52558d651fc2a2af8c5a9658c2f45aad22341a4ac834aa21253147e8f20fd1dad49591540b1b4e8a8ed5449aa122482f4768b51fa299872042a25055f1321fa5e9724ba6e2be21290861d5f28eb4816a4256d0c89933163f9faa0857ca092525c879872423f54d58c61caf8214813f43f4cb95f21c2d2548fd2be2fe62c851fd3f4a507)
(k 9 14 0x298775dc274789412beb3826a8aa9e15f5ed5129a132b1b0e2be61c2ae65d5f0748a34d457cfd61c5f05e4b3b9eaf84e9291353c58714d8b25c2525357703b4a292565c4a47715d570449ba1ba3a4388ee15f26a4a84e8ed3745f0abb0e69c1dcd7aee0c4a6e57d776ac1376255764c9b21c59c2e4769415ec13a5c8bd84eaa29b8be125534315291dc9743c54450441abe2be14d0f0d5abe175624a88baa82b1a6e2a234e0bed989ab5622a4d58b57c50450492ace4fd0f2ea768bd29a2a2564a6b163a457c3125452522ab19429bb2227e076aa24fd5f2e414158cfd2124fd2915115f62c04d8aa7e8d9505634dd6516310616326c204cf93f20d5f0af936878cf8a8ac65dd3721c09b61d8303a4576cc2d8cb98b35661c5f57c9f0629755343142756109d11a5c8629e2a88c085d4b48a69b8b28b526a61c2ca3145aad207e972b28895445362c2a269d870ba8aa1d2a88bed998357c1da4941dcc553457d41029a2a26e2e414c8d64422a5caca2255158c9741c27457cb48bd9f68e813ac59f69289f0fb35e29e3ec9481bd250c9a9a7db4eab858d7127e1d2a69290ab9513f455c505633a5a761c770a88b92644d4468c3a3a2a227d25172ab87e98317a28aa69295a40b961d631faa0853d210c50c5425351511872a28f84ea427e85a5491ab35ea8a3aaf92e0a08a68eec3ac6017d8b4749a92eafa0e19a2742a215f5954f484fd17a10a2645ea6a534544ac890afa2ca58cfd1570e910a1f4564748cd1fc37ac619aa897a0b4b16aba5228a0cd5a5871452ae61d51535254dcef))))
(br 119
(br 91
(k 9 13 0x28a28a668669760bb55c2ae4ea3a17b2faa291b24204eaee2f83c88d9764daae66a9a2a248429aab97d05d45da9aaba362ca5c4b59571772ca44a8a66a621ea42448461d49094a3a2e557090a8630e4847aa924baee08e9fa2a2b192e094a869086c8fd30a62d5161d070bb1520973f4909aa1253548d9b211b61d1b225213b4b2a3654461d213ec54490894aae9299a2a20fd25c668d946cf5534424474a699a066ac2928332ac9aa46d1d2d415135462a3a0fa669fa23a2d4baa3a494d508517c4da3a3d51b2c2161495093653f57c19aba8a6aa242424a9f846ccd262ba9092d4334534d52366c8236bb9633169f82cac5aeea68f53f42c69f84b97e3ec2c64b8fb21c25c5dccb9833169f84b93f21d71046ac6a68b2a52a2a8206ca8a3d42c69292133418367565525212c6c385146ca124baee0849b2a892141cab81764ea4a28a28a92987334514f55353705aa8a0b54950907ea8a494e903f494af28e819d34a6b443a92afa3a5a9aa1255141490f23e9aa1455e4515255345ea3a17a2b48e945424d90514b0a4a9f88e8949452c2928a2a620bb3ec9f81cd3f4954d17c2623ed1d2122be26eab8949614fd251ec5849485a9ee22c535211310a8abe514a68bd3ed1d0b1abe2c250c94b0e26e2f4b092955c61c5c45e8fa5853f4948933569)
(br 93
(k 8 17 0x12e3dc8387715f0e93c49b94a14a265090ab8ae07894aa695f26e3b99a0b89fa49409d5dd2553494a8a15126a0975c494a8a7e87e8b53b4b905dc4f1f425c839a28e812a5e89d4949a91d1da848af8fb10a5a4b083a45f8274e9286cf95714c9fabe3ed770b9053577494b09293a5871dc2b292945094a4a51569042a424249485e929494a50bba4aa6a6e23a09f5047da9a7b99a2f8988928b55a43349f8a557c2949894d0a52a24c57b3267d87e8928aba8a28a28a4a4cd13a529313a4771451454943344c94a10a264894dc4dc2a2535633a50726c28a07e932d38bd29462c8da9a7d8514494a28995eca51931454954d4dc062a6e1fa8d8ae18a5149d294214768bd11d0fa4ca1213528a749724b825c9b8f60bbabe534cd3f40fd5944dd4529a9085353728a929d23b88e8cd3dd4f)
(k 9 15 0x9084c9aa494132909352e4a28544a689f14d2a2c885458753cd52d28e89f94f03ba9e4fd87131052a8a4c48ea9a11c23aa68991dd5709098529a4d49924a7e92e1fa4d4b90a8a9a524a8b0e14d1cd571513229f9fa2ee544c28a78fb535214745b50957c0c54941326a89294d3a54f294344769352e484a6e4e821d1d2624dc5385c82646b0a53451d2624249701f6a6aee55d1d2124c49d3c41f6a294129e5349b8a094929a53c0b49d292909295371fc538568b19fa0bca829280b9124730fe568855a429c0eeaf945494fd5dd3f053a9a4942d81b43ecd510a8e81cd3f0a716c9ba4ab4822c53cfb08b1dc58ca796529d1d1512524dca7a4a7e82be7d94a4c42be5c4b294a4c54f0a50854c5510611773ec5dcb09291dc53a9a90b0e10a09288b2b4508e69f89484594f1f6a68b1a7e2f82ee53cfb2b41cca122427e2d250a4a3b4848bb93f17a27e5ed4d3ec5702f8a51cc0e29f839a521487e90929a5143f94a3f4fb25210a98af607d8e69f83ed4d27e2f842873224470514fb252bb9091ddd3039a365a43ecad29d5733461c5395715729e0ad29c92a9ab48928a7aee24aa690757c06a885534fb0fd13a9b8a7514264539074749b0bb8d528429e50453942494484bb9253ed4d08b0c1a4a3b8a74fc29a514a710a9899a15a2649890716524a5153f424d9)))
(br 123
(k 9 16 0x11a2a50d14526a54446829aa895e6881094a5691695050d28a0774a48d2e4d514510a28c5a453c7da8ab8828d0d2f42ea51466a9e3ed4d0a7982146a29154d44c46690922a0875a54509ba9e3eca0a6a15708729ab49aa30629ab49415142bc095474c15a453d4146c2c6564af21207d95ea7982535375447114f28619a4243bb0e0ee7d83e8852f42946687703b94a3354f07d8855149095ea691a2620de1467d90e4245e869428d75242a78d1534a937410d5a47da8a29e2a2a08fb53414f0a79794dd4516a3b8fb2940834dc7da8a57a6a19a4541414356959429a5e4418fb5a545145182052a9e9ba2a9a8a685a45c4a6a8a57931374454cd544713a412ea293709f26a25c54a1a26e5149091d0a69528d86685c54316b4d5094345f1452362a25344b91b30eb48a2850c9aa12868a8a36a58435354dd630af0af12ea28a910910923a4d56104dd512357129a21c85132a29020851823354d17a14121c4c48e9322d2a695217b0fb62d4d2e20cd28a7d96b21c4c4a295e2825ad635451b05054d2a4a281b46c94550c23a369524c851d210994c4a69353050d3745c8454b529a5041ba2b490a8a53428a4ca2aa885151516928286a861795140af16abfa8a86a6a749661322f4a6828a2f50d42421a5e9454756904353f12e2f90714521a438508b919a434434875c4515290a29ea3346ca9a29a1474a45a94d4742dac3866850d876bc1f225d4565d7703758c212182335774a49f10915a534434a294d10d29aac9a25790623a1a219aa085303348eb5e43ad623ac3aee28a16a8eac214521acd98718b20c4b85c88695a4388684b97228a50c8695a94a122fad212a01842790e5c54529a5a4cd0a8a9a2d4515294748908492a609f66a84345e94d5e417166d455ac262ab9213ec434435452c6545413a4b7)
(br 95
(br 116
(k 9 16 0xa53f4bb594455350fd26aa584d5152ca115594991da09d25d255443c54109d04b97a274f109d4545444348aad215f50492af657ab211b2642f68a84ca9a8a949282494fd15118912ea6a424e84e84ea1a1324b81691b57d454868a096512e7ea365d88a9350b3a9a55d0d1f612e929821fa2d224a594b0a423f49707ead210d5a51516510d495215dc29a4957b22a0c545569086aca21a5854d4856715122a1253048aad20c55952111524a4d4485653f5372bc13aa88275254841dc4e85952105c485544b2a4a29630aa8a6a4b9fa26a57c5688d15f17d5449d151057c971dd65057c97545353f5152e54f01f63baae3c8928fb132214551372ae8d855cfd0993149d0fd0a78b20a793a36afe13a13aa78ee4c92e2c60fd29a7daae0fb55c5b8ab8b72524093a4d82524b9152dc17d2b28a93a3b55126a04c93a5284d48b1da4942e2a596953c973f4b90b594f0de494fd017cbe9329a92525c628375711411f64954d17906d3ec379253156710d1fa2640dd5c55118a1327e8a88c52754f0c194d544534fd504275254dcaf51455cb184a49d51414d45461d255a449461d4f12558d21092aeeababe1252ca29e535151dca283f88a8b4a4a46a6e145494b75ec57ca29511fa28ab581fa87a8a2ca15f534a5ac6515213b40a5535212b20af3f44d85b902a29f609498517ab2a961792ae40971242a685a57b15f52c5ed515642f6ab857d652b2a58909712523c54d0af97129a1f8bd545631511572ee7e82bd7b20545495b514f26e22aaf81f638a8a1712bea7a2aa8822c7daae29e2caa0a6e7ea3628221cb88bc8fb53453c8a97757c3ecb18af9165b8b29410bb971514fb08aa8a2faa79167e95a6685a4dd02946297d4849d17b18a78a9a05a54f315a509d2c646c57af629a3b55151413aa88b497b1a75454f45415e58c8aa8a17a788c14d531)
(br 110
(k 8 15 0x15e28a6a86c95a23e28a484d518414621d450a336466a820a28752bc6694653828c26c9d514d113523a0c11465b498a262ae28d1d5444752108111a29a21c8502149b5344393a26453498946a2857cd515f214234c10872be2649d0bd13251a127685388691f0bb8de62830899614be96529a26453a3609912ea8837a42628544a49913545b5212d28f85d89713728c1e499434a508da3e504a699aa783089916d344166164991a2a88a794d4d40b8b0e3094a12eb684c8850afb0e2bcd52cc28c4ca1aa0a2610f2642d24389b1692fa17b5a54d2e2579a217115e8d8b894931414d5a4a34342e2be9692a22ee578a699a8fa9e0578b244d8b0971325981854d0b29711849943541514fd)
(br 118
(k 9 14 0x1f62f86d0a890e5349494526e598252514a58a23e4a6ada544a315f1490f228a525753ec242af88e92152ca4937252608a29f22be59c514909f628a8fa9a29a5147e92902a9091c45708726e40966da85145149490a13a60ada1451453c485182a88b29452825ba621e24844fd09141058d5f2cd771f24fc5d4a8921534cd04d93241c142a8878a6a2424d90e09b33451513534a595f0c161d5f25228d5720e8e852c9493730483a122e46b7844dc53cfd5ec7e88726e41d4b1370b2aeea595f29a908504a69fa1092dabd88e9faa587e90923a90b0e06089d58d1314b29a5b4cd43c23a10e292af929334b308711d57c5b5293041213f45b99a26d4d55db50c515f0c552d2910e1352527e97205ca6a314990b921c2346296d4a50925c27e0772dd092264e8ab825d09544629e2569aa042a9a4e81653f5ab0bb13a7d90e8e828cf11413f426e5d89d08516eda8a305b90e2346292ea2a260514991fcf109728a494fd2e4d1)
(k 9 13 0xa5434929321c414612a294714755109d14a4d80af21559534869450a515e21a899466282e2534af172a28ba855d4d1572d231497515130a693a8e9fa0abafa33545159534bca9a2944b8535675a45344faae8e8b485f4ad424b183eccd2b2a68c28c384aa4a3ed690c3ad24fa3aaf89291d1f623ab49450cd0cd5341f6495692428eabe1f651453466a6ebd93601d49706d294ad514344a2913534c514505185193aa8a1218557d1d4d414a25c8fa8a44c3264fc4b969544316af9635343225e54d12e5a5770a68893ec68aae8e9fa6a8a785e9455a42745e82345ead28e93609d35426e505834d45151517a475130a2a820c38ee55d5116e458a685b8a35144dd1529ccd09714e2ce2d2af94d49443449486a8a2ae8e9360a6aa25dd2528224a28a3f53f5e4869313342827e8c1971132a285e9452be2651d44cf10255571572650d024a6a89090aa687e932aba8a0928e22155f061d7b214b0aa20a69aab694f16159c4942748d14128a524a69fabb8ee1453f43f4bd0585772da92abe1fa1aa2b4a88fd515710a797917b62d1b1651762152124aa6aae04aa3651453525544534fd29ccd0a29254fc61c9f84949aabe265771dc2a23144da7e5384fd5f16526a5149fae22d64fcbd55d093ecd9))))
(k 9 15 0x1fa5146518a2d232ea283c90a07f1fa1d815c850b394d0fd5dd4f1452c2b2a3629e4fca29674347121c042575504a88a8a8a8d8e219a2ca534a290e428c14dcdd0cba8a18a9092507ea9e2d2484a2ace28a4d449490ace598124368e23f48321c5946292526a5340c5495695645c4c197b29aa2a6e7495e026d455dd370b39430c18e228255ca69fabb8354b313a2e46eada6687e96d32260c326a1ace60cb59773a45443f575375b533ea282aea290d3753121c59c5653705955909d102a28c559c0a2ad27eaee565373a4af43c0a69762749b514264304a8abe28a525294749882bea494d55c2ee9ba4217b274a2a621315445ecbaa820b359c66d572d6136c1a8a0baaae57cb3961224b287e98b302bda9a8d99a0534ab90292ad229a525210544b4881494cd56416126c9d17b3342ae2d49b0fd16a5784e8534af13a7e8bd99a40b6a15e2742cc8b2b43354751413aa693509d15e29a27551515313a4b7)))))))))
(vacT 73))))
(vacT 100))
(vacT 151))))))),
(brp 145
(brp 123
(vacF 123)
(brp 103
(vacF 103)
(brp 115
(brp 167
(vacF 167)
(brp 112
(up
(br 151
(br 99
(br 163
(k 7 10 0x3f48f086a6252461d4d0a69fa47aae157584624624c316161c57a9a0c327457813a61af6ca967565150831860fd655414348a91d6650d27a5b42cc4d96a30c26ccf8d59864782d49b0b522a619dec382d57b10d5ecc9a82418c3025beedfaf616a50461b0e1861fadf896bd99359c8f18114d21acaa6e57ad21324c45056d29a3022da688c096d1592dabd9868a84797904795e26cd10b491e5ec5a459d95254c347551)
(k 9 16 0x59cb196a09958d4123c157544a59fa47486814a654fd0a54f49aac65cd411632965a4509572d49b0cf9575cc55d6701fa475516544f5412542e53516ab198629a1861865e49b106ab85cd5926e4d88f55c67d6b2ce9c8bca961155645ed4b19f1360fd23cc355d9917913922ab584f57b106535672bc2824d88e93d26a618ac94d27a2c831aa09fa27a504b504a98605b8a56557313562d410c44e4b395e39ac629a454312b18b94741cd6b07497a2746e855d7b17b316b386cac616e2756b254c30b196b2f69a96d29a2ce5acb69ba2d25b4b38b196d654fd505516fc2e6b48a882a2ca92a2a25353530c5a832a7ea1a14a6545a8b94f40a15c4fd179545355056305349ab1647a96d58fe0f60fa2ce544a516a438ac9491670fd29abd9872e65ac315632644d4274d550483027ab1ab25a9510b396b21c0b33f46e94a13a6a85c8c68836ad3516ab1a8201c4b52a24547e886509863b8a88c997b26eab8ab9490454c3132a694903f55d8703382dc5710e5a9414e49d5cc2646185854d2da2825350d05a96e5453d1644dc2946a8d91870996bc9b9faa08c36456326cbb0b3b165b469434ab4a7a32a1696f53d0c4b2ab69fab193905acaf13a9ca9207e93958d87039991136312479fa34a136528d286d4a532a7eb1216758c5790ab48b1a72a085ccbda2a2da58cb4a7268a9a0871365983785a5411a24d88e29a7786894116d2c6c391ea5829a598eb176b38ca93d0bb475630fd0d2ace8eaf25ac32a5a5150d54f42bc354629662e51d34418b37458cd5534316ca8b3b0a2c62bcd54f54154583))
(br 97
(br 134
(k 8 12 0xc493a39427472b2aa3ab216d0c8a8eac93a3954d04ca2a3949b87285688f312ca8254fd09969cbfb2a13223d87454a70c38a70ee8a8e52ed4d0c6af22f29a8e55056308aa7a0952a472a8205bb16b384585dac64d8549155854d04a8af15a72872af618722c9b08a8c512a152728e60c50ea254af29c395ab6e4b0a8eb4809d29d632da7e85a42a4b4ada58d4d099099275594541fccb97f13a61c12a53ac66c82f6b496353462cb696350429a5fcc2a8e65d593954b)
(k 9 13 0x30e64427a7287e8ad4d56b1352daa5831426abcab2a5b560479895341ca47a82b19490c68dd65c26a47ac60ad37447acea88b188a8fd2a2b6826a47ac618ab8b5665d4b1fc58c135136a093d58cfd07e91d25407361c3fa3a628cb9632969aaa2061d635ed4d1635443f42e235932a5a2a5382a2c5a8218a9c85444e9ca0fe29d4b28e9882d5572969cb0a7e8a58274b48fd1b22ed955451d0b4ab20e55a4302d3ab2b183956303f92a04c8b23f9cac5aa29e82daa5b022e20e91fd6304e9fab5aa20b5aa27e91d2dacca6a5c813a365512d218b2c6b49392d53d032ad788f51d572961491ab14723c5cb8a18f2cea3b2a5aad20f22a46449d0b4b2a2da634ca93a62aa28e8159604b558c31ec08b918a2b44e8dd65563047b1e3642745c8c52ed6b5445cc2f46e94e2d40ca568dd18a2d4bb0c7ac6d5a729a85a8af0990952a44884a8bd364a70a5afe55c3a429ac091d16a4cb0ea385e54b27a152a88374d103987b29da310f0790a8b166e9a23593216622c2fe53ad655ca396e4e8624bca3a6542a4598ce27a634ac8a89476545451d2647485ad510a71872ed5708eb0ea396e40863d6318f30e07f322a893a538c59636ac2d2bf9570d11222d58751c8f455610bd9692a251ce50cfae65ecc51790c89ca2e2cbaae0b8b02bd98b03fb16b1aa29a851cb51672e65ec11e5c9627285a58b32a6fc504ca97629d6305ccb1ab25a8ac9633953906fc695cf1fd8b1811ca32ec5af61bf1fc5dac6a8a7a2f655c5a45a54d2a204d97629d4d55d8116962c09d6759526a2f207f62c2a4728bd6a5955456345537))
(br 93
(k 9 14 0xc296b32aa89fa27201fad3af253ac6a8856aae9a814e62aa28e8ac9674f431418aa8a3a1955444fc9c8992d29e85ad51058cb50f262a729a8b19591513744c85645ea7218d2dab180f25391a57a7e14e265513151520408529c5aa2a2a26483251d27217b2ae5390a2dc9b1d62bd153149d58426a09b5ed3d60405aab2b1a6a2a209d17aa8ac68aaf22e619d34ac199103645caf2c9a6ab1a822c62f659c7d8b194ea8853a2a2ae5cc16329d514d458c15e53aa253515315954dc5340fb5cc0a7314af59d4d282b482647e9691151fa3644d8648d9042a2a6047eb4e53b0ea680c2664ca9a52945e5353f472a82b181328a8e51633654d06c98d2f2c98bc8fb5fc5e4b494158c21d6b5653f0bcab219529c324b4af2a6931197062b2a538fb4d55743418f1b52c2caacea88544b0b2aab84549eace2f2ab8abae6ac82ce5cd592ae122a494a1392b2524b3274524245412f256ada2d2292535570bc85a94a2724e891332a4845a9ab685ecb59792742d2b98bcaae5ecb594a1662e4995659f0a494d5a4b081516cd792c2292535736555704884699f5353905854d292c39995a4116bc87d8b526a5259755c272544fb13d23a5a9414fd6d06645f64cbf8a8af62f227255c9d141665735649b0358b315ab38628b4966b5859d51292584454b5ab24c8b997926e59c1662b45caceb6a825782f2505a76bc645670c8a829b82c8bf8b561c584ac9352a26457913d09e8b29ba824d8418d7845afe4dc6705e48b28233e9bb222346f2cc36a2b55126a116b584e59518d26a32a9e8b9564b50b10bc96d2dc6c98d17322ca518d05c8ad4d579086916b0bf20b9394a89991fac89ab5047758cd5)
(br 91
(k 9 14 0x1d609b544a49630d55049d1632925a83e93721a28426aa09720b19161cc9d0fb13523ad5ac22b24d4b19154dc55c9fa1a628c588a9411512ae9aa6e2d255d0d11d21a2a25fcaba6ab09923f86dc7b09e97229a4dc8698a0a8a6a455371692ae86992df861cd509ead21733549ba72ac818a4eae20a0b16398eb59d5115921a4dc2da4dd150d547486b6609a93a9b8c53ad5765c13d58d410585872f64fd3d5240992da4e8d14541a27285049d15e364d54f41026a8d93f55116906aa725a56716158c1cc0e6db8e55a409d1aadba82b18136a09b22d259c6ca1a09b5049d4fd8b1632c275a9ac18ae0954544dc55d0d32409b3151527a4dcb513f0853169a93d08b0bd15a9a94d0bd27a5351558426d3714d0b3a9ab485349b55c26d3f434d907b26a27a47404758d8b2ae9a90d1cc11c11c5b08e8fa4d44126c4742c6544aba6a398868470ee0fa454868e61154fc5b26cc901d8ae11c5345355729206c87f62caba3a4d5511591895340fec5aa216ab0a2a22a4d5391ccc5274a71671955644747315e2d44195e1cc8513d05a8e6b696215e23acc9366a8a684da7a9b83947315e0832825787321429c454af26d0d1832fe37a60db72e62e65fdab1810cab666251d08e96a4556d61d615a430e2d8538b6a820c51dcb51cc578b499916d2b28685a8d905a8d961d155849b1d69f88e85e56703323caf25249d0d128257ada2da535593545353703ad8745413a3ad874756154420c1aa2d51d1614544c4365594347316105aa3a4348a93a29a65429a2b2534b0b2a868f26c936187584eb55d47)
(br 83
(k 9 15 0x1cc3f8a885ad512c6a0a6a29a8e93d0535413f42d51d0a894d2962c6bd95a9a8c294d14d15952cf31328a99211d54453426442aa28a9a229a4d41ba5ac2b4c94d41fc1323f8d91cd1d5445645e426d7b5341322ce52c7f6c4bd8264429111cc4da1ea8a2a6282a5152720b1a6a4fc8ab166c81674e4b496a9e855ca596a8e85a82bc9511d27a5a91e08f2d45986549916a43caf275153441692d51d1574d4c906ad592ae09d58d514d42da65547187524b18bc87c895102b484092207f2ae5e4c39893249d5451d0b387b11eb189b0459352042ceb188b27e3d8e60852f43d86348d14b4748118d1a43ca3a5645e91e5785658d17a0fa2f4733641fc4585345eb4a2b26e81ec792d4730792720fea885a9f243caf275153156107e85ed512725e8c5534364a889d15e1390af5a4b53453d05686c97a3156317119518b192315a758c5787daaea8a6a2d2057b2a6fd6754429a6489e8aba9a68b020ce98aca935179055c9d31468b2aa8ac68aa6e0b4a9a2829a9920214795a458c4d84caf2648264912c668a9a4f42d2628c956515058c6045d132a685e5632ae9a99214d344092ac98a1792c63cc4ca9a2ae56535325152742822ae9a94d12a18b1325e54d454c906254d454d12a413a4fc9b0e64744d411a2654d2b28a99217117b564b089fad24d8ac8c3aae52c30e22c855a4731312c24d411626d8753563314d943409b5a4b08b6a964fc17a3e49d1792c613a2bcc5655514742ce62c2bd392d25a8c58585953025a4b53653d03149d10aa88a59513f416ab6a72171302585572962723f456ac613a474568c38ad09b1fd8b544d94d4b9)
(br 89
(br 163
(k 8 13 0x16a4e8e622c5b44548f61c1831cc5f4fc5fc16ab09695cc27eb994b19c1b2338b6a7e39b8e475692da35eab8b096d61c9b88f0b523a4545a44e8e51b28686c8a4b2ab988eaf2ab9873548b0b4a7a4748a8ce15161c584b6a7e1575449e8c3a2a16a364654c3a2a3be31e47a3ab08b48bc9873650d22c13a3651d0d14546726c3648a85851d0b0a3abcaae169354434fb2829f8149354e55b43553d16d435871cdb313f14d22abd83657955c08f43452ccc9aa729155b40ad434c909e91d3549b96a1aa4dc8a89e97930e8694d36416d3548b08b2962e45f05894b354733956967c2da72872ad206a9cab685b48eaa26057b09e8b6a1a68872a82b48da17a22a4dc564b6a1a689221aa0a09aab49814f432ab4a3a27a565152d4af)
(k 9 15 0xac82ce3f4c0b164ea9a18d3942d433e2bcd53953d0729aaa483950d026c8b364729aaa6ad205058d3943545c9fab68534d51414356952c0a694162d6d52c0564af5ecd526ed984f4a6b2a1ca688488d91b51ca654fd0dc8dd654c2af6a0b16b382bcd505f15e2cee7b16b5aa20e53543948a80d56559f5ccb3a72ac85c58b06a88b6cc0d51cc6cb0e13d8b59d510c49415b45a4bd9795654b08b1ca26a434c389a89aab24e89b86caf6a893609bb2a5a85451d21a6888e91521abcb6606ab2a5c4b510d5e44348e9a2cfaaecb85046895e71d610c5435871ca1b76f47298759cbdad205799f314d54e406cad2c585e59f0af5a56d35467c7e9810e51b2b4a1a9fa9a2d61aab084f53708e96a364c38c59ca6aad20d95ac1cab48d93553f52462cc08868c39612d4534a486a8b94e4d104e4d5172624e55056d01ad0d08b3554d10d29abc83556d5056952c584689410535871cc624988a698d1a2654a08d657ace0fd5b4455615ac0d55b4b0a964fc23a6a88703f5b75e4a08e60d52c28e98911d1acaf59db309e8c28e51aaa08fb0fd1aa1fa35b6e57822cfb73c4f4635a532e2da1aa635a508e9223f46cb2a32a6f4d2a2ae7ad629a22a6885ca82a583f4af1b218d1bab59411a24e86c96b3553f62d5108686a8b0b12a68b561c1aa69d5127ebc821a5a5892c2a6846aa22d4d10d50d94f43546c8e609d13d364d514a14d2da6a8d1395915040d55040cebd9a24e830a9c93152c5b5412d42f58d83))
(k 9 16 0x3f48a94d059cc7ac24dc7b08f26cb51f60c51351fa4f4b962c13f3154d14d2b2bc9414343f45049a872a7a3f4282b387294d52c0e534541132a893ac583144dad20d15a559296868b5967167332ac80e25aa7a4e4d28b5a920d162c22c68ae6a6ad239e5e4bd832ad9b0e3866458b0d15ed67544169272a6ada3165b45357b2f2aca966a8d6df8544584b526e2d24e4a89f662816aa594d282838b4afe2a29b9921795644f4a6868a2ab08505695ec62c8693716905a4d153515272b085348a8d55a45849ba72acae60d562c2e4c5ae221a35414d3450d1aabf886b16b484358b30230e5fd1d5854b1adab0a095116a5847b1163ec3f48a9362c211e5a8a89f6628478a684288f5848b05447917c68c3156123c7b0c523a4345345a5514549b34405a54b67c5449e9492048f22c53450563292122b48811390b530eb4ae64d9aa29a2c6688c5016a4789b454d119223a11e8a98ab08a0826cc90a51ca2d28a9a21ca62a9a2d21923445f0c39a247a96868524a89631624d823cb1962459aa21862d3d06a9394f48ea924fc0cf98722cd50fdb3e61d0d0851921a2e3ada62cd52c2b39375a42ce6aa721a23244c8b69812d286a7ea684558b21a0bfa9a8a93958453486835486a9a68886a82b4a9616d0ca9a2b389e8fd2e4b5b16179282b48534d12f2b38c5ad66a829ab491d1726896b0688bd45433a6ccc6b0e5e42d2dbb2a8eaceb09375446b60c59c729992b2604b080534d14348b5b4e552c2da7e94d02e56d354314b38c3af2b0a3aa88167355592d423a65561086b22584b3a9a604584b88654eb2dab3aa268a2a1aa23a62811e5e51d584584c905089b2c259d1d2b26a96a05aa7a17926c5098f172b69aaa08394674b54f43954d02f581584b683c9aa8a826c5288311e5656d434d15a547)))))))
(br 135
(br 116
(k 8 12 0xc75049513127218912a63a825a89c93114b2621a62b663a725a9516140c289b58d8731c5e9fa4a84e8c73142c661551013a3e85fd6b2f2459769d8c74e4d55341622f452a9a52c18e2dc9514aa0831d6b06392a29432a5349530a12a69952a0ad21aa2f42dcc5ad60c29722dcd31891a558cc598ea085d8ad1722dc995450d13b0bb1522e2698c753427658cb089b034d7d4ec2fa9da9a4c96e09d1aa9d82445f46aa766054d264bb5e42ec5b97d0bb16eac82fe1dd592ed3f0c519906aa764597634c274c74e44ecca86a9612fe9d99f2d2869762a42c458cb70992ecd318ea6ad62d631a9f9952961aa2dc6985649d31d392d515)
(br 165
(k 9 14 0x6b3246288f0bc98a04eaba729153451102d57f3145f4d14e40c5574e529a3162e4bfa6a838162254571392ba4d52962ca69591ad7f09aafe8387785657f23c344b38bcab22ba2724e8b95dc6b1ec41c478b90ad2d49335418b27418b2ba7eb0a1fa4e5352e4d910d1074d48a821a4c96120eb189490762cfd324454869a21161154444d48695a2988883ad6d4e48f0bea9a17f172b68aeb169aa0e6294e29a4545a8b1b2e574163222cbb4e4d8ad89332e23c1365749369c7b31c05f57f5b4aca6a0be98a2bd6d4548f094aba1ca9a8a88a913a2ce5b44349492672a9a2da1ab5b5352c29c95a16a29ca88b689504a98ad2a9a1515f45485e52953409489d5fc6b6fd5d39417f5755905fcc7af23d8672ae0b52ae69d7f32e47afa31c14ec7ac28aa2217f0bfb4e31c9b19f23c274a779c26c13a3f826ce51ad7f1790e51632da4eafe478b18b1afe55ca76fc29c09c93a3956d1ad7711e0fe16d2c2458b096d1fc6b14e2da58cb091ebfb562da5f4395291692da9c9352a22ce16ab6969505973f4c3)
(br 172
(k 8 17 0x14e4e8ae85049a9891325c9a6728dd0a71572d42eeae93515d2da5f55729a7283169fac21795f4638a15351502744a94e20c454ca932ab829c9b04c96929d7f0a715e26d3f5350d2dc31c31d5d04a96e2925a82faaea92534c339414e284d31760c35854d18e8aa2206396aae82d4aeaae5ad3522a9c858cbb942504688b515b20c458ae89a8fa2745a9261162d44e9622ba22c126ae94d3949508f08f142458b393920c09d4e4a6afe02756d09d57583504a6ace358204b5274a690d1165088306b37416aae90d2e408b60cbc90b574d11e44d46fc15c5b89360c85aba4a95e11e2544d44e57708f59c9317b1395dc0b15ad3565c8331c2daa089a96a26411e5fc9357419916a264770be498589162bc204498951324782749c9622d44784c95e359426984e4a8ad61772764e8b157457886857877574b92ecd5)
(br 179
(k 9 14 0x22215e6aaba29c192c186994e7e8445810fd5b4c58868af316b585c81b92e5955ac615893f483a62a88b68be9832bc434638bb02e56107941caf1761772bc5dd6b56d5d3540b191e63ad230c2bc5e8d5087106638c35b42b6699832d6698d519260caf186ae8bb0af1a61973941fc9530cad16905721a20c584618f618647b2a539faa08264c72fa176306504af15b0c52ed77354172c297d15b0af1a630c2bcbb574beaee2fa56ca8b0218e29c172a88ccab65785c82e4af2d45290eb69fa0b5ada31d990c0afaab9510beb02b0a2a9c8578c517b3a6618bb011e62916578d317618a538629861ba2a25a4c718643ada06992a39462a5214e0a721cbb17a30c2145895a8687e8bd1ba32aa88c506e8c51e458a7263a6218a14a638d318629c2c2648c7186438638c314e0c764418e6497d72429da91b50beb0a6d5a14a55d0d5169584be8c750439434ca919218e30c539b218611e434a75a42b46186294e94b2a4a830c7296922ac3872a820c714e30c8f574b158d4d)
(k 9 13 0x14d3145348f09d16a27e2b8f62764fc574504b09de4c56322c14d27e628d558c9302749498aa68fd062a9a8694e06a96122d3b01aa3f57f32694aba9f82e45ac8b355410459aa2a221a3543cad2107575293154d2bc0d51faa082bd5b2c6a69266384e4ad0bc929534fd13917621d0d17220c282534d314d31c773f45042b65fcdaa72ae86d5692725e54d3556b135292061ac6948d5535070bfad20af3545fd4d1355256b031ccb9fa575412922fea6ac61391fa534932c61fa454868a69692824e4d52bd5b23c2eeae91508a96e1854e4bb08b17629d5d4ec4e53f058cc59aa3955d0c714e7ea820ae96e037aba949ca14e11e4595e62845811e579169d9aa07758cc7535830fd2c25741576153105caba5e53522a9d93f16b0d526a3955d011ebe9ca355630e518961d5d3f5411571861aa4d55d22a5a40c33952926a45581129179575310d50ae9a62526acc339430cb595d6145a4584ae96e3551558d4d644b1)))))
(br 159
(br 91
(br 116
(k 6 8 0x5645050d02d5614a426579544a0a1a1612b24e8ac89b13286a2ac28c581fd8b1694ed7902f97662d6b0a509d355415342b25a9631635ad3d)
(br 158
(k 8 11 0x4a49bb02ae96b0d51723bc1b25d936b18b48fd14714e2f86c9365ac2d26889309d29d632cc2d66a8ae9692c65a9aa29d290ac96a2fe5c4b9aba9b942306068b662bd610365b356475ababf868ae65ad0d051d692cc5384c8fe5447eb2a61c5a45aaba04cb2a61d815845f0b52d46c94d1fa585952bab185a91d3ac2d42d4d12bd6702cc4d8cdafe5a55d3543945a9a21360b534c0fa4e8b536417f395691612d4d117c930508b924c16ab396b34c7f02c96a1612d63f4b50b096a634624fd4545acb08be6985844596a26cd929d8b)
(k 9 13 0x3549c816662a7262c0b31364eb1688ada614bc8af1692f26282cc9362cd55742d405ab2a62ac216a6aada15715e126c58c53555d45418b2745e4c198b4dc2aeaea526284e89489d3144c8d139430a3163e8c5574689aaa68ca8ab9696d42f2a897f1ca3065dcbfad2a38a68bc96b654d914d1aa1365dc2fec8b16314d904d98aab86a8c58c5535695750d09d14a1ec2766a8d31765083d9473445347e9ca2d47e90d34c6a91d264b696b16a12622c5d8b4a76ae98a2ba504b91dc3944e8a689d3644ecc59fa0d9a225855d2da535470e513a499660de214b086c85a88b34cfd0bba6e05a9a67eac28a83f4b929a8e818b34c8561429acaa2a2942a25a442aae584c5434a759c4a49b91109328e6a85749d15135418aae8d12d672a9a05aac24ea2a2f25a46d4c4b1a16b395950a698a34c24cd55750d08129a2b48a91d13b5347eaf21695347ea823f82d45f15e3ac18b34c5f1fdbf15d31a4348e94d1fa0c5a527e91534ca713b16a1aa5348e90d5a434cfd10d3ad4759c61404d9cab48b51d63f5475743164e862d5d1ca3f439559302948312b498a8682bd6913a136488fd3554d60c950ae90d09b534e515716a8a828e3b8950772d4599fa0b91413f4b690d1dce515d16318164457a9a16129c59ab28a9a60aba522e55d0aca6e1ca94a9a26e8a872a1a6283bc599262ec22ca38bb4ec1413f49d1571faa38b512224c7315e15e2ec2bc5a8bb564a38ac9691490af4e55d057aba7e81e56915e0de4885a4af3f54d60c9b354b1)))
(br 87
(br 121
(k 7 10 0x8e85997905aa2a62ac20599927e82d2acaba62a5215a3142ce6295912a2c4b398a45aba2640f22c58512aa0a1a166091574bbaba5349e96114759cfd2545744d8434aead25c9155649c9692a20ae24cfd2cc166c2979575590bfab29e8508ca94712659ace5a8f22ba314508564534bcb3ea380ae45ada2d25e55960c9b2c4d5)
(br 191
(k 8 14 0x5a4bcb166050d25216b3953d13d26e1674f4a68dd2653914d23a22a43472aba0629caa69150688c514272a1aac83026896a4e416a224509a6345154f51118b3f44546e81791d49116916a2445748aa8e459366a813d51c9b13d29a434a734c5e4509aa7e9621ba04cab28a8b69852ba9c84a4c52f24d8a15742b2ae94d3149b1429c9222c22da30651ca119528e59ab20b32f2ac93d05f0b314229a52ae8ac99508b5742ccb3a7a9c96a1163443445093d0b30be26c5088b5753913d23a5aad26a82c26e90d6943443446a8dd57447470d5d51d6706aaba4340b32d4d5455590949812d48a8ae9592ce9ca7a88851ca69aa06aaf25754759c584ae9470509362c224cb33553d3f47903acd127417918a0a6458d32455d050aba22d693545340a64996a18b2ce729d65a4454b48b514d21a474853142ba72891355110312c5a7a69851c750ae24c24ca3916264d53f495)
(k 9 13 0x689370b915a9c8fd0498be13d2c27e824c7912ab49666a82ee6a8bba22ae8628d510aa68a683f5775756103f49caee538bb032511272ae94d60c87059ce510d315110c2aba0a1575392c243467cb4a9a6aab2111272c196111116131a9cace3062c2b19aa9e8454584869a22ee62a2214d2da62a723554b1ec59c9e8a093d3f432462a2211d2727e8c502a24c8a74f4fd62cb913d1ba16753413aaca2a0a72d53d44416a9e95a02d253b169e96734c649fab085082d50b17624cb315105a966315150c509318ac5aba07b126c18bb59c3f45a95d2cd0b1262ed3d1e40ae8de22cb342c2cc62860d8b544b39264a8509626aad62925344447eaba5ac1a2474868dd4442ecd50a70ca94e60c7b1aa28e699fa15a1a22d4bb88a96d03d93a4a54d29dd30b90b944429c459fac190e29a51c4347e8d522c4446a9264aace2ba53429a2d4b093622cd50534a095d28e299a6354fd2c45846e84584d868826c50922ae91567c574b51e41164892a6a8254d50d53743446344a98aa684e8d54542bacf98d4351156593)))
(br 105
(k 9 16 0x5c90e0872e427a4595a10a508be058aba2d57f0b11d215a59c454e91aad3ad63b821a284164b95ac8704c821a58b4e5685a8ad1325cad61622b45c9e63b81aa5a97218b4f4a595a0b397f4f452c59d3d2b44a49b88712a5096a27a3f48691d2e4f317c930bd09b83a57764c7f28e2985646a93d1153a4bb02eebc8a1574d517927a3a45aac2a3afe05a8fe22aac9492babb8ac8e903a5b35853d51cf30d51fa6448684c8d521aac85e54d21a2d4e955c9b0e91773168585745a8ee1bc0d515aae88b17c2ee398ae93d574b49aa5359f2ce21a585b304c9ca2d58b1bd0b13d0d56cce188a82b2cf9772cecd9b33546f51d7f0394770be8682fb1622a2e43950d077354bb05a8d55dc1ca1fa4aa1a16d2b2525592da534a48e6cf81b4950b52644eb1637ebb9aa37853462cfd25413a3983649513a378ac91d22cd517c05c8e6204fd25421a7e8993945a90e85ad61fa3a445866c730e90b6a52b3b6614910d2daac9aacf8de1d22ee7e90e0ad39417cd52ec3a54755cb302d65aa7a0b92150d04f4ae96a2656113a8aa2231659c4f4a6957434ad1850438b962c4c8454b49622e4252c596a298534dfac62529daaeb3851d7f52c16ac596303656113a2e58b5ad3d3f4a7)
(br 83
(k 8 12 0x8a8ae85fd59534455613145c821a8e92959c2f4588364c917a4a8a508692952cc55342ce9ea72568ae8b49512bac284748a88e96a688aea3a574d916a454c918ab386284348eb4a45462afe23a2a25750d1ed4b02746c98aa68099614852ec688534ca98d364c543410218d2d46c98ab0a2aac81292c21acc5ace05f2c63d98b2ccb53444340b31ecb52e4d94f5110c2826c45b164a82a2a5b0a27a529726c85451508e8f65a82c2c493a23a5a90e25214d434949611ed4b324fd)
(br 93
(k 8 12 0x5fc9ea6e0aea6e5855931416b2d4ca86ca9a9e8b12b4434534ae8f24c8b526c5c88a8b52ba6e85fc9b31403dac24dcb53640d92cd614553d444294a082d56d455151b25a454426cd96143156d4345a45ad9f1693654d09d13230a5e4b31360c513245afeae82cc5c93b16a3b84e816a3d93a2c24c9662e45f59c16b1dcbf9162ae0fb2feab98322cc99360488fa2d4771369d96205a8d92b4770772fe5996717f26c2d42ba5a93a2944c85642fec49835747b05aace5a56b67c4d8be9e9aa139314b481ec4889b13b1852d2ac9169c95135431a5a4a89aa9e80914ecd55450d0b0a9a4f455cc686354d265790a69612a28693d0773556b18d16b4f4b5454e9)
(br 108
(k 8 14 0xa89490799af1bc6245f2feae82758b21a2ba5a4b593b32a58cd553405848b3547ea824655d09d18d2826aa9a45447412a2f252899316528991631bd911266a89d5344dc4e83d8932e42f28e951147504d55747959c2821e4d529a03e8c5574c29aa8a82d6322614bca9a0991bc4db2a0de5dd5d1e4d54355903f5852e4116bfa1a09d584868bb8a397914462c2557f624d51bd4b01ec1bc4d8ce50817c2ba5ac5f2c62e862d672d2279424582fea391624c2ceac98b13cb511d09923a62d91151099316acb0a15d2d662d5918b5845ad5165479354584ae835426cf317cb52e53d)
(k 9 17 0x4349c8624aba228a9a20b59e62ba67cc6a72ac867cc6a9a7483c8e92720991d259d512324e58d1591d2ab8de628fd08b27609b1ec7983c8ee17d5d0b5a9a5b4624bcaba29a564b5a728a84e4b1a9a1412c4144955745740be6249daba5458316d8d16b2c629a11d252b39915750b05fcc29912f2acaba4742feaca2aa3aae183544b0858563167306b693b4e4948306b98f2265790c29621029e850489255893f4d50fd1153148e93d0ac95d42c27a3d85e6a8147585592da575152524745e82c65844da7a3d91d0252bf93726d3d23a79831694a7a569a22fe2fe584264c58bca3ab38ae9bd5647918b04c98b575592922b29c83163cafe5ad690ac8249675b4b4b3e26cc5b129e8ac8b5a7a5dce93546f1612923d89b4a49b9e62525696b3169e8332889728e915024d2923a7e9153241e61ec6b28e5e84c88ea8e2da5acc582babaac831aca96b0575745749c96b525831593165b4b089b24c159574c49695fd474f44f4e93545f0c185369c32a9e91d1927996b2ae27a574568bd42c872d430a0fd614a6a6e4a5670bf8bea588685696a47413a88a2a6895213d2745349b8a693d1624e82f25fd4b162a6a1a5682965649d534564b4a1a575110ad14d21a8898a3f45e8b681e47b5342fec182c5412b2a696d27ac681e559162ab82f25b53967cb9894889132c49fa179574b485b4bcabaac85fd5d2daa58bf85255d31e564b68f61891bd6b4f4b5354e5)))))))
(br 119
(br 163
(k 8 12 0x2fa16129cd909e9415b43454d0ac97d534c33941594dcb08c71aaa691d54406aa8257a0e4442b20af16eaca5272a9a0d53646a9aa45b5631c3a46ab0e36263cc391ece9312bcb513b0c316ea69073953d17d18e3540af12626cb53553d475690b50b52dc2f42f4c51aa578d917723a6381226a96d1226a9ca2d463b06588504252ce9791ccaf5dcd50d5222534619caa5816e3caf616a3641325057b16a5786257b1115dcc7354c997f18ab48d91292fabd85a822c6b3546295e222619caac818e6a93a2f631cc397f0b705fd5923caf30e6a830261daf23c60cfb584b50ce9891595fcd53953d5740c323c564c558427a2d24a91e6382d2578acac26282c457aba639e62962c42b2a584f56d08f1425aad213214d1e5690c55655d2bcd514d0b160c3145759915d2fe35431d4d5f4b0ab22b25a42b25a8acaf65a48f4f4b70c71592d42d4c33a515)
(k 9 14 0x4f43946aa9a0d54f55d0274c34f474aa21411aa728a913aa69623a40932d4c304995e6aa7ab183a4b19361361635349a96216323d3d2bc3a42fa4e8a90b92d53d30d5b05f48f56c5845746356d3546b1610b94d49e94ea581b95d15b61c09d963274c553415952c9d4d49e94e29a26a5884d49d272332272be89ab1672ab21ca35409d2b2ae98a9aa9613a9e95e1692d416a2b2ada6a16a9ea720b54f55d30d7f1610c313d2bd511831861ca0c32e46aa7aa085f4b08d524cc1a9ab184e82745f48f61d3d0589350b09869e91e57ab6c78b19832b612620c504a4b062822741ad3956418c3d95b07b1ad4b2bc56456458a82524a598e15b0d55653907b16a30d4b111061a964e42e50713a2854b12a2c4d52bc58c525832dd5d3941aaac82c4d520eae81ca4da0ea58e90b510730c6385b82bca13555909b0b930c63a960b930c17ab198e74a729a81aa57aba189575414743a4b08618af0b098ab597d5641e65782b2be8c7444748564a718e7993a07307b1acaf3554b455770a894d45407f11e23cc297d67d074f49aac65a89a91511505757b2c64796a19c16a9c8fe9e93a0ad8feae96916316323c5ccad97756458c4c86055b2c647a7a9c9113941225ec7b17b2c622a4f4b51b24985a53d0911b2c183556324c672dc24cac857461ae65ecc0862aa2a685655d0e95453515b0e9544aea2a33e54427474ae60b50f35749d0e95458105e9d22d42e48f58d3d31c2d2a6845561030ce55a4aea9a08f574a6a7258818a6aa722722bacf8cfab6a68a8a6aac85a8c30574adb02bd9633062ba186b198309c98616a9dab6cf8ad95163c8f0c19a22f45b9633ed3d2bd37))
(br 87
(br 155
(k 9 15 0x2a2282b182f656d4d1fa3555d2c627258d832c40d55848386ac5d9fa41d5d272bd823c5bb02ad8ad849b1660d634f457456c58d3d4e4a68ae8fd29a4f5cf08898647870d5d29a4e4544a6af62b660d632dc1413f5512ba15d6054729ac9ace0b39fa0c9ace7ea82162326b3a9a1a3394838fd17b62d3d5a4326b3862461ab69ea72022aca98b73c8f0a09fa22a4358164d6718b4f55163cac84e54d139376ae87e89c989574a6ab617b2cec49732c6ae9fa5341956055b2ba9ca7a1735743742d4729954f40a1614b3aba0d196a509674f4d54e42ce9c9694455905aad235660d6314156c0b52c418e58a822b61f6bd9674f5895740ad306688c35a41a230cb10688c351d675754d0e527a059ce53454d5a48aa2213d5a45649eac660c535670a6b025655b4e48f0c295d51c306b1806b59d7751d5d50403c9aa68ad22ce195312b3a8eaea9a09b58c5642ce3154d21a688fb5a51114d14d2c42ceae977306aca72c982faa09fa1ca04d98968cb505e96a31672a829e85893d13d2d4a69fab48a6856cc34f5390d528e5cc09917abdb560b56a5470b517a302ceab69eaba83b3e05ab46b483548a98162462c7e8d5272ca97157405092226413ac28d588f1029e9352d4d557436a1ba3526a8c56ad5d27a9cab206a8fd51d2915d5349c84d46ac2d5293542441663449a9aacfa9aae86d4d59aa1c167c628dd535395641aa3f5692726c4b18b1b2a26a5c409d1ba6a96a4d5595753d1e405ab02acac6115292c190d18b21a9e860d4d292bc8a68fd3ed69033ec0b2aa38838fd1aac481471bc912d224cd519f2d283ab21611d65b8489aa1a67eaceae92a13d58c39441c6aa7a29a8a89e9fab48a6a7227a4d46283acd5ab262d4d0790ea21651c628da0912645a8d623cd50c0a9a28e9e9fa0911aa315594e55d2c57f)
(br 131
(br 165
(k 9 13 0x29a5055d1355dc3129eace0954743958b26a5c85b4ae98b5ed8115a6c4bd95d2b65a89a816a72ada5646c55d2757717b0e55dd47061d3d2ba5346eb4a272628a693d27272acebe81791ad8b5745ec5ecc6aa233a6255d5b40a08d6b69ca33a1224a97919931635ababb85e57b11d1692babeaeea38a895d0b531a5a45357b5b42da575415dc2a2b498d05aa7a35b16b39aa0dd9ab5dd8d1392ba5a89e85e4d5aba9ab1623a2ba4e43949cad2be89a93d62cb918b2ce0b196a2755d2726297958426a728598b918a2844d5792b21224a8ad9bf35631a564c197b1cc3066256d2b2e189e85e53527adf9ab62c6b574d55fc4f4282c4a9a4d4ac8c482f8c49591ac3fb7eae98313d26a2ba4d416aaea3acc97209d0505672b2574e5264264a489e97928e21cb909328e4796a6981ec4e49d11e5a98a29a314564ae84ea9a729a2be89e81ac3c8da0a3983504b49791e42824c9692925e46b2d406b1edc30c18d6c5922ae824c458a097926c3444711e588c69592545e4b49770675492f259d8d5b4505591ace53559f)
(br 158
(k 8 11 0x17a2ba14e5044c9fa4a856d5d4d4574575632d616361c61ca396708f5a5415f4e515b292172312585295a41674a55b4e418959ca3a522ceb0aba5a9a62ce5ac6255d2c63f45a85a49c96a2757d09c97a14d2d24d4bf8b72855d254fd0b3aba58c284b38624a167cbfab633e5ecbf8508b311eaea8e5aa52023c9328e5996a16a2a428ed798f2ce4a9fab09860504992d58d0b93f40d62649d0bda8e09d4a4792da6554933ec19954a430a59b123596a126254b3142949891727eaba13205ec6b61cb39322e4fd54409b2cd5d0b912aa08255413f451c4998f0a11e4284b10dd94226c22c499612cc62d8f1acb55a4d5)
(k 9 15 0x316a68a09292627e86a8fd5a434431a68a9a1327eaa217367c4edaf2622b6584c59310c52c24c4c586a9669daee2521aaa49315fc4742d2624c51296759f35ea3aba061d6d504e51291ab0d511e72a827e806ab3eb6a8272851d2929a31e0d526d9f504fd5a49a8252a684db06b182d49a84d59f23d2956cb0a725885a54127254416a6157932aa38618b94c5692a22a209511e354b0ad2bea822b6584be8b0a829c9fa2820b91aaa0ad216932a172a09aa58551474316c48a08c33f40a08d66a9fa05891ebe9ca315690628d15842645a4468f26aaa20b13946287291e16d315294e54d09494d67c16a498b4afe0948d61fd3b1832520e62d2358933554104c9aa2740bd1ac3f9223f529535bf0b9129534a88ca86ab3e2e54156c2c23544e85a9728e8bb9835040bd244d51fa2d52951c950e09694a4b089c9ba0c5214be8c1ac28e82e4950b3059a5223c6b1720532e4478fe5a9fa25230631694a9a5440b960dbf0b956d410c196d4a4a08b0a3a05aa52504735dd4735479575671691391622f613a358dd02454170cbd9aaae82746a8244c54a55d09d5442d294a72a6ace2d253470c6d4355295ed5d51c10aa09391391aaa69350504950dd14d2826a8a09393946b59c3541326a93a28272a8eaeb3e1353941aaa6894a8e0c51baa68f24d44a49884a4be93a1226aa9a4d495574394ca9352b6252374729351cd395fd59)))
(br 179
(br 191
(k 9 15 0xae9aa2c69c9c3564159575c35340ad1ca948c68b51ba4e9a51aac4870d5d22a0e1aba5ecb4a7a6a85ecbeb762bab1a72ac8ae92927a0c54c49493d4444f45742ba5a97b4f46b3545f41ca2d46aafa9e9154e54b18d0d12c452c6b14b34c52c34c6358958c3f45751562c9d01ace55a412ab49793f4ae8b49890fd575154341fa5a495062ccdaf65a55d1694e4c505a4c32545d86454b18b5a49c8d672a5216607912ab498d24c2d2728fd05a52962c35abd9cf5655d0c6a769c8d66aa9adf8b18b1b2a1392d4c4ac25a43541a2b1a7a5745ac5f55d4e5590a71f6122276bc8314e53ed690d12f25f4635294e4564ca9bd2c20c50c57059b564d79317842442b2c490adeb861fa6943c8c4962b1871cd53163162b2e1922139354649fae7abaa6b06068a7ab48948d527aae8cf86ab1a5a4bda9614d2ba94a720c31aa508d10c32545f43152919f3543f4952cc2f6a599f0cfad2574a59aa15d5345ed3d3f427a9494d2ba9c8d62b8624b8a2215d4c54d2b21154445a4bd95d35430c948d53f53d70c1fa4556915d262a583f5631634544a4868635635f55d53430c689291695f4624ae8fd3553d15914d30a575294e48f56c34a664c09b104c56d3957952c4f41c34a54d1c32f66a89eb626887e87e8e51aab691d070d6d3954d5e5690d50fd30c5386a96614d192458b90215b322ca70d51e6598f22c42b2688b91a62c24c8cf83f354324d28b92fa7e8d61bb64ca597b17b80c39e5edb51cf302b0b663c622c61b3e478d78d29996ec6d410a5dd111623f59b67c67ce38bb8f30b53325a4d56ed4b11d0e510a3547ea1a0fd66ccaa52bd8e60d52fa112cca3a60416a8894d0b311e29a5e48b3555903f4a698622c8f2c40bd2144c8599aa3765e51117d1aaa6ab22f25f4c49810896651d2542647e8ad08a8e54445f4fd0d3354530698c34447e97d0d33548f1adc357547)
(br 199
(k 8 14 0x29c32a3aca7126868689aaa68b08435692c258d4d10d1aaa8b060d14346a8435111fa3556951c948d53265841aa2f286b26a88b08c510e355635341667e8434fd1aab487eaa2a081fa538c32745c82ccd514e2e42f26a9614541b55b4d52faa68f29c86354d2c24e42522e46aac66043f4b08b91aaa8b9e9e89e94d2824e414d73d11272dfa963d85b46b29a1111aac5b626345842ecd53f4354b0a72b5814d28ebcb86b48499470b31724c84548e93d2744f4b921a53aa214b27a5395b4e4f30949150991867ea9a1833f4b0a8222229a728a69792c28aa962965844a47985b529444b0a8e1471aa2b6699faa081acbd0a71ca62814711ce55f4b09860e52b42c43c9aa688359a6a6ad22c22c64c50d1e60e530c5c85c98a88827ae787930c5c9fa0f20f217ac89472445e4a09fa6aaa207998d5f45b52953415b354619611e4589fa36a29abe9614542c2d885f46a9b52c2ddb0e5ad3d4e48f)
(br 223
(br 121
(k 8 15 0xb496a34c2b42ba949692cc9c9aa29c21a27a5a82f4a6a822d4539fab485a54d4544a4bc96907e9724656b06f4444ec9e96912927a4ec8cb1ac4818e31286ad23486546296e2352918b4654d5749508aaba2baa384a55d4f4a881faa093d5a432a355415443f44e8a096a5098e166434c91ba3144ecbb9aaaeb3a06aa76ae89eaa2b5829c2545295231569062a1a31c6aaa21691a653a2a18e3242f6599aa17b2d25988f31409216925246922628d329d5d534106638570b52e46e8c50d514d3148f0a698a53a723c80e624cb513222c8f062a524344e4b929cb1)
(br 181
(k 7 10 0x62d832b25ecd518b4f41894f430a4897b504d54ec13ac586298e3554d07eb6a2e418a888fd31c1222543c8b9504564c5a7a6aaa20daab24654d1892b29e831c9518b1aa9eaa28a8a6867d4d31a9d86284e94d5ed590418c514d23c790b92c4c7072ada4545b4d299f18d2755d6640dd16231c4f4bd5b54d5f539)
(br 91
(k 8 15 0x1691895443122e495162aea8e15d0f25082d2639063ec4592aa089485449d2bac4a7a0fd22a394a115a0c558c23d5d0d118ab496210a2946a8d10d111e3ecc51e42d20fea08d131c30e1ca65449b9eae86a872a1a10630cc754434461ad22f85ecc5aa23162b2bd8fd62cc6b2aae8c68fd58c34461ad207930ceb05122c8f034b12312a88316b498d2f63fa52274fb2554d0a8841af6a3818e5090a2954d04348ead2544322bd9c3116aea8e0831bc4283448312663a9a4a8ac856431a47a525aaba45431c5c8d55453d4444a4be822d2917218e418ae84e94d2fa728948d14f45c91e5883543f46aa525f4a117213a534c51e539)
(k 9 15 0xb3139222688d560c306ae9510c7252129574d55344f4a58654c190a4554d44431c5747e97b6641aa508a718a94a723c8534e513d282324306869295343129e98329a88aba3121594354d0c3172355115444a4504d517b18a6642964e94d4a4574e46b0beb3e272bd88893918631d5b0c760c1aaa085a45ec509695655d15d2f25a4fd5340c72148aa9a22a574455594f5110639ba1727e915015d5d15d67ca11066a8c54e47913d0e55341aaa6b3e2d24f42facfa9aa582d4aca7a0d55ec67cc1b9e1aa72a9a16a3545c86a8b94f4fd57413acf856589342634ccaf606a99931ab68be929332acaf61aa122948574c5172beb3e2ba7235b761694a4a885e5951875a541063ad265428edd858aba94a7a28e544c68ae9690d5504b11512d257456c505512cd3d6240e51ac8519128223472b9e079574b48265cf544c7068a962544c873c7b1e458922129394b48232ae95173c4292a1693941943f88d254142ae8d2aa22d2284e51ad4b2b403c9aa598b12644584a986186539faa687e8b50c531c5748a8fd66431260ca0aba534aca5230a394be85a9aa31c698cc8ae94d5ec534c6b3e31a9e830ebea7aa58d61aa2d48a8a698a564790931a24c424c664be9d6ae83f446afa6187e8b90d54f45645e9ca35962dda720d54a416a6955d272544574638c30b5345cf624698574a8b1a2a24e45a86a86ab1a2155d564316688a139462cb498d3154d1aa2d42ba728d523ac48c68c6902bea963584289e94b23a5a91504e9a228e4f4a596a6a8f218929ae78a39510b517231d3d0a598631c42a9a2a85748ab9e10d24c85564954448f))))
(k 9 16 0xad9faa083947e91e31d4d58c5ac35472a820b0ad67e8b74f42746aa9a08f08f6ecfd1315acc96253b32a58c988988f34a4bca9a302444b08f31811e6355894f41955846ab121aa5347e8f34a54160c11e7e8f31c317b3cc7ea8231235408f6ecfd1e694a7a2d62dc704b186ed87654c71e61bb3f4c689db865ec78d6323d4d56c0a13f45a96e3066388f0184b720c47b2670d4757406ab12c186a8d665419560cfd1e460ca391ee7850888865547584262868d52c2a692a32a444a686554729ab08f25b8a694107d88f2c6a693160c23c63a8ec985845cb8656c63870cd560cc09315ad51008b2c53b08b58d5d0dd5442fa9d9635358306a8c55748a93d2ec2c6ae94d3022baccab69c82ba6aa7a15d2f65a4d55340795ccd285f4576ed5d2f2505390355594e4a6b260d529a9c80f2695392821ba70d3d3555d5ac13d23c4f44557930e9c8f352c0e51fa4e48f30c11eb191517d4e4b49a210d25235569272bca9ae98282565396642ba5b49ea2229a4f5390b52827ea520fd07ea7a34a4654d57431a88a9616a664c38c34e59b0ae995282c289cb02f791e09d9416244e5995756b0d79bb574b485acae97b4e4574caa82cc85a94d282949e6ad81ac8b1110b52827e8624d50d344470c5c9293f55d14c1793956902c49135472aba17d3451505e4b5186505691790b15355d3f43626ed6903954d5e54b0d518e43445999035b32dd8434c31b322dcf5751123c14d5e41aa324fd5056922a0c71cc2544996609531c83012a508e623dc30c497773dbb14c166325892fa2f232459b6664c8b574f351d9f))))
(k 9 17 0x478bb83f4d54757f0fd0fd0ce3cc3024d96ee1810d64c9b17c4998e33e47b5e29a6bcbf81aa3f4bba525357f60c252bf86191e2e423c4a4bbafe6a83552929a05aa52bc94d23cf367cb106a8dd21abd82ddc714e10d68c435bb23d4d0d51111a32faa68798da9992fad1b0647b3e2f63ac1b4714be86297b33ea68f2094a9a628dd14d2fa8692a7984a84a8d14345ca220f26446e89484eb3e368358d30f20f24797b09b1ba3449b16ea697922c7909b2542046b70c9109b1791e45e45f48f1acb53557f56460456c4a486af61aa434dd95b67cd7a2208f67c0bd6fc8f14ebd9e6302302c1ac22c206a93ace8b34a43550d5fd3d57457423aae9aa29a688888f31fa3558f1c7062a223f41bcd55fc23cf367c161535150d50d518a5e498afec182ba534f30d51867e91e06152930cfd05e4a6a5229a8a93629a524ae91e6aafecf96206a9cac897311529a2f61a272a1a888798534f32b64448f67c129534e50e517d45422261a1ad1819933a59a526a85990d4445f40b1704e54a418a324688851e430c954354d5757f5645ec216c49fa0e504790d394d15ecc3a9a07eb7619d3765a88b3cc8f67cb08354354fd23c79b1e02d43c8d6689aa3cc2b216a345c30b50f2be9aa1aa3f5296749884a87e8b72c2618d14357f4f569017a4db86ae85f49b18e5b88f0a68fd1aa23d9363c23c5b8869792da88ab2a8814a2fa728d61863445e92a4787287291e2557f01ca535591995b57b1bb61c0b55851d27ac786282f2aea527291567c8f0ae8c52f2b08b485a54d2ba72a1a1791a27282b4458d13955d27a94afe888b481a25e54d16abd9871592f25359f16963c8f189169534ae9791691693225f4cc9895751d09497d5757716917d252ae8b5086aba8aab2bf9aa0435793146e8d55449e8b522a0c4962b697718129acf85f5590b55dc22cb10beab25dc955fd5d3cd4b))))
(br 191
(br 55
(br 171
(k 9 16 0x26c67cbb96a09b2eead8d89872ba1aacf97751cb30ad1fa1a6478a3ac26180736ed770bd3ac9d1a65385f52906cc1ba53ac6dfafa9c9310285073142cc618bb67c0bb355b52525f56353413929a34ca7176df894ab69d83acc509b34c23aad86a91d386a38ddaee0d551d9f2cc16d3948aa2209cb0e2dabcafa4a4fd30d4b1633461a3684ae9796ece184d8b709b18634c9313a5f44a5353146e91504e8d32dd0d29c68c6a9c306196e355670d521a4dcbeb765db7e15d2ec2baa69aa2d419f6d55d4e50b0d50d52527291511510d22a4c96e30c264b50cfaba1662dc10a3555d275bd12966411e5b9ca62a8eac8f22ba4c421a186dfa761b52fa4a5bf58d4d09b09b2eead83559f2eea388a91d09d2c228e949fa1c311e4595a6184757d21a1aa4345988f56c1aa8ea8e698252ddaee1612fa534790c5274eb29d4b0d3026a6a937364b31a62d49303149d5349a84ea2a34c8694e0d50d50b31aa72a52ae85b86c8e53150d15d455470274d51b234cb316a85ab24a84ed4721609caf23ec5244caba6a8355391ca2728a9a24e8a902764c4aeace4589b56c1ca4544e8d5565472dc1364e93709b1fc454b08574e51fa94a8e11527658c5b93a1fd5b30c4d43f56109b1666a885a1a698868fd0dd21a2d475b0e02d47359dbf58c434d329c2f2598d51371324a45742925357922c61cbcafa3ecd526cbb2c40caaeebea724c461c9b9291aaa68bca1a276034d395f5772b2df8654fd1612d55b4d42ec2b25a93a17d4ed87454e9)
(br 163
(k 8 12 0xb086a90d36434c30e5e49512923a5a9867e8434ccada564e517a2c45bb56166a58564b7186e1872a524355927a30a3154b1fc13a628b716734c2dc7e9861365649e9b2598d318633b9e05f4c34754b05aac24346aa7ac388e9493547996a0d523c3144c9e64e823a3c9aa6c80b522c8f4444a48e9fa618568fd09e9362cc5e8b1354d367d5d1371aa2cea69590b316d4f45b54d0c35654b05b8f32b24e94d0ce14e30c5b84d86c96633b9e27ac382d416c9d2cc1666a9a6cfaba8a822c3996e15a2dc868e930c1662ddbb3660a91aa364b316ed581aa728d92cc61b863386a87284a486a9a5b8fd16d3553d10d1611aa5a9d2c383549b96a14d43429a4747930e6a9b21162b24f4a49aa2ce889ca10d17d0e5685293f422cd485aace888869d2618598bd16a2ce292bc8b5354d367d69)
(k 9 16 0x498aeb063389e84ed5b29a948ad9aa0fd2c4ac8c196b4f5630c1ac60b756caca520caab69a93d2f2b0a7212614d2c6bc96629d4b6dc13a1772c64ea9662858cae98a5b83a4b51622f458c5e458cbb96aa593a698fe2d22bab58624d50598c562c16a4d8c59666aabaa58a5b5609d26c16326cd52f23a4d303148b2c47496eadb0e17d5a43955903f98730c434d318717d4c494b7e2624a4a752c3f430e6198b3941aa58459b0e3ec5392ad284a98305f5bf61ccab1a728624c31761bf6ed870c49612524a8bb654fd58c336c397916b2f234418b6450d29d7b1870a7176caac68a8186c585dac63f861864494b7ec58bb1bf58d8702746c8d52cc5da1616634d5b67d5d058d0d1aa1b22c64edbf3ecbcb6e15d42d9f0b696325207329c618bb4341a6c59631766ab7e1662ed0b61d695343943543946aa9a585870d56c416a5a5b705f4c5b7ea69b361c186c2b62181364604dc9facaac605996aac95b17614d61d690c596161c5659558d151871b718d2da624c0b0edfa9618b2c630c5d8fe18b364c4b0e1321aac5b3eaea7a16361c70c70cd9b3e2c65dcacb7e60c9d15d5842d47e841c9e96a187274c56140d63f8d1176314e54a461c29adb845ab661cb30ad2b66982bad995b67cc39632ecd54e5670acac609d1ca58d5929a9c83562dc629b22d55909d1ca2b2b1a7a0a76fc5daceae80b5655634f41662ec2cc619cab49395345a49cab2db85a89315914d5a5831390a6ad2574c50b51692ba7286e8589e89e8fb2f2ac94d06aab21aa3f53d162ae9762223a4c367d37)))
(br 63
(br 105
(k 8 14 0x1ca454574b59794d414d3f54720e13526c86aaecf841d5d2722d48894d272be82dc9caba9b84449cafa2224e53726c2645b4aea725c9ca0a755c9aa1a455590b1b162ba56cb91af5845f5471591692726196317b654366cf82859f564c5963575374f41725856927215a9a90d14729a58c32a9a93155c05f4b5655bb2f2ab96b29a9c9fa16951d153a45844d4b0aae2da5645f59f2c262c5f4b08ccaae61b4613a35656cb90b097d2ee4355b55c23abe96151d5d0b507e95b2e53521a4557952c2749c8a5969107574585392d432a02dd8b6255d4dc5a45aac29e855cae94b2e5310ad9072ba264b54e4fd0ae81faaea7a535952550d14d0bca9aab93d1795a414d30cad1775f44f44c9729c8a688927a14d27a478a6b7ec589c94727a83aba728574b118b2d42c24e4b523c5d8428b116128e748a395d13b2c64c98b29cb745567)
(k 9 13 0x58c9c8a58a586b27420e3d8fd1e441c41cb388b2541075749c93a3597a6c84ed5729a51c2ae4e89aa0eac81fa4556d29a4d5790b196a1071e6bb93aaea966482727589d534a38534b193522abc856869d772c66c8b18839364e8eb5754b0d916a2721473cc8896a0c6935205613648b13915d2725a8d91e44344d44a43ad4d26a79aba1952baa39114541e45349a95d0e635a724eab2628b496316959c534868728a713731650a7a14e2e5671e427426aae96922a4a822ca708eaba2d48a92ab385a9d26484554d16a29a454b514d3649c8f21d64aaba2ba55d152724e88b07da6e51d632ae5a455d5d2d615d276a39573edbb3955908aa721631ca398c69692ba75a9a1794ecaeab60eb0e6ae8e1ad2a3ace6296e252264868b90949363ece91620e55e40b096ab1b2a5753d04c8fb58c728315634a54d09e9724a53959c5742ba4e55966413659cb51320991e4a715d1627dac611115d4e55927a2c4e54dcbb02bac62c63953909c93d52cfd31a4e4a59690d2ac65a4e553429a52d290dd34a9eabadf8b483155d5342d26346e9fa9e87495d29a17d29abc9633f54b15d27a2ba615294e55b09aac65a4604729690b54e55913d1590b396a6253d4e55d15d2722b237eb48dfaba72a9a9b88688a8d90a6b8223a5e9faa58448564b75342746c86e96a45472a222ce52c9e9faae89490d11e0c52045c88f0b511e11e62916d5845462a223a43a4fd66421a568cf93d3f45dd113956951c167275bd0ae94d2ce4eafa664314b08dd04d96a29c5c84493aa58a685ba6a2fa8a84789b17272ab23c86346ea9a5840b395aae979274cca9622a1352d4534e52dd592542e415d564e523c5384d472915116478a72dc27414cb3991394ad0bc95d5f4b09293f4b112911e1ba30a4a49a9facc83f49b22a5343f48f58ce955cc3))
(k 9 15 0x15d2c606249d57469966a685a84f4a6b4269ab630c316b5818b30cd32c63ad7d52c5a45749c9690b1394c31d60c334c18a5b9d64986982c4911fa458634c51867594ea685a4b733e70c61858d7d1632d24e5a134d5b61c5742b2b19a213d2b24e8e530c30c5753d2b2698b195929a574698b1986cfa6e0285592447e830cfd6cd5d1150d097d5b4ac9caa582f49b14d2fa564e55a429ab495d0c0aba2c22d46a8698b51127ead29e81612fa9e9152d5693a472c574be9a616d5ec3a4b50c096d23a5e9fa61a96c383c8574d53ec0f2ae8394b15a48b13d22a22a574c509d2d22d4d561c13aae96922a3947485a9fa1113945a84a4a6ad2574fd22cc30b51161fa3a4c315d0a5ada4ecd51692babeb0e69b3ea384e88b11d2fa6983d6a39162fa4749a9a6cf8a704e98a758564574a4a3abe83f51d1594556130c30c698599aa0c529c6990a5843446a8d30b529a868c51aa5f4b367c538eb05511261a960b53948a822cb31726a81aab68688c3534e522ad085f4e52ba4348a93214e0d12ba9c93a1974e42f2be95d454b50499472dce5315591e44ec0a72f45b90a252c6a9a58435428e399a631a5f4cc931072a524749ab0261824cc318a75a9606a93aae8b5030c51cbe96e3554918aae85b8c3534e517917d1a3584c5455592542c60f2292be93a6a85244e53b0e64e8a934458c3994915d2b61352d4aeab26285a856563394d12dc14d139454eb314a713515926e2b2bea2a09ca6a4e89916a7e82b6be9160ce498be95951ce530cb108b0b345426a8a96a22a17d28e8a96a6289a87e91661817d2c29a9862645a9fa434d33a557)))
(br 199
(br 71
(k 9 15 0x62d3d163474b507596359ca3b0e22a474a5aae0a5ace4582721fcc3a9ab3859d3955ceb3141528684e589454474454b49394f4b50871392c44e4ab94752c5b4b18b396d4e53d3940b1b0e67cfd59c2b6b194b55c5a4aba8e17d504fd1d2499835456326e2c630e67cfd59c5ed4717d16d64458d671d252d5727451c9c8e9083ac656c33e61d6951d3d024ca3ace279872aea596a6a8a69352a229a31241ca3afa458ab94711d52cb514b13967c52c2725aaceb1855d4b26c9d314b3023aa594eab8435510953f56707eace45847412a88a1ab393507f4f458c2c53527a9c8296bc85456127a5c92a4d4fd15b14b55ca3a2a4e8296bea9a27a544fd15114b62462d693129e85ca620ad6254129a7e96b05e54d2b4a3a221852da3c97d4e56709c98a6245b44c4315391e4b955c02c4ad1fd695345a4b3a721392c5574dce502fa7ea822fa9e93556c15b5a45f4b0ac6a081fcb907f62cc59fa4449c9874f4197504fd474b0a96b384f55b4dc4f48e82fa989fa2c29e8c3a3ab4874a2aa381075f4fd0b198a8aa7223a5b53117d2c29aaae5a9860a6ac67e93509c9fa43430c5aa6aab8ad9574dc4554717d16955c4a4b091d072a9a6148691d55c9ab0262cb1a9631667c186c399f56c2c2c38e516a1612d4598ad13c24d9f58c67c16ac0a9661c0fd5a56130d470b49615ec67d5b4dd3d10713d22acf89eada33e0e54f48a8fd52ca8b160fd17a434a691556c3590e1692725a84f49501fd8b4f49c96a7e90d0b91512ae4e44e54b2b4e530c20e2fa61d9d2c29e85f5b10e9ab6c3a721a229c29cb0986a68868b51073942525f4b51952d25e8b314e7e9615056359cd3)
(k 8 12 0x15116a4e42ce58d3d0f32542d54b4748693507b4f4b93642f2ab84a48b07e915264534a5a3a3dace64855d7915129a52cab81eceb2c69cace6289e9510ce2ee2a21acb18a684345c9323155129c7b59c2c6538fb3f45c8ad21c262cc94d14d26ab19513a458aae5d8504b396b16b16aab8be28e58ca58a58cf8e92964757955c9b1670fd2964f43f44447eb161724cace2985894b3cca734c07b56d3914d5a45ccbdaa22a2296395111d229a9c84f4b91c35456b1410fd29d1129a58429cb09faa5872ad238652c888e9434b093773d5104e9632d44dc5c9ca315391ed6716951c1356449b06e8a718a9c91d59c314b397952c1954d48a9d252c59c9d5842c430a9885882f9672d5393f42e2584a89d229ca5a6a16752d1d2e44d53755cc3))
(br 105
(k 9 13 0x2faa08a6ad212956ca685a58b04ea52ad8fd57426cc68654b596a2e4932fab1a7a09326ab681ad6d2b67285e45cada58cfd026cbc932524b516612656cb95754b04d49308696685aba0bd5349a9ca16d57461cb916a5e5bf15a498c29792fa1caacb2e0e523a3558926a3324357156d4b0a69353f4e955c3f48a80c0a0ed2ad29489485a8e55f46755d17d4557b0c4abac3a7a22a05aaba3328ab825e57b016a4593672aaeac8b893d22a7991d29a2fa83af623aab8ac9691575e4cc915072aae4557d26c0a6b0a7e8a6959395291575f4c352d470a094d3f42d56914d4543465241a2be8a15343127eababd839441d5d0994558156c2e25a5b10aeae25a59d2fab1a7a0be97958ce50d11861e65aad20868bd6fd572c6aeab29b84a462c62cf31aa28261d075a4b196a264df96b189366d88c58c5a52889072d42cc638282b497a488b9083a525a9aa079911275a14355d04395d15d31a2baa5a7a4c5071471292faa5a22262ab85a49506b52c31a859472cc2525e54b2625ea9a7285f430ca115a2cd4105e8b3535570b514d2e25f4312535bf1ad8717d252bc85c53d059b1272a82a581869e85a8b1986949412b4354caa8221cbd17230c4f46352905e90b5058b2d4a15a42b40b54dd4129a358b30b90c315a2cda11310d55049956c5044f4a097d2d44c49e966141254ad42c2645e8c3276a3aba7e8548a11471112b262452ca39593a4b5a7a5a8b345567)
(br 99
(k 9 14 0x5a44d5970bea6a5349311d0fd4d430a5e4c54e44d4a684e4c51aa2e25e4b697d3f48e926c38f214d2f27e8628c297d4d47ea72b18a693527215d6845c9492c42d4a49d232257468cbc95d1fc21a474a6b022725356d2baada964e8ad84f48e96a27a8a9262d257433aae8fd5049c8ad84f4b527249b0e3c85a93d14d574a08c329a5744f4a0b7e3f90b1d308e89620dbf56cfd14d06155b624a697d05ab0a3f9fa1592e53d4e5630c4aba13212965488aba2b68aa9a0fd2e452caeb129e82cd63009649b7e79abaa089e8418c31fc314289891721862d53d56c3148a9269c93ab38a687eab615b3cc282bd9faae87e95d55c9c83a50d2725742b6ae8ca97d1a532ac4a827eac60312a0af24f56329a7e8aba2a2ce56cac8c293d58d390f32ae2ce58cada72ae93a9b8b88c08b35745342cd5711d186ddad210d1aa4f56929a1aa0f3444b55742d4504618b55b48e9fa3c813625261a967e85b4b112a3a4b385aab217d2ce2d5894f51505982c4378bd20c2fa59d593144b3cc0b524c4b13616a434c34455d27547)
(br 97
(k 9 14 0x7eace1fa2c456aae1fa4e42c456aae458bc8508bd26eac94b05b54b2b2aba6a4f44e40d2a69190d28a14351120e4a8ac895296628ab9074d55d0b382e56758cab92a17155d353f4434ad89ca6e8a93a27219762d412b617d2ba4c85751114b2ba7eb169e8574ad9fa8e88e9351392924d48aa72474a49356fc2728a91d26acbafa1494d52955c24cad91d26a5745ac2d2a095d2fab18574c09694a55b4f457415b3f5632baa08ada7216965cae9392b69eace16d1951022f57d4e4ae91d26aaba0e0b3aba8e88a8575413f57d0b498941c2ceaea2215d2ae839fa94a8e2ba0dea0eae88393958d3d13d272575154dcb51692b65e45f4a6ada1494a44e44e4a4b122e57d2c417d615395645742b6c495d504296575894f4574b484a4bc95ade80d61fdbf2b656b12a68574b904e8ad5f41e48c972d08ac94d1891975f56d3153959c252a696d0ad95d2ae9489eada7e8ac96d4454717b2b655c56cb38adaf655c5f4ae96a1632c430aaeab23025ecbea7a3fa720d6565114dce5)
(k 9 14 0x3c93220e688bd0b4a9a0b595d42d5731251c51d075f42ae5893d20e222869a229a2b67e89a85349cab28594b095162adaae2d216d2f2acaaea38ab94741cd522c52c314888a09aaae84995b4542b6a09fa13d22cad8934e429a162a49393948a89b1265742ba9ca164d57d314b6a725249a86654916d4e50b12627623245ab66aaae28259cc4a82525632b255c1353157d4e4c18628d124d070a693555c7e8534d1454534b18a0ab29c855c930f3272ad86aa16aea6e0ac979534a0a960e61e66289d8a58b155cbe9410791b4d55741893548caba3451551c9d04e56d16d15a4354d27a729152a441cab89caba4748a862c9cace2722c688a6e9e85b45f53552c23aa5865d7d4e56716d2ba2ba22a4749a95d15c85afa56d57013aaca2abea8e26a9b98a16b2d29e85b49352c296ae93d0932b6a093959c2d2a491d2b22b24d49c8f2135454e955c2ceae95b2ae2ae575590c493513d634dc1072929e91d5a45b4ab9694542e4474791831595ec22c4eb1261d3d57547354b5))))))))))))
(vacT 112)))
(vacT 115))))
(vacT 145)),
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
(brp 99
(vacF 99)
(brp 95
(up
(br 155
(br 117
(br 183
(k 9 15 0x3341f22f4529a2b48ed0d19863e59535258c6042c2628fd2f6ca8ce84e9751cacaa6aab81865b8ca9a357d3d0d90c31e61933647297a628424f332ac4a4a18b0ba91e3a45eb4661862c605a330c62cc09932f4d90628bd36427437a4e98a14a604bd424c90b53466ea6aac85e84c9810ce8c09fa4ca6a6485c4dd05bae26485e85e82649d17a2b4c5325354240fe21ca505099a1ad644b49b25e8b184e821d933225e8cd564c94940a33f56516527a09914631ace1466297a14a14a2f44ca2a7c8b398b31232ab28c504c91e315253ccd10655c35ec195294654bd4f433a2f2b89926545e873d95595150c50568bd6442f48d3942b4c90568e9654dd4d58b09e8b71728a8e55943742f4674873953562cbe83989a97d6e44d432474a2a495716041653a4bd0439ca9ab2a08d19d3945e8dd4d419acaa4a11e2845b85babe2bd3d565a330c6241bc284876ac5d42e4618ad4d4c48af9894f58b0c9064b169a97d4243141529e8478c5494d109937423c24a4790230ccd654ed544316325350c5a7a3f5692ca09b334c483643648d62cb0a6a0912f4fd58c2fa2fac9ac63721ba334f30d2b2226a5f5932ea5eab21672f268868dcd2ea668b39baca81fa324ed5d43b41a2da9fa1ca17a7e8ed764374568ed19a3f5755941d466ce519517a52a7a32a17a6c8294fd1da2f4c915914a244dd4d58b54541)
(k 9 16 0x26a3f6a0b161792ea648e50c54244c9251fa5e8ed18c3f4314631bc27a3163157d2f2a8986d381da5283659d2f29a83246b3f5630c526aacaee63c24a594a69922dc18b544ba8929095a4c91ac2ea29a62884aa25e8a08c49513b4dd18c31418a5d5a713d0e7a9a4f48d0e56458b544c359c63c5c490b1664c5c4358e188d62cc9aa23863f4062b6a929e618d935a40c62fa6558b6dc30c69418d7d235a758d4f02b24255f3269c83f58b326b486487e93d22c326604bd19d3746498b26d630dc37458c6145296532ac5ace58dcf2be39e58d3530c670bd0bcab29293513563c674c2892ad229a3f57964c5e5a355c06046299573d8b595510fd3120f31929294d64d69072ad239ed1842569084b02e7b16af829ac5a7210962d691810ed2121da654ed212504ca91a1922dc73322e7b1666d5159c454a093527a1514549a93d604324fd02f49aaface8ca959312c285a4be97a0ad186be969654afb1612518ab29592724f57f1890c9604282564e50bd1866eafad391ab18fedf8163564a8a4a1692a231a9e5e8a89493b42be5a81bd7b504798ed3740af86e29a504215252124b8c65e9b22be1633f4a888a94d57c872f664815929eb48bdaa29297a0568a930acaaa2524ed0b19772f6a09251512c67699a05f563544baa82424798318594a90a6b165d55f2a23584298a769ba14126431418a518991344f5810a6925604b70bd977504bc85ecb0aa23152518cbd3642c62a221d753b42c629ebaa827e94d07eaee5ec1fa43ac62f6a8a4a648fed58a88b39571392a24f459cbc90e1514949958c59c4795116711e438b294d24a4cb2a688528ad03194a2be534a88fe21d6718a6e8a499a066ae22885d4bd96764d4d08a93a2ae59cbda9a2ea544ed17b14f2a2505633f4990ac95764caf9670545252ead39930a88fe57dab58c87324bb))
(br 172
(k 9 17 0x14e344af5449ca7a2d43446a9b219a21a24a3749eade24a4f412168cc593d5bc9b57c294b294d0b794f23c24451ace92aa216f2a292866a9a629a20af92e5dcab85e55753c32666d5726c9309a90919ac589a95119a4249b5bcd53cc2d46082ca9c98d3025bd6315731a5bc59cb7aa21995a457c628af8b54d56316f18a374594b797aa8b5a24a43581364c305a9aa26a169302928b51869e9b25c833a6955f2a2314bd0c31562f53505ea6a8682be5a8da2745a4ab9510b55bcbd027c55b3a2d48d4d431a5e416a2dd8d5bcaba6a869aa375090af8c51b2928928d58c5654c98c51068588516e29ac6916193494c10559952e22fed58d59935bd254256905a92557c62ac615f494a696555c1869e9650abb0292aa2669d20c35f465417ace9952fa92ad217ab18b48af2120b7ad2928b7a125e8316478c59465dc7f2de61855cb79632ee928d11bf0cab16b797730c356b485eade5d5092dda506a97605a46cb3a645ab1752fad1a4ab786190929e18a169214af1720b72d25e8ab3342feb49a32ea58cb7986928feaf85056529a0d19d228db716369d7d2ea18642462c63051986628928c0a122caa78928b294d62cd19863fb7e06c97ac582d2c5a824942f47f58c42415e4597a2955f6ac0c2ac653d932ce6a976346316a082ac5ea829e817ad6b221b20b7644c3675255bd510cd9a318662cdb9a75d4bb8af8c0aae2fe0c32dc30c8f10a3fac6df82f4c8a82494ca89295e1161b25582bc6316315e478ce98a316604d92f5090655bf386bf8c68b72826fc70c5198d6558b0ce9752ae2d48f0b735431a558a53a5a330d6f1091722bcbb4d4e5)
(br 132
(k 8 16 0x186bdac62a2151234c30a894f5c4a09792f455c5e4b797d544d54d42a25a4b09aa8a83141a157cd52e22f54f5a4354c497154525011e5c96f57d570b197b1a333a62d6f544a4a6a13558c5456f50430a62c5582759d3226155f1457d18c5788d0af96e2ce6748d494bab2aa882bd514e45ed412920beac6a095729216f57c2c65d46b16f2cd83545353542de18b18c6b2eaa882dc5188f04091e28c7f1572f623c2de319aa35aa20c555d255f455c33a5f4ba97b1fc58cbab06062c6930d910c0af655c618d96756f5453505bd7d58c3065f58b2de5d551504bd3940b997555cb79aa9a8d085c4649a22ce5bcd5545253cc2f6b1818915a5daa2304544d5484544aba9207298b5ed5116a9c811e54ac653c59d515057502757b1632d4544ba96f55cd50b195718a285750a798b5d4ca983544e54d4ed)
(br 167
(k 9 16 0x1ca1893a4b097105e4d51ba1ba5785d4beb16669faa083f4b91d216a1927e9ba0c35f4ba981394354c08c33653558c1820c1434434a7344f319529235607f62cc3534356bf9490c35355f0a09aa282528b93f4e50529fa39457c322bf98f332b2830c669b718addb1ab297731a624ca8c509757dab494a48245b307f394394c98c10a115a27dab334394609932954d1251ca1ca316e196330da13a5690748ed5842be6a8cd0c59860cd22cc960437e3355f0c93f42be6a866992bfac60a558c669dab2a4201467e94a16528c5599a30cdd0e19811fa3f9ca0cd3f4ed62c222b29692ea2ca13a7696915e1fa292b2969394d51b203265189d6dcf30b93b4d55e46b07f06543e49b25c5c8c3354669da0d38fe2bd6304bb0668d5f0af0c325c37e619a71fd8b3948f09284b89d19a769aa1562f4156b49aa728d92841692ea23c7f3943f4444654bd1867295e0a335425c689da09d624a49ba5287c8ed0c3394cd3142ec13525cfd13a6485e4b8a6a494d918112558c2e29a80ad6ec7f12e73ce55958b30c394374670634b196930ce51fc3f45e85d9323b46192e22a4949d2941867288a925604cd3a5510c505f4bcb2a5c51524aa886e8c49952fa5ca6a2fa2fa4543048aa9a364a4af23123cc334c4a9ab4b2668c182bc864aa24d45d423cbc8a76cc22aa896517d4d4ba97205d8a3304729755349a8bc9b51322d2629712eaa894a1712ea498bb14666ba606a94a7e8295bd5341ca2f55129a3cd690544f35f4bc9a3595bf63d57)
(k 8 14 0x2caa4826cabaa227a2ce929fa1652faa88a096a18b5944d9514e42fa2d53927a7e9aa076976b285da6a26a0be96518d512ecd53a45942a2a0a4a13d504d536411616e2ea9a9aaa08544d5494544ed08b0d52ec559a27286a8a89412724e8a90afb162fa5d4a0b4e5dc13555c16ec5aa23fb7e1b15442ca6558b5056f3943642347f0d924cb99892e28a96526a17134e5aaf6ab96f15f0e569c364548648654e562c7f6fc594930e516eb7aa21b762cbb9a705c9b249831a728d962d6f504e930c5947c8b78bd1f2b88ed16506ab2a594b0a4aab816f654e930c2f4d103f8fd4f4ed02e25e90a748bd840b06614ed495510b29d23167283b4618ce31a594d58febd8bd8d29951ca31a5ec6cacac58b8842a4ab3aa20ab0ab1fc458932f4594cc9ba3545cced3f54133563)))))
(br 171
(br 183
(br 154
(k 8 12 0x1cb2d65b4584b6af65cc1753959523a0afb2272ab204e8a5564e53023756d68c1d3425912c26e8e91b2294728fd68c424b083a4b919130284b46d38424e95c409d2da5a9da2125b4e504c5753e45e8c33746cb2abb80b93b43246aa12b683b5313b4ed4243b4c91ba4383651d2124dae6d396b04c4dd1ca438564b69aa3746c936c98b698123a1060f33546c8e60239166590e848654e5109302508c698a18d564e930c3747487494a3647e876b024db46e383a5a32620c51814c49d324654dd0c303949d30c564c08c0a1264815ad190e619ca47b3a043b2a619093a4274768c918698b220f919530c10e7c9952be6591e3245d8bd8322989c166cd199633a68cc96056d1a718166c6544799d1d22e5a3584eb)
(k 9 16 0xafb8e18a75823ab898171c36ebbaca9087e96d1a32ee3955f34e928bd8c53122122be92b222fa49486af2125212d38bd0629862945e9ca374798645c770c1a7494eb1e60b330c588c510e729a2b6ab223a3f4728d38d3aee76a6206240ed4246eabe59d952fadb9a780d7b0c88e51bab28ed05eb22274668dd5646951d0528dd3b432aba8c53956d68c3a4b68425950748619ca92ab2c88b6b0a0d11ca3749d0989da3946e9760ed5b43b50923a4db2615968d6b71c4745956d2e2655cd17d1953f4769321da628325794749b0ed37410e344bd1921ca76a121321a259cbc99513a8e9e60d2b966e5652e21fa37434a274c319d15a3f5794541a23659105c97a17276b9a92b2a2e20872f46eaca3b5090bd0d3a4ac88dd56421c3e46e51165429468ab239a6e462acab68605a53721811a2d29b9192bc8c098f5851d68c4941952ea84a2a3b45c5250f32126544247988f32ace8798b76a51d59c494654c0a2a09d3cecaa3ab08929950768e56548f1250c93b4fd13160406493a8eb6a1e611c4390268adacd8c297d2da32a0c51facaada595310d19bf30c3246ea120c9294619a28a818a7349d2f2ca9714957b3ad51))
(br 223
(br 106
(k 9 15 0x4243047e8a353c0b1909102af8a4a9a7693a2d626c7e9b2296272564b697a1495b4bd82745291aaca9a7298604e9795449a94631b265ac22d630e62e60913945a862946bd8b58fd1632d55f30c770e509c96a1792d49b58c0b4abe3cc9b6cc274768e558d090be98564cb9819c9b0e6d99634741ca41864cb58c651813a528bc9a23f46cb2663c9b53c571632d629e58c58c9b47417b544b98b9a72b18bc8c99ca58c8e84e9512c6234cd53413926a1da2355158cac9721513b51d264570c12a264456490874aa2525950609691cac99635345f4b68ca96d2be17926cb6aa230a5b53558c5445456d26aa79722da163614b396d54458cb68748fb5654d2926681a75e4b6aa23265cc3ba9276a3a319762dc42426a5c89a8e5425630bcac60fd0edb4e5290918d933465ad4f1a30b69fad386c8468fd2d4314a35ecc316d2b234ea890919b3462da0d15443cc84adac99a326cb5b8e1fa4243348491d5441da5457930aaf89c85daa24c866a9ab18f59931e60ac93a424c526a54430a909356449907289b64c5a5635354f15c1d23985e4b6b265346343f5952be5357b58c1cc17c7517b534c32dc93)
(k 9 15 0x15153c759da6581da359d6424dd0534af98624ce51d65b8a69952be2125ecacb4e109394798ed3341112cc4c9866e86e8668c65d82c65b4849593742725654d1592f4e530c6b19c162888524a89a2374669f2195222b684c9895449c875a9a76866cbdaa24e49a9e62b8a68a68848c32a226ccb179344ed0c31392b2b38c51e66e94e17615f1250c62a22b9368e84e9866886199a0573b411a7689d08d30c3181ac519fa2a44e936768b12122b9a2334eb0bb02f47f30ca48ad334e910919529a2f54f0a69622945b9d60ee09a8ea11a16712d7b534770849592cebd8ce3f82cebda9a2f61d45e8ce359867291e16a2745d89c8a893915ced0993ac798798ed3340fe618b71261394242e661a6aca8b98c2ac6af9ca1861622b8b28caa72768e50a8b66272545932e659cf334439405732d35272b6872858ceb1ca3a51523a1929aab22b20be9633f4769a29caf22f626230c64ada30ab3876853c454eb344748d964c3446c87e91524a75af6bc81a2bcafa5b42fab68748ed1f2bc96765563545a708eab24e42727e91d24abc83b5cd057cc91cac2861afa7e91d0ca96e1855643a4bcb2a4da4aa888e8929da034525272759fa47458c5a9da4c87691d57c2f29c85e4d1474669e6b28b282ed513a44e96d0ed0572eccb0c32da644e51b29ab325c88493103b479aca56509262bc86e8ed1cab68768dd1ca4754d0769963746ca6a0798bd20c4d9ba3642da769761ac1b232431b260b692618d932c6d38ee0dd0cd3a4c90668d164cf31ca199212395650d15e4ed15c374668689da364a753d0d))
(br 233
(br 73
(k 9 13 0x1ca3449c9351912f2169674cc9a24d453c669fa6a87e8e517915957c9ab6e664d79a74340fd644c489ab32db843b5e0d1685a72e42dab091d21a1a75e486876ac2c6834eb69860d15b5096443121fac6adae38344668b0986b68b69614744345d5a71a52ea2e56153d8f16d3122c22be4546c8e55653f179161595390e519913a528fd4d57768c54469d590b71612faa89354242da768dd4743747e88eaa22ddc718913547462559109262c88344849e62a276ada0811b2668b88c4ad25b50906689d15c6ca3ae39361393f4634d39610d95c5355dd9b11d19a71c7342da8e9a2395515f49a83f5a726ae39722e2336b68b6b4e2fa13169d7906a87f3cc4c4dd5b5db26c16d2e5390bb109645355dc5dc2a24249907eaee544f30e5534570544b4b721aa33472a9ac791e15159cbe84555129abc8312629a1332be8a8999212e6adad3a9ec9824a345516e435486a9a0e92e42e4990e95c43546950d534570a69aa3941722a272b7219aa69da4787e85f4fd0768dd1cadbabe9c83746ab0a9aaee2da26abb87689aa1a5394d1b92fa10d2faa686a91ec7a9ec986a8f917d11524aa894d26a0b95c4584a8afa5e54f3a429a6185b53917d2daa893542454525189066909172be96d5454f3945d45b48d13517d544989ca5e45d49a9512e4ed69d63)
(br 63
(k 8 12 0x3347487690929e29470caf81c4a569cc33943b418a61a9e186849ba2c64746688484699a7482f50929e10963c0860ea5344b0d6d3ac6619ca47830ca315f1115b463cba9852faa899a15929e7d9b206199a8a9353a41864248d2221865186193a6eac231e69da32e664c691312742126eada1354248e90e24a3b45383a4768e5424870e91da4db6609aa12748e51dab18ac8ed23a1ba3b4cca961da9aaee0dd3245e8e91ca18d374729da1ba79a9e868b095f17530a5f55113126a2ca4d53908716d66cbe85f49d6cc61963544cb018cbd09a93916d2faa890e769961512f4af9630bb9fa439867283b45e96526a4d82f49b334272bb95115f2a2be8bbaca212264768b54d4cb0fd087394c33a41fa618bd364b9)
(k 9 16 0x11d6255129a11d6254f0ed01babaaa24d5a753c9886a8be9652ea5c8a78a7979544234574742ca5d4b94c49905e54f35476a9ac795f092a9e4c45641727c8c94d5a70b297531aa785f4b0a6ad3932125634c897957d770e511a2e4151584b976c3320d52e472bf22e2354a691a2ba9e2722faaf864ae2bb823a5b5513b43544548e8ed5457908d19a5457d2ea4949a87693521c5f44d45449c90226a4e4873b49b1251513b4632e5db04c91e1dc2e49b2fa29a5c48d1350b919a768c90544b93b46e936438728668b910e768be94d3546353c1a23949d161272394ed1aa37b4eb18a683b5350d52faa6b6626a5e4434bea9a2b85351d19ad3ae62e2162be82b247498b325449911d1d6a69360e52a2758cd2ee2da3944d5772e48716d1a72a24d57d0eb15126ad389f9511592a25e5a726c991a721ab8bb615126ad38594ed03b49b545a726a5c872cccaca332ac8be83189b355512640ae14a76a1a17915c3184696926cd55354f64c046afa4e8a89792e51d29a29a212b2a1a1a713a4d8c91863e4d90a317630c84818628c4da9e4257d27426c0519361d84353cf3434dd09093642461830cb1909544668618cd5342124755126ab093a2da1fa545652f21654c4544bb146669720c4a3a13668c988a548484aca6350d3b4a7)))
(br 93
(k 9 14 0x3957d3ac21a439ba0b2a4a66875a3a07da6a7593a19a24a4d4fd15126aaf85449a8ae4c892869d512ca2ca14f69d514d4fd3a4b905349b0b94d4e91b28699215124a4d4eb1ca23a2921a758d5124a4d4eb03457b326758cd23c2a2a7874a6a5cafa29e5448e8335152e41352a2475951724c89a9512f2d9892af675ac27c82daa495133475866951474264524871961364c8b14e4a495121c5e56369cd78de688d9996758634baa926691e272272bc8ca859cb6a4adc95f2fab28be85edb33264d8d3a6aa89721a93025b57b32a13965563069c872bea89731732eea499a2ee59c6349aae65441a44c8a891ab1a3a26a13558d390d393558c334b6af6a8972b0863465472aca4c54f18d4d4302395315350d3b413a62830aa23f4594ac95126a3f4990b4b1e34eb18b19691cac9a9a2da3f45844daa22fa09c9dabc8318594bea72769d2b1abe2a23f40479fabea724949a89a8beaa274ac6564992e415126c5455f14926a17d30551264ed1ba8e84d87e95109b2c6af8a7a9a318b68fd2a22e62daa495157c11a928fb53457334d5)
(br 83
(k 7 10 0x275611510a8b66b39728e94d14d0d99a3474a6aca86859cc31f219530c7cb3a2a4a8ace4d462ac24c426279a1a6e833426c9aac22e4584a698610919a869927d8f93645243354d11d14aa885953913959c5949899a4d4b90b399630c5c88eaa2b397918a6881865f5513ec18cc5335610665211352f684aca26232c9ab1a8685b4bda9219aa68669352e4334bc8668b94fc2cab397918a68ac21a359426a26ccb6350d7eced)
(k 9 17 0x1512f21a23651d0ed0688cd3b5952e257d6d0e51b25b53511d0cd3a41fa619b2394b684949ab7257ced5943025e5511fa4949a826ad08988c3544e55b5a713532a57c2f4af98f5b4564b68c882754d5b4264b6a12618ca9a103f595544a6b222726856d58d7b09aab218a4d54f2da072b2ab69355257714d1fa09c9faca8dbabe0fd30d4d3b42ca8497729a748bb82ba9e79af21652e48495923a1ba5b4929490b71693f51d177139292b68a8a3a3187e9492a24cb2a17b6bd5f1353cd9904949aab2bb82a253cacb2a6347e94d454535255e429e2122e5b50d188e619a22727eadad39aa0d3ab21653b48a8b724a84849476971424b698618633484aeebd8bd97112526a5b48eb6a3646043b56d21c31a4d571302e384548e92526ad0aeecd8a88b726a3742a26699516d2a2669da375095ec69d8132ada8d926c424a897108eaa2c79861d2e394f11d26a09ab7aca99d3147d8b29d25e57768c135454e90caa4a5b49a9dab1ac226a53452cb194f2625357918f1914d4c986ca7e394645630d2b46376a586445b982365355dc1e6608d91ca1a35dd990e52c6ca858cd19fa4d4b6b1e11e26a5b45764d4f594394768d1ab24741da8e8e5262a58b68fd53c2746a96d4d58d43429e25cfd21209b76c212daa9e25cd109c94d292bd88491d57c53cb1aa214909d545952be30d6b09c8dd92e619fa060adaa48b929a2a2524a6986668608908fd2a228d1d046982274494fd2e46684588717b25cc3344ed10929e2124e857d0929e2756b1812ce2a25354f292669d22d65442a25b4a4ad68494f10919a1324254f6d42d64e82124ead62395a0fd2ce4e8b189d1fa439866e8849c70afa121095649a9395b4037355095257704d5b52e41a75b53926a84ac615120c628d098d3261b55456369c2a25249ab2658c2924d5b512eddb2a5354f16b09d5ec2dabd8af96d29eb1b4e29e29253c5349aac6d79bb23cc33957d))))))
(br 179
(br 168
(br 106
(k 9 15 0xb9394494769e60b4ade24ce50af374c30ed05b8971322bc930c8b168596f30c504688990ed584b958c2de6c8b786b39457862ccd0a0a7a748af0fb1a216f2e4b7394850af374494bc85ecb2a82494bcade79ab218d24c3743755f156634bb2162c23ccb918630657810a7e831b165d4c692620c3999a1ca3b4c68c2975374a56dc2b24298d06d1023f4f3090926264dd2bc570ab1e62bc3642e4578d6c18378dd15e03195ab09720ab584cd2ec61828cdd0dd30c66a163387e96d0264ed614b694a2bc18676ac24ba9e1ca03195e798ed1ba408578f36d46c8f38c5b0642c970b49ca5b83065184b8ad15eb48dd654614306d28c196f5a595494ba85bcf30bd3956d0728f3334504bd1bab28e617b204728628f08ed2d22f432a5bcbd3958b5b4c68634518d396f5ec3cc72ad2caa4a2f660c2ec6c96f31460cd499557c394af1830c1946e1832a59ade42d7b31a3b2908d962d6523417a57ce915e0af6d4568973cc0bd564649e68a8dd04997a09296d2f5592ca5048d39453cb18176909955d4ad18676b228480fd645b30265832bc60db349425c6cc730af12ec8a1213a19128c6089762cd10c18d631649a9e798d904e97919212a66464b1630ca306296f186c795f32a908fd3b51d)
(br 176
(k 8 13 0x1b23a46eaca0668dd2045caca768654cd14d22a748274c32122e4ed58c066aca909da18d3b46ca4a1ba8aa9e32a344386a785c846a4a25c908c518b28cd13cc60c3258b1866341baca97504cb2232565484ed4742643b44c94d69c43809726443b667684c88732432a7687692526431230ca6b9ed382e58953c9299517a30d8f58c3128e99566c5a43b4a78e1986468768b289530c8ab22c58fee988a895312688b715a16e6c8dd19c1252dc5e9b23b409918cbd1e63b4d111d24a6492e08e925264d11e63146e82e44ea4a6495ec18ca89eb4e5ec32a4c8f30e3b2a70cb290ec5811d264c915c798bd1951da17a32476a124948760c654568baa7a1322f51524a32a1da2f4cd0991e61b96549290e2f4d11253251d66c1d366d9517a60cb75bceb)
(br 92
(k 8 14 0x64aea594fd3ac19aba83047eada2544caca768b68fd1751fa9e9ca0d12f45e8b714a2945716e649d63a4fd0648bd132344eb4548e83c8a904199232c7f1260fe538670caaca5d4c28cb25ced13d32a5d43b4a10f90c35b59102dd395b43065b8e94f541395cf12511128227a5949297a2944c88a8b494f2c692992748d115907f16ea09ca428494769d615e25c928773f423a3b45732c50415c64887126928b78933b4cd13d0fd23aca853cfd19a0fd146244548796e424591475651891fa5ec1aceb04eb2a6dcc09592da1fa8eb3225c3ad6f494d13cc2ca5e8c889899a2ca5d4c93b42f4624c94543651d0bd22a1929291d16d0cd192ba9dad382825eada2ca5c5250c94541d6b29753b43651d5bd09)
(br 183
(k 9 15 0xa09091da4943751d03b5096dc1fa688dd475830849953147307cada564474989564245642ac5048490e5e8a09f2728f32bc372ca85b4ca98ad38654ceaca21292b6e6191d2da7d8ed13d6e432476a1205728c4c9ba18a798d2b2a2f4fb1da16e848dd1e64e88f2da6544c8bd5d4628430bd0c52ea274ed374027454b2a468ca91d2646315cf30c914a2ea768768c921c2f48e96e84b3613a30c6e46e8ce9b92640a5374dc9daca83448d1322bc2344e8c9125204c53cc5716ebd88a88a96524a648848dd2f421cf30324caa2a408dd0604fd3245e93a24a59411566cdcb2a4259d265f9109262628374848f315c0f33446e8bd6543cc64a4a43a3ac19d634a36211d6d4a09a573d9513d23adc8d288eb721763ac7e8c3156caba632a0e51da9293d6dcb685b58f32a628186325093ac624c89ba31e624ed475a708a93220c374ab0eb0c53a4729160fd3747694ec982f4dd1ca14123a3b459064a3a2dc62a12374eb08eb220dd65472b727e86493d23a6cb06b18b68fd27a1d68e87291d16527a3948a8758559ba2ca79a3a688729850618eb205653b5bf13d0c29113f460c335714f48a9d61f23b56d0ed4c5b10ba9da39460c394bd1e68a85c4eb1e63ecb4a3a8481fa75aea0e55642e26e4591ba3cceb4f414a6e8fd1a2186768c799b362362c18fd3956d0799b95ec10e728dd3ac31e759fab2a822123b42123f60330c6e44290907e8b2758f30a310a30ced13d1a5594b48fd3a4cd0274fd1468e8831467688717a30ceb10a4247289e91d3ccd104a8854f484829cf91863f51d364262d897b0a51869084c8c33ac334406ce8fd3441a23f60330c5395619d56463d410a744429c688993e4768888a513230cfd274dd6558b)
(k 9 17 0x3f4e508494f455910c69d63348486c595302615b357c98a2a848cd1dad88655bb634474d91e651992294570c622c5b9d6d28614ca9da4243446ca3adb82dc459d60759a2365954743b48a91d1b284a7e0e536e655910505cf36efd8759956eda558c3ac47509039476ada475a55ac212c2875876a62424e510919a8ab6223aa7b86c184b8870a31bc1d628d8553c1da30cdd192186a08264630ed212518769661da294628b69ca6191a1da4243786e8d914d394c36447f0e516e21253d8d0f30f9186344849ca3a419b1fd6d2ea76b621a20dd654ba9da908848c3364931111da0f91da30c3b28c2bcf329dd302f9260848c3394654d923429a758e93243ac214cd504394394d96447f0cd0cd23a398c28649951dacd8324fb70c3e4768ce9ba33a614c957c325911fc0a3324799d629a5ec7c8f33747295e2b8a68dd1da0c30c9186359ba5794e1957843b4dd0ed5ec2da30a5b48d394ce8f336a14d30c769bae186d4b69ca1e6ca86eb0aa0836e5ed4d23aca870cbda9a72915644676fc14621c5389906c87f30c989fa6e8a69d2131654b68668dd61453c66aea76a160c797b2bc29ccd23a2b22d653d1d6242d68ea62262654c33743346196523a494d9029e889b2668669864c4e909d0af53c6681525795f1fcc314f2827c9ca19a39e6dd1d0214cd4f42541ccbaa3a7c8fd36430c8e8a094f60c30c7f13114a858a783c2df95e3354107c99a1223651d0a3294d115c1fcc190b21c1313f46711d0cd2627e8fe19a9f94e6e81ba339862822ca618fb29e6686947f27a3f4a6a627483345296531aa783f5cf36e0e96c4ca9411fa4398634473c16e5699a4c58314f0af3e466931098885334b71860c31a23f411a2a4c31a2bd8d632a534a0842870cc33748d09c96d30d911fc676fce562cab)))))
(br 166
(k 9 17 0x344ca8ed0e53626548ab221866546246490b53c76b4a34a688e91b2374fd189394baa82b18322b1ba63120ed15c1ba5794ebdb7e0c8ac65d4dd42d210fb1da0395a560ceb5053f06c5d31da63458cc6b7e61816e374e51da61a629c8bd8a79b202bc3fac6618caa627e9ba03f52158cc32820c522ab1a9e748b18bd8bda72df858cb4a822d258cc303fad21869c8b72c6df8a7b065e9ca5583a418b6fcc339430ca79d6b48618688ed3acbaa720409a2b481bf685693946e9860c332a634e55642ea6e8ed4c4242455bd0b4986729753ad7b17b1314e430c6558b29e55b6e0ab2a46249c98619137e619d610b2f4504cd14f1866e9d214a3f407eb42469911593124e40e6b49892723bb7e3f81fc8f24cc33946249c82a4668ce1863ac9723ced58d7d01da6ea6207694f684dd1b2baa421d21b76fc1a23156d6e4e55a49f8528ab1920ca9b2d09860d930ce90fd0568d92342d24798a2a41fc549693f5a1394394654d0a4276ac686818a1b2c48769765ec455833ac3148a9d2b186958d2b231a75a7e163316a791d0619b331430c64b121890c92bc494c16dcbd8648bd58d8309518a5d9d6b4ac20929e6b48bd96930c5043b48b06709715e498242748ed19c4ba1661ac60499ca6345a4c6ac60374671adbf4e4909862bd590b686c9fab18c58af05798a57c931fa16d64cbb216b4a9e1251a2798d9474d5)
(br 160
(k 9 15 0x5ec76aca16e5ed0d05e9ca0e9192bda1aac89e8b78bd0c94342acdca7a5b875864da11895bce55b421274a1618b6cc21a7e8b6b42c9a9e05bade2f4bd9d653c21274a1a16a9eac2b487584250d2dc85818b2de64cd5312b69ca21686ab29f87682f664d6d16d3326eacaac8fd4e43b4152d3983394306bd8668d55a45ece5654294478b92f62f41725a97b19a85aea1d633416f5d4ed18319abd9520bead2748669da858172c19ca2de7596e928164b09d63447485d58b3065f4e502d4669daba8c5ad28586e8b09b22fa7282dce530633a5ead2216655755ed3d034eb7aea19a3453d1ba758d502e46a96a848334b91aaba9da1a762cc78ca887172768c30439da30ceb1aa5eda7061af6186b4956d084245c9aa62c4e42f4a92bd831750870d39567c8b11863545e8b76c42ea768b71861865e9d6b79cab683356f0dd16d3acca8655895d4bc96d69c3658f30c1ca36430c649baba96d62c5bc5dcd10e91866eafa4e830ccd0be94a30c649ba10e5a4e543430c5bcbe99a0d39b95bcd093d5d42bd9537407f21cc3394ab183186334d53f563)
(k 9 13 0x17a5988705ea126eaca0dd2f418a2dc931766aa2a09cb86d88bd9696fcca89c839475ad231630d3970d6d23a2f629c0d93ad7b49449437e74b2a17d6fd9537e29cb7b4a5b824a668c13a50b58c1a55ed5f16e0b9186748e55ac354fb4e43942acb88d517a37eaf9f60c315e3796f16f214394b11e692ad2aca7a31a18960d6906d434ad9b86c1ad26a9a701aa76ada595094e43ac624c58cc98b5c4b4a3a9e8b28eb10957c1da58ccd15f1e68481da3245716ed2876b1275a4a02d56f6542dc76b1257ceb4f5610e51e631675872884872926e98ca875a12b78a72dc32a5d884b165e4b5abe2ca0b51b2ca8728d9425151d60d5424b5a3a62874a16aca7e05f4c317a7e8374fd5c46343122f4eb066b1a76a4ab096d58c1933cc0d54247298a8aab221a19a3645c9fa42d310c6ac6176bb83cc434c56843547eb6ac9a4ab48868ed05e57531a6285e5b3316af876a16b086eab25b43b41cf57c7eb7e1da85b1664c10932a30cd53b462ceb5d5654854f))))
(br 187
(br 164
(k 8 13 0x72ada1755ad951392f652d5f0d395f30629672ada05b4c69f2c1a969a819a768eb52d1d62c62cbe90b18339452d350f31b25a51d2ac18a9f97b02d5653349c84e5655ecba9813b45a51d26ab08245091822d417d4255f15f2cc16eca95f0848af19a4697607d98b1664684e96e84b06b69ca27209094aa5a9e10b594b690b5d4af96d16b5eda908597b59460d6d64c2da468bd98d3144e50b5f509121334ed05a8265933b472a120c69993958321230d4b4d40ed63467462b56af884ada06ad5f3068496d3cd690b4abe0a1634b498a2dd3f474d5)
(br 160
(k 9 15 0x1652da354186b296d1b26683557b16a5b82da75aea2da2dd091b29f82cab69da4d5390364669d67d9790ca9d286ad217a69c4d82f4e51091ca8696e1e6272424ba9ba13969c1864386195627e5d42956f2f47f062d3f24cb796e72ada0bd594d398d18b2da322d3ade9aab221a5b4394364799aa7ea9e1592d2928c698b30a3760ccb9eb7b16b2af60cd16a43821c6198b5bce50ba8cd3b42ded39d65bcc69a93124e5a70ba98969c21c4b9a960ca9394a50768e51aa848768e52e42e460cc5ade758cd4fc2a431272ad23069c9a2b686e83325a972424d51b20c93ac6a86a9d22de60ce51b23c82e4eb1aa1aa7481895b5a7316b78b6b067294a9a8558d50cd594394ba89d53c2e25193f0d55d418662d6f0d560ce55b4fd52c3b430c2d4ed4341ca6186e97d34e5580771fcc3374688e54346a9fa1b2394d09a70dd1da5383646ab266ccd39769a81d66cb4a354868ed0eb0d51726ca6a1a23646a9fabc85e9250d7b1a60d7b10d0eb3b5890579d732a17d2ca5bc8716e72986186654eb3f5910b49954343b4364eb4941da16a748d51ba9c82f4eb3653558563)
(br 159
(k 7 13 0xb78629b2179354689e62123445b416e84b164e9d61d23746c8799891d25b579057cd53a46e82dcd5395094555906c5bb5b47e8b788696f3147e8ddadab48634ba98143406ca12c8b6e6ad6f195644ce9836dcd98d53562f25b56f5a55f06a9894346697918a15f19a624fb364768d28264c91953125b98a2da314fb3ad614941952daaf9592e41da1da689721ba16d57ced1fa6ab320e55b47588aab2c586c83ad6537415f594b69d62e4ed58539)
(br 167
(k 8 12 0x1fa37431aac8c1a6a7283258b0c5ab24e862ac27587e9611da064aca74a1a1613b47e8d5842499594d511d0c34346a9b20c5584989babaa4207f2ac748d91ca7e83f4973543cc6c8e543455bce10d6d40f324ad0b321aadaada1922f42f50d1aa7eba61953f48e87e91523ac58daa4a474c5abe42c7e9aa24a475610ac8afa4a30ce903f98657ce5435ab06c9aa6c8e91ca5e8f31562fa32a3cd0d23ac48664314bc9aa584bb08e9aa5843a50d6ad5f11d2fa4943a4728f34346a9fa10d2fa1aa186868bd156929d285b6eb483a4768d533421ac099918f3326acda8748e5435694943a43a4156d69b2332624dd3563f83956d18b2da6643958974c31a3a55f6ac9314eac834a8698a05c99a375712fa7ea620b89fa39591171634374a71652be21c1466e8d91fc374a774c1d2364ab015ceb324748e51b25c86ca1a355834d54b)
(k 9 14 0x1ca17d57dab1a21cab28395655ac18d4549a9d23ac2f457c5b57b354e54240d55f5912722ca2fa5953905bc339fab189a8f27489a9d66186c8564b50d596f58cc33a41725bd1517d16a30d353ad790be8cd344758e90508cd45413a758e91fc312728e92345e48e8758e5284538cd315592621a22fa6a85e8d52da728b68688dd17b6a58b0e91ba3957d595390c317a2fa284e50bd3ad354246641ca439831e43347294a3f41093557d062ade66aca2f210960c5e55f16d1d4624bc85e5ad5b4a17545e46b56d3e53516d0bcada5d41cac5aca5c8f90c89fa5e42f2d590957c2bebc97b33ab28bc97b5b57d4e4ed0cb2fe1b760d7917957c3ac6a8b79991a7624e55b410d335810849a23b4758d90fd3a5910c08fd3a4768eb5e5650d11b210d04bbced0862b56498c8ade7298934a664c092e5bcbd8cd0bd364e90312508c5186d38e999b644bcade75ab230660ce9b6e63ccd8fd5bccc83955f1fa8683355f06ab5629d7d0d5abe3f50d332bf8424d51b21d2af8eb1fabc819c4b9a20b79925e4b93ac5bc60cb79a23f4e55b5694954b)))))
(br 211
(br 75
(br 106
(k 8 15 0xa884f5516ad8b074abe4d83b45a93623416a9a9322a25b4bdb061222be4692615116d15122d831ac2c2bd96d0d92daa893524c3b44f4584c8aa2a09512fa2d5353a4b68aca1a5d8c62a24f476a16b189c8534ed58c1ca4855f0bd95f52d6d0b514a16a768389cab192661857cc1ada1994d490ac61794d46c90b1fa485750ed1fa5e4b687291e0fd3b4a113524a74aa22da2c6a88fd0b50e51e4688fd57c2c2b196d0ba97d2c65b4ed5450b30c31a6ad5f14129256490aea1a92f2525831322f2afaa209a96d5458d14d485632954f1831595cc58460d6d52c26a42d750315833b474aa2a782ccbeaa24d45442fa6358306324d350a8a6a859d226a272504b52a2151585213b56305f4b6b161da1392a2bc9d2b19261213b426c33aa895958ce92ec2a276a16afa120b1aa2018d8f2bea8a9e1792d490ac65d85b54b0b558c28cb6963545833b40d890952d6d60cb995f3cd1d)
(k 9 15 0x10d26430aa889aae2584b18a8ab25c9310b930c0b6a9653d83234bf8a896329ed58ac8265634d4a084547eb06a587e82b5752c65b51514f2da5e5250275792ed35544b912523a504505090c511d4245d8b912518a4eaa218a90ac27582c62e4c917a3f85a8c915c2c65a85aa6a0bd0a5275631810bd544b9494264528468b1a7a5c89d15130d150a5a1205a9863247f17624285ac6869d218157c60d6d13527a172a0aea13553c9eb025a8b089a96153c4d4285755050958c0b558c874fc57c186b1a9a52ca7a420c113a5297505d9833ac51972092935172b18b197d306a795f5e42e4e9585513b4cb092a1218b52cb995f474099192c5aa24e45444284c97223d6329e22a4940b95456d11524ab0a9610a4f42149297223c1728a87c8b94948e93d15d6360c22a544f91925d9d612153cbd8295210bd9812eceb23aaf97309297209d2642b8bb08f10a9c9d60856552158c1d630cc5062aa23f5250a79822142c69c89d3ac9094ab69da68829658cb11da75909058ac614a2c412dd357c162b18b1a9e3a8bd30c14a6889c88f30c1632c412c59126618b193529675811eaf9860cb1fcbd4257d274131424ed01d23a896b1857ce9052d59534a324cc34340c1a9eb6831812c7f21d63087126af9da2f457c11e3a56317a21c7f30cb93942ea4c85448491d07f3ac631265e8c90a79fa474c309e9153a49282149a87f2f43245715109917a929867583147da4a84ac209b1225e8b1824a394e958d4d1634f4302748fd52cc34342d4af91d058ca8b025e53509faf29281aceb1f6ba8565632ea5448e872a7ac88585351512be475952345eca8862d514f458d35504bd2e4d9))
(k 9 13 0x3f49b0fd2a2a78ce1594340c51468eaa24dade2a22c69a8ac93d33427e4d94f15905d47f27ec5aa2558c493504ea6a315515bd1d16109b13f2de62935564fb36452c9f96316327eca8c304c9863cc30c848fe4fc5580ceb193a0fe8e93f1ad8b02946193a5847f27e23a42461ade6282c6544a79b23041b2a09fa5587983f4ab14a4d8baa9e30c1e630c7916314f3cc4294a282544a58b1a9e7e8fe1fa544a59595bc9d4c41faa7853cac89b186338c597f2f63f8e3adea589883254f186a683f8671863254158c9fa1a6e82fe5ed4b14f2963f8cd1a230c3fa961161cd3f62c33210e30d0952d0d04c54b29e66972b68294619a23341326e8fe4fc2f630cdd19a17932c668febe8668b52e44d4a08d114b29a4f48713630c7f05aada9f99686ac6090951474618619a2316668ce242544848c310d32c62c6299a3f818ab695142462c6299a9fac219a2f25a98d1fa016a849994c5c717f172b1adaa5866884a7e19aa0ac2186344334a10c31026282e4a319a30a4d49d4c5515bced))
(br 91
(br 219
(k 9 14 0x16b2825653d0544bd1322ad8b2be1690d117aaca7a26a08b132c598aa8ade8e860ccaad628213522c4daa2b7a6208e8fd1091cc9eb5619627ac58ac866a825c8534c5585630b92be5853f1fc19222c66a8209e9f6534bcac22e55f27ec185a9091894940d92849896a3ed3d17917949417ab1a7a262668fd0fd30664a82b79d60b2972a884d5512928483358b0bd27a2746690d24c19a4344eb2a21a43a16ac89296b1820b099a4d509504624595150c59b29a89a8c313527a334d90d92f5591351fa275315456f16f0a8aca624a0a120b7ad69e91529aaca7e0a4b326acb7b2a03ac9d5ecd58fe1862d49305a96b4f56f56409d17ab786aa2a4d5510c19aa9f9494255f13d1560bd564a0a6a454b913522a534c962c2a45a89294d2757d12510918b4d5510929b22d5410a89a53653d5bc1b22f45aa6a4f45449e93f29a8aac2125186a889297d16a9e94d28216a30c84b1629a50561334116494126a6986282849b20ae24a424618ce22ccd1411254fc9e96a6aac674817f564a08618a0b56ca9410c32e455b7ec58a0861b1226a2822c8a12e57d58c109624565a31561a35449e972be861a1aaf8b182122624e8b95458b2f461ad63f8186d18868b13464d57b17d2ea5ed0957c2be61813a398c3544b4b1621d6b0c896916aac8bdaa25045449e9416644242a24f4a09d25cafa084b2a32a535d76ac30c2f50916529a2ad417ecb585e8618cd53455b7ec5ac649862c6cc5ad8b355510c5acaa482e55f3ac545310848d15a47e9752ca34466a821b2a6b161352a25cafa1251a20d962cb4a825c8544e9166849aab1b062b20b1ad62c63ad251a2aca7a0bd93534aca89e90d6e58b1091d630d911a526230cc48619893621567eb16b1a821a35648489890e10e564989860988c33659130a3f56309eb623f44d44d59d0d14f5590b488d2f4618fb4c460c5582c62759d4d4b49652f50962d515bce5)
(k 9 18 0xa099a2be728eb03a475ac60eb4e458d5173d5f15d830b19d25ad0b14e33830ceb2da0fb3ac3ad1d5a42d63458b58c1365082f58b0b58fb62cd1abe72830cb189d1ca5a8c11811325acd90b5b4ab49d2ac824a334eb1aa3f44d4928be9fa7486256d395630848c5ad274805eb729ab1a5b4372d296d5a58b0b498d655a13955950426c9a8324494cd1b240826c45877324b905f0de18162c8b0ee11562c7e9251cc3193a0c962c28445452b16314811092826543ab164584d8c317c628928de18c9d0bc1360929024d99a7d818c9d1251ccc515ceb1aa13115c1f21d6a086e5695653d0d14543e48486a9111fa2b4ceb2a19d5a451ab2b6821cc309891617a848c33640e6619fa9ab161f62cc1f25653d22a4241866c8eb1fa9ab16af87593106f106848c3314e50911d60e56745eb2233a2b439a4c58b3642e4eb4d418960c9b0ac97162c565a330c3544ea128a856569061b162c6af8619326c81862f473116c595f3ad3d0c3141186759313f4e95456f))
(k 0 0 0x0))))))))
(vacT 95)))
(vacT 151)))))))))
(vacT 145)),
(brp 145
(brp 123
(vacF 123)
(brp 103
(vacF 103)
(brp 115
(brp 167
(vacF 167)
(brp 112
(vacF 112)
(brp 142
(vacF 142)
(brp 152
(vacF 152)
(brp 117
(up
(br 99
(br 151
(br 163
(k 7 10 0x6281bc62b0ed783b5750b49152a2ca98164c2f42ca5355122adfaf6b38b08a888a876a42ca93d61c545571514dc9b0315b7654cf96d0fd2b253579199285f718abd87e9151da14229262b2a08a8fa285f718ab6b0e1814842b49e94d22a315691b316d2ca454a6b7e2dae187694164d5159c77)
(br 171
(k 7 9 0x58c9a95913226a5c9115b44949aab2d3861d3516d4957123c3144c93524a26c5449a9422d45289d65458d393f42b2a8a4a454990a49691544d589186a691edf81712cac9b5e61c2f0568c910a2e52520c1023145702b86f24a4c90632658c872fcbb)
(k 9 14 0x32a545e703444959f5a54d0bd545ab05a85aaf29a85088f065493356629a21360831366297e272644be85ec9317d3223fb4e479da0629264787761d4d0c51af2fa625850615113f4a6b0e0a111e7e8bd1ba618264c398a6886143064d8c497ec58b29c8b913225c5684c8ad1824184189b2fcc504cb4e18129ad5b7e09eb0e4db061892a4624a524c8f3b55109b30604d9dac191e0b4b7e4d8bd1721af26c3bb063e8b68b69ba0bd5a4a8a7a27a5e46558b18b0a516ad3ada7e8b21513744e42ca47aa2768648bd1322b454aca2f4651a932a284851370dd1dc5f88f294fd64411e768dd31227a1dab2aa22dc0ad5d47d03b4932e48f4d433a62c7d08f1bf07f1d45b8fa56823c832fc0f25285e979654a13f5ab5056318b1750ba9522dd3d023cc59866fc7f17614ac89fab186e8b718aac8c997b1062fc2d2ca96d2c60eec3b0609d5ec15a30d6d4e41b5654c5af60935ec494618fe57849982b485f83f462b6a624590624c524cc158dbf53464c3b5a718662c1da375932c632630cc391e498bd98b18b2c6c48618ed6542b43252518618676a9a1065e8624c0b8629ab186e8ed5ec990278c173cdd22a3b43b4b298a2752522a09e7691e3b4a69323c44944c98a3baf617b316a683154d3056324dbf0fd11511e2fc9908a9266883044792676b0615a3665ed75052a9a5c4c50324ad18a2e49917adfaf661cc990609915c2f6df8fe1dc70c872fcbb5456704d8ee1790fd5049b2fc18a2ca454a6b164d83156d1c11724db0e1782da584a8b1661c6449aac6e38929151fa13522abdab2092af6608a698b306fbada26ab186889a972314bdb0e0bdab258c628bdadae08928fd4444d492972d391e13617167cc3ac602b1792dafbaf658dbf03056d3b48ab063b92607dd5126cb1b4e16317ed3bce1a762c264776dc2a223df70c52f25f8b694d0e65a45348f62c13569c5e8c55b43158b58dbf1fd4b)))
(k 9 14 0x3f87994d5349c9252b262862b2a0a09e65357b3362586289e498534930629267990614a2722f4a68f34841fa23d8324a2a227a88925654494629e608337462a9a3c8f6b385d49e9261cf326a88c1a82b381ba908f60fd27a3db021671ec574f320c2ba2ba8885b85f5858326d47076810ecab2e9aaea0fd4842dc4d878ac22c2ba9fac1aba306a889495155c55d7707ea420e1b0661c60d933f55d1115445d5576054727daf03ecfd29a3d84544d52565c2654715905c94d5d4bb0fd51c5f0ac8f22924949a94d5d49b55c4f45e94d17c498574fd106a384e5590a09faa38dfa9ae7ace2f626c3ec628fe59ca3a6e09329a9b8b483f483136aea8ec9807b17c29a8eb39e65789c82d57518658d351592923125653905a98a2525ca6a1592fa4c8608888c52d258a9adf85b5250ed4e4a484a4b932a9ab2e49856539086a824549e868a9a0ed4e41dcae97b2d2a698a49857492a9656458cb487e9256fd4106289969caca720ed2b4574b18ed3154d1fd67024a4e90d5644d4b89592fa58aae5ec24aa68a69429e9fad5aba17d3b4504fd58cac8a08ac9692ba6297b59c26a5d5291255c4495590ac9320b12754d6fc32a9a92516213a18a86ab2cbaae498ae83f4ed18ab19591952e2535671fd3723d9f1392a25ecb185dcf32c6cf8928fd1e6151494a681525e899544f35cc2f4628fd58dbf1772e62c6285cf2ec06291ec18e62ed670265516fc2143c8dd1bc2f29c93529a3385c84caba02b98a4c8c94948314929a163214419fa252535250fd0793b4214408ae20c339324d83b4a691514d2c68696704da723f42b535135324fb67c8755cbf))
(br 98
(br 95
(br 171
(k 9 14 0x232a69492a22ba54535072a723265eca8a9a17b2a2a6ab20ac9365ed3926aca91e2f224ab38b49651b35e4bf9731792d22f2c98bcb3e4d9676545fcae94d26a13a2fe4797d2e617f214b989926d25565370acaf25942f27289d5349a85e5595450d0be96d09b292bb839595182b9b3e116162264c11ca33211e11a60aba4eab29485a50d1822746644eada5c49d94d17a1f82796e0a888d2d21fb7e418c314d27e5444356d2763585353f0a8a9a14d4356d0851829db7e39ace1894a4b894d09b63c1352f44cac22ee5b50d3ec534b094919b4a42c24d56d292e7b2a5fd75094a9a4344942f69291a1734945d49c9513cc2dabd9732dd9505ea4a08b2dd0d3edcf06b04599908689d66c472dc735fc2a227409d20599215250a69291cc4198222c21a4a48b0de26a2f43044ea523996edfab25382a49910208549460ab20ae0852b22c9321592645691a02bb66928274ba9514945687e408d610d29a568fd0a514d21a184995e40c24c88109924434aba1a91610f25f595264264538952522046908d132488235372d2434a508114ab6a4a418b085646302ba5218c81129325250769294e4ae8a6a5e5d424a9b92921aac9320b19064c84c92f214fd26cbb)
(br 151
(k 7 12 0x2f2a695103f8649faa883f963356a6a42524186a5a6a14d59c186b18495692f6df963535673563f8b18578928fea59492757d07693554430c76a9a0ed24a2ec24a57b06a88654b1b062ed4d59c22a5347692560d4b0568993b492a7eb08654326caaa224a4e5591fc5d81255a5952a2d5af608a9351a7316618528991793162b4d3967654ed1fd5158d37)
(br 155
(k 9 15 0x3f5cf0ba969654c5a9a5644944e4c3235670654acace19559c32ab3a7e31a4a30cb70bba4a7983cd5d2725441324d8a894932a79ae61e6bb97f059cb19fa49479aa21654e5490654a8b5ab98b49392a22dd6753415d64d730478b75753905b9ca2feae9392a292ab23fb7e2fe0ed4e56302b231932ae95115915d09d565772a25cd253cc564484272bb963564564695740d2105770ae9395657f4942b2574b1b7e3164ec495595fc8b0a11512ea0bfaba4e97d565251ccb715904cab2bb8574565252bd7f065437a9abd91e09faba09d4945aab2bb8316ae9251fd733cc6b6ac2a25644082a2aca4a2a2524ac8bba72ca8d6159272ca85791a4189b73c14d292564af1ad7f1732c632a3161954e4a8ae61fab1916e780d21b24e5595fc3b1952c6a68fd25258dbf0e7a9ab389e03b274654564b3b7ea88e630c7f1361290ea1dc3b066d4d59c4f14d17117abb96717f2ea59d950d5a9aac8e626d3f2dc5641fd6901ab5657f2747f574122b3aa27994e0a69592ba159395251fdbf0c11fa2b24ed251bcbb)
(k 9 13 0x4950d1254a47f0ee1bc24a0374948513294936358630ee1391fa2ba92a5205790a265254346f60c1225a92510d072aba9493613a318ae9251752b22da244acafe458ac8e63f8102b082c6ae9fa2ba5cd4d4a43c8750d21dcb4a9a29abfa1a45817a9294d584574574fd0b48bd60cb9a9a948a68949595dc4a4ac8aea9abfa1a3994e5b8275251256ac2742dabb973040adac1aba17707332a5b583574fd0d124aa6a521955ccbb8bb8992e62ee5cca88d6d582da564a88ae4d87704ca4a2baa69511ad83434f302ba64b12564325211830ae8d6dfa32a685fc79a9a08c939634c367d4d29614b08a96252c7f5342643b4ac96353479a72df98323d7d08f27e17b564a8847a969282ca5c4a752cac93f3cc13f2dcac9792d253869cc998f13f2d25b8fe0b49165b8f329dd305790a1327e8b49792b42ba5894b14b1fc8f1695ec4595d2a23f96e0af29cf36fc2b223d512c62c6db849456afe3cc22c8f2bc16929cb71e69fb06a6a1a06553f2dca709fad256405387f11eb1b9ea6822cb74fd9574c5442fe23caf1512c6655cf5358358567))))
(br 87
(br 151
(k 8 13 0x5eb1eb3aa252d2526a09b2fe2356d2b2238a69710635648f52c26a5349b106b181e692aa2035992c4959535672740c59591acc3193564b1afe54432a35ace296479a2a6823d634d41895fd4d1710b4b16a6ace52d253c45443454d16938e2da2b2dfafe23d4b016247a2a0bd986d89791f69ca9ab38b3a8ebe8928a59632f6db8a695902e48d61d4b23ca3811668a9a296102a3a2a0c4a9a5c58b32a52caca4abf832a688fb53432aa395145427e2a2c1b165652559d610358932a292864cd999b545950a8a4a4e5590b4a9a2ca0f111eb48daaa2d5b2abd826acaab2b184559551d37)
(k 9 15 0x9c830647afea6812123d870c31835757f5356304a525086adaa69835fd4b0ca95d0a7534a89fa304ac83045e4b984a59563cfd29cd78f62ea2ba454b1296564f316e0ae8a73f5210f316e0ba9fa2dd295748a868a96b682c446a9a2dc32a3d88a93679ab2bfa8e0a752c4947e8aea96d29754a54d0ae96260c29aba5d4b0a527e8ad0534c489b60c954958b00c62343da5260a9a3065c4a69612ca51cb114cfd0c19652552570d7f02fe948bd28e535750238c61bd8325411c378572c4b701476552924a60ca695925417f1f55d02f0ae5a9624d9e69f8a69390ca9252c64784789b28e5b85348f28e58aea17f11e2fe5ba9a2522fea68bd4e405e9291ac4daee3d88f06ccc48d6d582eed9a525345eaba15d31235a72bfa4aac82f4b72722ee67ca880f6539516545fd5d51cfd485370b708c8c911e2947900b2b497b2a286b7e18d07298622cb16fc8f2dc05391e3c4b11371e252a3260a9a05a479294574b15343245e8648bd15d2c54d45432aa882fa14eb091e30e5e4ae9e258a9a8c85c9510c4aba5e41ec5b85fd5d3259551c1525a50d0c32ba2babf9e20b15fd61535213f45645e8ac97905e88f6ed5d4ec1ca344b12fe0f22c4bf85fcb111a479e21629ba9a9c8a6862d4d5fc4784dca6ad226e5355d0a517a9c9515641bf306358a68a6bf8a893b08d534a591e13b23cb72542746489fac22d211a1a5235834e4a8ab21151e2428649595854d16d11ea58f2928a682d2a695929d951592725357908f14d2b253a4a0b6a9a565790c191e0a6926df88329d5d2c456410d24ca753429647883494953cd67))
(br 83
(br 135
(k 7 11 0x16d534b08950c14841614958b0b9182b68c58a69715b57f52c60c0bfa9a4d493305630b2a4a09d5752562ca696d5fd4b0b69a90b492a2a5955349cace4785a4575295349293904948692a9faea0c3a52a6816d61d0d5353b484b70b909a85a94929a544b7654952da24a2f63c45a44a8b14354d272b3821abf88d5345e97152d57)
(k 9 16 0x29651ca6ace29a2960b09372d2e9b2634eb196d53567175064d952d290ace0b492948595534a5a8e3d851cbb94b5d4f30caaea2ae52c58c2324e48d04c952090932b09a74659573c24a468c9b2a3fa9ab38ab865d7b2ce4a92116917b5458b4dc8f073d4d0c597b16ea693b61d6703c8a95345c4aeb763aed1845b362badfa9a116868214950d6336a5a4aac8b197b1591f24285b4b1a9a4ecb1296b38565290ed524a5aeaab8272a4a421324345749ca9a17a5343324e9755742f5394955909289ca96574316b184e96373d4d6fd6705ea2a5a4ae81b53664e9ab574bcab25d4f30655752ba52d213f4116b495d2961595745654b2742f24a56d32abaa9aa38fe0265494845745a4baa4a2dc5a4f35647f17b24252c16eae93a1e6ba8b692908696e32a7e9614845e4c4a96c384a4b4aea21a2c2909291e44e92ea3843494a8e10d53429a624beadadfa960cc8f25343329293a25260b7e14d2dc60a8eacaae37afe2a25a45351915129a214bba4a5842c29d98329a9c85351915117a5349d9954942a25a4fd15149429a869292dd830a696e5fc55c5242ba595a94a57f0bd252b4aee0bf8fb6a4b4a52b180a9584b4a52534a89fa2a292b2aba92a2ce0b9306948949375345350d2dc2d22e52914d16d2ca4ed3959d572c415d265390b52ba5450d0bfa6e0795449c8d90b1574b705d57f2ce9b98b1e22745a451c68ccd9c35757f4a4c1535591391774945c81a55e5295dc584b6963534b895914d51d7f14d0bc9773f4aca520f12f2a68595632da76a7217f3122e5830bfa52595774947b52d3f))
(br 97
(k 9 17 0x51c2cea69471aca58f62b21752aea396e52c29605bada2544eaea52d2951cfd05b84e84ca7292ab22c41c31ad392c627252c58c9c969534aeb7eb38ae85d47289d0ee5b94b534454ae8ba94b4a4fd51c7f5fc52c0e53325f5255fd590b113926aac83a899252a584d5592964e92615929627252c4e926bf8ac8589593c44eca5afa12526aac89a92a1752e27e9352c52967d9715d1652e2a58c7858d8f1fc1ca588b4989132a5b7ea68234751322b22e42c40fe534b1372635bf32ebeb3e05f4acb76cc88b1ac3fafe9cace167242ca84e4b4ab25d40d98d9a4a35ab2df8acb2eabafe0b155c59c32eabab292859cbf9972c6aca72cfa6e4785b805c89d1fd2562cb0aa2316a6ace126ab83a8312beab24c89c9712ca494a4aae52c7507326411aa689926a4e9260c69610754d55117d1a72d25fd615356309904cb1a585511631636fd4d59c132cba963f91e51c366ab94b0469351324e87295117d2649a855c9d535bf356bd826ebda8e13a23d4b06958b18d70cbdaa215173cbda424e5671fc17b1ec4585f57b23d570c5a9a2f54b28e378d60b1967544595476542c6b297d12517b2c68a8dd564990a8961454a492514b4d5711631636fcd58568a95849b8c38b19670b3b7e51d7b654ac9e2a68ee97832a2ceb6a9a14d2ba4e5672964c8fe25e53426a26a49a5e1892d297967535631214ec2c66553529a59c5eccb96309a93a49a5eab85c57f2c629a2da574b1afe55dbf0b4965494b196d65d4b23d0f)
(k 9 16 0xa681f69cab21bf4354d02ba9292a7285844d9323c84e4991592ea928f69b80b28fa4c8a55242ba608235692ba62525565371bd7f0b6ace1672eaa69495fc29ab3aae8781ec7f14d17a5740995746f3055905fcb99830fe3d957494954fc55c2ce92aa226a5244d44c972be8ab80ad545b359cabb2a18f30e9fada0de1da4187758d611612ae3f456813676a724d5632b2788165264ed2e2a88b1ab209b58c5957b1512d256432ea89495ec0ad13676aa2b18fe14d2a2bd9631dd954dd2f0be89489289c96aac89c842a9ab3aae4984dd5d2c64e470d692f6929472bab39751471fa28eaea422ce478b08356b495d2f6a6ab20509ca4e5592422421da6e13709d21aa6b7e1c32f6a6a8eb39f63f83565752925c252534bc9872c5751692f617b5355d5645e461d5d4849b9571bc4e42a2a690d5e44e48698716a2c292ace09d53419551cfd29a9485dd752b2544a6a1a2ce60cb295129a9292a21a2d44a8c19624da7e05fd5d2e623d4d25453409ab2acb94d176ab8584a894d1dd3f2557514d05fcb0abaa6ac690a1e03124e9f6b3aa24fca486244ea9a2a25356314d26a524c489a9252e4654b89890993124994d23d5728ebe8147655872649a811eb1a9a51c132a895929abc85653928e5aa2a2a2564545571673169fa4ab08c596308f0b18ee458ba8654b894d0eea8af692859d5119715159ca3b2a14d59d593ec7f0a69f65e417acba4a58c13a3f43988d204c48204c48ae5d44592612613c3d86f2ed9555d374bcb7)))))
(br 110
(br 134
(k 7 10 0x29abf952564a88909512bcbd15115128226599151282265891351365fd59053a9a5449a9412a4bf1411412a415727ea6b2a1672aed4a9a4caba0ca9e6b38bb9950ca93233a7ea097e2a22feb39867e8ac84c9fa17e62426cb3ab2ae855cbf2c60c3176ae855cbf3657b2daa68ab87997302449914a79ace55cbf0b3b1e69cc354511)
(br 155
(k 9 12 0xab8655750f35445ed7f1fc534b89652b2608a62f42f4ca97555d3f0a68f627a27a7e95914d1fa3fafe14d624a89672ae2ca544c14fc0d5b3a59d412e2b18534a8952624ac9496552f2ec1628c8a88a88a69595fd391fc5349c9350a1048b16312ca95a0d9ace5ecb18fe4caa2979862ce5fd752b259c9e8d63ec2ceae8c9aa227e2b24d55d3054d2c4a68fb14e14a2c5412cea894d2c4bf9215742c5413245a84f4fb0359324d44f4b3a76ae9827e8b19673262feb295d5d459567264ac8a89592f4564b3a9a9c8189655750c9b2a32ac5aa2b38356a8b2abd86ad41136b1a5e578c48fd1da5746189919c97af62c2574535950c11513cd595cc2b29c864d5d3f4356ae9e6bb85646549b6fc2feac88d29d570ae8b1a5e3cc7f0fd1e65381fa30479ae6a885ecbf95a1a732ad59bf3f4292df9773cd5d1ad8b0a094e32655c32a55c6b1e6538a89411863fba629a5745cc464ac95129a654a755c2c6316a88fe9787e9511512ae5746b3cdbf59cbf)
(k 9 13 0x111132aba922e644497a924656d12f2eaac827c5fa32654acaae2323eb3a25e1fa618c12842ae54855d2f524fb0a90a69412a5890c15642eaa694146567053ace0ac8d65785349e95930c7f01bcaf13ec1a7e32a14b1ac5fa220c3534fd0fd7f03064dafe122654232aea223f460d512fd3f19c0830e65397e798614baa823ec306b69590991922955134417c03895e498388ad1fd5159c15a2649358cc30731362da56404cb7ea895eb38b69672b29f8d602655159cb1986099544ed1fcbf4bd8b09310f0fe5889f8b397760cbf13f21e27ec589f9f627eb394e2ea52cac85b58f51c2d53f060d955445aa5e12f52c29c7e8b54fd8b09789930c4fcbb1f413d61ca0a5e3f415155c7ea7e538a88fd2ae4bc5a986151232ca854a82574bf59c11516aa49215fc4f85da7e0852ec9a8b54bcfb20422a4d577157604ac84691117d45443caba6ab693f2ae5444cb122ae4bd492b2ca8454d14545a97e30d2f30ea58a884297e3f4608a716a9fb162824d426c9aa923648c830d2f0a74fd8b05d55d32425ea49764d44bca3986d78fa0d1106c38b513f0ed61c5a9761da5042ba57b061fc4597e1952545a9860bf9760fd73cbf1863043f0af1952b2878f63cca759c51c59c7b05da7e338a493555c55ca89354bcfb27561)))
(br 108
(br 134
(k 8 10 0x2656505faea52d3504a8d21f40fa468a89325d814e46af611a2655126a5fa9a55ca595929a4c8a597a0bab025e8c5a9a1322ce5fab2a88ac94b17e17627c5faae9aa4a1511592a2b393f2fc5449089fab228e4fcbd26ab085389b2a24c9355641cc4597eab8ab97303caa29f80ee4caf60991e4ad01cc9d5ec0ee4c8f253afe2e65a4ba8febf8ae9512eab384daae1366253f2fd4d2dc3065b96129617e0b73065d4ab97ebda9a16752cb185642dd5d60d3f4f405c986b389f176c78534b7046ab2ab97e17960cb383c855dcd34e46b020ba8f22fcb762d3f54511)
(k 9 15 0x9f94b17f0bf4fc97a9a13f53479834a65430d8d1e6a8ace2b21862fcb889b5ec3945689b545634bd3d02fc61ac697a6a07f4bc173544b74fc25e3cd510a10a74fcae96eb3a4a13513527692aba15d2c6545af12f24a3cc418b8aeab3a7a28225e9a85057513f2a2d78564a0b6e2e25057559d3d15927a52ca884fca5a224d55d15d07f17e5b84e98f2822f4acaa2b3859c9faa255c4d55d5e52569c2f429697a6a1670bf1365449aac69785389f1e688a7a0b4a7a1e6a8ace52c0792822f5512dd3f4958b2e45642dd3d030d514947984f4ad0ac93229a5ba723cc2d2a69594957f1fc2a25d82a24c94d1764aa4a029d8b2dc79ace0a52d5894f53f01fd412f41f4b38b3b1607f505632b44f48a8a6a4a508a092505a926ab9361512e2bd82f85459326d570b3b265fd5909ea824d5632ec17aa883b88d0a16343f9324d42ae5096e61a5e09924a5b82189290a9782dd150ba96e9294e192234bb05eac655c4f45e93527a29a4e8fe728b52dc608b22763242f29a97a4bc17a5452526424a4e899304544534979574d4ad1ac29a728a695d4544c8ae9512b25344ca4a5097e9b83cc9797a25e9a82ce529763240538bb14ab3b2aa8a823169aa4a7882dc3ec8d0bf16e888c63cc62cb38b38b485cac697af61675d5512f45645b8bf2763cc17eba93d1633169795a1575d49e82f2c58bb58caba5e5ea6a27a4d420464aba26426a1264d96e2ee14d32aa88b76acc197e1325649a93b0b726a2ba34499534a727427c4c8a68a89325d84f8992fc2ce1f49d1725b95a2ce14e157274bf05d5595e4c5936bd8c0991192316a683263face60d955442fc979793169a97a92817eb394e3ec29c618bf2642645344c97e132534bb2542fc4f8b71e6264b51751471875ec9a8e628e2965657b26a4097a14d604ad45561))
(br 104
(br 95
(k 8 13 0x4948f0ae94d296cf82964e59f23d7b0c590d2bd51139151494a6a32b38a88b284e5950bd93aa6afa15927529394c896723c5fc9b0a546459c2757d09d93a94ada5452512908504ea52478995ec1caa689926c3cc4c9595450d55c1823cc3951925e5453f6ac6b11521a1511ac1ad7f106b384c827460a52545251390359328a86b10622ca891a31a21519495670c12a245579151041ada4284ca2286aae2a206b106e7ace2a2ab9e6538b088c97b2c6db821ac49735342c2c9aa25782649b0a89da09b444e50bb9365b52509b2a2868ce0a94345e4574a69512da8693679a7e04eaa23387293d2a25788b13f13f0b0ace57aa23588a925047a7a11e8aac64fc9b4bd83)
(br 97
(k 8 13 0x3b45044dd4d394868534d3ace15e9b95719708f16962d4b2ae04e95e2958b2c2b3a5e928a3829659d250793955723c23c55ca58d60a593a9294e8784f4a397209d23c2964e926c5a5e18204e9391eca743c1ca2f819c6b0be49a5e2720a6ad24e4ad13b29a5298213d2944bc5345652952c1ad5d4949d23d7b04bace55c3944c809d5348f24c63c5eda32c247aae59c6b4952f09291e43431e15969d672ae9294e2964bcab9671ad0f5448d05048f59c19b2f647aae2ba54431e5383cb7e65c2ca534a889d2558d23d674941574e4b1455190af0ed27a978b28869293948a8a691521a4c822a979262ce435472b45f0b2afe4344351529ca9)
(k 9 16 0x4954b16d2ca45462ccaa9a504a583b4b922aa8ace15159c08d2b4caaceaba6e0c151cbc98b0b51622a50d092ab2534b3816a535571ec296ab94d27235af614d59c4348aaae5482ae574c159c8aa3247afe1674e4608b696a2ca08d2b56d0a696132ad3957544ed0f10575891895b54b0c18624a690a3053d5b57f62c2a20d090a1ed6d2e45a91a4656749416a2ca54a2211a1722d54b4950d4fc2220f159ccaa725a82223056d294ca854961594ed09ea222c29ca2a4342945e82aea5a1a1512fea5b164d82645eace0b513acc85eaba5453d0c4ace0f69ea7e21a2da5eca88d609d2e46053f0acb4ea88f6a591a92a1e25e15923cb113715a5e82b2a3a224e4e50c9a225850d1370b2a5ea598349452ca6822a4e8e551d11060d3d4fd2511e16a2742965aa4a09d52ca3a2a97ada12a16a3953917f11e13a23ce522a058aba5a5474351104c8ae98b4fcac8d69283c40d656ad29282754b28e8aa5ec4811ebe92909503498123cb15ed4d12f047ad259d894f41675048701c48f5f4b15b42b49e8368ad23c27a5293a14a147444534a3a5e4eada8a851c43859c875a511434a902f539078b1e4dd4d0a693960cca9592e263c5294d495670b3a4a5353723dcf03129293963429a8a925585672b2c983582b4b6a823069e89ba9a72862c9d26e0ca8be4e93726461c6fca6ac659c8f45418723c30e4782d2a698371c61c8f1ad8b52c9b83723896162c29a3256160cdface92a5ea882fa88ace0a74dc162535374e51502a25659313f29dd30a6b161e45349f951255bf59d25464af)))
(br 100
(br 154
(k 7 11 0x15a3cd51356534a88b12b2c98b72bc2dc5d8ae8c13025d4f35ccbd8d65f813a22cba90a149274529822b410a5d9f65faae2ae15726cb71821720ab90ebaac256a1e0b89f662d511410b929a499ab0c08a5172a885e8b9565790bc8bd1722ea56a823eac60c360458cba9611e2ce89b9610b965c0ad4dcb0b02a89f6ab811a65c9d62c15e15a5f99762cb952d2f)
(br 138
(k 7 10 0x4956718605747f2fc57acea685684d95e1325fa9652429a6185096e2ea5689b53492afe15a26c2cea894d3f429a54567494af1752ce4c8c316ea695717b0bb55cae84daa29297e1812ae59c26d63544a3822c62cc36054d4bd37)
(k 9 16 0x2da5f941181264a881292a5752fcc116d0b69512fd2f2b415eb3860cb74fca584aa525c4baa326245ed4b0bf2ea9baee0bf2dd3b1572760af26d4b0578955fc6acbf3129bab22ce332564c498352c2bc2e26ac853063ccbf16e9fada17a0bf8d65c95a252b684dc60cb2a7e52c9b5d42bc2eaab8a595e4d89b96eae96a0ba93ab08564a594204fd5d2756d2fd2916905f8af5751916e9b9820579422b45fa6e0bf55cc187996159c0b8aae5d52f15e9bab225e52c2aebc96769c55d615b415a3f89701ac994bc7995e0b6972b38b392a0952c2b3a5e5bb164eaa22965b415ea596712aa8859cabada25e55d5103c86b5b43166546b544af2b4306bf8a894d4bc534ae9764d9e2928b187994b5442eaa092509fa8254459ca5a4a40ac215159c654c59612ba9f95729625e18328e5756725e5789f504f112f1622822ce4392f2bd370b18b1a6e97851cab93e13f62d2f2dc0bf85957f4dc7d5754729a17530a94815cb70bfada79a7e14128e5b94d4dcb11512c651c535374bcaf2964d84bd510b3aea2cecaa9a52c2c6978484a68fe5049293f2dc5742ba90b2a53428e5a452aeaa08a8a4a57a6e2c65a426e578578c32c57505fcc2abaa3a4252d292841514fcaba4a10a15d27eb2a5258815ea8a6e17f07d2bd5d186a3a422fea5862cc31650a55d499030c7daa252d6548415e0af186b3b16a894b4952f2e458c52c5d4c2a5e32a9faa203fb7e60d6719530a9fa9a14b2741e6d5a7e55d610f305dadaab96308552c099575192ca3560d6c1a4a9f9720bb53410a15d60d252e42ba7983f96e55d6d4fd2905ed4d2a229a544abb7e358ae8b3aa22e659d4d1752ca2ee14222cb765452a823f8282b1a5e16529a5749932a495572ed372fcfd)))
(k 9 15 0x54447b1e14d24c4795e276252a394903f9752b221ab396e25223cfd5357f1372a22f6aba5e0504bc962a695123c0b159c8f4dc62c08f5f5a7316b1a5e29a05349a93aab9167e862d4d062cb488d2c54d59c9b8d98bdafa16294aae4785348f2a24e42fa58c5a4b195162d4d2725b8b393924a9b8534a893959cb1a5e3fb7e0b15f5ab2fc2965252f0b3a820d6a59322c659d4d167292544ab8b39634bc2a2359321f659c548545952dabca9a06b2bcbf95717e9d8ab9672725252f2ae59c8c9261ac52c4e4a894932aab8a0ac64c8bd8234c1132498625a704cb1ab38fea691ebe8a494d0c598159cb1aa21575445dd3513925e1624d54d1fdbf08709923c524978fecb8a685ed4d5fc2a23595e55c6543b85045f58d2f2ec4bd474dc03f563504a914b2ce152c0aa2438a88bc989162a093216e18b545790b12964c859c8717e68ca5952a6a1a5682fe9d8bd5a40bd56537276ae85f811ee78fe2dd67544a585d49eafe29651c9eace7e84c8b191e0d3b1e5fc7f0ae93247ace9c8358265392324d452c9aa524789497eab81625448f1fc5489a96e0b1296be93216328e1322c5671fcbd4bcb9))))))))
(vacT 117))))))
(vacT 115))))
(vacT 145)),
(brp 145
(brp 123
(vacF 123)
(brp 103
(vacF 103)
(brp 115
(brp 167
(vacF 167)
(brp 112
(vacF 112)
(brp 142
(vacF 142)
(brp 152
(up
(br 120
(br 98
(br 118
(k 7 11 0x20e2aebca9a5757d2ba535391bd7f07594e14d56c2846f30c6391e08f2fe7e92ab385fc27c5757f55c14ea686556d2baab91e9ca420a515a26d4d09b3f4838a692955c1fa2b430c8b0a715a69afe3f8b68698c155c18222d7f41c9f52c3124d4beaa252414eab8c484298932563048472b12635392f2325675352f)
(br 154
(k 6 10 0x1070aeaae798305570574c68c35fd5741d590ae96d55c7985b5870a6926bf9775645d4c95750752c544bb8c686357f30c5aaae74809b29c65cc355d75031a53a9ac3ac61630a70479862ed97544bd5ad2f)
(br 134
(k 6 9 0x2961722d2152c397952c2f2a5852d79294c4a9a7e815d2bd6722c254ac85357f31ea594e7982f57508b34a625952bc638c35a45a410a5d5795654b030e90ace55cb194e2c652cc35352f)
(k 9 15 0x16b41c60ab20af0bd23d3918214b2b5295742845696715917f52c2bd672342bc4897a1594e4b19750e0846b4260d954845fcb997917f43c694bcaae15a069479235392b25797959d5d1f44e41e42ce57a5ea8823c879662da17abf8e52bd4b0a89d2484ba867c468bd5b4a88598bb15e90ace1752425796343d6b17930e43c11e488a117615a304648f32bd675748b15716d316bc8ab97f5742bc55ca595d5fd591632ba55c1b42b46f08f15e7988559c234614a52f20af59cc39575754b1e410f1b2a8ace5ccab8b18b3989292528a88a9292624af136c38294ba95762459cabaa2bca5e11a07d136528bd06495e6244d963235070eb1892925291e9094e2964841e41e5212964682ce358d25e8b18ac9572c6528544692f52f17f2ae2fe1422bdbf15251c6f59c7916716754431ad8ac69785b5872c630e59d5d0a9312356d1aea26c5ac235676352141c1b4728948a91bc63c634ab95d5fc1755b57f2ae59d0f52c0a75ccbcaae152325672c69795a2c63bcba8a89632ae18961ca8963234d5b1e0b38fe2c6978ef294544bd63461cb19750c39632ea528a917ac68b197555d7f3a4c353405ad5129caead2348619790c2ad22e4bcaa297851cb19867485e48b2ba04d8fe29c479875fc8792f30d4b18515218d6e4a89752f2b58bc9c10a59632eac495237228e59cab8b19752aebf9d22ce5e4b1a5e52d850c49d22a52130c624bc8c4a961872c6dc868d392f2a59890b99634e4bca5ec2862439484a704daf202a57f26c7f11e6185fd3909f2fe6c8d617f2da9ca420690a92bc4d94e0bc94a29cd91672c69c8a930d2f061ca891658cba897152619d25ea9a2da19f59d5d030eba95eb48e92cea386545d4ae9635fc6f1d2a6859c5e4c49852c6bf9860c35fcc2ad22fe30e4d816658c8b152bf90f30d75029c59afe879870c359c685575754b4a4fd))))
(br 105
(k 7 12 0x624ad43417a949893f459d852d258d412d63b42f42cc578a597ac28b93f40ad2f56714d5d50d2140a0aeaa596328e838489da1512641025685e4a3aea5ea82296282b39472bcad0a09475d4bd4a42fe5e9da7e82b65e9591927985e8ed55d0d2542967e8296ae97a8382ec5747691ecf8172ae9fa2b230cbd1dabfaae9a855cbd14202457f15eb3a9a030d4b5345eafe4a5572b417243846a9a0fe17643837eae96b564bc9391acbd41ce5)
(br 108
(k 8 11 0x5d49796b2c654426cef2f42ee59d5d05eac60c7176b18978b49672f54b2940b32f4a515d1d4c35d426c428c89792c63ea5e5d94b2c64d9865482cd6729658ca76d4bd16709959c4d9863c8b5859cb1afe619d2c294aa69fa0284c35d42a25e90aa6959434030d751fc4f97aab8535630b192aba863cbfac6a58ba94b5dc29a6195d0254bd29c5c89b16629cbd14261aeaab9fa0bd29cf31870ca8b91862d5575d42ea186a897ab5810a564a72f418663587535634bd35)
(k 9 15 0xa6ace1632942f43f9729785d5290a4ada08d0feb3854489152a5b12a68545674e429ac48bd022589152a6aa29795a3125345354b2b210f15a46aa2087a9a599521872ae59a6a14d28e4784794a2a4ef3042b4296b694d27c5452f1570abada52d071633a4978608b5a5e768043b2eab94b5d457a0e10e254c11573a458cb59571755452f2f53504db12296136a695a0504a69524d52f29c5d4b69352bcf3434c91392ba2ea4bd412522c661c23d670c394132abaa8e28e163265514bcbd097aa252c2644bcc351c08f294c1030ca10ab9324d90e2ea7497aa68b38ab88553425469cab96a19743d7552c2bc61a8e9485d4991751d414ab195d32a59c9497758ca595d5d4ad0a92ce4389912a2c65acb39473a5750b4abaca97a0c98b9a5ea3ad23065d4b3aba25ea595d1d45292f2fa1675f4bcb5e13d2da8796725eda8c4b826645e96d43c6acb3a5ebaac65aa827e82554709e94b28e59cb55045e54d0a513e54459caf3cc15e58ca595d15d3cd4119255c1923c842d672ae43a9a568a08a695726c056b4ab194b504ab94d3f52f43405eb4eb19d22967e8ae821c749261fcb50b91d2574608608e92d42b6ba832a5ad972b6ba96a575af27d570ba85757752cfd43c30e50405a8a55f54124da71875345eac61512f4ca8bb5ad2f4d4216b394715114b55c9f0be829551614fd26a19559cb196b0a8afa189545853f4ad06557955c504a68615832faa893513d1260a560d5123d6326d2f3b4c7))))
(br 134
(br 151
(k 9 15 0xc92d4152648b69ca1352f460c4c9ba7eac6a085784c87e8e530d73018a30da561cd90c51b2728a08629a52ea4c82a4dd0c1b0e62b120c594e5c426453b22c39b27eac60c4acac383246c9f631e61cc35d40648d962ca716e60d8759c1326283646494ec3818a63b1276ac690a9a2e62b2bc81862bd672b25e84d8b398e3649965404d8c32dcd965c16e64b1214e07311a4c8a726c578c30a91b24598ac38dc85b4bd31c2da2bcba97117a5a85e8c48b2a82799526482f461d9726c36e26d950ca93630d752dcd9065cef936d999f15e0976cc1b2c393630e1e626d952bca702dc9b15e888c39925a85e9731366198ab4a8e2ea1da3146cb1a029d7516e5a9920b92d4c50a733e05eb2aba9650b75c49b3659709b0e51b2b18c48629fa67d795345cc3145e8c75a418e18e3647296e34a62b0eb28628e55b429c4caea1060c523ccb966cf8b487e9693142b25a4b8b2a6c808f264c759431d690c716a2657129a5a42e24b88b29cc53f40c9b4a4caca534655713658733204c8bd65cd7b2a0ca96e5a8ca94ecd865d650f318ebc832e6c9322f5956cd7526d4755c5f461830ea6aea1b2b88638e517a5e419161d4d2f25c4d958c505693f42f26c80b929d875d5570c71921716acbc96a1715e45c4c3365634d432eba8a6af21a961429d7131a2fa5357506959f5c4beaf2b18ba80b522d8d36490af2ac82f57d2b25c56931414e30caf05c45eaf2538c30b18b930e6198e7e8b499903f57d29a628c95e4a90ac98a1622f4a09fa1352b2628bd0b91622f4ac8a0ad26390a5a86284394d30ce55b54b)
(br 135
(k 8 13 0x16a365355d4b389a97752c05aa6a5dc955d432eb88c3aca624a8a421a604ca763aca71366cab25b836575067cc8aba58a76062d6b4d4c48995d5512ce0bd58caea822822ba1322e2ae98e30cb91b29e81574a55d3145e82944789b09b55cc51ba5382eebab762bad398e0e55dc5388f16d65c2f465d292e2ba85d57d05d4cbafa62a525c57f1a92e250414eaea52d3986a59fa1512ea628c900c569cab94e7589e936a88b5a6a6c85440feb3b12618d90b134ce51750908c35ac5d55b61c364728364a73ac29c9b55cb70b3a52224132ba967162638528ca9792fa2f2ba92a189284488a91872f23c9622f22ce61a96628598af0a12c4bf9792c45285fd632a4b596730c059b22ab9672c4509a672818631c996a41624cb126e8a589e94b26c2ea132b392a2fe59d4b30cd93f54d)
(br 163
(k 8 14 0xaf315750e55b42eab6a9a31e7981e48f047986c78bc9870628d91bc5e986bf9fa1955644a830c952a42557f2ea26c5b8af2d4c90694af1362dcb517f30ce517f1862dcd902f4a73145d422c5395e649e602bc955fd2905eb3e638618bd3642bc0f2255292d42f261d7f167296c794e08b30ebf85e95e6198a7ead201323149f365a5312c38648dd3cc32a5e5750bd5a4fd48464cba816e61ae664cc385b812a5e93212a6195ed785e4c508f30d8f53459c2f262b1e79aa21b20eb0cd9d6a594e22c5b98a0ccaee296364a893613b664ba8d95fca71fc6384ed7f0b51cacf8136c38b12ea7e98e4780caaea5a8a9154484ac94b33e4598a0baa222dcb53242dc2f2a587587e8b71cd7f29cd90cb97909b2b65aaea1751322ea2659726c26c8f1063c83f4a89870bd2d458aea13620d216bcc727d57)
(br 171
(k 9 14 0x13b2c618a528eb0bb13536429cd30bb13b14e2dc911d662b7e1762dc52ab61992c62964d98a0ad2223ecca90e549215d4c90bd13620cd91751fa2c6a685e96313621d512ec1422e4d318a1631754d45f2ee4ecbb0991a62ce52cb198a26aba94ebf8fe13b2e42d42d4889722a4568bd2eacf85a42e4caaea75852c9b2cc29ab1829cb894d3f53b0a694b29ceb5fc1592e2a592126c2764088d2e4126565970b11712baa593b56cb367cc51631a624c1753f4b58934d5971351323123f54d56cc723c29632490b0e1922d4569a654411e6995178c1e4a888b14e41852d872a24c826cd30d35642ba5c445b0e19726cd352ca88a68b7484c50d9b2e15168ccb88f63c2b62dc2e48f2d426d4d05c932a8b5e1720b93f4b50bb36aa6b3eba93e163314132b188b3642eea59ca13b2ca7d8a6845b123cc7e96d26d9f31ebc87297909b16e7d926e984789b16e1163f5630d91ba2c622cc566416e3148b1362949d9ca1220c55e4eb0c51b2cc85dcc514a2d2624ad05e54d2c4529fa728d611629ab18e524dbf1752222647e84d9920b196d4a49109b2a45a4ba9d66282b45bb4a2e2534fd17f4d4d929c5d47e81fabcb3e15ab1a9a4ecbb159056ac62b2644265931916bd3b5ac15a564d93ec314ed544bf)
(k 9 12 0x1755f4a0a96548648c557431e1725facaa886195d175183574b88d94f40d3ada72ac61baaea8231e5c44a4b88c797d505a70bd0618a7315292e2bfa96544fd01fa6397234a6caba0b50699fa5c8dd12961d752f25a4c55f45fc638bf1a637e1e6b695ebb8c3ae2a5832a2d4c95a42bc6185b90b2fc5c8c9575414441fa296574913142dcd9053a42574d31a52ea18752cae9fa6183acb198a32414eb18b5899544ba9861c3326a89632ec2f2a59630d319215a618c55757f1fc175242544bd34c6387297530e619632ba7e860ceb2c6908544ba9d630d8f15d1a6cf98a4787294e5044c862a5214e6e8c52a5893f45d54b06e9fa3255d053b2a19234cf329c4c8b761c192d2aba908bc8c51ca2646eaa257862c61b2a5ac3641ca695413f5630bcada0e56fcfd52c60c2f2628d91793945e46cb067e818ab192285aba1795ac30c8f0bcad61793146391e5681526294e7982b2488a93941cc4c9791863acd92dd512fd4d)))))
(br 148
(br 114
(k 8 14 0x157534534790615473f5690b3a9a768296ba9fa5a8c19672962fe59d4d1672fe2ce5b8bb0bf849aee4885dcfd26cbf55d5d1630bbabaa594700bd5d597505630c4ac6312bfa961632ba3bd4b5dc4ec0b165c5daea5754115b14165d4b59c5d4c285d57f1750af16e9e9deb4a8e7e8b19730a918d2dc0fedf8a598756c5d9fab38ad96751d4d07f2965d46bc5645f1912b24792659c1629a8ba9912ceb2b2e091534535892ee5645344d42b54d179684bba962ba535591e42eeae9651911913f4d2a9a4a84d86b0644ad14d3f46b1fc5246289b1ac59b7e51c6f09a8fd5d4c485d5bd2d2664ae98a47962bf8191534b2b1215b5d5352b424cad8499352b4b705d4bfaba64535048975314588c4952a69fa5faae618ba94b28e0bab2ea08baab6282bb94b058c5d55d2b541296b382cec98b75a5473f416e2ea61ca582963595edf91eb3947534186a68ad9975d465d592ce1362a45c85c89b2b59f55cd3)
(br 126
(k 9 15 0x1ec4da960b50cbaea5ea82306a68655751952eac385a49516aa08694952eaa6ab62b658c24cd3aeea5a1e32a16a2bccaaba09915e08591ecf8bf15ebaac6a08608bd0c15741822f57558d4d18518261c65d7552d670b52ba53435e2d49b0be65c15b15b655752ba9a83045e8b132aada9a47b3e0baa9abc89a96d32a76860aba5faae13659c59c0bd5d4c992a7782bc8f32615e1364796acfad209b5d4534ba8ba89b23d9f55d470625675a4332dfaae1a760cb3aba0bf962ae85083c8c70e095e186ba9875f55d59c356bf987074b0e30d0f0588c75f4d89b959d63030ca1654284bd382056d75654a10caaead2abaaba9a17f18f5e475430d99655750132ca96aba9d20af6545fcc317d18559c6ecb997918535ac3aea4a811e5789b14e30d870c9b0a04597abf95738a6656d1b318f2fe67dad5d5792c56951c1872f2548c134abe84585fd79034b7abf98932e4596330d7d5a461c30d792ae58c15261acea6863cbfaae0cbaaec790f2ce5fc14eb497abc862d7f1dec3865c32e4795725d0f1de3625e4d19a70a92f57f30d751751860b196abfa1e61c12e61c488cf90f0fe5cafa5a5670cfafe2fec3aaeaea96628ba8b1a8219114ea684f4b550416aa0a0e2ea32a2ba5a8c52eaddab6c394b15d057ac656d4104398214e5ca96bb84c8bd02f55b2165090e15d254ba856d3d17d52cb52e42d4ca8c514158c0cd91ecfab636218aa6b7eae95e06549517aba8be8c5162aea9a0612d25ea8287ace2ce17730e64cef0d296a20e64d7967d6951c132c897905d5790b15b4cb9360b69792d59517a1792f49b0ba96d2d42ea5a8bd65c870ae8b3aea5e4b696a5c91ecf8336ba9630c530d4d0b94d50f55cd3)
(k 8 14 0x16341d75010f21ca134cb4aea60861d632ea5742c6c08b39475d4e916e0b2aceae94741c51c52c2c6879475d4e931cb5055cc92a429a8785fcc319f17e5fd5d55cc1055cbf98629cc115720e19f55cbf982ae97a704b996d17e234bf8608c6a96c0833e5fc5f98236aba18756c0872b4c91d2ca8608ca85fada569722ba5b57f5d55702e45b5955d469aae8396a9a815232a2e4b55b45eaae20e15a1735d45b8ad2d467c2e49f17e2fe59982ababa2f22f275859d4b08b1423ac5fcc355ca90d2aae0d2b0652d0f0c3b4a5e55719559c915754d2d262852c5fa6a08d2feab9630a596d55cb560455ca585f817e9d98a839112d434c41cbfa6a0bfaaea58bf314c1574ed)))
(br 92
(br 158
(k 8 13 0x17521c3f415a3f83f97a97b160fd21eb38505631635452f69c25e9a8b895902dd835d5412945742ce3196a888a59592a20bd2fd6709aaea2b2bf8b88b74450f1750a75452f62c2f45a8c8a7214ea897a6945aab214e14a618b54442c65d4ef0bd2dd410505634bcaea6ad39b21712ca5f563077ae2a58bd05eaba1322f4aea96bf85a8264b55f54702f54130e5fd630ca9752d44a8e50ba96abeab68785e8e50aea225a86199508896a3945eb0e1ca2f59f16b32a0c5b9ecaaba3fafe10e2725e8b50ae995444fd2bc65c56d7f0728bd6e44291e87ace698ad85aad24842a42d4d32162e2654fd0bd0b13f4af0b5132282548769fa0c124d0b2fd670a0ac65ccad8b897d2822faadb0e152132204d317a3f56743c5a4ac830c4cad617a3b49aac6a89474bcc7)
(k 9 14 0x2d6169296438b15046283f8b159ca59752b42ea5a5414bc9c98630416e5e8c10ef0bd34d4157412f30caeaa20bd36458d2f505650b3907063b1630472a5ea893913955c41c60860aa2106167296cc8bd315390c5a5e4e46084e48f182629cab6841cb50b395a728c1063acea8841c9caee7782c5393155d3b46545a9a5445792e229cd5983167316bcae23b54b17151c1732ce6282659131ced54455cb4817f295955c5990c59875c461c316b898616a51cadae261b125e51152ca8aea097a8e050b0e62834c3c98a618b552d710c52b625ea383ccb898a30d4b44452c52da70a8b165e93b18b12f15162ca394a638a897718e16755c9c9621de27d4b0a8b0651cab84897a9798a76ada06297aa589d85a98e16a59c52da5314ed017ed396abb983079887b4ebb85aae2a5a22ae85a4a894b2ea2ba296ba8992c49505fd6752cb5059c5c50f0bcac6978eea580fe5ea5ea884c8b492a2d4132588bd5d54731c0b10af59d5d4ec4bc15e9797aa8818563c3cc5eaf2588c316ab4a8e0ed18f2c44bd7129c5d4a89712ba4c82998623c53ac611e16629d2f544ba85e57f2ea6997a30e5741d6c394e27cf352cc55f4fd0ba9d22c62fea59fa1515ac19f6ad7134e16a34ecfb0e1812eab68cc879af22fd5d5fd4b41c2a2ba83056b56458c5fd5d021d6d2d4574c541d4b43c06cb4e2f25eaeab187e85e8fd61c2f4c30625812f2c59853b465c2ec5399721c15e359970d915e5f4a72f56b5440b51cac0830d97342baada5645d4bf96d18f356316d38a721c5e5710c31a729cbd58d4b4bc2f4768b895d3f42ea728728b557425e5a8c12e63a4ed08f5d45fab665cc295117530a544892e21cd17eb88f35ccfd66415d31ced0c73ec12f5ccd90ad34ca702eab1ad61822b4b543c3ec7683257518221ca74bd9705d4d92f44bcfd0c297e4bced54407514263821cb896a69b3e16d2d4bf56da755d35))
(br 99
(br 118
(k 8 12 0x7eaa253432a908b29712ee7489ab32ab89089b1762f8c51a63041e42945f6655703f563504c556cfd2ba1323a521534312ad94d4e41e46986299524c6646989365c6555b55c29a5b55751c8f67c0ccaba58d0b0bb3f4a890e2a216323c931632eca50c696504c97669cfb58ca88b695116d5dc5b5892e21fa305350b3b7e33eadb2accaae5f8749512961633f4634ae921524a38628d38b156d39296bb9de062b0eb594d2ce1875954716507ea8e4796714926a26599182ab83156b167534182b696555d390a3983060d87315115b54b034e60d895b4314778bf356bea9603cb56bc97d5049e837e60cd5b123bd2101e58526a588c19ab2f460cc497d356629fa1de3142cc5f8a524cc1535630c10abada09960c3f8eb186b384f5a526ab1b4e28e5ac17ac28c50ad14a5e5ab58d7d19537e294a5182499837042653d01a4a51fdab58c534c49830bf6acb6a960b360c6447f59d8b5452f)
(br 154
(k 8 15 0x5a8b19fa304a58655990cab322ba1751825755b32e5a8fb23d9f0c10609262ec6655d32a5a8294fd17a2b4fb2fd5702f4fd1b22ec1fa2f5bf1cc2f423cb517d2a4528a15c4bc8bc98b2f4fd0dd17a2b4d96ad4105db0e6ad4d1872d66555718b1865e42d4634b18ee498bc8bc8c358cc3b56a58374528ad17ab187e8ad17ac38498bb5ad514bc32eba95116b2e6a694b0bc9975d417aba94d0a6b0e9eac62eea59fa2ea1412a25349358c24d4b4bd0f)
(br 158
(k 8 14 0x26d5b2d4b182642e25a9d22f563296a082d5410d7b4e6146145e8dd6d54d17d041b5ed3a220995f55b61c075132294b530442c6997a16a0bd574a08a51863d830cfd1832165e91e8785e84187e9662da36a20cfd2a2b59ba57814a21c5e96a4789c9511510ad8bd5d59f21c2da544dd16a3f4af5acbf59c16a61d392d219f5656b0c396b16a9c97516b186a8ace0c18bb694c29fa3bc14a6154d5458726414aa8814a61587534fd15a2f4c316a1a52da5a9751b20b49b25286cb4a052ae260cd934eba9faa0ac6978b3833eb88e91d44bcbd1e6b48504c3b3e18626cef52d47)
(k 9 15 0x5b44e4ba8af59c2dacfaae1422ce55cb15744bc5f45e8e618717ed38d2afab180f24858758ca51872a255c1d2b1a1e2fc32a2c65cc7761d2f26c2fc484a89890b3975356a8af2979d64c842d11139042ada88ace17e315570c8aae151272b395e05ea725456b2ae5f8ae830e59c99186b5aa24e50f1572721b531659d871671671dcc35452f5942a24856b0f615d2da083265515acbf026c992fd570a893218657a8e32669c42d6b02b50b57410e858af2a2b58c359d0f09b1262a258cb98ee59c2da4d8b296d2ce2cebaaa26182ceba952a0a5ea69ba0588bf44557069c79aee2ba315834445dc979572ce04cb0a5d52f2cec582d426d874bc878bf2ced3ae209796a29421c529623b859c992ba62afaa584c8b5b0e16332a4ca5ea88332baaae59c30d6919f1671f6ba85b54b2ea35e23cbb868ccab3ecbaae5a5b55c417555cb396a2ceb497a29659c9085d4c31323ecb10ba97952ca88dd823c4a95e5d4b512f30d692f57d51c2d65f82f25b48f67c26d792dac996b2fdbf06555b26410e26cb19323ecbf69c15d42c990730c58a8b2a3fb7e56caf021c579663ac654bb264bf59c778588e90c292a2c474ad60e92ea4cab60fa30e1b542c6990e32a5793230d6743c1b5316b39576543b9ab0655b555d791633562c655c931730a51dcbb30d2f05d5570795b58730659c6e856cb39863ed7d51d4d17d060cb38e91625eafaa383a8b4afa3165f45a56d2943565a415a3a96abe8c8971365a558c18958c5f4b56d4534b38529b2d2a96061264254d916243c32a5e8d959d5d16329603649517134e74b2eb194b43c3ee1ab2f436599312d38bc8bd30662db70992f2316306bc8d58a5664d96bd630c4b4e61d4b4bc58c5e4b4976061a1eb1b2e2c621d0b59c17967d6951d75504fd))))
(k 9 12 0x564ad90e4ec52c51d752424c81264c90e6085a92112118228e5a8d62a4bd0b517a182bfa6a0992d406258730d752548883495b4d4c10b38d62fe6557914b4e40d24a9755a4bd3f41935952102454d16356d870bd16acface768a58ac97959c5644c95d17aa8857b4a1b56721eae9491e42f48795d0c1b0a57567245391872d651c9790f1d64caa229613b61d672c62ceb5a72548549712925c4a4b4a152a89320a9544525395e42ea879515ac2c55d30453429ab3aba122a88575674e4ed0a68e958c292b594b2b6ba88782f56b17958d2f544aea6a1671675753b30a2f4ba89c97957567030d672f2aeab617a5c5a530ac38698b8982768b39873564e55d58d4d05ea5e60cadaa218705e9660e653af22c5c1534751322f4c34bc2c669d7f33e1862f44cb2e87817abcb2e0aeafe61ab62c634c2ba2f5791a6cf8a68bd1a6c3b7eb3a960bc84d93b2d41d4c32c40c39625794e30cbd5a42f453825c7517a264c352d473f4c5)))))))
(vacT 152)))))
(vacT 115))))
(vacT 145))⟩

theorem cube0 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, true)] (rootT 1) := cubeAll.1
theorem cube1 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, true), (103, false)] (rootT 1) := cubeAll.2.1
theorem cube2 : ClosedP 1 [(145, true), (123, false), (103, false), (115, true), (167, false), (112, true)] (rootT 1) := cubeAll.2.2.1
theorem cube3 : ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, false), (151, true), (99, false), (95, true)] (rootT 1) := cubeAll.2.2.2.1
theorem cube4 : ClosedP 1 [(145, true), (123, false), (103, false), (115, true), (167, false), (112, false), (142, false), (152, false), (117, true)] (rootT 1) := cubeAll.2.2.2.2.1
theorem cube5 : ClosedP 1 [(145, true), (123, false), (103, false), (115, true), (167, false), (112, false), (142, false), (152, true)] (rootT 1) := cubeAll.2.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1.H4 := by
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
