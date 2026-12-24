import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Branching certificate for `Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H3`. The lane checker on `Nat` bitmasks and its soundness proof are
adapted from the merged `Green14.W_3_15` certificates by Michael Siebert. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3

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
    ClosedP 1 [(145, true), (123, false), (103, true), (163, false), (171, false), (131, true)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, true), (99, false), (91, true)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, true), (99, false), (91, false), (97, true)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, true), (99, false), (91, false), (97, false), (105, false), (101, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, true), (110, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, true), (110, false), (135, true)] (rootT 1) :=
  ⟨(brp 145
(brp 123
(vacF 123)
(brp 103
(brp 163
(vacF 163)
(brp 171
(vacF 171)
(brp 131
(up
(br 157
(br 175
(br 168
(k 7 11 0x5c8d90d905588b62ce579c2c22e4609da36472b9e19d0c35851d33402e5355eced73c109186bdb9e66b220c68dd3558b1cf68c27c618316f38bca1eb59aa9aab20ab0bb35478af60d9354788788dd75431a1c25f5b1195584d514a3498610f5f4316d8ae21aa382cc97d1aad78b9316d88474991863c59d5eced18b34663ccb86758f18d65cc58d699d32abdbce3161daf38f11ca65c7f5ad3d)
(br 156
(k 7 13 0xe16752905e57d2ac788dd5253567c2f6304c314a2e4b53b4778d91ba3942fa9a816a768e562c3b472af2aeb3e15d2da30ced24a375912fc5b4b285f4c30e1624332cf870c68929625cf62c1567287a8e54257b575670316559caae85ec5a41e57b62c2ad8d574f503c57f1915ed0903958b5ed5d4d43046c8e549559)
(k 9 17 0x1ca67c1e21e26152967d25019d2c59967d1d1caa481aa6199a4245f4c58608e52facfa4aac8cf97b316252d298f06ab8616abe98b16e7a86a8ef03899a2d4609ea1ea3645ab46cc81422ccb10b30e163cd55ac1766a822c559aae1a4a72a7a31a2fe614cd2522f2614c4b3e3c40ef1cacf8d949559076b320b5ab22d58d19f5a4634394b5ad23057d0ed664d50e11da9480a1172929864382c59d0b8a4a654a122c4982d46a9862c45fcb58c696949422db1234b33c43541c29497d332668d896b5a45ac67db133a7891e9eac613d79c73cc88614d539459cc49914240d51094a59d79c292624f10ed3123c52973daf5ecd58695cf2fa33433a6685c59973d910bcb866645ec2f6789996fc7f1892f6e7ab219912ac68664c139e1fc8f1991ca50a7ad184246b09e9e26183c46e9864386a84d4d53944d47291d09f1425e4d5664252424cd6ac8b1261562cc3322ad3d09f15a2accd70cd582fc66426acc90927cc305f8dd27c4a4349a12848b084b4255b8611d25266b56f38ce0f10a11722fc3642e4f16647291619a394b39e72adc31250ed4a45f866b22d58fe1162cc16a3148b156cca1e1253341a12cac09894946c4664789aa3b52959c31a788d524a0c53c5295641862da5c48b70c6942cc609e2385294f5cf62c2f29a8bca3a4a41aa948c5a3a6696703958b734614b89676653d19131659c0d16658b0d559d29163316159634e54f56b0ac979354604335092fa798304b19793542f260a52778bc9ca02548b4a46ab160c162cc8a7a17d4a464ace5e4f14946643329e92526a788156284c33041823348d3b4708bd8314ab1426186293e78a5203347d62d992c6424564142aca7a72894acec6ad61694f494af66141caac9992ce6b5793559d0e512925449460ab21e61aa728dd2525f83d4c10990b3354e54f58967d5d)))
(br 179
(br 174
(k 9 15 0x1b52cc5847290970d9b0e19993145eccd9c2d782ac518798dd1cadfaf61560e55edbf3845ec70866cc1b865ecb71c30a30a33845baf6d789e022dad2d6c5b861091ca2c245b86cd86356d1095edbf0728b5a12bdb5e3fbce0d125217c3f8384d120d7b0384788dd1ca379460473142fa1a54f58962c31251b06708d60e516a558d609566c8b146708b717c3542341fc4598a7887097229b861890ab11628ce170c0f24186f1461ac1bc5d8b30948d51611aa70bf63588e8a311a41bbe1e2384ab0379463123548e9291c235b86bdb5e0ee18b1acc498a08b0ee6a8b91467080a645b3662c7f0468122358956346e9c2424d50634849c23ccd54a41ca3543c8952341ba42479314f15edbf2bc27a342c88d8b4a37e1c524a395bf68416a578e51469eb86c48312dfb86644d281e251891156e1894b1ad0ada1720b33945a9e2354394b70624f11ce358534f11bcc50d51461413946a8b919c0e55046288d23a558344931992b2559aa2e4af3858307ab42057b2a468579c2df831a6a5591916243947ab42df8354579560af3c4a360dc300f11bcc51eafdb4259415e394788c9715890b51e2c1b5ebdb9e2b262469472872afa0dd394f16841aa788ed0af14679a522525ac304728a31e23759b08e8b90f14a5e570c6344241acaf5e494afa1297ec2f27892966c0c32d6625096857d5ec1aa2f2788b94943551d26215611e2fa5e4793c45c85c9ce9cb4a6282d56321234215e2d442b7a272504c49ca5f4272c6885664ab07ab32332429721892d462a520b573c1422d49318d2125985a9162788496b0b5b1a5e5a509e8952445a9096243757b09e895625cf2bcd53859f)
(k 9 19 0x18934a1b122c72ada0f111630d9b2bc33a3545c8ad27a3d48eb121294f4e167c4f45042dd25695b7039460afa7a816272b129e87297f0e519a6296d495591a502dcb51aac4b6eb081251a2c58384d51563158f79c5fdb707898a15270b3e0d50d1314f12bdbd02c4c6a4ae18cf98d3441a2c48cfa82be80b12bc6698a928d1189504f105095e3347088d354e5534634c18a6af606b1065785f58929a24a628a695245b3e15e1fc3945f4ac94d67c2f2d998f33eb485c9613648b0bd99f0b51e2c48d92544c82d46c90611a16c7f065cb92523f8a616a3946c8579e23796619731e419760be94d6245e4a6b66cf8e79b332ec79160fbbe0bb106312cb9bb77c65cc186cd4d63cdd97f79c2b250463d6116d3c4830f12520a0b4a2d495584949c25b462b1e5fc365b322c31a948fee78282928a691d624534c509e94d354949c245b3e2b83c4a097b2a4334e103b52965c7f0a69da3d42d46690938478cf10bb30c624534c50b529a362669c245b3e47ac60c19975b41e2b6a4ab19650c7ada05798a738f51da94873c57ada78ab61093945b4a09093d439415e738e53141cae1ada92ab233e15e374384529ca1da2bc504e562cab0b197b23467c578ed18931a2c579314f153539))
(br 191
(k 8 13 0x18a8e867c17acfa52628314ef99d67d894949e82da425293d43125ed6b4f42fa33ec498a17d3046c89119a77839cc50cd3bd6d49559070a3a1ea1ea7083847796272afa23a4f4634e0afa6a83bd7d3c4b0a920cd694e098b5ac3c5a30c51ea1de6a8152e0a4a344f167c3c5ab22c1c26a8ab0688a9494f12bc31292858afa066b16929aa18919a1892bc488cd67d253c4e55341da3f82bc6b30c2e45a45a9de38484b3a2dc5657918a6a87a8ed4a48b0a919a1422e43f9760ce65c384cbab273ccf8385292c23f96614d67c5989514e284cfa92366a699a06a8a73bc70b3a4c53d0bc9d764c1cabc8cd24a1ca3c5096cd5922c5758c2f2b08162cfa6a595291353c42c25589a8b13c5490b299f1795a58b16d2c678a9a18b5942f678a9a0d13c42bc5ea6a1e2364f50f12fa72b2a0f11ca9a97d424166738609de3952556539)
(k 9 14 0xad816eb29aa3c49485658d3322a4948418a912678a7ab186e86356b0d5594950ceaf61aa3c5634f451aa224a1911debe84f4d29c23bd6132e13d5a4728f10c9a7a87ada16d0a94948e9621de394bf0b49c23c47283c59d3bcb6a7a2b89e8c6b9e2d4cf91eb183949e8c543c5783126293d1de9499967cdb862415ed6ac26286247791620c1c276c8b176ce8cf98a2b8635cf17130a6259f23d631692f258433ebca6a21e2bd6d4e55b06a9613843c462ce53bc1e2578e55ec5a4364578e53542a4f106c8668c522cd50b3142334c48c50a918a589e22b85a4c49e247ac60e52ac16d2bc72af62f2589e29ca9a1ad1aab59611610b4a826aa9a2b65851d0bc9da2fa9a86e9355ec8e8ca9090f16fc4f94123ac194626a5b41da37472a6abd9630a6891172b0a6abd9630499aa156364394a319d8379c5845843b56d5ec5856373c5046a85ecab1861425c9da8797e0bd8f16fcd68d55342125a48f1093322844a9aa8e99a16d6545842e56d3b4b48768674508b335478a820f130c43ced0b95045711eb186c5991612fa5a59d36e2bd5b18b0dd16d1666a8b48b33c4c58788b3316394584c5ad227bce1a92d26248d2821563164a9aadb8354c58b9244395690729aa13230cf15ecaf5ad3d5458f))))
(br 177
(br 160
(br 183
(br 114
(k 8 12 0x19620cb70bc8b21ac3e8a122cf516d15a245971a65b4c4a1e2d4d88b69529886c97d2da624ba815aae9a61522b56d67c2dc1425b8a95d4b282fc659522b56d6c5090b115a0b1264f51650ad5b50913d2ba594166548b15b49107f12215d2445b4699ea1a62c45b4a942470916cf82f2b69652ba4882a56d2ba708b2856aba1a7396598ad5b5096342da54989054ada574e10664d8afa574993d45d4ca98d2ca1a731e98ada8496a478c499f1672b22b216e6c98d2fa9e96d3840b362d6509917e2455d0915b509354294c68d289e8c9ada4582c4578a95b5b10c48b15b4ae925634910b30b32a458a1e0b6a62548ef2d4f1)
(k 9 14 0x1a730616628457ab20af16e2b49116b3126c92a6a81954a4b55746c86c86bd29654912d660c6caba6aa7a0d90b0aceae89eb2a27ad296a0956646882dad3961312b3aba6aa3a1b20c1922ae8d92f4928ba8d30a90529b24585e9a65c82d53d12a2c4c74741a6488c185c8c35d4b50d08b722c419b26a9de0b918677865cb316d23c65cb09720b531a4386f116619521a735a60c7086248f2d662cc19de5aaba12234a5b4a9059972878598bb10a2a4c7544594c682cad68bd5b4b5023d6d4bcc72ea16d2d416ab69975d4a9424ed04c8b94f41a673cb68b76c56731206f3deb39972f232ab6902698b732e20cc59792da2dc8111e77aea13d2645c9890b931273c95244474a588d08516e9e8ad0ae93d1ad1976557534c5b90204f49912a6995d2cc1422cc4aaba4f48b0b32f22b45d9062dcd536405bb5a704b55b46c84795906a9755b415ab39592ca644beb5a32267d5d1e4d3424f50b507912a6a82d414e458b317230d752a4a89da0b516d354c30b696a17a0a92d58f5d5310b51752f4b94f42d4538d91522a29785489116a4384688f16a5885f42156d2a4a88d32e5251b13120b573d670c4b62e084c8b69792442cc5e4a7364d30b90bcada574911b214e1622fa9e8c498b52c8b2d4ef3d4f1))
(br 151
(k 9 16 0x2fa624bcb2613121c5989360ddf070b2613124c5db0663816e544d55949294d0768dd29a4998e0b76942dc624ba8ef24c9297d60c354ca925545b10a69aa0ef30c5ca4a0b95453d5a58b18b0ed5e435424c6198e768d50b53d46e8e562c3d45a49c91a3aa54afab68634c73061953543d472b16b68c18c71a51cac5a7a708658930c719627a494728f531a49ad631607731c930c68b12d46391e618634c596a2a432a5f4b51b26a827a5a9861792d4f514a7884f4f51da5c91677b3e11e584638b08b8983534e116b30616529a6348b0c31ea2e49362c6343f99f23c3c45ac16a789864985b106639de06390931abe884b06c882e4364b35ac2fa5c9160ed1c2374c71e21aa6c986c583b4b95e5516bc2ea78c625991513c59314d2da1c239eb6a7a1714f435472a9a1ca929955458b031c936dcc9b06b38a6830cf11ca928139204ed2d47289c876a121ea728fe1722ea424ed1ba394a95b41e211e354ed30c189494ed2e5510d91da3942c2ba898a7a5c8538428b122c2ea364b91fcf50911521391422796a0a513d1da3c92627229a4f4f123cc730cef0f51ba354728364c69aa16663a9a1b23953d385a7)
(br 179
(k 9 16 0x2ea7683c4ba9da395251ba047b3e768d91ba31d1d0bc82e5af5d4ed0c7aea364494ca9753c472a7a37439c6ea3acb87296e02d46cb165e85c9aa9e85c8d5197374929e2262424e50b50d39761422b45a91e4a46b0354ccb42ba9792fa63c7904c9662e4574be9aa1ef31ecf91ed285d92906c92973c4a59f31e4ab12037478aeaca92a2ea5c53d65cf534c6541e2ce90f63c03c8fe768dd31c2d4ba8a91ca15278a1ed38d896925260cd39930f10f13d469cb932e32e61a1edd80f51cad099778d8b0c5922d39831291e21da3d4624c5a523f8c598f2bcb51291893061da355752d4548e50528f278a1e0549833b479162374c773c2cc63deb0ea9cf2d45787a8a51727696a2bc728fe34c4e4768929e21b93c4e52a5e3171342654c78be834c54bd6c79fb77c7ecf9b4e39e34c5782bc52a523f8848f11ca374a978c8b0489e22bc3d4789a61da31c2945a9e254986cfada0d921e6a8dd02a47f21e5c83c86192a639da13d2bce50528dd30c354548b95a41aa61876972878528b91ba254c73c5510d399f1fcb084f4ae96a04a966768ce989475a50544dd16947495654c706385b4ad3125a9da65463cbe9950b54e4f54a41061dcad13234a15d23cb53b40956548508d2c2574b51b28e85b5393d4b90b4a9a5b45349e9222d418e30d4d19d4f4d92121325a46c86d4795b42fab496d4f4e502d4d1252255892fa1262cc3be6bc93166ceb065cd5d354e1)
(k 9 14 0x3d45a9751ca1666aada0f1494b10e52ea08b14e30d8b4949501aa598a73c4ba9863d41fc7a8ed16d2ea789729e8728dd18d1bacb8738b51da3946e99f5b4394cb8dd2c26982a4788ce67cef08eb2e3946e8cbb166346e96133aca9a605cad2db98d39e67cef0a89612ed832541528e816a618a53544c42d4a12e4ef1ba08f31a43ca91cf1753bcb53b414a6a9ca5f8ba8d90cbb32584b9394708ef1992faa896d3541612d4e12ea948ce8b916d32e598b6a62788364e119f3bc33e788e531a1e2395315b4244634d91723c55169c354cb8e12a20d532ec69610c6adacf9660ef2a26a8f11c2ce8364ba9723945b4f14c45702f46a8f1634332cb9d35a467078969674ad82a45c9313c4ba9695b59f23c2ea788d91ca3741e23944f072ad2d09a60d5394d29c21e210a3946c8af3545a4b95443c43b6879724a465ccfad2b6b169e860ccf9e21e2374a90f123a374729a607a9e23399f3bc4f47a82d2a696d16623cd5394e12c58f))))
(br 158
(br 174
(k 9 14 0x4c4694cf8e79a51c2ce878965252988ae2c23c46a9290d51a52dad6b06565a717b1a55ac3aebdaca1a5384b6b06c58252b09721292d4e10c8b4e5fc3166bcd31deb5862cca9a618e778c89af73ca8ae2618598bb3320cd1c2c88c8aa2b58e086b4d39c21a771c7558b5441ba508af70591564d50e50e534c73c639833bd655bc39cce8708b90b939c6ab06b385a83854b2e46e8638d917233a30ae99a70f562d5913917231c31c5cb5a34e664c5b42332b89da06149516a4984a8b523cc7384142668b50b5384332614b52ea31ced4a4c3063b5a1a92646c86198e1a93b4b96bc94aca1832eacf83aa59975645a70b58c8b9a6659f1912f6d3b8232a1ad5ac2dc49b06e385ac831160b35ec22d7f3847a8122acb1a5d4bd8c730da76742923e8d4949384284cc88b2f6634cf8b507d31d4923ccd05ba92664f50c2a96664b90c29c22fe11e669e294b5e34e1b22b2708ac9ea2e5ad05b9b209311630ca1166ac8b95ac30c5c8668b5384186c6873cc3284f14a58b3555f)
(br 146
(k 8 11 0x5a4d50d52bd5905a9862b25a4cd0c71991524e48f6bc1862c4cd3645a85a9860b522ccd3542d48114e66849986294c709c986052912cc85a48311aac99a47b3a778cc89c8c11525c8ba84a48d2443050f18e6185b4a89724a458423d1d1292c2618c72a4cd3b43b42be948544b31692a2508af96a6a85088d19f06f16d4a4cba1e31ca93b4c306ab2a2c42d258ae20b11ca166409715a54d1c12e22ccb682345894229c4a9a69499a7884e462c3545ab827891a19a5a4728b51651aa6c96e14d30cb285c8d947419adc9aa0cd5352908f0cd2e46c8d5564d30ac8b49aa29a5c4f16745648f3bc1822d4788589723556905cb4aac81aac69693342d4589e2948b6862d6d2ea6182d5295953957cf5)
(br 118
(k 8 14 0x3c49ca921994745c8539861712926191d65ca914b149172788608a59492c25aa722ce2cd972de31c31d8b0a516ab39862c29791d2a45d4594cd0f50be96a5c8a94e419a479ca3fada04c893354b514e2de3547d17216a988548bd8b517d67d8f2de479de14a25e5a85f4951522fa30c9796a9c8e53841712ca44b625fc1823557d0b35b5a70a105496a618b93c47282e5990cb97232a8eae20b51525ecc34a57517d0654ba98e5ca5e19918e5caca14a17d62c5988f2d45949105f58b1664985f4bd9973165a91e639869cabe1723946a82145f4e523c5c8fe1720a91e2ca8d51ca5988e9311725d86a986bd815a548c12e50f09530a0552e46686ea3a0de23cc3654524d531d51)
(br 181
(k 8 12 0x1c217b5a4909aa4a415ebd8ef2da7882f5a50d90e15a4d50d93d61a55a4cd3c43d4c28668e1354b2a52c783858b2f61de5ed9f0d90bd9e298878b3a62d7f0c70d69956359703346c9c297836ece9b2468c36956f5642f66a9290354c319a78b3a6bd490ceaf63643544c8c331c2face8728b30b32646548b62db70e50af0d931a5a4953558f0e11861c230cdd1ca32a1cadc86f4e0b2a1caacb225f4d55bd5105a8b91b27a8e11ba0ba9de3745a4ac9ca668728b4b0a7084a4912425a45a9753d4b103c6e69d762cceb3e0708f51e2cfb3a12631d8b71c5c43345caa2d7a5e08b08f0951f4ef05659122ce53340bd564e0b1a32e12acfad231a484be9325d4f5067db530a16a5885a98eb495106c8b5704394c28b562d8d384d5090b1a31c24c599ea334b48dd0509aa789225d416662cf54841ba4a8d52ea63b421ea07ab2ee08788f562d8d08f0d51ba3048b3342a5751a42cc1823552962d6d30d5f)
(k 9 15 0x2f4a90a697a374f102a57d2f423c6399a778334ef1b2b28738e11ba14d374334bd3c45bd65031ccd17a7781965488b1725e9e2375751d42debe8579995c4b2831c47b2ea486648f172384704c5ada4a45f42fa70a525953957cb5048b0a5d4d096d07711e17d1225258d16aaf8a4ada4682d2a694269863466b0a7082fa478932d40f24795a779aa0bd9976745f4c7acead82bc7796d1a6788bd8d53654d0508ee0c10b13352109c96a0b52c5211e4284668da47836413cb562c9357cf505796518f6649cb821e269cbeb3a2525c5670cc8ef1ba384664d91e2b883328e9ea9085f52f2ca9cabe5842cabf91d1c205299a384d51e2afa9219734c1726c9ce17a2d4669e232e2723345bd2f16a7087a8b525e788548d316a2bc3846c91673b16094a9ac78c725e2b2b7b820b523c384c70cd16a78b3a5382d45497a2e40ce5c9b20ea2640c723ccb929284d50b096a09915e5988f15929245b2e4a4479426a91a019ca114e32d752f4a93c42424e46c8ce2d42e48b0b50d919c1426c8cd09c93223cb522cd33d43547882a42a45c93922cb51223e8528c71391725842649c9165a82d4458fa6049123cef05245cb022fa9c9292d4292479290b560415a4a8d55444a5392442c25c8c70a116a65cd5364e130d95)))))
(br 164
(k 9 17 0xb29290ed0e51da2d4d50b123a1832b28e9752ca63b323c45d5290c196b2ea6a86ab1a5643b45acac989355990ba9da9482c56d05acd5234c4aba78b3e8f8674b597922c38431a669753b5292c223e08b16a334b308b3061423c645b3ecc9aa18d1ea3b4a71761da5646354d22cf10789aa16e1fc9882c56d5e4f50cd2ea76a522b83b4b305a8e52cc5b8ae92124c2d41dee0a424581a53648b16e8eb6e0d31c2598278b59a6498312d59b334c708ce97934a77916cf9aa2b22b23bc69aba1da3556d034cc69952da4599a43d4d3c43c40e15ec5baba6a8335952ea7681623348b5b4f54a5a75fc14a30c5a8cd474374254588b5474e10cd05a96620d4b3b4574624f51a50d8b1a6249095d2d4608d88f28e8ce8908909ba425950aeafe2b2485790b35b58d18931a5edcf17b0a15e4b68e09795cd9f0bb31da70c6b5a56465c570bf99a56490b4e4c8911862fc608cd1622945085acc492165c5b4aebce6bc8f19c674c49792ba19a24c31ab69852e65e48b4759f11d05aaba2c4e10cd1667698ecc9aa1da35419a598334d51da50aba06a985484ac986166294588c33354d3c4384142ae82fe66aba709aa2ba1aa669853b41865accd16d484f54a55f)
(br 156
(k 8 15 0x5aace61862461462986ac9e25955d15d19f16a848624b1159574f13942fa629951ca18eb398f0b69733165c8c759405cb3ec796a59c63859d895d4b2ab616a06588b1fcb52e411a624cf96a7884198931c0be8ad24c458830fec496aea972ba832e0b362c7f2d420cc72e56552c18922d7f0bd97eaf82d5ad063b4ac497d59d5d3b42967082d54b3b4ae95916505d2bec49830c49650f2aeab2c581dab68b6b12a59590ac986aeb4e06197a183624d6aba235593c42eac48c7aca565293d414b3d565252052972788ef5f41e218952d9f18e5c85f8c730ced05c9ea3955949433e7282ce4a824cd1314ca8a53843846e85d829c9514a618f27698e1860beabab38b118e7080f2548c730ced0af1a67aa521bb33e316bfaba0c53b53116725e0af4bd952ba7a85655d1da14216623d6716212230a654a114a2c48b0b134c4bc3c8912422c4af3140da3c92f3d4c33c54d)
(br 166
(k 9 13 0xa9334708f50a9242c787aacef38384a96bc1ea3855f2ce3f83b4cd2ba1892d2929ca11690b3e1521252a4cd1da18a70819ac79de19a7686551d1da314e123d610c599f4740b114e9299a418c3061a3a10666abe18637415b19aca92a3151d384384618a919a7698e0e13643346cb2a3442443224a8bf6240631ac7394233469428456b223c9b2ae8644f515f62cb6ad20a116123d693bc7699a083334142635892d27a9b233e04588f5a58b334e54942ce2ba5ad8b2bc1a73165088f022d8d284d330c284468508b71624599a77a426a8234b315e2d2634779624bc14a2a4a518ac49692c46c876822d69314af8c49691b2a88b489914a1712c454b123658d4bcc305884694e20cb11a460c81023cb115ec59ca31eb8ad21066c99a19a18d564c7ad61b23066346285ed8d5657f574314ed4c42fe698c515d3129886557508d2940408baca9521e459d593141955646c94a0793146995e2d256cac8acb1a50823caf91a142778d3264d530c68462857d595746545892f29c2beac862ad26199a909e218b5743165782a42bd2159cc33143160d5285675740d56d4d2ad618a2542cc569aaae86282848b0a115a479aa6199a70831ca90548c530ccd3b4494b583688b102618c59912da0468b757d8d494234509866a8ed3d42d67a818a92b5a12534cd53344843357b152085334908b13157f06195d5ec928769521425743352534c3d42c4cd0c4aba494af06f0da3348b1262bdb916223cc331567029462a42059b6aaeab208f3147a962618186929422942340dac8b1a5a5252ea5084298a45829591162125316588a55b48f3355f3c529)
(k 9 14 0x60c1722a5955bcbe83357d69ced031cb931276aca16120c31a31ca130c5643342b509354e508d19215231cc31610a92c2878c72e4ed019ac694ab88c68364a1334d50931060ca95261a1e186c69da78a4a1af1af5f4ed1ce3841da548b099a3f872ced5bc19a418a518618a708dd08317630c498a53b4c70b4b1615a29450870b22bc869c2bda55e492b061deac8bc9095f426490826491344264b492aca9aa1b21b2584429ce0c530c285950855e4ef1952ca5b43f81fc41b4ebd8cd0a531ced2e51d0b29895bc0e56b5832d618eae869d2f31ebe9890498b3106638c5b5e1095f58f091041a5e63adeb29da0a96bcc78d88e15bc30c708529da638695792ca04598ad3aba1655ec1e46698e769728ea6205486c56f32e69cb95b4ed0d3aceae8bc95d16f18e0e72d463afa5c416a5c8e50b514a314f118ec485fce718eae9da3122123c4312bc91ebe95d3d53100af6257f0bf9724255f3555d16f2fa0bd3165f466aca5b50917d2dabc85f58903457f62469c49869966af9aaae9ea9082bc548c71b2a89610e7b1218a2e57f0e78e7b4e67d890b508b15e6aafe34a0ad644b69aa6155f3842d4608624acafe1a63655f2ce5c9cf15e69ccf967624ac9aa7aaba2ba2d4264364ae95a2c45a9aa848544cd16a05296a598544b315a29c8331c362a89652ea33e1651fcb515f31d5d2e4ed4741512a421c2348b14e609720b7b32b29833342f458833457ab2b78b784599a2b25f4b488b0b495a488b5424d5394116b284185fcd52de45ab260cef15916733e1a611634d655bc8f0d911a1692b28e8b7aca699720c10b7982364833bc2cc8d15e08f6245bd652fa56465d6934cd53d40b315eb49091da29436e5fccfad258afa0a95b43945a91a5743242bcd52ba7a8ed14a11a5f4544de9753b4b9624f14954b))))))
(br 97
(br 183
(k 9 16 0xd50911460a1654d512a7082f25ec66b2a5f56d2121912f2624c59220f2638b68a35ed1d3b4314708d90a30911e230451a5e31217628c60acab38cd3b53106aab21da3c52f17e1c21e24c8608dd0c50a114a6e9e2ac82eced1e28489e9a83d4364e157429c384b324203caba5458b0cd5641b2ae9213d48104cab215f2ba7a8b54d4769e226219a788ed05a8ad574e12423d5291691710d29c21652646a9ea6984c5294d55d06c8d5385517bc4f08f063952768d91ba10e11a6a8ef5641da9a8a90cdaba34eac9de988af8b48948b921cac8d906a95e59aba04a9b228c25456952c58354b35ed5138405ab32c5ae25d4182c5ad212934c7793556c34cca99b2f624ab4ab20d9172b88364d31c2ac82f628cc156535574f57542bc574711de0955441662bd5d04a8d52cd5162ce10ae9e23b470a622ba08f262779825d4f51a43847699b0a8af63ee16957ca88d39cf565a3069ca3242778f11c22b55b23dc10e11ea3741e23859b564a88788f519f31e578ac8f51daccab6b381e25e8a5564564baaa298857d5d2a22a22d43545a8b9574e10948d557c57d352b2788c48608cd1a6af85a4ae9823c5593d58b5b53d02f49110eae86a8a95442ceb49510ad16d2c25a86aaa29e86a88e8dd16d4f4b52522e5b1132584c482d4b0ace8e8dd21c354b35742a2488b50b5425353842ba9a89e8688dd59c4d4928dd21c4d46a8b11611612a2c5a7a599795b434c9aa62059aba6a8a51752d65842d6599aa37535564f116d13105a9c25b4baa520e162d890b29460c4946b69e2316634b09892ea2ea2e4ef2d487166ae8a9062ca90c79a72a448af2b68c89890c72a51d544142388b297521c2ca4882cd6d5852f0b096a544bf424ed0708d359c2dab3a120d95a4ba8b68c4ad2365095642b27886a8479cf2d4579c21752d4519de1562ce849690d898962c624d3ace1022f5752d48782648b09529cd934d5d3d541)
(br 173
(k 9 15 0x18ecf9cf0a6b3e7a83d40b570d895b53d06947a870b0ae7b4e1c234e654cd9a61c21ea69b12cfa82b386259f15e066a3a6a9291e2a693505c9ea9eafe05fccd5f51d0c70af5fc2bd6718f18167431c7aacebd87a8ac9e212556459d6d2ea3462c4f54a42b2dd98f0b108b35435458a527ab32cfa7a1ea0f132acf9b763ccb870ce11ea65cc785e4c79c21aa7885799905aa523c45c9a67ab3eb3a82b483bc6eada2be2f6ce85ec8d19f1291aa579a6b39ea2ea302c785d4c53122beac9e2a68509795252116d0f547c5885d4ae9da84847cf524aac830459d093b44f44a9c26382be438b697e59c9e96a18a4f47692216d3d52106e9c20af9355b47912a7698ecc839eb68e163cac97f0c71baafac20628b515ecfada18a2f2b69de05a87957d750baafe9a82d5cf0c89672ea3c98e2ea2fc5d45f8b547c3156767cbdada768518c09954f4768568b54d4e108d18a384175234508cedbafe59c4243847967ca308d2ec2ce4f4b52f6698af3d5290ba8af18a518a694108d3745358d0a14d59f0b107ab3ecc823c588c573c4d469c8b0f21da2c59967c57b1e1a608d18a52831ca518a49b9e18a0b14a59967c57aceb681425ea6a294ba8c518f2f2588ba95d2821462c457adab3a120c52da6659f2f60a33d467c396cf9b719570cf56757f02bcf55b4a6aceac9e29c8ba95917d474384564f173c23c5359d2f2638254cc98173cdb8af63c334c7a3e0950615a71e4ed31c664638284c7384d50614ba92518a5197b73c6fcdb8ac9812dae798e2bcf159d51)
(br 181
(k 9 15 0x1e20ed1e29a8f5524af834cd918a1293149a9e2a681a65d597175524f5018b3d559304baabe15f166ac9315ec0d32fa62cbaabe7a82ccd524a02797f284d315e7aab2cfa7a0b08d2b164a99a31419a3c43c4d35fc3ce1aa315bf34d5f5643bcaf85585583691e22cd5252698458c79a65ec34d5f3c41a6af9b27aa9ab48424cc85e59f3bc3bc6996965c1a15ed7d57cf50ac96d3c415e23cf134cba8b6b1e0952ea6996d57d4d167169069b3eba96d57d3d4841a61a66954d59caf834d6705655f2ce365750e12bc25236463463a62565672fe69a9a0252359bf62cd795e6981e2359222d4b495e698ef5fc6746396d31634cbaabe9eb862b20711ea6081c234c6b70c5595ebf8699750f511a0d52444a44c96a7095eb38ac9670acace5fcd32eaa6884834d3d212bf9755257b04a57b2bc2525656734cba84a55f23ea480c7684d359d4116d0c6991304cebe65d43d424a9a8b68f51c25788b6f4674c596d34d7f031ce16f4ba8ac83d4d52523c58d06a8b5384c734d674f59f57414d1353c4d50d537559078a6a98834da712165d6d07898a197564d5159098a1e2bd8f1650ab11ecba5e262604534bab72b3b760d55349e8989da348b294d34427ac7847a5e1bf32edcaceb6af60c5a7a584788b96e448579332b689aa120f1534ba856a6a98b1e18e125645093164c52f0354ccada1e298b1e31c332b693108b43da73161e237427a6a9c237e63d6d34c2da424d52eabdace18a1523169e8cd3844d50957dc30768768e10c73c53524a9785349ab165e58f14d24a5956714d1da494d1084961594316b3a9a494696dd51)
(br 179
(br 160
(k 7 10 0x2d2574e132e23a3c4639591596dd510b68d30d523a708789090f1534f55a41a65d56d0f51c2aca720639292bccc9093841c23d46eb3e69abacd81aa2d4f11b22b45a9a67a87a94d3856907a8dd34c5486d59f534cc9ea2d4e14e433e3c88f39e0ab11ee4b867a9a60a112a6a831d9f0d2b12655cf4f4e157465c23a8fb862ca1aa6b4caa9a4948eb6e0d51ba2a45c9e20d918e6a9c20a91566390f3b5cf5458b)
(k 9 15 0x12a5955d0558374a366460ada18a0af3c4bd1c2ae81462bd6d3c5093d41b2698588d318a73a4a16d3b43c43c58b4940a962cbd8a318e76832ac89aa70a3a0bdab25955d0ba8a918a848695655b4ed0ed495390c498f0a318eb29da98aa22d230417223c6d1693d4d332a384bd85b4caa1e31e1c2cf85b5b143d690ba9cf0879dacc87697d2eacfada9c8cf84a9a600e2dc96a6956d3b599067cd306a88d3345ab327a8cf9c2b4b161691752d2cf9ea474ac9955ed5f03c5cf63c5785c4ed43c3b41aa709250c497131c879dae1876878952384624b89591b131aaf9951896948d73d8b0c49c23b4ac9955ed51031231c6ab86579c2386312cf9a62b22da3742acf52caaf8ac96d23473c37470c638d51a573d892bcaf834ac4b86a89c231219978d5f07092134a3d55f73c078a526955f73c18e3758919b34a2bd5967ddb1690c72fe709290694b51aa708f56241426a8c69cf3d46eab2e19a6c58ac87aabe5941e2375592342b27886a9ea69812a639561ea3742d4568f51aac495e1aa375513857b5753d07685b5b12f2628314f13d59f070b9eae81c2cf9b766c162b68629ea1622a4e16cd690e701dc37af62d24e56d2345643365cd595741844894a2358d079116aea721b32f6ac84589311ab6ad2629e204aa526682d29498a3740a162d293541aa2b462a5266aba15d31c1cf575293141e4285293d539384af08f1ce1aa0bda52264c54c42bc3146eaf61423759b564364f5574058ada629e21aa7085e8c511f31a668d93d56902da579e26285ed8517a7a87aaf2078ab26e8f55753934c05a5b12ba5d8cd3d59f06e9763356d18e0f24846689c8bc98d4c44a4bcada7898a16d3c45e4ed2a40af314f119a3643c56d0811b235412ab4a527a9a6ba81e4628c5ada7680795758532a6396116131431c5e4ae8f2344d53845a470d8b0a5152bd86a8cd15d315590878a3314314ed4c4f15454d))
(br 175
(br 168
(k 7 11 0x26a12233423cbc8cd31ced029462a9a9c86548162c5995d3553d0a1050b16598c5899374634c54d423c6a8c53bd5906691624463831c489aaea8639a218e70c5ec4885998eea85e4bda5e689da8e8a68638d518a3355905988f3160793b4a94d46685484787731c22cd94752f04f2b206927215d3544f18e3c86693923d8b4f4e1)
(k 9 17 0x18a062c871665e9e23845ecdd4d43052501566eb3217aba9760508b962d5d0ae8bd5ecbb34c174368ae9351425c8ae9e2609ea19a0cd1622a4e15a4162b68e14e49081693029499a2a49c9c20b119ab48cfa727891625223d9f2f6668c7028495334e11b21290bd21ccd3d42c4ac9e219f252668bc97d67cbf9cf0c733ec597b28433e31d8b2f655ab2ae8366bf8574639422c58b5645fa7211e4a42dacf98a0c5942ac9aa2da284f1484d306a8a919acf86a8cd31c31c669da3746c85d8cd1b27a8cf9810b319a2a41ab4848b19a629795b4614b697f2f2ac9e2baa9a1692e6cb9a314d0d3212664949795745346e86651d5a404796a768dd5b44d5091ea9cb66182374639090b695d6643d5094e57367c05a9c2978cd33e31d1d0b69da3745b4c099518e19d166d387a96d23d9f3355d017e5a9dacf8768dd58478a72169354788dd19f2f22ccf5485ab0bea1223ab482c4668d33d48e84797d33a2babca12cf817e6aaf22cd5908e9de13217d67c8f1667a8dd4857b5243d4b6834cf52528781ea5897531acb97f21e16a674704f11ea32e1ea58b62cfad2094b3eba959199382b6a721ea2b267d5d0708cc8c71a63855970ccfad25b5a319901c4cd16a30599027893284559a67a8b08c733e7086382e2479eae78e785fda510e7083599f10e24c5a48f3d4d30599aa1b22d4f507696a3046a8f55b5995741dab68f50708b69693d5c339e6987a80e25a8459a5294ed0c13d56d6653962c4e45583382ac6b0d92ea304698ee35e68c8f67c5a43c8478ab1624d4c10338791ac242d093923cd362cf50d1ad28e84e4f513923c0f5574c109c95669b162cd595ed3d))
(k 6 9 0x1491492b20cd18d354638f167d4d5a41ba3d54919f28c608b91e27a8e11ba558b90bdb2e788c74d5590e11ba2ea638f153539))))))
(br 87
(br 179
(br 160
(k 9 14 0x1ca1ba2de72ab216a1724a4374ae9e2438c9aba52c9c969252c58d61aa3c49c8b51e4f517d07a8e567c3681e58b2de488c75750908495931635425457559262559ca3cc17a394574b956415a3545caba848788d50f10913549c8b52545d4244d52b467c4e559109644b93d4d36942ba6a86a81bc952ace50728dd0e5575590ad42452c992d46a9421aa2d4dd15a3585bc811e2ae86d16a234b91ba4385a8c783945ab86c5ad216a52cba85aabacf92a7a9a60ab1e223456a964746e9092a589031cd51caae831631c244dd9e639d5d0e70b33c448a7a6a83553d39457463965375590122e19aa738ab18e8eaa21ba23a05698b17248aa26a92939c1aa2d55d0ac8b92146a8b51ba9e9253c4172b78d502e4559a6b485caba5a82056f0872ea5c8dd08d08d1b41e4ae86b07952c913550905e8d52442e45a8a50a53741465997a3f8316d8884b3ea59a53265a48d3c42e46885e8b514a0f2469e24a5393d42d4234528a32b4688518dd03e946688a92ac2d6849590a314a1221c41223f8d60fe5197a598cb1a2788245091a22c4d53956d03c9aa06a9996254b3940d11aa2b56d3940791724696d2d4f506aa96584728a94f42d51d5a42b26a8394264d562d4d0ab1aa091354e54f40952ac63b2a18931cb49aa8eaa23162da72833e1a2b4b1655816a2ad9f32694ada7aa720f20f22151d04192a28cdd0ac9832d6428b51227a88d1ca2d42d4729a25182d4f51e43444e4ac9ba13962cbe96f3d4952ac2b4b0a522724f40f25aa3a5c84a4b50992b24885ac689325a484842891132ac8d61292447292a1831a5142cd9221722845996a166235091e4d5574e1)
(k 9 16 0xe50e519232a171334f11ca8480815b58b39d594942f65e4c19953542f21a25e58332a6a9ce0c74242e262af235a39c694d1654e1474156708b7aca1c28ea620849a617f37e67ce11df33ebda3aae8d998b058a12698c586a91d1cecfada9288e9794c41ea909310c51aa2d4e11e639d5d0e14251d0e50728b514a469e211a574f50c52a22a51d495892e205c8d52da344f51ce90839d8b49431d1d5954b004cb0a0e2484c5234f118eacaba06895d5b4e12b205d91a39d590528b11a2acada789ca0ab316b2884ab256cae9ea1ca0c52c22e4e71caac8564a591a7aa4a9c81ca3261c2564354c7adae19161a562c35472ab24c4995456b12905e9ce3c472a623166049c85c8354b54a56b0d516a0d52441662e48d09916913cd52d58b3021aa5bce5624e10cc8dd264624b49aa7a8634378993c46e82a2788e128434c468e12cc6e8709ea6a80b35b46e91a1aaa89e2348234709aa374e75655d0f11ca17a3542ace50d53cd590e747414b3c49c91a5745b83325a559296468669aa699ea92a7a0f54e43555104c4f13144c54b0f12da3d5390d523ab486aaa2458988f50acaf69081aa3258b38431d310f11ca39c638909912e66aab2a8ad60be9293146e85586e962c5a722d2242634f11ca16239d3918b1e239c6aaa2ac84bd393d41e43126a8c509912273aa28e9a20f53c43cc78808170d8b0b7354e55648e82ac334489aa69867c5691a354648b11a2b69eab486a8394799aa31d590e19ce8eaa29289c8d508d3122d2488378953542346a99a9483957b0e51bac480de62a523167286e8b9851b3a628e53c48d0214c54a4e718b33e31c79867cca8f338631a3cd8b336bda522a25ec7885448d1e2ea8a89e6374306d299b0d29511e5c3675213555908d04a4e10de3ccb98f2334519e2469651ce628564bc9e272a621aa5f4789ea0429c2638c18d29693145b85a4bc922334e13551d5754d))
(br 183
(br 160
(k 9 14 0x1793541ba2f58b1660bc9226aaa2ac81663c8b135509055ada2da6955d0a11692cc67c32c5746253d284872041a2b697d2ad5906b087131316568ae959284811622ad0939418952cb305f5b131259adaa595b4d46e95d1610b31a20b33545e966264689caae8b69514f437e544b3172048aba389ba9ab165e5590baada296362ae82954b2d65aa6a16a18952cae96672a627882da5d58b1425f4382624d32dab4ab20468bd1fcb32f233e2da62ccf8b6b627882cd9f059ada2b450b625f5094d40f16c45e59f16ad685b5b11e4d352c2045c8d50a16241424384c8d54f467c36ab269856484872b125ad9f1896c4362624f128d351891aa5d4112c481a2558d6c98c48ac9ad64c751162dd8b5b55d3d41aac484a82da5998b2629e859979474b50ac95672ad20ad4d46e91d4240991aa6eb165643556d0c8b5e5e51d06a8e562d3d5442ac7285583247a8e52aca360c0f53558b1664a45a46245986ab36948b92d472a7a1461ea558b90b312212a3447a84a88d2cd8b35559574e1)
(k 9 15 0x17b18eae83163155d28c7291aac8ac9c21aa17928ce11ba8e82f22cd0903c98a2cc509166a8518dd2f20689563559d2f28e9c22122e262463a4a7889a8aca4a1562dad897b1665a5093952f03147947466897989169594e54c423ab0935072ada20d310544e1474d10b29ea4c4604c48d09890c5b12b69512443125f56d604b68ad1aaf798b6c42ac598d096d62c41af605999d2f55915a5f43d46fc459812cd6d67d3506284c9666a81acc49aa224e1475091311593d43947092f1092fa37e284a8ab26aa6abc85c8848cd3542a22d4be99f0c49aab4a1210e23459ab2728be88d19a788b49650728a3564b2a6a03c5894d4ac96562c2ca5658b18367d9d0b12b2bcada7aa4aa581c2b8935284b68538cb106a5819a708ac9e2a8b2a02d58926a7ab3a1a66247287a96e14e70ab20e5059a5e2358b22421c59ab21351c272a62a8ad619a2b2728f10728468b16fcc4ab22ca5a4c4a967aa4a09917a2e4f504a44c8b92d4e10598c58e2ac8c1995336989e2468395590bd4c4394e11a41892d20d622cb362ce10e098b1c2508bd8cf98e59ab2122484385693d4d55753d))
(br 165
(k 9 16 0x1690354b314624c55a121262ad415b4ae82827aada03c9a6a0aba0359c2558574933554d62c5b48e94d56c4c435ab6a723325f45f4e14757b03f8632e4116b69aa67c3849a8849996246fce5afa03b896d18665892fa68dbf396b69611bb15d27ad183946ab4ab496d6ece5afa2d2685591bf60def045b46cf9561355f40c6b682ad8917d31238463575bf2e20c6cd89a8b0a3a3365c53175c2e2ae961262788b91aa306628789837048f8234a69e298ada0b91aaae9093849a84d48b75def00beae9592b61adcf0fe45b3ee187085a8c526a0d62ba4a8be96229a469ca3d4ab04955939c708f52e41ce66d5d2e206854d31adfab2bd8a695d16129a92b120f52b260d5d4d422c6247a8df8d1564929261ca4d49284688b19a494c52c25ecb314d14a49413518a3585f6fc4593e1a622cb11252122b26255d236175b4f10909260494c52442b2ae92a2acd312637827866c69890b9e3789315922cbd8965981256fcd326aac8788dd4242f2425353846b3558b5fc2d418a545593441e2ac96116159455a1214d5a4116ba94d1794d40ab53466975545255641562cce504988b166738e55642729a8344470d6629eab2b160c54944951d11d346b096560c42429a629355e423a84af61aa5f45582e43546b0f524a354fb88e4985c966c5816a639061ac518ab5ed6d035bee0c51aa3954d0c52da1fd2562c4757b5a59f0709161166a9611a33060c6dd99f2f6558564d12da26a5650916126a564b6a4ae1817c8b16d16d26aac8f524c0965c8d52cd8b5fd2f)
(k 8 15 0x32613902ac6a9c2c58f15a54d0375350f13d539169055a829cb425e55967c2ea575590bdaba4d54929a12906a8ab67cbd8e519a6958b252584e15a44c521534484316a68cd02458b3545ca7a709090b90e519a78a62a8b1e13d2f6ac8bd8e126aa48355590ab2627289a97913d56439466a627886e98d06a9163164c4599329e9c2a88b49212f61753d49e9355259f4bc394bd81acab0564d51352da22cf12ac1c23947f0d534d8b67c159624d30e516a3d40d6558b35ecd29c21592526244f4d40b31aaac8d2a52c58ac9294c56d70d5d0789293340489aa27c73b869a97b56419a336355a562c33ebd9ea2525ec78ab2b485ecb6ab217b3c5314854d0f50d55a467d5d034d5d2d24d59f0d11ea374594dfababd956a4afeb58574d5139195504f11351c23d52907aaba0f51cab4a82e184e4e131c09f2f27a91d5749083125a4f52b2384d51352b278a7abf8519210cf9214e4c563d5b))))
(br 67
(br 120
(k 9 15 0x15d2ea458d327a2d6072ad2b5a7a1a635a5d55f2a2ae8072966b495149453a9a29614b2b2b796b0b359d9b1252d658a7a05a95d1ca59abea4ada6686553915d1755345348d0c6aba18d2cd4d34d670699495a4aead615d564264cc8c49a65d43167781bacf9325d4d30ac932316c4a6aaea82b784d4608ef67c31a5e59b32e0b317245b3e14165cc691a179282cf9a6b38929412b224a698be95905997922d6714a5e4599ca34d415b4505355bc282598b90358b31724591a2ba67c2eaa09255bcd30b69255bcef16d2e25753562d4b13d29a52c4f4a694b17517529a5255d05d8c1574928b54e49f744296928b5029aba9763e8c116a4f892962d682f29c94b2642f29c85c8b552c934bc34cba9490baa4a3054b0688dd2ec5c8c116a9cb12af9ea16d0c197d6759f57c16d67ce516d11a7aace135634b496f5445a4b98be9832a25a4ae8be96d2ba5a59f57d4903f9b715d152cface2a22ceaead61592cc2daacb3eb7a823125044d4ae8c4ad22d432e5d4812ba6247f57c32e4086b0c4a72545676cc16633b065bc11a3b458ada16d2baafa922fa16616f342c49970bd152c2ace1462a5835b54117d2ba9281892cd6d5bc23c5f4c895d30a50abe9ab3ea5a12159069aba2eaa0b162b22a2c5b6e0e55b4ae8ba8ae9a62a54d67d670acaba0d32f42f4e505a8bd6c416a9a93226abaabaa08769895456f1692ba18d5445358f6dc2baa09515bc3125456731e17556453476aa2db8ac84d55d504a8adec58ae83bc9aabaa094d1212d25754967d6b06c476afa535670cbafa4d405c916768e56242a4728bd14aa0ada0a094d34c1893b4a094d2cc5cada45ace1792da729092ba126d1b06cf8bc94d26a5742d2ba8b51751a62d53506997a2d4f50a9045922598b5395410b314e30aa89353b58b52d31)
(br 148
(k 7 11 0x2c44a8b54f4cd1090a699a69a4a4d4262b39ce0acade2daaf8cf869abea694933413d2f55d4c4ef15d0b095d2d431258467cafaba4e4b534d3d04e4b12d535384574af94929a199574332b3a727084f56f0a0ada305674c45d4b382ea59cb516d2358967c2da5d55d505093b40d349419f57cd32d416d67cb550433e57cd35356904c8b534caf9494841a63b468a9a16aaf8b399b35663cdb8ba8bd0e12d44d4bb67d5b4e4f5)
(br 92
(k 9 16 0x10a2ceae9ea0e759d250b3859c8f9eab6823e59d9f2d4879dacc81eab38fe3b43843b55f1de1fd9f69d5b0c196f4c4604baada5f4b517abc95d2121a639d250a90fe2ccb38d30b095d2d4e10c11524d4699e68e8778e1182334624ae99f092b161fc2cd9f57c4d56f34cf512512557c778425392ea5485bc9121e608508cf8b316d2ea16511a848feb3a725742be59d5d4740bab68ae8fe1891163056d5bd312d4ed52c2ba15d1fd093b41223bcbd16d0cfa96b39750bd4e42de0da3425bc5e922cfaceae9ea6988e8cf88ead26649cab61da2ea2b51d24aa59520ad1ea5856933216d3d539070a3a0fe3bd5d0b69ea9c91616f23a5754b34c16f574a5a3a14b3bcf55d43d45843f9750a952ced424b55040cd3cc7085955d3d5670604f51c25b82f5690a75756d5bc4d4ae8ef02d56f574ed0798e117d3d5670f557c16a1ea92ad21ea3855d5bcd37840ed1c2aeace2cead816a6985b4ed1c245acea58709591255a4384698ac9653055d5bdbd0b52ba3bc2d47799a04cabe1325bca0a9656c2824c88d59cd33d41de2a4304cd52c1895b56f16d57d5d1672b657c54a7276b320ad474778b596f4c428416f2d51d34c779eabaa7a11d2ca69856859db70fe8e9ce04599a8e9353bc708b689516b2b657cb7a6a1675945cc5bd6d4941d4928fed890f3b551)
(k 9 17 0x14b2ba544b33b4112c59de3756d05753d13d5b4b512f4d4e101765aa72504ed24a84814a2cd6d26297821e5a4a1564b681daa8a5e2c4aea629e834cac96d5745749a96d4245a4306644e557476a62a0856cf51c24c41c2b4ab20d2ae89e872ada24a2129aa5e27a4d4425252c41da4948b16d0a11622b53524a84b12a582d55d1351a6728574ba9a60ad59d6d05a9422ccb6a6a8482d4b31de2ba768b69352ba1622ea5eab272a62a0b3e12152c3b4cc9694f42969295d27aac85442b4ac9ca9e93538419aac92126a3321cac48aeab24853d0d30b68d32d55d0299422b42848b1a672a827a8ae89e839476a6aaea820c49ca3853d26a3b54b0ed0519da3952f0ed625514c58b5bc5ac19a4256b63c384424ed57c544698e159c084bb662c21292ad24855f2b6cb96b35e32e63c35652ddb05ad9776c4758b5a490abe1c2294574a09ca29a504f519752d6779c34ea495d11d304d1909574728708e519a3d56905a87aa4ab4a7a4d45d4708b49ca0a9394d35343853957c1ca42460abe34c08e9c25a92634da352c484366ac94b76d6767d7d0728d316a23a1ca1a6ac9ea92ad2056498946778d31c2cd87ab12ae8bc8e521208e9092d4e10e1395a31a6a58848518b3394698708728ed4255b0518bf16634c5d9caac82ec72a6a2d47085181e4a31065a9de0489ea5e8c496d2d4d3575410cd03d5351c2ae85b49aaf20f53bc26a7a9ca92a960b50b5574792ea1de26a5089a9ea15d624e1395410474ed284688669de08e9a23b48d11d0a9384728de56aa2518709352a2135262728e10acb3024541394708ae94b0b5504f50e51c23345087a94e296504296504a95b4b51ac3840b5575413d45b34d8b5bc8f))))
(br 197
(br 47
(br 165
(k 9 15 0x1993b4165664ed4f49082d48919229c534b295a1da5ca4a0649e6928af8afa2202354d2ace50c73bd2514e66ab229a15a728b51791a51ca76811a689ca3b463a9a9c85758515116a574ed0ae8b695d2acad395410c4aa22d472815ad292a2e41a534d892e257cb51caae8b48d2aa23642b4e50e55bd414f42de575410ab11697a6a7082d4a88e54d41ca29a4d4be9e21c216a3c5352e57f2ceae81a6708b69e25a85b56f0c494d244529567285d478ada5753550433428c167575412ac7905c8f15b466426abfaf2ae96f22c5bc59cb79567281cac4ace18eb7aa276a620339265c85a8bd19a0a312cc709303c91624da5069951575212e4f305a82e49315617245abe16a2ad7f57465c664a8ace2c262429cc2992b7a827086482243c96a334624cf9bb0bf694a9175324ab0cd16a5d44988b2e4ed4741422d4bd05aa3a6885bc56a3a708cb8494ae9422b59f0a095a22d6f3942d41462d4ad4d467cb69692cacb99f2fedd82b5b72be5fc5b49a94167cb7b4a0a115ac4af27286245695d57cdb97f2de2ba5bc2a56d67ced2ac26a334f31ba09a92528456b3e2f25d4b28d35bc2fedd86685692523467d5d694bc9567285bc5596a26a2da4e4989352d466b621352ad9f3b4810769713124d4e89792d44d4ae89c94126add9792f40b54d46695d24a539927886983648d08f11629cd34749a82f4aea6a7883389915f26a5582a59f0bf179174b524ced2e509)
(br 166
(k 8 13 0x66ad216936e69854415635551385b763c5741c2b495d34cbab3eb58a8867cd5ad29287285f9162ac639422dcd513eae8ed03355d0d50d519c3f92f544ab0508cd574d316922ce108b0d5a4a0ab3345faba484d30bd8fe6ace7809528456aba6998ea8a3aaf81aa2548b1caae8aea4a5b4768768559ca1513b4a50ae9163b4cd4c43943954102b45b8c7354d30ad16e72aba0e52b463a7206d0ce1411fca514115a344e52ac1a65a4ad16e6a83b4504d519a5588f14128cc7544e11750708ab31c28c4586a956e78254ab6dd5147567)
(br 160
(k 8 14 0xcf823ab49c217e848698e54f44a9c23322e46ca3a4243645c8ed0a30e54f4e10a34743945e8ed1b284b4a0b53842ea5aa3a424c95742ac458b497e1891891cac194631263d3d0ab116979c20568b96944a98f4f46c46c97e14a244244ab0ad23ca347551028cbd3c4708dd0e117a374788e21c223a395515e44746e992acade13d544ae8192b7aba9881a52946aa7a1a625e54a6aa88564d3574e10dd1351da978bf4256b05c9e208b4747696d42472835472a7a4948e8d2ac2b485b5091c29c9750e50d50b94c42b50934c1729891d05195a84ada0d325431c6a84596a16a2b4e51c42b45a8b9694374c93855d0d502e456b4a3255d0568c72553d38415651831ca315622c9104a9c235569052b32324d94742b45f8638a31caae8488a318e76851a3a59418e7691d3250954567)
(k 9 14 0x33e1093943952559c24a3750957c2fc375590528dd1653b472a122ba70ace109394424ed0394ab334324564e518d3c5094941721726c92622c518ab05cb9e2ad5f0a308b38476ade8ea5e016e2e5a52f2ac9aa116979c20d30ed28c2b269876946488a95bc17e324d3152afa3a06c56f394bf0569523952f14684a6a0c71da3356b0ae9593125e4e50a33064bced0669c2146334ed4756f070aba1cf2deb698918e189192568b9594ed0639da8eace98aa2125694364668a3694c79c219a7884c4c4946768668508ad1893b51d4955101c4cd5641aa699511ca7084d48d2ca988564988c49c246898acad292157434c7286691d0a91c21a51ca70b1230a6e4625a54c4ed5440518ab4946948b33559072ab20ed1cad2aca9886982b45a9a6142728e2172d29c2aeace0e11310559c2e19a50d28fe17233470b3ebf8385a5172b79a62625bd7557419aac89a8d531e16963c5a46c8c76949538418e76a62a8ad60f16942ba458ab14a34c72835472aba494d2ab2668ae8b58bf89505a91ad2aba698508ad16f63c1724692f695513840b9545251a53b51d57d3d))))
(br 27
(br 165
(br 132
(k 9 14 0x789162c2db84788b65c574ac8cb82d4b6a82474d3152498479461412b26991d22d9f0ab0fe0789462a453ada2da57492b123481da989ad31276a72b684c4c55742bac495949460c306685ad312b6878ab29a91a1563cd1d0991120bdb6e379660ab34c8b3557f02ac51b5e1656bc584b2bee1613b4788ab11e3d5a71fdff0594ed1693c4a30b496511c359561562e5892621acc50558b95948eaa24d4930b90fe18a358b28b29da5f916db89a85f4a31565c4bc98a24ab481ca479521ca51845956b6b3e978294508a923c1423c47a91e6987a8ed19a1ac24a5948d0e51ea3b48ebc2575e70b298934c668c49e2102574c49da3f89a93923a26a1794d4e51ea4748f1391794d48e8d6cf95605a8d96c4cc9ab7fc11a35454902574728b50b9365e707996a2a426a698ed2ac3d4769722721a14bcb6a6a7885a9353545b423d251aa0715f45b52f17e355353959f24c4846b41ade119d5742d45089ef38bc92115d1ba3c46cbce3f823d352ba11e7285f89c96a388558a91c311ecbb4a48417a929352babcb3e45abe03358157c8f048b7e5382844d4b518a358b917e0bf3b46e814a628d67888f1fc1425e85c8f126a5389a97e318db86296d66c2ca26ad696d23a47bdecb82a4508ed474284728f149467d3557c8b16509299a4746912523a689561251b23346a9e619a7682f411a355bf5b5351da334335253c42ac47866b2e5ece52cd6f)
(k 9 16 0x13d192768544c9172928b78b2a7a48492b3211117f25e29d4d4956908b15f2fe6984e4d31e29a86988b0d339d2515f0bf9a6908518d30544d5284699e612f2ac599ca9299aac830ab695d3b45b4ae8a08ed2ba2d4ab0ac9415b56f3941e21da5e4a09cab685eab21e2aea6a15d0e708b1ce3c56d2d4574bd4d42ba458c716a7697208b4d47287282d4729de39d355e42ea9a832e598bf5b4e55042a23c4cc8789cab69713b4a503957f574664ed0ed4bccd4c44e45056905c96623c7f15d2ca534312b69654e4c5032ea0ada574f14d41724e59f0b55945e4c495d2e2bf89a878a82b79de0d92cc4985f49a96523ca304856516d19a47ade15d3bc9a9723548b6ac4d4a09412725a95d1b2272365a921eb28cd0c48a33c4594b895933467078a6a1352b2b7ada19b062ada4d5bf29c6309a9415bcb28b69654bcef0b69590b519a365656fc19ab29692daf7b2e45b32336282b797f34e0b53b49895d3146dcbf85b59b5bcef5d41425e87796a0574a12825e8ae98a789461412f45a926141234b309797a15f16c3585e8a093d2d459afacf8628494bd2822d4a308d2cd6f23c2822b25a4c4a4a468ef0b2a724d4c52ace50bd16a4e42d4172cf91e29d410534928996246911a0672ac498ae8b6af2459aabf89c92118902447d2acd50c4a424caba0bd2841723f9560fe604479669281329caca5aabe699ea1a60d35fc8b16609a8d35fc339262ccb90b0b560b5594b0b3216f172548c71b2a88508b50a118a4585a8cd2cc334a89750b534c8f0d31466384988f1162ccb94942d4d28a30d92a259a820b50d33561f4a13542ccc708b0c62a2479720b31426aafeae9e615d19a4582be5fc91574574af99acc82ac5c9612a4ae8cd5d431c6682945cb1254aa27682ca5c9a60b31422e42ad7f34d2103f88d15f34cab15d2e4b501fcd32e4d93d51d))
(k 9 16 0x559ca3742f426acf94616d67cab1727aa72ac83d4ab18e5a54d0394f507996eb4a4a1991caac85647691a59472a6216e1ca5946aa6a7aaba03b4bf5b45ba123121ca1ca5bb32634395690529ca0b94d4f15d42f48e8788e54d42f464ada84ab21666943b4ac9720c49de3b4911b28e8c487297e8489a96d05b942728b54f44a8a362426a264e50dd1922f59105e899394cca7ad8828d6d0728ab28cb75d4f5575410f106aab21da5652f3341ca364bf0768668e55948b156978728638e517eae8ed4d5090951aa1469a8508146629a23348f172166142459aa798dd03e9462fc6693d25e76a3a051a3a77833a4693d4d4ac9ca135474b28475836c4394eab121225945e464946979da98aa2b783946996e1a619a2e47f0598ab5b469b3e3121ea2e5355bd5d07285c8bd5d46346ea120e54f434cf55a5590394f52121ca3d5a51de2623d42fd094d56f57541056473a6aae975069b82694b699a0c79a6b49eaa68c792f0b7aba2de9e81666aade4bccd5641e2468788ef1f4a68534979561651f4a53945bc5f863a5e768a69b52fa3b4b292f335310594b69ca3b46692163c0c51caae8cd1baac9210ae9651aa728ed1ba5fade31a0a1152628b94946e86dc933b4055aca4692672a5e84aa2b58574f50629e2494694e51ba2f615615660b3e7aa122ba156668b29590668ab4946e8ed4bc0a53947697e3865ed2f4d5090bf2b20b91da3bc8b0c71da498ab4bd1d5440c199f394d5a4ab48be8e557424ae1aa2059ad20d55749cab26984a8cd25e729ea11619a56419aac8bf574909a61162ac18a334c70b317e6a9e6375514754d1991ca5a41e237472956ae8788a882acd55745441e62ccd55748b0e52ba9299aac85a4ae84e4c4ababd8d612a5b59f0b70bd8d667cd37844e4b48478b4956c49ca2d26545941bc4c88f1262dcd557408f1262ccb54e423c498b3574ed664f50b5034c6ca4ab49ea3b51d4f55f))
(br 165
(br 69
(k 9 14 0x16a34c3f8b795d4d42d45591f0558b21c28f92a14a2c45a8fa6e80de5a9c26882f27894614a28c4f0ab15c16a4c8a30f565cab0e70f2788fe162378e211d5749892a04d0d2558a514614a4745189e14a378ca6282d49902f4f11ea698e119c3d4768f10ce3f9720a1172a882455f4d41ca244669622e4e106283498aae99a3d41723d56d2ba5a9c22be4d4979e23f8848ab394484f123a39cc5072a9a5e4ab0ca628b938418a9a91d2ba5a83498aae8b5334e11e62f2788fecf8334388f539426a4f55f2a262413d24a4d4b157d6d3c43344d4f10d118a4d457cc4ada5a9e61ca3345b4b53856f23c2c2d783b4728e119ab695967c33ebe892b4217d0f529a6989894d24adebcebc8be9716ad7f09299a1ca3345a9353855f0f11720fa2795f37e16a494768b68ed24a628d10ed19a5c87613524a26a4945d5b42d2565253348f5bcef0c517a0b53551d0ed2e41caae8ed334694bc8bc86a8b11c4e5424bf06a8ed2d44247a9ca3426fcd596f2be78806724484956728b917f32e3deb782645709e3c9ea0bf96f2be3389a39c3c9e26982d4aea6a08f5b4ae8ed33435455a3a1e239476848a6a848e21ca3c47382c95d15c1ea294af9e2278b293511d26a7a8f31da24a4c4f15bc04d0f2379ea2e50f3140ba5587289523c6a83f18d0af92f39569146338574c496a32e6c89e16d2a24f5892b223a4f55f16d7bc169504b8a7a2c25c51d66d6f384b3)
(br 55
(k 8 11 0x2121092d48f0ad1ca2822d4a50b79da17b5bce54241e484a3a2122a26382c4672de728bc83f8d62d44a9a6708e785a8fe43cb783c83c9223142b48909c8b52d25692a699ea55819b355cf13c3381a6bd90f04f2d5cf0a51c263ace1a618e3945a8b13841b216a708ed31d1d57c1da34c6ca3a2f45a9e236411eb49ca3b50904a9a67a88e84c89534c4f4c70b0a3a5b49e9412d4e15bcb304242bb121e2384b123abf8728a89da1da3651d09898a0b13c472a6a7a82d4792a2394e15bc2622d28e90931415a84876a3aa88204e52a2424e159ca3)
(br 237
(k 8 12 0x1e227a3d48f29ab39c24d47781fc4707f1ea478574a6ace7291e709351de1da3bc384312708ce7284748f0ce0ed334788fe84abe55811eb6b4e11ecf9973cc2e41ea3c8568b924465c9292a11c1f4448588792642e45685691215a3146e9321c25044759c778fe559a61e219a28c11d314708f26391e32e2125e4ba9694bc4d41413d4d317d31270ace1c25b4b4a5edf8788e51ea0728f52ac9119a708384788e519aae8728428a11327aa4a69abe339660c71ad21265c7f31473c65c7f54432e0fedfada31ab2a6a31a6c5e70e131d9b34e0d331dbf1090f5594a682e470b12d8b9e1da5048e90905a9a6394849c2cface0c12ea534c51a617e278385bf19d1f01e44a87623c624c696919c6244f3d407f3b56d2ca48417a2ea4a0b54bc4fa6a8486c8c73840791fc338d32ac6c80ec478fe19cb90d10d93842cced31d1d57c93)
(k 9 17 0x5f8b51fc3381f44731c930768bf1e457cb78af9670ec5f8ce19a3c45bc671ac304729265580452c4cd17a1093c47f23c122334849026989f07921219c1513c56f0788e12441c23c8f124a668ce09a871282708f20cd1e4335513c4c723cb30788e506695d664494aea1219a24a574f1544711091ea2d2a6b2243c7a95d0912cce5384670394c50b53847791e2a231472839467384b316c3d4594ae8f249433478a121893b478aa23f8604574849411e42b45c83d5672baa095a1ea5c9221325041f5252543b0e52824941aaae925212788849252827a9663381f4568891251ba3147a8628f24c87619a4745048e9ea358fe6995602423d4ad2e42d45c9e21d87090923c7f01ea78982af848a6a3841224c90934c1091c49a9821fc8f0e51c2598ce1351da9882a2508793cc69a3a23a3146a935384c724c5a4cc892ab2272504a693d13916f544aea6a0672ac2d48f394e10788ab19c1560f235b323f82ce5747d0e1344670d8989504594ac98949468ade479ea03855d664a89562f663a3a33e1fc23c3387f3c41fcab424a36fc2be14d23a628ef26a1e24d477ade478b60669da0f514a608cd3c47115121225e729c2338424b51093c42deba8508a511e385092a2668fe07088e6382d45686297e2788f09119dcf0f126a34ea896d1fc2ac14a7889e2fc4f88f08f19c384c70b2a125447f57c930b90c083c92207aa3eae9252543b05685691218a374990ec778fe55816a278762fc9334da3))))
(br 168
(k 9 15 0x1162ace12623be14147de707687f1a62998ec98648ed3225743c466ab20ab1721562e47f2ca5588f146639da9886387f0ed69434a768e51643b472b222ca5046aaba848ae860a422e4638a31ce0ab1462ccc731a76a3a15643c2941e4ab06f12a5998e0ab6342acc73340f21bc508c931c1da3954125e18a8e956519c2e78c892106fca31828e93d2bac48aeab20648b33b416628ddf425b9594372644708cd3b40e119ac8b7e69d5d5357b59c09a972709162ac5043849aa3e1971fc63a5ec9ad624a33415d1da374954e45ec52a7a156979c21722b4394bf0294568c973d254bc2fc3b45697b35697a6a8486759118213c23c7f0479666386388f15d1a27082ccc719a76b9e0fe0575832542945ca5e4989f31dab4755f08f0b934c34c7884c49119a12123c5e490a5e5c8424e50c4ae67697e5089090f0d92e4a522c244344708f218e334f106ca3a1ca34c788ed4243946c9c2378df8e7bc634c708354e119a3952f06a891394bf22cb30b2837eb39822fd1d212334ed076a6225e334bd969424e50cd16918e849313c44f4668362a0b7eb381bcc721e68d8309aab216644a5e7095625e1ca26a4f52f0ad0c93b54138467419276b121353b52f4c411e12a344ab3841bc5081e4529a23348f3cc2f23c8c93b51d28d6f)
(k 9 15 0x7a8dd0728f55b431cdd42438417a384f557431c23ce50a30fe7aa120d33d52559c2da7281564a88f3845c89f57434a5a4f5494284928295a53946e8bd9ea84abe0cf8cd5a4d3065cd33d434d695bc2cc5bcd35ac1c2de82e5890d50d53122e4f54d403c9aaac99a4c4132598ab3d4d302d48b0b316a72b120e516a5588f1166a9c2b78c4811666ab23369886a9ea6986e83d4568956242d4d534c624558d5394e159d5d0f115d2727687a8385692424e4b104c8ae9692ac499eab28b4a3a698b69390b95741eaae81fcb54e4ed6640b2aba558933d41625f56b27216aae9c272abe9e813d5ad9731e07a9a6474b6b2624a4759f59d691591ea1ca1ea2b4d31c2b3a7223a4243647082f4598ab3d4709ca0d566427a2f4f53948ead218d4d47a8588598f52ad6d23a84ab2b7817e5587a9460e54c43950923a08789116a558d67a9a617a5c8ed4c48e8e50b317a1ca5f8c74242cc5c9890b315a325b13d53513114607d2d41c4d29892451d0ab1161b16fca33d4ef02445a9a611e312559ca9e82147a9562e559068b32156728b30b515a15a7a8b31bc4594670ade16a1722d46e95615a0e52b45a9ea374a31310b49ca375090d8ade43c2ac5ab9e7a9a61292d41e4518e796acc86a8f51ba69856a120e796a2cc8f1cf166559ca70aceaea8208b1ca558c70729c2335690a0a7213123ad28988f534c14128c66b62634639c2ae8768b49391ca5d4c50ae99a698a08428669a631a72aba0ab39463a7270b3e0529da5a473cb298d574e50708f519a5587f34d7b59c1a21c2ae96623a498574cd1e245833e668f54941592acf519a19a8eaba698344e119a06897967cab0d13d5390e119aae9caaf84d55d2ea0ef2beae822cd32eab496d3341a66682c48b282728de8e5574e15ad4d)))))
(br 207
(br 37
(br 142
(k 8 11 0x1590d2abe2be56d25084ab6a085595f2faa4ad2534182af823d5f524a6a420b519a5f419a778e131d5f05d5b557cb385fc8b2ea34cd5534b793509a8d31732dad68d1074ca322cba90923d6f0ed10918e664e159d4157418231422cd335416a304931a65c8b786998e2125742ba6098a34cd50b311624269972798cc85c9812fa5aaba3348b0710638ab1f5351726082cc62ada5746a85a8c52e5093b4166418a312617f2ceae8574b51b2334b3664356b78b495d32e5ab7abe85746c83c8990e25a966cc91611624ca085c85c8ab5fd5d34c28c2da2da9a96ab785b4b526a2144d56f0a35f4ab0b116d2d259cb50cd1672d4b3355093854b)
(br 132
(k 8 13 0x2da72828cdd1cab38628dd24a3955f06e98e0e893e9a9893c42da788628e14d44d428d893b52907693e13ec79790116c7ada9a962ccab61892d4312788ab31427cc48c54e46a8162628be9c29c9ca1da484c4aba11e2e46a82fa6291e354e505b4d56245a4aeafa78a4a0bc96a6a8b784796216a6a9c25e4b88ab06aadad38599815bcb5146768be858abe2da5e45b5895bc15622c59ade6a9ca2da6041742feae942e88c90b6ade599e29aa961795f4162be9c22966a81566a9c2394afaba0ad1791aa388b35b4574e13b41425f4788708f12c45fabe2fa2fa6a8be8d5394768509e2a5a6aa485acd51671562ceb59ca0b796b244499ca0b3aba2dea59da0ad96f2d456b4a2c4e51fd6d0a596a0ab2b45bc52cd52cce50a12ceae9c22965d4ae96b0c92ba3225b5590bf16216a394a156d6f4d541)
(k 9 15 0xcca4a094ad292a9a1ba2d6728ed5241a619929a524495293bc8f704394494b10ab355674f41a6a089c83c4b319239c1a6489aa5e55d0d30d33c4bd4d436434ce749457c59860ace9e83953d2921c14f4629212ea5248b0b31a627c2ccd516f29627c59cb794b1de6a916ae872827c58ad277833a6a8c73bc72a965352533559016a575814d54b1392baa08aea9a06e97d2bac096a02d56d5e5352ba9c9416643140c51ba575675f494a7212f2d65753527a27257cad9294e5350a0a96ae86255d2529eada5a8574a69aa6c85754925252c3553d3348b1410b54f4162ac8b52be9c95d08b1462d54b13d0ae9594f40f22d5692b2a091eb7845852c8b2cc1264895a14b5a4a496a29a16d5bcae9692cd5935434ab68acad25740b15b53928216d52caea6acc8b3847a9627a348ae9aa17952c345392c45ad415f45e4ac85e4b38b35b5410a588b2cd3d5bcab3940b35040ab22ccd5341ca2cc3547d16ab58728b52d6a0a7ab481ca9a94d5e41cab6a82a58252568a08bfa6a5c92616b3545c80991e4d55645fd3d1dcb313d1ba2545fcb79aa19317d5ad67504ab574d33843bc708b58e139433212a5cade9a86f4ca8c12ea4d472ad61351ca34cb58d29352e415a729c2a0ade9e82de574ba9caa08b78b7aba0cd5756b4f5590574e526ab5a920d30cd5d4244529cab381a6488e519aae8baa42b5a9a1891ca1929aada16d3940b95b4c11ca9aaf20c4adeb683125a8e55bc395674f49aa8203c59b22d7f070a825f5675740f118ea6ace27266419a558f117245828c4f98e2acc116f0c53c4e55b405cb3645afe18a38567574ed52d31)))
(br 69
(k 9 15 0x29492adab3817a9a8e524ab9abe1c217e768564f51592be4d5093c40ca97e849da212928c48bd13e17a469ea94ab611d6cc2845d59d19b16b6749aafe31257c9a8af96b32ab384d4f51c2ce92a0ed2d45cb1214ab3b366557126a7ab32ad82ce7aad24e4b5ab232a0ef2be668234cd695590b51aa2e44a9c20691953556f06a9a6385673d42da384234d35ad315753d0f52f22d2b581422acf55a56709aa1212ad28ba8e516d424f50e55e56f0699ea384284b3a122122e44a88eb1e5e42d45c9eab482e56d26a0a317eb6a526653956c2e45a8e11de05d4a15ccc8ade9a84a93113159da515b17330a1460a3644c2942e08b5a62b782ac2f4d534c12a5c9c2b39eaaea8207aa425a49a95d5ac23a5a88492123a508d2b3a1993b4728e11b31696ad1d5e55f1091ea1ea788aea52ada920ef1732ac4747a8e1285690a11de26a7a8af96747470aba2d65b42eab59734c426a5d8b69352d25e9ea7885a411a4a97f574cd2620cd59c2f4b3a727aa521212ba668ae8b3ad27a8559c2bea9a2f2034c469ea5ab12505672fe23a4f4ae9250ed24abc8cd11d4842f2bf8c4ace7a97213d6248e9411321a62827297a02d51d26ac4ba6558b88548a55b431284a6a0f5284664a51529290219a212d28c49c118959cf524212526a5e8849dabc972b78668bc89aaba29ab396f4c415d2de50a6a5e492a1215917a504d308f91a5056d0a096a2e4a6b124d4f53c41a2b68a91a608d3cc708d32e455826a84b8678c1ea5a8bd14a4d5790a913532e508ab34c6249a99774d6f19124a61424ac493965c34a335976741251cad59d34257957c2945488e9c52ba1327a8a08e72f48f06995f2f43d4235092d4f104c88d3d46683855d474ab0549da384494f52e5675f54b)
(br 181
(k 7 10 0xae97d17d2ba4d54902accd5644f4cd16ab48cd2ac5c8a096aae9c20a495a47941574668a496a558ae92124cf515d29253415a7aa82141574b54c4d307684f8d55349e99a0b3aba9e852a6a98859d3d04c53d2925a8534ac94923ccd3bc3129e9490ab11ea09a67aaea15b5bc2ce2acd35743d43d4708bf9aaae93552509)
(br 237
(k 9 12 0x1352ec4e4bd4d4be94d2f2518a0979139424ab5642123d4654cd9a6185312949c2a097d09534cc499957439492870a129c8729090cd9a63855d0e51c29ca82ac85b4549e22f6be8478ab2f6698668699eabaa9ab38b989eb2e125564252a693d3d466494a1229216d4e4a6b665ec8f704394c48699751293d54d0c4aba0bb355b34f56701567a8f2a6826a84a5e1ea908bf5257957c2d2ac9090d326a5d89f0cd0c484aa827289e94d5d4699ea0a35049a8b689a9469ca12788739891392d25742d476aea3c824a6685a4b53848f0f52ba499a609a8f55b4ae9cd4e5094a43c5094947082fd093b42525a84f9727a87a95939411a354f52b29e8ac9351eaa485a4f521218959d5d5059956c1e25f4831460beada7693d0ab1469a8559eacc89a8c4aba504bc85497b15d2f22ac5a9ea334f10469412ac0479c2b39467a8cd5f4e50af9672e42fa5a8a923c14d16a46aba504ab34c0bc96a9a95d3b457cab0769591855056d24a4d4f105e59757c0a33b58918933a4959759d7d4254b)
(k 9 16 0x4a56d1aa4741eaaf95b09eabe1eabe8b6a6aa59da1392927a8a5a3a6885e54b05a8a94f459d1d5a5410504be9c2b396f18357d5d0478fe2b629a4e55f2de2ba9a97615f2963f82d54b31c5756f20c53426aa594d5b4ae852c8f2527a91d28dab09aa9608f126ad9591675342de59c8f126a5a4a07a91d2ec4748f13d24d5b07082d4ab3d5670ab5bd4b50452c3366253d5bc5e55f1250559311f54d0568fa6245aa7a0ab384988498ab3d54159d5d34c4f4a68b48a9494494a6ab209eafa14b27ab7ada1692da574b3afa2f2b795a478a494d27a4e459c59d8d5742ba5057d2dea59567085753928209550459cad85a8bb57d390a6ace4d4afaba132504559891892d54b3c41469286255d4f43225e4b682acb3946c4a962ceaea82b789294113557450449468946282132929492d54b5f4f50a595d59c16a16aaeace2bab99e2141574a5ade989ca16d1792fcae8b6ace9480b52356d2ba51b3209a97a788cc9ca09f2ec2da5ecb39e25e9eaac89a8ae9da2da474ab04e4b53b492ada575892b24d4f109a95923c55ade08e95d47d7b19d072b2ebcabe5bc0a33b58915d1ea4948d23ab3afaa58b68614bf5bc59c5f91d5a45f43d472ad22ce5b56f5641422fd6f0ad18934c70aceae8b78b399916d34ab7b120b50d33d5675f54b5045f41c55b57d26a5657b2e6574ad85e49c99d05a9e22a54b5f426a5b4aeb826759957d494240384a114a9e94d3342ceae9492b6167574af95b16cb523c26a508668a091d1e4505092d45042544c8fe384b931c65866884ab2084a72468e10789ca31d4d14117a31d5d59c09a9412f4f50b6a824d5093c41e411a4d4708ed4e5094a55b046aba09a97a7aa82b79461721721724247d23ead82d47d57c1fcc98a902d4e560d5f0e5212ad91e49824a9e94929a484a909e94159c5049e95d242ad81e5415bca134c53)))))
(k 8 13 0x1995659743c5349e80c7544ba99a929795642b24f4d505c91623d2f3841753c42ed994e490834c729752ac5da1e14927a2b29c9216fc7f3d44f4a689293d18e16aa4ad22f21a2708569730ad2e6e78bcb8676aa28eabe2da31c3d5250e797b1fc3325d4b49ea8787a8668e506a97d332394a13d5695653d0d111d070cad5b436e698e53d48ea4a1ea31cd15a43d4528ed5d54d06a88b4741523640f2bd98e8e9a20f118e66863a3a9286248b1892c23f9b10ab13123a4a8cd0c49654c4669766390f3b55159c0ba9511ca55b2ec18eb87a8cd0b52acf519abe82acf53c424aac83c5795b4b917d47423a5588e90663b2e0e55e4ceaf6af87a859599474bc85c86245e5316dc1e2b6a1e4588f16d31d9b02a27685a9c2639061ea16543c639895b43b531199474ab087b1216a2e56508eb6e17924a7a93143d7d22d9759d4b)))))))))
(vacT 131))))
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
(vacF 99)
(brp 91
(up
(br 163
(br 159
(k 9 19 0x888474873f46c8a318311f28c9b13d3ac9daba13627a75ab22f23242f27e8e921d5f0b293d3f4628709592ca8a89788f9791c22f24f4c29b2314790cd13a64a3a0384b51b2aca2a4ec7e85452f0b50b296a5452f1fa688c50a31774bc9d9b28e956cc8af82d95608557cc18f605aad223eaea3a2823469e85059d3356d1753125fc16a334ccb46b4ab23982d2a099a2ba608911c22d4b125e28c2d45a54123e66ada1a3366bf8a31950a123eae8baa821752d4b4b66c1ab22ba5ccac9690bcb46af8e1afe16a5e52f15d1695cca34749b068cc1abe19a146a697561c4f57f5b416228d6d2f215670d691690b5146aeafe146b984f5a32e6afa3a0a6abad19411622be5fcb514616960c1c2b4afeccab2578b48454ba96a5a5590e51faa085d5592925a4a0aba0aeab2c18574cd6545a45655d385995dc162b48d916a169564d115917960cbb8cd5753b3541ab5dccd2760a733475a9a1774643a466a827e83a45a9773842fe18ad196aaca2a0b5384ac85a9d29eac20d52b2ae93d01aabbb06ae8b68833342babbab25185dd792b22b2608cd0bf8c397f6746a8c53354d19d4f4534ba81a2ce9e619d505750d1534cd3d419d5dc88aba17f564c0a9a5d4e55a40ba8fa64aba0d52eaae8654574d514e64b3a3156d16d0ca94e505693d4306aea767e8c38a68e5175064ada5dd833f57902c4cb2846680fa589fa334c9574175324fd2c2575413ad2908e9416445048e99b5d42d2624b516d3453d0b51614641caae8f50cd3f5290f52f23f4668e95045651d5dc3221fa3d4a12c25e43f4e950432a192b69fa1fa7aa5216a3a53d0aeaea5645e4d919a3151d3ac0cd2c24a5952f2b685643f5834a55d2ca15d3351d4ed6f)
(br 174
(br 183
(k 9 14 0x5085a4908b568c1ca88962ac8ac88713210eca8d18b157c70a3a0d13549e84849e95e7e85ec1aa4eb067083547ab0658835a6aa523ec6299a4f56d0578c573c2bcb11830d19aa394a119d2da62a0e2d216926ce50519aa2da6451516a508fb445591910c89362ac51ba66a84546a9467094258438432a909592bcc518506a93a335913ed1d71c0e518ace9614a48e81eac48cd5044a5850c558583028d61334b680c9674fd18a66a5247575036593336bc9751892eab6ab21293541e67e99a252c286aaf21891328eac290aee16a07d8c5475c30314c9475ad252b08ac809d32575475c327a1b23942c25e575325ad2528882e49499a27a5b4e50608578b521d7503e8c52bc60a421f6669927e9d6068b3a6253d25216d0728c9615834a4354545854842c4668e51693546ca7a7e8614b102c56d35559322191354644d11b29ea2205a5833552907db228e86282bc62b2a0911866299d2f2d39aa19a5e4d58c547521016afb8cd73d8334e32260cc4870b4ad78c19ab3ed3d5853b)
(br 195
(k 8 14 0x6499a4f5371755f49086685d5414f4b485789d1b2909aa094a9a3f49b0c51f64dc32462a524286689098ab09d62c205a879584d522a708f50949d63546caea03f537504579753f4b48f34a59d18a3eccd0b09921a2354f5026e578c53f59d2c266a42bb832a94b3a584ba85897f172619ca2f42be4696116a668b09b22525844845a9fa649d619a2c445583032a6196a3ed614f4e10a119206ca427994d4dc56d7d3d581013a5e5290c895e314a49c26a82851128272946035561252708949d6c184a4eb1aaba9620f55d42ea618eb3ed3d015ebf9491065d4d54a432a3552923c7d81e5a52d26299ab681aa4895e29a584a30bd85348928c589aaba8d985a91216a5d47eb2a2e430a5c823cbbb765d421c2f972b08b48eaac22eea49aa7d8292398b11c26645cac26299a05791ebe862979584314cd1b2161654af8bf96953457ca69612f22f9aa90804e9929098a175324214cd3ed613ad1d)
(br 87
(br 189
(k 8 11 0x11e2febc89d977675212d2674bc91f6ec2d2565c739ec18d28ac97a5347084291f2aca305d5415b4242e08908cd162dd88f8c52f251a3a0ceb06e7a76e180f23f4d51ca0cab76df91e315c111d1ca3451f5f413b1566aa424f45dca3090b9e3ac1a290aeedda6e0cd3f433ae397f354136d981ccd9beebb84edc330ae78e194130a564b6b8ec183845a59d1ec6747310666aee19a2c56d08fb4a1852c4bb91f5a5596ec334bc91f01696757730cac9aa5082ad591d61755dc58986344c528d29)
(k 9 15 0x6053b2ea0b51fab687eb320669fab6a5205199ab685a8fd2423153b58583191191564156384d536219260cfd66423a628655bb3068fac21b35b4aca52bf85d55b2fe2923062ad9912105199a394fd4a42526aa6ece8584aca3a3f428c324fd4a418366cc903e88332446bc22529b8ab3064a43d883354b0b4a9098a3063f42b26a8e14dc2423f4d54a4a15dc1ec5196107b1467e839e6bd613152106ab3a47c4843f475a5262b061c71e6c1abe11d252bf86a9295d4146688484cd1aa3952967438428c1771f529484d52843446a8518b50893f4cd47c2b260ca305c959474cd0649591774a4d513b306b0a42628e617d57c5a4ac8f508b2d45c4c48b4921565bb366bf85a47e8b51ea4587a8b09295b40508f6bf975354a0ab2f785a8fd24216a4847eb5e9db06478354509610695295d4655212b262831589146e784a5750418a3355216bd772be9bb5639e57c23a644b1089334908eb12119a0a629a2f47b1d62ad1d1755b5bb16d029a2987b3159b06a8cd1c228591332f7a3a3aca35fc18a584eb0588cd384162584c93ad810cd0b50f628c3c8cd354116668649fa3ad295b45845848b06aa420354c94a4a69fa2d490916e7a76c1b862b215922db3062ac26453b18533a5848fb8e2c21891622d4e10c93ad810ab38627a1fa949169db5e3223d42faea88a99d12931569564169355590e11fa2d4b104796a3f4cd1912ea2aca3474324eb5fc3ac112949192c25245a99a17d2d46ed695641aaa485a4d51fa94b062ea0b55f44a569564ab0b50cd3f5375dd93))
(br 231
(k 8 15 0x19d5edb31cc384949610a13f43ed7b30c9d84dc3224d8c304d9aa8eb8ebd8644d69361cd7f28c252ac8354e119ab6816d1f4d5334708e62421aa1aa488464b92527e83551f1f6ac99a161149354911b270b661ca1420f2a49aa9db061aa3141aa4a41aa4e8c95b4c0b063122b26a9415ece117b27a5fcf5035a5d47d355291f630623c7d97b564252624d527464b0627a33458b0212960cbdab2708284d53d406aa9a2ac7b5fc1127daf68e9360fb18a2b228cd51594a57f08e96d3241c2d38fb5640cd5b5c34a57b30c6041a520e3f4d516ab6808b5259d3542442d53d1fa334fb5858306b4a13542926a8e1a52ceaf69d8cc87087e99a9b832a669fa2b239ad69aa94817f334fd0d5485291212ea9bb5e1aa13a28c72a5208c19a948aca3a3998a1aa1ea385370709aa949421fa09116a28cd53843555904a4c33557503c9413543f537334fb5dc4f)
(k 9 13 0xc308e9a338e4d8588b09296b4c8999474cd30c75afe57c1293356d1ea0d52c22c266ada1aa7ab8e18a182395293ac162b696135e2f2585a74ed830d79c726c4a46aaf26749b1625853b1ad3ac159674bc9216fd7715923a142475c70ac8cd274728c15dc75afec980c34a4708e6bb8bf8bf90a8385897700b12456d4ed832ee6aa222ee798618bb8eb1692422651d3141863ad7f3ed616ac1aa618731b233430cbb8f327625233a3eccd1b20d92f2564791792fe67529355bd2740c56952919d17730c7a8524d495f674bca766a9820eb2769b87d8b699d2f23ec9b09b276429aaa8af616d252504e5162584eb0d54ed8334603553b6bd830588fd146584c30509292c4b09d6bfb560a330611d70cb09d6bfb261836745e5a70a68fd5f494864cd5252bcb7e1c73542b2618cd0cd3ad295fc5644da3ebd8186162584eb366d585d5c364d7f0bf87e9292d2e399a3ac35447c5fcfb38e668eb70c3643ecd54ec1d664da7565831750e13061752e5a7354354baa5217223e6a86a8cd1ca94ab204db4e5c88f9511620c369d753551d1834ed7b7fc67)))))
(br 138
(br 125
(k 7 9 0x17d5642da619595342d25bd3d0a6af6584c8a3a688525751692de9e816d7b051a9a61ab213d1e416a9e93a0ea5bca689d17abd9362b2bb9468e9aa0b79aaac8475513f4a494a2f48e9590a48bd5ed5926cbb9aaba88e8c188e9fa2b2474eb5d45dcddb0e57cbfa3ab48bb85e99b30675adeb085a45256d058af6ac9aa34654561534cd)
(k 9 14 0x5656f5840e11e5615dcc504daf65dd1f33417b2e5592d205eaea8fac227a5856f36417a314eb0d94745eca89c201cc385775a4a498a668b28bbac26c94ec383356516d4f4604b79692ca3025bc62ac28e85596f3147308f26cb08b79161aa26c9d182064dc55f5692de584af56418a6dd691aa2b223d6f06aaf60cb1aaacade4e8524b68628cd5657b1590d53348e97d665b75a43848e97711d3ad6f1e411e564508c55bc48423a2f470ac266ad257b2a25e19a0cd4746a8e9595211692be5b4b88474b899a1aa2a4c49c2478c09d29e819ab0a3a0751568e9aaa4b0e5a823c873363a56f2f61c2b496a11e132628e923417b5b55117b534a107499a13d584354b08e956423ab09712b290ade29a5b42de478e94f44842793a708e509d19a394c514d16a74ab2bd83351d2b25c45fc2fe6057d26e72a9a0cd5643a53d0e52f6a69c2b48708e90ac9c23c869d1d1c2284acade2c2afaa2d18bb8a48758a69fa5dc908f2ba8cb95f2eeb483f5a35442745a4ac9773541aa334728e926c670b914909b564bb9aadb8b28a116a6e45659173d7b19d2fe3a44f4ba95914210e749362b268c56426521314384ba9593a5612eeb7b2a2422925a85249d17735479035521594a894d6bc0b4a7a534e16044f4a48a4b3ab68a68a4843ad2668534793851d23c29a978b0a422c25a8b88d513212f584e1037ad2242a4a9a3c98a1212ee6a85a52f384a10c09c2142234528314568f22d47eac2292bb8524baa6e2e5813ace961cc306aaca5c4a494d0b92be5c4b7aa227a149474ab05a54d292b68a4a3a6ab3a14d5a427ab09222d4534b48a6949604f50f5072ad2a69510d199a5bd9d5b45443342be595213125ab0e5bc16ab78535872be0be8f2c3ab61612256f484af4748f0a6ad217b644b0aa28f80b0afe90b0e8e8b4851a92578b698612158577314d1))
(br 144
(k 9 14 0x618d15641d6ca9595840c391e618d12340c5234c31a261d611952b29499a2f61a35cc2bc654a109d34a62af60a15cd752d261869d7b1a29d9aa0cd182344b500af23d6516ab099a61816aca8c35bc2d4608af5a4d51d60618b55f4b799a365314f41376746a82d5873a462aca0caa6eb294d0c514d2ca5845857761cbc85284a4b78f2628cd1752ca5dcc2862ac264b2a619d61922d45bcd50d50468b523cceaca688595612c25a5652fa668675693542faaf97718ab099a2f66a98611e2ca5f59d064969594c5345a316114e2d408f23464986668bd8b48c9142b78b09651425a9aa3025441692bcd523c5a4a8b3a314d16553b0c316a0b4afa2e57129a66a627e8564b482256561cb106ccbbacac385e565304d11592ca6c82de66ae2172b2866a522fa5c4b29591655bcb491a66a0e19a2b2bea5e5d4c31872de09d2342eaac942618be93d2d2156579a26a9ea08d274045b2a3c82759507961cc3584c90b79613141726294d11ec381fa5656f29a15911247ac2469862922a4ac8479595bc2c4ce88b0892b2578c5584b53341591e44bcab664b79b20792bc5a5b31614ec0d41f42bc8f2ac3125645f1d45a4b7847ac29d96a1752c2648b4b122f2694624ba959284564b51d45a45a4ac8f207d2bc4e85689d1e4c95342deb0a76619aa2ca2e65f55129a16a2a2534d56741612b25bc792d41125a8a911609b2d47961ca88418bf8ca1aa564790585892245ed4917f564b52bc8f165292564544519aa159276bfade0c9132b78d98a4899192cab0eb098a1561fa1952be6ab4a3c8af855aca5bcb09592d5793451d)
(br 180
(br 183
(k 7 10 0x2626b4624bfab21312f2838505594456d072adac48cd50419d5b4cd1ca948c89834c4f51291f65047489d8648cd4ec989f62d5850872520c93ac66a8210e98adac19fa18a2fe7d8364a316126266b221b23342d4af9aaaca3a10ed1a0e61c6889d9fa61dab77cdfb1264ccd99330e68c876748f0791ca2b24ecb5282748a084a4cd30c16a5e85a8e530ce919b3f53106a9fa189355613ed3d)
(br 219
(k 8 12 0x4f47e86c8cb18a8e84c53d1fa0b998a5e5070668a561d2f1753f51d2e44c414e25e7d99a8e93d09e959344608c523a55afa0cd504a68c08fb4f43140c530ac3a5e4f4e114d0eeb0e5ddbb0bb95f326ca86159b2eea0a3e376c39732ee30e57cbbaea314b93eccd475610cd07e8ba9eaa0aee29a4f44f59913d2ee5357d5641f6a681d2625a32d40cd182a698960cfb4f53b0a4b0e322624bcaa25d41462d4ab2be4ec66afa12f61cbb8c89c24ec5d55f6645d40a32245696a0f222456a9ac395f2e6669f631561474d502545e8a95d4cd1ca2f21d6354fb2fa18629ccd0eb0796b4a098939466a621f6bbaea7e847ccd1ca5e4644628cd2c27587298305ccc347ccd604304394d108f99ac8ab2a687d9590a099a32d314f529)
(br 195
(k 8 12 0xc54a54d09ba8219a949fa141292ba81e694b3a669ea2ea0335a167467575504fd0334ba8f5674394e9505655dc1d24bc534c9870a5e9b8b92c29e87284f4c3384394cd4a581066a8208b315753ac18ace99a9499a294ba8c506299a94828cc30a49f6669aaa6835511175504504b118a534e50b10cd5041a25886299a949ea2ea1492eadd8334d51caa69f69eada27a2da4f4ab0cd1c206199add9793f4334559eabe87a8ba8c51ea7e87e9ca94a6205e94d6b59d04d97aea826c5590aa4821c70a5e0bba5e4f4d918a5586693d1910649369795625e644e13559906697535410e668d51567e821ccd1aa2ad2f5f43764bcd51db3460f268c46912668c29755e413d2d4e10c29770dd97223d952141122f48f3465a99a18617c4d8b10b51fa449aa7d8384a68e62e47585a8cd08117a759854bcc55851d)
(k 9 13 0x3546896a4691a5a8a513b354cd27a6a8c55847d8d53341aa5a9b28e89891d1aa9e94116112a8e99a364fd07098611e1cccd1b2475ab17f25e60c5fd1d09891d26c9db261612dac1860c9b129335ad32261afede861a763ec4799a36441cf50c513b3551d6ac8b06693b2627e86457304d9aabda3aa884a43557d2ca7e84a8d51ea30c3d5492be3154d0d0b461aa7d857d9d0d53ecd14f4c10b6b0657c4c57f058ada4dcbe92906193b2c53d6ac13621c9d9a22fa5ab26728bc84a4d19611f6d59c330c13160c61a5e474bd8b68c323a3867dafee386886ed7b6cc2b24a5a123a3265fca303ecd55ed2f26c5ec1362c4e51ea708354668f56852930dbf07d9836ac1a230d4d2fe60d7b57c474685830ddb6660d7b3260e11e629a2da70ce135494af6df8618b6b06af87a93d04d9791626a8334fd1ea94ada1864a53105e9aa8eb2e0d53864a4c30b68cc975475c33ec366bd81aabaada475c35e57f7fc67070cd996228d7f37e11d2ea5351d2624a45199abf8629754749eac24f57f079384af8a335408d3d5811755dc07333577655296ac3344a4b113709ea9a5dcd50b6aee5e458a52dd85dd2928d7b30c4641fa60cbaafa989610628bb97f6ed611aa2c2ba8ccab28e82be5fc8f2c46fc5fc5fc8f67498b465853d2d453456466866a9a3f51905ed6d0e55654d4a429adf8355592765859d4f4d111f0cd1aa2627eaf6584b984dd752b22848f8b6817d6edef5d59d5ed7703557b33a5cd3d173335bf504af))))
(k 8 11 0x5649d8a09d67d8ac9312ac0a1444a319a19961cbda5eb6857a762bc9d18236475828d1933472815eac9466aa9a19219632595064a6ea086494114d25e6187d8c38ceade60d193356d0354fb33474a7617d2f5313f42945e8b79b20d15ccbc8b9ac25bcd51025e93a2a44a99209517a519aa16f26cd95d4146bc8bd8bd9aa3ac910d105e5a75cc5e450ade519b2ac84e8d90e130c75834428cd51d6b68ca9651ab28c628275893ad6161d2f16f0c561c062ac23cb2a28cc308f0b098a3c9a25043f49794d04d8c31d6c3832575322b7973584fb3351d))))))
(br 155
(br 73
(br 159
(k 8 14 0x19a759751752f2acb46075b7ec88a68d55640c922cb121c5fb1605a8d957cb49ea564508b495918a57828d4d1692e25d4f514d16aacb16c185a57522a1fa5d43546c86299a92abe1253156106a8eb5d43f4928caa825a4fd1292e2928949956b41652d43cba6bab3a314cd1c2ae862d391410cea827986ca727aab2bb80ce625ab6ec11c26c6760c1653f42d2668d91d6929921ea3345c9aa4586a8cd0d90a26259d07e9aa3657914c1c2588ae8b285a4bd50462a4a668aeab2066b02ce9690d123d3d6fd63)
(br 195
(k 8 11 0x5aa7a4545749c99d2d22846289c94d18629ace8a1604f50670fd6755d29a56c484c52bc574a692f3ac25e594b49ea3854d0d5a5e385517bc24a758534a48a68fd504cd575a762d7b0595212ea7a819d62cfd0648cd6ac6caeaaea8203351524257aca5a41aa66abaa4aee2423a45940d9675656fc4e46c9aa36466b3a618b50b53846691e186264e956d3d0c91c227a618cd07497230c10a9299ab28fd27a5c8c30cd1cc2ca64b22978458c30fd0cd594709896445f4b2989574d55441aa44515023cd5484669ea08b1b274a6a1832ca6a8b29a23646686c9d29ea9219a1fa748668c3635bb04cb76ad8494cd0fd3a49eba6d38384668708cd3a5bb6fc6a8d91ea0d93d4fd1a2e98cd03347a8d562d956fd2f06c9ea26a364e10af3358350563)
(br 75
(k 7 10 0x1752ba92ac62a224ab1b2e1595a4ae9692babc87e9d229aee1514d44d4b51ab574a6abe7581e49098a2d4af5641215dcaf04849eaba7e9729d8929210459faae9ea6a83c93d15904ecd522d5d0ae9aaa0972079494224628b92be1f4bd3ac2844589e93a7a9b222a4f415d27a5a97724257ab21fa4f4488485772bd3b07d0a69592bcc53d4d1)
(k 9 15 0x1610cd2b2ae82ee9299a3d42baaf9d615f494a8921092b3a5846745652557cadaba9db5615d1fa5353b1d629a1ea4d890a764e85046a9c21aa5953b5457b09a95d24a758e11ea5a99205a47d2ba48474a765a9aa2be5049299a03eaf260c449aa3d45247498b18a668c59a73ac8b04d4ae96a7087e9253343341face85ab022ba49579316649d6dfac62760a699aa884558115d62ce104daba56cf506b4c493aae9650264c93f49e8c59aaa8a76bd8a09252ea69c0cd6053b15118b504ca9d64584d4c91c21aa192508c5615bf58c49416a3f56350438466aba2ea504929d20c5334334574e12d4564ae8f20e1564ad93adf88a8668e1574fb5ddcf04949a8b48d93847ab163ac302668d94ed5f0c311562c282534a13d40afbce1652f5973eccd1b27581d2484d919aeb8494d919ac1a76bd8344234d9164282668274d5186334790cd1864948d3a41253549d1520c2264d92856319c1862d5811752fa27a9db560cd2ea7bcc084f5ab4ed5d04f58307d3353b5457b06710e56c5ec7e8b560c6182827e9a23348b58c1fa5d40b5594ac99a3552560c14d71cd1b06bd824a7e99a24a2b24f5390fd24a4f4acb12688634ac9a25d417cb50b5494d50b2875ab2d198b0c9316ebbc6d5abe16a344355391fa0929a230c6acd55647eaba3061592426a83555d1fa68b562ba4547eb26bc8cd0a09fa1412d42ba5a5413f4cd0f50484c9594ae9fa6884855d2720669753f5632baa08908a319aa4855890939245593547d018c7d19aae8418928f2688b504e4b5079494908d1565a306487915c4847330cc50564302ac94666a4a1210cd5055d3f4fb5dcaf))))
(br 133
(k 8 12 0x2bc618578c3354574a697918a6885c55d4944e4e516f0b79562b9aa5796a0b795e6a8444a695e72b1a05756f494a69a22bd392ea9e95d2ea6084f4af2aca69aa1a215d24abb94d2bc62cc3395691b214d30c5a85bc4dad29285bc831952bc5dd7514d25e3562d2b7a4ac58fa0b7a4a5d4a6ad24fce916905796f5a525314cd5645357b1b25dc6a861d4d4bc9e83557527aad833a6cae6634674c6aeeaca725bc3565d49ea722ee5bd2513f0c5af6c3a9ab482b26884c9b22ee564d54e416f5c5594942d2365730cd5ed4d574f5)
(br 43
(br 183
(k 9 14 0x1990928fd62cb0a521865f86a839e58b1692b2239e64d215741fa6481752c268d7733475aba94826cb12ea1712c55d1811776745dcb1981594316bb963574b099a2ba75a4a9f88a97d2ba13560c334d90d548418317e3349b2e4fd58c4d41e4cd2c209d3f46685c58b07498927466b2a92992384eb0689113f43555d0e94d53b5445d4c6858cd92341aa5f96106a96a36575574624ba84ecd50f5344b117e3a4fd16303cd8b574b1aea1633ed613354105a53b2c66a8708c319332e9d9a20eb2c692854aea6687082ba9da526a89d912b297132a384276aea52668b19b20c99974ecd50b4a7658ccd23d9d02c2668b5302619d632e30d6316115166ccb9934ece90e50b0ac668860ccda7630cd513b30258c354116af94a7499a7da7a0b5674674275070d196a505753d41d64e98d4d4334544c91b21bf6b40cd6fd9d2c2c19972d433a46823452b326f437ed1977674cb99ab4a4a1d63461aa3652505a8f22fcc36744ec60cc9ac63ac2d4c33a43446a892961334fb4f43641352d466b265dcd186c8f519ac59e608b1866a81e59d18a62cba99a0d55a4e513d282344d941c2bc758bf07596a3642d46c8d14ed9b0669220668af1863c8fb75cb51293ac334d962d2557559)
(k 9 13 0x25da70a8a7634ebdabe17958cbbb7e1212eaae8242ae9411ec61b762eedf8574baaee30cb18aea76d3b9e15927658c398bc8b1aa2564ad936ef95f17b13524a1f630d6357c6704d93b56c1ea3ad395641d63ed7b2e6a883f44e9563ac3446693634e45ac6092ae2a88ac8335d74958b54573073376b18b193b56c6773c58c56cb197b2be9d8b18b189d2ea6a9ea12527457cfd3ac971511650ba9eaacaee13d76c1d6ac8335f35dda315932a6044f4d10f5495b3316af8565792824f43345585a9d6ddac69fb2e2be2d27a95917b5dc2d24db161c21c262c3f49299a4d87d11e314b099a45877c7e9367dac60bc9aad3ac6136d18fa2847da760d509b335630244fb26c5ecb18e67093b19c24abd84dac61253d4bb9c307e91613d44418934aac96a928fd7dd6357caf06255f24227a5cac62f6121355633d49d92e14d14d1256055f3d41891aa3a4b54f4a6ab214d2be7a8a6ab2c585a45a43999a928b28f55241e67aab2bb89e94124a3f427a365110d50d93352518b32e7e93633a65c4f492b4e19a3d5bf22d634fd83))
(br 173
(k 8 13 0x1b272a9a0a116a57a2a1322bc2bcb54f4bb9c21875749c96f14d0e14e5810365754e577169272668e11b23258117d29a1aa3245a4cd655db070a72bbb3a0d9574484365754e45745a9691b23954128428cbb98a7a8bb822d5f1465782bcb51b21865d457aa22ea90b9e028cf531ac49612ea4d4c32eeb7ab239e2de2debc81123cade3a53d24422ca68cd27a6c89e97d2827e85bcc506a8355355bcb11b2c883f5293345bc5bc8f34e9eaba0bc8c53555d06aac23a53d0629a21a2314116579aaae9fa90815e312fb8c51ec4f48b5bcc1ad29d82bc748264e918ac38e60e91423990e1a717e7ac13241d876ec730ec4ec69cd7869c7d3446687e99243819c4bb4e5bcbf0c92f227a594cea22584ba9bf32e1923346a8c52ead3b06458574e51754d47e822cd519a1aaa08d118647841c9cb0e5d4444ba870a72d78d3866b5e438e59df179192444d39756bcdfb063e861c2c54137ec18871a72fca126d63)
(br 183
(br 13
(k 9 13 0x4941e6949613341623352564419233a284d519a7ea422d24a40fd2bc4cb3a9d86a45799b3129d9f60e13ac5d4888668d15c5630ca87d1f6d78d899d2d224a748589f6d5a76afa7a0b12ea3023166756933525074ac63ad3d0e919ab081aa384b1125334bab162525c4b4b3a6692923262ccd1aaba8e15dcb1aba9f8bb83f49eb569d8c49612ea0c93f46c4e50b11775d4b099a438ba96160d63032a3d5913f58919a584364136bb8fb3342d46cac61fa75aeaaea820cd2bac58668344d560c1412ca66b066c8594be941334fd0d54856303344aa4a1362bcfd32438409d3f4336275e368d75494c96547b032595494334fd50426aba866ac20cd5c4324528e56552530ceb07485a5613ed3d0d51ca0993a4eb08b365351651aa0fa2855d282064936d49652827d9fa9daa21d224a7289e93524ac086a89299a30d7507d14235462cc48d14955d04a99a0cd1ca9e9352ba488584d11d20e94f4cd057a7a4d4ae9aa5ab1a27a27ac487a8e50e91f69eb3a1aa1a32eece99a33a2ba19a35457b3a5a91206aaba2d5ab19d3042bece997394b14956909e9d20ae96a2a25749d3242744d8fb335253ac2ee30d750b5142344f548424a5e411a2421e4d526d9d1f42ba9a92528417229466a825e42cac09ad494e936559)
(k 9 12 0xb4b3a314b0a5208b314bf0fd06a962334c59c7495910d50c91aa314fd4845a458cfb08b17158c9d9d219b4ecca8b19f6aea7a13562cc31c23343a4669aa2ca62422cbf3641aa669fa1892fa60cd5485631953160fd325891250e1066a4a64b2a3d826cc9594192334b8a4a1923856130ceb0bcaba2ba458c30708d517a60d3d165484fb4ed510fb1d227618964466870c3f5e33d475aeac585dd6113b2ee7e9f6ae83344947e8cd62ceb0fd17a39466a76a885d59718b2c219a3647e9d2e3822c87306d58bcb7eb1a8232662c62d2919518b4a5751111a35d4ae9ca1a3304c499d0aea425050715d282ba9ea0758d916ace93a2825e874b1a20e3cd5d4d420eae85a9613ec3ec395413a53d1970668f231668aba3561aa3455d0d51a231666946ea84a8bd08918a6684a55d324eb0af99a3ac22d3b36418ad18314cd0d5b8e6fd5d62c0f36ad5d6242a2665bf0e2aee2522adbf68ccb8df93b2ee1774a4cabee3cdab6756949559))
(k 8 12 0x7088b0c6b18688b187b33458cbd9513463ece126c1f6318a89691f63d88b4ec5a490845ac60fd27ab19a257ca49413160fd3ec8b58ccd18115f5ecb19c217924a1fa49445b2eb1a76338b181f4531f6a4826cb50d5a4a5d569242ac877c7b0495ab1ece18a62ac0d56ad6322c09e959675b30cea4ae3ac6fbabe5783541a24d97aa893d1690c4ac62d2bb95e485590245631fa484d51921632447e96924268a761aa03793628c45b16689ea4b819aa4aee29a7a9510fb9c726c3148b0244e516a6347e9aa335410e119a26d4958d87))))))
(br 183
(br 160
(br 177
(k 9 15 0xdf9072ee2ee5d5af0cd0d506a8b15645acd39074f4e5161334910cd69cb596166469cc49615741e3655af030c66b5e39b4eba8d3898a7a3a465cd39aa558bd5d43a4ba99ac696a2ea3a45483b8c331298aea2c5790d53a48b1061cce516b0833a4b099a878618ba8cd1d24d883074986344584cd1cc3342f57527a6a89e8e92acfd0d3a3a494b08d39751a731a156baa629e8d39752626682ac5e9724ec669d26cbe616a0f226c2c45a91e2e4e50eb16a1d27e922b69fa654b512222da711e2ac5c85d4322b2aeedc86acd7bc6ca85a8eb116d38c2729961ca3f423a4885898d395590d396b23d3d3442ea5a8eb069cc5aea758e93f4c9058a4a27a3953117258424a5ad9711d0e6d391e16120c32e061645a726cb09775d4e9334870458836ac4d96b35e2c22c2d596b0c49612d6dcb16e38564bab56bb85d4fd0fd4d45d51d27a0e519a7585e8928d54749e8cd36441c749612d43224f4d50d92acfd655b70b5074a7a1d29299a19a6c826cc33941224595621e3947589e9b25c836472af23a41b2bc8e96ac730fd16a3641365a94204597226cd916a74826ccd3ecd569cbf0728d93d46c4e51ea365c735e44483aba1b21b2b59114f41b16dc5799a0eb15c5898d39426c5098d365250668cb18c192408839a73126a93635e69c730af1523246c8e9262559fa3125ac6253519931a928a89751752d65e85d5252d66684d8ab3f5b70fd14e83b1606b5250d89361ccd08ab3f5cf71c3ac7e9a10e885a8fd19adcba6bab4e1c726d075b41c75746c8fd19ac58634cd1253ac2acfd3ec3f4e958583)
(br 168
(k 8 12 0x728d528c66aba1752b45ea4a19a439027eb221fa334baa7a0ad2fa9a8fd5e4574334729fa0bd334c91b24da4a1d23f53562ceb13d1aa31683841cc31d6d38cd0c90d1192618d53ec478fb71d8318b214799a7335250dcb3660cd38dc864b060a13945e8c919ad39d6baada1c218b13647ca33541792f53524a34a9e9b22d630669c478409e69299a17524ab68baafa1d29e8c489e96d4943ad7526c316ae874a7a9a9caac8928cd1aa3843547e88f99a1a23549e97519a57c0627a2b25091f1252d67db8e09514a191654d50d5384a30d295d0fd5d4c49755e485b22518568bd1aa5f9b21952e23cc6caea1f69299ac582f4d91c2334eb4743a48e8728d91927e84f4d91ca13d364e919a10e7e93627a0e3b4ac891d27ab58fd214334c29653cd3b)
(k 9 15 0x16b36e0793f42dac89cabb84c53d098a7a3a4c3276b482f4eb23a27a474cd03ad794949e9b22da0f29d83a53b0669792f45e47499275a7e7e83351d0c905b4c93ed2560c7489d96d4f56958447427a5b4f523ac48c58e94942da658e91aaba8b087aaea4942ca4f462d255ad693346f424a6693d6642c266aea11d27ac48ccad6b485d4c5a3a5953f3644f4c585e99919a2f2624c58c5ad6488be93d19a5ac570bd365a50b69972f2c498b1655ad8d062cbd5e42f4668b9142196354668f2b6aea1a732e62d6d4fc62c5883d48d10736e9eb121a51ea9ead6b49caac81aa28d9127aca8648d560cbb84c46197e0365834c5c74f5070474729421b298b8e306bb823ccd0648fb1cab6b061864ec75a7a474988f51cae3866a763ad913f42626c85aa7a0b53446c9fa27630cd513b1594c4759ca88b4e1a23d46a822cf517e4f4d90518d527ec58688d523cb50c59aa1d6356c5a7e1aa1f6688c92bcfd04396d1ea6185088f44438462c479ea839cac48d38728634c29874c53d0af30e31a36559262c8b8e0518cd644f31aa0458ab60cd571c2fc3946cab283b163163943d66bccd16a3229f8e5116d3a765dd6b13b0519aa3647e89ab0623d8b13b1d61aabb9f619a34e3165dccd4751f5844c4ac8989592d41924a44cb2a7e82b24d91d1ea6c8e51ad1c966c1e6668d51b2ebb0ec58585832523642522e4648852c2668e51b2d39d606ab4ec18508fb252d59a30d50d89aa3620f2d59c13f4cd0ca986334e507a946334398ca86a899694648f26cb161b247c28c224fd3ed611a33160cd3248c9fa0cd355295b5775d55d)))
(br 158
(br 116
(k 8 13 0x16304e96a30c0b532c668c117eb88b285a96b3552158c169675ab36e2c2d38b197d312cba76af81d6ca8d533472a7660430d631a31e63549d0d52d61222a4c315d7d11118627658c98a6a1462f41e4eb385a50b5a76b4aa216a4c41312d469cc3986be82d42d47eb6261ae2b1869d5f0b565430c69c8b5ad3b56c27469ccbac669cb08e63047289d10e0ae75b460588d5635631694ed6b0b49b216320c798b495f16ad199a0576dceb49416a394d516109b2c64186a96157ccd1827d88a8244bf16931a6655f1691468399a3042d2162294bf57ce500b2b187315caf91609958c439ca304b530d59)
(br 152
(k 7 9 0x65cb536466860ad23943040c3394f55a56b0e1045ad69d96308e97533470986ad830c30cca8d9475071fa17d2d25d4cd1ca26a70ad6a885e8ac9650b52f4e50ba9652c4234b2a522b211a9497a6684e8bd36430c888365912d2b58b53855d)
(k 9 15 0x3348e864563354156689a926438e6a86b4b111d64c17b3556b1fa495b74ecc0ad215f474c095d11d15157cb282d4d50ae9aa46b06b18eb36430c5acd3a766545a46896b57c32660cd3a76aea520729c258c60b2221ebe8475a55a43943649d23a13b19a8781122959126cd92d26a8f20911ea6545a4813346c86084d9693346c83358d1b2b19aa4686c8335991b25a48104ebce0afabae38aea76e88928bfaba5ac69d8d32a34ec1ac66a96a0c09692d4608e53442d42447292a2ba544b48f228cd52ad5911d17d2e2b18618888d5654ae96b4ec604222be97158cb58c08688cd1aaca96b4ec276688ba9a9484fd2ea334345991b26a59125219a3647586c8d14749d8668d158d7157c3526656312916b644d4866511252d3a76ae86c8d119a0b91e4c30655b958cbe9aa1aa1366c8d14755106daf01822bc39986668609a246822d6b0e53441224844f01b8fd26c8730c7904f0c609b1124398623a2bd3b2d42c65d40b2618b141c41c4a5751610bd5651d674cd0565974ec6184ec830b54759d344a7066ac6242544564a899a58c30c564cd3ad970b501aa5aab24d8c30f2b18b189d0793353b1211592d416a1e4cd4ec26443c20cb55643558358c8b08e99a336619d6d382bcd11ca2762bcb199a1a732eac8b592513a9d8af3543341643a8e1058da7394992d416a3944e8b21c29a8909632c47930dc115c8f02d6b0a3a5f4cd1ca2c27084496935458c2c25ad3b0af0a95851d34426c26cb117a2d21525a561474cd0a89691868e93b2c66a858d6b2c270abe1690e14a56d04a5cd64c57dab0949aac18c48e6a52d3a761aab1aba32e354688b085ed250d18b1494b091e668e10b4a762d22d2489866a8e219a11d044902d199a9296169409b60cc9b3a5ac1aa5a86aad6c68b09a25cc928bf182384669612d47285f8c13ada718d65d63564fb)))
(br 159
(k 9 16 0x3065d47496a31264858ce96441eabb86dd3b23a33a17762cd511e66b220d0971335773a5690669ab5dc9d8eb1251fab68b58122589ea3164ecc0977335255a5290ba99232203257917ad697e0c55dcb2aea7585dc6557535ac58c533525584312648e10e1252ca8c897935668d1d0c4b22312ba82fceb19a92874cc49af2fc1b2bc97f5d46bd9147563026cd562460cc8a2217e073491744d52dac1a520d95e43545085e46493a58b223351d4ec4a49284d8a324a5ad8b2c208e96a346929421a319a928668eb474c52fc316614ce9fa0d562c7985f83347d14e649fa948c48b4a524a4c49694a4b49892449b1462ad8b094b9ac2a4ac18735d31a11295b4b0b461613f46cb2666c2e2649291aa17173d9b0f1b461fae7b4ac5aeabb8948afb222d6ba85ad8b18a16a0b9146668d53f420c519b2ba9835dc5dc648e1111192ca9290b697a2ca64a4a22223d1d3ad875740a36451d2da0748a3454e107e99a3125ad910a30bf1466caea8eb16015cc9264539fa09b5c4c4819a40992b2a4a12564404db1268c9d2ca6485f8a336575474eb0324cd3f42fd5d2ca1b23ac32a5ad913351d1d29daa21774a42ea17e5acbaaba8c86885acbab1634ad3aba949ca0d13347281aac68eb5d5193d41a32f2c09563141463e8c53642ba36466aee798574b5aee2ba2f265cb51b2b185a96b0b496a345b916b57d8b3551d057563316bf8ca96d58418b654bc96d0bc98b3555d2d5d50669cf34a65d8b0668475792c25ab4eb18b58b586aa221422fce55e5776346245e5972ba15f1eaae8aeaf2bb8538ab16b2bac18bf58cd945559)
(br 157
(br 168
(k 7 11 0x18b3061b2ac832ad3ac226d210d50c30bf1ad5655d444e502941f6ca9aa8c99a3a431442b2a62433479aca648a50c31a21925f4c4aba6aa427e86a8c903546c922b58b58d569cbf032e6dcc59aa87ad6ac8759b10d395a2f5790d91fab59d29a8364d51a25a4758654791725a469cc51f66686c85acae99234e479311613eccd6441a27e8c52c21aa10a3cd6b33a5845507e96b32432a325913346c9120c910a7e86a8c958432a6c8cd3cda74851d)
(k 9 15 0xc28485790cd19d2f29098a8e82da619fa3952905ad213f474a6217917ed6a6a2fe26246597061a22b697906c9793cc242608e502f51926260b6eb59ea1ca0d39aac6af217935436e62cc10509aa72a1e31a6cad69a8728dbb0265c394668c31616dccb9d617a334d918b0c119a588f30608e52f4be8b119a3cdb75a525564494b4862cf335e56c56cb098a9486a8668d92d62d23647947413a334d51ca948608608e566c20c39b569297e2c24c4354c29af062dcd73cd59af19a7e8608cd18ab0a5218b73c0e6fbb560f61cdaf4958307a9b23f41925f4fd0b51892bd1d34423a325612526685ada9312614b0979355210ada5205c9aa9a9111891892d46c86caf21b275a3a062ac26193a6a8cd0beaf272a525f8c48d0a5274c192355892621aa3ac314e54a5850495a13ec304b198a18af59af585830d91d62c43eccd0d51c29a8888cd02e51d334fd4c43126a4d51a22f26c8324fb335256443cc24a6295f74c4d492b222223542d4758d94957956419d644c29aa1a2334172bc83048b314d55843346c91d3cc15b325630c9083354629827ea42d389a8e51290624914d458c7da3ac887d929242c29aa1353544a426cd53225881b2c8a3a18b304cc8c54a4cd0c49a958c354c1484fd0b6a3a04e8d536458a3ac886ab0605898935ac59ca3645aab288894822cb119ac18694b50e2b4a684d69361b29a8b4962ac8949891cd0c90c9735892d2c186b58b3065a4bdab2b6862cd51b2335850b48cd01e58b26cd9354364668648f23123246cad64eb229282759524a4d44949a8b160c2525f9690d3b5658c60a420b922d833156171d5d))
(k 8 13 0x14e6682c6b297a2d6709ca2d65646549d0d390e668e10d918a7ea3a1aa60c7483f58b0e5644306654d9186ba87e9d298814ec59b205acc4b166a946c88c48c904589914e284a31926caea8e8618c48cab3a2f48e90762c5cc14e5e8bca3a5741e52562cd90d50c339424ac597a0e11aac5836e65d6b384c32750f5640a72626c8d506ca3a3945cb5a5f831665d6b36559057cc31927e9d2b1851813a72986474d397e24a47461aea5e462ac218a9297e2549d09293a608e908e8c32742f24e97e3a4fd32418332a56525324494324ad2fa19228cfd30c13a648d9474793ad35)))))
(br 159
(br 83
(k 9 14 0x4945649e85e4a52762f24d9b28e8ac91d38401646715d2b2379467587a9592a2565911d62951d26cd90a314d5643144589b4bce10ac8a499153464a3a1925452533449408b2fc32e3189b4bcd947414d4bd1516916a5451d384ab62c22a4755911d22aa893d09918a3348e828ca10d94547e8cd0cd2b25d51d5dd5d0324f522a3145d4314cd4755d13922a3348eab24f408e91643ad6a8b4e23a33419a8a86c969475590cd2ea1ea454a08334fd475a709c9ea2b25d51d0d91c28aaeeae85ad1d22aa8b165c80ba9927e864a4aae9591412ba2ba3ad7f0a3292b5843862d6b56475b6e106b495d1fa634ca8eb62c62b0ea699a0a91227a8634564c3ad2a6925334d104e8a90b1195504cd5349e9c2948668172688669c2c591e22abc85f8acb4a5d4c50929156ac8588a9252eabc8334519c21fa3353b1d662833451b1626d1f5fc116668e1276b5842ca0b1631427a6c9d604da5e8a93d385870baa4a5e458c454e147c3ac7093b19a62b6e17212947c6299a3acba8979ab2f219a62a4a1722b25b46695d385155dd61)
(br 143
(k 8 14 0xb298b2c21a25e55902d2949eaa6819a6aaea45462cbca9aacb0631614d1756251d544b09655cc19a60cac9a23065657958c16a5ea3a5fcb52ba8aab22ea575492ca2b22eaaea821715d48e8a099a372385393d4634aea2a3728eab22d6574b4a92c589c94923a1754747e9560ba99a474b6ab219a1f44c8b89a2ae9720b59c250559066b2aae85d59528c524ae87aa82c19aacc8335591a5041ad621e28ca09aa09b324fd3355d4a4051b76a099a3f43442d4cd1c28aac2bb88e85a8c59794542d42eed1b3262d1d564a887a8ba98b4754165c334c5866d592ba28c9b0335755041411926aa5229a7aaba066946ae9411b21a3354a6b161361aa504736cd5960c19511a2e5df22c418ab08e8b53345c94608343c7e8b90f521e334584b511d3f48b76d6b023ad28b0a8266aba0cd4543551d56419a3543348eb9a0d517266b4aae8a0ac20b59728a8f50ba96b3551d564a35dda7)
(br 133
(k 8 15 0x4f4b284f4e506a91a02acc15a428ce534414622d6b0a3344d5534354b58b54f418d4a47d16a31616957529395772bd590d502d2a69aa3e8b562cb082fe5a4a35acba9aac58fa3155d2c22fe5ac32a68adaa6a521635ac16b565291f53d18b172585413341b23340d15b58b5649e97253418b5356b05197a1824bc26cc595d1425aca3535391591635acaea7a6a8ba86696956462c60cb586c4c6ad6c59461b3316c186558b5ac334548e50c532a68b0eb4a9a949ea0c5ab25a8a90574a309b53417e28d4d2ad8b364668ac9512e4179312d3aba564a885dd5d2a21792babf862cbc96abbab25585acbcaba5e8519512d2334116b595d3654d3551d)
(br 73
(br 106
(k 9 14 0x2ea5e45a96d2b22da56450afe64c15969c4f0b5285830bc9752fe8e8c197f5641165056d16b2ea8eb0e578c3810a3e86499a2d44f224534a89612b225c5acaf97561caf0d3ab219a28c68d5979c16a668a30669eab48335a75b468d5960c2d2584cd17e10a2e52f57c7316918d29a60d6b12512560d9707092f19ab5b0e2fb163f4489a22d4bc860d7914d62d412c216229a7091d62422c584d111d504b902f8971f46290a2ca32ac599a2c4c49915043324e4c6b7eac89c97524aaf819aa0b7a27a5c8a49412158365c27a7089b19a05a91e1f48912e42858b120cd1cc458972e5a758c53429ac19625645045054d33418d2fcacaf21793ceaeb1617e634668494ae88b2fcacaf2b18b09591612b2d5afe5ac19aa69490c8949535632b2159292534e52a22a27eada12e3123f43645aaf20d950494ad6c58c508896a365495758369c2be588a09253345955965d3b0acaba1c211226d1d2d42b25856d05a8af1462f559574d10aeb064bcb0a4a1fa4742b27285f94668851a4a11d2fc4d96a05fa76475250911692bc518fd344475e43d428d1d09c94157458817c664c5a2aac9c22b22b24e8ac92f5e51d2d41b22453b23a929422825d45d4b59415642eaaeafe2bec894905747e96228d830cd993574d298d564564a09492d21ea475994bd7911d2825641565793b19aa48f19ab282564f51412b266b060a312a8e956141334525834ed991492b22822ba5d549141564cd146d38589591ea28c1e46499a94b3a2d20cd4949c92f5b44bcb49752d6a48948949416ec3f46cb46238324cd146448970bec1866583252baaba1752d6b48d904f2ea5a46cb46acb163e828c589690a32d2365595740ac922ae9150f2518fd3442bd2531577)
(k 9 14 0x8e89d86457730e0dbaeeb19a379c2ee9796327acba3a6888e9413842a25352f2ea8e82555d2a2929920649d628d253340f24e4c5192708628bf15d23a5a86293225e3340be978a34747d0cd1361875452f494d909285f9593953b0604b55641592d4a8b2e28d2f11512f4944d9b28e8574a69ca454bb94123a70956c582ca4545d51d0cd4f47d6bc454a11410d11413651d5e44e48e98a1752daa087a9151694755911d11d2da5d4a0b2e23a23ab5975282c3aa22d64e4ba82fce518a19219a8e9fa17547434515445775758b075aba06cab29c9ea07d2a28c8162ae96d645393f42ea9c9510d919aaca2a0eb11a3ea7ad397212515207d2c4fd32449443cb48a329a2443f4519e60b2a9a7582eebfaba5350f18b2ea0852caaeb2a7e9923e8c53340628f2bb8b15743148b05acb6a9a66a827082ba564e528c668ac848aba39466b1a0cd5645654d18b61ccb839466ababbad268a521a25641fac895962c708cd0b197f30e6691e12516a58ccd0b94bc2c65dd15564c5068a4a05892f2ca5045a8eb61ccd23c56470af206cab28a8758cd494c56ad61))
(br 203
(k 8 12 0x16a4bcb19591793651d0ac96d454e10c923a192bc81893acc923aa8a4a2b25d47492f2ad8b0649fa03ca3a6c8c922c25e3355111d564d127a1caa09721ca1ca344668334c94955f2b29484bd1d23aaf9592c64646493a2c67e8b484f4e14e423a9793d2ea27647579524d2936634b49752ea4d9db136508ab5dc9db4622a5d579564b513b0f5276af82c56d27a7284bd3923a16d4bc9ea925944f4b291d564b53440c5b1a5a4f51693168e8c6a76af9634945941755b419ab6aa25658b16d1fa9db0631a2eab483165e4669cab68d3a3aacaee0ab69c334334750cd2da3f53b0c6aca4744296d1fa55b760b49365d4cd09b0e62acfd60d63504d5)
(k 9 15 0x22a3f49e8a093d2e41faa895906254d322b195116b5649d0a6a7629a70956c58614a4ad25944f559019acaa9a1b2334e15a4b586351529aacb1619a3f49e9b53161fa4f4da8a094d292c593629a4f47e956b185ac5a5412c6a696506ca9a92a766a8ac81c2b495922d8b27614d1fa5049299275a521155749284ba821594545747ea82494ab0b51fa1f4594929d24d82747e9251cc50422a6947ab9eae94924457445559292f39aa06ca224955d2749b0ac95d3947e91524a55b161592ba398a495d26c1faae9412e4454a09252ac2928a88aaba19a9285255d15d1faa09251ec5748a9252acd566419a728354688cd4955f2b20cd0c93ad250e509d19a87afe6ecd898934a64c388cd03cb4a4e9226a807d26ccd12e649faaea52bb83343f54d5b418d574d5066aeaa0ab20d519a324708a129ab68b685a8d957419abaa82ac9362b20fd16ab68354f50cd3855d0910e93655926d8b1410a0aea7a83545596a8a8354708d907d3349b04a9ea4b85f83e89d33473575770574b51b2334564a48d93d4d517219a3643f4b90e10cd0ee6c8fd0b51411442e497244d526c254534e927a1fa4f4b92ad6302d55d29a688ac9b229a708cd03f46c94a3354d292191535632b217f2a266858d412a2534a49ca29a544fd5b412e5089519a04b962d88bc91612a55b163140f22c4b592236549574d54ec15d3252529a3021923855d070abaaca521fa4f4b93ada7))))))
(br 175
(br 143
(k 8 13 0x32a5e4b91865642c6db9c2316097186d5b2e1b2346bc9616dd1d16309718b36465c5e5b7384b1a5e1aaba85ac910b59aa8784c95d365594d4182394ae88eaa2e18322c6b161a24ab123a48e92f2ac31642989355630a897543da7061a1e1594a4b0ad223a322565a3544b1b6ea68b18b08a696b574c08b0aa258c5745ecaf36ec199a0a68d919ac58d558c6ac6acd5575590b59633345a4b1986748356b098b3346c85ad1d2f6a8a5ea486a85f4bd4bc2d209d2c4af16ab190f30c1aa11661a2a13529ac596d3ce1634d4a6b6e979c20d5254979ea34a3642bc9d2c60b53842745c9b218d2bad285796b18d68c9d2c66aa6a1693146a8d95340b52bc43cc33543465a8878af5ace145416a618ae9a22f621e609aa364f556539)
(br 73
(br 195
(k 9 15 0x3446a8354b6a427a8e101aac192a0b93ac709d29a8cd16106cbded59bf1729a91562c1b29ab0204e87e972dfb16316398c5b22b18be9a32f25a4689d9192192ceb56c586c86885c8649aa214d962c13ac59a3665910649811a2d5ac28ea5ea889a85a9ea3ac1692c662d7f354b099a1353ac7a8cd18b06c9aad586c85a8d9355694752f0b1a6a334334c0a2a748177354cd2da8a8eb068afa4a42ba3e8d1354f50d118a5f46ac6acfb5840e62bcc517f5e431450b1a2fe3569796b704d547521524354758334b48d93841cceb6044e4878eb0314af0d10cd3edc71d6c1ad21a21f666a42b68d196b090ab6b0a3a2d23646688e98325e628669d219a485a7183242614bfafab18728c91613442bcd5071cd3aba5ec8517b2baeb9a30a894975c948ebb7ed699a17b2d2708eb95113e6fceb3a42d28e8cd1ea19a3645a48386c90a8e8339ea151274eb6fd2f62d4d1211526643846a8cd58c16a56c909a22c66a8eb1293356d0d119a0792d4579aaca87a8be8668364b49c2839aa20e33405a912669aa4291eb1858cd505ab5258c8f4759d0cd06a9a730c5a4e11692ba29a9099ab68454909a2334b084e9693551d3ec356668d9061afa0cd484d503c9863346c9a72e5633a53d)
(br 219
(k 8 12 0x10e1aa908e10c316a2c268cb5a2a075b46618c6ad69aab20c8a5218a908e95a4595390c097f2c69aab29d8b18cd1292fa7a82fd394d4159335610bb99a31aac9aa8a819a2fcd558c0bc90ad5a5eb485582d57f0b15acd50fb585214754916b07da42bd8565a32d632a354acb06b483d475a72252b49ca32a3ac30cbcab2475751890d110a1a2909aab1a9a1aa0af3546cad60b1ad2564d51395f4949a20a497d344b5ac60d52fab18eb4e5af09d16335458d6b3a42ea3551d2767da7a27a4d4624ba89db460973447daf621eb584d8c8ac62d69db4e6a89a89a874a767e8cd1794749e89a96527638468d1d2ac4f45e4b5ac60fb614b5a762d68e9aacc8bc96b1fa4d4b9242b18534c31a2ac84b96b10e9d85ecd187e972688e10d1a5e2fcb59aa8eafa19a0324c31f6908619d27e93d4ec25e5e47db465ad1d58551)
(br 135
(k 7 13 0x1511394ed9710e2bd6b05f4949ca664bbad20cd27a72aba13d4ed5168c60c2fadfb8e29a525a75ec19d1723a53d047a7accb2e312485bf3225b54d1354eca482ea6a866aface8e94f5a705c9ca3346490e1c74f42fae3a9ac1ac61c218a3a561090a766a86a8274438cd23dc11a72522842b2eb88723d9d18a618ac8a89214ec9c830d7d525791590d52520cd30c5791e3a53d495ab)
(k 9 16 0x399612fe1594ec284be8e917d24a585d134aa8b162ea1723555165c1223ac90ab22a25753b69c21c978c5b2e05655d2a2c5af214220c8769c1aa92af220e1b292b16ae892b4e3cd5d2c2ac8e924222a0cd1866b57f3169d9aa0fb475615a40c335475afe0d156475a223cd5d52430cbe92530609d2443345853b36475b16a8813a7298636416a275591b27083149d1b21b2508b53d416a618d93ad3913de709e9b225e5249e9ea03988b0d9192345974bd8b2924f51d0a89ca2e42d245a3a08e925364bf64415d394912d23655927a9d85249a9750d3a6a474aeaa2648ae9b27592e0c597f5653900c55655d1f6c1afe15d19a3ed832b2c5a924f45740688c919a3558b60d7f1615a490a925d415d24a21d8b56490a72bb95e04e95d6ac60caf12ea48356c593a3464b8ac86a8fa15d31aac921314af4e413b2426a92523ad594d0b0a924e4a693a54429ac584e58b0c5a4a748fb6acc185358379c670c52b21595458b1396644f4495293163cdab15d29a4f5832bc2a24f429b561ea2e4bb8949613ad8325dc715d0b54e4575490495594e45748aa924e94d0c5ab21aa9d8eb54427a5e5592760759caacb7e09d1b2ac819a8a9211ea61a921d630ca89215345753b79c670f50ae8d5a4aac8aea424f53b0a69924f4eb25da75ec384628d107e8668a241c9d62c3845a8d1068b4e9d8cd24213a83afa06696a4483a4bc97f6b42fe5e5a7564cba7614d16a29a5f8cb9a722c354841d29d83a490afe2b248579306a494d41cd504d9b23343a4509721211b2508e932e1863449286892565de70a11b2d39aa33829a6485fa3ac587a91d2ac11d11d5e46290a4d55127a5c84e8689722ee65d1d13d2421165f9974ecd525c56418960cd552426ac18438d50d1121355831f40c5ad2564c49215341621e4d552583315c72bd63))))
(br 173
(k 9 15 0x8e858474b0e13a30e664d52c29e9392d461c5b4ac9aa30e479a214d0d5654f5032c6890ebe862ac28e9590a696d3843141aa3e8a126c344628d51ccf5023d3d5f45e561475872bc22c1790e6b0a3a2c2acbae0c63343993d116c38a683344ba3aa89690b515e9c85648eaf23a48b21c4741aadbab25d4bdaf2484484c39a2a68cb9871956bc74a7a2b21aa7aa724dbb633a3a4484a88b69594e5a709093a2d21829ca523562a2564b6b4eb089e0cd3024849e9ea072962485391294f56d06684ea7a5d57d0cd2f23156109d19a6aa3ac38e188f11616a484732bc1754e49a94d3d42d2485492ea5351d08aaf62d42d43558d29a9c862979484b4ab2db9862c20d53d45851d48425c5b47eb3218d2b22d47e8bf186cc9aa1752ca5b47e9862ca68a522b21d270ac29caee1972f2d58186be8d565424236e61afa5e5a306a830c6690ebe9816dd6b5441795fc61b560b09296145ad7d68c2520f60f6d6be64756b5fdb75a43943a43f521594354748fd0d52d46c8588bf635354e53b)
(k 9 16 0x13d2d44eab29c93b6642b2be9350c6a6a4949d1fa2765cd3d5444e4c08b691d2769092f1812d24bce507092f62c668908cd4ed5170c6344d49d2fa135564c0aa211d302909595243a47d91d4f45d4be8a8b8e3ac17d4e4b4a7ad996b4bc9db6e1395647493d0d92a24f4b918909d1fa474c892119aa88625591b731a25d215241952d25a8d1674b58ca96b3a44e4fb4f4d558c1c2335633163ac6dc4bc2e4d558d351e70e52c64b8b486259533aae862d69394362c58c59d6a88a89615ec62c2d23658b2ac4844849295e1ea4b9aab1b8e3020f55a4e52ea24217f5a4e52a2e38c08fb3ac1f6312bf892b226aac6dba9a057b66bb8b089715d29a57b8e0979ca544e11d63d4151324eb25c3349095ee18e38ab08b19a19c1623345ad2171caf0f532e4b9aab185447ab1a0fb2d66a8b1aca66872963534beb6ea4809b2bdc7564758668ac9d2db85c871c25d07674db8b59d23ecd558d3d0b29853165c8889153ac58cc59c207e9aab5887ab21591d2489c20b94bcba87dac275a6a16379c274668f50e51a2b4975242d9ab209d3027d9d617f3226aac6db82425795615e4597b0f519a2c65450f494316e188c98b312b1aba16962c2d2544bd95e18d2ad63314d171c074b8eb18335695b4d51d60335a35a490ada9483356d03249b3eceb5858753416a5ec62aba1aa8a86aa421213ec2c261cd52d4354a6907574cd062935324eb0e519a0d53956904593aa8866aba708558b193609d1aa4d81aa4d8ab1f4d15e42c466921314f55242b2be8a495935494826c26cb19c209b334eb61c58db73ec2745c83857d09b2422e4d558c2d6b489296b58d593a53d0bd83))))
(br 151
(br 177
(br 160
(k 8 14 0xbe96160c5acc197d62dc724c0d571da105a9a22c266862c534992acb09b25381ca7a95633427a4d5a10be9ca4d466b165ca160b931ac58d097102e57135ac586a8728bd2e5076ec17a5c8d50f52adc77ec584584584c6b5ed090760c2da1562e5652fa6b45ed4d534b68fd3e2334b28d6c06cab1632a535a16fc9361c5f41fa334bab0612e1b225d7919a499aa24a5d466ac2bb8728fd18b364648c59c21910bd16458b161ca364669ea0bd3653527a5c82446c8fd09713622d8b2f2c18398670cd0d44b9070318bd1f4850c5afa4f4668c5872b225e9952e4933542f233474b060b50b93653519a4f493585b7)
(k 9 17 0x7a829ce117ab580c5a2ae699127462cbd2fadbb2a19579c4b85ac930b942db74f427424ac197d0c897d62d6b71c0ab5f4c50b0b965f41facc9a52fa2fa62b0662c0da9a92e58b26c3f44e91d0d4ae2c597d2add30831794746685a4889566c8d119a4283646693565436464aca5cb165f5bf29c1325c8cd060d992c25f5bb79c664be8b2b16df8324cd0dfb16584d929c1fa474c90e534416523a5cb1626a4f4caac26c8b20c91ca22c354d9594c485c862dd3654d696b3128eb224984943653562c27a5c93285b0e2ca5ac1d22147e97923ec8b2a26a3348e8b28c4bf61956e4c3b7ebd82653519a4942f28f8bc8d12d649a3a6c8335250bd19a8a8ca9593125ad1d5a424a3443248b156c183389d0e60cd19dab183644930d10c36543456547cfd62c26a474d90d91927e8356c599a475693722859513523a709aa26a2f26451d0a110e116345830c9264fd27a5c81323448f9fa5c86a868a3e8e956cc81723f48b354728cd0c299116b62d9530c30c2e4590c126c2ac5ec7eb228f9a2be83349a86693d30a70b060cd4549a91d24c4d45a4bda3a8fac2dbaa2242182688c3893306928b48b48931fa618ac8859835a52506c8fd2d21b25a5256dc25c3d5bf0ca96907317410a8e9311e4d929c2722a46c9ea85b0e558394ca98619227261811a4d9b25386ca16c38654c198936430e499d69293ac5860d7f04957f156f3b8e19a3046549d0c3152334d10eb495b706684e986186334d524c274a70c59a2294b498d24285b0ebe818a688b48c5495c703ad2560c6191f6dc05588b3846198a2d2c594e08f3343a430c6c8eb315e706299ac19261aa3141e4cd42d875854d))
(k 8 14 0x384b480c69869c92165dcf04e58b186cb84f59542db756461c4f4e12620c113a156469aa7a861853997475210e50cbb6e0ab2c253b0e8ead2a48db8474ab2c2e38c982f4a72160d92f464a62364648ab10e344a747470b0e23a3becb98773c60c8e8e12161c21162b91d0324bd4c48e92642c59159305b762c062c791423546765dcf1c53226fc334a7216385870591951aa85b6e61aa21833542c253a3a18111d61d615340ab1aaccb2e2ee5854113d06cb0e30e6ad611aa8ea9211d1aa19a23a334a7216b0b0ea6ad229230ea686a94d13d1ca5cab213d29a3386293d61ce10d52ca0bdb2ec58485976655900d142cab61d8b534f54e573))
(br 143
(k 9 15 0x545cf65cd385d58b0669460a499aae9513b6e1b4e438ce0644d14e4a8bb62ba16aac89894d292ba8a6aea544a09ca5642eaa694933454456541159534d528cc30ba8ba8cd564a4986cb81a2355991352da60bb626a394bda822ea5ed495dd0f0335c32f6ae9690ab1aa69418dc31bb3162522ac45b867e88ead2a69391db0ddaba35e0d52c2ae8e56ed7b5043341ca335bb5ed495dcaf0564d518d2ba2d25758362c3a48e8cd15d60d615243161d2558ac9c90e62acd50578ab5ad616ec3f4364ab2d20e15ad6115d1a23ecd560d4d0345952d20b099a3a595161316354559f67ea9a0cd35429a5a58362c334a691d585496dc21c3549c83946aaca454c485c8d54d4e91653355111d1951836bc474ab62c624619aaa4b2e0af21c6244d48e8c19aacc8384e6a6a19a8a8ac969475615257758c3445d45644c4ac9469c9861953061faa6ac25f563047466ac2b18bd8bdac28a80f23257b16a43ccd5742c25798350428c1a2798e10e121cb91591353856117b3561fa5d5b74a5395dc0a330d751771592621863d45caee51a721fa2b21a28e8cd28c1468e95930d5103354126c6769d5b)
(br 187
(br 157
(k 9 15 0xc5adac18e95a406aa4ac191d5e460c74ac20634d5494cd2721aa584fd645630668d13f417d5943354126a242619721794d433ab297d19a3a541354474365355856306a8d96441aa7ea4201e5612d4608d94d4e94e55b0d51d204d4e51b2c18cd0728d94d4e93546bc3351d585630748cd068b06b69aa3d435462ccd475690c697d13a6a834eb196b3541f6d595b5851d48549013ab09253ec9883f5291493edcf16116a0572e4315293f4af16143c9312929c4a462894a62ad84a47d87ea62252878b093124a1e658492a525792629c1af67462a522d6988b556c3566a8d919a1b23549d0a73042624949c92656ce50222729632444e8b924c970394fb1b24995b0488b91f64985aab64bb9e0d51ca2d49343cbf6b4135314e112534415e56cd2a521ea928578e5504d50d90b51e4689261cc2d44e8b573cb19f64d8b93543541366a929444e516d2f212626c97094adae7a4a5f80fd3acc91c2948688e52e439e7d9490f51724b89295e09d52473d8b0629251e4648b52bc2f258c911ea1f65c92e498d198b0a49f6e78a498b25c24a3e95e4d9aa58850415ea095b4a4fd039e3c9aa7d8c55843166a8af0325616646c92973d25335830af18225c8e8d90be9fa0b505aab657ac28e9a22c215e315293342c2c182f28e8c5274b1858579161312634c52bc930c698973cbe9630be9892bdab56cd54855d)
(k 9 15 0xc51aabeaba2fa5846aa4a15e15631a62ce16641ca61b4e13a5383d830c9d1ca3649306193a3050f65c1a213a18b142ae98d2bcd51ca94a16b58748f31c21fa1fa344a309090e1c226a3c946c386892ed385087a8c316aba8e90b689d564ae9c20e631a3f4385870b925ca369cd50ac98a0ad17a9a8fd3a5610322c39466a9591c21a20e53148d2ea18712e2bcd5284f54a55b04a5873342bc7285a4af03e9aa334e5565bf03c8ba9ca87b2e0b69eac88c6ab20579874a59d26258462461c335993540c38af674cd3f472a52585835755b15d1fa5d4564baa3a5f4748284f51392ea9a8564ba8cd6651d17519a14e4e5910cd56d7d2e426ac18334708d160c2a46694e7d8334fd3a5610559ca5747e8cd0cd2d25d4ae8fd31a4d869c70ab25d4668e93762ca5e43f56160c5704282acfd10f65cc1b5e1b225ca10cd12e74b220b51b2c19590b5165364e95e4930bd1fa0cd6ec2bad3b063e8c189cab2508e956cd558d41074a6a4547a91d07d1f660c24cc1a0e090b2a668e13a4484668e96fcd79261d24844847495615d564749c2f982ba475e712eca97e2ba26a708ae9ea2ba61c7d8e9335836641353a466b0e13a334ba866ab23355d504618d163419a49b0e4883355d26a474ba96a1ea4745d4c34844f1211214749769cd518722a3341ab48466b2a61d1d17357423a454a70d50b54d5833ec3028a9d2b085f4e10579ea4747295609095e474ab16919a709aa1825d46689d0d919a5d58739e538355392c617b5f45592943d9707a99523a4e85751d1865d4579aa2ba4852942d6b066aba654708146caaba1ea2ea3a4cd03e99a344c395d15d3d58306b55d60c748cd385990909463065d46685e47aaba23a90946c3857490a3a4bb4e6a8568334c345415d2bc5a89d30c708cd0d3a428e98ab0843cbd8324cd3555d0f54852956d49))
(br 135
(br 203
(k 8 13 0xba86aa72ac8648d55445d41cf62d6d070b16c6a720e55d4908b6862d352755954413a394b122a4d54930c4841aa5b4316b5a6a9cab20e93f413a4aa6a0e93f430ca08d14f57b5453b16526a2d6495592a227a5d5410c31591d255812a3a470a8255b06c584d4c4aa20669eaba8ba8cd0cd6653d26aa097219931a24a6548f1953a53d31624227660d3d0c192a4f5355442f23a4c59ca2d4668668e109527a3a4ab12527a4d4bab760b94f4b68fd19ac18ae2b22545888f1d21b29e96d2ea728b113d2ea428708b92ea9ab4e1834f4c697526a3344ecb166493504d558c504be84c53d4a450427a5a8d1282be84c44ea7a394baa52f782829eaa22ca5b5394ec2229e96d2ea1a21bb60cb2989504d558d5b)
(k 9 17 0x5258b09aa9217b2754d0564d5534a492629a0d5564b4b6e8598619960cb282bcd52fa41c7485ca62ac8f3860c838c5354365611592fa5855d71c31256490b7e60c8586b48598331474ac22421864e88b62466885242df8b58cd24ac190b355a75340e5624c590b2ac18a5390b2d66ad61525630ba94d27aca9312c6ad8bc82fcc353463458d795644f458c9c979564654bca9a5384d579121565ab0caac60c69a569cb4ad65e54d60c2fabc963272139069529595695accab6eada760632ac19a3554d2926184840ce23d4d2826698618b2626694d21ca715107a9312bc5b498986a6a1608b16d0d52c2d7926a694160c584559bb045a9a11657bbe16d1211d26a866a42628e95854d26a22a4d54903f4e919adda820c3544312bea9a0c35f46abde13d322a68d090719aa094969dd31411d21729e8a6a420c55f45049e9aa2784f49a972121534a09aa0cd242a69415f5bb6fc20e6c96105c9aaa885881f445889644d50c49c235466ac2a68b086a95e1b2335a105a8fd3546ca0ea0b064982d266830c6698ab0a9a14d27418ab0a42a48588d90b933541033475b3a478d90cd4c53d29c27a4c4c5aa219a0c5335610b4986334749aaa68558cd16d27a5ca8285ac60a69c2b093105d4cd5b415d33460a9a98a525f4282534f52da334624b084ca525f42fa668f541c9b76c1695059d18a1621413356d384504be8a093d2726a9ea1c207d16a66afa16b28266858941395294c4af14115d19a4f4d504ca9a5040932bdbb20e9eafa0384668c524dbb60c535cb5856356d87))
(k 9 14 0xc35a44c4c595d16924cbd95e2ca65c60cb285a4c695d354575311d2aca7a16a34e3d48b186384b58af24c26c3844b8af24d83355491a139669c18d3156129c0af19a628e9584484929aac1a9ab18354bf072b46ac8564c109e538bc84f56b0911b23352516b524494344e5535b760c0791a2499aad58306b48b598308b12625da752424c5a46c86c936c1ab26a8b90c1a9a27a74979585630728d924aac86c94e2b2cb874b569ca760e1942ae8272ca9ea2fa5851d2b25e4af03f451a9a4d49eaba2b29c98611d1a7574d50ddabaa682fcb94e435417d2d5953a53d58c6747488e9295e4db84f4b298618623a4f4b56542c28eaf2b18b0a729dab614d3a4544484a695d2a24598614929a4f4ab31657813cc329c7bc5582f88f24d83029a909a260c484d90b0a9a05a59d4746191e4c53d2926694e1413a49081cda70e914d48423c7499934e9e9aa14d1aa9093d1d2b0be61aa504504a494d3a40c33554d14d525211a72fa34e6aa7add8a882c541344b08a093d2e40f23644b92516a9e8b495d1ea2d413c6c9c23f5413558324d630e105a9294f48e99a16d354335290e113d29a6691ece828d1d2847484f4c09c22ea252504bc8fa284f506a9616e4c0812a335512426ab3a8ebb627a27a19a4f56d384504be8d513919a27ab4a527a890866847a7abe8629795851d2bc16a5a53d0a109d0a6946628a1654f50cd0cd48419a4784854d26add8a367419aa69353145345349ab7ebcada2822421894846688b69cd507e8b514919a908a31d416a9e9c2be8bc84698ab0a3a6189e89eb4e18919d2baf7b063843d4524a093d1cc11e2ba4f57f1cdbb69cd503945a98d1fac1a820c119a4786a8c119a74a7abe83158303359d1d230d4d2fa27ac1b96073355a75856356d87)))))))))))
(vacT 91)))
(vacT 119)))))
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
(vacF 99)
(brp 91
(vacF 91)
(brp 97
(up
(br 131
(br 168
(br 102
(k 8 13 0x5641923a8e15bc2b29e9214dc788508a513d2ea2ca5d48f5bc2ea9e8cba4a9b8649e223a494564d54749e9221754f4b79873551d1974956911d1927e864822c47ac6142ac9aa90886dc81cc3d8962b29e85651d24a23a5653d2444f45652508f4756913111d09f3556909f14e649fa23a3545383551d284274408d52fc654a68b789d21c538a688714e3d99290b460b1b2eaf8bda8e195294b28518c95d492ade32ac5847b2eaf96315f0e10ea47ade2c62fa5351d56c53b0e18f56cb78b7b3a1592cab78f14c4c5ada1594f492853492ab2524a319529a9093a4d8ac8af8e93549b828cb4afa27615b654b4a9a6a9372840b4a9a349aa698a69591aa78b1a1c228ea485349794e5bd8b16514d09f3556903c97d20470a921651aa4489513a64b3a11d2a47098a3a561)
(k 9 16 0x135061d3118728e1d2485631472c6988afab2a698a18a04795a9eac62be32462ab2928648b902c29098aa693d04a95aa0ac60ca90eb78c3a9a989fa04e90e1dc47987254b2935057c57c9132ebd9695645ac5854d28e9098a0ab13a4a95909d09358465cb5855853b4ec392a909928e9a60f22da5582e55b28e518509310b7adaba92f15b2de4c4bf274cb0324b4b16908979da2d20996449792159409d13264a42629fa2de4bc31429c4ea5eb18608c50b79464eab29282e58f2de2f6ac832a308b92752f0152ca92a2943d0f214a15e32a4e98a64a422de0651915cd472ac132629251e4a3474d109d0a10f253416b2acb0a9a5489d25428c51cb596f13a284914742e65182b4950ad28c910c7ade56c9e8c696b4bcac93a9a823ca115b2b23c88e9222f6634b7828d1d26a9793a2bcc53844f4b789e8498992fd8f28e08b0d6c78a3ab20791f53d2445745bc1921e5a351d1d14d58d2105f49907d13664a4223a25e23a5852115925e9a99229a2f2242254ac9428e89d9594d5911842fc2f643ca10f2ac8b59634bd1108907923c58c5650f5f53d2744bc7496d0ad142b485093d43c14a979fa27a578ac8ac8fd4f49d3c429a5f84c93d0d2324748896545c83f5951724c84e8b957db50b597d4f45f4b2a423e874d8f0d3a422fd5f06559163d5b535630791922d65bcaf97e1692453d08f15f2d63e84e8ad864abe5ad87524324b495f1692d62d64995b61d4d0af89d2d2bda8e90a3a2be2f6a38136b19bf2b668d5f28e1364d56f1e42f6df96f10f69c8f16f5ac284244ab13acbab269897869c5caba13257d3d0a14bd630ab28e27a21e4786f69c12a9e8b4a4a4d55f5642d69a85f47d4f53b304d5))
(br 174
(br 102
(k 8 12 0x3166544ea52ce85ddc11bf5a451a4ab7829c8d19f2bd771ab57d6909d4c416a275991928e85dd8b15e2eed5833e488fd5dd5b14e94a761590afb0eb4b1a0b492961d5f069abebd9361692c2b585658d2c65857f29c129284c956d4d0b7ab2684ac97ad09592766a8b59c2b485bc53b4656d290d51814a5af1711655a457c5ad6f5640d5634bfab218d57cada7694b3a2521a75c4b28ba9654a56f4c53d009f3055f5ecb589d84e8b509f5dd5f6ac6b17f31a5840d6c3aee538252bb9aa2ea34e47b8230e129355776755b5241695b4bba521cf66c23ac8ade2eabb8c574c4a4161484af5dcaf88e9295bdaf1590bd08f2345244496a2b23ca7a1920af142bd82843595ebb9aa1752eee78bd87e9692f6bb95e2eeb792a2f65d4b09773152967547)
(br 105
(k 8 13 0x16aa089c8c95344754710f14116f51cfd0614c596d5bd410b7a3aa39492d48702c66a9296759f5dc21c69cbb9424c56f5042be56cd5524354af93713121e4ea9a5f84c8bd0a097a17a2e5710d526a6255f67c08f2d499172ca830ef7b2a5c467cd585eadeafac62c65bcdf8b79cf17aa3ada02f5bf61d6b1951296fd6f4c53d0ca8635ab142af82b4d53d42be56cb59aa5851d5242ca4c857d633553d18d2c258c58cd39a318b6fd5f2b6a6815eca9aa1792fa69d7b2be8ea8e9082e46a8bba6e0a693d67c2e50f58c275a357dd305358b14d27abd89357dbf12901aac5a52ce8cfa4a4880bd67d9d57ccd817ad1b3a5fcb682f4bf275bf4f434e48a82b78b784c97529a0bf8af3547a9751e469cbaafae085bda35e57b51d59)
(k 9 17 0xb789d28e14218a284a35d41722855b2de5f81725a8a35bd3d0f524a2de5dc4944a89d94d314af062a4a4e97e1652442f4274b7b3a0bb95e58cbd04896f146cf97b21e4eb1692828d391492724e89c949304f51251e215e24451a722724a43c8c906f09ba4abb9462449d31559013ab1a9a51c51d1d3144a81e4ca97d56413aa3a3a7aa426885349d1820b6aeea089b8504a48d6bb9222be2642b65bda717a19558c995045dcbc95b08b0bb8d63cb5a5ad3b2d42be4745fd635249a93715b2f265415e43d292922f209e15c4d8732444a59567d770bcb3eafa764e97e1772fe4996f17b51c252a3894ade08d51cb78499792decf84a4bf6346d0bf8f22c64a4b597ebb95f2fe3cb3e4996f0a151c910bf8bf96b24d4d2de8793a18b26a5d49d2c622c5fcb79472bc2fe488b7a1e5ec793c42eecf8a4af611e06b62ccda52b781792eacdaf694a8e60ab2057aee33eaf9260bb975675292beb782bc4eb2a2f22f24e8ca95e8e827457b0a5e55951c142ac88e9632bc0a13251d0d1abeac93aa6851d7b2b62be655630b1b0e2c611a4e8c157d8d0caac6b08b489116a0fa5e450b0e32a57aeea4a420d49322be69d4958c1472bc9913a0d651cc49827a873d472d658c5a4c48c157d3b04895e2d260ab22d65bcca8a49a932ab18b5a76149654525632763eb5e32a276488b196b1632455906092a224f516b02bd4766c912c615e2746089156426422c4e9121822bc4e8f27a91e099292b196902bd475ed3b0bf922ac8facea7a6a85349d01b4c511a2f4af0c506b11e1e45088d35491064464b3e5bd3519d31231a9c9ea135135284710949352848b3549d5645a83c8910c88f22341f4479222b65193a09d1692724a83c96f0b24e47d6745c857cc39633543026bd875842c6cf8a39632bc6fd874dc5b4b1ade4782656f4c4b54f4e1)))
(br 156
(k 9 12 0x56432e5e8f50e93f541090afa69c5e8f518a78b1e32abfa9ab18316b6862d8707eba6b1926a68b294d2fac38beb5665d630c116ab6a7a19558c49462af6acabe2b22da5652105a99d2f53d0b52b29a85a81d5292ca6285c96158cfd0a6aea5642b22da94a42628908b294d4dc16d484ba98a94b3a057d6d2ee94a42bc9eaad8275970c52c21755e462a52ad9962b6ad95f25e126468f156d9f5b49d8af96317f56d5914d2ca7685955b0b198a15eb2a9a7e8358c528d5b2824bc332ce8c50bf97773d8b56456ca085786d14618b2f4c15656515b0a3152978368a35654d3d40cfb1658ac60af3140d62ee3695e0d621cc12f467c5f57b27427457cbd91e31597146aca4a688579630b114e2bc790378a74bc9d0b18a32542b65a92f5b4ed029ca95342bc2b621ecc93a2bd6d564f505aafe14eb983a57d2c21724bcac93aaf82b25e59f2845b448b322d42d56156d350950af95b2c64e8b92d22a456ca33d42fa67c5858757c3029b96156cb54f4e1)
(br 144
(k 9 17 0x5f4b089d34467416ac395f584cd16b1632d62b658cb59322ad870d5af60a1634caac62c65a4c689d67c5f4c28654a17042b4508b513abcb0eaf9aa1870b165d6b0b51a63555f08716323c57cb58d6d78b5a6216a3041e478969344474ba98d2fa6aaf27a85f5610439925a56526215f0bba523556906a8cd5ecb4ab2be8654ac9aaba819a468b55bc6ac1a6335b92bebd96f2eabeaca7a80af6fd995ec2e4b79750b09a64c85842c251ade68956dc82ac6a88f34c66af65d45e56f5645d4614ba9795bd6169c0cd1722d4649755bd650668ce97918a324d15bd616542ea5846716109d344564cd5bd5f4754716931a2da1aab4b0e3023163148e9915ec18d34d8b19a274b6b0eaf8314584cd61c4e831418a7889d6558f0b098a0fd18a68819cf111e284cd6558758c34e594334b4b7ec3ad653861d8b0c3b7eb583c43158d2ca6983158d2ca68830a62cc79422b58d16b142698be8cab1a4e8af3556324c23abd81aae0b3eba86a869cbeb82b1b1e0a35843344a44a4a335262ada58d8756c4742b2b9b2a0c28a13545ccc297514634c6698aac9315ec354b99595a44743c4648b29a666b02a3a9a0bb98134c66aca16f16f5f42be2845589d3557568c17531a5789d35458cd319acaab218d2fa6a8b299a2f658daf5253702058f2be5bd6512a2940c3912b2ac22a452816119c8f57c23d712c43a4a49690c3aca58d61534182b6a524684a4f53c41d2b88be847ae258823d6115a8e96a12a1d4254162b18ea6685f5491528e85c9ea11e136b19612622c64c4b102643c91ebe9611728e96a698989962d60baafa634c4b5eaf95b16509d19a2e55f65416b2fc4a8b48face869ca493218d2eacb9af1b12eadaabe187524b4a9a4785f4990ba98d65c2d44db6aaf94d3a5630559220b531ac49322fa1612d57b2c65a54917230a584ba97d0991565359d1e51d3553d)
(br 180
(br 158
(k 9 18 0x16a5e81acbd304564a689495b29a29ad1af617515ab294d24a2d48112911a348b795b16a5d415b195b116a494ba94d1ac5397a24a3d45a85a92229a0b18b24687949431e57c8d0f27a84ecf52c65345189d922328b55ecb133417d1e4b53840cd1825e9ea17a2bd3716a35661c57d9758c2d6488fd0590bd1c2b18c7ada5a8fa30e51c276adb1e5bc2f4f566c51c7ea9a6a80448912d48f2f478ac6095305590448bd2d42244a9827a85f48f1e2564b084387a8b55f45ecf112247af62446715e5bcc3a6e584b105848d23d1d0a7028c8d16a5885a9612248f2f45349296517d2e22f4a6ac617524a5348f2c28e9592046acad9471252caac856ca391a0478b228c8d0f2589ea9499a0c157ca684482d49b03e92256abe5356304f31e1828785f47d17d334458c1122cf8498254cd122358c697b1f4af4ec0f24886642258763c4ec5eac65aa3a1221472bccd1372c660ab26a8234d509b91e1361872deb091e3c96a70b3a0c15645ec3d47eade2f54703c9631725a9c22d6372384948bf8af31e5bda32eaa396333531163026c8d0a32f4cd5940c7ae2a0ac62e26682c256caf916d58be96158c58d87384b50ac92233467cc297b31263c6b4a083849317adc98f58cb5354e9)
(k 9 14 0x2ea5bccd0b699a67c33a66ab29d8588a9162285ab15a33ab69951955d4cd51c524b782f57517d2ea1775d529335474c42fa5d55915a2c4518ba96aa0867ccd1bb32a18ab68bf8f52f25b57551c5f419a34d7d2f42fe5d4b699a9496f4c41d217d51d7534c6587a9a212a5b45b52f355413f4354538539633342de344cb97a0d1376cb857ccab7eb799a9b81e2c79970b54bc63c62c4799517a688d567d632de56541494334b79590b50cd16f2d46ab1e324629795841625a85ace119abe82d6358934bc57c4799a6a84bcb52be61d615242f42f4a917528e5a863cbf2b26a85a9c2a0856c5857f2be6a8cf86354935415b63caf8c56756131666a768e851c5895e1460a11ac749aa6fca39161252c4748afab26982f27a8c524c2c692b2251c3152f11d5d4749520698af15229d8b2c2b19730c596134d1d05e96d34d293f45ec136cf97b17b61d5f061d7f316c6857962b585fcc388f58478862dbf4a4a70d1afe1a618f674d19752bd7b033a6295ebd98f6dd473354d))
(k 9 16 0xb12eea483122e4f54f55f16d17132ace869ccd0cd1e2ceab24c417e5d56d2b2a0ade2b64dc3b418d354cd47549061c6d3c43446a8b09923a4fd043c9d18d584cd17d2c27e86697531a7894e1613347e8f156d4d0664d31c24c8604cd5641873359718d2ea6a82d4d529a78a920b55c4c0819d971713c415f1dc3796a6aa9229a5845c48e9652ea668c6975355970ba96a43c935248f6bc1fab89810b886a932d89870b11322955f6646342de6550f334654f15641aa5a80ea384d52d42ea6a8f26683625a9aa78a92ce8549991725bd3104d99a5d423ca50b28a50e1604cd24432a5c59f30e0ccb4e63c8f1952ca43ab62ca18d61c789755c55f2d4604162afae2534b09fa74a7a052ade65d9f04387517a6985099616b32ee094932a2f4d52d44bc122132664a496d2d4d54f44f4b690f16a7a83323449314e9793d2ea929e2033240962578a9344494b28142439922545eaea2fc9e9a60569751d44a82548f2d4d31527485e445845b224f41265aa5e4c8c9354fd50563))))))
(br 155
(br 151
(br 163
(k 6 10 0xbd85d5610ed65464b0e19535575302b28b9ab2908c38654eb5ecacaa214d6dc53427a524e1604594a6b2ac39770d094918a70ae60a69df28c454a68ad1c2dc9813ac455775ed69)
(k 9 15 0x2ea5e55967c2d2acaee5445a4e195103347914ab495162cbba9e0beb225e5a70634e519a5d54167c0e55f4bc98d69c1ca3354167c5c49a8a8b3a1cabe84c9754f47976431467c8f0e90a091a5dcab2d44e8394b48cd504a89772b5ad05d4d398b504a89ca334a558c3862a229ab4b163386dcc58ce29a5a4c099967d5f30e135047969136c59aa3381cc8f1162d216a30472ab21bb3e27a11631260a6ac3ac6060462b3e9cab21cab483958b0e119a604be8b130a4785a932634e5565631692a20c8aa2b287099f0bd29ae1ad2c5819ab2a4a2faa885f58b4d56353c7f6fc0b297561d511652ea90a9e2a229ee999f57c2a2151455692ea1755a59f1751652e2a8b9e14a544544d161d4f2bec58594b513a16a274274673544f43b4be93d2a42a28a92527a4e9a21ea11e588478a5634bb99a30e1fc5f8274668bd1323f88e0bca4a11a8ab4e33bce0cd1fc2faa895927a0cd5949a9510bea424949aab2c58ce1a232466b0edfac619a2c622a53458cf561c8f17e1ea534504604b1aa22ca545493347f0a499a3d43344947aa82b18cebd9262f65dc2eacf850af62d47097757cb081cacf97568c04c8e93958118a354314d167d732eeac8bb987051b165ccaf97b5341ca29ab9b3e0238bd10ecf8438508cedbb16a79772f69283a5732f661d3d5a468c2ca57c910fe09aae2595cf18f1650cd5c5cf1fc31ab282f5255a5b71652d2c3b16a789eaf6a8a160cd0eb5ecbbaca27273c4840ca9d29ea724859f5cd5903f8a55c4b28c916927a70aa216927223c182395392d23b97509c9ea24a4d5590baa725a53d21d9f0aca42121565a36dd5f1350910773ac3f8c38595cf30e70c671651fd8b5443d45c515021d873025a86544c8c561c8d192b2a423621896dccfa4a4546dcc38355214541fc438670876dd2562d6953d97))
(br 211
(br 51
(k 9 14 0xeb534b08adb9e0a798b2b26aaea908394e7ab20dfab2d1973386af85d55956d39090868d4f3168a8b998b534316a7a4adb85d4acab612522ab8b1631624a5d4494a6b16758494eb242acae6e7aa217103fb16285732b6e7aba15d2a2a68a89d24f4161545152ba49430a5e4caa9aa38bab2e758909750cd24234c5182850b28e3caba56cf512512128e358bf4ed7b04e97e334ba8b0a4219a2424e9aa2a4608a519aba9da2ea2ea5f45ec644c68fa489aa9e89c8a892127af3ac2444545395f458488ae22a20d54e4aeab6c4a2a2421594849ea727a82945898d3341ac161654cd1510cd504e92b2f39262ba5f49e959159665bf04f571312a882e25d5bb5ec11a668f1635410cd13aacb2e92ac606691562d7b1815cc3ad610464a4a9a5d58b0d551cb9aba222534b085e561149302a6abaa784840d522c529d22fa9095d19a8a8f51d34f49358c454a695d09e9aa3128aac629a48428c909754e4f556d87)
(br 63
(k 9 12 0x929a61635d4e5181534a893d4544f47a8d31731815ec5f563395390b197b34c53c2b2c087958ce5494991112ea24a272728759630eb49575242bc85744e466997505633ecad0a8866aea7685d45299a9e85499a4e5630a5544564295512724aa4a0792a45a8b897d2c56334c528a699a8a89c8ad97314aa885457d17d2ea2955909514aa0ac6729d2031529574a897553404aabaa693927445418b25462a2a3caa27082b25cd5139e26d731292f2bd9cd1291324aabaa685ecb98bba52ae83a6cfae6ac87a9592f2ada727294617919aaeb3e544471f60628f2a88628fb3342ba545732b67294603ab3e4f467cbdafa4e8acaa22ba18ab997b177159314bcab672a720bdaba544cd1592ea15d67d732f672a4a17b0295713357545404a8b95ccbbab272a720eb5cc32a7593b5ed513a47b14d2760668b54f5751512928a84e8b50f51da2f4d31411412ba2badfafa72a721514542753d444564748c097133416a2f2cfab21625e4ba997504e54956328e07a8f2518b195d2d44f4a893a242698ba93924a58c1415f4e9272ad9ca2a251cad8a895b09e95a28d613a458cb095d494cd5ec8f)
(k 8 14 0x5a8c088b1ec56cb995929e518ee2fc0ee2c656c1d207958cd52d45d4a91dc4324c0f2b186085a95a16a2b4e909d15a39ab62ba8590e0baa9aad82ea29a5d59d18a7a83c8d15655b4e44a44a5772f65cc770ba9aabb9261732ea7aab637856ce521d3917b19d56cb9a9aae9462be1392ea3bab63d85f56308889c9c20f26a8ba99a22a49435492aba3d4b51a6b18a6af64984f4e51ea5d40e12c57b5750b06255d2ea2ea9eac65655b23d9f03a4771151aa11c27a5a8d51dc668864985f4a88ad4e4534c109e96a888ad8b18b19d69e94d3a4870a79aa0d6354234e52b6a693d15d2727a82427a8be9513855b28e23851cada7a139574e5050a727a90e0f54e4a882ee9cab61294e4c0aba728a789c85d577574f53547728c2a2be84e4584d34847589e96a3349316327219ab08141574cd62ccfa9abd85d4f551c2725751513d19aa085853d5f55b23d87)))
(br 221
(br 51
(k 8 15 0xe916929a5d424ab48cbaea6045a5b73a45d41476cd4d2ea74b0e39e42c27d970caacac786558f6dcc39cf1b730e73d975d4e918f1b730e79d692ba6fd4d1693ae2ea605cf1951d75c432e29a58b1eb495d70d2562d4f19504854f5d4e91594e40c0afa74ac2534e7b1e0a36545d4534ba9d2a7b0ead8c78b48aeb9ece8a894d05d4e951d8f3ac75c8598f070aa2cbb1615129ac7b02bd8366929392eacb83053522a0b11ac5a4265211d24987487aab22c58b1651652b258b2e9c832a5a58b24d256fd63)
(k 9 17 0x5d43a4b49751fc24ab4b6e2eacf89c8e90628a13545d5112bc05e8baa525c5255a433a92a72ac8674e50cea52345391825d55d67d770495772bc5459701fce93ac2ea2bd692babba8ebd84e8e919a1522842a450b3e1b8628728c54445685485454d3341e44e48d394e91fc3344449c8fa1ea3345a466921354a10d52722422c477314af56c1cf58424acfab22c24e44e59f24a2c2e7ababb8ae8272dfa92c3829ab495163c5ddcf0dfaba01ad4d31a72b7eb4b3e2eac381770ac7f30e2f85a4a88fe61d9717718717d0b21d4f62c1fc5dc6a8ee2ee0feb2819a3fae25955165c27a534e114d3d50b1751692ca5d4c79cf5341495d5652babba8ebd8384a8a9a5dc4f51114d1775646689c89d2d21e4a8987384354ac85a99a19a544e10be9321aa394791c25dc7919a2343786e4a8bb97e35b3a1590dc0af1ec5d45d54d1ac3708ab2a534948ee6a86048aa9a4e4e128406a8de35b0e15119a358fe1754e42ea9caee33eac86e14d53cac8a69ca2ba61ca89c23b98a1775d4728668a79773947f0628dec38a898719a11a1e4e521c302708cfab21b9d2ad94658c75c5459715d1692ba7aa161ca0b537e9c9514f4ae8625391d28a85a59f56415163dcf15e2bacfa76ad8a693b2b2a3856d870be935312c385d4c2ab6312cbb3e438444ba97d67c2e25f59f21def0c3a6a2ba07f2ac5e856d873165aaca5f41852faac98967c4f5871bc564b29892c5390b11595941fccf856d7d61d3d445bf58c8f))
(br 231
(k 9 17 0xba8f250865521314d50794444e47d82ea909aa334a117b29e5bcb99593a4671a303f9d2c08395392ba5d46ccaf5dc27ac795d1773024845dcc7ba670d5b0c7ac20af2451168d6f0888cd0baa8e1ca5d5773a47f0e51aa3346295e0e91e45098f14d1d25d54719d7b1ac17b0e118a9c9751fc57ab637e5dc90ab229a2e65ec4a42bcc5142bba72aeb3e18b5bc2f6ad9260c09c2adb1e0d65ec1755758b2f6498252ba9aa4455b5dc1595dcb09aa44454456d5d2f6a6a8e0c0aa2708575255dc13d2a28a9d22e62a2bd98f535471fc2eabb863d7305eaeabb8fe18753cbb9292b22a270ab62a22e65ece515d0e55458751c6f0adaea5745ec3164e8728d1224252728d51e45f5bc5d42b66fd4d1732f692aba0e55346a87498954490b0e378a892905dd294949d0bd93a3165ecb9aba09d1e5513845945d54d1290acb7e51cbda9aae8cb8929110e91323c54d605513947f09c14d51cae942302564e914712529aa895d1511512caa39612bac0af6074b2ea78df997564c7ab60a8af65d4930e163ca68574a68e95cc2222b292aa25756f6fd8b19ca30a68b29ea858334baae2cb827a8892508892562ca354419a9daba0ba8eb3a4ba9215445d4889255658b09daa25857b3361383ac9daa224aae83a488b16ac8aeeb81d2c58749253ac0af1e478a7a9daa2c7ade2725742f667c51a9a8a8ae9810b09893029e98d2bab7a7633e5bcdfab2ad833ead8de0caa7a2caadb0e2b2cb89086a4dc995494c6ab2c5822213ab2cfb7eb1829abda7a322a895d16f3d41af3363b5615bcbd95129a0cdb5eb797b5753b05d59b5bd5951c8f)
(k 9 13 0xe124a2222a292ab2b786b4bb8cd1773557522204399ab485d5b72e25bd514954f0b4aee3025d4bba8e584a8af610b5ecac826a5859516126a7089aab2a8ade032a709775bd614554766c1a170ccfa9e5644f48a86693d5d4e911544430253d155844f4ac8ac8ac8e1674f54e55b0baabe56c624ba8c497565d631b309db2e63dff5ec5ec6242b233525222c5ac63f82c2bdb1e58c1252c2ebaf6316b1abe57885822a5d4564b89894959721c1992baaca4a2bac4b7eb182ea759d22ea1a63955d5342b2b1827ab18d324c5650b5752557d9f1212c616a4a49093a22a2b2698b19593343369d963355610c118122a58d611156842c25a89e99a394eb3a44f4df84eaa20e160458d514551106bccfa8204396ac589a8b167d5958c3124a59f0c4a7a3353b19f19f1ca2c59d19f1d62c467c5a9cad18cfaeaacaba0a13acacaa292ade0ba926ae85dd472821953ad5117932e6aaea4445d45e5292a2929615656f1752a25c46fd5d0de9755759f0ba9512b27491115d2a292ade29e2baacaeec58385510b10de32e5bcc79ea5dd65085b3e51cb7aba2eeb0af604d57553d9709caeaca9ea564302a892163c29e6557565db718f0c7b3a7aaf65dc4a4d08e90bba2a888604bbb366bd615bd5b28de3)))))
(br 163
(br 165
(k 9 15 0x1fa908e51750a530a2deba9fa2ba72a5209d0e54a59d04f9b361ce94f4045a5272a220ad95f17f5a4e54a54d02f48f2d4c28b49ca9e9c227a1655bc4f5292fa7e85fcc38bd8bf9873f55b0d18cd5fd694a54d25e7a8788978d52ba908bc97503f99a1ca888729870ceafe669fa0a15fc27c5d4bfb3a669aaaea5215b3f4ba8979751793f5650fd30aaea82bb8394324d5072b32336b0b0e5bd510ab1d65d47e84e9755ec66cdc9755bc33ab49870ceb4607e98a54b0eb081c368d7f5a428ce0952bea9a8a8888ce98754415ed1afe5e5691fa3365ec5798728c674bfac21aa5fcf15351918905ed4d6fcb7ad29e8b792f2221895bcfd18747c0af384649aace8bb8f12ea1e2c385d59b346b7af2a0ada05f43345ea522ad692de65aea1292e2b48a88bf85e8bfa52668d35a57d05a4c397a5c57d06ed972f2bd97f034c7291ec385189913a2a5b156d292deba9fa0d2b02bd83caea2eacc8684c3aea78836274aeabe85f58f066a527e85d4bd1cd5c4709d2b4a7a0e52f49781696fce52ac3856f4445f430e21cb114a2f45e4684875bc78b7230eb89fab68c387eaf22ea31428ce50c899a0f272b5a1cac4af61872feb6818a668d33f4908bfaeaadafa0c514a395870c95ec17b6c43367e97b61d751ea1d52f2519caad9e2a6a623725e45d4bd17525e1992acb7a22b682da62af61815fc1ca94834266ca30cdb5abf9aa37e6dce53c57b5e40ceb7a6a8c51cabf89887898a0478ce948af2fa728608cd15e6aaf618a2d26aa42d1a9a05e4eb2d265aea2ea182b4a9a0bdaeaa085ed7d4852f3d44bc2de5c56d444615610b8afa614e916117b2d25fd7d53515129051a52252bf9aa19630a5e57b17d1aa1c139e18a39466af6cd83056968d295fd4d05fcbda527285e5293551157559)
(br 168
(br 189
(k 9 13 0x9880f2bca22ac9210788ee26ce905654d1d2be88e95909f1bcd506693a3a4484454ba8e53a4b906f0cd1d24d9aad38ce0e92ac1d27e9115bc3a4f10ce8e919c484ac95e6a84e96d19a19a27466a3a4c5213f419c6087f0cd13d4d0488ee1aa3387f3a5a71951e207f2ac3047287f534b6959354788e973c6f14d19a4c4262788d55b40e91aadfa9a4455968c3c4334fd222dcb763d86fcc793629adc8644b6afaa6b7e1911d2ceaded199707e97533453435472af2b7a22ac81428e9313f4a6a42be98529a1fc4544549b13cba9873a5a71750aca9a5d59113114d13a335596144645d41e2d1a9aacadae78b69bf0af19a4c453488ab229a3a5ef68c16d334729fa0578c53356d0b699a78a9adc87e8e90c8a3a5645b46f35478b9edd91e2422b24c4394629e2a68564e54443a45ccb69fa535cf06fddb3eec3829a6aa3a384acb6e1563c42b2a69a2385b90b98c8ab25b4d51912da78b9e378908ac93a2223a56f0c49d2444ba9722f213a534baab22ba6451d3549b28c564192c38a70ceb683f425428cd1474ab66415227460ada17523a5345087923ccd0db9910c5292b695672afa1ca274a69912f22825e46485e5a7386ba85198a5256d06f16d27466a3a6a8322a6a621aa5a51d3c52f)
(k 9 17 0x17d5845c48887d9795849797570c26228c6703f85857519dbb1751752c24747f4bdc316d0e92dab0b4ed586243543551d2ca15d69cc95852105b4fd5d45b511175175645cf0e92ea2eac88baada4d81921d6dcaea6451d1d21b95d474a2a0e9325215859b0babee1fa32d4f3220fd5d43023a5756440e5196dcaea3727eada2c8195354a33ec628dca223a43ecba8e945435418a3a5a719664a42b0b560e90325954752158416d335ad0275a747469d4f484fd68d6f16d0b6b4e438e10508c52e47888f0ba9a753c08e90e5c8c95d56d3f4043ba6b69a935eb7a221975f43f4f14bdb905d497b2a604b6afa02e4a35d56d3551f1211d223a1653127e91d28df70344fb0a319a7d8c56d4cebee16518f655816bd1d0ce969475154bc2ba2ea63cfb0fd3a54f0b297d6e4709a70fb1921e4688cb1facaa3a18a19a3ed8f5b5bb5845342dab0b7619508719a7e91e1d616f1e2dc96121ccb0fbada4c416d23adc9617dd6f0a69d6e7946ba81e2ca9d62ca535313a458453403cbee62ac2caa3a0fd654d394d4c52166c11d5b4315614bc0d508f5b54d6ec53ce95a411e5c5bb34e262594a69d219a594bc88e86498ab6a5e7e832c334e953c53531485a361c1fa3a5a71591751fa1814548e8654ba95a7eac2d380cd69d75474cb6ac0ca9fa6695916108eb0e5bcfd29a90b4e08eaca3948732da357c2c235429a649753f4cd0c4956535211d214d3ad591111c23b45848898f13a5356d1192ea175274a6b2214290a3a1d25355928c187454eb0eb0a4aea5187e99ab68a6828d4d644324172324fd355750669fa34618ab09aa90a3a14d3ac53521565a708a9d63f429a14243aea14d284ce99ab6828d91050946335750c88c52ac50a428e8ba9791695355932d73))
(br 180
(br 151
(k 8 12 0x6a8e114d2c23fafe65c2c2bb9976dc29a16a70a925b4ca88eb324d870aee6a87e8a091d2f4a69e218a116ea88e862a9a1522f5156a427c29c439f627a7499ab0b0e0385973668eb3211d3ecbcac2b983c4fd22a1fa5f48e88f0bb99a27a32e8e96a394f1066a3a4f56121c5644c48a8989814f57d23a1312b29e8c3a3a788302c3a3ab097a27a1950f260561474e16ac3848e8524e51fa5d48a91d2ac668a48c50ba96d2f4cd08f07d8c533ab6956061c8f6ed6d534e55f414d6dd590a6b0e3056d0b538406f5d5b71b52fa3328eb0e17d534334e119c9b1495dcd50e523a0cd5d4608e56e427aac866a3a589773c57b)
(br 101
(k 9 15 0xe517932a438b093d38419a7e858afe5852966c0cd2b25b57f4a416d674fd2c243b460fd1ca33487664be9292c21d8c78584a35fc8f0708cb9750e51ea5d57f4a42e49490eef819dbb1752c2252bf946478fe1291c221cb095f0708628a54a4a35fc8f2bc1fa4f589045b12589772c21625dc5fc589772f4b08b09c22ee5849e9214a4a31150a10949625dd9d3f4455112c243aded585f5650d52520af18290b127e8558d52528883845ea2a2f28eac21774c42c235455a3abc8af843956a786ccddb1e56c948efb360b0bba625bb5dd955d457c3c46052917958573535b71a929a3341166accdaea19aa68478458de35668c8777cf119d090916c48cd66427ace9895bc23c708d186693d4746cd3175c1c20babbeb69815359b10b6aca35fc050956448474491421d2be91e378558558e119a4782acf13325848917c11ac494d2c20ec10c584244b11465e8e123c6716115629a3845588f6a4384bb8b1332df8748709622ad7d1dc1df23aba94d3c416a1d28ab5216a66ac20aa1e4578675f4876ed87)
(br 221
(k 9 14 0xb0975019cd5534315612ea578b68e12521ca2eab68fe1c24a4bc866858adaae95e0bea627483947f14d2c2354af335a35fc1c21296c53119953d7f0ba8e92c43f99565d5b0a099a395753c46a96115e3720b13f44c4a79953a47f03148f1e23f87e9612bd8f56c1753f45f4949ca3f86d4ba9aa4a419a6298f0cd47d612bd770b09c24a43544f4e91dc3543344ecd52c27d8284cd4c43f447a765653d1c2454e919c1d2728748fd1ca9d82f4949fa668fe0cd27a7e9110ac98a6a8315611aa06b354e12e24a5c31c12b20cd3f5310669fa9d91e57afed58478354773041c25c829adfb466a8534e51aa334baa52338564b689495a7284f4f12ee29a2b25dce55f4e91292ee888fe1ca19a2dabe8bc8c896294a9a16d2625dd7d0b10c5334bb9e20b12ee668e54a4fd029a55ab2384a119a2fa4a577354af5ec1ca14d7bda314d25258af616110e5e831e7eac25f53b09893b3f52956c2bc668f111558422a7482f4cd1ca156909313f57d0fd4a5770cd96131ead82ea534c78def2af616525207297a2ad412524c57d3f40ee5f4d52c28aaee5184a4a6af668cb08588749792eab0b1e33b6e06094e5893d09f0ac7486a85886a4be9bf3ed3d0d52821aa3d5291c20e62bc278d19610dd4d18f21ccd5b43a410e669fa9885782f4a69fa6689e92119a6aa3a478a68a693d3440d6c794d18a5f5612eeb68535614742acbb9611dcd517717516d44494894a9a14d654b6b7e2f8a796d5f4e505346b2bc39853470a3a1291656d23c3f423e3986b534a7023c948aa7e8ba9823945854d21ccd28c0cd5b468cca9e20f52eab6a525854d0e51422da17a9891d2c21f64c4f10a11754c4caa52669fa29e4c432a504f12c2668e13a40da98f2ca5f4d999aa692968c5b43a54f584d519d87)
(k 9 16 0xceab28882f4d513d385a90949ca3547099731e252252444e51aa385ab0d10fd4a470b364580bd5d51d094aea7e9aa5084746aade4a40a12f4439e210e285295d432a63d870fd23a12a23cbd13d38494b5608e96d252c397777c4f48eadecdac26688e9311d24a4129574d55649e82527e8d53349eb4a1314ec335291aa7a8608d51fa3a4c92c28c9492623a4ac8b0a7a0e94f58f023c789753f46a99a33a9eb4a1fa2763851d3246b0584cd1422625657d2f42c26a9c21773547e87e8e29494629a3a467474a7a1a6384535bd1714c45c5812da478948d50cd1aaba93d1d22c44d9fa3466a96111d29ac88cea7a29a74bce338d6b7a6693d0e519aba8409a60f1394ba9460a68bd5d4b1444262788bd14d2622ac949715d49e9fa29e17d3f49ea62748fe1ca4548e8a69463541ca355790e529a3554f5d49e8584948f15343c4b08b6a52534fd1aa6695ee186985a8ac8f134c9487a94d19a3466a9293048f0b89fa0cca3a5649d9b57946b4d0b466a8ac8cd3425d52919c129394a3062ab25d51113d22a534e91fc5d4ac8354ccab21aa4c53d68c5b47e93d0669751caa69e21bf19aa686693b3f5292c4af5ec047b6656a9a252888474d529a518608fd088ac25f4a69a62fa7285351d2526aaea0d9a9e5f54d262748534748d50d5385a913122d3d0359825845683986b27c15e29cbd1c23549485edbf027c7366dc3534a31c33464d9aa584749310e92c2859290e19fa7a8b9878874ac24a5b334634604d9aaf39f767474b86a68ce23a4c43462eacd894b66b68b08f14754d17d2522523c54d1aa7a91e66b0e0b29ca3f5310584d5644aca3a06a9a23d4d2b3a3a53d0b695d3341a5334fd1aa9e868cd5565295bd7f))))
(br 144
(br 151
(k 7 9 0x5c5ab1612cabb8674bcab2b98659771772b20a1172cab9e33ae66aaea17d156cc85f4a69a23345e4ba93a5d4e78cd6546554d355595ec1815345346aa2a5f45aaf20d15ccc519a23d1d5843f4558cd0559816e57d0cd0669d2c08559a223d61066b2a534d559587)
(k 9 15 0xbe85bcb51aa9e9150314f53c4284b90788a12c46493a4a45bcbe9293b432c518949951292bc564a35dc27451ab2db94f30e19632a519362ca565777942b253c0ea5cd591bda715d2b2ca82eeaeab294b9e6a89e8ed3a5751710d31755c55b13127632aafa7a3022ac53d6f19517b4ecd517d19527628cd517d61c5dc9dadece832c6a96a29e1565bccb324beaeab282e4654c96a49486a84ecc0af661c28cbaaee94b3a1560a3264d50a10995e4629e216f354c08cb4a5890d4ab609d91e28dcf0b92521425e4519aa33af61752c4d1ade1621aa7a86a5852f28e86a8b93025e54f61da7574fd16f30e5d4ac8d19870c919a19a519755dcfd0156265a75bcbaa3a2de9d959354066da73553b3465656f04c9961322acd561c2fa5bcb918732c5d4b79aa38666c4e98930a6aade1a2c0a76d791e1623b40b969cd31968e85958717d1876751d13b2ee28c5caba6aaf219a07b32575064aee192b7aba11e325870474af1a628c750a323a5648b057aee08f2bc5749d5bd3b3545d4b798703c9324a48b18711e4a4cd32cc508a8f222a608648b28fd53cbe97761c6a41927e8ad53cbeaea095175324fd0d330e5d4ed22ac09d2b08d3863db72cade8b081e2669423a57331ee78362cd8d8ae6db8518564d55ccc7b9eba84ed9b5745d4518ba94a276564c5074959334ba8ac856d3169cd35f45652919130a312ce9651a31a323c1bc34da331559015edd8d313ac49492b250823c9d1460b25798a6751d3557b0b299a22ad38d516518a354cb11d23c0d491a1e46aac23c51d26238669c5d5bb53ca3078a3a4c53d1af33a57cb297303addf66c69d735859561d4d))
(br 174
(br 186
(k 9 14 0x222a78c09912f28eb8619abb8792523044a4bb9e26a8cd0a498976cdd96a27a4444a45b48e9aa51b8629a6a51d0b95b5a73a60d52645c8c970c34e12a6a8f1625bb05e5a71796ec64ada949fac383f432472a223f8b091f0fd1d64a5d72bc1ca4447f1291a9252324fd0e4b2a5c4b55fdcf0f1302292624bc91e70c0b0916d3996758949793761723946a8cd69c34c34d1d1ca3344a45c9795b48f0b932cfd61db32de0791e26584a4bb93a6a869d4935223c624a09496b4b50d522219a0bd252b694f354a370c252518cb1911a92f4be971252bf95f08eac223a58977252b7b622221723c4b0929302659d60b123e5dc99050a3a648c493d2e41ec5197f0c3b0230a5fd773ac0f2d28a10b113e648bb90eb6a527eb5634e23ae783620a3334fd4a5cf5dc3f45188892914d252ff96170c70caf19529a0628a1335774a4acb9ebf86a8668275293125e4d528c2c228d7f39ee189496134e32c252588bcac2bf9d61892f26a8bc9e223a654b91cf2ee949fac385dcac8a373c624644bca3a352b695904c9fa75b4e0d48b10871625086499a7eada5645dcb09d694adecd82bcb11a709b0ac942e791e5dcd317d1fa73cb6977394050b3a949fa6683ecbc99d69c252d3b0e5dc2ee655891a75642da94b3a11e19a564673edcf3557b)
(k 8 12 0x8a8759872f63c472a9a0e569ca693b2f6888285cf2f211d3548aac20d52c2c397b0384ca93a8eade888354e78e570c2fa394788d570d5b11d302bda9a518146bba5264416a8e91e314949962925046485dca34a4d55842eeb096d69464a5216a1e27aa322822fe5dd713c4255614646543156d0cb30e10e5197f5dd296ecfd16117b524585191954a54d33434673c8a828c57b3694af62de57ce78bd0bd454b50728f522a6443946694615e26c734c8b9e28cd55ed4d0d5afe1d6094962758b566c5e5a35bc3548a88a9423947d86945a99135472af2bda22ac83d5890e7af661cb78b79164ed110c08604f55fc2de9db127e8c093b4442de9dac2d782d55918115922c0b53557b0b51aab7a768882de3553b3024c86953b4a4fd1870c4a76b7ac2ce8bd9871fa0d561d613ed3d))
(k 8 12 0x609111d2ac8ac813a285111d2ac956cc94d01d2314e54bd591812da0fb18a72ab2a6afa2925b4304d28142caafe3149d564b28c48a4ada13a34c60852946aca9a6a833268946354314605610870b69912846293a888e95642dac484c9891d215f654eb0c79893551d068952b6ac21d23ed594f56f0584a69aaca85bd955b42754929a3a57f32e63d4f0b929a2f474874afa292534650992da6aae221ca699a328ab1492de50946d8821ca92fa2faa68e927a7e8668b90658cd5645853d29253479032a4e996ac94d284eb0cc9a6334564bbafa2da5dc34a5f595564d55ed75))))))
(br 83
(br 102
(k 9 17 0xc11461463f428c6b62c28c3d92f1872de3c8e13142b2225a70b48a0b565bd3b146bb92f3ec5dcd38a328211d2823ca5e8f858d0f25e0c147c2352f5842ea27a4ed255656f037eddad2a694125e0c1524a0851a3e169242a49bf4bd6b29625e15128297828d1d1196454d47c6a4b490e63d4d27a4bca0ac617a384a092f52d610585694f4a59415bd8716b0a4ad69785d5511fa13b564a894b4956f65c8f0c916b2ea29e47c53db7296ac8a7a32518648ba9491924f56b0a522a192baa9a60823cbaab252458c17523ac5ab25259719c53c2d6a894b65c455771fc4845449eb320c914290a92c3a5e29653417aa593b56423a9e94b5bc2964eca68c962c5dcfb585252742ea9e8a51632b21492b2a5890ac67a82b4519695451d4bc0a5504a893d1a48c825e1ed71504c93f419923464a821512c697a3a29e58c15a1ecc92d2a08469691629eae29280a48d6b1afed3864969087192b1b0e31a2422b2c5b9e17f304908fd58c58c63c6fd7f18d18d62cc79755ad696dc2b45a4fd146c3a9e15958c5d4a88528c55a4a4b0e97a9a7881ed772fe2921315358732e2ba564a4aee0acaba2d2575875351f5ac0c5ab292b2e14d0c52ea59451ac2c3a3e2fe5d428c15eae97516930266cc5ab2bfa4abba961614f42ea5949d977091058aea438c95055d0c3851b165dd6552cfd15d1971596753d2822b218b5659704e97528d7752d255bd29)
(br 112
(k 8 11 0x13a30e6dca594f28c52c23aae84e9695341f6a8a7a4a8a7987062d8f5f41e44784e8a365d5929aa593d455110d3ad647c455970519ea09d5ad155dc5a4b18b49612c6bf97f146b696931ecb98709915a2da3d82756d28d7752c9ea7218a0f28a84883ca2ab082548a8e622a4f4b92a429abd89a94d2c2a587a8a6a2a4d43a852d87292509614e44742965ac7f62c474b68c6ac65eda711509a8c51e4509460b196b6558b0cab165248e8c55849161d512752f)
(br 104
(br 98
(k 7 11 0x518fd0a31223c4b48495774e4b7ab203d9925a56f16153c524aca722c661d4d48414d7f2b261ca68e61ac3d94f2c6564a6afe1ecc38de07b53d8f0be9291cc4a45e84c8e6252359460af4e47e8b696f4947b5dd4b02a23785249caee3593a2783c4a315214929abe88e96d5449d61d2f)
(k 9 15 0x5645041fad1a7ab785643c4673052f08896b4f4a59390b18f15442fab196d52d2f61c24aac8b196b544564be96552c2b2a5a5e16552ca08b19591630c12a25a478a4a3f5cd0a5a4a3f4f54f56f65c2c6a894b1492b252d7f04453d58d870ae951182d394b1290b19324a430478ab2d3a7ab780fd504f124428c4eb0e97817f2ad7d0fd24ab78bfa52a593b0578a34e47ea82525770b1ab22b20a55453d5bc09e48a5e03f5414f5630b1a7ab7852ca316d2752f61c58ca58bd878ac62b2b58ae1511ea9e94b5bc97b2e47b3a0c13b41cc3a8a694b25e329fa0674bc6094a29a14a5c4a6a9618753458ccb84cb0ea8a5e8a853cb794612929a3382343309d1cca352c29419c5dcb79464eab21632a21512964eb2e33a5e928ac92f14b0e6125564570a0ab252d6f25ecb83d54928258c5ad6f29a2921daa88908b91da17f3054d282b194b4bd8723c2c25c4534a0ac60cea694158ca895d73d4f092ac64ec28d4f43c0b5a2a6094158cb49612ca7e82b2bf8a352d2553c5ad6f6dc1fa4e4a8a825345aca68b2a72908595d737e5354b165055aca7e85b539165484f50a7a42146a8a3a09d1e5154bd8714b0aeb9e61cb7ad614b5f49294609d61d2f5dc6b62c29448423c52982245650a094f122be89794d65423c4bc478eab29fa25e53425ea8921294575654742ba2ca575774e4a6813290a96504a69fa18228c33829a549fa3041e4a361d2f0504fd65cc387eade53458ca5828c4ea96c3a5e479ea2925342d21463caa24e461d4d4bc2322f56514a44425ec38a55c4a6a968aaf20b495161d4d2720f52fa7eac623aac96f07a946564b188a828d4d3d423c535810a69712ca478a362cfd61d4b0bb8a313c244b487e8f54e4a0949058c5caa24e8a3475874bd1f))
(k 9 16 0xc5a4a0b13c44ecb93f54f1150bb8be92521ea094d58c2faa692553d750bd94f0b943c9909293a3d4c15641595dd390b925260a422c61594ec4947aa82b783c48aa9a4941e22e4b10f11322e5213f54f19da70ac98a16f21e3c8a7b2e92829abc8baa3ec08a795d1752963c54d14d0ed26a535632969c8f2568274549da45465cc54441352e2a794d5d43024e843cb48f27aab21252acb894d302156cba962764c53d3045bc23e69d635342e42e42d29d94d1e258b2226a5357553c172bca6a4f4c797758cae84c49aafa3249295617713a1f84f86f2ee60ae22c65842ad875354b3f57f09eaba54417d2fe584c12de2e53d58c18a2e4fd2dea585d5630a0ab2b7b4e0aca72bd87e9250aeb1818a88ab252d6f65c8f03147aa9290815aa4a425657729e0fd2c461c8715923c9eb2e2b24f4564609a730e47ade139484222ac860969222a4aee12131a0a69413f492b4ec59c758c1216dcfd5a54f1590f55dc34e4c8ab090b6ea6a9e4f5bf0f526a1faa093d5bc6b5acd3))))
(br 187
(br 67
(br 101
(k 8 12 0x16b4d5790ba9ab4d4e90fd1ea2ea3f55d4c42d67a8cd2c22ea16a5a89d394b08f14d5630ad8cd23eb583b57d1e215b67d295d4b0aba1d2585155242ea928fd1252bc1565bc948fe728564baade16b3d40a15b56f2b67e95e19a4c48f9caae82fa5596a3342de5a9e216f494768cd0a10e92ac5c96a3c85a8cd2bc0bc9222656f0ec2b65a85c8749563f93672ac6a08b08cc81cabe9565847f15eb193523428ced13a284394ba8769352ad7d1751d22756105089d4d4f152417d6ec23edd95e6accbac624a5f45e89d31adb8928a11253a48fb3eac828c5a9612e44e83959f4a40991fce52525844e8aeada7202d4a167c2742acd79751f47f65c3765d47eafa2725d4394609fa948274ba8fd5f4948aead86bcbca824c49285d5af56c2d2988b2a522624d4c89972daba92566c5b48a86c4b4a529297507f3f43eebc87e9754c45301e27e9754c45328dab5bd4b)
(k 9 15 0x1d23354901cabcb3e3faba15d2c2d5a9e13919a2ea335611422babe8e631adb87e9750ae9ca274578728f22853967d5b05581e4d15e4988a119a08a93a889c2be8668495592ca5d5971392ea17a7eab694a962722ea888669d20d10b96a44eab6302345494542645c8ad3d40f10cd1e468ac6a093929e9285bc19acfa52484fd058b3e92aba9d8142d5a4a5d4728cf975575410e952404eb56279a25d415b0ad1e5291e22ad9f0575292eaad9591fce54e47b69c039982252baa96252252ba8af504fd16f0af5a41e362d6f52d2508aa2205a972d585c8a156d393841756543523c8fd69c15d1e5a94a5390cbab256d6f0d68fd74cb485a49361cb795b09d1d23c44d4749412e5ab53c092912b789b0bd4b39415b126a09fa1fa2827291544411f6a55b4e4282b7893494d128c26aba9690f51da2ea7e871d954d492ade1652624949a8909a733eaeade2ca5bc1721ca94b3eaeab69d8734b69750ed2eadb9870bab0ed38508bab6e26a574bab3e9496156c6dc3a472b3e0b6a2a4d4e12849283451f1a687ab29c866478ac6074a5216d2bacf9729cab61ea384ba8be9ca3a51f0ed062d6526ac88dc9295d4fd1751462b2728d14941ca594ba9fa6345f4b297531af1892ad274adea08344708a128c45467ce51e2384ad1750bf2527291544466832e55aea3944e53522a748559290c3afa0e55752956c3523359f0e543cb4a3e2522750b305495ac5041412b56112526a78b561ab3c54b1691654e4a79750398ba9563354158c3c54b1fc3042a45aac262c1ea3b5492c63350b09d0b4aea584b18a593a6689c9152d2334e116305587eb16b4a9e728fedb83944eb323c46897d0c2b56a589c8cd2ea1723c563296a08728296559ca5a4ba8cd5f42f27a9e2a4b3e1ca07498b5847899a909350d11ca0d15f45d4ed484b4a920559cab496350462d4b61d2f))
(br 157
(k 7 10 0xa12ba6aa42578ae95b1d27289c95d0ae96a6a86a874a4ab18d31820ae9ca354c11eda712529267c1d267d351fa4956309a9d22fc67c728b531a9a8fd2c55b4e57f0a495b15b5759f0d315e5f8a487e94958c32ea4a72748594ae8b795e15d56cb79826a8d34856b)
(br 160
(k 8 12 0x25eb69292d65d432cb592f5f4e51fa2e29286347e839469b2e55b7216f5d49785d4cb1a67eae20b795b394a30b4a4a2ea394fd32d2952c3a46a86a8e91965a81c2cfab652d790fd1da4947105b55956c0fe55a967aa7214632c2ea72a5216d5d4a59fa2de2523548f96f67cbaad6ae86a9250708ab67c78d6f5ac2b47e826455a962c47d0e54c42fa494b517d39417d1fc3aae9ade4d9fa749961ca03f45298d644e52ac7f0d52c23945f4528fd1fdab4bd63)
(br 164
(k 9 18 0x72b3234c2d4518c112218228cbab2e6a89a9e20d55746594b4a43d42a415e1e4d51c251b760f25d472a5e1465d42d45183f9972ad990a911a2b4f12c24a4cb17c4e432c609da4544e4749ca1151ca3056b0912c65b4ae96a5a4a58af5fc2ac70ad610b2fcad946cc82fcb51821cc61cae946d39aa17f354749e22fe5940af244609aa2d672aba0d55ad214a5bf1390558b565c529aa3c4485291291394d435457c4bcbf9563859925269d8d2345841ca658c13c4948315391755a428ccea966aada2723c432d292c20bfabe384d3b5a34e3856b0f11469482bc7917e52c31521234242b583c8a3242948fa6aaba05acab664b0a7217516a6aa4276b520a345430e5d4a35744542f248476946242979aacc8574d53c4091354af0d526a608574909aa51a52508b5835460aba2f60f22a4518c12ac2f25a8c1355390d3484ba9da18a3045a85ad952be385394d432c978ba85ad79484d53d45d41115e52952c2ea658d51794455d0d510b2ad393957d)
(k 9 14 0x2c22ea69cb08b49e23f8354518e65786587e92169c1aa909354bd870d5855a6a8a9310b49751426aa42db8ae82ea65ae27e8708ba9711c26596b4d56f1652da6644957d0d31fc2fe3f92f146cb8b28788489211251b57d564564b29b75f4cc8af0fe9283fb2e5bcab6e41973565f5754d46ad250db8af332df857b56bf92f57c0e96acf102c67ea620793f53532d6f5c42b65780bcb7eddafa359970fd56c2b25955b2ba6a9460af179304d50aeb7656cd59cabf82b6578ae2ea175755af0bc9756745f5b124acd8674fd2ea2f292b56b799694a961754d465c0395bb5b4b1b7e55b7235665d5f5f42dafb97f02dafbb66cfb2e1325b476b56cc81aa92ad219d6ed651652eacb9ab4a45d4af8e102fd6d3b470b4e175654af8e11750a32fc519751d450b3e0a35d45d450a42c3b4e6a8146cc851b4e6a8b13c434c658355a72be265a91c2b083f5852ca15aba8b580ba9ead3b3e519aa32d6d1c294ab626a15f4557d0cfabe17d67d9734e1ea94ada32e34e6a929039a6e4ab3d435472b4e4a59f5b56b0ab02c451afa949ca32e3143156d3552500b56ad7f57c7919f19f69d6b05ecaf0c1146cf9aa0a3314e54a55d56539)))))
(br 195
(br 67
(br 151
(k 9 14 0x5f4f526a4741a20b9344648a12651d5441723c44e9a29e82c49a97534e5c8689e20b538468ac2a78729610afb1670a9609d3843f4d11711355242846495f5443854b0a59692a2708a5951344ab62c2daa594f090a922925a45255f2964799abe88e8d129e1495a4a094b2a2669e2cb8a88a8b2e23a26a3943351d5443d48ea7ad589c86ad1d1ea9084d5ab1a2d59d31ab3351d1caa88334729e22754d62c3943227e8b56bce38b297d11529ad3b760e51422c878b22335d358c6ec60468b560ad3349d07a9153444d4a89ca5ca9e0c59213d5491311db23cc5aa2b59260304519562758b53462c3525f4ed04593a728b2ad2a481cac58cd2fa9888aada0a32ac3c8c909d38466a3aa8ad616a0e55b5390c5a7218233472ad2a68394a6b1635626ac59d61222a47e8b90ba9f62e49d1a33351d5455f0649fa1fa3051504eb122e51d19a394234156fd9cb62c11a654eb066a2ab4ac2a6ac62da2ac5c476d5f2ca2da595b362c1ea688cd0ad1a3376478545630b971d8b3957d0ed0468b958cb6a2ab0a968f8242558b4ac23c54d0769351caa8ad61e23b49a87498b3225b4e51651694f431648a6aa88be8cd31a48431672ad2a6ac61955341caa68f54e4055b96b1b3a9eabe072a6a4889896a6345345aad21da1ca28d355443b52153d0b)
(br 181
(k 8 13 0x11d23a454c28e52c4748cfa6aa48b691d08f76d3d0949355b48e8b485b5cb58494b3a0b9454e956c1691cac58e953416acea7a8581da60aca1ca30262c729462ea324749fa9a81ea7eb163a41fa6455d4c4b1a820cb3027a91d1d21ca654ba93519b38eae89aaa2989634f56f0fd26a18b3f4b09635040d14e4ed19a3949a84a4b499a3954d42d0f05b55b4e436ab689ca6a4748aa921495f4948518e53b54d022ce54e41b432c509fa05791eb4a1ea68ae8504f5344a885352917272946c884e4a685cada524654a68a68fd4a531395750fd08e965584ba894982a48b796150414923247afa1fa28c2d23f4a8a3a22ab1b76b08aea52a699a1522d41829a8558b4ac2a694958c1da395492825342f4668e5545313a51f)
(k 9 12 0xb0b960fd3164454b1752ca4d4194e55456f0e92ea1ea9485458926a5056f56c594a587e8594e53a58916f16562c3f4cd5d41f63a4ba9da3f49aac2a7809cb8633abead91f11f2ac2be5453d14b0e94f44f4af27ae0b52284a8946c49fa16552c9ea22282296988af94115f6256d04086493aa89d60a16ac54466b96a7aeab78b186ad751215354f0a08a894b4d49e9fa15f2e2a58758a08bd26a7eaa2baade789961fa5c4be9fa11ea6aba0fd29a75aca316385610a69755f4454a8946a494d334baa3ab081fa98bae94ab60cd584534adafa32d630b091e2c28fa1e1a21691f656a9a1155a44d48a9227481655846b70c32e78869972356b094d62cfd15115124c5455b29663c2c21d84d4e92c285bae518b08b0aba54438651ab665a9edd84f4fd2222c2858a68b08fd1315355d1312daa88688e14e55b0fd0e5625111fa5d4396be96a312ae8e11d2888fd0656255108f1d2b0a7a1d6574b096305aaea4f5111633a41a92daffaba2ea655511d358cfd5056f0352334fb3f40bd3ad953a53d05e8ed58c4a4f50930478fd5b55b34c56c11e9e95b2d45b49e97d3f4e511507dada9e88a9d270a721913a4e5b2248561744635ad62c48465490b1613a3c56374c2c27e92156c3224a4cd1d25d51f10f31632a90a16a6abe04c4795d4cb0a09da748ae8ae872aea768baa3a455110f109d0e528c2e42e56f32d313f418b4556116156c2f28792142d4d53da7)))
(br 151
(k 9 14 0x14d1fa0f14d4b50b0a6a60853c8b04d49358cf113523ab09d60a7ae27895f05596a2a451a16658b194f0a354454422a5484596a55b3229e28c4790b0b51152a51f584e10a0a9e216a884f55f08fabe5a8b693d2922a25b50b2ad9914d0913d4b1916524519621632d4750b196a49852ca8932146a68d616d52c295630234a9116b18a342cab13d28227a3c853c9aa1655972be8b4833a4ca6a30aa68a69350a698d3a4569168589e845a9a5049358cf13944d49e91d03f55f4d4b4890a9a0b49215349ea16b187e98d2427a86acb1aa25849e94d4748b1211ea0a6b96b6a9629ab985a5ab53ca309e94158ca88544a6a162a25a4b194d53c8b14614d29455885946b69ca13952ca0822cbca7232457d4b5242e44e48f96152c1d54158c2be5ac126af96b32ab4a928e8b29692c22be265791652c26346ad7922c7d8a49412842c64990b5f54f2d4272af94b179192cb8a885cd752be5254d47c2beb689aaf226a4e51f58c32eaf853450a72b689e94d58cf509aabe2ca4d5972fa5354f304d5)
(br 175
(k 8 14 0xd52d47891e16d66413d0cc8b2a2e1ab642c1a93d4b1a7a52d6f17910b23ea69390789295349c834d4d1964e5752c458c18d3c4beac6a694f3a42fae583f4c6b7ed981695f5cb58c22a5a4d54759d2da9e84542f26a8e94d4ae8fd53c2c29c8f52f26a8c91ef2fa5848f6ac5345e4d532e1fa6351f72d6d0d514a3f41faa68ab47d632f6a5afe3020f518a90a52394708d55b4caab61d21ea47432cb1163302748da0d5252698e515211e32cb11633a4fd0b0b2a3ed215341ca9c8cb0c0a722c68a9d211e2c65ec930b0a3a3d55b48549058c7a9aa395390be9ea1391aae59d31fa5bd636742deb194d1ca272709f633a5fcb89d29eb4e1d216d56d390b09623a456d2153456c58ce91972b6585215241637ccedb2e56c2c671c65d9f7cce1b3a32e5bc3846abe67d85f5f32de72ce94f56b)
(k 9 15 0x2fa5242faa68a68c4a92dd91e7489481e55d23a5b4d517f131047a9a7e8b569c69c35a7556d23aa694969cd528d75069ce523c51962ad829a9ca520caa9a57539057a72b691d2a26a89497d0af09c9c32a2b686a5392827a9466aaea13529a15e8aa7216d524a68aea5215d4a4b9394b10a8ac61ca989d2b58354558eb8eb2c62fa574558b295d4a40e51aaaeaf256cb1a9adf91edd8396b68eb27c25298bae2520ab4e4a495d252be8575290549fa3ac51afaa6b7ebfa9626a2a256d3d04ca6a1aa38474a7abf8b59412962a252ceb15107cc74ac69eafedf87e27a4d42e2a899616d52cadafe09eb968e8a8a62b593e0fd5d432d211d223a4c4ae890aa22d65c5631513ad3d0a327a1892d4324fd0a33ad750749620e526478a7ab188e96d07ea7ab1aa2a0b4eb78b78ab09ab563d49094b156518748a3156dd83a48b2e228c5596f5fc15b70ca3376028d0b70c55bdebf8de2422ac48474996121354264a69462ac10c518ab32dbb05a4d50d528d750ab2e2a587e93529a2fa5bca6a2a74afe4f8474beaa25743a423aba8fd48571074ac20d55d4908e962456d7d5243a42f2ba8e9545410749213545183c4b11d528c90ab614608b3552142d4d69d4f))))
(br 151
(k 8 12 0x8ead209e9e2b49210dc9a14e42e45d44e53d26a78b66cfab224a0e55a4c6a722d2a48474ab1253c44958b0ab71460aa20c589e9e2d48a14e423ab4866423e72afab68c59793d5395259f5ac1ea27ab48ca850ab29c8788b9545ab0398d195670d510a8afa5a43d4f1525b70ab13a2c47a872a6a4545896a3d4b48e526a18b3947a872a6a9ca92058afa2ac5cad216d1a35657d1c29ca7acfabe0e51691fc57c4949aae25e4f16ac2a2b58a8afa2e423ab49513c417562d210b2b161b962d6b5446558b494ba8e5072b165583951523a5cad23fb6e17162c508baa421fa1d28a8c5a4ab4b3ea783f6b695967c1252f2af8888e55b4ba83959f2ad8b05248d274a082ac3cb16688346478ab57c2a58b3957d16907a9253349a8479caaf9e22181e2668a89693858b1fd4b)
(br 143
(k 6 9 0xa58595292fad598b57cb19734e41592e5632e6191544a4ad63f84d4b69754e42ea8a85f56d4e5490c5a92b194b67c3942ea564cb0a31fab5a6a1651967ea965056f)
(br 167
(k 9 14 0x1512420b126ac59721255a45a47eaa27885d49097224a4d4f158c62d4b02857d0f142d7570c2fa2c67498b49458c55a222c62d258ca58ac93a9285ca2233bce18b6ace18665b335670ccb1c32c6f18a59631510e14547e8e54442d2a59630f13a5250ab31631658c658ab0ed1ea262c7b86b8aeadd82da7e925544b1b4e5ac7f0518889423ed512962b231a3f490ad6c58508911466ec484baad62d6be84d5bb1bb3f4888589355ad8b2e44d41eabc9963a44d4fd0e9316929e21562ea3f49289d136c583c4e932cf181e2a8a6a2d27e8ea9512a29a8cd22a74862cbd0b91e2ca9faba9110a30a89632d2559d292b76156156372c58f15443f4928f15a418d2ad517145a48d5ac7f6dc169296c594622a2ea6257924a5f44549297d3a4cb03c54124a4d5630c587492515cf1156b4ad6cf8136ba92572c1754c4fd222495e307eb122824d57524a0fd624655755e419a2d5251653942d4fd0ba8913122d5cb4d4e932c5446347e8669420be9e27e9d2a08394fd22298b4e0cd1d29087e8cd16a3d40fd6e4c6bc6c587e8f55e45947e97534274a820fd75ce58788e50518e53a4fd1a45e49d4d45949a82ea589a6334fd22226a3f4ba9a13a5315ad6f)
(br 183
(k 9 14 0xba9cb32aad9410fd24a4d43c817942a88668504e544407766d294954b0fd0c49fa44492a7609d9593a472ab24a4c4a4aaf87e8caa225d4928b8a4a5d4eb1fad1aa219a0e53f4790669fa3a4b556d3d1751752a2888728b52a2928698cd0728cd5d43a58958cfd5043f40fd6e5512ea594ada7a16d62caca8251bc6074975654eb0fd312b184eab226a57c948a89632be4a5890eb252ba8baa2217566c68c1ca5a5796ad5f4954b1110b12c692865489132ba96957cbe9633025645659515b2c609d265cd1d647b3a1712ea5942c45aabeb19590ac9462c6589d674a7a163296565250fd1e22d423c749cac4863d635d54132c1ca7e8909590fd1d2a8a76132564948b198132a4a4888afa4ad78b18eb0992527e8384d1aa288816aacac65452523c2a27ea621750ab544c0b625642d458d8d65458c5f4d18f1545d50bab2a564a89d674a7a2ea2ea475110b6b469289d96d2ea7e83b41fc5a996ba8ba8e54446c4142e99796352505e4748a119a6582191ef18634588761d51796946d26c23c4374cfd58d4169c0e563490ab233e4ec7493111d5a4252f58909716bc2c6f1969346478b19d2af82c6b88d48cd3a498b1aaca7a13d23a3d492ab2072acad898d0e51714f4fd2ea1b9594d28928b52cac697578c69df358d410a09315948a93d0c134423abc8608729fa595310caa62e3b461c20913a4e51922741d2648e53f5355456b)
(k 8 13 0x11527a17158d750949892a29e9fa1632a29ea4a2964f492852d6d14b0b5485810f1956b1a7209d2c40e52e4508b515c8b1592d258d9d2ea16274a7a52409d2ad99125050b46baa5216a5d452ce55f53913d9f1392ea23a508e909d1630ed0b0b113e1723c84e8cd284570232c62161d91e3399618b76c0ba93a9aaa21422ea634e92f25f5391151692c474935525b717d23a2529e8a48c6a7ab18b48b4afa4a4e0aea09e5f41565645889e68826a5f4b5664e11291562d2548b50ac95623cbc97d68c316ac9752fa9a8218fd04e8f623c4f2c4e54e59f5ac4f41635c53d3f43b4ac8c097d6e44849e8698a16ad8d08a93d2d4928c0979394b14e40e53f5512c652458c485754f45d41425b4beb1a5d4494bc962d58494b10a11a6c696379c5b47297570d3919da7))))))))))))
(vacT 97))))
(vacT 119)))))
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
(vacF 99)
(brp 91
(vacF 91)
(brp 97
(vacF 97)
(brp 105
(vacF 105)
(brp 101
(up
(br 163
(br 117
(k 8 13 0xae90eb78294792822d44a47d262284fd23a1595bc234509728a85c8282469722829484e94f1ec60c6f19c2845bcf10b0929234788ce11a5dca086e2152903aaea2d4628853c46f28c11a5c89d1290f53c41f05c8ba8c12a27886e2756f27c26254454472a82b782d468ab21062de50af24e82a24c9592d28e93d1510cea09e20e55e4c196f13aba8852ee3955d0b6a7e395414a4872f429e2b8b092922c4fc2da45aea4c4a68a6829abc96254a52574f5029eba96d5bc32aba858ada78a825342ea43858ad20c15d45885b4b122d5d1751755b5414a40a165462aba0c1916628a153d213f42eaa886293a30e5e4908b515e04590abc822d790ae916ba8fa2d4b117513a1415a48515d2d4873c51d3245bc9e8348791d25bc1d28aac21892baa696f2c2438ae862ac20e94556f15c9d0aea9a29a72a5215927a574264ae9428a8344aea2a394572e4e1)
(br 167
(k 9 18 0x1c22c49092f01161f5212d2574d51833f4b12bc3547288a9621aa3b5215bc5341723f8ab0de5185b5510f1356b4a5e09915d2aca69aa3b5210dc2e44e94d017a4e9363186f28c1aaae82e49d454b105d4b495d2de534513552119c0b5574909da1727e8a6a2a14115d2ad99097b0e64d7d0fd2ea68d6f3947890e0d991629ac9aea1aa978755bb02d48b2c5b30474bd1c2354a32b20d14747e9751aa3065d4f52c5932deae872872ada1fa17528d1d1cac9aa20c9aea1a2ae88e95d2ca7e9aa16a76a4216a588a3326534d51723c4be86a8b90fd30e5d51d574b78728baa3a3f41465651d64d510ed1870ab594b78564ca94a3f5752ba6aa423e83959929a64cbe96f1a711d2b2c9aa23061ca3545897534edd858b661753f5932deae834e8e96f1fa6a8ed484a15e41c23f8af04595e6a8a696105589f18c6ec6f60c2bc52aea518156c387f5442e43f8ab5a52f19a2c22ac1927e8a55bc156534459aa578768fe055b0e6a8de9082ac529b25bc364579831faa88668589faae8384cd0cd2bc1563f86688b2bdb71595bd69064d6f27c3f8bf98f2de16f355832bd2115c1625f4c38558b10792fa6aaea8a8578a311511d66464c8e94d5f5591873565f52f5a413a52ade17511d60ca30364b4a3ac3a5ea886a8911ea2e4146182274ab61c3f56f2940a6af9831615444594d2bd211dcc502ea5e9fa1faa8a8253413a294fd0b50ab055aea156b2ade529da908564b909d2c413abe94d2ac5f4a894d3840a35457d0a316a668ba987534d5454e90baa3a23a648ed08e96f1ca5582f4fd23a5c82eeba9fa78ad21832ea8e85e8614ed5bcfd54531)
(br 187
(k 8 13 0x1eabe8728af0e515e66aca1fa3c56d5041ea5d57d0e50d8b3205cb72b79fa76ada9882d4e522a2ca454d95654b0f116f5941da66ac22f22821e28e9152d44546651d365594fc0b53547d0de27c0d55e462ac28e96a23a7e95e25250410e55b262525083c4b0baa27e2c2c3b268e946014264d832aca31628eaea0d51ca948f552c0f32bcd50b78ba9412bcd523a51813a694b9664b79b2ac8588bd18a3845085b43cc5eb0a6757513f15eb0a824643b42bc3fb6216d5bc18a768fe2bc17a3b57521cfd4a4cd57415657894a0e1aa7e8384d544423a2c270a7e222585871bc2bcb79192922fa0d560c60c979752ac43b325851d05297207f2f4f10fd23a5f4ab4c4b50a105e8af19d354cd3f461c5d53f4745e4f505bd6d2ba708be96f2f4e5504504384ac9aa5bc3d466a522ba2825f4f55e44551f34569)
(br 77
(k 9 15 0x10e1a7504574b4a52ba92f29a0f216a16a5ea322824a47d03b44eb0e5bd7d141292534ae9aa07ea82528d54a4a1674574768ae9695051f0a5aba294046946335295349e9ca0b096f5a4d11911624f55d4541aa4a4a12f233660c8f04e9da2142f2519aa0a360c9e9ca1a28ab620c194b574d527a08f3451514929a4f45bd5d28272ad2b69c212f6544bd6d0909aa4a5b315f0d52fa60d5d12119ab496f02d29eb0e52d7d2525bd8112f0beb0e73d830a0afa2d54b2deb691e0b51fa3653d25e2d22826a9293344a4768d54842d25248f121274b78a68fd2d294b023e9ea11527a5c89e85aa2acc82d4e92f2b088a8e95bc1423a4ab15d0d522a274bd1ca282354cd11509d3846a95e5184785055d06aaba9e9152bc7a96aea820c624ceadad185bd3d0e54a4162334af2de4791f34433660d3f06ccaf5fd930c98a171d6f5745bd415a416f2eace9793d45bc0d15fd5d16f23d9d05797d2deae9422ba5bd79355215641fa9f8292c197f2f25a8a3574a88ac95d11e16abca421833260d91723388761d5d06cab230e60d5d2be9f85188f88f1732da50972a8b4e15f2d2146ae9621834fcaf82cad21935fcaf983574b505a91e0872d51f2e44fcb484e8ba96a3f4572bcb10af4842748718707d5cd2f0bc86e2745a4ba95d2bd832ad991212d21aa34476aa21753f4bf8b69694bd8718702bd5d71d830478c61fa43946c9afa0ba90aa895d0b15a45a876cd9b0e54461c768d1043b0e5ab261212d21db6bd9361d9d1870484b561ddb5e48f0d98e798760d5d2a20b528266ad28fac28e8c387291d1323b430e5296a2a20e561c5aad255b321652e2c397505ab2616ac3ad205b4ed2940fd3b56d1d4bab0ea882d4bd16d2b676a96be81755a5411daa5a525bd31)
(br 87
(k 9 13 0x544b4ae611d5a55f2960b49216dd792a22d2a081aa3842526a93ed58b6b9ee3abac182be264d527c2d2708c608b354669e6c38a0852d7f5741aaa58648990689166aaba5a8a886ed7f08e9621aa66b060bcb065888764d5d3f42c4354b096a3441aa584b508e9e6dd962acafeae8d164c1ca2d57915f3060c956470afeae8c7a82a5ad215d2d26a8668bc8bf8bfb9eae9aaac82be534b11326aa3a4c52115c42c504ae8be88b2822d4b114a7987e96916930e908588ae8ae9fa1493ccb533451ada296264571e65a82d55f0c9aba2d57f5a490ab22ba1ecb482beae96915c3d96228d1d35409d16221483344458574a0a9610e4f45892211651b6203c8ae1622946322c0f2669a2b49c2478183474ac96217f564791466a81e2574a30c79460ae58ad26a8519ca1692a2c19faa08564e522a3546044fcc08a32ea8e9316c42baac98723a909322b208f2c423c418bc88f1dd593549896a1ca1aa0d51b48f5b42c4b48b6a96484f50c9946146c185aa7a1732fa5e5512fe306ae85888761d2147457460cb994603cb3a444588fa47d69023cd560c474a6ae65fd21564d12ac2520589a33555d1694f5591590d54f4949eace8b68589a31ca1215fd15564a1090aba628335411fa98821cf315d354a089e868ada7086693d3362523464790e282a59ea16a2653180d6f)
(k 9 14 0xc7a963d89f22c52c7f3262ca5ccc995d0b998322c63c8f19dcf03ccb096a25ebcad207a91d5d52111d1a2b494b2adb7074979484b4866ada2da1ea534322ba96d2f28eaba2623d5693c42ba708b48ab2ba8e82d5694c5990d7b021fa09f3351f2425e51d58587076aa216ab49610ed1213265a4ae96228264c60d5d69c670708564b4a7a7ab3a0ed282668ae9c2508e90b69893b45a5414c56f1ab18568c1423a4ab5cc674b687e9423a56f4fc27ab48689412ba2823f5295d49794d05e8ed58494b3a2823b51f5b4cd1872acb094d5448a95d14b2ba4fc4fca5b02d88454a095d334296be929395693843946089d1e22d29482ea9fabe15d2be5b57d1e2c391e0c397552cb4a822d2949215e4f50aeb4e1af5ccc78fe2a2584cb9af0cec98ba8a89425a4544b4af2db8c09792ea16a3c5734fc2ba175574a37540b9574b519a7e96905d57d179584ed19290b0e8ebb62b22d25953118308f262a58a58f52627e86895d2163b5210ad14a2e41412849899a588588ae23d6919c0b51eab49b75ccae9931fc3c4b09691693840ce789ea072b32b49654c5876cc87))))))
(br 131
(br 152
(k 8 13 0x2bd6d2b2575bf0fd1da1723c455aba1c2be8ed2da4d5996fc275ab5dc16a7685e4ed2822d57d356bb97f0728b52daa095169cb958c5a417e1c266aeeae9515ac7f0e199330e5fc61dc72bc5a44854d2b20f621d5d67c564192265510ed0d9644b6a825c84b89b05a92e648993c5630e10bfaba58ced0709ca2d4c38ed2a25587689916a1da5c876956be8648993c54b60c0e117acf8af0af17a17276b365955d04c8bd5e42acb50c4ae219b19f6fc3f5776e43125c8c960d6d3b54b010e26c5297ed38a33b4325655442ba0612fc1d4870b5ab258c7f2f4e50b68a5956729c20b557414b624b9394ed5056f)
(br 98
(k 6 12 0x1724bac613e5bc7289d0fe558a315e2d416f2f2ac95e92aee1c20992e49715eb1a960bd0bd252ad9593d457858c57a96564ae9c29c88e813e3356b15929692b0623a56435445b0e63d5b2bc56c4b8af58d4d)
(br 188
(k 9 15 0x242a582f421cbb9da72a821ca17e1e45a9da9c817ab69ca0d5395350cf96314b5dcad8394aeaeeb79aa57ab22ba2724e82bd4b29a6a8a08ae94d5640f235455aba5bc1564389c9411e56d52ce50acab61812b24e8e521c5782be61ce552db314b05cb32ae83b4bea969caee9a9c20baab66cc61caf0d52724a59f53422c58cb495d16a2e86d0ab2742d4ed5242ee5bd692720ba9e25887897d4bd6350424a2e8ed15d2e44e89287ea6ab78f317a4e8ab2d22425c8548fd2422d44eb9a0e51465585e8f3274835f42821fcbd1627881563b86f26c6fc575772bcd552c33e0d552d772c6c18bb86a8578a913a22d2967d5b058a82b780d513acd9ab52d6f20c13e25c5f2c62bc2824d54b5bc52c156a5ade58c7f0a59213544e4b488b4a4354f114b2ba5a4b19215f55b2b4470579872eaa68b295d2fa4a47896305f4aeb3e15eb1a426aa922de4e45dcb7ad21e217a5d46c8fd355635045049a9750e530e072a4a4d4c3aeeb789a9650a0afacf87f2de0fe5bcc1aeecc9562de26a56490afa4e86c8be93a2d2484af3542f45885f49d12222c5bcaf354f152c7d3d435409d5f55d2d258c16b2be2acb55a45dd5d061d5f6ccca8ad8ab2d616a2ad5f67c1165a8a158d213554926a33e5acbb82fc57aeeb1a8218756c61caf15f0d3b1ead90e2be0fe13a355834bd635451d)
(k 9 17 0x5dd83092aeeb79aa09b2c62bc43a7a364909aaa694b2c6788ae8c9121564ab25230e5ac505592c615f25d4b65c4f56f10c0f227a4e49d16a394ab09d2d22d4b115c564a694b2c63f84e81fcbd13e2c4f116f2ea9486c8a084e95e3c87e9691225885654b484d556cf516f15d4a44a4bd1293b415d244b4894959292588ad26c4f4a59490b5962ac9772a24f8535292921e4ca95e2d4d533428c948b78669aa13a9495a272588146ae93927452428c3ca6a4e45bd3d394ab384146a896902d5751b2a09492b20b165cadad215ea8815e2d5835ac17d524b556d213551d14129615e52cb19412a21872ee5796305dcd558c9b0af1871bcab524b782d6a494b27d9710c5bca58be82ea43a8252cb958c7f6bc242ae87286a8d38872ea768bd575410bd4e453422c5706aa9a9281daaea92bb99a1ca4d41565bcad9aa5785d52902bd833545eaba296535253355906a857a52a485dce55049c83946aafa30294a9a2fa5749c89c897aa2146aeb021ca28251894b1a5bd594d4e11510af5ac61cbf8af057a925359f56c1bc58c9095d25c12e1fd512e5a7021cb9274668a90b51692a230e15c5ac9d484d55241725a8a95057d474a1))))
(br 187
(br 59
(br 152
(k 6 10 0x192385632de5745b4ae9925f4b51fa16f2ac324f115d272709ea09d0e1664be8f1574b1a3a16f29e146ae9c27281723954167c64d830ab0fd1cab792907eada1720fe94abadf85fd5d2b6304b7afaa58a595b4e4ed)
(br 116
(k 6 10 0x6cd0b6347697d455694949a97534e2ea5a57d3543543f5410871922752526ab78be8fd03f4bea969aa9e0a7afa8a935564b912513a14b4d45a4a5a4a16aa09fa7584d49ca2a3b4e1)
(k 9 15 0x354799711254a54b27210ea49392962944393acc82c49b10eb18439ca2ba2d421d4b1251fa136294b52c42745a85749c9aa4c97e578a096d1da494cf88a93516a50492ab20af96a9a9291da22a3b51115f1da92a96b78575350c0929575490f11ca3f5410b116b28c60cc88c68b5565931612ba92a7ed38385350d506a96a36ada0a553c7a93a09d3545c8e11393d55d0cc9875249f84fca4b4e306ccb265842757d4745747293904e89c9827aa967680fe60cb7a967a89fa3a9295608a8da12552c9f93a6a8a09630ed1aa9fa3a12f324798b10ad15628c4e87e8a5ade3c8a335e9284fd5d2724c95e6a89c855982769ea13a1faa09d6162132578a916f28c559c2238a594104d992354296524d510e5783849d1412925a4af2c4571750429aab19490ac9922925745195935494a7ed38ac9910c192949476a96b7828cd502b87f52ca09ea27e8e84e8a49ca7095609aadea58162c8ac62dea585bc9c96252d5b5044742c652c7f306558c3b4ea4b5e16b326a79390575a742d8309295d4fc9a83c4548b51fab1a821b5474354f50f116a5a5835246454f2c41aa4a4b1a920e51e2b1a8222a304475110910f228cd54fd590b1a825249c8788ab08a9722ada915f15692a7e9783f8ab1252721aa948294768b9275990d51722ad630ed39426a4e49292914a6a8e52bc570af8ab4956f52d791f40c624a4e43848d15caf13916a4944d4929b25a4ab16f05a46c9aaaea7e56c2c2ae9695244e4a48eb055a920b914a858ed4d54f5d429e558e10b58fa2649283c97d1e25a54f3555928c1c22d55909295e9f828c70aba2645a8ed5242bc3c96f27e2ba4fd592d215ebaa9e588d597d2d22c25f4aca7258c5843b5a924a9fa5e09492525d830fe22a2d4769252521da2bc7f2ac17514a558b953c24a3c8b52bc758ae14f1da9a8a78eb4956f52cc5)))
(br 67
(br 85
(k 8 14 0x16907ea822ea1da74a92b181fa1e44eafa768af52c16a7289d02854b384a0ab252ca491d2d41393b54b23a0bea727091d5249d67c1da395791d24b829e768e11e407d5ad3929658c9d16b4e4b1ab253c7684e5592c653ce13941cab68594ed22a3f4b923a9f8fecb8292cc9293b43f4768c98e51da494590e51fa50af21692ead49934c417a5a8e50ed0ed4d47e94f22a4949713f28ce90b50b51e453ca593a1fa578e515d83015d474ba91567d6b0304bab3276ac6a4857a821c22c6769a31613f415968cb18d1ad6cc8f14753f47c2fa5a95d03e95e9294f1291da4753f0709ca2ea7a91d05a9d22629c97d2c276a9285828474b264c41d2a78b505656b454ba8fd464949254fc3f49284c44d5973f49297530ee9871d6d2ea61ca7b06a583b41dad3a7e5183a43a5751e4b515d16a3f4af0ba8a32e452cc1a62122214518564749295d47e9630cf9692e56b1fcbd159384e55056f)
(br 183
(k 8 12 0x65464cd5af23a4394325751fa1fab4a62072a22ac9350af1691d6565291e6928ac892a522d478b3a2e849470a6ad78fa2b22ea53d351592d25e9d62da6698729e929422ea0c4ae25b4be9da7ea62a585e56d2ba6344545d4668648e12855d4641925d4bc93a0e95a4bc902585250fd1791d2928669da2d20ed3a5612b21d6594ba962668ed1c21255b4c285faf25eabad182f2c6ab2b5a529f83acfd0b09465d4cd0c699a4947a8fd2042b4669e20ed3342625a8ad19a78ac60589027e8ba87e9025a8284fd0aea520b55d4b93b47099a3c47907a89296a2ea60c509fa648cd0b694247cf31c257869d791a73065c8baa5212928c136428b51222ea2045c8f128c750f10813ac610565251fad38f10a31422656b159252ba8fe5e8e139541)
(k 9 16 0x4c4ba95d0fd27e65c7f0fd14167c52ca08afa72c384e8e519a3f47f56c2b2b59750e14e4a0a3e0a361c3947f23e1496ec5258709c9e629658c9c9c23f8a4a3e4eafa1632d2c193f1752d20fd19aadac6076ab6504fd61c9f9d206689d524a0b0e0ed19acd8334ed22adda7e8fac20baab69c85251f072a921ea9cab6cf8ae857b3a1daba87f05f4ed394669750e53f55b52c3a4ba8d18fe0ed6a4524cd47d3f4a4664948f115d1fa5c8f14fca4b264943b42ea768afa4a948f1284644c29750a797a78876a5298858d4129e0ed4a478a7e748574a09c229676838479141394272ac879a964eafa32a2f4f109d1da1ca58cbd0e51da5c8a79630baa9258d9535e3e84c97516b29e29653cb95f452d2915929e78942cb9610a794b3b4708a094b1592964eafa2b21fa334e95842b253cae94b2f4f10ed0768e15e4668769d29fa52d58fe09293a588b4a9e0f509d474b114a0ba93abe9daa487887a95d4a4769614fd0b1152ba14a1e25a8b196922a5743f99f06689d58478b0e58a9205eaba72a822ea2daef99705a93a22a5cac2192788334ed1fa94a7e8f8762625049c8668e50cd5059f2d2192272504a59e6296272409da5a82c5393f43b47085d2223944e5951312ba32e4c47693552c395410ed1fa57c7284e8e5384caa725cafa14914158cae8bca96649e202bce5282cfaba0ed1fa5c8b14e41faa08e50e55749283355b0fe76a9694860cfd13a2d40e119a3b54958d1f175066a92505633a56115c1d2a7826a2ea729723f478a82b182e57903f4bab5661cb91e2988888e12d658478828ced4a5490334b91e23c85c9290b93b4709caa0aba1e22e42ea2ea519723c4a11593a4172e09790bca52142a08ae94f2c292b762ba2ba2f22d5592e5d31632da565971fc5743d5292c2858ba82f464a3a0ed17a66a5219a5caba22aac8385155851f4fda7)))
(k 9 17 0xa51720b918a6a85c94f2f40fd24a7a94f3540fd3d4d512513a5e8ed4a5830ed1fd4b1690a7ad252c9c97a2c276a5e26a4945049297a3547685858353ce902954b4a43c43d54b0eb14a7497a0569ea3a5833546f08e9292c29f835452af257476a921696acd9a9e1d211d5e4a7ab25747b05a9aa37a1629e094a1e5a4d52bc504a79721635049c8aea9e0aeb2aa78a09721aabe9292842fa3cc4c9724a5312fc14a728f322a306b182e4d50f53cd394bc5d45f494a621fa7584d54f2825c9d21e62944c8ed0af87995f2e4ed5f42e4528afafa02ead9abea79252944e4394991753ccb965c1f4748c50b90d93d59960cd505d4fd3242e4494f53543d4ed4a54b15c24a4e50b1e60a0a1ec18c52f209caba504b947cd5024a3f47d5e43b4a79253159704e492abe564b4afa15f2d27aa52bc8a784e57d3b49298acb8f209d3d45c89284957918a7ab324c41ca274f52629482b8c507a931674ba892aba3b59902e4d55745a4f5262948f2c1a960a79da4c48e8fe47c5650b28c3c423a4d86a8c91463eb32584664ac91d2920792e44e4f55e48f8b1a622f861ca787d6343d43154f5b45e89fa3ad482f2a595923a53d9723e14f2925aa16be85e4f513f475254bc366c68ed10b2eabe8a591517d5041ca5eab222aa79721da4d47ea62749560cb98318a9a87e97d4c4149354c51d28aa9e35660d410e90d52fc23a6a85d4b53b4378979970ed3a4ab505630c19562e42e41bcd517a03142f60cd515642d4f28c53c23a2645728429e5c9294c4bf57422a494e923a4bc5b42ad412c60558de51aba1aa0c51d23d9721468e8f5565830ac95d1565c855a3a3f8179354a3474475492525850b4fda7)))
(br 195
(br 59
(br 133
(k 8 15 0x25eb6abe282b18b1b661aa3947682d55d0b52c58309f34e474588ed0e521d752422da53476a5ea7821d5f366162b188e1ca27a27ab49412727a86c9692428e856cb79ea4742825452f58daf29e11d57cd9869d4158c574a693e5bc788ab10e15258aea0d38c2518b16444d478a5e4854f5e47d090a9a29a5d49095e0af156ae853492aba5189a925162ba8b1a5e10f5352153cc50b797d12e13c519560de28c4d4a897510a28cab3542faa693a1a709714a55a7a1514d476a9e5c89e8a9384e903149a93d2ac0b5504a8956978365412a2d3ac656cb78574b529a1723c4bea3a25e5f4f515116a484ed53d31)
(k 9 17 0x25e31815f3554f1d64f80f2bc8e927cf37ec1c24d8eb2c647807e45a9e090abe4d8c607a9aa4b80b55e4908e93549753c758de2be0c51d26a8ed53c21e484b12bc7593e02d55f474768e126c3842d4588e11bd6315e3ac8f16d0b50f15056305456d2ba75a7e0294c53546f0b11d24d8484749aa4ba9ed38318518de1da4f8be95d29aec98153c53d3f69c384758504b913a3c45741bca32426aa9ee184bcb521e1da908a32ac15eaf83551d1eacf9631d62384f87986306327d4f0af1d613e13e588a6a420c954452464a4297a9ee183845288b12ea7b4e23a2bc2d5630578c628d4f2acc512f21e1da29e29ea493abe8a88bea9643c474544ed0aeb4e27cc553cb91e29885248d2fa0c55943945aabe6a816a559aa0b5282be8a09daa797211527a4e9c20e158ca58ba96553d310c509d3244f9d67485ec18484a593629e5182794b29e558a593d13d3d42bce157c2bc18a3a44c59360c4c5cb53c3a4a59d64f8a78b10a79fa14b234a08811352964e9d6648282aea6213aa79da27a3a4e10e11a753c1da3948a8fd1b71835d4a553c758e13a41ca5585a9921ca70816560d9334ea794b3b5310bc875bc4e4c083ccaf13619f5e462b8669cf513d2a218a5e52147409f15e58cf53542c4379c28784f843ac6b785bcd589a96570cd3b9a0534ae93ee19aa664b79a72fa7a8d899f17529ae196f34eb684e83f5352825c8f116f0af1165883789f28c909aa3e8ae8c496137627d4b09f484b78a30a69aa29a90b8616225c354a369cc50fd2ea0589893b57d2743cc574be97569c27c544be97569c7d1a713e629723c53153d5b))
(br 67
(br 133
(k 8 13 0x19a2bc2a24845aac6312242ba87292116ad3a9eb789c9351d21355441d298a9eb785458d1464854d1634f4e92320c2ad69895f4e57d27423a4d54f2a257c4f43b55129ebe876ac225e2724f55f13d2ca9f874931544b4a5e5d54f09aa3e53c74ac2e18b088e879544135284988964849769c4d45049aac61215d4d396153d6f2e416f544ae8fa3445a8262519322d49d053cf52c6a08519695342ea5c9691328e96f1842824f4a794d0fa669627880e5544a092516ab1a5e2622c6a0ade1391d29e82f45292e3462d92115ea6abe27a2ea8ea7e1464844bc2d5830aeaead99215e42c49092f2ea988545351512be5d4ed169494e953cab)
(k 9 15 0xe50ed3849283f5352ba27e2ba5c4392baadaa7b4e5c8b68a485a95d1515b4a0972a7afa3c45745257d1e2ce85e8b48e52ac3949d0e5192788a894127e0e528c444913b4648f10f27e92153cb90bd0b1a3a558f111c3949289a89f85d49aadaa7b4e5c83f45a8e553c4945aabebe8f12857908a8af93f3ad810ab2beb184d4a69211615d4a489a94d3c4650888b11c28a876a420b91563c5630ed1e2a8a6ae68558f14954f3a45442e4788b5156b1878a962ba0ed2ac74afa2ba2bad39650fd2eabe8ae97d2ca5d5b52e42f4f153d310b1a96574a8872d632ea3ad411c313e504e59a753c4d4b694114b58c64cba92134ea7af20eb604a08595510f1505630a08b0a6ae19c70a32824d5cb09a9256245887e8b5505a753ce9027c559653b5512962d669ca59c70bc99172ce3ac6a08c99a3076b26e59a753d310928f53244c87a9c215a2e4ed0574c91c275b3627e1d24c53d12552c8d0ab29e2e44f4a78eb3a41cb64c66a9e545315942ea64d3134e16d0a153d254fc2c6749314f41d69a91127a1fa98a965882d4ed0419753345d44c96a5e8af19215e2d4ab0ba96a5a4b90eb15e19a2d47597a78a820dade2724f4d38478909812757d0e958470cc488e98969c0ca614e95844542da5747eb823a5890749316ed7d2c22fa585c305aaf23a4a085e4be9953125d5cd4c5a72e54f0e10ca9c2325310c48c4ba6c78a894118974da758c4d4335412fa3125d5d7046b121d2a0b4ea7adead8a68b90b79d69a8ae9691e22a25a45aa5e8e8a893926a0f1504b199a0b1aa29a878a827583c56b29658c58ca595b5f42caa8963296b7a621465d410aa88aea7e7883452f15119a5a54d282b0a3a5e8534a0931334574a885844e8a8972b582d246ac25f55b3351d3cc4e4668b18a59722b6156a5afa296b7a620cd5742d54127e8e9da0b0a9a668334854744bc9ca6a15e2f45c8ab0b09222c27593a8a852c5cafa5bce53851f))
(k 9 16 0x2e4354f523a14b2e67a94f4bcab0b48b91ea4854f0af94b17cab27c047a7a484484f33d48e8e957c9883b56309b14d67c1e2a094b29ae99bb2ad633d457c57ca6b3e26c23c322a89561b25a4b08c8aa2ddac68ea5e0d924207e8ba3eaf21e4749aa3b43c43829087494d294314f53546f052aea654484978a49752c257ce917cab53c0a515637ac63ac2ac75a960be3ac3c46a8de2ac2428e9e6af867c578ab18a8ea7e2c23144e81943898a6a8751da0e914cbd0749e211d2842947a98a6a8de18a484518489d225e48457c5c9d21ca5d4ae9214c45f2ad4f0bd8303559f4f44857918a09f057a9279a428e8504f103a8b517a34e50af2052a9a26521314264a69d26a80a628cc53547489914d0ed1aa29a6294613a05eaa29a97274b864fa9ead85755104d8de27c2a297ac604f9dabea96988ad85840d914a55b22a8ac697a3a15157ca589793e75a3e2be242172294e953c57825e57c9e94a25e4e4ed0a32f42624e4ed23a4f4909325c897853ca32f4f10485a753c9f84d44c84c94aa78a69ea979aa258264a68c51790c528cf50ae94d28c90a3a6a89f8f53c46f07489f53c0fa13249452ba6b18e196353d2f27e57c2be4bd632e64fc4bce585452f68c27db353c5b15f0b1a5e7a897a623de14a4c462a5e2425f5b353c6f2ad0b)))
(br 203
(br 67
(br 143
(k 6 9 0x2f53926a33eac85ac76a965bcb5a82b69593344d4564a5a2a3345ac5bc5cada729c214b1514d4c91152724a4bd3ac12f2ead5aa20b9544cfad6292b183ad834fd1d)
(br 159
(k 8 13 0x8e83f5a72e43f475a5211d2f4589e205b54f69cb91e224a3ad29284564116d38ab58c24a459d61151fa495a71e25954f3a4094abe5056d2b2508ac9d21d22c43f45a9720a0972768e122d631292ca54465468a7a2e2624a5a4a75849571066a4a3f5412b23120ed1eaba8fd504acaf21652e2625511750cd3f5411652d2624a0a4a74a9eb78a896529e52c4f423a27a5cb4eccac62827cc505e31253ac72c6245e4668ba9253a5412b2d3a9eb78fe2b20b69792ea479ea475a367c3129e96d17515923abc96968ddb57cb296f11d19a27a3348e9e25bc1ca5d466a821d29eb4eb1831a3b5755e4504e953d0b)
(k 9 15 0x24a356b687e93924ab19622522ad6511124a24a45a3a13976d0b12505a57d395115b40b4962b5b328ea925d45d45d56b16915623d9d092ad258ce94f416a3b44597213d394e124a0b52162f48f1755e4f54e59f08b05e8b11f42c49e939296479a22964e4a89634942749c8a893d2725c9293b46712532a52c558a58648b182e551474ed15c5250b5e42725c92523a5089a89eab23ace925c1755e45d474989654eb2c656416d22a68b621512ca4a59d09aac6c49753b4564b685b5113ac1727e97558d790afb3e252594cd0729752f4eb4954b0af9ea2d6ac9631d60d167c67d6b1d62b215f32a7a95967c2f470ac624a654eb1f59d01cab599524acfab22e23845ac709621b93356558c195564a897a2c4eb3a53d062569564b682d29296b22c312a59ca5d59f0768f10d89755ace52e4356394ca8b92844785e8b9175284529d266ac6a0ade1fa33426a494ba9ca06e609561c24749d11d0a316a305350d6aea624a085a8fd4d5cd135614b91e22ea2a2768f526a16a22a3b49a98214b4445bc50aea7295611d52427c8ea6a16b2ea9aade11d5457d274222a89210b50b794b5d4e550405bca33b45eaeaea83b4858b55d5c30648b11f45a8ba891284fd4d4b90fd1412427a91d3c5790ab2fa0e52ac394b90fd3c5410305630ed544ab1e2076aa2518b50768bd162b181fc8b17531269ced14a2f5513f4b94d4e953c2faa58728b483b57d52d83356af9730156a8a3a5656b29edb8544b494b53c2a2748b68eb52cb4b0636e29e3a5c31561351ea474c90b93b45713942d5f2e64b8454b6ab25048e93d053d6d3942be5ad393d453d1523a558ac85ea7227a47569296788ce8e92f20f52c56b09e8e55a4ba827a5aab29cabe1d2a783b4c18aea5afacf85a45043d53967d590648a1156a88649995644741ca4948eb32acb3eb58b588e9251cab48d5af20bd172a883357d5a4e953c2ad4b1fd2f)))
(k 9 16 0x2747688a9351da3e8c50545712ea5a5252ca4549a9d20f642c7683d8b4a1614b504ed2ad7d0a11d2296544d384687915cc50530a11d21fa628aeaf86350b08798a2b932097975454c504b0362744949a89e749566a85d4ed26a4f41da7485d5414f4ab14b2822823b53d15c2964bd510791469a8b69892faa592f44410b28d751512e297a6a6286a84bced22a88852ce55042daba86a975312a58baa5e9aaf248422aa882fa72acaa085f4af8991562f54b2c60ed70c6c8624b29922f4fd545353a54f0bcada13252cb18a593f2c6bc85ea9e8a8b68bd4d465458d414f5592e42a25a4b1abe2c65642c65a4d515623d5f6745a4a88096af95967d3f06ad695d462870c9f0c89b2c1aa2a7a5e06a89d2c6a48baa7aaf85d49953d2147452c13d67c9f94b26c4fca58a58aeedabe15f2ac57c5758c5d458c9fab252cad84949b2c63b55f15918f2c6a595f23d9d29e055abea58af857c7b0ae17d4b6cc1495f45cd594bc9f89f9750a5a4a4849c94926d5f67c69d630bd1923b43c4be83f54126a484d51f54f5e414b5e476ac60d548452d3553cc53d407eaa258d4f2969a89a9493c424aa5a5215127aaf8bc925252a584d4e904e9695f478a5ea78af84e8f153c9f2f4eb))
(br 173
(k 7 12 0x13d043a3aa882945e8b93543b413a528142c88c52954d1726aa421724c426aba94d04b354a1116bc9312fc1725088b48426a3b4b904e90e1352d4908ae529d2b18688c90be9727689083c98a0de2fc90af26aaba1fa5d43447eaf23143f44d47eaf23141da2f5350871e47e9d25c83f49097232257c0ae27575264d52942fa2f4c49fa5d5315454f)
(k 9 13 0x2f4f5172acba6baae609aa824952f27e0c08a64fc872f42e42a25c82a25c90ed5a5e7684945e55129a13d2e47aa8297956b184752f1d25744384bcf10e915d2c6439725e84bc08eae2a89634d4b090e5c9daa78fe2b21aa1460b95e487574136bc9ea0b97046299d0b91154757911d1eaa0ab2cf8a69410b935437827abf9aa2829895613d1bc1da5c90e9f82e8eb2f423ced0bc9b23d4d51bc1d22e4bd09d1512e4ed21c1caa08b6a824f4b91ea6a88e875a4a5343d45c8b5504c915d2f58cb983d85c890862975484748a2528de6a83f4e9052a5e3797a1da23a379560b93b42e42f4d5244e52e4bd1925457524276843972768379aa50af20b19aa52828c909aa7a84bc7b2425c98a0b92b25e82e490ac6574ed4c458c3f42a29a8a0aea769722c62faa48b89633145046aaea529d21785c8a8a3a23a0c52ac5748e96a7889a91d1fa5c8bc8e9584c915d12112121e3c9560a68ab58ca53a45081f4f51720a694958cd90a6ac69094a3f4c53545753d830ae8cfa3a9f8ba84d98d4f45cd1d57c27a3d45b4b92c2a089e8f5172af8314ed14d0f1504f50ba8be9caa087693d26aa89729789e8f510e1755049e9729fac62ba2ea575a30ba8a52da1923545296d05ca5e3db564c55163c23a4955105c9da3d4a6a7e2a2484628a893f302485795b43a462ac218a2ea3153f1ea4c55d60c5e4a51922643a4bd2e4788285790d90a5484c50be9754d4634be890a9a5e4a53a4d502ea4d8b526a5c9da0b92d44898d2425290e0b51921723d4d56b44d42d4909dac08728b51352a21213154d1352a24c9aa0e9504475311754d4b9294570748ae1512fa2fa98951342d48ba925644bc9d2f182fa74921295b30ec2e460ce91db4bc3a4978fe13c432ad6353d0b))))))))
(vacT 101))))))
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
(vacF 100)
(brp 112
(vacF 112)
(brp 124
(vacF 124)
(brp 118
(vacF 118)
(brp 136
(brp 110
(up
(br 97
(br 126
(br 76
(k 9 17 0x2cea09310a79634d4694b384554b634baa62b88c38b299558c5d54f54430eb18a1072cd7b16b2aa20794e558d7d08790218558ca79caa893d05958b29ea88c397758caba6a48831615631d6329e2758754418b2c6c3aa253d350594ab58c59551504a514f18e2acb798b2ce61415631cc2ac6274a761c87aa21512dec3861d572e6b1a7a1670b7ace5582ac4e94e31d7358c29429d632de59d515059516314f2aeb8818e55ac62e613a87aae1461f6d3a9ebaa62cc8ab8b195729651d7515728e29e58d4b5c49e834a6c8c1157665710b88c5a6aab851caf17e0faae2c3b4627c51cc1b4ea786acc1ac61a12e252aae5bd4b5d53116332a29e199244d8ac672853d1b0559730fe2bca718eb1acaa082ae4e8c762c634c29650caa2a2feb2b4eb185ecb7b0e89859c638a5a3651830662d4b59461d7530ad3a9ea8b520538c72ceb194f2ae1672c6a78d4a9655c9116329698afa0a758c2ce5298eb2858cab18ea8a720ab93a31d8b1712fa1752fa4e8c728c2ea5f5710a718eb2b4ea7830e43d6b2aeba865d4f2debe98d4c549)
(br 67
(k 8 15 0xb15b425595058d95254b28be967394690b6942304354306b69463caa228e5b453c29e8a8b25186dc2c45aaeaa5957635315a431c31c5f82fd870c752cabb1675814129c5f9223056513ac58ca17e049174154af1872a22bc911ac5d85087d30452c50427d8772c24577274d50a58a596f2a2beb4e16f5f4730ab594e55b439430665d755ac16a51872b1ab489a8baadaaba620a896951c498a597d60c236c394e50846ccc9835d465d7d4c47d8c38c38fb544ab829d651872eeb8a965a58b53d490a12da17d61c5acb4a9e59c59d630a1176b69aa1692dac38b695e868be8beac62a22a2c4ace163355650cc8e527486861cb195162cb383b92232e509aab6b4e2da1495acb19675f40a152d6d29e0a161d6315159cd516d16d2d2a596717d1875b54f43428426d4f2ce63b060cba9244c98ad62ce61ca8ac618b58c65c5388a84e9aa395835b54b2ad39)
(k 9 15 0x868af51c102b78b78a11aa3caa2167294508951be58c46c2850d1a5415a409d61ca708d94e275470a713a46c1872d2b194ec5aa26c8a58a495e2965240592455159c52462cbea725785989b37c6704e8a53642daa596329e9c94904aa72b398e1872bc0a4aee4697e28e6f8ce2ca17d2753914b28e2922da59cb1a724e8d6296544b18b39512c68d8a0a1ac48a586cac60a893a6c96909d5256d05d4b4a62a5941292bbade538b392e31b060518c753c4354708111329e316b18f2a8ad202c98e25ca55d48a8c552c27414a6a4b393a31d7553c0a72ce61d8b18ab2827587029d8b27463a9ebaaa22ea2eaa89634f42de4e8bf98e62c52ca88c69a9b22de46ca886f8771f42940792757d13146c97052ca762c5bcd52363e87e0a746c14e8d96f694204df0c38be8a1314a71a72ee4b853d1b51c9d18d495c437c6540a76b50d5d5472c61472ce988a3ada14e31d6350419a2eab394e17559cc716d046ad298a8e35216662d410538c75c423452ad2122b6a62a5863829d8b0e52cc6296758c2c6174810a550439452a960a5205695b5513640e529d831875945b40fa245872fab19675440912fa2fa595a729c63ac61970a10e513a3694ed3861ca718ec1adaa5a7209d5d49c82facb98318351d755a414e488a51cb14b1a49d05294e31cb302cc9724451ca137d6d524ab)))
(br 154
(br 156
(k 7 9 0xab9d6187156be855afe28255d7305594e33c63b16b1817ec590d0cb90e7d8c75ac61cc28c395718ebeac6a7833d5729e6fc55ca08628c3a1a19e2acfb53c396558cf52d970be9732c632e61d4b2ad6518b17d316a48628c708718e868fb53c21ae597d3526a97d0c7435bd2ee62d4b60d6d)
(k 9 15 0x14f2ee62d4b2fa284262aba1e14a6544e91d5cc13a50b121bd5f4509571b13324c9572746396f0be96f274638f298855c5bd6143c1243c863132be9d6a4810f2e698932cc82649d16d17d2e2989bea49820cf50453829e5291d2ca5b59916f26e5c4c5aeaa58c48295375c419e5b565052a96b8b32df89b8a705c5732ea62cc70c39732ed611634dd57062c27499665712da177342625cb19e13725d831c35c57552da909b8c758c27463ada16f5c4b08584b2932cc8cb9372debaaae879b209d0bd89b9463ea9e58c9d6a4990c39612fa48809d60c3f946d784e98aa7a9211d2cc14f29537314d902344c93a578b0a3a7d8264a50b596f61c2de585834dc306de8c1995132b096b53c26426ec19952bc63ac6489d206cadec3957083b1617ab08166c3ac26c90229e20e55d8b0b096f31631862cbea921e4871470fe4cb2a4e8a094b2921e47484c966639d6a8829ebe9511512c653d6114f4dc47498851a9ecc83163193a31c53ca394b664eb26454458ca5b16c48b08b08c726eab82ad8753ca59b22a25f4a58aba622e215633218ec3ae2bd85daae1652f6142b8a6e0508996a5710bb5858707d122beaa2a785c4559951ad6a5370a8b0e33e9b95eb19d28a81976e56d43cbe8264b6b326254b28e50414ec5aa21415dc5bca78a48f22a25b56b61c2a210e2655762c3524c8fa151364c51d240ac20d4b16ba8abac21731fc28c8788e25c2fc544b794e25c2dea8a8e318544993122aea490eca828c544d921e5389704494e25cb99321510d6c593109931216d52d4918c8760c9d06f58302bc5d9d2315515846555753c5942ec5395758433229c5dafa1b1265a950415e748d90cab5a29499545634dc5ec2645b54158ca48274d9132a5853ca59d25257d04caea0bb14e9b94158ca48b196d52da904886a5af5ec5280a51cc5db0e539b2b182259511a24414e33d8b0d93a462b461d23158953d512ace5))
(br 168
(br 142
(k 8 12 0xc72ae31e60ccb862a9e4b8ab97e2de306b38448d91f4244354c10712645948a91a3586c98ac38ab8a546cbe96d2c24b860c6acb7b2ab397e32e32e60d470a51aab39560d514ace86a97559c2545bcab14a27d8b09110262b0eb4831659c52ad25f85f8770ad0df10e5189f11d87059c39b2ab489916717a2342b45e8991cc5db0eb084b96731ceb0316b7b0e5f84c98e0528c21fc518b21e425c2944c98e6c8528328a559446cc50ce98b1ac629aa48862c599aa609bea58314ba94214e3c8264c534a2ae6a922304fb)
(br 138
(k 8 14 0xab13233c8390f2ae0c3b5e1769b907655690ceb1255c9c96963c2849c85e84e89b9075edad15709d43d6b265a906299532a5f597176488a10a1224284795a42ae70c5fafa2ae31d872969cada0cba6e61cbe9325a466429661ca72fa26e61cdf1f4b4b1617d2ea5b5391025a4c50d4a6e5a4a153c5ecab8a796f70c1aa31c314ab6ec2f655adab4863813ab7b162859509d5ad0f0c51a762d4b5641e42f4598990b6843b165189f142b790207d6646558917d157296c5ab24e8a589931ceb04c95612e8389b846b0e224af0ccac25ecb88ca870c9160cb8aca306a59852d234e2bc5f8c75f41566f8bb0469225786293e31d8753c132639d60a165429e316c2b76558488a7848ade5595718ebe94b564e9)
(br 158
(k 7 15 0xca8cd08113ab68990558bf1d2b78d7ac62ea3345d49d59c32a29d8b05f8773ad6f044ae22ac4c98ec382e229c4cb164e8c743c2cc50812274b2a6149cac630a5fcb3ab29b94a0993eda532ab797f2f659cbe84dd6761462c9d1af16f2ae13260d3762d1307d9872fac5858441c60cc5b0e3ed6f2fa31b2a75863d6113730ec297d1590b390762cd91872659558c950e90c38fb52430a5d5872fa9cada1371f65f4a092230462c9d564d5)
(br 178
(k 9 18 0xeb18e4c8d50a5063937295bd0a55b418e26ee59321aa67ab23c829d4f1371aa2ad630c186b14e9c9491aab682de9b8ab72c2ada7564c10b694e03e959204a314e4c8599630838a7264678fa2ea2ce638e5a6e1f659cab5649514f1024e4b686f8a720e46830eba9be2ac8d81dc4487d37d3718c2ac5bc991372ce31c53b161d6ba8fe5288d84b8a760c4dc8d8c697520499031a32881295372dab8853956629b21a918a585ad02ccaf35e272d69134dcab88762c9529229462b7a14a31418aa79632b2352ca92a0a518ab6a92d28314d91325258d00e69b9876b4950294ab32ab4820e2bc9514a5584ab06655372fade82aca50512544686f5a7525a50156c3b0a2c949634e909503192a20e5290231ceb2440eb5bc638b22ac19e2ac8118e4dc3ec9b8f2ac8c59870a33ec628628a55b43162fd6f18e75a9202acdf14ec59072342cca5060cdf13e2ac81060cdf205ad0a79634dcb68ab5c4c510713e29c5587d8a333c9536453c2fd1b014a3b91a0f24fae213e254870af13ec3a6e04392a3889b31c12221c3f8b21222944a8e606e21c8384f06ca9ec391a559d266865c3156d72c62c62ad210f14b6a4990a314e5b4d919518753c3656d1cd61029d8728e1763eb3a17651ce91630fac58b381123090e2ecaf0b69121acdf0598992b2488d918b5a4a723462cb396f04894ebe85bc44b2e51d691fc18b5a48108d3644c98a558ce829d8762cd48d797d30e68cb787656f30e6bc9cb16615ad0c10d918a538972ec132538af294292365a706c96962c2bc4b8bf3a462b761d268d8753c2bc68cc198b044b2a60d697e42d26682acaf132d491a89863d6917f2de2fe5bcab72c63470d8569c14eb498565414e4c8ab4e5594dce5)
(k 6 10 0xac96f3162246648d18a558655491b2b086c9495bd870364a732e5bd8b504141292488892ad8505598a0e618b59cab1ac60c2ce2fc56b6e32a63d8b0cb314810362448c1234870c137cab5bd69)))))
(br 98
(k 8 12 0x5bc35ab78d513ab98244b4afaa78bf14e728af2c627429c67b2e06a4e55f4b6b2ea7a96048ad2454b1ab23651d0578bf47461cab857ad22deb497519c5784dd8d46d653344e817565d4b2d2a795908d12e0df13a31922b69caa484b95705bd69594ba99a27430e8d8274915b4e51751492fa1b26244caeac384f859ce56256953c19e72829d730b3b2a32a5acaf30eb4adea385a45bd1d1592d286b1a21a15e8a89d5f42044b89d0d913286aea0b4b5a1b25a5973956d52d311570b5afa5a54f0ab1aaac8b184b9772ce15e2758d1672962fa7289d17d1aa2f57565d591690af30e58c2b24c9cabe8cb9832c44cafa3545eaeaa7a1a14f2aec2860d4f2c652d0d2922f4234312b38b38a32acb13956d0990b68992eea5a362960ee679aa2ac52c32ea59672ac19768d594dce559539)
(br 182
(k 9 14 0x1992c666855a7216213d292ca8b12745eaea3281e45d43c8ab524b499a23a5042ea7d90f2ce9e9b218e43429259c911b2558bd4e4a50d897152ca78ab8aba722e66454729e6fa2a0ba8435955a53151c13aab96f18b55cb793a2950f16f32e55d7315617d32a8d8ca97d2ad6952443413a688678b19672acb117abe82fa55a9255d734e427462d492c616765d391312fa4345f58b16f59d69504e50c70b79711e452aae06aaaeb98a490d52d9713904e8c61e5150a5365910a394f32e558a488a9692eaa3ae62ea3554b30422a2949d18e878b7813a3045eaea3284e94a539f64d8332a499a20e29cd90b394b2c655a721b214b46c86a725a43657101228da925a4cd09120e9c86f9b25594a2961970972cec19be2bd390c1a72b49aa0c3b16b08316b8ab24e89e8b48b351ca79be8a82d659cbf46c4e50d03b962524ab93961cb989c85193a1e54b29c296ac94118b4e4345492fc5650f69c52c16f165691b2a09392f452c2de584b390d1b2b4a82062d7d46c2fc518df15e14643a1aa582bd0d53d3909c93a14e25c5f93146d4960c59c59c4e4b482259752c8716758caf02c435ad2a08890ce98b65c5986b065d69625674e451d4937c5a421c4e47b09119c6d316376112d284b9872cd4929cab3948d)
(k 8 14 0xb4ab216356417a295692c6a7a722ae2ae3169cab29e85644496a3651d1752361574f4d90d394b306ba91b2c69c8c1865d312c6564651972d4c159451c5985ccabab25bca3a622c674a2a0992b24c4d91594e42b2d48cd6141594e46c9565c4a51393542ed972d220e9c96356432e51caf4c458c9c8c123614b564b1956d382ee25d31524a5b060c14c5715942b23525656530a7293106a9be2c6564e50728df53c65d5961539434594079295710df2accd0529be6ca3a27a56404c9712758b166ac8a7a625f9070991392e2a794704caae51cc5ab26fa2a16a5949e85da2a12e334ab97e13a8790704eaae26ea3853cb1a6e51d8301ad832de9b88694f2364dd4718c65c262a7a8e0c2a9ea391a28e14f1ecc726e16529e5654765cc12ac1e4564c10be98e4dc7f0d62ca14b4c5a514b182ba8aca2a4dd47264df26d7b))))))
(br 103
(br 98
(k 7 11 0x10253cb199a44c8e8a514f0106579ca6fa62348489151ca4c8868488434df5a4cd2ea0af4fca7a2a044c9119a638579aa6faa219a2bcb594f2aca114e2d50d5a42d4911320992ad51395590910354529be48a3a048b5a65c9fa3a5d4b511b2a2102b2848857aca6f99a0a7ada2accd15e72a922ca21a2ce14f65d1b13f434df00e22cd97435593ecaf16703eafaa78b38b6a9e2c659c12260c9753d7d0c75ccdf44c35420d6529539)
(br 154
(k 8 11 0xab36462c55ce339462c2849118e365512daa595f17538c55942d787f2ae718c762c488972ae6a8ab3ec86a720f2434638a505d4cc90e4ca2a0b114a2ad493940d4b4eb19562c652c639226ca62332199265151220c726414a6f922a88529b28e86c8e50990729323655f282a882e6b698e5dcc58beaa216d2845b4488bb8fabea9e9ca262922922647daa215a29453c9911214737cab3940a16a45f4af879474b18a5a624ca2a2d618b2ee718ab18e2fa57d0d0873ed4f4e4af)
(br 161
(k 8 13 0x792ca9882d6cb967594594fb0cb9672bc63a9e06399752d4f0cb95e7da3aa8863831d992c698853c68a3a4c41951e5992845ea62b4989029d692c6b594f564af4546c82eeb48b495115658ca75ac2e26654b1592a2b4a9e163332545655045dc5785685a4bb15ebb8ab1512dea385a50d1062aca769415153c578364935dc671c415a2bce305aad28690e7d99a1634345588696d2a20b68e2b49632b25445595ea7869459ad263412e29d6959429c33e6b5695056d0c59c62ac910bb9672d6b694f2ca0cab36b4a1a2acaf4c420ca78a78a794ea88a398d2fa59d41053ac60fa59ab20ab59549334e5)
(k 9 16 0x24453c4c4899462821566895e9c8a78baa82668cb94f02ad5959caf053cc5aae52d992ea524b499a11b156529b27d81e4ba91b0a52ae59d6316344cb30a5050aea58ccd2ac524b493908da8e53c5657d2e6645152c4df14928e057a72ac9a21422c45582ad3151c2ac588cd524df0b390d564a4870c57a725257d53c1391b252a9e2c62ee59ca39635a53102fa50aee59d69335413941672bd4f14f37c2ca5d4cd052ad22de434cd3954106fa2a3641f65045aab266a7a0b59c631d150b52ea868ac96d1591835b50d10d2954f4e43ec6f87d85a9a2b082b25aaea2b28a862cc4b565945d5975a46ca9e15621a2ad674fc3323346c9be3ec5aa7a8e8b59411f6272868b491509c9c64348a90a1a2c4ace0b1a1a72aee31c0b6ace31d391c40ad38ce522a2da4353921cb18b18b19755948694aa785a8868b496d2eaac8b19b2a0837c7d8b55653d055d9927e9e94f2ee3322b4b993f595493341b2a093f44c15e58d4f19a32e2cc2ac3444196a2c54f0c5b322cc2cd634f4a49be2ae5a45bccd3ed1d1fd5f0b39f606359ca39be2de57cb58fb10f5ac991be1652645e9f62cac4ace142538b2a8e7183e8488bd92a6f9aa14e63829ca58ab65c63829d9718eb28b28eb8ab2da6256919530a5955f59c7d859c518c59671c431c7f594a553c5b4654be96530a5b54f14f1be2c6b28f20c728e3ec910ab16614a6f8b29f64080fe29cb315e718c71e5590fb0df1f61f653c7f5b5490bd9f60a762ca78564953ecb1aca6c99a2b21beb485ac99059afa57cdf4f40ab106b48fa0558fad7a9e19aa084b9af2be6faca89818e50853b1618e2ea62cc4ad2b3a9e0b4ace2ceb198b2ac2944489909103c9aab4ace578488a50791b2244712ccdf0871660acb2e5d9aa043b2e5d8cc96f15659c3f95e428284590bb15a29c79334fb47551))))
(br 106
(k 9 16 0x1675441696648750ce345413a24450aa24e5411430d624cb28af891454b51a22be54421a2d42babe5ec970a893938c57c6b05459518c9759c048b2ab4aa21ab5a4a897557d370bd95118aca8b49515c54737c0fd5241fac2a722729a96a0a34e4c51690baa6a5b4b38c54e43a5510654892a25c5691512d29c862a927e97e09b21c558498a49391444d8a184d94259c873f4c70d102ec7d62c10acaace10e654658c750d5117a03cad2ca86d18e3055159412259c5e8629beb49512968aab20c397d60caf9fa2ac4d42843e9fac586f98aa4817d57cb52d2cb82ad9715c17721d3538c5a4bb96b2da59c2ce3793712e062b0eb696728d8317d1835b55f3f53916516130a0658c71bcac922b2aa219930a5c4afad219624463aa22e216530a57cbe922a89634d5153a4af53c09b5a41be2fc14a4398e0afa1a5f8435952da1565298e44ad27ea824d42d41875b58353cb29730a30c39670b3b06a795e55cfd38c16aab94f31c26c65c5f5572ce58cfd0c29752faa7a6a14631c4d8b30cbaae4f8be9352e618e2fd6d21da70b32da10ea7b066fa728981512eaa78d12bc7d8b515f28e0c5634c11991221664d8b898a8a852c59b4e1022555f156112b8aa26fab20ab9366f8ab9f60b318a17e314911712da5f4c137c156609f6a8a9214f2bc05c4ca8f2b3a9e57aa23ec5a865cb39612d42be5b54b29e51c52ca3ac216d31660a924d813e13631a926098a0ab304388b30c71660d498b524b68d660936081524c5544df5a51d)
(br 94
(k 9 16 0x26c9a9b22a218244a3a5384dd5913721426eb4975304af0af16a1415b42ac9b89a94aa78a7a262ce29c14eb6a362ae52ca0ade989ca5f817e89829cbaade989ca658ab8304992d24e4870ab96d3944d4d90b69353649c84d4c11ca4e4874c450c30e5d88554450c9a9693040e628c3fa9616d50c51b0e6ca3a538a793104d4a7474654a0899244d90899b24e4365351320a78a759d1d226a89465f830ea18c6aa28e83f90f4d4a088a88eaa250432a5b4694caa9eb38fb4755128244ad20af987474a3aa24c43953526417530a4c8892145d4c116912254443c35947224e5059d510a8a1e5a5435ac2cea8a9e8aab232e4f465c9b96728206a5755a50d04890e60d6d53d5f0be96d53d5103e90d53d354e4af38c2d25d5411672d42d4176a085d90e838c596716a17555ca09511bc5045a89921cbf0b51762823445a8c19663a427a4fd5f2a253d672fd6120430e4c86890e1394d4a18688fb169286c384d54b2a24e59721c60c0d129e9cabe0a08fb1c489272a892628253c6359c29e5055151caf15115126259d4f0b6acea097e719d626a1d621d830a515118a4e51324c2ea58cd91822260fe8eaa21595449aa72b5850d5922a23ab493513d2d2565752725a8988398a5474a705d563364b48614caab2264429751b2a8939058cd954457cb18c5aa29ca6aa089c8a51362a215f1675a5511fd1d1710d95d436460aa20c55b4a8a729a8a19352621395acaf050899544544a1b5a2ea544bb3ad1553cc7)
(br 85
(br 99
(k 8 14 0x3345688954498aca4543648aa6a2a22742bd151bc30a9e8544ad0a892a66aca4d541024461c8526a275135445ac26a488af4c51526416b5bca5a622622bd6915f09eac6a199a5a85bca7851d6b14aa899a4c433458c9cad60892fc282b1850a9e5394a169175564a796333458c5294b29253d1d57c1152cab58a53343164c8a5475511fc5d4669511312a2474850a7af65451516a58cb7993474508a3af6102b6850aa21b82c68e9472cc4e44ea1a2f65b5312942824f4a499a2de2ea58c359830c15bd5f0d9182a5a3a6893606cac653c53c730991fc2c6a596f14a4da3a22a0a594f294d9292baa629a9be32a2a214aa09b20a71be508d15241955445d4b2a826cac62fa5a4132baa82037d751824d88715eb4a8e0d95045a4b19be2d44ca961825acb78d29755a5494c42ea595cf18359c5942ce5b5415a4b7a8e1122da30e58ca51bc2bc61ca52655144cfd)
(br 111
(k 9 15 0x488c116f15f25c5ec60a8e4d84385a89759ca38b78a891559cbf0b53447115f2f60da4382bec48b225d67072ad2455470751ca454c11892fc8d16516716738c28d830a8ad25397e36415159c6c85a8d93a56505a9d22853532c59486ad22d49a98234432c570b52a211a2b85f8cb28d830c9ad20ac91a4d48767c1ca469392a24d58938c1655a55126a5645ec544bdace658d151caf53c1d2af846859cd93f4afa821d232a594d954410ac39852c65d41422cd472ce7284094714aa88ba85a56754451c215672be9e9b217e3f4294729421f44db1667597052ade5ac0873954b2d6cf869d4b2d21661955a58b65d7329c14211a294e55a432a29569545475256d0e91b217d2da6548128e3a41972ce3892a0953ec81365510544fb1473a5655254f08a96909eb32a391a16711a7289e94745429ca398b52d6d17522a2de5d4b4a7e06cb169f97b59c58d3757c5a42d2b2a8e14f316b485b56726e4094716426e29cb3aca6caa2ac99a2921635ac8705bd8b59ca597e28e14a6c81caa3ad252c52ab2524cd0248b994b14ab694e14e52ca785382c46d29643982cb88a852ada5ec5b4cd14916922abd96d3054726c2965384da8e17d20452a9205f54921d872ce5f9fa17d53c14ec394f58c2ea6c8e517e3054b4d5311a501658959ca51672d2224b50b4ada4d41649a9322f64d4b545422431659ca72648a97e0a3899585153441cc1cc850fa244159292248992d4a884c9514549b0544990eab28b89514548d0a8a8e29ca4a6a6085445908d05d4596646093f13659cb7abe167204a39755455908d0468b2af8caaa2a499a30e17552c9f95165c14b564a7ada2969a82042345962c59aa25389a8868b31822e65a4ba89e3349b13153ca8a8e1592344f55f14f31632ab482c86687320587545673651d)
(br 95
(k 8 14 0x5b0e20895a4870c50e90af5a55109116d2953959c1b26290d0335655449a9d29b81c4629762d24381b238abe3142ca5291d545670e921a14a62a6e378b397b0e510d1d259c9d072ad252a9e1fa8987e9674c45a46c85285290e21a9b8b4acea783f49ab0e988a88fd26e41d13185412d659551182454bd8b39354c44d8b3a3a44c2be15e295511155ed6726ea7861d132ce7e9320a553cac8a09495b429e5656514f19ab691a14144cfd3441513956918a0591b2565511fa173564a48d95b4cd0870c5ace52c7f26a31431661d4b2d259cfd13698859d51474a7)
(k 9 15 0x17c43817d8b10eac8a49594c48e8a78770b594f4e46695127e388850ec3f48321c4c4a891d0c1ada544b4a9ec384d54f4dcaf14f2621311dd6f04e8c525c2824687f29e43b2e13a21c53ca1a6225c2d468b12b3818c992d225c4481f4a791a1fc871491415649d51c2c607d0da5089156404391a1fd9f5b4a7a92668b18871b22c65ac7f06d292a18a498a16d2ea6ca6a9894e0a10a75ac688b38a118a57ab216b5445453544d070a895911526aa790e2d6544a78b4a82b38a78870b5122c1850d315bd871511874540b51c443aca4556951ce932c2442c64dc7f2ec2442da58c913941fc3948a88750c9a93a2d650cb78b194f14950d872ec52cb48439fa4d4c14c42c64886c8448d9544bb022a48a9e319828e85254b0249cab49631651632968a9b217556429659d632ea274d91695247f0a5b16165068a9659c7f58cd9165524294b19652b2b4a8609e84aa82b19b20a55b5493f453c0b291ab4a8e2c84e88512225408d53d650b191a2951d164d9544cd053ca0ad25449c8fa2a27d81dc711412a253ca18cec38564a7a823ed371311592a25a54715115129ec383e94f65c8714759ccb07d03ea8e3ec988b15a4137184a1524cd0fd15128651c58ca3932b5828c8705a46d21c8d0c64dd4f1f66084e8a515959c2d2368b38feaf84559708ab12b394750c0b112ab48995049c9493f4d12bce3))))
(br 175
(k 9 15 0x13e2ae05a93a5d92e0c12cc2d49c976439d602756f2ce09d1f56121c4f821c4b9a25043444f941274bb3ad070870872b29b8cb04ba9e3ec564a49a232ceb16919633419a2649d2c63ba825d4a48e513d2923b9391392d26254f0fd3f4b4939344608a08ee2d24e44e4fd53d770c109f312b487596531a5653914946d97060b12b390e169176388991691fa688564fb3053738caf0b296d5a43f45d4b498721c4545f4baa724e84e4625692bd3753c4e48a84982459944c274eb3f4990b4ace4dc5ac319590e921a528bb53c898409670ac881292358e9274eb23a5a85b4a49ca27a8a875a720b6a82898eb3f4d12fc0fd5049ea263ac59c5bd5712e8e846d6711308953caca6e09d066aea3056f55c2d28989cab29b93632c44c182898d6624b31ec16727a3b8a79594dcaf0c4a9e5bcac9362b22364dcac8d60eb2fc60a7a4b8c60e3474a789711d1971995bccd18238d5701c6bea72a7830acc99aaca6e4f89c89c89c94f3f4e309c93a4d84d9673044f8ac89b03db2e26d6f0e327ccd05918918c199454a49352746b15726c0d6c584e46b59ce32fc3a44d4b789a9c62ca8db2e59ccb21cdf)
(br 67
(k 8 15 0x2d421a5aaea5a459486a721592740c66fa628a8435392d20cd38c869396143322cd1b52cac99a4e5650af0cd29c2d2a09571a229cbf0a499a2fc359be7282b29e93937c5394f45414b524b499a0df5645cd4729e52d1511b1a243539028cdf166688bb0b4a921a229c6fa725bc4e4b7a825f9ca3f8274bf1f61474545d48a93a1822fc594cd46cdf26d6d0b2a964fc2deb2a9216a2caa48c1634335691690c396a27a689d68aa862de262474bf0eb6243ac5283c84c93a98a920632d69898916d0a59c698a9260829e538df132718bb03c86faeaa5853ca5262655572fce504e94b32c53cbf4542fa2fd4f0bb96d52cab9130519822ec5f95753ce321a9ca6a1b162418b2fd5728e53d750994f4b4817e17eccaea4c816a5fa362ea14e53ce538d694c417eba8cc8bf2641ca718a797e2d41650c4b2aa795e7193734466ad2a082bc5396538c29e5797626210d44c5b53155c5acb696753cbf4e4fd)
(br 76
(k 7 12 0x1151ca274df02c657ab272a860b294f2bc3eb32caa824e4fd04d8b7a6a6f8c68989fa0af5d48ea6a719820abaca9c8988b2a925d51b2c262862828e524c14d462aea26a1a92629a93a46d1517b10d1c69aa7265844c988eb5ec4c48e8a79572d66084ea2a3529ca6a2ae2ea4e8af16516555cb7a2610d26a09b55d995d5313f4bf)
(k 9 14 0x1590896245090d18a4d42865b5992ea27e0c529c57a36a499a0a49be628718a750c9a9ca31226258ce903eb320bf37c7590214f09728e4d875a86cc93aaca2a0bf624fd1412c246c2c65649ba2a4d8584a484fca726ec59be292284cb3146ed43071a9e15e29c5d8bf19aa09fab487583343f54f38ca711516927253ce314f1411963449d3acaf0a0a9609d1c629d311d6a48c38539c616d4e58953cbf0c5ad23a429d39149167584718a38973ac898d618b1d6a48b68fd5a56f0fd2725d42ea5a54712e62ceb14127a89b126fb0607197b28e598a393726cdf20e0fe13f1fdab1c65f81be9884e9d6ab88eac22ea4e437c9fa2aacb360cd37c658ac9d62727186649c9be272a082da6fa621be75aae5843329e826da34555966c9f03f9d609126e1cca738c2de5a83f8e30b529d8b1414f4bf0a7b123a412e51d7b14b5b462ab23a612e4dc53b5616753d971c69c9be318524af07285a5413f4af38c22a4d814e25d69504fd37c15e27d410df2de5b49b9be4d94356438d49334564c51432da52410d564a496aba8b294319ab48579690b08b3ab2cc93527413653cdf15e8da2a658174b505ec7f6fc3f5ab1c6115564a4875875adeabb361695bd6b1bc0b79368a8fd37c5a84fd151fa2de3947193722a3f56962c053b32aca2a3f53d18cbf65407ea96a79c607ead27049c9c613a7595e25c1a23354126a1d29e85f4b689753c75a726f88e87591d37c15e538eb0df29e4db162929e97e0c119a43ce315e25c4dc4754b27a08916d14a5d53934466a8223a53d4737c7b04e49b9366f87189b936578a703f4af38c598579d6608c50a313611551caf20e29ccb0988eb5242824dd392f661d4f2fc6f60c75))))))))))
(vacT 110))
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
(up
(br 111
(br 162
(k 9 14 0x60c2946a862cc18b0aae5acbf275bd06a85e4b8b465849d55d99614b5973316316678dfb061832de558991591bf1cd577a43b4214d11832de6ab7a19e5e45386793260c5bc20ccf306c596ab18ab9670e533c4e82e259cb593acc8cf855b167299a2d609b6f4c58c5ad60cd09b73d9519eb9ab20cf6f4398458cd3ad572dd970316679a10a763d631630bab96c5b2a63d615bc5bdb72dc18b29d6b29619e35419aba96a0ab35467b7a2ea3944b996acb2e2de04e94e438b31632accd063ca758c2de5ab2a5c4d1058ca718c29cab32c2fa564d0b32366b199b03345a9972c57d0b93b5752d667acea1823557011ac6932ab9722ea5a8584b594e55cb19ca16f2d658ca72de60ca6ae6584e50a913610e5c9da13630658c2749b131306528c62de58469d630c0b1a5bd5721cb52fc2c62e4f50a93b469cab82e4ed5d4b50438cb284548b5394cf08313a2cc5bcc194a19e2dc564b091a5c9aa9a80ab58cb998b29c306b0863cc1b1616abaac6b78b5b6e5b8b185d4b533c14a5ccb1b065f84d4668ed0ed5cd610baa6a5f4948d119d2956329da705d4c596a2dd6b06a8cf62c2747297560d4b65c36662d992ea19eb18de9636943346ab72948cf179534b8bee14d284668d3867ad62eac79712d53116317d6cc32e634a719e5bcc5b36316b5ae6ab860c2fc6a8b964cba85c4a6983274b1b4ae786685d4b533c142728a916f3345c956355b90b50d896aba8e50e51722d63b4b51aa1ca5ac8d6e43064eb4ac6aceb68558b79692fc76812ece8102bab16a0840afa5f96939416332c5b8cf394302294c196b2fced2a426459c59d9b306438ab09915727c25cab32c2d65f48d0853d42c2549da679722fa11a4289d058c971362557d2d28a9a210611a5f4234d12cc3445994a10a27c4484d57d1544d463485234b935551)
(br 122
(br 155
(k 7 10 0x1632ae5b8156be9a2a8858c7f1595bc9b05457d3046b62c32a2fac5aae0d55ecb785ed7d62d71305510b50ca96f1565bb16ac860816ec5aa29e93558c7d1592c616e6a94d05c5594f45654d304a103d94e53454829d8b54567)
(br 106
(k 7 11 0x5c89f15a15a5b821ccf1722dca302425cb2e4f85449cb165b89729a2ae2596b28429655c872c65689a88d2a25acb90970c5abe55c872c65b99e4180e221c46ace35858d6717c5b9562ce65c4b860c971512424e47723413957d6d2c60b6a72545972c64b8cb96f2c633d574d45bcab93903b9412a22ad6f19eb18732dcb3)
(k 9 15 0x14116a484a482dd412926782dcb3a824c4a499a5441432d4a8a8276aea2a2504a48ba8cd2a298afa0cb3946ca6a2fa57c2dc508e21412d45baea2ce568678b32a230e544cbaf259c37aa094962d9b0a0b726349a94b60d6d16b09cb2e59c43abe06090ee389b544a589893629cc1a7a5049a8504a894ed3853b0e0cf50ca895959d6309e94e14e59cac89b05f13d3044f4d121dc701cc2b84db2eac94ecf85984d4b6a82544a70b6a82564a8aceb1ade2ce0b714e668539672be30450cb395f3448771c29ca195f10ecf82be52d9725c5b8a726c0bc4d8a70a095129da70a095129d8709895950ca694159d635f432ed3858dc730e2a25acafb2e02f0fe3483f8e61bcb31365b8870d112e11a59ace2ea5f4b685bcb1a7aac8b597b2daa482dcd90a52fa6084d9a2a894ec59560c1966c5818d3d2da1429aade26c052936be96d5443565b58b4e418d5e4a8850ab25b56f2fa9a85b89a8c614e529590b796662d9118716f65cb385982aca762cb3b4e2ce20c3b87b65cb3966af9835f450a7a60869452d7d4c42cc09b5cc98afa234b705ecab2dd594f45d4156baade2c65bc9b296a099a1674e4a08b195f14a2c659d594f42824e4a8aea16612e21c53956b682c46f2b211a52a7ac582cebaa82162156c7858ab29eade0a526c5d4a894b50415614e4d9820de5988a8c4aea58a7abe9a24e8be82356d05293abeaa22ea52c5f42b56d17d2da46aa29082a2568995f4043a8659ccd1840a73349b664215515d54114103058d2ea59d710c6ade0a12facb9675d58957c5b4c5aae191304182c596763445460b32ac82acc596632a33d430852fa2ac50c5996e68811a4393a2b2634a09912146094aa8a7a166394274568a50c0afa288a18ca0a59575b58114b27a5658d284c14d4b9)))
(br 152
(k 8 11 0xba9564a8ab9674a459c19aba96e2a22e4438c68cb65413aca94d2dc21c6699e056aa250d9958ca894b504a194b33429c5b99ec585058d1516e4a5ade55ada72829cab0c694a2c42aca68a69574a4b72fc5bc59cb7956678b68b72ea1722222f6ac9562c45f4c396e1755f434e4a5a50b75d541295631b90535292dcac8a5695573353d1632960abb2a5b819eb194929cab5bc16b2dec884e9755f5512e4156b18b697321c2e6438504a758da716361ccb956cc82ad63087031b4eb197e33d6f3942da21d4b0bab1aab82daba99e2c6564ab664be85f419e5ba86b194b09d029da719ebaadaac8ca8870d398f644b699766cd1aea604eb55d6f2d535)
(br 117
(k 9 15 0x4aac24dc2f2baa520af983274b716102dd875bcb1b1a16e4ab2a0a096e5f56f2d2c2857caba5214116315955c8d63459c0c626cbf166b186caaecc93a5284f85889f13688859c9d2ae52808762dcd304448598951e4079654a693a6c8b083c93a5696ebaa7a668654b696e05bc7f654c09832dc67ac216e9b8b90a510e33cc1052aea0cbaea4b8cbaae5c8c38564b19815e426d432dc675575bc04e9362fcb704eb3aabade16e61cc0b56166c1ac22de179166b19329b96a9a85bc770d60cdadec38b19594dc9b05c84c9292be4dade5b827cb913a08d5bc4f8b74a4b304eac655c52c9b96f2aec58ca98105ab2a604995e429a9b89d59c0fe15d632ae15a2a2c18991574a56f2dc0a916a31b4e61c2756729655c66c4d4ac98172c0c6608b227a564a115127ab3ade4397e1430f2ba8baa9a29216f524a5ada2fa1e54d0b7abe5d53d6d421d9f0bf16a2922cea09435d42cd4d204cd05aa521412a2ba8ba9514f455d352e4cf3b40af99a9e9432a2b78af95160c4d42b5510b697e33c0f258d4d2ae668a89a2b09022b24d4a680c6c594aa88cb85b97d654af983584b88588bd97e2dd594f42c43ca9a66814ac88c4afa588528b3544d127415f2c29a857d972ceaca8616e294274b3b5a19e294c1ada09919e57c8d13abeaa209f2d23a8b70b712e59d5f0509433164b96716e67a7a5c84c9352e205994a2b4d15443354d4dd15)
(k 9 16 0xb7033d75504ed02dc2cc358ab234850c596e2d26348d304d505595f1fc57cb73953d0bd9752d65e4d513a10e2345d4c0942608438b798d2ea5b4a11752de5b5413942ac438e50c16042544e8bc8284c165d6d5d4b54d42cc136b697d54432e59d7d1675b5430c5aae59c2de5ecb715f59dad05bca890eca95f15f2ce5594a09f136af8af9672ac67cc599ecba7a8a8b086a94a5ac1362dd410a88a52d6a09295b4ed05494a5d46e412e2acb7214156468418ab2dcc13542b2558991732dc166afa520572a41061ec5d1421ccb70fe529ca9e8398d78a769c5845e55116a9b82cd5161c2845f4a09ca2fa505752a2528abad60b097969cc12ea0c11f4a195a1420fabe9ca1a752ca19572d5814d40ab655671951856b431eb49915b45842c262d8114a5ac8d0529365849d5f55106fc6bccf604b5aae1855f55118750d350a1ad211a644b497d17d69d511a72ceac85cc57d95322ac8beaa2306b494a2be50c5457d2d268a7a8aac61675045a42cebea82604b08b3a52a68948529291cc534890cf15629c1b23f8570ce94a538cf23429c9b053b0e2525f5572dd7b05d49b0e65b8cb07496e2cc166b7b0e3b8ab57c1565285f4ab0a529d8707316f26c55862ca761cb750d3d067af633ea094d0cf16157c3a4b0b2a05c94ecbaea1675f4b0979535151571b232a33d731732decb819eb3ac6a18cf9ab2c60cf5cd570b31362ac5cccb96eb7abe06c91aab89b15618b65cb704e8b95cc32a428a5364a75ed3d5640b32945d4b5524a18b3829d7567d4116b17556515027455b162cd490ab10e1612be58cb70cf205f705594e21d9f504e506cd732c6538b990660c558d916432ab796326cb7033d7320d5718318715f2e6cb96e2e658ca718d2c2ab9660584ac94e55ade55cfb04d96136e5b82fa584a72ad8750c634dc8558d536456ace9e88a981058cc3a2ada8afb06b082dcad0b72962b4b3b066a826d754a54d5b4cd)))))
(br 117
(br 104
(k 9 13 0x15121c3044e4872fca508725210e59d410629492da94982544214478b6a529caea0715b455c21cc189719e5182ccb0b4e265512867685889c8af2944c811a2391e14a578bb1323785e4ed0bc946be99e62a8a0675515f49c8578c19675f40cd204875bc678b38cf2a25caeaa0823cb89832cc578a19320a35b47684b8995f4cf514f515114558c9c89d2ea2cd7f11eaf8b89691392d2afb2e17e1726785d91e2e44e8bd1ec2e4cf25ca31ea3d4a32344e8a29692c42fc5794a151274bd15d6719711e33c28c5c85f94a2f55107b0c61452ec9716313a514bf1450b12fa7a99e46aae0bf5ec1d4b88578bf2f5514dc1692c6c38a2aae59d6d04499a5a4584b49832ea59c47a72af82745f54559cc3a8614a5142cc1e4c13d44e8bd544874f425c5f5670b1132294c50cf5b417ac784e86545caf632c990972ae67afa13a17e2e856831b125f43d0ca13712e4dad252aa204396723d7d1510c52a2bea6e2faa2a721951872ce5a4af166af857cb192e5a459cb490ea182745cafa5e812abe97212e2a2ab856ace4099e3320439365f8af54426d3907f0c65f43d0b7aae4dc21d875a4a54f515)
(br 108
(k 8 14 0x9e93e5f8c18c1a8232a30672ada16a2822d55f1322bec1a6a2c657cc1a7a5b816aab93e17e2ec27cb51166784d4a496a2da3d4a198b32a318cf0b360d3d504b713209aaa259c7704d4b527c4caae1492d4c185a8ad15f30661c6350415a9a9325b91e07727c2629a93d0aba6a4f97e28228216d505753d416a5f838e4588ec5a82c18ac86658b504bcabe2a2524bc8c69952a2989329a83c8bf11e0c1b169a98d18c2cc5f97a9e96e4eade0c596e33c59a8218f16e6285b4e55054d04999a1a55bc2cee2aea2b272a829e84c811acaab25aa2a3020bb2345fa9a17e33cfb2f21962fc16325da70d0aeab695aa082da5b8b35bcbc9831ab0b696e17e2b46293a5bb2ab798318c1432aeceb024c8cf2d53558414d3144d4b893d29a47926135264bf0534544b094d4d49961c0b52653522abc862cbd29a4d5412dd37)
(br 102
(k 9 14 0xca82158d1696153d059ada5f45b56333217b4f45bcb08b95b58d3942facc9ea316634c79315142f64988705c9ca5149b94a534a28f526cb719e19e1365ba6210e1630e5585952be2eaa696e2c22e4cf2b45305b89305b9662e41265b8cf2b56d3942becc9ea2c258c4c56d5147d033cb916e28640aea0cb88f5f56f4c45f455c9307710e24cc18b8aae5b85859915916e31454b4ab096d4fc18a5b88558c2da5b82dc950b096e4998aba902a28b185b561515152d42b45f85ed612dc2f4c1a622ea4c461cab91e32a394274c55849ba9a2da654c196910e5b44294a33c2d4c194d2dc811574c5450c3976143112514bb21c2ce55c5697b294bf08133c32a5c4c1ade32eab857cacade584ba9122ae57c57c2de328c64785bcb492a0c6528499ca409375ecb74f4fb19531a5e40f294811e43abea0aea31631634ab0b320f2505754f4634292ba94d4a40b72ceaf8b0ab2cc83c9492c2baa7a0a69615f46548423c5287d13a17e3c8af85fb4a27a534a49432be3157d1942b25853d16d5148d0fdb514309f5dc50cb18336b7adabb90e4dd9f17505fadaa08b096d09b5d53d021c9b2ec628b321416f2eeb094b0cf296ab9675b459d4328c16f2f650d612bec38b7a6e29a2c29e8ca8bca9a60d4515f50567062b2a57ca68bb55c8f204ed)
(br 103
(k 9 14 0x3065e41165fa2a0b72f2a68b51792ea2d53531404f47d2da549962da2ce3e95aa09ca0b52fc628b18b69754fc5d4ca8b559c2a45d88516a16abaaae569da2da2b4629792a20b1a6a5aa2a4f41315d4b52a27a82daaba6a56421c5185f8a359c1dc22cbf2dd413944d46282fd3d0c54d4e52420870a355cad18aa89dab782a2c29753b4628b515127a5045a9ea05fafaa88cb8cb97d17aa89162d49ea2a0a89751ed63045ac65f85d54b0a58ba8ad5457957d970ac9515bc0cb5e59757cb196e0c11912fac0a96bb8316609753b435e62d632ea5aaae9a9721672ee6586594204c89716e5f952768b10b3a8619655d3516e14612e5b9433b41522e9615b4234be82653516e5fac259cbb9590b18fa59d8d0c192e3065dcb75b4be9962b8b088d1432c27684a83e97932d7d0bc96728c508585a32f265ada4096a2ae1f6bb82647d11a32e4b96e0b54c41325a92ebe81dc990972dc548bb9572de59ca33b42849a8458fb5342d4988264b50b5162bc92ebe8544b08b69611742144728c5b858422cbeac64c96a768ca29a0972d4ed025c584772d4509da1f49908b0bcada2f2be96a658b08c1ada097142318933ecbc96e4098a0ed25c4485e4b52826582d57d08b2c24d4a19da4c82b2cb935634852e545010a25d7716ea68be8a285b982a6af262858cbcafa5a85ecafa82314e50a594d314548bf58c18a42abe65cb692e2c212eaf8a28bf58cb705ed610b957d750314a116eb18628b757d4d0609612d416aba939314a2adabb828a62b5e16d2ea508be0c12ea5084589312e628ee1452a425c5096e1461024584c8a325cc52fd573b529)
(k 9 14 0xed2344c91e04ca8a5c95116705ab0e3b55723c930b392626abd8be8932d4af1350973ec5e89a847a8a7697e2de2c65d4b796174cbd809d17249aae57d350a6983584b4a8a7d8584b691a2c212e39a8a0975342ae4ba8a949da15f5bc625570995241951da31899584c0a8a28a60d310b1a8a9496a5b8a89490c510c2ecb70f51ca0b096e2ae5348f395350b3aa25351515c14d15a0fa2b4652dcc50b71627a855d152525e809745460afa2b4284a89672ae8a8c15f54d3145bca283047d15abe9ea22a534bd265790bca8a4e42349a83d8b798718c5717eab8514c38c64a417d2345688613528a468ae4c8ee0bd02a932bc8f64b8af84e59755c52458ca49591a355d355bc15f132b79ab4d450d15306b092902c6b799715c7d0c51612c64c91aa296e5a8528bd02c24ca6abb85a83182b93272b0e3b89a95128a11a1fcaf9ca5dc1724296159c970afb060a29752dac190216d60d315bc16f0ae729020bb5bcad61c58ca285a85096d394810b78fe2ecad5dcb7504cb)))))
(br 103
(br 114
(k 9 14 0x9a8b0a8a8982ad6d28a98855d453d41592ad312524d433abe96111315e58c4391aa28544f522616726a89ac231629a524f514929a6683e94929a335132ac628a916ebe9610992c2469732ae9a94318a2dd4d19aa28cb8548629022dd4d4a4a76542ac949450ab2c65645f432c8d14214eb1a8a5785698d2da0fa5582a2122b7a6a55a920fa04697d2bca70b6b1a539965f47d1c46bcbeac6a2a261495b4a285594e668a88b18ce97d0c515a3e88b5445b4bea92558508468b16f41462bc8d08d5f4cb18d0b765ca196d2d5453d56b0d50d54f421c5f83e98a2cd450314790c558d4d27a5152913d05b8b35d415228cc5166a6a5214329c0e2468a92cc0e24688131444a8a669da2c21666a82a45099603eb169a8438b35b4b551416750c2dcb3ada5dcad16629c29cb383555f21da70538b3ada5dcad5eccd0439592c6b6858d3d091163088922568a362d6d29a558196d888d19ab697529aa28534a916e5ad294c4059cb6ac65395a658a894618b29cbb8b517d18b2ceb795116758c7f0b697d332544ad1325348d02856f5dca88ba8b52f6c58565c758cb72ac2d5453d541)
(br 118
(k 9 13 0x1aa9a8b50438c098d2ea285794d49e9821955ac628195584994d450455d355d4b5094ada2ea9e8ba81ec1945a916d3b025ad3530563135058c8d04491a5bac2548ba82a8ba0bcada9a84584bac6469aa1815849a8bc8bc96158cc5264b5514584ac852d29059abea085b93d2dcb75043c96e9e92a27a53ac60b7505595d420c3c975314598598538a916662ac6948599aaa68a087927c51aea4fc6aaeab19752e45183b98a17228ca767c3543155f4fca494d4a44f49094d29240b6a1754f4354ba84f8a32ea62a52b9ada17e2e4598468c515228c20c428a329d9f0a313e2a4bf166b694318a408314790bf0b390e538c54fc0f62cc6294e2a5635cd453342a23342daa096a51815a5aaea05096e60a7a322285352e42f2428b30790ba8aebb98a16623428446946173284b70835ac5d57d62ca4906c0aea4fd7716b58cc51972ce2c6be95950cb50b314e28ca1820c5990a28cc50892dccd5141574d49e9422dc25c4f4a69424985b8991722964f49094241855c20cb762c2b4a18b71664385b8c112131414260a6abb9461722cccd354f5094b020b6b1aa08b08b19669e99a27a52414214e62967534a4a520811ea26a5ca825a818a3ca9a2c257d3d15f16ea099aba84285689a952b78c503045496162d3d2ea016cb32344b9912a45acaf975305352e5510911522d44b97302d485564214a965c0a13545cab20a15d56f2d62f22d45bac69a8688d894d0b3584a90b3334135205751aa166b096ab68b596f1752fa132c08baaf2b3816e5a8a95e56331469c5d85bc853145c831659d6110a4685e56b2c659d412a55151513)
(k 8 12 0x90850d7d28a159544b19454d48b1390544af5142dcc8aa22a29c95e2f2564c14d47d05cd4541c5cd5722d6b06082cd9111a42aa2171234be85457d2bd45057d51085564b3a7a0f22356d4e4d108d16331659c9103e92227c24459c7932d4505b4ac91ab38b70ba95a11a4d45badac5a72159316428468b5a6a2dd451670a59772349a8b75b53928c296be967040adaa285b8b3a86ba99aa089e9350b196e16e4589a8a88fe2dcb33d417e16a5999ab0817969ca758c69599053ab20b729d3d29a668ac93d1414d4668b544ca591a4c4a09510ad4d458cb3a7a08d1634d4a71352dc2ea4d5415dd6f0b30ac88b65c564a8ad659c16ea885686316ea0ac653b167a9560bf564a687da7a26a08b4d56b05b49326a5688b07926a598af94d2c662c4596ea09ea0b71564d5410b74f513354d9)))
(br 101
(br 116
(k 8 11 0x4b85a98ab88a18e526415e2b96a5b8a89ca1622acc50b72a22c65e416eb196a628b98b73957d1f427c59cab0b9b2e5bcb70ab0a5156b395705d9832deb996e5a832e4096e59d4133405798aa28cd5e4514334d50cd395415342faa894d0990b72bc2dc5349931466af21452e6a29572a2be8fa2722a244d7d23413e2ac5ba8a66ad60559715e4caab22b29c84b825cab1326294316ea296a8a81cab19721510b796e59ce556416e59ccd05295615eb3860d6725c584b7395635053d)
(br 114
(k 9 14 0x306b6a624a457cab8abac69a85f4992da4a42c69496e60c58c372b693516eb0956a285bd6d17d2c21593544c961235451632ae161235454d40ad2049494518c2fa26a5694d44c7a9322de5e866cc1ace5bc28a46b3e16d306b389a84caa2b7a2629a544a28a695128ac78534a29515f44d5a569d632ac65cb78abac65b94eca84d4a48af1573d42e4544af58ca68ae16f5b458caba6a5a889858c26a31a26a89495bc4d49e8cd5845844c47a8e629a54498ac617d18a4d5512928995653b0e1635f49482bcc385789941c5b5675446cc54567515830a29512ac4785642acf52daa881aa2859d18a838dc97d2e6b3a8a5781fcb9a8a292544af0bda92bb96ecb837655a6a2f4bb96315723c5f831498aa250c262a2aee5bade2a228a4a59730e2925659f06325228a4c95e047b3a314b3931544156b7961252a4831823462b2e284ab132a2a2628a2c2c3957286b194eb5820c4597e1bc28a4c82ea7a96b262bb8af2ac7f0b799710c15e58c5bccbaee558fe3b8a29290f52ac28a5b5972620a55b4b0b4e59c262469672c655b060b911e3d858cf52ee4c83d45cace5dc2cd972ac7f25c2de9894320e05fade989975dc172b19770b1b4e57cbbb0650c2bd7b2beac96928a5b4bbb2e4b82ea5f5a72acd99770d9857ac6468a29525dd831591ea514d98bdaeecb96f59c5705499a1ea4c84c831ab194318c4c88f5bc5d44ca8a4a4a505d4a893f66cb78fe4d450d9f14330e1a163c24450b4e2647f0428ad142d0899235632aca716b2d25641fd5f28a2da346b78514989595bca771c4c4af0b7966284156ac94d4c577098ade1315bcd9055a62262c18ae0be98f2ee346b7956e38b796b41c7f0cd0ba9872aca294d1754a53129d632dd41)
(k 8 14 0x17715c0f222c57514909510558630ab65c410688a32725148508d4843144e49095159c23c628af9452425456765c7915caf02acb75145bc318ab16715c204b7504cd0a5014e60d632a29895a9a814eac99a8a8a094b14e2625440f2baa825689a94123411aa89750a758d3d3d465429c2ea3ca825282d49eac6564a896e136564314504c394ab194e5581312b5512b253a269a8ac85653d335150a0ada6349a81bcb34f408d2951333e478a08af9632a2c38a893d2ee5b9670b1a822fe4c4c3a9213511a5696d042a6259d3d544a72acf55bc1665e53505595a235151410a696e14d29cab4545d4688234ab16e53a7a66ac22b25345b4b18b74f427aba94d26a26abc89aad609f18c468c18bbade5ba827a827aaf9672ae478a09150b1a829a93d2dd13354d9)))
(br 95
(br 108
(k 7 12 0x2ee558935b4e50ab0c5aa2524a71512925b95624cad4d4a685d44cade2d45653d29a4d8b08d50b69633545b9755041562f56d0a72dc2c2ac92a0c5ada7d9aa9e8235610b758cac8b51a28a99a12617a17a4a8e502dd7b504d54f40994f5570b52f2aca2a0b696e18b5d4b095a1226aac616b2accaab22dea48628b58489320ab4c4a72b5514d513)
(k 9 14 0x5d45d4a898205baea6097208f26c1392eab693a5284e90e2dd4514d04d96e16723c8151427ea285653d0aca7a27e53462c9d515732dda514d2ae2eabb96314b0795349eb6a0c116ea68b08b1aea9eae6bd8438b094b28ca68514bb29628a5256f41c5343c84994d4fc8f1824d92128a2dc4f4a28bb30659861cab91a21c514b73ec306a294d14658c8d13627c20cb74a4c55cc0a32e69fa522ea5853d0bb90e5345dc9498329a518a698323c5dcb7515b55b4cd05dcb9a522dcc1ada3146355104596d2344d421d59304b901835cd455841572cd734a4ac9415b44f44f56d0acadeb996e6689a89a89a96aba85d4949412dccd13518a1791429a96d18ab9a8a899aa16e08b16a578b75642bc31457b4a04eb1a5849754545076a9a1022dc204ed13e2d545040840926a2858d453b45a8534891452d4089106a2ae67696ed2816e7dab258c584ed06a8c53ecb18b09632b2604ed5345a9155eccd3a41423b44596e08717a5b8b589aa8257ab226a89825d412d20e62d4b705aca510cb0aa216f5b4be97309369c2a249a9a2ac0b72da5a8fb584b594160d3551414624ced0b5a921453b42045594ea88499630933b54d1cc156a494d1294c429c2ee29c458e62d493156a295e6282ee1cd4d28a5b85392614e3b44f4768a71311da3996ed2811e1c5a74c416e3157305acab172dc82748d28224c55b1a9894e038a625e94d17710ed385dcb392629c18d6f1ccfb14129a27a5bc27ab0b06b98b78b0846b72a29590794f5b53b56d05ccb74f45349e9492e62925ad3129c2b2534be9695b42b252d6d29a989f62ee58c5bd6d16d14e5685b5772ce29d315057b334e5))
(k 7 13 0x21c13e21cb91a2a28274a717513f2ead9aced388f16a1361aa2e860d452d56d16d28aa190e668a28628af97b4f4a299a7489a94d04991e09b23d3d334d905c89c8c191268a8a1415d4bb89e94d09b29a90ada27a1365344ea8ab999a0b5087275450558d526ebb82bd594f45045ccb5514cd3a42f443815621cb5564b48b95145345a98a2da4f4a685d14d15a4f45245e98329a98af6514cd394b7)))))))
(vacT 135)))
(vacT 124))))
(vacT 151)))))))⟩

theorem cube0 : ClosedP 1 [(145, true), (123, false), (103, true), (163, false), (171, false), (131, true)] (rootT 1) := cubeAll.1
theorem cube1 : ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, true), (99, false), (91, true)] (rootT 1) := cubeAll.2.1
theorem cube2 : ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, true), (99, false), (91, false), (97, true)] (rootT 1) := cubeAll.2.2.1
theorem cube3 : ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, true), (99, false), (91, false), (97, false), (105, false), (101, true)] (rootT 1) := cubeAll.2.2.2.1
theorem cube4 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, true), (110, true)] (rootT 1) := cubeAll.2.2.2.2.1
theorem cube5 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, true), (110, false), (135, true)] (rootT 1) := cubeAll.2.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1.H3 := by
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
