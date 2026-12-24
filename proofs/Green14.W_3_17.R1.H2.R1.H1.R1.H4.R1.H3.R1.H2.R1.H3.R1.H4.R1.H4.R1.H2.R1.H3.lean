import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Branching certificate for `Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H2.R1.H3.R1.H4.R1.H4.R1.H2.R1.H3`. The lane checker on `Nat` bitmasks and its soundness proof are
adapted from the merged `Green14.W_3_15` certificates by Michael Siebert. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3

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
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, false), (67, false), (55, false), (193, false)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, false), (67, true), (193, false), (181, false), (205, false)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, false), (151, false), (155, true), (99, false), (95, true)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, false), (103, false), (115, true), (167, true), (99, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, false), (67, true), (193, false), (181, false), (205, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, true), (91, true)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, false), (103, false), (115, true), (167, true), (99, false), (97, false), (105, true)] (rootT 1) :=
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
(vacF 91)
(brp 67
(vacF 67)
(brp 55
(vacF 55)
(brp 193
(vacF 193)
(up
(br 181
(br 148
(k 9 15 0xc38832be6381fa74ade5f84247ea7e30498852afa0a518a3b5091fa1972127da8a5081fabe87eaea51483334df11b1455a457cb316d28a9f8ab96928a989c61ea3dc18e7e8b48fb2be50c9fa3a28ea29c20c7514e90a199747404756928a41b8e23a8e3dcdf2bc28aab8f70609063dcc719607ba86b48aba624fce302b51d3042d2868b4a3a515310b496d28a41c609066387091d0539f643cafa7e32e2d2515434c4e31cc28651470870a3a7b8cb8ed474528f11ea5382a4e151c3850732c23a515691871451c27d90f2be9f8708ef2da50c61c8e90a989c62f87a8f70fd3a4584b687b997514e11471ee6f95ecf84c47aa924fc2d2418bf23e3bc598a28b48b33347a9c6238524a199a3d42da61ce364c38c6fa7e05d8cd2cc458432c2718be1691972ae515311824fcdf14316d2d2ab99738c7329c2e65856d06fad23d5430604e11de0b52ccfb475491732da0b3384b69f6a29ee0ef2862bcbb41d8b055cbaa9250450d250bf514bb17309fa4a10a28d452fc224c7024a4e8bb5cd451e2304cb3b40ad3154523a3f4cb17e28a5c8c71a94242fccd3b428c639ea0469725d9ee196779aa02e65d9fab28aca4a66821e658bf3141f64e91b1ee7785d8c73f5453a4169695090bb3f43ec7691d212a28b496d1495943ed4564cd483f56528a2ca515731455a4cd0594629451dcbb196879c213f1f6332484ba99743d6d0514a52a4092ad2485872ea46c83334ef0b6a1e604b48418fb07dad28e876a1ea29c205d50d61d691f6a19c6bb85d55f05d55732c63a8e2ca3841da57c71a3a3d5811e21dabaa9216d55ca3838ca52a410f65cdf17e51cc551513)
(br 112
(k 9 17 0x1060815a4455135bc26a5156f23e1455bcb491f434cb15122a5a48a94526a1454c58b2265a50f22c41817cad112519c62cc15e5bccb0b49065cccb85a48a99320d4f37c5984756938c11d514b790d32c32623629eb49972e65790610632c5b0cb906399be11d61ce30dd470514868e62ed9723e05455f71cdf1662ed6f05d9350dd1cc5451327e879c602044eade584869f65d86650f32c5a468455c68442899292a293a4fd0f38d7705a4b995e658e351c5dc17657ac2037551584869152eca3b861cc4348a89a93121245437d1d2bc39ea4943196bbade0a89491514c4525775950f1414348a91d38d871dc0fd13a13aa29322f8b497315743c584a7b860a913a61d7705449d43d135bccb1de1cc10f1155a55104555143cb9aae898294b4a82a7828ac293f21a4d4a51694c428ab99512d24fd151ccdf09a91523a6c85148a95210f282a282b239a1e8a93a13a474d92642d42d2545311cc21a475691691315250f22c09e399f6568b49150b486608aad2198535dd871692a261c11510c99292ab84589d44d0f32ce329c165062aa28e857a6ab099683838c6f8a3474a085d8514dd1450b56051d0b51be2ecbba2ab488da822d85151b0c58584b346d490b3142a2a3a16d13a1d266a8a8aae613f5440bb146a2a126e8a8a6a0b55241ba224b49c6a28b4828ce30af31628d4537551474fb3dc04a88961d5121e358a094529e55c4e85948aad255d87187544187454a88e62d28989884caee5448994e2bc54428a615af5a54f51c2d26e9510b4a82578b48b4abea7a3e22a4c45143f4a291221219b6a551455690732262bc539bab79060e206b14e2da9e5d823ab495f03749929d0f1cc22ac394515f28a748a321e358a89150a8a2aaf94510d28a2d42a2a78a7455690cca8a5442251b5048338cc7)
(br 94
(k 8 15 0x8e9ee07328c4198e0c12420e61f43fa127ba1a17e0b79ea5198e13120c504a89312fc598bb3342ae848f509a9e2544b932ced05c9962cc5d94720e0a8aca4d5593dc09295e2e5592621511faa3a264198e7484d47311d19a868474a720e5f8bb0a331cd90ab89a83ea3a78855d4f46cbb1572d2659de2d2041aee27e1315d53518b1eaa88be15165c5f8e617e5a54f10f2be898ae0b5234458a303f94620c4599a2a24551311d571570f519aa8841a7e0cd20d770f506caa22a4a187f2b42a46c93239854819ac388e0e67d90f50c6e42a4dd2c2a8855cbf1f62ae87a6a2f8398ab8370fe41a9e2ae2d422aaba1e8994e2d209aa623d5af5444d5770b49151931255a48a8d6d7aa22742d2a8a364195f53c2623748a906898a18a09130a1acad794711110d750898f53745a487a622b2474989af2260d7906c8a9e8aaa23998e2a250406e946a8969474fb3dce3)
(br 184
(k 9 18 0x1252a24548f9ea1ba4545bd3f4245647a8748f51728f8a79762a25a48a8a8a9e7198e21a10d65d091ea292cf91355c24a658c73161cc89a0e0909154c4a29961f67b839a0e31c334544ac94565c7a88f8bb0f528a1cce30bb61cc709a9252ed070b307aaa252587145292b98a290d3ecf762c1ea434a299626a7b8c70cb8a29ea658629350fb2ecf718e6e8514669ee32c639d218b0830ee39b2e29cdf0f50fb5143ec87ada57c5d443d451723d53538d9f08a9be0e320c5f463d692fd570ef0cf969322e59be1be7d9af51d4f0c716f0a28b920c1824188b29d9737c08aaa246aae4d4a38c738d130fc10a848a29353ec6383356f2125f886935086ad25cc7da8a2de30ecb97d2862de9aa622865449a8be9472a262a126f8454b50fb5147a8a28cd2623f9c61ea4242e498b2e2be3147ea7e0f52d298a921be2fa5cd570ef2e626a65cb69f67b85d47331d4507da6a0fb2d2a29311ea39a8ecf8a487aaa216d54486b2e0f52624191f07a8e21fce311f0e30a8b0e8f89a95128657d6f20c37175374929431fa4d4afade38c7331c109545352920b4966cd8ef0ef32e5b57310d1512fa8488914a7da8a7b87b8bb41d8b020e63aa2524a29ea3dc1ee31d452b274832c7d1f66e820ca299751c1dcf737caf0f10af943684a898e1dc33e65c2126eb5ebe8d095132e24a43465cfd6bd6955c0a31e2be867cdf1de38c18acfb864343c5af5a4831f6a3a9e15171c5f8a2aae0c55449a94e2ae719470dd1e218a14520cb99fa26a314a737c2a2389c6cba26288b08c710d5648393112153c18e4955906fa2a9887b8c7514af0be8dd32c7784fd0f236454e33d43d47d89a9e222a304df19d22a1f6869b228a1474c4a88a3a8a518a8ab26ea1219631c152304cb18e6e8e915707317222a304a765cdf0549ba454e344c99)
(k 9 16 0x1fa454514ac9d20f751454559354564989453741152423c50d2a2ac8605350869be54471a2a9885389a8fd3c465cdf434788ed1fa3dd7309a97555cbb8c743c1968aafaa29721451fa3c8ab8514df29ca3ae628a78841c65d15544a483755718ea2a1e8984d55728a28a6a84555113128a2a2514a35f4ac9ba14526a7b86fa8e7da120cb98743c838564a79b2304a728e658ef09f85494e879c67a85d5492c217515e98828c7315e8eaa227e5642ea8e884a4aa8847498aa2c39453c45dc2ca5d51d3dc2a23bd1d51c16617cbb985514f728e848578b32a23045442a251865d9930aaca8a6ea3ad28a38a8a3a08eacaa8a62c39f614955c4c47aa7e15715ecb814e4c47337d4701cc9d314f718ea28a28a2ab20f7515492840c7515652b21ea2bca2a92c98a195717932ea2a4ab984247eade4fc2123f56524aa886e99d0ceb326b5510dd18e2ec599faa2a821150c7565751572c25dc63a8a07765caf1452ea1bab78a70b2952719ea01cd97544e344d0f72c4fc5bca891523e7a8584f90b7ad2a48d9847db372d5116f4fd1d16922a544374b4a82037d691b2e39c35bd3f4240961ea3a4af71c5f8608a89693743747495e2d2a7a3e0a89691ac5fa9e5d81af544dd11d5a58b0a89692b26e9151cc46c92856575454454b4aa2a79c6638ac88e90911d22a8983d484b6644d91063b4a11d695251a55f58b5442267e8f517932e31c27463a3e17e2cc5d8c75bd1d5243e47895122a30e18e609513d437cd791530a30ac5a3a0d79becba129aaae043d7510f5459732c5f8c70a893f3345c99f21262cbb41d5f)))))
(br 205
(br 166
(br 113
(k 8 12 0x16d316a896922a15f30e639473ac15f495511511328a9ea2a25a48a95f24a6397728e758f50af98e51c46c928bb8f71fccd077aea7a852cd928a2bea8915384376b40ed5455724245425450ca8a8a2f22be6fa2a668a291b0d91522f255d4543413227579454e10bb97943caf8c395f454f5604514504ba8bc8a1aee5b4d51435142da5148b2ee9299a15f46ca29ea2d22ae4595f15f5d4eb4a457ca0aeabb8a72ae0548eeaf8ba96950d8715f18e55cb4855d515151b051cab93aa28f1434116116bc87329c30e398eb37d151690830bcadaa28f12be4e88a8458eb5a5870f110616955ceb2be18e29d8b5452529408ab029b96957d13)
(k 9 18 0x3049b0bbaf213620c39a62669130bc9c21515e48696926cc70b98abad25ec5ecfb1cc2d2b995130e4fc234b490d262ab9366f83f84a4a290d22a708a88c13d45f10d26245455c9fa8a4d8234b4ae689996028d454dcab8529363acdf16607a92ed384e91b27eab82f2a59152ea4e93f0f527e4c4f141ccb0a28e137c0f26687d89511a6c8c385b498a522a24a49fa8aab9be4d86085449a9791e4d91827a88683c9292a45148a951274e117c2a261cab8f24fc3f83b9824d91332c364b329dd30df26e1c20eb3b52131c50476a0e1370c11cc9b0669da4183649b22c22a44c730ed1693848331c1b2a291b07ab0e5dc5f05150f21ad39362d23b51332c1732f68a9c24c422a434435593849893617527e5a57344cdf29dab03d4d91c21ea4c80a34546c9c24caf219a545410d90dd2a25786c9c27d96607094e19a3d54120cc7061d430cd55c8307d9162a2514668e120c53b160b6b0e2f69b906578b68e10e087f1de528e155c9f8294668a727ea1839e4594a628ef115385731ccdf3dc3bc3856110d2363c421a4d98e3bca70a883a475b52a2ac215118aa2831575435590659c23bca70708514e1434cb1d645af20a29c24e8c12423c43347a85fd2126c5198e3ac779da2367d82d2418fb51477829c9b9063bccd0c3a1a2e65a45a4a7454e114518e362b4823545262909371151875b45d49fa8a4c50d26c2c2565372bc584ba96922a3eceb37d4709ab02454604bb9c23d4988bb88b0434e132c5f0c70e15a4779365386054b0e12e63f5450e115f3ac989455443ac7a851475996a38f722c3d432c6398b3847794ebc85b55714b1d655d8106396d302668c29d69085b54b04198e2cd73514ed0bb86694ab485b5872bea88b49770b4ae6b69515154105a4b33dcaf9473ed1f))
(br 148
(k 9 16 0x14928e30242557242075b228481fcb90658fe8486ad0919ad0aee066af6bbaae1de50c57ceb25462a8252dad286484c2a1244d61084a8250ca39575b42363048399a314284bc9471f621eb689fabe75826d0f44c0ef25ca38a752c9ba12acaea1095642f2107334759da1963bc75a12acaea5b4f50df0a13ac7a8a398b050a8e52ceb5a40c098551cabad2758f55f43b4778282bbad255ceb1eaba8758d51de37c17f3ad212865055f0e11d61bea3aaeb69fa2d22b21874c4acad2a18fd0b48b4a6255c5a4a5957424df3141c63dd690314529be14a71865cdf1c66aad2a3838c37cb5051cdf334848f7355695056d04255f11351cacad2169564afa7e1096942f2425975a4385590cba1238471abea5b0a0a398216a27425cb495e3355914716d2d260a1244c29651cacb2e5b451d434c4df02fab4952669c61be2b25b50922676aea86865c1ee65d7d2eebc815a7099a3f4bda820a73150907e9d62f26f8e30e35dc1becb86faf65281faa09092343148494a70a8eb48718242b697d3321d6baa1e6f8b987e97b1d6ba8bb85ca1e4c56d0b32f665c4d88f9d6be9da1da11a788ba97165c7096d425570ed13a0e626c4e97e28e5a4df0ed13a17952cb493f37d9705a8a7334768b79770b35cdcf076a1e14284b2e708be8cd2f20cb17ebb8b307d9325d4eb3b57b1690ed42543565450668ef05293f1cc2ae52c9f99a14a4fca5a1214a4fd4526cdf29c1e23042eaaf8a28c1564b4aee15952ca29d6658af95728a16957c16920c9714ea58b496d55d8b0c39575a4212b49593044253f26c28aab85d5572b2a59d66fb2e28a2ee7a8659451664fc609da28a564e91592da4fc0ad5a49f94e4dd8b055d6929460b3e6f82aeb69522ae7e82fd7714b31c1525d47ea96ab90267ceb5bc2ee2962eea2ab218b3bd576642863ad6961c3347a8a196615216a3345499f57c1fcef0a718ea194a03e8bd3bd4b3ad7538d25)
(br 112
(br 154
(k 8 13 0x17722a17936414ac98eb4248aab25856f0c28c5264ce8264fb374326b7863ae607732c638e95dd0d03c8eb2124c8e93b431c3ad0f585450719151b26387b8a298122a424a710920e3dd970f70f71468a9075e42b4888518e198167488b22109302ce9110b32bc838f2a3ada1412f21b286a8a16d5e5150d91be10d5e5d54255952c2da8a85b4b791538c1cc878e65bc759166647b9bed18a3865d813647e8b895f4558707588691f274605995147e9da2de062ae28a8b34dc5b55f425570a5957564375610b306ea6eab8de98552d7119318e22a3749895e62c17a3f51516637498a262ae23e639d6b78bc8df11642430262cc76bc37431cbd1fa37c4dc7195a3bd8557d51)
(k 9 15 0x86af261d6918106594e1132624e932bc831ca5171334226b893a6f8b488d881146d689b95f18ab8a12a885a4c72360c58a1294df0a731d511791090a70cd51d695050d1ea15f08d9beb8b0215f4dc31d1b4245cc1c65ab46296bc8af94b4255906fab21872f2a59c65a48d8bc8df43531455850df32e44c6648694a0668c55a50d06f98714aa385387196aa5a2a988274fd1b2604b4a9221221a7e843cfd212b78528b55a54108506f97928e504a53f4614f506594e0b795e3156937c5bd09455515b40dd225692da58412ab49574fc55cc08bc8dd4fc14e6f9fab881d2214cd21ab4886a7e2d27ea8204fcfb212bbad255c27e6690d5840b99bee69793346e86f9092f20f228c950cb13f37c9d4355908331614e31ca90585774fc7eb3216f32e5cd59053a7eb0a1aa0b8a05a8df3a45e4b4b0a42b3a6686150929229cdd1810fb0834259d1d286851c86ada43451cfd5e484ad255c1ba3ec8521aacb420df1f6424ad03b9792d44344d8b92d26f8fb3a421e5a4df1f67eae21853747e90d053837cf718e5798b5a54b18519a0e286ab216d5ec374b68fd5bd51504a516d2d25847d81bea38f75a4ab9614240fd43c8a8cba1a6f81c63cac23f4fb06eaa2585095c44549f8eb07599a33a3acdf68c04c8f2578a33745a90d3ec3745a50d425591611fa2b229c9ba1e16684865a3e0af51c5384fc52a8e6f8e3435412340a3335592c21164549f90d26c5ccb48e653852a6e2e6454f737c2cc7e80e6bb9c6869f618b5bc8d80b99064298e2cccd47c2d24fd6f0c75cd0d5042344e84e8398b33dc9b98a2da0b326437c638e2ac961435096b4212bb83f462b72a385e487adea89731911776141e47eada10f5dda155c2ae5691b2a204eaeec0b5a11633487a7eb0827e1e484b0a52464446c84b0af684ea1a4c8598c73a46646653f09d19ac0909585593b545))
(br 184
(br 94
(k 7 11 0x13f098b2e47d8724a4253555c2122fc74a6a50c9f826c7596931c9ba82af85b42ea669faa09311312da9aa96050ca33ec50d3143457c6293f1c68a8718694d95e4ba8598bf0b33ad091f69a83ad7522a2ea6096921292ab21793ac0daadec5aea5f43f56d3d4424718565790c7424eb45444c848639573ac3163eceb226ba831d133a45e4de855c639d684ab29a862ce30cd3a455ceb49551)
(br 40
(k 9 14 0x15115109b4dcb991b15144d451134d42b29a9454341c6cb8719310e313675ade1151faab95f2eaba9363ad572becb84c5133163ad6f1133747598551444d3505bc51a269b95f4555137da305bc32eab95147d353ac4d4f508a90d06fb2e9aaae98b0e1456a4e088ab5a3f427ea2ac214b22a5b53557c16d52d1521a1435f486a8aac88a96d28a0cc9f2a293530ac58a293516d4547a9d611526a5156f2be13a3353744d515e45645d4eb05289b1e49f8af0a19c632e544df29c4343744e95e1ba434a53dc58426d514dd453ec29650c98a1a06aa3e1ba1465a4be9be62aa20eb52d314541baa8830aa89ba435752c22da5f43ec4e89b19f314dd355451570a722a3ad512da2a2be86c865d572be6f8f1435354241432ee66ad20d0b5abd96d27eb083f5452da0df1c6a2b2e1774d43147ea8ab7aae1a117316962cbd8b48abaea5ec9b65c3149b9355bcdf1993a4758b696f38d59143056b0a5b55715957c1fa1be56a8a564b69361876149fb162de55ceb54525)
(br 76
(k 8 14 0x47cb79811811fa7a86456f11530a3ad974243ad49038d9d454868d29750ba9be61d9721216f275814d53103dd97075aea7e93f37c172748eb1c692826cdf1d64c43acb91971e49fa12a2830e3ecfd604929150c726e6e88d3028a97d0c29d633a3ad154d50917b1155bd1308ab2e22ab78c991530abe83ad090be8fb424792261f69f9ba0df1b21ba494bc91531d6f0b955cfd51551044c84aea495410cea2a495510a888fb527e8dd0c122a15765c32dab2de4559d4247a8b795144d3557c4d46e9131251ba8485dd430bd9356a4879ba1b244d0d515610a888d18a8a82de6ad812a2425351092264c4759252759d09b0c144c0af14e3ca8a304fb22a04bb0a36a694c2a8aa8a126e818a65d851d6a28314a5b465e41d6bcaa28a8609091d692afa28a16f4844554b57c1ba1b298aea34264cd6a8aa1837c28a6e8cb2bc9886c8a726c790da9855146a4e4aeacb85bd4544d3543559)
(k 9 16 0x2eebaa820d5aea5b5413d41aaac9414340eb2b5090a59512dabc85fa12aca2a1be1592da62cdf65c3a426eac98b27e6fade28619aac831d513d4e34943ac849130849135441d6abb2e0c75451f6142de31d0f2961095bd575dc8386f86f9d644c37c5fa128aa6a2a23d4374b48ef4c447ccb820ce33dc9b82944d49b1ea6c83c54522a544a591338ca75e45b489857d130b918e75aa22da90850d314342b217b2de9b8afaf28996d5451504daae22aac8c395718e758a8a269a8898ab93f65c31486a6e11315e4fd9728c67c9f89fa263ac7707b8ee11526c8994e1515bc9b29489a6e2f64fc44cbdaa2cbbae2e635ea587c89b13513652a6e5c8a19735a54537c21aac8eb1fa27e1be5386a82f95e18a1b26e90d294f71514dd453ec44c7587e9452daa584d46e96d5156107eaea5b444d3557c1c647cf50c99eab68b7a8a44d51504185544b6a8216f12e4dcab9be3c42de759ea11a1e44baa232eb68ba166c594337c5f90a2ae50c5bcabaa2568529971575457516d584dd032c972aecb863ade18e8f865c830be7b9aaa28a18a1ab24c4a085bcab8a537c1e4d95150d057c44cb698a6f84e85698e75aa20eb52d310b69be3ac52cad062b2e0c520cf73554545432c788f705dd592be65dd515f6a4c9951364137454608a526c14a31c9b76c22a5e53735ecf8b7a266f831d6f3ad3542441c6381432ae4dc9f99a2ae50c9fa1226e4fcc5a8a4d9be53809d5155927ebb84dd592da5149f8c3b166fb2e3ac3d41592fccd0c7514e9065dcb326ac93f0c12d24fd8b1352b25159f37c15117e4d98e55ceb5bc5145a45b55766450c4d55928aba855ceb544e34943f))))
(br 175
(k 9 15 0xdf604848cb92113f1812123465e431c6aa12acaa28a865c8a8e35646941c6bba9609765d695050d6143ac718df063a868481be3150d5641daaca8690861489a221872646f9d6c08bcab2425151ea0639ba615093b5510cd1d642489841d592265e838c334b918e2eed5a1e30a5bd093d41d6bb9133f5415d418e38cb521237c47c6f98715952d21037ccd2267e8f55240b918e7a8fd5d4848848cd21a3f54b0669aa2f435465cdf1c686ad2a0ada13a484b4865cdf35a2f476aea27e2ea4fd690b798e2cc5d4e327ea085dc7489b9beb78304ba9691cc4db2e1852d26f8c2969544e356438c32e6f8ef16938d4b0e318ea0ada66865cb795132c1752a29bade638ba9592ae30aa89c67a8294df0d919637d6f0d91e22d226e25d5937d974252506faea54425c839e216d16f4344d9be3a5150e91ba3ec454df2bc30262d5130e5c8f165c30ea8a3e0c0aa28a98e19743d070c296d2eacb8c096d4448a8584b6b0e2b216d664c097276a3eab9d60c3996bb8c712555c614769af24a24a30495544f51792de4541fa9baa28983ac7f0ab99604daae8a8eb37d971770df4556f42535)
(br 94
(k 9 16 0x7eada424989150b50b30fa5e5750eb1ee365090a3aea3f45d47e99a1da4346ea12a09210b518a32e5e4c09094d486a6221a109435410424b79d65c8e318e92ad2a589f909189065cb79d638d892223bd751da5b53110905f88491108b28d9728e7582de759462125c8e34c5754d5570849135d49082eaa3a1250489a1a27e38c5dc8493f5bd2526ab08768494e362c7a85ca620dd1e23aca30f12e50903746ca1217e55d3126c4c417e98a6a4958b0f12fa14126ac5884b026388488ab02a39d611531ca393702bd7d375091353b5135bc494c09131134d5610c72ae063a4a375892fa84815a539c698ad21411f6758d909890a314ed1091fa7a85383ad1155c18eb7a8292adaa883c57904ca1216f28d512da0ef3c466851a12baa820b49d2364b69363146048497550d0d0a58a59d61d66caf21d6365094543ac3d45c9091092f23eceb65c52cf12a2758a31b2baa82137545791f60a11cc3ac85424a504dcd91e2848fb6042dea89412128985bd4b10d1e24dd090cb9e21c63ad750eb4244254b0deadea8a823edef0a8b461c63ad790eb42442486b022a2425136e535028cb7a123c42149b0e23bc83b5a65c9f8a8a26baa824c45b42a2758c55d521075a120eb5d4609510eb42597109604545134d4ed055ce354431cbb9375bc27471b2e1372ae718a894e30409b2fcd91c63ad6f0eb1352a23bce3182cb86e1de09d544609d22de7583f8ef38ca549559)
(br 176
(k 6 8 0x544545094849f9dab79d6425251ba28631250d092268685c8b78b7a1e5f58155ceb15144d350848dd6943acd51dad0879212d6a4abd86e93f2eea1837489b72a8855ca39d661423e759510eb43da74d545)
(k 9 15 0x8a93f037d15624be8ed4c41be8a93128a578a28a2a7e32e26a7ba62c588a9351351fa4558124a1065fc21262c831365f98e17f5149888ab02a39d61314d4a3815a6f8dd45537076aea14e878c9afad3a2608ab028498b1354c44447697d1151da375090cb96f62c2223eb021971af30ac09b92e45f46290d28d094d40e321a6eb123522126c5973029aa62ba89a89a9d63d4bea920a9242c08bbb0a28e545750fd038d855dc3f5753b5a105cb225cc848759855d430a5d4a89da2ea544374c091526c5d4eb37c32eba977425a74d437c6597b1d60ed604849510df1d6494fd26c39aa8991352524c2b2ebea8aab837cc51c63ac5cc878e32a28a82ee5448d514274a89754959d1430baaa250d45173185425153741cc26cdf15727e5d58903ca8a4fc28e6f8fb1c6baa86868212909495d437c35a6a5752f2a88cb8538c75dd435143ac3ac790eb182cba4a7682124b98a0df2e4718eb455771be3c4778eb0bc93137c75a260fa84a6a2ee3ac2ded59092a29a92517337d352a2424759252759d0a889b1853324248d5144251509b1d61b25d5411f69a9ba12e12e424c51d613a2128989b0f26e870498ae63ac4db466f8a8af20a13750945428aa09793d4424ba8c10eb275255f42129a81dc9a9be3a47897216a1e437c8b26d0d084aea43444c274c10eb0c15dcc9aea20e3ac989e25445443ad4b0c9aea9ba129a8b921244c5989b61431c59aee185544a1a7e2123d44d9ba30a5e462cbcaa2059b2e4ba6a75a8a13a304484a89d6929dad3864c718c5514b9951075a6ab7844d450eb15e8a81e46ca8a7d90937422a6f8b51b25d43266ad731a135651c71aeaa1865cd5a8a11537c64d095bc515790848af1e45bd135d53543421aba88488493614617e4b8dd3145ecbcaa22ee4fd4351425c7587598e4dc424a8b2e326614849076043d4759312a21d6848f22e64dd134d41ea3ac79494ed6e559))))))))
(br 217
(br 25
(br 166
(br 163
(k 8 14 0x334ed0a799a14e708eb18429d6920cc70bda6e3ecb484b82956964c8b0c096961c29c779432f2669310ef1828e8a520d7308691d61c2949aaf67d8e608e28a779d66f83e8e12ae14a6387a93714a548bb814a8e8d50a543569054aea2947a9e2c39371cc27ebb8fb07596914e31d1d053ad290b0e419c61c23c4718f517ca71d607907d2265489d29d7918112e44ced1be0f230e758f522610d29ca52362d87a8df0868f27086f9d629e529060a55a45a4eb226459961d60993847a8cd1d6c38759da0a53647587f3ecb3)
(k 9 16 0x11b18e61c0fb475875a5a10bb8708584a7475875a4384fb5e446c294970528e119a19a49470b42b4853a2ac3a9e54461cd0a7e26e274df55c77861d652a2628a1061cdf284226294df1e2ab8789453bd79028a5851330e459be2e62747898701e2ab9522745f544cb23418e6e8e11be14f0e66f9160a29c2408f132d690b99be7d8b98788d528aab8c72362ae53cb9aca18718753da114129e61c6a91b5948d0bba8218e928c38c728a46c6d48daaebc84958709718e8da9eb4861c5f3ecbb79c08338466a6e29e0eb1dd870e12b29b8d616961c3841cc709be3b426ea797b2ee3f906638398eb2fc6581ccd917737426eb98b488b53c16136490b0e5ec7337c1cc1745699a296544b49c263844c771166594e1c244c31d4f1d623612e0a74758b236c3862d8727e838be3423ac7f2edab05a47761c0c73ac3723b8b498eb696161d4326e0bf98e67d751210a7070b5e37cc75a58753c2ea46d6909b8c08fb58429cc3ad2709356ac61c2d29b8fb46d790bab0e6ac8d82eca74fd655dc5d461c43cbb5e42f25f4f10a70fe2eabba1e4ddc106850f5b443c605375948d0cd13168cbc9771dc22a30830e5d996334a713f37c61c31675aa292ad2ab9c60e608aad2399c622a17638d1d0ab9c67a9320ab9c6568bb1821ea2e68e932bc88b0b321a3d54111b1215147081c25dae68e9f60dd55cbd8b69692ae4742b43bccd18a0d5474ab8cd28a6e85151d585731ccdf3dc0a73347098e3ec0b6b997610255c8691b05b4d961cab9960709ee61cabae65d8be0fb4841767ba8a1b526438477af23b5575dc18ea295753c0c761cc5a9628aa08fb3ad1f))
(br 112
(br 178
(k 8 14 0x1872123f414e37d0d26e8a87193710930e86ad21c63ac2ecd897b2d26b4f71931768485cd914fd450435471b23c91b116a5aae5cc43422c5a4e336422c8d8e345484871aa2c38ab8bc977514c38ab9874350f32c4dc3647e90955c14f3650d07ea1aa088da92b482ecf71732ae458b499a23655ce30b4b5e3ed930abb3222d0f5140fd23ac3a8e26e37d7b08eb0e425570c70fd37d4f545b5055d0d10d664d913f2367e8a5935236236a0a120a09c66e8658658bb5046fa1a28e236a7949475690a7ad227e2ec474b49c61be2ecb926ec383acfb26ebf8b091b26ebdaa23e8d18425514542364354b2d28e81be9baa255c21a38d571575450f0b921aa5a6a0df4dc106668eb116a5862d570bb18a2b465aee878a393f0bb1d6bf838d0f5dcfb51581)
(k 9 16 0x525733120ed08e972bca8abbaae31210d37d310549151fac4b0a29e29e52d971a554427ed29495dc43446c86b4a6154747475475b5665c9f9811961f617620d4f6b420cc599d5041ee7d93f212d0aee1d61fa31c9f981474658848fb27e37da151d455a40b4a7ed083b45399a32c434e35dc17b335a70bb1854fc434995dcc5a82a28302bfa8a61c5a5850b496a6158905a8428ad30232d455a42d4a2ae661d774742ee07da1abb9c622d452a29aac227e172a88a294b0e32c2c38f727e4241613dc6397621e7190a15738cad09d0a752c434b08e361c87996bb8988a593f504664c0a92c4821a4756961c32c6384755728a28a31cb0ad26fae618732c514bd8c730e7587314521a31d7752c1c6568fd10a1d66f9f6a3ada10919a14f5a4b9865a968ab0a0b5173454b09be18e3d4719152144344251532d6d06c8598eb4254b029ccb52d1517b2aea8a6a0eb6aca385db4207194a2cd9d0eb14a6f87588a8eb2e46e86e91529c598455732ec9906fb2e22c598b997607137ca53a40c71c6418c52d4224bb215b50a71772e6ab8df1571795dd0f32c2e66f99d19a1be868224e93b58151559))
(br 94
(k 9 14 0x5041fabbaf20eb1ee5c859a1acba961d631c928658c71d6a08418970e361ca088b071b568d8638bb19684a9eb48778e30e31d6cb9771095f432e3bd750ed5b5310c08b965c1d638d115d53555c24255d6d23a1e29a8a08c51134345d4a18e31d68e9356ac4749aaf2b087b8e326a1c6a18d28a58fb28253d7b47c19625c7b93731429e638f750c52d356ac1d64dcb310d1353c4bb07d937604ab9752d22d2429c616907593a4354b25c8787793555ccb65c5d432c638eb175356cb98152c23a77aaebcab229653cbd829d611c6c38f132c2ece355c9b8be0972ae5f8e353c2a422d0f0b096d2ae5c8f125ceb1eec7807f43cb9222ba88992521230e8eac229e0dd42515063a9e425250dd1e23ac71a3ab4b1214f4d43d56d0759fa42569036a71a2aa79091daabafa18e5fc17e4b84b8bb31d4f0b92ea5b44956955c69c7b887aaebdab2a885c84b8d90cd29c8f97e05caa2748f51ba6386383ed4f46cbb0ed21a2e4cb0a0856a966389084d54b18e84847d4b2aea888b2e4eb053a7e21ea18b488a8b088518e2ed5161d4f030e2f87343c9b91a0a893f495af5a55738d65)
(br 176
(k 7 10 0x3b48892124ac286292511b3b57720e2ae494b29454849a85da4a768dd3ac5148693544c182374df1c61e230e71854945374838fa0f15dc8397211f28e788fb18717b2a28fa9675a3a29655ca29772821da3741e2758dd4755124a062b52545452fa49452c166758f20b53ad811768e90d69d09)
(br 178
(k 9 14 0xbb2a42cc658df5148d8c39c618737c3ece31cc1c6374a91fa8986587b9662ec37c7d8e684855cc391b32c39861ca938cf50df18e0aa495091514545cca094b24a474b505d825c8337c552367e97221218720cc713f38c31ea58c73161fa3ed772fea29d61be0fb27e6f8e347418147c8315724a4548e8a0951374e30234b55f43ed1d07f0772fe3eca93743eca59413f5453ac28a354b31811527188782b916659ea2e652c494484665751213dc4596a0eb1c6368e31b425c6b0e637c8d4541bea5a12be8454909be3a50d0a88a59d62a85d87346c22a9a94b1d6459fa5c84fc7586e85c90d4c4759066f83c82b9472a45c8a732c1ba3ac9f9b22143ac7a9527183acd90eb1ee4b9660a2ae653c5706c8eb5dc3ad1f1acbb1f5a70304df06e9be31c7ea3a39830e6c9c67a8a29212121be544fd2e428e7d98705153555d0f0b930e31d4b3ac3d40aebb865d572fe719873ac22cb932c0a29063bd7330e6fa3a398a28cb1de7a86f9510b52125451308b2a22422424595137cfd1765c83f85f8bd91a2b87318e61c154849727592e22a071a6a5a9151ea4683ac83a6a4c4ad0908ef2e452ceb1ea7e838d470df52d1d13f0eb2122e54b0aba8a31d0f3b581044c9f8eb20c4fcc39091723ac7337c1d64fc6e9b22140ee51ceb2a4e30d914e1724249710a1d62126e9526583f4d90eb1ee4b96613f5cca882baae53cbb1f5b9)
(k 9 13 0xa3876aeec08be94514526abba9254423aa89250759fa5443327e972a2af20dd22232e5e51d1de989250be9471c63b8fd5143120a94747eb0e7890f0474a29bad7afaa882e573075909172d793154421e5cd311721724948494f6bd974d57555c11d3053506fa2a2368e9356042cc6f8909153025ca96037c971ba62b0a0b937c92a2aa28f73264254527e1963ad4b1251572368e9de1ee424758d5a9655d350674d91d23754527e62aee23a52c6ac8d8d597e2ecc56143027b96604eb4eb994b45475a8a55c22a3157d1452ae7691d5457905d8734748486e8ed3ac53cdd13a398b91763ac7f06fa961da4bb0a454988dd5ccc514b1d631ca090f0cb18eb9863947063a3a3b5811ee4fdb950c55c0a597337cb94345cc5dc75a968e8399131d66eb4e9a8424ed1d62aebe8b9a3a77aea2264243d4d59511514557d24a2ee41c2ec8faae12130aa2a8e7685ccbb0abae6898b997f2f2615814741e4898d59511734557d24a2fa1962ecbc9255cc4954b475a75ed59))))))
(br 13
(br 166
(br 163
(k 8 15 0x2e6ab831c8d8e347438d315943863c4315814756108b07091b1e4cb0c726e3bc9b0e11c63bc7329c16d5ed6917b52c26e4d8af0af2344744d84ddc72bd690cd08eac2514a769c3993711626e354c127e4d8b090d04d8c55a5372bdb15cc31c9b8434e10b494e8e8e64c4578eb61cdf0b997b6b4514fd15744c5cc4354b7043c44dd455fc1732f6efa3a2365cc86913515695e461c334df18e3ac1363acc397b2daa58658a28cd37d73226308658e31dc61cb99375fced0b09e228a9b81c24198e3bc0a964c8330e718057aeae1906c985b4b0906c788a83c9ad1fa44b0e6fad2a7827e4d8a12362d2544a28fd474df0d938c2cc788e33acfb)
(br 143
(k 7 10 0xfb0ed16d1d615e31d4f61d2102ec579eeb994f5143560c71aa8eb0e30ea0abe3ed510d38fb14ec598f0d88fb62cc0abe2424544349b364908eb6b4434614c71d6c08638eb3f58752c4344d8c70c0a3a4c47a9323ac30e7e8bb18170453af22ca1d63b9da53d57)
(br 123
(k 7 12 0xc599a2bc106b4937022c7ca3a2bc28ad395727ed8906b98e619a0c12cc5d8be050d6938cad06e9663bcc11cc2b4668af1572d223a2d2668d58c5605731ccdf0f5045a9636a594d4ae68e932c386f84c96616937c539162e61be2bd4b6b48d90d5cc9b94b08b6acbf833463a2a1bea2ad2c0857976bc85ccbda8a5b47aa822422e6a28e1262145384778d50bb166d494b474fb)
(k 9 16 0x8794e2ea5a4c713f2ea1d63843ec538c524a8ead2c38c38a0ad230e9fa0e04daeaaf81d6ba8fe25c3bb4e41c1d63846691b23a4956961d7912503bb0e1d62c28e91341c136c398eaf8354669692c2c3a86a8832c5984d8b355c32c59a0e4dc7909b9be2ccfd27e08eb0e4fcdf0334abad2608c583c9f623452c771451873ec7337c9b04d5571452c27089b1e48999607955cb329c29c1f49f87111d1c21367d8be16c1f47592e0e119a3ad6d29e1f68e9a71dd8718708e91357cc797b2e62b8b495f15f4fd8b41c1872f6768a8a4a08519a5f8ef5e4a78ae0a7b0e1de928ae468374a70758ae92ad2187136658c39da53c53da71dd572edd30df0baa9e6383024dabe52dc70e104da1a63a6e2f25050718708e89761c1323b58741cbf26e0b495e3f4384989211d60d55451d1dd8705650d22a579134dcdf0789aa0f2748c99a9184584bd8a7a261d2384758f5185410af9d67680eb5858718b57dc70a1326a793737cc71ac15e3ac3bb0e08617d0718e5d8515a70c38d393644d7329653ccb0d911d13f5149b226334bf0a286eaca41861c9b936bf826cc15a4c70b9b0e5a461cfb04dd6514f4548333427e3994f38426eb48b2a1ac38c72ea3349bb024fc43463b4a16961c9093f09fb0e27ea5a1a4dd8b26c2d25ed4f04188b69d7344cdf29dab019a2f87350ca7833492ad24842545488535a3355108e8e15a4a8abe2c259447487aa29f8eec385a439b0e30e0a944c4e9061cd4f053d9f30e5fd750c59876b4c08c3afe2ed510568851bec3ad2af98e0e15a4afa6e2a209d1d5545132ea61d790bc9e211664d0f070af29b8928cf975113302a8af2afb821d63d4668544df60413a4fda130e30ea8ada0f51b2484988eb19a1d637c66b022ed875948d13f2be13121ab697961c7706fada18b494eb29e38437c63d4f44d6955ce3))))
(br 112
(br 178
(k 9 15 0x18720e9f97b30e4748691b4247e83f486a8228e53d1d5a429c7191b26e8a838d371a132264d4704c4b4ae64fdad3dd450545af57c2f64fd732967b8af8c741c20c6142f2a29855ed4b0539be3bd7351c57c38d0f55c2226699321e38c30a62cc89af70d5106e90f55ca094b0c70b31d2718b954479031c85132a89763164348d9fac3b9e1660b32626c8fd212ab886863864cc390f62d413f569041d5f4747a84290937453c37ca793230ea09faa8853cbd90628e7d957066a1a9b90f0dd5cd456d41131fa1323c90926c21461d071694c48331c19a7b96611d5a427ebf96d06ca3a44474b0ea89c621e21e538c71571dc7b9763e8132a8a2a2961d627eaf8fb5451d1511573ac31c3f55141c4dc86a2a9a84fca39f652cab90f0b310d45537515810b9a1e1c60f2a88a7296c38434a2b2e0a752ca88e321ec78a88435352a23cb0eab822cc3a2a544c091304c50d1c6545870769724346e8af14ea588a857a8a365731e54716141ccb)
(k 9 13 0x1be2f298ad257c28ed28c48c72d2d59972f2afa922be2d22ae41c63abed2aa216929641cb55851d07e84fd15544a0abe14f17a8a851d1553c9f9474753108eabea49415a41475a41be29ccd52d1d5840a398eda8a790966451d1b147435155658504dd8f584ab855c604cb95732c6fbb618e44aa2d7915037cfd05d9fa2b4895458557c32e5a90910952c55ca5a2a0769323a57b19d1d2bcaa2aca6a2f214b29e1c69b89f9811963f432d4151d8f0848fb5fc9fb42b484fc604b993f51cab8c0a6ec789fb42b084dd8113710f3ac8aaf214b63cbfad2070ce91f6c0a8e55d7b06696621e334dd1971ee5e4d1a2ab9ab2a28a786fa9610a638b48c72a22a22965a47a915624a761c37c8488a94523421a8a8b515ab491118718b43c37c429615644d55f1e4514cd55c2e42968fac231d070bdad23864fc7e821ab4a6252589282c3861d6928a22a4c49f9be3bd7302d2cb9965157318e5ecc3a961452749f86f8e31ac3ac598e31e4fb51c1f65cca595a0734fc8a9be27e4543ecbb18e38c853dd6d))
(br 175
(k 9 16 0x15a6e90731c7927e3ec57826d0732c59853cdf14f05a4ba9ba3ac9b71cc709b13537d370bf93632d0715103ada714f4dc970848e61722c23151d25c3bb0e5f83e49f97209aa2a5a54f18225d0927e13f5451d1dd870a890925d371d66f86e8e905a54f2e425d0937c0b55a461cdd22ae584d4a0a12839361492825945a55126ac391514126a6f9d6638d6d581152e42862fa3a458424b91d62d8a78b48dd4243546caa2525692864fd1d1dd8704088526c1369288b1de66876a260c5b0e26c573ad57010a7e9d62d83ac5726cc701d63344758b61c5f0ee218768dd19a2420fc878ee26a4948e8be2824fc12abd93f19aa88bfa1214927e0faa8a3a24a4d472c668d95450961c5726d072ec0992ccab9d62d243c47484a421ea4748486e8869d25783f8b2a42a788e8dd1da7592e0eb2d27890d55c1e2218424eb1fd0732c212a08baaa23029f81168695e454a89212d2454b953c18a418cb474172354be906165484a09352a265a121967592e17d5449a84d9512f212e848cd2266a8658475af4d426d3f435570b2aae185504929812b225d691692aea8a6e6f8758ef0a79091dec38ee2123bc7592e1ba1870ba8aa5450f27e4d8ae1324949f9410b926c5f41cbb65c2827a9692a22a28e8a896908aa9e2a2454eb1ac2a42a5750c0952a88e66385b53f2a2222454eb09fa4a7a88a94944d570abaa29b9c61762a26ac32d4b03f47597e32d4b0b91d62c284a420eb594c2aa21ea8db0e4b83c45c9962ec0d67592e2122fc4d45c89a9413c4eb61d0717d16a424a09511212965441ac79107182454a89876049b0a891516cbb07a9aa3a4544a58a094f212bd9ba4198e1510b29d6455874747a85851d292181304c3a6a768638b32d432c8a8b297d5450955d1f)
(br 94
(k 9 15 0xeb29e42438c8d90d0dd62438d474c57508aafa474928375115d55155c0f718ec4865a12484668f765d7d0c721aa3a963024244345e51118e98aae3165ec55c7b8ab90f10a3dce363c296638fb0fb38d470f55f5515b453ca581d6a5b2e928888718b91e28eaa2296a08cb9371ee23a24acba9e55c53c45465a124c424ac899d475516241d6c787e91524aa7957115212a8afa2121751c6e191b47419686a6221aa0a8eb483aca7aea1095d5410424dd6aca38424b55050d075989545251133023acaba6a14b3ac53ce314f29655c3742ecd6ad2a8b1e2d252cb989a8ba8c56b44d2261692963eceb16938d8151d1d58416a36457a3626e3dc719970fb2e65d842471a3a4553f08a97538d1321431c778838c73acc10a8a6a5a42aede8c10c52f6a8a4a7489298129630255c9fac224a4546054b08aafaabaf21514941ee2e63ecbb6d5351ab2a2be8a79476157b09a94338c7782fd1d2126c8cb87da8e55ceb5d49908797955c51cab8b48eb6054b04349752c52c87aaecb851c975fc2ec3c46089d17c89ae665ab2066a361ee2ed0d26e31cd90ab99631ced0c116a2e4494cd16919a3054f226182335313a41512d24189b2fe6384245789898232c54aea4550d1154dcdd02d235a8e30e31655cc09362fcb4a966380d68f99752c9f88a9211411f64255119a22d472e4eb0bfa7e27e0b547442848442a62398eb61d470b498e19a364638bb61d4f03d4264eb61c4fc75a4a2d22ed4f2355738d65)
(br 178
(k 9 17 0xe30a59be2cc718c72e438cf50639061062ec719721b831d310df18e5c8f5176a78548c70831166f8bb44c90b0a454988dd2a24fc454a896127e5c84fcfb4248787e98e1ba212505512cc21e7a87da3a718e60399ba1513023c9d2638b303c9ba3a42a43886115c4586b2fc3046c9963bc26eab97b30e454145262abb2e1adaf1472823ec87b2630e55ccba7e6f9362ae2ae4fd8709750414515d5720e878a39f628a07e95147ca399715c3b9361ac181545af1cd4b3ac2a265c7ea8204c4df5d4c094b3864dd9755c43c1be15c9b9363ad4b0d8993356a28d899361455d7553d8f0c726e28a4dd57286c587b875a8e1b1545375fc2424547ab021152e47aa9e1513748692542429e55c9f9ba242768ab9211b238c87a1a9885454707927e6e87581e561172a892552d1d61c2b252d210f75142c29f94b0cb1ee15e6fa8ad48898f52620bb1becb937514c3a1e30e4fd255cdcb041d7d24a3ad4b0cb0eb212aba2a10923a53d870cb1be3ad4b48437c7baa2199356b99573265e5450ba94530eb995729e5d88a8e30eb1c6a28a388491d1d6a589890955c64c53ca5b160fb374988af5cd454d4212a58c987bae6a297f50c51461c5d86e9f62f898a1e17692af61aa4948a8849315f44c4a28be8fb424424a797b564dd0a29313ac37498a12768da82b92e61cac85fd472f67d8d790722aa5a3aa88f211d28ab995730e28a38ca903753123ac3875afea8a7e2ae1beb98a29154dc2ea4fd732a228a2a4a8aae87a261d61512eaa5852ca892ea79132e43acf50c71d665c5f55113728e55ccb875b4e5cd795143ac3ecdf0eb2e64ba3a18e3bc61ca59d63e9fa0b92264dd351915147492113728620ea5afa0df1c6a383acdf52d1d18727e28a48463a1e28a54446c638b0aa28e97d52ced605b9)
(k 9 14 0x1350c15f437cbea8a0bea2a474989255445f5455e442438c86b120dd65cd0afa2124c43ad7d0a2ae623a3d4848c2a3bae08aafaa88a8a6214732ed79152629ab8226a1253ad7d1312f25451d4457555c34a8e92522a5f42368e9356041be8e9150af22a92a96037c971ba62b0a0af1366f9254554513528a1514d423eab94730aa29da193514d28bf94761492a3a29e326abafa1e44ea6a4243ed452261514d452c6ad73514ed092ae630aa5a3a2a26ac6ad735f5a75ec1be1ee51d8f52c3d492a820dd65c868a38f750c21a374a124a628ef5cc52c5443b5a155cd589f91d1ba7b88e8768fb5cca5a8edc86290f3745cd0d1de6a8758759133742e6d5a1a9a8a78e589294f6149fa968e8685730eb0eb614d093f52ced0a894f4c4c9afad3aea2e624a3149ab3a09d4547a8c2a8abe843ca5a6a18e545250b30c714b51cab9d6a29da30a1d67d9571452ae41c3026f8d94557347408a9be364c55144d4a589ab72baa1abcab2109226868c08eb2ae9a89f94b14b2aeac94f09fb4284a4a2ae2eaa585457502a2c394b51d753adcb0428a954451cc11570c3a6a5d5473adaf1510eb24aa5a0e1812f6a5b0a8e86c8e31da08b2a24bb0a2ae31ea39d623a684ac97317b2e6899ba2e65053f51561))))))
(br 166
(k 9 15 0x26e6f8d39072ae65841ca08ed29e65826c294834dcdf0a08ed1be26ea793663857c1f47ab0e1061f54f0a8936384ed31c69c29e52c9b31c3b8708bda269b9be0c761c57cdf3ac6b6ac43c5a44e95157c2da9290d1251328ea7e0878fb30eb2aea2745953f5dc1065488d9de43c184928992fc16d3347a8e14fc4347a916bc8ed11526a6fb021522fd1311c5e430e5f8d1a1e76861d912a25e5250899526f8eeab8548e102951b57c7d14f1fc398ba9510bf61c0cd2a4df24aab90663837cc3b0215a708f50a2951494494458df45428a5a54f1163ec6fa365286386fa362aea88a897f2ae45a269b9c60e34741c6ab9ea0d928a598419c61c645af215e2cd4102426e95e364709660d9294709c67d84856d2d20c38c398b474669ba4193755c0c51067d8ef0d6c5a9626ebd9be7b8ab8a298715f5443346a8c99ab5146150428a2a2236c0abe3566054b5e42a2a2a820f55e435a8e93154490831ce11de3d426a4e9d6c087a8e10c73acfd61c99031cbf9ab5147903ad874848d94b173514fd1452ae46c2be758838c126cc7604ed07589d15ec380e15cd452ccf73ed1f)
(br 112
(k 8 15 0x2ca5847181bea0a1a58471ad21c6a882be5ed4f2e64d8b995f29e17f57ca594f1adab1152ca3f4c0a96326a284caa24183f4a51094549b47c0429155458720c5a43a44c8a55455f38cc70c72e63bc6582ca454594c0a6a5c8988c39814d50d10f514df166cb845486ad22ca4549aabe26221abc89a9453b42cac09792924d4b696a879c61094541325c9062cc212af9968faae0b526ab08ef16132c282172a8abe2f65ccc581ad1f61d4b31d0705056528a0e621a4d4a29065286056515f2caa8945454df03c8e21fc2a28a90663831d5130255c5e4bfa8a2a255d350bc98755ca7a2a718b34dc0cd514b689fa3a1068a9be09961cc711538c4dc848b996d50416a4549961c4246c8b514b474fb2ccf7)
(br 76
(br 175
(k 8 15 0x6e91531c41cab9964fc2a26593a10641c604a894f32c9f8df1073ac30e1873ac972fc4dc759be35b5607583149a92e3ac235152e48337c2bcb3027475aa2484b9157434cb0c2a3a424ac9155f432c4da1a22a9b9be3d4758860dd05c93720d151d66f83ad751092425c95706eaea869963fb2e1874fca89371151d66384448a9d62928989a9eaab9c60eb23ac38a096526ad4823a4d4c721a50585284484848b31ba4542ca4554b14955ceb5f43a46e84747eaca2ae9a85c8c7454eb5451f)
(br 178
(k 9 15 0x2ee0eb26e5f8c39be35b560399061dcdf1d618718743cab99661cab94b26e544830b932cdf15c145172418eb37c21a8795732c7f65c514a88c995118e418474d9145374b33dc0f75159930255cc38b98758c752c52d812aed48c394164c2ae748a59573ac354639baa8a3e13f5dc7b8c71514dce30fd2a24fc262c38b91d61412964b93737c52c9b8418eb31c282e197321e658fed581371dd5737c758172a593727e1d62e55737c598ae17226e262ab8eb37c7f65c0dd20d572962a261c12e849ba5988398e7b8a194f09a875aa2878b90f522a60489a6eab9c630255c3f4c0a9618ebe8c39411f6c98748dd14b2ae75aa28fb4e29e1d62e484aae16637d4b08eb0e1824c48aafaa88ab9931935e42bc7baee5cd4514530e1d661d4b187262ab8c38fb24a43d7b0eb177514baa8637459907262c58878fb26e4c57b17d26ebf837509262475875441d6a588ea421c62cc65a8a11d61cc58c98e0b0ebeaa2cb8f22e6054a1e718df1f42fc974fc1d62ae6fb2e21e4dce321289820c758474bf1be3ac6b6ac2ae52c7593f14f23ac39be0ae59b2e15e3ac2ae75aa28f9fa038d57514908c743c5154b13714552c2129a91555d7d065cdf52d1d14b0909725159714b47cfd605b9)
(k 8 15 0xbe81fad0847ced60577514a8822abe91d24aa885f51f1ee23a5f4b951579065b4210f32c43c5449ab1235e4557d37d970d626a1ea6e82e55143ce30544df1668e8f51972a222d093dd7555c1353b49291555c68ca091524aa58c2915514694898cb892b5aa58d5871b3a615ab14334ecc99365c1ee38d436b5451434fc4245cca59da23a7db02bb81d6a5a2a11d6ac55d935440eb69d35193356cb9135141853b54522a2ae8eb02bc8638bb8dd1d60bf5dc6b6ac43c0eb37d4b2e6ab826a2a8c51de2b837c779723f92ecb813143d511deab9c614b5e4849411a13ecf75d41f643c68c6fafa4948e88f9da3c84d4a89da4548eb02166151302a29852fa8f9ab69d7b56417d5447927e24a514bc8c38abb1e30abeaa271820ea8a3a11d545093dc5f4a28eb27e0dd614838eb27ea888b07597e151302c393f26e6f8d623a4d4a29ee17e28a9b9c6d58a29350658eb51455d3517c296849215f45155147d61)))
(k 9 14 0x11531c35a294c76847d8ab95132c41c2a24d57d37c75841c9b31c30e424a798e3bc31c9b93f37c31c6f9d635b560ed32c6f865aae62c2bc778419d64549f93555cdf15720e3ac7f2e409fab24d55737d0d021292ad21155f4c2aa26fa6ecb8215690854fc24a7a8a8a3ac388a876aa22a260535292ab8454be98130aa8a6e15a1352b44294a3ac2ea9a8529815451531ce30bb97e2a20bf10d8741c2921823ad353b55715e1095443045291526c3ac7690663a3e0dd31c3b9071f607aaea8397732c2123b4a799626e5a4759be0a51be4d98e1be2bc37c5457514a454c70bf98e758d6d588e9153164b83ba1a11520c5a46e91526d3737c598ef0c587308a8b920c97020cb95a44955913524a2d28aa129b9be2bc7f65c43cb48fb08a91637c3b4eb08b44c7a84d4df1dd570a8aae37cc71151ab5445f4c0aae9b9c617207689761d0709a9daab97e2a225ccb1092821874255110722a4d98e8f87e1071ba0fa5298e3ec37ccb0cb09b1066384d53737c1793ac28675b0e84874a9e13534ea785a48aa9e6387709aa9e26aaca6e6f8d6d5832cdf1d609a969424ac9be9b813726c7737d0d01352e48325c544495591354253737c2e4869963fb2e22a3342d5131ea29255c4953f08e9b2335511dc4547a8aba6a495370c3aae30e4956907d1ba14a6f925544c738c184454908474eb1ba454c2aa2848fb47c51))))))
(br 229
(br 25
(br 112
(br 166
(k 8 13 0xc3a960a5aca314aba1a3d455c14e8ea9630e8799ac085b54b27e10609d47ceb0c39066faae7e8594b893214b10d26eab932bc8b99be53d150bf973316b88c597329ed28a59292f2b684e8638df1ac14e218a317c470b993f5c44fc7bada0735cc50476aeed28fe2e613a8f87da367782fe5ccc76ac7ba86a28538fd1156245b46f8fb14eb997f0c71963ed7730ed58f20cb17653a7e29e3ec61cdf0611be63a361f629c629151be7bad206396161ceb15744c5049b8fb62d51)
(k 9 17 0x21aa395717f2aea88b4973062ad2d2853d690b4aae2f2d2aa22965ccabac2c48454a4ad21432d56107d9ee4fc2ae5aa52d2aee8e837c758c396953cc0aa24a456498853ca3ad252d414347a85a54947453cc38c4ad21136244dc8794b30e605715442e6b490f10952d594558516f3160df10955ca7b2662d690a494f5dc544a7a8251d870bb987292ab837cf75a432d3f5cc14f4747ead2544fb11d0ed0e3474434a56943345a51d2a23f486981614628848e314e53d1552d6d1772de2eea58b49150fd22a3cb0e3dc43494a12177644bf9874fc14f20c51c20d573acdf11d14119acc88691d5a414ec597f23aa89c60b519a7b87f1d659862c5a47eaee53d370991fa5388e9ee5d8fa212504282cc8fd14118e84aee3ac4dd57061c8da824a4fd21214f3646686fa1286ad20a7941214849ba4743ac61cc723a31661d413f5516d45bc51c53ad21b25a5872ae1875dc54557286878b496f1b2b999629621e53ca898745454418e75a965a51d07daee11d18abba96063aeea5a8694b02b283dd4b26e1eec585387ba86212b690f64442477b0a1a55bcbc96d2e60eb5bcb998b5040a721e5cd69694b6aee6846e90d2da3f48329262c55cb994f1a15b4a891a1372ae5d8fd7741c4a55c4177474eb1125cc529de18b3dc52cb998e2de1eebcaeea1bd216f50cab8cbae619718e2d23ecf75bc6645bcf75cc5cc87aaec5831cabb165fc4dc7db26a78b78a3ad23ec879573ac05649d5ccc71d63ed93076ae64dccd21e0f75bc21ecb8cb93a3ddab23671aeeda8a38a72ae21eb999619753cd783351531611d5e44fced5dd730e314608337c7194a2cc75a960cb65c5dcaba7e5450f0a71ee0a9284a88e351cfb60545))
(br 166
(k 8 14 0x38ca71be25c6ac2ae8fb167586f8a90c39462ae41aa20a720c519fa6682a24198e2cc47ceb1c67a86f85dd411514946fa8a28e38d4f0a794764c8f847cc720ec59d614e38c38c7b8a71be468c5862d871be75aa262cbb8eb47c6f86fa8e2ecfd3341eeba957092ae65056d05398e7e855d8b1d6a89ea15814eab97553c89851ceb2262362d26394714e18e14ec39372ed4f64c11f61ceb52cb9bd603d4b6aee62ce31be3ec4b07d829d6d5dcc59c616d356529be3981fa5296d0dd20cc70a38a76ac0a546c831f6c99be38d4f1472ee0fb5fcbba96758fe30e316b48fb2e61be38c73032c5dae68e8c58538fb5dd450bb30e25c3c89093a0972ed1b53ca50a597337c2ae5a45f29e5d85fc7305f17f12161c538e6a598b38ccd0a894538cf50972ae47ca394b3acef14b1f65cc5fd9f3160b4a827b8fb07ba9671aee06394ab48fb0b4a8e38d7553c53c2fe639c628252d1f0a78fb5a5473ad43)
(br 148
(k 8 13 0xa286fa7e51ca58b484dd592d239ade52c899be0df52c1d632c899beab83347aaee44c6f8eb594a965c28a3ad3f28e0eb4fca3ad2075a7e515770639d62d26a8cb1beb7a820bbaae484a29da3dd735b437cb4855cdf1d25dca518b2ee8e85dcbf1be668f50df1f628ab2957041b2e23e5fcc7166a59d67e8a5973071a96cf85d8e362c28a4945049b99a5d8ab99f2d26594b0c3a9671aee0719574945e8fd12ea59d677875865ae62caa085dc758759774742f2bb8eb51465d2556411d28a334e31de3ad775954b051466b422ea3ed77316718399be1452ea7e863997494eb5a543)
(br 184
(k 9 15 0x2f2bb9c642475a961ba3acfb0df514759131ea5686f9091961f637c7d37429e1f4dd14f1d68a8f51fd510658fb17e0f75bcdf12c1f4c08c0b3eb78acae66f8e61962fc14e61ca537d4f08aad243ca2a266286f94f0b494b53c7daa214a5b5490c714b2e66f8fb5142ee67cc5ade53d253f449471865d4524a5ccdf10918e38d8b0a5a12494718fb5dc5a431c6fa96a787e9251772dea590f1f675a8608d94a14aa89213f43ac8f8fd0e346c84a8a075aae53c658a765c61ce3494ef03156f2ae6f8b69c630e3ec514a924a3f45f16f0c39ee5cd971de14ea18718e6c5862d6d1fa424929523f597334428cb1f638d430bb2ae778ef24a3ed451723d43bc5da121185bcbf10d24a2867d9c639aee1691e2374539961151fa14e52b0e25cbf19f38c15118a8a8fd24ac38434b910d22ac08fd0571c614b20c2d94e52b1e6fa9e1871fa64c7705f91f61cc71ab31631c470599fa2de51d937ac28253d770df51c838fe32652cef03598e2debb8848fd1eaa390750ceb05c8e31662ec314a8996cba261f82a26286f8e318e3ad435140e6a8a2a18e92830a5e4eb226a8931044cdf314a18eb5149d02864e9573ac7aa4a2123ac7aa2ace87584553114118e84aca1512864fd0919744d451433d4dd0c99254242e4c543451414b48492aca544a088f925514eb065d7337c638bb1d6898f53f4990c7113212a085a54f0eb2daa080c753c7daca75a427e8a79090b7aa218e32c518fd53d413d418a5b5590e35945b5410e318a98a1a14f18a9895910914f226718a798721275aa28a81f4bb077aea5a45bca7aa24fce314f0c393f5dca799a748a793f2ae50ceb494bd)
(br 94
(k 9 15 0x5b5751972da29e92ad22ea27e928a1a3ab089b85385291d25c32d5753c1e24b9d6a885bc8ea9653c1dea58b4a9e98853d6d09fade3bd2523ab0aee2124fc2d21dab6a960baa3ab497953d311250eb2868eac20fd2123b575075a6260489a2a3160da94ab4a9e9281d6d2ade5842123ec92b4ab48c58aba9e2123eceb226baa3aa8b1217518543492ad20bbaea49569038c731d6d38838fd071b2ebaaeeb6a9629e18f53d252de0735bc61d4f22662c0a75d54f316c7adaa88869255854119729e1fc8987314b14b2ae929de14b27e8e92507baf20eb31dab10d1d60399eea590f38d975d5431791092f23ec3ed6f4741c631d6908d18ab7a4a17f1971ee38d8b1cc25cab8c753c43d1314b18e55c7d9d6baaa22de2ea5bd510cba4ab487b9f65cc3ac778e352d6d5640e35456f2ae4dca18a89092824dcc398eb79971ee063961544a1ade718e616d2863f50d0a31fa5c87794338c3048494327e1183dc748fd31c7787794338c735dc26e2fc971930a1aea424b6aee6386bc6ead252d570e314665c29c398e33bd8753c062cc3a9e5bd51504a58504fd06b50c3fad26388a84687f42447ca5820d4f31661cc72de55cb0aa25c83f94338ceb0e30e32ae3ad9744d65)
(k 9 16 0x3126fa1226e3dc4248eb12c585d492b120bf624c728e75aa223a0eb4747ab123bc3d45dc46d89475491a10b9a3a684fd5142ea5e45c91123ac785d4ed22a47589545571250a29da1da929d61432a2a2925424898b98759812266b414b3ac6eaeac7aa21730eb60483b1e5dd4312530ac4a3ab082e54b1214dc2ea3dd451210b3515370a79bea5b2e0f75143dd4b0733eda50c2a8a4548e8375450fb2968eade22a3b452d1d0a5a3a3747f0b922662aeaa8842525173474ef04254b2a22f2d293f47465ca8a4a2f21972f2a5aee1ee6ad735145cc65c7b83dd975dd4b28232e87aeaa1ab20b31c65c8f50fb0b51fa5c90917c26e61c8314338c778e6087ade46ccb1de26e43cc39c63f41eea18fd2e43740a752d4338d1d1970c750d095dc38c52d431fa06e9be3c8fd1763e83f49722a03faa263a360df22a7e8aa5c8f506f8bf18e6e8bb4254f05c8731c6cb831ca095a3f8a794b27e18e60551032d0f1f6a28e365ca911d3bc52cb79752dea390712e43c63831d7731ea58f21792eaa590f2decb883a7e1da4548eb02a18c58c730215152cb90fb282a29fa758548b51be31c2a26f8b9a7e55c1d6ab97743d9744d65))))))
(br 76
(k 9 15 0x3c93f0fb26ec984fd7115726e31d750759fabc94215762c4dd9354412e2be5cd0732c57c5d484a6e6f864c508afaa2418545071ba4d98e12e57c3ac4d97e2960a890d326a792ec38afa6e6f8d6d58296544878ee22a9b8424424a094b2e48325cdf14128a454508afaa243ccb137044ca291d1cc831571872be43c7309b4dc7737c4308a92928a59825d432ae165514ba9872aeb99963bc5449f94b0b957ca5906296778cb25c22a41a6e0a29ba32ca90e6296518474831965caae6f8aecb81d6d197e1066f8136879be2fc4714564caf8eb09b1d6a59be2fc2c2c48a487691d54581034a75a3aa8a62c383acaf0b92fd771dc2624d898afe11526c7597e638514b2a2a2cd375bc172384b305c9be3bc6286c8e12cc11d384b317da90830e131c534a4943115384b364c61c2ccaf062a8a37431c59a3ac5aa27b88d95722a1155345348a8fd6141d6375093023f56552c55c7ba8a0b9a9a5155729e1453ec515731455056564c12e5bc1fac3aae2867b96618725cab9962f831d592ae1452bc31d1b06a9fa6048a982a682bc75a422be8a865d454243bcc10af14b0c71d6aba9a514fd614a10849aa4c4564c0a9a2823ed45061dad33a5354b45409718ebf96f70cd68b795f14531631d651e4454a28f16051d08aa9e3845951d28a7eaa28f89889888e915604eb13f67c1522143987f4fc1eaaf8eb28a1fca18ef1e450c9d5dc3ac3ac8eabe02848e93161cc996f20ceb226a8853d4121e2fe5bd4b0dd22a5355f384c708e9f61723854b3dc10f5d4a29ea29a28a53d1538431d134dce3)
(br 148
(k 9 17 0x7b8c7334718c58638eb316b78a28f75cd4116f2fe57c2ae5fae61c6c59da16f5ccc5a4a1c2296514c71d626e7196d0cb95f334868669fabbad21ee9f94b173515411770c756431c65abe0c75cc12eb6b268f8e30a590f26eac95f65ced0cb92e3dc9b8971eea59412be4dda90f718e668708c70a5a3a5b4eb2842ae4bb2684828a5a57332c4dce3495db16d0eb1e292857ceb42447c3ac9bade768136a59451772be3fb5647c5b41e24d94a23a6083b492a962ca52cafa8275ade638ef086a1228255ca29da15f424a121e12e5ccb7a4a6589f8af98e2ea9b9c6d1852ce11690af5ccb795732c25420eaf874aee1c27b91f2de4185295f20e4d98e3bc2be6391b0bba964dcf738c5304d85356d2be7685b4b2a82534e131c16d4745b4af99a7697e3bc4fc5bcafa825342ea7691d11f32e6688e94d28492a967585a48dabe4fc59431c5aabea59c6c38598a494d1cc5782cceb0bf1c639864d6f2bd770e34dc2cc719ee7d8584514c707d96920cc39ee2b2425375bc08699ac0aca0514cd65cf718e4dd6f31ea588494d1c733e8e96d08491d11d212928cb226296474eb65c971af31c5bc21aac85790962d694dd5f0af9692962ca9bade09b43c9b849457cb4b7212557cb2a124189893f1824db1613f57c9bb460eb20c4c49b52d970cd26e52cf755cdf)
(br 166
(k 8 14 0x57cb995732c55ca593737c1421f4d51d238429870879294549363ea820791523049b1ea7698e1ea18e61d4f0fa3b4eb0a787761c61caf98e04dad2a79594dcdf07aa8253c1ea6055f2e65dc294c4aee64cb9a8215276936638a79d62d21692a29babe63cdf1fdab0cf98157c14a474d91d6a581528787f3b47daee11314a548e11872fe16d5dc7f52c5d4a88869156045286691546d5f31c1874941846fa2a514a894a15257d134dce310d15e2cc0b493762c8355ca59be0364e12ee568a538c599f67b8908638bf1933ad6909715f1935a4c71f421a335692a20c71deb9a8aa08514790cd13a19a3ad2128ac08a29fa768c38f73ed1f)
(br 112
(k 8 14 0x15f212a88ab815a7bade675512c214f5a41f6b7aa216ab0b122ae41c31c448b79beab90718e215a5544b0abe8e88d86f8fb5442de21233569504aba1a3d40c720ea5ac20fd57d49474057d6931ca5a9eac831dad1572de57cdf032c9d215095451561429e8691f1612be5456f1c61de2be106a59beab84c45a91552c565511692122dea8a826382a2504b965d070c4a3a21237d152827bada16d544b08a89720fd504a7a1a38c32e43c43d6f2966f8af90f32d57022486ad26f8e31664553707e9724dd0710911b26e579ee2b230e98814a3f58b29e5bcb9ad252d410a0913302548ac9361da5c89506e9523f4748b91f55131d6506fa1e1bea5826c850711d214a428f22825fca79fa29643d8131c334a58df2122de5cd4118b2e67d9ee0c76ac7b8e31661fa16f2fe18e37d4f6d4a55441595bcb297137c719731092cd974dd45)
(br 175
(k 9 15 0x49420c2751d2266f8eb0bf1be1be9f82748da3aa488988e92532c2e58b166a88ae17e2de24a8799613a5d424ad1a7e71837c8a96a1be6c8fd06fade24a2a28e91538c8fb4611521aba83f5512928eb56c385851d24a4fc5bd492a2ab8ee0e324a10a304928711bea5ab21853f437c84a2a4942b420cc122a15a3046f9d68eaa206e93624a7194aa098e0c71755445aa3a454545090d59975d54124a8385bcab9514942a26f86f8f55bc71b0a1510a520e9291568c4543f5416ad754dc15131c579362ee6589b86e8a52a2474c71d61da4345dc8398a6585782557514a454c71d635b561371366f8cb08e8fd22a5c90d25c5d4b29154dcdf15e3fb2e1662da55c8e9366f8b30cd0e65f8ee3462b2454df1ea2cd371d6037d372948a93663ade0838b61da638ef26c41ccb1d618225cb347c4fc298fb02987d1be3998e2ee35667d4f1ea44d3738c3f0b52121790b965cb7aea6f8529151fa10952ca7aca90844cfd1eaa48669090908c8aca172c2a9e1d6c09fa3d42b22b24dc7196f68cdf06e99d37c75a128aaa216f3166f8a782e486b2e6f92e0b510c37c7f06fb5639861cdf5bc2d41cd870fe718ee0eb42507071a9e31629437c6e91f1c6a7853cdf4255131d1d02758b1366f8cb0c70cd3a421a3b8c7066b5aac863a3a6fade0214734fca88ee31ce349451)
(k 9 14 0x28a4b87e8f131c7a90d1c621a9b81baa898e18e718fa1154c43348696d51416d26cc71de26e71b461d63bc71b0e53cb509b87d19aa89310c5aa25bc53d213f418a50d314345449b861d6926ea7a2a29e1572dea88ef4dc1365e56f43c68cc7a96a29be14329e52d31062a1a90825cdf1ee31c9b8ef5145142fc274c5455514242bc5447e90d61c1dea290d4dc151375450e3434f73ec10955cdf1963ac314a88a29fa50d6f0ef27e50ce349425c9b8e30fa2da3bc2cc5699a19a53cad2da335513d42fc598eb3f438d0d0f50c72361e28694a3f431d1314c0a526cc71de0fe5ccb799626e718faa0861d4f0f752c09b4dc4dcc3b46cb94b1eeab84353126e26ea28eb5bcdf0609871d63986e90d4dc1baa2871a1a7b9f61ea22a1572966f8f14343d48693717da91450b494150c3ed45594514a196d56593020c7726e6f8c717e3bccd0d51872de62c9b8c73d418eb48fb05bcc995a528dd1669ba8a2d25bc2cd372968aaa284855cdf068d0f55cc385f98e1ad544cba6eb783bca8a6e4fce34943f)))))))
(br 112
(k 8 14 0xb490f11c43caf8eeb78849af1a327eaf83ac470ee87b2e0c0a1e768a6af253ce31661af53c5a90955c37c84ade5ec8305291526c718758dd22a41abe1063ac4d838cb296ad194d262719511d626ced10d11f534abaf21152ca8d8bd98b5445fdab53d4b16f43cc717b05a90931c2746c996af83b4c752d07033437d4523ab7884aae4181656bc8337c718af52c08e9be23a71b16a59f67b8294514ab95f2a25bca6a2a19a21a54465d451ab17164d352942d252ca8b565ed4d0b2a8a3465bcbd993544a6a2a4188688695a1151ac22ac9906629466f8294294af8d65bc294b7ab24d857d072de2be0a14d4a8ade8a9066381462b54526a8496614d60465cb7a8a1ba5348aa9e29e5e51338d37)
(br 148
(k 8 15 0x1962fcd190f18e3dc62c17ebd8fd6441becb862d6d38d0f55c2f230475aae1da3f437c38c759daaba1e097614759be8e8f50b6aaebc83ad212ae76abe3ed4903b5814842eed5aea1beb485b462d7502a466af2afa367191f2f60a95e4f755d4d1691f60ab9c6879695b45a4879fa3460f538c5f89720ec5abe9f86f84b9773ac7181d66f92e41d5f1f6a1825d7706449898b71c5fade47c63cc58534bb99a3ad5f38d570bf1365dc1c6ac871a3a3ad5f037c9b51447d1d06b3acfd31c3166f8c70335793bce33dd4b0ed17b1dea594d05a5ab57c77ab22be8983465ed4d31cf51572c257c0a537d5f1de2cd5942537)
(br 166
(k 8 12 0x8d9be2ee41c9f9963ec9b83c47495f07e93657ced31c31caf9d618b6bc53da726e6f87694f0ed07a9da53c8331c31ca79d614f4dcdf1fdab04dd7b16908329420ccd62c579be2cc08337d8b15e474fb3dc64ca593f35610f29657da313f64c3bc5f8b495f15f44c7a88ec5aae0f52be052aeea58fe2963e8d6af94b15f53cbb89a93a1ea3351b06f925346ab8c5abea890663853dab0bcaea9a8ef2a29b804594ac5a96bc9371f67b9c60af1d6a59932d22ae32655c1ab3f59331d6953c3165dcc9a42296a29da3ed1f)
(br 184
(br 76
(k 8 14 0x26e3eca194b131315451510e352cafa2a29e0e34dd454942be4693118a18aa293a0c0aa257d15075a961aaa8831684aa2262a595a2bec09593ac544759154243ad132624ea6a1595bc9f875aa20e35649d4959d0ac94526c55c639d62ae8988982bd4b26e8a91f53c28a758af26e4c47b9f6063aa24c5150cb9514dca5a8a849ba084a9e12e65c7b98a1ba356759315eca18c28eb03c8af2264b9baa8a8a29e21253ca8884a8acb8a28838b3424988f22becb95718e7593120ec08a894529e89a6a30244c53d091815447a8bd94f514382615091be18a3d5791972ae38c63a9eac831d4f4c51513728653c4dc63957515255f43a47b8e3063a8a0df1baac931143514af06c8989be9a8dd0dd50d091e426a6f8f10df1e2a28e344d0d020d852e426a494b90bf12124a5c87d53c0fb2e53522ac09d60c715f21e6faa2525131ea0a59d632e6f92e0eb53cc70a79252f2be90f0eb52d57514fd)
(k 9 17 0x12512532c7785a92538c356a796d23e22a3d46e92520c454928a538c6aceb31c424bc89290d23e5b47e8eb15144ccbb465ed570831660c2a4a4557538d3709aa12495070719ee2ae38c2fd3753c14b26a106528eb69c7f19326c89b2e5eca5864d975bc5149a91521a71aae2be63808aaa23f93614545489906cb8ac8a28a8a26c9ade19753c899c69b8b48c9a6e52cf737c1354c462cbb8af514f706f8af53c37c598e3515373ec25c838c70c71ac26ebe93721a67cd598b25c5d4a893f04da6eab8866f8ef65c3c46c8eb064ca54dcdf5bc31c838838c72943c99747c33e1dec59be31c2046e9667ba120cb57c7d93702758b062d7b29e41855d9326d3737c65b2e1970d1a8a5faae1452fcc70e9159065d5967d9337c59a6eb785644dd4566455c669455d4a88cf95164ca198b38d250fc5ec5bcabad21935bcbda6e10d56489abe07e8d61fcc715f26a718ef0c732e071a628795f55c15765c718ba9515bd4506b44d3737da304d98e2cc454e30a59ee458a89572f610d5655f0cf98b1fa86a966faf2057cdf69c970868fd28452d5131c086abe5f5a72ae15113acba6e6f83749b07e94230aa8b56638fe15115f2a23f8d59514d4c706e8f554457d1b4dce30bf18e32d1f53c1354c4434578b4871aca52a8a7b826a544df15ea7864cdf16638d454dcfb0a79430c528698a1a3d4a885f4c52da1ba3ad512628a86e8f52da4345b4850dd21aba96116d09b18abe8dd355450c517e15f65d6d07113a3046f8a79aabe833a528c137d0d4d5091af1de3ec9b80b962c5790908353c7592e19326c41a6e6f8b4996cb8d29c30a89be568eb037d594dca28eb67d6f0f50712b45b49a93f67c1375dd993bce349451))
(br 175
(k 8 15 0xdd5f4869af5d49f96965c67c67c33ea79c6e9a9616f26e53d9f0c28eb47ccfb4ebd83748398e17e17e9b8c75bc13f2425a4a893f2e4970c29694953720c4d9becb91f1351ea19a2a27aa4a2a2294c738d8b08391514a638cb27e27e27e4349baaecb89b8638832122bc65aee4fc524eb5bc212454ccab22aea4853c7d9096155147c4fc638b7a6e0a51254fd8b1593ac22d132eeab9c6d1868ce329e14f0419bec5b2e3ac2fc75b4e4b86e8608dd22a38c758d614f292bb8bbb4e4198e14f2e47a8435691f229e8a906151374b49150d7a9e564b49be3bc5f9369b8bb8544c726c758cb41dab)
(k 9 15 0xa486057b10f3f54555c21ea292513f3b48eac230218e9888e9750cbb0232e4ba8a4d464d5155c24a758bd9752425445dd8147489ac2be8a290d098ade53cc0a6a1ee4fcfb0a2af654408d1e46092e6e8d596f2fc7dafa22a3ac4b8638e30eb2fc578970fa3c838d434fc24241ced1a34758152c5ec55cbd9972de5dced1f62ee92a1e1ee544296545793025bd351de9bab21be15137c84aae12e31c42460aaea7841d8b0eb5bc3f43bc71b566bc75aeea585dcbf99727e7b9f61572ee7197b1a3193262ab8c75bc1da2ae5dd453ac71b2e878909510fd23654457a9e35238ca88af0dd22a2cc9b5147a85bcdf18e38d134dd65075afa1311092629a91d5d45141c6a58d1a1eba9795dc3d42126fb2e628eb1813f4604d4af6a286f8eb30253c65d094d462d515f5571452221573ac274b92269a91d0eb2124744d47691d6048993f5dc2a2848a59514748985451d1574d4929d6beac211d5445bd350f73ec28a5d4ed1f62865452543c15131c6f93627e4348e84b93f20ed69722a250c5bd353ad4b0cba8a0f21fc5a8df26c13137cb522a17e37d093147786e91511529ea590f5443dca88c150d7d0ba9792ee9a859aa216a77a6eac837c84aae26a3f456498aa2386848c153c37c5f8f725c9f9070fd5dcb906e8c131c6f9362ee5eceb52c5dcfb0df1151be1c6a88bba363dcb90e344c7aa6e14520e0df55d3118e4d8f51073ad0f595a7))))))))))))))))))))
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
(vacF 73)
(brp 61
(vacF 61)
(brp 103
(vacF 103)
(brp 91
(vacF 91)
(brp 67
(brp 193
(vacF 193)
(brp 181
(vacF 181)
(brp 205
(vacF 205)
(up
(br 217
(br 37
(br 113
(br 99
(k 9 14 0x19a295255a4a28a6a36779350a893528a6f85955129ac383b4a924a4d4f102a54d37c70ad211524abc892b0e9baae17515126a385576bc2944e9370b68a6aae5f8b60a2a261c5350dd544a29153d45a5312a4264e120d930a52262ae9a9371696bd7707a9152949885293124a3d43b4beaa222a2947aada548b49de2a2454e161d4f1411572ea5a54d1ea0c3975534a2952b6830e54aca62450487b4e1411da344c38e218b2b44c8f126262440952a6aa230e08561d6910f51443c419870ed26551385671bf165054ad23c477a9a0b2952b48f15044955161c4444d4f10e129e24aa8ad205489d3ac5c877951295250ba95233511505af1311511452a29895230a5e45ca6a0dd2a4504a53850f0dd0beaa2385451453023c5350ad14a274514b34953758c61cc0a9a5d47a93571c4d5770cd282b383049a9ba888768dd1ea8d82d252a9e3350d0cd18229e17553c66ad22d214d61d85544a54942b2a793511b19f5d417953cb3aead586f8d15a54d14f1a72aec5829e528cd1ea388e161d514555f)
(k 9 17 0x11561c991ea14326a515632ae2bec38ba9451cc2147a8ed16711a29a57d874548b0f51da609d629210a28246abe0ed61d43334182369492be28a594990544ed2141e430932398544ed22a3d4a293122ca900dd55d15264b492161c689411f67b85a4a913a0534850df3755112511524a37c45925294c099a3854d5a45d56161d4304c470b0e4c861c83197054b0ea6ad26f814243498b0e3b817ca909d2e48b0852cd0f55c2425a4a90b49756bc5a5571212d27d8b49151721691b4a894ac39bea78335691572a20cd214b30758b961c8b43c24ab495110f14122a50d6916953ca888a9d6c3845492aa216d30275a6aab9beaf93e07ab0e6087f1572c6544a29410d7ace106cbad20ab8eb275510aba2626a55ceb3055f021a52a9a6083ad25544286759314844c4b494d4558737c2e4294c108a9354c4a28b9274f732c57c13aa68668a9252a0ac614a4d50f15f07d8ed282568cb5b445476aa22d228a53c375932c6b695f121152a89be29a179534a0ada5450f59c22a494eb09aac6604a293a15159cbba1e9b84946696958c4954f11519a29a75abe29212519ab4abe29a2621724cac653c19a7592557d512342d2929de15f5a424244ced22a495512922c659c166b195f2ce7593153429a8691524a4854f2a58713122a2ea21a3b56522aa6868c2ee8a9d634666a9a5255f0cd24a4542b4528cd13a3f8928608cd28a7683695f37c8d14f0868dd14aa694537c769252a56d0bc86fa2a3b58108d15a28a76a261dad196104c587264262899be3b4dd24aa884c4790ed604274274549322be6f9252953555cbf))
(br 123
(k 8 15 0xb4a9a18710d5a48355c09aaae84906a58151484b488b28aa794b3ec358a688a9451691b4a29ba4b8e116922a11a90a9aa7821ab48b561d630c7a8a2d54b20caf37c099374a908a95a29e504dd1d29a85a8cd15a264549de04ea2a2d499384c708aa864d4a08fb08a8c74c45a4d10c728a5a541145161214608ab95118e51499424514b4951173484fb374514ab96918e2d45149aa121d222c2ca6e863a9a4ca2a7096629e42453c84ad213513ad78be8b28b48b4a9abe87789d5d4b6b862ea2faa89696bd4f63c5b4778534f12d2c78be8ef02b46aaa24b88516a2758f084afa5e42d54169daf58c5a41694254326ab195729ebb858cb50a6ac65d49a9572a27884c45290955c23521374434a6ad2c386a8344f122a3d42b28a909109484d51152c6484a28b4945424dd50c097295451ea424ef5cccb)
(br 143
(br 101
(k 6 8 0x242d589d514848b1aa22ca11aa694904eafaa8b0e1da0b0b0e76a6a28a869e21d60b6b86b3a8aa088d8909652ae7690d03b5573c42e5514d55f)
(k 9 16 0xc99f6b39630d5aeeaf94b0f10fd4a4b296161caf09f2be15f2968a95726ad39610b1a6a78858c58d4b3f52901913f5933ed6729655d452fc17ebe8b68e0afa534b2b0e0e161d670f158c16d0f5595c122ac3a961a24d458ced22a42459c5f49ab0ed5abe6381ba053593515673f4fb11528a848a58a88595211d6a587e965172b1b0e24212161d510645933ed4507d9c3172a2a82b39be578608608a937c53caf94b30e768a29322be53cb18a685e55f544a08b9a8ab38a78385612e6a5869d5f2c2a8b0ed58454a91621ba4d47e8cd15926a1bea6a2a508b2af2a593129e504485651ea4d4551fa7684c455264505092b5c10708df454b931c1572c6638f14c4578789d65141572a26394527c334788eb28a528e209a9da57cb19672ca7695a26a594993ac0ad5149a9651e4529ba14a55ca88a08668ea374434a5594a293537ca914b0b0b0e59d512520df2bc1da6089916d37c6a8264eb1baa8b0e9094510929e16d52c4d57d37d572342e47582944d48a965604eb61c2caa58b3a8a768a894503ac94b0eb28b28cd534a894552cdf0ed061cdf2bcdd53cfd2fc8309a9aa1633f43552128a08912e5caae7684e84eaee07eaee7692e0cd145274609da53d573a4326a795f14b5ccb181c2355792643e9091daab8ab8a094d3bc5f49a90d3c4354429311827688a84547e89952ca894a70b0e63832e14a7da8a28a3f55153cb19570594c761c5e5970a6acad38c2931187534990535652c23f5872c6d0861ca28a2aae69d6d1a72aeb08638c128a1c25154d5958b52cdf26c0d5484ab87e92e7682e659d412be344f505c93270852c84b0e2c60f561c60a96e08b93b4c71f626a0b2aaec39412c61c161d4b0a4951282c3abe638a59672823ed450c28b1a8a76857c85145264f514d1632caa58fb3f5293acb3))
(br 203
(k 8 16 0x52d3727e2ce57c9b815aa59372042523889b929264572cc4a49b90657815f2e5511fc2d24b8598f912eb988d86ea42af82a2484dd1f2af8fe5799629e12eaf9873bc1452be54827ea59353f4469724188b1872be18157d3f0758ee4595e16955c29ebc90d286c38504a89da4d49286e8974355f32c2fa13522a56492afaaf84255710952cd528a41859c5449f83f56927e94abe514494a28929651c2c5a964195e1870b29754a56955c13555c9d0425352b2ab8334acb16b49214345451b57c5d42f25f4bab821fa35486ad2ab84c4b513155ca2b4e28a13a2d2a2a4a1c22fa989594358b098a1a5151b52c9b10c08e7d84b8c58b2a367d9570434989855d4d0b4e1575d4b28ba9ab5a4b6b16a58929152ca9093522a2d2d597521286816a86ad2948a59570b94549d1651752d2a095122a8dabe4d87315705aad24b8484a09da434929351251baa88b557ccb1fcdf)
(br 213
(k 9 17 0x3f4508929d2434bf05a54d1254fc27e928569313b5510eb0589d6569fa5face2ee71caf825d5f0b194a25cbb8c59771426ea96a786882e9c225c29e5082945d434dd4dc4343f47699a1fa4c4389ba0a896328aa09732be4e8ba1247514a7497e03754129a5f8374bf57c1d45292552c52c26aa88fd25d4f69cdf26c0a29694dcaf97ebb837c849252fd671cc10958cb997e2c6a782ca5349297e212e1aa25cc708535512d2aface2ce09d284bc8c0aceaf8928f526a1eaa6ae68383bc4e9355cc2d42d5691754245d54f57d7732c1e23a47787793115e908b38ef51412e2bd4f06eacea29fa07f2743f44c4dd2a42a46892e4d97e29e58caf8c085c9fa4fc53c9897e0e153c53d092bd871211fa1fa384425870be98179d5f2bd670af96a3f44c4a78fd1314844c4af88694d1faa7ad210a4545d4af96a29e7e92ec39366f814f2a2a691569d5f0bf5cc19129eb18a7b165cda752c29e3e8a28fd1827685f94f27457c3bc7a8dd52cb99a2bb858ca294f07e92e7690924ad087093a9b8424a494d1c2af870ae603baca7a961262a58a8852a4a29a3bc70ad25846b46094d14aafa9ec385dd130e91ba37c1ba3d4c128a0f557d15284710be96a284ef05151359caf8af84549732653460aca1deb4a9e58cfd0ad22a1fa6e8544b3a122c659d3137ca902751537c2d45d0e270906638286b0b0e17d14d3c56715f1612fa504a6acec385a4b097d50c3d48a94d28ab3b860b294d3f4afaee2f20ad7dccfa4ab182644294224a61c5a9410e1424ad59d372bc5144245aad2084b0a6055114d61c534534fd1c29bace167495630fd26a4dc564a08c0aa2b3abe63815e0af505693f5370689415141ba3f5b91875355159c34e8385e569282bb8a28c0965544594a2892a827ea6eb182eac08a094a7e8b29da30e5e42ce63aa24dd1557cbf3ac6b)
(k 9 15 0x568fd284bf1750c7444425691ad4b27ebb9671371455dcb39a726e4088d14a274bf16926e34e5dd4b31d633ac2eea5973069d8557cc583754b2bebba9e13a0abb167e9070e920ec88928ed1a2bb8ba1da25431ca28f15dc7117718e4c97e19f28a5442a25d55f52c5e42a2af94529a52d9158da70a5b1663caf8c5afa145262294bf0be15f275af6455737c9b05a5072eecf9670ad1721be2d457ace2a28384e8b55dd630be9be2d5571732d235e57d6315f15f29ab1aee29ab3b5a12521ab49450929155dc869670a29515042a24e8b557cb9b4eb19a26580af9beab8eb0eb0eb29a2e8f94dcbf22c3a47682745f3269b8c5a0e26e55c4dd9305a47d2948a89bb262e8b198b13764cb9858c84ae6abb5e63855cc737c9b057ad2604b18768dd15f37d5720e658504a68a58eec390705a54d2fad795f1572c657c58cafa3616d52cafb16c387584258728a3ad672bcdf061d292bc9b9660552365487e9452742429898230e578a59631673c4a29370a955ceb1871632aeb6861d6331659cab9fa9482ae3f97220e848af0529352cac39d6af97e059579312615632e69b852d652d2544b1b0e2a2515670dd08513a304a507a9825a4424dd6bc3847a9660ed484282544fd26a889d6af852d5f3262be326615634dc2f25b56329207e9d6b293152d871692ca5b43ad5f55c2c6a095728ab3a522ce1d659d6330e27459d5114f14529e8d87094f1a237d0d075baa92ad22961251faab9823123f4be981326b18c9aa246dc1534c71adbf))))))
(br 13
(br 180
(br 112
(k 8 14 0x4a4136638af0a7334214a92126e8b55942a229651d29614a6831d49062d8731c8da8215a61461c53ac618737c57b1694aca7e81b4df0ad0ad2a466b0a31214d37ca909f2521bea69fa3356543431c53831d411f68d82bd7330a31d090df17646cfd0fb1be29ccd0e30af32c2122e98e14e2964259718f0a9212b9a8e6fa1a2d545053a1a5b4638c296d53c43463a1214e32c21237d892f2ce842a9e29c848cb2f46f86fab2c296d5442d4bc8638a7196a78869be9881964294b0b319684b1e1be215590578a732d655142bc26ca594e0c72154f05797a15e429a214e31cdf53515)
(br 166
(k 8 13 0x14f10f58cc714e31e64c63a8e1470bf354b39be3ec9285655f0dd1d21baa38df3f40d521a468fd37c51cdd5b54f04548d37c6e837c6eace51d510689ba3a4a3851d0d37cfd514af2c663cc396d504514fb0948c726c719be29e37c38c7484d8a71c66f93e8a9070c5871b0ea78fb0a937d210a918b30e9f8e30a70a930e6f8f11872c671a5218b3a461ce32ed253343342ea514cd1ba8782ea6e8cd37c59cfb48455cb382fcc71c66f82f58b163604b68b19472cea29a28a89b8c392a2ce61c3bd8b18718762da911510a2bc608638af62d59060a5225242ada5e8c798709b16627c718bb62ccd0639371a23f8e32b5253ac5d41ab2156728e5cd451730ab976af9aa2ea59438d6d2be86857c53af253c6ac4d9be8a86ac5f8df53cc585e55728ec7820c5d8b331c538514a737d673f513)
(br 148
(k 8 12 0x59c5b4779aa0cd3bc1126694537c17561c6facac599a61428655d6530a51d810af9762bea193f28e55d6d28a759fa0c750c4c428e504a9334e30568cd59450cc28fd1431521362a4cd1faba8ea2622c2b69590b926256456466b5aba84c466a8655ca59595f4b50668b928422c9b15a2b22ce65d0925cd537d0d0669093bc15a15a598c1334e30564b916d21a6687e8ad19aa2912046a1a84959304df0316cb93632c638af52c18731d4313718f26c509fab18176669fa5b5573ad25)
(k 9 14 0x8d90915298833475a820689d653d65484fd1652b216a1d2668b9212a085d4e34c50d1091312b208518e988cd544e3063aa2564eb4542b215ea79d234432e669c618e1fa65d3715738ceb49454484884a8230a3ac3ad49089b32c58cd59465d6d5045f419aa78eb595213f414f37d6504b9aaac87183166fb2e61c84aca19a2a45a9be2cc71b2ec2a8286853ce91d60bab2e59cdf0d5ace1becba9eac81be7eaca5f41c622c26cdf53ccd197316ac86fa12a8a2a2da56467c3f41366f8e345465c5d9f2a7837d0d0b55f5592e441c564b6b2e1a110d5954f2dac385958718727e32e77ada356acb16668778868c12c26fa1292abe5141c646d31075a921653ac3263356553d213f419a2d4df0baab2594c4a9e424182212c4987594718f116a29e16ab685cd6550cdf4c50d0c98c59816dc11b53d8b302cbaca14f14e6eb1e21a3ec84ab22c637ab386e8fd46c0c715e6ea9e2d5130c29ba84afaa2838d4f019a6f8e31d230a9e28621426cd5425590c59812f232ebea8619f31e65d7d28eb685f54f28e7ea8a0eb1be38d6d29e30e5f4718849d63a42fac08c485690d594beb2e61cdf50d311652da1ba15a75826d971a20b953ca29fa6f92e1be6bcbc8d7b161ee53d9707e9d55f4c4b0eda81ee6a8be96d38d8711b1d62e471b1e65aa28a80a18f2a793f61cb39be2ae4fc29edb95727ec583c47eaa24fd8f0f103c873196c396737ca774c334be90d0df29c59c50d7d21a688c398b28a59d3f1630c39be3a4c4a9e59c59d453f5ab02bce91453accb0b2b166d4be859d7d08d5654509f1092da5145a9366a8182a79456d42d4cb434df65c212c485f55f35450c2bd4f28a748f90b2aa250c59d453acbb03c9be2ec15a2a5630acaa2ab9d614f57c54453b2e15f234bb334e3495b9))))
(br 125
(k 9 17 0x98b0e43ca28e63ac28e16104eaa2719d6c38d613a1fa5c86050d1ba3f49295228a5a9062ca2423e49fb2e5346e947515730dd1d6af83ad510a8a4a59486a4228e5ab0e399be13f1ac374f704854d53caf823eb3a8ac993f20c61c23ec3abe1fa2d45449fa4a14d1c23f5ab515673acaf01baac93130ea598b0a68dd28ab3b2616743413a2d5675147ea7e090a86c38535750b0a9a909455cc5456704e8cd16aa28dd0c4ace7ea7e399be05d56d50d8706f85b64d6738ca710909a93aa593f07eaa24fc3f54559c0a28b675ace57ce309face242c38485871fa514af9670b3a8a3f53f2242ca5b54b27e2a2514514e31511fad5ace758e65f81f21da10a1fa5b51f52c9f9d6c387f2fc2ea4fd4b05f27e47c1d6a595f29ed387588516a29e9085354b47c1f61c0fe0fe6e87e3ac2a257cf91453749f8eb11d970b0a9616a3f58728a28ab9a8e6f9360d524aa896109f95e0eb5448491b0c096d71ccb90917e9fb0eaf827e2bd65145565970a693f514ba85f0709430e2a29ba7b84fd6129ac3ae6046d93374af15161c4c46e9eea7843c6e9090eb21292aa20eb29eba842589545210eb1ba3e43ac7c95e30a09d214579d63e46ea1e13a29c5799314d14d1c2c9af25f4810708efb56878af5cd450384cba8a604595095cc49486b129face5d87582b24d4a895ecb89f9211c25441fa4fd291c675b0eaf85149fb2e51c584a394d242c384fce13dd7315124a3f46dd4519a4fc2b50913f29c1d6334e30eb2ed0f0e91ba3acaf59cb3)
(br 136
(k 9 14 0x2ea6693102ae31da753ccd1495b453c539c2a882caa59572d409d37d4f28e57ce33746a832ea59d65482c644c9d37c29657cc714b28e55c9d3acb55d453cc09130dd38438c638b098b2c62c657d79274eb545351412da2ca6145a9310a59be3853560457c61417355ca793f1572daa5b4e9892937d75434296b684e8669824fc718ef0b1a820b693acba9675aea1c63a459c5b50f16d32ea59d6a8a4a0afa26157594a896753c5044c8ab850899544b3a9e58cc737426a58ca889b3745453f37c77852ca0aea4d45b45455f2cebe8594b1a9655c52d490df5445945d56d0b12ceb18b69655454131c5249f82a45a9975954b4a4eb3f43a4718eb1672f215f37d8104c8df57c5e4928579bec59d60e143c1d6c3a96b6838ca70eb4943ad7910f2be6fac6165384be8b2a6e52c1c2639971faafa9ea88718604990993025b57915737ceb16514e5b46f832d4b2a2bc9c21fa31c1fa6f8e32e45b4b29c2a7a6a0991c653c2ae9a9beba8b989a9872f253da70539c646c639c2b2852d7915737d6d4c515)
(br 92
(k 9 14 0x8a92510f5149291558c9fabe14f4544549fa4aa8843456a8a9a9d20990992ecbf0bf16a41ccb3b4434424a89da0f7514af91b2b426a2f86695f3e428eb995f4548b0e66f82d49714b02d47f3b55f41c2a29094514b21e2965cd453b4564af95126a514f12fc0b525c57d153a4c70650af9f22c81849710f4543f08528a3b8174174ed09527e8692e1452745a91228e2f2a7b5661c9fabe8a8d64848a95121ec384c4baa964fd9717312152d4716327e948be6f93614f4842a2879090d515aa29da12122a748a29da26241cf132c1a222a515635f4212b994b59451417d32cd55955109f9412eca8ada7b89085b4f7514af8455672be58d0f38c4d45150d0b294716d505454fc1632d53524a2c231651d6d17359d453e44fc2cac895930259d450b1ab24d4a8abe0a722c4da1e8a9be468b08c72124849f874816aa5ada2c6595453b4212b19452ea9aa620b526d073bc1ea21e9aaa2112196b98b310f4fd451450bc9853024ca6a0af214bd08794b5642653514f1852f24ca8a868af8acb12b6a2a7084fcc2abe1be4fc52d2908aabe52ca3a42b28a78b2a9622ab1a6a1471855f56711527eb2a8a09912ec28264929d28a841c4b9da15f045abe8aa9e7497e16719757d1515f4fcdf544fd)
(br 70
(br 213
(k 8 12 0x6fb16a584854f1d6a886fa96c590d2124c58713758c0f51d64859153426ea88849314856509b9873847e8a0832d4170c4dd911a95358b1aa3c4b0b0ea8b0ab384d58710d52c2a25658505f8af3ac65a8ab3828a458eb59c9b837c769874343dcc3b16a5aca10d2423f54b2ce43d630a8aca22a9a83ac708759bec38d126ea6abec0830a30e6e86ea2a41d6552c0eb1ba5f8cb515670a89be292d0830ea89d63347aa9aaf83dcb39be20e71caf96732c534bb58d7d0212c3a424fc879452fc6042c6ac93545467d0908688ab02aca426f87694507c9061ba3b9ee5d88a87f098a9658cb51314842827b99f2ce2bc65ca396725d4532d73)
(br 257
(k 8 13 0xac8a694957ca38b99670afb0a455a12ca51c9896d2bea684a56d5243ad6128e29e2da4257314f212afacac3a422b252490909167121292b6838d31595870eb2ce7881d6b297e3dd37047c71adac38848bf084b0e8fafa1c637e4d4df05f8cb61d1f6055f13522a3841c229c668d1534f71312125f844d4d1154d4df5cd570afada2be37d8122a2da59c55d7351c4346a83acc48ef61caf9734244348d9fa605654fc1571ba538b296d07f3bc75b7e1fa20c75a3e5f84949d051d2123e668e10dd27e8490630e2e61c2c3b7e3dc8b03ac70b0ec59366f81c286b021d69085b5871875cd1532d4b084b0e0e361d811255842aebe86053763caf84854f07597e37c7ba962faabb1608a92555c5392138c424d50a71812cd3761d650354bf55c29a62c7c94955c90b0e30ea084e8d552d6d066931109354565372fc22a4949d1e24dceb0c395f454e359d51)
(br 246
(br 185
(k 7 10 0x4245148337453949282534a29ba2524545051b28a7096616a262789473a46e8a29c257907068ada7b996157165484a29da5f841c608e132cef18122a3028988a9c2242604cd0dd24a4d455d1527e84865cdd0832ca302a3a9a24232e44d594542cea399718f5953f514df)
(k 9 16 0x1290b32623ad09131454384989090e326e758c5a1ea88494949493348986f9c23d4fd022a759316454d131109262a8aca04c55138c9b9095945941a2a89eaa6b12515670a790f0df1c23d55f5449f83ac778f51c2c595952c18943ca095f4fcc38494eb1fa43c28a768df24a23ea0b4e1450cb14e7a8cd50492a9a1ea56461db515aafaa2b388787ba9657c29d37070aa24c41faa8a9ac3ac6c282a2768df5145144d5471455456107e951614212a8a6ab182b28694d2a2c28435972121be3b484aa29aabe27e5449086fa9a0af5148d86f8cd4a428a6fc849be3050d52c21a688af13521ac3a6e0df29c7587597615730ec583ad5768c544a2ace71a1eb2b022a21fa514c38515a11b954545252494849d6455572860af1824558f0eb61c4548381823597e2bceb62d4b5942ca564a690955c1fade9095156709720e3f41fa604a2a9a29a4c5151251fa94b7e20e1d641c57a9620e879870669662bd37594242242505a75946bc949670f714e3e45db4ea28754b3a8a4546a985535a11af07594532da31af63c2cc718599ee19637ca7176d388791530ac3aa2b185949ab021076fc242658df65c32c57a3ea583d587212ab88498129a5649aac626a1ea8a9095455f5f429e425572ce084acea28a890955dc32c626a2a25349a98b292abb0e135181535630c0a6a10d3166fa9aab84346aa1249415965cdf4553f57c1aa37d3f0719d63555106858531eb38b397e62d4550430e24a344eb2fc354b09450f7434cb084951494544d518b514514594a6a42869bea582b4eb1be29c10a61c928c13ac6a97626258c37c56ace57c37cc48a29492a25693155ce343d6d))
(k 9 13 0x2ae61c2b253c7aa2a425510be9ea18522a4d597564a6838c6fa6a30e8aaa2c089a8a8a6a4546d4cd1154c543084a2a4959108a9faa7afa2fa0a8a6e92ab224a53d4d61563163038cdf2128a92556445492aa206fa1eb18a09255454d59c5f4a484250d22a0ab9be8aa6aac83d4988cd3c48a9810b1981454df535730b191b504948a098925206f94e2ed636c428261c5dac6cc9fa1c227e55d590868eb1c6c3a628a8758c38c297358c61d4f3343bcabab24c5211b50fd3d4988c39662bceb1ee1d62c6879c62423f51b0c395e334d56140cd66455ca7ab2d39b92bebeaa22c655cb38b394338c4a49a827d1526a7190d57c0df14e7e8f54a486a961a21c23bc719472a2c3a6ec0aca13542418b55d5945455d5118110f45433437ca79254555711528215a4c50f54415a61d0f484e301b4d524a2d50916524a2d5210e31c224229c5a89f93e1422bc539166fa2a8685358105ccaf8d54fcf524a849214a56d))))
(br 213
(br 48
(k 9 17 0x142238132a8ace142375630b29ba3d48aabe3583ac419822d40b2a1a21ac28ea2c23f43750d4d49295228251ca593f0772743350d2d49b05a9211ba41826a4e8dd1aceb2bcdf054aa23f42124e8a91329083f91621226e5cd4526c50413a1323c4bd1ba35aa21ba33413aa89594555f3acbf03bb0e59c5f95f0af96561c51c1ea5954d30eaf857cdf59d51042acea28274508b54dd631ac29625cb3b0a3f47a8a115e264709122a42bc8998225d4d14b0708f51ac21abe8a8a29651412a2384a2ace58c5f4b197557cdd20c15f3747586f8fd25c274490c395f2c67585d4bd37485163296608d61471135858714b26eb187589289722a548c157c3f0a8b0e2c2a396310c9b31c2d42d4af8e23bc708544eb22a274909450b19213b49291521a12ea296a4d82f8c112e2be759166582ea2fd4115161d4f27e1455f4614a2a8216529aa8b0e13a2a44b83aca6aa25fa1eb396318126a5d4604bab964fc1d6be98104baa246c9fb163023aca7b0ea6abe28a2a49a8e11430dd384f75ccbb)
(k 9 16 0x4b85445046eb0eb39631c714127eb3abe1ba1325e4a0870a1256a6e5785456716116529a3856761cb1a42524a09672a253459d1557c16a3bc950fd2b53731c1da4942a5415149f84e8991872a551084aa22b28a93f57cbf1ac0dd1dec38af0548dd59c77a8a14559caf9fa5f8849630af14e8a88692522a5a8534af8cd53c898e13f42caa79310c11ba84a426f8af8bca9e1bab096561c52cafac6e596705f98759cb1b2606f8b194f15477a621511ba2a8ef4246b25c2ce57d5128a2c259d472c62198e4180a288e2be425372b46b3ac2265683f4568d6578a58fd2422268794e6f8578af9d61dea2859cafa9e151282b39d67e87790f28a3f4a72fc8b0a886928a2ce7e8af8e25f8a7059cfd2fc708de07e9da5f8a29632e67481bd4f1da28a849ba418878689ba61c61c950afaa21d6548b39fa5f8385733dc5f2ec514a195f1872c626ab995f1c47084c484a862865a8ef2a21de908e10bb15e26a59ca88ef25d4520c5441c42392e57c77852cb99871eaa19352be3bc5f1d64599617e24a53451ca694f4844254b27e2a21d24354710d52d6561c27e848e114d34ea281de5a8dd4241ba4fd9734ea2aca0df1ee3bcb515e0989963dd431de9087786e9eea290f565730c38484df5cc14e5da1ea1831c65973514e112127e0eb17e29d3721ea29fa14126ed385e54556430e6e93721eb2870c87b0a0c74dd790c761d4d545671671ee0bb1de7b8df69c59c16a2b4eb31c53a6e02d47e94ed39be32c374c752c87ac60fd2421acdf12127e5f83046b086638cb1091c217c14f212c3aa258dcb20e4fcbb57c77))
(br 224
(br 48
(k 9 18 0x2a9d611f0fe3f4c71ee0fd16a4d55711558ca89d614150ca8935424b3086875b2eaf88a8b521e1e275a6a5783accb1c217e374434cb2bc20c7187690d1c26584247e9aa1d653c849da5f97611529a758ac9150ed4247109b875abe5ccabab24247aa6a1d65d43ad811ea7e87e91516a709664c80c14a49f9be3b847ca38504b6a3ea59d6454c710924255c544f121a0b1a9614d52c6b6fc2c65b4b2b0e16561ca88c152d1f151182454869215945456d2eac3a8e638335512ea424c381e2a89876fd5729e5cc5b4a7878aa24251f2fcbd0cd2121632bedf8afa3e1652dac3a8e6383d55f0a39572c64b81322158747d5f31c24a2d55732e51d373acb310f0ba93555c2a276abe14d41d633c42c6768ab93f2d43ac70aca16d4fcb1a4a94861d572a258c544b19d21d64c8758971ba4298e5d93629629222a4954d55c52c8786faaeba83854d26a22a26aab84d50d6043464d4d50df1da86aeaacae6075a6a48419ac292122a2ed4f61c19aa09210df1c28685fa6ec783d4708df1d6ab94309b17ea5b1615952cc387a8ef5d490ae6b2838d5101c6a6b1e61cc9aae8785f811f62ceb26cc752c37c6aae6b685986a8cd1513b4bb1150f522a3355138c55c52ca8b326043b4c28f922ac3a3e0fa1be38c38d153342d49f8b33b41824d8cb16638d0d65d5f27c1d66581944289b37c4547592532cc10759fa4fc33475b7e1363ad1f0cd1d67197e084aae608fd0768e32fc1fcf71fa6687e91524a1ea55cb19254a4454e33acb309b29a13638d151ba1ea2ae51d133043d42a2a0a26424b30849ea2ae58cb3a4a17d54464d4d454eb31c0853346e8f51d63f858ca398e9a95e50827ea08dd1252eaa69be14b58c454b28e11ba4c82d49286b3ac6e9be22a494c131c2ec6e8534a49413745ccaf9c259a360b694d3b47eb0a06f99a384fd594296334fd212928f54a44848692522a374264f538ca9)
(k 9 17 0xbcaae4fc8485987d0d6ba9aa1be868669c64f81c6434c15d438ccd17511f28eb688fac67e87587594d3345b4fd14d24a3f52106b1c6608aa508af8afb0e28e9f871aea23e38d632a40e1434399371c62e829aa590f37c768f10419be32d2926e2c6718aa16338c5b29c2fc4a4df0212af965121564d514b09b6050d37d9718e14b37c6381aa2a8fd2fc52cb193516a868d555cb39be0f5212ab8a6ac6639060c71d6425572c659a3e15e0ba96d2cac3aae59cc71dea38b384d44c4a924aba8f155c24a264c70cd29d630a91de909c6218ba8af9474a42c6be8b18fd5b42c6d395f5d54113f2ea6049088794b3d4424625213025d50d066ac652c38c86aea92ab204c475b2eba8afadaab8cb97919757d4b18106f9823ad0918147d634d410d2b53519a3d421e719475d458c4d5573c42ae5d5933f43045796330290a9ae484d4ba89aa1ab182822650d0a926a84ac663837d4b09f8b3435632d46047883c4594a94c50d17d0c11669aa12ab82a4b296d4346ea427b8b99670384b54d45357924a2eaa7aae16a2e657c548fd5d4aba421da5346a8769254a486a7e0fd16a538504fd165374a958cbb16d092af20dd5f45953765d570a6afa6045f49bb26302d3ac626e23e0a931c7eb4ea090f59c262b289a9311ea5d43acba8c0b5e4fc98acadc80dd31c75adaa08b19755f4604928c2a264fc98921595a761c19a9290921e4843966e8dab0a534c757d51))
(k 9 14 0x69d1f5b420c5faea4dc21eb683757d0458758dd26cdf196a593765d5713f2fa5d431c598bb1c6cf8578ef27e296544494f91353749f9becbabe141534545c731cab9075f46053721e15f21eba8a590f1454dd8505d8c2a9a2827eb4229a4947ea52beb3e11f396594e3535854c46e94d5f4c0b5e2fa504a59373acc7196d18a89351667b8bb5f4c08638e357c1be538c71d6a593769d630624be98e37daf2be43c4fc20e37d7d13f505c30638eb28a37d416bc4fd5f06f89917e1c6515af5042ca71a1ec982bc92afa57d972a458c569470a0ada3d5891572c665d7d3027eace2ce1754c43756d4c4a492510d24aa6952292534e103d54d1d6949253f43acba8fd1313c44c5094d55705384955f65cdf1662ec584584f13ac1d64d8bf3bd3f10d2123ac2d4638eb50c2d42ea6f9d60b6a3e758dd31c9b0b09654249886049896d31d1f3bc21ab688f90d594fd52c252b68b6875a4a4d5410cd1e21762528f9faa6816a9a90d6043345d8b31c23acfd10d4256558c2ca5b4fd1612be9a9672621e2354534605351ea504c71633f51f0ed1851527a898a6a848b68a796d1ea425652be2da3d54d4942ca4d4429251aa5d87a875a4a4c4e343d5161c354a28e10e914516a70966055d35136768e129c384af1ee658ab86e9525f869c9094e3dc2ce539a71452427baca29628a4d4dd27e21a98b2e1452a45386a95e34e4da3e6f847ca713628a658bf3bd73))))))))
(br 101
(k 9 14 0x1dc514a791a3c4372be9752f2a8a2a43492ad20ed2928f92521a1729a86f9c2a58374b296d514908b6961234d58f15155102f4f71bea88a39deb48425690a793124ab48252e69315a56d2340f15f48d4d5570eb2ea2623ad690b28b29be5d59714ea18ac83dc434df1d6d3aca9a8ba9652d21bea382e54529a3d45a5092627b9dea5b1e2ae5a45a4abb5e10751c356ac96967c2755712e14f2126e8ef3dd4b5dc3564449714d5a414e6fa861693026f81be458c124ab49415b414eb48df070d853123c4975055123437cab9c2b38a88b507a8df17d17a435091c23ad650f71312ae3ad75292b68758e1109344c0ac2a58a885d53555c26a534929d644c494b9584f10468ef494046976214e30df2e484aa217d2345e94d50c70a2a28653414e8a9c286ad2c388a92128a43428a768f74c45d4a29691be51c5145145a9ea7b9de1472126f861d310ed14537d0929c5a45a53128a10d5a42e5454245a467cb4ab25342145ca8a8a85c8c3a62425213dd430aca96172ab8cb9752122ec51c5d9726ad454d41452ca5b51511551c539be28a454bb38573)
(br 89
(k 9 15 0x1faa09090a899a4243b819a424d528a5d87e8cd28a8f85156d4a48d3b41455447e9767484c88694d384768548709323b87684c9c28f83a4688ed534236424711650555cc99385bf0e114d1dad7884a6e29229459d750a91dc3a5691bcb1945236424e12a214a1c23b870ad2a6b7e0a114a7a8e12921c23b8b947c6b1631a21875043790907ea82534993843f45a895131172384993a42645c9da5d98e28a24a152768d131c26261d0f01825392561d690a88be4d44c44343d570a08309255a4bf58cbb38c0b4a1a988cd10a3d5870f50cd2ea514b4a822821523b945145234b4a126e8a893514326abc8a8a827485a91505a88b5a51b10928a22cad04d4b55e4a09d216a16aa29090dd45499384f716528e14b2aeb296d4a428651d8718755c21e59cb0b0ea89c60fd26e26e52d452641631fca3a6e2ca5b4c385d91f58d2912461cb3892aae16d55cb396343ce307190721e47d630e321eb385b4b398e175494e31092eaa387ea3ec39971dded058ca496561c544a094d2eab384d4991a2aba1e11f52c3f459d51212a084954b2823b98e14b59431d672c629658c7f0ac94158c61d5138ccb85dcc3aca59d474dc1327a8c0a9a49430287ada14158c16330e63a962c64fd41594b69fa94b822a2085204bb05148534430ebaa4a718408fd2521634a5bf12538cbf09bb7e838a08448852ca928494fd1bc2ca568df8ad3f4d10bb28e5a98eb48ab8a49412a2878609752c65444d466856a4a1632ecfd61cc70a59fa51d29444eb0548e10154a8a1e6dc9fa8a42470ace1ba4d45485853f2d270ae65d8c384849283f93f5147eace5f859cbb0a8ace71a1e7580ad385453341b43f8bb1526e854a1a296425353dcfb)
(br 93
(k 9 16 0x1d6b080e286a624954f17524aa094903092538c27cb29d66041323050d44c2646ea62a6822a494429c63754f0ed524a2b2e1094a4719450758ed1c60ca4f97e2e4850eb1ba38cc10718dd29420c514bf274514c396929e17e38d5727cd51292223ec2945c89f2147f0e316a3b46e8878f70dd0c71ee3587d1f66888a87590729a768b296929e6e97e428758718dd534a498254ada1253c461c5c85c9da5f9da454989c6355b91ba87828a7696123e46987222be829d151594945e4668eb535690344929125943a4bcb4e5f88397d55ca69651ee41d69282d788f8a71152247b96561d630dd28a316928ed0cd17ab49c63dc4b87d9ba4282948a9c64c86e94522a494e90a52d216162c3dcc3a3e3ec8d3554f1412122ca768264e345458463a4a0ac989494bca1e1d611a2e54524aa0b4e0d55149284954f28a20e62498aca76b7210a1c46a8a71411aa494c39123ec2265150f2823ed6553567544074b0e64cc7544504be8b09f6a286a865cd51d2a2ae60bf30e5845c9e20a761c1d2435a72fd410a297eb9ac612516a758788f92c2468c394f44438c74972aba6a2ce53c55c535673445c853cb19672fc29e4b9723eced0ab9672c630852ad20b494aa79f61792ce594b196951469d512e4e90bf0de17eb48a89450a89752ce5fa9e58c1672c66394a37a821f4282534a893a688a71673ecdd1690f11412d263aa22caa28a68beaa223424a639295a46eaae36a5a4ab94d06391120ea0b5eb19d67e88d87e9ba4244f8b50a793f444a714d1653749a8a68b98fb5143e8151454c71aca29526884d4a52e48514114d22a7b82e5672e687861d4f05a8beab835ae64f80daa294d26a454f70a29693ed0f294e914527e29ab383b486a8a424535155cc09f17286a8a424a8a82053a8ab9822aa89c6ab8a8817cd117229d4559d0f264e1)
(br 95
(k 9 17 0xc38c387f6acbb83358707e9694fd772ce5380a68e237c3ec8495aa8aced58a28a08fb5443f44d4f155c27478ac629a524534b2ac609f5341829baca0beb4e534b2a8ab38bb9672ca77d7932259d4127e535633f424a605a709b93226ed38ac9656e4262c38df09d3ed4d59d516ac594a685f52929ac38a692963c55ca89651871455954d59c4a44a49bacab1b7e359d61822ae58c58ca8a62514a784d5572a253ca2a1254829a7e93555ca89452742741de3f486b0e55ccd1ba2c659c28ab3a8261c0e6535572ce485730731452a56937ca70b49633ac37ca7a6229e848928df1da0c12941be4e91a2ea494a29410dd59428a75931534a959c37c4b8c70b2945344c0952b1aa20eb1da375451672d237d4f14529a5046fac67e83746692128a5486f8b194f374fd29dab1571be14f25c3088d5440eb1be4693a305351572ce58c525873f51f20c55c948ab8cd1d6a6855cb29d61d69487594f21aa68d621253c59c3ad8129e09722ab394f3443c53f54453c2cea292e1451456e5673acfd0594eb58ca69730264eb4944c4ed1fab38fed583347e9de157304b39da2c64fc29a5156d55cc39671fa0c39576053527e3f45447e94d6ad7537ca722c1deb4945037d6d181316a88fe1312d2c08495c11255a54d2a42a25b4b90ed4c46b1790b49515944558737c7682a23594a929d6ab8534a522608aa9a5291361c3bd1b09a96d55c6d4a6aea5149d1131ba4c461c2ae61d8b29489b6aa8a9e14a14a988548a78a9282ba8a694128a4e8c15b41da7584e88508a9d6a6b5a1dac0853d1528a534a55456716729a0dc1daa8837ccd535811651ba434a78868a7a2a2a29297a21a49453d5721e06b494eb69c24a5481b5511826048d078b7a5d4c0b822ce53dab18f32228261d670a91be6bd4f5a54d29414d63d690a95052958ce3)
(br 99
(br 113
(k 8 12 0x27461c26a545311c22e5636bc58c3053730ebb824277b0e0778a94c5870c3ad2b1b5e0e15a4154608b92642e4609dabb8e61514dcc5957076a4215250d2522ac380aa3bc992f44d47795a1da4943b4c105e8b24c4990b2ace6f8768f524ac3952419d636e175534a095159cab8a896328a2c6a081ee5454f1be8a8295632ae92ad2d78a885289f1de0ee549e24542f47554d0529312a470a1a15235ea186face14d1c4534a914d3854f4556961c28a529151875345dcb38ad30ea085e8a295a2752512161cb19512a44e8ad28a2e4ed4dc6b0ba8a6aa224a3bc7085d4b2a1a45492952b4b0e2ce187316a8945504282495431de0a7a86568df182528a78df1de508688ad18214d61cdf2a5696bc14a2a4770a29512a56743c5b)
(k 9 16 0x2962da5a58751c26e0a152d770ed29ac3a8e3b86fd632ce2c655cb696710951c12a5a8a115a8fb0e0e23041c4428a5344524a10509822d4568535572c6594a89670ad16aa39523bb820a0ace595872ee58c212a282b478acea88a0878a4ab1a6ed585454107eb0e62c2d4a082d57561d4724aa5a220770a6afab3b0e1fa1453f5252129b84dcc3aae29a6bd6314d59dbf0d12122d4284568549a27e8b3977375475a46b02a87a9522d43acab9672c660438551444274b90fd152494a683f4a116a2a2549beb48b994b1755a4bea861faa08b2aa229a384a0b0e14d37c37ce15cd670b4ace13158d4b2ee1da53444c7a9aa12e4c4a69be3858753c4d47e8304a115a758b19d2385376ac6b0b51422a4212b495a2e42a45c8567b8848ed0f54dc4347e9422223b45945a54f2e62e65a4a2ace6f8769821ba254992a43bc22a4e8a09fa0975a4bba1a688bb9571311c23348aae659c3f4a290d5a4e92d406d134288ee1548896914f14315230e7ead24446b05356926e505672ee1092423b8b6a2229ab4b0e7595a21a3b44c8594b6b0e59cb49fa5ca8e1632ce758309422b4212334a105958725cb18992d40eb2d4569323bb8207e94d282a894559c2b5612c61352843b8a6ac258cb3ae6d582e68a8fd384b947c83))
(k 9 19 0xb095129e28651ca7952398b490f1f620ceb01fc8a93261cb915a55c3dcab83d4a2b0244c990c093256952358cb83585a5433dc5354761c076925585872ae359d60551f43b46688e2141aa359820eb28aa38239de13f11ca78d656844c7e9731acb922c61c0eb2a48ab0e359c607916a7d8515470d3aea5a597071b2e386a3a9e3dd8f19729a53c2da26a3f492aeacba961af29ec794d1c265d6955c07310d971a70aa7b8a787e8e127e53492ad2358b08a894d2c2719d60b2a628693524a0f2a69f6c38a293119751c2e4709ee04e9456053127e44c5c8d6b99066f8ba8a527e05aa1ab4a8e1c25347e98728a1325d53f59c14d585211615a4a28a2a7eb9847c9893a434550ca1dc1844327ea5855c9d2425145c81247724232ae60dd28a2a8b08dd1841ba2ae328923b865d7316961d3f70c2d2c38534e11ba13a374a2a6ab98e61fa1f2a284c4431f25a89891309d164c103e8c215a3b47e8dd28a248ab945274374572a46b0550b48fd1cd3f0ec2629f8a293f0e6b382d4a69211cd873ec8314d1fa58414732ea2a7eb982953f3ec1455cc8788621a4948a8fd4fc4910d24a5147e91507110d22a514e114428a3f54b09d5cc878aa14b51428a529094947e9151042945a4b0b0e58c2ae4eae664c2c2c39734fc5768443c9290d19a3f4262c79872c659c28a4554d34eb989892928a59d0f10c1a72e494b0ec988694514516c252529fa9faea458548df0a3b0e59c514669215dc73048487b0e58c0c161d2128a1fd771cc3b0aba1e2624558705e5572ce878fb27404c97563d5743c0aa3bc791312a58737c1e42e47d93a1f66681c24c56961c7d95256843492b0e2862c626aab9672a50f3045b38ca7))))))))
(br 229
(br 25
(br 119
(k 9 15 0x9fae60b494ec3856aee5f82da5d5872d2505872961fa9b82f45ab0e8fac65dc64c2da7a8fd23ac3a8e638928a89412242825a4c7594bf05b4a3a9662cc717e399d60b49822e652c2a5691f6a2846c92a96296c397327cdf04eb0e0cd1fac38df29c4b97e0534711825485e8fd1aa508a593ab18909690bc9692eac9a9e5dcb9a8e1422b43b86a8b55a4f70a114b282568505872e63b84a8a15a51f31c8305b49894552cdf0eb07d1b4ad10a2ee0993ac9096961c6f8e6066aeea58fe19f1eec7822460a42c3824a0ad3351d5a58712105d47d65cc3a4aa58b65382ea544b485356961d8b53c53423ab4935604474928a69413aca558cbf14f14d1794954b2d23025d42cab4a8612151c14a27525222bca96bb84e8a91252ca758c10d114ada8a59af0ee14a345695341da4d54b2d2c0ac623a49414aa89455042a461ca5052a4a378d15a58b31ce317730e28a28a5aa82092ad2bba8608ea7e485470bc8a1474f75cccb)
(br 161
(k 9 17 0x16f02c6c89992ea65d6f41d4b1772deb485943cade879021464245a8cd0b79465a545172051a1219aa09ba869ee5987d86bd692823eca316631663c32e67d6f0cfade13a4c975146b697523a594c15bc3faee3dc5b52c33e51816c5a4ba94528d9f5dcfb29c2a258c7318228d0f38c3ec71d730eb17514b594b885c9455a54f1650e121a5954b5bc424425650b95645142ea5c981565c75cd970908cba8a29ae3ae61693554f3dc14d21a515c75cccf87587d8a59691ba418731c6a7828a5949290638d4b5bc28c5148e906b9b2e16964c326e3ae616933e3ac835bd4727c58cb9871d730b528aa5ade2d2161326e398f1212d2b7ae63ed4709a91d051ab2595452deb98b99692ea67ca78434a2a62374a306096916ce352c0a35148eae67db2e539be1514442deb98862de5dcb9ac210617514d5a57751c1734246b3dc2d20ed5954b5dce36bc14b58c0d562cbbb5e7b8b49752f25dd4720c2c631614d1ac519a2b4b5e059575644274b6b32bba9671a9e35e2dea58b989728c5cc3ad4b06f8b5435690b1a965cc3085aad228c4d05a4552b4608a31723c8fd20c0ed52d6f2e659a3e3265dc6690d0df1dab985a8b314621a52a822c68785982d4d391f52ceb1c45bc295772e629e2483c97714124a53c6f94aa68b497316f1c63dd4b0e343d812a4151504a5b4e5dc5a5473f47731c0cbad2cfade0869453dd695dc5dcb785a4ba9816ac28ab285c945564b7b2e6f85d4a28514dd5a5ab1451ea17528aaca12ed8a2aee5bcf75cccb)
(br 203
(k 9 19 0xc38b48f11f6084bb6a2a967585bdc314761cab99614b5147883c4b4a9e5dcab9964b81095bcba94b2cd371e22e6544cb41c3544e836855c852a4430b989714f16928a5d5411f4dd1451aa434d11722f8264e11a229e424b986a8a3504354519f66e8454e126a7490605154b50420486a120ba96d62d572e61572a54b3ecdd1152ca2ca5151b0849155948e93518b2eea290214b454b9384b30c39415bc5a4264830fb18710d26a7db9221ad7946a78568d51821c22754552ce306bd4553c61c4d4a8a82d197332cf70425592a223a51486aae708869ba1463047084d4a31321c4454519c25d9ee1513c40f91c2bca8a3c57332c14161c2ed375bc13c68d8726ea78c3a8e2d20a9514609211cc5a4cf9773ec5d41dca30b793a2a43f9320f5262549822da967194e11d17127e86886b0eab8605451bab9852850a2a4c417355cb492114b282cfa625e56f0a5af21525a45ca622ca5e4ba9f6a29060a94c4262304b497552c5b05952128a5a54b3ece30718545473ec4b9731cc5451523a594ac93f24a3743850928ab4884a820a94c4749135cc53c758a2897145184a10d797953c758fa28a2de2e51d4c54b01e45ab26a793f03ad652da5a51d24a5154b3ec8327c5a4a78eb1651092a29aa6222a3ac4d4dd5b4434a28a29492b24d5731350b9a3ea285cd3127e869f61351fa5c8e328a262262baa1aa5b0214e19a3b4b91ba16f1692965cd452b45ca3e0ad1bab994b06e9312d2a5a9e8685b4b493155c28ab68375454d5730a51452126e93152c7582425d4595452d2c994a2ca4d4dd53cfb6d41424341ccad4241fcb914b3ac9728c2a2b48c3884adea0868c6ea1a27e454e108a90d55c5656f08a93a425454d57332cdf)
(br 63
(k 9 14 0x2946e94e13555cbf5cc16f2eea58bb98b6bc4253731c4dc26a3f5411be2a284ade2a24fca68848fd504424688df5a5632fc13f2fdab030a6e14126ea897e27d6f05fadec58e67580d6bba6e26ea594f0b184caee2d94e0a88549515a5af53cb784c45298153c0d1215af4349886b05b3444e8d6d7a9ebb96f52c2842ee5296f1ad3731c5d45043b48ea9228259476aa2b78bb96911b2a25a58b53c534a089b941177534a510f2a2c0ac65f9c602d2c59f65dcf72de29ce302f8a752c23e2ae2f8a752d8f14f21e5bd932e616955c1c664caba9e0ae26a3f5a752d8f08694d181515c75ccfb37ca30d12121c2d79c29b9413f47487e8a09d25c88d9752c65451104247138474ad2638428a3145344538428a342446c5a4ad146708b99d27b8a087695271828d510c726e7e8544ba8bcaeea5841d4b21e4dd63344334a28c5851452a1e41d635447ea822de63c2144dc8d2d2b1a127580a2aca5b4a89bac5aae075aea9a9511faa582daa290d3dd733ecb307e95128a4d53701d2dbb22638a70a74dd8b16d1f65a47cb260ed10a2647497e11a1c2374a71752f25950f3ec2a2b4a3e1f24fc17929d3723e1f2b4aa2c9aae1691da0a51da3f44c9d6a097e135564a28eb2129b83c85e83ad8b3b47eaa287ade2d25049f909084ad2d7884915075aea7e8ba91562451484a6a9b89f89b8de87aee2da16a5148a87d9611da9a96d1e45b470a7e16f5642cac48d3adab0a12b981fa544bbb5e638748d12125f8a709a9da0e11daa294d31d730222358b36bcc71091fa1328697e41d4105954128a29c435ab1c40e9544970fa4287087d14522a7490d2653758cbb)
(br 245
(k 9 17 0x545652ea7b95753c9b8196bc85b49aae2a3b3e0c71be38c830e328c65a9ec385659126eb784dceb05b55161c9b99f0b689896d544a3b0e37ceb5bc14d3ad812e20a8ae28f8f72ca5e43dc53b0e7d83dcb79769b83f45655128ec294911333ebc96d5a5570c71ee29c28e638bf23e14547cfb20c2823ed6d0e15a48985a4bf14e3ecf92ed4f64c1352a25147e94e1a729ca337c29ce31d607714f3dc3847ea3e63853da729c34e9896127e1fa8f87e98e3aca307596d0b8961534b296d47cc714e3dcb307098e29ce361c3021dcc0a6a5145292567c9f8fd29c71c7e98e18166414ed39510a723a514e171c0fd20d1f05e6394633e3dcb31c626e614c08df061d1f20c30e5d5c12d25998e27ceb5bd4b04194e31c1573b56d1454d4709761aa4c430e658b317e2ed0d07b90d3746f8534b0b422c25256f624a904c4df29c638b30acade0df69d5732c1da61c84ade5da6a362664c08c7189332ab8ac9455bc5bcbb0b0ade2c2d0b0e1ee37d93385c75cc2d45058714109d47c5397e25c16a8f98e05b61c1522d98e29ce30b7b0e0c4951424dd1a228a5045149a9412d45491b384f712e38c6385f8c705488561c61c6898e718b08fd28a31d1f3acb3041833486a6e5998e26e5385488e9c22822129ba6a1372cc5391a0748e23546094a13123a3895229d690e12e4f713741c14d294929521823c484a6a13561cfd0ed0585874dceb0c9a6e908869fa46855ced1d25c88684354d282b68c78a70b0a9ac3aa22ae61cfd5a4bf2ed63)
(k 9 14 0x5a58720c5f85bcbf09f38c5382c6539be3ac8304c9c63ec1d6b797e29cb790d236c3866a6e5cc0b510ac5aae5ccfb3dcb310c6585f8b31963dc9707d9be2de55c3dd7332c4b84e93f1521c6544cd2263f430eb78b7b167597e3981735dca732c6f855ca79be3acb9a3e1be1967a8e13dc1872d27bb16292544a2ade719462de53c05aac6d3a9614f2dea596961ca76fcb78689ee1513f51f22a709352748f87aade7eb6a2e60df4c460a96c088f89d1322266087b952a698e1576fc3b52161c7e8df29c21a848e90df1da988fd5bc2a24d5810c5a9e7ea3e5f8a599110f604c385cc770770a68f98e5180d626264c775bc544a098716962d1f31c24a5b4849651ad576fc61c50476ade6fd8b2fc519d62ae182424a895731cb18c387e9090fd6d4c098e2ca6441e47e90231652c42492ad2639d6b7816d61cc72c6a597317e8f8a71451453445b4a8a1217330e518a29351ea11a8a8b5264e10b52825cce93dcb305a58728a9b84dd7932261d6f087aae29c55d8709b9ee2fc7c8bc9692ea3e5311652ee74a9ec989f8c393728a26e5953754492bc624a514f95bc0a51bc3b48d24a9b83e4bf1ee47d8755c4d42a26382a4a295117c359eed7a9ec581351f53735e7b8a758c42430e7c8ed031d13212514dd2a56d14121228a2e49ba2a0de30e4246b166639c217521263a6ab99760d1aa2b7870d6f312a084d4f161c5bc7b8b7a6a0c3946538bb3857332c2b))))))
(br 113
(br 99
(k 8 15 0x2a25285b2eea7b5e2d25bc2c652a825f8c297931229a35e9a81a2e394f69d6d5dc23a528dd1772fd6352c22ac49511154d53711d2f24c453453d2552c3569b8d78c299d6acb68f18991e2bca96bb823ab4b0e2ca545c362c24a668a68c13b4304474a12b40d61f52519a474a558cef0b10b198b54462d150df24ab4a9a2a24744343128aa9abc8a88142d3aea5a4c3a9a6f82ee61d752d2a58b4a9a0cd58cac91d13aa8a4a132274d19ab5dcac85b589322b1aea16f3344e9be46d411750cfaea62d1507d5446bd6953ca509a9772f261c2ea644c394a15260a4aa585283e90d5d4b4a9e2ea14a7882a4a50a54356950413a9a81f4a51829282947d2f22cd1d544790495692a4534f1052a4a4755109d18b545153440c1166769794d4c38ba8529154d54f0c12ee61c5a58b066acab184747a93522a345912f21ea46d4f6ad4d18b18b29ed381c51561d516055f)
(k 9 16 0xa8a9e2822a2b48b4ade50c484ba9252ca4354b65c23a534cf9896bd6962cc988e90d2da2ca434b6b2ec38b494130eb780d153daf5a4a0a867b8bba1e19a43c518428a30668eb57c5191a3840e6668853bd870ef4dc30e1fccd03c89d20c7d96f28602951d544eb0cd24a5456957c3344e89092521a51a966fb2e0df282b79430a08fb5dcc798752cf70551ea45457d1324a294285651ea5147d94f2823b4ad24a398334768f561ca28a51ee1d64c421a3694a51414b65ceb14a929be4185bca5906519524f82c6a88334a0ac6afb0e26a19a0f260abebb83ed311ea1f6668c398228cf72cc2d20eb24ad5aa2af82d2428c15445445455f23587061cbbad215a7890a2425a4c13bc1de5a54f1352821dec3ac61636bd433dccb1412d252c1da504eb0909323b49d1fc09d1fd3543c2de2ca45492952b689891d1ad23a6056329e44d510474929823348d0cd2265483346084e91a8e9153ad5f12523a23ab484c54f13152d213bd870759132a43b4cd4dcbf))
(br 101
(k 9 16 0x11f236a785451f55cb085b4a89eeb187b96f0ed1455449296f58cbb83dc8faa2098aa2b78b8aae2deb1a6a1633dcef61cf10c896d2c2a68ef2a2c397728a8f8c38d52a216a354ef3dc53cbb88e9ee08aa3ea78a8adec3b561973dc28a8494f24abba86b4865cc3854457b0e0acaa25b4eb2fda35bc65c5dcc3a3e32e3dcbb88fb0ed5a9e2de5a4bba860928b561d6f08388694569daf1fc4d461c61d35434f758d410a890955c90890a86175302a1a1a46c494758e11ea2744956d0eb09a93a5f8b504e9d630465d3f37ced05a4e12423c4af1821826fa1ab785f8b514f1092fd77013a8e90968cbf16aab89f8398f11352745ab56172b1a0e1352745a846c9a90d2b42149a9722d4df11d1ea3ac7c9352bd971fc47461c5bc78b46c2865cc395e305650f116f1e22e5514d51f57c282424af30e55c16a484a2b4e6bcab93f0a29695dc4849fa0ed58425576fc2d49096928a2bcabb2e3f805a559494708ee3e5972bc2625a92141d6f0d110d3543f82d51d212778a291524228a07135477aca34e65d59425433dd73)
(br 89
(k 9 15 0xed24aa590f30e15730eb293514b1515b4b099116d67ccba9683861cad23a2be7e95e2be26a544ed43d6f2045bc8f87d87d95ecba8a0b19092a2838124fd2bcafade0af5bcab81326e8ad2bd4b65d3715f0cd0c10e6768334810cd1823f4733ad6f12e2de15e6a90d47cbf0c098b61c3f4c11692423041dcfd58c58c30229468ac661d8b544384768a595f0ed58c5515f3044dd0916332613758d8b5449b0759522a27083ad4b1dc294254ed1d25f8514bb9fa1c2424ed4dc2a2344a88c10bd4b0fd312424a8a6e2fced15117e748265373849b0e11d21d626a494e92fc5d49a9850cd1593a4434e162d3757d6f02a47e95161d4b2e60668c152ced1c24d8769a7076ada26a544a68ed58d8757d1f31c4d4b49512823ec30ea59731432a23ec3eca514311a68a8a14d2825487d9632829a852c65cd7ae6848848cd505434341f6345450b1945545094dcdd16526a2e42a2535154dc2b413242573282518b68ad23a5a8cd5144dc424a0ae652cc7384f7)
(br 99
(br 77
(k 9 16 0x52d631a309758c5458b050a96bb99353c64c64d5735e18b57ca5963163326c8b4e04ea962d2c9a9ebb97e5cc1be4e81f51d1ea3f4b99133043045a4a9145274b2817e43c68b16b194b2bea89ba10a1823083bcd51ba2a94a0e11be8a8dd13729453cb994b26ec88af94b2e67a8fedf82e260915262ba91d544544928c494d3c4778e15a5871511815946056152c52c2d2585871ba29e68aeabb8bb84c5a72ee34e614bba3a3c4d0a9614a51437d750d13c50f26eb18ba8e91e24d470ae60df25ca688ab02294474a68788df14d214971ba0df53cb9a2a68abe1732be53cbf17352c53c53d5f2e64b8cf83f5890fd614dd1752a258c53d931455cca54dc29e6e8e90e91da2788e94d0ea514c99a2bb8fed58b984351d52c475510434a29a27880fd165512821fcbf37c16d19a3f5412a2514868ee10a2647ea6e7094a1091dc9b9870474b697ea894537c7a8e945430e52cb9b0213237ca594a1be09d0ca6f8f20b21943894a5fa62b7852d8533e57c35e305632dec599313126a514848a5b3e1733b46bcdf29ec585f89aae6c9aae0a8a8255cbf2be1415bd4b2e6d387e85a5930e12854f11516d4c54b0fd06f8d15951d22a4d55109710d2da5a46694aa08b98991da2be5cdab0988cd3b4a30a796337c688e15a54d61d1f)
(k 8 12 0x284425771fc262282424262ba91d5447f0a091526abcabe5fade0f1544a0b0e1fa4954b26eb19770baa96175285a72eea59375bc2ee69d4b26eb18fe30e3beb193735e26ed185048a9355e49bade30e6bc534b6b465a51f1351151812f28f93753447c84a8234e38e38ec3b22302b08568fd4dd516ad5f1ac2628e86f8e143450a96c087d5449b89a3445f937544284bca96504a29fa3022a4689ee1c24d4b98f12dec39692965cc4d1692967ea3e0a91ac4c44c8c13dc52c3057347cef15a2d4608fd1be5cc2b44a85695a2d4df13469c929fa1ea60470ae6d58d60c5a3a6f826a5faf23a4eb07497e5cc9ba2ab78ab8758e904b8aa268791fa29a3eaf9060a12a28f84c45085e09a3f51f20ca3))
(br 111
(br 77
(k 9 14 0x58ca8abe18553d4b08794b58caf8afa9ed58b48fd0a0a1e3f56316d13522a70886a3ae385a47e9520fd26a6a89d14b2625a49fa1a2c97e0a096a5447eac61935b4988af91d262c597e2be504334709421694fca0a1ae383614b1fa43da70d51af69c1fab490f544a0ac64fd8b6fc26a709091692968e9315bc6b193165282b787eac61fa4854b47d8715f0434a2b4a544fb2bec594b07e97e68c5e4b6bbe0c097e4e8b5152305a70fedf8294182668b2aa2c5abe14564c3f47690d62d0f06150d2f2528c119f4c54b5bc5142958b18b61c19318b545652e4316a6a1ab489885159f5bd4b47d5709891d21ab484845a9122864fc4e982af8b6909262564514a18b698128a5650d71c274848c167d4b03548684ea8a7d96955c0b2b165b5935a56f09a91d2b411d62c9aaae4e85451d22a8d8ac93503345ab16b4a8248424a56569169485434355f0868d513aab82d4aba1a2ea5b54569c50cac9311a13024c4aca1a28a125474a2a8628a504aca1ae384944949aa1aaf95909d6259f5bc2ca4c50d15f2ca5a51d28a8da96218a296f0c591b53cb79435a469c5458b08eb16a79f6121292b28a490d5b4a291d52d1f05a58b6bc13ab788a9722b25049aa1a10d1bab291523a6ad1b57c316ab88d85144e9ba4746a50d62d4f2867d85c819aba96d2cac2a1a0b913a5288e9453e4434a293523a5d5315bc2ca768baa1a16a8e94546d4b1fd97)
(k 9 15 0x2e45087f65c7b82be544a2b1650c21b2e3dcaf07f2fc30eb78af95705fabe16d57d875bc9d28a1571dc17957cd5ade5f8e675818b346afade47d57062c2da7e9694356f08d1ad5f1de47d87053d0d37eaf88696d2622e450816a5a50d57c21a5088ee387e886abe5fade2de62c242a796f11d1f16911d26aaf8bca960a11d2af94b2756f1aa5144302cb162cac98b4ade50ca5a3ecb8b785a92161c2b45a4b695128a6e8b4ade30eb188e0dd62c2d5931455bc70cb4a96cb832ea596d5bcc5a867b95e2961dec38238a085c993142e3b0eb784c492979142a590905a54513a54852cfd11a5c8ae0cd0fa2d4454928e92756f0849132347e8ef354a2886cb8212a28b48fb2968e850d69455971de7b93e4182ae5bd691351692a2b785089753d8705906aada3f4578a928416528aa490923a4095a34e61cd152d1f063d6f52c8782b4a890913a2e51f61c21aa782e587084a9e50c975a40b925d4f27e5bd4107e972514212275a12ea86a96cb810d1b4ad1722a5693dc5f1871432de1aa23484ad23744254b65c32e55ca7ad22de53d873dc3f4868a29352a42a2434a937416f28a3f48121ab48b7943504a595a2e51f20ca3))
(k 8 12 0xb294547c61c5914c4dc5145bcbb95f4247da3e418568afade0e3b56af94b1f64e87da8a13547c1e258450a3eafb0e29683858cfd084aee212b78fe0b52f2425ab57d371ac1fcc38b4854aae2ae53cfd07e9da1fa748a95bc1ac8f8668fd3b419ab19593a55f1ab3bc8316f1411e28f8a59411fc3a55f2741fd2526a57c3f93ab08ba8b19fa14a8e87e8a52de9a8c38972ae929e20a51fcaf8bc8ed282494fd4dc6b2da614ed23ac39253b4c294130e989795bc24a474ed1fa47492af224a4d4e95bda30c4ac20fe9b8d4981594ed13722a8482ea769095dc7f57c2be848bc965262769255bdab1cceb0d507e9da3a56f01656f3b43346e8a5184c104951d3f4354d5182768e91644a93a0dd3f40c21d58726e909572a4262768e90304ed09d18274aae41c3544c8c161d1f16c185164e91f64245d0e22ea4548112a668991150f11da3889a915264a91fc1743443fb560ed3543f4d147c9726cbf)))))))
(br 175
(k 9 15 0x2b21be3ac71b8a0acad2cb9a75f40909152c45948aa126fb2ec086c41c6bb8df1d6b7b4e18e18e08e982639c62bdd367d4b11f18e34a2f22fab296d66437c534c760420e534ed2fc534df26c7584b8bca0e3accb1fc2b2ce82825faee45432c5fa0e37d915bda70c71662bc24a4a4a691520e4d8af13f37e658fe2b25056f67d63032d974fc1d62a247dc731c83a961970ae38cdf19130a5dcc7071b0a644bf55c18e32dbf1992ea718df975063aae71af22b215e9f9571c6cbb3e1be38c658b29753ac8385f89b15e0af3d4889d6282718a1996bb85b54b0ed1fa3d427d99196a4884a825458503f4bf5dc1066f8b68ad21a65b2e9faded1835edf96f1af12e8f89b87488a9c2b79660b32ee3d476ade3bc8f906638b18594c716323622c7f6fc090b6a669da2ca454e95bc0c13343348a9d24d88b47cbf1970a899f69c6bdbf2de55c46ca89af19f09d21aab8865bd9726c0dd25c4944e886cb89fade419be2ee474a491b1575443bcb38a596f5dc2a23054b2d255daf31c23a4548d98e2ee18253cc75a445444c8da9aab97e10f2ae31ccd22a21e31cc110f544b338d8b07f17e10a2a4544d10e1274c705fbbe16531c17eb797568d7720e0c8aea849154dceb071b2e17eb39160a88e32de5a49fb2e6f8cb8eb2bc5342a42fa7a8ed23a334ef5dc3ac4b8a6951455370ba9255a4a8ace6382d24558b0cd23a4348a94f604c70df1d2b797e418ba874a4a1773a56913748429eac9510ceb025f4bc853c9762d4d04944e98153c7f05513a35aee1a229a7089722a2ee5f4dd4dcc714f14f53410c05ca1a4756925c7f65cdf26c2d25bca493f2ea604a7aee0a8af25f4ba98116953c9f85aaee3face0b513c1ea7889d0ed2d47f41c1d65dc7a96921aba84fd590b55240febaaa28e88498116a292bb92129eb28544848fe2de5a9214959732dab)
(br 161
(k 7 10 0x62daf05e54b3dc87820c4bb86b48fb65cdf27c0cbb165bcf720c5dc839d65780ed5bd0f35eb185ddaf3867b8e32cc2fab19671672ee11f5dcb38644c09eed3ac6d7828a5d57d65c67cd38b4b2eb78b494513a2ea5a47f2de2bd6770ccb)
(br 112
(k 8 14 0xdf18e31c5c9be2d48485c4c74dc23e425450dd23a599f61c687b2622a374b08c70fb38c32e5345351f3ec879bec585150918b1bc32c599091fa43541068c9b37c14a4c49b31c83a1e0af3ac7181d6b29157041a2c5a2ab89651da5055131d375bc1973ecaf1c62cc63838ca30df15e658c76ac64ca883ecaf37c598c762d670b29ba3f462cc98639971eed7a8a1be2bc7b8c731618ec987b8c794d64c23acbb56d7ad215e2a21a71124da3a38d933ec35e2d25659331c57a6ea78a28c721a5e431c65ad222a15e758ef035ea0b16b28868b32cea298e9b80fd21ab786b2949898e87ac631e5bc51814d1fc5f28c5a49894d18b47c9b1ee6f841cb79d65785658529a5b4bc86449b69c4c48a83588334e75ade09b2945a8b896508313628d4d16529a28d516bd8b31d4b)
(br 126
(k 9 13 0x9b9572c626e1514dd6f2c65794b3ac1062a28794b14b1dc1d6598834dd6f0a59068f853c6acd3ac6419773bc2ee544b1a6e34ea58fe1a753c62cab9a711f25c53c29460ade1ded5aeea585456f074ade0e95bd771dd0f06e86b5dc29eb483263fafab19656fc4a56f4dc9b31c0a55bd0f29e0614929d6b1b3e62d4b14b21e14b0c2a96d5a9e4b8a590f5bda7064d1f0d657825c879463face13e0a6b167d94b37e22a5a4a8ade0a6b167d94b47c9b55c326a79672d208b53c9f9570b794f23eb494120dc314f27e326ab9f6cb9be1372f2d384dd6334664d770b1b4e63c63cc885e49d1655714528252d7726c34eb18b693a3054b0ab93a46d930c11be13a63ac64d8af053c9d2369b9a71ba63c26e87b26b19361d6458fedf81deb19d653c62c5dc4ea8a13aa7837c9d58c9b2ce26e14d4dd772ee63d4b2d213aa786882e9372756326cb388b1fdab0236a69492e27d8665495f55705e4b8b262eec5aae2e25dc64c8d9f6c88bb96719355cb1afaa280df1a263b2616737d8b53455cbba922ee1beb3a8ab4869d8b31ea5a3e06f8fe758b308ea921da346b2a8a0b2a8a879631455041be4d94152da714116909b166f5a8ab8b6a1412651b5bcbf)
(br 168
(k 9 14 0x26264c2cec9aea65c59cb19936041ba494c71de2ae59ccb9c629643cdf06faae4599738c77b86f686eac2495e90cb9ba64c989073b58b16f2ce65c2ea7d9691754dd9309f91537c77826cc71de21e6f9820fb37caf1371f63dcb362d5909b9970a29be35e4dc4b98ec9a9e38e6bc37cd7b2e2f26d59355c4dc31c778ab8f737d8b58c32265dab0eb20e65c9bb460d11da9bb26b7afa29e29e3ad252da2968e85bcdf13138c2de62cc70c5b5e71a964dd651c30df16331d4b0e31be59c62d2543c1ee59a6eac8e18638d79bec98d78e189726ec9aae18ea583ac83a9643c658b35bc12e6f8f71de29643cc7196b1afa0b3b5e43ca5852c8794532e4b9366f8d59632de658b387bac6598c984ba961d62cd63185326b796731d4169c3dc5785785a5af31d8b05a47d9be1f659811daf1f671b161372d2638b48fb37d9355c6bc18e2cdaf62c6046bc59859a1ebeb4e0eb15e3bd250af34414532cf72ae43cdf63d6311f1c61be32c578c71fd675342cc6e8ab8c71eeda8418cb46c1ee6683dcaf19aa28565672c619a425650e321e3167b9ab514dd0e349438cc9871b567a88e05f28c2de9b95e31c53c1028794614a4dc6bd4f1af59cc738c356a796f1af58ccb1fc2965bc1826a8cd3c443ce931c7d81fd4f19314b21ed396f31c2fad396f55cdf26c12eab8a78a7b5e62c3167bb86b482bdc30e36bd4114f3ec15e758e34dd9709099a3d431656a9e0a50a53546698e32d633bd71)
(k 9 14 0xb78fb2bceb14f1712ca59d4514523a13f51486b5e37255c28adca9e4bad20ed53cb7a8214516947486a9e4fc2622e26ea8aab9f66f8a794517524a5148306ead23ec9f14929e7b9c61a726ed583dd7532e48432e4b8f75158b07f12e3dc28a31cf714d4dc83b16a58484758976accf9975d46accba8a9b93f0669251aa30476b56ac83b466b56b298e0c598e718494a2ab229e514848cd595ab2fd4b5dc1a726e3f81aa4ba8a34e4dc7f6acbf07d23a1a76fcbb9370a294b5dc9bb5629a8f9360cd23a7b91f3564198e23a4943dd4132d633bc145212768eb252b797ea08ab9f61c60ed5244c4baa8ab793f43c55c535690b796f2bd9737c63a822fa70d9737c638ab9412d28f92e2ae1670ad2e5455041aab397712555d692fc0df17ed38af53c514be99119142447c644bb9c65faae15e1c65face7d82fc9b09d04e9be495571671fce31310b39be2cc75a52b7a1ec98ab96f1692dea093f1570ac9c66fd4d37d691da14d5a53f65caf514df18eb3a82e186e56f037cbf1fce343c0a530265cdf03f9c647cbf55c0528fe7191f2fd673ec77b1619f47c51406e8fe47d4d63cc9ad237e5bcd3a825f837cbf0fe28ab7a1eb183ad632ae41cbb8abb4609d0bc94a6f8f56f51f1c611f17e6f8e3302dcaae07f38c38d6f5dc83b160bf14631d6f0bb82fd632ee758d628c7f06a8c13b45bc8f86e8971827698e12e47cdf26da752d6d))))))))))))
(vacT 67))))))))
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
(vacF 131)
(brp 143
(vacF 143)
(brp 151
(vacF 151)
(brp 155
(brp 99
(vacF 99)
(brp 95
(up
(br 117
(br 183
(br 121
(k 9 14 0x282a88c52beba8c58312c293aa895f1512be508c557431250456aba16133a4e84e932a88c115d0a9544609da2ea654bc8ba97a15a3582dd891ad234c5425350c5a6a5dc4d4b2a822824d45c89ab2a768a89212522a231257cb28d69a81e595504993f4142a78bd015ac4935575092141672e4625595743369a8a78a5625090cd84fc816243f541654505595449d05d5955441895d4c553ca949416e2827e95f0572ea2ca7e8b2abe9e96a0a11525442b8fe2a2438595512ba57c4e92915c5288723cb38c520c4a421c8f1423149b3b42b2314565752dc584ae9fa0baaca5041acbd1712ea40b2a05b9022f5412caacaa29299a28215127e4c83789f8a92a243a823f8189234b2aa2ca941063d95544ae8fe5382ba4690e57c564ae93f0468de15c316cd90ea88fe3989e94f28215932a4eaba052aa2768a8a820ac9325a8b113aae90e3185389a9651352a24c8ae18b13231551064dad5454f1195748d09d26a3f4132c98ebaeaa88d58bab369fa825185dd5d15168c565211952b29a82644d4b2975505510c9132304132ca8915455d62c5742355115108d2a2324588a8ab2aea32628c4965146282ca89091a869366e82643994621c07eb2a468ca93a2b85490e318a884d9192be2a2b28b5574624af8c4aa29e805728c6310eae85895110e9eace5e4590242b29412a42649b6244f4a09fa189146245650c0b9a265255450d027ac5993624544a315c21c54464d0d0a7b8268d2515c9b15d2122ce8c8fd07695211a2652514aa88c6312af91e0be8c4aca86aa24a42a267cac8de05eab22e6a8b9e4182a2468ae5dc7314f33e21233668d515649b151052a12545590acb3664d6718d25314d1)
(br 171
(k 8 16 0xcf9953153508d3129485845d59566c33565494605592e2544c88a12fa9287ea52252604b09914d429c22c3996e1361fa424568e921c538b766c8d0872c42ea458949ca21a32a628e905baea645a32f6a8aca5e859d9b3266fcc795f01facda4a4d46903f55d2a2494ac942336b38e92343f4769624382a2ca8c52ce469711950c568cbdaca1321672142743c932ca94f3f42a23f5253a4570929812bacd84d4565252ca5759b326df82b88b0571cda32dcc905b8c91b29a8644b38d1544cfa2a0beab2628688c9464bd86c9814d5253e4654c885c59b16568d7508f30231419b564c52dc19566d710ca946528af91e74a6a2b22e2a8866ca330223d35076aa24d426acd94633653b9e0caaa214a23cc0a6acd82e2398aed196e19b4ec594a88b731ecaaf69285d5cf066ca3395352f60e568cb705ed650c8ab265535394e94a4c3)
(br 91
(k 8 12 0x424ae8136ac9512f5250a09515d4564a093b023c4898a4ab46ac9634a5252be6182c22c8be13c57cba91616a1d23f54124a574a30574a72827e9611652ee505251cc282ba8cd96522ab08ae9512b25845649498a929866689a93d15113d5643354107f06f22c564b29411ccbd3a407cb36ac8ac8a8b02b28605595dca097a15d66c1a566d592825ea76929b20c5045a2a74a6a18b4d4b28428a88caa823182e55128c993f45d4564654a095926430d75284544459d217768c18c458950ee26c9d6555127610a33218c94aba2a25e8a8818c3ca125459d06859b0c6e19295749d564c5494c9)
(k 9 17 0x3f98a2f41fcfd12530c4d8305611fa24a5ec4a4fd2f4494749f230c6f05e8ed1862f626dd709b6fd250594bd53c649fa2ee21c0ac94f314688c65e8504c4aa27682b4ae8ca93a2f433519564a8b3a32ab38d613a2b2b384c8ae6299292826c8706fd95624624bba9e1671792ce35b2aa09920c49064c84d90e312504633b4fd64c7487e0948a509b21ccd15115f1629e941344fd0b18b097153c31259595544d1021d712764a457335250275593145c44caa2179057ab29a97b4a4e50ac98a544cd03f8c55d4bf8508a5334e930c0b0986669353a411953cac9a2929f2478688bb82d2b29591a459d4136468a4a13f3647e9151a21755947e8564bc98a0d2504ac9b292aee3781bcc7961314b99352a2072837935564c55745c55166c26a584bbaba2e2a8af60c4b16a79591351321656253b17a18b2343749917a19b4ecb88aee7aa2749861ba2ba594594c982758b6554f0a78c5594a09322ba689fa18a64c5086dcba85ec8559c6b0ba9595dca103f31e2c25e5773146908ab5a574ac842ace0c56543055909c8d4941892e2a8a2a4d45dca8854a6a9298602c971545150dd4d4544326a7862565282574d10c9a9e3261dc3c8c9b7e326c7aa24cb2a4a4fd19303369aaa24e81ac19d2646b4d5512c27e8cd65466cbda52928ae64816130c4caa2748d693d0bd565253e4a3))))
(br 93
(k 8 12 0x4e4b2a724942a292a1a2a2b382a44cace1fabc8d211e11a92823c993f4434b38c65c8c508f1fa1a42a2928b39fa4685dcb2a7206923cfd265953440c655d6709c8c62ca55c87162609ba11a3f43f4873341fa3a47f03f5bf234770bfb7e2752522a4d4356a79fa5ed7713522a29e344a0a9a14d6244b9fac79462ce11523476b125941fac795f25c2347755c594314215793f4b384c9253a4157494b88c624a2ba7e9321752d2a796753424a544610a8a9a3f4d121224a37ea68fd2657315d24a55ca6af6518ae2f259c7492521cc9)
(br 83
(k 9 15 0x568c52ca4d49927a1464fc4549289a8b21652eebaa1a08b5453f2dcbd0790bd10d13a2ea544bd60408d3154d1e4a314d0731e4b730c0a52146b13f304568ab81ac51a723797a3025741951e5cf2f6a885e8c50b3879234528c50fe4ca7214d31655c16515e9c9575448cace3595a618ab85449091a2f4670331fc2ce2c8ab97f2ee574baa1a14a628e616719c31eb3aae31e544316a8b7e175524acaee3f859cc09772b29c862c4c91a59595099505675445655773c6b0295512ba605bf2ee2eece8545592725d4c50baa9e86936799ba0f32a421c4caa21da2c4fd0b29e62c432a4188b3b48a8618fd1e66e8798654f310e7ea7a14606710626c9917b28d3913d165544f305753d2a22424f5653ccfd62c132b294d1412f46542a4654fd594ed0fd4557916417a3988b0419da22c5e87e30c2fa5e82a2e78e6234c328c08d245cf2ae4e4b495d1772d2574ab8e614d544a314f2d25742fe92ab24d9e662860808d5ed250b2941154fd1bcbd17b033afe1515eca3494c30fd0853142a22cac8aae0a8aceabb1e5dc37e5058b326b3aa219b545572eee7906167544ab9461932a2564ab95d53c9b3cd0d34409491a7e9da1570fc870fd1415d429ac58b20b2aae545754346296e1412b24e9752a207f2324e8e7aa2a687c8a52b4534b095718a0ba8cea6957164b730ccd)
(br 213
(k 9 16 0xb11092b22ba37946045a72ae9090bb9591cc2b2bf9631595cc691633e5252dc04c9d2318ae89c95d29a468a8a825197a1650c64c8b118b15f2a2399da1391fa5d577504f33740bda82574928c62f61bca30f92ca5049f892909282398df9462ee57c7c831525594a08c65b97a6c81775d4af96e5e8ed0bb95f2a2152419da14d5a4ae95915d282565772a2106b9a4a7999a18f2a25ed4d0b29410a0ac25958f53c4fc4caee7e82858f0c4ad25757f2f627e5d4749595dd250c52821165440b24597757459465575504fd04c94215d4fca69510630f258d59315252dc15d4953f2ea1654fc2b292ad21252ea508848fd3155d5dca883a4424c50cc5dcdf906b981fa27463574848ba9da5355f3ccc904f0a79162bc34e548af5fc370ee0d912e3486c8849593148d0fd0fd0aeaee5fcbda4a348b4892aba5a4b09fabb8a6afe5ec8d3242feb296127a494f928c2c48f0a915e2942a25ec7e84e8fd09cbd28c2b25891e378670a88af9da33857c671250a11527e9da3e4cd192438468234b2ae65dcfd2a21daaf82eeb2859551177504993f44fc2844c89709757c62aba18b5cd513b42b2b495d16915927eaeaee544314ba95d1fa2b2a8ae6929921594fc282b09591b30a313a13a4fc991fd5d5dc2ca5d4544ed0589fa5455d1fc43ae60a50a9654ed57cdd3cc6b)
(br 223
(br 53
(k 9 15 0x9491a14d30426539374094ac6544a53f4cd0274c51fa18a518fe1465442a44d855d3528cd91592ba0fc5195116311aab98a1b83f41513146928c7f0b18a35fc2ca28c7eafedb8085564c5235570dc6f0ce5e82f5650ab97a9285949297a6c8cd3e44649a8770abaa2334b4811ebcaba5a4a88a93940fe7289aaae05cd9f4d4e55740dd1cacab9ec5ace2e6abaa251a9a2c60a3375512d213d58d7f0a92be5454d14d163079146b99654d5573a44f414a2b44c8fe14a519ba23c0ce458519191672c6a88fe72a720c52b44c85689914a3382ce58c9d3948f0bbb3e31eab9c31cf5cca8946929860bb9da50539199182ae8594b39da0595732458b32aa0aa2092acaa883b492aca3e467092ad23323055d28255c53cae8b9a4aa891a1651da2ca59cb9a4aa897a669e615d14158ca89fa2ba544b997915d1632babc95126d2505ea120fd24ab1aca524a682b26289b4947ead21251fa3fababf829ab4b6e5745a4ae8928a9132a88fe2d20a79772e64eaba5a4a89362b8bb9511dcf30e18b397f3263f47f09298626d9f57418222c2b9fab4864cfd24a63c73d6707f05773d73544a304c90920c4d8594bfb7631ed98b495d2f2c98c630c12526ac99463b81521e4fd2642744ca4a169674bc9361352ba4259328c5755cc9)
(k 9 16 0x17a0a12f4e51362647c8132748a68aeab2628fd2f424a568993e42ca18aaea4a534574fd3246315d27258cc31672a22e6574a88de5dc2d2574c52a23f42cea88fd0591420b23498a3184e3121ca1353955d032ac5b9eb3aa2a68315732ee2ee5fcb9aba0c55cd514942656517a4a4a695d314a8a72618629511513a4929f2062509314a68fd5745356905e5933f4928c084c92564d7308492573d67544c928c3b42bea6963163494294568b14e4c30929da1192a257d4d2c6494c33348f0b115153454525047abe545390544633a45442b44c8a54e427258d5f052899235513a4c31da6e84d8a31632be54463062cb9aa24d4a330c7c9b20fd3b42bea692530ccd19c68c848ac9514944a44e492ab2ae8a092533426a544b28a08994e45ccbb96315d2a231463494bd04d55d282c5981534d9022d5d1355454d0ae84ca6aa88b29691512d2caa827e8b99691592a257563494c91652ba2ba634c59695342726258b3465355f0534e54e462c4e4928c090d316a6ae6272494a6acea8b9e58cc32dc1896f4c089a97f24a84aba2ca2cac782958b212b98c48fd29a5a55f54457ca789d0604b2b16af8c0ae6a89ba2ba2742e67692516553d51334f3))
(k 9 15 0x2b45349294a61b9ed38ca8b8aa269ca683148d1bc1512b22a2a6b9ed38a899529ac798651829a25b1e1bc125534a8b1e31e438ae99f282378d679824a2e24d4c4a12172a091636251aa25b859416918c66ca3315254fc066a827e9194fd5d09298931437466a324d5595dc036463186a88fd63c15a2958b2ea618186c595a768f95447eb4ee782bad38b4951534c30e78a8b1e6199a4783143755163cbb8bb8a68849255458f3247c84c8264fd1512ba9294d32457062d5173c2d2a6814d0ad8b73d5163cc328c324192d391628c2ee84941125212534494a6992318c496529a69cc998b15127264c32466aeaa09162a261b9e5bace0928cea6a618fd32615a1b23f46f074925544c369dcf04eccd30c318b123c3141fa315a722c1b2d38d986247ca4a24a4f4729751fa3354169c8b73c6196eb182a2748f313f2a23cd711fa18928c9f82b9fa3cd5d0be8f324aa8961079afa1923cd890f32c55d64c151234e91fa16247ac6d3826acfaea494a68f327e2ea5447993f5942a27988f14611ac9ac20c664c7e86191e0a6b1232aa0965324624c328c08d494c93cd6963c18c3f42d25759515d2659306f2f4619461413f4f35dd4f))))))
(br 118
(br 132
(k 9 15 0x17d58c312b79e608d34c6a834cd53a418a699e6a883cc6a97b2ae30855cd52540c56b54f32a5f43545481326a8c215f3549534d514840d35dcc1ac6544aba924a462c186caaf611e1ca3746d032ad496757c8f2d55b151525390b3af62d434c8f0bdaa234cd5033e3b90a295cd3a40cf9a62d54f5bca89e6a0aea05f5495ec5fd2131433e5d467d752546297f484a49a6046afa949ca31212927c498b11291ba4698a60aae176304ab8bd8ad0b195a3148f19555cd317b2ae0505a75ec7f15f55c8f395391510aba526281b54108f17f2de5dcc50dac6833ec4a524e5570bb9891624aa42699e60bab9e5bc672fe0c62fa504b791e189374a0a7e4a411e19dcf2de5fd7b17f08f27ea086d49d4e41a6a097f4a59f1b4624ca97d29219294aae0bb96f654671892fa4785dc672fa57c5f4322af92a47aea04d95f18962c9d54459cad9a6798af8bb2f2176d583155f312a796f5fc654c4857d912fa4792955d213555d0ba9492a26184f8b1023d716448d2fe0e610c25830d912c667d5f17563c5a89f2b4d319f0c9b1a2d54f2be2fe2fec6857d9f2fe3faba06d634b7aa20b7abac89712ea2ea5c4bfb12ab9e629e57c2e2624bd98d23cd68478fe11e5aac60fe5bd510ad96f5d45ecb7aa2386b8aae7482bab79513ccc485256318d5757f0c894134c72aea18953ca086248f58cb515b1515bc2eac894909d5448f034245b3e6a5754a55735535)
(br 157
(k 8 12 0x4da925841492be9e9d208f1fd2531a6685257f3940b9184b519a6445c8bbadebd8b53043354d09499a27465434caf99a3f8b90551721a657ccd2d4f35742225c8a6961061a6a748d519ab094d5ec6d0669d219a30d1108899a47857cb299a294f31fd510b299a0d5acaa486359533ab2a92b196f09d0ce13aca97f6342ca5fd6f1549b17f2de39e5bd9d15d59ccd584d50a897f03f8ab15266ac29e82de6691e1631766accd2debfaca748334af9a65bc594ca8324d52ca6145499a295513cd210ae93a3942cabd9514841512cc549ca2d5a90a6935394a886aa42ca8a68634bea52ae86555d16532aa8b2215d2c2594bc8d211a59413a2a9aacaa424d85e4689994843054d1650d532ac88e91caa894a2ba0d143474aa25c8c898516f5ec2a2748b0a4ae68a695d16149457529314346346bfaca4955f33557)
(br 167
(k 8 14 0x2ba15a2a46714d1792a2d482a4e96555715d0a915a338628e905d4a916a749796a42ea544e918acaaae3c86a9a21aa2b44841fc90b2a4e82426ab2a5a8354ab9115e4a49ca4784d4fd0a893555c1069a96a097176c4aea1e431657cbc92ea88509829a9fa6a8a895d3443541955d557544a09ca5c82a29294d2aec69210c103ca827e8608baaae30a5e4a09faa88b19750bf9827c8594bab121d255cbb08f2f24e84c95f25d5117f1895d549484d50abaa23561aa5d456aa2909ba1413f43f551394a51491651fa5f551058d8d16555d712c22be60cb8aa29281d262d8d34ccf8b09fa17531a9285d4c192621cfd58c5d4b88e55454105dcc9574b88b7857cd51fa3a57f0e955d65484cd)
(k 9 17 0x494a08d65ccfd58431a5d5655243547e8376498694936acfd5fc16a9f9b12c25d4608d28b534c5d4629fa7985ec671752927981a64fdbb62c33ad5999382ba9faa0aba0d51e6aea421352ca7e85448f0234a09651b4ab91e9c8235392c224a595573040b12ca72a721612a2b3a4a7e9a20479364d409b2a2479ca3057b1b45942725449b26a7280c64d93557cc155c5842ae9c9362ae9a96a093116ae862cbc989306a8a6a0beaf259cbb15d2d53905d4b29822725ab1659d3d3f4d505bd5f2fa34ea09ca0d3abe67c69d8b5f4bfabe5447f6fcbd8b297556ce504e97a157654b534d390d30fe17b54411e72a720bc96734d2955d9508f2ae5c8a52b409d69d5b2de13a27257ce50ba93a5bd211392be4a4b523c6fcb7afe0c8926484baabe31a5d4c49954a55735411e11e5fcb795f5d455c47a725a8a93a4c30948634ae98533a0ab4846757cbda92094aee5f4d32a2b084a4d32beba9573542fe9082caa09a6314afaea54457cd38a897d64c57cbdafe2a2b0a7a7486a96506b0ab10e34a5d4aeb4e338558bd10e47a822fa354674abaca5dd211832c25f45757717510e10ed382c2d2b4e5d48f505293f42ea5953d0fd31a5ed610b8b3e2eac68c699f5ec09eaced39835d4b29faa08748b91832de5ccfd0c311e3faa215f2caa896155d2533563))))
(br 116
(br 132
(br 138
(k 7 11 0x544a484e5572e2524b116f2ea2eaa88a497515a5c5574d45f42faafaae2faa793264cab86193b28d0d624ca863d9306d624cab66a88ca97d2ea545392c22c25a418a5ed831bf04891a5babec685a57b2be584c1abe09d204b709934dcd0bcac6584abb662ea5ec60d632aebfb2aa4816f6854f5e458cab85fd632ae46a922fa244ab86259128d514d4d5)
(br 134
(k 8 12 0xd50d555d5f0c4abea78162618b197d2de5a4d534c5f4b195705a97aba8d1b3a5d4bfb4204b96e6ab56b4abeaca4a0265252ea61ab22ea2eabe8234ab564bd08d09911ac48234489a6264146568991892ae5c8c6be82fa57cb9aae359836ccd55445441632ce5bcd316e544d56242de1aa2c5592c6698b72f60c5ad25ecd51ca0a535472b1aa8b26a08468a79595bc5c4baaae171544af95930c5885bc5bd512342343197a6c82d4644912ea17634c5a8b7635592be09116aac94158c08d322b7ab2ab85689117632229e2e6c58c62e6469466cd5135535)
(k 9 14 0x6b4bd0728d557d7d03155730c11ab88c09ca5882346844ecaf9835f46d7042aeca8bd8b75f4e53542be408afb423142be2dc629cabe8af8b7216b897ab48046969734bd335710c1b66264c49aaa881aa394b5142056cb7962729861693066b44edd51b4244e53548d674079b025888f2d430c5b91a11a7289d0295691b4d6867cababe729aabe8c08c09862a22be2e2a898608119c5bb32b48b514610e36a165285182be468b514ace8da2be409aa668b481fc62b66d2833ab4956175186668d56545a4c554412e618558ab93a2d4d504988f2345b99a3020892dcbfb5a6cabe5eab20a3162728a50b791e2c62beabb6628c322478c2292bf9aa29e544544a095713e7985fc728b558c394488a35441e46447291e2955730c0ceaf2544790368a3635410a35f43f0a494158d7713b0bf9932454f2be1326258b276368c594f28c57db35446ccaf97555d91354ad0af8d95c45fcc982dcd905296e6185fc5f3559d5642e2565891595fc60c0ce2dd835fc7546c8c98295cd5fd8d564be9aab1814adfb1a0b530c6cae211e29431452b1a5cc322b79733555955c16f30cc50b92b42aec795f37e42c5f4f315f2e65ec3944b97d60cd56cc2f65bcad1ca0a32aebe856891644d51855123418d234be8d22a22b2ab8448972942c655c55ca8abe3f8ac97d2825456f2b64798616a28c146a895718c56c2b2ab9462d48f3542eaa89570adae22b2b797905c57b2355170cd92f535)))
(br 102
(br 146
(k 8 16 0x57ca897121415157d8d35419c544872f457c54833e5bd712ca528b89654a469cb7a82c69862222de635711aa2e25a42ac851e66342bec88ba9995c4c6b9e15f30d8159460cb29710a51e62f58154432a60d6f2e239e3942c6e799331e395915d54103156555caf868cc31aa3146ad0b17f57d695354f157072abeb48314af8f211a3544f9a67982f6b29415a4854ec57c1aa50830c6d295691732ea60464c5d88b42c6995f5fc354618bd23c20caf96f2dcc08bf95f06d4c1b82bfb3e64c935a457d5768c5a4544c903f88d04523d512f40ab10e52ad28590a0831025045fc5eaca605693cd59030d7558c17b505630c6abe9faca1b234a67d5f18aac8bd8b88b757c6943065298142c3025b8d5afeafab230257cba9930c53954f5a577)
(k 9 15 0x17d3e4b28d54543545ea1a358ad5446540ab5fd631a6b29514843062ca648498c99832acf9454bea922ea55c3246aa2a0ab3145e90b1aa5941aaaf95ab4a9a1654442b5212921653242b4f94542920fea8956728af90b1922f46aa9a458ba828d4f3f45ec2f4fd58c0d3354baace2f615aa7a9ab486a8e50b29751636347f1753f4b4b960e5594ba95a5cd510d51ca5942dd3b2ea1652d2a6a9e21a5d4b2864c5b97a7eac645a821755245a4ab8af9169d855d0d0b48b2b3260457c5ba929fa7aac82cab192955c58d3d022c2dd633e5152ea1775ecba86aac6b2a9206a9a62dd0d27aacb2a1653e42be7c87c8f3595492b2a7859d692c60f359cba85eac69e96502dd632f4fd504b516f14618f594b79632ea2ea55cb78a6afe23cd313d42c2eaa09572925357b7545d418f5d54f2f658d51032ab4b7ea4862d712f65d455d7d545150bdaa20fe4781fd495fc6fc28c5489f15c4398f2f6ab8528ab19d6505d45fcd353cb38ba96742d692b61a6ab8c5967544bda9add85fcbd888aa21a315a6352955ce50a8aea5fd0d0afac62c228cbaaa29e8d19412f62b22ca2bec69752a256d9529eaba9a3488596306295f3165ccb3aa25ecbb8df88b58c7f0bf97b4a48a8aca9aab84345d53d1640572ea3994ad19412ee5856f2dcc3))
(br 157
(br 92
(k 7 10 0x30d630d91caa8a6a169395250a8a6a495ad0bc8c4aa208b186a8b4a9a8a0b2a484b1afe5eca886455162453c6652555d6543457cbd9352a21253cc4d455cb515a17f22ce530cd315111a16f2ae7296e0ee2de67c8b126699aabe81a63956918b346a8a820d318956c3ccbfabeb482d2acafeb1a4a2a20d53025b9b217f684454b734c2dc518afafe544e530d3d)
(k 9 16 0x1572426e8355793326045482caa0af655d512424c84f4a09492a49a83129ead216e909aa5a8af8c50a308d304548b55a4c0a4a18f73cb188a8e514ad3818b544b4abe58c8b2dc2645697d115604394a555c47855ca89632eee7855c339b22d55f13d0bfa921b2acac60c528c478acafeb48b1aa216526a24a4d48d6743949a97a151364698c09793954d55c7f6fc2ae6a8c515728c292b19512f6162c0855c8b1572f6a89468a8b497f34e699350fe57d632f62dc4549aaae5a8565630629511a4790469112d45eb026c92627a58469c6259f58c24add8b75a457c1cac0b9ea886e97d2ca494694a8a9a32265418ac7afa9aaaead82b26297b26a1caa89461695657f08a8dd5942b2728699629285f4691593322a48ab429aaae14106ca6a3955162c27a565990d9152a88605573959b2dd6f30c18a698b194d2a234c4e9aa1ca454629350b19514d4d522c27a4d4d30f31f26e85b8312b19655251517b149654595794844f569354b5072abe15127ad3ac61514549aaae5dc2fe58cbbb9e13527ab19692a2af858c670ac93d58d7f0234e56744549aa9aab8fedf818ab48b19155fd9f0fe26a3022951555c930c0a7a2a257d1519f2ae9a8cd9775955b10d1650568d22dd514d4312584b72ca5fd3d0394ad2fe9a90d5e43742aea896934c22a4d557395955bcc30b4a9a169534af86e97d2caa8a2a2a2564a6a1a0e555c37472aa29aa9e0bea7ab78594beab60c3664c0ab2b186046caca1ca434beab22f26942f661b02a6aae1521ca3542b256c6a9cace91a3421a134d590d51caafa7a0da2a4302588ab16e354e55356949491))
(br 92
(k 9 17 0x30cd91ca9a84e4d50d33cc36433eafa725bc2dd6930cca81ca695935a5414f45d42d55704196a505690e52de5e45a472a82a8a1a05bafa728d918216a1a63686a8af9ca9e83957d32a5d50d15f2f5690274b757c4690b1a69c817a3247371c5ccb38b996773cafb661732ae57d3530d5149416e1ca2d5a74f48684f455c8d3543542c25fd3d454868a909c91e55cb50a895a434e530d950fd2a25d4b28d51a61153e45887e96532415a26a2c50d34c5b9aa458b28d526a5a85e88a95126a56854559434c35e4322568364a897a2d41b22d5752a256a6a0b75d43646a8b564d3d06aaa22d4394b4b2686a8209d2c42ae23c5b9ca6189e8694a0aee4d4b297a6c85dd792ca654b48caa7a16e364bd08d26abe9aa15713a7e99292ac60548d92f5350a8afa8a82f464a6a7e8157394548d92f53504eafa8a8455950bd175099544459929a97d3f5cd07c8991928a8b2822cc93f5212821151b23045a822cbd3f5630be8fd584b8aae1ca2aebe8d91890a370c6cb5a0b289925c459927eaa29a95a1fa2a432a4b9a6165214be82d2c4b7655c3557d111132bab463cd510c1aca0e568d7d5645a43957d2caa083045a8b88bd365630c7aca5bd57018ca3176244d51b215f3549754535434046932274588728b530c799a62d255cb19aabe80c16844113a4786844e91e16f30c34cd519c5a4f30d555c6b060b422d2bb963306dd8608d21935a4b7b423b83502c4f334c6c8b28afad2312a89aa3246b0b28f32eaea9570d91ca3486cb422fb522ea15f35464ad21ab11ab4ab22c69aafe8685a43f9ca2745484fd752d2604d92f40624a312e9aaa232a62569324fd4954f)
(br 97
(br 172
(k 8 13 0x132c891e3146e86e9460d1a7a6a8589ba49467cbf9751ba51a721391bab186e8b75d4046a4ac0aae23c2c69e90d2dc27a2ca726996a2ea66431aa693d5a428cab95f2de11a5bcb72eaa88b289e90d2d492b021aa2d45e857d3d5a417a235a714f39e2f4a32be5bc2346296ea88285a711a26a17a9296f5fc4f4b758dad3645ccbb8bbac60d369cbb8a367c1a7544bbb16a784e48f0a555c5babe08f62c244478a89466285cd57146545351a60b7494dd11a6048f2c45185fd3529557058a4a4f569052b4a028962478a557d390b991a2f42e6448ab95f244a55447f6fc4942dd751652be18d68c295734d5570665291569aafeb785282445a88d2cc528b123c518af89291a534b756ce5)
(k 9 14 0x26ab2b16051ae267dbb56c2c29aade2c221ab2a42092ade63ccf9a60baa163958b28c1a6a697567c5186763c1a642d7531215234c6fce55358b2eedd857cad2fa0d0b6edf834cbaa1a3150b534b78df8e199f42cb78e199f6cd255fd6909a8b78ca97128dcf34e348152bab8603f94636ec4975594b8b16ddaa21612341a63954d32a069a9a654c6ad232a5356563dbf0a89bd5c4c0975069951605bf0d326a29a0e55356526adfafe0d35942a2ca98d2e29aaded18a69650c52a21711cac796f2ea9a8fe0b2b1e9a85f48d29a929a6adaae21a2be9a8ca858b028a8ab8b736434e57c8f16e16e57cbd892b4eab96a0bc92555da708d14127a6985c53555d9f2ee09c9355ccc5abe9c9513122e2928928a519c272544a09ca47b4e1cf0acb72ee3fba618a4d45b84d47905bacac09b216e1a75449e93213969c55c9ebc662d5f34c1a62927291e5442d24f4a89a6122604d919c2fe5cd3505a58d1395f4c091a2f52555c6b0b2a4a4d462d5f04d46eb12c587c8c969d510e51892fe8a826494b129a93d5245f45cd5f1732fa9a8bd2522be9296555c7f6fc2ea728b509aaa25d4b71352c2bfade1cf5dc34c548a569c1896ecbab3e1ca34da723c2e2cf8b898969c2e2d3af6ab84949e97569cdf96f13d22cb756d63))
(k 7 11 0xe505195a15227589544544a09fa4845447e9320b8a6a504a48aa0ee28d35152ba981242c496a6e8524912d2af9354542ae9a9ca15709928c72acaa88544a313a265210bead2274ba90b0a49791e5352d4d516915f2ea6084e8fe2a25184e9691572ec4b8a33f455c9084d51528c2a22ca9f87928c28cbb3f41fa484a89255d4484504fd6549d264c9))))))
(br 114
(br 106
(br 132
(k 9 15 0x4d458c5bd5d504949490544a095d2ac850ca8c657c5e90221a23cae9625782b22ac9494123c6d04ba82564d91845442ee5d95b1b216e51aba4a8122b1863583685492b21952bea492957456462d5d15d2c65d829235a5f5791ac598b758d830c897953c31a13a6cb6a03cb22488d916aceab2b7a6abf82dcad8d0a9eb485ed7716957c5e4afa6a6445a4c8afa2ee4d423cb3abe5eda1574322244be91e0d3644d919d2fa5a8488b716ad2857c8f0b711e9a95f08f6949170c1226995f09b2fe64c8f67c13ad29b2b7830a5f5932fe2dcd305eafa0bd204342bf9772de44b3a8c85bd0d19d23d5f5a42f25bc579a61732ee5fc6b1b22fe51a6a21a12247abeaeab231a5e45ccaf96f6446fcb78b316e1912455f6542e65e4a31b2089122cead2acaa292857d952fa0b5146ac95149457c5e97d5d40ce5d95b16e0504be91acfaf62dca3575390ae9352a270cbd1514ec0ce9a131aacafe9aa522fa2faa895d0a895f4945f4afa32ac8478b34d42d25755f2ea5ec2fe6346459d565354a56f0a895d5f4948575911295d53556d57)
(br 157
(k 7 13 0x5f56f2be0c35a422c61aa28a82be5bac633e64c6b53505b95f5e467d7d5642ce5e4bd92218d2d4b717b26a51a52ae864cbb8ce5ec67cbd98326cbba325195f0ad96f57cc196eb4a4a0a35a49a8bd95b0ad97b5e5355745ed5116ea68564a48c308b2dd6314d0c5979594346aca4a30d190bb34caf8b796eb4afe2f259434c4db0a5f44d4be98602bad25349ab3ee682324d45716eac8be96f2f2cf85bace4182ed5957d57)
(k 9 16 0x2825245d4136478b293555c55c632d423c9e90d17d57464cca8c611e558b749408f1d49b15718c574ab16e6882a24d47eaf24343f15757c23cab0929755bcab96e458a49512ae0ba91ea09512feb7869ccf96f23c5955756cc31412ae2a255c5a52905bad2a0a4a2ae11e2dd5b2de6199ab185345d4a6a82069a9ac897d4956905f5255a4b295126a7c85f5412d22faa8975464356ba85a8a5122335835241695bc6714609b60c5705589b60c5949a84db062b91e2925d5632ba122a888c9515a47e91e1561695bca6986338ba9692ba2d27e826d751faa894635b160ba94d26c5715b306518a491916f4d57f18f306c982ba5bd7f16a9a9412e45242a27eb0616f4d4ab0a4ac65a4a8abe26aa694a26a5345456f1572ea4d4af94d56cc35e42444d4af8ce28c1fa348a51512ba4d49297231828caf1bc1b23383f5692924645c8cd28c1bc3f58514d2ba2e466a4a4d8ae5086982bacfafa1fa57d69534179294fd5045f45f4ba95657c6a46cb06a8a1aa782ad7d26a57ca6857d514345bcbb84697f57c0dc34c9aaee169176bfabe318488d115d1632bacf8c197f5a451a4a11e4a4c196a0d14a4c1aee1a215d2449c936cf9694940ea4d8b32725a870d835fd5f15c2a246460cbb8ae5185753516f1768cafe3795e27255c11e318ab49455c9a83a89a8d6184545ad1692aebea4a5e8a894126a18557cd0a4a06b494bd5742fa928af95159c2a29cb169e8ab8bfad22de5a55f2ea2d216916e45aea55d51434b90baa822dc176468b19572dc8b0b491a08d136b49562ee28cb7494cd163316062c8f58cbb89c9692ba5357f26cd317f157146b2a321574a455d4d4d42f4949751572ee18b4a4b76941365195716ea88338ab16e17adc8ba8ceaae94a6a17355c47abeb78a896f2d231a26c544911632de57cb52d2478a30b1b9e5bcba95f2dd5b30d59)))
(br 124
(k 8 12 0x4595b043986ac8b39633229494f594a49352b4334c10c509e8fe5b8518c116e0afad247a7aaca721512ee618af8326beb5a60d5153c0c328cab86199aac8544629572b42a2478c53354f5951115f26a34c5a4608ac9464d821cbd02ac8f1462f559314af0b72e45a4565572c616955c4a4c895aab94158c1915a48f53c4f4be89d674beaae5dc9c9635647f16328208726a47a9e0c52eed293516e57d595bc4e4c0828c4797a5f56927a15f4e42dd695655b30d25)
(br 94
(br 173
(k 7 12 0x4ecac9632ae6caf22822bc8491e15a2e4a105196927255d0931415722cad047b1e5dccf8ba9771fa23da72ae698a78a0969494cd21c116b184588312557c1fc3198a9d8a09571592d218525334b70b1342348b316a2f25049d0c52c42d2b239e2d25ed8f04b67caf0b2ac69c84789a85a122314af1595349c9460d623c438af1672f23394d10914621c4a4ca8ce9c8654a794d2ca2cab38a7aea33aae568ab9190a7aea3145188f15ea897b444c3)
(br 53
(k 8 14 0xa7b4e4781fa458a32e4146ae85186291a2c5254242708b09b0fcab84245793b29e3488d28c3705349286926ca302744798a92a121111fa1f82148d55c194424578a51a4a311e1b8de19c334234a306291e2120cd2352528c7e86e1fa159504504cd4944950919cab0ad06729e1773f44797208f4950934c53c504bb8c98c9aeeb4a4a55ccd21c73ca795705cb0213b69c2958f19cbb95a34e5dcb994613958c67d672ae29e59d8f23c15a3f8b193909cb1667c58ab2b385453958c7f23c314ae94d2224e4a89462ae316136b1a722ba26ab98ac935534315392a2518a6a221b85644d55d2a2928245c3146364b48acaa2a68aca7219163d5719dbf0871632f628c4d4b492955c26a5dca32bc1636fd7d32a08f4d5595fd25151282565115bcc3)
(k 9 17 0x49416e92a12628a08558a316e9299a11621c4ecb70b70892822c433eb197b30c8f1420a34ec2c4bba1215923cc316e6282dd411862c4083244b72cc50836928a09fa1252829d94f0a11622bc618618b123c2bcc5565115bc22c2b4c30c63f433424a6686e0bda4a5050918c24a534b193931e0848d225d25272af95f2c6544baa4a53458cac9674e4bdb4e2598647811a2fa122e40d292892a121b85c814f314694950918c2ba494a0a1226c528de2ba3146fc8f1594e48884094f15d2a29d97b5340c52a2df98f2ee92ade6194621c2ce9d94f17b2ce53cad0bdaba57c57c51ab29c80ab5dcb3364252bb94110e6684ecb30b4b465ec8f30d2513b14d2825454f0c329e37e5dcaf951495594442e46c9fa338be843ab24ec63d6510917258831e57c3722c276c795f0ac1462c95f0a8aea34667d5f23c12e4798a2598610914a26c6f04a4ac98a5184ec4798a889860a89352b2368366ac91eaf98633b7e1861352a2594c363c15a444c329e2ce67d3b1bc2b4888fd21d6f55c08b185631632ee10a166bba4a6685bc2d56555ca68598a104d315254ec26acd9750acb662ba9d81443098a46833462975142ae8508b189a17d595dd2528215f234a08c54e5092dc7f)))
(br 97
(br 173
(k 8 13 0xb295f0cf95f23c5b8a34a437457c51a7aac8599790afb465ecc789a98134667d594a4c7b9e1516148d56458ca8a822c633e58d594a5a723c16f4d4a0a760be98a8489b2f609ab9e5ed5d2debba52518b79592ea57c69cac91e5bc9112e2544d84e4a895969d5f2ea5989a8334574a41fc5f599564c52dd2505bc8f16e438545154ed110baa9e2dc18a478b714636e30a5ccbab9ea8ab2a68a68bdb3a0a31acc50bca525349ab3e0ad4d48892929ac88be92917d574b294d59c2ca4389a9654a4a68b75d557)
(k 9 16 0x69c5bac613d69c57cb7146ac8478b70d0867604be834e68d5f23cb12ee28d5904ed7733e57d5d14f2c6a8a6a2b253cb18d398f23d414945642ca63d4f2e6a8a222e667caf93b0d3aba5a411e28d6963cafa9ea6833e9c94f2a224aacb4e18f33e479391753229a819d6cd812fa928b7564b2abe0b999f604bea4a68cbc94f53459cbc857d592ce5b859c629790acad4ed570672d25443169a9732a2518338b396323c464314b9aba544a3494146cf82e64e8cea8a220c511eac847ac69c82b29293523c2b24d5252ba5953b058d7d0d193a5fd59494595111461651dcad4a45e41355fc8f564518b39794ed4d55c6449d8b29354a4167575292c6252ac96e2ba31a2c5691514ec2d29d9592a218b2feae9734d4a305cd5d73c5fc6ccd1a52ab96ea685a4c0abe16e2be478096289a357c5b962ac8bc8ca8ea179574b1a769a82cd630cf97f23c2e65188f5a55904a94623d5931416ebb97368433ed99a35648f0e19a3564b757d5d0be8ad16e322afad22be2ce9daba629672f25f4b997f68caeafecd9632fa478b7565574a45a45e55717f026d7f55c162d9abe478b756418ab4a9ea6a4a15f4a427ab2831647abe2dcaba52b194d1292a25dc694a88ce85a55d29ac59a357c8f09d12a2345894d11e2946296eaca722d253459cb98b70a7b1666cb9aa24e418abe96531a2922fe66cc29733154d55d592ee06ed5763cbf977316b485e5575453b4447f6fc087425350cf93b574b2a5215f27613b675594d45fc565a34a4b706055757c11eaf82bed199b23cbf8cd97f2dc8d56432aa8a8215927651857cb72cc2d4be8ac8f26282b5951092b2af91e9a85ec5e4b3b365193d0ba9954d419f68c8f57c59d3b55ca084d93519f0629752be4a97f68c1a133abfa6acd91e057d0d18a2889b68cb7565294940cd13a252b2b4aac94f2f615618a1b16b58b4ed514456f))
(k 7 11 0x23451ad22d29285a5515040c534565151504af95e14d14d6b5692be62cd1ad24fcb7823dbb545650668d95454153c184688b4a4a5053b0252b29466892516910a488a31365dd2517310268ab22be56cb795915955ca88b7a829d96e24a12557c8f011ea6ad2af814aa6ad25bcfd2aea7824a534b75a4494af8929855646846297b535574ecb1)))))
(br 121
(br 106
(br 132
(k 9 17 0x5ccba8971792e6488306c5ae656ca315f1752b26982feac93a34d8d0ac95166cbe9222ea5f4af959067559274beafe5aade04eadeac97d2ea2e62eaad8a897d5bcb30b7ab25d4c555c26c62cbb98d146e795f18a26c9d079136518d367cab8278d31dc1a657d9f189252ab86e2ee2eee78b3b86252ab8ce29e0c4b7ec5823462b1abb97512ee793f0d18c534c5a46fcd359c9a84e58b57c5e54f67c66cb399355c9304898a2764fc1b89757c276272cfabe5cc12e6984898abb8d6d584ed5713b2eee784a4a09a613612a34c4da52345891792ea9ab3e53d5b05a49b6241b448a6a234af97d0af92248424257c318f25f45715f10c18c31a9a8ceabec594f1365dc672746684d8d093e69adeae813634c66adeac826d912fa3345f4b39a6ae859d6126a322ae97d15d2a2698cd63423c08d20c49aceaf93515d27e5bc26c26d5929e2798a366a88bc847ade4e40d63389709f5bc5e4bf96f09359d9f574d324424c2fe358ac97d0a797d136cfb12628b997f4d55d031aee26d390b98358c560c9b544a3060cbc9892fa1a6bfab24d56f1592f25f5392d41a246833a36ab28c8c697d1ab5655f01dd8967cc197719f464a8853d192a2318c195b26ca30b3abe66826cb396f23c564a78d606d2c459c91314d35a5250cf9412ae57d6909b18a13669aba09b34c59cb9946a8833e5056953c312346afad24fd591891a619f37e69aee3164fd5f29eae8624bca52ab82eac98bab1ea78c497517559cafb16a892605d4935dcd3159033e9492627d7734d5d09093f2ea49abe18b57cba9b3545ab1692ea5458306295f2faae93519a0ceab2504564834d44d96a54426cd35bd0d)
(k 9 12 0x6249a82bab7b16a8830aae90d5d42de8693d4fcb509a89b57418c574b495126d3d3042ee56cb7ad206d5749e93216f5749ca4a16f0da4d833eafa7a356af98b574356afad21776acbcaea869265a9a618b34cba826d3f2ea19f24c4f8ad93615724cb7aba6996a16f049afe13eb7ad26984daa2928498509750f2948c9574fd0a09295742eaa09fa524af96a19d2ceb48d5ab292aee66824c4c9fa5f456b2663d0d306a88c48a8a6a464fd28c126b49572de10d20d750aea4a9f96a050aba9a80ee5bcc1aeaa8a1a6089a82929ab1a6082ea60aae4d4fd17921a60891534a49255a4bc96f2ae9a9250932de4e90d69cc19fa4946b28c488314b78b797918adaa6a434c1544a51591692de5d45958b2b65bcbbad27e95150415929a63cafad269856585306a8a4a66a9e0aca6a344949820cd2fa9291918a1260da9282f55f08f1b49e96a698167166af9a29e982b484f4b505a4c69266089d3452105e5353042ae4988f34c09e5a95b05ab2a15f5bd592742e4ac835893264314d13049b15f26a3155904db122de9aa524e89a89a9320c52652904f344c1062c3c88f5bc9b1292ae499a648824ad5ad22fa26d5929216f26c13c2b9266999aae832a5958b5bc1822e448a6a2fa326b7a1aa78594ca90a3045e4a5057486946428ae9825c8bc96f0b7b3a294479575949126421a4b84893a12656c0ae3155d27a5f56f06256f6fd6528cd15453b))
(br 110
(k 8 14 0xfd146054acaa88a89fa62856462cc196f28c4c8a95445aa1a0ba9fa9f8629411514354f06b18a292a09212ba53c1266989e97557caeab25a857577167165544afab26899a29a0c11a6ac967604064adeac93a0b32ca9e982135067d814d4a0b124c8933565bcd32be3145bd35564a49221415646499aae832ab7a7a060936c485e9a6aea4218a09d264624d157c31264d0d18aa78434628e6159574a08d62cc184688ae8bd27a3249b19a1a252834559594a3195064b2aaea42b783159d0c553cb28594b3345575453b)
(br 104
(k 9 16 0x34ca8869ace2be5a8b789cb3e2debf867cd315f54567494274c48b705949b31651aa217f4945a9a686816a2ca7ea4a478c480d35bd9f5a45bcb2aba928c48c1a4aa8a1a049982b48544c54941813054d0c697d624305655450d2954f0b2b0632649462ade484ab8b3a7e5bb4a1672fe62c9334c5046296505949b1463156f495512be0ae966a08594aeab22ba5954143457c57caea1a15957cb30aea52564c5494a4aee05a4a096520cafa4a29a5758b23c0cf8d246a4a6285dd692ba169295511692ca545414354f33419aa6867cc5062afa5342a409367ccd59c0e61362bb3e629a692831237eb2b1616ab39a69ead218234c34d591672de2deafa7a9080468d24d98a2d449418a468ad96f192928b126c9d6243049e8645ab4955f03566558962c625674f431253cb395f2ae498a706d04db125a8915bd0d091191434584ad98a31267cbe96f59d2534d5d016f214cd6553d2ca08d31455cc4aca86aa29d8ac85f589067cca858b12ab98aae9594a4a88574bf94f18956c8d16204eade24d5d05ab12ac8ac95d15d6255b08d312a89662fa624306afa7e0aeb3eb4ab619f5bc51866ad217a2c55d56414ed9aa2b382c4b50c497753cacad21625dcc497d036b3e28c4891aae8b89595450d064aba14610a574696245e83884fcb7a9e4186313f0c914ac495d1cd7718d0c4ab618967d4f5a49c8624b9ae232551051b5a2fab385189497d15d9f5748d0ae84989b5a4d31592d25f4b52c4c549509)
(k 9 15 0x5942b459469d893f4ab8284fd1575945a85a8a72355d4d4a08cf821c6b126d182c4fd15d2f43f4ae8bd23dc14945945e9510fd0b2aeaaba6a2d2a0a1a1412f4099574b497a9e82a2488509675a4bd4942caa89214355917517705a58b3f4951772ceba8b796710d5dd6550421aa082ceba90d504909495dc4a4b79415642ce5fd650b3abaa0a7a5a8604b2ad20a15a5410b4b3e1acae97a044ade53caf97f27c11eb495d2f559494cd0a895d2425a59f2ba24a5745f604bd18216a49433e55d5d14d5a4a88ee19f32673d5d2a22b98a0b505088f5a5252f406e5a98214e26a5a82f2cf96757525314730c08b48370a121ac08fe5bcbd15705894d574a88fe6289613d0b50b129d0d30492819d6f04c95d6044792656cbd048995574b485bcadabacf8265510a7575593149b0ae9692f45445a9574d45745aa4a2425745aa1a5c82deb2a822b25045a42b2ce9615753d2d4564605290889265bc2b69491a5045fd655a5253353b05bcac84f8cfb12ada522d25644eca785fcbe8aecfaba5898a2e2544b489f1392e2564b12f427c27cad0508990da245912a227c2b647a825e82aebeaba544b8839813c9b1b44889486355c9f15d0ad264574a891ac498a9a85bcb3b2a2b259caba52046ade9a84d4baaae9498208d4d42344f84689f55c27d594a40f2ae8b78ababa9496262855cb789f2eeac93504891aa885699d504bd43509))))
(k 8 14 0xcaaba64a820ab94eca8baa82b18c48545953245881f8a329416528ca69926688c8459922c466828c59428c4cb1264aa2534a531409908d282519921412a2d4846899624d52bc534b28a09210992bea8b1252a1aa7831a9a93d3548882d26a96618a28cbd1812752511526a29e504d50ad019c9b2f4569663022c6d6af230257c69ace929220d52aebf8a33023022be4e4b79635645058d4944e42b2698c0939274b1a4a5e85a4a89aa4942be504d51a7495630b709b1514ec5e95f355594f4c31610a79aa55d490a88d127e595110b495116e3c9413553d334654654362b794634e598a08c3565510a3122484d50af8bf8a3564c34e40cd1b231429ccd18651aa255d5929e888359aa17f2ae2ae28d5930d3959435535374f9)))))))
(vacT 95)))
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
(up
(br 163
(br 168
(k 9 15 0x2f474817ab29d2d184348f3cc3bcbe817ab29712da5c872cbe87497ab28beae2e09361b524dab07089907ea62315b52c24d84e84c8e117a4d85b23c2f44c8e120db34bcb383a48f30e24c2c21d2869261753a42c27e8d54849b16706950d59d892da1f63147482547491e7887485c8e92b2cba1aba8444af0d5474628950b918215e6aa4230a74ac23d8749e6e780d2a3ab39ab1ec8f15e30e2dae792605eb46be8be97532ab09cf26d2f60c0b916c8f0888f31fa5292f1721fa4742944348e972384611a20b916c9923c15e8a85285c9322bcfd07ea62132628a1474ef24c06a9e6384cab9e6cd671670eb15eba92a0b93f5211652f25a4b3a5e418274af1d6175474868c52e4768568af11523a5491d2ba5d4b3b6673cc51de1856bc4348a91d59cbe85c8af575831d415a3a515047ace7e852a1a344f318923a141312c297559cbe81812e49560d5d08959416720c478aa1aa242254fd1ba3a4891e2ca8374af088a1a2fa8e94a23a5cab24c860cfd08311e2e57508f1de9782e4b49fa35423d2f2543f4b28ba9652fa869d25e8f611d2fa22a475bf5a43224c97d13118a3a4bd594444645610629af6541724a9fa2b4255115758326d93)
(br 144
(k 9 13 0x29ac196703bcaf60cb38c498330460cb38b93f55d03f50d1d21af654e08e91723ab06172b3aea07eaead59690e7926c18779190a51867e86a8e9093106534fd6a41aa10624cfd5d4654b4a9a50b0e19523ac48bd29a0af31459cc1077b06a68c48cab062e4fd5742d26e46e59506e5cf655a96accb9fa31477877b560be0748fa2fbaae7b0633eb3aea3db7608c94d2c2574b282b30c284933f5bb61c1672945787e972e7814a628b95d42b2524af3145caba0578b9314755d5cf1ec07517a465612b2ca8b926d8323c29a628fd67ce78ef1362e5752c21ab5846ad651b35a45a4a11690cab120d99065791d1362e4c5585a961cb3a5e0b5162b081ecd5574ac8b08628fd1d626c5caba2ca3a46984d85aa3a594648a53f46ab2a3a82e48f0d50b93f4831a615d2d2594fd1aa4bc9b2f44745c8478d30cc9fa434b916a2e45e9a6435955941d2b2961604ac82e5611365243ac36a7e90d2e44daca182acaea09b35417a4d8b28b2af25c9faae93213659c5a4654ba9672d2548bd474182c489b06255d2ca584b49062c24d9fa75811e62aea5a4778435652ce5a49316526ca553593)
(k 9 14 0x2ce38667c39acc869b865086299f5f43bc274758af31593564644c086ad71302c1833ee0ab264593074ae2c396753418a534a12223ec648534c51a64a8a69d2a48b384a8e90505753f420cb102e5751ece92f44348e84189b16723cfd384e09b5322ac8e91751d2c38ba8c108f1a269b3e59d4d64c0cfb2a385b359ca68578c12c25340ef64d4d5643f43f4bd07796764d4d5d495066571326625750ef53415e418a691e29a33a2a5880cbafa5eaea7e90d29a74b7618a1672547495219f3263265049559c16a5d4b2a82589fa0578bd16ac9975565150778d31a223d93534f30cab6626c26cd587e91d10d13670b3229a60b7e1060a6b76418534fd3124d8498833bd93017abc87123cc315e10d282584bd1c24d88e9150649e60de5e8e1434836cd872ce97ad22ea1c22d45097d60c354798e106a8dd093434af53593023c7e8f624c11e62a3238453420ce11fa2ca8cb26e78c18c50665833f47b0991c23cd196cc69ace1de2d2708c19fa0709267782bcfd2323bc7088c8ce41b260a69c28a9110c31c2214629fa18a33e59cc1a2a8c91e08316723ce115e30e34c772d24445c9e65881d58318359c464708624bcb0e60cfd05d595306534fd0c115a30c3f4b9464778f6dd975534c188e9fa35437673c831a6b387e919159445790e118a15e7ea1a1361594448caf21c2868ce23a4642749b1de1de3148c8bd2e47b64c29a8e8b91a609d20c498508b916a889c20b39833054d2228c8a699319517a3125e54d5d43325e51d1c22bd831890bd0f6c998359cfd23c22a5a8bd10629a52445486ad2444af1890af3f4eb1112e4f32555d)))
(br 173
(br 180
(k 7 12 0x4757524a2ea3f49290e1faca87eae272d750bd32a5c5256ec72cf318916552cc897d13123a5941d25e862ae292982abb2e18965c4c4c492555c5d49289290d2ba475892827983f48e92519923a434f3624abb7ecf83a4419912ea798ba85d4fd21ac4b76c382fdc72ae1625647499117514924a748b16ec43b2e11d24a7883f57524acc832aac9a65d50d67d6b)
(br 92
(k 9 14 0x2ea2fca8a628e80a95d48715d23ca8b5e2a298a6a026d7562469a624d4a8a1a03d82d47690e478bf69c2ea4395917eb8a6a0c558423c9886297152c21cbf55d1d30455c2ea9888f16124c69a9608717eae81f45faeaab869ccf997624ba85e5751f54b4d40872a2baaae0a918a34d752a2a5a1a7980d2aae58d7d3c421c4088510e4d87b2f45884b89305497a2d4568be35a5f48f1f5750ab92ea8a6a2c60bd2e2624ac8995d4c2aa216b17c1521d4be9515d40d35d5ab3c48f4d50d3a45f4b8989306177575190b52a2594b08c547433eae9570bd16221a2c4664508b09796a47d21d751bb34e3042ee438b891eab9513a45f8cb9570f36242e247b4ea5a6a1a706957d69d6306f535285575c414b3157d0d3afa5ad355445c4ca85885897ed398357420412a4ba3a2ae69c47821d991f45f8ccb025284a8872fa2e2c097a17117117a9a9422c6be962baa627e81650b090e32eb88bf4d4c12eebaaae0b8b12cf835e43b0e2fc09b942434629e669d8967d7557432e69d752d65645faa20fd2a24986055726c6ecabb7207e90e2f4ba8d28bd5f48f69c3a46288f19f0624fd18a5448f65cbb92634cf352d25)
(br 202
(k 8 18 0x1251aa34e1513240c94d5151632a44d8ef15149465c4c45d82f989292cb9520769525093121a6495d2f2e597734e4daae5686e89b0c95e42b4548a51792f48f05e8dd53492864a6a508284c917a26457a1a1522f5313f43bcf321d7504987b58c7996b2a208f1aa498355af20c4d89282f24ca1a1791a4c4a6a7e9862a24946b4ab8ab8f361d352946bcc49912325e4624bca9a5451d0a893529a1d5571872ae7986c91d1322f4364448a9179264c4a9a7ea62ba8a8ab24a83395710e0fd67cd38ae9e65ac0a53f49ab3eab8604f33bc9315115723c6acc519f2bc67d3120c04b58c58c6769c37ebb83125e54d1754c4fd24acfaae4d97e1fa26c5942a47e90e1915d4b897726d57043ad626a325755440b52fad3a825249a87e92503f6cb99f5d59130e376bba6aab829a5087d1ba29a3249a95abaa2a0fd2845684c8d5aea43aa26184d49894955c3f551384e9)
(br 224
(k 9 18 0x1353a5890a5136ba8564386b8aa2ba96321d970a69d22fa34aa08be9835345e4bea6a7e81e36f5893225f5355c42fa9a96d34aa09fa189564324acada92a960c32c44d84d8832fc3d8c4878d635f4c191e1ab644c198509b2625fa9a0c952d255742621315f4b8a962fc262be98560cfd5440bd15a9a94d3a416a624a68a913211e588bd3f48711502b4b14c4fd05e91567d4d09b494c301d4ad1311422f24648f3f46accfa4a438bf47411e5e5350b14c4264d519f2c66ad4d14b17e67d252957569c0c11aaae815a2848730c2846292620d755343146988349412621cbeac674812620cfd69c69c74aea3025c52529a05f90e20cfd074ac6a692509288314a439fa354a115a2fc1422fc873a5751842962c4a115a2fc7719c294578618e13a44741a721c61b129a858da72ba058afad38bd0d3b123a571306baa627e82fcc08625a75d59f0d39a6b1a9a47813529a494ad21d750c5069cc497d21cad18a7ea960ad1c2cb8594be97565c8f0454875d4ef3a47b6ec6643029899767c56426a439833a45faa2b58d38664d397e262384b157462434e26a142be98243aea2a274b0e15e21c2ea71d832ee09f6ed971ec384494d118a0b6b4ecf9772fc312608c91620d39fa4d4c12fc2445298a3b926a59e60992f220ca126249423a5090d32460833e5dc2b0bb8c52627e9365297e14233e69c9b24a0991c2478ba2ca0fd26cbe8ad18a9a8f233e69cbf52c5349a8bd02d4569895d4a6a6a5953104da6a709d214212524c1fa7092520d9f131093136cf97e11d041b2e5685dc9889f3249b21c6284c45a94a19f34e7e8b526cbf5d418a2fc7092611e618624cf9874d4312baa6210e1e4d395a4949b52c4d4a68a689a8ba8c55345a936595310708ad17a4785349ab3e5dc9b30ce912d57)
(k 8 14 0x5754d2d63cc58c53443a62294bf2b20a909908c9352854d30c4d8928f30a69524d5bb0a8b4e3cd87294950494991da2321eca51af47498982438535a72fd7504947e8d3264b8b760be9852646c9fa495a7021c3e926508a515a79a9617510d22a3127e92521d9700c3435715d5971992c629abcb7e0fd21c3b8b8931296cb8b08a593765c7b5ddbb06097110e7e8989d2779262ec5f85f90614d4c47085347492521cc30494a5262608ba9aa2ba779262ba5448314c262ba94b12565c574a89de3d8c48c4ae229aba88c8e157424ab68ac8e95c41713f5315d59708714d1d2708ba9592a2619a647b4ed5957)))))
(br 73
(br 77
(br 151
(k 9 13 0x34e34e1fa92aca5f4b689297d34ea8972d185958719930e5946544394d5b5571bf2b2928ed34476b2a3156d0dab2ab2aa21fa2a223a4398765431257a9ab4b261a737ea58be9870caaca5f5bf5445356962c2421aaa08545933168eb2a1da654d3b2662ccf9a732a7e90e151474be90d0d3aa22faa09fa4c867cfd23ab88b698531232667cc5ad232662cd3b82a6ac61fa4745348e8ee2c61daa88909511dd950b19fa454364628ed545110fd0fd58c2ca7e91d4843f48eaa25cb0616d26a535a70b92da535a313516315e4c9952d25358b0545bf39e67d6330e0c916a7e8e970461ccf8534528b558cb6b7e3b8b187e9752daa58c087696d73d514442622624c96d3f461ce7a3a0b55d47e8c0aa276972c18e618758c2c65d4bc8d969c34ea89592ca5a47054d79d9331602e593594996fc05d38e654d7ac67e9150dfaca5c4b096d4843f48a91d0749de4c4ed11523a438d50b29853f46e91d2655160d91)
(k 9 14 0x10e1975d418a7eb121526354d67c2d2cf9512c609ab3ef3b2212109d2fd9f29612567de75758b03155d1d258c1d24f8af1d4a8b0607eb3e21a7487e97eb18b895d1755645c41e54d0471ccbf62c14d4845f8e96545c85f88691529a74a22c191ee7821ca68ca8c52ea2e4e958c2eab68ba8fd0c54456352c30662d5918b0fd4c49504eaa22ea3f46a8b526ab19d2778bf0e91713a6a5826af39fab896152c1fa5f8928fd52d510ba8f213a5f89290eaeb161151613f54b073cb54446aaba0b93f46a8e78c54455160c2fc172264bf09a8c52e54b3f418a3554b44416a654989fa4d42d50d3a56323da704aa9a2ba2422547760c1d4bf1510f62e4a09325a4a682e55d60c43c5085a89a9724790eba82845c8962642397e1612bac1899704b4995306c49650b696579c58cb296d17edf861c6160d4d484fd1310892a2578574a6b3e15d2bd830fd1ba284875d43063555d2d25442eacf85446295ec192a1ba2d4875645fa2215d67c23c8715d2d25f8478992ba2d2a6ab2928b283145ab82445632d20fd29a4d56322a1fa354868c516ab49c203aaea604ed1fa4349a97274b26092b3e30ea5ae25342425659f0a52ca4948732261c0cfa42df8e6645630b28d548474b260b297d13adf85c97569c26ac497d2ea275cb18acba96478cf87332210e37e258e984cb7e2b84764c64d772fd57))
(br 119
(br 98
(k 8 12 0x15d1c22a44449294a26a5c87e87495d2423a89114a2e45511d1e4991512ba708578b1b7e079294548af60d4d64c0fd4846e4d2aea5a5ab0af2fa57473cbeaa2c18544ae9692e42a23c8a6969484a515ec98f61fa494a885c8e90fd1aa908ea2c6484a88771724c8e1077172312635cf1490a69d287ac617d316a6ad2df8a683f53143d835ac29ac1867cba8b962c2e4df97564cc3861d95172c1aba0af2fc7485acbf3063a45cb9e61d5114d18b2d65759f0d164d693cc0fd13236563163356b4862c4c9422a551474b29712d2908792ea2746942d23db2661d512c62ea2e2a89632d2d594a04caa2484b48a62a24844e96315c4749a89d242544772e52f)
(k 9 16 0x11d19f3067e91516949437eb19695343b42c4aca2a15e294d50444b4afa544951727e8355594946714d1fa4742fc3845a92a2e55d07e9152fd513cc3b47e8b50a8912254242544b49fa454bf294372694b4ac61a52955130e8e83f56516530e8e9729786c8b91950e15a4d50cfad29286a8b104b09d0eca50fd2e52f05caba798fa0fd1aaa88a6ad24844845a59f326c58255111350a5364fd058cbaa9a2c65d499294d519c22a4749904c94a3240c2265512e4fd16a04ca42529aa06c94a2d49908ea425a4d51512d213558cb494d1745c469d632d261d953f58b4bc60c60c3844d4b962d5d05c97e23a5745c8f205c8ee5f87964c4398754461c1845ab2622a18d1724a9fa23a5a852a4ac5ad27994222a3b410a5790613a5443f4a686a9e6578544fd29a4747e8ed544b694d64ca52fc3f42da2a2daa5e8e95d2e43f4ae94d0b91512ba8894d14d5a45d15915d60c594aeb56b087e91d29aca92a15e25ed58768e209794d30c798e12a433ec98f32bc950af2fc4716b0b522a978f30798fd2d45281e4a513a2d47715e16a295952542140cab2669cb590e9a84ca427e89a9e65c8fa061122484d51322eacf8242529aa30604c94a6a8b96ec2ea2c49094a2e5a73f4670474d54840fa7e8992e52f1690de8d32eac5aba05292a3087d16ac98ba92f3262eac1b0e79942bc80b52a5213b44543b48a95210e5a92a17d2d4316978673f4a102644eaa2768544990c59932d64385a87d0bab5643ac69a9fa5c88a9c274874861c7494d484ae9da2a25d4c39990baac614aa89320e15a42555d444294f34742a25f8548b116a4a8a105d4790ce439720a50532d4b49122fc5085f82945a8a619c870a516279972218254b11711325a8a11692a258ca502944a8b514c871513cc2ba5f4950952945a9325c8ee050ae2909510d90a52e56904284c92a5c8b5575953f531))
(br 59
(br 105
(k 7 14 0x12a2845c80f79d35d5ab4d4b90fd1da618e169d8709a986384132384fd2e40b530c5ca1a0e10ea2d4c31727e8d53a56317d29a1d2535590b96fd9323c13c1951c2494a68868fd29a495bb5a44c4b8aeacf856b58708c51422e4f3)
(br 203
(k 8 12 0x9096714b24262830c7096a74892858d711327e8e119c26a2824d44847b3f5630929112ea6285b4baac67ea96d38564b38e12842ce929111fa5288e8fd26a1d2b295116a888fd1d2c4ac60bb9fa1fa2d589385690989653f474a42c987e9511632a27089d10d26a182494a09352c474ac6544909fa508868a89692428e80fd4c521264a51c262ad618616a4d4e11210a55444745884c94a3989285489d29470b5613223a289826284e83056d13a9a8304baaa25a51d06296a1c23a4a9434326b494b1710e937e69d8958cfd11d484a106096a18a2ea545114345d488a3a3b45a4275514946ec595930a8aca5c45d53558cfd2e48f10d09a8c55c4868494952423a8494c51523f4992943f43f50d0ed24a4d47502c5313f4992e4434544fd3850f)
(k 9 15 0x1a71a71bdd30d394a61c242b690f10d2ea4546e91d544a91112c23a4182ba8ba951445a70c3a421895c4b096d52ca8a5e142544f331470b0617d5a4396c1aeab583cd690b296d304d3887132908b69af3a6a88ae88715d3b43767049910e9096911d1fa306ae9212a2494b923c5d460cc12ba1fa1faba9512645d40c252891544f32fc18315492b0e3a660d7543d9304bcbf0e93847593a1c20ed3ac8e98a1ba12a6189d10d22a5349a9c2749520e10385835ac5307095223a4d4c123c0ea548fd26a97b3e11d244bf2843143f44a98613a1fab19c25888e0b8989545a704c982dd83854d0ba95d1c2a6b4e0dd23aa8a5e062a9a0c15b52121eba8312d39c2aeb3e1892ea52837486a5e474474f32a46fccf85b5491712c290b4e1a53128e9513ccc552d83053421d0f16d14931487b06bab3eb587e96503059f18a1426c94a47432ae99ab30614d2da528b969d21060a6a294b3a1eba834eccbce3842fc70b5623a3845c85c91d46583574594242da8b3b1225dc516d2ce594c11ef14125ed39656acf382ea8695d22a3548e8c21724c82944b98a2a4ed60d5164c23add874cd5b262ba6d43a488b0a3558371cdf83388f1511fa4d52f1191fa704c6b265ad9516b5c43148cb0614a30d4d6f45cb5e13518a3f56b0ba95d14d18a474fd6243a47e8d54845c91e0c51d2548f61fa18a3f54d0a69716ad354bd9f58deb)))
(br 95
(k 9 14 0x132628ab86aca14bc798aba321cd1d02dac1b8e978f32d657855c9094a5743f4b907998a60c574fd2bc4d423a495695acc184d48706112d9306f1fa4d41bd8352cc1060cc995729410e1ccfd2e5a733eba838ec0b063021a774d8b3ccab8284870961322bb26a8860c60c73474306cf95e23c0e0d590e528d39951729a8c50cf9a74d45c860cd594a2e5190a51722591e15d2ea14a2e55164cb59833cc3ce6acaf0af0a11ccd5a3a238545a73761753f429ad799119169c17d322d7aa2535bf55d6b35605d4a13cd5d2d62ba2a2d386048eaa297b561da4545b4ba91d2ba584fd16d3154b60c1fa465210b91222bd5d0a5172ab83a48702e45710e4e8832655164c2b7ac22a6282ce60d513cc13a388733222b84c89924262935232158ab9511752a2159e63785d5152425441b41845a8ed1cc3b0ed0e21d44b23c5509aad61353043023054d2827eac62ca18a2ca7eb2a11ed5a421fa18a3b47ea223160993f49290d18a47b56a8b123065dcb385acfd4844d4a68fd58c1fac1862c62a5e23c75092b1a3f4869321833164e8c59fa434f354459cbb9831e737e59cc191eae95e0b1982c58f329a1772ba629190a11632d47308f1493148c8fd2bd9509916b2eeab8c18fd5742e215d1bd831712ea4c93a13264aa288860cb198ad5a3a07558c16a47aba0c13b55104a89d1328ea3211e20c2b814a57461544f3057264fd2e5cf)
(br 71
(br 92
(k 9 14 0xc10c10ba0f35b41f57d5d43cd5d2d416a544ae98a2a22d42d444a6a549da2ce1a62755d0c5544ba8b495d2fa4c9591972b2b8aae58412a698a95d4c117516a2ba7091918a888798891693152f474242ba9691892a49a8b48a5aa218a34d5d3cc18aba95d076952215514440b54d454aea264e94340755d4c105d49d3b5512ba16a27410e4e932171304aea3a698b3a32137167574b496a1321d2575713040fa1e45b274c54940c497562cc9a6ae09870ae9634d455cb19754c5a70aea6a10e2658905d4d3b9ec589ab0eb8b560c5b222ea4bca14d45a426ad38c524a50b12087132c99632ae61c5e4b1b4ebe873d8b14b356c3ae2a8831297b262424bca5b1626a5f4315510c495d21ca5a4ac3aca125594624be88754454454492acaa585a5890b10908b1294629425f5714c4316a581e43e9622c65c42d43e88169c871e6baa6acb8595211cf08e942c4aa25745d434ebaa1e5f46acc388891d3265f575574a88ba98558d3160cfd)
(k 9 16 0x9d21a312528ca8af34c4345a91d14d2a28a9c209d4946a859d4d0acb162b259d93494af12124a4548e94a8c8528b505a56d1a6a6a2a2da5944a8b49514345a8908b5475892a458c9081327e8b56243cc4c8aa5287e86a91d48423a4d56d07e94a14a8ea4a4389a8b69352d46a8f217d3f48ea22574872b211d2b22951160c4c93507e91926aae96311d1fa2a5112d2a692a608ca886ad20792d4d507916318952cc1b561312c4a6ad2654fd0b5183115564a6b4609d474868fd62511384a10a8ab252c58d2f0c5a9a90859c3c8a6a42e7b7e0e21743a862571305d30791251fab891d0c4a96798e165c29a348265312da26a2baa68d27584849913a29a549192947085648c8755c42eabc8a92325654d1893844b6ac5442bd590a496a544548b195d3f41a4494eb0fd2957525422aba9570af13a28452aa297847452a5e3542a450a9a09d29499485950b123a38412f24acfae23ce07028454a9a1d479a3a6981e47e9255c4474f31c2cbad22a23044e84e93229a275190652d25487e87e8ea1a214c5a92a21a3f4b12bc152264978264552547302643a8e6294953051d08a92a70a226284d45496a2d20a08ea2c5752d25a85a86d10a549fa04a9fa5883b57507d21a3b44c9a60654a0b2e6ad7558c5d4b494162c5045c4d389932a6ad7561cfd2d4c30615693f45042a2c4a1a2a2215152a429ab49621712c25a49a9fa454b5384e9))
(k 9 14 0x1310495692bc5a4c12eacf8d3824ab49624bc3f5212eacfb160b921c15e304b125edf8ac96d1fa1c2b49212a2f3b26043c62aeacf870898b222e466459d516fc60aaeb58ba869cccaba545e71751a748497b56c98c99ab12f67d637ac1aa1f4758e125eca8374a118a385111723058b0af3145c8e110d1423155105caba58829a578758af3f595172908c382e4fd58ca8a5ef385887e8790e12c4a1057ab24bc574b131409162c59151434384a10af12f544c54442dac98c5ace18b544b1a5eca84d5812ba2c6b283152f544b96fc1a762d190ba9631ecc51c216562c5d4565bf64c2e226575242bbb7624a0c55d47b67c5d4654b883145caea9083decaaca5c55162c2a47e93518a474534b895e2e5634bdab73c69c24470ad668c1822bd9331669c314b4b3e2221c2b49621822d669cfd15e908588a915e97bce1a70579fa29a5c53534e97b3e0a89cf7dcd3a5e19d8b3265ddab11c4949a810e7e8c54c475aea0ba921314992ec3f44c8871c258848458ae20b12e4f327c26a4941624c9fa5c8e143d97))))))
(br 93
(br 151
(k 9 16 0xc8aa25d58307490e385930548509932d6326b3aea908c883847b64c23ac1b56a89637ac3b4244508a88f6628544768be967434a90c995158d3504eaa20a526ac497d135654b2ac616564461cd39316ad753f4871352da5844346a8c523ab489a96d0a147551385b3070951444ca8b90c2aae604ba8b973c704709951725a59f14d2da594709512622e4c8ac61422a4568c517a264708265212a25d46454d58ca89672ea59461099445cf172c9867ce7ac65a4c3b5604e8972e48703e93a284e10a917a0992442a25690e988545871692a2b19c237b664182454d1723266ac3561e4be98a488b926429456856869d7516313a6ad212d2c489891523aa89523269a8434a89672d25283396915a5c8a881751845cb5eb1b06086c98a89b359d313f4870a8b060b1a62c9983054aa23f5af0e969c64c2a45d4fd6cd6721c34e59d752d258d4d1dcbf02e4caaa211524a43ad22c8b2b221652daa890d29a5f42da635412a25f5a733e2a25348e88e94d69c509af33ec8ac60a69655049896d1425f45f450b22b18b18a12ea90858d852ca5b419c594b690e769150b29d234e475630e961c98b22a8b0618755c5d5212c60a892522a4c96d19c3b8a88b19692da594fd22a494871892da099434594a6b6a5f4534b2b0a5b56308729a4e8624be9692ca7e96d22a4955115c5904c8ce1dc15a4d42caf22ca5a4789d21ef61cf3a624383f48a93510a35579099151214ba9694c44d48a83f4b921c384b49021fa35492951264e915d9164c9b)
(br 171
(k 9 16 0x7489915acb86f21c18a4c83d8ad1f415a48a620f6079314993ac1ba9890e1422c4e10709421752a258cd19b32b4870d510e908de2e48313e12a3a4354a6a42262c8821c708322baa9a7e8c8aa2d78ca9c25b57931a292be8a68e11645d5c50b3a9a494382c6a6ac8b3e13a58cd79776fc6541313f4871c25c827cbe9d259c590fd1da26210e74a6ac8b2eb58a885449f3a4908ef8b294d2faf796b7ac2d2f7874b96151564b284855172c9912117d5a4bd08a97d26a749c2cbb261322ea4a87ea420b927ce91d24345c89aa62ba8e11351ba6bcefb321514c4262bbba64c4b29250b94d57732274b0e64c262ba9210e922a494591713325d41faba8ba9714d5316459721c2f44d4be92521c355211491914d4e90e1171274bc9755659f0b8952384654ba8cbae27eaced98be04c49917aba89d0f264c5f2c61111d21d2158b60ba9fa3a492b662b23a59310c13512e7490d09a90d2ba3b4b92d22ba889954c5b315113a5643a6bb91524a5342fa5dd3522a494a6b2274b262f90e4d84d8b493e0e69695c5b33466ec444568fd292d78b185753126ad98568fd26ab5b3e1352b4928fd1d2d390e23216b6fd51091172218988c99633ac1514c4fd2e48307e9515acd39770a8a62d990e0d08835d4b1b6619158ca8b264d9322d616d2f24d89f106c9843969322b182ce43ad668d75534bf)
(br 181
(k 8 13 0x1524e82a4628e165d691970748fd16c6a8c51dc1fa988e120c09894d2a45f3a4908f61521423a4595411854c4fd645631af0a521c41b3e879df322a69424956d26a58c87b4e34e5b44c4a6b3eb39770ca8655bb5dc5c8f62fc2e45e906e78c98528b969c87b0621e1693f44447ea62172589fa354438e92c69abe21fa314c19950749524d46297ab2862a92cbaea3022ceba8384cab22e1810e59c7770c1223848373da734604189f64cb393234ee7b7e0ee0ee708ad30211d694b2ace1d2988b6911322c98d39c758c16c5b4b38f6e7b060e39fac89b50e92224944d47d9251326d4b3b22c9821ac184a84e9953a47b17c1325c8e120dcf65d51)
(k 9 18 0x830830ac9d52d2ba85a575495976ac29a748be85e8d55a49287e8d5574a6aeac38c39cf10e1dc1cf5d49f484017c9561d7d0285754c45c8ba97e4f9faaeb0605d4fd65c83135060d316cccb9fa5348758c0dd15a889250a91322e4709d22f835ea88a94441354c4a913a749252fc4d45485c854a624384385c8e12655924209921c7089e13221c535312fc830889252947714d0993a49085eb7e1d2214484a51152421d2584ae94d2143c932c181727d9314449289a94d22a7490e1aa4c49289290e15d58cba841aa24c97e4d82fca50454873a4a90e90e92f4a6a6a0992fc4388a95d0f22ba545952425a4d515114d5d51109aa62749364fb260408991f4758e120c0a55d4fd1d22b4284569063789b02a24d9321d243b262ba09926c43aa2c184d4fd29a3540b93f48726d632fda7043b5615a09a9fa4397215d1e4e164c1c22425d49931416964d672b44f0c51bc13a5d42ea9bb56c19b32ee2c66ac58d1124a0b19fa989671151fa4d4e95d5970fd1722222b45c8f22c65dc0a27e85356721a56b2a2e43f460d0d444950534a892a1412ca534fd264c30b29fa4d4b90b9384e973c2947099504394d5d420c5341f4a5262bab2a7e9110bc9492325a47d08cb2a5a443ace0a543429aca9112d29892a5680fa8ca4a3841542622a9320c19651f4bbaea2a2b390e23a5dcb2a427e9720dd5449a94d1693f44d491015aa889d3f4871325c82e551384e964c5f03849d574b48d585a4875dccf9675d40b897d4c4fd26a438e129ab183f4568e921ca68a88e93840552eeba8fa59c172528a94c44e9fa49426ab195113a7490e2eaa68749c22f814a2748702b53121d355d470a1ec98a68e90528c53f4928a68a896321cad151151384e913da71dc7b))))
(br 193
(br 57
(k 8 14 0x12a21c1fa4543151d2a429a2da7eb2a444a51510af3f4b91ec0fd2541122e4791ecaf17c54418a3546116a578eb2fc3b82f85c9d22bc4c4748bf69c0ba5287e96d2e45a8a894d2c62d4bf30e0c91aa3145aa220993f4868c52e4af4bc9b01627e8ea4792f05c9d21153a43c8748ce23da70888869723a8a88fd2421fa3097a9793618a284408ef08a91d23c77869d753f54b0304873bc8c8c50ef0ef2bc9513e0b90f26291915e47aba13e15e21ca10309422e4628d1295513cc2f0a6b0e27c534ba84789f73c3bd875746944f84348711e27d875443b4528bd05298a1fa5c92e2bc73c2321e4c56acba96309948474879314354d118415e294c54442d4768bd163314ae91902d48717a1a96d3f4b923c7b05f93e08694a3f476aa229a17567c5c9fa908444b15748f3ac0b9544b19d217e1727491e17e23c5d4b19153a5a70294fd21a475631636543b8a89634452f26c43)
(br 77
(k 9 17 0x3a4750fd2e48887e94d050a421d2a8b2a2c25c93e0e91aa15d5d5a54842ca58ce92c2485511ec222438d51752a23d8670b19153a415d3f474aea2bacf8baac64391e2a257416ab19152a24397ed383c55d22a2ba8887d8b92625dcae9fa11521c6aab21413122e56d2ba01d4871aaae951444672fc172b290d165322b19153a43a4534c396d0ba9522e42f4528b92da4f8f60b0b2a23a294fb172c396d23cfd485930544908f616dcf33e58c5858705aa42544771632a211d544614a696558c610b696161c5b55111d1aab1b2a16d64c528628d558d111641cf35eb28d558c59435477187655516452f0e92221513a45445b27c17a2946710e17215d61c431153a41d45a8a54448f69c2541e4908a627c77cae85c85b08e908574988b961c2945c9872622a8b938e438c50c39cf5d48e8c51e5210b9254533f421c528ae843ab2254534442ca5e87690d2e4e964c098aa2484e92eaca83a9650a091d5449097a204ba9722d4528222b6b2661cb181d24e9da0a67e90d2e465458cb92f414c3b9632d4874bc2f07e9112c24a82e4ba8b517ce91750a695d22a5451115d2c27e92a22a748575110a515d2c64c9fa1f66a97ed383b8bf05297e7d8a690d22a7485285a8b19522f8b915e17210a2a4308b958c61d510992bc533f43224a886aa2454ba81ba4c8811722d4950951ba21c6a97eaea22c986a83b8d5704484b0b2a1653f45c50d2e42da5959516524223aa8972ef87e8b0a3a0b521aa09311312c28eac645416d2c2c38a114d14a28563654584b69729085c4b296d3f45c4c59612da1a24ba3aa88b230e584b68cc8af30ea58534a09fa4c44c4be8a51428eac61652da7e9151c12625e51d545914bc57)
(k 8 15 0xe932e6282a4ad0a91c214a65c4f0e143cdd21c5c83b55129a5d4488e1062aea5c81e460844b1216a454a9232568baa625048cac62323f498aa21faae972438a68b38a09673f4688e113118262ac623a4546245495a16764cd598aa8a5e09923a548d523214d2a4528608af704544aeb2a151294758af14d73dab3143f4b94843f44887e9721fa5348a9c27491e0ba90e568629511bc1527699717a56417a7ea421fa454a89d2478909cf2bcfb0568b9274544a90890ed0ed1f6448ad1e4a512101d54d484294ad1212e57506293129447462972a892e0890a24395e7780ea0955d54d29425ea895d04e9327e9727784c4dd22a4743a45f1153bc3bc37486a220ba8be6e9fa52858ce10988be7e96a2c60be548574ef0be2c6989fa07eb2e2f8a895d13a77a3a5c90e0f20d10fd2e47917c6286a8fd089172438654d5484ef2bc57)))
(br 203
(br 43
(k 8 13 0x1723c83f4b93a45883ec792645301415d4b693569d633bc7982a214a7e9ba3a4770e901e4fd374a516a26a3a45444347493ac48294792a2989722f88e8ed0ed2a23f49294a1da3f4b93bc7b05a8a882f9572a4ed1ba7485aced21a548dd5d443492ad21421c24e84a952a88dea2a8881d25a8a925413aa88b589a89524aab8be5c82d6778ce1dc2995709a96967c4d55717ca13f4c321c1323cd1d0439fa2f8384b49313f479ace48426a708254629fa98962125474544ed0870954c4b39213f44942c49a9fa879724184350f05d49a9d22da4d54b10eb1b4e1d21d23f4990b497d2b2594e91fa8783a5632eacf8ba8b28b29fa4d4b49153a4928b49512ea8890ec9874959296159175222495b321ca5b8a04c9211d2cfb6652c7309a89d3a4bc8654fd4c59155c9b)
(k 9 17 0xc51aa3644e8d297d3025a8b8899305570bc9756cc2642944e9e6c985c8a55ad51052a1ab48298750f609d2044c9060e11ec504b29fa18692816a709862044ca3a47ace19964cb18798529fa13a172c9a4aa8811e54a3a1e64450d0b89692d42a23d94a7ea6218217a9288892509a91e374c155c304494bd1ba3564eaa2ac835692aca0b197d6d4a534e3122ee2d51d2253116b0d99a7645571a539ab1a6a1591725a5251793022fa988b4a827e97a0c9a3a434f3044a82504399950bd185312940fa5c8bd4d40a12a4bc97a262504ad1d4fd169141232568d5972929e20b54441f6529313f4dd13113e1a707d5aca113a2947716d24a13549469cb29713f4b909a89a8a55c45e8f626a2f4c32b48f0528bd28417a7ea6277982ba90e07e91123cc304c9fa418628629d608f2b45e9868a89a820d7104798620d4108f08f1cc384834d4fd58c4c4ac96508c89a9fa5c87ea226189889a8b29253f4b9125444830871311914d48f3ed571490bb9892ea314bea6e2f525070a821715d418abaafa0bd17158d7530adaa627ead25885a5250bd03aad224a59551435410d387b136b18c8aae9a8b188f16b03aa59da73f57521ab187e96b5a54105d4ad1ba8aa922c65acab8b19510ba9b36455721c544ab8ab9725ea6a61817a2b5911a7136b197d0d38ea2fa5eaa29a816a3159903d89b5c4a0b4eba82f426c755a4a8afa0c3136ba84789b58cbe8b5aa29a9fa9889a9150c326a26a454b48f64788691526ce13a416561cc49754746e96d11d2cab588e8bd3542f4e900f626ca555d650ca8628a56142e4264cc9a72946d4bd5d5710b59a75c4b48528b50c11d575475313f521))
(k 0 0 0x0))))))))
(vacT 99))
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
(brp 193
(vacF 193)
(brp 181
(vacF 181)
(brp 205
(up
(br 113
(br 81
(k 9 16 0x455311ea6041da37c7b8d11f6ab8a394e0f218261d0f1beb38f528a4948a8f710d29d571870ad2dea294159ca3952b685387586e9ea0a2b46c0a62ab88e9451453445487a93143c53ace4dc71c75a8ea888a84294522a8784547929ce10e11352626f9250eb2625f41d63d45689aa6287915604514599a213252aa2302175214b09310df24ab4ada9484dd0f1370b69c24d49ba8a5259f14926e56429c61d312f213161ced545135bdeb02ca962624d44716d2a20569f6295514748aace0769255b5c735e1662849885c8961811a2a89f6ab96f06889a9753ed571612a2b78585355dd370a29c21795342cc37cbca621415d4ad5156d0a09ea4541da6e8f228a454d114aa8ace8783ec9aaae7b824a26a5b545292bb8b0a6eb79510baa9a5045b5450dd2c2a8ace07924a19aae52ca71fc296f38869752a23d492b0e1592d2a2949125544a5856525236bb8a293544d6f092aa221a454b31152964d492852ca293538452c9aa62868beab84e8a394b61cba915052945434929522ae9a83ed451aa1453751326a0fb55ca5a4a4555137c5449a8a28384d12b24c51521a4d5572ee7bb2e05453104755171d4d5b42da6aac219a4c492ad2c382ea61d1d22a514df05d5af5147093143d6718732e31c7bb1633e61c9291508934e0aac884549d30e7098e27c7baee086a622c28eb0e21a4548eace3dc5b4b08a293159d0f12d43)
(br 101
(k 8 12 0x585872be59d1d1672de988a389090a08e91559caf96f22cbf3ac52cab8eb0ab97ea891511524a9089a8ef1c2262ab92515729d5116d262a5b0e8a892a4246bda24a67c758585872de59d21070a8252d456ac2949a93122a49455c454bf1fc7089a9de5c93a13111d24a75957092ad255c8554450c544a1ad2275450a188d2c44c45a57524a514ad0a2a3a5ca42167544a294314d1672dea89435a51537c23ac097505b55111a9895f55c2ce8e925061d514749297e3bceb1752da22a468ef24a90886837ca5474475255a4c1)
(br 89
(k 9 18 0x10a2a222a22d874c4514568a6945264f518707f0e6a88545911672be399321672be4c95128a5348a97559c544a2ade55c495692b48b1691212be4558716726a57d75214eb16d28250c524a6824ab4a8222aa6abe1255a4b396150d8715f086b0ea1aea668bc826486af226a50ca8a4a3c8468a92629498219a1ea1cc991572de19a475690368ee24ab49166094e26a3b48e95f0791671fc55d352be1572b49a95f0494ad1e44aaa2458469352be609d60ed1f64944591a30e2de758928ed55c3fabe1163b455cfb0a52343faa26683029a8544ed484a291516d494eb0b49572425147d95a6682184293522c7da625497e16f4542ea8688526a455311ea296236a08a70a896d51c51486aae7d99a1312645a579304f70e115722a1822b44caa223aafb82056a2a68854852aa2928e15a417e2825156728e54859c992d270824a7a8cd2a45c8454993855f09288554461caf8ee2e43856950c1b092aae115282514a9099385670c122a19a304b490d1c4708609511511822a245587704495692a55f12cc7)
(br 99
(k 9 13 0x55cb782f2c09824545dd4124a568f51d6548758f51c40a9454993855f11355caf94528e2640df1a236896568899825485b52514d2b28a8929670a915a8aaa22ce2a2afb562be14124a5150d2a5691c41524c9c2d98ba8f523a4942a44e8fa26a474a13bc28a132bb8ee1325c8bb967544a28b6aae308508ee23a5d4484a13bc3f9d617e106548890f519a454a102262a9be508990a291326444cc12a4771720d859c52aa20a95351523a2c86e91d1822f25644d4df454a1187504cd22a5d460a1aaf85f9da37c9293755c0df454609424355f0aca2a434a28a89be505676cc474509de25844cad0afa2a1514548e8fe3bcdf057d0d2a250ca51434a5255a4730508a555caf86084294aa183055f3bc264e10609da14a5147591337c454868b396f44c990af9572a252a4a548514ed24a4d450c990a8a3a4947094a13234449468abe385152e44745c8e10a8a6a1511f47f1c25289a814aafaa250c9aa2a13530aa89210e14549928250852c8da8245444c59d1b53422a758f511544d512a5c10a18ef2b47081fc60a86384a5046c7f37c6094214d344928a522624a39889a1a384a95a45b)
(br 95
(k 9 14 0xb695126a6f8b6a4aab88a854945435676cc152869250534a94342a56737c3355711523a22ab38e93ad5f12123a1da989de04710aab85d545189262ab892ade548ef2be0f21322953124aab982151284528a71fc494af9de2ae214434a5099454545252a5c102b4df13128a2e8891fcb90ad10a0cd5d45294522a494504a6945434a91253bd6916c16f18254ada1be504ab98754408d1753029a9be11a2e4ed1512da92aae14528228254ada1be5055159db30428df0fb2a56d26a59cb794b2ae1f6c095a14a4293a46c4dc4c4669f637c8ab02ab94b04548137ca0acea88fe14d26a4954b3bc07daee66aae47489847447486a266f8a90df24a3eccd5a411a2a26f8a89f68e84686eaa24d5153ad5f1cc27411aaca2a2da21a6094515f0b6abea5a2a668c38aface8e8326a2ada1be61c76aa226a544c3826ac0aa27d96955c55cc3a961356e4b8ade988604a88316d3aa25251d57c26a57d6f4dc57c8a87f1511e5671150ed1354558124a4a5573ac8b)
(k 9 14 0x8aaae549323ec455970ad1252a4ef03ad351e44d49d09d2e41b45a50d1134d4a2855c65d4b3ad252a4df0611da0e12e49d0711da4942ae51483145374992a46bc26aabb2e1fc7794311357cdf1151ba11524a5c93a1da4944546e9325483884c4b488d65c7795a2e4df06c24a77815165d6f1dec383888d55ca39be75850d772be7d8e61212d25141e535154484759de1c41d6294df1ea14a3b455cf5214a909a9d22d24c4852f44845e8759152a4a107595157c24a6693122aa58b096f2bed5843cf51c22da55d3103caae28e55c4555f11ceb2343aca39453ec4346a94514532ea0915070a1a1515b4989452968aaf228a92ad25681514949d12528a4d4f12944d5310df454b922c52c43492822a54886468869253ed5703684c51524a5495a0f70ef1e4cd1252a4df12523a434c15a42641e4a883ec990b79255a47d95a2195207d88613cad3342744c4899252a4df51416743cab87f2741fc87898952334ad055d45274669be2ce514a3824899182bb8761571b42cea1a1e514384b91672ae7d8384388ef0dd22a494a92b41de669be226474c15a41b1cc0dab48a893524a2ae534a8a2a51466913534a291524ab49520fe3bc9d089aa25d48d8a29513743848994545430e46a6226a1515bd1515122a262548e11de3b84c4929152347789a9c25c93a4c81ba9895211a4d4262ab9671fd150ef1251432cea69152342da5295122a2965bd257045c84490d0594948a9121cc868f21de5bcf75a4cd37c43cb78544929523bc22a494a91de3bb820869523bccd226475693045b08a9455443ecb495211529215143ca29613c48d16129655cb91f623a434988709524542c4b094b335692b445476859ca551424a948b494a454cd1351da2ea2a49aa1a2d28aa6219a5148aa3a6f80ee98a1e1155449a92555c4949891d5a4c122ca7))))))
(br 101
(br 180
(k 8 13 0xe12951b1aa0f742447c6f8a711f236a082946aae2384bea126ea8a28a28a6f88990905aa8244c8d57c5142d4e91aa3745d4a28848ea2ea5145a94e57cdf26c484ba975424c39aa514514f11d216a4c484898b4a212ba94537d430295412bc06d50453b0a0af29545424e14342c2524b51c25443c43dcb516128e4fcb5214a89453ac70af20309825e4a5185094a8eba90a2a2a288d8f92ce57cbe8afa52514b537c2b2c28b51aa0b097a14aafaea3555116d2a20fe2848fabe3854b0429c2a2a128e8a394d1591aa5145146aa9ab682f26a9ee3a45bceb16f044d7159d1b0ad2e4df54426251461cd53dc7485cd0d28a28aa69bea1808d434a728c3443b868a8e5782bc5c91a2da5342b28f909434a537ce1454544779450b916d3ac3ac78907159212514df26d6f0424ad16a6f832e3996f2b42deb09292f4eb1fc2d45d5090c116a8e8f129d25)
(br 175
(k 8 14 0x838af1bea58949753ac545570a5957564a4951484524849410505091ea5dc86b5621a5caea2b2424a8a4a2ae1792da849d69aade08516ac28579ea2129284950907a9254252905790a2d51b0f523a788961071d6848b53b47ca82534b39513d57503ac6fa9a9490a2965aaea15e7aa3a2ea5443c5091ea929356ac125275511e216a495212342ea0f55d5412a2769351512129280d14949a93a2d4ed1c20b53e4df474b91fc4249082123854b6150d2a20eb4854d1491850838f92d58152ca8a3a18223a2e4f10bca3a2e5514d51f)
(br 185
(k 8 11 0xb6b0a4541c2aca3621215945547292b782da50d9f564b096716d1de084ac24c4e58f965c37d47565ab50d215d45345d5614fc5394eb69434a4b09793dd9f0cb9c29f84fd612ceb7894850d9f56451d612cef68cf96f26a2da50d612ce5c88491514923a5849d068a8e21234453aee2ee565972bc13f3b4a7084ab27ba8628e109384584a69da53a6ad5a8a16f4c429d1d1ea42410d28c4e9093742622cc2d48d29ced02e5452125087ba8a304baa8e65d0d16f28a4245144e90921ac0a626fada2124544249d084a8a28a2e51537ce10768e121253821a609092ea8a8ba909182cb88a9095bcdf4d557)
(k 9 15 0x55cb78aba2a4244c422a4d49d3ac4d484ac211d28cd55442deb693105b5515bca39362c259d43484212ab96f1150b79be42465cb794728d455b4454a2a6a15948459d4550c22ab6898a860cb8bf3ada72e2b787a85189d51428c4ea120d158460a3aabaa2be82ce518ac8c3a264eaa216d5bc9f85bd0d58416d5bc6aacea8a120578a1564e12da2f23225d5350e10794d5612a2b78b78b78fe0ba9711fd090614b7b566ea3ea889f96f07585c4735dc374852de57b562e4e159d4550455ca684fd593bc28ab788f8bb9753b50d24a424790b785bc8d47ced6043ad9755d352ce14556416a494baa7e61c5149095eb3a8628614d26253ace5bc1a2ba97111a15e2b4851720a329ced2dea284d4768f524ab785d51d07f3b47a92559ceb11f0c3ace8e87593f262848b7a4aabaa2788614685971de3ac28acb88694551c2d4f75e43bca2ae2ac828a5c9ee29a43426d1d1c25154758422a8489891d19728c7789891d234424519aa30a454474ba92122a989720cba125191507ba62454b51974850d5b40a3434a8925424604538ba8b550d1d585870b90b95146086899714e4951504e97228d090494ef2d41151e2e98fe51c53b3e0a12f2a39d607b8a76ad352861da5e470972a2ab2bb8598b6aee13522a495510709462356d3ac34aa293504d48ab2e7592554412522a3849d0af5148d2ee13141ca3172b68fe08f90d37d9711f0b69da98a0e070a1a4554703b4b50ed27460ada83b3e5dc092ada838fa159494ba9452da5085b5074c45b4a2a3e75936b789891511547c1be5c8509461be21ae08a31724d85a868d1f24aa285bccb9be3b52122a46ada09b5bc605471ef1a7172ba88a909172b6b2e9a828c30a6f972a2828ca7454e155d4b))))
(br 89
(br 117
(k 9 16 0x484b4a9a5d55f28a0f519aa68fd52c29a52ca295747c972de1da98816a668ed1eab685b4ed29a70a8e14b2bc65c55caf95928a2bcb50fd2ea5448a9456444d4a29c2b782b257ca8b7e65da7084a6a1094d4bd15f29a8a8534a8b02514fd6445bca89453847f0b7a6a5345bd0751d3704b9325bc2643b8689095a47d97e28c59cb78a094b0ee3ec990fb16a748a59465783f4264a95bc4b81329a9fa51428c9aa1248408d2f24c8d10a34255129a8a95e17d5bcba90941d3715729614b3f43f56907eb0e9097557c05aabe4c8a59693f51f25cb785496d4c423a708212b7a0eb6a8e948ae13511c5bc2de9b96727e57d511fc2123ed672be5dc09a91a7694157c212469691fd6f2fccb9471cc2b25b5bf31e5a44fc24a424428fd5a47da8ab3894abe5dc292ba8b4a7e52c1fa2969b8a5a8a2b8a59370b4ace52d4510caf65c3f4708878a2a82548504a295143c9b32e092a96ba94127e2a2454a294b2825789f0ef88e30e22ca895226c4d4335615d4b388b5b4494768d15447f43ca31511fa1091faa0ada14921252d6d2d419752caba123f5351091fa92856484a960d124a518569323f551455c10b6884a3a5a82a25f90f59c475975141a24255128a8a85e9512da4a47ea4ab4ade2424fc0a31fd6f52c6948a94d5a4454a887714605aa128e8568b5455692bd470cc9515bcab8a891561c1faa58a887aada3f49a8a58acaa28aadee0855d453ec2d4424a89874543f5455a51f2040d3a824dd512aeb79670a951c61cb38b39572968fb6612526ab793615f5442125056d1094d42129a8689095451509a9514dc0fd15a52aa2a0a4ab78c39411872aea585798715a54423acc96f30e14a4d45ab024c84c8b53055f47c5b4b796711516a242769411dd4770428a6fd6708a9a2af97714113624a1453f4d12125f83faceb785358707f2beb3884aae8f88e92929a385475a4c7)
(k 9 14 0xa916f3f541025d453f4d121214508515aa8884a52468151214cd55cfb1351fa11a44c4d8a2a12548a28fd2ea2bebb84693666ade1162526090947ced0a08fb2bc22a4955f28a544cd051579145504af15f28a316a899ab79d22122fa59cafaa25e4a58125544ed3f40f2a29d25c8494e91a222a4248e9c2b48d11da3a55115e2823b51b21215f384514e92e40c49a2504fd384494e95a5bf0b09512ae57c771132125143847f2be9b8584a8b0e55c9b81da6691d2fc3853757c4b0c58bf5a4384b90748ed2fc22a70a6eaf8361da524a29510769ea1da6ea9619a4243a4689095a4bf1c2109172544ed14521270a6e4dade05454116a3b4331dc1c22d4768ee28d371670a29576cc770e12e43a56906c52c0ee2e4a89da9b936a3834484810aa8945504849aa7a8b90c09ea564a28a591b212e08b93b4b48454b78b528a185604a29da2e4990768b957c5bcb695152c2d5693f4e147cc70c72c2115534a2a8610d514a8a6a2d228c262ab9612a24c828cb4a8a3d4d10a2aa22a4544a296d33541043463a8eb68ac8c72c22e65c54550c28a28a9baae5bd5142451cb08079294a310aa2ada0b897d5148e8a299a2a557544262ab851a8a9a9f66e82c25e45a46394a66a9a2d45bc5a8ad0cd46d451454d42e25a4b697328c264a516d15128a5bcad4d5090a28b55a428ab982d51b172515573ec16ab49612a24d42e65196f515094742d251863a9a146a281714dd5728c5bcac973265091510b7ab2b9846c71132a5af22ae5bcb496d61d15384f7))
(br 99
(br 81
(k 5 8 0x584a8b9659c9bade0b79572a24c8ee7b8284869423747090d4dd6f0768ee4dd4726c15122aa38f71dd43)
(br 77
(br 180
(k 8 12 0x6fa3a3163a4a1a4a15f49457d1d6ac504b995f28692b565e5750dfb8e11d6dd5f28624a0bf37c68b7eabaa211524a6f9732ae848fe2821ba514790ac91d28a6f8c88eb4955111d21a608344849d63543f46a91528a6f86f9421ba28a6f8c14344946f9d25fade10955cb983acb51dc474528c121277a8e29a47423aaf8a0aa23054b0474c108e9125655137c84aae0304a89156fcdf06fa2a84aaea38848be90d2d48e8a390d2124758508e98b5451561d1f)
(k 9 16 0xed0a0ada1822a275ac2c397302e650937295930df12126a5159d1d2504504a2a1a6e837ca50a894537c9294228a868899d28a8b697909aaf29b9d6b78c38c38535872a26bd4b2942de8e98211d2da455872a2304eb47c2de528eb0eb1e48a83d4929152a45bca55445bca898203a55718123aafaa2424b9b7e2ee23a45423ae5915544abada2aeb9a8e2be5641855c4b6b0e37c84aae2fa16d3ad8729a45460a962e25b46f97907eb0a4548eb0e64c302af96d55d5147c3acbb91511557c15211f504b53ac6e8928f11fa528f2115564a48759134d4c11352b2505091a70de98b495cb0e93966e8b689b9714949a91364c1327e8668a537c6e8899d28aaa2b78c21574248a83a557296a88bb8c1074a6a1d244cc5937545155bc61c4d4a49410ab95f474344f55448494a2128a8c147c4b7041526e8b515f21a2a45a8860df1da2a45a8aa152a88ea2be5cc0b51d6c3ac25cd4704d4df23a608e10df45421a6f8ed37475ade4e8748c12e6147286c39452e6b084d4928a3b0ab0aa22a223a4943f09e26a0d3aa2bc87ab02a6a3eaf8c38eb1495dcb987597729626a545612e6fb8759771fa2d48a9253ac60af21d6508afa1a9b91f05451528a2197eb78c208a9356055f2e61de5ccb0951070a9a3755f1fc4dca8977177296544c10748df5644dd514556f12dab0749571fca383a47f112bb8a88a88fd1327090911f28e6f94a1c249423aaf9be1be17337ce127457d09454b9))
(k 9 16 0x8a9350284528ad5bd511fc5048484946faa2142848feb48ba91d11523a50837ca12ce42421237d67056896afaa23fb565f87705454b1fc5048488eb0ea395f3bc2d45154106ea8a5442a275a8222a3755f5bc2a24e8a91122643d4c122a1da504dd0ef0a915a2d5570a69fab38a0ade75a3e18128a5687595928a454b50b99676cc759da0a93ad4151c37c928768f516a454929522b216a7085a8f74749915913555c61cabaa21de455875b4564abaee5cc1be3b4a0b0ab3a8e30259c37c5a90955c7a8b522ab69572bea588e9812b237c4547a8d54244d47aa82a8a3e1411bd2da605513ac2a28aabeb78c21323bc544a91510eb0bf26e8aabeb78ab97306f94b282b69730e159db314b3bc424a88849512827a9351094555f47c4b7041322e66fa2a1be28a5b437d51454fd2e42963ad611592f223a1daa69356055f1815cc0d6a128a91d1faa88384b9b66a2ace03f5b3514a18c88a0b0aa8ace1c250c77ab230e59c3849a88f967545b31872a2a18ef585470a18ef5cc28ab9977584f7092b124d43748aaa259c2a2565151ba26e75abe5dd6f6ac141584ab85145a9fa385490509fa3443747e91d15a89aa21151aa494bf57d6f070b125447e9430758869c2a08ee1d61523842ea6f8b52825e4fd6cc1c28497750d671093bd4709491d08e9faa4b0e1455445a8fd1523bc384ac94550cdf0b6a1a5146ea820b51c4708ef4251f054aa21d2708a090950c6882554d3bcf75a483)))
(br 111
(br 81
(br 123
(k 7 13 0x1aa434a297d2c24a4374770dd29c17c4d4a294e5456f0a69315b470ae621a53428aab9470b52a56d0a29ba4546aaa22c2544538b9a2a708b7a6a2380be29d1d14d454a2ae61294c49a88e8a29514549a94e0be7daae3f84d4455515bc2a28a85b5730a89ba7d90d5149aaaecb8109435692a2c3867d450be9451baaca2a2b25a45a59f28a4fd0d5cd43)
(k 9 16 0x44c9f9424c47707755c0e126ab7ab226208a90a495691311526eadea884b8868ed26a9887e9723754b09a8869352a4dd172097135374a92855765c023a8a4955765c11d2b4a288e14a3e4474dd0ed6706896f55c22a28a27492b164a55711526a3ad6f1452124954b65c9b0a29424c44958b2de4a44549284954b2e45d4a88a5973425450a59da28692a52cb82a250c5854d28a5693a08521256a5202cadaa29430e1544b959c5f1fc584a885d53111562c89b2e05aad24d56109aa3a4955115128a22ac591365c5449a91528a505a711c58438551098915564a8b4e8785148aab21935d4a2b4e4fd731150891023288a9091092845a49aa1a1586e865d452525089f9354344a486a622d86e92514226a5150d14d2a24d53143c4946049faa221acb9f6ab811c10d24a9f88ec58762ea47465d450fd494fb0a91fa2a22a47eb2e2dace22a21a4c41ba7d93134ea892955c69c515db59c5142629aaaeb784546eae6544a585448488b4c47daae1ba42498ace3f8584b496a16a708a68b4a7e868928b528a4546e9c31452ea475db59d430dd14545428a8a8be0ba9da28a92a122ae8a85b54b0992eaaba1ae3b2e1994e084ace3985f0b6aae4545ccbe9755145a91555cb3b8e61cfb94e22a13a75850967172e38988dd1351732d28e8a296f454472965380b53e46e94e17d5714559c1ba2951d26a849f63f8b497314522a5d451494a623ec5a46dd6d2fa5d50d55c4342d2869f609aa2a7092917c4bbb6084a96296418fb514285293ad970b4b8e64c212b499f61c424ba95115123a5d5db59d4301795a4eb5bddf0b790d77c5f01e5d34c44c45bd0d11c7d94e1151da37486aae0b617ddb0473ad9726d47))
(br 77
(br 163
(k 8 11 0x5d5570fd0b9474a2ad211f21ab08ba9455a5df0790cd21a4a87e8dd075434a91aa21a474b988491d61cad5d48e8fd26a434c39732e43b07582e4fd74d6d0b691a2c229c37a5356d71c4c5973ed5708e90d55c55d455cda702a4dd1155a4284ba8b552c1095156911ddf0759452624d48691506aada5156977d9f5bc3ac9085445a91569d6d14d05f3a68e8a69290ed6913f28a65c5a4908475694fdc734eb9871ccbaea1fa4756908eada704ba8b909d053a3aa28b9197434fb69d5705a88e91526a7085aa521a9252b49412ea23bbe1492d2e98869151492345256977d9f5bc03)
(br 83
(k 8 12 0x2d22262d2316a2ab228228a62c8a9255a5515bc5a45b4434edad2c585a886ba6b7a9621e326a289f84fcb528a26287ab228243ca2aa2b78c5a96d38172a8ada5845b498898a1ab483855113116d22a70ad2c585249fac21691ba7e88998b1354c50f5456f0274b7b029893f1faa5b0e23e2ea988baa924948684e898a1a2e53516913547c5a50d67c4a4534592748a89fa8a22a5149fa1a4684fccf99751423ea6925274869f62621fa40915175116304564c4a7e1b53854d43569092aa224a9f972c586e94b14b2e62924348e8c2e0822a4eb1622a2951f145212294424a29ba4fd0d234274295450e5a8a4fd973ec14cb969d57)
(br 143
(k 8 14 0x28a4355902e56d7cd8b15116d2faa585a9695042da5154b0cd22a475d3396a88c15a58b1450a2912565693ad6f1455cd971690475155442da75a82b785356d2c20fd1d6b698b2c2d3813a1dd1d3ad6f52d8706aae229a4556915108d17228a37a61d4d3ed6d14d3323057305a9156c4535875a58b13517d22a514a89356c4544a2a12b7823aac9453aca69310fd29a435c117213a3543044e9994d484945172b982758116d3f4848149294cb93ade909514fb69d57)
(k 9 18 0xbe9f6ab94b2d22ae2aed38a88fb62c2e2aba8a4e831eb49a752c28ab4ae62e22b2c58ba8fb1592a28e90969d5711d2265b4d3890b16af9aa0ba892b164756952c23a31692ad2ab96d0b4a125b43acc28bc9754fcb4a3aafa520ce9753b6c5ad227e2964fc47525282b492157c4fca5ab216d2d25485a53f2d4608b893a28a44aae86857ca084c5a91b95b4c0aa22ea21e4e8b69aaa48a58b6aa2fb8ee0b4adac58a10b6a1e4747593a4c4948b48b0a8252d0d2fc10d4c44c4a2bee3ac770435b92be4a58b2fd57057ceb16a4e9291452043f44748a88e9154c5ef21a3b88998b0929d21649d25214128a5aa1a468494ad056a4a4548111d31644cb99aa16a86ad21695b426a5090d424ac8869354c42426691d21a0f974d4b262504a28e9ad2c5857d6944c4b65c2625b42d2b691d262a48b685b4eb52c6043ad312daa8bee3b82f275a960c0b9675aa221a1d6bc8af96911d5456d74c4545d4eb2621d68eb165f84c4b98eb08a8eb605f71dc2d2e988a97528ac597eab8a29c11311f21454c48a8be28a3f53f2e41aab691528a11d28adc97154460ba61b91c2a8bc62f8515d34fc515cb5a45647089a90d4240609095a4baba6ab8ba90d2b25252110d10d2829896a2f8a595705caa2908fd06a56d4956972def15128a28a2f8b48fd28a9fa261512b222aaf93528a25235222c815a44704c56977c5f49a97574d4b3ad9706d6f0d5abe1726ad4b05b4b92d2c5852da7316af8b4ae62522124948e9596ac19a9291523a4a56909aa623a4b90a894b2e4b492962c11524a42481252b49d6b7b2e04c54b65cb909a93a374989f61453324549d2ea0fb2d22e48a8a571c4c48e97ea88b697d2d20ac972d3aea1892e551252cbb1609d1725d4929912522d24a58b65c5d48a9452fd6f55c7f))))
(br 69
(k 9 15 0x47052a8e25c51c473bc1c2434a10fa08e56810d2843e8af93f2a256886cb808ea2838545294a6ace8f811d433dcfb08691502a94a3f5211d65088f8f70e126a28a86ade568ee5782da5456734e55c9a88e1f2454b489a9153ac23a4549a9d6ababe0ba2b47e8688fd5444947ea820fd2a2d5a9a0be096d396f55c7f09a96d1fa5a4b9aae5bc4a5670a687ea8a3164755159c1452e6dab4e5bd5711c2e6a296929a13a2e40b9605311f2455a725222a4d47eb22ab8fe8f97e2a25344246d0a53f42deb3877172a283f58705287ea7e0fd4fcb9515670cd131474868868f23f44d4708fd0fe5289290d4fc28a7c93110d4fcc5b2eab9f62de1a75bd9f27e09294d26a3168a91a13565cfb2741a7455351c25caae534b8993212528a1a7e2de8a82dec091a2a48a8ee14a454494b093f234709720f965c5b470935294c982e2cba4a9f9f6a2ae623a434928ab85b4fd28a55ca561419aac8e11434742354553413555ca28ee0ca514b94c49fa9622a0fd15a8a87d96734e52a8a1fa14a5454d1512b24d4a6a2a708ab96f1754341dc5ca2a98a1e16f51428ea285151f2949f9fa34a6143f57503f5b308d1c25cace1c25b56f5150d05e48695a27e4aaea252434a509f9c25447ea8a8e84345356d33452c29567514252a59672ae145294be90d5d50910d10d4fc5154d0ef4a47ea3a928ab96f15128a468fd0c5aa2b88a2a9a16f1745bc5b4b947c5bd09385155a4a7)
(br 65
(k 9 15 0x19a44c849aa143296be98b28a4e80a955ceb495290a29352d26e92512522a2ae9a9692965a84548491a4d425ca59353f4b915d9702e6abbee3b8928dd1511754fd1315f29624a4542d484a8ab49d6cbade0eb5bc5a455cc09452d24fd7371c5145cc2345c96955dc71293ad970ba94d4849a9dea382954d0a0945296b693517350d0d1354545142faab9732de8ab2e3bcf70ab85b4eb3163a427e5058b43422a4358b55d5f2ceb785a5572ce5cc5b4a88fd0a68a926a29494ada5cd5714514d545676cd1f2fc32eab8b49575cc060adaa3ad25156f0730ee28a4948a85bd151f25a8fd1844315728a5bc14a5d50d28a5bc194735a53f039a8a2d23749f9fa1d82d5691fa2d2326a28fd59c51413a2044327ea385717d65d573ec2865a9511fa2ae3f452cb519f2dea28ee5147c9252a48a8b50fd16a1b49d23455ca89453ec334468988e10893f48e96a16a32e4f96f51432e66846a1292ad22ae28a53494ace3bca1b2615728ab79471733bca184d4a59725bc8d85cd570b4a2a4956f296a2b2ee588694d23a49423a4955711d19a3756965c59c494a2ad2a184948e93a24ab49150a90b39573ec9d515510b53bc5a45c862d69474899fa9f83653811526a8697eaf89494531626a454a2ade2ce252af94516926ab78e6cb85147e9153224d56f1212d22824d56f086a42a5b0e1b35343accb85c8d53f5510eb3260b970db35156747c4d44854d121544262a0ade1972dea296952cf70514a8beeb78b9a8e14728adb83f4a2a7ee3ace12126a2d5872e64fc5149f8a88c9a8a8face0a1187434a723e0b9514a89210c9a8a1c284ad2b3a8ed989a8b6b964744545050d2fc9fabe070a8aac8b792157c3f45bd455a45a4355210a09355bca39fa159112b79472e6a2b960b55a4a28a926a3f49705a4dd23a5454511d113374fd4fd9706caf)
(k 8 15 0xa48a29bab782a22a2a2ace3f84748a97526aaf96708eaa23fade5f8494a2b2e1ee57c77011d3755126aaf97328a21a5153f11d2b24d4a882ce86a7ea2886cb81dd4d1975cca89ee5781c2b495104c50f5d429a869255a54361c4243f49291d54486a865348e9511472a27e8e15a4a2ace0a3a3a535690f72ce51ccba8ab98494fd07eaa213a2d4a88fd4749290914a3f89a87c9691511bac5a3a2125452509ab9686b2eab85142d2c28b3a8a708372b3957514fd434514ab98b1fa92a7e5385d42555128a1fa424a8aae3f84246048eaa2ab98707f59c2a2b39574fca72fcfb)))))
(br 95
(br 77
(k 8 15 0x5cc29a4c4ed1ba09d1027d9253a5570d3a968389f8768d11d25c83c4b0a4ab4aee18b52c17952d592be9b86e8b895926274aaedf8bc8d393757c4dd731612d223a494b497557ca28fd5ddab1fc3f43f4608b48fd3bccd0514fd434dd29c28a55d0d09299a4c4a8a1e434584a8a425147e9316ac4c47e89888b274434989824681fa5457528a2849899a5c9da1b53f49a860a1a4c4f11352ae4c4a286693128a4d5773a41323a5510a11d29293528a10a284748a88fd22a51424aa89d2da8508929151413a49a93ac484d49d28a9891a03348128474a4a2125451516d515693ad6f1451fa28a08e93aab9f66a85249a94d262ab85dcac9aa9081aa4e91225d453b43eca083ed57564544b49154c40fe25d770529f6aba8a74823aa896922ac385448d28a1fa454a2ad2b788a96d05c4852c22758712e5148d2d2a589a84249d28a4687ead20992a45b4b090a22c15c9d3ed573ad1f)
(k 9 14 0x1775a4a70fe77805c54527456aa2ab8fe748d5027e9289fa12b3824a9f9095a57704255159ca5b7e26e11d3ec54442a4a2a284ace1da1fa9282153f282515095ddab1fc55cb384dced0569423a52508d2d21671424690a848fe26a2a2ba88a9752a24d509282afade7583b4514ab8fd3745a4ef29c09d234b49d612528a759d243419a2da7e9d60dd3f475b1619a868929d2afade11528a7585450914eab9732ce078aa22a23f41dad592ea2ace07e8ed1aab6b0ea585f4990eb425576cc3b48489a9293ad5f47c8304e9d23f45681faa29353a44cb220eb5148a8ba1d624a0ad3ad750eb0b0a8a494baa127595a3a55114505451d3acad3f5676ac304778d129c28a4d4ed02bc4ba8a4c567145262ab95f3a44542b44e8f132269d4509d28a5a5571872ae0c5aa25b48ab0e13a4a55769d5f3ad1f0a29d20cd1722ea4d4a29f22a2989da2a257ce962c454928a088d5b45c4c395734ea893505d04c97523a212584ad5445156d59c7f17526a2a25651557ceb5bc8b))
(k 6 12 0x71344508b396112c2de2c8a61dc12915a2b4508975156747cb794714c1c2568ee458296a292914b30e9b96f65c2b414a386a2ace7d88a9454251f20caf))))))))
(vacT 205))))
(vacT 67))))))))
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
(up
(br 125
(br 111
(br 117
(k 8 12 0x15f2920b55255717512aa89475bc9d14d04c98928e4aaa212ab49c628e063132a49470b49faa8ade2be5f44cade0b0b36caa8eab94d16f2be2345bda519513257d7d5449d1692922f65e54d2de11ab88a88235095945a932a289097b29250c2caa49692b2102a2ade0c38c161461c815a5474a4c507f0caad22caa8a8e57c50c336a88ea1c75257108916a594594bdaa250d5f5bc292b78b0a8e16151cd18be8810795c56f5449d08b13a17b336a39122ca65cb49472de16a2357117b53481514cd)
(br 197
(k 9 16 0x14a2557b11ac096717b2f2668668c155c5c40ab294f730e6ac810951891732aeb29a10afb66d5a1a608204cd1aa7ead20668c12ac6791a57c18a6956b2be15f13e18ccdb1ab797b46c3dcdb9871821ab71c1fa668b510a5594e6ad875ccaf8b28b5b4a5b471d5f5bd691952de1fa3345a8be8b53049d14d0cf16a2747eb8a19e534c1355575242ce5ad8d2f62d66240c16345ed0964d592beb79750624992be33cc106795f5945cd5931e654be96b33453416b2cc4591a608b527431aac94935557059d5946c5b4792d657c55caf83196b16f2f65accb956b982ad594c4cd0b79565ac65d7112a2e65ad490950c3b662ad73534ab8d589557cc15a53d17b3361b33122ad9134ac98336644d1182c48bdab2a68356c79716f45d4b931232a5ecdeb2e0973122e4950d98ab654812e27ead207e8c12ad930b299a694c88c14c42246c58f060b9666d7119e0813346a9592ad695bc32e6786a8b318233d4d05bdc730e3f4d50cf6ac1368d982b4abe18a304be8b48a92e46a85994d19e0971166a89d3045348d66c47c538c10dcb1e624afba605c912304a694ecd82e569182f18cf18d5708d0d564419a5c8c8971354334b318ab48c69712be2acc10b2956655315ad5102d24db6638a559ee2f25a464d5965c65c408ad1971690f40be558b8b36469661931a55a559066956b294a39610665c5395a19734a5588b5cccf5bc17b33c5c5930de99e6157d07eb8623e15a67af664d6978c14a56833cad10223e1a26792e41825ccf22c12cb36cc1592d2b988133412eb49aa0acb4a5448d0d0922c897d3445a9560c899e6e4b88ba99137aa6b8630a535b715134ab7b36b382a565132684ac8678b372c2cc67afa5341a56545ab96318534650cbb0a534b78cf2345ab36ab86699715a2d45bccb8b535416f71cdb9972e2b49290cd1093446291a5983dcb4ae616911a29cab72c5a5710d10b51aad29694a4a55ad45)
(br 77
(k 9 16 0x2746a8a29122d46086094d3dd9b034abc99772d932f6ef82d4a6945182ab8ab0868434c5484a2a9a2d22d2315212ae868bc9695145a43c9aaa6b36036686982b4a9a0cd53545014ab49822d2514d519aa6a3631818ca50c3a9a524c1169354ab3dc524a294d1820608cd61c6346c5643045294d61cab29d7328606a89718217d875a4a285c89918253557046ab221a2e4b0ad20c8b66a68cd9915446cc5154d1b34a5695ec32e5345a4608c6b998f2f6abbbe0890305295a5970bed99a305a45a59177c53b66bda362d222435454465d697bd7b02345aab2e7997072d992c2c3ad2b9956a395f06895619b156b4b2a4a4af872d572be1560668c51aaa4ab232a5c55164caf9660b69a527ac9ab2544af98232e544c495f0c52be3347b0ab5cc4f4a292906a8cd182a89452ad935a5c706242e466aa251c895a4528c395f13165d730a8a62a18304a88a495128e5cc2e6a39493145cccd5a5ab0a49474a4a895f68c5645652964c7b02543a8248e20d8be02d4c161d730b50b5304471661211fa2745aae60896dd7b07e89d16ae3b262f83e0d199a3447b0528f617d930dcab0668ad182b49310b509d16ad284c98a2e22acd55259b7bd6f)
(k 9 18 0x172c8b0e6942ccb4b2aa882cd95252a285a44e8cd1aaa68b08d554433c29a8f8a720416a6a92ea2ace11b28aa6833d4559c0b913ab3a8a09d59d4d2cd7302ea25587484c1067ace61c8350c61c1aa6e57b30ea88fd16a2e6344328534cd2345aa8a0b921a28a434852c266825c3c9660670f261c852c2419aa2ce2c2a68b08598a561454a5260ad2a3811f28d450515670be294e30a2ace8fa9a17b544ba84a8a54842554508328a5a99e6882044f4a28ea4480ae57c952aca505444092a559434c42ce8fa9a0ab25415623441a8a5c99e668102b3906171173102a29495a457d4d1ec2cea695f28628a65c5151f4a4a50cb9672de2581a41e4a512c830909512d2af83bade04f514a8ace3d99e628314448b912c16f2d2534a88ee628b91ec718628cd0e30cf29a4a91a252528544b905aade8d8a69c63a9060b514a68890865d315a4e32acc12bc0e353419b485672e6679a22ce2d67b91f33455c38c54455d4533c28a489751453f43ca9a688495510a885a5754c4b95f4332b9971234ba8b52d65a48919b2e67ba8a27a2ce5ad451450ba8f6a3b2e50cafa1a2e628a29251d692be528524a3ad25453129a558a39672be8d99a2ae28a71858a8e1592444e8850790e328eb49a32254d0b4a9a106ab8a2830889162b495751c55d1f0b4a8a274e329412aa882445aace55c832e612a2448b33cd571c28e6a8cd012ab39872acd525c25451cd105591a1e428eb49aa33489534514a39570b991f1c6a29432aec995f14519a5a4514b49aaa694a1ab18c544a2b3634655c2e5932e621a1672e4d503b3459b22ccf76c87))))
(br 117
(k 9 14 0x2be5bc95484a38a69475a4151154950c4abedb8848b10bd92ab796155c8f04bab20692545513207912ea48bd8992ca908ca02d49551d6915f2d2908bb96f28ea2a526280b525443a8e53569189095142a1a425e8cc85e97b2be5a97d0ca8bd51cbd95f5a4314b28bb4845a4468ab987494be861c792fab2aa229257c2d55f2e2524a3b3645816a5955f2e2cc8ac92532ab48f20fe1dc34a32ab49120c65c47926c2be4d8b22be2f5615456f1592ca61c5455f0a915926c58aae18757c5ecaf9490cf17d336de9a354557584694bd99519957c62cc12f6af9875a42becc9870b2abe2cad297b3054928634613666c751b918c68c5696133d515bc8f0a8a4a1512a48d14d044abe2f4b8ade0bd5bc44aa2d28ab9511955e45c4afa92be93a2d22d4584b4a9216a2357116911aa685f4b488d594372be96908111e5a916274a91652c22ceb48b88b894d5ed250b7b7217b2059b09b14a2e25bcb5695591e428edc810e468814942ca59cacb325c44596a1512e2cc949655a50ca90a09b5456f5a489514cd021575484a8834a4ca921615d54318930e524ac8c4a9a14d12929a66c93146c38cd99731e17ac3b6e0d28f628cb55bd475a42f45a4c48b798751c59c30e46b122de61d475949509549551304e3)
(br 119
(br 106
(k 8 14 0x14712a3dc795142e6a39fa06313e3c8949424e8b487933416ab483babb9ee65d4528654462c26a524a69fa0f22751f5dd5725c2e6a28524ba8fd55c564b89b95859932255971695592925a830a644ceab2d28f2a2aee5442eaab819a3cab2a295153413625d592ae54414d214cd0a35ac1645257732eab9261512445a8cd0bbb4a534668b55cc5dca6aae7b84d8558875142447eb2a438615a531e948a28a49faa694622c1e45894917a35a5254d3342f4588ab2d5475a489057d3d2921854a4668b551d6900f2668ce25c34a3c8245290972ad7729a7bab21773dc2aca6a8eb4a8a23e28a2d2a69eeab94a1591735a4ab9512442eeab82e643ac228e55c3dc3c89303c8f7694bc956bbab2a289e94505890aa4ad25a855cf70ce15762c8b05f15f21c28a279575dc93334cf)
(k 9 15 0xa28bb9221692aea4945049a8a2ad772d41720bba8e54a5262d69236316a897a2c21722755723616a10edc8ac9952e2d2a8a1492be8d8afafa1ee1ee65d57514a517f2f62a255d5f15114955d7d17b046a92ab97746c51c62d512e41a4ac9711a33261796642a56562d57048ab2316abafa02b24391a2b2d29123dae6a299e28651c316b296b5441726797155d3111b051912ac855c7e97746c2245ecb8af2a28f2026d575ccafa360d1aae5dc790795155969430e2f66055f18b55d1b0b9a8a1776945157317b57d1b5648d5340cdaaea8867a8ede95f24231661d9519e2f4a6b7a484136448cf214195494af94d2242be5dd2518a3d902b08cd8cf2e208966cbdabe0a362d6b08719e6643156151cb906329a23c534810b999e204a690a1732d6438b288918cb9515693341715151f1590baac2a39490e79564a4b8887175644252ce8fd695450252594bb0c99ab4251f32eb9a8a2525f4b082ed092eaa2a864b826c5596a2a42d49714617551547295770a2b1607951577032aea28a5449514a548ab8a4a36052aee21d7108708d14ad2884afa5d42eeb9ac2aca8a5a99e09528c3225dcba97628a584794842ee8d99a17709b2ee5da36514fd534d1))
(br 113
(k 9 16 0x28e8d815159d211222d4932bc2425a54905db226945eaa20b4b0e4283718746d5f09117516161d2150c61ca88b52ea0528955fdc336e63c2142d5b961d6951c0d2acac3a4257c4188f2d4528d29211dc57c955bc6248d866cd9aeab4b1246d675345c42ca6956b2cec08a49612be312a6ad29e85857550c146254bd544af1492be59c34ac68af8af922a4ade14a25459d4d0585cb2e26256f14d59cafa7ab482557505195f2d24a8bd594254b4a4aa8b1607ea8ec085b4c4ade5342d4534b096f5d5434843125948da9a2ea1875d4a116f695475a57730461c6dc5a48db0eaf8a894508130e091182a8b1a585695ac2525445a4bd5ac54416a4f8855a58751c051a9a525693f42d24282ec3c8a32c2b49122d6598cf5442cc274890b494a2cd6b514871490d2a5246c56a8a044ad2c885a4bd15660aa21695342cc608cf5441662d452a36a2ace039642a9ab4b0eaf83f54916d15f2daa4ad206e59522460ad233d510a89a52b5455bd8b0a69595d46542448118208722433c1a51643ba525296a15672c6dcb799e17a2cc4aa5260a8e11b3054d5a45bc0952245289f1663c8b52b40a32244e8b514ab397146c36e1122cca6b3616f295a328c5a89d51d455dcd505dd472d42eaa69fa05190e2bd4d14d1aa4883f5650b697d2c2488a69466a982a885dd871775bc21c57aa216f5dc578ba8cf0af3058915aa18694ba99159d4d48434a11a354b3147534529462ee1912fabb94d2542ee3295a294af1610af12a1462bcb89122362bca55dcb5514d1)
(k 9 14 0xa6ab2ef8a8b0e2d25849305a8a898249ad65cc14d5a5732a219e2e666d6904888f33ca685194a2caae12a2956b21c156a894914a09f5a45e82f55146cc102b460a9a524cbad215665d455cc28aac8b5a9233628c5585e8cf644254c15456f16908333c18f29a2a265d955a48914aef84a8bd3055762c564524b0817c52af612212a3c8d08f21bdb327c55982a6ad2197197654b8ad21ab5a4bfa9aa28a88644bfaa2525a50326acb4aa4863d69544c11452956f0a898215617a18f2f44aa5260872d8f2522ac4383e99b6948905cb664bad20ac9612fe3ca8a0bd97330e2f9222f6294cd12e0bd12ade8d597b30e4f982b4a9aa38a88a3b4a534664a694a16903186f66d592e25e85cd69534c155c9b05bcbdab22c2ab833c5e97f56409b2d4590ab14612626cb518f304bd12a94ad2a3833d5704b8ab6ec439792deb4a920bd99aac8baaae3160d2ae62e65b4c89612fea393634a51cc698a60ad2a6809526c915a43c8559291dd32eb992e29a694cb8a49592d21495a4ab959244a11a51e41976e4949712de3188115a5a9121732845c8ab92a6785592910208779c6acb7af217126c62b4aac8b98cf55c0952f248ad20c5b4a645592d25e479534a551577)))))
(br 175
(br 95
(br 119
(k 8 15 0x2d41e591122458d11862925a9aa15127e8a99a09720e39839840ad22f9b24980e648a7e09113a6f8b5454759c60e31262adb70ce1d60b50f25a4d51c62d294aee9f99e02d53f29a6a8838973649306f94a1b24fceb38c19abe8c88d11e42945e88b5a41aa46d4911b4fcb533c0b535429ac39570b54fcd924c2925a8a68eb27e6f9c608b10624c5aaae0875dd3f33d8b1640b54fca691510914926a5ab160b493f524b51866a92611b17a84824cd52d4cf0d198b0c3ad218d16c39a7ea496a7194206c90916a3980473649f8b51cd8741c1aa4245a8e64b9260459d6b28b533cc5)
(br 117
(k 8 14 0xc8aa219abe8b1a5214927a0c55447362cc88cb0cd14d27e62a521512ea594cd165315616ac7f09f0c5ab22d2a485659b346635492e2584ac96962d3d2d407f13ac58b22ca1ccb330c2cc102bc81658762c7316a5940e6c598219b3161fc730a8b1668d65314df0b4af216a234628d58c6322234628b566d9d14927a6449a8a495127a70d6562c2a24d45448d29226a9e85ab22c585d5512924d57927422c5a8750c897966c4b061dcb62c5a49a8204b54f59b18c6191e6cade050a124b83146c9160ab896458ab93f1823196a0a518c16a319b216a62a124799e16519627cd90624428c66082d9b2c38b48bca920c58c62d85a5ab0632ce608e69f96a16659c336b38b362413a3f84e8e6234d937ce3)
(k 9 13 0x156ed96718b43459c86a9a2ae4f58d10a484aba9a0c30e6628cd5a4b30b9062aa2b484a5632a246d4d2942e458cb3b1668d1501ccb31c72cec58668c51728aaa21635a53d09d2ea46c58cab16331659a9ae98b38b392e29459d3d292086912e38b48435955d567535ab1fc68c0cd62c6291aa485c4cd18b157434c14f4332e58848c596b224364c1434598608c59660d2bd25958b2254918b0c1166e9aa2b48d186689515a264688234b48ebaaec59663a6264c55449ea2a0524b533a6c470cd88b51cdef5ac4f5c562c62b0e58d3f5bc5445a4c11692ee1875a54d17908f21a2cd911729f9b205292218c0b25289559458cc5a7e5349eb66c889fa1ac38b66089f8c110d1822cc8a9226c9320a51a52c6254c15a458cb4a2a1a52f2b4a92564c49492f230ec5963187346d98b60830961b8c5849ac630e68db316c911a32d61592523b93d0b5b4a5e4b1ad26a8312c396b18c36aac8c4a7a2c98239a7e5a82c85a9511565341e4488ab5a40c6b48fd2a25282045cace8a8399666a8a894d27e0e68a85a4912ccd90a510e322418b513d2a22d2a684e86f4fd870a6b365acd981644aa7ec5ace0a511a2549ead236630259d8b4fd0d0912ccc137ce3)))
(br 164
(k 9 14 0x17727e33c2ae46ccf0d906359725c6086351b1ecc50d914a32e44936b48106cbade32e1ec5599e9f9be23655c356bd98709d11229467aaebb8d597b0d961d070cf18e46cb08d58bc99e224d51be0cab56be86fb1646d7111b161334628499aa37c810b085298e6691b09b18b2d6439aa37cb15a45dc19a34467b666251b1791771776cc9305e5995dccf3540cd1becb98715612633cd52146ad8962d3f3bc1625c45588d99e34a37c890a518b5c4d90b1305690c68c697944da33661ea0d968cc0969356bcaee1aa3446c86a8d11b22f82acb5981674a50770b896962c5b4b49656ccc091e60b0e0d92d2bc9a332a30265431982654679ea5a4304fd8e630e5a4a562c2d236452987386c5a262ee19d634d8ada604b4b66cba7e718224564d294226c629b20b7ae2356424816945bc254e337c2c4718718cd15a2fa5bcc5205795a44a4c58d92d2084b169e8c5ad2b7811623d871b2668c124c3644e9761b23048499eab8364668cf18a19b34662cd905e5a328662d9733c8f5bc143142c69691a5624c11961431ec498655a323c23c44893063126408996340f624dab36662d811795a4d938c1c6624c119a605294fceb)
(br 158
(k 9 13 0x4485a48333c112b493f22a668d9065d751894548334432ec590d0e5b2e9f80891b2e5b12a1a2a4d89485ac551aa3645bcc4824c46b1a2f4d9305690ac8d90b1a523657568c2d22f8c4982c38182c395e6243658b59d3f06a8c15643125e93230e5a4ac85c5633042e23e9634fcd9454e3019e94aea9f8275890a1967255594540b1664408a54a46098904cb128a9c619920e4541c6c589b4fd710e3026d8b6645c440b1a9fab26c9ea16327eb89590b19aa0b2bead21990e33657117d5a5af030eb8a0e56563033d0913abd8b895958d151630d9b4a30c4384290758d992c2b48163644d95c42c668cd566471a7e478346332365075c4acac62e2564c4a7ea19de033da319e2a4408c368daf30e94aea08f1426789496938c1c633c5905d255891866084a4bb1590baac65a52938c5a40551eda34a4cf2f458423c56961161225990c391e59d6909b15727e5bda35641875d4b0a8662d293344fc23c0b8b2acd97b3464789b67427405d72cdf8c647b16b7859cc38b8b1a9f9752d22f4e3364eb)
(k 9 14 0x2c66289b18b0d50d53657718b2c28a9de16f66cd18b78cf62c664b7ac27582b44d82b4eb06caf2718664cd17a2f2718625c737d614556f02ea678c12de61c5790626cdf0839772ea61d613bd2105f4ef1c6bb819ee59d60bb98e634e320e2ea3164b8668c5204c49d6b2a520d91be3ad6f0d58a51a3316ec9d610218a1c66c9328aaf20d933c1deccaee31631668d6f3ad714d42fedb98b19918d33a665b30eb68d7718d2ee354d186f9a366468c6fafa1bec5a2aacac6a186f82646cb12302bc9c601cd893150d1aa2ac4d833c2e2499aac59de040b2e61cc88b16cc6bcd583059737c204c4b4ac596338d691811b32c64189b0cbaee2eed59a30bcb466acd7ac60d164461d676cce30bbb2e624c09911772c6314625ab5e4eb032e6cc8333cdf068c5eb1a6084358734636667aea1893045eb02718659751be31440862b1275ada0833144d82ee4f8b161cb39772f25b51b09f2b4d50b6a36624c138c5e46282f26299a37c8131275ad294832c668b4981315290a106796923cc55bc31420c20c434c096f1ecc5136cb8868d5156b39be17533c24c658cf3642de4a44db2e59cdf3d42f21b2c8b461750eed19ab5dc21425486b1a2de312b6b46316df8c4975302113316c69753026caf2cb8d59b306c90a6258b2f25ad6738c2ee5ace308d999424cf1ab197356bb96b75c65c6ad8b0cbb1a5dce362418b3322c621c8924c2accf35431ab69790d95dc65cbcaea62ce368cef5653f))))
(br 117
(k 8 13 0x6accd17aa8ac219a2126c8668d96ad4509498b53418ab0aa21b233431466b56a2ac60cd09299a365456ad3f1fc4a45142a22d4815c49498a292514618ca94517126c5e8dc8e18c36556154427e66d9522c94af22ce2e25445eb36928214b398d204204ad37c634a8986d299a21215aa895708104098a51551151625711492a2514336a895765475084ab2544bd3656f0b1a8a0b1252a281a45891e4a48b5e4364508c51632ae5bd2906cc635fc18a36460ace55d9b23d250458b183059b59c314294c155c6323c18b55d3f28a94a12678a68631821675646554928a5a823db32ee15166d6f06c96623d63494e3)
(br 119
(k 8 13 0x30c2245e96a5ad711562f4a69b24985345591214d61d9d12a58489129294cd0631562d43345a9126f94e16a0a52ac3985286a9122d56b37ce31572c62925a82a2428b54fca4a126782b45e84a45f3342d6ab93f354930bb9aa2f4588b538c534a7066d774fc2ad630ad17a848a29492d45399e0bd29a03196a9f9aa49861ccd14a5382d4a538c1aaa495106aaee58d3f33c595e4146678618a2827e67af20cf4fdab524b535416aac86aaa21aaa494d1772e629a2d46797158cb5a8a6c94216b4fc19a2f467ac61952e45e8cd5ad5129219e14e30c6fb160cf3651b0b90a719e66a52aba62061c4b9571ccd91863349314513f14a9484fd451566c8b18a52526f94e1092ca2d5571574fc4fc4a455a12bb96333cc5)
(k 9 15 0x73294868950851492ca434a518b2ce4349561cc10ad10205f05f19cab14646858d5104494d654732f4d90489292e2ac85dd3f1775c467a922e24a5452d427e5a84794d14d434b7982156085544bd1772c6a69b29289496b06256f0d96dd8b16764cab0668a90c131286a52ab97106258b5bc7186cca759c6cc9897908762cb28c5995312868b598918b18b6ccc4b0e2f262d8f4a5574fc38c34ab78e35c4304224719aa438c385958b1aa6956b1652dab7956a48df8408b314e9486446c8b558cb9884ade0e312e252618ab62d1f58c9f8cd98b27eb7b6e2e227e15a2d4970d91aa44b720c54248fb2ab3b4a10a30c588c58e30ab47c16b2258b322e3ac65bcb984b9291561bf1c6dc8cd9733268fb2a3166f46fd915c4b7ace7ea8a0b38b947c1ab74d675bcc30b38fe2ce53b665ac5843327549b0b0b5ab393f74d9b1672620b2972314814542ce55c7f15747c6a92e16f3542de584653348918c31623e61ace5ac2de16f3145cb0ec582b462b1630d6718d710b389512e225b92e223e17238c953045bc6196b2ce2e220498b36668b39592e2112719aa4381124d8b2b16c38ce8c5b6ecd8326668e318229c8fbb643b361b2564c48ebb2ac5ace039a62c38424c6b16c9ad60b315931220454b96654c9b6e0d95c4c88be96b6dcb3b5e26274cb386a8a518271b0eb1956a88382d297162c46c5389496147c718b69252258f0c58c598a3f8a29291568fb6e09b315870618b099a3147f14e062ac253b0e47d730d9a1a46c5587318b21a1ccc51b310a224b08733340c162cab09f99562d9b020485162584736cca714521a62cbc8b18c36551f062c39a362b46c9aa10d0c64283994a1d446895304e359c4842b4cd1820ba96562c26db336460a1a35557534df))))))
(vacT 91))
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
(up
(br 92
(br 146
(br 165
(k 8 12 0x1692b25f55717c2aead8438ac93a3591e2ae2d4be8b29fa06c8fd25c5f0fd23c5797a18b3f4478b519f2b263c6d4cf91eab90edc818f61ccfab61ac8f0b294119235b161892344396523cc7b0e2bca707715e2fe2cec78cfb2e2f863cb50993f48f05a89a9653f48f0aeb3e19c578bec5926798c485e8a09321d231674cd58d63185a8991fa498ad86ad8b2ceb0b1e17d1ac0d63b9320992d47e92604c96a3f58718f2b6ab8c64e855c930cfb125755b15d26c5042da5a8fd24cb397d1ac8723c18b30e55c8f1ac2fa2ea869360872fa488c49fa55c8f56c2644390d043b12584a095962ca70fda7)
(k 9 16 0xb495d04c8b590e3595e15e1761e6498be19324c4b8ee23c15d1e6538af12625cc905788f0f35a493192a08f20fd5942f5690bd1faa887e95d17ab089f95d3cc8708721e25c5745ac6b2bcb159c126a085b54110f1fa21e5747eb4e9a935624be84d8a15a4574b490d61c2ed3f19343c770479b355c15712e4e8316b8aba3ea6a7e8d583cd69624312d38c3ae2ae96a318a08f917d12e9a87e90d6e41353049d21a18b34e5f5353f57115b14e798da0428fd25c6b15b26c1fa2759f2ba4797a4380f32e23686317a7e95e1322741362bc6d1ac5c47714e8796213517a47843d952bc08733e9a89923c4d89756c2d6578214af17c3b85059f312264274bd23d0b0428c121c17d21c3383f1ac992ec3f45447e9ab0fd62487055cae8b54d4a091e0ce0754d48f43da70fd16933ed589aa1e365950cfaba799264aaea21a17a478c11320993945f46c90d604baaae08d4345891d10d23a498bd08f08d17a8691d1c35b59709d91e3cc2766a9ca27660afab484748711a2641a762cb5a1e64cabb6a2d269cab92e0f35a44eb1217a6caa205aae2d586fc5a5ab7042fa9da1ac9819ccf8af2f4364b49a70b55c5ab12627669c588f329d8b2ceaeab22d21266c83b89b1262ea4796a1e64d4ba89b12e10ab8aa209b12e649510ba96b545350c589925c2d2c58992eac4aca7e85d55927433e25d5719f05a9e6c489b16225d695f4e9))
(br 154
(k 9 16 0x9314eae8fa7e9570c10d391e2bc3392625cfd6546a8364d504097925cfd2f40d7926ab8af56cf303e9fa354b1023c952daab8604f91810fadc9712d421aab80faadaba5a9e612a2f43949b0ef2e23242faae58c8797d6249d0285bb19cc9869d0d142ab92e1922f2c494e192204b51a9326326dc8dd89d11e19f58db91936a5ab0a11716a55b034edca1eb58348c9654c7af23e9fa43aea16a08f47487055c87aea479260bb1262bce11a155c55d512ea6a8326434a755cae9e6ac8604b888723c0ea5f48f21a568bf9571c26a833e5d55b23c2fac3979046b0e6c8d9aae53815d61ccf91e17cb51b255c933cc1792ca5a91e2ae4d85e9a715734e4d85fcd1afa5e4c482d57d30a5c5a71e22e221c5eaea47ab60e119c7980e55f4791712846115716561cbc96a4792603f25c09310eb88e123c23da71712ca79b0e2faab94e7ea962e230e5a8d902ea4792656d713f42e210e3045aaeacf8b883a95a25cd9021c1f8ee26cbb11e08f17c33833aea499fab1825c4d9e20498fa2f8568b512e2fa5c47d23d75025c5f13623d755945f5a155c0871265d44ba1aab8d902845d4c496b3c49521c70825cad324fd544e9)
(br 142
(k 9 15 0xb50b5262608285510fa1892e25f4654c4fd0479823cc304b50304932b62d4f35a4346a883464789b56c5d8934c5570b0a8e2162ae4385e93632e56cf34c4fd2542fa5d55709510ed3814e23d572c262ae21512d2364bd3544fcae82d5655a4a88628b529c67c6955765cad9e6ac8b48b504384c8ad90ed386955b2cab891e21a5842ea615772e29895aab816a67d5b0a88b533ec38d647818cb2957664b48ba4689910e3660b523d871aca70af0911b221a5a8cf89d62c5f0b523c933cc21cb28cb97117134e59462ab626497033ec59e62f9262ba6143cd8b0be9715d45aa62314a717505758969cc7898afa5855b0d3aeaa8861cf310e2645eaca479fa11e1dc1514346291ead830e63c8f3cc930b684c8b56945d58f23c6b3554b09714e34a594ba8ba98f69c4c56b04c98a5d45aac247817d772f206a59551cd3ababf9752d607d6544c8a3aba5d42bc4796ab09aa1022ea2fe23d4708d126b88c63261a72d5712d6594870bfa8e0be5d8bf96b2ae53a7609717cbd19530a5d46444ecc9b325e5651c91775e4baaba2f2594ba96b544993f521)
(k 8 14 0x32ab2afe32a2b2478ca926d589d9762c20c9b82caafea382daac823cbd2d62a2049b4e3a811e64d691acbd5d56d504ae9aa72831e6a8c95d459415eb28c52c4b3aba0a11ac25c4a9755f418b1322bd67296c2829cb8a96ae9c22e20995c5751715740a58a63cca73157d2c53115d2da26407e4b89315e62818d610995d40c62f5a92d224c4caba6a8a38c396d25c531322c45e88f3145aae206d3142f27784b98762c132478bd3145fc4c96b2bdc31952e2c783e8bd36a32a5c45e98abaaca909fa12a52c5885e8a917510aae9e614b62c578314a72c45f44d97a7e852c26cbd3f452cba9e63a42cab4879823da752d7d3555105e82ec49ab22bab289b6542eca895d4ecd502bd7757411e62ae214e5d45789b1262766a8b117a097126648b117a62aca7ea4211e58ca8816a26c4bb265ad691693c4e9024c5a9d211e11ec98a715eb3ad208556474aa252cf35050d))))
(br 112
(k 8 12 0x4e8bc8bca1a5249b9ca5a4b105aa3a4d4434b392a0de29cb155c5f55d2d2584b530a16a2fea5a6a16a16a14b2d45791ebe859ca7162b0a2a14e2bc2f5590a914e2bd4b1152c50d3cc3121dc1e5794340d657a6e26a0f24eb220b523c11e4a95a09d32458864d0d13a23caf13253ace26a17f62d0d1690b48394432648f2d42febc96913229cb15f40b124c2c4a762d6152cfd16916921e3b8b505a4a4a9622a55cb4ab25a91e0b51323595e0bf95e0992d48f52c1dc19c2925a4e51dc932c4ad055d793163783f4b48f25781ca5a5571795fc6f0eecf8ad8bf8d615b1bcb504995b1bcb10bcafe57a9615d2ae5457914b2ba55c5e56d2d42ba15eb49511ac544ae92a5e81e4af1792d237962ac9366a87e87e9261fa3b8b487e9691dc614274b0a2a354b4936588262be9611634d4fd05f55967cb0947454b504c9353f44d46a9a14343544c89d1020fa2649a81f5a12fa2655967d152ece9)
(br 142
(br 144
(k 8 13 0x6297514ea685d58b04c9226285aca709f132bf96b34e62ca7314d78e611a29c234b4862d0b28e3985fc992d24898a47ac203e8bcaba5d4b529a12e27c1324a91e6080d2478d65e9420bf96b634b49422f42ec7d008b1bc991acbb24428ebf8b483c8ea14d5a56b1423581ac750c624c8f2bcc50a6899276bf8ab9760a4899654b48b4a76c396a1475fc264951951472c25e57f1a11471a5691acbd26cd50ba96b544bc8b49792ea1956a462d693125e55d0285a93123526257f574176c4ac65ac28e654a118a62d69534d50bb14e11e264264bc9365e9e203c98a2f56905945a94ec584e89313b2045e98a64979584fd)
(k 9 15 0xab9fa1f23244c96a2a40e26489918b494bd26c3e43167e9922a427ec5931304a705e9fa08f30476afa0b494e65cc115e7890d28404d9327895a35461c988be8f1284264c496929a4c46accb947284730d09911324c4a11f4c114d13229ab48535690ad655573241921925e4f155c7e851cf10f121a648f95a4bd1411895f43cd0d157584b496a4a85a8c90b53f418f33e65d7d23c29cf13042ae584f10a898a6a82d5752ca1577057d1615fc8f2643647e85387c91e5a81ac8f14e60826c26c8f56c11e568b51ac23c929612ae539321fa01fa55ca15f55b23c23ca73048769c69c376be96156c7883988708f18f2c23c4a70f156d573041691f45688a935284c105a48f5f4b098a7eae2023dc15f4b090d02e2cf8d617cb492629d8b2d41421dc9309d0abaea5a4f129cc118b0931163b80e65a8d6478af0912fe5a457855d694345c4b2b76c39892d25fcc7ac21572642ae4cb123649d29cc53cc04b9362bc9556c0fcbf8788991aa585570d513a4b83557f2bc5a47c91e3597aa583650d13a0bf9712fa6293a4c8544c51692f42f4b495d2d48f0872ae2ae296c5ac22ae17155d610bf94e0b09755c4a6b1a296574b512247b164e8285350870a15d4953c4c1023d751a2364b496a14b2ae57423d692d4316a58af39e14d434b0aae5398a1e214e2fa628a1274c117a798ba9570b518abf85db4e1691e41752ba5a4790931aca12d4284c13cc12e27c479422bc2d6629761692fe122509824aa9a1512445d9470c508f2842960beabafe17f2aee198b5a49b1acbd35559))
(br 152
(k 8 14 0xc1029a628bd2a57516a151182628b53a5350e93b43a4579750a59750b55a46b2f4132254ba96921cc10a59222bcc53f409b3a48d17a484122569da10a1852eabead23644c97a304950ed314fd1ca2b62b252cc51820c1254a59fa1572c626cc53a5353c4162b385e8b115eba8535672961692f45894b26d5702d2ac9511524d8b495115e4897a14e1512d2ac8a91624d85894d244c50b49362bc2bca9324f30b518a03ca9a0f262af2224b10912821751931a49b5a417526c95364bd3f50d)
(br 87
(br 121
(k 6 10 0x6a8ba98a095564b48b533e399624d85f11e0c5162b084988d2d23250d095162788628b48b512aac81fab490d1ccb126ca704a88767c47ab629a2a2574d508f59c574ba915254167504a6ad22c2355152c547)
(k 9 15 0x4696911e21a4aace2d24844851917d15a0acaa2282b48d62a24a9212f5b910d0a091e5ad670ebaea22abf8ae8952642ba5446b2d65eab262cb196731e4342f4a3aea478a39752c61c336ae098b57486afe5ad216542d25745a4ae92aac85fc9b2d6589214ec28432450ad22443266288f1422655d0ae92243c285692ce3c82442b29a8f22655d25408aad63584891514cc510f2840c51b448afe4d96207911a2f44989923c049ad2358a167c77ad618b26c1e337e3587e30e6ac6ac1e5bf30e358a60c624c8f31442ca3942bfa42a69aa1695d4a585894b61c1692f4588d6c58628b513f31a5449d2d23c44fc565693556b0bd09bad2ca85a8bd21c2d2a68bb59c2ead5878ad219f2ceb49aa0c4afaae9612ca17aba932588868d505e8a7126868a68933558b0b52a29bab2c983545aad21ab5355d02653721a1226aaba0a13542f46aa6eb48d63721e54b15917a354a58ae9810bd32aba94b62c1aa2f559434950b51e24dc4dc7889d62c17a29c4894b5650d05d53713a3c58b2641bf1ac9b21a2844542455d314d52c57f0bd0a121c37e35ace062a1617a5a90f09917a48aba21ea8818a5347912a3945091a11a6a818c5a8871acbd5a55902649116a3586a81ac872d5b952c8f4940a65acc917a05e8d55049ab720793154d0a08993549a81a5691325eb2a4a83554710e0d66fd6b0b489910e3591eb38284ef08d2d23c45346b28ec9872835a7e58c5389281ad4d354b0ad2b58a69350a717126a35a6acd4a9a35b165e42e29293528e3ae1376ac53bc62faa3a9aba804553492935132158d614d70c8689bb561795354714d9f5fcb10b117a2ca2d2204c517a478594162244c52cec6a9ab5851cbd1632ea5742ea595b351d951ab2f22857116933e61d3b02845396232a584c962c478588a11a92d23c853893324c505ead23250d5357f484fd))
(k 8 12 0x8f56458a4a2b2a8819931262aca7ea420b156409a98a2d5572d2479d2ad8b48b107e94d0fd5fc9f0b09653045a8bd23d2151c2d2cf90f16934215a78aae04f8873a456aae9b8242cfb4e13a3556b0c515a1f8ee5d8c582aeb08b14945750d59c3145a8c115d15d1b2aba4aac85fced0c498a7e90d484a70cba4a4546a864d4d26ad78b4af262c2d22d22d237aae5d837a8e0b4a4a4d5571e65fd5b67c51c3145a94e2ae4fdb35fcc998b1572ba5a45744793acf9aa32610d11ec9aae10d2ed5d31692ab20bcb4e5a42d2abb8613e19c2748764cbb1a70c3a6a2d25f4d3997495572fead8b4a8e748a68ed0ab9768682bacfa8e17f55c5a5932ecd50cb99f55c5a418a5399755db33161972ca4399f64cfd4849b)))))))
(vacT 105))))
(vacT 167))
(vacT 115))))
(vacT 145))⟩

theorem cube0 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, false), (67, false), (55, false), (193, false)] (rootT 1) := cubeAll.1
theorem cube1 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, false), (67, true), (193, false), (181, false), (205, false)] (rootT 1) := cubeAll.2.1
theorem cube2 : ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, false), (151, false), (155, true), (99, false), (95, true)] (rootT 1) := cubeAll.2.2.1
theorem cube3 : ClosedP 1 [(145, true), (123, false), (103, false), (115, true), (167, true), (99, true)] (rootT 1) := cubeAll.2.2.2.1
theorem cube4 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, false), (67, true), (193, false), (181, false), (205, true)] (rootT 1) := cubeAll.2.2.2.2.1
theorem cube5 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, true), (91, true)] (rootT 1) := cubeAll.2.2.2.2.2.1
theorem cube6 : ClosedP 1 [(145, true), (123, false), (103, false), (115, true), (167, true), (99, false), (97, false), (105, true)] (rootT 1) := cubeAll.2.2.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
