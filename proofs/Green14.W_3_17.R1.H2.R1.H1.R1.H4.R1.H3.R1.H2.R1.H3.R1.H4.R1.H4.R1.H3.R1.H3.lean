import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Branching certificate for `Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H2.R1.H3.R1.H4.R1.H4.R1.H3.R1.H3`. The lane checker on `Nat` bitmasks and its soundness proof are
adapted from the merged `Green14.W_3_15` certificates by Michael Siebert. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3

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
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, true), (135, false), (125, false), (110, false), (155, false)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, false), (151, true), (99, false), (95, false)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, false), (103, true), (163, false), (171, true), (157, false), (167, false), (117, false)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, true), (135, true), (162, false)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, false), (103, true), (163, false), (171, true), (157, false), (167, true)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, false), (103, true), (163, false), (171, true), (157, false), (167, false), (117, true)] (rootT 1) :=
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
(brp 135
(vacF 135)
(brp 125
(vacF 125)
(brp 110
(vacF 110)
(brp 155
(vacF 155)
(up
(br 160
(br 85
(br 134
(br 162
(k 9 15 0x52b2a28cb4a8e5dc5a4ac94e0a74fc2cc53ad213f2c6b49d213e1745b8a52a4df0a51775644fcbb96951c3345689d132538244a52dc2942c229c5caf22f2ac8ac965172cca7e152a683489114a224468b95a4df34416937d472c65dc67c1e44ea8e19a2757708513ab194e2dc05293f65c8711b1723949fa8e6f8da0df51c83059d4737c2a41fce52dc2747294e4c833ab993f65c284718718ee2e65baee1834c56708d13a2ca59c59446ad2368284b381859d5a4851651852eeacb46528528508cd2ca59c8513298a8e5799613151ca697716714253856463cacace0672cc98a8e6f8da1774d4112b4ab21a314298a8e5798629e5642153509965c2846684489510a20c0a119cbb19a22ad6214711962b432c56a122641dccbae6c98a119a338a72942124284c94a2bc142428ad2ed355dc15ebc85e4bb90acc82ec728cd664549791c512c214a55ac5e46f9630df2ee5e4b194aacace32e59c3344295a2ce65c4293f01e5cf59d915cc0852f22e5670848e25e5975cc1675e4a6ae6c895e0f212a578428952a4264a69ca335772dc212a78214cd21217b714b2884a6a234bb82a57729e528dae68bb8468ad10a5dda52120b91149a88d08515a528da29e5dc836dc2344a82e5790a11966f90a0a11a223479169424712bc3465288d0509be29c85052aca2eeac961424294468852ce548585a33949951ccf08919626c538b70b49125342bccf2845aca38a396b59c5b85ad6929a634a12540f21068d96314eb583c8cf166a3829c428f2ac99a1730b72622cd471712c29a9596549d09b2ce0bcb5ebb8b1b2259c59d8b67416562c8929c4a8cb16e2ca58ca92cebc86dd4714eb48cc8850b9b9e59d9d564316ce94f424570a916b2b259d6313a0a11c465a1236821435942059c612154732caf0ac94e2dc1e4a10b38ee26c32c4db321362855921499294c7)
(br 180
(k 9 15 0xcdae66a98502159b0a56256d0cf0fe2e44fd8962d5f0c495232634ac59caa6843862cc30e52bd6714e14b65c316729872c6b384194e2e8334a70cb96715c5399609b0fe29626c65b2e43859c8329cdf2942e6624a918b2ee72842ac25bb1e1aa31665c31c539972542dc539cad2831d8b0c998eb1b6a29e58457cd5065dad17a4a99e29c358c710a624a50c737665c5b9aad286fd8b29e18e3955f6d58d18b30e30e30ec5abe32e31d4f61431c5b80ce67aee1a232cc730e3682f6d79935dcc39060c716edb99730ec5acab58294b299567465c33c5dae66a8de8b3ac64fce90cb96521433431c65ccd654950a7043b2e2dc539962ec29cc488533c6f4c498e528bd8678c716ec686f85d96ecb9aa84810a5cb120af16ecb8bb0b38f2679aa72ab219e0853347e8cc95932a424df2940678a51e59919530a59587334595093541162444a88d17c184cb1c61952ca4a85e90a17272a62061b2a4a965224394255952ca1422e4d511a6786a8449d2142061674cb2142146387e9c63585dc6395239428509624a52bc0cd1733f5956648d8528cf0952f663a121091ca53d7b0df18ec182f6668e56154b0df1bf31d7315c312728da8a79ca31d8513f19731e6750914f2ee72aca368c2842aca0fd295950a51fada8214a5152658194a90d22e4e52bdcd0de9892bc618d287e95e12a595090849420f24249b294354354b2a125998e2ca5b4395591651aa2ca21509224594caa7e05658532acd9673345c8729a219b29e4d98e529be0bb9aa295bd10a2a432a528852ca848428c496530a368af394cf6dd47)
(k 9 13 0x29e5aca52b2678848cd53cb595933c775dc2bc15e334cf30665d772dc0c2a12af94f29453c618b32ca5dd6b067a125dd5931c6145dd6d052b0a19e84ab230a15e31d77595470b595959414e5296b2b2c685398918614e2ccdf0a70c99776d4294bbaca63ad61d22eeb28638b32620a731c71aeebca6a7e81b7594da9590cf14e9a98ec9831a9a99531c19a528c6a6a67aee848264a71860590ba539be18729d6b0bbb1aac9cab181be18453b1a5295914614737c4d45198e7e832c5394a196bba121470c294d264a732c65c2da52865d85564a728e6f9caa58b28a3057d291522be5bb8a2c62dc53b1e2ee29d6b2b2c686686895e2dc28e58caf35414a51d952ca3445b4b19aa6f9fa19a29c2b2294af16e29ccb1762b20991423358d29428cb714e2ca5b457a8e67a122ee0fe1656c5472bc2443f94e19629c1acb096d51c2b86b28da5054854b12689fa16632db10b72c613253b1a6f851cc28a767c5b8a385798b28c5bb4a1772dc1425797751cb1b62050ab22b2528992d6bb8a7634cf3953f)))
(br 132
(br 154
(k 8 11 0x792c66a9be0b78ee6a98e2f43545d8bd16f1661ac5087d31ca50ad09d3543dcbd0b314e32c5693d0c72f4a56142dc5d8c316331a16f57d952f45bca28a33541f45a8bd32a394569660e90a3734bd1950ad28d9d0ef15a0d92b4ca8ee39451b1a52aee31a0ad2856f09d1512b54516f1460a1274ad04e9165a98616d5bca882d457adee08e53542b217a5b8a15bc3065b55f4e4a898e83858c9c96a0b516e22cb33542842ccb196a0b511623c449666a8c58b18b32d416f2965a96658cd51f56d0c8aee2be58cb70b6a9e2eeb1b262c65bcb797b644c28a362c32229d8b6345acb8963675512b42d616e29d6362c26462cc68c5b22728634a12c62dca898b2b56f4f4cf)
(k 9 15 0x51c612cc6192a16e20c83ae20a8b1ec28da08d2a26145b92a0832dc8395ac682c64ab2a16920ecc8a38da2eec295a051ccbae65dd592c63686192a46b3a18d53c63cc8a8e2ee2d2c796b61420e8f841cad62c1164482c5472d63688d13a59ae2b683547d0c588f30a1f4ef16607d41c5b8a532cbd05992a1f4cd0a72ee4fc83862ccf065aa283ad627e64c6786ab2e0a132c778b319ebb82c4cf19683ab207937c2d25bd4915e678e0a7e19e83a8e19e10e58c5bca17041611e4b5b8e1aa5857716927eb19662d264c83a8616641c0c2568184d52ca3e99ec596eb68b49610b096628414ecb8644c2969544b096e065adea8a0e56b5a0a71745289d14216b30aa89612b58d1070678cb41d6b06a8cf20e598a151c5badaa29ca1d21a55a431c6956941c41c5d16e4a8b196916930a695891d22b4a50594b49852b2584569664a8cf0b7b0a594594c296967415f5bcc587f614196b7ad2748614b48e2184ad294cd02856f2a262c29c5b966c28132acade58c0a50fab78ad62c6dc584b2b5eb196e2b25b4b096515ea399e0af5ac122598cf8af32d6f41c0b723c5997a1749114a2542f4328b714a50b121b52dc6954718f28ecf86790762cb195a0ad1072f4915856939433ca3863831cc5b26598b58a532630d070c30ad2b2c5862d5928e294b333d6f16b059ad62943dc678a75659358c316b085e89557cb186d458494b4acf96516e16541d8b0c716eb1ad6031c7b966b58cfae657d9d1d2ac8c48468bd14ada85e8a5694b2a8e16f2c22bcf714e41c6198b63d692d53d))
(br 141
(br 126
(k 5 8 0x5dca38bb1665dc26d8358c5dc1dca57142c6d783b9760e3a622946b60d6b0a52ee0a12947751cc7)
(br 158
(k 7 11 0xb097b15958c262b78c786d132b182ccacad61662b2c99315bc584a685b932b1b4a6c83dd9f0acb2661498ade1de29a584b59593dc58419ed19616c46bce38a6b0ec696eb19ca14a18e2dcd919d32e524d51475658518931eb09970ce9613dccbbc618e51ccb95e16ea496a0b69633dccb8b77341fcc38f732e4185ba9272ad21661663a5590bd14a19d564d55ac5a4ca85a4c6b4a31eca94a1d22cc20c4c96b6bcd558d51)
(br 162
(k 9 14 0x17930a13a418c297716551c6d03dc6f8af5cca50b496b615470cf0b4922418948da568b187c9852a2ac93ace82e8b31cd33a2b25ccb8b0a5281795ad935dc5b95a1ee2dc53cb19596549d6342ee31d6b31e32e418598a50b32342cc6893a1663e48305991664c7c8dae689f9773262d6c28b70c998e51c5b9a205c9ee6f8cf16e7cb6e0d1142ce8b905296b15151c6d5e48f95eb684a8ad13a1832dc5d826cb73dd8f5341662e86f8cf0ee23cd1823ccb1364294a13658c2cc68aee5b86f82cccf5ac37c6388f09516667a8e1775e45996311e5b82f6c2ab21662e8d12ca58d7930a1662856d29426cb715db712915209b1667b89f63c0eebb8c71eeb58614f71652f247d775642cc9f8a30a116667a8e3682622ccf718e5645d28e0b194f3dca38a937c4794a2d61eeb182a46114765451aee5b90605f284688ce87b91f615590cf51c19ea38960772846887b9471764188f11f085346a39965285488f977176688b18790e223e4a89d26cb72bccd0b196e51c2e4669ee05acbdb0a2d2b6a8e58cdf17b09906713252aee2dccf04c96e0da16eb199e334f72cc0da568c78b75353116b0ef0ac9aa7b8a68992dd8d16b16ecb947284e5)
(k 8 13 0x29e0488992dd7717358cb37042eec6821cdf19e569b14c437cc286f88f17616e7b9f216e51ccf06790a0f72945bb1a30e37832ca528e2dcdf5a461c33d470b93dc5b9be63c1b26ab4a6c47153f19e5ac529aac68c7b060da52547285c11c728e19b5bccbaee58c14a2dd770c351ccf052cb588e65d9f06f30c2deb196e6f858d39177584a49ee5985646d0b715a624830b716b2b4c4a9298ada2da2f65dd8506756360c3269c8c8ac65a577354322b197706bcc3abeb1b1a1424c5833942f6af85c4d90f22a4a894a1875945a4a4b1a2ee5ecb7395c502bc52a72544871ee09cae65ed6d06c9ee2ed770f717636459ac65b85b85b86c8b33dd8d163544cd0bb90e0db89960c5dac65dcb70b191e2c621cb33dce563d4d))))
(br 143
(k 9 15 0x67d6d31ab98b72ce544a5b1e14a0f715e5b82ce2bcbbb7a31cc3b1652ad2070cb4acec7b16a899a2a220e4e86c951068af2564a88a89596149d0a8b1e332a3841c7b8af5ccbbab246b3a2b22b2df8b72a2c68336a395e31e5e46cae218f4e5855b41ee5458f5344c46c833d9912a428bbade0af59cbbae6262262b78534af2eeb982a4bb95e3dca894ae2894a622cd6717933253977185169252369ee16f2cc2d27b9994c4b706756930aa88748b492a050b82948da7b94ac781c337eb4ae6578152e68ce95e2cd6908315e67b321695ed5151c27c09b5cc851d2528cf8c315e6783dca533233d770851d210acead2ac99aa2830a2f41226a84899e7cada0c5ace5b9870b3b2ac7a9aa88b50a50b52b46385a8c72f41ee2f45baee15931e368bd41c20e618274b31226a8b583b94a638578b533d851bd0b516e679f2b6867c6d0489be3658f16ea6a721511165694d13a1ee3645dcb929a27436441cc32358f0b2b3a27463c5dcaf0d95c4c2adaa3820e33cbb91aceab2a29ea14f1b27b8b90d516a2945095e16e2e653c8b2b420eb095927418eca831c5d89d634d506c89d62ca2867814e659f233d8d53cad0c72f5510c333e0a1352a79512943dc52aee1962ecf909d30e31c2d4294c757d0702e45095eb68a89772b4cf4e535)
(k 9 15 0x18932660d4731e5a82dcb298e7ead216d31c1c531ec3ae618e2745babe7aa72032d8f29431e6aad2b983f57315a2de52865b1e0b68d13548d1992b47ead6b285798b0af3165dcb718619d1faccad663d670fd0ccb3ac296d19d0578f766d6d1fab4a8ea285b8292daa8e1476d4c5aca07196e29c639615ac19a2d54916e0d796ede98914e63a8e9eb0e063b0eb585290751cafb3218b1326c85296b29a6685489d0fd0592c29eae260cb097708911edba6a6c96e0668fe6c866ad20f53646694e65864cfd2d231a60d4d1af4f43d452b4a634988c18d55a53d5ac595590d53262ee6dcd796e264142528b309eb26b28b99af3262ee599315e4fd4d4c70694cd5349e82645a4c696e2d2dba7ab582c26ca7aac862cc6a7a1652c2d2853b1a56a6a67ac60b72d616e36ab5838cb719eaf94a9e85acb394731c5e8cc95f28eca841cb4ad651d653f430c16eb396b28c16d2dcf916630c2b44299e6c81b2cd98959c2cec496e16d59cb1ab22da35e1fa294c3b169e8bd5ac30aca8cf51cc73d43e42b4c299630c3f42d651cfd1325285eb0a63828cc318e83828c6c95a67a6aa885ccb70a515a31c2a2518b52f40a52754f05186399eb3833d8b5ad510c3ad663d635b42c663a9a7a8b696b1770b6ad663ac60b759cb198f534fd05e8f919eb084e867ac20cf0cf6dd8b30ea8ad605098e528c695133d4f0d917732c2cc32abc9615dcc70d916a17369d6d33d634d5390b705294e0b499eb098b0c5ad2b996e668c785256551c0d960c2bebbb463796e27cfd4fd13)))))
(br 90
(br 132
(br 154
(k 8 12 0x14f16d57cb9b1a19eb298e2da6a8142ce9992da1d617333d9362cc70528b3674b69aab182da678c33554b07596e20e2dcc30eb0eb16d124ca8b157d0730c51c569630c896d2b55f056adaa599e4782b4c2b1a0ad33d6d35419ec59c11650eb19eacb221733b428476abe2f5850b9b2a594c8828474abe595854f46c46a9635b4c75bc53cb18838b28b331c2b2c299e7699d05dc75b3aac85acb9ab2c293a18e1aa31cb320e166185284478cf98b2ee65c2b5a72cd4b083966284c59635cccf5b545)
(br 158
(k 9 13 0x1891ab57cb5b4a1d250cb38b39731673165cce956423c74a8eda859c5b98629c19ea38b68728bd6ccc596e478b594731d610695890b72b55f05e96d34ac49b151c7545e98f585290b089926cb096532a6148f3345d82845696e75811eaf9d6051c732cd690c3a8e7595e08f5b4ca9870ed2d6afa0e618614710a12dc185284492b43ac316ac96b28ee18b69611d662d9b03d942af91e6782f44aab20c49423a274abe59d851611673163889918913ab0a0e5a4c29d21596b4c29492cdb505eab211e1c4ed0eb19e5b8c294917a5781bc8f09941c950b597a56430a74abe0e91d5491eda516d2b23ac3a4585a562d6531d6f0acb0a0c75cca399e05bae667ade1872dc30d9718e18933d475a51b16b0f6594382b787696b1732d63d83d94a6384197315a67b260b08591864796e11e678ac87b2ca639d615a0cf17ab786b56b14a63aca05b8cf60daf04798629c364254c32dd8758507041d9d09b3a5b50b715a63d290c746c0b76958f1b55ad615a563)
(k 9 14 0xcf1aa3e9850b316e29cbd05696e2cc11e5684789d2ccc303a8ee21cd514e14b51cac8a38a716eb08bb8b71692de52d4746c56428c47a8e2b4d533d6d0284b716609b16659d6f2c6839862de58cc70af93e11e31c75177316634b398b20c618b35bc584afa7e58c470b796318e4182ccb1ac2839491075cc7b16f0b365ca3a9667820e5998616741c5ecc699e30e9f8678838cf30d6f23c16e7785998b33d1b0b6ade16e59cc996d4e434a5dcc2ade33a3a5636ac29c0f6488a52ce5999e63aca768274b70b495a2e652cb330c11a2dd6d1c50419221c4b711a08d0e2dea8e5699e0b38b0a8e2dccf1c42c2568598e915ac2b1a1662b4274569696642ee6ac9d6159d01c4cf2b406d11a678c75ac2745a445863caf59cc30e52e267a8e59ada6a82deb39652c6142b9a0e30a047aca1a874961615ab0b38f62dc59459cb0b0ad784eae63b98e2c2166b28b096562c15a2cd6108398b2b56766c29cb38b296115a614b31420b315a29d6362d7318b30a1071ec5685b4571c4b30c2ada564a152c2c2634c8811e388796f56d3943680ca488750e25685cd676c43b2564715858520ccf3b545)))
(br 141
(br 162
(k 9 13 0x10e2dca382dcb895a3e42d62954f04e9b95aca5ab2c2b1a0795a438c578cf1772cd590c5973564f90e92b41630af5cd593e49d6742f660cc8a8e29e17b3e54720c62d730a11f23dc638c89970f92d2c1a8ea58678b718e2bc1f2a3a96cdada0cf21c20cb70b751c2d25b8c293ad682cd1f1061592dc9d0cf0992dcad63419ebb9471062dc4c4598f910666c30d4b6dc30c5bb16b69ca1462d651c6d0b762c674c286782bccf51c9f8b35859b0954a4b09367c96e3a4598a51851ab675590cf1be1be5b84d8b331d8b5cc09f1362ccf718e528635775642dac18b6aeea3a960ba31c5acb706659d1e4c283c9d22a4a516b2cc09b1844882b8612dc5d8b33dcf920ccd0a39be11e5b8a397716e6184e5792c261416eb09630568439662e56166c28c2845690e2cd4b6dc52c66c5694b5dc28c4596ec599e179704d69851792ca58429654ada2c2564a5b0adb82e652c9b2946788f06f10e23cb2966c58b69650872cc8331ced)
(k 9 12 0x30e5dc61c418952dca395a0b72b5ad0b712a0f72cc2ccbd16ec286f8cf0cf132364b72b58d0a11762cc3454918614a2625b9de16616668851cb316e619be21cd511e62457d6b14b0a11aabbab21420c61ecad2dc5ecb786dda5312a5a8e67ada2b21522c2ac8b939458ca78cf0d295219e72aee0478b357ccf4fd3902cc613a42a459b32057cad33d992b22e4e50c727e15f2e6678678b331d774e5653b451c08f5a4d12925b8187525312dcc316314b5dc30eb194b4c45dc524a50479c6a3ad2638294b71662d2618bb830eb491e2964d94a2ee5a43e96663aca7e8ac8d29610f718eacad619356467a8e0d2ad6c595930a3160f7564c5b26598ac98b18d5cccf262b78638870af18e1066bd8d2942da729650d90d9594acb4a988b897333d6316105ba92c38438b765c7b8c718b063b16a48578c716eacae60b762c62d610f75656f0c5b0e33c578354ce96131a418af3dc5acc758c31c598cf17b16118ecd987312b68c299d565475a53d))
(br 143
(k 9 17 0x7a81f26a94a0439666aa8e043b2e5686a94a5858d39418e30c1b431c618cf62c948b92bc30c41cc998ec39ea0a516e6a8768b7584e54e45bc18f2dc8f1721862e45e86191ea3ac2b4819e2bc61b16172b69ca19317a6383acc990762cbb8619932eec39da35416b2b58b0b70a53545cada172769ca9c80c3634d6a52568bd5a56518b3323165ecccae62ee3e419ece8caadab9ac20c75ac69d6d0c730eb0a9e0c398d18d30e5699d62d651770d518e655990c3b5a2ee41d8d62d790c3b4a0ad665ad32a0ee33d9d58410730c638f961d6d57d3518318e36e10ec5a9e0b69ca22c57ad2564634acade0c71ec538af116b3b362da2d2c1875ade176a796702bd8351c1da5b45f166b382bd672d2839862d21eea7b5e0ad3446ab363783dccd19b31c15e678bb0af1ec31db30cf1766cdc30cd13116e1be7695933c63b36b38d98674af37c638eb3261d6d5b0a0af6dd6d66c33cc9aee0af594ac9691b32ee3acac96966d7b51c5b4d986685799e3185b4791ee2bc7b53c830eb1860cf1aab699d294584bd9712d219e394c1adaa39591470c1a8e29ccf20e31ced0c29690b322c578b497b5659905298e2d2618b495933dab0b68d9294ac9ee66a960cba8e5dccf03565b99e2cc52ace16e4d5612b2cd8568f615a31a508b330c2cc638cf31a1ee30c0832dc598a533461ace2daa385b5935dcaf83c1725782bccf2d2275ad1656342dc5282546796e51c5295e66bf20b496f30c63aca1bd30c638ed59c1165b82bcad4d422ced33c33cb38c709b37ca562c0af1ecc702bc830af33e45b3626a3d99e1162dc4a85789a98f5bd652d233a6b4356b78c73b56730d075cd45)
(k 9 13 0x61b56af86b49517ab1858db518b694b29855ac2c4618cdadaa398f0d68a917a5942d62bc254b760c5ac594b6abe5cd6f58cc3007516ed29525a56d0b72d6b2ac6639fa17319e30d6d30a18730c6785eac6768b6861cb9adab18c33f53916d0ed2da1da1da6b4ca96d1bcc316d35a30a5b4ed33d670768ad06795a18676b5ebc96d1ad2dab9ac618d2b4b6acaa286898b11629214e1e4c718718b31ce35945cc5acb991657c1c618edaad65842dc6fabe1aa23c624b096e1c653a8ec3a7a0ca95216eb49fa3b431c6f94a63c166638639c6b59fa1c676aca2c215a94899172564564b0853907634d9061d9d59418ec5961694c394ec998e29ce35acac8689ad2ddb55a53d0d798b2e66381664189931c31c5b9aabc8c38af99909958461d8b2dc539b29aac631a3d416e7180c6c38b738d6d3f53f16333a31c61c33d635b461c5cc14a5ccc7595633f45cc33c19eceae6b08bc9592c25b4c3a9e0638a76957918b0cf5e5ad2c22e6ce96d58d354e513))))
(br 134
(br 162
(k 9 14 0xa385294720ca585a4a50ba28c28d4729c29c2b214a52d6f10a5790e28e29c9f37c59c9896929a2e258ca69691471672dc6156b20c2ce5a5831832ce5a5471bdaf18b0a513a3f4564a68f258a960fd14a589832d65a4614c196b16b4c452ace2d2a6ae60e32941dca68a30a50af17746c855a4891690a52e4b366cc702face13e368306b494d59c4c459a8e5782745d98e30658cb491f62daf0c713e29a4c8665772d258c16e31d312d2b394d62c163225770ccace988b39970b71ab51d9d5a42dd4d2bd730b31994c428e31ad22d2a6a9661827ea38de31c47830a694cead26f88f08493e638bb852a8ecf94765d855a4a68bb94d58c614cb85b85bb62b496329ab98aee6816f1bc1ca5bae6b3b0a173294bb8bb96732e9fab2534990548a68ad394b714737c274c720c3065bd6702cd6951ca68bb96756460c59cac96d51c59d6f1bd9b1671692b2a39061852da14e52aee16f31eb48598a55b5471471865b4294518ceab2b4b2ea58638b713f51c51c5f09f94d6445358533ab3851d7705b9476756914acbae6579962e2316b4863ac60b70b72b4b5ace30a0658b35dcaf5a547051d9d1c4322b79852ce5dc990b398b37c8556433a2d65ec9916b2dec5ab22db3616930ab38b596d2b23aeb1b1a05b8ed2b5672b213531a645d71da565636ac644cf9a31a532a2b4acace19132aacac6b782ce67466cd2b0ab49596ac2b266cb897b2ee428ac94f17b34ab396b1e5990c8ab25b50951c8317719d20c38ed895e26a3b5631c50d899d6646750961435662d9d362b4ace2ee1cd6646f90a6544c862dab18b65d9d5645dd4d5cccf)
(br 126
(k 7 12 0x14b28e5394a0a72959514d094899294af3542dcb482dca3ad2ca8d51994d4c3032a9f91251cb70b4b2a3549a9860a55b40a565cb394769426d955a4cd37c16d1e42dd6933252851c1e42dcb18332243e84d8f2c3bae51ca55a59504a4a55342942de598f230e46c1ac8d947694294a3963654895a4d503c852b323a5634d4c7)
(k 9 15 0x14d2bc6258d14731c67867846d4d31da52540c32b4678c71b46240ba1b457a8e988c719e42b0a27e0a352c52cafa7e27e14631d4b22454b0a01dc67abec2963664891d252818b66454b0aaf9635ac17b665850c296331c18667aee6aab2c6867c988bb95a59ca396d29451c13647cad0af11f37ce918e52b2a0638876ac15ea596729d5928e17418729d9d15a14b674ecb560a714b6ad9d1e415e37dab3a4a5614147294e318604396728e619126f827c61912638674c68c330a655591855ac18e5dc8351ccf355693342941e45654710e27e5341062b98d5a4b73541322b48709951c5a41775a4c6ab243821c52ad2a395e13f2c6534991690b4b1226559043ad2294c38c2a96a395e538c295929a1062bc62456abeb480f6bbabe06f5a4a387f2bd3f2dccb0b995f5ec534b68b9b6263410acb95f2daaca7e31a694ca96714eb185ccbba9a0c5a9a5bbae0b714a3558d30ab5830a5b4bbae657a8e06e5ab614ca98d354234cab12acad2679ca18d58c654294c713531667ade18d19e9aaee31a59d3f0b199e19e16f33ce532abb8196369ca9fada1890c716e6255f29431c62ca794ac696d10a0c72cc2e82ceec95a31c2ce5db1252b2a10e0af21c1972dac4abe5b8a732c0b7634ad10a195564b594716d32a5bb12679cab485ccc72ee1ab1bf62461ace65cb5ad21772ce65d9b4fc0df15e33ca5634c18728c39be27427433e9a99707732e529bec6832c6394a16e2b4cf6956f0c699f32c67a7e15e31c618658c716e30cdf0cb1860cb2945b8c337c63a52b4abe19e31c624624c7b56b4a9e14e0ad65cb997716929ccb17730d4b61509)))
(br 132
(k 9 13 0xbd2743346790a0ed2b251c5e814e59d3f32c2dceb2756f0659de37c37ca3ad216e51cb30bb9da2be2be58db732e5dcb714b312a399e8d9ca0b72d615a5658d0d8a8e2dd6d33c362c28614b4a0e21cad0ad6342dcb5ada6583a8a50c297721c5b9061b4644b985acad61507028ca9166bb85b9d6167614c68da2de5dcb197341cc302e6b3b0ad88362b6952664c290a1672d6c283948f20cad33ced5142de3346397a52419a3889925418e4a4a56545bca88cf04aade2dea8b4a0c75a44a45ac5b841d6b14a63adeaf863863ace18e2b46198b5bd512f40c746ca5335850294759961d6768a516e564b19060b73168385690eaf99e0b73ac2b22b2614b732d072756f0cb0c59632dc5a4bda8e67a3672a7a1662a28384f462cb69632b430c5698d3b4cf18d05b95a598654ad05692261a0e4eade14a2b28398e0cf5b40cb18633d6f544b185ddc1322b695a0ad2cc5acb9a0e18b5dc839862ec1765ccc290a1065b4ad33ced51535)
(br 141
(k 9 15 0x2a216e19b306b498e16617727e3796e30c2ccc7354fd0f623cb18b31065b8bb03e59b1696cd5f2c6524cb06f0f629257cb196e0a51221fc8732cef0a39aa0a48a52725690e658b737c5bc5a4bd97751c5257329e58c5dcac8c69da51d4b16b0cd9662ec3daee07d1ecb757ccf3956d09f05d9de37ca51861da3f4b485a4df294870619aa3942bc7787299e528728fd3b5770524d9252d283b8b69830deb49fa10e26c33cb3354c703c8d91631864a9fa06f5b4306b6ae61c760c2e6c6865b066ad7718362d5f15f0d2abe1af6c4c69a5644c5b06b19ca0c89b16cd870e319ebb8c3862c57b062ee67ad2b98136c18c6a3e15e718c36cd5f0e306790ac1ac66a96ea685645e8b7a9266858cc73f416633c3167ead2b58c59315bc534b486c9696bcc3ac64a8564cd2a2c28b1858d9329a6c8b998b18b05bae6c6a92b48b596317a615510a5063a925c56929a7e9aa26258c1ec1bcb71767b8378cb16e6f8a386256b2f65bd9b1492b216eb4ae6679ca9e8264b716616e51ccb19930a2dcb59472b26785997718608353c5e494ada5cc2e2639792eeb194a0f766cb98cb8bb2ee41ad61995ccb58b998531c33ad598d1855e461aeeac8a78bc9855ac5ecbbab26745dcc29b15b547334122578b315a30a3e49d06795e30c598614911ca5685993f0b73e49d63429eb885e4a558c5c4bc9850af16631c835ac5dcb997906795e2cc61b0aac99a14a3365984296e19b1bca5b6e129272c28f92bc52d8b05c9691ca5285b96b2cc274f920d6d0af31a674c28c716e18e2d25ccb196ed982bc870de1633063796e30d8f534d50830de0b4af25b46f2dc618b897306f5a41bcc1ada2d235e5dcc1ac65b866d6d18313652a8e0de20ccd96d2e6b598e7e852d6d2e60b997621c659de30c1523956d2c6564cf5dc2da5ac619be33d4704299e17333c57106564b73b545)
(br 143
(k 9 13 0x52c37d390df19ec58a39852a216e36457a726a8b485c8d516ee298f1dab79ca0ad1b218e275855443e4678618cf17719e5c8c298ed39290c70c29512bc7299e19e7cb169c9ea2da12929472ad21ea18559c63c5bada6aa722be59c59c18e528b715eb69aa2ce18e5a4a51690c32d2b396ec5aa2a68c686358b41cbb8c3ada2f6614b697356413ac295f0bd56433c33da75b54f0bd02b4cf063b1683abe326b5b1aa8a6a1d61d65a5590b71da1da1da658cd4c42b26583d8732dc639b2b3815eb39693345a56d51c53c5a45dd590669ee544b6adecd8b616729a5b8b793a534b69ea332769860a6ace29ab48b399b5b4e50e53b4cb00df6ccb318530d67534d51bc564564b4b365dc3b46682f26595a335515bc3343d5710a71ee51d6d53c185294cd0bd9ab32c5c9da19e18cb68c296d3b5470658e51527684e872ada6a8438cf334ad59c830316539473947bada30ab78d694d0a70f729460cc7a8e66ad218d5e41eec2af630ab4ab2a58578cc8e5734b6863ca399a30a31cb48f75b54b0c295e16e39466b5a0c319ec29dab38b696931a2cee78c58ed0af30c2dcc72d2d5a9a06a969332c299a3b5595cd45)
(k 9 12 0x18e30d390b19672de2c62c660cb7b125ccb70b1b0eb598e058ca72dd4d30cfd0ad0d59867e8619da33a1ab674c318e0c316e4e8c7354274549dac2831c5ccc33f430c679dab18618b71961da30ccf19102ddad6457358d4d06ad732de5b8bc8cc9ad5ccc30af18e2b47e9aab4a8a0b716331c18ec58a565458cb485ccb71669f9aa7e82dc5e8c318e7e86c8bd18633d510e319e31c3e4830c71b433c33d3f2ee2c67cb169c9ea29ccd2722a2639291632a2624b492a2725a4b198ec58e30b1b164a5692a25299aca863828ccf1862c65e4b998e9c858ca898e7e9ea0718955a438cfd27252808533d731869c96e6aa9a05bae60df57ca3b0e6a861c838cd634152d486a8a5364fd041d8b6956958c29461cd915a1c6af833a3f4f52d2c5ad6a8a7a13a2b42be62cd563433a4eb321991b252862cc74c4bb86646c94a17331d77061cb98ee63a62bc9fa15a2e4638638df17618e5984194715a67b2606bcc762d6b41d51018e1faccaee33d7958c31ab5aa2033d8d5ad8b04eb3ab996d565394d513)))))))
(br 165
(br 90
(br 142
(br 154
(k 8 13 0xc30ab1aa678638679871be7c87c83e457956678c741d81031d992a4336c699916315627471b626ca62b6833a6c8c766408529ccf424033cad76591264848d9605650bbaae332af9730718c734aafb021ee6641aa675c9177665090f920ec0ada1d641c0d929c568e318c4248f33d6552441c6c441c53b465fd6f0cf2e4664a48b931c20e55ccf22c33a605990459faa48b90558d53dcd90644c199e30cab1aa84baa0569067b85c85388f17262b7a19e30c63a6204794e2cccf18631d1508719131ceb08f2dacf98b3062e4cf1d631d076fc20e454a91815241a758c7b99e30cd928429c33cc738d71)
(k 9 15 0x4f9d629c2c6598624b09652cd5715e29cdf186306624524a2820d4f306b4942594594b69690b30fe23cc36fc306b4965334c7062cdf69438c6f8204873ad65030d4f172c6810e61a3638da51730e3236a786fb3a0c320471b4ab4a62129302b2862875a123e4c56c45687c8eb734c8ae20df65c5381ec7c9be354f75a5450758a71f2c39570df1c61667c9153dd6163c22c2ae16633c9fabec684c4c319e31d6d52430c718c7594292b2a8a1c628c31c58ca733c31c2ca66b0283ac27680ca19a31d992a41e429c8f365a533a1be29e66465cdf69465c63b1ab48715810b1a0e132638688a761d152d21817546696963430e604a90cf18634661d8118e16666b32b2ac21221a51be329520759315bc6a9be34a634b298e7e861cbbacacc860cb2b2e31c5954f5a5494442e60fa62591191312e6831c644b9b4a6fa6231e5cc19ecc8674c3102e0a123226fa8ab4833c33cccade38da516f0cf66463a2a0b930c639fa16f37c71ad2b68cc85a468ae65dd91594664c08cc9816cc32284863d1f16611561cb9b66cc884981625650a930208b15e678c31d68485a58f0cf1d6755831093445a5816cc16975468a1218723c68a2ac4b3a0c53e4c499902ac4799e83a12045b62624a90678c7186478b966433c5c9a23e5150df0ccb1266d095a56d58547))
(br 154
(k 9 16 0x41c08f13a3d8ab314b314730c16d5144e95e04790e28e5dcaf5143956f30ceb047ae208f5bc558be2f2604a11632bed6814e32ebc98a2cc61456483285453b42b4508b315f0eb16658da7059b7aac91e15a2f230658cbc8ba2b4a70b31422b5911c13325e4c8aeea28cf8af0ac8e2de85e456a0e5dc5e4de9771792c65dc598fa2b599754ab03e9166aada67833c6050718eaf819e50aeeb18ce84c46794ec6831d9d60439a674c73f57105dd5f63431d7152460441c2e4eb2b47eaca8885e58b054ae22bebca9e2f2ac818e2cd7f0d516667ab2594f705dd7933d631910362b798a30c638de28cb9af22f2ac842571061ac631d796749d0479794247c85198631c2a46c979023ca12a4f715e32214e645450ccbaa55a126782eea296f1c6678c320e285791c629c5fcc718654832e5197f30c6445e54505399722cab33d091712f26cb3a18e18e30d7f0578c72144e8c399923cb9057af221258cbc90a0fa14e8496323ccf0cf18615630d8b0538af33d9928d390ab93a51c458af08728e41c5797231c2cc618c75fc1ee58ca11c62cc2c6598b911e3681975e4839471e5991ee58c848fa679aab684257106394a0a71eec596f65d7904e8c214e51ab25e85e4c73f515)
(br 138
(br 156
(k 8 12 0x18d33c61cbb8ceb06e093f5b5ad05c8c71991f2fa8df8f9234d6adac482cc8b0fa1072ae678c314e31dbf5942f220e29c63adad6838d9d0c75b4b4b1233a31c66433c63b82c585eaf20e0af2678c75b56529404795e61865cc33bc8714ec78b4819e2bc63b166657963415e33c538c762c3f577595110c70c71c629d85063b0a0e314ec297ad688482acc58af19953ccf29c31262ccf1893166190e23663ada1ab2bc2fe614bb9ad31d1b0a711b31da363559)
(k 9 15 0x7b97733c5dcaf028466aeeb4b5a2da1aa584b499ab2835a66ad216933a66aca31ab896d294274332b28a70af14e1025ccf75a43565a4f714eb08c28a531a5e468ae266b1e165068ac2b899a06648b645651a53461834247cb621b26aae25a56d51c614584c487b8a7142c297a0cbae6d29613320f76ac35597614cd0478204cf29dbb03dc4923cb30a71465fc146598c51a733e18b2cd991656948f33d61055ccf2ccd55b418ec283556f2c61aa585a531218b354b0b0a5e82f6e6b325c4d68e68c5b82665650c5ac20f718ec5850a3e6a86388f3a5853342ac4587b58ccf0e365c3348d98e236ab81ed7f19e11a08358ccf24419eb18cd664f763457cab94311b18e6298b1893926e4d28679b9336c5943584186a38c59ee0419426798e6aadad18668694cd332bb8d2831c8f32e1a5355ad2f45a4c786a961694cc99ac28539570b12bc65cbf96118b106584ef3dc30c5a4b8a3e17731c8346d8d0285a517721db909d34ac887b8876645ecd397f5856d53c2c2614bd18b32e31607bb9a848915858528a668b79610d51d22446c99a356316cb81c6bb94e3dd3f1f58d0d199b704364f935a2de2e2ab8bf87799e7b8c73556d5e55918d0528c50619521c130ad39992e5475b45eb120599ee29c5799a2de514c505790e618b68ce8ce9895b5a351c5e4c38c717918ecea220cf18e19e31ce3074bca66b1a2c66645bc33d1b332bc8c72d2ce8c4ada52ae20cc94f3a4bc99a2e20ab2c4af18b2fe5dd1b1693327b84c8d95e466433da718e37aab8f768d8d08d9a73160c32759968d6d56531))
(br 162
(k 9 15 0x19b2b430c768af5b4b28294ac85b4a13b4cf5dc19e6683067194a33cb4962076aee5fd59179306b696966cc71772ca22c5985c53118d2c2334f90668d11ec4f8872cd8f1630b28d13357903593a39a614cd5c4b48b2862d712d2e2ada528674599063445dc678bc977614cd17914a3e45fd77275593dc5e418a3d8872cc1712ca5293e7785887b14a076966bbb36638c31711a214a2ca76ada67aae09b37c1b35e4b297163c2ac61afe0af1bc558c35dcb30334af38c60cdf18e528b09911a22fe2e25a48d08f15ec8865db119718a345795dd6d33d4705a45990e51cc302648710a51c66ca73b4cf087186bc98132e418768f617155c5e5473ac5b4c79714c42b4b6ad21865a42daa39590ab98321ca38a73b4cf22deb16d08d29c639da10e40aca5c43b5590f718b3026f8c795a5b56918d0b695730c678c73b463cb68a55c53101ca4799e5c55715e0b6af657a8e13a639d6df87582cd8f2b42b2bf8e519ec681aa665475c56d0439592ae618a7147099564b199e769421521e426ce91810c795a215694a43acc2969037cb3186b48eb63dad0529475a475aca0b1b4616315e539975e4cf0df1d268c184c0af258ca50578c29ee6fad233275ab266a3e18b2f22e2644bc8cd302528cc8e511676aca0bdaca5c4cf51d070ed0ac96d234214ed6f429c7b85995a5b569076aca83856816629d5933ced1832e20eb5c4b4a8eb6851cc30b318a28eb6828c4c985306598bf98530629cc53b4cf22deb0c88c8ab258c56b3a5b42cc5684285f15a62ca73b429ca38479ee07b90e598cf2b4b6ad210e16f2fe57a8e758b88a38b9859b165b48d0b799e76aca83b7e2da1861ad5dc372bb9296142eedc99b5e47655933ced28509)
(k 8 13 0x62c63863942b891b1634e40284a531c53af218e6fad214aa4a5208f1aab7819e28dc92044e9da1fa0e52e4cc9da56414a30d8918d56405cae25298e7e81ca4397233262463ab276a3698814acb9ca0b90b95dccf3b438c19e38d773b4c7031d071072d261ca56b431c33c26cc741ced0614b4b5a52833c72a0e4c4ed60c0c319e31d853d46aab28f8bb9890ab1aaac846c5399e76a129cada18e19e5a58b2b2cb82accf29c8397739437c639fa17756419ab08c33b5090ab8a733c6bc5396d4fc31ceb0ed41c42446ced1fa2da1073958b1790af30ec597246dbf17c14e5e8295b30a75656d1fa31c750b68f51aa31662cbc961264b92367699e16921cc322c71a7227210e31e19e88b5a2f461c5e86798722c30c62c529590538fa8899e3adbf634e519a18b2ee4086f94a15714e6f8c7444fd4a565)))))
(br 80
(br 118
(k 9 13 0xe91472de55ccb3344a4a28b93ac21c2de9a94d0c897958c1ca4c94d5654532d070988a2a9a61810e72a625245454d26a2748d1465347288714d51c83a8a659de05153128ca689a9492a226a292a2a6228a2754d3f4c30a4a3a718a282054518684817f5bd3510a84821ad094929a61a8a4e8628565851632dacc949514cd13126a524a294d0a6a8a4c50d394cb29c46c236b694d28a30a5149f2cc2125149b09b27c28c4daae05153153c9f94d1eca731428c7287b13e16653c5704c4a6ac653c7b29c3943ac9f51c26a5150913f29a7289a9621ca5c90e658b791f0a28a34c4514eb21c4c4514c294d1095646d51cc337c38c6151b094a9a47423a8db0a2366299a09a902b792942417717719955d6d4c51b3941976b4c89797142eec8b628494d033465ca96c4a6aee51d1b5b4535630b697951c30264494830ca319abca3630a5b5095dc2f26151b535570146294b34244287926458c7282eec28da3951b53559514cf)
(br 132
(k 9 13 0x538539961772de65c8556432eaca7251c65c30c6fab28685b5ad16f3162de62d8f16f2d2c296d54435ac5811a5599e27461b3218619a2f4cc9562ae2f51b0af14e30d0d615594541963ac6798a61431ece85bd9d454314a3881695510629856854947435a4686159d16d6b42eec2ab24e8b68c78ce8ad685690cead21ad2bd7730aaca1a34232e12a15e56a8eb4a3a0acb5a5b49d041cad6b46856d3945a4bb82bd6929c5a4bb8b494ed085bc2cd692ee4385296929d5943458c15e32e8395a29d69474cb16d02944095a1475a48d67429c0ad5a4a55ddad169322ac9ca474cf0d29632f2bb82ee56ad20babc94a0186cbb3a538f75a4bcb1e3363ac72b3a10d6c4ceb4233ab99795a43956d51c1076b40dae08b9b726946f8f720ee086f9ca255692359d05386f94acea1aac98aa28294565451be6285196d0a395728c51caf04e91e11ebf8a290d28ca745451c2bd7f2ccc316f052852b42598ac8bc9592da618b6ae68a84e8364e55bc578e518a4e91d51486aee53827545042a2a2cca3048ade514e521c2b2b78b996f33a5e54541ccb067cb196d2b48e8c323c2bc5bc3e9ca2be5b45e4c08a31995b5772b4091644ad474ab058cabb0a5685e57728e1465386459d272728644bcb0656ada5654533d35)
(br 167
(br 154
(k 8 13 0x638c33f4d683329caeeb683c85b5490c72eeb8b1a0c35c4fd02a41e4569b267ae2645450b8b1a4c4c8aa28e8af831d7b5ecd29995dcbcab21592f228c54b0a5e97106cae28e82e2c598630e30aa898e7e80faafaf218ab8828c7b8e51f55963418ecc8c31830b229c664d3aee9c8a28cc991275b10c714322c618678f718e30c7d0c30fa3644eaf26aada8a84544c4bb94e6183f4b90c6ae25653137c5b428a635311990a3356d28d94557109d1b26055931d0d)
(k 9 16 0x18f18a6241fac786689d18a88ae22e2625491631155c4312c59970a763d6954418ab88e52b218f3141eac7ae234a3545a5a15241aa31d6919ea8a3a1796b41b24c9c51fab8863c14abb8cb8f763d1b5a53905c58b19a434af1692f60af18e7aaeecc838c67b5a2f20fac5830dad5dcbf98e55d1b0558cf15e6a8993941792ee5eccf08331db30f61792e2c587158b5dcbd9567bab28ab1a35a1c91be7e83f51b21ab481fab1b5aa8a620c34553911d1ad08a8e521ab49511fa98817ab4b5a3f53963c6f11b14e434a50cd2d217b13a5dc1464eb2e9c8d507288b3545a53905dde12a2e29390910c331cd5275ad1462bc489aa38c3dd1b17266418e8d8e52f58d0f72ae2ac10e47cd530c5399a0af63c4e84e98e18e71a1a8aab2c28bd8ccb2e5e465c618af0f717721c4ebce19edd8cb97713a2ee3eb4a5e4d502f6ac9713547ea2a1872b260d152d288aa206ab426c9511fa1a12d25dce505298e30cfd445490a51855643e4312529592ee72a36197386665ad17b31a2fe5dd1b17f31ad38bbb32aca2a14a1692eecb98314e728cb9992f261cc1869d97306bba2a88a72b68b68618c19a731c31cf70c355d7111d1ca2b486981061ae2376b4b5abb82925a4c6b5a475770b6846d6d23a33486ad2bb8558a719e30c638539771ee335cf0cd32d7168481039549272644bcada2d25b45b51b0c098e86aee2da17f2ee8db9a43429cab8668ad3ddd70d50850f22ae5dccd46c26515169435a15c4a50f70d58d991d0cb19a6f8c365c870d5b5a4744759729c6b48e9eeb48295ab0cd6640a56acaf14ebb85c8cd23a7bae221a4755763d45))
(br 111
(k 9 15 0x1aa31c31d31052ad2948c59a718930ad98275855646141a15bc5cb1272a62b68314538539561fa35658d3933cf518a5a4c762c31cd50e6b3e3f58530261d632ae18ab4a52a687b8272b69795345a4b88d958cab979535a12042d2d6869cb4b9ad087eae20873ae63957534a51970cd2c67bb1e30a58c6149d0b498e55d4d055af65bcb996917b2de5ccc0969734bc99aac8366a697b1795b4b495e0c2ad25b4cd6640b96856d1a15a4e551d45052b0a4fc729310910c59851accf2526a8369ab3d46298e51d4d0ad0c0979294b4ada1292f2a6866b422d25c4bc8cd1a75b4a5067b0a5e4c58bcae6ac98e2e218a18acead20b497960ca55b45cc14a2cd852d2c7979564f705caf25a41697345a5b12f2b6b06a3a8a8d9350bcac613931cb48b49aa2ae18965cb79575a418a2bc52ade18a4e8668a399655a62728634989ca9aada888b786a851cfd6156903c98169435628cc73f4354628a506a8c55b5472aeb48b482daa3ad2658c087b314e55340b7ab25c4d92d2c694d1691695b428d4d6942d2ac85eda118a3325a451ccb32e315595b4a69ca0cc946362b499a14731c619fa199564b49cac2a621ab6041d22e563302b88ac8b6a9a0cc8f2b89592da989b29a8639470a765c2e2d89590e5066997565cd295850c2863b422f6a3ab2a6865d992de2bc728c29632da5ca6215958c8d8578c7852b425648765c5b4295912e614a2b2cbb9a16d60ccc98532265db151d695150d)
(br 188
(k 9 14 0x2949a8c74540cb16633cd9514ad02bd453542be9c8628c70d955d4546c1512bccf18ac5a0e0ac99e578c55dcab862cac8d96b412c2cccf294c74554d02cc3f8c29452aca5098aa28a82cc52b4251d1b151444c73f428aa381bd3114d17f5154731c28e204d518a1c529a668d5514cf0c28c73f419e6a87e8d93d54d0d09592ae438a699a355591fa63819ea69aa2b2668fd51d4547c9a82ee9c9514d51106694d33cc788f8cf55c2e4518cb95e19a534cf0a6ab208a2545ea220fd62d356a43167789906b2bd8f21c13a2a27eb523643f44c9a901b48f46c359b2a689a91b2a23e98e8a98611519a534ef1fa16d2b2a2935196334ef1861462de6699e2bd151facb8618335450c6ab28a8668c5534cf062a9a14629a678c351433c61a2a77aae0cd1660af3346299e29a0cf564cd47d4526a3f5470598b90685592e25b4cd33d4526a15e2cc2b2354cd1352b2b699e8a9ee1fa0b199a678cb5140ac99a5354532c32cef0635591594c4565453342e6578a886a88f6ad8b534cf4550722c0a395914a214356ac969535453342ac61451d4530cfd0c70c59455357f172151534b699e7aa3e0fd2da545354442e2988b1a6a2aea686b4b89513344e8444d0aee13a9aadacc8674c6ae25b46355916d2b258d5105eab25dc7e83e86193ab683f57758d355bc31a3345eab25445b47ea6a31a61418a33461a22b6ae219e1872ae6193a156718478a531d4d62c5c44d466cc7b3a2e49d1c53342ee63ce795e17731eb4b56a68b181758f26a618c73f545454a7)
(br 195
(k 9 13 0xa691d22a3545b4b890221c0d93141d6d3a3ab6a8e222454115444911464383328a9815b430a5b56f29aa8a8e578af9490aba9a44423eab85b5391d62e4874558b1574a4ef0b18889355b413623d35222b785e29a21a2e28ab420c0a9a166534fd434544c196f4553506aada5442deb6a2a888d61ea2e28aa3e1355b45b54d047488b4eb68479855bd5151cc71912fe1114558d05c9fac28529810989151b2619fa9a85dd1d52411e618cb21a38c518e50315a172c6193518b0619b286861a52468e558d4d11d26a4548888a8625a505598e30c8ab3a8eade5ec13541d1d29a6148aae2a88454b91ca0fd4c48a90d2925286c47ea2a614186d390d5343f4cc82e4dca3a8a8e54c54706c53114a534d92722e24e41392accb3945ca2a9a89c89c8659ca988628c3063b32989512728aa22b694e1b261431a6c9994541a51e4c098e21a6c8c6a2a9a8638c3072b1a9a8c08d94754904d57f31c518d2863b4a628d547418e5c5a5434695353648a8e50c71c6302c591b4e54d08ab1626a8e88a841c7591567431c62b4a8eade2224d4c08889354755f18526a4546948a9354756354499)
(k 9 15 0x3168a8c197731208d8af60d154456d05c475bb20a399e6aad28e8f530a2e26445a4c297116930a5c58f62c32e888549852e2665475b5155446b43f486b0a11b69451ccbb0a8e83150d1fa1a115e18e2bd115dc664578fd51d155b4474c486145bd1d29d8f0cea3aa3aa2988638a70c598331a9c83166aa2a2ee62d1b21ab4835633cc73d58908a98e55da120410d58cb494e55d8f15117111d5a4c29aa2da614b897746c17727d6930a86a8ea68c08b89576649c85b47eaeeb48c1969169534332b68c19775a462cabae2d09020d598132e57aee1691694357732e5381724e94eabb1e19955c6e42fed0b32b68e090d30a29a3668e84491d33d9f2e65bc8b08eb82579976ac685990b90d518a3f49f46d6951d450c298e55c2fe6397758c33c62d1557c1aacc858ccc98e1b26657711551c6b13eb68614bfae21b2b68989855456f4d433258c7b0ac94d454cf0a28f518d2da5c51558de70bdab258dcf1451632a25b51519e6156f14530a28a758b6a6215906c98a4d47e9455b5310888995651529d9707e9451971fa8a8474a3316a694e28a4d5990fd22a53428a454a691e67a36ab828a6c8ef14e2bd711ab15eb986a90d28ab686c8274a73f45786656d5145bcccaa2988ab8a29993bc5c4ac95e29a3225c49d15e5445659929d15029ccd0ce99aaca8a4d48e8ac85ccbdab2a2929236a684542a5452bc29a47a361ea19a2bc534a3455515b4cf51c2a27a9592da272a280e2668d55141632e26a8f5544a2a3a678a29d619e0538cf58caba8ad08274bf8d50a29aa334cf47c13aa2a1aac8d591b2a2a3a9a05c5515346b15f2e20b6aa246c495644c8a88bd97f5654d6b42be5c5513f40b91b2989395b4af83324e91b124274b15642dac184e46aadaac88e98b5c4afaa22e25ec2b2a891b5b54d23d1531da3)))))))
(br 180
(br 132
(k 8 12 0x870c4b2e53852a9220e29d6d1972ee14ec2947434314528a72da18a20e6a95a43414e6b463c6f8b3684ad0ad0a732c61a1a1a12e6a3947345471ee628c32b4b690d22dd50b30a315e628539070c5166a39ca618b320e33ccb9be41c679aa20e51c5298a568394688d551d6d02bd4714e61a1adfa8a21a02f4d565cc5b9a66866b0a0bb99e2bdbb1bb6256d0a71462bd9728e3dcbd147334b6aa2068b42b690d515150838a732c6f8c30cd20423c458538a315e618cf060cc351419d5bccbb225cc43583354df51d1d)
(br 188
(k 8 11 0x17746c94822d1b02cca39168d9aa0688cbb1e408c7ae6704f72946654747ccd51458ca89070c746c17a52863aca889fa2ee63c51d850c08a765c6381866695e31d77594316b2a9a2da69463ca3b0a98832e438a763c638658af51c30c6295e37d4718e29d4d0a519a578df51cbb8b194e31da15150d07ea8a1eea6865c68a8a1eea69020af05e9de2bd9721c538244d531653c812625dc5399a7bb1e0fa534668d52e45e94d1972bc8714f31c19a2f46358f2caa79ee03899acc8c72a25347b94e528b195144515)
(k 9 13 0xe50869c6578454a299a53b2e29a5b45b457a2a434a2829d6311f2bccd2a26383163954d3328a8cc98b2ca4551141c05ed0d39466a9aac82fe5ed0d534a8ada0a695e618ef18ea2a8e05b4af4554d0cd18e14e31c6f51421c53b1e21a06695e3065ecc4adaa6a2a1aa2daa686696d1aacc91b515470b69654e51105156d6fc4586399a0868cd15e43b2e2a253b1e0a896529d970d51893068a96531d112ca614cd1974546fc66a8a12a29a669450c516645b7a23caf32e31d8f3525b4cbb8623a678c76bc22a57b8ec1a361310cd1aaa295e376354364669668eb321834755151cc36c431672819a2e45f62d0d23a7290d19a514434a51451fa1293350d63c0cd1cace8d54355905959d3948e9310cb12926266a1a8890e0d518314e868fd6a414e8e8538ce23a5b4a2b8e30629c14ec598575d633343f48eaa2639a131e65cc2829d8f32eeb83a4a5166b7a8a35433ce523a7b833298a22728d55b4b294d18f3065ec5796d664cd236a281975cc5cdbf514614a299ac7829ccba8ac1866837ea294d2bc728bebda1a33e5cc17c2ca515bf6647b9511aabd8a28d50cb9aa59832e59951382e3b62c1a3aa39be0c591b3328a91d33c15e71862cef2228e90d236544729be0d521a718c319657b2e43862ce50262668c34344451d22acc8869453959729c57c23a539455fc5442f662d15564b29896dc454868678a73357731c0b29a1294cd2daa28bb863577316b89a117b0c68cd6958b32eac83a44799a3158f454334568c50de6251d3dd4f)))
(br 200
(br 168
(k 7 10 0x1632f630a7e8e531653cb1b1e31c5e4614b6a9eac85356d2b2a3a2a0a71eec78cf0bdadaac83456d51d0904559d60cbf8988c09c71b2ceade0b9354425155b427ec3aca8e8de959063986c594f0c59721323e46f4c5972b78678b957d1d1c30c30c35fc67ade15a30d8b42535)
(br 124
(k 4 6 0x13126a564cf1a215e438679ee8a8d9)
(br 113
(k 5 8 0x21a47433cb797751cd11b214e14e68a1aa28689fa15e30e3444586894f2bc870cb0cb364a714f3dd15)
(br 212
(k 7 11 0x14718ed2a1aa68a6a3a14e30c6f830c6fa1a9486354d4c49a9ca0d932c63889172b0870d47534316b2a6a3162bccb8a7564c316d0a314718e54a9a6882ee5ed8d0638f75ed6d564634b8a6209d564b8853ada9aa9e8a82048893529c534b69350afa9a28c26ab8965444c31a26389a96d32e29c444c737cfd05cd6551c31eb2a520599ca33d6d06a9b128d654d509)
(k 9 15 0xa2931364b90a727e147394a2a9a689be1151b25c9de14a4d48888532e2f214a84a0e23a2bc5654f3dc67ca6a8e678a6865d1529a2b4ef166146264a28ad08a9451325c8ad17c394a290916129a564b68bd4548f0a28470f26f8872cd4730c109294cf0a7aca222b681328693a3642646c99e21a4742b2bf93a091424e532d770fd1b211d5b4b296132c1962e47937d8729c08e9965147e93a538c18b694f13526261b2e1ca28d873bc4c41965293165cdf21c11aa296511d4fc7785b4bc95a29c29d770d12bccf17a23a4d433c98a8a1451ea6fb6226258587086a8abc9961353943f8d911d5140ad424e51ea1b28e99e2da5153106cb6261c32c4a88f2bc4246ca3a8a986a38a288a94504ea2a4751f04e94e989961155e44d42c246a3a8499e8382bd471661860fd28a6893129c19714519cb330c68a8e6f9071150a2b2e4c45393520e5c865ca3a2a619de088ac653da704748f1666199f14ea382e4af11a4750733c2b23648a91d2e45b48e8af29e678bd3dc8b75460441c63861c52b0251d6505e5a145429c51d7918e86adaa6822aa7ae20c4a227281b288af231c14e2bc63a2251cc34556d4c41793bc6f9722f24245794f14e6787bb4e5e4848f71071eebd9975b4b796568422acb8f763c63829a688dd97316661ada11535e534c359463a8ea281975b511147434839ca4240992cda129a41c34451c53b9e5ec839ea1076744e869483ae65e4bf97b534d50990a3986a68c7435450c714e0c31b245af2067b165ed8d0d55b54f10d19e0f73556d42515565bf)))))
(br 210
(br 70
(k 9 18 0x1a221253cf720e30c544334534b095132ca71893654d2525141b2b6b7e564187534989b22b28ab522ca252b09593343328e8b29614555130c4348e8fd1b22b25b5bf14523a6695137c20e46d4516d47451472929152869a206aada8a91d0c319e6fd45115545090df04d9be6685998a20e688d78a888f0be2cc470ce61896a382728a9964346284591f07d13929d1521aa78a287e87ea521290d1b0aac99aa2a3e196869be28e28a4383354529c8690734412a0d9674e521ab2843456916a2a12528424cf05c4a49867e8a894532c3f43c8cb19e6f88a90d1fa7280c362c62b0ea687188b45447577364a704e474a2a4754f01fcb3334df11528a849ee139344334334a299e84a0e19614523a4d817c57a9a4fccb14533cdf0b0a521e4a89a21514548691d28a8482c247a2a15a988678af1be2b54d10908f0c5124534988e2668c197f13122a248ad544470790a894532c9d1225385393122a22a514cf19cc351c8108a8af30c6f83bcc31a237d87061a6218662d1527e1652b29f8564c34c45cd1565c23a62d3f06c8cd5b5311392a25851561ca71652da0364e530d6d4c42c2564c3455470cb41d11)
(br 50
(k 8 14 0x1452941be5348394a564cd18a29a2b4628af30c3443f44920e1a26698e1635145c54d063a8a535c504358528a5349f94e28a7bb1e2a29893f20e424a891d29ab685154d585470a8a6216329c63a1a41c09d2948399630d094d57f0534cd514848a6a2a1293343542eea2acab68c49295341b242454ada302624bbaca8ea8e06aada8a9450d15346c8a28d529a66ab218d45426454a3a9a99e0434a71eeb187bac2a68a696d51c53c51c3554f45417ab6a12ac8c69814d4e511d062a3a6385950d1514753f07e8d69cab686187e98e9a8335712da8ea621865e4688314c31a266862a3a0492f233453d5131c30d4777c1de32c629863982e2988bc895564cd0b298631cfd0cd474a74541965388b05388b4557908aada474d141d11)
(br 60
(k 9 16 0xc70c71f4fd10a2945348698a18a21414d4c45352937c8494a0c35148aab2668086a6a4e8a532c274c321c628274528b690d65c30c8f2bc0c353443a2a77a8e28a584274a6996838a688e8ef20ed495131ca304d48694d2725349490d67ca7af621a6c94e658534cd098a1a659be16151c2b24c56d252534c53bc51c51cef03393126a4e84c9223647e94e619ca06a93aa294d0c73f431d1d14d23a40813aa2871a1a3f46694e3dd8f098ada0b68a7684b8af20e319abba9ea295108692929d4d2940b3514a6ac20839aa294425a129aa291d08e9865e5315b40d55b51d54547041d9d21a658c19472a26388e94d30d355fc08b564a3a2a0244519aa3155928e8a8fa062d451caac94734414e409351151caa3986a6814e94a9a0b2ac22946aab2535150a729e14e61a8a66835462ada302b2935474cf0989fa2627287e90d5940a74c59d04398634419a5294eb6a2a15167431cfd21a9a8335712ca2da6755147511)
(k 9 14 0x1453dc21430aa294d294df33462831448a8e6189c8fd159252669a20bb99630c6f88a8c33bc8706685f30c718534d118623a659be062a128a9dea38a789a88e1512748d9de6388484e51516118a8499631d0728c29c354a285f11638da114d2a21eeb08cd1fa5354523a28a1b26698ad090212953428a7b88694ebc8bba9e14e31d4d2da9c8cd3448494a2a223a186a6ada28ab0a8e17753c29d7904349d20e65a129aafe0a31228a8294294488fa8a8f55b428ea29352b415a6f94f0a52ee29c94af214e8a99a08554429e569094d51d33c14d37c8728e3dc0578a730d471eed183645398610e29ccb61c0a75656116d4e54f45434507051d2937d0d0cd02f5072eeac9475b42744a8a516d544315594540fa658bd4d414eb2a1a849ca09d14713120ec394f3947eada4349a88e872a6215951c5389d4542c28a8638989b253b0e0b296d31c53a2aa78434a512a6fb9a04595a3f53517a334b681166ca6a4fc98a1a18619a274a7455791390519ca3f466aca47416d2944a89d4e51534511))))
(br 220
(k 9 16 0x514a32a262841c8b2a26a89a8cf2f22e5592220f92445ca6a6a884961272444e51353d46d0849aa2224c4e50519aa0a74d4e54547d014e6791619e10e8f98653d4516d30a17b61435453979222b6ab21115ed510c795914ebc94f5151533419a394a71be38c59451498985334a893531cfd0a299a34418a214a732c61436466a626f86694531d0d1612ca51430a314c39515844547aada17b5456551c28ac0829cc51816a471ae218636431565302a8a6a16d454332b69814d5114741fa989390f72ee19a1ee1867eae2b1961514a887289caca45462cc1818a4594e41dbf1f229e37ccd514584a8b1e40841d651070a88cd29cc368c21a334a71451ca7b9be08714e17b634b69ee8aa9e2da4345b51504558b22d454255908e9591fac288e8585151ea2b44299d1caa886c88a8e530d315b417b30aaca2a10a2de61d612ee8eaca22a4c4458b096d1736fc66b6211f19a679be19d5cc6788b4254551c1874546fb1a033587395311aa1ca8386694f05c8a721c599868aada8891a2e221a4e47eb0a54458c19a314f72eeb89611f2a2830a849ca083af266a8a0d9234bc8bc8bc9aa1ee31ce933453c30a634cb98a9c97910918621cbc8d918e6aada8a80e565c872bc234634e529c63a1aac88a8e51fa159454a89775945e45e486ab208b06798637c5399ae7ac2a281611fa61a2a41cbc88f8c52125e4cf514a883150d1ca08f30d154c422a9890913118aa8a3ab6a8e1592728a821ce50618df3953114f2c61a22e4871515e5155b5110634a71ee6c94518d3946395116d06a8ad5b5090315452126048b3520f718ed79315451d33c0c5424cf17a3f411684baa2125e55141c39463829c174c522c19e31da72f2d48e35b422cb88e32a28e90d0c73f5150b6951474f94d465)
(br 230
(br 60
(k 9 14 0x84ac25447a8af8d6aa218b71444451a3ab0a2a5644c4948a89470c3084af666ab28a865871a5231c5653143428e5ed61475851a90d4a72728d92a2030d7b30aaca2a6686592930231d0d0bd98530e848c095151c948d92228eaca06148d0bba9e6a979179445594543428a8455475451d1851ca0c32f288a2a9888388aaca04eb0a8f84449d1072ee51a2aaca72b683d452886947395810b31a128e618bc97130a639fa1aa61462d651850518e5705652f6c78cf8c51aa5ed594e459451c0e529cd92f6c3ac256420ecf987052883ab2cfb5222d794540b2b528e91551c6145fcc597b3d48aab2a8a9a171336534665c55e4332614c0ae2a78bd8f919a29d7119a3e4639b20b894d33d071ee458b796d3dc8b14d1725385389953c8494a0c31de29d770ef41c7b8c71bda1015eb2b2e438991fa3945f116334274669960a5334688b938ca714d29e18a849eec786690d0f920e0cf334c368c1975fc29ccf38266845a9a18e86af2107314bb8675bf27486a12ac8b296d1612ca5b5d516d33422c33c9899ad18b08b6b3208d674868d529aac9a20459ea2946a8b69653351f0678b322c66a3619a15e718c7435791a108a8e530c678a517c2b2ce9652e25e45e56d22d0951d450cc9ca1160c51aa459622a5091391aa0a9186cc8629794e46a8fa8a86f8c318e7e818629cc3b16bca9a06aadacc86a8c50d51fad48e35c418ab89995451d053853b52658e30c39fa594c743535)
(k 9 15 0x5c4618b35146fc719611eea6829a9c9090e3454a714d10922ab29ee19e28a4544e48a909594a69ee0cf425070d91a917238c851451b23f48a9162da434a68fd1bf5148a93a53b42408668fd1b209d19a2a5452a2688a696507ba3ea28a6945434a89be0f73647c8a95c4a4a8a054ae2a2a625448aa9e14959435ab8a8a8494a14e41c6688384546694e618f768c2727a8c287b9ad1991b252aee8aa9e29a43408b5150d65c36447c5399a7b9be0cf20e5dd451a10815b4a2a2a84ab21de0e53bc6fb0638c30c688df65c4fc395311fa2e6272584a8b0e8a94e0e522a65a0e888cc9891614a429a5b5156a458498929334594b6971544544514b7a6215e332778a74544c4388579ea2a2a699ed18728fd2a2083ac25b599514d11612ca22a3f54d098a3a4555161c2b2665450a8a9a19aa2ac2199514528668e52cd6d0ac9295147e82cd45334a8b0a6f81a1312b09594546a8e55b42b26a51523a5dd651592da183344b697f5842feac96d6fd4542547))
(k 8 14 0x189614614ce90d22aa68c6a8ab18a8ade14d292c696d14919d4e565031ac491558d4d28a10d21253866884b1653cf75958f204434538b298b2e65b4f711f21a14e6190768c5b48683646ecd6b1abba2aa781aa625155b4a2a12ac8c590d16d14ecb8b69ee0cd20eb2841d65514b69a20c290d14ecb8a29ee6f90768c20c5788f90d21c4548a9b24a4cd21a3140b64390d32ca70728cd594a896d3458716d16516547d4516531a18d5656d45486a9e05dd9d39486aca19d59545424a50579863446f81868aada0b69868a8d1166b2b0e2da1875953f0e54c430eb296d454a70cb41d110a68a699e30a6f9095646c45657359418a6c989332352664c495930c514d10a8a3a514df1892a2515095b547))))))))
(br 158
(br 138
(k 9 15 0x2a41c6ab98d5ad890d19832ceda8d1907083902dc9b5362187205ad312c584085b8d56e418d346ab91e15716e409aa41dc10678b74fc355c16b5b30e318e34631cc4863b5ac58d6aceb5a7227e58c5bc719161b15bc9f8a962418b61c61c8b5bc38cc5a7e19d31a1c6c396e18d5bd0758cd908d061b16392cab5674ae20d6ade6256d2c61091bec48ce9891c68eb1606fb16c49632e218d2e2b18ce971312c596eeb831a58db50b738c84b5ad9862cd691d61c6e46757117138c20eb8b16b186459f31684ad6b486f93916931a655ab0cf1be9f867a1205accf4fc84b1a5ecb48df59c38c5bc694355912de11e7a94232a598d989510ec599e27e6faae1632ae5ecd591e3a415ec69c6061902364a131218674ade186157356718c69ea40b165b8c89432ce1d262cb3847aded58c597f0e916623c3a4915bcb38d6985316b495e2de614c889d2ce62c5ec62474b161353a56f6950931d5919105bab23a56f2ae4e41351c7316b5ade344c72ce5786f86396716e4e86944e98e37c3a46c916ca9593165bade6349c86fad2d583128e99508b13917a4ebd26ccb717132a5bc694cabb61957a4b8b1a272364bd5ac2a455d951b962d110754d2adedca6ac38674c68b78d92aeca9892dc6556b05b9572f4b3ab2848b38c388720eb59112b20d796738c8116d3567787189b364b74fd61)
(k 9 14 0x2cac39d633c2e216f695593ac564c892961563054ae20df62d490cf1362cc6fab206b37cc49fa32a1632dcb3ae20b75c4eaab26ca7e0c762c3ac31660cc399d7056359459c62cb3a7eaca720fe3061ad872cc3d861cb330c7713e18643835435494ad27299e0eb18b5a58715915918b594dc98335ab4ac60b491e564c4b6a58431a6c4b4aae61d8b4fcb744c312ab80d95c5633ac0b38ee16f2ce7598b2dcd95c41668885b9b2a4a7ec68c3836662d3f2c6c39a50ad12a6f96e27e0b763463b4ab5ad28e80cf1866c8354d91d266b1ab88d8a5204a4b335ac396330c67858cc5b0e5b863889966186252678c758c72ad6b48c696905bb1a5a4d90c69612dcb49de9f861d6d18358c116478b69da13a5b98633c2c6b2a229ca0e060c9b5840816547b1890e24d96107b2b56f2dc11e439a217660cef059d292dc2c25bc8709489d2ec23d6f2dceb02b5694a4b08b28ed16e9c8509cf0e91425a4b15bd0730c41c16e4784788d322568b68a495916455c5b5d3169674c5b2216e41c41c59204a15bc5a455daf0655a52d2b385588f2dcad1670ab0c4aae5ecb791e5b9a2b08b38b1847b4a31659d652dc11ed68768b7614ad0c4b0a50a52678564b191e59c1c4b196e0b695926a47858c579065b9420712dcac9a26787798b2ce2b20ce98b6fd6f2d247b860c4ab23a8ed0c596756476b0a185564b6a6a389d60a15bcb482856f1c7316b4b8658c316c2965185185694b19da30ab59351c5070615592925a59d0d2ad259d891654e4a531d09))
(br 154
(k 9 15 0x3b8b68ad01ec8118650aee6785b8c71ca18e2b4cf3ac5e43889d2da47b0a56b4a634bc96d1dcc30d289d2da5e47731c72811e5dc409424196d33d0702b44d9b25b8af0bca0e63a86075af26648496d294c29870c585298e61ceb05b5812b25b9f218d33c2e2c68e68678e3634d1bb272438c67b9ace9ad5e435a5b8e359599019e6cb3ab89810c719ebcadebba86b186f86ad87186639631a730e33262c8702b25b4d53bc2da61c8f1366cb325b86f82e5815b42cc4e8df5842f419e37c7773c638c68849b12041becb90718ecf865ccf18eb98fa0cf1be31c6b0df5cc33c5b9b2c0af2b7a868a8164362d39995dd1518718e8f8d58678c3156bb861d150c35dc871a50c38d6bb98ebc86791510e13a63ac20598cf664ab08398633d610cf067b32bb9aa31c674ca86389d6351103165b99e41cab067b5e0fe33cc1a0e18b2dc60cbc9422957731c6aa12a485b4c0a2a3e43e462cb08cc98b5b5152dc604b698d0b698d3168489d454c718d2da3b4ce8b699d68c3825b59931684aeeaca7218b2dc6184f8b93ac37ec096314a191186df9d66385dd6d1da2b4584e517758ccf0c719919130ab2833d8b2eea4b1a8882eecc99e1610ad2a422d4960419d2daccade6c9d60cf604f947418638cb717231c38662cc318e65c5846398b16516d584b92ed8718516d69c382b298119e5658b58d1502741b230c8f13675ade354b71152ee19123c3b9775bcc705691e3141865098e354cf42557)
(br 156
(k 9 16 0x67b32332b09da2123ac58463a0e5a5950c71d61fab4b161da0c73b47e96e38d771bf0cf2dc52831ceb2ee76831cfd31a888584ed42557056b5a31a2f4f5068a227e8073176b096e27cc50eb0e3166bb8b98b38e35ddb32c6679da9f85c83c9da2ae72816eb38b76cccf18668d990cf1862745b8e555cc3aee38a565690cf16e7c82dcdf2ee0b737c2dce34fc19e3b86f8cf21c144c496e728678b3036660c775dc4584590e67a7e76a361d61de33c274b74fc15a7582b4cf4fced42421263826c599dab08778ab4fd075b42d6438b135a0c318ebc9fa2f25845d8b498e35a1ab6b4e2b6a36631cd6af2528639675ad8d07a84e98e34e1426394aca8678b39872ee43861cf52ee59ccc98ed68639675ad6d0b71c630c6389d10963418e30d793f458c4e833c63830da30638e361c84b824083989d1ea5bb2a1a316e705870b7425656cc1f26a8e35ad6d55c071ad6c6b2a1ad2f47e86a82ee62dc133240b2a3f438cbd6357905bb9a161382d9b1a3f5650d6b821771f44783e9b228462b2a18b306ca850b5a624cf0628bb61c59c598bb21c62c71aae1c62ec6796eb582dccf1c117210921c5b97733dad0cf1662dc38c5caceb286f8c599e0be26c3147302e91e7a96e0b30d611a2948f33c8720ecab66b6a7e05088f6fcc718b2dc31c3d4bd36ad6816e7ca366649f819e6654f2d6b395723465cbb87a8b35fc4fcbb82f44797746c8498e12a2f4b762dcd0b711a2f43025e8f96956163434637ec48cf957655c11691696244fc458ca8df46d8d1c93825dda53e436a65cbbb3e236b4b5a05b93a718b31be0b770c459860ee1422cc4090e1ea5dcb733c31a5fde71ea5dc848d290914a5dc7d0f5274c76656d56515)
(br 164
(k 9 15 0x18b46c0b3354df0e2b165dcc744427e41cbf9fa27e1aaac831d9519e18631c2b4cf20eb78584cf4fced424b4ada14a4fc11b6740fa2b4cf18ac69ca29e166bb8c73f51105bb1a5b433c33d6f18e76a12b281da23cb598633d0702f9651365b8cf3ac16130d070b331c34acb85bcc3986838848af1c62ccc75ac0c71246795e0cf41c8b444594ca87c8fbadebc99732abb8654a123e07b204718e2d595e0ae47c5846ab5633c8b16f18e1a531d070bd8c5181316d2ade584eb0ab1aa584b799e8496eb4831ceb0b796e65423ccf0758cf665691663e48b0f934a4e86385dc4596e678604cb85bd6919ece85a48f635c50c319e65d953ad0955c2dc1b318d6ad972dcab8c70c72cc16e5b58d33d6904d96e55c11e3145089b19a5bb1a0d92dc5d8cf5a4f946c0ee5d8b315e2ae41d6b19e09f3345d8598bb0b355c45808f635814a48733ced0df0628b3634654c68655b52eeb2b32668d797917930e3146acbbb2a0cf55da562d694445b465c5e595604b28fd065db37d41117d5796541a35dcc4a8632a3466ad775e565664354629110a11ea38c6289533c5bc1c6898eb6546c93638ca18b794231577136da89518a0e26784d9be3d58b7640c5364993127cb1a0fd312f2833cd5302212624c56b40b24d8ad1b32d66048f181314cd69462cb787f1c60d9284629c56ac65cc58cd9ab5e5775a4b74fd1d)
(k 9 16 0x2d68a8f90df2225ad6909d1360c52dceb0bc99e31c3565e8688688bd6c4c69025b86f8c75ad1550cab81dc2ac34a5e8f63862f4d68cd20c6b4cc93a0cf1063bd8d424c75ec65c35663b2a0d52f5ad0735ab31c3568f90e3163b2d586acc72ee8db4a06d5ab59caf37d8d2dab48c58bd05ade7664354668bd2bc31d096341be1bedfb32424c4ada1c616b6d4c59a30e316ebbb1ab1a8604783e9c6285952dc09b65cb71a30cd98b5e57732ec299a2ce36a3145e8cd2dc6d4604b719f3864eb0ad68624cf0ab37c35415662ccf19f31671af2bb82cc66cbc9a31dc4799e08b11e679deab85d8e312a08f3144d8458bb3bccd0bb5c45e96113e7188b1362ee116c5a3608b156678679c64085ad912f268cc59de3e96ec686cccf1be2ae2dda30c6aaeca86f8b316f3145ac704eaaf21666f99ec481c6d199537e65c6946f8b30b321d8d6cc1b23bd8b0b768cab0694dc9c6ab9675acd55b53f564594594eb1b50b73e42cc294c719e838838a51910b6b32644c69072dc664c894ad9911594acac60568bd58c6f96e0a55e4b69fab483f41422b4cf4243b5075b4156bb8c0b8a08f4246f9076cc58c7e981445650b38c59b32ddc51912d62d62ee65dcd1b1302bc9912dda50b395e2ec2d2568cc969302d98212c8b4a15ac098d2d2e29892dc312679da5ad6d03b95e2ec2ec4787188b12c4d8758f60ee23c8387b0be26c408bd2ac2ce2cec39736643f591143634c09696ccb75951d4fd29))))))))))))
(vacT 112)))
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
(brp 99
(vacF 99)
(brp 95
(vacF 95)
(up
(br 91
(br 117
(br 176
(br 100
(k 8 11 0xb696330e629411871755045c8c08bb03023b96ad1adeab8c386ac2747d09d3ecad6043145eac6a8a6a17a365ad2d2a085b5695345358b59c60d6f18329a5b47916f26e60d633162e5676b5512ae04d99a30e644bd062ac6a69022da2a25e94d274bb03e95a5b5792ce314b69895c44c862c9b1652da2f97a16762cb1a9a9fa4a2a24242be59d5128e2a23354d6b42d2628ad0a8ade5345d54726c7907d1f62a2629761515bc5e484a8e132534bc9671dc3844c98a2be179316315515bca68bc8c5179212cda8e4d8e616f31259c604d68c8aea3155f54455d4907d97966d7530a314bd1c2a384944aaa24854d2751d)
(k 9 15 0x264454ad0929351f44d48e91e5a830c5a8a893a8a9d22c64e44e9511570f9544a3a2a27e5452516730e58d4d0a88fe0b1a9a524a8b0e5d947474c509d08113a929410db97760c5d8534a398a28ebcafe1872ec3f85d94170d6725c0971f4812d4bd0caaea594a6862d510cb5d4b290e57d3d08f18a8e8b49592c6a698618b534306684d6ace3065a4d2ade24c9b11ec5a2218a167535694752516509507f23c62818aac93a23ccb30c2a45c8a68c597a4082ee3f99661a4a46811e40826c7303196361c8f44432c4791a1025ea7a13f4445c4c1a822f52515f29251d1d2d4167445510bd504ac86057d17d5a53d02ec55cb498aafa9251c2ae59c55cb390eca82b56516f3155f17aa8a3a2b259c49430e22c81315692a2a69f6668ac84e8ad4d46693d15902296a9e8668b515a3e5250ad18a9a8c62b218a9a8c1995282929321322ce13aa396332d4d13d04248d1ccad0b3aea26ac595f09aa824697217651c29a4d49909ab16a091a1371f47496a4d97a6c85a45a4c54749e8568c54d43641476053f2d2176274c303e9366ca7a11e2743649b05daae51cc54544f4a48c0a8e8e96a04eb3a0c5424c3830d5128ecaada14730cbca9a8a830c9d16a22a364a898a9a82751506c936254b54f42a22d48482554d08151d693151d1e4e1))
(br 155
(br 112
(k 7 12 0xb4812a61810a7d9421e4c51fc15931593062abed59769ca9a0a115a5a86156f2ceca9812e2136b49f62d4cd0951692de187535812b258ce516f2d4c34f40c937a628bd5640ce98a4e8bd5642deb886caf2a0ac618a3025c59719d2b2b7aae18a5c43c8264a693a33a534bd0d91812c63f95a2c67e992a8a6a2e2181535790624c554426cbd42414d2545c8c51e4346a684aa7a509861392d2ab9472d515)
(br 100
(k 9 14 0xc58569816ac17a2984f0febd817aac856b02498bb55d350af857cad55cbba6a7e85ec535595a419b65d5955c33432ebd8b88bd5bd8b1590ad5c509545251512ca4d4544a38af2925683d4c095a2b24e80fb6053555c605512827e93209298a24a2b29a93a3d59d1472c62a24d4a4b0256ae22a25d44d581534770909fa53417129a6257b0b89461cd6f5446242f54158c2a24eab2928a48a08bb58c15765d2529aac90a1791f617a5c44e8e628c5eade15a2e55f62d512b20fb2dec0aae15e57c0eec387f30c604624bc9412be7e9262ed634d4056ae2a885e89d565250568a15451502f4b907d2b5510932deab9594d50917c19ab895f15f29a2be535e70c5963544a094d61c5343362f466ab2cb86bd653f44d48ab02ab8544b189e579262a255caf8a894158cac94d0ab94d1572c6a8a6a455932ec1790bd42535066ae21092d2cb97a92ab20bd0c526415a628bd4253510945462ccd8b28cd8bb564bd0ce8ad1e45dae292aa21251753f58b30a5c5415bc121594a89fa454ac94d51c9b)
(k 8 14 0xb7ab25443ed5f1512924c8564a6a4a4d45bc5bc4716f18c5bc6f544bd0a89592824c855d3509d5642e456a82ca8564564b14f49aabe159292504992de594b3aa22eea0823c9d565950c58a65bc37e65cd18a6478b78beaf8c58605512d2af97b5347f05f0ee1656bc17c479321696f54d5ecbb0bf987172b48544991815357b2dea398628210e18b30a6555f2e22be2e2c5ad27da7a16f1762b2b4a7a2d45c941092aa2504ac82a29e9f6af975204a397a0a62de3d86702358b14c7f09304687914c7f0b8a7a5442c559282b791e03c8b231646a9a5045f30ccd0a913227a454928928f5534a117227a4949a95a08d6342ca4f4f51474549aae23465ed4d1dc2be9a93d24a4d85653515949426a8494108524a4d45049aa124b95a26a2a2564594b89352b2ba95f25cb914122a4d4628cb99318a2ea5354725c4f4282928afa7a3e9592d49b2f4d9)))
(br 92
(k 9 16 0x9a8a8a2a0e530c1675447f28e6584e8f526a64ada11e18358c9f9472be658495832e257cd94f42be4d45449c935384c304c8b29714d55728e1162bc3f96716526ac096d544c93f45442eab19411832345c4c9494af857d51131282a39f6668178594e50cd186928648bd4d45f11e27a4d55f05a4b1939504372b4a4ab397717f1251632d24e5411f6b3b7e2eed589293927ecbab213611e654595bf61c24c306c28324934d49eb8e1fa2f21b24b9871929a93d65d5f09293d0b6a4a61c9b0c9425974fc30ca083246c942928728fd3ec0e55b45b4b29fa1863353d6ec1fa3345ea4ab183f525325b9011ad699292915425675458b0a896d15160d2516d27a18a3f57105f11eaf98616313a618b1a827089a9150bd4f42dab189d4d49e9862f44c82f4314b3ac6a8a4a658282b189d18a9295f3348d070aa22a2928a09ca7d88a925282062a8e504bd6b42f4708a395128272ada3f436458c7a98617532c6ca4a9e942212045af230c84aa28a859462861b4616528c7d936a89fa1670fd13ab885b5831d4594b1932167594ac8ad2f55104d99aa0a4a21217a08b2b5ad0c38ba936c59faa89414d4c95bc212a893928e28e5642c65bd352b2ca855d352721631e53d57cc318313d26aaf8af8b395f1fc505472f41f45447f2ae51c991510a88fe51cc309d504564aba4a468282b195749451c5ea2a27a504e528457c628e51e4cb072aa22c6545413357d)
(br 78
(k 9 16 0x2ce6ad7b5346fc1861267db02e3842436464b564b84f49a93e6758765c0d9284c89a5144092992394a118a288628e9624590648b897a929151894750959d5103f9b21351fa6484b8a136493167126284c3061ba66fc3358723c50409a925504a8b0e648544a692561cd924c9b58c23c33426cd9057d1d24a4d992cb819262442a4a1b284ace24a57d970cd23c7f0a099a32e5fc254474ad17ca69920f20332845f364934fc0e9346b89891863ed3d0c684da6ac59ad34a27ab380c31362fb16db8c58b159d7513531a5d5790e78b1212b386b58371d6d50442460c84a82a38cd84c5a30d1b0a262c8ae20c51c23259b1316456d4d5570cb8c34c416a3256d3141911d259d954542125b4bd4754703149b179364b50d94253f0c11350e93659519530c1b2335952e292a7a1ad5d40e926c509b2334478cb2da212b3b2a27a70a82ac814217b8e2da5645c52565c30c2646191a2848f0c893217132462a4a3b811e668629c23d8628c922cfb0b698a0bc96d4748a98a708394a10ee6c8de1b216d23a92992394a106459b35660d2532c30a5b4c53edcf07704699a47817aca95905e8c5654c1ada92996d18b20fb334282649fa31419a324fb4748a8624c906ca3a32c62b2a0e9334564c95c4192314509025ea4a4d833a5b4ac9921b25ea4a01caceb2a186d69c25088d0acb5a5c4c49928a8284c518924a254c90c524a6ca3a84824a4d8ad2626c8c50cb98a46862c988c571c12528c9b196cb81ad565975e4675311dcc94d5515bc2925a8564a6a2a2ae84857cb196f6ac46879544c51513a454490851cb528249431498932ac89e9253a419725d512828497a0f558c564a498629212a2ea3a49b4f4a69f6668a0851ca4aee4d484996135212a894931456423d4116316f55ca4a6a1494f44f5591494d55f0529812dac4959534c33957d)
(br 183
(k 9 16 0x3f8b530c26a5489a99219a4fc953a41fa3d48a9922f47285058d1411c29e831aac93f3d4a8a3a6c942046a6a7284299a1752ae9a83087f424c92b4264a881e5b91412a2ca9861352d427a454a130ce10d18c4a4a5d4ad12a84aa21fa4548e88511d425470ad1faa08b68c52a215aa0a6a6486349e8ac93d2a28e9420a89422651d314d91dc2d23947ea621322f47080fe4a8ad68ccd0cd0c5324fd02c856895424c949472aa224a395410e11ab33438468ccd5453d3ec22aa893502b53514128e4fcf50564af90a4a8bd475091512be908544fb0c596d5452503bac62a25a4ba96562c5956d504fd062aa2212a3a2a6480c19593243c8b2c58c5544092bbe23860cb8a4a3d4cab8ec5a8227a1a562c62cb687e91d24a2ca45b2e2c88d544fb33411a9a8cd18b0628a55449aaf28e866a7a13d0faca8cd17a0bd18aa8b06928ac94726a4f4a08cd3d4d926c504a882bc5d5675042ed315b40b519aba9890cdaceb6a82484f50645a355c4c4bcaa29a81916ac644b3b06b1a824fc59c628a111a15a648ba8c52f55149417aa88c38af879142d5850b46618baa822c659c1bc58dab284694b1a625aa7a658a8865d5f058c7f18246aa2504ab986135314a08f50ab96a3e81ca31499186a88b196d2ce3d5412343d4728b54f4cb05651d2d42e28e8b481ab6e4fb186c585a8fb68d9757d3d2ae10e346618cb89b34618b0488ae224656e4630d2a221362551d1d4fb54459d413341f61ca2d2d58b1b0eafa7a0e51fab3a821a53341a52f28e98a02d92a7d9413347907298a50aa218a30c19a8a9350628f22851d545573848f)
(k 7 10 0x9a98961cacabe59c2826fd8b346af9262721096ad89346cb8a68a093d58c4253959c182bd89a9490b159d4d132bd89ab2e5daae61909314729351ea11a4f47a8b56ac346a894d0a54842ed6361c564a094d59c0992d59515f212494cab6623a494a69632ed5732c484d18a09211a314d29290abec38a694159c1eaa494d55ccd))))))
(br 125
(br 116
(k 8 15 0x2eeb495125cbd26a728608be89293523416f2f6af89923d3d0d19574dc6aa9a729862d204c8fe2de5a91e20418b23d7d2b45c98628eb49572945a8a8b1a31a2d4b795723425cbd05aa9256457cb5aa2126aba6a0bd5a44d5570971862ed514944e9aa84872a621aa11e16a5444e9aa9e818a2b4bb5442b26a8ad29a9ca6a16f282534a89867e9c20c597a988bd86ad9731a1262942f64092a2b5775a4a8a8231a4c4ab921534019cbd5f5692a2504a6a627e83560bd62d6f2eeb48d1aaeac9411695343543164d89516f30d5954525030d8d564988de9ab2de5844d9810304cc936a3a6219728ecc82decc9366adb915f1a55bd8d565694f4cd)
(br 112
(br 156
(k 7 9 0x316d58af0c5a9a2b44dd3d3942bec5860d8b53462d6d3f430e9b8b08b94d459ca095f2758b3f413a5b45b54d65dab2758b09d3464f5371fce530c2fe6145a452b16a682844e8b562d353141595ccab9360e398726d6d0e28ce6ad8b60c618564b68ad2beb694d2b255d7326c144c32ecd5)
(k 9 15 0xbb8c32d4042b0a354c6ac22f6635594354114d07ea9a4c49aa1a26ab088e8584b8a3a564a699a2627e8192b98a74d416ab08275974d51d4249b19b0b532a849810b699a98819acc98158472a922c29aaee0989cab694d1610d513aa494d47429cb08b09769a986ab81aabba922de51c62cb7aeea08c29951ca0bbade418624ce9ab655b70d50c69aa614cd18916d31ab7b166a9caac8c28d59aab0a82868618bb96d504fd0a518b3542cec599a0af36ec18c8a8e6ac6ac345912145898d3954d0cab0e185335990618c5624654bb98730a30a4284589b2d4614a96cd6118b0c696a315611990c558411ea39aa42a920bb3543146acd50d53564299aa6a3a16762c5ecd5a6e29a5841e4528a92c286828ec3936585370474c5ae659d4d04a9851e4b6a8e2f6ac9aade83950d1ab62c61c5a986585891871872f66ac625592c2578af9610c4b8e5644d9616942bcd58e29895653762c61c5a8ac9ca2c2d5986b7a7ab4815eb7b8a0b795a618d564406a8a759d8b5054d19506490a35585053ace1ca3556d5041852e4b7986989fa0645672d6c585989d03791e6189b5bc1022c25bd4715a328b08f242b2a2da2ce2cebc95e0f66182d661c772ce5783d986b084e8a30fec598a16f28e2ec5f0ca8ad5bc5e4b4a8e2be2b43324ea8ec89361462ec4e9ab16f176c89866aa3a0a70ae1fccd0c32741666944e92a13a13a619cab781855a4cd2545bcb39693022d2ac9ca9b96102444e90228c5d8be05bd8b2759126c2deb494930cd54f46045798b05c9fa3546347e8c5af64084595a09b8fed4986af8618c0ac235430e5387f62d6b0bb2d614e2ec9b0b92c22ec584a730d574d551))
(k 9 14 0x234ab26e5bcaf0635695645442b53d0b7aeea0ada668848559375a4ac95717551c12223c5f5bc2d2988126b4aeea09721724d44d509314bd02daa095f5a5771472de12616657d6f5a4ab8be15129a52431ab789306eacb162b214715a20d41292b4aee668b782555120460c970aca8216d5242545e96d1662b5415a4524a3aaebb8166b7ab22e6a48234975442f6a085b45da82524afad228eabaee2fa126a8b296f18d27a4355910d1692e4bb8a3951272408ac85c9375a44dd572c41722b5574d427a2e486ab24cb7226e4345ccb39775040b5afacb8bb55ca8a6a2ae5245a56f544a493935417265d572a29a8685692ea5245b55150414a2cada3e8a099a05965d375a4baa1a0b22a2849392349aab23a85f5572a25945bca8a8209aa6e4690d5649965427226e5f5352de1aa4d55116513aa4a1205a49361d390d1a72525572deb684c8b7865c8f1fcb30af16a16f172c59a31323f8bb4dc2e426ecbaae43ab2af82ec4e4b497f15723d7d048af661c608a54341fd8b5b42ce5fd371672ae498479372ec0dfa1abd81fdb35fc315b9162b495751d59534c3)))
(br 97
(br 116
(br 112
(k 6 9 0xfd1d413d2e4fd1e426c45429a4a8fe1362a44a8c551c7933427a9b817caca6a454b195f1dc4789b4f56f0fd51cb50a116f0ad4dc868d518a3b815a9a8fd0b79ab22d3d2d48f03147916ab084f4b529a6a90d26cbb)
(br 177
(k 8 13 0xe54f44dc7eaae1fa2de7e98b356c4a6a4445bd5916f5955103f49aaae4f43f5416843946681e45a8fd3954162c16a9e89295926aab8fd072a7a3f541265b90469ca3347e8a893d11a2e456b6e62c5aa6a458b78be9fa16f395b716a2ce31a72b16a084d5bf26a3f53942c3544d5895449e8494be91a3349eab21ca3f43f49e9356843f43f56f07e9b2395ad0be9ca9ab16a08ea13527aac8728d954426e0febe8479fa7282056f365412659503f5574d49e8b78668d95442d46c83f5952ca5bcd599aa0b1616a3f45d89b9151fa6c9321594dc1769baa262ae20322674a54557d1fa9c8b8a6a27211a9a8cd56430ebe8499ab3161b2b79aa2fa1927e97209307f6fd8b2de9baa208f62c1aa2e58726edf9ab08d1fc3549b9761711aa594acb166ad6f4f55f17b0fe1ca4b8394c10729825db0e18561d5716710b30223c5db0e505610728584c58f26c8479262ce0a247976de825c468a1655213554d)
(k 9 14 0x3142345c4c918ab2a8e17b32eca9612e2a095f29202659728e8a9b21366685a89a94d22aab84d4d916a9c86c8cd16a1b3534c5137664282b794d125272afb56b491616a5348a85844d949234cd30451c4d44dd4d55c14d5ec8f14d654a0a723162c5a1356a68628a531a2e595282b48b789c85a5254dd5f07531a21c4c93565424a6356927217d5ec9baae2f655da35348d0c697d21aca82de55c8723c8684785f0a69babe264b539408d394668669155c40a573d375358b1150e519a3a8bd98b26ea698a0728d94f4b90728d919a9293d0e50e562d354dc5bc5d9aaaf85f45c88d39411a9a9b24caa2ac8a882845aa92544aba6a0af9514dc5ca6a2de1472ce16ab791e1592a29aa6eca8478be93515926ab7a6eaf9ca0e516a25d5f3548d0b4a9211a5451515906a91aa8a4a668b2834662cb5142b78645691915ed475640756544caf62d410216a62c75654b8ad2a0a1a8485c4a69513344d49e8669351953948f5bc3147e8992e531)))
(br 122
(k 9 13 0x27a274a68b7aae14d2851509d4e40478fe9ea6e27a4c4a0ade5a89e89e94111a0fe135654b8a822b2504a48508bca829aa724e94d62c5cc23aac93151c1954d4264ca89d3f466ac6a0826d712b20992eaa08c398b136afac69eade046ab25258d27a0fe2de1fc77136af89a95928d8d28227430eb1a7a19266ae227a70823450a72192285750d7b02314b38a155d4d4dcd90a0ace264264af899564a093a23ca6b1611e11e3f9474dc2f6282535631fc7e84d4a68fe29a5254755d7d13913d2925057d14905f254628ac9410cbab2595570d18fe9c91e9b8594aca621323854127ab796a141264504b304c98a28e2125244caf63faae0995356323d7d031559654af84555951c1b2b1a82b789c94129228257cb29391395356707f15a59c628ee15e2725a95715926a53458868c532647f23d37234e507e88f274484365490cd13a34a6cab25048d09093a2ae7e9420af4dc9e8ac86c8fd4e411aa4a4249abe1925643f5571570d923458ca10d91fa49a72a68b7939384d5)
(br 112
(br 80
(k 8 12 0xce93a848b189915e6a4fd2b22b28a96957d3d1090b69fa1b131ac596d4d5635040ee9aaae13d18a2b5352da09515417c4793a8e8518a91c32751509a9412746544f43559d4d4d93f55108694621a28cc515129a7e830e9a9513f48a859c4d56f544a6a3a5241ccc5274a70b51511fa2a240828d512824ea6a02759d27ab7a6a1512ae4e94d4553721a5d8474a6aae0c54346a86551d2d43545a98533232a3545895e7ead205ecd1b2ab7a3a16f2542f226d95354fd5442da3324e8fd65415e5a5950d55b5591694f421a4dd7b16961d4d45547)
(k 9 18 0x65cb355d350fd2d232a68d594f43f4668950cd18b1668e86a89d654b891213d3545e459a2aacaa20e55b42653d1faa088a84f4a09ca4556f16126e13926e728a208f102668a91592824f4e522ac889a8fd5dc9d5bcb316f16129a4089c9512ae1ca3f45113527a2824f5611fab793a4a8d58d591e0810caa8ade2de4e9373142829a84e8e55b425472a7a0955451d0b7aae5a49c851aa27e9723f814d1fc9d11e4a86684e93214d2b2668e193a28c6cb168a8282544995bc5344db167e8b0819ab78b913a365952d6a894d47413a9c84eaa20d9654b8a3a4d42f6b089bad2a698a5381dc59cc391e274c50e50a68de62a6e0a894d2822c69e8a24d82884f0ee629aa0c54d43953d13d0449aa315514756f2ec1aaac8177455593544756155c0b923a3f5952e2c396705342cd1d644d526e3157b5442125dcd50a6a6e288152615b34756111d2e5690395a15b49e8c502759d1faca8b6ab21329ea2a1912d2b085b5bf077136d19693866ac4c46a4d199d322a8af6caa3ab7a8e16d23ab093716f0acade58535045aae51d1515728e8e91e28e23a4e49aac23549b813c7b0b089e5d94723c26e4e4ab84d55727ab78fe11e1024c84247b274bb04aad24254717cad15713550423d3d08a93d2922885f0afa7a17c592ec4f423c5f51c9b2d404ea82c2a1a08498a2d5610b4ac2a481ecc55451d09d04e961364c55340d95bcc093a0fd2dab1961504a494d06c84ea123f56f172ab82756b07f2b42b4a689d3145bc5c9faa8a6a16f5b41592dab7aae9a8868b4a6e58d4d16f16605389b2756f039b1658d3731551454c9))
(br 90
(k 7 9 0x16f26e26a13942423486ab24c89c82356d5249aabe4788f58ca48b78b1b2a408b19572928882045f4d4282b19492642926a93557cad0424ac902b790d16f21a4c89a8d521a26a15e58d415bc26ab790d21c5f486932ca84f55926a4344d56f57ccb)
(br 60
(k 8 12 0x15713727aac8ac96313515aab82f8cb0bb31647ade0910fe5984d4b2aae56a6e0ac93155d351632da2b5412e45645649ea6e0fd58c4f5595bc996e415768cbba225696311e2745c82b5671694c447902a08a485bcad16f2e5574d4594b49393549885257d4d55728e5a48d28e5245b4d112a3148d4e49aab20955bc334d68fd5a42cc684b7ace1722cd8b58d411d4564a48b1862ab25257d1413f4996545f42e46a83545cadab2a7217b346c88cb9a35b53505f1662542de598b91fc5d855c62b3a5b53517d33a2aeb6a72ac80d565d575b455d3552416924d872de05c962b493558c162b4858af6aca7aaf807f2ccd958c1fd390598c52ce9c9593461bd5a4ac89912528261d6d272564a4b7a5893518768c8f5f41769c9690c593942c49ac61a159c5993531611ed1ab26a86cd574dd4d)
(k 9 13 0x2cc5cab29e8fd1630d18bb1f5595f486814761c5a5974f47e9721415a50d21c4dc86858d6509d27a43559265cb0cb2221572e53507f504a89595f42a24d58d2fa4e8fd21a4c8a084e9aa4dc14151d694343444c8a38c50aca8e659022a29aafa3ab2a1021972c4b30b91ec4d4cb021d8b2e48682e4cbb164d4868d52cc9307e91e314bb57c42c6285984eb0e3fa726ad631a356442ca38ea1a35649923d7d1590c512a294152a38c514ab6ad28685985a48f166365630b312aac9aa169654ab8abb469ba9a2d62deb285bd5158c62c9b89bb3a435590589776757d1aa9c823c59ada315350ce8cbafaab83f8bb5a42cc62a6a18b33a9aa72ac8b28b7a6a059494675352faac84d4ad18b26e62a12a883150906cd9723cb155cb48d55b42b4628b34d54957c6249c8849aa0c5204d0a6a2725245256509ba4a4e411e68a12ac8a20599529a9591a2438849a1292122598d112a23d090b2ac9410c511e9a8ea292544b2856a8226e4d45bc478bb26aa0ac633a63486831a5f48f26e434c54249aab24cb2a2925a4ac8b39630b324c1fa42c3124e5671fcb32758b0c52ae2aed095128e2ce2cc6282c8d493230e59cd5a7247ac63461472ae47962635595f434251c51c51d7b565694345a4a8957346635375348d))))))
(br 116
(k 9 13 0x14113a32e59d5156498866824aab93555cb49ca5c8b51a30b55845bca0b1a66ab213d1cab39732d655c2d44eade98814abe9ca2d42de8a8e5274294a099a1415649aa1a2ca5bc2d21fd412ae8685bcbb16a9a97a8490e19a274bf96f27445492aae5a4234d90b498d5bc57cb98a8aae9299a27e5aab20b4a7ab7a622ae5bca88c69570b52f5350b78bd5449fa4a0bb4fc16ab7a8286a124d85aca09ca27431251d153844d53104b8ab2de6a86aafa22a4e8505651574d4bd16f16a2be5653f16f2d2a0a1a848a48b7a8255c0f2b498d16a868b58b528e8a89fa4a66aee0bd424335bd04d99a25cab84b9b25c8a6a422e65dc5cca8921424c482be9caae4f425d51187312a09720cd16a9e8c51514d5315f42a28a831a66aa2928ab98d11a9a86dcb3a4a2bec3a7acc82d53d06257774c25c5a8d96ac242a8b068a8ab8d916a9aac231a49449490892935365511c71c76ad411b70b534a38ec6b060a0b8ec18584b56dc364c68b514111666b0e4686c8b56ad3d5bd63)
(br 112
(k 9 15 0x1732ae4d977141136544579770a69415a4504d958d8307d11e2f223d570a51362bc47ad2272544a09350d128258d4d27a3c9760af19ab4a8e151394394d51512720e55449c95767414e4e4ab6349d1392c62ae2ae9c95128e728f55b431a364a3ab22d2a8a2a0b4a92122a89aa06caa2329692ac55cb49928eb322c60af19a425692c617919451c668ad5a45a46498a17651cd55451d18d0cd5a46ca7a0d517a2b4912ae12255d510ad0caaa2629b29a8356479762ee15ec3a8e099364a39562d255ca389e8993644e8f28aac21873561732ecd59a229d4d1ab5045dc15ebc9776dc64422ca71415dd8751c66cd18d99a35e45ccb69790e521c2b23c8cd13a4d84c8e51a2bba8e30e14e65cd90bbb2a84a6aab8b998317629c2948a8e51572be1b22ed7326ddb1590fe1ca5a5472bc2d66ad5918d15ea0aee9fa1a2a24f4a38a089e96d544a39222da43466cb59a54f56910909ab36ab89e9155a4454868a8b0e2a2849413641595049a84eaa24f4911472be5442ce434d12d6425a5192b495ef78a395109d1512824f4d968c2b28494127ab9826acb8544c0ad64249d4d5a355c3349e915141395691351092ac264ac94127455cb494727a5650d2448714716d504a88b5941694648a08424a093aa88868f51429e92257b8e053a1a9885a4e516918d5650d50410968cb5aae9aaee2824c4545350a09229e85653d035472b06e3a82c68a084c84ca82181264790e52853d159454d958d6f)
(k 9 17 0xc3adeb1a6a09b15611a2ad632629e99a1670fe9fa3a09d27a524ab1592822ae4f44f17913abb8334b39755049eac6b78668525092724884b8cd55c09d26c57caf5249ca420c197913c9b09aadebb85350b0b3a82c18859836642f259d415bd63364d53d42a2524a69411691e44690a2ae5a4c689285a567504b9564504be9ea4c4544ac83fad257cab8b98a3b8e55855d590a694955cf509cab22bea894904e4991025d4a165cb905eb7211ecaa16aba12be8b49570baab255ccd2624250d14128e2b24c4b6aa22d41bc42824445aa2848bb5a40acae69ab2e1595449ab46abade438b597f2ce51ca685fcb59676dd8d10d0a084c5a36355928eb78be96f2ce0fe42cc694756498aa2488b385bcc6ab22b2525094fc1aa5f55f2622ceaca725a82c88d10a21a5bc0871f4a68bf9732de868b2dc8d290b10e5348516b282c6ab21412a2524d542460d315a4af05b5095249a94115f56414151ca4ad2085a126253528eab8d18b299735684a72be8af89a9392825c813957c7d122274aba12334d50aca7255b3228e2b2a0a1a16d60cac96528e34666d3505b5b9565415bd770b509ead2544cd0b490a8482b89e9b212eab9720c6ab29e872d873566246caa22ce18d60dc7356a0ade2ae0b7a4a635594f42de6693107c899142429352e5510b2b0e5dcba8d59af5cc3342ea7aa7ab3a82cc8564a0b7a1813d4848b39725682b2a09396f4a882ce5a98d504a8ade1414244d5571092eeb4972da86bd772ce1574e49e9410d15350b1412b2534ab9765bd731092a24d4a094d6257d58ce5))))))
(br 87
(br 117
(br 155
(br 112
(k 8 12 0x5a42ecaf831468abed5a72a68a893916a16f62c2848f0e516a4e4ad30c056aa25856f3ecb18564af87eaa2b7b1632a62d512d2604acade51d673453d0c9ab202b56f604b51fab18c785ecbc82b55f21cc90a3315ab1ab18758c13c3caf65d862c3026495a23cc30ad4241fa648c59ba4cadea8a6a0d11860c591e688c357d3d17153c18a14261859cbb04198aa39a2b4a9a1a232a62c336a3a1230ca794614d09d1baca9a27e81e44d8a153429a50b3a2e2624618d13749954515)
(k 9 15 0x1092b2be8655440911bc4ba4ab49391acbd05048d5bc57c11a60aa24a94702f44caa2b78a89771414249c91a2d4ad0518ee29a358bb0ac9494d45882c43491aa691e6298605348f4955105349917ca90a691e6289e84188a8e2a884198a1652d2a88b4a822725a54d3f416abc8fb26c0dea881bd513f56f04b8c624a3789e8c98b27eaf2494326a88fd59c629062ca4943f5670fd16718c6192a2f97632a1692a2ca9fa2ca544a6af221256453483315472f41692725ea7a49451c51c11e499061323caa28a9f2688a089ca9a2a24e53d0990992b2a8a6a28209a932d4860947565512124842823596718a9c8ca0a3932a88ca83596f16f2cea094f545592124840bda824246b18ad58bb4e4490a8af65bc1655ecc59265bc4701fc8d26a08d51d7b28c17b545471355bc9917c5bc29428c528b2305510c5ac609916460aa29a8a8965272524a681baf6628d629a1322942f6a38565a35bc8d5446285d97b0a8b3ab7a6a3b9866e89a84d44dac6ce85943bac67e84d4dd17501f551484545255942dea8a6a7e8a894926a26a6e85d4c08c3aca2c69aaa27e90edc845416f62ca7aa2929352b42a25640a362d512c64ea4a052981275514542a262851828d5116f564c52745bcad4d59d026456aa29a89a965051aa28a8ae6eae20b2aa27e9491630ad18b3743167d9faa8a6a26a3166cc604c498b6ad514555f0b91150bb9fa26c6b51c5d83154726a0c551ca313509b4957118159463c5ed711a357d355442c2315355644d47ea820f55048aa8e3586e169504af8a095f3f4356b1a6a07110223826a5688e2f9462ca2a28a8425514945289ab021ab544544a3aca504fd1ac9309a8a609295aa88fd26a4189a858d3515f2d23ed5116951cad1ac872f40a5624bda4a18b1ba2ed670bcb16af9475446041364d450a9e57cb3aea54515534c9))
(br 163
(k 9 19 0x18a2d25d45d4594bd0e125462aa28e808b215692a2628b48b38c5544d14541152d432a508c530ce10b693d3944849e9ea6582b28e96d1c4bc84f4e11fa2f47aace21c3845f1961fa3143f4c313d22a12a2d51d18a708f205a5c72f4454c997918a7088e3261fabdace419a20b6a12a0859d413f42caa8959454132e588498760c16ab09c28e992b7817a8a97907729e62aa21a218a8a93d3e45d41913845e868b868a91d54567053cbf97b2ce619ba1e6658bd14b29e5e4bf9671672b2545213457d13d26230614c099192519a22da4f4ca9c264cc19a23246b064b36504cb15c61ace5fc195212ac9615fc2a2d58a88b098a68860cc98bd545950a898632442a12505c70408b117a21cd10ad424654c359c470e104ca3a454c91dd6f27417ab6816d5d56f504f50b29920b3aca64a424c4fd0a7ab21920e1664ca87e9e658484ace1fa62aa28a82747a99517a68a7a5c853cc1062ab2584b38c398f2cea887e8c50fd27ab8859cacaf6caade6185fd5910919529aa8ace314bd0534f527a548fd18a11d59c628a69fa4f4bd344162a68534c52de619960fd5d429e62859cc54c54d0b39610b7aa2534b0af2568a89613451d324f1)
(br 179
(br 120
(k 8 12 0x2654d23ac193d03598a4992e23a53432a8eaa229a5bca89fa438a6995151152498c50a8a4a5d8c5ade6185342352523ac18b79866584249313f2ea4e45bc152568991ad5121c5442ea2f8a88fd1ad8b057c591ac870b8aa2151282bdade3b98630e504a79e66e8ba82d2564ba8a5315210458c3315315340a54245cb5a568ce91a3f55106758b544a7ae215a6743ccfd5041bd5458b0b498a0a56f55158d4d4940ad0ad34a675834945e8a554457ca881fc87126568928a53454d474c9)
(k 9 15 0x18a2d46f4848baa3a1514945a51d314c913d29a4740ad454f919211d32a359652f5510b50b54f4e118a6881512d2a68a8a4a62b060c9314bb32c16a688315250c55653f0568bd1fa64866cc1ada658d150430c186ca8e518a12a8e9153845e8628baa3a0ad4247ea4a0ad17a84a2a648f35456f09e9412124e4c30df96230c13d57cf9062ad24e4f360c5d9960c51520b5504a69fa5890934408d454212a8a3a628b5053cb1186628b532c1155444548e98a7c86298606d4542d51d384d15843449f8728b50e11953f4d1186a0862cc31e612a394658d1084a3a454c5385515bc8f04798a0c9314424d106b375510c78a88d66e8c917a3147f032235aa2534c30a086324cd10ac8c957c708f35443ed4d3145354d1924946e892aa24f46b344576fc0fb24aa894d3140fd58d410a327a654dd3847caa2146a69a2056a4a534629260ae35992c18c49750ca9a230c648bd3f42f43948a9c230c62ab219634464831ee99c31acc30e11922f5091e60c522a33a929091ba358cb60cc90990d6529a232d1518a254dd3843366589298a798ae2e2132708c188e96d33a70a123baa2b78b193d0b19863cd4d06e8bd58d415f40d1255911793240bd3152153414d544c9064aa268a4a2be3841327081c2c8b2a68832ac49c26eaa20bd5454d4542a2688c48a92b26ea7ab093a15124c5e81512425bc573cc8d13d2c4cb0584970a792e7e97a12e7c9a22824e4a882d4d14f42daa893927a8a89c8caa7a7e9c216d16d17a6284e8bd545250798bd545150372928ae07715cf3544fd324b9))
(k 9 15 0x8a92510a688cb0e51a22f40d6688c3196afade30652c2146598b57c3847c8bd15127a0573458b57d6f2742125e8af99219230cd11967885842856f16f11a7298607c8e118c5732c5f43d41e2af9fa618f901e55108316a9eade22a2d561384d123c23cbf98b0f90a89f2294d118a1ac5d8c3062d6918b4f4395496ad7f57c06b23d8352c29a57c2f461afa6285d8c332c1266185f5150c5494f9062b8615129a3183f4a68c657c9362cbd3445345e84945e94d314c593a3063061faa88b098b4d55f1365c815d830fd2ecf13254f25c27cc91ba314358a360c61808b2b4c921c3c4c358c06b3249f1e630d4f0c90e11830c635a9ee18358bb0628c30629865dac27091e0265633c4c90469c2062ac27083e5cb0c6a78a505c9f2a59961f75ecb69352a23c9815844947a8989811ea2954d0b193f26d1d3c4c960c04d9962154d10e6484248aac2709762b816d2c2e59c7186b1a8219610e13f1326045726cc91cb30d4b04c9961321d360c3066b56d72c872e2648674989922ec378c53842c2c497130c11a658374cb18a708c118c32c15a3746b07e8dd13a518ae648608c93e49b5456f1dc52c60c17d6ad49272af892ad227eb0b1626a5843849a8fd5056f0a48a0939292359a232c5714b27e1f232462bce14b1415849d1e2c182f2495590c34d54b1790c91a23f461b16a0adeef8c18272afb5614b1ac9762d7f0af9062fa3245c8d60d65d8344f90c532457060d4b0fd2fab49a215f07eaea238b91ac4d992c585a4d10619ba1363f4709a2c58cea785844947e8bb3c4c906045d8f629643992c18b09c22f232c6286484748aac27097604e91d324f114f5858315c1f724a648c30c1a6ae3a9638430c7e83f5797dc3edc75056f1dd77))))
(br 121
(br 112
(k 9 13 0x848ee21a584a5a9e316d58fe14b4e44245aa9258421ab4961504a7b062b216931a868fd5056f15929253c4548e898a1aa594ebb808b43422cc508f32c770875bc430b988f29e4385056923a6055129aaf857ca69513553f0a353c7708f5bc5708aac22c25258b1710c5146b086288f31222a474b90c54356953c5ec302c590d5b45348e82d44698a479815854b16909aada5054b0488bd45413662a3a3f5515bca761c16a668c918a32c32c6486e8c95847705a4355395054d10918a14d324584c56241fa4ca62a885198d0c93f54f15c27aa086a9613128a9814f44f5412f2ac84c82f5694245e45a45e97b4251d27a0599aa3345ea7aa0aa2b781922f5094344e559061c294c917a30e62a1ab49395342e445436aa696131262a1aa78ca93d11d314648bd2d217a7ea2a4f56f18511d314b902751d3142f4314a345561544a759c05e4b3adea09fab694d066ad22123f42f41aab499ac283f53f04a99a6d4b3a123f45c9aab4b2aa0832454ad2a6a1a2de6045a4c09b55fcb49810dd0b33345eade5ab2a1c3324668c89aa0bd3142d46a99acaa122ee64d4f061d0d5a41875fcc7993434b0a9ea685b47e8b086e8fd5bd9529c5b418acaac20bd654d54242da5a5990ca983584c5066b2a3f4b6acea7aa28a8b3959058595564c485648f0ac9892d5955bd1509516a18516aac9aa625694f547)
(k 9 17 0x2b2294a3aa22b254490996151484bd139292296988658bd4740b3aa2468cb1922ce788a5a1a988b38608c5196a586296717b3c5512928e94ec382ca18a27e484bdb46acafe59d4710e08aa8e4e49e9952ceac94e5a85d4f51772ceac859c54547564bd0fd3241fabb95128e2a22f85bcfd09d2b2a8ace66a821472ee62d5926a0488b529c5c4ba9612dac18a361c4c4c1aeea580911463bb0618a2e25f4b2b164c4a761c09d24451b1612218a2945e946c18fd1611e253ace16570c7ea8ea8a9e16d12157c11626c574745cca789f94f1cc478a785194f204b988494f70c2054b2a284862a3a146a78f21ea2a228d4f23c136488b6ad22be2d24e56d67d3f15c7760c4996f02f8628a129e3b853c9cabe31411a3150924a53dad1b504e4928eefbabe3153f1fa2bb060b4abe3f54f05f10640827e5045f2347e92e498a094b5bd770bd8a11cc544830b4a9a4249e94f097544282b68f5090aa28494f234424a695129e62818b4e54d3d4a885e551474a79fa07ca8242438ecaa3a16d62d5905c88f1661ad4248d62db55456f15c15ab497b2420832e4478ad06499a1e460966a88af94d29e504172a790954425417cb9106282544545092cc8115a0b91668492e4682a25a54f212478813149359c3d42ce5a5412928494d0f50b5564a685aad21792feb28b9a825250926c332504cd22a05188f70c9fa828482b2b496a2825250905bd59455ad022ad1ab25a4a496a5041a361cc1a82525094fc9b5b45641692845a451ace8aa9e1660c19465991a33a3065993684aa20d98d203cb66b48d98bf9935d5590a30dab26b4aa28aa9e05f59332aaca2a849493144843254112129a7a819319f5fc6b58731e45b66142a0ad2132594be84d8a15055153cfd51cd5))
(br 101
(br 112
(br 163
(k 8 11 0x559813941415b4a69caa58306b69ca1aa0c560d61475511811895b42de4349919b2e6acb2a53d1502fe8eac2334c0a9616d2cea685b5614f459ce54fc30666d6f332b69ca18330eb6a2a023464946c1ac28eaa2d88ac83956d29aa584354d16f564a7a2acf8a689e8b329a8a85dc23c8d504528d509b694cd0e2b7230ce54f45641c45c8d54f5155bc2b2624564cd33a8a8558d547599062829d8723d1d27a0b92cca796714f3151558429421479034485534aca2a069152468ab186344e50b7885284528688a510a558294a70458a7295411e4cd43569)
(k 9 14 0x8584d54b0e526aa0ade58452c9a85a58318d19a5a431adea0a1a2965854f139216292504a7830686a82b18ae16931a2c666d0d5056f1dc22a3344556f27452cb098d14b282b4a1a53aee0a34342648489d10d2445049ead228252ca88a89462bade1ca4f4a690d42c2be5bc8303c9a22645d83189e95157d6f15c8f0bb2165854f1392a270c3148aac2282b789fa1a29a4542da58d4d4e486b3e2a24e427aa894d29e8594621a1614fca086e96d1891868a93d5456f11e4885348a93d2be18cbb216e199935429a6a9150a7a3a534c55841cab693d5bc30c8482b5610e558d41435691dc22a4d44d4a32d2a8821c9d11e0c51664e84691e51847ad2b085048a8cd584a6963052a8253569434a761c27229d8316f29a0852e4b7aa2cd8454585094fcc083c8b796121d510318cd8fe9f8cd8a72de081262504a78aec1aa251b8629a504394a6ac6282535390728dd5b4146c19aa22a4f5615442c6a08cd8355633369e9155456f6c4434a89610544b1b0e654992122c2a7b0623a4549e82b9aa434bb0cdab2b784546eac2434a76342ac479090cd21adf8a88b0a9a1614f4b690d02ba1a2c4b0a9a688b0a121ca1736cd0d1aaa0b061aa1ec306a090970c478234d508f11ab08a6941434571611ca0853448486cd835050d21cbb15909e96d60d515bc4f44749e846a2ab0861452a821634554d434a75a567))
(k 9 16 0x5453129e3b816a3ba62b785bd75272bb8c18545831411fd3d59c6a8b795f26a28e07f28eb689cabeb3860ca38ac9472ceb7b129895626a504a4828c572169c8a582b8914e49702454b282b793919abb84e4c52beb394716f28e05f466a9659d650b298d2fac1a92c3abe909aa7a821cf521a152494a89860ac96a8e854967494c909a93d2b2314772ce5445bc544b7ace3f8628b7a6a538628d151cdd0524b52d24855f2a2102484a4884a6a21285a7a5a4a69492a22c69a91ece87a94d14f27e8e951216bc87a93524a26a848858bb53cc5047857d212a2a7b061225d858c7712153d0b25c4749a8ab1412922de9a84955f5e44d453d25314775dc53c9e93909091a5d8668c1946a8829ec1a9a5449298ab385649e97942c2cea698aa39aa7880ae53cf91091566a8c357c85853c524a78c62da53cd1abe5a9c74d53131aa589a93d57c4c5512d2b78bb0619662d26290d42c4116f29e29e859460a796a2b81dca7896858306a797f15c28455a162792e2be02bafa478ab13513557ca8ade7c82984730c1567c82ac7d21a3b855a9e8590e14f42c2ac1495fca7b065a842d4f13c570d529e30c53d0b06290d42c3e44d42050b35457159135125186b6a965056f1041863f8a7a16518ee26a0fe618504ab3e41562e4f91862922cc86a163b842ca153c875dc31e2a2b7ac629ec18e185590e15928221d635bcc3039eb6a82b78478b9264544af8b18fe0b698958c7f5f4504acade559f20f913212e84aa21512d24e4b78ae0ae5d91a6aace199544548a88a08d15b49d08d21c0812acb78a591e62856454a96296b4ada16d5bc519670f129a2ad69544c309929a32a5356905fcb7ab22daa8b4655808f2d2caa82b782feac9775a50d2950b02eab7adaa094f1327c853ca68c18ab29ab691a0b7b2aac94f42cd551ce5))
(br 97
(br 114
(br 155
(k 8 13 0xb194d29262d4f292534bb89e94d23d8b2ee7084a85157d69057d9f23c654d199f29539059c8d0ad6458b346a8867d392d206e1dc2f86b06286e17c4783144786ecf8fe1c257ca8ad2b18384525095a4424caaa22a2b1af65d89e97d0b55940d118a305732eecf8a356428c4a8848b123c2341fc448a21acb30359462f631aa791e62ad217d2d2c5884af653d5142c1092ee2b26280ad5050d22a469c2d9815aca9775049e94d5ed6916916961cd197b545471470b3a1218b4d5635044f49a86549102348f2741322b591244b4b165f41ad32ac599d4d57b4245f5635442123d6ca95f14113524acaac6cf9c30478d1594c693572c4f4e1504af86a89926aca84c8c13ec0cea12cf9c32d2af868b2a92b162fa08d67c5aa4a545a35656f)
(k 9 17 0x16b24c55835ade42c2de358238afb2a4991e0b48fd6349a8b498b11e488ab1ad4f08b0598be4990b25c1563c5512962a24f55f03c54d58c376b585fd6353458d515ec5ed4b0d50f15a4b9b562e652c9e8374872c62cd515bc6b0608950bebd858c3716329abd8d60e22b48b2ec2725690d0d52cca7828d4d3150b1dc0e15a417c59adea585058d2d2ac8a5969524344598b4a9252d7f011a568ab5a45a451a962f8568ab3ed4f0ab07d8ab1ac504b311c8705fc932cc1766890b12a2f92e15f2c6384354708d629e858e62c618a254bb216558356af97b52cd1ade3baee03f47758cab11e14f6dc53488899624dd15614a78aa23629c859ac621247b1617d1e2a694f086a9ab18be8f14e4a88478b315929a9c95119c2ac1a22c46ea9a9c85ecd104e9bac58d514d3c55117306ea9ad9821a5a478ac64e54d19914d3c5515ec771adbf17b0ddaa23146b0be1bf5ecb191e2be2f6a689e94f1a22cd690dd16931a7888d54456430e9ead22b218aa6a721ba2346a88f0a69895a4f1545d362c930ab05ecd12ac6cce18ab21c6b0ab0ce15f29a388425393149723c61c38458af60dfa9a57d7b0bd9e2a8b8605449c91a609ba11a23cc52ac772ec16962c2a42a4fd58d4118f0b30dd1d780c1fac896978d950c16e41663f90ec58598ca93abdaa2b7ace08f2ca0cab22bdacea083f4ab0a9534708548b38bf9675ecab1ac3f4708559624248f0b790d224dc8b3931292bb83556d424ad03850d16d32a23c7eade98837a9a628282b697d4244b8a093d29a6a8ca8e108d1c22954d434b35a42d22ea628b79c2ac82e68697d5a4c0a9a8a85dd6d2fe2ded181662a5855ec7086a8b4a1a1c247adaa08b4823ce133208f3856f5b5311892b25a54d52c2d2a785b4a68ee1562dac78f123d7b10914f3024c5650424a491ebe82cd093556d61c2126a8f159c195645092b20ab1bab2a6218f5ec15a23c6ea12565a35b56f54547))
(br 112
(br 155
(k 7 12 0xb49872f62d2352af8c51ea538bb59da12f21aa315514e41095656f1b114617628c2b46e83758b14e4eadebdaa29a8848568849aa212c2ad22b29a94d43412a354b08b10952a41e4b55a42d214ec5946888b4949152568992542b5350af8b4adec58b79a3564d55445cc1672b2d292228cb494e2d20be2857305ab2a33e5eda357d0b1769ca7a2c22c2316af9634f49c8162508cd31261d695346045bc48b6236662cb794d5a45bca354515)
(br 163
(k 8 14 0xd51154345048a823d1516a35599302b688e828db161c1a15b51d29abfac2a5808b12a2446b14d52c84b862ee425b53541aa9e8c398f0cd2b45a8e635431e61ccd16a47b6616a23d894742cc628628c4b0ea6a2ab088484888d115284a31150a091523455a1247856862956688bd8b3b725dcfd435690c3a2a084ad2ca97901dd6d654acaf611d654a6ace21266470d692cec79aa23a534b682d262a3a36633a614ca9222651561c23ae1aceb0aa21bf5fc3f58f11d0b518a28c47a2a195455590caa1a4546951d1a54f5690604b8b3a6146288f4546451d545ab0b0a3a2feb68c28a8a3ad5a960860ac9512447e94e2c25657f1ac2c28a833a4ca2a32a7eaa23b88f68c0caadaa89fa0cd5a42ce6a9a530aa0a1a14b3722c5690c4b3a3467dcb3b2aa8a3a16a3553d5ed6f)
(k 9 16 0x2be5cc5a5610a59692820ad3f4b4aa235ade21a3d47ea1628c2a2b78bb23c22ab08b4a1a2ec2d50b53c57c52457cb1aa21fa4e54d3545350d0e1abe5cc534c095f11e2d2a7ac20c9142b4a1ad580da1e48d23cc515ab090d00d63c922234c515a6a9761fa5a4654e3963070d617dd6b346a88604fd1ba35668d1d22a2c62d4d19512d29eabeb789e94d13d29e272a69aa1fa86a163b823d3513553452ca30315395345453522a4881c54d2a2195545413f41cf3f56309518a17a2b43f49d06c0de7e873146e7aa2b785348f11d0dd2a29a88ead22484549d3520ad1324e88f5449106e91d19a4a88e98a2a29a946b080ea284fd19ab18b4a9a1fa0d6b4a9e141244c08a329aa5a1a53b0e18b356a583f56f5044d54903f48aad235a9e31616962c4d498adea58354b0a725a42d23f45f5bd412920b0ab29c8c5a96bf83556953c670b4a82524504a79490fd2ad9906e8ad4e48aac21792d2a0a1a17958cd1ade3b8b693503356d22aa589aa723f42da454c0a96b793a1ba1468a96919ab08d58c0a962965a541434a75dc29a7e8a693d5a462cb0a725443d455886969272544770a89692122be564a6a726a8564a6a727a8a8856484ad206f6cc1ccc8af6a88a68dd31a665393545a50d1dc6b6fc4e4102358568ee6a976195212564b68312b699536e7eac6a081bd9506e98f255851951955ed1d18f1fa12a3558b1955ed3d5456f0fd27a18d534a0a7229a4f5510b1a820b48a313223d3d23a4a8bd98aa8ade05ecb48a331a62aa28e828d512725a53d5840a6979254fd58c4f40a68d27eb2a4a8c55a50d29d67)))
(br 110
(k 9 15 0xab09d59ca384e4baace292535371491392c61631ade72de9b852ace4c87a94f16f2723b829e6aab24e577159037ebdab29e87aa9a9cace10d5642b258c5da725bd3d29a9b8e2af8c385f2de21c16324d3913d5bc5da6e2964f424459d212ec59c0f29b9672647f1dc14e51cf10539e2b18654b8a824742ca7a90d23aa5a1228e434c49a159c6a8aca8ea6828e6aab21562c5493d52105d8a75940bb5656714e4dd3d0988f559c9ba9a9caf616f1aa3b8a70bd8d54e4b192159c52c9c87f14e2ed7728eb691a09cab2524a681e24dd4d1ac7703b94b535470a68f2272b594e51851cbaab22c69c9aa6282e25bd8716f5dc29c9b80fa1dca6b4a4c989244264b558cf10b183b8a70bd94ec58ab3d58716514e2bed5aee9c9154d414e53c17653c772ac29c9d61c29cb783f8c5ade2ecab13ab3857cb7ab204ea6ac5a9e5ed370991671321fcb784c8248c159ca711d51c9baf61670c6a3ac3ad62de16f2e28e93129ec3b562b21594dc53a6a5358b01d4628bd59ca716751c9baf6519e2a881714c49e85c46b03b8a761cb3b12a689a96531a2ea5f5b131ab79ab6245dc0d65396f61c5bd676654158ca38788b39892740f16a4c4ace0f162c5596f1676241955bc6b12629da961d63029c3b9633c45594d61ca39674c551264060b522cec4a1a1475c4b39632da90a9a17b29c5582dad8a1a2e659d6f171156cc8eea08156c38ee29c16f2748709d59c5bd475b43554f544c90a72ce2caaf83b82ad6d59c53aa201ac772ac58c53b16c3830ab19e25b45b57d1bf09d29d8b59d4d4e4fd)
(k 9 14 0x1411374d4a4a120b591a564a6a160791dc1e5371ad3908f04c94d2ee3b93703c8a14e4c51ac26e5353942ca30cd09b967564a382eeb78ee25ca3a968484b8b38ee14d2ca85a6e9c8da07750457c0ee2846b126a6a7251cfd0a3ab217a292caaca2b25d41e56531428e4e5653f40a14dc469675645953905f48e8f225c935255f484292468b39462be5bc4e49e94159ca39fa07752c4dd512b21693f4a8a8e28e2422f83e853d872ee28c751dd0b0a894f29a7e90b05349c8b27eace1fa5454714d13d42c264a6a6a9b8d6508a68342b489119c3babe14608e1dd7b06711e17659c7757c8d0a4aea272a693d42cad1211fa29a1b85e9591021e41ba6e161212a381ac519162f53723c4e4ac9490fd24a4d43e9561514949a8fd57c57cb997b08b14a2ed670b49674844d490ac61674e4f561c61c654baab2a3a9a3b98a11d0a72f69294614d495690b4a4a1671ac2a29293d2ec61cbb88f26e49b4a12119c4b93aaf851c6b0991222944ea4a14d5ecf52a432a504484b4a9a8689e9aa29a524519ea85827458c59d5948466a9a0dead216729d632b2a6a1a29e17128cb4aa235658d4d494c5024c970b1a822c63347aa9a544a761c20410221c431633d54d29e18aa88d653829c43ac65d832a4f4bea82b1adeb38475511515349ea8e053ac6a09395dcfd344f1))))
(k 8 14 0x1a5513f46297a0ee4dc2723b94f1594dcab00ee4faca6080571ac772ac594a6a6e4299205ed670b3aa28e956428ad3e44fc9b8439371375ec15643922a88a795126e9097a6e85457d1592a2b784389706f10e9b97a7282de4e8a7a1abb818ac1aa223a4f561169435671692722dea882147eaa24e4b4b0621a4f4a6af69b85845848690a23c5a54d27a9f9512de53b0e10a4fc7e8434851fab4aee0a8a3a4e4a68a094d4348516f1724e4fd59c09929e7eaa24e4b485655127229a4349ead2c984d5811415dd7b4dc571c70852d2c197b0314775a49f8991fabb8a695101baa091d2722b8d618a4e4272359ba3b90a0e55449c932b384f4a6abe27229a4f47e9775a5930a693d5a49c9515ed372ac53472810ac39675842447ea6ea887e89b96126a6ea7223a43429a4f53721a5284f4bba6e2e45350d3956921ce1)))))
(br 101
(br 112
(k 9 14 0x11519a4d42644e4f519a2a23d41871dd514d51d1352728a93a08aaa25649ab3a2a25a5311592d2bb8a093d1353656304298945436427456a120d915abf86c946a5a6ad08a880be4e8ad3642c66e8519da13a3653d5453515105dcb1b3a4e98d4d4544aca7a8a93206191e2743124e84e98658d51454424212564c68a32746ca9618658d514d4c55bc2f21692348f4742924e847a3a179474856149e8ab8bc84cb0e2de51828c9d11eabaa2365350ab8abb4228c8eace157146b39791f455c1fcc32c6598668c31322ae58cb798714616cb5b4a61cb49b328e2c65ad8959c8d23c13a244cd1b255a2a1352140f2b6a7236423a5347f06694d4549a9b2558a31152120f25e55104699a6184287919ab191e0a89928e819446b6218927246aae5c4518bd4540a361d514d49d3156104da962d2b1837058d4d11514aa3ad21463654b61c28c60d6914b26c364505695dc1b2a594158d6f2ae31a26c619630b1b0a654c6ac22c65a589045ad21b2a5a62212634564b89b21b2585574d41572d2d29b21363120853658758d15534c5109058d4d3648498a2964fca68a6b0a4286ca6a8e813a5c5574d42c259cb79632742958d10aa08534b098a19752caba6a6c8bc96129a4f42de52ca32c632a6c8508dd634634bb9852f258d57565152650d)
(br 118
(k 9 14 0x1571a74c4242d091d27224218169d4b05190969ccaaaea4ada14928284830cb32629ca1616d2ae5d4750971212eac38ca88d55ca554458c9c8212caaae16ab18fe0a6ac6d38a6ace51c5d4212438c328c292ca91aaba1614929a4e55709ca9ab198a0524c3655970c510918a6358758c18a30d972c61225d451b0ea78c3a8e14658c6188d55d5123c0f25b484aa216a42433490aa2b1858d51151424544a313d2620872c69aa125a9021a152cca84256d50442498aa216d55c5e4baa96071cca90e4ca62425514d49d5bc091192a882d4a318a29e544bb4851d0648bd5944285950b2da544a30a32d50900ea278a3304c305e9468486288726a5a861cb512130c1549f9633348d23c1922d5792ce1514d49297530c33ab6a123349d584424b193109b1672dec2a3a53cb38a790a29eeaaea1674744d8cd4941854c54d2ea1952ea5e51d19a92aae0cd21492b1aa88c28b1a7a0a32ae61832aab97752458d414257542c15161d632de2ae23c2eaab9511573251d1572de1752de5eaa284b3a23a14f5d4a8a125085356329630e5bcb5aa20caad6614b1aa2535574c535029a5449714d2456305e4795354f30c2ae59c5fd635353102c5491630a3186655574d575424c53c414d5d4485633242ca5b5570aba6a5b54b14b0628a56254d485310628585574d49905a8aba6a51c8727e1353c49089d264c94741dcb284d946161474ba8908bba62628bf82d4bbafe28d6d2ca302645574d54b27e29658d414250d)
(k 9 15 0xda4c89d14d2a414d59ca91672ae5bd514945e85a94d0b3a7a55c55d4d3d50b0a8a3a2c20752a567494c90b4a9e4344d85a54f11d21a4db1219223a53c3d5212d24e48d09d2de4349b5b429e92846855ace484aba3aa89e60a7a3aa885e54f4d426a5451d042a3a669f209d11a166b1a6a7a852ca095604694127a4e9320c526c3f956618ac8ba89e8cd56419a9eaa2559f215126c26c9e9ea79ade24a33461ac24342c65454d0c54d45440caba8ab1514949a9368e86285358118a9a9ea19a0a9275250b3b127a82658114d58c181264792341325d4a894d4c49d21a9a8869352a209d11a545352ac544b19632eaca97f30e17158da526a2e2a88f2a698a618628a797715726d1d3ccf136418a1952cab3b0e1fca9146a8a3a42416aba8245352eaa8859cd92427a85ea121b261ade12204f13d5b462ac60ad2455127e7c84d9f25649a8c516d26a3144358c9f9092d40489f2285634d44c459c62a9e30c47466ac6a89b226a0b195161cb786e4d8a6a1603b86e4d98a6095613d5049a9590ac956292abafa04cb0e1fc5f149132be8b68b8a6ab7986046ace2ccf5013c6313634e5dc7f5f4aba627993a1821575d490a62868ac89a8b51412b2c6ac6484a88535591672ae7a962152564152b39592727a81a55904caea544a09524e5311412c24e4ac951055d755451d424bd17518a0875d5350b095206090eaba6a10ea8a3a79858d0d059d575d50b11d0aca9a2aeba8eaa882ea2a2ac94f12158c79534c505bc792445bca5946156284a6817561d311e4993644c9612eaca97113e68ca88d1ade2deb582ea275952846296f65d574d4c33c4dd)))
(br 121
(k 8 13 0x2b25058b2921fa2e48a90d28c28c4e9ba1375343d4fd05594a16f22c3f845aa2474e105451d24a26e9ab168497a05856f4f48e9c209a82045eaceca92562d5119555cfd2e4d914b14b292908a49211494e4f50bba964e4a497b4242742c25251d2d4e10a69ea2ca8e9fa09d55c4b85587904eace27809d73cbdace8e90925c08d22c9d146b7b16a89a21463041025447f0b6a824d4a496a0f25442e47e90d22ca338465ca885c91d2a2b781b4f51da474b921acb85f4f529a435b30a5b2e32ec5ade14b28e504a494d3d49290d61c8b07e9822d44f34487)
(br 97
(br 112
(br 98
(k 8 14 0x2da5353903cb0e0a6a7255c5844923c2843c932b184dc4911d29a4c88f5451505a48f132a894942429a45479062d3711e488b91372c22e43169b9611723ca2aa8822a3c91e0bdaa2585154dc26aa5a1a849461512625347921a047ac22b55142409523d1521aac81661c561474a6a92668475632a21514dc5c85850929a8694611a0b8b4a3ca9a0e61fc2056f474176535630c6ab258509434993645344d5090e49a55651516d26a5346ea720a692a13ca31590aba9a4d53915929255d0923ca10a69613640c5b0ad098d5353959c564348791b21575250933417a5191d1954d41672d6c59711892e2b78c4ac28e8b796b30a5c4ac89e4c88f0ceaf662cb697130a51a2ae18654bcaae34a478ce9320d61fc3d9460518f23f9575341461eca1192079132b7b4a8e89ba6ac78519350a3534d95449d)
(br 138
(k 9 14 0x4e88d0f23f44789b94d0c28f2b0b3a12a5343e8c95e42a44e8d906709e2443f8ac9692de6691e14b29abd83454b2d60795356b2da584bdaa252c6773c14b73c7917b296d38b49514dccb8fe13d56432a62432a4ea6e3121a2cab7e1d89b544b0ade51853d3527a09d19a285630ab13a13c478364ab13a33b0ea68b4863c64ade69ca30a599163cc393aa89fac5862d630ab09d374a68654c291a3750d5640955347e8f2564a6a1a2e44791a3741594348d1ba24b522b26e8ac8f2cc94d2ae0792544683c9522ed8706eab28487e8a309e1fcc39570aca6a2b29eade4e8be27a079664849460ce9922b26ea6a4e45653d2747508d05659919c849462e2564ab89eade14d4344f364a10469fa0fa2542049b9ba234a314d2a42de6e86953d0a32f61fcdd06eb2a4d4c29fac59790b1851b166e83446b3259d275512642965bcabae25e45e4b685d89d2f22e59909d0cc93a28cceada09d63cd4af2b78b88b594b2d25ec5ecb48fd5bd9709911e3f58762d5118f18b1691466756f5453d0d91792743f447b0e5a54d0a919a2744885a4cd13a4781fc8d0f2374990dd2f262ca35851d)
(k 9 19 0x4254162ca482643744e946a896919a9e8848cd434187584550f23325a4a485848d2743c99a4251d141059c9b8fe61d8b2921633f4a8932a682b24e9874e4b785a5670b499a2a46c8a69fac58434d92656305a4910cd23c6c84e8b5ac251b16265514f41e41cf30eb3b16a887eac61fa4dd392ae19a3f42b45acf09a573cc3ace31e2b2625375bca30b78ab364fd0fd2645ad49544585394f416958cfd1632650d008f3f58f5bd5103cac28485a50d2a4434584a490923ccd042591109285512ae4ea3aca862d512c655cc09391632d21510dd2747f1672d658cb4b0ec585458b2d2b7a7a2de1515bc4f4375392758b3f42ae6690903cad27ea3ac292a163504a48122bf93a13abd830e4e99762ca352c68432a4eadeab8b78990ad28c2b44c84dcdd28c9102258728c55c9b8c096b324c695a54832e3f96b18732e51b163465bc5193219d0a32b56f019251aded2b2e1ba634519321922851d63c3622e8b595a265412755103c89d1492a2c386e9a155d610a08a11ba5185ac5ad875445093ac5a7214b5bc544ab8192c7aa2b7a3a0a158c142b195718533a65451aa2b78ab84eaa2cc9320d5ae2a58b789d544b183394d14f29a518a78b894d52ca09512758762cfd0b18c3aa2558564a69612650d18b2d6079264648a1474324a095718b28462d513f49d0204ab146c597a6ca6a0b94d49e94d05486e8a14d5712da5049e93a2de518468a30a9264a48564b3b1630a4d4992922849d4e42e28e94d0a689b58c58cb7a96c589b8b909c9025249d28c4f40f24695629a9b82b25e5351e43288d27499364f5)))
(br 110
(br 126
(k 9 14 0x1635345340f1625750c3a6aa8a62061cf15c4b2a967a826aa89e23c94629e2ae9894727a0fe5f4c396f50426a50452ac631e98aa218b4d4a094d0529954d4a0ac621aa68a55d4628ba8a8b2a5c4544aba9a9aa622824f4f56249d14d1651a95345fcc5a6a4f5630a693a4354f0a69ea1715f4a68abb32625751512ae61cabaea31edc97d2e2535894d531304990b3835a6a544a521a16727a4d5632ae5449d0c38cd14209d12abaaceb183165954158d4b05280ce46b16c38caaceb1aa25586553102049d58d410b7aae53cb1a6a2ea2cea085d5674f458cd49574d5711572824f56518b04e94a156b2832a6a58b33ac3a6ab1861c2756f2eacaa62a89320408fe61d6306247f30eb193a2a22e65fc644b397f1ac62cb3b12b19e219558d0d534d909a8b6aa2b894d17114d58c2a2b894d5b5871411a732ea88fe16d18758d4d058d4f5c4a6a6a0cd58d4143418b5040da1cc3f89d62d515b42fea681fc594c2a22c5aa230e14a5d89d505632ac18561cd382ad115b5511632ae9a869d6d1a75442ceb88bab4eb1a82b799203fac6a6859563544314bb0b1afa16d5f4a0b4e0c28d698561d632dac5a9a4e82fa62d634d45f5410614911ea295630a54c54d3c539)
(br 96
(k 7 10 0xab9e226e598bd8d932e5ad8b21a0ab29ac38bd9575ac4dc63c28d753c47917b2ae2962eaab942272be84c4b895928d5165c4708714d1e23c83c84f1f42ac2ea2f62deabaa29a9e2988a594d434534ac89b89d1512ae32aea0494dca89125345d8792ae32aca7d936189122a689a91155c13161caba6a254b2aa24850b)
(br 86
(k 8 11 0x1024dc5b4848f52745849b9760a8a72b190923a524f109c8c92125449c94b1d4a68f2518b196d29aca9351325c4a68f25ac9d62c2c6789210ba95128cc91412ae848a68408f128c29a78976468909391414242041e49d0baa3a53cf15447f59c1ea544ba935274668ab14d14d132524a514d149212408bd132ba9e29883c90904e4791395d4848feb68a68b28752fa42466aae4d88e89c9464244885d44f1462ec4887926c22429ac29952ca192265751e45b56b1fd511394d4fb)
(k 9 17 0xfea8b2a5c49d07f2ae6682ad5136413aa88bd0a52a2558ce08954461d090a8915242275591892ca5d4a0a122a24854965c544b08a8975564274baa92b584d57504eaea584951023c8338ac95130e52cb3a124e4504a49591549caea0baa7a78aa22b22ea788b3a1a848ac8812724eb2e13606614c7f0761921f8f2d38284751ea4543c4a89394d41da5657522a3d42a2c48791512aeac8909510815d5496549d1510b110227450aea45442cf51512729a8aa131142b994b2ce8490e13513aab92109d5442748482a8cc9094dc5d2ea7a88483a8b109a93a284815d41d462935584f15c45444d42a80caba9e24dc68961544d90a89e29c8b28a096d2b24e4ba94258428ebd9571512ca585872da408d1424bd1872da0d92f46703c49c96d61c18a789375d57309d06288d59c275574c4acaf65d87a89513a68854537062b4a162315753c426a25462a625b44d4bdab24e8f2a69461ea454a889109ba724547908aa6e435090baaa242409213ca091a4d4f518a4e8294fb2c6434167274f50ca94d1e46887d93117c86936bd82e2595872ea3389d0ba89d1fca52d626e5c4a69751595bcb08f29a8086ba909564c51311372ea5bd59544d90751ea3445282b24e94d3d42ae8489e94d1e4688a526d7b0ab89158d0b0534a313a14d28c755d407f534d9295510ab94b2a2518910f51593129887d2740fe6c8912942c6488c39460ac93132a3391a2a2238544beaae3f93ab58ab8d2ab25f42954d04c4651dc5bc6d28c33a368b08ac97158c5c4b5aa2d29751a52eaa69b21ea1f41f58b1f62b2534be9514c49d1e5353c499))))
(br 108
(br 120
(k 9 13 0x54454418a1e45292ebdac6d384d54b29a14a12e6293558c14a275a7544ab0a50a55049e8a88a584689d5458b4d420446846ace51ca589a84e84eac6928c5544ab025c350a513a204655042ea328baaa28e82ae58da95d4b88b8995545352f42f259c102b88b497a1ab6a2ce51cbcae2204671f458c59d390bd4c4c5023459d952f25c58755c1521e5872ae15259c5098b19d633d418914a50ac65445cd574d54d3f405147462aea3d413aa8a6a14f61cab83449d49411a3c9ea0d12744d4a58f262a9a07eb0e4e4670691511ec9d15707b11a4e84e465032a6262cceaf6585514d41fc4d4a6aa26297a5181368e90d2f42825e898a3a7e81fd5114d14d694ca8a68b1a824c5753f4a50a09fa2f608d344b89fa2a54d17b2ea0df96761d572c6a6816b1f4a9136ba94d4c51d14d0a6b0e167142a69fab1a7a7a81fa275635049e83024e87d2a54d052a8253427452a3aa8a4a16f6041e58715914d1874f46b58c2a2c393114206b5c4ba9511427e8d59752a2a694a1634f42c6b88caab9592d658cc585accaab2535311427a8b1a1a46838858da9055234154710ca3597a2b25bc32aac94d6fc61cce861d3d4c47daa206059d55c6b4949d4d499)
(k 8 15 0x51cab94907eaea544b281562f56b5453529a17551d0d4c41672f5510352b8a6eaba6a435090544ab2c2628544bd4f429abd8c50669562645a43889b2f5514941325d57b1093150d15113729aaba6aac85648d03fac6928a794111a4f5671351fa23a6484d8d2a6a4f432aba9673f47911d26a5049e817cb3ab24693ab781e44693a26ac68ac8605594d53d4dc4d44d45948d0565352358d0a594f594cc9632eaa5ab2332a48a5a6a8e82b24c49b5ec565352ce9e93227a23a4f49b30416f316ca93d11ab18a0846acaa59fa5589b89d13530411ab389a97208d504172b189d52cab3f427aa094f2961424f4b38c893ac5864852ca09fa4f4469672ac59c9d5bc6344e84d5634f537265710628339fab183f56359c234df8c126a0f22c6339fac38284b398d26428cbdaea30537534f5))
(k 9 14 0x11246a9abd84c84686b55d514745ecb49951220916554110b0c12c64da9a8682ce9c855c9d28c294ca8ca84889d2953958c5a54f5340a92b2b1a9a8698a4f409b485591635042f6b18bc9674e54d14b1362f259c1527eac6a6a3a2b21fab196f4f4f514b02fad3af63154b584274176b19fa33a3f41b4a55c40c96745c9fa34a32ace8b955c59cc59468eaa21469e83f466ad20cd5a4312b3b2aa8814a4f48689d25ce7af62e662cb48624caaa25bd673f56350428cab8ab9513240c5aa2b3ac6b4812ebdac62d228d516254d4942ee584c107b2a44f45fc4693a11e1e4c113c2445482a25c93a3041e41acf12a52519c1362ae5b4a888f1ec790470fd18a1d89e4b80f64792e16155c5695212555c5852109e25c9d1513f5950f11732c6d39512423f5651ea0a59fa928f569d6f0235213d47e9510fd15211e1945c8f2b2b0e1514947a81e4b9595571630a95444e4b189d2a24685d8bb89b28c1e2b39522747e8f2ca90e0518da3c416523d632a26292e5e89c8316b3a42a795113d2a221a274a35b41e29c8fd0a909d3f4350bea729eac6a68c0af6545610c92c290864a621615b4ba96d52cab9512eabea922a29e81f54b2a22da5d4a891e3f541054aa24849e89097b2ea55c234a3525950a89f61495448f05f5635453712527a524f105b48f0fd2558516d2825bc9e9ea163504a8a4a0a88f63f8a31fa2223ed575d5a707f0f27d88d1423c557146157524a891e3f59521c2a4bd09d0ba9e24dc60561324284ab9755254d334ed))))
(k 8 14 0x1f21e49d1724d8c65dc29255c5c85dd614fd6d1612da4c4b3aa24389f9671352925049faee07955ca885aa622124fcbd1651574d4c90ed17a5444c4a92141e298855d514748495a1927e90e0a9544a48b7a6208110e518a6982648a889d3e42a2304baade06f55c5bd514742dea8937424bd26cdd14d2ce26a52429262935565770869324c4a688494d045a1a5bd3115c504ac82a278ade9889b881424bd1f24d9b202149aac2b98ae1fa4742156121ab38a08ac9495a41725853555c9faee1412a260d6f0b9aae1735853914d4fda70a494d5ed3709d172ab91d27a564b50a69511ac4dc584aca1a4298a2925a47e8ab949214a50a89fa28cc906e90d23a428215574d42a2469690a26290210a14d4fc8498a4c8ae14a2124fca898a379362925349b97709e99a535871675442744dcb0ace5ad3905cae65444dd9355c5849e94d0994353f21ce1)))))))))
(vacT 151)))))))))
(vacT 145)),
(brp 145
(brp 123
(vacF 123)
(brp 103
(brp 163
(vacF 163)
(brp 171
(brp 157
(vacF 157)
(brp 167
(vacF 167)
(brp 117
(vacF 117)
(up
(br 177
(br 71
(br 120
(k 9 16 0xcd0ceb025e4c29da31a3357102f6dfb6a1af34a52ae234ac499559c2f653af28e8ac8d298f475310c2a1221634cd2af211d1aa2c597494b696101a26a9eab6835458ada92a529f830ccb9713127680d56e4b895f334c49213b42ea9497119a7aadaa482c4624ed1ea1860e7b1230d293d5215b42342da6957d59d254e42529296b04a4d5129494b312f29db50d30cd1ca14a18e598909426a85d46f31a628c21c1645951aa2947297559c6a8e534a294c7ace9c8ba8315756bd49129495b31bb0c6b7ed98354729755647919a2c41a6b4a4abf986068afe615592d20a53046ab128e8b39752fa334588654be97559c669890d8986494b14a418a344608f24bc668314608cd29c5290a362494b16d41c14a4cd2924bc24ac899d6ccc4866afec69ea0e519abd86698a142334d30a89ce3346bcc7986b58698c798930a634c53b47da62a688e8929660b925cc30f523a2e4bb0c1161494474618474a12fa60894a4a43831230ccb0adafa60a122e45c4b0929494b15d411a6fd9d0d09bf36aceafe1aa47486b0a0dd99767549086b2e64d855ac11a6a9f617f53442cc4996caab21af30cd3820d931e521a6d47a8c32627acc9b7e21657d9f0d09721a12a45a8b2152468f56bd854bd35)
(br 112
(k 8 14 0x475492fa4541ca568b54d45ad4d09aa52061afa728bea2a46a720949ca4554d262c88a49712fa0b6ad63b431abe9a52d261a52a682fa5fd4d4a59f06aa7e0d506ab8261a52a6b2266886894a7e5f4312b686285388d4557d4e45f46a8cd0e54a43d42c43c9a53942b4255896fcd108d0c72543c86394e33412a3952930d950a131276a9ab385849ab1a32abe8cd0bd846afe61458a72455b519a6a8689911672fecaa520c32161a6dfb2a3ed7d5344fc30aa899522aa69354355911518526a454a9032aafada9c8b6a6a5a8a6829d854d48e98e2721b556466a2a4749a85657b30aa69aa26a6bc32a3351523a4d5a75846443948aa9a584989354352f)
(br 118
(k 8 14 0xc8a1ac496505498e2e4644c2afa584654bc96724a6442f2e69912fab6b4e978b08c486682ea5c97e59d891422cccd2ce434689aab6a524753f058571334c485a9b919557d210849aa1296e411a6ab3e66830466a52585215b435e65c63986095332699aa0b5142314c35c432e61b12baa9234e0a8b124ca1a18a948a497d0c89752ce728698c54852930c7a8a90c72fa0c69a6618a918a9499aa6832a5c97d054a1217a61a52b682946a8c7abeb69256442fa366c48be8be97e62ada0c35f5250dc9863543d46a9db64434c6297b5f54d59c59457c6284a4b532a3156d18f594c31653d52105f56753418ac98ccaf6b29610a91a757c69cb08b399f34e2f57d3156d4bd39018684a52438b69720a10f2624c10569ce1166a9652d40b93525b5292d4c30c13122da624b54742d46181869496a304474a121d095d41bb342d7b02624a883125cb9a3321bb6659f34edcada18969d614bd35)
(k 9 14 0x16a8e8cd4fc9a89ab4e0c15357d14914d59c2725e94d2faac8b69492fa908b297516518d30d4d29266a5205348d564908b68f29c829aaca725d42b4a49752fa909a61393124d5a512126a5089c94d6444e4b112a484c4ad224a4d4908ca23a3cb6a23acc8a6afa608b2833e9290932ab69754a45b5491690b697f5a529534cd3542ea2b44e4ba8c09755b56b1f69a84e4a897505891a5f5392d4a898a3053508d18218abea2a6182b4172b59829a85a8c543531090b125642c231cd12f297814a6aa4218258434cd55654905e8d1182d38d50a94354d0caa5e35460a6a8e9ce199494234a482fd6d4e4564baa6a167624ba98d5342fc5a8cd1a62b82643c88612c9730c292b48b29512b2624625692344e5910791892d45b4a89892b24685b539645a714905f91a2c535665090c30c4b22848c53146b56462b7a34cc49862b2624f518d0b3ad2564c34954d0b697f425350c4a5e10b2f45289916d2c59115932225e64458ada36a6856723456459cc10cf862b76b697f2ce468b3857d9f31ee98b697b6ed9130d395f415a322848cd5946347a8bf99a9282f442c59cc35f5252ca9c9311895245f45fc5f42c57f30c0fac68bd4c57518d56535092afe1252c59131224ab38315253349885d5af19519f2b2e09892f6bf8dd8bdaeaad82fc66899162e0b22035afa5d4bd9893146c4ba98d37a6250b0ad34d6730d4d4a4494ac8ac8b2a528482d6b294aa894d434e5))))
(br 43
(br 122
(k 8 13 0x12526a12f38476a7223a4d4b68b6a72d397d0b6b126342cc4d49c906cb829a59a72b389c94d26a9a9391625d4909760a1564909a63b84e4908f2599320b6ace9c9760b32648e8f24bc9094a1664d49536466b6a159042a3a908b119aa48b6a7210956497a6acc97d3542342426a91d34c628488474a6932494d30910d5254509763b8468c5050ada42c565352ec830a6b122c43446990a12213523aac92134c9907916a2c4cb29c534978314831866a89a92f4942424749794e2d45c9964b84bd355f4f116d2ca0831667292ac68418a7334b708b19a19a419aa0598c514290ada9c83145ba42354668b68cd0c53b575524494425594d4be8618d10d3564644bf96712a24a589ca19559c29c2844c9863c89296278830d0704a9662c4d50a72dccd53529)
(br 120
(k 8 11 0x16a2941222953523a5384d4a69622ea3351d0b11514bc14e9aa3a41a4a4749a94d11a418a7109172be95925e9aa722a234c26a8eaea14d57c698b899729c94aea9a96214e97a4a4c821c669753b42fa588ed49424a314cd0b129c528b33342a4ed18a61a9a83826a4c85089930c8e89519a598528235253345449aa3a418848c325cd509a96a04b9da9c8979751629a9720cba6a5090e12f4d4a72d42c44d48694e5484d50b1aa1a759c53a5e4ba120a71529794d05aab22e697a6a8e8548b510e1da3949a8870629da1673154d4849730ccb)
(br 118
(k 9 17 0xc32d4152448950bb1a64c88d2fc32c234d5484142978b50698b52cc5349c8d316a61ace32218694b2e0528a92fc689762848502ea59b1219712567ca930d290494a916a9c9728383586396111a1520c92a46992531c72b224a4b305998e1c28692900da9aa722d48d2e4bb2640aa3945449c8b9294bb18911a5a9964384c4669421325c85089490a058539264b91314a4332fc1ca508b50b92c24a5072cc2cc5f89934c29431c9492a6184d4988872d45d84d4b51ca509963f84c8cd08d2a4142a89312724d446811a9c96a4c84e4b532cb911d0a118a23e4ca5e2a288859d511ca2d4cb4341352e45a88d2cc688cb17225567624908cd1ce19a41c65986948314a889559c4e4a89732ce978848c348428446951334d522c4bc5fc4a4172b3a22c482a5112428e8d503146ccb922d674bc6b1392ea484fb026a9c9721728e97630cbf03894a23a2e4bb05c91a16d30c59d3926a9496a6592e25e0c3116668524c7952baa0e172534a48a69312a24e56725e25266a2208d0b65484392134c99043494a6a438a532ca7)
(k 9 12 0x24a6396126a09a90a26565434468a8852a6a19a2e48d354099534c516a4d426a264a8a1a5c843494a9a4d5311523645aace5d42a28697d2c2538428d10b92c2544994bc8382ec830d92cc4b8b53551d39c2ea9a88491a32259c618a526abe85b9252926685d44c8b38a5166314cb30c98a9a08b49417e528b508b2ccc306452f2945880f2be94a6584184692e5f822d5117d4d45f4992cd093544942cd092a25350d3942348497910d26a9483954d2624559113f06aa3aa4810653830ca74a5951aa3ed4d3344c40c4af24257d455390d50439ca2fa2e642820c95625bf344428e521c4a8868c729c1ca94986ca8334d53ed4d59c18a39430a6a8334a70a712a61a52ca8669f6a684a8669092f26a8b9454394a890b0a76fcc48589960791421a63796620c654c28d129a4d48b3550d5641968a8a8a3a2f24c8d116a2ec53a3a6382345d8b559c22a474a6ace458b691d26a53477354654bc91d0a74d5611591094d40c4969302458a76fcd15350d4bce1))))
(br 99
(k 9 17 0xdf9a559d1d2b25ac37486aca1da0831764c8b7053166528a70528d514ebc9b28e82ccc90a717618a419e292a5e19a4843343f83fabe6c8988908d330c1822a2304fb47498ace7382ea909aa37430ca71a22cc429252a4494d347430cb5a6231410a53887126314cd3c44a409559c8f95205f14eb391f166949861a7544264d30b325229c6698a989da085434434d91950c304a8ed14a315a76546aace4bd5104194e30c7699a70a9a19a35415234cc31aa0d330d71312ba8738b10ba9da0d31dc539ba618e10a71aa1da3c5293354d03645694e66836a69dbf0c167d890c157d212b28ea922b21af4bc20e3146aafa05392662a5e18659462a42b69da0b29f66e8629653b469469859da50d28e26543f94a594ed0d3354c30a11661a25acc5053895344b59ba3124bced3854d0b12ca565254e4186788e10f13041aa304c30a731265c60a3a24a4a4608b72e424a3045c9e25885a83b5af39c848f10b918639c7698243aea14a2cc3ecb5a3e07d9b237470932538848f11ce9486296b1ce60ab21ba32424d1f0bb093176788ee1263846194e0b69da498770f120cc14bd35)
(br 211
(br 120
(k 9 17 0x1715349c8cb98d4d4b10baa6a2a2a6a3a2ce1a24d4474e710b2a24d4a529c494ba94d0b51522e56717b29c9a9269782be58a9a11d5d535054a622e49a88e81226e8ee2a418d5ec8d2162a4a7534c30872ec2ce4b8bb14e41a5e07298618929c979673d54d0c4ab24bd350b14953926425e3349312e25e17630c9a90ed7821abc8699514948713124a2e48e92eb38fb08717217524a508b919c1f6494953349a8f51352e4670de172439760495355d44755965c42c2945894d315671f64b9061ea24a4d47a8a69354bc1f45a8bb47414a928f530ca10849266284d47aafa4344d4a8a3a5c8ee1da3147383b4c52a25349aa5e3345348e9250b108e9896755925e9a8979352ea21a5356742c4242c4f519a629062ce23a4384a9671623343348718c624930b116d4746b34c42c6683354d5d45349ca4a29234cf530ca73042cc1a62581a2529860cd1c4b324c0952942b24859d2f27a8cd2ec508b320c6705d4ac92165cb38fb20c3d46b25c14a6283c9661422ec59a3a00f2ac921264d32cc5d9ea0e55344755917529a908544ac9392945da5e618ee6a828448966024259c8d474a92ec30c46921162598ee0d22d4cb8162429ea2342a4c319c378549351971dc378860b51529790908d18a7a82e69a93129a97921162488c65384a4a893159c604c898d14e5e4a888595159d2f0314c35345c8f54849714d060aea8e8a48a4ada468b3853a5ea888691d42c1828e95914e1a1176b99314bd3521ccb)
(br 134
(k 7 11 0x66817eaf9da1aa70ada94865c72abe22a2be34d8d6455911d5441ca314ed1f6053aced282c55b39459d5116b32a8a9c22b65451d53436415123a438a50b52a25c95a354e7060ada0d52e465cc1312438bf14e8eaea4bced1590b6a1229d2f38535)
(br 148
(k 8 14 0xa924261a9a05694e30ccd18a2b29a9c20588bf5f42f22ccb3afa61a7208d0f261867cb12b23b8bf30c6698a2fa0c49916cdb119131aca9862fa92ace0ba9912b4608cb30d3153417308765dcd5d4ac8e11594c53539429ab39212ea0a72ceb697d032a5fb3e484c8adac491a24218a2fccb8cb8c1196d7aea32a54afa908cd29cc882ea548e52b4bf12118932a6457559c12a5d567322c6a9a189322b3862ada2ce645254e4c305fa72054966ba8ba872a9a2ce9c95a304c300ca459825fa627381862e49a8d62fc9317529a4d42cd970d318ab385c8cd1865f9162ce3149a8618a11725f86b25cd53b415a9085b5210beace67c3346354d2faac9216fc8d057d2516e729622da25415a1065b9ca58829d4d3350b175015a588ee72a9a0a6ace56a726183226254d2f25b5392421162cc166534832dccd354f5)
(k 9 17 0x539ce49424a19aa482d57d4e4c3212769350235394549a9c20bca3aac839d1d24a0b0a3a4259524a7686951d4c5510589c217e768b69593d45f5254e43d41f629cad182738979c20ad997475751612a2979da9a97208b16a7084e44d4e53848308aace166182b3a3a3784d49308311618d1d2fc1c4384791a61125d85ac57c4e4e12a2d793524aac97519a485972ce5d88e97e4182e4a68a51946e8a69355f42face84a8a14e4a894926a5d4a56bc2f0ca96d4e432c34c669752cd490b14d59713f0a89325646c8c48d925490a9a2fa534b6a72b38508cd21208d1427697230cbf22c1c4334e11061823346b24c6705f8b310684859c4a8cd322418535912cce10254b322c22c4e4a49350b5a924d5bb65c833d4334c89f65b8564909ea24213926a7a90626a7db2e2a216d2fa358834e46441ea688c36cc7d87a8c32554d59c1392e49a91d212768849ca5f92e22a26a5a8234c33645f414a5f8b215a3e8c885f91a598564c4a9a2ce2cd39159524c3394624bc8584a896d6549a94d4bc1ba9a97d19d5355914d59c5648a91a2b2535913842f25258d1592924d4d915926a5f5092421895ecbc96d4e4f51dcd5))))
(k 8 11 0x71c5f82a46694e21c6b0d514e1c217e72a522e429cf120c19a768e12ce29c9a9c23b4b90988ba99559dcf0a6ace2fdbf4a42fc5f4a68a6b2ab38545675e4629aa4589c8f51ceb691d13926a4c87692541d9902648b41c5c9163ec7a8c325cd506192e11a152c892678841815a3590e1fcc32f2be9670ad30c6a8e724c5348f87397e2724941da384a95350722d2967c5389714c5f84b8a71ac3d4728f112e418d52523c5090948d559ce111d15b4d4b924c71cc30ac97929c1325398606b3547892614e3c4836fc1ac4bc5f9060c894e25c6b71c1ca848b91c2b3b66bd8928b6a721da9a822c5f0c55b4928f51ba9c9353847a9391720b52c53519acc9066a819c439861352163146691d29c831251aa499e21863d422d072a424cad12e29c29cf55b432a9ca4a10623e15a98aea565354a597)))))
(br 97
(br 166
(br 148
(k 9 15 0x5082c53534c09511aa58cd2cc5188f8588cd23cad3942f41e45689097534cc51351a6708b3860b02142315210314a924214a6094217b18a6051f18ad19952f2d98bcafe3caea7681429098a494588d519a0d524ab38cd34a6083046ab462f659832ca1146334c52f218a354668bd2feb3aea78ada0da062942699751825e8314a30c53341266a9a670833a9a97a06b15d2f263477284d50634d519a508ca97d2f2629a605eaf22ccd519a2fa334c55d4f117d1a16442f65f4b4b7ebf85fcd11812fa67ce79bd6ccd1afe47b3a21634d7908d37a38469ace17f2f65d4bc91e1bf5fcb997928cc504693232c0f22343b8bf12a459aa0c8b02df97f17f2f6315bd23cb3395590bd0a9314708628d3071304ed0ac8cd3142b29a8cd30464466832c528f23345198aba9e20bd9a6328951663143222357b17b4d41e4624ca8ca234c528c0f2528bf97a146629963042f2a58235a1179314c4ace5d44d4bd9a11355d5912b4e54c430218152d7b34c0525191e4d518aba86a84a88929c2fa5d4bd91e354a104f8d2204ad34ccd0a113e1425e8a706d31427c408a73340fe34c28c7118a5b4bd0588a318a66a92ba9e20f11671664693208d2c4234c08d32652507932c0ee23cb38fe08d16707f5f4771acd18f219a59c59ca58ee6995a08f12abd99f18a2f666c654ba97b5fdf1085b2a4d4bd8c56f4294588c517d25c6548d624a3394f5)
(br 120
(k 9 16 0x3125883c93e09f634710a58cd2b2e18ce0ce21c54ace3586a8389ea16d6842958d4d4770ac96d3128c9350c69ea4944c4b6a6a388564d519a4948d23ca102949312528c6b0c694a24a4691e68823c4f89716728cf532c5b4ac84d47121652852a4a26a08f0fac68b142cf515913516d3025fcf568419a56471152c6b9e538ac83c93e33424ab68cd06b14b2ce608cd3d4a71590588cd29d071aa6e8988c286aada4c54b0bfa6a0f21b4609ea07923cb59aaac89299a0b39aa63867cd552c58af224a35408f1ad4b1623351d26212e7aab61aa4945f4a5887169334f5634a10a705b4348da2b252cb39025384d55924216d2625646b52c669424781e4b69426a98a6981aa8cb421674655b2f22fe2fec682cc509aa374628cd6843557956459ca48812f211e146d78772ce179574d1afecf8684c6942334beab27a8cf9a332a5b4da8b696752cbc8da96d2f22ba5e5676cc5e45e5b515d1955e4d1b86bfa3a152132564c48a51592f53519a1522b228c549791e4c50c519a0ac9425e8cd304d34c57509c9322d25e4c494626a2f2d18d30a314a2cc58b12cf8c4979604152c48a58b10a51462c5674e4d085e8a55e56d1b32ce5fcc697956423c14b624a932c23c1fccb1a131a5e4c528d3139466cd39a531e17130a8c99a19b32abd9a534e18f494ca9796cd670cd5d42ce5b59b0d518a3957b0c75cc3145ed956cc1a2614d50d5146628ce8c52ce18d355796cd190ddb0a3466cd734d5590b38b697956459d2f2942f2ac8c13542f268db35d51d0e514a30a18ac685498569415251979395671890c8b2a61414ac6af2bda5e26a6145e828c5291a146408c1395590728dd6246282f5852e6ac862af2ba8614728c5564cd4c551)
(k 9 15 0x19f32256c091314d30cd17b544699c20c52cec68bdaa25e4e55640a12f4d322a314a889c89caa2768628d32a270859ccfb66162c799b1792a2ac8cf97f2ced98d08c5162cdad22a2ac8d205891a6295f4e42f2dd97b05e59f2b2d9afea489c9592922c4525a12f256c793956d115059cacb1a52cba94926a699820d20d2c489916917b1acde9493124686295f2f64d47912534ce53d40f2ac8cd0c499114ea89ba179262d783126eaa230469ace17a2c434cc123ce701e5392423356d3b42ce5383345192a3755138405ed512cd671a61511a65e82b25b57b464494d33048f39c24a544669755b4ed047437499146a892a70b4e02f48f39c608d308a92a70ab21da1ba3b4d31075456d5f4c704649526a6c8cd16719a6981c427cd31dcc10951420951dcc119aba86453919aca8368c519a4540c52923ca726985a4f53044648aaea167322334e154429659c59c599791e53908d0f215a0ee57c5991a9c85f9672be5d4dc9a31792fea5ad2e18b48468a51822b4afa7215f4e479292be9cab68469350975446e8bf8bc97f2fa85851823cbfb865f59d2ce2cc8d1a672819aa882644a9791e4e52cc374628a597f32ca30628479a626a6155170cb594270825c634b48e247827c508e23b84784789531a3349f0684bcb86ae96931a5aca134c292609795d4f556412a284334d32a2708294a104fb1a1e42f66355931250969304f5474d5)))
(br 154
(br 172
(br 122
(k 8 12 0x1e460aba2348e82babf98d2f66c81e55d31a5ec574a13046759f31a5ec8f08b31459a12191574574c108d08fafeae9b211e31459a12cc9aa053ae65ad9d16d2ba628d28c10a1424674b69cacb8b697f3022babd8674ae8c11d4574c0942d18848e5262262315995cda10235973465fc62b3a3225ecbfa621973045acbda121621f460b3250b1a78833a6348d0b697b2f4629a67885fcb9b3a72835431472b3a1662858d2343c4508bdb225ea129481b25399168c654848c1142cb832269b465ec2ec5fc6a9a60c8b86295a3304f107888f674e57542ba635910c10a3166314e5212b9872909182bdb422ba1a6142609e211e728508e197b6fd095b56f)
(k 9 14 0x1426a8a736423c23cc70284c12725e8c54a4e70d52ba0d517f3155d15d2726eb322da3550938465c604bab465cc2f45fc5385a91e658b79972a26eb1a424ae8e8aea11e6a8b5664910ba5a88d1ba354772859d032d8d05194232d752f409711e509825a8cb8cb3753106e8a72645e811e25d992a2509aa7d80f24b8a35d4312468469421d50918d146a898a7886a8355b32ba5ac8b664849c239c3542d40f26aa125442de3c951374e11ce638638ae8e1354b78cb364354ae88d354354dd18a3c8b506a8a51e40f26a98e2d5750d51222d509079544f10659e217b23c294cb17f4952905ac32e469324586cd7f2d65ccb79972d47716d5ecd5394b308f1460792f64c96604c96a294588bf88f234b30ce91a62a5219d18ab9ade0d0aeabf97b0aeae6e98354ba8b1182bf85a92f19635460ae60a76ecb6ad6ce84f8a312e12225d730dd2ea574750468a342469942629e285865cc702eacba52584bd08f0c7252cb9827385b4ae96a18e6e9c21a323c0b55bccb0b7b2e59a527282de478a768c12225c518d3182508b367c5d45d5091a16a46ed5165c07765cc10948c1285092d416f1665e8b532ce50ba97368414ebab2e43cb782a8b52de146ba8d328428c50899544dd3c487))
(br 165
(k 9 16 0xbe95d0cb9ca5bc574be9721ca948b895d3c457cbe96f0788b92fa60ae2cf9ea0ed1ea6a8728f54a45bcf10e53222fa6257f172594be97522c5a9aa2657b0fe65c0d55f47919c65c873c40e51aabe8da2d4768ae5bcb305d4ed1ea9482ea76b422faad9973c4b79420a335428c539973c45eccf86255d2e267cbaafe9496f31418a2b57d0d55745d4bd8aea52302b781e45688d2cc376d49b331ee08d997b32e67d9d5f4e50b296f34c5f4b79ca574f50d0ae22e21425eb3a0b51b44685a8a11462443c98a32e6a4d9b8231e6fcd999733eceafa1bb33ebf8624cfafe5ed5b574f123d090708f55f429c5998e0c15c4be9890ae9da36470b425c85ecbea925d4d515b1a90d7b1e5fd815d45fcadae278a3a1c207965cf12de1892fa7285a93924a7891e11e31cad0625970c4b2e594b7b325a8c73540ee2fc598ad9bb1ea47b3e2de2de47b465fdc107087a8929cabe91e0e1182478a71752ccc71892f65fc5fd1914a3125d4a4b2e6a84786eafa29c32e608e562465cb790e0bd1622948f0c1146509ea17a2c4b798918921231c3c9aa1db65cb7996599e2ce8788d50b90f123c568d52de59832eaf9a13127896f1aa3885f5091ca1892e2519e27a98ab68375750f118e5bd6d0346d099665cf12dec78cc8d19095bc0ad2d4609da3d5295c531)
(br 151
(k 9 15 0x6bd492ea5b4654848f50849255b4be9722be5d4be9aa2fa10eba9e2cb8ba9612da0f1615c30494b521c2da609ea5d45b4ba9aa0ccb1a3748eae2098b8643aea78b2e2123647885d5952caea8ca9811754c5a102a4ed1ba1622a4e521c322849eab6aded183b47291e28c5685bce52ea3056d0f11b254460835460b32d29750b51823546c8f11c42ea5a8d92cd1d050b325f47883b47891e638b88beb0a2e2b68e208d6742d4c508f08d314f11428583948f1723543b4c72cd0905445a9da63870cb8b2e68d6f1e29886c8f117d1e28480f228c4b9895f48f025ca523c519e272814247a625b4c13d57b0c717203c9e2394a31b2079644509827a878878afa32ecc8594ed2fa07928cf56141663c9324691e728a11f631c7086a8c73b4634858f506a58d2ea5e8e51da439e2c8a120791ba2d4c697531c17513d97346b7831a508cb14e5d44f0c69813226744caa2dd9e29882c4c49ca1b5332cf98e2ea175664ed1ea384b90cba725d45f4baa926aadab586240ed5d56d0f5475990c15f4b916d0b69ca2127aafa6a86642faccb020c5142beb66848c09610928fb66484ae28e8c48475895d5313c43323056d0d7b3298829cf11313b50931c2c25b45d4b0981655a30e5a626246245c8d55b5975bd73)
(k 9 15 0x2fa374ae856823c628b35f4e51710c512514641c8d182be8478beafeae9e2848708f14740e11e2948c15f411e304f11ba858788608beb6611a3059923d8f5b40a4afa47929394848848c09ca0aa609e27a8574b91aa094afa2faae9ca2ba5bcb89da8485bc4e4d50698a30f2dda527682525ab32738162be91e1892ccc797d2d66a9cab697e1aa1660792b45291e728fb0549da3742fa478599aa72ada20e0813949495a265310b7a624241e23f8b996531e2124c56b65c870c132e0a72f50914a11e32eb69ca85817d1e4509e2cc86a8be96d3c4c105e96d2fa7896f252728574f11aa849ea518394574f13d4304788dd1ea394394b7aca17d1e23d4c118f34c72b6602de3c99641cf1374608609eaccada0c15753109288b13916f31256afa728728e14a45c8c70c697d294b695d0d481ac8d5f425ca123c7d8b32f42cce53c5092c5910624cb11eb785e8ad1820408bd2d43c99616a569ca948c4863ccbad66247115d1292f46e90e788342b092939c6a83c8b598910e608cc96f18f584948949463324a4b090e5a9da3322a43125acbf354e505a9962841ca59a4a30433eb598f1972fe3150b28c6849498f2de65c873c56d05a87915d01e4ad2c5915f48f0c516617a6582d5251624789316628c43afa56a5216d0e24782b4712cc519aa16633231cb78438568872cd292d411e20443ade15a25c6585b4b515234c87146949420710ad21d290c55bc793b47d850812e4798aae8b308591e1fc4b8b32f42ba3b47101745e91e658a742ca3029c4798232cb697a1967286cd8118228c659da439e2848087304b904a982be8674c1584e71aa095624624d19735bc374312b696acc86a4b5584ed0658c114ec78b30c48e214ec79462621893057321cf147575))))
(br 156
(br 182
(k 9 17 0x608d30e11828a876d5925e2c5b332a5ad5f2f61622fe5ed4b0b12f2cfa921622b225c518b1234c53942bec8865db30ad1823665ecb514aa485a98a978cc88d18231567242768494e70c516a768608608e145417d595213227691eb08384dd17a182928304a894a1825a851a4a7698e2a20b566416a47857c8f384568bd34cf516532a304ac9ce2962a4212be8873222fd0706646096a9794b57c2d4c53b4b9028579166234ae9c20568f25647089711a2fc6d0c4a9632a5f52f52452c698ad25e2fd5f39434c469da2b20f214923462a12112cc8a128c2b42b2508ad13e3c9a606d23c3b9827a9aa0c55641461e45089716a34c62ace0a5142205991a22f436ab232a909ea33234c2b22c48d304e717b1992f60c54245a8bcb32cf97e0b524abe85f45a97e62ace046b1262865db357d213b529023c5096718a1463954b624d51210d28665a51cac78cc8bd16a31469b1ab395f6e40e221d67296485893b42f22cc5e86e9792c4e5039487146366bcace0a365d4b0a5484ed5f442430417a509a6322cc82d5255f43158959c5887aa42948146859aa2d42c42945888d42c439ca0cca129482346a8bd424698a5182c68b5869b2a37e59d0965cf5564f1)
(k 9 16 0xbe8544c737434cb28628b53c43322ce5fcd33c45fc1e4b3384d517f37e16a3c8b511a2e6948469e259b9e1e264418a5ec8f2fcb11ba72aba0644c298e6eaa2304354e54542be0b318ace8bd32a21634c5cd5f5f5290469666a9ca1ca0389425e8c52fe6985eaa273a4aac8768e50dd564b2a6209918a5e86295f2c4564be9793540d365c1a6b3b6657d7d4a42c4af852c58afa584ca91a7886381672f6ce91a9482345e8c559c5e4b38bf91a6a8af89918a33a614628da2ce4691ebe8dd39411eb09971972f6624628cb8c53125ed7d0d56e46eace1975e41e567302a59dab282fa3148d0b518e6e9c214a12e314bd11a15a6a9ca8a857ce517d057c8f5f42fa5e4c498a949ca384b1042c469622f4312519e27282b50b1a66ab2217b6843946ab123123543157b0e51aa6148cb3e1e21622b44b9ca1ca928d56cd7d17d1da6cc6eacab383146a96537428c438374992cce55655d42423e4255d1592ca2ba76b322be1a6ac8cf9950708c559d892be14225c3c8c51c22f65ac3156711f18a6357f34d595744843c8a592f4242feae8dd31aac8d28dd232ccaca6a832a6a84c8c51672e63741a65ed673545eb42035af6314bd1aac6ab2ae9e217f57cca811a72b3aac85187914b2ce728b516715a31a5ecbd34d654a4f5))
(br 164
(k 9 20 0xc697f2f2ac856a120cd3845282b48d2c4608608b14456d0729215b4314668c10b51ca3025edb33325fcb51cace85f95a17936a3888d3056d0ad0a1314142d7aa2baa127682d4c1056a1254433866b3e212a59c20b696a3359f1822f69785459b0c15ed213b51d175162334304ba8e519ac694b09908d1325d45696234c2b43c87118276a127a82228a8ba9dab695909095131460857484a964bce122a1824842da5aaea7691eb082cc4a8ee1093649311e25c2b25988d056a12ae8684859890e2ce8518ad17e8f8c48d35e40d66688d16a624b31890ad34d7d5b4e50bc9a631419a242a88e216a15d15d484a8afa3c8c134d1d029456abe3884f823c792b44b9a6315093b428c568cd17d05a8bb0cecaa5e11e2cc84a968e82345091e212b585a8a156423d4b574e104f8cd0cd2b4d302cd595b5091211792da608cd179425a718d2f25a44256d15919aaeb320bfa3237559312ba811e3458d2965e4c1179182335210a318207923ccd4257d3d4d50cb0d12f22ccd5162032c8d395590518b3424d557415d1e44087d5d46082ea84962b88728be87d5d46086094a235590bcab20cd42469866aeaca83348d18d2ea52afa6a9ea1212eab683056d065d6d5f4b8a964bc5e465d6b0810a118ae8854966be8548c55c575424ed3c417b2fe5e46097556428c5a8d33840cd23cad01c25a89918a3057d1aa3e85999a1322fe5ecc11aa2cc8d564565313955d0e106a96a0a51aadd8b318a6685cda733e23e67d6b5d42b4608d194a315215b4ed0588669aacc8ad0cd34c5b41965a9da2b405a91ed79a64646299aba8234699e216a2c4699754842645188d3946682d4a59a62967295abe9ea94888884823c59ab2858d31991a6709aa069852aa2baa124c42425d4608ea19a484a88c10a919aba94a0cd1c4d50ad0a91125996ab69da2223046aa2a0d3182738848568f22a46082b52134ced0cd1aa52c34abd8b54bce1474c7)
(br 165
(br 152
(k 7 11 0x17a788ac83344a8bd4a4ad34c564788e514a3045a8c5172196394f1624ed5b4384608385891855c4ba98e3125c468d75056ad2708ed2e42da11a608d3624f14745b4ba8609295ec4a45edbf23ed183c494b7ebf85a8c50b54a4638f55c55d)
(br 172
(k 8 13 0x468459753146985fccb98a05e91e5a8d934d25014269a3a4548f14e6086a8bc8584be91e1666aa128a9c202fe67c62abe34d794a4d50d50508b314a047b2e344713550906991e29cbf9852ead1b3a8e9e21793c45188f11d25216623c62a120990c528cf11b2ba9960b906b05e942264b519a479a692817ab697d11d2e4d31193c4c10bc8c528c5e4424c55fc22cb30d611a314f108d424a3090942698bd99a2325ecc10c11972be5ed2125c8f08c98212e32e4a4a134c77354f516f08d1a65d57d1191462523bb3a09932c32c35946628be846919252ce90e11e3542322348f2522f66aa122fe3555d1192de2fe62a4a5986a92906a97e6985e8ba95f5b417aae96d3c42f42f55d4a5190ae91e0a3222bea523c4c55e4e5)
(k 9 15 0x16a15a19672a5261459cbc8ad1a61a61a6bea4a0c15c44957d5741a659521023cb79a6b28ed4942be9288c88d01ac6691e569a6b2a52c09ea1155c48887a8b097916714e2ccc73b478a420729aad08304468c51a6478d539466434cb13c435411a729627aad20e51a66647a8f165cbf8698f567d795f434ccc8669793b473aca92ada0f115ab89650af9972c46991e1a66a8afaba18a28c5985388d0c5574b13c435457cb12ba7aafa02d48f264d30d30a3166b69aab2a4a0529aa23cb796d5940bf18a2cd652ba6a9da9080ee394ad5f4644bf82d4369e22be72afa92876ac217229c334d50b3196314e55942fa628518b31c26a8bd80976ccc51a65ed7d59c624afafe16612256897146bc9ca0ad3142b4e51892f26a9daaea528485f4d31da1827383d439cc76042e42e57d02a56d2ea34d7d1852da2cd5f3c47aad292816a4798a30413215a305a323d9d2ce3666646982d48f196d18598598b523c53a12708548d5172768928d506898234c63c59aea624c2b5e17a1825a9850cd2fa344d567442492ace78ac20c52e41a6c4850afa1b25c8c70a11896bcd53845fc609670698b56242d460afa16a1e5992e4624d53d459c2d460afa0c1234708d318a5c8478b331ce70d307a9823558903d4d3305710c157cf15751d)))
(k 8 15 0x2b48118272adeb282e5653b41823c4ba83046e98e90b121e23155947434a3c472b0224a475950d29951e28eb121ca4743328e9da24a47c848d912518a739721662846e8848e11ca3b8634ed25cd5076aea2f2624be975474f165c6140ce539210bf14a3fb2a1e23955905c8fe21c5388f5942eab6a3a314e71c22ca5d4ed179179564b29aa5bc4945e4b8a3a78b2e121654bc9b32b20d91e2345794755f68c2f25d4be83c5952ea5f5912ca8493107696d5f45d45997d3322b25b4728ee6a8f1072ab23b4708ba97d322848dd5bd970dd8871651aa90b2224a455792dad1ad61aa31c2de5f56d1e27282f26297d5b4594be96d484989da16635411eac9ce33a1aa23cb32f270a2a0ad1aa6385658d0ccb7270c78b2a1dab297d6ec564be8254e131c1c4f113c2347886eaca5f4372375651a9655670791e2bc9a21b9121152ca97d3b41825c8c739c354e15b51d5ed2f))))))
(br 67
(br 227
(br 120
(k 9 13 0xc13b4728a8a9a0c12c485a7e0a8a1a9a8ae94d0a3182538b51f666ab225e3044642be949caa685b5290858d3575591890b5b4272a9a9c89289918266426460b3e0c11cab59072cccb182c8973575590cb4bd350b8aba25242d912e659cb69196854d0b6a5208d2c5710b691a4654d4953f3d432ab989aade1825456b1972a20c12a2b68d3564394a8a9acd8182b98c68c6aa2b5a6a978868b396f3b41dab693513534ca686082356d26a5a9caf983956d07dab29a9676640ed31ab59734d459d0d545894c46549782daac9960f55b5290c2a1aa881266695d5c4b6a4a9f82b22f4589ca2b217a949eab6810b28cbd162728f557429434cafa5292a72041ce55f4b10e51eaac8ed5245bcaf842c99182cf8b78b10868b35bd890ce99685ab20a724c14e5a85a9320b5942c690d304830a8ade5c4be898ad61424c42650d5cccb4bd354242ba7a9250655675340a532ac48da8dab12c9ace65d2f54413230525053a122a2658cb8c9aba14284982ac8cb9930928a71f6cc9095cd2f4d4326ac8a89a12ba12534a6557164d67066a123b4ae925614545734fd1d)
(k 9 13 0x1a34bc1da4554927e669590ca9892fa7684bce145492a122fa5b4988769090c4991394b107a96e2d44c9cac4872a16ac8a8829d6d4247a8544ac9ca98a5e9aade1096248e9350418b3344669e60d30c14d53115d0b34d5090b329234c9aa3a7684c8a10a128c5d8698b58ed54456497a125988e8b5a5e28d5145425476a9a2c8a493909c9ba4749a9a64255d115084a5e9a8b59a353591384c702d4cda62624574599675f4c491a312beaba9c8aca6a849ca29a66c1a6b68c4a6a9882ce5aada0b55b53f0cfb129aa127689f8b70b3a725248d5b49a9da17d564b519a8589297d66cc49a60b35f4c48aca6a2fa0b319f59c8d494c48b497d1892e6469a2a69ca7a8b6859d39262524e51392925f4f505399a624146564d11da72a9a2129a9c294813276b125641953cc72ab22d6574568cb604b6a52312564b6aa270814e32ce15642da768e51c29485659b18d30ac4aa2848ae8c4aa2346aca3a9f872872aa23466544fd1516b0c4a62b38614855655117334656c59cac9a3544e538432a798e11828ea9a18933e564979e60b9a625b58923a05ccc16051d1892be84a5e76858821456a12979c29aa1a24a4e4be91d26a11a4348e89f90d2fa2b29a89fa3a699e63ec43497830aa8a1a474ae8888cb4553f15d0afada8aa7213933254456a5e9a9c20c4a52b683048d5743325756d15225e70a721075b46551d107171475255446248e884b221821895446d08491d1822123055f5b4b54bd353b4b9))
(br 237
(br 132
(k 9 14 0x384be8ed0568e55f48f1721891963126bca3474f10ed02d48d152929ca47afa115384928dd12130276ac215d56468457c5d56d564aea3a2da5748ea4a78832c23c2b5892ca728ed57c2fa569c294a9602cce11e68a9251dab08564c4aba0a899a574b6ae2928ca833585564ae8aea4a8e9e233611d3c5250f316e0991425b9ca38559066d6559c6682dc599caacaa28687085a8ce8ad3d56d05e4c4ace5cce557432eb68e54942ce57c32ebc9892dce5595294fc3940a94bc5a92632c544cf86088d15acb9467688a85f42d59b2be7691eb080b52a56d2be7682d4b3384c70588c15c4162234f55642da5459b0cb952979da78a920b5167594ed24a12632a19165daf28c5b42b48d2d4e50ed05a9da478dd5842ca574ed2e40be9ba5f46e96d2cdb3454e12ca3cc2d4ed31c17d17ab28468bc9675f55d3942fa2cc8d17e2d5250b39895b45f55d3b52905a85e8b13940bd235590ac96a2f5293d56d058858946728f557457c5b529494f14e42b42d456a5e474166312604598c4b5e5cb4e1955d415abab2231e2ea5b4a162529032c508ad14e5195f64416d6249f0c9474b2aea32e11d2becbada16b645654bd0d3b40cb5d5af0c8b5e5ccb317e7285754b2b22ba67d7505094630417d6bc7d1422e686996588c88508a71f62cd750b31f616b65c2da76b42634a167c2345f4a12ea5747d90d6bd8908316619732453aea0608cb65ca116629d590b6b2ea5a3a32e3225d5af42c2d62e59114e2e629ca30cb96b6441b328486b2e6bd7332d2f3c535)
(br 142
(k 8 13 0x19715d2e431c1521974648331ce721a3d416d2be3d48f52430286a6a768b98b3868d5f33eb6a960574a156465d4b5b4565734d4f13043046e8346539523050d0c92f278832e598b93b41da2a95d3c54b0b518e0c169c6bcc721a73816ac49720a729c8f952305891736050d18f584ed1970c119629c386cbb12d195d0e8b126a4beb966bccab2e176d0ae678a6aba874ccd9672beae8312d08979672eabca9a0b695f14e6257968d590b6b426245ccc99675e55d3c4302cb9591592bac2829ca916a575790aeb12152c2b36078abe6257933665d734353f0549a23b4668e102b5493b56102eda739c7d8979c20c12f265d7d2da2faba9529793519a769720c1326b39790658955d4978cd2ce182c48aa0bd1922556723e0fb196b3b264b812a6bd892beba97d135565733c45e4c499b0ba9a5625730344b391a29c60b122cec7a9a31218915ad1865d5f2fa625735d53543551)
(k 9 14 0x54a1a31c5f4e50e52a21255c417658a529f84fca71ca5444fc72840aa2928fb534f10b90c714b27e5cd61494545211611e231d49197175175182a6b36949da16d0be95d304a8a4a2f45450d39c2ea6255107d8a72f4869512ba305353c42a2868c705ccb34a4869ca17553486866d7532a42d5d15d27e304a716a3ecf1335591351354a45350d15d29a14d3352914d4353f1151724d426a518cd435511912ce52c32c478ad19f058b5ea596757439d354a4162a692f434e508a9721da4d52921a2c24a457d0d4fc3b48a90d5445245894b058a9a869cab685c8cd252434574949610bca2a86a7e0132d988f214bb19a86aa20da9795759f14d05b91e59d5d162948574614994fc3465d8b3162a6a1a72ab2708ae9391820aea2aac9251674e53f2ea15d1325e4634aca4a72949016a46a4a5e4e552c384b926abe8216a685750b31aaca722fa13e4787714e59c3e962a6a321892da5cd5d11f5ad35030466a9a35ea4a32495750b4a9a3128c9490ca8c4abaac94d4e431ab59592da62442d5d4d4e5159059979564589962b29c829cbca9a92a7e788312468a14e4908cd16d042cb697aa69493c5751692ea1a314e59cf15341692ea5a8929e2588658b715a85ada5953f17d1c21755ac524b3afa10a5f57942c296b4811e42a1608523d5f5349a9622fa0589a2254bb5345e45a95ac48b28b116568cc48b29bd1676256b13929a4d485a4ac082fa85965175590c48ad53412e23c669762d4644be8ba91e56a1629a2ca9f96e1662b535654e54a4f5)))
(br 207
(br 154
(k 9 17 0x5b45e90d39c4345a8fb3c441c5195d15a0b941c4a4ad39c272cc8e54bce10d30b92fa609390bd15a1255b4464a4afa478624ad4a4e50c118d2fa728d30beb322fa728d3264182978d3494182588b6b1218285aba789ea1ca3ec304ba83c8d31827893e0a95ac0b54a5752b41912baba9e218f32a5a95d4a5070b8b2e1e22ba9494217e65c4a916609ce2de5c438439c7891aca8654d3ae65bced1973ec604729752de6345d45d4e518d0c88c1745753c5975ad2f15b04a56d39c788dd68c1ca374b50f11ca8f85a8f11cab6ad610766411e5bca12d6292c09820a1304f10b69e25bce53b432e2b5753ed894c42b42fa47929394608fb08f3d4122418a31827887a8a486ed6b366685753b4304588304d30b517a3048328420cb90a311e599e24f8304f505cada1427356d30a6bd7532e248970e19b920eb6b027681cb5ada90b55f4b30ae8ed644c283d597162b69422d60ed5d5973425c9e21622cc5f82a4bf1662c48f05191e2fa9495a72b120b691620d6f3423426cc8f0788c711ec682e463ae6d0b5e05ac56afa2cce51da478142ba8ad3b50d1731262ccb90a305491e09cad64794617a234b79065084197278b2e9784a459864d6f16b5f48f39435e608bd0832e411e418c49465086bd6b2e6599e285a120ae9c22ba3126656d3b56f05b4be9ce3b4c10ed0e71daad8e15747d98e1c524acc85a8c90f31657505f8c4aea5c4ed304175604b89da84a1a1521da6649298231239ab697d2e6ae9152125c82e67d95d1e42da929a61e65744c8b69752ba4784695d28459a1231235e5f43bae61252fa5c88f8425591dca15b4c13c51d)
(br 156
(k 8 12 0x2345496a32e2da4685ad9728c2be498a32a4e51f615d4242d6cbad63b4d8995234bc95d394e105b4ed24acc86cce11e63b4ae925424c70b50bd3945882f4589caae852a4a0b9a162f45ac4248d1822f56d5645e4ae8bc9ca4fd4d3d43942d45e8a1235313c4394b6809f2fcb55b41a1312be95a7285a82b50b3952542415a858af9890d13954d0b515a1e23125a8ad424106284e696accada7aa520f10a91c25aada1c231208b2bacc8c156494ada7a876a4a454b9)
(k 9 14 0x2f211a4a57d4245f45f51d3c434c94869a3a7a8e7495690ed0639da069b0a768789cac4ada988199474b55b42fa7a9155e42527a82cc668a1215853c51d22a848cb9791ce08d1a6b79293952556439c78884892b323f8c298d1095c442472b128c97d0b39851eacc9091ca708b69810b91e24a5890f15c408f425675f4d307a8948b3394b10789ea2e4948789294258918d4755f57432e32e78b3223a4450d11f15f31246470b320304bf1c2af99b4750d07a8cd5c4ca9891892be8e9e2ae839d1d22a07957432e7a99634247ccb97919723ed1a3a78816d71446b2ed18b59b32be65d15435590529953842b4f50f54941c265c3858d2ea86ab22b21ca4950957419a798e10ca8e12eac49da4942b4859eab6a529f82d44a9c2304424bc82c509574e50cd069b368e83056d0b5946cb9b3424ed1bb3a616231a37b5e0c134c70af27a8698c115a3848a86647921234cdd0ba8f215a848d30ad574609da63818218d2355d564e5098ada2da849da16d312528c11921195d4c48c12c4f53c415a2c4e126216d3341892d466ada989da11e15abc85691919a3b469aea3123122c5795b4f54a549052c589ca70809f634c1296334d30e111a2d2565252f2729ea0c1474334689e6262768e131c2a4c48548d35e40a94553f1a608f8b16442c4beababc9ca708738dd1c28ea1a0a13b47283353f1a615a2a4588a3394e10799a639c334609da04695a708d3395310b115a13228c4a88f0d162442cc495a2165e842c991a211e08f2fa46a1692962729ea9484941da495a166c85ada1751a13b56d03348517a508dd1ca69a621751a63055d1a23425e45e53f4951d10b2320f24c885919312ae8162bc84796b6351905898d5e50b3043425882ed292f2af90b39410a478859192f2b3a7e0bb2642964c8a13041925982648f3052534cf53c54d)))
(br 132
(k 9 17 0x16731215d733262ca5f4b69352ea22a4349a96529c1bc53b86c7822a668539292d4e11e61972325449ab460c766c6f0b111926a5a89a98226a4e49798921a5a9351224784d59713523c869822d94e788b3817a4889a96a479e211e1392dca512e264574be97526a56a522a2869ca41823c2648396715a0db1e31c20e3cc5b86e29c63b2e27e4bc6bc97b4e31d7305d4c785616d24aa595912c3718e03b44b23c3718e37b36598798292cb9674bcaf829d2f2ca9a9da04352f2ca9a9da608e109a9491da4884d45baca66c4d50b4a4869ca17a3d4ba87a90d0bd2ea5f4868b996a9a9621595445651966c2da2da9ab1e26a545af62426aba9592ce858af9252a232e14e2fa29c50b2eb9a6a979e26584783588f2cad185942c4b2a4ab38b29750585b54a4b2a4aa58c6843565312c8a6ac783ccbf20e32e59c4c417a394769423d5752ce478b638616a2a45091e358929652a22ca59d391654d4b36bcd30e10cb1665249c93f3b45b4ae97d26a1ea454669e616d2ca575390d0a5e16d4bda74d4ed2e41c29f80c165cba86455f5b52f3b470a6a8685941ca9296563d672b231e2a4196b2abe3854b1750b6b1ec4872aca42d3510d1da3853f4a48b)
(k 9 14 0xe5060aba5344fca6a4a788cb863cba973534a894966c535650879025cd2f3b43949a95d15d322668cc8d31caa5868c53b4e13926a5cb2e9790d1ca2d456af22a24195d0e56843950759c5242ba129394b15349ab221151da9c95d59c1893b4b526a0568b1575293954b0b09514542c2caa6a53486a5ec09c215d17317a5f4aea4a0854fd0d39c54416d21a53b2a575353c42d42ca7984788b3955d24a668728b50869ca10d4bd155e45cc8a90d10d39c2d49ca1604caa2638b90cd4352f14d1ca435896542dc5c90d1674fcafaba70ab218f49435eb398f5349a9490d329c4857932a9c93524a26a59c9293957466819ab6a4a768a58b695d2b29c89c95d4d5a703c8c11a61c24d48b52d7d2e4272b68bca9a4d45e4658c157452c9a92f4941828c82c497a9a9289298925e9ab462da15d5b45e58959c47c574a69496bd9b31e378478c119613f2d431e8c982218ac8b89755345349ab1e6994e78842cb2af24941c242c68ca685e9a6b2af23b42fada84fd912ce5d5730ba9ca56a4ac08ba89c97547c4e49ab1e16a49476a7eb683957d1a65b42ead7b124d44e42ce5b96d15a9faca1ca334ba85257519ad7856a7e85b2a949ea0ba935434a91a62da434312ba85d5974bd352ca2da434b2847cc6ae60f120c4348b65d3568cb503ca9a3c42ca63d293d40a73c4708c89caa6a1abc8728f135e35e7385c4322479a6d7b36094b36a696559d5d1712da2ca0d097297adacb85b43c472a6a979515cc0e5534ae9c232a574b29a6195534b6965545670625672f2a693512119a5456d1515958f3b531)))))
(br 47
(br 217
(br 122
(k 9 13 0xae96a2bab3a3a2b292829ce11892caae8ed4e42da9c8ae9b23b5350ae89095924a5a8cd52c1ca9285d4bb1a611a2d25e44ca4a72a9a0d32d4728cd5243953523d7d06853959c2b29c8a4a42cc97515d29a4d4ba999364464a499a2ba2ba6680bb27d5d5653926a15d59c59c9095a2cc6f08f0bd28423cb322cd33541352ec992ba08f2cca704c9252cc1322953926a5d82649a966538ce0aeb12474b51252cc32ca717905d93227c53abaa685aa92ba82645a97a32c2944a89ab125d81fd892164d44684c8ae10a12ac491e599ca1353543788394e29a4d42f25c8b352d2534cf113904696552cb519a2922422ca5aaf20d53345692116d4e4ed04aa724d423cbe97952d251710cd5b52119a524cb96765419a2b59113959d251bf32e48452d8f5e4a734c1a65989c9671da1da909760795b4c68bea921795f492a965a87692516e6685a8cd0b319c324524b519a6994e03c9769c8cd083ada6345e54b17d524b522d9914d1791662f4bc8b51ac9916e1652dc9292aac85f5251655e54b05ba9a669ca0bd0c493272af214e768538568c916abc8699daa48c4834d795954b5d529)
(br 142
(k 8 14 0x768cd5249a91e33a59cbcac215d4d4d50e126a65d0d0ae9213544790d092afe5e4f107699a16a484c70478de1662848b35549064c31a6aafeaeab29a8788be961574584cba4aa59a62da584594b09da2ce5b55d1810ed5b5250b50ae96a708669da08314e4f98e242344668ed0708b74bc265215e42e6acaba6aa920312cba96789da1b2928b999357535664336ae98f32e1ce36429cae9e2928638295790cd574f153415216acc8c9197342264458a72e5950648d929c768684cb94e78a4a2f6172b997f575355d43843cc70b8a095384788b21b2294738428950d54bce122c5f4bc84aab21e221a3c5bf32ab384785c8d52c245a5e688172cba622eac49730d52fa5d8f14bc66878ace5cdbf1210c759c6f1892622e4b991676865d590d52c297832e5da5e7882b52f2e676a4a33663c3b4668e15f42f26c8cd1da5c865c79966638cb8548d959c908cd4342ce3c92525e32cf129d51)
(k 9 13 0x5383b52124aa581a6355293b43b4544539e292a9a0a71732846d4bf99f2e6599da2feaea9207982cce522d4d16e11a1e64f85a88b16e6aa9229d5d14d296928544ae869ace29c6b4e52521a17f2e65b42d50d4942cd5d4d414e575353c425e25e5aa6a22abc809f74473ae6116bfa6aae9e65cab216a4540a541d7d14e3b4814e48a8599cacfa9a57422a33e9c9355f4b0a963c8a68a916a5244e59914d1daa88434c49a23b4e54bc292538ed2ba6684a82ba5a9da15d4a4e526aa589a89a9155841a229cbca9a86a5e14929c14b2cc569ca2d55d11125e7699ac080b7166949caa68264e5434129394a8a9a2a21aa31d4d45422a3954d435790d116a16d4e51521a21a454a884a9ca17931a7295134418e6691521a53a9a10d4bd356542d43324c8b714e16e2cd4d26a6aabe11a3942f69c935355a11e43545b99a16659c0d55249c94b2cce501bcd52cc5b8a734c5f49490d09a9666a9164aabaac9c20c698f66423473a529a8978ad434b287889492f0c4ab24bcf14d45344c975434a716515929a86af213516a394f10598478b72b4e54a431c728f133415a9a9720dd1ca3c87392a334e157416a335290c79891396556d2ba2da5c4aea6acc89a8f10b39c2869ca0c49ca4e56714d2ca488cd34c0cd534b69e21652dab3921435513b531)))
(br 154
(k 9 14 0x5b46256b1891aaae9e62ba2ba2d4d30b596a5757539c2baba8d33c417e468788c896f252baad63ec3b434c6c88b3cc4c86c95a116073b2eb5aea9797215916b16b4bdbb31ecc8c79592d65756f0ed1ca16a395890bfaba73a5248a6211e2faa585741664aad6ac9aa16d0b522d991ca979c224a1593555d1731f605c96a354aeae645b322ba2fc11e2b4beaba2b25f52552cd30c0b2a16f2e55d125045972aeab6baa3a1463643b428c354d91592ec5caba176059ab26a8b93648b664354284599b2116a59a60b352cac92f189574e53d422c27c8e85fd6f354790568d53b47982cc8d394bf05c91624c65c2d65cd975bcb34bc18f2d4a10df96b11e3c96b2e67897d0a5354a31976fc2656b22c5188f4bc2bac49713b65f54b2cc13e7988511e0f522c4183548b2cd2f2e435428c4e4b5152768599ca5f8ae05e8ad1ea478be9713125ca960a13c427cc4a525186742de5aa62768b79ca5fa0e16623a42c2fa4c9aa1aa3b46495a284a331d09)
(br 156
(k 8 13 0x1da5c83855904a8bb5342fe12ac49a132a2bb867a9aa0a5384518a94a43846a83b5310c49da15f564d53855d24a1aa564af85745aab216a94ada1192ec3b4b9031e6550739a5aada949167ab321da5e43b4ca9792ba15d2da5f4508b5564d52527085a85da9a2f42b5293d4e505a82cce50b53b415a728ed41c8f5f408b2d5c31952fa6350b1c211aca94a11a574992cca30332b6966469792d457354132518ae96d5647680a35648d1673556d2d45c84697a78817e5a8d505e8a115a519eab68728b69e29284946a9463955d4a41aaae807d11e2643cafa6aa321aa3b4529c242ca331d09)
(k 9 15 0x658ad0f50d311d3c47288e8f565d5f072a12252474f55f5255a418e063b0a768789cac4ada98866472ada16d3948aaf21ea45416a2cd6d0f51cabe91e0b696a6151d3c494a12045942698699ce0b32fa47929395255642e25f48c95f0768e12e4be95f22d990929e2384be9290f1252afa12252252af9ca17211d24a5cb3213e2ccf10bfa3a4443947a9a54957d0e524a949a6ae8708f50cd1c2234b6890a326a8708f54a447412a6c9c286824a7886a9da66819a78a4a169354868599e2aea3a0ad18e2cc950ad19a6a9c20569b2232669aa15a948599e27a9a606a9a62b2262b59e22527699a1ce0c91426c8f12323355d47415d364d52521321322144796b2cc5e9e27aaea1255645757d1e24a4254568598ad52c6a856a522fe1792cc95434e102dab49595f4bca4a1762b5293d415294870a1a989caa683351d15d2f2ac8cd11a708838ad424e50458d347425e234b51665d456a12768708d329674cb59790d341cf51590458d32d456a3a738ba8e12121a615a84afa1da33466d1d664c70699af2f27a8469594243d48e92a1a639428c69a120b323e5e4570698a366c6691ebf8334d31ca4aafa0cd046a12334b99793956d0cd04697d2cd09574216ae85e4e123242d734742ba3348f06688d22c698ae8cd1e4479667ab326a81a2598b53d45b469a6215916a6a8a914a0a95b4af9da849e206a942768e50d50cd34c15aae9ca7081522b4e55343843356d3b5311211ca2f22f22b826456ad6479762962544681c48c8d323c9f2d4f54a549))))
(br 142
(k 9 14 0xb88b68f14249287685b4f11b2928b882ccf11c2478a54253507db324245e4698aca126aa9212522d4d0950cd494116654b317e39c0f26c8d31dcd50bca9a868789729f8334ed08b39c424f10bc9690f26990914b26acc98e08b2946998133652d6d1935e45d55b23c1dc4188b47c354518d32fc5356769c4940ad1e4528bf424604ed4d56f0fc0b51093c5255a418a2fe5b4f14242d5255641e216d3c5095653f16f1e218f604c4a121aa232509a90adb125caea1aa23c7d9250a11e2848b68fb24a5cab29a8cc9090d30b11462944c8ad424c70b996d2fa34c7096a16d3b45f4e1424d552434278a9ae28354639ce26a7889a84a98e14d5a4d50b4a962ea9a9720cd196a685c4b94d4f14944d46393f0564a511e2e5353c4a4a121751a55c5350d5524ed0d518e7d98217235431c6a8be8d0b324248f3842e41ac59b86604ed06098a3845fcd339c1462cd192be1aa699e210916a708c11ce0cd3b47083048f39cc70624be98234c858e139cd55242ce23ce71c20d317911e70b8614217934c5d50b1f4709ce6a90d1750d33126a8cd3c54d0f117f2fae18beb0217f564e70478bf9aa5f4e708594223c16aba8791a628c6a966788fa1aa70820c2b5a5332324354b31e43c47091e2fa739729a8385a123e18959c38469af2d381dcd3169312709aa0b534c738ed0cd3850d0c4a3e30a5b4b9b421625644a95f0d32e42c4915e4f14fd5d)
(br 132
(k 9 15 0x5e439470afa0bc9aa3051501ca789dac4a624856d25217d17d4a459ad20afa52b4823cb30c55e559395250e51721ca494f10bf96d2f2ac88f3540f15e58903b472b1266d6734c39492abe385295743846a82da8a9aa1e2aea321713c4728d54941aabc83556d4349283955f1c235485aba94a7e0b157427c63460a5e7681262da51a5e27ced22a6382da4f92f3b4f116d17922a3740b342cf11c2aeab20e8b665b4ed03148f1c2d9ababe87695d5acd55243c431c6a8b91e2e299109496a25e4a4c498a3557905eb2e2c4c8825d0b162384d51022fa6246a8b12b2789ca18a2fa1465e4f11c20bf9462c4f142cd50c72fa354dd0b115a2ccbc90b0b3162788859aa05f8a35e57d4a4e5574162348859aa17d28c548bf1622d52907291e5ac52857cb514a16262a522fa2fa629aa78a4a05eb2272831259979384c71720e5182be81822457d0f27998a2f2709aa8aa721e25f45f55d2445287696f2fa4f90d15ac486457d03cb2e5fc1e452ae6ac96b35406abc6c8b2e0ed1c25a97d0e10d5395911dc1dc708ed31d2f041d7317d52cbf9c210d644264478a3574f12c45f425cf11c22da1ca3cc972fc6245f8c88e108f3c4b141d8f0810f129417aa585e8c528c4e4ed1b24f8948ae97d20e1a6569c23047d84785fc5b1f48691e929070478fa609e25885f4b5aba614a482fc7d916292beaea0b51a61933c4c51f5593542b4608c299123c2e6d0b5e0d51722b48696a21a2e4a103b95a2e4354548a32cd910418ee23cc165d2f74418a2e47693e060ade6447704c8c113e24c4b8a34345cb2e978519626480b518ab68ba1f45e91e5fc1664185991e0b6b2656c8f25ce542d35)
(k 9 16 0x1da3555d0949e222c6a8e50c70c54a44a46393e4bc6a9da1e22d272a4aa680c51a64fa52354639da1a6304f10d52fa72a9229a1aa16678a4a3b43cc51a529f86a8c51974bc14d292ae916162314a6a4a2925350739411e59d4d21a1823542cc47a7e182355495744fcb53c47d849486816abaada57486a6a73813f34d5d2326a90d05b5891ceb58644bf9aa16673aba9a9e60fb1322d46085b4d4aea3144c8c116aae90d4d4f12e5590e50e5534355350e51da1ca6a8c71729c81da72a9a455911490b14e428c58a6aae85743329c93f28d6715d2c4524a699a948534c88a4aba7296f1391a66388a9720a914616228ce51a6a6a1a19a1da528b505a8d32c5350ad3952960435429a434b31624a4e513f45418e2e4931a6534c69b2334638d32cc5183554d21a454990644d525e39d3517226a86916b584bc6aa6a5f48a89aa525e4b51f608f1aa2b84e59b18e858628cc98e4341b2335990bf9463353f624b99322558d2964d4e5077132699aa5bcb313522a0b3364d52e452442d390664b3524d52d43344fc434e51a6a6863a1616abc962aeab270817a788484728669295256b05c9ceb88b78a51c24a45cb1276ada3325d4728395592e2628ac85899a2e4d307296239ce1574868c48d3175294708cd0e516b1da394a506993e669e22f20b1394e11a6868698c503b58934a628d3394394a50d30d32c4cd0e5385295342ba564e51b20b1312609992de6384bce53c427c728b1022d6d2d42e6a6aba73a521821ca1e26084bcf11b239427cc128439c8b5ac7d94a0e52c4979c2065cfb16a574e716d17a5744f92f3c5751a6106694c79820ed4bc4f8b122cb94d531)))))))))))
(vacT 171)))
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
(vacF 100)
(brp 112
(brp 135
(brp 162
(vacF 162)
(up
(br 154
(br 168
(br 110
(k 9 15 0xbb55c9f09f32c2ec6299e10e17628da903163cb7a275390bf949224fd294c70b79961831464093131c15e67828c9f15e6582946290230e5fc51a6263ad64c8316439460ad21cbb18a1462eccf05485189962c81028d8b2c6548d6314c73b4055c8728ce32f461cab9372ec679f6062d6b2749b97615a1974c408755d6b62cbb0519524e4bd38c2a45649d1572d658c579c6584cb0bd96365458c508ac854ac635b3a3142d658db50b79875acb18cf72d8b16f2c609f61d6b4c4c729c16319562c9d29c1871e4956746b1424c429c639370a761c4eb1618713ac5912578ab96105389f0d631c9d5aca305393a31658c9895e31c07d2743541f4359072758f1712ca9bb1618f5bd3128c28467450ac615e28c694de9222be14e41c29d7f1f6b5831d9d37ab885197f1573ed612758b2259905acb093aca8595370d79975acb88d7ac265d6b2e25184395a2649d0c713a7eb16043b16488b084cae22c226595275a95240c75945942ed5f1875ad6162d3905ad3931c9b85d8af3542fe5344c98e2fe9b8b58af3549118b14639664437ac8afeb5858c4c56f132ce94d6549d564c3)
(br 160
(k 7 10 0xc762cbc9aa18e2e4ed15a0b73544e862d79067b16b5851ade316b195a7c835eb596f644654b78b596f565790ad09b16f6d4b598e13a764ad1da1467eade172b5986c5a0e2f62f65bd91076469dad58cad5e415a5b8cf09c89b88f764ad30d8b3ac2a430c6385e97b564bca965c43623b2568d517ac5ade0f92f25682f59d0ceb325e4ad2a42b45e90a1da2f23ed8d0a91075e47c9596749d57d85)
(br 80
(k 9 15 0x1632e230c2d65b9572b476856837cfd15a52b0a1022b4099152b595a3b4cf0550a727426e5e4ca9322d6539fa638225990ad1da3b661cce8ad2a4acb4a4eb163f42fe1526784e8c75e5990c698e1ab2fe359832758b57c9b85649d0a31952759d0a3302654275593b462cca9fab7986838644c597931c31c629020d564458d8516b2be58cac9a931ebc98614e37c31c6b0c596303eb1644b325e49c986ce81524e4c3674bd0ca98e2ec179604c598e35839a63b2a4085bc5e5810ceb0e615636646042e4951461793227347d17a27595099674c2b16619fa8a82be5c4b197931da715738c1a9605711792aeaca6ea6855d59061b3262c565851835e563031c9d6744c87289d2b41072acc319135e639fa32e17a5c86346dd953f45e99d31c65cc3830cfd17a5c85e98ee6818edcb0e1db30e618cf41c2ec67aaec8b16043b6e639970c59916355738d6b037cc88c32b4638cc8548d95e45e4caab25249d6745e4c28cc97932218e365b9654fd5bd31)
(br 60
(k 7 11 0x18e2e47586383e9c63145c99e06f8af5e4b9031cb962d0706392a2d62debc972989fa1520c32d6c598e3ac316718c51952e4cf15f2e21875fd6326e1633156153429c2e46194d3644c4186c596b1832d6989722625298e7eb9a27409562cd50bb0d61d66185dade55c529962d663a62ce8294c713a33ab087d9aaa68534c714d30c19d534c32745c9da2de2debc8c582de518a762d3109d41cb90a713129a4c85ad312e4bc98e18631cd53f591)
(k 9 15 0x1762dd593541521aa7cb3a302bc8b595704eb3ab7a6265816b2f256b166a8578a938c2b4a69566782628393a044b3a4e8d55644dc5349d1aabc8a6815ab596f2c28394d27441cbc8eb4dca90a71375345bccba6233c2f23165bc4ca624e8a941cab30c196364ad0cb2745e86756f2c613158ca698e0ad17ac5b2a0cf1633645d95a5bd131962b45b8bb2745eaf25382ac2accf2b433c9886c8d55e4b705293a639be11507d1968393a0a31f419762dad05599e32c5db3a7c86a98b41cad1a92f25ead61765ac568bd3b431abc8fb05c98e3546b062ced2f2af83b58b5bc62cbc99d1f21da679075ac3545e9f6e587d9790d5055b2a5ac7d97933cf90539ca274b92b45941facc863b16b585e85689d17aceade98b222884c8ad17a15a5345e9863b43326d4619a95fc5ad6118d2fea48fa099222618d39810f919eb195a15a2742ec6396369d8d16f2f43ac679dabc81856b4ad1da2f581185564fb06aa0e186364c693a0d933c30c5d8cf3ac5e5070bb1b22922646c99e0b726e7593913941cc36b4ad02b4c33acbd04e9861792b4eb19e76b160c598638c2accf18eb196f4c46041322a5815942646390717ab585359507e9a72e47196b2dec085bc8b14d63d595e416b2f2568ed33c16b3f5150ed33c1325e4fd6d4c70ad055dd92b4eb0ee9ad3f46aa2a1793b25684e9da1727ea0e61b1605c98604e8fd41cab986c58e30bd0fd5fcc398eb5815a6197a0c31be5c8992f27eade98b2231465)))))
(br 156
(k 9 14 0xaf0b518b2ee61c5d9bab0832eb68bd65431c0c3274dd0b933d8b3b43b46e85cb2e7dab2035587302c1adaa682f2cf99933c332cb8375993ec33c5b8c714e18e64c64d6d1da274b765c65cc6aeeccb16ac98702bcb533c1875cc6198e38c31caf374bc833c33d992ac0cf29d8b2f271b2ea4ad62f232e1af664c70c715a83b1615a1da374c718619630c3b59918a3c838c5eaf20d52b5412bd77069ca7083b1657b9e19637c6181ba61861a82c595e35218330db119f186a093ade8c6979062cc316acb85a8c332ebcaee1772d431cdd595995b467415e0c35dc9d61465cc6adaa086385dcc362ced0a73ed5952c16abb997061979282639976d4177634b720e2da5e4c58c6aee0c1a0e35986638c69813161b338c62cb0b8ebb8505c731caf73c1f25d9971772c25e416160cc741d410bb3062f26aa9ac383b2839591ba61822ccf176075907505792b2c597205ab4ace86795a34261cbb89d3b46eac22b217933c09f19c43b1661aee6a81dd7738dab16d0b52b4768c68dd15a508b09810c3aeea48d19732eeb686accbaee604bf9735659d0758ac89d3e4b730e7d841cc319e2ee3745050731c0d5aee5a84e9baa483e8fd505d107e8dd187282ce9ad5946ac1326eb42b086e83749d3b5596958b0769a531a2d465d415dc116504ad0b7186769d615a22c30665d4130c1725a8ad33c08f62d4131d070cf18631d155e59957c0c55b4d5071ad65ccb0b4a16a2da31616a11e61ada5d9aa1ba2ed6161c1525685d815ac5aca5b4a53546181865aada172768ad33c3165dce3186033c61b16cb94608762cbb354dd66462ccc85858b18b564bb8ac942d281767c9155b4ac9612d432c7183ec8715929c27d9730cdd27557)
(br 114
(k 9 13 0xdf564b2a862c25654d19518b050aee30d6d0c6b220b96358b06590a2856d564186758cf5854116d0df33e62c31e5b8cf3ad612caa181812ca5a98a758b29772d42dcc53ac14e2b54104395a5aa626182859d2da1865dc5dd41634cb1a51be0ad5058d06fa82b699ea4ade33a2841322a4d2ac2a68b786e45599e61ca7161055b1e538dc95f5bc1d6b7b0e5ba8618d0cf5958b1c91aa0d94c4678d51f2d8ada19634e678658c195a759775854158c14130c15aa099e0cf50430cfb21d7704182da5595aa08ed33c2bccb41c0c095a315652b2534c31be9b82c6b7a6216d4c49b98653413158ccb37c594ac8b295916318633256ada534ab33ca752c37c0b9644790b91945a9862c2658618316988b50b510cc323c22a618659d65bb2e022cc096a629d60b69652b2988eb23cc3013a8a9312dcc31be65ade0cb58cc58870b68f21942925646517204eb22b78c51723ca62534c329c372b695918b18ab083e85ad59284d533d57)
(br 138
(k 9 16 0xac8bc9592eeb089bb22177584bcb0e0c70cb37c26ebc986c893a1af30eb08c0959029cc393a658cf186b0b4a302564a158d4d020e5a88b16a3658b13a5b8c7664c3af231643461c63ccab32b68654b5b326eac21ab3641915ad8b6656518b1d61be584375650c594ed58f21615b4b5b0e2da1ba20e32ade9996455929a4eaf62f232a32d730c09be5b82d6b09795bc32ca761d6350c2ec618ac96a2dc1712b25859532c5645c9865383147d1853166550d1fa0fd2c2534ca8cad296d2de5b4b968cdf2e662c36641ad66c45845645ca1a62d95644302644ac9616dc5945c96162c6296a1616442a5a91f20df43559275bd0479961d64f8c30b69d65b81b22e47331462c584d90c5b524e9860c5434cb29c10e23c53b9613e23c53b665ac274b0937047ada5c9865db0e13730c1723149b16e30cb09be04eae233ab08b0b166182c25b9b22e4629be53820daf0ee2c2434a733c17a2e45a94e0b5a625a99e71ac6ab83656d29a2eeb88b6833d9916d3657104eaae053b16b894d4dcc368c0f28693709f19629c3165390726e57b9e0cf18ec5833c63b16af96f0cbaee21a5384e98eacb5632e2fe0facbaee59416a2e414e3c8b9275ad17765d6d6642bc10d23cd698638d3719e32d635e54b)
(br 126
(k 8 13 0xbc98b17732a61a0e3163745d83326e90762d6550c20e374c30bcabe316a096b31c0b5152838dd30c186b28bb981131316c2ad663b0e0dd62c3757718534a30a375991856f56b275490df0c38c396b4c4664dd5c4634b5af263830d713022dc0a131d8d1a534ec08638c3142374d2ae2d4a9a2ee33e364186332634c716ec5a625dd710c6b5ebb9ad3666e5d731c770d284c8af5dcd698304c8f614e41b4e63b56bca82b185c45dc61aca18645b5606e98637c2febb98eaf93a1be30c6345345ab0218537cc5ae2504bc98eb1a960dd664c08c302de4cb32618dc9a5364364a504e9862a4dd5c436461a9a0b73641994c46158b274c352557)
(k 9 17 0x23d5f2e28398633c8b5243acc380992e48b33c63a0e19e7ca860f9056b4e67a86b18136638b93b42da5cccf1864589b8c717a578bb9370cf31d6352c16d2e4cf17a0459f2628b92b42b4628b905f33cc355c179186d293a2f42f25a8c098d0cf30e338d28b51d64595a0c38ee16b4c4cd97714acc96a14a3ac98b4a4ea922ca61c57ccf863b1605696e5a9d6cc85b4f905b96a75b02a1861c62d9918b0eb5e49d6b45e96d09d2921771d6af856a92c38594ad6658d50417262c6194e13e2dcb5019630d31635732ee584b8b4a047ada0fb17233d6d634b50bd0ca2d5a51492b25c4584b8b4a4eb7a1961be3ac9f13126e6187596e0c58c5a1a9894d634b082b4f929a62c61b025382e86191621a3c976c3823cb506a9422b2172b68ca8759776756f0d8ada1d63ed9d634b52740cf2858d2ca5840ca96e2e49d2d56d2b40a12dc568b91769884c89515a67a1accaae09b13129a538a08bcb4a29a3c98ed581be5a94e5dc568c721a0b798632c5caae14a33a5b53131c132ac96d29c9d6654b0a708f2d4a59570a103acb73163196a5686a8ad434564ca99d0c3156286564b714e5a815abc875ac2d699d5049d0a6833c5294d31d5930e52cab9b95c452d7919d13aac94d17429aac979254a10528b70a761d43067b1638d572d42742144797a17ace899038d8b30e539770bc93a2ac5088f2dcad0638b72ac458558b71dc479aaa0b1a19d5e426ebc9592e2a59611610a10b714e5ab3a0cf62c67447ac219e19e5b8cb5e4ad18b2f25ea8226217aac9712c2ab8ac9712c2a6b4a29a4346746d033cad14d3145d12ac6855d9d1875842dc4dd4b2ae568bd2d42d46280ee2dceb2d4ad17adc8a695910d17a534956958158cd9))))))
(br 138
(br 156
(br 166
(k 7 11 0x274a88c39672b217920551284579690bb91ac696d2f25a4c505b9865e4cb0caab2186b681023595930c2ce359be1861ac4599ed39426a8508508b29692ce5398e053af2ab8ce9795942f4c3ad26185a44e9795ec13a4a8810b498a2c4a55ccb39be9b859c59ca761c5a45a4815e4e3)
(br 168
(k 8 12 0x354528a91a20a56547d2ae5ad952b21528893ab682f2c299d2f46145adad33a32a5398e32c5acc35b49d145a50ceb2aaf8c5ab25ac36e61d6b5b49d0b5b2a2be619fa316674b285aca315e6a816e1aa61b16688ca98a2a56d6e47915916b17b2feac85ecb5985275ad062cbd0c76656b05eb9aaf9faca82745e8c357cb3b3a2b25ac55cb59862d61b5573325ac63b2a6e430a1865ad99275594c416b65434a6e463ad6acb320c729c59cdf19718352cc36b4815b4a11850ca98530cfd02ca538af90ec593730cbd0b918a32c0b95accf29c55cb39be19923c314a70b0b4a6e55729661ada468618c3861ada8883166886198b274664a16b4548186c59aa26262c59cdb98721ce30870438c36dcb3b5263acab58d2999031ca16656d564dd)
(k 9 14 0x5dcc5af216eb68dd18b2f22da3b9c60a969433c8d0bbad663d6d13a3756118b2da18e65d732ce04e98e2bc31cc5a0e65c18ed398b2f57306acbf997734bd17f63432e508d284e98637d8b5b55f6542bc2e65c8c766419929d9738c14e2fe6e95e2745fd770b706b13a63b6e05cb322744796e0cf9936e59929d9762c2ec5a8af18e30a4e8dd3a4634b685e96d16d664c0bc21b55b462c62d3f635a504399e31a16acc9c608719e5789d31cdd59d6b56432ab08c28c293e7182ecb70c29595cc615a529cc30d506a91adc87187e995194b08314d5235a518b32a444d0af25b4b0b4a1a26e93ade82e4a71ba2f231a3756132c159054adad996aca8529a25e462cbbad671a7e09b17232c5b9be08f62c9b9860b2b166883989b3142f42c22f9521364e98632ca71792ca584614704c291e16562ca709d2dc5953730cbb017a68b1653818c2d2375c16ccbb21c6585c8635796ccb58374bb172d08bd27ce361d570888a531eb28cc8838c714ec58274bd91e315115b413a2bd6d0cc8af13ab6a2263c5b42da6e853937234af1160cbb1218e23d83444b093a61b620a768431c31cab1ab30d650c719614e618558c198688adad18ce8fd0c5999594d090207dd7757cb2b324dc5b4b482accf18eafb168885a4b09863ad8f5e54b)))
(br 152
(k 9 15 0xb2a1a165434cb07b05a99e408c396d2e252833c4f8a73422656505cb72b6ad6718b6818921ccf13acd86e8cb695670b396d38cb502dcb68f28682650d33c2ee64597312694e35e46fc5d8bba1a0853122650d10d2da5c99e3165b455cb3b2271ad6ac8b19671320618a761c61cdf58c3756763c2e4cc85c9fa1423744c8665912f24e8bd6756b061b225a416f6449d17a5b81ca448a964416b224bd5a42742a45ead66eb3ac4813a6f8bd6155916d05b8a75ac638c32f44c8264e31590c59522f56b31cdd5940b95b57f2ca2da2642f4b6b9e3f41ec4c88529c508995641327e94a638132624e31b331ca7375671970cb8cf62cb9033d8b29c4c9c6ab82644e94e37c2f42756d0c58c3132638bd3f4b70bd2daac8de85589d6741ba2e4c33f58f5bc0c72f43f46e986b78638bb05d9ba31ca908315e5e9c61b91bad89870638cf374a90c319e728548548538b93f4c316e1fa1ba4298e5eb160c73f44e8658bb18618632c9d18e6eb32b5b2aa88c3866438d9d61d6b053b0e37c35ac3ad616714e5ac5b99616a16a548a52d667b12b682e4cc8fd18b1322f59d5ac08929cbd152264152b59bac485c9791875a438c63855b1e2da52ace10e26c31d8b16d2dc32d8f5bc13232e63cc395e7196f02eca738c61cb798e32e67b16b5b2aa88c486657b2c60b19565ecbd35abc8678cb9b705bb6eccad25ecb1ad6c68dd8cc8b918e434df0868f21be728e48c73324eaf619b59d3f06eb123a44caa2caab20b196933c1bea898ec58544b4ad658ce317b05b9be5ad692c6868c58c88c7b2a5a833cdb8c762d6b031ac5b2e5590d18e6fadeb2a861162bcc4818ac4a221423326248d6856d0cbb1ea88ab96d18e18e60c13a58da72aeb895130da31112e217a3925c8990c5a7e58cd956413a618cb0de565850ab96963c5a463a22ce830c2a4cf65c684889591d42ee618c7067b1665ca76b56d5e54b)
(br 168
(br 97
(k 9 17 0xb498962c508a68d55e4322b296d70c30e62c8718b55c8b0c4b161895bc6255f65426c50ac635a5c4548990584a9654b88f2ce86a9572deb685384a9691f45c83c969172478af971081654a13f42beb08a118e1695ecbfa6ea696e2c20c7087354c39ba1a229cc88bd3f58b05cb162d21464c9ba5e431ccc82e45918e2d2264dd62c2745c8c714ebc9fa16f5e4628c485c9aa2d22e4fd62cbd654146dc85c8548b96658b07e95732ec58c70791726aaf2b6853844ad20ccb225a4891523786542e9520ba6b489132508cc8a70d518a3f5b92c23c82244c93a0a313eb48578a310e4c9aa1120891f5a931cdd6756b19d16f0fd60cb883524c9bab28b89651612d2a58dc8dd152285b1346b8965312b78dd85499761c4ead6ceb160af3741872f46eb52c2814243b0e1833124ea0e13a1322a5a94dc26430eb595253b3ab185e45c8796b40b962ca12d25e85c89d0b898517ac59425a4fd062d99264b49baca8315ad152172d48c5865446b165cb320c59422a59518ab482e4c505c9166a85c4690f24eaf2b6a222de16369c2f4b6adebc8615110265a50a157ca593ad6831c4e8264a76245bc4ea220b7942438af355953742845c82346a94227411adc97288adac5ab20b7b2ac88b1b0a5b46dc5349916e2c6838c2942d786e4a92d220e29c2de489aa3324eada1a229c32a83ade14e558359aab1b3a13716edb8990b0ad61952da4e8fd5bd075e42de2ec57a6e10e358b704a86b2bc518c18508ab1722a451ade43a0e22216b2de58ca593ad685583c8992759d02e48d13a88ada1461469b8584810632d68884495928c65499274dd0b9156274fd29d8b0ce94d3124c86a8b794d29629a9b942bc8d68234518a16e56d2e433ab196d16d5bc9b8b699d62d693158f)
(br 196
(k 8 13 0x16eb797a16720ec8969674cb19e0bd29a658cf5e42342bd8f16e658c72f2a68fd33a0cb5ac2c62b2638b38c733d6b2bc629ba4c82a58b0ac8a9654bd18518ad297a2b2a685349d1fa328c38a55a4564c59ba638322ca99d274314bd0579c631eb0a9a15e50c629ba6582946288d5342645482bc9918b2a56b374cf29c18b63c316578c598eb59ba2f414ac896b03d2f45a4fd00e362caf2640c762da92a56b3759508916e16f1c65ead21c60cf10e316539c635263ad66eb3a6885e431d910b598a46863b0a18e2dc688c56749d04c8a531cfd1610a5132274c7534df)
(br 218
(k 8 13 0x3164e8e905ac63b165ead20b59796b49d1e4316c7829c678c762c5e9635acdd0dc9f261c5c9a20b918adc9be0d52e462af2c78bc86f9aaac80b918a6ab723c8718cb0b933c3e4c523413aac8c53756b5b42f45e4a70c791a64418ac795915931eb3ada3f4df61418e5380bd22d596443145ead2bc812a6796e0a714ac398f31414a61d6931cdf5340fd0fa274b90cac883323456d1f43146593a3f41a232c9d02dcb9344fd6441f415e37cd13f5b91e430252874ad656417ad49597842ae65c6f8af3545e89906f9727eb7246837cc51a22f43f4b90853548899d5b43e54d1faf2831446ada2f47e816e2f4fd214b96e4235610bd03e9fa2f4b914a63ad20a313a15e4cad60c5ad64c8bd3442642044e899564a737595)
(k 9 13 0xe30b390e4dc539763145c817631d830a72ad8729429c314614b937d1117902758b31cdf5641a219e3456718e71863ade19e3446e9762e46f85d8a92b22e56721c539070688a72ac344870ce9952746e8a91bc5298ec5ad61591766e8bd04eb5a0c72642f4bf853899375110c71762fe5c82f4b5b16b49fae68b48c7952b0b2a30e32ab08c39cd2d2bca9a1a22de0de15e5e47b29cc7050b6666c28cbd857b165e4a70a314a688316dc8dd3545fd615accf0b799e2b231663db930e136cd9720a1294c70791615a46b4b9314df5b456462cacb221ad2746e8fd04ea222d25fcfd734bcb2a2fe2b2c886ccc7b2a565795342e459cbc8c797929c689c618331eb49792b2b78564cf1762dc2d2ca8b4a223f4a71ad2d26f97919537231eb49793458b5b5e1204644468acb9a1994442a45d862ca91590f28894e18f2a4d1654dd1710bd16931d650d10519a229cdf0508dd5acc7654fd1610ed94eb4996314678bd58cc08b48bd5941635e4a11ba5a462c63ad6b8838d8f1636a417a509cd322bc8c584fac2b4b2ace81765bac2674bc82f2b09962fe6394e161314639bea682ecd518a0b95ac839a229c146629be1ba6782de15653b168886fab23025642ac378871cf6a43f4a562c33adb98744d6b31c6b0c8ac65641a25d8fd07eb225eb162f235a734bd0aca225a463c6ab22176315613742d6142638bb6641a22f58b5a40fa5cb227eb2a2f218e538628c737d4d205cb))))
(br 166
(k 9 16 0x10d16e65823c6297632c8d0d29962ec5bae21c6c08c70c534231c4085d96e0bb1c6c79a1695610b197b2aeac8b3ad22ce55cd18b16242ec2dcacb4ab0818a2ad3f2d24082dc52b12322ac969434cf0b4ace2c219633d911a1366b3ac63125a55738c226ac81ed735a4c71652d218ab685286f58c0dec78b196eb08d98378ab5a4c7058cbd0a532c63b9a102578a19670cb58da138d8729c32c296719372840d0b0e718c736459c356b3af652caba1ac8817a3795e21a58431d6d61d6905b95932c204cf1a10c769c9b9424c8c094b0c094b32c2a4678d938c17a364e302bd4b2444e9966ab220d938ca10b3a1a0c516e899816ac63cc0b0eb4916bc82d29b8b194b434a70868a15a48705095210d29c8d3144a8a917126e509b230e2842844ab22bc8255610c0b0e395370e52c618a2e6674bf9421b24a8a961d0d5a427455cb49aa10e2c653a1a3021a328d570a730e14e72ad29bb1e3788686457b2aebc8539370c38af4dc53a1ab48468c8ae20a923589073479142bd94b30ebc83156126e14e4dd0d5a5a10b696318726eb49421792bc4c85ed831692bd07314132b1937179584a763c81072af613a176c38e503f8950f22ecc5142b4abe17b0b494ec3a6eab8169394b898ab0ac65b819e509aa5845ccb1a1a142bcab2618538b69612b214ec08f213a5e4c39812845ccb38b09596ac5b5871892b272b4a26e04d94e60cc718632a30dbd0ac98e30dab2744dce519561d91033ca7314618509aa2dc2dc0b714e4e895685910c1b0e2ddcd5856309b0d2b12604bc98a0bc98a53a6e355570a318e053b1e408728d58e557cb196eb08142429611b226cb718616e3565b4c396321461c9b0b7584c518e868c0814e628b76ac7906198a29c528b7395375a4df)
(k 9 13 0x189664d5b762bd67065ca72bc21c33e6dd8d6ed995ac6342e453a1a31c63474831a5c9166a82950d2dac4b3215629c5b9ca6f865c639be5ac336ca86f9956647906fb2a14eb59ca0d55e46f814e41c9b66c62c86863b7ac8b2a4eaf634e16e3026b5792d6c68c0867ae614e19e29d731a76456716e41d9558c59cbf8ee1acb69720ee6e847847b162be102625a559ce316e18d2d46e8ab17f2ce5b4b90b389921cb1a1a0d299a2e56105e8d9644850bb1724c9c60c6b36b39a531e55c2ceb090d156b19965385a8bd1722ee5585e8c89562ee4f85e8b9132539b213e29ccd19b04899a2f44e94e1b94349932c2e46a8264d53643556d05189112a27ce314e6685c899434cf5e418f29caf33e5dc2bcbb97610d2fe62d7710d55c538bb8668dd2bc35428c5d90210d29c5cb1243ace678b38695930db9bb5b464cddb4abb8ee34a538d08992be14e28c5db16ab9c6b5a7e2c613ab68d68619ad6146acf08c713f15631cd96343125786aa7eb6b1618518d3644899a275610790b918e30d914354b)))))
(br 134
(br 152
(k 9 13 0x33a528ce98b5942c66dccbacaa185d8b599610e14ec596533d571850a55054b017b65d4b5046745694ac285e55916d2b2a58b2a861992f6ac963056a523c2acacaa0b1a02dd6550cab8c2a96d88595631412e231ca532ec2a9655c61c1bed596316eb2a86ce8505a514161462cab8b7286b295ab499a2da057899634c7504ab94d16905b952a6837d632966656d2e2668b4858d4b504c7295a532a0c753463d4b14b0c7534a5614fd0a68ac94d6549505e429d696354b1a116ea698a16b58c2c6c88644cb98f21463cad5a53f061ac62dd4d594d90cb033d69625590635895a416ed8816e6fb2eb4aca1be2dc1beb494eaca861be0a72ee618df5b415630cdf5654b04382848515a55825456aca5b9be0a91725ad6316e172ac9862c60634578b7124a16255933c1dc5b859cbb8ee2dc8314e16714e528b7085564af32d4116d029c52a82658658c537c2a4187695a129cac986b18b70594c529c14e5dd6533d57534e5)
(br 148
(k 9 16 0xf631c29a5b99e15729a2a98d29429c678a50c5b3a6245acca98f585410cb14a30d4b614654a68658c7141534a50af2ae2ee535ab0a529ab18528a70658a7234a699e3453f215a50bb9634fc58d410cb1022954b029ccb63c33c5dcb705293631d891872f242b66a6aca033ac59be655692eeac8b4858c58cdf3625e5695954b02dd7759429658d7716333d8d0d29655acca86196e0a134a6559f1652c6654ad2956950458c5a455d7927c57ccb10e2dc2b4d28354cab1a5099e161156b49a21775942eeb2ad216d294b58b76354105bac21655a4c09611952ca5595a53a7e668b4830c18e63cdf186b1ad2a596d029ccd38d3f02dc57ca562d6916918e718bb15e26c5b8ad186bbaca6545a438d3f5b415a1566f8af3341365b4c4969294c7186b1a82061cb3b422dc9530c2941775a5831765b9aa12a16958c2bd8716904dadab1a8216329c4d9be528b731d4d3f40b494abb8c29be2bc61ab214a1a12b2618674c2a6e31630d9737d6952c16e15e5382ce4394e518688a72accf1590b095929d951672ee2dc53ad665a7e0a59be5285685b96b584cf03dad214a2dccb18616e1dab099ebb8635690cf18662d6558d410bb9591770b38de33a61cb9b02d08b72b2b481ad690578f65395958cc30a311a2ac1dac88a0ad2568694c8ac62d2b395729ccf058cb497b17b59d952ae538b18b4ace14eab9be0af29c30d77504cb534e5)
(br 166
(k 9 13 0xb1b42618d593f2dc196b19412942bc5387b1ba173584bb99e18e26cbb8639be52b2a18632c6382bcbb96330c65b1e2c6214bb90218e5dc6186391233cb70658cf37ca559427c539a116e0bd18e33d952540a11bc6d3142f4638cf0c36f4254bb8c79a158d650bb99e37c5b85e8ad16e45822ca11762dcc33540b18de31da109f63c6d16e62ad22c62ec61d83029cc309531d63176d08ab9690950a719ed686591eb19021ab5a4b7694d90a10a921c254a70254af5a437c6185a49510a53ac6638bb1690509aa254c3061ad25e9021062bc3542eec3aae5d8df0b190e1322d25e49529cc363c12a2da44ad24fcb705dc5d8af5a4d517a0a90a9132c4ac6167356595410a71366fad26394a7e86f8548d92b207f234c88af1323d94e565631773424dc7f09b8de59c8726ec78d62dcad08f15e28cc50a90a92b2578c529d6930c30e2c6c0959187152b494e152364d89812d20b1b22c496929d650b496e2c22ce618a50f62dca76ac15c16eb48ee03dac64fda70655a115eb496359ca760ccb1673061772dc519da33e625410870d8b22152365a529c3b4d08c19a11b2d2ace565631672822ce2dd612eeb48235892ee5a55733ce5)
(k 9 15 0x9faf206a99eb7ab22de2ee4fd6b02b4ce912af94a296acb0a057912ac8a50cf30c2dc58c892b5650cbade5acb18448e90549992eea596367c5694a0ad62cac8c315958ccf1792c207732c67b3e2dc0b757d852c22c6bc95a9fb1a0bd15e31d630b18af59452cb69890c758ca55dc2d65b434466aca71a7e7e81ecacaee0b93122b453b0a6f82dd7732c26429c5b82356121ca92b2031aac8ad31252b22bb96d2ceb199e0694c6ac258ca905b8a52a589099142ac99e0af5dcc38585772b25b84c94e65a7e728638618a569418e2ec5bb166a831c5d8b7294c7ada14a30c29461b6658d951792d607f2b4b70c59b531c5d8b7295650a714a13e57862cc2ab25d85399e1855ac594c2ab263821d8b2c65dc185224d51758727e2bcbb99504a99eaf89f8af2eeb296e0c5aca4494a5682258d0b694ad2843865d4b29465c9bab2c2819626c792959567c2dc355591651651aa328339632848930ccd027e58d6d67cc494a0c5b3a5ad5f0c599f31e5b475585850b707b19e4a8d98d48d496d6ccc799d58ca565417931661d635ac5b8678b718e32ca5594a90bbb122b42b4a505c8a73122dc5694a6f8538c48ad2ee3d8c496e16718f6245714e5299610e2bcb58b096e29cac9863165b42ddd71775ac0872bc3c9aa0872bd89564cf39569))))
(br 166
(br 148
(k 9 15 0x1950a52b230c6f82a44ab2a50bc232a2b2618c396337c254ed6943065ed612be12a655635046543b44a8ab96314aca942594314c38df09fb3e5cced0b72b261b4ac086285b98f14aca979167059ca56ac790c70a7156b3862ac2b19be057af633a2b56d2ce5284a96ea08ca84a96e142408c530d6933416e618334df1a11da16716eb4847aae3f85a4b18de3b46b30c282988ed052b2a5056733cad05b85b8a3255810c31be0df63d812342c29b91e618ab19e37c1864e9811561be2896ed282bec09772e65b84dcabb4211e254b730c678518b116e6fad26282ae3f96e0a3186ab9be2ee59d4132c16758c11eb197b2d22d25ec2358d59c2f6d08c555d9532c32c5b8c537c0f2234b495731458c58d574c417b5a5951da5056733c564b28cf9bf2ce61c6f684ac8b75a459c2d2b38468794c5a10d29025a4768b7315631690ad13a3782d261c6f6748d16931434ab9a92ab986539ca1692ced096d18e2bcbb8a08df18e2542ce70541614a51732da5dc6196e1be1762dc619f6ac829c8513a2da342368b99872ee2e6b685b86d13aaf8f2e682bec08b697930a369957b42daca8705e15e4851770b75b49d28457cb281b5c113a2f56d30a1a93827256d16d3022555f28437cd0863d6d2ee4084e94a46b4a17a1f2254790bd14e61c7d90a1f6102618b39be31c6d5a4c50790a513a2f42feaf959254704c5694ed4e42d255c59cb197a718262c394a14aa09791a532a58ced33430e58ccd37c282bb829c50aceb68afa960b3979504af16d2cec3ad20de59c59d9507b1562dd4106a8a52844d8a737c61438c4d94a03d8b720daf2ce4a9dab198e14e2d2654951ca16713a1671636546b05529ca12546a834ab192a40b4216705394259d63254ed05fcc2ac65a43f92a26c1632550729cb730cfd)
(br 152
(k 8 10 0x1872f605397ac8861987375670a0879364132d08b718d18d364c494a7e8c384c8a56cc5b959545630dd4e4186c185499e142272d294e2c64e43227a9fab19391bda114133da5364504365a53f5630bd96737c58d8754430eb99674e4a5059ca75445449c858da5334df2f2acb4e0fb2f230a58cfd0c3aa24e41322ceacaa2ca9ba4287e850a721672c653aa27a87d9411572c67e830eab9636342c666b4a6c8b39651672da60c59cb1b0e53aa22ce5dd39294e3)
(k 9 18 0x5657f2f2179274315875b414ab68ed2b2b383c9671ba1ba3f45295e2dac3ae632a614d28a11ba29cc18654bbaca60cafb0e2da19e5e55f2cea8b4e1672ae5a45b8b39be0cf2d2b395716ebca262ae16eaf8c3863b4eb9b2a30630c30c16ec39673ecbb1862bc6596718e2944fcb760c15e2b4508852045b99ed9818a5b96760c3ec6183ec87374bb63d6d0835dc0cf2fe274a130cb382ec58ace2dcfb564d50a50873ec5385444e98e768294c70a898e2bc5e9ea5646a94217714ebf96d09d59c5645b4c19767d82a4524ed5b4bbb0e6e82ce458af30e6aad27185d81d6b296e29c294df3145940c5684bcaaec09671830ed186b2aeec38bc8bbace5649d0c51aa32a16ec297f5946cd672b2a8838c6e98e2ec0f6564c729c14e2ec3022ecc563d650c51aa29d692ce2dc2d21a52b462acabb8b4b2a4095930c169604b398a7d95e9b8b38cb1c62ec2a25ecc31769b8b48d91071670d941d8330c6582d243ace4dcbb354156728e308714e9b8ba0c357c2c67e83644490760c1512d2af9125d85699e6ab6a0af1835dc68cd59774fcb199a2d258cbb9cab08de8b4b2a0bb1793f42ecd51cab4aee9b96e0cd1ab19e5b4d958c9c8b196d0c2a72364f55442e26c8b68c48a194eb19493f430661d674e429253ad2da8a88bb0b71760cb5dccf85bac6b89b2151274e90c997b59caf833ec1b82b69774e4254b8ad26a8c182f4d919ab1857ca1ada10e29d6361c58c6346c9632721fada8eebb85382f5512725a4b18de1fa2a4b119a0b2b26614c4a725a57759c06f365630d9152265510c3ace9c81bd672922c6a1ad2639c61b333a60d690615391b2b283559d5a57b0c2b5262418ebb9835a417acaaa2b3a6e528b18b19892f27e939074ac6a88b1b6a0c4ac613a9c8b1aa2638cd38c5dca8a6e2c6395613b541)))
(br 182
(br 114
(k 9 19 0x6945a4ab62c29c67ac20a537cb48dc969344694619771776e5a30c30a13acb4b0eb782accf196314734565a56145bc5bc5599e0d61952b4538c7b163156f30c30c629beb4aa211e37c438a71861be15e758c30544d11b25b8479865c8cf017c539631635acad33c29429c5b99e6f8c32ad8b06c97a31a1b22e4ad1fa5286f859c7720e2921e45094e5dccb0ad33c2d2524b48a519eaf9656343795a2ee274c58eb3646196ee28538c32a21071f2568619fa624ab05a4ad544b963c37c618cf3b41963d8659562dc0922e569625595bc0af1dcbb9070839b25dcb732c5ac558558ad2945b9be30c1566c8b708b1422c67cad60b7284438af1863161e4d1564cf354634b4830d6f2ee29cfb0538cf6343b4679590c30cf20ee6883aca5bade37a5dc2dd6960d8b5854106fa960cab22c7aa2294ac8a58b1a861fa2d663cad54430cb96641512ae7596e18a6f86c98914928256852c431572965045f29cc306f96e18f2d65655108752cc32e46782a252cb194e5dc439862960b72842d62046716e56b760a095a529592222dda50a716eb199e2d252c214a705f30c29c5b99e6f956c58362c4aca0851faca86f8cf0eb2dc61b8a33a0b765c5295a16e30cfd63c1be2e485565510468b5594284334619f6aca921a129cd18538b918665c69ccbb126fa962c619f2ee6583c99e2dc61b8a0fd172b1b1e0cb19a5b8b902f4b95a589565415bd31)
(br 126
(k 9 14 0x2d2c38af0638af375650cd16931ca50c28d50ca98e18e6f94a30d6904e98e30cdd54441c30c3749d6f40d537c27cb48a738ca50c30bb38cdd55c2ac16b15e6e97671a0e614509770b594ac38b595f1c629caf13a63a9209d18f2b452863d65614dd0b941d5100a3204b53542bc5387b1566884782d452b16284a715e5e9c69fa72028549334524a898e1722f45d85acc716916e31cbd5459521450ca494b04eaae5bcb193f296c49952d4172b89950a8949312c399529c19a2e47702f5955443755729d6b05598361c52cb50caaa2b598e04e9762de5ba9252cfb0ab17214b2accd052c5a5492aca731cdf2953102bc5a86849f0af57ccd38d3f02d4b5b4a5e53f1be2ca618c7525290b488396930c4c4b49c6b188393f5440a761c2bd674fcbbad615a2ec6182de4d8a71468396a768b18891634c40bd26d6f0a913a23c568a72d261a0e4fcb70af0bb9692ec0c2538bb36434a98862ca494e27cd9334e318b1631522c69499a354df1632920ee59d772a20c3951336b793616315ee099529d070d2ac652d31058dad6d44d8a11a51512c6da97a2a42bd495a4c729541)
(k 9 17 0xc366430caf0d2ab218734a48a92a88ac8acaa2988b58186d29462d44f8af02b45aace6782bc5aace6190e6a861c61aa214e5ac24462a222d664d5979c61cb58af1871862ceb5aa20c9aceb5ab2d298e0871225683c94a2d421d6b05a89115235855dc3222294ad0a94c5a538d39041d87584c4857cb08afb1267a7e0a16644e84e831a5a8c55853f4a461461a826682045498e3145c86795a18a618565a510ac28638b29021722a4ad186de82a45c95a30a61a82a8810e29d3f2ec5b8a898e15a5847195133c37463868a8213aca8639510b218e234718dd2a419e2f4639c64883d89b14668999152638b717a4eb4a528a48bd0b9ab25241e57720ecc86e8a4a0ec3862caf86346358b584810a738c5c99e2f53f2d417633c850c32d45dc0f2528bd16a29d0719e1672945a9872a26e98e17631c7585699e1b32ec678bd4fc4fd930ad5dce35943acc3830ccf1d641d5105199e9f98a9c9da0c5b261aa5bd0758c27e31cc28f9274678b90b910719e6390a19e2e42b2c28ac8a53068398e3580ab32c679227c9852b4614c3016e6a99633cf9365510a899e1bd33cdf04689d32c618a107914b2d4cf04699630c508284b533cb96642ee29ca302759714eac9832a283815e428b722c16e5790608516a29d5916e0ce29d6b2accf0a08ab33c29431a5c99ec29bec58bc82956716e4fc6e97760c3e4df18618631a2ae52dbd37c2ce55d6b2b22dca30c695f141186acace1865e40d6a08c362d7716e5799e6a86e8a5813a558c362cb9abe8384e99307b14259cdd055a968394e5dc41c6f54b0dd076ace83aa2c186e8790a50d12825acac8da57830da71425fc505670a35ad5133cc70c3b8218ec59671592ae505930638d6285770ad16a1ac2e4568b559c294408a88da5099e0af2f42d6b38d29415e4cb01b54114e57859cbc9021021aca315a5a99e9f831c539420a73b462429cad5ad67374e34e4f5)))
(br 178
(br 156
(br 126
(k 6 11 0xaf1776ac1c65dc4d9765a4c28b52ee719aa2f40a75258715e544c72942ac2c4528a594e28252d8331d070689c69f85ad5117618e0579a2569c6bb82bcc3015e43ad6688a89767186194b0c3544c762cdd)
(k 9 15 0x1a31865ad990bb61d570b398734431c62ad630d5118f04dd9d2ae618638c368c4dc63b0e888c394a0e318e30c67ac2b5aee2d630e2d6a894938d31061b465ac31ca90c761c14e61861861b0e38c67aae31c79014e43ad671861a6e31c3443c8630e318e52a9657817630cfb3469b8c798729415e2ecfb18e19935ad2b0e88831c618af17629da50578bb17a6a8579871872ec5e9c62ce6390e63d6b5458b0bf98e10a2d4ccb160b398606190eb399e6a8b386d4c4ace65da538c59cc5819e57aced297f31d6b0bb15e0bb3546d0e319e14a5d90a2f6186578719614fcb53ed59010e758dd2ee29cbb16e6884798314e2ce2d42dd4111a2d5672ae479773ac6e9860ccaee62cb505a8c512ac5977234cf0a0b165dc167565a502950762cbb8cf504374a966419d62cbca9631659d5917761c7918b18618b2fe59da541c16b744b38c30e58fa59da562cdd544c7030e5398e838618a5861aa25dcac98e6e8bb97b16e1366f8568548b11e45a8bdaa2619d69b85fcbb8ad02b48708729d5162cbb0374bb97a51857cab95121c9f8a7021d8b2ee429ba5d9a20b397f14621d8b2ee6e98e1461ba5485dda514e62c29c9f88b5e4b5021ca51e410628c53b16a88b531ccf38ced0ac98d234244ad0b390714e618418a707d6345b8a895a67b1615e2946e8df0af30c2dc1be3645791ac681e4c30830acad6b395e6e99e6a81b46c8b50a88af1b4564b5374c34dc54429cbd1072ee33c11e5a82d50761c790a50a51221462947941d513b414e528a90f22d45245ad592bc28c53b0e0cf14e59da90489467683c8bd564152d298d29551374c70a918e2d433c33d4116a5683165a8c733ced0a315e29c2fe28c54b4a5293116a5e8528c70c73b42f45387915e14607727c53996548316a894928cc75ac2bc518ad2d4dd38cf5))
(br 148
(k 8 12 0x37c5d858d690639be52a960a516eb49070b75dc31c5e85eb6a2b461883af214a2dc6190762d635040b531c61aeea4807d5dc5399a71a7e1773345e8568c518b30c75aae0871529898637c294bb99e468564bbb1a3f4b552462cac8eb09bb16565690a718b32e3156930a6f814eac9867d831658ca733c186478873ada352c053ace3d8539566785b9d6062ac6538d132d3f0eb06795a30c0ad6356f18b58d312dc15ade85a4cc8cf2b42b4659aac68fd2940a733d8b27e5a4988c597758d6b504e5)
(br 152
(k 8 12 0xb799646b1211a56816e4c87191ac68544ab0a738cad364524a88b516f0b5ad2a186f429d8b5ac18729db32b22c6b590aa898e29229228654ad20a30c694e568995ac5282f56b2b20bb152d995969461d630549762f58f2155138cdd0a4963286b482f59d1492d256aa21525a4a888891a2b466b4a19737d6906c94e2dc6e46e5a36755105a4a720ec5a8619a2f4364b495aa09560c69b25a42b5510ad2b2a098610e18a2b4b73ac68cc28bd0a08a9335bd0b70a4b4a539576745058d32c8f5bce5)
(k 9 13 0x9fb0e0b55bc9fb3230e4fcc315e5dcb798727ecc8d2857a6eb49ba66861862867b325a86755918b2b466b4a0ab26ec59775a4e50468b52d22d26394a15e30c639ba26e1ba638344af38d773f40c6b16654ad5a410e23c6356930c2d6ac8b7ac66591a0c32341d2564911ca2a5a53b40df62c56ad230cfd0ad15e2ec176c798526e694614855640992bccf0354871874dc9130c0792946948129c0a738ca50abb5e6a90e10a30d372ec09b294a716b0a514e409321226198ec581869b95e14e2946198eb19baa88ce8e92c233a2ee62d6166458c2dc162479d633d9930c0eb27e56856b3210a30da92a431ce95443342dcac99630c3ac15a759860bdb4aacac247815a7d96e37c58c1492b56f132759869b8c5819ec595a5b8df19e31a83b1658d6b0b3aee20ec5b1e1616345eab25582b5bd19a0d92b4618c89772d2564cb634d539433c528658cf16e0b56b42dea4b7acc95a0d90cf1b26f5992b4e50ce9b2564768bd544f502b468aeeb58b79372dc58c61c6d4c732e1b25bb162dc6b3b49b8772ce6385a5490de15a769c6bb91211e2ac2de4c89f14e14623c618d92dc2eeb79510a758ced31d07029ced2d671a7e05a4ab334df1aa2d2149674524ad3345e827ccd1692ee5d9b27183b89b1462a59904dd9d1f5691aca4817758ca8912cc8c5a921121e5696d4654c599309b2cebb8e08c588918b1e5b55a4d931ca53f541))))
(k 8 13 0x1ba30d871ca19a2dc61aae14a669c637c5b8c7186b48ab8c35dc18e6258b0b194e0a131cdf294618087214fb2ec61829cc758cdd5449f80639426f94a30d4b16b186a4a523420c31c6c787d94a18638c14e638fb2956952c2d25bc2ce4390714e5c8c596305a4956556f2dcc302d2ca94e5298ea885582bca51692d6538b596a7185bd572d2072b72b79695acc30b496b6b42d25aca72945a98ea4a6231e1863541aa30db50bb62d6955c1862f263ad636ab4a920c71ba30d6754539)))))))))
(vacT 135))
(vacT 112)))
(vacT 151))))))),
(brp 145
(brp 123
(vacF 123)
(brp 103
(brp 163
(vacF 163)
(brp 171
(brp 157
(vacF 157)
(brp 167
(up
(br 99
(br 105
(k 8 12 0x970792b415a1022b448a4224aa593e17211d16a5c9e6438be050a1a2d4768dd21c56823a4a8c53046a82124744b2b4ed25c079242284b5354608b28ed0a5b2e8e8d53cc931dc2f45689a8cba3a15a2d98235413159c0f2524c30b69095a21ced05490e52c2e4142438b630cc10b38766a9e216a534e123c5ac1ba2549315a3385f0790ed30c4a8851c2298768e1162494a6b4eb39a30b3921594588e164c2627690d1622f215a909bb2968e92565c3b0b10b2a42768e116ca7)
(br 203
(k 9 13 0x29c628c101dab388f2a462aea12628c41982b2a4a07911d12e5e51d31225c8a8b6484c131424a60a32385590544ed5942ea548cd15a152334628ba94e3cc1671e464aca6092618a2a4709468683cc624c10e720cc5060ad20c139c798dd5d439c6eae2175242738dd594a91713851d4c4312a58a88a9051897294758cd315750e70b68cd3155932a19ab89a74542f290866ae22da5e5590cd2b219a093314c152d7d4754906aa1211d31a788798a31c2355510bd0b112e629891aa84ab252c06e8f22547130c8486482f49890621cb918a798ad5d416228c3125093118aa5aea0c93cd5929c3543246191f3b4758dd1f65486a9e2ba8324c490e1baac8788ed18635470946a88c48ad1aa84b221ce1ce3ac952b216d2fa3b8c511ea582943c48f27c6a8a728c0baac63b4438aa1423891e16a0f276897142142788ee61810eba8c507d4c421cb939c4745888e8bd21c2eabe96d2e4f10ad18a564b194b3ac8330535)
(br 217
(k 8 13 0xcf89629c16a15a768d51e41513b47f2941fc8c8a895d3848f03b24a538182c48c49da3854d67d6703b4ad1aaba8c8ac627c26a4f99f2ce21d9305aaea25e5d55119a2c61aaa89c20ed544a68baa6a2c6545251aa7891e11d2e45a92504d591294d51512421755b4a8ace7685445aa5e354e11dcbb1e61c239c3849299126a1ce2e462982cf85e5190d5314a88629513cc6259934a8e97d29a574534ae951354e11ce0d51a23747398a46470b3eb384bd952b2322484535690a89c2b3b120e225e8f8a8a1a1aa624e11992a2304e705c98929a9799f3cd7d11521a1ce344aea3a5357964c83)
(br 63
(k 7 11 0x1524c8c51722d4ed1c20b50b52e4529da478594ad06695a798474ad3742e423a66897972ba824a62858a6ab5a1225e0c9a3a97972a89e216a1321325a8b14bce120c374a88594d92b4524a6a3a334478b95b4172baa6a0b919a2c847935262c8aa276826ac991e0992e5253c43261062d49aac61baa8a5e7097602c65a9da3c48f1325c814a264ba9632a2b3a226e85b4a88bab22574ed2b4c3)
(k 9 15 0x312135644c4b4e31231410e2c4c099169d355bc68c2f25b4b2a5e484314bc935564c8b26a88c889ab125bc26ac48c90c51914d56564d090294709096bc152d78e16441e59f17c2a4304c515138450842407a52982629e24780569aa3cb2229c5f12e0a89524d4791c2312294254529521c4f123c3b0738b51c21da384384a114c4d4795d41e4c506294aa89792425c9ce2ce644e112c0c526a29b3e69c4bc66b267591e0529aa508b90b515219f5d4549725447912e2d42a23c8c992e6098a768e116729626a0a662a5e758ee34e0c13b46e8e11a306d64c530eca724c1722f46e8cd5d46a9250548e123d2f12f2421934bc90aa20f121c2a49aad6bab8a19203b1dca693505ad754d5312a4664baa322a258ce1644bb0979211dc2a48c8e112a478a8862a12518909250eb232ba897aa25d89886bce7254668e123c3b4708eeb599302b4669a75acc9aa234e31248593424a30979524649a814a2e476ad6312d1952465751af2d668c326978aa4c456aa25db8a0a11ce3b48f0dd0a89ba284a51dc056b5eb5847d3564d5107691e849462424c46684c492867d6b4d4a9232ba8479251aa2b41da2b5934d5512ed910ac1ba64864cd1a5e5e8d502e56b16b69c1925bcc167d7516b0c9312425934bc304b7a9625e2c4a5848909142608a71c535049419abaa9acfab668c3229a96529ac9a320b912f1628494d3c42445c9ce3ec3269a8624b29624d48f1a2182739d662868cc9a3a4d42d453ac6162625090d5115193474b6a5ea89c2119172ba8979211468485c8c55444d4668e10b919a2d69a85ad3519a465a716b68d750334a12ec4bc908cd2e44846695aa884859304bd351aa2c4f11e63856b425c50dd1aa15a3546e8cd29a68d1909aaa2424e16442b20deb)))))
(br 106
(br 75
(k 9 17 0x2353532e10b1a63155d0a130420c4783588311e60885864c6b34d5d24430464418a4589f1a26090633e64ccb9f606893520c3046888d0373148b6cc6b2942ec3183190b06ca6a5e4a89a63584846b26a4784bd51322484474c12ba1b23053520cb939c618ad97931a0c128462a6a2a292848451a9a4944bc51a6a6196d2d25fcba97d1425e4c9b8a34c0b6aea56535284689821a62c4565355751d1252ba32c4942b2488a54d4c5424f104695d08d2ba5f96a254518a485256d2fa2b286aa214d4350b0c48d1ab2b69654642845d46457d47d352940be94aa898923214a9a8d32fc146c8996069a92464a89895f463d352b50939416762429484aca1794bd7d149304179654a51222e42925d4a51726099118c312b391aa8806b294544ae972d392630c18c478cb08494a359466285d58f0a4b2e618624c5424322c785f94b624b94d452c908bf05f88f2845d9860a4afa624ad424d33b40a6a32d9ace18d142ac93565c57407934cad1f430c2948b0c62c4c50c3285a70f1242232ba89a98226a3148b0c629a1352e450ab226a4a92134c2549a976e185649ab2e63442429650a32bc8b188c93565cc9a3e17215c5b4564c4afa2b2694634565095f57969cc520c216b3812c37946629962fa5e41624d5932c6d38534c52da4d58f0a51a207d3146c9162324d4bb6cc58c69cb39c32facf98f42c34e5d8b395926ae19a63589a8d3062ab231a624bea921a6928ae9494d4254a494b14d292ba8bd05e89569d8d1468c98231234c929490baa9a524694ba993565190154c89625656d2c69a9e20518d35f5491592ca928458ae8d098d5b5c14d509069cc797f11631845b2e628ba96534d2123cf5)
(br 115
(k 8 16 0x6c95a2ec11650982065d75564cca6a2b26996a1a72b44f85e8b516459c6282f250ab2484d35740c48ce16769c6f2848b17624c2da3146b27c085ad229ac6b3e2faae82845a9675b4628956248b090959284d323cc124404d59111a48879394314b38485191b44d45910c4a91e27cc11b241816a4787910c338244bf11e364234b518a1583045a91e17c33b2e49859da70be2543382fc6f07db2e63c670990d9242544d98de1214347d8ced384d48688d2fc6e8ae418a897527cbb1910909ba5d8859352d412aa68484830d64680d63388f2850b3041b31ac6f05346b10c1f91e62916528ba9511211672423597952c4d49f17604d43191e3389f304242338544908ced38a892115cbb20c65cd1863c630be1d831834c6b0c11b25749090633b4e09a9a6234b523c932e40b522c5f0284c897d2c4e507296259c2e456a5e5d90616224c22cb50ad1352d4d323ce1)
(br 51
(k 9 16 0x68ca518672872ab22e515212109394212669ea2d2424f149456497847d9752d490f51250aca4a4848f65c2ba9096d058b2eba85d8b697565d590568b165c5dafa2ea5f56b52423c1e42852130c0f2ac8c492a7a83d4ad1422c4a485096b162ac99aa69a61652b42ea254e50619422b4cd07913219a728f12edc50618cd28430c3c989189524a530414a284c4982102518ad1e4be8a10b9644624c13b4142304c894a14231e5f99a72828d1d19a294f118c294c78b395917d31a979891c4b1921292468ba9a6a885651d1672f20a523c51afea6828d8d10d2942b4a4a12142669ca2b22ce52465d591468e8b4a4a7aa162d618631a8e9250bfa3a374c498d5d4212304668c32f4688e55b55905e9992427a8e5594be8ba9932fe0e55b48eb122eab587a95908f5d57d524334bf975063c63d91304a52ea798dd0508a330c5886094a334f10950bab5e668ac8cd16228c525753c417a624a491e2fa6d4684c89895d4684c49492fa20d8d254c13d54d4642642b5091093c45c860878922109244a33d42ba39589332508be96b17d53429a529091652ba7a94617231a574849ea58b5e1a5624624f51728f8fb0a30609e63b4b906098f1f4364b94742b45f8c11621f62c4b94241427281f65d8c33c415ad791f14272b22364284c129575065d755942a2525970c8a12664a4b26be8d78fb17d332212c6aa230a5f5495ad2f07a8b96240a165d752ded7a962ea5fc304589225bc2847d98617e8488488594d6442de7891a14d284c12945c85b43466456f574c69420b698d6656b47cf55653505248f33252c4999a1492964d59728c1066c97229452c09534c8f126488574a69192924784792666859ca5b125bca32b41ca4182ba509ca3348b07d1420cd2843c91e312574cc9065196213528c162a6ace2f25f4344990a5132518b15641722b58508e9722b4a6af297823cd314920ccd2ece1)
(br 59
(k 9 15 0x65cc30619e2b78c10910a51da3c4b501e45092165cc116312165c4850b2d4c323c04891a5688f90d294e505a9e23d46093e4186c8b50b916ab58c98c60b91e44a92165c179294bf1b21c25a8608bc9892c64847096a3184a8b50b91e490b2ed384d48c8e12d48f24c16a1ca5285e4d927ccb03694a172294d905f51d2846244796b634bc8acafa625a72945ac5acc494a1da2d6ac96d1dac9989295a718c0ba508528769723cb2e608114b19894d43946ea323849096a4986e0bc8d6528a685346b294a10ac8f25e4b902f2528a11ac588484a1162ae98a1754742c56d31a14a2c54d464f50565a12ea508e1030c7111a5098223a234869722fcd905b49a8f2528468b117e509ca0b6a6a728ae8b6ab259c4752f384b522c15d2e4990f323a3745c8e12c41822c51d0619b2304909ea39430c5a8524b52c4e12841ea2963d56f12c6193e32615a2e5970b3b269f86e8ad16b30c2d4569c226a57470972d392614930c848464a48a5879424ad1427280f2244c3284f11722ba07930c2ea8e8ed2426094227c17d26aa5a122ca9095a7a85a85aab27091e6983848c8f20f25c8bf2421352e49088e9e20790d6ac9213d49f0245892ca0d91ca4a88e8f2a6ace16911a618b91c29787a8b9484ad0fb26a2a28f8524a68a4a6a7297e2321ca708f12a22fa8f826a4a8dd64cfb0e5435592421695f4ba97916d2ca5e5932c62d2544a4ad62ea5e43325456d64c5e56369d2f1690dd1e2475592420b93b478aa20d91e24851907892169d0b1c2a6ace528244f10e50c89ba7894a2e446457458cf14d4909ea0ac922ae8bfa2a394e12c4bb)
(k 9 18 0x5d5352a25ac658861514348c97605f9793b47a9763187a8d60728ed0a5234ae8865a8394ae96a61811a7689a8913d49f0c31ea1c47288d1c21a43d47089f8e1584728da0e14bc5f8aa1ea544708a8b2a1c2b08f21215342425750b2a2b39224c87a8b907916a244e1232589764782e4d90bf1622845c922122234294e515d15d3841f44690d2ba7291e27cb501c23c91e244b10244d13c4254909ea3942de5f479162709320d92422c8e50810ba1c2ca8f21ca2047d90d1ba2a87a8fb244a52ec83011e70986508a50469212327a97214d3d4ae857457483284b914a6c808f284e12c4e506e9f6167364588cd2427a820c434991e46684787d106244b1384bb02a9062f23946e8cd4648588e9351355b4e12421f6484688cb2340b15e4e126a42c90aba5a9160e567ccb8bfafa11f64430c52aea9a8ba8a49793954d0b688694a4248d0a112a708a897d31418a4d4a519a63c23a5f479142478cb10670991232bc83853f1353954d7ac18a5286285656d2fa70af20c53b52126acb8788cd0cd23a2855105096a70866ac2244122358529093b4424f11c2628c6c987091926a3145f89a8d61c22442447a8e13146308c88d3942d4629c218a7a84244598a3191e1c22b25951926a18942445883314a50e58e126a2348f10916a4189104257d06d3d44691e20cc565d4b0632322a2464a121626a14d26a72a166189a8628f22a2314ed14929a23447cb399611a18c8c97e7294a3222ca3325950b18d2fa469352d42349a97e2441644690b24262a122324d44d419acc97542cc31192c426a84921314f55aca3)))))
(br 134
(br 151
(k 9 15 0x6d59502ed4d47c5d4848ba982bcb1210e332264a51c226216aac9e62b22ea989ca03848522c4f8ae1752f2624851322b4870609351625caea788cd1ca3848f17517d3045d44d4c13b44c4e51c23b9761652ea2b2728c123c2ea312548d939c7094e1592e269ca71751652b2728b69653b48f24da365c30a6357105c91e2b59516d0f15e5891951995f453589234534624b894d3c4624be9da608654c4b6a2e25842e2788d91da385352dac689897d5e5a758c1ce37270b2e1992da315970849dab2a4233239c0a33c472b2eb4872ab29283946eaca6245a43c4729060e51ce28c4591ecb98a30a1cac69c2988da8c48bab32b28609091ce2d46c8830e71b245820c8b1fda316d1a92da3058d17d33215ac0b6acf8ba8ba9151822ea789721993c4a51c20c498d3b460b723c4bea12cba6ab58146849da3641e239569494474848e5078a12394c504ca1270ab21a5023ca939c2d2609e637472ada2423046e8734b4b7e728f1624a50c4ad23645a4e52f270a9a0d9594b682ca5c876a12385c31656e4be8f1604302634e1ad65b5594d593)
(br 154
(k 8 13 0x425711a678a4a2b43c4c1013e39db92fac0ada23e5bc182c48d917d16284b1ab897e1e618d2de65c9f3c429ce70c7ac228c374648b1664d48b53cc648ad0ad346538284ed1a332e78982438d94741b265cad0b1304162654c4b2ed19d60f15443c45a8b16041e4c497d19216a34c6c8eb29cad0b511627c324bf0a7152214458d30d33c4873cc21c21c4c9e23ac544c488e96521ced304b906058f3cc7585a8c9142548b515a304ed0c696f32e25d1d0b59064f9e2438568c507893eb59460c13127896284aea1150a51727885ea120e23241c4649ce23a4396a2ca6245fc21d9708734da33660a316a3894d64ca73cc16a364e749559)
(k 9 16 0xb38b3975346c483b475aca928394758dd59434ac986ecd29c364d651895ad6708e8ed2e4d18da99706e8cd0e51ba43b2ed1aca0c4b461e66e58f2e56b5d55103351d31421cd318d32665c5f8265853125d4bc98a3125caa21852eaa8a22ac8234b28a35a41822c5632b268c5e45a478ace19f47c594c1162b19a32a5890519ca3c4608b4839593564c506297e2d2b39752a56d0f12d21e2b39211693120a91ca468728833059f2423c56d018959ceb30478ad20b12d25e4eb08b152738c1454305213142ce564e50c13c50b2942d279817a374bcaea484a939c654d29b22b65e4f147417d624bc9ca45463cc288f8b1146c4858af2b385d87298928d593854d1891c21091d6628d30c49ca5882caa89da90861418ac6b4ac494d0b2b122ca574d29955e5b30e50e565c595515ad67062aca3848e99a0d318a544e718919729a624c52a2758a69caba95a0b4aea3956502857534a594589cac48738e531458c694d90ad394ae872ab2334e14446540bd19253aeab288481a49510a6e8ad1e2438b91d6bab12171312cc8758cd5d417529d970b1625093142cebc9650a913e10922ca765c2ea53b462ea2c55b18d175162565972ca62466ad669863c374995946251d05488b624594baad6b38cb9b3062b1a614bab46acaa27983ad650b39e216275b122e2594c48b298f16b62463083116d983125c4b28eb59ca707592a484588eecb98a18a5941622f57129a47465d655d4534f116516559ced34c2c61a559c12a78aea8eb122d2604c78ba9672dec498d5955130531)))
(br 120
(br 146
(k 9 16 0x1624bd6926abe8b4a9a135146ba8cd25eb884bd7132a0d0afab49514742c4172be9a152c5ac65cd0aea5c52f1190b5162849469a8b68588c146454a9a0b10c6aa297ae202a54b5f56904bd9731eb8aa28e8475750475712944682057512f5c4b50cfae209139452b2258a121631ca5d4b108eaeaa5865d712fa2e2c6a5e4c8b19752961975f52f2e5350c8a325a54d23dc102d4518849629a95132c182ba8b7ac20b5aea5c52f544ae9721ea294c11522d4b085f4b116aae8608b5162ba82fab8a5e52c1066851d1daba9729a8c88172ca9da978cd54417d305195348f0d08aeb2217d5d4aeb021a658c14a28d751974bd995c5350a51da474204618d933551285af1710588c35a54d14d02e4575096cc574c95c419a2954d5a4b167c4d4ae97d06347d2c5d115d16273851986ba818f705695f54b076aea212544b0969634a68cb8b1ae25857d4bcc51b30a91a6cb8d08b15b41daa88c51975f52f15132e322d9ae22e21752dadc98d3b56b066a326945a4058b8672ad2b686cd691926985f5b3465a153567)
(br 96
(k 9 15 0x17d025d7d314b11da050adaac85d57d027c6197a5256d07517aae97d564f508f17534a528528c53340a130da30bd6345fcc68c6a921b35e4ad98d574b13d54d4642baac9890d28a48a9146c498a1893d4152c6979312629a6a6a622de63c294a30f211a588162519960fa2e41f45e9ea47b5e1461465287a8a52c4c506251f6449795916f31408d27c518973157d0742fea68ac9892de6055d0bd0b947c11aac98ab68c49813224bcacb262da3ac0fa5aa122e42c4f50950b90b13d48f6bc27c4b8a316262afa24830d975d4bfae2684b08979750a32926252f2ea47b5e1094bc16ab898952c5c4589a15d4c55f4584b89753b45d4ac9811596854d0f52fa6046845bd7d5d418abea960665bf6d57f326acaba3a865d752e21862945c85c9753157d1753b41f4ac8b59754c44a8a518ac6aa2212372564bd3123021494bcba94a2e4848f55f45bcb58a51752b2848988b78fa564c317d3d58d0c30f5684314644ac9eac6a9a16f5d4a583cab2ae830d9110e0c694a3b8c556429c2944393e0d628c4391a30d4b5b4a14d416d216ac8b697d544a68ac89795934430c668b395923e5bc9890653b4a52831a4a9b5624b897d0ccab22b25f54b5b4b50bfa9a2b22fea697d46418d65cbeab2699ea19923c2fa285710c69972856d52c32eb89614bc32e508c6ade5c4bfab29a80872f4c490a26a142ac96a135284a894ab689a84c4cb8c610e23c4b9525281dc518a117d14231a6a5a8cb89895969c4c56f1712a26a5af17f584bd1f463ca68ed0a7146669890a8906464152a89592e4a516ada8575190ae8bd312509a67a85088c9692c259c7dafa13165cbf8fb5644c4575a11f61a61325d8a347c0c22d4b18c642c83624955d51d)
(br 121
(k 8 13 0xae88d2d42a2c989123a33431468a1219c2844d5512ea254284b517c26a46462aea062942325354242de5eaa2419460ce1ac4180d65096a07903eaea5aa6a16a05b20d971594fd1d2e465ca693f3145702f8b69512f25d4c7ada544a112a358c297532d1d1512da17a2ea5c8c50c5425a11753265ad1f4d5c315906b10608352c4a85a8cb21ca118a9aade4f81ba2f5755340bea964f92f312a494d3b452cb594d1b329614a2f55927c0b521c51aea18aac83b4c79423154b62431a65d752a234ce70418a365d2f4d413120d971a62f22c4ac8bca5e2ea2a263c5a8d616a41aced98c7863d754c463cd999759d4b474a7)
(k 9 16 0x5f5bb085b2ae18858b15ac4d4629a534219518ad3b3e18a4c4648b15ac79056d892b29a9ca17d2ba5885f45f5593d42e25f4b105a8bd18a7a826579395595743d40a32c4c51babaa9a8c818959d4d3145c8ba9ea9080548f26189f146a6989314a8a62131374648264c33124c55104f97a8485bd0b312132624c33943d4b0885189424b10bf9a73128489884c5bb2da61ad61422f42f461ba235e30c5ca1616d2d4768dd624870be8fa186ae8575091725e8848b9314314dd2c57517d18f2ea4f85d48118a574b119717168c31ac7b6631e5d463cbab86519860b696a4c4768c55d416a3156d1da575090a33958952c189424a8946189424b10baaba5347917531a5fc644bf98931ab7a620b969c16a5cb2e8fab29a82fa5aa1209923c4f86e9972a5750c7aea64ca889a8b5424a30b53262620c94d597065d3529d635d45d4544ccb26ac84d50918f1970c4b2e9a96abaa96438ba9972c6908ae89fab22ea58d4d0c7ae20a114ec797d2baba9594d4b1474cb0588be8bd19a62865d493b57507a8cd684bc8669310f519ad0aea5c4be98131ad3ac668cc98629caa68ba8585a730ab19a332665c26465d7d1710a732668d896941932c64797628c2f485654065b8a10653b66cbaeaa8a3a0b9186478508cb0bd23dd119211e03e8ed2e48f2ec5f4c885e85ca3a4788520c292be99504bab262461b8a29cc8996d98648c334ad18695cd1926643150905e99630c62aa2b885d8850cc9a95c48f0c6aa26a435e6d4ed31ac09750971c135e4786cdc135e4cafad3ac61892faa898164c35ea88618bb11ecb84c59729c30c5c4c6b620a11222d48714e5f4cb10a199212b885c8bb07f30d51265bb0870b92ec5386bc870c52947a9468f8545591922e4244628a51ea17a2d462a12c68a885a8d793128c4cb326e8c48c497565c1726651f67c3145c8b56bd7d20d6b4d52f))))
(br 92
(br 154
(k 9 15 0x629d60b57058942416a418c530432e63ceb03e9822a4e75d464cba97f57430463cc99e61e66c8544851e62e2254bf96d159314c139c70a3a0b696a1e654aea2ba5b4ba9820cb9a128464aea545253b42b2b595d06e5890eb7047da1239aae8c894b6056d08f8a14745683056d1dac086c8fb16d37a758ed424a8858abab887d95d1a624a312608628c15b4930508c53048365c3cc569250928ea60b4217a32e8eaa27381625e82c5cd296b6b2e2da65d633ac2d46bc6298216a5451d1634bc1821fc304bb28435ecb96a25d893b57569c16d39cae8f31daba92f0d09815d40b53b40fa738ed16a8eaeac79936bc1895b59347c7dac21c21d63cc6083045d9da3ad912fc35e314ed1b22ca2c4eb5d42ba5b4c11e6322604cb8c5326758e15641d6364bd0508c53cc70a3a1813d4314eb1c2b680ce1dcc132ced52d6f0c7932284628cf91f0e0a3a5ad7518118aa59e60478c531297b4e11acf85f8315972ca454c08305635452f64c32e60869d893154b3ac2d4928f315a0cb98aba8604ba94a0f20da5d4b514b25e468ba94a478c792f315c104989f07d05a9892b47346d0fa3a91eba89288316a5fb5e609ce3857d)
(k 9 14 0x152314694beaca0669421e5a72c25f5751654c417a5955d2fa484f5012f5d4c511aac8192acb4e5f5513ac574be9c28a817f5642faac8ad52cd33d42a29897d2ba58434d4b1622c232aa8a5e7086c95d2a20a5b12ae8b8aa216abe9612b42a4708b296158cba9952eacb97d19558cc99a35452f16a25462b722ea98b2e5fda30d32da0d6564c50c559d4b08c9a556463d7116d1b934652d75625a70705972baa5afa2a25d45a8c7893106574c5584c139c16d424baac22e2182628e157469cd297527ea89da0459ea21cbc9a62ea8c859c6086098952c6698a142565932964589314e699195742cec491918a34c6bc2cad9acec79795840bca5ecbb663125bda312f199179345891c12f2beb2663d51019acb9a654559175066b4ab88698699b2bcb4e989e68e859d6516518a326a8869d63564b89a134e5f4a12ce32662ada978be860860a323155917d3322fa334c518f464b6acaa586285a8a598ab68594c7a968e859c5c52f54465ca8ab2d386656d17a5c4ae8c9ace6bd610685a734c0aea964798a5a838259cd30951a51acc552cc15f4e70848ba2968c8cd04691d31e346b2a96698b135e2323640bab2eaca965c4d32842caa582325b5812e2b2a122c5673d40c1314b6aea3342c2d78664ca99731edc8c959d513b525))
(br 71
(br 190
(k 9 17 0x10916a08ea965a82354b424ad19a0fa31a2caa597a0b691663d4b474264a49894d4c1062a2a0c12a4564c549407911acb85d59763cc107ab4e63c3a6c4b2e62a6a2b249418d33258a32a48979891152c423458982a68848790588996444bccf9496bcc10a8a5e62a6ac985b5251ea08a8c519a2c4a95b4c4a9a31a33e5d4c51a72ea67cc14d5633ac16a4891d1511528a8264b52a22a4bd0c99160acaba6992223a3ac6995224a4d4ae8929d61161f422cb19868e96a628699191494d44644686b4541892b41623e96d31535046b26265253ac5d4056b122c5754653506910b5648c89949422c20c4593e26a234628d68a94a08b464a4829519152ba864c52b1aac96704d5931ac14a695b319f58d894bc4d40876259724c34a2d25858f3148b0b51420d6629a6a5a3a609ce05a9091a6aea3a02d466b3234d4b4754929a16215aa5a6a70865cc99614742a5250604a9304669752f26254d0305514bc444609610c1634cd15132eba83d4cd2ea32e16a2b56d030456ada54462946b59b34bd09524ed01756ccf5314a8a2a19f32e8495949433e69cd29b30ba9bd34ae098565cc50b12b21592f4d302c4695a4ac98a2a52552c6045b47090b1a6bc8cf82f258b66b68589c1152628d98c6b1e2dac9be233e63dbd1a6b482f25898d31559312a681111c2cc9a5342655bb56cd9b8229667d795fc67c9795918952cba8f565c2c46691f058a5e1bd4bcba99f2b5095ac16d4bcaca12c9a92312424232929493121521e4ad234294c10c4b66664569622126242b4705cd10916564da128c424a68c794d78c21ca6b425fb2229233237e65cd08c562413284989595930c4874d89425a733eb18cc84ca926256b4bc624624312bf98f32e8486ed9931a694cb9b334ea4b822de3121822b54965dd352c3524c9193120c165cc79633ac3523e88c95a528c48bfaba1620b167cc48ad6bd91425754d4e5)
(k 9 14 0x2a42d46997a1161e4548d30b51a64898a3265d4c78a58bf2423ed7f2ce60811658cc51512324d4c16cc2b4484c534cc304699a2b2628d19633269285b59331e1a758cc998a9a9d6064cc798ab6884b1a575150c798d52c6252f18931e64d67474e109924264484866866aa2312908b392119ad299119423a548545912ce25e8e949304474cd2124848d0b3b32312a49210d4aea9a96a76823ab89da39417a699890c8b5eb2ad62ca15934c709ea3b45d4ac8ba95965ca8a3ad18d1860ab25c4c48928314cd0d398932ee9aea304cc8cd32e345cb5b5593ac454e10c485e5bf312b6ab2594e552c5645b4322aeab2608ad045993424296849512ea62869ccb9755b4c682355964c65da3304eb02c5092a2569c20ad624b68438b58c9b12664a307aaca5b4b164410e695890664a520d6b346ba82eae98c55b46bcd1acaa58589a318a34a68c68cc9b424390b564e50eb0c11a1132d7b22186424b59a55d4ed4d56f))
(k 8 11 0x1893ecb38a8aca1652eaa89091890ad30c66a42768798c309915a738b69930ba98a8c96317d2caa89d63851506299a39c0ad325192da2b2264568a914e629d692858ca89ce32625eb19d625e70a6a1ca34c6687286e8ed624c898d0a89962ea56b46b28d2834da568d5d0b69650c548438479a2aac9310e5032462aea758ed5945b462ab292a9634220c644ba87a8e117d2ead7b4221c519ca1b27a8e120c624cc9750e51e6385c15b4a10bf0c314aba8baa960e532c79ab21c23247a94e628ae8aea125446443225d4835aca58564ba90e52da332d314d56f))))))))
(vacT 167)))
(vacT 171)))
(vacT 103)))
(vacT 145)),
(brp 145
(brp 123
(vacF 123)
(brp 103
(brp 163
(vacF 163)
(brp 171
(brp 157
(vacF 157)
(brp 167
(vacF 167)
(brp 117
(up
(br 99
(br 93
(k 8 12 0x59d3923a08f2e53521a0979729a93919c24a15a668f15349a82fab39352ca768aca4a9cac605b99a2322dc54942119334548ed2b54d0b712f10a5c87695a9aaea041b463ec2c925254ed22a474b29952e20569da64c790cab4e64c955356702dcc90fb1065e92a345590494a115a3b8344950a915a25ced23d2f02f98610e59412ab296e7d834e50a9a9299a0c4952152ba9da4346689a876aea294ad07da6a434564654ac8aa4bc21c4f88f25e54a4a4c82f464aca4bcb764551)
(br 97
(k 8 13 0x24a5c8a71092b429c438b691e47cc10d10524793b417c9ab2e29b22ba90e29c09a90eba8f23b95a0a58de5389f07921c23ab184a8ed14aa685d4ad21c77304a902d4668ad4754b0c14d4304948474c12545d4ad19a43852d2523abc8294cd05699aba85684aa3a60a9a8c822a4a85099a2d48f11516a4c9c210e24c2a2d191e08713e56a6a16a0a6aa24a8b544429cc117526a5445d49f14e569da29a29a54834466ab21792ced98bc92aa6aa21f623d3549471)
(k 9 15 0xa10344593224ca5e050ab25d51d05a98ab298225e15d3045487916a1825f4a54744342543b45a8f2b28528a916e979720f21512723cace52c2543c8d229a1091e5592968e85a860af62a2534b70768991e4304a112e52a5e628ee23a494ae90d14b1894644a88a94d2a27094a11d24aa58b691524a978950194a512a4545aa5e52d892a41824246d09c9da3cace0f2a583c8848ca978cd2a4264b70868f25d41dc3b49a91d1e44a98209529673a52574b53144bc4a81524d4ed4bc0f49539c66826a2ea5e1291c23e8978ee4a8cd2d42724c4ed0b7434792e4115574951093146680c15257d4748696a0c10cb952bea96334a6866a5e929424783b457495296bd84c56523a254a589895916523a4a94b5ecc1019aa8a9acd96316513147447486ab222a4348e8a68a69152ba9cace4a88e89a8a6a3a60a963357b1390ed24a13131260a3aa58928c521a13515462a3aac89299acbb7e0b547429ab2ace0795345642f5752044743b5752cec492a335cf29c17a53852cb517a2c6574868bd25497972043a126087910910924a3ed752ba6495a2ea1922f51519a0c08d12b52f19a9285f4568d14543450d57c52c304b10a7109304ad4d4710b90a11a28e8ba9091a224a296087154928955d4b3a3a6095a0594c152d2501e5750a12ce60a968e816253b3a1828f8fb4d4b514d08eaea568a6a4a66a3211d30423c6085688e8993444f4bc594978bc8ac96529c5d4ad53429aaca1a1592d484897853ab2a8a3a3c8474c10bd15d10a4c9721322f28e96a4a80d2508538f28e99a2722f25344d4795d44e456ac6098aba5e44c5715342c6a494d2ba8e85f47d1229a98215919f5f4b19994745f5392ca4c4172245bb047982b1a6a84962628334a716a14d2ba62884a2a9c85a8a8a2a3340b25aa3a5352f38483)))
(br 71
(br 165
(br 132
(k 8 12 0x171064535165494b091ace831446a7218a5245688d3d42343846286291a9ca2a2ca2ce2ca67c5e55965cc549465cc299116f33e65d9d4d57d1150b796a7a8be8a49ea04697b4e57d2de8a9621395f45f4c496f454569c233e37e5f4628ad1eabd869cd190e314568f55bc18929cb508d2c4569310c32ca6242347897d3d4c565d355b4394588214b13d49a89aa4a11a2fc518b10b126a7a9820a4962be8e12c256aba12523463cba8cb94a2da4d48714e14e2db2e5a9823845fc63c6b32e0ad16c6d4c78acb2e38b7a624c50c52d20c115a3156d4d41a32e25ab3a315595bc182ac9350b6ab24d4b52ba7883047095a16724a5f4c1057c8715a25c8d3447096a33617159dbb1650a911a1e5a963cc55851d)
(k 9 14 0x3c48e84644697209910a789627a86185656d494cd0be84d48d5b4f519a16a1a2d88538d118a2a4b49611e2d1a3a3c81595bc9496a8c97d08c83e95d4d4152d195d1a31551d11d26a5b5252d4f10a692915949423a535b5575191252a4cd1351352525353124a1352d4bc8bca9a5f4668af97f1463355d15d19a928be8cd1e5593157508caba0a53445e468a522fe5b57d3143025a85b57b57430d7d16f1865f4ae8ea9a82fab09492d49a8469352de58414246878a6a61b461591592d5810a4afac69a516131ab29a217b3125d4b526a0c559caf97f5f45f5615751d05a4ac9422d51d1621a2132574773145343126355d4745c96f4643c4be8beaba9a9ea2ca4742fa528b294d15d5648d5b411d2bac08b0adab285fcf1534344604ba96f70466d5d5651905d46d14d34437ebfabaac85a57d2c28e98a32e0be94d604b6959295914d5253040c510ed19795642da5aa6a0c55649aa4a11a08d322c486b39c272e2989162cb8e5afe5bd6d2b2bc82f6aca2a5255d26a08d5b42f2ac98a4d5255f4574bc83454d17b16a28c2fe5e4c496a2f651b52ae8bc85e55d5657d12417d5e466cbd97f574b517c0c52c452986668628bc96a2a5254a4e5))
(br 154
(br 200
(k 8 13 0x3b46090d0be9864244b8e72b42dc3b460b1e17829c7db7e2623c42c50d6ed4d1bf32e5f42fa8fb762ba2ddaf3d42b43048b2a21ca3042fc78ba6302d7aba15a294604b69592e22da318b695965cc14942bacc9513ec1ca588ad02b5bf2c5bb25e18236a67cc494a1cd5bcad21c14a978fa5b4568a51165888d16f3ae6fd9d08b6bcf5425930849ea384548e515a2ea434c103d4792c45f8b79614bc3b4c122c6a46e4d394d60434e312b09da535950a5182acaa2099304568608ad2342ca5f92f2a52506091a2fc1823955d08b424b116115a9796ed181827a90d2e43043941255f4a518624a7698243aea14a24a15a84afa5842da6f4be9ea5d4b94bc1522957d1251252944c98231e1525d52515a1822b426561172a89da5f8728f117d116395b11751ca1eabe87a916ae83049f12e2a4318318e51242ba7a90d22d092c5b3)
(k 9 14 0x1af2ba14d15a2126658f5b458d857342dee68ea07aada5c52921a574b79162da07a8c15b5b34247d95d5f42fa57d85022d0d1254a4b7b7211a304b79297344a43a692982beada5f82b4cfb5edda125885690e495972c215a0c490ecb8459254a56d1b108e8ad6bd2532ab0b1e03765a8c6588bf2dc2c4d28b09512fac794d2b44749896d3057b05f9822b4c32ca1e22b4be962848c318239cb296a3c4ed06596a2b42dcc108b16e5f4bf09496a5f478962d885a8a915a1725845a97d2525f89565465cbe9af197474b2a4ab18604c11ca14d304629a519463c3b5a51e42cab79890b76ecaf8b291d312d28b782c262982458609294958f2d4544b68204b50752c4cb095494f168d750b690d32a495972c2125614d38304f11724359758cb78dc9a51825bcba8b72c411a6090e3025bdb9060a3ad2b2e05badac68ba9511861092c48e96ec2abed1858d852e25bc16ac296f69593062b7e1091eab6862a9a5753908e8b118c4996e0c54741ea38986424ae982bdab20e691a1825aada30a1cd2beb18f55b5a70c2b7e65c5442d56d64c22cba8545d11ea695850c6975564c0adad1ade2122a432a9c989189424c519f18a0b88b131262a1230d6d30405c91a30456ada15aa4a127aafa2f65d406d3154d0f512a8e8b5092ac65448d05d4b918aa89dac28be94d17b2ea76a927882ea182c09635eccab5e17d1895457b0d7b2a4956369c68d6f5852f))
(br 164
(k 9 17 0x19a564c4816ad7a5e16d19b634b50c696a424b198aaca3a1712be624b53b41193d5af159021d095d4669da0c6a5e565c50ed02d4712c5093051d08b1823946697519f09f1da97959424f565c3041623358d67c635750bcb1a5743d48ea12acafe0c1474065cb178d0937e518464c11ca0e52c5096359f14d02a58d3145aa3a2da634ed11d062a3a849820cb92e2dd093d52f199065d8d4745e4f53047287a862a3a84ab2c984452f2b22c56d2ea72828d6d1095d4ed151065c8b6f4b50ed14a2b50947410919aaca3a5d47694e0953ec8494d1ca2ea3122b4a918a769821822c40cd6bdb367cac9755743045a8cd1ca5d42c44f8ed424f566c11f4bc848c11ea19a564c691f6edbf01c4c134a3d51d0339823d4cd2ead7825e8498d3b4ac83052f4746bcf565d7b5f4163634c50624b129a8c85883358d534c53d417b5f45f52f5d4669da788518b71620e7162ac96a1af2feba8b12b217e66afa0548c519ab6b3e16d12ac48c55d4ed0b107698aba8b719a7a834abf97d57406916260aba1861163055d3347a8694c516e72ab20a9334182ae98a3d4314708be9792a4e567c0c56248cb365ec66cbd85bb2ae783b56d2f268d9f03155d1dacd8628b7654c69795fd7553529)
(br 156
(k 9 16 0x1590afab2574f504bd5f18ab695d322494ed0c49591953d56d2ba30a92825ee69a532257d6d24a76b4e0caab2709650b2af666c31567322574ed24ab086cccb854a3e5e4bda9a2c591185058a3eb6a5e7284a89782a48111a2c5913951516d17b16516a608b691a97872925644ed0b195225470859cc89da5e4ca90919533eae9ca49416224a469ca8ab42058ca5644d115932216219735ecca5ed98d7af67285ed910ccb665ed2f3b55f072d7f2f27695f15d32e5e4a684248d454b10689792c434ed8a3e08ab7ed392558c18f29c234e52c42a47295d3b50959c3aa59ced1622a22127296329a46858458ada424c14bc32a2c68495d394344c295d534394cc95d495593157d14d0152204459da574c524ab681891ce548a53b492adab197e12a0952a45b9ca4947ab2217b34411aae83cb2abf815d6fd4d5fce514d06548d6641025a846991345095b4f508d0aeafe62868866cd998abfada92ab2948c295d040ab228c634a53442349785b551040afa574a698ab39da01a266509235595b458c628c1534f517d494f1)
(br 166
(k 9 16 0x18212f14660a4a05d91a688b106355d305193d4179544a9262624ed0af95108d4c5591252ba8c99a2e25b4bc85e4ae8b1565190a11462a53131433e5f9752a233ebc8cf9755fc63cbf99333e37e5d4b38cd29c152768de9894541ce6f4c49522dce519ac888caf659cbf99333e7392f13e624c16e42badf95f33e32a564564c8b7e67d7f03d472ab24bdb35e41dad29893361196fd7b59d8d02a4c495d644cfb262f230c4f85d5c10a5754aeb12d98c99752a28ca3e1ca1ea1ea2ba60b7a33ebaa320a7322c4867cb69ca5d5b11f62fe366b3aba8a962be8305790bc8c10bc8f28a98a0c15e458d152a4bf08d1c21811b4789521632f663caf95211a2a22a28a9526882a2294695e467d6917d2a23b492845abe549ca0992a42a45b8d2312574b491a6097e1822ba264e51e2454b16441ca314588c10c522a544791e2bc8708b7162162bc8ae8589ca45478b124c8ca8bc8b131418ac49914545b4c29793120c55e51d544789521c20cab128f8bc90a628f10bc9952a4788c14756959c0e52b45ecc118a18a3c8f15e431e5e4c11ca19529cc55a42dc3049898a4c868c2c44094e18a3c4995e4142c48c8aca3665ed7904ab02a89da54aea0b11890f239c5898a8a8519e205898aae8c48b15e4494264629a2a89caaca1a0c167c31e6686882345288530466a4acfad21a2334589e21da30d750ed0f1574162574970e516273b3e0628629cad19862d2688d18e549417d1626099519b4fcc524a1bf57c28cc53955d5643b47282c4b71b31bb366ac8f13155d5d57f1b305495f3947a8ae98a5882ba629823955916d0c51522dd5f18f2fed997b5d5790255754349282dc8112a24a549753345d4f10618b13842f6624ed1321892f65f595344929523122c4bd9252dce564529)
(k 9 13 0x142628f130a769912ea868788549953143057547406293284ace5d4668dc909043aead197b5bd650bc92a39423a7d899435590acada2ca3c4ed0548c2aea5b4ed444334346424ad1592cab68cd5bc5e4c888d0a511a84afa18938561454212688c12f233664c64c488bc952848548688c55b46e4d2af2305a35bc10e58c8d2ea1a22a4a53c42b4cd9a32b41a4c498a18a6086a4c4aca469526640d12a4b481e44b952bcb8a0ca952768549a2468c12556147434e334a111a11d64c4685c5a5185182e68b2b22d1ade1791792ded198d3b431a334a55c4f10d297916ed18668ad2221522e4ed18acd85e4ed6ccb2ac292a5e0b695d5c45d42d567595251252ba565a7025e594cd4442ce469da92ac24740b696a3341dcc15645482944a982335514741522ed5119b1975d4474429613342a23159b4bd71494f10304b769466c66d672f2c4867da357c57c628cd0ae989314bc96eac8469914942ca564c4b2e165644b68cd63c1894757507297631466ab2d18c0831a768b2a12b3991624614baab2cdaa28683356d1756245b45b8c51bb10ecb82a5911955d58f594191424aea1a3d4b116d1252356d0af99a5493e5d45b4ba8baab257421ac696d2eaaf96208732232abaa1a16d5d4ed6242ba538b50264b71a52d262b2eac8cb9892be3157510d6456568c304c487a8baa1a588c88c7862b66bf8868654cd2b25d5b5191625975956318f3026245d492b2217e2baac8494cd1da2ea18aaca1a574a75fd9b4a53f))))))
(br 183
(k 9 13 0x86862a3a0a7192c89b90c50872dd090cb8c95d5a32f6b285e50d23aac88a91d045a2a798cb8c299171c0992e48b59d090871162e45b8669722a48b0fb2dc23abc93121d970ed11d16e5283b4b9604494728ed23acb8eed183ec988b92fc4c478822cc92e5970a31752da6545c91608b425d737eb3b3622a61432228c5ea2a4757911523a64af69783b5310d18a75d4285090a70951dcc14745f52516d08494218a2f5794544242125e4baada315594949890222a0a12f24f8ac96518a65ca7494989722ca18a59417d314cb5d4f50c518119d2eaaca3292a52a58294bd94e0648ee568528569765f8494a52f6539020bd29c1ca608c917a5fa522ec5a8a3162658ba94b29c2324256d32a40868ccaaea52ccfa520655d123ab9aea2f664d91296d78fa34628cb9916418c317e064a525f96e1922dc61865d5912f2e48b1dc5cc5b54b06759331adf8c307132ee88848c12ba7aab25398a32e17e63d910bb1dc4f88365cdf83bbee978394aeb2223a2dc2dcb108e94e2b4875d427c458b765c2dd811dd2f04595116ecb85d59729d5968c2da768b6a1219721c3b8c08c132e32ca768d4b1751973b46444757565465c5d4a716d17aca95d565734c40875b4bf18f10ec88c48ca92569408734a5f8dc94e65d1d1b9595a35d465c14e2fda321d5943535)
(br 211
(br 148
(k 9 16 0x5e50d2ba0afaea8695d19b494c4ac209297e739971891ea574b11891897345d55f322d18c48e7162b1ada33630cba815d31498b6268ccab9eb98668e798f2a56d5d45d4bc8c095d06297abaae6ac82a4f116e26266b2253872872830c2a5895d57328c18a18ac4ae60c35d56d3051f0868bd946768c5051b3630ccd0cd0b6b02928c510d0a93b575304038aea60ae6ae84c4a916e18a17d23462ab26242dd911d318abaae6312302af97b5e4e52fd4d084b221da2e4628a31912c65ccbf05a8ed25451b2e1528faea1730ee644bf181086b02424aeae6ac8425916248d18d3025d42ea6fcbeae6ae8438a718a065c8b5ccc497d5d44c4c490d644cb0c90b52b2644a70649165f96e8496202fd6d2d45caea0836bc314ae85e8ac98a2ba98aea5382eab69593149897e608538538bf2d4f339d351732f20bea6a57d7313524a1da4d492b9a0c53b4215256656d2fc152b68b726a2da1522dce524a4d4bf162c883d472ae616d494a116d0b14d4cda3e1a52fab689285eac63d46543955d53573315594e45d426ab88c09315d5911255854b)
(br 134
(k 8 16 0x23abc80e73158d30ab39dac48b3858ac65d41956458916d3222f65b4bf19159d596fc4546e46914a5f9ca364ba8c11e20f15d51d0dcace2fce70629ca3c42ea314c108b394bf0c12ea53962bc85f82fca35646fd670e70a92eac49da2da59c64cc28c5565250b397512a3151d17309559ce75e43024741e5592fda35441892ecc0aea05f8b164ccd9161166cca71511ca43996068952c495118a1ca5459328c6245e56d0a92f2c09828fa9a0cb96d0b72da439631635e55947419b212366d2ace5e4c8b121672da849752f2acaa21a30a959d893025b45d4b6aa25e54d4fc2e6372b697e31239c51821d092c5910bb23e146cb87d822c22c5199629d97424b11a318f312a898d0a70a721c3045392acba3a05388765cad1953cce75d428c424b1831465ae6534b191adf8799ce0ee18a32d970a517b734a70b98a72f4872c68e8c29612c60b56fc2dc5188765c8fae66458956535)
(k 9 15 0x57c62ada9c9750acafa1795c53f16d52c5e5514942fa5e82f50952c1676f57d06297aaca728a82d5590fb2ba5885b57b0bf58d2f0ba959684a88495a12a25f9ce9a85c5251590acaea8a85857d03156d65d594943123056d4c54b0b68b756457412eaf86087912e62ada7684bd79063cb12f2bea120c89625857d1115b56345452c18ab1ab292a722724c4564ba8cd0649cd5b4335591796552f49456419525cbd1852f2be86488d15ab6a5e335155442c64188b32252c29cb6899182575590ad2722ea29d5d0bf14e26252cbab2e849620c51b432e798cb3b4116cf9512c656465d4b2342ba29d1527214b65d092c5890b194e2ead795109290610653b2e7385b57b022d810970eeba96a0970eecba120794255132422cf51af2dab1a5e9a9720a7050b2e59c20c3b97618253ab28e8b8a4a0ed4c43344690632c152608d6538538588a71972d4cb21c2f6539af15d59ca34745f52552c3362e23352f4941764c8304d28a14bca50b8a5e92825c4a9312842549894ebaa3aa88146b6ab214618959c6254b5b4ed24a9c83b4428a9284294c513f1755ec58cbdb9e63431eba93f5e40bc9825286098aac898aeaa894e31232ab185495d31e624c11195d410a5ecae9820a918ad99315d5791630c523252c98982c68ba92518a3225ecc99bf16d2f25d4989da625b9163262c6aa2b3a9a16239c438bd8b11da4742965d59d262c08bd8609751f4304b198a4c4e71750549ce564a5ada6458d1592eaa894e2962ec565892ea15225453a3a2c65d43ec2d493176bda5e3b85884697d23a2c4790538bb5ecc49735d45b414ec09da1765d55d304a8a3e19623a29ca592f6741da20cb90c129d311750a33b51f16d1714bc2da106b9a12ac853825d314bc25cb1312ba98a1750ee2e52f1751754bc853ed974d4f1)))
(br 43
(br 134
(k 9 15 0x18a76ace5d42ea628a919ab2862ab21462fccb88e810e5497e8899716eaf8cd84759b3665d4c8aa22f22dac885a8a95d5296243145b83659b31e5e4365975d4344669250a5545910a711d32acdaceb28708b505e48b146629e60ee1c4bc96eaca7e068ace5d45394614a2a42ca2f64c8a959cd112a5d8548e51b25b8544b396d2f21ca54428c79afa0a32caba9511e4ed2a40b69467291a09910a358e52a25cc8d10a5187292e09910a3586321ca934410a10a1d44aad2548a88a89462dc8d364bf068a2a0b397928cd13945d4f12c41465f8394544a92fad482a2728f16e5790544990a7116548ca23478b120a314e798850856cc28c5b8853124aad2b3858c625510f28a83c84683c8d159ca3162728f15642a42145487929c25ccb0588f24c83c96e31e2dacd9792e651aea62a9a1092c65f8544a90769525182dd092c5911990625632d5950b53ec365250a516317b6fca717e3a258cc5425590cb021c51996cb96a0792fc32cb53b414e4c828d972d42ca65d25254d91a509913e2c4cb1654945b972212594146cb8b999716a94b1239cc55d535)
(br 148
(k 8 17 0x2ea5d8b7162296335970b119a538e385894e0cd494334ed0c79467297e358574a699219617b33eae85eca916ea697e728a683e96e7a85f8624f3146548e13b57906259f28c4b812a2648b16eac94b1dc28c14d625732f6e7851b1e9a8518cab9ea4866d2516e9faea24a5e54b0b6884ae65e5bf1730b719abdb9eac94e26a106668b68186624a35b4bea6a1da335495d45d45f54916d4e4729250928dfa12b6a6aac83b88352d970f312e12e24a534832645b8625731711252bab09732dacd85e4c79ca2fa63d095eca32fcc51cf0c514ec982fa629625e4a58b997b2ba5f559135644212665733260f518a574b6b7ebd9469c85b53f0be8c498aba9da19a314baa9a159664315754d4f305b4be96acb99329a15d60466d750a9644bc9ca1352fc5194b3b4cb47c3d47687684598a19163c0fa23476b9e6fd7332c234ba96d2ba5ba6a2c618a335750bd99f31e518b717b5e4e553531)
(k 9 14 0x8d2fa5d4a88b296a5741ce538bf0cd2ba25e7398a2ce2a2979a28a84d4b519a344334264e71a24fcc54942d428ccd1520bf29cc51352720c52a4ba85199aa8b2a1352d42fc9795227e53ac613f2fc53975424ed05b98a16718a46852cc5175251390b3a724948d3d42ce0c95953f1652b2a5a4a6689c9110b69794e5652ea2da4c46589906597eb9a6a08d24466a4a768929310bf1625653919f2e69aaba0b50c549447c62a2ab684fd252ba66859d652ba17e2f697a6a44411a9c8cd152929dab0831515054a4aa58628b08bf29659c2fd092e6494ed1592c64240f2254a91a23e86291a8aa7212f2ba67cba97314b494c54d57d2e41974d48e94d25c5c4a685c8c54d52511926a2c45b44d4ed23a3c8534c55d4494538cd09292a294344768b6a4a468529061672f2a68f262aa216a2a4294aeace358a7106106cb98a1952fa9291d3450928c5742d4468a909797229d353b457c8c85f4b94d4f502ec5492a978a74741673445c85d92aa88a6a3212f3ed354949911f0bc9310d625c539727682ea5a94e8e8cd02b2e7ae664c6b1510f25198a7984c458d1f4d45d49891f054aea28d4b47429ab39312f27a85188314d25c5249282c56d2fa14646a6acb98a05d47d4d44699212e5c84389796725c538a32d425c18ca3314ed32cf1)))
(br 253
(br 15
(k 9 15 0xa885a9da4d45bb666bd7b1491955d42f50917d5442eab69da17d52c9f9514959b0b8a4a18232a4d462a4a16a334469eab68264baa6a5444d5253b466d5d0bca2a52c254b1865d792c68a9254e45b4c884594b2eacba6abe8d7858cac9a34546bd355ec4e45452517d32a8ab36b097236626ab1813e798c11ac65b4613929a4c48f892952b6829cf524a14e4fca6a3a8c84b8798cb1464949895929a4989714c4194e628254ba9da3342551d14d4955166c59c6ccd1a3e1672ea768609ea4743d47691d3443cc5e4a68a58e259cc1604a7012a4989a91d1acc129ce75ec2fa8c939262097314ba9da2e26544c4b199d23418abd9711955d4b197a2e2302655752c676851879b7e14687ada032c9f1f453a123ed7d4d416aac854aa20c12fa5384b9969aa3a2e217229c4a8a318a9aa4acb9e21af6cc2dac69792ea1ea5d58916ed185e49958c5b4ba8beb5e2ea3d42d47aada8f8b6a6214b053a92bab1219f5b4d7afa62b36062b7eb697934629a146395356446fcd7a9634673cd99af5d57b05257532252ced1490c49961625baea27e4e56d3d44fcac8bca9692821daf0c31462c51f05b9722965d4a74c425c4988b10611620ca73153565d29)
(k 9 17 0x14e31226a312339461dc418a73c45a4bc9751ce2fac4a52cb82bad786b25e4387a97d08e8b113f116c4a9a8681dcbb12e78ace09c9353d56d1510a8a2a4957926a1094d4f55f425e0ed304929763b8be975624f517a334928659da438564588cd2ea6188729c6541327a89aa4a5c8628979eac49067885245b866ada7a8ac971494162b896d4d429c4d4669862c426a314ed625754a41752b23ba7e17622c5385890e9aa1acbb6619522c4d4870948b922c564332ac996438970f14bd1f0ac9952da475610870bc9ca544baa9a15121d3f4342e2534535792c4c4a525f84bd251752da9a8312baa9249431a60492ab25d5354a44bc928538ce16d23aac892a5e3b84bc9a9862924942855126a6590e17525e9a9067884b8bb0c4865843932aca7e2ea9a91686b2ed184a82d4b707a98611a76982172434ad2ec65c1a2788b94bc5442ce645b314d68ccba1a5684356736e129535a332e888b725c6645d4ad0a698a3d48693523a2525f48691d254489822122b4a683c89aa322a4c130ca706f0ee22a5348e90d0434c16fcd7aba25e688ce23a2b49782eabc9956dc8e9b311f32ed19324b88a90d16a29a12e869a222a4d486a125f85d4ad0468b123a4884696a7984751918a6094e4185d43b5510604ac91d30484b6e182535bf29cd79e21351c4bc8654d2b7ea6a1a1752f2c48b6979312df8675890bcb7ed2bee17d2c410d26adeab2655bf65d2928d7b))
(k 9 13 0x688ad24a2ca5d4ed0a70ee2dc458c79f647d6d1a3326ac85fc5d4b3b1ed98564c50a8b227d97968d950ba96a0b73152504194a26a1e48d1627a82352533413253931135262459da0acb2657d392964d55d1931952b2d282f429d6d5944fc9c935654acb761061f652cb394ec78495952ba5657958424aa585655105b97a84852ca714b2ce3b9da14b4245ba4a9c8358d797517565c7733e0c129c830c512f64ccf9169aafa5c814a338528a117d3124a8ee08eaa24d4672646597616d65cc788f8c4b2ec99461ea2d45282d59328c304519422be5449f97517924a6092a05196d142609da1a357c5d55117d4d4bd0afaf26246244d51d65cb532c871a31a373c23abf93118a0f2b38cd63cc9aa224a4743046598a23a494a95e5b309a94d28c23a4194d3cc23a4d4a6aa21dabc982bd84d4bd24a0a34d492ada0a34d4ed0cb2622b2a5898a6a8e8588e723a1356ccc311d26ac4afacb94e7885d58905d50963cd18c7af6b286097f0cbacaba8a8b1217e175475890833225d5650a711621d5968d3f32637e34a2f2cab7632a47422cf30a747c30472962c985d8990588f23041325488d1aca705d4f3162c790e1595fc8b6cc1520ad2a47287957cbf0f1035a7e39c43aea564a70bf14e5d4564baafe45b46a68b683124391a39c51829c62487424b16441896cd9718964cbdab231e12a1ce438b165c0cb21c6948b65da3051b2e32e28d655ed754d50d))))))))
(vacT 117))))
(vacT 171)))
(vacT 103)))
(vacT 145))⟩

theorem cube0 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, true), (135, false), (125, false), (110, false), (155, false)] (rootT 1) := cubeAll.1
theorem cube1 : ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, false), (151, true), (99, false), (95, false)] (rootT 1) := cubeAll.2.1
theorem cube2 : ClosedP 1 [(145, true), (123, false), (103, true), (163, false), (171, true), (157, false), (167, false), (117, false)] (rootT 1) := cubeAll.2.2.1
theorem cube3 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, true), (135, true), (162, false)] (rootT 1) := cubeAll.2.2.2.1
theorem cube4 : ClosedP 1 [(145, true), (123, false), (103, true), (163, false), (171, true), (157, false), (167, true)] (rootT 1) := cubeAll.2.2.2.2.1
theorem cube5 : ClosedP 1 [(145, true), (123, false), (103, true), (163, false), (171, true), (157, false), (167, false), (117, true)] (rootT 1) := cubeAll.2.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
