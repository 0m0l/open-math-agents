import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Branching certificate for `Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H2.R1.H3.R1.H4.R1.H4.R1.H3.R1.H2`. The lane checker on `Nat` bitmasks and its soundness proof are
adapted from the merged `Green14.W_3_15` certificates by Michael Siebert. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2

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
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, true), (135, false), (125, false), (110, true)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, false), (151, true), (99, true)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, false), (103, false), (115, true), (167, false), (112, false), (142, false), (152, false), (117, false), (157, true)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, false), (103, false), (115, true), (167, false), (112, false), (142, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, true), (135, true), (162, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, true), (181, false), (193, true)] (rootT 1) :=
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
(up
(br 103
(br 165
(br 132
(k 8 14 0x16a28c4080bfae2cea8ea882d46290a284284a882ac518b3544d5615594542da5a41a2ce8c5585474740b365c872ae166a384c9072d4668852b2132335492a262435ac580b562d0717d9914e9c94a1322f65797751cab0438b31ad2ac51ae630ca881ad5116a528a8a8e6a8558a71460a762c166b0b32ac8d282ccd55a462c61af6a4902b28665650a49995948119d10232e695491972fe2cd995640d614e2acb32940af15255b3a2cd471732fe60c07b29cb515e8f98b0f72ae59b7e2f8664769475045b421451ad2d08368b9a92146558684a32055928545)
(k 9 15 0x28a5442a24ca2a1156a45b4b2a7222535032e43b165b453aa20915b4a89352ca9ca2216d2b2534d48f20ac8f250a8a0a29325654707aab21e4a3050899564c74542ac3d887334664664b8a3a2da2c69a9613121aa0c72bcb19062c65385796338d5945410e3c8a52c62e2584990af07137a3c963199594528d51e51f5644d4aca922e25b4ac9f2a296ad185b551062d65564b6860cbb9c635463a229c81712eed096651d1b0564539472bc5f47d450d0ad2166a883165dd652da9ca2233a544a2a8e8a9a22c25642a5490a506394d62ca31590b1932564c724426a8e952a882ca3c9630ea544c701e4a3594e32c20c328c62c2a471ada0a95b4b2b2e4384383f8872ca30cb331d1b4e4ed05f0c5acacb82d2ceaee1422cd4551c21c3169c9452bca88306b4a8aa3a3e042b22b29610a28c75940c746d6562c0a921cc5a36b69614e465ccc985544ed0af0579aa31d650b997b2bd455649aa8204c8814559928a15e32e294a346c236bb90e18628c31665cc49468daae2367b857865d8328c558c196d0af14616d7721c2ee62c3e98328cc72ae71860c286bb95e439960d51c62acaf1692da15e2d57721c2d4b18c59a216a4c4790ab1f4c70589651e463aae1594c4408568b5474c49ee4183d8a294615658ca299a1712da58da767c14a9a8438625ab18365c6338caf0c311f1e5570688a50f22ee2947d664578b687b2c21f441aa258cc729d4f))
(br 160
(br 132
(k 9 15 0x53cb3ae25a4c28a896764446c35e3557365c5b0d520c31d5f72c2c6b991b18c20c1ad5f0c5a8ab98d5234448a317b21418e2d55f29e388cd2adc559457c32220d652d259d4505d8ee29d634341321c4c71569e85285bcb194a5582d4668a55cc2de58cb4ae630cd50b4ae653cb1833acc8b2524b194a55aca1660871666a864d7331658d9d1672eec28daa282154532a055a7e2e62ad452bc6393217628c2bc5190a52858c853350d5642de14ab4b0a59c2f66a9730635392d2b982444c98e4187b9072ac4b1732922e66391b0bb8be5446695652aca13228c20cb990e2e260cc28bd9512dace98b1ac2a4b6985284714b388d16714abb966a28b795f2ce152176334a55dc152b28d5099142a28a531d0d5ac57cb98b2aee0bb294594a94340a34e4a50832d4c705490e142544b38ad2cc18b6656b16166c5b0bb15a1851c45096a31c830b09632a463828c63ace2850709110618e29d6362d73514ed01862bcd55cc2f65acd520c5eca89691663222cc292b4951674a52ad6505bd992d2b2814ab4946265954342cab79694f41521524c8910da284ab0c720c0a52bc51a1a08695e13261ae658428d6766459cc9ae2388b390d14e5b415a294868a12bc674b38a12d463906322654b699730c870ab0bb88d674355911b4584b39731715bc990b796721c3f95e19d1976656b20cb351547)
(k 9 14 0x4fc89152c28b188d93f22454aca10d66454842ab210d614565655ad8d028c56912668a69c52a41528d87b90714ab289f9630a72ca54a1ab582cace99543423eb296aac82a51b055b3238cb78d5236b28594428a528c294b295286a8eb48b58cea6a2cec585198929a2ca4d4990a3aca5348531c31659ca305198e548cd38c244668850f529ac58634992da5341764394d214c70bd95e2b263826a579f22ca4d4992b2489aa8f86d467459acab58c29da2caa3a36a8820c8912a15614ab182ac539635ac675475a421c558b0852ae62ad635648516b28e16151c7688515edc82644290e584264b304ca6ab1b325482b4a91da59c2a5470cd5640b8ace156b2b321062ac20c87166b4a8e0248a9665654d461416a418bd99b2ad671c333e438429ea2cc490491222cc995cd592bc51cac821c4c8a951c132c2ab2b3aa28f8674a913208762c33aa6952b481ec439c531c2344c9ee2d22d252aeeb58b08c5b32768b69610658a321c59ad205191a264b30fe2c25ac8716c264598b08388b32c24cb3215eb4956a3a36a28638e315618e2ad652da0c5ace5dc62cc698eb29855ac2c62d42a2b397727e58cab2e6b2ab21062ac638a916109931d630b5b16615514d418eb285cd652b2a28339071063164d5990ab2d64d45accd97b316ac98e15f5b4b298d29a2f6664c6ab26a85953519b1ab33a1ab59d995cd59514af0c697b62c15eb39aa19b564b598ea8a3e0c2b162bd732c659410a638b68e2aeeb2abe15e57cab0b332e156b2ad62ca2da58c5a8c6a8a2beb298e15f594665455dced46d39))
(br 180
(br 132
(k 9 15 0x11ab29662b4508a72daa88488b5173316caa8a2ca9e88a82ac569220ad20c55976167694a35141aa3356519b1562cd45525a108d83e83e8c5166bb9aa31d4919d332644658c899371419121483196d98408d5167184449a2435911b32c62eb2a1dd64cf68c5993715710b38a329e58c8305d10255b42a282caab95f1c457cc495a9e94a156284344b888128c2364285bdad3554910732a31c14ace8b31a1285c50142d094a7b90723436a65d935dd450ad18e41c352b798b28a50828a569611567b828d1b55c639669ead607146c21cd51a51662ee21ac490e51827ae09495ac5acc194609e902568d508d9422cc868c728d9b16c16628a5ecd521a31ca30c721a28c6a843463946081514ad0a315e6ab4a14631c7116661ae62de2f65acc70b2aa22928e9aa43414f2bc63b262842843545095e244638b38a114a5190e1461425a85c4710a1114af18ed2832eb5946354b3514830c98a15149e8a4852486b2e19518a2d54921a31a3a4f5bb1610125151f45a8a528c16aa295a2924342bd452141a4344913545149e8e2d2827a514b514a568d52ccab51c0810c595651c71714c4827c8315616a2ac48a8e06298b28c578ab24551355150c98d2b1614262c857143145a85296318a2d45d0418c99a2518e21060af5cc871560b5204122b99772ce204d16942ad632159d0b797f2c664ca8b3a3361021e4a50af234b317131430a419732fe10629416668ae6ceace6aa8a0a535a614a105296531d894f559)
(br 167
(k 8 15 0x5dc22a51486ad662ca30ee0670ee31cb1863aa25d831d1b2a25190a29a4358913e19f2ae5a8c735654451c6395e08d1c451486a9a28e5359131a615670a6acec5b562ae31c98898b7626228e5ad456959909898e26251da5544851ee0c728c2d428d5127c2d5896bc23a15e27c51a2a534d50b185395e8a8578cfa8e62d1d29a718578a114e2d44f8b594d28c5288f912a283c855ca314a5d82145194e1bb5eca698951caf435d720c1523381c4672ce3dc5354718458c7b96a29c5acbf97b07d14e43451c8d8f714ebdb4a5343dd630dc334a68b50668a919d990c7089152a3aa24f851caf23631a225bb11b534b182ca5c4d2a8e4c5512c619617628e294bb98e3ba363e8b185dc7728e8d96a2c618e56444aa25390a29a2228e90d624ab0a1286286718c4a364344442bd0d14a0c356430d496640a92954d46d770b50ad151204851866256709c94d62416a2bc5aca91ec5acab05520c8531d5f)
(k 9 15 0x122568b514629c418ab514868a295145462c3169e8358b35151b031cab887534a9434a518b17b0ab2bc0f6b990aa290d56407d59539292888538b99860a6946a28a291529a61b42445b1050c5c4a51e454a625640795645496350d15062d3f2365cd49199292a3a3a163564564a39062942b2428ad47d4510d14aa894529a51c5350d14a5783c82a2888a55bca395ee186394d08fab251c52a8ab984754711d316a2863a9a21a9f851c8894628e548c75441c608732d0d51c888a390d10d4448314a57b362c629414ab196a0a558cc72aca70a483c8af4545aa8e58ca681a43c99751cac963514514a491111528a2d4a6ab21462362bca492214919ca899a2d5472ac2b2a894957cc30c58409472cc10aac8488b515a2154714a8f828c5295286a8a4440f2488a328e2a41222ad4754515345950c72a205a8a52ccd11868d88d85a87d1492a26a89f91b5cc5b1511392a26a83e8b538c3444f49c96a2723e98e4189e8668b5152988638f74e4ab5941020f718eb9831d9d2ac6b34451cbb986a281ee5a8a75646654706a9b133a1e8689850ce8a92bd992363ddc30b88f233a688e2a28b1828cd13dc16668a369e86b559071aaeb191b1ee9c814e508c56b429c29c618ca9a2e18cd86a90629da91e4624b28429616a4a9545150c70ab0d22c651c834c410a28c4194e14a14a654a9345454356b)))
(br 175
(k 9 16 0x27e46d492b230cb594f0aba92cc862cbb1562bc2bd1d29a16647cb387696b186ab88d96b04ca22b395e1326244d4a6ab209947d355ac5d81aa618994d4791a2d48a784c9da344a531c9108d9da2946891f2a4294b599aa88a88b2b3258c6340855358930615620d8b58c10aac8c331a53cb5aa216a59426535664c70c6a9a2ee5ac58d6d4d42956535453cb18b29c629e6a8544b18b54f49a8a896316315e5dcb39a2b298e8885d8b313f21c2ee31ced5942eea78254214a931ced5351b4e44d4b58545350b1a6a4fc1a25acc7544996643442a2b5932c48558b31572ec638579321762ac2655115ea78ab8638439a5322614d5312a896330c1995ecab8f20ab3553f2c65aab21611635b4c6a9e34419f565992a23123545ccab59cab8265512da04cab2cc8c6a363898eb5a728a8ac82d5614f42ac19935a8aab263a722ca294c28529424f4ab82bc529961ad3f0ce98514a8d8d50a9142294c75442940a565cbbaca5b51b159173594d54e4871591614f4a48b2814a639429eade1592bc59cb58872ec564ab4fc21c21c559221da2942a4508a521cc75444545282b25a8a531d3d03591b18e3165dcab295654e5a50295654e41422a45298e2ad3d58d09)
(br 132
(k 9 13 0x16a55c2cc6196d21a66416661af6186abab2a38ab814e6396359c55c6ccaba8e59ac216662c50863aae0c726563041932b7ab29e8ab89e8a50cb865d9d166ccb26b282ccb3b0a3322d4bdaca6a8b68b38a166432659d653442c669453b7e59d8531d594e428e8e9a50264b0b2a614b518d2953d061887316b78664b096f2cd3f0c68c727a5284c8a53b539595490b296b524c88ce85999d20418a2cd955246ac53b0a4355917119932271565065cd5b22b28e18b30a313286ac2a382ccc5aca7680f6438c31712cd5719d31621acb8f75943826159d0991aa5988395747c21d0d565bf17c6542aec88ed2d6c296d19d062c83674810ce906869490851ab7342ee62c836749cb321326ac6ac319916fd85564a10b8ac60a3156e783b8868b32adc55940c7595cb32a2f6cd9da05782cd772ad91595470b2a7232ea4ad603895ee0831d8b73cbd821c3c94a14e10ecb9461da5bc992cc185704cc902614cc9976748319d4e4a11492e2628578a30832650d565930438549da295650654990ca932d89da0993b4a3acac88cc99d31a09914686b2a0c351c644cc9da34a2cd6b14eb2ac20c18c328c59a8e5ad710a31762bc14e294c717616621caf47c1aa294539ab6153910710e29c579a2ac8644b885bcb30b895ed28579b321cb1ab2df8438af29c1712bcc591a19756415e338c773d775ac8359d45)
(k 9 17 0x1f21112d461a9211b52427e55d951652c2a3a3acc8564d119927eb58f70888d288fb6a59d593445643445d85d94ab19da16d2c2594a49676647bad6638444ac9a20488871328fa6a594b3b323dd592925856b35419f5ad4905d8a331a16628cc698e76a9a8da723322a46640f224454ac258d954d432a634cca92768524d116d2722e26894a29262c598b0aee292584b88b30c9aca615392645c4b09a2b58cc8316b687048764d7718e9c9da8d9590264548c996751d71664132488cb9851356544906fd8b1bf32a4c92217624ac616629430c3d8a710618e4cb560851863444cb2a68caf1e4354ceb32ac833aac9a2167106639da9ca3e2d60af26420c15e2cd47344768f2334147345610bb3b4a96641e4176a6863ac6664ed15e30c1322bd990578b32647934559435450584991652c258ca91a50b18a732e4196d7046653116347d5904c84cac2a387a963564ab986d1826ab094528e106332a3b124c80a31244289920cf71452bc2ad635642c259c9a90254828c579322a458c638af564a705856f28a58cab93215e664bd9632ae5155930d95157054b129e851c995149c9a203164cb129e9654fcac805798b5c47756559cc9932cc8578a70a30872d4578a720d595141ee1676647b9aa19932659caf1ee63ab22daab8b38c299956464d35515395ad15))))))
(br 123
(br 99
(br 85
(k 8 14 0x4c42d28aab24d4b50a8935272c396953c4e4a78b514f14f455590991122844549e94d2040fa205651932965cc3d57b455590b29594545aa6a1bb5a14d2ca5a54f28a29c5245ecb19652d2a78a79425146f0282b197729e84af6ac822ac3a9e29ca0a6a5d85a8b489b53c5a4578a2a8ea08548a0861485285392d230e2dea094f5451f0da8a31322cc3ea8201ad91354614a3881675515141463589b166099564b49632853d424a518b33e5dc704cc9935642b250a8a0bb8a74e4bda9210e212528d78a720e4c88520e3a4890a72f46bca32f6635a95458717112ad4aa21a9544a4a3a59422a748b314a9e9450c5a7a514a48a39495dcb5062cacaa251d151492a28e8fa53c1ccbb94eb48c29651b52ca9e8b19452ca28a3ba363825a51f5056b)
(br 61
(k 8 12 0xb19430a69a2514d990213d28a848d15642f6ac852aa2578a494367ca68de53dc310929e29428c4fad627a2c653c5aa3a514a68ded78408a52b223aca8a89450d68bd454a2ab229509145151139564a2a2a19114ea89454756b66c5642d2c696d2ca4d46b47d14aa784e4a52b268a9623e41c848a796f2c6378a694552c2d2cf9634f4a2aa2614bbb365945b16528a5444e9631ea37ad61b52d4c296528a2f65ad1f5645449ca6aa08d0858d4127a2725c5452945442ec68b420e953d35454ac80bfadec49855653d0a50a566d4542537)
(k 9 14 0xb65ad1d5448ab0e4c84543c96b2642048514a5388e8ac841ae6ac9656b4564bb2d68a8388a52d6a2828e5ad1d3545ace95a4b52821452de2d8204a3906b482944094326c544a493d0d98965dd4720d87028d5151466d3d4dd0908491f084ad251d830a30a913a5146b0518ee2648f966b58508a54245a96608db66598ee13a2942de4c9668f866b98b48654b4936c386cd7309d14a5456b47c1e42745197609961c8491f2947716c64ca79630791a22e629e5d8d10a7ad25cd430cdcb05a9361875a4a88c3a3ea1b361692a2a395928a30e30ea7a2a0e0aca5b58704cab2b9a3ed990605293642859a3e2ca534584aca2a1a253d456ac236a094f5a54b14528e2a250430a5cd992d2a294a34251c61ca7a6a8a86554728a30a61cc4859b369ea129b90e11513ab582657716c0b9ad61595e53c1695ad4f6bc771830af66c5cc4b41c0bdb5e35e514a15dcc583b97714e57ad635828e8aad216a5cd0929e0d7aca5a5b30a78995444b61c5a4565cb06bd632eeb4850d692da212b1b0e165425736cc2865dd6929a46c1434555929ab9b36d68b48548a70cc214519871872e63e8a797362c4b344830852d65a4504a796b1492d6a29870b197729e52a7228a28c5aad28d8b785ac9961cac829e9c946b4a2a718a79eb04287193a294870ee29c5ecbb842b0e5a54f6cc0a8a12504d98ee438a70849392da518e931222a42a9ec180a5545872e6438e30a291d21c5a4b19c6d78505911730a93a4454a291d6bc871dc538b48a753d6b2ec6f)))
(br 113
(k 8 12 0x62d3d1695141452d46f3442d2a085956b4e4bd0bbb663785a8d118cb58d614a5ad4527a5acb49775146f2d4a12625782d63fb362c65bd370488cd28aa089921cb308103e90e2d42c69b883504a52d627a122a88b594f4e40a153d8f306142b58bb8d7ac636662d4f5a49ba8a379762c61562bd4f05396b2ec518b28bd1324882d453a9266b0e05e8b31f45392212229e15aa490227c5e8c58790af1465087d354b50a73356947458ca285096553c1a240820ca790229e58c6f2ec5784e4a1ad60dea789c97a1512041f4bb94f286379a25182ec5197a1562ec57a9e01bc6b2bc913442863784f8af14614241ab22acb535569057887156a78d152c2722625445ad392ec15ea89a24281ac5e89f09f2ec5aad24e4d50244af3449961d15)
(br 93
(br 155
(k 7 8 0x3154f1655040b5295634f429ec7862d4f5ccb1983504a551429e378a294f63c55ca89612a2594e953d35454ac858cc5ab25bcb198556428d5129462c5297356440ab2b1b7e31eb4ade5fd5918ca1074ae21b55c58f18b30aacaa2a285a4b097151453d8f45509)
(br 160
(k 8 10 0x5a44295614a2245089d0b6a7229415eb9ab242a8a159244122122b2ad60ac922b2ae69c8b50ac8ac8beb996f2a2a29aa156136a288327ab191f1b353c6f037a8a29e2b88f8a124429e3ba8a3795e53cb18a12445a85b5635148329458c0a51dcab15116a37aca156634ce99930a508e91bd455ad1b05aade1632d4b585a9511bc20ca78af29416b1bcac8a51ac2e24184895e525733556506b1732141bc2acb995e20d851591592d6c28b214a5457151509)
(k 9 13 0x2b2a2863d45474514b08a29468a83e4a491d2b210a3325c4e947d450a2b1e2f655c354428ab0d520545565152d42c255d3d2b2524274474a494ea28b294911f29d395ac59410a335595140b89996bc8fa8a37a360b5aca9ca2a68818b5bd655240a3615591492b229452464d59355654e42ac5956f2c29e8294ac8ac8c6292644614a4ab224b7e1022ac332614a4ab231942a2a120b2a9284851aa207d18a8e93522ab089e93516b0caa7ab09354549d05956b4e48e8b515727a5445459915718353d394544e418d6856f5242ca4d89f26c5789f146c78a521c578a30a315ed888aaf66356b545093542d6a484e54f20c16d2c2a796b2ca9c8de8d85bd0926a16310e84aa253429258d090b2842951654518dea79062d64d41462c672c7d5ad5129a1632c2595a1074a2a4e451a6aa78ee14f135544a6a3e272988b294d29214923a4897b5448529cab61c0a516a9ea121492b51d08e96a18f54515584a689c8b595e58c5098b4f50929a0628ee29d6b4742d629d510518ee29d4f454ab09b1592d42445081bca5156a7a3e1425cc528a16558529214a225710ca942244814242d4a781e4b50a129c68a2a31e284558a515105528452902849461a21222356b14a16a0f65cd1f08e9951bcdaa1240853835ad623ea7831e5445090224a125595aa284896b0c692213e5a90214a1022d63b96f0af13621c6b04197318c5f6fcc198b31e2ca5c5af1bc18c58db320c12235956a8a8a5ac4098b544245491492d4a68a494d2a23e817ac7922204b598a8e82ac7706298b286418b18ee17c6f04096a18ab594327c0ab64d5928a28630e3456b5446b454d5151272142524655452d40d9ac65ac6b17330e5ac3e8be47c6f3441632ac7702d463284a889b09b29ad98de0b54749c94d6254f46d69)))
(k 8 11 0xb55ac5382bcb514e4182a2a2a129b8a28a552ca2ae64dc4558714e28ab58a29374249f053a2a514514a4a1214e0e23f96a5587c9590a0a369c88e96a2d61395aca345416a9e82bd3d2b430e408584b99694f53728d092f4514ac8c396b2ac5dd472ac254812825658516a205852ca5a44094a9e832a54ac26154b13a5cd591595451542413127a524870f65a82d4a290e0ba2947b5051b14710228ab585856b05ac95584a4b2a1022ad1d424ad3342645141455a59b2c628a5b4bba968d82954529a454b29594dc7f04ea964dcaf0a38a55cc418990b9a8a28a248a3a2a9b82945a85454528d091511452c2544a34548121cd1))))
(br 99
(br 97
(br 179
(k 9 15 0x1514249c8a89636bc3065ad4518b306a896f2f658cab08e94d25416a5083c8fd254b30a894129a28c5a8d683827a514b517a4a828ad09472443423c947254a302ed891dc5986b03c8d683942d78c18488891fc254448b51111ac8388e96629d7b2ad690b18254af5a54d0b7a1229ab4a820a1146265094f4199565650685594253d29a9c8a39692b23b420e5c59531a06b166378a72e2c58ac965159344b88bb0d5146358de1fc59b16389414242d63ba1aa2ae614e0b28a74455129e535cf0a8a222ec5396b5ec0f510ca713914e2a2409111cc5442cc224ab146c191f1dc534146769110f514629d6b5446b11c27a504fd141424342538b318341d390fd11d1ea29d6b1da23a354b2a22a88dec382547f1451dc29a5653944c5640a3132b08f2345951952d468585159342654b884e8a734462c53976a2a120a75445453d4442c6a085d8995150d4dc27a27a5345aab2b484a8255095642cced2d69c88e9591da5ac5ac769596a45ad415455f)
(br 166
(k 8 13 0x1352444d49d4e41575249c9325a4fd0d298706a8d2a6a8f91b2443b4ac93513547c9d4e44d429c51cd51634d49911b254fd6a41592441c479514524b487a9451632d25146f684514a58ca8a75a5471494d4fd01e51f5645d8c3a6a9c94228e30e52c9113927457c4c8a72b26a98526aa598351c9aafe57da50afab23b58d2444d4fd0afab24e49d70c1da51c58d35244132409353f435457d35275a9282a881ec5187f2545a5451510a75a547145564cd)
(br 62
(k 9 14 0x990d298d354915945fc5cd134d539053aca2da4e9693f4564b084889961c4e4b096946c4e44e4af94b5642ae9a9595849d45426a5249b0b6a924e96a0a4ada163296749494d4fd029e52d35665712d22be33257c9d296aca2a02759956515058d835b5354e4a102d644c8d922b2853d134d5390991a22d6155871612da4e4b4a361592644d42d69aab29c93a8a84d499131282b49491495b41365a8a7146b29fa3a8af94b16917351c564b487952d310c3acaa480ab58d6b28eb2a82668a384d4748fd132a38ed61c28e8aa6e1593449a8fd52c1592d69caca2ca5b428453ad22da284e93222659556428c5986d1992b24ca8e2e20ccb16c8ad257d6b45417ab48b48b3132488794741592924e9393d42de508a3132274159274bb08713a50abe52dab0de89922427c438ab132749596453570c17f5953909f20e2642d6c584889d1321322749f5fcc3abe9a8ca8bb1321073166dcab19561c4cad62e25ac688fd132a385c44c84cad6c394b4d5150a396b2651d6a4137166488fd19ab285ecb7b2262d3550551)
(br 218
(k 9 14 0x2d20518a7594b4aae9c88a9090b2932136264b51732be4ea72ac8ac93d0b995f4f45c53506249958cb4a827e82cc74862d591c53d1472c65bcb5a828482d28faae53c5ccb495f5641fcc185ccb313e274a795947c7116526aa0a723a82d24a83a8afaca13558d41264fd01d2c2aae5953d05b5475a4b1a828484dcb984489961d5716953c2ae664b4ae6aca2a0af8d64d91f1590b32bec192a095594d10539662ca8f93217326eac8ac9412ccaf931053afe8f93a9cb522b22d2988ac969262159244449d29e8b185789d2b247c28e5789d435731472b29ba8a6682ad7b06f0fd0e91bd4761c1d2d197b0748991a23f8bb62d3701acbd2cad28b798b21c598316acade51c59453ad6558b48c597f13a5da2aac8cc9952f66141ac5990762d3511f5ad5f06b0ee10927235931274bf8d61dc539071472d655b7609d2242ca4aa727a817495122264b361c5fcaf88a9655ecc38ac96636622a4d4b2b2a564e91bf159222b78bb1651ea454a762d3770c4c45981d2329222045aca392a5580992cd3547d5f16b26a444264889660a317ab594726a9881dcd51328f8b58488bd1329a9d2c38518d50d5132598b28aca7a2fe5c4bda6a74a6ed48af96f2c62de53cafab20e91323f58751c634c387a8b314ec589a9656456b50551)
(br 231
(k 9 14 0x424a293916a284bd96d2d6a89452725bc9d1ea58c5bca285a9ea1596549d13558cab1392c62dea3828ebd91f454b18d294e26c4eb7e2ca15e29c4eb7e3a8614b6a3e4f4a14e55911f0fe10929c8fb16ab83455916b3a44e45656b0f250a8ab98b793916b26ab18538424cca2a212b7acaa388a84d4fd58c2da584774e54f077066aca5844447eb162128e8b2932538509760ee8faae2ae5c4b196b0c8ad658d830ca8a75ac264730ee8f89a8d4a22322b5ade0f519c58c889472d64482cc53ad6398174b58a31124a851cb58c229c991dcab06aa120a31aa84883a723a4912c6585832d629c748b58a74243c92a1aa22a595110d4b4a7491237aa2c382da8f8b68b68eeaca722c64e54f0ccb5e1076558b11f20e2cd9d04eb56b081dd7b26ac2830ac398b4d48eb52a885b49aa725bc5449a939274594ca93558c7aa820d677c2a28a9096bc1fa508b31dc83a7aaf8244368bd16a9c8b08b2a728a8316aca7a0fe29d39066474ac29a9394547528a28e504a282e6ca9854f4b2945564cd0849395646657128a50833ac2b461b3594b8888ac6c38518890f230a195454a2b3a5088a9652cc2444c8733a57b051874b2a30e88aca14e14e5daf627a28c66474a6a16532a455a930a88ade5c58b54537)
(k 9 16 0xa3959149424a89391392822725049d1322125650d1952be5ac2d626ca3aa284a3a6a82825256d3f4524b0a3a5a814e13a2851f5b5393d458461c55d6b2c29c82be9ca1252d590132ceb125b42cc5396b16951d953445acc485ad8b23eca8b58b4b2a624afb3a5e85ed692de624af8af8a5adaac8c89872beb5b5a13218b52cafab2352a3b0aa8a2a13a11f2c2c3a720a5ab261c9d45434a614ca88fb52af8ce86ad5f654585ad5ec57c32ac596161d6b1850a13a464559282b7aa29a82725056d3f48e82da7ea920a396b21d1d54410eb6a72564d5013a8fada9c9ea0b595f5b4b0a722961732644e4a593acc81855cdbf4e5095645bcb58598cc9422756d13704495927462d7b2dee6961264c39372be3586f0e650853853b22584bd70d950afab251d8511d074ade5b5112b20e92244cad6d4aa28a8b58c1ada332ac9611590ac90e17356499050ab24eb322c2c3a2a13a7e8bd9612de0fd2844c8b596f2b24e9616445bda50d5ac25bd8516f0990c1b52b596f61c224d4abecaaa29a84e54b2d226a41d590a59392748496916aa484e8ce9a123e9a93d2745e84e92a9c89c848895112a595945422ab0a12d48b493909ea124e5072962128e821c1556903493a9cb0e2725a51b16b2d284a92508a48b093d0b55245a54520428ab08c39095a5470a2a0eac99a16b0d55bd6914961c5654b09512216b41ca490906aa3a30e60cb5a2a3f569285af14b0b896f2d66a8409fac3a3e13928d3109517a1352444547e92a224a13a5510bde9))))))
(br 85
(br 168
(k 9 16 0xa593113208a89d2645db0e53d35029d876d48d94f44429e2fe47ca7b0e68853d8744d470b1a1229ca794b26e32a143654b6ace5649b8ca95947caf2c2594b6b0e5a54f34461cb4b2a564d109923aa78c3a1289a8e11351c51ca1a9e0fd61ca744416151c5396361ca7a6aee96b17f3063442224d54f21210e53c62cb30ca959344a79eab5abe29e3442de57cc4881454b2a1214e888a788494f50c53a8e10e28e5fcaf29e31653d9114eb5ad213153c2fe688830ee0852e2ca8caaca5b54f0b296d53d1351c594c296d14750c166a393213a53a220cab124c5432be10e3d4644a18f56544256d2625787a83d44720eb78bb23e29d8b5ad8770c53c6880d66a899344167474d121257847cb39a2a788e9852c25c42ccd119153c61d0944d471672c61fa9b8da94707329d8706298b2ce53a9e8884e444829db528e4c49961c2ca57cb094764453a9e9a8694da92a3d421cca9b534a3d51d0c199172d35083ade1126351f098898b16214732c65389e91d10932a3a451c8945429c47c994d59111d0a331a51c7d14e7ab0e0c5ade5fca397b20e1091cdb75945942cd9519114e51da547418b1fdbb18b306664b89b7694284ac8912ccbda2ab4ad6d48b182ce5a5634dd1107318b2c6888409470b2a624d51f0b8a8e275132658713d0b194e1396344c88947c2651361cb4ad613615f1ac3fac62fe5151f13d44cd114527227226535059ca190a335654454f15f3225a42c65c5952b20358c26aad2a286344eb122be9ca7a8494a0f506b594a302f5b730eb2ad21ea9e8b395f2c65bc0851fd3714e47c5a50762c32a26eb4aca4f43a442a8a359895642d63582758b2f65ad1f4d42ce47caf1651652da5a4c494a2da5956b53c5ac594b694630e60cb3b2a5a51351d41)
(br 179
(k 8 15 0x2f653c11d51c5295242a9e3442a5415a42d653d592829c84c96b040b1621cd129e23e26483a82a28ac85cc344b9b7eac94d29e5053902b2ca8acb7e6886d4d299573d6b5cca785651f3065bc6fcdb99351cb5a82a28488bd82957b2eea38528b56254f14708547d4107129a12214a4499614329aa390614a2b24f464cc1a82388a190e5346b345692bc057ae6a3b2a50c53d7b0409222d6504a79d214e2d62a4ac9a229c4cb2ab994f1955059951456427aac95f5aca79414e49d0264b494aa28a69612d24e416951cc1b2a14a2d2a395ea29a218a57d6b0a6af617651c684a38714772957b0a53264e45ab12b4a9e8d853d150a78fd1a2a693d2220a9236a693127a52ad229e0c596d47c53a9a53ca52d64453961c1695c5450d153419d515732d206fd7347d4527aca9415643f4529372e611f0fd19a4e4a75358713d04489514a2a569514d1051485272b4a9ed083f4b4a864e44e54f44563)
(br 102
(k 8 12 0x9e94f29a1450fa28d47584594a6a622de23e5bd6b1991faa3a82091222b185391526267488b3215f282b199904eb322d5151255904e861d654c4a69411f44f4a296b085564b894127a514712bc504ac91158cb53a411114ac388895e2754b05ac595ec5ad4546d490a7143282de85156b2b244452829c3e9411a4850b5a82a3a8ea094929a3e8b291514a68858d6b222294a761c6d44c4176ac9474547d664670a51472d62d6294b514723e2954f18428e5487116a294d12bd6913d0a3a8233aa496146c27a5056b2b22956305fc8128e2954923a5045842cab59d29eade14a17352425452a7ab58a194107114a9eab2146295475a509)
(br 80
(k 8 14 0xac8ac8b6b0e57d3928a0832ec5eca1a8eb485a49a96f3f49c8c196907e8856654751430a5a4a29775ac5a54746d410a396326a7e89aa72262ccac6504a395929223a199654aca2ab484555926a525395ac32a4285654d26a9c8b88ccab2236b4a2aa78fa33215928a5ac854e4332aca2a2be58ca083f9395acfd2645a4514b58e622a4e54f0a3a2a3f5870ac9692149c81748304910a4c9fab189d29c05d6249c8714f420e28c29c994f45ad1d25462828eb4a7a17b5cc14f28e2e87d3a56913d2da2dab9a72aca2a03f9321c5592c65a4658ac82e871196b485b4b4b8a17452a82b58bb51509)
(br 201
(k 8 13 0x2de2fe614bba8a8489ea72ac94d2e22b251ca288aaca514a39592925ab2a22a17f564a4a8a07f29437e3fab29c9a237e29ca3ad628a1cf2d6a29395942d6b29475241a2e096d1131244e4b18688a7515cf28637e51c5bca395e29d7b565095cc1654d56328e5bc2d65656315e28e5959914746d451650daab214a5ad655bc4f4b28daad6b18594a794a30a5b4b299b5ad4542428d395042924f41dd155942ca4d541141425630a4ad653ca68b194f4d53961c2ca524a928a0852a453d1561c5aca785496b2b28691d222b182154714a16b1843888e892294b52822ca4542950d344af0c292a2d62f45290a31a1476d4a68a52154f0a392a29e515911475dcb50c18a6a8e428fa29a29a5154729229a51ca7b1268a360b7a8a2dea0838a7a5285dd4516f306a494f5ac166bf94f14564453d771911d24d94314ea38bf90729e644514b6aee29c1aa489131021c4688a526c53c838a750d5942569)
(k 9 13 0x665630a4a22a58a796b1412142bc8d96a10a15e5a8893f56913d0996648d852d59275150a6a9e29c2da5a4bfa9eac846d69066559634b6abe504525875ac62c5b4b2a9613a58cb6abe17f14eb5ab253d114e417318a205655249e8b296951c1a55cc2c6bd8bb5a56509cae65a51556457c2d261d652da615490a4aca9c8c596504e8712ca3596a9e80d65aa7aa0ad684851ce90a7a3a53451d412145049a9490a3a36b29355046895226a46cb78a694158c993f4264a796514f5949ea3629cb296d524a7a3eb583e8990bd2455916544413a47d4129e05393ab696161d354e45aca78b58ca2964c8b4826474a8eb0b0e2225aca3a3629627ab08b9ab24ea2a062acaa493d28e204282b293d1474556b4244e45b4ac9a229c2da4d5390954541328a85ed5929e9cb6a26a5b4a7a3e4453914f2b22651527599026a5a5b5504a589aa9a7e86894f132444159534d129e8fa72b18b489c8bbad61653f4cca8ea087e8a79774e4991391493f48a9a28d81732bea49415949e94a04889514ab497352458c9e96d2caa0ad62de27a5957b51d090cda9))))))
(br 61
(br 165
(k 7 10 0x16d6645951b26a9c89a9fa33214f5a51b4543f460cb2a724544545b53511532c5649a8faa783f44e9392949aa82d48b28529651834d4fd0b69656646651f0b2ada8da72065b3246d4f1a28a8ea15e1fc538a50b2a22ac8538868fe688ac965111102294cb0faa785291b504cd0bd9836ccac8ac9112ca4d44c4c49962b25fcc19351f54f0b313e274518c4a3a4c4acade2b8a70b6a22529da2f65bc8d93550551)
(br 155
(k 8 13 0x1450b4a8a6894f68455ca894f4d4514a49695144e4b4a7a27a6894f0b294d1651f59d1655cd632f65dcb3504a501bc52966a28a2a9ed0858d3d04cb3217674a8a09b1ad0c52945dac6b2a7276a360a718aa88654b09714f5671395dc59c539390c497f544b48bba7234465567595591512ca4d474a9e8882744cab212a2c22e65fcc2ab25a8b79692c6529660993b4d08c48cd973356c299332aacace2d268426474ab22b229551053ab25c413252aa2cd8654b885dbba29da10bb564342314bb14e7683066fd854e41dc5646b674b88a72956751413d584b482ec53acea2b428aa120a7ad255caca9a4d42ca7e82bebdb0a8485795f0df952425b32b2b4a8219d30a5cd590ac9412946ad4d5a4b88b49410b99a229d593342ec274a70a519d424538ed1ad675150d)
(br 160
(k 8 14 0xa318516f2b25aac6644c69932ce2dec2ad613a5d84c94a9e82d45d859c831776bd6b06f2946b0a30a55a42956f0bb14ab1ae6b285c49d1521660c1b3a3789959ca51513065ccc9ad6a285ad650acacab485656529a2de5ecb594f4d5510c4ace5cca78c69b73262e65ad9f2d2da85656566539059d5934416ca55151f1952ca2ca0893322a4a5026454b32b2a6a7e8294b5aca84ac615e0af2be625632a4848c28a79735956b09114a33a214b299aacad215e0549c6c8ac62c65ac57ace2ce2ce2ab3616742459cb096b27426a5adb716b20c4cac6d785ac668ee47c2bc5d96b59d735150d14f05d8ee47d730b4a1a2722d24e4e319a5454d19d16647d6557c2d2c285b4b493d294c2b6a14f6dd651852e666d451655dd6b0a79515acb29630b696553c30a514a912a47d6b20c515733b51b)
(br 180
(k 9 14 0x26c366b395e21ab181a52bd515bcabb8623a07914aab89b2dea88544a4a2214a3795ecd847d4529253573149041852a3eb9a8a5a85342a44a8ded09110a72a24f4524a69515b416629c59c6f68466c2bca4ae652a8a09116a3c88f8a2a1a44ab2df8a894917314e35ed08668a911f214a508556545654d117f2f62a2d78da99f1ab5dca8abe2ce5642d94d0bf9676945fcd5a9a3782f45aa222942c6544658832ec356bb9c637b5e23a4e4868548a5236439630c6a36a6abe4284e4a6a3606f29551058d39294d590d57d8953c4745954928a28a2ca624afa7a524a50b392a244454a290228a4f4a56841222d459871312544a7a2a3262ceb985cc38b3a3a59b51417a5bd8909f1222ece94f5594241523b8b30a78b52a41c4b5424a893e14e5bc8f95e4182d51b33214927a48a12b985bcaf3325444e4a4951694599631bc53c5a8388b32444249f57c145344b317a28a2149c91f29417a314388a54249f11528647c20c449a2548b98b32c65399613d28a50d9f2ee1512865782a25393ea7850d3d2723762cd511bdc309caca4344253d0b18b316a71951326a2b5e1594f49c8315935157315127aafb6a0b9a9223698939594262cc93914f42457d514542c647c5390a236a4853c215a516621da95451d1f45142862cca71495bc564a4a3e5785bd4927a5150909e94938c8fa3623a5148f847c8eb8e514870b7afe1665391f2bd5166d6b)
(k 9 15 0x159274ab96314a9e8aca6a2aea488f85293a2b22959916d58d3915113a2a452aa24e48733e14921d1b1512da2fe9cac61a95444d4a8ac64e409d5453521a1668aab24c8a18b19674f466549059d99564b188dada9c96ab584f4fd05acf512a8eaa21894f4ab8b58a9545150b6a222dab59594e4d10b596304398513ae1a2a295510875245ac59cb6ab2163295654e40bf9892d4c28bb564584d49855ace92ce9ea1236a23e8d85c53558c4445351b11f2cec4a723465ecc18c298304ea225ad1b0c52cedab866244445ac43a3a36a60d3530ad480996d51f4d4a55454f0888dfab29c898a7a19aa284554311109d5653d2921592925d8a516714a8fa8a28a4442b2a2957454a494eca84f4fd22a19919559c37e57a3e41d59292a28c494527a5b4ac8599674453934416356414ab198d5351f16d31a37eb3a360d8ada634cca72564b3949514ed0bb14e1328f853999292106292688a73346fcc1acea2859caf053ab25dc9a93a1af2ce4c59944433eaca3e165524a297746d395ac2caa49632ae06fcb3b0a2f5594543a4bf8c6b5e1465fd595953916532a14eac96b1592d6cd83665ad6114aca86ccb5ac2645652e214a14ad585296b1dc1a2d596528c38e6ccdaac23a437ad99636759556567514312bf8b194e1365fc538bf8a769cd7853aae598b08b1b425ac2926149d13226c2744c89b5fd593a42725bca28a521c28a5ed592bc5656359d3d42573)))))
(br 55
(br 181
(br 180
(k 9 15 0x2a261c38d430f5b0e424a887195150daf1af3225dc771432a21516bd8953c29c434c2853b06514cb0594ca952d48a50a928a31452aa213d614a29425d8c29950af14eb294514513d28a3c939294e358c0a56bc870ca98528a508ee2c65385089e94529c29c29dcb28a53c53cb1b5e30e83b7e0c8bd650ca2b8e2865dca2a0e29d6f23a4f4a896530a515af14553c53a8e418a493d27229c13121ad4aca614529525144345bcc1a8a50827c548a759435e31498b2a5951d28aa899614532c35ea89452142844e4a2949294fd16a71b762924f49c8314a316a2a4b18a705d9aa14629cbd1493145249e9392a5a91240f2538af0b793e29c8309c8fa29c629463a82368ea9228e5bc60cb7996a2862c39a1258cc88a74f49c94219935a474a320e3a4538a491d27a31a4188a9a2d486894aa88a295129214a10a5ab161512728a91d1f44545288528a6dcb197711528acc89e97728a8d9420a55150d38da503594221251428a84a8e60cb792a0b51fa454a292a0d62d4355a928a27a50ca28e25090205ab12514b79421656243596f2a438ca88a8ade0ba0da6a8676bc950a89520d65dca11dc8702d53d2a2514d09391e45449c95213d1c4a494515135509294b3)
(k 9 17 0x9a93a10629c5d9fa13d51d090695bf332ac94916118b0ccb166bdcf5c4acacea286a487177222539bf3069c8a195704397714eaba9216551c6bc538bb27aaba2a157524594b08d4a929ea122ce62c62d6d1832ca6fc5dcc29c629d494e438c1156546251d26a5c4d6b5e22ad998b21c212e5859a2a41caf18b2da06b62c6290744c654b2a125289e860c731ea1ad6447aa7a4d5af06b53d33a6545eb122ce3a4264b36d4106d78a70992cd4745410a8e9154c5a95458710d1514d44248389951418528a4e9510d4ade38d631ea418595672cc5d8a70a894551cb793a3d48314e2725bcb3176165645631ddd70a5191264548cca8a16558d3916327261438d4546c2da6354530a84b82059b5ea88c695146c6d4c28bdaca84a7a0e328e898a29512728d8514b286b6fcc18bd8bba8aa3a1251a822ce41c5fcb3027ad7aa2599391ac58c4e48a9512cd831631a9196545c70e5906191544a09492cc7716341d6f04ca7a27ab189a859b5e1328aaa22364d4132598bd1592da38a2a9c9c609e941644bfac614a10c598ab8c88a5545af15159c870c4a72544545b715159d4f2ed5f))
(br 193
(k 9 15 0x2824241875a4a8a8ed995f1090af94128a848e24f8a894d14d2a2c39412be578d601e4991411634dcb4a36d988dabe5285a94f10a2649f1392922ce6882951b5042d4a08e6578a2862d512c68887e8c38b6bb94e7181e48d88d9495142be8da72149285092944e4488852d229e4243c8a096944ca915128a5a44e4a2969424a527c424544a68f20e5aa2c3a9e14a3456329c4e4a79090c393253c848f211b1522155127251421d09294514a69671126895e658b785844455153d872d230e30ea7a8e38eb98b385ed0928a28eb4b3e62c18d1f44d488aca444a39421f5712cea8861d674e40eeb89675ed4f6bc524a68445512d2b78a894d62d070c39fa35e61c4d53711c1675cd4573c514a694130e14e2125346b4dd7b5dca308494a0888a6c394e30e10957d7f10904e885524b194d61ca08ee758a68a093e898d7963084ac628c35e59c6290223ac49315442da4d48a8ee4453961c14ea88a8aca1d2315612c62e25857b4dc4e409d5448a9022947757d4f0b4a92514658a78ee0988ee4dd6f54429e659670a49415a4a28748a5544b38eef58a8842ace15115159c851dc30e5ccb3b2a1512926a8851dc9d16315118b30e4e54159ca7949295b304308a9d2272504851ac26e59d1b0b3939595092941aa2148a9111ac2a24249c9671ac5348a90a29a748ee4eabe43976272424a4828aa39492a2848fd0a90f22d25449c859d4535509294950524a3a12b7854aa20a92ed452d2109294548a4b822a25cc2a5636542124e4a5152282545895a5b30b50792a25287e92a2a55f21c29ab4949111544a2915051ca31aa295510bbade14ab4a922a25cc28569515092042ce22a9baa22c64248ab4211529a6555151c28a59c514caaa2a38455872829aade15128e849450a4945424a5151344ed264b3)
(br 205
(k 9 16 0x848ed28209d344a09fa294389662d24f5092360b371d5157cbd9730af59ccb0cb113132418848d11da1422d24a90e294b36fc14d5a459d45167544cb05dca2a36b38b48b3a8ab9906d58fe0a52e6658831461022641391e44f4a2a12658852942a2ca9413f47329c2f65a47714e2822cea28514d14541a2758b3a26a89962e6212504a6ad25442d25ccfd05aad2899771dc538578b4a265ec29a424a0ad25157759c8315716d2b28a8b3a8a19530ab397b17b5045b58754412a418a519529a40821cd10cf98725454a261525445a94ac48a098706a91325452a12dead259a8e0d1584b69492b215e28a5a8524b529ac38578b314e294d10af236a0ad20ed30e505670a526a30e345150c69695351b57d3918708eb0ea38c398b1666bcb4859afeaf820c991966bc22a514992cd67544e313d29223a30e9ead20b32b2a38aca6a1891d25c4ac93a28e564af4f5152820acb2a29459cd128257839e5ed59434a493aa286554723a444a08b486549a8a538c41a221a28ab160d1454889413ac0996548e959146294d144d510a28a89452264a88714a2a22a2504a48c22b2474a29495fc45452a7a4c856489a2a504a49453a4b3044cb359c538899772825150720c5b4a09491512cea28a297f17f2cc749674f4cb4256f)
(br 217
(br 37
(k 8 12 0x2a4cb041cb395e658b990615215e838b197f3ac474a6ad2212a2827509544d515f3a4b31adbf0b98b9932418b38b395265829ab495157cb1841d5f1075cc212564b5152b390635b5609bad25458707eaae59ca2969173274c38c3967544992ae5149d1af544b390a54821ac3a9e59caf20c20c61c6895e2a2529962922b28a9450d51d2a882a487191284187322849aa4aad2019969591595875445cd1528a4c966a38b18509631872fe8698b2ce2c662c4357f2ce4c95e2720914e4a29962d230a9c90d28a42830ea8939594b38c287ea1ab19325282a2af96710d58c992cce3)
(k 9 15 0xb396338c58cb38b38d638c59ca8a8e29cb306549cace28ad593a29219559d45272cc868ac61768d8a48594595610d1565675142ec594acb7e9ca12b98634594b6a12b18635630a146c14ab3a12a284242ed1b595390226e1b0a65420dab59cb18c4947236bdaa2a08b384248d9631ac59afe1062cc20c598d613959cbf976df8b18bdaa2d58a885dcbf98b46d3938d5f0438a52cc4181428496320c2e657cb390e598d616315f27c6b058d092d4a68a920c65b5605b294688b303894aa084296a718718cb1412124f8a794116a4185ecb9b2a504254354a5424b351c152689410a494228a59ca513e848418a696562415f5dcab9965349f53cbb08494a41c7e8a693753ca75a453ca68a6935212b194907914d2c2524bb07714ea3aae2ae524a6a7211d6242cc579323b8a70d2bb26c4c4b560e316c398bb166bfaca5341524c8624a69612a4584d79072151d074a9e14e59c99454455096555105fd15544a69390cc9594545a9396d40ee5fcb30a11665da36af82c6438d605151b664b19155dc4e4a4b0e0e62bc61ca72c6bf9c60a39aa4e86a85d1fa4a8a713921214546c849da22a29c54547624992cd3701aa5da12b18bb98b16d284b3a8a2be0a717646c7759539044d67614624a391b5ecb6889b0ea8a821c632c0d66a8cb3443c84094e0418b351c8702ec8553c812a40bd214e302a9471fa578a920c079424d52cc950b50b5342c388682045b10642a9e115564a494508132d092820e31062cdc31ab30e5fd1303590e2f6418a73f54728430e6586bd4f2bed286acc3a9e544a0a9a4dc9f5a41b))
(k 9 13 0x2cd475ec185545ab2f6b383fac60599ab28eb399f5ec084b4abda8e0ac94d0e951dbf5ecb370c14d59cbfb561c6c5b5eb4835859dab3165eca30cfaf658cb34dc1371adbf18b38c6bc9bb560598a51adbf0c6a721694e4a8b167185a4a096a295ab6d431658daf46d5f03169b98758c5a49c9510e94255f06b0b195e658af97320c7f6fc152c38c39af084a26ab9455cd4704e54f61c61ccf95157c264544b491b5fc2a24e58753d8b11113730e1fa5149a932578565132d42d23c85995f15e9c8614a2a6e504c387e945644992956338c1472bec384c58726ebfaa20fe53c53573035a6e5355f5a432caf9731732be2a4831372bd636ac28abb8295095bc5bc5d85284e4e3176bbb5eb1829ed7aee5fd6f14e2caa78b79c629d4f6d429e8da9ac586ac4706894f68488b5eb19772fe5bd992a22ee5fc10e59ade848444e310629d6350d6914505d9d218ac2ade0a78fe29cbb5fc2a25bca168c3125985397614e0a55fcbb9662825150d6d5630b78d607914ab796629c29c272528a12ee10a538fe5db169b820c5d8a71452ae65a122265bdeb2c60fd58c4385bca2a0e29c830a08a1664548a12147eac629c849763f821cbbad2356a296350d730bf9661cc58ca89091ac3b4a0865a12b78a095129a4f97f1ac58c5056f0a9544a690632dab09c9696641667e93916ab1852aa20a094d58cb346ce31412121516acb194d5fc2d2534a8b1658d4f2ed5f0cdcb)))))
(br 67
(br 193
(k 9 18 0x1dd6b0a78ee1acb791f61c5b09a9455842d2888b6a12a48345392d2a6ae60c3966d791f29e27265a962ee2de292bb8a494f2ca544772ec61c4d48895e59a6e1472825241492cd9f5142cd6f5cc2d6b496f2e651c2a2a784f4b19494248a8a39af1423a5512d23bb0e2d8704a49692cc658b09652c65a5af04c8fd2d259a3e53d4b03b4a78a7b42145425492ec77076a8a61c4f4a2951424b18592cc2844c8b338d377ac2d651cbb85456b2ee27d6929e534a49512142c65449d14929a214a91ac5089914729253ce309d1426589f61c5b0a496167cd58a49451a2504a6ad228a1352ca888b2a12a488da9a9cae62d22c25b5111962ca5b4b352c1523e8b29692363b46b0e6152264b98594b394d61caf2cd376cc2d2d5851d6961c2e6544b1b0e084b5ea097316315163451851a8e292b9b0e3b8b185848128e4c4508e921ac3a9e2d82363e9110b52859d11d0f22a2889662823b50d02744e4b48f22586894119c2f1112d235b5e356434594b69514454f52c282524492125442d4a894162c504525093365344c94221258ca88b1aee5985953921228e8a9351f45142ca5a5ab11b13a58d77504a6a1a9b93616b1ac424a882146b15e2d4434a51692c6544b59762cdc72ee14129a358524a08d6bb83b49b10c5a4a89152cd871dc0a929a748ee29a1092047d1392a2534e921a4d874996a78b48a594d2d2b694929e2825345a49c9492cc4e49a996e3a3e0d61d24549ca9e1512ec529091151f44f4a694229a8693622a5a4b191b38c282b19512cd370c4b0e46c505690ca870daf5ac3b5116255159d5f)
(br 181
(k 9 13 0x6bcb38d659858ca88a09492a2c39668f8b384b1af0a113a2a48dace358cb38c5a4b18e32ce54427ab19152a24e89f2ec0ab9594e4b4a3e598a30a4b0e5dc6fcc99772be27ab3a72326a2976b986bcb78b19392d21516bd5747cb3035a3e5d8718a89992de8f8bb32c1c36bd5159c28a358b38a49772ae34255caface598cb2ec5dc332a4aae515470ab9692cd1f5cc3305282495202a452b22a8949286c3a3e0852ca4d541124a914a28cbb8ee5d85a45251f29427c5e8a494a0a8b0eca8772864e976658b60c3aa2d78a895730e5dcbb0c38eeb78a089aae62825258747c185425412e61455cc55c47d5161cf50b2a8213d14f4c5475a4b18a78c3b5259c61d415445bc4faaec8bd60ab951644524a88a8aa2525876bc515671adbf088899544a485158d2a2a087e87d0a132d6938c2e6b696514151435ec3aa231216a9898521a149594a2aeeb4a8e1873546449915910955cb1b82099544ac9496551f6cc544cf8a11464c4bb94f5a4b3a8e5bc14961d951152cab4a3ea18d7831a4c9522ce579c613922a4e976086b785049a82d56d4e5c114908ab86a8b2a30a2a28a91d5a51f57c83)
(br 205
(k 8 13 0x5c4a484d4a3ac28a9392a211f5148e93d13515e33227a8daae524a28295455a5950b4a7a4e41fab89612729ab0e5a82cd3d054589584b4951654c3a8e8a91d14514a167515594342bc624b79872e659a3e6882965bd450a3906b495e0b69fa564564a55149d0599a22d213a6594a8f8b48294a3acea8a2626e47c2d2bba8e8da820af97753428d6d46c2948f879236a28548b3a36a89da0b99712bed79772ce1672e65dcb31369b8fe1062c2544ac89b4dd6f1730b79962d8b78a89692de5ccacb5a1735149c8f241a3e2ee2a29b8ab8b99875a4b796d2ee0c49d23556959c8314609e94555d7326e5b49b51d09)
(br 217
(k 9 14 0x59a6e58c544b38c5a960b56348d9092c6afada15159c59ca394f4dc2cea8abe52d8515f26e1da51c770af91b29e9c963296888504295454dca5b56bb81d23596a0b1a12c49852ca634888a2b2a8db7e5985148aa8e658598a094929a515af1572128f8a293959cbb5cc1d25488d98910a32ca50cb106a784c4a28f21bf28e59a365a85281ac852a4d11453121961495ccd529427c5096706b1732be5d9aa15f2eccb5641d2418b99672cd47425691370aface6894109f53c0d629a59a6e1c326e53d9316529a5058b5a58915f3121c359d8b326b6857d632960d62d2a58dba9ec586bc9ba9e51d9316935e0d638c59a6e2a2afacec28c68a0ad23566346acb1b6a46d5f0b19c6326a385146b136d5a6e08890d26c41b56282a3a96bb817a2a54f59459484a9229e2642a4848995451529a2c60a8b2aa79762ca8f9ab4d41652ce9cb82654d59513b42bc2c259cb28d60ee594bb2d4768c6932888535570fd29eb68a88a69512a45a88497a2cd6505b18920c4d89896a2a28494129ab4a8ec383629614a4255f15f2961372cedf84d88353d6962c52c62d6913759d890a390616320d6918b2c659d3729626e69cb3abec284556919319a38cb3aca2920a938c66967595c10c294d59c22a4c4a4b2a5356915414a8f855ca890652d652c6d3852caf8d62ca5b51f15f0a553ce3635871091a21bf1ac1676acc3ad2514aba8e5a851c8f945264a90594a2b5e5a5bf1572d2a383b8c5a6ed582d2a39a22ae89952212212509450d12126694a4d82bd470fe658b48a2a1215742455cb493761d470a113922a5149947cb35cc4b)
(k 9 15 0xb39930a0ac62ce424888b4951212acabe1a357cb3b222ae51cb3b26b885a4b3b5e3561ab58ca397164cb3a6e52c68d5f61409b0d6d7a960b494a564564b49656ac7f4dcb386ad370af09b29459b6a22230a76a36afb1634226ab194d28a28aa39361963fb5e47c51c1dd73053c9b51c71b0e2d8ab947055d73051b0e5cca951c9b20c6bc8f8af1850d3b5e53c9b58c6249c8a39ab29e4db0ea58624c2ac661cc59730f51422a24246b18530e34261d736ac1095c4b4b0e2d25157351c9b4dc07d1429b8a89690ee2d25453721235b7e61c1694dca7b12634c3b560ee4dce30a5142132598771962b24d4768769351e47e9068fabe2ee0b34dd6f0c5a9e5d8ab94b2e68f82e2d1ade3824d488ac628e58c5d91f5cdeb038d8b5a4bb884837e51daf3a4b3132b98358b31772e6d789916f2e62651f29ea584245d8d60d67186896f1632e6a08b1a125dcb34dc7f058cbbad2d796f14723e5bd7306357738cb78b4a3ea5a860d11ac2a4a78d1132718688b78ac96947cb520c1322d4ed2cc47ca797611f1c6528504d591b2c64196a2c64e4a8852959504b78ed2cc5047694f2edb50ac9351dab195109c9da8da9a236346a8847ca51422ed0932d5f0cdcb)))))
(br 181
(k 8 15 0x15138ca39062ca514a8b5e5185bd094f40bd14a65a121472de29da918b544848e62bca7b8608690a5382f5474245b14f1510bd4749eb2229c1e4a791d35ea88fa28e84b5228a86b4a05949e8925a95e1472d5091c4831770e230a1516a4868716ec5dc4f4a290251da520c54423e418a34245b66d6911313129229cb491519351460c8fa72cc88f95eb9860d392f623e1c62594f2745bc5bd1f09cb5eab94f20ecc89c96f16f1764e88a85da7a38a1213d26ad48a50af29e26ac893a10632cf55455f0419c651cb789c84345b5a4a70bfa8e38cc88b49511511ea71b162582d4848d610716947cb5025a3e28ca3a124195e07138c538d481e46690a538525952d28f85448513228c505af38c831cd87)
(br 193
(k 8 11 0xa761ca288a94553c53ca2a12296544132a894b61c0b6a8945296a78544a4abe4dca2a12d98514b514b2a24e451a9e2964e4a8969504514a88a293d1c49ca1252814e658b60e91693f4b50a3424538d61870a75447914a5a453a122d8a0a961fa29454462a262d286a6e4da8e2be5441469c951504136af8a309b0b628d3713152d4f0549615445a9390b52721512ca5849b0e64ca2ac3a6a26e38c5fcb9a721522655113d16d2ca9c89ba8a16f61c316d2abe4dd51424ed)
(br 205
(k 7 11 0x1452d23c84d8a3ad2a885349c8f226c204730a893962c4549caee4cb0e2d22d25789d13929251488857a7ad1855ca49694f49c8b896d2c24e53561cb50e30bfa3e9c8d29852daa89da28a5a432c41a3e2a289a8229c5b4f4afb4a4dc3884b01c49b196a293d29414aa28a1a7a5b4ed0aca2a2d2a281c44c94250c74a7a408a302c2bf96f2d22d96d26c5a4b696f2ee44c8351d09)
(k 9 18 0x9c8a396552c57cb29714dc55d9515f2965a45ecaf8bda6ed58a385ecbfa6a51c7d5454f08fa7229657d513b429e55c830bd85657f2f64da8e9b8d593957d0914f28a4240f2578848b9a265aab214b29e55c9c96a8882a45aaca5cc5b42d5652e63c9da26e0b495126d370ed136a5afe2a25a416553cb6aa25a5c31693f5870a095e44d7351c0faa88b514f2d23c84d84d90a28c6595229647cb9a7215f4dd09294564a58a29da1d25a8a70a7a9651429eb482b2538ed43452a8a3cb56564a29392d2d29413121455cc1e54b5b4684b7bd650c3b55f0a09392944c82d25147920cb51372e653b6a2e650caf996cc829653a9e57c564a396f5045bcaf8eb17f326a798b3b551032c5187120d6908317632cb78a557c5bcafa6e84866e587694114e1612b2a28a7ad22962965cd45275ab0bd97358455ca2b2a1151daac88aac2889690b98832d45cca096929e53b6a1730f22d96932d990830b48e6106a797f29c57c5b5113b55105457f57c9b8358a514e2ec65ad284828abdac218b52ca2951594089204322e1a8ec395f147212ab945187282564afaf61571471faa8b0e57d6d6545449c9612ca1ab36aa8abe1652be5655128a187544a2a8e0e671a6ebf82eea58b082ec5b16520d4f0e6c394e05d87961c9b95f544ed09baae292564b2a964e4b54440a751c83296065a8e5385d8a74245b0a72222042122d46b0fd0f233a8e38d371572f657c51c3323265fd512146594ea78bb95f14f26e514a490251d0969461c1e4a383ca1a539415356906c2125455f2e64dca78af94b29e2e657ca58535692961da4255161c6b6ac0852a48305954f61caf9968f85b4b9861cb9acad79691af16961d4f20c2d25451309916a7e8848792949b0792d215116ca532d470ab8b496d53c8306b0fa9b8b685a48353cbf8408730d65fd8757ce312db3)))))))))
(br 87
(br 117
(k 8 13 0x30cc78448bd98334462a8e28e1473446f66c1bc29462a122d4564529a2418a3814ab397651c6890611f28e65b36a0883830d99322a38a38d117d4b034484a8e504212505471bd9b2962b8294265355445451121204c9115458711126aa5a2a26a4241472221329ab0ea882355152d155840c354535061aa2888ac947424132a885a828c4ca8e618d152c344acabe8aade0b386f10e5d9471a241868b3620e10e508a09592e2bf8a311a84a8e4d452a96a293a1672deac85e8c305e8b56956951c5641d2acade0bd624c28ad5443a456ad25285984d8ac8a89672e2528d612a12a5c48d51cc50a50a514259c7b15a5d8c79712ee0bb28462d675645c4bd9770b8af6caa8e61a8a05f5149e83444cadea88c499508d1a230d451953123443128497a11a61aa2a38265710995453545537030ea39a2a88b52d21872ce4dd4f1392d421c9b9a28a88a85e9472cea78b489ea2a0af90ebb9674e4d1444e3)
(br 113
(br 85
(k 7 12 0x4392221587544a285aad2b5935061ca3544a282d54f5a5470535693123084889d0cd1854116726405a57751d653f42ce1fa2654766422454ad2a29a28685a81a2b3b0e16a3b82d250c4b1466890eb58bb81a444a8a6894f5dd691510952642256916b29e9cb0e1a253d371bc4dd354545244c5691354e410a2755118726e8a8b3a723789c9152642d2668fd22a15959d3934511)
(br 55
(k 8 13 0x58c177344992c6177245595140eeb58b5a7266c7e853c59a8a5454746c22a21ad994d5948691529a31aee36614d6cd7759c5dc145695773664c56b51ca696d63d83685452b2504a7ace11d2862ccb50913062d4bd11128628a868b33454770c454a68a517a1665a85994317a17a53ad614746d410a194d5dc145654a0aee2cd6710d51cd166d6903f5511415a4b308ab1660cb5a7e2725a416ab49151414e59b0d129e505835dd5f0af9634e40591125294f2ec272b69a27e832d510b31a27eaca1aa13f28c5e83c9760f95342545e8d52cab48b3a7e48aa28e8112b48594b49a22ed412627ea1a0a893d1ac989320fd5440da65932c4850d310d10d119644aa214e1966847931e9ead209914ea89693421692daaf87eaa2b5a728ab0e1715149c9491450d5999272bb96367459a8253c0c6a28b33441765394f059d654e4b49a288858d51066cd998332ab39a2a294f45537)
(k 9 14 0x15f1dc5147ea8e145272bb947086a8a08aa62c395f1dccb26e4c807120d69296a391526e5a8122888d520c518a593132c568a310ab494b1114dc16b5a4851465e84197613922a2c94b32ca70fd30e042a3aa89150b3a72af94518352ccb26416514a5199a0a5932564cb176a28a90bb3f4336cb85ad970c1b2ea5859a6e5280b3514b788ecd85dcb34dc1455a4b2b2ea5a8e8da8218718751d5128a1fa282565691472ce33228e2956966c30665cbba8ea5a8a86808912cb4883545872be8a89e9150a595f30e59d651874f4b6a72889a24384394d0888bd29d6b087344354122aca8a46d41042aa21675843455114e8a82d5690fd0851a22f569435470438996345ea22c38344c68a75442a253d114e451c4382f51105299a7e94e2b20b3a22438d628a869a214e2941e58f15929e3896ab4865832ca92b2b485297710d142a3a36a09062823346883444d5415dc11b2949a8b4a22bba9e11b5044c8889a2cb90e2d426a658ad0b489153cc3a22538664cea8a33a2d286a8261d4752c05094abba82344a79150d12b253d114dc63)))
(br 97
(br 163
(br 165
(k 7 12 0x1655649891d2da132262245c32f6a88b2961262544aca2a2ca2c2448e9066a826fd595140be2cd450224b0b322ee63d9d515415a4514b28515592cacb96d15128a688505650b2ad28e8ac91a21c3c9a532e66468ad22b228c43b42a28920438a75056516d2b28a83156147409d1fc2b48d17c14eb49592854518d09)
(br 155
(k 7 14 0xb2816a9ea124556f1650991468a94d5442a2565110d2a129e94d21a34232aa88d529e5dd155a411a568b993a29e0c6ec99d654cb8b10cc98518d4129a53d690bb9952fe84ab250821a44b321952e2665731612e25a4cc912749593343325a4c28ac9691d2caa1a1aa16123468b322d25c4b0b4a0c7ad2469a12b2ce8d99b71bb36e2fb2a84ace1952e26742d2c197b2fe59d9930a1e4594ac97165dbb19927459cd154545)
(k 9 14 0xb296d5bd0916d2caa88748a89610deb226640be2cd7b31eceace848bdab2a28112a884aace8385f0b69222cc4388a93d6d410ed09716441348d4248eace534d50c7844b122f8b346c29c2242258f29a2f8468952cd0d5a42de8483a44caca4d47eaa21120e2224b5b322eeac82f84aaa284a8a37607f5fc28abf843b2e469777cc19911a38afee18c885156b29a3f48d0d15dc29a488314a28e21dc8d18c0760712245f70d9760c112234a68be32c3384882245f0ce46a0e0a6aee4a8388ac99a5347e91a224775ed692ac2cc4544f5095bc29ab4863ca6ad25ec7eaa20c50b31d45086b29ab488e9650912d22651529aa8b860265152125a46b1463b835afeb79aa1091fab784483f5952ca614254cd50498846a9ab4a1a1091fab780c6dd94d1dc254448beb481ac8910e1463f477544ab61c1bd34a2ca5ab86141594acaf61322d4ac8434598e9584acb868a8fd5bc5048e8fd22a534314d28e92ce18f0e2318b39a23f56f29a3540fe4544748a8c6e18c79a565d992ac654b29a522a33463cd28b365c6894d0953f50d5a420e84817c9d2da345991f71091c4a08d11fad5868af62d2564c898f2e283999166b38b695914d274a109d0f22244342d2309aa1124e92a2fb86068b2ab482d258595344b6a1237e63d595bc4244e82356926256429a2755914d5a45f6fc5a45a54d28409d18d070be0ad21c5194d1dccd07c424ac884af632a34423e4345f14284b4a0d163c08917dbf5ec2fe63ccba0e1971c4a68bee1ad232e68c0fe1592da388eecb9a373c0ce2242247113a2f8b398f41dc3664ab51573)))
(br 136
(k 8 13 0x15141cb394f021c4a8895449ca0e272b39561561972da43ade18b6a539053ac611229d690ab3169ca9e11208707911237a6a5b4112488994549d04e96341c6f2443b82de239671ac8707489d0923f443176469aa122254438438b21cc3b82249d10e1dc5d91a55aa2c385986b21a06b06b5bd8729e16f32d9721c0489595bd152c24e90d29d4b06a5652ce9c8b29352c22e2584b4a9e8a82c6c29953125649504a8ad132368628469aa1949115914666aca2ca5a42d231ade2ca5a4c1a9e58d15091062d6f3062ec53922c384c8792753554537)
(br 154
(k 7 13 0x4cb0eb88c38a75042964c883853a96df9370ab159504cab562b2524cca0e11f0f22455965d7317752c9b942a28ac95f0282b9aee61c773541dc4885f1425582da65ca1282b9a8a9c89c93728a52c2b2b185393752c585391d42c6296b695f4e43627489b94b1372daa2b32b88a28cf9ab4e4b195f296ac9428a809135455abe52c53b2e021ca68ee6a8ab2441e4b78d51567e8a361c5bc13a488fd18b32ab7b0e8381664e932122514e94dd51)
(br 172
(k 8 15 0x492344a99a3329c8d559418d2e6c5a725a54d16f2d25fc316ca821d8b504ab062d9721c5383c84919719970ca119a8382646ab2a36673ccb9ab505675cc37e5a59752d4514b0bd96941cbb9560ab504524665392d2b994b35465c316b9a0e09509d07147d7341c5f0bb9735245acbbb0a32eb99772d6cc8b996b615cf1965085bd070872ac9baa21850d55a42de6ad9d5cc6f18b18b68462d6f4dd675142de55855b2e57c28ab996909d57d6716709cae6cf9690e91326256f4dd3d42428a354558658b352c52ca72becb8162224ab5acb181aa4e44e94213a66a8ab9a0e0ab66452d452de1452967499a18b5cca78c5a96d4aee8a81695954133417752c9b8920a691a5082de46a82534caace4885dd4b26e66a8a0cd13aca96531a0ea167176489aab483356552c29c11abb937284386378d0a6eb3a8a848b994f2be32e29d4b4550d)
(k 9 14 0xa314e1492a2359aa1aa2ee41d455cc20e59d4508fa7222a3d55161c5147a847c7712259c509aa2ee61c8f9072a259d655042a2c38376a494f594a2aee095112a888fa9232ea2a0eb49561512926a8544d547c515730a894947c1dd6714908f98361d511730d6a2a0e558962a21612de2123f48a8913558716712c770ab2de07b1dc598ab65cb390eaf82ca515692e6bb884854509505672be292316a891f1452a21515bc38a3e558595090b69aa595512c6515412e6838b096f0890fd1464e83a48912a244ab10e2cc4ea123a41fa8a91a3d4d55442a2b2831ab2aa28fa820fd5a49c86a89d1fa29c7aaa2a4b0e035b0e53c2cd6721c30a2e6a29152745a47e83f54129ac3a1a538b98a8884a8ab78248ab03a4d5245870b796770c2ca4e5bf5cd4529a06a92ab29455046b0c51452825349d29d071452a221228a5451529c17b5153d0a7544bb14d29e544282a298759c594b4af6c181d28aaa22e2584a88b39515a430a584ceace545095156f4dd8f0a109d4244e54f012a86ad246cfd11b13a9ca9a09b8da2de112b29371244ea1214227446c9bb529ca921421fa2256703892a24444a0e02da3cb166cdb10871668494f59c23eb3a0ee184a88d05c48d17b2de2559509111a254d542567053ad22eca14dd456846f)))))
(br 83
(k 8 13 0x750a3a8a4245649aa1a438514428654b5a8aa390eb4828c790b48f28687304d49118c59c59ac228e5349aa1a43b0e15a50c598c50870a53868f94131e5bc52ace1f214ab38e610a294570504a795a4c56770d690d1063cd9ad60e615d9559c50a2a16721d095cd451592122a4584a6829545189424688a959c14d6547910ea3ad21614248ab0e868de0a38fe8a8314a3b3a50d6108494a51c1ec5299a1092942e684ab251ca15140d15a5832122b25a461cb49412dea390918c5147b4354b)
(br 163
(k 8 12 0x9d664ab16773c1aa8e9152dec382da595992c2a884388d9992ac22ac396b0514a55ecb595637ad2a78b28b2852a1ac78b3043565664cd05494b30eb293554430ab48b6b3a2c206f215693a45984e96f27e16d1062745f06f59ca51ab1bd2d2b99bb33ab485ddb3594b6a961d22ce4c956cba1a13a10e30aac8c298319f356bdad2528318871952d221cab17b52d9747d4550428c52d7b2a20529528693d5a45445a53d4543325659b0d1b3255808310a668872cecca1ab98335991f2a581bc5dcc190e8f852a1a2cd69514d1)
(k 9 17 0xcc96f514a8a8231228ab99a20a296f5cc7b42408910a518a7a8a5594a04c956a78b49a28884c551272055af66cd6930ea784e44291528a28ab99322365148934446c4f439ec796f195146c18e197b6cd455cd091451454342de2dea2ae684a82378156b4a9e292564a28a49452b2b98acabe8485cc6315f15c1d2b2a124d42d2529354354104e4a2a2ab989c837ad2a784c8a298929541056ad215a0a51ed6920c6943dabe0f628a528515a51663789c8d996b515595cd0959c22a6a8ab09c8de2ad6706f1567493116950429e5451526421a5285049c96f2a26a8ab5ad0961c770514a49a21695649a96b504282379594256f0689560de4d59b2d63f82d286a822be515091dc46ca58ab53c076b48b79450a0ab250cb5ad2cd8ac8a526aafa3e0a51aa434624ab3441bc1a2d5a8a2cc9f8a51bc6255966d0902decaa8a4745ad151654e4d116105dad6294b7a8a1ab31e5bd451694f49cab284ae628a0b9b66a2a1a3065bcc78514ad2de6259b16913f4345bd455cd095042e6c685d9832722d6a89696244249c8b5aa214ab490aaface13928cb484346f2224d44545ac52a123b9675bc20c16718c6f1692de419aa28259d0d2ec5bc8693516b26a2d64d4ab1355bc91052956b4a3ec388d94b15651450c5594a0d5236a897311b4e4a294b2645149a8284b38ceae6a2a1a2d20f952d4546d4111114a22a2756f11d2d2454d50a5a3ea2856545434d11451aa5bc12228d6521a0a11565cd692d653cb3a8a5285a59b15f67ca582ad0d6242da4f5690a1515735650965c87058d5129ac394514d28a16b5149c94d5ccd105ad451fc5656f42432ea28d514a5bd4113928a1560b9ab23f96f14aa2a121592d6a28a5504a103fac22b2b784e8a5514c509d11526ab782b5511492b2545093542b45a4d10ad5054547d07))))))
(br 131
(br 117
(k 7 9 0xa893d26a26a4383d84d4ad21c9d05890e13a4f9351fdaf2ce548fa21262ac20a34245489f0ac94234484a960a102759b21d672b5415145bcb18a2884adeb482b45a9095244d5412756f1392a2b0abe1593462a228d8b5bca3a6e05a89d5855f27cc3)
(br 97
(k 9 15 0x5444dca89735bc2deb98b496f2a29b819c84b2e55a8e282564a68fd0558d62855f26e3384f54426aaf8cfae64dd3919f0ce2e65acb194259c13d1f514514a482b26258b4f55f0509454247ea822a2564a494514562c26a6646312a50a6eb793a2a2424564a494d2c61692e2525ab147665455cc274b18ac93d5bd5f14d2ca27ab18146a8a2ab78b1a8a9b99a2d65cc51c5249b84888114259c6b425691692be5cd3918b1735149b94158c5a4b194528252447c3a5bf19a27a504a29422e6b3a12b796a28e57c564534146559374259f1471590ab51ca699a33ad216127450819d7326e66a8a0f25141aca30b09592bed482b29a94d5ccafb163148f93a9c85589d2d603665ad9d316c18d63148f93aaf828d7b4dd5114929a29a6689b9492d48a8518b094d275391372d62be18a47d6b27451aa2c393e2e62e650545084ae62a2c390227228a284a8a2a0ac9712c25458f514514a8a2a84a6e0a294d1e44d451559292b7ae60b196f2447e8a35445454929a146b0b0e2de28a2b2b7ae629a5458717330e3985ac5cc49204228228862f862d730ec5083f1ac672ac3126549aaa2524a689a9152445bc222c59612b2a894633a272534a11612b262a8a9b93a021d991e4b1a8a159212b981f4628ce28e84ad255828e8aaa25649e8a3a8a53537334a7)
(k 8 13 0x8526468915544285092de558a090930e0a89563f8a71f429a3998ab085cc7f1095dc2d23894d1092de438a72840fe29d093154509aa2a2da9a959454a68b789a94d204a3aa2558424a295628a2b42ac8121c5394226a454a285157727c514514ad16b2de5590e28a13517c4395653a3e1392a2514a095627222a535732be2a228a849392b428a689412ac8759c2d6558a893e16126a5154b29cc52742ac27e544ab0a295a13a5590e6885445954927a55a120a15444549eade1560f921262b3ab08544ab09d18a58d73296a294e6685ad0908a935584518fa47c5249c9411394d44d428ea89354556f14714d26a296545151f5610d117342447c50a82a28fe11558416929ab996329627e37a8a508504a59635151f29ca9)))
(br 83
(br 113
(k 8 14 0xf2518c799a0bb17a5185d9220a8a8ea499ac3827e658b528c1bc438ab102c383eaca42850a8a13f2041e56b2d4bb1310670895443c8c38ab30a9fa8e66ad22820a33441566883c96332d990c59461964ca82a281636254d05498958d412ec669fa0bd1a132ca9020ca95945285dc83156a29761fa5844287e94a2ac28c42a8e66ad28685e86593a2a258c58d3901653f44e94a215495442c6524b694a0590f252aca9cb0e1390a89127e94a1854e43c8a187d544855a4bb14b0614ca93e2ca2b55161ca5a921952ca125491871a44c48e8f2b499a888ca841a9e2b21312c267c83156a7837a8acc8434bb0de19a55ac617a2ae5d8cd152a8832d4f18f22268a9615218c5589902190e20c55ad619a2f46cc21c8313e2a2559762651104297a0439067e8852ec4c90216a1635a44e4d09fa26254421cb1a72429763660892f450ad21396849132c4c8dec38163514a7976d08994dd15)
(br 97
(br 102
(k 7 12 0x22a1564dc1452256f435691414240a48ce544ab5a56b1450c58c552d0d26e2965cc1a2a59464dd6129aac82747f0eaa5a1a4dc42413a2554b4349bac2534274868a49692accb1fa0a49568f95aa385a415646aca26e274a31372d2274c556412a2acb2b0e26ea889d52511)
(k 9 16 0x21210e8a81e51d2a2505450fd14b0f2099316a5aa28a830eb3a124556109923a2a24745cc62d4b4258f5148113926a28a4e4688b29692c23c83458b1423155145434262c950c28cb9023458f5142a22058f455094dc22aa593709961c28e5056914761c584132614b8a8a56430a2a91528ab0b1e14560cc399721d4b06845d132a28a2ab29ba128685246f09aa722ae0d10f2ceab24c8fd51415ac58994e51f015ac592a9e8b88654a325428cd1292a2a1218f2e2585450d6ade18b4e59f13928e272cbaf65155908489970c4d4c5b5213109562c628d128c7e8deaba2ab9862d392ae2da18a4d55144486828c6f0c5a7a4a8c54242644d46898b55c4445449c93526491454264524a0ade0b8a92535a9088aa24d4a69565058b163434fd61c132525450a29027e81022f8a15150926a146146564b08c51fa2a2514b8959265470a3132408a28265995bc5643f57162d354540a35c4992c213258406328ca15654504ca8a142aca1229a7ea1a07eae25b53509aae2564b08564c5316b6a2a88a96062c631244cab20518624ad62c954f40c5584b88b09715645843cb2a518869491024ca8a848b09892724d45442c25c5a94d4544b09024ca2a04ca6a3155113909918b1e551455114dc9d0ad1150ad5148114523e08128d1513513945511274040b16474568c5514545575a445418b4e5350a30ab946b0a2a4e809d63d0928c8e94918aa2ae60c55448491504458b4d43f51527428c7ea1ac38de1691228a89d1491352748495a08d142b489a945524fd2ac2c62aec5a2a26a0892750d05ed672a258467d59515090a12e6314a88a79512aec5a2a518ad4dcbb))
(k 9 14 0xc39114d40e64ca2a424212a48b4a2a28e8e99a135544b4861cb4aa2163594cd444594166a4a7a848b495912227a564265350c54449d4556f04256523a2747526a19530e2649f8e62ad1505451d3349c89d0b4a8e5441cc55b0e8a84ea1262834220462aca84ae64ea7a53ca38ab1731564c8c298a8a8398b98ab58c0e6c38ab5442ca40a128eace29a30e55d1d0155514744e9090b58e60994d49c94b275151f44744e9090a894b1cca38ab454b30cd0f24e44e84c939454275093159d0c3911544b4818ca32d28493502f4a31523984f4d11524d49d4554358416f2749919b2c62ad69062949274b1a9631e52cb58ab0cab362ad510438548deb98b4b1e2ad3f4742a23459b15658c27e2ac4e89f8ab13aa393504c93aacb2a1323156b5cc53d4b454156c78ed13a2e6274ab94a081564c2969282294282b68a50a35a42749cab2b99422822ad5116902b4870de5189d66c1523b45289d2643b4c7a3ab9ace84a8a09d5bc2ce4e8b7945424992c63066ccab83153f09f95728d0966c55ad201e466aca54ad22ae5a42d25489d51c2ae54a6a8a82954142587084b0618c264a28558814249d0ac8a5424cd14530a20428a31a8e4d4a952d0d)))
(k 8 12 0x16d434a28c3969212bb94f1870c393abb82ad7b28aa7a8e0d557cc3830ea8ae25bc454a2b2a2349d0558fa10d1562b569424cd21c23419a3f8965a413a558a596913aa896961c4f2ae1512ac7f0a296a1ba8e0a29324e49d055d9957cc394b1e45144e879176468a28659451094345599a1020be38976b490e0e90f2508a8861c84abe2be5ad51244d50b7957354b48aba8a2acb503c8a4ade55ca295129a748a295a668ee618a88439860544c35a4a590e19630ca8909176ab8a88a8ad21862ec7761c3b4ca93518614165430c8d21c3b93ab7830d471760cd5dc61861a8eb4830ca10c33354b514eb))))))))
(vacT 110))))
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
(up
(br 118
(br 168
(br 100
(k 9 17 0x599c206b4569d6ba9251f47098153c2de5ad352ca98810221cad12a265750b7a6229c59a6a848a78d2991306a79615d4b28264a71752b59d0a75e47d0eb18621d670b5a6a595310c0b4e494b34740c36dcc3b16306a7833470a9e21c212348e114d30c62cc1a9e23ace185306b698123a10e1c209910e2ba3ab785ac731363850b14ec596614d306c28b5a6a18b335654c4a305f89b5bc4d4e10c5aca0fa2ca669894943126a58b4d433470b0ab18b284d84d9669aa1218b126238d384da4a5984b8930e12ea41ace8e8538b3859461acec5a1213659c70a3a1895bcb396b0a6b1630d654c4a303ccafb665ad7515f2de5ad3516b167534b2a620ceb0e625c736619d2ce594fd2d64c857cb5a6a70a3a3bbae07d2b4748609750c10ad4d415ac5a4a3e8c09d24d8b385499a2b48497e15f0d55b4c098618235456856abe2651d0d526a8496610e25c2fc0b3b165d4934745acc2981424b326416f1f56530a19a929521365acb38df8fe0992be8493142c59c9888497eb795a25860c49a3a4c45384c4b3264494a902ce60c79326b6aead68bab02d38758c310e29dc316d2ca7e96b181262b795a3b866861861ace238b396f11d212c59660cd594c2a6251b8202eaa7931274bb1466e81f4c0a9e0fa848ba8874749895a07d2a45185e8a36b41f4bb0a9146384d10e109f176989d216323a4c44fade1d627c7f2b48303987f3ac8e88e9095e4668e914d16f29eb2a625f8398619633163e8614a69c2bc81cc61ade181312615352cab1a6253b560bc9892d6ba8955048e8262748a33342645186a58b2cee09fab2859cbc8e917a2b418b2f6ccaca5d4b68fa7e82da59967204cd058d896145e93a928b296b3121322744b93115a12a12e2b4791dc538fa2cc136b185689b53ce94d4b9)
(br 110
(k 9 14 0x175504a903a9893143e95f5244c82d662c7d524594e916714e5d4a4ada04996629d390b315a74ac6618418a509916d5d44e44c8fe14a54ace2922a44c8fa152264c53ac614ca84e8629466556d016b28c4cb164ab4a18b625854f40831464395216b26431651952408c34d4e10c515a32a314d5062ca51322a4b3176295832d6282528a9205cb1320a526cd994f51c7d07914e15a294811520a3204bd132b383c8a913217aa398aba84c8c597a09b18b28cbd2beeb81523e90262429d476ac30d955950903c8314811c242862982a482945995a04a8913547d26c3122949131470a12312204568428a38851823e8294b5b3616b214568c159cb321c087102ca90a7095210628e3e852ace0ad59c2ce53ccaa8e3e90e3141365f8b394ab18498a70835aca384d8a9344b32651d16d07902144e932a694a04ca3a4298d13ab5810e42a7a2944eade0c590a2b5495b5950bea7a18b6542945d91d27ac485db06b38664990a54f56f2dad2860c4c84eb2a1d2c8ad60e962c12274b22b7a6a0bd0f2265b90dbac653d830e085fb56db98714e14e6356b074b0ea782b474b8229c42cc19461d2424c48c48a52159559d8b0214bd3a431236862474b1658c852656f59531)
(br 120
(k 8 13 0x24a059c8713247a4a5f4b9023cca94aa693d052ac6132534b0af60c390e418528b924d6704c8b96242e452b2ab7a4a75830259d954954f0b1b122a44c99d021c992545489b65426423cb39520a326ca56951d0eb29ebaa921364081d53109b07553d792e42e48e93130426c5c98a2ea1614d4928da07f1f49895a26a6090e2722ea5c859ca79852f23a85d4b91029aa125e84285e8ad21c3045e85da6a75826cad1753051d065451a6a5ea12098a6ac28bc90b2ceba9724c996056a724794f05293617613662ca391e59c11e52ac60a51464daf22b4994741364c8c50c528c2546294a1021022544b89930a11e52aea56a126a831653cc093e23aa39850954c4b90a5053c7d11e315cb28e30d75424cd)
(br 60
(br 190
(k 8 11 0x8e8b288f18a2a98b2e47590918ae0853cbb28c4250b07d11e5d411e3a5a7175654750e903e9aa3a49b10b2ea1c48f57c14eb186d2be5d54d30c654474619aa0cd62c590ad14d13233495056a1229a619aa4784c85ca7213628cd15e4b6949474c50c3172314334d53a5e10669091d24387498118532a5d48729a618ce97918a5b4eb1930715a361d6d53d470c519529ae88524ad2642e43a8a48db94942c4c89b2943ccca94d136264c532c3f47494d33531)
(br 160
(k 7 9 0x6bcb1b22614e92ce2dabc8d3af29e8b96456329e09724c708bc90e41bc61d259cbc96b0e11720b94d5790e95956307499d595096dc0c1b72b7866b8240985152d3ada2f22f2614548c9aced3a9eba8eb2a4538b914a1a23545290925c3541526ac8f334810870d5424758a52b45bc2c6d389a9c215aa691e1c2594a730d8b)
(k 9 15 0x4d44d51d0b2ade988ca9652da24a668c09852da7095215f316618c09952de09b62d65062d652b4994c4274549c2748548ad0ad62cb6852862cc295a9a86a498b1615ab6b2a26a614615752cad58962d64742b459db312aba8355955b45b5651dc59cb58b396b1c2c594684858cd393161c59c708eb262c1833ab1a7a5b4bab020731d63845186dcd3898926b195f26d831092623850b0619c253b169c8989631c21cb28e4c58130a41828d652d63964c56f77c61cb396f29c262e7b56ca8988e160d8b0ceaca4f4c2abe22221492a3a0e099d316b29353ac7093d26212527a4789293d1f498a3a4cb322da2420bab4ef18c5316b698124aca8c58c50c30c54246aceb1952da889815d492b5a18b0a566431626db3314d51c28e858c3ad6f2b47482b51d0a3424d503e95270a6abc89294d26a3a48485b48e94d5e43550910913a7482ca5d49b29a4a9851a22a6011a4262bc8569752e429a4a9252ca68847452af26a8a920449466424a68b2a2f26a4c5a9a15a9a9d61ed33ab282de6ab4a2743559d4d50916527a32a59cb29855341d25e4ad4d53119513634a674ca9673551d264294262a6b0a0a69316a45bdc32542f29894aca820461abe3165e474931186b796b4d4e1644594929751751794d49888489a9654c56f2b415a51ceb13529a5b5313045d4bc93129e654c512509290e2ca32a9293275867423c8729ab292530c23cbc82ce62ca9136b290e3144985e5a5025c62b1651aca19d1547eb2a4ca3a6882554904393126c23c3e93127cb909508f2ce11e40a4a32a5d4b698a5499a05c8bc9461522e53d2559516d31401bca7204855e45189e95214629cbc9729a9c205d48f2b42eaaf8b6a9a4d9860b1b2a59cba93230c5684b8c30a79e65d4ad5e51d0154ba9320ee4d8c32ec0fa4c86192a5b425cc528c0955e4c88af983765751a52ea9a96d2b509355b9)))
(br 95
(k 9 18 0x8f2f2314a514f354264ba94d0cd3142125e4a493a264629aa408294d52b427a614a694a314bab121722de5ac6694a3153117901c4cd09d355092043ac4d8c12622b429426c51877424d5264424428ad3a4204204b90a523a2e460cb795723c5696704e8854d4b2a624c88e84b89b424d508493274b2223a3ac2946a8e90e92b4334474669aa314817842e4668c51d214a2546293298afa2881a22e57931659c629d62be5b4b2a122ce29d1d04e885172ca8b38bc98569d5f05b49369cb3b06a7884884b1610a425790629d613a2651d0caac623ab3a124b8524cd2121724258b0855e4604654cdaf216d18ad39b708759d8325db97dc0874748e9355e4c198b3ac99212165424e90eb099474848e925c10a8e8eb19a4e48490205d9324788498a1323ac848b95e5b907591d2722d68491e2e41827586aa3a4245caf2135424e9645cb1090e61d607f6456732c34a849d25683acc117229e57c8eace0a553c1724c8a53ac28c5289d474d109aa9e4943229aa1274b120a6aca40815ac5aca2de9a8c09670ad595a50c52d65957d3a5311941524087485e53527a5f4b68478e9594b958c2f2b7854ace136294548ad172b18b78ad0e629410e47936c59d60cd2e421c6695209d2e4e953c1724b8499022da594254548ad5d4870b791e798528b296d2ce62c5ecb7aea478408ad5acbd42541)
(br 65
(k 9 15 0x674c5aea29a132389751892da5bcf33143cc4c88495a51cd50b907f1365e83f82ed5f2d65bd352641722b53119517a849d205da6a51cca89b2641764ca126a85349530a1024c5353843cc2546a85c95a19a212334d5205e10eb29ea38ee8132a7aca79a62be8628c117a3541544e8c10bb3ac9885d9aa4c898a720b198a334b313a29c5e862d4f2d651a1209717a848e116f176988ad3a5a51441c29a856a3a26a51cad1822eceb2746888518a18a90a3a4c49902ed8938498a721321352644095a29c5e85954f28e5aca34240c4ac65d9c20c296f2d6568bd4d5091652ce989d228e0e92546abba0c53ac748cd0c52ca988e208f1d228e98aca354146c4947262629e6be8385352620a32444a8ad47415ab28850a314e668c1524136624e12629c81e656922302608fd1c21211a24d49110a2ca7ea3a4c49909907094e2b48f0a35ac29c5e5ab2ed090911a21c234455062b523cc6d1312ce254928c53f418a4096728e4c4cd2e5b90d113a384988a7098a6a5c8132a7870ac61fa27458c475ab57c872ec5b45ca8e12e6249887094e1314d4b915ddd0e5b025ecb584c8a323c3aa3f499172b7b966258b0608b9624a3ace0b5a6a849d20b79d25ea62d48708b91a22622e4709fa79b223285c85c9a22b45bce12d61a211e5acb394718b1856a4b933470ada1a213569c1fcbd2e4204cd189385630e10494ba8fa59ccd1c2548494ba8b224a3e82f4a91c21fc8f2e54f0b90748a32f42cea796f2c6439762de6142a5750d55b40a951cf303f9725eaca4783a45697a3856b42541)
(k 9 16 0x1752be528b198a0a323c629a23a429e3a4c32121323144da3a6a85189b14916d2ccc306293226ca4a3a17626c25458c992cd090889310bcac62f26654f474274eb2649c84c8d517a16553ca342426a5c8b19674e41aa48a1229e2c68587f265910d3ac62e4438eb0b198a366bc8b2a62a7afa6582b5310c3aca8486085e8911824d8ad1721354c44d509265911312c6be9d22884e8a513229c5c861d5f1091d658c5cac2c38b6847499172b0b0661428d7d31458cab8295634745c8eb1ab26a36657d8709aac6366c395f60d4f5e4306b28c50629d647484b4a2c610e3fb22b39961325241495e4c59366184d8a787711e4c94947429423c2f26444a99530aaf9764884794f1464ca126a8594bc9725f42fab2a6214f2ce2f45caca8485c82ed4f26c30c8f58ce91941d21aac584381b48f14a5e972b1869d632ea59cc59d61d21d23a82e474936438bc96717930a5f4b29d25ea9e3161e614a2cec5b062f56518b5b43557542541)))))))
(br 156
(k 9 16 0xaf9871e4608a714a2fa292ca94104d8f2a6823d0b176af967354182274b307f59cdd17510e5945ea8257c2ead08a52caa6b82444216478a70528f123c53a9a5d59505d5a730e3a8ba8baaf671d7d17559c26e4d8d4842ddf1a53aae9afa47abe9e826d6d13d6545f4a0aca14116a5cd6527a1792c2a0a6a7483a85955f2da4d4b38fe1352cad78abaf285847967314cb2e5630af89b2942da529a210a588b90a5aca59c5949a96d55c0fedf823cbcaf65d85f88f60cb3abe3c8af97b1772cee9868cbcb6e52d835d434623d5f29618a312418770c514a2d49b24cc10cb0b38c16fc27a5e47526c594528c523c93179177594a08caa9a08f57cc99674f4bb0314315a7534af91e10e23cb39962fa0862ee23c931d49b60d633ac2fa085b26bb8c9b0eb2ae618b59410e5f59f1352dac5b060bb88732d0b18738ec1b2ab58c68bcb2a1c16344385aaf2275351a92fab2abe32a59c6345c995314166858c53543125b45f4c3abee9857cc4af232ab6b7e1aa64d0b59416ab69914d5570859835ec2e56d060cc5967705750c58d560d6d2fa5942ca5b5832e5635050900ea62b065dcbeada32a2f43144dacaab860c7998a2d42d4beb2a18261c62d735954916714a09d5cc2ec315bf55cb3b0e16d0a5594bc97d314c10a52ca2ca30862d654f56353531057c538da9ba528b190931427457cc395723c55ca48478a75e45258327a3a8b185259555d9315f59cb55b45e42ae3b88f6fc58c5b54b2ae5385258d2f2292c997605989b146b68a752cb995f2c209d11e29cb5525834d459cb189d0428b693ac396337436a3143149a9952bec1ada5e479534e1)
(br 171
(k 9 14 0x649fabc868dbf2de0b932a7ea9ec08a59932da53c32253cafa1258ded1092c6eb80bd64dbf53c64c66a8ecaa420be98ab185bd6d52c31a62a9e0e123c664d10e12ec18157cc4adea5b0223cc28c0936302b68c29c2315474742de5f4b6a9653c3142fac4a3a0b5654625a919a5f50951d21584302c48cd05e92131aa798a1c2314c397702e4b51fa474628ea33266a8eb6a621c2624484be98a0cab12385771815ed4718919957c32a4e987195604b50e142579059abe5e42d58117d29413a5a976c68bc8425472fa3349b0a384f97d6cd091d66285e45accd91edc84fb2a85aea14a5e4479810cd09b216d390e384324f30d097930e90975079070a8e1c28591e5e4b5a12ca8608cd4456d52416561cbc97553c7083f5874c418d2f26289b304334b2967484668f1314708b99793f5871650c2a62c6ac6eb83354f1212ce31a608cd0c0b4e18948466a8e19a5d936988e128c29261cb19756845d5790f11312923c8c087e96d31290ac6322524c4979275bf0909492f2618cd42c1e23f5311c23ac66a8ecaa9a1492c259442d8161c302b28604f15859905bd61475750685a95d464d65424064ada8e93130429a9891d3c4708604b294e3522d63a99342d0928c30c26ca314d2ea584bb05dcc49912ca4c8bd4250b1092ea5856f75c2a4a48e90e96345b41e2a496d635bf05a8c54250b03cb7e64cba85d59b5856f6542d43c8c915f6041823c45a99132d750bab42604b7ac23321e4424c93222d43a47e98164d652e535)
(br 144
(k 9 16 0x3f4afb023223126e4ca8e92645e9fadb824c53b2a6ad8764c0fd62d8115f66416a748a9654664628a91925199a2be3f457cc4a120dab0662c5eb8214ecab0e18a624afaeab3aca195306ba861d95054b2a8e865472c588c36ad5f5d46356d6a461cc18655871955d4c50bab2aaface30e19557d652da66ac219228c62862cb69921863c8538b68eebe8d78af96d58c1923a55f6646299ab28b688e9632dabe83155f06ad9957d652da66ac2a58d298508e9811d49b11d19a187654baa1262832a5f4b39ba3257542c26c858418d5987474ba9fa36664c2d4cd6542ee758c996f1770a364cb3b728e8dca121b359cc3826d1d09b42475b26ca9320419d67e9e61d62f2644c0a9e424bd59430e3345e9951328584c98a98a8e19a17361cb6885ace98818a3bb0661c5d56716751c30e604c1b162eae086558759d5f3ac1a56ad5f2ca5b4594b698b3062ca14eb395f2da312334d4849acec1b2a18a1b333565074926afb56c382ce64b722cec48c18c1abe1a16ccc5aced4aeaa78315892620fd3242a462b12758c30c93340e396762cc99a724dbf0871262ead387eacec184ca1619a0c53ac618cd2c41fc8595a29423c3146690654b562583146e5852cec68295b5189614bab0659464c3144d8a915f24d8d216eb8624ba93a186568a50beb0a322b29752a5ab18419a1fa214668759bad4952191136688429ba0f11ba549d630d8915f17d334e96556353430aaf83355f5940b51e45298230651ada3120f1654c28b557c16a615a75b581165052aca4d8c19652f2064b6ac18b9b2a4dada0cb32a066b6a5f5c126d830a51662a42fae087498b6549b24d5f16118319536a624b0926af8c98b5594594b9a9a1bab698ac385842fa326b2ae60dd16a2fdb72fa5dd6b42cb6a1228e758c48629795b54f5d549)
(br 165
(k 8 13 0x5b4625653f4cc8384fd6345942e42d4cb1c29ab022920c314a7ea8218162430549474189535632da98afa1a51929a82cd350c48c95b5312d4189475612922bea68605632de9a9e22621872c6b6a820d5ac616338498adebca6a7e85b579316a081dd835e46298b5bd3529275814eb6a824d4c31352c22f21f4b6a82a782e454ac28eaea3a84c82e49b1523a45e4a718b2f23a56f6042f2b195f18b29e60461d890b957cb1ac278815230d6d14aa08126758a70e953d8718b302608605b917a316eb9ab172b1aca7e83e8568c516f2e45e4b68a7304cb5d52516d2c25944c5811415d40b52cd8118b0b69fa59a82548c093132417d1652dec59faa096114d2c2c09d216616d5952505958b5ed410518b95b531664604b28c09755b4356222c1b326055f524cd)
(k 9 19 0xc29752da17a3cc8596d594604302d4967624b68b3879acaa086042650d16d2f5654c5472be0b95d42e42e57504d8f22cc528b5335991090b3b125b59931a5d418ad582be3f58760436e61c649fac4aca928264d298d3153102d4cb136c18bc8e6604136c987518909b5e4c0926608a7181306196625751835842be848e10709fa2ec8f14e0cb6e5b715f326d3af2d585d5890f116ab0834e5ab023f5796541fa3043f4ba8f2dc8c99612ea2ea3a96a3024247e96132432cf12e53553c0f27e8668be8c117d2fc3c9913f4e91e23243c427a4d8fd17d04db5e23c868f254b5213521a62d8313521ad59922be2a40f25f4648bf5eccd1fa384e960424a3358106aca9186dc8cd3c56105d4a51651350a5435ab604c1024a4c91e59ceb08f30c2946493518a989e203049b2fc78a62654fd6254d023cc369c224a50b6967312659720bb14a23ceb1725489296d1255ac5282fc5aaf6748ce98b35660c2da3c859c8f2a5b95d41d42c25d56742c70b32668df8bd29a1725e5830b96245341725388f5d44f5a542c3245c9754d426c5288f0479d6295ab27a2e4a93c45e4748688b399d3160fa2c5652da66820c4d88f3ac988a504f5995d4b699ad38648a915a2d49b2ce23ceb14a2ca5b4ba99ac190e2ea1d213d62c0fa66b32625750c95b420c4989b0b53566193114abcb4e1752fa668a560c751790a9334334619d25e8ba9650b314e2ca5f4a96a4c48b29d2a685b4b516d27a625a50a94d4e13f460c675752fa26a5947091e11e4d470b5a08f5d4548e12942deba8478a95b45d4b6b0608f216ba816ad3aeab68baa6a438e10be8ea216438e16ac4b04782ce8594a65aea35442cb6aca1aa2b4c49754d46117d08f052a1626ccb5d442cb6aca0cb5d5352e50950563))))))
(br 116
(br 112
(k 9 16 0x2c65a82d54709b53d690b498653d512721672a230ca79fa314355390545950b99fad58fe1513342e65a5953f58302647960c5d9aaa0a9a0b313613aa099a2a26e8504d69890c098b23c48879142d5ad227417a6b4c299556432a2f4d6b1a13630662da55a54158cb50b7aa22d25444db162725442d44cb0a2a2584c2adeb19aa9e86a86acb48b4861ac6ca9faa68355630c5b0e32ab186549530a54ad218d2de18b61c2ac59ac6ca92a7e858c2ad6935426c58c99047ac211e1e56307911eb492aca8312b7ac253d854254143461431acc9091692ec285ab53c53c1862d48f30253d9551c5e4654c096929ec3a9a0caab2848050891614dd32a8489d564bb3065353905bd592c25a8c098b61d3d05e4b5995284534c92641cd5bcb5b2a674b8a1206f0876544c976a782757129a564b599265461cdd2642d62ecdd425b504e8ca9526e8a6862d9d29a5acc90acad66e932c48655852c2156604b887e8ab6154f1953025c50951c2f65acc91ba13762c604244548a16544c8ee23c4dc1b43f4991dc3347e91ed4ade2d25c41fa3b88f5bc11ec285c59d4dd7b51c2d6508a911e14f61caf9365d986a8a2a2c25e452ca78d68a7976c38ce050976618791791ba535634e42aecc8a694f296085172b8aae5bd870478a115630c6ac4d8c353cda850869c7d1626d539152a0af25342ae505770991420a9504830d398b5042ecc329e47b56b8ac67e8b198b0bb53c2de214a116f0832f4a95042de6545c9fa4c83243c8dd0bcb165ac2f25acc91bab19fa4c86342e5792e261d630b198b3f56f505b50b918b17a1ba2f4ceab218b3f5415bc0a13746a8ee5d98632a58c618c6a9e0de95217a7eb226356b4c5510ab0c51422d5c10cf9732d4770a0ac6545ab0b78a09512ec8313623c5a8a12f437ab780a1644c5adeaca8253c3222855955d0d42535)
(br 97
(br 77
(k 9 14 0x1632a2272545350752fa6dcd397d6549eb5e55ca8862d632d25dd4f3f426a17a2b59155c8f0c5a9e15157cb981e59516a29e92ac6d383f4c91ba24a4d4b28f20f23f59155dbf0a894d61c3f4bb92529aab85949e8f230e53c8f17d2ca564a7b7eaf8a895908f0f23f5572eebd8478c38dbad236e182c3aa2a7b16047ab261d7b29e57cbb817a608b497d2caa8b1605a91eacaf661dbf52c0c25a8750da5341425e86096a3348f05097a3344f4b5604374668b51e42d571272594bd1513249e8c385e9825dd350ef8c162cc8985534b296962cbb9b509ea4ad38c4991316b88548790b20aac881e45a8a15e577655413f56324c2963c8fd26a13d68ca5963151151296c0816a4f54158cfd0bdc7036aa22d49e8308430249514d49e9251fc7911527ac084d43a82649ab0ea88b284ab4e6e4ea9b75dd79322a0ac67e8ee0a172c16abd96369c33e6856334662c544396b1a82c388616a2f42e45a8bd69c7f23d6f1872de16a4788ab02182534c08a68f21824248f5ec53430aac94f455510c2a6230e15129ac3b46a79faa3855c2be84b4e61ccf91e2924f4a6b5e2625dc544ac87729aaf81323395f5dc4d4b297d29a1023245e8675a5870670eea8a9ed98264670594a68ee98b0e28284ae605a90e218670d50ce15a2d4509df1256444323c59416a7e87e951595410484791e228432b2aa682c9654f5af0594fd21a494591252cac8a9e15a1aa4d49292a1aa2d4590b2a9a4947e90d64432a9a87e9350f15c5415dc7758cbb)
(br 89
(k 8 14 0xac8b9ad255caf824ac58fd59d511352be3f43f447869c951b44f55f1ed631592be0c91baacaa242429a3c8c91562d44d4a68e6b1b7e2ee2622a25250908f2ce3755909aaae594dd19a2d5312be3023345a88f565bf5ec524af8db987544564af9516fd6b057d771e44789e92559c7e8b396b2962f652c35466aa2ac8545595345a4375512962d55f6fd8b0bb99a29a4f457c4c94d544dd16a27a1923f8b514129a54a1a3122e5350a094d1e44d4a094d3741815e475324504af96a7eac64985c4438ab4d44784a88f3f434eb389e9412a23b83243f1ec4f426ac3aa216ea0ac60aa1e42789a8e59715442ce7ea8239b160d84d5312b226a5050914b15f4f42a44789550563135192a88feb78c088696e159354568cd22a22a4f4a6952bd8a691554547)
(k 9 14 0xa124c5a8928dd09529a6a97609c9625250909e9ba1622d50d0b517292ac63f8508509ba0ad3747f5444345680f228493176af9aa11557ca48990994f427aaf899434b52dc1325050d10d2b415a4349913d2fa454869625a95212a3745a8ab0f25ac15f5ec31a508b5172b1b5a1c729e61d5f5ac930a8b225842acca95f6b42dc558544ad16a3f8f213271d6b5bc2721595ed515342c6584a79572d42acd53c437456a920ad16ab190929eaf9769a8d4b0e9a9412ce5945458129a15a2859516529a5045bc3f8649652cec0aa24c85949ab320a693557c933046aca38b4976c389a8508ad3242b45c932a8a9e0534792649516a0b7ae2ab8b7aa29aa6209912aa894b0b7504142408534a88a694f4d55f254bb15f16216a1311e4951562ce2ac59cb53745c9323f82d49509516a5c8a698524a0368f16a5891729a94249ac67e861d3d06a9422c493066a9a05a97a2c46a8cd58d3d2ec1e44e4a4a1224a05e8b569c97435631fc27a5e8cd14d22a568264bb058d4d354b29252f4494cd1c55107514d060a9a8a90d2542b4564d5284668534cd163354791632b227a212869325242b258cbb15924d5f2d4b715703059f58c2e57b0bd1623045c91516ac381727897a3545aaae49816375d5f0a89636fc5eaaebd82faef8c2b56b1b3e16a2928493115153cb1b0e5d84c82a2a095a848c10bd2c615a2f50928426458c5c97a7884dd8b2c6282564a595767c1d44c8bd6acc396ab7a6a0b7932a889a96f55c2f29a94d57c2c58109a8b116aaf94114b1fc544a0adec585455f2ca5a462d672ae3161356a55f05e96554457cb2b565d81853c5696cd4761d4f0950bd1325a8a58a8ade9aa6205130a588b915a0a0b2a4a85ea4a1829a9420ad4d41a75bcad5041a55056f2647904c8bd594b884e49e9622f49a8e227a8683a96f0412624c84996f62d412d5633f48f)))
(br 132
(k 9 17 0x16abe9511692c40c55f55913914f23cb14540b15bd5929e28254a1a2ae53c2de4f98a16a16abe8fa14f594ac85bd592ae53cb54341fc0993acc58ab10ea8ade56a6a28e24c53ca09516ac2f6a09476540a7883634beaa25d84795712e58cb796b15ad28b597963423c26c511425bc555442c655c8f0b9ac65ec4d9765ad596545bcb281595045bd514dc832ec0e621d6f1260bf2c65e56f20d6b184322a89572de1512ae3f94f15724c8f043b7ab59729a83f8bb0c55bc2dcaf85b95f5bd6915f2d20b55bd3555c2d2595ab53c15662c6509b15f6ac1b42fc5cb02498bb25c1cc5a49b365514945940871fd5929e5952528e09d34a594b48b285a96526d635ed4104189b5642e4d585dab20c223cc596b505630c6ab25c4b7aae9aa1a5e816924c28e2ec4998b5a4b75ed412be062b4a0c5adeb4abeac817a62ad2a785e89913a2d2acaa2928a781a557d6953d5909b1772ecaba7209d1322cd7d091132274be89715ac2aa28a830eb4a9e19a5f46eaa21495a44e4a4b2a02ed6961d4f292af85d8448dd17aca9695449b0448b52d26690d17a5b85cca39ba62aca08f58c10623c598b7564a89415bc2be5ad512ae58c564bc8beaa2b78b59592ae58c15aa89572b2b7896e08c18a0ade2ca5e45bd594342a2b7afa1515bcad1dc0b758d4129253c2c65d85d88f2f458cad545ab4d4d5)
(br 152
(k 7 10 0x5ec5aca7aa25e8b594f3242f417a62a9e2c6a0a9a1412d41872f5690a097ab1af6624a8a7a2962c6a785ad510951513154f28216930411e26d4129eb196abe826d851676546554f282a69fa15a15a648b516f05b8c1634b7aae0b511ea0b7abe95914f11e5ad8d14d30a5c45c9fab1858c8f064b225f464465460daf264875ac594ca96b53d512f535)
(br 117
(k 9 13 0x15f4545440afb56b196a9e83355105aab209d62d514f5252dc594b194f12a0a0aa2b29ba2d430202a9724ca9eb282d2132b190213262d71595413f4274ac82b56554413aa696515a2e5812f22ca5654f5449916a8a81dcb916a05caa2534fd16abc8136265633f5411650bc9fa2b54b06ac773f56305c9fa2b55153d350c5aa21321d4a8a82594b48a7ac662ca7b52b88fa2ca54453d712e4fd1592d25945042b2c2967316a894f5c4cd09d0bb16e66a9a929920152b2a82a699a314544ac8af95153c0588e2afab25aa2a0815340f2a698a0991924e8c5545250c5060afa4f4b502e40fe478796549929ea895a9a9e608317eb294d02e4ca9faa882ecb7a6ec3a6a15916957d3d1fa2b20aacaa6a5a8a882f6b1a7a5442a54d26a5d809713e56aca3082645fac62c6b2b5219d594cd0bc82fd6362c9b1470ad58cb3906ca9faa0830e6055f5343164d826d65504fd0bb024d8726cfd1820fd25c2ecad5453553c12ebd855c58c6099152d650594cd58d413f4041976bd8c51b53f563182b4821cbf05c93a07f2e4fd25d51494bd)
(k 9 14 0x9c85b89b185325152749a8c10c28316b797b504b5a6a5e91509d0971b25ea4aa885b82a2dea6a4f426aa89210daa6a7e93227a5441b56a55103f8935441b53923d3550420c5f8438478f63f8b588f13a1427e9269297a1654343c45e81b55e4c3932a89fa9a826d6917a14b132b29892e26d43ea6a30ab284db5a0ee2fcb3b122f5513f44ea4a64ac60b49511269284856509b09724d253f42e27e864cbe98b2d63f893545352f424a628a885e9269a9e621a3f44542141f4568bd187265213f5650868bd26c2e26b551187136b29fa928de826d872ae5e41dc4dac67e9150bd0b298325c2658915a7eaa29a992a782c66aa7a2c62d217ab8a7a52417e4d8b72d6ac96a0c2a7aa885ec7ead2bb8b093d0c191e2ec2f4a904198b3569e96ebd8ca96504a9aa23c5da9aa8862cb9aca18b106b284792a2145ab16136b9967654bd3f56350452cab8b48ab9412a243850479144504a59512ac29ac089e94b18b5356905ad7b5a45c420cb9aca7ea822e217e62cd9142a897a0c5a96b28b88c59695954129a316614614c5b0e5ecd598b5c4a6b6aa89922de16ebd95f0ab12626c6acb7544d558c2dc6a8b7860447936bd8d5abe4e8c509e8b75ec2dec09852d2af8c558c1925b85586a8bd5a42ce5d98b2d664b6a1aa2dc5e9b2a8ab2928a6835464b0e22a59426c47b0e6ad4b07929a1766ad875a42d2605250d49854854d58d5f0af9262e25a4b29360b5594a68b49ab50563093062d652825358726cc93f4056992b29853f46a82ad11056aca64a2a0d51e62f4d94955153ccd))))))
(br 120
(br 106
(k 9 16 0x9285ad3d29a1360ab1f4fd50411e4da4a08919c13c908970bb2de26a9b8ce3e85bc2f28429a5449a8e2132126509fa0c29fa9c8dea7a4d50b0a094d1d5412a26149294d6544e4a894d24ab483a8992de16f265994f49b23c2649c81d48f2d49094d5349e93542c322a697624a4d56f1f49b08f09ea163e95a1514f4929352de534356a6a42508ee61ac62e65eca8831659c8f42ca885a485b164d9865e41a21c55f1732f65ac59c59d952d6b184796b5a50b06896b1f4b38509020fa668284b791e2de58cbd93661aa29e862c4795e2a223cc5a829aab20b4afaa08c18b494a2d2187316b4a427e8525831632ea5dabea6826c629769282846288f025c7d544a560c314bb4d54f19517d53c15a4daa21512c65bcc514f18b564a4925062dcb5d4bd96b54425cb98a898a1464dafa3e85189b0b1ab2544c52f53542416315e479961752faa89422d64245446588f6946488e1613065e45da9a15958d3d16930658c29eb4a96191364564bc8ee30e62cc1ad2a6858d694f55f0a7ab223c50a6a2de24c2f25344cb0e1632ec3a9860bdb5e68d5f16361cab92647805ec393e38e58cbc94f15c14a5d5b51b22c6619261c732a58d9116911ec58528d95e56f0c393e0c393ec197b57c694c6ac62c65e56f2ec7d04cb0624c58d3517a50aa24d85a45e4126684c35a4a10bcb2268a9a09923c2c6c897914d30ca78fa1912c66196b29e079255792842f23e832a4caf24d82bc990995e48f345513f51d)
(br 110
(k 9 15 0xa69392949e8792642942ce4cab23884c54d0534a52647f5442842385bc793045bc5bc470a52de3f9329a829e9a9422b45a84d4989b21269c94a1635042c69887d4d42a23f9ab28ea69327e8294991513f42a2528b50185510f2528b52642d4a69513049313516a29a57c29ac8aa2529762a2504ac93d08e27a9b82653513527a5085854143468c504abae6988eeb79360792641321d57504094d4c48694a4d8132ba8265891634e4a55345ccb384c8a558d413f40ea0faa69fa29a0a6b16ba8ea6086c9392940a127ab184f56329a9887d3f45196b098b4a14b2a2b7ac64dca68f24ca6a538549311955043645d498a725643644c9596540b3b0ea8a6253ca353426c1756a4b3ac2af95909b0a90b3a1253c43ba2535750a369410e5d89510a2642a56b655514743641832deb5932ca829cb79323084c4a90a7364ac93928d3509b0bd8b8a6a5089aa6259d6306194213223a538c359c6445aca697d5d459cb5b2a98aa29e97a282282544a506254d0a1544a093d0295956240a16254d2a21f53527a0ee29d41265630a52ea050a6a2ce2853d58ca893213260ab261814eb3a9a018d29499625875345f49a96712a214ab17a2944c9ab0bd29d755056302cea6935265870b7963294b38b78c4aceba98609ab0e53ad6a8a624250b)
(br 117
(k 8 11 0x5045a96f09294a3f853525282498534a09fa15aa890606294a2d4504a69892a4930fd1521514749918a419a20af8fe8e89a93d2d4668c532c02bd6f1d4fd0a11fa1fccd26a479861fa29e504ac93609954454458cc55349e86045d8fa16f21d314d4cb2f42a2b888e89283ea827e95a4d4474a685c49a9fa5c83f88e8d68d1495510b8a4a504fd2b48311d19a2a2534a09fa0fd29a92825452aa28eaf22f6bc9611715452507eae258535175282535794945851d2ee5c59d306535351dc0bcaeaa09fa4745c4a68bb495691f40b5264b4a3a5353126cc9)
(k 9 16 0x29a62829a4ca6253cfd24a52850853ca12941563f95a8e82ad1d3240930a55c51d26a29a171544b194d4749a9427e986029262a9a529354c45349a85c4a53f54f0ab94b2a22a2bc94d3f45a4a68398bca9e1fd510a14d4a547429a9887e93547466852d771591574741fa8eace3347313519a29a505772ce61d693f54f5d42ac29a988bc96716762d1d1cc2ea4c53519a316156b39791468ea9ea882ea98a6a5345c8428a89fa4d51d06548512a1ecfd335632f424a7e9350a0aea534495513342640fa7e94a29a92852a6a28d1d32424a2955110d4d4264504bd07d0a15341f541099282654a6a624e4a50a093d265250a68a1295353f4c329c18a13e669e665832ab19fa4d450458d4d2b24c85052504c813c9961d1d14d494a517114d29e3a8504990ea9285095129e9a8bb99529a0512c61e5511f40ee4c8a68ce5094a7e9862961fa1ec4a8995442d2c985bcc329e3a8504fd14f255630ca9fa26a4a85394129e51aa23484f5592c69c8618504a69fa4f44c92653c28c4c89a853899475511cc0fa2157512a11d29a9894a17529a98a6a33b0e5e81f4544b187d534a50668c397918353d5147414a335413f44c4a6a1aba82550d4d429a0b21f551474316a897958d253249b02d4cd504a680996556350419aac89b534a503f4cd5044c8928494a698a5394a08754414aa69528e9e608f59c26d1d0c4b2a2e216342c54b2aa0858d0b152a6a1a15a099504fd14a19a075504a6a1a2949b0568a526c27a4c8b92d27e91e9298604da3a528b51fa14f4345c5690ceac6a094d2a214a23a2e48359d25324d1))))
(br 121
(br 112
(br 83
(k 8 14 0x5a48694923a4e44e4a3a2a22a4342724d5572827e828581139147454ab09a91d29a4a8b5155870fd0fd55c31629462a1a4749ead24e4791351412ae4d50d149475090c514a3f42f43f48a91d05091e294c517432a2c25a4c5474796cc1fa474a68fd0f26959573c372ca941192bd8534c522ac3ace05c4793148a8a561c7ea9609b8c934a5ea6a3128a91d0caa6e312bc9fab7b16a88e60f20990a8a3a434790bcad2142a88b3a9a7e8e62cc2a27e8408f22c48306c27a4d55929654421aa094b292bb84f559169272a688a88a8bd9464187e91d1e55159c7b2bc1776ccc998720c68cbb8f628c624518614b6b3261cb952c08518a2d47b64cc5821452a1a5b48a91d6648481fa41b662ad875a42c25e8584a397a2c2b6a2a10a1221e4d297931434a2c25e5951e49d4741692ce5b59330e62c830615935e4325671ecfd5454f)
(k 9 16 0x2b2b98bcabe4f4ab94f296177424478b529eb4862d5f2ae53d510a78a6b8217b5459527aaf8a794b5b42e69bad21370e6cf8545792d2a78b355dbf010d6555f18a5dd375a4a5b563f82bc6f14d08a8d518a57887545670b394b33e378c38a8a9659c870bc10d5056929e0794749e88a8d50b3a3a5b4c5424a083149d16d4548ea9ea888a94127a535391dc2ce2121790e10d18a4f44f4868ee21a3d95e1694349a90e3c82bc654bc93153d512ee52cb49566582845aace16aaf94f14b0a359c146a8a9e0a3544b38c59492cea09421612d2a596729e5a85e47b0619526a848c514127a688518a093a42462cd197373c2845049e9a223b8e27a0c0942848fd040942315514d53708aab255c2744549e9021fac4aa2b381516fcc385e0c51412544723a4f551282b3886a6e3786762c4383f484aa24f4a08284648355094749eaa2505672bc21aa0aee598355092d21aa2953d0508995449ea2a0af71c43a6a14127a5788759ccb14b1694f4312a582d53d26aaca821325e42f50908a9523145c8a50fd27a204c49427586887309d2cc2f44c87f20c264625092858b5448f5bc04c969285850830d52854129a7e83f54d29e424166ca8c284a8fd0598f2224d56556908f52d4143411e59caf4f4057b2aac96a1662842cc508528668b52cc50b2aaca1218564cc39770c51a53225b5675454f45547))
(br 117
(k 9 14 0xb1504504a10552d449457cb55bc12c7f04faa25044f44f4792d40b494a27d515bd252fc25c3f8a09351674940fea88a8a6a167544a7a4a8497e6480a09515ed6f29e68886053cfd51cad1dc7b16f13a1423f84941fa1fd8b5056f27c1fa2a54109e8f25a9620b7a6a568b514d16f545250669422d44948a8fe07f2544ea6ad682e45bdab4d45443f94d26a8ab020b4a9e3f8545792ca2d40b962d51494142a89650b69752caa8b16a0ade282a39fa64850409d15aa8932928274b38ad5451d27ab782d26554129a7e93d18aa39a2418294cd0bd454af8af8af9512de5e8fe18327c4787f05eadaa58bd284bcaa2b794f2ce9285285097a8a8142a894d296c187f474a90b514a3065bc605792f53502725a4b7b06218588fe47826a3c947264589066299624a23a5a8b92820ac96a2f69294167c409421252a447452cb49fa5a9a215f2a25b5151fa1352a27e97229653ca885a4b6b3e4c5bf28e29e51ca0aee0a3ad25a9256accd09291d2a42a28e98a29a55ca889729e2f6315473f4d120c3f4254a11dc93)
(br 108
(k 8 15 0x2be51daf2de0de24d372cc282988af9574744d5091dc10914a37ade25c57c9b92615653b1619a169296ac94149414ec58314a12d229d49474504264a0a62474fd5dc13527a4ca6224a8e8494ad1492ae59d1d4244d418b294c51574d429a5a45dcc5af2529fa988142bcaae0a517aa8ace19513e61d510628fd53414d3f5951bf4955159c1bf5941e55161d4b62c07949450a96bba3a2de59c8e817aa8a4a1795451d314062aa2c5ade55d35424a71cc23a5349ab0603f95a275090508fe60ca52ac14d2944949a8c99873068e8f262826a529fa474a69424983f41ccc524c53429493254518544a59872d28e9261954747b3142b45c4ba8c3b165e51d29a9a85e4c589f1792a24ca3a12629a59c7b294fd1e415a2753507e9261eca532411d17a8481dd5129a5a4a53140f28e89115130652cc394a9a9565383c819ac187f544a59692ac15a9a94d23a14214262969294a732d4f)
(k 9 14 0x5bd250c5a4a2820b359cb7a4a57ab2099594ac8c398b5a461cc5a4aa7866cc298b5b42fcc58b35f45bc59a4a356b2a121515e445462cc2aa292833e534c394ab4a9e29e2d25442d2498c5adeaca4a6682fc5712684abe22a09d1e55115108111e2eaa3ab228e495692922f2366a3a9a49569147564a494aa78a885247914a23c23c7362d51264292a88cf8b490249a9e8e8544be9692941dc478a793929255ca89265f8a4857922151292a391e4185bca7951494544ab96f47479424c50db99f24c544a09255bc3525e5872da2a2e08a31262a228c67ca892652a9e16d53c53d1516a5e453cbcaea11e5bc18b1cc57abebc8af85e5a5322b7a4a16160d4f5451d05f55f4e453c25c5698b57d512ae2b25042f2578408d699b2cada8ad62d515bd094d40b30508935a451992b6a822a20bbad250a821260a1316a0ad2102142a3aa257864cc5ad217e28440aa21269a94aa78057db532adc97d12ebcaa24c85e5511792d22049353d1d3f40b4864aa2929fa2d206494ea8a4a52a9e15615228e5442d27e90249a8227a0a78f27e84988f2a565053d875a525024c795a4c52c42b2194a7aa218353492952314a533416f3143154f0528c962c0c5294a753d514950905c98952ca68099126b28ca24a132b28f221d8b09315a29cbca9ea8829521061c53b16b28b2ac2a585982944988f14e328928f2c5aa22a2a485394b052b122b55153ca91092de0ab106328598a30831464c8a716f14e558931e41462e25e4518f2d28499895f54f544c5474d1))))
(br 117
(br 112
(br 65
(k 8 16 0x504a8b4611519c64cb196f05b53c1b91e0b52644f2ec454668bd1fa265512b24c49eb520b54f49a8e20fd2d49aa820b526c4c83e89911e2ae5451516ac397616a32c4748a9321a22d4a09faa390e30217918558ca13f455ca5813a9a93d1d44f4a11c4a88a89310994749eb521632a27ea82b78bd8c296d58cb79410989152f223ca9132315a90b514d2b28a96f27a16aa094215231450941544bb08a91d27a688bc8a094f284fd51c6f05c9321fa1fab39621fa4f45044c9722f24c43b9672a418a3b8a0ace5aade0a89fa988c508ead242413254aa2b38b391529aa7a8e04d96a3b8990c504c98a2d298b26a786449d1220a6b2a8a91d265672ec57)
(k 9 16 0x618fe5c82f2ca9695445a54d1514d4c50791672d23d83984d55727a504435bc0dc59c3788616d1bc438cd16e2d9765a859cb51320792d43f499212b784c9091fc11d2d45b0fd0fd23a5a8c50551028a8de5d85a8ca9853f45451d15127a2751509d0af9fa4548e96a5d9865087e82058b18ae38990a69772d22a2bc9fa32a6e89896aa78c58a8ade16a2c254515149524b0a9658c655514742c6544b0b069a83445aac657d3d6bc58c2a27e8995bc5349ea8e9b82d5632be0b510d6f08516a5d91e4385281d452af26484c454a6a254628a0972294791a70c562453c4790209e8b958da74c58302e5351512c25a51527a9b9310c516a47ade3d8528c511d1fa5a83c83253522a849021af2ec2d5571412ae5456f4c423aab93d028551454a6a6ea396e4d85b451cfd08f4f4b50a88990a894f4d47d3f453c4ca2a16e16e8e8f207b23c3e82dc428faa3858c5a54729e7e93527a9896a4d88e8ac935147474b53145b4b094d099544264c516d14d58c9c82bc995453108505295e1092bd6f1763d87309c96a61ace6e84d84c4992824542827e8c515127a535154dc454a093d15127a8eade5b84b0b70551743c8de0cc9fa0994545049e9fab78ea2ecc32847709ca9a5a46686291d16f2ae2f253443b3e51d152842ec2647f04c98a4c49b0a515e378629310272c189eadec4ace4c4af10903f0ee4e85349c94127ab39312a4bb1ec2cea8822aa894d27a4e56734426aa89395042a255d1542487374cb))
(br 100
(br 95
(k 7 12 0x39ade2ec13257cbb2825bc2955129a8a91d04c9faa08544a6a2a294429a2424590928c215a8485049285289d6244326ca11094c4870a0ade29a53c8e85b5413f4669361cc0ea7e88a93523a494850529815348e81d5513f4995e41fa11d1fad3aa25c56f05289713a264fd0d124a53ca090a5d8929091cd670994c457)
(br 59
(k 9 14 0xa89322827e82d51d0b4a827e8a697737e5bd2526c26c3f810eb7a129a89a9413f4ad05c565165504fd0ad49428e30ea89835941835d492aa2b08c1a928e82e4931752a229eb0b069ab5e15109294f30ea89475c4fd0a8858cfd5056f0c329e3f8a09150a5474a6a8e568528a394d29e504a91413f42e260d4f11d2ca848a69850a915ab2a8215e1fa52986a89bab38a68b79fa0b694d27525151264a516e27442a3a0995342ea534a52daa084c971494fd1642cab88ceb4e5342a253cfd29a9a814729499544a494d474264a69570852ec2a2505a72e2b7a4a3e8474b71fa29a60c470b89fa1473f45290e16e21c791f4ad0545713f42547d2e5790c18c08a8b3ab795a2a215a2a45daea054aa2b7aca14f3065bd514d4dd02d45d4ad604990152d3aea568b530d1d4c4474264a69fa04c983544d3a3a13230c69d4d01d443b4eb684989910e52a827eaea29a1322de565090d39592e2b78b88995ecc354515024c9b0fe52849821da71635c56f3f4544bb494a1)
(k 9 14 0xd1535150508ad4942f45bcad4555105d90a17a2748e8dd26453cad1fc23a13253cdd1e45085d4ad60410e2651d14d08e8a8b3a4a68952069dad5456f05456f6ac5ca6214f3040feb795a2ec5c8fa9a84c8504930ae688498572e42caa091d2a224a5c8b28ad11d7919b1760b253c60a8e14f2a2534a39a21325c8ae1ba2b4b790eb38b482d4931472a44caca10e27c2644f88751c3f95a2824d4dd0b3a4a26aaf8992e47d11504ca2aa78a7a9a5045d429e59cb196d5457116d2d233541494a13f42f4668a685e94114aa89fa24a2a2534a09fa4742b45e88ebc85054d23a1595bc2b44389754525053d712b2a894d454a10b50b51212827e8c15942d47e8790fd15a3026f48495160daf4d45e4504a5ade2e25bc4dcd3af261c3169baf6a8a4a3e8664c5aca4d41fa53451ca68fa3d83e94d0a68b21f82c662d6529a3e89e49a6e0b7182a89490d6a4aa094d07e8aeb788eeb85b52502944caca625513f44542f5255e4494669424d415a8481fcad1e5312e42a29294129215130a7ea9e0a8a9e7e91d24a1513f48a92511d7914f2820a529ea8a4a50853d754c51116f3063065c48e9895443f5415bdc71251fa5353709329aa78928a386754129a9b9fa4742de5e94d30623af231629e2e229ea6a827e8594bd18b1514dca7ae2176a6a4a0929022b5c728e8e8fa062cb69faa09095d4425150872de1265294d0b709e5da4a509315a49b)))
(k 9 15 0x14929a3562855128e29a1592d21363ca7a08f5a5492d4cd016a9e9a2af86688e8b189cabe9e9a2548a08b29672da183595411632be9e9a27e85d423d9530609d1362b48749426226ccb0b1a8255ca491e5a99a5ba2207529a29a408f252421c4f55f0873f4a10a09510b924c274973f4d116717553415a2d44ca629a85bc9904c9269c9fa0f23f41323e94a29a2124e5672b47f1dcc31692b24c421c4f8b487f08714f19c9f3f4a103f54f4c40b513eb49fa5087e9252825c90609b1062d49290e5f81154248713eb78af8a890929eb38fe08949492a9e356a8a1214d53d8316a15153d47064456aa2928b55bc4c44b96f15116e315470ddad092ac65dcb38438988971bd8313127a2625f9675bc544b38a8a9ea3b0202f16c4387b0508c50bcb3ade09f53cb3a8e5280b621c418e38deb196f0bc25c544b18fe3663143f59c0c1aa28a850a4a4d46f13ea797665861d512be27c5f86554f2822d49c8c5056a2a5941849b18a84b5a21210e6585a9090fa3149b2942cea0859caf96f5450909f0fea789c84e567504505090988a16ad4f20c5649c90926cbb374bd)))
(br 112
(br 166
(br 168
(k 9 18 0x418649362ce578b099d07959ca386e98142c7304d89532442ca39bafc842859d0b3f45498526ac88b09713024c4c5b5626260420c858bb083176d583c89b8fd284b0b2ad98654d5abec5af201e58b1b514a1912d2da8ae3222d2528d962d7b1cc15c52864c791ecaf59c18a2f4528fd1bd7b3061695ec9b6cc59caf51c2da605b32d217b2d26293126d57062d6d69c5a4c48b49b26a452aceb1816d2d2bda8e0f620c6747359ca588a91d18a5a5576ccc5af20830dd18a2947304a88518a2f5a90cb294af1bc2ec3744e8f2042b16509fa0f22bc428cb2941122051526a28cc91b30c52624d8b3b160651426284d9fab18b18b3b16584af26457167059d952144db1609118a1e44e9322ce62cfd0771b2272ca969215632ad8729c1babd98b0791ba284a38bb35429cbd9691663246545b5872f262c5e4af98b68ca14541466ad7b2ce5a42bc1fab1967264af88ab125a5870c4af65a459c2887e8a9625a9099316312509693659518715f5e41ba2847711e29c0771e5953657b68c9530c1591e46e85e4791ba5a595254654c89790c488562d6909d167254c945460c5b5390d2b16ac862cab5a423dab2f209110ab49592f2c89aa09d1322ac5389c8f2d28c5ad26282a453ad216659c624b6a726e859992529a202945e94e57b6a0c49ad17a3659503f5892d23659534a4a836a7e88529c10b6dce1b6a694b32946aace2d2a5b1619a06eb12b396d65459cb69aa2d26241b2294bd189344365ad6558b0b398b11e1ba5994a0d59fab492a355b558d41)
(br 177
(k 9 14 0x43453c950950a517a86b2a195564a08c90c698359c628de8a710ac58538d16d5693346046aca51950b395218b36aa0850a1aca9852546d4a7850b2a152a094ac48c1853b5619529ca09bd0634a769cc5995214a9374d28b9a822ce60d9130a5c418463429dab1dcca90a6049919516230232a634d5952264a50da93230a54981255896a42825289532a30634260cd59b76558b0bd03ca822f4a798929431614eb38d20a759c5998b1e4951670a71a28690adaad27e86947914216e284b390b09b2ed910428cb1323c8c913d18a2549a95627a378c896906290d694b48f20fd2ac4c88514ad38c53162546f2859529c1faca84d8a13549a9860f23125099103b97621a62ca76ac29c62dab5a54f07e89904299a59da525427ad28d2b161662f5b5294254d5504d91a518a6546a967064da52946aa7a2dac1853829da52826558304f4b4b0e5384a8d530da162c312d2859d8950431652829cc1ace5cc955a41a2d2969186504d5169169344c516d30a2740fe29c951ad1a24eb12214dd6d539)
(k 9 16 0x14ec595f0d10951aaa08c329e0a750464cc5a9e42ad205b91d25429e8694a1a210ab394e23c5094a0d12c4d503f8a759c35630d95284953f46286898b1860d590ac5a8253ccd5a4167316538538d128e429830b394730668b1214f51dab5a5151c72be29c0a75b4d12f2505670a74dc1a22cea08a760c29dbf1730654992855f14e85b169c95e37a2c25e4afb560d126c3862ce6cb2a6194f0ac9911e45e4c96f55718b0a7356c48ca8c0ab2288688c32f229e5e55964415e538c32f250818959cd10a55e4a79461dcd59928a859c6e8a130c64c604bb1811bac19793442ceb6a822ae2aec98c32ce16d26262d672bca74e49d0604cd58471d6d0a4b1a30229429e5298128418a295713025e4793642624d80f24da8e0ae5394f09526a618ee3020a72846e991625953f55702bca729e7e8cd18b23a33a4746d4c59fa428da94929460cd58a703c9fa52a1aca80856cc791362aca719a6284d9411a20bb6ad4f355690b8b52624c0859d7b0c49525e4836446442ae5b5a7316bc9812842da5389929e316eb9ab3243162aca70d1057ace53b120831361365594e1676440b620db31362aca728e6ad4f215694545b4b4857d810c55b4bb15f0b995f6a426d931e450a160c35e43126e9853660fd4f451b16b3819d36a42af659d8b5a45cc2bd6702b8ab26c61b4e0b3b7a22a42b7e5e58b5b4a74e587)))
(br 154
(br 183
(k 9 15 0xc58d919d664c89951424c8d516e6f41aad684d8c36445a8c96fc23ca16749d17a8486c837450932166b58c58b0b2a4eab21fa316674b98c69a53655958d3d0ac8619b2ca96b0b99852daca96b664192142cf8c36443226550d0dfb3e30d9d5cc326c285bb22b88649955b50955c32a634993225b432262cb696e64cd50c699534a6b58b2e25b42f4d90548d91ab1521b5364548ee655a51ab1a535a33e6dcd59bf326da8ee655995e4fd58d411591712b25b4c284547e94e30e47af23a8a087e841b5628c470c323c15e30ca317253942a585e5950da932c08675953028493107711e424a08a7098b0e4246c94126c2648494121def061cc998ada9310a721219961cca84ea125286ac99050a7a654a73659d0ce9aa09d1aa6ca3a2825e8c386d4c932a52864cca9876d54109b19529cd93f57958c1832d6c8966314424654b59096d43144f4ca89b284d9674424ceb0a0674af29d95052b22b5a62e381ba3bb6e19d2c26c8c8b86c389887e9423745e4a098729c47b566185042dd951aa598a090636a30c6c9ab083136ef88e06e8fd1cc354a08a51413f5912cc41a6e18613730ca114a0fd17ada850986a091e27a0c24285e8733067e8428a31bc1ad32a7ea8223cc305298113a4c88505e4ceae211228cbcb2aeb85189b61cfd15ca762d51)
(br 93
(k 8 13 0x6eb0e7e861c7e9422d42d49d634ac93d6744c8b92c25cc085674bc94214a31479364356ac96d05a8a56744ca821a131a5e55975d090b99a961cca8b90d58a714220dab0a1604b95e54f27a1621b29e8508b10b121579504fd58c17261d3d0142429fab896116d2c20a728cdeab24eaae8a8654b5977564a482e4c31a730eaf85e54158c30c5aaae4783744e90e142618314490fc0faa09932f21fa509992c2bb8ee1062645dd5929218658d5729d3915f16e2be33a4c56b21c08f57cb5b0e1b730e4dd79262bd98618a23cef85ad5719d6545cb0a4f42e5792c2c383145289d0f2215b575c5caf2d394e13161442461850a82ce83c83e8a175c3f4b95e5ab58c186c2860cb8b2a634c298a35664c3f4da8810a7364850509fa5caf22c65ad3153d51)
(k 9 16 0x5e4b68578870f6d5a9e1b2316356bc9fa2e54158c3f411ed590a2e43027e8d958c53d5f05ca2ab6a960a103b88f5b44e96a375490b9ac219d5e4b0ac6a0a720a7b32584cb1661460a5146658ab53c316b59714241faf89bd16b29e528860cb53c398afb222b90207931453cc586f146508b195f2ccd90635ab53cc38a798b132b5a62a8b0632a17355cb196e282c995114129e2d458ca8b2a428bc9512c653c5e5c10cfabe1795056329e15f2c6bcaa2ca8a21fa2d4186a8af22a2a08b195153cb90fd16e1391413f45aac62bdc10c0ac645458cbcaa217a2d53929e2f27eb2a2c65441fa418b56548514116a22a54499030d5f1915ad513f42d4a0a725cb7e2b214f186bbabe1b22b284830cb8a9e142a09fab181425b93120c3026756332c61aa2d58fe0994245e4b89c70364c0b2abc96d18131a6957169cc3a9e09942466441b56634c3ae653cc58da8b10a11560f2364a5215793f54111d11e60461cfd1ba13a3145a8a51fa146214528fd18650b1aab8604b886184ca12ac96155d1505dcbdab20f22857118b33a33a428b958cd906ad595e4295714542145c9a70c3ae2356bc8c0972b19573f54b03f45e99d69d7918358409d685732eeac8b5a921875e434e40ada5654b18d2da6643743cb6a30eb0aae9c8c583db060af31630d6b29609d31a3f59527a19562cbc862cb0b2a5ac9911eeb820c7e89b14a2ac7706f156ca90a1fa1862a8bd2e56361c5c46f40fd14a4d8ae32a55b1658458431414252b2a0f6d590a34a6ac1b28e8bd18d30e6acfd13a215b575c1ecb95e56369c58cb096b30e1441ab61cd39835c41b28e8bd14a1427eac62f260d612d6428518831953060fd18ab1b265ac7b16b30cb953c32ab196118718653d7114f5ad57544a7)))
(br 138
(br 168
(br 82
(k 6 9 0x13a1f49e8a3989144164c48b36443445390929eb483f59527a0cd664ce8fd0fa438cd654425ad2043f45e96d1716754728451c14e2cc4d868946c096d0b31366258b674c9)
(br 212
(k 8 12 0x23a604c295e193654c0b16b78c585796e31643ad631660c4747e8b59ba2d641b2a30662da553c4f433a649fa07516b254e3a6ec59855bc53932598578ce91d35ad984a8870fe132344830ab29d8b59cdd62462c2244aad2068b16b796b18b366b39ba06d12a5983f48911d26442ace648628b912a1953f49e8955a459c59992192224dd154324428c5099030932598c5375896d429c2de4d8a71323e86a9662e2564565950184a7264b337409929c2556f2ccc916b1571322f6ac9712d6538888d513223c604478479fa3a84444c8ce28c4794eb794261829ca118a32a5989b8a711ec39670629a232a5c50914e0c1b3a3e88f18a4dbde0c38de4188498130e192598e63025b44793621243b66166171284654b88fa23d8719507714e2659d11ebd9861952e2c38b6b0632660d6753d47)
(k 9 14 0x2f653c61862d8929ec18312b390e53c1954dd7b30cbb14f0991424785c59d2ce53d8119d1672e211e32969654b69a2a3829da50a7196328538d298a62c21c48966b48518a9043acec48b68b694f59c53cc51dcc596b5645486a8a34244c96b2ce28d092b2c498b0af1591326186a899146c5ade59862cc318b2cea783d95e539ba15613242415e2647b29d67029c893345ac952ccc910929e0992da13223d095bc3f8bb099146539020ee23c1dcb586f2ec2bc5189929cc3057b2229e30c53ada1952e2578b8986cea8e50b860654b8b3a5e59b0c92f2d1ade57c654655090c89795bd6d59c31457cb8995212ce8cdace16d60c5b4c51712da35a5c5956741a237a849ad60d6720433a6158302de6eb2ac298a0a732a6b587064b0664cc09a213a3266ea12b3b12e3857c472f216d2f2ab826c2d2b6af6cea8e538284b31961421fa4c8654fd19551c3d94e398132648a12cc04cb2a68a8e61c8321d676cc1a2b78af85989b5bc57c0891464d9a2b7bbe238c081466e8c96243256f344c388359c0fd1cc55ace0951cc4d8bc971179624fd5bca762c62cbc8654a72e22edb51831832e2b68c18b39792ed9520460cc28c998359d4753c57)))
(k 8 12 0x2ecb48674d116f16a47a9609d5dd572ce2ceb79a25a46bcb3b0216961cb78b523d4704798604357729c4795ebc8bb853b326ac694c890955c2da2bc855a54f04795e17b23cc329e17b23d0914f6142da3b89b15e538b797b59ca794a2ce13a13284af617b425570cfb322bd6f23c59c66b02caa8eac861cc305988f6a4c495e1892bd670419a22d423c625812dac3ad23162c25c4c38d91bf30e16a5bb12b782d58b2d66ac5b5875a55f1bd316186d58604c332218130c53b2a316b5ade05088f2d4264b314223cb50b329d95053b16b5ade57ab29e85a4af30e0e7b06579875b423cb38b3ad62be5ccbb96742427a5296b0af07b2742f651a12b394e13a17314259c770c99673745094684976ac85e9772da2ee0c526c5094e4e8c69852da5dc5e4b6b7e11e26c6194e84aae2c25e429d6d0b696129d870a730657829dbf3062849d52d39))
(br 142
(br 168
(k 9 17 0x10929e14259c5997933a2e82ac5109d1e42ccdd58407920461947584c496e17928c3d82accd2f22745187b29c5a45089d0f261a221524c8848990b499a27428ca170c2a414e2cd69335a923c2d21721a81f4b9057264b32842d2508a2262644ce8dc9575e46e462ccead2e18b48b596f16cbc82f262ca1322b78b92cda91e4fd1311b218b15e378559b234a5e4b18ae0f21f4695311eca70659561723c8dd0518bb3165085e9963782ac5ea8e0e2b32b39693165ad311f41e42845e8de1ec30eb39312f22b94e05e8ca5387d3654f0fd13a19407b29dc32c65acdd264856542925d8519890691721e4a71890f2285096b426434abc8f2688478558b48991e5a50d2956081156539424e82746f06250962c730c18f257966e1834a4cb6a32a5b4d297951c284d2b1205992ab08a133429cb581f4539560816b4b88f21425caf2264856a421451827440885694652d231a2925c5950a310ad69420a720433aa58a78f6b88f26c98a1a90d11865e49b1661ad67430d992f23b88f0d2b525e42741e579344b484189513a408d12cc578bd15684831659b52618cc85e956284d9654166b485e4af0b32f26958b186d48664773656b5bc0ee618c3a9e0990de2ad4f0c889b15c2cc4d9b2b1847986ca853d99166b59760d2b520bb0992f2f0b52ca85e5910b31362847315c81156166284132598a11bc1dc848992acd960c2f2cd9831836cc644bd868b362d25e5835b40f2345792de0a353c4d868956c1b4a0b3136285b306889959c4795e0fd0a123d7b17b59cc30b099960cb497953d9551cd5)
(k 8 13 0x83136cc8c286184796a5785a99530ac38588cd1861672da3c89b11e5ab32b48c39a50b530ab18199654bbb6635616accb4a4288698b6256953c1a5364c50fd614b6862429dab53d6952c58c33263563334204c28b931a62569061ad216a29c6199aa580b565599334254c286199a0f223cb55a428cca8bb9892da30e5dcc1967312caad214e624478478b75b56f4254758433414ec088f34aa385db1a668d961c2d49d17917916a538c08c09796543556d51d090b594e51c61429d8b0c3a8e5ad616f43242846716a2d629caf2156906c96929c3025a4a76342d253b561613346c96960d4b5242be62cb186a8a716ac38539a51a52d56b5a53d))
(br 134
(k 8 13 0xc4b1656430ab48508ca9b20d55ad69564d2ac6177564b78b096d1855658d0ac9aa2b2c6ac62da1992941060d2754ce8f2caaf21b5312654a51aab6ac67e80a751d9d29428c448a56542de4487914a26e284558792158508915e2ac28e2bcb71563c9aa16d1e46482856329e29c5989b1e4a565444b3a3c8b1ada2dca50528b71e4956942c6ca8831562da33a4da8e284b7b2a3c9aa7e83f4a516b18b29e428a561425452b4a54ad235631ab085288f51c6ac35547095585bd03698b295890b9ad2136b682945094a4c870537355952daac9850c90e7b2a4a84a89917a6aac2b7826595028499654a51832da31ab79aab1a12a0852cb194156429e5058566418d2954127a0d293218d614caa9eb8aae1712f2c2a967e853cc514f654d90294c2b0e18aca8c351c5e54b0da94a14aca80792bcc594e528c38478a551c1e4cb2cec299a085614ca952a08d28c50d592a625950b91890a53f4a76154f5a531)
(br 158
(k 9 16 0x2d46aab214a4c46aa8e316af81aa618d10b69aa584c586a9592c2b7a82668a08d106896b62d5f3f40d50ae1d479092598b59422e42c24785729c2b257cc591e4c5ab2d4af1490f20b8a8e57ccd1fac286248f0831724c5ab14e33a28ed58a71fac296a3166ab0e0b531ab885a98b0b52e56907e9612a41fa528d53645c8d282944a9fa33a62cc996ada8b95a5410dbad633a0d3b7eb9aceca8585951a530ab58655611a535662c69cd598b2d4694a55bd813342f4528d536417b1b2da9856f45cad2acac605ab2ab996901d4b314214ec595e1662842d46e8a762c9d5ac3023445a8a75ccb38858bb14eb581372d42ccd167d7305aa16b58a702f66e83d96a53ad6b395e33a5ac3542e4b56556356433e30cb31061ba2845a9363465ccbd86fd6708f42d8b0b519f62d832bc14ab6b0e32a5b42e56958d5f4e4099244624a113a6e8cd05396b4445e862d6b1863444c9ba0c5abe5bcc398618959cb7a82c286c9410d90a10a130d1133414eb1b1657c4c8d6ad66c8c385cade0d92cc5cb16dc82042bd6f0d9156b194e06b47d14ec5a62b5813253966619423125bcb1a827e8b58b3ac218b29d111892642ce1e4993f4dd6549501b2224fd62ca494e3444c8264d9312a085ac14eb5b2230e5c426d8b2daa080b1b1657cd96b591654c29fa3c826462c4c94e32d670ac9492722de59d8962c4e44cac65984ca626e8c493104c84a97136429cb909911e26c539027eb2a5094a0af59cb785ec9b1672bc5ecb381b2ceb22b7986ac860cb4abe21623d6b0b359c10626d370ca9b25a4ac868a8259adec581423b88f42c3223e88f1665d8564d118b5ac1e5416f47546d4ea86d46193ac8ab20b3142c883bb2a6c9855bd6335551)
(k 9 14 0x2bcc59925a415eb397931615e62ca5654a718603445a8a723c50a8e578c498752c5e45e5b51792d46a98902cec49b95bca92f2ca82f4c48d16d56958c28cc59690214bd5a5951aaa8a820b1b16c198908318d2f22f267cd198723d5f14eab85e4654bcb160da32a68b6ab1a821720294a728595204618408a11866aaa29c82d2a38cc881544a728203d95e26d95544b195729602b8e6ca94b62ca70c4ac652d412942a45e8b189d52cca8b4a8e55cb54c46aca3816652992bc82f5691322842649518b2f258c61cbc92a2b81e4c90795a40aa5084c9893741663cad2ca857b0e5294e08f2ec6a4830c92d2da8648a56242ce4189b51d4f05bc375a9654c492a61830d632ce14e5dc2c6bc95162454414ac09b52d2bcb2a10a30c6a9a5685570a72a22f2c1a969c8625793420bcb2a2e4c4ad2a7858cb49a729cc18b8b561875c4b4adea5813630d712f2ab8d58a7186312655990c19ab29db55a54717919114a14a50b12169142538990508c88f253899294316b396f1a9644142538c35a495655514c585)))))))
(br 152
(k 8 13 0xb1812a645632654d03ba6a2ea664991b2a08312ba95236458c3656b544a3826551053991264312baa82b1a9a52858ca39568882ae27cc5987204755345d4a88ab9632cea692a2ea5c4534ba8f2544a50ba97d58c5ad512ae27d35050a8e53cb3baaba82543aaeaa79572de5d53530426ab1b620c3ace58c9501dd6f2c6858b79469aaa2c48b898d03aaea5f54116f14732abaaae19d6245ad952faa8b324c82654d1630b896762d4d2945bc26455cb78ea285714d413aab9672c612a26455cb1967295110cc97158d4118b1562aeca9714d427c0d2264951572ceb894a15162d351473563aa9aba9b20265872954d4e4c3)
(k 9 15 0xa127214ea8852d8b30a4f49c8a0ace26a4e47d6f426a6c85349a975284c904aace2724f4a09423485050d0d526a50932191534ba9352ca2647d6a43529e8c58b2b22a885954b0b31421f4b3aa23524e4435895342cea88c5a9a5953d61c2caa89892ea0ee29c3f9322fa1422ceccaead386ad992a259c0facc9672646cae21b24e4d498d1b56254d504a502ccb38f25287d544752a2294b387d504a68a09515bc2a29e8a887d0d3adeb3a82cc82e6868a52cea69510b392a2d41844e94aa0b124c89a825452aa29e8598c59672942949d14218b1425bd7516f54495504d96541215344442bcb398516762d710a55355118b0545a729ae08c3b5a07569ca69676257507529a6a965504c90a71261f424c538f215f316498a7285395b41953654106a4ccac6a08a7294175504a89568881872e252aa22ea5954129ab19860c3b0a0a5051b0e3a856956538295712ca61adaa885b5875340c59775c4a69836a4ccac616f58c6756d5d541324cd01f4b3aa24d4142a894d13ed481fda70a51ab2ce5459550428d356249914d0d5ac65946254d50431250a6a6c805b58760ca3030c5298b6a5756ad210668c497135252b56b1a9a2c628403bb5652b523523e8a15c53505d466b56b896516509aae2624a68ccaead5ac6a0824c5394a26a62c7d2da1a75c4334744a55d42943ea6a34e60d6d28414e30d11057ada0f630c4399a294a359d5132418626a52aa21833229094102647730c264a5544c904caa24d40fab2859d652faa8975505993554f)))))))))
(vacT 99))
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
(vacF 117)
(brp 157
(up
(br 92
(br 159
(k 8 13 0x312b38b151c59c59d572ecc182ce578b117ec185e4bf18a5da721af2ce62d831672ed410b5b5a0ab9aaac9410c197e59c55c60d69565395b460cab8ac9832aeac8bf61460c26cbf5e434c5bace9caba728ae94105898a2ceb685f967575393b41892ca588c4834cc19776945998acc961595674e459c3ed7f0699d20a71f6b4aceb080c529c5aaaeb3ada18759c749835940b360cb106b0af51c5b859b062d231660dc330e53aceaea527e8ab9590bf3260bb336b3aae1852da588698d89a1325673f55d18505fab2b68264d2861d6b2ae59b2232655d85595510b71e63a54143430a5fd652da2d234eb686c8b5029d87664fd5956718b0c516ebc8bc98b0c92d2c196204db06c48c19575b4bf0c51663662bc3f8d31290d32c4a76fc5acbb16934a1b25b8cc9a53122c4c50b70c5162364b33f58359d5d0d9855c5b94efd834c7f06cb5a34e5dcd298b3f4a774d6758525)
(br 135
(k 8 11 0xb6a824d56313527a4849cab234e4e4b589a8bd9714f5d72da655892d6dc89e853a1a428f61fa4e441c9c8fd214b360d5116d2d2c496b2725b55b06253d41c2c49e9fa1851a75e4ad9629caba21a3a43556934e5c4fd0b358cd518683a7a4855161c2c6b096d282141272c183bc5b8bb1a66aa42aeaee03a46a88f34c59ac69e93909c9814d41aacaa7a06557b484d5435595fc0d5575391612fa575350ae9aa1995b41aab6aba9a8ae8a896e86ab221a74814e2b2cb8992dc34cae9513550d48557)
(br 191
(k 9 14 0xb0a7a4d41867e86a8c49a559d3d02bd83314bc86953d18738e6957d59d255a42f29a9852ca26a5f8b28cf9791da61d3524a7485a4c2a4a595674e40df96a355954f4be832a5a8c14f47293560415e68c3556b4f45f49e8d5ada0d66289b1a6579663240da68c5a8d59833957d034cb56253d4dd255a41661695b4be98a9285f52559d390d54855902c4b39fa9482bc608b71a66882d4af61c33e30db159c74a7a2c207995e314b5594344c38d518159cb0861cb5167345694f40d12bd6502d43595e6aab21e63a47eb0e86a42a38274728d60be15c0d55e56d1da4d97616d6644945e8ed21a538e61652da908ca8645650c55b5873f4060adaac96a9a82d2594608d656c4e8cf976748cc8b6982aca4a4f85c52526a2ce2fd6d13917d25218a909fa2ca5650d0b097d3a4aca6ab189c8ed0f119767cc88b68b5565351692b21d21d24e98a2fc6ca4acc8272be93530c5f8be8b297d4e419f36266d7d32a61a52b3830c5fada24a86ab272825474a4a30c0c54e4b10b29fa9094e15949430d3526cd31fc4e4868b395949430a5f53924a2726fd6713916949486ab227217d4e5350b513a305253a414e7ea426282b6485872cc2b6cb94717e5a8928ed1fa609aa10d5641bf1863fa4a4d495030d5b4d465c3f4beab6929d22ca0a75950d484d323d57)
(br 119
(k 7 13 0x15e6ecae8354671292a22f2315212bd83030aaea524859327a27ac4af6031561485471351352da5945f82dcfd1da74a72ad8ad857a821fa2d63cd9f2c40359366a9352bc41c7f2fc4a44c8654fb316b08f32bc4b99209762c50857897132629a616b2bc4b9aa90ababb830d3d1610e94f44f559282b19210b08619d29e9355441fa3f85dc5dd612bc13d2bc4f9fa3fb5627aa382bc136838f35e4bf1814f55b57537)
(br 95
(k 8 12 0x15b26a19f5e424a3549b2f64d4a15742ec39441c5b9b23f8464831253246a95eb38545071212a226ab18ce1672c2b18bb967574a8b9e2b626aac8b1823dab5ec2f21fd071e623cc5a6aaeb3e9b810612526c419b2136728d6df9672ee2d49d16a3057b2a22f65449b0d916a9a87990718253b7e39826aae8928ad16e869b20928ad26adf95b574a89923f81354955d274a889a9b239421a5749915127c5747695124a1da748ae84c95120d0d26cd52ed57)
(k 9 16 0x5a4b127a09498a62d5d5dcac827a62432a62587495690949fa2c53956c10a2c5252d624a9cab212517b3548d0539e623cd305889929cb588f03c8951622b8c49951ac20cbb35416292921324fd03ca721a5342664950d0b16694324acb323ca4a0d54e52116262abab38ae93d0d11690d54f55d2a2c499351c4849e8bb09b9475749c95136451c7f09eaba1faa395b61c5746a89a8598bb494a89d216a2ec3226149916a7e861d5d2a286a42ab84f5832ee13d5847e95124215b4d4312bd9634f45dcbe8bb2c690aba9b8b189cab60b307b70ca0ad641c0f618c5ac478d6628868e4ad6358b58bee188f3f43ec494792dd8309c92523c664a0ad641c5887ed7b5dc79b7e16a0b1495c3187189162e19faadabab382ce9481aac496a3f53d5741fac19a3485472bdaf031495574a38ae8b155c4347e8aba6a1fa6484f4ae8fd3644b85749ea0e5d9aa3c8748aba422ba4849cab2062a4aae8fd3242ae9a8929353147e9b24e83555d1572ba5652515715d565351252d69e98224a058a4a4d49eab617b26a6253d5745a4aeab28385f45a53d21aac86a9950928ae5acc507b19234c7f1391252824f46aad641cbb5746243f44949ea0e3cd692d64e41ac5886a9fa2d669abaadace13d1a2b48798d7b2612a4f507575472bc16c59cab82c55726c4942729a95d3144d4d516c57016a6ab129ea8e13646426a5a96b16707eab6b482c56726eaea4a6283f46295b59c58caea6e0c4a52ae92151cd52bc15928e46af62ae8c84d41fa575290fd4849ab0e036a525649b26ab196a2422722522c4fd1e44e56325c4e4ae855d594949a93a629862c62d25755b16316924a3f47f0fd1255a40b679abaadace24a1253f49aab65744d4ae8ae9353f4254748be9692baaca4a3faae16706aaae90aba1fa3553d51cd323d9f))))))
(br 82
(br 155
(k 9 16 0xc49a25e453a9a0395ad2cebfa9ab282f29ab1a17e4f42c45f93d634d2a920c317ea485fa6a504524a0b260ca96509d6751527aa4afe7483046ca7a8381de6a9655049a9fab1856d2529a159344bcb7a6946aa9a3f46340d52bdab1caa6a2a0579aa30c68b469e8d48c19916f435657b12356bd85f4c12321b22bd89565255fc15ea68fd14d5045ed3d24a7785d828e578bf34461864d7b5054d057a9a3f51503f4d523c7986a8c31a2bfa7a0be98abf95b17f2f60fe5ecaf05c4bb5ecc15352567d6906aad21690af1823457b5fd6513d1da2c61635fce91e6b2a9206aafe86ab29085043f43f53d24257b5e0d95044d4355411a22789e89ea825785ed4d30cef17b17b73c58dbf2fd5119711918a4d4c30605252a2748bca4217913a5a436462b32304bb67c9f0534608e55e4bb04e8e5534b4ab62d22a25a4242cdacac286189ab2a49468b0210d564b294d1ca08694e3b468b26a8af2df8604b88fe5ec5ecd1976e797e13556432aa69693462b26258d14d2b26257909f17eb297626a19b59cac86f5195e54d19134a36a66c654d2ac62b2728c175414eb18e56ec304d1595bf0e907486089f485bb594366cf8e51211823946c8908d91825383947f30dbb565975fd57)
(br 134
(k 9 14 0x2a58909d1caac89e831223caf3f5410c51151e2bd85c4c495e7ea9ab182febd9aa312183654af0578a76fcc1b0e17629c625bf0d495ec1ac6a6a422b229aad82ece90bb48462832a2f976cf8a727c0c52a45da4239414edf8b70c496ead8628e90fe5da9a3223a53509d332394bd872868966cb8908d11ba1213446496a538cc8e50ae5dab2bf85449d1513942742425449d3145a8e51fc1324e8ad0735fca704185a8e526cd50ad13a629765faae0b3971322a68395955657f062afe0aca2a39478afe67d4d55c0d1ab232ab3a9a578a685e4af5941b9654b75657f018abfb2a5486bd890c5192bf95ec3831464b0e152b297905bafeacaae9085ec60daf2bd5151c1213557b1892da15931230dbf16e624578c314e90b0ebda9a56c18a6a853430d412c49e9fa3a5630bb06aa7a7e86a9d227a1322a54d2d63a5875445fc624a89d20b72d432e5d8a75ac68ab21761a25b8594a89766aa42aba1e0b52845f88d13605a9362dcd56245b4c516b0264bb5ad892da0d53a565031579336ab9830d11ca3556b565510fd4941912ce7e8e958c5b87e8688bf5ad515040b3af2326acada2ce58c29c5d9810d12a55721ec4a2a1632ce5b4c9058b12694c53c42b25e583068872af2c998755c3a462d590ad60d6b54416532a64a821673245b8c5624fd5353f)
(br 120
(k 8 14 0xab95128e2ae51c24a22c9a93a22cd51a22b8bda8e47b3e1352d455d2512560cd595b28e628929a2378a38ad8adaae51cd50c1a9a6891ebf8b68ad9415349aa1e1da1412c4fd0d58d60b598a3446f162c185fd8326ca3a9a0b4b066ad4d4953f1392922549a9250a12425a828ebd941534928a895b3f49a9660fd24a4d4b315a648b492108cab210ea69ca494d10ac9211620c6b069097922c484d153431a58a6a16959ca6a4a6295e1672cc136ab93e242564b693543c16b2da5fcb3b4ea68a6a4a9f816259d413f41663e8b54d42e2aba4a6483f56b2825e49a84d54d494d900fe27c6b5349a80d6bf90713959c90a9a4d48b5ac5b4909da16959ca689f89f55d25314bb1790b18de2bd4d282139314728b495749456c0febf88f55c23d634d4b1017f2f4c54e54d1074d55917f064539534fd1572a29a8ad8bfaae929d21da147534fd484c3)
(br 106
(br 93
(k 8 14 0x2f63d89e17f564a88d65781f97e0ed16a26441aae2825788a8b2a4a9f8484b69353150f092899106ab8368a69fa484af0aca2a5a4a882545b234b49511b45f2fe59c469b2a684d9a51ba5a539314a8aca16a282b385989b2c45fada9f8484c52b213d2dca89d287b6a083136cf8bf95e0b72fe314e943d7d15c1692bd6705f08d15c17e61d6911a2a2838242d78d62fcc527d5715b1390838d616e74aa2c38484ac93e32a2faae87b8613659c59c83115122122c695116a3b81f82344caae2b89c95124255c830ee5f83149743da7)
(k 9 15 0x9d1b45fcb526d8315733e5a42ae728b48ce4dab61495dc2b6cface54426a2fe5ec3149b4e49093a1066085b519136728728b51825455b55c6b0b512a16b3448383456959cbb806d5a4bea9a4f48f51cad9061422b4628628cf89291531418a9cafe1693445aa8e35ab20fd59ca3a7a0dd0629a2a6ace5dc2f60bdafe59d59534d12f2a3a423d82725a57f1690a6ad69cace3580d6508953f41622b82b29c96959ca88d66284953f3bd832b614d5a4565152a24f42cac396709ead25f57f1875352151c8b2bc0f623cc50a69513f4908505632b28793a2d243c7e84d88515ec49ca1212d22d44e4634b49395ec27262ab257ace17f4e4a88b29692b2bda1e1211cc24239b320e52422d4bf69d571ac55c5449d1692bc0acb9e5783f4b495ebface15924abf9a7017c8b5ac3645ab2a1b292b9e1b22d45f9369fb061352743388b05511615959c4e49aaae4eb3ecb8ae08f55c27a2c45a91e8782745a97e27c9b15ead8b495117f3325f521026d3d2d49f2ae29a0b55b42da5ab328aa7e08d4842ce9093a27a55c2b24da425a91ea39661575fc0faa08d105aab25449c96b2823a47b1632ae45a1e59c11527a15ea694958c6346dd4d4e57f1de07d5b58931a166b28c6ab25451524a0e55a4116c49220ef3a4d95342ce26c4aa82544fd4fc2c65357f32e12a3a56b0e95043a4628b194d1635fc8f0c51dc8b43c21e4e82bd671de2d62725357f2ee878f626c2f60c55c1a22d56327208b5f5575fc5dcef1592724f44e420c59b0e5dd4143d5b15115e1fa14d60d3d2f62f2909de14d29213630e68a7ab48705872b2187344bcad29085348f242abafe1a22d53f51cb7))
(k 8 13 0xbf8ae9c85f9827682b2ab94d3045aa4a17f17b534cface2d22a460aae0c15354745429a588464fd0a695959ca3a2a0344b1535674e4af0a694767c8787e95e15e5f95233e55c18d59ca4a9a24aac93525459c5645a5791572d2a6916588459d22fcc13142fe43cb31572fc15ea6833ecaa7217967d150bfa7292ab21f65e4aca9a4953919f1395fc5350f454e90ac87f59caba9a4d53907f0bbaf256d57454a897e6282b6b39472bc55cbb97e176624acace4e4b195e2ae5fb3e31a312524aca724857f0992b205ad7b534ac93d3a4bb18a879ba2a222a608a89e615955d2504796767c59cab97e2ce55ccbafe43d393444fc1fa0d92dcc6ace15e16e538d28d9302635835ad3f0dfaf663521534092ace8aaf61155353f56413d3f4c4874ad68785e4b8a9a3f44556b4fd5162c9d)))))
(br 72
(br 172
(br 159
(k 7 15 0x16116d394077b4e5b89f17e2ed831a6b59aa06145b5c1314b3b060c517eb39766aa7207d9674e4ab9aa94aba0f12c2628e505fb060e0ad6d39766aa9a0e96242dccfa9a0bf08b2dd8328e0b51163b8bf2ecd545455cb08355c12fe698a682ec628b117e8a9aa22a79ada3060fb64d570c8aca3956b5450d)
(br 135
(k 7 11 0x354748618b758c16e2ec6e9aa435515ac26aa8a0e22a9c88699d1d2435631994e41d21aa86b2ebd86aad2b584349aac60d54557b5e462c6052108a96e16e3bc699aa1aa34ce958c455396557f0618fe1ba4543650d29c3ae1912f2cabbebd83544e979182efb261a63744357b3663546fcd9af2bf9760d54549a82ecd516e8688685ba2a4d5bb65d57)
(br 191
(k 8 14 0x1cacaa8e8698b01bacaafa8a80bf5e4d51d29a90d4dc83ac60d1afa8a81a6dd8c5a9a6a8395bb166948ce97d17d3666986fce5464c4a6e92ad203156735515051c5daf66a8f343458cbd99f03457b655475352113519d4946e8b2915058b6e73cbda4ab3a7209b68c0dd17c4d97624a26a9490d1a653b7e2dc2527294d0b74348aa8e37614e2edbf1bb65c21a2d54703598a374a71cc9f029c7296e2f4d9053a1a3942fa4e86c8bd4dc86a4a6984089ab323944e8434fb12926c570264a7274162539a63986eccdbce21a495971256fd373147f0608d622c182cd8e613622cbc9a11e48a8d9182625a333e6ccbb039abd91a4d44c8c50c69994d4d943424a6291926a9b84d46296d354608e510230d296fcbf06186197e6285a89d1f609d314c31ac3149291521a5381a686b7622a354beb3ecb82dc78a1a4554723d57)
(k 9 14 0xfee9822cb703ec6b1166295ec1ace16168c17b5745ed252d6d38bdb465daae08686a90768d4d5ec2529c92515d034aae98a6aa9a0aeaf660dcf4948f0485993166a8f15ac2340d55a4793150759c4345349284e57b41cb595e21a3544788388f2bc106628c31fdcf00f2caaf6628e50235a720c4d82f93e3325ecb3af6674545791e45e4fb1acd50d916a18a1b24e8e54942344f89b0bda426345445a8e55e46b3550d55c59cc99631851250a6aa231449472936bcb262f2464c49b359c6156355d372fdbf02bd4d20ec185e55d21a08f434bca9abd86fd0710d27224a838f33148c8b58d3115464359aa49422a6aad624a4e5071e637ec598a57832a3550d24a698ae8b19212ba22a4947d6545342bd1517d495693148f59c17656cbe98349424a3cc69aceae92113558d370ca98a51c5e8c105e97d17d184b498a61818a598b5184b49a608d314366624c298a4649a86c8928e521a4a4c51fdbf1352321322ce6148d167204c52ecbf0ae862a4ab4835469b7e65d6b0928c54dc868434929a6caaf24faaecf858d352ba0bdaba6aa8e494ef))))
(br 144
(k 9 16 0x265615942fe11e77aca60818651cb5182b29d22ba2f4252ae96a094aba5ab2a0ed2525ab0a19d0fa62cb68be937316bf9821365e8614993162bcb696ab29fa0bd3cc7e8bfac25342045a9d286811a5baca2ca304ed16a11927428e264b70359329c97a8a9a20ab9872d65742fe2fecaa6e4c88c97a7eaca2ba16d03caf2b0997654b2aae16516561c5946ed6d655570a391e3061f64fb5e31659d9f0694fb5dc5ecc1a8e77aba7ea5204a57f5b42c24357f595572a20779614a4fd055cc1a5259da508f3c539574ed074b423562325a4c196559c60cbfa8eb090d047aba584b48b395730eb687e8e90a2ca98916278a9a6281d2a6ace139292588e9061b0aa6afa18532a3a462a9a5750d1512929b8ab85e94d2bc55cbf14d1dabf818a769d287ac26e817f23d6513654443cbf96e52597055cbb9676255d0ab93e2d45eaca2aea6859d5d29a544af062aee5fc2c25453730e5fcaf6ac6b0d10ef2ba2b89b04ea1e45859d4d2a208d2d2b3aba0d12d618a2dd5d59c8b0a8a6e4d95ec18cf82dccfaba5fcaf17e34e2d6a895d43c18a2fc5babab384b8a88be09b574b593e0c494d2ca4598a116a889b2fd572ec0b2b0e5a8bd23c4b82755d0b4936c393e2ba14923c5a4b29a25e57f0b0989574ef2dc30e5a4b51612d2689790bb9676246a4fd1bd1ab5dcb3ac21bf5a461cbda922654d574af51c08f55c570a491e0fa4fa8e28e5e861c574a69516fc6b0e7ace4dc5357f09b98a3f4a88ef1ec4dc9b60c624a88b296753423daf18a5dd5d2ceb08169312628ef5747b6ec624b496117a7997f51caf09b9572ce3597e0f634461cb388797f292cb8ae0b513aa4860cbbaba61caf2ae30ebf80c560d61382ae9dea396e33e2ba5fcaf17e09496916e57abab38a89692ba8785acbf8d632ecf84584c89f3144d97e0d617d0f55cbb654d5)
(br 116
(k 9 14 0x1350a89da07eafa9c96220413ebfa6a5d8a893513226a5a97e076ac2b284e8f15342fa2f25a537535150b4aae312162b4a9a92817d2caccaae92855c9faca1952d47dac27ea520bf97756ca6a720bcb125f5634544dd51094afe61416a5f97f58411ebea2a17ea88f155d353144342745f8fb059551434995342f69b8a89852c2aba6a6c886845ad64942a2624a6845a928a9252745fc8793f17f21e3bd5b28e5a8116a696e0ee2dd5105458743ccf9691352a25444db2267d952d2ab8ab9514dc9f17f2d20ee62829a9c9612d2d288a969624b70ed1325a5514fcbb09a9164349282649b1061a567cb19511571ac8b5342c4524a8845af28a8a6a4a4e8398ab8d62aead96a08b2c65453508b08b5ac5f4b4a4a628ab93f2d24d9765f9aa0588ad16640ac217623cd518532a2ae4fd6502c5a10be9022c4b598ab2a727e8be8d51daa685a8b082c56b1dac0a9a1aa3b55143419f23d632fe272bb856c2b6b09dabf99f55d3516902d2b59769fa9a2fe1695359f13536557494d31572d217d4e4b498a1392b6ab94709497d22a5349a8a69353c557314292535632d24e41e24d83c4c51ac16a3c4c523d571fc1614d494aae14d49569055d5b356b08a68588a116a9a9e21fa694aba529c8debf89a89b8dd14d434d90468dd55c3755b2d4bf0b2a725444e44e55b2a29a9253bcc3)
(br 179
(br 159
(k 8 13 0x5f05f13924aae858a9a7892960c4a5472cc1dc3646a8c512a2c583086a9a1ca2ba7ea52a396e0788d55ac79b7e0c51aa4586aafe1ec5bb060953545986b07b0d6e1a8e578a685fd65165312929190d12f25954105898a3742dc9d5356106ca9a5050d0caaae2dc2c4b09652722ae2dd5d1955a4c51650c6aae5fc5ba4a68a52538b09291aa0d34945b8c51ba079314d515c125584aeb4215d29a505a510d2ba5359522ab18a08d2ac25356b0e0aba1aaa6b06d39760d396e458a68d99252d6ab97614d26434ebc98a594b683141792d2a698a3f9165b8f374c5ac22cb760cbf)
(k 9 14 0x8c85a49295d2c4c5016294aba1629c969314c306555753424a50494ab651d5d0d524ab49a609b979594b0aae2d216e2ed574a46fcada721192d24e48d15722a4e4990a396930c5b8a725458a9a067d255a4165314b14e55b06096325c3145395b61d4d0588c329c29a435b905998a58ab6ab91e1572b40b155d2503c4ad2c53934c2ae58cb4a9a29a4a9b21694a42f54d1392d25841caaba522c24e4b4a9a3c831218694aae0b49ca618d32c6a6b7e1992d2618d32c6ad962628febf82fa7e858adaa087886a8f118247a9a29a19f30636e67d7f56c60c2ed9f0589aadfa9a92ad22fa1876245f46aad2a6a2a0fd2da24a7887ea52ad85fccfafaa6a720b718a3085891a07b5ece78b71fa41d2970c1848f60c38631a2c48f6ecb58f356c70c94a8e0d318ab58315c341c3544a46ab120d5704729811411bb4a5953f45ac479a6ad87e94d51d9f06e8c512c354a6ad229a16629d2923411e11523d69314354dd2c411e928d516924a2d29498a12929aca9fa4ab7eae95e2d23941291aa92b3e0c562467cd54e4b1ab617629c10d365a531a0d56251558c2f26282f23459f15e628b7355390e19aa5fc0bb314d567d6953415e316252c1b9e3060d56fc5da0e3cd7b234116e796e38660c23c9c90716924a4e49495edf894894b061fdcf0bca9a4e49495b67cc55741aa3057914d5ac1322524098a18a6aa4a1ca29a0c55f5252ca4585a59f0be98a5b5252edd314e0c50c146472a9a1812d28ca4a2da16920c4e46b314d514d43416932a62a4a13a22c629aa2f60c52b47f395296fc189535af19b072a9a5759f4dc1162ecc52da6a8c496d4a55b55cbf))
(br 88
(k 9 16 0x15d2d2628d509cafe8387286a8dd18aae8b1a2a5a53716121a169584574b4a52628d54fc2749c8455193042d65d93f3f483824a23d6922a4e57f17f092afe478a395d2dc4595e29a6245350761c5749c94d14d2cd0f0928ad3c43f492a529f98a0a393718726e51c8f3144dcb19de0b49632ba778ae27ea396e2fc8b09f27e2d227ea09253bc4fcb18df97f27e92af24dc28e2c95d53569097394af15d0572bc2fe2ba7e5f93616e2fc1dcae96926cbb355831150bc9814fd4d17d0d50c14d5490d52fe614bea9ab18534c530a2f26a89c847a9a41d63302ad806a976bfafa9c82fa9c861b12b1872ad604dd8d1e262a32bca9aab83129b84657d252ab818a6a88f0ad3c5c11892f64dce55352522ab489f851caf64c60c8795b292b5828e259692bc2bc5984554d51c5ecb197d4dcc523c17e3bd770d58c1332ada6e252a39e617e4dc17e628d31fc34c46976069a52bca8e2d208d1ca5a5892fc2d26291eadaaeaeb3e0fd1da598214fd1dab285ac53a7e14e26e584788fe4345fc53a7e13629c9f55d2515d05990d5fd574d40bf982aba6a2725751513562c2ba4a85fc7daae57535584869ba31224a5049aaf213758c6a4a398757456d390b71de9fb562d627e51c879a60a0b6e9f96e2fc7705852526a788949fa45456c478a6af29cafe22a2ca3e89b9792ca2ba17f26c5fb82a6a4ab48c194705722c418ab93f2fcfb35591)
(k 9 15 0x544bb20e3f46081fa409762d65fc7890721e1e25d97a6c8304928929365785351524a5b9a21792c25a415e4fd6949453492a325e8ed0b4a4a17d2c2ae9fa9498a1e24fc6e89497a17920e5fd691ca4d8a38d3a1e4fc2ba5449f15d2a2778b494d2a25750f27e3d82baa09252a27789f2fe4fc9b2dc4dca885a47d0b4aba92892a6e578a89292d25050f0574a8969292628b71dc0b7312ae9512d23b97f26d3f2ecd51690305352742f2359aa15e395295742c20d62f2929aa18a2bc73d3506b1766aa52ae89cafe8381aa5bb4e24a4a55d14e5b84a4c53cc6aaee06aa4ab096918b1b25a54d5fc3646e8314ad18218d2d2629aa5dad69f8ad8bdb9e6fc0bb354729794d5071e60f22bc5e4ad9ca92ababb8355630d59694554d5fd370354af26c4e462ce7aee838494ef0b1b7e5fc6708a94d5fca895e9b85ad4d0234b524abf96e0a6942928ce4d88b354494bfa522521366a85e5512daa6a1a9fb0655c0b19695357f41c1695fcaf1772fee7a6e2b66cc4343046a9761352ca6e8264dd5f4948458993555b6bc14d43422cdd1252d66a976e789290d0a69652a2869a23742d6458fb0458992ec24a4d4812524e9361694dc4d49493a2d26254d234d56fd57059a4a4341575950d22a6c8b290d37405726d830b5aa22aebc9766aa7ec880c56953f05da7e0c4936928d58c110718672af69bad2a683549aa920d54fd4d58c179315251ca2ee6a81e692ad29bab60524c560d6b0839760e54a55b0bc9e641c3f8e62fa6142ec3faf20e54a55b69d771a30799ded58798fe3465d81a3495076ad7b2c613614d31418922cd53bc5e472a6a8384e935129304f356d375745a45e54d26a135644c288caf210d36429abc98a3fb7e05e49b4e4d525226e4346145e5893554d0ceaba305352ec5349a829a31539624312aea6a6a8d28c4aba4d52956d5767cbf))))))
(br 97
(br 135
(k 7 11 0x3c5352724545948aa9abf95d0fd5a40cba6ab59695245acb185dafea68b5abacf89c96320e1394d48a90d5fc53423c60a6a455575642c2628b595915d29ac38234c516aca9da4555723cbb85350d2dc2346e8bea2a60a4220e20ecb96108f0b75348388395965cb0af614d1fa674b09af06c9fa86ac61fa585695fd3d)
(br 119
(k 7 11 0x24a17a56d295a459456c74856caf564c54e45a426aad89ca921e22755d67c315392bc72854ac215b0fe9c84c8b75749d2fc26ab18a49610b556d393a430462c2bc608b51e2d49fa90aee0fd2c29e85fd3d5a4a8809d3145bac2594fd0535cf23c5baf690a8e2ba58465cb0ac662c5457b04f50729abda8e05a8c141d9f1072c2b183f8e954467d6956d37)
(br 191
(k 9 15 0x4e99f322a693703647f3a43023c4e95641b29ea0e21a1a7654dfa9a0f106cb1286a9a4f55b59d630f127a17e4f4aca521251caa685ed254a427a7882c4fd4a55b59c15929caf056a9a3a467cd198b2b26ed251fc0ad24a3fb6edfa6e067cb12b262a9a3941852c4b68953f52909ba9a565151371e241c4a4fd2c2187624bd9d29ea8eb4856d591bf09b56ce905395b3146e8628d606b11c5646f0bd8d639962578314ad8b54a46ad612fc13a58dbf01762bc5ec8f08f1fcc56fcf153418aa68594e50b12ca61cfd4a55b59d3903589b68c1365d84da6e29c59c176928c15642ece94a5bf0b094d6dcdd99f39612967ccd9bb16e252b38789293a45756c3366ecacafa58494a8e2fa4d433a94ab6534a399102d46b314458d31290be8f166d2556d67013adf94d4e4c509d1a62d4604ccb2e9291556419728e3996a24a24a1e29aab651cd33a48f05688f6ec3c4315391291a312515c9b1f67e8ad08b23d9f02d2dda4a15a7881fadc98a13a66ccaa4a1cab2a52df81af494948f123cc556d6704d97d3948a822a535a33148f04d86b3149a93a664729972f64a85ece53324c86fcc523d2509d16a39416a36472b766296eac826da333623c12a2b45f11e26d631e20fd2c25f4aca6a0b52546c89b4959909b08f1e226d350be91e3c52534ce91fc16e3989d0c4a9a56413a3952546430236472aca9a809a9995649d3153904e48f15ab696a395296fc16a275611252ca5a4728b54a55b2fd57)
(k 9 16 0x4e49d45456cb38b497d55d2505a8ad1fcad8ac85aab61632ae574b496a2b82c8feb3826aadaae17a2b4748fe9b8454b496a2ba56cb49fa12aa695751cd30b4a8e4e422a5a4d30b19574d42f2aba725a4b53a45349b9470b49fa4944d4928fd1574e47d2d42d27e92529a4b96205f5574956928e2b651cc682d27e9252d4b157411625c4e8fa0a3afa7eb521fa31a7889d6554d59c2723c89c91634c1e29a93908d17d4e48aa4a4e8574b4a4a4e430a9a92555ca396aac98a19161c31211a5a4589774a421ac48f6e7835a0e5ad7b09081ad074a4fd6555d13904796a15d2724796b5ed2520eac89081624798a394f10c8af623d0d5356715d06ed5d2d2bba5261c4f423d676242ceae95130e2b4478f15344f4a8a0ea38a38a68bd87e97b50411e7e9074a42ecada4aaeace05d95b5756717b2b658d370fd51d3d07e8b71bf176a6ace15d2ca584b39fa0beaba5958753547485af0a38465250ad1427ea52b3862a6e0314fd5756715d4ddcf0c397b5340bea726290d53418d15d2c569314fd03146b6fcada4ab38609254dc8f04e4f15349e8358d4af6ae83583146b3c4bb15d27aadad62b61953f418abd8dd5649a84d5374f55d15b2ce2f6aca720159494a68d662b7e0fd4a54759c29a7e8628bb4949eaf6b4a0ecf95e06ad9f574b48d633ead867d392c6049581272d3b9e5b857823cb595ebd815e62aba2ba9cb9e21a23c7f6fc53858c7f1392bacf8b756d6719f2a235e7285349a9512755b13519b494bb9af2b6b08a7065431456aba9a85ecbc97d314aea4a4e8b49592d416559cad3952955c14d15a4589d1caab85782d48b13a3944daae41d5b0b08c5234729631a759cc58495571acbbb9e14d2324d4a8aae09aaae5a86047f2a4e90b52b613a395572ee928ab95141dbf4dcbf))))
(br 87
(br 172
(k 9 16 0x2da5357b31a628dd0d10d099f33a304c51922fa68c58859835b16234e5355255a45e56313d21a1aa584c5ad610d26a585632f6bc84349a86a8f2b1860c5d9aa375210d517a345396550f0bb0b50bd8da2d4c560c1b331460cd5312b4a4a655b705a921654bcac65ed7f13900d6bd9aab582d292b665ad7f09c89497d494c541cbb0dc9953126a8c12d24e55b67c53439494a721c35740c95fcddad233e5ed394a411eaea1a9280f1252bd98d3143f8dd57418a608629e2b4a0e03d976bd8d3068ad21211ad7b46462cc68ae8689254e57b058aba1625748aa4ab4847835ad62d61a55acbfa72458478b48d668a42629aadface05fc9e9e65a80711669eafe6a8354c11e2a69a2b483541aa68a9ab48068c8f1ec5986b3557f43410d5fcb39a2a6af69080d135462a9a0bc9aa4340d1354868f2d1a9adfaf6a880e791e62b3ea688381aa62b464354d5ec29abd8169624f3314698be8bd9aa4354d67d6757547029ab492116a495b73bc1aac68465a302fa2f5ab315b323213d6ad894956910d4857f0c18bb58c5754d05a4d56246293541c1b30e5464c4afe56d694959f4dc13a43468a9a1e24a4c106155d4a46e9614e43140dd51cb55fcb59e603949b6343bc59a1e2725fca6ad216a16d4e43bd0f0ef2d44d8f22559508622a2fec68575395a4c560c1695addf16b59c059916b58aebf9762ce14d345690b4afe3bc26cb12d5473553f)
(br 182
(k 9 15 0x14d62d7b2b66a81aaa68c4ab6b49620e560c1255a5835343162d5694f57f1890ddafa3c54d18b5fc324a689c8c4982c3a4287829cb484954d5fcc3b062d216af39832fd3f1692f630ec18354688c4aba5edbf2fe9ea8e1692f673c7dac251c3127e85a49b18a83818d293f48a8e513a4349b0e65b84e4ae8bcad24d9aac184e5492b61aa1ab73cbd9bb2d294825262dbf1293162d5cf41d835741e6ae8b49915853f2fc07898b3240a7324f34a4ef17eaea42bb827262aba28e61d7f0c197b3f420e0c9625875a41fac1ac6ad9470c3a42272162b49213c40c91893cd2161c162c4ac6868336645395ec0da478a111ab49aaa683042c52532443478a820b498a18a9293d6240c92c6509faa09aa169354386b4873c79b0eca9fa1693543146a9fac48314bdad211a5a4d54e4664ce9871873425ed6949529575bf07eb7616b60cd982523547b16ec1b7618a1aa589951e6dfaba1a52fe0b16fd873f43c5695341aa3f4e1a52535474fd67)
(br 62
(br 144
(k 8 12 0xbf9aa5ad3d22a0b09aa1aa9ca1e1af5ec654355295dc16e5dac29b870d6b0fd655612f216e9c96b60c5ad9f073cc3a527e96b1294e5bf59d5d0b097d5ac17f3547890d5ed87035565324454b28d54643143226a9e29c8628ae9aab486e8c50bf88d354162629e29c87da32e886956121a06b5acae8bb355a90c397b165434c90d2992d484b86ab3e8c85bad2caacea68b285ec525772f26aaba2d22f661d651371375a459cc38b49aa2d262a52ae9fa10d17d21ac398159430e68d3d0b53f5695fc35e5fd8721a59c1aa3c4d15a419f59d69187047b46bda92aea9a0dd2d46897f07eb0634a32ae7aeeae96958547)
(k 9 15 0x1f29282c2ca9fa2ba92a52628a09ba057460ad2929493142ba494a69475a4ef0a6ad22d25e4a3ababd82c294aba534fd35461cb1810718c7d9927eaba1761293f4b5ab6cf832ac19fa0b558478ad63cd3f07eac2534535630628bd5340c51f2d2ab6535255a4182a6a2a1410fd664bc9320bd29a929415a45a45857b040ad2354c09fa94aba4a8648b5182538bb1aa928192355255a4354948f94e55b28e1924342d2648d53f54107f0c118a3546d5633f4132cf96345411a6aa7226e23c2dc469aab4a9a06a8dd2357b0a69253242ecd534c3546481fcc91aa375953f411a6a8b499208d355293155d1e56711508d5345340d5315792d69aab609ca929a97d10d2faa6ac60531e623c8d1f6ae84794d0c56ac5d9471faa695d35411eae95b49417f2d623d4d355155a4574b092505a91a24ab4af62ba13f575253bc2724a4c50b705bacaa0835239acaa68aea4a6484e494aca584382a6ad2574d53f5831251e64e4214609f614d26a8a9395fc4946aad222a3f8b493505ed872f2a6afe8782729a9a63045742d25747321ab293532416b534b0afe574b49aa7eb22115272bf86aad209c8f1494c51a63f84786b2f634cb50d51714545fc574fb594584a096916b2821927da9a51dbd125604fd59cb117b2d614d1fa5ad630fd15b2ce9296b5a424a789610b7161265992922c2b4aba6986a4b08c68c696aa48bf9614a563061cb596aa481667eb0e18d32ad886099537ace9615ed295743bc584a39fa15d41ca09252c25acbf84aa9abd84dcbfaf616aa38691472c25fcbd925147704796a5693553d))
(br 52
(br 202
(k 8 12 0xe557429a72a4ab484a55d21a878574b4961144c54a4a69512827e892879b3e1e6df84a4a0aba4941aaa68568bd2fa92ad2248584c5083992438fe282574a7584b495d2b4c91612ba1162a453a9a62821acf8c1a7e6490e14e2d20a29494d3146e8ae8992d26a92a7eace1ba354729392a20ad1aa59ce516726ea68b3a4ab488684e8569ca5a42babb892a6ecf8a692559cc51fcbf0a6af621e3f4d5087aba3f4dd4f40539e68a84dc26ca6a1a8a822c89214fd32430ea6864a8e086aba534c93f4dd10d34408f306a398b0fd59d5d16716e3bd6b14d2c6584b583598317614931259a8eae932035a325a4bd046567534524c4a7a4a89e8584b3a8ea68b19615fcb590d264d135521)
(br 212
(k 8 16 0x1293f45352531453453525344544d50a09fa4541aa949415744549c8d51155a4324608c53f54d0dd16b20e7283cd4d2728a90e0d51b45846aad20d5574624b0a9a504fd2556715b07eab651c3545fd37535691150fd4d48697d10d535630ad98b1f6b58ad94726e478779e6ae8b1afa574d508f2f46e89a89ca9abf86aad21ba7d8b1a1ac889290d0d5086ac64e5895344e4a087da9a7eb061413f48a8394fd2c2504395395740e51fd8923230e16158cb49f65043947d969574fd535672c41513950d1772ceae81aa304e558c355392a20bb5dc67d37062a72b3aba3685dc4a5072ce23cc51fc0b391e628689aaa685f4d52c24dd255a4bf0224fd29a21a6eb0a17a5ac2d2574b3a8ea684d95143443410aa38b38bb5ad4d16716751d5d22cd50b39470a3989534d135457418961caeacea6a1a0ae9fac4a6e8aa420574a141c7ea6e3122ceb58a890f0a6b127e9321875ed253553d)
(k 9 17 0x454534688574a6ad2584d5494a086a83055d0a698a375391b42c25a4535393147f09cad629a7d9252827e83f5632ba1921fab58f34fc24a39468a9a5744a486ab6cf90e1413f4ae8a695d0fd17a92ad24aace18b0d511eb4b56bfa9a11e3054916b0a630447aba11e26a8389289aa524357f56c2f245a8e2f658c58caeb8222a11629d395fc7d86aad2c8829abf8b722c3046a8da0fb5a49c94103148b5ac538fb534fd60c08f16e4598a3ec538428c11aa3687d8bea4a5045a4d8941534fd59cb10850e51823555d04586b3554d15b06aa9a56c1aaae8aea6abba0e1e6116574a89aa9f85a456c5dabacf8a6afe9b892823d6917d4e54d0838f311e62abab38da21a17f4fc4fc4953767c272ae8b09694957712514d2ba9cace628fe5f8b48b4ad64943944a8b70da2fe879a215d5843f5371aa6ea7a30a2d628e5acb3aba2ba534d13540c18a761d4d59ca482fa64567535632a206a9e6c4859d895355d4552104ea4a15a137454990951629297a0ae9fa2996739414d4dc5350d454645353245fc7d85d89a9924e83f55d29a9b84d4fd434dd021ac4a9a8a85746d0bd5a52534581)))
(br 192
(k 8 15 0x16749427e56cb3a4a58856d2526a5a829abf96b14c16949495162b382244cafe2dcb5a7a7285988f0478f1264948874f4574a3a422f22f24349b2c4bd0ad9e6242a68ae80a70d61c5852d4b2a525882d5850b396b594a398726cb38b3086b7e5396aae94d484fd0bf8ae95129a7ea6e2ce2fe4dd4d43515014cb115aae861d5d2a2c8a6a648594bd0a69327284e4a694713abe93745429a5ba1a0588bd5a55b023c5ba6e274b117aae81b4990b15a54d494d10bf9771f65396730620e59c2ee51c5a9356bc4f49aafe4fd6117728e2cecfafa4e81352853d41ca683ec4f4b3aba60858921324fd4dc2ba29a16757521324fd434dd)
(br 202
(br 32
(k 9 13 0x1f6409fa5349295131453414d31569494d110f0993f4d503f48a8f15345688f33e6fcfd505630b50d2929584a08585a50c51aac4a9a7ea7e324628d11aa3c5890bd96e1aa37414e5a8d5324fd5041fc102628c51e5832f6d89613246a9fa94aba15d24a534b71e60fd24a479071e6cf81a6324fd24a9494d6fd6959c4a4729392a216724a4fca8902132454c91fc252428c914d1395dc9f879ace62ad216121a355771072c25a53727e59cb52fc0d53c4199264d51ba7eac61fa0358f25a92931209b0d65a86b2d67e97b2cc5e9326a86a9ba3455d07e8a690731287b0ea8a7a0f11aaae8628534c51a25b8b59772fe6aa1e0bfac6574a89aa02f6d5b12cf82544cb5629d77574bf9fa9b8192c189933e6fcfd1e618a26418a869923cc60c5d96e1a26aa9ab385ed0d0c55841661664785eaba59c464c49513454d03865dc996bcb3abab09aa10d3246983249b0b317a4c9aa7985e867d5d30e8697f26c2f6bf94e648dd02f49b12a4c9673540f23255d314fd51d21)
(k 9 15 0x868318733f5292045e98a37411e7e96305aad63cd3f0839761baadb3e29a29a7e8b094d58c18a504fd17a5356900f13f4d3265411611a294aba4a83f83cd412d43548a9255a409f95d2052931458ca685a55b2cc629aa37414e79b42ae97f2c2494a6818d5d1660f36fca7504c93f47959c3949c9510469aa1aa23d670f34fc14129a8388f67d375a42f42ba4e915324728fe04daee4fcb3a824e49a96a5f843c354689e20cc9326a8dd3f5630dd0b3a6e68828e5a8bb17b0b53bc7e8d61672d4bf264624264fd05a9363f46b4a43f4b096b1e4d55745ec534c4816b1ac993550761d514f41923c46aaba1832dc15d314a88d66aa1e0d52feb08352bb98b2f629d5d2fe7ea6e0c39fac183249496910d25262d893f5bf03246a8d6df85a4c397b3245b84c9aac1831286b7e53a9ab388683250d17ab0815d2052917a628dd08696718a20cddaba29c6bc509672dcbf9927e80bd94eb39fa3742ce5855d434c93cc0f32c24c96620c6884594d2842d44c8c39772ce798aea9a15d6bcb3ac22c2bf8f229a3065dd610fd1dedd97f1acd551d21))
(k 9 14 0x292544c529a2826e8574a086a91ed789f94d1375758b0c91ba7d8d526c7d8c51395341deb497b27e928c4a2a23cb493f5041f6b1a5249429a628a69aa9c9fac18534adad628217f5f54d58c4941166a9371374954d5a46a8fb5ac798bb9de51c9b8ad94726e47abacf96206ab1a5a577092892aee8393f60c5fca895d4dc06b2b6bb9aa4349f8b18adaba9bb3e5f86347286a9fa5a43f45b9693ecb586a98921aaea9a05948d1f67e8e50fd1aac49615752914d14d58cb486a8ad96e17a2c4648dd0a1354fd5754107ea822caad8252cf9b32ec4a46a9af56c624b28b1a52dfaba0588991427e9693554d4e5670b39e6169394fd24a1692d422c5a44696a2485a80b55ed892855d4a458cae95102c5492d49295d1020509627e8b5505691e40b5af62c26256718951cb31671895ed375742d65f57b1de14d504fd58c534c496b544993542926a8a69070b53547e97f4dcdd4f41292fa354fd5743065b8c115d3550f0bbaba0a7574fd2fe9b835453b0e0c9434fb03f4c91e23540b523cfd1e694b7eaeace30e3443541e264b122e225214e64b125f4fd0c4aeeb080f2479aa43467d675355d51d21)))))))
(br 172
(k 9 17 0x24a6759f36e05fb3e3bd0758c17926e4597624a684d30b51a20b517a8687f34c8f0e50868d51792742f2e99a3394b1b3e5d8a709d16a1fc1792ed9f58c2f2928cc8e943413ac284e8b55b42745a8e55e42f29289916a5d9aac98494c893a3940d93324e8e54950d1a30c891a1b22d43cb2a3946b3557b6fcbf55c2ba6a8e50d30242459aa2ae6893a1152d4bc8bdaba6991ecfa8e13d354a686a834cc52f45a85f51907f6cce54941e22fc6c9aab19211390bd1373942fa5a4c54e5252f283864ccfad204e9a2a685f5954552151c3463f82746c9991f6cd97e0e08e978c75d7919f495930264d52fc9b9df68cd997614d3949a8081674bc9ca275254dc1693146885a59d395254a426e0814945a8ae5f86cc72a324d4b699964c2d57b2fc13a3691e359aadf85352117d1ca8a99951c5f49a92565d575fc5e483858ce9272cf8394a6af20b508a96a74ac64e5955fc0bf9765a89a90d29d950538cebbec999b5742f664c72a1a4557932eaba1e2c218a2ae949611573068696e0b5434435153a45e4a39e62ba1a35e57f19334e5fd6319317e29a5b86c96d16ad3862d95195344365795fd830cc9695fccf85a4b73263325a57f60d473553f)
(br 182
(k 7 11 0x29d5749431286a2a9f8d50628de51c5dc395692c67798705a969494a68bf8bfa925b96a0f3b46bfad26a85fd691ca7ea7ec182bae797f41c16a628d51776441252d4b716916a6ab069f8214c91aa1aab483ec4a5956fc3446486a8dd4e5891bf2b6ae93a151272ca9691f654aae5f8316b4afe51c09d2ecdd1a287a7a0314fd1e2df8bb0c929c6893a2d4478b71765faae43d21)
(br 62
(k 9 14 0x5fcc393e1aa282b19250b7574ef14d15d3f4192364b4aba92a7e05aac6628ef17f1de3398709d15214d5fd690ef2d47ea7e0d527423c8b0fd2725745349a89294d3f4ae9922ae574d52ecbb9473f46a9250ada9a35492afe17933251d5d3cc0d55a456d5d4945fd3555cd367c07e96e2b53507e93a3c5253246882ae51cae91e115272bf93f2dc9d09f2ecd51391151573c49c95a22a7983249ca6a2548a8594b497132eaba4a7e84e4ef0ab94761c9f354d3644b11872c65840a6b0e4f90f41cbb0b09325b85a8b48b49fa4957f0a3aba799a629a28e799a205ab0eb49630d313a3f45a4b567c574b4860d632ba5b9de05d8a3afec3ad230e4dd5d27cd54f455c878c915b27e5a4a38c915727e51cd52d42ae61c86ab651c51c51cb189d3bc9fb066c8315392c60ada6a534b2a724f82b86f0bc96967c9f55c59430eb2af61e2b48535d72d2aba1e2c25a41694957f14d24a454b76953f2ec56cb19691632d222aa494d2b68789a9692721692facfa4aab8ab9612ca5a4bf8495572ed3f0bea2aa39a6748bd861d8351c22a3557915d2341fa65c871871ad9555c10d5e49b99755c55c15d274d551c2f25a4aba8e6991ecf86a8f308a94d0de5944f976069b427ea6e4a56529adf99755c0d14f4a6ad22aeb081aacd9a65f56551d7f0574a69927e8b29da28e28e5b9aa778a691511e1613646284e97b2ee5d9972dc3747683b45a8c5594cbaae534e943d21)
(br 192
(k 8 13 0x1af2fead82ba7ea6e17a1873f4e955c24a74a7e1fa16a74855ce943447a1e4382f2a6aae17f09b962ab95b4945aad216a09b98b3f5212f4568ab84f93f28e79962aeb3e3062c2909650c28c1aca3a529062d5d2d49926e584c5aca909fa07d8fe5755717e0ad13a2fd576453507e8698b527c5fa6e8a82fc78aae0b53a45ba1e19f534c18b54fd0d3241922d451cbd0c926a5fc9f8929352fc9d58427c17a2dc4ca4a5f84c85ba6a2ba24a598fb2f53d13d4853712526a7882fd5719f16e8785f8e94fd0d3645fc9f98303a5072fc9f93a13e2ae3ccbf4dc43c2d4e927e04eaae5f93f3cd0d37409f89d11e8aa9a4e45fc778b0a7e9296210d2dd210ad8d323c778798b751c87a7a0a71251b2c899f55c2753f2fcd1)
(br 202
(br 52
(k 8 12 0x15d2a25fc778534d524a3f53f0ae9392745484e84e8e556c428993142fe9c9aa5db3e1ca574a88839cacf93f5a4949ca2fa9c95d10d24a5459155c4909d10a24abe95d17a9c89967c18aa684e9da494869923f87d8992ba9c8ab8b495b535253544942a28385ba7ed69835842f2aba1a6c97e09d30eae817e6aa0e3643450f0b31b2bfac61aa61c87aa29e861d3910f28ea885f8ef04e96e15a69a1eb18a690d0bca9a544991390b09767e9da13a2fcfb17929a5c52555ce90a88bb9635753730e1d24e4a6a1e08f2f4538479665fc06c8c95849d3bcbf96ea38324fd22a2c265d0d16137428e598b709d2fcd555d21)
(k 9 14 0x61d9f2fe3bc2fe7e9254fc5dc5ddcf05fcd55945a95d2d29f841d6303faee17b41cbb08f60d5d1bf55c5dcbf96915d2c65a53756d9f0c9142434354dd0c92720c90d54e5571243f93a2a458430aa69aa434d9644bf04e8b53545a45a55734c15b16a2ecd521aab97e069a72bb9de16529a9c9151390f15343429a939585575fc0568c5595293f46e8699574348aa1e7482c25fcfd05f9aa0a75fcd941c2fe584d31a287ac62c662cbd811e6aa0ec386998733ea3aba02dcd961c68a1e2f69baa29e83f46aaba2fe2ba7e8575773cc5ba6e61c3b4a68598bd3a421a5396e878c1823d5d67c2d42d26a96e77861d655fd470bf04fb66099594a889d2fc6b19f65c2c24a4cc97d5fc534574b367d4707d8b0929314a6afe16e8794eaba4210761ca897f0c916a364ef0a68fd58cb4a7e1632ee8383fa6e0f35dc6a97f4fc2646489c9692a49c9152baab82e8fe4e8b0aae544ae93f354869b2c88364b48ce1aa4345a9694fd8314d13929a41d63068d776fc41c47b06ae841d770f34dd5b0b48d909d3247f1892ec3549492526aadaaecf97e17f18330a5fcfd20e1a62dc68a1eb18bd8d109f61c67c6997b30ea385b90743d5d0ef05e8b761c68a1ea8a7a0d34e4b485fd6309a94d315392a2838b4a8e14d21a4a4b4b7e0a91e2a69295fc314788d315112529a5a4a897626a5349292956cbf75c56cb484a4c51aa9c8bc9695359f55c19755c47ab60b51b2ad96e0ad98a9c9692a221a4a4545d755cbb1972ee56c4e57f10d16aab8bc9632c2d39a6879d20fb16eae865c65d9f14e4f85e49d10d1fc8d16a2144e8d52ec5397e14d2f63f5e714d6fccbafeab813a2ed63354799510b71e6ae84f97f1bf1765faae9b8575830b097d29aabafe15d2d43f4b73bc2d25a8bc97a2ae59b3ea3865c598bd05eaae5d9d218a2ee5d9972dd0f48441))
(br 212
(k 9 18 0x628929e62641fcae89293e9b861cfd2729482aec393e6a8ad94723c55c434478fe1254dc2fa5a557354bb0ccaee5fcb48bb9894dd5b2fc2825084fafe43c9f9fa41c5b88f1392d25743f48f354b315d29ac58fb02ae869aa5d8a682eeb0a1a929b25fb2217f1de5356314d1de1fa4957f5a49c89294d4fc36424a41d69272cf93f2fc53417a6c8b0929314fd20e14d30eb493f4949560c16e9a9392d222a4a45a96961c2e261d5114d2ca9c9da0bf16a6a9293ec1aaa68bd9392d2b2a820b49a62ca5a4a698a5ed57494e906a90d614b0861c7daaebe87d8628d53b54d023c6a9a62d5bf05b96a08f67cd351d5d48416a3cc7ea6e1f6494b182f4f116ec39b2058ced3f492afe2fe799a615b27c494b1afe17e20c2ecb74dc16ab48c3abaa39aa9e8394535635fc9f8354f109a9255fc7da7211e355150d51392a4728728f10530c521aab9fa354574ab9152fe5a4f334c12555c991aa5db3e11558c354a6ad214d58c9c93f0d55a4fd60cb10358bb16e6c83f48f1766aa7a17a3f45d8b70dd1dac283f50d3161fa9ba2a0b728434c8f1766aa422c256c27a4d49297a354354b73644d49e89ca522fa4f4f11aa5d82faabab622aa385fcfd22a4e4b10bf9da0b0afeab9fa534bb34ce90d509498a17929a5f46d2ba5a4d54e42ae6aa4227227e4dd4d21a4f4a909aaae4fc2ba4947daae5dcd505e90a354a88990459aa494b34dc0fe5c453aae869b226e43455cb720e2b62fecf957354e52fc69)
(k 9 13 0x5a45449f0c93bc1b2ae9510bf9aab4a7e1392c6bf8354fd3bc14d5fd692ba9f8f31aa23d5d4e42988f20eb18838f31aa23d695e4b89691295fc4f88f55d9f16e55c49579312ae84fcd54e41da574d53c4316bf8ab9f68ab225888794d24a43cc51612a26a93a1f64d4929413643f4ab90f05357f5e4a09b25b8a093922a09c95155d5b28e598b195722a4e4b134c1dc17d1aa9c9da17929aaba4abf976748274b71ba28e5fc598bb3542cc879a29e8534bd1d23f45b8434d319216e324956142dc5747691e344d515d17926e5f4688d555d154841fc0fe1b272aba5a4b18b48a6a72bfa0e15d3649086a94d17f49441ce55a4166434d919c324544b498a13a798728bbaba928fe9b85d8338b73641615dd251fd3f0c297d2fe9c87d9253645e42ba4a4a69895e5bf0ae83547698a535255e4bb09a8bca4a9b85e525072b12aea52adb3e1aa374374a915d15d3742725448b1f66a93a2ba434929b2c884a94d0bb3552155cbf)))))))))))))
(vacT 157)))))))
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
(up
(br 151
(br 165
(br 97
(k 9 14 0x18f14ef3817edbb163ee2a2b096963cc3b560b921ab296965c61c58de706c53155cb6b2e0454bab16a8ac2565ab1751ab584b09972dadc8811512ea5c84e8c12c2a4afa2c22e44e8b09756ac544a4b7e2dacbb123ab4e32e68c6ad630172dcb16beaa252418ac69ab0a72f634ea8afa18b18ad5b1218aa3ac216a2c6628136bdb2e32e3f8da91534a614ba860a4a53b4eac811ec3853af6b083b98e1528687e8b51825c85c8d5ac22425d50d72d6526458c18ac68b9152b08584a8b72495691692ea242868c708a8a96a561594674608c51612ea2a24c82bca71611acc168c5446ac53b165fc2e5974955918f2a218eb285b5a32eaac8bfac2a397a0ebb0e63c2c2c38c12a2d191e2fe2fed1834ebd8d6c394e05d462b4ea8b165fcb087dd8b2fe71ccfb4661dab5c42da58c61d7f6fc7346c563151565ab09b09b3162a4930fe63861cbf9a35d45ecb89851875d4b494a494f11632d208d274ba9692cabd8908a95b50d1870a90c529de70d1b1e376c3a8e18a16562c62987545ab5854d)
(br 104
(k 8 12 0x4985f0c1165484b30b513a4342b247865cb30b191e53aca275215b40a762c6b09293a12651cc71725982ca5aa4a1e25691e0cbb162bd650908f16f4ccab214e172c1ac2bd8664c391e434638b0a2a30614d24dbf32e90ada4d8b68b6a9231614e2cd61454161484b91610a762c8f21ab29522ca56418ed3ada1aa2c2788bd98775caf17e31c4691ece823c9b06392626c478294c11b21aa4e8d65f85c85291626cbe9712f65958709d25c6b08b23ca762c0a762cb0af614a28e63b821251aa4d9720a95942f64ea4a46966a88638c48c1a922da5ed5918721ab28ce8b2b12306b6ac2908b88bfada0796a47c86ac53b665ecc4afab0a2a2e22fa0c114ebeb16e0829c63b16d581712fc53b164e84e8eb5848d544c5)
(k 9 14 0x7326c26c18aac96d1ad7f04d9aa4785942fef3ae2499bf1592c2d583156160cbf1612e22c21493129098a3a8564b096d13a4d97a2da65c62cc19924394e07b23c5f83f823dbd2eabd9260c19712ca3a97d6642c2c1aea4d98e2c217b584c90a8ac26a8185322b2936a38bd89b24c2e4354306d18b9312bd9264798e16d2c2594c909b3545fcc51350635613e45c98a47824c4d8ee0c1af64994723cc72d4152304bd0b19e209d304568fd22cb094d2a2788b284ea9ac5878a620a92645aa1a4d99214d58c29ab18b19712f4f10ba93253426cbd4345d41e65c58b594b936424c458798850d98b52424591e5785a8b0a42292172b69616cc535515845ca42b29723249094d5b4b8b16398545612fa17f316548c91b245ac62fa10a2656121a15e5c9366294ec38b085c98a1666a82fc7f31c2a25f82e44d8a924c136d38fe6385d4c2ac6584b6865d51594c921c03558b5f55158c302242c2b125d4bd86aaa2b085c8868b93141dc5f95131c314868b372d652641a562d510b90c71752e46aaa211131c6aa92b681dc598bf31c31cb95942f66486092131418a7597e16d18abe95131c484c09510b92fed8966b0b067684d8ce98b1832f65a4b35442da5a4d5169434544a10f113a5842f443aea5a8f143413a2e8624b52d2b084daf6c594e142434bf0b52a23f4b33242d2bf88697f0cbaf61722f5650b95a58b29c2d24d97f2ca1bf5ec6dc53aca0c4a7e25c9b1653f56962cb3364197306be860cb54356904984784f12ec1ad25642a21729f8c15a454432e4bad2ac94ec5830569012ebd972635a730e0b92d253b16a8ada1f21896ac60ad21892d22d2c692a6b430e4289d2f551584c50bd95704d8ee29a6248f61c930dfaf662c7f31d25)))
(br 159
(k 9 14 0x5a9923126c8614ba9a5264b88314990d9214609752f5590ef1361226347e98a1fa6c84d8bf07e9a51643149b29cc9534494769870c8966df836591192694a705e8b36fd6b04d9b21b70c55ac8b1da1163ac4d9a25f83045931a2145989b29d8354456430e5385daf204b9fab6b0659d5101fab3aca5e4b6aa21672f2ab9a22ce2cc5a5572c656459cbcaa26cb322ea14e1b21b13143045ba4ab68971665a4c5059a4a6cb2a2c81b2ca97529c25c628d9494850d91b15b4b4936a8b165c85444d8544b19362f25a4b19165f8bc84da921fa364b487e84d9b2c5aa259b0605a97a534b49361fa2fe2549b106578b48b498a1825a45aada2f2a8966a38b187e9662dca88524b50b52749b0b52a22a27e95e2a23f459cbf1792c65b85b4f3151264b3664544ac86ac364b48b360d511d45641fa1b97e4c8428bf0d12dd4d62c9302ccb4ada4d82f8d996b2cd51179292364a8969314bb3545340bcada51d75564b50a71922b25aad21591592d260c4944c86b0b1b065fa9a4db126ca1a2b22a22d22ce5e5512b44d992167544d102f8f6179544ac9360be06b3f48b0baa9a564a88a8b2a4d97a0a524aa6826cabaf20b2b398b544c915914d2e2c485c957544d129c29a5649b0569d612560c9b5445445e4a8936648d52ecf1)
(br 168
(br 163
(k 9 15 0x18163cc30d52cc68847986c7b660a75d4beb362f2c98a483edb35840c55846a8c76cd6d61c2d2bc86397d0c713a2bcd55b57b0ce9891b95d59b39e1a26d5931991793c57b59c2e42ce578b9344274bc84e9792ce63c57ac2628c615e159355b51790a7654618ca9795d4f1030db31d6c782f22f2b48b492231db323d871cf17966d67584bd0af05e49d26c564bc95e2da1952bd672f21593126557b3566198eda8ca8578a70eb66c29cf78488c730da361d610648d12bc2bca70bc967294c33c54d066d812fab086186e58f34ad986bcc764d790ba9a52fabc8be87597566cd18ba8ba8c523db358411e314cc98e18e2e57d07db4665418e47b66b0acac382ccc71b51b965432a78aeabc8a6b22bd8db8ca9b90af70d8f2f231c5d41cc5e4af6dd9b0638af6541d73acc75e5931952f2664644d5031caf65461817adcaf2655753c57b59c991cf0b09da11e4c98e1a32ce53810226595172b096d344af0b30caacecc8539673c467415ee1b2a17925c1b9655672bc53a421f629d6904793663ac2d9859832a2e5612da6895ee3832a6897958478813659ced1dcc73ad83)
(br 171
(k 9 16 0xd78b307596e13a6191e2fa13a61864d792c2b197e1860655b331579274ce869c4eb2a68c5c4548850c510a6086293ab69721723446d4d2992788618c38cab4619230e5ecbc97d314730d104eafa61cc533a4db661b563cc39a758d6129de70b19a323c0b6b36769251f64d97e2dc2ce5f463d6d69c0b95e5a758c2e47888f68cc31a70b696126d9b1892fa63cbc9870be98a09d5e58f0c90f134e9884e98ac393611e11e5e85f4d2b1e2fac3b4e61b6608f17918a4db0e13a6747884691158426c5f4da98a4d4b969d6329c11e63ceb05b57d1aa3c4b08c726c1891895c48f31ceb66c17e7bc9b02948f31ceb64c0b96e4be8d7b1ec38b397917ec9ac649ba61955a46cc2cc326ca94d24c32a5c8f113631c7f6bc3545985c8f130c30cb18ca9266391e1691c55f5b32fa77d992fad993631c136629d6c996b0dab2669cbeac65f80f33149d5f41924e9e253af216e195186be8d11aa0628b96a59529a2f4c723c31c58c359aa1aa36a3a8f337230d7d2fc05cb723ccc51ba30d7d29d6d0d3b722147984c8c3060ac62e466c654991e6cc9266385996335419524c3f9861a558c634c329cf159dbf17b2c66543662cc6284d98e2d621ddf0fd790b898e2746aa9207d88d26c75b265ac1a75b4ed1695e5632fc1950dcaf22cd7b2d6ef9870fc5f0c38bd0ca98ab197b5845b413262ac25c83244e8955e4f129c2e4ca8870638b920c6fc3c4b0b0e69ca70c918a2e46fcd394ebc8ca9a53b56316118e0c75ec655b349431ced1f675869c5e9955842845c8ad3c463986b39761891951367698a0ad26c624c52747bc3cdb30bc97529c438bb04c976344372bc93129c9b0dc9952eab6986d3837a2949b1323ccc55f4b904bb3617d654b7176176f78768d11752fa4c8928d12dc1662f976d99aa1891724c8ca9da0d193126ddb0bb13126c324608e6d994e17228456868d7532a1729293529c24abc93623cc33c597)
(br 179
(k 9 16 0x9934a31211ac89a51bc494c39e63122841fc759b3694c51b514249430ed9829d25665a509288565461b226c86d4d2a9a07d8fe22cbf214c90628bd69c31262cad30c0c530edab260eb61d9b05b9cf32230d9530ec592618b2f61d658c990b19327690608f2b4c30344952dc3cc3ac9931462430e5ed9526479b322f61a232a4c8f36441a24954d1e660b1649b7e1b3694ca96b30e27a32a629a212676b0603b4eb1866cc770fc1b55ece19873ac3b563186c8976638c884e8af324254628928c16f418b25c5798a254fd6e413a2bc990971b9132cc9a749424a3ecd4b52624dc96929c59b162bcc50b4b322f42cd8b17129cd92140e61429297930e30e1b94e31459492987344579e619358c6186d59333624a61d8b24c30c2644e926df827449932345831631862c630d912ecc72e40bd0c51bacab6632ab58644992d65357b2ec63c70cdbb1666c1baba98d049b16db99b0b4b16b1b2a5e436661831d9519562c31a538688c92dd9b24c654628ca8bd6cc63976c3ba617217232815e75b2ac884e8eb2341916cd8724a5a4c90b2b0e1522ec57b2a6e83b48117a638b185c9c71876a4af16b24a654730deaf2634479d662b06b082b4a50932e42b45c87e899294bb013a53b1a4c8b930c24a152584c32b44a8ba85914a2545a56129cc90bd94a21c15a32a4a9d6294af046971494ca9866881724197609524c5d9523a61720c3294ad6fc7f31cf10b719130e2f22da714d2b0ec18b08319222dd9517a5d8598c716e0a5172364930d66082dc93306c8b1609961c6882cd83045af23b4bb645631933360c117b2d62e5916d45685ecc7b665ac6b6fc22cc884592e18a2b4409261a249430e495c331a5a4ccb8e24a2d22145a490ac245b6635b0618d2421832cc628ad5a5790b315a2e49917b2d21955a56131a92976578908811b21c30995ecaf1ac316ca8b365c1b730ed9af215e2e45e4b3264366598af495831ccd5)
(br 177
(br 211
(k 8 13 0x6c9a29e8b92f24d88b1791a20d11da62baa1a213d2945f9dad298e1161b225c5c9a2172354d29da59b060c56ac09d6ac4d98a3645c86285e8d9654d298e4c832a54ac22745c8d29912fa10e0a237499654c73b41645c93111e17e2345688f136c593a16d2fa4d9721723126549d584c530c7f06cb2a1912644d45c8d512e769660b930cca8ca9da1953b56d0c90ca983372695f76ad79314bb02f262991275d306e4c55b49a86284db2a13a9aaf25c8695790bc9b2c89e208a9a2bc82e5210e9b0e5e474d7d244312e6af662ac20c32747885c4ea93612117222d7d32adfb0e161172548618c90e6b7e6293a3f8172308c10c313660c9d314274bd81649d172909920c91364e8b93649762ca7)
(k 9 15 0x5c8d5131644b0816b2ccd50d5345910628d12e46aada16b14e62ac22b860db33ae6fc36ab0bee2c26441a25785392ecaba64783f84b86c46cb9e3a64bb06598df8655071de2fdab1693723f98613a3c4654d892e0cab726c4da972274d28fe53b161361cc71c8b0528c897926468936638638da9a53c411a4da0e1dd612f231cc51425d98b0264bb11e13230d8b0c73161b263d913bdd3015e3048f74d8f7dc5c4df8b919d322508a68b9306988c5961315c724c5e45e4e3afa2f205db9671d9d0573aaca98ab08294429b27881d8ca9260b625ceb82db964c43964b98a4d85e94d06cb9e18a374dcb62675956fd8b29d8707698e2fa61cd51a20b29896d5871da284ca8bd87699560cb36443126accab6a0e6b26ca983664beaf21e23545e874ce3b0659860d953121766ad9d3156106382746384d9a21796618a3548b60c17e4e8c893618e16e1c44c88b1364e9863f8b293d33a6941fa31d7d34ad585e5ab21c30cc885fb7e06ca0e618c70d92fdab6541e2274c317b3454d04c8d13bc5344b8c72cc3644e87789b31cbf60c9362db70bc8d91a24d87b0bc9365f8b31953061922e4608d90b931cc8b0e0c51b25b8bf0bf302172da98ebc85b8b31bf356c583689d172639a205e45cb065f98e768788b918e2ca63c629320a96e431c5c90e12236463932ca81ccd5af239ec58c75c431c3c4d9534c324c654be831c6cb2a6fd6b062ac231c3148f02f8c517ed588f62cc304e8c72643140ad5e4bf31d953b47f014a7897d4c5912c218a5e45e4619616ac3245c8c309b16b2fc99644c72edaf))
(k 8 11 0x5e995070d9579ce5ac22e2654689e261c1a27885dac20bb5846a43f98e3c581265cb0e198729c5d878b2eca8c398f078b1e6bde718739ecbae26189a82e5715f44c45088f3c43323c58f0bb61caf0f117643bb617a176e18c732e1490d64985858160c60c674c196958478b1e1062c2e7b0e578c3863863b2a60d7d0c196661d610c926265c509e243b8e1b730e19d61ca718e2ca31cc68fe36e61c778db8fe29c1863f8598a706dc9d30c7f1adcb2f5bf0b305b9323f81cd8729c1cc3746893a355cf2cc1fcc30688d9274788ed86cb96c394eca876dc70e69b5274364f173cc9ae2cb809d24c274638e65f83989d2cdb70b314e1b732e598a71cdcf60d8b)))))
(br 163
(k 9 18 0xb0b0e0beb2a535672ca17a535595ec664638f10c31811e2d9ac2524344628584c526c3142ea869b25b8c61b2175654b698e3c41955d56d5846046049d1e230432ebc99f336baab25e81366cb0e1b23c4608c317231d751851795d4364434638b92dc62b72ac9490605873323c445478b2ac4ac24c813a4d830cfd31db502f26c936baa1a050aea618ba94e78a9aab85e82dcd918eca83545f41325bb32bcb2aa4829c284c35cd4d06c8c7654057a1a3557b326caa9ab380ee16a779322f416e64c9b23d872ce18e614c382ccc9972e59810c396731d9566404cb722f4c30c51b23245c8bd26d8717915e2142dc5e91631c578eabb218626d8961c30e6c8c31792f45caea4cb6630e2f65797509b0d12a461cc5264314ba8cc84c9a561cba9b25bb2a8697d594594d28bd97d302d19752f22f6604ba85d5b934abc97a3021860c2a1a61af65fcc0b46a6ab21955cc5fc3b8a761c16773cd59a232423c16a6896e0d6434479360c3366b998ac385cc5e5b3655576245e46281d4478ca932618ca8996cd873bd614842e40ea5ba1a1721736f463c6252161cd5ac2090b0e2bc6f047b0e2b42b5bd26c2042e63c9892d4186d99892a561434c50b719926cb09aa2ce0c3b3664cbd91e59cd596a6386a8c918a30413608f5845c90d3145e4c92d4af04d97221a15e26c609ab584c510d1e2584c929c59c23c6cc60ace3a98ec1817530ca12ce18631d793c426c1365398a3541524d99231c1a52ea63cc92a4788d930d0d0c3021587314648d55b432a628c9182c4ac2a685786546098715e538c318e78826cb7356192364458b718e30d870324b518e4d8364539365b861952ba85a82e46498a3595e86830d87061c6195e1f23245491662b6618f5d4315875b5612f569)
(br 164
(k 7 14 0x2f26aab259405b98a53b0e2cabdac230e0ccaf218e355a179ccbb2a063b0e73d9f31634a1a236595605835ac35431462c5ab06182b898e584cb8628c58c1b326aae6b482d460a421955a4c50b898a4e818261c3057124c8f09b0e630c4844e8b56546094d23c5f926df8bc97117e5a4c3976638ca86e8c38c13158d5842dc5d862b3e1996542e65e5952d2908ca9693649b35557)
(br 166
(k 9 14 0x1593124e8688c89894346a95edf8186e9b2aba818ec496d2f6498685bf2c21926a45ec7eb42c594e0bd1aa21a7d95e31d8361c2bc5b8a70c71bf62d7b1795d51516121a0d521a3c5b71c310d1e23557b2bdbd05eda131a6952530417b435795d4314618c716e1aa4356d1fa1bb6fcc1af6c3ad21793546181791cf30edf94ec593a1766aaf616d0c3625872f65ecd5b12364ac831589192b093a0dd186ba8628c316ec38618d12bcc3b7e16e3445db56bda1a0b0992564d11766a84d8bb1873246a8d13c5210c39833566286acc3b166a8bd8ba9862ec10aba9253246a9e213658430c22ca93146a8d58d589b186bd9893650d5a5730c70644c73f458463b125d8b70b09920c51526385c4c52dc730d96441dcc124c2d2b090d0c4a1a3c4d90d937436a694ca9b21b91922dcc51bab086c9e20bb364136569922d21369098a86b0e5383245eaea18237462cd91d430ad590d2d2584c51891b218e5a58b0c931eb08264a53c418a6c862ac23c42423657b1368694e21a21a3b93d2d25db0e18e31658478ad216121a628dd6242ce638f121a6cb2a6181aa294368ca9ab275210314c893ac590d3643124e8d5454789263626246489e06f30c9711626c485612745946ca1a3c4a70ef06298e18a3650d19558478b12c19a2b18ca8bc8618c12f2e0858cbd98959cbcb2adf96901767eb3ebc8cf87d936ac9693545d4b48d90648d95d4b4af28686185e4c326c324ca94e32a2b2c69795ec2ec608648c129c5d452986345893c557)
(k 7 12 0xc35ac3547d83ccd51e2b996b5a42f41766fcbd5ad630364b90a7186788d5684df8355756342e4768c931c6a9fa1aa8a823cc717629cf16143025a85f4c51ba3246aa2a18e354468bb17229cc15b418232a8a8f168414ed98325755ec5d4608b963d65584192364654f11992e575175594304b699504d9b232461aeac484357510d325810304c969c13ade8b90fb5d46097a3cd5904d8f11863325d4b93657165d57)))))))
(br 159
(br 120
(k 9 14 0xab94a2d4c10b913d2d5250c11672a29295e14d2a2798564b698227a564f32d4172b695108d1a13068cace4f5252cc3125e57509b2cea885398305790ab38b38b6aea5454b5342b4164bb94e0a8ad6504852cc29ca896729cbbad65a4a695d60d7521c282574b315d5fd4b3f416b60d5d05b4b5565a50ae8d631659ca7042ad6574b35d4c10c4aba2aea8860d892a255c9515102bd511667e9690fc29c5daaeb38c48d3ada5a415e2d2c1b12bfa96929922964f42a2a58a8a7a9286481ecb917aa59fa2162f25445c9fa136316a88544ae969494fd52c3064dab21369e96609b494bb3640deb393d0b492a4f49b04645dad22a2574b39fa4a8ac8acafe3f4792bc3cc2b2858b4aa29e842c8c9515a42a2b395955c58cb384caa2112ae9fa4a88c8574574995642e64d96b5448c9b21792a2b38c28aeafeacaae2f22d62655116d2f2ae82cecab0624d413f4792ccd51572d23042e4608ab9422cc2e4a73f42e4f305e56350428e684bcaae28e2e4fd5745acabaa24a85c8bd18216b2ae5989b10b28ebf8498bb17f55cb492a6aab215a2da928d505d4a11aaa3afe0b915e499e6a58495692c6564534355595ac5fcf34f4d3)
(br 134
(k 9 17 0xc48ca254c91baa6810b3445ba22ac851cd506a8f35e469c29c5faf242da3565752d412a294c914b2ce2965398a16e0f3564c51920d32162dc790abada2dc8597e6a96ab481e624a55cbf69453434c02684b5862da55352516e2962545f9e6b487994d564c51792b2314929a217f5b429a5fd6912a564c515942c30aac97912a21626cbf2ec29aac9a66a830604cafe132799572fd796942844cab26286989b04caea8884d87b132928b70624acb465dd7955cc91792b209b624628d3494d127407b0952645ba221675e42d2b6b06929920858f62dd110b749426c698b72b2799a216959cac8c1859c956241ecb5ad2928c182fd77306bc8264bf624625593ccc50b396d664b49791b52f25b55916d16e42cbf354b5574183314264d526c2d655cbf4ec4380f279ad214117eb48993546e95e1e610e2e56b2ae698564bd04c97e52c172d2ace564c50629e61321672fd89172929a24e815ab2826599494d102fcac9e6b29ba0b5af21691a2264f360cbf2960e609966460d693ac2e4af59cac98a05fa763062fc9b2ec64c3cc59d931e4126799672fcaf354910ad011ad298d59ca5aca688bd05ccb3aca5d4bf3745a4264f312a2225a5671672daa598a54aa209b29c13662a9a18a2ec990c185da9a85860c4c9763163ac428b92dd5111118a04d9666a8b70b709b35551534059b06ae99942c60cc896b2ea2eac5aa24cab23c8a8859c59aa23d97f52c306b48aeab2091136c18d51771222d426cd55745a4c09792ca26d4d42c2ba534b72ae2b25c84c92510b2dcab936c48c183f8bcace5b96b16755d512fc2b2c49511320856254d0a69a6544d54f4d9)
(br 106
(br 95
(k 8 13 0x17f2d6544b39571572d64c8ab82bd793f46ca9a1592f24e8b396a2a25acb39827982441ccb52dc2ce5b8c655c5ac9915109295e628b51662a2b39e6cc80e617cb50b518c2fe59c8b534b70c6a9a5456b62c930608d92d28c84ec4c9225a4c50b319c654a685a5672a29daae5d85642856301b224499574689362f245afe33859cb1826d5d5dc75045aba3454d2dc0a893d26483116d38ae81327e9692bd5165416967c24cbc96962c911932d257a9ab5a160bb1265746d4af0ae969232928e609924c45845acec59630b31169dad60244b48d95fcc99362ed79022c9d2d2342274d926ca109b09b5a41324e8af1167e822d7f364b319c0de15c9b05a4fd1bc5a89f05a9425e49b1cc2d47e96707e9692cebb99f664933cd83)
(k 9 15 0x2da7981dc5a42d25a9363f57f60c126bb9e6598b489d0c1ad2564166b68b68b71e6c6969524b50d316e6c85d8b5ad227462cd905a4b342c5b8ac9693bcb513d3d0930c198a5785056d2a21e6b48a68d3b163cd5d05b583045ad262aba2d292afe5982e4fd17f0fd2a23da8e20c574b48c52a25d860d991a22a255c494aead2628b4862d512d6cc9752eea09b28c8cc8c5aa2179614b4a9a10225c4caba7e8b58b4875132ae86c8d12ba5e4b4a9a8596605a4a08b5665470c6ca8a38bb2d22ba5a4590b4b162bc855345dc535474ecb759c5243bc166c196b544d90615834945456b5a53d0575692f22d4af05e5855d4bf83b86659f13e62d6b057a1646462afec1869b4e4c8a88b695134a5d4c2ad6344b481b2dab223147795134a5a55d534167694a89261512bd833cd591e415e18950450b1a3142f2648a155c0835a4c51833bc1162b947176c48c59672f285922ae815eb585b8bcb3262d415a42ed570ba96755c5793a2d65cc5acb99425e410657ace48aa20858c5574ccb3e5442ceae8b595d5d5570933564f4494b30bb1263bb1a1890c1a16c596757460c49a4ab498215e2d2cf98b183169232d0ad615e4c860d791da17534c57932a88132306e6857af2c49512842f28585e4b316e2b8c497924d911853225e45e4bf857983172b3b3262d6957429aba825c5799560c499662f5413f495))
(br 92
(k 9 14 0x159324b51822c61822dd5927a6caea3f4494629911bf614312df8bb59c68cb18b395929cf38538bb16e565bf5e42fe5f8538b30b898529cc552dab09296a16a688c10f312e3f4c51b20c49792d46ca4a2ce26c439fa538494c5167364bb05e4d916a4d9671765fb06ae8166b5b220fd5d41fa214c9494ab8306c89fa55cc796618352cc55b42ae4393b306bc8ca9890fd60c34487176b3aa218357429c254590315a529c855440b51b2ac93d5d42cc3f8b51220a7214ba8b53655d0ca98a2ea315b105294e314d95451104ab063126856709505e9b29e820cd959d5106257f26c27cc509b0c1ad2bf94e0575a729d8934d4b4943066257f0ca97e0b72d659ace136ba94b544b18c18b516e0b359c4d82e2c1afea598a2fc1a729d4b17e6c8a59a6ae9fac581ad8b2f22965d42ca9292a10e29cb5304574a39fa09527432a4c9790f659cb5574265514442144c86857955cc18429575442eaab8b68f65aa4a0b524aae82bc4baba306a88538b321d6709293a5f9fa648928b39e60f359d570929221673cc5e477967444b5574d107d24a2cc5b8f30f352c08111a7e814e5290624cb759c34c494baa323f47d04f5511252ea8c94a14e7e8b52cc790428ae9fad990b18b5442e2615111e6ac83cd514f459417f6249b494a88f352c6b0b50c116a3f46b2fcd90928bf9faae95104b9fa10a3cd511691e93425955d2e2057ae23646490a3cd51494195215512ca0fd5dc18c4c90a30679aba4aace05a9e6ae8889711323cd6b5642fe59d5d059d87545111a709f2fe799834954b31599)
(k 8 14 0x2cc22c6948c90b30426c45a223f4bf0c50445832162b4d117c22c7c89919510e2655104a9a2244c11fa398fd2a25ccd2b6e31ae1916c190b2fc166859a6b58b69592163147e8c490b36431a365bb216b582d88b07e8d6758ae93618d192438648d918a4586c966b594e2165640b314e608ad17a3656b4f4a59a61f85e8ba97e092922a59590a522a444bf34467062a9a12616624cd959c1d66485657f34c4d92a17a0b3b122f9b226d3d16709e936654850935d45a8b59632ba14e22d4d15d59c08d2feaea9a4455931401654d282539fa39822c7f3acc92fcb7)))))
(br 163
(br 191
(br 71
(k 9 13 0x5a45342bd615741faae8b4825c57ac2aeace4a8b495d5642c2534af0af67c0fd584b4a9a61a9615e3f46085e85a4c395ef78aba76b0a42296574ac827660a4252cac8ae8bab2a4ecfd5f45b452d5d0bd18230cac93b55c5d4182398af2154d3c429aa59af2f224252caf15d32a5a416a3c5572d2bc8abab24f5b30cda429dac2698cc8908f153432a2d4950b552c15ec48574c395e4ecb74856115d2da5343c55913b33e90aae688a58ac8b516e4b98713d15d2d25645ea42157484ac8971aca59a6242575951d45645a4acabaa68525212962f6ac9321a34847e932ae84897b6645ed87484d164cc397b29659cb51ac484b488589098a3f55d25429aa59690264bcb4690967574484534b4b3ac3c065782f2e181f64b92a5e9875a42c25785eab20911fa5787e92e4a9875742b24aaaed98908c12d209d09d5346f04aaae4848b42c2baca85097a08b2cc50a9a6983158315d29268d950ae9691644294b534264242ae9692b2d188b1ac5a45745910a52c952bd9f05a8fb30eb482d5692c2909574ecd5)
(br 87
(k 9 14 0x2d21aa5342f57b1a367d5d56418ab09070bd161324608b098a7e85a45dd5d6ac68d7b0d197d5746256161cd54840d51a2e593616a2f4d30b0a9a2f4c552c57486864cb55841592d56914d57434c5349daf62ba0996cd6161d210564c55754b3545746657b0c51aa366b0b0e7e8ae2d206aa9a2f55d0624b69aaaea2aac82f4c915d1a24d8a69691993123325f559574c552c5845e42d5690c3b6632ac4ac259c598c5142698ef21630e0cede97526d5d35416a2ea315b35845ecca84daba6aa0e06ab46ae9651b306498a22589584fd485c30b08d53045a45ecc19595742dac197b52cb516117b41c584c10265612d2c386d54d276bd8ca8b4a9a8583a226d4d575a53552105e55d67c6657b2ce7e81927e8d54845e42426ab2a1de3f45a4379792b262abac187e8d10c52741662b4564c557434aae8aca42689aa2421aaae9e20c51a2568b70858b7574d54354d05e5592ca1a61aa3050b585212961a21661aa4d8d16d4568858b74355d265c30629675844842ba908858ef2324cb2a09124262b060b308b16662aba2ba244c39a2a68bda766a82c23555d654a68648d560d110c515d30c3145c8b09a62c26aa427e8ae3c83445e5592ca19560432a698d55d46cc5358961d6148413ab0a2a17a434788b91aab485e8f11792ce3c4d10409fa2b2625071826286290b1de2dc5a4859660c4b46359a635e366bc9366aaba0d118a888575613f42f261d2113b5a41363784d84db063a8c89695344847e932ae9aa2b8574575753f42d42f68394d484d10c112141c1022e460999574bd9fa628bd8624cc9793f55d05e94d575690bd9692eabc8d110b18a1325e4fd14d6255d484d51cc95)
(br 63
(k 7 13 0x1613742ea4db663596729632a26d7727632a5344c8b394b274733241365c90d13b21a52c8b14d2ce484a593a628bb8c529a1692422d50d1cf386b08b48aeb326281e50d365672dc15d264b51523f44e93d0d916a2e45b8bd56429a2645e873db35855d59c5843f44e97a18a43478a9aa59862ae52cae95913b04c93b3f4b95f429c5689098a04ca42bc86cd213146b296b082e45ea4252c52cad3c4d3)
(k 9 16 0x3f4ba9832761a205ba42458b49953063c98a0d62ea4859505ba429d9a613661cb690b0ab966195484baaf252cd3075aba242c389094b55cc527417a52cb30bd5e40d32d45baba31234d150ab9873042d45e96e909a21695344c852c972ae61c79059d5d2964b95730e4a85a4ccb861bb6549daae6acc3a42628e6b0852ca11a60b334cad0b3059aea699827882cd5d169314574ba986166152619752b414d57453427557484c50c397548430e5a4ae9755347902ea599991cd2155cd92dd0d19f0398994855701cd5d2f25a59f5346640f2b6aea30652c9d1b24d8332ae8aead23c8be93a1692fa53473304c506c96622c254bd29a26cb701ac9b2d413290959574bc8ba85b826c4a9663155d15730eb0a42ca812a52d5d2cc568e1936a69a66a809b2dceb296c38758fd0bc97a534ae999564584bc95d2f422c4d932d985389b4ed2117752d5712e67c0c51664dac214b30e4d9aa3c4cf9a60b921a34604aaea4cb664ecc90cc961484a598aab8608132be94d2766098a21626cd90b50be982629aa598574609322d29e82cd95434b08bca76dd9732f66ac354b089b61d212dc2facf82ccf12c2d98584d597b4853b02f587354a5936698e60ce18758448448561594ac95d1b91aa0d313abc8b2b0e1aa5855d2542baab89730e3597a06055d2557506aaba59409d31459b6a2ea605795852165425d836cc1a62b25a4b51573b4314698398deae8fb2cd9f07d8d92dceb70c9f03584d9722dc5a4ac9863384d8b0b6633a4c53d06296e1a61726a8b726d2161cef))))
(br 119
(k 8 14 0xd5186a895d0ae9e25a4574d50c92d2186bcac25e8b08352ad8c3b22d7aba0f1324584bd5a5951870b495e6aa9a0c3951122b098a29a2c2628ae845ad26a95e15d14c574b49361691ec07d574b0b264db665dcc760c5442d44e8314af18ecc86ca0e0c71722d5753558306d4d55d4bd2c20628629793557b2742bcf12c2a6ab229a5f4365750c71aa17a5b85e86a8bd2c25a8c341d694f404a8b523cd10c315e0c9132aeaee064864b2a57a9ac398ab082c247972060c8f584b29692d45c98e142648574b498e2d20c323d8732611ec18c9ae6b098a7e84c9592d25d4306654d15f408f674bc9a2324654bc8c1aba64c5cd693156141c26c15d1f47b1165782f2ae8c4ac25782bc5c8b55845255d654750578b50af0af23d875842f2578b91493125d4af172d78c56555d0bc95eac93208f18a5e4bbac29d8b98acaf62e6c39752d206bd6173c644c2af661caf5754d35521)
(br 199
(k 9 14 0xb91d61616e4a6a961722967e87896721aa698664c09d1e25399234c9087685e94d30d4b55c37210d18ab0b065396705f13c59d67484c51aa42d692f62cea58b48cedd8bc8c19672559316107eac2ba97b0bcac229a60d6754432ac18b90504bc8dec194d06b2f4d55a507028268d830fd1673559506ab2a68d4d1e44542f6539fa0be59cd56ec7b0c52a22ce4a97564c572bc67c52ca8b9e1aa34c366b096929aa5832ad9ac21aabca42ab84da0e02a2c1b8e29d612da1c72bccfb763d84856164c1921365c8d55a50719f136484a5aaee193e1fa33e2bd691931955a4c192a0bd29a61a963322ce5a5510c1594a682bc61b2ab0a4213252ca68bd0d60c39322f54b26c58441cab8585212659517509517214b55c6b584bd0950992f478a9a619a614d222a5858483922a88c097d55c5f46256114d33e60a42688a584b9570a6ad255d9f2962964d9660d1132a885e89929aa593d0a0ad24a8a596916918765561484af3548f)
(br 207
(k 9 13 0x2baa69750ed2ea5e41cdaf1752fa2eabcbbeab82ba5f49d315072cc2ae1fa55d9720c0fd15241aae32a5747d87d8f22747b17cc70534830868b91aa298d6b382ba6aa9a172888fd022264d9529a3c98e18e2e57d0574bca9a628284418b9574a09fa6aace3d84a9750c51592e57d06bd5d14d5ec730aca4217924490aba628a0825567167484bcaba7e9aa8395e24216d304839112d43049095d30c52caf22a29622255d0d0fd5f4c50ac95d5ecb6957274608b512e29a575cf5ecc18b6aae398de0bd15d5350b1694648515d2d2a583f55d03f47d5a460d5d062aba5a52168c306306ae9872eae18ae959664850a6abaa595e6a8c982ea859aa574b4a16315110952427e87eb063a8ca88a97510b5751117231460d792b62eab3aba7e83f5951852f2ae9492b2ab9320a0860aba7e92a5e859cc117a182488608ad0b318a6a8bd1f40ea7e9860b395a788bd07315e1672eaaea16464d518a4c84a9210a512a5491915d242629a2a698e2da175574acaf615d654a6a0e2b22b2534b6b462faa58be85d49932a2f5852dacdaae2b6578ad8ab8bda0e121574ad932ca83a8ba9e25e8b697b2ea0ad5d4f1534c30bcaae4f53b34c8f)
(k 9 16 0x151141195544ae92a0d54ec5ecbc847ace5cd950e197d5a59d4841516d42dc5edbb665671671652ce5659921a4ca2264c1675ecc998723c5e4b996705448f5ec2dcbdace63b6a0f20b73145a4bc9aa3255d0c8866d672dd7b2e661c5cd9354430e4785cc23d7b59cc396e90a1a02f26a8f22962146b5ecc391e2f2c99e2a684ec4c92a24259c484ae9952657d0aea9a4ec2b2b48b98ca94d5ec5e569484177484acaf66acc9aba2eea58d62d23f4bd85ec628fd59d5d254d541c1366385a87e8b0b665dcc720eae81a630e64cc75441fa63826cc709b3f587574136c3860ae6abb6615d3f42f4caaaebb80bd16a304fd57460d5119516e26d5731ceb5d49e81aa30462987585831610c155c0e64ec4db2e1ac2f8c9a7626cbbb2a17731cb955d7903144d96eb08304c51721727eaca0608d91ccbc9492c22e5b331c830d626d5761c9905caf241c5d4c3ac20b08b95942c25986b136cab661722f41662e56134ab9aee2c29daae5a84d85b93b1a63ac4db0e16120eca82ddbb4ed7705e4fd18a23cc760d5d4840b7694535190ad18a2e4fd5745e4ca8b9a9a60d510c99c308388f3f58305c85caf2534fd5d55d18700675749b31c47b261fa83b06064c8331cb718332a8386191eb3aa24a861a7a2ee30670d6707eac259c584584bc9673f55d05c9fac3b761aa0f6688b9161095574b390626cb71951515cc1a22d4baac2575832ce70d0718314d2c25d58723d212bdaf)))))
(br 171
(br 95
(k 9 16 0x1650ca98a59d6114d4345ccdd9671325349d82e57509b264b394d276d3859ca8a76524a6b5e18e2e45f42ee638d52324ca922d29d86aa9acf8685851a36345349d8b59932e663d514842ee63cb9a6a535750b1898aea3058d08b5e458c132a68b95d47f0b90995245ac92a9a4edcf67e0f2ec2e45dcbea921a329d3b29a1cf66cbf85fcbe9c1684c693a2c22e42fabb92660a9615d4642e2bb9634d419b33258da15fcc0868cd52c2c6b9eacbce2765344eca69762765356719b34e5343b45a9251263365dcb99f69aaea21a05e5753ad0d534494494b90c93ed3563ca58a58cd99b15d4d5449910c4593658c31a1a0a8a624d9720929d617c5ca6a0d558cd1a9a3469d9765dd77364c7a4a68c7d8c718622226c7dac21864ec484c7963594276c4aa25c8fe0c35c45dd4b29a49b9e29a087116b893b4d45c4b496d29a17d172b8a6a5e4931251314ec24c458c32fa2fad085cae615a3cd6d4d4a68fecfba62e65642f23b4b18c32e5670b49652f2cc951018ad29895e55d2ca5450d04e8c15748c89b2a20b498aae96d2a25d9aa9d85a99518a1321326293a2a22b4608f331c2f2ca8655893145b85e5952d2a89590c567cd55242c65448524a354564be94905eb1a1aa8aadacfa6a0c99d658cbb1262ce30459cbb2a21761f6d3ac60fd2f2ca8c12d2cf9aa0c08b4b2666cb1ab22c6b3aa267d0d5342ce5fc2fabf949275bd073023ceb18c6b1266082fec4965264524189315672feae9e6cca96df82cc3f4b693522d9f27633e26cb18258535752c654487136ca8ba826ced16a9a9512e44ec2eac4a6a13658d4d292544d569c5fcae8c0860abaa59632ea11916b2e46197f32abaa6a3365dc60a925457d066d952fe52d755855b)
(br 191
(k 8 13 0x1862ca5395b2c22d21a12f25c4c31312f2599e216e5a50d53416e30d5b14e16e5a486a9a16156d61302664c9186374584c097a14e7985e4b49aaa6aea4a85a95d1e21e2538ae9aa3c5bf2ea3046b061b422ba85862b2eb88cb9e618d3045f5711e6a48608df963036acdb3e598b72c6859aa19b2cc759634354d56413e6293117d2e25346fcbd23c37e27dbb336bb82ee86ab6cf81a24789ab86ad8e58435bd56d9f0efb76bb96617a3046297d0bd1b24f8548584beae2534c523c1e20d36e50d6ed7729c3c418ab08ba9e2ad806b3149d5f42b662ac217513a29cfd0d313a569e23f813aae96162412a698c55642c2ac97a3423c4ad8be830ee5afa3c5a11812ba67d5b1ad711252eaa691e61a962e25dccf8608d11ba04799565cb532a5e5992fa34c2650b2cc5dcb7354b0a9236a3c41a26a8da9e2b18314574b36d59f5343146c8d313e2da069a1addacacb84f8688d3434478f1182355bf4ed21)
(k 9 16 0x5c96b32a1721895dc859976553510d1aaa68ca96b1790f12654d0c917734c5c8ad98e9a90e0d9b0eb29792e65ac61cb996b0996e47980733144d96e639610bb32e6ab2aa485749b53465c3f8584608d65da7690852d5b1592428589a8a59214344d49dafa628534ba935296276cb8ae1fa3049a9261952d2908608bc9851e490a9a4d50b354564a69492322964d42ba9d9355f4c530c216608d510b1829086285f4fd1325c493062b323fa961525cb123048cab6232655970c2b366048ca16438b697118756d4b05ac85982438bd565350c51fa0bd58c7f0870f22546242f46aaeacaab62ea31a5e4bab7a12ac49210a914a498908438b4b12604c10ae9aa305752cd0b534c715b17a2b6438304955345d4c6985050982182be8d55241825086a8c52cd4d5641aad08be816b42cb3654d55245c93b48430e498bd10e29adf8564bead2cb8c494d2d25c55b52cd307997232e324adb2a0e291932ab5b2e684ad90e0dd1928688692aa682da5a55b77c838b697d65d4b197065d711e6b5879aba2e22f5254d4bc85a9711aaa481664e8c11a6df8bb0d91ba30478a16a6ab22ba2ba9d836a439820d3654d55246d45ada15352127d9f14d0c90b90b93c5850b9186655614d41a33c4c90d1853a4a27c61cd191ee9829c60992cba6a0549922f46994e17a2a2649e2a690e0f12b4478324f10d50b198a3c46094e30c8f53567029c9f2e41a2788c35352112516a16526d9709b3665dca70698b0b425c85a5753c42c26293a618538624b4ab6585df27c5845845982756130cc509b2d26a8b28a697d2e25a55b06a59d30d6134c8f52d8f)))
(br 131
(br 106
(br 191
(k 8 10 0x34e5f9b2a486c975534304524ac8bf3653d0bf0578d35ad4d16b2cead92515e1365a97e9d8664d92d62d53d5a415e2cd6316e68857893306b5a9a0af2dc698c19a732eb1a9290834ac197958cad8c19870489792fd5b69cb095931212660d8b58c5a4d28b70b33f5675349aaba09b49458d9d0ad136c58339bf1363161ccb196ab1b123147eb0618b6ddbf1bcb30909693141691acb51594859d0c4ab6b395e2ba163674c5b122ba9a876819d8b574fd0c11692b20e626d5d364484b495d2bcc52fd4b)
(k 9 14 0x15d2b60d93bc1831ccaf254306264932b62ecbf58c1952d25fac60ef2da2dcbf57465c176578bf58d2152458ca482c2d79692bd5d1690bb2b60e673d830778d62ec9ab3eae97e9d84985b5ab30656cae8ad89095d1adbf2bc39e2bcc52820aeb064da223165c8be98b5a4bf52c13a498fd0a094d2ec574484e198d544654a09fac182ed5d296534534a095b3f59f17b15d2b2534c505daf65ccc1aa22827e84eca6ad22765355d2961915342ec49b06a88f22f63065ec6315d1212d2a694b31450470d4d3f46b6fcaf0485511fa57816ea0ad24f4a68c5aa22d215d5a54b173544504ae9fa57b7e0544996548b2ba316544c98af24c5349d8c5aa232ab1b06e785a54b1952d2a682b645a9a17656d413f59f2fd6709d9764f4908a494b2b609e9492824c94d24cadac612a3149f67c4844845ec48aa25754b14d29252d216fc52c4f4a4a42cf8d62d21faa08b4a9a2a267d4b04caa22a2535694f429a60c6b08f24d211e460cb497324252cae85a4c514d27a908d98dab2aa88a09fab38698b498a29a504fd67c6343123f541292ae859c9d9731ac5244789b172c1aa2485af254af0b4a9a5d4534a882d44e91eb1a7a17d2ee499830578b75256b484ef61c1892d460d7d5a417a0bf2f4b55842ce5d4b50bf3640af2cc5d92a1891d44c8bd2d25f9fab1a823121412fcd906d17a255690579a20af6fcc18bb5ad215346dc195644bb126386c195e17e0632ec4988f0a096b2f2c184c976e195eb382559108f2bcb3ab616709934a654bf6442645c8d92d29e82cc5d8689692fd91535635458f))
(br 176
(k 8 13 0x5a42d4b4b065faba0bf574909695241927e95d2d2a08c196314d19216a23c9519215e306b198aa6a425d49e9de52d870c5172386625830c1af61a26546eaa230e654c4a423f54d2824f4242c48fd09317630d511411510a8a9aca941186e983155d2a2c1b9e5face04e9fab582ce58d690c38af2a521314634d1064aa21632ce64a424ea9a2c62d4ad8dd4f41de5a82fcc93f41522d4c95a54163c2bcfd2d2634ae869d63336a593b31413aa685747f13ea593b62cbc80bf65563534a59260c516ab183f4c9189314a4aba5d4344c48b198909f3f4c50c52ea3f45b55d15d346c4b16a5b060c55341a6b68fd0c395d312578d88d3abab198a0c95d4928928d11835756d1a70911fa92b12c5a964edab14d0af1a715eb1a965644ed7956d7f)
(k 9 13 0x324ac8c3acea6810a9097b484c09b232ac495953417eb398f5056305f96e26c698909ab3158358cbcafe2f6314c1acea69350e797e0fe60d674ed5d0909de3060fedface1a22fc1b2a0ac60ce0a71265fb6eb5b1ea886989f0548e626c2b23064b98a24a25cd92cc5b429a4b9776acac9a618a3240b55b5250bbb56ae9a63f8312ae9593146493ebf81cc4daba504ac826a3fabadf8ac8b69350ac9891fcc55757f03145a8e61fdbf59cbf52c52c58c56d8f10e6089d82bac3b3ea595931419f52cac949304292ae96a296909a214b29223c439820bcaba5453b0cfaba2baac95152cc50c0a961892b2a594107788d2d54957452cc7aa22b2909a24eafa0c8b0e14260ccf97e0be98a21c2f2928f2578bf59d5d0b3ab69e81de6496a0295992ea9e9de0b569463cb3aea5f9b20caac6664d95a425460d5902d4d94c45097e61cb3abaa08332c195e27a34e10a315b12d65cd213bc3142542184c98b2147983fb9e2bcbf59c4849e8db98715eda8654da97e2d69093d58c6242fda756c18a4786295eb3b1ea88364ae867262284b3aee169314c18b392a2ca4c450849ace5fb7e18a3f95b1ec4984997e2b6698b3049ac6574ad834d5d2bd870ad95e2fd6767c13ad59630c526c5b42e22f5ab5742645e969494d30539664f8c18628d12543124aafa57862cb393a1366c8d12fd7f52cb9)))
(br 179
(br 95
(k 9 17 0x17d37ea593b15d2d223215d6fc85b164e8b495d1a573cb18aeb062c6859754354d06259f15e6281aaac8d942c31cb09fa0af33e4ea32a6842dcf10b1aa56d9f5041fc70caf05498e30c35431d612bdc70c1b9e36a594645cf03fa9ae1b7ec5aa20c75445445854d2766085646ca9a4ecd54856b06295b0de9755350b042d9f15e31d4d10b505cf5740e630dcf5443f4458a896915d08b544b4b0619f22cb4a16a082c63ac6ab9ec1821a45b3e62d0b53593296054a7a31630c75a9adb821a45a1652d9f0a58d658c5340c9584fd2d2aeb06296ad95ebf87e0bd0cf9325a52552c494c195b4ec264618ae8c3116265512ba52c9d0992a47f0aea1acf8618c1ac257a9a16a4845458318b42c2a28697d0458eb16ac1ac257815b52c9daba928a586295d24c8595b3059f3441fab193b05452116a0c552c6b6fc3f58314b386ad95e05e93b6cd6929615ead8930489695350b67cd50a582d2cf96342d3d15d2d2544928d55044944c826457969574929820731bc4c9aa15122a48589119574d15349302654129a3f95b20c11939e4989605ac3309643b3e859666391e2965d4296504a8926e9813a5745cb9e398831b30a5b66cf8d618b2d6a883542d254525314af18ea58688a598acf8a885454d282c586295152dcf24dbf14d28207e8e6e783866295e316e7a9aae8579b731e18d24c1fa31d8b1d639b9ea8b062965445a437e578fd18ea5afaad9e60b491663462cb0aa25d54d2760a69fadfac664c242a682a2c5977365410648d9534a080baa9a6caa2c5a1a09d182a693d584a70930c4b2a45a1619534a5d4fd06cb2a2a2574c55349e93b062d4d276ae82d6a692536551434364b19721632baa6858caea9a4ecc916ab08fee795b0b90c4a425a41ccad9b23ad3d0d509d1aa7e82e46a9b23cd5118b17a3cd695042c61bf3f41613247f544bab164e822d690d10b5b1630cd95450d0733554d6dcb7)
(br 87
(k 9 15 0x7931e798132c198e7e8584bf83145e8b929cad9e6c382c2629e6ae81895448f2fe315b902d23caba544c5034abead25447931cf34954b05fccfa4ab483c460c4a9aa7e8e18d507eb86c18e1ab618a3f46a95b67c324628d56fd6b0e7b06386ad8adb3e0b93143cc796fd250324c50c48c970cfd60d615753b0345112d65482e51124a3cd6d1aa37e0c158d5b2dc3cc60d251835ac306478638d52dc60c90870d5b30663ad6d783125acca9aa3cd212d2c7aa29e811ec195b3f4ba862470d6b56cc1aba1aa3745c4caab61a524ac996b60d5103f4d558cae8614c497b6ecb5ab6cf82d2dd96b56c2c23325a4d53f43f4928688dd1aac986aad6a8b06c782f6a8a4a1fa2a22645ea4a63831cc1aa23065742f4950d67e9aa0bda4a5a47e82a2928fd1e4544ae8fd254d56545e96e27660c2f5515ac2b45c8bd1260ce96b1e5512965743f4953546e9e6dfa821692d60b3574bb48411e628575693f467cae97f56c2b4484b32ec790fd15d1fa1fa45ab62ec950b58c7b26a882a2ac92224a57569169484c50df9835fc6fd693f46b15112a20c1acc10950f236818a31aca98923c5baf64998334456464aba908909511412f2c18bb3f43f4624bd83c85457b2a4314b724c2a43c8fedf98eda8a89870c49795ec61cca9792d6a8831c6a966314fd60c3146a976192654b186e55119524258cc198a4782d2488ca9874855123232a7e9aac78574b1b12bfac20628bd5a4a90344b70585c9324b49a12f262af60b732468b12ae8bd9e30b4af661c5e44ab365b83146e8f2798624bcaf633660cc998ed7818a2ec5e8dd64c799d63541252145498a2ec61ad2c7aa205a4bd9f6574c398a344b70c195d314575513552143407956cc195a151242b581ad7f29c5fc6396b2b4c907e8d630a5747901f55d2cd213543ac6381ac8f32658caea322a4d13c54d)
(k 9 15 0x296534549261e2ad8aea1615d15c2e43cd892e2a5959119534c509d84b9fa18a2827e93a2d4570c124c15d3f4654b4a42a6a166a857452d7b304908aea320b4a4aae95915d2425a54d314c30574f33143f824d5d624b88484d11210f25a4ae98a18a58c7f03f487704754dcb2aad8b48464b3159312d29912d2ae8b59952d290a16a683b45a8f20bd5a4a923204eb4ead83b47912a3f9fa0b51892b45eaba1112b45c89358d0b5042f4182a68a6a2254849569111182b1a169e98e0c51922e5a706cac60b19726c8c918aa8886a9a52c7b0d91e22c2534fd2ec52c29a88a1a5845d431551062aa2929611722a256829a52ca73f4928f6d3878cdf8868f1172275c33b6a8ad66185c8c6875aa24854d1515045454b0b4a96187544a596953452c6548c969535633143f462563085b1632a534a0ac64b8534a592629658d5b67cb305351958c908594b098218d25d255442a25c4b496152c189274b4aa23f490a9a6298647b1e0930b19e2ad834ac593a608d92423062c6ad9fa0b5a42cfa166a8294d118217515d73d0b354f12cc0bd58c730b1aba5a4972ea18a2f5871865381695ed8b2c63995b0c5b6e61d0b2dd4d0398f13043442b6689523545a50b2cc5a4c30274d91ccad8d50d542cb74f45a4c4861aba61c17b14e30d4d2d2db818aa69891cc312a6986c3b7ea5815d34422cd5534ad96614b0f12d2a69860f15344848aa7629a9e8a68c5a766294e08b2dd5b61c2bab18574b4a9a628ae9662f64ec34eb196e0b498aa5986ad92e478b482758b2c22ba2ba3c9212d2628d953458d3d15d1692ba27478a9a29a2d27e87e8cab4eb18a68a59723757556cc313b10d1e21a52ba868f173d4d0dd42ca71fd7f)))
(k 7 11 0x2b230615e0996fd595ad5d2ea2b25d5112d61723f4a715934c5fb4e1615d4585592dd630584b71aab195d06a95e2d64e9690b59693065fcd558cbf1952ca33258432eca8af1952656b35431c579973cd21524584584af02d5492c2b48b58b70bc93a0665792746b2b6cf9e6ae97e0bfb066a8f30d118335458c57812e5c94e699fa2dd5d4853b))))))))
(vacT 142))))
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
(brp 135
(brp 162
(up
(br 97
(br 177
(k 9 19 0x5b809916ebca2a3753713702e4811dad398b26e438fe4d8cf0a915e17932a564af07a8dd564548ed33c3144e8791fa3d46eb42408374995642b4ed1fd671360da0dd16a2853531e5ac990ab1ba1bc2645c8b516d3458f0b50cf1aac5ab21422b47e9dab390e0cf1725a46d0534b493621c6d1672bcfd167354c703741af62c8715e9a8438af564637645a4564b4a1a1d6a0b5a9b8d6262195172372d9902179172759dab38b71694dc2bc5a85a8ed6ac3385a98e2d23ac4da6e3581a117219aac8ed6ad6719c6842d57931a5b82e5790716fd371fc15959c62d373ac2f2d096b16e98ade478685291a1316b48991a115e15a2dc5118b15a264578628af145cb0ad1323425ad290fd0c2335792d221a622b25345e4ac9693345784c8d084eab2d39694346e4ca9572d2c7a2a10d09a93ac793209132a5ac9956431d693746e4b49910fd21a234a919a08d179204ac99559c9b95e26208127454a2a534991ec2bc3345495a1522bcb58c7264cf29c2e2c598503795a3f5790b495e27454bba22c2bc5a5ad63c62c30a5e49b21c26c8f3b4654654ed2e22f2ac8c588d07b17262ca118a2b23b4b58d6cf8b99693566957f0611592345ad69165356bf8564cd13ad38e21793b42da5e4ed67d4103f45d4c44c45699d0fd15ac58ce131316b49590b4a6262c812bc664509312d2668584ce8a1664285592758f29c1695fcbb9af5ac2e5590b50c729c2fe5dcc5ad6564af1c45ac29ced50415235916678c79710c716a3f4684c78ed1c15acb68b89fa54b7216b16b22d850d3a82b6a5232a1fa3343f466b4a5b5a10335c16e56b0ad141344b58389413f4ed5e433a4e81f772d8b654ce8cf6941ba638cd705595bd07)
(br 168
(k 9 16 0x5099d195195644b88ca883b1e5c5b92e4674768fd0cab226e58f0fd504b8af20fd1bab88ed52429218f2646e94969ca71150f609933a7596965cb718e1fa1952b470ca09fa375351813b42c2538bc96ec7a0ed584c45b8c726e5c96960c26272c8f13513617972ceb94131e53b2e09933a26a568ed3ac8a8b89952b263cdd4dc6382b4ce8dd1fa28c6743f4c08e98c6fb99729c5bb1e09d2e463d791ba9a85c828d8f5e4ed19d09d3555941d8b0ad1694c40b92748f454454b48bc9b92d21ba6e4b4b1e504a765c638c598f32e31e13163dc329c2dadb8468ad0ad3b4a918e6787685e4bfb4a4e8c75bd075ac594306dc8c71baca97916953428426241cb91badc86e83f46eb2a989076643626758b1fa62c628de534b08449bad588396118b32a6ebb6b483f46a95e14e629075e58f054b7a31c6bcdd07eb726346ea620af15267a0eb58b094d15a18a33c8397208f534628478a341d793b431a6e84e8e516b3759d1da16f41c6782ec8704ab2a579ba6a818e67afe5e42f2578996ad4d56567179018a525b9655792dacb8b38635955e4b6b1e099654c89650568ed1fabc9712cacb85e4991793158f68c18f3741aabca2ad28d785c97931a988bc96d4546eb72b58678dd16f2d69a865c3b4cf5e43746946eb2e15a6746e99eb587e99d1bab7b2a0cf665650dd22a61433c2ecdd3555962d57)
(br 114
(k 9 14 0xb529a0a496a6e4c88b59955bd3129a4781b93222e5311fc8f0ab132132568c508915a315692b25042b56b1acaf0b116b2b44a4c533c2b2758b59412d2988615ab306a691eb38204518be0ca358504ad0d11412b46b33d7719c23c17c7f19e0b485e1652d2c18cf17c1dae096b1494d46b6bd770c596f63c7696b1412b45cb1e33a535590ad3b470cd7ad6e085c9991a15a56d04c8be1b91725a43791e0862645f60c67b66b390e1722b46440dedc9912b25782de60c8f6fc62db15a48916732e2ce5dc6756f21c59c564a0ade479d61bf0c560d695353709505b4b7aae5a47f23c0f24784795e0655a5491ec132274584b295923c65ade55ceb2dc674868ac96b2bcb689b8c7ace585a129231e08759caf2923d807928cd989959cab90e0912345a4791c4cf1672e6264315290b394b2bc62ad2a6863c7911a2ce2cad38ab93a3d4b485b4b93325a58f62c4a45c98a2ca5a4b58664d58de5a5672bc5a5494c4a7)
(br 204
(br 87
(k 8 13 0x8d1596cc7d85958b1fc5d9a33061791b121a1bd2b486af248820ee7b1ecaaca0c7b1631ebca0e2f29bac2107655595cc1151bac594e5fc31656498823471282cf94ecb80ad13a479765b8c76dc0509563ec6765d770588dd224e085098b2f2cf85857f0bc96932ad999767ca7050b42344b693133c31e6fdc31ad075ac334bb9611ba31a2ecc19976e43f466a820fe1526783f46eb06358c70fd1ba53b9e1ba156988c6a0ee184c4654dd29cc198f356989693663d85adb71ad169774c7b56bb8d0a0e3782b5b916d1523224eb625e46a898867b1a5b45850733432a5a53120e7e9020f516a2ee33ccd1bb366354de8cbb6e366e19bab586a9ad19a435410d2ac2caab2b383961f6cb8cebb8e489129c638b48dd2c22ca565974dd4b)
(br 69
(k 6 9 0x5d82a5b305f11ec5ace2ce1fa98aae10d1fa5ca623ad6716e1714c475aae4c8262b596e1955ac7586599eaba921651ac2347699e19e1ad6b1970508b93b4cf59d07)
(k 9 18 0xbc8548a10fd2d2538dd59c19a374b4acec1855ccd3ac37460c67942bb8c783f85199ed78366c18538a333dc316918f4c4758c7aeed58538678a72ac548f533c6e98f1d651b9eb3853817ca70a733d6775c5ccbb875b7e2ee59d834dc31e2e44786e94ee985199eab8204468fd28c3747e9220ed224679522f214e2888f1591fa3549f1da66b2ec587e8508750ca668334488ca2346e8a114ee1814e4686533471152a484d419a53b1e565730a715265c2243898f0c794ee199ab5828c234a90558810e2508548892b4cd33d6741c0b58d1374a363c11a518c74342b48692213531e2dc41d6b5941469890759cab9fa0ca234a92642826556705cb424d4caaae2b25b4b08a917275829c5cab28a8654b59971aaac9ba06a8ed505672ae5b41771baceb8aac85dcc7b5629c59cbbb06b091202e88159caba624540d60fd1945a972b3865c47b1a3f453aaeb8860c3f9ba21a8a88a8dd7542248a8dd0b58a7375356756119d16b32a6e86e9d611e8aab24c8584ab96d3ac55c4d4d09ad5accaa620abb2ab996d06bd5732ed0ad65dcdd5242d6478252b3b56358c78949975642842c2bf97932ad285ca82b594e8393a06c4cab725a5b359cab8614bb9676e4e69695ac61430ab3b06e18768fd2dac7829c46ada22a342b693a040942344cf06890e759da0a73069b9ba0b5a622ce7599a3d44dd151673b48f04499a3b47586689d454b716d059d412746696d16d63d7705099a6785ba2a10e6e9aa2f265431eca96b282b3847a2a374fd62c454988ac88d6742d65dd592c217756458427d594d59d37406b4c56708f14eb29fa4c823c65c5c8c7ad2504a70c598533a509312da6786b5ac5e40a77359733aac8c5979594565c305e5612ca53b1eb98668768d617928c3745c8a121c0dd21d6b1dae194133d6741c79)))
(br 213
(k 9 13 0x645692525397f33a0dd31db72ee4d429cce8b765d592c217969432ec88c58dd2eee699d1245dc916955927408f3accb96e05a95a3b5650c533a1dad2ac28391606696e16ea6ad205ca0e274ed04e8dd654b88bc8b50b51393749d0f2bba6ab086e5791fabc9ad65c2dd9d32a70c32e5dc868b76cc346bb8bcb2e9a95e0cb95e2dc2dcb541c8b594274c589909913a538768cd0bca2a4eb2e2dc62c7d97921abbab2b9831e2749f01e49915a2f86b2bc1024d44eb5e43aee0dd2d210257aca1462bc4eab2099316408b919a29a54821aac881264c593a525a729c0bc88e518d623c538990ed29aa081ba388d51322f2a6ab25849d0564b0afe23c6b14e5798ea5862c5c89d29c4c4b49771bac589920ed990e15e274548b489d0c713a54b2a30a2a4c696913ad88de8b49fa5344e82a4ad1953f436673d915348b5e420e6e8fd152b48b487ea829c95e0838d6579aa08395e645792758f1bc274254868c52bd612e25a4c8854a1aca9b106f29a33486af20e090d2bc32adc916b48655291b14e5650d0995116de8cd21abcb6607e9617f4c88dd5a46e49c8374a707e90e458bb9b92c257ad2d8816ade95a334868b48a15357963c810dd19a534578122c8a9abc83559d185185674cd09d4354106e8f234a35447b160dd5844346ea9a0be6a84e8d511ec595e0dd31a675a129a4cb2aac83f48714e0a72046e8358a71ba6394618b504315b923c1462b48706b17223c28c5499e839161fa23c2b2758dd62c5e44789497936643a0e29c9d3b567)
(br 222
(k 9 14 0x2f2584a695914d2c2c689c97929216aacb3eb98ac8a0a720e20e260cbcac211aacb3e16a1071baa486e997674d5564910c522a10e6ea7215a3f4a96956b17732e31ab2829d372ee1522343c902d082a56d29a9a8674bca72c78679bf32eaca960dd29a224910fd03795a3f5792a437460de92f21aa0de5684a952a0a721912a45ab1ab38d98d99595cc3146e8fd5ac179204acace1aa10732e488a92b441c639ba12a7ead6db8628d50679aa152869021aaaca96b481ac678368eb23c254584b915a1722d4568d643ace0bb23c32c1e48f5bc2d2b585a5495bd972dc32e2edaf0470eb65c6799609f16acb8bb19e2f80518e2b696a454a68fe2ec8f55c5cc2bc16257ad61692bd6765c2d26284a8651722d428c5c8b5315730790c528c5a8a959ccf0b108d1da518ad05e5612e4949492d42f2b08ad2a56f41c8b19116a116b0820e534a09226c4690b0ad610d53463c656443f476a82548a687694d1c452c62c658a718aabb1e33ea08f2bc80d5374a32245bc5fcc291e29a20eceaf259c795642deac96b2da59c1a226c478da315574a4534d095916d2d6565cd16729a2c2bf9950ca1675645491ad2883a821675645b45cd612b29a9ba9c8d28dd03f535342564dd24434aca97716b375390b5995194a95249d)
(k 9 14 0x5acd89974a5670cbae62d6b3b021792da62cd188a9071ba1baac81ad071baa4b4a18e2dccb8c298f2f210e5e4cf0d683ad2b58d286e99535a53486ab2176342c18de27236660d69205676dc09b8d99024356953420e37453b2aacae63425dc5dd81083a6abc8d0ad22f2274c5ab2b5b3e053a6a6859709a8fb65cdbaee3166746057963c60c322d9997205690cb8a7177684810cbaee9aada2ee1ba334fb0cd21a36ea6af2aca9610727c2dc4fb0631c1075cd592d62ce0a359cc760c6b16706eb2eab8c59732f265d371972dc7f028da132abc9591674c46e81e5790b39575e54d2b211a8a865559374991a51321e41e4a6a2a0b996b65446a2a375392522e4c50bc98b31ab08ca98535a2f2235a50c7179694a15650729c32a5e59704d59731e2724a58d5942f260d9f17963d6120e375972ee2f23edb30dd19ac58bbb020a74dc13abc8dd11a6550767d595cc604205b11f61022e6ac94e2f22f26858f15965d3752c2b4d28fb16e31c0c52f2d295965ca75ac2f2538ac97915933d071392b25e4c18d60ac8d6678eb04aab283b02139252c598f1392525e4812b20678ce18f614a775c33c274a71ad6b635672bdcf)))))))
(br 99
(br 168
(k 7 12 0xcf58cc18d11631727685e4344bcab23b5670bc95904ca0e5b833c8320e26ced62d6f18b1072840a941cd169429a654fd1a2c883457f5a56315cb58b4899316ac9692926e85c85798b5a4fd05d19b2c67e89d2ce1fa35e62c989ba4cad60518de1ec4389b0ac90a359ba688a68284a73f419450cb3b224e9be1af1ba59c9929a7694a2de10633c3d94d58c1da41cb494d58cb78b58a559c6b16d29a2de59c5296b18b5a4fd6d541)
(br 177
(br 85
(k 7 12 0x37da116a29aac89bb9e5ac19a315691a1674a689956468462ad218a9494a0b2af2d08bfa6a31a5fd6b4c4a70b3866ab25285fccd03b97f5e535014ed0b0a7e94a98ade14a4c42d2bc8df0a5655a11992f29a96b60c1023385385a89913529d312ce2048304094e0b59591e442a1a4c8ee1a22d45296b0df16a29dcf1accf)
(k 9 15 0x3745a8434768a56cca704c9312d22d2428e612a2141e49914a1acaf0bf9856ccb391e378a196b05294d2646e85c9da0995dc5e53711e2db664385bc7311e141132528a90529c62fe1a2e396760caf16e0dd20eb598329c6f32c29c5485a8a76d4a682656f19e5b81bce314e0cf262bc85393133ec28438cf356bb836d9833c9894d2dc20ec98c89852f2cf9af7ac3563785c99ee784d4768b733c28298adef186bcb98a69a768c30a5e4a137ccf13138db312c0b293228444b5e6785e5311ba5bc6f05e42c58d67ccf18d326614d2ade838839af0e321c5baeeb590605046fa62b782625a94a16f295b51ba5348712c9b0ac89d1365a85a9721412545a89d2c41dad58e30dd1352d698ade548b59fa3b42c50d1ba428768ea2d44e94e3220c194e7ead22f21442145e4fd19ab49061913f466835e7ead2688ed1e43442d2ca94e5ac6547696b294dd6845a41fa538ed1e4294549ba16f2ee3b81949b5fc2625a4a6b3e36650d7f04299e21a5cb4e538ae14a1a23b4b129a0b514a14aa68d614a32d6f26c14ada876a9a478da16e13629c4e9722de38c29c94a9a5483a4dd2625a8478b5169344564ed14e58906e68d085fc9b0a69412a452b4a7685a94109b09b1b4d288f3b56f0b50952dccf03b4ac8cd13abcb4e16d33ac687699514a5c45c541644c287e8d29dabcb3e1ab6cd7f29d0702146f3f45650d19a0a5674bfad60792ce4289d0b39526e8cd0fd294274588b914a86b2a19a19aca8a50bbb72b587496214ab396a2ca2cace88681bd69079112acb3a4285cd953f467cbf9832d6b09a21350de294c18cf5dc5b45287aab24d59f0d9993564c1acea095e05654d7340f2588a51722d5b53b4534504294a68f2da867ae6047a6a5ad794c50d0ceaca3222e4b9ae21da2d6988b95e4fd0769d20ca8f25398314a2c25fc83b6a59c76b3210d14e3c891564dd2647b))
(br 78
(k 9 13 0x2ec558b70812b2294559a22b22946acc18d62dc2245c8e910d565b50b74c5410389a220c1ac9f17614620cb7852b4a2ec7b0b92dced16f2e62fe5dc2b23bade55853828635ab2d582b8539061baa4ae62b2bb8cd8cdac221a1d2d2ab234a3a429d616ad6f1ec9b39e52cb596f20c20ee79462de4f8b796e39e5585ac830b596f20c431730e35ac454d5ade4f8dfae65ac6b1a12d6c18e31312d6b78f62ad9f0acae66ac1dab0883915564d5ade4d8961362f2525430b0959644584b5167262a097217319359cb59762ce50cbb9c62ce585830dd1931baac9675bd95143136159294584ac96b16d2d5152625c82866eac25645cc2825ccbb1c6d9acecab32021a5057930a5d87b6cd670a69da2dc66d430ed16a504c1a6ab085ccc594b2de4d9670bb6cc5ccbca86acb564385aca697f2962e659c2c2689411edab1ac5ac50487067c775acbf9670b397f5acd9aee379c60b9ad60d1684d983446b3663d8deb382954153473c5b85a9412d69aac2c185185e4df8a5035ab2caae65ac5aca687732a5857f026595374328b52820796ac519b31bc2d48159c7b29caf)
(br 87
(k 9 14 0x2ce594e304c47733c1dc43967262719ba1aa115262719fa1fa86af20b58d6204a30b10ea204830bfb3660cb38cfad63783c8fd21a3341ab50c98ae62d2b3a9a159102295674dc0b98de7e90a335791670a533429454899695672864c47a9bab58f65384d5792ce05cccf1e47114ab58b59652ce2042d69888163420c4788156419e4189b5cccd04c9492b25284c8870b2a7219e38d591c41eca494ab59ba5a84e4a52525a4bc8b49772ced0828c524a56956b0a503c8f62ac710b50a920e5dda52d2b099a1672cad29911670ca8ab59c810b28e2b58b75a4fd1652ce5843c9590a56442a45b8a517332aacad28681ac5a44cb2ab38b28b4ace528b096932a1392d2b28e218314e3787b10e52ad617f5cc1c629c6f1430a51ac7b10eb583d93716721d95564dd34410d4d4528d61fa334e30b51aa3347ead6306183294acb3e2b25b4529b35dd4b0d50a73067e8cc99a1b319e86ab20a76acc18c998b07b6acc1b9e6cca559d41)
(k 9 16 0x17326c19a4d87e932bc83f5692b232a6e9a22ca14d735810c0aca18a2e45399e19e535cd5e4ed026c9919a14e7eaf21795645b9a2067aca5357914d564ed1c431629ca6899654132ac9da5281312653516ebc8b98428991baac9a217359c7494d16729abc85dc9909b535593b50d15929a32ab28ce9b35a42f2bb8d9b16a5836686ab20a310ebc98b30a76ace2f22b22ee7698b30a2ddc10c5ab2585355bd410668fd1bab587e8dd344374679da0cf2d4262b5867931102564b5169169584d13341a22d653b420d11c43d8e91325aaee2cec5aca6e8b9977169169262ca97918b1c6b5ace7e83165ad652b25dcb3a0e1655e4b399e09f146265652b26e9dafb8b58b70bbaca5ac28d673b4264b5829cc1ad6b39faa084a8a08344b72d6b49121792547699e2ce988b58439590de688ed3750d06eaca04dd671367e94eca860d670dd594b4ad60b743459cfd50414e26d8b13210e26453ace7694a2e626c5cc2cee7b062ce4389b71c16b33c83098ace7181951ed732d65385c96960c730a726db31c72d61cf5add70cf35660d7f1734dc19e2ac5388373d6762c3f41fa374e35ac1ba679830a338c359a216e1a259cfd19aa0862cb096b72c2c45c8a51bada9da26d7719d99)))))
(br 103
(br 91
(k 9 13 0x37ca10a12d450cf508b0b5284c50338e22143c82ac4192a294c53342dacd97f30658cbb826453a7e55d795343564fc7290e2fe5dcaf4346f8b52849f88b2c61431f662ca705797720cc5334508af18a58dc70c555c15e7daeea682e48b142116394830a12de71c1167daae4383c8e55dc18a0ae3d98b29c71cbb906b19da18b6bc0ee1ca4190e071344af71c0f22f2ac95ecb82bc5d9f615220cd108326577435731791e43298a16958d43282177314fb1572c61f6bf8bcb3660ca1053af22ae314df1f6b982e4fb0bc9613445ca860bc8f26898a7685fc674a69615ccaf0b49595bc142b596f6dc12a3b8c594eab90e04c8f2254af09912a2843c9ca0f628465952bba1a2a8628a09ca2c61992f23c858cb54541e44d4b52d24e4a698ab68ba0f22bca6860d6310e5384a88529a6299a3320995e5952e20af5e4254528a910ab4aca5350d4c427e2d41ecb484c9961223b85a4508fe2d4833957706716b2e655c545c713f5dc7b1512ec87043aa232c0ed1945aa92264773ac0fe0ca284772ec658508b51ec1725e5a331609519ab5b2e34607662d6b5dc832bc1a237d690a11562657916916a285290992522e4b494a0c59796bc6bd774c44d4558a92854158cad)
(br 171
(k 9 14 0x5a9f6458a30cd1ba4182cad89950868a122ca8af2d98be05a916314810c526a989d6cb8d98d99d633619b6958b28cb184281592d59b0856cda562c314314a6b3662ceb1a758c8b59c2a4768530868c5344769463ec2c4629163385a85a89890d2f29faee1423b4569d631421a284a91312d466cd99d6098b66d197358c8b02848b6cc3ecb5aee5d8ee0bb06356b2e6179665776cdf71dc11620cb51490cc8bec59da1422e45d8ad3ec20c375951350b9294df1773ed3105844c952dc85cab20b95b42ec836650d71c1712eed094a58c4346eb16cc8e52c6b58459636945a98d21a2b4b5b32394b1a6a17614a56aa22e629abc83b4a6916508bca1ad9b5e16b2f23b4ad0e52d45ac831b30a11dc1da508952d4434768a90ed2d4b922c2e43ed3f0d997245862cbcb66a8976b390e0790bc942d08b985a942a481e45694616a4348b62c5f07b1c668c5e4b9b660833423d8d097318a31b4e116c5ac602150d1ba3b4568f64c816b26a26a40946c596a16a5244195a31815a548b61221be5a906152334142548856845acbca923d82da50854b16524292b68ed2d48522db321ca7)
(br 179
(br 118
(k 7 12 0xc6979272544cc9612ee3741776ad790a74e5a505ad8d21c2d6b6b16176bbb7236605f106d990e1723b8a70508dd2d5070c28dd20c2c2459721722b24e5a52ed8b1392c258cc55cc1ba518a709906d1ca204a3058c7b2d66cc830439634a49cb165396a0b52645397202149921cd11725db6a0b510a2a4870830f6b1843841b325e49c819d7710e949460a9132179132358774fc872ecad)
(br 172
(k 8 11 0x316538ab15e34a31adcad621a3744394d6546957907d96b3745e54d16b316868e086e90d6445fcc6b2a5ac6e486af240bc23725ac7a820c9cad63ed8d29a0559f64a8a73345a4b59410b112a2e4645632f2ce94d214790ceac65346f91a10a58c6f8b1af2534ab4342d4b18b194d29c2ee675a50b517629db95ac10e534af064cd58d6579327d9bada8439773163565781b32bca1534264688b9435790b1b4e17237464caf0dd21a68b3619a33a435b914d0a73346890d2c421ca6963375b365466421c29c83334de90d1cf18b386d2870cc5aca20e26597664dd5ad73)
(k 9 16 0xab0eb0a758c8d14221a688dd0b098d29a65c5594e161434df6541d6a690d2ca045b0666d6d0ab43466b72bc82ac790bb4fc2e46282158b4348b0850bc90a8685e485334af3ec434214df035a6f4a695e56ad215e1422b4bb062a9a4590a1692ecdd3ec534535732ca29a334b684ca1abb82eccd9975b486b72bc85345690a05490e5d8a7375956cc41c0cd6d4988ce1acab1061ea51815aa890a1766e822d992a23ae15a335cf1162a2539bec58be0ab434282568cb9cf326558ce4fc2ace55dc504408b988b6cc354142215b92826686e86e92a1aa1326e8d615266b4a2286e86e8ad1143a8b98ad35415628c5099a171262cc8c9a726e8961a5372b68d28bcb723729cb1a408e218a2e45a84e4b89321ecdd1ad2b44685e4ad1795b41391722256d2344e4bc95adc9027a95e185306205b71933062c4b08cc9bae185445b4ce9ea0d0ac2cc9516946e58d1bab69611b931a6b46eaa2efb8615a4c45cada704332b6951205b919927227240b4adbb166bc35a704d285d16d21a40b6ebb81acbb06f58b102265991ca518cd9af0b94348b76c2da5e42bc9fb4a5ccd7aee10d784b10948a92f21792d5bd2b4354394ad5b433260529152214bc99a2f286b720c59952a5511a14e4dd6cc875ac10d26454b321beb4829ccd0df2b4a6a522da6742da635991be19d1725dc8696d66466d8d2a243bc23420d7aca4399d664dd0c095e2ca6744e577665a55ac6649493904395a26577056ad22a40d6578bb1529c9ba2ca534d082bc55a9a27ed0820cdd65569252429f619a2e45690d10d16318c65d9b30610d15accad658828c6690d18c6acc58c995666dc50cbb0a10d665655ad77504a5)))
(br 131
(k 8 13 0x2c629a3357907295a374d1057af229c32ab9868aee4182c6b9b2a1ea2b466af23d8578a71795348b6cc54462d650b19652d4a6b46099272b294d12958d9516d2de322b1a82528116a4aca087544a6b2a15e2e6a685b4af2a256af217718b5b4b795aa0a6a2c662c1cab98578cd58ca12860b99421426a95e3357902e6a1977316579ba5e4d119d505591770a1021ae62f2b1a86538538bc9771425a90605ca86272628ca9425a91614329c508a895a12912cc528ced03c96329c2f2b09491b92821da5b46cd8d22d6303597359418d1ac8d1da458635df2fe6bcc5ac6cc96a1631025383e4a496a2c48b1771773d4ab3942f2b08ce8bcac22b5990873942f262c5f10ea88504a7116b19522860b09163c98a1932ee688d60509792049a8f65245c96a50428648876294e1906568ce86a8ad2946283d96d2048d0204a120c294a715666867d4318a14316a41899354dd2bd6b)
(k 9 14 0x2d4769b314a5ab063066f8334671160b51ad4315918cab1912f26cc2045e4c50df2f22a5a118ccb0a521a1912f2a1856b16559290c64185488316a1b31064085a8991422e4ed0834d5cd04a48537c204768ad2a466b423dac616f2e62b40c66fac65a8790632de27ec18568765185a8cd0b51740f22b5731515bc2d43c88558d3508501e483272e69492d4ed1ec10a5088d14a19b11a0a4b7a4fd6d2727690a5a85288690a5c916438564b5860d4b6842d472a922920f24c8b994913250b661165441ca544ab1166f8518ad2a222d7962c5f0dd12a33486825451a6a43466af226a564102b59412344d4a095a7a87a8a50b5a725b4810a526a5a4314c5ad610a28c4aaca5685299a434712bd9729c26415a7d99a0529595045f2d67284c80e44095a15abc8c53441293945495a769460ad18a2647d82b4e36bc470a91351da71b2e15a2f93e26a1a53448114a2ac2acb58a53661a55ac4342b46b204529a23ed7f0a12f20ad21a9a8a55042da628dd21a688bc8418e27db2e57815a3d8585ab34662c6b0fb0fb69c2b2688ed1f6c5ae609aa82695ab5bcb1b8e1462ca2cad985a8b921a9a83eca52ca16a2e5356ac791ca58daf21c0a12bc9fa9a0ab2bd0d0ab2c621c1ec358a51565785790d10e72ad60ac8ae2d619abc8e24085bc8734a5e4b18729632b5350b18d513250858c854c4a52d4434cb98d2da334ac8614b694219a5b4a68994c4214a68ad0a92650d29419915eb29632b42ac568871762bd0d4d5410a510e5341562647966417929a668a92ac438508ad32e5da7e1652b2d28cbaf25342c2868dd26419a409352b4af3ec0d65a8c515a2eced1dd77)))))
(br 101
(br 83
(k 9 16 0x10d55cb590206e96b68437ace55d311350de63c2622850710718c4f91632e55cb38aeb985e5732d621a1796ada159c21a3359555cbb0a1898aae06f6856710455cbca9241cad0408a52de2acb5a622d62aca101ba4e8ab5ad491732d613a3347b09d19a55ab2cbb3e14a41cac96b0b48a11bab594b2b2cb85fd432d62965ac27466ab2cb9561ca3783185a56f2ce5582b46e94a3065bd0d17f2ce60da10564a15cd071732ce5a59b306318b709d2acc56542de60c99505c707a952334628a09ca131342c88dd55c37459c5acdd2742a4cd6941ba2e8cd2fe2a2b48a68cd394a16cc730d58f615acb820e65d9b346bc82b25a5975e54b0b8b360ad594b8b2232eb4a86bf8584ac93a09d71dab1435456f0b696f66c262b896d2ded197918f2f2605b355c13acb863d3f26409d65d43262a48458dd0528c64e85ba7e62ae64d85e53122a11a294868ad0a68435952d66e8f22b4a90f927e72845579274991690f92d2ca84d51527e5a47caf25acc5157063cc191a306b697f6c4d19951a5322bcb4e5a434a6e46e9023225a5790c69021ba56b2ab3b423561522f23985b0a097969c6372c18a3c86f1ba152335a5131285b319f31e3722f26eda55bd6b41d631791952f2b985288152cb593f0a094a1ba2344e86eae6ac82745191a21a274528f22848159c63cbf8a596b65d070b98812842343ca6217932a2f29fafe0812d2bc94152c13aca866af2b98e084799d0ad5e4a1b3eb5b2e1ba11a1e41baca9795cd591a516910a2e6645cf654a094a042a1a3c86514240ace3d8c794b2fe5ac17f6cccdb2a5ac504ca8ca97931e2b5632d610d11a374796cdbd1952821ab1ed632d60f222a2b40ae6896b3745090d1edb3215671bcaf)
(k 9 15 0x2845489d14a2e46cc685a758c344295413ac16914a868dd6542e6d996317356418a284a69160a12147a8c51bc66902bc810a52a62a095e0de14aa096b14d15a1b31bc8b05891a33a4c85ccdd30ad9ad614a2b5412bc1ec519be0f209a8f24e90d15a5785784c4af38cb7ad619a4c45ac9893a2b41562b4994fc2b42ecc19a32d64d5312bd415dc770cb8b96cc2749902c4e3176d9ad611a688a68274794340be2e5b31d6458718bb0e35dd6b27c26cb184f84f9d613627c3d8ee2f25b4b98469d62bb2e0ca2345ac8b05b4eb66cb5aa23956f37d570bc9410ad13a334558bc8a10b122d6b0cd0cd564651ba2acb5ace688b5a8257827466af22bb2e5bc2843c82bcb18f62decd85ccb398a2b44e8408ad65db322c6682bc38b2e1a55bc8b5ac2b42bc2ac2b46e8ab205a10dd2f2ac855ad6b39a22de5ac5bcac9ea26259ce55047f41c05dcb18ca9a93a3d48ab1a1776ac31456976a683ca1a21a0f63acad1aa2744346a8ad5a427418aa690243453486ae60fe60c5d95a3287590d1aa3c9160a51e45090d1630bb2bc8b5ac0f22b45bca188f5a4cd1770b995e5dd6922a2950d3440fe508bb0af14a8685d85b5635bd31504b7))
(br 113
(k 9 16 0xa484e94d3ec4e4a49dabb8ee04289d3ec76aee9b8428a4859ca1952a895a0b59672a55109c95a4e9f64384f8870564a4aee59c7713e21c8515a578508b593a2bc564b085ad596149c9491520a555cc19672d69890a13a152439461670ba4381b959d6b2bc632b4a71571fa21c568368ad2bc08d1542d66e8d61632b24e8dd2f29b81b452aeeb38ad2bc2f22a8b58d60caab26ea6e2b4ab93e5a805a8d60f25349f9f65e4775dcab93e035aee3b8a0a6e5781832d652b5eb384d4b59592757728604184193213a7d8c6bbb9667c294459351572f25ac264544fb2f2b38da5690e5d9aa1562ecab83f47689d15a50ca3033a2ce7e90d1e44e88e50ca32c42d286850ca337459cab96d1ba7685dd3704cb66b3b562ee2b2584584ac9ba768429ab1ac569b35dc9b8de4e88b0759692b2b3957544bb21c21a2f8872c607b0de2f859cdd21c146439622e45a8aa0ca96959cdd27e294ad29c254429691ba63c528294ca9ba10a2950d1fada85ac63055afe3785ac112e796327e37b6a2b56719c29414a56ace5385dcfd1ba2b45286e8fd06f2b5674dc2b22b5770fd05695914abb9f69b85296b0b48891ba378a55dc2741695645290a6e84c8564dd0f242a1a1121bab59fada82444294a1393746f2b56721caf34459c294871690855645295e15626e08559c9b90e579f61591e45184684f8a51e4bb3b40749793b49f16315e43aee0b527c4e9631592f257a6e0af27e7e8a329d9f04394e09f15628d77087332b38ab9f613e1792bc4f8a31dcb519f0b1664579630a4a7e66443963174b494eb58559630a75ac55c539f6028caf1dd77051aee438a7504a54c4524b185389f2ee9f85dc8713e5785381523d8ab10e58ca75ac5d13f13e2bca52b4cd)
(br 117
(k 9 13 0xee2ce1022b49d0831e487035967286439da13e1b31dc274579934dc10a2044e8a895ad9ace55c2a421481054902d899560c873ec1632d4528ee13a544a304e90209d2057914a578bb05a85ddab1769b8bca0e578b784e9462a2ab9be37949654a88a8b3a5841e43ed690fb2854d0594b55243c9da2ae60c6fb3660c45845ad2bc8b083989b5b45d16f2f2378f21f650894949149584b52748105bcbcaae31ab196d274a6a62042831962508fe0ee2143f88f2ecad2dcc503d91e1f63b487023c8121c18cc18ee3c84f8ed08f1e59903b88f27c2ce5a8408ad1772ce2b4853ec7690e9f84d8136b7ac60bb55cc19634fcb51572de7d89f85a4e513a1e4fb20427e2a4b50b0957274729f65696e16e2ce3064eb3215a2de4dac66f99a16710e32eab959274315510408ad4dc439361573061792fe768ad13a9b8f60a33744784e84e99a2926e90210216728cdd56423c3ec47aae0d6bb983013a418852b447b6613a2b58359ced21cbb034a5053910a3594a0c5694c89022e25641ac408c558420eb09672b2ce8505b51612056d27423c194518b51691ec43902568b19370bb5dcc185c49d2d215ca51bf09bafe59d95564dd2bcd1)
(br 111
(k 9 14 0xc890629da316216e868162ce91a1712f25a8b1274f90584b9644161654b893a5aa2a10e26e59cab0ad0ad434a70fd15a588b984389b09b5cd0d2c61365696eb484d89f03193613a5449f16b59c2044c8a889d27ca708313a2c64d96e988468a71362dc319711575ac730b726c9d2d2366234b58518a762c4daa216f4dc538b758d1513911a5c4b489c89c9712349d03b89b3a4b4aa20832dc5a47487493a4dac65298a1692945c8b116a0770c6b7817d371ac33eb797306332eab8ae21ca3035ace064d5965d6f06b2a22b58b2c69b95605c8895bc509fa53458c3f44eade40858d6f32eb98ad2dcd509b05cd975653704c58b2ad6703d846ae64d85e4a496b5ccac9672822847329c2e65acb3b2e13ec182d2cb96e2b414aa58d098b59d3129c2b45589f16e2ce3ec52c569671625189b65c59cb0b062e62b4a088d1425393acc84d82e69b9065b96704c452ace14a71cb720c5042b252a6e69c9b5bcc1862cbc90e5a4106d984188d2d2318bc8f6b98ad0b494a2ae5bc559692dcb5a6253ac60ad20c3d8439463162d20955bd594dc3162f88321c2b45085a4a54c4a72ac5a416363531504b7394cd)
(k 9 14 0x1b306b2ad67060c8d1b32d6628ab0c18632d62d6b79ba1732bc2ad3f3149f5dc5ac529831b33742842145298a55ace3b862c4d8319971360c64eaee4f85dcdb99f1bc5595e9b815a2646326c14ab395e0c5902428a30b598359caf13609b28c14a4d95a3184d93e6e8ab0ab15e6694e0dd5cc366c5868932c58b91a2265ab1612746ccaf0af35e36e64d995ac6cc5658b15616d1aa5cc56b6671c774fd770dd0564529a118dab7044e8d595e9b862daf14e1e4a88bb96d17774c6357318c3824d44346e9732da6953f1a1274a8b16b5aae10629c1415ac31a7e5681835b4812e65c8a8827e2948118d9909f8a55ddb32b4d50265b35dc3266bd6b2e66cd3f037b3a5b4669f268813a2b577316d586ad8b15e3322bda109d3b4a8b063061bb6e44fcc9b4ac59af2eeb58748850a50fc2744fd8b5cc29c5953f13a5448116918330aa895ad99bab390e142142a68c189d2da4082758b176b981fa3caee02baee5188b2745684e8bb95a5d9121062ec4e815c448bb3f44e902176b98ad29415e4185289d2242bc3f92a15e1e49b09b2ee2bc15e41912294ad065c5daca29d6b0bbb4a2d5572de98814e274871460bb0cecc89d26d8b09d1caa48bb84d8892f20f926c44ab2cb95eb999a2c215e6ac850b7ae6668b99fa0fe5dcad1731fa2c2868c187e9731e43345d95ebb9122e65bc4d96901c42f39457aee5281e4570ac9612bc813e4d10a12e253405daee5188b1364e810a1e4bb5dcaba9ab98bb8b995e29a2e85785093622c9d09b3348104d8382b4a9abb8f20bbae6a69372bc173525a5274a5314b7)))))))))
(vacT 162))
(vacT 135))
(vacT 112)))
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
(brp 181
(vacF 181)
(brp 193
(up
(br 69
(br 123
(k 8 12 0x2d221c5147890d53c51d9b0a69611455054f0ef0ef21d3f25c4348e8a2b660df475490bc8df1af18a3bd090b718a38462cd78c53bdb3515650a4a3a2da0cd2cce11dea2ac217530218a2cc57a8ae78779622d223a33477a8ab0a9ab98524a6ad2084b86314d5a12d9aca5343bcb6ac2a285451d062aca5b4a88a8b9e2dd455bc384384b6ac24d42e426aa2a1a0e1152b0a36d98b09510df5a48751c10937cb08855140a9434b09be2152153cfb1412a24d46696d0658df5f41be628d11853d56d5141de2843bcc55151b02f90a28a4c94f062a8a53cdf14f3644247d94f3c51d0284851322f94f4554b)
(br 163
(k 8 12 0x5a4a71961415a5971092f2504788e33accf8a787599f29ea0886875af2425696bc1daa284d545109544b923605ca3a314df0235152e4eb5a42d253cb0a3a29a1967594f3141ea848b38a28f55e51d5449a9e24b81de10d514df70c2ea868f528a4d56f070853a8a6f828a86ad2524a6a7ed990e0a6a8a18a475693c4af5cc384b693508691d385690709c6b48428df5151d1454345a51b6cc0dba62868c28b5475691b71972a26f85a4b0a1a169435b76cd450d9a8a1e237c474e15a59f21c1526442c246b3e6ad4553c5340ee2dcc51b71be8fa8a10a28a7196f077ad25bcf1474eb3ec65c29abf8a291b65ce105a90932e3b9e21091dc0578df425455b41c23bd455844556921c16d5148db625e45f6cc0cd2e471884a8ab68315450e0bd65fd1d5a423ac2829cce9af6ccb6a8a3156167d4b)
(br 179
(k 9 14 0xd9ad215f594b1a9e0f16940f12c2928e143d631912be2dc434e10e35b44948a8cd16e385630c524a8ead2a6834a548e116eb18668549e24253f057d092c686875a4ab4a820fb2dc5343ac66a4ab088e887a2a2c653c1c23d50f1be65c4755f21c85066acab09c624a3b48e857ca08cd3ad6510919a2d25b911070ad21ea8790ab69720eb19a29c43cb48d919ab1866a1253d250f512a0a914a758d914692a3a78aa213162c2150f0eb3ec64417914ad290a6450f1090cd1da54a82b6823a788ed644594a68a51da8787a8d91da42466a82a8810d504769731dc2c6535792822ba1e15e2644745c8578d114a428ae29cfb384674668a91713143ec879c20be0e1264928fb0be708e3214570409f66f4a911f384a8b864fc8712ec58102364fb0f11be4bb86a781dca90234c52a26592e36264d69171102364fb02156d1dad883e8ed5e50f3ad970c509717eb4857ae603ad79314b11c287825ced0c558415e7d973424990788ed5445497310f3841c2234fb16d1252f2a6a1e2b85cd3f1253625e50f1dc5443c4c525c8509705f5cc4342a4528ee0a5424a73ec152428b143cdf6cc3b47a8eb1b26bc2d47692e1da5f8494849d6385690768df04b9da5bc6f932438af5cc3b47587590206295e708df5ccfb2dd45)
(k 9 15 0x1c33563bd4562c57ac229a18aa4ad215128a1dac5a1e21e0ed43cbf236d7ac621e0bf62c4250d58426a8785043157321eb685cc86a1e9aac2a28b4a921da24a7d83847a90236498a1ea8ade2125d4b48b4a1a16338475a9a52422a758a691526ab189a92522a84aa2af85f87d83850f1f6b0a8a5240ed2fd8b15ea8816cbf03345b2fd4158c384848534669c257822ab496f5b4c09d61792daa094d58d5f03b48697e2cc5b1de10f336a290d1dd3f6dcb713f21e5cc58435865a9621ed9ac610f5bc2c218b5148493f5b59f52c37cef870a1eb185150f07086fadaa2ae61c23c43050f0605453349a8ed37d4b0f14fdb317327e7790e0e11e22da585b3052a8a49415c35a3a2c24d5b337d4b53c1bea283154f474b693537c7a85c9daa580b52e48d9da3654b06296d3b46fa8ab98644b097929e26ad7ac65ccf103c47aaa2315af16317e258ef9d6e781c35f5712eaa786bd7d58c18b18ab296151573052a4a1633c458c9fa127a82d5633b5413bc9769c73c664362ccb86d985b8de94e2e25a5c362c2d28ea920988c55cc87b6623aa48b48d992e0e31c2c58eb43d514fc0ed46c5cb162bc28c5b47090f5b4a291d2ca384df09293528a6fb661c228a38d6d67c5f0474668e2a2846d1d26a18a334b2969514df08ead27895e5380df6bcdb837dbf282e1b1623637c7a8e10df19a455456cd650df19f38c5187110a37c92b7a33e2bc6fa121eabaa8ab688a8bd1090cd515250b90cb3c437ce306f8b56c4e14756921d4b0132a2afa4b81ea494972daa2a822421be11acfa8a7d87786f83bc7d18a4ba8a38c15e37c9297514e1ea18a778629be4ba8a38d6d52d4f0a798b37c758ef092935424a78a7a3a788c5a362825d49a826a7891552c4353f2d4a8886949086a12928a58c5aa25251d5a40df52d652a25252115127e7590e0be8ed19a495512825c8a0935434b757d97))))
(br 53
(br 81
(k 8 13 0x57ace534a494f0758f5534a494f6242bc2e6a294f4256d03c54f0beb393f06bc9753cf515e3ad510bb8a694228ab3ae61412bc9f8638815450f38410951c5f8b629c29c2bc53d511c2638638f141d4b10714e87875831d4f2ce25daf0a7a125f89f8eb43c5149f9351e20bba8a9a9ea2bc2cea288aad2514a08f2d5815ea290231d0927e46ce15cc4781c1c2b0825c70b4e14a18a7a8b99c2b38b79512968381c2a295159c838bec581ea29431ce15157314ebb86f829a43567514e110752c18a78814e205672eea29c28795e2ce5dca39d6e782a278a9e07892eb3b5e08aace7597e0205091828383c5072bd9f0be084a8a31ca75dc7594f52d7b)
(k 9 17 0x2b40dc8794f294a90545672c653ca90604c15b43d4711513841a270952af82f476a967798e1be15f29653cad11337cc727c14f2e43ec87a8a4286882c2ba8b957cb193f3b4a7846d5f374870a28a89f61f657870a7e0ed2e427e8e94f3c55f21c3c4a7857945172428eeb3814a708dd1da07691529a688a5384872144f98e1753b48a90926231c578f141c132788dd02d4b93b46e8f123451446ced1a72ce788e21255dc58c6bcafaee1b9de0ed18eaf814524a5c91ab393518278a9e4b97605c8c72945090a25427eaf852d6f27e3445297526a3bc85043d352fc7d976a28b18c138d7728e169282548e11631be5d43b46885d4ad37cb3aa216aa489a8569522854157c6bc778ef9bf1beb182a4ad1bea8852982a598e438504a5ade4fc1c6548b521c4fc10f1f6a2949296b78ee568c10a10bbabe52c2424555f53cad02a88957ca59be63826a8482b4b51be3051d3ed4727c0ad18aa29f652c22a4d4a6abe3eca58a5a8a438264f11723144385452523a23a2d462a8a7d90f59c2824748a88926a56850982214112285b752cc708fbee5fd472bc52c8792505fa9643c990bf1de53da72ce0a114f58c3c90a22a2122968a95f54428a5d4a88a0a127691d01d4d154484a2a548a09092be2bea7a6a568a285d4ad04856757ca09453b4a914b4d4df31c1452a2bda8221209f2b4428f22954b0baaeeaf85047921253ca895f0a795115457d092645149a84ca2a494df14b28a5049a88a9451e4928b69252be8490a4685e84d4a291a6f95124a042a965e97d264c5109242121212b690a544ef2e46bca78b0a8e57c57ca6ace2c62d2a39670ef2f657d4f214f125ceb0578ee15f2ec8703b43b55121c5790a2121da388a92b4c707698e838514b4b3e5bc2bdcf0baa9a0b4ac65aa820ed31d5157c2142be6390e2bd0f14c076a1e2bc8141c384878af10d3649929cb3))
(br 81
(k 9 16 0x14c4c925225070b7aee53ccb1662fc15a6f8f10142a295114d8b1611972da28545296bb8408a89e2a79da23614f15ccb17e528538b70b70a73745713516e638315452a2789ea0f114f2cea28e21e229e59d452fceb25c3366f85e48494166c109285350eb1be54a9615eb986e01b4994d4548f226a4483450915e4694e1413ac668af2dc1b44f8a0b3616d235733dc3d4424e1037c8d4242352514b43d970b7ae65b8b99ee17e2bcb985795143d6715c19a3854b0e799752d77098a825b8a5921179474a7a8e718141384f75cca582d250b3652d470e31ba2a2424ed29d1b0848b70a54d4514e109a93237c2cea294d28e7094f254790a394a15e5b8a08d904d4795054529e7091216110915eb3a8a2cea681415ed6966c37cb995ea383dd4153c8d4345f08691a23e448a114e2c21092eab6884a6aa28c715126a78a961c214ea2898aa220e5dd4b27e8783753121214d28e868f1474a7829e6e8f24fc3dc848d119428e769732bc8493f37ca7a1a38c3ac1e49f902182718b393f13f2e6a28515c31a24fd4729e86952b683c5472ce28e37c75a125e459d255a41af5150924aa0b3625c0a73d4c08eb59c9893f43d510585454348d823aa290d22acdad223622a86859d0910d5b5455cc2cea893f43ce108f89753cb790f06ac84aee51d455cd3511c2ea2ea848b3884adaa28848f524aa8834459a2a27e928424669be3850d5a59b0baa8a1664c55127e878970f521a2ea4fc5351b029dab292bb9c7514ed1beb996e07b99f51464ccfafa11278a9e0f132c8d92e11551c28a6f8eb0a29d6db837486a8a9f9255a41b742421ab48ed4fd451b728a3c55159d9b024a539a35dc2d26642bc6face4d58b70ccfa8a52573071892a8a1c28aad2236b2829c929752bc152385c92ea1c2a38d097537d090df0df544e35b54b65c87)
(br 89
(k 9 13 0x8512c8984284744290d3ecf7086932538be0a296f27eb990f2ec31c5b4b928a31d4b38413f65c4f3b42b07116e14b3849a96a2a43848795e2de58c58ca8abe59cc712c06ea8a578cd16a1c215e408b952c0da2a4ed43c2b29c1da3343c98e15e67cb78278af66c2d457abe23819a76856878a61c22e4147385692ea5350d14738c2dca887096a2a4578b9976a29f64384d42dcf531cb73222647aa8a43431c86842a8a2a252c2de4c885515093742be5149917342431c5c90d15128a9aa8270866887a8a296848c70b918ea89da0c72ceb18b1a7e7182ee495792a2b481e5452a2a085359f1cf5dc5146395eb98ba9631791daa89490e107096a335632a2a0abe1da1daa28769255343d4718ba9daa0a1e2983b46c8e352c578c70d919a2a4718c715e8785c8469c62823b487a262d94e0b99c2364990cd2121c22bd6f0549ba314668ad15e15e5da8a4083856916951ca686c8e105bd731e49916ea2a1a16a3342d454aea544e33ec77)
(br 101
(br 59
(k 9 16 0x528b52e47883d4769e25cda707a9155345a842a3a2a2769c61da12e054a26a0b4e15d450b51ea788548b538c4704756153c9f858ce31e2a687886ea1208d495695043d43747a8ed23a718769721da78aa215f16a504e3125125504a69e20e15cc2a4f10972e63b415e25cdd1da848528af4954117908112e2b54143d450d421c125234a294d3c4af0990812bc2bc9737c4759c1ba3b57516a24a2129aade075a6a12e8e89a9da848468ef2d4b90b50a7304e3053d255f42a49aa3a13e23a534a491a14129a57a6a7a829c5da6a769e20972e6a08cb8b743c34e5cc9f9be8e8a91deb98f12fa2eea58b74245b45b4a6b22545250df5d4a8b462eca7832e54aea152a8a4a15205b21c5cc5292e9aa122dc87b5e0af26465c568bb14a2e68e95214f17369c972967785dc3b5cf5cca58b9a1e9aaf209291d1e25a8a79b21e48d0eb1e21be504a79ba474a959d451f44247a8e11ba2425445d9da16a4748a825d093b4b90a79d63d47083c9092a2768548bb37408d3ac70a2a0af16a879ea21253cdd15c1352b45a9d63bc264ed2e5450c11522d243ca596a71859d1d0469352bc4f84693529cf50b7a6a769e2988758e11255bc29e58c2592e27c234af2e40b925c53ad202b8a6578d58848af5dc4b5cc1ee5dcaf52c4945d4b19be87a8a05cd2529a53caf2342342183acb515e2044b25c2a410c49443c531f4af27cf1314212548bb15e26a57c24ab990f2be548fa16a0b395e29d4d057ae643d4537c53458c32e7895ea2a4a14a4945a84c4af3c45dc5d9631ee1e23c826a6f8e15cc8795ea2a8246829a539be2dc6082de2d8b713e3e81e54522a28a84963384529522d44845142d41c2b7a8ab992110927e4855f11c28270a1e5793205aa120b542478ad2a082345b8e15a490a9a16a2bd4709a8b72d41972ce5dc53076b995e2ed4521d0d)
(br 67
(k 8 12 0x5287894f25c16733ea792e2ea5bc9f8708b75a4a2ae6198b48b4ade59c2d27782796a1c257ae62fc3042d4af0af33e5bc9f9d653c65c7093537d5f057da31452a24c45096153cef02a86ada732eb9a8a58d3525c4b086a7e10d37cf70e32966081be5aad21ea2d28e9e210d6648d9634855f0f11821823aca29426f8b912e3c41b54559c1e2514ed14e98aa216a10927e5148516a25ceb2dc282b194b1be3c41326091510920457c58d772de51cf13ac0cb8faa58aa2244257304ca1a2243e8a73c5454d40a897251c8514e6f884886915264434a52ece116c0af3c453cdf57c09290a2263c91a384df1e22be09f234df10d3847895eb4865d472ce1425e4b3ae604f9c2b99251e25783c4af08f91a4d478b2e2dc7792ea283bc5b9351f45a4710b71decd82deb4a8e52412e768df2053516e2f277967515731632de46c8684356306fa1ab496f5055f2d453)
(k 9 15 0x1ea43414538541212494a91822194e24a2e457a0e21a0a51ea1e2548f2305770df1772268d83ac8997311c2947091329d6f29ea38788b941c5b10929e1522123dd4f5147a85447b91a2dcb90af8a8ace5d47ba9e7883e8890eb07111a2a54f20429c5c89a97a3d4f10ec16e57d7705a4b9b2e6f8a89da57d1346c24a314eb13544c84865d4b08d18aa786288d37c16a9a8a7a3a7797223a22a32e8e9be2266ea361094d450462a4a0a729eb18bc90924aa89ea2a216734e57d632a2a7a3a7883c8750da1ba214a11312ce1772ceb983d48110a2a8b618a3d45a844c811a2468b99673748e8862ce47c2946288d0dc5dca7b461d8e223a374928bb9311ba7a9122a5091de5e4b394f0a91512c677a4a10914a5488791f4d43bc468a9474b51631633c45dcef173078ae6bb90f12cc50d11de1de1a227d095f42f6b88ef534f50af19714eb98988c553cb38bb3747d51457092a120629be3b47d06e9351da3ea1216e3142dc6896a7a8bd96314159c2ce898585772cee78b68ef32ecfae62ba8a0a7a4a4748d1472ce53cc505e573514a894f3bc1090f2b9a8a769721495cc5342d27ca8abb82cacb95f37c2d4ed44cb1a361ea24a468b38c55348e8ba8a6ad22ce32e87a8abb8af8a691d5a59f09294d28ab38535670b929ad3a1e29aafac62f658c5ed7d0c52f665c5456770c5dd5f53cf114c97)))
(k 9 15 0xa89151ea514b192527e4c8869421692c64fca5aee0e230458c8d06f8f22a49917c37c5a88d0a91824ca26538304a70eb28a18253853d5f31c550214a531ce103c9be4685445a5472c63b8b3a1e2c6869752a246c7d13528453cad57c2a27d8af8afaea304b1aee53cbf32e514b69352eacf96f22633ebb856887a264c56724a29624a53ca291337d9729ca905683c90a7584c98e2be4c4c11452d24544d4a29153ac2ea59cb7a1a4553124a5496e4383dc5d42e55f41c5317e1ba14138429a514bca3a504ef5cc2e50729e2f83c4570f107116d4f145058ca88fabc90947492849541076a79de11b1512e4ed16e36428ab99630b90a6ad257c57d6315f53c7d5e4989de2992e24a4d4768dd0525690b7515732de172af82becbb3ea790f17c5249f84d4f10f15dd310f128a869671352ceaf94f2fc2be2fca8a360dd2d25451b07d1730a959c5f0549da5fa8a2e48514d2924d429aaf93529253d7502c22f972224e126aa282e4848e128ab394f1eea893211b28a4a96e7d90e21a0b79da508ef41c17e254f130428a408c71724288396719720e878bf02124290e6e8428bf109374a504297231c24a3b4848f7215452845b6fc5bc5b82e48525c0495773b4a15bc638769722c6424f157c10aa2876aa20e12854143c530c104b8b62fc2c6544c72c2af90aa782551d24a0b6925504a8ade2de5b90229a53d0d0af1a115e408374af16743c53cf715c5bcb7514fb1dcbb)))))))
(vacT 193)))
(vacT 103))))))
(vacT 100))
(vacT 151)))))))⟩

theorem cube0 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, true), (135, false), (125, false), (110, true)] (rootT 1) := cubeAll.1
theorem cube1 : ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, false), (151, true), (99, true)] (rootT 1) := cubeAll.2.1
theorem cube2 : ClosedP 1 [(145, true), (123, false), (103, false), (115, true), (167, false), (112, false), (142, false), (152, false), (117, false), (157, true)] (rootT 1) := cubeAll.2.2.1
theorem cube3 : ClosedP 1 [(145, true), (123, false), (103, false), (115, true), (167, false), (112, false), (142, true)] (rootT 1) := cubeAll.2.2.2.1
theorem cube4 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, true), (135, true), (162, true)] (rootT 1) := cubeAll.2.2.2.2.1
theorem cube5 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, true), (181, false), (193, true)] (rootT 1) := cubeAll.2.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
