import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Branching certificate for `Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H2.R1.H3.R1.H4.R1.H4.R1.H2.R1.H2`. The lane checker on `Nat` bitmasks and its soundness proof are
adapted from the merged `Green14.W_3_15` certificates by Michael Siebert. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2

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
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, false), (103, true), (120, false), (110, false), (135, false)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, false), (67, false), (55, true), (193, false)] (rootT 1) ∧
    ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, false), (151, false), (155, true), (99, false), (95, false)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, false), (103, false)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, true), (91, false), (106, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, true), (112, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, false), (67, true), (193, false), (181, true)] (rootT 1) :=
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
(vacF 142)
(brp 106
(vacF 106)
(brp 103
(brp 120
(vacF 120)
(brp 110
(vacF 110)
(brp 135
(vacF 135)
(up
(br 125
(br 108
(br 134
(k 7 11 0xc5a8a57c852720a3aca989592f412e2b4baa8a51c2cd572be9a826a56490932a282346753ca6aee28a5354746c2a42f4a695926428451cb517a9aaea147234c130c2342d42f69e84c8df5148d5645649e97a0c359421446ae62b42cc538b9972aba6a848a18a71692a4cd)
(k 9 14 0xab0a8956908294b69752845ecb992a594a7159284684c09712948d0bb9262f66345dc3caea52a828d8685a51be0856946fa3e14b2865459d4842da21456a3610a5d4a1ab25c4a50a10a514e7785c5a10c314a2ae5db16468a88a892a8f8544b6b1619d2da8d8c5aa246a42a68458a70ad11e294a90851be534b691a28ea8820452b3ab6aea5854714e5482ed7714e778b098b10a37c5c54d2351b50545334234346b280be5391a3bd59294095544c32f414a2cc53854a8e55c5f0b087129aa38a6aae6184596b12615165ca714d2d60852c246ab2abb16668316b29751752954108d0524a72356514aac8618608ef13257ca50b98c4847b22dd95f064c618eb1c56f6948d564b50ad14e04988f17d613bc51c538c591e204545a52345997a84a7a28a22c1be5c8c32beb6828aba94a0a3ac2a29512ae57cb91612ae2be5c8ab91e7595a175584585512f40c490aa5ada08d544ad0850b3504ab88d2f4234539562f20be33ad291a06856d1d4a8aea16627c992b54542535030d6d1d6528af8bd0ab8f72f5515645a4a886445dc75ad252aca02ec598eebb99a3ad4105eaa257cbbab2408568cd07bada55c1265656d62c17d0915126a6197a05f9d60ab96a29cef2d28497a1522d4cd2056115126a5dc1525286649fa8216f2eaa194abb99a282534a893530cab16d075b1ab48a1ab22a20932d6b2952312564bc8a9286b497a019d8d50caf902286544eb0c6aca3dd6d1690c5ace5dccd17aaca8212e294568b6aae54416565d5104baa2a09572f5352e41a13347794a0ab1de5b4a516916d2d252902a683355114a14a7785296b2a54151525))
(br 119
(k 9 16 0x558c146c0af97b2dd214a4eb1860ab982544b0a422ae5041a155c908ab97614e49b162aea7a9218b55cbd8a7824d772f6aba42aca36668068b3a84aee3ac9096e0eb1225b84b95a528bb8eb186a68508b70850c32b4a94a41a5664458a5564112baa9a0b088b224bd97751c22c61ae6a082b4792fa14e24d7710e2e65ed4d03daee68da5235590a79761722b4870ac8a917249aee0f624ca707b2ea1b709373d770a92356b2dd4107915219c5d4438850b7534a79161122ae8f8a490a17929a564775dcbb2951b045b321572d6ce8d2ac28d85682b4892922a5652b2528bba9a9099aa28302514a5156b28a285a4c9afa478ab5642341165884c8b116d7d159186594ab30455c61816ab4ad6438bd8bd8b62a24386182d56b21c8f5842e6438ac841860aeaa395f5a5292f455cd184685a97a16a2b481584cd066aae16e55c152b597b16e16a305573345f065d0916ab597307b9975cc36e5b8935accd21d1b4f4161245510a29d6628a886357d2f25c8b29592e22fa295795142ae5a8bb12e15725c24d8b2f25c97a84a6a14a056896be833e52afa94a961592beb49574f414d5f5571774a4eb052ca529ca8814a2d44ab165ad7d55cc305a56d3042d29e86188752d090a89d609312e29c5a4874fca8a122ae0be30c43a1247ac20c13ac57cb98b480f64b8c15a57d0488c112eb494a1d614e25cc15654b052ad210e24c5dd6b584afa7e84a525e9450548b53ac2c2565092ac2968482124ba9675a522b21022954d15215224529514c50ab94e2a429c5491a2d655c55c90ab258823cb11412b42a2b28b493f504a92042dc548b99121692b45e4ac942a68584890b09123dc45ab25348d13f1693dc5c45a4a5ab2448a92954533525)
(br 117
(k 9 15 0x305293142ee7188f06511a26434aac9692965447905ed5f2dc2f65099309312e5baee9498a9086655917208f504a902355723c2cea095a2a5510a90bd94211252b32545210215592523882a4ba8af2942bca891a16d25d2937c2ea2bca50812b42a24b93213208159caf2154d01165b8995945694a0df235590bc9595f4b496d4a5090851520a52b25095e29a10228559165040a72a685281e48114a57ab2d2ace2521672bca890229a2645694a59caf2a24244c99d0578a559cd3a9aac92e04091aac8ac939534b782057b046a9a9c83c8ad08d3565bc81595a52dd213154505caa2055cdf2e42ae5a9771772a5455f4c50b6971234bb97906f9325e57d17719155c51c5d54b0ba9261ed575f45f4a88b710abc80c191aa7afa6f8428bd5e4c52e447a129a81592fa469020234b15f42f657c8d5655723c51cbda5211e609352d422c2dc7b05b97e2b56116f15257c2be5096f2dd292f53d05954b27a528594a50949592948d5b42941725282caa596929a528e31dd7750ca88ac9432a2534b715727e2d227e55d092a25685788b0578f65bade15152c296578671824fd7716f2dc2dc17d21ca916aba85bad204690e66ca95455738c5dc2d224c52aee9f821c60aee12e54a960f6b7a5215e4fc07b25d795d415218b604bca6aa5a1216e4d4468de9221bd2ea5b952a882b2b692e2cea882dd5950d212e4bd05c8b78b916aac84796e468ab9430a928671854a8a52850d4114a2862a48b05c4a95b4342b4a869f8584ad282564316ac97122465cab85a58b2dd655448133415159cab8b48a916a9f89f9592a2b782d4ab8af2a2ac8a9514811351511512342f56909a9454257d1742969a96a0832343045ead20ba8c152ca1b2e5fd7d2ceb29721612ca0bd564b2b2ea582d25bd7f50cb7064cb7ad2a1817ad9ad21022d5a54fc6044248d17a17ab48bcaca5354b5dd2931525)
(br 111
(br 102
(k 9 16 0xbd90a18d5bcbd97d2e68d8b3857af6614204a8a4234e2dca3a36a285158b1432ce57c2e5736045bc28acc862cab69597302c98a28a5aa2c2a4a2ae2862a56908b156908b485588d8ab2ccafa129e8388b495a1692925b9432245d42ac712a5450afa12928cc82a444a8a8d9090b4a624f4a288921286884a4ab882d4b70ab2be848448850c516e8d85d4b718a8fa8a1452be5a97d0af96a31a1fca1214b48a18448a116916a50caf97d1c53d0b55159d4342d2558b4a8610a5a54508108731671a9692ab25281595b4871475f51b055aca05c9092345aaca5a56d022d971c632e40a9650d59494b10a51422b462ca70b69975bcbd95146c2bcb682e48b156548459750b98ad59caf2dc1025656728ea88448b315a2e44084495916160cc998b32eb297b2e462ca72dc28e21c584812e4529520a3ac25c8584ce9122e59918b2e6585592351b5140a9116b7a124fc1612dd855a45ec2e56d5141524485b95f15a8482bc8316e2cc5590a52820c55af60c596eb7843a7ec68424a508495a585950af29eb2ad20872a417242969152584b7514814342cecb951169086ad22e5a11690ad2a42d2cb9725bada1455cc1993565458b5a45cd4520457d9f565255040a1286528568bda82314be8a128640a8a1e463457d2127e55d4905bada112a28514a5042a8a40a4a17b2042054f485691751424946282e6a2a4a38c908a395f29e8d91a0bd95f62ca795638c2da468b72be8d94a0c52f62ac5ba8a47cb4815652ace116aba4215162c50969494815654d)
(k 9 15 0x28a2d232e9093906049c94a5a85a8cb85aacea1a42578ac8a090a10a2a45a95e083484a553c2caaf85a48551cac8a394f2722be0b71564697d2d2ac82dd6918b55d654f4a54242ac2b22f65b541214b90132a090a2d4b70b5204af05bad22f25a4b6a825945ecb4ab208715eb29712b2d18cb9592d25c40be53c831562bd7b424a55150d1590558b90ab1c625450cb929559494594a680b74f55f28e94829453a7a53ca3aca84833ea3ad253416e2a56529a2545a9322d255c55ca18a1a9eb28aba9a52a62869820b697552ca889ca1a25935020494b2ea595116705ed21272b3a52a693502f6408a55a5670cdace5ed4313f26a5a8cb8b4ae65ec5a4bd98d59d39434af02657525c7b8ab8f729401746d5d57d4a4468368f712214b77c52cb3a5245822c832cca562c2ce5ac7b90622cb72e665cb38b90b3b1a5f4b99023d84949c91620ca5167083205692b2234428d2022c4190252ace9ca9a09c84347b565975cca596b4d433664d672d631614acd97d47c1675645b91a0f622c81214a586b4a4af514022d474a54514528e868bea6a12952c20c45825d7d2942fa4b8beace94a8a0a5564295454358b12c19715c2ce1ad7d1592ca5ecbe9712352914aa282f69cab22b2a2a1a05659752d452be1595cd0d4d4af42425c0ba8162d3b0655d095f53525cb929a30208159cc9a9a5142d6be9974d4af02b943102121182c68d98b38c684a1a5281b48494a4d431ab4a1a5c8434a529a28ac98a2b2e51c9f059d4d2044d42054d5140a296962cc9a9a408a50ac9022956726a8695e4188d850c4694a046a725e4a52d2a6a8a306060cafb4eb682c5395f4b94253517d28a5a44d4af0579452ae9aa1228a4e417d6cd3928ac684e57d4d4a54348b53cc5))
(k 8 13 0xa895f0d18b2ada0e252952282564a691aa28524a59812d22ee59d431595454d484cd055d3115e5b857ada05a8af2dc312548b555d312f41572de2bc51caba9246860cb7a8e54ada66a7a4d40c4942c8aae14f62c625755a490856454a8a08716e10a53cb55a4bd0a394d29e15216516cb755d31304a505a5674e4908b505b96a16a90ab209310a4c8438b72954502dd5929e5a82eeaca861265654f484bd165046926a79825785a4909455940752b5692de09328e568a55154104294a14a5f4a0952b68c696f0cc98b55d3d57c2e2cc97d145564a084285797a2c2a0ad2a199a8685a45a8468a1aee2d65ba42578a88a88b72bcc10a882954b21d9705295aab8a594104fd650a55bd6957c5a457d652962d6a095228253415e498ab3429f9025ac1dc4394ab4a86bb812652caf040ad22eacf90ecb81995b54b23452c2bd6950d77175081346a8aaeac99a1122a422465ca8ab22a48d51525)))))
(br 160
(br 90
(br 114
(br 134
(k 9 13 0x99054b12b18c695f5a459caf8971852c4539774e41522d2bd8d6ada9c89951414a28d6915f4e457c57c9fb1a1020b292ad22f657c5ecb98bbb122c5974e5591591592d24e57b2daa295e0a3ad2cb96d2b205896eac8a96241691c453cc5952c494a0e20e25b8a50c6892ac8635694a4af4c47142ccb1b5a0997557d15917758d950cb9472845886588f14240843851c7129c5f91ab68c4832c56aee3b82decbad61952845f88d56487046ab20e25292eaf8598bf15a0a7166518ad62c5acbe9322d62955f2a4234284ad10646ac257cac9325bc538be272264a504095a20c508b104c99628e57ca11c4af03c9061262345f05b15620ca70791025f82bd5f2b250b161452d2a384e59709962559040aee5ac20c57ada132c4ac218d2d26256d0c2b8aca8b095913f7157757c872dd0904c9730994e4770bf25c15e658b15b41325285b4875ac14abb881162acabe15a2fa614990b98bf21d8b0a50875ad5f2a4c3)
(br 146
(k 7 13 0x5e96d132a784082dd3d58c598558a10a1204491631664c945564948a582b2be91e51450d2958c15212ea196d5f4ac9355dc5b4a1ace13f2ceb095904a57d31660daf1672fd632dceb0122d2afab1850c46afa4f5990d1b32724b39a32ce5dc816c5635f4332644c4ac65b95f4a46c8be9990cbada2f54b28aac9ea1292ccb685495f59c31615257d6720457d2919723c870548b3ab24d4cb12a16723cbf25cc3)
(br 141
(k 8 14 0x1632922962ca5dcb77144f4c69891635b56b0811622343cab20b990ecb9770ad18b58c5b5492dcac9220da8e2296564389635d56d0d3aea9e85d44c9de57c67cd19932be31a65ca113947d6d53c0f22d2634b68faba86b56d4e44ca8a52840850afa1612dd8d0a731a2ee62cb728ebd8087204ad5a5970a49915d49c8afac22fa65c5f4ef6d40b32645497ac2aca1962cc29e58d7d2b24b862ca48972debe862d77166ac94e17a12e8f9310af85f6958b02fdb74c4b4ac65b82dc4b95a15a5bc8f067d6966ca59422965dcb351c5f4b28af97d2b4368d6b926c4a114716e5f4a90da3a8b103e9592d6af8ac859a8eba97a2b219b2cc56a8e11e5b91a43ada31658c2fab196b3bc2c2be96b0b6b3ea3952159284988b7b1607f6bc25c5fb6eb196e9ea122ee14b5b5470a3ada4f428e5dd6d27a598bf1d465c5b54722c62ca497703b9666bcc586dcbb949316a589717eb691a11f32c296469662fca95f4c3)
(br 132
(br 85
(k 7 10 0x9a91e2cc1e423c81162b6817ca762c98847966b684c89cada7a91a07915f41d6d05b8a37057d2da408795d41732dca7166b08fa0c323c5398b1663125f48f16e264f50c32cd6f0539b72c25b85f49a8a523c53b4eb1a7a09216e2fa9a8f206d23c4d4b326431653c5f08f0d61f4a7ada57c41d8b2dcbe96d5dca78be2d81f45bcc48be5bac629e57c5b96d1752fa5b435b164c4f5204ad)
(k 9 15 0x2dcf531a0e221c51cad07b1062d25796eb68b68b6abe0f56255917358d3d1651651895d4c6ae665c142a39652c6b6a6208314e22cb762c2ea0f62fcc196e9e9651595b56718b36a63416e715691953068385bd6514ec5ada0b229d3d15ab082f58529e5ac29e3898915a3622b4c4adab48594b70644c59de83b5e11a2b4b385298941cbf0c996d69cb3861b5e4bac628e1075b428eb69852d2bd96367c51ccb92ea58b698b0b73ac3365b8538b7564b19061160b72dab1a0e59cbf062d655ec5f456a6a0a3ad23889a95a26a51d755b54b16930a16ecb82ea614b6906cf85bb1683abeb7857c7d17b6145ecb196b2de2dea38b70beb4e2ca83b16b686658b33e0a762cb3ade17d2d65b85f85bb5ebd96d58d3d5848f032c5b88f193205752c23e84c88d0cb91a7a84d4439632043a8b7aea6c4811c47d132508b98b59de0817648d1327ab826157d0bea6a17d1045f4790b71475ec9a9324782c6bdb5a32a16e2c650a6a2dcb3b82d698d5d42f65bac21ab10e59c59cc59a72debb94204f2dcf55f4812b42841469a85f96e3363265f4a3a6a0f22a49318b2c65b91e468372a58974d458cb70ca0712348f1d42bc63452d975dc31a5f4ad2c211a29c5697d03e86d714a11c5e70ad2fa59c4d4be94eb186f47116737a52cad0c5ad659c2b5471b4f52056d51458ca58bea8a634b096517d08130ab28b09634f4a905ed675141ea2b57d17a635632c22c22d636ebdac69e85f97713130a5cd7b17d65d652dc31ab284785bb1659d3d57d29))
(k 7 12 0x16915ea78be9673ac59c758b49390b4ada5a4711324e4a553c758f55f48f029577053a967a9315952905b8fa5843bc2649c91a1f57d0a92f64d42dc53cb49612ce4791a2e65ec7793531a0a959494862d7b33665d695f4812b430c2345b8a518514a5f4d8952b48468a53642dc2dc8d04bace52c8f0af2965cd074e56d5151f)))))
(br 122
(k 9 16 0x494b3ac635ab789e88d0204b758c674204acaca8f85b86945654358c33aac97952c81494cd6645bc594acb2e2b2bb9070be9971b732e6151f564ef1c506b48117a66ab2af82945e91f564a3ada09ea8657cbbb2262cc496e33e15657cd95ac6b45eab21b14a44c8ac9de1d67244a5b150d7d49457c362db9771b2252624b9afa564b744d630b196e0b757d6b0af9c689a7eba85b858c5b98e5e8af96b0e32f5750564c72f42342f4c71c6b2b3a1750c75649f85ccb758d13031cbd5d51f5b53916d031669c8f235650b717b2bec5a7a5b56316d0c5ada5948d2e45d40be55818d8b2dcafa7a3122b40afaeee284698b52c852ea40adab78b68326b696723c17d5b4972ce51cb923409716d3166155f2852903dac65bcaf8b795f59c8f07731cb73ac16b3dc322418c341c4bb5e32e6dc3dd7b2c6a58a382c5972ee40aea12e294710ac91e46899041cc4902b695abe835e5ba7a2b4c596d17503dc8f69daf2ee2b57d58c5b5392ac316334beaca2fa4f59902b44c902be8a552cb905eaca0a52dc57c594ba8498a517a5ac61afad791e2b56331cef4242040f6a382e44cafa51cac95e2fa565131711912cebe95942466c5dd4b05dc814257d0425bd66c364ab2e6b58949b10cdace5f447a12a3ada468849770831653acad0b29124a46c99a19a588d684091f212be9321c624c41894939132364851992c42e223c558ee18b23c814240ee57a3e4696e37e4942b214b262e0aea14b704714257d14f0a5ada5c5ad0b19991c133a7654b4257d2ca568ac96d1752da5e4aca4a6682050919a5b4b10b59772e662d59062d592d6be96d1591b435ebe98316562c23c6d6b432e5cd7d19d5659916d16b2fa2dcad5c5090665095945dd5947c8d3bd45)
(br 108
(k 8 12 0xa92da2da5e4a91deb68b72159d0a916e3bd61204674a511f2340632fcb714e0b9af258cb723e77b1608d9be3dd7b0815b42dc1f48114a47cef5d458c6f82dc46ac628e0815bcb73ac2be5cd990b958cef4242345b94713105d5af5ecb6ac67b8b583343e8a56dc5ccf714eb19de8da7a0eb14aba87588d5142da5c89e98b2da2b427a2b49714e5cac611e3dd6f0eb19d0c58996756315a46a8a848a2812e5cac62c651c46a8a75a269a85b98b2de16e37c2dca188f1667b9022ac23c539770b32aca782dab19de03bada2dc8133545294294163294a90acaea5b5433dc9a97214a4d4c30a18ef26ab182945d4811323baee04b88f294a959c2fc1633343e902b0833481514b73ad25)
(br 119
(k 8 13 0xc58549692b2a28b197716331ceb4945a41615acb995f5a46dc21c931861b72dc478a746c12630d7d6bc8f14e63830c8f585634242be61869d6316508f58cc74253505b8b0a7e7584798618e1592dab19861c631ceb5d5252f42d62945848d6bc2c6be9615a435e5cd6346c2ee408a50830c35cc30d4b1e429c5b94722c294b09591732ee8f85cd6b392296bcada2c62c65f95918b2c6565732dd1b5140b15d4b191e16338c23452a8a5842dc23ca505bac6514a78b1b16584816642dc62c8f5648908d08f294584a296e0b096eb48c595f58c235455aca9494cd)
(k 9 15 0xb595f2d660caf8db95f62cb714e2daa3ad28985b54f2b229e16331cb95a45b45ba8a928418c718b27e20cb72be0b74e4af818e478a34e54f0831395b54529457c3aec5ac25dd9517d16e16eac8ea2956905596ea295e868336389631634e50d05bad29289c92513946c4348d95ea780a530a868e2b4a622c657c0f65b9a714e5dd350b70af4d53944cbd0b194717546d6d2860ad57ca182b56363458c584a315f2b56943446cba8a396716b28e868336639528dadaa282c653c8f10652852ab22ea11e639022b5253340ce94ac5975046ad25d56d17d2b21ab2deb3ad2a1a4a0b385918cb71464085bc2bebaa525b9422ce65a122725bc638b19c69a85b93505f8e32a4a52da392ac82ea54afa56412ebb8c704baee31ca550c2da2fcac90217e4b96eb4a4a5e8a382fcb758c5b42fcb751424c2b47917714ab6a3e10217e1674fdc52b2b68b38a5ab22dd43494cd3ac7b8564b90af9975ac31ccb95f0af2be5bad28984f4a52da5643ac50cb69721673ac5f54f2945b87597d0ab2be2dcaf172acad232e0af5f45badaa2a4a14a2c6be9592da10a1d410a2c94a28e2b257cbe90210a52a9e2b203d9025b95e295130c4ada15aca8b6a4a5cad21832dcb182144191210e25ca929423454842b325c8b495ea2a1a046906b195f1471522dd1b059d8b29c47c9f846ca72dd970949061691724695e0b92351f1ee23e2dd1b5ec08d2bc8113f236548b4846a365c8ba85b8832b5295b54513f2c60b72b251d955a4a285b83dcb1afa2dc28eb395916ecaad215ea2902018d9d18ecc8afad2448a90a7214a54342dab48a196d4a42cca904195a5b86148d18b1ad5e42d2508b965c8108121a52ab29299a4d4df)))))
(br 95
(br 114
(br 131
(k 7 10 0x14aa2858ca913d14217a488b28a15a46cade16b5f4a595f18914abe8fe2cab7ac60b35bc58ca58b2ade348b795f2958b23c31a468ad1612a21b45288d15ab7b1a15ab4b165585896d14a2da4e42dd612346858b3226356317d0932d6468c997d2056d26a17d58cb396b544ad51509)
(br 179
(k 8 11 0x17d3acb68b097d16e5b5692a20eb2b4668bd9933160a525d9b5b466d51514152565a70a953c2c65ad6d2be544c308f054ac2409d6928a296903f8a953c518a696d514a50970bda9a5185ecad05191a688b11fc15a28c812a4c3042abe2dc2de408a52a4cd4345acb697d10d2a25f423c5e85f4a12ee2b4815b47f0568fe21461af628d0d06850d0b32b57b514142869450ad30cc999b2044991eb691a02b57d1a44b023cb1af69e94521a5289e85d57b3125bd7d09e8a2adac18a2b360872b451986d08be9652a25d4bd8b6a8ab59025485953d2de2c62b420446ac2096b791e16f4f5290b7ada0cb5bcad51403f9022f9261522345294622c5ecb49455dc142b494521d0d2dd09)
(k 9 16 0x10d62c39ec5ad6084a726447f58c15a4f4b69852d22d286a123ad5f18b1662623ac28a4188b0634452c65695684b220634245b53132c424b095928a1612b2b494521d0d5bc27228a8686f56d76d6b08688f4255f0a2a1ab78868212c896928a4359b5bc21a668a508e5190d2ca2ca55831926848a28584a29168690eb597b62c0b622d3119a1262cc15a4f4668fe5588b42492ac60a51612b42c24097a318a31832de285253adb72dc2e60a8b16a598621a64d4f19c2da564b1b162c660c874fc0d0ada4d53121a51487054a1a544c35bc4a49882b46d28416562d4f2be26a186be8d09355b56323c2c652c2a58318657c8f4942fac697b09c959152a28d62c6102b695f14f28a52942126142528ba88d5653146c0855b4af8b197321d092f6316152b195f15f53ca50a69392945885cca32be549868692ed38ac94f0be8b72b2a29d62be5ac57cc326a2dcb30c319a1735a5291932f62dc594b0a6aa2a3e0cb1765085b8a762c2ca47cb7adab08be8b195a3345f414b2b4472f65949c94b235a562c27eb7a6208d4fcb5966b695617d0932d65b97a335290a114a0b0ada5b91a2fa1635f57b0c990e2dc59ada0b35b4b59634d4ad515090204690b0a120fe5a4c32357b0212408fe3349307f2955f0a696d5a4c6852a622d22942957b4246690a0b6a12508514a5186468be96b21212e214a52a4cb0972621952045399a2f6634584195584ad14a408a15a42b545424b743577)))
(k 8 12 0x9113505a4872954f2621755ac1515aca32dc28d3544ca9050aa224a24a4353f17557d772ce66858c14a40ace0fe3188b5bc22d630a559cb742428aa88b71935dc25c272265632a289834eb19312e5092f5351692a25142eeb48b6a8a5451f3342ce5b4a92a226a5685b8a51355d42de5b93536459d512f404fc81684acaee11e59cb75b4a899a929d61832f684869d634c40458a34c4b746ccd08d1631b25ea6a1292f46c80855a458d752a27597a028d3f5dc810b70a35dd293357904fc21451a8abb99a2f4a1494ef))
(br 85
(br 114
(br 132
(br 86
(k 8 13 0xa114f20420e25d7d62c4f41852857743453c2de5ecf52c6259952fa509310baaf653d4720e40ada16b41c53d475447f0b1afa5445b4a88a48f52c6beb161262d629cb1902294a391e2d22fa2fa3baee2a25a507284ef1512de2de5457b10704751c98883811cb4a0ec59312043168380dca116617c4f052d8b41c6b24d6d05cd7d5ec58cb4aa25840636849128e25c4187aa0eb6a8a0afb2abda1a468238630c217c294be816d705a1306a28d18916359171c1425849885a4a12056d1632da585450408995845a55f4357704511a2944081fc489021f45f0664988be4088d19c085334209023184b8d91222c6988d21e42fab189888d5b46162cb714f17531abb96305b56f57c71cbbac65b85ad4f1a72ee2dd6364c58cb785b8a716f41d8b54423c316a594f2c629e58d77284544b18122e0ad669d452f62da518b1ae67a9495f535)
(k 9 14 0x34e29683b1630c69d6328e0c32c6234b116e28e669ea08682cac5a7a434792dca502148d1351b49121a58823c3e91a2c4cd29c26223c2d2bba1a52832853d7d16d31a9885857716c1e49f8a506347f6bcb70c8afa5857758c7d058d7d25c0fe634a2aee5ba1a54996162544272588992340244475ac6d08511e469621754f43e88511a52a6a08d0b18fe0b98d95958b4f4468b29694347929405f5848d334b70b5aee58c58d8d03394718d4d4b68fa2c69e9221735bc359320675cd39035932c696108d5b47d21aa285b8570c49472dcbb8be14a618fe549660630860c62783758c5b4b1a9e11a1322158b0df53d971452c65a4514ac96965c32d6f1625791a1f48514632d6d0b6b120d63e84c8cb14636b1a08d5b4be99a15f264658b68a52150d5dc146b682d64fca888e3d49c9463e85787d4f45dc578b4abe8696e02a27ab224e48d0b99964e47d5f40565914d454b3e14ac58b75bd3d41c17b2d63fada4d42648d17d27a0ee0ee2eacba62bd90d2bc2fa0a2aeacb96b5b57b21abb8146b59695f4868ba8af5b54f51ca1))
(k 9 15 0xc686646258d1fd6308315ab484c8bb8a331a3495ab48568854e454a9e0992725a5771522ca5a4a696e31654aee6357b1392d2b6a8a02dc229424294d5a4bdaee5846f8851461422dd594e45f42ee5a5432beacac60508cb2a49cada1be139152d0a9abda8a578548b116931a58c8101a5692c69495a2b214229d69214cd02b5392d2af829a2b4815a44c82657b51459cac8589020970cebb94a9c91a16617d28e2047f14665952618468a69520b6b26be89309516d2fa5083f88d2c41f4a920569032e5091a1425bad217d4f48698b58d590be95216e14232ca95b459d5151459963244a88d91692c458cb38a75ac1dcb3823d7d25c4b14b10d5a46c8a91be1691b2b68b6a8a5454d054afa2a2acac6408548ad1669a986046b423dc811775ac5b8bb8b98812dcafa522d62dca90b4abe102a1865446ae61ee5dc46902348b7564cd05f44696ea28b1945264a882da508cd544545455641325684d5634f45154d364f5494624a687d0b72b453d4917530a1b2296b48a5a72b6851ccb9522bed787795f1ee29c8515a23451cbb8feb69420af95a468a94354f18929a29e2c6a689495a152c4b4214d53d490f70a79ee65cbb95217758ca68a73bc71cbb9972dd754c4a505ecb351cbb95f02f6a38a72cd6d0992725a50d0b6afa4085188b17715a1b75b5395f4a523417d14a4b94732c4a8a3966549861610a15357b1611615256d0214b35ccb095914e2c22beacaee5b82c2488b0ade5995266a3629a142142a58b128a15f52c993d507))
(br 122
(k 9 14 0x2dd4d0fa1b44682149e97d15a489721352442bc7916d2d615a489632b215947c793bc264342929be4287912526a36ada06747cad2e429a8f8ef0f268a8a1222d636837d1f15116e569729c83162589728cb184884291a29e2fab195aa28b18a12e429e538524b19755b4af85acd0a8a9a95a14714eb7a7a0a13163f8ad16e0b758ca8a7a2da59437a53cd0ada4282de58ca790a4e56d1b42b447c5998b16b4e456adaa291a5c9be8485dd250408c72dc52c638b15642f60812bcb75145645caa28f86754714e3162356d2be102615510b915a5ba126f99a1773dc335750c596f5acac93516f36e5dcacaea2b25d44d45b95a3359958c29a5b8ef5145b45b94d1c51590c62dccd27a53481036ada3169e94d2942de31652a7a9aaa228a53433aacb3252c15a778a68cd2dd7519d19a5b4a6aa28f85445bb1659456461a8a0c635a624214812e414f092d694247cc590a5c91ab68a396b07f1de2dca505446d2923aada5141451d56d2a29a95a316214a51322345b8a126216e6dc2dd9762d6f09916d2b24297558d3d1590b1852c4762c6b4a4ade428ad5b4b2823c3b90a0fe50aea66a121352b4468d095f066b165945942653d664a296e33a5b41b4ad0a516e234a719d27a4ca6ab18173674bca6a5b5634e462c4d4ad02045290ab184babe9e82dc8133457cb38b595f2cec59452355144cd9)
(k 8 15 0x1de5282b26f94aa8831cdf1453bca9046a8a0b4a7e58ca92942a4af036a720a52a54537d0d0b185dd4b2a258ca14240a70ea2356329e849be053ac6316a286398653c31658d4d0ad29aa79de16d58ca294f3dca5494d914d16342453c5b9774942b45c8a295147c28ab092521a11f244b195a5b848847d4521a50811a8fa8a434b951c29450ca8a8e31c2ea5445f21224ab196e0f729e33a4a5344947120459c7b94a50849418cf7204316a292521a5b972418565471ee0ce32e5b96708496e2fb160710fe6388d02947f5b44695151cc305b88e12529a5bb5e21ae39a70b6a52234f704096eb3ac6598ba9251755442da674c5a8a494a691a11f18c4349286c96318d4310928a5349291a5284a84888d17c71d632dca737c29c2a2b3a9a0c19a332ea39675b4a8a8a31a18d2ee3884aac2b482eea3952a2a1a1222862c4670b68b199950c672052538ccd)))
(br 75
(br 114
(br 134
(k 8 12 0x14316317b1469c9622d24e4ad0c59772dc2c45dcb7152bd89c9695b5450a11a229c9293929e0ad5a457d3908d5646d0cb0872a4b09672b24e4b70cb2a57b03d8b7196548b9a72b6a8a578162b39772dc54828456a8e2dc075126388b729a54a8a578c699928a18d10ac48ad5a45a4a28f22ce58ca9295310a90a296e15e59c2dcbe8a55dcb195265810e294b11fc54832ea2ace3162bd5916957cb728428a5b9631692ce2d25babe56a120cb2945a44c8b497732e9c9a20cb2942f6b49733456d0528b13455f051ca329c2945ccb3946658952a4c3)
(k 9 17 0x5694d5a4548c659c59d830518e2534c353c7a8bd9d60cb18930d4f0b38a932ceb15f17d3ac8f5840fa548578cb29429d3507d29a5b8234950fabe9a214d5a41463e9775b4a114e0779354e57d2da2885445b8a95940e2534a95b5a32045682b43bc5ba9a3484683bd7d16ea69522ea2b4d90bdace544a693232862c6181322a57d15ab28c18c35b54f65c23454ace2dc53c61a8e47a8a0b4aee75857d393d462cb986faf60b99525ec5b8ad65cbbaca04795a5b824ccd95ebdacea2a520d3997186a5b162d230d670568f634264c30daf69cb3ac62ce2ce538b182b5a762c2b4c4ace47ac214e0a89022c623ca894aba85b9352a24c9611f45447787a91a1632ce6586588f29415c5b89a95110e17651902508fabe869cb399732c29c8d08f2c420458d7527216232c9c8da50ada1675f45b4a8a8e14254535059d6d3d44d4b6ac64795aa28614baabe51cb39630b295258ca70a51635f42ceb1a7a1635f45b97a658a28b49635f4c98a286256323cb72b529424099152cf98d2d226a75ac61d6a5853c6c8bd0fac583acb716957d67167056a6a52c5b9673ac8f5845a42ee32d672dc364568b11772a4ef0ad31aa882846595e2b416ee297d2a41f4569b2b6a8a2ce2be59da12c61bd58c5a5971de0d89222b42bc5e9d6b196950d7d02c56328a7a8eb2dd294942da2e68f9af5dc5b5630d397759434e9cada296cb97b62c197524ef08f0fa548658bb72c22c508bb18c0d656926a78bb8bb99714a2c58b0b69975f4af8b72b42be16d57d7747ccb05495f53cb191e17329e58d7d15a65c0b732e658bb1f45f4ad0cbafa5645d5472f56d1632d29e942848a687d1262f45685e84f4a96a4514b49161695b4a12942dac48b6aeaac8565772e65ec1a31edb7175091535af58cb74c40a75b4afa3e4c457c8f032c4794a2c45eabe29a1f45e8a52a5a9057ca532c8b0c59af1a732e5dd6d2341f465d1f2a57d30d1b))
(k 9 14 0x5b9be0a288f5f4a92a27583bd6327a5b418e75ad2041b16428eb0594b39d63698ea88548659be16323cef514a512514a17b2340b8ace578b3b164196e16e2bc52952a2852a72868b18af860daf58d09021c23d6331c5ca129a925062d5f2c251c59d511af1de59d6342435e8986bcb923ea885e54f0b0aee8fa7215f2a23061ed632b452caf97502c86b62c5d4c6a62b197284a6a53431c58c22c57ad2544a9494eb2f418b5a43dd63424424b082a2849de5c8a70a794a2e464ceb13105bac6478a28b937d1302dd632a25c8295752da2c65b4eb1732da6fa8a8495a9a82dc9a8b93ac53c22c26a5b56329616369d513ac2c6b693d3dcb90549a116e3dd6d1632ce62c5687d5442b42b23eac618b5b4b1a9a77a8a52858cb909a972758c32f52536431c4f417d2f51f2b4234b6a4a5c85b42953d2e4850992dc2648d26a2526649a95a5648508d26a3bc790810990b388f4956d2344d44d48f16e2a2b39250ef2a22fa5b4a8a6a8f95a5c82dca8a9a17b2347796d1e408f8d246841a9a5b8b915e489a2a28a888d16e26a2dca89721352e459d8b2525e82dd4d0c716e5e89a840835ac5ab2368cf9934d56d06f46d4d4ac8b72f4b947d391351634f44f45698e0b68ea2644695aa28a887f26a14a568b70c5aa25d53d0529352da2b45bac615a20452aa26385b54d15aa2a4a2ea2ea5456d062d5114a518c316e6380ea9a8b72b43165ba9a1865645b91aa2a3e6c8155630b1afa948538758c323d4500c6b185b967514eb23c5d458cb38b7514c72b44a463a7a1de4d428a52c992a21354e4d094759c8f88f2156d23447c52854477afa5b4450da2ee2da5f48f4d4ad04297d1995d5634f4b908f12928c58c5ccb1a72638294ad16d2be59459d631652da9c85b8359672b5510a88b72cebe82dd5151d752e458ca38294ef52d293acbd0ad0ad58c0855b46d13d294316b68ad234b904d4992344d4ad514d9424f5))
(br 114
(br 141
(k 8 13 0xacade2ee1c71eeba8cf9a75256d32eb98d095952c534362b685ba9a468bd2445b45b8534b71732c6b68b60f75b54b05ed7757c31abba96a78bd8b705baf65b45b0ef52d452942c65b8b5963614c594f2c65cd7b06b4d59c15d56965d7d1632b25cd8d02dd5966cb197305685296ec2abe8682d25ed6b2de58cb996e9e82f6cf97751cb58a396f56469ccb9775cc204498498b35dc0cb65c1f5a7204a719151d4b0b117a32c56449aee08d17ac88b4a1a32cb757d6d42430a0932fa849595b4a69de08490ab694d2342fa534810a3ada534bd2a4cd)
(br 134
(k 8 14 0x1462a57d42459d450a916eb496316d0da32e614af0579775a415eb7a8ab3810a5ba122d24e451c98857b125b90e11a15e5b9beac94d09f9452f6b382b4c4ace0daa3ad22125ec18b424a32ee214b75645b66c2dc5dc5b96628c1fc5a4cd0a3ada848da0ac96e58d092642fab39452da28aa68b19450b72da9cab210224a08d16e849776255930a5b4d6b8e654bb8988734e3b2a849776254714a535692bd73173167057ad2424b1b420ea9255a55914ab78b482047b0c6ac8b48428a715e9c94a0a31762bc58ace14653a12bd91a05bcbdae610ec4a121691249c84282344966cdf2bd59084ade5acbb97318b2b25357b514b703c94a2bc31aac85dd8910a2eea694a3356950c830494b12d22a4cd0439632c403f90ec4ad256810e62d895a4b74241a56256906256959c2b4658995dca501ec7f6245a56718d30abbab21be0cdada59ccb9ab316b497b424b72bd5f)
(k 9 15 0x34aa595114b53c7a8eb24a2ce58c58cb3bc62a258ca4ad62d633ea3b360872cea782b47f58c29c83b3e41841d8b2c62c65a432e539475b59f52d090568eb1ec658759630871d658d9118b1d6bd8cb20c33e27a33e9ab22838c896d1d662cb757c28eb68d697d2da9aa961d62e659cbb0b38f620c20ca711c2e662c4195f4f467cbb98b4d4b98af2ee3d8bb1062eea5851d9b2e6d8adabd821d730b714e1e46543f8eb21d6d0b7083abe20cb9b8a29c306b18f221d3d32c8103ad591b27a832d690b4ab22a4cd0d93d420ca59d640a4ab7815abe8cb17d2a41b2468a95ec3655159c52c52cb9b5229a2b4d914b2fa2bc529731771ad395b460cbd9730cb29e2ea3165699f5ec53d511853bd7d0c5aa21bebd99a1b732ea59732ee66d6d16d19653d4d5a423458c244875445bcb5a6a2d232e3bc53d352a259c53c3d8b39062d25ad73296e0aea408bb8644a78fa2a22eeb195a4199b2e6c6826a578ca6147782ecb99323b22f64c9ea4e48d053af63229a852caf16ea384194b3bc26465cbd8b797b34ee08d3b9a40ae63e8258930af17623458a6a29e5cc316bd8d1a9e2f6ca8b9b4ee09022ce0b759ca888766c16eb196b29e59c8316352c8f2b57d0b71a729e2fab39020b72ce166a3adecd869d635cc7145d4e29a117530a685a729c5bccb9a15dc5f4568cb99b322baa8ea5ada84852ca92b217730a65cb994b162b49593bc5ac5ac5b95968c5ad8d5445ac5f45b8cdb42b485b9b2b6a4aa28e3)))
(br 108
(k 8 13 0x1635146fa120a28951866f85b94b3ac5145b82e46d5b458d3d3dca54943dc31d4d0a92da544b69be3bc5e5ab16d5dd7529aa285d4771be31c31cef05ad432cc549ee9281fcc72360539de8da9a1ee1ee3bcc74940fe29d5114b3bd4529428a4294d234cd0c316e0b34944256d16e0b765416e598c34253d204077b5aba9021ad4249c84099a0815d4a584085d56f51c9aa122ea4d5251b56d0ba99958c57cccaa29e97229a33627a4994d1fc1dcb719915115129a2db362c65349cae616623c5b8c357c5354b204296498c31632a228cad0fa2a2a68ea638534b68ea1511f45447799a409351a11592ee5b4565736742da684852e4264c315a5348d514f5)
(br 122
(k 8 14 0x1029495926a15acc8778be96d4d4790b790a02d98e28cad27aba85ec5acef5f46745515e5f466da12356d5142be5ad75031d632b25b8564b1ae653cef5f410a57d634f59917505b96d5f54561431cb7837cad0df235454d50915105793284826a4895127242828a589024d50909aa725d4a892516b0c890a5d427e429756b54709c9be9aa1236ada1222c654475a129e97218e2e44485449a823cef0fe4d4a88d63dcc70e32525184a46396e5b49a9229c82b2479462c616323cb5aa2638488a308331ceb424bd16d2a259caf8336b6a8ad0823d631732eea283ac81545590bc95951494ad615928e5f575061ab2047a9abc9953322f4c7172a885eca891a175564a89dea2a3e05d59b2e6a29635b42eebaabe2f22ea5caa28984085b4a89026147f02de24af65b451902468568851630c291e2b54b5f416323cbd25217231c815d4ef424cd)
(k 9 15 0xa531c4c42beb58b18a8abe9aa265489102cea396316e57d7514a84831ca9494eb1ee2ea0a32c62ed7d18b16b544b98d7ac663a122c62ea61862c91545253bc0ad2942be408ad5d54d16d15a2a2a3a8a2a258c54457c62d515d54d0b691a11253d515151b0b4abe063abe5694a5150d16b28e31a4a84a47f2862348510923652827c4a88310a59c810a891a1fc6194aa684a859c7f0cd985186b49091c4a543431a52c8f9022345e440883332579631ee16b2cc61a3646af62ea3dc29a9488113f1ee51d6923451cbe96b11b28e46847d7d28eb9840a9654ada04198e408c305488d66d1b08316766d1f545450ba8f75a4cc88685459922458c61a5252859c0f6578b4986cb90231c588618c729559494df1470a519b5d4afa9a2a25b42e4428a88a92b5671672a2a3a8a2ea294a5857cb398ea884696d0294ad186b382b4832eaa3aa2a2a3e040a969f9752b22ee31ca5a862a41592045298ea8a4a758bc85697b0a390a2b4b9b322f25dd755a45d5592a217758c2eaacae608b204528bb98b5654b46c10e6389f34e5f462d510be8a5126638499792fabba36a68468d38529ee1eeb48a5973564691690a5902cc9122d65485442f56902d97310640b32448a931c0bb94aa5ad22eeaf96b4a5253bccd))))))))
(br 165
(br 90
(br 154
(k 9 16 0x22c264af0a794e31c5dc6395e11a5c9821476640bf5f471aeeb19d60ce94a38d7717916d364b19160d95c4c29912fa4e4332b697d5e4ac8f218e2ee5c4be96d0bd0e318eb6af2988be8c730c29416c4b84f2341d4ad2e4c13bc564438558bd294f703acbd172ba81525e8d95d430c1c6bb9d672ada0b917717a5f5ab306b18cb8c5899312b79d63761862e5630431991b2608af3ad65083b121d6548097304579756e4c49be38cb908f3656d604172b18c081992e4c15dd6d0c118d2fabbac675af21ca2ee11a7285c8e30c318b3ac598df5bcbcaeab6863831ceb15e7197aaca4a0ccada23545156316284ac8624cbada98824d8b0b6abecf8ba8c4adade85685f59f11658c830dd86e3d8b3116cf89898658d6d5bc8f08315a32215a5ccc89060ce997664c8aee9cafa01c59729c23ce293915a46b72322664b1060d316e4cc902b6a8a08f146b686748d15a32e5b456b16ea82cd6d4941bb594569470658ad1f462827966cbaee2de0b35b59f15e83afa559ca10a2f24c4cb15a0604c4ada645bf24aab825d9701c4c523421c6199f31660aaebe91e08d5b4df86448f1972c65e4c55f54509707712e28e25d792c6b68478b19793157d2e4eb0bbac61d524a46b3a1715e4b1ada1635b4b9029c8391630d6d0dd9071eeb68ce85dc58af258d6d7545945dc5dd792c6b6a4a55b1615a58c29c5688d0fa1065299f3040e228ccf96233e51cc331412e14acf8c58a755cc115a5c85e58b053b2eb287bac60eb25c2ad0757c1bb3166ccc365ccfaae47afa0c191ace8bb85dca1804644c1b7eb685dcd5af258c332b28cbaae58ce55f5453bd09)
(br 146
(br 172
(k 9 16 0xe503ad6924262902090aee65c7bb1637c5785a58b2de729560d165c2d27283450915e58ceb3143dcbb847b2e77a8a14e1caab9c60c331466c75cdf9ab08365d8b5a4c2818cb11320af1be424b1314e50811c9099605433ac30c688478eb08f304990c88a723c2c86048f0ee2acc1294ef0204c52d26f806d65c47a12e08408106e08b26094a7782bc62902728fa1ea16921cbb9ca0e51beb49a219755cb1875afe1562c6479632ee418eb0ab345b72bece847891182584694cb956c59de1d60e55a475b2e0d2b16b49ee32e66cd299f332bba8618128a186b49ca37c1c4b19d66291abe82d26f9063641eeb48eb31431c40814e418e3156cb8419ee6f8d91633ad431451c61571ee31ca50b49792ea614832c48f3bccd0e3157394106d985a57566c6183048318663866d570c131ce30b2b0a06198e3ddad5e5613bc38c63825c638af3ac71922a197a11e65c0d123d095f4b08ba8b7ad26f8e3055b2e7283dd430f71c61693dcd91fc2ea3dc8f0d9304ef2941bd2d2849de5bc638de8e52ea71859ac25e8718c10e30718f75a48f0cc94e14eb48614df2e47187a9a523d8b06e5a55f45c98acb82eedb8cb9570e35dd8b665651150e51c6bb8758df0df10e728f75a56f2356d)
(k 9 12 0x1c65282f2849de5b4758718eb24d610eb0b697a3ac0eb23c6898e2da1bea7875a12b0902d98811621c454ad231a46838c3bc8120c2f231cef08118ea19d6668758c7189152624eb29e58d6938cbd0c5af23021b25c981316d3b66c485cb32b694ab28b09452ca3ac2ae568c4ac231ab485e8c53ac2ea635652d25145a4a29ca2ae644bc98b5dd692c232e2ee62d4318ab29d640b660eb075aeea195f5a43d4548548c59d666817e549d65eaca52a5208d34462c8f3bd091692f2408a90ba9d63dca90eb424d10eb0d39666f972c4842455c569ea7787788d152314eb2641be295970479de394c30f528a4c8394c32a40da235690d111e12e29c6883e91eb48478ba728479a26ac8765dc130ab485b4b4b2e29579514ef424b11890eb2a41576cc619de848549790ef0bc9de40a12b08528e516d30c0e55b4c304b90231ceb2a423477832eb684390630cef23d095a4bd10930204bb4e55ceb314af8d38e31ea42465c62cc50c0975332cba8675aca0f72e41ca605970c5b2e32e5fcc5aeea184088d314eb065cd2b82314e542569072858cbc92e7598a2ee69c69ceb1ab15a6656950d454a57d))
(br 138
(k 9 13 0x31c1093148f4e4132579630b498a84a8a5842a42da51a1253cb18674711692c654864468b620d11f436b3a84a8a5841c4b18cc909304424d14e4ef109057cb19c6bca7258408f3bc3ac714c414f294758af2c671858cc32620c323c11e28d9d0fa40a1277a72be97a0cc91e3dca78c728ebe9de1de5e836453dd70c1132be8cd163674b69de52a620234f55b44cafa18b0c5b62478791a2be9de2da52a8ab887185f4c10c594f22ca32c67786681f4d14241e4235093ac4c81093bc711b2ce86c90a264a55144241733bcb6841c538c73bdbf205b30eb2da1a226458c23c30c81424bd3bd7d02e46388f2a4eb0b6af27194a9caca1bf1164686248d5b466846855cb6af253d5f0b694e0bb95e62ca718ebca86718c51ee2c221258c8f1c631c15e4b8579895dc63a862c6264c50af0b192ed18be8bf14531509234eb18b0c131221d1b2c211a11ac48990b8b166083686091a23c4c98abe8665613340c5b662ae61afa4791b2f422c55db30f72ad5724262c20c55d8b2944c89605857d6dcbf9eeb1823d092c631ceb05f4ab11ea38c730da31433160ab23651a720bd4e4316668c517ab08e208b1712947d11b1862ac7191a23631cbd3041c615630d7d23430cbd2654f0388558e318e18e3e982264a50304836cc618c70c12c6719612f5793bd59)
(br 122
(k 8 15 0xef4245b44585b48b6244c8c10ab0bcaae20e6155f1c55b48f425490a48994842f646846ada05d6c417438963674ba9de84a8abe84845ed095f41c131641cef30ad8877aeabea122654508f1a208f3bca5525710a18c526414a2f5bf4e418b2f2664b1132be8b68bc9495f45f4995145e8cd08d17a9ca120c4a9218b28d095f4a387182c6c29472357d2646245c8458c4afab694a2f5215942f433258c8d0af18a11a77b0aa283bd990cd8ab2f277aea988b6830a478ab1c4ba8a511a2657d272068afa10234577235454243bc2fa334ab28a19a2944c8bd5e4332b6a9ebb81721827794ab68ce88910a668cc94f17d15e6f91a2da71b0a90ab228a5640c5afa728af47c66aca2fa595090524b8aea2ea3ad453346fcc28c0b463165ccc2b621a22642b2468ad394c2a12be98a33208765c63aca2fa5d559159485431090334816cc0be5e94ab2830275a3e5dc62c23cbb9793acc28ad4257d57d29)
(k 9 14 0xb793942420e23408141cc2a125ea72be8234b7a621565250956462cbb97b1a70b165c4c82648d2ac62c34ec592e5bc8f5f42c2acada16d30cac88d96119d17746cbd0c4ab2b68c28614ce956bb9890579563165ec8f41d7d425390ac97730c75814e2f9521526145ccc295f47c1f4af9851852a58b16130a12e55d8b3157d425295940d11862459d4245c85648b05d08f58c23c5dc5395638afa2442daa39865882c611a84afa58846811e468995f5095641471c49c899424baa527585e4d8969594a3861415e3dd9d6fc8d5641a34a5752c616914e588992528dafa6f81c4518388df3144c9431b43025a47113958c6f8dc9c132218ab1a124689918624d7d28e2722724789929437e9c90218a2d25b49c94a2651b0b19de5ec0b1674c59de0996e4c55f4644ccada84aca0ef013246966628439633bd7d4255905a4df2de0fa2b509346be8b2b1a0beaaedf82ccc2afa84af60c2b4e5dc62d5710934637d7b1093461865d4df65d7d314a1a5272844820cef1be3ac8105b4d92f25a4852ea3ad710449de2f21c63ad49294664bca8e5a4106e296d28e3ad710539526142da8d9c65a47b83888f1992f2549492d2778eb5f4b10bba421ab5e4614df1b28f8ba9633ad59062cbd96347c58c8337c7b8ba9633ad2933545)))))
(br 80
(br 146
(br 154
(k 7 9 0xab2944895a3326356d302bb83022c6a8b4e63a9a7a853c5395658ca78c33645498e2a2157424c2afa175182315a15b4b937c0ab982d0a1231a15a6c8608489ee29d8b2fa5585644c8a53042acd931cef19f1ea36455d0917d16f2da7a91e17732eac8634891075642b4d93d42b25b4a31b25f5092ace5)
(k 9 16 0x1693ac7282f2315093bc2b4e50619de29e728b90ba86098e758f71092da186639de5ead2be8608e503058b55ceb0bb94e41c37c72afa5586095119a163334df0d93d42f419a409522a24c9d6638b69630c19de37c6c8bb9b7395695154d0bc98a58c294668ba8cd2a462c658cd315690578c15dc604c5991312b19575342c662852865cc5afa6284099ab48aba9a6f85dcc10bb9021c15f4a698a3354506198a2f42ee534cd2040972f460a1251410a20d7729a6694ab49de948b682ad8b28aa682ee5a56d102529ee0f5234628488468c55bc8f05450728c3345f45791a15e334815a46c95619750d4539410230cc50b4902514e50e518b314395855f4314cb82acf72ae1562e597234185305752425443046cad252ada06648d65c30c40a5219b664a562c129674d2b2e3dd810ab9a7604b694f0a729e35a66c559eec5866573186c591a35a94829e539564a4a514f1ee40b2ed0832ed3abe156514a51991512e4a291ac299a0949732c63b86294ed3957534df05c94a2f430439440ade15e5c91a19725c0bd25c3b97218294aee1822f44198ea1834e5e9722fe0a5334608bd69cc754423cb19750851632a24b8b18c0975544c70c30a89022f49718e23b4e17732e4b9961722da2f4be98ea798a758668a68a706191e3042ac62a9a06b30cbd0c314a6698ec58394608a565c908cb99f2420bd18a695790f76ac66c55db3156cba122ae1575b4ba9826183047297565ceb23c06d3042ad15294ba98ebe83d4a3122122728cb98130a17f2f214ad68da628e55f4a68d083dba632e5d49f1ee66a8a03698a0c592e758ba9465ea121752942954d06d0eb6945d452b9215f2aed29225e98218b2ee5d4a31991ec332b997f316083316cc8bd6748906097521cbb8c58baaf2ab93e0f622cf7335293bd59))
(br 111
(k 8 13 0x1a7294a39852ae909290831634a4106758cd14a17b5652948408b3341dcc369ca3a36628147235991472bc7baf61492345f452ae20d923454a9ab68cb8f750c22c773348d829c4694a8497105394a50c6157d4e442451d1b6748d08db3a5d4cd5642957511a29c14e52ac6d396d2f2c18a72f6a39575342d25659d0ce975564b199a2ea55cb191b15762cc28da2a5095f430ab197b2f2a6a5262a8a212294234a190951451418aa2a12ac8ab94714a5a4a1856452a8a51d1b534e5016d544a5485711312fa197234315855148482f6c291a17b2357d04682e5a732e2aca56156d4855914518a50d4d18529a2fa5355f0acb2e3dd430b899a4e451caca8a212be94d315293d40b1b3a1023e84685e46d2ea5c98ad08589456157d0b10da30a68468425c418ba234b93142f62ac2ae5bcd39975d545684e55b42ac5b45b5830f55f5452b535)
(br 167
(k 9 15 0x16d051a722c60da8486682b497146849de38c5b4a546c5189915a15a31446a1272a8a0c2a12a29ea2d21bb2c6758469ca9c8b18eb4c51511f26217532eb484b8c72c632eb4aa21854245d4a8963264b93ac7b82e46b579322409de3524c4e34e5152f57d058ceb0a50ef46ccd1b23d54517b021460899634be94a7782657d17918a3644c94aa287b8b694aa8a2ab8811a55a122120cbb4e8f811a33585664614bb8c138d215b4be9ea0e362c23c8d8b96141ea2f262b160ef31c10e2445c9de8d8318b912671b0ad6838c729822f6394394a5162ba99a0718e5304ba94a0e50ab3bca51f43ac7b8e505fcaf9756b4ef46c2be499c65e83bcf71771eecc87585dd993bc7b97207bb5a294ef46c2ee559c646b1a1992363048d057862972ea87191b55ca55b417a24c9921218e6184689733e11a204cf95646ce507b18d33ed984c8529825c86198e0a339460956778244930a72ace35f5155645145c8c10528a35145c98a1563423d56d3645e8628c88a32b417d5b5772ac5f46456d514e505b5090acb1a5b42944899f5f4ab3942e4172c68bb9975b4ab0c71721ee14a638ba9632e58d62c5c42b4d951414a628bd1720ab85b234b918e60afa778234b915707d31ca5055d392b2528af394272528b92f4e345535)
(br 132
(k 9 15 0x11e14a55a6a2ea5b4559451791812f25659d0b92de51440ada9a9ea0479865196305191aac85f46d2422a52905b4813341971eec596354458c28c814e4bd08d0c55f430d8b734bc99130a1468d97a18217555cbba3666ab28a80bbada51a8a0a3544bd5f419a3045d4bd4545f4ab032ece94646a8aac81ee645752faab82ee468615752f4a319aaca527a81ee65ca39775b4c10bb8f72b4d91721820d9674538244f75b4ab17ac586285198216331655c9107aada518c595f2c62eaab9824786046d08d454529752e57d0b695928c2b2528ac946628b90d0aea1eab6959365454d4ef0bc96306d56454afa1a55dc564bc9631b52904c4175855145eafa2fa5145eab22ee06b1fc0ba097614c52f6ac9465e8234ba962314132c29312f57d4a4f50102ac8c52c42e4bd5f5153ac102244b79395b431658c8f058d1530a47a7206d11a2eeb68a54e4b48568a504b95a628408af14a46a8a58afa17519a1a317b265c10558fac8afa8a8674c48a8855b2e9c91a2f56d07a9633bc2f64689c9debea8aac8ab8d90835ec2da20c45b3e58c33e62d152c615a235a15f48f1631512c61733425dd592359d0488ad57cb1afa12265c332205ad05890a32c51b2ebb83159f3325d457a8eb695606757732e62da15f4342beac60c1b3a645b9332162bb8f39636856d177565454d4e5)
(k 9 14 0x5154d04591aac818aa28c75345e8afa72644be989534b885ea427a82bcbaafa17d544bd151535150c71ea0c1535290a905347b25cc52c6a2823c3b8ac8a55457d29a18aa2a4217d5645c8a92ae31d1568ceb26a066a8abe82728aafa5e85dd4519151c6dcbb9632a23057d5342da9ca6a0a69827a818b55d75535290c509f334b1a8a2ae31c2f66696351458c6157d1595b4f54849a82657126a53451ca298b18b55c53423d7532263ab28ab467782daac94a1435154d26a1750cba52295453345b4f526a306316ab850ca51432a25e85ea6a538146439772c65e82f53530499454e31ee11b055c9f2f6baa52668236be94e5346191b2ea948872c6534ac90e29acf8949ee4585d4528a691e4f98666a8a1f58d2fa33ab69510ad51415132e98afa5e855c27d7733414e52a8aa682e97b334304ba9862e4bd0609561213048b0ab9575ed8b30465986528364a50c12e431cbe9864cab28a82f57d0bea62515711392fa06c94ac597d28a8aa9a28a5f462c31c871865e9823045eb22186bda9a14d2acbe8e32651517b13290ab217d514669214a4f50264bd0fa9885e9720b918e609869a9de17527c628be85157b272909ea1513d466a9a2ee14d272478cb29431cbd4542ea514be9ea3145c42f55905e98e5dd4d454993ad79)))))
(br 85
(br 114
(k 9 15 0x1630a913128a62986d18514a92be6f85f4bba8a4c54f0c51ea18b23c62a9a4c462d591512facb85ed8b18a18a4c59729c1b2b68468bd98aac93151cc368c0c5ad252aca14a0a51f4ef0993141f4316b2b4a264634be96d3d48d56459434aacb1a5b41469cafa9aa9e8a90715f2da0b308d5ed6d1469c823cef0c599d30c5791a1ea62a8a05dd9d1f45145198abe80c55ec5d057af69c8ce8ceaf611a2cd972daa2afa2da315472c4524316bd9454e40fa2358b152514779691f42f69c9452359d5f4524cd2956517d17d17510a6694513262812e528b15f4ef0be99d594674b08d95b42c265cceafa0839465ecd10a32f662ada9c82e653dc10c5272264b0b16be86858b1622c22c4c55b515077b3aa291aac83bccb97b30abe8b4823462ad25683d4b198a2a477afaa280a75a4c2afa3359705199a17b6746dcddb16beaeeb2a522ea0c091ac5aa21652c62c6565d503659928ab29816a420ec59635448d6743225887d0628b311e5888506196216262a72468ad5b441c1f4cb02647d514488752cc29c5984691e5881649c91a1520b3146549321523bd751451469c8fa5281e453cb189714646b423162cc51aee568132b98a330c1635149715228c7d15e62afa9aa121862da302a786288d0c533a2ea12b48b699730250c34266cceada50ccbad2a282ee4099a2bc30c0815a56d515a11690a2b4e302bb9863d57d5340bb99ab494d28ad0802eb16cb8c5aeeb4a123d4286b49635157d4a434e29c65d7750c28abe857857b6e316668535774a4334618af1ee53cb132eb498a0b11865157d0db9ea5dd4d3bc1b5694c096f5dc41c30c57922e18588c517720e65caf06fb2e33a62cd096f32ebb98632e2ee62d4f0c53dccd5a42c6778cb9a750d452355905491a2645f4c583d47d15e8385694d0c196f34e65d915b4be922e18bb853d972ee6184c9eac68d94d525)
(br 113
(k 7 10 0x630c119ab1837d2522aa7830414a5699ac583349ab1653d1565c5e42b2a79ea344304688ad26426a6094ebc8ac93514ea7a2a15e15e608608ad2b2a796d26a7a8d08286b4902ac99a3382b452a8626a3bcc129d255dc3d547)
(br 119
(k 9 14 0x11ecfafa54414a2b4a713208d15a5c84c97511652a9e1352b50905c8a39862b22fa9aa124686383c94d08b2a2c88908c75f57917d4240f763463a622fa9a8be943316b2a9e5298228e2e4514a395a29e51453cb18b694f2c6a894559431c58c45a8aa694a68a2a0ad4244249715231c29a2b253cb1ad2529b20b4a521b29a95a0f75f418eb298615962d4f294c14940fa22d1529a0a94a4538b29a215292a8a0bbae2565150635655a42b2608a95f52553c2f2ac814a54af2a29352e458cb483dd7d28eb8814a2c4a31323057d5642c6468295795f5770be8a55dd070dbafaa39462fa54a8a0a90c118b28c695f42d25157d2952508394633e0a55e4a35f429451a8a9aa121321fc5b4a28be82c4bea8a4d50905b5514544d5090dca351c53986628545152da52466449421246baec5aca17911a6458b534948bc945252a3814a8a9822c41a220e84946364c691a08a8f22943649291acc88a9750c31a2494a50a31ee46b16b68a38a88c1344544454795e436525535590ac9823645145442ca518d92359d1790b11b22e456a8a0f76f4bb860a0ec5ada84a6a23e33258d212a20b11a2a2921244234564790910f25881e4a33445ca2a081172a28316b29632c4910d10ba8a5564790628d115abb92e51a1226a14a908122bc8792951503c9861628492526a568990cfa92051b62d2a6a26218eaca2a135594aca4a3e834515534c15f4f5)
(k 8 13 0x62d514d5090ac94a19aa69354942a222a494568ce8ad27246aca52822ac594a51c92a9a24a4542e2528688f2a68cd0a6a3e29e8a85b5154248d56415ace8d4ada15a9294d4d4f507911a26260829da717b51c7b814a51ca71725ec8d15250d453343449a9290cba6a5c8c30b194f28a5444694f62d9729c20c6c9ee31ca5065c7bad25282e4f705a59734ec594f29d593352510926224a3582b292ac62a25649aa9e538949352b23162f24c54f29d9709493514a388a78fe63865cb194f5f4ac857a6a29a564a886ca6a929ee1325d4a884d5972de5784693567d473d4df))))
(br 114
(k 8 14 0x116848488cd58c244a290e159234c526224a358a319c2fa629312b228d6f30c306be9652b2a787582b2a7afa22c8f0629860c55f4b295953d1b02ea54afa4d4ac9d692823d250815449a858c3ad5f14562c8f03896324411e469293acc55f50925da708714e18328c618b314517f4a4c549462c18a62c59afa49545062afa17d5a42e6628b3565250c599a1a533a51afab2a5284aee1595145652926a23616d5f4eb2b20c55f4b694d514d106291f5f4c48595af1a53122fa9ab4ec58c5aeea7827215a5bd452c57d047afa08d2954559410e4685e98aac82f6c898b5f45f445afa548a517d29dbb166c58778a92fac8aca948b698b2fa18a2cd4502f4c322c8f4d5090b7a6a4a4be8b68c326a5982facdada21230d5f23c584ac8cd8bbae69494f3152555c0a35652518b1632f44c56f0a90bdb6ebe96f23c0a55f4468c55942c621c8d5645f4b68ad4d54542507)
(k 9 13 0x5496d4558b55c45466aee0afaee55d15046952063294c14d54f0bb94d2522ee4a5a116d17757d593345ca4a0ac95158cc50bd2fa2fa544c5062902294d10751752c6be84c57d17262d5153d15046afa0a3234c517abe8478b9545151632fa9aa1225216d29a544a51b22b48f0a9212584a2929315251152120bea1253d1509494a1c64a4bd1b2928d61c65f55f454a29250bd08497a0872a4a54956d1091821b22e5254d579015a61ac60a315abea12a28a68bca4a9498abb830cc50cd1a2a285bc5c88f30c68a2a08d66cce97916f4d408f1dcc1315250478ad1322357d0469022f4528688478993157d45411e2f56d4942f411ab7a4a0713157d4d50955ceb032c538c314f38d150a706295a28cc31a20c55f5095141c65e8d90669c61692b2848c1081335295e41692b2595092ea30529315255dc08134446ca50cd38634429c4194ac5a2a02e47198252a2a1594544949aa1246cbd1ac18d2345ea2a2b25149494d33531062c8b212a2815a84a8a33692a523168d98aab8bc85e92542414abc85ea624d4b90534a5344548d91723354541cef)))))
(br 175
(br 95
(br 114
(br 97
(k 8 12 0x29216263452a9a29a6584242c6258b18e29e962084ac65249cafa346424a4939544a523c0a914aa6a1a29210e2f65a44398b1fc2ac949250b4afa868cea695abb86244257b4f462cbda9a0569025e8ab544534b6829a47a9e8696b043b4284a72b381266295a2ca56468d350a52f6b794d0a6ac62c6bd84f4a4935425af0c495945458d0962d7d23c17518b25ca516a38a7a478ad0316c49a323c56a9a8f81c4b195923ca6a4a94829437eb19596254d46d57)
(k 9 16 0x8a89ca1a1561695343445aa7286aee1391a28a85f4a6a7286ace21a2b2534bba9e0a95842c25bc8d5645a4b1816ec69812d268d4d5dd29494cd10d0d95dc4d49488314f5dc16f24452a7a8396a18a12632d0d2a210d2faa6929292bb820452a9a839a289823c9709759c4584a497055c815f45f5352528f96a2b25340b15f4312bea9a8a91e122294aca52689d62a25842d668d7d0eb176b791e1655249ca360c6ace674675654fc312ab89f96959d3d4a414ab28634625654fc55c9f96f2d29ea5211a29458ab28689293d0be91b295650b794f23d3513f05ecbeb6647a7a948ac9512c217d2b45accd9ab2048f14929e4e51b049ab25950d17d1612ca046ac256a1a9f8458a911e2d2b3a7a9490ef389ea1a5f5592a227aba8be85ba1a9c8ad13d10d1d65b89c95a588ab95104891eb091b2f42b45dcc59569a82dc56b163ac6045dd8d4fc0b715ac5a7a595394a40fe6588b2c213d3ac5d85aac21392ae568abb12be91e2ca8d85953f08f2de9ea520814e49f8a78b09654fd8d18d2ca0ad11e5ba7a312604ca8b5afa5dd3955d0d21c5240a49395f48f23652aca17d23d350b384b91e9ea5238ba233a18b23cb3a7a43411e31655a7a139454928872355913903189744c4fcb790e2cea791e29e46c27a544a78c627ad6843ad631659d3f584b79025e85582dc568428ad272469565081d646afa31668475ade47a6a1772ca14a5a50d4fc10e3ac62dc72dd3d4a5a50692a2684ac98923627a594644beab2868126d78528ad6853d27e9489f93516930a5bd5117d2de4a40852ad590c895abe9429e84a4528559429e855aa2e396e05baca564564b2a1a9f9355dc2b45945f4c59654f56f41c62432210a5288d564295654348d862d8d0c59735f5390d896e15a5f454a1a12e5f45f4ad23d3d4a55758d09))
(k 9 15 0x16753c898b511521a14f454929722f229e438b744cc113f14929a27e564a7a4abb894886ad62c62148d8ad2925a8bb85984691e305b51512b52555ccd04b98660c5656112105f4509324baee55d2916e08f30ca799a29e16ea882c65caee11e2e4d18c355d1f0be91e0ad62c0c355d8b58c25c5baf25ca129a85a82c6478a108111e5b84693f59c56494935135252d982dd8b1af31647acaab96a056aceb08b39632e410aab83188b2dd292f5094f42b24f4a6ace17a4c8669092b410e848629165b8336ca935316ab93d5bc1165b8534acb66b38a88cd55ca78c629a618b70baa9ab3830c8d55c2046199a0da2129e86ad4d27ab38c8aae68afa10934662d575bc8f08b04e5632a222c9916a53cbd38c19a2348f0d991e26567023c568c621222c4c91ab197908515a26446ace2ae356a7aee3382a252aca11e2357d08b0469325eab208d2144c9511635f53525c0a12f445a125b9728a9d62122a24f49a972356948b723669c2f6a7a2a4948495630c668e31692ea4a45c8a792538c8711519a4943354d0a8a2a2d4a69252843acc52ddb708a93527a8484f5093ac10275822c544814549493527a848484b191a08d2657d142a785e8ad5451527a5cb4e0284b953d1529a49494aee4b8565151252c64f5090635290bb10666a4a19a8aaee2c60b931625292a12335771d65ba7e07194a17238cbd06197a534994541cd58cb6a6a0ce24c424544b925d1562c14a30d150565394549a93d2d430c928b1a120b925cb58932148d97a358459351350cd05eab25caf217a4d4bea1230d1524a508758cd0bba4a948ac94d46cc555cef))
(br 117
(k 9 17 0x5f44a45cb2e0baa52b1894ad25ba7a4d405ba924786bc62aae94aca0b75b42cab78388366c6aae528995f5490bd1720c596e16ed9862ab2b69754a5393d415a314c717206282faba91e294c131d4f58c18a63ade0634be92eb19721de638be96d0d9afacb96f08b0c5b5ebeb1a47aae9a82c8d291a19b316cb8b75bc1a2d285b8ab8f566ce597b3165bab232230456a6ab78b197516f2d225d972b2bd9a32de65cc596e12eb3834421cc10b714a7ab5eabafa4782ce2ce5a497594a52e408f2dd6506083123891e2dcf52c45eafa11e02e9ea478a51c45bab21593053531c644c697d3125b4c28c497d0638b73058528415723c9706308f1265096ec5825c2844baaed9863858cc71b32c662d5723d7d02ea4085923cc485f284b76bd294f509023d3914329294aca18e10208d14a6545eadaac9654e4f50c704085cb2e4b8628c131d3917d18e0e562cbd8c5ac6ca9a355d3547c37c18e84af615e2f434e4b8b758d432ae1b26640b925c5baf25656302e56325d4f0b92b22e256509322585574d411e849992c62f45f4264b910933263a6a1c626ad38bd0b691e2e45945bb1626a3445eafa5850955c0af2e44797d2343143150908d6656d0e312a5eab29c85c9391595a42a49c8b797b32ab88bd9395649ab3202f6c49ea4e48f5f417d2de7a91eac9354242e4b885648f2dc272be95955d634f515)
(br 114
(k 9 17 0x16d08f585094f45bc424a7ac29282daa7ad229e31241d6d4e403888f6756d27284a9218616d5a5130d7b12058c7ab5e6145d23c2845ba1ac8a129e844c284b08584591ea0e9b3eb18839062945bac6d78abb0ac891e84a7a31241c23d3d4e4bd5f45a40b72da4796211e2debe9321613163e8be841d7d6cc2faab83bc61afab1b5e1975bcb48c8aaec591e59d3d4242ee6181f4629562ee8d83321eac59b34f462c62d7d312abb5e4fc8f425395941612356d04249706757d424a799521c6fa1a19f1092ea9f8df0a55a50d65d3916918644c6244342ce47b165bc21ac69a52c65bcb74fc0bd1259d5a5094f45a40b723d631c606957d4248f1c60b72bc61962b4a7a0871bebe96d53d255640c59616bd7d4247a85dd0d5642d2928f550ca48564af0b095a2c2c28644c59676345e8c687134a1c543487585252ca84a7e1392c20af5a5255645f4c49593d45a5130ab9064e458cc596e4fc2dcd198913f2d22d2d998959c2fa294990c4ad240a1a6583124389723c2f6c582aca558cb727e2ae59c36662d972ce38862c8114a624b75a4d1068cc2afaea81a358d913821b4c2afa47832e62d695f4810ee97d0a95d48f174b395a84a7a94818b2dd570d992e55c28a7207d16e9c9568491316105bc7d18a849252ac71aee04398b23c33e2b48f5250941d35)
(br 119
(k 9 16 0x23d7d55c2ca5ea72848668b285dd752aeacada0a55257d48455c638b182c5af5f4ac8fa0c11af3d42c6e697f083ac621db32f57d015630daf346beac611655c0abac630cbd34ebeb3ad9aca1856645a57d0b4985664beb3a5855923d3d058d6553c3045dc172d1b4eb18c717b0c120cb6a9e55c584dfb1621c508c51ea2e58d0c5979584cd0b70b93056d4fd590b18344609892ae5a48f0438346ceb22b18c323cbd4257d16313f3d5710beb6658c764ab87ab12d182e5a718ea1ab29e81c6609ea42414f1c4b18fa21c08118cb590624cbd0848c12f4c3172be85f56306197a8482f59d1ea2e53f5942ac63821c8f1325c8468bd3d431c2c618e0fabeb2265cb098b2f48f18a84ab29ca2a17718eb185dd632eaac858cc73345dc2c65592e2c6106294b6ad263a9e55c2b261808f6cd7d5a50905a57d3128496d5d42b2ab8ac98e1ea1af2fe058b62635a30b141d912b247a12beac69e8bb8bcac20a9334585095c417ab0b129fa4a0305592f21813056d58c132a78b1ab29c8bb8b6aae1b7304ba8b19776355947cb902e4c758c16323c4998eab8558aba2a41d3930c0c753cac97758c2da2b45f4c52ac11e5e83e81ad6b20c61982638b94e431c5c86084198e388664b69392e4304c758d5742535)
(k 9 16 0x424ab13927a13d1fc469392e42dcb693d5bca55942cc4784693905bcb723c59a2a5584fc8d2e559052a7216953d2529235e7a8344ab16949489a7a03454f5f52527a29e4fc07731cd3ac69e94a5257113914f1695249cafa2dc2fa9085f53928653d1527a4c89082cc41a728a93d17527e3165a4b1a862d26254f494a55940af2c666ad206cc815b4cd4fc05299ab6a860ee0cb98d2056d3353f4345f40a533477092972335af16eb1819762cb75a5134f42c69e8aba926142cac684b94a1065ba7e4e4f54a417b5f4baa421722dd3d0d58cf82bd6718ed585f4b9156cba862c69ead2928a785d57d0688b315657963236528d591b057a7a4291ab4855c5b8ee09716e2acaf0a12e45285b99acb8c585595e21d674fd0d0c70b69024345b8c308118e4194207f1565280c125d671ac1ec771972ce4191a5c8b685ca722c610d59c5ba269f82dc8d20c13932e3b92e6198a0b958cb38c72cd1556418e173604c299935e0c76bd3d2865cac60c715e09e9822bc7705bc83305972e51556418eb185c8ab0a531c69c579af32e86a72a78608d3ac65bd134d4df063a7a063a7252a1a031d3d2dab49754940fa8d86b454c102725fcb3ad63598e2c65b97a0a522a9c811b23c4fa728685651b4542d2b18c14942b24d452a728683456949417a9ca2a3588691526a4195e63a9e1352b28a8286b18ee0b6ac6a18ba8a54d4c7494b913502f5154fc2b2b18ac9631893056927e9e96e8989f89f9021062ce55c8d58417523c5e48515a9fa520c5a7eac82c452ac66385648d1634a5574f4a489f8528528b1adaa18b1a9e63811aac85a58d4a563171068d632eec699708f62d294fd57494cd01815657706c5754a53d29eb182ea6056d4a455c604bc96eb2a7e929492721572649e85e462d57595390990bd1c446859c4ca7a5b44e4bd1672346b02345e95e4c85e8993058902f4af4e4ab84e4a558c5b45dd394fc81565153d4e3)))))
(br 114
(br 148
(k 8 12 0x62843577695253340c55dc21abb96ed282dc870b393d2dc62922c4a1216727e628ef02fecea124353f0c59736959d2f6848b7a4a9e96eac8b19730b397730d950b715959cd105dcc556418abb96733458ceb4954d1671672ee59859d9558c2c4bba9a2d65fcc597329a778b38c314e5acbb8b382dc2dc52aea16e56ace5985d5b758d095ed450cd1d618b534988689d61635ac10e9e9634247596ec483350d2ca4e4618618eb534c50c58d629a629313bd57)
(k 9 14 0xc5167091495090988eb0b716684a7a4e5570618814242c661840a12b08e35441ab5852553c18b30cb5823cb74253d0b68a547c92a9e29e29eca96d15729e205095442d411e61a720c9a3e6556d08f18659d2553c18b424758c35ec55c0b55bca7a12e0adaa48a78a7ada11f53c59cbb98616a4e56729eb690ef38b7830d672eebd96618620e5dc41c5bb563f82dc56ace5dc9292eb1a8a58afa2ee11b4c4b78c585ba129eaae1095bc71aa210715a5bd45292056b66a298953c5dc3168d90955c18a15a48887515075ac314b78ad4c44c53d212ab858c43a0ea290216b4c433aa2853a7a8496e5881635ed452a2848bd884a8a43425d4f5dc16ebb886b165bc62c3125ba129e8bea7216f4255155ca55942dc5382dca894e21a5ab1a5dc4f42cc559632153d28a5d4b70b185590a9eaa2848514a7892ada368438c31073bc1632142ea12494b74f4b10b5aa22265acbba7224a24a4245f10744c59cc32cc53c46d3928a1c65155121c33a14e7190931a5f5511952d69c8bb883a120b7424425071249c8a88b74954558c8d15109e97f2ce53d0914f494b791e24a71827ac596318653d5746cbd5640bba8a5292e2ce9f957157081334102488a50a559c2949708694aab94ea78ab8abb2a2ce55c5dcbd9676c42ee59da52f63bcabb2ade8ab9611772aca28314548a559cbba1a3585f5770d8a1ab3957624c317717729cbe85dd7314eca84357753c1774345d12655c11ebe9620ab91e588a71572ee5444356728c8130c2ae8f96128a7585591b17751416ebba1a11f2b2be91b21a23ea2b7e23647c2a43125fcc590a46a1aa794a68818a409a15845645b86ad77205450628be9596dd7716d0be95970c23c7f1ac12e6285dc812b2dbb12b395730c06288d6348f5f45dd4502ddb718a68567584eb4954d))
(k 9 15 0x89829e5dc6b2952511305aaae1892a54f2950d086ada5440caaaeb694f2d4538a882950d53c871229889e94f24a5c97a17153c0a553d150caa9e614bc8b1b1a5852555c262ab94e14f15a2ae5dc8153428a535791572c692a5229a53c205255656d33419a3441a230d453142a4b0a4aa6824ab0a9a5e82128a925544145425515c41a230c92a8aa694a0bd8c515a58a8a8a97514a3349285e9a230453c61854a4a304c55357d11524a13f6ccb7993125212cd8a78c317d28a84af646852860b16a88929091515bc212186215632344954d514c556418666853d992c6425150cd0d114d53d1514d29e9295214d334564a6a2a27e92ada14d24ab08a6a5210220c204ad0a797924a34a8494a51a8a62aee0a55443154d16317d2b2b680c362cd991ebe96f3145842f462afa2de2e462ab22fa2fa8496f29551454534564a6b265bc5f4a6b3608f5f4535292de628719612dea8a4aab82c6a29574549f84548b5e417a9495129a05a8c628c8159c534b099b16158cb78a688b59c66d5723c304ba92917a5084094506311658cab96f4a4c549418c584a894549418aa2a2a3265bc17a30445ade0c4ac2564bd182b3b4a0bd0bd4a463116b1a7a8496e7583142b284ac627ab58315450d998333675a4a1a2484514458e31569289e8aca8a84ac611a2a25652527ab5b6e5b82c66959d234b689495a534162b194d2b20d99ab5145c92ea7a2a2c62fa5d45e4344b58a531563514a783156114d5153f4957714d29232a2dcac97751456412969431466af2a293d6dc5ead60cd5345c862829ccd5343145d962a2ac6838654cd2362d64c53d17d05948515ac597d2e40a529c5a97a718a697318b29acda368a80856cd7706696d5dc2ee668c1534a117729a62a5238d2555cef))))))))))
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
(brp 193
(vacF 193)
(up
(br 181
(br 112
(br 99
(k 9 15 0x14228a538a5053a8a09510a2f4a12a2345690a72ee87a2a1692a2a38644284a2aee59d471ee3b84242a22e9521e44e9672542bca49412146b0515a1132398af14522abb94e6e8a082bd150a2b3e55c2bd873f45aad2286524a290d14530aa089aa2a5147114543451484a82508a494122ad488388e9656a4375415456f1670508a953cb1aae30e62d512d258ca29ba35853c848b2aa2514dd0a7abe5cd1506eaca19d30ea8a2a5156972c23aa48c38a906b2bd5141dbf04549a94555d730539fa474352a894521a475155a4322615af2ce0a329c749672bc28ad7a9e21228a23a51569284b3aee6ea8e4187481f485132398a711513a29c5a48a96a41810a5eaa2374a285b55110d514a50a891b5a51528ce30b2ad22d2a4861d692dea082857321ea281874d4a2aeea08a28fd5a43225049a9451dc539bab184d4a8abe5dc28a5945950d5041c65456530a142a2ad2d7a9e5d87a8b50a09452644246c93514328e8a8b49735149543426428d6947430a59444d5128a264a90a38bb28c514994242844a8a8857ade51499454dd0a0ac630ea494514328a5d951058d5f2d2a885a551236a48b9a8a2c6514b4a82df8a89490c89794d4a498557ca28a894928ab48b29455056f3f4b3)
(k 9 17 0x4f828a4d53122a6fade2cc094952659de28a57833e2f94612910211d20d1f5a4af37c28a454af08a99f28c4f8b981cc8a91d71d692bcdf061ce327cef11d47061d6f32c5985182d48aaee5d9c628a4fc08eb4a5cd6721ea288e96528ab7aee28e5bc4248111d4a4cb2bc2bc13e61451b8e2c64549891d116578cb14618522a57ad2e3b0eb785a445b0e4551f37c32c7189a8a29291c68e976778ee04ca1a9f89face11d5149a90d55c3f43f4992bc434578b486e9695849490d0b38af3742a26ea3a1bab093130a5e4d093286a8a548b794513f28a869b21322d239830e8793286a2a658ef08e94618721e264bb45428cb5056a6a26a8694523a4544345dc455874756936428a3647308ea7e077514dd28c8a822a518ee23a6c9324e9c65382a46c8628a91b2b092932d0708b00be56b168e935169454a30a51592d28a95e29c0a0973214508518a146d453749a85cd3f0409462a2514853751d05184e96d2cab9a8a0a116917d452a28da2a5d81466ea8a06e976a298714516ab4a3a0515a11a2518e95a51538cf7))
(br 148
(k 8 13 0xf514549451432d3f47451431c5da3a3d4ef1450cb0af2daa2a86046b3aa28fd1432d23f51d3c431cef02bc44a8a658a296614550c7785bcb31467e98e7a9aa2c6a09470b2a86608a195717551d310f728e9fa1244c61451d6d2863bc51cb498aa286156f1473ec3dc1462fa8e30e18aa38f74fd694741475a428eb4a7e8e9fa6f80fd2257707728e9f81f6628b39475f451cfd15c59ca385f47e976286b7aee3b8f72954526244ce903549291aa28c124223a3d55f052ad2147474f1242304ef1450bb98e7a8538638a758c2ea58cc3aee305210fb5151d50ce3)
(br 184
(k 9 15 0x1472de4fc2de86b9ec287b9152d24358106e94e31d7f1792922da5cc5b477af2ab8b69af2f2a3b3e15129c5bc3bdd72ce638778beaa27bb161af71cab8f758c67c31eb48c755c18e718cb51c22ab49410a33ecf705d91f14eab81c4a31a11f65d8cb3dc5f1470dd0a31822ce3f9c66381aa6588a9c6518a29767bb5ea78b19750dd21e46d450b49c628a18a909be86828e9a851ca313e629be33a74a2a98831c3166ea2a9a92507e9353c4176b39152d251c639d21fa1ee31d153754f051cdf455310e90d09ba2ec1ba3c4bf18e37dbf59c67cb98b999638e6fa8e2a21f65cd211692da16d31573454f7514af01bab7947214448284d51153748314f17a26214f375152040dd2cd6f1ee429466384c4ab9075bca38f732c31cef10f0a71ee10628cc71c43dc8d1de719ea10717617677a4a4545a432c599ea2ae3dd0d22a18e61c5d9472de3dd3536427e5bcbf0bb28a31c5bca3a6a7885785198e7a827e629762b428c528a8943264cb3dcd505198e2fc5d8504a884288d514bb0af15128a28a4288128ccb3dcdd14326214aa08568bf14a0b3a8652a1a0b997d294f72ce51cc50c715e5bc2fa544a33dc2bd47375450a398a56428e5ecc52daa28578a32d2a8a2a0e398eb78f728e9a9be848106bd98e2cc14621a659b25388a87a8a75241453748a93175c545c7030ebfaa26e96663843c5fa8aab831c6caa283ade1872bc53814ec387a87a9bad790633e61cb331d47031d155442fc22aa894e4684c46e91531d3538d13)
(br 175
(k 8 12 0xa79412a24fc4fca09512fc1152a24fcaf2ec8f8e306e8ef5451d2ec15e5fa3e23a3d4b182fc59a9289ade13e2ec5f82de5a93e7a85a4bf44ce361c771133160f527ccb16616f20c6585a4c29355bc730baaa24d5092265f85f976ab86e82d25454f6bc59a3a42437c7486e96611d1ea608dd07a8e92bcb31ac53c1ba8eb5e2ccbb6fc62cb186f8e91ea72c3d4b371c3d46e95e42486b960cfb222d4f52cc5d8ee23a424bf5bc2225a40ec39b5edb96716927c22a4f8b33d40ad544398c15a4c289a9611c32c66e8c12d2a7873544a1b5e30a5a4b3474e331c3a40c3ac67a8e95bcc71de27c3642de7a98e598b791f32d07)
(br 94
(k 8 13 0x4e8a090d13f474f105f8a73ec29cef1ee6c88d828228c8331cf5085042a122bcbb151109434cb3dcdd07b9762fc9887e9252b24d49895e1511fa63a2674850ca718e544a388692522a5a54f17518226a78831d652b20c714687aa28a9ea0d924231d5116113127ea89e22a22a2909f628e53cb08538f718e585515a51d0c3887a2aa8831d6333e43d3544ce309a9d22d24d4909153742a20a931d15374788788538c743ce33d40bf24a4d4fb1de6c8f108a9655449888a90d564dd424262455510374c75441b26ea8e9aa26dc82a57518e3c4a3aea21e31d514d4868b4a2a0f717e7d8c707e8c7545410ef28e0cb55ca71bb31c2ecf75a54f09a9d20c74c49a915374af0a89d23743c4a706e98ea3818e8aaa221e9a9c68983dcd91e20c715e7b9ba84830e5bc6fcb79065198e3bc8d8f105aa8228e545870c743ce33d5cb)
(k 9 14 0xf129c4d4374fd31c6f84f8a71663e83c4a89aa0e92d4524a29513557d12507b9aa3ec6fa8a5686a85d9d228a6f9fa1155649888787e8fb152d0935514dd2bc564a29352a226a514f105d9f66c85950d0b2a1a9885ccc2a8a9f89a9652b28a9be2a20d6aa2b2a621665f4b9985514dd42418a1452fa7b94750c3dca3a6a6589f9de26a3bce33d41be6285f8af14e14a41cc54d45cd15087aea286166628c75140e329c57a1e8a831d6f14e38d250c716614522a4c4d913a538544a29d257a6a5682bc5d8b33542bc41d094d4928789810a715e3dd453d45042e6538c743d65282a28988f515142437c578f7515350a2aae0e329c57a1e8a95a159282a28a89454542bc5f8d911537c0ee3dca538d352759d0fb28214e37c37caf5143c46fa263d4fd0639c618ea382628aaca242ac8ce81e4e359545294176364f71470bf0c728e51ae626218e52a826f8f14250d07eaa226a13a2a5754c45645451b21ea28ba863aa24542e68aab20c74553111b21ea295e28e38d131412a207b94631d4318a15267461dad545650c58b33ec3dc63ae6a2a1209aade514cb0a738cf5375cb))))))
(br 205
(br 113
(k 9 18 0x2ee879514d416d52d812d2868a887b8a752d1503f8bb8f714ea1ab22a21eea18544b6ace0e69b8f71435dc7f0f714e46ae22ce51c2f2b3aa229651d351671512ce638bb9eea1a9a0c750d2951409d535511693645a80b6af2bb94d52cd909b8c743d514d41da6389f05a94e13e1ba5198e87805f2649d29c12a2647913a63a1aa28166c38b50b32a26898e09927c5a4a33dc1e45a8a304c8a35e4c38e653a2a70818225825966638b785a92916c4e94e2be15f61c61c7b96f28c5985998e28653b3e0ef0fe638f718729d8b1451430b31fcc71ee286538ef5dca505ab0e5154d22a59cbb8b310a28cc71be2ee584b78a894b2de5e85fcb357c264af88e9a85f91a14d29650c254598a1132a898e13259c5e92929c7b8fe28e5445dc5aad257cef1cc07928c61c544793645142de28c5f52c9d29c52c2d2bb8b49515bca33dc2d25185a8a89452cc9931ce14742d45193709aab25b4a8813e254ad0e1264d918228c7329c27c16d61d4b29cef0b6b0e5bc4f8b794328c52cbb94e7b8418a307094328c3849a95f2cc41aee0550febf8a895f24a454c110a30e59ca31cc35eaf94b2de10610a598a362c57c779451454d57712cc73d40b897ea8b0e17727cef011560498932a8b0e3856f0a09c24d4316e59710b697e5fda730ea8850814a5989d6642feb68ef5d462c2fda75447f52c1512cc2848347456461cbaa9a2b262c14a6fb8e61d514555f31c4d4a889a8e131c27c639dea382742a2928a889d454e9146284bf02f44cade61d512be59813a928a122a4184555116f4d4af96663a6e7581715156113756414ec388a96931c6f5375456f0c390628c5a43845b498969545871511c25149aade53a8e2a218710c6394eb385d42d5372d25449f57d13)
(br 117
(br 143
(k 8 13 0x16626c2d2a48b6981136a8b0e1292cc2bc5a936a585841812da949661e265abec392e0c3a9a5b521149282b48a49355bc212be82fc57a3a1592dabea2ab78fd1e217f26c9d52d070af0e10af1bea6a8a4a407eaf65dcaf1be12e2bc6fa9aa280af2146fa8a6282124b9665b4c514a18a5b4b52bc314529be8e82f22d42b936579fa94ad20bb97f384a882bc991c2bda8a3c41091be2d51d5a45ed4b17f1a70c57657b515295640c5484a8a9a2966151d26a2fe5dd45585470a91160f20fd22a5157129a58902212304b782d452a3a3f5694a44e85a49b046a6a2948a9451454249f07891a1522d245a3a534ef0b522a5345e884a521e22f45285448d51428a84a522b92e6587685f4b515c1fa4252928a4b966252106d383f49f04c8df54451509252548768364992cc790c393237c4d85b2745711628a4a40a691537c749023c8c108d2749b0b893a5844a55f15f62c75d6f22c472fd57)
(br 163
(k 9 15 0x9f96f25213f5349a9e21da4d4a68b094d2da23ab4a5223a1da505750a59695fd0917528217b5a4b69614247f27e28222a5d47a9354256f204b30c389d1dc084ad28e8fd5ed0704a4a2beebd9871451ea214608fd4a478916050a123444716651afee18e38a084756161c7715c4747e8dd39627408ebf8424a0ab22dab496141cbd11d1594549a8518832745fcb4941514e10b69ea2f61695e4bfb4a5b51d0a13f5295bc6f4e58e12122ea1c2a2862a9aac83854515116a9aac29b95e23a3142f28e9e211d5e4a0a5277826c5185185145a91538494936b789485a8dd13a5185a92ebd85a54505189b5a52914526a2d42d28e91526a5185a51d1fa2d2a2a52b788eef827c514be92928c5841f6b696151418ab4a524daaee384f85a93677833a8a9c2584aca6e6f80a516a3b47114d11516a4c95216a5148a9c23b8b088a8ee9b81da38aa229a4a44c9521d228a47456515264e15fcb31de0fd1ea1fa3d46e91d2da10a7094d2a4a104e96a748264428ee4dcb320cc7)
(br 183
(k 9 15 0x5184c571252bd95f0a898a4c47d92916d28a4d4a88a8a62c88a8935585a715f0af97127428c815442126055f1fa9a9290fb514472fc1b510cbf129282264af04da9616d1c27691d1814d5611352ea5f427470ada2ea504dc9716a4135264b89e2385815458704a49f131142518e99366f87e9810fb24ab888e925125644989321255ec7e96d4a4bf55c7707e8428fe5f8525691291c2a095f0a09423a4770a8aea16d5451528a0fd27c3f49d3a4c597e418a881753f525284214a514b2824c8ee115264528454a29320aa5084294a308292514dd264929411dc4746e8a09453f5692fc52c54423aa89255a4a5bae61d7f2ccc704c9291fa57d750ed17b1d22a262ae23f5450992be191264be8c142535052909544ab854571515150bd09aab2515712529287e8708fd5142fa84a6a070932146264d1212a8a2a5785f4a29061dc9d3146eae23f426a3f59d28a70892a52518e585149291528d7125257c5c4768c525257c8b0e65f82044714628a3f4fb06e9463f89284e8ed5e4514ba8a8a2a508a29253ec1b26cdf0850a10e9142bd8344264955e428a7e94211524a4e9d22590622a22a6e92509290928a4c9da08a945545b91513849495f3f4b331d371610849755b42cd3502cd6d4949aac2a08928235094d42d28ea7e2d21752fa598a1425415642a45e8a312526a1694fc21446a123f4ba90259837e84a6a099274564b69028a8584e1474af0274815b44d4629611fa4c85185185b16620c7f0b495228c578b69a51fa4d49d26c3f57b2f41028a8fd5c423a4546fc62a6a4d883166af97e1252825096d0fa1fa748928579751fcaf96663a961291293f46e8ba9dab689495f1428e93552507)
(k 7 11 0x27e838c726e063d09584cfa6ebd8a2826e5f946a593f5dc544d38a8a225ec2b2bdafe2f62a2398b369cdb97eaf8bcaf65fc9298a31d6906297b2756d52c4a49f9812748497e1694fcb304e90663abe8384d4c518b4547a8534c51ea2a2bcab208d614a697e31ce1aa2afa6edf817e638a485f9752f231d4d26a83abe2ea1c2a28a894d10924aa2af61b326aa2ab217517e5355157d376ac7f))))
(br 99
(k 9 15 0x1cc384748929091ccbbad20a8af270a222ce5fcbd8928af1da424736fc3d4044af6282515672ae7e8a895728a4c836708ed29c3845a42b47f62c1327486b4a293523a4c9c25785a484a8a52423ab48264e11d28aaa2899775bc5b4364132a28a526a849c21690f2708a50e9099385b32ee3983841b2bc264a687115204aa1a5348ead2544b783748aaa25bc993851351c504214e91b22947083e90913534221a474aca2a708a28e1226749320e126a545610ed5ecb492a2587a87a82d5ab1ee1321ee4286e70aee24a0dd0df455511ee708284612223744946fad28e88a9771ba0e11ba8a8c21de38569424730b69872a25bc6116f14e348730a715151c524a8ade70a2629610957d6f12516922a0a7455511ee7086ac7b8c224a37d69169302c58d78a716614eb4b3e8e8b39c72be15a1de508598dd264610ef1c2b4a123985c4a68fd3545bcaf9671453f4dd1c22fa59ca09d2578a896914730e28ed5ace22a3756f01513f567384a70b4a8a5244545a4b35456f5ed1306c18b46c9b9c259c748f545459cdd15e41c3d48e8848f541c5a4b387a93557cbb9bad58fe226384848af0e95dc1c274ad21352ee8e9091ea60844cdf1ea15e2ae545370af59c2644a96670a2a1422da4d474aee44d075bc5344a8e11d2212504dd0f51ba434d13dc4b20c23a13a708f507e9351428e85049bb9e7a83b88316670aee14522a708f508a9c2475cf62c166708dd2bc5142cc34507524a8a26b783d41323c9ba0514a892a3c9ba08113284a2a708e61c25794e07315e538b305285048494259ce15dc57af62eea1a8e0538e62527a8a52a422a534831b229c61cdd4d45e43745ccb496d2f28a94270820c53a1222a4d4a29c2295433dca3)
(br 111
(br 77
(k 9 16 0xb51fa252384988b14745449fa261cb25257cbf0eeab84541bd5458b226b88e12522f814ab8a8a28a7086e915425cb4dc0a293172c474989456bdd325225d570a516f51428a6e915425371fc0e150c4c470ade11d52cb492ec382da98ade61c2d42e6a69872a252898982455a711529a2de3b8a294d2344c46085f3ec29a3f4815a49488e1690c39bd474a29515358b25d5747c3ec5186e915424424578c294522a4c44c411a57a2a294e10b09452a45788e9151754349baf610d26ebdae60e6aba9a1df2628694523ab496d5ec175644b6ad2ab8b49315bd2917c0c290923ab4aae14523a86ae6e386a9de5bd3f0dc1c755ca8b4e5bc2d5370a2a6e2d426e8a9c22ea73cb48a2af661c455372aea68a69570babbe71c3554d28a3be71d1d5a52917c2d2a696f0d92d24545b4893841575cc9493a2bca89690b6b3e4a56f5141215d5ad2d26045a5451454a53172c05850d5148491d5cdc72de9f88e2c2564474204b98d547c515375341695eddf26e55d2925d47)
(br 81
(k 8 12 0x19f31629494aae0a29352948aa1222a70a6e25c7f044c7761c62d570544a551422a51571252898a8945385375bc0c521ab48455811692c29fae627e4556738450ca51c726e25c2525356d0e1212b4af62dab7bbe2c25653717d9f13f06d17322c5f2bd470ac98a5b47086585b50911d5730e16f0eee58bd870ae65bc5f2bc2d4106a69435142d2535452bc2e650cb4a8a29a5785cd4514d4dce14542bc2b2a2870ad228a4d55717d090bd9c751c4a470a8a1b130e5e5690708a917d735351d67c27e23811538484aaee39af0a8870a8a4756f73c5f28614d26e3755727e50c8362cf7)
(k 9 16 0x13716f1c22de7b8528e151c2f27c18ab782f85146288eb79ee59caf0af89bade094aae2faa694a12955cbd96f4242a2848e162cf712c51cb7851ca515c28a22a7094a18237452b8eab93f0a2aaec596f424f71cc8981c7425371cc2de9bb1607eb0eb7a265f88e9312261c25643854127eb38226a8a2a9b80dd514a8b66b3a3e0dd2344482ce3095a374470ac94553428a5a54d26a709d2a388a91d14b28616967d735345bca1ae216f5b4a1a5213528a3741baa2aa25a56f28652cb9b9617b2964693528630e5ecb9a9a2de11abd9434a42d2274b9a2a474e117cf72bc8301122b4f72de5287b9c226e51c7782123849f95a7b94720c7327c30a4c5090628750948e12be848da8686286d474286ac84748d1c2a6a2ab485bc771154dc0708c2568bea384c48a9695bca186294311515a474e15ccf75141aa1ee59ca3a1aa69150a1a8a2fc14d2855914d5150d1452be8a91d23415a1d452a1a54859c59c9894d4347726e023877535732de7b89728e62a4228e7e95e4580a2ae6568ab945294f722c29aa29351452a45a8a38c3a3612e22d0d169167474a2a525282b452a8e708ab855c2aea6ae67b94722c2be5681450fe36a9a4a4af95a8e8b38a3967534af94a4b8e6d98147514ad3842ae7b96f2944a451c55d292948492e02954d61c2525151f55caf92e5bc4b08691d3dca3851cad147294971cd9f057d0d5bc47c970a29512f68face02d2869451cd7371c16d4358728a8f84846c4bda8a17b5148ead2a685148ead294811a8691d5a4bd8a51694fce159d470b797b564615610b49151b430ea18b69612d25ed7348417967d735154d19f0b49455cca8886a86e3ae209711abd91d28a949ee5780b495161caf1dd6f44ccb)))
(br 101
(br 137
(k 7 10 0x1492d4af61cb38ee22a4d5075bc0f55456716f4343d48a93521aa09492c24d4a89326c85149f96a0ee1365448111a519da0b7aa25a48a9521355bc869b27094e12e5bc0fa4349b1452645b5292bc1461365a9da5a4454a29352a26c8454a3161364e129d47)
(br 187
(k 9 14 0x5a9d23c5790f12bea086e94329cb79474fc2fc8f9470ed0ea4345f3c4a71e44b847c68a2a47cf73545ed4d286264d13741ba4c92929a7495e1ba08d18a6a8d93dc2bc4d44d96a7494aa283c5870f12de4a4c11450ed3c486876a523c886a7e1352d46c836541374a514529a0ba9452a541374af4c40f11fcb79451451b24d47894e9281a2788fe0f115f2daba8feb7a1e4543bd1b3d4302a2949296d69811a22863bcf1564514c0ac228a52ca48d591f1ee28a605795640973c545585a70d58af2363f812ec3aae8fabe27e514604bc96161cb38514d91e253860a4a1672f2789153454d0a70f147c7b97a0ac95728a789a20a71755f4b396a30455caf9e2768f74a51d14115e25c5384b8a304ba86689e220e1465f8a292e1353045a84c8409434a4a329ced0acb5611d25d1f3bc2b2a18ef0948bd1425bcbeab255dc1077af25ccb0b562fa2da4d5572c25183546e8bd50c77ad27ba1204094e4d5092365bc08d29d4545409fa8aa091511526a5150927c3d4ef05bd354244fc375095144351529ca908d90d28a4f8a2a822824d4a2a120c55842ce3c93f51427eb4a1a539b20d121e1ba3d41e50d50545022545345150a1102215092bce1)
(br 207
(k 8 14 0x3f88fb0e4b8474f107688eb0e4249747d572de14526c52829a38421a70ad2c3a3e1c21e23a421a5b45291d514e15e4384789a2bf95ea382daa1a9a52c42470ac223a0b35b4f506c91528c5bcb495270a8e1ea28a3b48696f252b6828a4548d28c454a296f212549c2ab83d4529b205a8c14a51d3b42a46c9c2398788789da4543e4869b27c94d12e768f237450d3f5144c4ab87d0d9314f506e952364a68454a91b29f9c22964fc282b0b0e1465a5574249b11d21a3c40868dd29a3ca8a2de8a9c23c5472bca70b694555c062a8ab993f5e40dd17ab9a864fd091a750559094a1215ea28a3a3ab08688a72822f21b2a0ae655c2da9886155747587534f7)
(br 217
(k 8 12 0x864b8ef17414ebc9ee25214d2527b8459de8e83dd4d514a50ab9673c455d1b5349494e1574a4a291b51c2b2b99573dcf50a294e14127c55c0f286b0e5395270855c7f0ab9874754703d54d14a6c9290c3afe55ced04c9527094e2422daa2969099252ab85a4ab96d2f414e8ea9ac39ee39810957d1f14ec384b84b87329c57cbe9610ef1dab6a3eab8585871c223e1b23c4948feafa0e0d11822d51d015c9729d451793541e4608a72d2868838970839da3a4b50ed3052951c9b03fa9a29a8691d0a2a8e28e4b9071ea2a2565692e64845e4a0a8aa68a1a527b9aa2a257ca28346a292134451541534dd0992525341675054d252a29d211b23aa890910d45414d2e6d888559c584b69672d208553452af21ba2954151d45384af)
(k 9 16 0x4749896d47c1c221a98ade3b8b494ec38a18b7aa252c5cd4d3dc584a58a59732f6a6a0e1455b4b785bd455441c2474d11fc3d428a3c9c20b5514e926d47034423a9f9de4b84714b0f10ed4a55f41c7f05144b8c126278ab22f2b0b56bf825d51252424d38b48e6ab86049fa968388e9350e143426a848b4a6227e8e9e2c394e0b68af9612d28e93125d8734e0d51e2a5a0e0c21da2c2c391a23a4348aad2aba3e1b23043b49716930e30e2f83645a8fe43439a7e28a434948ed25ca713f25212e6aa0e1822d4ef51c5644fd1d14d23a7a82f6a3a9a12e8e85b4b9a3a1475ecc7ab27b8f53544749888e9a216d544b4a822f6544b095f424dd1150bd96a544544a0ace51d593a426a1675351b5444d5091470b4ace8da2a7095eed8a38284b38fe5f82da5445b4a89434241daa29c25190222461c879325387a8564c096927eb994b1690b88bd544a326aaba127b8b995f17f2ce57cd10b49755cc21ab486aaa2356a28a2a7eb395f5040a3384374204e129d6713f2e6838f74241154347894e1435a490a3e0a89695c44c54d2c2a19eec395e0548b51828faae14b0849e216a94abe3f8a68768e152d1f41c0848e6c3a8652c5157306e8a527e6291f21a1e213f314409465a47355ca71612e617f2e6578549de68852cab9452d4609da5054726dc7)))))
(k 9 18 0x514fd1da28c599710b328d2514a0ed26d3103c49b3446ca3a1715149a8ed1e284aae21209fab259cbd9464e8849313c5070a521228a424a34dc15e5984d89aa125b426cb355c0e6599094dc169424a309d2124d87895e83b7e0af5143750906ca3a425076ac7f13720e4c42cea29d22e257c849ba0ed1fc3b55103749b15126a8488eab98704555151428a6e91526a84a6e1b215e474a3076ab24749b41d8b1151a72521ba2749b93625257a8a1151dabd8a08ed4d4b6a621fa0d92ae4d8fb57c5e92947426a5ecb695f3546e8d94257718714628a1b251559076b7aa8a6e1614fc3b54941d135bc0609095dc832944583b85bc83a824188b2bc23a3b47ea961b23543644e8aeab9368f828c9b0991467885790914a15e424a30a318227e628fd0fd27e869366e82ee44c7309aaae4fd0928c43427486a3a13f2ae51a8a0fe27e55ca32f426a22a4347e8ca11a424c528c60ae22649b364a72fc4d429c9a8ed42405d55c398fe0d926ca7474ef))))))
(br 217
(br 37
(br 143
(k 8 13 0x429610949423b82faa695f2743f47aa521f6a2aee1632c2c397f41c0e129ac3a0e4184e8dd0bd98759c242c39ee4181654749887e91d18a6c8fd5349752d871870c11dd5726cdf07f15e16361c7709955c0df0a5265572a41d6c38df06e94a2ae252c39d65482641252929a7593a1455dcaf1dc52ca881fceb27457a0e418748bb9b237c2c657a0e4d97e0c526425cab90a08555c57a8a20e052cfd61c9925d2901d63b4992a45710903f4a918a949d6c383ad87061d4d3556720e5797e598578a6a1a46c12e3dcd38f22954522a4c855c344795142ae52a42a6afa0ed21a61c2a45146a95ebe9320972ae59d454a4f103ae4b8e159d455044843642a4528853ac2390955c54426a7891b14a4358725c484a88c11b23c50757ccb)
(br 123
(k 8 13 0x24246c1f620d8b2f6a28a5a3a2642a2418568c522a4fc8b3841c2a19c614b61cc797b14d252b195e1090568c11f49911d16529e5651538409b9692b5ad53ca088a90d1ea68a9a1d238423a778e12544ca524198e179286c38a197b5cc58cc7977169242c38c39411a2b9a9a17750d290a19452a22a256a122940d7b4ebe886a82b1a865e4a48a2a82282d08549a2b994f09aac2282b288e8a5545872641211f4a90a93d453c454a28d11b461c6a54f484af07d0a28fa3983146d0ee6a94aa68534a28d3a865b5630469aa15a778a95cd2925ccb)
(br 113
(k 7 12 0x27e4f82753f2fd7704fc265432d49f085132598528928a689d2a2b19d65fb0e3b828a5a4a8a9a384af93e0b19be22a274993ac22d132fd370529422644e84e8993ac26a384c3951132a781243d4758e21ea2a28e95a35abe4f8ba89d30ea689953c5456709a9511d64c88e8f553494ac60b4a2a22a21460aa28e82b55122a7aabe2d2454e120c0eb264a6ac617916a3056322a0769796bd1d1d6a8abe28a3ac710a8945264e12ccc7)
(k 9 17 0x212578bf4dd7b13712e31d63059484a9615eb1a6e17eb4aee7581ba5489d16941cbf1be4d826c848e155c2b49720e0d23ac83ad214d12e2d56708ead23c5076b4534bb9692ce1e2839a2658a68534b6ac65a4b2a520b19425fc8531c2da5a5872f65fd070a915e0eb2a4708474c120e3ac2bcb18c115241c7e8eb645515342bce107e9633ac1aa3f57b305292843ac708709454a49d31c83041c372fc16330ed7a6e6f93607e9d641cb395e1fa29a1d2948e11544a4610eb1295048511d0a90aaa682f67e9d69494a2be4a41e4e1254c72cc2c631e5fcbf4dcb38cb15e2a21c24256913a0834dcbd9d6638658be98b26e0759324eabe4a4bf15f2fe1322f6b490663a0e3fb7e1432bec3850d872c6838bc94124a2f250453525284374afa129b81dc58caf8af9d69b9672bc31646c36424b4e4b8af8a69292be4ba6e4d9be15e0fd2bceb09f9d60dc1aa3749b1fa1fa274629d657a0e34e132535371dcbf028abd8e12be508d121416a2487790a4b8a08bfaa24f8708305291c2548948549c242847475915212be8b4aa20c22be54a9a3849f06a8eb1c2374550c10ad1fa3747107a8fa2b4492a4252388a694529e4a4ad18423aaf87a8df1d6a688a9453841fa514eb4a48528437c7586f8dd0ea226a688e08e98157cc39d653cfd0248b195f214eb1ba5484548e94d26a2485490a7093a4198e14d1ace381423590a238df1092ee0a69422a4490ed2125343f525264eb2fc1a73bc9b1670a2a1254453d1b21ed39964b814d1ad774dc13a8e93109d26c28257c18a4eac2594993acbf0b50af16a4084255f3c42d2a0878a9a94996838af8bf058d2917b53537042afe10a505c757c6b0af9ba4c4212b9b961c758c4dd7b3ac1095cda70bcac65cd5f0614e1262a094d59d0714d0eb6042744c9a21d63d4bd8ef4a57720cc71fdab))))
(br 13
(br 112
(k 9 16 0x10a26e51cb50a39b22d4ad0106a695a398eb09d11f2d21dd5708a96a9b82754d14513a4dcb513f16930ea68bd96130e75952a39366f80ee41cd92b43d46e91521a4d4428ef51c17d311d64548b01e51f55c44d4720e4f952658718ef0af862ad22748d9deab809d5154d0a29066e91553c08527cdd13a2d45a51517cf72ce5d85a94521a46c15f2524dc7f30e75a0e5984e83f54d4a486822ab4951173514cb0d60514dd23a428429fa5d86b1dd67018a42ad22d2b0b0e11516a7489d1692da5844e8d6a58548b994b51461c8da2a658b08bd9872da59c27ea2ae6308a59671455cc8d08e8a291d13f38686ae6e385ccbda8a3869487307518a3868aa1ab3ad26fa8e16a3f453428ab99874545345cd1526d470848d61fa22a35b560a12ca8aa8e75a6e26e0ea3148f89d13751c9b1592c20855a5291154dc6b12932d070a29694746280d15cd4520d150dd22a5d9ee57814513a2f93222a7b9763bc274b48b5039a8a166544a28a289d4fc8a9b24c9c608d28a3c88796721230e11a86945454bb08a886945314bb0262b2a1a3d48d10d314793644d4b48569691412354511d1ea9488785948aaaec394b057ace55cc3ad2869526594e0a72ec398af88aa96514374af96515f20eb3aa220eb190615e042a8257ca916a2bc8304e8a29424284e8b53a4bb0a10751fa2d4a2932598ee0548bb20c57851cdd11d2825a9452cc9906e90608520caf27438c9f184454b190905d8e91fab294d54422abd8ac85da9ab18598e30b32ed5157c29c12a748fd0e30ed16a51547264b34dc87afe0b34545a822a419422d4fd02d4a920cdf0504fd2845a85a92a748514a08504bb15e7e9421522d4950a88af20c2d8bb27c855a4c7)
(br 148
(k 9 17 0x5a54737d0d047d4d0df1dc37c2ec6fa7e4c48d166ab86f8a7166a3a8a1be5e4484c504fcb5062a9a2be4ba426f8c29d28692513f11225c7b85a5671ee6f812e13aa693f59cc5063d8529ab39fa74a8a5782cea38f731c5985388d0c73bce31be0d13c425cc89872d2a693f12eb38bd9ee08b18a32d6951cdf2bc3c4609450bb1e212e31cef15e6882d4cb0ef31c4fcb497615f25cb335418750cb494e166638ef38c7d0cb17e27e354ef0bb1824c4599073b46ac4fc6089723ec3825d1f55c52cc3877c5f352bda8e6f9368e81527694e062a9a7895e0bf14ea69451da3a46f9368988384d9de15f09718eaca3a51431c4b8cb15e7b9aa18e18212e55c83936659da0a131c4b8628a38b3996b48a398228e5153f2bc51c47ca392e10d1946a89d24a609366fa120fd31c7782a55715e1073b4b50a71473bc7ba8a65822c539e214e5a9c67a8af96321e52c2ec6ad4d0af047cfd18a5485d91f2bd4d58c5a45d8b350c0a916a2bd1f26d4b0a18bb5a4b194b15f15f58c1be4d8fd52d1f25d870428c15a4c3828ab487ea82d78a185d8e35058758c1ea3585a976050a3a1427e8d63d5ab1c6af815edf8d6a598e30e30ea69752d250406292e26c65b5647d4d58c61c59a8615f6ac5fcaf1669fa0e1633d45a54d0535695ec1be4d8af52d250a0ac67ea6e26e1822144589d0ee5f8c708110a1dc4b8928773bc57cb498e5d8145184bf0ee37c9b18b1962ec970972cd1f55c0c52a45aa9609b52ccb1662bc23ab096d06bd7530a8ead2c38b6810a578cb31415e32cc54747ead2bf8564285692bc3985a4a916a0a118ab496d2bc9b02851d28ab49572cd7b51ceb)
(br 166
(br 122
(k 7 12 0x595370c51632be4dc9b3c4af3ac778af844ca113e30877059d8b2c661cbfb7e51cb3057cb18d6d59473acc70569b22bc2bc605573645794e6aca38f75145447795f46c5e4a78c384d8a75e5571452ae61c344a759c1b2538689eeb1841cb39752ae3fabe789960d927c598c383b982538095155755fc17f29d8130444c8531ce3)
(br 117
(k 8 15 0x17f0b1abe7785da4a4848e89d302b082cd4338c58cf10bb1de2425451f25d8703b97e3162ea4d4c59253c42fc87a8a5d91f55c57c5796307f07f6ac52caf62c5a461c23a61d5f2fc65b5624258d1f5842fe5a49b1610dfb1661d4b2c657857c7f32cf141c24a15e4e8951ac3a42cc3b90a26424abf8428ee3bc7d2ec30e2ea2548a8a88a14755f2c6358b1976d584945d49291561d4309d10a4555f38cc706b14533ebd813662cbf52cc397f2bedf85149b14513a28a6042bc4bad2c58a294235812ac59beafb5638d371450c752c7d8579e24dc6449b9791da3ed7f1691154dc2bc9b9611615a4bca963ed8f0c711d1ba5a5610c53c49b91561d47)
(k 9 16 0x3bc6f8658bf3c414e37c770a73ed0d0d91470788aa1e4a732c2a455cbb14e7782348f8a755c356544d913a9b97e13a5446fd5712e47c2a25a4d109d6045ccb49524fd4737d450c50fd1690fd6452126a10a494629a2788c39650fd5a48a9d218a0c55a459cba8c3ac65a52137422a3f5693a5a916910d2426eada18a32c544d110d1fa0f728e2f85e4cb25cd53c447c5eccf8b9b222f659c6057323418a8a8fd0c51fa35ad2a380be469061152344e8c5604689ee6f85988313aa88a91366886fa7e14e37c639fa0a08855cc4bace2e67b9766e8314a88a8a42b289a8c55843dca3886906755690ad09d12e62847d913f5673a5450cb1a229e09b484869a2788242b4a9e3ecdd1512f62cea298111553c7d84e8bb494e90bd85ccbd8dd20c8d14b09d242b997b314f70d513a2e65ecb391a26e59cc551cdf564af0539960a2976ab97e14e38c38c15a688e9544831666384589f37c29c29ce305386ad91374fd1d238cc71f4514628a29aa06ad6720cc71962ecdd0bb3a44dcdf2bc43cab8234bb14e5f82d2b997b4dcdf26d130e30c737c3142ce2bebc85f9fa6a9e213f51c10d2344e95a7b8d583146b51c2a4629ee458315452362425a4a28c5434cb37c1be628d51732f68d8c71731732fe7da8a6e95e0f731c5f8b31b21f66e85f85f8af20c13e7b9673ecdf0a718131c3dc8d15f2d2779c639815ea291b1e2354cb18e12e0cb176c38fb3746a9ee0d125c638a714524a3144e9767785d82ec6089d544176c393f50ca709f1662ecc715f073176b49de718fa0bf3c47d8dd07e89d2ec83897196354ef1ab0d38fd1dc3651f61c12e2747f18b0c15cd1f55c0ad15ea58fb09513a21a5144587313a568af5ccc38be0c4a1a3557330e9f8b997915247c9751cdf26d1d)))
(br 175
(k 9 14 0x16920e25c9b0638fb4747a9661362bcb499604fd8726e4d9be2cc0ee578609070dd26c57a1226a474b29d65f8b48af166638b384e8b50a89693acbf4dc2cc7583587a8eb2cd7f0b30509fa75ad2638504eb2f64d4b29d6848b30eb10663856996838fedf84e8dd1fa5944b84749f9364749b15e59c971d61ba4242cac59d69b9be09b41c578eb0eb2b2425372fc0aa848a79ea2bc28437c2e88525c1be504350924f9d66381ba3a5690e38d67598e1ea1ea4d4eb4dc13a8e88e9252ca8485249b2c6658b185249a9411aceb31d071fdab08e8408853acbf1de0fd1ba3c4af59c43c274579092fc27e8e9de04e9d21aa6e95eb39571dc1aa3745fceb2bc4242846289d0eb2651d3bc970778dd5a43550903f889142214bf1de7598e5d81665797e053d852ca5b52122a504af59c3ac7882183c4599d65fb0e8388e854509151474cb08eb0e2d426a614beb0e789d64b83acbb17d18130e8e90932c2124d8789d65faae8f80b52ccf522659c770b314222a4f8eb2d21155d4455432925a4316386bfb5ea8a3a6387a9134dce3)
(br 94
(br 180
(k 7 9 0x8683a50d22a4941d28692522aac95e1fa4fd073f45d98e38c26c7ea6e9285ec7e9814dd153ac1b22ec638638bb3ad250dd4343ad1542418ed5892982c5892b22a887193f0e31e2a893f6ac718718f1545b963c5843c4b0aa2c4817663b1646c38d0d59431c778538c71de71835aba985584eb51d1d)
(k 9 17 0x59cb198e6e8ef11607d1de20d0915144c5797611d26a789960314af286b0b0e16551d7b13758ceb0c726e2ec3aca7a4223a1472f67590748438d1556418e2fc3ad8152c474b694f2b24243ac7bb02ab81063ad8131c578bb58d35015e75b5a2da7ea962ea3f484ac6a0851ceb1ee1ba0891aceb176638748dd1ea8d8759e20a131c878f713e71aa2061d8551d1d0baa3ac295e929751254245d51d6241c68aafaa88ba9732f22a2585892c655ca88f5212da87592ebea6a15144cb18eb2ea2c65447e9ea1ea4d5095041d644cbab520c39faa087baa27a8548850dd1d64ca122a2584a587793f5cd1d5941516443dc57b1233e5458558c1c6bab162ae364909155cc51c839150eb1eec2af6acbae09b51cb18a393f13758c6b0f72ce5d89095111d3c48d9961d61d62bc7f092ac28397e17b2c635858cdd22a418bb31dab1841ba1e231c2ed7d4c4262ba90927e6056550c2cac38b08c71c69ba9e14e59c38d0f26e23a0c743c30a758e34dd6312523a2bd6762438c1d65f8c71c69b871a1eb28c387e8bb31c31c718fd29c34458cfd4dd7d544544b184fd1d2a24d45457d20e788718c70c750c9fa1e5cc1253ac71ac64d42fc598a718e38d514dd5909aac218e38d650a893511d26a6149fb0eb09593c4b98242b29613ad3751d7f04248e93527ed5852cc39854749aa8eb0858cf10f526a848fd50429659cab9e242453ca5a2a1e243446c71a2a605bf06596729c5ecf70eb4ddab0b9a3a2128691551d590f724a1a547492ace0cb30a38cf715eb186053521230e8eac21eab6aa22125443bc7305d9ba8d86e8e943407f28e578a59572fceb1ea3dc77a6e0d92fc87844cbb29c7b9c6b291a27e27e3994b0af0af29d670af16629d370a751c1ba8e8af3dcfb))
(br 76
(br 220
(br 178
(k 9 16 0x1870eb0b53d42ed093b446ca28c706299637c63a968e85f8af14e1de3acbb5f43ac32c5d93f3dc26e59d7b1451ea44c579095ccc3a8e1d626c7e8bb47c0639d676ab215e7a863a3ae08578731361962ec639062c64dcc59d62123f46e8f50c0b0a4fd1d61dab184614c093f0a73f44dc87ace2263f43ad4b0758b35153721ebd8989512124744753f11d60429ca38e344c44cc08f523a7eb0e1092425149f8fd2bc1523dc779963e8898fd1de4fc9b5cc770e31ee658b30a929c5d832c71b4e10732db735ed1afa1fac282bc98a1e15e9bace1b755cb390f1571d69b86f8a71a26054b62c55cb390f0eb15ea58a2a6ebd82bd0d26e51428e3d4a2b32d784d90914358c37d4b0bf1ee2ed4569c27ea2aceb988a8484ed22a3f4eb1732ce5446ea122927a83749fa1a46c758e34741c686a62c391a18e3acb18fd063a8e38d87061d212eaa493f28eb98718eb43c3ac538c70eb51c71a6ebf8515731d61663acd78bb1eebd8af10f15ebf8578d79315ec15e7b8a762c2ec579375fc7d05f47b90f69cd7af626ebfb020dd2bc3750959cfb)
(k 9 13 0x514a4831d4559c3b5510eb22617f30ed78a5b0a8eac217555c2ae8e91328ab0a6a0929d6a893115130a14b2ce658bf6ad45163175544bc82ed4530244d614d41676acbca8a1f62624fcf15445d41d64b8f76bc514a5b0a41d614758f3421794d44d4474baa92ab96708491d1d6ba88e93159c3029a91d58d510c0a6a49436ad7985475616241510eb5e5af1456843dc7588d4555711f1c63dc638bb6bd5107e8bb5e4a8a6a2f235e1eeb99763f54558c2ead49810c09753ac1a22ed516bcc2a3ab084856103f4976146e86fa62a2acebe89a92507d9095148a830a8a9452ea3ca6a6e8332a4868ceb48414e25cc52cec2a8a30247c5d85d4bd9d6615090df16a89a6a1212a275a4a768a29850b3b0a4c4fb06f82bcdf615451853543bd1b5cc2fc628a71363449f831ca12a2c0a968e8a2884aea2f29a8ba8733144c45cca59472cec2af6868ab8a718e25c5d9810d29d645458cc08eb0a5baa8ab6aec8b194b2a298836ad39b72cebd8849213bd855f559))
(k 9 14 0xeebab12ab87b9871752e661cc7a8217926e9a8759310bb26e84aa20fd5d541625631a131e494a0892b121d644cc083acab8a726ec7a8a9aac219158cb98b98b197f6ad3524a1d618a9a8b997f45420e3ad3503b9d692b3a4e84d42bd455cc1dc878fb2feba9ba0538bb31458cbcaa2a28ba94b0c72fe6045dac628a2745d9095cd3505d9573ad253b4454bf9750af5e42cd4318a26e51c9b4355908799631c57831db728a1f6ba95762c5145791321220ed7ae60eb1767683b5591ea6043ac5db56308a7875a9658ca293f15ea390726eb98a5b02468db9471d64dcfb63c3ac89838ceb6041baa89254241c662c8d9ba3b443c71a1a988719eac384c484898aa238d871872c6434a2ae61c68782261f5a9113565510d59d638d454dd7f5940f722ccb1660718d64f8a28c39c6658bb18e18e1f643d4526e26a58ce32cc1572fcbb09f22c4b82b93712e31cb3076b0e43cbe94b32c553ac3bc6049f9c63ac098b029a9b24fca70539c659841820c59a3a424610e328ebf98e39827e3994e0dd20c7598e0a744c608eb106658538718e644c0c7594aba8e47ceb2cc12528a505096849f8a28c72ae759763e8838a293f1372964fcdf0b096341c7f6ac37c22a3054b1151663057355c196a5a0e8f82a46093e3bc1732347d93f11c4253737c59a8e0408c2758b322a5d87890f26e4fc7d88a9761cca726da7))
(k 7 10 0xcb1661812cc7322608331c1132b45491665831d470a71c6b19661c60c25fcc71ccf506592e0e622cab97e0c728aa391f1c6599d617f1fd0723e12e41cef04b9e2374a732c4dcb31ab2ae2ae8f8a72fc0ee2b2544a5a6ed584fd4526212e12e56a12a38a58b994b30ea388a93155d1f37c9b)))))))
(br 112
(k 9 16 0x5a438c3a5ab2743b47e8950eb274b502523594d23a2f4344dd1adab28eb48f72141ba3b9325498e2e60a514f285691325cc5cc265410514551fa50484942b49066390f0a2a9e22a2742d48a9322124548520cf72ec234bf9bf1512d2454294508bb3f4254e91090435095a48a92a3f45a85048912a528e211538c4745a88691d29ac48ed2cea39326391f2cc0d63acc71960711066388b0ef1d66f8b351c61c65a3e1732b4639ee21e61c1321f6428be7b8c72ec28a5a4c70a7aca5b447453d155a587010d5a58753cc762c4549f87d90f5144344288e90d51429e8e96a18753d155a57738c9f0174c720c07961cb185d84e906106a7873174c73f42ae584a28fd21a43c8a97603ba8a4e88e89f96330e86915364e303b906189294769762cc22a4a8dd14a3f47331c990a293a2d4ad14f18a42430eb490f2ae515150849692a2ab85a51d1152d286b0e0be1cd0f2a421aab90f11514d28e52d0d61cd932ca7)
(br 148
(k 8 13 0x608ed1aa3bc3b57725ccb07792e3dc539761c6598539573b4778f732c2fc4e9be0a131c50c7794e718e60f11d24b8e31be8988f8f707792e5049f97629c598df0bf18e29c734240b529c152a28b69572d49732c32cb30b314e166718718e6639ea08b3bc638b3018a2c8e66588f90622cdf08f97e2ec638b33540fd18a5d8b3514899d22d25145147f07f14e2ecef0a750ce32940a916aa391f25c18750c7e8d60a516a35a8e1252da0aa5e9422865a8595871652c655d7b1432ee58dab07a942a39524198e09755c5a43f56331cbb03993a09b8fe3994209bac630e5ed576fc29211d24a20a9a5146b262d59520b4aae29a55d3720c5a44dd6327e3f94a5f85a5092ea2fe9f9631470c398a5eca08fd47c971570fd18a254254a91045297e1fa3d43f4bf8950fd5a4551430b490ab684485d90a264fd294c72cceb)
(br 166
(br 122
(k 7 16 0x1b2539c60b190f514eb14e598a38e310f28a0bcaa2788c155ca70d929e28a3649714529cf732c29c2b47e8a720c1424184296613e25c58cc394229cfd0a0aea8998120c284539662a8214e3166528284548ad20c7306b12e29c27c548c094241b563085988312e16625ca51dc1cc3acb35fcc7)
(br 142
(k 8 14 0x6fae60c714ea78569beb480c116ca738c2a46f8c537c778d51e23dc970a91b2304a732c3bc2423044e9c63747d94e14e3ec2f436a9e2a4f72ec1f65390712e598fa0bb0b3aa27182fc8308d2ec45b0e7887b84188b13e6f846c6a9960ae5d9deb9837c6a9962cc63a960f11c6868928df77c5e431d2529ea28538c762c38c868719e25ead217627c598a71be7d94a1ba1de0d95cc5394f0a714a15a6ab0e7b9961aa63831ca5011ca3ae659c8b0ef27c6395a2fcdf05a44c8fe61cc70c727c3ec3ec7f1de539c639817e689250cb1792fd873c4196689250c737d4b0584a914a6f8515bf0c7176d58e3495691473eceb)
(k 9 17 0x4193a0993c446c4e9ba157274b48ab9e27480da484c53dc5f89f354bb05a5210f7364d532c374214ef31c58c8a850d155a4e30890778a932c970bb23e2249f0cb1764582ec7910a26a2a85f98a3f41ba3c4bb1962864d4e3185ab0bf14e2cc718458b358c32d7708b53c31c71b563b81ee658e31bec89810b2b221e4d58d9644c2a821ee6ad81764b6b1e62cbe97307b9aa1c63dc851beb185ccdf6043dc71b56d481ccdf0df2fc598bb14eac91a0bf3a42fcf112523e778434f126e43ce35fc13a5386f86f88b5649f16614f3dc539767d86388b12e37c31c6e8cb1be548544779b20df4946e952ea86c85d8df18e18e46d4f28236b5a1fa32c3dcdf1e23a437ce34343c46f86f8c72a42fc6f897214d15a5450788e34d42f67d8a29c6868c38789b237cc5038d752366c83c8851b22a5450fb13a46ca7963484a89ba9885ecc3a8e55c1e2a391f32c71871947035b5638c9514725c4944e8494a113a5e8c58fd302344a920cc708b0fe152274458c713e26e3fb560c758c9f9c647cbf03f45514a638bd9631fc18e8aa8e0878ee4dc850fe14a639c630e58c58d4547cb311f08d2d2ab85a525052a4ab198e5d9d60a097651c970548c53c4a70bb08d0f129d572fc37420c29cf11d23498e37c28a9a8356638df59d5138c0a15057b1774fc2d25daae0d131d473ad13)))
(br 94
(k 8 13 0x43c63a6a5fc5948aad20e67d84d4f126e7e8f10fd3643f5210d4ef1e232d632a2454e31163085f8f73ec1c68a87e8e943432c45a4ab4a9e0a71e2658748dd31c22aa88baa6a71a2613f14a788a193f2a21ee7d82f277a9e18214a63aa2b49c627e27ec39732960c394e4955129610a1c656a9eb49b20835a429cfb3751d0ef0bb1f62ccd909714e41cab9da0a79513dcab9962fc639ba848504f11512c6638b308a95a09f50cb696a14e2ccc138cf504f8bf47cdf8242545611e28f92e2964fc78a0e1871412a224a3fb565fa6e17e7184954112555c58ca5826450ab2132b2854ad241b7e151282b194338c0d6a895904baa2505630a8b0e58c61c8350dab31ceb)
(br 76
(br 220
(k 8 12 0x1de6f861ca71066386f8ef0591524b8a732c14e604cb18e848e60a294e28a46cc3a8e302344f732c2cc4fc8798759429d632ce719ea1131065a88b17e02a98ea38a2a3e3f4b3063aae5d86e87720e1e23754732c3569a9151ea1634d4b29453f418ea39873bc638bb17e7883b9f68e82c2c39571dc27d4720e31ced6042ec31c31c6e966a382cc5da8a3c51f25ceb06895a11d29e7b88694551ca904b99637c39832d471ee5493e07e9e21d6878ef25c7b9761b22ec3ac972cc28a13525cf118223a434d91ba658ef1211b2304e329c7d)
(k 9 15 0x7b8a732c718c72ae929150834d44b8494b5071aca55cb19ea468ab8bb0bb6d44b855c8d32d7d0c712e18e25d7d1632a2c388fa963ed1d059ac626e18e515b506b25d653f423e6ac5da8a38c12ea28e35f412e598c11526e847c63a9638c51cfb4742f2a29630b31761662ed45594fd104eb0ef1c61092fa1ee1ee4b8e34758132c0dd474831d663865830e8e9c63ed8127e3f4a71cc0df4d44e8a1afa0e31d6a188b0e31be3ad35474550791162ec1ee5d8bf274c502a4bf20c1c67596625c458a38f714e14e3dd0d1c6658ee0a738c1d66391f14e5988b0779b22c659ce30973acbb0549ba1875cc5dc6f8eb52d1d1490da48454afa434cb1842cc8f8a711f14e6587593f29253cbb08a91d54458d351de71afe1662ec2ec53aca53c29d673eca508ea8e2262187183c9960cb51c7b9524f83989093f13f544e31de538d08a49250fb1d6a2886a8229e55d355dc4948e90d4fcbb0d91761c65385d92e598fa12e2a4544bb1c637c2ec598ab86ea9e6583dc5399631c734240bba6a3baae08aaa2c48ba9512f236a604a8b129a83b859a6a164868c21de3bb6a25d4158c1de3153522a0bb3142ec71a6a17692b3a06598aa29ba0df51447cbca6a3150d56422a6f8638b336418ea786fa8a7e820cdf1d205d9431e54538d0d0549b22fea88fd0c74241524b8c7166a29bab294a07ba8a09721ea291b59429c7baae6585985aaca14eb19c67a8ba8ab8a59573b45fd7512512522a4e89a91537452c9b9dabbab2181674ba8a8945644c28544ac9412fc38cb312e2ec890bb2d5630a29572c661d3524a1515149a85d9510bf6ad253b56110924a5fc424b51252a212e2cca38bb514718c726e768a290927e5fcab854aea6e82cc3b97f31c6ad373f5653adcb))
(k 7 12 0x3dc638a71cc5984b8a744c2a41ee5699638c07320cc71965387187d2ccf50a71be25c6388b0a71eea28e332c638638e32cc770779962fc6385387f38d7f01cc9732c5981dea290d32c8b18429c599f6528a391f1c628e1424198e15128ab293f0fd14a61cc0ac655cbf15918e18ea391f2cceb))))))))
(br 229
(br 37
(br 123
(k 8 15 0xc55bc286cf80c3a9a90aa25290962c544a2a6e5a58b16914d2a2c393758c29ad598752c2963ed6f50caf20c4b828a4344a5575a58b0868e12dab4a86519be1515bc2a25ccd10751c24a8d61523bc374e126a1ba1ba1f4869a2d4812aa78990dd4244d16d4a43846e90d2da688ea2c629a60429e6e856a2a68b16a89066384a8991150fb29a4a5451ea22a7093e05458b53ca194a1693748a9c2519c61792b4c38b51292a221a5a83a94f0c3ac6a895a848a08c3ad20ae4a4315775cca517929e504c38a194130e2ee31573294252b9a12518a786249abae121544b690d26a504a6b0eb18cfa862da50d732bccb)
(br 113
(k 7 12 0xe107796a7593e08a84ea4aa88ef3ac8997e07789d2862193e2261de7597ebb857c2d4ef27c1be1fceb2265fa6e15a374374991da2c65fd4d0eb08a8c116a419eaaf8274bf17715a2754b10d14d13a8a8535153ac7aabe1153d4264a55447f0b797720c2de5454121e57d8b04e9d669d6f2fe57c3884e8fe52a960928b51451c4a52cc16a758a0a2641ac69a815a4a9ea294ef061cb792a5182a24ca2a5984549a93a5b4b5384c7)
(br 143
(k 7 11 0x34650d6f2c67595e0d61b2a596926cdf13e2cc1fa418789293acbf61c28a5995f3562be6585151b2d27782c6949661e2434cb0afa82544a78f526c32cef61c97069d4b37c3acbf0cb14b3166f8518df1ba52a6230e68cb19d615126494a125f8ae0519d65f828d6937c4712919f30e4a457da332c296848eb37c9755c094b0eaf92e30e5bcaf0d596f57c3c56332c0ed2da504eb212b78848519d6c38c587e96d5bcaf2fd07)
(br 183
(k 8 13 0xfd24a28ceb52cb989b15f1461d626cbf71c2be087a623049b62cdf1662fc471a31a33ac52c65b3e0b69d65783ad4b0fd6acd197ebb85a45b4504fd3acaf1092963f4a0936b18284af3ac18a4349895e14a4db8e6f82a2b4a121295b47685296d3027e9d65fb0e3b8a29350a110668c505633f42c6564eb0eb424bf0e121262c3987e8730a8a2a294759065787598b2fc28a8a8ac9f2163454a28a51dc9b37d3708a96d0504b28c558d373f4af0485735b42e6b68ed1fccb16d1da4247e8274ed0b68b22ccfd0ed5841da5b55115f0ea2654b314eb2fd0710909d1513f4869c23d40e158cbbaf23a5071592126083a8991c24a53102827e9b22944a9ea26a3f4e90951d207d12a869327096610d2bc988b89293d4768df05996171cbf85798b41ce128c1453849aa2a22a1f457c9d5b43442fd310484a8abe4c96676820c4c97e03e885504af8d62825e4832842fc419d228257ca294b2ccfd3acc7)
(k 9 12 0x15f26c9d0e66f89f97e0a52125f8b99962b937055cb99967792e29617e29a65ac6838a596331c2125f808337c4ca125fa6e2bc11557cb98368eb1bab1875a2222a2556920cc71730c5abea893f0bf97e2bd4b41c2fc6f8af0c38514dd4dcdf0eb2bc770af9872bcc12be44c3046e9421d64e9062e61731dc9bac61d63845289557cb317328cc70afaa24fc3020af31d6d61c3ad7f52d071adbf04d82e67794f69ccb25c1d637471d7313113171c9b94d58c4d47a84c4ed1bad486e942bb9066385345dcb19d6424bf1090b518a398a6a5217757cf132c0fd58ca595120cc741c03149d53d8725c61d070e9142142a686296316929a57ca13f4424dd4dc1da42458caf9d6838772fc2bec38ac857caf07caf26149b58cc3a6e6f85d4a2ae61c22eea788e2c61ba3f8bb87a8e11fab1ae62e62a24dd6329e1425444744c830b2a9a26e26ebb98753c534535210dd1fab48a788a97f564c0aa2af85049a9515e4d793714129e5949a94d57d633acc71adab)))))
(br 161
(k 8 15 0x3dc6fa1a2f822abb8869155bce30e3ade6f8e604e8c716a539c637d630454f713e7186dcbf829ac5ad2d794b2c67198ea783bd770e3196538df0a71be0735cca79967b81ac5185e5150ef4954b16343ce316663a8a10f32c27c7b9c62c624ab9814f5d4a338d4b21e639ea058d291ba344c090610653cbb9466387b867cb49ee2d28f96f5dccb028d731ccc796337d0916f13a2d42143f54f2a41c62a24a9c620c848e60a890a20d69296a798e32c31c5a48ab3e6f94628e41c7b8b99be0b510639871a9e6393e21e22a53cbb94622a14552ca090f27428cb538c11514aa5a9e05d20c1fa6e91528c7331ca70a90c758c5196670816325d1f5dc0fd22ab49755dcbf96f51c282b785bd094a5071ab1065bc2944954d1da0735dc9f02d4772febc8bfa4ab7a96151212b785bcb312eb1a8222a18b4554d0418a512e9297a0d65dc424b316f20c4b9ba2de58cbb8bf9812de20d473f56931ceb)
(br 119
(k 8 11 0x9d18eba8f12a29a8b498a90b7e29ca39fa29658ca8a6a18b2ec29ce34954f0cb0c70a71961fae27d91b14e1968f86389714e92a9a18e1762f8638a71cd29514163514c504f8bb14ea28c597f544ed053838d77604a8a2241d3538432c2e662cbb90632ced0a51061825d8971969a82ec39bf632c18e418bb6fd254242a43b80fa5389f494e31967a86089d28e16d51c71b0e27c4b86fc4e98e1574d4bf12e061c97534c517718755d350aba6e13a6389f0a897a214484ba9324ba4a5db161422a44e98e1fc13a638a538c8f90625c132274c709903ea4a5ea6e1693f43f5371fc1374949925cbb58ceb)
(br 63
(k 9 13 0x1c23d4c70c72cc5181eaa598e2fce30a914e2d4e11ea638374a52fc0e11ea3b5bf2de639660a28b53847a9662fc539c604c9c65384dce30a710a7098e25cbb58c106b996312e1be17a8497e1c242410a70ad22f28898e18e14eb6951051a6a18ea8a8a13e28a3645a84dd79454a70a716a639c214e3dc639ea718e60a50e11da374a703f569058d692a2c5a227090663826e6e8ab9d25297e18e29c1ee418538a32742d2638f75b42643168a97aa894a21a45422a9b85298152c46c7488a90ab498e1461468a9ee709c6a789b828a638bf5a41fab49454dc87aee1096246254d2ea51451c2fd3754426eb28a393728ab49fabf86385e4c717e3f5370ba9652825fa0eb7828ec793737c8384b8b797717f4dd072cc444274598ed5bc1fa3b4b35fcc752c17eb78d79c32a2386b798e18e4b8b48bf0b294d5a49a9452a25d82eaacb1211a9a82fc995456f4dd8b047c852cc25c2944e8991511fa2497e9b8a094d03f5415bcb312e8389494507e966a594d0528d61ea514a114b282598c21fab48504fd444c758ceb)
(br 245
(k 8 13 0x7706098716ca713e25c1c24182d8454e114a5fcc71873dce353c59861c770509c62da3f56f13a6387193e25c2de534c72cceb1870c707b98e5187b97f1512a2c296d29a454e161ce30f72ae61c4b996a796f68c14ea38bf03645aaae25ca732c1bf55da730e5dae630e05bceb61c7720e14d30e30eb79d6638f702d58738ca720c5bc4d47a85a9c25bcc714e5989704289918705e9d64c9066380e35354f294282429c27b861c7d21209ba6a234e31ba528282869151da4c8fd384a70849ee3ac972ed63)
(k 9 15 0xc70b999631ca70c38e6a384f8bf0cb29ce305bca317f2ee538518735cccb05a873146539c61060c3a9a60483184bf8598830d58e314e418b3534691461ccc73d43645181e4c3873364514a891528ca7021aee1460e6274519b22d4a738c316604b798722a519ee08aade519be0a79fa29e8a8a79632dea88b18548a7a2ab48b1aa2a6812aa6ad2c09060fd16a5156302d49958ce32e65bcb31461ccc73841416456f0b7a8e282514c727c1c24a483ade30e5dcbfa8e518a88504bf0b5282494c75bc12955ca347d8b0b78a69811815bc7190663ac6758424374e108693561c61c9b96962d4f0fd0eb2ec4a87e8bb5cca594f60429e5d8c1534a10504a59d68893a1ea3b46e87a8eb0ee1c2255695342d250b025498e0218ee55c8394a27e544ab94f1692aec5a1209913ab784c89d31ceb2fc83075b0e13561c3ac7720e5f8708a5036ec59873855138ca38294e31ccc7029ec4b16b483d4708e362d8707090632c2a4708beb99ee51831c5f90638c3842e6bb996157424bf12530e3d4709c62f814aa398e47c5d814a718bb31ce153c0d6638639c647c14a2ecc720ec59d64f8c3852cc39c2181254c38e60f713a1fa2d5691811fab78c594f544e120c5298e0a79ba5287d11329e58ce12ec4fc529c30899da3858721e16f2c251462821276a7ebb8e630e89ae6658518c598716331661cf506397a182a68992955106390f44c0d918e2749952c364a2a6e43ca54d41634354510d3166c8b514f2de30e5354b087987265633168a9c27194e15897))))))
(br 112
(k 8 14 0xd585edbf31e6accb2bc08b2a2418b794635e4d9beab85a8d585edab0d109d314868ad5bca304556f17c9b37c22ab7840b3a3566ea8a4d47e94d16f29a6ad153acaf08d2cd3717b11d146c59631790474a6a9ec593f28ce304dd7b3162f95e7b859859ade0d596f3acaf4dc4dcb793a83829657c22a424a0942579d63584e8a107593137c3dc5a4a09ba0b195f1acb7b567590a1d6374992a42e257caca2a1d213a3a8e33ac52ca0a0e5a9060f70d6c58a894f28ab386acbdace52c5056f41ca30a899f57c0fd23ab49372827589b95f67d6f0a894559caf8a89c655c4548e94113257c12a2650d4dd6f62c14110d4dc995bd632ccc7)
(br 166
(k 9 16 0x2957b2965799f20e25c13a5f89715e4d81423599f4dc1dac58c7af65f89b96737ca30b390758cbd99f32c15e5f83ac3b97e2cd570b34dc2fd071a3025486ac65985a58b20d5f1de0a52cc3442544ea4a75af66381d65189b4dc5788e8af97b1632f6419d663815e75af615e31d8b41c7f6fc0bd9363f5070ee5783d476ace185322b39fa4d4bd8a7868aa2898af59cbb97b20caf98e051ace8989b9366f82bd770c797f2ee5795f41c1815eca795f2bc5ecaf97e9b833a28577302bd8bb89baf6a796306f8a147453d1557cc73ac24ad38b39be2ee03acd11eaaf9355dc8331c2fc6385785a57b2a2929d69b87a857857cbf69c639373ad071fdab09fb1631c2a4cb17b083146c59630bda9e28253c9732c6394a29e28c28cc73d462cc797709b90720c7d853c6897975ca0996bd95e7b833e578345632d24baee0976acb1ace1d62bc6a85f93a838c59630fd18b346528d39d65f8b355c0a515eb19967ba3e05f8b35dc7702951b2a22748993e0a51fc4e97e2cd3717f0ef2a211521aba95157da304544e90627d5f0a7aee57d356ac22a514af9513027a91315118211b57ca88fe24a9a8ef2958b31c0d7af25293e3d4146c5a9e35628d773dce3)
(br 184
(k 9 16 0x8d264bf13a9b8970cfa9613ab186eaf66381ba578a50bda6e759672fc2f69b9572ce6f94617e41c4b93616725c69d0732c16373cbf0629d65189b2fc59aae0b1b5e4d8bf1669b857a0e15f2145ec831630fd28a5457b0eb151504a12cc59cbd946638848424bf3ac3ac571090b19a313a5ec833acc70fd26a4dc63a0e3fb7e04c475b4e6f92e41c53c53c7a9fa4d4bd8831de57c26a545af29e22a3d45e4ce9fa3755f3acc70a7b4e46cb38df1770a79061fa495773acc713507590920cc70bb9d629659cbb9ea78a0e3fb561672be578afa0e1a21fa364689ea13528a4c4af3a4c704fd4522608b1366aa127881fa274af136a29313a4bf02fd094d44dd2502bd512628a9351514949d14124a09d11aa8a2a2c660535062a6acf863a62be824aab97e15e838418b331c125282e398ecf9fa7583b87e8bdaae1361369a8c5af69b8be4fc6385f8fd0d19c720cc7028cd968c18a9ab3e9b9d66fade06aceb33e5785ecb49964baee3562a2b1ace2f614a26c4b9be3bc145116759fa42421258d91294bf55c2125f83f56f1353c4eb41d1f0a316329e28ccb18e18b28c386bd90d0d385758ca792e658c72941a76bd632de146639ea26e33e62cbd98f2ee4188b0a7af629ee19512866595e7b84695118e2ee31d350a5a6a50c7784d49d15f374c70274bf18e2cd352a23bd373ac59c518518b54dc6089a9433dc16a4c85990a6385f81c41f8851acc71fc1dc1825f8f70fc8d1371ee31cef29428c3dc9f1660a89452b460a9e11b57c9f16628cc73d4e3)
(br 175
(k 8 13 0x17e2f667ccb026eb19be2bc839361692ae1795049bac617f2f6b187a89514ac5aa2639661be3ac658af0d3ac668cbd9d64198e0eb2fc65a0e3fb7e0951422988504298e22a9b95e27c4185f90726c3ac3acbf026d372ce6f92e1d613658c75996838a797f0eb1671755dcdd20cc71fdab0748d92fc1093acbf0615a33ac4d9beab88a8848eb2fc106759be9b823a5b47e9b21364e97e8381a24e8a12bc4f8cf8759a758c3a58b2cc3b4748af1ea0acac6504b33ac8331d6f0579662ce1095bd0710955cbf0bdace1e2839968f8166bb8ee16f27c14a4f8eb6ac59a6e09f6bc2b2604a8a2a758b30ad0c0aee5447f0eb182418a89668e82142b5150a12ee609062ccf531ce3)
(k 9 14 0xa114529e16a2a5412264b86396619638c458b305ed7d0a352d57051a961faa0a0e1be2c63f9574dcbf15128a53c14241a961fa0b196f3f4832744ba82639d60219522740a96ac711fc830f725c458c710929e6eaa243437c71ada07f2fcfd1572de1c637d4b4d42fc6f8a09373ad7b28c28c639371c650cb329407f41c3dc9732c598296504a120c58cb31511fa2ae5bd3528cc73d43564b8b1a0e17755c1fd072fc14b2c6d592e6f8b326c1676747e87d9911c68e9815eca196710f6049f8759fa76a8a52415ea2886a2213f3ac899da2de3bd1d584474a293120ebd97f1075bd3515715e3dc545673ec26ab797b1076fc59c63b568783dd6f2fe5dc4d8ee41c4b8c73b4af12e38c7b90707f31d1d09718e86a960dd4d4a890d4dd5915715e3dcb3831da30df0df35463b566fc5dce343c15e7b85ecd79773ac5798e17e31d0752c37c3422cd452bc3e8314a31661452a27e8dd2bceb06056f2fe62d3506f8bf6acfd44c7aa6eb28718cb15e11362cb78454df1d6cfaae2bc5fade1de7185faae15e7b847ccb1ee3bc975dc6f9511ee5188a8fd2a25782cca91f41ea759156043dc974dc1ee5182848316f2cceb0831f4c70b196f5445bd4928618e2c6424579812fd4b41c29e37e6ad455ec37c5bcaf50d675f40a59826390624a5147b9e24b844c972a4609961c659837d5723e2cc2ae5faee07f2fc65a0e4d825cdf054a8a43c25d4132c3f8a313a5dc570431dc28d072fc598598f71de1fcc72940a792e59c7f1075bc282b19ee6584fc9f1462cce33d42de4fcbf052cbf5bc778a5a3eab837cab97e2cd371ab25c1631fc3f56f52c9f8a893f32c5ecb341c1fabd8282a7b5628a544a59415bc8331ceb69c99)))))))))))
(vacT 55)))))))))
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
(vacF 95)
(up
(br 87
(br 117
(br 112
(k 8 15 0x9a93d024c951474547298626c3ec162aeab26287289515104a986b4a7a56828e6ad6939410d30c9517a21a33e2b88f3149a84a8dd17a29e3d88d186ac98a4d49d0bf9671fca39caae83126eace2e659c62b1ea881a2c4a8e12a3145e94e29ed58b3aa2147356bf8628d1136cfaba8a946a68a095f0d09765f567062d3f314264509760705772fe5188f315ab5643142b9ba08f314312614dd0fb0588a73146eabad0ace1a20b72fabf9672be628574a33755953415f2ce58a9a8a828cbd0568a167caf98614e14e21c2b9460833945687916a479a29ea7208759c19c3da7a2ba264544aea821895440b56555d505673242baa08a39795341ec21a3da9a10aa08a09152c59114d0624dd654544588c4ad2a6a2a17d29d3908f29a1e4728ae96aa0ace0f22ce6e89d16f15f2de419ca0576245892a282172165892d53d344fd)
(br 100
(br 146
(k 8 13 0x2f6c79771fc2b810e2d2bb88e569262a2584a78c59615dd6f0d59fa5745bd5107b1631935bd4102f2c998b6556f544ad0aea7e05756f5c45eb160ad3122b9fa2f43f45775cc7b260ad18a9a8bd6ad6f65551026c5762c314c58c5ade0f6d5aee0933f42bb1ea7946ba832a7ea821693154d0b894d6b4b28b75445ec9f837664dd716ecaaa20ad544316a88fe29a3f431ec5aa235ba60624fd31eca8bd5441fac793b5856f28c63c35ac797764c5d81ad4255164c5bade43ace028d895a4a881ec5b98a26cba8c4aa24eb3a2a22a20b7a1262aee358872f4a686288513a16f64c571932fe2742323149d4a45eaee1772ca235192a216a274d58ee04d88511a5a89d5bcd5867c6b24cc528c2848757559)
(k 9 16 0xad0d5b2628d752b205c97a31456aea564b74d41427a8a88c997f574dd0a882cec78fe6aca3b264395a22a21c314b12dc5442a2628ae2dc62c4656716e2ce53c7f74c5ec5458f10e2ddab05fd5d2a28aa8e51a9a1470c55752928222a28e15d5d2bea68574b7b260b9574a34d42d2a69411412521f6a68f614d26cb702dd654fc4d45cd6514aa89690932fe2dc438575740d145452aa24a419526d514d4574b09655056f28d910a08fb5dc5bcbb8a11f65b8264a3aa25342c6d58b18f5316316574b0b2ab78b0a8ea0b2610e22c53c5a88b0c997753cb79f63d8a695117753c26a4c82653565494ade15d4a54715c5dc2b49314f1695dc6b0b726c569791423ed95252b785e450b2aa3a82518af85a4bf8fa28e458c09f6a68c598107dade9f87aa8251d292c5750ebb120891323121ec9d654dd0a39162642d2545473454d034565544a6a320ba8cfabacaa8e2ba5d41bac98791750ad2c264d5d28d955bd4159c67c0876a56f28c6a44596e30a3561775fc5dc2b946caaba1ab63caf85fd5f2ee61d3b0aeb2a9e0b397f3443154f59418aa7ac233e53c2de59cddb2a3522ce6ec62b2ac497b28c61cb396f2be5b8629650d98d6ca8cab1228c5dcb71ab32a66ce58c524d7f5754705ed471ec5bc5bd4766c09b1f462b2a53c2de4d8c39950b75bcc78face857c62b2a34463c5198753d615945d4408a1035a8e21c314b705710251b2a0a11367d8d11a453ca562551484fd))
(k 9 14 0x58a720971ec15d2a292ade2de4188d28e5181bca32c4bd051a9e59c3046284c88d2b4bb28e31e12a2c42b46288f1acbb4e43ec4784a8a323421c12a2b4651acbb0564952dc9a9511510bc9812d5352b411e2dc51ab262ade929862b25942ea564a34d40a328ecfb7657cbf8529952ce57cacaa2a68a88a893233e5fd4d0c5afeafa7227a4d454410ea89522a2574544a35654d0314c31ac539090b3859d656bd512ee3141591adab57d5d0871461af33e51af6a0a725e9ba12a2c421a5394728c13929a4a8b15fd5f0655672b228d4d0518f65053916528292aa20a707b15156458a9a51814e3d9469298a0fb1ec17729c20d471ec4a851dbb0a3a82c990eb38146a7947594254b2ac24e52105fcbca8ebe9391395344e5412c4fd00b128cc51154655d15a548c51465ecaf8568a351d691672bea8a9a1523142f81b4c523c2b25357f29c5fc3d8c517f2be479769c8b7854829abfa3213254ace434564c529c1e462829ae797f59caca3247a4a6182be7a8b395f455390aca32315253e4d1)))
(br 125
(k 9 14 0x3154d27a6183052129a564182ac97a0d615929a609112f46708d15f2a25ed4d062ac616f2c659c7b05bd7553cb397b28cacaa28885fd6317f2beaca72619ba0c55441895bcac8b7946a8a7a2d417f2f6518cd57431eb395f5454d0a303158b59d4d15f31e9ea720b4ab22647e8ae15a6188694d0cd3f419a889391fa5293519c0fd3348523cbb0618c55440c3255514f4312574d117a30c57456a6ab08b396318316230d5f4e4504058926b398a2ce2c49d19aae84d4628cd5ec6b4bd98957d51272a68ae8c198153415d3d14d09318327a2824f56f15c956542be9e96a04ed675744d55128cc906147b5449e8ae862cb39615bd95504cd3f4b738421c9c8438b13f421c928fd2f41f20a69c2ae946272ac94d60c3f96f1fa588bb31417d2bab7a824f460c5da9a13d60d393441415a4a4a9a6696e047b3e02c55967c8f494a6abe146a7815f4959f30e53cc78c7af6478a79590ac92a2c53924abf8b72ec56407f254d1ab25b97b0b757c1ad62d595456f30ce5)
(br 97
(br 114
(br 156
(k 7 10 0xdbaceaf85358114a57c2eaaf91ecf8b182beb191e0d1abe478fecf823d9f17f16e57d635a43ae2b98f23c5b92a2c57b2ec2ee5357b11e63c27a595490b7162a68cf8cf9655dc51ab2bf868c5eccf92a21c8f57d0b043b461ea2d228d6727ac783146b0468b53464a86b23c31e654708d6564a30628d621c17c374628d6518a695923dbb67d5b)
(k 9 15 0x51929132232564478952cc42c478b495d1694f44f48f2540a61bc4592a28c5244f494a8e3595a2b22b29a88d08d1c2a3835a1659afe3025e4518a787094657c5b8c79bb2fe2fe5b97605bb465e57f17f10ea7847abe85861db313b5ec2dc5ed3b2b2dc817f2b46b0bfb025648f4f415a3159d335a30ac96e28cb151d6915f15919a6a5a357d9f2ce17b2164d59f28c2be59cb9ab219f2e6aca52e78949491672f62ce5ed4767c62cc3a9edd819a568fe16eb48ba8b116e3342dd5942c53c0b76cc6e9a370d5951d7f5745a4bc98113d4ec21d595454d0bf8698c565467d6956411eb1a822ce564baaa22d22de5a4baaa28a8ba85bab211e5fc33451a9e2d258cb7ab2558335631675442ac37466aeaa48b797f565950ba9592b6b1a52b282ec53d0b0bda765640b123cc553d475a4334b39595454d4442dc3345195a0bb9466287c8a894d604ad1ac5983c6cfabe478ae95102395a23c7f02b25059f23d631595446d14f03462c47b57d9f23c5b857c8f0d6bfad25d82f64aabe5cc28c23cac9772fabf98f13d2b22b2bfabe06b5fc518cf98f23d4f5a439ec58bd9732eecf8c58cf8bdb9ed1abe0cfb1a5e54d2fa5dc70ccfab2bfaba85831eb4b3e5ec3597717718f23de31d72ee63c5645655f31e47b9e18f2eebd81acad19c3145dcac98f2d446946dd82ce2445191a2d5af2dd5b0565693149a95115923c2ee5ecc5216544565350af9621462be63cb14d456457c5650b2a243b4647bc6129574a88c795915957c8f73c1512b2b38912345182f8af91e5a96e29e0d642c2cd355657f5bd25))
(br 120
(k 9 14 0x564565353743d40cd3747f122568564c594f46456d351a251866862d0b28c10227ccd34d6905193d13d63d3b5454d04797f3d429a4798a0bd0a3534f50a34f4d10bd17f146ae93d0afb3e146aca9a6ea7209f07927abf95a0d61648f16216923c324a08911e4252534914f420418a408a55a4cd04798a14e8c94668a4a29a4f45e8508929026684f56129a16159ca68d6488b51a30c4abab0a42079284484a68672cc5349a8c51750b0a8e90aba534c56541c4a8a7a358ac8cd0ca95905926a9e8f24882f5590b3ab21a6315752c2ae828e699635d4b0a7a9091ee7814235ad218f34c9e835aba908508628ee0a14642f6ae95931e628d63d8564a3a4216151d5d0b1aea31eb0a7a31e2d25ec915348f6ec0c514251d4d27a26a2924d4b19421295749a98a48842d5d26a5aab21475749c8a6851cb7aba1a15bd355642ce4d4ceaba2b257d634f4911e45344f42b25dd5d4a451c5990b5356915d27a5a99abf85647d11e159312ae9420dd1f42f62c94231e0b2a391e46856c991515345a4a8a4a4d5190a395b22c0a23297a1dc5d4a78a69ea15d29ab3a762e662d591acc514f2920bb9594e5951594a55d0bfab29e8a8a6a0de19b565475350b28cd5)
(br 122
(k 9 13 0x16e69863dbb2fe63423cb7334518c10c916257c2dcd30a31a14d4c157435e5fccf9465a42b4d34545ec518c4969146cf8adaba04797f67c518b55755903c8da2d4bf8cf98f28c284b70af8da2ce2babf8bf97b57cc78b229a2d25ed5f68c8f4f459cad88f0bd96762cc79a318b2dd5f09e95923ca68ad0acbae62c564a695d59c955fcd309eab613d384a68adb1e15927a35abe3d83cafe2b60a69c2b39732f60b3af6708bd8eeadb3e14ebf9466ea7215a15a3357f095067c6b1b487028abe2b2264571a321cb508a9091b406d4f4a68bd2556934410e448ac89d234cd23c12a21c3b96a5ba4a0baa8253456d390498772dc9559c0bd5d5412925342844a8d6668a094d15d18a235392125349c91e17523c6b0dd6355915d2ce2124e453109139634a6aba4e42ceafb1aac869845a16ba91e4a84a88d1412525eca695f23ccd1b40bf975564a493a16e6088595b4255d10b0c397b56d8f0a68e159c0c51e55d5ec17759d7b56c56d0b67d3928c5fc1e435abeaca4a5243c91916e28c8f047a3211e28d0b1ad4d01e48f142858b74f428cb383c85fc954a4a10509463581e4509a627a5bcc6abe4645b91e6686886b08f15f1acc10478a6a16dc9465dd9f2be3465dc33ea693d42d7f1e5391490ce95d2de4a8bd1a29284a81ad1b5474a4ad17abaa12b48c78478b757c2bacf98f2ec594aeab613a29e63c24c59d47142479a608f57c264af9672ec284b38a356d190508f61dc59c8f3141022855f2dd75484d5)
(k 9 16 0x624a5544484519aa4e4028dbb334acaa2889395949a89a89ead258c2d29ea2a05b8a3336b7ab22ee12267c614b518b5a5594a4a48689490f23124d5292d231604eb9e598dd2d462c912d2aca7aae80caade5a54159c16f5a45a96628ccd5748a85ecc39953125fd5d0b191e59c59aa231e5fcd18b394658d694f43548a811e5aa7a4d4ad115314b75840a13545b8c50c51aab08b13341aa4d4b4b1e33456cb99692be9e9671695655117f2b22c43c9ba5845b86b70d591bc6e98a2c44a4b08dd354644ac97f4d4a304a5954340de518b762d670a38b728d593143222dcbf946565351792d2316b389a8dd5fcb3b865a423cd18dd2becfab26a92217f2d2568a38b728c28c5b85ba52628d53355d0b99460bf95b70cb980c098956d7151dcf67ca357418f2c4c597328c4f4669aab4a2aa6851d6916f1593342a4acb0aa8818aa396133418a59ccd2b2a8a9a1952d418f654a31490f26aaa29e858431e58cc596f146b48a9544cd0dd16a1a360495152089146a89616253d4551103c8d1176cf97f15b0b52d225230a2d2d4b42cfab26a8628518bf98f11e2dcc530a14663c379aab385fd6906a8dd57d9f5654d051a9a8a82f6adb0214d5a4b395d2b258d7f0ae873c47a16bdb1658d5f1670e795d56ca10c08f259862d592cebf8535ef31e5180a12fa489aa4545916a2b257da30a12c48f67d3d4e4e1))))
(br 91
(k 9 13 0x25421c588b395f07316ad186a8f914d590bfab2849421f214cb908719a2ec2ecaf8a396f0e6d185356442ca08d54248f0b785d87f18c2992a0fe534cd17c50413d3947e9324243f49e96a50859c952b41fa4a8b527a56404f4f4669592d4d51671ab3465856f5042725853d3e48f05a9413f4868ad8b7a823555d15b1565bc4992a0b52745a50d1351aa434a692aac86a8d10fd5053d09eac22ee7e94d0932b4cd17ce1042cb78e61fa5dc9333418c16a574a68534813f49361c950a099a4e484959204a094d07ca7a504a69224ab3a27264c4fc5330e1651aaae9595bc498d798756d6707e92116a9e83f83f8a642c5d8ab254a102992a051d3d29ad79561cc2ed870a6b3861c5582b0fd14c5da7a15f2de61d5b0fd51c558b7a1643842c5d9472ac2992a508ee14713c334908ae1f22792a504fd16a6688724251d8710b1cc4846689085a89e19a484570fe3886a8faae83fa4a3445a8ca06ab5e5d85db0e42c5f03344915c3347f0be13c932ac31827a43ade15c5323cf5)
(br 191
(k 9 14 0x534132a79393542b2888d51391aa9e9353e40991acd517a272524a685dca38d6ac8494ae9aa2f53d09289953c298c78d6588c6136264688530889624e4f958cae9390b5654a68494aeab24ed3d05656f28e4d8a12c411a8499a6a8ae24a3f42b2359320fd10a3582b94726cd50bb8ee0ac9aa4454726c4240a15a4489aaa78495695646b19c15c3554715915921251cd51f24a84d5591f29e85a4d524a6691e559ca1fa0b1494484a69353f4c90aca7212629a4c9fa5e89a89f04d491242ac826c9f53c7d09a92153c3744785da42ac93216f53d25031a5e5592ceae925244b4a126a9e201a247932aea4a27a534aca7214d56415a928ae8a72d2594595253f4cd3240fa59c0bb4e492aca4e4b486724c3185f42c8f254165494a69fa6697a2be15f4f4b393213917aac842d5f4f5253e42420fd1f4cd15c2f8b78bb12617651c7710905749f2ec7d26c6714714c0c642457cbb0911fa2b2849564a8a790912626c298f22be5344082b2b4a4a53c9315d28e424ab3342ecd58cf89319f0bd5ecab51d2123cd53d457466857459d152642ba8a824c318a390b15c8f4f4b5058aba4549aa126a83954d22a1891aa8aa7a888a78ae96919a28e5e5675342c2858b10c09722c22c5692d42c42c485ad20572258929c0915758915d2c6c09329e9fa29a0d5aba5aab203264796aac8ae63c346654b50b331659cd157d3d4e4e1)
(br 201
(k 9 16 0x2c627c59cbaa8e2ce334ac8912ea1593d443821c6b14eeba4a0b4ab2729630a722a4f4e14456f17916951c5a4b3a9a1672ea848dda76a8b1e17731e15d56491027ca399a5654d05d9563c47aaeab49aa0cd63d2553c1fa24a5347e9ea374bd084ad258cae94f1ac1247d3d41f4fd3543f41691fa1ca36972374bd07e9ea648d6438325412160fa15aae96129a5d54129a9492a35851cb7ad24d9aa0e129ca0a222ba2f6a68a088d1aa7282b49f1aa78a4a1922f429a3d4c909b1726a8fa13621cd104a88d384a73f4cd14731619f2deb486256f0fd51d5d3d45bca387094e9d80d53f595282ebac69e8b794f0f51f20f24a49f9aa2c65bd1167c212574d51a2534928395255bc434bba9eb4ab21f80b15d4fd0588ae9c253a7e2ea5656f5dc14f6ac6b0e129cb7b1e11a17759c9e9fa1625651151c12a0ce668132788fd26cb15bc254374b151c9f0bb8bbace2ba43459d8f29dd30ac858cb1395111631fa564c907919a1ac0e50da4896230e274cd26c15958ca88d6574b91591626e9aab78534e51c2036a52ac8535292c42e41e2cf8ee3c9aa0aeb3e709faa38ae1673845dc7cb1a0f52e43d4c914f2b27ca4a14f494538d11752ce7a85885353f29e539ab19f29ea39c21472dea08589725e9fa0a68fd2c4a10ac94d2c4504bd374151454a694e6ac2eeb4a8e70a22438a62b251c51cf509c94d3d4574f109d94f63c439470ab10e51ce505bcb39fa5349c90e63c59d473d5410f542cbd13929e584f90b4a7a3345ec624a6ace565390b50689a35a473d5d2c2c490b06255d5bc62d692c258d41067c8731e5bca3b123ae63ca3a82b382fa51da508965541334fd38406e4996f04f57b67c06d564848991ad6f15c59cb096f0b396f2ea84aa20935a43a6499613354f63c29e1ea368fd16a498ac90915c2549e8cd14d27a564b39c2169424f52ad473548f)
(k 9 15 0x7c8d527d870adaeabb85d5774341c23586adad0ba9267eaee05c97a384fd21c4fb1603f49524d7709327c1632126a8f95ec53c4e4a78fd24d770f924a1c27e90e3585743554f18c0952ecd527c776bc27c1251c23558759c930a10fa0fa59c509aa55859c9c80c650ad232ab39fa708f929c17a2f685817aad9ea384994e43d42ac53490926a7853dab0b39ea53d5b5042acad8ad926849aa0bdab67a8a886a8f917ab4a9e928d6c782ea335413f44253902f9261592449e92118c0f2282494cd0cfaba90a762ba15d5359f2deac848a122b9aa2822ca28ea0ab20cfabe24a5f56f564a7a162b20a0a4a5c90e24a6697a0ae29aa382e4ac90928e558632541ac2de5f4b4a4aaca7a0ab1025346d334d539427acf9692de15d5ecc7868d595bd250baabe63d39059c992d22ba58d41090aca50575167534fd0bd9260cd5942d29ea16af88596f2cec782821a8d6059212358da43a4a31e12625d5f0b2abe358874e4bd01e56967c1e4408791323e9fa212574a7a422b22344c8612d23692614f2cec783596757c630ae89e8cd272928bd96f4255f04ca9a53cb7b1e242a395628e5341b5590fd0990b218c409229e867d5d2129088492533457354f502ce57d6949559045467d694f55f05e96aac8604bdabe9c9ea7c867ca38a62ec212264d529a3589c85c9aa4985a9412ba51cab1470c7a724983f58f18c9515129a2ba62462d4115b282dd9fa31e9c90e1324345e8b50a6b3e5a45a9aa2ce9cab217d31261cc796a2a22826aa9a14e2d460499068ad2a685a8d116f5056116f16f2cec5ad25bc68d5b2c2c785bccfaba2ceb4a8e15d26468abe2be0a15a5a32de2deb090ec49fa1812c65a8d502d4b911a2a5891aa8aa2235e61c5ed8f18f2be0ae9a35ed5f15dcf4e53d085057cc7a12b484f4572d41b54d35435453a221aa2c2534448654c7b3a18f2554d5a5413f4cd3848f)))))))
(br 159
(br 121
(k 9 12 0x6690d1fa1833342345989e6c8869c2066b5660c730b51fa574334d90cd3849b1250cd2b2574d1125364835dc3345080f2ba8ac8be1fa3349e90d13d9b3464d9d613d2ca688af96536438441a7a5aab2ac9653646149e9c24d85f0b519a688629b24d85f60db304d99a5a98d564614ae8ae941334fd0ae9a236460d690d95955f2ba66a4a0a317c19a314d91a24d9eabb824a504cd09e936314d905d46693692992cd9a309b1923345182d4cd23d973ac57023d7f0589c2af833470b025645f10ed986682b4284f517cd30558a3594a0a4a668f53642b2869c2bb8284a319a32408d5fc4957736429a3f48b0fd5dc18a519755ccc91dc11a6691e758fe0c0a9a5657f2be15917f335691fa2d4564849b23858302ba92a1215d4346ac60d5f2ba9299a37e09e629ea688668306598c53349b36459c614fd159434e15dc2b21752ee928ee2ce2f99214d1e49e9b20a611aae88b30e1925352528266879d95334acbae19a4f45dc3357f79c4f10e27a3b8564595972be6691ed18c48629792baac95f0f55ddab3ac93)
(br 117
(k 8 13 0x334e51954f492817c32e5191a6c84d89e94104d8be2d253a4ac582c6b29952b2505752be5a99a5e84e4a694629a8689c9614f4141534a7057d2957452458a7a5a99a1594e459cca85a4b397929c16250abaaca9a1590a71e458a9a8698a7081a331639aba494ba99a21c14621cfd0b999b28c43a4ab78b282ea3e89968c18ad1976a685745bc7d5d462aca9494d175504fd1512ba05756f2a25358b335910b29892eecb8bf8a35bd754944f0aeab2176534f50544b08b5654a30e94a4574b18b3975655413f41265bc654bbb4232a624a698ab382b45bcfd6545bd635d458ce9494771410bb187282a69ea1892ea32ab2932252624b50146429422de4db2aa09fa0a6b165085094d61c3f48495d2e2625512ba5358b0a6b16425a159c32acd8545955945bcb1a826257501263eb2aba98b1366685358b3a52517cc9)
(k 9 14 0x434e915d0bfaba345692ea2ee6c95739416710eb78438f91fc589ca13d162929d229d630bb0569223985dcad1fc57cbb98b15d58cb315d1a232e5fc4958d2aeb191e05d58d58c5947eaeea085a4b898157cc6941494e933404e4e52855d15d4547490d16704e4649a5685672b2aeb26bb8bb8ac97702cd776fd5d1775047f15927a22a22ad0ace4345649e9770fd21a5349eace2f87e93d21a4394ed983f4ae9222145a8b78e62ee3a5771f22c4b529a1f24c8ae8ae9fa535411fc3f45a94110e17704aa72535676fc5f24c4349e82ce5aa7a9c815642acea6859d4d09eb122cea08b39d55dd5d3f4a762c16f1266a8cd09496f16f505673227eaba1613542e2ae9629e8ae93d4556338456442cb7b9657c2b25350b1f2538b28d50ae9aac68fd16ab18216bf95f0ae94d42c214a762c7308d1aa21453ac62e8ba82823eaeace85747f176b383255d2ea265671f45085bcbaa825942f44c97624c8f58c53859cceaba52405b59ca729257db30d12825244a4494a097aba95f58c5f2542ca354a0ac610a539770afb660fe24c5386a94123cb3ac62f99a2b217568d5f30e36629a0b4a9a85b66dc98d59cb78575590aeab25085759359c10b59d5d3f57716732e5bc040a9a5748559c3f57729d8b21cf5)))
(br 175
(br 117
(k 9 15 0x9e85a99a19a7c8e502c4b1aba434c519a7085755717519a8a811aab961564baa6a0c5982ae88b534c913c2843c89c921142ae82f48d42426a749671650fd2d57929a0ba96a4a8284f34855d13522a849922c655c4f56f0c904a5655d4b5574cd024d7f31633829aa893973d671752fe27a9c8438cd55d9717317f2eae197b51c32eba9572c2b79862f8254459672b2278ac8fe2de1a35346fccb9a34e4b78fe618584a68a622a4f4f909509317655cb797a2c226cb79573e45f0aba2a4f4b089b13ccd058a7a16a14d14cae8fe5bc9515a728a699a0951fd0d30c09515c49862d5926c544aba1a2789a8d598b0589896ad595347f314e10175544ae95a9a89a94d45422c604ba96321cb39fa3f96f0574b54d43342a266aae175356ca9815351503fbb60592c2a892915115a9a9127e89e649f6316544ab8b92de16f2d5592ce1671fcab8d19761a355d6f30c16f2d55d16f1612ae7d9f21291e45a88d0d197b4f56109497624d5729a6199a15d2d42c29e9f60f20e921d6f13529aab986061a9a29a9a90d5644d44d4b53a41fc5d81623f8bb2855d59cc53848f)
(br 121
(k 9 13 0x83425251ea6c8d11a61833d4ac86682ba2d53d3f47c9c233a312312aca4a0e9364aea6a84b163a656cba87a9492ba33434c284f50d9495596ac34469adebb8be04f49f2e5590c5aba5d4275253d44949aa12047ab25c847858a4a4d50909094259c334909676ccc59ea698434ae88f0bb8be23ccd56459cc5859c5f316698c11627a8c493905aab25450d058ab292a12688668669f218a2d447962708e60b52740b52c55d2126682debe9254249e8162aca7a54424a58a126688485bd8b18a7a982688a683d44f2b29e82dec5a7a4242de2949f2ee9299a05949e95d6bc7d3d5213649b0364698fed58575c308b6ad6f05999a2de748b12b4668ae9693167a9a60b134c669c213d4f4ae9255bd8b1f4bc9363a4574929666c821a5a8fd2c411e7a8ae8c497f356b2a1a9089284692526c544584d7ade4799a2ba2bad58664cab5662d6f4f4d113c1a6b797115d5dc35636242492ade55c1255c4d11c2ae89e58bae3862ca4f4312e1a8eae96959d3b)
(br 125
(k 9 18 0x1575643f85a42d294ade5f409b2d56f2fe63465d57564b39aa9d813655c52ab21592ae9297528e2f6564b79752aeae92a24a15a2de4d89e55cb1355090aea922b2ba8564d5494a68b19910bb2deacaae1fccd021c8f1d72b2b1aae17b2ae3c85bc9b334438ce1973464384a53d2a22ce5a53b16317f32eab96f09511eb4ab2928564b11632f64a8b397268d3918b5347f30c0d52c2a8a7a57431658d3d3f44f4bb09db462ecb182ba5d96f68d5955c186b78b0b0659c4383569e967306bd8d596f5a4316334d518b10ec49773f4ab8be33814d27a489362b4d518a1393545749b2ee58cd50b14d44e4aea7a4357b0d53f4ab93a27a13d4e4a6ad204dab2d1aae1632c45bd3d3067e9ca0d506aab29caba4d413658cd53129e96a0ab9aa8694929a2d22d2a69631fa9e99a27829a588f93342baac93b2ce6283229aaae072b1658d3d4e4544668604b48a272a9a618fe70810e58d5708d1223389a8abab24ec2de198cb90eb18fe6182c65d9861692a255c910585952449d0abad25aa760beaa27294916a0bead255d59189545250a89632ec5a85aaae9aa126a824aa897264858cb49514f40c32ed514d47e9c20bb21c9d862d3b5bc2ec27ad798b0bb90630cbb5bc2ae5d84897b1fa5a4ab8a22a2564b915727a90814a41b16584619775bc6717c36a4584984990251c5f1a32ae62c8705856f2fe5f4d516f126585652ee9d89e31658ca68a69256b40b2b1aca22a4f4f90bd98b25458d3b24268c62d6f30c7f334e9)
(br 97
(k 9 14 0xb787f19a9eac60d516934a928a14f49aab20cd364b486f15122a2a234d4d2c622a9c8fe22a4f56f0545152ba6688494d1950bfb46ae94d4d55955ce114d0568ee5d80b526d2516643ade1475ec25c26d2529a26c971e4d916a0b54956f0b7aea2deacaae2f82b2a392529a48815c4f4ac88734c564c096a92ade0baac6346ac976ab91e2ae5bc2aec893d2ea3865bd5923c62cbd9572de598b18730331dc2e49d96f2cc2f82cd59534564b7aaef98b78b913b09e8f25c8565575bcb321c34c62cc0862ab2425390172c5b86ac93b495671fce50ab9761cc338314d91670b1234e51a63f8ab86716a15721c6f26c16a176ab8698fe4a8a6890aaed783664baf624a5342f64aa7227290b9eb382544392134c2549e9c232e4d4909b2508be1971021769ca42051172346a682e5674e4e51a63f82b262c8719a1fd255bc34c17f58cbd81d83368dd7019b46439761fd5723cf502c6298bb89e9254eca68f224a454a6992668494cd1634f4a686556f21a4682992e728fe27c0bb21d6f13e2a2396ab96f2f606621a58c729a63255927645be62d45d8bdace3f8ee0bb0f6e78cb97f2ce32e6bcbfac65ec13d29a9c8334728c962d5159dcf1fc3649c892ad208d27acb83b58c12651c8d42497024a498bb21d972f6ab82846688d3649089a92527a2d47b13d27cbb05097633bae62c24a4f5b12d255c242ad86345aa7ab1b5e16a34c548cd62c875bc5f0a88cbad2ac98b2f6176b183c88d2f65d40bab465fccb8ae4581e446ac668c337cc604a89212ea29a0c5ad26055927692b8627642472af6b38fe2c65ecd198b0c59162c62c6cb97b2edd705a97662c875bc65c22c7f1262ec24c11526ab1b1a0be66976eb868cbb21d5723ce9)
(k 9 16 0xb124a59cae9ca3f83f89f0d12ba24a5dc7f394cd09d17a3947e82984553b2c6c487c9ca3652506693d5955d2e409d1f436459cfd2647310e1623f9c22b608489e5d8708b92123fb565bc1d213a162ae93d1fa7084f4a13d44f58c1ca5c80faae821456942848b52ce5885749915a2d41ca434a6ab222abe95d4e4a69624f4a113ce1027942484f51cc1d23d44249e9c227826a4348493d2ba7089e59c7f0f55bcaba76346438ee0708f56fcb7b162de1d24244f4e116f2ae7a976eb8ac909175157334908494ab8fe7c9ea1573e4e11cc316b790e24a55c4f8849252ae6a8e116126a5e492855cd5424e94ec8f02ba3e56773c3a443adec58b783f8b09df316b790ed5807f3a4b55dc3947495742597084b2e35e77c2124948765c7f06aa4a2c25c8f51752c28492e0ad9095ecc5b5e6ccd5b9eed8ab81aaae8cb98b494bf9ca3a55913d12531a345592ee18d302929773a4cd17714d2ae4f4d10aeab22ba5a53d2ae5a9c22424f4a68192ae92ace8b191e2ba4945fd3d242509ea0c49aa4d4e91ab2fe1c224a74b16ac9574242baac90905c9090cd1c2aeb16177575b373d676fc5f)))))
(br 183
(br 117
(br 47
(k 9 13 0x22a4d416a9aaae27ab08ac93d056ac6152a89595d4504282caaa231665c9a8b9565250d4b2209d66d592ce051b369a9295d5573942b2ae92928215917abc8568fa15a74a6a17a2a417aaca1216a2f456ad20c49596f4312cab366fc61ab2ce93aa88625672ea05093a1f65a946232544955655d4943122ea4daa215d66cc999155c74a2a2c62caab97503a4a32ea9a826c5c946b285d49b1423a94622a4d4ba9671d2caa4a4eb12a889480a1575953024ca42a38ae8f50b0b2a58c2ba3d59528d7504947a94650ace2c215a9a9d2a09fa648908e909d21a01e55162cac9e69e92104d5512b25945e8e62ece975c21a4f57113d3843a4928fe1d21e42827482752522a3cb425d427a594ae9e62a274b16398c092109e96a13a9290d1e4a759c1d24c8a084eabad084f4f304d4a0b36928bd5458b15712517aa8b0209d17a3a4b0a8217a92ab2519b20c9aa255d9519b564125254e9070b3664cfb28c4a47e826d25504282c982f49b01cc81504b89e692aa224aacb161e607915965cc34a42ba51cac8f6136254429460f6504b52f42a27d959151232cd8949860acaa2928cba52b285e8a9504c95d4cd)
(k 9 16 0x12a1e52530c5080e9544ac98a4f47e8f270826a4f47908d3a571142384d908a9d2051967655510848b393aceab21674ec2ce4e8ac98a284a35752504d4d1a4aa8851aba1d259cbaa827e992086ab26293d1fa15d2a25652518a24a3c99a08a9464c89a93d1e42ea9a95d27a79925364a71512b21295d4544a0a4a618e103156124ab893b0c5a7a7099a00518aacaa42c49655449480aacaaeaa09fa167164b09fa2b44aaa2564669712522ba9da4a649f616755cac815c9918b4a42824959559c1a32ed252ae4398622a26a455572c206250d55cb0ab23a4c5384116cd892b2e19166cbd8b89412bac9bae0e91e6574b2aa20799363a595026c813cd2550411626d255658b15915930c9286191a2ae24aac96a6285a825440a522c4790acaba79aea6691e159494ab8ae9575ec5d55111e03b97313651a4a5fc0f2518bd5d4544ab82345ea4a4d447ab27498a2b25444556111555c0518b1312aba1a58559314e10584a74f409294162ca71429e89e3a42641c2ac98a15127a494bb9412ba09293a4f4868f20b098a9a93d21a70ab2cd85d53527a4958b26c26ac08869c245426a4e93d21a3c8bd29ca33646f))
(br 121
(br 157
(k 9 13 0x1512ca16a9e9253340c9564588fe59c2b25e8cd5758b0bd4d4929d2335c332613264c2b84c8571445b0bd1cf4f492a82c58668ebb162b85c8f52648b23c0e65c8b53160d5a123f4aeb422ba3a43245eab2c58a62f9a618a4f44d46693d1a4bb86693d2c42fa4f4518ad0539a628c66abac987e8f50a74f4574c962541384234584aca1234c62c2caa89462ce6994e1252cab49212a231631422c529061513f459492ad23c99a16515d50491125048b169ead20994f4fd34c494504b295d73c1416d492965565970b115d4f49083d452916b3b125a91e21a3d4575250f515d2129283c8c13f5670c496a305590468b56247a8151182c89ab2fe4caca7ea4208922c66cd58792a2518c14f46f344504312519215742baa09fa06258b574a315108d2ca5e9d29a83344e8669976f42f5ad564ad82d2c599156459c1163166447966cd5ab2518cd575251650ac8a164cb2816a51b1628416ad798b59d895743120a1625355745946258b33665d594945943a5893360b51eac4b5e65c61593028d89574a896562d414f4d9)
(k 9 13 0xae9a312565d992a2305590ab9612a2468b14242cac082d49f1f219a65cb309f28462ab26c84355913a5442c50938418113d0794955926cd91a621a5642b24d9b213528226cd93d41ab346399061836048495926ce11bc5449a8a39413d434c6887a8b519aa08668a30cd5a5255640d91a6aca6a1a233469a1a19a312aca4a848bee385d4669a608734c689ea05f59cc8834c7a84ea1ab3b12708624b48b934c5949a9b20a09b24e812a36589504589a670a7a3066246250d02f5cd14a6c8c54d41896150d27a32a674c1a6a70aa226a494ce98909a93d384669460bd4d40e629c5f09b0fe1364f99a929b233a304c485a8c4a829e85aa1a0d92a29e90d1a632e5446999a92ad206c93a336504bd4d413e6c8bd0d92d266a4a0d32441a63445f1365a82d58931ab4a1a8485a83345f28c386634b491e19a2f9a6674ba9896b46885c94e13e28c9b05e97224a668b517cd913d21a16a314b11c50f521ac4a8270abaacb160d903658b346669faae8688e11fa2ea574f551cad8ae98d15d18ac486caea2125759d0d10c596a5d4d34344242f465ccd2ba6c8ae9093452556577))
(br 125
(k 9 14 0x519cd163316565291850b1b2613b2ee518bb9613355d50451caea527e8a386aab2199575412ae0d561428cac8cd4ec1852ba6a8c528c4e8418c5316669362b261aa28682f6618c49aaa88ae96916a2d22c6274b57344cac22d22d4b18ca99a051b1266c831ab1895458b2c66a9fa9e85645655d4a428d7509e8b1977504e11512ba5043166aa7a9d9fa19a17d4ed5d0424d5186caaa213b1fcea83144cb4a18605eb16645a5574911830bd18609118ac5a76ae946e18c5986574668bd694314a8b3a65cbfad2aca4a2a200fecdb2a61a4aac965092ab29daae728424d51c20d517a625090cd31a2d484ab2161504495595dc5f1890c599ac68b090954419ac68e50cd3f54158c2820c9484a0aca7e86043022d460b9e0b535509694c4ab2928a8a2a0e52a26a8b2841ac266a7a9d81413957d0728b5146ac9412a24684783fa7666a4a07f146a8a2a19a394518b50668d51ca28d510cd16a30472ab2c58729325d53d30ce9)
(br 97
(br 116
(k 9 12 0x1cc2a46c855ce51b2458de1633944d4a095a314494a093d1295d4cd0c509a9254ec949413948d12522a648fe568a518a728d31924c872a523842646291a928ac95143458d3d59c4f42d50d28c564a883b10e1bf5649d9161422ea3e93d28c6f0a31764f8ee058d293947f09e9aa2ae58ce518207f5d40fea8b16668f22844246684c8ad1fc8a8c109a95a3345d50d22a2482b486b424f4594acb1615939499244d30aca1627662c3b04ecb18f65d84c93d2e24ec65cc5a52458ae1632e23169da4a4342b2c59754f5670950e513262c731764396a478b89d703849db364a9463122c607f254519ca26a19a92a12ac8b29950509463783f8cd07f5c5250a91461aa6cb12a8b1624222a518a91632b2424b508d1152b22d53d0b5434d9051afa4f41fc5191a5644349a8ad27a5a9ca4c81572b5091ca9a8728d9494316ac92105dab284a1a10955d156842a2584a0a1221a28232a9299aac8b88beb623c6ca9970b88d926a635af09e96a6346cb2ea0865ccd565635d45f)
(k 9 14 0x19a9e8c505c4a54f4909322c615d4f42ba5a8d94d451ab20ad0c8abaaca6a3348aaae1514f43169ea2a8882653d18a09116a28c6ca7a31535066cc4b022d53d455613844ecc59630948ae98d1469ab16ac894aea03155919d595692ea94846aa2066ac656595276a0a221c311eac83166356350470c62ccbad2acb2a0c5ac6a0862c7f09b2d470ca317f1a332e62b3a684629a532a65d8b5a5594a418b4d4bfab23860571e4b31fc0c5b4294aba504146cd9970aead22d58b5641695658b4f45f4ed250ba85d4870caabab3afa848d88d097d31a6555d17d2d2655253369d865d7304790ed18675350be99d6545f53b4959b565573943169e9750beab217534c11e67462b46362bd9cab28518424d1b3a0bb674508c5575594d48a8ae8d54855701b22d58959c3659157459cb48a106c8d50b562d892e2aea7a0b51b2b1a8214632a5a5672e2334baaae2d242411a264b53464d423466a1269812a5c8fe2d262c8d09511e5a9ca0509463353b36559494f5))
(k 9 13 0x1663164f44a95917c1aa5045f0d91753f5631570c58b157417cd9495592e416916aac91a2c4ab8ac9751632b2479aa84815a8895d1594958b2ae1771fd75334e509e96a4942d2c59aa282282e09250fd13516292ac61774344944c9ca09d1b2928be13a1aa9e90d23d592e42b2505632760b5564a8b1615918d1faa0ac65dd7533419aac82b58b10e31aac9574d42a2b19772821352822f9562824d416a5a55962d3b355093a43160a735ac596a929570fd0b55642d25046a91e9d85053b17d6707eaee1fa635635d458c23d9d06559350423d5962c31a5056305f5dd7533413b264564ae8a7312c5a4a5d45d42d2a09892b2c59aa9e8316b4ab256c2ca5dc9a8ba9775055d3f464cb38992ea68d5721cf504eaee58c425a119304caceb18b087e9353a5a31dcc58504a88625414f4fd16726a56414127aae9513f4acb162083f5670fd4f4ac9325389a8312a09faae87e8d5222a88a08449aa13d354a096a1895442bac5979655932fa585413f56318907495d2cec48c59aac3a764789d8cd1d20a74349e816aa094ec488526a5dcfd5744444d4a70a72121953f5411aac9aa2c584d4aeab23a5a117ce1)))))
(br 191
(br 63
(br 117
(k 8 14 0x1632d2a495903caca5f4b49d2a4858cb493931458c9cb2eac8b4a8e1cf6943ec588ad1292725a4c511ebda9a618bd04f5393948a8a68574b4a9a4e5670e51390e55754d564c53845d4908849422ba425bf0b495d4948a9861093d418a2844eab25352514d1773a515045ad2574ba9633f4770ae9213f42eaa6a2a09d534ac975494fb324146628ae93d29a3a48d0991472b2848a6986494790e911a3e4a694209e95929a5191a2844549290d1e4a715d11a4947c8ae92515d425bf08491a5385c8e930c5f3645945ed4d2b23145d430c9d32413d5845ecb4a9a61858d5949479065d25564a38b49ab18a5d54d0a38a7455493eccd)
(br 105
(k 9 14 0xa76cc0f55355d2ca61826a848f519ad599302cce526a3d5ab32630d595dcab829a495ab5a53b15913d24a3347e94e163574a68c30be2ba38461a7a568b496312512558d590951c23cd5d29d8b1f455cbb8ab93d1252ba3d55958c2125892114929d3b07092a42cdf8b48a693d5742d4254f5564a762ca113b1860e12b2c594e868534c3366186ab86690918638455cf558c424b49572ca30d3b23c55c42577084ab2b18ab96330c9d858d091572c66193b23c2b25259729a29adf8be74b76023c538b3574525691cc1c2a692107a8c353470ab2171494a4b2eabb6624210d4849aab22123d461a92bb85a5ab32655c55c9297929c61a76f98454ab9216542e4a68254fd384394c35e4366ab8605575649da4a2ae565091775d43762aedf8e64ece186ccdd8f555cb19c330c03330db303845eab2dfac64ec8f0574a6a2a708619771634ecf529c991651631cf386ae89295d4e5590b4a4a066b1a7a8e15754d62d67)
(k 9 14 0xb194d276668e50cd1351fa33563135062a6aab9694ece10b49570be66817cbb98b57433484ad27083d492aee62c24a53445b56424ab9214ecd93cc4f44c829ca319a7a84555727208a9355357b1bf55c1e45dc9cb12644c0b164a8b373d5d0ac95d4e43147a8cd55d99018aac8ad4d5572728488a8cd0569612d53d58ce10baa922c6ac8252e185a5bf32eb1ab29285d4b1a9259c17d38567146aca722ba4e45643145a58b59dc327608f169234f5276bda9a06fc8f5354918a1352ca4c8ca9814a4a69635d438423c7d8b31442c6be95d2e59119b1c259895172df9a33663462e432e928953ec4d4ae98add81c27d97925462946ac8d98b318a29a2642d2695b32c662b7e29a53446b66df99b2ea0d9ab258cb311e62b7a0b11294257d195574b9276b3aae728bd9610a3ae20e52eaaca9a1494257b276b4818ae1ab29c84ed1526a5d49e84a58d0cd31a8a935023ccd6553d6ec4d419a5a8d949411e5a9691b23953d565630469ca24a534cd14d0cdab258c9d8b9495670e529a2b431422ce5234648458732d4770292c69356fd630e50b5494172728d94d5591bb4ec1592e246a6a848be0bab464eccd0a68b294d22d671290cce523d573a4c3)))
(br 71
(k 9 14 0xae8aeaf6070af66995d136c58ac8ac8cd3841aa3855934d630ac9c20795ecb199a758384a39364ec0e14e484ace1c22167aaba0ab33456490ab2525953d4564c49c2b193b34c1a63453b038484b7ec5aba798534e11632b2534cd3adcf061ac64ec0c31f6ddac6ac89db060d358c534264e530c9d89d8c33d47597618618634d692421a630cf50b4986848698c99693cd3b51c970caac61350df9265a9c2394c31d62ce2ba5d437eb3b16759810b48930d36ad8b18907594ec5ace7a835a7ccddb56b49674ed4d1090dd9867a8eb06aa420e11aad5ad29d827a48565312f984d4e90c69d2ca82eccd0a53a47a8eb595bb58d490fd0c893d6cc61ad20e626c619ea1b35a40d6ad2d98c3334ba921575090376688d33cd210708d372c3f433474a9a4f5b31490669e662b76b4a76a3b0e09a9c2b185949a9d29d8708a4b2e42c3a4708e610926a264e90d53127a8be9353856304355965d3b34c2ec6685d8acb3a29ab385d99a698948cd16532a0994d4cbab2165162288589672b24cac65d85f50914d0c689d1bd59ca6916d9ab2859ca19a2d414e4a8cd34c29a5755909d1ca59c2d4274ae9caac962334bb38422c0cd534d31750ae5a9260cd29aac85f5e31296ed632765d8b88be98d29aaca16749863461750e629a3e4ac88124c17cbb30ccd0534e9454668534ac8e22944250d314e13ad57)
(k 9 14 0x4dabaa396335417751d5d2727093b14d2761ca3a4910a10f23a4d90c5aba5198609d38458c1022f4a728cd93ac51c4d93b0d5947574e10ac9b24ec51cc5aba798564b094d364a389c9632eceb13c13b39479b0618627670cc19361862f9762122ba5a4d10a49751d2849f614d252ae8a687aaba5d5c32f66185a4aeaf62ea5644d98a2125e4ae8535c32f64d9b275a8e4b826c9d94e0f51c24d83d4d10e95a53b51c13d2ce708f52c65d82bab39ea8593b175109276b48708f55754730c27a29a574a33643024ed4d0e1524bb0e91692ba628ae8c53841d25d53d0bd1f2909b2a39d6c384d87a81e4ac9467596315930cd914d26a5744e4a6ace1d6135094abaa698a61ab27083947d8e968d592c6302564b19c26189b0e595930c10d385591d2df9d64ecbb05f529394b882ea6a9d21a12f2a692909d166289caac89494d0a3354688c0959364f542d570a304ec42c5f33a4a98b0ba99a1fac592129c7d0b8935574ac84f0992b22ee55d752549094269829d0918b3d4669e613d3342ba908518538c5334c33d429a424acad25744b89db0e1362b265d3b55cf336424a1729c82eabe98d29a334c355d590a49595a418685aae58509121027bce1891fa3354d0fb51d875a424c6ed9755d3b3a49f)))
(k 7 9 0xc3292504ad8a0aba0cd27aae921364f30a48b0ab690b465ecc195b544186519bb55ce94ec1155ecd53125d4b8816a69ae29aaae195525613a509026d8756c2e29097555c2baa685089b55cc30ae97555cd51870ba9429e9570a14845d4485491752845f02eaa3abac3830cbb55c8f34cf5)))))))))
(vacT 155))))))))))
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
(vacF 103)
(up
(br 114
(br 175
(br 166
(k 9 17 0x1eabe8688c52dc528bb8860ad2bc2d2579021f65b8a52ec2044b86f14a05f2ac5b8758dedf8c58ac97e0a5564fb1672ee87b563f8565690fb12e62d7730e1f65b83146912229489852ab25f85687598a879260eb2d24b852861caf1872956315a5fa3e18709d1025f90e30e4b8bf8c3b0287847da53226a49114a5f8c8a1e352644868bf98543c8fb4234a5a430ec296910f1417959129430ad2b5217f61c928c8a1e3c5816cc684c88a535261c645815f5631bf44c4dc558f13d411e5b8d998b0b72ea7a5ab24c5d85a46885988912a378c599d3025a4b11fdbf0b105dd9d322b4b562ae33a33a645ab5a493495591831370b718b2d29b8fe2ec62d1f6fc19125d0d23ea08bb8b702dcbf58c62d691fc2f6604c690f18b33e634c8ad2bb95724d250634b71ab31a2ed77564fb82c510bd98d55c9c84e5c718b5ddab13960c2c609758d7716e61c5dcc5aae5f847a1e4985b957097165322ab97d5dc30e4e82dcbeb224884b94ab1a3ed18c590f0b70d39bf62cc297e4342dc4b88743c55cc3a3eb18f50bd85f9262ed5744c1a335249ac63d4302628604d4a4ab19871ead5855d130bf98b2dd631671de2dcbb1eadf84b95730e2ee6dc12ebbb4661d631f63d51f5f589)
(br 180
(k 8 13 0x32e62cb18c599d5943142fe62d9d2fa62d971fc674bb059b3ab7a4a5d5590ba977172ac9654e465cb396118b3ac3125850d2ea848b2ac6a08ac85d4ce86fa4a8492e15e0bfa4a5d5a160c08762d9d5bc1972cc2f95e15a5f926bb84946f9bf6445bc4991f62d5752c43c9bafe55cd88c11372ae52bca0b75fccd0b716a1261256fcd58fe2ed8d10f17e589720891a22e5390bd16a16a3345e85a972dc85b8b90b75bcb149559038865cb31725b8c162c3166097558ceb09b95e12e2d4df0cd30e29437c87972d98b59870bf16625c5acb9097294df62caca2610e0d09c52b58b3669b837ec5a6e58c25cb391e32cbf059c892fc4b9be11e2d6cb8bea6e1a2b39e22d465cb39f6d982b53762c59ca514a3f96a2c456b6626e59c5689762cbf0bf37c7109b97624c2ecfb3bc1ec5282ce3f94a24cbf0244b12545a8ad17515a529f60bf0b39971fc8f172d99630930fe2ed8b25cb74253d)
(k 9 15 0x5f4b74f5632961574f44f5630c5b4a4f4baab20b0a7a52c9323e2b24f4b91255bc04eac25d47f55d3d44c27abe97558c4f48684f55729692ab2288126a5a4a469412cda1017ed196a86862d6555c5f417e60cb7b16b285d50d1751d22cc9717e3149305f9ad33ac8ade92ab2a58cf96331a34662d6f4dc02cd912ce4997a68452aea1fa2de2e4b307eb9e52858d8d1fa16259824c5db9e5d4a575c2445845e9262e42eac690d21e3f4970fd1915d49c94ad9acaa085bd651faa4aee37e2fa18d2d4f51faa480bf434baade84a8205fa6e16a5ba1256461c12e2948f1592cc5f4baa1a9bac69e8b78af21e16347c4982fa2956f2bc77aee3b860d770fd21e4995921c424d18d1ab217e65c93092aeec188498118b16ac38fd47c9752d8502345ea965056505297e05d96e5a816ec2ade5f91e0952dc4385bade7da7a1652fc2ca9c8c29750753525f56552c61d4125c1af594b0a962aea48b2a8243a3e17752c23d41017272cb710ec5ade5d416e6097558d3d43ceb)))
(br 126
(br 135
(k 9 14 0x34230e5ec2d4d2b46ba837c59b660976cd7714e55d4b18731208d6e465d755ad491ab08114ac885dc9306457361c5ec5ec2045eb22b9b4653aaea68c39a30ba94ea582ea56a6217724cb30599316446bcc3b165b81e4a5052aceb48c386cd6705e93ad3aea9894ea086142ac6f0c29625f90e0c897f60c3987f2cc1fc4997e5b868c645bd1b42f8989951ec54891644c297f30e498a50b9b4e55c6a469cc6b2ab384a857899434d19852957d08d07911a40817ca91823782454113229668c988f252b4208f61cb729d4d58c5ac3425ac795d4197316568bb98b2a5a12d6b4855c369621a329c5985888131456b822ce55cb5b2ebe829a504d09b914d316be94eb18302dc8a6977342be8de14d5f48108f1753425394ab3832ecab526e4cc9a105291ac083794b0bf5dc6554d5f55769c3725f410e10edcb0a5cd7758c2ee29ca55ac183102d096b6e465cb7a822ee61429cc1a9abeace1735dc2fa53897166cb829cb78de0df65c17c53b664084b8a7295675a47305d5772cca68bb99714d2ee3785dd631772fa65d5724c0cbaeaca97d29aab96e588ca855c6f963655752fa53481163195282b382fd572ce08f55cb70790792d2ca8d098b2445594e1894ac8862d6f16f2d612ea58b165c294568c516f17331665d7d1bd6ccb35dc6554d59545)
(k 9 14 0x14ab596518b3225cd3906c4a91626345e823e5b97d30e54b023225cd951732ce29c254b7295635342c660d1f2d61733165b82dcb3494b7aee02c45c8a56f42e59147d950d08de2e4314b76c45f42a4b712e92acea28cb9471de0b297d58c2ca64563435872d22d29294e1570f561d652d22626f96a2ae594b4893177075594b485d4b2aae30e645632d249b6608714ec3ac6a69752ee5a45a52568462cbb84e4c098b61c61ca758c2d2322aba4aa2afa5fa960bf98317504396e86a62a3ad259cb28b5a9214726224abbad232e18718a4bb16b2a960a6b721322e4166bd892b7abb9850205ab2f6629855357d1770a90b796e4c9662045294d6456702cc704c895a2e42ccc55f57729ab2816e3a98a16714e5dca3a3e2dca507b1672fa21c6d0a70af12e8f94a0971c4c52045aca38498970af21de71472ce10ede8a38d62969296f6ec21cb796654859ca3862c972048714a2ccb95a5453ec1522942bd952e652d690af0295ab2deb38932fc058977644b38de24cbf21c2c44c8bf29d6305f4d0b160975dc2a465cca962b4acea285f8a716e16617e5b9d60bf59d6958d2516b2de59458cb512e0b2a96c58b5a6217d6456329c5aca2816e5985b9874c591017d8330e5bc3f96e29d8b58cbf46d41))
(br 119
(k 8 15 0x61d6152cb99771312eeb2851cbbafa2dc5dd4d19716e5dd65514132ac8ac8ab5d4061c8f3c4ba94a2c45e8ad2fa7da8e565690b49592fa78aae9e814e1e215a38a8e2ddbb0b117228e224ad21c51cdf5a40b15a59d2eaac878aaea2829d4b1771874f462d41017ace946358c514ea597e16b2ee18a46a8a0db9875f4a352cfb59509029abb9975cc2f660cb9a9a0a35cd594dd690bb8a714d0bd29c29d7713714e33abbb4240811a2ad37162cb86b17729d7d5a405ead25ecab65c65ca68ab17e53ab2a58b082d2c597665d590932fc2eeb497d1822e631a5f577534f155d25)
(br 98
(br 166
(br 196
(k 8 13 0x1d658cbb8bb8972ce29d690971315cc5a56743c7d843cb9ac637eab8b49632ea61c87ace788494b3ad20975a4c39573c47d8b380ce23cb174d5743c930d19a961cbb96902c922d2ac62e6aba1e3ecb704ba1e2ac55c878489255a4510489815a41e5694c3ac659cb4a1e2c661cab93152c8d1633462c6a59e2d0887862d1f52c59c6fcb98dfa1eaba2604886dd61604b3ad25f862d813c42cede8c2967346605e50baba66fcc0b5287ac60a73c4f55f42ae5a4579e23ed47)
(br 210
(k 8 13 0x17e29d7d0bf21e5b9470c39771692ca578b73ec58455c9bad255d7d1bc408b72fc2eea595743ceb02f6379774dc5fd475a42e632a6fd7d1bc62c9328eaba260b99e2040aeab9a1eaba622d252c68c92aee1572d2ca8b495749429c5bb46b985ccc29773c451cfb0a752d7b56436e5fcb70b2b16ab8b9aee1775a475a961252fc494a73c4102478990cb0caafe262b9b4e4b8d0aae2c26145fcc286f1a40ec3991a0c1afe7589720408f1fc8d264b743d63)
(k 9 13 0x538b2ad217d1b4ab9694e4b39732eeb49872966050d19f1d6302595570b72ca14e11e2dd594342b461cc59be2ddbd5a460c59cb495937c6047a95929c5ba72468b38732e631686b425fcc597759c316deaaece859cb9b7e62cabb2ab48ab8abab25dcab9653ad811a72ae5dd451732eeb4a965f8ba9870ceaee30eb9ad21871b4346399872ee5b89758c19d5a52559c2fa5d45cd8130e53868d8732a6049355d0f0b0a965d42dd690b9977604ba853820448a1a5bad2ac8605732fe1b12eeb9aca19d5dca3ad212e1e55f5bd2725a4b297559d453ec12e59cb49260771b44b8e62e61392eab392e494af0478da25cab823c6712e49a1e2e62fa30ec297358c61cc2ace564654b398b0acae65fcc59771672eedeb3ab4868d572ce34287aea539e20d0a4aa582dd8143c55c6fc2ae5dd814954b05ddab34617e5d5a7564fb17719530ab18b1957604baa1ebe8be8b704097d44d5728e04bb46245590a712692a960b3a3614728d4b56407956525514fb0b712e32aab8539372ee2dcabb02079524c2aea87b7228e1d62fa6844b8c58ce9673164bb2a89a6e1a130e538434972046f18b5dc564b12c25b9f62c65dc6846d17f6fd0f18b024cac91a2f58b25c6fcbb9871b41b437abf9952e6df8654c3b560fedfb1628861dbf0cea8a5646d3163597eb484b825d670815cc2ced0a6e538654dfaae5f825d672ae2626142aed986d0f6be8b3ad253a360d9b3a6544b9a15a419d29c4b8af59cb99635f5250a717d0a755c9702194e56868c972622ae61d6323d0f3c57b)))
(br 162
(k 8 13 0x3162e662d77056b5a32a5a99d05995a495bd59c37c5784b884aee2e6604b2aae5fa9601e4a7234be8e214e2fc4bac6788bb85698b5a44e8b59652d213aba85a49112e27446b7a2fa5c9667d84982745d4b4966b3849aae338758ab9665b85944e9696741b44e86f85134638824d572657d25c2ce55cb302c4cd5d456a6253a1e0c591a849771250d68ca9625686745b96646a12b38be93104bac6b49e204eafa5a49716903e89d11a5b8a7038a12b38972ee288568b75bcbf5f4b33ec2b46157d0be977564b4a4aa5af613a2b22044e92529c2d268d7d1252bc25cdf2d412e52c7104b8e2539e217d25c12a28c4b8fa2b56915915a15e29c4b84a8fa2357d2cc1a95f567274fb04bace302ab8b4902059ae6b28ba97355cb70b488159cabb422ae27437c4e95725c59cab96f2e659afa1696f56b43d97)
(k 9 16 0x19718b25c604b55a43acc29750ab8b52cc55c2fa5aac6758cb8c585f88d14ed9829d7365c7316ab4a4a2ee614ba8489770b99772cc5fcc594e928bb92565d694355906142cd3704b9022e4bbad286ab29c8ab8eb0bb91a2045dc9302f628c6591ad0aeecead217b16ac085dc4dc4dca71becb8cb5a59d05ead20eb2eed6b0216962cb985a4bb92226581675a55641972d4b489956585029c4bb065dcd090217b584495692ae49814e558bf3342ee1264b96a32e102d6ad286832ecea4a5eab2ba8cf85ecaba121b32f684b0a12675ac234a65cd18538bf12525d7701dd97494df869d9d2fceb5642de65d372c6156538df159614cb9752fe674aca6e1972bc53aee5988497725c30665cbb8972bc424bb9592fc65cc18b19595fc65c8f4dc6f95714e197356478df25d8b7040cfade65d9d424b08cbb16bda4ab4afaa58132d298117f2e64c4c2aeaac87d82442cc752dcac8378ca8972ea092cea1256417525cb75dd375a417d42498ad20df5d55952d0d51c3342ea4b8eb5f5490d299555c5f4fb0cb99d5f4b185857d16e758b490d5653703347596e5f42cc759315d50f5245a47587584b8a70b32fc87926d986e4d4989424bb86a577302598b1829cab865c7125d8b42569055c8f1465f93708f1811329ba1e21e2c68f92e75afa19725c2ea264cea12bb85f4bf3ac1b737ec59772de65d9d06fb2e6ad755a55952d65)))
(br 91
(br 135
(k 9 15 0xd7ac262d631a11635d54d28a0cd0c6b72989590bf5dd4927a55c2625dcc59665a4bb8df5156518d0b35dc33a4358b0fb4f4b156411a274b355d9715928207d33abe8584bf335651572c65642cc6f1325853d0aca7a1662ee3ad61262a0949275a50b313d2c64c54113d3025dd496256f05f8b3534acb8eb1868d7355cb597715918b1329e8758bbac6a08be898acaa4ade047aaedf97717713155cac86dc9bacaa4adebd855d4d2926acbb8b1898a9255d6f6242fa2ee2ea598df5954516b2ee04c48d2eeb796626247acaa482ccb11325dc11a25d691d62d2589774941d64c4b48478b32d258b2a5dc5a4d2ad6baab2cb8fe1594c46082f6695775d45d44c9660994f42654d23d6304687916a478684bab0e5ac598972f65f8644b2b661752cc3891ecbaae4989e94101cd872ae59a9a316316bd862cbaad2cbab20b289d2ea685572b29e81e5870d29955cc644ce9a35ed571572febaa9a063573346bdaae1a50388ad235975bd655253105d59555cc29650b7966b4813acaaae59531514a7)
(br 125
(k 8 12 0x488468fe3ac0b565d37564684bb8eb51c08d5bcaca922c234aac9314f41a31a3694c89675ed595351b17b19700a22347f2cda12cebdab23ad390869371672d6316b7a7aac82c4528b5424ac8849612ee14a2e456897684ac85c8c11521722a45a8eabaa1aa386445d462d672eebdab2a6ad2056b7a2d5751690b316ade82b56930a9c8634b314a2759159c2cd5916916f4c41f4568bb92e2e6988eb21c2de212c58fe25cb35942fab389897d12eb28294ad27ab484b87917d2d29e8264672b424a2b47f12e469661771412fac597508d6347f12e59ace4e837ec5ace4954d5ed45)
(k 9 14 0x10d56455d3d0dfab2b39771fc49847c7f14ed2989534a2814eaba7a04a96692a8a12a0868be3f8a723452a9ad084355901bf565672eec58fe29c2e68f9251631575cc47d8b1fc53b4aa688204c4ad19ab18b35146c4caa9a06c59132ab1a9ac4858cc597f2e65654d695750bb2d258cab8c596314a3f94705bd59195342aba4a4348d15929213a535572fc56409d182b78bb564b09694948696a046a12b482ecb7afa595570495775a4aba9a5257b0494b29755a5730b318b16ab4ade0528ad1722d50943547292059a12be82d4478a7495592caabb2e9b81d692ad221a8480fe5bcb32d29296558c14565d7305dcc2afa1775f4a68bb5ed4559cb08848c4a1a58411ab3a8a1675154d5a435eb08eb092b064885ddaf1fc5844987f1b72ce2c4b0afab482ed7d5dc05db22db98b6bd4d4957b17d0dbad2275251735358958c97058ceb30a478989d212e58c29498ae61452c64b9322d2634988b993a2e69eaea524cb0b1aea28a5942ca57949235312b4b503ad615bcb58c58b08e91a35d53d29a11e2cd2558c4242cd63163534a4b1234a4244247f1775bc29ab18535672ee2c649b561692ee534a516529ae7ace5dd3129cb7b1616715aa28334849663ad611452c6a6b422622ce2c6988b329a498c59671fc29459cc3a6253aea5257b2fd41)))
(br 84
(br 196
(k 8 13 0x2f54b28206892e32c56a822964f4a49f62c651ca4858c6b262a69e25785994716a0b3ad2535630cb1722b531504df0b19674c42ae58d4d182044dc325c1ea40ae661d4d59c2ae59c2eaab967684a3a9a989e228e52cb29312927d94e163504a5817c48ac63ac2eaa59671e298a9a27a1412b44aa9a2c655d31534868ea0b4b0224498a9a4689e8758a596728298a9a40b422ee11a598ab98108f90d32c3892e2ae59ac62ae157534a33ad7d1632ae524525315ac30e2f8a6ace1fc0e2be96747c5f4b38df1960b3a829e97d1c47707f16737c524a69463394a5f831659d7d58c2eeb48b1aca29c98a961312354910d0a74c452855cc394e2cc930b31e517730e29d0d2ce3c5635f417355cb3a262ce988234a70b321c204528a72fd636854d157059aae5bd13068d8b55d314f50f)
(k 9 15 0x165175132b3a8a0be9d611a43585594b4a961455a44c4bb967595410f10ad1669b815ab39e208121cfb514a48758196bea4ab4a96578a294b0930a510224d65071132b38be859926ab92e8782ccab14725c2d2ab9474dc2d65f55702cc56b16265672aea2a1e17d5d428ea2ad20b921a528815954b37c55ca290f1653ec52c55ca59e23ec52ca2a1e498a288783e90f13d3ec468975156904ea8a52d3120428ab38a284b89b91a86ad255d4729c316b190d14d2c69296929ad0949113534beb42408b328e12521a4094725d370ab98753425c608358815358b0a2ad22824b8c10e192e4dcc3a9ab3851d3d2922e625d450c390230e5cda128ea694b4c4f10c8a4a5a41c4970712cc2cd090594711823aa627d89281dccb12ea0814e1b94725c29a52ca3a1a0b4afaa094d4948d4dc514758a29312b4608a2a4a7d82ee2956729aa294b0a6aceb18b3835a8a29a89ad27895e2ce2cc09e94d685831ad371a11e21a758ccb8fe24c970cf8d199555d4d2925ac18b5a5410d3a1a55c684c8acea6ac62ca5241732cea691a24c40b425ad3129d0f0ab8fe29c2fa9eade1a10975f54b2921574f47118b2ce4353706b2ce21a55c989670d6d08c590d5f54d28c1024b852a9a169296ce8bb94b2d655c53aea535311452ae2aea6ace658234b3089166b58a083f96617c29a44931166468bd1bc1ac988a28a28cd534595311451a353577224812b4bf0972ce2fa2ce5fa6e145504ab8d0a6eb781452fd69081505670bf21eab85a4a68b31692c240b422c64257d2de9b8d628a09894d205675042c65356729229aaba1e4dc7f098a824dd4737d7b))
(br 135
(k 7 10 0xaf12e335252c2132cb86712e3425a4a74955952c3ac2ee29d7d0caafab4ac6062d675a412ebeac2b1a1aa09490b79d60ced289716f4dceb0df5654b056ac6a085dd59262a4aca09760c69cc395929c2b2c6853b6232a33abe9595a5d906ada725c9b8d38614af132c395929da5059b4edf8b38d1931302ce83345291e25c4c4a72b2e981954c4a75cdbf55d4d)
(k 9 16 0xac9d27d8a69410c18e62123d459adea582cab7a96514a69f61562e62ad41038a8a7dace61c770a294b125565970a68b33a4931764b8598b4959434a6a8e0b4b0630686ac65942cc495692caa582ee59db333e6f5830ad2ed4d2920112caad256a1aa3a6e09d5642750908149452ca494d09c82cd7729a4c8a32c452ab20a695e4485694aa29f62920d8b86b382b48114ab98b38fe25dc31772ce558b19770a314a98b0e2b27da36a6855d4d2d225c4c4b4ae60715a5095142ae5a4b1a9a2ee5a434459da153545494f101832fa92a12b49612caa587a8079092ca95ad085a5952fa408d194a89a9a524435474dc58c4c4c2aca316a685a5454242ca52856ad216912e2c57d29a5956318b342275314342d26342e6bea9ab18b48684d9acea6a8a92a8253859c425692ae388bb86ec59ad2b39632ae568b48c29772ae2b57d1672d2cea722ee262a49690b08ad254c2a8255c1c447a964dd650b28bb8a713aaca964dc5840ad5dd7d2ca15ab4ac64c54143418136e322bbad214e0b35f4d6adeaca960d295e2d236ac6a08ab8b305a48912eb395e2d255c4b8be94636a8a9284dcab8fe25c53866b162ce4dc28a5694e5789b95730e2aedf8cd2ce528a08af29659cc395724c58c9b9672ae2ce5a455cb099d60460451b7a302514de9a378c6d1691ab5dcdf8a2ace61caf29237e58cab91321ac5afa1875a421ac3812286afa335a758c2d25cd0d125282a293159cabb420a359c539771a30abb226852552c10d6fc92ace5dd695654d2fc18b18b32aaca9a0da62cb78ce8ad4254559c1acb78c2a8ea5817ea68b79662945a50959c2cc3f92e28aa3a821836cc29a58d0d24ad08a68a50a52d2534bf14d2c62c655cb0a1259afa169425474dcdf))))))))
(br 111
(br 98
(k 9 15 0xb198755c204654d698b61c32a37866b824942845ec654ceb0e58dbf5b462ccaab2b381522dcac9c12ca8fb16aba9a08fac6c28b196f2043165c4285096845f44257b2b26cd9d1b365567514175565690c3b0aa48869491670b68eec389d1676ac13a5b92113a4e4baab258dab2ae3f85b96760d4d2fd5f1651315f406f62cd385151b21a0e440b2ebe92e025d8b5f492aea262c3aae2d21755650d1975154702fa5d5d54347eb16212495830be9fa534518b29630b1b0a4c50d1315347761c5345358b0bab425a4beade28a534770d98fd29a61d8b25d572fc6147594d0fd21a0beb4eb196907eafa2759760c14cb498729a8f92e0b4a4a2faa2a1218b32e5a4d0a3e262b794d5d5571692b24342d2a2af25345ecc396f615472854b0cd2fa11a274beb0a1391fc1755ed3960d4d16517d19a1635f4a90d2ac640ad21d6171424b1ad2ab865c2d4cbade7585f46d1972e25a8c596f18b2e2cb99ab4ab25352505297560c60cb79971422fcba8975f46142f210228452b4ac1ad2b18296cbb0a10962cb786697529616ab7b2eb4ab20b3654ba8972b2a38bd8c1ad25654d4353700974356958d370baade65cb196d1faab8c28aba62a4865d571832d65b8c192e2ce1975f4ca97155c9d16f0672d22d65a4b70b116552cab92ecbaea35e2cc17ec192e55c5bac6a28b385b9370989632d2b38b76ac7f1630b19452d2368b31452d258c9759c5b85d57b4dd835350f)
(br 122
(k 8 13 0x2ccc3afa0b315abea36c284e94d11a19725c65d310fd5357d0bdab2a38a399a14a51cb918b14d5ec17565d5928e448a282be4eab2c287e9592f69887e9852f6a696208d6b42758d2fa2b251d852e4a106b32eb2902294ac8b2862d653f51f28e31658ca28be9251425295928ec28b19594c4b552c2ac468970469420ad205310a593ac2a123f42ce5b4970a58af92e7582954b615090b19d6615392e426c4693129a1635aca394b2be53459c7593129a40942668b798728e2dcaf82f65b5675149cb0a4c4b55042b24d8a11632cec19471750be2b4a3858cb793659c5906d16a5094a1652ae57c2b235972468b51972c62b2b7947284eb0cd53537)
(br 102
(k 9 14 0x17b59c1fd570b6b0e0a55b49092559c62d5753447c1835b51f59d45052a1a55c5bd872ceb48eb4f42aed19215342da434d78c3b160ad44cb695965cb3ad25aabe14d5d458c584a3ad25a84f4b394d5d492831c26cb72ceb496aaf85348103a8a530e4d98e142294658b359c19626d69166a39560b69523f56f29a47c5a44094d21c47c848b088fada57c812d621252ace1b7136b196718b2c63f85b475ac24c484ade2de5ad1f2dcbf5042ce14ab3ad25d4b18b753457cb396d2ea16eb1a8219959cb18b75158307e96d16d59c26cc703cad22c69896ea09570b710e2842ca5b97d2b29885b959159494182ac95f295694f41fab38b70b71313f5755156f0ac824a408a55a54128a2be5ed4d59c0f29896929a29a5a5752c6ab832e4e8cb8f25981656f2d60594c459aae5f96e3fa1e1252845a8284eb2624089894d13129a408b790d2ea534a514d21d8703f85a56f0fe47c9b2ac5a4b509294d5e4a131c169565251fa1456645a9752123f8514a116a30e5d4fd47d5705a4ac8b496a28575434a68bca8aa3a963060732cc509d61652dcac9470a91423045694a15a584b55a4142528c38c10b295a5d44dabe2a42fc5a96eb4a1a14a30657c55ca594a18b55cb705bb06b18166c59632ea3f9672deacad20b75bc14aa58c596f5647f3ad25057cbdad2c194753537)
(k 9 13 0x1952fd6921e21e1660d9b0abaad20c28fe52ac63ad5f4f459c6544697d1715d460c4e8d996b5d5670b718e1b359cabb222fa685a758d0f514a38c29631872ea758d398732e2d5310b79975d4b1825ceb62c0baac6be96a5153120425c16a3bade0b51dc5949716212e4ea3e157514989631fca505aad25154752c1852be5aa4a052c29ad2abe488a087f1b4a54e4564b196a8680a55953d29ab185a94526205aafa63ac6a58534928b558c98945504fd3a414a2856916e0a12945ba6e35e614b69311572be528c597b2beac84c49b2dd0f02959f32eb48b89851692945bac630aac8c18ab81ad7b0b757d633065bc6f16e19626ca55b40dab4ab29ea1e14a13a2dc614a558c2be2945badeab94d05a89d65c57d6f5653709d2d209b1b45a4469632b46149d5f41f45094d29465c5a8c293aaca96928634b0ad242417d2d49b8d62fab7ac60a511ac18b70a54dd4d28e0ab14251c5a5315ec18e5bd6357d4b434c1))))
(br 116
(k 9 13 0x1e20af3c54d3143c53d02b25aa96c0862a8a28a081534c53c5250b184e5635dcb504f4b557cc14341e259457d252f457c908a5982868262b19455f4a3814d6156325458ca6a8a494a10a28b192a568bd14525c20e5354528541056a8a494f13f45644949ea82434a589eb120839594f486a6e5b8c28505634940932b2bb98558d0d57c52cab89e94b05c4bc97341c7d505630b1a8252d313f4b531c2fabb824d8712558c61c92aaea6841c92ac69e8bb8664b8a0e9e96a0c72cc5282e6bb8c7635250595632ee7ea360bb9672045786d2fc55a8aa08d289b29462a9250448458c2fd213154d0bea0e5653d057826d072fd7d17708b13e0af22c4f98a3bd075cd4505dd41173535631670815cd45494f10332aca4a1d62be83a7ab1805bb16315652b27594d495574dc2ca2955f302147356c3a4205dcaf2ac5a8bf31477a8a0a5604514b2aae51c284ef052ac6594a6861d1f2de30e49aae1875bc49aee5f8a296516a639fa2b25940fd2fc63acabba1a1ab534d0855cafaf22aea682bc8d5949307f18a0fe5bcbf0af2be594b78ee18116ab2a6e55ca5048af211614a468b5142bb95e0d595ebb97e31d8118b1775ed995652552ccd)
(br 117
(br 104
(k 9 15 0x23c3f97e0bdabe234a53c42bc4e819ccd2729b854828c3f99ab4857c8d0cd2eeb4a4206d5f42ea6746d565392fc13957c57cbd9775a461c30ebeb16b1a0e7898a1572fc8782bd7d29a2f658c4792e146a5811aa389713a518af3ec2de25cbe8cd62cb696f5a50705b56f5f57714b55cbf02c6beade8385a59707f58cb692e12eaba1e62a8a0519f67789717e2be5d4b68468bf3350f4f42be5ed3902b247a124857d12119ab294d05656328e8388f25d370a52b25187f12e2bcbf8a39165e8cd0674baa96ac8af9575257d1571522bd450bdab25d53d15918b58d4d3c4f50ab9e20234a35bd572fc0ef235371632ae33455c9d14a78828c8d15229428a52cab93a35a1ec583c4a519a26e5f89ba0e16952c2e2ab8a58498bb55c8d4dcef0b19572fc2d25148d43d6d23c097504a904389743c264b797e469660bb97eb49571632ae09769cbb847aae5a50f16f2ae5fa8a19717e4b8478bf12eaba962d2066af6b49592caa58468be91e25c5faae5353731525)
(k 9 14 0x212be95914a16f2be8391a1755f4a916e51c166af96f15f17e4383f92e2deab9472f53d054afa21e14aa594d3040fe878152baac6a085bd5712ea597a92813a5b87f2e427c3f89707d11e589e22c655ca585b9075bca396a7a81475f4af04b93a53425d252854b14b2fa12e23545083abe51cab94b5342c6a294d2ae929e212e0972aebe855cb68f24685b563275450bb92e2dc58c57cb72ee3f9575350f31414d58ca39573c43f48394a5d465823d073154d0be97558caca7a18b0812ea295634f4b5282af8c389d14d284284c7058c3c91e7e87e93e0ef1ea315750519a75d4fd0af97561c32c4faf213ec5a9a50a3e1995a40eebb9592ae508b789331d2552c332b28b7947057d6f58d3d17b28ea6a0e2b231c5645a4c0975564b2b2ea5816519ca362c5c4468a124d573bc58c55cc514a15958c2de2ed8b55c8d2dd254dc29ab182c2b4a7a2eaa2ade17b2ee62d4d28a5bd21067062af2a584dd632963f95716d13729455c585412dc52c2dd375656f49455c5b57514b1575b423c52abea681a4a113e28c23ca53f51f2fc5c4bf16a50458855cbf204292504892be3c96e1a12b208d5ecb691e5f823413e4987f2dc9508f2d4b358434a5948f10e2a45d43396e608cc8ab9592742ae5b4b71570b765cb698abaa8a0bf55c0a56648f4dc838504a291ab68438932a423ca5847a8a628ba8cbaca5645d4c59594f41755bcb1ac2a08b1862d991955d4b1aaea296e9282be4789f41c4385f96e15723c4385255726e62847861d632f65b8504ba96ec19664982c24798a5d817532c59abe5b9371fd4d43ccd))
(br 119
(k 9 13 0xa52ca5d42957d5a41465a5750469954e49d067c9d22cba9e206d4e411661ca313a908a95b42dc0e2849752f2b489d054aea27478a9a0ce2b2534f141d453142fa909572725341468489d17d272515070a5952a69560a4afa17a535390a3515073c4f505f5691692c2a5a122d22ee304425692ea3f8c14dc2ee4e96929c63a965582faa593d5a4a686748d2ae535453c414d5149d052c67514b494a2961e2a698a5fa4a047982b48f529a2ca2eeac862d590ceab2cc8ac94b42569024d095a460aae92853492ad21594c4895d42aeba9fa2aec0979564b48c5a42a68bc8a6ab23325d463ad2a2860d6929a15718ebc94d29421c664c58a52ea53ab292a96187534052aeea594d0ddb2e5d5595a45a45a4bb55d254dca10aca9a0c11775d54d1094f492ad21875341474c4f54240934dd6929a92aae020468ab2294b5a0ebaa8a0bbaea7a94d28a1092eeb494d2ea29a57c2ea285775a4a54954b3c42ae92851450a4a5282ae929420a752d7960cc69994dd2527a514a55a417728d4b37a14b2fa57c9d0b4adac3a425d54d14d16929d070a2ad652d312fccd)
(k 9 16 0x4794a09090723ca557c5a4ba83397e12e57c20e28d6717559c6695e46d7b5a42f65d5674e428c32a2957529d5744c16929ca52fe3125d56717f2ce2fe14e41d7b5a4bab4214e2fcc485f8af62c1b5075f56305f49d19aba8bb9672fede823c971772bc32abe8ca8a35d45cda52d2538579752f283af606ada35f4dfb16654b38c597f2fa5dd9d4e55931408d535632ea07119d2f29c94a11a5d45697b0bb94a25d395a429c2944b95ea682b4a6ad215a5bccbafa2e62de59c849750a514e2b5635f5a716317d32eb3a7208112ebc8a6ab25c42ac5f88f16f1522bc6f12eb48518af12e5d45cd635f57b41cc55142ced684b97a2be66852949282be8be8cd5140feba9450da23616746d572c6c4815228cb3b0e8daf615f27252c7f146514af18ea68a49412c618a2a5751750da31c0da6295f4e54d01463eafa2357b0ba9595341f44694d08d12ebdafa62a8a839ea0cd534424b1abe2a42c626c548af18ebd9ea5153d05d4ad0a533a668be99158d4b02fa83b162fa09711abe9ad5ed6758d4102355f0cd58d694f42d2644beaee37a69459c5f8a564459c5fc29d7b315690294a96f4d28c55f5635342ce498ad14a15a14a1912d23595a548cd05294e17312e53ac646af616325c5694d0b8ac65dca6b4e1751c45ccb88838975a5630838975a54d5ecc551525)))))))))))))))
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
(vacF 91)
(brp 106
(up
(br 120
(br 119
(br 103
(k 9 14 0xb1957514a882444aaae316584bc99753c58cab8fb0ab32ea78d2b48b08abaa24c82d5692c212e2fc5345aad26842ac5fafab185357713d0a1544a698eaf84b8bd13e13f5a4b89772d41512845aabe2fcc355c9301eec697d2c650a9e494a78d11862655f14f5c4132bc9695f5511292a21850fa25479171365790a79620ab53cc70558fa34a5e54f5dd695142d25c58d16954429edd8831a2bc8949690d15e5b31572c60b155c558c308931d696854d29428653c990b53645d461868c5a8fb5cd9955ca282e6abb32b085c5832fa58c2647d8c357d514d42ea306a8ac2051ae6618b09792e63ed7755c2acca8544ab53c2ac5a8559627d822c61ae6bcad2a3863973050ca3afa5cd930ab12620c284a55dc17e20c55aee5d53f031d4d57c5f97330c22c1326388b2ac31c439732ae5dca30911165a9a2d1825ca38872c45f97718eb197528e51434acd95f19b2ae62c834fcb51632ea534a38c596354467c5a8d2b469f9323762e655da130c5148d9572ea132a88a50b198e55822da50fa5a9a2bc851d6902454730c5f865ca12d54518b186a882d49309116a61aae7d8d297b068aea908bc97b17b64d510d98c35f5571a930a177294cb9f60c715652875c831862ad9762d6953d59)
(br 159
(k 7 11 0x32eaf9475a41775e4c5b2e11e7b947564b50f70870be25c9317951cbd03a6bbaae25c2d4bc94d2b2bb9512aed194217957cbb89eaae2c92605a4b8a4abb8b495161ca11775e5832fc56455cbc8ab0cd9a35e5590910ab2c64788b1452a243ad67b8b187bad65dd8317705aad25648751ccb)
(k 9 14 0x515711995842c6af855d8f1715ad510a8ad632a2ac6185c4c71862fcbbad6b1a8a0c3b2a65da10bf18665c614c332e614876543dccbae2c78ab1970c29567bad6a78518b10b51862c430cb098529e6390e0c711661a521ad30add87b95118e4383e8c316a31da52ad475a417958465d5953c2c649a862ea1967b8928d158d4509297958ccb8c596361cbf15631c5eaa20b18fa31e47a4a3ed3d18f2b20a132d970bc9567ba9eb484c8fb0c3abe564564fb4f42c655d251f6a28638bf0ac8636accb9832842b2559f628a356ac9695e54f614971590895dc225690aba8a04ba8ac18ab95124ca10ac951306a795f15161c4a5571acbf0a7ae25644c9292a2252264448b194f26c870b8a4a2a216928ab891256487068ab255cafa52050aee64d590b8b0e25d512649305654358c1f40fa7b9472f2a7ad229e5a45ac5e54f3dc17d1e5792d2565635142c6494a78ee33a50cbc8ae24a184688d617153c929795a5512acc7051d572c6ac863957112a2855c2ac1ac7d31ca3912b4986528618618ab21c14a5455f1a115f5656331c18631d690c318e528a797306f09b2fc53c8761d8f1631630d953d871792c663b42c18a785189b15626414ad09792b2a798e13253c4095903188f2045cd595e4cb3dc1162f2af8448c3a5230e5d4b49461875e4b89592755730c0fb2c25e44bb66c3812eb4b0eb18bc98b1692e24486198b27d572fc2b24c8b10484a12646892e2d230e618d12245445e4a8b0e18757cc31632d25c5251592f26894a6392614f2f42f2ab9511a21695d4c3a9e638c39691691695ecc39572a2bc9961575e4644bf8baae6ac82acc75a4c351d4d)))
(br 126
(k 8 14 0x1450bca8a2e2a892e2a21732bea69a25a429abc814ac3947535292a229a2945345912eb494261834a654b54fc6181265ac9914ac98dc8692e2b48498d10bcaea356645952653f54453c5e494b0a30ca516b4fc294378c35a56701e5792525293f55c26468834449af25a4971b2bba8a29e3042ae544528c1265714d41f630c68ace1766155706cd672ec53c30d6760d8f035859d853ed291320992157929413e5a44a4bc8eed998b2d2c8abe58c3457716931a6545c468af26155724d4d2fc32a59cc2a8e06192610eba97d2642d65f49904493217d21d4f295930c104ab2a57cb897d53c61ad2a88b18d90b193253c60aa29a8b4830d670c8b0a5a5752a24b8b585e44496921d4f0b8894b0a5098652a8a30e2d20a11366194a17b112c385a45297912e5089b30c68926d983041f440879294c36842ce30e32a204d0986b494234547534c7)
(br 154
(k 9 14 0x2bc1ee4b8c719ed7821cf7614614b997532eab87b9750c71eed5a960bb5dc678bbaea0c715e6ea8ab085c4c1a9e2d65c467b2630e1962fd4f15e0b61862bc8728c10e4d98e6eaa22ae0cf18731d430c396aa783eccea4a6a46759355c22d4b5c418e2fd710528aa2e2d29ba19d5c59315f30614ab899ea8819e6584d98ea194f1cb19e2fad782ed1f5cd5717752c30c5f8bb0b9976bb8be494c2aaeb082ded294631c186518c711f14f31c6196b304b895f2c64b8c714667b5e17e09b6944298e55d93544996642be5ad7518515729658c25cab91e678514bbac65bcaf94b1852e60632946099e33a11d8d2deab97e2c628a55c2965fcbf18e52b0a2ae52c5d9433049b5c40ab61cc70674c72ae3597e09726455cbf33d5142431c17530d5f33c0cb17e2d5871a90bf2854f5dc16ad18618a553ccf5c4d90ab9f653c32c55c559f6284a7aee1732be5d84d858cbaa3e5bcbf284674b9a125aca78ab9f65f853c9b31d93057c9b2ec2644d98e2123327d8508fb6342851f2fd852942fc55cc30265912e65195f0c71eebfad62a217e30d4b53c2a255c55ca89ee5d9f66e81462d69eaae5f8c319309b15630c52caf8d6a78545912beb598e608a59731ee2e6bb85dca1326ab861452da155cc31910ab0c750c1567b84188f31c43b16a585d58b55d4f15f1a5030c8765cbbae6a282857711630c65cbb90ea582ea5dda520c318bd8b52ee4985a97b30d573ec2c4bb8af95723c5dca896f17330a64d572fd0933d59)
(br 161
(k 9 14 0xb185f5635dc5fc2acc38975342a28494709728eac9ba1769f95e6582524b8af51c6bca68a3aee264830830ee5acbb14a0a3a9a5dc47ca397720d9b17627a2ecbbad6294870908a2aee53430eb89825085c4b52b2424dd24c03bade529592ac37458cc105dd4b17757ca50a8ae25dcc11dc242179564b524ada8d95fc9326cc70578a117a4b88f03b95e2fa5a90e1622f410ecdb2e12e2957d53c9715ed98438af66d6728e4584c9761790d65e942ac92125c5a8c728e4c821cb51742d4a515e29e49453c564be90e488a509494a29e59c2c6bcaeeac9472d410e5a86d3044b20c16a6e8bd8d90564b55d4b8951063aa2bc97a0835e521284930af94f29410e53d791f6ac8ac97d0215455657317d2be1a22f6a78fb5649765c5c4bd8d915f5e41796cd4d2a2528a28bda9e3ec1635ccaf95e1422546892e1b29faf2ac8b18a298d5e4b7afab386c82ac68af23eca7834591534a52fa19334452d4f1f6acaee31858caf94a1211a25aac621c55af253d5916f0cfaf2242baab22b2b981a24857912153d5925d970a52be29e09095ecd9735e559057897564b0afab3819614a24cd15e54517d5841f653c5a8cb1dc20c5d8930cb17624d9f2e64381962ad6327ebc94f25d595dc1795657d17b545471c4cf)
(br 168
(br 49
(k 9 15 0x8725c53c4387d829481644609ba06f53c53cfb0d78fa47c5bcfb6449b3dc61c2ed6723e053cbcab25acab2645084c95e14622c564b590e2844797a7b99614d32ea28a30a12ce61d6930c53c5d85e5630a32f2a7b0613218f53cb796b28cbc862c8104b90a5bc691b319916329e5bd8f6e4255e918f5c4895a41864b96b36587047ca564c29e2bd8f374a686e94d7542d6564dd29a16b6459363423e374568428af25d9b0bca7e2b26e83457953591514534d90af14a53c61825d953d2664ad17a2844a84a982dc82bdab5c58f1b90d20de37465509204848af0e6568c11421ba408849611a4936cc30cb79095656959c264b88b8832ac796b664b891225d69034493176d9a9a0848e649a7e1a25a4b88ac9692542ce62da531a5f599305572fc2bc5e4a78348d157ca515715727cb38970d112a578690511a21a23494ad984a84aaf2157345095f455c2f43644a98d2be458d15e42ce5e5711572f668828c4f8fa5ea120bd12a509f62f22d25e4c9aea326644bcafa2f630c64cab6354f564cf)
(k 9 14 0x15f17a4f8ab1820bd156534acad216929ec794d61c15ab493f7145644a9827b85689904395a132558a10b597921c5597a7b84b93e0995144095e6582044b8a11245a54530c60c51487186099374a68408812ec609121a458cbc94d1dc2f262d5f29a60c975a42ec5a4930c325cb59b2c386089704c9562942644b92a368d90126a6b66cda8a15f7143164986e961534424659bd60db30408c37a4284578bb6e58f10929eacad2b382f4689260ad14a2642f2af94d205c10992f468b6609f9792d2af8bd1324984389f1325d92a2de5e4b597d0dd27e4c9692beccaae5f84f8990bd1a2a68688690d10d11a5c560c0da55d5f2d2528b79690c6af258c1b4bd9992d2a792e19a2ec60aaebe85a4fb1a24245a54f0d117a255790bd15e4ca8e0974245e4991822fa5e421cfb25417620c498c35ec2eacb99b51cbd04bb7a5d42f24c8a5514ab9a2ac99e12e24a3eca785ecc38de212d798f30eb192630e25c7db06c89ee132304af0568bd16327e12e28cbd17637825d592acf713e27e25caf32c618b48a507d8bc9950950976658f2fab4b0e438cd8bcb662940965a5b3126ef82ec528bd5a49fb8a14a4fc7305f499254b8843971344c155cbf044ad229a5a45349f2c257cb197f374bc8928c32f2b4830d692f23454d24db316f1795a44c85fc689ba0d262d692f2af8bc9690c320468a9a1690d1b5e5a54b62c186a59792debfae2528848559835e4b881f50937460810252a12b4afa18b64ca6857cc8a9a1cb29ac59a2d18284c996921d4f0358b1b166e862d9d5a50914d5e55931c9b))
(k 9 15 0x9751460c56463037b060996bc5dcb48973ec5a57318c49a8a0c155c1c5594f45e413eb988f3ec2523b88f49424a5e5b315918d4f534f70970bc959534564ab0c2969514a695729653c6f3dc29ebba3e658c30cdaae5a42ee25c5b09710617d6bc8f956b1a8a52c2d22fa55ac6a78bc8bb09729661861d632d21766c97924c5e4b48971635fca594a5654d31c32c564564c3ad252c9e86956717b5654d1691694f4a593f29a1671dc59c8f9ba17647c47c8725d5932caf05d9ab5a4316615695643165dd690a7aeeaca961796acc28458b5084b3aac8c2979495694fc5d4495690c398618730d691f62f25a49f24c24a5e569242528bc8d58ee2eabf8fb2d2aca9a092ad2b3871ca698b2c66a5692c2c385a56f1b32b2352b59761292fa614b4ba649aae9e97e13d24a53d692f20578d2b48345292d29e8948691a25e54d24c14d4a5692942eeea8d12d2ceb16614bc8186abb465e455cb49f6a6816962cc2986ab884aeea58618cc9f63453d0e58c316925d970c2ad2b38318ab5dd4f564cf02f2bb8972bccb18627a27a5f4a681865297d5a49e92ec3830e5a850a4ab484085654d52cfb5dc29aac96116f1853163ec692f229ac3ad21692c2664c29265f41827dab29eaae5f8316aca4258c31a614bbab229e30a92ad2a58c38d11292f2186b49261292f2c88a79795a46894a0b4b56c59795654d06096912ebe9594f4c726d5f))))))
(br 125
(br 123
(br 103
(k 8 13 0x7154b29a66cb88304a1564244568c1156a385a4c182e5956cd4f2ae5c412e6d4b89720b953cc15f40ab142bda9e2fed9ab23185dc18d5a4acaeea585dc6353c971472962d2cbaf21e420c3c94a285452a229612e2e5690b95442e252a8aa79161775140fab48a5304ab31417d53c5ed472442b25f4ab29e1692ae584ad0499595e4b92454502e4a1089172569260beaae29e51d692c48b33408b1265c5992925dd5705645897120d4f047962a3ad22ee58412625c43aee278a795715914a5c57720d452d4ef1592f21711712b54b4245842845d8ab564b8aa205d8f22d54f17d55c22456ac20a590622cb51762ad5951535)
(k 9 19 0x6955953ca4844a8eb496a0ac9122e5695442b25a44b8f22f217725c872e424a448a517d5dcb5514177514b51691721223041691c4c118b30621cdd53cab146a89c605aca794721c895a451535016ab495121cef2e42d62547312e1691ba28a4ba9e3198a2a22d24d4b51820a52de22c5196b62c0a51ba65d455cc5456b1975bc733149f060d4f18c28ab48a50b594714ab496a779352ac12e3c8a514b17328a25ca30b4945424a518c4f8322a2b0a5442da51ca78b8aa2848bd844922a2ad25c83bc8716253455818cb11565299a2b255c1d4588b914a10e44ad2099664a283c8895a4a49ba5a8bd951052ad20a4b96ac8b4aa2b7865c5aab2294bea9651c9f0b093d095544a4afa2962d24a54d29e528c68d999b5b4cb8b89575440915f49295125c5bc5f5ed5918c24abd9512ae2f6534a38be379824d9be0ab09763cc19715a4b594d0ac93e6086bc9f1a52fa17931e4a8b95a428cdd53c30eb590e318a7860aae0b0b66a78126bb96aa494d18314d5dcc39976ccc198f2fa5bc631b31bc49982b4837e53c6f5a4524a7b060204bd53ca6ad255c60c5cdb3514631692ae49af632a5bcc195916f374a68378d99832de3185e9832e2534933055126c1bca68b49b329a14a5f5455dc2643054d09729a5dd452a24d85285f545081544970c112e514529562e2544ac9571515f414a534790bd29a488a6982b48dea798a0bbad62e25dd571775f42eeb8b22a282f660c91645514d4bb))
(br 119
(k 9 13 0x558cf12e1a73564b8c18cd2b233d4d27aba85e4cc97733c2d4179292a693a6185e54d14d336a497e7e852424d712941fa4985651f17551cc35345f48d84aaea05aab29e8aca9e0852fa5dca5162a4b326799aab8a38a11790619a555d595355106ad7153cab810eac96b24a5a8b59592ae5f85d5590b89ab252498e78b9ac2c197e4baee1792e2a78a3897043b2ec981e425cb52ad775641e4309933325dd5729460ca38ac9420cd2eeacb4a2e65642b2a897530d9153430c2b25e4a51492e250b4a2e42b421cb95f4584126bbaae28e55c5e41e5a55dd592d4cf5141ac11243a8e051c872d48918314f65cab821a8e589360d65ac12e5c8b116acb8136c19292e45aa8e4f81166f97217137c4baa21363c88b162a38438bd30e4397751ca312e7e83b94718716b2b229e5659721c565472240dcab2cba9e4b96a55853dab29a1b35149714d28a25d7504fa9214aa695105a95157ca6870c6353c6b1792a25346f45c89e96a4382f4b896a10e534fd25c9361c31629a4b8b53f4b5aae5f8a6844aa229a11221c9b2c2a395703c8ee32e55cba8a496161c892d429416b2b243b2e14d17ab0a8e448ab926669862e62c424d770cd91630c49aae0bd24c2c48b186a38116ac92e16d53ca4aee149714bbaae15756421cb151cb533d69)
(br 111
(br 67
(k 7 10 0x94ad25a86ea121ba17e15a6685f96ab4865d591972ae52936af833d9705aab25ac2ad67515430b917e28c2e467aae17264cb50bf1360c626cb517226d932946e812ec19722d4cf515350bc97126c5d4b3a8a2da136ab8b3a8a29655c514b925d8504494a2ae588ab5342ac5a865d4719719751c60c52916a297212e5fad27e812e1e49a99e5681ac6328e1025c4fd0a39363f48915926a679720632b4558c192e15763d4d2fd51)
(k 9 14 0x16953c2d2b79623145a94a2a26e85bc5a4b5294c126c306a797e1223f4146849ba1ba5a81cd6b09b294c127c29eba860d712e65ed4509b1351fa30a342a494d5b45ec514c558583041b1660cbd845a6a67a9613518c52cb9a3e14d5a42da4da96544524b096d2a2a7b06c3816919326d455cca8ab230656433d692da545b30a8966c1b162d25449b52c0848bab8a8a0254c15f5695445d4bd833cc55a4558558b4972a8ab2a7b2e4b818c294cf22c0fd6cc7319e59837460865d4f17b62d59544514a89fa55833db30c194633d4f1dc29a8f85ec1fa39a8a8f8de33c54418c55855aa28f8544c533d8b0ac9830d9a8a8f8c611628a6295133d4f25d670544970be4d8b48b6ade1675ec2f64d8da0a88a24e82d2628e642a8ad9862b3e5984b8b338e0c55a4acb2e1696cd732fa544b79fa544b68b360dc705a4ac95119dcb65c9b0d9ab2544730a89452b25a4751852645ec5a4c15354f27c09f20c4b88b67c1511b35ec9720c2e4588a2b0645a9e678588b50b4b3e17d30ea88bdad2a78e205cad2cf9fa0de36e1122d448b0666c5f0684c1b6e66c5f0dc5bc5bca2ae62d253d832f6338a2876d9729eb485357b306a892e4d956a384d98b0bd9512fa3f45293618b5a44d9a15bc30aca84da9aa3b360c528c544b49712be59ad612e0c52a28f96f28c63ccb8d29692be65d8b065cc119723e528ee25d7308fb16f18609690cbad2b7862c9729a8fb364d8c61350c6a78424a298a2c425c319724582be529971dcb333d57))
(k 8 13 0x4241592d5754d431459c63182a885ad872de5145ac62a122d46093e28a14f10ec3aa2171514ac8c51591712f65d4beb0e31e2aca69712b2b3957544972ec1263c8524295591e53504a8f22ae48aa22d210e59d514240b3186a5ab21755a53d0126438f2a2a861772aeac96109903c942acaea9a96a6780a55356914d1cd5f14d2d21cd512960895442d6a49510a7b1ea69fa438ac85a8c15a4332304c3a92534528932fa342daa925354b06729aa29fa0ad515355dc29eb480872b4558a35a48918210e1ccb35442d2a695116b2fa294b7a8a7eace2ce2eea19471454d42b4b385dd4b0bbb3e59c56ad22fa564565670b3156a3aa23885dcb3a8a10ea8a8666818353d470a6aeeaf8e250cc133ce3))))
(br 110
(br 98
(k 9 17 0xa4854490a920a332c5d8518bb13ec185197a2ad690ab1464cad628a544608b8867b4a19e2ad4b5641bca8945242a484b8a31562f426c528ab10215625d211f415e2845590629412e5852114d244cb0bd0c65ac5597637ad2a784d89712a21415e5d85457118e33ca51e41bc2bc0c2518971832bc528de6585446f17a2fa2a2c38a4ae63197610627c20ca333c9105149732c58cc71464ca1228a22a515610af96630e518a554416f356c68ee242106a899e18524455ca2a2a0f728c5347748573042a8a0318f2d48ce9bd10a3aa422e25b55152c1322455116f2c65446b4c2abe28c6797145430a4c9715157d5642fab88a58a18de29eb58b99872faa3ac20c319ea386149951455ca38c2a8abe86946ad851d4122deafaa58be85ed6769459cbeb1aafab22b22945ac52959244264a58ac99557c952fa15925c36ad299d2941cca28c7146214995c55142427c378b98b58ac96b64c0c65acf7236be922a284d85ac9928c29451c9906f305a91572de5b42bd7364c1e407d12ec18cf2be578c18cf52c910cba8a5bca5932bea121362f65aca3102102294588ca8d2b0a3cb520635cd934842e252851cb58a5102c18294795c42d651ca331a2949961c4d4ca8caad6af829e4c8812fc24414655da51e4a55f5515240f219e4894a12a0f25286f0a785296705951c69244cf14727caf0a8a9a1623a84b8a528e12e51d3f60c2445884a8913049f0c11021022944843592ec396f32e53cb99592445288116f29e4545bd452c42e6c19592e2609ee3193618e29aa381e4a493f28ec192e1824d8a519e0753049f2cc12a26c12e6794729479019e3b92e52833ca38756842deb3947564af244c303a90a5b48a83a8b394ad2830d7112aa885f4254908c98a52faa4b421c8a784199eac9220f72443c96d2c4a35a4df)
(br 154
(k 8 12 0x2fcb58c30b597332eab85f5b10b117e3ca9e33a5d42eaabafa06b37d8758415ec3aa28a8658a898e2d416ac38488b557d4f18653ca596b2ae5a85ac792e6a28af94517d53d15028d1528a2f8e35841863e8b30c89822cda50a309b31d1519151551265990df0cc9ad34a644ba982a886fa2a1cb3dc31638d1518b5454f18628a304a89bea580cf515971991975d55737d735646941c64c8c31762fd7d19d16b1c317ed7afa488bb83dc795c41773dd6b16b2e2a78c31bebe97351549)
(br 161
(k 8 13 0x638e317633d5128a58406b0b09222961bd4521ca395e718c726410ecb890a8e10e6790715f5ac28c6096b68c544af8bb89718ea5a9eac8638409710cb17d32a638cf484a29a228a304639322d5492120c128a9e832a8aace51451ce358431d5114518e32a30ec796b28eb0831d7d0c6947304518c761d512642faa889735628cca8b5484a88d092ec38b589b31c30eb095151d4909109728e418a314726c59cb31471ab584c105d4ad14a26c55b0e63a12053d7b6e4b8afa57c2e69e82bc8333c8703595e27a5589759c1666789b31c16a242544ab5f547564df)
(br 77
(k 9 13 0xac89114aa892131c28c5442be316a598eac81f4890f2a4982618990578910a514258cc75444f46556917f32e5cd592921615a45d49fab25256d2d4524b083a97d5a42f4518a5156a397d14a638c1976a8806f545692ec55b160a35446089114a1e4909262a2564529566394229a5642956d0b6ad25da1aa78a38a38c7ab2b68558bd1592923a83aada18e2bc25c4c947645511f42c6294ab1491715458717635a127b830c608b52242122d4a3ac20f762d591d4294a3852986169224c115ea88186ab863b0607930c30cc75bc0f2b48b6961425471d4b31612d20a3ad25a94d2c2448b79470a3af65b559065d691e42deaf92290814753d75564b51d50d05a5835f45a5471574f4a685a46cd575cc5a54b5642de848c997330662d6952431cab817e63b7eac862cc1ad224255cc68bf5245a41a25fa2a5d53d5f55f14b0a5afa6883a97d3263b818c61ae62ac5f0a295f29a5246f14d2924085a545292beb5ebd851c292488a38a3265d50bf091182a5ada08563c488c10c1122be94761dad04b97517ebe8ab94713c52d6d0ceb1e0bf62c35e618bf6757d28ec38f21571bc4384c86549951cab345511acdf)
(k 9 15 0x2d2868cc9212d2b394b2ae5356102ea5a932cc861ccb8b32ce5ac529beb4a7a0912bc17ea7825c4fb1a618d1304908b521206656f5a467aae6ac434c5b2e0ab65c4b82d4b498d33d674fc2d2cb830c55b2e86830ccf59d4f02ce5ab328a8b3ad29e9beac868a92578c11764245f82ce579c64c8292c3b06212af8af9325a4a507b97637c8109f17632c37d6720e0a332c5f8df1861a92642650964430c5c461a9260b0e1be06f8bf22461982b8ad2b584b8f716b2f630c5186e59118212234ac88c12659911f1b90fa17630d1f644b39ab425870e30a337c6183e8c32242544489142412e2fcdf20430c568a11826746ac30cc12246ad095c56963c0ad17ece98b37c1f48f9320e3091132658c370c23e284910bb1e4a50df132304bf5242bc558c30bf1864c85186b0c347cc594a2b5095f40992bc5f8c314615657d6737c30c2d2635970af186b3abeb58cb85785798628d670b796b057996bfb3a17a295913dd090578bb1be23e4bb2e3dc1beb4acea7ab212e1e45ec61891157122af8bd85c5a555c2445db1ac383c8ea97d244996641f4304489a225c4c8634d2982618c69752f66f8a78c318b0cf53cdf5f4186d18df0a131e634bf98b53d4b5642da5fd872be2cc16d2ea2cccf0b30af7042b45999ebe9be2eddf17f08f9862ccdf1cc2f6634b897d2bc5f8b3986d5a121ee3162843725c4af19eb3a9e2b25c4658bb4246184b825cad156c586e4b895e2ac608fa0bf14730cad17109112aac95e28e55ace0f2304b337d691c551)))))
(br 165
(br 113
(k 7 11 0xac98219ea78d91be0a7a6abb82bd513dc635fcb489aa1a50c32eb49be060d255a5513dc2a2a387733c7105c90e2ccfd1771590be95ec3a863f49a9470448c11f42eeac94a7b96a1ee060a92544b695ec38cf05c8a88bbab24d4c11691692924894a15f5a4ba96d14326abb99e43862d690d94d4f753ca107e93207ea6ab89692da3389aa4a19d1dc5f4454a690ea885b57731653c17d2645f5496ac544b921cfd61cbf)
(br 122
(k 8 12 0x2da56410aac81b267aa23f5351751752a2485591514d4796e53529e544458b6a4a14723ec29862ee26ac29462a25dc41cbbb8a51c664a8a6abf820e3c8d95642a2529511e46cab251c71151159484c50d91595453533da5107068a0eac85645caa29a8534c324a2a2564535255fc544b926c4d4fd6442925658d0b90df524fd177143565210910c118e3f44ea0ea8afa1350c106cb56bb8a55641b2484ba811662a425d585564a899ea7831c6346c99ea8a4a18217131c644ba99e2e551018ed197b6345eca7a42ac8fd252c28ac8b89b20c8a525c4c73f54d30ca1)
(k 9 14 0xd92a20b1ae29a85f50722aa898e00f2608a51f49b24c2f421d830c6658695590b88c11b2a4991036493106c5ab29a8c197d3166455133d4f049ab24a4b484386095114a4a49326c564a896d0b68c560c438bd2a2b49961821592f5510a8ab29a99e928b486c97318c5a45a45258321c4fc2956918d6d0b49262d25256d31c2924d8b89491260971b2ac8ac96d524a133c1dc5dcb186456d60c3199e65a6a5a8c58a114f32c15e46c6c9963185357f1591dc494a7ad21095fc424b90b517d2b28494f5a56d0b4afa14f25c6cab251d510b524a53cbf9690529692d415ab48d94956d0a528e53c191674c5ab292aa2639362d20a52bc29497514294b483992e6c842460ad212e5254533c524b08be9590d92b252a9e0c15a4305591b29298e6284e86c8c11071e4564a50c5a9e4957f26c524ac8d90d91344717d2a23641635f4a8a122d57f32c15a58c5ecc5424545251a52b22a218aac8e258d4f33d352ac294b1812c9b21c16652826dab21c1fa544630a49fac2afa4d426c614c331459b064bb4e29a4fc418c31515c4b79fa5b4be8b096d2fa4b93528c5f4af8fd1612de5c4beaa2d5821c9b1fa2e29a972c38b49732da29a0be98ad29462e51f0b330a18b57cb68fd5a56f55c19e568b30b934e2b25f4f717e318484792fa1972ccafad22fc51c4d4f733c710a300f25288931cb35a4a382ccb492e51cb93f423e4b8f71612a2a384b8a55f45bcc18a517d2b21625645290ecb8c599b17d65ca88d7af67b82a2c1b8e1732f65990d65d475a49b2ac32e584b8a862922e29ab5e17555c18e278831471af3dd7b0d6997162be94718b33a1976e4d9a1a6b5595b49b0a38976acb19fab4831ecb9475a4a4818b1d56d28e4d9435653f2d4df)))
(br 175
(br 90
(k 9 14 0x30ed9ad24fc9e8b48ca8ab4fcaf16933c61c5dd490b6a925c4b49790812b224d772ce9f81a32953f286bb99e16b4fc0550c6524a51692053f13d455870bca923662f2aca7ebb95e3b8bd831d7158c63426d9755c52420ca494a2e252441a6a678bd9592862fa0cbaf2b7a8655d35055cc3afa9a9990892ce2ce6cae22c65eccb9572ceaca7a8a8568d597e3f42b2cb9360e35ac4d8378b11c62ccc68fd07916265c52936bea9215a25c12eb397e19725c5296616235662cb8997162be8b797b35612ecbab24da7ab481dc4f89710e2ac24a3b89726ca50418e361c38d675ac13e59c578b397e4183b85713e25cb30972ac19acb936aca7e6f8b08c69975645e4356d392e584ac8635590695595ed8b2f2bb8b195917718732e4b8c398ec59795a54f02ac38c65aee31d790bc833d9f18ed1aeeac90758c356c3959485431152ea1150ccafa83ac6b89590df17d58c5645b4c8ac6478be9b32b21711e4df1b30795f563675694f446c30ebe8c3aaebb8be99517917932e5fd7d61d0706757d6e4654b117720e31c41b560b165c65d5706792e33a5e5076ac8b1792c2c198b2ee2fed5afa38232e62cd6a4217f3b2be9ad5e5b32d6c384b867841b56638bc99755c14a12e295b31cc1266757d6ad8746d6952420ec58b58d996b5a53d0ab0c59775e420458926e28508cf6cc2acc58c190eb5a922ee2ee1b8bc86f8c69755e4b5ada5c8cc9a52ea2ea43820c4589333d5768d594fcef)
(br 119
(k 9 16 0x2ae09361c635635345c45c4acba613a365914fc17d38d871872d263a9e1323f40ab2445298e25d5103c9325a430e3c8972d6489b229a524b181ab635872eea7ad255c37cef869cb4afad585ac528d131c2d6c3a0ec8aa2c58d60d95349a8c384b89d41d510a69fa3649084c8b91b25ad5114f16b5449fb4a289571572a230eab90714a535510931369f883a6ae98534a52a22ae5446157513f695591514d5a7062d8718e356838cf5443647ea7ec88c396309a9211b2c3a2a33ca697753c790aba9253c1e4ce8b905fc7eb16d5963172838cf5457d0e09ad6cc58cc58a5544b58c59632ee9f865a9206ac9724c71b0e18ebb96b53d695e42f23658706aca55a424d1529a12660d7731c27e41d872ae35655c27507083aa21076ccc5a922fe1dd4d27ec3af20b492e1834d4d5a2a5358719ea79160b924c24c4d98e3649904eaa22d2564a899a2b24d4b49b2928ab85349361c29a524aca0e55c9d30ca106192625c534534a88c324c9f8971cc14a6ac6b19ed3849822cd95a433d570c35449f03642424e94a3bb0e187284488274ab294c70908fd2d24985a4932446ac22c931cc9753cc5)
(k 8 13 0x27e18d4fcb4a4a2d23644c84c84c9b22844fca69495e4710bcb222f26442954d1a7524993f58702bd4f5a4b196f14d29224438aa796b24ab48494458c15a4a6aa21692d6a885a57d524a69fac390e024dab2bd6930e0b58de57833d4f2d6439161b21b2a8821d5129e7e932b382b5152c65bcabb165d438d85060b0a2a238d154d44fc29a4fd8716f55c770aba2a9eb9a3c8a8821d512b2d593514d094a9a529350c630ca50b34d412166d79565a721a53c776941492a2c198e59cab8a494f0a54f585055d79172a893d195366bc98b172a88615593329eb4e2ce2cec1a9e8aafa1b212e2952103592e12e15914a5598e9e9360a5544a69fa02e4fd18ea8a2a9ab2216626c4b82c56f0ae59c59ce329430c30c9b0631822cc60c975457d04b8a5204ac818b564ab31c9b13f29a7eb22166294a68971860a54f460d4d26d0d0c5ab20a52b25ac8738d4f5a4df)))
(k 9 16 0x2ae30ec1860d4927eb785584b8d62cc5c46b4d9b062ac52ace18361c0894545c8c161c6b16f021c8b12e568ab1ac52ace3185995708718e55c6b26d5106cd4d292544af1830b358cb798e3364a4a6aae2de25452828c4a95114a5993f60d6714f12e12e295672ae318488a512e12eb385456f55cc33142ae224a68a694929ed58d60971495e58714d0c2895654bca8ab3b060d9186a88545675142e25aa92b79fa3725b46f85e8cf1565c54f0ab0a529a2ac7713e18f2fa5ac6088e43b0e2de5ac6f837d6b0df53c87087037b66a78528ab37d6718c14929a53c8b1bec38b508d8d91bc6f8b559cfd38c24c63cbbb6630c2fa488d91be30c514ab96a2a25358758c5dc438b19872a2dfad62d62d6ce96d0df5345dd450b51be9f8d58c72ee19eab85e8b114a342a68cf73432a6acd0bba4aa9e18654437d4d2ae2ee18e5dd49063b22a89575ac55cbb8bbb566fca883f4b113433dd755cc397717714ad09bf0c730e295ab7342b25c58d356c2a9e35b160bb987524a6ae6045b42c596b2ee9f862dd3326ab82f418ed99935349319ea784994f05298e13f24d075142d655cc3977674b6a9218637c45a9a2c841c4957758c2045e8975445ad490cf14a2c421c678a517a4ba9e14a2f46ccc98a553d4d1ad7914d1b214d24c5596b1ab5dcc713f2d619eab8ab9630c8aa25256b1ab29a2ac71a9ec39162d62c654557094926c384a55719e519860b598ea2831d4512627e9499a365251591ab2365f4b58bbada17d60c654b58ca9835f46310ec3a9230635a5246ad716ed452d4a114f1be13e37ca79222c64fcab8638a512ea782e2bf973306a28d94946f8e615728cc3314ef)))))))
(vacT 106)))
(vacT 142)))))))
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
(brp 112
(up
(br 162
(br 135
(k 9 17 0x5a99d4542d4c502bca899e7a822410a678df1ad6710e31d9d2c23681253118a16714eac8b38c55c45ac770c796b5459d0b5aa2564b684d5790d12d64d4b7aa2ce9468a93a13f264458c788b27414ab19be0da33c2144e8b73ecc508b2ce1791e54114e7aa9a0a11122ee5297609b8571ad6309b1121ad5105f0d628c4d8b39635349d04597229c5089b294df16f0a526c294a70a70a714aa18428a526c6b31cfd05b85398e3c8cb8bc9694c437c6b2a43444c8638af1841166f8af18e7e863853b22c9867b325a4b6aca19e29d970af3ec31d6b1e432c4d8a68992d29884d8d65494a1321322ec793145ac31d4b0c72c2b38344cbae25dc65cb0ad61be0d6638a716e2d658c775e5d70a718e262bc8639a2bf8bb8992f227e2dd61167326a69f64ea1a0a112a29d9f03ec9d73c38c3bac60775dcb38b714e9fa621be0578ee21ca116e254fb204cd05a99e09d2c6544274689c62d56721c21c58c2f9be9b8225690fb2744fcb5163334a70658fe1491ec4493f29c334cf2dcad)
(br 155
(k 8 13 0x59b5a0a3295352b415e29cbb0ce932639ba04c8e25784e8bb14616762c7f15e5b8a78a721226414a4c852a12345d714e2cc991a253c84afe14f2126e8d128c31629d411a228253d7b212b498e07f5e4b8829d592c6c28c19652f62bc84ad21122b259c9d2d2a69be86831d0d0fd0c74343f5692243345a89f0cd3dcb306384198537ccd05989b1326382ce7d8b9614b49be868504c73f4a508685a46f2cc5a4848d66385d8b33dcdd1671a253c0a11a24198e51863c5ed9d326a08d11beb48a782bcbb96eb38a7af67da9a8d813a4c94e0af316b2852aa214f16a5789d2123b82744a9a2424a311b15e344848b514eb498e17153c0a72ecb2a9e6e81dcb496a29ccd0b896953d4d3dc14aa8829468acabc8528d15c40b2254848be2de2a25e5672e2509461fa5c846c7baf613666884826d1b212bda1a199214529630c290a295513f56937d15)
(br 160
(k 8 14 0x5790a678870853dc5ec58cb496b544c702f99e0cf68c20c2b22b92a1b4853eccd0b494d1665b8bb85ccbbb5eb498e7e81465285a8a333cad13a0af2ec0ee284851667b83b8b28d64c8a119d294af1462a45399e1c52cab5833a4caa2284a531cdd42427414ec28254d6ade262294853ec15aa882556f3dcccad216e2b44f8614a10792525dc95214cf3342eeb694d14d15a679ea0a930a6780ee5799e077264b498e5281ec4395268865ccc98b0b395ebd90a5d9ba8f8142b18af132638b715a14718e2dc7192a14737c2ca6e98e2dc7186a0b38951acc707115a32cdf294a30388a72ec29a4389f94e1734fc98a8e6f813a2bc895dc5983ca9a5b9f605492a6f862d6731c59c5394d0c714d75431c3f43094ece94ade83f4b298f51c254658ad5dc2bccd856996cb93eb482bc5193203b8ca4c9520b2932534a92540c714e3c8e214e0af1dc538d64c94a2b408b1c4538ad68c2545693e6699e2e50d)
(br 125
(k 9 15 0x57aee13a2b49896e18b33414a668dd112274af3dc1992a2cb90e2f660cf753c0b096960c8b1bacc8b69612745ed5151c2bccc96d2a2408ad1b2c58579515ec2bc4e8a69592eec5829a4e96e5bc6fb06d285d820583316364fd6442bc2bc8515a0fe13a534af2dcb78439becdace0dd33a615672ee534136a68c2ace1592e2535672bdcf14d0ce997322b39772bc33e7e916de867c8b13a3741bab39772bd991770568da14229cbbb162bccd0439766e9eeb9829e678a52b44e81715441b5616b49a95a0da19e2e96526ab698a006b214770f620d772bccf0a51931511027b887214539766ea120f716e56853cbb9ee59c146bb8af13a5ba9a19e151214f737459c5a4a68b32dc4f9fa18526232660d4d27e6f8a399e12a26c5996e0bb8ae7b8b715e0873dd495cccd46c29ca894d064d775e56705b93a16a598bda9a1ee6e8cf9430579322257731667ac2036b0a4e8dd09d2542545996a28e17b2a2a6ace1095fc0856654f60d650cf1ba6156f70c16a678b2a9a45b222ee0af15a6782bccf6043755159ca680d114e6796a1a2628f20dd664a499a0b32d422cad1bac8acad28bc8cc85dccf5e45dc5dc5799ec0ace32207bb16678dd0f75ddb51992ee2eebcaceb283dd8b19a2bc67d77057ace334dd5843266c579302302b0a9ab98b796704256129ebd8b98fd774cb82f6f09732bc8dacebb8c094f59410a15a36b5a10a3349553438e5b8718a75dc1462b4668b51ec6e8893dccbad619d17b66cc886e952f4864466c28d77674957543dc8db0a15a2d4668fd10acc8f48bd997664c2b3ea3ad28e821c5a47713229cbb02bc7928e0dd2bc77264538ad33c14f2b25cc4256927e43b2e3160c188614e9fb7214eb08a521d6705294d1642e659ccfb0a5ec731832ce0bebd94e2f638eb99676454737c2bc518548a3254424ad07909b46c5799a2c22e25e41123b8951e4c0a9a4c49d2dd0d)
(br 165
(k 8 12 0x989be2362bcb91092364759b37c71857996b4b2e1de3342b4e3052a120d15fc184e31424e996131066ad24394f22c4e85c93106691667b4e6f94e1de4242e44a91d1160be65caf37c21abc87f1ac50a122f99e38c2122364259717cdf1de1b86858f306b485bcc78fe2f86846856929498b2e6f8ef21c0df22d9917f27437d0929d470df29e1362365a8a71632366f99a6385799e604830d6334538e308f9156744556d057916a684a8ad0b322c5399abc80a720d6919e6685a51f0d629d1d37c374b688f8b8969455ad0cbaca8ea9e19e5a433c599160af33ca1424f7)
(br 180
(k 9 15 0x851632dca399e147474ef08e94d67c4748ab167b80854a51f3344fcf4865d771a566cb2b323065dd49474b696a149474a690d12a3346581ee8f89fa1a668869b2568529fa5387e81c45099a0ad5dcd918e8e88e9630fd1769fa1a1ee2bc5682488503d96e3bc20c5b94938d772c231d1d2d4147474ef19e05d15a8e8fd147215e521a21a3f5b910d0cc99d316a8a3a50d6122d6b0fd0639ba2d4568fd46c0e26e831c31c951b462a9a3f5150a9010e3095ea688b1462a4a50a531456a1a6882c610626c7b0c28da524892145cc578b3ac62c631d5129422c22c41bae2a220c5790a31eb783688156429c14e419ee665733351f0a517106d3442c6368b390a4aa9a12a294408a39ee59ca38c720ca1163116254a7136668428a5051c8514a57b3217959d6304086b28e428a5544fd45429c2542d41c42148b2b4544b384db2e4a88ebc8df863b2615aa88428ad14eb38d62de5cc58d4d0cd90e1125ccaf2a2a38568951122ce65d7360d1f47459422cd90a689b2a4538b193f1166c92a08f8ad2c245b3208359d6309b14e9f99a28e29c163644a190e29d1f05096758cc72950d37c0612147b9ba2a2664302294df2ee2143b33447cbb94226c7114e35a5c4c29d22ca2e2a89630a33dcdd2da3161b5342b3ac61122f64a9eea6a2a033c7baf64a8c515aa68578f70c70c71bc853751b0254791d22b464c8b6642ee678c746c31e29d6718eb1a1a1776b4c281ec448dd3dc638c9aee51de90a118a29ccb08d9995dd670c59916946b57b5351d53c0285776b46d0b88ba1461461b4f76b4ad31410a294cf0a390a2846595e1425d85198e6e8d698504a98a2cc5bd770408856645ecc8973255477a46440bb9ee29c6f92aa3b3a1ad5456130acd86285195a65a3a05398e4a8c50a112a1ac5d06392a0c9b2eac96529466c658bace86785c54737c5b95a0ad12ad084a9836b56143509)
(k 9 15 0x1d229ccd13a6383153f3bc64c5846051d2da6293116347ccf2944ea9a275671422dc3b8831667e859a1a638f708d8f753420c62cb18428af5dcb747431c2ce31ca56442a45d8c715ebba1a67858c7717216359ca399e19a19a8f8ac94d454332b294d30a8e9ee45826a4e9656744544a45298e2ec7719e8f99a16e3bcb3851cbb9062ca0ee3bc2faee5b99e8e96a0f7534668fd0cf0cf2b44c94d13a2c67ea3e29a75c5c84599e8e94ebc833c4e8cc98e4c8132678af2dc6382ca6295a3346e9ee8d833c63b020af316638cf5c4196bcaca17714e678c71ee18e32c5393aaca2a1655dcc096104e94e6585849d1662dcf74756b05e4aca1a57828c5c95eb38b70b39fa2dc2ee64c9d14a57895106b39461474345bafe6383028ea7e2fe31d4d3bc4544a8c504aaf28e90d1ba0992bc17c37116a38a702a495045ac25aa3a4345696e0bca2aa68dd21a6399e68847d8514e3dc2c6bc9714fc2ceb28c28c8a1ab88785b530a33451d0d56515029c4d94a3455914718e2dc538f75c54d05f0a52bc18e38ea3a9a4e8358294af51d3f0438c7274534c5a7e18151caf4547b84fd4716e3dd1d28c5b48e90d04594a4fcfd2e411d29d8b0a5068a3a5a82f99a57814a5a9a23dc2847b9a72ce358cb0a529d6333cdf0c8b0a16e67423a67af2bb8568dd1ad6c5710d898a033c5f2644284c88564d9137419e25442af209526426c4a8cb215914742944a8a38c716e0dd33c5fcc71962dd912650d5944743744aaee18a4fc8b08699e21a9f96eb08215150ce88fb0a508578a318ec99ba0872944a86394719365c990c70df18e528dd041899116528c533d9d0dd5850d56509)))))))
(br 154
(br 168
(k 9 15 0x62d112965349b8fb274c51ea13a52c4555f47453c5aca78fb2625486593a6e8749112f42745d8a39f615a41d411132b262ca7a6e13237c6782f24c90930e5798b41d4b28c1326e86e963316ce8da1f6dea3a53432257c98907474a690a17a2b50907b97a37ca68518bb14e6ea2a29a4c429ca087d2126588a93114a6f93abd8a68bd0b2a2ad488889929a5282949b29e22a3a4bd0c5a0e3225e51547437d4d57c13253d1518729e19eb29814754b28214616b2263693209898b26587111146a7a2a11314e4c84c9464e9ba6389884c91106f8d61795acb1a62cea2a22a18e9897a18b28cb182de5acbcb3a9893a568bd9611812b2af9635350f11d0a706d2b46f9412941465699e056a1ebc887aca988316bcabe13630eb1a1ea69b20b762c5991d16308714226c428a5454a69be16334e28cc584d8830ee1061dda703ca263a46f146c393210757c04cb16c891228cdd5ac604b18a11466f869d790dd28d4131cfd)
(k 9 14 0x131274d90af93a7e830a5094357c3145eab28485dcb982b59343d4329e1613065654d0cf2c2a085e4ac89d6d40b557d43282bb85a94f28267b3235e6797330e2e6bba8653ca6b026c864d791930b31a55dc5dd652e2e0a822e2a68a69792826f9fa19356428437d9350c50cb319e2e2594b68ad2ee0a5434cf5050958c61c458e30cf4442b50f10d1ad17a435792ca534ac853d7729ac08a388e84ea1abbb326c814e6157958c14e50b0e10d604a69be7e828ccb05095a1426299e16a19ed48679163c84349906d13a1f428c710bd21467b3a1465694a84a961be4245dcc599f16d0c762cbbb6a16e31c7e8df605790af2e64256506e96d61c42573302a395914d2be53c564a394f12a4747eb3214e2bea78ac94f32c28457cac9361714dd4f37c9d0b6a9e564a69ee053ab251d7314f57d095ec16eaf8c090f5945dc37d5f21ebc850c53b0e1b560cb89654dd4f0a721eac8c09595356316d0a738c31c65b0e16a32c1c632c990cb4449d1772c65e863a1a0af1ee4c88b30ea68fd5e4092638538f738c65a9e19629c18a29d6d33d0952d15))
(br 166
(br 138
(k 9 14 0x1910c55b4b98435632e60c55c46175c2ec2944a98e22d690daae22e659d8917117326ec48ee604990c715127459cb99371dc67825440aa23dd691732be1871eecf8c3b16bd8c398107733d0d5ccc582eec099eafa7e18759446cbd8f75654b18b063a6eb39812b219e6055f544990cf14b3dc8b5e42a2578a70b395e29d732d216e7185282251b07b2746112a2a25cc51d4b28c46c06b22636a364aad263806b2647f1065282964c946628b188b0f21165492a679a217b30eb88678c757c10a63865b0e04d8d131d7b46c29d630c508b3a4539eeb4a9e0f704e94e3dd8b29ebd85c55907ea6ec5aa20a71eeb990f58c1fc1836053718e3dc21eb187baf60c5adab995f21ec08c2528236bd93632c9f90ae083dd7314f1ee5453728c2c6418bd8b3ac6b9812a53ac68799e14232c448d10d108714e8686247f62d1f1362a2638b18538b723e3c8b186398b2c6688da4a862ca114e05162c9533435a3f46b18b2e22545293632c855a4df)
(k 9 13 0x679411671ee4c4ac9f604c9892c2bfb0e14a6f94158c264474df0a35054b04c8da31418e368a714f1f6d28658b73150d1290fb1791f6b292925437c29d65294cd60458cc59771e433c638da0df46c1e4c72ce6fac6d292a34a2143698a29416e53c59ca39be86828c658639be8694a18f316d499d32c458b712a37c37c6386f8cb1b4a54341ba4286f92a8eaca54850425258541255a50bc89562c30e29d790811632b4539be94844d7308b27e56a82b299ab4831cbfb1646c6e90f11b3167d81465293a1692f461d711a9316b288997b2dac290a236668c58678a30cf1468990a7aa820fb1464596730e57d790fb2746c98a3b658cb498b1be0c890a5e9f60a3254d1594146689793d51d54416326d290af0a708714e2dc891325d8265871632d2544d132262d6330e54462cc39935a54131c4dc3d87d14e2d2604a8861cdaad2b19126f86382a23e943316a08fb0c728e4dcc59be4d90ab280e2578a75a40f221a62d6361ca88c39321662c659a924d8a761d690c498758cc5aa22d22da28cb48a760da516323654462d695954131c5b4948b48b1a968f859450ad20a74fcb4ada2d2c085a4a758d0d37ca5028d4b344193316644c48a7705632a20688d662d5128d413d4fd))
(br 142
(br 178
(k 8 13 0x1990ad604b519132eb48fd07b98732e07bb16c88cd704335855a54f0b785bcb51f465ad21732d259d6f4541874256f5854705bccca7e58d730c08fd4fc1fabbac6afa86062cdf5a5972ee31c33c358e31667b8568fd29c1be2d581029ccd33d095854b05994b33427e5ecc386f9872ee53d4b0b36d4cd6644fcfd02ee62d9d326694cc96a11646cfd1f466ad2a483dc669460a95fc254a322233462c2cea7a262ecb590a6385e8a9352674d898b29e4ab321be2d663b2242862c4094937cfd1f4664a48bd15265ad227e0991b4265151fa68868da905e895645630cf20ec5a120c58fab493f22a6f8b48c8a2aa7abe14631c31ca91fa32262c62c6899e35e9f9be1462a45e8678a73450913f3161968a863a0ec386e91518e5a54f52c5fcb796b3260f7374a32f63f42a43f44a842976095214a91f5693ed51)
(k 9 17 0x30a2d5091fa9fabe51c30ecf826c6296ad2871ccf9b12144a8a91fac285a82d4a71ee84a960cf6741fa314b56941be31cfd615475a452c0c761d4b4542d45ac5dda553c16f13f4a4b569425466b0a0ceadac3a2aa3ad298851ca786788b52d09084ade5a4212b482cd0714e344a3a12678e315f28eb4b3aa58b194b50ca796a19a2f2625690cd51c14e37ccd08519a84a96c2ac209d0bd214c51110848df60d690bdb4e1a24258352d150a917f19eaf8688cf52c0b4902d68bd214c50c196b132214c706f8c5a12c48c58e3989316cd8cb332b5ad22123443442d2638cf62dc31be1be45abe14e0a312a638cb16f2da58ccf344b4858ccf19684a968ab3a2da5e452c70c668bd57cc716f28c081424dd19ab48b798b14b28c092214bd5a41165bcc5ad24c4d931428c5bc3456d52c10a638d957cf569551033cbcaa24285854b1770bc9615acbb851adee2ad25a835a365512144fc9d057c4d94b7153f060cf727ee2ad2664b50a8a967aada2963f42155106055f4fc302af898adaa588d8af27e0f716e568e318eb58136dcb361f4c0a8e3161f43dd8160c1c47b8b5a7e53ad25a81022de38ad25a86b48554413259931364c569408a4a87d94b27e2be5847db02332585690730fb13f66d99214cd05a4fb214fd61549))
(br 178
(k 9 16 0x18446d4114f1961f4215410da8a70f71f53111f504cd5a406d6a4990af29e19ec5862ccf0cf59cc38d633aa398e898b194f46c850675992145699a31229e0f71f431c99146c38c39f64285399a98829c9514a0c761c33c164a198ea78448cf3ec85445510548716f418e4c8a90c72546d19a0f72ec5a4a38a3af628cc599e42a121be10a62cfb0529be3ed710da2a22bc5a437c5b8b309931d5115ec591352406d13262dc118735eb4ac62d651cb3aa216e0c5b6ab49be1772c6b78294a736441c518cc987068912295b55a46b31d0f0b49770ce9873229bac663a36a08bb9492864fc2c656858d4b286b493f37c2d252c8d8a75dc1526d45996d5056331d293f452ca8834a545412b4d914b0b1b8254451a827e9ea0c39d20a3254528ad07d27d993343749f81ecc716eb48a593f2d2529fa32633431c3692a27e5ec4aac20a5146d283e8cb1b4994242e60c256828c3095ac0822ca098727e56ad26684a83694a585090448ad37c5d82d263ac605398eb1a8618ea58af27e529fa948254628ad15204da223e99ab4a6286884884ade18b424b1a861ba4342147490d53c58c8499950d6916310d10d5ad3f43c1ba14e6699e38c63817a51a1253c538d932d4b0a50b490262415e31d4f2124297a0df444b48a333419e3f89b94f286518688c5abe222c398e1321a92b24c98e2ec14b20ca318731c850992a4490c391131c678a359c112b489909928c549966e84c8d1026c8514ac59812da6f9faa88a785bcb197b50c37c18e32d871beb797b51d7315117b2de58d4343c61c6e851d0d32d694c515)
(br 182
(k 8 15 0x2b41ee2e46788f9670f2564c5b0a42aa2a085a4a51690a56155116965c5a58320ec59472de0b4aa22d226d0f31db50599072d26396a034453ac6c9977704374a3051aa252d073d5410a520e0b52c6b48f550c23e31ca551ca493f4a4fd18a34a252504cd02bcdf51c9f8b196905198e35857a8e16315eb4b6aa09fa09d424c54345a42ce33d0f2e62a4b4b120c3b12b4a8e05990e0c72946289d29d79065c346c594ae49b12d2c496aa582e828d471faa5841ccb8c55acb3a1e3065ac296679691742946294b08529667840ad2ce86f9fad683150f2d20b898e538df1ac14ac38df296a3a22a8832e84ad20bb99f326d6a12a1836579065b2e84a960e320e19ecc96f14aaf8bc90952d3f56515)
(k 9 16 0x1eebca961876240a537caf30ea394b5a41bec588daf217ac08604c5ade5e461c8dace2de58c42498ad2c78b1846c61db54c4b1ad262c58c2746b09d4c50f5ac187645b53166055f6b461c61cb4967774212548a31672be58cd12747e8444a72d234458d092f42d2b182d231c5d3458b0b796b2bec5963274204fd664224428af18b3525acc70b39a25aca315f1812622de59cb5b16638c593143c9d0688a7274428a508514a6f9fa18e2bc3448496b28c31653a222c6425692f5ad62470c5ad0f2d258c58ca595f5e43026f8bd96942537084abe5ac37c37c1746687929c52ad21be9b8dc96943db50cf0d68a531dbf0a537c5ec678a32d284863853ad243d6b6258b5c5510b493f62c15a7d829c6f98e52aa20df52c15e52a8e21e5cc60431c9f94a0b5605ad57d494a40c728d4b13f2d252cb985087192a0831849d3a4cd03dc42ad252d4f14f296849ba13f2964282f287a7e2f2a5b125e829e7491133458cb485ecb1b128485c4e9222a79ba04537cfd1710950a32b28d99a3027eb8a0a112a274a7065a225654f169424bd16f2c653cac95f31e3a48f8a71464e8950c590f2964598f5e42145e85197b2c64ea12c482ec63a1210914e638638a337c9d1710c593a6f9fa2965a48498710a0c721431d1153cbd1ac274458df0b718e4dd0916905192a1965e89d7146c474b22a7a36d6aa214f15129e20e31d4b28dad031d4f28eb485a4b514ea599a2a25cca794b14b0c714e22c57a9eb497a98a2a07118e0df18e368a928e28e7ead22be59c15a669895a44e8b493f0bd96937c678c757ca786fa9684a8214b18e66a6252853d6913227e17b2d2afa9e19631d4b5651543585))))))))
(vacT 112))
(vacT 85)))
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
(up
(br 175
(k 9 17 0x13f1513162d286a123f4544b486ea7e8e91526ac3906e38474ba88a8dd15c2242d2a89434748a93510c83116cb8564929495a42a2b4ade11d5a48a90f61c1162f9af55ce30b4858ce93164744749a87084e9127e88623a9f906b783f4b559c36a4185448e9351592a28a9061fa2b48b10d972bc59870d512ea4fc2925d4dd30a09f524a893f3f4424474929755449f88ea92b4b0e0b19fa66d6f03f9da59a0e11d1bad788e97524a6456916d0609be3b46aa3aa48474c11663753527eab97e2a217eab824a6153f2750705791d1be37486ad22ea5a423ab498723477a4255c37c23ab4b3e073375571fd9706faae1fc21a60ad27189095114908d4d45caae5a51f1632420c2a824d4a8a1244c67cb4ab2cb89aaae14926a5a82e4899da3849d41d6f32c30e1fa4956911b30e6e95e4fc1516cd6743cab84d4af084a4a2c6474a882647f424ed41ccb070b0e1156cd6738c5449f83345a5512827eb0e1515bc9fa0e0dd3349a86ea3aab97e5d8294e10a8ace10cdd0dd3a42d2788e9109374bf052ad2052aa259ce145447426aa8967384dd1ac5d492870a3a26a6bc7a823a569be3b4748474df1d25fade1da3bc7496947cc10bb1ea5d423a425af1763d5511572c64d44d426aabb5ea896947c282c288e9595a45d4c28a89852ea6453572d6f374286ac8b78709592122e4d7aae9a88f98b29e59c2ce675c3070b02dbb5ea8a2a4186092514161415171c774543343051d5a458c928b4ade45423a4948ab16a8822ac097953cb79516dc23a4948aaa2c3b962c62c60d0b6e92a9e24aa0ad255c18292860a3a19d59c53cbe9796dcab98b455516bce3060a2a1632d2718b09695bc58c6096f16d26ac3a3ea185b4c29af55c6152111d5a5491630e15a541071a3a47cb18ba8c88e16bcdd11d3023d4ac8929728a8ac8e15a5512ccc7)
(br 112
(br 125
(k 8 13 0x52a8e21a28a988ab945294a707e8cba3ab495e1ee65ca294955c10d690a2aa29894513258459cabb1686a7e538a888ead24fcaf1cc076cb85295115128a4256927ea38f714513f5845153529ca337c28a6e9351512ae0a319ac59792e6a28a88cd1cc514b9474b31870c3ad2332a295128c51428a5a4a3474f702b4a299a8e8a92cc4d4a28514992a40e6569453340aab293505a5991eecf993514a329ce309f9515b4434524fd61416a9f9570719ba1523350d11b3f5691610ca0879ba7191b17242aa2b287e8f70dd19130e98aa2425350d78bb95762c10ad2b0a64da10abb16a885a8fd21a295790cd0c297146d970dd0599ba8d8389852e68e9ee1b35dca8a1e18b65cbb85dd8b32e518c2977264c994eda89f9930cba36474af1931852f2d981daee36e2e6d9b1687ace2d25dc8687e8bbb3217359cab9774fca8a1e3dc3dcb48a546d81514bb)
(k 9 15 0x2ca5b42e24ca6a8a9090f71c611538d570b687aa3a594a322263aa20a34d4fd0a482ccc710d0bb62d150cb4253555c4745d8a490d2c2c090922a9f8a38cb94e19717c454a71812c2a39be2ec2ecc70bca2a474f70578a70bc98151ca337c638b69ee2ae1a335e9fa8e65bda1662ec31d0d1ee2bc6043a5590c7434b6a2a065a2a2cd792c28e972a2ae615906399a98a1a18e4a418e8883eaa2638af14e335313742eea18638df0df335314356518b1d2434a18518cb1132c630e3125c4c3b6a66d8b675510869966141be31d5110d51d9d4c5151bf2de0bd15235a62d9b19666551454312518cb02cd1b5246396ad28548cd18e45435ea78718c7196a3865a9242b0a29e1c6a385eaa208b18e6f8bb1c618e598fa60438c9490d32d654740749766e91d3dca38830849be1c609f435b53026383748e9462ccf76bc3748686396a42433465d1d21a32e658d20c72bc8d86f8cb17631d0920c1be869a2b9851828e65d1d2bccb05a96f2e6599ee0432de5cc8db2e23a7b88ea8e6f8598832de21a7198ecda8ab489f8638a39972de6686f8c715252852a12b483d45caa2b68166374c75445a8598cb0a337428d0d42415e8d8568df0df18e6690943569018b6bd875a4b798e7eaca1af31c30ab7a12172051b3a638fd29428cdd20ea8a6a0dd2da2b4b30b99853759d0c759c346b89852e62e6da8718c766d1b0cb038daf6d4b385dd472decd98e2de2f298853a7e28e32c539975a4df435455042623168a85291526aab96729c262454a728c16750ca885258713a544772ecc705a4b1a82524cd26a1312d2b280a362d3155d355442622b5570c71765c9690b39772f24e8bb855d0d2ce2b4a50793759902b5572cec5aa251a8a31626458d4317911605533e5185c932cc963514674146688da29c374995451538d0f))
(br 148
(k 8 13 0xc38fb0cd3dce30a2a626f87b8484a297e242659da2ee878f7514908c138c33490828d091f69f8c137c21e3ed4513128a474df0bf16a424a2996b989f90743c7d9da3f85990718219f28e52931182718a385d50d28a988c10a39754348e9454fcdf2a56d1450c9a8e418a2861c9fa3a4194e0a3ad2485870795a4ad1312a46f9061475a49094529ce30a2b7e28a7197e2d24842d2d7a8a3042844e85e8e2548a1132275311824198e17324a4e878ad23049086f89d514cb3bc2fc7785f8f10b33d422c4f9de6a8504a499a0bb9767da8a748a28524b2957474a09630fb16743d4529451451d1d4fcdf3f42da2ea3f5af58c196ba9450bb8c73349294538c28a718a71967782c665cacaea32eb2a1a514df5a45f49289294523414566d7728c3f492ad2788c38d09075d4b48bb96951428a7b8ef4fd731452d20f7514c3884ad252816a6fad2988354748ed2ec14e28d0d37d3f3ed43)
(br 220
(br 119
(k 6 10 0x28e29c5a44454726a4c4a89825a51f31c28a14eb4b7e5f8515690544a761cbf22c4d4a282a260a4ab49c6151494a2884ae65a4cb)
(br 161
(k 8 14 0x1f618e2d243cd51e2ac832e1fab497d454df1f63c41652fa7ead2748be96917333632e7da4243cdd51431c6f945145434a288a9be495690c73c45b10743c4fcfb12526a1652da7b8e30b6ab26fa2a1aa38c1ee65c42a2a6fa8a4682ccc7053d5119714e435455a49f9be7e97222a0dd5148a98e32c45413ec38594c122a63a1e719ea08a96531c868b48429f6a29ba2e63c45d8374bb0ad1ba187154a332cf71f66a8514a898e768a29351730ad11ab4a2a6fa1224210a1451825399616f28cb498e6e8658b291531ce9051b0e1512d26090f2c661c5a487a2a53828c6f0b39872650f31ce305a4c12a2242425453745a8c09094d4169305651812d4a2a1a13f2a2518b917d5a51537d31)
(k 9 15 0x1251ea524242b28718af0b89692ca418b39466fa8a08d9baa28f5525970434c59be38d57030aabb02768e34c49294910917e15e316434f717e316434df5cc2ec5d8a3332ab9672ee71a1e15e1be9f8f70d0ae2849f6a2838c5cc879be0df5cc5dc9fa1e518849f6a28a294f494a91451452b28a843d4522a71827e9299a302989093b445415abe8b990f28c424fb514dd1fd6d0235151aa6f8c71763d40a33d531062c8d18f2e498aae16d6cd87454e310922a0568c398e1665f99a9285c84198733498a2a71865cd50ba95a32c17d6d58b15a46a2a6fad22d21312d22ce53a7e28cdf1ee6682cccd176234d551427e668668a34c4ed3ec10f4c57d13f0ed4c545038ccd5c44fc609da929e22ea3d4060b1262dbd0c710f38c8d90a2fa62ccd4c5650cdad25b4c890f0c596d66ca910916646c14e7a828ca74c4e3235150b697162c5b4a31af1af67433a6594662ccbafa0a728c62cc79976ec316639470df65c835a40af5c5931591da0b8b2e41a3643d8b07d5f4fb514dd54453c15e6ea8a24a1e2a894905c9d22d26ea8a5f844c7a982454145292419d2b48b305b57511319a8a8519ea595512920418fab4899146a29ba63844c2da899630b953db53028a94905cad2908518cb8a70518af14ec597945465d0d5a47d8ab96743d4537cfd07e9ea58cac90910921a98907037cb52ea3c40c137d151e298865cdf17e84aae0d5424197424c09be3d4788e94c428e14632d9714e2bcdf455455cc1465c862d5738c38cac9573042fc538a31510ad18213e28c568994547883045197a2b55155ce34c483a1e1452e484815a84a8a1c63b5514c4fb047c5198e2cc65aa25140c761c87aa20a331ccba8a8985f421e71982a883c8568df54421e718c7305154c415128c53cfd21e6a84c87d31c454878fb514af37535)))
(br 184
(br 119
(k 6 9 0x32e1fa5384e87aa3e51cc7092ad2c38c728adf97e1821fa538669312fc8b1451824c430e92ad2718515350b494565cc3a4a3d4cb)
(br 161
(k 7 11 0xcb18e18e32c544b7982639453d428a2e4bb1967b9aa0b92d23dccba8a4d430e578c7494e915128a65c2e6a29350b6b0e28ab99667b82bc849ee3d4cb0418d79452cca322228ab498e6e82e67b9975144c5350a2ad219a28a31ca53742dee19874c50d37c21e608a88879873347a9ba18749438e639975156909090f2deba9634c4e3)
(br 203
(k 7 12 0x1961451c6418a894128a212b49462a2659be26a7b83dd510d296928aa4ade15138cc49310dd2d2edaaecd871cb4aa22a24949aaae1eaa4b0e0a49452626f8a49eeab8a90514cc9beaba6ab98294a309896967cc38a2b26538988b49af28c2ea9a9b52fa69545374b4b3e1094d4a3b0e09f2cea2b266f853ca294a4c4a88a893504f8d2a29ba5d8434dd13538c514f72ccfb)
(br 63
(k 7 12 0x18b10f1f6b39493742d2718e920e9282fac599d5a437d0f455510a29314345cd150cd16110a2b492a8a5448a9c62c62a22a2519470ad3ed450ad15127e514a3946445153756d053ca294a2cd5720e5f8c73a431c57831d51282668b48a31f6a29ba22a22c5c845856946529be7e8a89150d794a454988fb55c7b8b796314564c28a425474c48a9be41c53ca282d4794c4b19d22a25d4a28a295e1752a53137535)
(k 9 15 0x17524a0b93dc31664cc38b33dc5f87a863a2a549ba28a61c9f91537d6d0d518b3742ae61ce949418b5a4f70c5ad243cdf4540a3374c73d5510c5aa21132fc28a5f9beab9070598dd2ec16930ea8a2617ea2ade47cc73f42de47c53a6230428a3056f1454541eec594f544dd1e223e2fa6456f2e62c6525870c8ade47c8aaae41c35e3ecdd3dcd50f122a29e56489aa21f6a29d29a86e91508a84254522aa391f37c7a8a39c614531c5d88a94f38c59ca39be54ada0c9a92a291524a35e0dd5158f53c3d46f83ed5730e71ada0cd15e7d8be96733a43cb4a2a1453a525028cdd31c719ea3883754524a3d42d2c783d47198e37daf53ca954418e514f51f6b79475bca3a8a4242d59314730451cb78b7aea28e8487d8a351531042465aaeb9a2a6f84c4acade5442ae51ca790632d1510d1f6a29ba2c62e431c5c9595444451528a748454988fb55c304788fb51ce34d40a2ac653ce914f28a6e97e51c2cc16f20d1317253ce91af1d227c8f90d322169146d7a9e6e98e22628226aab94f28a4fca723e28a53d4709f94e47c8b16f14e519be7ebd624a0df1ea47c262ab96338c1f6a29493dda10515573024fc8ab3e61d47051d45145454929c61c651cdf2a56d0a094643c1aa9f8c590f18b5f4dd1933ecd787bad2a2862d7d06f8e362d690c38f538c57a1e8a8718a7495510a2ade47c0a794728a5790629e514a39466e8578c59695151537cfd1492a21315bc8faae41c2bc849ee17329c424579060f555ca299638d474d447)))))
(br 94
(br 229
(k 8 13 0x2a26697e31ced1ee23628c909694348d88d96d26a1524d50d2ecf706b2a26089947ca18bb28c8896920cc717e6e82e46390a335512420c7504909fab2815e3356f2fc3346098e9287885f84c46090663aa29a9d2169182444c73bc5a4909350242ba9ee7d9630831deb4a9e0c75a4538a30baad27d90f50c0baaca988cd5a44d44d4a52d278a8222228c31cf10dd1462cd410638a745430e668b92c292831cb0b0e2fd1d5a42624758705d8a34749a9ee7d85f81cc51aca2623d59161d0f544e3028ce32c2a8851a6a1653dcb0ae60b79751fd0950438cb088691524aa18ef5a42824c486aea2625a42eaa89828e85185198241d353c4cb)
(k 9 14 0x2742a25851d3c4d10544cd2fc778c704c4a728c1e23f972659da0b2a827e8a09594340c5aa230457ad2ac854457ad2a7a4a0c7182a8a6a7483dd51141212484b491111f0a89212d241a865198e2424550d0b09761f618e29c835445fa366e82ca65d3124a548ef03d4b28c74c4a91dea3817731d6321eba854ad2a0850487ac610f1e29895955d3510f1af21eb1898961484182b292507bb5e61d155a54310f1de2263d47d91d06390f1468991d6bcdd08e9823ec1ea3098e28c8317e3ecdd64c26a788fb02ead7aae9aa1e98861cdb9671132c64c5af43d15031daf4542c653cc72c29281fcdd18e5851d5a55138c13a10d5d42a29f961474f134414e6683f4cd2fc778c71212a21131212a29894e518789511de5c996768a8921063aca14a22629565504fd07e985504b095943430a2ca544b958c2a230569564a7a4a0c7182a8a6a7485d87b9460a35449096958422a13129cc10fe658bf1521824841527ba12454bb4340fb544bb17e8d809920daf5449096922226247c2de41a865198e6e8988444c1544262a894f2868a92109093117d2cae085facea8898a86c38a889a9820a35d43d49aaa2989e22ea0c75d5630dd54541157131544152b2925484fb0470a311610ca735e50459cc396350c3d46e8db9674543d422d151574d5315450f38def))
(k 9 15 0xb196107da3aa88d28879734d4d0a8a2120ef4fca2ae63f43f45986955128a3f4dd0b528a989f61432a2988f543d6513129e5047a851c9f906778b187d87d90f38d7550c7e88495914121eb18acaae16615931cdd1de21e71aea9a84947ea8261c1ba61d651094d44c46e86e9f68e88e909495915460309d1520dd1fa5144e9f628ab994e6f8608b931c8315e0849da19d18e78a3aa887188e8ed724305614d43ecfd2ec4d47e8639451faa097308e9ee15138c769762bc7e9f6598fa2c61af58c3ec87a8aa18ab8b79574248a831daf1ba0a318e2ed995cc172cca1e09d21a43d992127da8a9a82ae43d654d4ba9451572ea61c5147aa1ea48b182957544c1d2b2a8a3d5413f418e528c4a622ca84863a3a26211d31c474fd644f10fd0fd2948394507e94a56461d13212514dd5043f4848514ac9872bc514c3a3a6e8a2a627d88a90726215e44c645313750f545b50d78bf4747e863a6a03f591475512c24d58728a15728a9a8f50f1051a8a584df47476ae614537c594a893528a7e8989453b45141cc62d3137c598a88a1951694c39c68e9f602a47338cad1da28a4d4a49fa87b020a354423aba92526a5440c128d5161ca29e202ea869beab8274a715ea2a6a50d7309a9e206fade9a9751de84892aa216f4d545504cb))))))))
(vacT 181)))
(vacT 67))))))))
(vacT 100))
(vacT 151)))))))⟩

theorem cube0 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, false), (103, true), (120, false), (110, false), (135, false)] (rootT 1) := cubeAll.1
theorem cube1 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, false), (67, false), (55, true), (193, false)] (rootT 1) := cubeAll.2.1
theorem cube2 : ClosedP 1 [(145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, false), (151, false), (155, true), (99, false), (95, false)] (rootT 1) := cubeAll.2.2.1
theorem cube3 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, false), (103, false)] (rootT 1) := cubeAll.2.2.2.1
theorem cube4 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, true), (91, false), (106, true)] (rootT 1) := cubeAll.2.2.2.2.1
theorem cube5 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, true), (112, true)] (rootT 1) := cubeAll.2.2.2.2.2.1
theorem cube6 : ClosedP 1 [(145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, false), (67, true), (193, false), (181, true)] (rootT 1) := cubeAll.2.2.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
